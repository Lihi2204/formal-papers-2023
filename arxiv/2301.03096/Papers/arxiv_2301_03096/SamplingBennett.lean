module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartłomiej Polaczyk,
   "Concentration bounds for sampling without replacement and Hoeffding statistics",
   arXiv:2301.03096 (v1), https://arxiv.org/abs/2301.03096. Original paper copyright (c) 2023
   Bartłomiej Polaczyk, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2301_03096.SamplingSuprema

import Mathlib.Probability.Moments.MGFAnalytic
import PaperLib.Probability.LogSobolev.Entropy
import Papers.arxiv_2301_03096.Herbst

/-!
# Bennett-Type Concentration for Suprema Under Sampling Without Replacement

This module formalizes Appendix B (`Lemma 2.4`) and the proof of `Theorem 2.2` of Bartłomiej
Polaczyk, *Concentration bounds for sampling without replacement and Hoeffding statistics*
(`arXiv:2301.03096v1`, https://arxiv.org/abs/2301.03096), under standard Lean axioms.

1. **Ledoux's MGF estimate under sampling with replacement (`Lemma 2.4` & `Appendix B`)**:
   for any `X ⊆ [0, 1]^n` (`[NeZero n]`) and `l ≥ 0`, tensorization of entropy
   (`MeasureTheory.Measure.entropy_pi_le`) and the Bregman entropy-defect bound
   (`MeasureTheory.Measure.entropy_le_integral_entropyDefect`) yield
   `Real.log (∫ J, Real.exp (l * wrSup X J) ∂wrMeasure n m) ≤
     (1 / 16) * Real.exp (8 * l) * ∫ J, wrSup X J ∂wrMeasure n m`.
2. **Bennett-type upper-tail inequality (`Theorem 2.2`)**: for `X ⊆ [-1, 1]^n`, `m ≤ n`, and
   `t ≥ 0`, truncating at `ρ⁻¹ = 2 * Real.log (1 + (1 / 8) * (s / E[wrSupSq X]))`, applying
   `worSup_bernstein` on the truncated process and `hoeffding_convex_increasing_worSup_le_wrSup`
   plus `wrSup_log_mgf_le_of_mem_Icc_zero_one` on the upper tail gives
   `π_n.real {σ | E[worSup hm X] + t ≤ worSup hm X σ} ≤
     2 * Real.exp (-(t / 36) * Real.log (1 + t / (46 * E[wrSupSq X])))`.

## Main declarations

* `Papers.arxiv_2301_03096.wrSup_log_mgf_le_of_mem_Icc_zero_one`:
  Ledoux's log-MGF upper bound under sampling with replacement (`Lemma 2.4`).
* `Papers.arxiv_2301_03096.worSup_bennett`:
  Bennett-type upper-tail inequality for suprema under sampling without replacement (`Theorem 2.2`).
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace Papers.arxiv_2301_03096

/-! ### 1. Ledoux's MGF estimate under sampling with replacement (`Lemma 2.4` & `Appendix B`) -/

section LedouxMGF

private noncomputable def wrSupLeaveOneOut {n m : ℕ} (X : Set (Fin n → ℝ))
    (k : Fin m) (J : Fin m → Fin n) : ℝ :=
  sSup ((fun x : Fin n → ℝ ↦ ∑ r ∈ Finset.univ.erase k, x (J r)) '' X)

private lemma wrSupLeaveOneOut_update_self {n m : ℕ} (X : Set (Fin n → ℝ))
    (k : Fin m) (J : Fin m → Fin n) (y : Fin n) :
    wrSupLeaveOneOut X k (Function.update J k y) = wrSupLeaveOneOut X k J := by
  simp only [wrSupLeaveOneOut]
  congr 1
  ext z
  simp only [Set.mem_image]
  have heq : ∀ x : Fin n → ℝ,
      (∑ r ∈ Finset.univ.erase k, x (Function.update J k y r)) =
        ∑ r ∈ Finset.univ.erase k, x (J r) := by
    intro x
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, (heq x).symm.trans h⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨x, hx, (heq x).trans h⟩⟩

private lemma wrSup_sub_leaveOneOut_mem_Icc_zero_one {n m : ℕ} {X : Set (Fin n → ℝ)}
    (hX : ∀ x ∈ X, ∀ j : Fin n, x j ∈ Set.Icc (0 : ℝ) 1)
    (k : Fin m) (J : Fin m → Fin n) :
    wrSup X J - wrSupLeaveOneOut X k J ∈ Set.Icc (0 : ℝ) 1 := by
  have hM : ∀ x ∈ X, ∀ j : Fin n, |x j| ≤ 1 := fun x hx j ↦
    abs_le.mpr ⟨by linarith [(hX x hx j).1], (hX x hx j).2⟩
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp [wrSup_def, wrSupLeaveOneOut]
  · have hbnd_k : BddAbove ((fun x : Fin n → ℝ ↦ ∑ r ∈ Finset.univ.erase k, x (J r)) '' X) := by
      refine ⟨(m : ℝ), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      calc
        ∑ r ∈ Finset.univ.erase k, x (J r) ≤ ∑ _r ∈ Finset.univ.erase k, (1 : ℝ) :=
          Finset.sum_le_sum fun r _ ↦ (hX x hx (J r)).2
        _ ≤ ∑ _r : Fin m, (1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ ↦ zero_le_one)
        _ = (m : ℝ) := by simp
    refine ⟨?_, ?_⟩
    · rw [sub_nonneg]
      refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      have hle : (∑ r ∈ Finset.univ.erase k, x (J r)) ≤ ∑ r : Fin m, x (J r) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun r _ _ ↦ (hX x hx (J r)).1)
      exact hle.trans (sum_le_wrSup hM hx J)
    · rw [sub_le_iff_le_add]
      refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      have hsplit : (∑ r : Fin m, x (J r)) =
          x (J k) + ∑ r ∈ Finset.univ.erase k, x (J r) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
      rw [hsplit]
      have hxk : x (J k) ≤ 1 := (hX x hx (J k)).2
      have hrest : (∑ r ∈ Finset.univ.erase k, x (J r)) ≤ wrSupLeaveOneOut X k J :=
        le_csSup hbnd_k ⟨x, hx, rfl⟩
      linarith

private lemma sum_wrSup_sub_leaveOneOut_le {n m : ℕ} {X : Set (Fin n → ℝ)}
    (hX : ∀ x ∈ X, ∀ j : Fin n, x j ∈ Set.Icc (0 : ℝ) 1) (J : Fin m → Fin n) :
    (∑ k : Fin m, (wrSup X J - wrSupLeaveOneOut X k J)) ≤ wrSup X J := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp [wrSup_nonneg_of_mem_Icc_zero_one hX J]
  · have hM : ∀ x ∈ X, ∀ j : Fin n, |x j| ≤ 1 := fun x hx j ↦
      abs_le.mpr ⟨by linarith [(hX x hx j).1], (hX x hx j).2⟩
    rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp [wrSup_def, wrSupLeaveOneOut]
    · have hbnd_k : ∀ k : Fin m,
          BddAbove ((fun x : Fin n → ℝ ↦ ∑ r ∈ Finset.univ.erase k, x (J r)) '' X) := by
        intro k
        refine ⟨(m : ℝ), ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        calc
          ∑ r ∈ Finset.univ.erase k, x (J r) ≤ ∑ _r ∈ Finset.univ.erase k, (1 : ℝ) :=
            Finset.sum_le_sum fun r _ ↦ (hX x hx (J r)).2
          _ ≤ ∑ _r : Fin m, (1 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun _ _ _ ↦ zero_le_one)
          _ = (m : ℝ) := by simp
      have hgoal : (m : ℝ) * wrSup X J - ∑ k : Fin m, wrSupLeaveOneOut X k J ≤ wrSup X J := by
        have h1 : ((m : ℝ) - 1) * wrSup X J ≤ ∑ k : Fin m, wrSupLeaveOneOut X k J := by
          have hm1_nn : 0 ≤ (m : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
            linarith
          rcases hm1_nn.eq_or_lt with hm1_0 | hm1_pos
          · rw [← hm1_0, zero_mul]
            refine Finset.sum_nonneg fun k _ ↦ ?_
            exact (Finset.sum_nonneg fun r _ ↦ (hX x₀ hx₀ (J r)).1).trans
              (le_csSup (hbnd_k k) ⟨x₀, hx₀, rfl⟩)
          · rw [← le_div_iff₀' hm1_pos]
            refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
            rintro _ ⟨x, hx, rfl⟩
            dsimp only
            rw [le_div_iff₀' hm1_pos]
            have hsum_er : (∑ k : Fin m, ∑ r ∈ Finset.univ.erase k, x (J r)) =
                ((m : ℝ) - 1) * ∑ r : Fin m, x (J r) := by
              simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
            calc
              ((m : ℝ) - 1) * ∑ r : Fin m, x (J r)
                  = ∑ k : Fin m, ∑ r ∈ Finset.univ.erase k, x (J r) := hsum_er.symm
              _ ≤ ∑ k : Fin m, wrSupLeaveOneOut X k J :=
                    Finset.sum_le_sum fun k _ ↦ le_csSup (hbnd_k k) ⟨x, hx, rfl⟩
        linarith
      simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] using hgoal

private lemma exp_neg_add_sub_one_le_of_mem_Icc_zero_one {z l : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (hl : (1 / 4 : ℝ) ≤ l) :
    Real.exp (-l * z) + l * z - 1 ≤ (l - 1 / 8) * z := by
  have h1 : Real.exp (-l * z) ≤ Real.exp (-(1 / 4 : ℝ) * z) :=
    Real.exp_le_exp.mpr (by nlinarith [hz.1])
  have hconv : Real.exp (-(1 / 4 : ℝ) * z) ≤ 1 - (1 - Real.exp (-(1 / 4 : ℝ))) * z := by
    have h0 : ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * t)) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hc := convexOn_exp.2 (Set.mem_univ (-(1 / 4 : ℝ) * x))
        (Set.mem_univ (-(1 / 4 : ℝ) * y)) ha hb hab
      convert hc using 2
      ring
    have hseg := h0.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (by linarith [hz.2] : 0 ≤ 1 - z) hz.1 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hseg
    linarith [show (1 - z) + z * Real.exp (-(1 / 4 : ℝ)) =
      1 - (1 - Real.exp (-(1 / 4 : ℝ))) * z by ring]
  have hexp_quarter : Real.exp (-(1 / 4 : ℝ)) ≤ 7 / 8 := by
    have hpos := Real.add_one_le_exp (1 / 4 : ℝ)
    have hmul := mul_le_mul_of_nonneg_left hpos (Real.exp_pos (-(1 / 4 : ℝ))).le
    have hid : Real.exp (-(1 / 4 : ℝ)) * Real.exp (1 / 4 : ℝ) = 1 := by
      rw [← Real.exp_add]
      simp
    linarith
  nlinarith [hz.1]

private lemma exp_neg_add_sub_one_le_half_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) + x - 1 ≤ x ^ 2 / 2 := by
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - (Real.exp (-t) + t - 1))
        (t + Real.exp (-t) - 1) t := by
    intro t _
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) t t := by
      convert ((hasDerivAt_pow 2 t).div_const 2) using 1
      ring
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t) + t - 1) (-Real.exp (-t) + 1) t := by
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-t) * -1) t :=
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      convert (hexp.add (hasDerivAt_id t)).sub_const 1 using 1
      · ext x
        rfl
      · ring
    convert hd1.sub hd2 using 1
    ring
  have hmono : MonotoneOn (fun t : ℝ ↦ t ^ 2 / 2 - (Real.exp (-t) + t - 1)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    rw [(hderiv t (interior_subset ht)).deriv]
    linarith [Real.add_one_le_exp (-t)]
  have h0 := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, add_zero, sub_self] at h0
  linarith

private lemma sum_update_wrMeasure_eq {n m : ℕ} [NeZero n] (k : Fin m)
    (H : (Fin m → Fin n) → ℝ) :
    (∫ J : Fin m → Fin n, ∫ y : Fin n, H (Function.update J k y) ∂unifFinMeasure n
      ∂wrMeasure n m) =
      ∫ J : Fin m → Fin n, H J ∂wrMeasure n m := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  simp_rw [integral_wrMeasure, integral_unifFinMeasure]
  have hsum_eq :
      (∑ J : Fin m → Fin n, ∑ y : Fin n, H (Function.update J k y)) =
        (n : ℝ) * ∑ J : Fin m → Fin n, H J := by
    let e := Equiv.piSplitAt k (fun _ : Fin m ↦ Fin n)
    have hsplit_all : ∀ G : (Fin m → Fin n) → ℝ,
        (∑ J : Fin m → Fin n, G J) =
          ∑ a : Fin n, ∑ J₀ : {j : Fin m // j ≠ k} → Fin n, G (e.symm (a, J₀)) := by
      intro G
      rw [← Equiv.sum_comp e.symm G, Fintype.sum_prod_type]
    rw [hsplit_all (fun J ↦ ∑ y : Fin n, H (Function.update J k y)), hsplit_all H]
    have hupd : ∀ (a y : Fin n) (J₀ : {j : Fin m // j ≠ k} → Fin n),
        Function.update (e.symm (a, J₀)) k y = e.symm (y, J₀) := by
      intro a y J₀
      apply e.injective
      ext j
      · simp [e]
      · simp [e, j.2]
    simp_rw [hupd]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm]
  calc
    ((n : ℝ) ^ m)⁻¹ * ∑ J : Fin m → Fin n, (n : ℝ)⁻¹ * ∑ y : Fin n, H (Function.update J k y)
        = ((n : ℝ) ^ m)⁻¹ * ((n : ℝ)⁻¹ * ∑ J : Fin m → Fin n, ∑ y : Fin n,
            H (Function.update J k y)) := by
          rw [← Finset.mul_sum]
    _ = ((n : ℝ) ^ m)⁻¹ * ((n : ℝ)⁻¹ * ((n : ℝ) * ∑ J : Fin m → Fin n, H J)) := by
          rw [hsum_eq]
    _ = ((n : ℝ) ^ m)⁻¹ * ∑ J : Fin m → Fin n, H J := by
          field_simp [hn_ne]

private lemma entropy_exp_wrSup_le_tensorized {n m : ℕ} [NeZero n]
    {X : Set (Fin n → ℝ)} (_hX : ∀ x ∈ X, ∀ j : Fin n, x j ∈ Set.Icc (0 : ℝ) 1) (l : ℝ) :
    (wrMeasure n m).entropy (fun J : Fin m → Fin n ↦ Real.exp (l * wrSup X J)) ≤
      ∫ J : Fin m → Fin n,
        Real.exp (l * wrSup X J) *
          ∑ k : Fin m,
            (Real.exp (-l * (wrSup X J - wrSupLeaveOneOut X k J)) +
              l * (wrSup X J - wrSupLeaveOneOut X k J) - 1)
        ∂wrMeasure n m := by
  let μ := wrMeasure n m
  let Z' : (Fin m → Fin n) → ℝ := wrSup X
  have hten := Measure.entropy_pi_le (fun _ : Fin m ↦ unifFinMeasure n)
    (g := fun J : Fin m → Fin n ↦ Real.exp (l * Z' J))
    (fun _ ↦ (Real.exp_pos _).le)
    (integrable_wrMeasure _)
    (integrable_wrMeasure _)
  have hslice : ∀ (k : Fin m) (J : Fin m → Fin n),
      (unifFinMeasure n).entropy (fun y : Fin n ↦ Real.exp (l * Z' (Function.update J k y))) ≤
        ∫ y : Fin n,
          Real.exp (l * Z' (Function.update J k y)) *
            (Real.exp (-l * (Z' (Function.update J k y) - wrSupLeaveOneOut X k J)) +
              l * (Z' (Function.update J k y) - wrSupLeaveOneOut X k J) - 1)
          ∂unifFinMeasure n := by
    intro k J
    have hbreg := Measure.entropy_le_integral_entropyDefect
      (μ := unifFinMeasure n)
      (g := fun y : Fin n ↦ Real.exp (l * Z' (Function.update J k y)))
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (Integrable.of_finite)
      (Integrable.of_finite)
      (t := Real.exp (l * wrSupLeaveOneOut X k J))
      (Real.exp_pos _)
    refine hbreg.trans_eq ?_
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [entropyDefect_apply, Real.log_exp]
    have hexp_eq : Real.exp (l * wrSupLeaveOneOut X k J) =
        Real.exp (l * Z' (Function.update J k y)) *
          Real.exp (-l * (Z' (Function.update J k y) - wrSupLeaveOneOut X k J)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_eq]
    ring
  have hslice_int : ∀ k : Fin m,
      (∫ J : Fin m → Fin n,
        (unifFinMeasure n).entropy (fun y : Fin n ↦ Real.exp (l * Z' (Function.update J k y)))
        ∂μ) ≤
      ∫ J : Fin m → Fin n,
        Real.exp (l * Z' J) *
          (Real.exp (-l * (Z' J - wrSupLeaveOneOut X k J)) +
            l * (Z' J - wrSupLeaveOneOut X k J) - 1)
        ∂μ := by
    intro k
    have h1 := integral_mono (integrable_wrMeasure _) (integrable_wrMeasure _) (hslice k)
    let H : (Fin m → Fin n) → ℝ := fun J ↦
      Real.exp (l * Z' J) *
        (Real.exp (-l * (Z' J - wrSupLeaveOneOut X k J)) +
          l * (Z' J - wrSupLeaveOneOut X k J) - 1)
    have h2 :
        (∫ J : Fin m → Fin n,
          ∫ y : Fin n, H (Function.update J k y) ∂unifFinMeasure n ∂μ) =
        ∫ J : Fin m → Fin n, H J ∂μ :=
      sum_update_wrMeasure_eq k H
    refine h1.trans_eq ?_
    convert h2 using 2
    ext J
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [H]
    rw [wrSupLeaveOneOut_update_self]
  calc
    μ.entropy (fun J : Fin m → Fin n ↦ Real.exp (l * Z' J))
        ≤ ∑ k : Fin m, ∫ J : Fin m → Fin n,
            (unifFinMeasure n).entropy
              (fun y : Fin n ↦ Real.exp (l * Z' (Function.update J k y))) ∂μ := hten
    _ ≤ ∑ k : Fin m, ∫ J : Fin m → Fin n,
          Real.exp (l * Z' J) *
            (Real.exp (-l * (Z' J - wrSupLeaveOneOut X k J)) +
              l * (Z' J - wrSupLeaveOneOut X k J) - 1) ∂μ :=
          Finset.sum_le_sum fun k _ ↦ hslice_int k
    _ = ∫ J : Fin m → Fin n,
          Real.exp (l * Z' J) *
            ∑ k : Fin m,
              (Real.exp (-l * (Z' J - wrSupLeaveOneOut X k J)) +
                l * (Z' J - wrSupLeaveOneOut X k J) - 1) ∂μ := by
          dsimp only [μ]
          simp_rw [integral_wrMeasure]
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp_rw [← Finset.mul_sum]

/-- **Ledoux's log-MGF upper bound under sampling with replacement (`Lemma 2.4` & `Appendix B`)**:
for any `X ⊆ [0, 1]^n` (`[NeZero n]`) and all `l ≥ 0`,
`Real.log (∫ J, Real.exp (l * wrSup X J) ∂wrMeasure n m) ≤
  (1 / 16) * Real.exp (8 * l) * ∫ J, wrSup X J ∂wrMeasure n m`. -/
theorem wrSup_log_mgf_le_of_mem_Icc_zero_one {n m : ℕ} [NeZero n]
    {X : Set (Fin n → ℝ)}
    (hX : ∀ x ∈ X, ∀ j : Fin n, x j ∈ Set.Icc (0 : ℝ) 1)
    {l : ℝ} (hl : 0 ≤ l) :
    Real.log (∫ J : Fin m → Fin n, Real.exp (l * wrSup X J) ∂wrMeasure n m) ≤
      (1 / 16 : ℝ) * Real.exp (8 * l) * ∫ J : Fin m → Fin n, wrSup X J ∂wrMeasure n m := by
  let μ := wrMeasure n m
  let Z' : (Fin m → Fin n) → ℝ := wrSup X
  have hhint : ∀ s : ℝ, 0 ≤ s → Integrable (fun J : Fin m → Fin n ↦ Real.exp (s * Z' J)) μ :=
    fun _ _ ↦ integrable_wrMeasure _
  have hEnt_small : ∀ s : ℝ, 0 ≤ s →
      μ.entropy (fun J : Fin m → Fin n ↦ Real.exp (s * Z' J)) ≤
        (1 / 2 : ℝ) * s ^ 2 * ∫ J : Fin m → Fin n, Z' J * Real.exp (s * Z' J) ∂μ := by
    intro s hs
    have hten := entropy_exp_wrSup_le_tensorized (m := m) hX s
    refine hten.trans ?_
    rw [← integral_const_mul]
    refine integral_mono (integrable_wrMeasure _) (integrable_wrMeasure _) fun J ↦ ?_
    have hsum :
        (∑ k : Fin m,
          (Real.exp (-s * (Z' J - wrSupLeaveOneOut X k J)) +
            s * (Z' J - wrSupLeaveOneOut X k J) - 1)) ≤
        (1 / 2 : ℝ) * s ^ 2 * Z' J := by
      have hpt : ∀ k : Fin m,
          Real.exp (-s * (Z' J - wrSupLeaveOneOut X k J)) +
            s * (Z' J - wrSupLeaveOneOut X k J) - 1 ≤
          (1 / 2 : ℝ) * s ^ 2 * (Z' J - wrSupLeaveOneOut X k J) := by
        intro k
        have hd := wrSup_sub_leaveOneOut_mem_Icc_zero_one hX k J
        have hsq := exp_neg_add_sub_one_le_half_sq (mul_nonneg hs hd.1)
        have hrew : -s * (Z' J - wrSupLeaveOneOut X k J) = -(s * (Z' J - wrSupLeaveOneOut X k J)) :=
          by ring
        rw [hrew]
        have hd_sq : (Z' J - wrSupLeaveOneOut X k J) ^ 2 ≤ Z' J - wrSupLeaveOneOut X k J := by
          nlinarith [hd.1, hd.2]
        nlinarith [sq_nonneg s]
      calc
        ∑ k : Fin m,
            (Real.exp (-s * (Z' J - wrSupLeaveOneOut X k J)) +
              s * (Z' J - wrSupLeaveOneOut X k J) - 1)
            ≤ ∑ k : Fin m, (1 / 2 : ℝ) * s ^ 2 * (Z' J - wrSupLeaveOneOut X k J) :=
              Finset.sum_le_sum fun k _ ↦ hpt k
        _ = (1 / 2 : ℝ) * s ^ 2 * ∑ k : Fin m, (Z' J - wrSupLeaveOneOut X k J) := by
              rw [Finset.mul_sum]
        _ ≤ (1 / 2 : ℝ) * s ^ 2 * Z' J :=
              mul_le_mul_of_nonneg_left (sum_wrSup_sub_leaveOneOut_le hX J) (by positivity)
    calc
      Real.exp (s * Z' J) *
          ∑ k : Fin m,
            (Real.exp (-s * (Z' J - wrSupLeaveOneOut X k J)) +
              s * (Z' J - wrSupLeaveOneOut X k J) - 1)
          ≤ Real.exp (s * Z' J) * ((1 / 2 : ℝ) * s ^ 2 * Z' J) :=
            mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      _ = (1 / 2 : ℝ) * s ^ 2 * (Z' J * Real.exp (s * Z' J)) := by ring
  by_cases hlq : (1 / 4 : ℝ) ≤ l
  · have hquarter :
        Real.log (∫ J : Fin m → Fin n, Real.exp ((1 / 4 : ℝ) * Z' J) ∂μ) ≤
          (2 / 7 : ℝ) * ∫ J : Fin m → Fin n, Z' J ∂μ := by
      have hhb := herbst_bernstein_laplace_of_entropy (integrable_wrMeasure Z') hhint
        (a := 1 / 2) (b := 0) (fun s hs ↦ (hEnt_small s hs).trans_eq (by ring))
        (l := 1 / 4) (by norm_num)
      dsimp only [Z', μ] at hhb ⊢
      linarith
    have hEnt_large : ∀ s : ℝ, (1 / 4 : ℝ) ≤ s →
        μ.entropy (fun J : Fin m → Fin n ↦ Real.exp (s * Z' J)) ≤
          (s - 1 / 8) * ∫ J : Fin m → Fin n, Z' J * Real.exp (s * Z' J) ∂μ := by
      intro s hs
      have hten := entropy_exp_wrSup_le_tensorized (m := m) hX s
      refine hten.trans ?_
      rw [← integral_const_mul]
      refine integral_mono (integrable_wrMeasure _) (integrable_wrMeasure _) fun J ↦ ?_
      have hsum :
          (∑ k : Fin m,
            (Real.exp (-s * (Z' J - wrSupLeaveOneOut X k J)) +
              s * (Z' J - wrSupLeaveOneOut X k J) - 1)) ≤
          (s - 1 / 8) * Z' J := by
        calc
          ∑ k : Fin m,
              (Real.exp (-s * (Z' J - wrSupLeaveOneOut X k J)) +
                s * (Z' J - wrSupLeaveOneOut X k J) - 1)
              ≤ ∑ k : Fin m, (s - 1 / 8) * (Z' J - wrSupLeaveOneOut X k J) :=
                Finset.sum_le_sum fun k _ ↦
                  exp_neg_add_sub_one_le_of_mem_Icc_zero_one
                    (wrSup_sub_leaveOneOut_mem_Icc_zero_one hX k J) hs
          _ = (s - 1 / 8) * ∑ k : Fin m, (Z' J - wrSupLeaveOneOut X k J) := by
                rw [Finset.mul_sum]
          _ ≤ (s - 1 / 8) * Z' J :=
                mul_le_mul_of_nonneg_left (sum_wrSup_sub_leaveOneOut_le hX J) (by linarith)
      calc
        Real.exp (s * Z' J) *
            ∑ k : Fin m,
              (Real.exp (-s * (Z' J - wrSupLeaveOneOut X k J)) +
                s * (Z' J - wrSupLeaveOneOut X k J) - 1)
            ≤ Real.exp (s * Z' J) * ((s - 1 / 8) * Z' J) :=
              mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
        _ = (s - 1 / 8) * (Z' J * Real.exp (s * Z' J)) := by ring
    let Φ : ℝ → ℝ := fun s ↦
      Real.exp (-8 * s) * Real.log (∫ J : Fin m → Fin n, Real.exp (s * Z' J) ∂μ)
    have hmgf_pos : ∀ s : ℝ, 0 < ∫ J : Fin m → Fin n, Real.exp (s * Z' J) ∂μ := by
      intro s
      have hle : (∫ _J : Fin m → Fin n, Real.exp (-|s| * (m : ℝ)) ∂μ) ≤
          ∫ J : Fin m → Fin n, Real.exp (s * Z' J) ∂μ := by
        refine integral_mono (integrable_const _) (integrable_wrMeasure _) fun J ↦ ?_
        refine Real.exp_le_exp.mpr ?_
        have hZ0 : 0 ≤ Z' J := wrSup_nonneg_of_mem_Icc_zero_one hX J
        have hZ_le : Z' J ≤ (m : ℝ) := wrSup_le_of_mem_Icc
          (fun x hx j ↦ ⟨by linarith [(hX x hx j).1], (hX x hx j).2⟩) J
        nlinarith [neg_abs_le s, abs_nonneg s]
      exact (Real.exp_pos (-|s| * (m : ℝ))).trans_le
        (by simpa [integral_const, probReal_univ] using hle)
    have hΦ_deriv : ∀ s : ℝ,
        HasDerivAt Φ
          (Real.exp (-8 * s) *
            ((∫ J : Fin m → Fin n, Z' J * Real.exp (s * Z' J) ∂μ) /
              (∫ J : Fin m → Fin n, Real.exp (s * Z' J) ∂μ) -
              8 * Real.log (∫ J : Fin m → Fin n, Real.exp (s * Z' J) ∂μ))) s := by
      intro s
      have hs_int : s ∈ interior (integrableExpSet Z' μ) := by
        have huniv : integrableExpSet Z' μ = Set.univ := by
          ext t
          simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact integrable_wrMeasure _
        rw [huniv, interior_univ]
        exact Set.mem_univ s
      have hmgf_d : HasDerivAt (fun t : ℝ ↦ ∫ J : Fin m → Fin n, Real.exp (t * Z' J) ∂μ)
          (∫ J : Fin m → Fin n, Z' J * Real.exp (s * Z' J) ∂μ) s := by
        have hhas := ProbabilityTheory.hasDerivAt_mgf (X := Z') (μ := μ) hs_int
        dsimp only [mgf] at hhas
        exact hhas
      have hlog_d : HasDerivAt
          (fun t : ℝ ↦ Real.log (∫ J : Fin m → Fin n, Real.exp (t * Z' J) ∂μ))
          ((∫ J : Fin m → Fin n, Z' J * Real.exp (s * Z' J) ∂μ) /
            (∫ J : Fin m → Fin n, Real.exp (s * Z' J) ∂μ)) s :=
        hmgf_d.log (hmgf_pos s).ne'
      have hexp_d : HasDerivAt (fun t : ℝ ↦ Real.exp (-8 * t)) (-8 * Real.exp (-8 * s)) s := by
        have hlin : HasDerivAt (fun t : ℝ ↦ -8 * t) (-8 * 1) s :=
          (hasDerivAt_id s).const_mul (-8 : ℝ)
        have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-8 * t)) (Real.exp (-8 * s) * (-8 * 1)) s :=
          (Real.hasDerivAt_exp (-8 * s)).comp s hlin
        convert hexp using 1
        ring
      convert hexp_d.mul hlog_d using 1
      ring
    have hΦ_anti : AntitoneOn Φ (Set.Ici (1 / 4 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici (1 / 4 : ℝ))
        (fun s _ ↦ (hΦ_deriv s).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hΦ_deriv s).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ ?_)
      rw [(hΦ_deriv s).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      have hs_ge : (1 / 4 : ℝ) ≤ s := le_of_lt (by simpa using hs)
      have hent := hEnt_large s hs_ge
      rw [entropy_exp_mul_eq_integral] at hent
      have hmgf_s := hmgf_pos s
      have hlin : (1 / 8 : ℝ) * (∫ J : Fin m → Fin n, Z' J * Real.exp (s * Z' J) ∂μ) ≤
          (∫ J : Fin m → Fin n, Real.exp (s * Z' J) ∂μ) *
            Real.log (∫ J : Fin m → Fin n, Real.exp (s * Z' J) ∂μ) := by
        linarith
      rw [sub_nonpos, div_le_iff₀ hmgf_s]
      linarith
    have hle_quarter := hΦ_anti (show (1 / 4 : ℝ) ∈ Set.Ici (1 / 4 : ℝ) from le_rfl) hlq hlq
    dsimp only [Φ] at hle_quarter
    have hexp_pos : 0 < Real.exp (-8 * l) := Real.exp_pos (-8 * l)
    have hlog_le :
        Real.log (∫ J : Fin m → Fin n, Real.exp (l * Z' J) ∂μ) ≤
          Real.exp (8 * l - 2) *
            Real.log (∫ J : Fin m → Fin n, Real.exp ((1 / 4 : ℝ) * Z' J) ∂μ) := by
      have hmul := mul_le_mul_of_nonneg_left hle_quarter (Real.exp_pos (8 * l)).le
      have hcancel : Real.exp (8 * l) * (Real.exp (-8 * l) *
          Real.log (∫ J : Fin m → Fin n, Real.exp (l * Z' J) ∂μ)) =
          Real.log (∫ J : Fin m → Fin n, Real.exp (l * Z' J) ∂μ) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
      have hcombine : Real.exp (8 * l) * (Real.exp (-8 * (1 / 4 : ℝ)) *
          Real.log (∫ J : Fin m → Fin n, Real.exp ((1 / 4 : ℝ) * Z' J) ∂μ)) =
          Real.exp (8 * l - 2) *
            Real.log (∫ J : Fin m → Fin n, Real.exp ((1 / 4 : ℝ) * Z' J) ∂μ) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      linarith
    have hexp2_bound : (2 / 7 : ℝ) * Real.exp (8 * l - 2) ≤ (1 / 16 : ℝ) * Real.exp (8 * l) := by
      have hexp_sub : Real.exp (8 * l - 2) = Real.exp (8 * l) * Real.exp (-2) := by
        rw [← Real.exp_add]
        congr 1
      have hexp_neg2 : Real.exp (-2 : ℝ) ≤ 1 / 5 := by
        have hpos := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
          Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hpos
        norm_num at hpos
        have hmul := mul_le_mul_of_nonneg_left hpos (Real.exp_pos (-2 : ℝ)).le
        have hid : Real.exp (-2 : ℝ) * Real.exp 2 = 1 := by
          rw [← Real.exp_add]
          simp
        linarith
      rw [hexp_sub]
      have hexp8_nn : 0 ≤ Real.exp (8 * l) := (Real.exp_pos _).le
      nlinarith
    have hEZ_nn : 0 ≤ ∫ J : Fin m → Fin n, Z' J ∂μ :=
      integral_nonneg fun J ↦ wrSup_nonneg_of_mem_Icc_zero_one hX J
    calc
      Real.log (∫ J : Fin m → Fin n, Real.exp (l * Z' J) ∂μ)
          ≤ Real.exp (8 * l - 2) *
              Real.log (∫ J : Fin m → Fin n, Real.exp ((1 / 4 : ℝ) * Z' J) ∂μ) := hlog_le
      _ ≤ Real.exp (8 * l - 2) * ((2 / 7 : ℝ) * ∫ J : Fin m → Fin n, Z' J ∂μ) :=
            mul_le_mul_of_nonneg_left hquarter (Real.exp_pos _).le
      _ = ((2 / 7 : ℝ) * Real.exp (8 * l - 2)) * ∫ J : Fin m → Fin n, Z' J ∂μ := by ring
      _ ≤ ((1 / 16 : ℝ) * Real.exp (8 * l)) * ∫ J : Fin m → Fin n, Z' J ∂μ :=
            mul_le_mul_of_nonneg_right hexp2_bound hEZ_nn
  · push Not at hlq
    have hhb := herbst_bernstein_laplace_of_entropy (integrable_wrMeasure Z') hhint
      (a := 1 / 2) (b := 0) (fun s hs ↦ (hEnt_small s hs).trans_eq (by ring))
      (l := l) hl
    dsimp only [Z', μ] at hhb ⊢
    have hone_le : (1 : ℝ) ≤ ∫ J : Fin m → Fin n, Real.exp (l * wrSup X J) ∂wrMeasure n m := by
      have h1 : (∫ _J : Fin m → Fin n, (1 : ℝ) ∂wrMeasure n m) ≤
          ∫ J : Fin m → Fin n, Real.exp (l * wrSup X J) ∂wrMeasure n m :=
        integral_mono (integrable_const 1) (integrable_wrMeasure _) fun J ↦
          Real.one_le_exp (mul_nonneg hl (wrSup_nonneg_of_mem_Icc_zero_one hX J))
      simpa [integral_const, probReal_univ] using h1
    have hlog_nn : 0 ≤ Real.log (∫ J : Fin m → Fin n, Real.exp (l * wrSup X J) ∂wrMeasure n m) :=
      Real.log_nonneg hone_le
    have hlog_le_lin :
        Real.log (∫ J : Fin m → Fin n, Real.exp (l * wrSup X J) ∂wrMeasure n m) ≤
          (8 / 7 : ℝ) * l * ∫ J : Fin m → Fin n, wrSup X J ∂wrMeasure n m := by
      nlinarith
    have hexp_bound : (8 / 7 : ℝ) * l ≤ (1 / 16 : ℝ) * Real.exp (8 * l) := by
      have hpos := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 8 * l) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
        Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hpos
      norm_num at hpos
      have hpoly : (8 / 7 : ℝ) * l ≤ (1 / 16 : ℝ) * (1 + 8 * l + (8 * l) ^ 2 / 2) := by
        nlinarith [sq_nonneg (l - 9 / 56)]
      linarith
    have hEZ_nn : 0 ≤ ∫ J : Fin m → Fin n, wrSup X J ∂wrMeasure n m :=
      integral_nonneg fun J ↦ wrSup_nonneg_of_mem_Icc_zero_one hX J
    calc
      Real.log (∫ J : Fin m → Fin n, Real.exp (l * wrSup X J) ∂wrMeasure n m)
          ≤ ((8 / 7 : ℝ) * l) * ∫ J : Fin m → Fin n, wrSup X J ∂wrMeasure n m := hlog_le_lin
      _ ≤ ((1 / 16 : ℝ) * Real.exp (8 * l)) *
            ∫ J : Fin m → Fin n, wrSup X J ∂wrMeasure n m :=
          mul_le_mul_of_nonneg_right hexp_bound hEZ_nn

end LedouxMGF

/-! ### 2. Bennett-type upper-tail inequality (`Theorem 2.2`) -/

section WorBennett

/-- **Bennett-type concentration inequality for suprema under sampling without replacement
(`Theorem 2.2`)**: for any `X ⊆ [-1, 1]^n`, `m ≤ n`, and `t ≥ 0`,
`(Equiv.Perm.uniformMeasure (Fin n)).real {σ | E[worSup hm X] + t ≤ worSup hm X σ} ≤
  2 * Real.exp (-(t / 36) * Real.log (1 + t / (46 * E[wrSupSq X])))`. -/
theorem worSup_bennett {n m : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hm : m ≤ n) {X : Set (Fin n → ℝ)}
    (hX : ∀ x ∈ X, ∀ j : Fin n, x j ∈ Set.Icc (-1 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) |
          (∫ τ : Equiv.Perm (Fin n), worSup hm X τ ∂Equiv.Perm.uniformMeasure (Fin n)) + t ≤
            worSup hm X σ} ≤
      2 * Real.exp (-(t / 36) *
        Real.log (1 + t / (46 *
          ∫ J : Fin m → Fin n, wrSupSq X J ∂wrMeasure n m))) := by
  let μ := Equiv.Perm.uniformMeasure (Fin n)
  let Vtilde : ℝ := ∫ J : Fin m → Fin n, wrSupSq X J ∂wrMeasure n m
  have hM : ∀ x ∈ X, ∀ j : Fin n, |x j| ≤ 1 := fun x hx j ↦
    abs_le.mpr ⟨(hX x hx j).1, (hX x hx j).2⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [zero_div, neg_zero, add_zero, Real.log_one, mul_zero, Real.exp_zero, mul_one]
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans
      (by simp [probReal_univ])
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hm0 : m = 0 := by omega
      subst hm0
      have hZ0 : worSup (le_rfl : 0 ≤ 0) X = fun _ ↦ 0 := funext fun σ ↦ by
        simp only [worSup_def, Finset.univ_eq_empty, Finset.sum_empty]
        rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
        · simp
        · have hImg : ((fun _ : Fin 0 → ℝ ↦ (0 : ℝ)) '' X) = {0} := by
            ext y
            simp only [Set.mem_image, Set.mem_singleton_iff]
            exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨x₀, hx₀, h.symm⟩⟩
          rw [hImg, csSup_singleton]
      have hemp : {σ : Equiv.Perm (Fin 0) |
          (∫ τ : Equiv.Perm (Fin 0), worSup le_rfl X τ ∂μ) + t ≤ worSup le_rfl X σ} = ∅ := by
        ext σ
        simp only [hZ0, integral_zero, zero_add, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_le]
        exact ht_pos
      rw [hemp, measureReal_empty]
      positivity
    · have : NeZero n := ⟨hn_pos.ne'⟩
      have hVt_nn : 0 ≤ Vtilde := integral_nonneg fun J ↦ wrSupSq_nonneg hM J
      have hV_le_Vt :
          (∫ τ : Equiv.Perm (Fin n), worSupSq hm X τ ∂μ) ≤ Vtilde :=
        integral_worSupSq_le_integral_wrSupSq hm hM
      rcases hVt_nn.eq_or_lt with hVt0 | hVt_pos
      · have hemp : {σ : Equiv.Perm (Fin n) |
            (∫ τ : Equiv.Perm (Fin n), worSup hm X τ ∂μ) + t ≤ worSup hm X σ} = ∅ := by
          have hVt0' : (∫ J : Fin m → Fin n, wrSupSq X J ∂wrMeasure n m) = 0 := hVt0.symm
          rw [integral_wrMeasure, mul_eq_zero, inv_eq_zero,
            or_iff_right (pow_ne_zero m (Nat.cast_ne_zero.mpr hn_pos.ne'))] at hVt0'
          have hpt0 : ∀ J : Fin m → Fin n, wrSupSq X J = 0 := fun J ↦
            (Finset.sum_eq_zero_iff_of_nonneg fun J' _ ↦ wrSupSq_nonneg hM J').mp hVt0'
              J (Finset.mem_univ J)
          have hZ0 : ∀ σ : Equiv.Perm (Fin n), worSup hm X σ = 0 := by
            intro σ
            let Jσ : Fin m → Fin n := fun k ↦ σ (Fin.castLE hm k)
            rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
            · simp
            · have hle0 : worSup hm X σ ≤ 0 := by
                refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
                rintro _ ⟨x, hx, rfl⟩
                dsimp only
                have hsq0 : ∑ k : Fin m, x (Jσ k) ^ 2 ≤ 0 := by
                  have h1 := sum_sq_le_wrSupSq hM hx Jσ
                  rw [hpt0 Jσ] at h1
                  exact h1
                have hk0 : ∀ k : Fin m, x (Jσ k) = 0 := fun k ↦
                  sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
                    sq_nonneg _).mp (le_antisymm hsq0 (Finset.sum_nonneg fun r _ ↦ sq_nonneg _))
                    k (Finset.mem_univ k))
                simp [Jσ, hk0]
              have hge0 : 0 ≤ worSup hm X σ :=
                (Finset.sum_nonneg fun k _ ↦ by
                  have hsq0 : ∑ r : Fin m, x₀ (Jσ r) ^ 2 ≤ 0 := by
                    have h1 := sum_sq_le_wrSupSq hM hx₀ Jσ
                    rw [hpt0 Jσ] at h1
                    exact h1
                  have hk0 := sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
                    sq_nonneg _).mp (le_antisymm hsq0 (Finset.sum_nonneg fun r _ ↦ sq_nonneg _))
                    k (Finset.mem_univ k))
                  simp [Jσ, hk0]).trans (le_csSup (bddAbove_wrSup_image hM Jσ)
                    ⟨x₀, hx₀, rfl⟩)
              linarith
          ext σ
          simp only [hZ0, integral_zero, zero_add, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_le]
          exact ht_pos
        rw [hemp, measureReal_empty]
        positivity
      · by_cases ht_small : 32 * t < 36 * 46 * Vtilde
        · have hnn_sq : ∀ τ : Equiv.Perm (Fin n), 0 ≤ worSupSq hm X τ := by
            intro τ
            rw [worSupSq_eq_hoeffdingSupSq]
            exact hoeffdingSupSq_nonneg
              (by rintro _ ⟨x, hx, rfl⟩ i j; simp only [repeatRowMatrix_def]
                  split_ifs
                  · exact hM x hx j
                  · simp) τ
          have hV_nn : 0 ≤ ∫ τ : Equiv.Perm (Fin n), worSupSq hm X τ ∂μ :=
            integral_nonneg hnn_sq
          rcases hV_nn.eq_or_lt with hV0 | hV_pos
          · have hemp : {σ : Equiv.Perm (Fin n) |
                (∫ τ : Equiv.Perm (Fin n), worSup hm X τ ∂μ) + t ≤ worSup hm X σ} = ∅ := by
              have hV0' : (∫ τ : Equiv.Perm (Fin n), worSupSq hm X τ ∂μ) = 0 := hV0.symm
              have hpt0 : ∀ τ : Equiv.Perm (Fin n), worSupSq hm X τ = 0 := by
                intro τ
                rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Fintype.card_fin,
                  mul_eq_zero, inv_eq_zero,
                  or_iff_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))] at hV0'
                exact (Finset.sum_eq_zero_iff_of_nonneg fun τ' _ ↦ hnn_sq τ').mp hV0'
                  τ (Finset.mem_univ τ)
              have hZ0 : worSup hm X = fun _ ↦ 0 := by
                ext σ
                rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
                · simp [worSup_def]
                · let Jσ : Fin m → Fin n := fun k ↦ σ (Fin.castLE hm k)
                  have hsq_le : ∀ x ∈ X, ∑ k : Fin m, x (Jσ k) ^ 2 ≤ 0 := by
                    intro x hx
                    have h1 := sum_sq_le_wrSupSq hM hx Jσ
                    have h2 : wrSupSq X Jσ = worSupSq hm X σ := by
                      simp [worSupSq_def, wrSupSq_def, Jσ]
                    rw [h2, hpt0 σ] at h1
                    exact h1
                  have hk0 : ∀ x ∈ X, ∀ k : Fin m, x (Jσ k) = 0 := fun x hx k ↦
                    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
                      sq_nonneg _).mp (le_antisymm (hsq_le x hx)
                        (Finset.sum_nonneg fun r _ ↦ sq_nonneg _)) k (Finset.mem_univ k))
                  refine le_antisymm ?_ ?_
                  · refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
                    rintro _ ⟨x, hx, rfl⟩
                    simp [Jσ, hk0 x hx]
                  · refine (Finset.sum_nonneg fun k _ ↦ ?_).trans
                      (le_csSup (bddAbove_wrSup_image hM Jσ) ⟨x₀, hx₀, rfl⟩)
                    simp [Jσ, hk0 x₀ hx₀]
              ext σ
              simp only [hZ0, integral_zero, zero_add, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
                iff_false, not_le]
              exact ht_pos
            rw [hemp, measureReal_empty]
            positivity
          · have hbern := worSup_bernstein hm hX ht
            have h1 : t ^ 2 / (36 * 46 * Vtilde) ≤
                t ^ 2 / (128 * ∫ τ : Equiv.Perm (Fin n), worSupSq hm X τ ∂μ) :=
              div_le_div_of_nonneg_left (sq_nonneg t) (mul_pos (by norm_num) hV_pos)
                (by linarith)
            have h2 : t ^ 2 / (36 * 46 * Vtilde) ≤ t / 32 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            have hlog : (t / 36) * Real.log (1 + t / (46 * Vtilde)) ≤
                t ^ 2 / (36 * 46 * Vtilde) := by
              have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + t / (46 * Vtilde))
              have hl' : Real.log (1 + t / (46 * Vtilde)) ≤ t / (46 * Vtilde) := by linarith
              calc
                (t / 36) * Real.log (1 + t / (46 * Vtilde))
                    ≤ (t / 36) * (t / (46 * Vtilde)) :=
                      mul_le_mul_of_nonneg_left hl' (by positivity)
                _ = t ^ 2 / (36 * 46 * Vtilde) := by ring
            have hmin : (t / 36) * Real.log (1 + t / (46 * Vtilde)) ≤
                min (t / 32) (t ^ 2 / (128 * ∫ τ : Equiv.Perm (Fin n), worSupSq hm X τ ∂μ)) :=
              le_min (hlog.trans h2) (hlog.trans h1)
            have hexp_le :
                Real.exp (-min (t / 32)
                  (t ^ 2 / (128 * ∫ τ : Equiv.Perm (Fin n), worSupSq hm X τ ∂μ))) ≤
                Real.exp (-(t / 36) * Real.log (1 + t / (46 * Vtilde))) :=
              Real.exp_le_exp.mpr (by linarith)
            have h2le : Real.exp (-(t / 36) * Real.log (1 + t / (46 * Vtilde))) ≤
                2 * Real.exp (-(t / 36) * Real.log (1 + t / (46 * Vtilde))) := by
              linarith [Real.exp_pos (-(t / 36) * Real.log (1 + t / (46 * Vtilde)))]
            exact hbern.trans (hexp_le.trans h2le)
        · push Not at ht_small
          let s : ℝ := (4 / 9 : ℝ) * t
          have hs_pos : 0 < s := by dsimp only [s]; positivity
          have hs_large : 36 * 46 * Vtilde ≤ 72 * s := by
            dsimp only [s]
            linarith
          let L : ℝ := Real.log (1 + (1 / 8 : ℝ) * (s / Vtilde))
          have hL_pos : 0 < L :=
            Real.log_pos (by linarith [show 0 < (1 / 8 : ℝ) * (s / Vtilde) by positivity])
          let ρinv : ℝ := 2 * L
          have hρinv_pos : 0 < ρinv := by dsimp only [ρinv]; positivity
          let ρ : ℝ := ρinv⁻¹
          have hρ_pos : 0 < ρ := inv_pos.mpr hρinv_pos
          let truncDown : (Fin n → ℝ) → (Fin n → ℝ) := fun x j ↦ if |x j| ≤ ρ then x j else 0
          let truncUp : (Fin n → ℝ) → (Fin n → ℝ) := fun x j ↦ if ρ < |x j| then |x j| else 0
          let XDown : Set (Fin n → ℝ) := truncDown '' X
          let XUp : Set (Fin n → ℝ) := truncUp '' X
          let XDownScaled : Set (Fin n → ℝ) := (fun x j ↦ ρinv * truncDown x j) '' X
          have hXDown_Icc : ∀ y ∈ XDownScaled, ∀ j : Fin n, y j ∈ Set.Icc (-1 : ℝ) 1 := by
            rintro _ ⟨x, _, rfl⟩ j
            dsimp only [truncDown]
            split_ifs with hle
            · refine abs_le.mp ?_
              rw [abs_mul, abs_of_pos hρinv_pos]
              calc
                ρinv * |x j| ≤ ρinv * ρ := mul_le_mul_of_nonneg_left hle hρinv_pos.le
                _ = 1 := mul_inv_cancel₀ hρinv_pos.ne'
            · simp
          have hXUp_Icc : ∀ y ∈ XUp, ∀ j : Fin n, y j ∈ Set.Icc (0 : ℝ) 1 := by
            rintro _ ⟨x, hx, rfl⟩ j
            dsimp only [truncUp]
            split_ifs with hgt
            · exact ⟨abs_nonneg _, hM x hx j⟩
            · exact ⟨le_rfl, zero_le_one⟩
          have hZ_le_sum : ∀ σ : Equiv.Perm (Fin n),
              worSup hm X σ ≤ worSup hm XDown σ + worSup hm XUp σ := by
            intro σ
            rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
            · simp [XDown, XUp]
            · refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
              rintro _ ⟨x, hx, rfl⟩
              dsimp only
              have hpt : (∑ k : Fin m, x (σ (Fin.castLE hm k))) ≤
                  (∑ k : Fin m, truncDown x (σ (Fin.castLE hm k))) +
                    (∑ k : Fin m, truncUp x (σ (Fin.castLE hm k))) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_le_sum fun k _ ↦ ?_
                dsimp only [truncDown, truncUp]
                split_ifs with h1 h2 h2
                · linarith
                · linarith [abs_nonneg (x (σ (Fin.castLE hm k)))]
                · linarith [le_abs_self (x (σ (Fin.castLE hm k)))]
                · exact absurd (lt_of_not_ge h1) h2
              have hDown_bdd : BddAbove
                  ((fun y : Fin n → ℝ ↦ ∑ k : Fin m, y (σ (Fin.castLE hm k))) '' XDown) := by
                refine ⟨(m : ℝ) * ρ, ?_⟩
                rintro _ ⟨_, ⟨y, _, rfl⟩, rfl⟩
                calc
                  ∑ k : Fin m, truncDown y (σ (Fin.castLE hm k))
                      ≤ ∑ _k : Fin m, ρ := by
                        refine Finset.sum_le_sum fun k _ ↦ ?_
                        dsimp only [truncDown]
                        split_ifs with hle
                        · exact (abs_le.mp hle).2
                        · exact hρ_pos.le
                  _ = (m : ℝ) * ρ := by simp
              have hUp_bdd : BddAbove
                  ((fun y : Fin n → ℝ ↦ ∑ k : Fin m, y (σ (Fin.castLE hm k))) '' XUp) := by
                refine ⟨(m : ℝ), ?_⟩
                rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
                calc
                  ∑ k : Fin m, truncUp y (σ (Fin.castLE hm k))
                      ≤ ∑ _k : Fin m, (1 : ℝ) := by
                        refine Finset.sum_le_sum fun k _ ↦ ?_
                        dsimp only [truncUp]
                        split_ifs with hgt
                        · exact hM y hy _
                        · exact zero_le_one
                  _ = (m : ℝ) := by simp
              exact hpt.trans (add_le_add
                (le_csSup hDown_bdd ⟨truncDown x, ⟨x, hx, rfl⟩, rfl⟩)
                (le_csSup hUp_bdd ⟨truncUp x, ⟨x, hx, rfl⟩, rfl⟩))
          have hZUp_le_sq : ∀ σ : Equiv.Perm (Fin n),
              worSup hm XUp σ ≤ ρinv * worSupSq hm X σ := by
            intro σ
            rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
            · simp [XUp]
            · refine csSup_le ⟨_, ⟨truncUp x₀, ⟨x₀, hx₀, rfl⟩, rfl⟩⟩ ?_
              rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
              dsimp only
              have hsum_le :
                  (∑ k : Fin m, truncUp x (σ (Fin.castLE hm k))) ≤
                    ρinv * ∑ k : Fin m, x (σ (Fin.castLE hm k)) ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun k _ ↦ ?_
                dsimp only [truncUp]
                split_ifs with hgt
                · have h1 : 1 ≤ ρinv * |x (σ (Fin.castLE hm k))| := by
                    rw [← inv_le_iff_one_le_mul₀' hρinv_pos]
                    exact hgt.le
                  calc
                    |x (σ (Fin.castLE hm k))| = 1 * |x (σ (Fin.castLE hm k))| := (one_mul _).symm
                    _ ≤ (ρinv * |x (σ (Fin.castLE hm k))|) * |x (σ (Fin.castLE hm k))| :=
                          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
                    _ = ρinv * x (σ (Fin.castLE hm k)) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
                · exact mul_nonneg hρinv_pos.le (sq_nonneg _)
              have hsq_bdd : BddAbove
                  ((fun y : Fin n → ℝ ↦ ∑ k : Fin m, y (σ (Fin.castLE hm k)) ^ 2) '' X) := by
                refine ⟨(m : ℝ), ?_⟩
                rintro _ ⟨y, hy, rfl⟩
                calc
                  ∑ k : Fin m, y (σ (Fin.castLE hm k)) ^ 2 ≤ ∑ _k : Fin m, (1 : ℝ) := by
                    refine Finset.sum_le_sum fun k _ ↦ ?_
                    have h1 := hM y hy (σ (Fin.castLE hm k))
                    nlinarith [sq_abs (y (σ (Fin.castLE hm k))),
                      abs_nonneg (y (σ (Fin.castLE hm k)))]
                  _ = (m : ℝ) := by simp
              exact hsum_le.trans (mul_le_mul_of_nonneg_left
                (le_csSup hsq_bdd ⟨x, hx, rfl⟩) hρinv_pos.le)
          have hEZUp_le :
              (∫ τ : Equiv.Perm (Fin n), worSup hm XUp τ ∂μ) ≤ ρinv * Vtilde := by
            have h1 := integral_mono (Equiv.Perm.integrable_uniformMeasure _)
              (Equiv.Perm.integrable_uniformMeasure _) hZUp_le_sq
            rw [integral_const_mul] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left hV_le_Vt hρinv_pos.le)
          have hEZDown_sub_le :
              (∫ τ : Equiv.Perm (Fin n), worSup hm XDown τ ∂μ) -
                (∫ τ : Equiv.Perm (Fin n), worSup hm X τ ∂μ) ≤ (1 / 4 : ℝ) * s := by
            have hpt : ∀ τ : Equiv.Perm (Fin n),
                worSup hm XDown τ - worSup hm X τ ≤ worSup hm XUp τ := by
              intro τ
              rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
              · simp [XDown, XUp]
              · rw [sub_le_iff_le_add]
                refine csSup_le ⟨_, ⟨truncDown x₀, ⟨x₀, hx₀, rfl⟩, rfl⟩⟩ ?_
                rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
                dsimp only
                have h1 : (∑ k : Fin m, truncDown x (τ (Fin.castLE hm k))) ≤
                    (∑ k : Fin m, x (τ (Fin.castLE hm k))) +
                      (∑ k : Fin m, truncUp x (τ (Fin.castLE hm k))) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_le_sum fun k _ ↦ ?_
                  dsimp only [truncDown, truncUp]
                  split_ifs with h1 h2 h2
                  · linarith
                  · linarith [abs_nonneg (x (τ (Fin.castLE hm k)))]
                  · linarith [neg_abs_le (x (τ (Fin.castLE hm k)))]
                  · exact absurd (lt_of_not_ge h1) h2
                have hX_bdd : BddAbove
                    ((fun y : Fin n → ℝ ↦ ∑ k : Fin m, y (τ (Fin.castLE hm k))) '' X) := by
                  refine ⟨(m : ℝ), ?_⟩
                  rintro _ ⟨y, hy, rfl⟩
                  calc
                    ∑ k : Fin m, y (τ (Fin.castLE hm k)) ≤ ∑ _k : Fin m, (1 : ℝ) :=
                      Finset.sum_le_sum fun k _ ↦ (hX y hy _).2
                    _ = (m : ℝ) := by simp
                have hUp_bdd : BddAbove
                    ((fun y : Fin n → ℝ ↦ ∑ k : Fin m, y (τ (Fin.castLE hm k))) '' XUp) := by
                  refine ⟨(m : ℝ), ?_⟩
                  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
                  calc
                    ∑ k : Fin m, truncUp y (τ (Fin.castLE hm k)) ≤ ∑ _k : Fin m, (1 : ℝ) := by
                      refine Finset.sum_le_sum fun k _ ↦ ?_
                      dsimp only [truncUp]
                      split_ifs with hgt
                      · exact hM y hy _
                      · exact zero_le_one
                    _ = (m : ℝ) := by simp
                have h1x : (∑ k : Fin m, x (τ (Fin.castLE hm k))) ≤ worSup hm X τ :=
                  le_csSup hX_bdd ⟨x, hx, rfl⟩
                have h2x : (∑ k : Fin m, truncUp x (τ (Fin.castLE hm k))) ≤ worSup hm XUp τ :=
                  le_csSup hUp_bdd ⟨truncUp x, ⟨x, hx, rfl⟩, rfl⟩
                linarith [h1, h1x, h2x]
            have hint := integral_mono (Equiv.Perm.integrable_uniformMeasure _)
              (Equiv.Perm.integrable_uniformMeasure _) hpt
            rw [integral_sub (Equiv.Perm.integrable_uniformMeasure _)
              (Equiv.Perm.integrable_uniformMeasure _)] at hint
            have hL_le : L ≤ (1 / 8 : ℝ) * (s / Vtilde) := by
              have h1 := Real.log_le_sub_one_of_pos
                (by positivity : 0 < 1 + (1 / 8 : ℝ) * (s / Vtilde))
              dsimp only [L]
              linarith
            have hprod : ρinv * Vtilde ≤ (1 / 4 : ℝ) * s := by
              calc
                ρinv * Vtilde = 2 * L * Vtilde := rfl
                _ ≤ 2 * ((1 / 8 : ℝ) * (s / Vtilde)) * Vtilde := by gcongr
                _ = (1 / 4 : ℝ) * s := by field_simp [hVt_pos.ne']; ring
            exact hint.trans (hEZUp_le.trans hprod)
          have htail_down :
              μ.real {σ : Equiv.Perm (Fin n) |
                (∫ τ : Equiv.Perm (Fin n), worSup hm XDown τ ∂μ) + s ≤ worSup hm XDown σ} ≤
                Real.exp (-(t / 36) * Real.log (1 + t / (46 * Vtilde))) := by
            have hscale' : ∀ σ : Equiv.Perm (Fin n),
                worSup hm XDownScaled σ = ρinv * worSup hm XDown σ := by
              intro σ
              rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
              · simp [XDownScaled, XDown]
              · have hset_eq :
                    ((fun y : Fin n → ℝ ↦ ∑ k : Fin m, y (σ (Fin.castLE hm k))) '' XDownScaled) =
                      (fun z : ℝ ↦ ρinv * z) ''
                        ((fun y : Fin n → ℝ ↦ ∑ k : Fin m, y (σ (Fin.castLE hm k))) '' XDown) := by
                  ext z
                  simp only [XDownScaled, XDown, Set.image_image, Set.mem_image, Finset.mul_sum]
                simp only [worSup_def]
                rw [hset_eq]
                have hub : ∀ z' ∈ ((fun y : Fin n → ℝ ↦
                    ∑ k : Fin m, y (σ (Fin.castLE hm k))) '' XDown), z' ≤ (m : ℝ) * ρ := by
                  rintro _ ⟨_, ⟨y, _, rfl⟩, rfl⟩
                  calc
                    ∑ k : Fin m, truncDown y (σ (Fin.castLE hm k))
                        ≤ ∑ _k : Fin m, ρ := by
                          refine Finset.sum_le_sum fun k _ ↦ ?_
                          dsimp only [truncDown]
                          split_ifs with hle
                          · exact (abs_le.mp hle).2
                          · exact hρ_pos.le
                    _ = (m : ℝ) * ρ := by simp
                have hbnd : BddAbove
                    ((fun y : Fin n → ℝ ↦ ∑ k : Fin m, y (σ (Fin.castLE hm k))) '' XDown) :=
                  ⟨(m : ℝ) * ρ, hub⟩
                have hne : ((fun y : Fin n → ℝ ↦
                    ∑ k : Fin m, y (σ (Fin.castLE hm k))) '' XDown).Nonempty :=
                  ⟨_, ⟨truncDown x₀, ⟨x₀, hx₀, rfl⟩, rfl⟩⟩
                exact le_antisymm
                  (csSup_le (hne.image _) (by
                    rintro _ ⟨z, hz, rfl⟩
                    exact mul_le_mul_of_nonneg_left (le_csSup hbnd hz) hρinv_pos.le))
                  (by
                    have hbnd_img : BddAbove
                        ((fun z : ℝ ↦ ρinv * z) ''
                          ((fun y : Fin n → ℝ ↦
                            ∑ k : Fin m, y (σ (Fin.castLE hm k))) '' XDown)) := by
                      refine ⟨ρinv * ((m : ℝ) * ρ), ?_⟩
                      rintro _ ⟨z', hz', rfl⟩
                      exact mul_le_mul_of_nonneg_left (hub z' hz') hρinv_pos.le
                    rw [← le_div_iff₀' hρinv_pos]
                    refine csSup_le hne ?_
                    intro z hz
                    rw [le_div_iff₀' hρinv_pos]
                    exact le_csSup hbnd_img ⟨z, hz, rfl⟩)
            have hset_eq :
                {σ : Equiv.Perm (Fin n) |
                  (∫ τ : Equiv.Perm (Fin n), worSup hm XDown τ ∂μ) + s ≤ worSup hm XDown σ} =
                {σ : Equiv.Perm (Fin n) |
                  (∫ τ : Equiv.Perm (Fin n), worSup hm XDownScaled τ ∂μ) + ρinv * s ≤
                    worSup hm XDownScaled σ} := by
              ext σ
              simp only [Set.mem_ofPred_eq, hscale', integral_const_mul, ← mul_add]
              exact (mul_le_mul_iff_of_pos_left hρinv_pos).symm
            rw [hset_eq]
            have hnn_sq : ∀ τ : Equiv.Perm (Fin n), 0 ≤ worSupSq hm XDownScaled τ := by
              intro τ
              rw [worSupSq_eq_hoeffdingSupSq]
              exact hoeffdingSupSq_nonneg
                (by rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ i j; simp only [repeatRowMatrix_def]
                    split_ifs
                    · have hmem := hXDown_Icc _ ⟨x, hx, rfl⟩ j
                      exact abs_le.mpr ⟨hmem.1, hmem.2⟩
                    · simp) τ
            have hVdown_nn : 0 ≤ ∫ τ : Equiv.Perm (Fin n), worSupSq hm XDownScaled τ ∂μ :=
              integral_nonneg hnn_sq
            rcases hVdown_nn.eq_or_lt with hV0 | hV_pos
            · have hpt0 : ∀ τ : Equiv.Perm (Fin n), worSupSq hm XDownScaled τ = 0 := by
                intro τ
                have hint0 : (∫ τ' : Equiv.Perm (Fin n), worSupSq hm XDownScaled τ' ∂μ) = 0 :=
                  hV0.symm
                rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Fintype.card_fin,
                  mul_eq_zero, inv_eq_zero,
                  or_iff_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))] at hint0
                exact (Finset.sum_eq_zero_iff_of_nonneg fun τ' _ ↦ hnn_sq τ').mp hint0
                  τ (Finset.mem_univ τ)
              have hZ0 : ∀ σ : Equiv.Perm (Fin n), worSup hm XDownScaled σ = 0 := by
                intro σ
                rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
                · simp [XDownScaled]
                · have hM' : ∀ y ∈ XDownScaled, ∀ j : Fin n, |y j| ≤ 1 := fun y hy j ↦
                    abs_le.mpr ⟨(hXDown_Icc y hy j).1, (hXDown_Icc y hy j).2⟩
                  have hle0 : worSup hm XDownScaled σ ≤ 0 := by
                    refine csSup_le ⟨_, ⟨_, ⟨x₀, hx₀, rfl⟩, rfl⟩⟩ ?_
                    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
                    dsimp only
                    have hsq0 : ∑ k : Fin m,
                        (ρinv * truncDown x (σ (Fin.castLE hm k))) ^ 2 ≤ 0 := by
                      have h1 :
                          (∑ k : Fin m,
                            (ρinv * truncDown x (σ (Fin.castLE hm k))) ^ 2) ≤
                              worSupSq hm XDownScaled σ :=
                        sum_sq_le_wrSupSq hM' ⟨x, hx, rfl⟩ (fun k ↦ σ (Fin.castLE hm k))
                      rwa [hpt0 σ] at h1
                    have hk0 : ∀ k : Fin m, ρinv * truncDown x (σ (Fin.castLE hm k)) = 0 :=
                      fun k ↦ sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
                        sq_nonneg _).mp
                        (le_antisymm hsq0 (Finset.sum_nonneg fun r _ ↦ sq_nonneg _))
                        k (Finset.mem_univ k))
                    simp [hk0]
                  have hge0 : 0 ≤ worSup hm XDownScaled σ := by
                    have hsq0 : ∑ k : Fin m,
                        (ρinv * truncDown x₀ (σ (Fin.castLE hm k))) ^ 2 ≤ 0 := by
                      have h1 :
                          (∑ k : Fin m,
                            (ρinv * truncDown x₀ (σ (Fin.castLE hm k))) ^ 2) ≤
                              worSupSq hm XDownScaled σ :=
                        sum_sq_le_wrSupSq hM' ⟨x₀, hx₀, rfl⟩
                          (fun k ↦ σ (Fin.castLE hm k))
                      rwa [hpt0 σ] at h1
                    have hk0 : ∀ k : Fin m, ρinv * truncDown x₀ (σ (Fin.castLE hm k)) = 0 :=
                      fun k ↦ sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
                        sq_nonneg _).mp
                        (le_antisymm hsq0 (Finset.sum_nonneg fun r _ ↦ sq_nonneg _))
                        k (Finset.mem_univ k))
                    have hbnd : BddAbove
                        ((fun y : Fin n → ℝ ↦ ∑ k : Fin m, y (σ (Fin.castLE hm k))) ''
                          XDownScaled) := by
                      refine ⟨(m : ℝ), ?_⟩
                      rintro _ ⟨y, hy, rfl⟩
                      calc
                        ∑ k : Fin m, y (σ (Fin.castLE hm k)) ≤ ∑ _k : Fin m, (1 : ℝ) :=
                          Finset.sum_le_sum fun k _ ↦ (hXDown_Icc y hy _).2
                        _ = (m : ℝ) := by simp
                    have h0eq : (∑ k : Fin m, ρinv * truncDown x₀ (σ (Fin.castLE hm k))) = 0 := by
                      simp [hk0]
                    rw [← h0eq]
                    exact le_csSup hbnd ⟨_, ⟨x₀, hx₀, rfl⟩, rfl⟩
                  linarith
              have hemp :
                  {σ : Equiv.Perm (Fin n) |
                    (∫ τ : Equiv.Perm (Fin n), worSup hm XDownScaled τ ∂μ) + ρinv * s ≤
                      worSup hm XDownScaled σ} = ∅ := by
                ext σ
                simp only [hZ0, integral_zero, zero_add, Set.mem_ofPred_eq,
                  Set.mem_empty_iff_false, iff_false, not_le]
                positivity
              rw [hemp, measureReal_empty]
              exact Real.exp_nonneg _
            · have hb := worSup_bernstein hm hXDown_Icc
                (t := ρinv * s) (mul_nonneg hρinv_pos.le hs_pos.le)
              have hsq_bound :
                  (∫ τ : Equiv.Perm (Fin n), worSupSq hm XDownScaled τ ∂μ) ≤
                    ρinv ^ 2 * Vtilde := by
                have hpt : ∀ τ : Equiv.Perm (Fin n),
                    worSupSq hm XDownScaled τ ≤ ρinv ^ 2 * worSupSq hm X τ := by
                  intro τ
                  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
                  · simp [XDownScaled]
                  · refine csSup_le ⟨_, ⟨_, ⟨x₀, hx₀, rfl⟩, rfl⟩⟩ ?_
                    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
                    dsimp only
                    have h1 :
                        (∑ k : Fin m, (ρinv * truncDown x (τ (Fin.castLE hm k))) ^ 2) ≤
                          ρinv ^ 2 * ∑ k : Fin m, x (τ (Fin.castLE hm k)) ^ 2 := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_le_sum fun k _ ↦ ?_
                      dsimp only [truncDown]
                      split_ifs
                      · ring_nf; rfl
                      · simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
                          zero_pow]
                        positivity
                    have hsq_bdd : BddAbove
                        ((fun y : Fin n → ℝ ↦ ∑ k : Fin m, y (τ (Fin.castLE hm k)) ^ 2) '' X) := by
                      refine ⟨(m : ℝ), ?_⟩
                      rintro _ ⟨y, hy, rfl⟩
                      calc
                        ∑ k : Fin m, y (τ (Fin.castLE hm k)) ^ 2 ≤ ∑ _k : Fin m, (1 : ℝ) := by
                          refine Finset.sum_le_sum fun k _ ↦ ?_
                          have h1 := hM y hy (τ (Fin.castLE hm k))
                          nlinarith [sq_abs (y (τ (Fin.castLE hm k))),
                            abs_nonneg (y (τ (Fin.castLE hm k)))]
                        _ = (m : ℝ) := by simp
                    exact h1.trans (mul_le_mul_of_nonneg_left
                      (le_csSup hsq_bdd ⟨x, hx, rfl⟩) (sq_nonneg ρinv))
                have hint := integral_mono (Equiv.Perm.integrable_uniformMeasure _)
                  (Equiv.Perm.integrable_uniformMeasure _) hpt
                rw [integral_const_mul] at hint
                exact hint.trans (mul_le_mul_of_nonneg_left hV_le_Vt (sq_nonneg ρinv))
              have hexp_le :
                  Real.exp (-min (ρinv * s / 32)
                    ((ρinv * s) ^ 2 /
                      (128 * ∫ τ : Equiv.Perm (Fin n), worSupSq hm XDownScaled τ ∂μ))) ≤
                  Real.exp (-(ρinv * s / 32)) := by
                refine Real.exp_le_exp.mpr (neg_le_neg (le_min le_rfl ?_))
                have hL_le : L ≤ (1 / 8 : ℝ) * (s / Vtilde) := by
                  have h1 := Real.log_le_sub_one_of_pos
                    (by positivity : 0 < 1 + (1 / 8 : ℝ) * (s / Vtilde))
                  dsimp only [L]
                  linarith
                have h1 : ρinv * s / 32 ≤ (ρinv * s) ^ 2 / (128 * (ρinv ^ 2 * Vtilde)) := by
                  have h4 : 4 * ρinv * Vtilde ≤ s := by
                    calc
                      4 * ρinv * Vtilde = 8 * L * Vtilde := by dsimp only [ρinv]; ring
                      _ ≤ 8 * ((1 / 8 : ℝ) * (s / Vtilde)) * Vtilde := by gcongr
                      _ = s := by field_simp [hVt_pos.ne']
                  calc
                    ρinv * s / 32
                        = (ρinv ^ 2 * s ^ 2) / (32 * ρinv * s) := by
                            field_simp [hρinv_pos.ne', hs_pos.ne']
                    _ ≤ (ρinv * s) ^ 2 / (128 * (ρinv ^ 2 * Vtilde)) := by
                          have heq_num : (ρinv * s) ^ 2 = ρinv ^ 2 * s ^ 2 := by ring
                          rw [heq_num]
                          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
                            (by nlinarith)
                exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (mul_le_mul_of_nonneg_left hsq_bound (by norm_num)))
              have hexp_cmp :
                  (t / 36) * Real.log (1 + t / (46 * Vtilde)) ≤ ρinv * s / 32 := by
                have harg_le : 1 + t / (46 * Vtilde) ≤ 1 + (1 / 8 : ℝ) * (s / Vtilde) := by
                  have h1 : t / (46 * Vtilde) ≤ (1 / 8 : ℝ) * (s / Vtilde) := by
                    have hmul : 8 * t ≤ 46 * s := by dsimp only [s]; linarith
                    rw [div_le_iff₀ (by positivity)]
                    calc
                      t = (8 * t) / 8 := by ring
                      _ ≤ (46 * s) / 8 := by gcongr
                      _ = (1 / 8 : ℝ) * (s / Vtilde) * (46 * Vtilde) := by
                            field_simp [hVt_pos.ne']
                  linarith
                have hlog_le : Real.log (1 + t / (46 * Vtilde)) ≤ L :=
                  Real.log_le_log (by positivity) harg_le
                have hcoeff : t / 36 ≤ (1 / 16 : ℝ) * s := by
                  dsimp only [s]
                  linarith
                have hprod : ρinv * s / 32 = ((1 / 16 : ℝ) * s) * L := by
                  dsimp only [ρinv]
                  ring
                rw [hprod]
                exact mul_le_mul hcoeff hlog_le
                  (Real.log_nonneg (by linarith [show 0 < t / (46 * Vtilde) by positivity]))
                  (by positivity)
              exact hb.trans (hexp_le.trans (Real.exp_le_exp.mpr (by linarith)))
          have htail_up :
              μ.real {σ : Equiv.Perm (Fin n) | s ≤ worSup hm XUp σ} ≤
                Real.exp (-(t / 36) * Real.log (1 + t / (46 * Vtilde))) := by
            let lam : ℝ := (1 / 8 : ℝ) * L
            have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
            have hworUp_nn : ∀ σ : Equiv.Perm (Fin n), 0 ≤ worSup hm XUp σ := by
              intro σ
              rw [worSup_eq_hoeffdingSup]
              exact hoeffdingSup_nonneg_of_mem_Icc_zero_one
                (by rintro _ ⟨y, hy, rfl⟩ i j; simp only [repeatRowMatrix_def]
                    split_ifs
                    · exact hXUp_Icc y hy j
                    · simp) σ
            have hmgf_up :
                Real.log (∫ σ : Equiv.Perm (Fin n), Real.exp (lam * worSup hm XUp σ) ∂μ) ≤
                  (1 / 16 : ℝ) * Real.exp (8 * lam) *
                    ∫ J : Fin m → Fin n, wrSup XUp J ∂wrMeasure n m := by
              have hconv : ConvexOn ℝ Set.univ (fun z : ℝ ↦ Real.exp (lam * z)) := by
                refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
                have hc := convexOn_exp.2 (Set.mem_univ (lam * x))
                  (Set.mem_univ (lam * y)) ha hb hab
                convert hc using 2
                ring
              have hmono : Monotone (fun z : ℝ ↦ Real.exp (lam * z)) := fun a b hab ↦
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hlam_pos.le)
              have hcomp := hoeffding_convex_increasing_worSup_le_wrSup hm
                (fun y hy j ↦ abs_le.mpr ⟨by linarith [(hXUp_Icc y hy j).1], (hXUp_Icc y hy j).2⟩)
                hconv hmono
              have hpos_int :
                  0 < ∫ σ : Equiv.Perm (Fin n), Real.exp (lam * worSup hm XUp σ) ∂μ := by
                have h1 : (∫ _σ : Equiv.Perm (Fin n), (1 : ℝ) ∂μ) ≤
                    ∫ σ : Equiv.Perm (Fin n), Real.exp (lam * worSup hm XUp σ) ∂μ :=
                  integral_mono (integrable_const 1) (Equiv.Perm.integrable_uniformMeasure _)
                    fun σ ↦ Real.one_le_exp (mul_nonneg hlam_pos.le (hworUp_nn σ))
                exact zero_lt_one.trans_le (by simpa [integral_const, probReal_univ] using h1)
              exact (Real.log_le_log hpos_int hcomp).trans
                (wrSup_log_mgf_le_of_mem_Icc_zero_one hXUp_Icc hlam_pos.le)
            have hEwrUp :
                (∫ J : Fin m → Fin n, wrSup XUp J ∂wrMeasure n m) ≤ ρinv * Vtilde := by
              have hpt : ∀ J : Fin m → Fin n, wrSup XUp J ≤ ρinv * wrSupSq X J := by
                intro J
                rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
                · simp [XUp]
                · refine csSup_le ⟨_, ⟨truncUp x₀, ⟨x₀, hx₀, rfl⟩, rfl⟩⟩ ?_
                  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
                  dsimp only
                  have h1 : (∑ k : Fin m, truncUp x (J k)) ≤ ρinv * ∑ k : Fin m, x (J k) ^ 2 := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_le_sum fun k _ ↦ ?_
                    dsimp only [truncUp]
                    split_ifs with hgt
                    · have h1 : 1 ≤ ρinv * |x (J k)| := by
                        rw [← inv_le_iff_one_le_mul₀' hρinv_pos]
                        exact hgt.le
                      calc
                        |x (J k)| = 1 * |x (J k)| := (one_mul _).symm
                        _ ≤ (ρinv * |x (J k)|) * |x (J k)| :=
                              mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
                        _ = ρinv * x (J k) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
                    · exact mul_nonneg hρinv_pos.le (sq_nonneg _)
                  exact h1.trans (mul_le_mul_of_nonneg_left
                    (sum_sq_le_wrSupSq hM hx J) hρinv_pos.le)
              have hint := integral_mono (integrable_wrMeasure _) (integrable_wrMeasure _) hpt
              rw [integral_const_mul] at hint
              exact hint
            have hmarkov :
                μ.real {σ : Equiv.Perm (Fin n) | s ≤ worSup hm XUp σ} ≤
                  Real.exp (-lam * s +
                    Real.log (∫ σ : Equiv.Perm (Fin n), Real.exp (lam * worSup hm XUp σ) ∂μ)) := by
              have h1 := mul_meas_ge_le_integral_of_nonneg (μ := μ)
                (f := fun σ : Equiv.Perm (Fin n) ↦ Real.exp (lam * worSup hm XUp σ))
                (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
                (Equiv.Perm.integrable_uniformMeasure _) (Real.exp (lam * s))
              have hset : {σ : Equiv.Perm (Fin n) | Real.exp (lam * s) ≤
                  Real.exp (lam * worSup hm XUp σ)} =
                  {σ : Equiv.Perm (Fin n) | s ≤ worSup hm XUp σ} := by
                ext σ
                simp only [Set.mem_ofPred_eq, Real.exp_le_exp]
                exact mul_le_mul_iff_of_pos_left hlam_pos
              rw [hset] at h1
              have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-lam * s)).le
              have hcancel : Real.exp (-lam * s) * Real.exp (lam * s) = 1 := by
                rw [← Real.exp_add]
                simp
              rw [← mul_assoc, hcancel, one_mul] at hmul
              have hpos_int :
                  0 < ∫ σ : Equiv.Perm (Fin n), Real.exp (lam * worSup hm XUp σ) ∂μ := by
                have h1' : (∫ _σ : Equiv.Perm (Fin n), (1 : ℝ) ∂μ) ≤
                    ∫ σ : Equiv.Perm (Fin n), Real.exp (lam * worSup hm XUp σ) ∂μ :=
                  integral_mono (integrable_const 1) (Equiv.Perm.integrable_uniformMeasure _)
                    fun σ ↦ Real.one_le_exp (mul_nonneg hlam_pos.le (hworUp_nn σ))
                exact zero_lt_one.trans_le (by simpa [integral_const, probReal_univ] using h1')
              rw [Real.exp_add, Real.exp_log hpos_int]
              exact hmul
            have hexp8lam : Real.exp (8 * lam) = 1 + (1 / 8 : ℝ) * (s / Vtilde) := by
              have h8 : 8 * lam = L := by dsimp only [lam]; ring
              rw [h8, Real.exp_log (by positivity)]
            have hbound_exp :
                -lam * s +
                  (1 / 16 : ℝ) * Real.exp (8 * lam) *
                    ∫ J : Fin m → Fin n, wrSup XUp J ∂wrMeasure n m ≤
                -(t / 36) * Real.log (1 + t / (46 * Vtilde)) := by
              have h1 :
                  (1 / 16 : ℝ) * Real.exp (8 * lam) *
                    ∫ J : Fin m → Fin n, wrSup XUp J ∂wrMeasure n m ≤
                  (1 / 16 : ℝ) * (1 + (1 / 8 : ℝ) * (s / Vtilde)) * (ρinv * Vtilde) := by
                rw [hexp8lam]
                exact mul_le_mul_of_nonneg_left hEwrUp (by positivity)
              have h2 :
                  (1 / 16 : ℝ) * (1 + (1 / 8 : ℝ) * (s / Vtilde)) * (ρinv * Vtilde) ≤
                    (1 / 16 : ℝ) * s * L := by
                have hV_le : Vtilde ≤ (1 / 23 : ℝ) * s := by
                  have hnum : 36 * 46 = 72 * 23 := by norm_num
                  linarith
                calc
                  (1 / 16 : ℝ) * (1 + (1 / 8 : ℝ) * (s / Vtilde)) * (ρinv * Vtilde)
                      = (1 / 8 : ℝ) * (Vtilde + (1 / 8 : ℝ) * s) * L := by
                          dsimp only [ρinv]
                          field_simp [hVt_pos.ne']
                          ring
                  _ ≤ (1 / 8 : ℝ) * ((1 / 23 : ℝ) * s + (1 / 8 : ℝ) * s) * L := by gcongr
                  _ ≤ (1 / 16 : ℝ) * s * L := by nlinarith [mul_pos hs_pos hL_pos]
              have hdiff : -lam * s + (1 / 16 : ℝ) * s * L = -((1 / 16 : ℝ) * s * L) := by
                dsimp only [lam]
                ring
              have harg_le : 1 + t / (46 * Vtilde) ≤ 1 + (1 / 8 : ℝ) * (s / Vtilde) := by
                have h1' : t / (46 * Vtilde) ≤ (1 / 8 : ℝ) * (s / Vtilde) := by
                  have hmul : 8 * t ≤ 46 * s := by dsimp only [s]; linarith
                  rw [div_le_iff₀ (by positivity)]
                  calc
                    t = (8 * t) / 8 := by ring
                    _ ≤ (46 * s) / 8 := by gcongr
                    _ = (1 / 8 : ℝ) * (s / Vtilde) * (46 * Vtilde) := by
                          field_simp [hVt_pos.ne']
                linarith
              have hlog_le : Real.log (1 + t / (46 * Vtilde)) ≤ L :=
                Real.log_le_log (by positivity) harg_le
              have hcoeff : t / 36 ≤ (1 / 16 : ℝ) * s := by
                dsimp only [s]
                linarith
              have hprod : (t / 36) * Real.log (1 + t / (46 * Vtilde)) ≤ (1 / 16 : ℝ) * s * L := by
                have h1' := mul_le_mul hcoeff hlog_le
                  (Real.log_nonneg (by linarith [show 0 < t / (46 * Vtilde) by positivity]))
                  (by positivity)
                linarith
              linarith
            exact hmarkov.trans (Real.exp_le_exp.mpr (by linarith [hmgf_up, hbound_exp]))
          have hsub_union :
              {σ : Equiv.Perm (Fin n) |
                (∫ τ : Equiv.Perm (Fin n), worSup hm X τ ∂μ) + t ≤ worSup hm X σ} ⊆
                {σ : Equiv.Perm (Fin n) |
                  (∫ τ : Equiv.Perm (Fin n), worSup hm XDown τ ∂μ) + s ≤ worSup hm XDown σ} ∪
                {σ : Equiv.Perm (Fin n) | s ≤ worSup hm XUp σ} := by
            intro σ hσ
            simp only [Set.mem_ofPred_eq, Set.mem_union] at hσ ⊢
            by_contra hnot
            push Not at hnot
            have h1 := hZ_le_sum σ
            have h2 : (9 / 4 : ℝ) * s = t := by dsimp only [s]; ring
            linarith [hEZDown_sub_le, hnot.1, hnot.2]
          have hunion := (measureReal_mono hsub_union (measure_ne_top μ _)).trans
            (measureReal_union_le _ _)
          linarith

end WorBennett

end Papers.arxiv_2301_03096
