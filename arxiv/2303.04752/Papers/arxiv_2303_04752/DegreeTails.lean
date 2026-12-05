module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alice Contat, Nicolas Curien, Perrine Lacroix, Etienne Lasalle, and Vincent Rivoirard,
"Eve, Adam and the Preferential Attachment Tree", arXiv:2303.04752,
https://arxiv.org/abs/2303.04752 (also published in Probability Theory and Related Fields, 2024,
DOI: https://doi.org/10.1007/s00440-023-01253-1). Original paper copyright (c) 2023 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2303_04752.Distributions

import PaperLib.Probability.Concentration.Cantelli
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.GeneralizedGamma.Moments

/-!
# Tail Bounds and Paley–Zygmund Estimates for Vertex Limiting Degrees

Analytic estimates from Section 3.1 of *Eve, Adam and the Preferential Attachment Tree*
(`arXiv:2303.04752`), proved under standard Lean axioms:

1. **Stretched-exponential upper tail (`\label{eq:limitstep1}`)**:
   `target_limit_degree_tail_le` (for `i ≥ 2`) and `target_limit_degree_tail_le_one` (for `i = 1`),
   showing `P(D_i ≥ A / √i) ≤ Cst * exp (-A^(2/3))` for all `A > 8`.
2. **Conditional Paley–Zygmund lower bound (Section 3.1, lines 548–552)**:
   `target_cond_limit_degree_paley_zygmund`, showing that conditionally on `d_i(k) = m` with
   `m ≥ (A / √i) * (√π * α_k)`, the limiting degree exceeds `A / (4 √i)` with probability at
   least `1 / 8`.

## Main declarations

- `Papers.«arxiv-2303.04752».target_limit_degree_tail_le`,
  `Papers.«arxiv-2303.04752».target_limit_degree_tail_le_one`,
  `Papers.«arxiv-2303.04752».target_cond_limit_degree_paley_zygmund`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_04752

open MeasureTheory ProbabilityTheory Real Set Filter Finset
open scoped ENNReal NNReal

private theorem nat_pow_sub_one_le_exp_two_mul_gamma {i : ℕ} (hi : 1 ≤ i) :
    (i : ℝ) ^ (i - 1) ≤ Real.exp (2 * (i : ℝ)) * Real.Gamma ((i : ℝ) - 1 / 2) := by
  induction i, hi using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one, tsub_self, pow_zero, mul_one]
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf, Real.Gamma_one_half_eq]
    have h1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have h2 : (1 : ℝ) ≤ Real.sqrt Real.pi := by
      rw [Real.le_sqrt zero_le_one Real.pi_pos.le]
      linarith [Real.two_le_pi]
    nlinarith
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hk_half : (0 : ℝ) < (k : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
      linarith
    have hgamma_succ : Real.Gamma (((k + 1 : ℕ) : ℝ) - 1 / 2) =
        ((k : ℝ) - 1 / 2) * Real.Gamma ((k : ℝ) - 1 / 2) := by
      have harg : ((k + 1 : ℕ) : ℝ) - 1 / 2 = ((k : ℝ) - 1 / 2) + 1 := by push_cast; ring
      rw [harg, Real.Gamma_add_one hk_half.ne']
    have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    rw [hsub, hgamma_succ]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · norm_num
      rw [Real.Gamma_one_half_eq]
      have h1 : (4 : ℝ) ≤ Real.exp 4 := by
        have h2 : (2 : ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (1 : ℝ)
          have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have h2 : (1 : ℝ) ≤ Real.sqrt Real.pi := by
        rw [Real.le_sqrt zero_le_one Real.pi_pos.le]
        linarith [Real.two_le_pi]
      nlinarith
    · have hk2_real : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.2 hk2
      have hpow_split : ((k + 1 : ℕ) : ℝ) ^ k =
          (k : ℝ) ^ (k - 1) * (((k : ℝ) + 1) * (1 + 1 / (k : ℝ)) ^ (k - 1)) := by
        have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
        have hdiv : (k : ℝ) + 1 = (k : ℝ) * (1 + 1 / (k : ℝ)) := by
          field_simp [hk_pos.ne']
        calc
          ((k + 1 : ℕ) : ℝ) ^ k
              = ((k + 1 : ℕ) : ℝ) ^ ((k - 1) + 1) := by congr 1
          _ = ((k + 1 : ℕ) : ℝ) ^ (k - 1) * ((k + 1 : ℕ) : ℝ) := pow_succ _ _
          _ = ((k : ℝ) * (1 + 1 / (k : ℝ))) ^ (k - 1) * ((k : ℝ) + 1) := by
                push_cast
                rw [hdiv]
          _ = (k : ℝ) ^ (k - 1) * (((k : ℝ) + 1) * (1 + 1 / (k : ℝ)) ^ (k - 1)) := by
                rw [mul_pow]; ring
      have hexp_step : ((k : ℝ) + 1) * (1 + 1 / (k : ℝ)) ^ (k - 1) ≤
          Real.exp 2 * ((k : ℝ) - 1 / 2) := by
        have h1 : (1 + 1 / (k : ℝ)) ^ (k - 1) ≤ Real.exp (((k - 1 : ℕ) : ℝ) / (k : ℝ)) := by
          calc
            (1 + 1 / (k : ℝ)) ^ (k - 1) ≤ (Real.exp (1 / (k : ℝ))) ^ (k - 1) :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (k : ℝ))]) _
            _ = Real.exp (((k - 1 : ℕ) : ℝ) * (1 / (k : ℝ))) := (Real.exp_nat_mul _ _).symm
            _ = Real.exp (((k - 1 : ℕ) : ℝ) / (k : ℝ)) := by ring_nf
        have h2 : ((k : ℝ) + 1) / ((k : ℝ) - 1 / 2) ≤ Real.exp ((3 / 2) / ((k : ℝ) - 1 / 2)) := by
          have hrew : ((k : ℝ) + 1) / ((k : ℝ) - 1 / 2) = 1 + (3 / 2) / ((k : ℝ) - 1 / 2) := by
            rw [one_add_div hk_half.ne', div_left_inj₀ hk_half.ne']
            ring
          rw [hrew]
          linarith [Real.add_one_le_exp ((3 / 2) / ((k : ℝ) - 1 / 2))]
        have hsum_le : ((k - 1 : ℕ) : ℝ) / (k : ℝ) + (3 / 2) / ((k : ℝ) - 1 / 2) ≤ 2 := by
          rw [Nat.cast_sub hk, Nat.cast_one, div_add_div _ _ hk_pos.ne' hk_half.ne',
            div_le_iff₀ (mul_pos hk_pos hk_half)]
          nlinarith
        have hprod_le : (((k : ℝ) + 1) / ((k : ℝ) - 1 / 2)) * (1 + 1 / (k : ℝ)) ^ (k - 1) ≤
            Real.exp 2 := by
          calc
            (((k : ℝ) + 1) / ((k : ℝ) - 1 / 2)) * (1 + 1 / (k : ℝ)) ^ (k - 1)
                ≤ Real.exp ((3 / 2) / ((k : ℝ) - 1 / 2)) *
                    Real.exp (((k - 1 : ℕ) : ℝ) / (k : ℝ)) := by gcongr
            _ = Real.exp (((k - 1 : ℕ) : ℝ) / (k : ℝ) + (3 / 2) / ((k : ℝ) - 1 / 2)) := by
                  rw [← Real.exp_add, add_comm]
            _ ≤ Real.exp 2 := Real.exp_le_exp.2 hsum_le
        refine (div_le_iff₀ hk_half).1 ?_
        have hcomm : ((k : ℝ) + 1) * (1 + 1 / (k : ℝ)) ^ (k - 1) / ((k : ℝ) - 1 / 2) =
            (((k : ℝ) + 1) / ((k : ℝ) - 1 / 2)) * (1 + 1 / (k : ℝ)) ^ (k - 1) := by ring
        rw [hcomm]
        exact hprod_le
      calc
        ((k + 1 : ℕ) : ℝ) ^ k
            = (k : ℝ) ^ (k - 1) * (((k : ℝ) + 1) * (1 + 1 / (k : ℝ)) ^ (k - 1)) := hpow_split
        _ ≤ (Real.exp (2 * (k : ℝ)) * Real.Gamma ((k : ℝ) - 1 / 2)) *
              (Real.exp 2 * ((k : ℝ) - 1 / 2)) := by gcongr
        _ = Real.exp (2 * ((k + 1 : ℕ) : ℝ)) *
              (((k : ℝ) - 1 / 2) * Real.Gamma ((k : ℝ) - 1 / 2)) := by
              have hexp_comb : Real.exp (2 * ((k + 1 : ℕ) : ℝ)) =
                  Real.exp (2 * (k : ℝ)) * Real.exp 2 := by
                rw [← Real.exp_add]
                congr 1
                push_cast
                ring
              rw [hexp_comb]
              ring

private theorem betaMeasure_tail_one_sub_le {i : ℕ} {v : ℝ} (hi : 2 ≤ i) (hv : 0 < v) :
    (betaMeasure (2 * (i : ℝ) - 3) 1).real {b : ℝ | v / (i : ℝ) ≤ 1 - b} ≤
      Real.exp (-v / 2) := by
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.2 (by omega)
  have hi2 : (2 : ℝ) ≤ i := Nat.ofNat_le_cast.2 hi
  have ha_beta : 0 < 2 * (i : ℝ) - 3 := by linarith
  have hb_beta : (0 : ℝ) < 1 := zero_lt_one
  let _ := isProbabilityMeasureBeta ha_beta hb_beta
  let _ := isProbabilityMeasureBeta hb_beta ha_beta
  have hmap_sub : (betaMeasure (2 * (i : ℝ) - 3) 1).real {b : ℝ | v / (i : ℝ) ≤ 1 - b} =
      (betaMeasure 1 (2 * (i : ℝ) - 3)).real (Set.Ici (v / (i : ℝ))) := by
    have hmap := TauCeti.Probability.betaMeasure_map_one_sub (2 * (i : ℝ) - 3) 1
    simp only [measureReal_def]
    rw [← hmap, Measure.map_apply (by fun_prop : Measurable fun x : ℝ ↦ 1 - x) measurableSet_Ici]
    rfl
  rw [hmap_sub]
  rcases le_or_gt 1 (v / (i : ℝ)) with hvi | hvi
  · have hnull : (betaMeasure 1 (2 * (i : ℝ) - 3)) (Set.Ici (v / (i : ℝ))) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_)
        (ae_iff.1 (TauCeti.Probability.ae_mem_Ioo_betaMeasure 1 (2 * (i : ℝ) - 3)))
      simp only [Set.mem_ofPred_eq, Set.mem_Ioo, not_and_or, not_lt]
      exact Or.inr (hvi.trans (Set.mem_Ici.1 hx))
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact Real.exp_nonneg _
  · rw [← integral_indicator_one measurableSet_Ici, integral_betaMeasure_one_beta ha_beta]
    have hsplit : Set.Ioc (0 : ℝ) 1 = Set.Ioo (0 : ℝ) (v / (i : ℝ)) ∪ Set.Icc (v / (i : ℝ)) 1 := by
      ext x
      simp only [Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_Icc]
      constructor
      · intro hx
        rcases le_or_gt (v / (i : ℝ)) x with hle | hlt
        · exact Or.inr ⟨hle, hx.2⟩
        · exact Or.inl ⟨hx.1, hlt⟩
      · rintro (hx | hx)
        · exact ⟨hx.1, hx.2.le.trans hvi.le⟩
        · exact ⟨lt_of_lt_of_le (by positivity) hx.1, hx.2⟩
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) (v / (i : ℝ))) (Set.Icc (v / (i : ℝ)) 1) :=
      Set.disjoint_left.2 fun _ hx1 hx2 ↦ not_lt.2 hx2.1 hx1.2
    have hpow_rew : ∀ x : ℝ,
        (2 * (i : ℝ) - 3) * (1 - x) ^ (2 * (i : ℝ) - 3 - 1) =
          (2 * (i : ℝ) - 3) * (1 - x) ^ (2 * i - 4) := by
      intro x
      have hexp : 2 * (i : ℝ) - 3 - 1 = ((2 * i - 4 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hexp, Real.rpow_natCast]
    have hmeas_ind : Measurable fun x : ℝ ↦
        (2 * (i : ℝ) - 3) * (1 - x) ^ (2 * i - 4) *
          (Set.Ici (v / (i : ℝ))).indicator (1 : ℝ → ℝ) x :=
      (by fun_prop : Measurable fun x : ℝ ↦ (2 * (i : ℝ) - 3) * (1 - x) ^ (2 * i - 4)).mul
        (measurable_const.indicator measurableSet_Ici)
    have hint_on : IntegrableOn
        (fun x : ℝ ↦ (2 * (i : ℝ) - 3) * (1 - x) ^ (2 * i - 4) *
          (Set.Ici (v / (i : ℝ))).indicator (1 : ℝ → ℝ) x)
        (Set.Ioc (0 : ℝ) 1) := by
      refine Integrable.mono' (g := fun x : ℝ ↦ (2 * (i : ℝ) - 3) * (1 - x) ^ (2 * i - 4))
        ((by fun_prop :
          Continuous fun x : ℝ ↦ (2 * (i : ℝ) - 3) * (1 - x) ^ (2 * i - 4)).integrableOn_Ioc)
        hmeas_ind.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_)
      have hnonneg : 0 ≤ (2 * (i : ℝ) - 3) * (1 - x) ^ (2 * i - 4) :=
        mul_nonneg ha_beta.le (pow_nonneg (by linarith [hx.2]) _)
      by_cases hxi : x ∈ Set.Ici (v / (i : ℝ))
      · simp only [Set.indicator_of_mem hxi, Pi.one_apply, mul_one, Real.norm_eq_abs,
          abs_of_nonneg hnonneg, le_refl]
      · simp [Set.indicator_of_notMem hxi, hnonneg]
    have hcongr_main : (∫ x in Set.Ioc (0 : ℝ) 1,
        (2 * (i : ℝ) - 3) * (1 - x) ^ (2 * (i : ℝ) - 3 - 1) *
          (Set.Ici (v / (i : ℝ))).indicator (1 : ℝ → ℝ) x) =
        ∫ x in Set.Ioc (0 : ℝ) 1,
          (2 * (i : ℝ) - 3) * (1 - x) ^ (2 * i - 4) *
            (Set.Ici (v / (i : ℝ))).indicator (1 : ℝ → ℝ) x := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      rw [hpow_rew x]
    rw [hcongr_main, hsplit, setIntegral_union hdisj measurableSet_Icc
      (hint_on.mono_set (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right hvi.le)))
      (hint_on.mono_set (fun x hx ↦ ⟨lt_of_lt_of_le (by positivity) hx.1, hx.2⟩))]
    have hleft : (∫ x in Set.Ioo (0 : ℝ) (v / (i : ℝ)),
        (2 * (i : ℝ) - 3) * (1 - x) ^ (2 * i - 4) *
          (Set.Ici (v / (i : ℝ))).indicator (1 : ℝ → ℝ) x) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rw [Set.indicator_of_notMem (Set.notMem_Ici.2 hx.2), mul_zero]
    have hright : (∫ x in Set.Icc (v / (i : ℝ)) 1,
        (2 * (i : ℝ) - 3) * (1 - x) ^ (2 * i - 4) *
          (Set.Ici (v / (i : ℝ))).indicator (1 : ℝ → ℝ) x) =
        ∫ x in (v / (i : ℝ))..1, (2 * (i : ℝ) - 3) * (1 - x) ^ (2 * i - 4) := by
      rw [intervalIntegral.integral_of_le hvi.le, ← setIntegral_congr_set Ioc_ae_eq_Icc]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      simp [Set.indicator_of_mem (Set.mem_Ici.2 hx.1.le)]
    rw [hleft, hright, zero_add]
    have hderiv : ∀ x ∈ Set.uIcc (v / (i : ℝ)) 1,
        HasDerivAt (fun s : ℝ ↦ -((1 - s) ^ (2 * i - 3)))
          ((2 * (i : ℝ) - 3) * (1 - x) ^ (2 * i - 4)) x := by
      intro x _
      have hsub_d : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have hneg_d := (hsub_d.pow (2 * i - 3)).neg
      have hidx : 2 * i - 3 - 1 = 2 * i - 4 := by omega
      have hcast : ((2 * i - 3 : ℕ) : ℝ) = 2 * (i : ℝ) - 3 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hidx, hcast] at hneg_d
      convert hneg_d using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow _)).intervalIntegrable
        _ _)]
    have hne_exp : 2 * i - 3 ≠ 0 := by omega
    simp only [sub_self, ne_eq, hne_exp, not_false_eq_true, zero_pow, neg_zero, sub_neg_eq_add,
      zero_add]
    have h1_sub_le : 1 - v / (i : ℝ) ≤ Real.exp (-(v / (i : ℝ))) := by
      linarith [Real.add_one_le_exp (-(v / (i : ℝ)))]
    have hpow_le : (1 - v / (i : ℝ)) ^ (2 * i - 3) ≤
        Real.exp (-v * ((2 * (i : ℝ) - 3) / (i : ℝ))) := by
      calc
        (1 - v / (i : ℝ)) ^ (2 * i - 3)
            ≤ (Real.exp (-(v / (i : ℝ)))) ^ (2 * i - 3) :=
              pow_le_pow_left₀ (by linarith) h1_sub_le _
        _ = Real.exp (((2 * i - 3 : ℕ) : ℝ) * -(v / (i : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-v * ((2 * (i : ℝ) - 3) / (i : ℝ))) := by
              congr 1
              rw [Nat.cast_sub (by omega)]
              push_cast
              field_simp [hi_pos.ne']
    refine hpow_le.trans (Real.exp_le_exp.2 ?_)
    have hratio : (1 / 2 : ℝ) ≤ (2 * (i : ℝ) - 3) / (i : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hi_pos]
      linarith
    nlinarith

private theorem ggMeasure_tail_ge_le {i : ℕ} {u v : ℝ} (hi : 2 ≤ i) (hu : 2 < u) (hv : v = u ^ 2) :
    (ggMeasure (2 * (i : ℝ) - 1) 2).real (Set.Ici (u * Real.sqrt i)) ≤ 8 * Real.exp (-v) := by
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.2 (by omega)
  have hi2 : (2 : ℝ) ≤ i := Nat.ofNat_le_cast.2 hi
  have hu_gg : 0 < 2 * (i : ℝ) - 1 := by linarith
  have hu_pos : 0 < u := by linarith
  have hv_gt4 : 4 < v := by nlinarith
  let _ := isProbabilityMeasure_ggMeasure hu_gg zero_lt_two
  let x₀ : ℝ := u * Real.sqrt i
  have hx₀_pos : 0 < x₀ := mul_pos hu_pos (Real.sqrt_pos.2 hi_pos)
  have hx₀_ge : 2 * Real.sqrt i ≤ x₀ := by dsimp [x₀]; nlinarith [Real.sqrt_pos.2 hi_pos]
  have hx₀_sq : x₀ ^ 2 = v * (i : ℝ) := by
    dsimp [x₀]
    rw [mul_pow, Real.sq_sqrt hi_pos.le, hv]
  have hgamma_arg : (2 * (i : ℝ) - 1) / 2 = (i : ℝ) - 1 / 2 := by ring
  have hgamma_pos : 0 < Real.Gamma ((i : ℝ) - 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  let K : ℝ := (2 / Real.Gamma ((i : ℝ) - 1 / 2)) * x₀ ^ (2 * i - 2) * Real.exp (-x₀ ^ 2 + 4 * x₀)
  have hK_nn : 0 ≤ K := by positivity
  have hpt : ∀ x ∈ Set.Ioi x₀, ggPDFReal (2 * (i : ℝ) - 1) 2 x ≤ K * Real.exp (-4 * x) := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hx₀_pos hx
    rw [ggPDFReal_of_pos hu_gg zero_lt_two hx_pos, hgamma_arg]
    have hexp_nat : 2 * (i : ℝ) - 1 - 1 = ((2 * i - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hexp_nat, Real.rpow_natCast, Real.rpow_two]
    let t : ℝ := x - x₀
    have ht_nn : 0 ≤ t := by dsimp [t]; linarith [show x₀ < x from hx]
    have hx_eq : x = x₀ + t := by dsimp [t]; ring
    have hquad : x₀ ^ 2 + 4 * Real.sqrt i * t ≤ x ^ 2 := by
      rw [hx_eq]
      have h1 : x₀ ^ 2 + 2 * x₀ * t ≤ (x₀ + t) ^ 2 := by nlinarith
      have h2 : 4 * Real.sqrt i * t ≤ 2 * x₀ * t := by nlinarith
      linarith
    have hpow_ratio : x ^ (2 * i - 2) ≤ x₀ ^ (2 * i - 2) * Real.exp (Real.sqrt i * t) := by
      have h1 : x / x₀ ≤ Real.exp (t / (2 * Real.sqrt i)) := by
        have hrew : x / x₀ = 1 + t / x₀ := by rw [hx_eq, add_div, div_self hx₀_pos.ne']
        have hdiv_le : t / x₀ ≤ t / (2 * Real.sqrt i) :=
          div_le_div_of_nonneg_left ht_nn (by positivity) hx₀_ge
        calc
          x / x₀ = 1 + t / x₀ := hrew
          _ ≤ 1 + t / (2 * Real.sqrt i) := by linarith
          _ ≤ Real.exp (t / (2 * Real.sqrt i)) := by
                linarith [Real.add_one_le_exp (t / (2 * Real.sqrt i))]
      have h2 : (x / x₀) ^ (2 * i - 2) ≤ Real.exp (Real.sqrt i * t) := by
        calc
          (x / x₀) ^ (2 * i - 2)
              ≤ (Real.exp (t / (2 * Real.sqrt i))) ^ (2 * i - 2) :=
                pow_le_pow_left₀ (by positivity) h1 _
          _ = Real.exp (((2 * i - 2 : ℕ) : ℝ) * (t / (2 * Real.sqrt i))) :=
                (Real.exp_nat_mul _ _).symm
          _ ≤ Real.exp (Real.sqrt i * t) := by
                refine Real.exp_le_exp.2 ?_
                rw [Nat.cast_sub (by omega)]
                push_cast
                have hrt_pos : 0 < Real.sqrt i := Real.sqrt_pos.2 hi_pos
                have hrt_sq : Real.sqrt i * Real.sqrt i = (i : ℝ) := Real.mul_self_sqrt hi_pos.le
                rw [mul_div_assoc', div_le_iff₀ (by positivity)]
                nlinarith
      rw [div_pow, div_le_iff₀ (pow_pos hx₀_pos _)] at h2
      linarith
    have h3sqrt : 4 ≤ 3 * Real.sqrt i := by
      have hsq : (4 : ℝ) ^ 2 ≤ (3 * Real.sqrt i) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hi_pos.le]
        nlinarith
      nlinarith [Real.sqrt_nonneg i]
    have hexp_split : Real.exp (-x₀ ^ 2 - 4 * t) =
        Real.exp (-x₀ ^ 2 + 4 * x₀) * Real.exp (-4 * x) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [t]
      ring
    calc
      2 / Real.Gamma ((i : ℝ) - 1 / 2) * x ^ (2 * i - 2) * Real.exp (-x ^ 2)
          ≤ 2 / Real.Gamma ((i : ℝ) - 1 / 2) *
              (x₀ ^ (2 * i - 2) * Real.exp (Real.sqrt i * t)) *
              Real.exp (-(x₀ ^ 2 + 4 * Real.sqrt i * t)) := by gcongr
      _ = (2 / Real.Gamma ((i : ℝ) - 1 / 2) * x₀ ^ (2 * i - 2)) *
            (Real.exp (Real.sqrt i * t) * Real.exp (-(x₀ ^ 2 + 4 * Real.sqrt i * t))) := by ring
      _ = (2 / Real.Gamma ((i : ℝ) - 1 / 2) * x₀ ^ (2 * i - 2)) *
            Real.exp (-x₀ ^ 2 - 3 * Real.sqrt i * t) := by
            rw [← Real.exp_add]
            ring_nf
      _ ≤ (2 / Real.Gamma ((i : ℝ) - 1 / 2) * x₀ ^ (2 * i - 2)) *
            Real.exp (-x₀ ^ 2 - 4 * t) := by gcongr
      _ = K * Real.exp (-4 * x) := by
            rw [hexp_split]
            dsimp [K]
            ring
  have hdom_int : IntegrableOn (fun x : ℝ ↦ K * Real.exp (-4 * x)) (Set.Ioi x₀) :=
    (integrableOn_exp_mul_Ioi (by norm_num) x₀).const_mul K
  have hpdf_int : IntegrableOn (ggPDFReal (2 * (i : ℝ) - 1) 2) (Set.Ioi x₀) :=
    Integrable.mono' hdom_int ((measurable_ggPDFReal _ _).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
        rw [Real.norm_of_nonneg (ggPDFReal_nonneg _ _ x)]
        exact hpt x hx)
  rw [measureReal_def, ggMeasure_eq_withDensity, withDensity_apply _ measurableSet_Ici,
    setLIntegral_congr Ioi_ae_eq_Ici.symm,
    ← ofReal_integral_eq_lintegral_ofReal hpdf_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ ggPDFReal_nonneg _ _ x),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ ggPDFReal_nonneg _ _ x)]
  have hint_le : (∫ x in Set.Ioi x₀, ggPDFReal (2 * (i : ℝ) - 1) 2 x) ≤
      K * ((1 / 4) * Real.exp (-4 * x₀)) := by
    calc
      ∫ x in Set.Ioi x₀, ggPDFReal (2 * (i : ℝ) - 1) 2 x
          ≤ ∫ x in Set.Ioi x₀, K * Real.exp (-4 * x) :=
            setIntegral_mono_on hpdf_int hdom_int measurableSet_Ioi hpt
      _ = K * ∫ x in Set.Ioi x₀, Real.exp (-4 * x) := integral_const_mul _ _
      _ = K * ((1 / 4) * Real.exp (-4 * x₀)) := by
            rw [integral_exp_mul_Ioi (by norm_num) x₀]
            ring
  have hexp_cancel :
      Real.exp (-x₀ ^ 2 + 4 * x₀) * Real.exp (-4 * x₀) = Real.exp (-v * (i : ℝ)) := by
    rw [← Real.exp_add, hx₀_sq]
    ring_nf
  have hx₀_pow : x₀ ^ (2 * i - 2) = v ^ (i - 1) * (i : ℝ) ^ (i - 1) := by
    have hidx : 2 * i - 2 = 2 * (i - 1) := by omega
    rw [hidx, pow_mul, hx₀_sq, mul_pow]
  have hstirling := nat_pow_sub_one_le_exp_two_mul_gamma (i := i) (by omega)
  have hve2 : v * Real.exp 2 ≤ Real.exp v := by
    have hv_div : v / 4 ≤ Real.exp (v - 4) := by linarith [Real.add_one_le_exp (v - 4)]
    have h4e2 : 4 * Real.exp 2 ≤ Real.exp 4 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h4_le : (4 : ℝ) ≤ Real.exp 2 := by nlinarith
      have he4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
      nlinarith
    calc
      v * Real.exp 2 = (v / 4) * (4 * Real.exp 2) := by ring
      _ ≤ Real.exp (v - 4) * Real.exp 4 := by gcongr
      _ = Real.exp v := by rw [← Real.exp_add]; ring_nf
  have he2_le16 : Real.exp 2 ≤ 16 := by
    have hhalf_inv : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hhalf_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) (Real.exp_pos _)] at hhalf_inv
      linarith
    have he1 : Real.exp 1 ≤ 4 := by
      have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 : ℝ)]
  have hK_eval : K * ((1 / 4) * Real.exp (-4 * x₀)) ≤ 8 * Real.exp (-v) := by
    dsimp [K]
    calc
      2 / Real.Gamma ((i : ℝ) - 1 / 2) * x₀ ^ (2 * i - 2) * Real.exp (-x₀ ^ 2 + 4 * x₀) *
          ((1 / 4) * Real.exp (-4 * x₀))
          = (1 / (2 * Real.Gamma ((i : ℝ) - 1 / 2))) *
              (v ^ (i - 1) * (i : ℝ) ^ (i - 1)) *
              (Real.exp (-x₀ ^ 2 + 4 * x₀) * Real.exp (-4 * x₀)) := by
            rw [hx₀_pow]
            ring
      _ = (1 / (2 * Real.Gamma ((i : ℝ) - 1 / 2))) *
            (v ^ (i - 1) * (i : ℝ) ^ (i - 1)) * Real.exp (-v * (i : ℝ)) := by
            rw [hexp_cancel]
      _ ≤ (1 / (2 * Real.Gamma ((i : ℝ) - 1 / 2))) *
            (v ^ (i - 1) * (Real.exp (2 * (i : ℝ)) * Real.Gamma ((i : ℝ) - 1 / 2))) *
            Real.exp (-v * (i : ℝ)) := by gcongr
      _ = (Real.exp 2 / 2) * ((v * Real.exp 2) ^ (i - 1) * Real.exp (-v * (i : ℝ))) := by
            have hexp_i : Real.exp (2 * (i : ℝ)) = Real.exp 2 * (Real.exp 2) ^ (i - 1) := by
              rw [← Real.exp_nat_mul, ← Real.exp_add]
              congr 1
              rw [Nat.cast_sub (by omega)]
              push_cast
              ring
            rw [hexp_i, mul_pow]
            field_simp [hgamma_pos.ne']
      _ ≤ (Real.exp 2 / 2) * ((Real.exp v) ^ (i - 1) * Real.exp (-v * (i : ℝ))) := by gcongr
      _ = (Real.exp 2 / 2) * Real.exp (-v) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 2
            rw [Nat.cast_sub (by omega)]
            push_cast
            ring
      _ ≤ 8 * Real.exp (-v) := by
            have hexp_nn : 0 ≤ Real.exp (-v) := Real.exp_nonneg _
            nlinarith
  exact hint_le.trans hK_eval

/-- Stretched-exponential upper-tail bound (`\label{eq:limitstep1}`) for the limiting degree
`D_i ~ (1 - B_{i-1}) * Z_i` where `B_{i-1} ~ β(2i - 3, 1)` and `Z_i ~ GG(2i - 1, 2)` for `i ≥ 2`. -/
theorem target_limit_degree_tail_le :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (i : ℕ) (A : ℝ), 2 ≤ i → 8 < A →
      ((betaMeasure (2 * (i : ℝ) - 3) 1).prod (ggMeasure (2 * (i : ℝ) - 1) 2)).real
        {p : ℝ × ℝ | A / Real.sqrt i ≤ (1 - p.1) * p.2} ≤
        Cst * Real.exp (-(A ^ ((2 : ℝ) / 3) / 4)) := by
  refine ⟨9, by norm_num, fun i A hi hA ↦ ?_⟩
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.2 (by omega)
  have hi2 : (2 : ℝ) ≤ i := Nat.ofNat_le_cast.2 hi
  have ha_beta : 0 < 2 * (i : ℝ) - 3 := by linarith
  have hb_beta : (0 : ℝ) < 1 := zero_lt_one
  have hu_gg : 0 < 2 * (i : ℝ) - 1 := by linarith
  let _ := isProbabilityMeasureBeta ha_beta hb_beta
  let _ := isProbabilityMeasure_ggMeasure hu_gg zero_lt_two
  have hA_pos : 0 < A := by linarith
  let u : ℝ := A ^ ((1 : ℝ) / 3)
  let v : ℝ := (1 / 2) * A ^ ((2 : ℝ) / 3)
  have hu_gt2 : 2 < u := by
    have h8 : (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      norm_num
    rw [h8]
    exact Real.rpow_lt_rpow (by norm_num) hA (by positivity)
  have hv_sq : 2 * v = u ^ 2 := by
    dsimp [u, v]
    have hpow : (A ^ ((1 : ℝ) / 3)) ^ 2 = A ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hA_pos.le]
      norm_num
    nlinarith
  have hv_pos : 0 < v := by dsimp [v]; positivity
  have huv_eq : u * v = (1 / 2) * A := by
    dsimp [u, v]
    have hpow : A ^ ((1 : ℝ) / 3) * A ^ ((2 : ℝ) / 3) = A := by
      rw [← Real.rpow_add hA_pos]
      norm_num
    calc
      A ^ ((1 : ℝ) / 3) * ((1 / 2) * A ^ ((2 : ℝ) / 3))
          = (1 / 2) * (A ^ ((1 : ℝ) / 3) * A ^ ((2 : ℝ) / 3)) := by ring
      _ = (1 / 2) * A := by rw [hpow]
  let μ := (betaMeasure (2 * (i : ℝ) - 3) 1).prod (ggMeasure (2 * (i : ℝ) - 1) 2)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | A / Real.sqrt i ≤ (1 - p.1) * p.2}
  let S₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | u * Real.sqrt i ≤ p.2}
  let S₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | v / (i : ℝ) ≤ 1 - p.1}
  have hS_sub : ∀ᵐ p : ℝ × ℝ ∂μ, p ∈ S → p ∈ S₁ ∪ S₂ := by
    have hae_b : ∀ᵐ p : ℝ × ℝ ∂μ, p.1 ∈ Set.Icc (0 : ℝ) 1 :=
      MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (TauCeti.Probability.ae_mem_Icc_betaMeasure _ _)
    have hae_z : ∀ᵐ p : ℝ × ℝ ∂μ, 0 < p.2 :=
      MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_pos_ggMeasure _ _)
    filter_upwards [hae_b, hae_z] with p hb hz hpS
    by_cases h1 : u * Real.sqrt i ≤ p.2
    · exact Or.inl h1
    · refine Or.inr ?_
      push Not at h1
      by_contra h2
      dsimp [S₂] at h2
      rw [not_le] at h2
      have h0_sub : 0 ≤ 1 - p.1 := by linarith [hb.2]
      have hprod : (1 - p.1) * p.2 < (v / (i : ℝ)) * (u * Real.sqrt i) := by
        calc
          (1 - p.1) * p.2 ≤ (1 - p.1) * (u * Real.sqrt i) := by gcongr
          _ < (v / (i : ℝ)) * (u * Real.sqrt i) := by gcongr
      have hrhs : (v / (i : ℝ)) * (u * Real.sqrt i) = ((1 / 2) * A) / Real.sqrt i := by
        have hsq : Real.sqrt i * Real.sqrt i = (i : ℝ) := Real.mul_self_sqrt hi_pos.le
        calc
          (v / (i : ℝ)) * (u * Real.sqrt i)
              = ((u * v) * Real.sqrt i) / (Real.sqrt i * Real.sqrt i) := by rw [hsq]; ring
          _ = ((1 / 2) * A) / Real.sqrt i := by
                rw [huv_eq]
                field_simp [(Real.sqrt_pos.2 hi_pos).ne']
      have hA_le : ((1 / 2) * A) / Real.sqrt i ≤ A / Real.sqrt i := by
        gcongr
        linarith
      have hpS' : A / Real.sqrt i ≤ (1 - p.1) * p.2 := hpS
      linarith
  have hS1_eq : μ.real S₁ = (ggMeasure (2 * (i : ℝ) - 1) 2).real (Set.Ici (u * Real.sqrt i)) := by
    have hpre : S₁ = Prod.snd ⁻¹' Set.Ici (u * Real.sqrt i) := rfl
    simp only [measureReal_def]
    rw [hpre, ← Measure.map_apply measurable_snd measurableSet_Ici,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hS2_eq :
      μ.real S₂ = (betaMeasure (2 * (i : ℝ) - 3) 1).real {b : ℝ | v / (i : ℝ) ≤ 1 - b} := by
    have hpre : S₂ = Prod.fst ⁻¹' {b : ℝ | v / (i : ℝ) ≤ 1 - b} := rfl
    simp only [measureReal_def]
    rw [hpre, ← Measure.map_apply measurable_fst
      (measurableSet_le measurable_const (by fun_prop)), Measure.map_fst_prod,
      measure_univ, one_smul]
  have hv_half : -v / 2 = -(A ^ ((2 : ℝ) / 3) / 4) := by dsimp [v]; ring
  have h1 : μ.real S₁ ≤ 8 * Real.exp (-(A ^ ((2 : ℝ) / 3) / 4)) := by
    have hgg := hS1_eq ▸ ggMeasure_tail_ge_le hi hu_gt2 hv_sq
    have hexp_le : Real.exp (-(2 * v)) ≤ Real.exp (-(A ^ ((2 : ℝ) / 3) / 4)) :=
      Real.exp_le_exp.2 (by dsimp [v]; linarith)
    linarith
  have h2 : μ.real S₂ ≤ Real.exp (-(A ^ ((2 : ℝ) / 3) / 4)) := by
    have hb := hS2_eq ▸ betaMeasure_tail_one_sub_le hi hv_pos
    rwa [hv_half] at hb
  have hunion : μ.real S ≤ μ.real S₁ + μ.real S₂ :=
    (ENNReal.toReal_mono (measure_ne_top μ (S₁ ∪ S₂)) (measure_mono_ae hS_sub)).trans
      (measureReal_union_le S₁ S₂)
  linarith

/-- Stretched-exponential upper-tail bound (`\label{eq:limitstep1}`) for `i = 1`, where
`D_1 ~ (1 - B_{(1, 2)}) * Z_2` with `B_{(1, 2)} ~ β(1, 1)` and `Z_2 ~ GG(3, 2)`. -/
theorem target_limit_degree_tail_le_one {A : ℝ} (hA : 8 < A) :
    ((betaMeasure 1 1).prod (ggMeasure 3 2)).real
      {p : ℝ × ℝ | A / Real.sqrt 1 ≤ (1 - p.1) * p.2} ≤
      9 * Real.exp (-(A ^ ((2 : ℝ) / 3) / 4)) := by
  have hA_pos : 0 < A := by linarith
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have h3 : (0 : ℝ) < 3 := by norm_num
  let _ := isProbabilityMeasureBeta h1 h1
  let _ := isProbabilityMeasure_ggMeasure h3 zero_lt_two
  let μ := (betaMeasure 1 1).prod (ggMeasure 3 2)
  have hsub : ∀ᵐ p : ℝ × ℝ ∂μ,
      p ∈ {p : ℝ × ℝ | A / Real.sqrt 1 ≤ (1 - p.1) * p.2} →
      p.2 ∈ Set.Ici (A ^ ((1 : ℝ) / 3) * Real.sqrt 2) := by
    have hae_b : ∀ᵐ p : ℝ × ℝ ∂μ, p.1 ∈ Set.Icc (0 : ℝ) 1 :=
      MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (TauCeti.Probability.ae_mem_Icc_betaMeasure 1 1)
    have hae_z : ∀ᵐ p : ℝ × ℝ ∂μ, 0 < p.2 :=
      MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_pos_ggMeasure 3 2)
    filter_upwards [hae_b, hae_z] with p hb hz hpS
    simp only [Real.sqrt_one, div_one] at hpS
    have hprod_le : (1 - p.1) * p.2 ≤ p.2 := by nlinarith [hb.1]
    have hA_le : A ≤ p.2 := hpS.trans hprod_le
    have hu_gt2 : 2 < A ^ ((1 : ℝ) / 3) := by
      have h8 : (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
        norm_num
      rw [h8]
      exact Real.rpow_lt_rpow (by norm_num) hA (by positivity)
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left zero_le_two]
      norm_num
    have hu_le : A ^ ((1 : ℝ) / 3) * Real.sqrt 2 ≤ A := by
      have hA_eq : A = A ^ ((1 : ℝ) / 3) * A ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hA_pos]
        norm_num
      have hv_gt4 : 4 < A ^ ((2 : ℝ) / 3) := by
        have hpow : (A ^ ((1 : ℝ) / 3)) ^ 2 = A ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hA_pos.le]
          norm_num
        nlinarith
      nlinarith [Real.rpow_pos_of_pos hA_pos ((1 : ℝ) / 3)]
    exact Set.mem_Ici.2 (hu_le.trans hA_le)
  have h1_le : μ.real {p : ℝ × ℝ | A / Real.sqrt 1 ≤ (1 - p.1) * p.2} ≤
      (ggMeasure 3 2).real (Set.Ici (A ^ ((1 : ℝ) / 3) * Real.sqrt 2)) := by
    have hmap_eq : (ggMeasure 3 2).real (Set.Ici (A ^ ((1 : ℝ) / 3) * Real.sqrt 2)) =
        μ.real (Prod.snd ⁻¹' Set.Ici (A ^ ((1 : ℝ) / 3) * Real.sqrt 2)) := by
      simp only [measureReal_def]
      rw [← Measure.map_apply (measurable_snd (α := ℝ) (β := ℝ)) measurableSet_Ici,
        Measure.map_snd_prod, measure_univ, one_smul]
    rw [hmap_eq]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)
  have hu_gt2 : 2 < A ^ ((1 : ℝ) / 3) := by
    have h8 : (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      norm_num
    rw [h8]
    exact Real.rpow_lt_rpow (by norm_num) hA (by positivity)
  have hv_sq : A ^ ((2 : ℝ) / 3) = (A ^ ((1 : ℝ) / 3)) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_mul hA_pos.le]
    norm_num
  have hgg := ggMeasure_tail_ge_le (i := 2) le_rfl hu_gt2 hv_sq
  have hgg' : (ggMeasure 3 2).real (Set.Ici (A ^ ((1 : ℝ) / 3) * Real.sqrt 2)) ≤
      8 * Real.exp (-(A ^ ((2 : ℝ) / 3))) := by
    convert hgg using 2
    norm_num
  have hexp_le : Real.exp (-(A ^ ((2 : ℝ) / 3))) ≤ Real.exp (-(A ^ ((2 : ℝ) / 3) / 4)) :=
    Real.exp_le_exp.2 (by linarith [Real.rpow_pos_of_pos hA_pos ((2 : ℝ) / 3)])
  have hexp_nn : 0 ≤ Real.exp (-(A ^ ((2 : ℝ) / 3) / 4)) := Real.exp_nonneg _
  linarith

private theorem baAlpha_mul_gamma_ratio {k : ℕ} (hk : 2 ≤ k) :
    baAlpha k * (Real.Gamma (k : ℝ) / Real.Gamma ((k : ℝ) - 1 / 2)) =
      2 * ((k : ℝ) - 1) / Real.sqrt Real.pi := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [baAlpha_two, one_mul]
    norm_num
    have h32 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
    rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne']
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.2 hm
      linarith
    have hm_half : (0 : ℝ) < (m : ℝ) - 1 / 2 := by linarith
    have hg_num : Real.Gamma ((m + 1 : ℕ) : ℝ) = (m : ℝ) * Real.Gamma (m : ℝ) := by
      push_cast
      exact Real.Gamma_add_one hm_pos.ne'
    have hg_den : Real.Gamma (((m + 1 : ℕ) : ℝ) - 1 / 2) =
        ((m : ℝ) - 1 / 2) * Real.Gamma ((m : ℝ) - 1 / 2) := by
      have harg : ((m + 1 : ℕ) : ℝ) - 1 / 2 = ((m : ℝ) - 1 / 2) + 1 := by push_cast; ring
      rw [harg, Real.Gamma_add_one hm_half.ne']
    rw [baAlpha_succ hm, hg_num, hg_den]
    have hrew : (1 + 1 / (2 * ((m : ℝ) - 1))) * baAlpha m *
        ((m : ℝ) * Real.Gamma (m : ℝ) / (((m : ℝ) - 1 / 2) * Real.Gamma ((m : ℝ) - 1 / 2))) =
        ((1 + 1 / (2 * ((m : ℝ) - 1))) * ((m : ℝ) / ((m : ℝ) - 1 / 2))) *
          (baAlpha m * (Real.Gamma (m : ℝ) / Real.Gamma ((m : ℝ) - 1 / 2))) := by
      field_simp [hm1_pos.ne', hm_half.ne']
    rw [hrew, ih]
    push_cast
    have h2m1_ne : 2 * ((m : ℝ) - 1) ≠ 0 := by linarith
    have h2m1_ne' : (-1 : ℝ) + (m : ℝ) * 2 ≠ 0 := by linarith
    have h2m1_ne'' : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hm1_pos.ne', hm_half.ne', h2m1_ne, h2m1_ne', h2m1_ne'',
      (Real.sqrt_pos.2 Real.pi_pos).ne']
    ring

private theorem gamma_sq_div_gamma_half_ge {k : ℕ} (hk : 2 ≤ k) :
    (2 / 3 : ℝ) ≤
      Real.Gamma (k : ℝ) ^ 2 /
        (Real.Gamma ((k : ℝ) - 1 / 2) * Real.Gamma ((k : ℝ) + 1 / 2)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    norm_num
    have h32 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
    have h52 : (5 : ℝ) / 2 = 3 / 2 + 1 := by norm_num
    rw [h52, Real.Gamma_add_one (by norm_num), h32, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    have hsqrt_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    have hsq_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
    field_simp [hsq_pos.ne']
    nlinarith
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
    have hm_half : (0 : ℝ) < (m : ℝ) - 1 / 2 := by
      have : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.2 hm
      linarith
    have hm_phalf : (0 : ℝ) < (m : ℝ) + 1 / 2 := by linarith
    have hg_m1 : Real.Gamma ((m + 1 : ℕ) : ℝ) = (m : ℝ) * Real.Gamma (m : ℝ) := by
      push_cast
      exact Real.Gamma_add_one hm_pos.ne'
    have hg_mh : Real.Gamma (((m + 1 : ℕ) : ℝ) - 1 / 2) = Real.Gamma ((m : ℝ) + 1 / 2) := by
      congr 1
      push_cast
      ring
    have hg_mph : Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 / 2) =
        ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) := by
      have harg : ((m + 1 : ℕ) : ℝ) + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 := by push_cast; ring
      rw [harg, Real.Gamma_add_one hm_phalf.ne']
    have hg_ph : Real.Gamma ((m : ℝ) + 1 / 2) =
        ((m : ℝ) - 1 / 2) * Real.Gamma ((m : ℝ) - 1 / 2) := by
      have harg : (m : ℝ) + 1 / 2 = ((m : ℝ) - 1 / 2) + 1 := by ring
      rw [harg, Real.Gamma_add_one hm_half.ne']
    rw [hg_m1, hg_mh, hg_mph]
    have hratio_eq : ((m : ℝ) * Real.Gamma (m : ℝ)) ^ 2 /
        (Real.Gamma ((m : ℝ) + 1 / 2) * (((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2))) =
        ((m : ℝ) ^ 2 / (((m : ℝ) - 1 / 2) * ((m : ℝ) + 1 / 2))) *
          (Real.Gamma (m : ℝ) ^ 2 /
            (Real.Gamma ((m : ℝ) - 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2))) := by
      rw [hg_ph]
      have hγ_ne : Real.Gamma ((m : ℝ) - 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos hm_half).ne'
      field_simp [hγ_ne, hm_half.ne', hm_phalf.ne']
    rw [hratio_eq]
    have hge1 : 1 ≤ (m : ℝ) ^ 2 / (((m : ℝ) - 1 / 2) * ((m : ℝ) + 1 / 2)) := by
      rw [one_le_div (mul_pos hm_half hm_phalf)]
      nlinarith
    nlinarith [show (0 : ℝ) ≤ 2 / 3 by norm_num]

/-- Conditional Paley–Zygmund lower bound (Section 3.1, lines 548–552): conditionally on
`d_i(k) = m` with `m ≥ (A / √i) * (√π * α_k)`, the limiting degree exceeds `A / (4 √i)` with
probability at least `1 / 8`. -/
theorem target_cond_limit_degree_paley_zygmund {i k m : ℕ} {A : ℝ}
    (hk : 2 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k) (hm1 : 1 ≤ m) (hmk : m < 2 * (k - 1))
    (hA : 8 < A) (hm_low : (A / Real.sqrt i) * (Real.sqrt Real.pi * baAlpha k) ≤ (m : ℝ)) :
    (1 / 8 : ℝ) ≤
      ((betaMeasure (2 * ((k : ℝ) - 1) - m) m).prod (ggMeasure (2 * (k : ℝ) - 1) 2)).real
        {p : ℝ × ℝ | A / (4 * Real.sqrt i) ≤ (1 - p.1) * p.2} := by
  have _ := hik
  have _ := hA
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.2 hk
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.2 (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hmk_real : (m : ℝ) < 2 * ((k : ℝ) - 1) := by
    have hlt : (m : ℝ) < ((2 * (k - 1) : ℕ) : ℝ) := Nat.cast_lt.2 hmk
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one] at hlt
    exact hlt
  let a : ℝ := 2 * ((k : ℝ) - 1) - m
  let b : ℝ := (m : ℝ)
  let u : ℝ := 2 * (k : ℝ) - 1
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hb_pos : 0 < b := hm_pos
  have hu_pos : 0 < u := by dsimp [u]; linarith
  let _ := isProbabilityMeasureBeta ha_pos hb_pos
  let _ := isProbabilityMeasure_ggMeasure hu_pos zero_lt_two
  let μ := (betaMeasure a b).prod (ggMeasure u 2)
  let X : ℝ × ℝ → ℝ := fun p ↦ (1 - p.1) * p.2
  have hX_meas : Measurable X := by dsimp [X]; fun_prop
  have hmean : ∫ p : ℝ × ℝ, X p ∂μ =
      (b / (2 * ((k : ℝ) - 1))) * (Real.Gamma (k : ℝ) / Real.Gamma ((k : ℝ) - 1 / 2)) := by
    dsimp [X, μ]
    rw [integral_prod_mul (f := fun x : ℝ ↦ 1 - x) (g := fun y : ℝ ↦ y)]
    have h1_pow :
        ∫ x : ℝ, (1 - x) ∂betaMeasure a b = ∫ x : ℝ, (1 - x) ^ (1 : ℕ) ∂betaMeasure a b := by
      simp only [pow_one]
    have hz1_pow : ∫ y : ℝ, y ∂ggMeasure u 2 = ∫ y : ℝ, y ^ (1 : ℕ) ∂ggMeasure u 2 := by
      simp only [pow_one]
    rw [h1_pow, hz1_pow, integral_one_sub_pow_betaMeasure ha_pos hb_pos 1,
      integral_pow_ggMeasure_two hu_pos 1]
    push_cast
    have hab : a + b = 2 * ((k : ℝ) - 1) := by dsimp [a, b]; ring
    have hu1 : (u + 1) / 2 = (k : ℝ) := by dsimp [u]; ring
    have hu0 : u / 2 = (k : ℝ) - 1 / 2 := by dsimp [u]; ring
    rw [hab, hu1, hu0]
    rw [Real.Gamma_add_one hb_pos.ne',
      Real.Gamma_add_one (by linarith : (0 : ℝ) < 2 * ((k : ℝ) - 1)).ne']
    have hγb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb_pos).ne'
    have hγab : Real.Gamma (2 * ((k : ℝ) - 1)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hγb, hγab]
  have hmean_eq_alpha : ∫ p : ℝ × ℝ, X p ∂μ = (m : ℝ) / (Real.sqrt Real.pi * baAlpha k) := by
    rw [hmean]
    have hrel := baAlpha_mul_gamma_ratio hk
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
    have hα : 0 < baAlpha k := baAlpha_pos k
    have hk1_ne : (2 * ((k : ℝ) - 1)) ≠ 0 := by linarith
    dsimp [b]
    rw [div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hk1_ne (Real.Gamma_pos_of_pos (by linarith)).ne')
        (mul_pos hpi hα).ne']
    calc
      (m : ℝ) * Real.Gamma (k : ℝ) * (Real.sqrt Real.pi * baAlpha k)
          = (m : ℝ) * Real.sqrt Real.pi * Real.Gamma ((k : ℝ) - 1 / 2) *
              (baAlpha k * (Real.Gamma (k : ℝ) / Real.Gamma ((k : ℝ) - 1 / 2))) := by
            have hγ_ne : Real.Gamma ((k : ℝ) - 1 / 2) ≠ 0 :=
              (Real.Gamma_pos_of_pos (by linarith)).ne'
            have hγ_ne' : Real.Gamma (-1 / 2 + (k : ℝ)) ≠ 0 := by
              convert hγ_ne using 2
              ring
            field_simp [hγ_ne, hγ_ne']
            exact (div_self (Real.Gamma_pos_of_pos (by linarith)).ne').symm
      _ = (m : ℝ) * Real.sqrt Real.pi * Real.Gamma ((k : ℝ) - 1 / 2) *
            (2 * ((k : ℝ) - 1) / Real.sqrt Real.pi) := by rw [hrel]
      _ = (m : ℝ) * (2 * ((k : ℝ) - 1) * Real.Gamma ((k : ℝ) - 1 / 2)) := by
            field_simp [hpi.ne']
  have hmean_pos : 0 < ∫ p : ℝ × ℝ, X p ∂μ := by
    rw [hmean_eq_alpha]
    exact div_pos hm_pos (mul_pos (Real.sqrt_pos.2 Real.pi_pos) (baAlpha_pos k))
  have hsec_mom : ∫ p : ℝ × ℝ, (X p) ^ 2 ∂μ =
      ((b * (b + 1)) / (2 * ((k : ℝ) - 1) * (2 * (k : ℝ) - 1))) *
        (Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma ((k : ℝ) - 1 / 2)) := by
    have hsq_eq : (fun p : ℝ × ℝ ↦ (X p) ^ 2) = fun p : ℝ × ℝ ↦ (1 - p.1) ^ 2 * p.2 ^ 2 := by
      ext p; dsimp [X]; ring
    rw [hsq_eq]
    dsimp [μ]
    rw [integral_prod_mul (f := fun x : ℝ ↦ (1 - x) ^ 2) (g := fun y : ℝ ↦ y ^ 2),
      integral_one_sub_pow_betaMeasure ha_pos hb_pos 2,
      integral_pow_ggMeasure_two hu_pos 2]
    have hab : a + b = 2 * ((k : ℝ) - 1) := by dsimp [a, b]; ring
    have hu2 : (u + ((2 : ℕ) : ℝ)) / 2 = (k : ℝ) + 1 / 2 := by dsimp [u]; norm_num; ring
    have hu0 : u / 2 = (k : ℝ) - 1 / 2 := by dsimp [u]; ring
    have h2_cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hab, hu2, hu0, h2_cast]
    have hgb2 : Real.Gamma (b + 2) = (b + 1) * b * Real.Gamma b := by
      rw [show b + 2 = (b + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
        Real.Gamma_add_one hb_pos.ne']
      ring
    have hgab2 : Real.Gamma (2 * ((k : ℝ) - 1) + 2) =
        (2 * (k : ℝ) - 1) * (2 * ((k : ℝ) - 1)) * Real.Gamma (2 * ((k : ℝ) - 1)) := by
      have harg1 : 2 * ((k : ℝ) - 1) + 2 = (2 * (k : ℝ) - 1) + 1 := by ring
      have harg2 : 2 * (k : ℝ) - 1 = 2 * ((k : ℝ) - 1) + 1 := by ring
      rw [harg1, Real.Gamma_add_one (by linarith), harg2,
        Real.Gamma_add_one (by linarith)]
      ring
    rw [hgb2, hgab2]
    have hγb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb_pos).ne'
    have hγab : Real.Gamma (2 * ((k : ℝ) - 1)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hγb, hγab]
  have hmemLp : MemLp X 2 μ := by
    refine (memLp_two_iff_integrable_sq hX_meas.aestronglyMeasurable).2 ?_
    have hsq_eq : (fun p : ℝ × ℝ ↦ (X p) ^ 2) = fun p : ℝ × ℝ ↦ (1 - p.1) ^ 2 * p.2 ^ 2 := by
      ext p; dsimp [X]; ring
    rw [hsq_eq]
    have hint1 : Integrable (fun x : ℝ ↦ (1 - x) ^ 2) (betaMeasure a b) := by
      have hmap := TauCeti.Probability.betaMeasure_map_one_sub a b
      have hpow := TauCeti.Probability.integrable_pow_betaMeasure hb_pos ha_pos 2
      rw [← hmap, integrable_map_measure (by fun_prop) (by fun_prop)] at hpow
      exact hpow
    exact hint1.mul_prod (integrable_pow_ggMeasure_two hu_pos 2)
  have hthresh : A / (4 * Real.sqrt i) ≤ (1 / 4 : ℝ) * ∫ p : ℝ × ℝ, X p ∂μ := by
    rw [hmean_eq_alpha]
    have hden : 0 < Real.sqrt Real.pi * baAlpha k :=
      mul_pos (Real.sqrt_pos.2 Real.pi_pos) (baAlpha_pos k)
    have hdiv : A / Real.sqrt i ≤ (m : ℝ) / (Real.sqrt Real.pi * baAlpha k) :=
      (le_div_iff₀ hden).2 hm_low
    calc
      A / (4 * Real.sqrt i) = (1 / 4 : ℝ) * (A / Real.sqrt i) := by ring
      _ ≤ (1 / 4 : ℝ) * ((m : ℝ) / (Real.sqrt Real.pi * baAlpha k)) := by gcongr
  have hpz := (paley_zygmund_ratio_le_cantelli_ratio hmemLp hmean_pos
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)).trans
    (cantelli_paley_zygmund_ge hmemLp hmean_pos (by norm_num : (1 / 4 : ℝ) < 1))
  have hratio_ge : (1 / 8 : ℝ) ≤
      (1 - (1 / 4 : ℝ)) ^ 2 * (∫ p : ℝ × ℝ, X p ∂μ) ^ 2 / (∫ p : ℝ × ℝ, (X p) ^ 2 ∂μ) := by
    rw [hmean, hsec_mom]
    have hm_ratio : (1 / 2 : ℝ) ≤ b / (b + 1) := by
      dsimp [b]
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm1
      linarith
    have hγ_ratio := gamma_sq_div_gamma_half_ge hk
    have hγ_half_pos : 0 < Real.Gamma ((k : ℝ) - 1 / 2) :=
      Real.Gamma_pos_of_pos (by linarith)
    have hγ_phalf_pos : 0 < Real.Gamma ((k : ℝ) + 1 / 2) :=
      Real.Gamma_pos_of_pos (by linarith)
    have hsimpl : (1 - (1 / 4 : ℝ)) ^ 2 *
        ((b / (2 * ((k : ℝ) - 1))) * (Real.Gamma (k : ℝ) / Real.Gamma ((k : ℝ) - 1 / 2))) ^ 2 /
        (((b * (b + 1)) / (2 * ((k : ℝ) - 1) * (2 * (k : ℝ) - 1))) *
          (Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma ((k : ℝ) - 1 / 2))) =
        (9 / 16 : ℝ) * (b / (b + 1)) *
          (Real.Gamma (k : ℝ) ^ 2 /
            (Real.Gamma ((k : ℝ) - 1 / 2) * Real.Gamma ((k : ℝ) + 1 / 2))) *
          ((2 * (k : ℝ) - 1) / (2 * ((k : ℝ) - 1))) := by
      field_simp [hb_pos.ne', (by linarith : b + 1 ≠ 0),
        (by linarith : 2 * ((k : ℝ) - 1) ≠ 0), (by linarith : 2 * (k : ℝ) - 1 ≠ 0),
        hγ_half_pos.ne', hγ_phalf_pos.ne']
      ring
    rw [hsimpl]
    have hk_ratio : (1 : ℝ) ≤ (2 * (k : ℝ) - 1) / (2 * ((k : ℝ) - 1)) := by
      rw [one_le_div (by linarith)]
      linarith
    have hterm1 : (9 / 16 : ℝ) * (1 / 2) * (2 / 3) * 1 ≤
        (9 / 16 : ℝ) * (b / (b + 1)) *
          (Real.Gamma (k : ℝ) ^ 2 /
            (Real.Gamma ((k : ℝ) - 1 / 2) * Real.Gamma ((k : ℝ) + 1 / 2))) *
          ((2 * (k : ℝ) - 1) / (2 * ((k : ℝ) - 1))) := by
      gcongr
    linarith
  exact hratio_ge.trans (hpz.trans (measureReal_mono fun p hp ↦ hthresh.trans hp))

end Papers.arxiv_2303_04752

end
