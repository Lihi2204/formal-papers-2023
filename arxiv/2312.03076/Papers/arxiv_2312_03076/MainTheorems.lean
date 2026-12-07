module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v3, https://arxiv.org/abs/2312.03076v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
import Papers.arxiv_2312_03076.MainTheoremsHelpers
import Papers.arxiv_2312_03076.MainTheoremsReductions
import Papers.arxiv_2312_03076.MkProtocolDist
import Papers.arxiv_2312_03076.SimBoundedRound
import Papers.arxiv_2312_03076.SimBraverman
import Papers.arxiv_2312_03076.SimExternal
import Papers.arxiv_2312_03076.SimGeneral
import Papers.arxiv_2312_03076.SingleShot
import Papers.arxiv_2312_03076.Step1
import Papers.arxiv_2312_03076.YaoMinMax
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Headline XOR Lemmas and Direct-Product Corollaries (`main.tex:34-36, 205-252`)

This module assembles the nine headline XOR and direct-product theorems of Iyer and Rao,
*XOR Lemmas for Communication via Marginal Information* (arXiv:2312.03076), by combining
Step 1 (`thm_construct_rect_dist`), Step 2 (`thm_single_shot_marg_bound`), Step 3
(`thm_simulation`, `thm_simulation_external`, `thm_bounded_round_sim`, `thm_braverman_sim`),
the deterministic-to-protocol-distribution bridges (`ProtocolBridges`), Yao's min-max principle
(`YaoMinMax`), odd-majority amplification, and the Walsh–Fourier tuple reduction
(`MainTheoremsReductions`):

* `thm_main2` (`maintheorem2`, `main.tex:205-207`) and `thm_main` (`maintheorem`, `main.tex:34-36`)
* `cor_tuple_dist` (Corollary 2, `main.tex:220-223`) and `cor_tuple_worst` (Corollary 1,
  `main.tex:216-219`)
* `thm_main3_prod` (`maintheorem3`, `main.tex:229-232`) and `cor_tuple_prod` (Corollary 3,
  `main.tex:236-239`)
* `thm_main_round` (`maintheoremround`, `main.tex:241-244`), `cor_tuple_round_dist` (Corollary 4,
  `main.tex:247-248`), and `cor_tuple_round_worst` (Corollary 5, `main.tex:250-252`)
* `thm_nonvacuity_innerProduct2`: unconditional non-degenerate witness on 2-bit inner product
  $\mathrm{IP}_2$ over $\{0, 1\}^2 \times \{0, 1\}^2$.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section HeadlineTheorems

private lemma alpha0_pos_of_pos {Δ_ss : ℝ} (hΔ_ss_pos : 0 < Δ_ss) :
    0 < 1300 + Δ_ss * (1 + Real.logb 2 1300) := by
  have hlog : 0 ≤ Real.logb 2 1300 := Real.logb_nonneg (by norm_num) (by norm_num)
  positivity

private lemma advDist_prodDistPow_equivFin {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) (n : ℕ) (T : ℝ) (f : X → Y → Bool) :
    let eX := Fintype.equivFin X
    let eY := Fintype.equivFin Y
    advDist (prodDistPow (μ.map (Prod.map eX eY)) n) T
      (xorPow (fun x' y' => f (eX.symm x') (eY.symm y')) n) =
    advDist (prodDistPow μ n) T (xorPow f n) := by
  intro eX eY
  let eXn : (Fin n → X) ≃ (Fin n → Fin (Fintype.card X)) :=
    Equiv.arrowCongr (Equiv.refl (Fin n)) eX
  let eYn : (Fin n → Y) ≃ (Fin n → Fin (Fintype.card Y)) :=
    Equiv.arrowCongr (Equiv.refl (Fin n)) eY
  rw [← prodDistPow_map_equiv eX eY μ n]
  exact advDist_equiv eXn eYn (prodDistPow μ n) T (xorPow f n)

private lemma advDistRounds_prodDistPow_equivFin {X Y : Type*} [Fintype X] [Fintype Y]
    (r : ℕ) (μ : PMF (X × Y)) (n : ℕ) (T : ℝ) (f : X → Y → Bool) :
    let eX := Fintype.equivFin X
    let eY := Fintype.equivFin Y
    advDistRounds r (prodDistPow (μ.map (Prod.map eX eY)) n) T
      (xorPow (fun x' y' => f (eX.symm x') (eY.symm y')) n) =
    advDistRounds r (prodDistPow μ n) T (xorPow f n) := by
  intro eX eY
  let eXn : (Fin n → X) ≃ (Fin n → Fin (Fintype.card X)) :=
    Equiv.arrowCongr (Equiv.refl (Fin n)) eX
  let eYn : (Fin n → Y) ≃ (Fin n → Fin (Fintype.card Y)) :=
    Equiv.arrowCongr (Equiv.refl (Fin n)) eY
  rw [← prodDistPow_map_equiv eX eY μ n]
  exact advDistRounds_equiv eXn eYn r (prodDistPow μ n) T (xorPow f n)

/-! ### Theorem 1.12 (`maintheorem2`) and Theorem 1.1 (`maintheorem`) -/

/-- **Theorem (`maintheorem2`, `main.tex:205-207`)**:
There is a universal constant $\kappa > 0$ such that for all $n \ge 1$, $C > 1 / \kappa$, every
input distribution $\mu$ on $X \times Y$, and every Boolean function $f : X \times Y \to
\mathrm{Bool}$, if $\mathsf{adv}_\mu(C, f) \le \kappa$, then
$$\mathsf{adv}_{\mu^n}\!\left(\frac{\kappa C \sqrt{n}}{\log_2(C n)}, f^{\oplus n}\right)
  \le \exp(-\kappa n).$$ -/
theorem thm_main2 :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {X Y : Type*} [Fintype X] [Fintype Y] {μ : PMF (X × Y)} {C : ℝ} {n : ℕ},
        0 < n → 1 / κ < C → ∀ (f : X → Y → Bool),
        advDist μ C f ≤ κ →
        advDist (prodDistPow μ n) (κ * C * Real.sqrt (n : ℝ) / Real.logb 2 (C * (n : ℝ)))
          (xorPow f n) ≤ Real.exp (-κ * (n : ℝ)) := by
  obtain ⟨Δ_ss, hΔ_ss_pos, hss⟩ := thm_single_shot_marg_bound.{0}
  let α₀ : ℝ := 1300 + Δ_ss * (1 + Real.logb 2 1300)
  have hα₀_pos : 0 < α₀ := alpha0_pos_of_pos hΔ_ss_pos
  obtain ⟨Δ_sim, hΔ_sim_pos, hsim⟩ := thm_simulation.{0} hα₀_pos
  obtain ⟨Δ_br, hΔ_br_pos, hbr⟩ := thm_braverman_sim.{0} hα₀_pos
  let κ : ℝ := min (1 / 2) (min (1 / (10 * Δ_sim)) (min (1 / (2 * Δ_br)) (Real.exp (-Δ_br) / 2)))
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    exact lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hκ_half : κ ≤ 1 / 2 := min_le_left _ _
  have hκ_sim : κ ≤ 1 / (10 * Δ_sim) := (min_le_right _ _).trans (min_le_left _ _)
  have hκ_br1 : κ ≤ 1 / (2 * Δ_br) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ_br2 : κ ≤ Real.exp (-Δ_br) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨κ, hκ_pos, ?_⟩
  intro X Y _ _ μ C n hn hC f hadv_μ
  let T : ℝ := κ * C * Real.sqrt (n : ℝ) / Real.logb 2 (C * (n : ℝ))
  rw [← advDist_prodDistPow_equivFin μ n T f]
  set μ' := μ.map (Prod.map (Fintype.equivFin X) (Fintype.equivFin Y))
  set f' := fun x' y' => f ((Fintype.equivFin X).symm x') ((Fintype.equivFin Y).symm y')
  have hadv_μ' : advDist μ' C f' ≤ κ := by
    simpa [μ', f', advDist_equiv (Fintype.equivFin X) (Fintype.equivFin Y) μ C f] using hadv_μ
  have hC_ge2 : (2 : ℝ) < C := lt_of_le_of_lt (by rw [le_div_iff₀ hκ_pos]; linarith) hC
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hCn_ge2 : (2 : ℝ) ≤ C * (n : ℝ) := by nlinarith
  have hlogCn_ge1 : 1 ≤ Real.logb 2 (C * (n : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; exact hCn_ge2
  have hT0 : 0 ≤ T := by dsimp only [T]; positivity
  by_contra hgt
  push Not at hgt
  obtain ⟨M', _, _, p', hM'_bool, hp'_proto, hp'_xy, hp'_M⟩ :=
    step12_bit_core hss hn hκ_pos (by linarith) hT0 hgt.le
  set d := ⌊T⌋₊
  set I := max 1 (T / (n : ℝ))
  by_cases hTn : 1 ≤ T / (n : ℝ)
  · have hI_eq : I = T / (n : ℝ) := max_eq_right hTn
    have hT_ge1 : 1 ≤ T := by
      have : 1 * (n : ℝ) ≤ T := (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mp hTn
      linarith
    have hd_real : (d : ℝ) ≤ T := Nat.floor_le hT0
    have h2d2_le : ((2 * d + 2 : ℕ) : ℝ) ≤ 4 * T := by push_cast; linarith
    have h2d2_ge1 : (1 : ℝ) ≤ ((2 * d + 2 : ℕ) : ℝ) := by push_cast; linarith
    have h2d2_pos : (0 : ℝ) < ((2 * d + 2 : ℕ) : ℝ) := by linarith
    have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hI_le_κC : I ≤ κ * C := by
      rw [hI_eq]; dsimp only [T]
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        have := Real.sqrt_le_sqrt (show (n : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith)
        rwa [Real.sqrt_sq (by positivity)] at this
      calc
        κ * C * Real.sqrt (n : ℝ) / Real.logb 2 (C * (n : ℝ)) / (n : ℝ)
          = (κ * C) * (Real.sqrt (n : ℝ) / (n : ℝ)) / Real.logb 2 (C * (n : ℝ)) := by ring
        _ ≤ (κ * C) * 1 / 1 := by
          refine div_le_div₀ (by positivity) ?_ (by norm_num) hlogCn_ge1
          exact mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hsqrt_le)
            (by positivity)
        _ = κ * C := by ring
    have hCI_le_sq : ((2 * d + 2 : ℕ) : ℝ) * I ≤ 4 * (C * (n : ℝ)) ^ 2 := by
      have hT_le_Csqrt : T ≤ C * Real.sqrt (n : ℝ) := by
        dsimp only [T]
        have h1 : κ * C * Real.sqrt (n : ℝ) ≤ C * Real.sqrt (n : ℝ) := by
          have : 0 ≤ C * Real.sqrt (n : ℝ) := by positivity
          nlinarith
        exact (div_le_self (by positivity) hlogCn_ge1).trans h1
      have hI_le_T : I ≤ T := by rw [hI_eq]; exact div_le_self hT0 hn_ge1
      have hT2 : T ^ 2 ≤ (C * (n : ℝ)) ^ 2 := by
        have h1 : T ^ 2 ≤ (C * Real.sqrt (n : ℝ)) ^ 2 := pow_le_pow_left₀ hT0 hT_le_Csqrt 2
        have h2 : (C * Real.sqrt (n : ℝ)) ^ 2 = C ^ 2 * (n : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h3 : C ^ 2 * (n : ℝ) ≤ (C * (n : ℝ)) ^ 2 := by
          rw [mul_pow]; nlinarith [sq_nonneg C]
        linarith
      have hmul := mul_le_mul h2d2_le hI_le_T (by positivity) (by positivity)
      linarith [show 4 * T * T = 4 * T ^ 2 by ring]
    have hlog_le : Real.logb 2 (((2 * d + 2 : ℕ) : ℝ) * I) ≤ 4 * Real.logb 2 (C * (n : ℝ)) := by
      have hI_pos : 0 < I := by linarith [le_max_left 1 (T / (n : ℝ))]
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hCI_le_sq
      have hrhs : Real.logb 2 (4 * (C * (n : ℝ)) ^ 2) = 2 + 2 * Real.logb 2 (C * (n : ℝ)) := by
        rw [Real.logb_mul (by norm_num) (by positivity),
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          Real.logb_rpow (by norm_num) (by norm_num),
          show (C * (n : ℝ)) ^ 2 = (C * (n : ℝ)) ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast],
          Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
        norm_num
      linarith
    have hsqrt_le : Real.sqrt (((2 * d + 2 : ℕ) : ℝ) * I) ≤ 2 * T / Real.sqrt (n : ℝ) := by
      have h1 : ((2 * d + 2 : ℕ) : ℝ) * I ≤ (2 * T / Real.sqrt (n : ℝ)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity), hI_eq]
        have : (2 * T) ^ 2 / (n : ℝ) = 4 * T * (T / (n : ℝ)) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right h2d2_le (by positivity)
      calc
        Real.sqrt (((2 * d + 2 : ℕ) : ℝ) * I)
          ≤ Real.sqrt ((2 * T / Real.sqrt (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 2 * T / Real.sqrt (n : ℝ) := Real.sqrt_sq (by positivity)
    have hprod_le : Real.sqrt (((2 * d + 2 : ℕ) : ℝ) * I) *
        Real.logb 2 (((2 * d + 2 : ℕ) : ℝ) * I) ≤ 8 * κ * C := by
      have hCI_ge1 : 1 ≤ ((2 * d + 2 : ℕ) : ℝ) * I :=
        one_le_mul_of_one_le_of_one_le h2d2_ge1 (le_max_left 1 (T / (n : ℝ)))
      have h1 := mul_le_mul hsqrt_le hlog_le (Real.logb_nonneg (by norm_num) hCI_ge1)
        (by positivity)
      refine h1.trans_eq ?_
      dsimp only [T]
      have hlog_ne : Real.logb 2 (C * (n : ℝ)) ≠ 0 := by linarith
      field_simp [hsqrt_n_pos.ne', hlog_ne]; ring
    have hcost_le : Δ_sim * (I + Real.sqrt (((2 * d + 2 : ℕ) : ℝ) * I) *
        Real.logb 2 (((2 * d + 2 : ℕ) : ℝ) * I)) ≤ C := by
      have h1 : I + Real.sqrt (((2 * d + 2 : ℕ) : ℝ) * I) *
          Real.logb 2 (((2 * d + 2 : ℕ) : ℝ) * I) ≤ 9 * κ * C := by linarith
      have hκΔ : 9 * Δ_sim * κ ≤ 1 := by
        have := (le_div_iff₀ (by positivity : 0 < 10 * Δ_sim)).mp hκ_sim
        have hpos : 0 ≤ Δ_sim * κ := by positivity
        linarith
      calc
        Δ_sim * (I + Real.sqrt (((2 * d + 2 : ℕ) : ℝ) * I) *
            Real.logb 2 (((2 * d + 2 : ℕ) : ℝ) * I))
          ≤ Δ_sim * (9 * κ * C) := mul_le_mul_of_nonneg_left h1 hΔ_sim_pos.le
        _ = (9 * Δ_sim * κ) * C := by ring
        _ ≤ 1 * C := mul_le_mul_of_nonneg_right hκΔ (by linarith)
        _ = C := one_mul C
    have hsim_lb := hsim hM'_bool hp'_proto (le_max_left 1 (T / (n : ℝ))) hp'_M
    rw [hp'_xy] at hsim_lb
    have hCI_ge1 : 1 ≤ ((2 * d + 2 : ℕ) : ℝ) * I :=
      one_le_mul_of_one_le_of_one_le h2d2_ge1 (le_max_left 1 (T / (n : ℝ)))
    have hlog_nn : 0 ≤ Real.logb 2 (((2 * d + 2 : ℕ) : ℝ) * I) :=
      Real.logb_nonneg (by norm_num) hCI_ge1
    have hmono := advDist_mono μ' (by positivity) hcost_le f'
    have hκ_lt : κ < 1 / Δ_sim := by
      have : 1 / (10 * Δ_sim) < 1 / Δ_sim := one_div_lt_one_div_of_lt hΔ_sim_pos (by linarith)
      linarith
    linarith
  · have hI_eq : I = 1 := max_eq_left (le_of_not_ge hTn)
    rw [hI_eq] at hp'_M
    have hbr_lb := hbr hp'_proto le_rfl hp'_M
    simp only [hp'_xy, mul_one] at hbr_lb
    have hΔ_le_C : Δ_br ≤ C := by
      have h1 : 2 * Δ_br ≤ 1 / κ := by
        rw [le_div_iff₀ hκ_pos]
        have := (le_div_iff₀ (by positivity : 0 < 2 * Δ_br)).mp hκ_br1; linarith
      linarith
    have hmono := advDist_mono μ' hΔ_br_pos.le hΔ_le_C f'
    have hκ_lt : κ < Real.exp (-Δ_br) := by linarith [Real.exp_pos (-Δ_br)]
    linarith

/-- **Theorem (`maintheorem`, `main.tex:34-36`)**:
There is a universal constant $\kappa > 0$ such that for all $n \ge 1$, $C > 1 / \kappa$, and
every Boolean function $f : X \times Y \to \mathrm{Bool}$, if $\mathsf{adv}(C, f) < 1 / 2$, then
$$\mathsf{adv}\!\left(\frac{\kappa C \sqrt{n}}{\log_2(C n)}, f^{\oplus n}\right)
  < \exp(-\kappa n).$$ -/
theorem thm_main :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {X Y : Type*} [Fintype X] [Fintype Y] {C : ℝ} {n : ℕ},
        0 < n → 1 / κ < C → ∀ (f : X → Y → Bool),
        adv C f < 1 / 2 →
        adv (κ * C * Real.sqrt (n : ℝ) / Real.logb 2 (C * (n : ℝ))) (xorPow f n) <
          Real.exp (-κ * (n : ℝ)) := by
  obtain ⟨κ₂, hκ₂_pos, hmain2⟩ := thm_main2
  obtain ⟨m, hm1, hamp⟩ := adv_le_of_amp_lt_half (show 0 < κ₂ / 2 by positivity)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  let κ : ℝ := min (κ₂ / (2 * (m : ℝ))) (1 / (2 * (m : ℝ)))
  have hκ_pos : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ_le : κ ≤ κ₂ / (2 * (m : ℝ)) := min_le_left _ _
  have hκ_m : κ ≤ 1 / (2 * (m : ℝ)) := min_le_right _ _
  have hκ_lt_κ₂ : κ < κ₂ := by
    have : κ₂ / (2 * (m : ℝ)) < κ₂ := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  refine ⟨κ, hκ_pos, ?_⟩
  intro X Y _ _ C n hn hC f hadv_lt
  have hC_ge2m : 2 * (m : ℝ) < C := lt_of_le_of_lt (by
    rw [le_div_iff₀ hκ_pos]
    have := (le_div_iff₀ (by positivity : 0 < 2 * (m : ℝ))).mp hκ_m
    linarith) hC
  have hC_ge2 : (2 : ℝ) < C := by linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogCn_ge1 : 1 ≤ Real.logb 2 (C * (n : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by nlinarith), Real.rpow_one]; nlinarith
  let T : ℝ := κ * C * Real.sqrt (n : ℝ) / Real.logb 2 (C * (n : ℝ))
  have hT0 : 0 ≤ T := by dsimp only [T]; positivity
  by_cases hne : Nonempty X ∧ Nonempty Y
  swap
  · have hne_n : ¬(Nonempty (Fin n → X) ∧ Nonempty (Fin n → Y)) := fun ⟨⟨hx⟩, ⟨hy⟩⟩ =>
      hne ⟨⟨hx ⟨0, hn⟩⟩, ⟨hy ⟨0, hn⟩⟩⟩
    rw [adv_eq_zero_of_not_nonempty hT0 (xorPow f n) hne_n]
    exact Real.exp_pos _
  rcases hne with ⟨_, _⟩
  let C' : ℝ := C / (m : ℝ)
  have hC'_ge2 : 2 < C' := by dsimp only [C']; rw [lt_div_iff₀ hm_pos]; linarith
  have hC'_gt : 1 / κ₂ < C' := by
    dsimp only [C']
    rw [lt_div_iff₀ hm_pos]
    have h1 : (m : ℝ) / κ₂ ≤ 1 / (2 * κ) := by
      rw [div_le_div_iff₀ hκ₂_pos (by positivity)]
      have := (le_div_iff₀ (by positivity : 0 < 2 * (m : ℝ))).mp hκ_le; nlinarith
    have h2 : 1 / (2 * κ) < 1 / κ := one_div_lt_one_div_of_lt hκ_pos (by linarith)
    calc
      1 / κ₂ * (m : ℝ) = (m : ℝ) / κ₂ := by ring
      _ ≤ 1 / (2 * κ) := h1
      _ < 1 / κ := h2
      _ < C := hC
  have hC'_pos : 0 < C' := lt_trans (by positivity) hC'_gt
  have hC'_le_C : C' ≤ C := div_le_self (by linarith) hm_ge1
  have hmC' : (m : ℝ) * C' = C := mul_div_cancel₀ C hm_pos.ne'
  have hadv_C' : adv C' f ≤ κ₂ / 2 := hamp hC'_pos.le f (by rwa [hmC'])
  have hadv_C'_lt : adv C' f < κ₂ := by linarith
  rw [yao_adv C' f] at hadv_C'_lt
  have hne_μ : { u : ℝ | ∃ μ : PMF (X × Y), u = advDist μ C' f }.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›
    exact ⟨_, PMF.pure (x₀, y₀), rfl⟩
  obtain ⟨_, ⟨μ, rfl⟩, hμ_lt⟩ := exists_lt_of_csInf_lt hne_μ hadv_C'_lt
  have hmain := hmain2 hn hC'_gt f hμ_lt.le
  have hT_le : T ≤ κ₂ * C' * Real.sqrt (n : ℝ) / Real.logb 2 (C' * (n : ℝ)) := by
    have hlogC'n_ge1 : 1 ≤ Real.logb 2 (C' * (n : ℝ)) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by nlinarith), Real.rpow_one]; nlinarith
    have hlog_le : Real.logb 2 (C' * (n : ℝ)) ≤ Real.logb 2 (C * (n : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by nlinarith) (by nlinarith)
    have hκC_le : κ * C ≤ κ₂ * C' := by
      have hκm : κ * (m : ℝ) ≤ κ₂ := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * (m : ℝ))).mp hκ_le; linarith
      rw [← hmC']; nlinarith
    dsimp only [T]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hκC_le (Real.sqrt_nonneg _))
      (by linarith) hlog_le
  have hadv_le_dist : adv T (xorPow f n) ≤ advDist (prodDistPow μ n) T (xorPow f n) := by
    rw [yao_adv T (xorPow f n)]
    exact csInf_le (bddBelow_advDist_set hT0 (xorPow f n)) ⟨prodDistPow μ n, rfl⟩
  have hexp_lt : Real.exp (-κ₂ * (n : ℝ)) < Real.exp (-κ * (n : ℝ)) :=
    Real.exp_lt_exp.mpr (by nlinarith [show (0 : ℝ) < (n : ℝ) from by exact_mod_cast hn])
  exact lt_of_le_of_lt (hadv_le_dist.trans ((advDist_mono _ hT0 hT_le _).trans hmain)) hexp_lt

/-! ### Corollaries 2 and 1: Tuple Direct Product (`main.tex:216-223`) -/

private lemma mul_le_quarter_of_lt {κ N₀ x : ℝ} (hκ_pos : 0 < κ) (hN₀_pos : 0 < N₀)
    (hκ_N₀ : κ ≤ 1 / (4 * N₀)) (hx : x < N₀) : κ * x ≤ 1 / 4 := by
  have h1 : κ * N₀ ≤ 1 / 4 := by
    have := (le_div_iff₀ (by positivity : 0 < 4 * N₀)).mp hκ_N₀; linarith
  nlinarith

private lemma exists_tuple_kappa {κ₀ : ℝ} (hκ₀_pos : 0 < κ₀) :
    let N₀ : ℝ := max 32 (8 / κ₀)
    let κ : ℝ := min (1 / (4 * N₀)) (min (κ₀ / 8) (1 / 32))
    32 ≤ N₀ ∧ 0 < N₀ ∧ 0 < κ ∧ κ ≤ 1 / (4 * N₀) ∧ κ ≤ κ₀ / 8 ∧ κ ≤ 1 / 32 := by
  intro N₀ κ
  have hN₀_ge32 : 32 ≤ N₀ := le_max_left _ _
  have hN₀_pos : 0 < N₀ := by linarith
  refine ⟨hN₀_ge32, hN₀_pos, lt_min (by positivity) (lt_min (by positivity) (by norm_num)),
    min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

/-- **Corollary 2 (`main.tex:220-223`)**:
There is a universal constant $\kappa > 0$ such that for all $n \ge 1$, $C > 1 / \kappa$, every
input distribution $\mu$ on $X \times Y$, and every Boolean function $f : X \times Y \to
\mathrm{Bool}$, if $\mathsf{adv}_\mu(C, f) < \kappa$, then
$$\mathsf{suc}_{\mu^n}\!\left(\frac{\kappa C \sqrt{n}}{\log_2(C n)}, f^n\right)
  < \exp(-\kappa n).$$ -/
theorem cor_tuple_dist :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {X Y : Type*} [Fintype X] [Fintype Y] {μ : PMF (X × Y)} {C : ℝ} {n : ℕ},
        0 < n → 1 / κ < C → ∀ (f : X → Y → Bool),
        advDist μ C f < κ →
        sucDist (prodDistPow μ n) (κ * C * Real.sqrt (n : ℝ) / Real.logb 2 (C * (n : ℝ)))
          (tuplePow f n) < Real.exp (-κ * (n : ℝ)) := by
  obtain ⟨κ₀, hκ₀_pos, hmain2⟩ := thm_main2
  let N₀ : ℝ := max 32 (8 / κ₀)
  let κ : ℝ := min (1 / (4 * N₀)) (min (κ₀ / 8) (1 / 32))
  obtain ⟨_, hN₀_pos, hκ_pos, hκ_N₀, hκ_κ₀, hκ_32⟩ := exists_tuple_kappa hκ₀_pos
  refine ⟨κ, hκ_pos, ?_⟩
  intro X Y _ _ μ C n hn hC f hadv_lt
  have hC_ge32 : (32 : ℝ) < C := lt_of_le_of_lt (by rw [le_div_iff₀ hκ_pos]; linarith) hC
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogCn_ge1 : 1 ≤ Real.logb 2 (C * (n : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by nlinarith), Real.rpow_one]; nlinarith
  let T : ℝ := κ * C * Real.sqrt (n : ℝ) / Real.logb 2 (C * (n : ℝ))
  have hT0 : 0 ≤ T := by dsimp only [T]; positivity
  by_cases hn_large : N₀ ≤ (n : ℝ)
  · have hC_gt0 : 1 / κ₀ < C := lt_of_le_of_lt
      (one_div_le_one_div_of_le hκ_pos (by linarith)) hC
    have hxor : ∀ m : ℕ, 0 < m → m ≤ n → n ≤ 4 * m →
        advDist (prodDistPow μ m) T (xorPow f m) ≤ Real.exp (-κ₀ * (n : ℝ) / 4) := by
      intro m hm hmn hn4m
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      have hn4m_r : (n : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hn4m
      have hlogCm_ge1 : 1 ≤ Real.logb 2 (C * (m : ℝ)) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by nlinarith), Real.rpow_one]; nlinarith
      have hlog_le : Real.logb 2 (C * (m : ℝ)) ≤ Real.logb 2 (C * (n : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by nlinarith) (by nlinarith)
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
        calc
          Real.sqrt (n : ℝ) ≤ Real.sqrt (4 * (m : ℝ)) := Real.sqrt_le_sqrt hn4m_r
          _ = Real.sqrt 4 * Real.sqrt (m : ℝ) := Real.sqrt_mul (by norm_num) _
          _ = 2 * Real.sqrt (m : ℝ) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hT_le : T ≤ κ₀ * C * Real.sqrt (m : ℝ) / Real.logb 2 (C * (m : ℝ)) := by
        dsimp only [T]
        refine div_le_div₀ (by positivity) ?_ (by linarith) hlog_le
        calc
          κ * C * Real.sqrt (n : ℝ)
            ≤ κ * C * (2 * Real.sqrt (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
          _ = (2 * κ) * (C * Real.sqrt (m : ℝ)) := by ring
          _ ≤ κ₀ * (C * Real.sqrt (m : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = κ₀ * C * Real.sqrt (m : ℝ) := by ring
      have h1 := (advDist_mono (prodDistPow μ m) hT0 hT_le (xorPow f m)).trans
        (hmain2 hm hC_gt0 f (by linarith))
      exact h1.trans (Real.exp_le_exp.mpr (by nlinarith))
    have hred := sucDist_tuplePow_le_of_xorPow hn hT0 (Real.exp_pos _).le hxor
    exact lt_of_le_of_lt hred (exp_sum_lt_exp_of_large hκ₀_pos hκ_pos hκ_32 hκ_κ₀ hn_large)
  · have hκn : κ * (n : ℝ) ≤ 1 / 4 :=
      mul_le_quarter_of_lt hκ_pos hN₀_pos hκ_N₀ (lt_of_not_ge hn_large)
    have hT_le_C : T ≤ C := by
      dsimp only [T]
      have hsqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        have := Real.sqrt_le_sqrt (show (n : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith)
        rwa [Real.sqrt_sq (by positivity)] at this
      have hnum : κ * C * Real.sqrt (n : ℝ) ≤ C := by
        calc
          κ * C * Real.sqrt (n : ℝ) ≤ κ * C * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_le_n (by positivity)
          _ = (κ * (n : ℝ)) * C := by ring
          _ ≤ (1 / 4) * C := mul_le_mul_of_nonneg_right hκn (by linarith)
          _ ≤ C := by linarith
      exact (div_le_self (by positivity) hlogCn_ge1).trans hnum
    have hproj := sucDist_tuplePow_le_half_one_add_advDist (μ := μ) (f := f) hn hT0
    have hmono := advDist_mono μ hT0 hT_le_C f
    have hlt1 : (1 + advDist μ C f) / 2 < (1 + κ) / 2 := by linarith
    exact lt_of_le_of_lt (hproj.trans (by linarith))
      (hlt1.trans (half_one_add_lt_exp_neg (by linarith) hκn))

/-- **Corollary 1 (`main.tex:216-219`)**:
There is a universal constant $\kappa > 0$ such that for all $n \ge 1$, $C > 1 / \kappa$, and
every Boolean function $f : X \times Y \to \mathrm{Bool}$, if $\mathsf{adv}(C, f) < \kappa$, then
$$\mathsf{suc}\!\left(\frac{\kappa C \sqrt{n}}{\log_2(C n)}, f^n\right) < \exp(-\kappa n).$$ -/
theorem cor_tuple_worst :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {X Y : Type*} [Fintype X] [Fintype Y] {C : ℝ} {n : ℕ},
        0 < n → 1 / κ < C → ∀ (f : X → Y → Bool),
        adv C f < κ →
        suc (κ * C * Real.sqrt (n : ℝ) / Real.logb 2 (C * (n : ℝ))) (tuplePow f n) <
          Real.exp (-κ * (n : ℝ)) := by
  obtain ⟨κ, hκ_pos, hcor⟩ := cor_tuple_dist
  refine ⟨min κ (1 / 2), lt_min hκ_pos (by norm_num), ?_⟩
  intro X Y _ _ C n hn hC f hadv_lt
  have hκ'_pos : 0 < min κ (1 / 2) := lt_min hκ_pos (by norm_num)
  have hκ'_le : min κ (1 / 2) ≤ κ := min_le_left _ _
  have hC_ge2 : (2 : ℝ) < C := lt_of_le_of_lt (by
    rw [le_div_iff₀ hκ'_pos]; linarith [min_le_right κ (1 / 2)]) hC
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogCn_ge1 : 1 ≤ Real.logb 2 (C * (n : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by nlinarith), Real.rpow_one]; nlinarith
  let T : ℝ := min κ (1 / 2) * C * Real.sqrt (n : ℝ) / Real.logb 2 (C * (n : ℝ))
  have hT0 : 0 ≤ T := by dsimp only [T]; positivity
  by_cases hne : Nonempty X ∧ Nonempty Y
  swap
  · have hne_n : ¬(Nonempty (Fin n → X) ∧ Nonempty (Fin n → Y)) := fun ⟨⟨hx⟩, ⟨hy⟩⟩ =>
      hne ⟨⟨hx ⟨0, hn⟩⟩, ⟨hy ⟨0, hn⟩⟩⟩
    rw [suc_eq_zero_of_not_nonempty hT0 (tuplePow f n) hne_n]
    exact Real.exp_pos _
  rcases hne with ⟨_, _⟩
  rw [yao_adv C f] at hadv_lt
  have hne_μ : { u : ℝ | ∃ μ : PMF (X × Y), u = advDist μ C f }.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›
    exact ⟨_, PMF.pure (x₀, y₀), rfl⟩
  obtain ⟨_, ⟨μ, rfl⟩, hμ_lt⟩ := exists_lt_of_csInf_lt hne_μ hadv_lt
  have hC_gt : 1 / κ < C := lt_of_le_of_lt (one_div_le_one_div_of_le hκ'_pos hκ'_le) hC
  have hdist := hcor hn hC_gt f (lt_of_lt_of_le hμ_lt hκ'_le)
  have hT_le : T ≤ κ * C * Real.sqrt (n : ℝ) / Real.logb 2 (C * (n : ℝ)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hκ'_le (by linarith)) (Real.sqrt_nonneg _)) (by linarith)
  have hsuc_le : suc T (tuplePow f n) ≤ sucDist (prodDistPow μ n) T (tuplePow f n) := by
    rw [yao_suc T (tuplePow f n)]
    exact csInf_le (bddBelow_sucDist_set hT0 (tuplePow f n)) ⟨prodDistPow μ n, rfl⟩
  have hsuc_mono : sucDist (prodDistPow μ n) T (tuplePow f n) ≤
      sucDist (prodDistPow μ n) (κ * C * Real.sqrt (n : ℝ) / Real.logb 2 (C * (n : ℝ)))
        (tuplePow f n) := by
    have hne_s : { v : ℝ | ∃ π : PublicCoin (Fin n → X) (Fin n → Y) (Fin n → Bool),
        PublicCoinHasCost π T ∧
          v = protoSuccessDist π (prodDistPow μ n) (tuplePow f n) }.Nonempty := by
      refine ⟨_, PMF.pure (Protocol.output (fun _ => false)), fun p hp => ?_, rfl⟩
      rw [PMF.mem_support_pure_iff] at hp; subst hp; simpa using hT0
    refine csSup_le hne_s ?_
    rintro _ ⟨π, hπ, rfl⟩
    refine le_csSup ⟨1, fun _ ⟨π', _, h⟩ => h ▸ protoSuccessDist_le_one π' _ _⟩
      ⟨π, fun p hp => (hπ p hp).trans hT_le, rfl⟩
  have hexp_le : Real.exp (-κ * (n : ℝ)) ≤ Real.exp (-min κ (1 / 2) * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact lt_of_le_of_lt (hsuc_le.trans hsuc_mono) (lt_of_lt_of_le hdist hexp_le)

/-! ### Theorem 1.13 (`maintheorem3`) and Corollary 3: Product Distributions (`main.tex:229-239`) -/

/-- **Theorem (`maintheorem3`, `main.tex:229-232`)**:
There is a universal constant $\kappa > 0$ such that for every product distribution $\mu$ on
$X \times Y$, all $n \ge 1$, $C > 1 / \kappa$, and every Boolean function
$f : X \times Y \to \mathrm{Bool}$, if $\mathsf{adv}_\mu(C, f) < \kappa$, then
$$\mathsf{adv}_{\mu^n}\!\left(\frac{\kappa C n}{\log_2^2(C n)}, f^{\oplus n}\right)
  < \exp(-\kappa n).$$ -/
theorem thm_main3_prod :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {X Y : Type*} [Fintype X] [Fintype Y] {μ : PMF (X × Y)},
        IsProductDist μ →
        ∀ {C : ℝ} {n : ℕ}, 0 < n → 1 / κ < C → ∀ (f : X → Y → Bool),
        advDist μ C f < κ →
        advDist (prodDistPow μ n) (κ * C * (n : ℝ) / (Real.logb 2 (C * (n : ℝ))) ^ 2)
          (xorPow f n) < Real.exp (-κ * (n : ℝ)) := by
  obtain ⟨Δ_ss, hΔ_ss_pos, hss⟩ := thm_single_shot_marg_bound.{0}
  let α₀ : ℝ := 1300 + Δ_ss * (1 + Real.logb 2 1300)
  have hα₀_pos : 0 < α₀ := alpha0_pos_of_pos hΔ_ss_pos
  obtain ⟨Δ_ext, hΔ_ext_pos, hext⟩ := thm_simulation_external.{0} hα₀_pos
  obtain ⟨Δ_br, hΔ_br_pos, hbr⟩ := thm_braverman_sim.{0} hα₀_pos
  let κ : ℝ := min (1 / 2) (min (1 / (10 * Δ_ext)) (min (1 / (2 * Δ_br)) (Real.exp (-Δ_br) / 2)))
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    exact lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hκ_half : κ ≤ 1 / 2 := min_le_left _ _
  have hκ_ext : κ ≤ 1 / (10 * Δ_ext) := (min_le_right _ _).trans (min_le_left _ _)
  have hκ_br1 : κ ≤ 1 / (2 * Δ_br) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ_br2 : κ ≤ Real.exp (-Δ_br) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨κ, hκ_pos, ?_⟩
  intro X Y _ _ μ hprod C n hn hC f hadv_μ
  let T : ℝ := κ * C * (n : ℝ) / (Real.logb 2 (C * (n : ℝ))) ^ 2
  rw [← advDist_prodDistPow_equivFin μ n T f]
  set μ' := μ.map (Prod.map (Fintype.equivFin X) (Fintype.equivFin Y))
  set f' := fun x' y' => f ((Fintype.equivFin X).symm x') ((Fintype.equivFin Y).symm y')
  have hprod' : IsProductDist μ' :=
    isProductDist_map_equiv (Fintype.equivFin X) (Fintype.equivFin Y) hprod
  have hadv_μ' : advDist μ' C f' < κ := by
    simpa [μ', f', advDist_equiv (Fintype.equivFin X) (Fintype.equivFin Y) μ C f] using hadv_μ
  have hC_ge2 : (2 : ℝ) < C := lt_of_le_of_lt (by rw [le_div_iff₀ hκ_pos]; linarith) hC
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hCn_ge2 : (2 : ℝ) ≤ C * (n : ℝ) := by nlinarith
  have hlogCn_ge1 : 1 ≤ Real.logb 2 (C * (n : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; exact hCn_ge2
  have hT0 : 0 ≤ T := by dsimp only [T]; positivity
  by_contra hge
  push Not at hge
  obtain ⟨M', _, _, p', hM'_bool, hp'_proto, hp'_xy, hp'_M⟩ :=
    step12_bit_core hss hn hκ_pos (by linarith) hT0 hge
  set d := ⌊T⌋₊
  set I := max 1 (T / (n : ℝ))
  by_cases hTn : 1 ≤ T / (n : ℝ)
  · have hI_eq : I = T / (n : ℝ) := max_eq_right hTn
    have hT_ge1 : 1 ≤ T := by
      have : 1 * (n : ℝ) ≤ T := (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mp hTn
      linarith
    have hd_real : (d : ℝ) ≤ T := Nat.floor_le hT0
    have h2d2_le : ((2 * d + 2 : ℕ) : ℝ) ≤ 4 * C * (n : ℝ) := by
      have hT_le_Cn : T ≤ C * (n : ℝ) := by
        dsimp only [T]
        have h1 : κ * C * (n : ℝ) ≤ C * (n : ℝ) := by nlinarith
        have hsq : 1 ≤ (Real.logb 2 (C * (n : ℝ))) ^ 2 := by nlinarith
        exact (div_le_self (by positivity) hsq).trans h1
      push_cast; linarith
    have hlog2d2 : Real.logb 2 ((2 * d + 2 : ℕ) : ℝ) ≤ 3 * Real.logb 2 (C * (n : ℝ)) := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2d2_le
      have hrhs : Real.logb 2 (4 * C * (n : ℝ)) = 2 + Real.logb 2 (C * (n : ℝ)) := by
        rw [mul_assoc, Real.logb_mul (by norm_num) (by positivity),
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          Real.logb_rpow (by norm_num) (by norm_num)]
      linarith
    have hlog2d2_nn : 0 ≤ Real.logb 2 ((2 * d + 2 : ℕ) : ℝ) :=
      Real.logb_nonneg (by norm_num) (by push_cast; linarith)
    have hsq_le : (Real.logb 2 ((2 * d + 2 : ℕ) : ℝ)) ^ 2 ≤
        9 * (Real.logb 2 (C * (n : ℝ))) ^ 2 := by
      have := pow_le_pow_left₀ hlog2d2_nn hlog2d2 2
      linarith [show (3 * Real.logb 2 (C * (n : ℝ))) ^ 2 =
        9 * (Real.logb 2 (C * (n : ℝ))) ^ 2 by ring]
    have hI_val : I = κ * C / (Real.logb 2 (C * (n : ℝ))) ^ 2 := by
      rw [hI_eq]; dsimp only [T]
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn_ne]
    have hcost_le : Δ_ext * I * (Real.logb 2 ((2 * d + 2 : ℕ) : ℝ)) ^ 2 ≤ C := by
      have h1 : I * (Real.logb 2 ((2 * d + 2 : ℕ) : ℝ)) ^ 2 ≤ 9 * κ * C := by
        rw [hI_val]
        calc
          κ * C / (Real.logb 2 (C * (n : ℝ))) ^ 2 * (Real.logb 2 ((2 * d + 2 : ℕ) : ℝ)) ^ 2
            ≤ κ * C / (Real.logb 2 (C * (n : ℝ))) ^ 2 * (9 * (Real.logb 2 (C * (n : ℝ))) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq_le (by positivity)
          _ = 9 * κ * C := by
            have hne_sq : (Real.logb 2 (C * (n : ℝ))) ^ 2 ≠ 0 := by positivity
            field_simp [hne_sq]
      have hκΔ : 9 * Δ_ext * κ ≤ 1 := by
        have := (le_div_iff₀ (by positivity : 0 < 10 * Δ_ext)).mp hκ_ext
        have hpos : 0 ≤ Δ_ext * κ := by positivity
        linarith
      calc
        Δ_ext * I * (Real.logb 2 ((2 * d + 2 : ℕ) : ℝ)) ^ 2
          = Δ_ext * (I * (Real.logb 2 ((2 * d + 2 : ℕ) : ℝ)) ^ 2) := by ring
        _ ≤ Δ_ext * (9 * κ * C) := mul_le_mul_of_nonneg_left h1 hΔ_ext_pos.le
        _ = (9 * Δ_ext * κ) * C := by ring
        _ ≤ 1 * C := mul_le_mul_of_nonneg_right hκΔ (by linarith)
        _ = C := one_mul C
    have hp'_ext : extMarginalInfo I p' f' ≤ ((α₀ * I : ℝ) : EReal) := by
      rw [extMarginalInfo_eq_marginalInfo_of_prod (hp'_xy.symm ▸ hprod') I f']; exact hp'_M
    have hext_lb := hext (by omega : 2 ≤ 2 * d + 2) hM'_bool hp'_proto
      (le_max_left 1 (T / (n : ℝ))) hp'_ext
    rw [hp'_xy] at hext_lb
    have hmono := advDist_mono μ' (by positivity) hcost_le f'
    have hκ_lt : κ < 1 / Δ_ext := by
      have : 1 / (10 * Δ_ext) < 1 / Δ_ext := one_div_lt_one_div_of_lt hΔ_ext_pos (by linarith)
      linarith
    linarith
  · have hI_eq : I = 1 := max_eq_left (le_of_not_ge hTn)
    rw [hI_eq] at hp'_M
    have hbr_lb := hbr hp'_proto le_rfl hp'_M
    simp only [hp'_xy, mul_one] at hbr_lb
    have hΔ_le_C : Δ_br ≤ C := by
      have h1 : 2 * Δ_br ≤ 1 / κ := by
        rw [le_div_iff₀ hκ_pos]
        have := (le_div_iff₀ (by positivity : 0 < 2 * Δ_br)).mp hκ_br1; linarith
      linarith
    have hmono := advDist_mono μ' hΔ_br_pos.le hΔ_le_C f'
    have hκ_lt : κ < Real.exp (-Δ_br) := by linarith [Real.exp_pos (-Δ_br)]
    linarith

/-- **Corollary 3 (`main.tex:236-239`)**:
There is a universal constant $\kappa > 0$ such that for every product distribution $\mu$ on
$X \times Y$, all $n \ge 1$, $C > 1 / \kappa$, and every Boolean function
$f : X \times Y \to \mathrm{Bool}$, if $\mathsf{adv}_\mu(C, f) < \kappa$, then
$$\mathsf{suc}_{\mu^n}\!\left(\frac{\kappa C n}{\log_2^2(C n)}, f^n\right) < \exp(-\kappa n).$$ -/
theorem cor_tuple_prod :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {X Y : Type*} [Fintype X] [Fintype Y] {μ : PMF (X × Y)},
        IsProductDist μ →
        ∀ {C : ℝ} {n : ℕ}, 0 < n → 1 / κ < C → ∀ (f : X → Y → Bool),
        advDist μ C f < κ →
        sucDist (prodDistPow μ n) (κ * C * (n : ℝ) / (Real.logb 2 (C * (n : ℝ))) ^ 2)
          (tuplePow f n) < Real.exp (-κ * (n : ℝ)) := by
  obtain ⟨κ₀, hκ₀_pos, hmain3⟩ := thm_main3_prod
  let N₀ : ℝ := max 32 (8 / κ₀)
  let κ : ℝ := min (1 / (4 * N₀)) (min (κ₀ / 8) (1 / 32))
  obtain ⟨_, hN₀_pos, hκ_pos, hκ_N₀, hκ_κ₀, hκ_32⟩ := exists_tuple_kappa hκ₀_pos
  refine ⟨κ, hκ_pos, ?_⟩
  intro X Y _ _ μ hprod C n hn hC f hadv_lt
  have hC_ge32 : (32 : ℝ) < C := lt_of_le_of_lt (by rw [le_div_iff₀ hκ_pos]; linarith) hC
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogCn_ge1 : 1 ≤ Real.logb 2 (C * (n : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by nlinarith), Real.rpow_one]; nlinarith
  let T : ℝ := κ * C * (n : ℝ) / (Real.logb 2 (C * (n : ℝ))) ^ 2
  have hT0 : 0 ≤ T := by dsimp only [T]; positivity
  by_cases hn_large : N₀ ≤ (n : ℝ)
  · have hC_gt0 : 1 / κ₀ < C := lt_of_le_of_lt
      (one_div_le_one_div_of_le hκ_pos (by linarith)) hC
    have hxor : ∀ m : ℕ, 0 < m → m ≤ n → n ≤ 4 * m →
        advDist (prodDistPow μ m) T (xorPow f m) ≤ Real.exp (-κ₀ * (n : ℝ) / 4) := by
      intro m hm hmn hn4m
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      have hn4m_r : (n : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hn4m
      have hlogCm_ge1 : 1 ≤ Real.logb 2 (C * (m : ℝ)) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by nlinarith), Real.rpow_one]; nlinarith
      have hlog_le : Real.logb 2 (C * (m : ℝ)) ≤ Real.logb 2 (C * (n : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by nlinarith) (by nlinarith)
      have hsq_le : (Real.logb 2 (C * (m : ℝ))) ^ 2 ≤ (Real.logb 2 (C * (n : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hlog_le 2
      have hT_le : T ≤ κ₀ * C * (m : ℝ) / (Real.logb 2 (C * (m : ℝ))) ^ 2 := by
        dsimp only [T]
        refine div_le_div₀ (by positivity) ?_ (by positivity) hsq_le
        calc
          κ * C * (n : ℝ) ≤ κ * C * (4 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hn4m_r (by positivity)
          _ = (4 * κ) * (C * (m : ℝ)) := by ring
          _ ≤ κ₀ * (C * (m : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = κ₀ * C * (m : ℝ) := by ring
      have h1 := (advDist_mono (prodDistPow μ m) hT0 hT_le (xorPow f m)).trans
        (hmain3 hprod hm hC_gt0 f (by linarith)).le
      exact h1.trans (Real.exp_le_exp.mpr (by nlinarith))
    have hred := sucDist_tuplePow_le_of_xorPow hn hT0 (Real.exp_pos _).le hxor
    exact lt_of_le_of_lt hred (exp_sum_lt_exp_of_large hκ₀_pos hκ_pos hκ_32 hκ_κ₀ hn_large)
  · have hκn : κ * (n : ℝ) ≤ 1 / 4 :=
      mul_le_quarter_of_lt hκ_pos hN₀_pos hκ_N₀ (lt_of_not_ge hn_large)
    have hT_le_C : T ≤ C := by
      dsimp only [T]
      have hsq_ge1 : 1 ≤ (Real.logb 2 (C * (n : ℝ))) ^ 2 := by nlinarith
      exact (div_le_self (by positivity) hsq_ge1).trans (by nlinarith)
    have hproj := sucDist_tuplePow_le_half_one_add_advDist (μ := μ) (f := f) hn hT0
    have hmono := advDist_mono μ hT0 hT_le_C f
    have hlt1 : (1 + advDist μ C f) / 2 < (1 + κ) / 2 := by linarith
    exact lt_of_le_of_lt (hproj.trans (by linarith))
      (hlt1.trans (half_one_add_lt_exp_neg (by linarith) hκn))

/-! ### Theorem 1.15 (`maintheoremround`) and Corollaries 4–5 (`main.tex:241-252`) -/

/-- **Theorem (`maintheoremround`, `main.tex:241-244`)**:
There is a universal constant $\kappa > 0$ such that for all $n \ge 1$, $r \in \mathbb{N}$,
$C > (r \log_2 r + 1) / \kappa$, every input distribution $\mu$ on $X \times Y$, and every Boolean
function $f : X \times Y \to \mathrm{Bool}$, if $\mathsf{adv}^r_\mu(C, f) < \kappa$, then
$$\mathsf{adv}^r_{\mu^n}\!\left(\left(\frac{\kappa C}{r} - \log_2 r\right) n, f^{\oplus n}\right)
  < \exp(-\kappa n).$$ -/
theorem thm_main_round :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {X Y : Type*} [Fintype X] [Fintype Y] {μ : PMF (X × Y)} {r n : ℕ} {C : ℝ},
        0 < n → ((r : ℝ) * Real.logb 2 (r : ℝ) + 1) / κ < C →
        ∀ (f : X → Y → Bool),
        advDistRounds r μ C f < κ →
        advDistRounds r (prodDistPow μ n) ((κ * C / (r : ℝ) - Real.logb 2 (r : ℝ)) * (n : ℝ))
          (xorPow f n) < Real.exp (-κ * (n : ℝ)) := by
  obtain ⟨Δ_ss, hΔ_ss_pos, hss⟩ := thm_single_shot_marg_bound.{0}
  let α₀ : ℝ := 1300 + Δ_ss * (1 + Real.logb 2 1300)
  have hα₀_pos : 0 < α₀ := alpha0_pos_of_pos hΔ_ss_pos
  obtain ⟨Δ_br, hΔ_br_pos, hbr⟩ := thm_bounded_round_sim.{0} hα₀_pos
  let κ : ℝ := min (1 / 3) (1 / (3 * Δ_br))
  have hκ_pos : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ_third : κ ≤ 1 / 3 := min_le_left _ _
  have hκ_br : κ ≤ 1 / (3 * Δ_br) := min_le_right _ _
  refine ⟨κ, hκ_pos, ?_⟩
  intro X Y _ _ μ r n C hn hC f hadv_μ
  have hlogr_nn : 0 ≤ Real.logb 2 (r : ℝ) := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ r by omega))
  have hC_pos : 0 < C := lt_of_le_of_lt (by positivity) hC
  have hC_ge1 : 1 ≤ C := by
    have h1 : 1 / κ ≤ ((r : ℝ) * Real.logb 2 (r : ℝ) + 1) / κ :=
      div_le_div_of_nonneg_right (by nlinarith) hκ_pos.le
    have h2 : (3 : ℝ) ≤ 1 / κ := by rw [le_div_iff₀ hκ_pos]; linarith
    linarith
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Nat.cast_zero, div_zero, Real.logb_zero, sub_self, zero_mul]
    exact advDistRounds_zero_xorPow_lt hn hC_pos.le hκ_pos hκ_third hadv_μ
  by_cases hr1 : r = 1
  · subst hr1
    simp only [Nat.cast_one, div_one, Real.logb_one, sub_zero]
    obtain ⟨⟨x₀, y₀⟩, _⟩ := μ.support_nonempty
    have : Nonempty X := ⟨x₀⟩
    have : Nonempty Y := ⟨y₀⟩
    have hle := advDistRounds_one_xorPow_le (T := κ * C * (n : ℝ)) hC_ge1 (by positivity)
      hadv_μ.le n
    have hκ_lt_exp : κ < Real.exp (-κ) := by
      have hexp : 1 - κ ≤ Real.exp (-κ) := by linarith [Real.add_one_le_exp (-κ)]
      linarith
    have hpow_lt : κ ^ n < Real.exp (-κ * (n : ℝ)) := by
      calc
        κ ^ n < (Real.exp (-κ)) ^ n := pow_lt_pow_left₀ hκ_lt_exp hκ_pos.le hn.ne'
        _ = Real.exp (-κ * (n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    exact lt_of_le_of_lt hle hpow_lt
  have hr2 : 2 ≤ r := by omega
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hlogr_ge1 : 1 ≤ Real.logb 2 (r : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; exact hr_ge2
  let T : ℝ := (κ * C / (r : ℝ) - Real.logb 2 (r : ℝ)) * (n : ℝ)
  rw [← advDistRounds_prodDistPow_equivFin r μ n T f]
  set μ' := μ.map (Prod.map (Fintype.equivFin X) (Fintype.equivFin Y))
  set f' := fun x' y' => f ((Fintype.equivFin X).symm x') ((Fintype.equivFin Y).symm y')
  have hadv_μ' : advDistRounds r μ' C f' < κ := by
    simpa [μ', f', advDistRounds_equiv (Fintype.equivFin X) (Fintype.equivFin Y) r μ C f] using
      hadv_μ
  have hκC_gt : (r : ℝ) * Real.logb 2 (r : ℝ) + 1 < κ * C := by
    have := (div_lt_iff₀ hκ_pos).mp hC; linarith
  have hκC_nn : 0 ≤ κ * C := by positivity
  have hT_pos : 0 < T := by
    have h1 : Real.logb 2 (r : ℝ) < κ * C / (r : ℝ) := by
      rw [lt_div_iff₀ (by linarith)]; linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    dsimp only [T]; exact mul_pos (by linarith) hn_pos
  obtain ⟨⟨x₀', y₀'⟩, _⟩ := μ'.support_nonempty
  have : Nonempty (Fin (Fintype.card X)) := ⟨x₀'⟩
  have : Nonempty (Fin (Fintype.card Y)) := ⟨y₀'⟩
  by_contra hge
  push Not at hge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hexp_lt : Real.exp (-2 * κ * (n : ℝ)) < Real.exp (-κ * (n : ℝ)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hne_set : { v : ℝ | ∃ π : PublicCoin (Fin n → Fin (Fintype.card X))
      (Fin n → Fin (Fintype.card Y)) Bool,
      PublicCoinHasCostRounds π T r ∧
        v = protoAdvDist π (prodDistPow μ' n) (xorPow f' n) }.Nonempty := by
    refine ⟨_, PMF.pure (Protocol.output false), ⟨fun p hp => ?_, fun p hp => ?_⟩, rfl⟩
    · rw [PMF.mem_support_pure_iff] at hp; subst hp; simpa using hT_pos.le
    · rw [PMF.mem_support_pure_iff] at hp; subst hp; simp
  obtain ⟨_, ⟨π, hπ_cost, rfl⟩, hπ_gt⟩ := exists_lt_of_lt_csSup hne_set (lt_of_lt_of_le hexp_lt hge)
  obtain ⟨proto, hproto_mem, hproto_ge⟩ := exists_det_proto_ge_advDist (μ := prodDistPow μ' n)
    (f := xorPow f' n) hπ_cost.1
  let d := ⌊T⌋₊
  have hd_le : proto.depth ≤ d := (Nat.le_floor_iff hT_pos.le).mpr (hπ_cost.1 proto hproto_mem)
  have hr_le : protocolRounds proto ≤ r := hπ_cost.2 proto hproto_mem
  let I : ℝ := max 1 (T / (n : ℝ))
  have hI_ge1 : 1 ≤ I := le_max_left _ _
  have hT_le_In : T ≤ I * (n : ℝ) := (div_le_iff₀ hn_pos).mp (le_max_right _ _)
  have hcost_le : Δ_br * (r : ℝ) * (I + Real.logb 2 (r : ℝ)) ≤ C := by
    have hIr_le : (r : ℝ) * (I + Real.logb 2 (r : ℝ)) ≤ 2 * κ * C := by
      have h1 : I ≤ max 1 (κ * C / (r : ℝ) - Real.logb 2 (r : ℝ)) := by
        dsimp only [I, T]; rw [mul_div_cancel_right₀ _ hn_pos.ne']
      rcases max_choice 1 (κ * C / (r : ℝ) - Real.logb 2 (r : ℝ)) with hm | hm
      · rw [hm] at h1; nlinarith [hlogr_ge1, hκC_gt]
      · rw [hm] at h1
        have h2 : I + Real.logb 2 (r : ℝ) ≤ κ * C / (r : ℝ) := by linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (r : ℝ) by linarith)
        rw [mul_div_cancel₀ _ (by linarith : (r : ℝ) ≠ 0)] at h3
        linarith
    have hκΔ : 2 * Δ_br * κ ≤ 1 := by
      have := (le_div_iff₀ (by positivity : 0 < 3 * Δ_br)).mp hκ_br
      have hpos : 0 ≤ Δ_br * κ := by positivity
      linarith
    calc
      Δ_br * (r : ℝ) * (I + Real.logb 2 (r : ℝ))
        = Δ_br * ((r : ℝ) * (I + Real.logb 2 (r : ℝ))) := by ring
      _ ≤ Δ_br * (2 * κ * C) := mul_le_mul_of_nonneg_left hIr_le hΔ_br_pos.le
      _ = (2 * Δ_br * κ) * C := by ring
      _ ≤ 1 * C := mul_le_mul_of_nonneg_right hκΔ hC_pos.le
      _ = C := one_mul C
  have hκ_lt : κ < 1 / Δ_br := by
    have : 1 / (3 * Δ_br) < 1 / Δ_br := one_div_lt_one_div_of_lt hΔ_br_pos (by linarith)
    linarith
  have hd_real : (d : ℝ) ≤ T := Nat.floor_le hT_pos.le
  cases hproto_eq : proto with
  | output b =>
    exact main_round_contra hss hbr hn hr2 hκ_pos (by linarith) hT_pos.le hd_real hI_ge1 hT_le_In
      hΔ_br_pos hcost_le hκ_lt μ' f' (Protocol.output b) (hproto_eq ▸ hd_le) (hproto_eq ▸ hr_le)
      (fun _ _ _ h => by cases h) (lt_of_lt_of_le hπ_gt (hproto_eq ▸ hproto_ge)) hadv_μ'
  | alice s p₀ p₁ =>
    exact main_round_contra hss hbr hn hr2 hκ_pos (by linarith) hT_pos.le hd_real hI_ge1 hT_le_In
      hΔ_br_pos hcost_le hκ_lt μ' f' (Protocol.alice s p₀ p₁) (hproto_eq ▸ hd_le)
      (hproto_eq ▸ hr_le) (fun _ _ _ h => by cases h)
      (lt_of_lt_of_le hπ_gt (hproto_eq ▸ hproto_ge)) hadv_μ'
  | bob s p₀ p₁ =>
    have hswap_adv : protoAdvDist (PMF.pure (Protocol.bob s p₀ p₁).swap)
        (prodDistPow (μ'.map Prod.swap) n) (xorPow (fun y x => f' x y) n) =
        protoAdvDist (PMF.pure (Protocol.bob s p₀ p₁)) (prodDistPow μ' n) (xorPow f' n) := by
      rw [protoAdvDist_pure, protoAdvDist_pure, ← prodDistPow_swap μ' n,
        ← (Equiv.prodComm (Fin n → Fin (Fintype.card X)) (Fin n → Fin (Fintype.card Y))).sum_comp]
      refine Finset.sum_congr rfl fun xy _ => ?_
      have hμs : (prodDistPow μ' n).map Prod.swap (xy.2, xy.1) = prodDistPow μ' n xy :=
        PMF.map_apply_of_injective _ (Equiv.prodComm _ _).injective xy
      rw [Equiv.prodComm_apply, Prod.swap_prod_mk, hμs, Protocol.run_swap]; rfl
    have hswap_dist : advDistRounds r (μ'.map Prod.swap) C (fun y x => f' x y) < κ := by
      rwa [advDistRounds_swap]
    exact main_round_contra hss hbr hn hr2 hκ_pos (by linarith) hT_pos.le hd_real hI_ge1 hT_le_In
      hΔ_br_pos hcost_le hκ_lt (μ'.map Prod.swap) (fun y x => f' x y) (Protocol.bob s p₀ p₁).swap
      (by rw [Protocol.depth_swap]; exact hproto_eq ▸ hd_le)
      (by rw [protocolRounds_swap]; exact hproto_eq ▸ hr_le)
      (fun _ _ _ h => by simp [Protocol.swap] at h)
      (hswap_adv ▸ lt_of_lt_of_le hπ_gt (hproto_eq ▸ hproto_ge)) hswap_dist

/-- **Corollary 4 (`main.tex:247-248`)**:
There is a universal constant $\kappa > 0$ such that for all $n \ge 1$, $r \in \mathbb{N}$,
$C > 7 (r \log_2 r) / \kappa$, every input distribution $\mu$ on $X \times Y$, and every Boolean
function $f : X \times Y \to \mathrm{Bool}$, if $\mathsf{adv}^r_\mu(C, f) < \kappa$, then
$$\mathsf{suc}^r_{\mu^n}\!\left(\left(\frac{\kappa C}{r} - \log_2 r\right) n, f^n\right)
  < \exp(-\kappa n).$$ -/
theorem cor_tuple_round_dist :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {X Y : Type*} [Fintype X] [Fintype Y] {μ : PMF (X × Y)} {r n : ℕ} {C : ℝ},
        0 < n → 7 * ((r : ℝ) * Real.logb 2 (r : ℝ)) / κ < C →
        ∀ (f : X → Y → Bool),
        advDistRounds r μ C f < κ →
        sucDistRounds r (prodDistPow μ n) ((κ * C / (r : ℝ) - Real.logb 2 (r : ℝ)) * (n : ℝ))
          (tuplePow f n) < Real.exp (-κ * (n : ℝ)) := by
  obtain ⟨κ₀, hκ₀_pos, hround⟩ := thm_main_round
  let N₀ : ℝ := max 32 (8 / κ₀)
  let κ : ℝ := min (1 / (4 * N₀)) (min (κ₀ / 8) (1 / 32))
  obtain ⟨hN₀_ge32, hN₀_pos, hκ_pos, hκ_N₀, hκ_κ₀, hκ_32⟩ := exists_tuple_kappa hκ₀_pos
  refine ⟨κ, hκ_pos, ?_⟩
  intro X Y _ _ μ r n C hn hC f hadv_lt
  have hlogr_nn : 0 ≤ Real.logb 2 (r : ℝ) := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ r by omega))
  have hC_pos : 0 < C := lt_of_le_of_lt (by positivity) hC
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Nat.cast_zero, div_zero, Real.logb_zero, sub_self, zero_mul]
    have hleaf := sucDistRounds_tuplePow_leaf_le (r := 0) (n := n) hC_pos.le le_rfl hκ_pos.le
      hadv_lt.le
    simp only [Nat.floor_zero, pow_zero, one_mul] at hleaf
    have hbase : (1 + κ) / 2 < Real.exp (-κ) := by
      have hexp : 1 - κ ≤ Real.exp (-κ) := by linarith [Real.add_one_le_exp (-κ)]
      linarith
    have hpow : ((1 + κ) / 2) ^ n < Real.exp (-κ * (n : ℝ)) := by
      calc
        ((1 + κ) / 2) ^ n < (Real.exp (-κ)) ^ n :=
          pow_lt_pow_left₀ hbase (by positivity) hn.ne'
        _ = Real.exp (-κ * (n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    exact lt_of_le_of_lt hleaf hpow
  by_cases hr1 : r = 1
  · subst hr1
    simp only [Nat.cast_one, div_one, Real.logb_one, sub_zero]
    let T : ℝ := κ * C * (n : ℝ)
    have hT0 : 0 ≤ T := by dsimp only [T]; positivity
    by_cases hC1 : 1 ≤ C
    · by_cases hn_large : N₀ ≤ (n : ℝ)
      · obtain ⟨⟨x₀, y₀⟩, _⟩ := μ.support_nonempty
        have : Nonempty X := ⟨x₀⟩
        have : Nonempty Y := ⟨y₀⟩
        have hxor : ∀ m : ℕ, 0 < m → m ≤ n → n ≤ 4 * m →
            advDistRounds 1 (prodDistPow μ m) T (xorPow f m) ≤ Real.exp (-1 * (n : ℝ) / 4) := by
          intro m hm _ hn4m
          have h1 := advDistRounds_one_xorPow_le hC1 hT0 hadv_lt.le m
          have hκ_exp : κ ≤ Real.exp (-1) := by
            have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
            rw [Real.exp_neg]
            have : (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ := by
              rw [one_div]; exact inv_anti₀ (Real.exp_pos 1) he
            linarith
          have h2 : κ ^ m ≤ Real.exp (-(m : ℝ)) := by
            calc
              κ ^ m ≤ (Real.exp (-1)) ^ m := pow_le_pow_left₀ hκ_pos.le hκ_exp m
              _ = Real.exp (-(m : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          have hn4m_r : (n : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hn4m
          exact (h1.trans h2).trans (Real.exp_le_exp.mpr (by linarith))
        have hred := sucDistRounds_tuplePow_le_of_xorPow hn hT0 (Real.exp_pos _).le hxor
        exact lt_of_le_of_lt hred (exp_sum_lt_exp_of_large (κ₀ := 1) (n := n) (by norm_num)
          hκ_pos hκ_32 (by linarith) (by rw [show max (32 : ℝ) (8 / 1) = 32 by norm_num]; linarith))
      · have hκn : κ * (n : ℝ) ≤ 1 / 4 :=
          mul_le_quarter_of_lt hκ_pos hN₀_pos hκ_N₀ (lt_of_not_ge hn_large)
        have hT_le_C : T ≤ C := by dsimp only [T]; nlinarith
        have hproj := sucDistRounds_tuplePow_le_half_one_add_advDistRounds
          (r := 1) (μ := μ) (f := f) hn hT0
        have hmono := advDistRounds_mono 1 μ hT0 hT_le_C f
        have hlt1 : (1 + advDistRounds 1 μ C f) / 2 < (1 + κ) / 2 := by linarith
        exact lt_of_le_of_lt (hproj.trans (by linarith))
          (hlt1.trans (half_one_add_lt_exp_neg (by linarith) hκn))
    · have hC_lt1 : C < 1 := lt_of_not_ge hC1
      have hleaf := sucDistRounds_tuplePow_leaf_le (r := 1) (n := n) hC_pos.le hT0 hκ_pos.le
        hadv_lt.le
      have hfl_le : (⌊T⌋₊ : ℝ) ≤ κ * (n : ℝ) := by
        have h1 : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le hT0
        dsimp only [T] at h1; nlinarith
      have h2_le : (2 : ℝ) ^ ⌊T⌋₊ ≤ (Real.exp κ) ^ n := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), ← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have hln2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        nlinarith [Nat.cast_nonneg (α := ℝ) ⌊T⌋₊]
      have hbase_lt : Real.exp κ * ((1 + κ) / 2) < Real.exp (-κ) := by
        have h1 : (1 + κ) / 2 ≤ 3 / 4 := by linarith
        have h2 : Real.exp (-2 * κ) ≥ 1 - 2 * κ := by linarith [Real.add_one_le_exp (-2 * κ)]
        have h3 : (3 / 4 : ℝ) < Real.exp (-2 * κ) := by linarith
        have h4 : Real.exp κ * Real.exp (-2 * κ) = Real.exp (-κ) := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith [Real.exp_pos κ]
      calc
        sucDistRounds 1 (prodDistPow μ n) T (tuplePow f n)
          ≤ (2 : ℝ) ^ ⌊T⌋₊ * ((1 + κ) / 2) ^ n := hleaf
        _ ≤ (Real.exp κ) ^ n * ((1 + κ) / 2) ^ n :=
          mul_le_mul_of_nonneg_right h2_le (by positivity)
        _ = (Real.exp κ * ((1 + κ) / 2)) ^ n := (mul_pow _ _ n).symm
        _ < (Real.exp (-κ)) ^ n := pow_lt_pow_left₀ hbase_lt (by positivity) hn.ne'
        _ = Real.exp (-κ * (n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hr2 : 2 ≤ r := by omega
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hlogr_ge1 : 1 ≤ Real.logb 2 (r : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; exact hr_ge2
  let T : ℝ := (κ * C / (r : ℝ) - Real.logb 2 (r : ℝ)) * (n : ℝ)
  have hκC_gt : 7 * ((r : ℝ) * Real.logb 2 (r : ℝ)) < κ * C := by
    have := (div_lt_iff₀ hκ_pos).mp hC; linarith
  have hT_pos : 0 < T := by
    have h1 : Real.logb 2 (r : ℝ) < κ * C / (r : ℝ) := by
      rw [lt_div_iff₀ (by linarith)]; nlinarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    dsimp only [T]; exact mul_pos (by linarith) hn_pos
  by_cases hn_large : N₀ ≤ (n : ℝ)
  · have hC_gt0 : ((r : ℝ) * Real.logb 2 (r : ℝ) + 1) / κ₀ < C := by
      have h1 : (r : ℝ) * Real.logb 2 (r : ℝ) + 1 ≤ 7 * ((r : ℝ) * Real.logb 2 (r : ℝ)) := by
        nlinarith
      have h2 : ((r : ℝ) * Real.logb 2 (r : ℝ) + 1) / κ₀ ≤
          7 * ((r : ℝ) * Real.logb 2 (r : ℝ)) / κ :=
        div_le_div₀ (by positivity) h1 hκ_pos (by linarith)
      linarith
    have hxor : ∀ m : ℕ, 0 < m → m ≤ n → n ≤ 4 * m →
        advDistRounds r (prodDistPow μ m) T (xorPow f m) ≤ Real.exp (-κ₀ * (n : ℝ) / 4) := by
      intro m hm _ hn4m
      have hn4m_r : (n : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hn4m
      have h4_le : 4 * (κ * C / (r : ℝ) - Real.logb 2 (r : ℝ)) ≤
          κ₀ * C / (r : ℝ) - Real.logb 2 (r : ℝ) := by
        have h4κ : 4 * κ * C / (r : ℝ) ≤ κ₀ * C / (r : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith) (by linarith)
        have hrew : 4 * (κ * C / (r : ℝ)) = 4 * κ * C / (r : ℝ) := by ring
        linarith
      have hT_le : T ≤ (κ₀ * C / (r : ℝ) - Real.logb 2 (r : ℝ)) * (m : ℝ) := by
        dsimp only [T]
        have hpos_f : 0 ≤ κ * C / (r : ℝ) - Real.logb 2 (r : ℝ) := by
          rw [sub_nonneg, le_div_iff₀ (by linarith)]; nlinarith
        calc
          (κ * C / (r : ℝ) - Real.logb 2 (r : ℝ)) * (n : ℝ)
            ≤ (κ * C / (r : ℝ) - Real.logb 2 (r : ℝ)) * (4 * (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hn4m_r hpos_f
          _ = (4 * (κ * C / (r : ℝ) - Real.logb 2 (r : ℝ))) * (m : ℝ) := by ring
          _ ≤ (κ₀ * C / (r : ℝ) - Real.logb 2 (r : ℝ)) * (m : ℝ) :=
              mul_le_mul_of_nonneg_right h4_le (by positivity)
      have h1 := (advDistRounds_mono r (prodDistPow μ m) hT_pos.le hT_le (xorPow f m)).trans
        (hround hm hC_gt0 f (by linarith)).le
      exact h1.trans (Real.exp_le_exp.mpr (by nlinarith))
    have hred := sucDistRounds_tuplePow_le_of_xorPow hn hT_pos.le (Real.exp_pos _).le hxor
    exact lt_of_le_of_lt hred (exp_sum_lt_exp_of_large hκ₀_pos hκ_pos hκ_32 hκ_κ₀ hn_large)
  · have hκn : κ * (n : ℝ) ≤ 1 / 4 :=
      mul_le_quarter_of_lt hκ_pos hN₀_pos hκ_N₀ (lt_of_not_ge hn_large)
    have hT_le_C : T ≤ C := by
      dsimp only [T]
      have h1 : κ * C / (r : ℝ) - Real.logb 2 (r : ℝ) ≤ κ * C := by
        have : κ * C / (r : ℝ) ≤ κ * C := div_le_self (by positivity) (by linarith)
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (n : ℝ) by positivity)
      nlinarith
    have hproj := sucDistRounds_tuplePow_le_half_one_add_advDistRounds
      (r := r) (μ := μ) (f := f) hn hT_pos.le
    have hmono := advDistRounds_mono r μ hT_pos.le hT_le_C f
    have hlt1 : (1 + advDistRounds r μ C f) / 2 < (1 + κ) / 2 := by linarith
    exact lt_of_le_of_lt (hproj.trans (by linarith))
      (hlt1.trans (half_one_add_lt_exp_neg (by linarith) hκn))

/-- **Corollary 5 (`main.tex:250-252`)**:
There is a universal constant $\kappa > 0$ such that for all $n \ge 1$, $r \in \mathbb{N}$,
$C > 7 (r \log_2 r) / \kappa$, and every Boolean function $f : X \times Y \to \mathrm{Bool}$,
if $\mathsf{adv}^r(C, f) < \kappa$, then
$$\mathsf{suc}^r\!\left(\left(\frac{\kappa C}{r} - \log_2 r\right) n, f^n\right)
  < \exp(-\kappa n).$$ -/
theorem cor_tuple_round_worst :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {X Y : Type*} [Fintype X] [Fintype Y] {r n : ℕ} {C : ℝ},
        0 < n → 7 * ((r : ℝ) * Real.logb 2 (r : ℝ)) / κ < C →
        ∀ (f : X → Y → Bool),
        advRounds r C f < κ →
        sucRounds r ((κ * C / (r : ℝ) - Real.logb 2 (r : ℝ)) * (n : ℝ)) (tuplePow f n) <
          Real.exp (-κ * (n : ℝ)) := by
  obtain ⟨κ, hκ_pos, hcor⟩ := cor_tuple_round_dist
  refine ⟨κ, hκ_pos, ?_⟩
  intro X Y _ _ r n C hn hC f hadv_lt
  have hlogr_nn : 0 ≤ Real.logb 2 (r : ℝ) := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ r by omega))
  have hC_pos : 0 < C := lt_of_le_of_lt (by positivity) hC
  let T : ℝ := (κ * C / (r : ℝ) - Real.logb 2 (r : ℝ)) * (n : ℝ)
  have hT0 : 0 ≤ T := by
    by_cases hr0 : r = 0
    · simp [T, hr0]
    · have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      have hκC_gt : 7 * ((r : ℝ) * Real.logb 2 (r : ℝ)) < κ * C := by
        have := (div_lt_iff₀ hκ_pos).mp hC; linarith
      have h1 : Real.logb 2 (r : ℝ) ≤ κ * C / (r : ℝ) := by
        rw [le_div_iff₀ hr_pos]; nlinarith
      dsimp only [T]; exact mul_nonneg (by linarith) (by positivity)
  by_cases hne : Nonempty X ∧ Nonempty Y
  swap
  · have hne_n : ¬(Nonempty (Fin n → X) ∧ Nonempty (Fin n → Y)) := fun ⟨⟨hx⟩, ⟨hy⟩⟩ =>
      hne ⟨⟨hx ⟨0, hn⟩⟩, ⟨hy ⟨0, hn⟩⟩⟩
    rw [sucRounds_eq_zero_of_not_nonempty r hT0 (tuplePow f n) hne_n]
    exact Real.exp_pos _
  rcases hne with ⟨_, _⟩
  rw [yao_advRounds r C f] at hadv_lt
  have hne_μ : { u : ℝ | ∃ μ : PMF (X × Y), u = advDistRounds r μ C f }.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›
    exact ⟨_, PMF.pure (x₀, y₀), rfl⟩
  obtain ⟨_, ⟨μ, rfl⟩, hμ_lt⟩ := exists_lt_of_csInf_lt hne_μ hadv_lt
  have hdist := hcor hn hC f hμ_lt
  have hsuc_le :
      sucRounds r T (tuplePow f n) ≤ sucDistRounds r (prodDistPow μ n) T (tuplePow f n) := by
    rw [yao_sucRounds r T (tuplePow f n)]
    exact csInf_le (bddBelow_sucDistRounds_set r hT0 (tuplePow f n)) ⟨prodDistPow μ n, rfl⟩
  exact lt_of_le_of_lt hsuc_le hdist

/-! ### Unconditional Non-Degenerate Joint Non-Vacuity Witness (`IP₂` on `{0, 1}² × {0, 1}²`) -/

/-- Two-bit inner product mod 2 on `(Fin 2 × Fin 2) × (Fin 2 × Fin 2)`. -/
@[expose] def innerProduct2 (x y : Fin 2 × Fin 2) : Bool :=
  xor (decide (x.1 = 1 ∧ y.1 = 1)) (decide (x.2 = 1 ∧ y.2 = 1))

/-- **Joint non-vacuity witness**: on the non-degenerate intended domain
$X = Y = \{0, 1\}^2$ ($|X| = |Y| = 4$) with the uniform product distribution $\mu$ and
$f = \mathrm{IP}_2$, all core predicates and quantities (`IsProductDist`, `IsProtocolDist`,
`ProtocolCommBound`, `expectedCondAdv`, `marginalInfo`, `extMarginalInfo`, `advDist`,
`advDistRounds`, `xorPow`, `tuplePow`) are simultaneously realized with non-trivial values. -/
theorem thm_nonvacuity_innerProduct2 :
    ∃ (μ : PMF ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)))
      (M : Fin 3 → Type) (_ : ∀ j, Fintype (M j)) (_ : ∀ j, Nonempty (M j))
      (p : PMF ((Fin 2 × Fin 2) × (Fin 2 × Fin 2) × Transcript M)),
      IsProductDist μ ∧
      IsProtocolDist p ∧
      margXY p = μ ∧
      ProtocolCommBound p 5 ∧
      expectedCondAdv p innerProduct2 = 1 ∧
      extMarginalInfo 1 p innerProduct2 = marginalInfo 1 p innerProduct2 ∧
      marginalInfo 1 p innerProduct2 ≠ ⊤ ∧
      advDist μ 0 innerProduct2 = 1 / 4 ∧
      advDistRounds 2 μ 5 innerProduct2 = 1 ∧
      innerProduct2 (0, 0) (0, 0) ≠ innerProduct2 (1, 0) (1, 0) ∧
      xorPow innerProduct2 2 (fun _ => (0, 0)) (fun _ => (0, 0)) ≠
        xorPow innerProduct2 2 (fun i => if i = 0 then (1, 0) else (0, 0)) (fun _ => (1, 0)) ∧
      tuplePow innerProduct2 2 (fun _ => (0, 0)) (fun _ => (0, 0)) ≠
        tuplePow innerProduct2 2 (fun _ => (1, 0)) (fun _ => (1, 0)) := by
  classical
  let μ : PMF ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) := PMF.uniformOfFintype _
  have hprod : IsProductDist μ := by
    intro x y
    have hμ : μ (x, y) = (16 : ℝ≥0∞)⁻¹ := by simp [μ, PMF.uniformOfFintype_apply]
    have h4_16 : (4 : ℝ≥0∞) * (16 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
      rw [show (16 : ℝ≥0∞) = 4 * 4 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
        (Or.inl (by norm_num)), ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
        one_mul]
    have h1 : μ.map Prod.fst x = (4 : ℝ≥0∞)⁻¹ := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single x]
      · simp [μ, PMF.uniformOfFintype_apply, h4_16]
      · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by simp [hx'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : μ.map Prod.snd y = (4 : ℝ≥0∞)⁻¹ := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm,
        Finset.sum_eq_single y]
      · simp [μ, PMF.uniformOfFintype_apply, h4_16]
      · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => by simp [hy'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hμ, h1, h2, show (16 : ℝ≥0∞) = 4 * 4 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  let M : Fin 3 → Type := fun j =>
    if j.val = 0 then Unit else if j.val = 1 then Fin 2 × Fin 2 else Bool
  have hFM : ∀ j, Fintype (M j) := fun j => by dsimp only [M]; split_ifs <;> infer_instance
  have hNM : ∀ j, Nonempty (M j) := fun j => by dsimp only [M]; split_ifs <;> infer_instance
  have hM0 : M 0 = Unit := by simp [M]
  have hM1 : M ⟨1, by omega⟩ = (Fin 2 × Fin 2) := by simp [M]
  have hM2 : M ⟨2, by omega⟩ = Bool := by simp [M]
  let πA : (i : { i : Fin 3 // 0 < i.val ∧ i.val % 2 = 1 }) →
      (Fin 2 × Fin 2) → PrefixLT M i.1 → PMF (M i.1) := fun i x _ =>
    have hi : i.1 = ⟨1, by omega⟩ := by
      rcases i with ⟨⟨v, hv⟩, hpos, hmod⟩; exact Fin.ext (by dsimp at hpos hmod ⊢; omega)
    PMF.pure (cast (hi ▸ hM1).symm x)
  let πB : (i : { i : Fin 3 // 0 < i.val ∧ i.val % 2 = 0 }) →
      (Fin 2 × Fin 2) → PrefixLT M i.1 → PMF (M i.1) := fun i y pre =>
    have hi : i.1 = ⟨2, by omega⟩ := by
      rcases i with ⟨⟨v, hv⟩, hpos, hmod⟩; exact Fin.ext (by dsimp at hpos hmod ⊢; omega)
    have hlt12 : (⟨1, by omega⟩ : Fin 3) < i.1 := by rw [hi, Fin.lt_def]; dsimp; omega
    let x' : Fin 2 × Fin 2 := cast hM1 (pre ⟨⟨1, by omega⟩, hlt12⟩)
    PMF.pure (cast (hi ▸ hM2).symm (innerProduct2 x' y))
  let p := mkProtocolDist μ (PMF.pure (cast hM0.symm ())) πA πB
  have hp_proto : IsProtocolDist p := isProtocolDist_mkProtocolDist _ _ _ _
  have hp_xy : margXY p = μ := margXY_mkProtocolDist _ _ _ _
  have hp_comm : ProtocolCommBound p 5 := by
    refine ProtocolCommBound.of_card_le p ?_
    have hprod_card : ∏ i : { i : Fin 3 // 0 < i.val }, Fintype.card (M i.1) = 8 := by
      have hcard1 : Fintype.card (M ⟨1, by omega⟩) = 4 := by
        rw [Fintype.card_congr (Equiv.cast hM1)]; decide
      have hcard2 : Fintype.card (M ⟨2, by omega⟩) = 2 := by
        rw [Fintype.card_congr (Equiv.cast hM2)]; decide
      let i1 : { i : Fin 3 // 0 < i.val } := ⟨⟨1, by omega⟩, by dsimp; omega⟩
      let i2 : { i : Fin 3 // 0 < i.val } := ⟨⟨2, by omega⟩, by dsimp; omega⟩
      have huniv : (Finset.univ : Finset { i : Fin 3 // 0 < i.val }) = {i1, i2} := by
        ext ⟨⟨v, hv⟩, hpos⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        by_cases hv1 : v = 1
        · left; subst hv1; rfl
        · right; have hv2 : v = 2 := by dsimp at hpos; omega
          subst hv2; rfl
      have hne12 : i1 ≠ i2 := fun h => by
        have := congrArg (fun z => z.1.val) h; dsimp [i1, i2] at this; omega
      rw [huniv, Finset.prod_pair hne12, hcard1, hcard2]; norm_num
    rw [hprod_card]; norm_num
  have hp_supp : ∀ x y m, (p (x, y, m)).toReal ≠ 0 →
      cast hM2 (m ⟨2, by omega⟩) = innerProduct2 x y := by
    intro x y m hnz
    rw [mkProtocolDist_apply] at hnz
    have h1_ne : (πA ⟨⟨1, by omega⟩, by dsimp; omega, rfl⟩ x
        (prefixLT m ⟨1, by omega⟩) (m ⟨1, by omega⟩)).toReal ≠ 0 := by
      intro h0; apply hnz
      have hfac : (∏ i : { i : Fin 3 // 0 < i.val },
          if hodd : i.1.val % 2 = 1 then (πA ⟨i.1, i.2, hodd⟩ x (prefixLT m i.1) (m i.1)).toReal
          else (πB ⟨i.1, i.2, by omega⟩ y (prefixLT m i.1) (m i.1)).toReal) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (⟨⟨1, by omega⟩, by dsimp; omega⟩ :
          { i : Fin 3 // 0 < i.val })) (by simpa using h0)
      rw [hfac, mul_zero]
    have h2_ne : (πB ⟨⟨2, by omega⟩, by dsimp; omega, rfl⟩ y
        (prefixLT m ⟨2, by omega⟩) (m ⟨2, by omega⟩)).toReal ≠ 0 := by
      intro h0; apply hnz
      have hfac : (∏ i : { i : Fin 3 // 0 < i.val },
          if hodd : i.1.val % 2 = 1 then (πA ⟨i.1, i.2, hodd⟩ x (prefixLT m i.1) (m i.1)).toReal
          else (πB ⟨i.1, i.2, by omega⟩ y (prefixLT m i.1) (m i.1)).toReal) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (⟨⟨2, by omega⟩, by dsimp; omega⟩ :
          { i : Fin 3 // 0 < i.val })) (by simpa using h0)
      rw [hfac, mul_zero]
    have hm1 : m ⟨1, by omega⟩ = cast hM1.symm x := by
      by_contra hne; apply h1_ne; dsimp only [πA]
      rw [PMF.pure_apply_of_ne _ _ hne, ENNReal.toReal_zero]
    have hm2 : m ⟨2, by omega⟩ = cast hM2.symm
        (innerProduct2 (cast hM1 (m ⟨1, by omega⟩)) y) := by
      by_contra hne; apply h2_ne; dsimp only [πB, prefixLT_apply]
      rw [PMF.pure_apply_of_ne _ _ hne, ENNReal.toReal_zero]
    rw [hm2, hm1, cast_cast, cast_cast]; rfl
  have hp_adv : expectedCondAdv p innerProduct2 = 1 := by
    simp_rw [expectedCondAdv_eq_sum, condAdv_eq_sum, condXYGivenM_eq_div]
    have hterm : ∀ m : Transcript M,
        (margM p m).toReal * |∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
          ((p (x, y, m)).toReal / (margM p m).toReal) *
            boolSign (innerProduct2 x y)| = (margM p m).toReal := fun m => by
      by_cases hm0 : (margM p m).toReal = 0
      · simp [hm0]
      · have hsum : ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
            ((p (x, y, m)).toReal / (margM p m).toReal) *
              boolSign (innerProduct2 x y) =
            boolSign (cast hM2 (m ⟨2, by omega⟩)) := by
          have h1 : ∀ x y : Fin 2 × Fin 2,
              ((p (x, y, m)).toReal / (margM p m).toReal) *
                boolSign (innerProduct2 x y) =
              ((p (x, y, m)).toReal / (margM p m).toReal) *
                boolSign (cast hM2 (m ⟨2, by omega⟩)) := fun x y => by
            by_cases hz : (p (x, y, m)).toReal = 0
            · simp [hz]
            · rw [hp_supp x y m hz]
          simp_rw [h1, ← Finset.sum_mul, ← Finset.sum_div]
          rw [← margM_apply_toReal, div_self hm0, one_mul]
        rw [hsum, abs_boolSign, mul_one]
    simp_rw [hterm, PMF.sum_toReal]
  have hM_ne_top : marginalInfo 1 p innerProduct2 ≠ ⊤ := by
    have hstep1 := thm_construct_rect_dist hp_proto hp_comm innerProduct2 le_rfl
      (by rw [hp_adv]; norm_num)
    intro htop; rw [htop] at hstep1; exact not_lt.mpr hstep1 (EReal.coe_lt_top _)
  have hbias_ip2 : ∑ xy : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
      (μ xy).toReal * boolSign (innerProduct2 xy.1 xy.2) = 1 / 4 := by
    have hμ_r : ∀ xy : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), (μ xy).toReal = 1 / 16 := fun xy => by
      simp [μ, PMF.uniformOfFintype_apply]
    simp_rw [hμ_r, ← Finset.mul_sum]
    have hsum4 : (∑ xy : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
        boolSign (innerProduct2 xy.1 xy.2)) = 4 := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, innerProduct2]
      norm_num [boolSign_eq_ite]
    rw [hsum4]; norm_num
  have hadv0 : advDist μ 0 innerProduct2 = 1 / 4 := by
    apply le_antisymm
    · rw [advDist_le_iff le_rfl]
      intro π hcost
      obtain ⟨proto, hpmem, hge⟩ := exists_det_proto_ge_advDist (μ := μ) (f := innerProduct2) hcost
      have hd0 : proto.depth = 0 := by
        have : (proto.depth : ℝ) ≤ 0 := hcost proto hpmem
        exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
      cases proto with
      | alice _ _ _ => simp at hd0
      | bob _ _ _ => simp at hd0
      | output b =>
        refine hge.trans ?_
        rw [protoAdvDist_pure]
        simp only [Protocol.run_output]
        have hfac : ∑ xy : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
            (μ xy).toReal * boolSign (xor b (innerProduct2 xy.1 xy.2)) =
            boolSign b * (1 / 4) := by
          rw [← hbias_ip2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun xy _ => by rw [boolSign_xor]; ring
        rw [hfac]; cases b <;> norm_num [boolSign_eq_ite]
    · have hcost0 : PublicCoinHasCost
          (PMF.pure (Protocol.output (X := Fin 2 × Fin 2) (Y := Fin 2 × Fin 2) false)) 0 := by
        intro q hq; rw [PMF.mem_support_pure_iff] at hq; subst hq; simp
      have h1 := protoAdvDist_le_advDist (μ := μ) (f := innerProduct2) hcost0
      rw [protoAdvDist_pure] at h1
      simpa [Protocol.run_output, hbias_ip2] using h1
  have hadv2 : advDistRounds 2 μ 5 innerProduct2 = 1 := by
    apply le_antisymm
    · rw [advDistRounds_le_iff (by norm_num)]
      intro π _; exact protoAdvDist_le_one π μ innerProduct2
    · let p2 : Protocol (Fin 2 × Fin 2) (Fin 2 × Fin 2) Bool :=
        .alice (fun x => decide (x.1 = 1))
          (.alice (fun x => decide (x.2 = 1))
            (.output false)
            (.bob (fun y => decide (y.2 = 1)) (.output false) (.output true)))
          (.alice (fun x => decide (x.2 = 1))
            (.bob (fun y => decide (y.1 = 1)) (.output false) (.output true))
            (.bob (fun y => xor (decide (y.1 = 1)) (decide (y.2 = 1)))
              (.output false) (.output true)))
      have hrun : ∀ x y, p2.run x y = innerProduct2 x y := by
        intro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
        fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;> rfl
      have hcost2 : PublicCoinHasCostRounds (PMF.pure p2) 5 2 := by
        refine ⟨fun q hq => ?_, fun q hq => ?_⟩
        · rw [PMF.mem_support_pure_iff] at hq; subst hq
          have : p2.depth ≤ 5 := by decide
          exact_mod_cast this
        · rw [PMF.mem_support_pure_iff] at hq; subst hq
          show protocolRounds p2 ≤ 2
          simp [p2, protocolRounds_eq_aux]
      have hval2 : protoAdvDist (PMF.pure p2) μ innerProduct2 = 1 := by
        rw [protoAdvDist_pure]
        simp_rw [hrun, Bool.xor_self, boolSign_false, mul_one, PMF.sum_toReal]
      exact hval2 ▸ protoAdvDist_le_advDistRounds hcost2
  refine ⟨μ, M, hFM, hNM, p, hprod, hp_proto, hp_xy, hp_comm, hp_adv,
    extMarginalInfo_eq_marginalInfo_of_prod (hp_xy.symm ▸ hprod) 1 innerProduct2,
    hM_ne_top, hadv0, hadv2, by decide, by decide, ?_⟩
  intro h
  have := congrFun h 0
  simp [tuplePow_apply, innerProduct2] at this

end HeadlineTheorems

end Papers.arxiv_2312_03076
