module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Cristina Pignotti,
   "Hegselmann-Krause and Cucker-Smale type models with attractive-repulsive interaction",
   arXiv:2311.13238, https://arxiv.org/abs/2311.13238, DOI:
   https://doi.org/10.4310/CMS.250607103236. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2311_13238.Defs
public import Papers.arxiv_2311_13238.IntervalBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cucker--Smale Model with Attractive--Repulsive Interaction: Counterexample Witnesses

Formal counterexample witnesses on `EuclideanSpace ℝ (Fin d)` under the standing flocking
assumptions of Continelli and Pignotti (`arXiv:2311.13238v1`, Sections 6--7), proved under standard
Lean axioms.

## Main declarations

* `counterexample_cs_onoffcs_literal_typo`: solution to the literal position-difference velocity
  equation (`IsLiteralTypoCSSolution`) under all standing hypotheses of `\label{af}` that does not
  exhibit asymptotic flocking.
* `counterexample_cs_prop_7_9_literal`: stationary Cucker--Smale flock satisfying all standing
  hypotheses of `\label{af}` that violates the literal mixed velocity-position formula in
  `\eqref{4cs}`.
* `counterexample_cs_lemma_7_8_single_K`: Cucker--Smale solution satisfying all standing hypotheses
  of `\label{af}` whose velocity max-norm exceeds the single-$\tilde K$ radius expression in
  `\eqref{unifboundsolcs}`--`\eqref{mocs}`.

## Source correspondence

* `main.tex` (`arXiv:2311.13238v1`), Sections 6--7:
  - Display `\eqref{onoffcs}` (line 720): `counterexample_cs_onoffcs_literal_typo`.
  - Lemma 7.8 (`\eqref{unifboundsolcs}`, `\eqref{mocs}`, lines 808--812):
    `counterexample_cs_lemma_7_8_single_K`.
  - Proposition 7.9 (`\label{L4cs}`, `\eqref{4cs}`, line 819):
    `counterexample_cs_prop_7_9_literal`.

## Formalization Notes

* Formalizes counterexamples on `EuclideanSpace ℝ (Fin d)` under the standing hypotheses of
  Theorem 6.1 for the printed position-difference velocity equation in
  `\eqref{onoffcs}`, the single-$\tilde K$ velocity-norm bound in Lemma 7.8
  (`\eqref{unifboundsolcs}`--`\eqref{mocs}`), and the mixed velocity-position inner product in
  Proposition 7.9 (`\eqref{4cs}`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2311_13238

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology

section Counterexamples

private noncomputable def mkSwitchingSeq (G : ℝ) (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, if k % 2 = 0 then G else b (k / 2)

private lemma mkSwitchingSeq_zero (G : ℝ) (b : ℕ → ℝ) : mkSwitchingSeq G b 0 = 0 := by
  simp [mkSwitchingSeq]

private lemma mkSwitchingSeq_succ_sub (G : ℝ) (b : ℕ → ℝ) (k : ℕ) :
    mkSwitchingSeq G b (k + 1) - mkSwitchingSeq G b k =
      if k % 2 = 0 then G else b (k / 2) := by
  simp [mkSwitchingSeq, Finset.sum_range_succ]

private lemma mkSwitchingSeq_good_sub (G : ℝ) (b : ℕ → ℝ) (n : ℕ) :
    mkSwitchingSeq G b (2 * n + 1) - mkSwitchingSeq G b (2 * n) = G := by
  simpa using mkSwitchingSeq_succ_sub G b (2 * n)

private lemma mkSwitchingSeq_bad_sub (G : ℝ) (b : ℕ → ℝ) (n : ℕ) :
    mkSwitchingSeq G b (2 * n + 2) - mkSwitchingSeq G b (2 * n + 1) = b n := by
  have h := mkSwitchingSeq_succ_sub G b (2 * n + 1)
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simpa [hmod, hdiv] using h

private lemma isSwitchingSeq_mkSwitchingSeq {G : ℝ} (hG : 0 < G) {b : ℕ → ℝ}
    (hb : ∀ n, 0 < b n) : IsSwitchingSeq (mkSwitchingSeq G b) := by
  have hmono : StrictMono (mkSwitchingSeq G b) :=
    strictMono_nat_of_lt_succ fun k ↦ by
      have h := mkSwitchingSeq_succ_sub G b k
      split_ifs at h <;> linarith [hb (k / 2)]
  rw [isSwitchingSeq_iff]
  refine ⟨mkSwitchingSeq_zero G b, hmono, ?_⟩
  have heven : ∀ m : ℕ, (m : ℝ) * G ≤ mkSwitchingSeq G b (2 * m) := by
    intro m
    induction m with
    | zero => simp [mkSwitchingSeq_zero]
    | succ m ih =>
      have h1 := mkSwitchingSeq_good_sub G b m
      have h2 := mkSwitchingSeq_bad_sub G b m
      have hb_pos := hb m
      have hcast : ((m + 1 : ℕ) : ℝ) * G = (m : ℝ) * G + G := by push_cast; ring
      have hidx : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [hcast, hidx]
      linarith
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨M, hM⟩ := exists_nat_gt (max 0 (B / G))
  refine ⟨2 * M, fun n hn ↦ ?_⟩
  have hBM : B ≤ (M : ℝ) * G := by
    have : B / G < (M : ℝ) := (le_max_right 0 (B / G)).trans_lt hM
    exact ((div_lt_iff₀ hG).mp this).le
  exact hBM.trans ((heven M).trans (hmono.monotone hn))

private lemma tendsto_integral_sInf_const_one :
    Filter.Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, sInf ((fun _ : ℝ ↦ (1 : ℝ)) '' Set.Icc 0 x))
      Filter.atTop Filter.atTop := by
  refine Filter.Tendsto.congr' ?_ tendsto_id
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
  have hcongr : EqOn (fun x : ℝ ↦ sInf ((fun _ : ℝ ↦ (1 : ℝ)) '' Set.Icc 0 x))
      (fun _ ↦ (1 : ℝ)) (Set.uIcc 0 R) := by
    rw [Set.uIcc_of_le hR]
    intro x hx
    have hne : (Set.Icc (0 : ℝ) x).Nonempty := ⟨0, le_rfl, hx.1⟩
    dsimp only
    rw [hne.image_const, csInf_singleton]
  rw [intervalIntegral.integral_congr hcongr]
  simp

private noncomputable def ce1StepState : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n + 1 =>
    let p := ce1StepState n
    if n % 2 = 0 then p
    else
      let δ := (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ (n / 2)
      (p.1 * Real.cosh (Real.sqrt 2 * δ) + (p.2 / Real.sqrt 2) * Real.sinh (Real.sqrt 2 * δ),
       Real.sqrt 2 * p.1 * Real.sinh (Real.sqrt 2 * δ) + p.2 * Real.cosh (Real.sqrt 2 * δ))

private lemma ce1StepState_even_succ (m : ℕ) :
    ce1StepState (2 * m + 1) = ce1StepState (2 * m) := by
  simp [ce1StepState]

private lemma ce1StepState_odd_succ (m : ℕ) :
    ce1StepState (2 * m + 2) =
      let p := ce1StepState (2 * m)
      let δ := (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ m
      (p.1 * Real.cosh (Real.sqrt 2 * δ) + (p.2 / Real.sqrt 2) * Real.sinh (Real.sqrt 2 * δ),
       Real.sqrt 2 * p.1 * Real.sinh (Real.sqrt 2 * δ) + p.2 * Real.cosh (Real.sqrt 2 * δ)) := by
  change (let p := ce1StepState (2 * m + 1); if (2 * m + 1) % 2 = 0 then p else _) = _
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp only [ce1StepState_even_succ, hmod, one_ne_zero, ↓reduceIte, hdiv]

private noncomputable def ce1StepVel (n : ℕ) (δ : ℝ) : ℝ :=
  let p := ce1StepState n
  if n % 2 = 0 then
    -(Real.sqrt 2 * p.1) * Real.sin (Real.sqrt 2 * δ) + p.2 * Real.cos (Real.sqrt 2 * δ)
  else
    Real.sqrt 2 * p.1 * Real.sinh (Real.sqrt 2 * δ) + p.2 * Real.cosh (Real.sqrt 2 * δ)

private noncomputable def ce1StepPos (n : ℕ) (δ : ℝ) : ℝ :=
  let p := ce1StepState n
  if n % 2 = 0 then
    p.1 * Real.cos (Real.sqrt 2 * δ) + (p.2 / Real.sqrt 2) * Real.sin (Real.sqrt 2 * δ)
  else
    p.1 * Real.cosh (Real.sqrt 2 * δ) + (p.2 / Real.sqrt 2) * Real.sinh (Real.sqrt 2 * δ)

private lemma ce1Step_hasDerivAt (n : ℕ) (δ : ℝ) :
    HasDerivAt (ce1StepPos n) (ce1StepVel n δ) δ ∧
      HasDerivAt (ce1StepVel n) ((if n % 2 = 0 then -2 else 2) * ce1StepPos n δ) δ := by
  have hinner : HasDerivAt (fun r : ℝ ↦ Real.sqrt 2 * r) (Real.sqrt 2) δ := by
    simpa using (hasDerivAt_id δ).const_mul (Real.sqrt 2)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rcases eq_or_ne (n % 2) 0 with hmod | hmod
  · have hp : ce1StepPos n = fun r ↦
        (ce1StepState n).1 * Real.cos (Real.sqrt 2 * r) +
          ((ce1StepState n).2 / Real.sqrt 2) * Real.sin (Real.sqrt 2 * r) := by
      ext r; simp [ce1StepPos, hmod]
    have hv : ce1StepVel n = fun r ↦
        -(Real.sqrt 2 * (ce1StepState n).1) * Real.sin (Real.sqrt 2 * r) +
          (ce1StepState n).2 * Real.cos (Real.sqrt 2 * r) := by
      ext r; simp [ce1StepVel, hmod]
    rw [hp, hv]
    simp only [hmod, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · refine ((hinner.cos.const_mul (ce1StepState n).1).add
        (hinner.sin.const_mul ((ce1StepState n).2 / Real.sqrt 2))).congr_deriv ?_
      field_simp [hne]
    · refine ((hinner.sin.const_mul (-(Real.sqrt 2 * (ce1StepState n).1))).add
        (hinner.cos.const_mul (ce1StepState n).2)).congr_deriv ?_
      calc -(Real.sqrt 2 * (ce1StepState n).1) * (Real.cos (Real.sqrt 2 * δ) * Real.sqrt 2) +
            (ce1StepState n).2 * (-Real.sin (Real.sqrt 2 * δ) * Real.sqrt 2)
        _ = -(Real.sqrt 2 * Real.sqrt 2) * (ce1StepState n).1 * Real.cos (Real.sqrt 2 * δ) -
              (Real.sqrt 2 * Real.sqrt 2) * ((ce1StepState n).2 / Real.sqrt 2) *
                Real.sin (Real.sqrt 2 * δ) := by
          field_simp [hne]; ring
        _ = -2 * ((ce1StepState n).1 * Real.cos (Real.sqrt 2 * δ) +
              (ce1StepState n).2 / Real.sqrt 2 * Real.sin (Real.sqrt 2 * δ)) := by
          rw [hsq]; ring
  · have hp : ce1StepPos n = fun r ↦
        (ce1StepState n).1 * Real.cosh (Real.sqrt 2 * r) +
          ((ce1StepState n).2 / Real.sqrt 2) * Real.sinh (Real.sqrt 2 * r) := by
      ext r; simp [ce1StepPos, hmod]
    have hv : ce1StepVel n = fun r ↦
        Real.sqrt 2 * (ce1StepState n).1 * Real.sinh (Real.sqrt 2 * r) +
          (ce1StepState n).2 * Real.cosh (Real.sqrt 2 * r) := by
      ext r; simp [ce1StepVel, hmod]
    rw [hp, hv]
    simp only [hmod, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · refine ((hinner.cosh.const_mul (ce1StepState n).1).add
        (hinner.sinh.const_mul ((ce1StepState n).2 / Real.sqrt 2))).congr_deriv ?_
      field_simp [hne]
    · refine ((hinner.sinh.const_mul (Real.sqrt 2 * (ce1StepState n).1)).add
        (hinner.cosh.const_mul (ce1StepState n).2)).congr_deriv ?_
      calc Real.sqrt 2 * (ce1StepState n).1 * (Real.cosh (Real.sqrt 2 * δ) * Real.sqrt 2) +
            (ce1StepState n).2 * (Real.sinh (Real.sqrt 2 * δ) * Real.sqrt 2)
        _ = (Real.sqrt 2 * Real.sqrt 2) * (ce1StepState n).1 * Real.cosh (Real.sqrt 2 * δ) +
              (Real.sqrt 2 * Real.sqrt 2) * ((ce1StepState n).2 / Real.sqrt 2) *
                Real.sinh (Real.sqrt 2 * δ) := by
          field_simp [hne]
        _ = 2 * ((ce1StepState n).1 * Real.cosh (Real.sqrt 2 * δ) +
              (ce1StepState n).2 / Real.sqrt 2 * Real.sinh (Real.sqrt 2 * δ)) := by
          rw [hsq]; ring

/-- Counterexample to the literal position-difference velocity equation (`IsLiteralTypoCSSolution`):
for `N = 2` particles in dimension `d = 1` with constant influence `ψ ≡ 1`, there exist an
admissible switching sequence `t` and a trajectory `(x, v)` satisfying all standing flocking
hypotheses and `IsLiteralTypoCSSolution t ψ x₀ v₀ x v`, yet failing `ExhibitsAsymptoticFlocking x v`
because `ensembleDiam v (t (2 * n))` remains uniformly bounded away from `0` for `n ≥ 1`. -/
theorem counterexample_cs_onoffcs_literal_typo :
    ∃ (ψ : ℝ → ℝ) (t : ℕ → ℝ) (x₀ v₀ : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (x v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1)),
      (∀ r, 0 < ψ r) ∧ Bornology.IsBounded (Set.range ψ) ∧ Continuous ψ ∧
      Filter.Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, sInf (ψ '' Set.Icc 0 r))
        Filter.atTop Filter.atTop ∧
      IsSwitchingSeq t ∧
      (∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ) ∧
      (∀ n : ℕ, 1 / influenceSupNorm ψ < t (2 * n + 1) - t (2 * n)) ∧
      Summable (fun p : ℕ ↦ Real.log (badGrowthFactor (influenceSupNorm ψ) t p)) ∧
      IsLiteralTypoCSSolution t ψ x₀ v₀ x v ∧
      ¬ ExhibitsAsymptoticFlocking x v := by
  classical
  let ψ : ℝ → ℝ := fun _ ↦ 1
  let G : ℝ := Real.sqrt 2 * Real.pi
  let b : ℕ → ℝ := fun n ↦ (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ n
  let t : ℕ → ℝ := mkSwitchingSeq G b
  have hsqrt2_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hG_gt : 1 < G := by nlinarith [Real.pi_gt_three]
  have hb_pos : ∀ n : ℕ, 0 < b n := fun n ↦ by positivity
  have ht : IsSwitchingSeq t := isSwitchingSeq_mkSwitchingSeq (zero_lt_one.trans hG_gt) hb_pos
  have hK : influenceSupNorm ψ = 1 := by simp [ψ]
  have hb_sum : Summable b := summable_geometric_two.mul_left (1 / 10)
  have htn : ∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ := by
    intro n
    rw [hK, div_one, mkSwitchingSeq_bad_sub]
    dsimp only [b]
    have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [Real.log_two_gt_d9]
  have htgood : ∀ n : ℕ, 1 / influenceSupNorm ψ < t (2 * n + 1) - t (2 * n) := by
    intro n
    rw [hK, div_one, mkSwitchingSeq_good_sub]
    exact hG_gt
  have hsum1 : Summable fun p : ℕ ↦ Real.log (badGrowthFactor (influenceSupNorm ψ) t p) := by
    rw [hK]
    refine summable_log_badGrowthFactor_of_summable_bad zero_lt_one ht ?_
    simpa [t, mkSwitchingSeq_bad_sub] using hb_sum
  let w : ℝ → ℝ := fun s ↦
    if hs : 0 ≤ s then
      let n := Classical.choose (ht.exists_mem_Ico_step hs)
      ce1StepVel n (s - t n)
    else 0
  have hw_step : ∀ (n : ℕ) {s : ℝ}, s ∈ Set.Icc (t n) (t (n + 1)) →
      w s = ce1StepVel n (s - t n) := by
    intro n s hs
    have hs0 : 0 ≤ s := (ht.nonneg n).trans hs.1
    have hw_def : w s = ce1StepVel (Classical.choose (ht.exists_mem_Ico_step hs0))
        (s - t (Classical.choose (ht.exists_mem_Ico_step hs0))) := by
      dsimp only [w]; split_ifs; rfl
    rcases hs.2.eq_or_lt with rfl | hslt
    · have hm := Classical.choose_spec (ht.exists_mem_Ico_step hs0)
      set m := Classical.choose (ht.exists_mem_Ico_step hs0)
      have hmn : m = n + 1 := by
        by_contra hne
        rcases lt_trichotomy m (n + 1) with hlt | hEq | hgt
        · exact hm.2.not_ge (ht.strictMono.monotone (by omega))
        · exact hne hEq
        · exact (ht.strictMono hgt).not_ge hm.1
      rw [hw_def, hmn, sub_self]
      have hsub := mkSwitchingSeq_succ_sub G b n
      change ce1StepVel (n + 1) 0 = ce1StepVel n (t (n + 1) - t n)
      rw [hsub]
      dsimp [ce1StepVel, ce1StepState]
      rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
      · have h2pi : Real.sqrt 2 * G = 2 * Real.pi := by
          dsimp [G]
          rw [← mul_assoc, Real.mul_self_sqrt zero_le_two]
        simp [hn0, h2pi]
      · simp [hn1, b]
    · have hm := Classical.choose_spec (ht.exists_mem_Ico_step hs0)
      set m := Classical.choose (ht.exists_mem_Ico_step hs0)
      have hmn : m = n := by
        by_contra hne
        rcases lt_trichotomy m n with hlt | hEq | hgt
        · exact hm.2.not_ge ((ht.strictMono.monotone (by omega : m + 1 ≤ n)).trans hs.1)
        · exact hne hEq
        · exact hslt.not_ge ((ht.strictMono.monotone (by omega : n + 1 ≤ m)).trans hm.1)
      rw [hw_def, hmn]
  have hw_cont_step : ∀ n : ℕ, ContinuousOn w (Set.Icc (t n) (t (n + 1))) := by
    intro n
    have hc : Continuous fun s : ℝ ↦ ce1StepVel n (s - t n) := by
      dsimp [ce1StepVel]
      split_ifs <;> fun_prop
    exact hc.continuousOn.congr fun s hs ↦ hw_step n hs
  have hw_cont_Iic : ∀ M : ℕ, ContinuousOn w (Set.Icc 0 (t M)) := by
    intro M
    induction M with
    | zero =>
      rw [ht.zero, Set.Icc_self]
      exact continuousOn_singleton w 0
    | succ M ih =>
      have hu : Set.Icc 0 (t (M + 1)) = Set.Icc 0 (t M) ∪ Set.Icc (t M) (t (M + 1)) :=
        (Set.Icc_union_Icc_eq_Icc (ht.nonneg M)
          (ht.strictMono (Nat.lt_succ_self M)).le).symm
      rw [hu]
      exact ih.union_of_isClosed (hw_cont_step M) isClosed_Icc isClosed_Icc
  have hw_cont : ContinuousOn w (Set.Ici 0) := by
    intro s hs
    obtain ⟨n, _, hs_lt⟩ := ht.exists_mem_Ico_step hs
    exact (hw_cont_Iic (n + 1)).continuousWithinAt ⟨hs, hs_lt.le⟩ |>.mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds hs_lt)))
  let q : ℝ → ℝ := fun s ↦ 1 + ∫ u in (0 : ℝ)..s, w u
  have hq_cont : ContinuousOn q (Set.Ici 0) := by
    refine continuousOn_const.add ?_
    intro s hs
    obtain ⟨n, -, hs_lt⟩ := ht.exists_mem_Ico_step hs
    have hint : MeasureTheory.IntegrableOn w (Set.uIcc 0 (t (n + 1))) := by
      rw [Set.uIcc_of_le (ht.nonneg (n + 1))]
      exact (hw_cont_Iic (n + 1)).integrableOn_Icc
    have hp := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
    rw [Set.uIcc_of_le (ht.nonneg (n + 1))] at hp
    exact hp.continuousWithinAt ⟨hs, hs_lt.le⟩ |>.mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds hs_lt)))
  have hq_deriv : ∀ s > 0, HasDerivAt q (w s) s := by
    intro s hs
    have hsub : Set.uIcc 0 s ⊆ Set.Ici 0 := by
      rw [Set.uIcc_of_le hs.le]
      exact fun u hu ↦ hu.1
    have hint : IntervalIntegrable w volume 0 s := (hw_cont.mono hsub).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter w (𝓝 s) volume :=
      (hw_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs
    have hc_at : ContinuousAt w s := hw_cont.continuousAt (Ici_mem_nhds hs)
    exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hc_at).const_add 1
  have hq_step : ∀ (n : ℕ), q (t n) = (ce1StepState n).1 ∧
      ∀ s ∈ Set.Icc (t n) (t (n + 1)), q s = ce1StepPos n (s - t n) := by
    intro n
    induction n with
    | zero =>
      have hpiece : ∀ s ∈ Set.Icc (t 0) (t 1), q s = ce1StepPos 0 (s - t 0) := by
        intro s hs
        have hs0 : 0 ≤ s := by simpa [ht.zero] using hs.1
        have hcongr : EqOn w (fun u ↦ ce1StepVel 0 (u - t 0)) (Set.uIcc 0 s) := by
          rw [Set.uIcc_of_le hs0]
          intro u hu
          exact hw_step 0 ⟨by simpa [ht.zero] using hu.1, hu.2.trans hs.2⟩
        have hd : ∀ u ∈ Set.uIcc 0 s,
            HasDerivAt (fun r ↦ ce1StepPos 0 (r - t 0)) (ce1StepVel 0 (u - t 0)) u :=
          fun u _ ↦ (ce1Step_hasDerivAt 0 (u - t 0)).1.comp_sub_const u (t 0)
        have hint : IntervalIntegrable (fun u ↦ ce1StepVel 0 (u - t 0)) volume 0 s := by
          have hc : Continuous fun u ↦ ce1StepVel 0 (u - t 0) := by
            dsimp [ce1StepVel]; fun_prop
          exact hc.intervalIntegrable 0 s
        dsimp [q]
        rw [intervalIntegral.integral_congr hcongr,
          intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        simp [ht.zero, ce1StepPos, ce1StepState]
      refine ⟨by simp [q, ht.zero, ce1StepState], hpiece⟩
    | succ n ih =>
      have hqt_succ : q (t (n + 1)) = (ce1StepState (n + 1)).1 := by
        have h := ih.2 (t (n + 1)) ⟨(ht.strictMono (Nat.lt_succ_self n)).le, le_rfl⟩
        rw [h, mkSwitchingSeq_succ_sub]
        dsimp [ce1StepPos, ce1StepState]
        rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
        · have h2pi : Real.sqrt 2 * G = 2 * Real.pi := by
            dsimp [G]
            rw [← mul_assoc, Real.mul_self_sqrt zero_le_two]
          simp [hn0, h2pi]
        · simp [hn1, b]
      refine ⟨hqt_succ, fun s hs ↦ ?_⟩
      have h1 : IntervalIntegrable w volume 0 (t (n + 1)) :=
        (hw_cont.mono (by rw [Set.uIcc_of_le (ht.nonneg (n + 1))]; exact fun u hu ↦ hu.1)
          ).intervalIntegrable
      have h2 : IntervalIntegrable w volume (t (n + 1)) s :=
        (hw_cont.mono (by
          rw [Set.uIcc_of_le hs.1]
          exact fun u hu ↦ (ht.nonneg (n + 1)).trans hu.1)).intervalIntegrable
      have hsplit : q s = q (t (n + 1)) + ∫ u in (t (n + 1))..s, w u := by
        dsimp [q]
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_assoc]
      have hcongr : EqOn w (fun u ↦ ce1StepVel (n + 1) (u - t (n + 1)))
          (Set.uIcc (t (n + 1)) s) := by
        rw [Set.uIcc_of_le hs.1]
        exact fun u hu ↦ hw_step (n + 1) ⟨hu.1, hu.2.trans hs.2⟩
      have hd : ∀ u ∈ Set.uIcc (t (n + 1)) s,
          HasDerivAt (fun r ↦ ce1StepPos (n + 1) (r - t (n + 1)))
            (ce1StepVel (n + 1) (u - t (n + 1))) u :=
        fun u _ ↦ (ce1Step_hasDerivAt (n + 1) (u - t (n + 1))).1.comp_sub_const u (t (n + 1))
      have hint : IntervalIntegrable (fun u ↦ ce1StepVel (n + 1) (u - t (n + 1)))
          volume (t (n + 1)) s := by
        have hc : Continuous fun u ↦ ce1StepVel (n + 1) (u - t (n + 1)) := by
          dsimp [ce1StepVel]; split_ifs <;> fun_prop
        exact hc.intervalIntegrable _ _
      rw [hsplit, hqt_succ, intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      dsimp [ce1StepPos]
      split_ifs <;> simp
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e0, -e0]
  let v₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := 0
  let x : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) := fun i s ↦
    if i = 0 then q s • e0 else (-q s) • e0
  let v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) := fun i s ↦
    if i = 0 then w s • e0 else (-w s) • e0
  refine ⟨ψ, t, x₀, v₀, x, v, fun _ ↦ zero_lt_one,
    by rw [Set.range_const]; exact Bornology.isBounded_singleton, continuous_const,
    tendsto_integral_sInf_const_one, ht, htn, htgood, hsum1, ?_, ?_⟩
  · rw [isLiteralTypoCSSolution_iff]
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · refine ⟨hq_cont.smul continuousOn_const, hw_cont.smul continuousOn_const,
        by simp [x, x₀, q], ?_, fun s hs ↦ by simpa [x, v] using (hq_deriv s hs).smul_const e0, ?_⟩
      · have hw0 : w 0 = 0 := by
          have := hw_step 0 ⟨le_rfl, (ht.strictMono Nat.zero_lt_one).le⟩
          simpa [ht.zero, ce1StepVel, ce1StepState] using this
        simp [v, v₀, hw0]
      · intro n s hs
        have hw_loc : w =ᶠ[𝓝 s] fun r ↦ ce1StepVel n (r - t n) := by
          filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
          exact hw_step n ⟨hr.1.le, hr.2.le⟩
        have hcomp := (ce1Step_hasDerivAt n (s - t n)).2.comp_sub_const s (t n)
        have hdw : HasDerivAt w ((if n % 2 = 0 then -2 else 2) * q s) s := by
          rw [(hq_step n).2 s ⟨hs.1.le, hs.2.le⟩]
          exact hcomp.congr_of_eventuallyEq hw_loc
        have hv0_eq : v 0 = fun r ↦ w r • e0 := by ext r; simp [v]
        rw [hv0_eq]
        refine (hdw.smul_const e0).congr_deriv ?_
        have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
        rw [herase, Finset.sum_singleton, distRate_apply]
        rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
        · have hsw := switchingWeight_of_mem_good ht hs
          have hmod : (2 * m) % 2 = 0 := by omega
          simp only [hsw, hmod, ↓reduceIte, ψ, x, one_ne_zero]
          ext k
          fin_cases k
          simp [e0]
          ring
        · have hsw := switchingWeight_of_mem_bad (t := t) ⟨hs.1.le, hs.2.le⟩
          have hmod : (2 * m + 1) % 2 = 1 := by omega
          simp only [hsw, hmod, one_ne_zero, ↓reduceIte, ψ, x]
          ext k
          fin_cases k
          simp [e0]
          ring
    · refine ⟨hq_cont.neg.smul continuousOn_const, hw_cont.neg.smul continuousOn_const,
        by simp [x, x₀, q], ?_,
        fun s hs ↦ by simpa [x, v] using (hq_deriv s hs).neg.smul_const e0, ?_⟩
      · have hw0 : w 0 = 0 := by
          have := hw_step 0 ⟨le_rfl, (ht.strictMono Nat.zero_lt_one).le⟩
          simpa [ht.zero, ce1StepVel, ce1StepState] using this
        simp [v, v₀, hw0]
      · intro n s hs
        have hw_loc : w =ᶠ[𝓝 s] fun r ↦ ce1StepVel n (r - t n) := by
          filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
          exact hw_step n ⟨hr.1.le, hr.2.le⟩
        have hcomp := (ce1Step_hasDerivAt n (s - t n)).2.comp_sub_const s (t n)
        have hdw : HasDerivAt w ((if n % 2 = 0 then -2 else 2) * q s) s := by
          rw [(hq_step n).2 s ⟨hs.1.le, hs.2.le⟩]
          exact hcomp.congr_of_eventuallyEq hw_loc
        have hv1_eq : v 1 = fun r ↦ (-w r) • e0 := by ext r; simp [v]
        rw [hv1_eq]
        refine (hdw.neg.smul_const e0).congr_deriv ?_
        have herase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
        rw [herase, Finset.sum_singleton, distRate_apply]
        rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
        · have hsw := switchingWeight_of_mem_good ht hs
          have hmod : (2 * m) % 2 = 0 := by omega
          simp only [hsw, hmod, ↓reduceIte, ψ, x, one_ne_zero]
          ext k
          fin_cases k
          simp [e0]
          ring
        · have hsw := switchingWeight_of_mem_bad (t := t) ⟨hs.1.le, hs.2.le⟩
          have hmod : (2 * m + 1) % 2 = 1 := by omega
          simp only [hsw, hmod, one_ne_zero, ↓reduceIte, ψ, x]
          ext k
          fin_cases k
          simp [e0]
          ring
  · rw [exhibitsAsymptoticFlocking_iff]
    rintro ⟨-, hvel⟩
    have hstate_bounds : ∀ m : ℕ, 1 ≤ (ce1StepState (2 * m)).1 ∧ 0 ≤ (ce1StepState (2 * m)).2 := by
      intro m
      induction m with
      | zero => simp [ce1StepState]
      | succ m ih =>
        have hidx : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [hidx, ce1StepState_odd_succ]
        dsimp only
        set δ := (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ m
        have hδ : 0 < δ := by positivity
        have hsh : 0 < Real.sinh (Real.sqrt 2 * δ) :=
          Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hδ)
        have hch : 1 ≤ Real.cosh (Real.sqrt 2 * δ) := Real.one_le_cosh _
        have h1_nn : 0 ≤ (ce1StepState (2 * m)).2 / Real.sqrt 2 * Real.sinh (Real.sqrt 2 * δ) :=
          mul_nonneg (div_nonneg ih.2 (Real.sqrt_nonneg 2)) hsh.le
        have h2_nn : 0 ≤ Real.sqrt 2 * (ce1StepState (2 * m)).1 * Real.sinh (Real.sqrt 2 * δ) :=
          mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (zero_le_one.trans ih.1)) hsh.le
        exact ⟨by nlinarith [ih.1], add_nonneg h2_nn (mul_nonneg ih.2 (zero_le_one.trans hch))⟩
    let c₀ : ℝ := Real.sqrt 2 * Real.sinh (Real.sqrt 2 * (1 / 10))
    have hc₀_pos : 0 < c₀ :=
      mul_pos (Real.sqrt_pos.mpr zero_lt_two)
        (Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (by norm_num)))
    have hB_ge : ∀ m : ℕ, c₀ ≤ (ce1StepState (2 * (m + 1))).2 := by
      intro m
      induction m with
      | zero =>
        change c₀ ≤ (ce1StepState (2 * 0 + 2)).2
        rw [ce1StepState_odd_succ]
        simp [ce1StepState, c₀]
      | succ m ih =>
        have hidx : 2 * (m + 2) = 2 * (m + 1) + 2 := by omega
        rw [hidx, ce1StepState_odd_succ]
        dsimp only
        set δ := (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ (m + 1)
        have hδ : 0 < δ := by positivity
        have hsh : 0 < Real.sinh (Real.sqrt 2 * δ) :=
          Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hδ)
        have hA := (hstate_bounds (m + 1)).1
        have hch : 1 ≤ Real.cosh (Real.sqrt 2 * δ) := Real.one_le_cosh _
        have hpos_term : 0 ≤ Real.sqrt 2 * (ce1StepState (2 * (m + 1))).1 *
            Real.sinh (Real.sqrt 2 * δ) :=
          mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (zero_le_one.trans hA)) hsh.le
        nlinarith
    have hdiam_ge : ∀ m : ℕ, 2 * c₀ ≤ ensembleDiam v (t (2 * (m + 1))) := by
      intro m
      have hw_val : w (t (2 * (m + 1))) = (ce1StepState (2 * (m + 1))).2 := by
        have := hw_step (2 * (m + 1)) ⟨le_rfl, (ht.strictMono (Nat.lt_succ_self _)).le⟩
        simpa [ce1StepVel] using this
      have he0 : ‖e0‖ = 1 := by simp [e0]
      have hdiff : ‖v 0 (t (2 * (m + 1))) - v 1 (t (2 * (m + 1)))‖ =
          2 * (ce1StepState (2 * (m + 1))).2 := by
        have hsub : v 0 (t (2 * (m + 1))) - v 1 (t (2 * (m + 1))) =
            (2 * w (t (2 * (m + 1)))) • e0 := by
          simp only [v, ↓reduceIte, one_ne_zero]
          rw [← sub_smul]
          congr 1
          ring
        rw [hsub, norm_smul, he0, mul_one, Real.norm_eq_abs, hw_val,
          abs_of_nonneg (mul_nonneg zero_le_two (hc₀_pos.le.trans (hB_ge m)))]
      exact (by linarith [hB_ge m] : 2 * c₀ ≤ ‖v 0 (t (2 * (m + 1))) - v 1 (t (2 * (m + 1)))‖
        ).trans (norm_sub_le_ensembleDiam v 0 1 _)
    have ht_sub : Filter.Tendsto (fun m : ℕ ↦ t (2 * (m + 1))) Filter.atTop Filter.atTop :=
      ht.tendsto_atTop.comp
        (Filter.tendsto_atTop_mono (fun m ↦ by omega : ∀ m, m ≤ 2 * (m + 1)) tendsto_id)
    have hlim0 := hvel.comp ht_sub
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlim0 c₀ hc₀_pos)
    have hlt := hM M le_rfl
    dsimp only [Function.comp_apply] at hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ensembleDiam_nonneg _ _)] at hlt
    linarith [hdiam_ge M]

/-- Counterexample to the literal mixed velocity-position formula in the directional decay
proposition: for `N = 2`, `d = 1`, and constant influence `ψ ≡ 1`, a stationary Cucker--Smale flock
satisfies all standing flocking assumptions while violating
`⟪v i s₂ - v j s₂, u⟫ ≤ e^{-K̃ (s₂ - s₁)} ⟪v i s₁ - x j s₁, u⟫ +`
`(1 - e^{-K̃ (s₂ - s₁)}) d_V(t_{2n})`
for a unit vector `u` and times `t (2 * n) ≤ s₁ ≤ s₂ < t (2 * n + 1)`. -/
theorem counterexample_cs_prop_7_9_literal :
    ∃ (ψ : ℝ → ℝ) (t : ℕ → ℝ) (x₀ v₀ : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (x v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1)) (u : EuclideanSpace ℝ (Fin 1))
      (n : ℕ) (s₁ s₂ : ℝ) (i j : Fin 2),
      (∀ r, 0 < ψ r) ∧ Bornology.IsBounded (Set.range ψ) ∧ Continuous ψ ∧
      Filter.Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, sInf (ψ '' Set.Icc 0 r))
        Filter.atTop Filter.atTop ∧
      IsSwitchingSeq t ∧
      (∀ m : ℕ, t (2 * m + 2) - t (2 * m + 1) < Real.log 2 / influenceSupNorm ψ) ∧
      (∀ m : ℕ, 1 / influenceSupNorm ψ < t (2 * m + 1) - t (2 * m)) ∧
      Summable (fun p : ℕ ↦ Real.log (badGrowthFactor (influenceSupNorm ψ) t p)) ∧
      IsCSSolution t ψ x₀ v₀ x v ∧
      ‖u‖ = 1 ∧ t (2 * n) ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ < t (2 * n + 1) ∧
      ¬ (inner ℝ (v i s₂ - v j s₂) u ≤
          Real.exp (-influenceSupNorm ψ * (s₂ - s₁)) * inner ℝ (v i s₁ - x j s₁) u +
            (1 - Real.exp (-influenceSupNorm ψ * (s₂ - s₁))) * ensembleDiam v (t (2 * n))) := by
  let ψ : ℝ → ℝ := fun _ ↦ 1
  let b : ℕ → ℝ := fun m ↦ (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ m
  let t : ℕ → ℝ := mkSwitchingSeq 2 b
  have ht : IsSwitchingSeq t := isSwitchingSeq_mkSwitchingSeq zero_lt_two fun m ↦ by positivity
  have hK : influenceSupNorm ψ = 1 := by simp [ψ]
  have hb_sum : Summable b := summable_geometric_two.mul_left (1 / 10)
  have htn : ∀ m : ℕ, t (2 * m + 2) - t (2 * m + 1) < Real.log 2 / influenceSupNorm ψ := by
    intro m
    rw [hK, div_one, mkSwitchingSeq_bad_sub]
    dsimp only [b]
    have hpow : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [Real.log_two_gt_d9]
  have htgood : ∀ m : ℕ, 1 / influenceSupNorm ψ < t (2 * m + 1) - t (2 * m) := by
    intro m
    rw [hK, div_one, mkSwitchingSeq_good_sub]
    norm_num
  have hsum1 : Summable fun p : ℕ ↦ Real.log (badGrowthFactor (influenceSupNorm ψ) t p) := by
    rw [hK]
    refine summable_log_badGrowthFactor_of_summable_bad zero_lt_one ht ?_
    simpa [t, mkSwitchingSeq_bad_sub] using hb_sum
  let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, (10 : ℝ) • u]
  let v₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := 0
  let x : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) := fun k _ ↦ x₀ k
  let v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  refine ⟨ψ, t, x₀, v₀, x, v, u, 0, 0, 1, 0, 1, fun _ ↦ zero_lt_one,
    by rw [Set.range_const]; exact Bornology.isBounded_singleton, continuous_const,
    tendsto_integral_sInf_const_one, ht, htn, htgood, hsum1, ?_, by simp [u],
    by simp [ht.zero], zero_le_one, ?_, ?_⟩
  · rw [isCSSolution_iff]
    intro k
    refine ⟨continuousOn_const, continuousOn_const, rfl, rfl,
      fun s _ ↦ hasDerivAt_const s (x₀ k), fun m s _ ↦ ?_⟩
    have hzero : csVelRHS t ψ x v k s = 0 := by simp [csVelRHS_apply, v]
    rw [hzero]
    exact hasDerivAt_const s 0
  · have ht1 : t 1 = 2 := by
      have := mkSwitchingSeq_good_sub 2 b 0
      linarith [ht.zero]
    linarith
  · have hd0 : ensembleDiam v (t 0) = 0 :=
      le_antisymm ((ensembleDiam_le_iff le_rfl).mpr fun _ _ ↦ by simp [v])
        (ensembleDiam_nonneg _ _)
    have hin_lhs : inner ℝ (v 0 1 - v 1 1) u = 0 := by simp [v]
    have hin_rhs : inner ℝ (v 0 0 - x 1 0) u = -10 := by
      simp [v, x, x₀, u, real_inner_smul_left]
    rw [hK, hin_lhs, hin_rhs, hd0]
    have hexp : 0 < Real.exp (-1 * (1 - 0)) := Real.exp_pos _
    linarith

private lemma switchingWeight_ae_eq_pow {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {n : ℕ} {a b : ℝ} (ha : t n ≤ a) (hab : a ≤ b) (hb : b ≤ t (n + 1)) :
    ∀ᵐ u ∂volume, u ∈ Set.uIoc a b → switchingWeight t u = (-1 : ℝ) ^ n := by
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ b := by simp [ae_iff]
  filter_upwards [hne] with u hub hu
  rw [Set.uIoc_of_le hab] at hu
  have hu_Ioo : u ∈ Set.Ioo (t n) (t (n + 1)) :=
    ⟨ha.trans_lt hu.1, (hu.2.lt_of_ne hub).trans_le hb⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [pow_mul, neg_one_sq, one_pow]
    exact switchingWeight_of_mem_good ht hu_Ioo
  · rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    exact switchingWeight_of_mem_bad ⟨hu_Ioo.1.le, hu_Ioo.2.le⟩

private lemma intervalIntegrable_switchingWeight_sub {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {n : ℕ} {a b : ℝ} (ha : t n ≤ a) (hab : a ≤ b) (hb : b ≤ t (n + 1)) :
    IntervalIntegrable (switchingWeight t) volume a b := by
  refine (intervalIntegrable_const (c := (-1 : ℝ) ^ n)).congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [switchingWeight_ae_eq_pow ht ha hab hb] with u hu hmem
  exact (hu hmem).symm

private lemma integral_switchingWeight_sub {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {n : ℕ} {a b : ℝ} (ha : t n ≤ a) (hab : a ≤ b) (hb : b ≤ t (n + 1)) :
    (∫ u in a..b, switchingWeight t u) = (b - a) * (-1 : ℝ) ^ n := by
  rw [intervalIntegral.integral_congr_ae (switchingWeight_ae_eq_pow ht ha hab hb),
    intervalIntegral.integral_const, smul_eq_mul]

private lemma intervalIntegrable_switchingWeight_zero_step {t : ℕ → ℝ} (ht : IsSwitchingSeq t) :
    ∀ n : ℕ, IntervalIntegrable (switchingWeight t) volume 0 (t n)
  | 0 => by simp [ht.zero]
  | n + 1 =>
    (intervalIntegrable_switchingWeight_zero_step ht n).trans
      (intervalIntegrable_switchingWeight_sub ht le_rfl
        (ht.strictMono (Nat.lt_succ_self n)).le le_rfl)

private noncomputable def swPrimitive (t : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, switchingWeight t u

private lemma swPrimitive_piece {t : ℕ → ℝ} (ht : IsSwitchingSeq t) (n : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (t n) (t (n + 1))) :
    swPrimitive t s = swPrimitive t (t n) + (s - t n) * (-1 : ℝ) ^ n := by
  have h1 := intervalIntegrable_switchingWeight_zero_step ht n
  have h2 := intervalIntegrable_switchingWeight_sub ht le_rfl hs.1 hs.2
  dsimp [swPrimitive]
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    integral_switchingWeight_sub ht le_rfl hs.1 hs.2]

private lemma swPrimitive_continuousOn {t : ℕ → ℝ} (ht : IsSwitchingSeq t) :
    ContinuousOn (swPrimitive t) (Set.Ici 0) := by
  have hgrid : ∀ m : ℕ, ContinuousOn (swPrimitive t) (Set.Icc 0 (t m)) := by
    intro m
    induction m with
    | zero =>
      rw [ht.zero, Set.Icc_self]
      exact continuousOn_singleton _ _
    | succ m ih =>
      have hseg : ContinuousOn (swPrimitive t) (Set.Icc (t m) (t (m + 1))) := by
        have haff : ContinuousOn
            (fun s ↦ swPrimitive t (t m) + (s - t m) * (-1 : ℝ) ^ m)
            (Set.Icc (t m) (t (m + 1))) :=
          continuousOn_const.add ((continuousOn_id.sub continuousOn_const).mul continuousOn_const)
        exact haff.congr fun s hs ↦ swPrimitive_piece ht m hs
      have hunion : Set.Icc 0 (t (m + 1)) = Set.Icc 0 (t m) ∪ Set.Icc (t m) (t (m + 1)) :=
        (Set.Icc_union_Icc_eq_Icc (ht.nonneg m)
          (ht.strictMono (Nat.lt_succ_self m)).le).symm
      rw [hunion]
      exact ih.union_of_isClosed hseg isClosed_Icc isClosed_Icc
  intro s hs
  obtain ⟨n, _, hs_lt⟩ := ht.exists_mem_Ico_step hs
  exact (hgrid (n + 1)).continuousWithinAt ⟨hs, hs_lt.le⟩ |>.mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds hs_lt)))

private lemma swPrimitive_hasDerivAt {t : ℕ → ℝ} (ht : IsSwitchingSeq t) (n : ℕ) {s : ℝ}
    (hs : s ∈ Set.Ioo (t n) (t (n + 1))) :
    HasDerivAt (swPrimitive t) (switchingWeight t s) s := by
  have hsw : switchingWeight t s = (-1 : ℝ) ^ n := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [pow_mul, neg_one_sq, one_pow]
      exact switchingWeight_of_mem_good ht hs
    · rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
      exact switchingWeight_of_mem_bad ⟨hs.1.le, hs.2.le⟩
  have haff : HasDerivAt
      (fun r ↦ swPrimitive t (t n) + (r - t n) * (-1 : ℝ) ^ n) ((-1 : ℝ) ^ n) s := by
    simpa using (((hasDerivAt_id s).sub_const (t n)).mul_const ((-1 : ℝ) ^ n)).const_add
      (swPrimitive t (t n))
  rw [hsw]
  exact haff.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2)
    fun r hr ↦ swPrimitive_piece ht n ⟨hr.1.le, hr.2.le⟩)

/-- Counterexample to the single-`influenceSupNorm ψ` uniform velocity bound: for `N = 2` and
`d = 1`, there exist a positive bounded continuous influence function `ψ : ℝ → ℝ`, a switching
sequence `t`, and a Cucker--Smale solution `(x, v)` satisfying all standing flocking assumptions
such that `hkRadiusBound (influenceSupNorm ψ) t v₀ < ensembleMaxNorm v (t 2)`. -/
theorem counterexample_cs_lemma_7_8_single_K :
    ∃ (ψ : ℝ → ℝ) (t : ℕ → ℝ) (x₀ v₀ : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (x v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1)) (s : ℝ),
      (∀ r, 0 < ψ r) ∧ Bornology.IsBounded (Set.range ψ) ∧ Continuous ψ ∧
      Filter.Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, sInf (ψ '' Set.Icc 0 r))
        Filter.atTop Filter.atTop ∧
      IsSwitchingSeq t ∧
      (∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ) ∧
      (∀ n : ℕ, 1 / influenceSupNorm ψ < t (2 * n + 1) - t (2 * n)) ∧
      Summable (fun p : ℕ ↦ Real.log (badGrowthFactor (influenceSupNorm ψ) t p)) ∧
      IsCSSolution t ψ x₀ v₀ x v ∧ 0 ≤ s ∧
      hkRadiusBound (influenceSupNorm ψ) t v₀ < ensembleMaxNorm v s := by
  let h' : ℝ → ℝ := fun u ↦ 2 / 100 + 198 * max 0 (u - 199 / 100)
  have hh'_cont : Continuous h' := by dsimp [h']; fun_prop
  have hh'_bounds : ∀ u ∈ Set.Icc (0 : ℝ) 2, 2 / 100 ≤ h' u ∧ h' u ≤ 2 := by
    intro u hu
    dsimp [h']
    rcases le_total 0 (u - 199 / 100) with hle | hge
    · rw [max_eq_right hle]
      exact ⟨by linarith, by linarith [hu.2]⟩
    · rw [max_eq_left hge]
      norm_num
  let h : ℝ → ℝ := fun u ↦ ∫ τ in (0 : ℝ)..u, h' τ
  have hh_deriv : ∀ u : ℝ, HasDerivAt h (h' u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hh'_cont.intervalIntegrable 0 u)
      (hh'_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hh'_cont.continuousAt
  have hh_cont : Continuous h :=
    continuous_iff_continuousAt.mpr fun u ↦ (hh_deriv u).continuousAt
  have hh2_le : h 2 ≤ 6 / 100 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hh'_cont.intervalIntegrable (μ := volume) 0 (199 / 100))
      (hh'_cont.intervalIntegrable (μ := volume) (199 / 100) 2)
    have h1 : (∫ τ in (0 : ℝ)..(199 / 100), h' τ) ≤ 4 / 100 := by
      have heq : EqOn h' (fun _ ↦ (2 / 100 : ℝ)) (Set.uIcc 0 (199 / 100)) := by
        rw [Set.uIcc_of_le (by norm_num)]
        intro τ hτ
        dsimp [h']
        rw [max_eq_left (by linarith [hτ.2])]
        ring
      rw [intervalIntegral.integral_congr heq]
      norm_num
    have h2 : (∫ τ in (199 / 100 : ℝ)..2, h' τ) ≤ 2 / 100 := by
      calc (∫ τ in (199 / 100 : ℝ)..2, h' τ)
        _ ≤ ∫ _ in (199 / 100 : ℝ)..2, (2 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num)
            (hh'_cont.intervalIntegrable _ _) intervalIntegrable_const
            fun τ hτ ↦ (hh'_bounds τ ⟨by linarith [hτ.1], hτ.2⟩).2
        _ = 2 / 100 := by norm_num
    dsimp [h]
    linarith
  let w0 : ℝ → ℝ := fun u ↦ Real.exp (-h u)
  have hw0_cont : Continuous w0 := by dsimp [w0]; fun_prop
  have hw0_pos : ∀ u : ℝ, 0 < w0 u := fun u ↦ Real.exp_pos _
  have hw0_deriv : ∀ u : ℝ, HasDerivAt w0 (-h' u * w0 u) u := fun u ↦ by
    convert (hh_deriv u).neg.exp using 1
    dsimp [w0]
    ring
  let f : ℝ → ℝ := fun u ↦ 2 * ∫ τ in (0 : ℝ)..u, w0 τ
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (2 * w0 u) u := fun u ↦
    (intervalIntegral.integral_hasDerivAt_right (hw0_cont.intervalIntegrable 0 u)
      (hw0_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hw0_cont.continuousAt).const_mul 2
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun u ↦ (hf_deriv u).continuousAt
  have hf_mono : StrictMono f :=
    strictMono_of_deriv_pos fun u ↦ by
      rw [(hf_deriv u).deriv]
      positivity
  have hf0 : f 0 = 0 := by simp [f]
  let R₁ : ℝ := f 2
  have hR₁_pos : 0 < R₁ := by rw [← hf0]; exact hf_mono zero_lt_two
  have hmaps : Set.MapsTo f (Set.Icc 0 2) (Set.Icc 0 R₁) := fun u hu ↦
    ⟨by rw [← hf0]; exact hf_mono.monotone hu.1, hf_mono.monotone hu.2⟩
  have hbij : Function.Bijective (hmaps.restrict f (Set.Icc 0 2) (Set.Icc 0 R₁)) := by
    refine ⟨fun a b hab ↦ Subtype.ext (hf_mono.injective (congrArg Subtype.val hab)), fun y ↦ ?_⟩
    have hy : (y : ℝ) ∈ Set.Icc (f 0) (f 2) := by simp [hf0, R₁, y.2]
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc zero_le_two hf_cont.continuousOn hy
    exact ⟨⟨u, hu⟩, Subtype.ext hfu⟩
  let fEquiv : Set.Icc (0 : ℝ) 2 ≃ Set.Icc (0 : ℝ) R₁ := Equiv.ofBijective _ hbij
  have hf_res_cont : Continuous fEquiv :=
    Continuous.subtype_mk (hf_cont.comp continuous_subtype_val) _
  let homeo : Set.Icc (0 : ℝ) 2 ≃ₜ Set.Icc (0 : ℝ) R₁ := hf_res_cont.homeoOfEquivCompactToT2
  let clamp : ℝ → Set.Icc (0 : ℝ) R₁ := fun r ↦
    ⟨max 0 (min r R₁), le_max_left _ _, max_le hR₁_pos.le (min_le_right _ _)⟩
  have hclamp_cont : Continuous clamp := Continuous.subtype_mk (by fun_prop) _
  let ψ : ℝ → ℝ := fun r ↦ (1 / 2) * h' (homeo.symm (clamp r) : ℝ)
  have hψ_cont : Continuous ψ :=
    continuous_const.mul (hh'_cont.comp (continuous_subtype_val.comp
      (homeo.symm.continuous.comp hclamp_cont)))
  have hψ_bounds : ∀ r : ℝ, 1 / 100 ≤ ψ r ∧ ψ r ≤ 1 := by
    intro r
    have hm := (homeo.symm (clamp r)).2
    have hb := hh'_bounds _ hm
    dsimp [ψ]
    exact ⟨by linarith, by linarith⟩
  have hψ_pos : ∀ r : ℝ, 0 < ψ r := fun r ↦ by linarith [(hψ_bounds r).1]
  have hψ_bdd : Bornology.IsBounded (Set.range ψ) := by
    refine Metric.isBounded_Icc (1 / 100 : ℝ) 1 |>.subset ?_
    rintro _ ⟨r, rfl⟩
    exact hψ_bounds r
  have hψ_comp_f : ∀ u ∈ Set.Icc (0 : ℝ) 2, ψ (f u) = (1 / 2) * h' u := by
    intro u hu
    have hcl : clamp (f u) = homeo ⟨u, hu⟩ := by
      ext
      dsimp [clamp]
      have hfu := hmaps hu
      rw [min_eq_left hfu.2, max_eq_right hfu.1]
      rfl
    dsimp [ψ]
    rw [hcl, homeo.symm_apply_apply]
  have hψ_of_ge : ∀ r ≥ R₁, ψ r = 1 := by
    intro r hr
    have hcl : clamp r = homeo ⟨2, zero_le_two, le_rfl⟩ := by
      ext
      dsimp [clamp]
      rw [min_eq_right hr, max_eq_right hR₁_pos.le]
      rfl
    dsimp [ψ]
    rw [hcl, homeo.symm_apply_apply]
    dsimp [h']
    norm_num
  have hK : influenceSupNorm ψ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [influenceSupNorm_def]
      refine csSup_le ⟨|ψ 0|, ⟨0, rfl⟩⟩ ?_
      rintro _ ⟨r, rfl⟩
      dsimp only
      rw [abs_of_pos (hψ_pos r)]
      exact (hψ_bounds r).2
    · have := le_influenceSupNorm hψ_bdd R₁
      rwa [hψ_of_ge R₁ le_rfl] at this
  have hinfint : Filter.Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, sInf (ψ '' Set.Icc 0 r))
      Filter.atTop Filter.atTop := by
    let g : ℝ → ℝ := fun r ↦ sInf (ψ '' Set.Icc 0 r)
    have hg_anti : AntitoneOn g (Set.Ici 0) := by
      intro r₁ hr₁ r₂ _ hr₁₂
      exact csInf_le_csInf (hψ_bdd.subset (Set.image_subset_range _ _)).bddBelow
        ((Set.nonempty_Icc.mpr hr₁).image ψ) (Set.image_mono (Set.Icc_subset_Icc_right hr₁₂))
    have hg_ge : ∀ r ≥ (0 : ℝ), 1 / 100 ≤ g r := fun r hr ↦
      le_csInf ((Set.nonempty_Icc.mpr hr).image ψ) (by rintro _ ⟨u, -, rfl⟩; exact (hψ_bounds u).1)
    have htend_lin : Filter.Tendsto (fun R : ℝ ↦ (1 / 100 : ℝ) * R) Filter.atTop Filter.atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ htend_lin
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    have hint_g : IntervalIntegrable g volume 0 R :=
      (hg_anti.mono fun u (hu : u ∈ Set.uIcc 0 R) ↦ by
        rw [Set.uIcc_of_le hR] at hu; exact hu.1).intervalIntegrable
    calc (1 / 100 : ℝ) * R
      _ = ∫ _ in (0 : ℝ)..R, (1 / 100 : ℝ) := by simp [mul_comm]
      _ ≤ ∫ r in (0 : ℝ)..R, g r :=
        intervalIntegral.integral_mono_on hR intervalIntegrable_const hint_g
          fun r hr ↦ hg_ge r hr.1
  let b : ℕ → ℝ := fun p ↦ if p = 0 then 3 / 5 else (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ p
  let t : ℕ → ℝ := mkSwitchingSeq 2 b
  have hb_pos : ∀ p : ℕ, 0 < b p := fun p ↦ by
    dsimp [b]; split_ifs <;> positivity
  have ht : IsSwitchingSeq t := isSwitchingSeq_mkSwitchingSeq zero_lt_two hb_pos
  have htn : ∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ := by
    intro n
    rw [hK, div_one, mkSwitchingSeq_bad_sub]
    dsimp [b]
    split_ifs
    · linarith [Real.log_two_gt_d9]
    · have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith [Real.log_two_gt_d9]
  have htgood : ∀ n : ℕ, 1 / influenceSupNorm ψ < t (2 * n + 1) - t (2 * n) := by
    intro n
    rw [hK, div_one, mkSwitchingSeq_good_sub]
    norm_num
  have hb_eq : ∀ m : ℕ, b (m + 1) = (1 / 200 : ℝ) * (1 / 2 : ℝ) ^ m := fun m ↦ by
    simp only [b, Nat.succ_ne_zero, ↓reduceIte, pow_succ]
    ring
  have hb_shift_sum : Summable (fun m : ℕ ↦ b (m + 1)) := by
    simpa [hb_eq] using summable_geometric_two.mul_left (1 / 200 : ℝ)
  have hb_sum : Summable b := (summable_nat_add_iff 1).mp hb_shift_sum
  have hb_tsum : (∑' p : ℕ, b p) = 61 / 100 := by
    rw [hb_sum.tsum_eq_zero_add]
    have hts : (∑' m : ℕ, b (m + 1)) = 1 / 100 := by
      simp only [hb_eq]
      rw [tsum_mul_left, tsum_geometric_two]
      norm_num
    rw [hts]
    dsimp [b]
    norm_num
  have hsum1 : Summable fun p : ℕ ↦ Real.log (badGrowthFactor (influenceSupNorm ψ) t p) := by
    rw [hK]
    refine summable_log_badGrowthFactor_of_summable_bad zero_lt_one ht ?_
    simpa [t, mkSwitchingSeq_bad_sub] using hb_sum
  have ht1 : t 1 = 2 := by
    have := mkSwitchingSeq_good_sub 2 b 0
    linarith [ht.zero]
  let S : ℝ → ℝ := fun s ↦ swPrimitive t (max 0 s) - swPrimitive t 2
  have hS_cont : Continuous S :=
    ((swPrimitive_continuousOn ht).comp_continuous (continuous_const.max continuous_id)
      fun s ↦ le_max_left 0 s).sub continuous_const
  let w : ℝ → ℝ := fun s ↦ if s ≤ 2 then w0 s else w0 2 * Real.exp (-2 * S s)
  have hw_cont : Continuous w := by
    refine Continuous.if_le hw0_cont (by fun_prop) continuous_id continuous_const fun s hs ↦ ?_
    subst hs
    simp [S]
  have hw_pos : ∀ s : ℝ, 0 < w s := fun s ↦ by
    dsimp [w]
    split_ifs
    · exact hw0_pos s
    · exact mul_pos (hw0_pos 2) (Real.exp_pos _)
  let q : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, w u
  have hq_deriv : ∀ s : ℝ, HasDerivAt q (w s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 s)
      (hw_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hw_cont.continuousAt
  have hq_cont : Continuous q :=
    continuous_iff_continuousAt.mpr fun s ↦ (hq_deriv s).continuousAt
  have hq_nonneg : ∀ s ≥ 0, 0 ≤ q s := fun s hs ↦
    intervalIntegral.integral_nonneg hs fun u _ ↦ (hw_pos u).le
  have h2q_eq_f : ∀ s ∈ Set.Icc (0 : ℝ) 2, 2 * q s = f s := by
    intro s hs
    dsimp [q, f]
    congr 1
    refine intervalIntegral.integral_congr ?_
    rw [Set.uIcc_of_le hs.1]
    intro u hu
    dsimp [w]
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (hu.2.trans hs.2))
  have h2q_ge_R₁ : ∀ s ≥ 2, R₁ ≤ 2 * q s := by
    intro s hs
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hw_cont.intervalIntegrable (μ := volume) 0 2) (hw_cont.intervalIntegrable (μ := volume) 2 s)
    have hq2 : 2 * q 2 = R₁ := h2q_eq_f 2 ⟨zero_le_two, le_rfl⟩
    have hnonneg : 0 ≤ ∫ u in (2 : ℝ)..s, w u :=
      intervalIntegral.integral_nonneg hs fun u _ ↦ (hw_pos u).le
    dsimp [q] at hq2 ⊢
    linarith
  have hw_ode : ∀ (n : ℕ), ∀ s ∈ Set.Ioo (t n) (t (n + 1)),
      HasDerivAt w (-2 * switchingWeight t s * ψ (2 * q s) * w s) s := by
    intro n s hs
    rcases eq_or_ne n 0 with rfl | hn0
    · have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 2 := by simpa [ht.zero, ht1] using hs
      have hw_loc : w =ᶠ[𝓝 s] w0 := by
        filter_upwards [Iio_mem_nhds hs_Ioo.2] with r hr
        exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hr.le)
      have hsw : switchingWeight t s = 1 := switchingWeight_of_mem_good (n := 0) ht hs
      have hψs : ψ (2 * q s) = (1 / 2) * h' s := by
        rw [h2q_eq_f s ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩]
        exact hψ_comp_f s ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩
      have hw_eq : w s = w0 s := ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hs_Ioo.2.le)
      refine ((hw0_deriv s).congr_of_eventuallyEq hw_loc).congr_deriv ?_
      rw [hsw, hψs, hw_eq]
      ring
    · have htn_ge : 2 ≤ t n := by
        rw [← ht1]
        exact ht.strictMono.monotone (Nat.pos_of_ne_zero hn0)
      have hs_gt2 : 2 < s := htn_ge.trans_lt hs.1
      have hw_loc : w =ᶠ[𝓝 s] fun r ↦ w0 2 * Real.exp (-2 * S r) := by
        filter_upwards [Ioi_mem_nhds hs_gt2] with r hr
        exact ite_eq_right_iff.mpr fun hle ↦ False.elim ((not_le.mpr hr) hle)
      have hS_loc : S =ᶠ[𝓝 s] fun r ↦ swPrimitive t r - swPrimitive t 2 := by
        filter_upwards [Ioi_mem_nhds (zero_lt_two.trans hs_gt2)] with r hr
        simp [S, max_eq_right hr.le]
      have hS_deriv : HasDerivAt S (switchingWeight t s) s :=
        ((swPrimitive_hasDerivAt ht n hs).sub_const (swPrimitive t 2)).congr_of_eventuallyEq hS_loc
      have hw_eq : w s = w0 2 * Real.exp (-2 * S s) :=
        ite_eq_right_iff.mpr fun hle ↦ False.elim ((not_le.mpr hs_gt2) hle)
      have hψs : ψ (2 * q s) = 1 := hψ_of_ge (2 * q s) (h2q_ge_R₁ s hs_gt2.le)
      refine ((((hS_deriv.const_mul (-2)).exp).const_mul (w0 2)).congr_of_eventuallyEq
        hw_loc).congr_deriv ?_
      rw [hψs, hw_eq]
      ring
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := 0
  let v₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e0, -e0]
  let x : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) := fun i s ↦
    if i = 0 then q s • e0 else (-q s) • e0
  let v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) := fun i s ↦
    if i = 0 then w s • e0 else (-w s) • e0
  have hdist : ∀ s ≥ 0, ∀ i j : Fin 2, i ≠ j → ‖x i s - x j s‖ = 2 * q s := by
    intro s hs i j hij
    have he0 : ‖e0‖ = 1 := by simp [e0]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · contradiction
    · have hsub : x 0 s - x 1 s = (2 * q s) • e0 := by
        simp only [x, ↓reduceIte, one_ne_zero, ← sub_smul]
        congr 1; ring
      rw [hsub, norm_smul, he0, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg zero_le_two (hq_nonneg s hs))]
    · have hsub : x 1 s - x 0 s = (-2 * q s) • e0 := by
        simp only [x, ↓reduceIte, one_ne_zero, ← sub_smul]
        congr 1; ring
      rw [hsub, norm_smul, he0, mul_one, Real.norm_eq_abs, neg_mul, abs_neg,
        abs_of_nonneg (mul_nonneg zero_le_two (hq_nonneg s hs))]
    · contradiction
  refine ⟨ψ, t, x₀, v₀, x, v, t 2, hψ_pos, hψ_bdd, hψ_cont, hinfint, ht, htn, htgood, hsum1,
    ?_, ht.nonneg 2, ?_⟩
  · rw [isCSSolution_iff]
    have hw0_zero : w 0 = 1 := by simp [w, w0, h]
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · refine ⟨hq_cont.continuousOn.smul continuousOn_const,
        hw_cont.continuousOn.smul continuousOn_const,
        by simp [x, x₀, q], by simp [v, v₀, hw0_zero],
        fun s _ ↦ by simpa [x, v] using (hq_deriv s).smul_const e0, ?_⟩
      intro n s hs
      have hs0 : 0 ≤ s := (ht.nonneg n).trans hs.1.le
      have hv0_eq : v 0 = fun r ↦ w r • e0 := by ext r; simp [v]
      rw [hv0_eq]
      refine ((hw_ode n s hs).smul_const e0).congr_deriv ?_
      have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
      rw [csVelRHS_apply, herase, Finset.sum_singleton, distRate_apply, hdist s hs0 0 1 (by decide)]
      simp only [v, ↓reduceIte, one_ne_zero]
      ext k; fin_cases k
      simp [e0]; ring
    · refine ⟨hq_cont.continuousOn.neg.smul continuousOn_const,
        hw_cont.continuousOn.neg.smul continuousOn_const,
        by simp [x, x₀, q], by simp [v, v₀, hw0_zero],
        fun s _ ↦ by simpa [x, v] using (hq_deriv s).neg.smul_const e0, ?_⟩
      intro n s hs
      have hs0 : 0 ≤ s := (ht.nonneg n).trans hs.1.le
      have hv1_eq : v 1 = fun r ↦ (-w r) • e0 := by ext r; simp [v]
      rw [hv1_eq]
      refine ((hw_ode n s hs).neg.smul_const e0).congr_deriv ?_
      have herase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
      rw [csVelRHS_apply, herase, Finset.sum_singleton, distRate_apply, hdist s hs0 1 0 (by decide)]
      simp only [v, ↓reduceIte, one_ne_zero]
      ext k; fin_cases k
      simp [e0]; ring
  · have ht2 : t 2 = 13 / 5 := by
      have := mkSwitchingSeq_bad_sub 2 b 0
      dsimp [b] at this
      linarith [ht1]
    have hS_t2 : S (t 2) = -(3 / 5) := by
      have hm : max 0 (t 2) = t 2 := max_eq_right (ht.nonneg 2)
      dsimp [S]
      rw [hm, ← ht1, swPrimitive_piece ht 1 ⟨(ht.strictMono (by omega)).le, le_rfl⟩]
      rw [ht1, ht2]
      norm_num
    have hw_t2 : w (t 2) = Real.exp (-h 2 + 6 / 5) := by
      have hgt : ¬ t 2 ≤ 2 := by linarith
      have hw_eq : w (t 2) = w0 2 * Real.exp (-2 * S (t 2)) :=
        ite_eq_right_iff.mpr fun hle ↦ False.elim (hgt hle)
      rw [hw_eq, hS_t2]
      dsimp [w0]
      rw [← Real.exp_add]
      congr 1
      ring
    have hv0_max : ((Finset.univ.sup fun i : Fin 2 ↦ ‖v₀ i‖₊) : ℝ≥0) = (1 : ℝ) := by
      rw [← configMaxNorm_def]
      refine le_antisymm ?_ ?_
      · rw [configMaxNorm_le_iff zero_le_one]
        intro i; fin_cases i <;> simp [v₀, e0]
      · simpa [v₀, e0] using norm_le_configMaxNorm v₀ 0
    have hrad : hkRadiusBound (influenceSupNorm ψ) t v₀ = Real.exp (61 / 100) := by
      rw [hkRadiusBound_def, hK, one_mul, hv0_max, mul_one]
      have hts : (∑' p : ℕ, (t (2 * p + 2) - t (2 * p + 1))) = 61 / 100 := by
        simpa [t, mkSwitchingSeq_bad_sub] using hb_tsum
      rw [hts]
    have hv_ge : Real.exp (-h 2 + 6 / 5) ≤ ensembleMaxNorm v (t 2) := by
      have hn : ‖v 0 (t 2)‖ = w (t 2) := by
        simp [v, e0, norm_smul, Real.norm_eq_abs, abs_of_pos (hw_pos (t 2))]
      rw [← hw_t2, ← hn]
      exact norm_le_ensembleMaxNorm v 0 (t 2)
    rw [hrad]
    exact (Real.exp_lt_exp.mpr (by linarith [hh2_le])).trans_le hv_ge

end Counterexamples

end Papers.arxiv_2311_13238
