/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas T. Pfeffer, J. Darby Smith, William
   Severa, "Induced Distributions from Generalized Unfair Dice", arXiv:2309.07366 (v1),
   https://arxiv.org/abs/2309.07366. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07366.ArclengthLemma
public import Papers.arxiv_2309_07366.Defs
public import Papers.arxiv_2309_07366.SingleDie
public import Papers.arxiv_2309_07366.SupNormComparison

import Papers.arxiv_2309_07366.TwoDiceAndCoins

/-!
# Arclength Comparisons for Generalized Unfair Dice

This module formalizes the arclength comparison results of `arXiv:2309.07366v1` (*Induced
Distributions from Generalized Unfair Dice* by Douglas T. Pfeffer, J. Darby Smith, and William
Severa), proved under standard Lean axioms.

## Main declarations

* `dieArclengthSum`, `dieArclengthSum_eq_fin`: exact rank-`n` polygonal arclength sum over base-`q`
  probability tuples `v : Fin n → Fin q` (and equivalently over lexicographically ordered indices
  `i : Fin (q ^ n)`).
* `prop_arclengthbounds_fair`, `prop_arclengthbounds_unfair`, `prop_arclengthbounds`,
  `prop_arclengthbounds_of_iid`: graph arclength dichotomy (`√2` for fair dice, `2` for unfair
  dice with `HasSubunitWeights p`).
* `exists_arclength_ne_two_of_weight_one`: sharpness counterexample showing that the arclength `2`
  conclusion fails when `p_0 = 1` (violating `HasSubunitWeights p`).
* `dieIter_affine_on_rank_interval`, `dieIter_rank_interval_sub`,
  `dieIter_eq_dieCdf_on_rank_endpoints`, `theorem_arclength`, `theorem_arclength_fin`: piecewise
  affinity of the `n`-th iterate `f_n = T^n x` on rank-`n` base-`q` intervals and its exact
  arclength formula.
* `remark_tags_base4_example`: base-4 rank-2 tuple-tag verification.
* `tendsto_dieArclengthSum`, `dieArclengthSum_fair`, `tendsto_arclength_fair`, `corr_unfairarc`,
  `corr_unfairarc_average`: convergence of finite-roll arclength sums to the full CDF arclength
  and the limit `2` for unfair dice.
* `cantor_arclength_eq_two`, `cantor_arclength_sum_formula`, `cantor_arclength_limit_direct`,
  `nonvacuous_unfair_die_witness`: arclength `2` of the Cantor function, its direct closed-form
  finite-roll limit, and a joint non-vacuity witness for all single-die, two-dice, contraction,
  and arclength theorems.

## Source correspondence

* `_e_comparisons.tex` (`\label{prop:arclengthbounds}`, Cantor arclength
  remark).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_07366

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology unitInterval

/-! ### Finite-Roll Arclength Sum Definition -/

section ArclengthSumDef

/-- Exact rank-`n` polygonal arclength sum
`∑ v : Fin n → Fin q, √((1 / q ^ n) ^ 2 + (tupleProd p v) ^ 2)` associated with `n` rolls of a
`q`-sided die with distribution `p`. -/
noncomputable def dieArclengthSum {q : ℕ} (p : PMF (Fin q)) (n : ℕ) : ℝ :=
  ∑ v : Fin n → Fin q, Real.sqrt ((1 / (q : ℝ) ^ n) ^ 2 + (tupleProd p v) ^ 2)

/-- Definitional expansion of `dieArclengthSum`. -/
theorem dieArclengthSum_def {q : ℕ} (p : PMF (Fin q)) (n : ℕ) :
    dieArclengthSum p n =
      ∑ v : Fin n → Fin q, Real.sqrt ((1 / (q : ℝ) ^ n) ^ 2 + (tupleProd p v) ^ 2) :=
  (rfl)

/-- Equivalence between `dieArclengthSum p n` and the lexicographically indexed sum over
`i : Fin (q ^ n)` via `Fin.radixBlockEquiv q n`. -/
theorem dieArclengthSum_eq_fin {q : ℕ} [NeZero q] (p : PMF (Fin q)) (n : ℕ) :
    dieArclengthSum p n =
      ∑ i : Fin (q ^ n),
        Real.sqrt ((1 / (q : ℝ) ^ n) ^ 2 +
          (tupleProd p ((Fin.radixBlockEquiv q n).symm i)) ^ 2) := by
  rw [dieArclengthSum_def]
  exact (Equiv.sum_comp (Fin.radixBlockEquiv q n).symm
    (fun v : Fin n → Fin q ↦
      Real.sqrt ((1 / (q : ℝ) ^ n) ^ 2 + (tupleProd p v) ^ 2))).symm

/-- Nonnegativity of `dieArclengthSum p n`. -/
theorem dieArclengthSum_nonneg {q : ℕ} (p : PMF (Fin q)) (n : ℕ) :
    0 ≤ dieArclengthSum p n :=
  Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

end ArclengthSumDef

/-! ### Arclength Dichotomy -/

section ArclengthBoundsProp

/-- If every face of a `q`-sided die (`1 < q`) has probability `1 / q`, then the graph of
`dieCdf p` on `[0, 1]` has arclength `√2`. -/
theorem prop_arclengthbounds_fair {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    (hfair : ∀ j : Fin q, (p j).toReal = 1 / (q : ℝ)) :
    (eVariationOn (Complex.graphEmbedding (dieCdf p)) (Set.Icc (0 : ℝ) 1)).toReal =
      Real.sqrt 2 := by
  have heq : Set.EqOn (Complex.graphEmbedding (dieCdf p)) (Complex.graphEmbedding id)
      (Set.Icc (0 : ℝ) 1) := fun x hx ↦ by
    simp only [Complex.graphEmbedding_apply, (maintheorem2_uniform hq p hfair).1 x hx, id_eq]
  rw [eVariationOn.eq_of_eqOn heq, toReal_eVariationOn_graphEmbedding_id_Icc_zero_one]

/-- Under `HasSubunitWeights p`, if some face has probability `≠ 1 / q`, then the graph of
`dieCdf p` on `[0, 1]` has arclength `2`. -/
theorem prop_arclengthbounds_unfair {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) (hunfair : IsUnfairDie p) :
    (eVariationOn (Complex.graphEmbedding (dieCdf p)) (Set.Icc (0 : ℝ) 1)).toReal = 2 := by
  have hcont : ContinuousOn (dieCdf p) (Set.Icc (0 : ℝ) 1) :=
    (continuous_dieCdf hq p hp).continuousOn
  have hmono : MonotoneOn (dieCdf p) (Set.Icc (0 : ℝ) 1) :=
    (monotone_dieCdf p).monotoneOn _
  have h0 : dieCdf p 0 = 0 := dieCdf_zero hq p hp
  have h1 : dieCdf p 1 = 1 := dieCdf_one p
  have hsing : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), HasDerivAt (dieCdf p) 0 x :=
    (maintheorem2_singular hq p hunfair).2.2.1
  exact (lemma_arclength hcont hmono h0 h1).mpr hsing

/-- For a `q`-sided die (`1 < q`) with `HasSubunitWeights p`, the arclength of `dieCdf p` on
`[0, 1]` is `√2` in the fair case and `2` in the unfair case. -/
theorem prop_arclengthbounds {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) (hp : HasSubunitWeights p) :
    ((∀ j : Fin q, (p j).toReal = 1 / (q : ℝ)) →
      (eVariationOn (Complex.graphEmbedding (dieCdf p)) (Set.Icc (0 : ℝ) 1)).toReal =
        Real.sqrt 2) ∧
    (IsUnfairDie p →
      (eVariationOn (Complex.graphEmbedding (dieCdf p)) (Set.Icc (0 : ℝ) 1)).toReal = 2) :=
  ⟨prop_arclengthbounds_fair hq p, prop_arclengthbounds_unfair hq p hp⟩

/-- Graph arclength dichotomy stated directly for an arbitrary i.i.d. sequence
`x : ℕ → Ω → Fin q` with marginal `p.toMeasure` on `(Ω, P)`. -/
theorem prop_arclengthbounds_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) {x : ℕ → Ω → Fin q}
    (hx_meas : ∀ i, Measurable (x i)) (hx_indep : iIndepFun x P)
    (hx_law : ∀ i, P.map (x i) = p.toMeasure) :
    let F := ProbabilityTheory.cdf (P.map fun ω ↦ Real.ofDigits (fun i ↦ x i ω))
    ((∀ j : Fin q, (p j).toReal = 1 / (q : ℝ)) →
      (eVariationOn (Complex.graphEmbedding F) (Set.Icc (0 : ℝ) 1)).toReal = Real.sqrt 2) ∧
    (IsUnfairDie p →
      (eVariationOn (Complex.graphEmbedding F) (Set.Icc (0 : ℝ) 1)).toReal = 2) := by
  dsimp only
  rw [cdf_map_ofDigits_eq_dieCdf p hx_meas hx_indep hx_law]
  exact prop_arclengthbounds hq p hp

/-- Sharpness counterexample for `HasSubunitWeights`: for every `q > 1`, the degenerate die
`p = PMF.pure 0` is unfair, yet its CDF is identically `1` on `[0, 1]` and hence has graph
arclength `1 ≠ 2` on `[0, 1]`. -/
theorem exists_arclength_ne_two_of_weight_one {q : ℕ} (hq : 1 < q) :
    ∃ p : PMF (Fin q), IsUnfairDie p ∧
      (eVariationOn (Complex.graphEmbedding (dieCdf p)) (Set.Icc (0 : ℝ) 1)).toReal = 1 := by
  let z : Fin q := ⟨0, by omega⟩
  let p : PMF (Fin q) := PMF.pure z
  have hunfair : IsUnfairDie p := by
    rw [isUnfairDie_iff]
    refine ⟨z, ?_⟩
    have hpz : (p z).toReal = 1 := by simp [p]
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    rw [hpz]
    intro heq
    have hq_eq : (q : ℝ) = 1 := by
      have := (eq_div_iff (by positivity : (q : ℝ) ≠ 0)).mp heq
      linarith
    linarith
  have hcdf_one : ∀ x ∈ Set.Icc (0 : ℝ) 1, dieCdf p x = 1 := fun x hx ↦ by
    refine le_antisymm (dieCdf_le_one p x) ?_
    have hmem0 : (fun _ : ℕ ↦ z) ∈ {ω : ℕ → Fin q | Real.ofDigits ω ≤ x} := by
      simp only [Set.mem_ofPred_eq]
      have h0 : Real.ofDigits (fun _ : ℕ ↦ z) = 0 :=
        Real.ofDigits_eq_zero_iff.mpr fun _ ↦ rfl
      linarith [hx.1]
    have hconst : dieSpaceMeasure p {fun _ : ℕ ↦ z} = 1 := by
      have hset : ({fun _ : ℕ ↦ z} : Set (ℕ → Fin q)) =
          ⋂ n : ℕ, prefixCylinder (fun _ : Fin n ↦ z) := by
        ext ω
        simp only [Set.mem_singleton_iff, Set.mem_iInter, mem_prefixCylinder_iff]
        exact ⟨fun h _ _ ↦ by rw [h], fun h ↦ funext fun n ↦ h (n + 1) ⟨n, Nat.lt_succ_self n⟩⟩
      have hanti : Antitone (fun n : ℕ ↦ prefixCylinder (fun _ : Fin n ↦ z)) :=
        fun _ _ hmn _ hω ↦ mem_prefixCylinder_iff.mpr fun i ↦
          mem_prefixCylinder_iff.mp hω ⟨i.1, lt_of_lt_of_le i.isLt hmn⟩
      have hlim := tendsto_measure_iInter_atTop (μ := dieSpaceMeasure p)
        (fun _ ↦ (measurableSet_prefixCylinder _).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
      have hlim1 : Tendsto (fun n : ℕ ↦ dieSpaceMeasure p
          (prefixCylinder (fun _ : Fin n ↦ z))) atTop (𝓝 1) := by
        simp_rw [dieSpaceMeasure_prefixCylinder, p, PMF.pure_apply_self, Finset.prod_const_one]
        exact tendsto_const_nhds
      rw [hset]
      exact tendsto_nhds_unique hlim hlim1
    have hle : (1 : ENNReal) ≤ dieSpaceMeasure p {ω : ℕ → Fin q | Real.ofDigits ω ≤ x} := by
      calc (1 : ENNReal) = dieSpaceMeasure p {fun _ : ℕ ↦ z} := hconst.symm
        _ ≤ dieSpaceMeasure p {ω : ℕ → Fin q | Real.ofDigits ω ≤ x} :=
            measure_mono (Set.singleton_subset_iff.mpr hmem0)
    have heq1 : dieSpaceMeasure p {ω : ℕ → Fin q | Real.ofDigits ω ≤ x} = 1 :=
      le_antisymm (prob_le_one) hle
    rw [dieCdf_eq_prob_le, measureReal_def, heq1, ENNReal.toReal_one]
  refine ⟨p, hunfair, ?_⟩
  have haff := eVariationOn_graphEmbedding_affine (F := dieCdf p) (a := 0) (b := 1) (m := 0)
    zero_le_one fun x hx ↦ by rw [hcdf_one x hx, hcdf_one 0 ⟨le_rfl, zero_le_one⟩]; ring
  rw [haff, hcdf_one 1 ⟨zero_le_one, le_rfl⟩, hcdf_one 0 ⟨le_rfl, zero_le_one⟩]
  norm_num

end ArclengthBoundsProp

/-! ### Piecewise Affinity and Exact Arclength of `f_n = T^n x` -/

section FiniteRollArclength

/-- On each rank-`n` base-`q` interval
`[radixBlockToNat w / q ^ n, (radixBlockToNat w + 1) / q ^ n]`, the `n`-th iterate `dieIter hq p n`
is affine with slope `q ^ n * tupleProd p w`. -/
theorem dieIter_affine_on_rank_interval {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) :
    ∀ (n : ℕ) (w : Fin n → Fin q) {x : ℝ},
      x ∈ Set.Icc ((Fin.radixBlockToNat w : ℝ) / (q : ℝ) ^ n)
        (((Fin.radixBlockToNat w : ℝ) + 1) / (q : ℝ) ^ n) →
      unitExtend (dieIter hq p n) x =
        unitExtend (dieIter hq p n) ((Fin.radixBlockToNat w : ℝ) / (q : ℝ) ^ n) +
          ((q : ℝ) ^ n * tupleProd p w) * (x - (Fin.radixBlockToNat w : ℝ) / (q : ℝ) ^ n) := by
  intro n
  induction n with
  | zero =>
    intro w x hx
    have h0 : Fin.radixBlockToNat w = 0 := Fin.radixBlockToNat_zero w
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [h0] using hx
    have hval : unitExtend (dieIter hq p 0) x = x := by
      rw [dieIter_zero]
      simpa [unitIdentityMap_apply] using unitExtend_coe unitIdentityMap ⟨x, hx'⟩
    have hval0 : unitExtend (dieIter hq p 0) 0 = 0 := by
      rw [dieIter_zero]
      simpa [unitIdentityMap_apply] using unitExtend_coe unitIdentityMap 0
    simp only [h0, Nat.cast_zero, pow_zero, div_one, tupleProd_zero, mul_one, one_mul, sub_zero,
      hval, hval0, zero_add]
  | succ n ih =>
    intro w x hx
    have hq0 : 0 < q := by omega
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
    have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos hqR n
    let k : Fin q := w 0
    let w' : Fin n → Fin q := fun i ↦ w i.succ
    have hnat : Fin.radixBlockToNat w = (k : ℕ) * q ^ n + Fin.radixBlockToNat w' :=
      Fin.radixBlockToNat_succ_zero w
    have hw'_lt : Fin.radixBlockToNat w' < q ^ n := Fin.radixBlockToNat_lt w'
    have hnatR :
        (Fin.radixBlockToNat w : ℝ) = (k : ℝ) * (q : ℝ) ^ n + (Fin.radixBlockToNat w' : ℝ) := by
      exact_mod_cast hnat
    set x0 : ℝ := (Fin.radixBlockToNat w : ℝ) / (q : ℝ) ^ (n + 1)
    set y0 : ℝ := (Fin.radixBlockToNat w' : ℝ) / (q : ℝ) ^ n
    have hy0_eq : (q : ℝ) * x0 - (k : ℝ) = y0 := by
      simp only [x0, y0, hnatR, pow_succ']
      field_simp [hqR.ne', hqn_pos.ne']
      ring
    have hx_sub_k : x ∈ Set.Icc ((k : ℝ) / (q : ℝ)) (((k : ℝ) + 1) / (q : ℝ)) := by
      have hw'1 : (Fin.radixBlockToNat w' : ℝ) + 1 ≤ (q : ℝ) ^ n := by
        exact_mod_cast Nat.succ_le_of_lt hw'_lt
      refine ⟨?_, ?_⟩
      · calc (k : ℝ) / (q : ℝ)
            = ((k : ℝ) * (q : ℝ) ^ n) / (q : ℝ) ^ (n + 1) := by
              rw [pow_succ']
              field_simp [hqR.ne', hqn_pos.ne']
          _ ≤ (Fin.radixBlockToNat w : ℝ) / (q : ℝ) ^ (n + 1) := by
              rw [hnatR]
              have hw'_nonneg : (0 : ℝ) ≤ (Fin.radixBlockToNat w' : ℝ) := Nat.cast_nonneg _
              exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ ≤ x := hx.1
      · calc x ≤ ((Fin.radixBlockToNat w : ℝ) + 1) / (q : ℝ) ^ (n + 1) := hx.2
          _ ≤ (((k : ℝ) + 1) * (q : ℝ) ^ n) / (q : ℝ) ^ (n + 1) := by
              rw [hnatR]
              exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
          _ = ((k : ℝ) + 1) / (q : ℝ) := by
              rw [pow_succ']
              field_simp [hqR.ne', hqn_pos.ne']
    have hx0_sub_k : x0 ∈ Set.Icc ((k : ℝ) / (q : ℝ)) (((k : ℝ) + 1) / (q : ℝ)) := by
      have hw'1 : (Fin.radixBlockToNat w' : ℝ) + 1 ≤ (q : ℝ) ^ n := by
        exact_mod_cast Nat.succ_le_of_lt hw'_lt
      refine ⟨?_, ?_⟩
      · calc (k : ℝ) / (q : ℝ)
            = ((k : ℝ) * (q : ℝ) ^ n) / (q : ℝ) ^ (n + 1) := by
              rw [pow_succ']
              field_simp [hqR.ne', hqn_pos.ne']
          _ ≤ x0 := by
              simp only [x0, hnatR]
              have hw'_nonneg : (0 : ℝ) ≤ (Fin.radixBlockToNat w' : ℝ) := Nat.cast_nonneg _
              exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      · calc x0 ≤ ((Fin.radixBlockToNat w : ℝ) + 1) / (q : ℝ) ^ (n + 1) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ ≤ (((k : ℝ) + 1) * (q : ℝ) ^ n) / (q : ℝ) ^ (n + 1) := by
              rw [hnatR]
              exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
          _ = ((k : ℝ) + 1) / (q : ℝ) := by
              rw [pow_succ']
              field_simp [hqR.ne', hqn_pos.ne']
    have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨le_trans (by positivity) hx_sub_k.1, hx_sub_k.2.trans ?_⟩
      rw [div_le_one hqR]
      exact_mod_cast (show (k : ℕ) + 1 ≤ q from k.isLt)
    have hx0_Icc : x0 ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨le_trans (by positivity) hx0_sub_k.1, hx0_sub_k.2.trans ?_⟩
      rw [div_le_one hqR]
      exact_mod_cast (show (k : ℕ) + 1 ≤ q from k.isLt)
    have hy_mem : (q : ℝ) * x - (k : ℝ) ∈
        Set.Icc y0 (((Fin.radixBlockToNat w' : ℝ) + 1) / (q : ℝ) ^ n) := by
      refine ⟨?_, ?_⟩
      · have h1 : (Fin.radixBlockToNat w : ℝ) ≤ (q : ℝ) ^ (n + 1) * x :=
          (div_le_iff₀' (by positivity)).mp hx.1
        rw [hnatR, pow_succ'] at h1
        rw [show y0 = (Fin.radixBlockToNat w' : ℝ) / (q : ℝ) ^ n from rfl, div_le_iff₀' hqn_pos]
        nlinarith
      · have h2 : (q : ℝ) ^ (n + 1) * x ≤ (Fin.radixBlockToNat w : ℝ) + 1 :=
          (le_div_iff₀' (by positivity)).mp hx.2
        rw [hnatR, pow_succ'] at h2
        rw [le_div_iff₀' hqn_pos]
        nlinarith
    have hstep_x : unitExtend (dieIter hq p (n + 1)) x =
        (∑ j ∈ Finset.univ.filter (· < k), (p j).toReal) +
          (p k).toReal * unitExtend (dieIter hq p n) ((q : ℝ) * x - (k : ℝ)) := by
      change unitExtend (dieIter hq p (n + 1)) ((⟨x, hx_Icc⟩ : I) : ℝ) = _
      rw [unitExtend_coe, dieIter_succ]
      exact dieRecOp_apply_on_Icc hq p (dieIter_mem_boundaryUnitSet hq p n) k hx_sub_k
    have hstep_x0 : unitExtend (dieIter hq p (n + 1)) x0 =
        (∑ j ∈ Finset.univ.filter (· < k), (p j).toReal) +
          (p k).toReal * unitExtend (dieIter hq p n) y0 := by
      change unitExtend (dieIter hq p (n + 1)) ((⟨x0, hx0_Icc⟩ : I) : ℝ) = _
      rw [unitExtend_coe, dieIter_succ, ← hy0_eq]
      exact dieRecOp_apply_on_Icc hq p (dieIter_mem_boundaryUnitSet hq p n) k hx0_sub_k
    have hih := ih w' hy_mem
    have hprod : tupleProd p w = (p k).toReal * tupleProd p w' := tupleProd_succ_zero p w
    have hdiff : ((q : ℝ) * x - (k : ℝ)) - y0 = (q : ℝ) * (x - x0) := by
      rw [← hy0_eq]; ring
    rw [hstep_x, hstep_x0, hih, hdiff, hprod, pow_succ']
    ring

/-- The increment of `dieIter hq p n` across a rank-`n` base-`q` interval equals `tupleProd p w`. -/
theorem dieIter_rank_interval_sub {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) {n : ℕ}
    (w : Fin n → Fin q) :
    unitExtend (dieIter hq p n) (((Fin.radixBlockToNat w : ℝ) + 1) / (q : ℝ) ^ n) -
      unitExtend (dieIter hq p n) ((Fin.radixBlockToNat w : ℝ) / (q : ℝ) ^ n) =
        tupleProd p w := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos hqR n
  have hmem : ((Fin.radixBlockToNat w : ℝ) + 1) / (q : ℝ) ^ n ∈
      Set.Icc ((Fin.radixBlockToNat w : ℝ) / (q : ℝ) ^ n)
        (((Fin.radixBlockToNat w : ℝ) + 1) / (q : ℝ) ^ n) :=
    ⟨div_le_div_of_nonneg_right (by linarith) hqn_pos.le, le_rfl⟩
  have haff := dieIter_affine_on_rank_interval hq p n w hmem
  have hsub : ((Fin.radixBlockToNat w : ℝ) + 1) / (q : ℝ) ^ n -
      (Fin.radixBlockToNat w : ℝ) / (q : ℝ) ^ n = 1 / (q : ℝ) ^ n := by
    field_simp [hqn_pos.ne']
    ring
  rw [haff, add_sub_cancel_left, hsub]
  field_simp [hqn_pos.ne']

/-- Under `HasSubunitWeights p`, the `n`-th iterate `dieIter hq p n` agrees with the full CDF
`dieCdf p` on every rank-`n` base-`q` grid point `i / q ^ n` (`0 ≤ i ≤ q ^ n`). -/
theorem dieIter_eq_dieCdf_on_rank_endpoints {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) (n : ℕ) :
    ∀ i ≤ q ^ n,
      unitExtend (dieIter hq p n) ((i : ℝ) / (q : ℝ) ^ n) = dieCdf p ((i : ℝ) / (q : ℝ) ^ n) := by
  have : NeZero q := ⟨by omega⟩
  intro i
  induction i with
  | zero =>
    intro _
    simp only [Nat.cast_zero, zero_div]
    change unitExtend (dieIter hq p n) ((0 : I) : ℝ) = dieCdf p 0
    rw [unitExtend_coe, (mem_boundaryUnitSet_iff.mp (dieIter_mem_boundaryUnitSet hq p n)).1,
      dieCdf_zero hq p hp]
  | succ i ih =>
    intro hi
    have hi_lt : i < q ^ n := Nat.lt_of_succ_le hi
    have hprev := ih hi_lt.le
    let k : Fin (q ^ n) := ⟨i, hi_lt⟩
    let w : Fin n → Fin q := (Fin.radixBlockEquiv q n).symm k
    have hw_nat : Fin.radixBlockToNat w = i := by
      rw [← Fin.val_radixBlockEquiv_apply, Equiv.apply_symm_apply]
    have hiter := dieIter_rank_interval_sub hq p w
    have hcdf := dieCdf_rank_interval_sub_word hq p hp w
    rw [hw_nat] at hiter hcdf
    push_cast
    linarith

/-- For any `q`-sided die (`1 < q`) and `n : ℕ`, the graph arclength of `f_n = T^n x` on `[0, 1]`
equals `dieArclengthSum p n`. -/
theorem theorem_arclength {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) (n : ℕ) :
    (eVariationOn (Complex.graphEmbedding (unitExtend (dieIter hq p n)))
        (Set.Icc (0 : ℝ) 1)).toReal =
      dieArclengthSum p n := by
  have : NeZero q := ⟨by omega⟩
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos hqR n
  let t : ℕ → ℝ := fun i ↦ (i : ℝ) / (q : ℝ) ^ n
  have ht_mono : Monotone t := fun i j hij ↦
    div_le_div_of_nonneg_right (by exact_mod_cast hij) hqn_pos.le
  have ht0 : t 0 = 0 := by simp [t]
  have htN : t (q ^ n) = 1 := by
    simp only [t, Nat.cast_pow]
    exact div_self hqn_pos.ne'
  have haff : ∀ i < q ^ n, ∃ m : ℝ, ∀ x ∈ Set.Icc (t i) (t (i + 1)),
      unitExtend (dieIter hq p n) x =
        unitExtend (dieIter hq p n) (t i) + m * (x - t i) := fun i hi ↦ by
    let k : Fin (q ^ n) := ⟨i, hi⟩
    let w : Fin n → Fin q := (Fin.radixBlockEquiv q n).symm k
    have hw_nat : Fin.radixBlockToNat w = i := by
      rw [← Fin.val_radixBlockEquiv_apply, Equiv.apply_symm_apply]
    refine ⟨(q : ℝ) ^ n * tupleProd p w, fun x hx ↦ ?_⟩
    have hx' : x ∈ Set.Icc ((Fin.radixBlockToNat w : ℝ) / (q : ℝ) ^ n)
        (((Fin.radixBlockToNat w : ℝ) + 1) / (q : ℝ) ^ n) := by
      simpa [t, hw_nat, Nat.cast_add, Nat.cast_one] using hx
    simpa [t, hw_nat] using dieIter_affine_on_rank_interval hq p n w hx'
  have hpiece := eVariationOn_graphEmbedding_piecewise_affine ht_mono haff
  rw [ht0, htN] at hpiece
  rw [hpiece, dieArclengthSum_eq_fin, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let w : Fin n → Fin q := (Fin.radixBlockEquiv q n).symm k
  have hw_nat : Fin.radixBlockToNat w = k.1 := by
    rw [← Fin.val_radixBlockEquiv_apply, Equiv.apply_symm_apply]
  have hdx : t (k.1 + 1) - t k.1 = 1 / (q : ℝ) ^ n := by
    simp only [t, Nat.cast_add, Nat.cast_one]
    field_simp [hqn_pos.ne']
    ring
  have hdy : unitExtend (dieIter hq p n) (t (k.1 + 1)) - unitExtend (dieIter hq p n) (t k.1) =
      tupleProd p w := by
    simpa [t, hw_nat, Nat.cast_add, Nat.cast_one] using dieIter_rank_interval_sub hq p w
  rw [hdx, hdy]

/-- Lexicographic-index form of the exact arclength formula for `f_n = T^n x` summed over
`i : Fin (q ^ n)`. -/
theorem theorem_arclength_fin {q : ℕ} [NeZero q] (hq : 1 < q) (p : PMF (Fin q)) (n : ℕ) :
    (eVariationOn (Complex.graphEmbedding (unitExtend (dieIter hq p n)))
        (Set.Icc (0 : ℝ) 1)).toReal =
      ∑ i : Fin (q ^ n),
        Real.sqrt ((1 / (q : ℝ) ^ n) ^ 2 +
          (tupleProd p ((Fin.radixBlockEquiv q n).symm i)) ^ 2) := by
  rw [theorem_arclength hq p n, dieArclengthSum_eq_fin]

/-- Base-4 rank-2 tuple-tag identities: `(3, 2)` indexes interval `14`, `(2, 3)` indexes interval
`11`, `(1, 3)` indexes interval `7`, and `(3, 2)` and `(2, 3)` have equal probability products
`p 3 * p 2 = p 2 * p 3`. -/
theorem remark_tags_base4_example (p : PMF (Fin 4)) :
    (Fin.radixBlockEquiv 4 2 (![3, 2] : Fin 2 → Fin 4) : ℕ) = 14 ∧
      (Fin.radixBlockEquiv 4 2 (![2, 3] : Fin 2 → Fin 4) : ℕ) = 11 ∧
      (Fin.radixBlockEquiv 4 2 (![1, 3] : Fin 2 → Fin 4) : ℕ) = 7 ∧
      tupleProd p (![3, 2] : Fin 2 → Fin 4) = tupleProd p (![2, 3] : Fin 2 → Fin 4) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp only [tupleProd_def, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end FiniteRollArclength

/-! ### Arclength Convergence and Corollary `\label{corr:unfairarc}` -/

section ArclengthLimit

/-- Every finite-roll arclength sum `dieArclengthSum p n` is bounded above by the full CDF
arclength on `[0, 1]`. -/
theorem dieArclengthSum_le_arclength_dieCdf {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) (n : ℕ) :
    dieArclengthSum p n ≤
      (eVariationOn (Complex.graphEmbedding (dieCdf p)) (Set.Icc (0 : ℝ) 1)).toReal := by
  have : NeZero q := ⟨by omega⟩
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos hqR n
  let t : ℕ → ℝ := fun i ↦ (i : ℝ) / (q : ℝ) ^ n
  have ht_mono : MonotoneOn t (Set.Iic (q ^ n)) := fun i _ j _ hij ↦
    div_le_div_of_nonneg_right (by exact_mod_cast hij) hqn_pos.le
  have ht_mem : ∀ i ∈ Set.Iic (q ^ n), t i ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦ by
    refine ⟨by positivity, ?_⟩
    rw [show t i = (i : ℝ) / (q : ℝ) ^ n from rfl, div_le_one hqn_pos]
    exact_mod_cast hi
  have hpoly : ∑ i ∈ Finset.range (q ^ n),
      edist (Complex.graphEmbedding (dieCdf p) (t (i + 1)))
        (Complex.graphEmbedding (dieCdf p) (t i)) ≤
      eVariationOn (Complex.graphEmbedding (dieCdf p)) (Set.Icc (0 : ℝ) 1) :=
    eVariationOn.sum_le_of_monotoneOn_Iic ht_mono ht_mem
  have hsum_eq : ∑ i ∈ Finset.range (q ^ n),
      edist (Complex.graphEmbedding (dieCdf p) (t (i + 1)))
        (Complex.graphEmbedding (dieCdf p) (t i)) =
      ENNReal.ofReal (dieArclengthSum p n) := by
    rw [dieArclengthSum_eq_fin, Finset.sum_range,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.sqrt_nonneg _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [edist_dist, dist_eq_norm, Complex.norm_graphEmbedding_sub]
    congr 1
    have hdx : t (k.1 + 1) - t k.1 = 1 / (q : ℝ) ^ n := by
      simp only [t, Nat.cast_add, Nat.cast_one]
      field_simp [hqn_pos.ne']
      ring
    have hdy : dieCdf p (t (k.1 + 1)) - dieCdf p (t k.1) =
        tupleProd p ((Fin.radixBlockEquiv q n).symm k) := by
      simpa [t, Nat.cast_add, Nat.cast_one] using
        dieCdf_rank_interval_sub hq p hp n k
    rw [hdx, hdy]
  rw [hsum_eq] at hpoly
  have hfin : eVariationOn (Complex.graphEmbedding (dieCdf p)) (Set.Icc (0 : ℝ) 1) ≠ ⊤ :=
    boundedVariationOn_graphEmbedding_of_monotoneOn ((monotone_dieCdf p).monotoneOn _)
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hpoly

/-- Under `HasSubunitWeights p`, the finite-roll arclength sums `dieArclengthSum p n` converge to
the graph arclength of `dieCdf p` on `[0, 1]`. -/
theorem tendsto_dieArclengthSum {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) :
    Tendsto (dieArclengthSum p) atTop
      (𝓝 (eVariationOn (Complex.graphEmbedding (dieCdf p)) (Set.Icc (0 : ℝ) 1)).toReal) := by
  set V : ENNReal := eVariationOn (Complex.graphEmbedding (dieCdf p)) (Set.Icc (0 : ℝ) 1)
  have hV_fin : V ≠ ⊤ :=
    boundedVariationOn_graphEmbedding_of_monotoneOn ((monotone_dieCdf p).monotoneOn _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : ENNReal.ofReal (V.toReal - ε / 2) < V := by
    rcases le_or_gt (V.toReal - ε / 2) 0 with hnonpos | hpos
    · rw [ENNReal.ofReal_of_nonpos hnonpos]
      have hposV : (0 : ENNReal) < V := by
        have h1 : ENNReal.ofReal 1 ≤ V := by
          calc ENNReal.ofReal 1
              ≤ ENNReal.ofReal ‖Complex.graphEmbedding (dieCdf p) 1 -
                  Complex.graphEmbedding (dieCdf p) 0‖ := by
                refine ENNReal.ofReal_le_ofReal ?_
                have h := Complex.abs_sub_le_norm_graphEmbedding_sub (dieCdf p) 1 0
                norm_num at h
                exact h
            _ = edist (Complex.graphEmbedding (dieCdf p) 1)
                  (Complex.graphEmbedding (dieCdf p) 0) := by
                rw [edist_dist, dist_eq_norm]
            _ ≤ V := eVariationOn.edist_le _ ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
        exact lt_of_lt_of_le (by simp) h1
      exact hposV
    · conv_rhs => rw [← ENNReal.ofReal_toReal hV_fin]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have hex : ∃ p₀ : ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ Set.Icc (0 : ℝ) 1 },
      ENNReal.ofReal (V.toReal - ε / 2) <
        ∑ i ∈ Finset.range p₀.1,
          edist (Complex.graphEmbedding (dieCdf p) (p₀.2.1 (i + 1)))
            (Complex.graphEmbedding (dieCdf p) (p₀.2.1 i)) := by
    have hlt' : ENNReal.ofReal (V.toReal - ε / 2) <
        eVariationOn (Complex.graphEmbedding (dieCdf p)) (Set.Icc (0 : ℝ) 1) := hlt
    unfold eVariationOn at hlt'
    exact lt_iSup_iff.mp hlt'
  obtain ⟨⟨m, u, hu_mono, hu_mem⟩, hpart_gt⟩ := hex
  let S : (ℝ → ℝ) → ℝ := fun F ↦
    ∑ i ∈ Finset.range m, ‖Complex.graphEmbedding F (u (i + 1)) - Complex.graphEmbedding F (u i)‖
  have hpart_real : V.toReal - ε / 2 < S (dieCdf p) := by
    have hsum_eq : ∑ i ∈ Finset.range m,
        edist (Complex.graphEmbedding (dieCdf p) (u (i + 1)))
          (Complex.graphEmbedding (dieCdf p) (u i)) =
        ENNReal.ofReal (S (dieCdf p)) := by
      simp only [S, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [edist_dist, dist_eq_norm]
    rw [hsum_eq] at hpart_gt
    by_contra hle
    push Not at hle
    exact (ENNReal.ofReal_le_ofReal hle).not_gt hpart_gt
  have hpt : ∀ x : I, Tendsto (fun n ↦ dieIter hq p n x) atTop (𝓝 (dieCdf p x)) := fun x ↦ by
    have hcont_ev : Continuous (fun f : C(I, ℝ) ↦ f x) := continuous_eval_const x
    simpa [Function.comp_def, dieCdfUnit_apply] using (hcont_ev.tendsto (dieCdfUnit hq p hp)).comp
      (theorem_uniformcomp_tendsto hq p hp)
  have hS_tend : Tendsto (fun n ↦ S (unitExtend (dieIter hq p n))) atTop (𝓝 (S (dieCdf p))) := by
    have hterm : ∀ i ∈ Finset.range m, Tendsto (fun n ↦
        ‖Complex.graphEmbedding (unitExtend (dieIter hq p n)) (u (i + 1)) -
          Complex.graphEmbedding (unitExtend (dieIter hq p n)) (u i)‖)
        atTop (𝓝 ‖Complex.graphEmbedding (dieCdf p) (u (i + 1)) -
          Complex.graphEmbedding (dieCdf p) (u i)‖) := fun i _ ↦ by
      let a : I := ⟨u i, hu_mem i⟩
      let b : I := ⟨u (i + 1), hu_mem (i + 1)⟩
      have hlim_a : Tendsto (fun n ↦ unitExtend (dieIter hq p n) (u i)) atTop
          (𝓝 (dieCdf p (u i))) :=
        (hpt a).congr fun n ↦ (unitExtend_coe (dieIter hq p n) a).symm
      have hlim_b : Tendsto (fun n ↦ unitExtend (dieIter hq p n) (u (i + 1))) atTop
          (𝓝 (dieCdf p (u (i + 1)))) :=
        (hpt b).congr fun n ↦ (unitExtend_coe (dieIter hq p n) b).symm
      have hlim_sub : Tendsto (fun n ↦
          Complex.graphEmbedding (unitExtend (dieIter hq p n)) (u (i + 1)) -
            Complex.graphEmbedding (unitExtend (dieIter hq p n)) (u i)) atTop
          (𝓝 (Complex.graphEmbedding (dieCdf p) (u (i + 1)) -
            Complex.graphEmbedding (dieCdf p) (u i))) := by
        have ha_c : Tendsto (fun n ↦ Complex.graphEmbedding (unitExtend (dieIter hq p n)) (u i))
            atTop (𝓝 (Complex.graphEmbedding (dieCdf p) (u i))) := by
          simp only [Complex.graphEmbedding_apply]
          exact tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto _).comp hlim_a |>.mul
            tendsto_const_nhds)
        have hb_c : Tendsto (fun n ↦
            Complex.graphEmbedding (unitExtend (dieIter hq p n)) (u (i + 1)))
            atTop (𝓝 (Complex.graphEmbedding (dieCdf p) (u (i + 1)))) := by
          simp only [Complex.graphEmbedding_apply]
          exact tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto _).comp hlim_b |>.mul
            tendsto_const_nhds)
        exact hb_c.sub ha_c
      exact hlim_sub.norm
    have hsum_tend : ∀ s : Finset ℕ, (∀ i ∈ s, Tendsto (fun n ↦
        ‖Complex.graphEmbedding (unitExtend (dieIter hq p n)) (u (i + 1)) -
          Complex.graphEmbedding (unitExtend (dieIter hq p n)) (u i)‖)
        atTop (𝓝 ‖Complex.graphEmbedding (dieCdf p) (u (i + 1)) -
          Complex.graphEmbedding (dieCdf p) (u i)‖)) →
        Tendsto (fun n ↦ ∑ i ∈ s,
          ‖Complex.graphEmbedding (unitExtend (dieIter hq p n)) (u (i + 1)) -
            Complex.graphEmbedding (unitExtend (dieIter hq p n)) (u i)‖)
        atTop (𝓝 (∑ i ∈ s, ‖Complex.graphEmbedding (dieCdf p) (u (i + 1)) -
          Complex.graphEmbedding (dieCdf p) (u i)‖)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro h
        simpa [Finset.sum_insert ha] using (h a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    exact hsum_tend (Finset.range m) hterm
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hS_tend) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hS_le : S (unitExtend (dieIter hq p n)) ≤ dieArclengthSum p n := by
    have hpoly : ENNReal.ofReal (S (unitExtend (dieIter hq p n))) ≤
        eVariationOn (Complex.graphEmbedding (unitExtend (dieIter hq p n)))
          (Set.Icc (0 : ℝ) 1) := by
      have hsum_eq : ENNReal.ofReal (S (unitExtend (dieIter hq p n))) =
          ∑ i ∈ Finset.range m,
            edist (Complex.graphEmbedding (unitExtend (dieIter hq p n)) (u (i + 1)))
              (Complex.graphEmbedding (unitExtend (dieIter hq p n)) (u i)) := by
        simp only [S, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [edist_dist, dist_eq_norm]
      rw [hsum_eq]
      exact eVariationOn.sum_le_of_monotoneOn_Iic (hu_mono.monotoneOn _) (fun i _ ↦ hu_mem i)
    have hfin_n : eVariationOn (Complex.graphEmbedding (unitExtend (dieIter hq p n)))
        (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
      have hle_top := theorem_arclength hq p n
      by_contra htop
      rw [htop, ENNReal.toReal_top] at hle_top
      have hpos_sum : 0 < dieArclengthSum p n := by
        have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
        have : NeZero q := ⟨by omega⟩
        let v0 : Fin n → Fin q := fun _ ↦ 0
        have hterm : 0 < Real.sqrt ((1 / (q : ℝ) ^ n) ^ 2 + (tupleProd p v0) ^ 2) :=
          Real.sqrt_pos.mpr (by positivity)
        calc 0 < Real.sqrt ((1 / (q : ℝ) ^ n) ^ 2 + (tupleProd p v0) ^ 2) := hterm
          _ ≤ dieArclengthSum p n :=
              Finset.single_le_sum (f := fun v ↦
                Real.sqrt ((1 / (q : ℝ) ^ n) ^ 2 + (tupleProd p v) ^ 2))
                (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ v0)
      linarith
    rw [← theorem_arclength hq p n]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin_n).mp hpoly
  have hupper : dieArclengthSum p n ≤ V.toReal := dieArclengthSum_le_arclength_dieCdf hq p hp n
  have hdist := hN n hn
  rw [Real.dist_eq, abs_lt] at hdist
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- For a fair `q`-sided die (`p j = 1 / q` for all `j`), every finite-roll arclength sum equals
`√2` identically. -/
theorem dieArclengthSum_fair {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    (hfair : ∀ j : Fin q, (p j).toReal = 1 / (q : ℝ)) (n : ℕ) :
    dieArclengthSum p n = Real.sqrt 2 := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos hqR n
  have hprod : ∀ v : Fin n → Fin q, tupleProd p v = 1 / (q : ℝ) ^ n := fun v ↦ by
    rw [tupleProd_def]
    simp_rw [hfair]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow]
  rw [dieArclengthSum_def]
  simp_rw [hprod]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  have hsq : (1 / (q : ℝ) ^ n) ^ 2 + (1 / (q : ℝ) ^ n) ^ 2 = 2 * (1 / (q : ℝ) ^ n) ^ 2 := by ring
  rw [hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  field_simp [hqn_pos.ne']

/-- The finite-roll arclength sums of a fair `q`-sided die converge to `√2`. -/
theorem tendsto_arclength_fair {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    (hfair : ∀ j : Fin q, (p j).toReal = 1 / (q : ℝ)) :
    Tendsto (dieArclengthSum p) atTop (𝓝 (Real.sqrt 2)) :=
  tendsto_const_nhds.congr fun n ↦ (dieArclengthSum_fair hq p hfair n).symm

/-- For any unfair `q`-sided die (`1 < q`) satisfying `HasSubunitWeights p`, the graph arclength of
`dieCdf p` on `[0, 1]` equals `2` and the finite-roll arclength sums converge to `2`. -/
theorem corr_unfairarc {q : ℕ} [NeZero q] (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) (hunfair : IsUnfairDie p) :
    (eVariationOn (Complex.graphEmbedding (dieCdf p)) (Set.Icc (0 : ℝ) 1)).toReal = 2 ∧
      Tendsto (fun n ↦ ∑ i : Fin (q ^ n),
          Real.sqrt ((1 / (q : ℝ) ^ n) ^ 2 +
            (tupleProd p ((Fin.radixBlockEquiv q n).symm i)) ^ 2))
        atTop (𝓝 2) := by
  have harc : (eVariationOn (Complex.graphEmbedding (dieCdf p)) (Set.Icc (0 : ℝ) 1)).toReal = 2 :=
    prop_arclengthbounds_unfair hq p hp hunfair
  refine ⟨harc, ?_⟩
  have hlim := tendsto_dieArclengthSum hq p hp
  rw [harc] at hlim
  simpa only [← dieArclengthSum_eq_fin] using hlim

/-- Tree-path average reformulation: for any unfair `q`-sided die (`1 < q`) satisfying
`HasSubunitWeights p`, the average of `√(1 + (q ^ n * tupleProd p v_i) ^ 2)` over all `q ^ n`
tuples tends to `2`. -/
theorem corr_unfairarc_average {q : ℕ} [NeZero q] (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) (hunfair : IsUnfairDie p) :
    Tendsto (fun n ↦ (1 / (q : ℝ) ^ n) * ∑ i : Fin (q ^ n),
        Real.sqrt (1 + ((q : ℝ) ^ n * tupleProd p ((Fin.radixBlockEquiv q n).symm i)) ^ 2))
      atTop (𝓝 2) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  refine (corr_unfairarc hq p hp hunfair).2.congr fun n ↦ ?_
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos hqR n
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set a : ℝ := tupleProd p ((Fin.radixBlockEquiv q n).symm i)
  have hinside : (1 / (q : ℝ) ^ n) ^ 2 + a ^ 2 =
      (1 / (q : ℝ) ^ n) ^ 2 * (1 + ((q : ℝ) ^ n * a) ^ 2) := by
    field_simp [hqn_pos.ne']
  rw [hinside, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

end ArclengthLimit

/-! ### Cantor Function Arclength and Joint Non-Vacuity Witness -/

section CantorArclengthRemark

/-- The Cantor function `TauCeti.cantorFunction` has graph arclength `2` on `[0, 1]`. -/
theorem cantor_arclength_eq_two :
    (eVariationOn (Complex.graphEmbedding TauCeti.cantorFunction) (Set.Icc (0 : ℝ) 1)).toReal =
      2 := by
  rw [← dieCdf_cantorPMF_eq_cantorFunction]
  exact prop_arclengthbounds_unfair (by norm_num : 1 < 3) cantorPMF
    hasSubunitWeights_cantorPMF isUnfairDie_cantorPMF

/-- Direct closed-form evaluation of the rank-`n` arclength sum for the Cantor die `cantorPMF`:
`dieArclengthSum cantorPMF n = √((2 / 3) ^ (2 * n) + 1) + 1 - (2 / 3) ^ n`. -/
theorem cantor_arclength_sum_formula (n : ℕ) :
    dieArclengthSum cantorPMF n =
      Real.sqrt (((2 : ℝ) / 3) ^ (2 * n) + 1) + 1 - ((2 : ℝ) / 3) ^ n := by
  let S : Finset (Fin n → Fin 3) := Finset.univ.filter fun v ↦ ∀ i : Fin n, v i ≠ 1
  have hprod_mem : ∀ v ∈ S, tupleProd cantorPMF v = (1 / 2 : ℝ) ^ n := fun v hv ↦ by
    have hv' : ∀ i : Fin n, v i ≠ 1 := (Finset.mem_filter.mp hv).2
    rw [tupleProd_def]
    have hfac : ∀ i : Fin n, (cantorPMF (v i)).toReal = 1 / 2 := fun i ↦ by
      have hne := hv' i
      match hvi : v i with
      | ⟨0, _⟩ => exact toReal_cantorPMF_zero
      | ⟨1, _⟩ => exact absurd hvi hne
      | ⟨2, _⟩ => exact toReal_cantorPMF_two
    simp_rw [hfac]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod_not : ∀ v ∉ S, tupleProd cantorPMF v = 0 := fun v hv ↦ by
    have hmem : ¬ ∀ i : Fin n, v i ≠ 1 := by
      intro hall
      exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hall⟩)
    push Not at hmem
    obtain ⟨i, hi⟩ := hmem
    rw [tupleProd_def]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [hi, toReal_cantorPMF_one]
  have hcard_S : S.card = 2 ^ n := by
    have hbij : S.card = (Finset.univ : Finset (Fin n → Bool)).card := by
      refine Finset.card_bij (fun (v : Fin n → Fin 3) _ (i : Fin n) ↦ decide (v i = 2))
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro v₁ hv₁ v₂ hv₂ heq
        have hv₁' := (Finset.mem_filter.mp hv₁).2
        have hv₂' := (Finset.mem_filter.mp hv₂).2
        funext i
        have hi := congrFun heq i
        have h1 := hv₁' i
        have h2 := hv₂' i
        rcases hvi1 : v₁ i with ⟨a, ha⟩
        rcases hvi2 : v₂ i with ⟨b, hb⟩
        rw [hvi1, hvi2] at hi
        rw [hvi1] at h1
        rw [hvi2] at h2
        apply Fin.ext
        dsimp only
        interval_cases a <;> interval_cases b <;> simp_all
      · intro b _
        refine ⟨fun i ↦ cond (b i) (2 : Fin 3) 0, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
          dsimp only
          cases b i <;> decide
        · funext i
          by_cases h : b i <;> simp [h]
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hcard_compl : (Finset.univ.filter fun v : Fin n → Fin 3 ↦ ¬ ∀ i, v i ≠ 1).card =
      3 ^ n - 2 ^ n := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n → Fin 3)))
      (p := fun v ↦ ∀ i : Fin n, v i ≠ 1)
    have huniv : (Finset.univ : Finset (Fin n → Fin 3)).card = 3 ^ n := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    change S.card + (Finset.univ.filter fun v : Fin n → Fin 3 ↦ ¬ ∀ i, v i ≠ 1).card = _ at hsum
    omega
  rw [dieArclengthSum_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : Fin n → Fin 3 ↦ ∀ i : Fin n, v i ≠ 1)]
  have hsum1 : ∑ v ∈ S, Real.sqrt ((1 / (3 : ℝ) ^ n) ^ 2 + (tupleProd cantorPMF v) ^ 2) =
      Real.sqrt (((2 : ℝ) / 3) ^ (2 * n) + 1) := by
    calc ∑ v ∈ S, Real.sqrt ((1 / (3 : ℝ) ^ n) ^ 2 + (tupleProd cantorPMF v) ^ 2)
        = ∑ _v ∈ S, Real.sqrt ((1 / (3 : ℝ) ^ n) ^ 2 + ((1 / 2 : ℝ) ^ n) ^ 2) :=
          Finset.sum_congr rfl fun v hv ↦ by rw [hprod_mem v hv]
      _ = (2 : ℝ) ^ n * Real.sqrt ((1 / (3 : ℝ) ^ n) ^ 2 + ((1 / 2 : ℝ) ^ n) ^ 2) := by
          rw [Finset.sum_const, hcard_S, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ = Real.sqrt (((2 : ℝ) ^ n) ^ 2 * ((1 / (3 : ℝ) ^ n) ^ 2 + ((1 / 2 : ℝ) ^ n) ^ 2)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (((2 : ℝ) / 3) ^ (2 * n) + 1) := by
          congr 1
          have h23 : ((2 : ℝ) ^ n) ^ 2 * (1 / (3 : ℝ) ^ n) ^ 2 = ((2 : ℝ) / 3) ^ (2 * n) := by
            rw [div_pow, mul_comm 2 n, pow_mul, div_pow]
            field_simp
          have h22 : ((2 : ℝ) ^ n) ^ 2 * ((1 / 2 : ℝ) ^ n) ^ 2 = 1 := by
            rw [one_div_pow]
            field_simp
          rw [mul_add, h23, h22]
  have hsum2 : ∑ v ∈ Finset.univ.filter (fun v : Fin n → Fin 3 ↦ ¬ ∀ i : Fin n, v i ≠ 1),
      Real.sqrt ((1 / (3 : ℝ) ^ n) ^ 2 + (tupleProd cantorPMF v) ^ 2) =
      1 - ((2 : ℝ) / 3) ^ n := by
    calc ∑ v ∈ Finset.univ.filter (fun v : Fin n → Fin 3 ↦ ¬ ∀ i : Fin n, v i ≠ 1),
          Real.sqrt ((1 / (3 : ℝ) ^ n) ^ 2 + (tupleProd cantorPMF v) ^ 2)
        = ∑ _v ∈ Finset.univ.filter (fun v : Fin n → Fin 3 ↦ ¬ ∀ i : Fin n, v i ≠ 1),
            (1 / (3 : ℝ) ^ n) := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hnot : v ∉ S := fun hS ↦ (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hS).2
          rw [hprod_not v hnot, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by positivity)]
      _ = ((3 ^ n - 2 ^ n : ℕ) : ℝ) * (1 / (3 : ℝ) ^ n) := by
          rw [Finset.sum_const, hcard_compl, nsmul_eq_mul]
      _ = 1 - ((2 : ℝ) / 3) ^ n := by
          have hle : 2 ^ n ≤ 3 ^ n := Nat.pow_le_pow_left (by norm_num) n
          rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
            div_pow]
          field_simp
  change (∑ v ∈ S, Real.sqrt ((1 / (3 : ℝ) ^ n) ^ 2 + (tupleProd cantorPMF v) ^ 2)) +
      (∑ v ∈ Finset.univ.filter (fun v : Fin n → Fin 3 ↦ ¬ ∀ i : Fin n, v i ≠ 1),
        Real.sqrt ((1 / (3 : ℝ) ^ n) ^ 2 + (tupleProd cantorPMF v) ^ 2)) = _
  rw [hsum1, hsum2]
  ring

/-- Direct limit computation showing that `dieArclengthSum cantorPMF` converges to `2`. -/
theorem cantor_arclength_limit_direct :
    Tendsto (dieArclengthSum cantorPMF) atTop (𝓝 2) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((2 : ℝ) / 3) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 : Tendsto (fun n : ℕ ↦ ((2 : ℝ) / 3) ^ (2 * n)) atTop (𝓝 0) := by
    have h49 : Tendsto (fun n : ℕ ↦ ((4 : ℝ) / 9) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine h49.congr fun n ↦ ?_
    rw [pow_mul]
    norm_num
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (((2 : ℝ) / 3) ^ (2 * n) + 1)) atTop (𝓝 1) := by
    have hadd : Tendsto (fun n : ℕ ↦ ((2 : ℝ) / 3) ^ (2 * n) + 1) atTop (𝓝 1) := by
      simpa using h2.add tendsto_const_nhds
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hadd
  have hall := (hsqrt.add (tendsto_const_nhds (x := (1 : ℝ)))).sub h1
  norm_num at hall
  exact hall.congr fun n ↦ (cantor_arclength_sum_formula n).symm

/-- Joint non-vacuity witness for the single-die, two-dice, contraction, and arclength theorems:
two distinct strictly-positive unfair `3`-sided dice `p = (1/2, 1/3, 1/6)` and
`p' = (1/6, 1/3, 1/2)` jointly satisfy all standing and local hypotheses together with their
conclusions on the canonical independent coordinate space. -/
theorem nonvacuous_unfair_die_witness :
    ∃ (p p' : PMF (Fin 3)) (x : ℕ → (ℕ → Fin 3) → Fin 3),
      HasSubunitWeights p ∧ HasSubunitWeights p' ∧ pMax p < 1 ∧
      IsUnfairDie p ∧ IsUnfairDie p' ∧
      (∀ j : Fin 3, 0 < (p j).toReal) ∧ (∀ j : Fin 3, 0 < (p' j).toReal) ∧
      (∃ t : Fin 3, (p t).toReal ≠ (p' t).toReal) ∧
      (∀ i, Measurable (x i)) ∧
      iIndepFun x (dieSpaceMeasure p) ∧
      (∀ i, (dieSpaceMeasure p).map (x i) = p.toMeasure) ∧
      Continuous (dieCdf p) ∧ StrictMonoOn (dieCdf p) (Set.Icc 0 1) ∧
      dieMeasure p ⟂ₘ volume ∧ dieMeasure p ⟂ₘ dieMeasure p' ∧
      (eVariationOn (Complex.graphEmbedding (dieCdf p)) (Set.Icc (0 : ℝ) 1)).toReal = 2 := by
  let w : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
  let w' : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]
  let p : PMF (Fin 3) := pmfOfWeights w (fun j ↦ by fin_cases j <;> norm_num [w])
    (by simp [Fin.sum_univ_three, w]; norm_num)
  let p' : PMF (Fin 3) := pmfOfWeights w' (fun j ↦ by fin_cases j <;> norm_num [w'])
    (by simp [Fin.sum_univ_three, w']; norm_num)
  let x : ℕ → (ℕ → Fin 3) → Fin 3 := fun i ω ↦ ω i
  have hq : 1 < 3 := by norm_num
  have hp_val : ∀ j : Fin 3, (p j).toReal = w j := toReal_pmfOfWeights _ _ _
  have hp'_val : ∀ j : Fin 3, (p' j).toReal = w' j := toReal_pmfOfWeights _ _ _
  have hp_sub : HasSubunitWeights p :=
    (hasSubunitWeights_iff p).mpr fun j ↦ by rw [hp_val j]; fin_cases j <;> norm_num [w]
  have hp'_sub : HasSubunitWeights p' :=
    (hasSubunitWeights_iff p').mpr fun j ↦ by rw [hp'_val j]; fin_cases j <;> norm_num [w']
  have hp_pos : ∀ j : Fin 3, 0 < (p j).toReal := fun j ↦ by
    rw [hp_val j]; fin_cases j <;> norm_num [w]
  have hp'_pos : ∀ j : Fin 3, 0 < (p' j).toReal := fun j ↦ by
    rw [hp'_val j]; fin_cases j <;> norm_num [w']
  have hp_unf : IsUnfairDie p :=
    (isUnfairDie_iff p).mpr ⟨0, by rw [hp_val 0]; norm_num [w]⟩
  have hp'_unf : IsUnfairDie p' :=
    (isUnfairDie_iff p').mpr ⟨0, by rw [hp'_val 0]; norm_num [w']⟩
  have hdiff : ∃ t : Fin 3, (p t).toReal ≠ (p' t).toReal :=
    ⟨0, by rw [hp_val 0, hp'_val 0]; norm_num [w, w']⟩
  have hx_meas : ∀ i : ℕ, Measurable (x i) := fun i ↦ measurable_pi_apply i
  have hx_map : ∀ i : ℕ, (dieSpaceMeasure p).map (x i) = p.toMeasure := fun i ↦ by
    rw [dieSpaceMeasure_def]
    exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ p.toMeasure) i
  have hx_indep : iIndepFun x (dieSpaceMeasure p) := by
    have hlaw : ∀ i, HasLaw (x i) p.toMeasure (dieSpaceMeasure p) :=
      fun i ↦ ⟨(hx_meas i).aemeasurable, hx_map i⟩
    exact (iIndepFun_iff_hasLaw_Pi_infinitePi hlaw aemeasurable_id).mpr
      ⟨aemeasurable_id, by
        change Measure.map id (dieSpaceMeasure p) = _
        rw [Measure.map_id, dieSpaceMeasure_def]⟩
  exact ⟨p, p', x, hp_sub, hp'_sub, (pMax_lt_one_iff p).mpr hp_sub, hp_unf, hp'_unf,
    hp_pos, hp'_pos, hdiff, hx_meas, hx_indep, hx_map,
    continuous_dieCdf hq p hp_sub, (strictMonoOn_dieCdf_Icc_iff hq p hp_sub).mpr hp_pos,
    (maintheorem2_singular hq p hp_unf).2.1, maintheorem3 hq p p' hdiff,
    prop_arclengthbounds_unfair hq p hp_sub hp_unf⟩

end CantorArclengthRemark

end Papers.arxiv_2309_07366
