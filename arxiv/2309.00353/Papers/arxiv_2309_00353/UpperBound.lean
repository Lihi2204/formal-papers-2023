module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Bixuan Li, Nikita Shulga,
   "Metrical properties of the product of partial quotients with geometric mean in continued
   fractions", arXiv:2309.00353, https://arxiv.org/abs/2309.00353. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00353.PressureThreshold
public import PaperLib.Algebra.ContinuedFractions.LuczakWeighted
public import PaperLib.Dynamics.IntervalMap.AffineCantorSet

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Upper Bound for the Hausdorff Dimension of `constBaseSet` (`E_B`)

Formalizes Section 5 of `arXiv:2309.00353` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Bounded-product reciprocal power sum (`sum_inv_rpow_strictBoundedProd_le`)**: specialization
   of the Łuczak–Huang–Wu–Xu bound for `0 < s < 1` and `Real.exp 1 ≤ φ n`.
2. **Irrationality, tail-cylinder diameters, and cover decomposition**: irrationality of every point
   in `constBaseSet d t B`, `ediam_cylinderTailUnion_le`, and the `(n, k, w)` cover of
   `constBaseSet d t B` by `cylinderTailUnion`.
3. **Cylinder denominator sums and level-`n` cover bounds (`prefixProdDenomSum`)**: normalization
   `1 ≤ prefixProdDenomSum m s` for `s ≤ 1`, finiteness for `1 / 2 < s`, predecessor shift
   comparisons, and `s`-cover sum bounds for `F_{n, k}` and `E_n`.
4. **Dimensional thresholds and main upper bound**: equality `s_0 = s_0' = s_B`
   (`upperLimCritDim_eq_upperSeriesCritDim`, `upperLimCritDim_eq_critDim`) and
   `dimH (constBaseSet d t B) ≤ ENNReal.ofReal (critDim (Ici 1) B)` for all `1 ≤ d` and `1 ≤ B`.
-/

public section

namespace Papers.arxiv_2309_00353

open Filter Function GenContFract MeasureTheory Set
open scoped ENNReal Topology

/-! ### Bounded-Product Reciprocal Power Sum -/

/-- Bounded-product reciprocal power sum (`0 < s < 1`, `1 ≤ k`, `Real.exp 1 ≤ φ n`). -/
theorem sum_inv_rpow_strictBoundedProd_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {φ : ℕ → ℝ} {n k : ℕ} (hk : 1 ≤ k) (hφ : Real.exp 1 ≤ φ n)
    (S : Finset (Fin k → ℕ)) (hS : ∀ a ∈ S, (∀ i, 1 ≤ a i) ∧ ∏ i, (a i : ℝ) < φ n) :
    ∑ a ∈ S, (∏ i : Fin k, (a i : ℝ)) ^ (-s) ≤
      (1 / (1 - s)) * 2 ^ (k - 1) * (φ n) ^ (1 - s) * (Real.log (φ n)) ^ (k - 1) := by
  have h1φ : 1 ≤ φ n := (Real.one_lt_exp_iff.mpr one_pos).le.trans hφ
  have hlog1 : 1 ≤ Real.log (φ n) := by simpa using Real.log_le_log (Real.exp_pos 1) hφ
  have hbase := Nat.sum_inv_rpow_le_of_forall_mem_strictBoundedProdTuples hs0 hs1 h1φ hk S hS
  have hpow : (1 + Real.log (φ n)) ^ (k - 1) ≤ (2 * Real.log (φ n)) ^ (k - 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) (k - 1)
  have hcoef : 0 ≤ (1 / (1 - s)) * (φ n) ^ (1 - s) :=
    mul_nonneg (one_div_nonneg.mpr (sub_nonneg.mpr hs1.le)) (Real.rpow_nonneg (by linarith) _)
  exact (hbase.trans (mul_le_mul_of_nonneg_left hpow hcoef)).trans_eq (by rw [mul_pow]; ring)

/-! ### Irrationality, Tail-Cylinder Diameter, and Covering Decomposition -/

private lemma wordSeq_of_mem {m : ℕ} (w : Fin m → ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    wordSeq w j = w ⟨j - 1, by omega⟩ := by
  rw [wordSeq_def]; split_ifs with h; exacts [rfl, absurd ⟨hj1, hjm⟩ h]

private lemma iterate_gaussMap_eq_zero_of_eq_zero {x : ℝ} {r : ℕ} (hr : gaussMap^[r] x = 0) :
    ∀ k : ℕ, gaussMap^[r + k] x = 0
  | 0 => by simpa using hr
  | k + 1 => by
    rw [show r + (k + 1) = (r + k) + 1 by ring, Function.iterate_succ_apply',
      iterate_gaussMap_eq_zero_of_eq_zero hr k, gaussMap_eq_fract_inv]
    norm_num

/-- Every partial quotient `cfDigit x m` (`1 ≤ m`) of `x ∈ constBaseSet d t B` (`1 ≤ d`, `1 ≤ B`)
is at least `1`. -/
theorem one_le_cfDigit_of_mem_constBaseSet {d t : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : 1 ≤ B)
    {x : ℝ} (hx : x ∈ constBaseSet d t B) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ cfDigit x m := by
  rw [mem_constBaseSet_iff] at hx
  by_contra hlt
  have h0 : cfDigit x m = 0 := by omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hr0 : gaussMap^[r] x = 0 := le_antisymm
    (not_lt.mp (mt (one_le_cfDigit_succ_iff hx.1 r).mpr (by omega)))
    (iterate_gaussMap_mem_Ico hx.1 r).1
  obtain ⟨n, hprod, hn_ge⟩ := (hx.2.and_eventually (eventually_ge_atTop (max (r + 1) 1))).exists
  have hr1 : r + 1 ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn_ge
  have hn_dn : n ≤ d * n := Nat.le_mul_of_pos_left n hd
  have hfn_ge : r + 1 ≤ linearGap d t n := by rw [linearGap_apply]; omega
  have hdig0 : cfDigit x (linearGap d t n) = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hfn_ge
    rw [show linearGap d t n = (r + k) + 1 by omega]
    by_contra hpos
    have hgt := (one_le_cfDigit_succ_iff hx.1 (r + k)).mp (Nat.pos_of_ne_zero hpos)
    rw [iterate_gaussMap_eq_zero_of_eq_zero hr0 k] at hgt
    exact lt_irrefl 0 hgt
  have hprod0 : ∏ i ∈ Finset.Icc 1 n, (cfDigit x (i * linearGap d t n) : ℝ) = 0 :=
    Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩) (by rw [one_mul, hdig0, Nat.cast_zero])
  linarith [one_le_pow₀ hB (n := d * n ^ 2)]

/-- Every point of `constBaseSet d t B` (`1 ≤ d`, `1 ≤ B`) is irrational. -/
theorem irrational_of_mem_constBaseSet {d t : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : 1 ≤ B)
    {x : ℝ} (hx : x ∈ constBaseSet d t B) : Irrational x :=
  (irrational_iff_forall_one_le_cfDigit (constBaseSet_subset_Ico d t B hx)).mpr fun _ hm ↦
    one_le_cfDigit_of_mem_constBaseSet hd hB hx hm

/-- Exact extended diameter of `cylinderTailUnion a m M₀`. -/
theorem ediam_cylinderTailUnion {a : ℕ → ℕ} {m M₀ : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ a j) (hM : 1 ≤ M₀) :
    Metric.ediam (cylinderTailUnion a m M₀) = ENNReal.ofReal
      (1 / ((cfDenSeq a m : ℝ) * ((M₀ : ℝ) * (cfDenSeq a m : ℝ) + (cfDenPrev a m : ℝ)))) := by
  have hMpos : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM
  have hq : (0 : ℝ) < cfDenSeq a m := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hqp : (0 : ℝ) ≤ cfDenPrev a m := Nat.cast_nonneg _
  have hgap : (1 / (M₀ : ℝ)) /
      (((cfDenSeq a m : ℝ) + (1 / (M₀ : ℝ)) * (cfDenPrev a m : ℝ)) * (cfDenSeq a m : ℝ)) =
      1 / ((cfDenSeq a m : ℝ) * ((M₀ : ℝ) * (cfDenSeq a m : ℝ) + (cfDenPrev a m : ℝ))) := by
    field_simp [hMpos.ne', hq.ne',
      (by nlinarith : (M₀ : ℝ) * cfDenSeq a m + cfDenPrev a m ≠ 0),
      (by positivity : (cfDenSeq a m : ℝ) + 1 / (M₀ : ℝ) * cfDenPrev a m ≠ 0)]
  have hsub := cylinderParamEval_sub ha le_rfl (by positivity : (0 : ℝ) ≤ 1 / (M₀ : ℝ))
  rw [sub_zero, zero_mul, add_zero] at hsub
  rcases Nat.even_or_odd m with he | ho
  · rw [cylinderTailUnion_of_even ha he hM, Real.ediam_Ioc,
      show cylinderParamEval a m (1 / (M₀ : ℝ)) - cylinderParamEval a m 0 = _ from by
        rw [hsub, he.neg_one_pow, one_mul], hgap]
  · rw [cylinderTailUnion_of_odd ha ho hM, Real.ediam_Ico]
    rw [ho.neg_one_pow, neg_one_mul] at hsub
    rw [show cylinderParamEval a m 0 - cylinderParamEval a m (1 / (M₀ : ℝ)) =
      -(cylinderParamEval a m (1 / (M₀ : ℝ)) - cylinderParamEval a m 0) by ring,
      hsub, neg_div, neg_neg, hgap]

/-- Upper bound on the extended diameter of `cylinderTailUnion a m M₀`. -/
theorem ediam_cylinderTailUnion_le {a : ℕ → ℕ} {m M₀ : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ a j) (hM : 1 ≤ M₀) :
    Metric.ediam (cylinderTailUnion a m M₀) ≤
      ENNReal.ofReal (1 / ((M₀ : ℝ) * (cfDenSeq a m : ℝ) ^ 2)) := by
  rw [ediam_cylinderTailUnion ha hM]
  have hMpos : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM
  have hq : (0 : ℝ) < cfDenSeq a m := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hqp : (0 : ℝ) ≤ cfDenPrev a m := Nat.cast_nonneg _
  exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) (by nlinarith))

/-- Product of the `k - 1` large-slot partial quotients in a prefix word of length
`k * f(n) - 1`. -/
def blockPrefixProd (d t n k : ℕ)
    (w : Fin (k * linearGap d t n - 1) → Ici (1 : ℕ)) : ℝ :=
  ∏ i ∈ Finset.Icc 1 (k - 1), (wordSeq (fun j ↦ (w j).1) (i * linearGap d t n) : ℝ)

theorem blockPrefixProd_def (d t n k : ℕ)
    (w : Fin (k * linearGap d t n - 1) → Ici (1 : ℕ)) :
    blockPrefixProd d t n k w =
      ∏ i ∈ Finset.Icc 1 (k - 1), (wordSeq (fun j ↦ (w j).1) (i * linearGap d t n) : ℝ) := by
  rfl

/-- Lower bound `1 ≤ blockPrefixProd d t n k w`. -/
theorem one_le_blockPrefixProd (d t n k : ℕ)
    (w : Fin (k * linearGap d t n - 1) → Ici (1 : ℕ)) :
    1 ≤ blockPrefixProd d t n k w := by
  rw [blockPrefixProd_def]
  exact_mod_cast Finset.one_le_prod fun i _ ↦
    one_le_wordSeq (fun j ↦ (w j).2) (i * linearGap d t n)

/-- Positivity `0 < blockPrefixProd d t n k w`. -/
theorem blockPrefixProd_pos (d t n k : ℕ)
    (w : Fin (k * linearGap d t n - 1) → Ici (1 : ℕ)) :
    0 < blockPrefixProd d t n k w :=
  lt_of_lt_of_le zero_lt_one (one_le_blockPrefixProd d t n k w)

/-- Covering decomposition of `constBaseSet d t B` into `cylinderTailUnion` tiles for `1 ≤ d`,
`1 < B`, and any threshold `N : ℕ`. -/
theorem constBaseSet_subset_iUnion_cylinderTailUnion {d : ℕ} (hd : 1 ≤ d) (t : ℕ)
    {B : ℝ} (hB : 1 < B) (N : ℕ) :
    constBaseSet d t B ⊆
      ⋃ (n : ℕ) (_ : N ≤ n) (k ∈ Finset.Icc 1 n)
        (w : {w : Fin (k * linearGap d t n - 1) → Ici (1 : ℕ) //
          blockPrefixProd d t n k w < B ^ (d * n ^ 2)}),
        cylinderTailUnion (wordSeq fun j ↦ (w.1 j).1) (k * linearGap d t n - 1)
          (Nat.ceil (B ^ (d * n ^ 2) / blockPrefixProd d t n k w.1)) := by
  intro x hx; classical
  have hdig : ∀ m, 1 ≤ m → 1 ≤ cfDigit x m :=
    fun _ hm ↦ one_le_cfDigit_of_mem_constBaseSet hd hB.le hx hm
  rw [mem_constBaseSet_iff] at hx
  obtain ⟨n, hprod, hn_ge⟩ := (hx.2.and_eventually (eventually_ge_atTop (max N 1))).exists
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn_ge
  have hfn : 1 ≤ linearGap d t n := one_le_linearGap hd t hn1
  let P : ℕ → ℝ := fun r ↦ ∏ i ∈ Finset.Icc 1 r, (cfDigit x (i * linearGap d t n) : ℝ)
  have hex : ∃ r : ℕ, B ^ (d * n ^ 2) ≤ P r := ⟨n, hprod⟩
  let k : ℕ := Nat.find hex
  have hk_ge : B ^ (d * n ^ 2) ≤ P k := Nat.find_spec hex
  have hk_le : k ≤ n := Nat.find_min' hex hprod
  have hBpow_gt : 1 < B ^ (d * n ^ 2) :=
    one_lt_pow₀ hB (Nat.mul_pos hd (pow_pos hn1 2)).ne'
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by
    have : B ^ (d * n ^ 2) ≤ P 0 := h0 ▸ hk_ge; simp [P] at this; linarith
  have hk_pred_lt : P (k - 1) < B ^ (d * n ^ 2) :=
    lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hk1 zero_lt_one))
  let m : ℕ := k * linearGap d t n - 1
  have hm_succ : m + 1 = k * linearGap d t n := Nat.sub_add_cancel (Nat.mul_pos hk1 hfn)
  let w : Fin m → Ici (1 : ℕ) := fun j ↦ ⟨cfDigit x (j.1 + 1), hdig _ (Nat.succ_pos _)⟩
  have hword_eq : ∀ j, 1 ≤ j → j ≤ m → wordSeq (fun r ↦ (w r).1) j = cfDigit x j := by
    intro j hj1 hjm; rw [wordSeq_of_mem _ hj1 hjm]; simp [w, Nat.sub_add_cancel hj1]
  have hP_eq : blockPrefixProd d t n k w = P (k - 1) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have him : i * linearGap d t n ≤ m := by
      have h1 := Nat.mul_le_mul_right (linearGap d t n) hi.2
      have h2 : (k - 1) * linearGap d t n + linearGap d t n = k * linearGap d t n := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hk1]
      omega
    rw [hword_eq _ (Nat.mul_pos hi.1 hfn) him]
  have hPk_split : P k = P (k - 1) * (cfDigit x (k * linearGap d t n) : ℝ) := by
    dsimp [P]; rw [← Nat.sub_add_cancel hk1, Finset.prod_Icc_succ_top (by omega),
      Nat.sub_add_cancel hk1]
  have hM_le : Nat.ceil (B ^ (d * n ^ 2) / blockPrefixProd d t n k w) ≤
      cfDigit x (k * linearGap d t n) := by
    rw [Nat.ceil_le, hP_eq, div_le_iff₀ (hP_eq ▸ blockPrefixProd_pos d t n k w)]
    linarith [hk_ge, hPk_split]
  simp only [mem_iUnion, exists_prop]
  refine ⟨n, le_trans (le_max_left _ _) hn_ge, k, Finset.mem_Icc.mpr ⟨hk1, hk_le⟩,
    ⟨w, hP_eq.symm ▸ hk_pred_lt⟩, ?_⟩
  rw [cylinderTailUnion_def]; simp only [mem_iUnion, exists_prop]
  refine ⟨cfDigit x (k * linearGap d t n), hM_le,
    mem_cylinder_of_cfDigit_eq hx.1 (fun j _ _ ↦ ?_) (fun j hj1 _ ↦ ?_)⟩
  · by_cases hj_eq : j = m + 1
    · rw [hj_eq, Function.update_self]; exact hdig _ (by omega)
    · rw [Function.update_of_ne hj_eq]; exact one_le_wordSeq (fun r ↦ (w r).2) j
  · by_cases hj_eq : j = m + 1
    · rw [hj_eq, Function.update_self, hm_succ]
    · rw [Function.update_of_ne hj_eq, hword_eq j hj1 (by omega)]

/-! ### Cylinder Denominator Sums and Level-`n` Cover Bounds -/

private lemma cfDenSeq_wordSeq_cast {a b : ℕ} (h : a = b) (u : Fin a → ℕ) :
    cfDenSeq (wordSeq u) a =
      cfDenSeq (wordSeq fun i : Fin b ↦ u ((finCongr h).symm i)) b := by
  subst h; rfl

private lemma ennreal_le_tsum {α : Type*} (f : α → ℝ≥0∞) (a : α) : f a ≤ ∑' x, f x := by
  classical
  simpa using sum_le_tsum (f := f) {a}

/-- Level-`m` denominator power sum `∑_{w ∈ (Ici 1)^m} q_m(w)^{-2s}` in `ℝ≥0∞`. -/
noncomputable def prefixProdDenomSum (m : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ∑' w : Fin m → Ici (1 : ℕ),
    ENNReal.ofReal ((cfDenSeq (wordSeq fun i ↦ (w i).1) m : ℝ) ^ (-2 * s))

theorem prefixProdDenomSum_def (m : ℕ) (s : ℝ) :
    prefixProdDenomSum m s = ∑' w : Fin m → Ici (1 : ℕ),
      ENNReal.ofReal ((cfDenSeq (wordSeq fun i ↦ (w i).1) m : ℝ) ^ (-2 * s)) := by rfl

@[simp, grind =]
theorem prefixProdDenomSum_zero (s : ℝ) : prefixProdDenomSum 0 s = 1 := by
  rw [prefixProdDenomSum_def, tsum_fintype]; simp

/-- Exact identification `prefixProdDenomSum m s = levelCritSum 1 0 (Ici 1) 1 s m`. -/
theorem prefixProdDenomSum_eq_levelCritSum (m : ℕ) (s : ℝ) :
    prefixProdDenomSum m s = levelCritSum 1 0 (Ici 1) 1 s m := by
  have heq : linearGap 1 0 m = m := by simp [linearGap_apply]
  let eqv : (Fin (linearGap 1 0 m) → Ici (1 : ℕ)) ≃ (Fin m → Ici (1 : ℕ)) :=
    Equiv.piCongrLeft (fun _ ↦ Ici (1 : ℕ)) (finCongr heq)
  rw [prefixProdDenomSum_def, levelCritSum_def, ← eqv.tsum_eq]
  refine tsum_congr fun w ↦ ?_
  change ENNReal.ofReal ((cfDenSeq (wordSeq fun i : Fin m ↦
    (w ((finCongr heq).symm i)).1) m : ℝ) ^ (-2 * s)) = _
  rw [← cfDenSeq_wordSeq_cast heq (fun i ↦ (w i).1), Real.one_rpow, mul_one]

/-- Positivity `0 < prefixProdDenomSum m s` for all `m : ℕ` and `s : ℝ`. -/
theorem prefixProdDenomSum_pos (m : ℕ) (s : ℝ) : 0 < prefixProdDenomSum m s := by
  let w₀ : Fin m → Ici (1 : ℕ) := fun _ ↦ ⟨1, mem_Ici.mpr le_rfl⟩
  let f : (Fin m → Ici (1 : ℕ)) → ℝ≥0∞ :=
    fun w ↦ ENNReal.ofReal ((cfDenSeq (wordSeq fun i ↦ (w i).1) m : ℝ) ^ (-2 * s))
  have hpos : (0 : ℝ) < cfDenSeq (wordSeq fun i ↦ (w₀ i).1) m :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_wordSeq (fun k ↦ (w₀ k).2) j)
  rw [prefixProdDenomSum_def]
  exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hpos (-2 * s))).trans_le
    (ennreal_le_tsum f w₀)

/-- Antitonicity of `s ↦ prefixProdDenomSum m s` on `ℝ`. -/
theorem prefixProdDenomSum_anti (m : ℕ) : Antitone (prefixProdDenomSum m) := by
  intro s₁ s₂ hs
  rw [prefixProdDenomSum_def, prefixProdDenomSum_def]
  refine tsum_le_tsum fun w ↦ ENNReal.ofReal_le_ofReal ?_
  have hq : (1 : ℝ) ≤ cfDenSeq (wordSeq fun i ↦ (w i).1) m := by
    exact_mod_cast one_le_cfDenSeq fun j _ _ ↦ one_le_wordSeq (fun k ↦ (w k).2) j
  exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)

private lemma prefixProdDenomSum_eq_gaussContinuantSum (m : ℕ) (s : ℝ) :
    prefixProdDenomSum m s = gaussContinuantSum (Ici 1) s 0 m := by
  let eqv : (Fin m → Ici (1 : ℕ)) ≃ {u : Fin m → ℕ // ∀ i, u i ∈ Ici 1} :=
    ⟨fun w ↦ ⟨fun i ↦ (w i).1, fun i ↦ (w i).2⟩, fun u i ↦ ⟨u.1 i, u.2 i⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [prefixProdDenomSum_def, gaussContinuantSum_def, ← eqv.tsum_eq]
  refine tsum_congr fun w ↦ ?_
  simp only [mul_zero, Real.exp_zero, one_mul, eqv, Equiv.coe_fn_mk, ← wordSeq_eq_gaussWordSeq]
  congr 1
  have hq : (0 : ℝ) ≤ cfDenSeq (wordSeq fun i ↦ (w i).1) m := Nat.cast_nonneg _
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq]; congr 1; push_cast; ring

/-- Normalization `1 ≤ prefixProdDenomSum m s` for all `m : ℕ` and `s ≤ 1`. -/
theorem one_le_prefixProdDenomSum (m : ℕ) {s : ℝ} (hs : s ≤ 1) :
    1 ≤ prefixProdDenomSum m s := by
  let eqv : (Fin m → Ici (1 : ℕ)) ≃ {u : Fin m → ℕ // ∀ i, u i ∈ Ici 1} :=
    ⟨fun w ↦ ⟨fun i ↦ (w i).1, fun i ↦ (w i).2⟩, fun u i ↦ ⟨u.1 i, u.2 i⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← tsum_volume_cylinder_Ici_one m, ← eqv.tsum_eq, prefixProdDenomSum_def]
  refine tsum_le_tsum fun w ↦ ?_
  have ha : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ wordSeq (fun i ↦ (w i).1) j :=
    fun j _ _ ↦ one_le_wordSeq (fun k ↦ (w k).2) j
  dsimp only [eqv, Equiv.coe_fn_mk]
  rw [← wordSeq_eq_gaussWordSeq, volume_cylinder ha]
  refine ENNReal.ofReal_le_ofReal ?_
  set q : ℝ := (cfDenSeq (wordSeq fun i ↦ (w i).1) m : ℝ)
  set q' : ℝ := (cfDenPrev (wordSeq fun i ↦ (w i).1) m : ℝ)
  have hq : 1 ≤ q := by dsimp [q]; exact_mod_cast one_le_cfDenSeq ha
  have hqp : 0 ≤ q' := Nat.cast_nonneg _
  calc
    1 / (q * (q + q')) ≤ 1 / q ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
    _ = q ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by linarith),
          Real.rpow_natCast, one_div]
    _ ≤ q ^ (-2 * s) := Real.rpow_le_rpow_of_exponent_le hq (by linarith)

/-- Finiteness `prefixProdDenomSum m s < ⊤` for all `m : ℕ` and `1 / 2 < s`. -/
theorem prefixProdDenomSum_lt_top (m : ℕ) {s : ℝ} (hs : 1 / 2 < s) :
    prefixProdDenomSum m s < ⊤ := by
  induction m with
  | zero => rw [prefixProdDenomSum_zero]; exact ENNReal.one_lt_top
  | succ k ih =>
    rw [prefixProdDenomSum_eq_gaussContinuantSum] at ih ⊢
    exact (gaussContinuantSum_Ici_one_add_le (by linarith) k 1).trans_lt
      (ENNReal.mul_lt_top ih (gaussContinuantSum_Ici_one_one_lt_top hs))

/-- Non-infinity `prefixProdDenomSum m s ≠ ⊤` for `1 / 2 < s`. -/
theorem prefixProdDenomSum_ne_top (m : ℕ) {s : ℝ} (hs : 1 / 2 < s) :
    prefixProdDenomSum m s ≠ ⊤ :=
  (prefixProdDenomSum_lt_top m hs).ne

private lemma ennreal_tsum_le_tsum_of_injective {α β : Type*} {e : α → β}
    (he : Function.Injective e) {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} (hfg : ∀ a, f a ≤ g (e a)) :
    (∑' a : α, f a) ≤ ∑' b : β, g b := by
  classical
  rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ (Finset.sum_le_sum fun a _ ↦ hfg a).trans ?_
  rw [← Finset.sum_image fun _ _ _ _ h ↦ he h]
  exact le_iSup (fun t : Finset β ↦ ∑ b ∈ t, g b) (s.image e)

private lemma ennreal_tsum_mul_tsum {α β : Type*} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    (∑' a, f a) * (∑' b, g b) = ∑' p : α × β, f p.1 * g p.2 := by
  rw [← ENNReal.tsum_mul_right]; simp_rw [← ENNReal.tsum_mul_left]
  exact (tsum_prod (f := fun a b ↦ f a * g b)).symm

private lemma ennreal_ofReal_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : ENNReal.ofReal (∏ i ∈ s, f i) = ∏ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ENNReal.ofReal_mul (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma fin_snoc_val_eq_append {k : ℕ} (u : Fin k → Ici (1 : ℕ)) (v : Fin 1 → Ici (1 : ℕ)) :
    (fun i ↦ (Fin.snoc (α := fun _ ↦ Ici (1 : ℕ)) u (v 0) i).1) =
      Fin.append (fun i ↦ (u i).1) (fun j ↦ (v j).1) := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last]
    rw [show Fin.last k = Fin.natAdd k 0 from Fin.ext (by simp), Fin.append_right]
  · simp only [Fin.snoc_castSucc]
    rw [show j.castSucc = Fin.castAdd 1 j from rfl, Fin.append_left]

/-- Predecessor shift comparison: `prefixProdDenomSum (m - 1) s ≤ 2^(2s) * prefixProdDenomSum m s`
for `0 ≤ s`. -/
theorem prefixProdDenomSum_pred_le (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    prefixProdDenomSum (m - 1) s ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * s)) * prefixProdDenomSum m s := by
  rcases m with _ | k
  · rw [Nat.zero_sub, prefixProdDenomSum_zero, mul_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow one_le_two (by linarith))
  · rw [Nat.add_sub_cancel]
    let v₁ : Fin 1 → Ici (1 : ℕ) := fun _ ↦ ⟨1, mem_Ici.mpr le_rfl⟩
    let e : (Fin k → Ici (1 : ℕ)) → (Fin (k + 1) → Ici (1 : ℕ)) :=
      fun u ↦ Fin.snoc (α := fun _ ↦ Ici (1 : ℕ)) u (v₁ 0)
    have hinj : Function.Injective e := fun _ _ huv ↦
      funext fun i ↦ by simpa [e] using congrFun huv i.castSucc
    rw [prefixProdDenomSum_def, prefixProdDenomSum_def, ← ENNReal.tsum_mul_left]
    refine ennreal_tsum_le_tsum_of_injective hinj fun u ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hq_le : cfDenSeq (wordSeq fun j ↦ (e u j).1) (k + 1) ≤
        2 * cfDenSeq (wordSeq fun i ↦ (u i).1) k := by
      change cfDenSeq (wordSeq fun j ↦
        (Fin.snoc (α := fun _ ↦ Ici (1 : ℕ)) u (v₁ 0) j).1) (k + 1) ≤ _
      rw [fin_snoc_val_eq_append u v₁]
      have h2 := cfDenSeq_wordSeq_append_le_two_mul (u := fun j ↦ (u j).1)
        (v := fun j ↦ (v₁ j).1) (fun j ↦ (u j).2) (fun j ↦ (v₁ j).2)
      have h1 : cfDenSeq (wordSeq fun j ↦ (v₁ j).1) 1 = 1 := by
        rw [cfDenSeq_one, wordSeq_apply (i := ⟨0, Nat.zero_lt_one⟩)]
      simpa [h1] using h2
    have hq_pos : (0 : ℝ) < cfDenSeq (wordSeq fun j ↦ (e u j).1) (k + 1) :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_wordSeq (fun r ↦ (e u r).2) j)
    have hq_rle : (cfDenSeq (wordSeq fun j ↦ (e u j).1) (k + 1) : ℝ) ≤
        2 * (cfDenSeq (wordSeq fun i ↦ (u i).1) k : ℝ) := by exact_mod_cast hq_le
    have hrpow := Real.rpow_le_rpow_of_nonpos hq_pos hq_rle (by linarith : -2 * s ≤ 0)
    rw [Real.mul_rpow two_pos.le (Nat.cast_nonneg _)] at hrpow
    calc
      (cfDenSeq (wordSeq fun i ↦ (u i).1) k : ℝ) ^ (-2 * s)
          = (2 : ℝ) ^ (2 * s) *
              ((2 : ℝ) ^ (-2 * s) * (cfDenSeq (wordSeq fun i ↦ (u i).1) k : ℝ) ^ (-2 * s)) := by
            rw [← mul_assoc, ← Real.rpow_add two_pos,
              show (2 : ℝ) * s + -2 * s = 0 by ring, Real.rpow_zero, one_mul]
      _ ≤ (2 : ℝ) ^ (2 * s) * (cfDenSeq (wordSeq fun j ↦ (e u j).1) (k + 1) : ℝ) ^ (-2 * s) :=
          mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg two_pos.le _)

/-- Submultiplicative predecessor upper bound:
`prefixProdDenomSum m s ≤ prefixProdDenomSum 1 s * prefixProdDenomSum (m - 1) s` for `1 / 2 < s`. -/
theorem prefixProdDenomSum_le_mul_pred (m : ℕ) {s : ℝ} (hs : 1 / 2 < s) :
    prefixProdDenomSum m s ≤ prefixProdDenomSum 1 s * prefixProdDenomSum (m - 1) s := by
  rcases m with _ | k
  · simp only [prefixProdDenomSum_zero, Nat.zero_sub, mul_one]
    let w₀ : Fin 1 → Ici (1 : ℕ) := fun _ ↦ ⟨1, mem_Ici.mpr le_rfl⟩
    have hq1 : cfDenSeq (wordSeq fun i ↦ (w₀ i).1) 1 = 1 := by
      rw [cfDenSeq_one, wordSeq_apply (i := ⟨0, Nat.zero_lt_one⟩)]
    have hterm : (1 : ℝ≥0∞) =
        ENNReal.ofReal ((cfDenSeq (wordSeq fun i ↦ (w₀ i).1) 1 : ℝ) ^ (-2 * s)) := by simp [hq1]
    rw [hterm, prefixProdDenomSum_def]
    exact ennreal_le_tsum
      (fun w ↦ ENNReal.ofReal ((cfDenSeq (wordSeq fun i ↦ (w i).1) 1 : ℝ) ^ (-2 * s))) w₀
  · rw [Nat.add_sub_cancel]
    let eqv : (Fin k → Ici (1 : ℕ)) × (Fin 1 → Ici (1 : ℕ)) ≃ (Fin (k + 1) → Ici (1 : ℕ)) :=
      { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ Ici (1 : ℕ)) p.1 (p.2 0)
        invFun := fun w ↦ (Fin.init w, fun _ ↦ w (Fin.last k))
        left_inv := fun p ↦ Prod.ext (by dsimp; exact Fin.init_snoc _ _)
          (funext fun i ↦ by dsimp; rw [Fin.eq_zero i]; exact Fin.snoc_last _ _)
        right_inv := fun w ↦ Fin.snoc_init_self w }
    rw [prefixProdDenomSum_def, ← eqv.tsum_eq, mul_comm (prefixProdDenomSum 1 s),
      prefixProdDenomSum_def, prefixProdDenomSum_def, ennreal_tsum_mul_tsum]
    refine tsum_le_tsum fun ⟨u, v⟩ ↦ ?_
    dsimp only [eqv, Equiv.coe_fn_mk]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hq_le : cfDenSeq (wordSeq fun i ↦ (u i).1) k * cfDenSeq (wordSeq fun j ↦ (v j).1) 1 ≤
        cfDenSeq (wordSeq fun i ↦ (Fin.snoc (α := fun _ ↦ Ici (1 : ℕ)) u (v 0) i).1) (k + 1) := by
      rw [fin_snoc_val_eq_append u v]; exact cfDenSeq_wordSeq_append _ _
    have hpos_prod : 0 < (cfDenSeq (wordSeq fun i ↦ (u i).1) k : ℝ) *
        (cfDenSeq (wordSeq fun j ↦ (v j).1) 1 : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_wordSeq (fun r ↦ (u r).2) j))
        (Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_wordSeq (fun r ↦ (v r).2) j))
    have hq_rle : (cfDenSeq (wordSeq fun i ↦ (u i).1) k : ℝ) *
        (cfDenSeq (wordSeq fun j ↦ (v j).1) 1 : ℝ) ≤
        (cfDenSeq (wordSeq fun i ↦
          (Fin.snoc (α := fun _ ↦ Ici (1 : ℕ)) u (v 0) i).1) (k + 1) : ℝ) := by
      exact_mod_cast hq_le
    have hrpow := Real.rpow_le_rpow_of_nonpos hpos_prod hq_rle (by linarith : -2 * s ≤ 0)
    rwa [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hrpow

/-! #### Block Splitting and `F_{n, k}` / `E_n` Cover Sum Bounds -/

private def splitWord (α : Type*) (m k' : ℕ) (w : Fin ((k' + 1) * (m + 1) - 1) → α) :
    (Fin (k' + 1) → Fin m → α) × (Fin k' → α) :=
  (fun q i ↦ w ⟨q.1 * (m + 1) + i.1, by
    have h1 := Nat.mul_le_mul_right (m + 1) (Nat.lt_succ_iff.mp q.2)
    have h2 : (k' + 1) * (m + 1) = k' * (m + 1) + (m + 1) := by ring
    omega⟩,
   fun j ↦ w ⟨(j.1 + 1) * (m + 1) - 1, by
    have h1 : (j.1 + 1) * (m + 1) ≤ k' * (m + 1) := Nat.mul_le_mul_right (m + 1) j.2
    have h2 : (k' + 1) * (m + 1) = k' * (m + 1) + (m + 1) := by ring
    have hj1 : 1 ≤ (j.1 + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    omega⟩)

private lemma splitWord_injective (α : Type*) (m k' : ℕ) :
    Function.Injective (splitWord α m k') := by
  intro w₁ w₂ h; ext idx
  let q := idx.1 / (m + 1); let r := idx.1 % (m + 1)
  have hdiv : q * (m + 1) + r = idx.1 := by
    simpa [q, r, mul_comm] using Nat.div_add_mod idx.1 (m + 1)
  have hr_lt : r < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
  have hq_lt : q < k' + 1 := by
    by_contra hge; have := Nat.mul_le_mul_right (m + 1) (Nat.le_of_not_lt hge); omega
  by_cases hrm : r < m
  · have hblk := congrFun (congrFun (congrArg Prod.fst h) ⟨q, hq_lt⟩) ⟨r, hrm⟩
    dsimp [splitWord] at hblk
    exact (congrArg w₁ (Fin.ext hdiv.symm)).trans (hblk.trans (congrArg w₂ (Fin.ext hdiv)))
  · have hrm_eq : r = m := by omega
    have hq_ne : q ≠ k' := fun hqk ↦ by
      have hlt := idx.2; rw [← hdiv, hqk, hrm_eq] at hlt
      have : (k' + 1) * (m + 1) = k' * (m + 1) + m + 1 := by ring
      omega
    have hsep := congrFun (congrArg Prod.snd h) ⟨q, by omega⟩
    dsimp [splitWord] at hsep
    have hidx_sep : (q + 1) * (m + 1) - 1 = idx.1 := by
      have : 1 ≤ m + 1 := Nat.succ_pos m
      rw [← hdiv, hrm_eq, Nat.add_one_mul]; omega
    exact (congrArg w₁ (Fin.ext hidx_sep.symm)).trans (hsep.trans (congrArg w₂ (Fin.ext hidx_sep)))

private lemma cfDenSeq_split_le (a : ℕ → ℕ) (m : ℕ) : ∀ r : ℕ,
    (∏ q : Fin (r + 1), cfDenSeq (wordSeq fun i : Fin m ↦ a (q.1 * (m + 1) + i.1 + 1)) m) *
      (∏ j : Fin r, a ((j.1 + 1) * (m + 1))) ≤
    cfDenSeq a ((r + 1) * (m + 1) - 1)
  | 0 => by
    rw [Fin.prod_univ_one, Fin.prod_univ_zero, mul_one]
    simp only [Fin.val_zero, zero_mul, zero_add, one_mul, Nat.add_sub_cancel]
    exact le_of_eq (cfDenSeq_congr fun j hj1 hjm ↦ by
      rw [wordSeq_of_mem _ hj1 hjm]; congr 1; dsimp only; omega)
  | r + 1 => by
    have ih := cfDenSeq_split_le a m r
    set L : ℕ := (r + 1) * (m + 1) - 1
    have hL_succ : L + 1 = (r + 1) * (m + 1) :=
      Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos m))
    have hlen : (r + 1 + 1) * (m + 1) - 1 = L + (1 + m) := by
      have : (r + 1 + 1) * (m + 1) = (r + 1) * (m + 1) + (1 + m) := by ring
      omega
    have hcat1 := cfDenSeq_mul_le a L (1 + m)
    have hcat2 := cfDenSeq_mul_le (fun j ↦ a (L + j)) 1 m
    have ha1 : cfDenSeq (fun j ↦ a (L + j)) 1 = a ((r + 1) * (m + 1)) := by
      rw [cfDenSeq_one, hL_succ]
    have ha2 : cfDenSeq (fun j ↦ a (L + 1 + j)) m =
        cfDenSeq (wordSeq fun i : Fin m ↦ a ((r + 1) * (m + 1) + i.1 + 1)) m :=
      cfDenSeq_congr fun j hj1 hjm ↦ by
        rw [wordSeq_of_mem _ hj1 hjm]; congr 1; dsimp only; omega
    have hshift : cfDenSeq (fun j ↦ a (L + (1 + j))) m = cfDenSeq (fun j ↦ a (L + 1 + j)) m :=
      cfDenSeq_congr fun j _ _ ↦ by congr 1; omega
    rw [ha1, hshift, ha2] at hcat2; rw [hlen]
    conv_lhs => arg 1; rw [Fin.prod_univ_castSucc]
    conv_lhs => arg 2; rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    calc
      _ = ((∏ q : Fin (r + 1),
              cfDenSeq (wordSeq fun i : Fin m ↦ a (q.1 * (m + 1) + i.1 + 1)) m) *
            ∏ j : Fin r, a ((j.1 + 1) * (m + 1))) *
          (a ((r + 1) * (m + 1)) *
            cfDenSeq (wordSeq fun i : Fin m ↦ a ((r + 1) * (m + 1) + i.1 + 1)) m) := by ring
      _ ≤ cfDenSeq a L * cfDenSeq (fun j ↦ a (L + j)) (1 + m) := Nat.mul_le_mul ih hcat2
      _ ≤ cfDenSeq a (L + (1 + m)) := hcat1

private lemma cfDenSeq_splitWord_le {m k' : ℕ}
    (w : Fin ((k' + 1) * (m + 1) - 1) → Ici (1 : ℕ)) :
    (∏ q : Fin (k' + 1),
        cfDenSeq (wordSeq fun i ↦ ((splitWord _ m k' w).1 q i).1) m) *
      (∏ j : Fin k', ((splitWord _ m k' w).2 j).1) ≤
    cfDenSeq (wordSeq fun i ↦ (w i).1) ((k' + 1) * (m + 1) - 1) := by
  refine (le_of_eq ?_).trans (cfDenSeq_split_le (wordSeq fun i ↦ (w i).1) m k')
  congr 1
  · refine Finset.prod_congr rfl fun q _ ↦ cfDenSeq_congr fun j hj1 hjm ↦ ?_
    have hidx_le : q.1 * (m + 1) + (j - 1) + 1 ≤ (k' + 1) * (m + 1) - 1 := by
      have h1 := Nat.mul_le_mul_right (m + 1) (Nat.lt_succ_iff.mp q.2)
      have h2 : (k' + 1) * (m + 1) = k' * (m + 1) + (m + 1) := by ring
      omega
    rw [wordSeq_of_mem _ hj1 hjm, wordSeq_of_mem _ hj1 hjm]; dsimp only
    rw [wordSeq_of_mem _ (by omega) hidx_le]; dsimp [splitWord]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h1 : (j.1 + 1) * (m + 1) ≤ k' * (m + 1) := Nat.mul_le_mul_right (m + 1) j.2
    have h2 : (k' + 1) * (m + 1) = k' * (m + 1) + (m + 1) := by ring
    have hj1 : 1 ≤ (j.1 + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    rw [wordSeq_of_mem _ hj1 (by omega)]; rfl

private lemma blockPrefixProd_eq_splitWord {d t n m k' : ℕ} (hm : linearGap d t n = m + 1)
    (hlen : (k' + 1) * linearGap d t n - 1 = (k' + 1) * (m + 1) - 1)
    (w : Fin ((k' + 1) * linearGap d t n - 1) → Ici (1 : ℕ)) :
    blockPrefixProd d t n (k' + 1) w =
      ∏ j : Fin k', (((splitWord (Ici (1 : ℕ)) m k'
        (Equiv.piCongrLeft (fun _ ↦ Ici (1 : ℕ)) (finCongr hlen) w)).2 j).1 : ℝ) := by
  rw [blockPrefixProd_def, Nat.add_sub_cancel]
  refine Finset.prod_bij (fun a ha ↦ ⟨a - 1, by rw [Finset.mem_Icc] at ha; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a₁ ha₁ a₂ ha₂ h ↦ by
      rw [Finset.mem_Icc] at ha₁ ha₂; have := congrArg Fin.val h; dsimp at this; omega)
    (fun b _ ↦ ⟨b.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, b.2⟩, Fin.ext (by simp)⟩)
    (fun a ha ↦ ?_)
  rw [Finset.mem_Icc] at ha
  have hidx1 : 1 ≤ a * linearGap d t n := by rw [hm]; exact Nat.mul_pos ha.1 (Nat.succ_pos m)
  have hidx2 : a * linearGap d t n ≤ (k' + 1) * linearGap d t n - 1 := by
    have h1 := Nat.mul_le_mul_right (m + 1) ha.2
    have h2 : (k' + 1) * (m + 1) = k' * (m + 1) + (m + 1) := by ring
    rw [hm]; omega
  rw [wordSeq_of_mem _ hidx1 hidx2]
  dsimp [splitWord, Equiv.piCongrLeft, finCongr]
  congr 3; ext; dsimp; rw [hm, Nat.sub_add_cancel ha.1]

private lemma tsum_prod_blocks_eq_pow (m : ℕ) (s : ℝ) :
    ∀ k : ℕ,
      (∑' u : Fin k → Fin m → Ici (1 : ℕ),
        ∏ q : Fin k, ENNReal.ofReal ((cfDenSeq (wordSeq fun i ↦ (u q i).1) m : ℝ) ^ (-2 * s))) =
      prefixProdDenomSum m s ^ k
  | 0 => by simp [tsum_fintype]
  | k + 1 => by
    let eqv : (Fin m → Ici (1 : ℕ)) × (Fin k → Fin m → Ici (1 : ℕ)) ≃
        (Fin (k + 1) → Fin m → Ici (1 : ℕ)) :=
      { toFun := fun p ↦ Fin.cons (α := fun _ ↦ Fin m → Ici (1 : ℕ)) p.1 p.2
        invFun := fun u ↦ (u 0, Fin.tail u)
        left_inv := fun p ↦ Prod.ext rfl (funext fun i ↦ by simp)
        right_inv := fun u ↦ Fin.cons_self_tail u }
    rw [← eqv.tsum_eq, pow_succ', ← tsum_prod_blocks_eq_pow m s k, prefixProdDenomSum_def,
      ennreal_tsum_mul_tsum]
    refine tsum_congr fun p ↦ ?_
    dsimp only [eqv, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]

private lemma sum_strictBounded_prefixProd_le {d n k' : ℕ} {B s : ℝ} (hB : 1 < B) (hs0 : 0 < s)
    (hs1 : s < 1) (hφ : Real.exp 1 ≤ B ^ (d * n ^ 2)) :
    (∑' v : {v : Fin k' → Ici (1 : ℕ) // ∏ j : Fin k', ((v j).1 : ℝ) < B ^ (d * n ^ 2)},
      ENNReal.ofReal ((∏ j : Fin k', ((v.1 j).1 : ℝ)) ^ (-s) *
        B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * s))) ≤
    ENNReal.ofReal ((1 / (1 - s)) * (2 * (d : ℝ) * Real.log B) ^ k' *
      (n : ℝ) ^ (2 * k') * B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * (2 * s - 1))) := by
  have hB_pos : 0 < B := zero_lt_one.trans hB
  have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg hB.le
  have h1s_nn : 0 ≤ 1 - s := sub_nonneg.mpr hs1.le
  rcases Nat.eq_zero_or_pos k' with rfl | hk'
  · let S₀ := {v : Fin 0 → Ici (1 : ℕ) // ∏ j : Fin 0, ((v j).1 : ℝ) < B ^ (d * n ^ 2)}
    have hcard : (Fintype.card S₀ : ℝ≥0∞) ≤ 1 := by
      exact_mod_cast Fintype.card_le_one_iff_subsingleton.mpr
        ⟨fun _ _ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
    have h1s : 1 ≤ 1 / (1 - s) := (one_le_div (sub_pos.mpr hs1)).mpr (by linarith)
    have hle_single : B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * s) ≤ (1 / (1 - s)) *
        (2 * (d : ℝ) * Real.log B) ^ 0 * (n : ℝ) ^ (2 * 0) *
        B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * (2 * s - 1)) := by
      simp only [pow_zero, mul_zero, mul_one]
      have hexp : -(d : ℝ) * (n : ℝ) ^ 2 * s ≤ -(d : ℝ) * (n : ℝ) ^ 2 * (2 * s - 1) := by
        have : 0 ≤ (d : ℝ) * (n : ℝ) ^ 2 := by positivity
        nlinarith
      exact (Real.rpow_le_rpow_of_exponent_le hB.le hexp).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hB_pos.le _) h1s)
    rw [tsum_fintype]
    calc
      ∑ _v : S₀, _ ≤ ∑ _v : S₀, ENNReal.ofReal ((1 / (1 - s)) * (2 * (d : ℝ) * Real.log B) ^ 0 *
          (n : ℝ) ^ (2 * 0) * B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * (2 * s - 1))) :=
        Finset.sum_le_sum fun _ _ ↦ by
          simp only [Fin.prod_univ_zero, Real.one_rpow, one_mul]
          exact ENNReal.ofReal_le_ofReal hle_single
      _ = (Fintype.card S₀ : ℝ≥0∞) * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hcard zero_le
      _ = _ := one_mul _
  · classical
    let S_fin := Nat.strictBoundedProdTuples (B ^ (d * n ^ 2)) k'
    let embV : {v : Fin k' → Ici (1 : ℕ) // ∏ j : Fin k', ((v j).1 : ℝ) < B ^ (d * n ^ 2)} →
        (Fin k' → ℕ) := fun v j ↦ (v.1 j).1
    have hembV : Function.Injective embV := fun _ _ h ↦ by ext j; exact congrArg (fun f ↦ f j) h
    let g : (Fin k' → ℕ) → ℝ≥0∞ := fun a ↦
      if a ∈ S_fin then ENNReal.ofReal ((∏ j : Fin k', (a j : ℝ)) ^ (-s) *
        B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * s)) else 0
    have htsum_v :
        (∑' v : {v : Fin k' → Ici (1 : ℕ) // ∏ j : Fin k', ((v j).1 : ℝ) < B ^ (d * n ^ 2)},
          ENNReal.ofReal ((∏ j : Fin k', ((v.1 j).1 : ℝ)) ^ (-s) *
            B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * s))) ≤
        ENNReal.ofReal ((∑ a ∈ S_fin, (∏ j : Fin k', (a j : ℝ)) ^ (-s)) *
          B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * s)) := by
      calc
        _ ≤ ∑' a : Fin k' → ℕ, g a := ennreal_tsum_le_tsum_of_injective hembV fun v ↦ by
          have hmem : embV v ∈ S_fin :=
            Nat.mem_strictBoundedProdTuples_iff.mpr ⟨fun j ↦ (v.1 j).2, v.2⟩
          simp [g, hmem, embV]
        _ = ∑ a ∈ S_fin, ENNReal.ofReal ((∏ j : Fin k', (a j : ℝ)) ^ (-s) *
              B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * s)) := by
          rw [tsum_eq_sum (s := S_fin) fun a ha ↦ by simp [g, ha]]
          exact Finset.sum_congr rfl fun a ha ↦ by simp [g, ha]
        _ = _ := by
          rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg]
          exact fun a _ ↦ mul_nonneg (Real.rpow_nonneg (Finset.prod_nonneg
            fun _ _ ↦ Nat.cast_nonneg _) _) (Real.rpow_nonneg hB_pos.le _)
    refine htsum_v.trans (ENNReal.ofReal_le_ofReal ?_)
    have hS_bound := sum_inv_rpow_strictBoundedProd_le hs0 hs1 hk'
      (φ := fun m ↦ B ^ (d * m ^ 2)) hφ S_fin
      fun a ha ↦ Nat.mem_strictBoundedProdTuples_iff.mp ha
    have hlog_eq : Real.log (B ^ (d * n ^ 2)) = (d : ℝ) * Real.log B * (n : ℝ) ^ 2 := by
      rw [Real.log_pow]; push_cast; ring
    have hlog1 : 1 ≤ (d : ℝ) * Real.log B * (n : ℝ) ^ 2 := by
      rw [← hlog_eq]; simpa using Real.log_le_log (Real.exp_pos 1) hφ
    have hpow_le : (2 : ℝ) ^ (k' - 1) * (Real.log (B ^ (d * n ^ 2))) ^ (k' - 1) ≤
        (2 * (d : ℝ) * Real.log B) ^ k' * (n : ℝ) ^ (2 * k') := by
      rw [hlog_eq]
      calc _ = (2 * ((d : ℝ) * Real.log B * (n : ℝ) ^ 2)) ^ (k' - 1) := by
              rw [mul_pow, mul_pow, mul_pow]; ring
        _ ≤ (2 * ((d : ℝ) * Real.log B * (n : ℝ) ^ 2)) ^ k' :=
              pow_le_pow_right₀ (by linarith) (Nat.sub_le k' 1)
        _ = (2 * (d : ℝ) * Real.log B) ^ k' * (n : ℝ) ^ (2 * k') := by
              rw [mul_pow, mul_pow, pow_mul]; ring
    have hB_eq : (B ^ (d * n ^ 2)) ^ (1 - s) * B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * s) =
        B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * (2 * s - 1)) := by
      rw [← Real.rpow_natCast B (d * n ^ 2), ← Real.rpow_mul hB_pos.le, ← Real.rpow_add hB_pos]
      congr 1; push_cast; ring
    calc
      _ ≤ ((1 / (1 - s)) * 2 ^ (k' - 1) * (B ^ (d * n ^ 2)) ^ (1 - s) *
            (Real.log (B ^ (d * n ^ 2))) ^ (k' - 1)) * B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * s) :=
          mul_le_mul_of_nonneg_right hS_bound (Real.rpow_nonneg hB_pos.le _)
      _ = (1 / (1 - s)) * (2 ^ (k' - 1) * (Real.log (B ^ (d * n ^ 2))) ^ (k' - 1)) *
            ((B ^ (d * n ^ 2)) ^ (1 - s) * B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * s)) := by ring
      _ ≤ (1 / (1 - s)) * ((2 * (d : ℝ) * Real.log B) ^ k' * (n : ℝ) ^ (2 * k')) *
            B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * (2 * s - 1)) := by
          rw [hB_eq]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (one_div_nonneg.mpr h1s_nn))
            le_rfl (Real.rpow_nonneg hB_pos.le _) (mul_nonneg (one_div_nonneg.mpr h1s_nn)
              (by positivity))
      _ = _ := by ring

/-- `F_{n, k}` `s`-cover sum bound for `1 / 2 < s < 1`, `1 ≤ d`, `1 < B`, `1 ≤ k ≤ n`,
and `Real.exp 1 ≤ B ^ (d * n ^ 2)`. -/
theorem sum_ediam_cover_F_le {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {B s : ℝ} (hB : 1 < B)
    (hs0 : 1 / 2 < s) (hs1 : s < 1) {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (_hkn : k ≤ n)
    (hφ : Real.exp 1 ≤ B ^ (d * n ^ 2)) :
    (∑' w : {w : Fin (k * linearGap d t n - 1) → Ici (1 : ℕ) //
        blockPrefixProd d t n k w < B ^ (d * n ^ 2)},
      Metric.ediam (cylinderTailUnion (wordSeq fun j ↦ (w.1 j).1) (k * linearGap d t n - 1)
        (Nat.ceil (B ^ (d * n ^ 2) / blockPrefixProd d t n k w.1))) ^ s) ≤
      ENNReal.ofReal ((1 / (1 - s)) * (2 * (d : ℝ) * Real.log B) ^ (k - 1) *
        (n : ℝ) ^ (2 * (k - 1)) * B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * (2 * s - 1))) *
      prefixProdDenomSum (linearGap d t n - 1) s ^ k := by
  classical
  have hs_pos : 0 < s := by linarith
  have hB_pos : 0 < B := zero_lt_one.trans hB
  let m : ℕ := linearGap d t n - 1
  have hm : linearGap d t n = m + 1 := (Nat.sub_add_cancel (one_le_linearGap hd t hn)).symm
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hlen : (k' + 1) * linearGap d t n - 1 = (k' + 1) * (m + 1) - 1 := by rw [hm]
  let castW : (Fin ((k' + 1) * linearGap d t n - 1) → Ici (1 : ℕ)) ≃
      (Fin ((k' + 1) * (m + 1) - 1) → Ici (1 : ℕ)) :=
    Equiv.piCongrLeft (fun _ ↦ Ici (1 : ℕ)) (finCongr hlen)
  have hP_eq_fn : ∀ w, blockPrefixProd d t n (k' + 1) w =
      ∏ j : Fin k', (((splitWord _ m k' (castW w)).2 j).1 : ℝ) :=
    fun w ↦ blockPrefixProd_eq_splitWord hm hlen w
  have hterm_le : ∀ w : {w : Fin ((k' + 1) * linearGap d t n - 1) → Ici (1 : ℕ) //
      blockPrefixProd d t n (k' + 1) w < B ^ (d * n ^ 2)},
      Metric.ediam (cylinderTailUnion (wordSeq fun j ↦ (w.1 j).1)
        ((k' + 1) * linearGap d t n - 1)
        (Nat.ceil (B ^ (d * n ^ 2) / blockPrefixProd d t n (k' + 1) w.1))) ^ s ≤
      (∏ q : Fin (k' + 1), ENNReal.ofReal ((cfDenSeq (wordSeq fun i ↦
          ((splitWord _ m k' (castW w.1)).1 q i).1) m : ℝ) ^ (-2 * s))) *
        ENNReal.ofReal ((∏ j : Fin k',
          (((splitWord _ m k' (castW w.1)).2 j).1 : ℝ)) ^ (-s) *
          B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * s)) := by
    intro ⟨w, _⟩
    have ha : ∀ j, 1 ≤ j → j ≤ (k' + 1) * linearGap d t n - 1 →
        1 ≤ wordSeq (fun r ↦ (w r).1) j := fun j _ _ ↦ one_le_wordSeq (fun r ↦ (w r).2) j
    have hP_pos := blockPrefixProd_pos d t n (k' + 1) w
    have hM1 : 1 ≤ Nat.ceil (B ^ (d * n ^ 2) / blockPrefixProd d t n (k' + 1) w) :=
      Nat.one_le_ceil_iff.mpr (div_pos (pow_pos hB_pos _) hP_pos)
    have hdiam := ENNReal.rpow_le_rpow (ediam_cylinderTailUnion_le ha hM1) hs_pos.le
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs_pos.le] at hdiam
    rw [← ennreal_ofReal_prod _ _ (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    refine hdiam.trans (ENNReal.ofReal_le_ofReal ?_)
    have hq_lb := (cfDenSeq_splitWord_le (castW w)).trans_eq
      (cfDenSeq_wordSeq_cast hlen (fun j ↦ (w j).1)).symm
    set Q : ℝ := ∏ q : Fin (k' + 1),
      (cfDenSeq (wordSeq fun i ↦ ((splitWord _ m k' (castW w)).1 q i).1) m : ℝ)
    set P : ℝ := ∏ j : Fin k', (((splitWord _ m k' (castW w)).2 j).1 : ℝ)
    have hQ_pos : 0 < Q := Finset.prod_pos fun q _ ↦ Nat.cast_pos.mpr (cfDenSeq_pos
      fun j _ _ ↦ one_le_wordSeq (fun r ↦ ((splitWord _ m k' (castW w)).1 q r).2) j)
    have hP_eq' : blockPrefixProd d t n (k' + 1) w = P := hP_eq_fn w
    have hP_pos' : 0 < P := hP_eq' ▸ hP_pos
    have hq_lb_r : Q * P ≤
        (cfDenSeq (wordSeq fun j ↦ (w j).1) ((k' + 1) * linearGap d t n - 1) : ℝ) := by
      dsimp only [Q, P]; exact_mod_cast hq_lb
    have hden_le : B ^ (d * n ^ 2) * Q ^ 2 * P ≤
        (Nat.ceil (B ^ (d * n ^ 2) / blockPrefixProd d t n (k' + 1) w) : ℝ) *
          (cfDenSeq (wordSeq fun j ↦ (w j).1) ((k' + 1) * linearGap d t n - 1) : ℝ) ^ 2 := by
      have h1 : B ^ (d * n ^ 2) / P * (Q * P) ^ 2 = B ^ (d * n ^ 2) * Q ^ 2 * P := by
        field_simp [hP_pos'.ne']
      exact h1 ▸ mul_le_mul (hP_eq' ▸ Nat.le_ceil _)
        (pow_le_pow_left₀ (by positivity) hq_lb_r 2) (by positivity) (Nat.cast_nonneg _)
    have hB_eq : (B ^ (d * n ^ 2)) ^ (-s) = B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * s) := by
      rw [← Real.rpow_natCast B (d * n ^ 2), ← Real.rpow_mul hB_pos.le]; congr 1; push_cast; ring
    have hQ_eq : (Q ^ 2) ^ (-s) = ∏ q : Fin (k' + 1), (cfDenSeq (wordSeq fun i ↦
        ((splitWord _ m k' (castW w)).1 q i).1) m : ℝ) ^ (-2 * s) := by
      rw [← Real.rpow_natCast Q 2, ← Real.rpow_mul hQ_pos.le,
        show ((2 : ℕ) : ℝ) * (-s) = -2 * s by push_cast; ring]
      exact (Real.finsetProd_rpow Finset.univ _ (fun _ _ ↦ Nat.cast_nonneg _) (-2 * s)).symm
    calc
      (1 / ((Nat.ceil (B ^ (d * n ^ 2) / blockPrefixProd d t n (k' + 1) w) : ℝ) *
          (cfDenSeq (wordSeq fun j ↦ (w j).1) ((k' + 1) * linearGap d t n - 1) : ℝ) ^ 2)) ^ s
          = ((Nat.ceil (B ^ (d * n ^ 2) / blockPrefixProd d t n (k' + 1) w) : ℝ) *
              (cfDenSeq (wordSeq fun j ↦ (w j).1) ((k' + 1) * linearGap d t n - 1) : ℝ) ^ 2) ^
              (-s) := by rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
      _ ≤ (B ^ (d * n ^ 2) * Q ^ 2 * P) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hden_le (neg_nonpos.mpr hs_pos.le)
      _ = (Q ^ 2) ^ (-s) * (P ^ (-s) * (B ^ (d * n ^ 2)) ^ (-s)) := by
          rw [Real.mul_rpow (by positivity) hP_pos'.le,
            Real.mul_rpow (pow_pos hB_pos _).le (by positivity)]; ring
      _ = _ := by rw [hQ_eq, hB_eq]
  let V := {v : Fin k' → Ici (1 : ℕ) // ∏ j : Fin k', ((v j).1 : ℝ) < B ^ (d * n ^ 2)}
  let emb : {w : Fin ((k' + 1) * linearGap d t n - 1) → Ici (1 : ℕ) //
      blockPrefixProd d t n (k' + 1) w < B ^ (d * n ^ 2)} →
      (Fin (k' + 1) → Fin m → Ici (1 : ℕ)) × V := fun w ↦
    ((splitWord _ m k' (castW w.1)).1, ⟨(splitWord _ m k' (castW w.1)).2, (hP_eq_fn w.1) ▸ w.2⟩)
  have hemb : Function.Injective emb := fun w₁ w₂ h ↦ by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p : (Fin (k' + 1) → Fin m → Ici (1 : ℕ)) × V ↦ p.2.1) h
    dsimp only [emb] at h1 h2
    exact Subtype.ext (castW.injective (splitWord_injective _ m k' (Prod.ext h1 h2)))
  let F1 : (Fin (k' + 1) → Fin m → Ici (1 : ℕ)) → ℝ≥0∞ := fun u ↦
    ∏ q : Fin (k' + 1), ENNReal.ofReal ((cfDenSeq (wordSeq fun i ↦ (u q i).1) m : ℝ) ^ (-2 * s))
  let F2 : V → ℝ≥0∞ := fun v ↦
    ENNReal.ofReal ((∏ j : Fin k', ((v.1 j).1 : ℝ)) ^ (-s) * B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * s))
  have hsplit_sum : _ ≤ prefixProdDenomSum m s ^ (k' + 1) * ∑' v : V, F2 v := calc
    _ ≤ ∑' w, _ := tsum_le_tsum hterm_le
    _ ≤ ∑' p : (Fin (k' + 1) → Fin m → Ici (1 : ℕ)) × V, F1 p.1 * F2 p.2 :=
      ennreal_tsum_le_tsum_of_injective hemb fun _ ↦ le_rfl
    _ = (∑' u, F1 u) * (∑' v, F2 v) := (ennreal_tsum_mul_tsum F1 F2).symm
    _ = prefixProdDenomSum m s ^ (k' + 1) * ∑' v : V, F2 v := by rw [tsum_prod_blocks_eq_pow]
  refine (hsplit_sum.trans (mul_le_mul_of_nonneg_left
    (sum_strictBounded_prefixProd_le (k' := k') hB hs_pos hs1 hφ) zero_le)).trans_eq ?_
  rw [mul_comm, Nat.add_sub_cancel]

/-- `E_n` `s`-cover sum bound for `1 / 2 < s < 1`, `1 ≤ d`, `1 < B`, `1 ≤ n`,
and `Real.exp 1 ≤ B ^ (d * n ^ 2)`. -/
theorem sum_ediam_cover_E_le {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {B s : ℝ} (hB : 1 < B)
    (hs0 : 1 / 2 < s) (hs1 : s < 1) {n : ℕ} (hn : 1 ≤ n)
    (hφ : Real.exp 1 ≤ B ^ (d * n ^ 2)) :
    (∑ k ∈ Finset.Icc 1 n,
      ∑' w : {w : Fin (k * linearGap d t n - 1) → Ici (1 : ℕ) //
          blockPrefixProd d t n k w < B ^ (d * n ^ 2)},
        Metric.ediam (cylinderTailUnion (wordSeq fun j ↦ (w.1 j).1) (k * linearGap d t n - 1)
          (Nat.ceil (B ^ (d * n ^ 2) / blockPrefixProd d t n k w.1))) ^ s) ≤
      ENNReal.ofReal ((1 / (1 - s)) * (2 * (d : ℝ) * Real.log B) ^ (n - 1) *
        (n : ℝ) ^ (2 * n - 1) * B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * (2 * s - 1))) *
      prefixProdDenomSum (linearGap d t n - 1) s ^ n := by
  have hB_pos : 0 < B := zero_lt_one.trans hB
  have hbase_ge : 1 ≤ 2 * (d : ℝ) * Real.log B * (n : ℝ) ^ 2 := by
    have h1 : 1 ≤ Real.log (B ^ (d * n ^ 2)) := by
      simpa using Real.log_le_log (Real.exp_pos 1) hφ
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hden_ge := one_le_prefixProdDenomSum (linearGap d t n - 1) hs1.le
  have hsum := Finset.sum_le_sum fun k (hk : k ∈ Finset.Icc 1 n) ↦ by
    rw [Finset.mem_Icc] at hk
    have hpow_pre : (2 * (d : ℝ) * Real.log B) ^ (k - 1) * (n : ℝ) ^ (2 * (k - 1)) ≤
        (2 * (d : ℝ) * Real.log B) ^ (n - 1) * (n : ℝ) ^ (2 * (n - 1)) := by
      simpa only [mul_pow, pow_mul] using
        pow_le_pow_right₀ hbase_ge (Nat.sub_le_sub_right hk.2 1)
    have h1s : 0 ≤ 1 / (1 - s) := one_div_nonneg.mpr (sub_nonneg.mpr hs1.le)
    have hB_nn : 0 ≤ B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * (2 * s - 1)) := Real.rpow_nonneg hB_pos.le _
    have hcoef_le := ENNReal.ofReal_le_ofReal (show (1 / (1 - s)) *
        (2 * (d : ℝ) * Real.log B) ^ (k - 1) * (n : ℝ) ^ (2 * (k - 1)) *
          B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * (2 * s - 1)) ≤ (1 / (1 - s)) *
        (2 * (d : ℝ) * Real.log B) ^ (n - 1) * (n : ℝ) ^ (2 * (n - 1)) *
          B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * (2 * s - 1)) by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpow_pre hB_nn) h1s)
    exact (sum_ediam_cover_F_le hd t hB hs0 hs1 hn hk.1 hk.2 hφ).trans
      (mul_le_mul' hcoef_le (pow_le_pow_right' hden_ge hk.2))
  rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul,
    ← mul_assoc] at hsum
  refine hsum.trans_eq ?_
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  congr 2
  have hpow_n : (n : ℝ) * (n : ℝ) ^ (2 * (n - 1)) = (n : ℝ) ^ (2 * n - 1) := by
    rw [← pow_succ']; congr 1; omega
  calc
    (n : ℝ) * ((1 / (1 - s)) * (2 * (d : ℝ) * Real.log B) ^ (n - 1) * (n : ℝ) ^ (2 * (n - 1)) *
        B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * (2 * s - 1))) = (1 / (1 - s)) *
        (2 * (d : ℝ) * Real.log B) ^ (n - 1) * ((n : ℝ) * (n : ℝ) ^ (2 * (n - 1))) *
        B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * (2 * s - 1)) := by ring
    _ = _ := by rw [hpow_n]

/-! ### Dimensional Numbers `s_0 = s_0' = s_B` -/

/-- Series-convergence critical dimension `s_0'` from Section 5 of `arXiv:2309.00353`. -/
noncomputable def upperSeriesCritDim (d t : ℕ) (B : ℝ) (N : ℕ) : ℝ :=
  sInf {s : ℝ | 1 / 2 < s ∧
    (∑' n : {n : ℕ // N ≤ n},
      prefixProdDenomSum (linearGap d t n.1 - 1) s ^ n.1 *
        ENNReal.ofReal (B ^ (-(2 * s - 1) * (d : ℝ) * (n.1 : ℝ) ^ 2))) < ⊤}

theorem upperSeriesCritDim_def (d t : ℕ) (B : ℝ) (N : ℕ) :
    upperSeriesCritDim d t B N = sInf {s : ℝ | 1 / 2 < s ∧
      (∑' n : {n : ℕ // N ≤ n},
        prefixProdDenomSum (linearGap d t n.1 - 1) s ^ n.1 *
          ENNReal.ofReal (B ^ (-(2 * s - 1) * (d : ℝ) * (n.1 : ℝ) ^ 2))) < ⊤} := by rfl

/-- Lower bound `1 / 2` for the defining set of `upperSeriesCritDim`. -/
theorem upperSeriesCritDim_bddBelow (d t : ℕ) (B : ℝ) (N : ℕ) :
    BddBelow {s : ℝ | 1 / 2 < s ∧
      (∑' n : {n : ℕ // N ≤ n},
        prefixProdDenomSum (linearGap d t n.1 - 1) s ^ n.1 *
          ENNReal.ofReal (B ^ (-(2 * s - 1) * (d : ℝ) * (n.1 : ℝ) ^ 2))) < ⊤} :=
  ⟨1 / 2, fun _ hs ↦ hs.1.le⟩

/-- Limit-pressure critical dimension `s_0` from Section 5 of `arXiv:2309.00353`. -/
noncomputable def upperLimCritDim (d t : ℕ) (B : ℝ) : ℝ :=
  sInf {s : ℝ | 1 / 2 < s ∧
    ∃ L ≤ (0 : ℝ),
      Tendsto (fun n : ℕ ↦
        (1 / ((d : ℝ) * (n : ℝ))) *
          Real.log ((prefixProdDenomSum (linearGap d t n - 1) s).toReal *
            B ^ (-(2 * s - 1) * (d : ℝ) * (n : ℝ))))
        atTop (𝓝 L)}

theorem upperLimCritDim_def (d t : ℕ) (B : ℝ) :
    upperLimCritDim d t B = sInf {s : ℝ | 1 / 2 < s ∧
      ∃ L ≤ (0 : ℝ),
        Tendsto (fun n : ℕ ↦
          (1 / ((d : ℝ) * (n : ℝ))) *
            Real.log ((prefixProdDenomSum (linearGap d t n - 1) s).toReal *
              B ^ (-(2 * s - 1) * (d : ℝ) * (n : ℝ))))
          atTop (𝓝 L)} := by rfl

/-- Lower bound `1 / 2` for the defining set of `upperLimCritDim`. -/
theorem upperLimCritDim_bddBelow (d t : ℕ) (B : ℝ) :
    BddBelow {s : ℝ | 1 / 2 < s ∧
      ∃ L ≤ (0 : ℝ),
        Tendsto (fun n : ℕ ↦
          (1 / ((d : ℝ) * (n : ℝ))) *
            Real.log ((prefixProdDenomSum (linearGap d t n - 1) s).toReal *
              B ^ (-(2 * s - 1) * (d : ℝ) * (n : ℝ))))
          atTop (𝓝 L)} :=
  ⟨1 / 2, fun _ hs ↦ hs.1.le⟩

private lemma tendsto_real_of_coe_ereal {u : ℕ → ℝ} {L : ℝ}
    (ht : Tendsto (fun n ↦ (u n : EReal)) atTop (𝓝 (L : EReal))) :
    Tendsto u atTop (𝓝 L) := by
  rw [tendsto_order]
  exact ⟨fun _ ha ↦ (ht.eventually (eventually_gt_nhds (EReal.coe_lt_coe_iff.mpr ha))).mono
      fun _ h ↦ EReal.coe_lt_coe_iff.mp h,
    fun _ hb ↦ (ht.eventually (eventually_lt_nhds (EReal.coe_lt_coe_iff.mpr hb))).mono
      fun _ h ↦ EReal.coe_lt_coe_iff.mp h⟩

private lemma prefixProdDenomSum_pow_mul_B_eq {d t : ℕ} {B s : ℝ} (hB : 0 < B) (hs : 1 / 2 < s)
    (n : ℕ) :
    prefixProdDenomSum (linearGap d t n - 1) s ^ n *
      ENNReal.ofReal (B ^ (-(2 * s - 1) * (d : ℝ) * (n : ℝ) ^ 2)) =
    ENNReal.ofReal (((prefixProdDenomSum (linearGap d t n - 1) s).toReal *
      B ^ (-(2 * s - 1) * (d : ℝ) * (n : ℝ))) ^ n) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal (prefixProdDenomSum_ne_top _ hs)]
  rw [← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (pow_nonneg ENNReal.toReal_nonneg _), mul_pow,
    ← Real.rpow_natCast (B ^ (-(2 * s - 1) * (d : ℝ) * (n : ℝ))) n, ← Real.rpow_mul hB.le,
    show -(2 * s - 1) * (d : ℝ) * (n : ℝ) * (n : ℝ) =
      -(2 * s - 1) * (d : ℝ) * (n : ℝ) ^ 2 by ring]

/-- Convergence of the Section 5 normalized log-sum to
`(gaussSubsystemPressure (Ici 1) (cfPotential B s)).toReal` for all `1 ≤ d`, `0 < B`, and
`1 / 2 < s`. -/
theorem tendsto_log_prefixProdDenomSum_div {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {B : ℝ} (hB : 0 < B)
    {s : ℝ} (hs : 1 / 2 < s) :
    Tendsto (fun n : ℕ ↦
      (1 / ((d : ℝ) * (n : ℝ))) *
        Real.log ((prefixProdDenomSum (linearGap d t n - 1) s).toReal *
          B ^ (-(2 * s - 1) * (d : ℝ) * (n : ℝ))))
      atTop (𝓝 (gaussSubsystemPressure (Ici 1) (cfPotential B s)).toReal) := by
  have hs0 : 0 ≤ s := by linarith
  have hP1_fin := gaussSubsystemPressure_cfPotential_lt_top_of_one_half_lt 1 hs
  have hP1_bot := gaussSubsystemPressure_ne_bot (Subset.rfl : Ici (1 : ℕ) ⊆ Ici 1) nonempty_Ici
    (cfPotential 1 s)
  have ht_Z : Tendsto (fun m : ℕ ↦ Real.log (prefixProdDenomSum m s).toReal / (m : ℝ))
      atTop (𝓝 (gaussSubsystemPressure (Ici 1) (cfPotential 1 s)).toReal) := by
    have ht := tendsto_gaussContinuantSum (A := Ici 1) Subset.rfl nonempty_Ici hs0 0
    have hPeq : gaussSubsystemPressure (Ici 1) (gaussGeomPotential s 0) =
        gaussSubsystemPressure (Ici 1) (cfPotential 1 s) := by
      rw [gaussSubsystemPressure_cfPotential_eq_gaussGeomPotential Subset.rfl 1 s]; simp
    rw [hPeq, ← EReal.coe_toReal hP1_fin.ne hP1_bot] at ht
    refine tendsto_real_of_coe_ereal (ht.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with m _
    rw [← prefixProdDenomSum_eq_gaussContinuantSum, gaussPressureRatio_def]
    simp [prefixProdDenomSum_ne_top m hs, (prefixProdDenomSum_pos m s).ne']
  have ht_dn : Tendsto (fun n : ℕ ↦ (d : ℝ) * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (Nat.cast_pos.mpr hd) tendsto_natCast_atTop_atTop
  have ht_ratio : Tendsto (fun n : ℕ ↦ (linearGap d t n : ℝ) / ((d : ℝ) * (n : ℝ)))
      atTop (𝓝 1) := by
    have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (t : ℝ) / ((d : ℝ) * (n : ℝ))) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (t : ℝ))).div_atTop ht_dn)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [linearGap_apply]; push_cast
    field_simp [(Nat.cast_ne_zero.mpr (by omega) : (d : ℝ) ≠ 0),
      (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]
  have ht_main : Tendsto (fun n : ℕ ↦
      ((linearGap d t n : ℝ) / ((d : ℝ) * (n : ℝ))) *
        (Real.log (prefixProdDenomSum (linearGap d t n) s).toReal /
          (linearGap d t n : ℝ)))
      atTop (𝓝 (gaussSubsystemPressure (Ici 1) (cfPotential 1 s)).toReal) := by
    simpa using ht_ratio.mul (ht_Z.comp (strictMono_linearGap hd t).tendsto_atTop)
  let C : ℝ := (prefixProdDenomSum 1 s).toReal
  let D : ℝ := (2 : ℝ) ^ (2 * s)
  have hC_pos :=
    ENNReal.toReal_pos (prefixProdDenomSum_pos 1 s).ne' (prefixProdDenomSum_ne_top 1 hs)
  have hD_pos : 0 < D := by positivity
  have hstep : ∀ᶠ n : ℕ in atTop,
      ((linearGap d t n : ℝ) / ((d : ℝ) * (n : ℝ))) *
        (Real.log (prefixProdDenomSum (linearGap d t n) s).toReal /
          (linearGap d t n : ℝ)) - Real.log C / ((d : ℝ) * (n : ℝ)) ≤
      Real.log (prefixProdDenomSum (linearGap d t n - 1) s).toReal / ((d : ℝ) * (n : ℝ)) ∧
      Real.log (prefixProdDenomSum (linearGap d t n - 1) s).toReal / ((d : ℝ) * (n : ℝ)) ≤
      ((linearGap d t n : ℝ) / ((d : ℝ) * (n : ℝ))) *
        (Real.log (prefixProdDenomSum (linearGap d t n) s).toReal /
          (linearGap d t n : ℝ)) + Real.log D / ((d : ℝ) * (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    set m : ℕ := linearGap d t n
    have hm1 : 1 ≤ m := one_le_linearGap hd t hn
    have hPm_fin := prefixProdDenomSum_ne_top m hs
    have hPm_pos := ENNReal.toReal_pos (prefixProdDenomSum_pos m s).ne' hPm_fin
    have hPpred_fin := prefixProdDenomSum_ne_top (m - 1) hs
    have hPpred_pos := ENNReal.toReal_pos (prefixProdDenomSum_pos (m - 1) s).ne' hPpred_fin
    have hlo_real := ENNReal.toReal_mono (ENNReal.mul_ne_top (prefixProdDenomSum_ne_top 1 hs)
      hPpred_fin) (prefixProdDenomSum_le_mul_pred m hs)
    rw [ENNReal.toReal_mul] at hlo_real
    have hhi_real := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPm_fin)
      (prefixProdDenomSum_pred_le m hs0)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD_pos.le] at hhi_real
    have hlog_lo := Real.log_le_log hPm_pos hlo_real
    rw [Real.log_mul hC_pos.ne' hPpred_pos.ne'] at hlog_lo
    have hlog_hi := Real.log_le_log hPpred_pos hhi_real
    rw [Real.log_mul hD_pos.ne' hPm_pos.ne'] at hlog_hi
    have hdn_pos : (0 : ℝ) < (d : ℝ) * (n : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr hn)
    have hmul_div : ((m : ℝ) / ((d : ℝ) * (n : ℝ))) *
        (Real.log (prefixProdDenomSum m s).toReal / (m : ℝ)) =
        Real.log (prefixProdDenomSum m s).toReal / ((d : ℝ) * (n : ℝ)) := by
      field_simp [(Nat.cast_pos.mpr hm1).ne', hdn_pos.ne']
    rw [hmul_div, ← sub_div, ← add_div]
    exact ⟨div_le_div_of_nonneg_right (by linarith) hdn_pos.le,
      div_le_div_of_nonneg_right (by linarith) hdn_pos.le⟩
  have ht_logP := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using ht_main.sub (tendsto_const_nhds.div_atTop ht_dn))
    (by simpa using ht_main.add (tendsto_const_nhds.div_atTop ht_dn))
    (hstep.mono fun _ h ↦ h.1) (hstep.mono fun _ h ↦ h.2)
  rw [toReal_gaussSubsystemPressure_cfPotential_eq B hs]
  refine (ht_logP.sub_const ((2 * s - 1) * Real.log B)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hP_pos := ENNReal.toReal_pos (prefixProdDenomSum_pos (linearGap d t n - 1) s).ne'
    (prefixProdDenomSum_ne_top _ hs)
  have hB_pow_pos : 0 < B ^ (-(2 * s - 1) * (d : ℝ) * (n : ℝ)) := Real.rpow_pos_of_pos hB _
  have hdn_ne : (d : ℝ) * (n : ℝ) ≠ 0 :=
    (mul_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr hn)).ne'
  rw [Real.log_mul hP_pos.ne' hB_pow_pos.ne', Real.log_rpow hB]; field_simp [hdn_ne]; ring

/-- Identification `upperLimCritDim d t B = critDim (Ici 1) B` for `1 ≤ d` and `1 < B`. -/
theorem upperLimCritDim_eq_critDim {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {B : ℝ} (hB : 1 < B) :
    upperLimCritDim d t B = critDim (Ici 1) B := by
  have hB_pos : 0 < B := zero_lt_one.trans hB
  rw [upperLimCritDim_def, critDim_def]
  congr 1; ext s; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hs, L, hL, ht⟩
    refine ⟨by linarith, ?_⟩
    have hle0 : (gaussSubsystemPressure (Ici 1) (cfPotential B s)).toReal ≤ 0 :=
      (tendsto_nhds_unique ht (tendsto_log_prefixProdDenomSum_div hd t hB_pos hs)) ▸ hL
    rw [← EReal.coe_toReal (gaussSubsystemPressure_cfPotential_ne_top_of_one_half_lt B hs)
      (gaussSubsystemPressure_ne_bot Subset.rfl nonempty_Ici _), ← EReal.coe_zero,
      EReal.coe_le_coe_iff]
    exact hle0
  · rintro ⟨_, hp⟩
    have hs : 1 / 2 < s := by
      by_contra hle; push Not at hle
      rw [gaussSubsystemPressure_cfPotential_eq_top_of_le_one_half B hle] at hp
      exact (lt_irrefl (⊤ : EReal)) (hp.trans_lt (EReal.coe_lt_top 0))
    exact ⟨hs, (gaussSubsystemPressure (Ici 1) (cfPotential B s)).toReal, EReal.toReal_nonpos hp,
      tendsto_log_prefixProdDenomSum_div hd t hB_pos hs⟩

private lemma ennreal_tsum_ofReal_geom_lt_top (c : ℝ) {r : ℝ} (hc : 0 ≤ c) (hr0 : 0 ≤ r)
    (hr1 : r < 1) : (∑' n : ℕ, ENNReal.ofReal (c * r ^ n)) < ⊤ := by
  let g : ℕ → NNReal := fun n ↦ ⟨c * r ^ n, mul_nonneg hc (pow_nonneg hr0 n)⟩
  have hcoe : (fun n : ℕ ↦ ENNReal.ofReal (c * r ^ n)) = fun n ↦ (g n : ℝ≥0∞) :=
    funext fun n ↦ ENNReal.ofReal_eq_coe_nnreal _
  rw [hcoe, lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable]
  exact NNReal.summable_coe.mp ((summable_geometric_of_lt_one hr0 hr1).mul_left c)

private lemma ennreal_tsum_subtype_lt_top_of_eventually {f : ℕ → ℝ≥0∞} {N N₀ : ℕ}
    (hfin : ∀ n, f n < ⊤) (hle : (∑' n : {n : ℕ // N₀ ≤ n}, f n.1) < ⊤) :
    (∑' n : {n : ℕ // N ≤ n}, f n.1) < ⊤ := by
  classical
  have hbound : (∑' n : {n : ℕ // N ≤ n}, f n.1) ≤
      (∑ m ∈ Finset.range N₀, f m) + ∑' n : {n : ℕ // N₀ ≤ n}, f n.1 := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not s (fun n : {n : ℕ // N ≤ n} ↦ n.1 < N₀)]
    refine add_le_add ?_ ?_
    · rw [← Finset.sum_image (f := f) (g := Subtype.val)
        fun _ _ _ _ h ↦ Subtype.ext h]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun _ _ _ ↦ zero_le
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    · let emb : {n : {n : ℕ // N ≤ n} // n ∈ s.filter (fun n ↦ ¬ n.1 < N₀)} →
          {n : ℕ // N₀ ≤ n} := fun n ↦ ⟨n.1.1, not_lt.mp (Finset.mem_filter.mp n.2).2⟩
      have hemb : Function.Injective emb := fun _ _ h ↦
        Subtype.ext (Subtype.ext (@congrArg {n : ℕ // N₀ ≤ n} ℕ _ _ Subtype.val h))
      rw [← Finset.sum_coe_sort (s.filter (fun n : {n : ℕ // N ≤ n} ↦ ¬ n.1 < N₀))]
      exact (tsum_fintype _).symm.le.trans (ennreal_tsum_le_tsum_of_injective hemb fun _ ↦ le_rfl)
  exact lt_of_le_of_lt hbound
    (ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun m _ ↦ hfin m, hle⟩)

/-- Equivalence of the Section 5 dimensional thresholds `s_0 = s_0'` (`main.tex` L1784–1803)
for `1 ≤ d`, `1 < B`, and any `N : ℕ`. -/
theorem upperLimCritDim_eq_upperSeriesCritDim {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {B : ℝ} (hB : 1 < B)
    (N : ℕ) :
    upperLimCritDim d t B = upperSeriesCritDim d t B N := by
  have hB_pos : 0 < B := zero_lt_one.trans hB
  have hlogB_pos : 0 < Real.log B := Real.log_pos hB
  have h1_mem_lim : (1 : ℝ) ∈ {s : ℝ | 1 / 2 < s ∧ ∃ L ≤ (0 : ℝ), Tendsto (fun n : ℕ ↦
      (1 / ((d : ℝ) * (n : ℝ))) * Real.log ((prefixProdDenomSum (linearGap d t n - 1) s).toReal *
        B ^ (-(2 * s - 1) * (d : ℝ) * (n : ℝ)))) atTop (𝓝 L)} := by
    refine ⟨by norm_num, (gaussSubsystemPressure (Ici 1) (cfPotential B 1)).toReal,
      EReal.toReal_nonpos ?_, tendsto_log_prefixProdDenomSum_div hd t hB_pos (by norm_num)⟩
    rw [gaussSubsystemPressure_cfPotential_eq_add Subset.rfl nonempty_Ici B 1,
      gaussSubsystemPressure_Ici_one_cfPotential_one_one, zero_add, ← EReal.coe_zero,
      EReal.coe_le_coe_iff]
    linarith
  have hs0_gt_half : ∀ {s'}, upperLimCritDim d t B < s' → s' ∈ {s : ℝ | 1 / 2 < s ∧
      (∑' n : {n : ℕ // N ≤ n}, prefixProdDenomSum (linearGap d t n.1 - 1) s ^ n.1 *
        ENNReal.ofReal (B ^ (-(2 * s - 1) * (d : ℝ) * (n.1 : ℝ) ^ 2))) < ⊤} := by
    intro s' hs'
    obtain ⟨s₁, ⟨hs₁_half, L, hL0, ht₁⟩, hs₁_lt⟩ := exists_lt_of_csInf_lt ⟨1, h1_mem_lim⟩ hs'
    have hs'_half : 1 / 2 < s' := hs₁_half.trans hs₁_lt
    refine ⟨hs'_half, ?_⟩
    have hε_pos : 0 < s' - s₁ := sub_pos.mpr hs₁_lt
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht₁.eventually
      (eventually_lt_nhds (lt_of_le_of_lt hL0 (mul_pos hε_pos hlogB_pos))))
    let N₀ : ℕ := max (max N N₁) 1
    let term : ℕ → ℝ≥0∞ := fun n ↦ prefixProdDenomSum (linearGap d t n - 1) s' ^ n *
      ENNReal.ofReal (B ^ (-(2 * s' - 1) * (d : ℝ) * (n : ℝ) ^ 2))
    refine ennreal_tsum_subtype_lt_top_of_eventually (f := term) (N := N) (N₀ := N₀)
      (fun n ↦ ENNReal.mul_lt_top (ENNReal.pow_lt_top (prefixProdDenomSum_lt_top _ hs'_half))
        ENNReal.ofReal_lt_top) ?_
    let r : ℝ := B ^ (-(s' - s₁) * (d : ℝ))
    have hr0 : 0 ≤ r := Real.rpow_nonneg hB_pos.le _
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hB
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hε_pos) (Nat.cast_pos.mpr hd))
    have hgeom : (∑' n : {n : ℕ // N₀ ≤ n}, ENNReal.ofReal (r ^ n.1)) < ⊤ :=
      lt_of_le_of_lt (ennreal_tsum_le_tsum_of_injective Subtype.val_injective fun _ ↦ le_rfl)
        (by simpa using ennreal_tsum_ofReal_geom_lt_top 1 zero_le_one hr0 hr1)
    refine lt_of_le_of_lt (tsum_le_tsum fun n : {n : ℕ // N₀ ≤ n} ↦ ?_) hgeom
    have hn1 : 1 ≤ n.1 := le_trans (le_max_right _ _) n.2
    have hnN₁ : N₁ ≤ n.1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) n.2
    have hdn_pos : (0 : ℝ) < (d : ℝ) * (n.1 : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr hn1)
    have hP₁_pos := ENNReal.toReal_pos (prefixProdDenomSum_pos (linearGap d t n.1 - 1) s₁).ne'
      (prefixProdDenomSum_ne_top _ hs₁_half)
    have hB₁_pos : 0 < B ^ (-(2 * s₁ - 1) * (d : ℝ) * (n.1 : ℝ)) := Real.rpow_pos_of_pos hB_pos _
    have hexp_le : (prefixProdDenomSum (linearGap d t n.1 - 1) s₁).toReal *
        B ^ (-(2 * s₁ - 1) * (d : ℝ) * (n.1 : ℝ)) ≤ B ^ ((s' - s₁) * (d : ℝ) * (n.1 : ℝ)) := by
      have h1 := (hN₁ n.1 hnN₁).le; rw [one_div, inv_mul_eq_div, div_le_iff₀ hdn_pos] at h1
      have h2 := Real.exp_le_exp.mpr h1; rw [Real.exp_log (mul_pos hP₁_pos hB₁_pos)] at h2
      exact h2.trans_eq (by rw [Real.rpow_def_of_pos hB_pos]; congr 1; ring)
    have hanti := ENNReal.toReal_mono (prefixProdDenomSum_ne_top (linearGap d t n.1 - 1) hs₁_half)
      (prefixProdDenomSum_anti (linearGap d t n.1 - 1) hs₁_lt.le)
    have hsingle : (prefixProdDenomSum (linearGap d t n.1 - 1) s').toReal *
        B ^ (-(2 * s' - 1) * (d : ℝ) * (n.1 : ℝ)) ≤ r := by
      have hB_split : B ^ (-(2 * s' - 1) * (d : ℝ) * (n.1 : ℝ)) =
          B ^ (-(2 * s₁ - 1) * (d : ℝ) * (n.1 : ℝ)) *
            B ^ (-2 * (s' - s₁) * (d : ℝ) * (n.1 : ℝ)) := by
        rw [← Real.rpow_add hB_pos]; congr 1; ring
      have h1n : (1 : ℝ) ≤ n.1 := by exact_mod_cast hn1
      calc
        _ ≤ (prefixProdDenomSum (linearGap d t n.1 - 1) s₁).toReal *
              (B ^ (-(2 * s₁ - 1) * (d : ℝ) * (n.1 : ℝ)) *
                B ^ (-2 * (s' - s₁) * (d : ℝ) * (n.1 : ℝ))) :=
            hB_split ▸ mul_le_mul_of_nonneg_right hanti (by positivity)
        _ ≤ B ^ ((s' - s₁) * (d : ℝ) * (n.1 : ℝ)) * B ^ (-2 * (s' - s₁) * (d : ℝ) * (n.1 : ℝ)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg hB_pos.le _)
        _ = B ^ (-(s' - s₁) * (d : ℝ) * (n.1 : ℝ)) := by rw [← Real.rpow_add hB_pos]; congr 1; ring
        _ ≤ r := Real.rpow_le_rpow_of_exponent_le hB.le
            (by nlinarith [mul_pos hε_pos (Nat.cast_pos.mpr hd)])
    dsimp only [term]; rw [prefixProdDenomSum_pow_mul_B_eq hB_pos hs'_half n.1]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hsingle n.1)
  have hser_ne : {s : ℝ | 1 / 2 < s ∧ (∑' n : {n : ℕ // N ≤ n},
      prefixProdDenomSum (linearGap d t n.1 - 1) s ^ n.1 *
        ENNReal.ofReal (B ^ (-(2 * s - 1) * (d : ℝ) * (n.1 : ℝ) ^ 2))) < ⊤}.Nonempty :=
    ⟨upperLimCritDim d t B + 1, hs0_gt_half (by linarith)⟩
  have hle1 : upperSeriesCritDim d t B N ≤ upperLimCritDim d t B :=
    le_of_forall_pos_le_add fun ε hε ↦
      csInf_le (upperSeriesCritDim_bddBelow d t B N) (hs0_gt_half (by linarith))
  have hle2 : upperLimCritDim d t B ≤ upperSeriesCritDim d t B N := by
    by_contra hlt; push Not at hlt
    have hhalf_le : 1 / 2 ≤ upperSeriesCritDim d t B N := le_csInf hser_ne fun _ hs ↦ hs.1.le
    let s : ℝ := (upperSeriesCritDim d t B N + upperLimCritDim d t B) / 2
    have hs_half : 1 / 2 < s := by dsimp [s]; linarith
    have hs_inf_lt : sInf {s : ℝ | 1 / 2 < s ∧ (∑' n : {n : ℕ // N ≤ n},
        prefixProdDenomSum (linearGap d t n.1 - 1) s ^ n.1 *
          ENNReal.ofReal (B ^ (-(2 * s - 1) * (d : ℝ) * (n.1 : ℝ) ^ 2))) < ⊤} < s := by
      rw [← upperSeriesCritDim_def]; dsimp [s]; linarith
    obtain ⟨s₁, hs₁_mem, hs₁_lt⟩ := exists_lt_of_csInf_lt hser_ne hs_inf_lt
    have hser_s : (∑' n : {n : ℕ // N ≤ n},
        prefixProdDenomSum (linearGap d t n.1 - 1) s ^ n.1 *
          ENNReal.ofReal (B ^ (-(2 * s - 1) * (d : ℝ) * (n.1 : ℝ) ^ 2))) < ⊤ :=
      lt_of_le_of_lt (tsum_le_tsum fun n : {n : ℕ // N ≤ n} ↦
        mul_le_mul' (pow_le_pow_left' (prefixProdDenomSum_anti _ hs₁_lt.le) _)
          (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hB.le (by
            have hnn : 0 ≤ (d : ℝ) * (n.1 : ℝ) ^ 2 := by positivity
            nlinarith)))) hs₁_mem.2
    have hlim_pos : 0 < (gaussSubsystemPressure (Ici 1) (cfPotential B s)).toReal := by
      have hp := zero_lt_gaussSubsystemPressure_of_lt_critDim hB.le
        (upperLimCritDim_eq_critDim hd t hB ▸ (by dsimp [s]; linarith : s < upperLimCritDim d t B))
      rwa [← EReal.coe_toReal (gaussSubsystemPressure_cfPotential_ne_top_of_one_half_lt B hs_half)
        (gaussSubsystemPressure_ne_bot Subset.rfl nonempty_Ici _), ← EReal.coe_zero,
        EReal.coe_lt_coe_iff] at hp
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((tendsto_log_prefixProdDenomSum_div hd t hB_pos hs_half).eventually
        (eventually_gt_nhds (half_lt_self hlim_pos)))
    let N₀ : ℕ := max N (max N₁ 1)
    have hge_one : ∀ m : ℕ, N₀ ≤ m → (1 : ℝ≥0∞) ≤
        prefixProdDenomSum (linearGap d t m - 1) s ^ m *
          ENNReal.ofReal (B ^ (-(2 * s - 1) * (d : ℝ) * (m : ℝ) ^ 2)) := by
      intro m hm
      have hm1 : 1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
      have hdn_pos : (0 : ℝ) < (d : ℝ) * (m : ℝ) :=
        mul_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr hm1)
      have hP_pos := ENNReal.toReal_pos (prefixProdDenomSum_pos (linearGap d t m - 1) s).ne'
        (prefixProdDenomSum_ne_top _ hs_half)
      have hB_m_pos : 0 < B ^ (-(2 * s - 1) * (d : ℝ) * (m : ℝ)) := Real.rpow_pos_of_pos hB_pos _
      have hgt := hN₁ m (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm)
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ hdn_pos] at hgt
      have hexp_gt := Real.exp_lt_exp.mpr hgt
      rw [Real.exp_log (mul_pos hP_pos hB_m_pos)] at hexp_gt
      have h1_lt := (Real.one_lt_exp_iff.mpr (mul_pos (half_pos hlim_pos) hdn_pos)).trans hexp_gt
      rw [prefixProdDenomSum_pow_mul_B_eq hB_pos hs_half m, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_pow₀ h1_lt.le)
    have htop_contra : ∀ M : ℕ, (M : ℝ≥0∞) ≤ ∑' n : {n : ℕ // N ≤ n},
        prefixProdDenomSum (linearGap d t n.1 - 1) s ^ n.1 *
          ENNReal.ofReal (B ^ (-(2 * s - 1) * (d : ℝ) * (n.1 : ℝ) ^ 2)) := by
      intro M
      let f : {n : ℕ // N ≤ n} → ℝ≥0∞ := fun n ↦
        prefixProdDenomSum (linearGap d t n.1 - 1) s ^ n.1 *
          ENNReal.ofReal (B ^ (-(2 * s - 1) * (d : ℝ) * (n.1 : ℝ) ^ 2))
      let f_sub : {m : ℕ // m ∈ Finset.Ico N₀ (N₀ + M)} ↪ {n : ℕ // N ≤ n} :=
        ⟨fun m ↦ ⟨m.1, le_trans (le_max_left _ _) (Finset.mem_Ico.mp m.2).1⟩,
          fun _ _ h ↦ Subtype.ext (congrArg (fun x : {n : ℕ // N ≤ n} ↦ x.1) h)⟩
      let S_m : Finset {n : ℕ // N ≤ n} := (Finset.Ico N₀ (N₀ + M)).attach.map f_sub
      calc
        (M : ℝ≥0∞) = ∑ _n ∈ S_m, (1 : ℝ≥0∞) := by
          simp [S_m, Finset.card_map, Finset.card_attach, Nat.card_Ico]
        _ ≤ ∑ n ∈ S_m, f n := Finset.sum_le_sum fun n hn ↦ by
          rcases Finset.mem_map.mp hn with ⟨⟨m, hm⟩, _, rfl⟩
          exact hge_one m (Finset.mem_Ico.mp hm).1
        _ ≤ ∑' n : {n : ℕ // N ≤ n}, f n := sum_le_tsum S_m
    obtain ⟨M, hM⟩ := exists_nat_gt (∑' n : {n : ℕ // N ≤ n},
      prefixProdDenomSum (linearGap d t n.1 - 1) s ^ n.1 *
        ENNReal.ofReal (B ^ (-(2 * s - 1) * (d : ℝ) * (n.1 : ℝ) ^ 2))).toReal
    have hM_le := ENNReal.toReal_mono hser_s.ne (htop_contra M)
    rw [ENNReal.toReal_natCast] at hM_le; linarith
  exact le_antisymm hle2 hle1

/-! ### Main Hausdorff Dimension Upper Bound Theorems -/

/-- Upper bound `dimH (constBaseSet d t B) ≤ ENNReal.ofReal (critDim (Ici 1) B)` for `1 ≤ d`
and `1 < B`. -/
theorem dimH_constBaseSet_le_of_one_lt {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {B : ℝ} (hB : 1 < B) :
    dimH (constBaseSet d t B) ≤ ENNReal.ofReal (critDim (Ici 1) B) := by
  have hB_pos : 0 < B := zero_lt_one.trans hB
  have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg hB.le
  have hs_lt : ∀ s : ℝ, critDim (Ici 1) B < s → s < 1 →
      dimH (constBaseSet d t B) ≤ ENNReal.ofReal s := by
    intro s hs_gt hs1
    have hs0 : 1 / 2 < s := (one_half_lt_critDim hB.le).trans hs_gt
    have hp_rneg : (gaussSubsystemPressure (Ici 1) (cfPotential B s)).toReal < 0 := by
      have hp := gaussSubsystemPressure_lt_zero_of_critDim_lt hB.le hs_gt
      rwa [← EReal.coe_toReal (gaussSubsystemPressure_cfPotential_ne_top_of_one_half_lt B hs0)
        (gaussSubsystemPressure_ne_bot Subset.rfl nonempty_Ici _), ← EReal.coe_zero,
        EReal.coe_lt_coe_iff] at hp
    set r : ℝ := (gaussSubsystemPressure (Ici 1) (cfPotential B s)).toReal / 2
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((tendsto_log_prefixProdDenomSum_div hd t hB_pos hs0).eventually
        (eventually_lt_nhds (by dsimp [r]; linarith :
          (gaussSubsystemPressure (Ici 1) (cfPotential B s)).toReal < r)))
    let A : ℝ := max (2 * (d : ℝ) * Real.log B) 1
    let c : ℝ := (-r) * (d : ℝ)
    have hc_pos : 0 < c := mul_pos (neg_pos.mpr (by dsimp [r]; linarith)) (Nat.cast_pos.mpr hd)
    have ht_decay : Tendsto (fun n : ℕ ↦ A * (n : ℝ) ^ 2 * Real.exp (-c * (n : ℝ)))
        atTop (𝓝 0) := by
      have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc_pos).comp
        tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, Real.rpow_two, mul_assoc, mul_zero] using ht.const_mul A
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (ht_decay.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    have hdn2 : Tendsto (fun n : ℕ ↦ d * n ^ 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun M ↦ ⟨M + 1, fun n hn ↦
        le_trans (by omega : M ≤ n)
          (le_trans (Nat.le_self_pow (by norm_num) n) (Nat.le_mul_of_pos_left _ hd))⟩
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
      (((tendsto_pow_atTop_atTop_of_one_lt hB).comp hdn2).eventually
        (eventually_ge_atTop (Real.exp 1)))
    let N₀ : ℕ := max (max N₁ N₂) (max N₃ 2)
    let ι : ℕ → Type := fun stage ↦
      Σ (n : {n : ℕ // N₀ + stage ≤ n}) (k : {k : ℕ // k ∈ Finset.Icc 1 n.1}),
        {w : Fin (k.1 * linearGap d t n.1 - 1) → Ici (1 : ℕ) //
          blockPrefixProd d t n.1 k.1 w < B ^ (d * n.1 ^ 2)}
    let tile : ∀ stage, ι stage → Set ℝ := fun _ i ↦
      cylinderTailUnion (wordSeq fun j ↦ (i.2.2.1 j).1) (i.2.1.1 * linearGap d t i.1.1 - 1)
        (Nat.ceil (B ^ (d * i.1.1 ^ 2) / blockPrefixProd d t i.1.1 i.2.1.1 i.2.2.1))
    let rad : ℕ → ℝ≥0∞ := fun stage ↦ ENNReal.ofReal (1 / ((stage : ℝ) + 1) ^ 2)
    have hrad : Tendsto rad atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
    let M : ℝ≥0∞ := ∑' n : ℕ, ENNReal.ofReal ((1 / (1 - s)) * (1 / 2 : ℝ) ^ n)
    have hM_ne : M ≠ ⊤ := (ennreal_tsum_ofReal_geom_lt_top (1 / (1 - s))
      (one_div_nonneg.mpr (sub_nonneg.mpr hs1.le)) (by norm_num) (by norm_num)).ne
    refine Dynamics.dimH_le_of_forall_ediam_le_tsum (by linarith : 0 ≤ s) hrad tile hM_ne ?_ ?_ ?_
    · intro stage ⟨⟨n, hn_ge⟩, ⟨k, hk⟩, ⟨w, hw⟩⟩
      have hn_N₀ : N₀ ≤ n := le_trans (Nat.le_add_right N₀ stage) hn_ge
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hm_ge : stage + 1 ≤ k * linearGap d t n - 1 := by
        have hN₀2 : 2 ≤ N₀ := le_trans (le_max_right _ _) (le_max_right _ _)
        have hfn : n ≤ linearGap d t n := by
          rw [linearGap_apply]; have := Nat.mul_le_mul hd (le_refl n); omega
        have hmul : linearGap d t n ≤ k * linearGap d t n := Nat.le_mul_of_pos_left _ hk1
        omega
      have ha : ∀ j, 1 ≤ j → j ≤ k * linearGap d t n - 1 → 1 ≤ wordSeq (fun r ↦ (w r).1) j :=
        fun j _ _ ↦ one_le_wordSeq (fun r ↦ (w r).2) j
      have hM1 : 1 ≤ Nat.ceil (B ^ (d * n ^ 2) / blockPrefixProd d t n k w) :=
        Nat.one_le_ceil_iff.mpr (div_pos (pow_pos hB_pos _) (blockPrefixProd_pos d t n k w))
      refine (ediam_cylinderTailUnion_le ha hM1).trans (ENNReal.ofReal_le_ofReal ?_)
      have hq_ge : (stage : ℝ) + 1 ≤ cfDenSeq (wordSeq fun r ↦ (w r).1)
          (k * linearGap d t n - 1) := by exact_mod_cast hm_ge.trans (le_cfDenSeq ha)
      have hM1r : (1 : ℝ) ≤ Nat.ceil (B ^ (d * n ^ 2) / blockPrefixProd d t n k w) := by
        exact_mod_cast hM1
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    · intro stage x hx
      have hsub := constBaseSet_subset_iUnion_cylinderTailUnion hd t hB (N₀ + stage) hx
      simp only [mem_iUnion, exists_prop] at hsub ⊢
      rcases hsub with ⟨n, hn, k, hk, ⟨w, hw⟩, hxw⟩
      exact ⟨⟨⟨n, hn⟩, ⟨k, hk⟩, ⟨w, hw⟩⟩, hxw⟩
    · intro stage
      rw [tsum_sigma']
      have hn_bound : ∀ n : {n : ℕ // N₀ + stage ≤ n},
          (∑' i : Σ (k : {k : ℕ // k ∈ Finset.Icc 1 n.1}),
            {w : Fin (k.1 * linearGap d t n.1 - 1) → Ici (1 : ℕ) //
              blockPrefixProd d t n.1 k.1 w < B ^ (d * n.1 ^ 2)},
            Metric.ediam (tile stage ⟨n, i⟩) ^ s) ≤
          ENNReal.ofReal ((1 / (1 - s)) * (1 / 2 : ℝ) ^ n.1) := by
        intro ⟨n, hn_ge⟩
        have hn_N₀ : N₀ ≤ n := le_trans (Nat.le_add_right N₀ stage) hn_ge
        have hn1 : 1 ≤ n := le_trans (by omega : 1 ≤ 2)
          (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_N₀)
        have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_N₀
        have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_N₀
        have hnN₃ : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_N₀
        rw [tsum_sigma', tsum_fintype, Finset.univ_eq_attach]; dsimp only [tile]
        rw [Finset.sum_attach (Finset.Icc 1 n) fun k ↦
          ∑' w : {w : Fin (k * linearGap d t n - 1) → Ici (1 : ℕ) //
              blockPrefixProd d t n k w < B ^ (d * n ^ 2)},
            Metric.ediam (cylinderTailUnion (wordSeq fun j ↦ (w.1 j).1)
              (k * linearGap d t n - 1)
              (Nat.ceil (B ^ (d * n ^ 2) / blockPrefixProd d t n k w.1))) ^ s]
        have hE := sum_ediam_cover_E_le hd t hB hs0 hs1 hn1 (hN₃ n hnN₃)
        have hdn_pos : (0 : ℝ) < (d : ℝ) * (n : ℝ) :=
          mul_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr hn1)
        have hP_pos := ENNReal.toReal_pos (prefixProdDenomSum_pos (linearGap d t n - 1) s).ne'
          (prefixProdDenomSum_ne_top _ hs0)
        have hBn_pos : 0 < B ^ (-(2 * s - 1) * (d : ℝ) * (n : ℝ)) := Real.rpow_pos_of_pos hB_pos _
        have hexp_n : (prefixProdDenomSum (linearGap d t n - 1) s).toReal *
            B ^ (-(2 * s - 1) * (d : ℝ) * (n : ℝ)) ≤ Real.exp (r * (d : ℝ) * (n : ℝ)) := by
          have h1 : Real.log ((prefixProdDenomSum (linearGap d t n - 1) s).toReal *
              B ^ (-(2 * s - 1) * (d : ℝ) * (n : ℝ))) ≤ r * ((d : ℝ) * (n : ℝ)) := by
            have hlt := (hN₁ n hnN₁).le; rwa [one_div, inv_mul_eq_div, div_le_iff₀ hdn_pos] at hlt
          have h2 := Real.exp_le_exp.mpr h1
          rw [Real.exp_log (mul_pos hP_pos hBn_pos)] at h2
          exact h2.trans_eq (by rw [mul_assoc])
        have hexp_n_pow := pow_le_pow_left₀ (by positivity) hexp_n n
        rw [← Real.exp_nat_mul] at hexp_n_pow
        have hprod_enn : ENNReal.ofReal (B ^ (-(d : ℝ) * (n : ℝ) ^ 2 * (2 * s - 1))) *
            prefixProdDenomSum (linearGap d t n - 1) s ^ n ≤
            ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) := by
          rw [mul_comm, show -(d : ℝ) * (n : ℝ) ^ 2 * (2 * s - 1) =
              -(2 * s - 1) * (d : ℝ) * (n : ℝ) ^ 2 by ring,
            prefixProdDenomSum_pow_mul_B_eq hB_pos hs0 n]
          exact ENNReal.ofReal_le_ofReal (hexp_n_pow.trans_eq (by congr 1; dsimp [c]; ring))
        have hpref_le : (2 * (d : ℝ) * Real.log B) ^ (n - 1) * (n : ℝ) ^ (2 * n - 1) ≤
            (A * (n : ℝ) ^ 2) ^ n := by
          have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          calc
            _ ≤ A ^ (n - 1) * (n : ℝ) ^ (2 * n) := mul_le_mul
              (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _)
              (pow_le_pow_right₀ h1n (by omega)) (by positivity) (by positivity)
            _ ≤ A ^ n * (n : ℝ) ^ (2 * n) := mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (le_max_right _ _) (Nat.sub_le n 1)) (by positivity)
            _ = (A * (n : ℝ) ^ 2) ^ n := by rw [mul_pow, pow_mul]
        have h1s : 0 ≤ 1 / (1 - s) := one_div_nonneg.mpr (sub_nonneg.mpr hs1.le)
        calc
          _ ≤ ENNReal.ofReal ((1 / (1 - s)) * (2 * (d : ℝ) * Real.log B) ^ (n - 1) *
                (n : ℝ) ^ (2 * n - 1)) * (ENNReal.ofReal (B ^ (-(d : ℝ) * (n : ℝ) ^ 2 *
                  (2 * s - 1))) * prefixProdDenomSum (linearGap d t n - 1) s ^ n) := by
              refine hE.trans_eq ?_; rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal ((1 / (1 - s)) * (2 * (d : ℝ) * Real.log B) ^ (n - 1) *
                (n : ℝ) ^ (2 * n - 1)) * ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hprod_enn zero_le
          _ ≤ ENNReal.ofReal ((1 / (1 - s)) * (1 / 2 : ℝ) ^ n) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              calc
                _ = (1 / (1 - s)) * ((2 * (d : ℝ) * Real.log B) ^ (n - 1) * (n : ℝ) ^ (2 * n - 1) *
                      Real.exp (-c * (n : ℝ) ^ 2)) := by ring
                _ ≤ (1 / (1 - s)) * ((A * (n : ℝ) ^ 2) ^ n * Real.exp (-c * (n : ℝ) ^ 2)) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hpref_le (Real.exp_pos _).le) h1s
                _ = (1 / (1 - s)) * (A * (n : ℝ) ^ 2 * Real.exp (-c * (n : ℝ))) ^ n := by
                    conv_rhs => rw [mul_pow, ← Real.exp_nat_mul]
                    congr 3; ring
                _ ≤ (1 / (1 - s)) * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (by positivity) (hN₂ n hnN₂) n) h1s
      calc
        ∑' n : {n : ℕ // N₀ + stage ≤ n}, _ ≤ ∑' n : {n : ℕ // N₀ + stage ≤ n},
            ENNReal.ofReal ((1 / (1 - s)) * (1 / 2 : ℝ) ^ n.1) := tsum_le_tsum hn_bound
        _ ≤ M := ennreal_tsum_le_tsum_of_injective Subtype.val_injective fun _ ↦ le_rfl
  have hd_ne_top : dimH (constBaseSet d t B) ≠ ⊤ :=
    ((Dynamics.dimH_le_one _).trans_lt ENNReal.one_lt_top).ne
  have hs₀_lt_one : critDim (Ici 1) B < 1 := critDim_lt_one hB
  have hreal_le : (dimH (constBaseSet d t B)).toReal ≤ critDim (Ici 1) B := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let s : ℝ := min ((critDim (Ici 1) B + 1) / 2) (critDim (Ici 1) B + ε)
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hs_lt s
      (lt_min (by linarith) (by linarith)) (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
    rw [ENNReal.toReal_ofReal (le_min (by linarith [critDim_nonneg (Ici 1) B])
      (by linarith [critDim_nonneg (Ici 1) B]))] at htr
    exact htr.trans (min_le_right _ _)
  rw [← ENNReal.ofReal_toReal hd_ne_top]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- Hausdorff dimension upper bound `dimH (constBaseSet d t B) ≤ ENNReal.ofReal (critDim (Ici 1) B)`
for all `1 ≤ d` and `1 ≤ B`. -/
theorem dimH_constBaseSet_le {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    dimH (constBaseSet d t B) ≤ ENNReal.ofReal (critDim (Ici 1) B) := by
  rcases eq_or_lt_of_le hB with rfl | hB1
  · rw [critDim_Ici_one_one, ENNReal.ofReal_one]
    exact Dynamics.dimH_le_one _
  · exact dimH_constBaseSet_le_of_one_lt hd t hB1

end Papers.arxiv_2309_00353
