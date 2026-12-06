module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keiichi Morikuni, Koya Sakakibara, Asuka
   Takatsu, "Error estimate for regularized optimal transport problems via Bregman divergence",
   arXiv:2309.11666, https://arxiv.org/abs/2309.11666. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2309_11666.NormalizationEquivalence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.CantorSet

/-!
# Cantor-Function Counterexample to Almost-Everywhere Finiteness in Subsection 4.1

This module constructs an explicit counterexample under standard Lean axioms showing that the
Subsection 4.1 claim in Morikuni, Sakakibara, and Takatsu (`arXiv:2309.11666`, `main.tex`
lines 1011–1013)—that `(C)` together with `a.e.` finiteness of $q_U, q_W$ on $(0, 1)$ implies
`(C2)` for $C^2$ strictly convex generators—is false without strengthening the finiteness
exception set (e.g., to countable, as in `eqOn_concavityIndex_iff_iteratedDeriv_two`).

## Main declaration

* `Papers.arxiv_2309_11666.exists_isC2PosGen_eqOn_concavityIndex_ae_finite_not_iteratedDeriv_two`:
  using the standard ternary Cantor function $c : \mathbb{R} \to [0, 1]$, the $C^2([0, 1])$
  generators with $U'' = \exp(-c)$ and $W'' = \exp(-2c)$ satisfy `IsC2PosGen U`, `IsC2PosGen W`,
  $q_U = q_W$ everywhere on $(0, 1)$, $q_U, q_W$ finite almost everywhere on $(0, 1)$, yet
  $W'' \neq \lambda U''$ for all $\lambda > 0$.
-/

public section

open Filter Function Set
open scoped BigOperators ENNReal Pointwise Topology

namespace Papers.arxiv_2309_11666

private noncomputable def cantorIter : ℕ → ℝ → ℝ
  | 0, x => max 0 (min 1 x)
  | n + 1, x => (cantorIter n (3 * x) + cantorIter n (3 * x - 2)) / 2

private lemma cantorIter_zero (x : ℝ) : cantorIter 0 x = max 0 (min 1 x) := rfl

private lemma cantorIter_succ (n : ℕ) (x : ℝ) :
    cantorIter (n + 1) x = (cantorIter n (3 * x) + cantorIter n (3 * x - 2)) / 2 := rfl

private lemma cantorIter_nonpos {n : ℕ} {x : ℝ} (hx : x ≤ 0) : cantorIter n x = 0 := by
  induction n generalizing x with
  | zero => simp [cantorIter, hx]
  | succ n ih =>
    simp [cantorIter, ih (by linarith : 3 * x ≤ 0), ih (by linarith : 3 * x - 2 ≤ 0)]

private lemma cantorIter_one_le {n : ℕ} {x : ℝ} (hx : 1 ≤ x) : cantorIter n x = 1 := by
  induction n generalizing x with
  | zero => simp [cantorIter, hx]
  | succ n ih =>
    simp [cantorIter, ih (by linarith : 1 ≤ 3 * x), ih (by linarith : 1 ≤ 3 * x - 2)]

private lemma continuous_cantorIter (n : ℕ) : Continuous (cantorIter n) := by
  induction n with
  | zero =>
    rw [show cantorIter 0 = fun x ↦ max 0 (min 1 x) from funext cantorIter_zero]
    fun_prop
  | succ n ih =>
    rw [show cantorIter (n + 1) =
      fun x ↦ (cantorIter n (3 * x) + cantorIter n (3 * x - 2)) / 2 from
      funext (cantorIter_succ n)]
    fun_prop

private lemma monotone_cantorIter (n : ℕ) : Monotone (cantorIter n) := by
  induction n with
  | zero =>
    intro a b hab
    simp only [cantorIter_zero]
    exact max_le_max_left 0 (min_le_min_left 1 hab)
  | succ n ih =>
    intro a b hab
    exact div_le_div_of_nonneg_right
      (add_le_add (ih (by linarith)) (ih (by linarith))) (by norm_num)

private lemma cantorIter_diff_le (n : ℕ) (x : ℝ) :
    |cantorIter (n + 1) x - cantorIter n x| ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  induction n generalizing x with
  | zero =>
    rw [pow_one, cantorIter_succ, cantorIter_zero x]
    rcases le_or_gt x 0 with h0 | h0
    · rw [cantorIter_nonpos (by linarith : 3 * x ≤ 0),
        cantorIter_nonpos (by linarith : 3 * x - 2 ≤ 0),
        show max 0 (min 1 x) = 0 by simp [h0]]
      norm_num
    · rcases le_or_gt 1 x with h1 | h1
      · rw [cantorIter_one_le (by linarith : 1 ≤ 3 * x),
          cantorIter_one_le (by linarith : 1 ≤ 3 * x - 2),
          show max 0 (min 1 x) = 1 by simp [h1]]
        norm_num
      · have hxmin : max 0 (min 1 x) = x := by
          rw [min_eq_right h1.le, max_eq_right h0.le]
        rw [hxmin]
        rcases le_or_gt x (1 / 3) with h13 | h13
        · have h30 : cantorIter 0 (3 * x - 2) = 0 := cantorIter_nonpos (by linarith)
          have h3 : cantorIter 0 (3 * x) = 3 * x := by
            rw [cantorIter_zero, min_eq_right (by linarith), max_eq_right (by linarith)]
          rw [h3, h30, add_zero, abs_le]; constructor <;> linarith
        · rcases le_or_gt x (2 / 3) with h23 | h23
          · have ha : cantorIter 0 (3 * x) = 1 := cantorIter_one_le (by linarith)
            have hb : cantorIter 0 (3 * x - 2) = 0 := cantorIter_nonpos (by linarith)
            rw [ha, hb, add_zero, abs_le]; constructor <;> linarith
          · have ha : cantorIter 0 (3 * x) = 1 := cantorIter_one_le (by linarith)
            have hb : cantorIter 0 (3 * x - 2) = 3 * x - 2 := by
              rw [cantorIter_zero, min_eq_right (by linarith), max_eq_right (by linarith)]
            rw [ha, hb, abs_le]; constructor <;> linarith
  | succ n ih =>
    rw [cantorIter_succ (n + 1) x, cantorIter_succ n x,
      show (1 / 2 : ℝ) ^ (n + 1 + 1) = (1 / 2 : ℝ) ^ (n + 1) / 2 by ring]
    rcases le_or_gt (3 * x) 1 with h3x | h3x
    · have h1 : cantorIter (n + 1) (3 * x - 2) = 0 := cantorIter_nonpos (by linarith)
      have h2 : cantorIter n (3 * x - 2) = 0 := cantorIter_nonpos (by linarith)
      rw [h1, h2, add_zero, add_zero, ← sub_div, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (ih (3 * x)) two_pos.le
    · have h1 : cantorIter (n + 1) (3 * x) = 1 := cantorIter_one_le h3x.le
      have h2 : cantorIter n (3 * x) = 1 := cantorIter_one_le h3x.le
      rw [h1, h2, show (1 + cantorIter (n + 1) (3 * x - 2)) / 2 -
        (1 + cantorIter n (3 * x - 2)) / 2 =
        (cantorIter (n + 1) (3 * x - 2) - cantorIter n (3 * x - 2)) / 2 by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (ih (3 * x - 2)) two_pos.le

private noncomputable def cantorFun (x : ℝ) : ℝ :=
  cantorIter 0 x + ∑' n : ℕ, (cantorIter (n + 1) x - cantorIter n x)

private lemma summable_half_pow_succ : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
  (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private lemma summable_cantorIter_diff (x : ℝ) :
    Summable (fun n : ℕ ↦ cantorIter (n + 1) x - cantorIter n x) :=
  Summable.of_norm_bounded summable_half_pow_succ fun n ↦ by
    simpa [Real.norm_eq_abs] using cantorIter_diff_le n x

private lemma tendsto_cantorIter (x : ℝ) :
    Tendsto (fun n : ℕ ↦ cantorIter n x) atTop (𝓝 (cantorFun x)) := by
  have hsum := (summable_cantorIter_diff x).hasSum.tendsto_sum_nat
  have hlim := (tendsto_const_nhds (x := cantorIter 0 x)).add hsum
  refine hlim.congr fun n ↦ ?_
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; ring

private lemma continuous_cantorFun : Continuous cantorFun := by
  unfold cantorFun
  refine (continuous_cantorIter 0).add ?_
  refine continuous_tsum (fun n ↦ (continuous_cantorIter (n + 1)).sub (continuous_cantorIter n))
    summable_half_pow_succ fun n x ↦ by
      simpa [Real.norm_eq_abs] using cantorIter_diff_le n x

private lemma monotone_cantorFun : Monotone cantorFun := fun a b hab ↦
  le_of_tendsto_of_tendsto (tendsto_cantorIter a) (tendsto_cantorIter b)
    (Eventually.of_forall fun n ↦ monotone_cantorIter n hab)

private lemma cantorFun_nonpos {x : ℝ} (hx : x ≤ 0) : cantorFun x = 0 :=
  tendsto_nhds_unique (tendsto_cantorIter x)
    (tendsto_const_nhds.congr fun _ ↦ (cantorIter_nonpos hx).symm)

private lemma cantorFun_one_le {x : ℝ} (hx : 1 ≤ x) : cantorFun x = 1 :=
  tendsto_nhds_unique (tendsto_cantorIter x)
    (tendsto_const_nhds.congr fun _ ↦ (cantorIter_one_le hx).symm)

private lemma cantorFun_rec (x : ℝ) :
    cantorFun x = (cantorFun (3 * x) + cantorFun (3 * x - 2)) / 2 := by
  have hlim1 : Tendsto (fun n ↦ cantorIter (n + 1) x) atTop (𝓝 (cantorFun x)) :=
    (tendsto_cantorIter x).comp (tendsto_add_atTop_nat 1)
  have hlim2 : Tendsto (fun n ↦ (cantorIter n (3 * x) + cantorIter n (3 * x - 2)) / 2)
      atTop (𝓝 ((cantorFun (3 * x) + cantorFun (3 * x - 2)) / 2)) :=
    ((tendsto_cantorIter (3 * x)).add (tendsto_cantorIter (3 * x - 2))).div_const 2
  exact tendsto_nhds_unique hlim1 (hlim2.congr fun _ ↦ rfl)

private lemma cantorFun_div_three {x : ℝ} (hx : x ≤ 1) : cantorFun (x / 3) = cantorFun x / 2 := by
  rw [cantorFun_rec (x / 3), show 3 * (x / 3) = x by ring,
    cantorFun_nonpos (by linarith : x - 2 ≤ 0), add_zero]

private lemma cantorFun_middle {x : ℝ} (h1 : 1 / 3 ≤ x) (h2 : x ≤ 2 / 3) :
    cantorFun x = 1 / 2 := by
  rw [cantorFun_rec x, cantorFun_one_le (by linarith), cantorFun_nonpos (by linarith), add_zero]

private lemma one_mem_preCantorSet (m : ℕ) : (1 : ℝ) ∈ preCantorSet m := by
  induction m with
  | zero => simp
  | succ k ihk =>
    rw [preCantorSet_succ, mem_union]
    right; exact ⟨1, ihk, by norm_num⟩

private lemma cantorFun_locally_const_not_mem_cantorSet {x : ℝ} (hx : x ∈ Ioo 0 1)
    (hxC : x ∉ cantorSet) : ∃ δ > 0, ∀ y, |y - x| < δ → cantorFun y = cantorFun x := by
  rw [cantorSet, mem_iInter] at hxC
  push Not at hxC
  obtain ⟨n, hn⟩ := hxC
  suffices h : ∀ m : ℕ, ∀ z ∈ Icc (0 : ℝ) 1, z ∉ preCantorSet m →
      ∃ δ > 0, ∀ y, |y - z| < δ → cantorFun y = cantorFun z from
    h n x (Ioo_subset_Icc_self hx) hn
  intro m
  induction m with
  | zero => intro z hz hnot; exact absurd hz hnot
  | succ m ih =>
    intro z hz hnot
    rw [preCantorSet_succ, mem_union, not_or] at hnot
    rcases lt_trichotomy z (1 / 3) with h13 | rfl | h13
    · have hz' : 3 * z ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith⟩
      have hnot' : 3 * z ∉ preCantorSet m := fun hmem ↦ hnot.1 ⟨3 * z, hmem, by ring⟩
      obtain ⟨δ, hδ, hconst⟩ := ih (3 * z) hz' hnot'
      refine ⟨min (δ / 3) (1 / 3 - z), lt_min (by linarith) (by linarith), fun y hy ↦ ?_⟩
      have hy1 : y ≤ 1 / 3 := by linarith [(abs_lt.mp hy).2, min_le_right (δ / 3) (1 / 3 - z)]
      have hy3 : |3 * y - 3 * z| < δ := by
        rw [show 3 * y - 3 * z = 3 * (y - z) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        linarith [(lt_min_iff.mp hy).1]
      rw [cantorFun_rec y, cantorFun_rec z, hconst (3 * y) hy3,
        cantorFun_nonpos (by linarith : 3 * y - 2 ≤ 0),
        cantorFun_nonpos (by linarith : 3 * z - 2 ≤ 0)]
    · exact absurd ⟨1, one_mem_preCantorSet m, by norm_num⟩ hnot.1
    · rcases lt_trichotomy z (2 / 3) with h23 | rfl | h23
      · refine ⟨min (z - 1 / 3) (2 / 3 - z), lt_min (by linarith) (by linarith), fun y hy ↦ ?_⟩
        have hy_ab := abs_lt.mp hy
        have hy1 : 1 / 3 ≤ y := by linarith [min_le_left (z - 1 / 3) (2 / 3 - z)]
        have hy2 : y ≤ 2 / 3 := by linarith [min_le_right (z - 1 / 3) (2 / 3 - z)]
        rw [cantorFun_middle hy1 hy2, cantorFun_middle h13.le h23.le]
      · exact absurd ⟨0, zero_mem_preCantorSet m, by norm_num⟩ hnot.2
      · have hz' : 3 * z - 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hz.2]⟩
        have hnot' : 3 * z - 2 ∉ preCantorSet m := fun hmem ↦ hnot.2 ⟨3 * z - 2, hmem, by ring⟩
        obtain ⟨δ, hδ, hconst⟩ := ih (3 * z - 2) hz' hnot'
        refine ⟨min (δ / 3) (z - 2 / 3), lt_min (by linarith) (by linarith), fun y hy ↦ ?_⟩
        have hy1 : 2 / 3 ≤ y := by linarith [(abs_lt.mp hy).1, min_le_right (δ / 3) (z - 2 / 3)]
        have hy3 : |(3 * y - 2) - (3 * z - 2)| < δ := by
          rw [show (3 * y - 2) - (3 * z - 2) = 3 * (y - z) by ring, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          linarith [(lt_min_iff.mp hy).1]
        rw [cantorFun_rec y, cantorFun_rec z, hconst (3 * y - 2) hy3,
          cantorFun_one_le (by linarith : 1 ≤ 3 * y),
          cantorFun_one_le (by linarith : 1 ≤ 3 * z)]

private lemma volume_cantorSet_eq_zero : MeasureTheory.volume cantorSet = 0 := by
  have hpre : ∀ n : ℕ, MeasureTheory.volume (preCantorSet n) ≤ (2 / 3 : ENNReal) ^ n := by
    intro n
    induction n with
    | zero => simp [preCantorSet_zero]
    | succ n ih =>
      rw [preCantorSet_succ]
      have h1 : (· / 3) '' preCantorSet n = (3⁻¹ : ℝ) • preCantorSet n := by
        ext y; simp [mem_smul_set, div_eq_inv_mul]
      have h2 : (fun x ↦ (2 + x) / 3) '' preCantorSet n =
          (2 / 3 : ℝ) +ᵥ ((3⁻¹ : ℝ) • preCantorSet n) := by
        ext y; simp only [mem_image, mem_vadd_set, mem_smul_set, vadd_eq_add]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨x / 3, ⟨x, hx, by simp [div_eq_inv_mul]⟩, by ring⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by simp [div_eq_inv_mul]; ring⟩
      have hm1 : MeasureTheory.volume ((3⁻¹ : ℝ) • preCantorSet n) =
          (3 : ENNReal)⁻¹ * MeasureTheory.volume (preCantorSet n) := by
        rw [MeasureTheory.Measure.addHaar_smul, Module.finrank_self, pow_one,
          abs_of_pos (by norm_num : (0 : ℝ) < 3⁻¹), ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_ofNat]
      have hm2 : MeasureTheory.volume ((2 / 3 : ℝ) +ᵥ ((3⁻¹ : ℝ) • preCantorSet n)) =
          (3 : ENNReal)⁻¹ * MeasureTheory.volume (preCantorSet n) := by
        rw [MeasureTheory.measure_vadd, hm1]
      calc MeasureTheory.volume ((· / 3) '' preCantorSet n ∪
              (fun x ↦ (2 + x) / 3) '' preCantorSet n)
          ≤ MeasureTheory.volume ((· / 3) '' preCantorSet n) +
              MeasureTheory.volume ((fun x ↦ (2 + x) / 3) '' preCantorSet n) :=
            MeasureTheory.measure_union_le _ _
        _ = (2 / 3 : ENNReal) * MeasureTheory.volume (preCantorSet n) := by
            rw [h1, h2, hm1, hm2, ← add_mul]
            congr 1; rw [← two_mul]; rfl
        _ ≤ (2 / 3 : ENNReal) * (2 / 3 : ENNReal) ^ n :=
            mul_le_mul_right ih _
        _ = (2 / 3 : ENNReal) ^ (n + 1) := by ring
  have htend : Tendsto (fun n : ℕ ↦ (2 / 3 : ENNReal) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (by rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num)
  refine le_antisymm ?_ bot_le
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall fun n ↦
    (MeasureTheory.measure_mono (Set.iInter_subset preCantorSet n)).trans (hpre n))

private lemma cantorFun_of_mem_cantorSet {x : ℝ} (hx : x ∈ cantorSet) :
    cantorFun x = ∑' i : ℕ, if (cantorToBinary x).get i then (1 / 2 : ℝ) ^ (i + 1) else 0 := by
  let b : ℕ → ℝ := fun i ↦ if (cantorToBinary x).get i then (1 / 2 : ℝ) ^ (i + 1) else 0
  have hb_sum : Summable b :=
    summable_half_pow_succ.of_nonneg_of_le
      (fun n ↦ by dsimp [b]; split_ifs <;> [exact pow_nonneg (by norm_num) _; exact le_rfl])
      (fun n ↦ by dsimp [b]; split_ifs <;> [exact le_rfl; exact pow_nonneg (by norm_num) _])
  have hstep : ∀ n : ℕ, ∀ z ∈ cantorSet,
      |cantorFun z - ∑ i ∈ Finset.range n,
          if (cantorToBinary z).get i then (1 / 2 : ℝ) ^ (i + 1) else 0| ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      intro z hz
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero]
      have hz01 := cantorSet_subset_unitInterval hz
      have h0 : 0 ≤ cantorFun z :=
        (cantorFun_nonpos le_rfl).symm.trans_le (monotone_cantorFun hz01.1)
      have h1 : cantorFun z ≤ 1 :=
        (monotone_cantorFun hz01.2).trans (cantorFun_one_le le_rfl).le
      rw [abs_of_nonneg h0]; exact h1
    | succ n ih =>
      intro z hz
      have hstep_mem : cantorStep z ∈ cantorSet := cantorStep_mem_cantorSet hz
      have hih := ih (cantorStep z) hstep_mem
      have hz01 := cantorSet_subset_unitInterval hz
      have hbin0 : (cantorToBinary z).get 0 = if z ∈ Icc 0 (1 / 3) then false else true := rfl
      have hbin_succ : ∀ i : ℕ, (cantorToBinary z).get (i + 1) =
          (cantorToBinary (cantorStep z)).get i := fun i ↦ by
        have hit : ∀ m : ℕ, (Stream'.iterate cantorStep z).get (m + 1) =
            (Stream'.iterate cantorStep (cantorStep z)).get m := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm => exact congrArg cantorStep ihm
        simp [cantorToBinary, cantorSequence, hit i]
      rw [Finset.sum_range_succ']
      simp only [hbin_succ, zero_add]
      have hpre1 : z ∈ preCantorSet 1 := Set.mem_iInter.mp hz 1
      by_cases hz13 : z ≤ 1 / 3
      · have hmem13 : z ∈ Icc (0 : ℝ) (1 / 3) := ⟨hz01.1, hz13⟩
        have hstep_eq : cantorStep z = 3 * z := by
          unfold cantorStep; exact ite_eq_left_of_eq_true _ _ (eq_true hmem13)
        have hfun_eq : cantorFun z = cantorFun (cantorStep z) / 2 := by
          have h0 : cantorFun (3 * z - 2) = 0 := cantorFun_nonpos (by linarith [hmem13.2])
          rw [hstep_eq, cantorFun_rec z, h0, add_zero]
        have hbin0' : (cantorToBinary z).get 0 = false := by
          rw [hbin0]; exact ite_eq_left_of_eq_true _ _ (eq_true hmem13)
        simp only [hbin0', ↓reduceIte, Bool.false_eq_true, add_zero, hfun_eq]
        have hsum_half : (∑ x ∈ Finset.range n,
            if (cantorToBinary (cantorStep z)).get x = true then (1 / 2 : ℝ) ^ (x + 1 + 1)
            else 0) =
            (∑ x ∈ Finset.range n,
              if (cantorToBinary (cantorStep z)).get x = true then (1 / 2 : ℝ) ^ (x + 1)
              else 0) / 2 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
        rw [hsum_half, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          pow_succ, mul_one_div]
        exact div_le_div_of_nonneg_right hih (by norm_num : (0 : ℝ) ≤ 2)
      · have hz23 : 2 / 3 ≤ z := by
          rw [preCantorSet_succ, preCantorSet_zero, mem_union] at hpre1
          rcases hpre1 with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
          · exact absurd (by linarith [hu.2] : u / 3 ≤ 1 / 3) hz13
          · linarith [hu.1]
        have hmem13 : z ∉ Icc (0 : ℝ) (1 / 3) := fun h ↦ hz13 h.2
        have hstep_eq : cantorStep z = 3 * z - 2 := by
          unfold cantorStep; exact ite_eq_right_of_eq_false _ _ (eq_false hmem13)
        have hfun_eq : cantorFun z = (1 + cantorFun (cantorStep z)) / 2 := by
          rw [hstep_eq, cantorFun_rec z, cantorFun_one_le (by linarith)]
        have hbin0' : (cantorToBinary z).get 0 = true := by
          rw [hbin0]; exact ite_eq_right_of_eq_false _ _ (eq_false hmem13)
        simp only [hbin0', ↓reduceIte, pow_one, hfun_eq]
        have hsum_half : (∑ x ∈ Finset.range n,
            if (cantorToBinary (cantorStep z)).get x = true then (1 / 2 : ℝ) ^ (x + 1 + 1)
            else 0) + (1 / 2 : ℝ) =
            (1 + ∑ x ∈ Finset.range n,
              if (cantorToBinary (cantorStep z)).get x = true then (1 / 2 : ℝ) ^ (x + 1)
              else 0) / 2 := by
          rw [add_div, add_comm (1 / 2 : ℝ), Finset.sum_div]; congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
        rw [hsum_half, show (1 + cantorFun (cantorStep z)) / 2 -
          (1 + ∑ x ∈ Finset.range n,
            if (cantorToBinary (cantorStep z)).get x = true then (1 / 2 : ℝ) ^ (x + 1)
            else 0) / 2 =
          (cantorFun (cantorStep z) - ∑ x ∈ Finset.range n,
            if (cantorToBinary (cantorStep z)).get x = true then (1 / 2 : ℝ) ^ (x + 1)
            else 0) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          pow_succ, mul_one_div]
        exact div_le_div_of_nonneg_right hih (by norm_num : (0 : ℝ) ≤ 2)
  have htend_s : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, b i) atTop (𝓝 (∑' i, b i)) :=
    hb_sum.hasSum.tendsto_sum_nat
  have htend_z : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, b i) atTop (𝓝 (cantorFun x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    simpa [b, Real.norm_eq_abs, abs_sub_comm] using hstep n x hx
  exact tendsto_nhds_unique htend_z htend_s

private lemma upperRightDini_cantorFun_eq_zero_or_top {r : ℝ} (hr : r ∈ Ioo 0 1) :
    limsup (fun h ↦ (((cantorFun (r + h) - cantorFun r) / h : ℝ) : EReal)) (𝓝[>] 0) = 0 ∨
    limsup (fun h ↦ (((cantorFun (r + h) - cantorFun r) / h : ℝ) : EReal)) (𝓝[>] 0) = ⊤ := by
  by_cases hrC : r ∈ cantorSet
  · let b : ℕ → Bool := (cantorToBinary r).get
    have hr_dig : r = Real.ofDigits (fun i ↦ cond (b i) (2 : Fin 3) 0) :=
      (ofDigits_cantorToTernary hrC).symm
    have hsum_c : ∀ f : ℕ → Bool,
        Summable (fun i : ℕ ↦ if f i then (1 / 2 : ℝ) ^ (i + 1) else 0) := fun f ↦
      summable_half_pow_succ.of_nonneg_of_le
        (fun n ↦ by split_ifs <;> [exact pow_nonneg (by norm_num) _; exact le_rfl])
        (fun n ↦ by split_ifs <;> [exact le_rfl; exact pow_nonneg (by norm_num) _])
    by_cases hfin : ∃ N : ℕ, ∀ i ≥ N, b i = true
    · obtain ⟨N, hN⟩ := hfin
      have hnot_all : ∃ i : ℕ, b i = false := by
        by_contra hall; push Not at hall
        have hall' : ∀ i, b i = true := fun i ↦ Bool.eq_true_of_ne_false (hall i)
        have h1 : r = 1 := by
          rw [hr_dig]
          simpa [hall'] using Real.ofDigits_const_last_eq_one' (b := 3) (by norm_num)
        linarith [hr.2]
      have hlast : ∃ k : ℕ, b k = false ∧ ∀ i > k, b i = true := by
        let S : Finset ℕ := (Finset.range N).filter fun i ↦ b i = false
        have hSne : S.Nonempty := by
          obtain ⟨i, hi⟩ := hnot_all
          have hiN : i < N := by
            by_contra hge
            exact absurd (hN i (not_lt.mp hge)) (by simp [hi])
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiN, hi⟩⟩
        let k := S.max' hSne
        have hk_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
        refine ⟨k, hk_mem.2, fun i hik ↦ ?_⟩
        by_cases hiN : i < N
        · by_contra hne
          have hbf : b i = false := Bool.eq_false_iff.mpr (by simpa using hne)
          have hle := Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiN, hbf⟩)
          omega
        · exact hN i (not_lt.mp hiN)
      obtain ⟨k, hbk, hk_gt⟩ := hlast
      let b' : ℕ → Bool := fun i ↦ if i < k then b i else if i = k then true else false
      let y : ℝ := Real.ofDigits (fun i ↦ cond (b' i) (2 : Fin 3) 0)
      have hyC : y ∈ cantorSet := ofDigits_bool_to_fin_three_mem_cantorSet b'
      have hy_bin : (cantorToBinary y).get = b' :=
        cantorSetEquivNatToBool.right_inv b'
      have hy_gt : r < y := by
        have hr_split :=
          Real.ofDigits_eq_sum_add_ofDigits (fun i ↦ cond (b i) (2 : Fin 3) 0) (k + 1)
        have hy_split :=
          Real.ofDigits_eq_sum_add_ofDigits (fun i ↦ cond (b' i) (2 : Fin 3) 0) (k + 1)
        dsimp only [y]
        rw [hr_dig, hr_split, hy_split]
        have hsum_eq : ∑ i ∈ Finset.range (k + 1),
            Real.ofDigitsTerm (fun i ↦ cond (b' i) (2 : Fin 3) 0) i =
            (∑ i ∈ Finset.range (k + 1),
              Real.ofDigitsTerm (fun i ↦ cond (b i) (2 : Fin 3) 0) i) +
            2 * ((3 : ℝ) ^ (k + 1))⁻¹ := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hp : ∑ i ∈ Finset.range k,
              Real.ofDigitsTerm (fun i ↦ cond (b' i) (2 : Fin 3) 0) i =
              ∑ i ∈ Finset.range k,
              Real.ofDigitsTerm (fun i ↦ cond (b i) (2 : Fin 3) 0) i :=
            Finset.sum_congr rfl fun i hi ↦ by
              have hik : i < k := Finset.mem_range.mp hi
              have hbi : b' i = b i := by dsimp [b']; simp [hik]
              simp only [Real.ofDigitsTerm]; rw [hbi]
          rw [hp]; simp [b', hbk, Real.ofDigitsTerm]
        have htail_r : Real.ofDigits (fun i ↦ cond (b (i + (k + 1))) (2 : Fin 3) 0) = 1 := by
          simpa [show ∀ i, b (i + (k + 1)) = true from fun i ↦ hk_gt _ (by omega)] using
            Real.ofDigits_const_last_eq_one' (b := 3) (by norm_num)
        have htail_y : Real.ofDigits (fun i ↦ cond (b' (i + (k + 1))) (2 : Fin 3) 0) = 0 := by
          simp [b', Real.ofDigits, Real.ofDigitsTerm, show ∀ i, ¬ (i + (k + 1) < k) by omega,
            show ∀ i, i + (k + 1) ≠ k by omega]
        rw [hsum_eq, htail_r, htail_y, mul_zero, mul_one, add_zero]
        have hpos : (0 : ℝ) < ((3 : ℝ) ^ (k + 1))⁻¹ := by positivity
        linarith
      have hfun_eq : cantorFun y = cantorFun r := by
        rw [cantorFun_of_mem_cantorSet hrC, cantorFun_of_mem_cantorSet hyC, hy_bin]
        rw [← (hsum_c b).sum_add_tsum_nat_add (k + 1),
          ← (hsum_c b').sum_add_tsum_nat_add (k + 1)]
        have hsum_k : ∑ i ∈ Finset.range (k + 1), (if b' i then (1 / 2 : ℝ) ^ (i + 1) else 0) =
            (∑ i ∈ Finset.range (k + 1), (if b i then (1 / 2 : ℝ) ^ (i + 1) else 0)) +
              (1 / 2 : ℝ) ^ (k + 1) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hp : ∑ i ∈ Finset.range k, (if b' i then (1 / 2 : ℝ) ^ (i + 1) else 0) =
              ∑ i ∈ Finset.range k, (if b i then (1 / 2 : ℝ) ^ (i + 1) else 0) :=
            Finset.sum_congr rfl fun i hi ↦ by simp [b', Finset.mem_range.mp hi]
          rw [hp]; simp [b', hbk]
        have htail_r : ∑' i : ℕ, (if b (i + (k + 1)) then (1 / 2 : ℝ) ^ (i + (k + 1) + 1) else 0) =
            (1 / 2 : ℝ) ^ (k + 1) := by
          have h1 : ∀ i : ℕ, (if b (i + (k + 1)) then (1 / 2 : ℝ) ^ (i + (k + 1) + 1) else 0) =
              (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (i + 1) := fun i ↦ by
            rw [ite_eq_left_iff.mpr fun h ↦ absurd (hk_gt _ (by omega)) h]; ring
          simp_rw [h1, tsum_mul_left]
          have hone : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1)) = 1 := by
            calc ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1)
                = ∑' i : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i := tsum_congr fun i ↦ pow_succ' _ _
              _ = (1 / 2 : ℝ) * ∑' i : ℕ, (1 / 2 : ℝ) ^ i := tsum_mul_left
              _ = 1 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
          rw [hone, mul_one]
        have htail_y : ∑' i : ℕ, (if b' (i + (k + 1)) then (1 / 2 : ℝ) ^ (i + (k + 1) + 1) else 0) =
            0 := by
          simp [b', show ∀ i, ¬ (i + (k + 1) < k) by omega, show ∀ i, i + (k + 1) ≠ k by omega]
        rw [hsum_k, htail_r, htail_y]; ring
      left
      have hev : (fun h ↦ (((cantorFun (r + h) - cantorFun r) / h : ℝ) : EReal)) =ᶠ[𝓝[>] 0]
          fun _ ↦ (0 : EReal) := by
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hy_gt)] with h hh
        have hle : cantorFun (r + h) ≤ cantorFun y := monotone_cantorFun (by linarith [hh.2])
        have hge : cantorFun r ≤ cantorFun (r + h) := monotone_cantorFun (by linarith [hh.1])
        have heq0 : cantorFun (r + h) = cantorFun r := le_antisymm (hfun_eq ▸ hle) hge
        simp [heq0]
      rw [limsup_congr hev, limsup_const]
    · right
      push Not at hfin
      rw [eq_top_iff]
      refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
      have hreal : ∃ M : ℝ, (a : EReal) ≤ (M : EReal) := by
        induction a with
        | bot => exact ⟨0, bot_le⟩
        | top => exact absurd ha (lt_irrefl ⊤)
        | coe x => exact ⟨x, le_rfl⟩
      obtain ⟨M, hMa⟩ := hreal
      refine hMa.trans (le_limsup_of_frequently_le ?_ ⟨⊤, Eventually.of_forall fun _ ↦ le_top⟩)
      rw [Filter.frequently_iff]
      intro s hs
      obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp hs
      have h32 : ∃ k : ℕ, ((3 : ℝ) ^ k)⁻¹ < ε ∧ M < (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ k := by
        have ht1 : Tendsto (fun k : ℕ ↦ (1 / 3 : ℝ) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have ht2 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ k) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop (by norm_num)
        obtain ⟨k, hk1, hk2⟩ := ((ht1.eventually (gt_mem_nhds hε_pos)).and
          (ht2.eventually (eventually_gt_atTop M))).exists
        refine ⟨k, ?_, hk2⟩
        simpa [one_div, inv_pow] using hk1
      obtain ⟨k₀, hk₀_eps, hk₀_M⟩ := h32
      obtain ⟨j₀, hj₀_ge, hbj₀⟩ := hfin k₀
      let b' : ℕ → Bool := fun i ↦ if i < j₀ then b i else true
      let x' : ℝ := Real.ofDigits (fun i ↦ cond (b' i) (2 : Fin 3) 0)
      have hx'C : x' ∈ cantorSet := ofDigits_bool_to_fin_three_mem_cantorSet b'
      have hx'_bin : (cantorToBinary x').get = b' :=
        cantorSetEquivNatToBool.right_inv b'
      have hdiff_x : x' - r =
          ∑' i : ℕ, (Real.ofDigitsTerm (fun i ↦ cond (b' i) (2 : Fin 3) 0) i -
            Real.ofDigitsTerm (fun i ↦ cond (b i) (2 : Fin 3) 0) i) := by
        dsimp only [x']
        rw [hr_dig, Real.ofDigits, Real.ofDigits,
          ← Real.summable_ofDigitsTerm.tsum_sub Real.summable_ofDigitsTerm]
      have hsum_diff : Summable (fun i : ℕ ↦
          Real.ofDigitsTerm (fun i ↦ cond (b' i) (2 : Fin 3) 0) i -
            Real.ofDigitsTerm (fun i ↦ cond (b i) (2 : Fin 3) 0) i) :=
        Real.summable_ofDigitsTerm.sub Real.summable_ofDigitsTerm
      have hx'_gt : 0 < x' - r := by
        rw [hdiff_x]
        have hterm_nn : ∀ i : ℕ, 0 ≤
            Real.ofDigitsTerm (fun i ↦ cond (b' i) (2 : Fin 3) 0) i -
              Real.ofDigitsTerm (fun i ↦ cond (b i) (2 : Fin 3) 0) i := fun i ↦ by
          simp only [Real.ofDigitsTerm]
          by_cases hi : i < j₀
          · have hbi : b' i = b i := by dsimp [b']; simp [hi]
            rw [hbi, sub_self]
          · have hbi' : b' i = true := by dsimp [b']; simp [hi]
            rw [hbi']
            cases hbi : b i <;> simp
        have hj₀_pos : 0 <
            Real.ofDigitsTerm (fun i ↦ cond (b' i) (2 : Fin 3) 0) j₀ -
              Real.ofDigitsTerm (fun i ↦ cond (b i) (2 : Fin 3) 0) j₀ := by
          simp [b', hbj₀, Real.ofDigitsTerm]
        exact lt_of_lt_of_le hj₀_pos (hsum_diff.le_tsum j₀ fun i _ ↦ hterm_nn i)
      have hx'_le : x' - r ≤ ((3 : ℝ) ^ j₀)⁻¹ := by
        have habs := Real.abs_ofDigits_sub_ofDigits_le
          (x := fun i ↦ cond (b' i) (2 : Fin 3) 0)
          (y := fun i ↦ cond (b i) (2 : Fin 3) 0) (n := j₀) fun i hi ↦ by simp [b', hi]
        exact (le_abs_self (x' - r)).trans (by simpa [x', hr_dig] using habs)
      have hx'_mem_s : x' - r ∈ s := by
        refine hε ⟨?_, hx'_gt⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx'_gt]
        calc x' - r ≤ ((3 : ℝ) ^ j₀)⁻¹ := hx'_le
          _ ≤ ((3 : ℝ) ^ k₀)⁻¹ := by
              rw [inv_le_inv₀ (by positivity) (by positivity)]
              exact pow_le_pow_right₀ (by norm_num) hj₀_ge
          _ < ε := hk₀_eps
      have hdiff_c : (1 / 2 : ℝ) ^ (j₀ + 1) ≤ cantorFun x' - cantorFun r := by
        rw [cantorFun_of_mem_cantorSet hrC, cantorFun_of_mem_cantorSet hx'C, hx'_bin]
        rw [← (hsum_c b').tsum_sub (hsum_c b)]
        have hterm_nn : ∀ i : ℕ, 0 ≤ (if b' i then (1 / 2 : ℝ) ^ (i + 1) else 0) -
            (if b i then (1 / 2 : ℝ) ^ (i + 1) else 0) := fun i ↦ by
          by_cases hi : i < j₀
          · have hbi : b' i = b i := by dsimp [b']; simp [hi]
            rw [hbi, sub_self]
          · have hbi' : b' i = true := by dsimp [b']; simp [hi]
            rw [hbi']
            cases hbi : b i <;> simp
        have hj₀_term : (1 / 2 : ℝ) ^ (j₀ + 1) =
            (if b' j₀ then (1 / 2 : ℝ) ^ (j₀ + 1) else 0) -
              (if b j₀ then (1 / 2 : ℝ) ^ (j₀ + 1) else 0) := by
          simp [b', hbj₀]
        rw [hj₀_term]
        exact ((hsum_c b').sub (hsum_c b)).le_tsum j₀ fun i _ ↦ hterm_nn i
      have hquot_gt : ((M : ℝ) : EReal) ≤
          (((cantorFun (r + (x' - r)) - cantorFun r) / (x' - r) : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff, add_sub_cancel]
        have h1 : (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ j₀ ≤ (cantorFun x' - cantorFun r) / (x' - r) := by
          calc (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ j₀ = (1 / 2 : ℝ) ^ (j₀ + 1) / ((3 : ℝ) ^ j₀)⁻¹ := by
                rw [pow_succ', div_inv_eq_mul, div_pow, one_div, inv_pow, div_eq_mul_inv]; ring
            _ ≤ (cantorFun x' - cantorFun r) / (x' - r) :=
                div_le_div₀ ((pow_nonneg (by norm_num) _).trans hdiff_c) hdiff_c hx'_gt hx'_le
        have hpow_ge : (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ k₀ ≤ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ j₀ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj₀_ge) (by norm_num)
        linarith
      exact ⟨x' - r, hx'_mem_s, hquot_gt⟩
  · left
    obtain ⟨δ, hδ, hconst⟩ := cantorFun_locally_const_not_mem_cantorSet hr hrC
    have hev : (fun h ↦ (((cantorFun (r + h) - cantorFun r) / h : ℝ) : EReal)) =ᶠ[𝓝[>] 0]
        fun _ ↦ (0 : EReal) := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
      have heq : cantorFun (r + h) = cantorFun r :=
        hconst (r + h) (by simpa [abs_of_pos hh.1] using hh.2)
      simp [heq]
    rw [limsup_congr hev, limsup_const]

private lemma exists_isC2PosGen_of_continuous_pos {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ x : ℝ, 0 < g x) :
    ∃ V : ℝ → ℝ, IsC2PosGen V ∧ ∀ x : ℝ, iteratedDeriv 2 V x = g x := by
  let u : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hu_diff : Differentiable ℝ u := fun t ↦ (hu_deriv t).differentiableAt
  have hdu : deriv u = g := funext fun t ↦ (hu_deriv t).deriv
  have hu_cd1 : ContDiff ℝ 1 u := contDiff_one_iff_deriv.mpr ⟨hu_diff, hdu ▸ hg_cont⟩
  have hu_cont : Continuous u := hu_diff.continuous
  let V : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, u t
  have hV_deriv : ∀ r : ℝ, HasDerivAt V (u r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right (hu_cont.intervalIntegrable 0 r)
      (hu_cont.stronglyMeasurableAtFilter _ _) hu_cont.continuousAt
  have hV_diff : Differentiable ℝ V := fun r ↦ (hV_deriv r).differentiableAt
  have hdV : deriv V = u := funext fun r ↦ (hV_deriv r).deriv
  have hV_cd2 : ContDiff ℝ 2 V := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨hV_diff, by simp, by simpa [hdV] using hu_cd1⟩
  have hiter : ∀ x : ℝ, iteratedDeriv 2 V x = g x := fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdV, hdu]
  refine ⟨V, ⟨hV_cd2.continuous.continuousOn, (hV_cd2.of_le (by norm_num)).contDiffOn,
    hV_cd2.contDiffOn, fun r _ ↦ ?_⟩, hiter⟩
  rw [hiter r]; exact hg_pos r

private lemma concavityIndex_exp_cantor {V : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hiter : ∀ x : ℝ, iteratedDeriv 2 V x = Real.exp (-α * cantorFun x))
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    (concavityIndex V r = 0 ↔
      limsup (fun h ↦ (((cantorFun (r + h) - cantorFun r) / h : ℝ) : EReal)) (𝓝[>] 0) = 0) ∧
    (concavityIndex V r = ⊤ ↔
      limsup (fun h ↦ (((cantorFun (r + h) - cantorFun r) / h : ℝ) : EReal)) (𝓝[>] 0) = ⊤) := by
  let c : ℝ := cantorFun r
  let y₀ : ℝ := α * c
  let Φ : ℝ → ℝ := fun y ↦ if y = y₀ then Real.exp y₀ else (Real.exp y - Real.exp y₀) / (y - y₀)
  have hΦ_cont : ContinuousAt Φ y₀ := by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hexp := Metric.tendsto_nhds.mp (Real.hasDerivAt_exp y₀).tendsto_slope ε hε
    rw [eventually_nhdsWithin_iff] at hexp
    obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp hexp
    refine Metric.eventually_nhds_iff.mpr ⟨η, hη_pos, fun y hy ↦ ?_⟩
    by_cases hy0 : y = y₀
    · simp [Φ, hy0, hε]
    · simpa [Φ, hy0, slope_def_field] using hη hy hy0
  have hΦ_eq : ∀ y : ℝ, Real.exp y - Real.exp y₀ = Φ y * (y - y₀) := fun y ↦ by
    by_cases hy0 : y = y₀
    · simp [Φ, hy0]
    · simp [Φ, hy0, div_mul_cancel₀ _ (sub_ne_zero.mpr hy0)]
  have hΦ_lim : Tendsto (fun h ↦ Φ (α * cantorFun (r + h))) (𝓝[>] 0) (𝓝 (Real.exp y₀)) := by
    have ht : Tendsto (fun h ↦ α * cantorFun (r + h)) (𝓝[>] 0) (𝓝 y₀) := by
      have h0 : Tendsto (fun h : ℝ ↦ r + h) (𝓝[>] 0) (𝓝 r) := by
        simpa using ((tendsto_const_nhds (x := r)).add
          (continuous_id.continuousAt (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds
      simpa [y₀, c] using (tendsto_const_nhds (x := α)).mul
        (continuous_cantorFun.continuousAt.tendsto.comp h0)
    have hΦ_y₀ : Φ y₀ = Real.exp y₀ := by simp [Φ]
    rw [← hΦ_y₀]
    exact hΦ_cont.tendsto.comp ht
  have hquot_eq : ∀ h : ℝ,
      (1 / iteratedDeriv 2 V (r + h) - 1 / iteratedDeriv 2 V r) / h =
        (Φ (α * cantorFun (r + h)) * α) * ((cantorFun (r + h) - c) / h) := fun h ↦ by
    rw [hiter (r + h), hiter r, one_div, one_div, ← Real.exp_neg, ← Real.exp_neg,
      neg_mul, neg_neg, neg_mul, neg_neg]
    have h1 := hΦ_eq (α * cantorFun (r + h))
    simp only [y₀, c] at h1 ⊢
    rw [show α * cantorFun (r + h) - α * cantorFun r = α * (cantorFun (r + h) - cantorFun r)
      by ring] at h1
    rw [h1]; ring
  have hr_pos : 0 < r * iteratedDeriv 2 V r := by
    rw [hiter r]; exact mul_pos hr.1 (Real.exp_pos _)
  let L_c := limsup (fun h ↦ (((cantorFun (r + h) - cantorFun r) / h : ℝ) : EReal)) (𝓝[>] 0)
  let L_v := limsup (fun h ↦ (((1 / iteratedDeriv 2 V (r + h) -
      1 / iteratedDeriv 2 V r) / h : ℝ) : EReal)) (𝓝[>] 0)
  have h0_imp : L_c = 0 → concavityIndex V r = 0 := fun hL0 ↦ by
    have hLv0 : L_v = 0 := by
      refine le_antisymm ?_ ?_
      · rw [← EReal.coe_zero]
        refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
        have hb' : ∃ M : ℝ, 0 < M ∧ (M : EReal) ≤ b := by
          induction b with
          | bot => exact absurd hb (by simp)
          | top => exact ⟨1, one_pos, le_top⟩
          | coe x => exact ⟨x, EReal.coe_pos.mp hb, le_rfl⟩
        obtain ⟨M, hM_pos, hMb⟩ := hb'
        refine le_trans (limsup_le_of_le ⟨⊥, by simp⟩ ?_) hMb
        have hC : 0 < 2 * α * Real.exp y₀ := by positivity
        have hlt_c : ∀ᶠ h in 𝓝[>] 0,
            (cantorFun (r + h) - cantorFun r) / h < M / (2 * α * Real.exp y₀) := by
          have h := eventually_lt_of_limsup_lt
            (hL0.trans_lt (EReal.coe_pos.mpr (div_pos hM_pos hC)))
          exact h.mono fun _ hh ↦ EReal.coe_lt_coe_iff.mp hh
        have hΦ_ub : ∀ᶠ h in 𝓝[>] 0, Φ (α * cantorFun (r + h)) < 2 * Real.exp y₀ :=
          hΦ_lim.eventually (gt_mem_nhds (by linarith [Real.exp_pos y₀]))
        have hΦ_lb : ∀ᶠ h in 𝓝[>] 0, 0 ≤ Φ (α * cantorFun (r + h)) :=
          hΦ_lim.eventually (le_mem_nhds (Real.exp_pos y₀))
        filter_upwards [eventually_mem_nhdsWithin, hlt_c, hΦ_ub, hΦ_lb] with h hh hlt hΦu hΦl
        rw [EReal.coe_le_coe_iff, hquot_eq h]
        have hh_pos : 0 < h := hh
        have hcn : 0 ≤ (cantorFun (r + h) - c) / h :=
          div_nonneg (sub_nonneg.mpr (monotone_cantorFun (le_add_of_nonneg_right hh_pos.le)))
            hh_pos.le
        calc Φ (α * cantorFun (r + h)) * α * ((cantorFun (r + h) - c) / h)
            ≤ (2 * Real.exp y₀ * α) * ((cantorFun (r + h) - c) / h) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΦu.le hα.le) hcn
          _ ≤ (2 * α * Real.exp y₀) * (M / (2 * α * Real.exp y₀)) := by
              rw [show 2 * Real.exp y₀ * α = 2 * α * Real.exp y₀ by ring]
              exact mul_le_mul_of_nonneg_left hlt.le hC.le
          _ = M := by field_simp [hC.ne']
      · refine le_limsup_of_frequently_le ?_ ⟨⊤, Eventually.of_forall fun _ ↦ le_top⟩
        have hΦ_lb : ∀ᶠ h in 𝓝[>] 0, 0 ≤ Φ (α * cantorFun (r + h)) :=
          hΦ_lim.eventually (le_mem_nhds (Real.exp_pos y₀))
        exact (eventually_mem_nhdsWithin.and hΦ_lb).frequently.mono fun h ⟨hh, hΦl⟩ ↦ by
          rw [← EReal.coe_zero, EReal.coe_le_coe_iff, hquot_eq h]
          have hh_pos : 0 < h := hh
          have hcn : 0 ≤ (cantorFun (r + h) - c) / h :=
            div_nonneg (sub_nonneg.mpr (monotone_cantorFun (le_add_of_nonneg_right hh_pos.le)))
              hh_pos.le
          positivity
    rw [concavityIndex_def]
    change ((r * iteratedDeriv 2 V r : ℝ) : EReal) * L_v = 0
    rw [hLv0, mul_zero]
  have htop_imp : L_c = ⊤ → concavityIndex V r = ⊤ := fun hLtop ↦ by
    have hLvtop : L_v = ⊤ := by
      rw [eq_top_iff]
      refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
      have hreal : ∃ M : ℝ, (a : EReal) ≤ (M : EReal) := by
        induction a with
        | bot => exact ⟨0, bot_le⟩
        | top => exact absurd ha (lt_irrefl ⊤)
        | coe x => exact ⟨x, le_rfl⟩
      obtain ⟨M, hMa⟩ := hreal
      refine hMa.trans (le_limsup_of_frequently_le ?_ ⟨⊤, Eventually.of_forall fun _ ↦ le_top⟩)
      have hC : 0 < α * (Real.exp y₀ / 2) := by positivity
      have hΦ_lb : ∀ᶠ h in 𝓝[>] 0, Real.exp y₀ / 2 < Φ (α * cantorFun (r + h)) :=
        hΦ_lim.eventually (lt_mem_nhds (by linarith [Real.exp_pos y₀]))
      have hfr_c : ∃ᶠ h in 𝓝[>] 0,
          (((M / (α * (Real.exp y₀ / 2)) : ℝ) : EReal)) <
            (((cantorFun (r + h) - cantorFun r) / h : ℝ) : EReal) := by
        by_contra hnot
        rw [Filter.not_frequently] at hnot
        have hle : L_c ≤ (((M / (α * (Real.exp y₀ / 2)) : ℝ) : EReal)) :=
          limsup_le_of_le ⟨⊥, by simp⟩
            (hnot.mono fun _ hh ↦ not_lt.mp hh)
        rw [hLtop] at hle
        exact absurd hle (not_le_of_gt (EReal.coe_lt_top _))
      refine ((hfr_c.and_eventually (hΦ_lb.and eventually_mem_nhdsWithin))).mono
        fun h ⟨hfc, hΦl, hh⟩ ↦ ?_
      rw [EReal.coe_le_coe_iff, hquot_eq h]
      rw [EReal.coe_lt_coe_iff] at hfc
      have hh_pos : 0 < h := hh
      have hC_le : α * (Real.exp y₀ / 2) ≤ Φ (α * cantorFun (r + h)) * α := by nlinarith
      have hcn : 0 ≤ (cantorFun (r + h) - c) / h :=
        div_nonneg (sub_nonneg.mpr (monotone_cantorFun (le_add_of_nonneg_right hh_pos.le)))
          hh_pos.le
      have hstep1 : M ≤ (α * (Real.exp y₀ / 2)) * ((cantorFun (r + h) - c) / h) := by
        calc M = (α * (Real.exp y₀ / 2)) * (M / (α * (Real.exp y₀ / 2))) := by
              field_simp [hC.ne']
          _ ≤ (α * (Real.exp y₀ / 2)) * ((cantorFun (r + h) - c) / h) :=
              mul_le_mul_of_nonneg_left hfc.le hC.le
      exact hstep1.trans (mul_le_mul_of_nonneg_right hC_le hcn)
    rw [concavityIndex_def]
    change ((r * iteratedDeriv 2 V r : ℝ) : EReal) * L_v = ⊤
    rw [hLvtop, EReal.coe_mul_top_of_pos hr_pos]
  rcases upperRightDini_cantorFun_eq_zero_or_top hr with h0 | htop
  · exact ⟨⟨fun _ ↦ h0, fun _ ↦ h0_imp h0⟩,
      ⟨fun hv ↦ absurd ((h0_imp h0).symm.trans hv) (by simp), fun h ↦ absurd h0 (by simp [h])⟩⟩
  · exact ⟨⟨fun hv ↦ absurd ((htop_imp htop).symm.trans hv) (by simp),
        fun h ↦ absurd htop (by simp [h])⟩,
      ⟨fun _ ↦ htop, fun _ ↦ htop_imp htop⟩⟩

/-- Counterexample showing that in Subsection 4.1 (`arXiv:2309.11666`, `main.tex` lines
1011–1013), equality of concavity indices $q_U = q_W$ on $(0, 1)$ together with almost-everywhere
finiteness of $q_U, q_W$ does **not** imply second-derivative proportionality `(C2)` for general
$C^2$ strictly convex generators: with the ternary Cantor function $c$, $U'' = \exp(-c)$ and
$W'' = \exp(-2c)$ satisfy `IsC2PosGen`, $q_U = q_W$ everywhere on $(0, 1)$, and $q_U = q_W = 0$
outside the measure-zero Cantor set, yet $W'' / U'' = \exp(-c)$ is non-constant. -/
theorem exists_isC2PosGen_eqOn_concavityIndex_ae_finite_not_iteratedDeriv_two :
    ∃ U W : ℝ → ℝ, IsC2PosGen U ∧ IsC2PosGen W ∧
      EqOn (concavityIndex U) (concavityIndex W) (Ioo 0 1) ∧
      (∀ᵐ r ∂(MeasureTheory.volume.restrict (Ioo 0 1)),
        concavityIndex U r ≠ ⊥ ∧ concavityIndex U r ≠ ⊤ ∧
        concavityIndex W r ≠ ⊥ ∧ concavityIndex W r ≠ ⊤) ∧
      ¬ ∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1) := by
  obtain ⟨U, hU, hUiter⟩ := exists_isC2PosGen_of_continuous_pos
    (g := fun s ↦ Real.exp (-1 * cantorFun s))
    (Real.continuous_exp.comp (continuous_const.mul continuous_cantorFun))
    fun _ ↦ Real.exp_pos _
  obtain ⟨W, hW, hWiter⟩ := exists_isC2PosGen_of_continuous_pos
    (g := fun s ↦ Real.exp (-2 * cantorFun s))
    (Real.continuous_exp.comp (continuous_const.mul continuous_cantorFun))
    fun _ ↦ Real.exp_pos _
  refine ⟨U, W, hU, hW, ?_, ?_, ?_⟩
  · intro r hr
    rcases upperRightDini_cantorFun_eq_zero_or_top hr with h0 | htop
    · rw [(concavityIndex_exp_cantor one_pos hUiter hr).1.mpr h0,
        (concavityIndex_exp_cantor two_pos hWiter hr).1.mpr h0]
    · rw [(concavityIndex_exp_cantor one_pos hUiter hr).2.mpr htop,
        (concavityIndex_exp_cantor two_pos hWiter hr).2.mpr htop]
  · have hvol_cantor : (MeasureTheory.volume.restrict (Ioo (0 : ℝ) 1)) cantorSet = 0 :=
      le_antisymm ((MeasureTheory.Measure.restrict_apply_le _ _).trans volume_cantorSet_eq_zero.le)
        bot_le
    have hae_notC : ∀ᵐ r ∂(MeasureTheory.volume.restrict (Ioo (0 : ℝ) 1)), r ∉ cantorSet :=
      MeasureTheory.compl_mem_ae_iff.mpr hvol_cantor
    have hae_Ioo : ∀ᵐ r ∂(MeasureTheory.volume.restrict (Ioo (0 : ℝ) 1)), r ∈ Ioo (0 : ℝ) 1 :=
      MeasureTheory.ae_restrict_mem measurableSet_Ioo
    filter_upwards [hae_Ioo, hae_notC] with r hr hrC
    obtain ⟨δ, hδ, hconst⟩ := cantorFun_locally_const_not_mem_cantorSet hr hrC
    have hev : (fun h ↦ (((cantorFun (r + h) - cantorFun r) / h : ℝ) : EReal)) =ᶠ[𝓝[>] 0]
        fun _ ↦ (0 : EReal) := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
      have heq : cantorFun (r + h) = cantorFun r :=
        hconst (r + h) (by simpa [abs_of_pos hh.1] using hh.2)
      simp [heq]
    have hL0 : limsup (fun h ↦ (((cantorFun (r + h) - cantorFun r) / h : ℝ) : EReal))
        (𝓝[>] 0) = 0 := by rw [limsup_congr hev, limsup_const]
    have hU0 : concavityIndex U r = 0 := (concavityIndex_exp_cantor one_pos hUiter hr).1.mpr hL0
    have hW0 : concavityIndex W r = 0 := (concavityIndex_exp_cantor two_pos hWiter hr).1.mpr hL0
    rw [hU0, hW0]
    exact ⟨by simp, by simp, by simp, by simp⟩
  · rintro ⟨l, hl, hprop⟩
    have hr1 : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    have hr2 : (1 / 6 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    have hc1 : cantorFun (1 / 2) = 1 / 2 := cantorFun_middle (by norm_num) (by norm_num)
    have hc2 : cantorFun (1 / 6) = 1 / 4 := by
      rw [show (1 / 6 : ℝ) = (1 / 2) / 3 by norm_num, cantorFun_div_three (by norm_num), hc1]
      norm_num
    have h1 := hprop hr1
    have h2 := hprop hr2
    dsimp only at h1 h2
    rw [hUiter, hWiter, hc1] at h1
    rw [hUiter, hWiter, hc2] at h2
    have hl1 : l = Real.exp (-1 * (1 / 2)) := by
      have hmul : l * Real.exp (-1 * (1 / 2)) =
          Real.exp (-1 * (1 / 2)) * Real.exp (-1 * (1 / 2)) := by
        calc l * Real.exp (-1 * (1 / 2)) = Real.exp (-2 * (1 / 2)) := h1.symm
          _ = Real.exp (-1 * (1 / 2) + -1 * (1 / 2)) := by ring_nf
          _ = Real.exp (-1 * (1 / 2)) * Real.exp (-1 * (1 / 2)) := Real.exp_add _ _
      exact mul_right_cancel₀ (Real.exp_pos _).ne' hmul
    have hl2 : l = Real.exp (-1 * (1 / 4)) := by
      have hmul : l * Real.exp (-1 * (1 / 4)) =
          Real.exp (-1 * (1 / 4)) * Real.exp (-1 * (1 / 4)) := by
        calc l * Real.exp (-1 * (1 / 4)) = Real.exp (-2 * (1 / 4)) := h2.symm
          _ = Real.exp (-1 * (1 / 4) + -1 * (1 / 4)) := by ring_nf
          _ = Real.exp (-1 * (1 / 4)) * Real.exp (-1 * (1 / 4)) := Real.exp_add _ _
      exact mul_right_cancel₀ (Real.exp_pos _).ne' hmul
    have heq : Real.exp (-1 * (1 / 2)) = Real.exp (-1 * (1 / 4)) := hl1.symm.trans hl2
    linarith [Real.exp_injective heq]

end Papers.arxiv_2309_11666
