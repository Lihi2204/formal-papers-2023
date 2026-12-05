module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, Yuka Machino, Pedro
   Soto, "Near-Optimal Fault Tolerance for Efficient Batch Matrix Multiplication via an Additive
   Combinatorics Lens", arXiv:2312.16460, https://arxiv.org/abs/2312.16460. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Additive.AP.Three.Behrend
public import Papers.arxiv_2312_16460.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Near-Linear Upper Bound on the Recovery Threshold of Rook Codes

This file formalizes Section 4 (`sec:UB`, `main.tex:392-422`) and Theorem 1.3 (`thm:y`,
`main.tex:241-245`) of arXiv:2312.16460, proving via Behrend's 3-AP-free construction that there
exist Rook Codes with recovery threshold `n * exp (O (√(log n))) = n^{1 + o(1)}`.

## Main definitions

* `Papers.arxiv_2312_16460.behrendTargetN`: Target ambient bound
  `⌈n * exp (34 * √(log n))⌉₊` inverting Behrend's density lower bound.
* `Papers.arxiv_2312_16460.behrendRookSet`: Explicit `n`-element positive 3-AP-free subset of
  the Behrend sphere image `(Behrend.sphere ℓ d k).image (Behrend.map (2 * d - 1))`.
* `Papers.arxiv_2312_16460.behrendRookP`: Strictly increasing exponent sequence `Fin n → ℕ`
  enumerating `behrendRookSet n` (used with `P = Q` for both Theorem 1.3 and Section 5.1).

## Main results

* `Papers.arxiv_2312_16460.behrend_threeAPFree_exists`: Theorem 4.1 (`thm:behrend`,
  `main.tex:410-413`), giving for all `n ≥ 1` an `n`-element 3-AP-free set of positive integers
  bounded by `n * exp (36 * √(log n))`.
* `Papers.arxiv_2312_16460.isRookCode_behrendRook`: Decodability (Property 1) of the Behrend
  Rook Code `(behrendRookP n, behrendRookP n)`.
* `Papers.arxiv_2312_16460.rookRecoveryThreshold_upper_bound`: Theorem 1.3 (`thm:y`,
  `main.tex:241-245`), proving `Recovery_{Rook-Codes}(n) ≤ 2 * n * exp (36 * √(log n))` for all
  `n ≥ 1` and `Recovery_{Rook-Codes}(n) = O(n * exp (36 * √(log n)))`.
* `Papers.arxiv_2312_16460.rookRecoveryThreshold_subpolynomial`: Theorem 1.3 (`thm:y`,
  `n^{1 + o(1)}` form) and `Papers.arxiv_2312_16460.tendsto_log_rookRecoveryThreshold_div_log`.
-/

public section

open Asymptotics Filter Finset Real Topology
open scoped Pointwise

namespace Papers.arxiv_2312_16460

/-! ### Quantitative inversion of Behrend's bound (`thm:behrend`, `main.tex:410-417`) -/

/-- Target ambient parameter `N(n) = ⌈n * exp (34 * √(log n))⌉₊` used to invert Behrend's
lower bound `N * exp (-4 * √(log N)) ≤ rothNumberNat N`. -/
noncomputable def behrendTargetN (n : ℕ) : ℕ :=
  ⌈(n : ℝ) * Real.exp (34 * √(Real.log n))⌉₊

private lemma half_le_sqrt_log {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) ≤ √(Real.log n) := by
  apply Real.le_sqrt_of_sq_le
  have hlog2 : (1 / 4 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hle : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  linarith

private lemma sqrt_log_le_two_mul_log {n : ℕ} (hn : 2 ≤ n) :
    √(Real.log n) ≤ 2 * Real.log n := by
  have hhalf := half_le_sqrt_log hn
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hsq : √(Real.log n) * √(Real.log n) = Real.log n := Real.mul_self_sqrt hlog0
  nlinarith

/-- For `n ≥ 2`, `behrendTargetN n` is at least `4096`. -/
theorem four_zero_nine_six_le_behrendTargetN {n : ℕ} (hn : 2 ≤ n) :
    4096 ≤ behrendTargetN n := by
  have hhalf := half_le_sqrt_log hn
  have hexp1 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
  have hexp17 : (2 : ℝ) ^ 17 < Real.exp 17 := by
    have hpow : (2 : ℝ) ^ 17 < (Real.exp 1) ^ 17 :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    rwa [← Real.exp_nat_mul, mul_one] at hpow
  have hle : (4096 : ℝ) ≤ (n : ℝ) * Real.exp (34 * √(Real.log n)) := by
    have h17 : (17 : ℝ) ≤ 34 * √(Real.log n) := by linarith
    have he17 : Real.exp 17 ≤ Real.exp (34 * √(Real.log n)) := Real.exp_le_exp.mpr h17
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h217 : (4096 : ℝ) ≤ 2 * (2 : ℝ) ^ 17 := by norm_num
    nlinarith
  have hceil : (4096 : ℝ) ≤ (behrendTargetN n : ℝ) := hle.trans (Nat.le_ceil _)
  exact_mod_cast hceil

/-- For `n ≥ 2`, `log (behrendTargetN n) ≤ 70 * log n`. -/
theorem log_behrendTargetN_le {n : ℕ} (hn : 2 ≤ n) :
    Real.log (behrendTargetN n) ≤ 70 * Real.log n := by
  set M : ℝ := (n : ℝ) * Real.exp (34 * √(Real.log n))
  have hM1 : 1 ≤ M := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have he1 : 1 ≤ Real.exp (34 * √(Real.log n)) := Real.one_le_exp (by positivity)
    nlinarith
  have hNpos : (0 : ℝ) < behrendTargetN n :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < M) (Nat.le_ceil M)
  have hNle : (behrendTargetN n : ℝ) ≤ 2 * M := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ M)
    change (⌈M⌉₊ : ℝ) ≤ 2 * M
    linarith
  have hlogN : Real.log (behrendTargetN n) ≤ Real.log 2 + Real.log n + 34 * √(Real.log n) := by
    calc
      Real.log (behrendTargetN n) ≤ Real.log (2 * M) := Real.log_le_log hNpos hNle
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) (by linarith)
      _ = Real.log 2 + (Real.log n + Real.log (Real.exp (34 * √(Real.log n)))) := by
        rw [Real.log_mul (by exact_mod_cast (by omega : n ≠ 0)) (Real.exp_ne_zero _)]
      _ = Real.log 2 + Real.log n + 34 * √(Real.log n) := by rw [Real.log_exp]; ring
  have hlog2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hsqrt := sqrt_log_le_two_mul_log hn
  linarith

/-- For `n ≥ 2`, `behrendTargetN n ≤ n * exp (36 * √(log n))`. -/
theorem behrendTargetN_le_exp {n : ℕ} (hn : 2 ≤ n) :
    (behrendTargetN n : ℝ) ≤ (n : ℝ) * Real.exp (36 * √(Real.log n)) := by
  set M : ℝ := (n : ℝ) * Real.exp (34 * √(Real.log n))
  have hM1 : 1 ≤ M := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have he1 : 1 ≤ Real.exp (34 * √(Real.log n)) := Real.one_le_exp (by positivity)
    nlinarith
  have hNle : (behrendTargetN n : ℝ) ≤ 2 * M := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ M)
    change (⌈M⌉₊ : ℝ) ≤ 2 * M
    linarith
  have h2le : (2 : ℝ) ≤ Real.exp (2 * √(Real.log n)) := by
    have hhalf := half_le_sqrt_log hn
    have hlog2 : Real.log 2 ≤ 2 * √(Real.log n) := by linarith [Real.log_two_lt_d9]
    calc
      (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (2 * √(Real.log n)) := Real.exp_le_exp.mpr hlog2
  calc
    (behrendTargetN n : ℝ) ≤ 2 * M := hNle
    _ = (n : ℝ) * (2 * Real.exp (34 * √(Real.log n))) := by dsimp [M]; ring
    _ ≤ (n : ℝ) * (Real.exp (2 * √(Real.log n)) * Real.exp (34 * √(Real.log n))) := by gcongr
    _ = (n : ℝ) * Real.exp (36 * √(Real.log n)) := by rw [← Real.exp_add]; ring_nf

private lemma exists_behrend_sphere_ge {n : ℕ} (hn : 2 ≤ n) :
    ∃ k : ℕ, n ≤ ((Behrend.sphere (Behrend.nValue (behrendTargetN n))
      (Behrend.dValue (behrendTargetN n)) k).image
        (Behrend.map (2 * Behrend.dValue (behrendTargetN n) - 1))).card := by
  set N := behrendTargetN n
  have hN : 4096 ≤ N := four_zero_nine_six_le_behrendTargetN hn
  set ℓ := Behrend.nValue N
  set d := Behrend.dValue N
  have hℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (Behrend.nValue_pos (by omega))
  have hdpos : 0 < d := Behrend.dValue_pos (by omega)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hℓ2 : 2 < ℓ := Behrend.three_le_nValue (by omega)
  obtain ⟨k, hk⟩ := Behrend.exists_large_sphere ℓ d
  have hstep1 : (N : ℝ) * Real.exp (-4 * √(Real.log N)) <
      ((d ^ ℓ : ℕ) : ℝ) / ((ℓ * d ^ 2 : ℕ) : ℝ) := by
    have heq : ((d ^ ℓ : ℕ) : ℝ) / ((ℓ * d ^ 2 : ℕ) : ℝ) = ((d : ℝ) ^ (ℓ - 2)) / (ℓ : ℝ) := by
      push_cast
      rw [mul_comm (ℓ : ℝ), ← div_div, pow_sub₀ (d : ℝ) (Nat.cast_ne_zero.mpr hdpos.ne') hℓ2.le,
        div_eq_mul_inv]
      ring
    rw [heq]
    calc
      (N : ℝ) * Real.exp (-4 * √(Real.log N))
        ≤ ((N : ℝ) ^ (ℓ : ℝ)⁻¹ / Real.exp 1) ^ (ℓ - 2) / (ℓ : ℝ) := by
          rw [← Real.rpow_natCast, Real.div_rpow (Real.rpow_nonneg hNpos.le _) (Real.exp_pos _).le,
            ← Real.rpow_mul hNpos.le, inv_mul_eq_div, Nat.cast_sub hℓ2.le, Nat.cast_two,
            same_sub_div hℓpos.ne', Real.exp_one_rpow, div_div, Real.rpow_sub hNpos,
            Real.rpow_one, div_div, div_eq_mul_inv]
          gcongr _ * ?_
          rw [mul_inv, mul_inv, ← Real.exp_neg, ← Real.rpow_neg hNpos.le, neg_sub,
            ← div_eq_mul_inv]
          have hsplit : Real.exp (-4 * √(Real.log N)) =
              Real.exp (-2 * √(Real.log N)) * Real.exp (-2 * √(Real.log N)) := by
            rw [← Real.exp_add, ← add_mul]; norm_num
          rw [hsplit]
          gcongr
          · rw [← Real.le_log_iff_exp_le (Real.rpow_pos_of_pos hNpos _), Real.log_rpow hNpos,
              ← le_div_iff₀, mul_div_assoc, Real.div_sqrt, neg_mul, neg_le_neg_iff,
              div_mul_eq_mul_div, div_le_iff₀ hℓpos]
            · gcongr; exact Nat.le_ceil _
            · exact Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < N)))
          · exact (Behrend.exp_neg_two_mul_le (Real.sqrt_pos.mpr
              (Real.log_pos (by exact_mod_cast (by omega : 1 < N))))).le
      _ < ((d : ℝ) ^ (ℓ - 2)) / (ℓ : ℝ) := by
          gcongr
          · exact (Nat.sub_pos_of_lt hℓ2).ne'
          · exact Behrend.bound hN
  have hstep2 : (n : ℝ) ≤ (N : ℝ) * Real.exp (-4 * √(Real.log N)) := by
    have hlogN : Real.log N ≤ 70 * Real.log n := log_behrendTargetN_le hn
    have h4le34 : 4 * √(Real.log N) ≤ 34 * √(Real.log n) := by
      have hsq : (4 * √(Real.log N)) ^ 2 ≤ (34 * √(Real.log n)) ^ 2 := by
        have hN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
        have hn0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        rw [mul_pow, mul_pow, Real.sq_sqrt hN0, Real.sq_sqrt hn0]
        linarith
      nlinarith [Real.sqrt_nonneg (Real.log (N : ℝ)), Real.sqrt_nonneg (Real.log (n : ℝ))]
    have hNge : (n : ℝ) * Real.exp (34 * √(Real.log n)) ≤ (N : ℝ) := Nat.le_ceil _
    calc
      (n : ℝ) = (n : ℝ) * Real.exp (4 * √(Real.log N)) * Real.exp (-4 * √(Real.log N)) := by
        rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ (n : ℝ) * Real.exp (34 * √(Real.log n)) * Real.exp (-4 * √(Real.log N)) := by gcongr
      _ ≤ (N : ℝ) * Real.exp (-4 * √(Real.log N)) := by gcongr
  have hcard_sphere : n ≤ (Behrend.sphere ℓ d k).card := by
    have hltR : (n : ℝ) < ((Behrend.sphere ℓ d k).card : ℝ) :=
      lt_of_le_of_lt hstep2 (lt_of_lt_of_le hstep1 hk)
    exact_mod_cast hltR.le
  have hinj : ((Behrend.sphere ℓ d k : Finset (Fin ℓ → ℕ)) : Set (Fin ℓ → ℕ)).InjOn
      (Behrend.map (2 * d - 1)) := by
    apply Behrend.map_injOn.mono
    intro x hx i
    have hxbox := Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i
    omega
  refine ⟨k, ?_⟩
  rwa [Finset.card_image_of_injOn hinj]

/-- Explicit Behrend 3-AP-free set `behrendRookSet n` of cardinality `n`: empty for `n = 0`,
`{1}` for `n = 1`, and an `n`-element subset of the Behrend sphere image at `behrendTargetN n`
for `n ≥ 2`. -/
noncomputable def behrendRookSet (n : ℕ) : Finset ℕ :=
  if h : 2 ≤ n then
    (Finset.exists_subset_card_eq (exists_behrend_sphere_ge h).choose_spec).choose
  else if n = 1 then {1} else ∅

/-- `behrendRookSet n` has cardinality `n`. -/
theorem card_behrendRookSet (n : ℕ) : (behrendRookSet n).card = n := by
  unfold behrendRookSet
  split_ifs with h h1
  · exact (Finset.exists_subset_card_eq (exists_behrend_sphere_ge h).choose_spec).choose_spec.2
  · subst h1; simp
  · have : n = 0 := by omega
    subst this; simp

/-- `behrendRookSet n` is 3-AP-free. -/
theorem threeAPFree_behrendRookSet (n : ℕ) :
    ThreeAPFree ((behrendRookSet n : Finset ℕ) : Set ℕ) := by
  unfold behrendRookSet
  split_ifs with h h1
  · have hsub :=
      (Finset.exists_subset_card_eq (exists_behrend_sphere_ge h).choose_spec).choose_spec.1
    exact Behrend.threeAPFree_image_sphere.mono (by exact_mod_cast hsub)
  · simp
  · simp

/-- Every element of `behrendRookSet n` is a positive integer (`≥ 1`). -/
theorem pos_of_mem_behrendRookSet {n a : ℕ} (ha : a ∈ behrendRookSet n) : 1 ≤ a := by
  unfold behrendRookSet at ha
  split_ifs at ha with h h1
  · set N := behrendTargetN n
    set ℓ := Behrend.nValue N
    set d := Behrend.dValue N
    set k := (exists_behrend_sphere_ge h).choose
    have hsub :=
      (Finset.exists_subset_card_eq (exists_behrend_sphere_ge h).choose_spec).choose_spec.1
    have haS := hsub ha
    rw [Finset.mem_image] at haS
    obtain ⟨x, hx, rfl⟩ := haS
    have hk_ne : k ≠ 0 := by
      intro hk0
      have hcard_ge : 2 ≤ ((Behrend.sphere ℓ d k).image (Behrend.map (2 * d - 1))).card :=
        h.trans (exists_behrend_sphere_ge h).choose_spec
      have hle1 : (Behrend.sphere ℓ d 0).card ≤ 1 := by
        have hs0 : Behrend.sphere ℓ d 0 ⊆ ({0} : Finset (Fin ℓ → ℕ)) := Behrend.sphere_zero_subset
        exact (Finset.card_le_card hs0).trans (by simp)
      rw [hk0] at hcard_ge
      have hle2 := Finset.card_image_le (f := Behrend.map (2 * d - 1)) (s := Behrend.sphere ℓ d 0)
      omega
    have hsum : ∑ i : Fin ℓ, x i ^ 2 = k := (Finset.mem_filter.mp hx).2
    have hex : ∃ i : Fin ℓ, 0 < x i := by
      by_contra hall
      push Not at hall
      have hzero : ∑ i : Fin ℓ, x i ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hxi : x i = 0 := Nat.le_zero.mp (hall i)
          simp [hxi]
      omega
    obtain ⟨i, hi⟩ := hex
    have hN : 4096 ≤ N := four_zero_nine_six_le_behrendTargetN h
    have hd : 0 < d := Behrend.dValue_pos (by omega)
    have hbase : 0 < (2 * d - 1) ^ i.val := pow_pos (by omega) i.val
    have hterm : x i * (2 * d - 1) ^ i.val ≤ Behrend.map (2 * d - 1) x := by
      rw [Behrend.map_apply]
      exact Finset.single_le_sum (f := fun j : Fin ℓ ↦ x j * (2 * d - 1) ^ j.val)
        (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hmul : 0 < x i * (2 * d - 1) ^ i.val := Nat.mul_pos hi hbase
    exact Nat.succ_le_of_lt (lt_of_lt_of_le hmul hterm)
  · simp at ha; omega
  · simp at ha

/-- For `n ≥ 2`, every element of `behrendRookSet n` lies strictly below `(2 * d - 1) ^ ℓ`,
where `ℓ = Behrend.nValue (behrendTargetN n)` and `d = Behrend.dValue (behrendTargetN n)`. -/
theorem lt_behrend_base_pow_of_mem {n a : ℕ} (hn : 2 ≤ n) (ha : a ∈ behrendRookSet n) :
    a < (2 * Behrend.dValue (behrendTargetN n) - 1) ^ Behrend.nValue (behrendTargetN n) := by
  unfold behrendRookSet at ha
  simp only [hn, ↓reduceDIte] at ha
  have hsub :=
    (Finset.exists_subset_card_eq (exists_behrend_sphere_ge hn).choose_spec).choose_spec.1
  have haS := hsub ha
  rw [Finset.mem_image] at haS
  obtain ⟨x, hx, rfl⟩ := haS
  set N := behrendTargetN n
  have hN : 4096 ≤ N := four_zero_nine_six_le_behrendTargetN hn
  have hd : 0 < Behrend.dValue N := Behrend.dValue_pos (by omega)
  have hxbox := Behrend.sphere_subset_box hx
  have hle := Behrend.map_le_of_mem_box hxbox
  have hlt : ∑ i : Fin (Behrend.nValue N),
      (Behrend.dValue N - 1) * (2 * Behrend.dValue N - 1) ^ (i : ℕ) <
      (2 * Behrend.dValue N - 1) ^ Behrend.nValue N := by
    have hd1 : 2 * Behrend.dValue N - 1 = 2 * (Behrend.dValue N - 1) + 1 := by omega
    rw [hd1]
    exact Behrend.sum_lt
  exact hle.trans_lt hlt

/-- For all `n ≥ 1`, every element of `behrendRookSet n` is bounded above by
`n * exp (36 * √(log n))`. -/
theorem mem_behrendRookSet_le_exp {n a : ℕ} (hn : 1 ≤ n) (ha : a ∈ behrendRookSet n) :
    (a : ℝ) ≤ (n : ℝ) * Real.exp (36 * √(Real.log n)) := by
  rcases lt_or_ge n 2 with hlt | hge
  · have hn1 : n = 1 := by omega
    subst hn1
    unfold behrendRookSet at ha
    simp only [Nat.not_ofNat_le_one, ↓reduceDIte, ↓reduceIte, Finset.mem_singleton] at ha
    subst ha
    simp
  · have hlt_base := lt_behrend_base_pow_of_mem hge ha
    have hN : 4096 ≤ behrendTargetN n := four_zero_nine_six_le_behrendTargetN hge
    have hleN : (2 * Behrend.dValue (behrendTargetN n) - 1) ^
        Behrend.nValue (behrendTargetN n) ≤ behrendTargetN n :=
      Behrend.le_N (by omega)
    have haN : (a : ℝ) ≤ (behrendTargetN n : ℝ) := by exact_mod_cast (hlt_base.le.trans hleN)
    exact haN.trans (behrendTargetN_le_exp hge)

/-- Theorem 4.1 (Behrend, `thm:behrend`, `main.tex:410-413`): there exists `C > 0` (explicitly
`C = 36`) such that for every `n ≥ 1`, there is an `n`-element 3-AP-free set `A` of positive
integers whose maximum element is at most `n * exp (C * √(log n))`. -/
theorem behrend_threeAPFree_exists :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ A : Finset ℕ, A.card = n ∧ (∀ a ∈ A, 1 ≤ a) ∧ ThreeAPFree (A : Set ℕ) ∧
        ∀ a ∈ A, (a : ℝ) ≤ (n : ℝ) * Real.exp (C * √(Real.log n)) := by
  refine ⟨36, by norm_num, fun n hn ↦ ⟨behrendRookSet n, card_behrendRookSet n,
    fun _ ha ↦ pos_of_mem_behrendRookSet ha, threeAPFree_behrendRookSet n,
    fun _ ha ↦ mem_behrendRookSet_le_exp hn ha⟩⟩

/-! ### Behrend Rook Code and Upper Bound Theorem (`thm:y`, `main.tex:241-245`, `418-421`) -/

/-- Strictly increasing exponent sequence `Fin n → ℕ` enumerating `behrendRookSet n`. -/
noncomputable def behrendRookP (n : ℕ) : Fin n → ℕ :=
  (behrendRookSet n).orderEmbOfFin (card_behrendRookSet n)

/-- `behrendRookP n` is strictly increasing. -/
theorem strictMono_behrendRookP (n : ℕ) : StrictMono (behrendRookP n) :=
  (behrendRookSet n).orderEmbOfFin (card_behrendRookSet n) |>.strictMono

/-- The range of `behrendRookP n` is `behrendRookSet n`. -/
theorem image_behrendRookP (n : ℕ) : Finset.univ.image (behrendRookP n) = behrendRookSet n := by
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and, behrendRookP]
  constructor
  · rintro ⟨i, rfl⟩
    exact Finset.orderEmbOfFin_mem _ _ i
  · intro ha
    have hmem : a ∈ Set.range ((behrendRookSet n).orderEmbOfFin (card_behrendRookSet n)) := by
      rw [Finset.range_orderEmbOfFin]
      exact ha
    exact hmem

/-- Every entry `behrendRookP n i` belongs to `behrendRookSet n`. -/
theorem behrendRookP_mem (n : ℕ) (i : Fin n) : behrendRookP n i ∈ behrendRookSet n := by
  rw [← image_behrendRookP n]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- The Behrend Rook Code `(behrendRookP n, behrendRookP n)` satisfies Property 1
(`main.tex:420`). -/
theorem isRookCode_behrendRook (n : ℕ) : IsRookCode (behrendRookP n) (behrendRookP n) := by
  rw [isRookCode_iff]
  intro i j k heq
  have h3ap := threeAPFree_behrendRookSet n
  have hi : behrendRookP n i ∈ (behrendRookSet n : Set ℕ) := behrendRookP_mem n i
  have hj : behrendRookP n j ∈ (behrendRookSet n : Set ℕ) := behrendRookP_mem n j
  have hk : behrendRookP n k ∈ (behrendRookSet n : Set ℕ) := behrendRookP_mem n k
  have hik : behrendRookP n i = behrendRookP n k := h3ap hi hk hj heq.symm
  have hjk : behrendRookP n j = behrendRookP n k := by omega
  exact ⟨(strictMono_behrendRookP n).injective hik, (strictMono_behrendRookP n).injective hjk⟩

/-- Sumset load bound `L_{P, Q} ≤ 2 * n * exp (36 * √(log n))` for the Behrend Rook Code
(`main.tex:420-421`). -/
theorem rookLoad_behrendRook_le {n : ℕ} (hn : 1 ≤ n) :
    (rookLoad (behrendRookP n) (behrendRookP n) : ℝ) ≤
      2 * (n : ℝ) * Real.exp (36 * √(Real.log n)) := by
  set M : ℕ := (behrendRookSet n).max' (Finset.card_pos.mp (by rw [card_behrendRookSet]; omega))
  have hMmem : M ∈ behrendRookSet n := Finset.max'_mem _ _
  have hMle : (M : ℝ) ≤ (n : ℝ) * Real.exp (36 * √(Real.log n)) :=
    mem_behrendRookSet_le_exp hn hMmem
  have hsub : Finset.univ.image (behrendRookP n) + Finset.univ.image (behrendRookP n) ⊆
      Finset.Icc 1 (2 * M) := by
    intro s hs
    rw [Finset.mem_add] at hs
    obtain ⟨a, ha, b, hb, rfl⟩ := hs
    rw [image_behrendRookP n] at ha hb
    have ha_pos : 1 ≤ a := pos_of_mem_behrendRookSet ha
    have ha_le : a ≤ M := Finset.le_max' _ _ ha
    have hb_le : b ≤ M := Finset.le_max' _ _ hb
    rw [Finset.mem_Icc]
    omega
  have hcard : rookLoad (behrendRookP n) (behrendRookP n) ≤ 2 * M := by
    rw [rookLoad_eq_card_sumset]
    calc
      (Finset.univ.image (behrendRookP n) + Finset.univ.image (behrendRookP n)).card
        ≤ (Finset.Icc 1 (2 * M)).card := Finset.card_le_card hsub
      _ = 2 * M := by rw [Nat.card_Icc]; omega
  calc
    (rookLoad (behrendRookP n) (behrendRookP n) : ℝ)
      ≤ ((2 * M : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    _ = 2 * (M : ℝ) := by push_cast; rfl
    _ ≤ 2 * ((n : ℝ) * Real.exp (36 * √(Real.log n))) := by gcongr
    _ = 2 * (n : ℝ) * Real.exp (36 * √(Real.log n)) := by ring

/-- Theorem 1.3 (`thm:y`, explicit form, `main.tex:241-245`): for all `n ≥ 1`,
`Recovery_{Rook-Codes}(n) ≤ 2 * n * exp (36 * √(log n))`. -/
theorem rookRecoveryThreshold_le_exp {n : ℕ} (hn : 1 ≤ n) :
    (rookRecoveryThreshold n : ℝ) ≤ 2 * (n : ℝ) * Real.exp (36 * √(Real.log n)) := by
  have hle : rookRecoveryThreshold n ≤ rookLoad (behrendRookP n) (behrendRookP n) :=
    rookRecoveryThreshold_le (isRookCode_behrendRook n)
  exact (Nat.cast_le.mpr hle).trans (rookLoad_behrendRook_le hn)

/-- Theorem 1.3 (`thm:y`, `n * exp (O (√(log n)))` form, `main.tex:241-245`): there exists `C > 0`
such that `Recovery_{Rook-Codes}(n) = O(n * exp (C * √(log n)))`. -/
theorem rookRecoveryThreshold_upper_bound :
    ∃ C : ℝ, 0 < C ∧
      (fun n : ℕ ↦ (rookRecoveryThreshold n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) * Real.exp (C * √(Real.log n))) := by
  refine ⟨36, by norm_num, Asymptotics.IsBigO.of_bound 2 ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨1, fun n hn ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  linarith [rookRecoveryThreshold_le_exp hn]

/-- Theorem 1.3 (`thm:y`, `n^{1 + o(1)}` form, `main.tex:244`): there exists `ε : ℕ → ℝ` with
`ε = o(1)` such that eventually `Recovery_{Rook-Codes}(n) ≤ n ^ (1 + ε n)`. -/
theorem rookRecoveryThreshold_subpolynomial :
    ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop, (rookRecoveryThreshold n : ℝ) ≤ (n : ℝ) ^ (1 + ε n) := by
  let ε : ℕ → ℝ := fun n ↦ Real.log 2 / Real.log n + 36 / √(Real.log n)
  refine ⟨ε, ?_, ?_⟩
  · have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hsqrt_atTop : Tendsto (fun n : ℕ ↦ √(Real.log (n : ℝ))) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ by
        obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hlog_atTop ((max 0 b) ^ 2)
        refine ⟨N, fun n hn ↦ ?_⟩
        calc
          b ≤ max 0 b := le_max_right _ _
          _ = √((max 0 b) ^ 2) := (Real.sqrt_sq (le_max_left _ _)).symm
          _ ≤ √(Real.log (n : ℝ)) := Real.sqrt_le_sqrt (hN n hn)
    have h1 : Tendsto (fun n : ℕ ↦ Real.log 2 / Real.log (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_atTop
    have h2 : Tendsto (fun n : ℕ ↦ 36 / √(Real.log (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_atTop
    have hsum : Tendsto ε atTop (𝓝 0) := by
      simpa [ε] using h1.add h2
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hball := (Metric.tendsto_nhds.mp hsum) c hc
    filter_upwards [hball] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    simpa [Real.norm_eq_abs] using hn.le
  · rw [Filter.eventually_atTop]
    refine ⟨2, fun n hn ↦ ?_⟩
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hsqrt_pos : 0 < √(Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
    have hrpow : (n : ℝ) ^ (1 + ε n) = 2 * (n : ℝ) * Real.exp (36 * √(Real.log n)) := by
      rw [Real.rpow_def_of_pos hnpos]
      have hexp_eq : Real.log n * (1 + ε n) =
          Real.log 2 + Real.log n + 36 * √(Real.log n) := by
        dsimp [ε]
        have hsq : Real.log (n : ℝ) / √(Real.log (n : ℝ)) = √(Real.log (n : ℝ)) :=
          Real.div_sqrt
        field_simp [hlog_pos.ne', hsqrt_pos.ne']
        have hmul := Real.mul_self_sqrt hlog_pos.le
        nlinarith
      rw [hexp_eq, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hnpos]
    rw [hrpow]
    exact rookRecoveryThreshold_le_exp (by omega)

/-- Exact asymptotic exponent of `Recovery_{Rook-Codes}(n)`:
`log (Recovery_{Rook-Codes}(n)) / log n → 1` as `n → ∞`. -/
theorem tendsto_log_rookRecoveryThreshold_div_log :
    Tendsto (fun n : ℕ ↦ Real.log (rookRecoveryThreshold n) / Real.log n) atTop (𝓝 1) := by
  obtain ⟨ε, hε, hev⟩ := rookRecoveryThreshold_subpolynomial
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro c hc
    have h1 := (Asymptotics.isLittleO_iff.mp hε) (half_pos hc)
    filter_upwards [h1] with n hn
    rw [Real.dist_eq, sub_zero]
    have h2 : |ε n| ≤ c / 2 := by simpa [Real.norm_eq_abs] using hn
    linarith
  have hupper : Tendsto (fun n : ℕ ↦ 1 + ε n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hε0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · rw [Filter.eventually_atTop]
    refine ⟨2, fun n hn ↦ ?_⟩
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hge : (n : ℝ) ≤ (rookRecoveryThreshold n : ℝ) :=
      Nat.cast_le.mpr (self_le_rookRecoveryThreshold n)
    have hlog_ge : Real.log (n : ℝ) ≤ Real.log (rookRecoveryThreshold n : ℝ) :=
      Real.log_le_log hnpos hge
    exact (one_le_div hlog_pos).mpr hlog_ge
  · filter_upwards [hev, Filter.eventually_ge_atTop 2] with n hle hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hRpos : (0 : ℝ) < (rookRecoveryThreshold n : ℝ) :=
      lt_of_lt_of_le hnpos (Nat.cast_le.mpr (self_le_rookRecoveryThreshold n))
    have hlog_le : Real.log (rookRecoveryThreshold n : ℝ) ≤ (1 + ε n) * Real.log (n : ℝ) := by
      calc
        Real.log (rookRecoveryThreshold n : ℝ)
          ≤ Real.log ((n : ℝ) ^ (1 + ε n)) := Real.log_le_log hRpos hle
        _ = (1 + ε n) * Real.log (n : ℝ) := by rw [Real.log_rpow hnpos]
    exact (div_le_iff₀ hlog_pos).mpr hlog_le

end Papers.arxiv_2312_16460
