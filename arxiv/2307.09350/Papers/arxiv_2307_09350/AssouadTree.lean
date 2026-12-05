module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Papazov, "The Role of Dimension in
   the Online Chasing Problem", arXiv:2307.09350, https://arxiv.org/abs/2307.09350. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09350.MetricDimension

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pruned Dyadic-Tree Machinery for the Assouad Intermediate-Value Property

This internal module provides the combinatorial dyadic-bucket homogenization and Sturmian
log-power pruning construction used by `Papers.arxiv_2307_09350.AssouadIVP` to prove Theorem
`\ref{ivp}` (Chen–Wu–Wei and Wen–Wu) unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2307_09350.exists_dyadic_scale`: selects a fixed dyadic scale `M = 2 ^ q`
  dominating the dyadic bucket overhead `2 (log₂(λ₂^(q+1)) + 1)`.
* `Papers.arxiv_2307_09350.exists_uniform_pruned_finset`: extracts from any high-dimension
  subset `U` of a doubling space `Z` a pruned separated finite subset `F ⊆ U` of arbitrary tree
  depth `N ≥ 1` whose covering numbers satisfy a uniform Assouad-type upper bound with constant
  independent of both `N` and `U`.
-/

public section

namespace Papers.arxiv_2307_09350

open scoped ENNReal NNReal

/-! ### Sturmian Log-Power Pruning and Dyadic Scale Selection -/

private def sturmianA (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => m j * sturmianA m j

private noncomputable def sturmianP (m : ℕ → ℕ) (θ : ℝ) : ℕ → ℕ
  | 0 => 1
  | j + 1 =>
    min (m j) (Nat.floor (((sturmianA m (j + 1) : ℕ) : ℝ) ^ θ / ((sturmianP m θ j : ℕ) : ℝ))) *
      sturmianP m θ j

/-- Given integer branching factors `m j ≥ 1` (`0 ≤ j < N`) and `θ ∈ (0, 1)`, there exist pruned
branching factors `1 ≤ m' j ≤ m j` whose partial products over every interval `[a, c)` stay within
a factor of `2` of `(∏_{j ∈ [a, c)} m j)^θ`. -/
private theorem sturmian_prune (N : ℕ) (m : ℕ → ℕ) (hm : ∀ j < N, 1 ≤ m j)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ m' : ℕ → ℕ,
      (∀ j < N, 1 ≤ m' j ∧ m' j ≤ m j) ∧
      ∀ a c, a ≤ c → c ≤ N →
        (1 / 2 : ℝ) * (∏ j ∈ Finset.Ico a c, (m j : ℝ)) ^ θ ≤
          (∏ j ∈ Finset.Ico a c, (m' j : ℝ)) ∧
        (∏ j ∈ Finset.Ico a c, (m' j : ℝ)) ≤
          2 * (∏ j ∈ Finset.Ico a c, (m j : ℝ)) ^ θ := by
  let A : ℕ → ℕ := sturmianA m
  let P : ℕ → ℕ := sturmianP m θ
  let m' : ℕ → ℕ := fun j ↦
    min (m j) (Nat.floor (((A (j + 1) : ℕ) : ℝ) ^ θ / ((P j : ℕ) : ℝ)))
  have hA_succ : ∀ j, A (j + 1) = m j * A j := fun _ ↦ rfl
  have hP_succ : ∀ j, P (j + 1) = m' j * P j := fun _ ↦ rfl
  have hA_pos : ∀ j ≤ N, 1 ≤ A j := by
    intro j hj
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [hA_succ]
      exact Nat.mul_pos (hm j (Nat.lt_of_succ_le hj)) (ih (Nat.le_of_succ_le hj))
  have hinv : ∀ j ≤ N,
      1 ≤ P j ∧ (1 / 2 : ℝ) * ((A j : ℕ) : ℝ) ^ θ < ((P j : ℕ) : ℝ) ∧
        ((P j : ℕ) : ℝ) ≤ ((A j : ℕ) : ℝ) ^ θ := by
    intro j hj
    induction j with
    | zero =>
      have hA0 : A 0 = 1 := rfl
      have hP0 : P 0 = 1 := rfl
      rw [hA0, hP0, Nat.cast_one, Real.one_rpow]
      exact ⟨le_rfl, by norm_num, le_rfl⟩
    | succ j ih =>
      have hjN : j < N := Nat.lt_of_succ_le hj
      obtain ⟨hPj1, hPj_low, hPj_up⟩ := ih hjN.le
      have hPj_pos : (0 : ℝ) < ((P j : ℕ) : ℝ) := Nat.cast_pos.mpr hPj1
      have hAj_pos : (0 : ℝ) < ((A j : ℕ) : ℝ) := Nat.cast_pos.mpr (hA_pos j hjN.le)
      have hmj_ge1 : (1 : ℝ) ≤ (m j : ℝ) := by exact_mod_cast hm j hjN
      have hmj_pos : (0 : ℝ) < (m j : ℝ) := by linarith
      set q : ℝ := ((A (j + 1) : ℕ) : ℝ) ^ θ / ((P j : ℕ) : ℝ)
      have hA1_rpow : ((A (j + 1) : ℕ) : ℝ) ^ θ = (m j : ℝ) ^ θ * ((A j : ℕ) : ℝ) ^ θ := by
        rw [hA_succ, Nat.cast_mul, Real.mul_rpow hmj_pos.le hAj_pos.le]
      have hmj_rpow_ge1 : (1 : ℝ) ≤ (m j : ℝ) ^ θ := Real.one_le_rpow hmj_ge1 hθ0.le
      have hq_ge1 : 1 ≤ q := by
        dsimp only [q]
        rw [one_le_div hPj_pos, hA1_rpow]
        calc ((P j : ℕ) : ℝ) ≤ ((A j : ℕ) : ℝ) ^ θ := hPj_up
          _ = 1 * ((A j : ℕ) : ℝ) ^ θ := (one_mul _).symm
          _ ≤ (m j : ℝ) ^ θ * ((A j : ℕ) : ℝ) ^ θ :=
              mul_le_mul_of_nonneg_right hmj_rpow_ge1 (Real.rpow_nonneg hAj_pos.le _)
      have hfl_ge1 : 1 ≤ Nat.floor q := Nat.le_floor (by exact_mod_cast hq_ge1)
      have hm'_ge1 : 1 ≤ m' j := le_min (hm j hjN) hfl_ge1
      refine ⟨?_, ?_, ?_⟩
      · rw [hP_succ]; exact Nat.mul_pos hm'_ge1 hPj1
      · rw [hP_succ, Nat.cast_mul]
        rcases min_cases (m j) (Nat.floor q) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · have hm'_eq : m' j = m j := hmin
          rw [hm'_eq, hA1_rpow]
          have hmj_rpow_le : (m j : ℝ) ^ θ ≤ (m j : ℝ) := by
            calc (m j : ℝ) ^ θ ≤ (m j : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hmj_ge1 hθ1.le
              _ = (m j : ℝ) := Real.rpow_one _
          have h1 : (m j : ℝ) * ((1 / 2 : ℝ) * ((A j : ℕ) : ℝ) ^ θ) <
              (m j : ℝ) * ((P j : ℕ) : ℝ) := mul_lt_mul_of_pos_left hPj_low hmj_pos
          have hnn : 0 ≤ (1 / 2 : ℝ) * ((A j : ℕ) : ℝ) ^ θ := by positivity
          have h2 : (1 / 2 : ℝ) * ((m j : ℝ) ^ θ * ((A j : ℕ) : ℝ) ^ θ) ≤
              (m j : ℝ) * ((1 / 2 : ℝ) * ((A j : ℕ) : ℝ) ^ θ) := by
            nlinarith only [hmj_rpow_le, hnn]
          linarith only [h1, h2]
        · have hm'_eq : m' j = Nat.floor q := hmin
          rw [hm'_eq]
          have hq_lt : q < (Nat.floor q : ℝ) + 1 := Nat.lt_floor_add_one q
          have hfl_r : (1 : ℝ) ≤ (Nat.floor q : ℝ) := by exact_mod_cast hfl_ge1
          have hhalf : q / 2 < (Nat.floor q : ℝ) := by linarith only [hq_lt, hfl_r]
          have hmul := mul_lt_mul_of_pos_right hhalf hPj_pos
          have hqmul : q / 2 * ((P j : ℕ) : ℝ) = (1 / 2 : ℝ) * ((A (j + 1) : ℕ) : ℝ) ^ θ := by
            dsimp only [q]; field_simp [hPj_pos.ne']
          linarith only [hmul, hqmul]
      · rw [hP_succ, Nat.cast_mul]
        have hm'_le : (m' j : ℝ) ≤ q := by
          have h1 : (m' j : ℝ) ≤ (Nat.floor q : ℝ) := by exact_mod_cast min_le_right _ _
          exact h1.trans (Nat.floor_le (by linarith only [hq_ge1]))
        calc (m' j : ℝ) * ((P j : ℕ) : ℝ) ≤ q * ((P j : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hm'_le hPj_pos.le
          _ = ((A (j + 1) : ℕ) : ℝ) ^ θ := div_mul_cancel₀ _ hPj_pos.ne'
  have hA_prod : ∀ a c, a ≤ c →
      ((A c : ℕ) : ℝ) = (∏ j ∈ Finset.Ico a c, (m j : ℝ)) * ((A a : ℕ) : ℝ) := by
    intro a c hac
    induction c, hac using Nat.le_induction with
    | base => simp
    | succ c hac ih =>
      rw [Finset.prod_Ico_succ_top hac, hA_succ, Nat.cast_mul, ih]; ring
  have hP_prod : ∀ a c, a ≤ c →
      ((P c : ℕ) : ℝ) = (∏ j ∈ Finset.Ico a c, (m' j : ℝ)) * ((P a : ℕ) : ℝ) := by
    intro a c hac
    induction c, hac using Nat.le_induction with
    | base => simp
    | succ c hac ih =>
      rw [Finset.prod_Ico_succ_top hac, hP_succ, Nat.cast_mul, ih]; ring
  refine ⟨m', fun j hj ↦ ?_, fun a c hac hcN ↦ ?_⟩
  · obtain ⟨hPj1, _, hPj_up⟩ := hinv j hj.le
    have hPj_pos : (0 : ℝ) < (P j : ℝ) := Nat.cast_pos.mpr hPj1
    have hAj_pos : (0 : ℝ) < (A j : ℝ) := Nat.cast_pos.mpr (hA_pos j hj.le)
    have hmj_ge1 : (1 : ℝ) ≤ (m j : ℝ) := by exact_mod_cast hm j hj
    have hq_ge1 : 1 ≤ (A (j + 1) : ℝ) ^ θ / (P j : ℝ) := by
      rw [one_le_div hPj_pos, hA_succ, Nat.cast_mul, Real.mul_rpow (by linarith) hAj_pos.le]
      calc (P j : ℝ) ≤ (A j : ℝ) ^ θ := hPj_up
        _ = 1 * (A j : ℝ) ^ θ := (one_mul _).symm
        _ ≤ (m j : ℝ) ^ θ * (A j : ℝ) ^ θ :=
            mul_le_mul_of_nonneg_right (Real.one_le_rpow hmj_ge1 hθ0.le)
              (Real.rpow_nonneg hAj_pos.le _)
    exact ⟨le_min (hm j hj) (Nat.le_floor (by exact_mod_cast hq_ge1)), min_le_left _ _⟩
  · obtain ⟨hPa1, hPa_low, hPa_up⟩ := hinv a (hac.trans hcN)
    obtain ⟨hPc1, hPc_low, hPc_up⟩ := hinv c hcN
    have hAa_pos : (0 : ℝ) < (A a : ℝ) := Nat.cast_pos.mpr (hA_pos a (hac.trans hcN))
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.Ico a c, (m j : ℝ) :=
      Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hAc_rpow : (A c : ℝ) ^ θ =
        (∏ j ∈ Finset.Ico a c, (m j : ℝ)) ^ θ * (A a : ℝ) ^ θ := by
      rw [hA_prod a c hac, Real.mul_rpow hprod_nn hAa_pos.le]
    have hAa_rpow_pos : 0 < (A a : ℝ) ^ θ := Real.rpow_pos_of_pos hAa_pos θ
    rw [hP_prod a c hac] at hPc_low hPc_up
    constructor
    · have h1 : (1 / 2 : ℝ) * ((∏ j ∈ Finset.Ico a c, (m j : ℝ)) ^ θ * (A a : ℝ) ^ θ) <
          (∏ j ∈ Finset.Ico a c, (m' j : ℝ)) * (P a : ℝ) := by
        simpa [hAc_rpow] using hPc_low
      have h2 : (∏ j ∈ Finset.Ico a c, (m' j : ℝ)) * (P a : ℝ) ≤
          (∏ j ∈ Finset.Ico a c, (m' j : ℝ)) * (A a : ℝ) ^ θ :=
        mul_le_mul_of_nonneg_left hPa_up (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      have h3 : (1 / 2 : ℝ) * (∏ j ∈ Finset.Ico a c, (m j : ℝ)) ^ θ * (A a : ℝ) ^ θ <
          (∏ j ∈ Finset.Ico a c, (m' j : ℝ)) * (A a : ℝ) ^ θ := by linarith only [h1, h2]
      exact le_of_lt (lt_of_mul_lt_mul_right h3 hAa_rpow_pos.le)
    · have h1 : (∏ j ∈ Finset.Ico a c, (m' j : ℝ)) * ((1 / 2 : ℝ) * (A a : ℝ) ^ θ) ≤
          (∏ j ∈ Finset.Ico a c, (m' j : ℝ)) * (P a : ℝ) :=
        mul_le_mul_of_nonneg_left hPa_low.le (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      have h2 : (∏ j ∈ Finset.Ico a c, (m' j : ℝ)) * ((1 / 2 : ℝ) * (A a : ℝ) ^ θ) ≤
          (∏ j ∈ Finset.Ico a c, (m j : ℝ)) ^ θ * (A a : ℝ) ^ θ := by
        linarith only [h1, hAc_rpow ▸ hPc_up]
      have h3 : (∏ j ∈ Finset.Ico a c, (m' j : ℝ)) * (A a : ℝ) ^ θ ≤
          (2 * (∏ j ∈ Finset.Ico a c, (m j : ℝ)) ^ θ) * (A a : ℝ) ^ θ := by linarith only [h2]
      exact le_of_mul_le_mul_right h3 hAa_rpow_pos

/-- Existence of a fixed dyadic scale factor `M = 2 ^ q` (`q ≥ 5`) whose dyadic bucket factor
`2 * (log₂(λ₂^(q+1)) + 1)` is dominated by `M ^ ε` for any `ε > 0`. -/
theorem exists_dyadic_scale (lam2 : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, 5 ≤ q ∧
      2 * ((Nat.log 2 (lam2 ^ (q + 1)) + 1 : ℕ) : ℝ) ≤ (((2 ^ q : ℕ) : ℝ)) ^ ε := by
  set η : ℝ := (2 : ℝ) ^ ε - 1
  have hη : 0 < η := sub_pos.mpr (Real.one_lt_rpow one_lt_two hε)
  set c : ℕ := Nat.log 2 lam2 + 1
  have hlam2_lt : lam2 < 2 ^ c := Nat.lt_pow_succ_log_self (by norm_num) lam2
  set K : ℝ := 2 * ((c : ℝ) * 3 + 1)
  set k : ℕ := max 3 (Nat.ceil (K / η ^ 2) + 1)
  have hk3 : 3 ≤ k := le_max_left _ _
  refine ⟨2 * k, by omega, ?_⟩
  have hpow_le : lam2 ^ (2 * k + 1) ≤ 2 ^ (c * (2 * k + 1)) := by
    calc lam2 ^ (2 * k + 1) ≤ (2 ^ c) ^ (2 * k + 1) := Nat.pow_le_pow_left hlam2_lt.le _
      _ = 2 ^ (c * (2 * k + 1)) := (Nat.pow_mul 2 c _).symm
  have hlog_le : Nat.log 2 (lam2 ^ (2 * k + 1)) ≤ c * (2 * k + 1) := by
    calc Nat.log 2 (lam2 ^ (2 * k + 1))
        ≤ Nat.log 2 (2 ^ (c * (2 * k + 1))) := Nat.log_mono_right hpow_le
      _ = c * (2 * k + 1) := Nat.log_pow (by norm_num) _
  have hlhs : 2 * ((Nat.log 2 (lam2 ^ (2 * k + 1)) + 1 : ℕ) : ℝ) ≤ K * (k : ℝ) := by
    have h1 : ((Nat.log 2 (lam2 ^ (2 * k + 1)) + 1 : ℕ) : ℝ) ≤ (c : ℝ) * (2 * (k : ℝ) + 1) + 1 := by
      exact_mod_cast Nat.add_le_add_right hlog_le 1
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (by norm_num : 1 ≤ 3) hk3
    have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    dsimp only [K]
    nlinarith only [h1, hk1, hc_nn]
  have hrhs : K * (k : ℝ) ≤ (((2 ^ (2 * k) : ℕ) : ℝ)) ^ ε := by
    have hpow_eq : (((2 ^ (2 * k) : ℕ) : ℝ)) ^ ε = ((1 + η) ^ k) ^ 2 := by
      have h1 : (1 + η) = (2 : ℝ) ^ ε := by dsimp only [η]; ring
      rw [h1, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        mul_comm ((2 * k : ℕ) : ℝ) ε, Real.rpow_mul (by norm_num), Real.rpow_natCast, pow_mul']
    rw [hpow_eq]
    have hbern : 1 + (k : ℝ) * η ≤ (1 + η) ^ k := one_add_mul_le_pow (by linarith only [hη]) k
    have hnn : 0 ≤ (k : ℝ) * η := by positivity
    have hsq : ((k : ℝ) * η) ^ 2 ≤ ((1 + η) ^ k) ^ 2 := by nlinarith only [hbern, hnn]
    have hk_ge : K / η ^ 2 ≤ (k : ℝ) := by
      have h1 : Nat.ceil (K / η ^ 2) ≤ k := le_trans (Nat.le_succ _) (le_max_right _ _)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hKk : K ≤ (k : ℝ) * η ^ 2 := (div_le_iff₀ (sq_pos_of_pos hη)).mp hk_ge
    have hk_pos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc K * (k : ℝ) ≤ ((k : ℝ) * η ^ 2) * (k : ℝ) := mul_le_mul_of_nonneg_right hKk hk_pos
      _ = ((k : ℝ) * η) ^ 2 := by ring
      _ ≤ ((1 + η) ^ k) ^ 2 := hsq
  exact hlhs.trans hrhs

/-! ### Dyadic Bucket Homogenization and Separated-Net Extraction -/

/-- Bottom-up dyadic bucket homogenization on a bounded-degree finite rooted tree `V 0, ..., V N`
(`V 0 = {x₀}`). -/
private theorem dyadic_bucket_homogenize {Z : Type*} (N D : ℕ)
    (x₀ : Z) (V : ℕ → Finset Z) (hV0 : V 0 = {x₀}) (hVN_ne : (V N).Nonempty)
    (ch : ℕ → Z → Finset Z)
    (hch_part : ∀ j < N, ∀ u ∈ V (j + 1), ∃! v ∈ V j, u ∈ ch j v)
    (hch_card : ∀ j < N, ∀ v ∈ V j, (ch j v).card ≤ D) :
    ∃ (m : ℕ → ℕ) (S_lvl : ℕ → Finset Z) (K : ℕ → Z → Finset Z),
      (∀ j < N, 1 ≤ m j) ∧
      x₀ ∈ S_lvl 0 ∧
      (∀ j ≤ N, S_lvl j ⊆ V j) ∧
      (∀ j < N, ∀ v ∈ S_lvl j, K j v ⊆ ch j v ∧ K j v ⊆ S_lvl (j + 1) ∧ (K j v).card = m j) ∧
      ((V N).card : ℝ) ≤
        ((2 * (Nat.log 2 D + 1) : ℕ) : ℝ) ^ N * (∏ j ∈ Finset.range N, (m j : ℝ)) := by
  classical
  set L : ℕ := Nat.log 2 D + 1
  have hL_pos : 1 ≤ L := Nat.succ_pos _
  have hbuild : ∀ h ≤ N,
      ∃ (m : ℕ → ℕ) (S_lvl : ℕ → Finset Z) (K : ℕ → Z → Finset Z),
        (∀ j, N - h ≤ j → j < N → 1 ≤ m j) ∧
        (S_lvl (N - h)).Nonempty ∧
        (∀ j, N - h ≤ j → j ≤ N → S_lvl j ⊆ V j) ∧
        (∀ j, N - h ≤ j → j < N → ∀ v ∈ S_lvl j,
          K j v ⊆ ch j v ∧ K j v ⊆ S_lvl (j + 1) ∧ (K j v).card = m j) ∧
        ((V N).card : ℝ) ≤
          ((2 * L : ℕ) : ℝ) ^ h * ((S_lvl (N - h)).card : ℝ) *
            (∏ j ∈ Finset.Ico (N - h) N, (m j : ℝ)) := by
    intro h hh
    induction h with
    | zero =>
      refine ⟨fun _ ↦ 1, fun _ ↦ V N, fun _ _ ↦ ∅, fun _ _ _ ↦ le_rfl,
        by simpa using hVN_ne, fun j hj1 hj2 ↦ by
          have : j = N := by omega
          subst this; exact Finset.Subset.refl _,
        fun j hj1 hj2 ↦ by omega, ?_⟩
      simp
    | succ h ih =>
      obtain ⟨m_prev, S_prev, K_prev, hm_prev, hSne, hSsub, hKprev, hcard_prev⟩ :=
        ih (Nat.le_of_succ_le hh)
      set j₀ : ℕ := N - (h + 1)
      have hj₀_lt : j₀ < N := by omega
      have hj₀_succ : j₀ + 1 = N - h := by omega
      let Sh : Finset Z := S_prev (j₀ + 1)
      have hSh_sub : Sh ⊆ V (j₀ + 1) := by
        rw [← hj₀_succ] at hSsub
        exact hSsub (j₀ + 1) le_rfl (by omega)
      have hSh_ne : Sh.Nonempty := by simpa [Sh, hj₀_succ] using hSne
      let deg : Z → ℕ := fun v ↦ (ch j₀ v ∩ Sh).card
      have hsum_deg : ∑ v ∈ V j₀, deg v = Sh.card := by
        have hbi : Sh = (V j₀).biUnion (fun v ↦ ch j₀ v ∩ Sh) := by
          ext u
          simp only [Finset.mem_biUnion, Finset.mem_inter]
          constructor
          · intro hu
            obtain ⟨v, ⟨hvV, huv⟩, _⟩ := hch_part j₀ hj₀_lt u (hSh_sub hu)
            exact ⟨v, hvV, huv, hu⟩
          · rintro ⟨_, _, _, hu⟩; exact hu
        have hdisj : Set.PairwiseDisjoint (V j₀ : Set Z) (fun v ↦ ch j₀ v ∩ Sh) := by
          intro v₁ hv₁ v₂ hv₂ hne
          change Disjoint (ch j₀ v₁ ∩ Sh) (ch j₀ v₂ ∩ Sh)
          rw [Finset.disjoint_left]
          intro u hu₁ hu₂
          obtain ⟨_, _, huniq⟩ := hch_part j₀ hj₀_lt u (hSh_sub (Finset.mem_inter.mp hu₁).2)
          have h1 := huniq v₁ ⟨hv₁, (Finset.mem_inter.mp hu₁).1⟩
          have h2 := huniq v₂ ⟨hv₂, (Finset.mem_inter.mp hu₂).1⟩
          exact hne (h1.trans h2.symm)
        conv_rhs => rw [hbi, Finset.card_biUnion hdisj]
      let V_act : Finset Z := (V j₀).filter (fun v ↦ 1 ≤ deg v)
      have hsum_act : ∑ v ∈ V_act, deg v = Sh.card := by
        rw [← hsum_deg]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun v hvV hv ↦ ?_
        simp only [V_act, Finset.mem_filter, not_and, not_le] at hv
        have := hv hvV
        omega
      let bucket : ℕ → Finset Z := fun b ↦ V_act.filter (fun v ↦ Nat.log 2 (deg v) = b)
      have hbucket_sum : ∑ b ∈ Finset.range L, ∑ v ∈ bucket b, deg v = Sh.card := by
        rw [← hsum_act]
        have hmaps : ∀ v ∈ V_act, Nat.log 2 (deg v) ∈ Finset.range L := by
          intro v hv
          rw [Finset.mem_range]
          have hvV : v ∈ V j₀ := (Finset.mem_filter.mp hv).1
          have hdeg_le : deg v ≤ D :=
            (Finset.card_le_card Finset.inter_subset_left).trans (hch_card j₀ hj₀_lt v hvV)
          exact Nat.lt_succ_of_le (Nat.log_mono_right hdeg_le)
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      obtain ⟨b_star, _, hb_max⟩ := Finset.exists_max_image (Finset.range L)
        (fun b ↦ ∑ v ∈ bucket b, deg v) ⟨0, Finset.mem_range.mpr hL_pos⟩
      have hSh_le_L : Sh.card ≤ L * ∑ v ∈ bucket b_star, deg v := by
        calc Sh.card = ∑ b ∈ Finset.range L, ∑ v ∈ bucket b, deg v := hbucket_sum.symm
          _ ≤ ∑ _ ∈ Finset.range L, ∑ v ∈ bucket b_star, deg v :=
              Finset.sum_le_sum fun b hb ↦ hb_max b hb
          _ = L * ∑ v ∈ bucket b_star, deg v := by simp
      have hbucket_le : ∑ v ∈ bucket b_star, deg v ≤ (bucket b_star).card * (2 * 2 ^ b_star) := by
        calc ∑ v ∈ bucket b_star, deg v
            ≤ ∑ _ ∈ bucket b_star, (2 * 2 ^ b_star) := by
              refine Finset.sum_le_sum fun v hv ↦ ?_
              have hlog_eq : Nat.log 2 (deg v) = b_star := (Finset.mem_filter.mp hv).2
              have hlt : deg v < 2 ^ (b_star + 1) := by
                rw [← hlog_eq]; exact Nat.lt_pow_succ_log_self (by norm_num) (deg v)
              rw [pow_succ'] at hlt
              exact hlt.le
          _ = (bucket b_star).card * (2 * 2 ^ b_star) := by simp
      have hSh_bound : Sh.card ≤ (2 * L) * (bucket b_star).card * 2 ^ b_star := by
        calc Sh.card ≤ L * ∑ v ∈ bucket b_star, deg v := hSh_le_L
          _ ≤ L * ((bucket b_star).card * (2 * 2 ^ b_star)) :=
              Nat.mul_le_mul_left L hbucket_le
          _ = (2 * L) * (bucket b_star).card * 2 ^ b_star := by ring
      have hbucket_ne : (bucket b_star).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.card_empty, mul_zero, zero_mul] at hSh_bound
        exact Nat.not_lt_zero _ (lt_of_lt_of_le hSh_ne.card_pos hSh_bound)
      have hchoose : ∀ v : Z, ∃ F : Finset Z,
          v ∈ bucket b_star → F ⊆ ch j₀ v ∩ Sh ∧ F.card = 2 ^ b_star := by
        intro v
        by_cases hv : v ∈ bucket b_star
        · have hv_act := (Finset.mem_filter.mp hv).1
          have hdeg_pos : 1 ≤ deg v := (Finset.mem_filter.mp hv_act).2
          have hlog_eq : Nat.log 2 (deg v) = b_star := (Finset.mem_filter.mp hv).2
          have hpow_le : 2 ^ b_star ≤ (ch j₀ v ∩ Sh).card := by
            rw [← hlog_eq]; exact Nat.pow_log_le_self 2 (by omega)
          obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hpow_le
          exact ⟨F, fun _ ↦ ⟨hFsub, hFcard⟩⟩
        · exact ⟨∅, fun h ↦ absurd h hv⟩
      choose K₀ hK₀ using hchoose
      let m_new : ℕ → ℕ := fun j ↦ if j = j₀ then 2 ^ b_star else m_prev j
      let S_new : ℕ → Finset Z := fun j ↦ if j = j₀ then bucket b_star else S_prev j
      let K_new : ℕ → Z → Finset Z := fun j v ↦ if j = j₀ then K₀ v else K_prev j v
      refine ⟨m_new, S_new, K_new, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj1 hj2
        by_cases hjj : j = j₀
        · subst hjj; simp only [m_new, ↓reduceIte]; exact Nat.one_le_two_pow
        · simp only [m_new, hjj, ↓reduceIte]
          exact hm_prev j (by omega) hj2
      · simpa [S_new, j₀] using hbucket_ne
      · intro j hj1 hj2
        by_cases hjj : j = j₀
        · subst hjj
          simp only [S_new, ↓reduceIte]
          exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        · simp only [S_new, hjj, ↓reduceIte]
          exact hSsub j (by omega) hj2
      · intro j hj1 hj2 v hv
        by_cases hjj : j = j₀
        · subst hjj
          simp only [S_new, K_new, m_new, ↓reduceIte] at hv ⊢
          have hne_succ : j₀ + 1 ≠ j₀ := by omega
          simp only [hne_succ, ↓reduceIte]
          obtain ⟨hsub, hcard⟩ := hK₀ v hv
          exact ⟨hsub.trans Finset.inter_subset_left, hsub.trans Finset.inter_subset_right, hcard⟩
        · have hj_ge : N - h ≤ j := by omega
          have hne_succ : j + 1 ≠ j₀ := by omega
          simp only [S_new, K_new, m_new, hjj, hne_succ, ↓reduceIte] at hv ⊢
          exact hKprev j hj_ge hj2 v hv
      · have hIco_eq : Finset.Ico j₀ N = insert j₀ (Finset.Ico (N - h) N) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot_mem : j₀ ∉ Finset.Ico (N - h) N := by simp only [Finset.mem_Ico]; omega
        have hprod_eq : ∏ j ∈ Finset.Ico j₀ N, (m_new j : ℝ) =
            ((2 ^ b_star : ℕ) : ℝ) * ∏ j ∈ Finset.Ico (N - h) N, (m_prev j : ℝ) := by
          rw [hIco_eq, Finset.prod_insert hnot_mem]
          simp only [m_new, ↓reduceIte]
          congr 1
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hne : j ≠ j₀ := by rw [Finset.mem_Ico] at hj; omega
          simp [hne]
        have hS_eq : S_new j₀ = bucket b_star := by simp [S_new]
        have hSh_real : (Sh.card : ℝ) ≤
            ((2 * L : ℕ) : ℝ) * ((bucket b_star).card : ℝ) * ((2 ^ b_star : ℕ) : ℝ) := by
          exact_mod_cast hSh_bound
        change ((V N).card : ℝ) ≤
          ((2 * L : ℕ) : ℝ) ^ (h + 1) * ((S_new j₀).card : ℝ) *
            ∏ j ∈ Finset.Ico j₀ N, (m_new j : ℝ)
        rw [hS_eq, hprod_eq]
        have hSh_id : (S_prev (N - h)).card = Sh.card := by simp [Sh, hj₀_succ]
        rw [hSh_id] at hcard_prev
        have hnn1 : 0 ≤ ((2 * L : ℕ) : ℝ) ^ h := by positivity
        have hnn2 : 0 ≤ ∏ j ∈ Finset.Ico (N - h) N, (m_prev j : ℝ) :=
          Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
        calc ((V N).card : ℝ)
            ≤ ((2 * L : ℕ) : ℝ) ^ h * (Sh.card : ℝ) *
                ∏ j ∈ Finset.Ico (N - h) N, (m_prev j : ℝ) := hcard_prev
          _ ≤ ((2 * L : ℕ) : ℝ) ^ h *
                (((2 * L : ℕ) : ℝ) * ((bucket b_star).card : ℝ) * ((2 ^ b_star : ℕ) : ℝ)) *
                ∏ j ∈ Finset.Ico (N - h) N, (m_prev j : ℝ) := by gcongr
          _ = ((2 * L : ℕ) : ℝ) ^ (h + 1) * ((bucket b_star).card : ℝ) *
                (((2 ^ b_star : ℕ) : ℝ) * ∏ j ∈ Finset.Ico (N - h) N, (m_prev j : ℝ)) := by
              rw [pow_succ]; ring
  obtain ⟨m, S_lvl, K, hm, hSne, hSsub, hK, hcard⟩ := hbuild N le_rfl
  simp only [Nat.sub_self, Nat.Ico_zero_eq_range] at hm hSne hSsub hK hcard
  have hS0_eq : S_lvl 0 = {x₀} := by
    have hsub : S_lvl 0 ⊆ {x₀} := hV0 ▸ hSsub 0 le_rfl (Nat.zero_le N)
    obtain ⟨y, hy⟩ := hSne
    have hyx : y = x₀ := Finset.mem_singleton.mp (hsub hy)
    subst hyx
    exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hy)
  refine ⟨m, S_lvl, K, fun j hj ↦ hm j (Nat.zero_le _) hj,
    by rw [hS0_eq]; exact Finset.mem_singleton_self x₀,
    fun j hj ↦ hSsub j (Nat.zero_le _) hj,
    fun j hj ↦ hK j (Nat.zero_le _) hj, ?_⟩
  rw [hS0_eq, Finset.card_singleton, Nat.cast_one, mul_one] at hcard
  exact hcard

/-- Covering-number upper bound for a finite `r`-separated subset inside `B(z, 3 r)` in a doubling
space: `A.card ≤ lam2 ^ 3`. -/
private theorem card_le_cube_of_separated {Z : Type*} [PseudoMetricSpace Z] {lam2 : ℕ}
    (hlam2 : gammaCoverConst Z 2 ≤ (lam2 : ℕ∞)) {z : Z} {r : ℝ} (hr : 0 < r)
    {A : Finset Z} (hsub : (A : Set Z) ⊆ Metric.ball z (3 * r))
    (hsep : (A : Set Z).Pairwise fun x y ↦ r ≤ dist x y) :
    A.card ≤ lam2 ^ 3 := by
  have h1 : (A.card : ℕ∞) ≤ openCoveringNumber (r / 2) (Metric.ball z (3 * r)) := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact encard_le_openCoveringNumber_half_of_pairwise hsub hsep
  have h2 : openCoveringNumber (r / 2) (Metric.ball z (3 * r)) ≤
      openCoveringNumber (3 * r / (2 : ℝ) ^ 3) (Metric.ball z (3 * r)) :=
    openCoveringNumber_anti_radius (by linarith)
  have h3 : openCoveringNumber (3 * r / (2 : ℝ) ^ 3) (Metric.ball z (3 * r)) ≤
      (gammaCoverConst Z 2) ^ 3 :=
    openCoveringNumber_ball_div_pow_le one_lt_two z (by positivity) 3
  have h4 : (A.card : ℕ∞) ≤ ((lam2 ^ 3 : ℕ) : ℕ∞) := by
    calc (A.card : ℕ∞) ≤ (gammaCoverConst Z 2) ^ 3 := h1.trans (h2.trans h3)
      _ ≤ (lam2 : ℕ∞) ^ 3 := pow_le_pow_left' hlam2 3
      _ = ((lam2 ^ 3 : ℕ) : ℕ∞) := (Nat.cast_pow lam2 3).symm
  exact_mod_cast h4

/-- From `ENNReal.ofReal α < assouadDim U` inside a doubling ambient space `Z`, extract a ball
`B(x₀, R)` and a finite `(R / (2 ^ q)^N)`-separated net `P ⊆ U ∩ B(x₀, R)` of cardinality at least
`((2 ^ q)^N)^α`. -/
private theorem exists_large_separated_net {Z : Type*} [PseudoMetricSpace Z]
    {lam2 q N : ℕ} (hlam2 : gammaCoverConst Z 2 ≤ (lam2 : ℕ∞)) (hq : 1 ≤ q) (hN : 1 ≤ N)
    {α : ℝ} (hα : 0 < α) {U : Set Z} (hU : ENNReal.ofReal α < assouadDim U) :
    let M : ℕ := 2 ^ q
    ∃ (x₀ : Z) (R : ℝ) (P : Finset Z),
      0 < R ∧ P.Nonempty ∧ (P : Set Z) ⊆ U ∧ (P : Set Z) ⊆ Metric.ball x₀ R ∧
      ((P : Set Z).Pairwise fun x y ↦ R / (M : ℝ) ^ N ≤ dist x y) ∧
      (M : ℝ) ^ (α * (N : ℝ)) ≤ (P.card : ℝ) := by
  classical
  set M : ℕ := 2 ^ q
  have hM_ge2 : 2 ≤ M := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  set γ : ℝ := (M : ℝ) ^ N
  have hγ_gt1 : 1 < γ := one_lt_pow₀ hM_gt1 (by omega)
  have hγ_pos : 0 < γ := by linarith
  have hdim_gt : ENNReal.ofReal α < gammaCoverDim U γ :=
    lt_of_lt_of_le hU (assouadDim_le_gammaCoverDim U hγ_gt1)
  set k₀ : ℕ := Nat.floor ((M : ℝ) ^ (α * (N : ℝ)))
  have hconst_gt : (k₀ : ℕ∞) < gammaCoverConst U γ := by
    by_contra hle
    push Not at hle
    have hk₀_le : (k₀ : ℝ) ≤ γ ^ α := by
      have h1 : (k₀ : ℝ) ≤ (M : ℝ) ^ (α * (N : ℝ)) := Nat.floor_le (by positivity)
      have h2 : γ ^ α = (M : ℝ) ^ (α * (N : ℝ)) := by
        dsimp only [γ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, mul_comm]
      linarith only [h1, h2]
    have htop_ne : gammaCoverConst U γ ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
    lift gammaCoverConst U γ to ℕ using htop_ne with m hm
    have hdim_le : gammaCoverDim U γ ≤ ENNReal.ofReal α := by
      rw [gammaCoverDim_of_const_eq_coe hm.symm]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [hα.le]
      · have hm_le : (m : ℝ) ≤ γ ^ α := (by exact_mod_cast hle : (m : ℝ) ≤ (k₀ : ℝ)).trans hk₀_le
        calc Real.logb γ (m : ℝ) ≤ Real.logb γ (γ ^ α) :=
              Real.logb_le_logb_of_le hγ_gt1 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)) hm_le
          _ = α := Real.logb_rpow hγ_pos hγ_gt1.ne'
    exact not_lt_of_ge hdim_le hdim_gt
  obtain ⟨x₀U, R, hR_pos, hcov_gt⟩ := lt_gammaCoverConst_iff.mp hconst_gt
  set x₀ : Z := x₀U.1
  obtain ⟨P_U, hP_U⟩ := exists_isEpsNet (div_pos hR_pos hγ_pos) (Metric.ball x₀U R)
  let P_set : Set Z := Subtype.val '' P_U
  have hP_sub_U : P_set ⊆ U := by rintro _ ⟨u, _, rfl⟩; exact u.2
  have hP_sub_ball : P_set ⊆ Metric.ball x₀ R := by
    rintro _ ⟨u, hu, rfl⟩; exact hP_U.subset hu
  have hP_sep : P_set.Pairwise fun x y ↦ R / γ ≤ dist x y := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    exact hP_U.pairwise hu hv (fun h ↦ hne (congrArg Subtype.val h))
  have hP_fin : P_set.Finite := by
    have h1 : P_set.encard ≤ openCoveringNumber (R / γ / 2) (Metric.ball x₀ R) :=
      encard_le_openCoveringNumber_half_of_pairwise hP_sub_ball hP_sep
    have h2 : openCoveringNumber (R / γ / 2) (Metric.ball x₀ R) ≤
        (gammaCoverConst Z 2) ^ (q * N + 1) := by
      have hrad : R / (2 : ℝ) ^ (q * N + 1) = R / γ / 2 := by
        dsimp only [γ, M]
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, pow_succ, div_div]
      rw [← hrad]
      exact openCoveringNumber_ball_div_pow_le one_lt_two x₀ hR_pos (q * N + 1)
    have hne : P_set.encard ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (h1.trans h2)
      have hlam_pow : (gammaCoverConst Z 2) ^ (q * N + 1) ≤ ((lam2 ^ (q * N + 1) : ℕ) : ℕ∞) := by
        rw [Nat.cast_pow]; exact pow_le_pow_left' hlam2 _
      exact ne_top_of_le_ne_top (by simp) hlam_pow
    exact Set.encard_ne_top_iff.mp hne
  let P : Finset Z := hP_fin.toFinset
  have hP_coe : (P : Set Z) = P_set := hP_fin.coe_toFinset
  have hP_card_gt : (M : ℝ) ^ (α * (N : ℝ)) ≤ (P.card : ℝ) := by
    have hlt_enat : (k₀ : ℕ∞) < (P.card : ℕ∞) := by
      calc (k₀ : ℕ∞) < openCoveringNumber (R / γ) (Metric.ball x₀U R) := hcov_gt
        _ ≤ P_U.encard := hP_U.le_encard
        _ = P_set.encard := (Subtype.val_injective.encard_image P_U).symm
        _ = (P.card : ℕ∞) := by rw [← hP_coe, Set.encard_coe_eq_coe_finsetCard]
    have hlt_nat : k₀ < P.card := by exact_mod_cast hlt_enat
    have h1 : (M : ℝ) ^ (α * (N : ℝ)) < (k₀ + 1 : ℝ) := Nat.lt_floor_add_one _
    have h2 : (k₀ + 1 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hlt_nat
    linarith only [h1, h2]
  have hP_ne : P.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0, Finset.card_empty, Nat.cast_zero] at hP_card_gt
    exact not_lt_of_ge hP_card_gt (Real.rpow_pos_of_pos hM_pos _)
  exact ⟨x₀, R, P, hR_pos, hP_ne, hP_coe ▸ hP_sub_U, hP_coe ▸ hP_sub_ball, hP_coe ▸ hP_sep,
    hP_card_gt⟩

/-- Iterate a tree child operator `step` for `d` levels starting from `(a, v)`. -/
private def treeOf {Z : Type*} [DecidableEq Z] (step : ℕ → Z → Finset Z) (a : ℕ) :
    ℕ → Z → Finset Z
  | 0, v => {v}
  | d + 1, v => (treeOf step a d v).biUnion (step (a + d))

private theorem treeOf_add {Z : Type*} [DecidableEq Z] (step : ℕ → Z → Finset Z) (a d₁ d₂ : ℕ)
    (v : Z) :
    treeOf step a (d₁ + d₂) v = (treeOf step a d₁ v).biUnion (treeOf step (a + d₁) d₂) := by
  induction d₂ with
  | zero => simp [treeOf]
  | succ d₂ ih =>
    change (treeOf step a (d₁ + d₂) v).biUnion (step (a + (d₁ + d₂))) =
      (treeOf step a d₁ v).biUnion (fun w ↦ (treeOf step (a + d₁) d₂ w).biUnion
        (step ((a + d₁) + d₂)))
    rw [ih, Nat.add_assoc, Finset.biUnion_biUnion]

/-- Walk `d` parent steps upward from level `a + d` to level `a`. -/
private def stepDown {Z : Type*} (par : ℕ → Z → Z) : ℕ → ℕ → Z → Z
  | 0, _, u => u
  | d + 1, a, u => stepDown par d a (par (a + d) u)

private theorem stepDown_dist {Z : Type*} [PseudoMetricSpace Z] {N M : ℕ} (hM : 2 ≤ M)
    {R : ℝ} (hR : 0 < R) (V : ℕ → Finset Z) (par : ℕ → Z → Z)
    (hpar : ∀ j < N, ∀ u ∈ V (j + 1), par j u ∈ V j ∧ dist u (par j u) < R / (M : ℝ) ^ j) :
    ∀ d a u, a + d ≤ N → u ∈ V (a + d) →
      stepDown par d a u ∈ V a ∧
      dist u (stepDown par d a u) + 2 * (R / (M : ℝ) ^ (a + d)) ≤ 2 * (R / (M : ℝ) ^ a) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  intro d
  induction d with
  | zero =>
    intro a u _ hu
    simpa [stepDown] using hu
  | succ d ih =>
    intro a u had hu
    have had_lt : a + d < N := by omega
    have hp := hpar (a + d) had_lt u hu
    obtain ⟨hV_anc, hdist_anc⟩ := ih a (par (a + d) u) (by omega) hp.1
    refine ⟨hV_anc, ?_⟩
    have hstep_le : 2 * (R / (M : ℝ) ^ (a + (d + 1))) ≤ R / (M : ℝ) ^ (a + d) := by
      rw [← Nat.add_assoc, pow_succ, ← div_div]
      have hnn : 0 ≤ R / (M : ℝ) ^ (a + d) := by positivity
      rw [mul_div_assoc', div_le_iff₀ hM_pos]
      nlinarith only [hM_ge2, hnn]
    have htri := dist_triangle u (par (a + d) u) (stepDown par d a (par (a + d) u))
    change dist u (stepDown par d a (par (a + d) u)) + 2 * (R / (M : ℝ) ^ (a + (d + 1))) ≤
      2 * (R / (M : ℝ) ^ a)
    linarith only [htri, hp.2, hdist_anc, hstep_le]

private theorem treeOf_props {Z : Type*} [DecidableEq Z] {N : ℕ} (par : ℕ → Z → Z)
    (V S_lvl : ℕ → Finset Z) (step : ℕ → Z → Finset Z) (deg : ℕ → ℕ)
    (hstep : ∀ j < N, ∀ v ∈ S_lvl j,
      (∀ u ∈ step j v, u ∈ V (j + 1) ∧ par j u = v) ∧
      step j v ⊆ S_lvl (j + 1) ∧ (step j v).card = deg j) :
    ∀ a d v, a + d ≤ N → v ∈ S_lvl a →
      treeOf step a d v ⊆ S_lvl (a + d) ∧
      (∀ u ∈ treeOf step a d v, stepDown par d a u = v) ∧
      (treeOf step a d v).card = ∏ j ∈ Finset.Ico a (a + d), deg j := by
  intro a d
  induction d with
  | zero =>
    intro v _ hv
    simp only [Nat.add_zero, Finset.Ico_self, Finset.prod_empty, treeOf]
    refine ⟨Finset.singleton_subset_iff.mpr hv, ?_, Finset.card_singleton v⟩
    intro u hu
    rw [Finset.mem_singleton.mp hu]
    rfl
  | succ d ih =>
    intro v had hv
    obtain ⟨hsub_d, hanc_d, hcard_d⟩ := ih v (by omega) hv
    have had_lt : a + d < N := by omega
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨w, hw, huw⟩ := Finset.mem_biUnion.mp hu
      rw [← Nat.add_assoc]
      exact (hstep (a + d) had_lt w (hsub_d hw)).2.1 huw
    · intro u hu
      obtain ⟨w, hw, huw⟩ := Finset.mem_biUnion.mp hu
      have hpar_eq : par (a + d) u = w := ((hstep (a + d) had_lt w (hsub_d hw)).1 u huw).2
      change stepDown par d a (par (a + d) u) = v
      rw [hpar_eq]
      exact hanc_d w hw
    · have hdisj : Set.PairwiseDisjoint (treeOf step a d v : Set Z) (step (a + d)) := by
        intro w₁ hw₁ w₂ hw₂ hne
        change Disjoint (step (a + d) w₁) (step (a + d) w₂)
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        have h1 : par (a + d) u = w₁ := ((hstep (a + d) had_lt w₁ (hsub_d hw₁)).1 u hu₁).2
        have h2 : par (a + d) u = w₂ := ((hstep (a + d) had_lt w₂ (hsub_d hw₂)).1 u hu₂).2
        exact hne (h1.symm.trans h2)
      change ((treeOf step a d v).biUnion (step (a + d))).card = _
      rw [Finset.card_biUnion hdisj]
      have hsum : ∑ w ∈ treeOf step a d v, (step (a + d) w).card =
          (treeOf step a d v).card * deg (a + d) := by
        calc ∑ w ∈ treeOf step a d v, (step (a + d) w).card
            = ∑ _ ∈ treeOf step a d v, deg (a + d) :=
              Finset.sum_congr rfl fun w hw ↦ (hstep (a + d) had_lt w (hsub_d hw)).2.2
          _ = (treeOf step a d v).card * deg (a + d) := by simp
      rw [hsum, hcard_d, ← Nat.add_assoc, Finset.prod_Ico_succ_top (Nat.le_add_right a d)]

/-- Uniform covering bound for the leaves `F = treeOf K' 0 N x₀` of a pruned homogeneous tree,
given any Assouad witness `(t, C_t)` of the ambient doubling space `Z`. -/
private theorem pruned_tree_cover_bound {Z : Type*} [PseudoMetricSpace Z] [DecidableEq Z]
    {lam2 M N : ℕ} (hlam2_ge : 2 ≤ lam2) (hlam2 : gammaCoverConst Z 2 ≤ (lam2 : ℕ∞))
    (hM : 2 ≤ M) {R θ : ℝ} (hR : 0 < R) (hθ0 : 0 < θ) (x₀ : Z)
    (V S_lvl : ℕ → Finset Z) (par : ℕ → Z → Z)
    (hpar : ∀ j < N, ∀ u ∈ V (j + 1), par j u ∈ V j ∧ dist u (par j u) < R / (M : ℝ) ^ j)
    (hVsep : ∀ j, (V j : Set Z).Pairwise fun x y ↦ R / (M : ℝ) ^ j ≤ dist x y)
    (hx₀S : x₀ ∈ S_lvl 0) (hSsub : ∀ j ≤ N, S_lvl j ⊆ V j)
    (K K' : ℕ → Z → Finset Z) (m m' : ℕ → ℕ)
    (hK : ∀ j < N, ∀ v ∈ S_lvl j,
      (∀ u ∈ K j v, u ∈ V (j + 1) ∧ par j u = v) ∧
      K j v ⊆ S_lvl (j + 1) ∧ (K j v).card = m j)
    (hK' : ∀ j < N, ∀ v ∈ S_lvl j,
      (∀ u ∈ K' j v, u ∈ V (j + 1) ∧ par j u = v) ∧
      K' j v ⊆ S_lvl (j + 1) ∧ (K' j v).card = m' j)
    (hm'_pos : ∀ j < N, 1 ≤ m' j)
    (hm'_up : ∀ a c, a ≤ c → c ≤ N →
      (∏ j ∈ Finset.Ico a c, (m' j : ℝ)) ≤ 2 * (∏ j ∈ Finset.Ico a c, (m j : ℝ)) ^ θ)
    (hF_ball : (treeOf K' 0 N x₀ : Set Z) ⊆ Metric.ball x₀ R)
    {t : ℝ≥0} {C_t : ℝ} (hCt : 0 < C_t)
    (hbound : ∀ (z : Z) (r' R' : ℝ), 0 < r' → r' < R' →
      (openCoveringNumber r' (Metric.ball z R') : ℝ≥0∞) ≤
        ENNReal.ofReal (C_t * (R' / r') ^ (t : ℝ)))
    (z : Z) {r' R' : ℝ} (hr' : 0 < r') (hR' : r' < R') :
    ∃ C : Finset Z, (C : Set Z) ⊆ treeOf K' 0 N x₀ ∧
      Metric.ball z R' ∩ (treeOf K' 0 N x₀ : Set Z) ⊆ ⋃ y ∈ C, Metric.ball y r' ∧
      (C.card : ℝ) ≤
        ((lam2 ^ 3 : ℕ) : ℝ) * (2 * (max 1 C_t * (4 : ℝ) ^ (t : ℝ)) ^ θ) *
          ((4 * (M : ℝ) ^ 2) ^ ((t : ℝ) * θ)) * (R' / r') ^ ((t : ℝ) * θ) := by
  classical
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith only [hM_gt1]
  set F : Finset Z := treeOf K' 0 N x₀
  set C_t' : ℝ := max 1 C_t
  have hCt'_ge1 : 1 ≤ C_t' := le_max_left _ _
  have hCt_le : C_t ≤ C_t' := le_max_right _ _
  set C_unif : ℝ := ((lam2 ^ 3 : ℕ) : ℝ) * (2 * (C_t' * (4 : ℝ) ^ (t : ℝ)) ^ θ) *
    ((4 * (M : ℝ) ^ 2) ^ ((t : ℝ) * θ))
  have hlam_ge1 : (1 : ℝ) ≤ ((lam2 ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow 3 lam2 (by omega)
  have hCunif_ge_lam : ((lam2 ^ 3 : ℕ) : ℝ) ≤ C_unif := by
    dsimp only [C_unif]
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (t : ℝ) := Real.one_le_rpow (by norm_num) t.coe_nonneg
    have hbase : (1 : ℝ) ≤ C_t' * (4 : ℝ) ^ (t : ℝ) := by nlinarith only [hCt'_ge1, h4]
    have h1 : (1 : ℝ) ≤ 2 * (C_t' * (4 : ℝ) ^ (t : ℝ)) ^ θ := by
      linarith only [Real.one_le_rpow hbase hθ0.le]
    have h2 : (1 : ℝ) ≤ (4 * (M : ℝ) ^ 2) ^ ((t : ℝ) * θ) :=
      Real.one_le_rpow (by nlinarith only [hM_gt1]) (by positivity)
    have h3 : (1 : ℝ) ≤ (2 * (C_t' * (4 : ℝ) ^ (t : ℝ)) ^ θ) *
        (4 * (M : ℝ) ^ 2) ^ ((t : ℝ) * θ) := by nlinarith only [h1, h2]
    nlinarith only [hlam_ge1, h3]
  have hratio_ge1 : (1 : ℝ) ≤ (R' / r') ^ ((t : ℝ) * θ) :=
    Real.one_le_rpow ((one_le_div hr').mpr hR'.le) (by positivity)
  have htree_ne : ∀ c ≤ N, (treeOf K' 0 c x₀).Nonempty := by
    intro c hc
    have hcard := (treeOf_props par V S_lvl K' m' hK' 0 c x₀ (by omega) hx₀S).2.2
    rw [← Finset.card_pos, hcard]
    exact Finset.prod_pos fun j hj ↦ hm'_pos j (by rw [Finset.mem_Ico] at hj; omega)
  have hprod_m'_le : ∀ a c, a ≤ c → c ≤ N →
      (∏ j ∈ Finset.Ico a c, (m' j : ℝ)) ≤
        2 * (C_t' * (4 : ℝ) ^ (t : ℝ)) ^ θ * ((M : ℝ) ^ (c - a)) ^ ((t : ℝ) * θ) := by
    intro a c hac hcN
    obtain ⟨v₀, hv₀⟩ := htree_ne a (hac.trans hcN)
    have hv₀_S : v₀ ∈ S_lvl a := by
      have hS := (treeOf_props par V S_lvl K' m' hK' 0 a x₀ (by omega) hx₀S).1
      simpa using hS hv₀
    obtain ⟨hFull_S, hFull_anc, hFull_card⟩ :=
      treeOf_props par V S_lvl K m hK a (c - a) v₀ (by omega) hv₀_S
    have hac_eq : a + (c - a) = c := Nat.add_sub_of_le hac
    rw [hac_eq] at hFull_S hFull_card
    have hFull_V : treeOf K a (c - a) v₀ ⊆ V c := hFull_S.trans (hSsub c hcN)
    have hFull_ball : (treeOf K a (c - a) v₀ : Set Z) ⊆ Metric.ball v₀ (2 * R / (M : ℝ) ^ a) := by
      intro u hu
      rw [Metric.mem_ball]
      have huV : u ∈ V (a + (c - a)) := hac_eq.symm ▸ hFull_V hu
      have hd := (stepDown_dist hM hR V par hpar (c - a) a u (by omega) huV).2
      rw [hFull_anc u hu] at hd
      have hpos_t : 0 < 2 * (R / (M : ℝ) ^ (a + (c - a))) := by positivity
      rw [mul_div_assoc]
      linarith only [hd, hpos_t]
    have hFull_le_enat : ((treeOf K a (c - a) v₀).card : ℕ∞) ≤
        openCoveringNumber (R / (M : ℝ) ^ c / 2) (Metric.ball v₀ (2 * R / (M : ℝ) ^ a)) := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact encard_le_openCoveringNumber_half_of_pairwise hFull_ball
        ((hVsep c).mono (Finset.coe_subset.mpr hFull_V))
    have hrad_lt : R / (M : ℝ) ^ c / 2 < 2 * R / (M : ℝ) ^ a := by
      have hdiv : R / (M : ℝ) ^ c ≤ R / (M : ℝ) ^ a :=
        div_le_div_of_nonneg_left hR.le (pow_pos hM_pos a) (pow_le_pow_right₀ hM_gt1.le hac)
      have hpos : 0 < R / (M : ℝ) ^ a := by positivity
      rw [mul_div_assoc]
      linarith only [hdiv, hpos]
    have hb := hbound v₀ (R / (M : ℝ) ^ c / 2) (2 * R / (M : ℝ) ^ a) (by positivity) hrad_lt
    have hratio_eq : (2 * R / (M : ℝ) ^ a) / (R / (M : ℝ) ^ c / 2) = 4 * (M : ℝ) ^ (c - a) := by
      have hMa_ne : (M : ℝ) ^ a ≠ 0 := (pow_pos hM_pos a).ne'
      have hMc_ne : (M : ℝ) ^ c ≠ 0 := (pow_pos hM_pos c).ne'
      have hpow_mul : (M : ℝ) ^ c = (M : ℝ) ^ a * (M : ℝ) ^ (c - a) := by
        rw [← pow_add, Nat.add_sub_of_le hac]
      field_simp [hR.ne', hMa_ne, hMc_ne]
      rw [hpow_mul]; ring
    rw [hratio_eq] at hb
    have hFull_le_enn : ENNReal.ofReal ((treeOf K a (c - a) v₀).card : ℝ) ≤
        ENNReal.ofReal (C_t * (4 * (M : ℝ) ^ (c - a)) ^ (t : ℝ)) := by
      calc ENNReal.ofReal ((treeOf K a (c - a) v₀).card : ℝ)
          = (((treeOf K a (c - a) v₀).card : ℕ∞) : ℝ≥0∞) := by simp [ENNReal.ofReal_natCast]
        _ ≤ (openCoveringNumber (R / (M : ℝ) ^ c / 2)
              (Metric.ball v₀ (2 * R / (M : ℝ) ^ a)) : ℝ≥0∞) := ENat.toENNReal_mono hFull_le_enat
        _ ≤ ENNReal.ofReal (C_t * (4 * (M : ℝ) ^ (c - a)) ^ (t : ℝ)) := hb
    have hm_le_real : ∏ j ∈ Finset.Ico a c, (m j : ℝ) ≤
        C_t' * (4 * (M : ℝ) ^ (c - a)) ^ (t : ℝ) := by
      have h1 : ((treeOf K a (c - a) v₀).card : ℝ) ≤ C_t * (4 * (M : ℝ) ^ (c - a)) ^ (t : ℝ) :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hFull_le_enn
      rw [hFull_card, Nat.cast_prod] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hCt_le (by positivity))
    calc ∏ j ∈ Finset.Ico a c, (m' j : ℝ)
        ≤ 2 * (∏ j ∈ Finset.Ico a c, (m j : ℝ)) ^ θ := hm'_up a c hac hcN
      _ ≤ 2 * (C_t' * (4 * (M : ℝ) ^ (c - a)) ^ (t : ℝ)) ^ θ := by gcongr
      _ = 2 * (C_t' * (4 : ℝ) ^ (t : ℝ)) ^ θ * ((M : ℝ) ^ (c - a)) ^ ((t : ℝ) * θ) := by
          rw [Real.mul_rpow (by norm_num) (pow_nonneg hM_pos.le _), ← mul_assoc,
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (pow_nonneg hM_pos.le _)]
          ring
  -- Case 0: `4 * R ≤ r'`.
  by_cases hbig : 4 * R ≤ r'
  · by_cases hhit : (Metric.ball z R' ∩ (F : Set Z)).Nonempty
    · obtain ⟨w₀, _, hw₀F⟩ := hhit
      refine ⟨{w₀}, Finset.coe_subset.mpr (Finset.singleton_subset_iff.mpr hw₀F), ?_, ?_⟩
      · intro w ⟨_, hwF⟩
        refine Set.mem_iUnion₂.mpr ⟨w₀, Finset.mem_singleton_self w₀, ?_⟩
        rw [Metric.mem_ball]
        have hw1 : dist w x₀ < R := hF_ball hwF
        have hw2 : dist w₀ x₀ < R := hF_ball hw₀F
        have htri := dist_triangle w x₀ w₀
        rw [dist_comm x₀ w₀] at htri
        linarith only [htri, hw1, hw2, hbig, hR]
      · rw [Finset.card_singleton, Nat.cast_one]
        calc (1 : ℝ) ≤ ((lam2 ^ 3 : ℕ) : ℝ) := hlam_ge1
          _ ≤ C_unif := hCunif_ge_lam
          _ ≤ C_unif * (R' / r') ^ ((t : ℝ) * θ) :=
              le_mul_of_one_le_right (by linarith only [hlam_ge1, hCunif_ge_lam]) hratio_ge1
    · refine ⟨∅, Finset.coe_subset.mpr (Finset.empty_subset _), ?_,
        by simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity⟩
      rw [Set.not_nonempty_iff_eq_empty.mp hhit]
      exact Set.empty_subset _
  · push Not at hbig
    -- Case 1: `r' < 4 * R`.
    have hc_ex : ∃ c ≤ N, (4 * R / (M : ℝ) ^ c ≤ r' ∨ c = N) ∧
        (M : ℝ) ^ c ≤ 4 * (M : ℝ) * R / r' := by
      by_cases hN_le : 4 * R / (M : ℝ) ^ N ≤ r'
      · have hex : ∃ c : ℕ, 4 * R / (M : ℝ) ^ c ≤ r' := ⟨N, hN_le⟩
        let c := Nat.find hex
        have hc_le : c ≤ N := Nat.find_min' hex hN_le
        have hc_sat : 4 * R / (M : ℝ) ^ c ≤ r' := Nat.find_spec hex
        have hc_pos : 1 ≤ c := by
          by_contra hc0
          have h0 : c = 0 := by omega
          rw [h0, pow_zero, div_one] at hc_sat
          linarith only [hc_sat, hbig]
        have hprev : r' < 4 * R / (M : ℝ) ^ (c - 1) := by
          have hnot := Nat.find_min hex (show c - 1 < c by omega)
          linarith only [hnot]
        have hMc : (M : ℝ) ^ c ≤ 4 * (M : ℝ) * R / r' := by
          rw [le_div_iff₀ hr']
          have h1 : r' * (M : ℝ) ^ (c - 1) < 4 * R := (lt_div_iff₀ (pow_pos hM_pos _)).mp hprev
          have hpow : (M : ℝ) ^ c = (M : ℝ) ^ (c - 1) * (M : ℝ) := by
            rw [← pow_succ, Nat.sub_add_cancel hc_pos]
          rw [hpow]
          nlinarith only [h1, hM_pos]
        exact ⟨c, hc_le, Or.inl hc_sat, hMc⟩
      · push Not at hN_le
        have hMN : (M : ℝ) ^ N ≤ 4 * (M : ℝ) * R / r' := by
          rw [le_div_iff₀ hr']
          have h1 : r' * (M : ℝ) ^ N < 4 * R := (lt_div_iff₀ (pow_pos hM_pos _)).mp hN_le
          nlinarith only [h1, hM_gt1, hR]
        exact ⟨N, le_rfl, Or.inr rfl, hMN⟩
    obtain ⟨c, hcN, hc_rad, hMc_le⟩ := hc_ex
    have hF_decomp : F = (treeOf K' 0 c x₀).biUnion (treeOf K' c (N - c)) := by
      dsimp only [F]
      have h := treeOf_add K' 0 c (N - c) x₀
      simp only [Nat.zero_add, Nat.add_sub_of_le hcN] at h
      exact h
    have hrep_ex : ∀ v : Z, ∃ y : Z, (v ∈ treeOf K' 0 c x₀ → y ∈ treeOf K' c (N - c) v) := by
      intro v
      by_cases hv : v ∈ treeOf K' 0 c x₀
      · have hvS : v ∈ S_lvl c := by
          have hS := (treeOf_props par V S_lvl K' m' hK' 0 c x₀ (by omega) hx₀S).1
          simpa using hS hv
        have hcard := (treeOf_props par V S_lvl K' m' hK' c (N - c) v (by omega) hvS).2.2
        have hpos : 0 < (treeOf K' c (N - c) v).card := by
          rw [hcard]
          exact Finset.prod_pos fun j hj ↦ hm'_pos j (by rw [Finset.mem_Ico] at hj; omega)
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
        exact ⟨y, fun _ ↦ hy⟩
      · exact ⟨x₀, fun h ↦ absurd h hv⟩
    choose rep hrep using hrep_ex
    let A_hit : Finset Z := (treeOf K' 0 c x₀).filter
      (fun v ↦ ∃ w ∈ treeOf K' c (N - c) v, w ∈ Metric.ball z R')
    let C : Finset Z := A_hit.image rep
    have hC_sub_F : (C : Set Z) ⊆ F := by
      intro y hy
      obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp hy
      have hv0 : v ∈ treeOf K' 0 c x₀ := (Finset.mem_filter.mp hvA).1
      rw [Finset.mem_coe, hF_decomp]
      exact Finset.mem_biUnion.mpr ⟨v, hv0, hrep v hv0⟩
    have hC_cov : Metric.ball z R' ∩ (F : Set Z) ⊆ ⋃ y ∈ C, Metric.ball y r' := by
      intro w ⟨hw_ball, hwF⟩
      rw [Finset.mem_coe, hF_decomp] at hwF
      obtain ⟨v, hv0, hwv⟩ := Finset.mem_biUnion.mp hwF
      have hvA : v ∈ A_hit := Finset.mem_filter.mpr ⟨hv0, w, hwv, hw_ball⟩
      refine Set.mem_iUnion₂.mpr ⟨rep v, Finset.mem_image_of_mem rep hvA, ?_⟩
      rw [Metric.mem_ball]
      rcases hc_rad with h4_le | rfl
      · have hvS : v ∈ S_lvl c := by
          have hS := (treeOf_props par V S_lvl K' m' hK' 0 c x₀ (by omega) hx₀S).1
          simpa using hS hv0
        obtain ⟨hsub_N, hanc_N, _⟩ :=
          treeOf_props par V S_lvl K' m' hK' c (N - c) v (by omega) hvS
        have hwV : w ∈ V (c + (N - c)) := (hSsub (c + (N - c)) (by omega)) (hsub_N hwv)
        have hyV : rep v ∈ V (c + (N - c)) :=
          (hSsub (c + (N - c)) (by omega)) (hsub_N (hrep v hv0))
        have hdw := (stepDown_dist hM hR V par hpar (N - c) c w (by omega) hwV).2
        have hdy := (stepDown_dist hM hR V par hpar (N - c) c (rep v) (by omega) hyV).2
        rw [hanc_N w hwv] at hdw
        rw [hanc_N (rep v) (hrep v hv0)] at hdy
        have hpos_t : 0 < 2 * (R / (M : ℝ) ^ (c + (N - c))) := by positivity
        have htri := dist_triangle w v (rep v)
        rw [dist_comm v (rep v)] at htri
        have hsum4 : 2 * (R / (M : ℝ) ^ c) + 2 * (R / (M : ℝ) ^ c) = 4 * R / (M : ℝ) ^ c := by
          ring
        linarith only [htri, hdw, hdy, hpos_t, hsum4, h4_le]
      · simp only [Nat.sub_self, treeOf, Finset.mem_singleton] at hwv
        have hy_eq : rep v = v := by simpa [treeOf] using hrep v hv0
        rw [hwv, hy_eq, dist_self]
        exact hr'
    refine ⟨C, hC_sub_F, hC_cov, ?_⟩
    have hC_le_A : (C.card : ℝ) ≤ (A_hit.card : ℝ) := by exact_mod_cast Finset.card_image_le
    refine hC_le_A.trans ?_
    by_cases hR'_ge : R ≤ R'
    · have hA_le : (A_hit.card : ℝ) ≤ ∏ j ∈ Finset.Ico 0 c, (m' j : ℝ) := by
        have h1 : A_hit.card ≤ (treeOf K' 0 c x₀).card := Finset.card_filter_le _ _
        have h2 := (treeOf_props par V S_lvl K' m' hK' 0 c x₀ (by omega) hx₀S).2.2
        simp only [Nat.zero_add] at h2
        rw [h2] at h1
        exact_mod_cast h1
      have hpm := hprod_m'_le 0 c (Nat.zero_le c) hcN
      rw [Nat.sub_zero] at hpm
      have hMc_le2 : (M : ℝ) ^ c ≤ (4 * (M : ℝ) ^ 2) * (R' / r') := by
        have hM1 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hM_gt1]
        have hRr : R / r' ≤ R' / r' := div_le_div_of_nonneg_right hR'_ge hr'.le
        have hnn1 : 0 ≤ R / r' := by positivity
        have h1 : 4 * (M : ℝ) * R / r' ≤ 4 * (M : ℝ) ^ 2 * (R' / r') := by
          rw [mul_div_assoc]
          nlinarith only [hM1, hRr, hnn1, hM_pos]
        exact hMc_le.trans h1
      have hpow_le : ((M : ℝ) ^ c) ^ ((t : ℝ) * θ) ≤
          (4 * (M : ℝ) ^ 2) ^ ((t : ℝ) * θ) * (R' / r') ^ ((t : ℝ) * θ) := by
        rw [← Real.mul_rpow (by positivity) (div_nonneg (lt_trans hr' hR').le hr'.le)]
        exact Real.rpow_le_rpow (by positivity) hMc_le2 (by positivity)
      have hnn : 0 ≤ 2 * (C_t' * (4 : ℝ) ^ (t : ℝ)) ^ θ := by positivity
      have hstep1 : 2 * (C_t' * (4 : ℝ) ^ (t : ℝ)) ^ θ * ((M : ℝ) ^ c) ^ ((t : ℝ) * θ) ≤
          2 * (C_t' * (4 : ℝ) ^ (t : ℝ)) ^ θ *
            ((4 * (M : ℝ) ^ 2) ^ ((t : ℝ) * θ) * (R' / r') ^ ((t : ℝ) * θ)) :=
        mul_le_mul_of_nonneg_left hpow_le hnn
      have hnn3 : 0 ≤ (4 * (M : ℝ) ^ 2) ^ ((t : ℝ) * θ) * (R' / r') ^ ((t : ℝ) * θ) := by
        positivity
      calc (A_hit.card : ℝ)
          ≤ 2 * (C_t' * (4 : ℝ) ^ (t : ℝ)) ^ θ * ((M : ℝ) ^ c) ^ ((t : ℝ) * θ) :=
            hA_le.trans hpm
        _ ≤ ((lam2 ^ 3 : ℕ) : ℝ) * (2 * (C_t' * (4 : ℝ) ^ (t : ℝ)) ^ θ) *
              ((4 * (M : ℝ) ^ 2) ^ ((t : ℝ) * θ) * (R' / r') ^ ((t : ℝ) * θ)) := by
            have hprod_nn : 0 ≤ 2 * (C_t' * (4 : ℝ) ^ (t : ℝ)) ^ θ *
                ((4 * (M : ℝ) ^ 2) ^ ((t : ℝ) * θ) * (R' / r') ^ ((t : ℝ) * θ)) :=
              mul_nonneg hnn hnn3
            nlinarith only [hstep1, hlam_ge1, hprod_nn]
        _ = C_unif * (R' / r') ^ ((t : ℝ) * θ) := by dsimp only [C_unif]; ring
    · push Not at hR'_ge
      by_cases hR'_small : R' < R / (M : ℝ) ^ c
      · have hA_V : A_hit ⊆ V c := by
          have hS := (treeOf_props par V S_lvl K' m' hK' 0 c x₀ (by omega) hx₀S).1
          simp only [Nat.zero_add] at hS
          exact (Finset.filter_subset _ _).trans (hS.trans (hSsub c hcN))
        have hA_ball : (A_hit : Set Z) ⊆ Metric.ball z (3 * (R / (M : ℝ) ^ c)) := by
          intro v hv
          obtain ⟨hv0, w, hwv, hwz⟩ := Finset.mem_filter.mp hv
          have hvS : v ∈ S_lvl c := by
            have hS := (treeOf_props par V S_lvl K' m' hK' 0 c x₀ (by omega) hx₀S).1
            simpa using hS hv0
          obtain ⟨hsub_N, hanc_N, _⟩ :=
            treeOf_props par V S_lvl K' m' hK' c (N - c) v (by omega) hvS
          have hwV : w ∈ V (c + (N - c)) := (hSsub (c + (N - c)) (by omega)) (hsub_N hwv)
          have hdw := (stepDown_dist hM hR V par hpar (N - c) c w (by omega) hwV).2
          rw [hanc_N w hwv] at hdw
          have hpos_t : 0 < 2 * (R / (M : ℝ) ^ (c + (N - c))) := by positivity
          rw [Metric.mem_ball]
          have htri := dist_triangle v w z
          rw [dist_comm v w] at htri
          linarith only [htri, hdw, hpos_t, Metric.mem_ball.mp hwz, hR'_small]
        have hcard_le : A_hit.card ≤ lam2 ^ 3 :=
          card_le_cube_of_separated hlam2 (by positivity) hA_ball
            ((hVsep c).mono (Finset.coe_subset.mpr hA_V))
        calc (A_hit.card : ℝ) ≤ ((lam2 ^ 3 : ℕ) : ℝ) := by exact_mod_cast hcard_le
          _ ≤ C_unif := hCunif_ge_lam
          _ ≤ C_unif * (R' / r') ^ ((t : ℝ) * θ) :=
              le_mul_of_one_le_right (by linarith only [hlam_ge1, hCunif_ge_lam]) hratio_ge1
      · push Not at hR'_small
        have ha_ex : ∃ a : ℕ, a < c ∧ R / (M : ℝ) ^ (a + 1) ≤ R' ∧ R' < R / (M : ℝ) ^ a := by
          have hex : ∃ k : ℕ, R / (M : ℝ) ^ k ≤ R' := ⟨c, hR'_small⟩
          let k := Nat.find hex
          have hk_le : k ≤ c := Nat.find_min' hex hR'_small
          have hk_sat : R / (M : ℝ) ^ k ≤ R' := Nat.find_spec hex
          have hk_pos : 1 ≤ k := by
            by_contra hk0
            have h0 : k = 0 := by omega
            rw [h0, pow_zero, div_one] at hk_sat
            linarith only [hk_sat, hR'_ge]
          have hprev : R' < R / (M : ℝ) ^ (k - 1) := by
            have hnot := Nat.find_min hex (show k - 1 < k by omega)
            linarith only [hnot]
          exact ⟨k - 1, by omega, by rwa [Nat.sub_add_cancel hk_pos], hprev⟩
        obtain ⟨a, hac, ha_low, ha_up⟩ := ha_ex
        have hdecomp_ac : treeOf K' 0 c x₀ =
            (treeOf K' 0 a x₀).biUnion (treeOf K' a (c - a)) := by
          have h := treeOf_add K' 0 a (c - a) x₀
          simp only [Nat.zero_add, Nat.add_sub_of_le hac.le] at h
          exact h
        let B_hit : Finset Z := (treeOf K' 0 a x₀).filter
          (fun u ↦ ∃ v ∈ A_hit, v ∈ treeOf K' a (c - a) u)
        have hA_sub_B : A_hit ⊆ B_hit.biUnion (treeOf K' a (c - a)) := by
          intro v hvA
          have hv0 : v ∈ treeOf K' 0 c x₀ := (Finset.mem_filter.mp hvA).1
          rw [hdecomp_ac] at hv0
          obtain ⟨u, hu0, hvu⟩ := Finset.mem_biUnion.mp hv0
          exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨hu0, v, hvA, hvu⟩, hvu⟩
        have hB_V : B_hit ⊆ V a := by
          have hS := (treeOf_props par V S_lvl K' m' hK' 0 a x₀ (by omega) hx₀S).1
          simp only [Nat.zero_add] at hS
          exact (Finset.filter_subset _ _).trans (hS.trans (hSsub a (by omega)))
        have hB_ball : (B_hit : Set Z) ⊆ Metric.ball z (3 * (R / (M : ℝ) ^ a)) := by
          intro u hu
          obtain ⟨hu0, v, hvA, hvu⟩ := Finset.mem_filter.mp hu
          obtain ⟨_, w, hwv, hwz⟩ := Finset.mem_filter.mp hvA
          have huS : u ∈ S_lvl a := by
            have hS := (treeOf_props par V S_lvl K' m' hK' 0 a x₀ (by omega) hx₀S).1
            simpa using hS hu0
          have hwu : w ∈ treeOf K' a (N - a) u := by
            have hsplit_u := treeOf_add K' a (c - a) (N - c) u
            have heq1 : (c - a) + (N - c) = N - a := by omega
            have heq2 : a + (c - a) = c := by omega
            rw [heq1, heq2] at hsplit_u
            rw [hsplit_u]
            exact Finset.mem_biUnion.mpr ⟨v, hvu, hwv⟩
          obtain ⟨hsub_N, hanc_N, _⟩ :=
            treeOf_props par V S_lvl K' m' hK' a (N - a) u (by omega) huS
          have hwV : w ∈ V (a + (N - a)) := (hSsub (a + (N - a)) (by omega)) (hsub_N hwu)
          have hdw := (stepDown_dist hM hR V par hpar (N - a) a w (by omega) hwV).2
          rw [hanc_N w hwu] at hdw
          have hpos_t : 0 < 2 * (R / (M : ℝ) ^ (a + (N - a))) := by positivity
          rw [Metric.mem_ball]
          have htri := dist_triangle u w z
          rw [dist_comm u w] at htri
          linarith only [htri, hdw, hpos_t, Metric.mem_ball.mp hwz, ha_up]
        have hB_card : B_hit.card ≤ lam2 ^ 3 :=
          card_le_cube_of_separated hlam2 (by positivity) hB_ball
            ((hVsep a).mono (Finset.coe_subset.mpr hB_V))
        have hA_le_B : (A_hit.card : ℝ) ≤
            ((lam2 ^ 3 : ℕ) : ℝ) * ∏ j ∈ Finset.Ico a c, (m' j : ℝ) := by
          have h1 : A_hit.card ≤ ∑ u ∈ B_hit, (treeOf K' a (c - a) u).card :=
            (Finset.card_le_card hA_sub_B).trans Finset.card_biUnion_le
          have h2 : ∑ u ∈ B_hit, (treeOf K' a (c - a) u).card =
              B_hit.card * ∏ j ∈ Finset.Ico a c, m' j := by
            calc ∑ u ∈ B_hit, (treeOf K' a (c - a) u).card
                = ∑ _ ∈ B_hit, ∏ j ∈ Finset.Ico a c, m' j := by
                  refine Finset.sum_congr rfl fun u hu ↦ ?_
                  have hu0 : u ∈ treeOf K' 0 a x₀ := (Finset.mem_filter.mp hu).1
                  have huS : u ∈ S_lvl a := by
                    have hS := (treeOf_props par V S_lvl K' m' hK' 0 a x₀ (by omega) hx₀S).1
                    simpa using hS hu0
                  have hc' := (treeOf_props par V S_lvl K' m' hK' a (c - a) u (by omega) huS).2.2
                  rwa [Nat.add_sub_of_le hac.le] at hc'
              _ = B_hit.card * ∏ j ∈ Finset.Ico a c, m' j := by simp
          have h3 : A_hit.card ≤ lam2 ^ 3 * ∏ j ∈ Finset.Ico a c, m' j := by
            rw [h2] at h1
            exact h1.trans (Nat.mul_le_mul_right _ hB_card)
          simpa [Nat.cast_mul, Nat.cast_prod] using (Nat.cast_le (α := ℝ).mpr h3)
        have hpm := hprod_m'_le a c hac.le hcN
        have hMca_le : (M : ℝ) ^ (c - a) ≤ (4 * (M : ℝ) ^ 2) * (R' / r') := by
          have hMa_inv : 1 / (M : ℝ) ^ a ≤ (M : ℝ) * R' / R := by
            have h1 : R ≤ R' * (M : ℝ) ^ (a + 1) :=
              (div_le_iff₀ (pow_pos hM_pos _)).mp ha_low
            rw [pow_succ] at h1
            rw [div_le_div_iff₀ (pow_pos hM_pos a) hR]
            linarith only [h1]
          have hsplit : (M : ℝ) ^ (c - a) = (M : ℝ) ^ c * (1 / (M : ℝ) ^ a) := by
            have hpow : (M : ℝ) ^ c = (M : ℝ) ^ a * (M : ℝ) ^ (c - a) := by
              rw [← pow_add, Nat.add_sub_of_le hac.le]
            rw [hpow]
            field_simp [(pow_pos hM_pos a).ne']
          rw [hsplit]
          calc (M : ℝ) ^ c * (1 / (M : ℝ) ^ a)
              ≤ (4 * (M : ℝ) * R / r') * ((M : ℝ) * R' / R) :=
                mul_le_mul hMc_le hMa_inv (by positivity) (by positivity)
            _ = (4 * (M : ℝ) ^ 2) * (R' / r') := by field_simp [hR.ne', hr'.ne']
        have hpow_le : ((M : ℝ) ^ (c - a)) ^ ((t : ℝ) * θ) ≤
            (4 * (M : ℝ) ^ 2) ^ ((t : ℝ) * θ) * (R' / r') ^ ((t : ℝ) * θ) := by
          rw [← Real.mul_rpow (by positivity) (div_nonneg (lt_trans hr' hR').le hr'.le)]
          exact Real.rpow_le_rpow (by positivity) hMca_le (by positivity)
        calc (A_hit.card : ℝ)
            ≤ ((lam2 ^ 3 : ℕ) : ℝ) *
                (2 * (C_t' * (4 : ℝ) ^ (t : ℝ)) ^ θ * ((M : ℝ) ^ (c - a)) ^ ((t : ℝ) * θ)) :=
              hA_le_B.trans (mul_le_mul_of_nonneg_left hpm (Nat.cast_nonneg _))
          _ ≤ ((lam2 ^ 3 : ℕ) : ℝ) *
                (2 * (C_t' * (4 : ℝ) ^ (t : ℝ)) ^ θ *
                  ((4 * (M : ℝ) ^ 2) ^ ((t : ℝ) * θ) * (R' / r') ^ ((t : ℝ) * θ))) := by
              gcongr
          _ = C_unif * (R' / r') ^ ((t : ℝ) * θ) := by dsimp only [C_unif]; ring

/-- Main pruned-finset extraction theorem: given a doubling space `Z`, fixed dyadic scale `M = 2^q`
from `exists_dyadic_scale`, `0 < a < b < s`, any subset `U ⊆ Z` with `dim_A(U) > α`, and any depth
`N ≥ 1`, produces a finite `(R / M^N)`-separated subset `F ⊆ U ∩ B(x₀, R)` with
`|F| ≥ (1/2) M^((β θ) N)` and a uniform covering bound (constant independent of `N` and `U`). -/
theorem exists_uniform_pruned_finset {Z : Type*} [PseudoMetricSpace Z]
    {lam2 q : ℕ} (hlam2_ge : 2 ≤ lam2) (hlam2 : gammaCoverConst Z 2 ≤ (lam2 : ℕ∞))
    (hq : 5 ≤ q) {a b s : ℝ} (ha : 0 < a) (hab : a < b) (hbs : b < s)
    (hscale :
      2 * ((Nat.log 2 (lam2 ^ (q + 1)) + 1 : ℕ) : ℝ) ≤
        (((2 ^ q : ℕ) : ℝ)) ^ (((s - (s * (a / b) + s) / 2) / 2)))
    {U : Set Z}
    (hU : ENNReal.ofReal ((((s * (a / b) + s) / 2) + s) / 2) < assouadDim U)
    {N : ℕ} (hN : 1 ≤ N) :
    let M : ℕ := 2 ^ q
    let θ : ℝ := b / s
    let β : ℝ := (s * (a / b) + s) / 2
    ∃ (x₀ : Z) (R : ℝ) (F : Finset Z),
      0 < R ∧
      (F : Set Z) ⊆ U ∧
      (F : Set Z) ⊆ Metric.ball x₀ R ∧
      ((F : Set Z).Pairwise fun x y ↦ R / (M : ℝ) ^ N ≤ dist x y) ∧
      (1 / 2 : ℝ) * (M : ℝ) ^ ((β * θ) * (N : ℝ)) ≤ (F.card : ℝ) ∧
      ∀ (t : ℝ≥0) (C_t : ℝ), 0 < C_t →
        (∀ (z : Z) (r' R' : ℝ), 0 < r' → r' < R' →
          (openCoveringNumber r' (Metric.ball z R') : ℝ≥0∞) ≤
            ENNReal.ofReal (C_t * (R' / r') ^ (t : ℝ))) →
        ∀ (z : Z) (r' R' : ℝ), 0 < r' → r' < R' →
          ∃ C : Finset Z, (C : Set Z) ⊆ F ∧
            Metric.ball z R' ∩ (F : Set Z) ⊆ ⋃ y ∈ C, Metric.ball y r' ∧
            (C.card : ℝ) ≤
              ((lam2 ^ 3 : ℕ) : ℝ) * (2 * (max 1 C_t * (4 : ℝ) ^ (t : ℝ)) ^ θ) *
                ((4 * (M : ℝ) ^ 2) ^ ((t : ℝ) * θ)) * (R' / r') ^ ((t : ℝ) * θ) := by
  classical
  set M : ℕ := 2 ^ q
  set θ : ℝ := b / s
  set β : ℝ := (s * (a / b) + s) / 2
  set α : ℝ := (β + s) / 2
  have hs_pos : 0 < s := by linarith
  have hb_pos : 0 < b := by linarith
  have hθ0 : 0 < θ := div_pos hb_pos hs_pos
  have hθ1 : θ < 1 := (div_lt_one hs_pos).mpr hbs
  have hα_sub_β : α - β = (s - β) / 2 := by dsimp only [α]; ring
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hM_ge2 : 2 ≤ M := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  obtain ⟨x₀, R, P, hR_pos, hP_ne, hP_sub_U, hP_sub_ball, hP_sep, hP_card_gt⟩ :=
    exists_large_separated_net hlam2 (by omega : 1 ≤ q) hN hα_pos hU
  have hex_net : ∀ j : ℕ, ∃ Vj : Finset Z,
      (j = 0 → Vj = {x₀}) ∧
      (j = N → Vj = P) ∧
      (1 ≤ j → j ≤ N → Vj ⊆ P) ∧
      ((Vj : Set Z).Pairwise fun x y ↦ R / (M : ℝ) ^ j ≤ dist x y) ∧
      (∀ p ∈ P, ∃ v ∈ Vj, dist p v < R / (M : ℝ) ^ j) := by
    intro j
    by_cases hj0 : j = 0
    · refine ⟨{x₀}, fun _ ↦ rfl, fun h ↦ by omega, fun h ↦ by omega, by simp, fun p hp ↦ ?_⟩
      refine ⟨x₀, Finset.mem_singleton_self x₀, ?_⟩
      rw [hj0, pow_zero, div_one]
      exact hP_sub_ball hp
    · by_cases hjN : j = N
      · refine ⟨P, fun h ↦ absurd h hj0, fun _ ↦ rfl, fun _ _ ↦ Finset.Subset.refl _, ?_,
          fun p hp ↦ ⟨p, hp, by rw [dist_self]; positivity⟩⟩
        rw [hjN]; exact hP_sep
      · obtain ⟨Vj_set, hVj⟩ := exists_isEpsNet (div_pos hR_pos (pow_pos hM_pos j)) (P : Set Z)
        have hVj_fin : Vj_set.Finite := P.finite_toSet.subset hVj.subset
        refine ⟨hVj_fin.toFinset, fun h ↦ absurd h hj0, fun h ↦ absurd h hjN,
          fun _ _ ↦ fun x hx ↦ hVj.subset (hVj_fin.mem_toFinset.mp hx),
          by simpa [hVj_fin.coe_toFinset] using hVj.pairwise, fun p hp ↦ ?_⟩
        obtain ⟨v, hv, hdv⟩ := Set.mem_iUnion₂.mp (hVj.cover hp)
        exact ⟨v, hVj_fin.mem_toFinset.mpr hv, hdv⟩
  choose V hV0 hVN hVsubP hVsep hVcov using hex_net
  have hpar_ex : ∀ (j : ℕ) (u : Z), ∃ v : Z,
      (j < N → u ∈ V (j + 1) → v ∈ V j ∧ dist u v < R / (M : ℝ) ^ j) := by
    intro j u
    by_cases hcond : j < N ∧ u ∈ V (j + 1)
    · have huP : u ∈ P := hVsubP (j + 1) (Nat.succ_pos j) hcond.1 hcond.2
      obtain ⟨v, hv, hdv⟩ := hVcov j u huP
      exact ⟨v, fun _ _ ↦ ⟨hv, hdv⟩⟩
    · exact ⟨x₀, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hcond⟩
  choose par hpar using hpar_ex
  let ch : ℕ → Z → Finset Z := fun j v ↦ (V (j + 1)).filter (fun u ↦ par j u = v)
  have hch_part : ∀ j < N, ∀ u ∈ V (j + 1), ∃! v ∈ V j, u ∈ ch j v := by
    intro j hj u hu
    refine ⟨par j u, ⟨(hpar j u hj hu).1, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩, ?_⟩
    rintro v ⟨_, hv⟩
    exact (Finset.mem_filter.mp hv).2.symm
  set D : ℕ := lam2 ^ (q + 1)
  have hch_card : ∀ j < N, ∀ v ∈ V j, (ch j v).card ≤ D := by
    intro j hj v _
    have hsub_ball : (ch j v : Set Z) ⊆ Metric.ball v (R / (M : ℝ) ^ j) := by
      intro u hu
      obtain ⟨huV, hpar_eq⟩ := Finset.mem_filter.mp hu
      rw [Metric.mem_ball, ← hpar_eq]
      exact (hpar j u hj huV).2
    have h1 : ((ch j v).card : ℕ∞) ≤
        openCoveringNumber (R / (M : ℝ) ^ (j + 1) / 2) (Metric.ball v (R / (M : ℝ) ^ j)) := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact encard_le_openCoveringNumber_half_of_pairwise hsub_ball
        ((hVsep (j + 1)).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    have hrad : R / (M : ℝ) ^ j / (2 : ℝ) ^ (q + 1) = R / (M : ℝ) ^ (j + 1) / 2 := by
      dsimp only [M]
      rw [pow_succ, pow_succ, Nat.cast_pow, Nat.cast_ofNat]
      ring
    have h2 : openCoveringNumber (R / (M : ℝ) ^ (j + 1) / 2) (Metric.ball v (R / (M : ℝ) ^ j)) ≤
        (gammaCoverConst Z 2) ^ (q + 1) := by
      rw [← hrad]
      exact openCoveringNumber_ball_div_pow_le one_lt_two v (by positivity) (q + 1)
    have h3 : ((ch j v).card : ℕ∞) ≤ (D : ℕ∞) := by
      calc ((ch j v).card : ℕ∞) ≤ (gammaCoverConst Z 2) ^ (q + 1) := h1.trans h2
        _ ≤ (lam2 : ℕ∞) ^ (q + 1) := pow_le_pow_left' hlam2 _
        _ = (D : ℕ∞) := (Nat.cast_pow lam2 _).symm
    exact_mod_cast h3
  obtain ⟨m, S_lvl, K, hm, hx₀S, hSsub, hK, hP_hom⟩ :=
    dyadic_bucket_homogenize N D x₀ V (hV0 0 rfl) (by rw [hVN N rfl]; exact hP_ne)
      ch hch_part hch_card
  have hm_prod_ge : (M : ℝ) ^ (β * (N : ℝ)) ≤ ∏ j ∈ Finset.range N, (m j : ℝ) := by
    rw [hVN N rfl] at hP_hom
    have hL_le : ((2 * (Nat.log 2 D + 1) : ℕ) : ℝ) ≤ (M : ℝ) ^ (α - β) := by
      have hcast : ((2 * (Nat.log 2 D + 1) : ℕ) : ℝ) =
          2 * ((Nat.log 2 (lam2 ^ (q + 1)) + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast, hα_sub_β]
      exact hscale
    have hL_pow : ((2 * (Nat.log 2 D + 1) : ℕ) : ℝ) ^ N ≤ (M : ℝ) ^ ((α - β) * (N : ℝ)) := by
      calc ((2 * (Nat.log 2 D + 1) : ℕ) : ℝ) ^ N
          ≤ ((M : ℝ) ^ (α - β)) ^ N := pow_le_pow_left₀ (by positivity) hL_le N
        _ = (M : ℝ) ^ ((α - β) * (N : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
    have h1 : (M : ℝ) ^ (α * (N : ℝ)) ≤
        (M : ℝ) ^ ((α - β) * (N : ℝ)) * ∏ j ∈ Finset.range N, (m j : ℝ) :=
      calc (M : ℝ) ^ (α * (N : ℝ)) ≤ (P.card : ℝ) := hP_card_gt
        _ ≤ ((2 * (Nat.log 2 D + 1) : ℕ) : ℝ) ^ N * ∏ j ∈ Finset.range N, (m j : ℝ) := hP_hom
        _ ≤ (M : ℝ) ^ ((α - β) * (N : ℝ)) * ∏ j ∈ Finset.range N, (m j : ℝ) :=
            mul_le_mul_of_nonneg_right hL_pow (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    have hsplit : (M : ℝ) ^ (α * (N : ℝ)) =
        (M : ℝ) ^ ((α - β) * (N : ℝ)) * (M : ℝ) ^ (β * (N : ℝ)) := by
      rw [← Real.rpow_add hM_pos]; congr 1; ring
    rw [hsplit] at h1
    exact le_of_mul_le_mul_left h1 (Real.rpow_pos_of_pos hM_pos _)
  obtain ⟨m', hm', hm'_prod⟩ := sturmian_prune N m hm hθ0 hθ1
  have hK'_ex : ∀ (j : ℕ) (v : Z), ∃ F' : Finset Z,
      (j < N → v ∈ S_lvl j → F' ⊆ K j v ∧ F'.card = m' j) := by
    intro j v
    by_cases hcond : j < N ∧ v ∈ S_lvl j
    · have hle : m' j ≤ (K j v).card := by
        rw [(hK j hcond.1 v hcond.2).2.2]
        exact (hm' j hcond.1).2
      obtain ⟨F', hF'sub, hF'card⟩ := Finset.exists_subset_card_eq hle
      exact ⟨F', fun _ _ ↦ ⟨hF'sub, hF'card⟩⟩
    · exact ⟨∅, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hcond⟩
  choose K' hK' using hK'_ex
  have hK_mem : ∀ j < N, ∀ v ∈ S_lvl j,
      (∀ u ∈ K j v, u ∈ V (j + 1) ∧ par j u = v) ∧
      K j v ⊆ S_lvl (j + 1) ∧ (K j v).card = m j := by
    intro j hj v hv
    obtain ⟨hch, hS, hcard⟩ := hK j hj v hv
    exact ⟨fun u hu ↦ Finset.mem_filter.mp (hch hu), hS, hcard⟩
  have hK'_mem : ∀ j < N, ∀ v ∈ S_lvl j,
      (∀ u ∈ K' j v, u ∈ V (j + 1) ∧ par j u = v) ∧
      K' j v ⊆ S_lvl (j + 1) ∧ (K' j v).card = m' j := by
    intro j hj v hv
    obtain ⟨hsub, hcard⟩ := hK' j v hj hv
    obtain ⟨hch, hS, _⟩ := hK_mem j hj v hv
    exact ⟨fun u hu ↦ hch u (hsub hu), hsub.trans hS, hcard⟩
  let F : Finset Z := treeOf K' 0 N x₀
  obtain ⟨hF_S, _, hF_card⟩ := treeOf_props par V S_lvl K' m' hK'_mem 0 N x₀ (by omega) hx₀S
  simp only [Nat.zero_add, Nat.Ico_zero_eq_range] at hF_S hF_card
  have hF_sub_P : F ⊆ P := by
    have := hF_S.trans (hSsub N le_rfl)
    rwa [hVN N rfl] at this
  have hF_ball : (F : Set Z) ⊆ Metric.ball x₀ R :=
    (Finset.coe_subset.mpr hF_sub_P).trans hP_sub_ball
  refine ⟨x₀, R, F, hR_pos, (Finset.coe_subset.mpr hF_sub_P).trans hP_sub_U, hF_ball,
    hP_sep.mono (Finset.coe_subset.mpr hF_sub_P), ?_, ?_⟩
  · have h1 := (hm'_prod 0 N (Nat.zero_le N) le_rfl).1
    rw [Nat.Ico_zero_eq_range] at h1
    have hF_real : (F.card : ℝ) = ∏ j ∈ Finset.range N, (m' j : ℝ) := by
      rw [hF_card, Nat.cast_prod]
    rw [hF_real]
    have hpow_ge : (M : ℝ) ^ ((β * θ) * (N : ℝ)) ≤
        (∏ j ∈ Finset.range N, (m j : ℝ)) ^ θ := by
      calc (M : ℝ) ^ ((β * θ) * (N : ℝ))
          = ((M : ℝ) ^ (β * (N : ℝ))) ^ θ := by
            rw [← Real.rpow_mul hM_pos.le]; congr 1; ring
        _ ≤ (∏ j ∈ Finset.range N, (m j : ℝ)) ^ θ :=
            Real.rpow_le_rpow (by positivity) hm_prod_ge hθ0.le
    linarith only [h1, hpow_ge]
  · intro t C_t hCt hbound z r' R' hr' hR'
    exact pruned_tree_cover_bound hlam2_ge hlam2 hM_ge2 hR_pos hθ0 x₀ V S_lvl par
      (fun j hj u hu ↦ hpar j u hj hu) hVsep hx₀S hSsub K K' m m' hK_mem hK'_mem
      (fun j hj ↦ (hm' j hj).1) (fun a c hac hcN ↦ (hm'_prod a c hac hcN).2)
      hF_ball hCt hbound z hr' hR'

end Papers.arxiv_2307_09350
