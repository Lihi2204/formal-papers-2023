module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Beem, Mario Martone, Matteo
   Sacchi, Palash Singh, Jake Stedman, "Simplifying the Type $A$ Argyres-Douglas Landscape",
   arXiv:2311.12123 (v1), https://arxiv.org/abs/2311.12123. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12123.TypeIClosedForms
public import Papers.arxiv_2311_12123.TypeIVOA

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized Gauging Conservation Laws and Iterated Algorithm for Non-Coprime Type I Theories

Formalization of Section 3.3.2 (`subsec:typeIEMCgen`) of Beem--Martone--Sacchi--Singh--Stedman
(`arXiv:2311.12123v1`): unconditional beta-function / ABJ anomaly cancellation, Coulomb branch
spectrum conservation, conformal $(c, a)$ central charge conservation for `eq:typeIwEMD`, the
iterated $m$-step gauging recursion (`eq:RkGauge`), and non-coprime un-Higgsability reduction.

## Source correspondence (`main.tex`, `arXiv:2311.12123v1`)

- `subsec:typeIEMCgen` (`eq:typeIwEMD`, `eq:RkGauge`, L2088--2218):
  `gauging_beta_cancellation`, `boxesUpToCol_gaugingBot`, `boxesUpToCol_gaugingTop`,
  `gauging_coulombSpectrum_eq`, `gauging_c_sub_a_eq`, `gauging_cCentralCharge_eq`,
  `gauging_aCentralCharge_eq`, `rGaugeStep`, `rGaugeStep_one_eq_rGauge`,
  `rGaugeStep_gaugingBot`, `iterGaugingBotParts`, `iterGaugingBotParts_one`,
  `iterGaugingBotParts_succ_gaugingBot`, `not_dominates_of_part_gt_p_via_gauging`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2311_12123

open scoped BigOperators

/-! ### 1. Unconditional Conservation Theorems for `eq:typeIwEMD` -/

section ConservationLaws

/-- **Unconditional beta-function / ABJ anomaly cancellation** for `eq:typeIwEMD`. -/
theorem gauging_beta_cancellation {p N : ℕ} (hp : 0 < p) (hm : 2 ≤ Nat.gcd p N)
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p) :
    flavourCentralChargeIR (p / Nat.gcd p N) (gaugingTopSize p N Y) (gaugingTopSize p N Y)
        (gaugingTopPartition p N Y hY) 1 +
      flavourCentralChargeIR ((Nat.gcd p N - 1) * (p / Nat.gcd p N))
        (gaugingBotSize p N) (gaugingBotSize p N) (gaugingBotPartition p N Y hY) 1 +
      4 * (yTildeZeroCount (p / Nat.gcd p N) Y : ℚ) * (1 / 2) -
      4 * (rGauge p N Y : ℚ) = 0 := by
  have hq0 : ((p / Nat.gcd p N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (div_gcd_pos_left hp N).ne'
  have hm10 : ((Nat.gcd p N - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcards : ((Y.parts.filter (· < p / Nat.gcd p N)).card : ℚ) +
      (yTildeZeroCount (p / Nat.gcd p N) Y : ℚ) +
      ((Y.parts.filter (p / Nat.gcd p N < ·)).card : ℚ) = (Y.parts.card : ℚ) := by
    exact_mod_cast card_filter_lt_add_zeroCount_add_gt (p / Nat.gcd p N) Y
  have htop_div : (gaugingTopSize p N Y : ℚ) / ((p / Nat.gcd p N : ℕ) : ℚ) =
      (Y.parts.card : ℚ) - ((N / Nat.gcd p N : ℕ) : ℚ) / ((p / Nat.gcd p N : ℕ) : ℚ) := by
    rw [gaugingTopSize_def, Nat.cast_sub (div_gcd_le_mul_card Y hY), Nat.cast_mul]; field_simp
  have hbot_div : (gaugingBotSize p N : ℚ) /
      (((Nat.gcd p N - 1) * (p / Nat.gcd p N) : ℕ) : ℚ) =
      ((N / Nat.gcd p N : ℕ) : ℚ) / ((p / Nat.gcd p N : ℕ) : ℚ) := by
    rw [gaugingBotSize_eq_mul, Nat.cast_mul, Nat.cast_mul]; exact mul_div_mul_left _ _ hm10
  rw [flavourCentralChargeIR_typeI_one, flavourCentralChargeIR_typeI_one, gaugingTopPartition_parts,
    gaugingBotPartition_parts, Multiset.card_add, Multiset.card_add, yTildePosParts_def,
    yTildeNegParts_def, Multiset.card_map, Multiset.card_map, Multiset.card_replicate, htop_div,
    hbot_div]
  push_cast; linear_combination 2 * hcards

/-- Bottom-partition box count: `boxesUpToCol Y (q + k') = N / m + boxesUpToCol Y_bot k'`. -/
theorem boxesUpToCol_gaugingBot {p N : ℕ} (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p)
    {k' : ℕ} (hk' : 1 ≤ k') :
    boxesUpToCol Y (p / Nat.gcd p N + k') =
      N / Nat.gcd p N + boxesUpToCol (gaugingBotPartition p N Y hY) k' := by
  have hshift : ∀ s : Multiset ℕ, (s.map (min (p / Nat.gcd p N + k'))).sum =
      (s.map (min (p / Nat.gcd p N))).sum +
        ((s.filter (p / Nat.gcd p N < ·)).map fun y ↦ min k' (y - p / Nat.gcd p N)).sum :=
    fun s ↦ by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons]
        split_ifs <;> simp only [Multiset.singleton_add, Multiset.map_cons, Multiset.sum_cons,
          zero_add] <;> omega
  rw [boxesUpToCol_def, boxesUpToCol_def, gaugingBotPartition_parts, yTildeNegParts_def,
    Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_replicate,
    Multiset.sum_replicate, smul_eq_mul, min_eq_right hk', mul_one, hshift Y.parts]
  have hadd := div_gcd_add_rGauge Y hY; rw [boxesUpToCol_def] at hadd
  change (Y.parts.map (min (p / Nat.gcd p N))).sum +
      ((Y.parts.filter (p / Nat.gcd p N < ·)).map fun y ↦ min k' (y - p / Nat.gcd p N)).sum =
    N / Nat.gcd p N + (((Y.parts.filter (p / Nat.gcd p N < ·)).map
      fun y ↦ min k' (y - p / Nat.gcd p N)).sum + rGauge p N Y)
  omega

/-- Top-partition box count: `boxesUpToCol Y_top (q - k) + N / m = boxesUpToCol Y k + (q - k) L`. -/
theorem boxesUpToCol_gaugingTop {p N : ℕ} (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p)
    {k : ℕ} (hk : k < p / Nat.gcd p N) :
    boxesUpToCol (gaugingTopPartition p N Y hY) (p / Nat.gcd p N - k) + N / Nat.gcd p N =
      boxesUpToCol Y k + (p / Nat.gcd p N - k) * Y.parts.card := by
  have hsum : ∀ s : Multiset ℕ,
      ((s.filter (· < p / Nat.gcd p N)).map fun y ↦
        min (p / Nat.gcd p N - k) (p / Nat.gcd p N - y)).sum +
        (s.map (min (p / Nat.gcd p N))).sum =
      (s.map (min k)).sum + (p / Nat.gcd p N - k) * s.card := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons, Multiset.card_cons,
        Nat.mul_succ]
      split_ifs <;> simp only [Multiset.singleton_add, Multiset.map_cons, Multiset.sum_cons,
        zero_add] <;> omega
  rw [boxesUpToCol_def, gaugingTopPartition_parts, yTildePosParts_def, Multiset.map_add,
    Multiset.sum_add, Multiset.map_map, Multiset.map_replicate, Multiset.sum_replicate,
    smul_eq_mul, min_eq_right (by omega : 1 ≤ p / Nat.gcd p N - k), mul_one, boxesUpToCol_def]
  have hadd := div_gcd_add_rGauge Y hY; rw [boxesUpToCol_def] at hadd; have := hsum Y.parts
  change (((Y.parts.filter (· < p / Nat.gcd p N)).map fun y ↦
      min (p / Nat.gcd p N - k) (p / Nat.gcd p N - y)).sum + rGauge p N Y) + N / Nat.gcd p N = _
  omega

private theorem mul_sub_factor {m q n i k : ℕ} :
    i * (m * q) - k * (m * n) = m * (i * q - k * n) := by
  rw [show i * (m * q) = m * (i * q) by ring, show k * (m * n) = m * (k * n) by ring,
    ← Nat.mul_sub]

private theorem mul_sub_gt_iff_div {m q n i k : ℕ} (hm : 0 < m) :
    m * q < i * (m * q) - k * (m * n) ↔ q + k * n < i * q := by
  rw [mul_sub_factor]
  exact ⟨fun h ↦ by have := Nat.lt_of_mul_lt_mul_left h; omega,
    fun h ↦ Nat.mul_lt_mul_of_pos_left (by omega : q < i * q - k * n) hm⟩

private theorem div_mul_cancel_rat {m a q : ℕ} (hm : 0 < m) :
    (((m * a : ℕ) : ℚ)) / (((m * q : ℕ) : ℚ)) = (a : ℚ) / (q : ℚ) := by
  rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hm.ne')]

private theorem p_sub_gt_iff_div {p N i k : ℕ} (hp : 0 < p) :
    p < i * p - k * N ↔ p / Nat.gcd p N + k * (N / Nat.gcd p N) < i * (p / Nat.gcd p N) := by
  have h := mul_sub_gt_iff_div (q := p / Nat.gcd p N) (n := N / Nat.gcd p N) (i := i) (k := k)
    (Nat.gcd_pos_of_pos_left N hp)
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left p N),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right p N)] at h

private theorem p_sub_factor {p N i k : ℕ} :
    i * p - k * N = Nat.gcd p N * (i * (p / Nat.gcd p N) - k * (N / Nat.gcd p N)) := by
  have h := mul_sub_factor (m := Nat.gcd p N) (q := p / Nat.gcd p N) (n := N / Nat.gcd p N)
    (i := i) (k := k)
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left p N),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right p N)] at h

private theorem regimeC_arith {q n L Ntop i k : ℕ} (hq : 0 < q) (hNtop : Ntop + n = q * L)
    (hk : k < q) (hgt : q + k * n < i * q) :
    n + 2 ≤ i + (q - k) * L ∧ (i + (q - k) * L - n) * q - (q - k) * Ntop = i * q - k * n := by
  have hz : ((i : ℤ) + ((q - k : ℕ) : ℤ) * (L : ℤ) - (n : ℤ)) * (q : ℤ) -
      ((q - k : ℕ) : ℤ) * (Ntop : ℤ) = (i : ℤ) * (q : ℤ) - (k : ℤ) * (n : ℤ) := by
    have h2 : (Ntop : ℤ) + (n : ℤ) = (q : ℤ) * (L : ℤ) := by exact_mod_cast hNtop
    rw [Nat.cast_sub hk.le]; linear_combination ((q : ℤ) - (k : ℤ)) * h2.symm
  have hge := lt_of_mul_lt_mul_right (by
    have : (0 : ℤ) ≤ ((q - k : ℕ) : ℤ) * (Ntop : ℤ) := by positivity
    have : (q : ℤ) + (k : ℤ) * (n : ℤ) < (i : ℤ) * (q : ℤ) := by exact_mod_cast hgt
    linarith : (1 : ℤ) * (q : ℤ) < ((i : ℤ) + ((q - k : ℕ) : ℤ) * (L : ℤ) - (n : ℤ)) * (q : ℤ))
    (by positivity : (0 : ℤ) ≤ (q : ℤ))
  refine ⟨by omega, ?_⟩
  have : ((i + (q - k) * L - n : ℕ) : ℤ) * (q : ℤ) - ((q - k : ℕ) : ℤ) * (Ntop : ℤ) =
      (i : ℤ) * (q : ℤ) - (k : ℤ) * (n : ℤ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul]; exact hz
  omega

/-- Regime-C Coulomb branch spectrum bijection onto `gaugingTopPartition`. -/
theorem regimeC_spectrum_eq {p N : ℕ} (hp : 0 < p) (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y ≤ p) :
    (((coulombPairs p N N Y).filter fun x ↦ x.2 < p / Nat.gcd p N).map
        fun x ↦ ((x.1 * p - x.2 * N : ℕ) : ℚ) / (p : ℚ) : Multiset ℚ) =
      coulombSpectrum (p / Nat.gcd p N) (gaugingTopSize p N Y) (gaugingTopSize p N Y)
        (gaugingTopPartition p N Y hY) := by
  have hm := Nat.gcd_pos_of_pos_left N hp; have hq := div_gcd_pos_left hp N
  have hNtop_add : gaugingTopSize p N Y + N / Nat.gcd p N = (p / Nat.gcd p N) * Y.parts.card := by
    rw [gaugingTopSize_def, Nat.sub_add_cancel (div_gcd_le_mul_card Y hY)]
  let f : ℕ × ℕ → ℕ × ℕ := fun x ↦
    (x.1 + (p / Nat.gcd p N - x.2) * Y.parts.card - N / Nat.gcd p N, p / Nat.gcd p N - x.2)
  let L1 := (coulombPairs p N N Y).filter fun x ↦ x.2 < p / Nat.gcd p N
  have hnodup1 : (L1.map f).Nodup := ((nodup_coulombPairs p N N Y).filter _).map_on
      fun ⟨i₁, k₁⟩ h₁ ⟨i₂, k₂⟩ h₂ heq ↦ by
    rw [List.mem_filter, decide_eq_true_eq, mem_coulombPairs] at h₁ h₂
    rcases h₁ with ⟨h₁, hk₁⟩; rcases h₂ with ⟨h₂, hk₂⟩; dsimp only at hk₁ hk₂
    rcases Prod.mk.inj heq with ⟨hi, hk⟩; have hk_eq : k₁ = k₂ := by omega
    subst hk_eq
    have := (regimeC_arith hq hNtop_add hk₁ ((p_sub_gt_iff_div hp).mp h₁.2.2.2.2.2)).1
    have := (regimeC_arith hq hNtop_add hk₂ ((p_sub_gt_iff_div hp).mp h₂.2.2.2.2.2)).1
    dsimp only [f] at hi; ext <;> omega
  have hperm : (L1.map f).Perm (coulombPairs (p / Nat.gcd p N) (gaugingTopSize p N Y)
      (gaugingTopSize p N Y) (gaugingTopPartition p N Y hY)) := by
    rw [List.perm_ext_iff_of_nodup hnodup1 (nodup_coulombPairs _ _ _ _)]
    rintro ⟨i', k'⟩; rw [List.mem_map, mem_coulombPairs]; constructor
    · rintro ⟨⟨i, k⟩, hmem, heq⟩
      rw [List.mem_filter, decide_eq_true_eq, mem_coulombPairs] at hmem
      rcases hmem with ⟨⟨_, _, hk₁, _, hbox, hgt⟩, hkq⟩; dsimp only at hkq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hgtq := (p_sub_gt_iff_div hp).mp hgt
      obtain ⟨hge, hnum⟩ := regimeC_arith hq hNtop_add hkq hgtq
      have hbox_top := boxesUpToCol_gaugingTop Y hY hkq; dsimp only [f]
      have hle_box : i + (p / Nat.gcd p N - k) * Y.parts.card - N / Nat.gcd p N ≤
          boxesUpToCol (gaugingTopPartition p N Y hY) (p / Nat.gcd p N - k) := by omega
      exact ⟨by omega, hle_box.trans (boxesUpToCol_le_N _ _), by omega, by omega, hle_box, by omega⟩
    · rintro ⟨_, _, hk₁, hk₂, hbox, hgt⟩
      obtain ⟨hge, hnum⟩ := regimeC_arith hq (by omega : N / Nat.gcd p N + gaugingTopSize p N Y =
        (p / Nat.gcd p N) * Y.parts.card) hk₂ (by omega : p / Nat.gcd p N +
        k' * gaugingTopSize p N Y < i' * (p / Nat.gcd p N))
      have hkq : p / Nat.gcd p N - k' < p / Nat.gcd p N := by omega
      have hk' : p / Nat.gcd p N - (p / Nat.gcd p N - k') = k' := by omega
      have hbox_top := boxesUpToCol_gaugingTop Y hY hkq; rw [hk'] at hbox_top
      have haddL : (p / Nat.gcd p N - k') * Y.parts.card + k' * Y.parts.card =
          (p / Nat.gcd p N) * Y.parts.card := by rw [← Nat.add_mul, Nat.sub_add_cancel hk₂.le]
      have hle_box : i' + (p / Nat.gcd p N - k') * Y.parts.card - gaugingTopSize p N Y ≤
          boxesUpToCol Y (p / Nat.gcd p N - k') := by omega
      refine ⟨(i' + (p / Nat.gcd p N - k') * Y.parts.card - gaugingTopSize p N Y,
          p / Nat.gcd p N - k'), ?_,
        Prod.ext (by dsimp only [f]; rw [hk']; omega) (by dsimp only [f]; omega)⟩
      rw [List.mem_filter, decide_eq_true_eq, mem_coulombPairs]
      exact ⟨⟨by omega, hle_box.trans (boxesUpToCol_le_N _ _), by omega,
        lt_of_lt_of_le hkq (Nat.div_le_self p _), hle_box, (p_sub_gt_iff_div hp).mpr (by omega)⟩,
        hkq⟩
  have hmap : L1.map (fun x ↦ ((x.1 * p - x.2 * N : ℕ) : ℚ) / (p : ℚ)) =
      (L1.map f).map fun x ↦ ((x.1 * (p / Nat.gcd p N) - x.2 * gaugingTopSize p N Y : ℕ) : ℚ) /
        ((p / Nat.gcd p N : ℕ) : ℚ) := by
    rw [List.map_map]; refine List.map_congr_left fun ⟨i, k⟩ hmem ↦ ?_
    rw [List.mem_filter, decide_eq_true_eq, mem_coulombPairs] at hmem
    have hnum := (regimeC_arith hq hNtop_add hmem.2 ((p_sub_gt_iff_div hp).mp
      hmem.1.2.2.2.2.2)).2
    have hL : i * p - k * N = Nat.gcd p N * (i * (p / Nat.gcd p N) - k * (N / Nat.gcd p N)) :=
      p_sub_factor
    have hpQ : (p : ℚ) = ((Nat.gcd p N * (p / Nat.gcd p N) : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left p N)).symm
    simp only [Function.comp_def, f, hnum, hL, hpQ]; exact div_mul_cancel_rat hm
  rw [coulombSpectrum_def, hmap, Multiset.coe_eq_coe]; exact hperm.map _

private theorem regimeB_arith {q n i k : ℕ} (hq : 0 < q) (hk : q < k)
    (hgt : q + k * n < i * q) :
    n + 2 ≤ i ∧ q + (k - q) * n < (i - n) * q ∧ (i - n) * q - (k - q) * n = i * q - k * n := by
  have : (k - q) * n + q * n = k * n := by rw [← Nat.add_mul, Nat.sub_add_cancel hk.le]
  have : n * q = q * n := Nat.mul_comm n q
  have hni : n + 2 ≤ i := by
    have := Nat.lt_of_mul_lt_mul_right (by nlinarith : (n + 1) * q < i * q); omega
  have : (i - n) * q + n * q = i * q := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  exact ⟨hni, by omega, by omega⟩

/-- **Unconditional Coulomb branch spectrum conservation** for `eq:typeIwEMD`. -/
theorem gauging_coulombSpectrum_eq {p N : ℕ} (hp : 0 < p) (hm : 2 ≤ Nat.gcd p N)
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p) :
    coulombSpectrum p N N Y =
      coulombSpectrum (p / Nat.gcd p N) (gaugingTopSize p N Y) (gaugingTopSize p N Y)
          (gaugingTopPartition p N Y hY) +
        coulombSpectrum ((Nat.gcd p N - 1) * (p / Nat.gcd p N))
          (gaugingBotSize p N) (gaugingBotSize p N) (gaugingBotPartition p N Y hY) +
        vectorMultipletCB (rGauge p N Y) := by
  have hmpos : 0 < Nat.gcd p N := by omega
  have hm1 : 0 < Nat.gcd p N - 1 := by omega
  have hp_eq : Nat.gcd p N * (p / Nat.gcd p N) = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p N)
  have hN_eq : Nat.gcd p N * (N / Nat.gcd p N) = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right p N)
  have hq := div_gcd_pos_left hp N
  have hp_bot : (Nat.gcd p N - 1) * (p / Nat.gcd p N) + p / Nat.gcd p N = p := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hmpos, hp_eq]
  have hN_bot : N / Nat.gcd p N + gaugingBotSize p N = N := by
    rw [gaugingBotSize_def, Nat.add_sub_cancel' (Nat.div_le_self N _)]
  have hbox_q := div_gcd_add_rGauge Y hY
  let P := coulombPairs p N N Y
  let P_lt := P.filter fun x ↦ x.2 < p / Nat.gcd p N
  let P_gt := P.filter fun x ↦ p / Nat.gcd p N < x.2
  let P_eq := P.filter fun x ↦ x.2 = p / Nat.gcd p N
  let dim : ℕ × ℕ → ℚ := fun x ↦ ((x.1 * p - x.2 * N : ℕ) : ℚ) / (p : ℚ)
  have hsplit : (P : Multiset (ℕ × ℕ)) =
      (P_lt : Multiset (ℕ × ℕ)) + (P_gt : Multiset (ℕ × ℕ)) + (P_eq : Multiset (ℕ × ℕ)) := by
    change (P : Multiset (ℕ × ℕ)) = ↑(P_lt ++ P_gt ++ P_eq); rw [Multiset.coe_eq_coe]
    refine (List.perm_ext_iff_of_nodup (nodup_coulombPairs p N N Y) ?_).mpr fun x ↦ ?_
    · exact ((nodup_coulombPairs p N N Y).filter _ |>.append
        ((nodup_coulombPairs p N N Y).filter _) fun _ h1 h2 ↦ by
          rw [List.mem_filter, decide_eq_true_eq] at h1 h2; omega).append
        ((nodup_coulombPairs p N N Y).filter _) fun _ h1 h2 ↦ by
          simp only [P_eq, List.mem_append, List.mem_filter, decide_eq_true_eq] at h1 h2
          rcases h1 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
    · simp only [P_lt, P_gt, P_eq, List.mem_append, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun hx ↦ by
        rcases lt_trichotomy x.2 (p / Nat.gcd p N) with h | h | h
        · exact Or.inl (Or.inl ⟨hx, h⟩)
        · exact Or.inr ⟨hx, h⟩
        · exact Or.inl (Or.inr ⟨hx, h⟩), by rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h⟩
  have hB : ((P_gt.map dim : List ℚ) : Multiset ℚ) =
      coulombSpectrum ((Nat.gcd p N - 1) * (p / Nat.gcd p N)) (gaugingBotSize p N)
        (gaugingBotSize p N) (gaugingBotPartition p N Y hY) := by
    let g : ℕ × ℕ → ℕ × ℕ := fun x ↦ (x.1 - N / Nat.gcd p N, x.2 - p / Nat.gcd p N)
    have hnodupB : (P_gt.map g).Nodup := ((nodup_coulombPairs p N N Y).filter _).map_on
        fun ⟨i₁, k₁⟩ h₁ ⟨i₂, k₂⟩ h₂ heq ↦ by
      rw [List.mem_filter, decide_eq_true_eq, mem_coulombPairs] at h₁ h₂
      have := (regimeB_arith hq h₁.2 ((p_sub_gt_iff_div hp).mp h₁.1.2.2.2.2.2)).1
      have := (regimeB_arith hq h₂.2 ((p_sub_gt_iff_div hp).mp h₂.1.2.2.2.2.2)).1
      rcases Prod.mk.inj heq with ⟨hi, hk⟩; dsimp only [g] at hi hk; ext <;> omega
    have hpermB : (P_gt.map g).Perm (coulombPairs ((Nat.gcd p N - 1) * (p / Nat.gcd p N))
        (gaugingBotSize p N) (gaugingBotSize p N) (gaugingBotPartition p N Y hY)) := by
      rw [List.perm_ext_iff_of_nodup hnodupB (nodup_coulombPairs _ _ _ _)]
      rintro ⟨i', k'⟩; rw [List.mem_map, mem_coulombPairs]; constructor
      · rintro ⟨⟨i, k⟩, hmem, heq⟩
        rw [List.mem_filter, decide_eq_true_eq, mem_coulombPairs] at hmem
        rcases hmem with ⟨⟨_, hi₂, _, hk₂, hbox, hgt⟩, hqk⟩; dsimp only at hqk
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        obtain ⟨hni, hsub, _⟩ := regimeB_arith hq hqk ((p_sub_gt_iff_div hp).mp hgt)
        have hbox_b := boxesUpToCol_gaugingBot Y hY (by omega : 1 ≤ k - p / Nat.gcd p N)
        rw [Nat.add_sub_cancel' hqk.le] at hbox_b; dsimp only [g]
        refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
        rw [gaugingBotSize_eq_mul]; exact (mul_sub_gt_iff_div hm1).mpr hsub
      · rintro ⟨hi₁, hi₂, hk₁, hk₂, hbox, hgt⟩
        have hsub : p / Nat.gcd p N + k' * (N / Nat.gcd p N) < i' * (p / Nat.gcd p N) :=
          (mul_sub_gt_iff_div hm1).mp (by rwa [← gaugingBotSize_eq_mul])
        have hbox_b := boxesUpToCol_gaugingBot Y hY hk₁
        refine ⟨(i' + N / Nat.gcd p N, p / Nat.gcd p N + k'), ?_,
          Prod.ext (by dsimp only [g]; omega) (by dsimp only [g]; omega)⟩
        rw [List.mem_filter, decide_eq_true_eq, mem_coulombPairs]
        exact ⟨⟨le_trans hi₁ (Nat.le_add_right _ _), by omega, by omega, by omega, by omega,
          (p_sub_gt_iff_div hp).mpr (by nlinarith)⟩, by omega⟩
    have hmapB : P_gt.map dim = (P_gt.map g).map fun x ↦
        ((x.1 * ((Nat.gcd p N - 1) * (p / Nat.gcd p N)) - x.2 * gaugingBotSize p N : ℕ) : ℚ) /
          (((Nat.gcd p N - 1) * (p / Nat.gcd p N) : ℕ) : ℚ) := by
      rw [List.map_map]; refine List.map_congr_left fun ⟨i, k⟩ hmem ↦ ?_
      rw [List.mem_filter, decide_eq_true_eq, mem_coulombPairs] at hmem
      have hnum := (regimeB_arith hq hmem.2 ((p_sub_gt_iff_div hp).mp hmem.1.2.2.2.2.2)).2.2
      have hL : i * p - k * N = Nat.gcd p N * (i * (p / Nat.gcd p N) - k * (N / Nat.gcd p N)) :=
        p_sub_factor
      have hR : (i - N / Nat.gcd p N) * ((Nat.gcd p N - 1) * (p / Nat.gcd p N)) -
          (k - p / Nat.gcd p N) * gaugingBotSize p N =
          (Nat.gcd p N - 1) * ((i - N / Nat.gcd p N) * (p / Nat.gcd p N) -
            (k - p / Nat.gcd p N) * (N / Nat.gcd p N)) := by
        rw [gaugingBotSize_eq_mul]; exact mul_sub_factor
      have hpQ : (p : ℚ) = ((Nat.gcd p N * (p / Nat.gcd p N) : ℕ) : ℚ) := by
        exact_mod_cast hp_eq.symm
      simp only [Function.comp_def, dim, g, hL, hR, hnum, hpQ]
      rw [div_mul_cancel_rat hmpos, div_mul_cancel_rat hm1]
    rw [coulombSpectrum_def, hmapB, Multiset.coe_eq_coe]; exact hpermB.map _
  have hA : ((P_eq.map dim : List ℚ) : Multiset ℚ) = vectorMultipletCB (rGauge p N Y) := by
    let h : ℕ × ℕ → ℕ := fun x ↦ x.1 - N / Nat.gcd p N
    have hgtA : ∀ {i}, p < i * p - (p / Nat.gcd p N) * N → N / Nat.gcd p N + 2 ≤ i :=
      fun {i} hi ↦ by
        have h1 := (p_sub_gt_iff_div hp).mp hi
        have := Nat.lt_of_mul_lt_mul_right (by nlinarith :
          (N / Nat.gcd p N + 1) * (p / Nat.gcd p N) < i * (p / Nat.gcd p N)); omega
    have hnodupA : (P_eq.map h).Nodup :=
      ((nodup_coulombPairs p N N Y).filter _).map_on fun ⟨i₁, k₁⟩ h₁ ⟨i₂, k₂⟩ h₂ heq ↦ by
        rw [List.mem_filter, decide_eq_true_eq, mem_coulombPairs] at h₁ h₂
        rcases h₁ with ⟨h₁, hk₁⟩; rcases h₂ with ⟨h₂, hk₂⟩; dsimp only at hk₁ hk₂
        subst hk₁; subst hk₂
        have := hgtA h₁.2.2.2.2.2; have := hgtA h₂.2.2.2.2.2
        dsimp only [h] at heq; ext <;> omega
    have hpermA : (P_eq.map h).Perm (List.range' 2 (rGauge p N Y - 1)) := by
      rw [List.perm_ext_iff_of_nodup hnodupA List.nodup_range']
      intro d; rw [List.mem_map, List.mem_range'_1]; constructor
      · rintro ⟨⟨i, k⟩, hmem, rfl⟩
        rw [List.mem_filter, decide_eq_true_eq, mem_coulombPairs] at hmem
        rcases hmem with ⟨⟨_, _, _, _, hbox, hgt⟩, rfl⟩; have := hgtA hgt; dsimp only [h]; omega
      · rintro ⟨hd1, hd2⟩
        refine ⟨(d + N / Nat.gcd p N, p / Nat.gcd p N), ?_, by dsimp only [h]; omega⟩
        rw [List.mem_filter, decide_eq_true_eq, mem_coulombPairs]
        have hbox_dn : d + N / Nat.gcd p N ≤ boxesUpToCol Y (p / Nat.gcd p N) := by omega
        have hqlt : p / Nat.gcd p N < p := by
          have := Nat.mul_lt_mul_of_pos_right (by omega : 1 < Nat.gcd p N) hq; omega
        exact ⟨⟨le_trans hd1 (Nat.le_add_right _ _), hbox_dn.trans (boxesUpToCol_le_N _ _), hq,
          hqlt, hbox_dn, (p_sub_gt_iff_div hp).mpr (by nlinarith)⟩, rfl⟩
    have hmapA : P_eq.map dim = (P_eq.map h).map (Nat.cast : ℕ → ℚ) := by
      rw [List.map_map]; refine List.map_congr_left fun ⟨i, k⟩ hmem ↦ ?_
      rw [List.mem_filter, decide_eq_true_eq, mem_coulombPairs] at hmem; rcases hmem with ⟨_, rfl⟩
      have hnum : i * p - (p / Nat.gcd p N) * N = (i - N / Nat.gcd p N) * p := by
        rw [show (p / Nat.gcd p N) * N = (N / Nat.gcd p N) * p by
          have : (p / Nat.gcd p N) * (Nat.gcd p N * (N / Nat.gcd p N)) =
            (N / Nat.gcd p N) * (Nat.gcd p N * (p / Nat.gcd p N)) := by ring
          rwa [hp_eq, hN_eq] at this, ← Nat.sub_mul]
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      simp only [Function.comp_def, dim, h, hnum, Nat.cast_mul, mul_div_cancel_right₀ _ hp0]
    rw [vectorMultipletCB_def, hmapA, Multiset.coe_eq_coe]; exact hpermA.map _
  rw [coulombSpectrum_def, ← Multiset.map_coe]; change ((P : Multiset (ℕ × ℕ)).map dim) = _
  rw [hsplit, Multiset.map_add, Multiset.map_add, Multiset.map_coe, Multiset.map_coe,
    Multiset.map_coe, regimeC_spectrum_eq hp Y hY, hB, hA]

/-- Partition of a multiset's cardinality into `k < ·` and `· ≤ k`. -/
theorem card_filter_gt_add_le {s : Multiset ℕ} (k : ℕ) :
    (s.filter (k < ·)).card + (s.filter (· ≤ k)).card = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.filter_cons, Multiset.card_cons]
    by_cases h : k < a
    · simp only [h, show ¬ (a ≤ k) by omega, ↓reduceIte, Multiset.singleton_add,
        Multiset.card_cons, zero_add]; omega
    · simp only [h, show a ≤ k by omega, ↓reduceIte, Multiset.singleton_add,
        Multiset.card_cons, zero_add]; omega

private theorem card_filter_replicate_one_eq_zero {r j : ℕ} (hj : 1 ≤ j) :
    ((Multiset.replicate r 1).filter (j < ·)).card = 0 := by
  rw [Multiset.filter_eq_nil.mpr fun x hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; omega,
    Multiset.card_zero]

/-- Conjugate column-square sum identity for `gaugingTopPartition`. -/
theorem sum_sq_conjugate_gaugingTop {p N : ℕ} (hp : 0 < p) (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y ≤ p) :
    ((((gaugingTopPartition p N Y hY).conjugate.parts.map (· ^ 2)).sum : ℕ) : ℤ) =
      ((p / Nat.gcd p N : ℕ) : ℤ) * (Y.parts.card : ℤ) ^ 2 -
        2 * (Y.parts.card : ℤ) * ((N / Nat.gcd p N : ℕ) : ℤ) +
        (∑ j ∈ Finset.range (p / Nat.gcd p N), ((Y.parts.filter (j < ·)).card : ℤ) ^ 2) -
        2 * (rGauge p N Y : ℤ) * ((Y.parts.filter (p / Nat.gcd p N - 1 < ·)).card : ℤ) +
        (rGauge p N Y : ℤ) ^ 2 := by
  have hq := div_gcd_pos_left hp N
  have hbound : ∀ z ∈ (gaugingTopPartition p N Y hY).parts, z ≤ p / Nat.gcd p N := fun z hz ↦ by
    rcases Multiset.mem_add.mp (gaugingTopPartition_parts p N Y hY ▸ hz) with h | h
    · rcases Multiset.mem_map.mp (yTildePosParts_def _ _ ▸ h) with ⟨y, hy, rfl⟩
      have := (Multiset.mem_filter.mp hy).2; omega
    · rw [(Multiset.mem_replicate.mp h).2]; exact hq
  conv_lhs =>
    rw [(gaugingTopPartition p N Y hY).sum_map_conjugate_parts (· ^ 2) (by norm_num) hbound,
      Nat.cast_sum,
      show Finset.range (p / Nat.gcd p N) = insert 0 (Finset.Ico 1 (p / Nat.gcd p N)) by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
  have h0 : ((((gaugingTopPartition p N Y hY).parts.filter (0 < ·)).card : ℕ) : ℤ) =
      (Y.parts.card : ℤ) - ((Y.parts.filter (p / Nat.gcd p N - 1 < ·)).card : ℤ) +
        (rGauge p N Y : ℤ) := by
    rw [Nat.Partition.filter_pos_parts, gaugingTopPartition_parts, Multiset.card_add,
      yTildePosParts_def, Multiset.card_map, Multiset.card_replicate,
      Multiset.filter_congr fun a _ ↦ show a < p / Nat.gcd p N ↔ a ≤ p / Nat.gcd p N - 1 by omega]
    have := card_filter_gt_add_le (s := Y.parts) (p / Nat.gcd p N - 1); omega
  have hpos : ∑ j ∈ Finset.Ico 1 (p / Nat.gcd p N),
      ((((gaugingTopPartition p N Y hY).parts.filter (j < ·)).card : ℕ) : ℤ) ^ 2 =
      ∑ t ∈ Finset.range (p / Nat.gcd p N - 1),
        ((Y.parts.card : ℤ) - ((Y.parts.filter (t < ·)).card : ℤ)) ^ 2 :=
    Finset.sum_bij (fun j _ ↦ p / Nat.gcd p N - 1 - j)
      (fun j hj ↦ by rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega)
      (fun j₁ h₁ j₂ h₂ heq ↦ by rw [Finset.mem_Ico] at h₁ h₂; omega)
      (fun t ht ↦ by
        rw [Finset.mem_range] at ht
        exact ⟨p / Nat.gcd p N - 1 - t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        rw [gaugingTopPartition_parts, Multiset.filter_add, Multiset.card_add,
          card_filter_replicate_one_eq_zero hj.1, add_zero, yTildePosParts_def, Multiset.filter_map,
          Multiset.card_map, Multiset.filter_filter, Multiset.filter_congr fun a _ ↦
            show (((fun x ↦ j < x) ∘ (p / Nat.gcd p N - ·)) a ∧ a < p / Nat.gcd p N) ↔
              a ≤ p / Nat.gcd p N - 1 - j by simp only [Function.comp_def]; omega]
        have := card_filter_gt_add_le (s := Y.parts) (p / Nat.gcd p N - 1 - j)
        rw [show ((Y.parts.filter (· ≤ p / Nat.gcd p N - 1 - j)).card : ℤ) =
          (Y.parts.card : ℤ) - ((Y.parts.filter (p / Nat.gcd p N - 1 - j < ·)).card : ℤ) by
            omega])
  have hfull : ∑ t ∈ Finset.range (p / Nat.gcd p N),
      ((Y.parts.card : ℤ) - ((Y.parts.filter (t < ·)).card : ℤ)) ^ 2 =
      ((p / Nat.gcd p N : ℕ) : ℤ) * (Y.parts.card : ℤ) ^ 2 -
        2 * (Y.parts.card : ℤ) * (((N / Nat.gcd p N : ℕ) : ℤ) + (rGauge p N Y : ℤ)) +
        ∑ t ∈ Finset.range (p / Nat.gcd p N), ((Y.parts.filter (t < ·)).card : ℤ) ^ 2 := by
    have hbox : ∑ t ∈ Finset.range (p / Nat.gcd p N), ((Y.parts.filter (t < ·)).card : ℤ) =
        ((N / Nat.gcd p N : ℕ) : ℤ) + (rGauge p N Y : ℤ) := by
      exact_mod_cast (boxesUpToCol_eq_sum_range_filter Y (p / Nat.gcd p N)).symm.trans
        (div_gcd_add_rGauge Y hY).symm
    rw [Finset.sum_congr rfl fun t _ ↦ show
        ((Y.parts.card : ℤ) - ((Y.parts.filter (t < ·)).card : ℤ)) ^ 2 =
          (Y.parts.card : ℤ) ^ 2 - 2 * (Y.parts.card : ℤ) * ((Y.parts.filter (t < ·)).card : ℤ) +
            ((Y.parts.filter (t < ·)).card : ℤ) ^ 2 by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum, hbox]
  have hsplit_t : ∑ t ∈ Finset.range (p / Nat.gcd p N),
      ((Y.parts.card : ℤ) - ((Y.parts.filter (t < ·)).card : ℤ)) ^ 2 =
      (∑ t ∈ Finset.range (p / Nat.gcd p N - 1),
        ((Y.parts.card : ℤ) - ((Y.parts.filter (t < ·)).card : ℤ)) ^ 2) +
        ((Y.parts.card : ℤ) - ((Y.parts.filter (p / Nat.gcd p N - 1 < ·)).card : ℤ)) ^ 2 := by
    conv_lhs =>
      rw [show p / Nat.gcd p N = (p / Nat.gcd p N - 1) + 1 by omega, Finset.sum_range_succ]
  simp only [Nat.cast_pow]; rw [h0, hpos]; linear_combination hfull - hsplit_t

/-- Conjugate column-square sum identity for `gaugingBotPartition`. -/
theorem sum_sq_conjugate_gaugingBot {p N : ℕ} (hp : 0 < p) (hm : 2 ≤ Nat.gcd p N)
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p) :
    ((((gaugingBotPartition p N Y hY).conjugate.parts.map (· ^ 2)).sum : ℕ) : ℤ) =
      (∑ j ∈ Finset.Ico (p / Nat.gcd p N) p, ((Y.parts.filter (j < ·)).card : ℤ) ^ 2) +
        2 * (rGauge p N Y : ℤ) * ((Y.parts.filter (p / Nat.gcd p N < ·)).card : ℤ) +
        (rGauge p N Y : ℤ) ^ 2 := by
  have hpbot : (Nat.gcd p N - 1) * (p / Nat.gcd p N) + p / Nat.gcd p N = p := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ Nat.gcd p N),
      Nat.mul_div_cancel' (Nat.gcd_dvd_left p N)]
  have hpbot_pos : 0 < (Nat.gcd p N - 1) * (p / Nat.gcd p N) :=
    Nat.mul_pos (by omega) (div_gcd_pos_left hp N)
  have hbound : ∀ z ∈ (gaugingBotPartition p N Y hY).parts,
      z ≤ (Nat.gcd p N - 1) * (p / Nat.gcd p N) := fun z hz ↦ by
    rcases Multiset.mem_add.mp (gaugingBotPartition_parts p N Y hY ▸ hz) with h | h
    · rcases Multiset.mem_map.mp (yTildeNegParts_def _ _ ▸ h) with ⟨y, hy, rfl⟩
      have := hY y (Multiset.mem_filter.mp hy).1; omega
    · rw [(Multiset.mem_replicate.mp h).2]; exact hpbot_pos
  conv_lhs =>
    rw [(gaugingBotPartition p N Y hY).sum_map_conjugate_parts (· ^ 2) (by norm_num) hbound,
      Nat.cast_sum, show Finset.range ((Nat.gcd p N - 1) * (p / Nat.gcd p N)) =
          insert 0 (Finset.Ico 1 ((Nat.gcd p N - 1) * (p / Nat.gcd p N))) by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
  have h0 : ((((gaugingBotPartition p N Y hY).parts.filter (0 < ·)).card : ℕ) : ℤ) =
      ((Y.parts.filter (p / Nat.gcd p N < ·)).card : ℤ) + (rGauge p N Y : ℤ) := by
    rw [Nat.Partition.filter_pos_parts, gaugingBotPartition_parts, Multiset.card_add,
      yTildeNegParts_def, Multiset.card_map, Multiset.card_replicate]; push_cast; rfl
  have hpos : ∑ j ∈ Finset.Ico 1 ((Nat.gcd p N - 1) * (p / Nat.gcd p N)),
      ((((gaugingBotPartition p N Y hY).parts.filter (j < ·)).card : ℕ) : ℤ) ^ 2 =
      ∑ j ∈ Finset.Ico (p / Nat.gcd p N + 1) p, ((Y.parts.filter (j < ·)).card : ℤ) ^ 2 :=
    Finset.sum_bij (fun j _ ↦ p / Nat.gcd p N + j)
      (fun j hj ↦ by rw [Finset.mem_Ico] at hj ⊢; omega) (fun _ _ _ _ heq ↦ by omega)
      (fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        exact ⟨j - p / Nat.gcd p N, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        rw [gaugingBotPartition_parts, Multiset.filter_add, Multiset.card_add,
          card_filter_replicate_one_eq_zero hj.1, add_zero, yTildeNegParts_def, Multiset.filter_map,
          Multiset.card_map, Multiset.filter_filter, Multiset.filter_congr fun a _ ↦
            show (((fun x ↦ j < x) ∘ (· - p / Nat.gcd p N)) a ∧ p / Nat.gcd p N < a) ↔
              p / Nat.gcd p N + j < a by simp only [Function.comp_def]; omega])
  have hIco : Finset.Ico (p / Nat.gcd p N) p =
      insert (p / Nat.gcd p N) (Finset.Ico (p / Nat.gcd p N + 1) p) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  simp only [Nat.cast_pow]; rw [h0, hpos, hIco, Finset.sum_insert (by simp)]; ring

/-- **Unconditional $c - a$ central charge conservation** for `eq:typeIwEMD`. -/
theorem gauging_c_sub_a_eq {p N : ℕ} (hp : 0 < p) (hN : 0 < N) (hm : 2 ≤ Nat.gcd p N)
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p) (hr : 1 ≤ rGauge p N Y) :
    cCentralChargeIR p N N Y - aCentralChargeIR p N N Y =
      (cCentralChargeIR (p / Nat.gcd p N) (gaugingTopSize p N Y) (gaugingTopSize p N Y)
          (gaugingTopPartition p N Y hY) -
        aCentralChargeIR (p / Nat.gcd p N) (gaugingTopSize p N Y) (gaugingTopSize p N Y)
          (gaugingTopPartition p N Y hY)) +
      (cCentralChargeIR ((Nat.gcd p N - 1) * (p / Nat.gcd p N))
          (gaugingBotSize p N) (gaugingBotSize p N) (gaugingBotPartition p N Y hY) -
        aCentralChargeIR ((Nat.gcd p N - 1) * (p / Nat.gcd p N))
          (gaugingBotSize p N) (gaugingBotSize p N) (gaugingBotPartition p N Y hY)) +
      (cVector (rGauge p N Y) - aVector (rGauge p N Y)) +
      (cFundHyper (yTildeZeroCount (p / Nat.gcd p N) Y) (rGauge p N Y) -
        aFundHyper (yTildeZeroCount (p / Nat.gcd p N) Y) (rGauge p N Y)) := by
  have hp_eq : Nat.gcd p N * (p / Nat.gcd p N) = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p N)
  have hN_eq : Nat.gcd p N * (N / Nat.gcd p N) = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right p N)
  have hq := div_gcd_pos_left hp N
  have hnpos : 1 ≤ N / Nat.gcd p N :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hN_eq; omega
  have hNtop_pos : 1 ≤ gaugingTopSize p N Y := by
    have := yTildePosParts_sum_add_boxesUpToCol (p / Nat.gcd p N) Y
    have := div_gcd_add_rGauge Y hY; rw [gaugingTopSize_def]; omega
  have hTop := c_sub_a_IR_typeI hq hNtop_pos (gaugingTopPartition p N Y hY)
  have hBot := c_sub_a_IR_typeI (Nat.mul_pos (by omega : 0 < Nat.gcd p N - 1) hq)
    (by rw [gaugingBotSize_eq_mul]; exact Nat.mul_pos (by omega : 0 < Nat.gcd p N - 1) hnpos)
    (gaugingBotPartition p N Y hY)
  rw [gcd_gaugingTop hp Y hY] at hTop; rw [gcd_gaugingBot hp] at hBot
  have hsqY : (((Y.conjugate.parts.map (· ^ 2)).sum : ℕ) : ℤ) =
      (∑ j ∈ Finset.range (p / Nat.gcd p N), ((Y.parts.filter (j < ·)).card : ℤ) ^ 2) +
        (∑ j ∈ Finset.Ico (p / Nat.gcd p N) p, ((Y.parts.filter (j < ·)).card : ℤ) ^ 2) := by
    rw [Y.sum_map_conjugate_parts (· ^ 2) (by norm_num) hY, Nat.cast_sum,
      show Finset.range p = Finset.range (p / Nat.gcd p N) ∪ Finset.Ico (p / Nat.gcd p N) p by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        have := Nat.div_le_self p (Nat.gcd p N); omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)]
    simp only [Nat.cast_pow]
  have hdiff : ((Y.parts.filter (p / Nat.gcd p N - 1 < ·)).card : ℤ) -
      ((Y.parts.filter (p / Nat.gcd p N < ·)).card : ℤ) =
      (yTildeZeroCount (p / Nat.gcd p N) Y : ℤ) := by
    have h1 := card_filter_lt_add_zeroCount_add_gt (p / Nat.gcd p N) Y
    have h2 := card_filter_gt_add_le (s := Y.parts) (p / Nat.gcd p N - 1)
    rw [Multiset.filter_congr fun a _ ↦ show a < p / Nat.gcd p N ↔ a ≤ p / Nat.gcd p N - 1 by omega]
      at h1; omega
  have hsq_relZ : ((((gaugingTopPartition p N Y hY).conjugate.parts.map (· ^ 2)).sum : ℕ) : ℤ) +
      ((((gaugingBotPartition p N Y hY).conjugate.parts.map (· ^ 2)).sum : ℕ) : ℤ) =
      (((Y.conjugate.parts.map (· ^ 2)).sum : ℕ) : ℤ) +
        ((p / Nat.gcd p N : ℕ) : ℤ) * (Y.parts.card : ℤ) ^ 2 -
        2 * (Y.parts.card : ℤ) * ((N / Nat.gcd p N : ℕ) : ℤ) + 2 * (rGauge p N Y : ℤ) ^ 2 -
        2 * (rGauge p N Y : ℤ) * (yTildeZeroCount (p / Nat.gcd p N) Y : ℤ) := by
    linear_combination sum_sq_conjugate_gaugingTop hp Y hY +
      sum_sq_conjugate_gaugingBot hp hm Y hY - hsqY - 2 * (rGauge p N Y : ℤ) * hdiff
  have hsq_rel := congrArg (Int.cast : ℤ → ℚ) hsq_relZ
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    Int.cast_ofNat] at hsq_rel
  have hvec : 48 * (cVector (rGauge p N Y) - aVector (rGauge p N Y)) =
      2 - 2 * (rGauge p N Y : ℚ) ^ 2 := by
    rw [cVector_def, aVector_def, Nat.cast_sub (by nlinarith : 1 ≤ rGauge p N Y ^ 2),
      Nat.cast_pow, Nat.cast_one]; ring
  have hhyp : 48 * (cFundHyper (yTildeZeroCount (p / Nat.gcd p N) Y) (rGauge p N Y) -
      aFundHyper (yTildeZeroCount (p / Nat.gcd p N) Y) (rGauge p N Y)) =
      2 * (yTildeZeroCount (p / Nat.gcd p N) Y : ℚ) * (rGauge p N Y : ℚ) := by
    rw [cFundHyper_def, aFundHyper_def]; ring
  have hNtopQ : (gaugingTopSize p N Y : ℚ) =
      ((p / Nat.gcd p N : ℕ) : ℚ) * (Y.parts.card : ℚ) - ((N / Nat.gcd p N : ℕ) : ℚ) := by
    rw [gaugingTopSize_def, Nat.cast_sub (div_gcd_le_mul_card Y hY), Nat.cast_mul]
  have hm1Q : ((Nat.gcd p N - 1 : ℕ) : ℚ) = (Nat.gcd p N : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Nat.gcd p N), Nat.cast_one]
  have hNbotQ : (gaugingBotSize p N : ℚ) =
      ((Nat.gcd p N : ℚ) - 1) * ((N / Nat.gcd p N : ℕ) : ℚ) := by
    rw [gaugingBotSize_eq_mul, Nat.cast_mul, hm1Q]
  have hpQ : (p : ℚ) = (Nat.gcd p N : ℚ) * ((p / Nat.gcd p N : ℕ) : ℚ) := by
    exact_mod_cast hp_eq.symm
  have hNQ : (N : ℚ) = (Nat.gcd p N : ℚ) * ((N / Nat.gcd p N : ℕ) : ℚ) := by
    exact_mod_cast hN_eq.symm
  have hpbotQ : (((Nat.gcd p N - 1) * (p / Nat.gcd p N) : ℕ) : ℚ) =
      ((Nat.gcd p N : ℚ) - 1) * ((p / Nat.gcd p N : ℕ) : ℚ) := by rw [Nat.cast_mul, hm1Q]
  have hq0 : ((p / Nat.gcd p N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (Nat.gcd p N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm10 : (Nat.gcd p N : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (Nat.gcd p N : ℚ) := by exact_mod_cast hm
    linarith
  have h48 : 48 * (cCentralChargeIR p N N Y - aCentralChargeIR p N N Y) =
      48 * (cCentralChargeIR (p / Nat.gcd p N) (gaugingTopSize p N Y) (gaugingTopSize p N Y)
          (gaugingTopPartition p N Y hY) -
        aCentralChargeIR (p / Nat.gcd p N) (gaugingTopSize p N Y) (gaugingTopSize p N Y)
          (gaugingTopPartition p N Y hY)) +
      48 * (cCentralChargeIR ((Nat.gcd p N - 1) * (p / Nat.gcd p N))
          (gaugingBotSize p N) (gaugingBotSize p N) (gaugingBotPartition p N Y hY) -
        aCentralChargeIR ((Nat.gcd p N - 1) * (p / Nat.gcd p N))
          (gaugingBotSize p N) (gaugingBotSize p N) (gaugingBotPartition p N Y hY)) +
      48 * (cVector (rGauge p N Y) - aVector (rGauge p N Y)) +
      48 * (cFundHyper (yTildeZeroCount (p / Nat.gcd p N) Y) (rGauge p N Y) -
        aFundHyper (yTildeZeroCount (p / Nat.gcd p N) Y) (rGauge p N Y)) := by
    rw [c_sub_a_IR_typeI hp hN Y, hTop, hBot, hvec, hhyp, hpQ, hNQ, hNtopQ, hNbotQ, hpbotQ, hm1Q]
    field_simp; linear_combination -(((p / Nat.gcd p N : ℕ) : ℚ) * hsq_rel)
  linarith

/-- **Unconditional conformal central charge $c$ conservation** for `eq:typeIwEMD`. -/
theorem gauging_cCentralCharge_eq {p N : ℕ} (hp : 0 < p) (hN : 0 < N) (hm : 2 ≤ Nat.gcd p N)
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p) (hr : 1 ≤ rGauge p N Y) :
    cCentralChargeIR p N N Y =
      cCentralChargeIR (p / Nat.gcd p N) (gaugingTopSize p N Y) (gaugingTopSize p N Y)
          (gaugingTopPartition p N Y hY) +
        cCentralChargeIR ((Nat.gcd p N - 1) * (p / Nat.gcd p N))
          (gaugingBotSize p N) (gaugingBotSize p N) (gaugingBotPartition p N Y hY) +
        cVector (rGauge p N Y) +
        cFundHyper (yTildeZeroCount (p / Nat.gcd p N) Y) (rGauge p N Y) := by
  have hca := gauging_c_sub_a_eq hp hN hm Y hY hr
  have hst := congrArg shapereTachikawa (gauging_coulombSpectrum_eq hp hm Y hY)
  rw [shapereTachikawa_add, shapereTachikawa_add, vectorMultipletCB_eq_Icc,
    (shapereTachikawa_vectorMultiplet hr).1, ← two_mul_aIR_sub_cIR, ← two_mul_aIR_sub_cIR,
    ← two_mul_aIR_sub_cIR] at hst
  have hvec : 2 * aVector (rGauge p N Y) - cVector (rGauge p N Y) =
      ((rGauge p N Y : ℚ) ^ 2 - 1) / 4 := by
    rw [aVector_def, cVector_def, Nat.cast_sub (by nlinarith : 1 ≤ rGauge p N Y ^ 2),
      Nat.cast_pow, Nat.cast_one]; ring
  have hhyp : 2 * aFundHyper (yTildeZeroCount (p / Nat.gcd p N) Y) (rGauge p N Y) -
      cFundHyper (yTildeZeroCount (p / Nat.gcd p N) Y) (rGauge p N Y) = 0 := by
    rw [aFundHyper_def, cFundHyper_def]; ring
  linarith

/-- **Unconditional conformal central charge $a$ conservation** for `eq:typeIwEMD`. -/
theorem gauging_aCentralCharge_eq {p N : ℕ} (hp : 0 < p) (hN : 0 < N) (hm : 2 ≤ Nat.gcd p N)
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p) (hr : 1 ≤ rGauge p N Y) :
    aCentralChargeIR p N N Y =
      aCentralChargeIR (p / Nat.gcd p N) (gaugingTopSize p N Y) (gaugingTopSize p N Y)
          (gaugingTopPartition p N Y hY) +
        aCentralChargeIR ((Nat.gcd p N - 1) * (p / Nat.gcd p N))
          (gaugingBotSize p N) (gaugingBotSize p N) (gaugingBotPartition p N Y hY) +
        aVector (rGauge p N Y) +
        aFundHyper (yTildeZeroCount (p / Nat.gcd p N) Y) (rGauge p N Y) := by
  linarith [gauging_c_sub_a_eq hp hN hm Y hY hr, gauging_cCentralCharge_eq hp hN hm Y hY hr]

end ConservationLaws

/-! ### 2. Iterated Algorithm (`eq:RkGauge`) and Non-Coprime Un-Higgsability -/

section IteratedAlgorithm

/-- Gauge rank $r^{(i)} = N - (N / m) i - \widetilde{N}_-^{(i)}$ at step `i` (`eq:RkGauge`). -/
def rGaugeStep (p N : ℕ) (Y : Nat.Partition N) (i : ℕ) : ℕ :=
  N - (N / Nat.gcd p N) * i -
    ((Y.parts.filter (i * (p / Nat.gcd p N) < ·)).map (· - i * (p / Nat.gcd p N))).sum
theorem rGaugeStep_def (p N : ℕ) (Y : Nat.Partition N) (i : ℕ) :
    rGaugeStep p N Y i = N - (N / Nat.gcd p N) * i -
      ((Y.parts.filter (i * (p / Nat.gcd p N) < ·)).map (· - i * (p / Nat.gcd p N))).sum := by rfl

/-- Step `i = 1` of `eq:RkGauge` agrees with `rGauge p N Y`. -/
theorem rGaugeStep_one_eq_rGauge {p N : ℕ} (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p) :
    rGaugeStep p N Y 1 = rGauge p N Y := by
  rw [rGaugeStep_def, mul_one, one_mul, rGauge_eq_sub Y hY, yTildeNegParts_def]

/-- Recursion for `eq:RkGauge`: step `i` on the bottom theory equals step `i + 1` on `(p, N, Y)`. -/
theorem rGaugeStep_gaugingBot {p N i : ℕ} (hp : 0 < p) (hm : 2 ≤ Nat.gcd p N) (hi : 1 ≤ i)
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p) :
    rGaugeStep ((Nat.gcd p N - 1) * (p / Nat.gcd p N)) (gaugingBotSize p N)
        (gaugingBotPartition p N Y hY) i = rGaugeStep p N Y (i + 1) := by
  have hm1 : 0 < Nat.gcd p N - 1 := by omega
  have hgcd := gcd_gaugingBot (N := N) hp
  have hp_div : ((Nat.gcd p N - 1) * (p / Nat.gcd p N)) /
      Nat.gcd ((Nat.gcd p N - 1) * (p / Nat.gcd p N)) (gaugingBotSize p N) = p / Nat.gcd p N := by
    rw [hgcd, Nat.mul_div_cancel_left _ hm1]
  have hN_div : gaugingBotSize p N /
      Nat.gcd ((Nat.gcd p N - 1) * (p / Nat.gcd p N)) (gaugingBotSize p N) = N / Nat.gcd p N := by
    rw [hgcd, gaugingBotSize_eq_mul, Nat.mul_div_cancel_left _ hm1]
  have hq := div_gcd_pos_left hp N
  have hrep0 : ((Multiset.replicate (rGauge p N Y) 1).filter (i * (p / Nat.gcd p N) < ·)) = 0 :=
    Multiset.filter_eq_nil.mpr fun x hx ↦ by
      rw [Multiset.eq_of_mem_replicate hx]; nlinarith
  have hfilt : (((gaugingBotPartition p N Y hY).parts.filter (i * (p / Nat.gcd p N) < ·)).map
      (· - i * (p / Nat.gcd p N))).sum =
      ((Y.parts.filter ((i + 1) * (p / Nat.gcd p N) < ·)).map
        (· - (i + 1) * (p / Nat.gcd p N))).sum := by
    rw [gaugingBotPartition_parts, Multiset.filter_add, hrep0, add_zero, yTildeNegParts_def,
      Multiset.filter_map, Multiset.map_map, Multiset.filter_filter,
      Multiset.filter_congr fun a _ ↦ show
        (((fun x ↦ i * (p / Nat.gcd p N) < x) ∘ (· - p / Nat.gcd p N)) a ∧ p / Nat.gcd p N < a) ↔
          (i + 1) * (p / Nat.gcd p N) < a by
        simp only [Function.comp_def, Nat.add_one_mul]; omega]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun a _ ↦ by
      simp only [Function.comp_def, Nat.add_one_mul]; omega)
  rw [rGaugeStep_def, rGaugeStep_def, hp_div, hN_div, hfilt, gaugingBotSize_def,
    Nat.sub_sub, Nat.sub_sub, ← add_assoc,
    show N / Nat.gcd p N + N / Nat.gcd p N * i = N / Nat.gcd p N * (i + 1) by ring, ← Nat.sub_sub]

/-- Bottom-partition parts after `k` iterated gauging steps (`main.tex` L2205--2215). -/
def iterGaugingBotParts (p N : ℕ) (Y : Nat.Partition N) (k : ℕ) : Multiset ℕ :=
  (Y.parts.filter (k * (p / Nat.gcd p N) < ·)).map (· - k * (p / Nat.gcd p N)) +
    Multiset.replicate (boxesUpToCol Y (k * (p / Nat.gcd p N)) - k * (N / Nat.gcd p N)) 1
theorem iterGaugingBotParts_def (p N : ℕ) (Y : Nat.Partition N) (k : ℕ) :
    iterGaugingBotParts p N Y k =
      (Y.parts.filter (k * (p / Nat.gcd p N) < ·)).map (· - k * (p / Nat.gcd p N)) +
        Multiset.replicate (boxesUpToCol Y (k * (p / Nat.gcd p N)) - k * (N / Nat.gcd p N)) 1 := by
  rfl

/-- Step `k = 1` of `iterGaugingBotParts` matches `(gaugingBotPartition p N Y hY).parts`. -/
theorem iterGaugingBotParts_one {p N : ℕ} (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p) :
    iterGaugingBotParts p N Y 1 = (gaugingBotPartition p N Y hY).parts := by
  rw [iterGaugingBotParts_def, one_mul, one_mul, gaugingBotPartition_parts, yTildeNegParts_def,
    rGauge_def]

/-- Iterating `gaugingBotPartition` shifts `iterGaugingBotParts` from step `k` to `k + 1`. -/
theorem iterGaugingBotParts_succ_gaugingBot {p N k : ℕ} (hp : 0 < p) (hm : 2 ≤ Nat.gcd p N)
    (hk : 1 ≤ k) (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p) :
    iterGaugingBotParts ((Nat.gcd p N - 1) * (p / Nat.gcd p N)) (gaugingBotSize p N)
        (gaugingBotPartition p N Y hY) k = iterGaugingBotParts p N Y (k + 1) := by
  have hm1 : 0 < Nat.gcd p N - 1 := by omega
  have hgcd := gcd_gaugingBot (N := N) hp
  have hp_div : ((Nat.gcd p N - 1) * (p / Nat.gcd p N)) /
      Nat.gcd ((Nat.gcd p N - 1) * (p / Nat.gcd p N)) (gaugingBotSize p N) = p / Nat.gcd p N := by
    rw [hgcd, Nat.mul_div_cancel_left _ hm1]
  have hN_div : gaugingBotSize p N /
      Nat.gcd ((Nat.gcd p N - 1) * (p / Nat.gcd p N)) (gaugingBotSize p N) = N / Nat.gcd p N := by
    rw [hgcd, gaugingBotSize_eq_mul, Nat.mul_div_cancel_left _ hm1]
  have hq := div_gcd_pos_left hp N
  have hbox := boxesUpToCol_gaugingBot Y hY (Nat.mul_pos hk hq)
  rw [show p / Nat.gcd p N + k * (p / Nat.gcd p N) = (k + 1) * (p / Nat.gcd p N) by
    rw [Nat.add_one_mul, add_comm]] at hbox
  have hrep0 : ((Multiset.replicate (rGauge p N Y) 1).filter (k * (p / Nat.gcd p N) < ·)) = 0 :=
    Multiset.filter_eq_nil.mpr fun x hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; nlinarith
  rw [iterGaugingBotParts_def, iterGaugingBotParts_def, hp_div, hN_div, gaugingBotPartition_parts,
    Multiset.filter_add, hrep0, add_zero, yTildeNegParts_def, Multiset.filter_map,
    Multiset.map_map, Multiset.filter_filter, Multiset.filter_congr fun a _ ↦ show
      (((fun x ↦ k * (p / Nat.gcd p N) < x) ∘ (· - p / Nat.gcd p N)) a ∧ p / Nat.gcd p N < a) ↔
        (k + 1) * (p / Nat.gcd p N) < a by simp only [Function.comp_def, Nat.add_one_mul]; omega]
  congr 1
  · exact Multiset.map_congr rfl fun a _ ↦ by simp only [Function.comp_def, Nat.add_one_mul]; omega
  · congr 1; rw [hbox, Nat.add_one_mul]; omega

/-- After `m - 1` steps (`0 < p`, `0 < N`), the remaining terminal parameters
`((p / m), (N / m))` are coprime (`gcd = 1`, no remaining EMDs). -/
theorem gcd_iter_terminal {p N : ℕ} (hp : 0 < p) :
    Nat.gcd (p / Nat.gcd p N) (N / Nat.gcd p N) = 1 :=
  (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left N hp)).gcd_eq_one

/-- **Non-coprime un-Higgsability reduction** (`main.tex` L2199--2217): if `p < N` and `Y` has a
part `y > p`, then after `m - 1` gauging steps the final coprime theory `D_q(sl_{N/m}, Y')`
contains a part `y - (m - 1) * q > q`, violating dominance by `associatedVarietyPartition`. -/
theorem not_dominates_of_part_gt_p_via_gauging {p N : ℕ} (hp : 0 < p) (hN : 0 < N)
    (Y : Nat.Partition N) {y : ℕ} (hy : y ∈ Y.parts) (hyp : p < y)
    (Y' : Nat.Partition (N / Nat.gcd p N))
    (hY' : Y'.parts = iterGaugingBotParts p N Y (Nat.gcd p N - 1)) :
    ¬ (associatedVarietyPartition (p / Nat.gcd p N) (N / Nat.gcd p N)
        (div_gcd_pos_left hp N)
        (Nat.pos_of_ne_zero fun h0 ↦ by
          have := Nat.mul_div_cancel' (Nat.gcd_dvd_right p N); rw [h0, mul_zero] at this; omega)
      ).Dominates Y' := by
  have hm := Nat.gcd_pos_of_pos_left N hp
  have hmq : (Nat.gcd p N - 1) * (p / Nat.gcd p N) + p / Nat.gcd p N = p := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hm, Nat.mul_div_cancel' (Nat.gcd_dvd_left p N)]
  have hlt_y : (Nat.gcd p N - 1) * (p / Nat.gcd p N) < y :=
    lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) hmq.le) hyp
  have hmem : y - (Nat.gcd p N - 1) * (p / Nat.gcd p N) ∈ Y'.parts := by
    rw [hY', iterGaugingBotParts_def]; refine Multiset.mem_add.mpr (Or.inl ?_)
    exact Multiset.mem_map.mpr ⟨y, Multiset.mem_filter.mpr ⟨hy, hlt_y⟩, rfl⟩
  intro hdom
  have hle := part_le_q_of_associatedVariety_dominates (div_gcd_pos_left hp N) _ hdom hmem
  omega

end IteratedAlgorithm

end Papers.arxiv_2311_12123
