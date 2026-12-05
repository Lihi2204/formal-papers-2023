module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Fiedler, Christian Weiß, "Weak
   Poissonian box correlations of higher order", arXiv:2312.11105 (v1),
   https://arxiv.org/abs/2312.11105. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11105.EquivCorr

import Papers.arxiv_2312_11105.IntegralChar
import PaperLib.NumberTheory.Equidistribution.Discrepancy

/-!
# Equidistribution from Higher-Order Poissonian Box Correlations

Proof that $(k, 1)$-Poissonian box correlations for any $k \ge 2$ imply uniform distribution
modulo $1$ (`Real.IsEquidistributedModOne`), together with the resulting equidistribution theorems
for $(k, 1)$-Poissonian correlations and classical Poissonian pair correlations and explicit
interval-counting limit corollaries on $[a, b)$ and $[a, b]$ from Fiedler and Weiß, *"Weak
Poissonian box correlations of higher order"* (`arXiv:2312.11105v1`), formalized under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.11105».boxCorr_fract`,
  `Papers.«arxiv-2312.11105».hasPoissonianBoxCorr_fract_iff`: invariance of `boxCorr` and
  `HasPoissonianBoxCorr` under reduction modulo $1$.
* `Papers.«arxiv-2312.11105».isEquidistributedModOne_of_hasPoissonianBoxCorr`: every sequence with
  $(k, 1)$-Poissonian box correlations for some $k \ge 2$ is equidistributed modulo $1$.
* `Papers.«arxiv-2312.11105».isEquidistributedModOne_of_hasPoissonianCorr`: every sequence with
  $(k, 1)$-Poissonian correlations for some $k \ge 2$ is equidistributed modulo $1$.
* `Papers.«arxiv-2312.11105».isEquidistributedModOne_of_hasPoissonianPairCorr`: every sequence
  with Poissonian pair correlations is equidistributed modulo $1$.
* `Papers.«arxiv-2312.11105».tendsto_card_Ico_div_of_hasPoissonianBoxCorr`,
  `Papers.«arxiv-2312.11105».tendsto_card_Icc_div_of_hasPoissonianBoxCorr`,
  `Papers.«arxiv-2312.11105».tendsto_card_Ico_div_of_hasPoissonianCorr`,
  `Papers.«arxiv-2312.11105».tendsto_card_Icc_div_of_hasPoissonianCorr`,
  `Papers.«arxiv-2312.11105».tendsto_card_Ico_div_of_hasPoissonianPairCorr`,
  `Papers.«arxiv-2312.11105».tendsto_card_Icc_div_of_hasPoissonianPairCorr`: explicit
  `Finset.Icc 1 N` interval-counting limit corollaries on $[a, b)$ and $[a, b]$
  ($0 \le a < b \le 1$) for sequences in $[0, 1)$.

## Source correspondence

* `main.tex` (`arXiv:2312.11105v1`, Section 1):
  - `\label{thm:ALP:GL}` (lines 89–96): `isEquidistributedModOne_of_hasPoissonianPairCorr`,
    `tendsto_card_Ico_div_of_hasPoissonianPairCorr`,
    `tendsto_card_Icc_div_of_hasPoissonianPairCorr`.
  - Lines 103–105 (Hauke–Zafeiropoulos $k$-correlation equidistribution theorem and strengthening
    to $(k, 1)$-Poissonian box correlations):
    `isEquidistributedModOne_of_hasPoissonianBoxCorr`,
    `isEquidistributedModOne_of_hasPoissonianCorr`,
    `tendsto_card_Ico_div_of_hasPoissonianBoxCorr`,
    `tendsto_card_Icc_div_of_hasPoissonianBoxCorr`,
    `tendsto_card_Ico_div_of_hasPoissonianCorr`,
    `tendsto_card_Icc_div_of_hasPoissonianCorr`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2312_11105

/-! ### 1. Reduction Modulo `1` and Second-Moment Control via Falling Factorials -/

/-- `boxCorr` is invariant under replacing `x n` by `Int.fract (x n)`. -/
@[simp]
theorem boxCorr_fract (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (s : Fin (k - 1) → ℝ) (N : ℕ) :
    boxCorr (fun n ↦ Int.fract (x n)) k β s N = boxCorr x k β s N := by
  rw [boxCorr_def, boxCorr_def]
  split_ifs with hk
  · rfl
  · congr 3
    refine @Finset.filter_congr _ _ _ (fun _ ↦ Classical.propDecidable _)
      (fun _ ↦ Classical.propDecidable _) _ fun i _ ↦ forall_congr' fun l ↦ ?_
    rw [Int.fract, Int.fract,
      show x (i ⟨l.val, by omega⟩) - (⌊x (i ⟨l.val, by omega⟩)⌋ : ℝ) -
          (x (i ⟨k - 1, by omega⟩) - (⌊x (i ⟨k - 1, by omega⟩)⌋ : ℝ)) =
        (x (i ⟨l.val, by omega⟩) - x (i ⟨k - 1, by omega⟩)) -
          ((⌊x (i ⟨l.val, by omega⟩)⌋ - ⌊x (i ⟨k - 1, by omega⟩)⌋ : ℤ) : ℝ) by
        push_cast; ring,
      Real.distInt_sub_intCast]

/-- `HasPoissonianBoxCorr` is invariant under replacing `x n` by `Int.fract (x n)`. -/
@[simp]
theorem hasPoissonianBoxCorr_fract_iff (x : ℕ → ℝ) (k : ℕ) (β : ℝ) :
    HasPoissonianBoxCorr (fun n ↦ Int.fract (x n)) k β ↔ HasPoissonianBoxCorr x k β := by
  simp only [hasPoissonianBoxCorr_def, boxCorr_fract]

private lemma sub_pow_le_descFactorial_nat :
    ∀ (m c : ℕ), m - 1 ≤ c → (c - (m - 1)) ^ m ≤ c.descFactorial m
  | 0, _, _ => by simp
  | 1, _, _ => by simp
  | m + 2, c, hmc => by
    have hm : m ≤ c := by omega
    have ih := sub_pow_le_descFactorial_nat (m + 1) c hm
    have hle : (c - (m + 1)) ^ (m + 1) ≤ c.descFactorial (m + 1) :=
      (Nat.pow_le_pow_left (by omega : c - (m + 1) ≤ c - m) (m + 1)).trans ih
    rw [pow_succ', Nat.descFactorial_succ]
    exact Nat.mul_le_mul_left (c - (m + 1)) hle

private lemma max_zero_sub_pow_le_descFactorial (c : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    max 0 ((c : ℝ) - ((m - 1 : ℕ) : ℝ)) ^ m ≤ (c.descFactorial m : ℝ) := by
  rcases lt_or_ge c (m - 1) with hlt | hge
  · have hneg : (c : ℝ) - ((m - 1 : ℕ) : ℝ) ≤ 0 := by
      have : (c : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hlt.le
      linarith
    rw [max_eq_left hneg, zero_pow (by omega : m ≠ 0)]
    positivity
  · have hnonneg : 0 ≤ (c : ℝ) - ((m - 1 : ℕ) : ℝ) := by
      have : ((m - 1 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hge
      linarith
    rw [max_eq_right hnonneg, ← Nat.cast_sub hge]
    exact_mod_cast sub_pow_le_descFactorial_nat m c hge

private lemma max_zero_boxCorr_two_sub_pow_le (y : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) (u : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    max 0 (boxCorr y 2 1 (fun _ ↦ u) N - ((m - 1 : ℕ) : ℝ)) ^ m ≤
      boxCorr y (m + 1) 1 (fun _ ↦ u) N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let c (a : ℕ) : ℕ :=
    (@Finset.filter ℕ (fun b ↦ Real.distInt (y b - y a) ≤ u / (N : ℝ))
      (fun _ ↦ Classical.propDecidable _) ((Finset.Icc 1 N).erase a)).card
  let p (a : ℕ) : ℝ := max 0 ((c a : ℝ) - ((m - 1 : ℕ) : ℝ))
  have hc1 : boxCorr y 2 1 (fun _ ↦ u) N =
      ∑ a ∈ Finset.Icc 1 N, (N : ℝ)⁻¹ * (c a : ℝ) := by
    have h := rpow_mul_boxCorr_const_eq_sum_descFactorial y 1 1 u hN
    have hexp : ((1 + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) * (1 : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one] at h
    have h' : (N : ℝ) * boxCorr y 2 1 (fun _ ↦ u) N = ∑ a ∈ Finset.Icc 1 N, (c a : ℝ) := by
      simpa [c, Real.rpow_one, Nat.descFactorial_one] using h
    rw [← Finset.mul_sum, ← h', inv_mul_cancel_left₀ hNpos.ne']
  have hcm : boxCorr y (m + 1) 1 (fun _ ↦ u) N =
      ∑ a ∈ Finset.Icc 1 N, (N : ℝ)⁻¹ * ((c a).descFactorial m : ℝ) := by
    have h := rpow_mul_boxCorr_const_eq_sum_descFactorial y m 1 u hN
    have hexp : ((m + 1 : ℕ) : ℝ) - (m : ℝ) * (1 : ℝ) = 1 := by push_cast; ring
    rw [hexp, Real.rpow_one] at h
    have h' : (N : ℝ) * boxCorr y (m + 1) 1 (fun _ ↦ u) N =
        ∑ a ∈ Finset.Icc 1 N, ((c a).descFactorial m : ℝ) := by
      simpa [c, Real.rpow_one] using h
    rw [← Finset.mul_sum, ← h', inv_mul_cancel_left₀ hNpos.ne']
  have hw_sum : ∑ _ ∈ Finset.Icc 1 N, (N : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul,
      mul_inv_cancel₀ hNpos.ne']
  have hjensen := (convexOn_pow m).map_sum_le (t := Finset.Icc 1 N)
    (w := fun _ ↦ (N : ℝ)⁻¹) (p := p) (fun _ _ ↦ by positivity) hw_sum
    (fun a _ ↦ le_max_left 0 _)
  simp only [smul_eq_mul] at hjensen
  have hmean_le : max 0 (boxCorr y 2 1 (fun _ ↦ u) N - ((m - 1 : ℕ) : ℝ)) ≤
      ∑ a ∈ Finset.Icc 1 N, (N : ℝ)⁻¹ * p a := by
    refine max_le (Finset.sum_nonneg fun a _ ↦ mul_nonneg (by positivity) (le_max_left 0 _)) ?_
    have hsub : boxCorr y 2 1 (fun _ ↦ u) N - ((m - 1 : ℕ) : ℝ) =
        ∑ a ∈ Finset.Icc 1 N, (N : ℝ)⁻¹ * ((c a : ℝ) - ((m - 1 : ℕ) : ℝ)) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← hc1, ← Finset.sum_mul, hw_sum, one_mul]
    rw [hsub]
    exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (le_max_right 0 _) (by positivity)
  calc max 0 (boxCorr y 2 1 (fun _ ↦ u) N - ((m - 1 : ℕ) : ℝ)) ^ m
      ≤ (∑ a ∈ Finset.Icc 1 N, (N : ℝ)⁻¹ * p a) ^ m :=
        pow_le_pow_left₀ (le_max_left 0 _) hmean_le m
    _ ≤ ∑ a ∈ Finset.Icc 1 N, (N : ℝ)⁻¹ * p a ^ m := hjensen
    _ ≤ ∑ a ∈ Finset.Icc 1 N, (N : ℝ)⁻¹ * ((c a).descFactorial m : ℝ) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (max_zero_sub_pow_le_descFactorial (c a) hm) (by positivity)
    _ = boxCorr y (m + 1) 1 (fun _ ↦ u) N := hcm.symm

private lemma eventually_boxCorr_two_le (y : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m)
    (hy : HasPoissonianBoxCorr y (m + 1) 1) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ N : ℕ in Filter.atTop, boxCorr y 2 1 (fun _ ↦ u) N ≤ 2 * u + (m : ℝ) := by
  have htend := hy (fun _ ↦ u) (fun _ ↦ hu)
  have hprod : (∏ _ : Fin (m + 1 - 1), 2 * u) = (2 * u) ^ m := by simp
  rw [hprod] at htend
  have hpow_lt : (2 * u) ^ m < (2 * u + 1) ^ m :=
    pow_lt_pow_left₀ (lt_add_one (2 * u)) (by positivity) (by omega)
  filter_upwards [Filter.eventually_ge_atTop 1, htend.eventually (Iio_mem_nhds hpow_lt)]
    with N hN1 hlt
  have hpow_le := (max_zero_boxCorr_two_sub_pow_le y hm u hN1).trans_lt hlt
  have hmax_lt : max 0 (boxCorr y 2 1 (fun _ ↦ u) N - ((m - 1 : ℕ) : ℝ)) < 2 * u + 1 := by
    by_contra hnot
    push Not at hnot
    exact not_le_of_gt hpow_le (pow_le_pow_left₀ (by positivity) hnot m)
  have hsub_lt : boxCorr y 2 1 (fun _ ↦ u) N - ((m - 1 : ℕ) : ℝ) < 2 * u + 1 :=
    (le_max_right 0 _).trans_lt hmax_lt
  have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
  linarith

private lemma two_mul_sum_range_succ_real (M : ℕ) :
    (2 : ℝ) * ∑ j ∈ Finset.range M, ((j : ℝ) + 1) = (M : ℝ) * ((M : ℝ) + 1) := by
  induction M with
  | zero => simp
  | succ M ih => push_cast [Finset.sum_range_succ]; linarith

private lemma eventually_integral_boxCorr_two_le (y : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m)
    (hy : HasPoissonianBoxCorr y (m + 1) 1) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∫ σ in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc 0 s), boxCorr y 2 1 σ N ≤
        s ^ 2 + ((m : ℝ) + 1) * s := by
  let M : ℕ := Nat.ceil s + 1
  have hM1 : 1 ≤ M := Nat.le_add_left 1 _
  have hMR_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hs_le_M : s ≤ (M : ℝ) := (Nat.le_ceil s).trans (by exact_mod_cast Nat.le_succ _)
  let u (j : ℕ) : ℝ := ((j : ℝ) + 1) * s / (M : ℝ)
  have hu_pos (j : ℕ) : 0 < u j := div_pos (mul_pos (by positivity) hs) hMR_pos
  have hev_all : ∀ᶠ N : ℕ in Filter.atTop, ∀ j ∈ Finset.range M,
      boxCorr y 2 1 (fun _ ↦ u j) N ≤ 2 * u j + (m : ℝ) :=
    (Filter.eventually_all_finset (Finset.range M)).mpr fun j _ ↦
      eventually_boxCorr_two_le y hm hy (hu_pos j)
  filter_upwards [hev_all] with N hN
  let C (j : ℕ) : Set (Fin 1 → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.Ico ((j : ℝ) * s / (M : ℝ)) (((j : ℝ) + 1) * s / (M : ℝ))
  have hC_meas (j : ℕ) : MeasurableSet (C j) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hC_fin (j : ℕ) : volume (C j) < ⊤ := by
    refine (measure_mono (Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self)).trans_lt ?_
    rw [Set.pi_univ_Icc, Real.volume_Icc_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  have hC_vol (j : ℕ) : volume.real (C j) = s / (M : ℝ) := by
    dsimp [C]
    rw [measureReal_def, MeasureTheory.volume_pi, Measure.pi_pi, ENNReal.toReal_prod,
      Fin.prod_univ_one, Real.volume_Ico, ENNReal.toReal_ofReal]
    · ring
    · exact sub_nonneg.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hs.le) hMR_pos.le)
  have hC_disj : Set.Pairwise (Finset.range M : Set ℕ) (fun j₁ j₂ ↦ Disjoint (C j₁) (C j₂)) := by
    intro j₁ _ j₂ _ hne; rw [Set.disjoint_left]; intro σ h1 h2; apply hne
    have h10 := h1 0 (Set.mem_univ 0); have h20 := h2 0 (Set.mem_univ 0)
    rw [Set.mem_Ico] at h10 h20
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((j₁ : ℝ) + 1) ≤ (j₂ : ℝ) := by exact_mod_cast hlt
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hs.le) hMR_pos.le
      linarith [h10.2, h20.1]
    · have hle : ((j₂ : ℝ) + 1) ≤ (j₁ : ℝ) := by exact_mod_cast hgt
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hs.le) hMR_pos.le
      linarith [h20.2, h10.1]
  have hC_union : (⋃ j ∈ Finset.range M, C j) =
      Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ico (0 : ℝ) s) := by
    ext σ; dsimp [C]
    simp only [Finset.mem_range, Set.mem_iUnion, Set.mem_pi, Set.mem_univ, Set.mem_Ico,
      forall_true_left]
    refine ⟨fun ⟨j, hj, hσ⟩ l ↦ ⟨?_, (hσ l).2.trans_le ?_⟩, fun hσ ↦ ?_⟩
    · exact (div_nonneg (mul_nonneg (Nat.cast_nonneg j) hs.le) hMR_pos.le).trans (hσ l).1
    · have hjM : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hj
      calc ((j : ℝ) + 1) * s / (M : ℝ) ≤ (M : ℝ) * s / (M : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hjM hs.le) hMR_pos.le
        _ = s := by field_simp [hMR_pos.ne']
    · have h0 := hσ 0
      have hdiv0 : 0 ≤ (M : ℝ) * σ 0 / s := div_nonneg (mul_nonneg hMR_pos.le h0.1) hs.le
      have hdivM : (M : ℝ) * σ 0 / s < (M : ℝ) :=
        (div_lt_iff₀ hs).mpr (mul_lt_mul_of_pos_left h0.2 hMR_pos)
      refine ⟨Nat.floor ((M : ℝ) * σ 0 / s), ?_, fun l ↦ ?_⟩
      · rw [← @Nat.cast_lt ℝ]; exact (Nat.floor_le hdiv0).trans_lt hdivM
      · have hl : l = 0 := Subsingleton.elim l 0; subst hl
        have hfl1 := Nat.floor_le hdiv0
        have hfl2 := Nat.lt_floor_add_one ((M : ℝ) * σ 0 / s)
        rw [le_div_iff₀ hs] at hfl1; rw [div_lt_iff₀ hs] at hfl2
        exact ⟨(div_le_iff₀ hMR_pos).mpr (by linarith), (lt_div_iff₀ hMR_pos).mpr (by linarith)⟩
  have hae : (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) s) =ᵐ[volume]
      (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ico (0 : ℝ) s) := by
    rw [MeasureTheory.volume_pi]; exact MeasureTheory.Measure.pi_Ico_ae_eq_pi_Icc.symm
  rw [setIntegral_congr_set hae, ← hC_union,
    integral_biUnion_finset (Finset.range M) (fun j _ ↦ hC_meas j) hC_disj
      (fun j _ ↦ (integrableOn_boxCorr_pi_Icc y 2 1 _ _ N).mono_set
        (Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self))]
  calc ∑ j ∈ Finset.range M, ∫ σ in C j, boxCorr y 2 1 σ N
      ≤ ∑ j ∈ Finset.range M, (s / (M : ℝ)) * boxCorr y 2 1 (fun _ ↦ u j) N := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hint_j := (integrableOn_boxCorr_pi_Icc y 2 1 (fun _ ↦ (j : ℝ) * s / (M : ℝ))
          (fun _ ↦ u j) N).mono_set (Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self)
        calc ∫ σ in C j, boxCorr y 2 1 σ N
            ≤ ∫ _ in C j, boxCorr y 2 1 (fun _ ↦ u j) N :=
              setIntegral_mono_on hint_j (integrableOn_const (hC_fin j).ne) (hC_meas j)
                fun σ hσ ↦ boxCorr_mono y 2 1 (fun l ↦ (hσ l (Set.mem_univ l)).2.le) N
          _ = (s / (M : ℝ)) * boxCorr y 2 1 (fun _ ↦ u j) N := by
              rw [setIntegral_const, smul_eq_mul, hC_vol j]
    _ ≤ ∑ j ∈ Finset.range M, (s / (M : ℝ)) * (2 * u j + (m : ℝ)) :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hN j hj) (by positivity)
    _ = s ^ 2 + s ^ 2 / (M : ℝ) + (m : ℝ) * s := by
        dsimp [u]
        have hsum_eq : ∑ j ∈ Finset.range M,
            (s / (M : ℝ)) * (2 * (((j : ℝ) + 1) * s / (M : ℝ)) + (m : ℝ)) =
            (s ^ 2 / (M : ℝ) ^ 2) * ((2 : ℝ) * ∑ j ∈ Finset.range M, ((j : ℝ) + 1)) +
              ∑ _ ∈ Finset.range M, (s / (M : ℝ)) * (m : ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum_eq, two_mul_sum_range_succ_real M, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        field_simp [hMR_pos.ne']
    _ ≤ s ^ 2 + ((m : ℝ) + 1) * s := by
        have hdiv : s ^ 2 / (M : ℝ) ≤ s := by
          rw [div_le_iff₀ hMR_pos, sq]
          exact mul_le_mul_of_nonneg_left hs_le_M hs.le
        linarith

/-! ### 2. Circle-Ball Window Density and Equidistribution Proof -/

private noncomputable def windowSum (y : ℕ → ℝ) (s : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 N, (circleBall (y i) (s / (2 * (N : ℝ)))).indicator (1 : ℝ → ℝ) t

private lemma integrableOn_windowSum (y : ℕ → ℝ) (s : ℝ) (N : ℕ) (A : Set ℝ)
    (hA_fin : volume A < ⊤) : IntegrableOn (windowSum y s N) A := by
  refine IntegrableOn.of_bound hA_fin
    (Finset.measurable_sum _ fun i _ ↦
      measurable_const.indicator (measurableSet_circleBall _ _)).aestronglyMeasurable
    N (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs]
  dsimp only [windowSum]
  have hnonneg : 0 ≤ ∑ i ∈ Finset.Icc 1 N,
      (circleBall (y i) (s / (2 * (N : ℝ)))).indicator (1 : ℝ → ℝ) t :=
    Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  rw [abs_of_nonneg hnonneg]
  calc ∑ i ∈ Finset.Icc 1 N, (circleBall (y i) (s / (2 * (N : ℝ)))).indicator (1 : ℝ → ℝ) t
      ≤ ∑ _ ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        by_cases h : t ∈ circleBall (y i) (s / (2 * (N : ℝ))) <;> simp [h]
    _ = N := by simp

private lemma integrableOn_windowSum_sq (y : ℕ → ℝ) (s : ℝ) (N : ℕ) (A : Set ℝ)
    (hA_fin : volume A < ⊤) : IntegrableOn (fun t ↦ windowSum y s N t ^ 2) A := by
  refine IntegrableOn.of_bound hA_fin
    ((Finset.measurable_sum _ fun i _ ↦
      measurable_const.indicator (measurableSet_circleBall _ _)).pow_const 2).aestronglyMeasurable
    ((N : ℝ) ^ 2) (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs]
  dsimp only [windowSum]
  have hnonneg : 0 ≤ ∑ i ∈ Finset.Icc 1 N,
      (circleBall (y i) (s / (2 * (N : ℝ)))).indicator (1 : ℝ → ℝ) t :=
    Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hle : ∑ i ∈ Finset.Icc 1 N,
      (circleBall (y i) (s / (2 * (N : ℝ)))).indicator (1 : ℝ → ℝ) t ≤ N := calc
    _ ≤ ∑ _ ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
      by_cases h : t ∈ circleBall (y i) (s / (2 * (N : ℝ))) <;> simp [h]
    _ = N := by simp
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ hnonneg hle 2

private lemma setIntegral_Ico_windowSum (y : ℕ → ℝ) {s : ℝ} (hs : 0 ≤ s) {N : ℕ} (hN : 1 ≤ N)
    (hsmall : s / (N : ℝ) < 1) :
    ∫ t in Set.Ico (0 : ℝ) 1, windowSum y s N t = s := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr0 : 0 ≤ s / (2 * (N : ℝ)) := div_nonneg hs (by positivity)
  have hr : s / (2 * (N : ℝ)) < 1 / 2 := by
    have : s / (2 * (N : ℝ)) = (s / (N : ℝ)) / 2 := by ring
    linarith
  have hfin : volume (Set.Ico (0 : ℝ) 1) < ⊤ := by rw [Real.volume_Ico]; simp
  have hint (i : ℕ) :
      Integrable ((circleBall (y i) (s / (2 * (N : ℝ)))).indicator (1 : ℝ → ℝ))
        (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    (integrableOn_const hfin.ne).indicator (measurableSet_circleBall _ _)
  dsimp only [windowSum]
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  simp_rw [setIntegral_Ico_indicator_circleBall_one _ hr0 hr]
  rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul]
  field_simp [hNpos.ne']

private lemma setIntegral_Ico_windowSum_sq_eq (y : ℕ → ℝ) {s : ℝ} (hs : 0 ≤ s)
    {N : ℕ} (hN : 1 ≤ N) (hsmall : s / (N : ℝ) < 1 / 2) :
    ∫ t in Set.Ico (0 : ℝ) 1, windowSum y s N t ^ 2 =
      (∫ σ in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc 0 s), boxCorr y 2 1 σ N) + s := by
  have hG_eq (u : ℝ) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
      boxDensityG y 2 1 (fun _ ↦ s) (fun _ ↦ u) N = windowSum y s N u := by
    rw [boxDensityG_def]
    have hexp : ((2 - 1 : ℕ) : ℝ) - ((2 - 1 : ℕ) : ℝ) * (1 : ℝ) = 0 := by norm_num
    rw [hexp, Real.rpow_zero, div_one, Real.rpow_one]
    have hcard : (@Finset.filter (Fin 1 → ℕ)
        (fun i ↦ ∀ l : Fin 1, Real.distInt (y (i l) - u) ≤ s / (2 * (N : ℝ)))
        (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset 1 N)).card =
      (@Finset.filter ℕ (fun a ↦ Real.distInt (y a - u) ≤ s / (2 * (N : ℝ)))
        (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N)).card := by
      refine Finset.card_bij (fun i _ ↦ i 0) ?_ ?_ ?_
      · intro i hi
        have hi' := (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ i).mp hi
        exact (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ (i 0)).mpr
          ⟨Finset.mem_Icc.mpr ((mem_distinctTupleFinset.mp hi'.1).1 0), hi'.2 0⟩
      · intro i₁ _ i₂ _ h; ext l; fin_cases l; exact h
      · intro a ha
        have ha' := (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ a).mp ha
        refine ⟨fun _ ↦ a, (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mpr
          ⟨mem_distinctTupleFinset.mpr ⟨fun _ ↦ Finset.mem_Icc.mp ha'.1,
            fun r₁ r₂ _ ↦ Subsingleton.elim r₁ r₂⟩, fun _ ↦ ha'.2⟩, rfl⟩
    rw [hcard]; dsimp [windowSum]
    let F := @Finset.filter ℕ (fun a ↦ Real.distInt (y a - u) ≤ s / (2 * (N : ℝ)))
      (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N)
    change (F.card : ℝ) = _
    calc (F.card : ℝ) = ∑ _ ∈ F, (1 : ℝ) := by simp
      _ = ∑ a ∈ F, (circleBall (y a) (s / (2 * (N : ℝ)))).indicator (1 : ℝ → ℝ) u :=
          Finset.sum_congr rfl fun a ha ↦ (Set.indicator_of_mem (mem_circleBall_iff.mpr
            ⟨hu.1, hu.2,
              ((@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ a).mp ha).2⟩)
            (1 : ℝ → ℝ)).symm
      _ = ∑ a ∈ Finset.Icc 1 N, _ :=
          Finset.sum_subset (@Finset.filter_subset _ _ (fun _ ↦ Classical.propDecidable _) _)
            fun a ha hnot ↦ Set.indicator_of_notMem (fun hm ↦ hnot
              ((@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ a).mpr
                ⟨ha, (mem_circleBall_iff.mp hm).2.2⟩)) (1 : ℝ → ℝ)
  have hH_eq (u : ℝ) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
      boxDensityH y 2 1 (fun _ ↦ s) (fun _ ↦ u) N = windowSum y s N u := by
    rw [boxDensityH_def]
    have hexp : (1 : ℝ) - ((2 - 1 : ℕ) : ℝ) * (1 : ℝ) = 0 := by norm_num
    rw [hexp, Real.rpow_zero, div_one, Real.rpow_one]
    have hiff (a : ℕ) : (∀ _ : Fin 1, Real.distInt (y a - u) ≤ s / (2 * (N : ℝ))) ↔
        Real.distInt (y a - u) ≤ s / (2 * (N : ℝ)) :=
      ⟨fun h ↦ h 0, fun h _ ↦ h⟩
    dsimp [windowSum]
    let F := @Finset.filter ℕ (fun a ↦ ∀ _ : Fin 1, Real.distInt (y a - u) ≤ s / (2 * (N : ℝ)))
      (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N)
    change (F.card : ℝ) = _
    calc (F.card : ℝ) = ∑ _ ∈ F, (1 : ℝ) := by simp
      _ = ∑ a ∈ F, (circleBall (y a) (s / (2 * (N : ℝ)))).indicator (1 : ℝ → ℝ) u :=
          Finset.sum_congr rfl fun a ha ↦ (Set.indicator_of_mem (mem_circleBall_iff.mpr
            ⟨hu.1, hu.2, (hiff a).mp
              ((@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ a).mp ha).2⟩)
            (1 : ℝ → ℝ)).symm
      _ = ∑ a ∈ Finset.Icc 1 N, _ :=
          Finset.sum_subset (@Finset.filter_subset _ _ (fun _ ↦ Classical.propDecidable _) _)
            fun a ha hnot ↦ Set.indicator_of_notMem (fun hm ↦ hnot
              ((@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ a).mpr
                ⟨ha, (hiff a).mpr (mem_circleBall_iff.mp hm).2.2⟩)) (1 : ℝ → ℝ)
  have h1D_to_pi :
      ∫ u in Set.Ico (0 : ℝ) 1, windowSum y s N u ^ 2 =
        ∫ t in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ico (0 : ℝ) 1),
          boxDensityG y 2 1 (fun _ ↦ s) t N * boxDensityH y 2 1 (fun _ ↦ s) t N := by
    have hprod_int :
        ∫ t in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ico (0 : ℝ) 1),
            (∏ l : Fin 1, windowSum y s N (t l) ^ 2) =
          ∫ u in Set.Ico (0 : ℝ) 1, windowSum y s N u ^ 2 := by
      rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi,
        integral_fintype_prod_eq_prod (f := fun _ u ↦ windowSum y s N u ^ 2), Fin.prod_univ_one]
    rw [← hprod_int]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico) fun t ht ↦ ?_
    have ht_eq : t = fun _ : Fin 1 ↦ t 0 := by ext l; fin_cases l; rfl
    rw [Fin.prod_univ_one]
    conv_rhs => rw [ht_eq]
    rw [hG_eq (t 0) (ht 0 (Set.mem_univ 0)), hH_eq (t 0) (ht 0 (Set.mem_univ 0)), sq]
  rw [h1D_to_pi, ← setIntegral_boxDensityG_mul_boxDensityH_pi_Icc_eq_Ico y 2 1 (fun _ ↦ s) N]
  have h := setIntegral_boxDensityG_mul_boxDensityH_two y 1 (s := fun _ ↦ s) (fun _ ↦ hs) hN
    (fun _ ↦ by simpa [Real.rpow_one] using hsmall)
  rw [sub_self, Real.rpow_zero, div_one] at h
  exact h

private lemma sq_setIntegral_div_le (y : ℕ → ℝ) (s : ℝ) (N : ℕ) {A : Set ℝ}
    (hA_meas : MeasurableSet A) (hA_fin : volume A < ⊤) :
    (∫ t in A, windowSum y s N t) ^ 2 / volume.real A ≤
      ∫ t in A, windowSum y s N t ^ 2 := by
  let μA : ℝ := volume.real A
  let IA : ℝ := ∫ t in A, windowSum y s N t
  let c : ℝ := IA / μA
  have hint1 : IntegrableOn (windowSum y s N) A := integrableOn_windowSum y s N A hA_fin
  have hint2 : IntegrableOn (fun t ↦ windowSum y s N t ^ 2) A :=
    integrableOn_windowSum_sq y s N A hA_fin
  have hnonneg : 0 ≤ ∫ t in A, (windowSum y s N t - c) ^ 2 :=
    setIntegral_nonneg hA_meas fun _ _ ↦ sq_nonneg _
  have hexpand : ∫ t in A, (windowSum y s N t - c) ^ 2 =
      (∫ t in A, windowSum y s N t ^ 2) - IA ^ 2 / μA := by
    have hfun : (fun t ↦ (windowSum y s N t - c) ^ 2) =
        fun t ↦ (windowSum y s N t ^ 2 - 2 * c * windowSum y s N t) + c ^ 2 := by
      ext t; ring
    have hint_diff : IntegrableOn (fun t ↦ windowSum y s N t ^ 2 - 2 * c * windowSum y s N t) A :=
      hint2.sub (hint1.const_mul (2 * c))
    have hint_c : IntegrableOn (fun _ ↦ c ^ 2) A := integrableOn_const hA_fin.ne
    rw [hfun, integral_add hint_diff hint_c, integral_sub hint2 (hint1.const_mul (2 * c)),
      integral_const_mul, setIntegral_const, smul_eq_mul]
    change (∫ t in A, windowSum y s N t ^ 2) - 2 * c * IA + μA * c ^ 2 = _
    dsimp [c]
    field_simp
    ring
  linarith

private lemma windowSum_variance_bound (y : ℕ → ℝ) {s : ℝ} (hs : 0 < s) {N : ℕ} (hN : 1 ≤ N)
    (hsmall : s / (N : ℝ) < 1) {u' v' : ℝ} (hu0 : 0 < u') (huv : u' < v') (hv1 : v' < 1) :
    ((∫ t in Set.Ico u' v', windowSum y s N t) / s - (v' - u')) ^ 2 ≤
      ((∫ t in Set.Ico (0 : ℝ) 1, windowSum y s N t ^ 2) - s ^ 2) / s ^ 2 := by
  let E : Set ℝ := Set.Ico u' v'
  let E' : Set ℝ := Set.Ico (0 : ℝ) 1 \ E
  let lam : ℝ := v' - u'
  have hlam0 : 0 < lam := sub_pos.mpr huv
  have hlam1 : lam < 1 := by dsimp [lam]; linarith
  have hE_sub : E ⊆ Set.Ico (0 : ℝ) 1 := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hE_meas : MeasurableSet E := measurableSet_Ico
  have hE'_meas : MeasurableSet E' := measurableSet_Ico.diff measurableSet_Ico
  have hI_fin : volume (Set.Ico (0 : ℝ) 1) < ⊤ := by rw [Real.volume_Ico]; simp
  have hE_fin : volume E < ⊤ := (measure_mono hE_sub).trans_lt hI_fin
  have hE'_fin : volume E' < ⊤ := (measure_mono Set.sdiff_subset).trans_lt hI_fin
  have hE_vol : volume.real E = lam := by
    dsimp [E, lam]; rw [measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal hlam0.le]
  have hunion : E ∪ E' = Set.Ico (0 : ℝ) 1 := Set.union_sdiff_cancel hE_sub
  have hdisj : Disjoint E E' := disjoint_sdiff_self_right
  have hE'_vol : volume.real E' = 1 - lam := by
    have hv := measureReal_union hdisj hE'_meas hE_fin.ne hE'_fin.ne
    rw [hunion, hE_vol, measureReal_def, Real.volume_Ico,
      ENNReal.toReal_ofReal (by norm_num), sub_zero] at hv
    linarith
  have hcs1 := sq_setIntegral_div_le y s N hE_meas hE_fin
  have hcs2 := sq_setIntegral_div_le y s N hE'_meas hE'_fin
  rw [hE_vol] at hcs1; rw [hE'_vol] at hcs2
  have hsum1 : (∫ t in E, windowSum y s N t) + (∫ t in E', windowSum y s N t) = s := by
    rw [← setIntegral_union hdisj hE'_meas (integrableOn_windowSum y s N E hE_fin)
      (integrableOn_windowSum y s N E' hE'_fin), hunion]
    exact setIntegral_Ico_windowSum y hs.le hN hsmall
  have hsum2 : (∫ t in E, windowSum y s N t ^ 2) + (∫ t in E', windowSum y s N t ^ 2) =
      ∫ t in Set.Ico (0 : ℝ) 1, windowSum y s N t ^ 2 := by
    rw [← setIntegral_union hdisj hE'_meas (integrableOn_windowSum_sq y s N E hE_fin)
      (integrableOn_windowSum_sq y s N E' hE'_fin), hunion]
  let A : ℝ := ∫ t in E, windowSum y s N t
  have hE'_int : ∫ t in E', windowSum y s N t = s - A := by dsimp [A] at hsum1 ⊢; linarith
  rw [hE'_int] at hcs2
  have hcomb : A ^ 2 / lam + (s - A) ^ 2 / (1 - lam) ≤
      ∫ t in Set.Ico (0 : ℝ) 1, windowSum y s N t ^ 2 := by
    dsimp [A] at hcs1 hcs2 ⊢; linarith [hcs1, hcs2, hsum2]
  have halg : (A - lam * s) ^ 2 / (lam * (1 - lam)) =
      A ^ 2 / lam + (s - A) ^ 2 / (1 - lam) - s ^ 2 := by
    have h1 : lam ≠ 0 := hlam0.ne'
    have h2 : 1 - lam ≠ 0 := by linarith
    field_simp [h1, h2]; ring
  have hprod_pos : 0 < lam * (1 - lam) := mul_pos hlam0 (by linarith)
  have hprod_le_one : lam * (1 - lam) ≤ 1 := by nlinarith
  have hnum_le : (A - lam * s) ^ 2 ≤
      (∫ t in Set.Ico (0 : ℝ) 1, windowSum y s N t ^ 2) - s ^ 2 := by
    have hdiv_le : (A - lam * s) ^ 2 / (lam * (1 - lam)) ≤
        (∫ t in Set.Ico (0 : ℝ) 1, windowSum y s N t ^ 2) - s ^ 2 := by linarith
    have hmul := (div_le_iff₀ hprod_pos).mp hdiv_le
    nlinarith [sq_nonneg (A - lam * s)]
  have hquot : (A / s - lam) ^ 2 = (A - lam * s) ^ 2 / s ^ 2 := by
    field_simp [hs.ne']
  rw [hquot]
  exact div_le_div_of_nonneg_right hnum_le (sq_nonneg s)

private lemma setIntegral_Ico_windowSum_le_card {y : ℕ → ℝ}
    (hy01 : ∀ n, y n ∈ Set.Ico (0 : ℝ) 1) {u v δ s : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1)
    (hδ : 0 < δ) (hs : 0 ≤ s) {N : ℕ} (hN : 1 ≤ N)
    (hr_δ : s / (2 * (N : ℝ)) < δ) (hr_half : s / (2 * (N : ℝ)) < 1 / 2) :
    ∫ t in Set.Ico (u + δ) (v - δ), windowSum y s N t ≤
      (s / (N : ℝ)) * (((Finset.Icc 1 N).filter fun i ↦ y i ∈ Set.Ico u v).card : ℝ) := by
  let E : Set ℝ := Set.Ico (u + δ) (v - δ)
  let r : ℝ := s / (2 * (N : ℝ))
  have hr0 : 0 ≤ r := div_nonneg hs (by positivity)
  have hE_fin : volume E < ⊤ := by rw [Real.volume_Ico]; simp
  have hint (i : ℕ) :
      Integrable ((circleBall (y i) (s / (2 * (N : ℝ)))).indicator (1 : ℝ → ℝ))
        (volume.restrict E) :=
    (integrableOn_const hE_fin.ne).indicator (measurableSet_circleBall _ _)
  dsimp only [windowSum]
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  have hterm (i : ℕ) :
      ∫ t in E, (circleBall (y i) r).indicator (1 : ℝ → ℝ) t ≤
        if y i ∈ Set.Ico u v then s / (N : ℝ) else 0 := by
    split_ifs with hyi
    · have hsub : E ⊆ Set.Ico (0 : ℝ) 1 := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hfinI : volume (Set.Ico (0 : ℝ) 1) < ⊤ := by rw [Real.volume_Ico]; simp
      calc ∫ t in E, (circleBall (y i) r).indicator (1 : ℝ → ℝ) t
          ≤ ∫ t in Set.Ico (0 : ℝ) 1, (circleBall (y i) r).indicator (1 : ℝ → ℝ) t :=
            setIntegral_mono_set
              ((integrableOn_const hfinI.ne).indicator (measurableSet_circleBall _ _))
              (Filter.Eventually.of_forall fun _ ↦
                Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
              (Filter.Eventually.of_forall hsub)
        _ = 2 * r := setIntegral_Ico_indicator_circleBall_one (y i) hr0 hr_half
        _ = s / (N : ℝ) := by dsimp [r]; ring
    · have hzero : EqOn ((circleBall (y i) r).indicator (1 : ℝ → ℝ)) 0 E := by
        intro t ht
        refine Set.indicator_of_notMem (fun hball ↦ hyi ?_) _
        have hd := (mem_circleBall_iff.mp hball).2.2
        have hyI := hy01 i
        rcases le_or_gt t (y i) with hle | hgt
        · have hfr : Int.fract (y i - t) = y i - t :=
            Int.fract_eq_self.mpr ⟨by linarith, by linarith [hyI.2, ht.1]⟩
          rw [Real.distInt_eq_min_fract, hfr, min_le_iff] at hd
          rcases hd with h1 | h2
          · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
          · exfalso; linarith [hyI.2, ht.1]
        · have hfr : Int.fract (t - y i) = t - y i :=
            Int.fract_eq_self.mpr ⟨by linarith, by linarith [hyI.1, ht.2]⟩
          rw [Real.distInt_sub_comm, Real.distInt_eq_min_fract, hfr, min_le_iff] at hd
          rcases hd with h1 | h2
          · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
          · exfalso; linarith [hyI.1, ht.2]
      rw [setIntegral_congr_fun measurableSet_Ico hzero, Pi.zero_def, integral_zero]
  calc ∑ i ∈ Finset.Icc 1 N, ∫ t in E, (circleBall (y i) r).indicator (1 : ℝ → ℝ) t
      ≤ ∑ i ∈ Finset.Icc 1 N, (if y i ∈ Set.Ico u v then s / (N : ℝ) else 0) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (s / (N : ℝ)) * (((Finset.Icc 1 N).filter fun i ↦ y i ∈ Set.Ico u v).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma eventually_card_Ico_lower_bound {y : ℕ → ℝ}
    (hy01 : ∀ n, y n ∈ Set.Ico (0 : ℝ) 1) {k : ℕ} (hk : 2 ≤ k)
    (hy : HasPoissonianBoxCorr y k 1) {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (v - u) - ε ≤
        (((Finset.Icc 1 N).filter fun i ↦ y i ∈ Set.Ico u v).card : ℝ) / (N : ℝ) := by
  rcases le_or_gt (v - u) ε with hsmall_int | hbig_int
  · exact Filter.Eventually.of_forall fun N ↦
      (by linarith : (v - u) - ε ≤ 0).trans (by positivity)
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    let δ : ℝ := ε / 4
    have hδ : 0 < δ := by positivity
    have h2δ : 2 * δ < v - u := by dsimp [δ]; linarith
    let s : ℝ := 4 * ((m + 2 : ℕ) : ℝ) / ε ^ 2 + 1
    have hs : 0 < s := by positivity
    have hratio_lt : ((m + 2 : ℕ) : ℝ) / s < (ε / 2) ^ 2 := by
      have hgt : 4 * ((m + 2 : ℕ) : ℝ) / ε ^ 2 < s := by dsimp [s]; linarith
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      rw [div_lt_iff₀ hs]
      rw [div_lt_iff₀ hε2] at hgt
      nlinarith
    have hev_r2 := eventually_integral_boxCorr_two_le y hm hy hs
    have htend_N : Filter.Tendsto (fun N : ℕ ↦ s / (2 * (N : ℝ))) Filter.atTop (nhds 0) := by
      have : (fun N : ℕ ↦ s / (2 * (N : ℝ))) = fun N : ℕ ↦ (s / 2) / (N : ℝ) := by ext; ring
      rw [this]
      exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    have hev_δ := htend_N.eventually (Iio_mem_nhds hδ)
    have hev_quarter := htend_N.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [Filter.eventually_ge_atTop 1, hev_r2, hev_δ, hev_quarter]
      with N hN1 hr2 hr_δ hr_q
    have hsmall_sN : s / (N : ℝ) < 1 / 2 := by
      have : s / (2 * (N : ℝ)) = (s / (N : ℝ)) / 2 := by ring
      linarith
    have hsq_eq := setIntegral_Ico_windowSum_sq_eq y hs.le hN1 hsmall_sN
    have hsq_le : ∫ t in Set.Ico (0 : ℝ) 1, windowSum y s N t ^ 2 ≤
        s ^ 2 + ((m + 2 : ℕ) : ℝ) * s := by
      rw [hsq_eq]; push_cast; linarith
    have hvar := windowSum_variance_bound y hs hN1 (by linarith)
      (u' := u + δ) (v' := v - δ) (by linarith) (by linarith) (by linarith)
    have hvar_lt :
        ((∫ t in Set.Ico (u + δ) (v - δ), windowSum y s N t) / s - ((v - u) - 2 * δ)) ^ 2 <
          (ε / 2) ^ 2 := by
      have heq_len : (v - δ) - (u + δ) = (v - u) - 2 * δ := by ring
      rw [← heq_len]
      calc ((∫ t in Set.Ico (u + δ) (v - δ), windowSum y s N t) / s - ((v - δ) - (u + δ))) ^ 2
          ≤ ((∫ t in Set.Ico (0 : ℝ) 1, windowSum y s N t ^ 2) - s ^ 2) / s ^ 2 := hvar
        _ ≤ (((m + 2 : ℕ) : ℝ) * s) / s ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (sq_nonneg s)
        _ = ((m + 2 : ℕ) : ℝ) / s := by field_simp [hs.ne']
        _ < (ε / 2) ^ 2 := hratio_lt
    have hI_gt : (v - u) - ε < (∫ t in Set.Ico (u + δ) (v - δ), windowSum y s N t) / s := by
      let X := (∫ t in Set.Ico (u + δ) (v - δ), windowSum y s N t) / s
      change (v - u) - ε < X
      have hdiff_gt : -(ε / 2) < X - ((v - u) - 2 * δ) := by
        by_contra hnot; push Not at hnot
        have : (ε / 2) ^ 2 ≤ (X - ((v - u) - 2 * δ)) ^ 2 := by nlinarith
        linarith
      dsimp [δ] at hdiff_gt; linarith
    have hsand := setIntegral_Ico_windowSum_le_card hy01 hu hv hδ hs.le hN1 hr_δ (by linarith)
    have hdiv_sand : (∫ t in Set.Ico (u + δ) (v - δ), windowSum y s N t) / s ≤
        (((Finset.Icc 1 N).filter fun i ↦ y i ∈ Set.Ico u v).card : ℝ) / (N : ℝ) := by
      rw [div_le_iff₀ hs]
      calc ∫ t in Set.Ico (u + δ) (v - δ), windowSum y s N t
          ≤ (s / (N : ℝ)) *
              (((Finset.Icc 1 N).filter fun i ↦ y i ∈ Set.Ico u v).card : ℝ) := hsand
        _ = ((((Finset.Icc 1 N).filter fun i ↦ y i ∈ Set.Ico u v).card : ℝ) / (N : ℝ)) * s := by
            ring
    exact hI_gt.le.trans hdiv_sand

/-- Every sequence `x : ℕ → ℝ` with `(k, 1)`-Poissonian box correlations for some `k ≥ 2` is
equidistributed modulo `1`. -/
theorem isEquidistributedModOne_of_hasPoissonianBoxCorr {x : ℕ → ℝ} {k : ℕ} (hk : 2 ≤ k)
    (h : HasPoissonianBoxCorr x k 1) : Real.IsEquidistributedModOne x := by
  let y : ℕ → ℝ := fun n ↦ Int.fract (x n)
  have hy01 (n : ℕ) : y n ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hy : HasPoissonianBoxCorr y k 1 := (hasPoissonianBoxCorr_fract_iff x k 1).mpr h
  rw [← Real.isEquidistributedModOne_fract_iff x]
  change Real.IsEquidistributedModOne y
  rw [Real.isEquidistributedModOne_iff_Ico]
  intro a b ha hab hb
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlo_ab := eventually_card_Ico_lower_bound hy01 hk hy ha hb (half_pos hε)
  have hlo_0a := eventually_card_Ico_lower_bound hy01 hk hy le_rfl (hab.le.trans hb)
    (ε := ε / 4) (by positivity)
  have hlo_b1 := eventually_card_Ico_lower_bound hy01 hk hy (ha.trans hab.le) le_rfl
    (ε := ε / 4) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop 1).and (hlo_ab.and (hlo_0a.and hlo_b1)))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hN1, habN, h0aN, hb1N⟩ := hN₀ N hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  let F1 := (Finset.Icc 1 N).filter fun n ↦ y n ∈ Set.Ico 0 a
  let F2 := (Finset.Icc 1 N).filter fun n ↦ a ≤ y n ∧ y n < b
  let F3 := (Finset.Icc 1 N).filter fun n ↦ y n ∈ Set.Ico b 1
  have hdisj12 : Disjoint F1 F2 := Finset.disjoint_left.mpr fun n h1 h2 ↦ by
    simp only [F1, F2, Finset.mem_filter, Set.mem_Ico] at h1 h2; linarith
  have hdisj12_3 : Disjoint (F1 ∪ F2) F3 := Finset.disjoint_left.mpr fun n h12 h3 ↦ by
    simp only [F1, F2, F3, Finset.mem_union, Finset.mem_filter, Set.mem_Ico] at h12 h3
    rcases h12 with h1 | h2 <;> linarith
  have hunion : (F1 ∪ F2) ∪ F3 = Finset.Icc 1 N := by
    ext n
    simp only [F1, F2, F3, Finset.mem_union, Finset.mem_filter, Set.mem_Ico]
    refine ⟨fun h ↦ by rcases h with (h | h) | h <;> exact h.1, fun hn ↦ ?_⟩
    have hyn := hy01 n
    rcases lt_or_ge (y n) a with hlt1 | hge1
    · exact Or.inl (Or.inl ⟨hn, hyn.1, hlt1⟩)
    · rcases lt_or_ge (y n) b with hlt2 | hge2
      · exact Or.inl (Or.inr ⟨hn, hge1, hlt2⟩)
      · exact Or.inr ⟨hn, hge2, hyn.2⟩
  have hcard_sum : F1.card + F2.card + F3.card = N := by
    have h1 := Finset.card_union_of_disjoint hdisj12_3
    have h2 := Finset.card_union_of_disjoint hdisj12
    have hIcc : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
    rw [hunion, hIcc] at h1
    omega
  have hdiv_sum :
      (F1.card : ℝ) / (N : ℝ) + (F2.card : ℝ) / (N : ℝ) + (F3.card : ℝ) / (N : ℝ) = 1 := by
    rw [← add_div, ← add_div]
    have hcast : (F1.card : ℝ) + (F2.card : ℝ) + (F3.card : ℝ) = (N : ℝ) := by
      exact_mod_cast hcard_sum
    rw [hcast, div_self hNpos.ne']
  have hF2 :
      ((Finset.Icc 1 N).filter fun n ↦ a ≤ Int.fract (y n) ∧ Int.fract (y n) < b) = F2 :=
    Finset.filter_congr fun n _ ↦ by rw [Int.fract_eq_self.mpr (hy01 n)]
  have habN' : (b - a) - ε / 2 ≤ (F2.card : ℝ) / (N : ℝ) := habN
  have h0aN' : (a - 0) - ε / 4 ≤ (F1.card : ℝ) / (N : ℝ) := h0aN
  have hb1N' : (1 - b) - ε / 4 ≤ (F3.card : ℝ) / (N : ℝ) := hb1N
  rw [hF2, Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### 3. Corollaries for Functional and Pair Correlations and Interval Counts -/

/-- Every sequence `x : ℕ → ℝ` with `(k, 1)`-Poissonian correlations for some `k ≥ 2` is
equidistributed modulo `1`. -/
theorem isEquidistributedModOne_of_hasPoissonianCorr {x : ℕ → ℝ} {k : ℕ} (hk : 2 ≤ k)
    (h : HasPoissonianCorr x k 1) : Real.IsEquidistributedModOne x :=
  isEquidistributedModOne_of_hasPoissonianBoxCorr hk
    (hasPoissonianBoxCorr_of_hasPoissonianCorr x hk 1 h)

/-- Every sequence `x : ℕ → ℝ` with classical Poissonian pair correlations is equidistributed
modulo `1`. -/
theorem isEquidistributedModOne_of_hasPoissonianPairCorr {x : ℕ → ℝ}
    (h : HasPoissonianPairCorr x) : Real.IsEquidistributedModOne x :=
  isEquidistributedModOne_of_hasPoissonianBoxCorr (by omega : 2 ≤ 2) h

/-- Half-open interval-counting limit `(1 / N) # {1 ≤ i ≤ N | x i ∈ [a, b)} → b - a` for
sequences in `[0, 1)` with `(k, 1)`-Poissonian box correlations (`k ≥ 2`, `0 ≤ a < b ≤ 1`). -/
theorem tendsto_card_Ico_div_of_hasPoissonianBoxCorr {x : ℕ → ℝ}
    (hx : ∀ n, x n ∈ Set.Ico (0 : ℝ) 1) {k : ℕ} (hk : 2 ≤ k)
    (h : HasPoissonianBoxCorr x k 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun i ↦ x i ∈ Set.Ico a b).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (b - a)) := by
  have heq := (Real.isEquidistributedModOne_iff_Ico x).mp
    (isEquidistributedModOne_of_hasPoissonianBoxCorr hk h) a b ha hab hb
  exact heq.congr fun N ↦ by
    congr 3
    refine Finset.filter_congr fun i _ ↦ ?_
    rw [Int.fract_eq_self.mpr (hx i), Set.mem_Ico]

/-- Closed interval-counting limit `(1 / N) # {1 ≤ i ≤ N | x i ∈ [a, b]} → b - a` for
sequences in `[0, 1)` with `(k, 1)`-Poissonian box correlations (`k ≥ 2`, `0 ≤ a < b ≤ 1`). -/
theorem tendsto_card_Icc_div_of_hasPoissonianBoxCorr {x : ℕ → ℝ}
    (hx : ∀ n, x n ∈ Set.Ico (0 : ℝ) 1) {k : ℕ} (hk : 2 ≤ k)
    (h : HasPoissonianBoxCorr x k 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun i ↦ x i ∈ Set.Icc a b).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (b - a)) := by
  have heq := (Real.isEquidistributedModOne_iff x).mp
    (isEquidistributedModOne_of_hasPoissonianBoxCorr hk h) a b ha hab hb
  exact heq.congr fun N ↦ by
    congr 3
    refine Finset.filter_congr fun i _ ↦ ?_
    rw [Int.fract_eq_self.mpr (hx i), Set.mem_Icc]

/-- Half-open interval-counting limit on `[a, b)` (`0 ≤ a < b ≤ 1`) for sequences in `[0, 1)` with
`(k, 1)`-Poissonian correlations (`k ≥ 2`). -/
theorem tendsto_card_Ico_div_of_hasPoissonianCorr {x : ℕ → ℝ}
    (hx : ∀ n, x n ∈ Set.Ico (0 : ℝ) 1) {k : ℕ} (hk : 2 ≤ k)
    (h : HasPoissonianCorr x k 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun i ↦ x i ∈ Set.Ico a b).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (b - a)) :=
  tendsto_card_Ico_div_of_hasPoissonianBoxCorr hx hk
    (hasPoissonianBoxCorr_of_hasPoissonianCorr x hk 1 h) ha hab hb

/-- Closed interval-counting limit on `[a, b]` (`0 ≤ a < b ≤ 1`) for sequences in `[0, 1)` with
`(k, 1)`-Poissonian correlations (`k ≥ 2`). -/
theorem tendsto_card_Icc_div_of_hasPoissonianCorr {x : ℕ → ℝ}
    (hx : ∀ n, x n ∈ Set.Ico (0 : ℝ) 1) {k : ℕ} (hk : 2 ≤ k)
    (h : HasPoissonianCorr x k 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun i ↦ x i ∈ Set.Icc a b).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (b - a)) :=
  tendsto_card_Icc_div_of_hasPoissonianBoxCorr hx hk
    (hasPoissonianBoxCorr_of_hasPoissonianCorr x hk 1 h) ha hab hb

/-- Half-open interval-counting limit on `[a, b)` (`0 ≤ a < b ≤ 1`) for sequences in `[0, 1)` with
classical Poissonian pair correlations. -/
theorem tendsto_card_Ico_div_of_hasPoissonianPairCorr {x : ℕ → ℝ}
    (hx : ∀ n, x n ∈ Set.Ico (0 : ℝ) 1) (h : HasPoissonianPairCorr x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun i ↦ x i ∈ Set.Ico a b).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (b - a)) :=
  tendsto_card_Ico_div_of_hasPoissonianBoxCorr hx (by omega : 2 ≤ 2) h ha hab hb

/-- Closed interval-counting limit on `[a, b]` (`0 ≤ a < b ≤ 1`) for sequences in `[0, 1)` with
classical Poissonian pair correlations. -/
theorem tendsto_card_Icc_div_of_hasPoissonianPairCorr {x : ℕ → ℝ}
    (hx : ∀ n, x n ∈ Set.Ico (0 : ℝ) 1) (h : HasPoissonianPairCorr x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun i ↦ x i ∈ Set.Icc a b).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (b - a)) :=
  tendsto_card_Icc_div_of_hasPoissonianBoxCorr hx (by omega : 2 ≤ 2) h ha hab hb

end Papers.arxiv_2312_11105
