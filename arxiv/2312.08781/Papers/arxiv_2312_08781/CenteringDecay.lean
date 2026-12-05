module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wu, Xuejun Wang, "The von Bahr-Esseen
   type inequality under sub-linear expectations and applications", arXiv:2312.08781v1,
   https://arxiv.org/abs/2312.08781v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08781.SmoothCutoffs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.PNat.Basic

/-!
# Truncated Centering Decay under Sublinear Expectations

This module establishes the asymptotic vanishing `n^(1 - α) * |(Eh (clamp (n^α) X)).toReal| → 0`
of the truncated sublinear expectation across all three `1 ≤ p < 2` scaling regimes in Section 4
of Wu and Wang ("The von Bahr-Esseen type inequality under sub-linear expectations and
applications", `arXiv:2312.08781v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_08781.centering_gt_one`: centering decay for `1 < p < 2` and `α * p > 1`
  under `Eh X = 0` and `Eh |X|^p ≠ ⊤`.
* `Papers.arxiv_2312_08781.centering_eq_one`: centering decay for `p = 1` and `α > 1` directly
  from `ChoquetIntegrable V (|X| * l(|X|^(1/α)))` via dyadic annulus decompositions and Potter
  bounds (avoiding any unstated finiteness assumption on `Eh |X|`).
* `Papers.arxiv_2312_08781.centering_critical`: centering decay at critical scaling `α = 1 / p`
  (`1 ≤ p < 2`) under `Eh X = 0` and tail integrability `Eh (max (|X|^p - c) 0) → 0`.

## Source correspondence

Corresponds to the centering-decay estimate `(P7)` in the proofs of Theorems 2.4 and 2.5 in
Section 4 of `main.tex`:
- Theorem 2.4 Case 2 (`1 < p < 2`, `α * p > 1`): `centering_gt_one`.
- Theorem 2.4 Case 3 (`p = 1`, `α > 1`): `centering_eq_one`.
- Theorem 2.5 (`1 ≤ p < 2`, `α = 1 / p`): `centering_critical`.

## Formalization Notes

None.
-/

public section

open ProbabilityTheory MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal

namespace Papers.arxiv_2312_08781

/-! ### 1. Slow-variation and clamping helpers -/

section AuxHelpers

private lemma summable_pnat_iff_nat {f : ℕ → ℝ} :
    Summable (fun n : ℕ+ ↦ f (n : ℕ)) ↔ Summable f := by
  let e : ℕ ≃ ℕ+ :=
    { toFun := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
      invFun := fun n ↦ (n : ℕ) - 1
      left_inv := fun k ↦ Nat.add_sub_cancel k 1
      right_inv := fun n ↦ Subtype.ext (Nat.sub_add_cancel n.pos) }
  rw [← Equiv.summable_iff e]; exact summable_nat_add_iff 1


private lemma abs_clamp_eq_min_abs {R x : ℝ} (hR : 0 ≤ R) :
    |max (-R) (min x R)| = min |x| R := by
  rcases le_total x (-R) with h1 | h1
  · rw [min_eq_left (h1.trans (by linarith)), max_eq_left h1, abs_neg, abs_of_nonneg hR,
      abs_of_nonpos (h1.trans (neg_nonpos.mpr hR)), min_eq_right (by linarith)]
  · rcases le_total x R with h2 | h2
    · rw [min_eq_left h2, max_eq_right h1, min_eq_left (abs_le.mpr ⟨h1, h2⟩)]
    · rw [min_eq_right h2, max_eq_right (by linarith), abs_of_nonneg hR,
        abs_of_nonneg (hR.trans h2), min_eq_right h2]

private lemma abs_sub_clamp_eq_max {c x : ℝ} (hc : 0 ≤ c) :
    |x - max (-c) (min x c)| = max (|x| - c) 0 := by
  rcases le_total x (-c) with h1 | h1
  · rw [min_eq_left (h1.trans (by linarith)), max_eq_left h1, abs_of_nonpos (sub_nonpos.mpr h1),
      abs_of_nonpos (h1.trans (neg_nonpos.mpr hc)), max_eq_left (by linarith)]; ring
  · rcases le_total x c with h2 | h2
    · rw [min_eq_left h2, max_eq_right h1, sub_self, abs_zero,
        max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨h1, h2⟩))]
    · rw [min_eq_right h2, max_eq_right (by linarith), abs_of_nonneg (sub_nonneg.mpr h2),
        abs_of_nonneg (hc.trans h2), max_eq_left (by linarith)]

private lemma tendsto_toReal_zero_of_nonneg {f : ℕ+ → EReal} (hf_nn : ∀ n, 0 ≤ f n)
    (hf_lim : Filter.Tendsto f Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ (f n).toReal) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hf_lim.eventually (Iio_mem_nhds (EReal.coe_pos.mpr (lt_min hε zero_lt_one))))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt := hN n hn
  have htop : f n ≠ ⊤ := (hlt.trans_le (EReal.coe_lt_top _).le).ne
  have hbot : f n ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le (hf_nn n)).ne'
  have hr_lt : (f n).toReal < ε := by
    rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal htop hbot]
    exact hlt.trans_le (EReal.coe_le_coe_iff.mpr (min_le_left _ _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (EReal.toReal_nonneg (hf_nn n))]
  exact hr_lt

private lemma tendsto_nat_log_two_atTop :
    Filter.Tendsto (fun n : ℕ+ ↦ Nat.log 2 (n : ℕ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro k
  refine ⟨⟨2 ^ k, pow_pos (by decide) k⟩, fun n hn ↦ ?_⟩
  have hn_le : 2 ^ k ≤ (n : ℕ) := hn
  exact (Nat.le_log_iff_pow_le one_lt_two n.pos.ne').mpr hn_le

private lemma inv_slowlyVarying_pow_two_le {l : ℝ → ℝ} (hl : Asymptotics.IsSlowlyVarying l)
    (hl_meas : Measurable l) {r : ℝ} (hr : 0 < r) :
    ∃ C > (0 : ℝ), ∀ j : ℕ, (l ((2 : ℝ) ^ j))⁻¹ ≤ C * (2 : ℝ) ^ ((j : ℝ) * r) := by
  obtain ⟨T, hT, hpos_T, hpot⟩ := hl.exists_potter_bound hl_meas one_lt_two hr
  obtain ⟨K_T, hK_T⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop T)
  let C_tail : ℝ := 2 / (l T * T ^ r)
  have hC_tail : 0 < C_tail :=
    div_pos two_pos (mul_pos (hpos_T T le_rfl) (Real.rpow_pos_of_pos hT r))
  let R : ℕ → ℝ := fun j ↦ (l ((2 : ℝ) ^ j))⁻¹ / (2 : ℝ) ^ ((j : ℝ) * r)
  let C : ℝ := max C_tail ((Finset.range (K_T + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K_T)⟩ R)
  refine ⟨C, lt_max_of_lt_left hC_tail, fun j ↦ ?_⟩
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h2jr_pos : (0 : ℝ) < (2 : ℝ) ^ ((j : ℝ) * r) := by positivity
  by_cases hj : K_T ≤ j
  · have hjT : T ≤ (2 : ℝ) ^ j := hK_T j hj
    have hmul := (div_le_iff₀ (hpos_T _ hjT)).mp (hpot ((2 : ℝ) ^ j) hjT T le_rfl)
    have hdiv_pos : 0 < T / (2 : ℝ) ^ j := div_pos hT h2j_pos
    have hdiv_le : T / (2 : ℝ) ^ j ≤ 1 := (div_le_one h2j_pos).mpr hjT
    have hpow_j : ((2 : ℝ) ^ j / T) ^ r = (2 : ℝ) ^ ((j : ℝ) * r) / T ^ r := by
      rw [Real.div_rpow h2j_pos.le hT.le, ← Real.rpow_natCast (2 : ℝ) j,
        ← Real.rpow_mul two_pos.le]
    rw [Asymptotics.max_rpow_eq_of_le_one hdiv_pos hdiv_le hr, Real.rpow_neg hdiv_pos.le,
      ← Real.inv_rpow hdiv_pos.le, inv_div, hpow_j] at hmul
    have hinv : (l ((2 : ℝ) ^ j))⁻¹ ≤ C_tail * (2 : ℝ) ^ ((j : ℝ) * r) := by
      have h1 : l T ≤ (l ((2 : ℝ) ^ j)) * (2 * ((2 : ℝ) ^ ((j : ℝ) * r) / T ^ r)) := by
        linarith
      calc (l ((2 : ℝ) ^ j))⁻¹ = l T / (l ((2 : ℝ) ^ j) * l T) := by
            field_simp [(hpos_T T le_rfl).ne', (hpos_T _ hjT).ne']
        _ ≤ (l ((2 : ℝ) ^ j) * (2 * ((2 : ℝ) ^ ((j : ℝ) * r) / T ^ r))) /
              (l ((2 : ℝ) ^ j) * l T) := by
            gcongr; exact (mul_pos (hpos_T _ hjT) (hpos_T T le_rfl)).le
        _ = C_tail * (2 : ℝ) ^ ((j : ℝ) * r) := by
            dsimp only [C_tail]; field_simp [(hpos_T _ hjT).ne', (hpos_T T le_rfl).ne']
    exact hinv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h2jr_pos.le)
  · have hj_mem : j ∈ Finset.range (K_T + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_lt (Nat.lt_of_not_le hj))
    exact (div_le_iff₀ h2jr_pos).mp ((Finset.le_sup' R hj_mem).trans (le_max_right _ _))

private lemma finset_range_pow_two_rpow_sum_le {r : ℝ} (hr : 0 < r) (M : ℕ) :
    ∑ j ∈ Finset.range M, (2 : ℝ) ^ ((j : ℝ) * r) ≤
      ((2 : ℝ) ^ r - 1)⁻¹ * (2 : ℝ) ^ ((M : ℝ) * r) := by
  let q : ℝ := (2 : ℝ) ^ r
  have hq1 : 1 < q := Real.one_lt_rpow one_lt_two hr
  have hq_eq : ∀ k : ℕ, (2 : ℝ) ^ ((k : ℝ) * r) = q ^ k := fun k ↦ by
    dsimp only [q]; rw [← Real.rpow_natCast ((2 : ℝ) ^ r) k, ← Real.rpow_mul two_pos.le]; congr 1
    ring
  simp_rw [hq_eq]
  rw [geom_sum_eq hq1.ne' M]
  have h1 : (q ^ M - 1) / (q - 1) ≤ q ^ M / (q - 1) :=
    div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (sub_pos.mpr hq1).le
  simpa [div_eq_inv_mul] using h1

private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, ((f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, ih]

private lemma isPengBoundedLip_one_sub_radialCutoff_div {μ R : ℝ} (hR : 0 < R) :
    IsPengBoundedLip (fun x : ℝ ↦ 1 - pengRadialCutoff μ (x / R)) := by
  have hlin : LipschitzWith ⟨R⁻¹, (inv_pos.mpr hR).le⟩ (fun x : ℝ ↦ x / R) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hR, div_eq_inv_mul]; rfl
  exact (isPengBoundedLip_const 1).sub
    ((isPengBoundedLip_pengRadialCutoff μ).comp_lipschitzWith hlin)

private lemma trunc_rpow_le_cutoff_plus_tail {R x : ℝ} (hR : 0 < R) (β : ℝ) :
    |max (-R) (min x R)| ^ β ≤
      |x| ^ β * pengRadialCutoff (1 / 2) ((1 / 2) * x / R) +
        R ^ β * (1 - pengRadialCutoff (1 / 2) (x / R)) := by
  have h1_nn : 0 ≤ |x| ^ β * pengRadialCutoff (1 / 2) ((1 / 2) * x / R) :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pengRadialCutoff_nonneg _ _)
  have h2_nn : 0 ≤ R ^ β * (1 - pengRadialCutoff (1 / 2) (x / R)) :=
    mul_nonneg (Real.rpow_nonneg hR.le _) (sub_nonneg.mpr (pengRadialCutoff_le_one _ _))
  rw [abs_clamp_eq_min_abs hR.le]
  rcases le_or_gt |x| R with hxR | hxR
  · rw [min_eq_left hxR]
    have hcut1 : pengRadialCutoff (1 / 2) ((1 / 2) * x / R) = 1 := by
      refine pengRadialCutoff_eq_one (by norm_num) ?_
      rw [abs_div, abs_mul, abs_of_pos (by norm_num), abs_of_pos hR, div_le_iff₀ hR]
      linarith
    rw [hcut1, mul_one]; exact le_add_of_nonneg_right h2_nn
  · rw [min_eq_right hxR.le]
    have hgt1 : 1 < |x / R| := by rw [abs_div, abs_of_pos hR]; exact (one_lt_div hR).mpr hxR
    have hcut0 : pengRadialCutoff (1 / 2) (x / R) = 0 :=
      pengRadialCutoff_eq_zero (by norm_num) hgt1.le
    rw [hcut0, sub_zero, mul_one]
    exact le_add_of_nonneg_left h1_nn

end AuxHelpers

/-! ### 2. Truncated centering decay in the three `1 ≤ p < 2` regimes -/

section CenteringRegimes

/-- Truncated centering decay for `1 < p < 2` and `α * p > 1`: under `Eh X = 0` and
`Eh |X|^p < ∞`, `n^(1 - α) * |(Eh (clamp (n^α) X)).toReal| → 0`. -/
theorem centering_gt_one {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} (hEh : IsPengSublinearExpectation 𝓗 Eh) {p α : ℝ}
    (hp1 : 1 < p) (hαp : 1 < α * p) {X : Ω → ℝ} (hX : X ∈ 𝓗)
    (hmean : Eh X = 0) (hmom : Eh (fun ω ↦ |X ω| ^ p) ≠ ⊤) :
    Filter.Tendsto (fun n : ℕ+ ↦
      (n : ℝ) ^ (1 - α) *
        |(Eh (fun ω ↦ max (-((n : ℝ) ^ α)) (min (X ω) ((n : ℝ) ^ α)))).toReal|)
      Filter.atTop (nhds 0) := by
  have habs_le1 := hEh.abs_expectation_le_one_add_abs_rpow hX hp1.le
  have habs_top : Eh (fun ω ↦ |X ω|) ≠ ⊤ := fun htop ↦ by
    rw [htop] at habs_le1
    have h1 : (1 : EReal) + Eh (fun ω ↦ |X ω| ^ p) = ⊤ := top_le_iff.mp habs_le1
    rw [EReal.add_eq_top_iff] at h1
    exact h1.elim (fun hc ↦ EReal.coe_ne_top 1 (EReal.coe_one.symm ▸ hc.1))
      (fun hc ↦ hmom hc.2)
  have hX_fin := (hEh.finite_of_abs_expectation_ne_top hX habs_top).1
  have hXp_mem := hEh.isPengObservableSpace.abs_rpow_mem hX hp1.le
  have hXp_bot : Eh (fun ω ↦ |X ω| ^ p) ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le
    (hEh.nonneg_of_nonneg hXp_mem fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)).ne'
  let M : ℝ := (Eh (fun ω ↦ |X ω| ^ p)).toReal
  have hM_nn : 0 ≤ M := EReal.toReal_nonneg (hEh.nonneg_of_nonneg hXp_mem
    fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
  have hlim_pow : Filter.Tendsto (fun n : ℕ+ ↦ M * (n : ℝ) ^ (1 - α * p))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      ((tendsto_rpow_neg_atTop (by linarith : 0 < α * p - 1)).comp
        (tendsto_natCast_atTop_atTop.comp
          (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨Nat.ceil b + 1, Nat.succ_pos _⟩,
            fun n hn ↦ by
              have hn' : Nat.ceil b + 1 ≤ (n : ℕ) := hn
              exact (Nat.le_ceil b).trans
                (by exact_mod_cast (by omega : Nat.ceil b ≤ (n : ℕ)))⟩))).congr
        (fun n ↦ by dsimp only [Function.comp_apply]; congr 1; ring) |>.const_mul M
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hlim_pow
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hna_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
  let X0tr : Ω → ℝ := fun ω ↦ max (-((n : ℝ) ^ α)) (min (X ω) ((n : ℝ) ^ α))
  have hX0tr_mem : X0tr ∈ 𝓗 :=
    hEh.isPengObservableSpace.comp_one hX (isPengBoundedLip_clamp _).isPengLocalLip
  have hX0tr_bdd : ∀ ω, |X0tr ω| ≤ (n : ℝ) ^ α := fun ω ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hX0tr_fin := hEh.eq_coe_toReal_of_abs_le_const hX0tr_mem hX0tr_bdd
  have hpt : (fun ω ↦ |X0tr ω - X ω|) ≤ fun ω ↦ (n : ℝ) ^ (α * (1 - p)) * |X ω| ^ p :=
    fun ω ↦ by
    change |X0tr ω - X ω| ≤ (n : ℝ) ^ (α * (1 - p)) * |X ω| ^ p
    rw [abs_sub_comm, abs_sub_clamp_eq_max hna_pos.le]
    rcases le_or_gt |X ω| ((n : ℝ) ^ α) with hle | hlt
    · rw [max_eq_right (sub_nonpos.mpr hle)]
      exact mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg (abs_nonneg _) p)
    · rw [max_eq_left (sub_nonneg.mpr hlt.le)]
      have h1 : 1 ≤ (n : ℝ) ^ (α * (1 - p)) * |X ω| ^ (p - 1) := by
        rw [show (n : ℝ) ^ (α * (1 - p)) = ((n : ℝ) ^ α) ^ (-(p - 1)) by
            rw [← Real.rpow_mul hn_pos.le]; congr 1; ring,
          Real.rpow_neg hna_pos.le, ← Real.inv_rpow hna_pos.le,
          ← Real.mul_rpow (inv_nonneg.mpr hna_pos.le) (abs_nonneg _), inv_mul_eq_div]
        exact Real.one_le_rpow ((one_le_div hna_pos).mpr hlt.le) (sub_nonneg.mpr hp1.le)
      calc |X ω| - (n : ℝ) ^ α ≤ |X ω| := sub_le_self _ hna_pos.le
        _ = 1 * |X ω| := (one_mul _).symm
        _ ≤ ((n : ℝ) ^ (α * (1 - p)) * |X ω| ^ (p - 1)) * |X ω| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = (n : ℝ) ^ (α * (1 - p)) * |X ω| ^ p := by
            rw [mul_assoc, ← Real.rpow_add_one (hna_pos.trans hlt).ne']; ring_nf
  have hdiff_mem : (fun ω ↦ |X0tr ω - X ω|) ∈ 𝓗 := by
    simpa only [Pi.sub_apply] using
      hEh.isPengObservableSpace.abs_mem (hEh.isPengObservableSpace.sub_mem hX0tr_mem hX)
  have hm_top_le : Eh (fun ω ↦ |X0tr ω - X ω|) ≤
      ((n : ℝ) ^ (α * (1 - p)) * M : ℝ) := by
    have hm := hEh.mono hdiff_mem
      (hEh.isPengObservableSpace.smul_mem ((n : ℝ) ^ (α * (1 - p))) hXp_mem) hpt
    rwa [hEh.map_smul_of_nonneg (Real.rpow_nonneg hn_pos.le _) hXp_mem,
      ← EReal.coe_toReal hmom hXp_bot, ← EReal.coe_mul] at hm
  have hdiff_top : Eh (fun ω ↦ |X0tr ω - X ω|) ≠ ⊤ :=
    (hm_top_le.trans_lt (EReal.coe_lt_top _)).ne
  have hsub := hEh.abs_sub_toReal_le hX0tr_mem hX
    (by rw [← hX0tr_fin.1]; exact EReal.coe_ne_top _)
    (by rw [← hX0tr_fin.1]; exact EReal.coe_ne_bot _)
    hX_fin.1 hX_fin.2 hdiff_top
  rw [hmean, EReal.toReal_zero, sub_zero] at hsub
  have hdiff_bot : Eh (fun ω ↦ |X0tr ω - X ω|) ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le
    (hEh.nonneg_of_nonneg hdiff_mem fun _ ↦ abs_nonneg _)).ne'
  have hm : (Eh (fun ω ↦ |X0tr ω - X ω|)).toReal ≤ (n : ℝ) ^ (α * (1 - p)) * M := by
    rwa [← EReal.coe_toReal hdiff_top hdiff_bot, EReal.coe_le_coe_iff] at hm_top_le
  have hpow : (n : ℝ) ^ (1 - α) * (n : ℝ) ^ (α * (1 - p)) = (n : ℝ) ^ (1 - α * p) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  calc (n : ℝ) ^ (1 - α) * |(Eh X0tr).toReal|
      ≤ (n : ℝ) ^ (1 - α) * ((n : ℝ) ^ (α * (1 - p)) * M) :=
        mul_le_mul_of_nonneg_left (hsub.trans hm) (Real.rpow_nonneg hn_pos.le _)
    _ = M * (n : ℝ) ^ (1 - α * p) := by rw [← mul_assoc, hpow]; ring

/-- Truncated centering decay for `p = 1` and `α > 1`: Choquet integrability of
`|X| * l(|X|^(1/α))` and Potter bounds imply `n^(1 - α) * |(Eh (clamp (n^α) X)).toReal| → 0`
without assuming finiteness of `Eh |X|`. -/
theorem centering_eq_one {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} (hEh : IsPengSublinearExpectation 𝓗 Eh) {α : ℝ}
    (hα1 : 1 < α) {X : Ω → ℝ} (hX : X ∈ 𝓗)
    {l : ℝ → ℝ} (hl : Asymptotics.IsSlowlyVarying l) (hl_meas : Measurable l)
    (hl_pos : ∀ x > 0, 0 < l x)
    (hC : ChoquetIntegrable (pengUpperCapacity 𝓗 Eh)
      (fun ω ↦ |X ω| ^ (1 : ℝ) * l (|X ω| ^ (1 / α)))) :
    Filter.Tendsto (fun n : ℕ+ ↦
      (n : ℝ) ^ (1 - α) *
        |(Eh (fun ω ↦ max (-((n : ℝ) ^ α)) (min (X ω) ((n : ℝ) ^ α)))).toReal|)
      Filter.atTop (nhds 0) := by
  let V := pengUpperCapacity 𝓗 Eh
  have hα : 0 < α := zero_lt_one.trans hα1
  let r : ℝ := (α - 1) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hα1)
  obtain ⟨C_P, hC_P, hpot_inv⟩ := inv_slowlyVarying_pow_two_le hl hl_meas hr
  have hc0₁ : (0 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ (-α) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos two_pos _)
  have h_ii_1 := (summable_pnat_iff_nat (f := fun j : ℕ ↦
      (2 : ℝ) ^ ((j : ℝ) * α * 1) * l ((2 : ℝ) ^ j) *
        V {ω | (1 / 2 : ℝ) * (2 : ℝ) ^ (-α) * (2 : ℝ) ^ ((j : ℝ) * α) < |X ω|})).mp
    (lemma3_2_ii hEh one_pos hα hl hl_meas hl_pos hC one_lt_two hc0₁)
  have h_ii_2 := (summable_pnat_iff_nat (f := fun k : ℕ ↦
      (2 : ℝ) ^ ((k : ℝ) * α * 1) * l ((2 : ℝ) ^ k) *
        V {ω | (1 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * α) < |X ω|})).mp
    (lemma3_2_ii hEh one_pos hα hl hl_meas hl_pos hC one_lt_two (by norm_num))
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : ℝ, ∀ j : ℕ,
      (2 : ℝ) ^ ((j : ℝ) * α) * l ((2 : ℝ) ^ j) *
        V {ω | (1 / 2 : ℝ) * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |X ω|} ≤ B₁ := by
    obtain ⟨B, hB⟩ := (h_ii_1.tendsto_atTop_zero.bddAbove_range)
    refine ⟨B, fun j ↦ ?_⟩
    have hj_mem := hB (Set.mem_range_self j)
    refine le_trans ?_ hj_mem
    have hpow1 : (2 : ℝ) ^ ((j : ℝ) * α * 1) = (2 : ℝ) ^ ((j : ℝ) * α) := by ring_nf
    have hpow2 : (1 / 2 : ℝ) * (2 : ℝ) ^ (-α) * (2 : ℝ) ^ ((j : ℝ) * α) =
        (1 / 2 : ℝ) * (2 : ℝ) ^ (((j : ℝ) - 1) * α) := by
      rw [mul_assoc, ← Real.rpow_add two_pos]; congr 2; ring
    rw [hpow1, hpow2]
  obtain ⟨B₂, hB₂⟩ : ∃ B₂ : ℝ, ∀ k : ℕ,
      (2 : ℝ) ^ ((k : ℝ) * α) * l ((2 : ℝ) ^ k) *
        V {ω | (1 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * α) < |X ω|} ≤ B₂ := by
    obtain ⟨B, hB⟩ := (h_ii_2.tendsto_atTop_zero.bddAbove_range)
    refine ⟨B, fun k ↦ ?_⟩
    have hk_mem := hB (Set.mem_range_self k)
    simpa only [mul_one] using hk_mem
  have hB₁_nn : 0 ≤ B₁ := (mul_nonneg (mul_nonneg (by positivity)
    (hl_pos _ (by positivity)).le) (hEh.pengUpperCapacity_nonneg _)).trans (hB₁ 0)
  have hB₂_nn : 0 ≤ B₂ := (mul_nonneg (mul_nonneg (by positivity)
    (hl_pos _ (by positivity)).le) (hEh.pengUpperCapacity_nonneg _)).trans (hB₂ 0)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hα)).eventually_ge_atTop (2 : ℝ))
  have hK₀_le : (2 : ℝ) ≤ (2 : ℝ) ^ ((K₀ : ℝ) * α) := hK₀ K₀ le_rfl
  let C_geom : ℝ :=
    (3 / 2 : ℝ) * (B₁ * C_P) * ((2 : ℝ) ^ r - 1)⁻¹ * (2 : ℝ) ^ (((2 + K₀ : ℕ) : ℝ) * r) +
    2 ^ α * (B₂ * C_P)
  have hC_geom_nn : 0 ≤ C_geom := by
    have hq1 : 1 < (2 : ℝ) ^ r := Real.one_lt_rpow one_lt_two hr
    positivity
  have hbound_n : ∀ n : ℕ+,
      (n : ℝ) ^ (1 - α) *
        |(Eh (fun ω ↦ max (-((n : ℝ) ^ α)) (min (X ω) ((n : ℝ) ^ α)))).toReal| ≤
      (2 : ℝ) ^ ((Nat.log 2 (n : ℕ) : ℝ) * (1 - α)) +
        C_geom * (2 : ℝ) ^ ((Nat.log 2 (n : ℕ) : ℝ) * (1 - α + r)) := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    have hna_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
    let k : ℕ := Nat.log 2 (n : ℕ)
    have hk_lo : (2 : ℝ) ^ k ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt n.pos)
    have hk_hi : (n : ℝ) < (2 : ℝ) ^ (k + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two (n : ℕ)
    let X0tr : Ω → ℝ := fun ω ↦ max (-((n : ℝ) ^ α)) (min (X ω) ((n : ℝ) ^ α))
    have hX0tr_mem : X0tr ∈ 𝓗 :=
      hEh.isPengObservableSpace.comp_one hX (isPengBoundedLip_clamp _).isPengLocalLip
    have hX0tr_bdd : ∀ ω, |X0tr ω| ≤ (n : ℝ) ^ α := fun ω ↦
      abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    have hX0tr_fin := hEh.eq_coe_toReal_of_abs_le_const hX0tr_mem hX0tr_bdd
    have habs_le_Eh : |(Eh X0tr).toReal| ≤ (Eh (fun ω ↦ |X0tr ω|)).toReal := by
      have h1 := hEh.mono hX0tr_mem (hEh.isPengObservableSpace.abs_mem hX0tr_mem) fun ω ↦
        le_abs_self (X0tr ω)
      have h2 := hEh.mono (hEh.isPengObservableSpace.neg_mem hX0tr_mem)
        (hEh.isPengObservableSpace.abs_mem hX0tr_mem) fun ω ↦ neg_le_abs (X0tr ω)
      have hXabs_fin := hEh.eq_coe_toReal_of_abs_le_const
        (hEh.isPengObservableSpace.abs_mem hX0tr_mem) fun ω ↦ by
        rw [abs_abs]; exact hX0tr_bdd ω
      have hle_pos : (Eh X0tr).toReal ≤ (Eh (fun ω ↦ |X0tr ω|)).toReal := by
        rw [← EReal.coe_le_coe_iff, hX0tr_fin.1, hXabs_fin.1]; exact h1
      have hle_neg : -(Eh X0tr).toReal ≤ (Eh (fun ω ↦ |X0tr ω|)).toReal := by
        have hX0_neg : -Eh (-X0tr) ≤ Eh X0tr := by
          simpa only [pengLowerExpectation_apply] using hEh.pengLowerExpectation_le hX0tr_mem
        have hm2 := hX0_neg.trans (hEh.mono hX0tr_mem (hEh.isPengObservableSpace.abs_mem hX0tr_mem)
          fun _ ↦ le_abs_self _)
        have hXneg_fin := hEh.eq_coe_toReal_of_abs_le_const
          (hEh.isPengObservableSpace.neg_mem hX0tr_mem) fun ω ↦ by
          change |-X0tr ω| ≤ _; rw [abs_neg]; exact hX0tr_bdd ω
        have h3 : Eh (-X0tr) ≤ Eh (fun ω ↦ |X0tr ω|) := h2
        rw [← hXneg_fin.1, ← hXabs_fin.1, EReal.coe_le_coe_iff] at h3
        have h4 : -Eh (-X0tr) ≤ Eh X0tr := hX0_neg
        rw [← hXneg_fin.1, ← hX0tr_fin.1, ← EReal.coe_neg, EReal.coe_le_coe_iff] at h4
        have h_abs_ge : -(Eh X0tr).toReal ≤ (Eh (-X0tr)).toReal := by linarith
        exact h_abs_ge.trans h3
      exact abs_le.mpr ⟨by linarith, hle_pos⟩
    let T1 : Ω → ℝ := fun ω ↦
      Max.max |X ω| 1 * pengRadialCutoff (1 / 2) ((1 / 2) * X ω / (n : ℝ) ^ α)
    let T2 : Ω → ℝ := fun ω ↦ 1 - pengRadialCutoff (1 / 2) (X ω / (n : ℝ) ^ α)
    have hT1_mem : T1 ∈ 𝓗 := by
      have hcut : (fun ω ↦ pengRadialCutoff (1 / 2) ((1 / 2) * X ω / (n : ℝ) ^ α)) ∈ 𝓗 :=
        (show (fun ω ↦ pengRadialCutoff (1 / 2) ((1 / 2) * X ω / (n : ℝ) ^ α)) =
            fun ω ↦ pengRadialCutoff (1 / 2) (((1 / 2) / (n : ℝ) ^ α) * X ω) by ext ω; ring_nf) ▸
          hEh.isPengObservableSpace.comp_one (hEh.isPengObservableSpace.smul_mem _ hX)
            (isPengBoundedLip_pengRadialCutoff (1 / 2)).isPengLocalLip
      exact hEh.isPengObservableSpace.mul_mem
        (by
          simpa only [Real.rpow_one] using
            hEh.isPengObservableSpace.max_abs_one_rpow_mem hX zero_le_one)
        hcut
    have hT2_mem : T2 ∈ 𝓗 :=
      hEh.isPengObservableSpace.comp_one hX
        (isPengBoundedLip_one_sub_radialCutoff_div hna_pos).isPengLocalLip
    have hT1_nn : ∀ ω, 0 ≤ T1 ω := fun ω ↦ mul_nonneg (by positivity) (pengRadialCutoff_nonneg _ _)
    have hT2_nn : ∀ ω, 0 ≤ T2 ω := fun ω ↦ sub_nonneg.mpr (pengRadialCutoff_le_one _ _)
    have hT1_top : Eh T1 ≠ ⊤ := (hEh.ne_top_of_bounded hT1_mem fun ω ↦ by
      dsimp only [T1]
      rcases le_or_gt |X ω| (2 * (n : ℝ) ^ α) with hx | hx
      · exact (mul_le_of_le_one_right (by positivity) (pengRadialCutoff_le_one _ _)).trans
          (max_le_max hx le_rfl)
      · have h1 : 1 ≤ |(1 / 2) * X ω / (n : ℝ) ^ α| := by
          rw [abs_div, abs_mul, abs_of_pos (by norm_num), abs_of_pos hna_pos, one_le_div hna_pos]
          linarith
        rw [pengRadialCutoff_eq_zero (by norm_num : (1 / 2 : ℝ) < 1) h1, mul_zero]; positivity).2
    have hT1_bot : Eh T1 ≠ ⊥ :=
      ((EReal.bot_lt_coe 0).trans_le (hEh.nonneg_of_nonneg hT1_mem hT1_nn)).ne'
    have hT2_le_cap : Eh T2 ≤ (V {ω | (1 / 2 : ℝ) * (n : ℝ) ^ α < |X ω|} : EReal) :=
      hEh.le_pengUpperCapacity_of_le_indicator hT2_mem fun ω ↦ by
        have hL1 :=
          (pengRadialCutoff_sandwich_L1 (by norm_num : (1 / 2 : ℝ) < 1) (X ω / (n : ℝ) ^ α)).2.2
        by_cases hω : (1 / 2 : ℝ) * (n : ℝ) ^ α < |X ω|
        · rw [Set.indicator_of_mem hω, Pi.one_apply]
          dsimp only [T2]; rw [sub_le_self_iff]; exact pengRadialCutoff_nonneg _ _
        · rw [Set.indicator_of_notMem hω]
          have hle : X ω / (n : ℝ) ^ α ∉ {x : ℝ | (1 / 2 : ℝ) < |x|} := by
            change ¬ (1 / 2 : ℝ) < |X ω / (n : ℝ) ^ α|
            rw [abs_div, abs_of_pos hna_pos, not_lt]; exact (div_le_iff₀ hna_pos).mpr (not_lt.mp hω)
          rw [Set.indicator_of_notMem hle] at hL1; exact hL1
    have h_abs_split : (Eh (fun ω ↦ |X0tr ω|)).toReal ≤
        (Eh T1).toReal + (n : ℝ) ^ α * V {ω | (1 / 2 : ℝ) * (n : ℝ) ^ α < |X ω|} := by
      have hpt : (fun ω ↦ |X0tr ω|) ≤ fun ω ↦ T1 ω + (n : ℝ) ^ α * T2 ω := fun ω ↦ by
        change |X0tr ω| ≤ T1 ω + (n : ℝ) ^ α * T2 ω
        have h1 := trunc_rpow_le_cutoff_plus_tail hna_pos (1 : ℝ) (x := X ω)
        simp only [Real.rpow_one] at h1
        exact h1.trans (add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pengRadialCutoff_nonneg _ _)) le_rfl)
      have hsm_mem := hEh.isPengObservableSpace.smul_mem ((n : ℝ) ^ α) hT2_mem
      have hm := (hEh.mono (hEh.isPengObservableSpace.abs_mem hX0tr_mem)
        (hEh.isPengObservableSpace.add_mem hT1_mem hsm_mem) hpt).trans
        (hEh.map_add_le hT1_mem hsm_mem (fun h ↦ hT1_top h.1) (fun h ↦ hT1_bot h.1))
      have hXabs_fin := hEh.eq_coe_toReal_of_abs_le_const
        (hEh.isPengObservableSpace.abs_mem hX0tr_mem) fun ω ↦ by rw [abs_abs]; exact hX0tr_bdd ω
      rw [hEh.map_smul_of_nonneg hna_pos.le hT2_mem, ← hXabs_fin.1,
        ← EReal.coe_toReal hT1_top hT1_bot] at hm
      have hm2 := hm.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hT2_le_cap (EReal.coe_nonneg.mpr hna_pos.le)))
      rwa [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hm2
    let R : ℝ := (n : ℝ) ^ α / (1 / 2)
    have hR : 0 < R := div_pos hna_pos (by norm_num)
    have hRK : R ≤ (2 : ℝ) ^ (((k + 1 + K₀ : ℕ) : ℝ) * α) := by
      have h1 : (n : ℝ) ^ α ≤ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) := by
        rw [show (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) = ((2 : ℝ) ^ (k + 1)) ^ α by
          rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul two_pos.le]]
        exact Real.rpow_le_rpow hn_pos.le hk_hi.le hα.le
      calc R = (n : ℝ) ^ α * 2 := by dsimp only [R]; ring
        _ ≤ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) * (2 : ℝ) ^ ((K₀ : ℝ) * α) :=
            mul_le_mul h1 hK₀_le (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (((k + 1 + K₀ : ℕ) : ℝ) * α) := by
            rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
    let ann : ℕ → Ω → ℝ := fun j ω ↦
      radialAnnulusCutoff (1 / 2) ((2 : ℝ) ^ (-α)) (X ω / (2 : ℝ) ^ ((j : ℝ) * α))
    have hann_mem : ∀ j : ℕ, ann j ∈ 𝓗 := fun j ↦
      (show ann j = fun ω ↦ radialAnnulusCutoff (1 / 2) ((2 : ℝ) ^ (-α))
          (((2 : ℝ) ^ ((j : ℝ) * α))⁻¹ * X ω) by
        ext ω; dsimp only [ann]; congr 1; ring) ▸
        hEh.isPengObservableSpace.comp_one (hEh.isPengObservableSpace.smul_mem _ hX)
          (isPengBoundedLip_radialAnnulusCutoff (1 / 2) ((2 : ℝ) ^ (-α))).isPengLocalLip
    let c_j : ℕ → ℝ := fun j ↦ (3 / 2 : ℝ) * (2 : ℝ) ^ ((j : ℝ) * α)
    let g_j : ℕ → Ω → ℝ := fun j ω ↦ c_j j * ann j ω
    have hg_mem : ∀ j : ℕ, g_j j ∈ 𝓗 := fun j ↦ hEh.isPengObservableSpace.smul_mem _ (hann_mem j)
    let S_rhs : Ω → ℝ := fun ω ↦ 1 + ∑ j ∈ Finset.range (k + 2 + K₀), g_j j ω
    have hS_mem : S_rhs ∈ 𝓗 := hEh.isPengObservableSpace.add_mem hEh.isPengObservableSpace.one_mem
      (hEh.isPengObservableSpace.sum_mem _ fun j _ ↦ hg_mem j)
    have hT1_le_S : T1 ≤ S_rhs := fun ω ↦ by
      have hdiv_eq : (1 / 2 : ℝ) * X ω / (n : ℝ) ^ α = X ω / R := by dsimp only [R]; ring
      dsimp only [T1]
      rw [hdiv_eq]
      have hm := max_abs_one_rpow_mul_pengRadialCutoff_le (μ := 1 / 2) (by norm_num) (by norm_num)
        hα zero_lt_one hR (k + 1 + K₀) hRK (X ω)
      simp only [Real.rpow_one, show (1 + (1 / 2 : ℝ)) = 3 / 2 by norm_num,
        show k + 1 + K₀ + 1 = k + 2 + K₀ by omega] at hm
      exact hm
    have h_cap_j : ∀ j : ℕ,
        Eh (ann j) ≤ (V {ω | (1 / 2 : ℝ) * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |X ω|} : EReal) :=
      fun j ↦ hEh.le_pengUpperCapacity_of_le_indicator (hann_mem j) fun ω ↦ by
        refine (radialAnnulusCutoff_le_indicator_L2 (by norm_num) (by norm_num) j (X ω)).trans ?_
        by_cases hω : (1 / 2 : ℝ) * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |X ω|
        · calc Set.indicator
                  {x : ℝ | (1 / 2 : ℝ) * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |x| ∧
                    |x| ≤ (1 + 1 / 2) * (2 : ℝ) ^ ((j : ℝ) * α)} (1 : ℝ → ℝ) (X ω)
              ≤ 1 := Set.indicator_le_self' (fun _ _ ↦ zero_le_one) (X ω)
            _ = Set.indicator {ω' | (1 / 2 : ℝ) * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |X ω'|}
                  (1 : Ω → ℝ) ω := by
                rw [Set.indicator_of_mem hω, Pi.one_apply]
        · have hnot : X ω ∉ {x : ℝ | (1 / 2 : ℝ) * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |x| ∧
              |x| ≤ (1 + 1 / 2) * (2 : ℝ) ^ ((j : ℝ) * α)} := fun h ↦ hω h.1
          rw [Set.indicator_of_notMem hnot]
          exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    have h_T1_sum : (Eh T1).toReal ≤
        1 + (3 / 2 : ℝ) * ∑ j ∈ Finset.range (k + 2 + K₀),
          (2 : ℝ) ^ ((j : ℝ) * α) *
            V {ω | (1 / 2 : ℝ) * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |X ω|} := by
      let S_num : ℝ := 1 + (3 / 2 : ℝ) * ∑ j ∈ Finset.range (k + 2 + K₀),
        (2 : ℝ) ^ ((j : ℝ) * α) * V {ω | (1 / 2 : ℝ) * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |X ω|}
      have h_add : Eh S_rhs = (1 : EReal) +
          Eh (fun ω ↦ ∑ j ∈ Finset.range (k + 2 + K₀), g_j j ω) := by
        rw [show S_rhs = fun ω ↦ (∑ j ∈ Finset.range (k + 2 + K₀), g_j j ω) + 1 by
            ext ω; dsimp only [S_rhs]; ring,
          hEh.map_add_const (hEh.isPengObservableSpace.sum_mem _ fun j _ ↦ hg_mem j) 1,
          add_comm, EReal.coe_one]
      have h_sum_le := hEh.map_sum_le_of_nonneg (Finset.range (k + 2 + K₀))
        (fun j _ ↦ hg_mem j) (fun j _ ω ↦ mul_nonneg (by positivity)
          (radialAnnulusCutoff_nonneg _ _ _))
      have h_term : ∀ j ∈ Finset.range (k + 2 + K₀),
          Eh (g_j j) ≤ (((3 / 2 : ℝ) * ((2 : ℝ) ^ ((j : ℝ) * α) *
            V {ω | (1 / 2 : ℝ) * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |X ω|}) : ℝ) : EReal) :=
        fun j _ ↦ by
        have hcj : 0 < c_j j := by dsimp only [c_j]; positivity
        calc Eh (g_j j) = (c_j j : EReal) * Eh (ann j) := hEh.map_smul_of_pos hcj (hann_mem j)
          _ ≤ (c_j j : EReal) *
                (V {ω | (1 / 2 : ℝ) * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |X ω|} : EReal) :=
              mul_le_mul_of_nonneg_left (h_cap_j j) (EReal.coe_nonneg.mpr hcj.le)
          _ = (((3 / 2 : ℝ) * ((2 : ℝ) ^ ((j : ℝ) * α) *
                V {ω | (1 / 2 : ℝ) * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |X ω|}) : ℝ) : EReal) := by
              rw [← EReal.coe_mul]; dsimp only [c_j]; congr 1; ring
      have hS_le : Eh S_rhs ≤ (S_num : EReal) := by
        rw [h_add]
        calc (1 : EReal) + Eh (fun ω ↦ ∑ j ∈ Finset.range (k + 2 + K₀), g_j j ω)
            ≤ (1 : EReal) + ∑ j ∈ Finset.range (k + 2 + K₀), Eh (g_j j) :=
              add_le_add le_rfl h_sum_le
          _ ≤ (1 : EReal) + ∑ j ∈ Finset.range (k + 2 + K₀),
                (((3 / 2 : ℝ) * ((2 : ℝ) ^ ((j : ℝ) * α) *
                  V {ω | (1 / 2 : ℝ) * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |X ω|}) : ℝ) : EReal) :=
              add_le_add le_rfl (Finset.sum_le_sum h_term)
          _ = (S_num : EReal) := by
              dsimp only [S_num]; clear h_term h_sum_le h_add
              have hsum_er : ∑ j ∈ Finset.range (k + 2 + K₀),
                  (((3 / 2 : ℝ) * ((2 : ℝ) ^ ((j : ℝ) * α) *
                    V {ω | (1 / 2 : ℝ) * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |X ω|}) : ℝ) : EReal) =
                  ((∑ j ∈ Finset.range (k + 2 + K₀), (3 / 2 : ℝ) * ((2 : ℝ) ^ ((j : ℝ) * α) *
                    V {ω | (1 / 2 : ℝ) * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |X ω|}) : ℝ) : EReal) :=
                (coe_finset_sum_ereal _ _).symm
              rw [hsum_er, ← Finset.mul_sum, ← EReal.coe_one, ← EReal.coe_add]
      have h_le := (hEh.mono hT1_mem hS_mem hT1_le_S).trans hS_le
      rwa [← EReal.coe_toReal hT1_top hT1_bot, EReal.coe_le_coe_iff] at h_le
    have h_j_bd : ∀ j : ℕ,
        (2 : ℝ) ^ ((j : ℝ) * α) * V {ω | (1 / 2 : ℝ) * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |X ω|} ≤
          B₁ * C_P * (2 : ℝ) ^ ((j : ℝ) * r) := fun j ↦ by
      have hlj : 0 < l ((2 : ℝ) ^ j) := hl_pos _ (by positivity)
      calc (2 : ℝ) ^ ((j : ℝ) * α) * V {ω | (1 / 2 : ℝ) * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |X ω|}
          = ((2 : ℝ) ^ ((j : ℝ) * α) * l ((2 : ℝ) ^ j) *
              V {ω | (1 / 2 : ℝ) * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |X ω|}) *
              (l ((2 : ℝ) ^ j))⁻¹ := by
            field_simp [hlj.ne']
        _ ≤ B₁ * (C_P * (2 : ℝ) ^ ((j : ℝ) * r)) :=
            mul_le_mul (hB₁ j) (hpot_inv j) (inv_nonneg.mpr hlj.le) hB₁_nn
        _ = B₁ * C_P * (2 : ℝ) ^ ((j : ℝ) * r) := by ring
    have h_T1_bd : (Eh T1).toReal ≤
        1 + (3 / 2 : ℝ) * (B₁ * C_P) * ((2 : ℝ) ^ r - 1)⁻¹ * (2 : ℝ) ^ (((2 + K₀ : ℕ) : ℝ) * r) *
          (2 : ℝ) ^ ((k : ℝ) * r) := by
      have hsum_le : ∑ j ∈ Finset.range (k + 2 + K₀),
          (2 : ℝ) ^ ((j : ℝ) * α) * V {ω | (1 / 2 : ℝ) * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |X ω|} ≤
          (B₁ * C_P) * ((2 : ℝ) ^ r - 1)⁻¹ * (2 : ℝ) ^ (((2 + K₀ : ℕ) : ℝ) * r) *
            (2 : ℝ) ^ ((k : ℝ) * r) := by
        have hpow_sp : (2 : ℝ) ^ (((k + 2 + K₀ : ℕ) : ℝ) * r) =
            (2 : ℝ) ^ (((2 + K₀ : ℕ) : ℝ) * r) * (2 : ℝ) ^ ((k : ℝ) * r) := by
          rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
        calc ∑ j ∈ Finset.range (k + 2 + K₀),
              (2 : ℝ) ^ ((j : ℝ) * α) *
                V {ω | (1 / 2 : ℝ) * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |X ω|}
            ≤ ∑ j ∈ Finset.range (k + 2 + K₀), B₁ * C_P * (2 : ℝ) ^ ((j : ℝ) * r) :=
              Finset.sum_le_sum fun j _ ↦ h_j_bd j
          _ = B₁ * C_P * ∑ j ∈ Finset.range (k + 2 + K₀), (2 : ℝ) ^ ((j : ℝ) * r) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ B₁ * C_P * (((2 : ℝ) ^ r - 1)⁻¹ * (2 : ℝ) ^ (((k + 2 + K₀ : ℕ) : ℝ) * r)) :=
              mul_le_mul_of_nonneg_left (finset_range_pow_two_rpow_sum_le hr _)
                (mul_nonneg hB₁_nn hC_P.le)
          _ = _ := by rw [hpow_sp]; ring
      linarith [h_T1_sum]
    have h_tail_bd : (n : ℝ) ^ α * V {ω | (1 / 2 : ℝ) * (n : ℝ) ^ α < |X ω|} ≤
        2 ^ α * (B₂ * C_P) * (2 : ℝ) ^ ((k : ℝ) * r) := by
      have h2ka_le : (2 : ℝ) ^ ((k : ℝ) * α) ≤ (n : ℝ) ^ α := by
        rw [show (2 : ℝ) ^ ((k : ℝ) * α) = ((2 : ℝ) ^ k) ^ α by
          rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le]]
        exact Real.rpow_le_rpow (by positivity) hk_lo hα.le
      have hna_le : (n : ℝ) ^ α ≤ 2 ^ α * (2 : ℝ) ^ ((k : ℝ) * α) := by
        have h1 : (n : ℝ) ^ α ≤ ((2 : ℝ) ^ (k + 1)) ^ α :=
          Real.rpow_le_rpow hn_pos.le hk_hi.le hα.le
        rw [pow_succ', Real.mul_rpow two_pos.le (by positivity),
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le] at h1
        exact h1
      have hV_mono : V {ω | (1 / 2 : ℝ) * (n : ℝ) ^ α < |X ω|} ≤
          V {ω | (1 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * α) < |X ω|} :=
        hEh.pengUpperCapacity_mono fun ω hω ↦ by
          dsimp only [Set.mem_ofPred_eq] at hω ⊢; nlinarith
      have hlk_pos : 0 < l ((2 : ℝ) ^ k) := hl_pos _ (by positivity)
      calc (n : ℝ) ^ α * V {ω | (1 / 2 : ℝ) * (n : ℝ) ^ α < |X ω|}
          ≤ (2 ^ α * (2 : ℝ) ^ ((k : ℝ) * α)) *
              V {ω | (1 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * α) < |X ω|} :=
            mul_le_mul hna_le hV_mono (hEh.pengUpperCapacity_nonneg _) (by positivity)
        _ = 2 ^ α * ((2 : ℝ) ^ ((k : ℝ) * α) * l ((2 : ℝ) ^ k) *
              V {ω | (1 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * α) < |X ω|}) * (l ((2 : ℝ) ^ k))⁻¹ := by
            field_simp [hlk_pos.ne']
        _ ≤ 2 ^ α * B₂ * (C_P * (2 : ℝ) ^ ((k : ℝ) * r)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hB₂ k) (by positivity))
              (hpot_inv k) (inv_nonneg.mpr hlk_pos.le) (by positivity)
        _ = 2 ^ α * (B₂ * C_P) * (2 : ℝ) ^ ((k : ℝ) * r) := by ring
    have hpow_pref : (n : ℝ) ^ (1 - α) ≤ (2 : ℝ) ^ ((k : ℝ) * (1 - α)) := by
      rw [show (2 : ℝ) ^ ((k : ℝ) * (1 - α)) = ((2 : ℝ) ^ k) ^ (1 - α) by
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le]]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hk_lo (by linarith)
    have hpow_prod : (2 : ℝ) ^ ((k : ℝ) * (1 - α)) * (2 : ℝ) ^ ((k : ℝ) * r) =
        (2 : ℝ) ^ ((k : ℝ) * (1 - α + r)) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    have h_abs_tot : |(Eh X0tr).toReal| ≤ 1 + C_geom * (2 : ℝ) ^ ((k : ℝ) * r) := by
      dsimp only [C_geom]; linarith [habs_le_Eh, h_abs_split, h_T1_bd, h_tail_bd]
    calc (n : ℝ) ^ (1 - α) * |(Eh X0tr).toReal|
        ≤ (2 : ℝ) ^ ((k : ℝ) * (1 - α)) * (1 + C_geom * (2 : ℝ) ^ ((k : ℝ) * r)) :=
          mul_le_mul hpow_pref h_abs_tot (abs_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ ((k : ℝ) * (1 - α)) + C_geom * (2 : ℝ) ^ ((k : ℝ) * (1 - α + r)) := by
          rw [mul_add, mul_one, ← mul_assoc, mul_comm ((2 : ℝ) ^ ((k : ℝ) * (1 - α))) C_geom,
            mul_assoc, hpow_prod]
  have h_lim1 : Filter.Tendsto (fun n : ℕ+ ↦ (2 : ℝ) ^ ((Nat.log 2 (n : ℕ) : ℝ) * (1 - α)))
      Filter.atTop (nhds 0) := by
    refine ((tendsto_rpow_atTop_of_base_lt_one (b := (2 : ℝ) ^ (1 - α))
      (by linarith [Real.rpow_pos_of_pos two_pos (1 - α)])
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_nat_log_two_atTop)).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul two_pos.le, mul_comm]
  have h_lim2 : Filter.Tendsto
      (fun n : ℕ+ ↦ C_geom * (2 : ℝ) ^ ((Nat.log 2 (n : ℕ) : ℝ) * (1 - α + r)))
      Filter.atTop (nhds 0) := by
    have hr_neg : 1 - α + r < 0 := by dsimp only [r]; linarith
    have hbase := (((tendsto_rpow_atTop_of_base_lt_one (b := (2 : ℝ) ^ (1 - α + r))
      (by linarith [Real.rpow_pos_of_pos two_pos (1 - α + r)])
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hr_neg)).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_nat_log_two_atTop)).const_mul C_geom)
    rw [mul_zero] at hbase
    refine hbase.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]; congr 1
    rw [← Real.rpow_mul two_pos.le, mul_comm]
  exact squeeze_zero (fun n ↦ by positivity) hbound_n
    (by simpa only [add_zero] using h_lim1.add h_lim2)

/-- Truncated centering decay at critical scaling `α = 1 / p` for `1 ≤ p < 2`: under `Eh X = 0`
and `Eh (max (|X|^p - c) 0) → 0`, `n^(1 - 1/p) * |(Eh (clamp (n^(1/p)) X)).toReal| → 0`. -/
theorem centering_critical {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} (hEh : IsPengSublinearExpectation 𝓗 Eh) {p : ℝ}
    (hp1 : 1 ≤ p) {X : Ω → ℝ} (hX : X ∈ 𝓗) (hmean : Eh X = 0)
    (htail : Filter.Tendsto (fun c : ℝ ↦ Eh (fun ω ↦ max (|X ω| ^ p - c) 0))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ+ ↦
      (n : ℝ) ^ (1 - 1 / p) *
        |(Eh (fun ω ↦ max (-((n : ℝ) ^ (1 / p))) (min (X ω) ((n : ℝ) ^ (1 / p))))).toReal|)
      Filter.atTop (nhds 0) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hXp_mem := hEh.isPengObservableSpace.abs_rpow_mem hX hp1
  obtain ⟨c₀, hc₀⟩ := ((htail.eventually (Iio_mem_nhds (by simp : (0 : EReal) < 1))).and
    (eventually_ge_atTop (0 : ℝ))).exists
  have hXp_top : Eh (fun ω ↦ |X ω| ^ p) ≠ ⊤ := by
    have htail_mem : (fun ω ↦ max (|X ω| ^ p - c₀) 0) ∈ 𝓗 :=
      hEh.isPengObservableSpace.max_mem
        (hEh.isPengObservableSpace.sub_mem hXp_mem (hEh.isPengObservableSpace.const_mem c₀))
        hEh.isPengObservableSpace.zero_mem
    have hm := hEh.mono hXp_mem
      (hEh.isPengObservableSpace.add_mem htail_mem (hEh.isPengObservableSpace.const_mem c₀))
      fun ω ↦ by
        change |X ω| ^ p ≤ max (|X ω| ^ p - c₀) 0 + c₀; linarith [le_max_left (|X ω| ^ p - c₀) 0]
    rw [show (fun ω ↦ max (|X ω| ^ p - c₀) 0) + (fun _ : Ω ↦ c₀) =
        fun ω ↦ max (|X ω| ^ p - c₀) 0 + c₀ from rfl, hEh.map_add_const htail_mem c₀] at hm
    have hle : Eh (fun ω ↦ |X ω| ^ p) ≤ ((1 + c₀ : ℝ) : EReal) :=
      hm.trans ((add_le_add hc₀.1.le le_rfl).trans_eq (by rw [← EReal.coe_one, ← EReal.coe_add]))
    exact (hle.trans_lt (EReal.coe_lt_top _)).ne
  have habs_le1 := hEh.abs_expectation_le_one_add_abs_rpow hX hp1
  have habs_top : Eh (fun ω ↦ |X ω|) ≠ ⊤ := fun htop ↦ by
    rw [htop] at habs_le1
    have h1 : (1 : EReal) + Eh (fun ω ↦ |X ω| ^ p) = ⊤ := top_le_iff.mp habs_le1
    rw [EReal.add_eq_top_iff] at h1
    exact h1.elim (fun hc ↦ EReal.coe_ne_top 1 (EReal.coe_one.symm ▸ hc.1))
      (fun hc ↦ hXp_top hc.2)
  have hX_fin := (hEh.finite_of_abs_expectation_ne_top hX habs_top).1
  have htail_half_lim : Filter.Tendsto
      (fun n : ℕ+ ↦ (Eh (fun ω ↦ max (|X ω| ^ p - (n : ℝ) / 2) 0)).toReal)
      Filter.atTop (nhds 0) := by
    refine tendsto_toReal_zero_of_nonneg (fun n ↦ hEh.nonneg_of_nonneg
      (hEh.isPengObservableSpace.max_mem
        (hEh.isPengObservableSpace.sub_mem hXp_mem (hEh.isPengObservableSpace.const_mem _))
        hEh.isPengObservableSpace.zero_mem)
      fun _ ↦ le_max_right _ _) ?_
    refine htail.comp ?_
    exact (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨⟨Nat.ceil b + 1, Nat.succ_pos _⟩, fun n hn ↦ by
        have hn' : Nat.ceil b + 1 ≤ (n : ℕ) := hn
        exact (Nat.le_ceil b).trans
          (by exact_mod_cast (by omega : Nat.ceil b ≤ (n : ℕ)))⟩)).atTop_div_const
      two_pos
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_)
    (by simpa only [mul_zero] using htail_half_lim.const_mul 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hna_pos : 0 < (n : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos hn_pos _
  let X0tr : Ω → ℝ := fun ω ↦ max (-((n : ℝ) ^ (1 / p))) (min (X ω) ((n : ℝ) ^ (1 / p)))
  have hX0tr_mem : X0tr ∈ 𝓗 :=
    hEh.isPengObservableSpace.comp_one hX (isPengBoundedLip_clamp _).isPengLocalLip
  have hX0tr_bdd : ∀ ω, |X0tr ω| ≤ (n : ℝ) ^ (1 / p) := fun ω ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hX0tr_fin := hEh.eq_coe_toReal_of_abs_le_const hX0tr_mem hX0tr_bdd
  let T : Ω → ℝ := fun ω ↦ max (|X ω| ^ p - (n : ℝ) / 2) 0
  have hT_mem : T ∈ 𝓗 := hEh.isPengObservableSpace.max_mem
    (hEh.isPengObservableSpace.sub_mem hXp_mem (hEh.isPengObservableSpace.const_mem _))
    hEh.isPengObservableSpace.zero_mem
  have hT_nn : ∀ ω, 0 ≤ T ω := fun _ ↦ le_max_right _ _
  have hT_top : Eh T ≠ ⊤ := by
    have hm := hEh.mono hT_mem hXp_mem fun ω ↦ by
      dsimp only [T]; exact max_le (sub_le_self _ (div_nonneg hn_pos.le two_pos.le))
        (Real.rpow_nonneg (abs_nonneg _) p)
    exact (hm.trans_lt (lt_top_iff_ne_top.mpr hXp_top)).ne
  have hT_bot : Eh T ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le (hEh.nonneg_of_nonneg hT_mem hT_nn)).ne'
  have hpt : (fun ω ↦ |X0tr ω - X ω|) ≤ fun ω ↦ 2 * (n : ℝ) ^ ((1 - p) / p) * T ω := fun ω ↦ by
    change |X0tr ω - X ω| ≤ 2 * (n : ℝ) ^ ((1 - p) / p) * T ω
    rw [abs_sub_comm, abs_sub_clamp_eq_max hna_pos.le]
    rcases le_or_gt |X ω| ((n : ℝ) ^ (1 / p)) with hle | hlt
    · rw [max_eq_right (sub_nonpos.mpr hle)]
      exact mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hn_pos.le _)) (hT_nn ω)
    · rw [max_eq_left (sub_nonneg.mpr hlt.le)]
      have hnp_lt : (n : ℝ) < |X ω| ^ p := by
        calc (n : ℝ) = ((n : ℝ) ^ (1 / p)) ^ p := by
              rw [← Real.rpow_mul hn_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
          _ < |X ω| ^ p := Real.rpow_lt_rpow hna_pos.le hlt hp0
      have hXp_le_T : |X ω| ^ p ≤ 2 * T ω := by
        have h1 : |X ω| ^ p ≤ 2 * (|X ω| ^ p - (n : ℝ) / 2) := by linarith
        exact h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)
      have h1 : 1 ≤ (n : ℝ) ^ ((1 - p) / p) * |X ω| ^ (p - 1) := by
        rw [show (n : ℝ) ^ ((1 - p) / p) = ((n : ℝ) ^ (1 / p)) ^ (-(p - 1)) by
            rw [← Real.rpow_mul hn_pos.le]; congr 1; ring,
          Real.rpow_neg hna_pos.le, ← Real.inv_rpow hna_pos.le,
          ← Real.mul_rpow (inv_nonneg.mpr hna_pos.le) (abs_nonneg _), inv_mul_eq_div]
        exact Real.one_le_rpow ((one_le_div hna_pos).mpr hlt.le) (sub_nonneg.mpr hp1)
      have h2 : |X ω| ≤ (n : ℝ) ^ ((1 - p) / p) * |X ω| ^ p := by
        calc |X ω| = 1 * |X ω| := (one_mul _).symm
          _ ≤ ((n : ℝ) ^ ((1 - p) / p) * |X ω| ^ (p - 1)) * |X ω| :=
              mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ = (n : ℝ) ^ ((1 - p) / p) * |X ω| ^ p := by
              rw [mul_assoc, ← Real.rpow_add_one (hna_pos.trans hlt).ne']; ring_nf
      calc |X ω| - (n : ℝ) ^ (1 / p) ≤ |X ω| := sub_le_self _ hna_pos.le
        _ ≤ (n : ℝ) ^ ((1 - p) / p) * |X ω| ^ p := h2
        _ ≤ (n : ℝ) ^ ((1 - p) / p) * (2 * T ω) :=
            mul_le_mul_of_nonneg_left hXp_le_T (Real.rpow_nonneg hn_pos.le _)
        _ = 2 * (n : ℝ) ^ ((1 - p) / p) * T ω := by ring
  have hdiff_mem : (fun ω ↦ |X0tr ω - X ω|) ∈ 𝓗 := by
    simpa only [Pi.sub_apply] using
      hEh.isPengObservableSpace.abs_mem (hEh.isPengObservableSpace.sub_mem hX0tr_mem hX)
  have hm_top_le : Eh (fun ω ↦ |X0tr ω - X ω|) ≤
      ((2 * (n : ℝ) ^ ((1 - p) / p) * (Eh T).toReal : ℝ) : EReal) := by
    have hm := hEh.mono hdiff_mem (hEh.isPengObservableSpace.smul_mem _ hT_mem) hpt
    rwa [hEh.map_smul_of_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hn_pos.le _)) hT_mem,
      ← EReal.coe_toReal hT_top hT_bot, ← EReal.coe_mul] at hm
  have hdiff_top : Eh (fun ω ↦ |X0tr ω - X ω|) ≠ ⊤ :=
    (hm_top_le.trans_lt (EReal.coe_lt_top _)).ne
  have hsub := hEh.abs_sub_toReal_le hX0tr_mem hX
    (by rw [← hX0tr_fin.1]; exact EReal.coe_ne_top _)
    (by rw [← hX0tr_fin.1]; exact EReal.coe_ne_bot _)
    hX_fin.1 hX_fin.2 hdiff_top
  rw [hmean, EReal.toReal_zero, sub_zero] at hsub
  have hdiff_bot : Eh (fun ω ↦ |X0tr ω - X ω|) ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le
    (hEh.nonneg_of_nonneg hdiff_mem fun _ ↦ abs_nonneg _)).ne'
  have hm : (Eh (fun ω ↦ |X0tr ω - X ω|)).toReal ≤
      2 * (n : ℝ) ^ ((1 - p) / p) * (Eh T).toReal := by
    rwa [← EReal.coe_toReal hdiff_top hdiff_bot, EReal.coe_le_coe_iff] at hm_top_le
  have hexp0 : 1 - 1 / p + (1 - p) / p = 0 := by field_simp [hp0.ne']; ring
  have hpow : (n : ℝ) ^ (1 - 1 / p) * (n : ℝ) ^ ((1 - p) / p) = 1 := by
    rw [← Real.rpow_add hn_pos, hexp0, Real.rpow_zero]
  calc (n : ℝ) ^ (1 - 1 / p) * |(Eh X0tr).toReal|
      ≤ (n : ℝ) ^ (1 - 1 / p) * (2 * (n : ℝ) ^ ((1 - p) / p) * (Eh T).toReal) :=
        mul_le_mul_of_nonneg_left (hsub.trans hm) (Real.rpow_nonneg hn_pos.le _)
    _ = 2 * ((n : ℝ) ^ (1 - 1 / p) * (n : ℝ) ^ ((1 - p) / p)) * (Eh T).toReal := by ring
    _ = 2 * (Eh T).toReal := by rw [hpow, mul_one]


end CenteringRegimes

end Papers.arxiv_2312_08781
