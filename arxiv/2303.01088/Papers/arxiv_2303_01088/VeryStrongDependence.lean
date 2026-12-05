module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijun Ning, Zhongquan Tan, "The asymptotic
   relation between the first crossing point and the last exit time of Gaussian order statistics
   sequences", arXiv:2303.01088, https://arxiv.org/abs/2303.01088. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01088.Defs
public import Papers.arxiv_2303_01088.EquicorrelatedLimits
public import Papers.arxiv_2303_01088.VeryStrongTruncation
public import Papers.arxiv_2303_01088.VeryStrongUpperBound
public import PaperLib.Probability.Gaussian.OrderStatSlepian
public import PaperLib.Probability.Gaussian.PolyaKernel
import Papers.arxiv_2303_01088.StrongDependence
import PaperLib.Probability.Gaussian.OrderStatComparison
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# Very Strongly Dependent Gaussian Sequences, Counterexample, and Non-Vacuity Witnesses

This file completes the formalization of Ning and Tan, *"The asymptotic relation between the first
crossing point and the last exit time of Gaussian order statistics sequences"*
(`arXiv:2303.01088v1`), under standard Lean axioms (`0` megatheorems, `0` `sorry`):

* `theorem_2_3_of_mul_log` and `theorem_2_3`: **Theorem 2.3**, establishing the joint convergence
  of `(Υ_β(X), τ_β(X))` to `Φ(min x y)` in the very strong dependence regime where `r` is convex,
  `r n → 0`, and `(r n * log n)⁻¹ → 0` is eventually antitone (guarded by eventual positivity
  `∀ᶠ n, 0 < r n` to avoid Lean's totalized `0⁻¹ = 0`). The lower bound uses Slepian's lemma
  against an equicorrelated Gaussian process at lag bound `r (M_β)` covering both the negative and
  positive windows (repairing the source argument that cited `r_i ≥ ρ_β` only for `i ≤ β⁻¹`).
* `lemma_3_6_literal_counterexample`: counterexample proving that the literal statement of Lemma
  3.6 in the source manuscript (which has `x` in both arguments of the first probability and `x, y`
  in the second) is false for `x = 1`, `y = 0`.
* `nonvacuity_theorem_2_1`, `nonvacuity_theorem_2_2`, `nonvacuity_theorem_2_3`,
  `nonvacuity_corollary_2_1`, and `nonvacuity_lemma_3_1`: non-vacuity and nontriviality witnesses
  for all main theorems, the corollary, and the Gaussian array comparison lemma.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_01088

public section

/-! ### 1. Finite Floor Windows, Lag Bounds, and Threshold Comparison -/

private theorem tendsto_log_inv_nhdsGT_vsd :
    Tendsto (fun β : ℝ ↦ Real.log β⁻¹) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

private theorem tendsto_floor_inv_atTop_vsd :
    Tendsto (fun β : ℝ ↦ ⌊β⁻¹⌋₊) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]; intro N
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually_ge_atTop (N : ℝ)] with β hβ
  exact Nat.le_floor hβ

private noncomputable def negFloorWindowFinset (β ux : ℝ) : Finset ℤ :=
  Finset.Ico (⌊-ux - (⌊β⁻¹⌋₊ : ℝ)⌋ + 1) (⌊-ux⌋ + 1)

private noncomputable def posFloorWindowFinset (β uy : ℝ) : Finset ℤ :=
  Finset.Ico ⌈uy⌉ ⌈uy + (⌊β⁻¹⌋₊ : ℝ)⌉

private theorem floor_window_finsets_spec {Ω : Type*} {β ux uy : ℝ}
    (hβ : 0 < β) (hux : 0 < ux) (huy : 0 < uy) (Y : ℤ → Ω → ℝ) :
    let In := negFloorWindowFinset β ux
    let Ip := posFloorWindowFinset β uy
    Disjoint In Ip ∧
    (∀ i ∈ In, i < 0 ∧ ux ≤ (i.natAbs : ℝ) ∧ -β * (i : ℝ) = β * (i.natAbs : ℝ) ∧
      ⌈ux⌉₊ ≤ i.natAbs ∧ ux + ((i.natAbs - ⌈ux⌉₊ : ℕ) : ℝ) ≤ (i.natAbs : ℝ)) ∧
    (∀ j ∈ Ip, 0 < j ∧ uy ≤ (j.natAbs : ℝ) ∧ β * (j : ℝ) = β * (j.natAbs : ℝ) ∧
      ⌈uy⌉₊ ≤ j.natAbs ∧ uy + ((j.natAbs - ⌈uy⌉₊ : ℕ) : ℝ) ≤ (j.natAbs : ℝ)) ∧
    Set.InjOn (fun i : ℤ ↦ i.natAbs - ⌈ux⌉₊) (In : Set ℤ) ∧
    Set.InjOn (fun j : ℤ ↦ j.natAbs - ⌈uy⌉₊) (Ip : Set ℤ) ∧
    negFloorWindowEvent β ux Y ∩ posFloorWindowEvent β uy Y =
      ⋂ i ∈ In ∪ Ip, {ω | Y i ω ≤ β * (i.natAbs : ℝ)} ∧
    (∀ i ∈ In ∪ Ip, ∀ j ∈ In ∪ Ip,
      (i - j).natAbs ≤ ⌈ux + uy + 2 * β⁻¹⌉₊ + ⌊β⁻¹⌋₊ + 2) := by
  intro In Ip
  have hmem_neg : ∀ i : ℤ, i ∈ In ↔ -ux - (⌊β⁻¹⌋₊ : ℝ) < (i : ℝ) ∧ (i : ℝ) ≤ -ux := fun i ↦ by
    dsimp only [In, negFloorWindowFinset]
    rw [Finset.mem_Ico, Int.add_one_le_iff, Int.lt_add_one_iff, Int.floor_lt, Int.le_floor]
  have hmem_pos : ∀ j : ℤ, j ∈ Ip ↔ uy ≤ (j : ℝ) ∧ (j : ℝ) < uy + (⌊β⁻¹⌋₊ : ℝ) := fun j ↦ by
    dsimp only [Ip, posFloorWindowFinset]; rw [Finset.mem_Ico, Int.ceil_le, Int.lt_ceil]
  have hneg_props : ∀ i ∈ In, i < 0 ∧ ux ≤ (i.natAbs : ℝ) ∧ -β * (i : ℝ) = β * (i.natAbs : ℝ) ∧
      ⌈ux⌉₊ ≤ i.natAbs ∧ ux + ((i.natAbs - ⌈ux⌉₊ : ℕ) : ℝ) ≤ (i.natAbs : ℝ) := fun i hi ↦ by
    have ⟨_, hle⟩ := (hmem_neg i).mp hi
    have hi_neg : i < 0 := by exact_mod_cast (lt_of_le_of_lt hle (neg_lt_zero.mpr hux))
    have hi_eq : -(i.natAbs : ℤ) = i := by omega
    have hi_r : -((i.natAbs : ℕ) : ℝ) = (i : ℝ) := by exact_mod_cast hi_eq
    have hux_le : ux ≤ (i.natAbs : ℝ) := by linarith
    have hceil : ⌈ux⌉₊ ≤ i.natAbs := Nat.ceil_le.mpr hux_le
    have hsub : ((i.natAbs - ⌈ux⌉₊ : ℕ) : ℝ) = (i.natAbs : ℝ) - (⌈ux⌉₊ : ℝ) := Nat.cast_sub hceil
    exact ⟨hi_neg, hux_le, by rw [← hi_r]; ring, hceil, by linarith [Nat.le_ceil ux]⟩
  have hpos_props : ∀ j ∈ Ip, 0 < j ∧ uy ≤ (j.natAbs : ℝ) ∧ β * (j : ℝ) = β * (j.natAbs : ℝ) ∧
      ⌈uy⌉₊ ≤ j.natAbs ∧ uy + ((j.natAbs - ⌈uy⌉₊ : ℕ) : ℝ) ≤ (j.natAbs : ℝ) := fun j hj ↦ by
    have ⟨hge, _⟩ := (hmem_pos j).mp hj
    have hj_pos : 0 < j := by exact_mod_cast (lt_of_lt_of_le huy hge)
    have hj_eq : (j.natAbs : ℤ) = j := by omega
    have hj_r : (j.natAbs : ℝ) = (j : ℝ) := by rw [← Int.cast_natCast, hj_eq]
    have huy_le : uy ≤ (j.natAbs : ℝ) := by linarith
    have hceil : ⌈uy⌉₊ ≤ j.natAbs := Nat.ceil_le.mpr huy_le
    have hsub : ((j.natAbs - ⌈uy⌉₊ : ℕ) : ℝ) = (j.natAbs : ℝ) - (⌈uy⌉₊ : ℝ) := Nat.cast_sub hceil
    exact ⟨hj_pos, huy_le, by rw [hj_r], hceil, by linarith [Nat.le_ceil uy]⟩
  have hdisj : Disjoint In Ip := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    have h1 := (hneg_props k hk1).1; have h2 := (hpos_props k hk2).1; omega
  have hinj_neg : Set.InjOn (fun i : ℤ ↦ i.natAbs - ⌈ux⌉₊) (In : Set ℤ) := fun a ha b hb hab ↦ by
    have ha' := hneg_props a ha; have hb' := hneg_props b hb; dsimp only at hab; omega
  have hinj_pos : Set.InjOn (fun j : ℤ ↦ j.natAbs - ⌈uy⌉₊) (Ip : Set ℤ) := fun a ha b hb hab ↦ by
    have ha' := hpos_props a ha; have hb' := hpos_props b hb; dsimp only at hab; omega
  have hinter : negFloorWindowEvent β ux Y ∩ posFloorWindowEvent β uy Y =
      ⋂ i ∈ In ∪ Ip, {ω | Y i ω ≤ β * (i.natAbs : ℝ)} := by
    ext ω
    simp only [Set.mem_inter_iff, mem_negFloorWindowEvent_iff, mem_posFloorWindowEvent_iff,
      Set.mem_iInter, Finset.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩ k (hk | hk)
      · rw [← (hneg_props k hk).2.2.1]; exact h1 k ((hmem_neg k).mp hk).1 ((hmem_neg k).mp hk).2
      · rw [← (hpos_props k hk).2.2.1]; exact h2 k ((hmem_pos k).mp hk).1 ((hmem_pos k).mp hk).2
    · intro h; refine ⟨fun i hi1 hi2 ↦ ?_, fun j hj1 hj2 ↦ ?_⟩
      · have hi : i ∈ In := (hmem_neg i).mpr ⟨hi1, hi2⟩
        simpa only [(hneg_props i hi).2.2.1] using h i (Or.inl hi)
      · have hj : j ∈ Ip := (hmem_pos j).mpr ⟨hj1, hj2⟩
        simpa only [(hpos_props j hj).2.2.1] using h j (Or.inr hj)
  have hlag : ∀ i ∈ In ∪ Ip, ∀ j ∈ In ∪ Ip,
      (i - j).natAbs ≤ ⌈ux + uy + 2 * β⁻¹⌉₊ + ⌊β⁻¹⌋₊ + 2 := by
    have hfl0 : (0 : ℝ) ≤ (⌊β⁻¹⌋₊ : ℝ) := Nat.cast_nonneg _
    have hbounds : ∀ k ∈ In ∪ Ip,
        -ux - (⌊β⁻¹⌋₊ : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ uy + (⌊β⁻¹⌋₊ : ℝ) := fun k hk ↦ by
      rcases Finset.mem_union.mp hk with hk1 | hk2
      · have := (hmem_neg k).mp hk1; exact ⟨this.1.le, by linarith⟩
      · have := (hmem_pos k).mp hk2; exact ⟨by linarith, this.2.le⟩
    intro i hi j hj
    have hi' := hbounds i hi; have hj' := hbounds j hj
    have hfl : (⌊β⁻¹⌋₊ : ℝ) ≤ β⁻¹ := Nat.floor_le (inv_nonneg.mpr hβ.le)
    have habs : ((i - j).natAbs : ℝ) ≤ ux + uy + 2 * β⁻¹ := by
      have hc : ((i - j).natAbs : ℝ) = |(i : ℝ) - (j : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
      rw [hc, abs_le]; constructor <;> linarith
    have hceil_le : (i - j).natAbs ≤ ⌈ux + uy + 2 * β⁻¹⌉₊ :=
      Nat.cast_le.mp (habs.trans (Nat.le_ceil _))
    omega
  exact ⟨hdisj, hneg_props, hpos_props, hinj_neg, hinj_pos, hinter, hlag⟩

private noncomputable def lagBound (r : ℕ → ℝ) (x y β : ℝ) : ℕ :=
  ⌈uStrongSeq r β x + uStrongSeq r β y + 2 * β⁻¹⌉₊ + ⌊β⁻¹⌋₊ + 2

private noncomputable def rhoLag (r : ℕ → ℝ) (x y β : ℝ) : ℝ := r (lagBound r x y β)

private theorem tendsto_lagBound_atTop (r : ℕ → ℝ) (x y : ℝ) :
    Tendsto (lagBound r x y) (𝓝[>] 0) atTop :=
  tendsto_atTop_mono (fun β ↦ by dsimp only [lagBound]; omega) tendsto_floor_inv_atTop_vsd

private theorem tendsto_rhoLag_zero {r : ℕ → ℝ} (hr0 : Tendsto r atTop (𝓝 0)) (x y : ℝ) :
    Tendsto (rhoLag r x y) (𝓝[>] 0) (𝓝 0) :=
  hr0.comp (tendsto_lagBound_atTop r x y)

private theorem eventually_rhoLag_pos {r : ℕ → ℝ}
    (hlog_top : Tendsto (fun n : ℕ ↦ r n * Real.log n) atTop atTop) (x y : ℝ) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 < rhoLag r x y β :=
  (tendsto_lagBound_atTop r x y).eventually <| by
    filter_upwards [hlog_top.eventually_gt_atTop 0, eventually_ge_atTop 2] with n hn h2
    exact pos_of_mul_pos_left hn (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).le

private theorem eventually_lagBound_le {r : ℕ → ℝ} (hr0 : Tendsto r atTop (𝓝 0)) (x y : ℝ) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ), (lagBound r x y β : ℝ) ≤ 16 * β⁻¹ * Real.log β⁻¹ := by
  have hρ0 := tendsto_rhoFloor_zero hr0
  have hid : Tendsto (fun β : ℝ ↦ β) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hsqrtρ_rem : ∀ᶠ β in 𝓝[>] (0 : ℝ), |Real.sqrt (rhoFloor r β) * (x + y)| ≤ 1 := by
    have hs : Tendsto (fun β : ℝ ↦ Real.sqrt (rhoFloor r β)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hρ0
    have ha : Tendsto (fun β : ℝ ↦ |Real.sqrt (rhoFloor r β) * (x + y)|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hs.mul (tendsto_const_nhds (x := x + y))).abs
    exact ha.eventually (Iic_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin,
    hid.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    tendsto_log_inv_nhdsGT_vsd.eventually_ge_atTop 4,
    (tendsto_normB_div_sqrt_two_log hρ0).eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    hsqrtρ_rem] with β (hβ : 0 < β) hβ_half hL4 hBrat hrem
  set L : ℝ := Real.log β⁻¹
  have hL_pos : 0 < L := by linarith
  have hB_le : normB 1 1 β (rhoFloor r β) ≤ 2 * Real.sqrt (2 * L) :=
    ((div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))).mp hBrat).le
  have hsqrt2L : Real.sqrt (2 * L) ≤ L := by rw [Real.sqrt_le_left hL_pos.le]; nlinarith
  have huxy : uStrongSeq r β x + uStrongSeq r β y =
      (2 * normB 1 1 β (rhoFloor r β) + Real.sqrt (rhoFloor r β) * (x + y)) * β⁻¹ := by
    simp only [uStrongSeq_apply, normUStrongFull_apply, Nat.cast_one, inv_one, mul_one]; ring
  have hu_sum : uStrongSeq r β x + uStrongSeq r β y ≤ (4 * L + 1) * β⁻¹ :=
    huxy ▸ mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hrem).2]) (inv_nonneg.mpr hβ.le)
  have hceil : (⌈uStrongSeq r β x + uStrongSeq r β y + 2 * β⁻¹⌉₊ : ℝ) ≤
      uStrongSeq r β x + uStrongSeq r β y + 2 * β⁻¹ + 1 := by
    rcases le_or_gt (uStrongSeq r β x + uStrongSeq r β y + 2 * β⁻¹) 0 with h0 | h0
    · rw [Nat.ceil_eq_zero.mpr h0, Nat.cast_zero]
      have hB_nn : 0 ≤ normB 1 1 β (rhoFloor r β) := by rw [normB_apply, normA_def]; positivity
      nlinarith [(abs_le.mp hrem).1, inv_pos.mpr hβ]
    · exact (Nat.ceil_lt_add_one h0.le).le
  have hfloor : (⌊β⁻¹⌋₊ : ℝ) ≤ β⁻¹ := Nat.floor_le (inv_nonneg.mpr hβ.le)
  have h1_le_inv : (1 : ℝ) ≤ β⁻¹ := (one_le_inv₀ hβ).mpr (by linarith)
  dsimp only [lagBound]; push_cast
  have hinv_pos : 0 < β⁻¹ := inv_pos.mpr hβ
  have h3_le : (3 : ℝ) ≤ 3 * β⁻¹ * L := by nlinarith
  have h7_le : 7 * β⁻¹ ≤ 7 * β⁻¹ * L := by nlinarith
  nlinarith

private theorem tendsto_log_div_sqrt_zero :
    Tendsto (fun y : ℝ ↦ Real.log y / Real.sqrt y) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ ↦ 2 * (Real.log (Real.sqrt y) / Real.sqrt y)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp Real.tendsto_sqrt_atTop)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [Real.log_sqrt hy.le]; ring

private theorem eventually_rhoFloor_rhoLag_bounds {r : ℕ → ℝ}
    (hconv : IsConvexSeq r) (hr0 : Tendsto r atTop (𝓝 0))
    (hlog_top : Tendsto (fun n : ℕ ↦ r n * Real.log n) atTop atTop)
    (hmono : ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n → r m * Real.log m ≤ r n * Real.log n)
    (x y : ℝ) :
    let η : ℝ → ℝ := fun β ↦ 2 * Real.log (32 * Real.log β⁻¹) / Real.log β⁻¹
    Tendsto η (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun β ↦ η β * Real.sqrt (Real.log β⁻¹)) (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ β in 𝓝[>] (0 : ℝ),
      0 < rhoLag r x y β ∧ rhoLag r x y β ≤ rhoFloor r β ∧ rhoFloor r β < 1 / 2 ∧
      rhoFloor r β ≤ rhoLag r x y β * (1 + η β) ∧
      rhoFloor r β - rhoLag r x y β ≤ rhoLag r x y β * η β ∧
      1 ≤ rhoFloor r β / rhoLag r x y β ∧ rhoFloor r β / rhoLag r x y β ≤ 1 + η β := by
  intro η
  have hanti := hconv.antitone_of_tendsto_zero hr0
  rcases hmono with ⟨N_mono, hmono⟩
  have hid : Tendsto (fun β : ℝ ↦ β) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hη_zero : Tendsto η (𝓝[>] 0) (𝓝 0) := by
    have hsum : Tendsto (fun β ↦
        2 * (Real.log 32 / Real.log β⁻¹ + Real.log (Real.log β⁻¹) / Real.log β⁻¹))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := Real.log 32)).div_atTop tendsto_log_inv_nhdsGT_vsd
      have h2 := (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
        Tendsto (fun z : ℝ ↦ Real.log z / z) atTop (𝓝 0)).comp tendsto_log_inv_nhdsGT_vsd
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (h1.add h2)
    refine hsum.congr' ?_
    filter_upwards [tendsto_log_inv_nhdsGT_vsd.eventually_gt_atTop 0] with β hL
    dsimp only [η]; rw [Real.log_mul (by norm_num) hL.ne']; ring
  have hη_sqrt : Tendsto (fun β ↦ η β * Real.sqrt (Real.log β⁻¹)) (𝓝[>] 0) (𝓝 0) := by
    have hsum : Tendsto (fun β ↦
        2 * (Real.log 32 / Real.sqrt (Real.log β⁻¹) +
          Real.log (Real.log β⁻¹) / Real.sqrt (Real.log β⁻¹))) (𝓝[>] 0) (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := Real.log 32)).div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_log_inv_nhdsGT_vsd)
      have h2 := tendsto_log_div_sqrt_zero.comp tendsto_log_inv_nhdsGT_vsd
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (h1.add h2)
    refine hsum.congr' ?_
    filter_upwards [tendsto_log_inv_nhdsGT_vsd.eventually_gt_atTop 0] with β hL
    dsimp only [η]; rw [Real.log_mul (by norm_num) hL.ne']
    have hsne := (Real.sqrt_pos.mpr hL).ne'
    have h1 : 2 * (Real.log 32 / Real.sqrt (Real.log β⁻¹) +
        Real.log (Real.log β⁻¹) / Real.sqrt (Real.log β⁻¹)) =
        (2 * (Real.log 32 + Real.log (Real.log β⁻¹)) /
          (Real.sqrt (Real.log β⁻¹) * Real.sqrt (Real.log β⁻¹))) *
          Real.sqrt (Real.log β⁻¹) := by field_simp [hsne]
    rwa [Real.mul_self_sqrt hL.le] at h1
  refine ⟨hη_zero, hη_sqrt, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    hid.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    tendsto_log_inv_nhdsGT_vsd.eventually_ge_atTop 4,
    tendsto_floor_inv_atTop_vsd.eventually_ge_atTop (max N_mono 2),
    eventually_rhoLag_pos hlog_top x y,
    (tendsto_rhoFloor_zero hr0).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_lagBound_le hr0 x y]
    with β (hβ : 0 < β) hβ_half hL4 hm_ge hρ'p hρ_half hM_le
  set L : ℝ := Real.log β⁻¹; set m : ℕ := ⌊β⁻¹⌋₊; set M : ℕ := lagBound r x y β
  set ρ : ℝ := rhoFloor r β; set ρ' : ℝ := rhoLag r x y β
  have hL_pos : 0 < L := by linarith
  have hmN : N_mono ≤ m := le_trans (le_max_left _ _) hm_ge
  have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm_ge
  have hmM : m ≤ M := by dsimp only [M, lagBound]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hρ'le : ρ' ≤ ρ := by dsimp only [ρ', rhoLag, ρ]; rw [rhoFloor_apply]; exact hanti hmM
  have hm_ge_half : β⁻¹ / 2 ≤ (m : ℝ) := by
    have := Nat.lt_floor_add_one β⁻¹
    have : (2 : ℝ) < β⁻¹ := by rw [lt_inv_comm₀ two_pos hβ]; linarith
    linarith
  have hlogm_ge : L / 2 ≤ Real.log (m : ℝ) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [← Real.exp_le_exp, Real.exp_log two_pos]; linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 := Real.log_le_log (by positivity) hm_ge_half
    rw [Real.log_div (inv_pos.mpr hβ).ne' two_ne_zero] at h1; linarith
  have hlogm_pos : 0 < Real.log (m : ℝ) := by linarith
  have hrat_le : (M : ℝ) / (m : ℝ) ≤ 32 * L := by
    rw [div_le_iff₀ hm_pos]
    calc (M : ℝ) ≤ 16 * β⁻¹ * L := hM_le
      _ = 32 * L * (β⁻¹ / 2) := by ring
      _ ≤ 32 * L * (m : ℝ) := by gcongr
  have hlogM_le : Real.log (M : ℝ) ≤ Real.log (m : ℝ) * (1 + η β) := by
    have hdiv_log : Real.log ((M : ℝ) / (m : ℝ)) ≤ Real.log (32 * L) :=
      Real.log_le_log (div_pos hM_pos hm_pos) hrat_le
    rw [Real.log_div hM_pos.ne' hm_pos.ne'] at hdiv_log
    have hratio : Real.log ((M : ℝ) / (m : ℝ)) / Real.log (m : ℝ) ≤ η β := by
      have hlog32_nn : 0 ≤ Real.log (32 * L) := Real.log_nonneg (by linarith)
      rw [Real.log_div hM_pos.ne' hm_pos.ne']
      calc (Real.log (M : ℝ) - Real.log (m : ℝ)) / Real.log (m : ℝ)
          ≤ Real.log (32 * L) / Real.log (m : ℝ) := div_le_div_of_nonneg_right hdiv_log hlogm_pos.le
        _ ≤ Real.log (32 * L) / (L / 2) :=
          div_le_div_of_nonneg_left hlog32_nn (by linarith) hlogm_ge
        _ = η β := by dsimp only [η]; ring
    have hmul := mul_le_mul_of_nonneg_left hratio hlogm_pos.le
    rw [mul_div_cancel₀ _ hlogm_pos.ne', Real.log_div hM_pos.ne' hm_pos.ne'] at hmul; linarith
  have hmono_ineq : ρ * Real.log (m : ℝ) ≤ ρ' * Real.log (M : ℝ) := by
    dsimp only [ρ, ρ', rhoLag]; rw [rhoFloor_apply]; exact hmono m M hmN hmM
  have hρ_le : ρ ≤ ρ' * (1 + η β) := by
    have h1 : ρ * Real.log (m : ℝ) ≤ ρ' * (1 + η β) * Real.log (m : ℝ) :=
      hmono_ineq.trans (by have := mul_le_mul_of_nonneg_left hlogM_le hρ'p.le; linarith)
    exact le_of_mul_le_mul_right h1 hlogm_pos
  exact ⟨hρ'p, hρ'le, hρ_half, hρ_le, by linarith, (one_le_div hρ'p).mpr hρ'le,
    (div_le_iff₀ hρ'p).mpr (by linarith)⟩

private theorem tendsto_rhoLag_mul_log_atTop {r : ℕ → ℝ}
    (hconv : IsConvexSeq r) (hr0 : Tendsto r atTop (𝓝 0))
    (hlog_top : Tendsto (fun n : ℕ ↦ r n * Real.log n) atTop atTop)
    (hmono : ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n → r m * Real.log m ≤ r n * Real.log n)
    (x y : ℝ) :
    Tendsto (fun β : ℝ ↦ rhoLag r x y β * Real.log β⁻¹) (𝓝[>] 0) atTop := by
  have ⟨hη0, _, hbounds⟩ := eventually_rhoFloor_rhoLag_bounds hconv hr0 hlog_top hmono x y
  refine tendsto_atTop_mono' _ ?_
    ((tendsto_rhoFloor_mul_log_atTop hconv hr0 hlog_top).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hbounds, hη0.eventually (Iic_mem_nhds zero_lt_one),
    tendsto_log_inv_nhdsGT_vsd.eventually_ge_atTop 0]
    with β ⟨hρ'p, _, _, hρ_le, _⟩ hη1 hL0
  have hη1' : 1 + 2 * Real.log (32 * Real.log β⁻¹) / Real.log β⁻¹ ≤ 2 := by
    change 2 * Real.log (32 * Real.log β⁻¹) / Real.log β⁻¹ ≤ 1 at hη1; linarith
  have h1 : rhoFloor r β ≤ 2 * rhoLag r x y β :=
    hρ_le.trans ((mul_le_mul_of_nonneg_left hη1' hρ'p.le).trans_eq (by ring))
  change (1 / 2 : ℝ) * (rhoFloor r β * Real.log β⁻¹) ≤ rhoLag r x y β * Real.log β⁻¹
  nlinarith

private theorem normB_sub_le_vsd {β ρ ρ' : ℝ} (hβ : 0 < β) (hL4 : 4 ≤ Real.log β⁻¹)
    (hρ0 : 0 < ρ) (hρρ' : ρ ≤ ρ') (hρ'half : ρ' < 1 / 2)
    (hsq1 : (normA 1 1 (β / Real.sqrt (1 - ρ))) ^ 2 =
      (2 / ((1 : ℕ) : ℝ)) * (Real.log (β / Real.sqrt (1 - ρ))⁻¹ -
        ((((1 : ℕ) : ℝ) + 1) / 2) *
          Real.log ((2 / ((1 : ℕ) : ℝ)) * Real.log (β / Real.sqrt (1 - ρ))⁻¹) +
        Real.log ((Nat.choose 1 1 : ℝ) * ((1 : ℕ) : ℝ)⁻¹ * (2 * Real.pi) ^ (-((1 : ℕ) : ℝ) / 2))))
    (hsq2 : (normA 1 1 (β / Real.sqrt (1 - ρ'))) ^ 2 =
      (2 / ((1 : ℕ) : ℝ)) * (Real.log (β / Real.sqrt (1 - ρ'))⁻¹ -
        ((((1 : ℕ) : ℝ) + 1) / 2) *
          Real.log ((2 / ((1 : ℕ) : ℝ)) * Real.log (β / Real.sqrt (1 - ρ'))⁻¹) +
        Real.log ((Nat.choose 1 1 : ℝ) * ((1 : ℕ) : ℝ)⁻¹ * (2 * Real.pi) ^ (-((1 : ℕ) : ℝ) / 2))))
    (hB'_ge : Real.sqrt (Real.log β⁻¹) ≤ normB 1 1 β ρ') :
    normB 1 1 β ρ - normB 1 1 β ρ' ≤ 3 * (ρ' - ρ) * Real.sqrt (Real.log β⁻¹) := by
  set L := Real.log β⁻¹; set L1 := Real.log (β / Real.sqrt (1 - ρ))⁻¹
  set L2 := Real.log (β / Real.sqrt (1 - ρ'))⁻¹; set c₀ := Real.log ((2 * Real.pi) ^ (-(1 : ℝ) / 2))
  have hL_pos : 0 < L := by linarith
  have h1mρ : 0 < 1 - ρ := by linarith
  have h1mρ' : 0 < 1 - ρ' := by linarith
  have ⟨hL1_eq, _, hL1_le⟩ := log_inv_div_sqrt_bounds hβ hL4 hρ0.le (by linarith)
  have ⟨hL2_eq, hL2_ge, _⟩ := log_inv_div_sqrt_bounds hβ hL4 (by linarith) hρ'half
  have hL2_le_L1 : L2 ≤ L1 := by
    dsimp only [L1, L2]; rw [hL1_eq, hL2_eq]
    linarith [Real.log_le_log h1mρ' (by linarith : 1 - ρ' ≤ 1 - ρ)]
  have hL1_sub_L2 : L1 - L2 ≤ (ρ' - ρ) / (2 * (1 - ρ')) := by
    dsimp only [L1, L2]; rw [hL1_eq, hL2_eq]
    have hdiv := (Real.log_div h1mρ.ne' h1mρ'.ne').symm
    have hle := Real.log_le_sub_one_of_pos (div_pos h1mρ h1mρ')
    have hsub : (1 - ρ) / (1 - ρ') - 1 = (ρ' - ρ) / (1 - ρ') := by field_simp [h1mρ'.ne']; ring
    have hhalf : (1 / 2 : ℝ) * ((ρ' - ρ) / (1 - ρ')) = (ρ' - ρ) / (2 * (1 - ρ')) := by
      field_simp [h1mρ'.ne']
    linarith
  have hc₀_le : c₀ ≤ 0 := by
    dsimp only [c₀]; rw [Real.log_rpow (by positivity)]
    nlinarith [Real.log_nonneg (show 1 ≤ 2 * Real.pi by linarith [Real.two_le_pi])]
  have hB1_sq : (normB 1 1 β ρ) ^ 2 = (1 - ρ) * (2 * (L1 - Real.log (2 * L1) + c₀)) := by
    rw [normB_apply, mul_pow, Real.sq_sqrt h1mρ.le, hsq1]
    simp only [Nat.choose_self, Nat.cast_one, inv_one, one_mul, div_one]
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, one_mul]
  have hB2_sq : (normB 1 1 β ρ') ^ 2 = (1 - ρ') * (2 * (L2 - Real.log (2 * L2) + c₀)) := by
    rw [normB_apply, mul_pow, Real.sq_sqrt h1mρ'.le, hsq2]
    simp only [Nat.choose_self, Nat.cast_one, inv_one, one_mul, div_one]
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, one_mul]
  have hdiff_sq : (normB 1 1 β ρ) ^ 2 - (normB 1 1 β ρ') ^ 2 ≤ 3 * (ρ' - ρ) * L := by
    rw [hB1_sq, hB2_sq]
    have hlog2L1_nn : 0 ≤ Real.log (2 * L1) := Real.log_nonneg (by linarith)
    have hlog_mono : Real.log (2 * L2) ≤ Real.log (2 * L1) :=
      Real.log_le_log (by linarith) (by linarith)
    have hterm2 : 2 * (1 - ρ') * (L1 - L2) ≤ ρ' - ρ := by
      have := mul_le_mul_of_nonneg_left hL1_sub_L2 (show 0 ≤ 2 * (1 - ρ') by linarith)
      rwa [mul_div_cancel₀ _ (by linarith : 2 * (1 - ρ') ≠ 0)] at this
    rw [show (1 - ρ) * (2 * (L1 - Real.log (2 * L1) + c₀)) -
        (1 - ρ') * (2 * (L2 - Real.log (2 * L2) + c₀)) =
        2 * (ρ' - ρ) * (L1 - Real.log (2 * L1) + c₀) + 2 * (1 - ρ') * (L1 - L2) -
          2 * (1 - ρ') * (Real.log (2 * L1) - Real.log (2 * L2)) by ring]
    nlinarith
  have hB1_nn : 0 ≤ normB 1 1 β ρ := by rw [normB_apply, normA_def]; positivity
  have hsum_pos : 0 < normB 1 1 β ρ + normB 1 1 β ρ' :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr hL_pos) (by linarith)
  have hdiff_div : normB 1 1 β ρ - normB 1 1 β ρ' ≤
      (3 * (ρ' - ρ) * L) / (normB 1 1 β ρ + normB 1 1 β ρ') := by
    rw [le_div_iff₀ hsum_pos]
    linarith [show (normB 1 1 β ρ - normB 1 1 β ρ') * (normB 1 1 β ρ + normB 1 1 β ρ') =
      (normB 1 1 β ρ) ^ 2 - (normB 1 1 β ρ') ^ 2 by ring]
  refine hdiff_div.trans ?_
  rw [div_le_iff₀ hsum_pos, show 3 * (ρ' - ρ) * L = 3 * (ρ' - ρ) * Real.sqrt L * Real.sqrt L by
    rw [mul_assoc (3 * (ρ' - ρ)), Real.mul_self_sqrt hL_pos.le]]
  gcongr; linarith

private theorem threshold_shift_estimate {r : ℕ → ℝ}
    (hconv : IsConvexSeq r) (hr0 : Tendsto r atTop (𝓝 0))
    (hlog_top : Tendsto (fun n : ℕ ↦ r n * Real.log n) atTop atTop)
    (hmono : ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n → r m * Real.log m ≤ r n * Real.log n)
    (x y a : ℝ) :
    let ρ' := rhoLag r x y
    let err : ℝ → ℝ := fun β ↦
      max 0 ((normB 1 1 β (ρ' β) - normB 1 1 β (rhoFloor r β)) / Real.sqrt (ρ' β)) +
      |(Real.sqrt (rhoFloor r β) - Real.sqrt (ρ' β)) / Real.sqrt (ρ' β)| * |a|
    Tendsto err (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ β in 𝓝[>] (0 : ℝ),
      normB 1 1 β (ρ' β) + Real.sqrt (ρ' β) * (a - err β) ≤ β * uStrongSeq r β a := by
  intro ρ' err
  have hρ0 := tendsto_rhoFloor_zero hr0
  have hρ'0 := tendsto_rhoLag_zero hr0 x y
  have ⟨hη0, hη_sqrt, hbounds⟩ := eventually_rhoFloor_rhoLag_bounds hconv hr0 hlog_top hmono x y
  have hBdiff : ∀ᶠ β in 𝓝[>] (0 : ℝ),
      normB 1 1 β (ρ' β) - normB 1 1 β (rhoFloor r β) ≤
        3 * (rhoFloor r β - ρ' β) * Real.sqrt (Real.log β⁻¹) := by
    filter_upwards [self_mem_nhdsWithin, tendsto_log_inv_nhdsGT_vsd.eventually_ge_atTop 4,
      hbounds, (tendsto_div_sqrt_one_sub hρ'0).eventually
        (eventually_normA_sq_eq (d := 1) (r := 1) le_rfl le_rfl),
      (tendsto_div_sqrt_one_sub hρ0).eventually
        (eventually_normA_sq_eq (d := 1) (r := 1) le_rfl le_rfl),
      eventually_sqrt_log_le_of_div_sqrt_two_log (tendsto_normB_div_sqrt_two_log hρ0)]
      with β hβ hL4 ⟨hρ'p, hρ'ρ, hρ_half, _⟩ hsq1 hsq2 hBge
    exact normB_sub_le_vsd hβ hL4 hρ'p hρ'ρ hρ_half hsq1 hsq2 hBge
  have hterm1_zero : Tendsto (fun β ↦
      max 0 ((normB 1 1 β (ρ' β) - normB 1 1 β (rhoFloor r β)) / Real.sqrt (ρ' β)))
      (𝓝[>] 0) (𝓝 0) := by
    have hup : Tendsto (fun β ↦
        3 * Real.sqrt (ρ' β) *
          ((2 * Real.log (32 * Real.log β⁻¹) / Real.log β⁻¹) * Real.sqrt (Real.log β⁻¹)))
        (𝓝[>] 0) (𝓝 0) := by
      have hs0 : Tendsto (fun β ↦ Real.sqrt (ρ' β)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hρ'0
      simpa using ((tendsto_const_nhds (x := (3 : ℝ))).mul hs0).mul hη_sqrt
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ le_max_left _ _) ?_ hup
    filter_upwards [hBdiff, hbounds, tendsto_log_inv_nhdsGT_vsd.eventually_ge_atTop 4]
      with β hBd ⟨hρ'p, _, _, _, hdiff_le, _⟩ hL4
    have hsρ' : 0 < Real.sqrt (ρ' β) := Real.sqrt_pos.mpr hρ'p
    have hlog32_nn : 0 ≤ Real.log (32 * Real.log β⁻¹) := Real.log_nonneg (by linarith)
    refine max_le (by positivity) ?_
    calc (normB 1 1 β (ρ' β) - normB 1 1 β (rhoFloor r β)) / Real.sqrt (ρ' β)
        ≤ (3 * (rhoFloor r β - ρ' β) * Real.sqrt (Real.log β⁻¹)) / Real.sqrt (ρ' β) :=
          div_le_div_of_nonneg_right hBd hsρ'.le
      _ ≤ (3 * (ρ' β * (2 * Real.log (32 * Real.log β⁻¹) / Real.log β⁻¹)) *
            Real.sqrt (Real.log β⁻¹)) / Real.sqrt (ρ' β) := by gcongr
      _ = 3 * Real.sqrt (ρ' β) *
            ((2 * Real.log (32 * Real.log β⁻¹) / Real.log β⁻¹) * Real.sqrt (Real.log β⁻¹)) := by
          rw [div_eq_iff hsρ'.ne']
          have h1 : 3 * (Real.sqrt (ρ' β) * Real.sqrt (ρ' β) *
              (2 * Real.log (32 * Real.log β⁻¹) / Real.log β⁻¹)) * Real.sqrt (Real.log β⁻¹) =
              3 * Real.sqrt (ρ' β) *
                ((2 * Real.log (32 * Real.log β⁻¹) / Real.log β⁻¹) * Real.sqrt (Real.log β⁻¹)) *
                Real.sqrt (ρ' β) := by ring
          rwa [Real.mul_self_sqrt hρ'p.le] at h1
  have hterm2_zero : Tendsto (fun β ↦
      |(Real.sqrt (rhoFloor r β) - Real.sqrt (ρ' β)) / Real.sqrt (ρ' β)| * |a|)
      (𝓝[>] 0) (𝓝 0) := by
    have hrat1 : Tendsto (fun β ↦ rhoFloor r β / ρ' β) (𝓝[>] 0) (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hη0)
        (hbounds.mono fun _ h ↦ h.2.2.2.2.2.1) (hbounds.mono fun _ h ↦ h.2.2.2.2.2.2)
    have hsqrt1 : Tendsto (fun β ↦ Real.sqrt (rhoFloor r β / ρ' β) - 1) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def] using ((Real.continuous_sqrt.tendsto 1).comp hrat1).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
    have hcong : Tendsto (fun β ↦
        (Real.sqrt (rhoFloor r β) - Real.sqrt (ρ' β)) / Real.sqrt (ρ' β)) (𝓝[>] 0) (𝓝 0) := by
      refine hsqrt1.congr' ?_
      filter_upwards [hbounds] with β ⟨hρ'p, hρ'ρ, _⟩
      have hsρ' : Real.sqrt (ρ' β) ≠ 0 := (Real.sqrt_pos.mpr hρ'p).ne'
      rw [Real.sqrt_div (hρ'p.le.trans hρ'ρ)]; field_simp [hsρ']
    simpa using hcong.abs.mul (tendsto_const_nhds (x := |a|))
  refine ⟨by simpa only [add_zero] using hterm1_zero.add hterm2_zero, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hbounds] with β (hβ : 0 < β) ⟨hρ'p, _⟩
  have hsρ' : 0 < Real.sqrt (ρ' β) := Real.sqrt_pos.mpr hρ'p
  have hβu : β * uStrongSeq r β a = normB 1 1 β (rhoFloor r β) + Real.sqrt (rhoFloor r β) * a := by
    simp only [uStrongSeq_apply, normUStrongFull_apply, Nat.cast_one, inv_one, mul_one]
    field_simp [hβ.ne']
  rw [hβu]
  have h1 : normB 1 1 β (ρ' β) - normB 1 1 β (rhoFloor r β) ≤
      Real.sqrt (ρ' β) * max 0
        ((normB 1 1 β (ρ' β) - normB 1 1 β (rhoFloor r β)) / Real.sqrt (ρ' β)) := by
    calc normB 1 1 β (ρ' β) - normB 1 1 β (rhoFloor r β)
        = Real.sqrt (ρ' β) *
            ((normB 1 1 β (ρ' β) - normB 1 1 β (rhoFloor r β)) / Real.sqrt (ρ' β)) := by
          field_simp [hsρ'.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hsρ'.le
  have h2 : -((Real.sqrt (rhoFloor r β) - Real.sqrt (ρ' β)) * a) ≤
      Real.sqrt (ρ' β) *
        (|(Real.sqrt (rhoFloor r β) - Real.sqrt (ρ' β)) / Real.sqrt (ρ' β)| * |a|) := by
    have ha : -((Real.sqrt (rhoFloor r β) - Real.sqrt (ρ' β)) * a) ≤
        |(Real.sqrt (rhoFloor r β) - Real.sqrt (ρ' β)) * a| := neg_le_abs _
    have heq : |(Real.sqrt (rhoFloor r β) - Real.sqrt (ρ' β)) * a| =
        Real.sqrt (ρ' β) *
          (|(Real.sqrt (rhoFloor r β) - Real.sqrt (ρ' β)) / Real.sqrt (ρ' β)| * |a|) := by
      rw [abs_mul, abs_div, abs_of_pos hsρ']; field_simp [hsρ'.ne']
    linarith
  dsimp only [err]; linarith

/-! ### 2. Equicorrelated Lower Bound, Theorem 2.3, and Counterexample -/

private theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {q : ι → ℝ}
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (hq1 : ∀ i ∈ s, q i ≤ 1) :
    1 - ∑ i ∈ s, q i ≤ ∏ i ∈ s, (1 - q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1qa : 0 ≤ 1 - q a := sub_nonneg.mpr (hq1 a (Finset.mem_insert_self a s))
    have hqa0 : 0 ≤ q a := hq0 a (Finset.mem_insert_self a s)
    have hsum0 : 0 ≤ ∑ i ∈ s, q i :=
      Finset.sum_nonneg fun i hi ↦ hq0 i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi ↦ hq0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hq1 i (Finset.mem_insert_of_mem hi))
    have hmul := mul_le_mul_of_nonneg_left hih h1qa
    nlinarith [mul_nonneg hqa0 hsum0]

private theorem summable_inv_mul_exp_neg_sq {t₀ h : ℝ} (ht₀ : 0 < t₀) (hh : 0 < h) :
    Summable (fun m : ℕ ↦
      (t₀ + (m : ℝ) * h) ^ (-(1 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * (t₀ + (m : ℝ) * h) ^ 2)) := by
  have hexp_lt : Real.exp (-(1 / 2 : ℝ) * h ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hh])
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one (Real.exp_nonneg _) hexp_lt).mul_left t₀⁻¹)
  have h1 : (t₀ + (m : ℝ) * h) ^ (-(1 : ℝ)) ≤ t₀⁻¹ := by
    rw [show -(1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg_one]
    exact inv_anti₀ ht₀ (by linarith [mul_nonneg (Nat.cast_nonneg m) hh.le])
  have h2 : Real.exp (-(1 / 2 : ℝ) * (t₀ + (m : ℝ) * h) ^ 2) ≤
      (Real.exp (-(1 / 2 : ℝ) * h ^ 2)) ^ m := by
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
    have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      rw [sq]
      exact_mod_cast (show m ≤ m * m by nlinarith [Nat.zero_le m])
    nlinarith [mul_nonneg (Nat.cast_nonneg m) (mul_nonneg ht₀.le hh.le), sq_nonneg h, sq_nonneg t₀]
  exact mul_le_mul h1 h2 (Real.exp_nonneg _) (inv_nonneg.mpr ht₀.le)

private theorem tendsto_window_prod_one {r : ℕ → ℝ}
    (hconv : IsConvexSeq r) (hr0 : Tendsto r atTop (𝓝 0))
    (hlog_top : Tendsto (fun n : ℕ ↦ r n * Real.log n) atTop atTop)
    (hmono : ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n → r m * Real.log m ≤ r n * Real.log n)
    (x y a z : ℝ) (hza : z < a) (S : ℝ → Finset ℤ) (m_idx : ℝ → ℤ → ℕ)
    (hS_inj : ∀ᶠ β in 𝓝[>] (0 : ℝ), Set.InjOn (m_idx β) (S β : Set ℤ))
    (hS_ge : ∀ᶠ β in 𝓝[>] (0 : ℝ), ∀ i ∈ S β,
      uStrongSeq r β a + ((m_idx β i : ℕ) : ℝ) ≤ (i.natAbs : ℝ)) :
    Tendsto (fun β : ℝ ↦ ∏ i ∈ S β, (1 - gaussianQ
        ((β * (i.natAbs : ℝ) - Real.sqrt (rhoLag r x y β) * z) /
          Real.sqrt (1 - rhoLag r x y β)))) (𝓝[>] 0) (𝓝 1) := by
  let ρ' := rhoLag r x y
  let h : ℝ → ℝ := fun β ↦ β / Real.sqrt (1 - ρ' β)
  let a' : ℝ → ℝ := fun β ↦ normA 1 1 (h β)
  let s' : ℝ → ℝ := fun β ↦ Real.sqrt (ρ' β / (1 - ρ' β))
  have hρ'0 := tendsto_rhoLag_zero hr0 x y
  have hh_nhds := tendsto_div_sqrt_one_sub hρ'0
  have hA'_top : Tendsto a' (𝓝[>] 0) atTop :=
    (tendsto_normA_atTop (d := 1) (r := 1) le_rfl le_rfl).comp hh_nhds
  have hhA'_zero : Tendsto (fun β ↦ h β * a' β) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_beta_mul_normA_zero (d := 1) (r := 1) le_rfl le_rfl).comp hh_nhds
  have hA'rat : Tendsto (fun β ↦ (2 * Real.log (h β)⁻¹) / (a' β) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have h1 := ((tendsto_normA_div_sqrt_log (d := 1) (r := 1) le_rfl le_rfl).comp hh_nhds).inv₀
      one_ne_zero
    rw [inv_one] at h1
    have h2 : Tendsto (fun β ↦ (Real.sqrt ((2 / (1 : ℝ)) * Real.log (h β)⁻¹) / a' β) ^ 2)
        (𝓝[>] 0) (𝓝 1) := by simpa using h1.pow 2
    refine h2.congr' ?_
    filter_upwards [(tendsto_log_inv_nhdsGT_vsd.comp hh_nhds).eventually_gt_atTop 0] with β hLh
    dsimp only [Function.comp_apply] at hLh
    rw [div_pow, Real.sq_sqrt (by positivity), show (2 : ℝ) / 1 = 2 by norm_num]
  have hA's'_top : Tendsto (fun β ↦ a' β * s' β) (𝓝[>] 0) atTop := by
    have hsqrt_top := Real.tendsto_sqrt_atTop.comp
      (tendsto_rhoLag_mul_log_atTop hconv hr0 hlog_top hmono x y)
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_
      (hsqrt_top.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [eventually_rhoLag_pos hlog_top x y,
      hρ'0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      tendsto_log_inv_nhdsGT_vsd.eventually_ge_atTop 0,
      eventually_sqrt_log_le_of_div_sqrt_two_log (tendsto_normA_div_sqrt_two_log_scaled hρ'0)]
      with β hρ'p hρ'half hL_nn hAge
    have h1m : 0 < 1 - ρ' β := by linarith
    have hs_ge : Real.sqrt (ρ' β) ≤ s' β :=
      Real.sqrt_le_sqrt ((le_div_iff₀ h1m).mpr (by nlinarith))
    have ha'_nn : 0 ≤ a' β := by dsimp only [a']; rw [normA_def]; positivity
    calc (1 / 2 : ℝ) * Real.sqrt (ρ' β * Real.log β⁻¹)
        ≤ 1 * Real.sqrt (ρ' β * Real.log β⁻¹) := by
          nlinarith [Real.sqrt_nonneg (ρ' β * Real.log β⁻¹)]
      _ = Real.sqrt (Real.log β⁻¹) * Real.sqrt (ρ' β) := by
          rw [one_mul, mul_comm, Real.sqrt_mul hL_nn]
      _ ≤ a' β * s' β := mul_le_mul hAge hs_ge (Real.sqrt_nonneg _) ha'_nn
  set c₀ : ℝ := (a - z) / 2
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; linarith
  have ⟨herr_zero, herr_bound⟩ := threshold_shift_estimate hconv hr0 hlog_top hmono x y a
  let err : ℝ → ℝ := fun β ↦
    max 0 ((normB 1 1 β (ρ' β) - normB 1 1 β (rhoFloor r β)) / Real.sqrt (ρ' β)) +
    |(Real.sqrt (rhoFloor r β) - Real.sqrt (ρ' β)) / Real.sqrt (ρ' β)| * |a|
  let bound : ℝ → ℝ := fun β ↦
    ((a' β)⁻¹ * h β * (2 * Real.log (h β)⁻¹) + (2 * Real.log (h β)⁻¹) / (a' β) ^ 2) *
      Real.exp (-(a' β * s' β * c₀))
  have hbound_zero : Tendsto bound (𝓝[>] 0) (𝓝 0) := by
    have hterm1 : Tendsto (fun β ↦ (a' β)⁻¹ * h β * (2 * Real.log (h β)⁻¹)) (𝓝[>] 0) (𝓝 0) := by
      have hprod := hhA'_zero.mul hA'rat
      rw [zero_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [hA'_top.eventually_gt_atTop 0] with β hAp
      field_simp [hAp.ne']
    have hexp0 : Tendsto (fun β ↦ Real.exp (-(a' β * s' β * c₀))) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hA's'_top.atTop_mul_const hc₀))
    simpa [bound] using (hterm1.add hA'rat).mul hexp0
  have hsum_zero : Tendsto (fun β : ℝ ↦ ∑ i ∈ S β, gaussianQ
      ((β * (i.natAbs : ℝ) - Real.sqrt (ρ' β) * z) / Real.sqrt (1 - ρ' β)))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero'
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ gaussianQ_nonneg _)
      ?_ hbound_zero
    filter_upwards [self_mem_nhdsWithin, hS_inj, hS_ge, herr_bound,
      herr_zero.eventually (Iic_mem_nhds hc₀), eventually_rhoLag_pos hlog_top x y,
      hρ'0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hA'_top.eventually_gt_atTop 0,
      (tendsto_log_inv_nhdsGT_vsd.comp hh_nhds).eventually_gt_atTop 0,
      hh_nhds.eventually eventually_normA_one_one_exp_neg_sq_div_two]
      with β (hβ : 0 < β) hinj hge hB_u herr_c hρ'p hρ'half hAp hLh hexpA
    have h1m : 0 < 1 - ρ' β := by linarith
    have hs1m : 0 < Real.sqrt (1 - ρ' β) := Real.sqrt_pos.mpr h1m
    have hh_pos : 0 < h β := div_pos hβ hs1m
    have hs'_nn : 0 ≤ s' β := Real.sqrt_nonneg _
    set t₀ : ℝ := a' β + s' β * c₀
    have ht₀_ge : a' β ≤ t₀ := le_add_of_nonneg_right (mul_nonneg hs'_nn hc₀.le)
    have ht₀_pos : 0 < t₀ := lt_of_lt_of_le hAp ht₀_ge
    have hLh' : 0 < Real.log (h β)⁻¹ := hLh
    have hterm_le : ∀ i ∈ S β, gaussianQ
        ((β * (i.natAbs : ℝ) - Real.sqrt (ρ' β) * z) / Real.sqrt (1 - ρ' β)) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * ((t₀ + ((m_idx β i : ℕ) : ℝ) * h β) ^ (-(1 : ℝ)) *
          Real.exp (-(1 / 2 : ℝ) * (t₀ + ((m_idx β i : ℕ) : ℝ) * h β) ^ 2)) := fun i hi ↦ by
      have harg_ge : t₀ + ((m_idx β i : ℕ) : ℝ) * h β ≤
          (β * (i.natAbs : ℝ) - Real.sqrt (ρ' β) * z) / Real.sqrt (1 - ρ' β) := by
        have hi_ge : β * uStrongSeq r β a + β * ((m_idx β i : ℕ) : ℝ) ≤ β * (i.natAbs : ℝ) := by
          nlinarith [hge i hi]
        have hdiff_c : normB 1 1 β (ρ' β) + Real.sqrt (ρ' β) * c₀ ≤
            β * uStrongSeq r β a - Real.sqrt (ρ' β) * z := by
          have herr_c' : err β ≤ c₀ := herr_c
          have hc_le : c₀ ≤ (a - err β) - z := by dsimp only [c₀] at herr_c' ⊢; linarith
          have h1 : Real.sqrt (ρ' β) * c₀ ≤ Real.sqrt (ρ' β) * (a - err β - z) :=
            mul_le_mul_of_nonneg_left hc_le (Real.sqrt_nonneg _)
          have hB_u' : normB 1 1 β (ρ' β) + Real.sqrt (ρ' β) * (a - err β) ≤
              β * uStrongSeq r β a := hB_u
          linarith [show Real.sqrt (ρ' β) * (a - err β - z) =
            Real.sqrt (ρ' β) * (a - err β) - Real.sqrt (ρ' β) * z by ring]
        rw [le_div_iff₀ hs1m]
        have hmul : (t₀ + ((m_idx β i : ℕ) : ℝ) * h β) * Real.sqrt (1 - ρ' β) =
            normB 1 1 β (ρ' β) + Real.sqrt (ρ' β) * c₀ + β * ((m_idx β i : ℕ) : ℝ) := by
          dsimp only [t₀, a', s', h]; rw [normB_apply, Real.sqrt_div hρ'p.le]
          field_simp [hs1m.ne']; ring
        linarith
      have ht_pos : 0 < t₀ + ((m_idx β i : ℕ) : ℝ) * h β := by positivity
      have hq1 := antitone_gaussianQ harg_ge
      have hq2 : gaussianQ (t₀ + ((m_idx β i : ℕ) : ℝ) * h β) ≤
          (Real.sqrt (2 * Real.pi))⁻¹ * ((t₀ + ((m_idx β i : ℕ) : ℝ) * h β) ^ (-(1 : ℝ)) *
            Real.exp (-(1 / 2 : ℝ) * (t₀ + ((m_idx β i : ℕ) : ℝ) * h β) ^ 2)) := by
        have hg := (mul_gaussianQ_lt_gaussianPDFReal (t₀ + ((m_idx β i : ℕ) : ℝ) * h β)).le
        rw [gaussianPDFReal_def] at hg; simp only [NNReal.coe_one, mul_one, sub_zero] at hg
        have hlt := (le_div_iff₀' ht_pos).mpr hg
        rw [mul_comm (Real.sqrt (2 * Real.pi))⁻¹] at hlt
        refine hlt.trans_eq ?_
        rw [show -(1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg_one,
          show -(t₀ + ((m_idx β i : ℕ) : ℝ) * h β) ^ 2 / 2 =
            -(1 / 2 : ℝ) * (t₀ + ((m_idx β i : ℕ) : ℝ) * h β) ^ 2 by ring]
        ring
      exact hq1.trans hq2
    let f : ℕ → ℝ := fun m ↦
      (t₀ + (m : ℝ) * h β) ^ (-(1 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * (t₀ + (m : ℝ) * h β) ^ 2)
    have hsumm : Summable f := summable_inv_mul_exp_neg_sq ht₀_pos hh_pos
    have hsum_le : ∑ i ∈ S β, gaussianQ
          ((β * (i.natAbs : ℝ) - Real.sqrt (ρ' β) * z) / Real.sqrt (1 - ρ' β)) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * ∑' m : ℕ, f m := by
      calc _ ≤ ∑ i ∈ S β, (Real.sqrt (2 * Real.pi))⁻¹ * f (m_idx β i) := Finset.sum_le_sum hterm_le
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * ∑ i ∈ S β, f (m_idx β i) := (Finset.mul_sum _ _ _).symm
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * ∑ m ∈ (S β).image (m_idx β), f m := by
            rw [Finset.sum_image (fun a ha b hb hab ↦ hinj ha hb hab)]
        _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ∑' m : ℕ, f m := by
            gcongr; exact hsumm.sum_le_tsum _ (fun _ _ ↦ by dsimp only [f]; positivity)
    have htsum_bound := tsum_pow_exp_neg_sq_le (β := h β) (c := 1 / 2) (p := 1)
      (u := t₀ / h β) hh_pos (by norm_num) zero_le_one (div_pos ht₀_pos hh_pos)
    have hrew : (fun m : ℕ ↦ ((t₀ / h β + (m : ℝ)) * h β) ^ (-(1 : ℝ)) *
        Real.exp (-(1 / 2 : ℝ) * ((t₀ / h β + (m : ℝ)) * h β) ^ 2)) = f := by
      ext m; dsimp only [f]; rw [add_mul, div_mul_cancel₀ _ hh_pos.ne']
    rw [hrew, div_mul_cancel₀ _ hh_pos.ne'] at htsum_bound
    have hexp_split : Real.exp (-(1 / 2 : ℝ) * t₀ ^ 2) ≤
        Real.exp (-(a' β) ^ 2 / 2) * Real.exp (-(a' β * s' β * c₀)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      dsimp only [t₀]; nlinarith [sq_nonneg (s' β * c₀)]
    have hpow_inv : t₀ ^ (-(1 : ℝ)) = t₀⁻¹ := by
      rw [show -(1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg_one]
    have ht₀_inv : t₀⁻¹ ≤ (a' β)⁻¹ := inv_anti₀ hAp ht₀_ge
    have hsq_inv : t₀⁻¹ ^ 2 ≤ (a' β)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) ht₀_inv 2
    have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsimp_eq : (Real.sqrt (2 * Real.pi))⁻¹ *
        (t₀⁻¹ * Real.exp (-(a' β) ^ 2 / 2) * (1 + (2 * (1 / 2 : ℝ) * (t₀ / h β) * (h β) ^ 2)⁻¹)) =
        t₀⁻¹ * h β * (2 * Real.log (h β)⁻¹) + t₀⁻¹ ^ 2 * (2 * Real.log (h β)⁻¹) := by
      dsimp only [a']; rw [hexpA]; dsimp only [h]
      change (Real.sqrt (2 * Real.pi))⁻¹ * (t₀⁻¹ * ((β / Real.sqrt (1 - ρ' β)) *
        (2 * Real.log (β / Real.sqrt (1 - ρ' β))⁻¹) * Real.sqrt (2 * Real.pi)) *
        (1 + (2 * (1 / 2 : ℝ) * (t₀ / (β / Real.sqrt (1 - ρ' β))) *
          (β / Real.sqrt (1 - ρ' β)) ^ 2)⁻¹)) = _
      have hlog_eq : Real.log (β / Real.sqrt (1 - ρ' β))⁻¹ =
          Real.log (Real.sqrt (1 - ρ' β) * β⁻¹) := by rw [inv_div, div_eq_mul_inv]
      rw [hlog_eq]; field_simp [hpi_ne, hh_pos.ne', ht₀_pos.ne', hs1m.ne']
    calc ∑ i ∈ S β, gaussianQ
          ((β * (i.natAbs : ℝ) - Real.sqrt (ρ' β) * z) / Real.sqrt (1 - ρ' β))
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (t₀ ^ (-(1 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * t₀ ^ 2) *
              (1 + (2 * (1 / 2 : ℝ) * (t₀ / h β) * (h β) ^ 2)⁻¹)) :=
          hsum_le.trans (mul_le_mul_of_nonneg_left htsum_bound (by positivity))
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (t₀⁻¹ * (Real.exp (-(a' β) ^ 2 / 2) *
              Real.exp (-(a' β * s' β * c₀))) *
              (1 + (2 * (1 / 2 : ℝ) * (t₀ / h β) * (h β) ^ 2)⁻¹)) := by rw [hpow_inv]; gcongr
      _ = ((Real.sqrt (2 * Real.pi))⁻¹ * (t₀⁻¹ * Real.exp (-(a' β) ^ 2 / 2) *
              (1 + (2 * (1 / 2 : ℝ) * (t₀ / h β) * (h β) ^ 2)⁻¹))) *
            Real.exp (-(a' β * s' β * c₀)) := by ring
      _ = (t₀⁻¹ * h β * (2 * Real.log (h β)⁻¹) + t₀⁻¹ ^ 2 * (2 * Real.log (h β)⁻¹)) *
            Real.exp (-(a' β * s' β * c₀)) := by rw [hsimp_eq]
      _ ≤ ((a' β)⁻¹ * h β * (2 * Real.log (h β)⁻¹) + (2 * Real.log (h β)⁻¹) / (a' β) ^ 2) *
            Real.exp (-(a' β * s' β * c₀)) := by
          have hlogh_nn : 0 ≤ 2 * Real.log (h β)⁻¹ := by linarith
          gcongr; rw [div_eq_inv_mul, ← inv_pow]; exact mul_le_mul_of_nonneg_right hsq_inv hlogh_nn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsum_zero) tendsto_const_nhds
    (Eventually.of_forall fun β ↦ one_sub_sum_le_prod_one_sub (S β)
      (fun _ _ ↦ gaussianQ_nonneg _) (fun _ _ ↦ (gaussianQ_lt_one _).le))
    (Eventually.of_forall fun β ↦ prod_le_one_of_nonneg (S β)
      (fun _ _ ↦ sub_nonneg.mpr (gaussianQ_lt_one _).le)
      (fun _ _ ↦ sub_le_self _ (gaussianQ_nonneg _)))

private theorem equicorr_window_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} (hX : IsStationaryStdGaussianSeq X P r)
    (hconv : IsConvexSeq r) (hr0 : Tendsto r atTop (𝓝 0))
    (hlog_top : Tendsto (fun n : ℕ ↦ r n * Real.log n) atTop atTop)
    (hmono : ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n → r m * Real.log m ≤ r n * Real.log n)
    (x y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ),
      cdf (gaussianReal 0 1) (min x y) - δ ≤
        P.real (negFloorWindowEvent β (uStrongSeq r β x) X ∩
          posFloorWindowEvent β (uStrongSeq r β y) X) := by
  have : IsProbabilityMeasure P := hX.isProb
  have hanti := hconv.antitone_of_tendsto_zero hr0
  obtain ⟨Ω', _, P', ξ_arr, U_arr, hξ_arr, hU_meas_arr, hproc, hU_mean, hU_cov, hξU_cov⟩ :=
    exists_iid_gaussian_array_with_common 1
  have : IsProbabilityMeasure P' := hξ_arr.isProb
  let ξ : ℤ → Ω' → ℝ := fun i ω ↦ ξ_arr i 0 ω
  let U : Ω' → ℝ := fun ω ↦ U_arr 0 ω
  have hξ : IsStationaryStdGaussianSeq ξ P' (fun n ↦ if n = 0 then 1 else 0) := hξ_arr.column 0
  have hU_meas : Measurable U := hU_meas_arr 0
  have hU_law : HasLaw U (gaussianReal 0 1) P' := by
    have hGU : IsGaussianProcess U_arr P' := hproc.comp_right Sum.inr
    have hv : Var[U; P'] = 1 := by
      rw [← covariance_self hU_meas.aemeasurable]; simpa using hU_cov 0 0
    refine ⟨hU_meas.aemeasurable, ?_⟩
    rw [(hGU.hasGaussianLaw_eval 0).map_eq_gaussianReal, hU_mean 0, hv]; simp
  have hξU : IndepFun (fun ω i ↦ ξ i ω) U P' := by
    let g : ℤ ⊕ Unit → (ℤ × Fin 1) ⊕ Fin 1 :=
      Sum.elim (fun i ↦ Sum.inl (i, 0)) (fun _ ↦ Sum.inr 0)
    have hsum_eq : Sum.elim ξ (fun _ : Unit ↦ U) = Sum.elim (fun p ↦ ξ_arr p.1 p.2) U_arr ∘ g := by
      ext s ω; cases s <;> rfl
    have hgp : IsGaussianProcess (Sum.elim ξ (fun _ : Unit ↦ U)) P' := by
      rw [hsum_eq]; exact hproc.comp_right g
    have hind := hgp.indepFun_of_covariance_eq_zero
      (fun i ↦ (hξ.measurable i).aemeasurable) (fun _ ↦ hU_meas.aemeasurable)
      (fun i _ ↦ hξU_cov i 0 0)
    exact hind.comp measurable_id (measurable_pi_apply ())
  let ρ' := rhoLag r x y
  let F_neg : ℝ → ℝ → ℝ := fun β z ↦ ∏ i ∈ negFloorWindowFinset β (uStrongSeq r β x),
    (1 - gaussianQ ((β * (i.natAbs : ℝ) - Real.sqrt (ρ' β) * z) / Real.sqrt (1 - ρ' β)))
  let F_pos : ℝ → ℝ → ℝ := fun β z ↦ ∏ j ∈ posFloorWindowFinset β (uStrongSeq r β y),
    (1 - gaussianQ ((β * (j.natAbs : ℝ) - Real.sqrt (ρ' β) * z) / Real.sqrt (1 - ρ' β)))
  have hF_01 : ∀ (S : ℝ → Finset ℤ) (β z : ℝ),
      0 ≤ (∏ i ∈ S β, (1 - gaussianQ
        ((β * (i.natAbs : ℝ) - Real.sqrt (ρ' β) * z) / Real.sqrt (1 - ρ' β)))) ∧
      (∏ i ∈ S β, (1 - gaussianQ
        ((β * (i.natAbs : ℝ) - Real.sqrt (ρ' β) * z) / Real.sqrt (1 - ρ' β)))) ≤ 1 :=
    fun S β z ↦
      ⟨Finset.prod_nonneg fun _ _ ↦ sub_nonneg.mpr (gaussianQ_lt_one _).le,
       prod_le_one_of_nonneg _ (fun _ _ ↦ sub_nonneg.mpr (gaussianQ_lt_one _).le)
         fun _ _ ↦ sub_le_self _ (gaussianQ_nonneg _)⟩
  have hF_meas : ∀ (S : ℝ → Finset ℤ) (β : ℝ), Measurable fun z : ℝ ↦ ∏ i ∈ S β,
      (1 - gaussianQ ((β * (i.natAbs : ℝ) - Real.sqrt (ρ' β) * z) / Real.sqrt (1 - ρ' β))) :=
    fun S β ↦ Finset.measurable_prod _ fun _ _ ↦
      measurable_const.sub (continuous_gaussianQ.measurable.comp
        ((measurable_const.sub (measurable_const.mul measurable_id)).div_const _))
  have hwin_pos : ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 < β ∧ 0 < uStrongSeq r β x ∧ 0 < uStrongSeq r β y := by
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_beta_mul_uStrongSeq_atTop hr0 x).eventually_gt_atTop 0,
      (tendsto_beta_mul_uStrongSeq_atTop hr0 y).eventually_gt_atTop 0] with β (hβ : 0 < β) hx hy
    exact ⟨hβ, pos_of_mul_pos_right hx hβ.le, pos_of_mul_pos_right hy hβ.le⟩
  have hF_neg_lim : ∀ z : ℝ, z < x → Tendsto (fun β ↦ F_neg β z) (𝓝[>] 0) (𝓝 1) :=
    fun z hzx ↦ tendsto_window_prod_one hconv hr0 hlog_top hmono x y x z hzx
      (fun β ↦ negFloorWindowFinset β (uStrongSeq r β x))
      (fun β i ↦ i.natAbs - ⌈uStrongSeq r β x⌉₊)
      (hwin_pos.mono fun β ⟨hβ, hux, huy⟩ ↦ (floor_window_finsets_spec hβ hux huy X).2.2.2.1)
      (hwin_pos.mono fun β ⟨hβ, hux, huy⟩ i hi ↦
        (floor_window_finsets_spec hβ hux huy X).2.1 i hi |>.2.2.2.2)
  have hF_pos_lim : ∀ z : ℝ, z < y → Tendsto (fun β ↦ F_pos β z) (𝓝[>] 0) (𝓝 1) :=
    fun z hzy ↦ tendsto_window_prod_one hconv hr0 hlog_top hmono x y y z hzy
      (fun β ↦ posFloorWindowFinset β (uStrongSeq r β y))
      (fun β j ↦ j.natAbs - ⌈uStrongSeq r β y⌉₊)
      (hwin_pos.mono fun β ⟨hβ, hux, huy⟩ ↦ (floor_window_finsets_spec hβ hux huy X).2.2.2.2.1)
      (hwin_pos.mono fun β ⟨hβ, hux, huy⟩ j hj ↦
        (floor_window_finsets_spec hβ hux huy X).2.2.1 j hj |>.2.2.2.2)
  have hsingle0 : ∀ a : ℝ, (gaussianReal 0 1) {a} = 0 := fun a ↦ by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (measurableSet_singleton a),
      setLIntegral_measure_zero {a} _ Real.volume_singleton]
  have hint_eq : ∫ z, (Set.Iio (min x y)).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) =
      cdf (gaussianReal 0 1) (min x y) := by
    rw [integral_indicator_one measurableSet_Iio, cdf_eq_real,
      show Set.Iic (min x y) = Set.Iio (min x y) ∪ {min x y} from (Set.Iio_union_right).symm,
      measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl _))
        (measurableSet_singleton _)]
    simp only [measureReal_def, hsingle0, ENNReal.toReal_zero, add_zero]
  have hlim_ind : Tendsto (fun β ↦ ∫ z, (Set.Iio (min x y)).indicator
      (fun z ↦ F_neg β z * F_pos β z) z ∂(gaussianReal 0 1))
      (𝓝[>] 0) (𝓝 (cdf (gaussianReal 0 1) (min x y))) := by
    rw [← hint_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun β ↦
        (((hF_meas (fun β ↦ negFloorWindowFinset β (uStrongSeq r β x)) β).mul
          (hF_meas (fun β ↦ posFloorWindowFinset β (uStrongSeq r β y)) β)).indicator
          measurableSet_Iio).aestronglyMeasurable)
      (Eventually.of_forall fun β ↦ Eventually.of_forall fun z ↦ by
        have h01_n := hF_01 (fun β ↦ negFloorWindowFinset β (uStrongSeq r β x)) β z
        have h01_p := hF_01 (fun β ↦ posFloorWindowFinset β (uStrongSeq r β y)) β z
        by_cases hz : z < min x y
        · rw [Set.indicator_of_mem hz]
          have hnn : 0 ≤ F_neg β z * F_pos β z := mul_nonneg h01_n.1 h01_p.1
          change ‖F_neg β z * F_pos β z‖ ≤ 1
          rw [Real.norm_of_nonneg hnn]
          exact (mul_le_of_le_one_right h01_n.1 h01_p.2).trans h01_n.2
        · simp [hz])
      (integrable_const 1) (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z < min x y
    · have hz' : z ∈ Set.Iio (min x y) := hz
      simp only [Set.indicator_of_mem hz', Pi.one_apply]
      simpa using (hF_neg_lim z (hz.trans_le (min_le_left _ _))).mul
        (hF_pos_lim z (hz.trans_le (min_le_right _ _)))
    · simp [hz]
  have ⟨_, _, hbounds⟩ := eventually_rhoFloor_rhoLag_bounds hconv hr0 hlog_top hmono x y
  filter_upwards [self_mem_nhdsWithin, hbounds,
    (tendsto_beta_mul_uStrongSeq_atTop hr0 x).eventually_gt_atTop 0,
    (tendsto_beta_mul_uStrongSeq_atTop hr0 y).eventually_gt_atTop 0,
    hlim_ind.eventually (Ici_mem_nhds (sub_lt_self _ hδ))]
    with β (hβ : 0 < β) ⟨hρ'p, hρ'ρ, hρ_half, _⟩ hβux hβuy hI_ge
  have hux : 0 < uStrongSeq r β x := pos_of_mul_pos_right hβux hβ.le
  have huy : 0 < uStrongSeq r β y := pos_of_mul_pos_right hβuy hβ.le
  have hρ'1 : ρ' β < 1 := by linarith
  have hs1mρ' : 0 < Real.sqrt (1 - ρ' β) := Real.sqrt_pos.mpr (by linarith)
  have ⟨hdisj, _, _, _, _, hinter_X, hlag⟩ := floor_window_finsets_spec hβ hux huy X
  have ⟨_, _, _, _, _, hinter_Y, _⟩ := floor_window_finsets_spec hβ hux huy (equiCorrSeq (ρ' β) ξ U)
  set In := negFloorWindowFinset β (uStrongSeq r β x)
  set Ip := posFloorWindowFinset β (uStrongSeq r β y)
  set I : Finset ℤ := In ∪ Ip
  let Y := equiCorrSeq (ρ' β) ξ U
  have hY_gp : IsGaussianProcess Y P' :=
    hproc.of_isGaussianProcess fun i ↦
      ⟨{Sum.inl (i, 0), Sum.inr 0},
        Real.sqrt (1 - ρ' β) • ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : ({Sum.inl (i, 0), Sum.inr 0} : Finset ((ℤ × Fin 1) ⊕ Fin 1)) ↦ ℝ)
            ⟨Sum.inl (i, 0), by simp⟩ +
        Real.sqrt (ρ' β) • ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : ({Sum.inl (i, 0), Sum.inr 0} : Finset ((ℤ × Fin 1) ⊕ Fin 1)) ↦ ℝ)
            ⟨Sum.inr 0, by simp⟩,
        fun ω ↦ by simp [Y, equiCorrSeq_apply, ξ, U, Finset.restrict_def]⟩
  have hY_meas : ∀ i : ℤ, Measurable (Y i) := fun i ↦ by
    rw [show Y i = (fun ω ↦ Real.sqrt (1 - ρ' β) * ξ i ω + Real.sqrt (ρ' β) * U ω) by
      ext ω; exact equiCorrSeq_apply (ρ' β) ξ U i ω]
    exact ((hξ.measurable i).const_mul _).add (hU_meas.const_mul _)
  have hY_mean : ∀ i : ℤ, ∫ ω, Y i ω ∂P' = 0 := fun i ↦ by
    rw [show Y i = fun ω ↦ Real.sqrt (1 - ρ' β) * ξ i ω + Real.sqrt (ρ' β) * U ω by
      ext ω; exact equiCorrSeq_apply (ρ' β) ξ U i ω,
      integral_add ((hξ.isGaussianProcess.hasGaussianLaw_eval i).integrable.const_mul _)
        ((hU_law.hasGaussianLaw.integrable).const_mul _),
      integral_const_mul, integral_const_mul, hξ.mean_zero i, hU_mean 0]; simp
  have hY_cov : ∀ i j : ℤ, cov[Y i, Y j; P'] = if i = j then 1 else ρ' β := fun i j ↦ by
    have hi := (hξ.isGaussianProcess.hasGaussianLaw_eval i).memLp_two
    have hj := (hξ.isGaussianProcess.hasGaussianLaw_eval j).memLp_two
    have hUm := hU_law.hasGaussianLaw.memLp_two
    rw [show Y i = (fun ω ↦ Real.sqrt (1 - ρ' β) * ξ i ω) + (fun ω ↦ Real.sqrt (ρ' β) * U ω) by
        ext ω; exact equiCorrSeq_apply (ρ' β) ξ U i ω,
      show Y j = (fun ω ↦ Real.sqrt (1 - ρ' β) * ξ j ω) + (fun ω ↦ Real.sqrt (ρ' β) * U ω) by
        ext ω; exact equiCorrSeq_apply (ρ' β) ξ U j ω,
      covariance_add_left (hi.const_mul _) (hUm.const_mul _)
        ((hj.const_mul _).add (hUm.const_mul _)),
      covariance_add_right (hi.const_mul _) (hj.const_mul _) (hUm.const_mul _),
      covariance_add_right (hUm.const_mul _) (hj.const_mul _) (hUm.const_mul _),
      covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_left,
      covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_right, hξ.cov_eq i j,
      hξU_cov i 0 0, covariance_comm U (ξ j) (μ := P'), hξU_cov j 0 0]
    have hUU : cov[U, U; P'] = 1 := hU_cov 0 0
    rw [hUU]; simp only [mul_zero, add_zero, zero_add, mul_one]
    have hs1 : Real.sqrt (1 - ρ' β) * Real.sqrt (1 - ρ' β) = 1 - ρ' β :=
      Real.mul_self_sqrt (by linarith)
    have hs2 : Real.sqrt (ρ' β) * Real.sqrt (ρ' β) = ρ' β := Real.mul_self_sqrt hρ'p.le
    by_cases hij : i = j
    · subst hij; simp only [sub_self, Int.natAbs_zero, ↓reduceIte, mul_one]; linarith
    · have hne : (i - j).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hij)
      simp only [hij, ↓reduceIte, hne, mul_zero, zero_add]
      exact hs2
  let e : Fin I.card ≃ I := (Finset.equivFin I).symm
  have hGX : HasGaussianLaw (fun ω (k : Fin I.card) ↦ X (e k).1 ω) P :=
    HasGaussianLaw.map_of_measurable
      (ContinuousLinearMap.pi fun k : Fin I.card ↦ ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : (Finset.univ : Finset (Fin I.card)) ↦ ℝ) ⟨k, Finset.mem_univ k⟩)
      ((hX.isGaussianProcess.comp_right (fun k : Fin I.card ↦ (e k).1)).hasGaussianLaw Finset.univ)
      (ContinuousLinearMap.continuous _).measurable
  have hGY : HasGaussianLaw (fun ω (k : Fin I.card) ↦ Y (e k).1 ω) P' :=
    HasGaussianLaw.map_of_measurable
      (ContinuousLinearMap.pi fun k : Fin I.card ↦ ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : (Finset.univ : Finset (Fin I.card)) ↦ ℝ) ⟨k, Finset.mem_univ k⟩)
      ((hY_gp.comp_right (fun k : Fin I.card ↦ (e k).1)).hasGaussianLaw Finset.univ)
      (ContinuousLinearMap.continuous _).measurable
  have hSlep : P'.real {ω | ∀ k : Fin I.card, Y (e k).1 ω ≤ β * ((e k).1.natAbs : ℝ)} ≤
      P.real {ω | ∀ k : Fin I.card, X (e k).1 ω ≤ β * ((e k).1.natAbs : ℝ)} :=
    slepian_le_of_hasGaussianLaw hGX hGY
      (fun k ↦ hX.mean_zero (e k).1) (fun k ↦ hY_mean (e k).1)
      (fun k ↦ by
        rw [← covariance_self (hX.measurable _).aemeasurable, hX.cov_eq]; simp [hX.corr_zero])
      (fun k ↦ by rw [← covariance_self (hY_meas _).aemeasurable, hY_cov]; simp)
      (fun k₁ k₂ ↦ by
        rw [hY_cov, hX.cov_eq]
        by_cases h12 : (e k₁).1 = (e k₂).1
        · simp [h12, hX.corr_zero]
        · simp only [h12, ↓reduceIte]; exact hanti (hlag (e k₁).1 (e k₁).2 (e k₂).1 (e k₂).2))
      (fun k ↦ β * ((e k).1.natAbs : ℝ))
  have hset_X : {ω | ∀ k : Fin I.card, X (e k).1 ω ≤ β * ((e k).1.natAbs : ℝ)} =
      negFloorWindowEvent β (uStrongSeq r β x) X ∩
        posFloorWindowEvent β (uStrongSeq r β y) X := by
    rw [hinter_X]; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i hi ↦ by simpa using h (e.symm ⟨i, hi⟩), fun h k ↦ h (e k).1 (e k).2⟩
  have hset_Y : {ω | ∀ k : Fin I.card, Y (e k).1 ω ≤ β * ((e k).1.natAbs : ℝ)} =
      ⋂ i ∈ I, {ω | Y i ω ≤ β * (i.natAbs : ℝ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i hi ↦ by simpa using h (e.symm ⟨i, hi⟩), fun h k ↦ h (e k).1 (e k).2⟩
  rw [hset_X] at hSlep; rw [hset_Y] at hSlep
  have hdisint : P'.real (⋂ i ∈ I, {ω | Y i ω ≤ β * (i.natAbs : ℝ)}) =
      ∫ z, F_neg β z * F_pos β z ∂(gaussianReal 0 1) := by
    let S : Set ((ℤ → ℝ) × ℝ) := ⋂ i ∈ I, {q | Real.sqrt (1 - ρ' β) * q.1 i +
      Real.sqrt (ρ' β) * q.2 ≤ β * (i.natAbs : ℝ)}
    have hS : MeasurableSet S := Finset.measurableSet_biInter _ fun i _ ↦
      measurableSet_le ((measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
        (measurable_const.mul measurable_snd)) measurable_const
    have hpre : (⋂ i ∈ I, {ω | Y i ω ≤ β * (i.natAbs : ℝ)}) =
        {ω | ((fun ω i ↦ ξ i ω) ω, U ω) ∈ S} := by ext ω; simp [S, Y, equiCorrSeq_apply]
    rw [hpre, probReal_preimage_prod_of_indepFun (measurable_pi_iff.mpr hξ.measurable)
      hU_meas hξU hS, hU_law.map_eq]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have hind := hξ.toIndepCopyOne.iIndepFun_of_iid
      (fun n hn ↦ by simp [Nat.ne_of_gt (by omega : 0 < n)]) I
    have heq : {ω | ((fun ω i ↦ ξ i ω) ω, z) ∈ S} =
        ⋂ idx : I, {ω | ξ idx.1 ω ≤ (β * (idx.1.natAbs : ℝ) - Real.sqrt (ρ' β) * z) /
          Real.sqrt (1 - ρ' β)} := by
      ext ω; simp only [Set.mem_ofPred_eq, S, Set.mem_iInter]
      exact ⟨fun h idx ↦ (le_div_iff₀' hs1mρ').mpr (by linarith [h idx.1 idx.2]),
        fun h i hi ↦ by linarith [(le_div_iff₀' hs1mρ').mp (h ⟨i, hi⟩)]⟩
    have hP := hind.meas_iInter fun idx : I ↦ ⟨{v : Fin 1 → ℝ | v 0 ≤ (β * (idx.1.natAbs : ℝ) -
        Real.sqrt (ρ' β) * z) / Real.sqrt (1 - ρ' β)},
      measurableSet_le (measurable_pi_apply 0) measurable_const, rfl⟩
    simp only [Set.preimage_ofPred_eq] at hP
    dsimp only
    have hterm : ∀ i : ℤ, (P' {ω | ξ i ω ≤ (β * (i.natAbs : ℝ) - Real.sqrt (ρ' β) * z) /
        Real.sqrt (1 - ρ' β)}).toReal =
        1 - gaussianQ ((β * (i.natAbs : ℝ) - Real.sqrt (ρ' β) * z) / Real.sqrt (1 - ρ' β)) :=
      fun i ↦ by
        change P'.real {ω | ξ i ω ≤ _} = _
        rw [show {ω | ξ i ω ≤ (β * (i.natAbs : ℝ) - Real.sqrt (ρ' β) * z) / Real.sqrt (1 - ρ' β)} =
            ((ξ i) ⁻¹' Set.Ioi ((β * (i.natAbs : ℝ) - Real.sqrt (ρ' β) * z) /
              Real.sqrt (1 - ρ' β)))ᶜ by ext ω; simp,
          probReal_compl_eq_one_sub (measurableSet_Ioi.preimage (hξ.measurable i)),
          measureReal_def, ← Measure.map_apply (hξ.measurable i) measurableSet_Ioi,
          (hξ.toIndepCopyOne.hasLaw_eval i 0).map_eq, ← measureReal_def,
          ← gaussianQ_eq_measureReal_Ioi]
    rw [measureReal_def, heq, hP, ENNReal.toReal_prod,
      Finset.prod_coe_sort (s := I) (f := fun i ↦ (P' {ω | ξ i ω ≤
        (β * (i.natAbs : ℝ) - Real.sqrt (ρ' β) * z) / Real.sqrt (1 - ρ' β)}).toReal),
      Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_union hdisj]
  have hm_n := hF_meas (fun β ↦ negFloorWindowFinset β (uStrongSeq r β x)) β
  have hm_p := hF_meas (fun β ↦ posFloorWindowFinset β (uStrongSeq r β y)) β
  have hprod01 : ∀ z : ℝ, 0 ≤ F_neg β z * F_pos β z ∧ F_neg β z * F_pos β z ≤ 1 := fun z ↦
    have hn := hF_01 (fun β ↦ negFloorWindowFinset β (uStrongSeq r β x)) β z
    have hp := hF_01 (fun β ↦ posFloorWindowFinset β (uStrongSeq r β y)) β z
    ⟨mul_nonneg hn.1 hp.1, (mul_le_of_le_one_right hn.1 hp.2).trans hn.2⟩
  have hint_ind_le : ∫ z, (Set.Iio (min x y)).indicator
      (fun z ↦ F_neg β z * F_pos β z) z ∂(gaussianReal 0 1) ≤
      ∫ z, F_neg β z * F_pos β z ∂(gaussianReal 0 1) := by
    refine integral_mono ?_ ?_ fun z ↦ ?_
    · exact Integrable.of_bound
        (((hm_n.mul hm_p).indicator measurableSet_Iio).aestronglyMeasurable) 1
        (ae_of_all _ fun z ↦ by
          by_cases hz : z < min x y
          · rw [Set.indicator_of_mem hz]
            change ‖F_neg β z * F_pos β z‖ ≤ 1
            rw [Real.norm_of_nonneg (hprod01 z).1]; exact (hprod01 z).2
          · simp [hz])
    · exact Integrable.of_bound ((hm_n.mul hm_p).aestronglyMeasurable) 1
        (ae_of_all _ fun z ↦ by
          change ‖F_neg β z * F_pos β z‖ ≤ 1
          rw [Real.norm_of_nonneg (hprod01 z).1]; exact (hprod01 z).2)
    · by_cases hz : z < min x y
      · simp [hz]
      · rw [Set.indicator_of_notMem hz]; exact (hprod01 z).1
  linarith

private theorem theorem_2_3_window {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} (hX : IsStationaryStdGaussianSeq X P r)
    (hconv : IsConvexSeq r) (hr0 : Tendsto r atTop (𝓝 0))
    (hlog_top : Tendsto (fun n : ℕ ↦ r n * Real.log n) atTop atTop)
    (hmono : ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n → r m * Real.log m ≤ r n * Real.log n)
    (x y : ℝ) :
    Tendsto (fun β : ℝ ↦
        P.real (negFloorWindowEvent β (uStrongSeq r β x) X ∩
          posFloorWindowEvent β (uStrongSeq r β y) X))
      (𝓝[>] 0) (𝓝 (cdf (gaussianReal 0 1) (min x y))) := by
  have hcdf_cont : Continuous (fun t : ℝ ↦ cdf (gaussianReal 0 1) t) := by
    have hfun : (fun t : ℝ ↦ cdf (gaussianReal 0 1) t) = fun t ↦ 1 - gaussianQ t := by
      ext t; linarith [gaussianQ_eq_one_sub_cdf t]
    rw [hfun]; exact continuous_const.sub continuous_gaussianQ
  rw [Metric.tendsto_nhds]; intro δ hδ
  obtain ⟨η, hη_pos, hη_ball⟩ :=
    Metric.continuousAt_iff.mp (hcdf_cont.continuousAt (x := min x y)) (δ / 2) (by positivity)
  set ε : ℝ := min (η / 2) (δ / 4)
  have hε_pos : 0 < ε := by positivity
  have hε_lt_η : ε < η := (min_le_left _ _).trans_lt (half_lt_self hη_pos)
  have hcdf_up : cdf (gaussianReal 0 1) (min x y + ε) ≤
      cdf (gaussianReal 0 1) (min x y) + δ / 2 := by
    have hd := hη_ball (x := min x y + ε) (by
      rw [Real.dist_eq]; simpa [abs_of_pos hε_pos] using hε_lt_η)
    rw [Real.dist_eq, abs_lt] at hd; linarith [hd.2]
  filter_upwards [theorem_2_3_upper_bound hX hconv hr0 hlog_top hmono x y hε_pos,
    equicorr_window_lower_bound hX hconv hr0 hlog_top hmono x y (by positivity : 0 < δ / 2)]
    with β hup hlo
  rw [Real.dist_eq, abs_lt]
  have hε_le : ε ≤ δ / 4 := min_le_right _ _
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 2.3** (product-divergence formulation): for a stationary standard Gaussian sequence
`X` with convex autocorrelation sequence `r` satisfying `r n → 0`, `r n * Real.log n → +∞`, and
eventual monotonicity of `n ↦ r n * Real.log n`, the normalized joint crossing/last-exit
probability converges to `Φ(min x y)` as `β → 0⁺`. -/
theorem theorem_2_3_of_mul_log {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} (hX : IsStationaryStdGaussianSeq X P r)
    (hconv : IsConvexSeq r) (hr0 : Tendsto r atTop (𝓝 0))
    (hlog_top : Tendsto (fun n : ℕ ↦ r n * Real.log n) atTop atTop)
    (hmono : ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n → r m * Real.log m ≤ r n * Real.log n)
    (x y : ℝ) :
    Tendsto (fun β : ℝ ↦ P.real {ω | -(uStrongSeq r β x : EReal) ≤ firstCrossing β X ω ∧
        lastExit β X ω ≤ (uStrongSeq r β y : EReal)})
      (𝓝[>] 0) (𝓝 (cdf (gaussianReal 0 1) (min x y))) := by
  have htrunc := lemma_3_6 hX hconv hr0 hlog_top x y
  have hwin := theorem_2_3_window hX hconv hr0 hlog_top hmono x y
  rw [Metric.tendsto_nhds] at htrunc hwin ⊢
  intro δ hδ
  filter_upwards [htrunc (δ / 2) (by positivity), hwin (δ / 2) (by positivity)] with β h1 h2
  rw [Real.dist_eq, sub_zero, abs_abs] at h1
  rw [Real.dist_eq] at h2 ⊢
  have htri := abs_add_le
    (P.real {ω | -(uStrongSeq r β x : EReal) ≤ firstCrossing β X ω ∧
        lastExit β X ω ≤ (uStrongSeq r β y : EReal)} -
      P.real (negFloorWindowEvent β (uStrongSeq r β x) X ∩
        posFloorWindowEvent β (uStrongSeq r β y) X))
    (P.real (negFloorWindowEvent β (uStrongSeq r β x) X ∩
        posFloorWindowEvent β (uStrongSeq r β y) X) - cdf (gaussianReal 0 1) (min x y))
  have hsub : |P.real {ω | -(uStrongSeq r β x : EReal) ≤ firstCrossing β X ω ∧
          lastExit β X ω ≤ (uStrongSeq r β y : EReal)} -
        P.real (negFloorWindowEvent β (uStrongSeq r β x) X ∩
          posFloorWindowEvent β (uStrongSeq r β y) X)| +
      |P.real (negFloorWindowEvent β (uStrongSeq r β x) X ∩
          posFloorWindowEvent β (uStrongSeq r β y) X) - cdf (gaussianReal 0 1) (min x y)| < δ := by
    linarith
  simpa [sub_add_sub_cancel] using htri.trans_lt hsub

/-- **Theorem 2.3**: for a stationary standard Gaussian sequence `X` with convex autocorrelation
sequence `r` satisfying `r n → 0`, eventual positivity `∀ᶠ n, 0 < r n` (guarding against Lean's
totalized `0⁻¹ = 0`), `(r n * Real.log n)⁻¹ → 0`, and eventual antitone decay of
`n ↦ (r n * Real.log n)⁻¹`, the joint law of `(Υ_β(X), τ_β(X))` converges to `Φ(min x y)`. -/
theorem theorem_2_3 {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} (hX : IsStationaryStdGaussianSeq X P r)
    (hconv : IsConvexSeq r) (hr0 : Tendsto r atTop (𝓝 0))
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < r n)
    (hinv0 : Tendsto (fun n : ℕ ↦ (r n * Real.log n)⁻¹) atTop (𝓝 0))
    (hinv_mono : ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n →
      (r n * Real.log n)⁻¹ ≤ (r m * Real.log m)⁻¹)
    (x y : ℝ) :
    Tendsto (fun β : ℝ ↦ P.real {ω | -(uStrongSeq r β x : EReal) ≤ firstCrossing β X ω ∧
        lastExit β X ω ≤ (uStrongSeq r β y : EReal)})
      (𝓝[>] 0) (𝓝 (cdf (gaussianReal 0 1) (min x y))) := by
  have ⟨hlog_top, hmono⟩ :=
    (tendsto_inv_mul_log_zero_and_eventually_antitone_iff hpos).mp ⟨hinv0, hinv_mono⟩
  exact theorem_2_3_of_mul_log hX hconv hr0 hlog_top hmono x y

/-- **Counterexample to the literal manuscript statement of Lemma 3.6**: under all hypotheses of
Theorem 2.3 (witnessed by `invSqrtLogCorr`), taking `x = 1` and `y = 0` yields a strictly positive
limit `Φ 1 - Φ 0 > 0` for the literal difference `|P(Υ ≥ -u_β(x), τ ≤ u_β(x)) -
P(negFloorWindowEvent β (u_β(x)) X ∩ posFloorWindowEvent β (u_β(y)) X)|`, disproving convergence
to `0`. -/
theorem lemma_3_6_literal_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℤ → Ω → ℝ) (r : ℕ → ℝ) (x y : ℝ),
      IsStationaryStdGaussianSeq X P r ∧ IsConvexSeq r ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ n : ℕ, 0 < r n) ∧ Tendsto (fun n : ℕ ↦ (r n * Real.log n)⁻¹) atTop (𝓝 0) ∧
      (∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n → (r n * Real.log n)⁻¹ ≤ (r m * Real.log m)⁻¹) ∧
      Tendsto (fun n : ℕ ↦ r n * Real.log n) atTop atTop ∧
      (∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n → r m * Real.log m ≤ r n * Real.log n) ∧
      0 < cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) (min x y) ∧
      Tendsto (fun β : ℝ ↦
        |P.real {ω | -(uStrongSeq r β x : EReal) ≤ firstCrossing β X ω ∧
              lastExit β X ω ≤ (uStrongSeq r β x : EReal)} -
          P.real (negFloorWindowEvent β (uStrongSeq r β x) X ∩
              posFloorWindowEvent β (uStrongSeq r β y) X)|)
        (𝓝[>] 0) (𝓝 (cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) (min x y))) ∧
      ¬ Tendsto (fun β : ℝ ↦
        |P.real {ω | -(uStrongSeq r β x : EReal) ≤ firstCrossing β X ω ∧
              lastExit β X ω ≤ (uStrongSeq r β x : EReal)} -
          P.real (negFloorWindowEvent β (uStrongSeq r β x) X ∩
              posFloorWindowEvent β (uStrongSeq r β y) X)|)
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨Ω, _, P, X_arr, hX_arr⟩ := exists_isIndepCopyGaussianArray (d := 1)
    isCovarianceKernel_invSqrtLogCorr invSqrtLogCorr_zero
  let X : ℤ → Ω → ℝ := fun i ω ↦ X_arr i 0 ω
  have hX : IsStationaryStdGaussianSeq X P invSqrtLogCorr := hX_arr.column 0
  have hpos : ∀ n : ℕ, 0 < invSqrtLogCorr n := fun n ↦ by
    rw [invSqrtLogCorr_apply]
    have hlog : 0 < Real.log (Real.exp 2 + (n : ℝ)) := Real.log_pos (by
      have h1 : (1 : ℝ) < Real.exp 2 := by simp
      linarith [Nat.cast_nonneg (α := ℝ) n])
    positivity
  have ⟨hinv0, hinv_mono⟩ :=
    (tendsto_inv_mul_log_zero_and_eventually_antitone_iff (Eventually.of_forall hpos)).mpr
      ⟨tendsto_invSqrtLogCorr_mul_log, eventually_monotone_invSqrtLogCorr_mul_log⟩
  have hdiff_pos : 0 < cdf (gaussianReal 0 1) (1 : ℝ) - cdf (gaussianReal 0 1) (min 1 0) := by
    rw [min_eq_right zero_le_one]
    exact sub_pos.mpr (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero zero_lt_one)
  have h1 : Tendsto (fun β : ℝ ↦
      P.real {ω | -(uStrongSeq invSqrtLogCorr β 1 : EReal) ≤ firstCrossing β X ω ∧
        lastExit β X ω ≤ (uStrongSeq invSqrtLogCorr β 1 : EReal)})
      (𝓝[>] 0) (𝓝 (cdf (gaussianReal 0 1) 1)) := by
    simpa [min_self] using theorem_2_3_of_mul_log hX isConvexSeq_invSqrtLogCorr
      tendsto_invSqrtLogCorr_zero tendsto_invSqrtLogCorr_mul_log
      eventually_monotone_invSqrtLogCorr_mul_log 1 1
  have h2 : Tendsto (fun β : ℝ ↦
      P.real (negFloorWindowEvent β (uStrongSeq invSqrtLogCorr β 1) X ∩
        posFloorWindowEvent β (uStrongSeq invSqrtLogCorr β 0) X))
      (𝓝[>] 0) (𝓝 (cdf (gaussianReal 0 1) (min 1 0))) :=
    theorem_2_3_window hX isConvexSeq_invSqrtLogCorr tendsto_invSqrtLogCorr_zero
      tendsto_invSqrtLogCorr_mul_log eventually_monotone_invSqrtLogCorr_mul_log 1 0
  have hlim : Tendsto (fun β : ℝ ↦
      |P.real {ω | -(uStrongSeq invSqrtLogCorr β 1 : EReal) ≤ firstCrossing β X ω ∧
            lastExit β X ω ≤ (uStrongSeq invSqrtLogCorr β 1 : EReal)} -
        P.real (negFloorWindowEvent β (uStrongSeq invSqrtLogCorr β 1) X ∩
            posFloorWindowEvent β (uStrongSeq invSqrtLogCorr β 0) X)|)
      (𝓝[>] 0) (𝓝 (cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) (min 1 0))) := by
    have hsub := (h1.sub h2).abs; rwa [abs_of_pos hdiff_pos] at hsub
  refine ⟨Ω, inferInstance, P, X, invSqrtLogCorr, 1, 0, hX, isConvexSeq_invSqrtLogCorr,
    tendsto_invSqrtLogCorr_zero, hpos, hinv0, hinv_mono, tendsto_invSqrtLogCorr_mul_log,
    eventually_monotone_invSqrtLogCorr_mul_log, hdiff_pos, hlim, fun h0 ↦ ?_⟩
  exact hdiff_pos.ne' (tendsto_nhds_unique hlim h0)

/-! ### 3. Non-Vacuity Witnesses for Main Theorems, Corollary, and Comparison Lemma -/

/-- Non-vacuity witness for **Theorem 2.1**: for any `1 ≤ r ≤ d`, the i.i.d. `d`-column standard
Gaussian array satisfies all hypotheses of Theorem 2.1 (`r_cov n * log n → 0`) as well as its
joint and marginal Gumbel limit conclusions. -/
theorem nonvacuity_theorem_2_1 {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ℤ → Fin d → Ω → ℝ) (r_cov : ℕ → ℝ),
      IsIndepCopyGaussianArray X P r_cov ∧ r_cov 0 = 1 ∧
      Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 0) ∧
      (∀ x y : ℝ,
        Tendsto (fun β : ℝ ↦ P.real {ω | -(normUWeak d r β x : EReal) ≤
              firstCrossing β (orderStatSeq hr₁ hrd X) ω ∧
            lastExit β (orderStatSeq hr₁ hrd X) ω ≤ (normUWeak d r β y : EReal)})
          (𝓝[>] 0) (𝓝 (Real.exp (-(Real.exp (-x) + Real.exp (-y)))))) ∧
      (∀ x : ℝ,
        Tendsto (fun β : ℝ ↦ P.real {ω | -(normUWeak d r β x : EReal) ≤
            firstCrossing β (orderStatSeq hr₁ hrd X) ω})
          (𝓝[>] 0) (𝓝 (Real.exp (-Real.exp (-x))))) ∧
      (∀ y : ℝ,
        Tendsto (fun β : ℝ ↦ P.real {ω | lastExit β (orderStatSeq hr₁ hrd X) ω ≤
            (normUWeak d r β y : EReal)})
          (𝓝[>] 0) (𝓝 (Real.exp (-Real.exp (-y))))) := by
  obtain ⟨Ω, _, P, X, hX⟩ := exists_iid_isIndepCopyGaussianArray d
  refine ⟨Ω, inferInstance, P, X, (fun n ↦ if n = 0 then 1 else 0), hX, by simp, ?_,
    fun x y ↦ lemma_3_2 hX hr₁ hrd x y,
    fun x ↦ lemma_3_2_marginal_firstCrossing hX hr₁ hrd x,
    fun y ↦ lemma_3_2_marginal_lastExit hX hr₁ hrd y⟩
  exact tendsto_const_nhds.congr'
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ by simp [Nat.ne_of_gt hn])

private noncomputable def invLogShiftCorr (γ : ℝ) (n : ℕ) : ℝ :=
  γ / Real.log (Real.exp γ + (n : ℝ))

private theorem invLogShiftCorr_zero {γ : ℝ} (hγ : 0 < γ) : invLogShiftCorr γ 0 = 1 := by
  simp [invLogShiftCorr, hγ.ne']

private theorem invLogShiftCorr_pos {γ : ℝ} (hγ : 0 < γ) (n : ℕ) : 0 < invLogShiftCorr γ n := by
  have h1 : (1 : ℝ) < Real.exp γ := Real.one_lt_exp_iff.mpr hγ
  exact div_pos hγ (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))

private theorem isConvexSeq_invLogShiftCorr {γ : ℝ} (hγ : 0 < γ) :
    IsConvexSeq (invLogShiftCorr γ) := by
  let f : ℝ → ℝ := fun t ↦ (Real.log t)⁻¹
  have hderiv : ∀ x ∈ Set.Ioi (1 : ℝ), HasDerivAt f (-(x * (Real.log x) ^ 2)⁻¹) x := fun x hx ↦ by
    convert (Real.hasDerivAt_log (lt_trans zero_lt_one hx).ne').inv (Real.log_pos hx).ne' using 1
    ring
  have hmono : MonotoneOn (deriv f) (interior (Set.Ioi (1 : ℝ))) := by
    rw [isOpen_Ioi.interior_eq]; intro x hx y hy hxy
    rw [(hderiv x hx).deriv, (hderiv y hy).deriv, neg_le_neg_iff]
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hlogx : 0 < Real.log x := Real.log_pos hx
    exact inv_anti₀ (by positivity) (by gcongr; exact hx0.le.trans hxy)
  have hconv := hmono.convexOn_of_deriv (convex_Ioi (1 : ℝ))
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  rw [isConvexSeq_iff]; intro n
  have hexp : (1 : ℝ) < Real.exp γ := Real.one_lt_exp_iff.mpr hγ
  have ha : Real.exp γ + (n : ℝ) ∈ Set.Ioi (1 : ℝ) := by
    change 1 < Real.exp γ + (n : ℝ); linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb : Real.exp γ + ((n + 2 : ℕ) : ℝ) ∈ Set.Ioi (1 : ℝ) := by
    change 1 < Real.exp γ + ((n + 2 : ℕ) : ℝ); linarith [Nat.cast_nonneg (α := ℝ) (n + 2)]
  have hmid : (1 / 2 : ℝ) • (Real.exp γ + (n : ℝ)) +
      (1 / 2 : ℝ) • (Real.exp γ + ((n + 2 : ℕ) : ℝ)) = Real.exp γ + ((n + 1 : ℕ) : ℝ) := by
    simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring
  have hineq := hconv.2 ha hb (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hmid] at hineq
  simp only [invLogShiftCorr, div_eq_mul_inv, smul_eq_mul] at hineq ⊢; nlinarith

private theorem tendsto_invLogShiftCorr_zero (γ : ℝ) :
    Tendsto (invLogShiftCorr γ) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop <| Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_left atTop (Real.exp γ) tendsto_natCast_atTop_atTop)

private theorem tendsto_invLogShiftCorr_mul_log {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ invLogShiftCorr γ n * Real.log n) atTop (𝓝 γ) := by
  have hlog_rat : Tendsto (fun n : ℕ ↦
      Real.log (Real.exp γ + (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 1) := by
    have hlog1 : Tendsto (fun n : ℕ ↦ Real.log (1 + Real.exp γ / (n : ℝ))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp
        (by simpa using Tendsto.add (tendsto_const_nhds (x := (1 : ℝ)))
              (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
    have hsum : Tendsto (fun n : ℕ ↦
        1 + Real.log (1 + Real.exp γ / (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (hlog1.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hmul : Real.exp γ + (n : ℝ) = (n : ℝ) * (1 + Real.exp γ / (n : ℝ)) := by
      field_simp [hn_pos.ne']; ring
    rw [hmul, Real.log_mul hn_pos.ne' (by positivity), add_div, div_self hlogn.ne']
  have hlim : Tendsto (fun n : ℕ ↦
      γ * (Real.log (Real.exp γ + (n : ℝ)) / Real.log (n : ℝ))⁻¹) atTop (𝓝 γ) := by
    simpa using (tendsto_const_nhds (x := γ)).mul (hlog_rat.inv₀ one_ne_zero)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlogn : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  have hexp1 : (1 : ℝ) < Real.exp γ := Real.one_lt_exp_iff.mpr hγ
  have hlog_den : Real.log (Real.exp γ + (n : ℝ)) ≠ 0 :=
    (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  dsimp only [invLogShiftCorr]; field_simp [hlogn, hlog_den]

/-- Non-vacuity witness for **Theorem 2.2**: for every dimension `d ≥ 1` and parameter `γ > 0`,
there exists a `d`-column independent-copy stationary Gaussian array whose convex, strictly positive
autocorrelation sequence `r_cov` satisfies `r_cov 0 = 1`, `r_cov n → 0`,
`r_cov n * Real.log n → γ`, and the joint limit conclusions of Theorem 2.2 (parts 1 and 2). -/
theorem nonvacuity_theorem_2_2 {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ℤ → Fin d → Ω → ℝ) (r_cov : ℕ → ℝ),
      IsIndepCopyGaussianArray X P r_cov ∧ r_cov 0 = 1 ∧ IsConvexSeq r_cov ∧
      Tendsto r_cov atTop (𝓝 0) ∧ (∀ n : ℕ, 0 < r_cov n) ∧
      Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 γ) ∧
      (∀ x y : ℝ, Tendsto (fun β ↦ P.real {ω | -(normUStrongOne d β (normRho γ β) x : EReal) ≤
            firstCrossing β (orderStatSeq (le_refl 1) hd X) ω ∧
          lastExit β (orderStatSeq (le_refl 1) hd X) ω ≤
            (normUStrongOne d β (normRho γ β) y : EReal)})
        (𝓝[>] 0) (𝓝 (∫ z : Fin d → ℝ, Real.exp (-(d : ℝ)⁻¹ * ∑ j : Fin d,
          (Real.exp (-Real.sqrt (2 * γ) * (x - z j)) + Real.exp (-Real.sqrt (2 * γ) * (y - z j))))
          ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)))) ∧
      (∀ x y : ℝ, Tendsto (fun β ↦ P.real {ω | -(normUStrongFull d β (normRho γ β) x : EReal) ≤
            firstCrossing β (orderStatSeq hd le_rfl X) ω ∧
          lastExit β (orderStatSeq hd le_rfl X) ω ≤
            (normUStrongFull d β (normRho γ β) y : EReal)})
        (𝓝[>] 0) (𝓝 (∫ z : Fin d → ℝ,
          Real.exp (-(Real.exp (-Real.sqrt (2 * (d : ℝ)⁻¹ * γ) * (x - ∑ j : Fin d, z j)) +
            Real.exp (-Real.sqrt (2 * (d : ℝ)⁻¹ * γ) * (y - ∑ j : Fin d, z j))))
          ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)))) := by
  have hK := isCovarianceKernel_of_convex_tendsto_zero (isConvexSeq_invLogShiftCorr hγ)
    (tendsto_invLogShiftCorr_zero γ)
  obtain ⟨Ω, _, P, X, hX⟩ := exists_isIndepCopyGaussianArray (d := d) hK (invLogShiftCorr_zero hγ)
  exact ⟨Ω, inferInstance, P, X, invLogShiftCorr γ, hX, invLogShiftCorr_zero hγ,
    isConvexSeq_invLogShiftCorr hγ, tendsto_invLogShiftCorr_zero γ,
    invLogShiftCorr_pos hγ, tendsto_invLogShiftCorr_mul_log hγ,
    theorem_2_2_part1 hX hd hγ (tendsto_invLogShiftCorr_mul_log hγ),
    theorem_2_2_part2 hX hd hγ (tendsto_invLogShiftCorr_mul_log hγ)⟩

/-- Non-vacuity witness for **Theorem 2.3**: exhibits a stationary standard Gaussian sequence `X`
with strictly positive convex autocorrelation `r = invSqrtLogCorr` satisfying all hypotheses of
Theorem 2.3 (in both the reciprocal-log and product-log formulations) and the limiting distribution
`Φ(min x y)`. -/
theorem nonvacuity_theorem_2_3 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℤ → Ω → ℝ) (r : ℕ → ℝ),
      IsStationaryStdGaussianSeq X P r ∧ IsConvexSeq r ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ n : ℕ, 0 < r n) ∧ Tendsto (fun n : ℕ ↦ (r n * Real.log n)⁻¹) atTop (𝓝 0) ∧
      (∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n → (r n * Real.log n)⁻¹ ≤ (r m * Real.log m)⁻¹) ∧
      Tendsto (fun n : ℕ ↦ r n * Real.log n) atTop atTop ∧
      (∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n → r m * Real.log m ≤ r n * Real.log n) ∧
      (∀ x y : ℝ,
        Tendsto (fun β : ℝ ↦ P.real {ω | -(uStrongSeq r β x : EReal) ≤ firstCrossing β X ω ∧
            lastExit β X ω ≤ (uStrongSeq r β y : EReal)})
          (𝓝[>] 0) (𝓝 (cdf (gaussianReal 0 1) (min x y)))) := by
  obtain ⟨Ω, _, P, X_arr, hX_arr⟩ := exists_isIndepCopyGaussianArray (d := 1)
    isCovarianceKernel_invSqrtLogCorr invSqrtLogCorr_zero
  let X : ℤ → Ω → ℝ := fun i ω ↦ X_arr i 0 ω
  have hX : IsStationaryStdGaussianSeq X P invSqrtLogCorr := hX_arr.column 0
  have hpos : ∀ n : ℕ, 0 < invSqrtLogCorr n := fun n ↦ by
    rw [invSqrtLogCorr_apply]
    have hlog : 0 < Real.log (Real.exp 2 + (n : ℝ)) := Real.log_pos (by
      have : (1 : ℝ) < Real.exp 2 := by simp
      linarith [Nat.cast_nonneg (α := ℝ) n])
    positivity
  have ⟨hinv0, hinv_mono⟩ :=
    (tendsto_inv_mul_log_zero_and_eventually_antitone_iff (Eventually.of_forall hpos)).mpr
      ⟨tendsto_invSqrtLogCorr_mul_log, eventually_monotone_invSqrtLogCorr_mul_log⟩
  exact ⟨Ω, inferInstance, P, X, invSqrtLogCorr, hX, isConvexSeq_invSqrtLogCorr,
    tendsto_invSqrtLogCorr_zero, hpos, hinv0, hinv_mono, tendsto_invSqrtLogCorr_mul_log,
    eventually_monotone_invSqrtLogCorr_mul_log, fun x y ↦ theorem_2_3 hX isConvexSeq_invSqrtLogCorr
      tendsto_invSqrtLogCorr_zero (Eventually.of_forall hpos) hinv0 hinv_mono x y⟩

/-- Non-vacuity witness for **Corollary 2.1**: exhibits nontrivial stationary standard Gaussian
sequences satisfying Part 1 (weak dependence, with its joint Gumbel limit conclusion) and
Part 2 (strong dependence with `r n * Real.log n → γ > 0`, with its joint integral limit). -/
theorem nonvacuity_corollary_2_1 :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℤ → Ω → ℝ) (r_cov : ℕ → ℝ),
      IsStationaryStdGaussianSeq X P r_cov ∧
      Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 0) ∧
      (∀ x y : ℝ,
        Tendsto (fun β : ℝ ↦ P.real {ω | -(normUWeak 1 1 β x : EReal) ≤ firstCrossing β X ω ∧
            lastExit β X ω ≤ (normUWeak 1 1 β y : EReal)})
          (𝓝[>] 0) (𝓝 (Real.exp (-(Real.exp (-x) + Real.exp (-y))))))) ∧
    (∀ γ : ℝ, 0 < γ →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℤ → Ω → ℝ) (r_cov : ℕ → ℝ),
        IsStationaryStdGaussianSeq X P r_cov ∧ IsConvexSeq r_cov ∧
        Tendsto r_cov atTop (𝓝 0) ∧ (∀ n : ℕ, 0 < r_cov n) ∧
        Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 γ) ∧
        (∀ x y : ℝ, Tendsto (fun β ↦ P.real {ω | -(normUStrongFull 1 β (normRho γ β) x : EReal) ≤
              firstCrossing β X ω ∧
            lastExit β X ω ≤ (normUStrongFull 1 β (normRho γ β) y : EReal)})
          (𝓝[>] 0) (𝓝 (∫ z : ℝ, Real.exp (-(Real.exp (-Real.sqrt (2 * γ) * (x - z)) +
            Real.exp (-Real.sqrt (2 * γ) * (y - z)))) ∂(gaussianReal 0 1))))) := by
  constructor
  · obtain ⟨Ω, _, P, X_arr, r_cov, hX_arr, _, hr_lim, hjoint, _⟩ :=
      nonvacuity_theorem_2_1 (d := 1) (r := 1) le_rfl le_rfl
    let X : ℤ → Ω → ℝ := fun i ω ↦ X_arr i 0 ω
    have horder : orderStatSeq (le_refl 1) (le_refl 1) X_arr = X := by
      ext i ω; exact orderStatSeq_one_eq_sup' (le_refl 1) X_arr i ω
    refine ⟨Ω, inferInstance, P, X, r_cov, hX_arr.column 0, hr_lim, fun x y ↦ ?_⟩
    simpa [horder] using hjoint x y
  · intro γ hγ
    obtain ⟨Ω, _, P, X_arr, r_cov, hX_arr, _, hconv, hr0, hpos, hlim, _⟩ :=
      nonvacuity_theorem_2_2 (d := 1) le_rfl hγ
    exact ⟨Ω, inferInstance, P, (fun i ω ↦ X_arr i 0 ω), r_cov, hX_arr.column 0, hconv, hr0, hpos,
      hlim, corollary_2_1_part2 (hX_arr.column 0) hγ hlim⟩

/-- Non-vacuity and nontriviality witness for **Lemma 3.1**: constructs two `2 × 2` Gaussian random
arrays `Y` and `Z` on a single probability space `(Ω, P)` with standard normal entries, mutually
independent columns, strictly sub-unit cross-time correlations `σ i j = 1 / 2 < 1`, distinct
column covariances `cov(Y_{0,0}, Y_{1,0}) = 1 / 2 ≠ 0 = cov(Z_{0,0}, Z_{1,0})`, and positive
thresholds `u = 1`, verifying the order-statistic comparison inequality with a positive constant `K`
for `1 ≤ r ≤ 2`. -/
theorem nonvacuity_lemma_3_1 {r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ 2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Y Z : Ω → Fin 2 → Fin 2 → ℝ) (σ : Fin 2 → Fin 2 → ℝ) (u : Fin 2 → ℝ) (K : ℝ),
      IsProbabilityMeasure P ∧ HasGaussianLaw Y P ∧ HasGaussianLaw Z P ∧
      (∀ i k, ∫ ω, Y ω i k ∂P = 0) ∧ (∀ i k, ∫ ω, Z ω i k ∂P = 0) ∧
      (∀ i k, Var[fun ω ↦ Y ω i k; P] = 1) ∧ (∀ i k, Var[fun ω ↦ Z ω i k; P] = 1) ∧
      (∀ i j k l, k ≠ l → cov[fun ω ↦ Y ω i k, fun ω ↦ Y ω j l; P] = 0) ∧
      (∀ i j k l, k ≠ l → cov[fun ω ↦ Z ω i k, fun ω ↦ Z ω j l; P] = 0) ∧
      (∀ i j, i < j → ∀ k l,
        max |cov[fun ω ↦ Z ω i k, fun ω ↦ Z ω j l; P]|
            |cov[fun ω ↦ Y ω i k, fun ω ↦ Y ω j l; P]| ≤ σ i j) ∧
      (∀ i j, i < j → 0 ≤ σ i j ∧ σ i j < 1) ∧ (∀ i, 0 < u i) ∧ 0 < K ∧
      (∃ i j, i < j ∧ ∃ k,
        cov[fun ω ↦ Y ω i k, fun ω ↦ Y ω j k; P] ≠
          cov[fun ω ↦ Z ω i k, fun ω ↦ Z ω j k; P]) ∧
      |P.real {ω | ∀ i : Fin 2, TauCeti.orderStatistic ⟨2 - r, by omega⟩ (Y ω i) ≤ u i} -
        P.real {ω | ∀ i : Fin 2, TauCeti.orderStatistic ⟨2 - r, by omega⟩ (Z ω i) ≤ u i}| ≤
        K * ∑ k : Fin 2, ∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ i < j),
          |cov[fun ω ↦ Y ω i k, fun ω ↦ Y ω j k; P] -
            cov[fun ω ↦ Z ω i k, fun ω ↦ Z ω j k; P]| / (u i * u j) ^ (r - 1) *
            Real.exp (-(r : ℝ) * (u i ^ 2 + u j ^ 2) / (2 * (1 + σ i j))) := by
  let φ : ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) →
      EuclideanSpace ℝ ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) := fun p ↦ match p with
    | Sum.inl (i, k) => if i = 0 then
          EuclideanSpace.single (Sum.inl ((0 : Fin 2), k)) 1
        else
          (1 / 2 : ℝ) • EuclideanSpace.single (Sum.inl ((0 : Fin 2), k)) 1 +
          (Real.sqrt 3 / 2) • EuclideanSpace.single (Sum.inl ((1 : Fin 2), k)) 1
    | Sum.inr a => EuclideanSpace.single (Sum.inr a) 1
  let Kker : ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) →
      ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) → ℝ := fun p q ↦ inner ℝ (φ p) (φ q)
  have hK : IsCovarianceKernel Kker := isCovarianceKernel_inner φ
  let P : Measure (((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) → ℝ) := gaussianProcessLaw 0 Kker hK
  let Y : (((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) → ℝ) → Fin 2 → Fin 2 → ℝ :=
    fun ω i k ↦ ω (Sum.inl (i, k))
  let Z : (((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) → ℝ) → Fin 2 → Fin 2 → ℝ :=
    fun ω i k ↦ ω (Sum.inr (i, k))
  have hproc := isGaussianProcess_eval_gaussianProcessLaw 0 Kker hK
  have hY_law : HasGaussianLaw Y P := by
    let S : Finset ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) :=
      (Finset.univ : Finset (Fin 2 × Fin 2)).image Sum.inl
    let L : (S → ℝ) →L[ℝ] (Fin 2 → Fin 2 → ℝ) := ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ)
        ⟨Sum.inl (i, k), Finset.mem_image.mpr ⟨(i, k), Finset.mem_univ _, rfl⟩⟩
    exact HasGaussianLaw.map_of_measurable L (hproc.hasGaussianLaw S) L.continuous.measurable
  have hZ_law : HasGaussianLaw Z P := by
    let S : Finset ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) :=
      (Finset.univ : Finset (Fin 2 × Fin 2)).image Sum.inr
    let L : (S → ℝ) →L[ℝ] (Fin 2 → Fin 2 → ℝ) := ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ)
        ⟨Sum.inr (i, k), Finset.mem_image.mpr ⟨(i, k), Finset.mem_univ _, rfl⟩⟩
    exact HasGaussianLaw.map_of_measurable L (hproc.hasGaussianLaw S) L.continuous.measurable
  have hsingle : ∀ a b : (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2),
      inner ℝ (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ)) =
        if a = b then 1 else 0 := fun a b ↦ by
    rw [EuclideanSpace.inner_single_left, EuclideanSpace.single, PiLp.single_apply]; simp
  have hφ_inl : ∀ i k : Fin 2, φ (Sum.inl (i, k)) =
      (if i = 0 then (1 : ℝ) else 1 / 2) • EuclideanSpace.single (Sum.inl ((0 : Fin 2), k)) 1 +
      (if i = 0 then (0 : ℝ) else Real.sqrt 3 / 2) •
        EuclideanSpace.single (Sum.inl ((1 : Fin 2), k)) 1 := fun i k ↦ by
    by_cases hi : i = 0 <;> simp [φ, hi]
  have hcovY : ∀ i j k l : Fin 2, cov[fun ω ↦ Y ω i k, fun ω ↦ Y ω j l; P] =
      if k = l then (if i = j then 1 else 1 / 2) else 0 := fun i j k l ↦ by
    rw [covariance_eval_gaussianProcessLaw 0 Kker hK (Sum.inl (i, k)) (Sum.inl (j, l))]
    dsimp only [Kker]
    rw [hφ_inl i k, hφ_inl j l, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      hsingle, hsingle, hsingle, hsingle]
    fin_cases i <;> fin_cases j <;> by_cases hkl : k = l <;> simp [hkl, Prod.ext_iff]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hcovZ : ∀ i j k l : Fin 2, cov[fun ω ↦ Z ω i k, fun ω ↦ Z ω j l; P] =
      if i = j ∧ k = l then 1 else 0 := fun i j k l ↦ by
    rw [covariance_eval_gaussianProcessLaw 0 Kker hK (Sum.inr (i, k)) (Sum.inr (j, l))]
    dsimp only [Kker, φ]; rw [hsingle]; simp [Prod.ext_iff]
  have hmeanY : ∀ i k, ∫ ω, Y ω i k ∂P = 0 := fun i k ↦
    integral_eval_gaussianProcessLaw 0 Kker hK (Sum.inl (i, k))
  have hmeanZ : ∀ i k, ∫ ω, Z ω i k ∂P = 0 := fun i k ↦
    integral_eval_gaussianProcessLaw 0 Kker hK (Sum.inr (i, k))
  have hvarY : ∀ i k, Var[fun ω ↦ Y ω i k; P] = 1 := fun i k ↦ by
    rw [← covariance_self (measurable_pi_apply _).aemeasurable, hcovY]; simp
  have hvarZ : ∀ i k, Var[fun ω ↦ Z ω i k; P] = 1 := fun i k ↦ by
    rw [← covariance_self (measurable_pi_apply _).aemeasurable, hcovZ]; simp
  let σ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let u : Fin 2 → ℝ := fun _ ↦ 1
  let K : ℝ := orderStatComparisonConst 2 r (1 / 2)
  have hcomp := orderStat_gaussian_comparison_le_of_hasGaussianLaw (P₁ := P) (P₂ := P)
    (n := 2) (d := 2) hr₁ hrd hY_law hZ_law hmeanY hmeanZ hvarY hvarZ
    (fun i j k l hkl ↦ by rw [hcovY]; simp [hkl])
    (fun i j k l hkl ↦ by rw [hcovZ]; simp [hkl])
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (fun i j hij k ↦ by rw [hcovY, hcovZ]; simp [hij.ne])
    (fun _ _ _ ↦ le_rfl) (fun _ ↦ zero_lt_one)
  refine ⟨_, inferInstance, P, Y, Z, σ, u, K, inferInstance, hY_law, hZ_law, hmeanY, hmeanZ,
    hvarY, hvarZ, fun i j k l hkl ↦ by rw [hcovY]; simp [hkl],
    fun i j k l hkl ↦ by rw [hcovZ]; simp [hkl], ?_, fun _ _ _ ↦ by norm_num,
    fun _ ↦ zero_lt_one, orderStatComparisonConst_pos hr₁ hrd (by norm_num) (by norm_num),
    ⟨0, 1, by decide, 0, by rw [hcovY, hcovZ]; norm_num⟩, hcomp⟩
  intro i j hij k l
  rw [hcovY, hcovZ]; by_cases hkl : k = l <;> simp [hij.ne, hkl] <;> norm_num

end

end Papers.arxiv_2303_01088
