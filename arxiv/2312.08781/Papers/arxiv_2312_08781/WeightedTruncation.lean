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
public import Papers.arxiv_2312_08781.VonBahrEsseen

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.PNat.Basic

/-!
# Weighted Truncation and Sublinear Complete Convergence Reductions

This module formalizes the truncation decompositions and intermediate series reductions from
Section 4 of Wu and Wang ("The von Bahr-Esseen type inequality under sub-linear expectations and
applications", `arXiv:2312.08781v1`) under standard Lean axioms, proving the `I₂` tail-union
series bound, the unconditional `0 < p < 1` complete convergence reduction, and the `1 ≤ p < 2`
von Bahr–Esseen reduction conditional on truncated centering decay.

## Main declarations

* `Papers.arxiv_2312_08781.complete_conv_tail_I2_summable`: convergence of the union-tail
  series `I₂` from `lemma3_2_i_mp` and identical distribution under `HasPengSameDist`.
* `Papers.arxiv_2312_08781.complete_conv_lt_one`: complete convergence for weighted sums in the
  `0 < p < 1` regime using `(Max.max |X| 1) ^ q'` and `lemma3_3_max_abs_one`.
* `Papers.arxiv_2312_08781.complete_conv_ge_one_of_centering`: complete convergence for weighted
  sums in the `1 ≤ p < 2` regime via `thm2_2_upper_toReal`, `lemma3_3_of_one_le`, and truncated
  mean decay.

## Source correspondence

Corresponds to the first half of the proofs of Theorems 2.4 and 2.5 in Section 4 of
`main.tex`:
- Union-tail `I₂` series bound: `complete_conv_tail_I2_summable`.
- Case 1 (`0 < p < 1`): `complete_conv_lt_one`.
- Case 2 (`1 ≤ p < 2`) reduction to truncated centering decay (`I₃` via Theorem 2.2 and
  Lemma 3.3): `complete_conv_ge_one_of_centering`.

## Formalization Notes

In Case 1 (`0 < p < 1`), applying Lemma 3.3 directly to `|X|^{q'} g(μ X / n^α)` with `p < q' < 1`
encounters the `C_{l,Lip}(ℝ)` cusp issue documented in `SmoothCutoffs.lean`; bounding the
truncated moment via `(Max.max |X| 1)^{q'} g(μ X / n^α) ∈ 𝓗` (`lemma3_3_max_abs_one`) proves the
`0 < p < 1` case unconditionally.
-/

public section

open ProbabilityTheory MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal

namespace Papers.arxiv_2312_08781

/-! ### 1. Arithmetic, summability, and slow-variation helpers -/

section AuxHelpers

private lemma summable_pnat_iff_nat {f : ℕ → ℝ} :
    Summable (fun n : ℕ+ ↦ f (n : ℕ)) ↔ Summable f := by
  let e : ℕ ≃ ℕ+ :=
    { toFun := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
      invFun := fun n ↦ (n : ℕ) - 1
      left_inv := fun k ↦ Nat.add_sub_cancel k 1
      right_inv := fun n ↦ Subtype.ext (Nat.sub_add_cancel n.pos) }
  rw [← Equiv.summable_iff e]; exact summable_nat_add_iff 1

private lemma summable_of_eventually_ge_pnat {f g : ℕ+ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hg : Summable g) (N₀ : ℕ+) (C : ℝ) (hle : ∀ n ≥ N₀, f n ≤ C * g n) :
    Summable f := by
  let e : ℕ ≃ ℕ+ :=
    { toFun := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
      invFun := fun n ↦ (n : ℕ) - 1
      left_inv := fun k ↦ Nat.add_sub_cancel k 1
      right_inv := fun n ↦ Subtype.ext (Nat.sub_add_cancel n.pos) }
  have hg₀ : Summable (g ∘ e) := (Equiv.summable_iff e).mpr hg
  have hf₀_shift : Summable (fun k ↦ (f ∘ e) (k + (N₀ : ℕ))) := by
    refine Summable.of_nonneg_of_le (fun k ↦ hf _) (fun k ↦ ?_)
      ((summable_nat_add_iff (N₀ : ℕ)).mpr (hg₀.mul_left C))
    have hge : N₀ ≤ e (k + (N₀ : ℕ)) := by change (N₀ : ℕ) ≤ k + (N₀ : ℕ) + 1; omega
    exact hle _ hge
  exact (Equiv.summable_iff e).mp ((summable_nat_add_iff (N₀ : ℕ)).mp hf₀_shift)

private lemma rpow_le_rpow_add_one {x γ q : ℝ} (hx : 0 ≤ x) (hγ : 0 < γ) (hγq : γ ≤ q) :
    x ^ γ ≤ x ^ q + 1 := by
  rcases le_or_gt x 1 with hx1 | hx1
  · calc x ^ γ ≤ 1 ^ γ := Real.rpow_le_rpow hx hx1 hγ.le
      _ = 1 := Real.one_rpow γ
      _ ≤ x ^ q + 1 := le_add_of_nonneg_left (Real.rpow_nonneg hx q)
  · calc x ^ γ ≤ x ^ q := Real.rpow_le_rpow_of_exponent_le hx1.le hγq
      _ ≤ x ^ q + 1 := le_add_of_nonneg_right zero_le_one

private lemma weight_sum_bound_of_rpow {a : ℕ+ → ℕ+ → ℝ} {q C γ : ℝ}
    (ha_nn : ∀ n i : ℕ+, i ≤ n → 0 ≤ a n i)
    (ha_bound : ∀ n : ℕ+, ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i ^ q ≤ C * (n : ℝ))
    (hγ0 : 0 < γ) (hγq : γ ≤ q) (n : ℕ+) :
    ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i ^ γ ≤ (C + 1) * (n : ℝ) := by
  have h1 : ∀ i ∈ Finset.Icc (1 : ℕ+) n, a n i ^ γ ≤ a n i ^ q + 1 := fun i hi ↦
    rpow_le_rpow_add_one (ha_nn n i (Finset.mem_Icc.mp hi).2) hγ0 hγq
  calc ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i ^ γ
      ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) n, (a n i ^ q + 1) := Finset.sum_le_sum h1
    _ = (∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i ^ q) + (n : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, PNat.card_Icc, nsmul_eq_mul, mul_one]
        simp
    _ ≤ C * (n : ℝ) + (n : ℝ) := add_le_add (ha_bound n) le_rfl
    _ = (C + 1) * (n : ℝ) := by ring

private lemma rpow_add_le_add_rpow_of_le_one {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr0 : 0 < r) (hr1 : r ≤ 1) : (a + b) ^ r ≤ a ^ r + b ^ r := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, Real.zero_rpow hr0.ne']
  · have hfa : a / (a + b) ≤ (a / (a + b)) ^ r := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        (div_nonneg ha hpos.le) ((div_le_one hpos).mpr (by linarith)) hr0.le hr1
    have hfb : b / (a + b) ≤ (b / (a + b)) ^ r := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        (div_nonneg hb hpos.le) ((div_le_one hpos).mpr (by linarith)) hr0.le hr1
    have hsum1 : 1 ≤ (a / (a + b)) ^ r + (b / (a + b)) ^ r := by
      calc (1 : ℝ) = a / (a + b) + b / (a + b) := by
            rw [← add_div, div_self hpos.ne']
        _ ≤ (a / (a + b)) ^ r + (b / (a + b)) ^ r := add_le_add hfa hfb
    rw [Real.div_rpow ha hpos.le, Real.div_rpow hb hpos.le, ← add_div] at hsum1
    simpa only [one_mul] using (le_div_iff₀ (Real.rpow_pos_of_pos hpos r)).mp hsum1

private lemma finset_sum_rpow_le_sum_rpow {ι : Type*} (s : Finset ι) {u : ι → ℝ}
    (hu : ∀ i ∈ s, 0 ≤ u i) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∑ i ∈ s, u i) ^ r ≤ ∑ i ∈ s, u i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr0.ne']
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hui : 0 ≤ u i := hu i (Finset.mem_insert_self i t)
    have hut : 0 ≤ ∑ j ∈ t, u j := Finset.sum_nonneg fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)
    exact (rpow_add_le_add_rpow_of_le_one hui hut hr0 hr1).trans
      (add_le_add le_rfl (ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)))

private lemma abs_clamp_eq_min_abs {R x : ℝ} (hR : 0 ≤ R) :
    |max (-R) (min x R)| = min |x| R := by
  rcases le_total x (-R) with h1 | h1
  · rw [min_eq_left (h1.trans (by linarith)), max_eq_left h1, abs_neg, abs_of_nonneg hR,
      abs_of_nonpos (h1.trans (neg_nonpos.mpr hR)), min_eq_right (by linarith)]
  · rcases le_total x R with h2 | h2
    · rw [min_eq_left h2, max_eq_right h1, min_eq_left (abs_le.mpr ⟨h1, h2⟩)]
    · rw [min_eq_right h2, max_eq_right (by linarith), abs_of_nonneg hR,
        abs_of_nonneg (hR.trans h2), min_eq_right h2]


private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, ((f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, ih]

end AuxHelpers

/-! ### 2. Capacity tail series (`I₂`) and sublinear `0 < p < 1` case -/

section CommonTailAndSmallP

private lemma isPengBoundedLip_one_sub_radialCutoff_div {μ R : ℝ} (hR : 0 < R) :
    IsPengBoundedLip (fun x : ℝ ↦ 1 - pengRadialCutoff μ (x / R)) := by
  have hlin : LipschitzWith ⟨R⁻¹, (inv_pos.mpr hR).le⟩ (fun x : ℝ ↦ x / R) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hR, div_eq_inv_mul]; rfl
  exact (isPengBoundedLip_const 1).sub
    ((isPengBoundedLip_pengRadialCutoff μ).comp_lipschitzWith hlin)

private lemma pengUpperCapacity_abs_gt_le_sameDist {Ω : Type*} [MeasurableSpace Ω]
    {𝓗 : Set (Ω → ℝ)} {Eh : (Ω → ℝ) → EReal} (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {X Y : Ω → ℝ} (hX : X ∈ 𝓗) (hY : Y ∈ 𝓗) (hid : HasPengSameDist Eh Y Eh X)
    {R : ℝ} (hR : 0 < R) :
    pengUpperCapacity 𝓗 Eh {ω | R < |Y ω|} ≤
      pengUpperCapacity 𝓗 Eh {ω | (1 / 2 : ℝ) * R < |X ω|} := by
  let φ : ℝ → ℝ := fun x ↦ 1 - pengRadialCutoff (1 / 2) (x / R)
  have hφ_lip : IsPengBoundedLip φ := isPengBoundedLip_one_sub_radialCutoff_div hR
  have hY_dom : ∀ ω, ({ω | R < |Y ω|} : Set Ω).indicator (1 : Ω → ℝ) ω ≤ φ (Y ω) := fun ω ↦ by
    have hL1 := (pengRadialCutoff_sandwich_L1 (by norm_num : (1 / 2 : ℝ) < 1) (Y ω / R)).2.1
    by_cases hω : R < |Y ω|
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      have hgt1 : Y ω / R ∈ {x : ℝ | 1 < |x|} := by
        change 1 < |Y ω / R|; rw [abs_div, abs_of_pos hR]; exact (one_lt_div hR).mpr hω
      rw [Set.indicator_of_mem hgt1, Pi.one_apply] at hL1; exact hL1
    · rw [Set.indicator_of_notMem hω]; dsimp only [φ]
      rw [sub_nonneg]; exact pengRadialCutoff_le_one _ _
  have hX_dom : ∀ ω, φ (X ω) ≤ ({ω | (1 / 2 : ℝ) * R < |X ω|} : Set Ω).indicator (1 : Ω → ℝ) ω :=
    fun ω ↦ by
    have hL1 := (pengRadialCutoff_sandwich_L1 (by norm_num : (1 / 2 : ℝ) < 1) (X ω / R)).2.2
    by_cases hω : (1 / 2 : ℝ) * R < |X ω|
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      dsimp only [φ]; rw [sub_le_self_iff]; exact pengRadialCutoff_nonneg _ _
    · rw [Set.indicator_of_notMem hω]
      have hle : X ω / R ∉ {x : ℝ | (1 / 2 : ℝ) < |x|} := by
        change ¬ (1 / 2 : ℝ) < |X ω / R|
        rw [abs_div, abs_of_pos hR, not_lt]; exact (div_le_iff₀ hR).mpr (not_lt.mp hω)
      rw [Set.indicator_of_notMem hle] at hL1; exact hL1
  have h_eq := hid.apply_eq_of_boundedLip hEh hY hφ_lip
  have h1 := hEh.pengUpperCapacity_le_of_indicator_le
    (hEh.isPengObservableSpace.comp_one hY hφ_lip.isPengLocalLip) hY_dom
  have h2 := hEh.le_pengUpperCapacity_of_le_indicator
    (hEh.isPengObservableSpace.comp_one hX hφ_lip.isPengLocalLip) hX_dom
  rw [← EReal.coe_le_coe_iff]
  exact h1.trans (h_eq ▸ h2)

/-- Weighted tail-capacity series bound: Choquet integrability of `|X|^p * l(|X|^(1/α))` implies
convergence of `∑ n^(α*p - 2) * l(n) * V(⋃_{i=1}^n {|X_i| > n^α})` for identically distributed
observables. -/
theorem complete_conv_tail_I2_summable {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} (hEh : IsPengSublinearExpectation 𝓗 Eh) {p α : ℝ}
    (hp0 : 0 < p) (hα : 0 < α) {X : Ω → ℝ} {Xseq : ℕ+ → Ω → ℝ}
    (hX : X ∈ 𝓗) (hXseq : ∀ n, Xseq n ∈ 𝓗) (hid : ∀ n, HasPengSameDist Eh (Xseq n) Eh X)
    {l : ℝ → ℝ} (hl : Asymptotics.IsSlowlyVarying l) (hl_meas : Measurable l)
    (hl_pos : ∀ x > 0, 0 < l x)
    (hC : ChoquetIntegrable (pengUpperCapacity 𝓗 Eh)
      (fun ω ↦ |X ω| ^ p * l (|X ω| ^ (1 / α)))) :
    Summable (fun n : ℕ+ ↦
      (n : ℝ) ^ (α * p - 2) * l (n : ℝ) *
        pengUpperCapacity 𝓗 Eh (⋃ i ∈ Finset.Icc (1 : ℕ+) n, {ω | (n : ℝ) ^ α < |Xseq i ω|})) := by
  have hmp := lemma3_2_i_mp hEh hp0 hα hl hl_meas hl_pos hC (c₀ := 1 / 2) (by norm_num)
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hl_pos _ (Nat.cast_pos.mpr n.pos)).le)
    (hEh.pengUpperCapacity_nonneg _)) (fun n ↦ ?_) hmp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hna_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
  have hunion : pengUpperCapacity 𝓗 Eh
      (⋃ i ∈ Finset.Icc (1 : ℕ+) n, {ω | (n : ℝ) ^ α < |Xseq i ω|}) ≤
      (n : ℝ) * pengUpperCapacity 𝓗 Eh {ω | (1 / 2 : ℝ) * (n : ℝ) ^ α < |X ω|} := by
    calc pengUpperCapacity 𝓗 Eh (⋃ i ∈ Finset.Icc (1 : ℕ+) n, {ω | (n : ℝ) ^ α < |Xseq i ω|})
        ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) n,
            pengUpperCapacity 𝓗 Eh {ω | (n : ℝ) ^ α < |Xseq i ω|} :=
          hEh.pengUpperCapacity_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ Finset.Icc (1 : ℕ+) n,
            pengUpperCapacity 𝓗 Eh {ω | (1 / 2 : ℝ) * (n : ℝ) ^ α < |X ω|} :=
          Finset.sum_le_sum fun i _ ↦
            pengUpperCapacity_abs_gt_le_sameDist hEh hX (hXseq i) (hid i) hna_pos
      _ = (n : ℝ) * pengUpperCapacity 𝓗 Eh {ω | (1 / 2 : ℝ) * (n : ℝ) ^ α < |X ω|} := by
          rw [Finset.sum_const, PNat.card_Icc, nsmul_eq_mul]; simp
  have hpow_eq : (n : ℝ) ^ (α * p - 2) * (n : ℝ) = (n : ℝ) ^ (α * p - 1) := by
    conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hpref_nn : 0 ≤ (n : ℝ) ^ (α * p - 2) * l (n : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hn_pos.le _) (hl_pos _ hn_pos).le
  calc (n : ℝ) ^ (α * p - 2) * l (n : ℝ) *
        pengUpperCapacity 𝓗 Eh (⋃ i ∈ Finset.Icc (1 : ℕ+) n, {ω | (n : ℝ) ^ α < |Xseq i ω|})
      ≤ (n : ℝ) ^ (α * p - 2) * l (n : ℝ) *
          ((n : ℝ) * pengUpperCapacity 𝓗 Eh {ω | (1 / 2 : ℝ) * (n : ℝ) ^ α < |X ω|}) :=
        mul_le_mul_of_nonneg_left hunion hpref_nn
    _ = (n : ℝ) ^ (α * p - 1) * l (n : ℝ) *
          pengUpperCapacity 𝓗 Eh {ω | (1 / 2 : ℝ) * (n : ℝ) ^ α < |X ω|} := by
        rw [← hpow_eq]; ring

/-- Sublinear weighted complete convergence in the `0 < p < 1` regime: proved unconditionally via
the regularized modulus `(Max.max |X| 1) ^ q'` and `lemma3_3_max_abs_one`. -/
theorem complete_conv_lt_one {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} (hEh : IsPengSublinearExpectation 𝓗 Eh) {p α q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hα : 0 < α) (hpq : p < q)
    {X : Ω → ℝ} {Xseq : ℕ+ → Ω → ℝ}
    (hX : X ∈ 𝓗) (hXseq : ∀ n, Xseq n ∈ 𝓗) (hid : ∀ n, HasPengSameDist Eh (Xseq n) Eh X)
    {l : ℝ → ℝ} (hl : Asymptotics.IsSlowlyVarying l) (hl_meas : Measurable l)
    (hl_pos : ∀ x > 0, 0 < l x)
    {a : ℕ+ → ℕ+ → ℝ} (ha_nn : ∀ n i : ℕ+, i ≤ n → 0 ≤ a n i)
    (ha_bound : ∃ C > (0 : ℝ), ∀ n : ℕ+, ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i ^ q ≤ C * (n : ℝ))
    (hC : ChoquetIntegrable (pengUpperCapacity 𝓗 Eh)
      (fun ω ↦ |X ω| ^ p * l (|X ω| ^ (1 / α))))
    {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ+ ↦
      (n : ℝ) ^ (α * p - 2) * l (n : ℝ) *
        pengUpperCapacity 𝓗 Eh
          {ω | ε * (n : ℝ) ^ α < ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω}) := by
  obtain ⟨C, _, hC_bd⟩ := ha_bound
  let q' : ℝ := min 1 q
  have hpq' : p < q' := lt_min hp1 hpq
  have hq'0 : 0 < q' := hp0.trans hpq'
  have hq'1 : q' ≤ 1 := min_le_left 1 q
  have hq'q : q' ≤ q := min_le_right 1 q
  have h_I2 := complete_conv_tail_I2_summable hEh hp0 hα hX hXseq hid hl hl_meas hl_pos hC
  have h_I1_l3 := lemma3_3_max_abs_one hEh hX (μ := 1 / 2) (by norm_num) (by norm_num)
    hα hp0 hpq' hl hl_meas hl_pos hC
  let ψ : ℕ+ → ℝ → ℝ := fun n x ↦
    (Max.max |x| 1) ^ q' * pengRadialCutoff (1 / 2) ((1 / 2) * x / (n : ℝ) ^ α)
  have hψ_lip : ∀ n : ℕ+, IsPengLocalLip (ψ n) := fun n ↦ by
    have hcut : IsPengLocalLip
        (fun x : ℝ ↦ pengRadialCutoff (1 / 2) ((1 / 2) * x / (n : ℝ) ^ α)) := by
      have hlin : IsPengLocalLip (fun x : ℝ ↦ ((1 / 2) / (n : ℝ) ^ α) * x) :=
        isPengLocalLip_id.smul _
      simpa only [show ∀ x : ℝ, (1 / 2 : ℝ) / (n : ℝ) ^ α * x = (1 / 2) * x / (n : ℝ) ^ α by
        intro x; ring] using (isPengBoundedLip_pengRadialCutoff (1 / 2)).isPengLocalLip.comp hlin
    exact (isPengLocalLip_max_abs_one_rpow hq'0.le).mul hcut
  have hψ_bdd : ∀ n : ℕ+, ∀ x : ℝ, |ψ n x| ≤ (max (2 * (n : ℝ) ^ α) 1) ^ q' := fun n x ↦ by
    dsimp only [ψ]
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (pengRadialCutoff_nonneg _ _))]
    rcases le_or_gt |x| (2 * (n : ℝ) ^ α) with hx | hx
    · calc (Max.max |x| 1) ^ q' * pengRadialCutoff (1 / 2) ((1 / 2) * x / (n : ℝ) ^ α)
          ≤ (Max.max |x| 1) ^ q' * 1 :=
            mul_le_mul_of_nonneg_left (pengRadialCutoff_le_one _ _)
              (Real.rpow_nonneg (by positivity) _)
        _ = (Max.max |x| 1) ^ q' := mul_one _
        _ ≤ (max (2 * (n : ℝ) ^ α) 1) ^ q' :=
            Real.rpow_le_rpow (by positivity) (max_le_max hx le_rfl) hq'0.le
    · have hn_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos (Nat.cast_pos.mpr n.pos) α
      have h1 : 1 ≤ |(1 / 2) * x / (n : ℝ) ^ α| := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num), abs_of_pos hn_pos, one_le_div hn_pos]
        linarith
      rw [pengRadialCutoff_eq_zero (by norm_num : (1 / 2 : ℝ) < 1) h1, mul_zero]
      exact Real.rpow_nonneg (by positivity) _
  have h_cap_I1 : ∀ n : ℕ+,
      pengUpperCapacity 𝓗 Eh
        {ω | ε * (n : ℝ) ^ α < ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω} ≤
      ((C + 1) / ε ^ q') * (n : ℝ) ^ (1 - α * q') * (Eh (fun ω ↦ ψ n (X ω))).toReal +
      pengUpperCapacity 𝓗 Eh
        (⋃ i ∈ Finset.Icc (1 : ℕ+) n, {ω | (n : ℝ) ^ α < |Xseq i ω|}) := fun n ↦ by
    let B : Set Ω := ⋃ i ∈ Finset.Icc (1 : ℕ+) n, {ω | (n : ℝ) ^ α < |Xseq i ω|}
    let Y : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i ^ q' * ψ n (Xseq i ω)
    have hY_mem : Y ∈ 𝓗 := hEh.isPengObservableSpace.sum_mem _ fun i _ ↦
      hEh.isPengObservableSpace.smul_mem _ (hEh.isPengObservableSpace.comp_one (hXseq i) (hψ_lip n))
    have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω ↦ Finset.sum_nonneg fun i hi ↦
      mul_nonneg (Real.rpow_nonneg (ha_nn n i (Finset.mem_Icc.mp hi).2) _)
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (pengRadialCutoff_nonneg _ _))
    have hsub : {ω | ε * (n : ℝ) ^ α < ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω} ⊆
        {ω | ε ^ q' * (n : ℝ) ^ (α * q') ≤ Y ω} ∪ B := fun ω hω ↦ by
      by_cases hB : ω ∈ B
      · exact Or.inr hB
      · left
        rw [Set.mem_ofPred_eq]
        have h_all : ∀ i ∈ Finset.Icc (1 : ℕ+) n, |Xseq i ω| ≤ (n : ℝ) ^ α := fun i hi ↦ by
          by_contra hlt
          exact hB (Set.mem_biUnion hi (not_le.mp hlt))
        have hna_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos (Nat.cast_pos.mpr n.pos) α
        have hsum_le : ε * (n : ℝ) ^ α ≤
            ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * |Xseq i ω| :=
          (hω : ε * (n : ℝ) ^ α < _).le.trans (Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (le_abs_self _) (ha_nn n i (Finset.mem_Icc.mp hi).2))
        have hrpow_lhs : ε ^ q' * (n : ℝ) ^ (α * q') = (ε * (n : ℝ) ^ α) ^ q' := by
          rw [Real.mul_rpow hε.le hna_pos.le, ← Real.rpow_mul (Nat.cast_nonneg _)]
        calc ε ^ q' * (n : ℝ) ^ (α * q') = (ε * (n : ℝ) ^ α) ^ q' := hrpow_lhs
          _ ≤ (∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * |Xseq i ω|) ^ q' :=
              Real.rpow_le_rpow (mul_pos hε hna_pos).le hsum_le hq'0.le
          _ ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) n, (a n i * |Xseq i ω|) ^ q' :=
              finset_sum_rpow_le_sum_rpow _
                (fun i hi ↦ mul_nonneg (ha_nn n i (Finset.mem_Icc.mp hi).2) (abs_nonneg _))
                hq'0 hq'1
          _ ≤ Y ω := Finset.sum_le_sum fun i hi ↦ by
              have ha0 := ha_nn n i (Finset.mem_Icc.mp hi).2
              have hcut1 : pengRadialCutoff (1 / 2) ((1 / 2) * Xseq i ω / (n : ℝ) ^ α) = 1 := by
                refine pengRadialCutoff_eq_one (by norm_num) ?_
                rw [abs_div, abs_mul, abs_of_pos (by norm_num), abs_of_pos hna_pos,
                  div_le_iff₀ hna_pos]
                linarith [h_all i hi]
              rw [Real.mul_rpow ha0 (abs_nonneg _)]
              dsimp only [ψ]
              rw [hcut1, mul_one]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (abs_nonneg _) (le_max_left _ _) hq'0.le)
                (Real.rpow_nonneg ha0 _)
    have hψX_mem : (fun ω ↦ ψ n (X ω)) ∈ 𝓗 := hEh.isPengObservableSpace.comp_one hX (hψ_lip n)
    have hψX_nn : ∀ ω, 0 ≤ ψ n (X ω) := fun ω ↦
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (pengRadialCutoff_nonneg _ _)
    have hψX_fin := (hEh.ne_top_of_bounded hψX_mem fun ω ↦
      (abs_of_nonneg (hψX_nn ω) ▸ hψ_bdd n (X ω))).2
    have hψX_bot : Eh (fun ω ↦ ψ n (X ω)) ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le
      (hEh.nonneg_of_nonneg hψX_mem hψX_nn)).ne'
    have hY_Eh : Eh Y ≤ (((C + 1) * (n : ℝ) * (Eh (fun ω ↦ ψ n (X ω))).toReal : ℝ) : EReal) := by
      have h_sum_le := hEh.map_sum_le_of_nonneg
        (X := fun i ω ↦ a n i ^ q' * ψ n (Xseq i ω)) (Finset.Icc (1 : ℕ+) n)
        (fun i _ ↦ hEh.isPengObservableSpace.smul_mem (a n i ^ q')
          (hEh.isPengObservableSpace.comp_one (hXseq i) (hψ_lip n)))
        (fun i hi ω ↦ mul_nonneg (Real.rpow_nonneg (ha_nn n i (Finset.mem_Icc.mp hi).2) q')
          (mul_nonneg (Real.rpow_nonneg (by positivity) q') (pengRadialCutoff_nonneg _ _)))
      have h_term : ∀ i ∈ Finset.Icc (1 : ℕ+) n,
          Eh (fun ω ↦ a n i ^ q' * ψ n (Xseq i ω)) =
            ((a n i ^ q' * (Eh (fun ω ↦ ψ n (X ω))).toReal : ℝ) : EReal) := fun i hi ↦ by
        rw [hEh.map_smul_of_nonneg (Real.rpow_nonneg (ha_nn n i (Finset.mem_Icc.mp hi).2) _)
            (hEh.isPengObservableSpace.comp_one (hXseq i) (hψ_lip n)),
          (hid i).apply_eq_of_bounded hEh (hXseq i) (hψ_lip n) fun ω ↦ hψ_bdd n (Xseq i ω),
          ← EReal.coe_toReal hψX_fin hψX_bot, EReal.toReal_coe, ← EReal.coe_mul]
      calc Eh Y ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) n, Eh (fun ω ↦ a n i ^ q' * ψ n (Xseq i ω)) :=
            h_sum_le
        _ = ∑ i ∈ Finset.Icc (1 : ℕ+) n,
              ((a n i ^ q' * (Eh (fun ω ↦ ψ n (X ω))).toReal : ℝ) : EReal) :=
            Finset.sum_congr rfl h_term
        _ = (((∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i ^ q') *
              (Eh (fun ω ↦ ψ n (X ω))).toReal : ℝ) : EReal) := by
            clear h_sum_le h_term
            induction (Finset.Icc (1 : ℕ+) n) using Finset.induction_on with
            | empty => simp
            | insert i t hi ih =>
              rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, ← EReal.coe_add, add_mul]
        _ ≤ (((C + 1) * (n : ℝ) * (Eh (fun ω ↦ ψ n (X ω))).toReal : ℝ) : EReal) := by
            rw [EReal.coe_le_coe_iff]
            exact mul_le_mul_of_nonneg_right
              (weight_sum_bound_of_rpow ha_nn hC_bd hq'0 hq'q n)
              (EReal.toReal_nonneg (hEh.nonneg_of_nonneg hψX_mem hψX_nn))
    have hmkv := hEh.pengUpperCapacity_markov_ge hY_mem hY_nn
      (mul_pos (Real.rpow_pos_of_pos hε q')
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr n.pos) (α * q')))
      hY_Eh
    have hmkv_eq :
        (C + 1) * (n : ℝ) * (Eh (fun ω ↦ ψ n (X ω))).toReal / (ε ^ q' * (n : ℝ) ^ (α * q')) =
        ((C + 1) / ε ^ q') * (n : ℝ) ^ (1 - α * q') * (Eh (fun ω ↦ ψ n (X ω))).toReal := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
      rw [Real.rpow_sub hn_pos, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hε q').ne', (Real.rpow_pos_of_pos hn_pos (α * q')).ne']
    exact (hEh.pengUpperCapacity_mono hsub).trans
      ((hEh.pengUpperCapacity_union_le _ _).trans (add_le_add (hmkv.trans_eq hmkv_eq) le_rfl))
  have h_rhs : Summable (fun n : ℕ+ ↦
      (n : ℝ) ^ (α * p - 2) * l (n : ℝ) *
        (((C + 1) / ε ^ q') * (n : ℝ) ^ (1 - α * q') * (Eh (fun ω ↦ ψ n (X ω))).toReal +
          pengUpperCapacity 𝓗 Eh
            (⋃ i ∈ Finset.Icc (1 : ℕ+) n, {ω | (n : ℝ) ^ α < |Xseq i ω|}))) := by
    have h_part1 : Summable (fun n : ℕ+ ↦
        (n : ℝ) ^ (α * p - 2) * l (n : ℝ) *
          (((C + 1) / ε ^ q') * (n : ℝ) ^ (1 - α * q') * (Eh (fun ω ↦ ψ n (X ω))).toReal)) := by
      refine (h_I1_l3.mul_left ((C + 1) / ε ^ q')).congr fun n ↦ ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
      have hpow : (n : ℝ) ^ (α * p - 2) * (n : ℝ) ^ (1 - α * q') =
          (n : ℝ) ^ (α * p - α * q' - 1) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      dsimp only [ψ]; rw [← hpow]; ring
    exact (h_part1.add h_I2).congr fun n ↦ by ring
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hl_pos _ (Nat.cast_pos.mpr n.pos)).le)
    (hEh.pengUpperCapacity_nonneg _)) (fun n ↦ ?_) h_rhs
  exact mul_le_mul_of_nonneg_left (h_cap_I1 n)
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hl_pos _ (Nat.cast_pos.mpr n.pos)).le)

end CommonTailAndSmallP

/-! ### 3. Sublinear `1 ≤ p < 2` reduction and centering regimes -/

section LargePAndCentering

private lemma trunc_rpow_le_cutoff_plus_tail {R β x : ℝ} (hR : 0 < R) :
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

/-- Truncation-and-von-Bahr–Esseen reduction for `1 ≤ p < 2`: reduces weighted complete
convergence to decay `n^(1 - α) * |(Eh (clamp (n^α) X)).toReal| → 0` of the truncated upper
expectation. -/
theorem complete_conv_ge_one_of_centering {Ω : Type*} [MeasurableSpace Ω]
    {𝓗 : Set (Ω → ℝ)} {Eh : (Ω → ℝ) → EReal} (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {p α q K : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) (hα : 0 < α) (hpq : p < q)
    {X : Ω → ℝ} {Xseq : ℕ+ → Ω → ℝ}
    (hX : X ∈ 𝓗) (hXseq : ∀ n, Xseq n ∈ 𝓗) (hid : ∀ n, HasPengSameDist Eh (Xseq n) Eh X)
    (hEND : IsENDWith Eh Xseq K)
    {l : ℝ → ℝ} (hl : Asymptotics.IsSlowlyVarying l) (hl_meas : Measurable l)
    (hl_pos : ∀ x > 0, 0 < l x)
    {a : ℕ+ → ℕ+ → ℝ} (ha_nn : ∀ n i : ℕ+, i ≤ n → 0 ≤ a n i)
    (ha_bound : ∃ C > (0 : ℝ), ∀ n : ℕ+, ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i ^ q ≤ C * (n : ℝ))
    (hC : ChoquetIntegrable (pengUpperCapacity 𝓗 Eh)
      (fun ω ↦ |X ω| ^ p * l (|X ω| ^ (1 / α))))
    (hcenter : Filter.Tendsto (fun n : ℕ+ ↦
      (n : ℝ) ^ (1 - α) *
        |(Eh (fun ω ↦ max (-((n : ℝ) ^ α)) (min (X ω) ((n : ℝ) ^ α)))).toReal|)
      Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ+ ↦
      (n : ℝ) ^ (α * p - 2) * l (n : ℝ) *
        pengUpperCapacity 𝓗 Eh
          {ω | ε * (n : ℝ) ^ α < ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω}) := by
  obtain ⟨C, hC_pos, hC_bd⟩ := ha_bound
  let β : ℝ := min 2 q
  have hβ1 : 1 < β := lt_min one_lt_two (hp1.trans_lt hpq)
  have hβ2 : β ≤ 2 := min_le_left 2 q
  have hpβ : p < β := lt_min hp2 hpq
  have hβq : β ≤ q := min_le_right 2 q
  have h1q : 1 ≤ q := hp1.trans hpq.le
  have h_I2 := complete_conv_tail_I2_summable hEh (zero_lt_one.trans_le hp1) hα
    hX hXseq hid hl hl_meas hl_pos hC
  have h_I3_l3 := lemma3_3_of_one_le hEh hX (μ := 1 / 2) (by norm_num) (by norm_num)
    hα (zero_lt_one.trans_le hp1) hpβ hβ1.le hl hl_meas hl_pos hC
  have h_I3_l2 := lemma3_2_i_mp hEh (zero_lt_one.trans_le hp1) hα hl hl_meas hl_pos
    hC (c₀ := 1 / 2) (by norm_num)
  let a' : ℕ+ → ℕ+ → ℝ := fun n i ↦ if i ≤ n then a n i else 0
  have ha'_nn : ∀ n i : ℕ+, 0 ≤ a' n i := fun n i ↦ by
    dsimp only [a']; split_ifs with hi; exacts [ha_nn n i hi, le_rfl]
  let Xtr : ℕ+ → ℕ+ → Ω → ℝ := fun n i ω ↦
    max (-((n : ℝ) ^ α)) (min (Xseq i ω) ((n : ℝ) ^ α))
  let X0tr : ℕ+ → Ω → ℝ := fun n ω ↦
    max (-((n : ℝ) ^ α)) (min (X ω) ((n : ℝ) ^ α))
  have hXtr_eq : ∀ n i : ℕ+, Eh (Xtr n i) = Eh (X0tr n) := fun n i ↦
    (hid i).apply_eq_of_boundedLip hEh (hXseq i) (isPengBoundedLip_clamp ((n : ℝ) ^ α))
  have hcenter_sum : Filter.Tendsto (fun n : ℕ+ ↦
      (n : ℝ) ^ (-α) * |∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * (Eh (Xtr n i)).toReal|)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_)
      (by simpa only [mul_zero] using hcenter.const_mul (C + 1))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    have hsum_a : ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i ≤ (C + 1) * (n : ℝ) := by
      simpa only [Real.rpow_one] using weight_sum_bound_of_rpow ha_nn hC_bd zero_lt_one h1q n
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i :=
      Finset.sum_nonneg fun i hi ↦ ha_nn n i (Finset.mem_Icc.mp hi).2
    have heq : ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * (Eh (Xtr n i)).toReal =
        (∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i) * (Eh (X0tr n)).toReal := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hXtr_eq n i]
    have hpow : (n : ℝ) ^ (-α) * (n : ℝ) = (n : ℝ) ^ (1 - α) := by
      conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    rw [heq, abs_mul, abs_of_nonneg hsum_nn]
    calc (n : ℝ) ^ (-α) * ((∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i) * |(Eh (X0tr n)).toReal|)
        ≤ (n : ℝ) ^ (-α) * (((C + 1) * (n : ℝ)) * |(Eh (X0tr n)).toReal|) := by gcongr
      _ = (C + 1) * ((n : ℝ) ^ (1 - α) * |(Eh (X0tr n)).toReal|) := by
          rw [← hpow]; ring
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (hcenter_sum.eventually (Iic_mem_nhds (half_pos hε)))
  let g_n : ℕ+ → ℝ := fun n ↦
    (n : ℝ) ^ (α * p - α * β - 1) * l (n : ℝ) *
      (Eh (fun ω ↦ |X ω| ^ β * pengRadialCutoff (1 / 2) ((1 / 2) * X ω / (n : ℝ) ^ α))).toReal +
    (n : ℝ) ^ (α * p - 1) * l (n : ℝ) *
      pengUpperCapacity 𝓗 Eh {ω | (1 / 2 : ℝ) * (n : ℝ) ^ α < |X ω|}
  have hg_sum : Summable g_n := h_I3_l3.add h_I3_l2
  let C_tot : ℝ := (4 : ℝ) ^ β * (1 + K * Real.exp 1) * (ε / 2) ^ (-β) * 2 ^ β * (C + 1)
  have hC_tot : 0 ≤ C_tot := by
    have hK0 : 0 ≤ K := zero_le_one.trans hEND.one_le
    positivity
  let K_tot : ℝ := C_tot + 1
  refine summable_of_eventually_ge_pnat (fun n ↦ mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hl_pos _ (Nat.cast_pos.mpr n.pos)).le)
    (hEh.pengUpperCapacity_nonneg _)) (hg_sum.add h_I2) N₀ K_tot fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hna_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
  let Z : ℕ+ → Ω → ℝ := fun i ω ↦ a' n i * (Xtr n i ω - (Eh (Xtr n i)).toReal)
  have hXtr_mem : ∀ i, Xtr n i ∈ 𝓗 := fun i ↦
    hEh.isPengObservableSpace.comp_one (hXseq i) (isPengBoundedLip_clamp _).isPengLocalLip
  have hXtr_bdd : ∀ i ω, |Xtr n i ω| ≤ (n : ℝ) ^ α := fun i ω ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hXtr_fin := fun i ↦ hEh.eq_coe_toReal_of_abs_le_const (hXtr_mem i) (hXtr_bdd i)
  have hZ_mem : ∀ i, Z i ∈ 𝓗 := fun i ↦ hEh.isPengObservableSpace.smul_mem _
    (hEh.isPengObservableSpace.sub_mem (hXtr_mem i) (hEh.isPengObservableSpace.const_mem _))
  have hZ_END : IsUpperENDWith Eh Z K :=
    (((hEND.isUpperENDWith.clamp (fun _ ↦ (n : ℝ) ^ α)).sub_const
      (fun i ↦ (Eh (Xtr n i)).toReal)).smul_nonneg (ha'_nn n))
  have hZ_mean : ∀ i, Eh (Z i) ≤ 0 := fun i ↦ by
    have hdiff_i : (fun ω ↦ Xtr n i ω - (Eh (Xtr n i)).toReal) ∈ 𝓗 :=
      hEh.isPengObservableSpace.sub_mem (hXtr_mem i) (hEh.isPengObservableSpace.const_mem _)
    have h0 : Eh (fun ω ↦ Xtr n i ω - (Eh (Xtr n i)).toReal) = 0 := by
      have hfin_i := (hXtr_fin i).1
      rw [hEh.map_sub_const (hXtr_mem i)]
      conv_lhs => lhs; rw [← hfin_i]
      rw [← EReal.coe_sub, sub_self, EReal.coe_zero]
    change Eh (fun ω ↦ a' n i * (fun ω' ↦ Xtr n i ω' - (Eh (Xtr n i)).toReal) ω) ≤ 0
    rw [hEh.map_smul_of_nonneg (ha'_nn n i) hdiff_i, h0, mul_zero]
  have hZ_fin : ∀ i ∈ Finset.Icc (1 : ℕ+) n, Eh (fun ω ↦ |Z i ω| ^ β) ≠ ⊤ := fun i _ ↦
    (hEh.ne_top_of_bounded (hEh.isPengObservableSpace.abs_rpow_mem (hZ_mem i) hβ1.le) fun ω ↦
      Real.rpow_le_rpow (abs_nonneg _) (by
        have htri : |Xtr n i ω - (Eh (Xtr n i)).toReal| ≤ 2 * (n : ℝ) ^ α := by
          have := abs_add_le (Xtr n i ω) (-(Eh (Xtr n i)).toReal)
          rw [abs_neg, ← sub_eq_add_neg] at this
          linarith [hXtr_bdd i ω, (hXtr_fin i).2]
        rw [abs_mul, abs_of_nonneg (ha'_nn n i)]
        exact mul_le_mul_of_nonneg_left htri (ha'_nn n i)) (zero_le_one.trans hβ1.le)).2
  let B : Set Ω := ⋃ i ∈ Finset.Icc (1 : ℕ+) n, {ω | (n : ℝ) ^ α < |Xseq i ω|}
  have hsub : {ω | ε * (n : ℝ) ^ α < ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω} ⊆
      {ω | (ε / 2) * (n : ℝ) ^ α < ∑ i ∈ Finset.Icc (1 : ℕ+) n, Z i ω} ∪ B := fun ω hω ↦ by
    by_cases hB : ω ∈ B
    · exact Or.inr hB
    · left
      rw [Set.mem_ofPred_eq]
      have h_all : ∀ i ∈ Finset.Icc (1 : ℕ+) n, |Xseq i ω| ≤ (n : ℝ) ^ α := fun i hi ↦ by
        by_contra hlt; exact hB (Set.mem_biUnion hi (not_le.mp hlt))
      have hZ_eq : ∑ i ∈ Finset.Icc (1 : ℕ+) n, Z i ω =
          (∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω) -
            ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * (Eh (Xtr n i)).toReal := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i ≤ n := (Finset.mem_Icc.mp hi).2
        have htr : Xtr n i ω = Xseq i ω := by
          have h := abs_le.mp (h_all i hi)
          dsimp only [Xtr]; rw [min_eq_left h.2, max_eq_right h.1]
        dsimp only [Z, a']; rw [ite_eq_left hi_le, htr]; ring
      have hcen := hN₀ n hn
      have hcen' : |∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * (Eh (Xtr n i)).toReal| ≤
          (ε / 2) * (n : ℝ) ^ α := by
        have := mul_le_mul_of_nonneg_right hcen hna_pos.le
        rwa [mul_assoc, mul_comm ((n : ℝ) ^ (-α)), mul_assoc,
          ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one] at this
      have hω' : ε * (n : ℝ) ^ α < ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω := hω
      linarith [(abs_le.mp hcen').2]
  have hthm := thm2_2_upper_toReal hEh hβ1 hβ2 hZ_mem hZ_END hZ_mean
    (mul_pos (half_pos hε) hna_pos) n hZ_fin
  have hX0tr_mem : X0tr n ∈ 𝓗 :=
    hEh.isPengObservableSpace.comp_one hX (isPengBoundedLip_clamp _).isPengLocalLip
  have hX0tr_bdd : ∀ ω, |X0tr n ω| ≤ (n : ℝ) ^ α := fun ω ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hX0tr_p_mem := hEh.isPengObservableSpace.abs_rpow_mem hX0tr_mem hβ1.le
  have hX0tr_p_top := (hEh.ne_top_of_bounded hX0tr_p_mem fun ω ↦
    Real.rpow_le_rpow (abs_nonneg _) (hX0tr_bdd ω) (zero_le_one.trans hβ1.le)).2
  have hX0tr_p_bot : Eh (fun ω ↦ |X0tr n ω| ^ β) ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le
    (hEh.nonneg_of_nonneg hX0tr_p_mem fun _ ↦ Real.rpow_nonneg (abs_nonneg _) β)).ne'
  have hX0tr_jensen := hEh.jensen_abs_rpow_le hX0tr_mem hβ1.le hX0tr_p_top
  have hZ_term : ∀ i ∈ Finset.Icc (1 : ℕ+) n,
      (Eh (fun ω ↦ |Z i ω| ^ β)).toReal ≤
        2 ^ β * a n i ^ β * (Eh (fun ω ↦ |X0tr n ω| ^ β)).toReal := fun i hi ↦ by
    have ha0 := ha_nn n i (Finset.mem_Icc.mp hi).2
    have ha'_eq : a' n i = a n i := by dsimp only [a']; exact ite_eq_left (Finset.mem_Icc.mp hi).2
    have hZ_abs_eq : (fun ω ↦ |Z i ω| ^ β) =
        fun ω ↦ a n i ^ β * |Xtr n i ω - (Eh (Xtr n i)).toReal| ^ β := by
      ext ω; dsimp only [Z]
      rw [ha'_eq, abs_mul, abs_of_nonneg ha0, Real.mul_rpow ha0 (abs_nonneg _)]
    have hcr := hEh.map_abs_add_rpow_le (hXtr_mem i)
      (hEh.isPengObservableSpace.const_mem (-(Eh (Xtr n i)).toReal)) hβ1.le
    rw [show (fun ω ↦ |Xtr n i ω + -(Eh (Xtr n i)).toReal| ^ β) =
        fun ω ↦ |Xtr n i ω - (Eh (Xtr n i)).toReal| ^ β by ext ω; simp [sub_eq_add_neg],
      hEh.map_const] at hcr
    have hXtr_p_eq : Eh (fun ω ↦ |Xtr n i ω| ^ β) = Eh (fun ω ↦ |X0tr n ω| ^ β) :=
      (hid i).apply_eq_of_bounded hEh (hXseq i)
        ((isPengBoundedLip_clamp ((n : ℝ) ^ α)).isPengLocalLip.abs_rpow hβ1.le)
        fun ω ↦ by
          rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) β)]
          exact Real.rpow_le_rpow (abs_nonneg _) (hXtr_bdd i ω) (zero_le_one.trans hβ1.le)
    have hcr_le : Eh (fun ω ↦ |Xtr n i ω - (Eh (Xtr n i)).toReal| ^ β) ≤
        ((2 ^ (β - 1) * (2 * (Eh (fun ω ↦ |X0tr n ω| ^ β)).toReal) : ℝ) : EReal) := by
      refine hcr.trans ?_
      rw [hXtr_p_eq, hXtr_eq n i, abs_neg, ← EReal.coe_toReal hX0tr_p_top hX0tr_p_bot,
        EReal.toReal_coe, ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      have h1 : |(Eh (X0tr n)).toReal| ^ β ≤ (Eh (fun ω ↦ |X0tr n ω| ^ β)).toReal :=
        hX0tr_jensen.1.trans hX0tr_jensen.2
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsub_mem : (fun ω ↦ |Xtr n i ω - (Eh (Xtr n i)).toReal| ^ β) ∈ 𝓗 :=
      hEh.isPengObservableSpace.abs_rpow_mem
        (hEh.isPengObservableSpace.sub_mem (hXtr_mem i)
          (hEh.isPengObservableSpace.const_mem (Eh (Xtr n i)).toReal))
        hβ1.le
    rw [hZ_abs_eq, hEh.map_smul_of_nonneg (Real.rpow_nonneg ha0 β) hsub_mem, EReal.toReal_mul,
      EReal.toReal_coe]
    have hsub_top : Eh (fun ω ↦ |Xtr n i ω - (Eh (Xtr n i)).toReal| ^ β) ≠ ⊤ :=
      (hcr_le.trans_lt (EReal.coe_lt_top _)).ne
    have hsub_bot : Eh (fun ω ↦ |Xtr n i ω - (Eh (Xtr n i)).toReal| ^ β) ≠ ⊥ :=
      ((EReal.bot_lt_coe 0).trans_le (hEh.nonneg_of_nonneg hsub_mem
        fun _ ↦ Real.rpow_nonneg (abs_nonneg _) β)).ne'
    have hsub_r : (Eh (fun ω ↦ |Xtr n i ω - (Eh (Xtr n i)).toReal| ^ β)).toReal ≤
        2 ^ β * (Eh (fun ω ↦ |X0tr n ω| ^ β)).toReal := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hsub_top hsub_bot]
      refine hcr_le.trans_eq ?_; congr 1
      have h2b : (2 : ℝ) ^ (β - 1) * 2 = 2 ^ β := by
        conv_rhs => rw [show β = (β - 1) + 1 by ring, Real.rpow_add two_pos, Real.rpow_one]
      rw [← mul_assoc, h2b]
    calc a n i ^ β * (Eh (fun ω ↦ |Xtr n i ω - (Eh (Xtr n i)).toReal| ^ β)).toReal
        ≤ a n i ^ β * (2 ^ β * (Eh (fun ω ↦ |X0tr n ω| ^ β)).toReal) :=
          mul_le_mul_of_nonneg_left hsub_r (Real.rpow_nonneg ha0 β)
      _ = 2 ^ β * a n i ^ β * (Eh (fun ω ↦ |X0tr n ω| ^ β)).toReal := by ring
  let T1 : Ω → ℝ := fun ω ↦
    |X ω| ^ β * pengRadialCutoff (1 / 2) ((1 / 2) * X ω / (n : ℝ) ^ α)
  let T2 : Ω → ℝ := fun ω ↦ 1 - pengRadialCutoff (1 / 2) (X ω / (n : ℝ) ^ α)
  have hT1_mem : T1 ∈ 𝓗 := by
    have hcut : (fun ω ↦ pengRadialCutoff (1 / 2) ((1 / 2) * X ω / (n : ℝ) ^ α)) ∈ 𝓗 :=
      (show (fun ω ↦ pengRadialCutoff (1 / 2) ((1 / 2) * X ω / (n : ℝ) ^ α)) =
          fun ω ↦ pengRadialCutoff (1 / 2) (((1 / 2) / (n : ℝ) ^ α) * X ω) by ext ω; ring_nf) ▸
        hEh.isPengObservableSpace.comp_one (hEh.isPengObservableSpace.smul_mem _ hX)
          (isPengBoundedLip_pengRadialCutoff (1 / 2)).isPengLocalLip
    exact hEh.isPengObservableSpace.mul_mem
      (hEh.isPengObservableSpace.abs_rpow_mem hX hβ1.le) hcut
  have hT2_mem : T2 ∈ 𝓗 :=
    hEh.isPengObservableSpace.comp_one hX
      (isPengBoundedLip_one_sub_radialCutoff_div hna_pos).isPengLocalLip
  have hT1_nn : ∀ ω, 0 ≤ T1 ω := fun ω ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pengRadialCutoff_nonneg _ _)
  have hT2_nn : ∀ ω, 0 ≤ T2 ω := fun ω ↦ sub_nonneg.mpr (pengRadialCutoff_le_one _ _)
  have hT1_top : Eh T1 ≠ ⊤ := (hEh.ne_top_of_bounded hT1_mem fun ω ↦ by
    dsimp only [T1]
    rcases le_or_gt |X ω| (2 * (n : ℝ) ^ α) with hx | hx
    · exact (mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) _)
        (pengRadialCutoff_le_one _ _)).trans
        (Real.rpow_le_rpow (abs_nonneg _) hx (zero_le_one.trans hβ1.le))
    · have h1 : 1 ≤ |(1 / 2) * X ω / (n : ℝ) ^ α| := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num), abs_of_pos hna_pos, one_le_div hna_pos]
        linarith
      rw [pengRadialCutoff_eq_zero (by norm_num : (1 / 2 : ℝ) < 1) h1, mul_zero]
      exact Real.rpow_nonneg (by positivity) _).2
  have hT1_bot : Eh T1 ≠ ⊥ :=
    ((EReal.bot_lt_coe 0).trans_le (hEh.nonneg_of_nonneg hT1_mem hT1_nn)).ne'
  have hT2_le_cap :
      Eh T2 ≤ (pengUpperCapacity 𝓗 Eh {ω | (1 / 2 : ℝ) * (n : ℝ) ^ α < |X ω|} : EReal) :=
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
  have hX0tr_le : (Eh (fun ω ↦ |X0tr n ω| ^ β)).toReal ≤
      (Eh T1).toReal +
        (n : ℝ) ^ (α * β) * pengUpperCapacity 𝓗 Eh {ω | (1 / 2 : ℝ) * (n : ℝ) ^ α < |X ω|} := by
    have hpt : (fun ω ↦ |X0tr n ω| ^ β) ≤ fun ω ↦ T1 ω + (n : ℝ) ^ (α * β) * T2 ω := fun ω ↦ by
      change |X0tr n ω| ^ β ≤ T1 ω + (n : ℝ) ^ (α * β) * T2 ω
      rw [show (n : ℝ) ^ (α * β) = ((n : ℝ) ^ α) ^ β by rw [← Real.rpow_mul hn_pos.le]]
      exact trunc_rpow_le_cutoff_plus_tail hna_pos
    have hsm_mem := hEh.isPengObservableSpace.smul_mem ((n : ℝ) ^ (α * β)) hT2_mem
    have hm := (hEh.mono hX0tr_p_mem (hEh.isPengObservableSpace.add_mem hT1_mem hsm_mem) hpt).trans
      (hEh.map_add_le hT1_mem hsm_mem (fun h ↦ hT1_top h.1) (fun h ↦ hT1_bot h.1))
    rw [hEh.map_smul_of_nonneg (Real.rpow_nonneg hn_pos.le _) hT2_mem,
      ← EReal.coe_toReal hX0tr_p_top hX0tr_p_bot, ← EReal.coe_toReal hT1_top hT1_bot] at hm
    have hle2 := mul_le_mul_of_nonneg_left hT2_le_cap
      (EReal.coe_nonneg.mpr (Real.rpow_nonneg hn_pos.le (α * β)))
    have hm2 := hm.trans (add_le_add le_rfl hle2)
    rwa [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hm2
  have h_sum_Z : ∑ i ∈ Finset.Icc (1 : ℕ+) n, (Eh (fun ω ↦ |Z i ω| ^ β)).toReal ≤
      2 ^ β * (C + 1) * (n : ℝ) *
        ((Eh T1).toReal +
          (n : ℝ) ^ (α * β) * pengUpperCapacity 𝓗 Eh {ω | (1 / 2 : ℝ) * (n : ℝ) ^ α < |X ω|}) := by
    have hwa := weight_sum_bound_of_rpow ha_nn hC_bd (zero_lt_one.trans hβ1) hβq n
    calc ∑ i ∈ Finset.Icc (1 : ℕ+) n, (Eh (fun ω ↦ |Z i ω| ^ β)).toReal
        ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) n,
            2 ^ β * a n i ^ β * (Eh (fun ω ↦ |X0tr n ω| ^ β)).toReal :=
          Finset.sum_le_sum hZ_term
      _ = 2 ^ β * (∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i ^ β) *
            (Eh (fun ω ↦ |X0tr n ω| ^ β)).toReal := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ 2 ^ β * ((C + 1) * (n : ℝ)) *
            ((Eh T1).toReal + (n : ℝ) ^ (α * β) *
              pengUpperCapacity 𝓗 Eh {ω | (1 / 2 : ℝ) * (n : ℝ) ^ α < |X ω|}) := by
          gcongr
          exact EReal.toReal_nonneg (hEh.nonneg_of_nonneg hX0tr_p_mem
            fun _ ↦ Real.rpow_nonneg (abs_nonneg _) β)
      _ = _ := by ring
  have hthm' : pengUpperCapacity 𝓗 Eh {ω | (ε / 2) * (n : ℝ) ^ α < ∑ i ∈ Finset.Icc 1 n, Z i ω} ≤
      C_tot * (n : ℝ) ^ (1 - α * β) * ((Eh T1).toReal +
        (n : ℝ) ^ (α * β) * pengUpperCapacity 𝓗 Eh {ω | (1 / 2 : ℝ) * (n : ℝ) ^ α < |X ω|}) := by
    have hpow_1 : (n : ℝ) ^ (-(α * β)) * (n : ℝ) = (n : ℝ) ^ (1 - α * β) := by
      conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hpow_2 : ((ε / 2) * (n : ℝ) ^ α) ^ (-β) =
        (ε / 2) ^ (-β) * (n : ℝ) ^ (-(α * β)) := by
      rw [Real.mul_rpow (half_pos hε).le hna_pos.le, ← Real.rpow_mul hn_pos.le, mul_neg]
    calc pengUpperCapacity 𝓗 Eh {ω | (ε / 2) * (n : ℝ) ^ α < ∑ i ∈ Finset.Icc 1 n, Z i ω}
        ≤ (4 : ℝ) ^ β * (1 + K * Real.exp 1) * ((ε / 2) * (n : ℝ) ^ α) ^ (-β) *
            ∑ i ∈ Finset.Icc 1 n, (Eh (fun ω ↦ |Z i ω| ^ β)).toReal := hthm
      _ ≤ (4 : ℝ) ^ β * (1 + K * Real.exp 1) * ((ε / 2) ^ (-β) * (n : ℝ) ^ (-(α * β))) *
            (2 ^ β * (C + 1) * (n : ℝ) * ((Eh T1).toReal + (n : ℝ) ^ (α * β) *
              pengUpperCapacity 𝓗 Eh {ω | (1 / 2 : ℝ) * (n : ℝ) ^ α < |X ω|})) := by
          rw [hpow_2]; exact mul_le_mul_of_nonneg_left h_sum_Z (by
            have hK0 : 0 ≤ K := zero_le_one.trans hEND.one_le; positivity)
      _ = C_tot * (n : ℝ) ^ (1 - α * β) * ((Eh T1).toReal + (n : ℝ) ^ (α * β) *
            pengUpperCapacity 𝓗 Eh {ω | (1 / 2 : ℝ) * (n : ℝ) ^ α < |X ω|}) := by
          dsimp only [C_tot]
          calc (4 : ℝ) ^ β * (1 + K * Real.exp 1) * ((ε / 2) ^ (-β) * (n : ℝ) ^ (-(α * β))) *
                (2 ^ β * (C + 1) * (n : ℝ) * ((Eh T1).toReal + (n : ℝ) ^ (α * β) *
                  pengUpperCapacity 𝓗 Eh {ω | (1 / 2 : ℝ) * (n : ℝ) ^ α < |X ω|}))
              = (4 : ℝ) ^ β * (1 + K * Real.exp 1) * (ε / 2) ^ (-β) * 2 ^ β * (C + 1) *
                  ((n : ℝ) ^ (-(α * β)) * (n : ℝ)) * ((Eh T1).toReal + (n : ℝ) ^ (α * β) *
                  pengUpperCapacity 𝓗 Eh {ω | (1 / 2 : ℝ) * (n : ℝ) ^ α < |X ω|}) := by ring
            _ = _ := by rw [hpow_1]
  have hcap_le := (hEh.pengUpperCapacity_mono hsub).trans
    ((hEh.pengUpperCapacity_union_le _ _).trans (add_le_add hthm' le_rfl))
  have hpref_nn : 0 ≤ (n : ℝ) ^ (α * p - 2) * l (n : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hn_pos.le _) (hl_pos _ hn_pos).le
  have hpow_g1 : (n : ℝ) ^ (α * p - 2) * (n : ℝ) ^ (1 - α * β) =
      (n : ℝ) ^ (α * p - α * β - 1) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hpow_g2 : (n : ℝ) ^ (α * p - 2) * (n : ℝ) ^ (1 - α * β) * (n : ℝ) ^ (α * β) =
      (n : ℝ) ^ (α * p - 1) := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
  have hg_nn : 0 ≤ g_n n := add_nonneg
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (hl_pos _ hn_pos).le)
      (EReal.toReal_nonneg (hEh.nonneg_of_nonneg hT1_mem hT1_nn)))
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (hl_pos _ hn_pos).le)
      (hEh.pengUpperCapacity_nonneg _))
  have hI2_nn : 0 ≤ (n : ℝ) ^ (α * p - 2) * l (n : ℝ) * pengUpperCapacity 𝓗 Eh B :=
    mul_nonneg hpref_nn (hEh.pengUpperCapacity_nonneg _)
  calc (n : ℝ) ^ (α * p - 2) * l (n : ℝ) *
        pengUpperCapacity 𝓗 Eh
          {ω | ε * (n : ℝ) ^ α < ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω}
      ≤ (n : ℝ) ^ (α * p - 2) * l (n : ℝ) *
          (C_tot * (n : ℝ) ^ (1 - α * β) * ((Eh T1).toReal +
            (n : ℝ) ^ (α * β) * pengUpperCapacity 𝓗 Eh {ω | (1 / 2 : ℝ) * (n : ℝ) ^ α < |X ω|}) +
            pengUpperCapacity 𝓗 Eh B) := mul_le_mul_of_nonneg_left hcap_le hpref_nn
    _ = C_tot * g_n n + (n : ℝ) ^ (α * p - 2) * l (n : ℝ) * pengUpperCapacity 𝓗 Eh B := by
        dsimp only [g_n, T1]
        calc (n : ℝ) ^ (α * p - 2) * l (n : ℝ) *
              (C_tot * (n : ℝ) ^ (1 - α * β) * ((Eh T1).toReal +
                (n : ℝ) ^ (α * β) *
                  pengUpperCapacity 𝓗 Eh {ω | (1 / 2 : ℝ) * (n : ℝ) ^ α < |X ω|}) +
                pengUpperCapacity 𝓗 Eh B)
            = C_tot * (((n : ℝ) ^ (α * p - 2) * (n : ℝ) ^ (1 - α * β)) * l (n : ℝ) *
                (Eh T1).toReal +
                ((n : ℝ) ^ (α * p - 2) * (n : ℝ) ^ (1 - α * β) * (n : ℝ) ^ (α * β)) *
                  l (n : ℝ) * pengUpperCapacity 𝓗 Eh {ω | (1 / 2 : ℝ) * (n : ℝ) ^ α < |X ω|}) +
                (n : ℝ) ^ (α * p - 2) * l (n : ℝ) * pengUpperCapacity 𝓗 Eh B := by ring
          _ = _ := by rw [hpow_g2, hpow_g1]
    _ ≤ K_tot * (g_n n + (n : ℝ) ^ (α * p - 2) * l (n : ℝ) * pengUpperCapacity 𝓗 Eh B) := by
        dsimp only [K_tot]; nlinarith [hg_nn, hI2_nn]


end LargePAndCentering

end Papers.arxiv_2312_08781
