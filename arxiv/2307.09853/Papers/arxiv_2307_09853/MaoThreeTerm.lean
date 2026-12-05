module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renrong Mao, Ernest X.W. Xia, "A proof of a
   conjecture of Mao on Beck's partition statistics modulo 8", arXiv:2307.09853,
   https://arxiv.org/abs/2307.09853, DOI: https://doi.org/10.1016/j.jmaa.2023.127837. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_09853/README.md.
-/

public import Papers.arxiv_2307_09853.MaoThreeTermFinite

/-!
# Mao's Three-Term Squared-Denominator Partial-Fraction Identities

Derives Mao's infinite squared-denominator partial-fraction identities (`mao_chan0` and
`mao_chan1`) from their finite truncations (`finite_mao_chan0` and `finite_mao_chan1`) by taking
coefficient-wise `N → ∞` limits via `threePoleWeighted_cycle_eq`.

## Main declarations

* `Papers.arxiv_2307_09853.mao_chan0`: Mao's squared-denominator three-pole identity
  (`\eqref{chan0}`).
* `Papers.arxiv_2307_09853.mao_chan1`: Mao's specialized three-term squared-denominator identity
  (`\eqref{chan1}`).

## Source correspondence

`main.tex`: `\eqref{chan0}`, `\eqref{chan1}`, `\eqref{defs1}`, and
`\eqref{defs2}` (lines 600–627).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09853

open HahnSeries LaurentSeries
open scoped LaurentSeries PowerSeries

/-! ### Section 1: Coefficient-Wise `N → ∞` Limits for `\eqref{chan0}` and `\eqref{chan1}` -/

section MaoChanLimits

private def TendstoOrderTop {K : Type*} [Field K] (u : ℕ → K⸨X⸩) (L : K⸨X⸩) : Prop :=
  ∀ D : ℤ, ∃ B : ℕ, ∀ N : ℕ, B ≤ N → (D : WithTop ℤ) ≤ (u N - L).orderTop

private lemma tendstoOrderTop_congr {K : Type*} [Field K] {u v : ℕ → K⸨X⸩} {L M : K⸨X⸩}
    (hu : TendstoOrderTop u L) (huv : ∀ N, u N = v N) (hLM : L = M) : TendstoOrderTop v M :=
  fun D ↦ let ⟨B, hB⟩ := hu D; ⟨B, fun N hN ↦ huv N ▸ hLM ▸ hB N hN⟩

private lemma tendstoOrderTop_const {K : Type*} [Field K] (c : K⸨X⸩) :
    TendstoOrderTop (fun _ ↦ c) c := fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩

private lemma tendstoOrderTop_shift {K : Type*} [Field K] {u : ℕ → K⸨X⸩} {L : K⸨X⸩}
    (hu : TendstoOrderTop u L) : TendstoOrderTop (fun N ↦ u (N + 1)) L :=
  fun D ↦ let ⟨B, hB⟩ := hu D; ⟨B, fun N hN ↦ hB (N + 1) (by omega)⟩

private lemma tendstoOrderTop_add {K : Type*} [Field K] {u v : ℕ → K⸨X⸩} {L M : K⸨X⸩}
    (hu : TendstoOrderTop u L) (hv : TendstoOrderTop v M) :
    TendstoOrderTop (fun N ↦ u N + v N) (L + M) := fun D ↦ by
  obtain ⟨B₁, hB₁⟩ := hu D; obtain ⟨B₂, hB₂⟩ := hv D
  refine ⟨max B₁ B₂, fun N hN ↦ ?_⟩
  rw [show u N + v N - (L + M) = (u N - L) + (v N - M) by ring]
  exact (le_min (hB₁ N ((le_max_left _ _).trans hN))
    (hB₂ N ((le_max_right _ _).trans hN))).trans min_orderTop_le_orderTop_add

private lemma tendstoOrderTop_sub {K : Type*} [Field K] {u v : ℕ → K⸨X⸩} {L M : K⸨X⸩}
    (hu : TendstoOrderTop u L) (hv : TendstoOrderTop v M) :
    TendstoOrderTop (fun N ↦ u N - v N) (L - M) := fun D ↦ by
  obtain ⟨B₁, hB₁⟩ := hu D; obtain ⟨B₂, hB₂⟩ := hv D
  refine ⟨max B₁ B₂, fun N hN ↦ ?_⟩
  rw [show u N - v N - (L - M) = (u N - L) + -(v N - M) by ring]
  exact (le_min (hB₁ N ((le_max_left _ _).trans hN))
    (by rw [orderTop_neg]; exact hB₂ N ((le_max_right _ _).trans hN))).trans
    min_orderTop_le_orderTop_add

private lemma tendstoOrderTop_bddBelow {K : Type*} [Field K] {u : ℕ → K⸨X⸩} {L : K⸨X⸩}
    (hu : TendstoOrderTop u L) : ∃ C : ℤ, ∀ N : ℕ, (C : WithTop ℤ) ≤ (u N).orderTop := by
  obtain ⟨B₀, hB₀⟩ := hu 0
  set C : ℤ := min (-((L.order.natAbs : ℤ))) (-∑ k ∈ Finset.range B₀, ((u k).order.natAbs : ℤ))
  refine ⟨C, fun N ↦ ?_⟩
  by_cases hN : N < B₀
  · have hle := Finset.single_le_sum (f := fun k ↦ ((u k).order.natAbs : ℤ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr hN)
    exact (WithTop.coe_le_coe.mpr ((min_le_right _ _).trans (by omega))).trans
      (orderTop_ge_neg_order_natAbs (u N))
  · rw [show u N = (u N - L) + L by ring]
    exact (le_min ((WithTop.coe_le_coe.mpr ((min_le_left _ _).trans (by omega))).trans
      (hB₀ N (Nat.le_of_not_lt hN))) ((WithTop.coe_le_coe.mpr (min_le_left _ _)).trans
        (orderTop_ge_neg_order_natAbs L))).trans min_orderTop_le_orderTop_add

private lemma tendstoOrderTop_mul {K : Type*} [Field K] {u v : ℕ → K⸨X⸩} {L M : K⸨X⸩}
    (hu : TendstoOrderTop u L) (hv : TendstoOrderTop v M) :
    TendstoOrderTop (fun N ↦ u N * v N) (L * M) := fun D ↦ by
  obtain ⟨Cu, hCu⟩ := tendstoOrderTop_bddBelow hu
  set C : ℤ := min Cu (-((M.order.natAbs : ℤ)))
  have hC1 : C ≤ Cu := min_le_left _ _
  have hC2 : C ≤ -((M.order.natAbs : ℤ)) := min_le_right _ _
  obtain ⟨B₁, hB₁⟩ := hu (D - C); obtain ⟨B₂, hB₂⟩ := hv (D - C)
  refine ⟨max B₁ B₂, fun N hN ↦ ?_⟩
  rw [show u N * v N - L * M = u N * (v N - M) + (u N - L) * M by ring]
  have h1 := orderTop_mul_ge ((WithTop.coe_le_coe.mpr hC1).trans (hCu N))
    (hB₂ N ((le_max_right _ _).trans hN))
  have h2 := orderTop_mul_ge (hB₁ N ((le_max_left _ _).trans hN))
    ((WithTop.coe_le_coe.mpr hC2).trans (orderTop_ge_neg_order_natAbs M))
  rw [show C + (D - C) = D by ring] at h1; rw [show (D - C) + C = D by ring] at h2
  exact (le_min h1 h2).trans min_orderTop_le_orderTop_add

private lemma orderTop_inv_of_ne_zero {K : Type*} [Field K] {x : K⸨X⸩} (hx : x ≠ 0) :
    (x⁻¹).orderTop = ((-x.order : ℤ) : WithTop ℤ) := by
  have hm := congrArg HahnSeries.orderTop (mul_inv_cancel₀ hx)
  rw [HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero hx, orderTop_one] at hm
  cases h : (x⁻¹).orderTop with
  | top => rw [h, add_top] at hm; exact absurd hm WithTop.top_ne_zero
  | coe z => rw [h, ← WithTop.coe_add, ← WithTop.coe_zero] at hm
             exact congrArg WithTop.some (eq_neg_of_add_eq_zero_right (WithTop.coe_injective hm))

private lemma tendstoOrderTop_inv {K : Type*} [Field K] {u : ℕ → K⸨X⸩} {L : K⸨X⸩}
    (hu : TendstoOrderTop u L) (hL : L ≠ 0) : TendstoOrderTop (fun N ↦ (u N)⁻¹) L⁻¹ := fun D ↦ by
  obtain ⟨B₁, hB₁⟩ := hu (L.order + 1); obtain ⟨B₂, hB₂⟩ := hu (D + 2 * L.order)
  refine ⟨max B₁ B₂, fun N hN ↦ ?_⟩
  have hdiff := hB₁ N ((le_max_left _ _).trans hN)
  have hu_ge : (L.order : WithTop ℤ) ≤ (u N).orderTop := by
    rw [show u N = (u N - L) + L by ring]
    exact (le_min ((WithTop.coe_le_coe.mpr (by omega)).trans hdiff)
      (HahnSeries.order_eq_orderTop_of_ne_zero hL).le).trans min_orderTop_le_orderTop_add
  have hu_le : (u N).orderTop ≤ (L.order : WithTop ℤ) :=
    HahnSeries.orderTop_le_of_coeff_ne_zero fun h0 ↦ by
      have hc := HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (lt_add_one L.order)).trans_le hdiff)
      rw [HahnSeries.coeff_sub, h0, zero_sub, neg_eq_zero] at hc
      exact hL (HahnSeries.coeff_order_eq_zero.mp hc)
  have hu_ord := le_antisymm hu_le hu_ge
  have hu_ne : u N ≠ 0 := fun h0 ↦ by
    rw [h0, orderTop_zero] at hu_ord; exact WithTop.top_ne_coe hu_ord
  have hu_order : (u N).order = L.order :=
    WithTop.coe_injective ((HahnSeries.order_eq_orderTop_of_ne_zero hu_ne).trans hu_ord)
  rw [show (u N)⁻¹ - L⁻¹ = (u N)⁻¹ * (L - u N) * L⁻¹ by field_simp [hu_ne, hL]]
  have hm := orderTop_mul_ge (orderTop_mul_ge (by rw [orderTop_inv_of_ne_zero hu_ne, hu_order])
    (by rw [← orderTop_neg, neg_sub]; exact hB₂ N ((le_max_right _ _).trans hN)))
    (orderTop_inv_of_ne_zero hL).ge
  rwa [show (-L.order) + (D + 2 * L.order) + (-L.order) = D by ring] at hm

private lemma tendstoOrderTop_hsum {K : Type*} [Field K] (F : HahnSeries.SummableFamily ℤ K ℕ)
    (hF : ∀ D : ℤ, {n : ℕ | ¬ (D : WithTop ℤ) ≤ (F n).orderTop}.Finite) :
    TendstoOrderTop (fun N ↦ ∑ n ∈ Finset.range N, F n) F.hsum := fun D ↦ by
  set S : Finset ℕ := (hF D).toFinset
  refine ⟨S.sup (fun k : ℕ ↦ k) + 1, fun N hN ↦ ?_⟩
  rw [← orderTop_neg, neg_sub, le_orderTop_iff_forall]; intro g hg
  rw [HahnSeries.coeff_sub, HahnSeries.SummableFamily.coeff_hsum, HahnSeries.coeff_sum, sub_eq_zero]
  refine finsum_eq_sum_of_support_subset _ fun n hn ↦ ?_
  simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_range] at hn ⊢; by_contra hnot
  have hnS : n ∉ S := fun hm ↦ by have := Finset.le_sup (f := fun k : ℕ ↦ k) hm; omega
  exact hn (HahnSeries.coeff_eq_zero_of_lt_orderTop
    (hg.trans_le (by by_contra hlt; exact hnS ((hF D).mem_toFinset.mpr hlt))))

private lemma tendstoOrderTop_qPochhammer {K : Type*} [Field K] (x q : K⸨X⸩)
    (hq : 0 < q.orderTop) : TendstoOrderTop (fun N ↦ TauCeti.qPochhammer x q N) (qPochInf x q) :=
  fun D ↦ let ⟨B, hB⟩ := orderTop_sub_prod_range_qPochInf x hq D
    ⟨B, fun N hN ↦ by rw [← orderTop_neg, neg_sub]; exact hB N hN⟩

private lemma tendstoOrderTop_qBracket {K : Type*} [Field K] (x q : K⸨X⸩) (hq : 0 < q.orderTop) :
    TendstoOrderTop (fun N ↦ maoPFin x q N) (qBracket x q) :=
  qBracket_def x q ▸ tendstoOrderTop_congr (tendstoOrderTop_mul (tendstoOrderTop_shift
    (tendstoOrderTop_qPochhammer x q hq)) (tendstoOrderTop_qPochhammer (q / x) q hq))
    (fun N ↦ (maoPFin_def x q N).symm) rfl

private lemma tendstoOrderTop_xlamFin {K : Type*} [Field K] {x q : K⸨X⸩}
    (hq : 0 < q.orderTop) (hx : x ≠ 0) : TendstoOrderTop (fun N ↦ xlamFin x q N) (Xlam x q) := by
  have hg : ∀ c : K⸨X⸩, TendstoOrderTop (fun N ↦ ∑ k ∈ Finset.range N, geomLambertFamily c q k)
      (geomLambertFamily c q).hsum := fun c ↦ tendstoOrderTop_hsum (geomLambertFamily c q)
    fun D ↦ by simpa only [Set.mem_ofPred_eq, geomLambertFamily_apply c hq] using
      finite_lambert_geom_neg c q hq D
  refine tendstoOrderTop_congr (tendstoOrderTop_sub (tendstoOrderTop_shift (hg x)) (hg (q / x)))
    (fun N ↦ ?_) (Xlam_eq_sub_geom hq hx).symm
  rw [xlamFin_def]; congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
  · exact geomLambertFamily_apply x hq k
  · rw [geomLambertFamily_apply (q / x) hq k, pow_succ']; ring

private lemma finite_maoTermFamily {K : Type*} [Field K] (x y z q : K⸨X⸩)
    (hq : 0 < q.orderTop) (hq0 : q ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (D : ℤ) :
    {n : ℤ | ¬ (D : WithTop ℤ) ≤ (maoTermFamily x y z q n).orderTop}.Finite :=
  (finite_maoTerm x y z q hq hq0 hx hy hz D).subset fun _ hn ↦ by
    simpa only [maoTermFamily_apply hq hq0 hx hy hz] using hn

private lemma eq_three_cycle_sum {K : Type*} [Field K] {q : K⸨X⸩} (hq : 0 < q.orderTop)
    (hq0 : q ≠ 0) {u : ℕ → K⸨X⸩} {L : K⸨X⸩} (hu : TendstoOrderTop u L)
    (w : ℕ → K⸨X⸩) (wLim : K⸨X⸩) (hw : TendstoOrderTop w wLim)
    (x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ : (K⸨X⸩)ˣ)
    (hy₁ : ∀ n : ℤ, (y₁ : K⸨X⸩) / (x₁ : K⸨X⸩) ≠ q ^ n)
    (hz₁ : ∀ n : ℤ, (z₁ : K⸨X⸩) / (x₁ : K⸨X⸩) ≠ q ^ n)
    (hy₂ : ∀ n : ℤ, (y₂ : K⸨X⸩) / (x₂ : K⸨X⸩) ≠ q ^ n)
    (hz₂ : ∀ n : ℤ, (z₂ : K⸨X⸩) / (x₂ : K⸨X⸩) ≠ q ^ n)
    (hy₃ : ∀ n : ℤ, (y₃ : K⸨X⸩) / (x₃ : K⸨X⸩) ≠ q ^ n)
    (hz₃ : ∀ n : ℤ, (z₃ : K⸨X⸩) / (x₃ : K⸨X⸩) ≠ q ^ n)
    (F₁ F₂ F₃ : HahnSeries.SummableFamily ℤ K ℤ)
    (hF₁ : ∀ D : ℤ, {n : ℤ | ¬ (D : WithTop ℤ) ≤ (F₁ n).orderTop}.Finite)
    (hF₂ : ∀ D : ℤ, {n : ℤ | ¬ (D : WithTop ℤ) ≤ (F₂ n).orderTop}.Finite)
    (hF₃ : ∀ D : ℤ, {n : ℤ | ¬ (D : WithTop ℤ) ≤ (F₃ n).orderTop}.Finite)
    (hfin : ∀ N : ℕ, 1 ≤ N → u N =
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        F₁ n * w N * Ring.inverse (threePoleDenFactor x₁ y₁ z₁ (Units.mk0 q hq0) N n)) +
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        F₂ n * w N * Ring.inverse (threePoleDenFactor x₂ y₂ z₂ (Units.mk0 q hq0) N n)) +
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        F₃ n * w N * Ring.inverse (threePoleDenFactor x₃ y₃ z₃ (Units.mk0 q hq0) N n))) :
    jSeries 1 q ^ 2 * L =
      wLim * F₁.hsum /
          (qBracket ((y₁ : K⸨X⸩) / (x₁ : K⸨X⸩)) q * qBracket ((z₁ : K⸨X⸩) / (x₁ : K⸨X⸩)) q) +
        wLim * F₂.hsum /
          (qBracket ((y₂ : K⸨X⸩) / (x₂ : K⸨X⸩)) q * qBracket ((z₂ : K⸨X⸩) / (x₂ : K⸨X⸩)) q) +
        wLim * F₃.hsum /
          (qBracket ((y₃ : K⸨X⸩) / (x₃ : K⸨X⸩)) q * qBracket ((z₃ : K⸨X⸩) / (x₃ : K⸨X⸩)) q) := by
  obtain ⟨Cw, hCw⟩ := tendstoOrderTop_bddBelow hw
  have mcl : ∀ (x y z : (K⸨X⸩)ˣ), (∀ n : ℤ, (y : K⸨X⸩) / (x : K⸨X⸩) ≠ q ^ n) →
      (∀ n : ℤ, (z : K⸨X⸩) / (x : K⸨X⸩) ≠ q ^ n) → ∀ (F : HahnSeries.SummableFamily ℤ K ℤ),
      (∀ D : ℤ, {n : ℤ | ¬ (D : WithTop ℤ) ≤ (F n).orderTop}.Finite) → ∀ d : ℤ,
      ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
        (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
            F n * w N * Ring.inverse (threePoleDenFactor x y z (Units.mk0 q hq0) N n)).coeff d =
          (wLim * Ring.inverse (jSeries 1 q ^ 2 * qBracketUnit (y / x) q *
            qBracketUnit (z / x) q) * F.hsum).coeff d := fun x y z hxy hxz F hF d ↦ by
    have hunit : ∀ {u : (K⸨X⸩)ˣ}, (∀ n : ℤ, (u : K⸨X⸩) ≠ q ^ n) → ∀ k : ℤ,
        IsUnit (1 - (u : K⸨X⸩) * (((Units.mk0 q hq0 ^ k : (K⸨X⸩)ˣ) : K⸨X⸩))) := fun h k ↦
      isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (by
        rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
        exact (mul_zpow_ne_one_of_ne_zpow h k).symm))
    have hqq : ∀ k : ℕ, 1 ≤ k → IsUnit (1 - ((Units.mk0 q hq0 : (K⸨X⸩)ˣ) : K⸨X⸩) ^ k) :=
      fun k hk ↦ isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
        (pow_ne_one_of_orderTop_pos hq hq0 hk).symm)
    simpa only [Units.val_mk0] using threePoleWeighted_cycle_eq x y z (Units.mk0 q hq0)
      (by rw [Units.val_mk0]; exact hq) hqq (hunit (by rw [Units.val_div_eq_div_val]; exact hxy))
      (hunit (by rw [Units.val_div_eq_div_val]; exact hxz)) F hF w wLim Cw hCw hw d
  let R : K⸨X⸩ :=
    wLim * Ring.inverse (jSeries 1 q ^ 2 * qBracketUnit (y₁ / x₁) q *
        qBracketUnit (z₁ / x₁) q) * F₁.hsum +
      wLim * Ring.inverse (jSeries 1 q ^ 2 * qBracketUnit (y₂ / x₂) q *
        qBracketUnit (z₂ / x₂) q) * F₂.hsum +
      wLim * Ring.inverse (jSeries 1 q ^ 2 * qBracketUnit (y₃ / x₃) q *
        qBracketUnit (z₃ / x₃) q) * F₃.hsum
  have hLR : L = R := by
    ext d; obtain ⟨B₀, hB₀⟩ := hu (d + 1)
    obtain ⟨B₁, hB₁⟩ := mcl x₁ y₁ z₁ hy₁ hz₁ F₁ hF₁ d
    obtain ⟨B₂, hB₂⟩ := mcl x₂ y₂ z₂ hy₂ hz₂ F₂ hF₂ d
    obtain ⟨B₃, hB₃⟩ := mcl x₃ y₃ z₃ hy₃ hz₃ F₃ hF₃ d
    set M := max 1 (max B₀ (max B₁ (max B₂ B₃)))
    have hc := HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (lt_add_one d)).trans_le (hB₀ M (by omega)))
    rw [HahnSeries.coeff_sub, sub_eq_zero, hfin M (by omega), HahnSeries.coeff_add,
      HahnSeries.coeff_add, hB₁ M (by omega), hB₂ M (by omega), hB₃ M (by omega),
      ← HahnSeries.coeff_add, ← HahnSeries.coeff_add] at hc
    exact hc.symm
  have hj_ne : jSeries 1 q ^ 2 ≠ 0 := pow_ne_zero 2 (jSeries_ne_zero one_pos hq)
  have hqb : ∀ x : (K⸨X⸩)ˣ, qBracketUnit x q = qBracket (x : K⸨X⸩) q :=
    fun x ↦ (qBracket_eq_qBracketUnit x q).symm
  have hcancel : ∀ a x y z : K⸨X⸩,
      jSeries 1 q ^ 2 * (a * Ring.inverse (jSeries 1 q ^ 2 * x * y) * z) = a * z / (x * y) :=
    fun a x y z ↦ by
      rw [Ring.inverse_eq_inv, mul_assoc (jSeries 1 q ^ 2) x y, mul_inv]
      calc jSeries 1 q ^ 2 * (a * ((jSeries 1 q ^ 2)⁻¹ * (x * y)⁻¹) * z)
          = (jSeries 1 q ^ 2 * (jSeries 1 q ^ 2)⁻¹) * (a * z * (x * y)⁻¹) := by ring
        _ = a * z / (x * y) := by rw [mul_inv_cancel₀ hj_ne, one_mul, div_eq_mul_inv]
  have hmul := congrArg (jSeries 1 q ^ 2 * ·) hLR
  dsimp only [R] at hmul
  simpa only [mul_add, hqb, Units.val_div_eq_div_val, hcancel] using hmul

/-- **Mao's squared-denominator three-pole identity** (`main.tex` `\eqref{chan0}`):
derived from `finite_mao_chan0` via coefficient-wise `N → ∞` limits. -/
theorem mao_chan0 {K : Type*} [Field K] {b₁ b₂ b₃ q : K⸨X⸩}
    (hq : 0 < q.orderTop) (hq0 : q ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (hbq₁ : ∀ n : ℤ, b₁ ≠ q ^ n) (hbq₂ : ∀ n : ℤ, b₂ ≠ q ^ n) (hbq₃ : ∀ n : ℤ, b₃ ≠ q ^ n)
    (h₁₂ : ∀ n : ℤ, b₂ / b₁ ≠ q ^ n) (h₁₃ : ∀ n : ℤ, b₃ / b₁ ≠ q ^ n)
    (h₂₃ : ∀ n : ℤ, b₃ / b₂ ≠ q ^ n) :
    jSeries 1 q ^ 2 / (qBracket b₁ q * qBracket b₂ q * qBracket b₃ q) *
        (Xlam b₁ q + Xlam b₂ q + Xlam b₃ q) =
      (maoTermFamily b₁ b₂ b₃ q).hsum / (qBracket (b₂ / b₁) q * qBracket (b₃ / b₁) q) +
        (maoTermFamily b₂ b₃ b₁ q).hsum / (qBracket (b₁ / b₂) q * qBracket (b₃ / b₂) q) +
        (maoTermFamily b₃ b₁ b₂ q).hsum / (qBracket (b₁ / b₃) q * qBracket (b₂ / b₃) q) := by
  let ub₁ := Units.mk0 b₁ hb₁; let ub₂ := Units.mk0 b₂ hb₂
  let ub₃ := Units.mk0 b₃ hb₃; let uq := Units.mk0 q hq0
  let P_num : ℕ → K⸨X⸩ := fun N ↦ threePoleNumFactor ub₁ ub₂ ub₃ uq N
  let numInf : K⸨X⸩ := qBracket b₁ q * qBracket b₂ q * qBracket b₃ q
  have hP_lim : TendstoOrderTop P_num numInf := tendstoOrderTop_congr (tendstoOrderTop_mul
    (tendstoOrderTop_mul (tendstoOrderTop_qBracket b₁ q hq) (tendstoOrderTop_qBracket b₂ q hq))
    (tendstoOrderTop_qBracket b₃ q hq)) (fun N ↦ by
      simp only [P_num, threePoleNumFactor_def, maoPFin_def, ub₁, ub₂, ub₃, uq, Units.val_mk0,
        Units.val_inv_eq_inv_val, div_eq_mul_inv]) rfl
  have h21 := div_ne_zpow_swap h₁₂; have h31 := div_ne_zpow_swap h₁₃
  have h32 := div_ne_zpow_swap h₂₃
  have hfin : ∀ N : ℕ, 1 ≤ N → (xlamFin b₁ q N + xlamFin b₂ q N + xlamFin b₃ q N) =
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N, maoTermFamily b₁ b₂ b₃ q n * P_num N *
        Ring.inverse (threePoleDenFactor ub₁ ub₂ ub₃ uq N n)) +
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N, maoTermFamily b₂ b₃ b₁ q n * P_num N *
        Ring.inverse (threePoleDenFactor ub₂ ub₃ ub₁ uq N n)) +
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N, maoTermFamily b₃ b₁ b₂ q n * P_num N *
        Ring.inverse (threePoleDenFactor ub₃ ub₁ ub₂ uq N n)) := fun N hN ↦ by
    have hp : ∀ {x : K⸨X⸩}, x ≠ 0 → (∀ n : ℤ, x ≠ q ^ n) → maoPFin x q N ≠ 0 :=
      fun hx hxq ↦ qPoch_pair_ne_zero hx hq0 fun m _ ↦ mul_zpow_ne_one_of_ne_zpow hxq m
    have hP_ne : P_num N ≠ 0 := by
      simpa only [P_num, threePoleNumFactor_def, maoPFin_def, ub₁, ub₂, ub₃, uq, Units.val_mk0,
        Units.val_inv_eq_inv_val, div_eq_mul_inv] using
        mul_ne_zero (mul_ne_zero (hp hb₁ hbq₁) (hp hb₂ hbq₂)) (hp hb₃ hbq₃)
    have hzn : ∀ {u : (K⸨X⸩)ˣ}, (∀ n : ℤ, (u : K⸨X⸩) ≠ q ^ n) → ∀ m : ℤ,
        (u : K⸨X⸩) * (((uq ^ m : (K⸨X⸩)ˣ) : K⸨X⸩)) ≠ 1 :=
      fun h m ↦ by simpa only [uq, Units.val_zpow_eq_zpow_val, Units.val_mk0] using
        mul_zpow_ne_one_of_ne_zpow h m
    have hm := congrArg (· * P_num N) (finite_mao_chan0 ub₁ ub₂ ub₃ uq hN
      (fun m _ ↦ hzn hbq₁ m) (fun m _ ↦ hzn hbq₂ m) (fun m _ ↦ hzn hbq₃ m)
      (fun k hk _ ↦ Units.val_mk0 hq0 ▸ pow_ne_one_of_orderTop_pos hq hq0 hk)
      (fun k _ ↦ hzn (by simpa only [ub₁, ub₂, Units.val_div_eq_div_val, Units.val_mk0] using h₁₂)
        k)
      (fun k _ ↦ hzn (by simpa only [ub₁, ub₃, Units.val_div_eq_div_val, Units.val_mk0] using h₁₃)
        k)
      (fun k _ ↦ hzn (by simpa only [ub₂, ub₃, Units.val_div_eq_div_val, Units.val_mk0] using h₂₃)
        k))
    have trw : ∀ (x y z : (K⸨X⸩)ˣ), (x : K⸨X⸩) ≠ 0 → (y : K⸨X⸩) ≠ 0 → (z : K⸨X⸩) ≠ 0 →
        (∑ n ∈ Finset.Icc (-(N : ℤ)) N, maoTermVal (x : K⸨X⸩) (y : K⸨X⸩) (z : K⸨X⸩)
          (uq : K⸨X⸩) n / threePoleDenFactor x y z uq N n * P_num N) =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) N, maoTermFamily (x : K⸨X⸩) (y : K⸨X⸩) (z : K⸨X⸩) q n *
          P_num N * Ring.inverse (threePoleDenFactor x y z uq N n) :=
      fun x y z hx hy hz ↦ Finset.sum_congr rfl fun n _ ↦ by
        rw [maoTermFamily_apply hq hq0 hx hy hz, maoTermVal_def, Ring.inverse_eq_inv]
        simp only [uq, Units.val_mk0]; ring
    rw [div_mul_cancel₀ _ hP_ne, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_mul] at hm
    rw [trw ub₁ ub₂ ub₃ hb₁ hb₂ hb₃, trw ub₂ ub₃ ub₁ hb₂ hb₃ hb₁,
      trw ub₃ ub₁ ub₂ hb₃ hb₁ hb₂] at hm
    simpa only [ub₁, ub₂, ub₃, uq, Units.val_mk0] using hm
  have heq := eq_three_cycle_sum hq hq0 (tendstoOrderTop_add (tendstoOrderTop_add
      (tendstoOrderTop_xlamFin hq hb₁) (tendstoOrderTop_xlamFin hq hb₂))
      (tendstoOrderTop_xlamFin hq hb₃)) P_num numInf hP_lim ub₁ ub₂ ub₃ ub₂ ub₃ ub₁ ub₃ ub₁ ub₂
    h₁₂ h₁₃ h₂₃ h21 h31 h32
    (maoTermFamily b₁ b₂ b₃ q) (maoTermFamily b₂ b₃ b₁ q) (maoTermFamily b₃ b₁ b₂ q)
    (finite_maoTermFamily b₁ b₂ b₃ q hq hq0 hb₁ hb₂ hb₃)
    (finite_maoTermFamily b₂ b₃ b₁ q hq hq0 hb₂ hb₃ hb₁)
    (finite_maoTermFamily b₃ b₁ b₂ q hq hq0 hb₃ hb₁ hb₂) hfin
  have hqb_ne : ∀ {u : K⸨X⸩}, u ≠ 0 → (∀ n : ℤ, u ≠ q ^ n) → qBracket u q ≠ 0 :=
    fun hu hnq ↦ (qBracket_ne_zero_iff hu hq0 hq).mpr hnq
  simp only [ub₁, ub₂, ub₃, Units.val_mk0] at heq
  have hnum_ne : numInf ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hqb_ne hb₁ hbq₁) (hqb_ne hb₂ hbq₂)) (hqb_ne hb₃ hbq₃)
  dsimp [numInf] at hnum_ne
  rw [div_mul_eq_mul_div, div_eq_iff hnum_ne, heq]; dsimp [numInf]
  field_simp [hqb_ne hb₁ hbq₁, hqb_ne hb₂ hbq₂, hqb_ne hb₃ hbq₃,
    hqb_ne (div_ne_zero hb₂ hb₁) h₁₂, hqb_ne (div_ne_zero hb₃ hb₁) h₁₃,
    hqb_ne (div_ne_zero hb₃ hb₂) h₂₃, hqb_ne (div_ne_zero hb₁ hb₂) h21,
    hqb_ne (div_ne_zero hb₁ hb₃) h31, hqb_ne (div_ne_zero hb₂ hb₃) h32]

/-- **Mao's specialized three-term squared-denominator identity** (`main.tex` `\eqref{chan1}`):
obtained from `mao_chan0` via the second-order Laurent expansion around $b_3 = 1 + T$. -/
theorem mao_chan1 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {b₁ b₂ q : K⸨X⸩}
    (hq : 0 < q.orderTop) (hq0 : q ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hbq₁ : ∀ n : ℤ, b₁ ≠ q ^ n) (hbq₂ : ∀ n : ℤ, b₂ ≠ q ^ n)
    (h₁₂ : ∀ n : ℤ, b₂ / b₁ ≠ q ^ n) :
    1 / (2 * qBracket b₁ q * qBracket b₂ q) *
        ((maoChan1ZeroFamily q).hsum + maoS1 b₁ b₂ q * (2 - maoS1 b₁ b₂ q) - maoS2 b₁ b₂ q) =
      (maoChan1Sum0Family b₁ b₂ q).hsum / (qBracket b₁ q * qBracket b₂ q) +
        (maoTermFamily b₁ b₂ 1 q).hsum / (qBracket (b₂ / b₁) q * qBracket b₁⁻¹ q) +
        (maoTermFamily b₂ b₁ 1 q).hsum / (qBracket (b₁ / b₂) q * qBracket b₂⁻¹ q) := by
  let ub₁ := Units.mk0 b₁ hb₁; let ub₂ := Units.mk0 b₂ hb₂
  have h2K := two_ne_zero_laurent h2; have h21 := div_ne_zpow_swap h₁₂
  let S₁_N := fun N : ℕ ↦ xlamFin b₁ q N + xlamFin b₂ q N
  let u := fun N : ℕ ↦ ((-2 : K⸨X⸩) * maoHFin q N + S₁_N N * (2 - S₁_N N) - maoS2Fin b₁ b₂ q N) /
    (2 * maoPFin b₁ q N * maoPFin b₂ q N * TauCeti.qPochhammer q q N ^ 2)
  have hH : TendstoOrderTop (fun N ↦ (-2 : K⸨X⸩) * maoHFin q N) (maoChan1ZeroFamily q).hsum := by
    refine tendstoOrderTop_congr (tendstoOrderTop_shift (tendstoOrderTop_hsum
      (maoChan1ZeroFamily q) fun D ↦ (finite_maoChan1Zero q hq D).subset fun n hn ↦ by
        simpa only [maoChan1ZeroFamily_apply hq] using hn)) (fun N ↦ ?_) rfl
    rw [maoHFin_def, Finset.sum_range_succ', maoChan1ZeroFamily_zero, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [maoChan1ZeroFamily_apply_pos hq (by omega)]; ring
  have hS1 : TendstoOrderTop S₁_N (maoS1 b₁ b₂ q) :=
    maoS1_def b₁ b₂ q ▸ tendstoOrderTop_add (tendstoOrderTop_xlamFin hq hb₁)
      (tendstoOrderTop_xlamFin hq hb₂)
  have hS2 : TendstoOrderTop (fun N ↦ maoS2Fin b₁ b₂ q N) (maoS2 b₁ b₂ q) := by
    have hsum := tendstoOrderTop_hsum (maoS2Family b₁ b₂ q) fun D ↦
      (finite_maoS2 b₁ b₂ q hq D).subset fun n hn ↦ by
        simpa only [maoS2Family_apply hq hb₁ hb₂] using hn
    have hhead : ∀ x : K⸨X⸩, TendstoOrderTop
        (fun N : ℕ ↦ (2 * x * q ^ N - x ^ 2 * q ^ (2 * N)) / (1 - x * q ^ N) ^ 2) 0 :=
      fun x D ↦ ⟨(finite_maoS2_head x q hq D).toFinset.sup (fun k : ℕ ↦ k) + 1, fun N hN ↦ by
        rw [sub_zero]; by_contra hlt
        have := Finset.le_sup (f := fun k : ℕ ↦ k)
          ((finite_maoS2_head x q hq D).mem_toFinset.mpr hlt); omega⟩
    refine tendstoOrderTop_congr (tendstoOrderTop_add hsum (tendstoOrderTop_add (hhead b₁)
      (hhead b₂))) (fun N ↦ ?_) (by rw [maoS2_def, add_zero, add_zero])
    rw [maoS2Fin_def, maoS2SingleFin_def, maoS2SingleFin_def, Finset.sum_range_succ,
      Finset.sum_range_succ,
      show (∑ k ∈ Finset.range N, maoS2Family b₁ b₂ q k) = ∑ k ∈ Finset.range N,
        ((2 * b₁ * q ^ k - b₁ ^ 2 * q ^ (2 * k)) / (1 - b₁ * q ^ k) ^ 2 +
          q ^ (2 * k + 2) / b₁ ^ 2 / (1 - q ^ (k + 1) / b₁) ^ 2 +
          ((2 * b₂ * q ^ k - b₂ ^ 2 * q ^ (2 * k)) / (1 - b₂ * q ^ k) ^ 2 +
          q ^ (2 * k + 2) / b₂ ^ 2 / (1 - q ^ (k + 1) / b₂) ^ 2)) from
        Finset.sum_congr rfl fun k _ ↦ by rw [maoS2Family_apply hq hb₁ hb₂ k]; ring]
    simp only [Finset.sum_add_distrib]; ring
  have hJ_lim : TendstoOrderTop (fun N ↦ TauCeti.qPochhammer q q N) (jSeries 1 q) :=
    jSeries_def 1 q ▸ (pow_one q).symm ▸ tendstoOrderTop_qPochhammer q q hq
  have hqb₁ := (qBracket_ne_zero_iff hb₁ hq0 hq).mpr hbq₁
  have hqb₂ := (qBracket_ne_zero_iff hb₂ hq0 hq).mpr hbq₂
  have hj1_ne := jSeries_ne_zero one_pos hq
  have hu : TendstoOrderTop u
      (((maoChan1ZeroFamily q).hsum + maoS1 b₁ b₂ q * (2 - maoS1 b₁ b₂ q) - maoS2 b₁ b₂ q) /
        (2 * qBracket b₁ q * qBracket b₂ q * jSeries 1 q ^ 2)) := by
    dsimp only [u]
    simpa only [div_eq_mul_inv] using tendstoOrderTop_mul (tendstoOrderTop_sub (tendstoOrderTop_add
      hH (tendstoOrderTop_mul hS1 (tendstoOrderTop_sub (tendstoOrderTop_const 2) hS1))) hS2)
      (tendstoOrderTop_inv (tendstoOrderTop_mul (tendstoOrderTop_mul (tendstoOrderTop_mul
        (tendstoOrderTop_const 2) (tendstoOrderTop_qBracket b₁ q hq))
        (tendstoOrderTop_qBracket b₂ q hq))
        (by simpa only [sq] using tendstoOrderTop_mul hJ_lim hJ_lim))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero h2K hqb₁) hqb₂) (pow_ne_zero 2 hj1_ne)))
  have hinv_ne : ∀ {x : K⸨X⸩}, (∀ n : ℤ, x ≠ q ^ n) → ∀ n : ℤ, 1 / x ≠ q ^ n :=
    fun hxq n h ↦ hxq (-n) (by rw [zpow_neg, ← h, one_div, inv_inv])
  have heq := eq_three_cycle_sum hq hq0 hu (fun _ ↦ 1) 1 (tendstoOrderTop_const 1)
    1 ub₁ ub₂ ub₁ ub₂ 1 ub₂ 1 ub₁
    (by simpa only [ub₁, Units.val_mk0, Units.val_one, div_one] using hbq₁)
    (by simpa only [ub₂, Units.val_mk0, Units.val_one, div_one] using hbq₂)
    h₁₂ (hinv_ne hbq₁) (hinv_ne hbq₂) h21
    (maoChan1Sum0Family b₁ b₂ q) (maoTermFamily b₁ b₂ 1 q) (maoTermFamily b₂ b₁ 1 q)
    (fun D ↦ (finite_maoChan1Sum0 b₁ b₂ q hq hq0 hb₁ hb₂ D).subset fun _ hn ↦ by
      simpa only [maoChan1Sum0Family_apply hq hq0 hb₁ hb₂] using hn)
    (finite_maoTermFamily b₁ b₂ 1 q hq hq0 hb₁ hb₂ one_ne_zero)
    (finite_maoTermFamily b₂ b₁ 1 q hq hq0 hb₂ hb₁ one_ne_zero) fun N hN ↦ by
      simpa only [mul_one, Units.val_mk0] using finite_mao_chan1 h2 hq hq0 hb₁ hb₂ hbq₁ hbq₂ h₁₂ hN
  simp only [ub₁, ub₂, Units.val_mk0, Units.val_one, one_mul, div_one, one_div] at heq
  rw [mul_comm (qBracket b₂⁻¹ q) (qBracket (b₁ / b₂) q)] at heq
  rw [← heq]; field_simp [h2K, hqb₁, hqb₂, hj1_ne]

end MaoChanLimits

end Papers.arxiv_2307_09853
