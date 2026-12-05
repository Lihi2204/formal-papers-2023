module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, "Simultaneous approximation by
   operators of exponential type", arXiv:2309.09099, https://arxiv.org/abs/2309.09099v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ExponentialType.PeanoTaylor

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Pointwise Iterated-Derivative and Asymptotic Calculus on Intervals

Internal calculus helpers supporting the inductive derivative proof in
`Papers.arxiv_2309_09099.HolhosInduction`: restriction of `HasIteratedDerivOrderWithinAt` and
`iteratedDerivWithin` from `closure I` to `I`, neighborhood propagation of pointwise derivative
orders, and asymptotic `O`/`o` rate helpers for sums and products.

## Main declarations

* `Papers.arxiv_2309_09099.iteratedDerivWithin_congr_eventuallyEq`: local congruence of
  `iteratedDerivWithin` under `𝓝[I] x`-eventually-equal functions.
* `Papers.arxiv_2309_09099.hasIteratedDerivOrderWithinAt_mono_set`: restriction of
  `HasIteratedDerivOrderWithinAt` and `iteratedDerivWithin` from a superset `J` to `I ⊆ J`.
* `Papers.arxiv_2309_09099.isLittleO_of_isBigO_succ`: upgrading `O(n^{-(p + 1)})` to `o(n^{-p})`.
* `Papers.arxiv_2309_09099.isBigO_iteratedDerivWithin_mul_smooth_of_isBigO`: asymptotic rate of
  `iteratedDerivWithin j (fun y ↦ g n y * h y) I x` when `g n` is smooth on `I`.
* `Papers.arxiv_2309_09099.iteratedDerivWithin_id_mul_product_eq`: Leibniz expansion of
  `iteratedDerivWithin j (fun y ↦ u y * (y * v y)) I x`.

## Source correspondence

* `main.tex` (`arXiv:2309.09099v1`, Section 4, auxiliary analytic
  steps for Eq. (`\ref{assertion-j}`)).
-/

@[expose] public section

namespace Papers.arxiv_2309_09099

open Filter Set Asymptotics
open scoped ContDiff Nat Topology

/-- Pointwise `iteratedDerivWithin` depends only on the `𝓝[I] x`-germ and value at `x`. -/
theorem iteratedDerivWithin_congr_eventuallyEq {n : ℕ} {f g : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hfg : f =ᶠ[𝓝[I] x] g) (hx : f x = g x) :
    iteratedDerivWithin n f I x = iteratedDerivWithin n g I x :=
  EventuallyEq.iteratedDerivWithin_eq hfg hx (n := n)

/-- Restriction of pointwise iterated differentiability and `iteratedDerivWithin` from a larger set
`J` to a subset `I ⊆ J` with unique derivatives on `I`. -/
theorem hasIteratedDerivOrderWithinAt_mono_set {s : ℕ} {f : ℝ → ℝ} {I J : Set ℝ}
    (hIJ : I ⊆ J) (hu : UniqueDiffOn ℝ I) {x : ℝ} (hx : x ∈ I)
    (hf : HasIteratedDerivOrderWithinAt s f J x) :
    HasIteratedDerivOrderWithinAt s f I x ∧
      iteratedDerivWithin s f I x = iteratedDerivWithin s f J x := by
  induction s using Nat.strong_induction_on generalizing f with
  | ind s ih =>
    match s with
    | 0 => exact ⟨trivial, rfl⟩
    | 1 =>
      refine ⟨hf.mono hIJ, ?_⟩
      simpa only [iteratedDerivWithin_one] using
        (hf.hasDerivWithinAt.mono hIJ).derivWithin (hu x hx)
    | k + 2 =>
      rw [hasIteratedDerivOrderWithinAt_succ_succ] at hf ⊢
      have hev_I : ∀ᶠ y in 𝓝[I] x, DifferentiableWithinAt ℝ f J y :=
        nhdsWithin_mono x hIJ hf.1
      have hderiv_ev : derivWithin f I =ᶠ[𝓝[I] x] derivWithin f J := by
        filter_upwards [eventually_mem_nhdsWithin, hev_I] with y hy hfy
        exact (hfy.hasDerivWithinAt.mono hIJ).derivWithin (hu y hy)
      have hderiv_x : derivWithin f I x = derivWithin f J x :=
        ((hf.1.self_of_nhdsWithin (hIJ hx)).hasDerivWithinAt.mono hIJ).derivWithin (hu x hx)
      obtain ⟨hih1, hih2⟩ := ih (k + 1) (Nat.lt_succ_self (k + 1)) hf.2
      refine ⟨⟨hev_I.mono fun _ hy ↦ hy.mono hIJ,
        (hderiv_ev.hasIteratedDerivOrderWithinAt_iff hderiv_x).mpr hih1⟩, ?_⟩
      rw [iteratedDerivWithin_succ',
        EventuallyEq.iteratedDerivWithin_eq hderiv_ev hderiv_x (n := k + 1),
        hih2, ← iteratedDerivWithin_succ']

/-- Neighborhood propagation of `HasIteratedDerivOrderWithinAt`: order `k + 1` at `x ∈ I` gives
order `k` eventually on `𝓝[I] x`. -/
theorem eventually_hasIteratedDerivOrderWithinAt_of_add_one {k : ℕ} {g : ℝ → ℝ}
    {I : Set ℝ} {x : ℝ} (hg : HasIteratedDerivOrderWithinAt (k + 1) g I x) :
    ∀ᶠ y in 𝓝[I] x, HasIteratedDerivOrderWithinAt k g I y := by
  induction k using Nat.strong_induction_on generalizing g with
  | ind k ih =>
    match k with
    | 0 => exact Eventually.of_forall fun _ ↦ trivial
    | 1 =>
      rw [hasIteratedDerivOrderWithinAt_succ_succ] at hg
      exact hg.1
    | m + 2 =>
      have h2 : HasIteratedDerivOrderWithinAt (m + 3) g I x := hg
      rw [hasIteratedDerivOrderWithinAt_succ_succ] at h2
      obtain ⟨U, hU_open, hxU, hU_diff⟩ := mem_nhdsWithin.mp h2.1
      have hdiff_ev : ∀ᶠ y in 𝓝[I] x, ∀ᶠ z in 𝓝[I] y, DifferentiableWithinAt ℝ g I z := by
        filter_upwards [inter_mem_nhdsWithin I (hU_open.mem_nhds hxU)] with y hy
        filter_upwards [inter_mem_nhdsWithin I (hU_open.mem_nhds hy.2)] with z hz
        exact hU_diff ⟨hz.2, hz.1⟩
      filter_upwards [hdiff_ev, ih (m + 1) (Nat.lt_succ_self (m + 1)) h2.2] with y hy1 hy2
      exact (hasIteratedDerivOrderWithinAt_succ_succ m g I y).mpr ⟨hy1, hy2⟩

/-- Multi-step neighborhood propagation of `HasIteratedDerivOrderWithinAt` along `𝓝[I] x`. -/
theorem eventually_hasIteratedDerivOrderWithinAt_of_add_succ {j k : ℕ} {g : ℝ → ℝ}
    {I : Set ℝ} {x : ℝ} (hx : x ∈ I)
    (hg : HasIteratedDerivOrderWithinAt (j + 1 + k) g I x) :
    ∀ᶠ y in 𝓝[I] x, HasIteratedDerivOrderWithinAt k g I y := by
  induction j generalizing k x with
  | zero =>
    rw [zero_add, add_comm] at hg
    exact eventually_hasIteratedDerivOrderWithinAt_of_add_one hg
  | succ j ih =>
    have h1 : ∀ᶠ y in 𝓝[I] x, HasIteratedDerivOrderWithinAt (j + 1 + k) g I y := by
      have hg' : HasIteratedDerivOrderWithinAt ((j + 1 + k) + 1) g I x := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hg
      exact eventually_hasIteratedDerivOrderWithinAt_of_add_one hg'
    obtain ⟨U, hU_open, hxU, hU_k⟩ := mem_nhdsWithin.mp h1
    filter_upwards [inter_mem_nhdsWithin I (hU_open.mem_nhds hxU)] with y hy
    exact (ih (x := y) hy.1 (hU_k ⟨hy.2, hy.1⟩)).self_of_nhdsWithin hy.1

/-- Monotonicity of `O(n^{-p})` in the exponent `p`. -/
theorem isBigO_inv_pow_mono_aux {a : ℕ → ℝ} {p q : ℕ} (hpq : q ≤ p)
    (ha : a =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ p)⁻¹) :
    a =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ q)⁻¹ := by
  refine ha.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hq_pos : 0 < (n : ℝ) ^ q := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)),
    abs_of_pos (inv_pos.mpr hq_pos), one_mul]
  exact inv_anti₀ hq_pos (pow_le_pow_right₀ hn1 hpq)

/-- Monotonicity of `o(n^{-p})` in the exponent `p`. -/
theorem isLittleO_inv_pow_of_ge {a : ℕ → ℝ} {p q : ℕ} (hpq : q ≤ p)
    (ha : a =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ p)⁻¹) :
    a =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ q)⁻¹ := by
  refine ha.trans_isBigO (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hq_pos : 0 < (n : ℝ) ^ q := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)),
    abs_of_pos (inv_pos.mpr hq_pos), one_mul]
  exact inv_anti₀ hq_pos (pow_le_pow_right₀ hn1 hpq)

/-- Upgrading `O(n^{-(p + 1)})` to `o(n^{-p})` as `n → ∞`. -/
theorem isLittleO_of_isBigO_succ {a : ℕ → ℝ} {p : ℕ}
    (ha : a =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (p + 1))⁻¹) :
    a =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ p)⁻¹ := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨C, _, hCev⟩ := ha.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hCev
  obtain ⟨N, hN⟩ := exists_nat_gt (C / c)
  filter_upwards [hCev, eventually_ge_atTop (max N 1)] with n hn hn1
  have hn_ge1 : 1 ≤ n := (le_max_right N 1).trans hn1
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC_le : C ≤ c * (n : ℝ) := by
    have h1 : C / c < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hn1))
    linarith [(div_lt_iff₀ hc).mp h1]
  simp only [Real.norm_eq_abs] at hn ⊢
  rw [abs_of_pos (by positivity : 0 < ((n : ℝ) ^ (p + 1))⁻¹)] at hn
  rw [abs_of_pos (by positivity : 0 < ((n : ℝ) ^ p)⁻¹)]
  calc
    |a n| ≤ C * ((n : ℝ) ^ (p + 1))⁻¹ := hn
    _ ≤ (c * (n : ℝ)) * ((n : ℝ) ^ (p + 1))⁻¹ :=
      mul_le_mul_of_nonneg_right hC_le (by positivity)
    _ = c * ((n : ℝ) ^ p)⁻¹ := by
      have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      rw [pow_succ, mul_inv]; field_simp

/-- Asymptotic rate of the `j`-th within-`I` derivative of `y ↦ g n y * h y` when `g n` is
smooth on `I` and its derivatives up to order `j` decay as `O(n^{-a})`. -/
theorem isBigO_iteratedDerivWithin_mul_smooth_of_isBigO
    {I : Set ℝ} (hu : UniqueDiffOn ℝ I) {x : ℝ} (hx : x ∈ I)
    {g : ℕ → ℝ → ℝ} (hg : ∀ᶠ n : ℕ in atTop, ContDiffOn ℝ ∞ (g n) I)
    {h : ℝ → ℝ} {j a : ℕ} (hh : HasIteratedDerivOrderWithinAt j h I x)
    (hbig : ∀ i ≤ j,
      (fun n : ℕ ↦ iteratedDerivWithin i (g n) I x) =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ a)⁻¹) :
    (fun n : ℕ ↦ iteratedDerivWithin j (fun y ↦ g n y * h y) I x)
      =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ a)⁻¹ := by
  have hev : ∀ᶠ n : ℕ in atTop,
      iteratedDerivWithin j (fun y ↦ g n y * h y) I x =
        ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * iteratedDerivWithin i (g n) I x *
            iteratedDerivWithin (j - i) h I x := by
    filter_upwards [hg] with n hgn
    exact iteratedDerivWithin_mul_of_hasIteratedDerivOrderWithinAt hu hx
      (HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx (hgn.of_le (by simp))) hh
  refine Asymptotics.IsBigO.congr' ?_ (hev.mono fun _ h ↦ h.symm) (Eventually.of_forall fun _ ↦ rfl)
  rw [show (fun n : ℕ ↦ ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * iteratedDerivWithin i (g n) I x *
        iteratedDerivWithin (j - i) h I x) =
      ∑ i ∈ Finset.range (j + 1), fun n : ℕ ↦
        (j.choose i : ℝ) * iteratedDerivWithin i (g n) I x *
          iteratedDerivWithin (j - i) h I x by
    ext n; simp]
  refine Asymptotics.IsBigO.sum fun i hi ↦ ?_
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ((hbig i hij).const_mul_left ((j.choose i : ℝ) * iteratedDerivWithin (j - i) h I x)).congr'
    (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)

/-- Identity-factor Leibniz rule
`D_I^j (u(y) * (y * v(y))) = x D_I^j (u v)(x) + j D_I^{j-1}(u v)(x)`
for smooth `u` and `j`-times pointwise differentiable `v`. -/
theorem iteratedDerivWithin_id_mul_product_eq
    {I : Set ℝ} (hu : UniqueDiffOn ℝ I) {x : ℝ} (hx : x ∈ I)
    {u v : ℝ → ℝ} (hu_smooth : ContDiffOn ℝ ∞ u I) {j : ℕ}
    (hv : HasIteratedDerivOrderWithinAt j v I x) :
    iteratedDerivWithin j (fun y ↦ u y * (y * v y)) I x =
      x * iteratedDerivWithin j (fun y ↦ u y * v y) I x +
        (j : ℝ) * iteratedDerivWithin (j - 1) (fun y ↦ u y * v y) I x := by
  have hu_pt : HasIteratedDerivOrderWithinAt j u I x :=
    HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx (hu_smooth.of_le (by simp))
  rw [show (fun y ↦ u y * (y * v y)) = fun y ↦ y * (u y * v y) by ext y; ring]
  exact iteratedDerivWithin_id_mul_of_hasIteratedDerivOrderWithinAt hu hx (hu_pt.mul hu hx hv)

end Papers.arxiv_2309_09099
