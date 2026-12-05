module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarice Poon, Gabriel Peyré,
   "Super-resolved Lasso", arXiv:2311.09928v1, https://arxiv.org/abs/2311.09928v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09928.GaussianKernel

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort

/-!
# Gaussian Kernel Separation Decay and Dual-Certificate Bounds

Formalizes Lemma 7 (`lem:gauss1`) and Lemma 8 (`lem:gauss2`) for the Gaussian deconvolution kernel
`κ(x) = exp(-x² / (2 σ²))`.

## Main declarations

- `abs_normKernel_gaussianKernel_le_exp`, `isKernelDecayBound_gaussianKernel_of_pos`,
  `isKernelDecayBound_gaussianKernel`, `isKernelDecayBound_gaussianKernel_of_le_one` (`lem:gauss1`).
- `kernelK0_gaussianKernel`, `kernelK1_gaussianKernel`, `kernelK2_gaussianKernel`,
  `approxCertFn_gaussianKernel_eq`, `iteratedDeriv_two_kernelK0_gaussianKernel`,
  `iteratedDeriv_two_kernelK1_gaussianKernel`, `iteratedDeriv_two_kernelK2_gaussianKernel`,
  `iteratedDeriv_two_approxCertFn_gaussianKernel`.
- `shift_bound_imp_gamma_bound`, `gaussian_kernelK2_secondDeriv_lt`,
  `gaussian_kernelK0_K1_secondDeriv_le`, `gaussian_kernelK0_K1_secondDeriv_lt`,
  `gaussian_kernelK2_abs_le`, `gaussian_kernelK0_K1_abs_lt`,
  `gaussian_approxCertFn_secondDeriv_le`, `gaussian_approxCertFn_secondDeriv_lt`,
  `gaussian_approxCertFn_abs_lt`, `gaussian_lemma8`,
  `gaussian_approxCertFn_secondDeriv_zero_at_tau_one` (`lem:gauss2`).

## Source correspondence

- `arXiv:2311.09928`, Section 5.4 (`sections/trans-inv-kernels.tex`: Lemmas `lem:gauss1` and
  `lem:gauss2`, L313–450).
-/

namespace Papers.arxiv_2311_09928

public section

section GaussianDecayLemma

/-- Pointwise sub-Gaussian decay of normalized Gaussian kernel derivatives `κ̃_ℓ` (`0 ≤ ℓ ≤ 4`):
`|κ̃_ℓ(u)| ≤ 32 exp(-u² / (4 σ²))`. -/
theorem abs_normKernel_gaussianKernel_le_exp {σ : ℝ} (hσ : 0 < σ) {ℓ : ℕ} (hℓ : ℓ ≤ 4) (u : ℝ) :
    |normKernel (gaussianKernel σ) ℓ u| ≤ 32 * Real.exp (-u ^ 2 / (4 * σ ^ 2)) := by
  set y := u / σ
  have hy_sq : -u ^ 2 / (4 * σ ^ 2) = -(y ^ 2 / 4) := by
    simp only [y]; field_simp [hσ.ne']
  have hexp_half : Real.exp (-y ^ 2 / 2) = Real.exp (-(y ^ 2 / 4)) * Real.exp (-(y ^ 2 / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_ge : 1 + y ^ 2 / 4 + (y ^ 2 / 4) ^ 2 / 2 ≤ Real.exp (y ^ 2 / 4) :=
    exp_ge_poly_two (by positivity)
  have hmul (c : ℝ) (hc : |c| ≤ 32 * Real.exp (y ^ 2 / 4)) :
      |c * Real.exp (-y ^ 2 / 2)| ≤ 32 * Real.exp (-u ^ 2 / (4 * σ ^ 2)) := by
    rw [hy_sq, hexp_half, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    exact hc
  interval_cases ℓ
  · rw [normKernel_zero, gaussianKernel_apply,
      show -u ^ 2 / (2 * σ ^ 2) = -y ^ 2 / 2 by simp only [y]; field_simp [hσ.ne']]
    simpa using hmul 1 (by rw [abs_one]; nlinarith [sq_nonneg y])
  · rw [normKernel_gaussianKernel_one hσ]
    exact hmul (-y) (by rw [abs_neg]; nlinarith [sq_abs y, sq_nonneg (|y| - 1)])
  · rw [normKernel_gaussianKernel_two hσ]
    exact hmul (y ^ 2 - 1) (abs_le.mpr ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩)
  · rw [normKernel_gaussianKernel_three hσ]
    refine hmul (-y ^ 3 + 3 * y) ?_
    have h1 : |-y ^ 3 + 3 * y| ≤ |y| ^ 3 + 3 * |y| := (abs_add_le _ _).trans_eq
      (by rw [abs_neg, abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)])
    have h2 : |y| ^ 3 + 3 * |y| ≤ 32 * (1 + y ^ 2 / 4 + (y ^ 2 / 4) ^ 2 / 2) := by
      rw [← sq_abs y]
      nlinarith [sq_nonneg (|y| ^ 2 - |y|), sq_nonneg (|y| - 1), abs_nonneg y]
    nlinarith
  · rw [normKernel_gaussianKernel_four hσ]
    refine hmul (y ^ 4 - 6 * y ^ 2 + 3) (abs_le.mpr ⟨?_, ?_⟩)
    · nlinarith [sq_nonneg y]
    · nlinarith [sq_nonneg y]

private lemma sum_exp_of_gt_separated {σ d : ℝ} (hσ : 0 < σ) (hd : 0 < d) {s : ℕ}
    (z0 : ℝ) (z : Fin s → ℝ) (S : Finset (Fin s))
    (hgt : ∀ i ∈ S, z0 < z i) (hsep0 : ∀ i ∈ S, d ≤ |z0 - z i|)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → d ≤ |z i - z j|) :
    ∑ i ∈ S, Real.exp (-(z0 - z i) ^ 2 / (4 * σ ^ 2)) ≤
      Real.exp (-d ^ 2 / (4 * σ ^ 2)) / (1 - Real.exp (-d ^ 2 / (4 * σ ^ 2))) := by
  classical
  set r := Real.exp (-d ^ 2 / (4 * σ ^ 2))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (by
    rw [neg_div]; exact neg_lt_zero.mpr (div_pos (sq_pos_of_pos hd) (by positivity)))
  have hinj : Set.InjOn z (S : Set (Fin s)) := by
    intro i hi j hj hEq
    by_contra hne
    have h1 := hsep i hi j hj hne
    rw [hEq, sub_self, abs_zero] at h1
    linarith
  let T : Finset ℝ := S.image z
  have hsum_img : ∑ i ∈ S, Real.exp (-(z0 - z i) ^ 2 / (4 * σ ^ 2)) =
      ∑ x ∈ T, Real.exp (-(z0 - x) ^ 2 / (4 * σ ^ 2)) :=
    (Finset.sum_image (f := fun x : ℝ ↦ Real.exp (-(z0 - x) ^ 2 / (4 * σ ^ 2))) hinj).symm
  let e : Fin T.card ↪o ℝ := T.orderEmbOfFin rfl
  have hsum_fin : ∑ x ∈ T, Real.exp (-(z0 - x) ^ 2 / (4 * σ ^ 2)) =
      ∑ k : Fin T.card, Real.exp (-(z0 - e k) ^ 2 / (4 * σ ^ 2)) := by
    rw [← Finset.sum_coe_sort T (fun x ↦ Real.exp (-(z0 - x) ^ 2 / (4 * σ ^ 2)))]
    let φ : Fin T.card ≃ T := Equiv.ofBijective
      (fun k : Fin T.card ↦ (⟨e k, Finset.orderEmbOfFin_mem T rfl k⟩ : T)) ⟨
        fun a b hab ↦ e.injective (congrArg Subtype.val hab),
        fun ⟨x, hx⟩ ↦ by
          have hx' : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin T rfl]; exact hx
          obtain ⟨k, hk⟩ := hx'
          exact ⟨k, Subtype.ext hk⟩⟩
    exact (Fintype.sum_equiv φ (fun k ↦ Real.exp (-(z0 - e k) ^ 2 / (4 * σ ^ 2)))
      (fun x : T ↦ Real.exp (-(z0 - x.1) ^ 2 / (4 * σ ^ 2))) (fun _ ↦ rfl)).symm
  have hstep_lb : ∀ (k : ℕ) (hk : k < T.card), ((k : ℝ) + 1) * d ≤ e ⟨k, hk⟩ - z0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hmem : e ⟨0, hk⟩ ∈ T := Finset.orderEmbOfFin_mem T rfl ⟨0, hk⟩
      obtain ⟨i, hiS, hzi⟩ := Finset.mem_image.mp hmem
      have h1 := hsep0 i hiS
      have h2 := hgt i hiS
      rw [hzi, abs_of_neg (by linarith)] at h1
      push_cast; linarith
    | succ k ih =>
      intro hk
      have hk' : k < T.card := Nat.lt_of_succ_lt hk
      have hlt : e ⟨k, hk'⟩ < e ⟨k + 1, hk⟩ := e.strictMono (by simp [Fin.lt_def])
      obtain ⟨i, hiS, hzi⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem T rfl ⟨k, hk'⟩)
      obtain ⟨j, hjS, hzj⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem T rfl ⟨k + 1, hk⟩)
      have hne : i ≠ j := fun h ↦ (by subst h; linarith : False)
      have hdiff := hsep i hiS j hjS hne
      rw [hzi, hzj, abs_of_neg (by linarith)] at hdiff
      have hprev := ih hk'
      push_cast; linarith
  have hterm : ∀ k : Fin T.card,
      Real.exp (-(z0 - e k) ^ 2 / (4 * σ ^ 2)) ≤ r ^ ((k : ℕ) + 1) := by
    intro k
    have hlb : ((k : ℕ) + 1 : ℝ) * d ≤ e k - z0 := hstep_lb k.1 k.2
    have hk1 : (1 : ℝ) ≤ (k : ℕ) + 1 := by exact_mod_cast Nat.succ_pos k.1
    have hsq1 : (((k : ℕ) + 1 : ℝ) * d) ^ 2 ≤ (z0 - e k) ^ 2 := by
      have : (z0 - e k) ^ 2 = (e k - z0) ^ 2 := by ring
      rw [this]
      exact pow_le_pow_left₀ (by positivity) hlb 2
    have hsq2 : ((k : ℕ) + 1 : ℝ) * d ^ 2 ≤ (z0 - e k) ^ 2 := by
      have hk_sq : ((k : ℕ) + 1 : ℝ) ≤ ((k : ℕ) + 1 : ℝ) ^ 2 := by nlinarith
      calc ((k : ℕ) + 1 : ℝ) * d ^ 2 ≤ ((k : ℕ) + 1 : ℝ) ^ 2 * d ^ 2 := by gcongr
        _ = (((k : ℕ) + 1 : ℝ) * d) ^ 2 := by ring
        _ ≤ (z0 - e k) ^ 2 := hsq1
    have hexp_eq : r ^ ((k : ℕ) + 1) =
        Real.exp (-(((k : ℕ) + 1 : ℝ) * d ^ 2) / (4 * σ ^ 2)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hexp_eq]
    exact Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hsq2) (by positivity))
  have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, r ^ (k + 1) ≤ r / (1 - r) := by
    intro m
    induction m with
    | zero => exact div_nonneg hr_pos.le (by linarith)
    | succ m ih =>
      rw [Finset.sum_range_succ']
      have hmul : ∑ k ∈ Finset.range m, r ^ (k + 1 + 1) =
          r * ∑ k ∈ Finset.range m, r ^ (k + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
      rw [hmul, pow_one]
      have hstep : r * ∑ k ∈ Finset.range m, r ^ (k + 1) ≤ r * (r / (1 - r)) :=
        mul_le_mul_of_nonneg_left ih hr_pos.le
      have hEq : r * (r / (1 - r)) + r = r / (1 - r) := by
        have h1 : 1 - r ≠ 0 := by linarith
        field_simp [h1]; ring
      linarith
  rw [hsum_img, hsum_fin]
  calc ∑ k : Fin T.card, Real.exp (-(z0 - e k) ^ 2 / (4 * σ ^ 2))
      ≤ ∑ k : Fin T.card, r ^ ((k : ℕ) + 1) := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ∑ k ∈ Finset.range T.card, r ^ (k + 1) :=
        Fin.sum_univ_eq_sum_range (fun k ↦ r ^ (k + 1)) _
    _ ≤ r / (1 - r) := hgeom T.card

/-- Explicit separation decay bound for `gaussianKernel σ` at any positive separation `Δmin > 0`:
`δ_min = 64 r / (1 - r)` where `r = exp(-Δ_min² / (16 σ²))`. -/
theorem isKernelDecayBound_gaussianKernel_of_pos {σ Δmin : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δmin) :
    IsKernelDecayBound (gaussianKernel σ) Δmin
      (64 * Real.exp (-Δmin ^ 2 / (16 * σ ^ 2)) /
        (1 - Real.exp (-Δmin ^ 2 / (16 * σ ^ 2)))) := by
  classical
  set d := Δmin / 2
  have hd : 0 < d := half_pos hΔ
  have hdeq : -d ^ 2 / (4 * σ ^ 2) = -Δmin ^ 2 / (16 * σ ^ 2) := by
    simp only [d]; field_simp [hσ.ne']; ring
  set r := Real.exp (-Δmin ^ 2 / (16 * σ ^ 2))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (by
    rw [neg_div]; exact neg_lt_zero.mpr (div_pos (sq_pos_of_pos hΔ) (by positivity)))
  rw [isKernelDecayBound_iff]
  refine ⟨div_nonneg (by positivity) (by linarith), fun ℓ hℓ s z0 z hsep0 hsep ↦ ?_⟩
  let Spos : Finset (Fin s) := Finset.univ.filter (fun i ↦ z0 < z i)
  let Sneg : Finset (Fin s) := Finset.univ.filter (fun i ↦ z i < z0)
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    linarith
  have hunion : Spos ∪ Sneg = Finset.univ := by
    ext i
    simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hne : z0 ≠ z i := by
      intro h; have h1 := hsep0 i; rw [h, sub_self, abs_zero] at h1; linarith
    exact lt_or_gt_of_ne hne
  have hsum_pos : ∑ i ∈ Spos, Real.exp (-(z0 - z i) ^ 2 / (4 * σ ^ 2)) ≤ r / (1 - r) := by
    simpa only [hdeq, r] using sum_exp_of_gt_separated hσ hd z0 z Spos
      (fun i hi ↦ (Finset.mem_filter.mp hi).2) (fun i _ ↦ hsep0 i) (fun i _ j _ hne ↦ hsep i j hne)
  have hsum_neg : ∑ i ∈ Sneg, Real.exp (-(z0 - z i) ^ 2 / (4 * σ ^ 2)) ≤ r / (1 - r) := by
    have hEq : ∑ i ∈ Sneg, Real.exp (-(z0 - z i) ^ 2 / (4 * σ ^ 2)) =
        ∑ i ∈ Sneg, Real.exp (-((-z0) - (-z i)) ^ 2 / (4 * σ ^ 2)) :=
      Finset.sum_congr rfl fun i _ ↦ by congr 2; ring
    rw [hEq]
    simpa only [hdeq, r] using sum_exp_of_gt_separated hσ hd (-z0) (fun i ↦ -z i) Sneg
      (fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; linarith)
      (fun i _ ↦ by
        have := hsep0 i; rwa [show -z0 - -z i = -(z0 - z i) by ring, abs_neg])
      (fun i _ j _ hne ↦ by
        have := hsep i j hne; rwa [show -z i - -z j = -(z i - z j) by ring, abs_neg])
  calc ∑ i : Fin s, |normKernel (gaussianKernel σ) ℓ (z0 - z i)|
      ≤ ∑ i : Fin s, (32 * Real.exp (-(z0 - z i) ^ 2 / (4 * σ ^ 2))) :=
        Finset.sum_le_sum fun i _ ↦ abs_normKernel_gaussianKernel_le_exp hσ hℓ (z0 - z i)
    _ = 32 * ∑ i : Fin s, Real.exp (-(z0 - z i) ^ 2 / (4 * σ ^ 2)) := by rw [← Finset.mul_sum]
    _ = 32 * (∑ i ∈ Spos, Real.exp (-(z0 - z i) ^ 2 / (4 * σ ^ 2)) +
          ∑ i ∈ Sneg, Real.exp (-(z0 - z i) ^ 2 / (4 * σ ^ 2))) := by
        rw [← Finset.sum_union hdisj, hunion]
    _ ≤ 32 * (r / (1 - r) + r / (1 - r)) := by gcongr
    _ = 64 * r / (1 - r) := by ring

/-- Lemma 7 (`lem:gauss1`, `arXiv:2311.09928`): for any `c > 0`, the Gaussian kernel satisfies
`IsKernelDecayBound (gaussianKernel σ) Δmin c` once
`Δmin ≥ 4 σ √(max (log 2) (log (128 / c)))`. -/
theorem isKernelDecayBound_gaussianKernel {σ c Δmin : ℝ} (hσ : 0 < σ) (hc : 0 < c)
    (hΔ : 4 * σ * Real.sqrt (max (Real.log 2) (Real.log (128 / c))) ≤ Δmin) :
    IsKernelDecayBound (gaussianKernel σ) Δmin c := by
  set M := max (Real.log 2) (Real.log (128 / c))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hMpos : 0 < M := lt_of_lt_of_le hlog2 (le_max_left _ _)
  have hΔpos : 0 < Δmin := lt_of_lt_of_le (by positivity) hΔ
  have hsq : 16 * σ ^ 2 * M ≤ Δmin ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hΔ 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hMpos.le] at h1
    linarith
  have hdiv : M ≤ Δmin ^ 2 / (16 * σ ^ 2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  set r := Real.exp (-Δmin ^ 2 / (16 * σ ^ 2))
  have hr_half : r ≤ 1 / 2 := by
    calc r ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by
            rw [neg_div]; linarith [le_max_left (Real.log 2) (Real.log (128 / c))])
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  have hr_c : r ≤ c / 128 := by
    calc r ≤ Real.exp (-Real.log (128 / c)) := Real.exp_le_exp.mpr (by
            rw [neg_div]; linarith [le_max_right (Real.log 2) (Real.log (128 / c))])
      _ = c / 128 := by
          rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 128 / c), inv_div]
  have hbound_le : 64 * r / (1 - r) ≤ c := by
    rw [div_le_iff₀ (by linarith)]
    have hr_pos : 0 < r := Real.exp_pos _
    nlinarith
  have hbase := isKernelDecayBound_gaussianKernel_of_pos hσ hΔpos
  rw [isKernelDecayBound_iff] at hbase ⊢
  exact ⟨hc.le, fun ℓ hℓ s z0 z h1 h2 ↦ (hbase.2 ℓ hℓ s z0 z h1 h2).trans hbound_le⟩

/-- Corollary of Lemma 7 (`lem:gauss1`) for `0 < c ≤ 1`:
`4 σ √(log (128 / c)) ≤ Δmin → IsKernelDecayBound (gaussianKernel σ) Δmin c`. -/
theorem isKernelDecayBound_gaussianKernel_of_le_one {σ c Δmin : ℝ} (hσ : 0 < σ) (hc : 0 < c)
    (hc1 : c ≤ 1) (hΔ : 4 * σ * Real.sqrt (Real.log (128 / c)) ≤ Δmin) :
    IsKernelDecayBound (gaussianKernel σ) Δmin c := by
  have hle : Real.log 2 ≤ Real.log (128 / c) := Real.log_le_log (by norm_num) (by
    rw [le_div_iff₀ hc]; linarith)
  exact isKernelDecayBound_gaussianKernel hσ hc (by rwa [max_eq_right hle])

end GaussianDecayLemma

section GaussianKernelFormulas

private lemma exp_neg_half_sq_mul (u : ℝ) :
    Real.exp (-u ^ 2 / 2) * Real.exp (-u ^ 2 / 2) = Real.exp (-u ^ 2) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma exp_neg_half_sq_pow_two (u : ℝ) :
    Real.exp (-u ^ 2 / 2) ^ 2 = Real.exp (-u ^ 2) := by
  rw [sq, exp_neg_half_sq_mul]

/-- Explicit formula for `K_0` of the Gaussian kernel (`sections/trans-inv-kernels.tex`: L360). -/
theorem kernelK0_gaussianKernel {σ : ℝ} (hσ : 0 < σ) (τ x : ℝ) :
    kernelK0 (gaussianKernel σ) τ x = (τ ^ 2 * (x / σ) ^ 2 + 1) * Real.exp (-(x / σ) ^ 2) := by
  rw [kernelK0_def, gaussianKernel_apply, normKernel_gaussianKernel_one hσ,
    show -x ^ 2 / (2 * σ ^ 2) = -(x / σ) ^ 2 / 2 by field_simp [hσ.ne'],
    mul_pow, exp_neg_half_sq_pow_two]
  ring

/-- Explicit formula for `K_1` of the Gaussian kernel (`sections/trans-inv-kernels.tex`: L361). -/
theorem kernelK1_gaussianKernel {σ : ℝ} (hσ : 0 < σ) (τ x : ℝ) :
    kernelK1 (gaussianKernel σ) τ x =
      -(x / σ) * (τ ^ 2 * (x / σ) ^ 2 + 1 - τ ^ 2) * Real.exp (-(x / σ) ^ 2) := by
  rw [kernelK1_def, gaussianKernel_apply, normKernel_gaussianKernel_one hσ,
    normKernel_gaussianKernel_two hσ,
    show -x ^ 2 / (2 * σ ^ 2) = -(x / σ) ^ 2 / 2 by field_simp [hσ.ne']]
  calc -(x / σ) * Real.exp (-(x / σ) ^ 2 / 2) *
        (Real.exp (-(x / σ) ^ 2 / 2) + τ ^ 2 * (((x / σ) ^ 2 - 1) * Real.exp (-(x / σ) ^ 2 / 2)))
      = -(x / σ) * (τ ^ 2 * (x / σ) ^ 2 + 1 - τ ^ 2) *
          (Real.exp (-(x / σ) ^ 2 / 2) * Real.exp (-(x / σ) ^ 2 / 2)) := by ring
    _ = _ := by rw [exp_neg_half_sq_mul]

/-- Explicit formula for `K_2` of the Gaussian kernel (`sections/trans-inv-kernels.tex`: L363). -/
theorem kernelK2_gaussianKernel {σ : ℝ} (hσ : 0 < σ) (τ x : ℝ) :
    kernelK2 (gaussianKernel σ) τ x =
      τ⁻¹ ^ 2 * (τ ^ 2 * ((x / σ) ^ 2 - 1) ^ 2 + (x / σ) ^ 2) * Real.exp (-(x / σ) ^ 2) := by
  rw [kernelK2_def, normKernel_gaussianKernel_one hσ, normKernel_gaussianKernel_two hσ,
    mul_pow, mul_pow, exp_neg_half_sq_pow_two]
  ring

private lemma hasDerivAt_pow_real (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ k) ((k : ℝ) * x ^ (k - 1)) x := by
  induction k with
  | zero => simpa using hasDerivAt_const x (1 : ℝ)
  | succ k ih =>
    convert ih.mul (hasDerivAt_id x) using 1
    · ext y; simp [pow_succ]
    · cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, id_eq]
        push_cast
        ring

private lemma deriv_normKernel_gaussianKernel_one {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (normKernel (gaussianKernel σ) 1) (σ⁻¹ * normKernel (gaussianKernel σ) 2 x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -(y / σ)) (-(1 / σ)) x := by
    convert ((hasDerivAt_id x).div_const σ).const_mul (-1) using 1 <;> [ext y; skip]
    · dsimp only [id]; ring
    · ring
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y / σ) ^ 2 / 2))
      (Real.exp (-(x / σ) ^ 2 / 2) * (-(x / σ ^ 2))) x := by
    have hp : HasDerivAt (fun y : ℝ ↦ (y / σ) ^ 2) (2 * (x / σ) * (1 / σ)) x := by
      have h := (hasDerivAt_pow_real 2 (x / σ)).comp x ((hasDerivAt_id x).div_const σ)
      convert h using 1
      · ext y; rfl
      · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    have harg : HasDerivAt (fun y : ℝ ↦ -(y / σ) ^ 2 / 2) (-(x / σ ^ 2)) x := by
      convert (hp.const_mul (-1)).div_const 2 using 1
      · ext y; ring
      · field_simp [hσ.ne']
    exact harg.exp
  have heq : normKernel (gaussianKernel σ) 1 =
      fun y ↦ -(y / σ) * Real.exp (-(y / σ) ^ 2 / 2) := funext (normKernel_gaussianKernel_one hσ)
  rw [heq, normKernel_gaussianKernel_two hσ]
  convert h1.mul h2 using 1
  field_simp [hσ.ne']; ring

/-- Exact quadratic expansion of `approxCertFn` in terms of `K_0, K_1, K_2`
(`sections/trans-inv-kernels.tex`: L351–352). -/
theorem approxCertFn_gaussianKernel_eq {σ : ℝ} (hσ : 0 < σ) (τ sa sb x : ℝ) :
    approxCertFn (gaussianKernel σ) τ sa sb x =
      sa ^ 2 * kernelK0 (gaussianKernel σ) τ x + sb ^ 2 * kernelK2 (gaussianKernel σ) τ x -
        2 * sa * sb * τ⁻¹ * kernelK1 (gaussianKernel σ) τ x := by
  have hd_κ : HasDerivAt (gaussianKernel σ) (σ⁻¹ * normKernel (gaussianKernel σ) 1 x) x := by
    have hdiff : DifferentiableAt ℝ (gaussianKernel σ) x :=
      ((contDiff_gaussianKernel σ).differentiable (by simp)) x
    convert hdiff.hasDerivAt using 1
    rw [deriv_gaussianKernel hσ, normKernel_gaussianKernel_one hσ,
      show -x ^ 2 / (2 * σ ^ 2) = -(x / σ) ^ 2 / 2 by field_simp [hσ.ne']]
    field_simp [hσ.ne']
  have hd_g : HasDerivAt (approxAtomFn (gaussianKernel σ) τ sa sb)
      (sa * (σ⁻¹ * normKernel (gaussianKernel σ) 1 x) -
        sb * τ⁻¹ * (σ⁻¹ * normKernel (gaussianKernel σ) 2 x)) x := by
    have heq : approxAtomFn (gaussianKernel σ) τ sa sb =
        fun y ↦ sa * gaussianKernel σ y - sb * τ⁻¹ * normKernel (gaussianKernel σ) 1 y :=
      funext (approxAtomFn_def (gaussianKernel σ) τ sa sb)
    rw [heq]
    exact (hd_κ.const_mul sa).sub ((deriv_normKernel_gaussianKernel_one hσ x).const_mul (sb * τ⁻¹))
  rw [approxCertFn_def, approxAtomFn_def, hd_g.deriv, abs_iteratedDeriv_two_gaussianKernel_zero hσ,
    kernelK0_def, kernelK1_def, kernelK2_def]
  field_simp [hσ.ne']
  ring

private lemma hasDerivAt_poly_exp_neg_sq {P : ℝ → ℝ} {P' u : ℝ} (hP : HasDerivAt P P' u) :
    HasDerivAt (fun t ↦ P t * Real.exp (-t ^ 2)) ((P' - 2 * u * P u) * Real.exp (-u ^ 2)) u := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Real.exp (-u ^ 2) * (-2 * u)) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-2 * u) u := by
      convert (hasDerivAt_pow_real 2 u).const_mul (-1) using 1
      · ext t; ring
      · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    exact h1.exp
  convert hP.mul hexp using 1; ring

private lemma hasDerivAt_scaled_poly_exp {σ : ℝ} {P P' P'' : ℝ → ℝ}
    (hP : ∀ u, HasDerivAt P (P' u) u) (hP' : ∀ u, HasDerivAt P' (P'' u) u) :
    (∀ x, HasDerivAt (fun y ↦ P (y / σ) * Real.exp (-(y / σ) ^ 2))
      (σ⁻¹ * (P' (x / σ) - 2 * (x / σ) * P (x / σ)) * Real.exp (-(x / σ) ^ 2)) x) ∧
    (∀ x, HasDerivAt (fun y ↦ σ⁻¹ * (P' (y / σ) - 2 * (y / σ) * P (y / σ)) *
        Real.exp (-(y / σ) ^ 2))
      (σ⁻¹ ^ 2 * (P'' (x / σ) - 4 * (x / σ) * P' (x / σ) + (4 * (x / σ) ^ 2 - 2) * P (x / σ)) *
        Real.exp (-(x / σ) ^ 2)) x) := by
  have hdiv (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y / σ) σ⁻¹ x := by
    simpa [one_div] using (hasDerivAt_id x).div_const σ
  constructor
  · intro x
    have hcomp := (hasDerivAt_poly_exp_neg_sq (hP (x / σ))).comp x (hdiv x)
    convert hcomp using 1
    · ext y; dsimp only [Function.comp_def]
    · ring
  · intro x
    have hQ : ∀ u, HasDerivAt (fun t ↦ P' t - 2 * t * P t)
        (P'' u - 2 * P u - 2 * u * P' u) u := fun u ↦ by
      have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 u := by
        simpa using (hasDerivAt_id u).const_mul 2
      convert (hP' u).sub (h2t.mul (hP u)) using 1; ring
    have hstep := (hasDerivAt_poly_exp_neg_sq (hQ (x / σ))).comp x (hdiv x)
    convert hstep.const_mul σ⁻¹ using 1
    · ext y; dsimp only [Function.comp_def]; ring
    · ring

private lemma hasDerivAt_kernelK0_gaussian {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    ∃ f', (∀ x, HasDerivAt (kernelK0 (gaussianKernel σ) τ) (f' x) x) ∧
      (∀ x, HasDerivAt f' (σ⁻¹ ^ 2 *
        (4 * τ ^ 2 * (x / σ) ^ 4 + (4 - 10 * τ ^ 2) * (x / σ) ^ 2 - 2 + 2 * τ ^ 2) *
        Real.exp (-(x / σ) ^ 2)) x) := by
  let P (u : ℝ) := τ ^ 2 * u ^ 2 + 1
  let P' (u : ℝ) := 2 * τ ^ 2 * u
  let P'' (_ : ℝ) := 2 * τ ^ 2
  have hP : ∀ u, HasDerivAt P (P' u) u := fun u ↦ by
    convert ((hasDerivAt_pow_real 2 u).const_mul (τ ^ 2)).add_const 1 using 1
    dsimp [P']; simp only [pow_one]; ring
  have hP' : ∀ u, HasDerivAt P' (P'' u) u := fun u ↦ by
    simpa [P', P''] using (hasDerivAt_id u).const_mul (2 * τ ^ 2)
  obtain ⟨hd1, hd2⟩ := hasDerivAt_scaled_poly_exp (σ := σ) hP hP'
  refine ⟨fun x ↦ σ⁻¹ * (P' (x / σ) - 2 * (x / σ) * P (x / σ)) * Real.exp (-(x / σ) ^ 2),
    fun x ↦ ?_, fun x ↦ ?_⟩
  · convert hd1 x using 1; exact funext (kernelK0_gaussianKernel hσ τ)
  · convert hd2 x using 1; dsimp only [P, P', P'']; ring

private lemma hasDerivAt_kernelK1_gaussian {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    ∃ f', (∀ x, HasDerivAt (kernelK1 (gaussianKernel σ) τ) (f' x) x) ∧
      (∀ x, HasDerivAt f' (σ⁻¹ ^ 2 *
        (-2 * (x / σ) * (2 * τ ^ 2 * (x / σ) ^ 4 + (2 - 9 * τ ^ 2) * (x / σ) ^ 2 +
          6 * τ ^ 2 - 3)) * Real.exp (-(x / σ) ^ 2)) x) := by
  let P (u : ℝ) := -(τ ^ 2) * u ^ 3 + (τ ^ 2 - 1) * u
  let P' (u : ℝ) := -(3 * τ ^ 2) * u ^ 2 + (τ ^ 2 - 1)
  let P'' (u : ℝ) := -(6 * τ ^ 2) * u
  have hP : ∀ u, HasDerivAt P (P' u) u := fun u ↦ by
    have h1 := (hasDerivAt_pow_real 3 u).const_mul (-(τ ^ 2))
    have h2 := (hasDerivAt_id u).const_mul (τ ^ 2 - 1)
    refine (h1.add h2).congr_deriv ?_
    dsimp only [P']; simp only [Nat.cast_ofNat, Nat.reduceSub]; ring
  have hP' : ∀ u, HasDerivAt P' (P'' u) u := fun u ↦ by
    convert ((hasDerivAt_pow_real 2 u).const_mul (-(3 * τ ^ 2))).add_const (τ ^ 2 - 1)
      using 1
    dsimp only [P'']; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  obtain ⟨hd1, hd2⟩ := hasDerivAt_scaled_poly_exp (σ := σ) hP hP'
  refine ⟨fun x ↦ σ⁻¹ * (P' (x / σ) - 2 * (x / σ) * P (x / σ)) * Real.exp (-(x / σ) ^ 2),
    fun x ↦ ?_, fun x ↦ ?_⟩
  · convert hd1 x using 1
    ext y; rw [kernelK1_gaussianKernel hσ τ]; dsimp only [P]; ring
  · convert hd2 x using 1; dsimp only [P, P', P'']; ring

private lemma hasDerivAt_kernelK2_gaussian {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    ∃ f', (∀ x, HasDerivAt (kernelK2 (gaussianKernel σ) τ) (f' x) x) ∧
      (∀ x, HasDerivAt f' (σ⁻¹ ^ 2 *
        (τ⁻¹ ^ 2 * (4 * τ ^ 2 * (x / σ) ^ 6 + (4 - 26 * τ ^ 2) * (x / σ) ^ 4 +
          (36 * τ ^ 2 - 10) * (x / σ) ^ 2 - 6 * τ ^ 2 + 2)) * Real.exp (-(x / σ) ^ 2)) x) := by
  let P (u : ℝ) := τ⁻¹ ^ 2 * (τ ^ 2 * u ^ 4 + (1 - 2 * τ ^ 2) * u ^ 2 + τ ^ 2)
  let P' (u : ℝ) := τ⁻¹ ^ 2 * (4 * τ ^ 2 * u ^ 3 + 2 * (1 - 2 * τ ^ 2) * u)
  let P'' (u : ℝ) := τ⁻¹ ^ 2 * (12 * τ ^ 2 * u ^ 2 + 2 * (1 - 2 * τ ^ 2))
  have hP : ∀ u, HasDerivAt P (P' u) u := fun u ↦ by
    have h1 := (hasDerivAt_pow_real 4 u).const_mul (τ ^ 2)
    have h2 := (hasDerivAt_pow_real 2 u).const_mul (1 - 2 * τ ^ 2)
    convert (((h1.add h2).add_const (τ ^ 2)).const_mul (τ⁻¹ ^ 2)) using 1
    dsimp only [P']; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hP' : ∀ u, HasDerivAt P' (P'' u) u := fun u ↦ by
    have h1 := (hasDerivAt_pow_real 3 u).const_mul (4 * τ ^ 2)
    have h2 := (hasDerivAt_id u).const_mul (2 * (1 - 2 * τ ^ 2))
    refine ((h1.add h2).const_mul (τ⁻¹ ^ 2)).congr_deriv ?_
    dsimp only [P'']; simp only [Nat.cast_ofNat, Nat.reduceSub]; ring
  obtain ⟨hd1, hd2⟩ := hasDerivAt_scaled_poly_exp (σ := σ) hP hP'
  refine ⟨fun x ↦ σ⁻¹ * (P' (x / σ) - 2 * (x / σ) * P (x / σ)) * Real.exp (-(x / σ) ^ 2),
    fun x ↦ ?_, fun x ↦ ?_⟩
  · convert hd1 x using 1
    ext y; rw [kernelK2_gaussianKernel hσ τ]; dsimp only [P]; ring
  · convert hd2 x using 1; dsimp only [P, P', P'']; ring

private lemma iteratedDeriv_two_of_hasDerivAt {f f' f'' : ℝ → ℝ}
    (h1 : ∀ x, HasDerivAt f (f' x) x) (h2 : ∀ x, HasDerivAt f' (f'' x) x) (x : ℝ) :
    iteratedDeriv 2 f x = f'' x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv f = f' from funext fun y ↦ (h1 y).deriv]
  exact (h2 x).deriv

/-- Exact second derivative of `K_0` for the Gaussian kernel
(`sections/trans-inv-kernels.tex`: L368). -/
theorem iteratedDeriv_two_kernelK0_gaussianKernel {σ : ℝ} (hσ : 0 < σ) (τ x : ℝ) :
    iteratedDeriv 2 (kernelK0 (gaussianKernel σ) τ) x =
      σ⁻¹ ^ 2 * (4 * τ ^ 2 * (x / σ) ^ 4 + (4 - 10 * τ ^ 2) * (x / σ) ^ 2 - 2 + 2 * τ ^ 2) *
        Real.exp (-(x / σ) ^ 2) := by
  obtain ⟨_, h1, h2⟩ := hasDerivAt_kernelK0_gaussian hσ τ
  exact iteratedDeriv_two_of_hasDerivAt h1 h2 x

/-- Exact second derivative of `K_1` for the Gaussian kernel
(`sections/trans-inv-kernels.tex`: L369). -/
theorem iteratedDeriv_two_kernelK1_gaussianKernel {σ : ℝ} (hσ : 0 < σ) (τ x : ℝ) :
    iteratedDeriv 2 (kernelK1 (gaussianKernel σ) τ) x =
      σ⁻¹ ^ 2 * (-2 * (x / σ) * (2 * τ ^ 2 * (x / σ) ^ 4 + (2 - 9 * τ ^ 2) * (x / σ) ^ 2 +
        6 * τ ^ 2 - 3)) * Real.exp (-(x / σ) ^ 2) := by
  obtain ⟨_, h1, h2⟩ := hasDerivAt_kernelK1_gaussian hσ τ
  exact iteratedDeriv_two_of_hasDerivAt h1 h2 x

/-- Exact second derivative of `K_2` for the Gaussian kernel
(`sections/trans-inv-kernels.tex`: L370). -/
theorem iteratedDeriv_two_kernelK2_gaussianKernel {σ : ℝ} (hσ : 0 < σ) (τ x : ℝ) :
    iteratedDeriv 2 (kernelK2 (gaussianKernel σ) τ) x =
      σ⁻¹ ^ 2 * (τ⁻¹ ^ 2 * (4 * τ ^ 2 * (x / σ) ^ 6 + (4 - 26 * τ ^ 2) * (x / σ) ^ 4 +
        (36 * τ ^ 2 - 10) * (x / σ) ^ 2 - 6 * τ ^ 2 + 2)) * Real.exp (-(x / σ) ^ 2) := by
  obtain ⟨_, h1, h2⟩ := hasDerivAt_kernelK2_gaussian hσ τ
  exact iteratedDeriv_two_of_hasDerivAt h1 h2 x

/-- Value `K_0''(0) = σ⁻² (-2 + 2 τ²)` for the Gaussian kernel. -/
theorem iteratedDeriv_two_kernelK0_gaussianKernel_zero {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    iteratedDeriv 2 (kernelK0 (gaussianKernel σ) τ) 0 = σ⁻¹ ^ 2 * (-2 + 2 * τ ^ 2) := by
  rw [iteratedDeriv_two_kernelK0_gaussianKernel hσ τ 0]; simp

/-- Value `K_1''(0) = 0` for the Gaussian kernel. -/
theorem iteratedDeriv_two_kernelK1_gaussianKernel_zero {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    iteratedDeriv 2 (kernelK1 (gaussianKernel σ) τ) 0 = 0 := by
  rw [iteratedDeriv_two_kernelK1_gaussianKernel hσ τ 0]; simp

/-- Value `K_2''(0) = σ⁻² τ⁻² (-6 τ² + 2)` for the Gaussian kernel. -/
theorem iteratedDeriv_two_kernelK2_gaussianKernel_zero {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    iteratedDeriv 2 (kernelK2 (gaussianKernel σ) τ) 0 =
      σ⁻¹ ^ 2 * (τ⁻¹ ^ 2 * (-6 * τ ^ 2 + 2)) := by
  rw [iteratedDeriv_two_kernelK2_gaussianKernel hσ τ 0]; simp

/-- Exact second derivative of `approxCertFn` as a linear combination of `K_0'', K_1'', K_2''`. -/
theorem iteratedDeriv_two_approxCertFn_gaussianKernel {σ : ℝ} (hσ : 0 < σ) (τ sa sb x : ℝ) :
    iteratedDeriv 2 (approxCertFn (gaussianKernel σ) τ sa sb) x =
      sa ^ 2 * iteratedDeriv 2 (kernelK0 (gaussianKernel σ) τ) x +
        sb ^ 2 * iteratedDeriv 2 (kernelK2 (gaussianKernel σ) τ) x -
        2 * sa * sb * τ⁻¹ * iteratedDeriv 2 (kernelK1 (gaussianKernel σ) τ) x := by
  obtain ⟨f0', h01, h02⟩ := hasDerivAt_kernelK0_gaussian hσ τ
  obtain ⟨f1', h11, h12⟩ := hasDerivAt_kernelK1_gaussian hσ τ
  obtain ⟨f2', h21, h22⟩ := hasDerivAt_kernelK2_gaussian hσ τ
  have hd1 : ∀ y, HasDerivAt (approxCertFn (gaussianKernel σ) τ sa sb)
      (sa ^ 2 * f0' y + sb ^ 2 * f2' y - 2 * sa * sb * τ⁻¹ * f1' y) y := fun y ↦ by
    have heq : approxCertFn (gaussianKernel σ) τ sa sb = fun z ↦
        sa ^ 2 * kernelK0 (gaussianKernel σ) τ z + sb ^ 2 * kernelK2 (gaussianKernel σ) τ z -
          2 * sa * sb * τ⁻¹ * kernelK1 (gaussianKernel σ) τ z :=
      funext (approxCertFn_gaussianKernel_eq hσ τ sa sb)
    rw [heq]
    exact (((h01 y).const_mul (sa ^ 2)).add ((h21 y).const_mul (sb ^ 2))).sub
      ((h11 y).const_mul (2 * sa * sb * τ⁻¹))
  have hd2 : ∀ y, HasDerivAt (fun z ↦ sa ^ 2 * f0' z + sb ^ 2 * f2' z - 2 * sa * sb * τ⁻¹ * f1' z)
      (sa ^ 2 * iteratedDeriv 2 (kernelK0 (gaussianKernel σ) τ) y +
        sb ^ 2 * iteratedDeriv 2 (kernelK2 (gaussianKernel σ) τ) y -
        2 * sa * sb * τ⁻¹ * iteratedDeriv 2 (kernelK1 (gaussianKernel σ) τ) y) y := fun y ↦ by
    rw [iteratedDeriv_two_of_hasDerivAt h01 h02 y, iteratedDeriv_two_of_hasDerivAt h11 h12 y,
      iteratedDeriv_two_of_hasDerivAt h21 h22 y]
    exact (((h02 y).const_mul (sa ^ 2)).add ((h22 y).const_mul (sb ^ 2))).sub
      ((h12 y).const_mul (2 * sa * sb * τ⁻¹))
  exact iteratedDeriv_two_of_hasDerivAt hd1 hd2 x

end GaussianKernelFormulas

section GaussianCertificateLemma

/-- Bridge from the shift hypothesis `|t| √|κ''(0)| ≤ τ² min(1/10, (1 - τ²)/2)` to unit-norm
sign coordinates `(sa, sb)` satisfying `|sb / (sa τ)| ≤ min(1/10, (1 - τ²)/2)`. -/
theorem shift_bound_imp_gamma_bound {σ τ a b t sa sb : ℝ} (hτ : 0 < τ) (ha : a ≠ 0)
    (hb : b = Real.sqrt |iteratedDeriv 2 (gaussianKernel σ) 0| * a * t / τ)
    (hsa : sa = a / Real.sqrt (a ^ 2 + b ^ 2)) (hsb : sb = b / Real.sqrt (a ^ 2 + b ^ 2))
    (ht : |t| * Real.sqrt |iteratedDeriv 2 (gaussianKernel σ) 0| ≤
      τ ^ 2 * min (1 / 10 : ℝ) ((1 - τ ^ 2) / 2)) :
    sa ≠ 0 ∧ sa ^ 2 + sb ^ 2 = 1 ∧ |sb / (sa * τ)| ≤ min (1 / 10 : ℝ) ((1 - τ ^ 2) / 2) := by
  have hsum_pos : 0 < a ^ 2 + b ^ 2 := by nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
  have hsqrt_pos : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hsum_pos
  have hsa_ne : sa ≠ 0 := by rw [hsa]; exact div_ne_zero ha hsqrt_pos.ne'
  have hunit : sa ^ 2 + sb ^ 2 = 1 := by
    rw [hsa, hsb, div_pow, div_pow, Real.sq_sqrt hsum_pos.le, ← add_div, div_self hsum_pos.ne']
  have hratio : sb / (sa * τ) = t * Real.sqrt |iteratedDeriv 2 (gaussianKernel σ) 0| / τ ^ 2 := by
    rw [hsa, hsb, hb]; field_simp [ha, hτ.ne', hsqrt_pos.ne']
  have hgamma : |sb / (sa * τ)| ≤ min (1 / 10 : ℝ) ((1 - τ ^ 2) / 2) := by
    rw [hratio, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (sq_pos_of_pos hτ), div_le_iff₀ (sq_pos_of_pos hτ)]
    linarith
  exact ⟨hsa_ne, hunit, hgamma⟩

/-- Near-origin curvature bound for `K_2` (`lem:gauss2`, step 1):
for `τ ∈ [4/5, 1]` and `|x| ≤ 0.3 σ`, `K_2''(x) < (1/10) K_2''(0) < 0`. -/
theorem gaussian_kernelK2_secondDeriv_lt {σ τ x : ℝ} (hσ : 0 < σ) (hτ0 : 4 / 5 ≤ τ)
    (hτ1 : τ ≤ 1) (hx : |x| ≤ (3 / 10 : ℝ) * σ) :
    iteratedDeriv 2 (kernelK2 (gaussianKernel σ) τ) x <
      (1 / 10 : ℝ) * iteratedDeriv 2 (kernelK2 (gaussianKernel σ) τ) 0 ∧
    (1 / 10 : ℝ) * iteratedDeriv 2 (kernelK2 (gaussianKernel σ) τ) 0 < 0 := by
  set y := τ ^ 2
  set s := (x / σ) ^ 2
  have hy0 : (16 / 25 : ℝ) ≤ y := by nlinarith
  have hy1 : y ≤ 1 := by nlinarith
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs1 : s ≤ 9 / 100 := by
    have hu : |x / σ| ≤ 3 / 10 := by
      rw [abs_div, abs_of_pos hσ, div_le_iff₀ hσ]; exact hx
    rw [show s = |x / σ| ^ 2 from (sq_abs _).symm]
    nlinarith [abs_nonneg (x / σ)]
  have hP_le : 4 * y * s ^ 3 + (4 - 26 * y) * s ^ 2 + (36 * y - 10) * s - 6 * y + 2 ≤
      -(1 / 5 : ℝ) * (6 * y - 2) := by
    have hhi : 4 * y * s ^ 3 + (4 - 26 * y) * s ^ 2 ≤ 0 := by
      have : 4 * y * s + 4 - 26 * y ≤ 0 := by nlinarith
      have hfac : 4 * y * s ^ 3 + (4 - 26 * y) * s ^ 2 = s ^ 2 * (4 * y * s + 4 - 26 * y) := by
        ring
      rw [hfac]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) this
    nlinarith
  have hexp_gt : (1 / 2 : ℝ) < Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
  have hprod : (4 * y * s ^ 3 + (4 - 26 * y) * s ^ 2 + (36 * y - 10) * s - 6 * y + 2) *
      Real.exp (-s) < (1 / 10 : ℝ) * (-6 * y + 2) := by
    nlinarith
  have hc_pos : 0 < σ⁻¹ ^ 2 * τ⁻¹ ^ 2 := by positivity
  rw [iteratedDeriv_two_kernelK2_gaussianKernel hσ τ x,
    iteratedDeriv_two_kernelK2_gaussianKernel_zero hσ τ]
  constructor
  · have hEqL : σ⁻¹ ^ 2 * (τ⁻¹ ^ 2 * (4 * τ ^ 2 * (x / σ) ^ 6 + (4 - 26 * τ ^ 2) * (x / σ) ^ 4 +
        (36 * τ ^ 2 - 10) * (x / σ) ^ 2 - 6 * τ ^ 2 + 2)) * Real.exp (-(x / σ) ^ 2) =
        (σ⁻¹ ^ 2 * τ⁻¹ ^ 2) *
          ((4 * y * s ^ 3 + (4 - 26 * y) * s ^ 2 + (36 * y - 10) * s - 6 * y + 2) *
            Real.exp (-s)) := by simp only [y, s]; ring
    have hEqR : (1 / 10 : ℝ) * (σ⁻¹ ^ 2 * (τ⁻¹ ^ 2 * (-6 * τ ^ 2 + 2))) =
        (σ⁻¹ ^ 2 * τ⁻¹ ^ 2) * ((1 / 10 : ℝ) * (-6 * y + 2)) := by simp only [y]; ring
    rw [hEqL, hEqR]
    exact mul_lt_mul_of_pos_left hprod hc_pos
  · have : -6 * τ ^ 2 + 2 < 0 := by nlinarith
    nlinarith

private lemma gaussian_kernelK0_secondDeriv_le_zero_pt {σ τ x : ℝ} (hσ : 0 < σ) (hτ0 : 4 / 5 ≤ τ)
    (hτ1 : τ ≤ 1) (hx : |x| ≤ (3 / 10 : ℝ) * σ) :
    iteratedDeriv 2 (kernelK0 (gaussianKernel σ) τ) x ≤
      iteratedDeriv 2 (kernelK0 (gaussianKernel σ) τ) 0 := by
  set y := τ ^ 2
  set s := (x / σ) ^ 2
  have hy0 : (16 / 25 : ℝ) ≤ y := by nlinarith
  have hy1 : y ≤ 1 := by nlinarith
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs1 : s ≤ 9 / 100 := by
    have hu : |x / σ| ≤ 3 / 10 := by
      rw [abs_div, abs_of_pos hσ, div_le_iff₀ hσ]; exact hx
    rw [show s = |x / σ| ^ 2 from (sq_abs _).symm]; nlinarith [abs_nonneg (x / σ)]
  have hlin : 4 * y * s + 4 - 10 * y ≤ 4 - 241 / 25 * y := by nlinarith
  have hA_neg : 4 * y * s ^ 2 + (4 - 10 * y) * s - 2 + 2 * y ≤ 0 := by
    have : s * (4 * y * s + 4 - 10 * y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 (by nlinarith)
    linarith
  have hexp_ge : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
  have hprod1 : (4 * y * s ^ 2 + (4 - 10 * y) * s - 2 + 2 * y) * Real.exp (-s) ≤
      (4 * y * s ^ 2 + (4 - 10 * y) * s - 2 + 2 * y) * (1 - s) := by nlinarith
  have hprod2 : (4 * y * s ^ 2 + (4 - 10 * y) * s - 2 + 2 * y) * (1 - s) ≤ -2 + 2 * y := by
    have hfac : (4 * y * s ^ 2 + (4 - 10 * y) * s - 2 + 2 * y) * (1 - s) - (-2 + 2 * y) =
        s * ((1 - s) * (4 * y * s + 4 - 10 * y) + 2 * (1 - y)) := by ring
    have hinner : (1 - s) * (4 * y * s + 4 - 10 * y) + 2 * (1 - y) ≤ 0 := by nlinarith
    linarith [mul_nonpos_of_nonneg_of_nonpos hs0 hinner]
  rw [iteratedDeriv_two_kernelK0_gaussianKernel hσ τ x,
    iteratedDeriv_two_kernelK0_gaussianKernel_zero hσ τ]
  have hEq : σ⁻¹ ^ 2 * (4 * τ ^ 2 * (x / σ) ^ 4 + (4 - 10 * τ ^ 2) * (x / σ) ^ 2 - 2 + 2 * τ ^ 2) *
      Real.exp (-(x / σ) ^ 2) =
      σ⁻¹ ^ 2 * ((4 * y * s ^ 2 + (4 - 10 * y) * s - 2 + 2 * y) * Real.exp (-s)) := by
    simp only [y, s]; ring
  rw [hEq]
  exact mul_le_mul_of_nonneg_left (hprod1.trans hprod2) (by positivity)

private lemma gaussian_kernelK1_secondDeriv_abs_le {σ τ x : ℝ} (hσ : 0 < σ) (hτ0 : 4 / 5 ≤ τ)
    (hτ1 : τ ≤ 1) (hx : |x| ≤ (3 / 10 : ℝ) * σ) :
    |iteratedDeriv 2 (kernelK1 (gaussianKernel σ) τ) x| ≤
      σ⁻¹ ^ 2 * (3 / 5 : ℝ) * (6 * τ ^ 2 - 3) := by
  set y := τ ^ 2
  set s := (x / σ) ^ 2
  have hy0 : (16 / 25 : ℝ) ≤ y := by nlinarith
  have hy1 : y ≤ 1 := by nlinarith
  have hu1 : |x / σ| ≤ 3 / 10 := by
    rw [abs_div, abs_of_pos hσ, div_le_iff₀ hσ]; exact hx
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs1 : s ≤ 9 / 100 := by
    rw [show s = |x / σ| ^ 2 from (sq_abs _).symm]; nlinarith [abs_nonneg (x / σ)]
  have hR_pos : 0 ≤ 2 * y * s ^ 2 + (2 - 9 * y) * s + 6 * y - 3 := by nlinarith [sq_nonneg s]
  have hR_le : 2 * y * s ^ 2 + (2 - 9 * y) * s + 6 * y - 3 ≤ 6 * y - 3 := by
    have : s * (2 * y * s + 2 - 9 * y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 (by nlinarith)
    linarith
  have hexp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [iteratedDeriv_two_kernelK1_gaussianKernel hσ τ x]
  have hEq : σ⁻¹ ^ 2 * (-2 * (x / σ) * (2 * τ ^ 2 * (x / σ) ^ 4 + (2 - 9 * τ ^ 2) * (x / σ) ^ 2 +
      6 * τ ^ 2 - 3)) * Real.exp (-(x / σ) ^ 2) =
      -(σ⁻¹ ^ 2 * (2 * (x / σ) * (2 * y * s ^ 2 + (2 - 9 * y) * s + 6 * y - 3) *
        Real.exp (-s))) := by simp only [y, s]; ring
  rw [hEq, abs_neg, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (sq_nonneg _), abs_of_pos two_pos, abs_of_nonneg hR_pos,
    abs_of_pos (Real.exp_pos _)]
  have h1 : 2 * |x / σ| * (2 * y * s ^ 2 + (2 - 9 * y) * s + 6 * y - 3) * Real.exp (-s) ≤
      (3 / 5 : ℝ) * (6 * y - 3) := by
    have h2 : 2 * |x / σ| * (2 * y * s ^ 2 + (2 - 9 * y) * s + 6 * y - 3) ≤
        (3 / 5 : ℝ) * (6 * y - 3) := by
      have : 0 ≤ 6 * y - 3 := by linarith
      nlinarith [abs_nonneg (x / σ)]
    have h3 : 0 ≤ 2 * |x / σ| * (2 * y * s ^ 2 + (2 - 9 * y) * s + 6 * y - 3) := by positivity
    nlinarith
  nlinarith [sq_nonneg (σ⁻¹)]

/-- Near-origin curvature bound for `K_0 + 2 γ K_1` (`lem:gauss2`, steps 2–3) on `τ ∈ [4/5, 1]`. -/
theorem gaussian_kernelK0_K1_secondDeriv_le {σ τ γ x : ℝ} (hσ : 0 < σ) (hτ0 : 4 / 5 ≤ τ)
    (hτ1 : τ ≤ 1) (hγ : |γ| ≤ min (1 / 10 : ℝ) ((1 - τ ^ 2) / 2))
    (hx : |x| ≤ (3 / 10 : ℝ) * σ) :
    iteratedDeriv 2 (kernelK0 (gaussianKernel σ) τ) x +
      2 * γ * iteratedDeriv 2 (kernelK1 (gaussianKernel σ) τ) x ≤
      (1 / 10 : ℝ) * iteratedDeriv 2 (kernelK0 (gaussianKernel σ) τ) 0 := by
  have hK0 := gaussian_kernelK0_secondDeriv_le_zero_pt hσ hτ0 hτ1 hx
  have hK1 := gaussian_kernelK1_secondDeriv_abs_le hσ hτ0 hτ1 hx
  have hγ2 : |γ| ≤ (1 - τ ^ 2) / 2 := le_trans hγ (min_le_right _ _)
  have hterm : 2 * γ * iteratedDeriv 2 (kernelK1 (gaussianKernel σ) τ) x ≤
      2 * |γ| * (σ⁻¹ ^ 2 * (3 / 5 : ℝ) * (6 * τ ^ 2 - 3)) := by
    calc 2 * γ * iteratedDeriv 2 (kernelK1 (gaussianKernel σ) τ) x
        ≤ |2 * γ * iteratedDeriv 2 (kernelK1 (gaussianKernel σ) τ) x| := le_abs_self _
      _ = 2 * |γ| * |iteratedDeriv 2 (kernelK1 (gaussianKernel σ) τ) x| := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * |γ| * (σ⁻¹ ^ 2 * (3 / 5 : ℝ) * (6 * τ ^ 2 - 3)) := by gcongr
  rw [iteratedDeriv_two_kernelK0_gaussianKernel_zero hσ τ] at hK0 ⊢
  have hpoly : 2 * |γ| * ((3 / 5 : ℝ) * (6 * τ ^ 2 - 3)) ≤ (9 / 5 : ℝ) * (1 - τ ^ 2) := by
    have : 0 ≤ 2 * τ ^ 2 - 1 := by nlinarith
    have : 2 * τ ^ 2 - 1 ≤ 1 := by nlinarith
    have : 0 ≤ 1 - τ ^ 2 := by nlinarith
    nlinarith
  have hsc : 2 * |γ| * (σ⁻¹ ^ 2 * (3 / 5 : ℝ) * (6 * τ ^ 2 - 3)) ≤
      σ⁻¹ ^ 2 * ((9 / 5 : ℝ) * (1 - τ ^ 2)) := by
    have hEq : 2 * |γ| * (σ⁻¹ ^ 2 * (3 / 5 : ℝ) * (6 * τ ^ 2 - 3)) =
        σ⁻¹ ^ 2 * (2 * |γ| * ((3 / 5 : ℝ) * (6 * τ ^ 2 - 3))) := by ring
    rw [hEq]; exact mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)
  linarith

/-- Strict near-origin curvature bound for `K_0 + 2 γ K_1` on `τ ∈ [4/5, 1)`:
`K_0''(x) + 2 γ K_1''(x) < (1/10) K_0''(0) < 0`. -/
theorem gaussian_kernelK0_K1_secondDeriv_lt {σ τ γ x : ℝ} (hσ : 0 < σ) (hτ0 : 4 / 5 ≤ τ)
    (hτ1 : τ < 1) (hγ : |γ| ≤ min (1 / 10 : ℝ) ((1 - τ ^ 2) / 2))
    (hx : |x| ≤ (3 / 10 : ℝ) * σ) :
    iteratedDeriv 2 (kernelK0 (gaussianKernel σ) τ) x +
      2 * γ * iteratedDeriv 2 (kernelK1 (gaussianKernel σ) τ) x <
      (1 / 10 : ℝ) * iteratedDeriv 2 (kernelK0 (gaussianKernel σ) τ) 0 ∧
    (1 / 10 : ℝ) * iteratedDeriv 2 (kernelK0 (gaussianKernel σ) τ) 0 < 0 := by
  have hK0 := gaussian_kernelK0_secondDeriv_le_zero_pt hσ hτ0 hτ1.le hx
  have hK1 := gaussian_kernelK1_secondDeriv_abs_le hσ hτ0 hτ1.le hx
  have hγ2 : |γ| ≤ (1 - τ ^ 2) / 2 := le_trans hγ (min_le_right _ _)
  have hterm : 2 * γ * iteratedDeriv 2 (kernelK1 (gaussianKernel σ) τ) x ≤
      2 * |γ| * (σ⁻¹ ^ 2 * (3 / 5 : ℝ) * (6 * τ ^ 2 - 3)) := by
    calc 2 * γ * iteratedDeriv 2 (kernelK1 (gaussianKernel σ) τ) x
        ≤ |2 * γ * iteratedDeriv 2 (kernelK1 (gaussianKernel σ) τ) x| := le_abs_self _
      _ = 2 * |γ| * |iteratedDeriv 2 (kernelK1 (gaussianKernel σ) τ) x| := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * |γ| * (σ⁻¹ ^ 2 * (3 / 5 : ℝ) * (6 * τ ^ 2 - 3)) := by gcongr
  rw [iteratedDeriv_two_kernelK0_gaussianKernel_zero hσ τ] at hK0 ⊢
  have h1τ : 0 < 1 - τ ^ 2 := by nlinarith
  have hpoly : 2 * |γ| * ((3 / 5 : ℝ) * (6 * τ ^ 2 - 3)) < (9 / 5 : ℝ) * (1 - τ ^ 2) := by
    have : 0 < 2 * τ ^ 2 - 1 := by nlinarith
    have : 2 * τ ^ 2 - 1 < 1 := by nlinarith
    nlinarith
  have hsc : 2 * |γ| * (σ⁻¹ ^ 2 * (3 / 5 : ℝ) * (6 * τ ^ 2 - 3)) <
      σ⁻¹ ^ 2 * ((9 / 5 : ℝ) * (1 - τ ^ 2)) := by
    have hEq : 2 * |γ| * (σ⁻¹ ^ 2 * (3 / 5 : ℝ) * (6 * τ ^ 2 - 3)) =
        σ⁻¹ ^ 2 * (2 * |γ| * ((3 / 5 : ℝ) * (6 * τ ^ 2 - 3))) := by ring
    rw [hEq]; exact mul_lt_mul_of_pos_left hpoly (by positivity)
  exact ⟨by linarith, by nlinarith [sq_pos_of_pos (inv_pos.mpr hσ)]⟩

/-- Off-center bound for `K_2` (`lem:gauss2`, `sections/trans-inv-kernels.tex`: L435):
for `τ ∈ [4/5, 1]` and `|x| ≥ 0.3 σ`, `|K_2(x)| ≤ 0.8854`. -/
theorem gaussian_kernelK2_abs_le {σ τ x : ℝ} (hσ : 0 < σ) (hτ0 : 4 / 5 ≤ τ) (_hτ1 : τ ≤ 1)
    (hx : (3 / 10 : ℝ) * σ ≤ |x|) :
    |kernelK2 (gaussianKernel σ) τ x| ≤ 8854 / 10000 := by
  have hτ_pos : 0 < τ := by linarith
  set s := (x / σ) ^ 2
  have hs : (9 / 100 : ℝ) ≤ s := by
    have h1 : (3 / 10 : ℝ) ≤ |x / σ| := by
      rw [abs_div, abs_of_pos hσ, le_div_iff₀ hσ]; exact hx
    rw [show s = |x / σ| ^ 2 from (sq_abs _).symm]; nlinarith
  have hK2_nn : 0 ≤ kernelK2 (gaussianKernel σ) τ x := by
    rw [kernelK2_gaussianKernel hσ τ x]; positivity
  rw [abs_of_nonneg hK2_nn, kernelK2_gaussianKernel hσ τ x]
  have hpoly_le : τ⁻¹ ^ 2 * (τ ^ 2 * (s - 1) ^ 2 + s) ≤ s ^ 2 - 7 / 16 * s + 1 := by
    have hinv : τ⁻¹ ^ 2 ≤ 25 / 16 := by
      rw [inv_pow, inv_le_comm₀ (sq_pos_of_pos hτ_pos) (by norm_num)]
      nlinarith
    have hEq : τ⁻¹ ^ 2 * (τ ^ 2 * (s - 1) ^ 2 + s) = (s - 1) ^ 2 + τ⁻¹ ^ 2 * s := by
      field_simp [hτ_pos.ne']
    rw [hEq]; nlinarith
  have hK2_le : τ⁻¹ ^ 2 * (τ ^ 2 * (s - 1) ^ 2 + s) * Real.exp (-s) ≤
      (s ^ 2 - 7 / 16 * s + 1) * Real.exp (-s) :=
    mul_le_mul_of_nonneg_right hpoly_le (Real.exp_pos _).le
  refine hK2_le.trans ?_
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  have hexp := exp_ge_poly_three (show 0 ≤ s by linarith)
  set d := s - 9 / 100
  have hd : 0 ≤ d := by simp only [d]; linarith
  have hdiff : (8854 / 10000 : ℝ) * (1 + s + s ^ 2 / 2 + s ^ 3 / 6) - (s ^ 2 - 7 / 16 * s + 1) ≥
      0 := by
    have hiden : (8854 / 10000 : ℝ) * (1 + s + s ^ 2 / 2 + s ^ 3 / 6) - (s ^ 2 - 7 / 16 * s + 1) =
        544461 / 10000000000 +
          d * ((4427 / 30000 : ℝ) * (d - 1552371 / 885400) ^ 2 +
            1368019906849 / 1770800000000) := by
      simp only [d]; ring
    rw [hiden]
    have hq : 0 ≤ (4427 / 30000 : ℝ) * (d - 1552371 / 885400) ^ 2 +
        1368019906849 / 1770800000000 := by positivity
    nlinarith
  nlinarith

/-- Off-center bound for `K_0 + 2 γ K_1` (`lem:gauss2`, `sections/trans-inv-kernels.tex`: L432):
for `τ ∈ [4/5, 1]`, `|γ| ≤ min(1/10, (1 - τ²)/2)`, and `|x| ≥ 0.3 σ`,
`|K_0(x) + 2 γ K_1(x)| < 0.9962`. -/
theorem gaussian_kernelK0_K1_abs_lt {σ τ γ x : ℝ} (hσ : 0 < σ) (hτ0 : 4 / 5 ≤ τ) (hτ1 : τ ≤ 1)
    (hγ : |γ| ≤ min (1 / 10 : ℝ) ((1 - τ ^ 2) / 2)) (hx : (3 / 10 : ℝ) * σ ≤ |x|) :
    |kernelK0 (gaussianKernel σ) τ x + 2 * γ * kernelK1 (gaussianKernel σ) τ x| <
      9962 / 10000 := by
  set y := τ ^ 2
  set u := |x / σ|
  have hy0 : (16 / 25 : ℝ) ≤ y := by nlinarith
  have hy1 : y ≤ 1 := by nlinarith
  have hu0 : (3 / 10 : ℝ) ≤ u := by
    simp only [u]; rw [abs_div, abs_of_pos hσ, le_div_iff₀ hσ]; exact hx
  have hu_sq : (x / σ) ^ 2 = u ^ 2 := (sq_abs (x / σ)).symm
  have hK0_nn : 0 ≤ kernelK0 (gaussianKernel σ) τ x := by
    rw [kernelK0_gaussianKernel hσ τ x]; positivity
  have hK1_abs : |kernelK1 (gaussianKernel σ) τ x| =
      u * (y * u ^ 2 + 1 - y) * Real.exp (-u ^ 2) := by
    rw [kernelK1_gaussianKernel hσ τ x, hu_sq, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (show 0 ≤ y * u ^ 2 + 1 - y by nlinarith), abs_of_pos (Real.exp_pos _)]
  have htri : |kernelK0 (gaussianKernel σ) τ x + 2 * γ * kernelK1 (gaussianKernel σ) τ x| ≤
      ((y * u ^ 2 + 1) + 2 * |γ| * u * (y * u ^ 2 + 1 - y)) * Real.exp (-u ^ 2) := by
    calc |kernelK0 (gaussianKernel σ) τ x + 2 * γ * kernelK1 (gaussianKernel σ) τ x|
        ≤ |kernelK0 (gaussianKernel σ) τ x| + |2 * γ * kernelK1 (gaussianKernel σ) τ x| :=
          abs_add_le _ _
      _ = kernelK0 (gaussianKernel σ) τ x + 2 * |γ| * |kernelK1 (gaussianKernel σ) τ x| := by
          rw [abs_of_nonneg hK0_nn, abs_mul, abs_mul, abs_of_pos two_pos]
      _ = ((y * u ^ 2 + 1) + 2 * |γ| * u * (y * u ^ 2 + 1 - y)) * Real.exp (-u ^ 2) := by
          rw [kernelK0_gaussianKernel hσ τ x, hu_sq, hK1_abs]; ring
  refine lt_of_le_of_lt htri ?_
  have hinner_nn : 0 ≤ y * u ^ 2 + 1 - y := by nlinarith [sq_nonneg u]
  have hfactor_nn : 0 ≤ u * (y * u ^ 2 + 1 - y) := mul_nonneg (by linarith) hinner_nn
  rcases le_total u 1 with hu1 | hu1
  · have hpoly : (y * u ^ 2 + 1) + 2 * |γ| * u * (y * u ^ 2 + 1 - y) ≤ 1 + u ^ 2 := by
      rcases le_total y (4 / 5) with hy45 | hy45
      · have h2g : 2 * |γ| ≤ 1 / 5 := by linarith [le_trans hγ (min_le_left _ _)]
        have h1 : 2 * |γ| * u * (y * u ^ 2 + 1 - y) ≤ (1 / 5 : ℝ) * (u * (y * u ^ 2 + 1 - y)) := by
          nlinarith
        have h2 : 5 * (1 - y) * u - y * u ^ 2 - (1 - y) ≥ 0 := by
          have hiden : 5 * (1 - y) * u - y * u ^ 2 - (1 - y) =
              (4 / 5 - y) * (5 * u + u ^ 2 - 1) + (1 - u) * ((4 / 5 : ℝ) * (u + 1) - 1) := by ring
          rw [hiden]; nlinarith
        nlinarith
      · have h2g : 2 * |γ| ≤ 1 - y := by linarith [le_trans hγ (min_le_right _ _)]
        have h1 : 2 * |γ| * u * (y * u ^ 2 + 1 - y) ≤ (1 - y) * (u * (y * u ^ 2 + 1 - y)) := by
          nlinarith
        have h2 : y * u ^ 2 + 1 - y ≤ u := by
          have hiden : u - (y * u ^ 2 + 1 - y) = (1 - u) * (y * (u + 1) - 1) := by ring
          have hprod : 0 ≤ (1 - u) * (y * (u + 1) - 1) :=
            mul_nonneg (by linarith) (by nlinarith)
          linarith
        have h3 : (1 - y) * (u * (y * u ^ 2 + 1 - y)) ≤ (1 - y) * u ^ 2 := by
          have : u * (y * u ^ 2 + 1 - y) ≤ u * u := mul_le_mul_of_nonneg_left h2 (by linarith)
          nlinarith
        nlinarith
    have hstep1 : ((y * u ^ 2 + 1) + 2 * |γ| * u * (y * u ^ 2 + 1 - y)) * Real.exp (-u ^ 2) ≤
        (1 + u ^ 2) * Real.exp (-u ^ 2) :=
      mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    have hstep2 : (1 + u ^ 2) * Real.exp (-u ^ 2) ≤ (109 / 100 : ℝ) * Real.exp (-(9 / 100)) := by
      rw [Real.exp_neg, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _),
        show (109 / 100 : ℝ) * (Real.exp (9 / 100))⁻¹ * Real.exp (u ^ 2) =
          (109 / 100 : ℝ) * Real.exp (u ^ 2 - 9 / 100) by
            rw [Real.exp_sub, div_eq_mul_inv]; ring]
      have hexp := Real.add_one_le_exp (u ^ 2 - 9 / 100)
      nlinarith
    have hstep3 : (109 / 100 : ℝ) * Real.exp (-(9 / 100)) < 9962 / 10000 := by
      rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]
      have hexp := exp_ge_poly_three (show (0 : ℝ) ≤ 9 / 100 by norm_num)
      linarith
    exact lt_of_le_of_lt (hstep1.trans hstep2) hstep3
  · set s := u ^ 2
    have hs1 : 1 ≤ s := by nlinarith
    have h2g : 2 * |γ| ≤ 1 / 5 := by linarith [le_trans hγ (min_le_left _ _)]
    have h2u : 2 * u ≤ 1 + s := by nlinarith [sq_nonneg (u - 1)]
    have hpoly : (y * u ^ 2 + 1) + 2 * |γ| * u * (y * u ^ 2 + 1 - y) ≤
        259 / 250 + 284 / 250 * s + 1 / 10 * s ^ 2 := by
      have h1 : y * u ^ 2 + 1 - y ≤ s + 9 / 25 := by nlinarith
      have h3 : 2 * |γ| * u * (y * u ^ 2 + 1 - y) ≤ (1 / 5 : ℝ) * u * (s + 9 / 25) := by
        calc 2 * |γ| * u * (y * u ^ 2 + 1 - y)
            = (2 * |γ|) * (u * (y * u ^ 2 + 1 - y)) := by ring
          _ ≤ (1 / 5 : ℝ) * (u * (y * u ^ 2 + 1 - y)) :=
              mul_le_mul_of_nonneg_right h2g hfactor_nn
          _ ≤ (1 / 5 : ℝ) * (u * (s + 9 / 25)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by linarith)) (by norm_num)
          _ = (1 / 5 : ℝ) * u * (s + 9 / 25) := by ring
      have h4 : (1 / 5 : ℝ) * u * (s + 9 / 25) ≤ (1 / 10 : ℝ) * (1 + s) * (s + 9 / 25) := by
        have hpos : (0 : ℝ) ≤ s + 9 / 25 := by linarith
        have hmul := mul_le_mul_of_nonneg_right h2u hpos
        linarith
      have h5 : y * u ^ 2 ≤ s := by
        have : y * s ≤ 1 * s := mul_le_mul_of_nonneg_right hy1 (by linarith)
        simpa [s] using this
      have h6 : (1 / 10 : ℝ) * (1 + s) * (s + 9 / 25) =
          9 / 250 + 34 / 250 * s + 1 / 10 * s ^ 2 := by ring
      linarith
    have hstep1 : ((y * u ^ 2 + 1) + 2 * |γ| * u * (y * u ^ 2 + 1 - y)) * Real.exp (-u ^ 2) ≤
        (259 / 250 + 284 / 250 * s + 1 / 10 * s ^ 2) * Real.exp (-s) :=
      mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    refine lt_of_le_of_lt hstep1 ?_
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]
    have hexp := exp_ge_poly_three (show 0 ≤ s by linarith)
    set d := s - 1
    have hd : 0 ≤ d := by simp only [d]; linarith
    have hstrict : (259 / 250 + 284 / 250 * s + 1 / 10 * s ^ 2) <
        (9962 / 10000 : ℝ) * (1 + s + s ^ 2 / 2 + s ^ 3 / 6) := by
      have hiden : (9962 / 10000 : ℝ) * (1 + s + s ^ 2 / 2 + s ^ 3 / 6) -
          (259 / 250 + 284 / 250 * s + 1 / 10 * s ^ 2) =
          11536 / 30000 + 2309 / 2000 * d + 4481 / 5000 * d ^ 2 + 4981 / 30000 * d ^ 3 := by
        simp only [d]; ring
      have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
      have hd3 : 0 ≤ d ^ 3 := pow_nonneg hd 3
      linarith
    linarith [mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 9962 / 10000)]

/-- Near-origin curvature bound for the Gaussian single-spike approximant `G_i` on `τ ∈ [4/5, 1]`.
At the endpoint `τ = 1` with `sb = 0`, equality `G_i''(0) = 0` holds. -/
theorem gaussian_approxCertFn_secondDeriv_le {σ τ sa sb x : ℝ} (hσ : 0 < σ) (hτ0 : 4 / 5 ≤ τ)
    (hτ1 : τ ≤ 1) (hsa : sa ≠ 0)
    (hγ : |sb / (sa * τ)| ≤ min (1 / 10 : ℝ) ((1 - τ ^ 2) / 2))
    (hx : |x| ≤ (3 / 10 : ℝ) * σ) :
    iteratedDeriv 2 (approxCertFn (gaussianKernel σ) τ sa sb) x ≤
      (1 / 10 : ℝ) * iteratedDeriv 2 (approxCertFn (gaussianKernel σ) τ sa sb) 0 := by
  set γ := -(sb / (sa * τ))
  have hγ' : |γ| ≤ min (1 / 10 : ℝ) ((1 - τ ^ 2) / 2) := by rwa [abs_neg]
  have hK01 := gaussian_kernelK0_K1_secondDeriv_le hσ hτ0 hτ1 hγ' hx
  have hK2 := (gaussian_kernelK2_secondDeriv_lt hσ hτ0 hτ1 hx).1.le
  rw [iteratedDeriv_two_approxCertFn_gaussianKernel hσ τ sa sb x,
    iteratedDeriv_two_approxCertFn_gaussianKernel hσ τ sa sb 0,
    iteratedDeriv_two_kernelK1_gaussianKernel_zero hσ τ, mul_zero, sub_zero]
  have hEq : sa ^ 2 * iteratedDeriv 2 (kernelK0 (gaussianKernel σ) τ) x +
      sb ^ 2 * iteratedDeriv 2 (kernelK2 (gaussianKernel σ) τ) x -
      2 * sa * sb * τ⁻¹ * iteratedDeriv 2 (kernelK1 (gaussianKernel σ) τ) x =
      sa ^ 2 * (iteratedDeriv 2 (kernelK0 (gaussianKernel σ) τ) x +
        2 * γ * iteratedDeriv 2 (kernelK1 (gaussianKernel σ) τ) x) +
      sb ^ 2 * iteratedDeriv 2 (kernelK2 (gaussianKernel σ) τ) x := by
    simp only [γ]; field_simp [hsa, (show (0 : ℝ) < τ by linarith).ne']; ring
  rw [hEq]
  nlinarith [sq_nonneg sa, sq_nonneg sb]

/-- Strict near-origin curvature bound for the Gaussian single-spike approximant `G_i` on
`τ ∈ [4/5, 1)` (`lem:gauss2`, `sections/trans-inv-kernels.tex`: L340):
`G_i''(x) < (1/10) G_i''(0) < 0` for all `|x| ≤ 0.3 σ`. -/
theorem gaussian_approxCertFn_secondDeriv_lt {σ τ sa sb x : ℝ} (hσ : 0 < σ) (hτ0 : 4 / 5 ≤ τ)
    (hτ1 : τ < 1) (hsa : sa ≠ 0)
    (hγ : |sb / (sa * τ)| ≤ min (1 / 10 : ℝ) ((1 - τ ^ 2) / 2))
    (hx : |x| ≤ (3 / 10 : ℝ) * σ) :
    iteratedDeriv 2 (approxCertFn (gaussianKernel σ) τ sa sb) x <
      (1 / 10 : ℝ) * iteratedDeriv 2 (approxCertFn (gaussianKernel σ) τ sa sb) 0 ∧
    (1 / 10 : ℝ) * iteratedDeriv 2 (approxCertFn (gaussianKernel σ) τ sa sb) 0 < 0 := by
  set γ := -(sb / (sa * τ))
  have hγ' : |γ| ≤ min (1 / 10 : ℝ) ((1 - τ ^ 2) / 2) := by rwa [abs_neg]
  obtain ⟨hK01, hK0_neg⟩ := gaussian_kernelK0_K1_secondDeriv_lt hσ hτ0 hτ1 hγ' hx
  obtain ⟨hK2, hK2_neg⟩ := gaussian_kernelK2_secondDeriv_lt hσ hτ0 hτ1.le hx
  rw [iteratedDeriv_two_approxCertFn_gaussianKernel hσ τ sa sb x,
    iteratedDeriv_two_approxCertFn_gaussianKernel hσ τ sa sb 0,
    iteratedDeriv_two_kernelK1_gaussianKernel_zero hσ τ, mul_zero, sub_zero]
  have hEq : sa ^ 2 * iteratedDeriv 2 (kernelK0 (gaussianKernel σ) τ) x +
      sb ^ 2 * iteratedDeriv 2 (kernelK2 (gaussianKernel σ) τ) x -
      2 * sa * sb * τ⁻¹ * iteratedDeriv 2 (kernelK1 (gaussianKernel σ) τ) x =
      sa ^ 2 * (iteratedDeriv 2 (kernelK0 (gaussianKernel σ) τ) x +
        2 * γ * iteratedDeriv 2 (kernelK1 (gaussianKernel σ) τ) x) +
      sb ^ 2 * iteratedDeriv 2 (kernelK2 (gaussianKernel σ) τ) x := by
    simp only [γ]; field_simp [hsa, (show (0 : ℝ) < τ by linarith).ne']; ring
  rw [hEq]
  have hsa2 : 0 < sa ^ 2 := sq_pos_of_ne_zero hsa
  have hsb2 : 0 ≤ sb ^ 2 := sq_nonneg sb
  exact ⟨by nlinarith, by nlinarith⟩

/-- Off-center bound for the Gaussian single-spike approximant `G_i` (`lem:gauss2`,
`sections/trans-inv-kernels.tex`: L344): for `τ ∈ [4/5, 1]`, `sa² + sb² = 1`, `sa ≠ 0`,
`|sb / (sa τ)| ≤ min(1/10, (1 - τ²)/2)`, and `|x| ≥ 0.3 σ`, `|G_i(x)| < 0.9962`. -/
theorem gaussian_approxCertFn_abs_lt {σ τ sa sb x : ℝ} (hσ : 0 < σ) (hτ0 : 4 / 5 ≤ τ)
    (hτ1 : τ ≤ 1) (hunit : sa ^ 2 + sb ^ 2 = 1) (hsa : sa ≠ 0)
    (hγ : |sb / (sa * τ)| ≤ min (1 / 10 : ℝ) ((1 - τ ^ 2) / 2))
    (hx : (3 / 10 : ℝ) * σ ≤ |x|) :
    |approxCertFn (gaussianKernel σ) τ sa sb x| < 9962 / 10000 := by
  set γ := -(sb / (sa * τ))
  have hγ' : |γ| ≤ min (1 / 10 : ℝ) ((1 - τ ^ 2) / 2) := by rwa [abs_neg]
  have hK01 := gaussian_kernelK0_K1_abs_lt hσ hτ0 hτ1 hγ' hx
  have hK2 := gaussian_kernelK2_abs_le hσ hτ0 hτ1 hx
  rw [approxCertFn_gaussianKernel_eq hσ τ sa sb x]
  have hEq : sa ^ 2 * kernelK0 (gaussianKernel σ) τ x +
      sb ^ 2 * kernelK2 (gaussianKernel σ) τ x -
      2 * sa * sb * τ⁻¹ * kernelK1 (gaussianKernel σ) τ x =
      sa ^ 2 * (kernelK0 (gaussianKernel σ) τ x + 2 * γ * kernelK1 (gaussianKernel σ) τ x) +
      sb ^ 2 * kernelK2 (gaussianKernel σ) τ x := by
    simp only [γ]; field_simp [hsa, (show (0 : ℝ) < τ by linarith).ne']; ring
  rw [hEq]
  have htri : |sa ^ 2 * (kernelK0 (gaussianKernel σ) τ x +
      2 * γ * kernelK1 (gaussianKernel σ) τ x) +
      sb ^ 2 * kernelK2 (gaussianKernel σ) τ x| ≤
      sa ^ 2 * |kernelK0 (gaussianKernel σ) τ x + 2 * γ * kernelK1 (gaussianKernel σ) τ x| +
      sb ^ 2 * |kernelK2 (gaussianKernel σ) τ x| := by
    calc |sa ^ 2 * (kernelK0 (gaussianKernel σ) τ x + 2 * γ * kernelK1 (gaussianKernel σ) τ x) +
          sb ^ 2 * kernelK2 (gaussianKernel σ) τ x|
        ≤ |sa ^ 2 * (kernelK0 (gaussianKernel σ) τ x + 2 * γ * kernelK1 (gaussianKernel σ) τ x)| +
          |sb ^ 2 * kernelK2 (gaussianKernel σ) τ x| := abs_add_le _ _
      _ = sa ^ 2 * |kernelK0 (gaussianKernel σ) τ x + 2 * γ * kernelK1 (gaussianKernel σ) τ x| +
          sb ^ 2 * |kernelK2 (gaussianKernel σ) τ x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg sa), abs_of_nonneg (sq_nonneg sb)]
  have hsa2 : 0 < sa ^ 2 := sq_pos_of_ne_zero hsa
  have hsb2 : 0 ≤ sb ^ 2 := sq_nonneg sb
  nlinarith

/-- Packaged Lemma 8 (`lem:gauss2`, `arXiv:2311.09928`) for `τ ∈ [4/5, 1)`: given a spike
amplitude `a ≠ 0` and shift `t` satisfying `|t| √|κ''(0)| ≤ τ² min(1/10, (1 - τ²)/2)` with
`b = √|κ''(0)| a t / τ` and unit signs `(sa, sb) = (a, b) / √(a² + b²)`, both the component
bounds on `K_0, K_1, K_2` and the strict curvature and off-center bounds on `G_i` hold with
radius `r = 0.3 σ`. -/
theorem gaussian_lemma8 {σ τ a b t sa sb : ℝ} (hσ : 0 < σ) (hτ0 : 4 / 5 ≤ τ) (hτ1 : τ < 1)
    (ha : a ≠ 0) (hb : b = Real.sqrt |iteratedDeriv 2 (gaussianKernel σ) 0| * a * t / τ)
    (hsa : sa = a / Real.sqrt (a ^ 2 + b ^ 2)) (hsb : sb = b / Real.sqrt (a ^ 2 + b ^ 2))
    (ht : |t| * Real.sqrt |iteratedDeriv 2 (gaussianKernel σ) 0| ≤
      τ ^ 2 * min (1 / 10 : ℝ) ((1 - τ ^ 2) / 2)) :
    (∀ x, |x| ≤ (3 / 10 : ℝ) * σ →
      iteratedDeriv 2 (kernelK2 (gaussianKernel σ) τ) x ≤
        (1 / 10 : ℝ) * iteratedDeriv 2 (kernelK2 (gaussianKernel σ) τ) 0 ∧
      iteratedDeriv 2 (kernelK0 (gaussianKernel σ) τ) x +
        2 * (sb / (sa * τ)) * iteratedDeriv 2 (kernelK1 (gaussianKernel σ) τ) x ≤
        (1 / 10 : ℝ) * iteratedDeriv 2 (kernelK0 (gaussianKernel σ) τ) 0 ∧
      iteratedDeriv 2 (approxCertFn (gaussianKernel σ) τ sa sb) x <
        (1 / 10 : ℝ) * iteratedDeriv 2 (approxCertFn (gaussianKernel σ) τ sa sb) 0 ∧
      (1 / 10 : ℝ) * iteratedDeriv 2 (approxCertFn (gaussianKernel σ) τ sa sb) 0 < 0) ∧
    (∀ x, (3 / 10 : ℝ) * σ ≤ |x| →
      max |kernelK0 (gaussianKernel σ) τ x + 2 * (sb / (sa * τ)) * kernelK1 (gaussianKernel σ) τ x|
        |kernelK2 (gaussianKernel σ) τ x| ≤ 9962 / 10000 ∧
      |approxCertFn (gaussianKernel σ) τ sa sb x| < 9962 / 10000) := by
  obtain ⟨hsa_ne, hunit, hγ⟩ := shift_bound_imp_gamma_bound (by linarith) ha hb hsa hsb ht
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hK2 := (gaussian_kernelK2_secondDeriv_lt hσ hτ0 hτ1.le hx).1.le
    have hK01 := gaussian_kernelK0_K1_secondDeriv_le hσ hτ0 hτ1.le hγ hx
    obtain ⟨hG1, hG2⟩ := gaussian_approxCertFn_secondDeriv_lt hσ hτ0 hτ1 hsa_ne hγ hx
    exact ⟨hK2, hK01, hG1, hG2⟩
  · have hK01 := (gaussian_kernelK0_K1_abs_lt hσ hτ0 hτ1.le hγ hx).le
    have hK2 : |kernelK2 (gaussianKernel σ) τ x| ≤ 9962 / 10000 :=
      (gaussian_kernelK2_abs_le hσ hτ0 hτ1.le hx).trans (by norm_num)
    exact ⟨max_le hK01 hK2, gaussian_approxCertFn_abs_lt hσ hτ0 hτ1.le hunit hsa_ne hγ hx⟩

/-- Endpoint boundary witness for `lem:gauss2`: at `τ = 1`, `t = 0` (`sa = 1`, `sb = 0`), the
second derivative at the origin vanishes (`G_i''(0) = 0`), so the strict inequality
`G_i''(x) < (1/10) G_i''(0) < 0` requires `τ < 1`. -/
theorem gaussian_approxCertFn_secondDeriv_zero_at_tau_one {σ : ℝ} (hσ : 0 < σ) :
    iteratedDeriv 2 (approxCertFn (gaussianKernel σ) 1 1 0) 0 = 0 := by
  rw [iteratedDeriv_two_approxCertFn_gaussianKernel hσ 1 1 0 0,
    iteratedDeriv_two_kernelK0_gaussianKernel_zero hσ 1]
  ring

end GaussianCertificateLemma

end

end Papers.arxiv_2311_09928
