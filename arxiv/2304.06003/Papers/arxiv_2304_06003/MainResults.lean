module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Blahota, "Approximation by a special
   de la Vallée Poussin type matrix transform mean of Walsh-Fourier series", arXiv:2304.06003
   (v1), https://arxiv.org/abs/2304.06003v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06003.Auxiliary

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Rate of Approximation by Matrix Transform de la Vallée Poussin Means (`arXiv:2304.06003v1`)

This module formalizes Section 5 ("The rate of the approximation") of István Blahota,
*"Approximation by a special de la Vallée Poussin type matrix transform mean of Walsh-Fourier
series"* (`arXiv:2304.06003v1`), proving the norm approximation bounds in terms of the $L_p$
modulus of continuity $\omega_p(f, 2^{-n})$ for both non-decreasing and non-increasing weight
sequences (Theorem 1 and Remark 2) and deducing the $O(2^{-n\alpha})$ approximation rate on
Walsh–Lipschitz classes $\mathrm{Lip}(\alpha, p, G)$ (Corollary 1).

## Main declarations

* `lpNorm_integral_decompKernel1_sub_le`, `lpNorm_integral_decompKernel2_sub_le`,
  `lpNorm_integral_decompKernel3_sub_le`: $L_p(G)$ ($1 \le p \le \infty$) norm bounds for the
  three integral pieces $I_{1,n}$, $I_{2,n}$, $I_{3,n}$ arising from Lemma 6.
* `norm_matrixValleePoussinMean_sub_le_of_monotoneOn`: Theorem 1(a), the $O(\omega_p(f, 2^{-n}))$
  norm approximation bound when the row weights $\{t_{k, 2^{n+1}-1} : 2^n \le k \le 2^{n+1}-1\}$
  are non-decreasing and $t_{2^{n+1}-1, 2^{n+1}-1} = O(1 / (2^{n+1} - 1))$.
* `norm_matrixValleePoussinMean_sub_le_forty_seven_div_thirty`: Theorem 1(b) and Remark 2, the
  explicit bound $\|\sigma_{2^n, 2^{n+1}-1}^T(f) - f\|_p \le \frac{47}{30}\,\omega_p(f, 2^{-n})$
  when the row weights are non-increasing.
* `norm_matrixValleePoussinMean_sub_le`: Theorem 1, the unified disjunction
  covering both case (a) and case (b).
* `isBigO_norm_matrixValleePoussinMean_sub_of_inWalshLipschitz`,
  `isBigO_norm_matrixValleePoussinMean_sub_of_inWalshLipschitz_inv_pow`: Corollary 1,
  the asymptotic rate $\|\sigma_{2^n, 2^{n+1}-1}^T(f) - f\|_p = O(2^{-n\alpha})$ for
  $f \in \mathrm{Lip}(\alpha, p, G)$.
* `dyadicRademacherSeries`, `dyadicRampMatrix`, `dyadicBlockAvgMatrix`,
  `witness_thm_main_case_a`, `witness_thm_main_case_b`, `witness_corollary_lipschitz`:
  non-degenerate joint-hypothesis witnesses for Theorem 1(a), Theorem 1(b), and Corollary 1.

## Source correspondence

* `B_dLVP2n_2023.06.13_arxiv.tex` (`arXiv:2304.06003v1`), Section 5:
  Theorem 1 (`\label{thm-main}`, equations `\eqref{c1}` and `\eqref{c2}`), Remark 1,
  Corollary 1, and Remark 2.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2304_06003

/-! ### 1. Dyadic Neighborhood Distance and Piece-by-Piece Norm Estimates -/

private noncomputable def allOnesTail (n : ℕ) : CantorDyadicGroup :=
  CantorDyadicGroup.ofSeq (fun i ↦ if i < n then 0 else 1)

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 :=
  match a with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl
  | ⟨n + 2, h⟩ => by change n + 2 < 2 at h; omega

private theorem dist_lt_two_inv_pow_of_mem_dyadicSubgroup_ne {n : ℕ}
    {u : CantorDyadicGroup} (hu : u ∈ CantorDyadicGroup.dyadicSubgroup n)
    (hne : u ≠ allOnesTail n) :
    dist u 0 < (2 : ℝ)⁻¹ ^ n := by
  have hex : ∃ k : ℕ, u k ≠ allOnesTail n k := by
    by_contra hall
    push Not at hall
    exact hne (CantorDyadicGroup.ext hall)
  obtain ⟨k, hk⟩ := hex
  have hnk : n ≤ k := by
    by_contra hlt
    push Not at hlt
    have hu0 : u k = 0 := CantorDyadicGroup.mem_dyadicSubgroup_iff.mp hu k hlt
    have ha0 : allOnesTail n k = 0 := by simp [allOnesTail, CantorDyadicGroup.ofSeq_apply, hlt]
    exact hk (hu0.trans ha0.symm)
  have huk0 : u k = 0 := by
    have ha1 : allOnesTail n k = 1 := by
      simp [allOnesTail, CantorDyadicGroup.ofSeq_apply, not_lt.mpr hnk]
    rcases zmod2_eq_zero_or_one (u k) with h0 | h1
    · exact h0
    · exact absurd (h1.trans ha1.symm) hk
  let f : ℕ → ℝ := fun i ↦
    (2 : ℝ)⁻¹ ^ (i + 1) * |((u i).val : ℝ) - (((0 : CantorDyadicGroup) i).val : ℝ)|
  let g : ℕ → ℝ := fun i ↦
    if i < n then 0 else if i = k then 0 else (2 : ℝ)⁻¹ ^ (i + 1)
  have hf_sum : Summable f := CantorDyadicGroup.summable_pontryaginDist_term u 0
  have hpow_sum : Summable (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1)) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
      (add_left_injective 1)
  have hg_sum : Summable g :=
    Summable.of_nonneg_of_le
      (fun i ↦ by
        dsimp only [g]
        split_ifs
        · exact le_rfl
        · exact le_rfl
        · positivity)
      (fun i ↦ by
        dsimp only [g]
        split_ifs
        · positivity
        · positivity
        · exact le_rfl)
      hpow_sum
  have hfg : ∀ i, f i ≤ g i := by
    intro i
    dsimp only [f, g]
    split_ifs with hin hik
    · have hui : u i = 0 := CantorDyadicGroup.mem_dyadicSubgroup_iff.mp hu i hin
      simp [hui]
    · subst hik
      simp [huk0]
    · have hv0 : (0 : ZMod 2).val = 0 := rfl
      have hv1 : (1 : ZMod 2).val = 1 := rfl
      have hle1 : |((u i).val : ℝ) - (((0 : CantorDyadicGroup) i).val : ℝ)| ≤ 1 := by
        rcases zmod2_eq_zero_or_one (u i) with h0 | h1
        · simp [h0, hv0]
        · simp [h1, hv0, hv1]
      exact mul_le_of_le_one_right (by positivity) hle1
  have htsum_g : (∑' i : ℕ, g i) = (2 : ℝ)⁻¹ ^ n - (2 : ℝ)⁻¹ ^ (k + 1) := by
    let h : ℕ → ℝ := fun i ↦ if i < n then 0 else (2 : ℝ)⁻¹ ^ (i + 1)
    have hh_sum : Summable h :=
      Summable.of_nonneg_of_le
        (fun i ↦ by
          dsimp only [h]
          split_ifs
          · exact le_rfl
          · positivity)
        (fun i ↦ by
          dsimp only [h]
          split_ifs
          · positivity
          · exact le_rfl)
        hpow_sum
    have hsplit : ∀ i : ℕ, h i = g i + if i = k then (2 : ℝ)⁻¹ ^ (k + 1) else 0 := by
      intro i
      dsimp only [h, g]
      by_cases hin : i < n
      · have hik : i ≠ k := by omega
        simp [hin, hik]
      · by_cases hik : i = k
        · subst hik
          simp [hin]
        · simp [hin, hik]
    have htsum_h : (∑' i : ℕ, h i) = (2 : ℝ)⁻¹ ^ n := by
      rw [← hh_sum.sum_add_tsum_nat_add n]
      have h0 : ∑ i ∈ Finset.range n, h i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [h, Finset.mem_range.mp hi]
      have htail : (fun j : ℕ ↦ h (j + n)) = fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ (j + 1) := by
        funext j
        have hnot : ¬ j + n < n := by omega
        simp only [h, hnot, ↓reduceIte]
        ring
      have htsum1 : (∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1)) = 1 := by
        have h1 : (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 1)) = fun j : ℕ ↦ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ j :=
          funext fun _ ↦ by ring
        rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
        norm_num
      rw [h0, zero_add, htail, tsum_mul_left, htsum1, mul_one]
    have hpt_sum : Summable (fun i : ℕ ↦ if i = k then (2 : ℝ)⁻¹ ^ (k + 1) else (0 : ℝ)) :=
      summable_of_ne_finset_zero (s := {k}) fun i hi ↦ ite_eq_right fun h ↦
        absurd h (by simpa using hi)
    have htsum_pt : (∑' i : ℕ, if i = k then (2 : ℝ)⁻¹ ^ (k + 1) else (0 : ℝ)) =
        (2 : ℝ)⁻¹ ^ (k + 1) := tsum_ite_eq k (fun _ ↦ (2 : ℝ)⁻¹ ^ (k + 1))
    have hsum_eq : (∑' i : ℕ, h i) = (∑' i : ℕ, g i) + (2 : ℝ)⁻¹ ^ (k + 1) := by
      simp_rw [hsplit]
      rw [hg_sum.tsum_add hpt_sum, htsum_pt]
    linarith
  rw [CantorDyadicGroup.dist_eq]
  have hle : (∑' i : ℕ, f i) ≤ ∑' i : ℕ, g i := hf_sum.tsum_le_tsum hfg hg_sum
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
  change (∑' i : ℕ, f i) < (2 : ℝ)⁻¹ ^ n
  linarith

private theorem sum_range_two_pow_eq_sum_Icc (T : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (2 ^ n), T (2 ^ n + k) (2 ^ (n + 1) - 1)) =
      ∑ l ∈ Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1), T l (2 ^ (n + 1) - 1) := by
  have hIcc : Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1) =
      (Finset.range (2 ^ n)).image (fun k ↦ 2 ^ n + k) := by
    ext l
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    have h2n1 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    constructor
    · rintro ⟨hlo, hhi⟩
      exact ⟨l - 2 ^ n, by omega, Nat.add_sub_of_le hlo⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [hIcc, Finset.sum_image (fun a _ b _ hab ↦ Nat.add_left_cancel hab)]

/-- Norm estimate for the first decomposition piece `I_{1, n}` (Section 5 of `arXiv:2304.06003v1`):
under the row-sum condition `\sum_{k=2^n}^{2^{n+1}-1} t_{k, 2^{n+1}-1} = 1`,
`I_{1, n} ≤ \omega_p(f, 2^{-n})` for all `1 ≤ p ≤ ∞`. -/
theorem lpNorm_integral_decompKernel1_sub_le (T : ℕ → ℕ → ℝ) (n : ℕ)
    (hsum : ∑ k ∈ Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1), T k (2 ^ (n + 1) - 1) = 1)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : CantorDyadicGroup → ℂ} (hf : IsLpFunc p f) :
    lpNorm p (fun x ↦ ∫ u, (decompKernel1 T n u : ℂ) * (f (x + u) - f x)
      ∂CantorDyadicGroup.haar) ≤
      modulusOfContinuity p f ((2 : ℝ)⁻¹ ^ n) := by
  have hk1_eq : decompKernel1 T n = CantorDyadicGroup.dirichletKernel (2 ^ n) := by
    funext u
    rw [decompKernel1_def, sum_range_two_pow_eq_sum_Icc, hsum, one_mul]
  refine (lpNorm_integral_kernel_mul_sub_le (isCosetConst_decompKernel1 T n) hp hf).trans ?_
  rw [hk1_eq]
  have hint_lhs : Integrable
      (fun u ↦ |CantorDyadicGroup.dirichletKernel (2 ^ n) u| *
        lpNorm p (fun x ↦ f (x + u) - f x)) CantorDyadicGroup.haar := by
    have hd_cont : Continuous (fun u ↦ |CantorDyadicGroup.dirichletKernel (2 ^ n) u|) :=
      continuous_abs.comp (CantorDyadicGroup.continuous_dirichletKernel (2 ^ n))
    have hΔ_cont : Continuous (fun u ↦ lpNorm p (fun x ↦ f (x + u) - f x)) := by
      have h := continuous_lpNorm_comp_add_right_sub hp hf continuous_id
        (continuous_const (y := (0 : CantorDyadicGroup)))
      simpa only [id_eq, add_zero] using h
    exact (hd_cont.mul hΔ_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable
      (fun u ↦ |CantorDyadicGroup.dirichletKernel (2 ^ n) u| *
        modulusOfContinuity p f ((2 : ℝ)⁻¹ ^ n)) CantorDyadicGroup.haar :=
    (CantorDyadicGroup.integrable_dirichletKernel (2 ^ n)).abs.mul_const _
  have hae : (fun u ↦ |CantorDyadicGroup.dirichletKernel (2 ^ n) u| *
        lpNorm p (fun x ↦ f (x + u) - f x)) ≤ᵐ[CantorDyadicGroup.haar]
      fun u ↦ |CantorDyadicGroup.dirichletKernel (2 ^ n) u| *
        modulusOfContinuity p f ((2 : ℝ)⁻¹ ^ n) := by
    have hne_ae : ∀ᵐ u ∂CantorDyadicGroup.haar, u ≠ allOnesTail n := by
      rw [ae_iff]
      simp [measure_singleton]
    filter_upwards [hne_ae] with u hu_ne
    by_cases hu_mem : u ∈ CantorDyadicGroup.dyadicSubgroup n
    · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact lpNorm_translate_sub_le_modulusOfContinuity hf
        (dist_lt_two_inv_pow_of_mem_dyadicSubgroup_ne hu_mem hu_ne)
    · simp [CantorDyadicGroup.dirichletKernel_two_pow, hu_mem]
  have hnonneg : ∀ u, 0 ≤ CantorDyadicGroup.dirichletKernel (2 ^ n) u := by
    intro u
    rw [CantorDyadicGroup.dirichletKernel_two_pow]
    split_ifs <;> positivity
  have habs_int :
      (∫ u, |CantorDyadicGroup.dirichletKernel (2 ^ n) u| ∂CantorDyadicGroup.haar) = 1 := by
    have habs_eq : (fun u ↦ |CantorDyadicGroup.dirichletKernel (2 ^ n) u|) =
        CantorDyadicGroup.dirichletKernel (2 ^ n) := funext fun u ↦ abs_of_nonneg (hnonneg u)
    have hne0 : (2 : ℕ) ^ n ≠ 0 := by positivity
    rw [habs_eq, CantorDyadicGroup.integral_dirichletKernel, ite_eq_right_iff]
    exact fun h ↦ absurd h hne0
  calc
    ∫ u, |CantorDyadicGroup.dirichletKernel (2 ^ n) u| * lpNorm p (fun x ↦ f (x + u) - f x)
        ∂CantorDyadicGroup.haar
      ≤ ∫ u, |CantorDyadicGroup.dirichletKernel (2 ^ n) u| *
          modulusOfContinuity p f ((2 : ℝ)⁻¹ ^ n) ∂CantorDyadicGroup.haar :=
        integral_mono_ae hint_lhs hint_rhs hae
    _ = (∫ u, |CantorDyadicGroup.dirichletKernel (2 ^ n) u| ∂CantorDyadicGroup.haar) *
          modulusOfContinuity p f ((2 : ℝ)⁻¹ ^ n) := integral_mul_const _ _
    _ = modulusOfContinuity p f ((2 : ℝ)⁻¹ ^ n) := by rw [habs_int, one_mul]

private theorem isWalshPolynomial_fejerKernel {k n : ℕ} (hk : k ≤ 2 ^ n) :
    IsWalshPolynomial (2 ^ n) (fun x ↦ (CantorDyadicGroup.fejerKernel k x : ℂ)) :=
  isWalshPolynomial_of_real_cosetConst (CantorDyadicGroup.isCosetConst_fejerKernel hk)

private theorem isWalshPolynomial_finset_sum_real {ι : Type*} (s : Finset ι) (m : ℕ)
    {g : ι → CantorDyadicGroup → ℝ}
    (hg : ∀ i ∈ s, IsWalshPolynomial m (fun x ↦ (g i x : ℂ))) :
    IsWalshPolynomial m (fun x ↦ ((∑ i ∈ s, g i x : ℝ) : ℂ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [isWalshPolynomial_def]
    refine ⟨fun _ ↦ 0, fun x ↦ ?_⟩
    simp
  | @insert a s ha ih =>
    obtain ⟨c₁, hc₁⟩ := (isWalshPolynomial_def _ _).mp (hg a (Finset.mem_insert_self a s))
    obtain ⟨c₂, hc₂⟩ := (isWalshPolynomial_def _ _).mp
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    rw [isWalshPolynomial_def]
    refine ⟨fun k ↦ c₁ k + c₂ k, fun x ↦ ?_⟩
    simp only [Finset.sum_insert ha, Complex.ofReal_add, hc₁ x, hc₂ x, add_mul,
      Finset.sum_add_distrib]

/-- Norm estimate for the second decomposition piece `I_{2, n}` via Lemmas 4 and 5:
`I_{2, n} ≤ (17 / 30) * (\sum_{k=1}^{2^n-2} |\Delta t_{2^n+k, 2^{n+1}-1}| * k) *`
`\omega_p(f, 2^{-n})`. -/
theorem lpNorm_integral_decompKernel2_sub_le (T : ℕ → ℕ → ℝ) (n : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : CantorDyadicGroup → ℂ} (hf : IsLpFunc p f) :
    lpNorm p (fun x ↦ ∫ u, (decompKernel2 T n u : ℂ) * (f (x + u) - f x)
      ∂CantorDyadicGroup.haar) ≤
      (17 / 30 : ℝ) *
        (∑ k ∈ Finset.Icc 1 (2 ^ n - 2),
          |rowDiff T (2 ^ n + k) (2 ^ (n + 1) - 1)| * (k : ℝ)) *
        modulusOfContinuity p f ((2 : ℝ)⁻¹ ^ n) := by
  let g : CantorDyadicGroup → ℝ := fun u ↦
    ∑ k ∈ Finset.Icc 1 (2 ^ n - 2),
      rowDiff T (2 ^ n + k) (2 ^ (n + 1) - 1) * (k : ℝ) * CantorDyadicGroup.fejerKernel k u
  have hg_poly : IsWalshPolynomial (2 ^ n) (fun u ↦ (g u : ℂ)) := by
    refine isWalshPolynomial_finset_sum_real _ (2 ^ n) fun k hk ↦ ?_
    have hk_le : k ≤ 2 ^ n := (Finset.mem_Icc.mp hk).2.trans (Nat.sub_le _ _)
    obtain ⟨a, ha⟩ := (isWalshPolynomial_def _ _).mp (isWalshPolynomial_fejerKernel hk_le)
    let c : ℂ := ((rowDiff T (2 ^ n + k) (2 ^ (n + 1) - 1) * (k : ℝ) : ℝ) : ℂ)
    rw [isWalshPolynomial_def]
    refine ⟨fun j ↦ c * a j, fun u ↦ ?_⟩
    simp only [Complex.ofReal_mul, c, ha u, mul_assoc, Finset.mul_sum]
  have heq_int :
      (fun x ↦ ∫ u, (decompKernel2 T n u : ℂ) * (f (x + u) - f x) ∂CantorDyadicGroup.haar) =
      fun x ↦ ∫ u, (CantorDyadicGroup.rademacher n u : ℂ) * (g u : ℂ) * (f (x + u) - f x)
        ∂CantorDyadicGroup.haar := by
    funext x
    congr 1
    funext u
    rw [decompKernel2_def, Complex.ofReal_mul]
  rw [heq_int]
  have hms := lpNorm_integral_rademacher_mul_poly_sub_le hg_poly hp hf
  have hg_l1 : lpNorm 1 (fun u ↦ (g u : ℂ)) ≤
      (17 / 15 : ℝ) *
        ∑ k ∈ Finset.Icc 1 (2 ^ n - 2),
          |rowDiff T (2 ^ n + k) (2 ^ (n + 1) - 1)| * (k : ℝ) := by
    have hint1 : Integrable (fun u ↦ |g u|) CantorDyadicGroup.haar :=
      (continuous_abs.comp (continuous_finsetSum _ fun k _ ↦
        continuous_const.mul
          (CantorDyadicGroup.continuous_fejerKernel k))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable
        (fun u ↦ ∑ k ∈ Finset.Icc 1 (2 ^ n - 2),
          (|rowDiff T (2 ^ n + k) (2 ^ (n + 1) - 1)| * (k : ℝ)) *
            |CantorDyadicGroup.fejerKernel k u|) CantorDyadicGroup.haar :=
      integrable_finsetSum _ fun k _ ↦ (CantorDyadicGroup.integrable_fejerKernel k).abs.const_mul _
    have hpt : ∀ u, |g u| ≤ ∑ k ∈ Finset.Icc 1 (2 ^ n - 2),
        (|rowDiff T (2 ^ n + k) (2 ^ (n + 1) - 1)| * (k : ℝ)) *
          |CantorDyadicGroup.fejerKernel k u| := by
      intro u
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, abs_mul, Nat.abs_cast]
    calc
      lpNorm 1 (fun u ↦ (g u : ℂ))
          = ∫ u, ‖(g u : ℂ)‖ ∂CantorDyadicGroup.haar :=
            lpNorm_one_eq_integral_norm hg_poly.integrable
      _ = ∫ u, |g u| ∂CantorDyadicGroup.haar := by simp [Complex.norm_real]
      _ ≤ ∫ u, (∑ k ∈ Finset.Icc 1 (2 ^ n - 2),
            (|rowDiff T (2 ^ n + k) (2 ^ (n + 1) - 1)| * (k : ℝ)) *
              |CantorDyadicGroup.fejerKernel k u|) ∂CantorDyadicGroup.haar :=
            integral_mono hint1 hint2 hpt
      _ = ∑ k ∈ Finset.Icc 1 (2 ^ n - 2),
            (|rowDiff T (2 ^ n + k) (2 ^ (n + 1) - 1)| * (k : ℝ)) *
              ∫ u, |CantorDyadicGroup.fejerKernel k u| ∂CantorDyadicGroup.haar := by
            rw [integral_finsetSum _ fun k _ ↦
              (CantorDyadicGroup.integrable_fejerKernel k).abs.const_mul _]
            refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 (2 ^ n - 2),
            (|rowDiff T (2 ^ n + k) (2 ^ (n + 1) - 1)| * (k : ℝ)) * (17 / 15 : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              (CantorDyadicGroup.integral_abs_fejerKernel_le_seventeen_div_fifteen k)
              (by positivity)
      _ = (17 / 15 : ℝ) * ∑ k ∈ Finset.Icc 1 (2 ^ n - 2),
            |rowDiff T (2 ^ n + k) (2 ^ (n + 1) - 1)| * (k : ℝ) := by
            rw [← Finset.sum_mul, mul_comm]
  refine hms.trans ?_
  have hhalf : (1 / 2 : ℝ) * ((17 / 15 : ℝ) *
      ∑ k ∈ Finset.Icc 1 (2 ^ n - 2), |rowDiff T (2 ^ n + k) (2 ^ (n + 1) - 1)| * (k : ℝ)) =
      (17 / 30 : ℝ) *
        ∑ k ∈ Finset.Icc 1 (2 ^ n - 2), |rowDiff T (2 ^ n + k) (2 ^ (n + 1) - 1)| * (k : ℝ) := by
    ring
  rw [← hhalf]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg_l1 (by positivity))
    (modulusOfContinuity_nonneg p f _)

/-- Norm estimate for the third decomposition piece `I_{3, n}` via Lemmas 4 and 5:
`I_{3, n} ≤ (17 / 30) * (|t_{2^{n+1}-1, 2^{n+1}-1}| * (2^n - 1)) * \omega_p(f, 2^{-n})`. -/
theorem lpNorm_integral_decompKernel3_sub_le (T : ℕ → ℕ → ℝ) (n : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : CantorDyadicGroup → ℂ} (hf : IsLpFunc p f) :
    lpNorm p (fun x ↦ ∫ u, (decompKernel3 T n u : ℂ) * (f (x + u) - f x)
      ∂CantorDyadicGroup.haar) ≤
      (17 / 30 : ℝ) *
        (|T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1)| * ((2 ^ n - 1 : ℕ) : ℝ)) *
        modulusOfContinuity p f ((2 : ℝ)⁻¹ ^ n) := by
  let c : ℝ := T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1) * ((2 ^ n - 1 : ℕ) : ℝ)
  let g : CantorDyadicGroup → ℝ := fun u ↦ c * CantorDyadicGroup.fejerKernel (2 ^ n - 1) u
  have hg_poly : IsWalshPolynomial (2 ^ n) (fun u ↦ (g u : ℂ)) := by
    obtain ⟨a, ha⟩ := (isWalshPolynomial_def _ _).mp
      (isWalshPolynomial_fejerKernel (Nat.sub_le (2 ^ n) 1))
    rw [isWalshPolynomial_def]
    refine ⟨fun j ↦ (c : ℂ) * a j, fun u ↦ ?_⟩
    simp only [g, Complex.ofReal_mul, ha u, mul_assoc, Finset.mul_sum]
  have heq_int :
      (fun x ↦ ∫ u, (decompKernel3 T n u : ℂ) * (f (x + u) - f x) ∂CantorDyadicGroup.haar) =
      fun x ↦ ∫ u, (CantorDyadicGroup.rademacher n u : ℂ) * (g u : ℂ) * (f (x + u) - f x)
        ∂CantorDyadicGroup.haar := by
    funext x
    congr 1
    funext u
    simp only [decompKernel3_def, g, c, Complex.ofReal_mul]
    ring
  rw [heq_int]
  have hms := lpNorm_integral_rademacher_mul_poly_sub_le hg_poly hp hf
  have hg_l1 : lpNorm 1 (fun u ↦ (g u : ℂ)) ≤
      (17 / 15 : ℝ) * (|T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1)| * ((2 ^ n - 1 : ℕ) : ℝ)) := by
    have habs_c : |c| = |T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1)| * ((2 ^ n - 1 : ℕ) : ℝ) := by
      dsimp only [c]
      rw [abs_mul, Nat.abs_cast]
    rw [lpNorm_one_eq_integral_norm hg_poly.integrable]
    simp only [Complex.norm_real, g, Real.norm_eq_abs, abs_mul, integral_const_mul, habs_c]
    calc
      (|T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1)| * ((2 ^ n - 1 : ℕ) : ℝ)) *
          ∫ u, |CantorDyadicGroup.fejerKernel (2 ^ n - 1) u| ∂CantorDyadicGroup.haar
        ≤ (|T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1)| * ((2 ^ n - 1 : ℕ) : ℝ)) * (17 / 15 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (CantorDyadicGroup.integral_abs_fejerKernel_le_seventeen_div_fifteen _)
            (by positivity)
      _ = (17 / 15 : ℝ) *
            (|T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1)| * ((2 ^ n - 1 : ℕ) : ℝ)) := by ring
  refine hms.trans ?_
  have hhalf : (1 / 2 : ℝ) * ((17 / 15 : ℝ) *
      (|T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1)| * ((2 ^ n - 1 : ℕ) : ℝ))) =
      (17 / 30 : ℝ) *
        (|T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1)| * ((2 ^ n - 1 : ℕ) : ℝ)) := by ring
  rw [← hhalf]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg_l1 (by positivity))
    (modulusOfContinuity_nonneg p f _)

/-! ### 2. Telescoping Weight Bounds for Monotone and Antitone Rows -/

private theorem sum_Icc_sub_mul_nat (a : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, (a (k + 1) - a k) * (k : ℝ)) =
      (N : ℝ) * a (N + 1) - ∑ k ∈ Finset.Icc 1 N, a k := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
    push_cast
    ring

private theorem sum_abs_rowDiff_mul_of_monotoneOn (T : ℕ → ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hnonneg : ∀ k ∈ Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1), 0 ≤ T k (2 ^ (n + 1) - 1))
    (hmono : MonotoneOn (fun k ↦ T k (2 ^ (n + 1) - 1)) (Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1))) :
    (∑ k ∈ Finset.Icc 1 (2 ^ n - 2),
        |rowDiff T (2 ^ n + k) (2 ^ (n + 1) - 1)| * (k : ℝ)) +
      |T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1)| * ((2 ^ n - 1 : ℕ) : ℝ) ≤
      2 * (((2 ^ (n + 1) - 1 : ℕ) : ℝ) * T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1)) := by
  let M : ℕ := 2 ^ (n + 1) - 1
  have h2n : 2 ≤ 2 ^ n := by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) hn
    simpa using this
  have h2n1 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  have hM_mem : M ∈ Finset.Icc (2 ^ n) M := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hM_nn : 0 ≤ T M M := hnonneg M hM_mem
  have hsum1 :
      (∑ k ∈ Finset.Icc 1 (2 ^ n - 2), |rowDiff T (2 ^ n + k) M| * (k : ℝ)) =
        ∑ k ∈ Finset.Icc 1 (2 ^ n - 2), (T (2 ^ n + (k + 1)) M - T (2 ^ n + k) M) * (k : ℝ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hm1 : 2 ^ n + k ∈ Finset.Icc (2 ^ n) M := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hm2 : 2 ^ n + (k + 1) ∈ Finset.Icc (2 ^ n) M := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hle : T (2 ^ n + k) M ≤ T (2 ^ n + (k + 1)) M := hmono hm1 hm2 (by omega)
    have hidx : 2 ^ n + k + 1 = 2 ^ n + (k + 1) := by omega
    rw [rowDiff_def, hidx, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have htele := sum_Icc_sub_mul_nat (fun k ↦ T (2 ^ n + k) M) (2 ^ n - 2)
  have hidx_top : 2 ^ n + ((2 ^ n - 2) + 1) = M := by dsimp only [M]; omega
  rw [hidx_top] at htele
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 (2 ^ n - 2), T (2 ^ n + k) M := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    exact hnonneg _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hle_M1 : ((2 ^ n - 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 ^ n - 2 ≤ M)
  have hle_M2 : ((2 ^ n - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 ^ n - 1 ≤ M)
  have hpart1 :
      (∑ k ∈ Finset.Icc 1 (2 ^ n - 2), |rowDiff T (2 ^ n + k) M| * (k : ℝ)) ≤
        (M : ℝ) * T M M := by
    rw [hsum1, htele]
    nlinarith
  have hpart2 : |T M M| * ((2 ^ n - 1 : ℕ) : ℝ) ≤ (M : ℝ) * T M M := by
    rw [abs_of_nonneg hM_nn]
    nlinarith
  dsimp only [M] at hpart1 hpart2 ⊢
  linarith

private theorem sum_abs_rowDiff_mul_of_antitoneOn (T : ℕ → ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hnonneg : ∀ k ∈ Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1), 0 ≤ T k (2 ^ (n + 1) - 1))
    (hsum : ∑ k ∈ Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1), T k (2 ^ (n + 1) - 1) = 1)
    (hanti : AntitoneOn (fun k ↦ T k (2 ^ (n + 1) - 1)) (Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1))) :
    (∑ k ∈ Finset.Icc 1 (2 ^ n - 2),
        |rowDiff T (2 ^ n + k) (2 ^ (n + 1) - 1)| * (k : ℝ)) +
      |T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1)| * ((2 ^ n - 1 : ℕ) : ℝ) ≤ 1 := by
  let M : ℕ := 2 ^ (n + 1) - 1
  have h2n : 2 ≤ 2 ^ n := by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) hn
    simpa using this
  have h2n1 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  have hM_mem : M ∈ Finset.Icc (2 ^ n) M := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hM_nn : 0 ≤ T M M := hnonneg M hM_mem
  have hsum1 :
      (∑ k ∈ Finset.Icc 1 (2 ^ n - 2), |rowDiff T (2 ^ n + k) M| * (k : ℝ)) =
        -(∑ k ∈ Finset.Icc 1 (2 ^ n - 2), (T (2 ^ n + (k + 1)) M - T (2 ^ n + k) M) * (k : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hm1 : 2 ^ n + k ∈ Finset.Icc (2 ^ n) M := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hm2 : 2 ^ n + (k + 1) ∈ Finset.Icc (2 ^ n) M := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hge : T (2 ^ n + (k + 1)) M ≤ T (2 ^ n + k) M := hanti hm1 hm2 (by omega)
    have hidx : 2 ^ n + k + 1 = 2 ^ n + (k + 1) := by omega
    rw [rowDiff_def, hidx, abs_of_nonneg (sub_nonneg.mpr hge)]
    ring
  have htele := sum_Icc_sub_mul_nat (fun k ↦ T (2 ^ n + k) M) (2 ^ n - 2)
  have hidx_top : 2 ^ n + ((2 ^ n - 2) + 1) = M := by dsimp only [M]; omega
  rw [hidx_top] at htele
  have hcast_diff : ((2 ^ n - 1 : ℕ) : ℝ) - ((2 ^ n - 2 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  have hcombine :
      (∑ k ∈ Finset.Icc 1 (2 ^ n - 2), |rowDiff T (2 ^ n + k) M| * (k : ℝ)) +
        |T M M| * ((2 ^ n - 1 : ℕ) : ℝ) =
        ∑ k ∈ Finset.Icc 1 (2 ^ n - 1), T (2 ^ n + k) M := by
    have htop_eq : 2 ^ n - 1 = (2 ^ n - 2) + 1 := by omega
    have hIcc_sum : (∑ k ∈ Finset.Icc 1 (2 ^ n - 1), T (2 ^ n + k) M) =
        (∑ k ∈ Finset.Icc 1 (2 ^ n - 2), T (2 ^ n + k) M) + T (2 ^ n + (2 ^ n - 1)) M := by
      conv_lhs => rw [htop_eq, Finset.sum_Icc_succ_top (by omega : 1 ≤ (2 ^ n - 2) + 1)]
      rw [← htop_eq]
    have hidx_last : 2 ^ n + (2 ^ n - 1) = M := by dsimp only [M]; omega
    rw [hsum1, htele, abs_of_nonneg hM_nn, hIcc_sum, hidx_last]
    linear_combination T M M * hcast_diff
  have hrange_split : Finset.range (2 ^ n) = insert 0 (Finset.Icc 1 (2 ^ n - 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0_not : (0 : ℕ) ∉ Finset.Icc 1 (2 ^ n - 1) := by simp
  have h0_nn : 0 ≤ T (2 ^ n) M := hnonneg (2 ^ n) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have htotal : (∑ k ∈ Finset.range (2 ^ n), T (2 ^ n + k) M) = 1 := by
    rw [sum_range_two_pow_eq_sum_Icc]
    exact hsum
  rw [hrange_split, Finset.sum_insert h0_not, Nat.add_zero] at htotal
  dsimp only [M] at hcombine h0_nn htotal ⊢
  linarith

/-! ### 3. Main Approximation Theorems and Lipschitz Corollary -/

private theorem integrable_continuous_real_mul_sub {K : CantorDyadicGroup → ℝ} (hK : Continuous K)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : CantorDyadicGroup → ℂ} (hf : IsLpFunc p f)
    (x : CantorDyadicGroup) :
    Integrable (fun u ↦ (K u : ℂ) * (f (x + u) - f x)) CantorDyadicGroup.haar := by
  have hdiff : Integrable (fun u ↦ f (x + u) - f x) CantorDyadicGroup.haar :=
    (((measurePreserving_add_left CantorDyadicGroup.haar x).integrable_comp_emb
      (Homeomorph.addLeft x).measurableEmbedding).mpr
      (isLpFunc_integrable hp hf)).sub (integrable_const _)
  have hkc : Continuous (fun u ↦ (K u : ℂ)) := Complex.continuous_ofReal.comp hK
  have hbdd : BddAbove (Set.range fun u ↦ ‖(K u : ℂ)‖) :=
    (isCompact_range (continuous_norm.comp hkc)).bddAbove
  simpa [mul_comm] using hdiff.bdd_mul hkc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ le_ciSup hbdd u)

private theorem lpNorm_matrixValleePoussinMean_sub_le_pieces (T : ℕ → ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hsum : ∑ k ∈ Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1), T k (2 ^ (n + 1) - 1) = 1)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : CantorDyadicGroup → ℂ} (hf : IsLpFunc p f) :
    lpNorm p (fun x ↦ matrixValleePoussinMean T (2 ^ n) (2 ^ (n + 1) - 1) f x - f x) ≤
      (1 + (17 / 30 : ℝ) *
        ((∑ k ∈ Finset.Icc 1 (2 ^ n - 2),
            |rowDiff T (2 ^ n + k) (2 ^ (n + 1) - 1)| * (k : ℝ)) +
          |T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1)| * ((2 ^ n - 1 : ℕ) : ℝ))) *
        modulusOfContinuity p f ((2 : ℝ)⁻¹ ^ n) := by
  let g₁ : CantorDyadicGroup → ℂ := fun x ↦
    ∫ u, (decompKernel1 T n u : ℂ) * (f (x + u) - f x) ∂CantorDyadicGroup.haar
  let g₂ : CantorDyadicGroup → ℂ := fun x ↦
    ∫ u, (decompKernel2 T n u : ℂ) * (f (x + u) - f x) ∂CantorDyadicGroup.haar
  let g₃ : CantorDyadicGroup → ℂ := fun x ↦
    ∫ u, (decompKernel3 T n u : ℂ) * (f (x + u) - f x) ∂CantorDyadicGroup.haar
  have hg₁ : IsLpFunc p g₁ :=
    isLpFunc_integral_kernel_mul_sub (isCosetConst_decompKernel1 T n) hp hf
  have hg₂ : IsLpFunc p g₂ :=
    isLpFunc_integral_kernel_mul_sub (isCosetConst_decompKernel2 T n) hp hf
  have hg₃ : IsLpFunc p g₃ :=
    isLpFunc_integral_kernel_mul_sub (isCosetConst_decompKernel3 T n) hp hf
  have hpoint :
      (fun x ↦ matrixValleePoussinMean T (2 ^ n) (2 ^ (n + 1) - 1) f x - f x) =
        fun x ↦ (g₁ x + g₂ x) + g₃ x := by
    funext x
    rw [matrixValleePoussinMean_sub_eq_integral T Nat.one_le_two_pow hsum
      (isLpFunc_integrable hp hf) x]
    have hker : ∀ u, (matrixValleePoussinKernel T (2 ^ n) (2 ^ (n + 1) - 1) u : ℂ) *
        (f (x + u) - f x) =
        ((decompKernel1 T n u : ℂ) * (f (x + u) - f x) +
          (decompKernel2 T n u : ℂ) * (f (x + u) - f x)) +
          (decompKernel3 T n u : ℂ) * (f (x + u) - f x) := by
      intro u
      rw [matrixValleePoussinKernel_two_pow_eq_decomp T hn u]
      push_cast
      ring
    have hint1 : Integrable (fun u ↦ (decompKernel1 T n u : ℂ) * (f (x + u) - f x))
        CantorDyadicGroup.haar :=
      integrable_continuous_real_mul_sub (isCosetConst_decompKernel1 T n).continuous hp hf x
    have hint2 : Integrable (fun u ↦ (decompKernel2 T n u : ℂ) * (f (x + u) - f x))
        CantorDyadicGroup.haar :=
      integrable_continuous_real_mul_sub (isCosetConst_decompKernel2 T n).continuous hp hf x
    have hint3 : Integrable (fun u ↦ (decompKernel3 T n u : ℂ) * (f (x + u) - f x))
        CantorDyadicGroup.haar :=
      integrable_continuous_real_mul_sub (isCosetConst_decompKernel3 T n).continuous hp hf x
    simp_rw [hker]
    rw [integral_add
        (f := fun u ↦
          (decompKernel1 T n u : ℂ) * (f (x + u) - f x) +
            (decompKernel2 T n u : ℂ) * (f (x + u) - f x))
        (g := fun u ↦ (decompKernel3 T n u : ℂ) * (f (x + u) - f x))
        (hint1.add hint2) hint3,
      integral_add
        (f := fun u ↦ (decompKernel1 T n u : ℂ) * (f (x + u) - f x))
        (g := fun u ↦ (decompKernel2 T n u : ℂ) * (f (x + u) - f x))
        hint1 hint2]
  have hI1 := lpNorm_integral_decompKernel1_sub_le T n hsum hp hf
  have hI2 := lpNorm_integral_decompKernel2_sub_le T n hp hf
  have hI3 := lpNorm_integral_decompKernel3_sub_le T n hp hf
  calc
    lpNorm p (fun x ↦ matrixValleePoussinMean T (2 ^ n) (2 ^ (n + 1) - 1) f x - f x)
        = lpNorm p (fun x ↦ (g₁ x + g₂ x) + g₃ x) := by rw [hpoint]
    _ ≤ lpNorm p (fun x ↦ g₁ x + g₂ x) + lpNorm p g₃ := lpNorm_add_le hp (hg₁.add hg₂) hg₃
    _ ≤ (lpNorm p g₁ + lpNorm p g₂) + lpNorm p g₃ := add_le_add_left (lpNorm_add_le hp hg₁ hg₂) _
    _ ≤ (1 + (17 / 30 : ℝ) *
          ((∑ k ∈ Finset.Icc 1 (2 ^ n - 2),
              |rowDiff T (2 ^ n + k) (2 ^ (n + 1) - 1)| * (k : ℝ)) +
            |T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1)| * ((2 ^ n - 1 : ℕ) : ℝ))) *
          modulusOfContinuity p f ((2 : ℝ)⁻¹ ^ n) := by
          linarith

/-- Theorem 1, case (a) (`\label{thm-main}` in `arXiv:2304.06003v1`): if `f ∈ L_p(G)`
(`1 ≤ p ≤ ∞`) and for each `n ≥ 1` the row entries `{t_{k, 2^{n+1}-1} : 2^n ≤ k ≤ 2^{n+1}-1}`
are nonnegative, sum to `1`, are non-decreasing in `k`, and satisfy
`t_{2^{n+1}-1, 2^{n+1}-1} = O(1 / (2^{n+1} - 1))`, then there exists `c > 0` such that
`‖\sigma_{2^n, 2^{n+1}-1}^T(f) - f‖_p ≤ c \omega_p(f, 2^{-n})` for all `n ≥ 1`. -/
theorem norm_matrixValleePoussinMean_sub_le_of_monotoneOn (T : ℕ → ℕ → ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : CantorDyadicGroup → ℂ} (hf : IsLpFunc p f)
    (hnonneg : ∀ n ≥ 1, ∀ k ∈ Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1), 0 ≤ T k (2 ^ (n + 1) - 1))
    (hsum : ∀ n ≥ 1, ∑ k ∈ Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1), T k (2 ^ (n + 1) - 1) = 1)
    (hmono : ∀ n ≥ 1, MonotoneOn (fun k ↦ T k (2 ^ (n + 1) - 1))
      (Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1)))
    (hO : Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1))
      (fun n : ℕ ↦ ((2 ^ (n + 1) - 1 : ℕ) : ℝ)⁻¹)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n ≥ 1,
      lpNorm p (fun x ↦ matrixValleePoussinMean T (2 ^ n) (2 ^ (n + 1) - 1) f x - f x) ≤
        c * modulusOfContinuity p f ((2 : ℝ)⁻¹ ^ n) := by
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C₀, hC₀⟩ := hO
  rw [Filter.eventually_atTop] at hC₀
  obtain ⟨N₀, hN₀⟩ := hC₀
  let S : Finset ℝ := insert (max C₀ 1)
    ((Finset.Icc 1 N₀).image fun n ↦
      ((2 ^ (n + 1) - 1 : ℕ) : ℝ) * T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1))
  let C : ℝ := S.max' (Finset.insert_nonempty _ _)
  have hC_ge1 : 1 ≤ C := (le_max_right C₀ 1).trans (Finset.le_max' S _ (Finset.mem_insert_self _ _))
  have hC_bound : ∀ n ≥ 1,
      ((2 ^ (n + 1) - 1 : ℕ) : ℝ) * T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1) ≤ C := by
    intro n hn
    by_cases hnN : n ≤ N₀
    · exact Finset.le_max' S _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn, hnN⟩, rfl⟩))
    · push Not at hnN
      have h2n1 : 2 ≤ 2 ^ (n + 1) := by
        have := Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega : 1 ≤ n + 1)
        simpa using this
      have hM_pos : (0 : ℝ) < ((2 ^ (n + 1) - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < 2 ^ (n + 1) - 1)
      have hM_mem : 2 ^ (n + 1) - 1 ∈ Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1) := by
        have h2n : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
        exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hT_nn : 0 ≤ T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1) := hnonneg n hn _ hM_mem
      have h1 := hN₀ n hnN.le
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hT_nn,
        abs_of_nonneg (inv_nonneg.mpr hM_pos.le)] at h1
      have hmul : ((2 ^ (n + 1) - 1 : ℕ) : ℝ) * T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1) ≤ C₀ := by
        have h := mul_le_mul_of_nonneg_left h1 hM_pos.le
        rw [← mul_assoc, mul_comm _ C₀, mul_assoc, mul_inv_cancel₀ hM_pos.ne', mul_one] at h
        exact h
      exact hmul.trans ((le_max_left C₀ 1).trans
        (Finset.le_max' S _ (Finset.mem_insert_self _ _)))
  refine ⟨1 + (17 / 15 : ℝ) * C, by positivity, fun n hn ↦ ?_⟩
  have hpieces := lpNorm_matrixValleePoussinMean_sub_le_pieces T hn (hsum n hn) hp hf
  have hsum_bd := sum_abs_rowDiff_mul_of_monotoneOn T hn (hnonneg n hn) (hmono n hn)
  have hC_n := hC_bound n hn
  have hmod_nn : 0 ≤ modulusOfContinuity p f ((2 : ℝ)⁻¹ ^ n) := modulusOfContinuity_nonneg p f _
  refine hpieces.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hmod_nn
  linarith

/-- Theorem 1, case (b) and Remark 2 (`\label{thm-main}` in `arXiv:2304.06003v1`): if `f ∈ L_p(G)`
(`1 ≤ p ≤ ∞`) and for each `n ≥ 1` the row entries `{t_{k, 2^{n+1}-1} : 2^n ≤ k ≤ 2^{n+1}-1}`
are nonnegative, sum to `1`, and are non-increasing in `k`, then
`‖\sigma_{2^n, 2^{n+1}-1}^T(f) - f‖_p ≤ (47 / 30) \omega_p(f, 2^{-n})` for all `n ≥ 1`. -/
theorem norm_matrixValleePoussinMean_sub_le_forty_seven_div_thirty (T : ℕ → ℕ → ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : CantorDyadicGroup → ℂ} (hf : IsLpFunc p f)
    (hnonneg : ∀ n ≥ 1, ∀ k ∈ Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1), 0 ≤ T k (2 ^ (n + 1) - 1))
    (hsum : ∀ n ≥ 1, ∑ k ∈ Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1), T k (2 ^ (n + 1) - 1) = 1)
    (hanti : ∀ n ≥ 1, AntitoneOn (fun k ↦ T k (2 ^ (n + 1) - 1))
      (Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1))) :
    ∀ n ≥ 1,
      lpNorm p (fun x ↦ matrixValleePoussinMean T (2 ^ n) (2 ^ (n + 1) - 1) f x - f x) ≤
        (47 / 30 : ℝ) * modulusOfContinuity p f ((2 : ℝ)⁻¹ ^ n) := by
  intro n hn
  have hpieces := lpNorm_matrixValleePoussinMean_sub_le_pieces T hn (hsum n hn) hp hf
  have hsum_bd := sum_abs_rowDiff_mul_of_antitoneOn T hn (hnonneg n hn) (hsum n hn) (hanti n hn)
  have hmod_nn : 0 ≤ modulusOfContinuity p f ((2 : ℝ)⁻¹ ^ n) := modulusOfContinuity_nonneg p f _
  refine hpieces.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hmod_nn
  linarith

/-- Theorem 1 (`\label{thm-main}` in `arXiv:2304.06003v1`): for any `f ∈ L_p(G)` (`1 ≤ p ≤ ∞`)
and nonnegative weights `{t_{k, 2^{n+1}-1} : 2^n ≤ k ≤ 2^{n+1}-1}` summing to `1` for each
`n ≥ 1`, if either (a) the weights are non-decreasing in `k` and
`t_{2^{n+1}-1, 2^{n+1}-1} = O(1 / (2^{n+1} - 1))`, or (b) the weights are non-increasing in `k`,
then there exists `c > 0` such that
`‖\sigma_{2^n, 2^{n+1}-1}^T(f) - f‖_p ≤ c \omega_p(f, 2^{-n})` for all `n ≥ 1`. -/
theorem norm_matrixValleePoussinMean_sub_le (T : ℕ → ℕ → ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : CantorDyadicGroup → ℂ} (hf : IsLpFunc p f)
    (hnonneg : ∀ n ≥ 1, ∀ k ∈ Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1), 0 ≤ T k (2 ^ (n + 1) - 1))
    (hsum : ∀ n ≥ 1, ∑ k ∈ Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1), T k (2 ^ (n + 1) - 1) = 1)
    (hcase :
      ((∀ n ≥ 1, MonotoneOn (fun k ↦ T k (2 ^ (n + 1) - 1))
          (Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1))) ∧
        Asymptotics.IsBigO Filter.atTop
          (fun n : ℕ ↦ T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1))
          (fun n : ℕ ↦ ((2 ^ (n + 1) - 1 : ℕ) : ℝ)⁻¹)) ∨
      (∀ n ≥ 1, AntitoneOn (fun k ↦ T k (2 ^ (n + 1) - 1))
        (Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1)))) :
    ∃ c : ℝ, 0 < c ∧ ∀ n ≥ 1,
      lpNorm p (fun x ↦ matrixValleePoussinMean T (2 ^ n) (2 ^ (n + 1) - 1) f x - f x) ≤
        c * modulusOfContinuity p f ((2 : ℝ)⁻¹ ^ n) := by
  rcases hcase with ⟨hmono, hO⟩ | hanti
  · exact norm_matrixValleePoussinMean_sub_le_of_monotoneOn T hp hf hnonneg hsum hmono hO
  · exact ⟨47 / 30, by norm_num,
      norm_matrixValleePoussinMean_sub_le_forty_seven_div_thirty T hp hf hnonneg hsum hanti⟩

private theorem inv_two_pow_rpow_eq (n : ℕ) (α : ℝ) :
    ((2 : ℝ)⁻¹ ^ n) ^ α = (2 : ℝ) ^ (-(n : ℝ) * α) := by
  have h1 : (2 : ℝ)⁻¹ ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_neg (by positivity)]
  rw [h1, ← Real.rpow_mul (by positivity)]

/-- Corollary 1 (`\label{s}` in `arXiv:2304.06003v1`), expressed with `((2⁻¹)^n)^α`: under the
hypotheses of Theorem 1, if `f ∈ \mathrm{Lip}(\alpha, p, G)` (`1 ≤ p ≤ ∞`), then
`‖\sigma_{2^n, 2^{n+1}-1}^T(f) - f‖_p = O(((2⁻¹)^n)^α)` as `n → ∞`. -/
theorem isBigO_norm_matrixValleePoussinMean_sub_of_inWalshLipschitz_inv_pow (T : ℕ → ℕ → ℝ)
    {α : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : CantorDyadicGroup → ℂ}
    (hlip : InWalshLipschitz α p f)
    (hnonneg : ∀ n ≥ 1, ∀ k ∈ Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1), 0 ≤ T k (2 ^ (n + 1) - 1))
    (hsum : ∀ n ≥ 1, ∑ k ∈ Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1), T k (2 ^ (n + 1) - 1) = 1)
    (hcase :
      ((∀ n ≥ 1, MonotoneOn (fun k ↦ T k (2 ^ (n + 1) - 1))
          (Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1))) ∧
        Asymptotics.IsBigO Filter.atTop
          (fun n : ℕ ↦ T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1))
          (fun n : ℕ ↦ ((2 ^ (n + 1) - 1 : ℕ) : ℝ)⁻¹)) ∨
      (∀ n ≥ 1, AntitoneOn (fun k ↦ T k (2 ^ (n + 1) - 1))
        (Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1)))) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ lpNorm p (fun x ↦ matrixValleePoussinMean T (2 ^ n) (2 ^ (n + 1) - 1) f x - f x))
      (fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ n) ^ α) := by
  obtain ⟨_, hf, hO_mod⟩ := inWalshLipschitz_iff.mp hlip
  obtain ⟨c, hc_pos, hthm⟩ := norm_matrixValleePoussinMean_sub_le T hp hf hnonneg hsum hcase
  have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_Ioi.mpr (by positivity))
  have hcomp : Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ modulusOfContinuity p f ((2 : ℝ)⁻¹ ^ n))
      (fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ n) ^ α) :=
    hO_mod.comp_tendsto htend
  rw [Asymptotics.isBigO_iff] at hcomp ⊢
  obtain ⟨C₁, hC₁⟩ := hcomp
  refine ⟨c * max C₁ 0, ?_⟩
  filter_upwards [hC₁, Filter.eventually_ge_atTop 1] with n hn_mod hn1
  have h1 := hthm n hn1
  have hnn_lhs :
      0 ≤ lpNorm p (fun x ↦ matrixValleePoussinMean T (2 ^ n) (2 ^ (n + 1) - 1) f x - f x) :=
    lpNorm_nonneg p _
  have hnn_mod : 0 ≤ modulusOfContinuity p f ((2 : ℝ)⁻¹ ^ n) := modulusOfContinuity_nonneg p f _
  have hnn_rhs : 0 ≤ ((2 : ℝ)⁻¹ ^ n) ^ α := Real.rpow_nonneg (by positivity) α
  rw [Real.norm_eq_abs, abs_of_nonneg hnn_lhs, Real.norm_eq_abs, abs_of_nonneg hnn_rhs]
  rw [Real.norm_eq_abs, abs_of_nonneg hnn_mod, Real.norm_eq_abs, abs_of_nonneg hnn_rhs] at hn_mod
  calc
    lpNorm p (fun x ↦ matrixValleePoussinMean T (2 ^ n) (2 ^ (n + 1) - 1) f x - f x)
        ≤ c * modulusOfContinuity p f ((2 : ℝ)⁻¹ ^ n) := h1
    _ ≤ c * (max C₁ 0 * ((2 : ℝ)⁻¹ ^ n) ^ α) :=
        mul_le_mul_of_nonneg_left (hn_mod.trans
          (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hnn_rhs)) hc_pos.le
    _ = c * max C₁ 0 * ((2 : ℝ)⁻¹ ^ n) ^ α := by ring

/-- Corollary 1 (`\label{s}` in `arXiv:2304.06003v1`): under the hypotheses of Theorem 1, if
`f ∈ \mathrm{Lip}(\alpha, p, G)` (`1 ≤ p ≤ ∞`), then
`‖\sigma_{2^n, 2^{n+1}-1}^T(f) - f‖_p = O(2^{-n\alpha})` as `n → ∞`. -/
theorem isBigO_norm_matrixValleePoussinMean_sub_of_inWalshLipschitz (T : ℕ → ℕ → ℝ)
    {α : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : CantorDyadicGroup → ℂ}
    (hlip : InWalshLipschitz α p f)
    (hnonneg : ∀ n ≥ 1, ∀ k ∈ Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1), 0 ≤ T k (2 ^ (n + 1) - 1))
    (hsum : ∀ n ≥ 1, ∑ k ∈ Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1), T k (2 ^ (n + 1) - 1) = 1)
    (hcase :
      ((∀ n ≥ 1, MonotoneOn (fun k ↦ T k (2 ^ (n + 1) - 1))
          (Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1))) ∧
        Asymptotics.IsBigO Filter.atTop
          (fun n : ℕ ↦ T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1))
          (fun n : ℕ ↦ ((2 ^ (n + 1) - 1 : ℕ) : ℝ)⁻¹)) ∨
      (∀ n ≥ 1, AntitoneOn (fun k ↦ T k (2 ^ (n + 1) - 1))
        (Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1)))) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ lpNorm p (fun x ↦ matrixValleePoussinMean T (2 ^ n) (2 ^ (n + 1) - 1) f x - f x))
      (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℝ) * α)) := by
  have h := isBigO_norm_matrixValleePoussinMean_sub_of_inWalshLipschitz_inv_pow
    T hp hlip hnonneg hsum hcase
  simpa only [inv_two_pow_rpow_eq] using h

/-! ### 4. Non-Vacuity Verification on Concrete Matrices and Dyadic Rademacher Series -/

/-- The dyadic Rademacher series `x ↦ ∑' j, 2^{-j} r_j(x)` on `CantorDyadicGroup`, serving as a
non-constant, non-degenerate witness in `Lip(1, p, G)` for all `1 ≤ p ≤ ∞`. -/
noncomputable def dyadicRademacherSeries : CantorDyadicGroup → ℂ :=
  fun x ↦ ∑' j : ℕ, ((2 : ℝ)⁻¹ ^ j : ℂ) * (CantorDyadicGroup.rademacher j x : ℂ)

private theorem norm_dyadicRademacherTerm (j : ℕ) (x : CantorDyadicGroup) :
    ‖((2 : ℝ)⁻¹ ^ j : ℂ) * (CantorDyadicGroup.rademacher j x : ℂ)‖ = (2 : ℝ)⁻¹ ^ j := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.norm_real, Real.norm_eq_abs, CantorDyadicGroup.abs_rademacher, mul_one]

private theorem summable_dyadicRademacherTerm (x : CantorDyadicGroup) :
    Summable fun j : ℕ ↦ ((2 : ℝ)⁻¹ ^ j : ℂ) * (CantorDyadicGroup.rademacher j x : ℂ) := by
  refine Summable.of_norm ?_
  simp_rw [norm_dyadicRademacherTerm]
  exact summable_geometric_of_lt_one (by positivity) (by norm_num)

/-- Continuity of `dyadicRademacherSeries` on `CantorDyadicGroup`. -/
theorem continuous_dyadicRademacherSeries : Continuous dyadicRademacherSeries := by
  refine continuous_tsum
    (fun j ↦ continuous_const.mul
      (Complex.continuous_ofReal.comp (CantorDyadicGroup.continuous_rademacher j)))
    (summable_geometric_of_lt_one (by positivity) (by norm_num))
    (fun j x ↦ (norm_dyadicRademacherTerm j x).le)

/-- `dyadicRademacherSeries` belongs to `L_p(G)` for every `p : ℝ≥0∞`. -/
theorem isLpFunc_dyadicRademacherSeries (p : ℝ≥0∞) : IsLpFunc p dyadicRademacherSeries := by
  rcases eq_or_ne p ⊤ with rfl | htop
  · exact isLpFunc_top_iff.mpr continuous_dyadicRademacherSeries
  · refine (isLpFunc_of_ne_top_iff htop).mpr ?_
    have hbdd : BddAbove (Set.range fun x ↦ ‖dyadicRademacherSeries x‖) :=
      (isCompact_range continuous_dyadicRademacherSeries.norm).bddAbove
    let C : ℝ := ⨆ x, ‖dyadicRademacherSeries x‖
    exact (memLp_top_of_bound continuous_dyadicRademacherSeries.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ le_ciSup hbdd x)).mono_exponent le_top

private theorem norm_dyadicRademacherSeries_le_two (x : CantorDyadicGroup) :
    ‖dyadicRademacherSeries x‖ ≤ 2 := by
  have h1 : ‖dyadicRademacherSeries x‖ ≤
      ∑' j : ℕ, ‖((2 : ℝ)⁻¹ ^ j : ℂ) * (CantorDyadicGroup.rademacher j x : ℂ)‖ :=
    norm_tsum_le_tsum_norm (by
      simp_rw [norm_dyadicRademacherTerm]
      exact summable_geometric_of_lt_one (by positivity) (by norm_num))
  simp_rw [norm_dyadicRademacherTerm] at h1
  rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)] at h1
  linarith

private theorem norm_dyadicRademacherSeries_sub_le_eight_mul {δ : ℝ} (hδ : 0 < δ)
    {t : CantorDyadicGroup} (ht : dist t 0 < δ) (x : CantorDyadicGroup) :
    ‖dyadicRademacherSeries (x + t) - dyadicRademacherSeries x‖ ≤ 8 * δ := by
  by_cases hδ1 : 1 ≤ δ
  · have htri := norm_sub_le (dyadicRademacherSeries (x + t)) (dyadicRademacherSeries x)
    have h1 := norm_dyadicRademacherSeries_le_two (x + t)
    have h2 := norm_dyadicRademacherSeries_le_two x
    linarith
  · push Not at hδ1
    have hex : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) ≤ δ := by
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 : ℝ)⁻¹ < 1)
      exact ⟨K, (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ K)).trans hK.le⟩
    classical
    let m : ℕ := Nat.find hex
    have hm_spec : (2 : ℝ)⁻¹ ^ (m + 1) ≤ δ := Nat.find_spec hex
    have hm_le : δ ≤ (2 : ℝ)⁻¹ ^ m := by
      cases hm0 : m with
      | zero => simpa using hδ1.le
      | succ m' =>
        have hnot : ¬ ((2 : ℝ)⁻¹ ^ (m' + 1) ≤ δ) := Nat.find_min hex (by omega)
        linarith
    have ht_sub : t ∈ CantorDyadicGroup.dyadicSubgroup m := by
      change t ∈ (CantorDyadicGroup.dyadicSubgroup m : Set CantorDyadicGroup)
      rw [← CantorDyadicGroup.dyadicCoset_zero_right, dist_comm] at *
      exact CantorDyadicGroup.mem_dyadicCoset_of_dist_lt (ht.trans_le hm_le)
    have hrad_eq : ∀ j < m,
        CantorDyadicGroup.rademacher j (x + t) = CantorDyadicGroup.rademacher j x := by
      intro j hj
      have htj : t j = 0 := CantorDyadicGroup.mem_dyadicSubgroup_iff.mp ht_sub j hj
      rw [CantorDyadicGroup.rademacher_add, CantorDyadicGroup.rademacher_eq_neg_one_pow j t, htj]
      simp
    have hs1 := (summable_dyadicRademacherTerm (x + t)).sum_add_tsum_nat_add m
    have hs2 := (summable_dyadicRademacherTerm x).sum_add_tsum_nat_add m
    have hfin_eq :
        (∑ j ∈ Finset.range m,
          ((2 : ℝ)⁻¹ ^ j : ℂ) * (CantorDyadicGroup.rademacher j (x + t) : ℂ)) =
        ∑ j ∈ Finset.range m,
          ((2 : ℝ)⁻¹ ^ j : ℂ) * (CantorDyadicGroup.rademacher j x : ℂ) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hrad_eq j (Finset.mem_range.mp hj)]
    have hshift1 :
        Summable fun r : ℕ ↦
          ((2 : ℝ)⁻¹ ^ (r + m) : ℂ) * (CantorDyadicGroup.rademacher (r + m) (x + t) : ℂ) :=
      (summable_dyadicRademacherTerm (x + t)).comp_injective (add_left_injective m)
    have hshift2 :
        Summable fun r : ℕ ↦
          ((2 : ℝ)⁻¹ ^ (r + m) : ℂ) * (CantorDyadicGroup.rademacher (r + m) x : ℂ) :=
      (summable_dyadicRademacherTerm x).comp_injective (add_left_injective m)
    have hsub_tsum :
        dyadicRademacherSeries (x + t) - dyadicRademacherSeries x =
          ∑' r : ℕ, ((2 : ℝ)⁻¹ ^ (r + m) : ℂ) *
            ((CantorDyadicGroup.rademacher (r + m) (x + t) : ℂ) -
              (CantorDyadicGroup.rademacher (r + m) x : ℂ)) := by
      rw [dyadicRademacherSeries, dyadicRademacherSeries, ← hs1, ← hs2, hfin_eq,
        add_sub_add_left_eq_sub, ← hshift1.tsum_sub hshift2]
      refine tsum_congr fun r ↦ ?_
      ring
    have hdom_sum : Summable fun r : ℕ ↦ 2 * (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ r :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    have hterm_le : ∀ r : ℕ,
        ‖((2 : ℝ)⁻¹ ^ (r + m) : ℂ) *
          ((CantorDyadicGroup.rademacher (r + m) (x + t) : ℂ) -
            (CantorDyadicGroup.rademacher (r + m) x : ℂ))‖ ≤
        2 * (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ r := by
      intro r
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hrad_diff :
          ‖(CantorDyadicGroup.rademacher (r + m) (x + t) : ℂ) -
            (CantorDyadicGroup.rademacher (r + m) x : ℂ)‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        simp [Complex.norm_real, Real.norm_eq_abs, CantorDyadicGroup.abs_rademacher]
        norm_num
      calc
        (2 : ℝ)⁻¹ ^ (r + m) *
            ‖(CantorDyadicGroup.rademacher (r + m) (x + t) : ℂ) -
              (CantorDyadicGroup.rademacher (r + m) x : ℂ)‖
            ≤ (2 : ℝ)⁻¹ ^ (r + m) * 2 :=
              mul_le_mul_of_nonneg_left hrad_diff (by positivity)
        _ = 2 * (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ r := by
              rw [pow_add]
              ring
    have hnorm_sum :
        Summable fun r : ℕ ↦
          ‖((2 : ℝ)⁻¹ ^ (r + m) : ℂ) *
            ((CantorDyadicGroup.rademacher (r + m) (x + t) : ℂ) -
              (CantorDyadicGroup.rademacher (r + m) x : ℂ))‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hdom_sum
    rw [hsub_tsum]
    calc
      ‖∑' r : ℕ, ((2 : ℝ)⁻¹ ^ (r + m) : ℂ) *
          ((CantorDyadicGroup.rademacher (r + m) (x + t) : ℂ) -
            (CantorDyadicGroup.rademacher (r + m) x : ℂ))‖
          ≤ ∑' r : ℕ,
              ‖((2 : ℝ)⁻¹ ^ (r + m) : ℂ) *
                ((CantorDyadicGroup.rademacher (r + m) (x + t) : ℂ) -
                  (CantorDyadicGroup.rademacher (r + m) x : ℂ))‖ :=
            norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' r : ℕ, 2 * (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ r :=
            hnorm_sum.tsum_le_tsum hterm_le hdom_sum
      _ = 2 * (2 : ℝ)⁻¹ ^ m * ∑' r : ℕ, (2 : ℝ)⁻¹ ^ r := tsum_mul_left
      _ = 2 * (2 : ℝ)⁻¹ ^ m * 2 := by
            rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
            norm_num
      _ = 8 * (2 : ℝ)⁻¹ ^ (m + 1) := by
            rw [pow_succ']
            ring
      _ ≤ 8 * δ := by linarith

/-- `dyadicRademacherSeries` belongs to the Walsh–Lipschitz class `Lip(1, p, G)` for every
`1 ≤ p ≤ ∞`. -/
theorem inWalshLipschitz_dyadicRademacherSeries {p : ℝ≥0∞} (_hp : 1 ≤ p) :
    InWalshLipschitz 1 p dyadicRademacherSeries := by
  rw [inWalshLipschitz_iff]
  refine ⟨zero_lt_one, isLpFunc_dyadicRademacherSeries p, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨8, ?_⟩
  rw [eventually_nhdsWithin_iff]
  refine Filter.Eventually.of_forall fun δ hδ ↦ ?_
  have hδ_pos : 0 < δ := Set.mem_Ioi.mp hδ
  have hmod_le : modulusOfContinuity p dyadicRademacherSeries δ ≤ 8 * δ := by
    rw [modulusOfContinuity_def]
    refine csSup_le ⟨0, ⟨0, by simpa using hδ_pos, ?_⟩⟩ ?_
    · simp [show (fun _ : CantorDyadicGroup ↦ (0 : ℂ)) = 0 from rfl]
    · rintro r ⟨t, ht, rfl⟩
      rcases eq_or_ne p ⊤ with rfl | htop
      · rw [lpNorm_top]
        exact ciSup_le fun x ↦ norm_dyadicRademacherSeries_sub_le_eight_mul hδ_pos ht x
      · rw [lpNorm_of_ne_top htop]
        have hmeas : AEStronglyMeasurable
            (fun x ↦ dyadicRademacherSeries (x + t) - dyadicRademacherSeries x)
            CantorDyadicGroup.haar :=
          ((continuous_dyadicRademacherSeries.comp (continuous_add_const t)).sub
            continuous_dyadicRademacherSeries).aestronglyMeasurable
        have hbound := eLpNorm_le_of_ae_bound (p := p) hmeas
          (Filter.Eventually.of_forall fun x ↦
            norm_dyadicRademacherSeries_sub_le_eight_mul hδ_pos ht x)
        have huniv : CantorDyadicGroup.haar Set.univ = 1 := measure_univ
        rw [huniv, ENNReal.one_rpow, one_mul] at hbound
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
  have hmod_nn : 0 ≤ modulusOfContinuity p dyadicRademacherSeries δ :=
    modulusOfContinuity_nonneg p dyadicRademacherSeries δ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hmod_nn,
    abs_of_nonneg (Real.rpow_nonneg hδ_pos.le 1), Real.rpow_one]
  exact hmod_le

/-- Strict positivity of the `L_p` modulus of continuity of `dyadicRademacherSeries` at every
dyadic scale `2^{-n}` (`1 ≤ p ≤ ∞`). -/
theorem pos_modulusOfContinuity_dyadicRademacherSeries {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) :
    0 < modulusOfContinuity p dyadicRademacherSeries ((2 : ℝ)⁻¹ ^ n) := by
  let t₀ : CantorDyadicGroup := CantorDyadicGroup.ofSeq (fun i ↦ if i = n then 1 else 0)
  have ht₀_dist : dist t₀ 0 < (2 : ℝ)⁻¹ ^ n := by
    rw [CantorDyadicGroup.dist_eq]
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    have hterm : ∀ i : ℕ,
        (2 : ℝ)⁻¹ ^ (i + 1) *
            |((t₀ i).val : ℝ) - (((0 : CantorDyadicGroup) i).val : ℝ)| =
          if i = n then (2 : ℝ)⁻¹ ^ (n + 1) else 0 := by
      intro i
      by_cases hin : i = n
      · subst hin
        simp [t₀, CantorDyadicGroup.ofSeq_apply, hv1]
      · simp [t₀, CantorDyadicGroup.ofSeq_apply, hin]
    simp_rw [hterm]
    rw [tsum_ite_eq n (fun _ ↦ (2 : ℝ)⁻¹ ^ (n + 1)), pow_succ']
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
    linarith
  have hdiff_eq : ∀ x : CantorDyadicGroup,
      dyadicRademacherSeries (x + t₀) - dyadicRademacherSeries x =
        (-2 : ℂ) * ((2 : ℝ)⁻¹ ^ n : ℂ) * (CantorDyadicGroup.rademacher n x : ℂ) := by
    intro x
    rw [dyadicRademacherSeries, dyadicRademacherSeries,
      ← (summable_dyadicRademacherTerm (x + t₀)).tsum_sub (summable_dyadicRademacherTerm x)]
    have hterm : ∀ j : ℕ,
        ((2 : ℝ)⁻¹ ^ j : ℂ) * (CantorDyadicGroup.rademacher j (x + t₀) : ℂ) -
          ((2 : ℝ)⁻¹ ^ j : ℂ) * (CantorDyadicGroup.rademacher j x : ℂ) =
        if j = n then (-2 : ℂ) * ((2 : ℝ)⁻¹ ^ n : ℂ) * (CantorDyadicGroup.rademacher n x : ℂ)
        else 0 := by
      intro j
      by_cases hjn : j = n
      · subst hjn
        have hv1 : (1 : ZMod 2).val = 1 := rfl
        have hrad_n : CantorDyadicGroup.rademacher j (x + t₀) =
            -CantorDyadicGroup.rademacher j x := by
          rw [CantorDyadicGroup.rademacher_add, CantorDyadicGroup.rademacher_eq_neg_one_pow j t₀]
          simp [t₀, CantorDyadicGroup.ofSeq_apply, hv1]
        simp only [↓reduceIte, hrad_n, Complex.ofReal_neg]
        ring
      · have hrad_j : CantorDyadicGroup.rademacher j (x + t₀) =
            CantorDyadicGroup.rademacher j x := by
          rw [CantorDyadicGroup.rademacher_add, CantorDyadicGroup.rademacher_eq_neg_one_pow j t₀]
          simp [t₀, CantorDyadicGroup.ofSeq_apply, hjn]
        simp [hjn, hrad_j]
    simp_rw [hterm]
    exact tsum_ite_eq n _
  have hnorm_const : ∀ x : CantorDyadicGroup,
      ‖dyadicRademacherSeries (x + t₀) - dyadicRademacherSeries x‖ = 2 * (2 : ℝ)⁻¹ ^ n := by
    intro x
    rw [hdiff_eq x, norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Complex.norm_real, Real.norm_eq_abs,
      CantorDyadicGroup.abs_rademacher, mul_one]
    have hneg2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
    rw [hneg2]
  have hlp_eq :
      lpNorm p (fun x ↦ dyadicRademacherSeries (x + t₀) - dyadicRademacherSeries x) =
        2 * (2 : ℝ)⁻¹ ^ n := by
    rcases eq_or_ne p ⊤ with rfl | htop
    · rw [lpNorm_top]
      simp_rw [hnorm_const]
      exact ciSup_const
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      have hmeas : AEStronglyMeasurable
          (fun x ↦ dyadicRademacherSeries (x + t₀) - dyadicRademacherSeries x)
          CantorDyadicGroup.haar :=
        ((continuous_dyadicRademacherSeries.comp (continuous_add_const t₀)).sub
          continuous_dyadicRademacherSeries).aestronglyMeasurable
      have heq_eLp :
          eLpNorm (fun x ↦ dyadicRademacherSeries (x + t₀) - dyadicRademacherSeries x)
            p CantorDyadicGroup.haar =
          eLpNorm (fun _ : CantorDyadicGroup ↦ (2 * (2 : ℝ)⁻¹ ^ n : ℝ))
            p CantorDyadicGroup.haar :=
        eLpNorm_congr_norm_ae hmeas aestronglyMeasurable_const
          (Filter.Eventually.of_forall fun x ↦ by
            rw [hnorm_const x, Real.norm_of_nonneg (by positivity)])
      rw [lpNorm_of_ne_top htop, heq_eLp,
        eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero CantorDyadicGroup.haar)]
      simp
  have hle := lpNorm_translate_sub_le_modulusOfContinuity
    (isLpFunc_dyadicRademacherSeries p) ht₀_dist
  have hpos : (0 : ℝ) < 2 * (2 : ℝ)⁻¹ ^ n := by positivity
  linarith

/-- Lower-triangular ramp weight matrix `T` whose row `[2^n, 2^{n+1}-1]` is strictly increasing,
nonnegative, sums to `1`, and satisfies `T (2^{n+1}-1) (2^{n+1}-1) = O(1 / (2^{n+1} - 1))`. -/
noncomputable def dyadicRampMatrix (k m : ℕ) : ℝ :=
  if k ≤ m then
    let L : ℕ := (m + 1) / 2
    (2 * (k + 1 : ℝ)) / ((L : ℝ) * (3 * (L : ℝ) + 1))
  else 0

/-- Lower-triangular dyadic block-averaging weight matrix `T` whose row `[2^n, 2^{n+1}-1]` is
constant (hence non-increasing), nonnegative, and sums to `1`. -/
noncomputable def dyadicBlockAvgMatrix (k m : ℕ) : ℝ :=
  if k ≤ m then (2 : ℝ) / ((m + 1 : ℕ) : ℝ) else 0

/-- `dyadicRampMatrix` is lower triangular (`T i j = 0` for `j < i`). -/
theorem isLowerTriangularMatrix_dyadicRampMatrix :
    IsLowerTriangularMatrix dyadicRampMatrix := by
  rw [isLowerTriangularMatrix_def]
  intro i j hij
  simp [dyadicRampMatrix, not_le.mpr hij]

/-- `dyadicBlockAvgMatrix` is lower triangular (`T i j = 0` for `j < i`). -/
theorem isLowerTriangularMatrix_dyadicBlockAvgMatrix :
    IsLowerTriangularMatrix dyadicBlockAvgMatrix := by
  rw [isLowerTriangularMatrix_def]
  intro i j hij
  simp [dyadicBlockAvgMatrix, not_le.mpr hij]

private theorem two_mul_sum_range_add_one (N : ℕ) :
    2 * ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem dyadicRampMatrix_apply_of_le (k n : ℕ) (hk : k ≤ 2 ^ (n + 1) - 1) :
    dyadicRampMatrix k (2 ^ (n + 1) - 1) =
      (2 * (k + 1 : ℝ)) / (((2 ^ n : ℕ) : ℝ) * (3 * ((2 ^ n : ℕ) : ℝ) + 1)) := by
  have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  have hL : (2 ^ (n + 1) - 1 + 1) / 2 = 2 ^ n := by
    rw [Nat.sub_add_cancel hpos, pow_succ', Nat.mul_div_right _ (by norm_num)]
  simp [dyadicRampMatrix, hk, hL]

private theorem dyadicRampMatrix_nonneg :
    ∀ n ≥ 1, ∀ k ∈ Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1),
      0 ≤ dyadicRampMatrix k (2 ^ (n + 1) - 1) := by
  intro _ _ k _
  dsimp only [dyadicRampMatrix]
  split_ifs <;> positivity

private theorem dyadicRampMatrix_sum :
    ∀ n ≥ 1, ∑ k ∈ Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1),
      dyadicRampMatrix k (2 ^ (n + 1) - 1) = 1 := by
  intro n _
  rw [← sum_range_two_pow_eq_sum_Icc]
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2n1 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  have hterm : ∀ j ∈ Finset.range (2 ^ n),
      dyadicRampMatrix (2 ^ n + j) (2 ^ (n + 1) - 1) =
        (2 * (((2 ^ n + j : ℕ) : ℝ) + 1)) /
          (((2 ^ n : ℕ) : ℝ) * (3 * ((2 ^ n : ℕ) : ℝ) + 1)) := by
    intro j hj
    have hj_lt := Finset.mem_range.mp hj
    exact dyadicRampMatrix_apply_of_le (2 ^ n + j) n (by omega)
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hnum :
      (∑ j ∈ Finset.range (2 ^ n), 2 * (((2 ^ n + j : ℕ) : ℝ) + 1)) =
        ((2 ^ n : ℕ) : ℝ) * (3 * ((2 ^ n : ℕ) : ℝ) + 1) := by
    have hsplit :
        (∑ j ∈ Finset.range (2 ^ n), 2 * (((2 ^ n + j : ℕ) : ℝ) + 1)) =
          (∑ _ ∈ Finset.range (2 ^ n), 2 * ((2 ^ n : ℕ) : ℝ)) +
            2 * ∑ j ∈ Finset.range (2 ^ n), ((j + 1 : ℕ) : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast
      ring
    rw [hsplit, Finset.sum_const, Finset.card_range, nsmul_eq_mul, two_mul_sum_range_add_one]
    ring
  have hden_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) * (3 * ((2 ^ n : ℕ) : ℝ) + 1) := by positivity
  rw [hnum, div_self hden_pos.ne']

/-- `dyadicRampMatrix` is strictly increasing along row `[2^n, 2^{n+1}-1]` for every `n ≥ 1`. -/
theorem strictMonoOn_dyadicRampMatrix_row {n : ℕ} (_hn : 1 ≤ n) :
    StrictMonoOn (fun k ↦ dyadicRampMatrix k (2 ^ (n + 1) - 1))
      (Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1)) := by
  intro a ha b hb hab
  dsimp only
  rw [dyadicRampMatrix_apply_of_le a n (Finset.mem_Icc.mp ha).2,
    dyadicRampMatrix_apply_of_le b n (Finset.mem_Icc.mp hb).2]
  have hden_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) * (3 * ((2 ^ n : ℕ) : ℝ) + 1) := by positivity
  gcongr

private theorem dyadicRampMatrix_diag_isBigO :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ dyadicRampMatrix (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1))
      (fun n : ℕ ↦ ((2 ^ (n + 1) - 1 : ℕ) : ℝ)⁻¹) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hpos1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  have h2n : 2 ≤ 2 ^ n := by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) hn
    simpa using this
  have h2n1 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  have hM_pos : (0 : ℝ) < ((2 ^ (n + 1) - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 2 ^ (n + 1) - 1)
  have hdiag :
      dyadicRampMatrix (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1) =
        4 / (3 * ((2 ^ n : ℕ) : ℝ) + 1) := by
    rw [dyadicRampMatrix_apply_of_le _ n le_rfl]
    have hnum : (2 * (((2 ^ (n + 1) - 1 : ℕ) : ℝ) + 1)) = 4 * ((2 ^ n : ℕ) : ℝ) := by
      rw [Nat.cast_sub hpos1, h2n1]
      push_cast
      ring
    have hL_ne : (((2 ^ n : ℕ) : ℝ)) ≠ 0 := by positivity
    rw [hnum]
    field_simp [hL_ne]
  have hle_den : ((2 ^ (n + 1) - 1 : ℕ) : ℝ) ≤ 3 * ((2 ^ n : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : 2 ^ (n + 1) - 1 ≤ 3 * 2 ^ n + 1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiag,
    abs_of_nonneg (by positivity), abs_of_nonneg (inv_nonneg.mpr hM_pos.le)]
  rw [div_le_iff₀ (by positivity)]
  calc
    (4 : ℝ) = 4 * (((2 ^ (n + 1) - 1 : ℕ) : ℝ)⁻¹ * ((2 ^ (n + 1) - 1 : ℕ) : ℝ)) := by
      rw [inv_mul_cancel₀ hM_pos.ne', mul_one]
    _ = (4 * ((2 ^ (n + 1) - 1 : ℕ) : ℝ)⁻¹) * ((2 ^ (n + 1) - 1 : ℕ) : ℝ) := by ring
    _ ≤ (4 * ((2 ^ (n + 1) - 1 : ℕ) : ℝ)⁻¹) * (3 * ((2 ^ n : ℕ) : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hle_den (by positivity)

private theorem dyadicBlockAvgMatrix_nonneg :
    ∀ n ≥ 1, ∀ k ∈ Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1),
      0 ≤ dyadicBlockAvgMatrix k (2 ^ (n + 1) - 1) := by
  intro _ _ k _
  dsimp only [dyadicBlockAvgMatrix]
  split_ifs <;> positivity

private theorem dyadicBlockAvgMatrix_sum :
    ∀ n ≥ 1, ∑ k ∈ Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1),
      dyadicBlockAvgMatrix k (2 ^ (n + 1) - 1) = 1 := by
  intro n _
  have h2n1 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hcard : (Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1)).card = 2 ^ n := by
    rw [Nat.card_Icc]
    omega
  have hval : ∀ k ∈ Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1),
      dyadicBlockAvgMatrix k (2 ^ (n + 1) - 1) = ((2 ^ n : ℕ) : ℝ)⁻¹ := by
    intro k hk
    simp only [dyadicBlockAvgMatrix, (Finset.mem_Icc.mp hk).2, ↓reduceIte]
    have hcast : (((2 ^ (n + 1) - 1) + 1 : ℕ) : ℝ) = 2 * ((2 ^ n : ℕ) : ℝ) := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ (n + 1)), h2n1]
      push_cast
      ring
    rw [hcast]
    have hne : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, hcard, nsmul_eq_mul]
  have hne : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
  exact mul_inv_cancel₀ hne

private theorem dyadicBlockAvgMatrix_antitone :
    ∀ n ≥ 1, AntitoneOn (fun k ↦ dyadicBlockAvgMatrix k (2 ^ (n + 1) - 1))
      (Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1)) := by
  intro _ _ a ha b hb _
  simp [dyadicBlockAvgMatrix, (Finset.mem_Icc.mp ha).2, (Finset.mem_Icc.mp hb).2]

/-- Joint-hypothesis non-vacuity witness for Theorem 1(a) on the strictly increasing ramp matrix
`dyadicRampMatrix` and `dyadicRademacherSeries` (`1 ≤ p ≤ ∞`). -/
theorem witness_thm_main_case_a {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ c : ℝ, 0 < c ∧ ∀ n ≥ 1,
      lpNorm p (fun x ↦
        matrixValleePoussinMean dyadicRampMatrix (2 ^ n) (2 ^ (n + 1) - 1)
          dyadicRademacherSeries x - dyadicRademacherSeries x) ≤
        c * modulusOfContinuity p dyadicRademacherSeries ((2 : ℝ)⁻¹ ^ n) :=
  norm_matrixValleePoussinMean_sub_le_of_monotoneOn dyadicRampMatrix hp
    (isLpFunc_dyadicRademacherSeries p) dyadicRampMatrix_nonneg dyadicRampMatrix_sum
    (fun _ hn ↦ (strictMonoOn_dyadicRampMatrix_row hn).monotoneOn) dyadicRampMatrix_diag_isBigO

/-- Joint-hypothesis non-vacuity witness for Theorem 1(b) and Remark 2 on the block-averaging
matrix `dyadicBlockAvgMatrix` and `dyadicRademacherSeries` (`1 ≤ p ≤ ∞`). -/
theorem witness_thm_main_case_b {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∀ n ≥ 1,
      lpNorm p (fun x ↦
        matrixValleePoussinMean dyadicBlockAvgMatrix (2 ^ n) (2 ^ (n + 1) - 1)
          dyadicRademacherSeries x - dyadicRademacherSeries x) ≤
        (47 / 30 : ℝ) * modulusOfContinuity p dyadicRademacherSeries ((2 : ℝ)⁻¹ ^ n) :=
  norm_matrixValleePoussinMean_sub_le_forty_seven_div_thirty dyadicBlockAvgMatrix hp
    (isLpFunc_dyadicRademacherSeries p) dyadicBlockAvgMatrix_nonneg dyadicBlockAvgMatrix_sum
    dyadicBlockAvgMatrix_antitone

/-- Joint-hypothesis non-vacuity witness for Corollary 1 on `dyadicRampMatrix`
and `dyadicRademacherSeries ∈ Lip(1, p, G)` (`1 ≤ p ≤ ∞`). -/
theorem witness_corollary_lipschitz {p : ℝ≥0∞} (hp : 1 ≤ p) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ lpNorm p (fun x ↦
        matrixValleePoussinMean dyadicRampMatrix (2 ^ n) (2 ^ (n + 1) - 1)
          dyadicRademacherSeries x - dyadicRademacherSeries x))
      (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℝ) * 1)) :=
  isBigO_norm_matrixValleePoussinMean_sub_of_inWalshLipschitz dyadicRampMatrix hp
    (inWalshLipschitz_dyadicRademacherSeries hp) dyadicRampMatrix_nonneg dyadicRampMatrix_sum
    (Or.inl ⟨fun _ hn ↦ (strictMonoOn_dyadicRampMatrix_row hn).monotoneOn,
      dyadicRampMatrix_diag_isBigO⟩)

end Papers.arxiv_2304_06003
