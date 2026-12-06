module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Biljana Vojvodić, Nebojša Djurić, and
Vladimir Vladičić, "On recovering Dirac operators with two delays", arXiv:2308.08439 (v1),
https://arxiv.org/abs/2308.08439. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2308_08439.RoucheZeroCount

/-!
# Eigenvalue Localization and Full Spectrum Enumeration for Two-Delay Dirac Operators

This module formalizes the eigenvalue localization and global multiplicity enumeration parts of
Theorem 2.1 (lines 288–301 of `DiracTwoDelays.tex`) in `arXiv:2308.08439v1`
(under standard Lean axioms).

## Main declarations

* `exists_unique_eigenvalue_near_lattice`: existence, uniqueness in $B(n - j / 2, 1 / 4)$, and
  convergence $\lambda_{n,j}^m - (n - j / 2) \to 0$ as $|n| \to \infty$.
* `latticeWindow`, `exists_eigenvalue_enumeration`: global indexing of all zeros of
  $\Delta_j^m(\lambda)$ with exact multiplicity by $n \in \mathbb{Z}$.

## Source correspondence

* Section 2 (Theorem 2.1, lines 288–301 of `DiracTwoDelays.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_08439

/-- **Theorem 2.1 (lines 288–301, existence and localization)**:
for $\pi / 3 \le a_1 \le a_2 < \pi$ and $j \in \mathrm{Fin}\, 2$, for all sufficiently large
$|n| \in \mathbb{Z}$, the characteristic function $\Delta_j^m(\lambda)$ has a unique zero
$\lambda_{n,j}^m$ inside the open disk $B(n - j / 2, 1 / 4)$ (which equals $B(n + (1 - (j + 1)) / 2,
1 / 4)$ for 0-indexed $j$), and $\lambda_{n,j}^m - (n - j / 2) \to 0$ as $|n| \to \infty$. -/
theorem exists_unique_eigenvalue_near_lattice
    {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q) (m j : Fin 2) :
    (∀ᶠ n : ℤ in Filter.cocompact ℤ,
      ∃! lam ∈ Metric.ball (((n : ℝ) - (j : ℝ) / 2 : ℝ) : ℂ) (1 / 4),
        charFun P Q a₁ a₂ m j lam = 0) ∧
    ∃ lam : ℤ → ℂ,
      (∀ᶠ n : ℤ in Filter.cocompact ℤ,
        lam n ∈ Metric.ball (((n : ℝ) - (j : ℝ) / 2 : ℝ) : ℂ) (1 / 4) ∧
        charFun P Q a₁ a₂ m j (lam n) = 0) ∧
      Filter.Tendsto (fun n : ℤ ↦ lam n - (((n : ℝ) - (j : ℝ) / 2 : ℝ) : ℂ))
        (Filter.cocompact ℤ) (nhds 0) := by
  classical
  have h_ball_r : ∀ r : ℝ, 0 < r → r ≤ 1 / 4 → ∀ᶠ n : ℤ in Filter.cocompact ℤ,
      ∃! lam ∈ Metric.ball (latticePoint n j) r, charFun P Q a₁ a₂ m j lam = 0 := by
    intro r hr0 hr4
    obtain ⟨X, hX0, hX⟩ := eventually_norm_charFun_sub_lt_strip
      ha₁ ha₁₂ ha₂pi hP hQ m j zero_le_one hr0
    rw [Filter.eventually_iff, Filter.mem_cocompact]
    refine ⟨Finset.Icc (-⌈X⌉₊ - 2 : ℤ) (⌈X⌉₊ + 2 : ℤ),
      (Finset.Icc (-⌈X⌉₊ - 2 : ℤ) (⌈X⌉₊ + 2 : ℤ)).finite_toSet.isCompact, fun n hn ↦ ?_⟩
    rw [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    have hX_le : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
    have hn_abs : X + 2 ≤ |(n : ℝ)| := by
      rcases hn with hlt | hgt
      · have h1 : (n : ℝ) + (⌈X⌉₊ : ℝ) + 3 ≤ 0 := by
          exact_mod_cast (show n + (⌈X⌉₊ : ℤ) + 3 ≤ 0 by omega)
        rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) ⌈X⌉₊])]; linarith
      · have h1 : (⌈X⌉₊ : ℝ) + 3 ≤ (n : ℝ) := by
          exact_mod_cast (show ((⌈X⌉₊ + 3 : ℕ) : ℤ) ≤ n by omega)
        rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ⌈X⌉₊])]; linarith
    refine exists_unique_zero_ball_of_rouche'
      (differentiable_unperturbedCharFun j)
      (differentiable_charFun ha₁ ha₁₂ ha₂pi hP hQ m j) hr0
      (fun z hz ↦ ?_)
      (Metric.mem_ball_self hr0)
      (unperturbedCharFun_latticePoint_eq_zero n j)
      (deriv_unperturbedCharFun_latticePoint_ne_zero n j)
      (fun w hw_mem hw_zero ↦
        unperturbedCharFun_unique_zero_ball n j (hr4.trans (by norm_num)) hw_mem hw_zero)
    have hz_dist : ‖z - latticePoint n j‖ = r := by simpa [dist_eq_norm] using hz
    have hlp_im : (latticePoint n j).im = 0 := by simp [latticePoint_def]
    have hlp_re : (latticePoint n j).re = (n : ℝ) - (j : ℝ) / 2 := by simp [latticePoint_def]
    have hj_le : (j : ℝ) ≤ 1 := by fin_cases j <;> norm_num
    have hz_im : |z.im| ≤ 1 := by
      have h1 : |z.im| = |(z - latticePoint n j).im| := by simp [hlp_im]
      rw [h1]
      exact (Complex.abs_im_le_norm _).trans (by linarith)
    have hz_re : X ≤ |z.re| := by
      have h1 : |z.re - (latticePoint n j).re| ≤ ‖z - latticePoint n j‖ := by
        simpa using Complex.abs_re_le_norm (z - latticePoint n j)
      rw [hz_dist, hlp_re] at h1
      have h2 : |(n : ℝ)| ≤ |z.re| + |z.re - ((n : ℝ) - (j : ℝ) / 2)| + |(j : ℝ) / 2| := by
        have htri : (n : ℝ) = z.re - (z.re - ((n : ℝ) - (j : ℝ) / 2)) + (j : ℝ) / 2 := by ring
        calc |(n : ℝ)| = |z.re - (z.re - ((n : ℝ) - (j : ℝ) / 2)) + (j : ℝ) / 2| :=
              congr_arg abs htri
          _ ≤ |z.re - (z.re - ((n : ℝ) - (j : ℝ) / 2))| + |(j : ℝ) / 2| := abs_add_le _ _
          _ ≤ |z.re| + |z.re - ((n : ℝ) - (j : ℝ) / 2)| + |(j : ℝ) / 2| := by
              gcongr; exact abs_sub _ _
      have hj2 : |(j : ℝ) / 2| ≤ 1 / 2 := by
        rw [abs_of_nonneg (by positivity)]; linarith
      linarith
    calc ‖charFun P Q a₁ a₂ m j z - unperturbedCharFun j z‖
        < r := hX z hz_im hz_re
      _ ≤ ‖unperturbedCharFun j z‖ :=
          r_le_norm_unperturbedCharFun_sphere n j (hr4.trans (by norm_num)) hz
  have h_quarter := h_ball_r (1 / 4) (by norm_num) le_rfl
  refine ⟨h_quarter, ?_⟩
  let lam : ℤ → ℂ := fun n ↦
    if h : ∃ lam ∈ Metric.ball (latticePoint n j) (1 / 4), charFun P Q a₁ a₂ m j lam = 0 then
      h.choose
    else
      latticePoint n j
  refine ⟨lam, ?_, ?_⟩
  · refine h_quarter.mono fun n hn ↦ ?_
    obtain ⟨w, ⟨hw_mem, hw_zero⟩, _⟩ := hn
    have hex : ∃ u ∈ Metric.ball (latticePoint n j) (1 / 4), charFun P Q a₁ a₂ m j u = 0 :=
      ⟨w, hw_mem, hw_zero⟩
    have hspec := hex.choose_spec
    have hlam_eq : lam n = hex.choose := by simp only [lam]; split_ifs; rfl
    rw [hlam_eq]
    exact ⟨hspec.1, hspec.2⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    let r : ℝ := min (ε / 2) (1 / 4)
    have hr0 : 0 < r := lt_min (half_pos hε) (by norm_num)
    have hr4 : r ≤ 1 / 4 := min_le_right _ _
    refine (h_quarter.and (h_ball_r r hr0 hr4)).mono fun n ⟨hn4, hnr⟩ ↦ ?_
    obtain ⟨w4, ⟨hw4_mem, hw4_zero⟩, hw4_uniq⟩ := hn4
    obtain ⟨wr, ⟨hwr_mem, hwr_zero⟩, _⟩ := hnr
    have hex : ∃ u ∈ Metric.ball (latticePoint n j) (1 / 4), charFun P Q a₁ a₂ m j u = 0 :=
      ⟨w4, hw4_mem, hw4_zero⟩
    have hlam_eq : lam n = hex.choose := by simp only [lam]; split_ifs; rfl
    have hwr_in_4 : wr ∈ Metric.ball (latticePoint n j) (1 / 4) :=
      Metric.ball_subset_ball hr4 hwr_mem
    have h_eq1 : hex.choose = w4 := hw4_uniq hex.choose ⟨hex.choose_spec.1, hex.choose_spec.2⟩
    have h_eq2 : wr = w4 := hw4_uniq wr ⟨hwr_in_4, hwr_zero⟩
    have hdist_r : dist (lam n) (latticePoint n j) < r := by
      rw [hlam_eq, h_eq1, ← h_eq2]
      exact hwr_mem
    rw [dist_zero_right, ← dist_eq_norm]
    exact lt_of_lt_of_le hdist_r (le_trans (min_le_left _ _) (by linarith))

/-- Finite integer index window $\{n \in \mathbb{Z} : -N + j \le n \le N\}$ enumerating the
unperturbed eigenvalues inside $B(0, N + (1 - j) / 2)$. -/
def latticeWindow (N : ℕ) (j : Fin 2) : Finset ℤ :=
  Fin.cases (Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun _ ↦ Finset.Icc (-(N : ℤ) + 1) (N : ℤ)) j

/-- Specialization of `latticeWindow` at `j = 0`: `Finset.Icc (-N : ℤ) N`. -/
theorem latticeWindow_zero (N : ℕ) :
    latticeWindow N 0 = Finset.Icc (-(N : ℤ)) (N : ℤ) := by
  simp [latticeWindow]

/-- Specialization of `latticeWindow` at `j = 1`: `Finset.Icc (-N + 1 : ℤ) N`. -/
theorem latticeWindow_one (N : ℕ) :
    latticeWindow N 1 = Finset.Icc (-(N : ℤ) + 1) (N : ℤ) := by
  simp [latticeWindow]; rfl

private lemma card_latticeWindow (N : ℕ) (j : Fin 2) :
    (latticeWindow N j).card = 2 * N + (1 - j.val) := by
  fin_cases j
  · simp [latticeWindow_zero, Int.card_Icc]; omega
  · simp [latticeWindow_one, Int.card_Icc]; omega

private lemma complex_sin_mul_pi_eq_zero_iff {w : ℂ} :
    Complex.sin (w * Real.pi) = 0 ↔ ∃ k : ℤ, w = latticePoint k 0 := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have harg : w * (Real.pi : ℂ) =
        ((w.re * Real.pi : ℝ) : ℂ) + ((w.im * Real.pi : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [harg, Complex.sin_add_mul_I] at h0
    have hre := congr_arg Complex.re h0
    have him := congr_arg Complex.im h0
    simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re,
      Complex.zero_im] at hre him
    have hre' : Real.sin (w.re * Real.pi) * Real.cosh (w.im * Real.pi) = 0 := by linarith
    have him' : Real.cos (w.re * Real.pi) * Real.sinh (w.im * Real.pi) = 0 := by linarith
    have hcosh_ne : Real.cosh (w.im * Real.pi) ≠ 0 := (Real.cosh_pos _).ne'
    have hsin_re : Real.sin (w.re * Real.pi) = 0 := (mul_eq_zero.mp hre').resolve_right hcosh_ne
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_re
    have hw_re : w.re = (k : ℝ) := mul_right_cancel₀ Real.pi_ne_zero hk.symm
    have hcos_ne : Real.cos (w.re * Real.pi) ≠ 0 := by
      rw [hw_re, Real.cos_int_mul_pi]
      exact zpow_ne_zero k (by norm_num)
    have hsinh_im : Real.sinh (w.im * Real.pi) = 0 := (mul_eq_zero.mp him').resolve_left hcos_ne
    have hw_im : w.im = 0 := by
      rw [Real.sinh_eq, div_eq_zero_iff] at hsinh_im
      have hsub0 : Real.exp (w.im * Real.pi) - Real.exp (-(w.im * Real.pi)) = 0 :=
        hsinh_im.resolve_right (by norm_num)
      have harg_eq : w.im * Real.pi = -(w.im * Real.pi) :=
        Real.exp_injective (sub_eq_zero.mp hsub0)
      have hmul0 : w.im * Real.pi = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_right Real.pi_ne_zero
    refine ⟨k, ?_⟩
    apply Complex.ext <;> simp [latticePoint_def, hw_re, hw_im]
  · rintro ⟨k, rfl⟩
    exact unperturbedCharFun_latticePoint_eq_zero k 0

private lemma finsum_unperturbed_ball (N : ℕ) (j : Fin 2) :
    ∑ᶠ w ∈ Metric.ball (0 : ℂ) ((N : ℝ) + (1 - (j : ℝ)) / 2),
      analyticOrderNatAt (unperturbedCharFun j) w = 2 * N + (1 - j.val) := by
  let S : Finset ℂ := (latticeWindow N j).image (fun n : ℤ ↦ latticePoint n j)
  have hS_inj : Set.InjOn (fun n : ℤ ↦ latticePoint n j) (latticeWindow N j) := by
    intro a _ b _ hab
    have hre : (a : ℝ) - (j : ℝ) / 2 = (b : ℝ) - (j : ℝ) / 2 := by
      simpa [latticePoint_def] using congr_arg Complex.re hab
    exact Int.cast_injective (add_right_cancel hre)
  have hS_sub : (S : Set ℂ) ⊆ Metric.ball (0 : ℂ) ((N : ℝ) + (1 - (j : ℝ)) / 2) := by
    intro w hw
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hw
    rw [Metric.mem_ball, dist_zero_right]
    fin_cases j
    · change n ∈ latticeWindow N 0 at hn
      rw [latticeWindow_zero, Finset.mem_Icc] at hn
      have hn_le : |(n : ℝ)| ≤ (N : ℝ) :=
        abs_le.mpr ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩
      simpa [latticePoint_def] using lt_of_le_of_lt hn_le (by linarith)
    · change n ∈ latticeWindow N 1 at hn
      change ‖latticePoint n 1‖ < (N : ℝ) + (1 - ((1 : Fin 2) : ℝ)) / 2
      rw [latticeWindow_one, Finset.mem_Icc] at hn
      have hn1 : -(N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn.1
      have hn2 : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn.2
      have habs : |(n : ℝ) - 1 / 2| ≤ (N : ℝ) - 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hlp : ‖latticePoint n 1‖ = |(n : ℝ) - 1 / 2| := by
        rw [latticePoint_def, Complex.norm_real, Real.norm_eq_abs]; norm_num
      rw [hlp]
      norm_num
      linarith
  have hS_eq : ∀ w ∈ Metric.ball (0 : ℂ) ((N : ℝ) + (1 - (j : ℝ)) / 2),
      w ∉ S → analyticOrderNatAt (unperturbedCharFun j) w = 0 := by
    intro w hw hw_not
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hw_ne : unperturbedCharFun j w ≠ 0 := by
      intro hzero
      apply hw_not
      rw [Finset.mem_image]
      fin_cases j
      · change unperturbedCharFun 0 w = 0 at hzero
        rw [unperturbedCharFun_zero, complex_sin_mul_pi_eq_zero_iff] at hzero
        obtain ⟨k, hw_eq⟩ := hzero
        refine ⟨k, ?_, hw_eq.symm⟩
        change k ∈ latticeWindow N 0
        rw [latticeWindow_zero, Finset.mem_Icc]
        rw [hw_eq] at hw
        have hk_lt : |(k : ℝ)| < (N : ℝ) + 1 / 2 := by simpa [latticePoint_def] using hw
        rw [abs_lt] at hk_lt
        have hk1 : -(N : ℤ) - 1 < k := by exact_mod_cast (show -(N : ℝ) - 1 < (k : ℝ) by linarith)
        have hk2 : k < (N : ℤ) + 1 := by exact_mod_cast (show (k : ℝ) < (N : ℝ) + 1 by linarith)
        omega
      · change unperturbedCharFun 1 w = 0 at hzero
        rw [unperturbedCharFun_one, neg_eq_zero] at hzero
        have hsin0 : Complex.sin ((w + 1 / 2) * Real.pi) = 0 := by
          have harg : (w + 1 / 2) * (Real.pi : ℂ) = w * Real.pi + (Real.pi : ℂ) / 2 := by ring
          rw [harg, Complex.sin_add_pi_div_two, hzero]
        obtain ⟨k, hk⟩ := complex_sin_mul_pi_eq_zero_iff.mp hsin0
        have hw_eq : w = latticePoint k 1 := by
          have h1 : w = latticePoint k 0 - 1 / 2 := eq_sub_of_add_eq hk
          rw [h1]
          simp only [latticePoint_def, Fin.val_zero, CharP.cast_eq_zero, zero_div, sub_zero,
            Fin.val_one', Nat.one_mod, Nat.cast_one]
          push_cast; ring
        refine ⟨k, ?_, hw_eq.symm⟩
        change k ∈ latticeWindow N 1
        rw [latticeWindow_one, Finset.mem_Icc]
        have hw' : ‖w‖ < (N : ℝ) + (1 - ((1 : Fin 2) : ℝ)) / 2 := hw
        rw [hw_eq] at hw'
        have hlp1 : ‖latticePoint k 1‖ = |(k : ℝ) - 1 / 2| := by
          rw [latticePoint_def, Complex.norm_real, Real.norm_eq_abs]; norm_num
        rw [hlp1] at hw'
        norm_num at hw'
        rw [abs_lt] at hw'
        have hk1 : -(N : ℤ) < k := by exact_mod_cast (show -(N : ℝ) < (k : ℝ) by linarith)
        have hk2 : k < (N : ℤ) + 1 := by exact_mod_cast (show (k : ℝ) < (N : ℝ) + 1 by linarith)
        omega
    simp [analyticOrderNatAt, analyticOrderAt_eq_zero.2 (.inr hw_ne)]
  rw [finsum_mem_eq_sum_of_subset (t := S) _
    (fun w hw ↦ by by_contra hwS; exact hw.2 (hS_eq w hw.1 hwS)) hS_sub,
    Finset.sum_image hS_inj]
  have h_one : ∀ n ∈ latticeWindow N j,
      analyticOrderNatAt (unperturbedCharFun j) (latticePoint n j) = 1 := fun n _ ↦
    analyticOrderNatAt_unperturbedCharFun_latticePoint n j
  rw [Finset.sum_congr rfl h_one, Finset.sum_const, smul_eq_mul, mul_one, card_latticeWindow]

/-- **Theorem 2.1 (lines 288–301, full spectrum enumeration with multiplicity)**:
for $\pi / 3 \le a_1 \le a_2 < \pi$ and $j \in \mathrm{Fin}\, 2$, there exists a sequence
$(\lambda_{n,j}^m)_{n \in \mathbb{Z}}$ of zeros of $\Delta_j^m$ such that:
1. for all sufficiently large $|n|$, $\lambda_{n,j}^m$ is the unique zero in
   $B(n - j / 2, 1 / 4)$ and $\lambda_{n,j}^m - (n - j / 2) \to 0$ as $|n| \to \infty$;
2. for all sufficiently large $N \in \mathbb{N}$, the finite window
   $\{n \in \mathbb{Z} : -N + j \le n \le N\}$ enumerates all zeros of $\Delta_j^m$ inside
   $B(0, N + (1 - j) / 2)$ counted with exact multiplicity. -/
theorem exists_eigenvalue_enumeration
    {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q) (m j : Fin 2) :
    ∃ lam : ℤ → ℂ,
      (∀ n : ℤ, charFun P Q a₁ a₂ m j (lam n) = 0) ∧
      (∀ᶠ n : ℤ in Filter.cocompact ℤ,
        lam n ∈ Metric.ball (((n : ℝ) - (j : ℝ) / 2 : ℝ) : ℂ) (1 / 4)) ∧
      Filter.Tendsto (fun n : ℤ ↦ lam n - (((n : ℝ) - (j : ℝ) / 2 : ℝ) : ℂ))
        (Filter.cocompact ℤ) (nhds 0) ∧
      (∀ᶠ N : ℕ in Filter.atTop,
        ∀ w ∈ Metric.ball (0 : ℂ) ((N : ℝ) + (1 - (j : ℝ)) / 2),
          ((latticeWindow N j).filter (fun n ↦ lam n = w)).card =
            analyticOrderNatAt (charFun P Q a₁ a₂ m j) w) := by
  classical
  obtain ⟨h_uniq_ev, lam_tail, h_tail_ev, h_tail_lim⟩ :=
    exists_unique_eigenvalue_near_lattice ha₁ ha₁₂ ha₂pi hP hQ m j
  have h_rouche_ev := eventually_rouche_large_sphere ha₁ ha₁₂ ha₂pi hP hQ m j
  rw [Filter.eventually_iff, Filter.mem_cocompact] at h_uniq_ev h_tail_ev
  obtain ⟨K1, hK1_comp, hK1⟩ := h_uniq_ev
  obtain ⟨K2, hK2_comp, hK2⟩ := h_tail_ev
  rw [Filter.eventually_atTop] at h_rouche_ev
  obtain ⟨N1, hN1⟩ := h_rouche_ev
  obtain ⟨B1, hB1⟩ := (hK1_comp.union hK2_comp).isBounded.subset_closedBall 0
  obtain ⟨N0, hN0⟩ := exists_nat_ge (B1 + 2)
  let N₀ : ℕ := max (max N0 N1) 2
  have hN₀_ge2 : 2 ≤ N₀ := le_max_right _ _
  have hN₀_geN1 : N1 ≤ N₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN₀_geB : B1 + 2 ≤ (N₀ : ℝ) :=
    le_trans hN0 (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_left _ _)))
  have h_outside_win : ∀ N : ℕ, N₀ ≤ N → ∀ n : ℤ, n ∉ latticeWindow N j →
      (∃! u ∈ Metric.ball (latticePoint n j) (1 / 4), charFun P Q a₁ a₂ m j u = 0) ∧
      lam_tail n ∈ Metric.ball (latticePoint n j) (1 / 4) ∧
      charFun P Q a₁ a₂ m j (lam_tail n) = 0 := by
    intro N hN n hn
    have hN_ge : B1 + 2 ≤ (N : ℝ) := hN₀_geB.trans (Nat.cast_le.mpr hN)
    have hN_pos : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hN₀_ge2.trans hN)
    have hn_abs : (N : ℝ) ≤ |(n : ℝ)| := by
      fin_cases j
      · change n ∉ latticeWindow N 0 at hn
        rw [latticeWindow_zero, Finset.mem_Icc, not_and_or, not_le, not_le] at hn
        rcases hn with hlt | hgt
        · have h1 : (n : ℝ) + (N : ℝ) + 1 ≤ 0 := by
            exact_mod_cast (show n + (N : ℤ) + 1 ≤ 0 by omega)
          rw [abs_of_neg (by linarith)]; linarith
        · have h1 : (N : ℝ) + 1 ≤ (n : ℝ) := by
            exact_mod_cast (show ((N + 1 : ℕ) : ℤ) ≤ n by omega)
          rw [abs_of_nonneg (by linarith)]; linarith
      · change n ∉ latticeWindow N 1 at hn
        rw [latticeWindow_one, Finset.mem_Icc, not_and_or, not_le, not_le] at hn
        rcases hn with hlt | hgt
        · have h1 : (n : ℝ) + (N : ℝ) ≤ 0 := by
            exact_mod_cast (show n + (N : ℤ) ≤ 0 by omega)
          rw [abs_of_neg (by linarith)]; linarith
        · have h1 : (N : ℝ) + 1 ≤ (n : ℝ) := by
            exact_mod_cast (show ((N + 1 : ℕ) : ℤ) ≤ n by omega)
          rw [abs_of_nonneg (by linarith)]; linarith
    have hn_not_mem : n ∉ K1 ∪ K2 := by
      intro hmem
      have hdist : dist n 0 ≤ B1 := Metric.mem_closedBall.mp (hB1 hmem)
      rw [Int.dist_eq, Int.cast_zero, sub_zero] at hdist; linarith
    have h1 := hK1 (fun h ↦ hn_not_mem (Or.inl h))
    have h2 := hK2 (fun h ↦ hn_not_mem (Or.inr h))
    exact ⟨by simpa [latticePoint_def] using h1, by simpa [latticePoint_def] using h2.1, h2.2⟩
  have h_count_ball : ∀ N : ℕ, N₀ ≤ N →
      ∑ᶠ w ∈ Metric.ball (0 : ℂ) ((N : ℝ) + (1 - (j : ℝ)) / 2),
        analyticOrderNatAt (charFun P Q a₁ a₂ m j) w = (latticeWindow N j).card := by
    intro N hN
    have hR : 0 < (N : ℝ) + (1 - (j : ℝ)) / 2 := by
      have hj_le : (j : ℝ) ≤ 1 := by fin_cases j <;> norm_num
      have hN_pos : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hN₀_ge2.trans hN)
      linarith
    have hrc := rouche_zero_count_ball
      (differentiable_unperturbedCharFun j)
      (differentiable_charFun ha₁ ha₁₂ ha₂pi hP hQ m j) hR
      (hN1 N (hN₀_geN1.trans hN))
    rw [hrc, finsum_unperturbed_ball, card_latticeWindow]
  have han_cf : AnalyticOnNhd ℂ (charFun P Q a₁ a₂ m j) Set.univ :=
    (differentiable_charFun ha₁ ha₁₂ ha₂pi hP hQ m j).differentiableOn.analyticOnNhd isOpen_univ
  have h_zeros_ball : ∀ N : ℕ, N₀ ≤ N →
      ∃ S : Finset ℂ,
        (∀ z, z ∈ S ↔ z ∈ Metric.ball (0 : ℂ) ((N : ℝ) + (1 - (j : ℝ)) / 2) ∧
          charFun P Q a₁ a₂ m j z = 0) ∧
        ∑ z ∈ S, analyticOrderNatAt (charFun P Q a₁ a₂ m j) z = (latticeWindow N j).card := by
    intro N hN
    let R : ℝ := (N : ℝ) + (1 - (j : ℝ)) / 2
    have hR : 0 < R := by
      have hj_le : (j : ℝ) ≤ 1 := by fin_cases j <;> norm_num
      have hN_pos : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hN₀_ge2.trans hN)
      dsimp only [R]; linarith
    let a : ℂ := (R : ℂ) * Complex.I
    have ha_sph : a ∈ Metric.sphere (0 : ℂ) R := by
      rw [Metric.mem_sphere, dist_zero_right]; simp [a, abs_of_pos hR]
    have hga : charFun P Q a₁ a₂ m j a ≠ 0 := by
      intro hz0
      have hlt := hN1 N (hN₀_geN1.trans hN) a ha_sph
      rw [hz0, zero_sub, norm_neg] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨S, hS_spec, hS_sum⟩ :=
      (han_cf.mono (Set.subset_univ _)).exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
        (Metric.sphere_subset_closedBall ha_sph) hga
    exact ⟨S, hS_spec, by rw [← hS_sum, h_count_ball N hN]⟩
  let B₀ : Set ℂ := Metric.ball (0 : ℂ) ((N₀ : ℝ) + (1 - (j : ℝ)) / 2)
  obtain ⟨s₀, hs₀_spec, hs₀_sum⟩ := h_zeros_ball N₀ le_rfl
  let ms : Multiset ℂ := s₀.val.bind (fun w ↦ Multiset.replicate
    (analyticOrderNatAt (charFun P Q a₁ a₂ m j) w) w)
  have hms_card : ms.card = (latticeWindow N₀ j).card := by
    simp only [ms, Multiset.card_bind, Function.comp_def, Multiset.card_replicate]
    exact hs₀_sum
  have hms_count : ∀ w : ℂ, ms.count w =
      if w ∈ s₀ then analyticOrderNatAt (charFun P Q a₁ a₂ m j) w else 0 := by
    intro w
    simp only [ms, Multiset.count_bind, Multiset.count_replicate]
    change ∑ x ∈ s₀, (if x = w then analyticOrderNatAt (charFun P Q a₁ a₂ m j) x else 0) =
      if w ∈ s₀ then analyticOrderNatAt (charFun P Q a₁ a₂ m j) w else 0
    by_cases hw : w ∈ s₀
    · have hrhs : (if w ∈ s₀ then analyticOrderNatAt (charFun P Q a₁ a₂ m j) w else 0) =
          analyticOrderNatAt (charFun P Q a₁ a₂ m j) w := by split_ifs; rfl
      rw [hrhs, Finset.sum_eq_single w]
      · simp
      · intro b _ hb; simp [hb]
      · intro hnot; exact absurd hw hnot
    · have hrhs : (if w ∈ s₀ then analyticOrderNatAt (charFun P Q a₁ a₂ m j) w else 0) = 0 := by
        split_ifs; rfl
      rw [hrhs, Finset.sum_eq_zero]
      intro b hb
      split_ifs with hbw
      · exact absurd (hbw ▸ hb) hw
      · rfl
  let lms : List ℂ := ms.toList
  have hlms_card : lms.length = (latticeWindow N₀ j).card :=
    (Multiset.length_toList ms).trans hms_card
  let e : latticeWindow N₀ j ≃ Fin lms.length :=
    (latticeWindow N₀ j).equivFin.trans (finCongr hlms_card.symm)
  let lam : ℤ → ℂ := fun n ↦
    if hn : n ∈ latticeWindow N₀ j then
      lms[(e ⟨n, hn⟩).val]' (e ⟨n, hn⟩).isLt
    else
      lam_tail n
  have h_win₀_count : ∀ w ∈ B₀,
      ((latticeWindow N₀ j).filter (fun n ↦ lam n = w)).card =
        analyticOrderNatAt (charFun P Q a₁ a₂ m j) w := by
    intro w hw
    have hcard_eq : ((latticeWindow N₀ j).filter (fun n ↦ lam n = w)).card = ms.count w := by
      have h1 : ((latticeWindow N₀ j).filter (fun n ↦ lam n = w)).card =
          (Finset.univ.filter (fun i : Fin lms.length ↦ lms[i.val] = w)).card := by
        refine Finset.card_bij (fun n hn ↦ e ⟨n, (Finset.mem_filter.mp hn).1⟩) ?_ ?_ ?_
        · intro n hn
          obtain ⟨hn_mem, hn_eq⟩ := Finset.mem_filter.mp hn
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hlam_eq : lam n = lms[(e ⟨n, hn_mem⟩).val]'(e ⟨n, hn_mem⟩).isLt := by
            simp [lam, hn_mem]
          rwa [← hlam_eq]
        · intro n₁ hn₁ n₂ hn₂ heq
          exact Subtype.ext_iff.mp (e.injective heq)
        · intro i hi
          obtain ⟨⟨n, hn_mem⟩, rfl⟩ := e.surjective i
          refine ⟨n, Finset.mem_filter.mpr ⟨hn_mem, ?_⟩, rfl⟩
          have hlam_eq : lam n = lms[(e ⟨n, hn_mem⟩).val]'(e ⟨n, hn_mem⟩).isLt := by
            simp [lam, hn_mem]
          rw [hlam_eq]
          exact (Finset.mem_filter.mp hi).2
      have hcnt : ms.count w = lms.count w := by
        have hcoe : (lms : Multiset ℂ) = ms := Multiset.coe_toList ms
        rw [← hcoe, Multiset.coe_count]
      have hlist_cnt : ∀ xs : List ℂ,
          (Finset.univ.filter (fun i : Fin xs.length ↦ xs[i.val] = w)).card = xs.count w := by
        intro xs
        simp only [Finset.card_filter]
        induction xs with
        | nil => simp
        | cons a tl ih =>
          dsimp only [List.length_cons]
          rw [Fin.sum_univ_succ, List.count_cons, ← ih]
          by_cases haw : a = w <;> simp [haw, add_comm]
      rw [h1, hcnt, hlist_cnt lms]
    rw [hcard_eq, hms_count w]
    by_cases hw_s : w ∈ s₀
    · split_ifs; rfl
    · split_ifs
      have hw_ne : charFun P Q a₁ a₂ m j w ≠ 0 := fun hz ↦ hw_s ((hs₀_spec w).2 ⟨hw, hz⟩)
      simp [analyticOrderNatAt, analyticOrderAt_eq_zero.2 (.inr hw_ne)]
  have h_win₀_mem_s₀ : ∀ n ∈ latticeWindow N₀ j, lam n ∈ s₀ := by
    intro n hn
    have hlam_eq : lam n = lms[(e ⟨n, hn⟩).val]'(e ⟨n, hn⟩).isLt := by
      simp [lam, hn]
    have hmem_lms : lam n ∈ lms := hlam_eq ▸ List.getElem_mem _
    have hmem_ms : lam n ∈ ms := Multiset.mem_toList.mp hmem_lms
    simp only [ms, Multiset.mem_bind, Finset.mem_val, Multiset.mem_replicate] at hmem_ms
    obtain ⟨u, hu, _, rfl⟩ := hmem_ms
    exact hu
  refine ⟨lam, ?_, ?_, ?_, ?_⟩
  · intro n
    by_cases hn : n ∈ latticeWindow N₀ j
    · exact ((hs₀_spec (lam n)).1 (h_win₀_mem_s₀ n hn)).2
    · have hlam_eq : lam n = lam_tail n := by simp [lam, hn]
      rw [hlam_eq]
      exact (h_outside_win N₀ le_rfl n hn).2.2
  · rw [Filter.eventually_iff, Filter.mem_cocompact]
    refine ⟨(latticeWindow N₀ j : Set ℤ), (latticeWindow N₀ j).finite_toSet.isCompact,
      fun n hn ↦ ?_⟩
    rw [Set.mem_compl_iff, Finset.mem_coe] at hn
    rw [Set.mem_ofPred_eq]
    have hlam_eq : lam n = lam_tail n := by simp [lam, hn]
    rw [hlam_eq]
    simpa [latticePoint_def] using (h_outside_win N₀ le_rfl n hn).2.1
  · refine h_tail_lim.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_iff, Filter.mem_cocompact]
    refine ⟨(latticeWindow N₀ j : Set ℤ), (latticeWindow N₀ j).finite_toSet.isCompact,
      fun n hn ↦ ?_⟩
    rw [Set.mem_compl_iff, Finset.mem_coe] at hn
    rw [Set.mem_ofPred_eq]
    have hlam_eq : lam n = lam_tail n := by simp [lam, hn]
    rw [hlam_eq]
  · rw [Filter.eventually_atTop]
    refine ⟨N₀, fun N hN w hw ↦ ?_⟩
    let B_N : Set ℂ := Metric.ball (0 : ℂ) ((N : ℝ) + (1 - (j : ℝ)) / 2)
    let W₀ := latticeWindow N₀ j
    let W := latticeWindow N j
    have hW₀_sub : W₀ ⊆ W := by
      intro n hn
      fin_cases j
      · change n ∈ latticeWindow N₀ 0 at hn; change n ∈ latticeWindow N 0
        rw [latticeWindow_zero, Finset.mem_Icc] at hn ⊢; omega
      · change n ∈ latticeWindow N₀ 1 at hn; change n ∈ latticeWindow N 1
        rw [latticeWindow_one, Finset.mem_Icc] at hn ⊢; omega
    have h_tail_loc : ∀ n ∈ W \ W₀,
        lam n ∈ Metric.ball (latticePoint n j) (1 / 4) ∧
        lam n ∈ B_N \ B₀ ∧
        1 ≤ analyticOrderNatAt (charFun P Q a₁ a₂ m j) (lam n) := by
      intro n hn
      obtain ⟨hnW, hnW₀⟩ := Finset.mem_sdiff.mp hn
      have hout := h_outside_win N₀ le_rfl n hnW₀
      have hnW₀' : n ∉ latticeWindow N₀ j := hnW₀
      have hlam_eq : lam n = lam_tail n := by simp [lam, hnW₀']
      have hmem_ball : lam n ∈ Metric.ball (latticePoint n j) (1 / 4) := hlam_eq ▸ hout.2.1
      have hdist_lt : ‖lam n - latticePoint n j‖ < 1 / 4 := by
        simpa [dist_eq_norm] using hmem_ball
      have htri1 : ‖lam n‖ ≤ ‖lam n - latticePoint n j‖ + ‖latticePoint n j‖ := by
        simpa [sub_add_cancel] using norm_add_le (lam n - latticePoint n j) (latticePoint n j)
      have htri2 : ‖latticePoint n j‖ ≤ ‖lam n - latticePoint n j‖ + ‖lam n‖ := by
        have h1 : latticePoint n j = (latticePoint n j - lam n) + lam n := by ring
        calc ‖latticePoint n j‖ = ‖(latticePoint n j - lam n) + lam n‖ := congr_arg Norm.norm h1
          _ ≤ ‖latticePoint n j - lam n‖ + ‖lam n‖ := norm_add_le _ _
          _ = ‖lam n - latticePoint n j‖ + ‖lam n‖ := by rw [norm_sub_rev]
      refine ⟨hmem_ball, ⟨?_, ?_⟩, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        fin_cases j
        · change n ∈ latticeWindow N 0 at hnW
          change ‖lam n‖ < (N : ℝ) + (1 - ((0 : Fin 2) : ℝ)) / 2
          simp only [Fin.val_zero, CharP.cast_eq_zero] at hdist_lt htri1 ⊢
          rw [latticeWindow_zero, Finset.mem_Icc] at hnW
          have hlp : ‖latticePoint n ⟨0, by decide⟩‖ = |(n : ℝ)| := by simp [latticePoint_def]
          have habs : |(n : ℝ)| ≤ (N : ℝ) :=
            abs_le.mpr ⟨by exact_mod_cast hnW.1, by exact_mod_cast hnW.2⟩
          linarith
        · change n ∈ latticeWindow N 1 at hnW
          change ‖lam n‖ < (N : ℝ) + (1 - ((1 : Fin 2) : ℝ)) / 2
          simp only [Fin.val_one'] at hdist_lt htri1 ⊢
          norm_num at hdist_lt htri1 ⊢
          rw [latticeWindow_one, Finset.mem_Icc] at hnW
          have hlp : ‖latticePoint n 1‖ = |(n : ℝ) - 1 / 2| := by
            rw [latticePoint_def, Complex.norm_real, Real.norm_eq_abs]; norm_num
          have hn1 : -(N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnW.1
          have hn2 : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnW.2
          have habs : |(n : ℝ) - 1 / 2| ≤ (N : ℝ) - 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          linarith
      · rw [Metric.mem_ball, dist_zero_right, not_lt]
        fin_cases j
        · change n ∉ latticeWindow N₀ 0 at hnW₀
          change (N₀ : ℝ) + (1 - ((0 : Fin 2) : ℝ)) / 2 ≤ ‖lam n‖
          simp only [Fin.val_zero, CharP.cast_eq_zero] at hdist_lt htri2 ⊢
          rw [latticeWindow_zero, Finset.mem_Icc, not_and_or, not_le, not_le] at hnW₀
          have hlp : ‖latticePoint n ⟨0, by decide⟩‖ = |(n : ℝ)| := by simp [latticePoint_def]
          have habs : (N₀ : ℝ) + 1 ≤ |(n : ℝ)| := by
            rcases hnW₀ with hlt | hgt
            · have h1 : (n : ℝ) + (N₀ : ℝ) + 1 ≤ 0 := by
                exact_mod_cast (show n + (N₀ : ℤ) + 1 ≤ 0 by omega)
              rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) N₀])]; linarith
            · have h1 : (N₀ : ℝ) + 1 ≤ (n : ℝ) := by
                exact_mod_cast (show ((N₀ + 1 : ℕ) : ℤ) ≤ n by omega)
              rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N₀])]; linarith
          linarith
        · change n ∉ latticeWindow N₀ 1 at hnW₀
          change (N₀ : ℝ) + (1 - ((1 : Fin 2) : ℝ)) / 2 ≤ ‖lam n‖
          simp only [Fin.val_one'] at hdist_lt htri2 ⊢
          norm_num at hdist_lt htri2 ⊢
          rw [latticeWindow_one, Finset.mem_Icc, not_and_or, not_le, not_le] at hnW₀
          have hlp : ‖latticePoint n 1‖ = |(n : ℝ) - 1 / 2| := by
            rw [latticePoint_def, Complex.norm_real, Real.norm_eq_abs]; norm_num
          have habs : (N₀ : ℝ) + 1 / 2 ≤ |(n : ℝ) - 1 / 2| := by
            rcases hnW₀ with hlt | hgt
            · have h1 : (n : ℝ) + (N₀ : ℝ) ≤ 0 := by
                exact_mod_cast (show n + (N₀ : ℤ) ≤ 0 by omega)
              rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) N₀])]; linarith
            · have h1 : (N₀ : ℝ) + 1 ≤ (n : ℝ) := by
                exact_mod_cast (show ((N₀ + 1 : ℕ) : ℤ) ≤ n by omega)
              rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N₀])]; linarith
          linarith
      · rw [Nat.one_le_iff_ne_zero]
        have hzero_cf : charFun P Q a₁ a₂ m j (lam n) = 0 := hlam_eq ▸ hout.2.2
        have ha_lam := (differentiable_charFun ha₁ ha₁₂ ha₂pi hP hQ m j).analyticAt (lam n)
        have htop : analyticOrderAt (charFun P Q a₁ a₂ m j) (lam n) ≠ ⊤ := by
          let R₀ : ℝ := (N₀ : ℝ) + (1 - (j : ℝ)) / 2
          have hR₀ : 0 < R₀ := by
            have hj_le : (j : ℝ) ≤ 1 := by fin_cases j <;> norm_num
            have hN_pos : (2 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀_ge2
            dsimp only [R₀]; linarith
          let a₀ : ℂ := (R₀ : ℂ) * Complex.I
          have ha₀_sph : a₀ ∈ Metric.sphere (0 : ℂ) R₀ := by
            rw [Metric.mem_sphere, dist_zero_right]; simp [a₀, abs_of_pos hR₀]
          have hga₀ : charFun P Q a₁ a₂ m j a₀ ≠ 0 := by
            intro hz0
            have hlt := hN1 N₀ hN₀_geN1 a₀ ha₀_sph
            rw [hz0, zero_sub, norm_neg] at hlt
            exact lt_irrefl _ hlt
          exact han_cf.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
            (Set.mem_univ a₀) (Set.mem_univ (lam n))
            (by simp [(han_cf a₀ (Set.mem_univ a₀)).analyticOrderAt_eq_zero.2 hga₀])
        simp [analyticOrderNatAt, ENat.toNat_eq_zero, ha_lam.analyticOrderAt_eq_zero,
          hzero_cf, htop]
    have h_tail_inj : Set.InjOn lam (W \ W₀ : Finset ℤ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      by_contra hne
      have h1 := (h_tail_loc n₁ hn₁).1
      have h2 := (h_tail_loc n₂ hn₂).1
      rw [Metric.mem_ball, dist_eq_norm] at h1 h2
      have hdiff_ge : (1 : ℝ) ≤ ‖latticePoint n₁ j - latticePoint n₂ j‖ := by
        have hre : |(n₁ : ℝ) - (n₂ : ℝ)| ≤ ‖latticePoint n₁ j - latticePoint n₂ j‖ := by
          have := Complex.abs_re_le_norm (latticePoint n₁ j - latticePoint n₂ j)
          simpa [latticePoint_def] using this
        have h1' : (1 : ℝ) ≤ |(n₁ : ℝ) - (n₂ : ℝ)| := by
          have : (1 : ℤ) ≤ |n₁ - n₂| := Int.one_le_abs (sub_ne_zero.mpr hne)
          exact_mod_cast this
        linarith
      have htri : ‖latticePoint n₁ j - latticePoint n₂ j‖ ≤
          ‖lam n₁ - latticePoint n₁ j‖ + ‖lam n₂ - latticePoint n₂ j‖ := by
        have hsplit : latticePoint n₁ j - latticePoint n₂ j =
            (lam n₂ - latticePoint n₂ j) - (lam n₁ - latticePoint n₁ j) := by
          rw [heq]; ring
        calc ‖latticePoint n₁ j - latticePoint n₂ j‖
            = ‖(lam n₂ - latticePoint n₂ j) - (lam n₁ - latticePoint n₁ j)‖ := by rw [hsplit]
          _ ≤ ‖lam n₂ - latticePoint n₂ j‖ + ‖lam n₁ - latticePoint n₁ j‖ := norm_sub_le _ _
          _ = ‖lam n₁ - latticePoint n₁ j‖ + ‖lam n₂ - latticePoint n₂ j‖ := add_comm _ _
      linarith
    obtain ⟨sN, hsN_spec, hsN_sum⟩ := h_zeros_ball N hN
    let SN : Finset ℂ := sN ∪ W.image lam
    have hSN_sub : (SN : Set ℂ) ⊆ B_N := by
      intro u hu
      rcases Finset.mem_union.mp hu with hu1 | hu2
      · exact ((hsN_spec u).1 hu1).1
      · obtain ⟨n, hnW, rfl⟩ := Finset.mem_image.mp hu2
        by_cases hnW₀ : n ∈ W₀
        · exact Metric.ball_subset_ball (by
            have : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
            linarith) ((hs₀_spec (lam n)).1 (h_win₀_mem_s₀ n hnW₀)).1
        · exact (h_tail_loc n (Finset.mem_sdiff.mpr ⟨hnW, hnW₀⟩)).2.1.1
    have hSN_sum : ∑ u ∈ SN, analyticOrderNatAt (charFun P Q a₁ a₂ m j) u = W.card := by
      have hdiff0 : ∀ u ∈ SN \ sN, analyticOrderNatAt (charFun P Q a₁ a₂ m j) u = 0 := by
        intro u hu
        obtain ⟨huSN, hu_not⟩ := Finset.mem_sdiff.mp hu
        have hu_ne : charFun P Q a₁ a₂ m j u ≠ 0 :=
          fun hz ↦ hu_not ((hsN_spec u).2 ⟨hSN_sub huSN, hz⟩)
        simp [analyticOrderNatAt, analyticOrderAt_eq_zero.2 (.inr hu_ne)]
      have hadd := Finset.sum_sdiff (Finset.subset_union_left : sN ⊆ SN)
        (f := analyticOrderNatAt (charFun P Q a₁ a₂ m j))
      rw [Finset.sum_eq_zero hdiff0, zero_add, hsN_sum] at hadd
      exact hadd.symm
    let SN_in : Finset ℂ := SN.filter (fun u ↦ u ∈ B₀)
    let SN_out : Finset ℂ := SN.filter (fun u ↦ u ∉ B₀)
    have h_sum_in : ∑ u ∈ SN_in, analyticOrderNatAt (charFun P Q a₁ a₂ m j) u = W₀.card := by
      have heq : ∀ u ∈ SN_in, analyticOrderNatAt (charFun P Q a₁ a₂ m j) u =
          (W₀.filter (fun n ↦ lam n = u)).card := fun u hu ↦
        (h_win₀_count u (Finset.mem_filter.mp hu).2).symm
      rw [Finset.sum_congr rfl heq, ← Finset.card_eq_sum_card_fiberwise (f := lam) (t := SN_in)]
      intro n hnW₀
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hW₀_sub hnW₀)),
        ((hs₀_spec (lam n)).1 (h_win₀_mem_s₀ n hnW₀)).1⟩
    have h_sum_out : ∑ u ∈ SN_out, analyticOrderNatAt (charFun P Q a₁ a₂ m j) u =
        (W \ W₀).card := by
      have hpart := Finset.sum_filter_add_sum_filter_not SN
        (fun u ↦ u ∈ B₀) (analyticOrderNatAt (charFun P Q a₁ a₂ m j))
      have hcard_split := Finset.card_sdiff_add_card_eq_card hW₀_sub
      change ∑ u ∈ SN_in, analyticOrderNatAt (charFun P Q a₁ a₂ m j) u +
        ∑ u ∈ SN_out, analyticOrderNatAt (charFun P Q a₁ a₂ m j) u =
        ∑ u ∈ SN, analyticOrderNatAt (charFun P Q a₁ a₂ m j) u at hpart
      omega
    have h_img_sub : (W \ W₀).image lam ⊆ SN_out := by
      intro u hu
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hu
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp hn).1),
        (h_tail_loc n hn).2.1.2⟩
    have h_img_eq_out : ∀ u ∈ (W \ W₀).image lam,
        1 = analyticOrderNatAt (charFun P Q a₁ a₂ m j) u := by
      refine (Finset.sum_eq_sum_iff_of_le (fun u hu ↦ ?_)).mp ?_
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hu
        exact (h_tail_loc n hn).2.2
      · rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_image_of_injOn h_tail_inj]
        have hle_sum : ∑ u ∈ (W \ W₀).image lam, analyticOrderNatAt (charFun P Q a₁ a₂ m j) u ≤
            ∑ u ∈ SN_out, analyticOrderNatAt (charFun P Q a₁ a₂ m j) u :=
          Finset.sum_le_sum_of_subset h_img_sub
        have hge_sum : (W \ W₀).card ≤
            ∑ u ∈ (W \ W₀).image lam, analyticOrderNatAt (charFun P Q a₁ a₂ m j) u := by
          calc (W \ W₀).card = ∑ _u ∈ (W \ W₀).image lam, 1 := by
                rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_image_of_injOn h_tail_inj]
            _ ≤ ∑ u ∈ (W \ W₀).image lam, analyticOrderNatAt (charFun P Q a₁ a₂ m j) u :=
                Finset.sum_le_sum fun u hu ↦ by
                  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hu
                  exact (h_tail_loc n hn).2.2
        omega
    have h_le_all : ∀ u ∈ SN,
        (W.filter (fun n ↦ lam n = u)).card ≤ analyticOrderNatAt (charFun P Q a₁ a₂ m j) u := by
      intro u _
      have hsplit_W : (W.filter (fun n ↦ lam n = u)).card =
          (W₀.filter (fun n ↦ lam n = u)).card +
            ((W \ W₀).filter (fun n ↦ lam n = u)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext n
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro ⟨hnW, rfl⟩
            by_cases hnW₀ : n ∈ W₀
            · exact Or.inl ⟨hnW₀, rfl⟩
            · exact Or.inr ⟨⟨hnW, hnW₀⟩, rfl⟩
          · rintro (⟨hnW₀, rfl⟩ | ⟨⟨hnW, _⟩, rfl⟩)
            · exact ⟨hW₀_sub hnW₀, rfl⟩
            · exact ⟨hnW, rfl⟩
        · exact Finset.disjoint_left.mpr fun n hn1 hn2 ↦
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hn2).1).2 (Finset.mem_filter.mp hn1).1
      rw [hsplit_W]
      by_cases huB₀ : u ∈ B₀
      · have htail_empty : (W \ W₀).filter (fun n ↦ lam n = u) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro n hn hEq
          exact (h_tail_loc n hn).2.1.2 (hEq ▸ huB₀)
        rw [htail_empty, Finset.card_empty, add_zero, h_win₀_count u huB₀]
      · have hwin₀_empty : W₀.filter (fun n ↦ lam n = u) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro n hn hEq
          exact huB₀ (hEq ▸ ((hs₀_spec (lam n)).1 (h_win₀_mem_s₀ n hn)).1)
        rw [hwin₀_empty, Finset.card_empty, zero_add]
        have hcard_le1 : ((W \ W₀).filter (fun n ↦ lam n = u)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro n₁ hn₁ n₂ hn₂
          obtain ⟨hn₁', h1⟩ := Finset.mem_filter.mp hn₁
          obtain ⟨hn₂', h2⟩ := Finset.mem_filter.mp hn₂
          exact h_tail_inj hn₁' hn₂' (h1.trans h2.symm)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le1 with h0 | h1
        · rw [h0]; exact Nat.zero_le _
        · rw [h1]
          obtain ⟨n, hn⟩ := Finset.card_eq_one.mp h1
          have hn_mem : n ∈ (W \ W₀).filter (fun k ↦ lam k = u) := by rw [hn]; simp
          obtain ⟨hn_diff, rfl⟩ := Finset.mem_filter.mp hn_mem
          exact (h_img_eq_out (lam n) (Finset.mem_image_of_mem _ hn_diff)).le
    have h_sum_cards : ∑ u ∈ SN, (W.filter (fun n ↦ lam n = u)).card = W.card := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := lam) (t := SN)
        (fun n hn ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn))]
    have h_eq_all : ∀ u ∈ SN,
        (W.filter (fun n ↦ lam n = u)).card = analyticOrderNatAt (charFun P Q a₁ a₂ m j) u :=
      (Finset.sum_eq_sum_iff_of_le h_le_all).mp (h_sum_cards.trans hSN_sum.symm)
    by_cases hw_SN : w ∈ SN
    · exact h_eq_all w hw_SN
    · have hleft0 : (W.filter (fun n ↦ lam n = w)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro n hn hEq
        exact hw_SN (hEq ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn))
      have hw_ne : charFun P Q a₁ a₂ m j w ≠ 0 := fun hz ↦
        hw_SN (Finset.mem_union_left _ ((hsN_spec w).2 ⟨hw, hz⟩))
      have hright0 : analyticOrderNatAt (charFun P Q a₁ a₂ m j) w = 0 := by
        simp [analyticOrderNatAt, analyticOrderAt_eq_zero.2 (.inr hw_ne)]
      rw [hleft0, hright0]

end Papers.arxiv_2308_08439
