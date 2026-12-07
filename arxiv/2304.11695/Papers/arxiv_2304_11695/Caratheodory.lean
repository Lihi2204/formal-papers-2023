module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pishtiwan Othman Sabir, Ravi P. Agarwal,
   Shabaz Jalil MohammedFaeq, Pshtiwan Othman Mohammed, Nejmeddine Chorfi, Thabet Abdeljawad,
   "Hankel determinant for a general subclass of m-fold symmetric bi-univalent functions defined
   by Ruscheweyh operator", arXiv:2304.11695 (v2), https://arxiv.org/abs/2304.11695. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BiUnivalent.Symmetry
public import PaperLib.Analysis.Complex.PositiveRealPart
public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.BiUnivalent
public import PaperLib.Analysis.UnivalentFunctions.CaratheodoryCoeff

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Taylor Coefficient Calculus and Carathéodory Function Bounds

This module develops Taylor-Maclaurin coefficient identities on `Complex.taylorCoeffZero`,
establishes Lemma 1.1 and Lemma 1.2 of `arXiv:2304.11695v2` (along with explicit counterexamples
to the two typographical slips in their printed statements and their sharp repaired versions), and
constructs the $m$-th root reduction from $m$-fold symmetric Carathéodory functions
`Complex.IsMFoldSymmetricCaratheodory m` ($\mathcal{P}_m$, eq. (1.6)) to normalized Carathéodory
functions `Complex.IsNormalizedCaratheodory` ($\mathcal{P}$, eq. (1.2)).

## Main declarations

* `Papers.arxiv_2304_11695.taylorCoeffZero_add`,
  `Papers.arxiv_2304_11695.taylorCoeffZero_sub`,
  `Papers.arxiv_2304_11695.taylorCoeffZero_const_mul`,
  `Papers.arxiv_2304_11695.taylorCoeffZero_mul`,
  `Papers.arxiv_2304_11695.taylorCoeffZero_comp_const_mul`: algebraic Taylor coefficient rules
  on `Complex.taylorCoeffZero`.
* `Papers.arxiv_2304_11695.norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory`:
  Carathéodory's coefficient bound $|h_k| \le 2$ for $h \in \mathcal{P}$ and $k \ge 1$
  (Lemma 1.1, eq. (1.8)).
* `Papers.arxiv_2304_11695.norm_taylorCoeffZero_two_sub_half_sq_le`: sharp Carathéodory–Toeplitz
  bound $|h_2 - h_1^2 / 2| \le 2 - |h_1|^2 / 2$ for $h \in \mathcal{P}$ (repaired Lemma 1.1,
  eq. (1.9)).
* `Papers.arxiv_2304_11695.exists_isNormalizedCaratheodory_violating_lem1_1_print`: counterexample
  $h(z) = (1 + z^2)/(1 - z^2) \in \mathcal{P}$ to the printed RHS $2 - |h_2|^2 / 2$ in eq. (1.9).
* `Papers.arxiv_2304_11695.exists_coeff_two_three_of_isNormalizedCaratheodory_of_im_zero`:
  Grenander–Szegő / Libera–Złotkiewicz third-coefficient representation for $h \in \mathcal{P}$
  with $\mathrm{Im}(h_1) = 0$ (Lemma 1.2, eqs. (1.10)–(1.11)).
* `Papers.arxiv_2304_11695.exists_isNormalizedCaratheodory_violating_lem1_2_unrotated`:
  counterexample $h(z) = (1 + z^2)/(1 - \frac{i}{2}z - z^2) \in \mathcal{P}$ showing that eqs.
  (1.10)–(1.11) require the rotation normalization $\mathrm{Im}(h_1) = 0$.
* `Papers.arxiv_2304_11695.exists_reduced_isNormalizedCaratheodory`: $m$-th root reduction
  $h(z) = \tilde{h}(z^m)$ for $h \in \mathcal{P}_m$ (eq. (1.6)).

## Source correspondence

In `Hankel-Sabir-etal-2023.tex` (`arXiv:2304.11695v2`, Section 1):

* Equation (1.2), Lemma 1.1 (eqs. (1.8)–(1.9)):
  `norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory`,
  `norm_taylorCoeffZero_two_sub_half_sq_le`,
  `exists_isNormalizedCaratheodory_violating_lem1_1_print`.
* Lemma 1.2 (eqs. (1.10)–(1.11)):
  `exists_coeff_two_three_of_isNormalizedCaratheodory_of_im_zero`,
  `exists_isNormalizedCaratheodory_violating_lem1_2_unrotated`.
* Equation (1.6):
  `exists_reduced_isNormalizedCaratheodory`,
  `exists_mFold_coeff_two_three_of_im_zero`.
-/

public section

namespace Complex
export PaperLib.Complex (IsMFoldSymmetricCaratheodory IsMFoldSymmetricAnalytic
  IsMFoldSymmetricSchlicht)
end Complex

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2304_11695

/-! ### Taylor coefficient algebra on `Complex.taylorCoeffZero` -/

/-- Any function complex differentiable on `Metric.ball 0 r` (`0 < r`) is analytic at `0`. -/
theorem analyticAt_zero_of_differentiableOn_ball {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) : AnalyticAt ℂ f 0 :=
  hf.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr))

/-- Linearity of `Complex.taylorCoeffZero` under addition of functions analytic at `0`. -/
theorem taylorCoeffZero_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (k : ℕ) :
    Complex.taylorCoeffZero (f + g) k =
      Complex.taylorCoeffZero f k + Complex.taylorCoeffZero g k := by
  simp only [Complex.taylorCoeffZero_def]
  rw [iteratedDeriv_add hf.contDiffAt hg.contDiffAt, add_div]

/-- Linearity of `Complex.taylorCoeffZero` under subtraction of functions analytic at `0`. -/
theorem taylorCoeffZero_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (k : ℕ) :
    Complex.taylorCoeffZero (f - g) k =
      Complex.taylorCoeffZero f k - Complex.taylorCoeffZero g k := by
  simp only [Complex.taylorCoeffZero_def]
  rw [iteratedDeriv_sub hf.contDiffAt hg.contDiffAt, sub_div]

/-- Linearity of `Complex.taylorCoeffZero` under left scalar multiplication. -/
theorem taylorCoeffZero_const_mul (c : ℂ) (f : ℂ → ℂ) (k : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ c * f z) k = c * Complex.taylorCoeffZero f k := by
  simp only [Complex.taylorCoeffZero_def]
  rw [iteratedDeriv_const_mul_field, mul_div_assoc]

private lemma taylorCoeffZero_const_succ (c : ℂ) (k : ℕ) :
    Complex.taylorCoeffZero (fun _ ↦ c) (k + 1) = 0 := by
  simp [Complex.taylorCoeffZero_def, iteratedDeriv_const]

/-- Cauchy product formula for `Complex.taylorCoeffZero` of a product of functions analytic at
`0`. -/
theorem taylorCoeffZero_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (n : ℕ) :
    Complex.taylorCoeffZero (f * g) n =
      ∑ k ∈ Finset.range (n + 1),
        Complex.taylorCoeffZero f k * Complex.taylorCoeffZero g (n - k) := by
  simp only [Complex.taylorCoeffZero_def]
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfnk : ((n - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcnk : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
  rw [← hchoose]
  field_simp [hfk, hfnk, hfn, hcnk]

/-- Scaling the argument `z ↦ f (c * z)` multiplies `Complex.taylorCoeffZero f k` by `c ^ k`
for any function `f` analytic at `0`. -/
theorem taylorCoeffZero_comp_const_mul (c : ℂ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ f (c * z)) k = c ^ k * Complex.taylorCoeffZero f k := by
  simp only [Complex.taylorCoeffZero_def]
  suffices h : ∀ (n : ℕ) (g : ℂ → ℂ), AnalyticAt ℂ g 0 →
      iteratedDeriv n (fun z ↦ g (c * z)) 0 = c ^ n * iteratedDeriv n g 0 by
    rw [h k f hf, mul_div_assoc]
  intro n
  induction n with
  | zero => intro g _; simp
  | succ n ih =>
    intro g hg
    have hmem : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ g (c * z) := by
      have hcont : ContinuousAt (fun z : ℂ ↦ c * z) 0 :=
        (continuous_const.mul continuous_id).continuousAt
      have hev : ∀ᶠ w in 𝓝 (0 : ℂ), DifferentiableAt ℂ g w :=
        hg.eventually_analyticAt.mono fun _ hw ↦ hw.differentiableAt
      exact hcont.eventually (by simpa using hev)
    have hderiv_ev : deriv (fun z ↦ g (c * z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ c * deriv g (c * z) := by
      filter_upwards [hmem] with z hz
      have hlin : HasDerivAt (fun w : ℂ ↦ c * w) c z := by
        simpa using (hasDerivAt_id z).const_mul c
      exact ((hz.hasDerivAt.comp z hlin).deriv).trans (mul_comm _ _)
    rw [iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq n, iteratedDeriv_const_mul_field,
      ih (deriv g) hg.deriv, iteratedDeriv_succ']
    ring

/-- Shifting by `z ↦ z * f z` shifts Taylor coefficients at `0` by one index (`n + 1 ↦ n`). -/
theorem taylorCoeffZero_id_mul {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ z * f z) (n + 1) = Complex.taylorCoeffZero f n := by
  have hmul : (fun z : ℂ ↦ z * f z) = id * f := rfl
  rw [hmul, taylorCoeffZero_mul analyticAt_id hf (n + 1), Finset.sum_range_succ']
  have h1 : Complex.taylorCoeffZero (id : ℂ → ℂ) 1 = 1 := by
    rw [Complex.taylorCoeffZero_one, deriv_id]
  have hge : ∀ k ∈ Finset.range n, Complex.taylorCoeffZero (id : ℂ → ℂ) (k + 2) = 0 := by
    intro k _
    rw [Complex.taylorCoeffZero_def, iteratedDeriv_succ', show deriv (id : ℂ → ℂ) = fun _ ↦ 1 from
      funext deriv_id, iteratedDeriv_const]
    simp
  rw [Finset.sum_eq_single 0]
  · simp [h1]
  · intro k hk hkne
    rcases k with _ | k
    · exact absurd rfl hkne
    · rw [hge k (Finset.mem_range.mpr (Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hk))), zero_mul]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot

/-! ### Lemma 1.1: Coefficient bounds for $\mathcal{P}$ and erratum counterexample -/

/-- Carathéodory coefficient bound (eq. (1.8), `Hankel-Sabir-etal-2023.tex:247`): every normalized
Carathéodory function `h ∈ 𝒫` (`Complex.IsNormalizedCaratheodory h`) satisfies `‖h_k‖ ≤ 2` for all
`1 ≤ k`. -/
theorem norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory {h : ℂ → ℂ}
    (hh : Complex.IsNormalizedCaratheodory h) {k : ℕ} (hk : 1 ≤ k) :
    ‖Complex.taylorCoeffZero h k‖ ≤ 2 := by
  rw [Complex.taylorCoeffZero_def]
  exact hh.norm_iteratedDeriv_zero_div_factorial_le hk

/-- Repaired Carathéodory–Toeplitz bound (eq. (1.9), `Hankel-Sabir-etal-2023.tex:252`): every
normalized Carathéodory function `h ∈ 𝒫` satisfies `‖h_2 - h_1^2 / 2‖ ≤ 2 - ‖h_1‖^2 / 2`. -/
theorem norm_taylorCoeffZero_two_sub_half_sq_le {h : ℂ → ℂ}
    (hh : Complex.IsNormalizedCaratheodory h) :
    ‖Complex.taylorCoeffZero h 2 - (Complex.taylorCoeffZero h 1) ^ 2 / 2‖ ≤
      2 - ‖Complex.taylorCoeffZero h 1‖ ^ 2 / 2 := by
  obtain ⟨t₁, t₂, _, ht₂, hc1, hc2⟩ := hh.exists_coeff_one_two_repr
  rw [Complex.taylorCoeffZero_one, Complex.taylorCoeffZero_two, hc1, hc2]
  have hdiff : 2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ - (2 * t₁) ^ 2 / 2 =
      2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ := by ring
  have hnonneg : 0 ≤ 1 - ‖t₁‖ ^ 2 := by
    have ht₁ := norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory hh le_rfl
    rw [Complex.taylorCoeffZero_one, hc1, norm_mul, Complex.norm_ofNat] at ht₁
    nlinarith [norm_nonneg t₁]
  rw [hdiff, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hnonneg, norm_mul, Complex.norm_ofNat]
  nlinarith [norm_nonneg t₂]

/-- Counterexample to the printed right-hand side of eq. (1.9)
(`Hankel-Sabir-etal-2023.tex:252`): the function `h(z) = (1 + z^2) / (1 - z^2)` lies in
`Complex.IsNormalizedCaratheodory` (`𝒫`) with `h_1 = 0` and `h_2 = 2`, so
`‖h_2 - h_1^2 / 2‖ = 2 > 0 = 2 - ‖h_2‖^2 / 2`. -/
theorem exists_isNormalizedCaratheodory_violating_lem1_1_print :
    ∃ h : ℂ → ℂ, Complex.IsNormalizedCaratheodory h ∧
      ¬ (‖Complex.taylorCoeffZero h 2 - (Complex.taylorCoeffZero h 1) ^ 2 / 2‖ ≤
        2 - ‖Complex.taylorCoeffZero h 2‖ ^ 2 / 2) := by
  refine ⟨Complex.caratheodoryExtremalTwo 0 1,
    Complex.isNormalizedCaratheodory_caratheodoryExtremalTwo_zero_one, ?_⟩
  have h1 : Complex.taylorCoeffZero (Complex.caratheodoryExtremalTwo 0 1) 1 = 0 := by
    rw [Complex.taylorCoeffZero_one, Complex.deriv_caratheodoryExtremalTwo_zero]
    simp
  have h2 : Complex.taylorCoeffZero (Complex.caratheodoryExtremalTwo 0 1) 2 = 2 := by
    rw [Complex.taylorCoeffZero_two, Complex.iteratedDeriv_two_caratheodoryExtremalTwo_zero_div_two]
    simp
  rw [h1, h2]
  norm_num

/-! ### Lemma 1.2: Grenander–Szegő / Libera–Złotkiewicz third-coefficient formulas -/

private lemma isSchwarzMap_dslope_schwarz {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω)
    (ht₁ : ‖deriv ω 0‖ < 1) :
    Complex.IsSchwarzMap (fun z ↦ (dslope ω 0 z - deriv ω 0) /
      (1 - starRingEnd ℂ (deriv ω 0) * dslope ω 0 z)) := by
  let t₁ : ℂ := deriv ω 0
  let ψ : ℂ → ℂ := dslope ω 0
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω.differentiableOn
  have hψ0 : ψ 0 = t₁ := dslope_same ω 0
  have hψ_maps : Set.MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (hω.norm_dslope_le_one hz) fun hmax ↦ ?_
    have hismax : IsMaxOn (norm ∘ ψ) (Metric.ball 0 1) z := fun w hw ↦ by
      simp only [Function.comp_apply, hmax]
      exact hω.norm_dslope_le_one hw
    have hconst : Set.EqOn ψ (Function.const ℂ (ψ z)) (Metric.ball 0 1) :=
      eq_const_of_exists_max hψ_diff hz hismax
    have h0 : ‖ψ 0‖ = 1 := by rw [hconst (mem_ball_self one_pos)]; exact hmax
    rw [hψ0] at h0
    linarith
  exact Complex.isSchwarzMap_iff.mpr
    ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ht₁).comp hψ_diff hψ_maps,
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ht₁).comp hψ_maps, by
        simp⟩

private lemma exists_schwarz_coeff_one_two_three_repr {ω : ℂ → ℂ}
    (hω : Complex.IsSchwarzMap ω) :
    ∃ t₁ x z : ℂ, ‖t₁‖ ≤ 1 ∧ ‖x‖ ≤ 1 ∧ ‖z‖ ≤ 1 ∧
      Complex.taylorCoeffZero ω 1 = t₁ ∧
      Complex.taylorCoeffZero ω 2 = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * x ∧
      Complex.taylorCoeffZero ω 3 =
        ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z -
          starRingEnd ℂ t₁ * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * x ^ 2 := by
  let ψ : ℂ → ℂ := dslope ω 0
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω.differentiableOn
  have hψ_an : AnalyticAt ℂ ψ 0 := analyticAt_zero_of_differentiableOn_ball one_pos hψ_diff
  have hω_eq : ω = fun w ↦ w * ψ w := funext fun w ↦ by
    have h := sub_smul_dslope ω 0 w
    rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
    exact h.symm
  have hω_coeff : ∀ n : ℕ, Complex.taylorCoeffZero ω (n + 1) = Complex.taylorCoeffZero ψ n :=
    fun n ↦ by rw [hω_eq, taylorCoeffZero_id_mul hψ_an n]
  let t₁ : ℂ := deriv ω 0
  have hψ0 : ψ 0 = t₁ := dslope_same ω 0
  have ht₁_le : ‖t₁‖ ≤ 1 := by
    simpa [t₁, ψ, hψ0] using hω.norm_dslope_le_one (mem_ball_self one_pos)
  rcases ht₁_le.eq_or_lt with ht₁_eq | ht₁_lt
  · refine ⟨t₁, 0, 0, ht₁_le, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · rw [Complex.taylorCoeffZero_one]
    · have hismax : IsMaxOn (norm ∘ ψ) (Metric.ball 0 1) 0 := fun w hw ↦ by
        simp only [Function.comp_apply, hψ0, ht₁_eq]
        exact hω.norm_dslope_le_one hw
      have hconst : Set.EqOn ψ (fun _ ↦ ψ 0) (Metric.ball 0 1) :=
        eq_const_of_exists_max hψ_diff (mem_ball_self one_pos) hismax
      have hev : ψ =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ ψ 0 :=
        hconst.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      rw [hω_coeff 1, Complex.taylorCoeffZero_def, hev.iteratedDeriv_eq 1, iteratedDeriv_const]
      simp
    · have hismax : IsMaxOn (norm ∘ ψ) (Metric.ball 0 1) 0 := fun w hw ↦ by
        simp only [Function.comp_apply, hψ0, ht₁_eq]
        exact hω.norm_dslope_le_one hw
      have hconst : Set.EqOn ψ (fun _ ↦ ψ 0) (Metric.ball 0 1) :=
        eq_const_of_exists_max hψ_diff (mem_ball_self one_pos) hismax
      have hev : ψ =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ ψ 0 :=
        hconst.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      rw [hω_coeff 2, Complex.taylorCoeffZero_def, hev.iteratedDeriv_eq 2, iteratedDeriv_const]
      simp
  · let g : ℂ → ℂ := fun w ↦ (ψ w - t₁) / (1 - starRingEnd ℂ t₁ * ψ w)
    have hg : Complex.IsSchwarzMap g := isSchwarzMap_dslope_schwarz hω ht₁_lt
    have hg_an : AnalyticAt ℂ g 0 :=
      analyticAt_zero_of_differentiableOn_ball one_pos hg.differentiableOn
    have h1t₁_ne : 1 - starRingEnd ℂ t₁ * t₁ ≠ 0 := by
      have hpos : 0 < 1 - ‖t₁‖ ^ 2 := by nlinarith [norm_nonneg t₁]
      rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr hpos.ne'
    have hrel : (fun w ↦ g w * (1 - starRingEnd ℂ t₁ * ψ w)) =ᶠ[𝓝 (0 : ℂ)]
        fun w ↦ ψ w - t₁ := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with w hw
      have hw1 : ‖ψ w‖ ≤ 1 := hω.norm_dslope_le_one hw
      have hden : 1 - starRingEnd ℂ t₁ * ψ w ≠ 0 := by
        have hprod : ‖starRingEnd ℂ t₁ * ψ w‖ < 1 := by
          rw [norm_mul, Complex.norm_conj]
          nlinarith [norm_nonneg t₁, norm_nonneg (ψ w)]
        intro h0
        have heq : starRingEnd ℂ t₁ * ψ w = 1 := by linear_combination -h0
        have hnorm : ‖starRingEnd ℂ t₁ * ψ w‖ = 1 := by
          simpa using congrArg norm heq
        linarith
      dsimp only [g]
      exact div_mul_cancel₀ _ hden
    have hden_an : AnalyticAt ℂ (fun w ↦ 1 - starRingEnd ℂ t₁ * ψ w) 0 :=
      analyticAt_const.sub (analyticAt_const.mul hψ_an)
    have hmul_eq : ∀ n : ℕ,
        Complex.taylorCoeffZero (g * fun w ↦ 1 - starRingEnd ℂ t₁ * ψ w) n =
          Complex.taylorCoeffZero (fun w ↦ ψ w - t₁) n := fun n ↦ by
      change iteratedDeriv n (fun w ↦ g w * (1 - starRingEnd ℂ t₁ * ψ w)) 0 / (n.factorial : ℂ) =
        iteratedDeriv n (fun w ↦ ψ w - t₁) 0 / (n.factorial : ℂ)
      rw [hrel.iteratedDeriv_eq n]
    have hg0 : Complex.taylorCoeffZero g 0 = 0 := hg.taylorCoeffZero_zero
    have hd0 : Complex.taylorCoeffZero (fun w ↦ 1 - starRingEnd ℂ t₁ * ψ w) 0 =
        1 - starRingEnd ℂ t₁ * t₁ := by
      rw [Complex.taylorCoeffZero_zero]
      simp [hψ0]
    have hd1 : Complex.taylorCoeffZero (fun w ↦ 1 - starRingEnd ℂ t₁ * ψ w) 1 =
        -starRingEnd ℂ t₁ * Complex.taylorCoeffZero ψ 1 := by
      have hsub : (fun w ↦ 1 - starRingEnd ℂ t₁ * ψ w) =
          (fun _ ↦ (1 : ℂ)) - (fun _ ↦ starRingEnd ℂ t₁) * ψ := rfl
      rw [hsub, taylorCoeffZero_sub analyticAt_const (analyticAt_const.mul hψ_an) 1,
        taylorCoeffZero_const_succ 1 0]
      change 0 - Complex.taylorCoeffZero (fun w ↦ starRingEnd ℂ t₁ * ψ w) 1 = _
      rw [taylorCoeffZero_const_mul (starRingEnd ℂ t₁) ψ 1]
      ring
    have hψ1_rel : Complex.taylorCoeffZero ψ 1 =
        (1 - starRingEnd ℂ t₁ * t₁) * Complex.taylorCoeffZero g 1 := by
      have h1 := hmul_eq 1
      rw [taylorCoeffZero_mul hg_an hden_an 1, Finset.sum_range_succ, Finset.sum_range_one] at h1
      have hr1 : Complex.taylorCoeffZero (fun w ↦ ψ w - t₁) 1 = Complex.taylorCoeffZero ψ 1 := by
        have hsub : (fun w ↦ ψ w - t₁) = ψ - fun _ ↦ t₁ := rfl
        rw [hsub, taylorCoeffZero_sub hψ_an analyticAt_const 1, taylorCoeffZero_const_succ t₁ 0]
        simp [Complex.taylorCoeffZero_one]
      rw [hg0, zero_mul, zero_add, hd0, hr1] at h1
      linear_combination -h1
    have hψ2_rel : Complex.taylorCoeffZero ψ 2 =
        (1 - starRingEnd ℂ t₁ * t₁) * Complex.taylorCoeffZero g 2 -
          starRingEnd ℂ t₁ * (1 - starRingEnd ℂ t₁ * t₁) * Complex.taylorCoeffZero g 1 ^ 2 := by
      have h2 := hmul_eq 2
      rw [taylorCoeffZero_mul hg_an hden_an 2, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at h2
      have hr2 : Complex.taylorCoeffZero (fun w ↦ ψ w - t₁) 2 = Complex.taylorCoeffZero ψ 2 := by
        have hsub : (fun w ↦ ψ w - t₁) = ψ - fun _ ↦ t₁ := rfl
        rw [hsub, taylorCoeffZero_sub hψ_an analyticAt_const 2, taylorCoeffZero_const_succ t₁ 1]
        simp [Complex.taylorCoeffZero_def]
      rw [hg0, zero_mul, zero_add, hd0, hd1, hr2, hψ1_rel] at h2
      linear_combination -h2
    let φ : ℂ → ℂ := dslope g 0
    have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1) :=
      (_root_.Complex.differentiableOn_dslope
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hg.differentiableOn
    have hφ_an : AnalyticAt ℂ φ 0 := analyticAt_zero_of_differentiableOn_ball one_pos hφ_diff
    have hg_eq : g = fun w ↦ w * φ w := funext fun w ↦ by
      have h := sub_smul_dslope g 0 w
      rw [sub_zero, smul_eq_mul, hg.map_zero, sub_zero] at h
      exact h.symm
    have hg1_eq : Complex.taylorCoeffZero g 1 = φ 0 := by
      rw [hg_eq, taylorCoeffZero_id_mul hφ_an 0, Complex.taylorCoeffZero_zero]
    have hg2_eq : Complex.taylorCoeffZero g 2 = Complex.taylorCoeffZero φ 1 := by
      rw [hg_eq, taylorCoeffZero_id_mul hφ_an 1]
    let x : ℂ := deriv g 0
    have hx_eq : φ 0 = x := dslope_same g 0
    have hx_le : ‖x‖ ≤ 1 := by
      simpa [x, φ, hx_eq] using hg.norm_dslope_le_one (mem_ball_self one_pos)
    have h1t₁_cast : 1 - starRingEnd ℂ t₁ * t₁ = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    rcases hx_le.eq_or_lt with hx_eq_one | hx_lt
    · refine ⟨t₁, x, 0, ht₁_le, hx_le, by norm_num, ?_, ?_, ?_⟩
      · rw [Complex.taylorCoeffZero_one]
      · rw [hω_coeff 1, hψ1_rel, hg1_eq, hx_eq, h1t₁_cast]
      · have hismax : IsMaxOn (norm ∘ φ) (Metric.ball 0 1) 0 := fun w hw ↦ by
          simp only [Function.comp_apply, hx_eq, hx_eq_one]
          exact hg.norm_dslope_le_one hw
        have hconst : Set.EqOn φ (fun _ ↦ φ 0) (Metric.ball 0 1) :=
          eq_const_of_exists_max hφ_diff (mem_ball_self one_pos) hismax
        have hev : φ =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ φ 0 :=
          hconst.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
        have hφ1 : Complex.taylorCoeffZero φ 1 = 0 := by
          rw [Complex.taylorCoeffZero_def, hev.iteratedDeriv_eq 1, iteratedDeriv_const]
          simp
        rw [hω_coeff 2, hψ2_rel, hg1_eq, hg2_eq, hx_eq, hφ1, h1t₁_cast]
        ring
    · let g₂ : ℂ → ℂ := fun w ↦ (φ w - x) / (1 - starRingEnd ℂ x * φ w)
      have hg₂ : Complex.IsSchwarzMap g₂ := isSchwarzMap_dslope_schwarz hg hx_lt
      have hg₂_an : AnalyticAt ℂ g₂ 0 :=
        analyticAt_zero_of_differentiableOn_ball one_pos hg₂.differentiableOn
      have hrel₂ : (fun w ↦ g₂ w * (1 - starRingEnd ℂ x * φ w)) =ᶠ[𝓝 (0 : ℂ)]
          fun w ↦ φ w - x := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with w hw
        have hw1 : ‖φ w‖ ≤ 1 := hg.norm_dslope_le_one hw
        have hden : 1 - starRingEnd ℂ x * φ w ≠ 0 := by
          have hprod : ‖starRingEnd ℂ x * φ w‖ < 1 := by
            rw [norm_mul, Complex.norm_conj]
            nlinarith [norm_nonneg x, norm_nonneg (φ w)]
          intro h0
          have heq : starRingEnd ℂ x * φ w = 1 := by linear_combination -h0
          have hnorm : ‖starRingEnd ℂ x * φ w‖ = 1 := by
            simpa using congrArg norm heq
          linarith
        dsimp only [g₂]
        exact div_mul_cancel₀ _ hden
      have hden₂_an : AnalyticAt ℂ (fun w ↦ 1 - starRingEnd ℂ x * φ w) 0 :=
        analyticAt_const.sub (analyticAt_const.mul hφ_an)
      have hmul₂_1 :
          Complex.taylorCoeffZero (g₂ * fun w ↦ 1 - starRingEnd ℂ x * φ w) 1 =
            Complex.taylorCoeffZero (fun w ↦ φ w - x) 1 := by
        change iteratedDeriv 1 (fun w ↦ g₂ w * (1 - starRingEnd ℂ x * φ w)) 0 /
          ((1 : ℕ).factorial : ℂ) = iteratedDeriv 1 (fun w ↦ φ w - x) 0 / ((1 : ℕ).factorial : ℂ)
        rw [hrel₂.iteratedDeriv_eq 1]
      rw [taylorCoeffZero_mul hg₂_an hden₂_an 1, Finset.sum_range_succ, Finset.sum_range_one,
        hg₂.taylorCoeffZero_zero, zero_mul, zero_add] at hmul₂_1
      have hd₂0 : Complex.taylorCoeffZero (fun w ↦ 1 - starRingEnd ℂ x * φ w) 0 =
          ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.taylorCoeffZero_zero]
        simp [hx_eq, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_one,
          ← Complex.ofReal_sub]
      have hr₂1 : Complex.taylorCoeffZero (fun w ↦ φ w - x) 1 = Complex.taylorCoeffZero φ 1 := by
        have hsub : (fun w ↦ φ w - x) = φ - fun _ ↦ x := rfl
        rw [hsub, taylorCoeffZero_sub hφ_an analyticAt_const 1, taylorCoeffZero_const_succ x 0]
        simp [Complex.taylorCoeffZero_one]
      rw [hd₂0, hr₂1] at hmul₂_1
      let z : ℂ := Complex.taylorCoeffZero g₂ 1
      have hz_le : ‖z‖ ≤ 1 := hg₂.norm_taylorCoeffZero_le_one 1
      refine ⟨t₁, x, z, ht₁_le, hx_le, hz_le, ?_, ?_, ?_⟩
      · rw [Complex.taylorCoeffZero_one]
      · rw [hω_coeff 1, hψ1_rel, hg1_eq, hx_eq, h1t₁_cast]
      · rw [hω_coeff 2, hψ2_rel, hg1_eq, hg2_eq, hx_eq, ← hmul₂_1, h1t₁_cast]
        dsimp only [z]
        ring

private lemma taylorCoeffZero_cayleySchwarzMap_one_two_three {h : ℂ → ℂ}
    (hh : Complex.IsNormalizedCaratheodory h) :
    let ω := Complex.cayleySchwarzMap h
    Complex.IsSchwarzMap ω ∧
      Complex.taylorCoeffZero h 1 = 2 * Complex.taylorCoeffZero ω 1 ∧
      Complex.taylorCoeffZero h 2 =
        2 * Complex.taylorCoeffZero ω 2 + 2 * Complex.taylorCoeffZero ω 1 ^ 2 ∧
      Complex.taylorCoeffZero h 3 =
        2 * Complex.taylorCoeffZero ω 3 +
          4 * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
          2 * Complex.taylorCoeffZero ω 1 ^ 3 := by
  intro ω
  obtain ⟨hω_diff, hω0, hω_norm, hh_eq⟩ := hh.cayleySchwarzMap_spec
  have hω : Complex.IsSchwarzMap ω := Complex.isSchwarzMap_iff.mpr
    ⟨hω_diff, fun z hz ↦ mem_ball_zero_iff.mpr ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)),
      hω0⟩
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    (Complex.isCaratheodoryOnDisc_iff.mp (Complex.isNormalizedCaratheodory_iff.mp hh).1).1
  have hh_an : AnalyticAt ℂ h 0 := analyticAt_zero_of_differentiableOn_ball one_pos hh_diff
  have hω_an : AnalyticAt ℂ ω 0 := analyticAt_zero_of_differentiableOn_ball one_pos hω_diff
  have hh0 : Complex.taylorCoeffZero h 0 = 1 := by
    rw [Complex.taylorCoeffZero_zero, (Complex.isNormalizedCaratheodory_iff.mp hh).2]
  have hrel : (fun z ↦ h z * (1 - ω z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + ω z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have h1ω : 1 - ω z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
    rw [hh_eq z hz, div_mul_cancel₀ _ h1ω]
  have h1ω_an : AnalyticAt ℂ (fun z ↦ 1 - ω z) 0 := analyticAt_const.sub hω_an
  have hc_eq : ∀ n : ℕ,
      Complex.taylorCoeffZero (h * fun z ↦ 1 - ω z) n =
        Complex.taylorCoeffZero (fun z ↦ 1 + ω z) n := fun n ↦ by
    change iteratedDeriv n (fun z ↦ h z * (1 - ω z)) 0 / (n.factorial : ℂ) =
      iteratedDeriv n (fun z ↦ 1 + ω z) 0 / (n.factorial : ℂ)
    rw [hrel.iteratedDeriv_eq n]
  have hd0 : Complex.taylorCoeffZero (fun z ↦ 1 - ω z) 0 = 1 := by
    rw [Complex.taylorCoeffZero_zero]
    change 1 - Complex.cayleySchwarzMap h 0 = 1
    rw [hω0, sub_zero]
  have hd_succ : ∀ k : ℕ,
      Complex.taylorCoeffZero (fun z ↦ 1 - ω z) (k + 1) = -Complex.taylorCoeffZero ω (k + 1) := by
    intro k
    have hsub : (fun z ↦ 1 - ω z) = (fun _ ↦ (1 : ℂ)) - ω := rfl
    rw [hsub, taylorCoeffZero_sub analyticAt_const hω_an (k + 1), taylorCoeffZero_const_succ 1 k]
    simp
  have hr_succ : ∀ k : ℕ,
      Complex.taylorCoeffZero (fun z ↦ 1 + ω z) (k + 1) = Complex.taylorCoeffZero ω (k + 1) := by
    intro k
    have hadd : (fun z ↦ 1 + ω z) = (fun _ ↦ (1 : ℂ)) + ω := rfl
    rw [hadd, taylorCoeffZero_add analyticAt_const hω_an (k + 1), taylorCoeffZero_const_succ 1 k]
    simp
  have hc1 : Complex.taylorCoeffZero h 1 = 2 * Complex.taylorCoeffZero ω 1 := by
    have h1 := hc_eq 1
    rw [taylorCoeffZero_mul hh_an h1ω_an 1, Finset.sum_range_succ, Finset.sum_range_one,
      hh0, hd0, hd_succ 0, hr_succ 0] at h1
    linear_combination h1
  have hc2 : Complex.taylorCoeffZero h 2 =
      2 * Complex.taylorCoeffZero ω 2 + 2 * Complex.taylorCoeffZero ω 1 ^ 2 := by
    have h2 := hc_eq 2
    rw [taylorCoeffZero_mul hh_an h1ω_an 2, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hh0, hd0, hd_succ 0, hd_succ 1, hr_succ 1, hc1] at h2
    linear_combination h2
  have hc3 : Complex.taylorCoeffZero h 3 =
      2 * Complex.taylorCoeffZero ω 3 +
        4 * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
        2 * Complex.taylorCoeffZero ω 1 ^ 3 := by
    have h3 := hc_eq 3
    rw [taylorCoeffZero_mul hh_an h1ω_an 3, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, hh0, hd0, hd_succ 0, hd_succ 1, hd_succ 2,
      hr_succ 2, hc1, hc2] at h3
    linear_combination h3
  exact ⟨hω, hc1, hc2, hc3⟩

/-- **General third-coefficient Carathéodory representation.** For every `h ∈ 𝒫`
(`Complex.IsNormalizedCaratheodory h`), there exist `x, z : ℂ` with `‖x‖ ≤ 1` and `‖z‖ ≤ 1`
such that `2 h_2 = h_1^2 + (4 - ‖h_1‖^2) x` and
`4 h_3 = h_1^3 + 2 h_1 (4 - ‖h_1‖^2) x - conj(h_1)(4 - ‖h_1‖^2) x^2 +`
`2 (4 - ‖h_1‖^2)(1 - ‖x‖^2) z`. -/
theorem exists_coeff_two_three_general_of_isNormalizedCaratheodory {h : ℂ → ℂ}
    (hh : Complex.IsNormalizedCaratheodory h) :
    ∃ x z : ℂ, ‖x‖ ≤ 1 ∧ ‖z‖ ≤ 1 ∧
      2 * Complex.taylorCoeffZero h 2 =
        Complex.taylorCoeffZero h 1 ^ 2 +
          ((4 - ‖Complex.taylorCoeffZero h 1‖ ^ 2 : ℝ) : ℂ) * x ∧
      4 * Complex.taylorCoeffZero h 3 =
        Complex.taylorCoeffZero h 1 ^ 3 +
          2 * Complex.taylorCoeffZero h 1 *
            ((4 - ‖Complex.taylorCoeffZero h 1‖ ^ 2 : ℝ) : ℂ) * x -
          starRingEnd ℂ (Complex.taylorCoeffZero h 1) *
            ((4 - ‖Complex.taylorCoeffZero h 1‖ ^ 2 : ℝ) : ℂ) * x ^ 2 +
          2 * ((4 - ‖Complex.taylorCoeffZero h 1‖ ^ 2 : ℝ) : ℂ) *
            ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z := by
  obtain ⟨hω, hc1, hc2, hc3⟩ := taylorCoeffZero_cayleySchwarzMap_one_two_three hh
  obtain ⟨t₁, x, z, _, hx, hz, hω1, hω2, hω3⟩ := exists_schwarz_coeff_one_two_three_repr hω
  refine ⟨x, z, hx, hz, ?_, ?_⟩
  · rw [hc1, hc2, hω1, hω2, norm_mul, Complex.norm_ofNat]
    push_cast
    ring
  · rw [hc1, hc3, hω1, hω2, hω3, norm_mul, Complex.norm_ofNat, map_mul, map_ofNat]
    push_cast
    ring

/-- Third-coefficient representation (eqs. (1.10)–(1.11), `Hankel-Sabir-etal-2023.tex:256-268`):
if `h ∈ 𝒫` (`Complex.IsNormalizedCaratheodory h`) satisfies `(Complex.taylorCoeffZero h 1).im = 0`
(in particular after rotating `h` so `h_1 ≥ 0`), then there exist `x, z : ℂ` with `‖x‖ ≤ 1` and
`‖z‖ ≤ 1` such that `2 h_2 = h_1^2 + x (4 - h_1^2)` and
`4 h_3 = h_1^3 + 2 (4 - h_1^2) h_1 x - h_1 (4 - h_1^2) x^2 + 2 (4 - h_1^2)(1 - ‖x‖^2) z`. -/
theorem exists_coeff_two_three_of_isNormalizedCaratheodory_of_im_zero {h : ℂ → ℂ}
    (hh : Complex.IsNormalizedCaratheodory h) (him : (Complex.taylorCoeffZero h 1).im = 0) :
    ∃ x z : ℂ, ‖x‖ ≤ 1 ∧ ‖z‖ ≤ 1 ∧
      2 * Complex.taylorCoeffZero h 2 =
        Complex.taylorCoeffZero h 1 ^ 2 + x * (4 - Complex.taylorCoeffZero h 1 ^ 2) ∧
      4 * Complex.taylorCoeffZero h 3 =
        Complex.taylorCoeffZero h 1 ^ 3 +
          2 * (4 - Complex.taylorCoeffZero h 1 ^ 2) * Complex.taylorCoeffZero h 1 * x -
          Complex.taylorCoeffZero h 1 * (4 - Complex.taylorCoeffZero h 1 ^ 2) * x ^ 2 +
          2 * (4 - Complex.taylorCoeffZero h 1 ^ 2) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z := by
  obtain ⟨x, z, hx, hz, h2, h3⟩ := exists_coeff_two_three_general_of_isNormalizedCaratheodory hh
  have hconj : starRingEnd ℂ (Complex.taylorCoeffZero h 1) = Complex.taylorCoeffZero h 1 :=
    Complex.conj_eq_iff_im.mpr him
  have hnorm_sq : ((4 - ‖Complex.taylorCoeffZero h 1‖ ^ 2 : ℝ) : ℂ) =
      4 - Complex.taylorCoeffZero h 1 ^ 2 := by
    have hns : (‖Complex.taylorCoeffZero h 1‖ ^ 2 : ℂ) = Complex.taylorCoeffZero h 1 ^ 2 := by
      rw [← Complex.conj_mul', hconj, sq]
    push_cast
    rw [hns]
  rw [hnorm_sq] at h2
  rw [hnorm_sq, hconj] at h3
  refine ⟨x, z, hx, hz, ?_, ?_⟩
  · linear_combination h2
  · linear_combination h3

/-- Counterexample showing eqs. (1.10)–(1.11) (`Hankel-Sabir-etal-2023.tex:256-268`) require
$\mathrm{Im}(h_1) = 0$: the function
`h(z) = (1 + z^2) / (1 - (I / 2) z - z^2) = Complex.caratheodoryExtremalTwo (I / 4) 1` belongs
to `Complex.IsNormalizedCaratheodory` (`𝒫`) with `h_1 = I / 2`, `h_2 = 7 / 4`, and
`h_3 = 11 I / 8`, which uniquely forces `x = 15 / 17` and `z = 15 I / 8` (`‖z‖ = 15 / 8 > 1`)
in eqs. (1.10)–(1.11). -/
theorem exists_isNormalizedCaratheodory_violating_lem1_2_unrotated :
    ∃ h : ℂ → ℂ, Complex.IsNormalizedCaratheodory h ∧
      ¬ ∃ x z : ℂ, ‖x‖ ≤ 1 ∧ ‖z‖ ≤ 1 ∧
        2 * Complex.taylorCoeffZero h 2 =
          Complex.taylorCoeffZero h 1 ^ 2 + x * (4 - Complex.taylorCoeffZero h 1 ^ 2) ∧
        4 * Complex.taylorCoeffZero h 3 =
          Complex.taylorCoeffZero h 1 ^ 3 +
            2 * (4 - Complex.taylorCoeffZero h 1 ^ 2) * Complex.taylorCoeffZero h 1 * x -
            Complex.taylorCoeffZero h 1 * (4 - Complex.taylorCoeffZero h 1 ^ 2) * x ^ 2 +
            2 * (4 - Complex.taylorCoeffZero h 1 ^ 2) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z := by
  let h : ℂ → ℂ := Complex.caratheodoryExtremalTwo (I / 4) 1
  have hh : Complex.IsNormalizedCaratheodory h :=
    Complex.isNormalizedCaratheodory_caratheodoryExtremalTwo (by norm_num) (by norm_num)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    (Complex.isCaratheodoryOnDisc_iff.mp (Complex.isNormalizedCaratheodory_iff.mp hh).1).1
  have hh_an : AnalyticAt ℂ h 0 := analyticAt_zero_of_differentiableOn_ball one_pos hh_diff
  have hh0 : Complex.taylorCoeffZero h 0 = 1 := by
    rw [Complex.taylorCoeffZero_zero]
    dsimp only [h]
    exact Complex.caratheodoryExtremalTwo_zero (I / 4) 1
  have hh1 : Complex.taylorCoeffZero h 1 = I / 2 := by
    rw [Complex.taylorCoeffZero_one]
    dsimp only [h]
    rw [Complex.deriv_caratheodoryExtremalTwo_zero]
    ring
  have hh2 : Complex.taylorCoeffZero h 2 = 7 / 4 := by
    rw [Complex.taylorCoeffZero_two]
    dsimp only [h]
    rw [Complex.iteratedDeriv_two_caratheodoryExtremalTwo_zero_div_two]
    have hnorm : (‖I / 4‖ ^ 2 : ℝ) = 1 / 16 := by
      rw [norm_div, Complex.norm_I, Complex.norm_ofNat]
      norm_num
    rw [hnorm]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  let D : ℂ → ℂ := fun w ↦ 1 - (I / 2) * w - w ^ 2
  let N : ℂ → ℂ := fun w ↦ 1 + w ^ 2
  have hD_an : AnalyticAt ℂ D 0 :=
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).sub (analyticAt_id.pow 2)
  have hN_an : AnalyticAt ℂ N 0 := analyticAt_const.add (analyticAt_id.pow 2)
  have hrel : (fun w ↦ h w * D w) =ᶠ[𝓝 (0 : ℂ)] N := by
    have hD0 : D 0 ≠ 0 := by simp [D]
    have hcont : ContinuousAt D 0 := hD_an.continuousAt
    filter_upwards [hcont.eventually_ne hD0] with w hw
    have hh_w : h w = N w / D w := by
      simp only [h, Complex.caratheodoryExtremalTwo_apply, N, D]
      have hnum : 1 + (starRingEnd ℂ (I / 4) * 1 + I / 4) * w + 1 * w ^ 2 = 1 + w ^ 2 := by
        simp only [map_div₀, Complex.conj_I, map_ofNat]
        ring
      have hden : 1 + (starRingEnd ℂ (I / 4) * 1 - I / 4) * w - 1 * w ^ 2 =
          1 - (I / 2) * w - w ^ 2 := by
        simp only [map_div₀, Complex.conj_I, map_ofNat]
        ring
      rw [hnum, hden]
    rw [hh_w, div_mul_cancel₀ _ hw]
  have hD_coeffs :
      Complex.taylorCoeffZero D 0 = 1 ∧
        Complex.taylorCoeffZero D 1 = -(I / 2) ∧
        Complex.taylorCoeffZero D 2 = -1 ∧
        Complex.taylorCoeffZero D 3 = 0 := by
    let cD : ℕ → ℂ := fun n ↦
      if n = 0 then (1 : ℂ) else if n = 1 then -(I / 2) else if n = 2 then -1 else 0
    have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ cD n * w ^ n) (D w) := by
      intro w _
      have hs : Summable (fun n : ℕ ↦ cD n * w ^ n) :=
        summable_of_ne_finset_zero (s := Finset.range 4) fun m hm ↦ by
          have hm4 : 4 ≤ m := by simpa [Finset.mem_range] using hm
          simp [cD, show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega]
      have htsum : ∑' n : ℕ, cD n * w ^ n = D w := by
        rw [tsum_eq_sum (s := Finset.range 4) fun m hm ↦ by
          have hm4 : 4 ≤ m := by simpa [Finset.mem_range] using hm
          simp [cD, show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega]]
        simp [Finset.sum_range_succ, cD, D]
        ring
      exact htsum ▸ hs.hasSum
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [cD] using Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum 0
    · simpa [cD] using Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum 1
    · simpa [cD] using Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum 2
    · simpa [cD] using Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum 3
  have hN3 : Complex.taylorCoeffZero N 3 = 0 := by
    let cN : ℕ → ℂ := fun n ↦ if n = 0 then (1 : ℂ) else if n = 2 then 1 else 0
    have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ cN n * w ^ n) (N w) := by
      intro w _
      have hs : Summable (fun n : ℕ ↦ cN n * w ^ n) :=
        summable_of_ne_finset_zero (s := Finset.range 4) fun m hm ↦ by
          have hm4 : 4 ≤ m := by simpa [Finset.mem_range] using hm
          simp [cN, show m ≠ 0 by omega, show m ≠ 2 by omega]
      have htsum : ∑' n : ℕ, cN n * w ^ n = N w := by
        rw [tsum_eq_sum (s := Finset.range 4) fun m hm ↦ by
          have hm4 : 4 ≤ m := by simpa [Finset.mem_range] using hm
          simp [cN, show m ≠ 0 by omega, show m ≠ 2 by omega]]
        simp [Finset.sum_range_succ, cN, N]
      exact htsum ▸ hs.hasSum
    simpa [cN] using Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum 3
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (I : ℂ) ^ 3 = -I := by
    calc (I : ℂ) ^ 3 = I ^ 2 * I := by ring
      _ = -1 * I := by rw [hI2]
      _ = -I := by ring
  have hh3 : Complex.taylorCoeffZero h 3 = 11 * I / 8 := by
    have h3 : Complex.taylorCoeffZero (h * D) 3 = Complex.taylorCoeffZero N 3 := by
      change iteratedDeriv 3 (fun w ↦ h w * D w) 0 / ((3 : ℕ).factorial : ℂ) =
        iteratedDeriv 3 N 0 / ((3 : ℕ).factorial : ℂ)
      rw [hrel.iteratedDeriv_eq 3]
    rw [taylorCoeffZero_mul hh_an hD_an 3, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, hh0, hh1, hh2, hD_coeffs.1, hD_coeffs.2.1,
      hD_coeffs.2.2.1, hD_coeffs.2.2.2, hN3] at h3
    linear_combination h3
  refine ⟨h, hh, ?_⟩
  rintro ⟨x, z, _, hz, heq2, heq3⟩
  rw [hh1, hh2] at heq2
  have h17 : (I / 2 : ℂ) ^ 2 = -(1 / 4 : ℂ) := by
    calc (I / 2 : ℂ) ^ 2 = I ^ 2 / 4 := by ring
      _ = -(1 / 4 : ℂ) := by rw [hI2]; ring
  rw [h17] at heq2
  have hx_val : x = 15 / 17 := by
    linear_combination -(4 / 17 : ℂ) * heq2
  have hx_norm_sq : ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) = 64 / 289 := by
    rw [hx_val]
    norm_num
  rw [hh1, hh3, h17, hx_norm_sq, hx_val] at heq3
  have hI2_cube : (I / 2 : ℂ) ^ 3 = -(I / 8) := by
    calc (I / 2 : ℂ) ^ 3 = I ^ 3 / 8 := by ring
      _ = -(I / 8) := by rw [hI3]; ring
  rw [hI2_cube] at heq3
  have hz_val : z = 15 * I / 8 := by
    linear_combination -(17 / 32 : ℂ) * heq3
  have hz_norm : ‖z‖ = 15 / 8 := by
    rw [hz_val]
    norm_num
  linarith

/-! ### $m$-fold symmetric Carathéodory root extraction (eq. (1.6)) -/

private lemma eball_zero_one_eq_ball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
  simpa using Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1)

private lemma pow_mem_ball_zero_one {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z ^ m ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  simpa [norm_pow] using pow_lt_one₀ (norm_nonneg z) hz (by omega)

/-- **Equation (1.6) (`Hankel-Sabir-etal-2023.tex:208`).** Every $m$-fold symmetric Carathéodory
function `h ∈ 𝒫_m` (`Complex.IsMFoldSymmetricCaratheodory m h`) is of the form
`h(z) = h_red(z^m)` on `Metric.ball (0 : ℂ) 1` for a normalized Carathéodory function
`h_red ∈ 𝒫` (`Complex.IsNormalizedCaratheodory h_red`) satisfying
`Complex.taylorCoeffZero h_red k = Complex.taylorCoeffZero h (m * k)` for all `k : ℕ`. -/
theorem exists_reduced_isNormalizedCaratheodory {m : ℕ} {h : ℂ → ℂ}
    (hh : Complex.IsMFoldSymmetricCaratheodory m h) :
    ∃ h_red : ℂ → ℂ, Complex.IsNormalizedCaratheodory h_red ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, h_red (z ^ m) = h z) ∧
      ∀ k : ℕ, Complex.taylorCoeffZero h_red k = Complex.taylorCoeffZero h (m * k) := by
  have hm : 1 ≤ m := hh.one_le
  let a : ℕ → ℂ := fun k ↦ Complex.taylorCoeffZero h (m * k)
  let h_red : ℂ → ℂ := fun u ↦ ∑' k : ℕ, a k * u ^ k
  have hsum : ∀ u ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * u ^ k) (h_red u) := by
    intro u hu
    refine Summable.hasSum ?_
    by_cases hu0 : u = 0
    · subst hu0
      exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
        simp [zero_pow (Finset.notMem_singleton.mp hk)]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
      let r : ℝ := ‖u‖ ^ (1 / (m : ℝ))
      have hr0 : 0 < r := Real.rpow_pos_of_pos hu_pos _
      have hr1 : r < 1 := Real.rpow_lt_one hu_pos.le (mem_ball_zero_iff.mp hu) (by positivity)
      have hrm : r ^ m = ‖u‖ := by
        rw [← Real.rpow_natCast r m, ← Real.rpow_mul hu_pos.le,
          one_div_mul_cancel hm_pos.ne', Real.rpow_one]
      have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr0.le]; exact hr1
      refine Summable.of_norm ((hh.hasSum_ball hr_mem).summable.norm.congr fun k ↦ ?_)
      dsimp only [a]
      rw [norm_mul, norm_pow, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hr0.le,
        pow_mul, hrm]
  have hrad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hmem : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ρ.coe_nonneg]; exact_mod_cast hρ
    have hlim : Tendsto (fun k : ℕ ↦ ‖a k * ((ρ : ℝ) : ℂ) ^ k‖) atTop (𝓝 0) := by
      simpa [Nat.cofinite_eq_atTop] using (hsum _ hmem).summable.tendsto_cofinite_zero.norm
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
    exact FormalMultilinearSeries.le_radius_of_bound _ C fun k ↦ by
      simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_real,
        Real.norm_of_nonneg ρ.coe_nonneg, Real.norm_of_nonneg (norm_nonneg _)] using
        mem_closedBall_zero_iff.mp (hC ⟨k, rfl⟩)
  have hfp : HasFPowerSeriesOnBall h_red (FormalMultilinearSeries.ofScalars ℂ a) 0 1 :=
    { r_le := hrad
      r_pos := zero_lt_one
      hasSum := fun {y} hy ↦ by
        rw [eball_zero_one_eq_ball] at hy
        rw [zero_add]
        exact (hsum y hy).congr_fun fun k ↦ by
          rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] }
  have hdiff : DifferentiableOn ℂ h_red (Metric.ball 0 1) := by
    rw [← eball_zero_one_eq_ball]
    exact hfp.analyticOnNhd.differentiableOn
  have hcoeff : ∀ k : ℕ, Complex.taylorCoeffZero h_red k = a k :=
    fun k ↦ Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum k
  have hcomp : ∀ z ∈ Metric.ball (0 : ℂ) 1, h_red (z ^ m) = h z := by
    intro z hz
    have hs1 : HasSum (fun k : ℕ ↦ Complex.taylorCoeffZero h (m * k) * z ^ (m * k))
        (h_red (z ^ m)) :=
      (hsum (z ^ m) (pow_mem_ball_zero_one hm hz)).congr_fun fun k ↦ by
        dsimp only [a]; rw [← pow_mul]
    exact hs1.unique (hh.hasSum_ball hz)
  have h0 : h_red 0 = 1 := by
    have h0' := hcomp 0 (mem_ball_self one_pos)
    rw [zero_pow (by omega : m ≠ 0)] at h0'
    exact h0'.trans (Complex.isNormalizedCaratheodory_iff.mp hh.isNormalizedCaratheodory).2
  have hre : ∀ u ∈ Metric.ball (0 : ℂ) 1, 0 < (h_red u).re := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; rw [h0]; simp
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
      let z : ℂ := Complex.exp (Complex.log u / (m : ℂ))
      have hzm : z ^ m = u := by
        dsimp only [z]
        rw [← Complex.exp_nat_mul,
          show (m : ℂ) * (Complex.log u / (m : ℂ)) = Complex.log u by field_simp [hm_ne],
          Complex.exp_log hu0]
      have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]
        dsimp only [z]
        rw [Complex.norm_exp, show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re,
          Complex.log_re, div_eq_mul_inv, ← Real.rpow_def_of_pos hu_pos]
        exact Real.rpow_lt_one hu_pos.le (mem_ball_zero_iff.mp hu) (by positivity)
      rw [← hzm, hcomp z hz_mem]
      exact hh.isNormalizedCaratheodory.re_pos hz_mem
  refine ⟨h_red, Complex.isNormalizedCaratheodory_iff.mpr
    ⟨Complex.isCaratheodoryOnDisc_iff.mpr ⟨hdiff, fun u hu ↦ (hre u hu).le⟩, h0⟩, hcomp, hcoeff⟩

/-- Application of Lemma 1.2 (eqs. (1.10)–(1.11)) to `(h_m, h_{2m}, h_{3m})` for an $m$-fold
symmetric Carathéodory function `h ∈ 𝒫_m` with `(Complex.taylorCoeffZero h m).im = 0`. -/
theorem exists_mFold_coeff_two_three_of_im_zero {m : ℕ} {h : ℂ → ℂ}
    (hh : Complex.IsMFoldSymmetricCaratheodory m h) (him : (Complex.taylorCoeffZero h m).im = 0) :
    ∃ x z : ℂ, ‖x‖ ≤ 1 ∧ ‖z‖ ≤ 1 ∧
      2 * Complex.taylorCoeffZero h (2 * m) =
        Complex.taylorCoeffZero h m ^ 2 + x * (4 - Complex.taylorCoeffZero h m ^ 2) ∧
      4 * Complex.taylorCoeffZero h (3 * m) =
        Complex.taylorCoeffZero h m ^ 3 +
          2 * (4 - Complex.taylorCoeffZero h m ^ 2) * Complex.taylorCoeffZero h m * x -
          Complex.taylorCoeffZero h m * (4 - Complex.taylorCoeffZero h m ^ 2) * x ^ 2 +
          2 * (4 - Complex.taylorCoeffZero h m ^ 2) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * z := by
  obtain ⟨h_red, hh_red, _, hcoeff⟩ := exists_reduced_isNormalizedCaratheodory hh
  have hc1 : Complex.taylorCoeffZero h_red 1 = Complex.taylorCoeffZero h m := by
    simpa [mul_one] using hcoeff 1
  have hc2 : Complex.taylorCoeffZero h_red 2 = Complex.taylorCoeffZero h (2 * m) := by
    simpa [mul_comm 2 m] using hcoeff 2
  have hc3 : Complex.taylorCoeffZero h_red 3 = Complex.taylorCoeffZero h (3 * m) := by
    simpa [mul_comm 3 m] using hcoeff 3
  obtain ⟨x, z, hx, hz, h2, h3⟩ :=
    exists_coeff_two_three_of_isNormalizedCaratheodory_of_im_zero hh_red (hc1.symm ▸ him)
  rw [hc1, hc2] at h2
  rw [hc1, hc3] at h3
  exact ⟨x, z, hx, hz, h2, h3⟩

end Papers.arxiv_2304_11695
