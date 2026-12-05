module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biswajit Rath, K. Sanjay Kumar, D. Vamshee
   Krishna, "The sharp bound of the third order Hankel determinant for inverse of Ozaki
   close-to-convex functions", arXiv:2310.02666, https://arxiv.org/abs/2310.02666. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02666.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Lagrange Inversion, Ozaki Coefficient Formulas, and Rotational Invariance of $H_{3,1}(f^{-1})$

Derives the fifth-order Lagrange inversion formulas for the Taylor coefficients $t_1, \dots, t_5$
of a local or global holomorphic inverse $f^{-1}$, expresses the Taylor coefficients
$a_2, \dots, a_5$ of $f \in \mathcal{F}$ and $t_2, \dots, t_5$ of $f^{-1}$ in terms of the
Carathéodory coefficients $c_1, \dots, c_4$ of `ozakiCaratheodoryTransform f`, expands
$H_{3,1}(f^{-1})$ as a weighted-homogeneous degree-six polynomial in $c_1, \dots, c_4$, and
establishes unit-circle rotational invariance of `‖thirdHankelDet (Complex.localInvZero f)‖`.

## Main declarations

- `Papers.arxiv_2310_02666.inv_taylorCoeff_one_to_five`: Lagrange inversion formulas for
  $t_1, \dots, t_5$ in terms of $a_2, \dots, a_5$.
- `Papers.arxiv_2310_02666.iteratedDeriv_mul_four_zero`: fourth-order Leibniz rule at the
  origin.
- `Papers.arxiv_2310_02666.ozaki_taylorCoeff_two_to_five`,
  `ozaki_inv_taylorCoeff_two_to_five`: Taylor and inverse Taylor coefficients of $f \in \mathcal{F}$
  in terms of Carathéodory coefficients $c_1, \dots, c_4$.
- `Papers.arxiv_2310_02666.thirdHankelDet_localInv_eq_caratheodory`,
  `thirdHankelDet_localInvZero_eq_caratheodory`, `thirdHankelDet_invFunOn_eq_caratheodory`:
  degree-six Carathéodory formula for $H_{3,1}(f^{-1})$.
- `Papers.arxiv_2310_02666.norm_thirdHankelDet_localInvZero_rotate`: rotational invariance of
  $|H_{3,1}(f^{-1})|$ for $f \in \mathcal{F}$ and $\|u\| = 1$.

## Source correspondence

In `main.tex` (`arXiv:2310.02666`):
- Eq. (2.1)–(2.4): `inv_taylorCoeff_one_to_five`.
- Eq. (2.2), Eq. (2.5): `ozaki_taylorCoeff_two_to_five`, `ozaki_inv_taylorCoeff_two_to_five`.
- Eq. (2.6), Eq. (2.7): `thirdHankelDet_localInv_eq_caratheodory`,
  `thirdHankelDet_localInvZero_eq_caratheodory`, `thirdHankelDet_invFunOn_eq_caratheodory`.
- Rotational invariance (`main.tex` lines 128, 140, 373):
  `norm_thirdHankelDet_localInvZero_rotate`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2310_02666

noncomputable section

/-! ### Higher-order chain rule at the origin and Lagrange inversion -/

private lemma differentiableOn_iteratedDeriv_of_isOpen {f : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) :
    ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k f) U
  | 0 => by simpa using hf
  | k + 1 => by
      rw [iteratedDeriv_succ]
      exact (differentiableOn_iteratedDeriv_of_isOpen hf hU k).deriv hU

private lemma hasDerivAt_iteratedDeriv_of_mem {f : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (k : ℕ) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f z) z := by
  rw [iteratedDeriv_succ]
  exact ((differentiableOn_iteratedDeriv_of_isOpen hf hU k).differentiableAt
    (hU.mem_nhds hz)).hasDerivAt

private lemma hasDerivAt_iteratedDeriv_comp {f g : ℂ → ℂ} {U V : Set ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (hg : DifferentiableOn ℂ g V) (hV : IsOpen V)
    (hmaps : MapsTo g V U) (k : ℕ) {w : ℂ} (hw : w ∈ V) :
    HasDerivAt (fun x ↦ iteratedDeriv k f (g x))
      (iteratedDeriv (k + 1) f (g w) * deriv g w) w := by
  simpa [Function.comp_def, smul_eq_mul, mul_comm] using
    HasDerivAt.scomp w (hasDerivAt_iteratedDeriv_of_mem hf hU k (hmaps hw))
      ((hg.differentiableAt (hV.mem_nhds hw)).hasDerivAt)

private lemma deriv_comp_five_zero {f g : ℂ → ℂ} {U V : Set ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (hg : DifferentiableOn ℂ g V) (hV : IsOpen V)
    (hmaps : MapsTo g V U) (h0 : (0 : ℂ) ∈ V) (hg0 : g 0 = 0) :
    iteratedDeriv 1 (f ∘ g) 0 = iteratedDeriv 1 f 0 * iteratedDeriv 1 g 0 ∧
    iteratedDeriv 2 (f ∘ g) 0 =
      iteratedDeriv 2 f 0 * iteratedDeriv 1 g 0 ^ 2 + iteratedDeriv 1 f 0 * iteratedDeriv 2 g 0 ∧
    iteratedDeriv 3 (f ∘ g) 0 =
      iteratedDeriv 3 f 0 * iteratedDeriv 1 g 0 ^ 3 +
        3 * iteratedDeriv 2 f 0 * iteratedDeriv 1 g 0 * iteratedDeriv 2 g 0 +
        iteratedDeriv 1 f 0 * iteratedDeriv 3 g 0 ∧
    iteratedDeriv 4 (f ∘ g) 0 =
      iteratedDeriv 4 f 0 * iteratedDeriv 1 g 0 ^ 4 +
        6 * iteratedDeriv 3 f 0 * iteratedDeriv 1 g 0 ^ 2 * iteratedDeriv 2 g 0 +
        3 * iteratedDeriv 2 f 0 * iteratedDeriv 2 g 0 ^ 2 +
        4 * iteratedDeriv 2 f 0 * iteratedDeriv 1 g 0 * iteratedDeriv 3 g 0 +
        iteratedDeriv 1 f 0 * iteratedDeriv 4 g 0 ∧
    iteratedDeriv 5 (f ∘ g) 0 =
      iteratedDeriv 5 f 0 * iteratedDeriv 1 g 0 ^ 5 +
        10 * iteratedDeriv 4 f 0 * iteratedDeriv 1 g 0 ^ 3 * iteratedDeriv 2 g 0 +
        15 * iteratedDeriv 3 f 0 * iteratedDeriv 1 g 0 * iteratedDeriv 2 g 0 ^ 2 +
        10 * iteratedDeriv 3 f 0 * iteratedDeriv 1 g 0 ^ 2 * iteratedDeriv 3 g 0 +
        10 * iteratedDeriv 2 f 0 * iteratedDeriv 2 g 0 * iteratedDeriv 3 g 0 +
        5 * iteratedDeriv 2 f 0 * iteratedDeriv 1 g 0 * iteratedDeriv 4 g 0 +
        iteratedDeriv 1 f 0 * iteratedDeriv 5 g 0 := by
  have hd_f : ∀ k {w}, w ∈ V → HasDerivAt (fun x ↦ iteratedDeriv k f (g x))
      (iteratedDeriv (k + 1) f (g w) * iteratedDeriv 1 g w) w := fun k w hw ↦ by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_comp hf hU hg hV hmaps k hw
  have hd_g : ∀ k {w}, w ∈ V → HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g w) w :=
    fun k w hw ↦ hasDerivAt_iteratedDeriv_of_mem hg hV k hw
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ),
      iteratedDeriv 1 (f ∘ g) w = iteratedDeriv 1 f (g w) * iteratedDeriv 1 g w := by
    filter_upwards [hV.mem_nhds h0] with w hw
    rw [iteratedDeriv_one]
    exact (hd_f 0 hw).deriv
  have h2 : ∀ᶠ w in 𝓝 (0 : ℂ),
      iteratedDeriv 2 (f ∘ g) w =
        iteratedDeriv 2 f (g w) * iteratedDeriv 1 g w ^ 2 +
          iteratedDeriv 1 f (g w) * iteratedDeriv 2 g w := by
    filter_upwards [hV.mem_nhds h0, h1.eventually_nhds] with w hw hev
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hev]
    have hd := (hd_f 1 hw).mul (hd_g 1 hw)
    convert hd.deriv using 1
    simp only [iteratedDeriv_one]
    ring
  have h3 : ∀ᶠ w in 𝓝 (0 : ℂ),
      iteratedDeriv 3 (f ∘ g) w =
        iteratedDeriv 3 f (g w) * iteratedDeriv 1 g w ^ 3 +
          3 * iteratedDeriv 2 f (g w) * iteratedDeriv 1 g w * iteratedDeriv 2 g w +
          iteratedDeriv 1 f (g w) * iteratedDeriv 3 g w := by
    filter_upwards [hV.mem_nhds h0, h2.eventually_nhds] with w hw hev
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hev]
    have hd := ((hd_f 2 hw).mul ((hd_g 1 hw).pow 2)).add ((hd_f 1 hw).mul (hd_g 2 hw))
    convert hd.deriv using 1
    simp only [iteratedDeriv_one, Pi.pow_apply, Nat.cast_ofNat]
    norm_num
    ring
  have h4 : ∀ᶠ w in 𝓝 (0 : ℂ),
      iteratedDeriv 4 (f ∘ g) w =
        iteratedDeriv 4 f (g w) * iteratedDeriv 1 g w ^ 4 +
          6 * iteratedDeriv 3 f (g w) * iteratedDeriv 1 g w ^ 2 * iteratedDeriv 2 g w +
          3 * iteratedDeriv 2 f (g w) * iteratedDeriv 2 g w ^ 2 +
          4 * iteratedDeriv 2 f (g w) * iteratedDeriv 1 g w * iteratedDeriv 3 g w +
          iteratedDeriv 1 f (g w) * iteratedDeriv 4 g w := by
    filter_upwards [hV.mem_nhds h0, h3.eventually_nhds] with w hw hev
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hev]
    have hd :=
      (((hd_f 3 hw).mul ((hd_g 1 hw).pow 3)).add
        ((((hd_f 2 hw).const_mul 3).mul (hd_g 1 hw)).mul (hd_g 2 hw))).add
        ((hd_f 1 hw).mul (hd_g 3 hw))
    convert hd.deriv using 1
    simp only [iteratedDeriv_one, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]
    norm_num
    ring
  have h5 : iteratedDeriv 5 (f ∘ g) 0 =
      iteratedDeriv 5 f (g 0) * iteratedDeriv 1 g 0 ^ 5 +
        10 * iteratedDeriv 4 f (g 0) * iteratedDeriv 1 g 0 ^ 3 * iteratedDeriv 2 g 0 +
        15 * iteratedDeriv 3 f (g 0) * iteratedDeriv 1 g 0 * iteratedDeriv 2 g 0 ^ 2 +
        10 * iteratedDeriv 3 f (g 0) * iteratedDeriv 1 g 0 ^ 2 * iteratedDeriv 3 g 0 +
        10 * iteratedDeriv 2 f (g 0) * iteratedDeriv 2 g 0 * iteratedDeriv 3 g 0 +
        5 * iteratedDeriv 2 f (g 0) * iteratedDeriv 1 g 0 * iteratedDeriv 4 g 0 +
        iteratedDeriv 1 f (g 0) * iteratedDeriv 5 g 0 := by
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq h4]
    have hd :=
      (((((hd_f 4 h0).mul ((hd_g 1 h0).pow 4)).add
        ((((hd_f 3 h0).const_mul 6).mul ((hd_g 1 h0).pow 2)).mul (hd_g 2 h0))).add
        (((hd_f 2 h0).const_mul 3).mul ((hd_g 2 h0).pow 2))).add
        ((((hd_f 2 h0).const_mul 4).mul (hd_g 1 h0)).mul (hd_g 3 h0))).add
        ((hd_f 1 h0).mul (hd_g 4 h0))
    convert hd.deriv using 1
    simp only [iteratedDeriv_one, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]
    norm_num
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [hg0] using h1.self_of_nhds
  · simpa [hg0] using h2.self_of_nhds
  · simpa [hg0] using h3.self_of_nhds
  · simpa [hg0] using h4.self_of_nhds
  · simpa [hg0] using h5

/-- Lagrange inversion formulas for the first five Taylor coefficients `t₁, t₂, t₃, t₄, t₅`
of any local holomorphic inverse `finv` (`Complex.IsLocalInverseAtZero f finv`) of
`f ∈ Complex.IsNormalizedAnalytic` in terms of `aₙ = Complex.taylorCoeffZero f n`. -/
theorem inv_taylorCoeff_one_to_five {f finv : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) (hinv : Complex.IsLocalInverseAtZero f finv) :
    let a := Complex.taylorCoeffZero f
    let t := Complex.taylorCoeffZero finv
    t 1 = 1 ∧
    t 2 = -a 2 ∧
    t 3 = -a 3 + 2 * a 2 ^ 2 ∧
    t 4 = -a 4 + 5 * a 2 * a 3 - 5 * a 2 ^ 3 ∧
    t 5 = -a 5 + 6 * a 2 * a 4 - 21 * a 2 ^ 2 * a 3 + 3 * a 3 ^ 2 + 14 * a 2 ^ 4 := by
  intro a t
  obtain ⟨_, hinv0, hcomp_ev⟩ := Complex.isLocalInverseAtZero_iff.mp hinv
  have hf_an : AnalyticAt ℂ f 0 :=
    hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hd : deriv f 0 ≠ 0 := by rw [hf.deriv_zero]; exact one_ne_zero
  let g₀ := hf_an.hasStrictDerivAt.localInverse f (deriv f 0) 0 hd
  have hg₀_an : AnalyticAt ℂ g₀ 0 := by
    have := hf_an.analyticAt_localInverse hd
    rwa [hf.map_zero] at this
  have hg₀_inv : Complex.IsLocalInverseAtZero f g₀ := by
    rw [Complex.isLocalInverseAtZero_iff]
    refine ⟨hg₀_an.differentiableAt, ?_, ?_⟩
    · simpa [g₀, HasStrictDerivAt.localInverse, hf.map_zero] using
        HasStrictFDerivAt.localInverse_apply_image
          (hf_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hd)
    · have := hf_an.hasStrictDerivAt.eventually_right_inverse hd
      rwa [hf.map_zero] at this
  have heq_finv : finv =ᶠ[𝓝 (0 : ℂ)] g₀ :=
    hf.eq_eventuallyEq_of_isLocalInverseAtZero hinv hg₀_inv
  have hfinv_an : AnalyticAt ℂ finv 0 := hg₀_an.congr heq_finv.symm
  obtain ⟨r, hr, hfinv_ball⟩ := hfinv_an.exists_ball_analyticOnNhd
  have hcont0 : ContinuousAt finv 0 := hfinv_an.continuousAt
  have hpre : ∀ᶠ w in 𝓝 (0 : ℂ), finv w ∈ Metric.ball (0 : ℂ) 1 :=
    hcont0.eventually (isOpen_ball.mem_nhds (by rw [hinv0]; exact mem_ball_self one_pos))
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hpre
  let ρ : ℝ := min r δ
  have hρ : 0 < ρ := lt_min hr hδ
  let V : Set ℂ := Metric.ball 0 ρ
  have hV_diff : DifferentiableOn ℂ finv V := fun w hw ↦
    (hfinv_ball w
      (Metric.ball_subset_ball (min_le_left r δ) hw)).differentiableAt.differentiableWithinAt
  have hmaps : MapsTo finv V (Metric.ball 0 1) := fun w hw ↦
    hδ_sub (Metric.ball_subset_ball (min_le_right r δ) hw)
  have hid1 : iteratedDeriv 1 (f ∘ finv) 0 = 1 := by
    rw [hcomp_ev.iteratedDeriv_eq 1, iteratedDeriv_one, deriv_id]
  have hid2 : iteratedDeriv 2 (f ∘ finv) 0 = 0 := by
    rw [hcomp_ev.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one, deriv_id']
    simp
  have hid3 : iteratedDeriv 3 (f ∘ finv) 0 = 0 := by
    rw [hcomp_ev.iteratedDeriv_eq 3, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      deriv_id']
    simp
  have hid4 : iteratedDeriv 4 (f ∘ finv) 0 = 0 := by
    rw [hcomp_ev.iteratedDeriv_eq 4, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_one, deriv_id']
    simp
  have hid5 : iteratedDeriv 5 (f ∘ finv) 0 = 0 := by
    rw [hcomp_ev.iteratedDeriv_eq 5, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_succ, iteratedDeriv_one, deriv_id']
    simp
  obtain ⟨c1, c2, c3, c4, c5⟩ :=
    deriv_comp_five_zero hf.differentiableOn isOpen_ball hV_diff isOpen_ball hmaps
      (mem_ball_self hρ) hinv0
  have hf1 : iteratedDeriv 1 f 0 = 1 := by rw [iteratedDeriv_one, hf.deriv_zero]
  have hf2 : iteratedDeriv 2 f 0 = 2 * a 2 := by
    dsimp [a]; rw [Complex.taylorCoeffZero_def]; norm_num; ring
  have hf3 : iteratedDeriv 3 f 0 = 6 * a 3 := by
    dsimp [a]; rw [Complex.taylorCoeffZero_def]; norm_num; ring
  have hf4 : iteratedDeriv 4 f 0 = 24 * a 4 := by
    dsimp [a]; rw [Complex.taylorCoeffZero_def]; norm_num; ring
  have hf5 : iteratedDeriv 5 f 0 = 120 * a 5 := by
    dsimp [a]; rw [Complex.taylorCoeffZero_def]; norm_num; ring
  have ht1 : t 1 = 1 := by
    dsimp [t]; rw [Complex.taylorCoeffZero_def, iteratedDeriv_one]; norm_num
    rw [hid1, hf1, iteratedDeriv_one, one_mul] at c1
    exact c1.symm
  have hg1 : iteratedDeriv 1 finv 0 = 1 := by
    have := ht1; dsimp [t] at this; simpa [Complex.taylorCoeffZero_def] using this
  have ht2 : t 2 = -a 2 := by
    dsimp [t]; rw [Complex.taylorCoeffZero_def]; norm_num
    rw [hid2, hf1, hf2, hg1] at c2
    linear_combination -(1 / 2 : ℂ) * c2
  have hg2 : iteratedDeriv 2 finv 0 = 2 * t 2 := by
    dsimp [t]; rw [Complex.taylorCoeffZero_def]; norm_num; ring
  have ht3 : t 3 = -a 3 + 2 * a 2 ^ 2 := by
    dsimp [t]; rw [Complex.taylorCoeffZero_def]; norm_num
    rw [hid3, hf1, hf2, hf3, hg1, hg2, ht2] at c3
    linear_combination -(1 / 6 : ℂ) * c3
  have hg3 : iteratedDeriv 3 finv 0 = 6 * t 3 := by
    dsimp [t]; rw [Complex.taylorCoeffZero_def]; norm_num; ring
  have ht4 : t 4 = -a 4 + 5 * a 2 * a 3 - 5 * a 2 ^ 3 := by
    dsimp [t]; rw [Complex.taylorCoeffZero_def]; norm_num
    rw [hid4, hf1, hf2, hf3, hf4, hg1, hg2, hg3, ht2, ht3] at c4
    linear_combination -(1 / 24 : ℂ) * c4
  have hg4 : iteratedDeriv 4 finv 0 = 24 * t 4 := by
    dsimp [t]; rw [Complex.taylorCoeffZero_def]; norm_num; ring
  have ht5 : t 5 = -a 5 + 6 * a 2 * a 4 - 21 * a 2 ^ 2 * a 3 + 3 * a 3 ^ 2 + 14 * a 2 ^ 4 := by
    dsimp [t]; rw [Complex.taylorCoeffZero_def]; norm_num
    rw [hid5, hf1, hf2, hf3, hf4, hf5, hg1, hg2, hg3, hg4, ht2, ht3, ht4] at c5
    linear_combination -(1 / 120 : ℂ) * c5
  exact ⟨ht1, ht2, ht3, ht4, ht5⟩

/-! ### Ozaki coefficient relations and inverse Hankel determinant -/

private lemma iteratedDeriv_id_mul_zero {g : ℂ → ℂ} {U : Set ℂ}
    (hg : DifferentiableOn ℂ g U) (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) (k : ℕ) :
    iteratedDeriv (k + 1) (fun z ↦ z * g z) 0 = (k + 1 : ℂ) * iteratedDeriv k g 0 := by
  have hleib : ∀ m : ℕ, ∀ᶠ z in 𝓝 (0 : ℂ),
      iteratedDeriv m (fun w ↦ w * g w) z =
        z * iteratedDeriv m g z + (m : ℂ) * iteratedDeriv (m - 1) g z := by
    intro m
    induction m with
    | zero =>
        filter_upwards with z
        simp
    | succ m ih =>
        filter_upwards [hU.mem_nhds h0, ih.eventually_nhds] with z hz hev
        rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hev]
        have hd1 : HasDerivAt (fun w ↦ w * iteratedDeriv m g w)
            (1 * iteratedDeriv m g z + z * iteratedDeriv (m + 1) g z) z :=
          (hasDerivAt_id z).mul (hasDerivAt_iteratedDeriv_of_mem hg hU m hz)
        by_cases hm : m = 0
        · subst hm
          convert hd1.deriv using 1
          · simp
          · ring
        · have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)
          have hd2 : HasDerivAt (fun w ↦ (m : ℂ) * iteratedDeriv (m - 1) g w)
              ((m : ℂ) * iteratedDeriv m g z) z := by
            simpa [hm1] using (hasDerivAt_iteratedDeriv_of_mem hg hU (m - 1) hz).const_mul (m : ℂ)
          have hsum := (hd1.add hd2).deriv
          convert hsum using 1
          push_cast
          ring
  simpa using (hleib (k + 1)).self_of_nhds

/-- Fourth-order Leibniz rule at the origin for the product of two holomorphic functions on an
open neighborhood `U` of `0`. -/
theorem iteratedDeriv_mul_four_zero {u v : ℂ → ℂ} {U : Set ℂ}
    (hu : DifferentiableOn ℂ u U) (hv : DifferentiableOn ℂ v U) (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) :
    iteratedDeriv 1 (fun z ↦ u z * v z) 0 =
      iteratedDeriv 1 u 0 * v 0 + u 0 * iteratedDeriv 1 v 0 ∧
    iteratedDeriv 2 (fun z ↦ u z * v z) 0 =
      iteratedDeriv 2 u 0 * v 0 + 2 * iteratedDeriv 1 u 0 * iteratedDeriv 1 v 0 +
        u 0 * iteratedDeriv 2 v 0 ∧
    iteratedDeriv 3 (fun z ↦ u z * v z) 0 =
      iteratedDeriv 3 u 0 * v 0 + 3 * iteratedDeriv 2 u 0 * iteratedDeriv 1 v 0 +
        3 * iteratedDeriv 1 u 0 * iteratedDeriv 2 v 0 + u 0 * iteratedDeriv 3 v 0 ∧
    iteratedDeriv 4 (fun z ↦ u z * v z) 0 =
      iteratedDeriv 4 u 0 * v 0 + 4 * iteratedDeriv 3 u 0 * iteratedDeriv 1 v 0 +
        6 * iteratedDeriv 2 u 0 * iteratedDeriv 2 v 0 +
        4 * iteratedDeriv 1 u 0 * iteratedDeriv 3 v 0 + u 0 * iteratedDeriv 4 v 0 := by
  have hdu : ∀ k {z}, z ∈ U → HasDerivAt (iteratedDeriv k u) (iteratedDeriv (k + 1) u z) z :=
    fun k z hz ↦ hasDerivAt_iteratedDeriv_of_mem hu hU k hz
  have hdv : ∀ k {z}, z ∈ U → HasDerivAt (iteratedDeriv k v) (iteratedDeriv (k + 1) v z) z :=
    fun k z hz ↦ hasDerivAt_iteratedDeriv_of_mem hv hU k hz
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ),
      iteratedDeriv 1 (fun w ↦ u w * v w) z =
        iteratedDeriv 1 u z * v z + u z * iteratedDeriv 1 v z := by
    filter_upwards [hU.mem_nhds h0] with z hz
    rw [iteratedDeriv_one]
    exact ((hdu 0 hz).mul (hdv 0 hz)).deriv
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ),
      iteratedDeriv 2 (fun w ↦ u w * v w) z =
        iteratedDeriv 2 u z * v z + 2 * iteratedDeriv 1 u z * iteratedDeriv 1 v z +
          u z * iteratedDeriv 2 v z := by
    filter_upwards [hU.mem_nhds h0, h1.eventually_nhds] with z hz hev
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hev]
    have hd := ((hdu 1 hz).mul (hdv 0 hz)).add ((hdu 0 hz).mul (hdv 1 hz))
    have hfun : (fun w ↦ iteratedDeriv 1 u w * v w + u w * iteratedDeriv 1 v w) =
        ((iteratedDeriv 1 u * iteratedDeriv 0 v) + (iteratedDeriv 0 u * iteratedDeriv 1 v)) := by
      ext x; simp
    rw [hfun, hd.deriv]
    simp only [iteratedDeriv_zero]
    ring
  have h3 : ∀ᶠ z in 𝓝 (0 : ℂ),
      iteratedDeriv 3 (fun w ↦ u w * v w) z =
        iteratedDeriv 3 u z * v z + 3 * iteratedDeriv 2 u z * iteratedDeriv 1 v z +
          3 * iteratedDeriv 1 u z * iteratedDeriv 2 v z + u z * iteratedDeriv 3 v z := by
    filter_upwards [hU.mem_nhds h0, h2.eventually_nhds] with z hz hev
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hev]
    have hd := (((hdu 2 hz).mul (hdv 0 hz)).add
      (((hdu 1 hz).const_mul 2).mul (hdv 1 hz))).add ((hdu 0 hz).mul (hdv 2 hz))
    have hfun : (fun w ↦ iteratedDeriv 2 u w * v w +
          2 * iteratedDeriv 1 u w * iteratedDeriv 1 v w + u w * iteratedDeriv 2 v w) =
        (((iteratedDeriv 2 u * iteratedDeriv 0 v) +
          (fun w ↦ (2 : ℂ) * iteratedDeriv 1 u w) * iteratedDeriv 1 v) +
          (iteratedDeriv 0 u * iteratedDeriv 2 v)) := by
      ext x; simp [mul_assoc]
    rw [hfun, hd.deriv]
    simp only [iteratedDeriv_zero]
    ring
  have h4 : iteratedDeriv 4 (fun w ↦ u w * v w) 0 =
      iteratedDeriv 4 u 0 * v 0 + 4 * iteratedDeriv 3 u 0 * iteratedDeriv 1 v 0 +
        6 * iteratedDeriv 2 u 0 * iteratedDeriv 2 v 0 +
        4 * iteratedDeriv 1 u 0 * iteratedDeriv 3 v 0 + u 0 * iteratedDeriv 4 v 0 := by
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq h3]
    have hd := ((((hdu 3 h0).mul (hdv 0 h0)).add
      (((hdu 2 h0).const_mul 3).mul (hdv 1 h0))).add
      (((hdu 1 h0).const_mul 3).mul (hdv 2 h0))).add ((hdu 0 h0).mul (hdv 3 h0))
    have hfun : (fun w ↦ iteratedDeriv 3 u w * v w +
          3 * iteratedDeriv 2 u w * iteratedDeriv 1 v w +
          3 * iteratedDeriv 1 u w * iteratedDeriv 2 v w + u w * iteratedDeriv 3 v w) =
        ((((iteratedDeriv 3 u * iteratedDeriv 0 v) +
          (fun w ↦ (3 : ℂ) * iteratedDeriv 2 u w) * iteratedDeriv 1 v) +
          (fun w ↦ (3 : ℂ) * iteratedDeriv 1 u w) * iteratedDeriv 2 v) +
          (iteratedDeriv 0 u * iteratedDeriv 3 v)) := by
      ext x; simp [mul_assoc]
    rw [hfun, hd.deriv]
    simp only [iteratedDeriv_zero]
    ring
  exact ⟨h1.self_of_nhds, h2.self_of_nhds, h3.self_of_nhds, h4⟩

/-- Taylor coefficient relations for `f ∈ ℱ` in terms of `cₙ = Complex.taylorCoeffZero p n`
where `p = ozakiCaratheodoryTransform f`. -/
theorem ozaki_taylorCoeff_two_to_five {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex f) :
    let p := ozakiCaratheodoryTransform f
    let a := Complex.taylorCoeffZero f
    let c := Complex.taylorCoeffZero p
    a 2 = 3 / 4 * c 1 ∧
    a 3 = 1 / 4 * c 2 + 3 / 8 * c 1 ^ 2 ∧
    a 4 = 1 / 8 * c 3 + 9 / 32 * c 1 * c 2 + 9 / 64 * c 1 ^ 3 ∧
    a 5 =
      3 / 40 * c 4 + 3 / 20 * c 1 * c 3 + 9 / 160 * c 2 ^ 2 +
        27 / 160 * c 1 ^ 2 * c 2 + 27 / 640 * c 1 ^ 4 := by
  intro p a c
  have hp := hf.isNormalizedCaratheodory_ozakiCaratheodoryTransform
  rw [Complex.isNormalizedCaratheodory_iff, Complex.isCaratheodoryOnDisc_iff] at hp
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := hf.isNormalizedAnalytic.differentiableOn
  have hd1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) := hf_diff.deriv isOpen_ball
  have hd2 : DifferentiableOn ℂ (deriv (deriv f)) (Metric.ball 0 1) := hd1.deriv isOpen_ball
  have hp_sub : DifferentiableOn ℂ (fun z ↦ p z - 1) (Metric.ball 0 1) :=
    hp.1.1.sub (differentiableOn_const 1)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hev_diff : (fun z ↦ 2 * z * deriv (deriv f) z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ 3 * (p z - 1) * deriv f z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    exact hf.two_mul_id_mul_deriv_deriv_eq hz
  have heq_fn : ∀ k : ℕ,
      iteratedDeriv k (fun z ↦ 2 * z * deriv (deriv f) z) 0 =
        iteratedDeriv k (fun z ↦ 3 * (p z - 1) * deriv f z) 0 :=
    fun k ↦ hev_diff.iteratedDeriv_eq k
  have hlhs : ∀ k : ℕ,
      iteratedDeriv (k + 1) (fun z ↦ 2 * z * deriv (deriv f) z) 0 =
        2 * (k + 1 : ℂ) * iteratedDeriv (k + 2) f 0 := by
    intro k
    have hconst : (fun z ↦ 2 * z * deriv (deriv f) z) =
        fun z ↦ (2 : ℂ) * (z * deriv (deriv f) z) := by ext z; ring
    have hcd : ContDiffAt ℂ (k + 1 : ℕ) (fun z ↦ z * deriv (deriv f) z) 0 :=
      ((differentiableOn_id.mul hd2).analyticAt (isOpen_ball.mem_nhds h0)).contDiffAt
    rw [hconst, iteratedDeriv_const_mul (2 : ℂ) hcd,
      iteratedDeriv_id_mul_zero hd2 isOpen_ball h0 k]
    rw [show iteratedDeriv k (deriv (deriv f)) 0 = iteratedDeriv (k + 2) f 0 by
      rw [iteratedDeriv_succ', iteratedDeriv_succ']]
    ring
  have hrhs : ∀ k : ℕ,
      iteratedDeriv k (fun z ↦ 3 * (p z - 1) * deriv f z) 0 =
        3 * iteratedDeriv k (fun z ↦ (p z - 1) * deriv f z) 0 := by
    intro k
    have hconst : (fun z ↦ 3 * (p z - 1) * deriv f z) =
        fun z ↦ (3 : ℂ) * ((p z - 1) * deriv f z) := by ext z; ring
    have hcd : ContDiffAt ℂ k (fun z ↦ (p z - 1) * deriv f z) 0 :=
      ((hp_sub.mul hd1).analyticAt (isOpen_ball.mem_nhds h0)).contDiffAt
    rw [hconst, iteratedDeriv_const_mul (3 : ℂ) hcd]
  obtain ⟨m1, m2, m3, m4⟩ :=
    iteratedDeriv_mul_four_zero hp_sub hd1 isOpen_ball h0
  have hp0 : p 0 - 1 = 0 := by
    change ozakiCaratheodoryTransform f 0 - 1 = 0
    rw [hp.2, sub_self]
  have hpk : ∀ k : ℕ, 1 ≤ k → iteratedDeriv k (fun z ↦ p z - 1) 0 = iteratedDeriv k p 0 := by
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
        rw [iteratedDeriv_succ', iteratedDeriv_succ']
        congr 1
        funext w
        exact deriv_sub_const (f := p) (1 : ℂ)
  have hfk : ∀ k : ℕ, iteratedDeriv k (deriv f) 0 = iteratedDeriv (k + 1) f 0 := by
    intro k
    rw [iteratedDeriv_succ']
  have eq1 := heq_fn 1
  rw [hlhs 0, hrhs 1, m1, hp0, zero_mul, add_zero, hpk 1 le_rfl] at eq1
  have eq2 := heq_fn 2
  rw [hlhs 1, hrhs 2, m2, hp0, zero_mul, add_zero, hpk 2 (by omega), hpk 1 le_rfl,
    hfk 1] at eq2
  have eq3 := heq_fn 3
  rw [hlhs 2, hrhs 3, m3, hp0, zero_mul, add_zero, hpk 3 (by omega), hpk 2 (by omega),
    hpk 1 le_rfl, hfk 1, hfk 2] at eq3
  have eq4 := heq_fn 4
  rw [hlhs 3, hrhs 4, m4, hp0, zero_mul, add_zero, hpk 4 (by omega), hpk 3 (by omega),
    hpk 2 (by omega), hpk 1 le_rfl, hfk 1, hfk 2, hfk 3] at eq4
  have hf1 : deriv f 0 = 1 := hf.isNormalizedAnalytic.deriv_zero
  have hc1 : iteratedDeriv 1 p 0 = c 1 := by
    dsimp [c]; rw [Complex.taylorCoeffZero_def]; norm_num [Nat.factorial]
  have hc2 : iteratedDeriv 2 p 0 = 2 * c 2 := by
    dsimp [c]; rw [Complex.taylorCoeffZero_def]; norm_num [Nat.factorial]; ring
  have hc3 : iteratedDeriv 3 p 0 = 6 * c 3 := by
    dsimp [c]; rw [Complex.taylorCoeffZero_def]; norm_num [Nat.factorial]; ring
  have hc4 : iteratedDeriv 4 p 0 = 24 * c 4 := by
    dsimp [c]; rw [Complex.taylorCoeffZero_def]; norm_num [Nat.factorial]; ring
  have ha2 : a 2 = 3 / 4 * c 1 := by
    dsimp [a]; rw [Complex.taylorCoeffZero_def]; norm_num [Nat.factorial]
    rw [hf1, hc1] at eq1
    linear_combination (1 / 4 : ℂ) * eq1
  have hfa2 : iteratedDeriv 2 f 0 = 2 * a 2 := by
    dsimp [a]; rw [Complex.taylorCoeffZero_def]; norm_num [Nat.factorial]; ring
  have ha3 : a 3 = 1 / 4 * c 2 + 3 / 8 * c 1 ^ 2 := by
    dsimp [a]; rw [Complex.taylorCoeffZero_def]; norm_num [Nat.factorial]
    rw [hf1, hc1, hc2, hfa2, ha2] at eq2
    linear_combination (1 / 24 : ℂ) * eq2
  have hfa3 : iteratedDeriv 3 f 0 = 6 * a 3 := by
    dsimp [a]; rw [Complex.taylorCoeffZero_def]; norm_num [Nat.factorial]; ring
  have ha4 : a 4 = 1 / 8 * c 3 + 9 / 32 * c 1 * c 2 + 9 / 64 * c 1 ^ 3 := by
    dsimp [a]; rw [Complex.taylorCoeffZero_def]; norm_num [Nat.factorial]
    rw [hf1, hc1, hc2, hc3, hfa2, ha2, hfa3, ha3] at eq3
    linear_combination (1 / 144 : ℂ) * eq3
  have hfa4 : iteratedDeriv 4 f 0 = 24 * a 4 := by
    dsimp [a]; rw [Complex.taylorCoeffZero_def]; norm_num [Nat.factorial]; ring
  have ha5 : a 5 =
      3 / 40 * c 4 + 3 / 20 * c 1 * c 3 + 9 / 160 * c 2 ^ 2 +
        27 / 160 * c 1 ^ 2 * c 2 + 27 / 640 * c 1 ^ 4 := by
    dsimp [a]; rw [Complex.taylorCoeffZero_def]; norm_num [Nat.factorial]
    rw [hf1, hc1, hc2, hc3, hc4, hfa2, ha2, hfa3, ha3, hfa4, ha4] at eq4
    linear_combination (1 / 960 : ℂ) * eq4
  exact ⟨ha2, ha3, ha4, ha5⟩

/-- Inverse Taylor coefficients `t₁, t₂, t₃, t₄, t₅` of any local holomorphic inverse `finv` of
`f ∈ ℱ` at `0` in terms of the Carathéodory coefficients `c₁, c₂, c₃, c₄`. -/
theorem ozaki_inv_taylorCoeff_two_to_five {f finv : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex f) (hinv : Complex.IsLocalInverseAtZero f finv) :
    let c := Complex.taylorCoeffZero (ozakiCaratheodoryTransform f)
    let t := Complex.taylorCoeffZero finv
    t 1 = 1 ∧
    t 2 = -(3 / 4 : ℂ) * c 1 ∧
    t 3 = (1 / 4 : ℂ) * (3 * c 1 ^ 2 - c 2) ∧
    t 4 = -(1 / 32 : ℂ) * (27 * c 1 ^ 3 - 21 * c 1 * c 2 + 4 * c 3) ∧
    t 5 =
      -(3 / 160 : ℂ) *
        (4 * c 4 - 22 * c 1 * c 3 + 69 * c 1 ^ 2 * c 2 - 7 * c 2 ^ 2 - 54 * c 1 ^ 4) := by
  intro c t
  dsimp only [c, t]
  obtain ⟨ht1, ht2, ht3, ht4, ht5⟩ := inv_taylorCoeff_one_to_five hf.isNormalizedAnalytic hinv
  obtain ⟨ha2, ha3, ha4, ha5⟩ := ozaki_taylorCoeff_two_to_five hf
  refine ⟨ht1, ?_, ?_, ?_, ?_⟩
  · rw [ht2, ha2]; ring
  · rw [ht3, ha2, ha3]; ring
  · rw [ht4, ha2, ha3, ha4]; ring
  · rw [ht5, ha2, ha3, ha4, ha5]; ring

/-- Expression for `H_{3, 1}(finv)` in terms of the Carathéodory coefficients `c₁, c₂, c₃, c₄`
for any local holomorphic inverse `finv` of `f ∈ ℱ` at `0`. -/
theorem thirdHankelDet_localInv_eq_caratheodory {f finv : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex f) (hinv : Complex.IsLocalInverseAtZero f finv) :
    let c := Complex.taylorCoeffZero (ozakiCaratheodoryTransform f)
    thirdHankelDet finv =
      (1 / 5120 : ℂ) *
        (27 * c 1 ^ 6 - 108 * c 1 ^ 4 * c 2 + 36 * c 1 ^ 3 * c 3 + 117 * c 1 ^ 2 * c 2 ^ 2 -
          88 * c 2 ^ 3 + 72 * c 1 * c 2 * c 3 - 72 * c 1 ^ 2 * c 4 - 80 * c 3 ^ 2 +
          96 * c 2 * c 4) := by
  intro c
  dsimp only [c]
  obtain ⟨ht1, ht2, ht3, ht4, ht5⟩ := ozaki_inv_taylorCoeff_two_to_five hf hinv
  have hdet := thirdHankelDet_eq ht1
  dsimp only at hdet
  rw [hdet, ht2, ht3, ht4, ht5]
  ring

/-- Expression for `H_{3, 1}(Complex.localInvZero f)` in terms of `c₁, c₂, c₃, c₄` for `f ∈ ℱ`. -/
theorem thirdHankelDet_localInvZero_eq_caratheodory {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex f) :
    let c := Complex.taylorCoeffZero (ozakiCaratheodoryTransform f)
    thirdHankelDet (Complex.localInvZero f) =
      (1 / 5120 : ℂ) *
        (27 * c 1 ^ 6 - 108 * c 1 ^ 4 * c 2 + 36 * c 1 ^ 3 * c 3 + 117 * c 1 ^ 2 * c 2 ^ 2 -
          88 * c 2 ^ 3 + 72 * c 1 * c 2 * c 3 - 72 * c 1 ^ 2 * c 4 - 80 * c 3 ^ 2 +
          96 * c 2 * c 4) :=
  thirdHankelDet_localInv_eq_caratheodory hf hf.isNormalizedAnalytic.localInvZero_spec

/-- Expression for `H_{3, 1}(Function.invFunOn f (Metric.ball 0 1))` in terms of `c₁, c₂, c₃, c₄`
for `f ∈ ℱ` univalent on `Metric.ball 0 1`. -/
theorem thirdHankelDet_invFunOn_eq_caratheodory {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex f) (hs : Complex.IsSchlicht f) :
    let c := Complex.taylorCoeffZero (ozakiCaratheodoryTransform f)
    thirdHankelDet (Function.invFunOn f (Metric.ball 0 1)) =
      (1 / 5120 : ℂ) *
        (27 * c 1 ^ 6 - 108 * c 1 ^ 4 * c 2 + 36 * c 1 ^ 3 * c 3 + 117 * c 1 ^ 2 * c 2 ^ 2 -
          88 * c 2 ^ 3 + 72 * c 1 * c 2 * c 3 - 72 * c 1 ^ 2 * c 4 - 80 * c 3 ^ 2 +
          96 * c 2 * c 4) :=
  thirdHankelDet_localInv_eq_caratheodory hf hs.isLocalInverseAtZero_invFunOn

private lemma taylorCoeffZero_comp_mul {p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (u : ℂ) (k : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ p (u * z)) k = u ^ k * Complex.taylorCoeffZero p k := by
  have hiter : ∀ m : ℕ, ∀ᶠ z in 𝓝 (0 : ℂ),
      iteratedDeriv m (fun w ↦ p (u * w)) z = u ^ m * iteratedDeriv m p (u * z) := by
    intro m
    induction m with
    | zero =>
        filter_upwards with z
        simp
    | succ m ih =>
        have hmem : ∀ᶠ z in 𝓝 (0 : ℂ), u * z ∈ Metric.ball (0 : ℂ) 1 :=
          ((continuous_const.mul continuous_id).continuousAt).eventually
            (isOpen_ball.mem_nhds (by simp))
        filter_upwards [hmem, ih.eventually_nhds] with z hz hev
        rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hev]
        have hd_m : HasDerivAt (fun w ↦ iteratedDeriv m p (u * w))
            (iteratedDeriv (m + 1) p (u * z) * u) z :=
          (hasDerivAt_iteratedDeriv_of_mem hp isOpen_ball m hz).comp z
            (by simpa using (hasDerivAt_id z).const_mul u)
        rw [(hd_m.const_mul (u ^ m)).deriv]
        ring
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, (hiter k).self_of_nhds, mul_zero]
  ring

/-- Rotational invariance of `‖thirdHankelDet (Complex.localInvZero f)‖` on `ℱ`: for `‖u‖ = 1`,
`‖thirdHankelDet (Complex.localInvZero (rotateAnalytic u f))‖ =
  ‖thirdHankelDet (Complex.localInvZero f)‖`. -/
theorem norm_thirdHankelDet_localInvZero_rotate {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex f)
    {u : ℂ} (hu : ‖u‖ = 1) :
    ‖thirdHankelDet (Complex.localInvZero (rotateAnalytic u f))‖ =
      ‖thirdHankelDet (Complex.localInvZero f)‖ := by
  obtain ⟨hf_rot, htrans_eq⟩ := hf.rotate hu
  have hp := hf.isNormalizedCaratheodory_ozakiCaratheodoryTransform
  have hp_diff : DifferentiableOn ℂ (ozakiCaratheodoryTransform f) (Metric.ball 0 1) :=
    (Complex.isCaratheodoryOnDisc_iff.mp (Complex.isNormalizedCaratheodory_iff.mp hp).1).1
  have hev_p : ozakiCaratheodoryTransform (rotateAnalytic u f) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ ozakiCaratheodoryTransform f (u * z) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    exact htrans_eq z hz
  have hck : ∀ k : ℕ,
      Complex.taylorCoeffZero (ozakiCaratheodoryTransform (rotateAnalytic u f)) k =
        u ^ k * Complex.taylorCoeffZero (ozakiCaratheodoryTransform f) k := fun k ↦ by
    rw [Complex.taylorCoeffZero_def, hev_p.iteratedDeriv_eq k, ← Complex.taylorCoeffZero_def,
      taylorCoeffZero_comp_mul hp_diff u k]
  have hdet_rot := thirdHankelDet_localInvZero_eq_caratheodory hf_rot
  have hdet_f := thirdHankelDet_localInvZero_eq_caratheodory hf
  dsimp only at hdet_rot hdet_f
  rw [hdet_rot, hdet_f, hck 1, hck 2, hck 3, hck 4]
  have hhom :
      let c := Complex.taylorCoeffZero (ozakiCaratheodoryTransform f)
      (1 / 5120 : ℂ) *
        (27 * (u ^ 1 * c 1) ^ 6 - 108 * (u ^ 1 * c 1) ^ 4 * (u ^ 2 * c 2) +
          36 * (u ^ 1 * c 1) ^ 3 * (u ^ 3 * c 3) +
          117 * (u ^ 1 * c 1) ^ 2 * (u ^ 2 * c 2) ^ 2 - 88 * (u ^ 2 * c 2) ^ 3 +
          72 * (u ^ 1 * c 1) * (u ^ 2 * c 2) * (u ^ 3 * c 3) -
          72 * (u ^ 1 * c 1) ^ 2 * (u ^ 4 * c 4) - 80 * (u ^ 3 * c 3) ^ 2 +
          96 * (u ^ 2 * c 2) * (u ^ 4 * c 4)) =
      u ^ 6 * ((1 / 5120 : ℂ) *
        (27 * c 1 ^ 6 - 108 * c 1 ^ 4 * c 2 + 36 * c 1 ^ 3 * c 3 + 117 * c 1 ^ 2 * c 2 ^ 2 -
          88 * c 2 ^ 3 + 72 * c 1 * c 2 * c 3 - 72 * c 1 ^ 2 * c 4 - 80 * c 3 ^ 2 +
          96 * c 2 * c 4)) := by
    intro c; ring
  rw [hhom, norm_mul, norm_pow, hu, one_pow, one_mul]

end

end Papers.arxiv_2310_02666
