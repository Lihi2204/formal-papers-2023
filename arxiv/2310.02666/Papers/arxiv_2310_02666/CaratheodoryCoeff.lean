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

public import Papers.arxiv_2310_02666.InverseCoefficients

import PaperLib.Analysis.UnivalentFunctions.Subordination
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Fourth-Order Carathéodory Parameterization and Schur Expansion of $H_{3,1}(f^{-1})$

Proves the fourth-order Libera–Złotkiewicz Schur parameterization of the Carathéodory
coefficients $c_2, c_3, c_4$ of $p \in \mathcal{P}$ when $c_1 = c \in [0, 2]$, derives the exact
Schur-parameter algebraic identity for $H_{3,1}(f^{-1})$ (alongside an explicit genuine-carrier
counterexample to the literal $\psi$-omitted intermediate display), and establishes the
three-variable upper bound $|H_{3,1}(f^{-1})| \le \frac{1}{5120}\vartheta(c, x, y)$ on the
compact cuboid $[0, 2] \times [0, 1] \times [0, 1]$ for every $f \in \mathcal{F}$ under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2310_02666.libera_zlotkiewicz_coeff_four`,
  `libera_zlotkiewicz_coeff_four_of_im_zero`: fourth-order Schur parameterization of $c_2, c_3,
  c_4$ for $p \in \mathcal{P}$ with $c_1 \in [0, 2]$.
- `Papers.arxiv_2310_02666.thirdHankelDet_eq_schur_formula`: exact Schur-parameter algebraic
  expansion of the degree-six Carathéodory polynomial for $H_{3,1}(f^{-1})$.
- `Papers.arxiv_2310_02666.exists_ozaki_eq29_literal_discrepancy`: genuine-carrier
  counterexample in `IsOzakiCloseToConvex` refuting the literal $\psi$-omitted display.
- `Papers.arxiv_2310_02666.exists_mem_cuboid_norm_thirdHankelDet_localInvZero_le`: cuboid
  upper bound `‖thirdHankelDet (Complex.localInvZero f)‖ ≤ (1 / 5120) * vartheta c x y` for
  $f \in \mathcal{F}$.

## Source correspondence

In `main.tex` (`arXiv:2310.02666`):
- Lemma 1.1 (`main.tex` lines 139–154): `libera_zlotkiewicz_coeff_four`,
  `libera_zlotkiewicz_coeff_four_of_im_zero`.
- Eq. (2.8), Eq. (2.9) (`main.tex` lines 374–394): `thirdHankelDet_eq_schur_formula`,
  `exists_ozaki_eq29_literal_discrepancy`.
- Eq. (2.10) (`main.tex` lines 395–410):
  `exists_mem_cuboid_norm_thirdHankelDet_localInvZero_le`.

## Formalization Notes

In `main.tex` (`arXiv:2310.02666`, lines 374–394), the displayed
intermediate formulas Eq. (2.8) and Eq. (2.9) omit the factor $\psi$ from the final term
$12(-c^2 + 2\nu\mu)(1 - |\mu|^2)(1 - |\rho|^2)\psi$, write $1 - \mu^2$, $5 + \mu^2$, $1 - \rho^2$
in place of $1 - |\mu|^2$, $5 + |\mu|^2$, $1 - |\rho|^2$, and write $3c^2\mu$ in place of
$3c^2\overline{\mu}$ in the $\rho^2$ coefficient. Theorem
`exists_ozaki_eq29_literal_discrepancy` exhibits $f(z) = (1 - z / 2)^{-2} - 1 \in \mathcal{F}$,
for which $c_1 = 1$, $(\mu, \rho, \psi) = (0, 0, 0)$ is uniquely forced, and
$H_{3,1}(f^{-1}) = 1 / 4096 \ne -139 / 20480$. Theorem `thirdHankelDet_eq_schur_formula` proves
the exact identity; the subsequent modulus bound Eq. (2.10)–(2.11) in `main.tex` line 395
explicitly invokes $|\psi| \le 1$ and is unaffected once the typographical variable $w$ in
Eq. (2.11) is read as $y$.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2310_02666

noncomputable section

/-! ### Cauchy product up to fourth order and single Schur step -/

private lemma iteratedDeriv_zero_to_four_eq_taylorCoeffZero (h : ℂ → ℂ) :
    h 0 = Complex.taylorCoeffZero h 0 ∧
    iteratedDeriv 1 h 0 = Complex.taylorCoeffZero h 1 ∧
    iteratedDeriv 2 h 0 = 2 * Complex.taylorCoeffZero h 2 ∧
    iteratedDeriv 3 h 0 = 6 * Complex.taylorCoeffZero h 3 ∧
    iteratedDeriv 4 h 0 = 24 * Complex.taylorCoeffZero h 4 := by
  refine ⟨(Complex.taylorCoeffZero_zero h).symm, ?_, ?_, ?_, ?_⟩
  · rw [Complex.taylorCoeffZero_def]; norm_num [Nat.factorial]
  · rw [Complex.taylorCoeffZero_def]; norm_num [Nat.factorial]; ring
  · rw [Complex.taylorCoeffZero_def]; norm_num [Nat.factorial]; ring
  · rw [Complex.taylorCoeffZero_def]; norm_num [Nat.factorial]; ring

private lemma taylorCoeffZero_eq_of_eqOn_ball {f g : ℂ → ℂ}
    (heq : EqOn f g (Metric.ball 0 1)) (k : ℕ) :
    Complex.taylorCoeffZero f k = Complex.taylorCoeffZero g k := by
  have hev : f =ᶠ[𝓝 (0 : ℂ)] g := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    exact heq hz
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, hev.iteratedDeriv_eq k]

private lemma taylorCoeffZero_mul_four {u v : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (Metric.ball 0 1))
    (hv : DifferentiableOn ℂ v (Metric.ball 0 1)) :
    let a := Complex.taylorCoeffZero u
    let b := Complex.taylorCoeffZero v
    let m := Complex.taylorCoeffZero (fun z ↦ u z * v z)
    m 0 = a 0 * b 0 ∧
    m 1 = a 1 * b 0 + a 0 * b 1 ∧
    m 2 = a 2 * b 0 + a 1 * b 1 + a 0 * b 2 ∧
    m 3 = a 3 * b 0 + a 2 * b 1 + a 1 * b 2 + a 0 * b 3 ∧
    m 4 = a 4 * b 0 + a 3 * b 1 + a 2 * b 2 + a 1 * b 3 + a 0 * b 4 := by
  intro a b m
  dsimp only [a, b, m]
  obtain ⟨m1, m2, m3, m4⟩ :=
    iteratedDeriv_mul_four_zero hu hv isOpen_ball (mem_ball_self one_pos)
  obtain ⟨u0, u1, u2, u3, u4⟩ := iteratedDeriv_zero_to_four_eq_taylorCoeffZero u
  obtain ⟨v0, v1, v2, v3, v4⟩ := iteratedDeriv_zero_to_four_eq_taylorCoeffZero v
  obtain ⟨p0, p1, p2, p3, p4⟩ :=
    iteratedDeriv_zero_to_four_eq_taylorCoeffZero (fun z ↦ u z * v z)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← p0, ← u0, ← v0]
  · rw [p1, u0, u1, v0, v1] at m1; exact m1
  · rw [p2, u0, u1, u2, v0, v1, v2] at m2; linear_combination (1 / 2 : ℂ) * m2
  · rw [p3, u0, u1, u2, u3, v0, v1, v2, v3] at m3; linear_combination (1 / 6 : ℂ) * m3
  · rw [p4, u0, u1, u2, u3, u4, v0, v1, v2, v3, v4] at m4
    linear_combination (1 / 24 : ℂ) * m4

private lemma taylorCoeffZero_id_zero_to_four :
    Complex.taylorCoeffZero id 0 = 0 ∧
    Complex.taylorCoeffZero id 1 = 1 ∧
    Complex.taylorCoeffZero id 2 = 0 ∧
    Complex.taylorCoeffZero id 3 = 0 ∧
    Complex.taylorCoeffZero id 4 = 0 := by
  refine ⟨by simp [Complex.taylorCoeffZero_zero], by simp [Complex.taylorCoeffZero_one],
    ?_, ?_, ?_⟩
  · rw [Complex.taylorCoeffZero_def, iteratedDeriv_succ', deriv_id']
    simp [iteratedDeriv_succ']
  · rw [Complex.taylorCoeffZero_def, iteratedDeriv_succ', deriv_id']
    simp [iteratedDeriv_succ']
  · rw [Complex.taylorCoeffZero_def, iteratedDeriv_succ', deriv_id']
    simp [iteratedDeriv_succ']

private lemma taylorCoeffZero_id_mul_one_to_four {q : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) :
    Complex.taylorCoeffZero (fun z ↦ z * q z) 1 = Complex.taylorCoeffZero q 0 ∧
    Complex.taylorCoeffZero (fun z ↦ z * q z) 2 = Complex.taylorCoeffZero q 1 ∧
    Complex.taylorCoeffZero (fun z ↦ z * q z) 3 = Complex.taylorCoeffZero q 2 ∧
    Complex.taylorCoeffZero (fun z ↦ z * q z) 4 = Complex.taylorCoeffZero q 3 := by
  obtain ⟨_, m1, m2, m3, m4⟩ := taylorCoeffZero_mul_four differentiableOn_id hq
  obtain ⟨i0, i1, i2, i3, i4⟩ := taylorCoeffZero_id_zero_to_four
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [i0, i1] using m1
  · simpa [i0, i1, i2] using m2
  · simpa [i0, i1, i2, i3] using m3
  · simpa [i0, i1, i2, i3, i4] using m4

private lemma taylorCoeffZero_const_add_const_mul {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (β α : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    Complex.taylorCoeffZero (fun z ↦ β + α * g z) k = α * Complex.taylorCoeffZero g k := by
  cases k with
  | zero => omega
  | succ k =>
      have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hev : deriv (fun z ↦ β + α * g z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ α * deriv g z := by
        filter_upwards [isOpen_ball.mem_nhds h0] with z hz
        exact (((hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.const_mul α).const_add
          β).deriv
      have hcd : ContDiffAt ℂ k (deriv g) 0 :=
        ((hg.deriv isOpen_ball).analyticAt (isOpen_ball.mem_nhds h0)).contDiffAt
      rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, iteratedDeriv_succ',
        iteratedDeriv_succ', hev.iteratedDeriv_eq k, iteratedDeriv_const_mul α hcd]
      ring

private lemma exists_schur_step_fun {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1) :
    ∃ g₁ : ℂ → ℂ, DifferentiableOn ℂ g₁ (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g₁ z‖ ≤ 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        g z - g 0 = z * (g₁ z * (1 - starRingEnd ℂ (g 0) * g z)) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  rcases lt_or_eq_of_le (hg_le 0 h0) with hγ_lt | hγ_eq
  · have hg_lt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ < 1 := fun z hz ↦ by
      rcases lt_or_eq_of_le (hg_le z hz) with hlt | heq
      · exact hlt
      · exfalso
        have hmax : IsMaxOn (norm ∘ g) (Metric.ball 0 1) z := fun w hw ↦ by
          change ‖g w‖ ≤ ‖g z‖
          rw [heq]
          exact hg_le w hw
        have hconst := Complex.eq_const_of_exists_max hg_diff hz hmax h0
        simp only [Function.const_apply] at hconst
        rw [hconst, heq] at hγ_lt
        exact lt_irrefl 1 hγ_lt
    have hg_maps : MapsTo g (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦
      mem_ball_zero_iff.mpr (hg_lt z hz)
    let h : ℂ → ℂ := (fun w : ℂ ↦ (w - g 0) / (1 - starRingEnd ℂ (g 0) * w)) ∘ g
    have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
      (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hγ_lt).comp hg_diff hg_maps
    have hh_maps : MapsTo h (Metric.ball 0 1) (Metric.ball 0 1) :=
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hγ_lt).comp hg_maps
    have hh0 : h 0 = 0 := by simp [h]
    have hh_schwarz : Complex.IsSchwarzMap h :=
      Complex.isSchwarzMap_iff.mpr ⟨hh_diff, hh_maps, hh0⟩
    refine ⟨dslope h 0,
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hh_diff,
      fun z hz ↦ hh_schwarz.norm_dslope_le_one hz, fun z hz ↦ ?_⟩
    have hzd : z * dslope h 0 z = h z := by
      simpa [smul_eq_mul] using sub_smul_dslope_of_zero hh0 z
    have hden : 1 - starRingEnd ℂ (g 0) * g z ≠ 0 := by
      intro hzero
      have hprod_lt : ‖starRingEnd ℂ (g 0) * g z‖ < 1 := by
        rw [norm_mul, Complex.norm_conj]
        nlinarith [norm_nonneg (g 0), norm_nonneg (g z), hγ_lt, hg_le z hz]
      have heq1 : starRingEnd ℂ (g 0) * g z = 1 := (sub_eq_zero.mp hzero).symm
      rw [heq1, norm_one] at hprod_lt
      exact lt_irrefl 1 hprod_lt
    calc
      g z - g 0 = h z * (1 - starRingEnd ℂ (g 0) * g z) := by
        dsimp only [h, Function.comp_apply]
        exact (div_mul_cancel₀ _ hden).symm
      _ = (z * dslope h 0 z) * (1 - starRingEnd ℂ (g 0) * g z) := by rw [hzd]
      _ = z * (dslope h 0 z * (1 - starRingEnd ℂ (g 0) * g z)) := by ring
  · have hmax : IsMaxOn (norm ∘ g) (Metric.ball 0 1) 0 := fun w hw ↦ by
      change ‖g w‖ ≤ ‖g 0‖
      rw [hγ_eq]
      exact hg_le w hw
    have hconst := Complex.eq_const_of_exists_max hg_diff h0 hmax
    refine ⟨fun _ ↦ 0, differentiableOn_const 0, fun _ _ ↦ by norm_num, fun z hz ↦ ?_⟩
    have hgz : g z = g 0 := hconst hz
    simp [hgz]

private lemma schur_step_taylorCoeff {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1) :
    ∃ g₁ : ℂ → ℂ, DifferentiableOn ℂ g₁ (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g₁ z‖ ≤ 1) ∧
      let γ := g 0
      let a := Complex.taylorCoeffZero g
      let b := Complex.taylorCoeffZero g₁
      let d : ℂ := ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ)
      a 1 = d * b 0 ∧
      a 2 = d * (b 1 - starRingEnd ℂ γ * b 0 ^ 2) ∧
      a 3 = d * (b 2 - 2 * starRingEnd ℂ γ * b 0 * b 1 + (starRingEnd ℂ γ) ^ 2 * b 0 ^ 3) := by
  obtain ⟨g₁, hg₁_diff, hg₁_le, hrel⟩ := exists_schur_step_fun hg_diff hg_le
  refine ⟨g₁, hg₁_diff, hg₁_le, ?_⟩
  intro γ a b d
  dsimp only [γ, a, b, d]
  let v : ℂ → ℂ := fun z ↦ 1 + (-starRingEnd ℂ (g 0)) * g z
  let q : ℂ → ℂ := fun z ↦ g₁ z * v z
  have hv_diff : DifferentiableOn ℂ v (Metric.ball 0 1) :=
    (differentiableOn_const 1).add (hg_diff.const_mul (-starRingEnd ℂ (g 0)))
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) := hg₁_diff.mul hv_diff
  have heq_sub : EqOn (fun z ↦ -g 0 + (1 : ℂ) * g z) (fun z ↦ z * q z) (Metric.ball 0 1) := by
    intro z hz
    have hz_rel := hrel z hz
    dsimp only [q, v]
    linear_combination hz_rel
  obtain ⟨s1, s2, s3, _⟩ := taylorCoeffZero_id_mul_one_to_four hq_diff
  obtain ⟨q0, q1, q2, _, _⟩ := taylorCoeffZero_mul_four hg₁_diff hv_diff
  have hv0 : Complex.taylorCoeffZero v 0 = ((1 - ‖g 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.taylorCoeffZero_zero]
    dsimp only [v]
    push_cast
    rw [← Complex.conj_mul' (g 0)]
    ring
  have hv1 : Complex.taylorCoeffZero v 1 = -starRingEnd ℂ (g 0) * Complex.taylorCoeffZero g 1 :=
    taylorCoeffZero_const_add_const_mul hg_diff 1 (-starRingEnd ℂ (g 0)) le_rfl
  have hv2 : Complex.taylorCoeffZero v 2 = -starRingEnd ℂ (g 0) * Complex.taylorCoeffZero g 2 :=
    taylorCoeffZero_const_add_const_mul hg_diff 1 (-starRingEnd ℂ (g 0)) (by omega)
  have ha1 : Complex.taylorCoeffZero g 1 = Complex.taylorCoeffZero q 0 := by
    have h := taylorCoeffZero_eq_of_eqOn_ball heq_sub 1
    rw [taylorCoeffZero_const_add_const_mul hg_diff (-g 0) 1 le_rfl, one_mul, s1] at h
    exact h
  have ha2 : Complex.taylorCoeffZero g 2 = Complex.taylorCoeffZero q 1 := by
    have h := taylorCoeffZero_eq_of_eqOn_ball heq_sub 2
    rw [taylorCoeffZero_const_add_const_mul hg_diff (-g 0) 1 (by omega), one_mul, s2] at h
    exact h
  have ha3 : Complex.taylorCoeffZero g 3 = Complex.taylorCoeffZero q 2 := by
    have h := taylorCoeffZero_eq_of_eqOn_ball heq_sub 3
    rw [taylorCoeffZero_const_add_const_mul hg_diff (-g 0) 1 (by omega), one_mul, s3] at h
    exact h
  have eq1 : Complex.taylorCoeffZero g 1 =
      ((1 - ‖g 0‖ ^ 2 : ℝ) : ℂ) * Complex.taylorCoeffZero g₁ 0 := by
    rw [ha1, q0, hv0]
    ring
  have eq2 : Complex.taylorCoeffZero g 2 =
      ((1 - ‖g 0‖ ^ 2 : ℝ) : ℂ) *
        (Complex.taylorCoeffZero g₁ 1 -
          starRingEnd ℂ (g 0) * Complex.taylorCoeffZero g₁ 0 ^ 2) := by
    rw [ha2, q1, hv0, hv1, eq1]
    ring
  have eq3 : Complex.taylorCoeffZero g 3 =
      ((1 - ‖g 0‖ ^ 2 : ℝ) : ℂ) *
        (Complex.taylorCoeffZero g₁ 2 -
          2 * starRingEnd ℂ (g 0) * Complex.taylorCoeffZero g₁ 0 *
            Complex.taylorCoeffZero g₁ 1 +
          (starRingEnd ℂ (g 0)) ^ 2 * Complex.taylorCoeffZero g₁ 0 ^ 3) := by
    rw [ha3, q2, hv0, hv1, hv2, eq1, eq2]
    ring
  exact ⟨eq1, eq2, eq3⟩

/-! ### Fourth-order Libera–Złotkiewicz Carathéodory coefficient parameterization -/

private lemma caratheodory_taylorCoeff_eq_cayleySchwarz {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) :
    let ω := Complex.cayleySchwarzMap p
    let c := Complex.taylorCoeffZero p
    let w := Complex.taylorCoeffZero ω
    c 1 = 2 * w 1 ∧
    c 2 = 2 * w 1 ^ 2 + 2 * w 2 ∧
    c 3 = 2 * w 1 ^ 3 + 4 * w 1 * w 2 + 2 * w 3 ∧
    c 4 = 2 * w 1 ^ 4 + 6 * w 1 ^ 2 * w 2 + 2 * w 2 ^ 2 + 4 * w 1 * w 3 + 2 * w 4 := by
  intro ω c w
  dsimp only [ω, c, w]
  obtain ⟨hω_diff, hω0, hω_norm, hp_eq⟩ := hp.cayleySchwarzMap_spec
  obtain ⟨hp_disc, hp0⟩ := Complex.isNormalizedCaratheodory_iff.mp hp
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (Complex.isCaratheodoryOnDisc_iff.mp hp_disc).1
  let u : ℂ → ℂ := fun z ↦ 1 + (-1 : ℂ) * ω z
  let r : ℂ → ℂ := fun z ↦ 1 + (1 : ℂ) * ω z
  have hu_diff : DifferentiableOn ℂ u (Metric.ball 0 1) :=
    (differentiableOn_const 1).add (hω_diff.const_mul (-1))
  have heq : EqOn (fun z ↦ p z * u z) r (Metric.ball 0 1) := fun z hz ↦ by
    have hlt : ‖ω z‖ < 1 := (hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)
    have hden : 1 - Complex.cayleySchwarzMap p z ≠ 0 := by
      intro hzero
      change 1 - ω z = 0 at hzero
      rw [(sub_eq_zero.mp hzero).symm, norm_one] at hlt
      exact lt_irrefl 1 hlt
    dsimp only [u, r, ω]
    rw [hp_eq z hz]
    field_simp [hden]
    ring
  obtain ⟨_, m1, m2, m3, m4⟩ := taylorCoeffZero_mul_four hp_diff hu_diff
  have hc0 : Complex.taylorCoeffZero p 0 = 1 := by rw [Complex.taylorCoeffZero_zero, hp0]
  have hu0 : Complex.taylorCoeffZero u 0 = 1 := by
    rw [Complex.taylorCoeffZero_zero]
    dsimp only [u, ω]
    rw [hω0]
    ring
  have hu_k : ∀ k : ℕ, 1 ≤ k →
      Complex.taylorCoeffZero u k = -Complex.taylorCoeffZero (Complex.cayleySchwarzMap p) k := by
    intro k hk
    have h := taylorCoeffZero_const_add_const_mul hω_diff 1 (-1) hk
    dsimp only [u, ω]
    rw [h]
    ring
  have hr_k : ∀ k : ℕ, 1 ≤ k →
      Complex.taylorCoeffZero r k = Complex.taylorCoeffZero (Complex.cayleySchwarzMap p) k := by
    intro k hk
    have h := taylorCoeffZero_const_add_const_mul hω_diff 1 1 hk
    dsimp only [r, ω]
    rw [h]
    ring
  have e1 := (taylorCoeffZero_eq_of_eqOn_ball heq 1).symm.trans m1
  rw [hr_k 1 le_rfl, hc0, hu0, hu_k 1 le_rfl] at e1
  have hc1 : Complex.taylorCoeffZero p 1 =
      2 * Complex.taylorCoeffZero (Complex.cayleySchwarzMap p) 1 := by
    linear_combination -e1
  have e2 := (taylorCoeffZero_eq_of_eqOn_ball heq 2).symm.trans m2
  rw [hr_k 2 (by omega), hc0, hu0, hu_k 1 le_rfl, hu_k 2 (by omega), hc1] at e2
  have hc2 : Complex.taylorCoeffZero p 2 =
      2 * Complex.taylorCoeffZero (Complex.cayleySchwarzMap p) 1 ^ 2 +
        2 * Complex.taylorCoeffZero (Complex.cayleySchwarzMap p) 2 := by
    linear_combination -e2
  have e3 := (taylorCoeffZero_eq_of_eqOn_ball heq 3).symm.trans m3
  rw [hr_k 3 (by omega), hc0, hu0, hu_k 1 le_rfl, hu_k 2 (by omega), hu_k 3 (by omega),
    hc1, hc2] at e3
  have hc3 : Complex.taylorCoeffZero p 3 =
      2 * Complex.taylorCoeffZero (Complex.cayleySchwarzMap p) 1 ^ 3 +
        4 * Complex.taylorCoeffZero (Complex.cayleySchwarzMap p) 1 *
          Complex.taylorCoeffZero (Complex.cayleySchwarzMap p) 2 +
        2 * Complex.taylorCoeffZero (Complex.cayleySchwarzMap p) 3 := by
    linear_combination -e3
  have e4 := (taylorCoeffZero_eq_of_eqOn_ball heq 4).symm.trans m4
  rw [hr_k 4 (by omega), hc0, hu0, hu_k 1 le_rfl, hu_k 2 (by omega), hu_k 3 (by omega),
    hu_k 4 (by omega), hc1, hc2, hc3] at e4
  have hc4 : Complex.taylorCoeffZero p 4 =
      2 * Complex.taylorCoeffZero (Complex.cayleySchwarzMap p) 1 ^ 4 +
        6 * Complex.taylorCoeffZero (Complex.cayleySchwarzMap p) 1 ^ 2 *
          Complex.taylorCoeffZero (Complex.cayleySchwarzMap p) 2 +
        2 * Complex.taylorCoeffZero (Complex.cayleySchwarzMap p) 2 ^ 2 +
        4 * Complex.taylorCoeffZero (Complex.cayleySchwarzMap p) 1 *
          Complex.taylorCoeffZero (Complex.cayleySchwarzMap p) 3 +
        2 * Complex.taylorCoeffZero (Complex.cayleySchwarzMap p) 4 := by
    linear_combination -e4
  exact ⟨hc1, hc2, hc3, hc4⟩

/-- Fourth-order Libera–Złotkiewicz parameterization of the Carathéodory coefficients
`c₂, c₃, c₄` (`cₖ = Complex.taylorCoeffZero p k`) of `p ∈ Complex.IsNormalizedCaratheodory`
when `c₁ = (c : ℂ)` with `c ∈ Set.Icc (0 : ℝ) 2`. -/
theorem libera_zlotkiewicz_coeff_four {p : ℂ → ℂ} (hp : Complex.IsNormalizedCaratheodory p)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 2)
    (hc1 : Complex.taylorCoeffZero p 1 = (c : ℂ)) :
    let c₂ := Complex.taylorCoeffZero p 2
    let c₃ := Complex.taylorCoeffZero p 3
    let c₄ := Complex.taylorCoeffZero p 4
    let ν : ℂ := ((4 - c ^ 2 : ℝ) : ℂ)
    ∃ μ ρ ψ : ℂ, ‖μ‖ ≤ 1 ∧ ‖ρ‖ ≤ 1 ∧ ‖ψ‖ ≤ 1 ∧
      2 * c₂ = (c : ℂ) ^ 2 + ν * μ ∧
      4 * c₃ =
        (c : ℂ) ^ 3 + 2 * (c : ℂ) * ν * μ - (c : ℂ) * ν * μ ^ 2 +
          2 * ν * ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) * ρ ∧
      8 * c₄ =
        (c : ℂ) ^ 4 + 3 * (c : ℂ) ^ 2 * ν * μ + (4 - 3 * (c : ℂ) ^ 2) * ν * μ ^ 2 +
          (c : ℂ) ^ 2 * ν * μ ^ 3 +
          4 * ν * ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖ρ‖ ^ 2 : ℝ) : ℂ) * ψ +
          4 * ν * ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) *
            ((c : ℂ) * ρ - (c : ℂ) * μ * ρ - starRingEnd ℂ μ * ρ ^ 2) := by
  intro c₂ c₃ c₄ ν
  obtain ⟨hω_diff, hω0, hω_norm, _⟩ := hp.cayleySchwarzMap_spec
  let ω := Complex.cayleySchwarzMap p
  have hω_schwarz : Complex.IsSchwarzMap ω :=
    Complex.isSchwarzMap_iff.mpr
      ⟨hω_diff, fun z hz ↦ mem_ball_zero_iff.mpr
        ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)), hω0⟩
  let f₀ : ℂ → ℂ := dslope ω 0
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf₀_diff : DifferentiableOn ℂ f₀ (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hω_diff
  have hf₀_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f₀ z‖ ≤ 1 :=
    fun z hz ↦ hω_schwarz.norm_dslope_le_one hz
  have hω_eq : EqOn ω (fun z ↦ z * f₀ z) (Metric.ball 0 1) := fun z _ ↦ by
    have h := (sub_smul_dslope_of_zero hω0 z).symm
    rwa [sub_zero, smul_eq_mul] at h
  obtain ⟨s1, s2, s3, s4⟩ := taylorCoeffZero_id_mul_one_to_four hf₀_diff
  have hw1 : Complex.taylorCoeffZero ω 1 = f₀ 0 := by
    rw [taylorCoeffZero_eq_of_eqOn_ball hω_eq 1, s1, Complex.taylorCoeffZero_zero]
  have hw2 : Complex.taylorCoeffZero ω 2 = Complex.taylorCoeffZero f₀ 1 :=
    (taylorCoeffZero_eq_of_eqOn_ball hω_eq 2).trans s2
  have hw3 : Complex.taylorCoeffZero ω 3 = Complex.taylorCoeffZero f₀ 2 :=
    (taylorCoeffZero_eq_of_eqOn_ball hω_eq 3).trans s3
  have hw4 : Complex.taylorCoeffZero ω 4 = Complex.taylorCoeffZero f₀ 3 :=
    (taylorCoeffZero_eq_of_eqOn_ball hω_eq 4).trans s4
  obtain ⟨hc1_w, hc2_w, hc3_w, hc4_w⟩ := caratheodory_taylorCoeff_eq_cayleySchwarz hp
  change Complex.taylorCoeffZero p 1 = 2 * Complex.taylorCoeffZero ω 1 at hc1_w
  have hf₀0 : f₀ 0 = (c : ℂ) / 2 := by
    rw [hc1, hw1] at hc1_w
    linear_combination -(1 / 2 : ℂ) * hc1_w
  have hf₀0_conj : starRingEnd ℂ (f₀ 0) = (c : ℂ) / 2 := by
    rw [hf₀0, map_div₀, Complex.conj_ofReal, map_ofNat]
  have hf₀0_d : ((1 - ‖f₀ 0‖ ^ 2 : ℝ) : ℂ) = (1 / 4 : ℂ) * ν := by
    have hnorm : ‖f₀ 0‖ = c / 2 := by
      rw [hf₀0, norm_div, Complex.norm_real, Real.norm_of_nonneg hc.1, Complex.norm_ofNat]
    dsimp only [ν]
    rw [hnorm]
    push_cast
    ring
  obtain ⟨f₁, hf₁_diff, hf₁_le, hf₀_123⟩ := schur_step_taylorCoeff hf₀_diff hf₀_le
  dsimp only at hf₀_123
  obtain ⟨hf₀_1, hf₀_2, hf₀_3⟩ := hf₀_123
  obtain ⟨f₂, hf₂_diff, hf₂_le, hf₁_123⟩ := schur_step_taylorCoeff hf₁_diff hf₁_le
  dsimp only at hf₁_123
  obtain ⟨hf₁_1, hf₁_2, _⟩ := hf₁_123
  obtain ⟨f₃, _, hf₃_le, hf₂_123⟩ := schur_step_taylorCoeff hf₂_diff hf₂_le
  dsimp only at hf₂_123
  obtain ⟨hf₂_1, _, _⟩ := hf₂_123
  let μ : ℂ := f₁ 0
  let ρ : ℂ := f₂ 0
  let ψ : ℂ := f₃ 0
  have hb₁0 : Complex.taylorCoeffZero f₁ 0 = μ := Complex.taylorCoeffZero_zero f₁
  have hb₂0 : Complex.taylorCoeffZero f₂ 0 = ρ := Complex.taylorCoeffZero_zero f₂
  have hb₃0 : Complex.taylorCoeffZero f₃ 0 = ψ := Complex.taylorCoeffZero_zero f₃
  refine ⟨μ, ρ, ψ, hf₁_le 0 h0, hf₂_le 0 h0, hf₃_le 0 h0, ?_, ?_, ?_⟩
  · dsimp only [c₂]
    rw [hc2_w]
    change 2 * (2 * Complex.taylorCoeffZero ω 1 ^ 2 + 2 * Complex.taylorCoeffZero ω 2) = _
    rw [hw1, hw2, hf₀_1, hf₀0_d, hf₀0, hb₁0]
    ring
  · dsimp only [c₃]
    rw [hc3_w]
    change 4 * (2 * Complex.taylorCoeffZero ω 1 ^ 3 +
      4 * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
      2 * Complex.taylorCoeffZero ω 3) = _
    rw [hw1, hw2, hw3, hf₀_1, hf₀_2, hf₁_1, hf₀0_d, hf₀0_conj, hf₀0, hb₁0, hb₂0]
    ring
  · dsimp only [c₄]
    rw [hc4_w]
    change 8 * (2 * Complex.taylorCoeffZero ω 1 ^ 4 +
      6 * Complex.taylorCoeffZero ω 1 ^ 2 * Complex.taylorCoeffZero ω 2 +
      2 * Complex.taylorCoeffZero ω 2 ^ 2 +
      4 * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 3 +
      2 * Complex.taylorCoeffZero ω 4) = _
    rw [hw1, hw2, hw3, hw4, hf₀_1, hf₀_2, hf₀_3, hf₁_1, hf₁_2, hf₂_1,
      hf₀0_d, hf₀0_conj, hf₀0, hb₁0, hb₂0, hb₃0]
    dsimp only [ν, μ, ρ, ψ]
    push_cast
    ring

/-- Direct specialization of `libera_zlotkiewicz_coeff_four` when `c₁` has zero imaginary part
and nonnegative real part, automatically deducing `(Complex.taylorCoeffZero p 1).re ≤ 2`. -/
theorem libera_zlotkiewicz_coeff_four_of_im_zero {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p)
    (him : (Complex.taylorCoeffZero p 1).im = 0)
    (hre : 0 ≤ (Complex.taylorCoeffZero p 1).re) :
    let c := (Complex.taylorCoeffZero p 1).re
    let c₂ := Complex.taylorCoeffZero p 2
    let c₃ := Complex.taylorCoeffZero p 3
    let c₄ := Complex.taylorCoeffZero p 4
    let ν : ℂ := ((4 - c ^ 2 : ℝ) : ℂ)
    ∃ μ ρ ψ : ℂ, ‖μ‖ ≤ 1 ∧ ‖ρ‖ ≤ 1 ∧ ‖ψ‖ ≤ 1 ∧
      2 * c₂ = (c : ℂ) ^ 2 + ν * μ ∧
      4 * c₃ =
        (c : ℂ) ^ 3 + 2 * (c : ℂ) * ν * μ - (c : ℂ) * ν * μ ^ 2 +
          2 * ν * ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) * ρ ∧
      8 * c₄ =
        (c : ℂ) ^ 4 + 3 * (c : ℂ) ^ 2 * ν * μ + (4 - 3 * (c : ℂ) ^ 2) * ν * μ ^ 2 +
          (c : ℂ) ^ 2 * ν * μ ^ 3 +
          4 * ν * ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖ρ‖ ^ 2 : ℝ) : ℂ) * ψ +
          4 * ν * ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) *
            ((c : ℂ) * ρ - (c : ℂ) * μ * ρ - starRingEnd ℂ μ * ρ ^ 2) := by
  have hle2 : (Complex.taylorCoeffZero p 1).re ≤ 2 := by
    have hnorm : ‖Complex.taylorCoeffZero p 1‖ ≤ 2 := by
      rw [Complex.taylorCoeffZero_def]
      exact hp.norm_iteratedDeriv_zero_div_factorial_le le_rfl
    exact (Complex.re_le_norm _).trans hnorm
  have hc1 : Complex.taylorCoeffZero p 1 = ((Complex.taylorCoeffZero p 1).re : ℂ) :=
    Complex.ext rfl (him.trans (Complex.ofReal_im _).symm)
  exact libera_zlotkiewicz_coeff_four hp ⟨hre, hle2⟩ hc1

/-! ### Exact Schur expansion of $H_{3,1}(f^{-1})$ and literal-display counterexample -/

/-- Exact Schur-parameter algebraic expansion of the sixth-degree Carathéodory expression for
`H_{3, 1}(f⁻¹)` when `c₁ = (c : ℂ)` and `2 c₂, 4 c₃, 8 c₄` satisfy the fourth-order
Libera–Złotkiewicz equations. -/
theorem thirdHankelDet_eq_schur_formula {c₁ c₂ c₃ c₄ μ ρ ψ : ℂ} {c : ℝ}
    (hc1 : c₁ = (c : ℂ))
    (hc2 : 2 * c₂ = (c : ℂ) ^ 2 + ((4 - c ^ 2 : ℝ) : ℂ) * μ)
    (hc3 : 4 * c₃ =
      (c : ℂ) ^ 3 + 2 * (c : ℂ) * ((4 - c ^ 2 : ℝ) : ℂ) * μ -
        (c : ℂ) * ((4 - c ^ 2 : ℝ) : ℂ) * μ ^ 2 +
        2 * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) * ρ)
    (hc4 : 8 * c₄ =
      (c : ℂ) ^ 4 + 3 * (c : ℂ) ^ 2 * ((4 - c ^ 2 : ℝ) : ℂ) * μ +
        (4 - 3 * (c : ℂ) ^ 2) * ((4 - c ^ 2 : ℝ) : ℂ) * μ ^ 2 +
        (c : ℂ) ^ 2 * ((4 - c ^ 2 : ℝ) : ℂ) * μ ^ 3 +
        4 * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) *
          ((1 - ‖ρ‖ ^ 2 : ℝ) : ℂ) * ψ +
        4 * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) *
          ((c : ℂ) * ρ - (c : ℂ) * μ * ρ - starRingEnd ℂ μ * ρ ^ 2)) :
    let ν : ℂ := ((4 - c ^ 2 : ℝ) : ℂ)
    (1 / 5120 : ℂ) *
      (27 * c₁ ^ 6 - 108 * c₁ ^ 4 * c₂ + 36 * c₁ ^ 3 * c₃ + 117 * c₁ ^ 2 * c₂ ^ 2 -
        88 * c₂ ^ 3 + 72 * c₁ * c₂ * c₃ - 72 * c₁ ^ 2 * c₄ - 80 * c₃ ^ 2 + 96 * c₂ * c₄) =
    (1 / 5120 : ℂ) * ((5 / 4 : ℂ) * (c : ℂ) ^ 6 + ν * (
      -(13 / 2 : ℂ) * (c : ℂ) ^ 4 * μ - 2 * (c : ℂ) ^ 4 * μ ^ 2 +
      (37 * (c : ℂ) ^ 2 - (37 / 4 : ℂ) * (c : ℂ) ^ 4) * μ ^ 2 +
      (c : ℂ) ^ 2 * ν * μ ^ 4 -
      ((236 / 7 : ℂ) + 7 * (-(18 / 7 : ℂ) + (c : ℂ) ^ 2) ^ 2) * μ ^ 3 +
      ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) *
        (2 * (c : ℂ) * ν * (1 - 2 * μ) * μ + 4 * (c : ℂ) ^ 3 * (1 + 3 * μ)) * ρ +
      4 * ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) *
        (3 * (c : ℂ) ^ 2 * starRingEnd ℂ μ - ν * (5 + ((‖μ‖ ^ 2 : ℝ) : ℂ))) * ρ ^ 2 +
      12 * (-(c : ℂ) ^ 2 + 2 * ν * μ) * ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) *
        ((1 - ‖ρ‖ ^ 2 : ℝ) : ℂ) * ψ)) := by
  intro ν
  dsimp only [ν]
  have h2 : c₂ = (1 / 2 : ℂ) * ((c : ℂ) ^ 2 + ((4 - c ^ 2 : ℝ) : ℂ) * μ) := by
    linear_combination (1 / 2 : ℂ) * hc2
  have h3 : c₃ =
      (1 / 4 : ℂ) *
        ((c : ℂ) ^ 3 + 2 * (c : ℂ) * ((4 - c ^ 2 : ℝ) : ℂ) * μ -
          (c : ℂ) * ((4 - c ^ 2 : ℝ) : ℂ) * μ ^ 2 +
          2 * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) * ρ) := by
    linear_combination (1 / 4 : ℂ) * hc3
  have h4 : c₄ =
      (1 / 8 : ℂ) *
        ((c : ℂ) ^ 4 + 3 * (c : ℂ) ^ 2 * ((4 - c ^ 2 : ℝ) : ℂ) * μ +
          (4 - 3 * (c : ℂ) ^ 2) * ((4 - c ^ 2 : ℝ) : ℂ) * μ ^ 2 +
          (c : ℂ) ^ 2 * ((4 - c ^ 2 : ℝ) : ℂ) * μ ^ 3 +
          4 * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) *
            ((1 - ‖ρ‖ ^ 2 : ℝ) : ℂ) * ψ +
          4 * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) *
            ((c : ℂ) * ρ - (c : ℂ) * μ * ρ - starRingEnd ℂ μ * ρ ^ 2)) := by
    linear_combination (1 / 8 : ℂ) * hc4
  rw [hc1, h2, h3, h4]
  push_cast
  rw [← Complex.mul_conj' μ, ← Complex.mul_conj' ρ]
  ring

/-- Genuine-carrier counterexample showing that the literal `ψ`-omitted polynomial expression
for `H_{3, 1}(f⁻¹)` does not equal `thirdHankelDet (Complex.localInvZero f)`: for the explicit
Ozaki close-to-convex function `f(z) = ((1 - z / 2) ^ 2)⁻¹ - 1`, `c₁ = 1`, the fourth-order
Libera–Złotkiewicz parameters are uniquely forced to be `μ = 0, ρ = 0, ψ = 0`, and
`thirdHankelDet (Complex.localInvZero f) = 1 / 4096`, whereas the literal `ψ`-omitted formula
evaluates to `-139 / 20480`. -/
theorem exists_ozaki_eq29_literal_discrepancy :
    ∃ f : ℂ → ℂ, IsOzakiCloseToConvex f ∧
      let p := ozakiCaratheodoryTransform f
      let c₂ := Complex.taylorCoeffZero p 2
      let c₃ := Complex.taylorCoeffZero p 3
      let c₄ := Complex.taylorCoeffZero p 4
      let c : ℝ := 1
      let ν : ℂ := ((4 - c ^ 2 : ℝ) : ℂ)
      Complex.taylorCoeffZero p 1 = (c : ℂ) ∧
      thirdHankelDet (Complex.localInvZero f) = (1 / 4096 : ℂ) ∧
      ∀ μ ρ ψ : ℂ,
        2 * c₂ = (c : ℂ) ^ 2 + ν * μ →
        4 * c₃ =
          (c : ℂ) ^ 3 + 2 * (c : ℂ) * ν * μ - (c : ℂ) * ν * μ ^ 2 +
            2 * ν * ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) * ρ →
        8 * c₄ =
          (c : ℂ) ^ 4 + 3 * (c : ℂ) ^ 2 * ν * μ + (4 - 3 * (c : ℂ) ^ 2) * ν * μ ^ 2 +
            (c : ℂ) ^ 2 * ν * μ ^ 3 +
            4 * ν * ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖ρ‖ ^ 2 : ℝ) : ℂ) * ψ +
            4 * ν * ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) *
              ((c : ℂ) * ρ - (c : ℂ) * μ * ρ - starRingEnd ℂ μ * ρ ^ 2) →
        μ = 0 ∧ ρ = 0 ∧ ψ = 0 ∧
        (1 / 5120 : ℂ) *
          ((5 / 4 : ℂ) * (c : ℂ) ^ 6 + ((4 - c ^ 2 : ℝ) : ℂ) * (
            -(13 / 2 : ℂ) * (c : ℂ) ^ 4 * μ - 2 * (c : ℂ) ^ 4 * μ ^ 2 +
            (37 * (c : ℂ) ^ 2 - (37 / 4 : ℂ) * (c : ℂ) ^ 4) * μ ^ 2 +
            ((4 * c ^ 2 - c ^ 4 : ℝ) : ℂ) * μ ^ 4 -
            ((236 / 7 : ℂ) + 7 * (-(18 / 7 : ℂ) + (c : ℂ) ^ 2) ^ 2) * μ ^ 3 +
            (1 - μ ^ 2) *
              (2 * (c : ℂ) * ((4 - c ^ 2 : ℝ) : ℂ) * (1 - 2 * μ) * μ +
                4 * (c : ℂ) ^ 3 * (1 + 3 * μ)) * ρ +
            4 * (1 - μ ^ 2) *
              (3 * (c : ℂ) ^ 2 * μ - ((4 - c ^ 2 : ℝ) : ℂ) * (5 + μ ^ 2)) * ρ ^ 2 +
            12 * (-(c : ℂ) ^ 2 + 2 * ((4 - c ^ 2 : ℝ) : ℂ) * μ) *
              (1 - μ ^ 2) * (1 - ρ ^ 2))) = (-139 / 20480 : ℂ) ∧
        thirdHankelDet (Complex.localInvZero f) ≠ (-139 / 20480 : ℂ) := by
  let f : ℂ → ℂ := fun z ↦ ((1 - z / 2) ^ 2)⁻¹ - 1
  have hsub_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z / 2 ≠ 0 := fun z hz hzero ↦ by
    have hlt : ‖z / 2‖ < 1 := by
      rw [norm_div, Complex.norm_ofNat]
      linarith [mem_ball_zero_iff.mp hz]
    rw [(sub_eq_zero.mp hzero).symm, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hdf1_at : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt f (((1 - z / 2) ^ 3)⁻¹) z := by
    intro z hz
    have hu : HasDerivAt (fun w : ℂ ↦ 1 - w / 2) (-(1 / 2 : ℂ)) z := by
      simpa using ((hasDerivAt_id z).div_const (2 : ℂ)).const_sub (1 : ℂ)
    have hsq : HasDerivAt (fun w : ℂ ↦ (1 - w / 2) ^ 2) (-(1 - z / 2)) z := by
      convert hu.pow 2 using 1
      ring
    have hinv : HasDerivAt (fun w : ℂ ↦ ((1 - w / 2) ^ 2)⁻¹) (((1 - z / 2) ^ 3)⁻¹) z := by
      convert hsq.inv (pow_ne_zero 2 (hsub_ne z hz)) using 1
      have hne := hsub_ne z hz
      field_simp [hne]
    simpa [f] using hinv.sub_const (1 : ℂ)
  have hdf1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = ((1 - z / 2) ^ 3)⁻¹ :=
    fun z hz ↦ (hdf1_at z hz).deriv
  have hdf2 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (deriv f) z = (3 / 2 : ℂ) * ((1 - z / 2) ^ 4)⁻¹ := by
    intro z hz
    have hev : deriv f =ᶠ[𝓝 z] fun w ↦ ((1 - w / 2) ^ 3)⁻¹ := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hdf1 w hw
    have hu : HasDerivAt (fun w : ℂ ↦ 1 - w / 2) (-(1 / 2 : ℂ)) z := by
      simpa using ((hasDerivAt_id z).div_const (2 : ℂ)).const_sub (1 : ℂ)
    have hpow : HasDerivAt (fun w : ℂ ↦ (1 - w / 2) ^ 3)
        (3 * (1 - z / 2) ^ 2 * (-(1 / 2 : ℂ))) z := by
      convert hu.pow 3 using 1
    have hinv : HasDerivAt (fun w : ℂ ↦ ((1 - w / 2) ^ 3)⁻¹)
        ((3 / 2 : ℂ) * ((1 - z / 2) ^ 4)⁻¹) z := by
      convert hpow.inv (pow_ne_zero 3 (hsub_ne z hz)) using 1
      have hne := hsub_ne z hz
      field_simp [hne]
    exact hev.deriv_eq.trans hinv.deriv
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    fun z hz ↦ (hdf1_at z hz).differentiableAt.differentiableWithinAt
  have hfA : Complex.IsNormalizedAnalytic f := by
    rw [Complex.isNormalizedAnalytic_iff]
    refine ⟨hf_diff, by norm_num [f], ?_⟩
    rw [hdf1 0 h0]
    norm_num
  have hp_ker : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ozakiCaratheodoryTransform f z = Complex.cayleyCaratheodoryKernel (z / 2) := by
    intro z hz
    have hne := hsub_ne z hz
    have hne2 : 2 - z ≠ 0 := fun hzero ↦ hne (by linear_combination (1 / 2 : ℂ) * hzero)
    rw [ozakiCaratheodoryTransform_apply, hdf1 z hz, hdf2 z hz,
      Complex.cayleyCaratheodoryKernel_apply]
    field_simp [hne, hne2]
    ring
  have hf_ozaki : IsOzakiCloseToConvex f := by
    rw [isOzakiCloseToConvex_iff]
    refine ⟨hfA, fun z hz ↦ by
      rw [hdf1 z hz]
      exact inv_ne_zero (pow_ne_zero 3 (hsub_ne z hz)), fun z hz ↦ ?_⟩
    have hz2 : z / 2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat]
      linarith [mem_ball_zero_iff.mp hz]
    have hre_pos : 0 < (ozakiCaratheodoryTransform f z).re := by
      rw [hp_ker z hz]
      exact Complex.isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz2
    simp only [ozakiCaratheodoryTransform_apply, Complex.add_re, Complex.mul_re,
      Complex.div_ofNat, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re,
      zero_div, zero_mul, sub_zero] at hre_pos ⊢
    linarith
  let p := ozakiCaratheodoryTransform f
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (Complex.isCaratheodoryOnDisc_iff.mp
      (Complex.isNormalizedCaratheodory_iff.mp
        hf_ozaki.isNormalizedCaratheodory_ozakiCaratheodoryTransform).1).1
  let u : ℂ → ℂ := fun z ↦ 1 + (-(1 / 2 : ℂ)) * id z
  let r : ℂ → ℂ := fun z ↦ 1 + (1 / 2 : ℂ) * id z
  have hu_diff : DifferentiableOn ℂ u (Metric.ball 0 1) :=
    (differentiableOn_const 1).add (differentiableOn_id.const_mul (-(1 / 2 : ℂ)))
  have heq_pu : EqOn (fun z ↦ p z * u z) r (Metric.ball 0 1) := fun z hz ↦ by
    have hne := hsub_ne z hz
    have hne2 : 2 - z ≠ 0 := fun hzero ↦ hne (by linear_combination (1 / 2 : ℂ) * hzero)
    dsimp only [p, u, r, id]
    rw [hp_ker z hz, Complex.cayleyCaratheodoryKernel_apply]
    field_simp [hne, hne2]
    ring
  obtain ⟨_, m1, m2, m3, m4⟩ := taylorCoeffZero_mul_four hp_diff hu_diff
  obtain ⟨_, i1, i2, i3, i4⟩ := taylorCoeffZero_id_zero_to_four
  have hp0 : Complex.taylorCoeffZero p 0 = 1 := by
    rw [Complex.taylorCoeffZero_zero]
    exact (Complex.isNormalizedCaratheodory_iff.mp
      hf_ozaki.isNormalizedCaratheodory_ozakiCaratheodoryTransform).2
  have hu0 : Complex.taylorCoeffZero u 0 = 1 := by simp [Complex.taylorCoeffZero_zero, u]
  have hu1 : Complex.taylorCoeffZero u 1 = -(1 / 2 : ℂ) := by
    rw [taylorCoeffZero_const_add_const_mul differentiableOn_id 1 (-(1 / 2 : ℂ)) le_rfl,
      i1, mul_one]
  have hu2 : Complex.taylorCoeffZero u 2 = 0 := by
    rw [taylorCoeffZero_const_add_const_mul differentiableOn_id 1 (-(1 / 2 : ℂ)) (by omega),
      i2, mul_zero]
  have hu3 : Complex.taylorCoeffZero u 3 = 0 := by
    rw [taylorCoeffZero_const_add_const_mul differentiableOn_id 1 (-(1 / 2 : ℂ)) (by omega),
      i3, mul_zero]
  have hu4 : Complex.taylorCoeffZero u 4 = 0 := by
    rw [taylorCoeffZero_const_add_const_mul differentiableOn_id 1 (-(1 / 2 : ℂ)) (by omega),
      i4, mul_zero]
  have hr1 : Complex.taylorCoeffZero r 1 = 1 / 2 := by
    rw [taylorCoeffZero_const_add_const_mul differentiableOn_id 1 (1 / 2 : ℂ) le_rfl,
      i1, mul_one]
  have hr2 : Complex.taylorCoeffZero r 2 = 0 := by
    rw [taylorCoeffZero_const_add_const_mul differentiableOn_id 1 (1 / 2 : ℂ) (by omega),
      i2, mul_zero]
  have hr3 : Complex.taylorCoeffZero r 3 = 0 := by
    rw [taylorCoeffZero_const_add_const_mul differentiableOn_id 1 (1 / 2 : ℂ) (by omega),
      i3, mul_zero]
  have hr4 : Complex.taylorCoeffZero r 4 = 0 := by
    rw [taylorCoeffZero_const_add_const_mul differentiableOn_id 1 (1 / 2 : ℂ) (by omega),
      i4, mul_zero]
  have e1 := (taylorCoeffZero_eq_of_eqOn_ball heq_pu 1).symm.trans m1
  rw [hr1, hp0, hu0, hu1] at e1
  have hc1 : Complex.taylorCoeffZero p 1 = 1 := by linear_combination -e1
  have e2 := (taylorCoeffZero_eq_of_eqOn_ball heq_pu 2).symm.trans m2
  rw [hr2, hp0, hu0, hu1, hu2, hc1] at e2
  have hc2 : Complex.taylorCoeffZero p 2 = 1 / 2 := by linear_combination -e2
  have e3 := (taylorCoeffZero_eq_of_eqOn_ball heq_pu 3).symm.trans m3
  rw [hr3, hp0, hu0, hu1, hu2, hu3, hc1, hc2] at e3
  have hc3 : Complex.taylorCoeffZero p 3 = 1 / 4 := by linear_combination -e3
  have e4 := (taylorCoeffZero_eq_of_eqOn_ball heq_pu 4).symm.trans m4
  rw [hr4, hp0, hu0, hu1, hu2, hu3, hu4, hc1, hc2, hc3] at e4
  have hc4 : Complex.taylorCoeffZero p 4 = 1 / 8 := by linear_combination -e4
  have hdet : thirdHankelDet (Complex.localInvZero f) = (1 / 4096 : ℂ) := by
    have h := thirdHankelDet_localInvZero_eq_caratheodory hf_ozaki
    dsimp only at h
    change thirdHankelDet (Complex.localInvZero f) =
      (1 / 5120 : ℂ) * (27 * Complex.taylorCoeffZero p 1 ^ 6 -
        108 * Complex.taylorCoeffZero p 1 ^ 4 * Complex.taylorCoeffZero p 2 +
        36 * Complex.taylorCoeffZero p 1 ^ 3 * Complex.taylorCoeffZero p 3 +
        117 * Complex.taylorCoeffZero p 1 ^ 2 * Complex.taylorCoeffZero p 2 ^ 2 -
        88 * Complex.taylorCoeffZero p 2 ^ 3 +
        72 * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 *
          Complex.taylorCoeffZero p 3 -
        72 * Complex.taylorCoeffZero p 1 ^ 2 * Complex.taylorCoeffZero p 4 -
        80 * Complex.taylorCoeffZero p 3 ^ 2 +
        96 * Complex.taylorCoeffZero p 2 * Complex.taylorCoeffZero p 4) at h
    rw [h, hc1, hc2, hc3, hc4]
    norm_num
  refine ⟨f, hf_ozaki, ?_⟩
  dsimp only
  refine ⟨by simpa only [Complex.ofReal_one] using hc1, hdet,
    fun μ ρ ψ hμ_eq hρ_eq hψ_eq ↦ ?_⟩
  change 2 * Complex.taylorCoeffZero p 2 = _ at hμ_eq
  change 4 * Complex.taylorCoeffZero p 3 = _ at hρ_eq
  change 8 * Complex.taylorCoeffZero p 4 = _ at hψ_eq
  rw [hc2] at hμ_eq
  push_cast at hμ_eq
  have hμ0 : μ = 0 := by linear_combination -(1 / 3 : ℂ) * hμ_eq
  rw [hc3, hμ0] at hρ_eq
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    Complex.ofReal_one, mul_zero, add_zero] at hρ_eq
  push_cast at hρ_eq
  have hρ0 : ρ = 0 := by linear_combination -(1 / 6 : ℂ) * hρ_eq
  rw [hc4, hμ0, hρ0] at hψ_eq
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    Complex.ofReal_one, map_zero, mul_zero, add_zero] at hψ_eq
  push_cast at hψ_eq
  have hψ0 : ψ = 0 := by linear_combination -(1 / 12 : ℂ) * hψ_eq
  refine ⟨hμ0, hρ0, hψ0, ?_, ?_⟩
  · rw [hμ0, hρ0]
    norm_num
  · rw [hdet]
    norm_num

/-! ### Triangle-inequality upper bound on the compact cuboid -/

private lemma norm_ofReal_eq_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ = r := by
  rw [Complex.norm_real, Real.norm_of_nonneg hr]

private lemma norm_schur_hankel_le_vartheta {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 2)
    {μ ρ ψ : ℂ} (hμ : ‖μ‖ ≤ 1) (hρ : ‖ρ‖ ≤ 1) (hψ : ‖ψ‖ ≤ 1) :
    let ν : ℂ := ((4 - c ^ 2 : ℝ) : ℂ)
    ‖(1 / 5120 : ℂ) * ((5 / 4 : ℂ) * (c : ℂ) ^ 6 + ν * (
      -(13 / 2 : ℂ) * (c : ℂ) ^ 4 * μ - 2 * (c : ℂ) ^ 4 * μ ^ 2 +
      (37 * (c : ℂ) ^ 2 - (37 / 4 : ℂ) * (c : ℂ) ^ 4) * μ ^ 2 +
      (c : ℂ) ^ 2 * ν * μ ^ 4 -
      ((236 / 7 : ℂ) + 7 * (-(18 / 7 : ℂ) + (c : ℂ) ^ 2) ^ 2) * μ ^ 3 +
      ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) *
        (2 * (c : ℂ) * ν * (1 - 2 * μ) * μ + 4 * (c : ℂ) ^ 3 * (1 + 3 * μ)) * ρ +
      4 * ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) *
        (3 * (c : ℂ) ^ 2 * starRingEnd ℂ μ - ν * (5 + ((‖μ‖ ^ 2 : ℝ) : ℂ))) * ρ ^ 2 +
      12 * (-(c : ℂ) ^ 2 + 2 * ν * μ) * ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) *
        ((1 - ‖ρ‖ ^ 2 : ℝ) : ℂ) * ψ))‖ ≤
    (1 / 5120 : ℝ) * vartheta c ‖μ‖ ‖ρ‖ := by
  intro ν
  let x : ℝ := ‖μ‖
  let y : ℝ := ‖ρ‖
  have hx0 : 0 ≤ x := norm_nonneg μ
  have hy0 : 0 ≤ y := norm_nonneg ρ
  have hc0 : 0 ≤ c := hc.1
  have hν_nn : 0 ≤ 4 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have hx2_nn : 0 ≤ 1 - x ^ 2 := by nlinarith [hx0, hμ]
  have hy2_nn : 0 ≤ 1 - y ^ 2 := by nlinarith [hy0, hρ]
  have h37_nn : 0 ≤ 37 * c ^ 2 - 37 / 4 * c ^ 4 := by
    have hfac : 37 * c ^ 2 - 37 / 4 * c ^ 4 = 37 / 4 * c ^ 2 * (4 - c ^ 2) := by ring
    rw [hfac]
    positivity
  have h236_nn : 0 ≤ 236 / 7 + 7 * (-18 / 7 + c ^ 2) ^ 2 := by positivity
  have hnc : ‖(c : ℂ)‖ = c := norm_ofReal_eq_of_nonneg hc0
  have hnν : ‖ν‖ = 4 - c ^ 2 := norm_ofReal_eq_of_nonneg hν_nn
  have hnx2 : ‖((1 - ‖μ‖ ^ 2 : ℝ) : ℂ)‖ = 1 - x ^ 2 := norm_ofReal_eq_of_nonneg hx2_nn
  have hny2 : ‖((1 - ‖ρ‖ ^ 2 : ℝ) : ℂ)‖ = 1 - y ^ 2 := norm_ofReal_eq_of_nonneg hy2_nn
  let t₁ : ℂ := -(13 / 2 : ℂ) * (c : ℂ) ^ 4 * μ
  let t₂ : ℂ := (2 : ℂ) * (c : ℂ) ^ 4 * μ ^ 2
  let t₃ : ℂ := (37 * (c : ℂ) ^ 2 - (37 / 4 : ℂ) * (c : ℂ) ^ 4) * μ ^ 2
  let t₄ : ℂ := (c : ℂ) ^ 2 * ν * μ ^ 4
  let t₅ : ℂ := ((236 / 7 : ℂ) + 7 * (-(18 / 7 : ℂ) + (c : ℂ) ^ 2) ^ 2) * μ ^ 3
  let t₆ : ℂ := ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) *
    (2 * (c : ℂ) * ν * (1 - 2 * μ) * μ + 4 * (c : ℂ) ^ 3 * (1 + 3 * μ)) * ρ
  let t₇ : ℂ := 4 * ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) *
    (3 * (c : ℂ) ^ 2 * starRingEnd ℂ μ - ν * (5 + ((‖μ‖ ^ 2 : ℝ) : ℂ))) * ρ ^ 2
  let t₈ : ℂ := 12 * (-(c : ℂ) ^ 2 + 2 * ν * μ) * ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) *
    ((1 - ‖ρ‖ ^ 2 : ℝ) : ℂ) * ψ
  have ht1 : ‖t₁‖ = 13 / 2 * c ^ 4 * x := by
    dsimp only [t₁]
    rw [norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_ofNat, Complex.norm_ofNat,
      norm_pow, hnc]
  have ht2 : ‖t₂‖ = 2 * c ^ 4 * x ^ 2 := by
    dsimp only [t₂]
    rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_pow, hnc]
  have ht3 : ‖t₃‖ = (37 * c ^ 2 - 37 / 4 * c ^ 4) * x ^ 2 := by
    dsimp only [t₃]
    have hcast : (37 * (c : ℂ) ^ 2 - (37 / 4 : ℂ) * (c : ℂ) ^ 4) =
        ((37 * c ^ 2 - 37 / 4 * c ^ 4 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, norm_mul, norm_ofReal_eq_of_nonneg h37_nn, norm_pow]
  have ht4 : ‖t₄‖ = (4 * c ^ 2 - c ^ 4) * x ^ 4 := by
    dsimp only [t₄]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hnc, hnν]
    ring
  have ht5 : ‖t₅‖ = (236 / 7 + 7 * (-18 / 7 + c ^ 2) ^ 2) * x ^ 3 := by
    dsimp only [t₅]
    have hcast : ((236 / 7 : ℂ) + 7 * (-(18 / 7 : ℂ) + (c : ℂ) ^ 2) ^ 2) =
        ((236 / 7 + 7 * (-18 / 7 + c ^ 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, norm_mul, norm_ofReal_eq_of_nonneg h236_nn, norm_pow]
  have ht6 : ‖t₆‖ ≤
      (1 - x ^ 2) * (2 * c * (4 - c ^ 2) * (1 + 2 * x) * x + 4 * c ^ 3 * (1 + 3 * x)) * y := by
    dsimp only [t₆]
    rw [norm_mul, norm_mul, hnx2]
    have hsub1 : ‖1 - 2 * μ‖ ≤ 1 + 2 * x :=
      (norm_sub_le _ _).trans_eq (by rw [norm_one, norm_mul, Complex.norm_ofNat])
    have hadd1 : ‖1 + 3 * μ‖ ≤ 1 + 3 * x :=
      (norm_add_le _ _).trans_eq (by rw [norm_one, norm_mul, Complex.norm_ofNat])
    have hmid : ‖2 * (c : ℂ) * ν * (1 - 2 * μ) * μ + 4 * (c : ℂ) ^ 3 * (1 + 3 * μ)‖ ≤
        2 * c * (4 - c ^ 2) * (1 + 2 * x) * x + 4 * c ^ 3 * (1 + 3 * x) := by
      calc
        ‖2 * (c : ℂ) * ν * (1 - 2 * μ) * μ + 4 * (c : ℂ) ^ 3 * (1 + 3 * μ)‖ ≤
            ‖2 * (c : ℂ) * ν * (1 - 2 * μ) * μ‖ + ‖4 * (c : ℂ) ^ 3 * (1 + 3 * μ)‖ :=
          norm_add_le _ _
        _ = 2 * c * (4 - c ^ 2) * ‖1 - 2 * μ‖ * x + 4 * c ^ 3 * ‖1 + 3 * μ‖ := by
          simp only [norm_mul, norm_pow, Complex.norm_ofNat, hnc, hnν, x]
        _ ≤ 2 * c * (4 - c ^ 2) * (1 + 2 * x) * x + 4 * c ^ 3 * (1 + 3 * x) := by gcongr
    change (1 - x ^ 2) * ‖2 * (c : ℂ) * ν * (1 - 2 * μ) * μ + 4 * (c : ℂ) ^ 3 * (1 + 3 * μ)‖ *
        y ≤ _
    gcongr
  have ht7 : ‖t₇‖ ≤ 4 * (1 - x ^ 2) * (3 * c ^ 2 * x + (4 - c ^ 2) * (5 + x ^ 2)) * y ^ 2 := by
    dsimp only [t₇]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, hnx2, norm_pow]
    have h5x : ‖(5 : ℂ) + ((‖μ‖ ^ 2 : ℝ) : ℂ)‖ = 5 + x ^ 2 := by
      have hcast : (5 : ℂ) + ((‖μ‖ ^ 2 : ℝ) : ℂ) = ((5 + x ^ 2 : ℝ) : ℂ) := by
        dsimp only [x]; push_cast; ring
      rw [hcast, norm_ofReal_eq_of_nonneg (by positivity)]
    have hmid : ‖3 * (c : ℂ) ^ 2 * starRingEnd ℂ μ - ν * (5 + ((‖μ‖ ^ 2 : ℝ) : ℂ))‖ ≤
        3 * c ^ 2 * x + (4 - c ^ 2) * (5 + x ^ 2) :=
      (norm_sub_le _ _).trans_eq (by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, hnc, Complex.norm_conj,
          norm_mul, hnν, h5x])
    change 4 * (1 - x ^ 2) *
        ‖3 * (c : ℂ) ^ 2 * starRingEnd ℂ μ - ν * (5 + ((‖μ‖ ^ 2 : ℝ) : ℂ))‖ * y ^ 2 ≤ _
    gcongr
  have ht8 : ‖t₈‖ ≤ 12 * (c ^ 2 + 2 * (4 - c ^ 2) * x) * (1 - x ^ 2) * (1 - y ^ 2) := by
    dsimp only [t₈]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, hnx2, hny2]
    have hmid : ‖-(c : ℂ) ^ 2 + 2 * ν * μ‖ ≤ c ^ 2 + 2 * (4 - c ^ 2) * x :=
      (norm_add_le _ _).trans_eq (by
        rw [norm_neg, norm_pow, hnc, norm_mul, norm_mul, Complex.norm_ofNat, hnν])
    calc
      12 * ‖-(c : ℂ) ^ 2 + 2 * ν * μ‖ * (1 - x ^ 2) * (1 - y ^ 2) * ‖ψ‖ ≤
          12 * (c ^ 2 + 2 * (4 - c ^ 2) * x) * (1 - x ^ 2) * (1 - y ^ 2) * 1 := by gcongr
      _ = 12 * (c ^ 2 + 2 * (4 - c ^ 2) * x) * (1 - x ^ 2) * (1 - y ^ 2) := mul_one _
  let S : ℂ := t₁ - t₂ + t₃ + t₄ - t₅ + t₆ + t₇ + t₈
  have hS : ‖S‖ ≤
      13 / 2 * c ^ 4 * x + 2 * c ^ 4 * x ^ 2 + (37 * c ^ 2 - 37 / 4 * c ^ 4) * x ^ 2 +
        (4 * c ^ 2 - c ^ 4) * x ^ 4 + (236 / 7 + 7 * (-18 / 7 + c ^ 2) ^ 2) * x ^ 3 +
        (1 - x ^ 2) * (2 * c * (4 - c ^ 2) * (1 + 2 * x) * x + 4 * c ^ 3 * (1 + 3 * x)) * y +
        4 * (1 - x ^ 2) * (3 * c ^ 2 * x + (4 - c ^ 2) * (5 + x ^ 2)) * y ^ 2 +
        12 * (c ^ 2 + 2 * (4 - c ^ 2) * x) * (1 - x ^ 2) * (1 - y ^ 2) := by
    dsimp only [S]
    linarith [norm_add_le (t₁ - t₂ + t₃ + t₄ - t₅ + t₆ + t₇) t₈,
      norm_add_le (t₁ - t₂ + t₃ + t₄ - t₅ + t₆) t₇,
      norm_add_le (t₁ - t₂ + t₃ + t₄ - t₅) t₆,
      norm_sub_le (t₁ - t₂ + t₃ + t₄) t₅,
      norm_add_le (t₁ - t₂ + t₃) t₄,
      norm_add_le (t₁ - t₂) t₃,
      norm_sub_le t₁ t₂, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8]
  change ‖(1 / 5120 : ℂ) * ((5 / 4 : ℂ) * (c : ℂ) ^ 6 + ν * S)‖ ≤
    (1 / 5120 : ℝ) * vartheta c x y
  rw [norm_mul, one_div, norm_inv, Complex.norm_ofNat, ← one_div, vartheta_def]
  have hmain : ‖(5 / 4 : ℂ) * (c : ℂ) ^ 6 + ν * S‖ ≤
      5 / 4 * c ^ 6 + (4 - c ^ 2) *
        (13 / 2 * c ^ 4 * x + 2 * c ^ 4 * x ^ 2 + (37 * c ^ 2 - 37 / 4 * c ^ 4) * x ^ 2 +
          (4 * c ^ 2 - c ^ 4) * x ^ 4 + (236 / 7 + 7 * (-18 / 7 + c ^ 2) ^ 2) * x ^ 3 +
          (1 - x ^ 2) * (2 * c * (4 - c ^ 2) * (1 + 2 * x) * x + 4 * c ^ 3 * (1 + 3 * x)) * y +
          4 * (1 - x ^ 2) * (3 * c ^ 2 * x + (4 - c ^ 2) * (5 + x ^ 2)) * y ^ 2 +
          12 * (c ^ 2 + 2 * (4 - c ^ 2) * x) * (1 - x ^ 2) * (1 - y ^ 2)) := by
    calc
      ‖(5 / 4 : ℂ) * (c : ℂ) ^ 6 + ν * S‖ ≤ ‖(5 / 4 : ℂ) * (c : ℂ) ^ 6‖ + ‖ν * S‖ :=
        norm_add_le _ _
      _ = 5 / 4 * c ^ 6 + (4 - c ^ 2) * ‖S‖ := by
        rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_ofNat, norm_pow, hnc,
          norm_mul, hnν]
      _ ≤ _ := by gcongr
  gcongr

/-- Cuboid upper bound `‖thirdHankelDet (Complex.localInvZero f)‖ ≤ (1 / 5120) * vartheta c x y`
for every `f ∈ IsOzakiCloseToConvex`, achieved via unit-circle rotational normalization with
`c = ‖c₁‖ ∈ [0, 2]`, `x = ‖μ‖ ∈ [0, 1]`, and `y = ‖ρ‖ ∈ [0, 1]`. -/
theorem exists_mem_cuboid_norm_thirdHankelDet_localInvZero_le {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex f) :
    ∃ c ∈ Set.Icc (0 : ℝ) 2, ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1,
      ‖thirdHankelDet (Complex.localInvZero f)‖ ≤ (1 / 5120 : ℝ) * vartheta c x y := by
  let p₀ := ozakiCaratheodoryTransform f
  have hp₀ : Complex.IsNormalizedCaratheodory p₀ :=
    hf.isNormalizedCaratheodory_ozakiCaratheodoryTransform
  let c₁ : ℂ := Complex.taylorCoeffZero p₀ 1
  let c : ℝ := ‖c₁‖
  have hc : c ∈ Set.Icc (0 : ℝ) 2 := by
    refine ⟨norm_nonneg c₁, ?_⟩
    dsimp only [c, c₁]
    rw [Complex.taylorCoeffZero_def]
    exact hp₀.norm_iteratedDeriv_zero_div_factorial_le le_rfl
  let u : ℂ := if c₁ = 0 then 1 else starRingEnd ℂ c₁ / (‖c₁‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    split_ifs with h0
    · exact norm_one
    · have hn0 : ‖c₁‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      rw [norm_div, Complex.norm_conj, norm_ofReal_eq_of_nonneg (norm_nonneg c₁), div_self hn0]
  have huc₁ : u * c₁ = (c : ℂ) := by
    dsimp only [u, c]
    split_ifs with h0
    · simp [h0]
    · have hn0 : (‖c₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      calc
        starRingEnd ℂ c₁ / (‖c₁‖ : ℂ) * c₁ = (starRingEnd ℂ c₁ * c₁) / (‖c₁‖ : ℂ) :=
          div_mul_eq_mul_div _ _ _
        _ = (‖c₁‖ : ℂ) ^ 2 / (‖c₁‖ : ℂ) := by rw [Complex.conj_mul']
        _ = (‖c₁‖ : ℂ) := by field_simp [hn0]
  obtain ⟨hf_rot, htrans_rot⟩ := hf.rotate hu
  let p := ozakiCaratheodoryTransform (rotateAnalytic u f)
  have hp : Complex.IsNormalizedCaratheodory p :=
    hf_rot.isNormalizedCaratheodory_ozakiCaratheodoryTransform
  have hp₀_diff : DifferentiableOn ℂ p₀ (Metric.ball 0 1) :=
    (Complex.isCaratheodoryOnDisc_iff.mp (Complex.isNormalizedCaratheodory_iff.mp hp₀).1).1
  have hc1_rot : Complex.taylorCoeffZero p 1 = (c : ℂ) := by
    have hev : p =ᶠ[𝓝 (0 : ℂ)] fun z ↦ p₀ (u * z) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
      exact htrans_rot z hz
    have hd_at : HasDerivAt (fun z ↦ p₀ (u * z)) (deriv p₀ (u * 0) * u) 0 :=
      ((hp₀_diff.differentiableAt
        (isOpen_ball.mem_nhds (by simp [mem_ball_self one_pos]))).hasDerivAt).comp 0
        (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul u)
    rw [Complex.taylorCoeffZero_one, hev.deriv_eq, hd_at.deriv, mul_zero,
      ← Complex.taylorCoeffZero_one, mul_comm]
    exact huc₁
  obtain ⟨μ, ρ, ψ, hμ, hρ, hψ, hc2, hc3, hc4⟩ :=
    libera_zlotkiewicz_coeff_four hp hc hc1_rot
  refine ⟨c, hc, ‖μ‖, ⟨norm_nonneg μ, hμ⟩, ‖ρ‖, ⟨norm_nonneg ρ, hρ⟩, ?_⟩
  rw [← norm_thirdHankelDet_localInvZero_rotate hf hu]
  have hdet := thirdHankelDet_localInvZero_eq_caratheodory hf_rot
  dsimp only at hdet
  have hschur := thirdHankelDet_eq_schur_formula hc1_rot hc2 hc3 hc4
  dsimp only at hschur
  rw [hdet, hschur]
  exact norm_schur_hankel_le_vartheta hc hμ hρ hψ

end

end Papers.arxiv_2310_02666
