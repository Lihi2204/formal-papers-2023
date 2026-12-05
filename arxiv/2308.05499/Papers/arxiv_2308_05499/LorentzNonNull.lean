module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Ayla Erdur Kara,
   "Singular Minimal Ruled Surfaces", arXiv:2308.05499 (v1), https://arxiv.org/abs/2308.05499.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05499.LorentzSurfaces

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lorentzian Non-Null Ruling Frame & `\label{propos}` (`Section 4a`)

Partial formalization of Section 4a of Muhittin Evren Aydin and Ayla Erdur Kara,
*"Singular Minimal Ruled Surfaces"* (`arXiv:2308.05499v1`), using standard Lean axioms
(see `LorentzNonNullTheorem.lean` and `LorentzNonNullExamples.lean` for `\label{L-1}` and
sharpness counterexamples):

- **Proposition `\label{propos}` counterexample and sharp repair**: `prop_4_1_counterexample`
  exhibits a spacelike non-cylindrical ruled surface satisfying all hypotheses of Proposition
  `\label{propos}` for which no striction reparametrization satisfies both
  $\langle \gamma', w \rangle_L = 0$ and $\langle \gamma', w' \rangle_L = 0$;
  `lorentz_striction_reparam` establishes the sharp compatibility condition.
- **Non-null frame equations and Eq. (3) polynomial**: `lorentzP`, `lorentzQ`,
  `lorentz_nonNull_basis_expansion`, `lorentz_nonNull_frame_derivs`,
  `lorentz_nonNull_poly_eq`, plus polynomial-vanishing and non-planarity helpers
  (`four_distinct_of_isOpen_nonempty`, `cubic_coeffs_zero`,
  `eq_zero_of_lorentzInner_eq_zero_of_det3_ne_zero`, `not_isLorentzPlanarOn_of_det3_ne_zero`).
-/

public section

open Filter Function Matrix Set
open scoped ContDiff Topology

noncomputable section

namespace Papers.arxiv_2308_05499

local notation "𝕃³" => (Fin 3 → ℝ)

private lemma differentiableAt_deriv_of_contDiffAt_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {s : ℝ} (hf : ContDiffAt ℝ 2 f s) :
    DifferentiableAt ℝ (deriv f) s := by
  have hf1 : ContDiffAt ℝ 1 (deriv f) s := by
    simpa using (hf.derivWithin (m := 1) (by norm_num))
  exact hf1.differentiableAt one_ne_zero

/-- Any nonempty open subset of `ℝ` contains four pairwise distinct points. -/
theorem four_distinct_of_isOpen_nonempty {J : Set ℝ} (hJo : IsOpen J) (hJne : J.Nonempty) :
    ∃ t₀ t₁ t₂ t₃ : ℝ, t₀ ∈ J ∧ t₁ ∈ J ∧ t₂ ∈ J ∧ t₃ ∈ J ∧
      t₀ ≠ t₁ ∧ t₀ ≠ t₂ ∧ t₀ ≠ t₃ ∧ t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ := by
  obtain ⟨a, ha⟩ := hJne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hJo a ha
  have hmem : ∀ c : ℝ, |c| < r → a + c ∈ J := fun c hc ↦
    hball (by simpa [Metric.mem_ball, Real.dist_eq] using hc)
  refine ⟨a, a + r / 4, a + r / 2, a + 3 * r / 4, ha,
    hmem (r / 4) (by rw [abs_of_pos (by linarith)]; linarith),
    hmem (r / 2) (by rw [abs_of_pos (by linarith)]; linarith),
    hmem (3 * r / 4) (by rw [abs_of_pos (by linarith)]; linarith),
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith

/-- A real cubic vanishing at four pairwise distinct points in `J` has all coefficients zero. -/
theorem cubic_coeffs_zero {A₀ A₁ A₂ A₃ : ℝ} {J : Set ℝ}
    (hJ : ∃ t₀ t₁ t₂ t₃ : ℝ, t₀ ∈ J ∧ t₁ ∈ J ∧ t₂ ∈ J ∧ t₃ ∈ J ∧
      t₀ ≠ t₁ ∧ t₀ ≠ t₂ ∧ t₀ ≠ t₃ ∧ t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃)
    (hpoly : ∀ t ∈ J, A₀ + A₁ * t + A₂ * t ^ 2 + A₃ * t ^ 3 = 0) :
    A₀ = 0 ∧ A₁ = 0 ∧ A₂ = 0 ∧ A₃ = 0 := by
  obtain ⟨t₀, t₁, t₂, t₃, ht₀, ht₁, ht₂, ht₃, h01, h02, h03, h12, h13, h23⟩ := hJ
  have hp₀ := hpoly t₀ ht₀
  have hp₁ := hpoly t₁ ht₁
  have hp₂ := hpoly t₂ ht₂
  have hp₃ := hpoly t₃ ht₃
  have hg : ∀ t : ℝ, A₀ + A₁ * t + A₂ * t ^ 2 + A₃ * t ^ 3 = 0 → t ≠ t₀ →
      A₁ + A₂ * (t + t₀) + A₃ * (t ^ 2 + t * t₀ + t₀ ^ 2) = 0 := fun t ht hne ↦
    (mul_eq_zero.mp (show (t - t₀) * (A₁ + A₂ * (t + t₀) +
      A₃ * (t ^ 2 + t * t₀ + t₀ ^ 2)) = 0 by linear_combination ht - hp₀)).resolve_left
      (sub_ne_zero.mpr hne)
  have hg₁ := hg t₁ hp₁ h01.symm
  have hg₂ := hg t₂ hp₂ h02.symm
  have hg₃ := hg t₃ hp₃ h03.symm
  have hh : ∀ t : ℝ, A₁ + A₂ * (t + t₀) + A₃ * (t ^ 2 + t * t₀ + t₀ ^ 2) = 0 → t ≠ t₁ →
      A₂ + A₃ * (t + t₁ + t₀) = 0 := fun t ht hne ↦
    (mul_eq_zero.mp (show (t - t₁) * (A₂ + A₃ * (t + t₁ + t₀)) = 0 by
      linear_combination ht - hg₁)).resolve_left (sub_ne_zero.mpr hne)
  have hh₂ := hh t₂ hg₂ h12.symm
  have hh₃ := hh t₃ hg₃ h13.symm
  have hA₃ : A₃ = 0 := (mul_eq_zero.mp (show (t₃ - t₂) * A₃ = 0 by
    linear_combination hh₃ - hh₂)).resolve_left (sub_ne_zero.mpr h23.symm)
  have hA₂ : A₂ = 0 := by linear_combination hh₂ - (t₂ + t₁ + t₀) * hA₃
  have hA₁ : A₁ = 0 := by
    linear_combination hg₁ - (t₁ + t₀) * hA₂ - (t₁ ^ 2 + t₁ * t₀ + t₀ ^ 2) * hA₃
  have hA₀ : A₀ = 0 := by linear_combination hp₀ - t₀ * hA₁ - t₀ ^ 2 * hA₂ - t₀ ^ 3 * hA₃
  exact ⟨hA₀, hA₁, hA₂, hA₃⟩

/-- A vector Lorentz-orthogonal to three vectors with nonzero determinant must be zero. -/
theorem eq_zero_of_lorentzInner_eq_zero_of_det3_ne_zero {u₁ u₂ u₃ n : 𝕃³}
    (hdet : det3 u₁ u₂ u₃ ≠ 0)
    (h₁ : lorentzInner u₁ n = 0) (h₂ : lorentzInner u₂ n = 0) (h₃ : lorentzInner u₃ n = 0) :
    n = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![u₁, u₂, u₃]
  let n' : 𝕃³ := ![n 0, n 1, -n 2]
  have hMdet : M.det ≠ 0 := by simpa [M, det3_def] using hdet
  have hmul : M *ᵥ n' = 0 := by
    ext i
    simp only [M, n', Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply]
    fin_cases i <;> dsimp
    · rw [lorentzInner_apply] at h₁; linarith
    · rw [lorentzInner_apply] at h₂; linarith
    · rw [lorentzInner_apply] at h₃; linarith
  have hn' : n' = 0 := M.eq_zero_of_mulVec_eq_zero hMdet hmul
  have hn0 : n' 0 = 0 := congr_fun hn' 0
  have hn1 : n' 1 = 0 := congr_fun hn' 1
  have hn2 : n' 2 = 0 := congr_fun hn' 2
  dsimp [n'] at hn0 hn1 hn2
  ext k
  fin_cases k
  · exact hn0
  · exact hn1
  · dsimp; linarith

/-- A Lorentzian ruled surface is non-planar whenever `(γ'(s), w(s), w'(s)) ≠ 0` at some
point `(s, t₁), (s, t₂)` in an open product domain `I × J`. -/
theorem not_isLorentzPlanarOn_of_det3_ne_zero {γ w : ℝ → 𝕃³} {I J : Set ℝ}
    {s t₁ t₂ : ℝ} (hI : IsOpen I) (hs : s ∈ I) (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) (ht12 : t₁ ≠ t₂)
    (hγ : DifferentiableAt ℝ γ s) (hw : DifferentiableAt ℝ w s)
    (hdet : det3 (deriv γ s) (w s) (deriv w s) ≠ 0) :
    ¬ IsLorentzPlanarOn (lorentzRuledSurface γ w) {p | p 0 ∈ I ∧ p 1 ∈ J} := by
  rintro ⟨n, c, hn0, hpl⟩
  have hwn : ∀ r ∈ I, lorentzInner (w r) n = 0 := fun r hr ↦ by
    have h1 := hpl ![r, t₁] ⟨hr, ht₁⟩
    have h2 := hpl ![r, t₂] ⟨hr, ht₂⟩
    simp only [lorentzRuledSurface_apply, lorentzInner_add_left, lorentzInner_smul_left] at h1 h2
    have hsub : (t₁ - t₂) * lorentzInner (w r) n = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ht12)
  have hγn : ∀ r ∈ I, lorentzInner (γ r) n = c := fun r hr ↦ by
    have h1 := hpl ![r, t₁] ⟨hr, ht₁⟩
    simp only [lorentzRuledSurface_apply, lorentzInner_add_left, lorentzInner_smul_left,
      hwn r hr, mul_zero, add_zero] at h1
    exact h1
  have hdw_n : lorentzInner (deriv w s) n = 0 := by
    have hev : (fun r ↦ lorentzInner (w r) n) =ᶠ[𝓝 s] 0 :=
      Filter.eventuallyEq_of_mem (hI.mem_nhds hs) hwn
    have hd := (hasDerivAt_lorentzInner hw.hasDerivAt (hasDerivAt_const s n)).unique
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev)
    simpa using hd
  have hdγ_n : lorentzInner (deriv γ s) n = 0 := by
    have hev : (fun r ↦ lorentzInner (γ r) n) =ᶠ[𝓝 s] fun _ ↦ c :=
      Filter.eventuallyEq_of_mem (hI.mem_nhds hs) hγn
    have hd := (hasDerivAt_lorentzInner hγ.hasDerivAt (hasDerivAt_const s n)).unique
      ((hasDerivAt_const s c).congr_of_eventuallyEq hev)
    simpa using hd
  exact hn0 (eq_zero_of_lorentzInner_eq_zero_of_det3_ne_zero hdet hdγ_n (hwn s hs) hdw_n)

/-! ### 1. Proposition `\label{propos}` Counterexample and Striction Reparametrization -/

section StrictionReparam

private lemma hasDerivAt_w_prop41 (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (![Real.cos r, Real.sin r, 0] : 𝕃³))
      ![-Real.sin s, Real.cos s, 0] s := by
  refine hasDerivAt_pi.mpr fun k ↦ ?_
  fin_cases k
  · exact Real.hasDerivAt_cos s
  · exact Real.hasDerivAt_sin s
  · exact hasDerivAt_const s 0

private lemma hasDerivAt_gamma_prop41 (s : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ (![r * Real.cos r - Real.sin r, r * Real.sin r + Real.cos r, r] : 𝕃³))
      ![-s * Real.sin s, s * Real.cos s, 1] s := by
  refine hasDerivAt_pi.mpr fun k ↦ ?_
  fin_cases k
  · exact (((hasDerivAt_id' s).mul (Real.hasDerivAt_cos s)).sub
      (Real.hasDerivAt_sin s)).congr_deriv (by
        simp [Matrix.cons_val_zero])
  · exact (((hasDerivAt_id' s).mul (Real.hasDerivAt_sin s)).add
      (Real.hasDerivAt_cos s)).congr_deriv (by
        simp [Matrix.cons_val_one])
  · exact hasDerivAt_id' s

/-- **Counterexample to Proposition `\label{propos}`** (`main.tex` lines 295–321):
for $I = (2, 4)$, $J = (0, 1)$, $w(s) = (\cos s, \sin s, 0)$, and
$\gamma_1(s) = (s \cos s - \sin s, s \sin s + \cos s, s)$, the ruled surface
$X_1(s, t) = \gamma_1(s) + t w(s)$ satisfies every hypothesis of Proposition `\label{propos}`
and is everywhere spacelike on $I \times J$, yet no $C^1$ striction shift
$\gamma(s) = \gamma_1(s) + \lambda(s) w(s)$ (nor any unit-speed $s$-reparametrization
$\gamma(u) = \gamma_1(\varphi(u)) + \mu(u) w(\varphi(u))$ with $(\varphi')^2 = 1$) can
simultaneously satisfy $\langle \gamma', w \rangle_L = 0$ and
$\langle \gamma', w' \rangle_L = 0$. -/
theorem prop_4_1_counterexample :
    let I : Set ℝ := Set.Ioo 2 4
    let J : Set ℝ := Set.Ioo 0 1
    let w : ℝ → 𝕃³ := fun s ↦ ![Real.cos s, Real.sin s, 0]
    let γ₁ : ℝ → 𝕃³ := fun s ↦ ![s * Real.cos s - Real.sin s, s * Real.sin s + Real.cos s, s]
    let X₁ := lorentzRuledSurface γ₁ w
    (∀ s ∈ I, 0 < lorentzInner (deriv γ₁ s) (deriv γ₁ s) ∧
        lorentzInner (deriv γ₁ s) (w s) = 0 ∧
        lorentzInner (w s) (w s) = 1 ∧
        lorentzInner (deriv w s) (deriv w s) = 1 ∧
        deriv w s ≠ 0) ∧
      (∀ p : Fin 2 → ℝ, p 0 ∈ I → p 1 ∈ J → IsSpacelikeSurfaceAt X₁ p) ∧
      (∀ lam : ℝ → ℝ, ContDiffOn ℝ 1 lam I → ∃ s ∈ I,
        ¬ (lorentzInner (deriv (fun r ↦ γ₁ r + lam r • w r) s) (w s) = 0 ∧
          lorentzInner (deriv (fun r ↦ γ₁ r + lam r • w r) s) (deriv w s) = 0)) ∧
      (∀ (U : Set ℝ) (φ μ : ℝ → ℝ), IsOpen U → U.Nonempty → (∀ u ∈ U, φ u ∈ I) →
        ContDiffOn ℝ 1 φ U → ContDiffOn ℝ 1 μ U → (∀ u ∈ U, deriv φ u ^ 2 = 1) →
        ∃ u ∈ U, ¬ (lorentzInner (deriv (fun r ↦ γ₁ (φ r) + μ r • w (φ r)) u) (w (φ u)) = 0 ∧
          lorentzInner (deriv (fun r ↦ γ₁ (φ r) + μ r • w (φ r)) u)
            (deriv (w ∘ φ) u) = 0)) := by
  dsimp only
  let I : Set ℝ := Set.Ioo 2 4
  let J : Set ℝ := Set.Ioo 0 1
  let w : ℝ → 𝕃³ := fun s ↦ ![Real.cos s, Real.sin s, 0]
  let γ₁ : ℝ → 𝕃³ := fun s ↦ ![s * Real.cos s - Real.sin s, s * Real.sin s + Real.cos s, s]
  let X₁ := lorentzRuledSurface γ₁ w
  have hdw : ∀ s, deriv w s = ![-Real.sin s, Real.cos s, 0] :=
    fun s ↦ (hasDerivAt_w_prop41 s).deriv
  have hdγ : ∀ s, deriv γ₁ s = ![-s * Real.sin s, s * Real.cos s, 1] :=
    fun s ↦ (hasDerivAt_gamma_prop41 s).deriv
  have hγ_w : ∀ s, lorentzInner (deriv γ₁ s) (w s) = 0 := fun s ↦ by
    rw [hdγ s, lorentzInner_apply]; dsimp [w]; ring
  have hww : ∀ s, lorentzInner (w s) (w s) = 1 := fun s ↦ by
    rw [lorentzInner_apply]; dsimp [w]; nlinarith [Real.sin_sq_add_cos_sq s]
  have hdw_dw : ∀ s, lorentzInner (deriv w s) (deriv w s) = 1 := fun s ↦ by
    rw [hdw s, lorentzInner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    nlinarith [Real.sin_sq_add_cos_sq s]
  have hdw_w : ∀ s, lorentzInner (deriv w s) (w s) = 0 := fun s ↦ by
    rw [hdw s, lorentzInner_apply]; dsimp [w]; ring
  have hdγ_dw : ∀ s, lorentzInner (deriv γ₁ s) (deriv w s) = s := fun s ↦ by
    rw [hdγ s, hdw s, lorentzInner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    calc (-s * Real.sin s) * (-Real.sin s) + (s * Real.cos s) * Real.cos s - 1 * 0
        = s * (Real.sin s ^ 2 + Real.cos s ^ 2) := by ring
      _ = s := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hdγ_dγ : ∀ s, lorentzInner (deriv γ₁ s) (deriv γ₁ s) = s ^ 2 - 1 := fun s ↦ by
    rw [hdγ s, lorentzInner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    calc (-s * Real.sin s) * (-s * Real.sin s) +
          (s * Real.cos s) * (s * Real.cos s) - 1 * 1
        = s ^ 2 * (Real.sin s ^ 2 + Real.cos s ^ 2) - 1 := by ring
      _ = s ^ 2 - 1 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  refine ⟨fun s hs ↦ ?_, fun p hp0 hp1 ↦ ?_, fun lam hlam ↦ ?_,
      fun U φ μ hUo hUne hφI hφ hμ hφ' ↦ ?_⟩
  · refine ⟨?_, hγ_w s, hww s, hdw_dw s, fun h0 ↦ ?_⟩
    · rw [hdγ_dγ s]; nlinarith [hs.1, hs.2]
    · have := hdw_dw s; rw [h0, lorentzInner_zero_left] at this; norm_num at this
  · have hw_diff : DifferentiableAt ℝ w (p 0) := (hasDerivAt_w_prop41 (p 0)).differentiableAt
    have hγ_diff : DifferentiableAt ℝ γ₁ (p 0) := (hasDerivAt_gamma_prop41 (p 0)).differentiableAt
    have hX0 : PseudoEuclidean.coordPartial 0 X₁ p = deriv γ₁ (p 0) + p 1 • deriv w (p 0) := by
      rw [coordPartial_lorentzRuledSurface hγ_diff hw_diff 0]; simp
    have hX1 : PseudoEuclidean.coordPartial 1 X₁ p = w (p 0) := by
      rw [coordPartial_lorentzRuledSurface hγ_diff hw_diff 1]; simp
    have hE : lorentzE X₁ p = (p 0 + p 1) ^ 2 - 1 := by
      rw [lorentzE_def, hX0, lorentzInner_add_left, lorentzInner_add_right, lorentzInner_add_right,
        lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_smul_right,
        lorentzInner_smul_left, hdγ_dγ (p 0), hdγ_dw (p 0), lorentzInner_comm (deriv w (p 0)),
        hdγ_dw (p 0), hdw_dw (p 0)]
      ring
    have hF : lorentzF X₁ p = 0 := by
      rw [lorentzF_def, hX0, hX1, lorentzInner_add_left, lorentzInner_smul_left, hγ_w (p 0),
        hdw_w (p 0), mul_zero, add_zero]
    have hG : lorentzG X₁ p = 1 := by rw [lorentzG_def, hX1, hww (p 0)]
    have hE_pos : 0 < lorentzE X₁ p := by rw [hE]; nlinarith [hp0.1, hp1.1]
    refine ⟨?_, hE_pos⟩
    rw [lorentzMetricDisc_def, hF, hG]; nlinarith
  · by_contra hcon
    push Not at hcon
    have hlam_diff : ∀ s ∈ I, DifferentiableAt ℝ lam s := fun s hs ↦
      (hlam.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hs)
    have hderiv_lam : ∀ s ∈ I,
        deriv (fun r ↦ γ₁ r + lam r • w r) s =
          deriv γ₁ s + deriv lam s • w s + lam s • deriv w s := fun s hs ↦ by
      have h1 := (hasDerivAt_gamma_prop41 s).add
        ((hlam_diff s hs).hasDerivAt.smul (hasDerivAt_w_prop41 s))
      change deriv (γ₁ + lam • w) s = _
      rw [h1.deriv, hdγ s, hdw s]
      ext k; fin_cases k <;> simp [w] <;> ring
    have hlam_eq : ∀ s ∈ I, lam s = -s := fun s hs ↦ by
      have hdw_orth := (hcon s hs).2
      change lorentzInner (deriv (fun r ↦ γ₁ r + lam r • w r) s) (deriv w s) = 0 at hdw_orth
      rw [hderiv_lam s hs, lorentzInner_add_left, lorentzInner_add_left, lorentzInner_smul_left,
        lorentzInner_smul_left, hdγ_dw s, lorentzInner_comm (w s), hdw_w s, hdw_dw s] at hdw_orth
      linarith
    have hs3 : (3 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
    have hd_lam : deriv lam 3 = -1 := by
      have hev : lam =ᶠ[𝓝 3] fun r ↦ -r :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs3) hlam_eq
      simpa using (hev.deriv_eq ▸ (hasDerivAt_id' (3 : ℝ)).neg.deriv)
    have hw_orth := (hcon 3 hs3).1
    change lorentzInner (deriv (fun r ↦ γ₁ r + lam r • w r) 3) (w 3) = 0 at hw_orth
    rw [hderiv_lam 3 hs3, lorentzInner_add_left, lorentzInner_add_left, lorentzInner_smul_left,
      lorentzInner_smul_left, hγ_w 3, hww 3, hdw_w 3, hd_lam] at hw_orth
    linarith
  · by_contra hcon
    push Not at hcon
    obtain ⟨u₀, hu₀⟩ := hUne
    have hφ_diff : ∀ u ∈ U, DifferentiableAt ℝ φ u := fun u hu ↦
      (hφ.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds hu)
    have hμ_diff : ∀ u ∈ U, DifferentiableAt ℝ μ u := fun u hu ↦
      (hμ.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds hu)
    have hdw_comp : ∀ u ∈ U, deriv (w ∘ φ) u = deriv φ u • deriv w (φ u) := fun u hu ↦ by
      have h := (hasDerivAt_w_prop41 (φ u)).scomp u (hφ_diff u hu).hasDerivAt
      rw [h.deriv, hdw (φ u)]
    have hderiv_rep : ∀ u ∈ U,
        deriv (fun r ↦ γ₁ (φ r) + μ r • w (φ r)) u =
          deriv φ u • deriv γ₁ (φ u) + deriv μ u • w (φ u) +
            (μ u * deriv φ u) • deriv w (φ u) := fun u hu ↦ by
      have hwφ := (hasDerivAt_w_prop41 (φ u)).scomp u (hφ_diff u hu).hasDerivAt
      have hγφ := (hasDerivAt_gamma_prop41 (φ u)).scomp u (hφ_diff u hu).hasDerivAt
      have h1 := hγφ.add ((hμ_diff u hu).hasDerivAt.smul hwφ)
      change deriv ((γ₁ ∘ φ) + μ • (w ∘ φ)) u = _
      rw [h1.deriv, hdγ (φ u), hdw (φ u)]
      ext k; fin_cases k <;> simp [w] <;> ring
    have hμ_eq : ∀ u ∈ U, μ u = -φ u := fun u hu ↦ by
      have hdw_orth := (hcon u hu).2
      change lorentzInner (deriv (fun r ↦ γ₁ (φ r) + μ r • w (φ r)) u)
        (deriv (w ∘ φ) u) = 0 at hdw_orth
      rw [hderiv_rep u hu, hdw_comp u hu, lorentzInner_smul_right, lorentzInner_add_left,
        lorentzInner_add_left, lorentzInner_smul_left, lorentzInner_smul_left,
        lorentzInner_smul_left, hdγ_dw (φ u), lorentzInner_comm (w (φ u)),
        hdw_w (φ u), hdw_dw (φ u)] at hdw_orth
      have hsq : deriv φ u ^ 2 = 1 := hφ' u hu
      have hmul : deriv φ u * (deriv φ u * φ u + deriv μ u * 0 + μ u * deriv φ u * 1) =
          deriv φ u ^ 2 * (φ u + μ u) := by ring
      rw [hmul, hsq, one_mul] at hdw_orth
      linarith
    have hdμ : deriv μ u₀ = -deriv φ u₀ := by
      have hev : μ =ᶠ[𝓝 u₀] fun r ↦ -φ r :=
        Filter.eventuallyEq_of_mem (hUo.mem_nhds hu₀) hμ_eq
      rw [hev.deriv_eq]
      exact (hφ_diff u₀ hu₀).hasDerivAt.neg.deriv
    have hw_orth := (hcon u₀ hu₀).1
    change lorentzInner (deriv (fun r ↦ γ₁ (φ r) + μ r • w (φ r)) u₀) (w (φ u₀)) = 0 at hw_orth
    rw [hderiv_rep u₀ hu₀, lorentzInner_add_left, lorentzInner_add_left, lorentzInner_smul_left,
      lorentzInner_smul_left, lorentzInner_smul_left, hγ_w (φ u₀), hww (φ u₀), hdw_w (φ u₀),
      hdμ] at hw_orth
    have h0 : deriv φ u₀ = 0 := by linarith
    have hsq := hφ' u₀ hu₀
    rw [h0] at hsq
    norm_num at hsq

/-- **Sharp repair of Proposition `\label{propos}`**: for any $C^2$ curve $\gamma_1$ and $C^2$
non-null ruling field $w$ on an open set $I$ with $\langle w, w \rangle_L = 1$ and
$\langle w'(s), w'(s) \rangle_L = \delta \in \{1, -1\}$, the striction curve
$\gamma_{\mathrm{str}}(s) = \gamma_1(s) - \delta \langle \gamma_1'(s), w'(s) \rangle_L w(s)$
always satisfies $\langle \gamma_{\mathrm{str}}'(s), w'(s) \rangle_L = 0$, and it additionally
satisfies $\langle \gamma_{\mathrm{str}}'(s), w(s) \rangle_L = 0$ if and only if
$\frac{d}{ds}\langle \gamma_1'(s), w'(s) \rangle_L =
\delta \langle \gamma_1'(s), w(s) \rangle_L$. -/
theorem lorentz_striction_reparam {γ₁ w : ℝ → 𝕃³} {I : Set ℝ} {δ s : ℝ}
    (hI : IsOpen I) (hs : s ∈ I) (hγ₁ : ContDiffOn ℝ 2 γ₁ I) (hw : ContDiffOn ℝ 2 w I)
    (hδ : δ = 1 ∨ δ = -1) (hww : ∀ r ∈ I, lorentzInner (w r) (w r) = 1)
    (hdw_sq : lorentzInner (deriv w s) (deriv w s) = δ) :
    let γ_str : ℝ → 𝕃³ := fun r ↦ γ₁ r - (δ * lorentzInner (deriv γ₁ r) (deriv w r)) • w r
    lorentzInner (deriv γ_str s) (deriv w s) = 0 ∧
      (lorentzInner (deriv γ_str s) (w s) = 0 ↔
        deriv (fun r ↦ lorentzInner (deriv γ₁ r) (deriv w r)) s =
          δ * lorentzInner (deriv γ₁ s) (w s)) := by
  dsimp only
  let lam : ℝ → ℝ := fun r ↦ lorentzInner (deriv γ₁ r) (deriv w r)
  let γ_str : ℝ → 𝕃³ := fun r ↦ γ₁ r - (δ * lam r) • w r
  have hγ₁_cd : ContDiffAt ℝ 2 γ₁ s := hγ₁.contDiffAt (hI.mem_nhds hs)
  have hw_cd : ContDiffAt ℝ 2 w s := hw.contDiffAt (hI.mem_nhds hs)
  have hdγ₁_diff : DifferentiableAt ℝ (deriv γ₁) s :=
    differentiableAt_deriv_of_contDiffAt_two hγ₁_cd
  have hdw_diff : DifferentiableAt ℝ (deriv w) s := differentiableAt_deriv_of_contDiffAt_two hw_cd
  have hγ₁_diff : DifferentiableAt ℝ γ₁ s := hγ₁_cd.differentiableAt (by norm_num)
  have hw_diff : DifferentiableAt ℝ w s := hw_cd.differentiableAt (by norm_num)
  have hlam_has : HasDerivAt lam
      (lorentzInner (deriv (deriv γ₁) s) (deriv w s) +
        lorentzInner (deriv γ₁ s) (deriv (deriv w) s)) s :=
    hasDerivAt_lorentzInner hdγ₁_diff.hasDerivAt hdw_diff.hasDerivAt
  have hd_w_orth : lorentzInner (deriv w s) (w s) = 0 := by
    have hev : (fun r ↦ lorentzInner (w r) (w r)) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (hI.mem_nhds hs) hww
    have hd := (hasDerivAt_lorentzInner hw_diff.hasDerivAt hw_diff.hasDerivAt).unique
      ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev)
    rw [lorentzInner_comm (w s) (deriv w s)] at hd
    linarith
  have hd_str : deriv γ_str s =
      deriv γ₁ s - (δ * deriv lam s) • w s - (δ * lam s) • deriv w s := by
    have hmul := hlam_has.differentiableAt.hasDerivAt.const_mul δ
    have h1 := hγ₁_diff.hasDerivAt.sub (hmul.smul hw_diff.hasDerivAt)
    change deriv (γ₁ - (fun r ↦ δ * lam r) • w) s = _
    rw [h1.deriv, hlam_has.deriv]; module
  refine ⟨?_, ?_⟩
  · rw [hd_str, lorentzInner_sub_left, lorentzInner_sub_left, lorentzInner_smul_left,
      lorentzInner_smul_left, lorentzInner_comm (w s) (deriv w s), hd_w_orth, hdw_sq]
    change lam s - δ * deriv lam s * 0 - δ * lam s * δ = 0
    rcases hδ with rfl | rfl <;> linarith
  · rw [hd_str, lorentzInner_sub_left, lorentzInner_sub_left, lorentzInner_smul_left,
      lorentzInner_smul_left, hww s hs, hd_w_orth, mul_one, mul_zero, sub_zero]
    change lorentzInner (deriv γ₁ s) (w s) - δ * deriv lam s = 0 ↔
      deriv lam s = δ * lorentzInner (deriv γ₁ s) (w s)
    rcases hδ with rfl | rfl
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith

end StrictionReparam

/-! ### 2. Non-Null Frame Equations and Repaired Theorem `\label{L-1}` -/

section NonNullFrame

/-- Lorentzian striction-frame invariant
$P(s) = (\gamma'(s), w(s), w'(s)) = \langle w(s) \times_L w'(s), \gamma'(s) \rangle_L$. -/
@[expose] def lorentzP (γ w : ℝ → 𝕃³) (s : ℝ) : ℝ :=
  det3 (deriv γ s) (w s) (deriv w s)

/-- Definitional unfolding of `lorentzP`. -/
theorem lorentzP_def (γ w : ℝ → 𝕃³) (s : ℝ) :
    lorentzP γ w s = det3 (deriv γ s) (w s) (deriv w s) := rfl

@[simp, grind =]
theorem lorentzP_apply (γ w : ℝ → 𝕃³) (s : ℝ) :
    lorentzP γ w s = lorentzInner (lorentzCross (w s) (deriv w s)) (deriv γ s) := by
  rw [lorentzP_def, det3_cyclic, lorentzInner_lorentzCross_eq_det3]

/-- Lorentzian ruling-curvature invariant $Q(s) = (w(s), w'(s), w''(s))$. -/
@[expose] def lorentzQ (w : ℝ → 𝕃³) (s : ℝ) : ℝ :=
  det3 (w s) (deriv w s) (deriv (deriv w) s)

/-- Definitional unfolding of `lorentzQ`. -/
theorem lorentzQ_def (w : ℝ → 𝕃³) (s : ℝ) :
    lorentzQ w s = det3 (w s) (deriv w s) (deriv (deriv w) s) := rfl

@[simp, grind =]
theorem lorentzQ_apply (w : ℝ → 𝕃³) (s : ℝ) :
    lorentzQ w s = lorentzInner (lorentzCross (w s) (deriv w s)) (deriv (deriv w) s) := by
  rw [lorentzQ_def, lorentzInner_lorentzCross_eq_det3]

/-- **Orthogonal basis expansion in $\mathbb{L}^3$**: if $\langle w, w \rangle_L = 1$,
$\langle w, w' \rangle_L = 0$, and $\langle w', w' \rangle_L = \delta$ with $\delta^2 = 1$,
then $\{w, w', w \times_L w'\}$ is a Lorentzian orthogonal basis satisfying
$u = \langle u, w \rangle_L w + \delta \langle u, w' \rangle_L w' -
\delta \langle u, w \times_L w' \rangle_L (w \times_L w')$. -/
theorem lorentz_nonNull_basis_expansion {w₀ w₁ u : 𝕃³} {δ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (h00 : lorentzInner w₀ w₀ = 1) (h01 : lorentzInner w₀ w₁ = 0)
    (h11 : lorentzInner w₁ w₁ = δ) :
    u = lorentzInner u w₀ • w₀ + (δ * lorentzInner u w₁) • w₁ -
      (δ * lorentzInner u (lorentzCross w₀ w₁)) • lorentzCross w₀ w₁ := by
  let b := lorentzCross w₀ w₁
  let r : 𝕃³ := u - (lorentzInner u w₀ • w₀ + (δ * lorentzInner u w₁) • w₁ -
    (δ * lorentzInner u b) • b)
  have hb0 : lorentzInner b w₀ = 0 := lorentzInner_lorentzCross_left w₀ w₁
  have hb1 : lorentzInner b w₁ = 0 := lorentzInner_lorentzCross_right w₀ w₁
  have hbb : lorentzInner b b = -δ := by
    rw [lorentzInner_lorentzCross_self, h00, h11, h01]; ring
  have hdet : det3 w₀ w₁ b ≠ 0 := by
    rw [← lorentzInner_lorentzCross_eq_det3]
    change lorentzInner b b ≠ 0
    rw [hbb]; rcases hδ with rfl | rfl <;> norm_num
  have hr0 : lorentzInner w₀ r = 0 := by
    rw [lorentzInner_comm w₀ r]
    simp only [r, lorentzInner_sub_left, lorentzInner_add_left, lorentzInner_smul_left,
      h00, lorentzInner_comm w₁ w₀, h01, hb0]
    ring
  have hr1 : lorentzInner w₁ r = 0 := by
    rw [lorentzInner_comm w₁ r]
    simp only [r, lorentzInner_sub_left, lorentzInner_add_left, lorentzInner_smul_left,
      h01, h11, hb1]
    rcases hδ with rfl | rfl <;> ring
  have hrb : lorentzInner b r = 0 := by
    rw [lorentzInner_comm b r]
    simp only [r, lorentzInner_sub_left, lorentzInner_add_left, lorentzInner_smul_left,
      lorentzInner_comm w₀ b, lorentzInner_comm w₁ b, hb0, hb1, hbb]
    rcases hδ with rfl | rfl <;> ring
  exact sub_eq_zero.mp (eq_zero_of_lorentzInner_eq_zero_of_det3_ne_zero hdet hr0 hr1 hrb)

/-- **Non-null frame derivative equations** (`main.tex` lines 338–343, without assuming
$p_0 := \langle \gamma', w \rangle_L = 0$): when $\langle w, w \rangle_L = 1$,
$\langle w', w' \rangle_L = \delta \in \{1, -1\}$, and $\langle \gamma', w' \rangle_L = 0$ on open
$I$, we have $\gamma' = p_0 w - \delta P (w \times_L w')$, $w'' = -\delta(w + Q w \times_L w')$,
and $(w \times_L w')' = -\delta Q w'$. -/
theorem lorentz_nonNull_frame_derivs {γ w : ℝ → 𝕃³} {I : Set ℝ} {δ s : ℝ}
    (hI : IsOpen I) (hs : s ∈ I) (hw : ContDiffOn ℝ 2 w I)
    (hδ : δ = 1 ∨ δ = -1) (hww : ∀ r ∈ I, lorentzInner (w r) (w r) = 1)
    (hdw_sq : ∀ r ∈ I, lorentzInner (deriv w r) (deriv w r) = δ)
    (hstr : lorentzInner (deriv γ s) (deriv w s) = 0) :
    let p₀ := lorentzInner (deriv γ s) (w s)
    let P := lorentzP γ w s
    let Q := lorentzQ w s
    deriv γ s = p₀ • w s - (δ * P) • lorentzCross (w s) (deriv w s) ∧
      deriv (deriv w) s = -δ • (w s + Q • lorentzCross (w s) (deriv w s)) ∧
      deriv (fun r ↦ lorentzCross (w r) (deriv w r)) s = -(δ * Q) • deriv w s := by
  dsimp only
  have hww_ev : (fun r ↦ lorentzInner (w r) (w r)) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
    Filter.eventuallyEq_of_mem (hI.mem_nhds hs) hww
  have hdw_ev : (fun r ↦ lorentzInner (deriv w r) (deriv w r)) =ᶠ[𝓝 s] fun _ ↦ δ :=
    Filter.eventuallyEq_of_mem (hI.mem_nhds hs) hdw_sq
  have hw_cd : ContDiffAt ℝ 2 w s := hw.contDiffAt (hI.mem_nhds hs)
  have hw_diff : DifferentiableAt ℝ w s := hw_cd.differentiableAt (by norm_num)
  have hdw_diff : DifferentiableAt ℝ (deriv w) s := differentiableAt_deriv_of_contDiffAt_two hw_cd
  have h01 : lorentzInner (w s) (deriv w s) = 0 := by
    have hd := (hasDerivAt_lorentzInner hw_diff.hasDerivAt hw_diff.hasDerivAt).unique
      ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hww_ev)
    rw [lorentzInner_comm (deriv w s) (w s)] at hd; linarith
  have h12 : lorentzInner (deriv (deriv w) s) (deriv w s) = 0 := by
    have hd := (hasDerivAt_lorentzInner hdw_diff.hasDerivAt hdw_diff.hasDerivAt).unique
      ((hasDerivAt_const s δ).congr_of_eventuallyEq hdw_ev)
    rw [lorentzInner_comm (deriv w s) (deriv (deriv w) s)] at hd; linarith
  have h02 : lorentzInner (deriv (deriv w) s) (w s) = -δ := by
    have hev01 : (fun r ↦ lorentzInner (w r) (deriv w r)) =ᶠ[𝓝 s] 0 := by
      filter_upwards [hI.mem_nhds hs] with r hr
      have hw_r : DifferentiableAt ℝ w r :=
        (hw.contDiffAt (hI.mem_nhds hr)).differentiableAt (by norm_num)
      have hev_r : (fun t ↦ lorentzInner (w t) (w t)) =ᶠ[𝓝 r] fun _ ↦ (1 : ℝ) :=
        Filter.eventuallyEq_of_mem (hI.mem_nhds hr) hww
      have hdr := (hasDerivAt_lorentzInner hw_r.hasDerivAt hw_r.hasDerivAt).unique
        ((hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq hev_r)
      rw [lorentzInner_comm (deriv w r) (w r)] at hdr
      change lorentzInner (w r) (deriv w r) = 0
      linarith
    have hd := (hasDerivAt_lorentzInner hw_diff.hasDerivAt hdw_diff.hasDerivAt).unique
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev01)
    rw [hdw_sq s hs, lorentzInner_comm (w s) (deriv (deriv w) s)] at hd
    linarith
  have hγ_exp : deriv γ s = lorentzInner (deriv γ s) (w s) • w s -
      (δ * lorentzP γ w s) • lorentzCross (w s) (deriv w s) := by
    have he := lorentz_nonNull_basis_expansion (u := deriv γ s) hδ (hww s hs) h01 (hdw_sq s hs)
    rw [hstr, mul_zero, zero_smul, add_zero,
      lorentzInner_comm (deriv γ s) (lorentzCross (w s) (deriv w s)),
      ← lorentzP_apply] at he
    exact he
  have hw2_exp : deriv (deriv w) s =
      -δ • (w s + lorentzQ w s • lorentzCross (w s) (deriv w s)) := by
    have he := lorentz_nonNull_basis_expansion (u := deriv (deriv w) s)
      hδ (hww s hs) h01 (hdw_sq s hs)
    rw [h02, h12, mul_zero, zero_smul, add_zero,
      lorentzInner_comm (deriv (deriv w) s) (lorentzCross (w s) (deriv w s)),
      ← lorentzQ_apply] at he
    rw [he]; ext k; simp; ring
  have hcross_d : deriv (fun r ↦ lorentzCross (w r) (deriv w r)) s =
      -(δ * lorentzQ w s) • deriv w s := by
    have hc := hasDerivAt_lorentzCross hw_diff.hasDerivAt hdw_diff.hasDerivAt
    rw [hc.deriv, lorentzCross_self, zero_add, hw2_exp, lorentzCross_smul_right,
      lorentzCross_add_right, lorentzCross_self, zero_add, lorentzCross_smul_right,
      lorentzCross_lorentzCross_right, hww s hs, h01, zero_smul, sub_zero, one_smul]
    ext k; simp; ring
  exact ⟨hγ_exp, hw2_exp, hcross_d⟩

/-- **Metric, normal, second determinant, and Eq. (3) cubic polynomial** (`main.tex` lines
346–361, generalized to $p_0 = \langle \gamma', w \rangle_L$): for $X(s, t) = \gamma(s) + t w(s)$,
$E = p_0^2 - \delta(P^2 - t^2)$, $F = p_0$, $G = 1$, $E G - F^2 = -\delta(P^2 - t^2)$, and
$(X_s, X_t, X_{ss}) = P p_0 + P^2 Q - P' t - Q t^2$, so Eq. (3) becomes
$A_0 + A_1 t + A_2 t^2 + A_3 t^3 = 0$ with exact $p_0$-dependent coefficients $A_k$. -/
theorem lorentz_nonNull_poly_eq {γ w : ℝ → 𝕃³} {I J : Set ℝ} {δ α₃ : ℝ} {v : 𝕃³}
    (hI : IsOpen I) (hδ : δ = 1 ∨ δ = -1) (hγ : ContDiffOn ℝ 2 γ I) (hw : ContDiffOn ℝ 3 w I)
    (hww : ∀ r ∈ I, lorentzInner (w r) (w r) = 1)
    (hdw_sq : ∀ r ∈ I, lorentzInner (deriv w r) (deriv w r) = δ)
    (hstr : ∀ r ∈ I, lorentzInner (deriv γ r) (deriv w r) = 0)
    (hhalf : ∀ p : Fin 2 → ℝ, p 0 ∈ I → p 1 ∈ J →
      lorentzRuledSurface γ w p ∈ lorentzHalfSpace v)
    (haux : SatisfiesLorentzAuxEqOn (-1) α₃ v (lorentzRuledSurface γ w)
      {p | p 0 ∈ I ∧ p 1 ∈ J}) :
    ∀ s ∈ I, ∀ t ∈ J,
      let p₀ := lorentzInner (deriv γ s) (w s)
      let P := lorentzP γ w s
      let P' := deriv (lorentzP γ w) s
      let Q := lorentzQ w s
      let y := lorentzInner (w s) v
      let z := lorentzInner (γ s) v
      let z' := lorentzInner (deriv w s) v
      let D := det3 (w s) (deriv w s) v
      let A₀ := P ^ 2 * Q * z - α₃ * P ^ 3 * z' - P * p₀ * z
      let A₁ := -(P' * z) + P ^ 2 * Q * y + α₃ * δ * P ^ 2 * D - P * p₀ * y
      let A₂ := -(Q * z) - P' * y + α₃ * P * z'
      let A₃ := -(Q * y) - α₃ * δ * D
      A₀ + A₁ * t + A₂ * t ^ 2 + A₃ * t ^ 3 = 0 := by
  intro s hs t ht
  dsimp only
  have hγ2 : ContDiffAt ℝ 2 γ s := hγ.contDiffAt (hI.mem_nhds hs)
  have hw3 : ContDiffAt ℝ 3 w s := hw.contDiffAt (hI.mem_nhds hs)
  have hw2 : ContDiffAt ℝ 2 w s := hw3.of_le (by norm_num)
  have hγ_d : DifferentiableAt ℝ γ s := hγ2.differentiableAt (by norm_num)
  have hw_d : DifferentiableAt ℝ w s := hw2.differentiableAt (by norm_num)
  have hdγ_d : DifferentiableAt ℝ (deriv γ) s := differentiableAt_deriv_of_contDiffAt_two hγ2
  have hdw_d : DifferentiableAt ℝ (deriv w) s := differentiableAt_deriv_of_contDiffAt_two hw2
  have hfr := lorentz_nonNull_frame_derivs hI hs (hw.of_le (by norm_num)) hδ hww hdw_sq
    (hstr s hs)
  rcases hfr with ⟨hγ_exp, hw2_exp, hcross_d⟩
  set P := lorentzP γ w s
  set Q := lorentzQ w s
  set p₀ := lorentzInner (deriv γ s) (w s)
  set c := lorentzCross (w s) (deriv w s)
  have h01 : lorentzInner (w s) (deriv w s) = 0 := by
    have hev : (fun r ↦ lorentzInner (w r) (w r)) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (hI.mem_nhds hs) hww
    have hd := (hasDerivAt_lorentzInner hw_d.hasDerivAt hw_d.hasDerivAt).unique
      ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev)
    rw [lorentzInner_comm (deriv w s) (w s)] at hd; linarith
  have hc0 : lorentzInner c (w s) = 0 := lorentzInner_lorentzCross_left (w s) (deriv w s)
  have hc1 : lorentzInner c (deriv w s) = 0 := lorentzInner_lorentzCross_right (w s) (deriv w s)
  have hcc : lorentzInner c c = -δ := by
    rw [show c = lorentzCross (w s) (deriv w s) from rfl, lorentzInner_lorentzCross_self,
      hww s hs, hdw_sq s hs, h01]; ring
  have hδ_sq : δ ^ 2 = 1 := by rcases hδ with rfl | rfl <;> norm_num
  have hγ''_P : lorentzInner c (deriv (deriv γ) s) = deriv (lorentzP γ w) s := by
    have hcd : HasDerivAt (fun r ↦ lorentzCross (w r) (deriv w r)) (-(δ * Q) • deriv w s) s := by
      have h0 := hasDerivAt_lorentzCross hw_d.hasDerivAt hdw_d.hasDerivAt
      rwa [← h0.deriv, hcross_d] at h0
    have hP_has := hasDerivAt_lorentzInner hcd hdγ_d.hasDerivAt
    have hP_ev : (fun r ↦ lorentzInner (lorentzCross (w r) (deriv w r)) (deriv γ r)) =
        lorentzP γ w := funext fun r ↦ (lorentzP_apply γ w r).symm
    rw [hP_ev, lorentzInner_smul_left, lorentzInner_comm (deriv w s) (deriv γ s),
      hstr s hs, mul_zero, zero_add] at hP_has
    exact hP_has.deriv.symm
  have hγ''_w : lorentzInner (deriv (deriv γ) s) (deriv w s) = δ * p₀ + δ * P * Q := by
    have hev : (fun r ↦ lorentzInner (deriv γ r) (deriv w r)) =ᶠ[𝓝 s] 0 :=
      Filter.eventuallyEq_of_mem (hI.mem_nhds hs) hstr
    have hd := (hasDerivAt_lorentzInner hdγ_d.hasDerivAt hdw_d.hasDerivAt).unique
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev)
    rw [hw2_exp, hγ_exp] at hd
    simp only [lorentzInner_sub_left, lorentzInner_add_right, lorentzInner_smul_left,
      lorentzInner_smul_right, hww s hs, lorentzInner_comm (w s) c, hc0, hcc, mul_zero,
      sub_zero, zero_sub, mul_one] at hd
    have hd' : lorentzInner (deriv (deriv γ) s) (deriv w s) - δ * p₀ - δ * P * Q * δ ^ 2 = 0 := by
      linear_combination hd
    linear_combination hd' + (δ * P * Q) * hδ_sq
  have hX := haux ![s, t] ⟨hs, ht⟩
  have hXv_pos : 0 < lorentzInner (lorentzRuledSurface γ w ![s, t]) v :=
    (mem_lorentzHalfSpace_iff v _).mp (hhalf ![s, t] hs ht)
  have hXv_eq : lorentzInner (lorentzRuledSurface γ w ![s, t]) v =
      lorentzInner (γ s) v + t * lorentzInner (w s) v := by
    rw [lorentzRuledSurface_apply, lorentzInner_add_left, lorentzInner_smul_left]
  have hp0 : (![s, t] : Fin 2 → ℝ) 0 = s := rfl
  have hp1 : (![s, t] : Fin 2 → ℝ) 1 = t := rfl
  have hXs : PseudoEuclidean.coordPartial 0 (lorentzRuledSurface γ w) ![s, t] =
      p₀ • w s + t • deriv w s - (δ * P) • c := by
    rw [coordPartial_lorentzRuledSurface (hp0 ▸ hγ_d) (hp0 ▸ hw_d) 0]
    simp only [hp0, hp1, ↓reduceIte, hγ_exp]
    module
  have hXt : PseudoEuclidean.coordPartial 1 (lorentzRuledSurface γ w) ![s, t] = w s := by
    rw [coordPartial_lorentzRuledSurface (hp0 ▸ hγ_d) (hp0 ▸ hw_d) 1, hp0]; rfl
  have hXss : PseudoEuclidean.secondPartial 0 0 (lorentzRuledSurface γ w) ![s, t] =
      deriv (deriv γ) s + t • deriv (deriv w) s := by
    rw [secondPartial_lorentzRuledSurface (hp0 ▸ hγ2) (hp0 ▸ hw2) 0 0, hp0, hp1]
  have hXst : PseudoEuclidean.secondPartial 0 1 (lorentzRuledSurface γ w) ![s, t] =
      deriv w s := by
    rw [secondPartial_lorentzRuledSurface (hp0 ▸ hγ2) (hp0 ▸ hw2) 0 1, hp0]
  have hXtt : PseudoEuclidean.secondPartial 1 1 (lorentzRuledSurface γ w) ![s, t] = 0 := by
    rw [secondPartial_lorentzRuledSurface (hp0 ▸ hγ2) (hp0 ▸ hw2) 1 1]
  have hG : lorentzG (lorentzRuledSurface γ w) ![s, t] = 1 := by
    rw [lorentzG_def, hXt, hww s hs]
  have hF : lorentzF (lorentzRuledSurface γ w) ![s, t] = p₀ := by
    rw [lorentzF_def, hXs, hXt, lorentzInner_sub_left, lorentzInner_add_left,
      lorentzInner_smul_left, lorentzInner_smul_left, lorentzInner_smul_left, hww s hs,
      lorentzInner_comm (deriv w s) (w s), h01, hc0]
    ring
  have hE : lorentzE (lorentzRuledSurface γ w) ![s, t] = p₀ ^ 2 - δ * (P ^ 2 - t ^ 2) := by
    rw [lorentzE_def, hXs]
    simp only [lorentzInner_sub_left, lorentzInner_sub_right, lorentzInner_add_left,
      lorentzInner_add_right, lorentzInner_smul_left, lorentzInner_smul_right,
      hww s hs, h01, lorentzInner_comm (deriv w s) (w s), hdw_sq s hs,
      lorentzInner_comm (w s) c, hc0, lorentzInner_comm (deriv w s) c, hc1, hcc]
    have hE' : (p₀ * (p₀ * 1 + t * 0 - δ * P * 0) + t * (p₀ * 0 + t * δ - δ * P * 0) -
        δ * P * (p₀ * 0 + t * 0 - δ * P * -δ)) - (p₀ ^ 2 - δ * (P ^ 2 - t ^ 2)) =
        P ^ 2 * δ * (1 - δ ^ 2) := by ring
    linear_combination hE' - (P ^ 2 * δ) * hδ_sq
  have hdisc : lorentzMetricDisc (lorentzRuledSurface γ w) ![s, t] = -δ * (P ^ 2 - t ^ 2) := by
    rw [lorentzMetricDisc_def, hE, hF, hG]; ring
  have hcross_ww : lorentzCross (w s) (w s) = 0 := lorentzCross_self (w s)
  have hcross_w'w : lorentzCross (deriv w s) (w s) = -c := by rw [lorentzCross_antisymm]
  have hcross_cw : lorentzCross c (w s) = -deriv w s := by
    rw [show c = lorentzCross (w s) (deriv w s) from rfl, lorentzCross_lorentzCross_left,
      lorentzInner_comm (deriv w s) (w s), h01, hww s hs, zero_smul, one_smul, zero_sub]
  have hXnc : lorentzCross (PseudoEuclidean.coordPartial 0 (lorentzRuledSurface γ w) ![s, t])
      (PseudoEuclidean.coordPartial 1 (lorentzRuledSurface γ w) ![s, t]) =
      (δ * P) • deriv w s - t • c := by
    rw [hXs, hXt, sub_eq_add_neg, lorentzCross_add_left, lorentzCross_add_left,
      lorentzCross_smul_left, lorentzCross_smul_left, lorentzCross_neg_left,
      lorentzCross_smul_left, hcross_ww, hcross_w'w, hcross_cw]
    ext k; simp; ring
  have hdet_Xss :
      det3 (PseudoEuclidean.coordPartial 0 (lorentzRuledSurface γ w) ![s, t])
        (PseudoEuclidean.coordPartial 1 (lorentzRuledSurface γ w) ![s, t])
        (PseudoEuclidean.secondPartial 0 0 (lorentzRuledSurface γ w) ![s, t]) =
        P * p₀ + P ^ 2 * Q - deriv (lorentzP γ w) s * t - Q * t ^ 2 := by
    rw [← lorentzInner_lorentzCross_eq_det3, hXnc, hXss, lorentzInner_sub_left,
      lorentzInner_add_right, lorentzInner_add_right, lorentzInner_smul_left,
      lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_smul_right,
      lorentzInner_comm (deriv w s) (deriv (deriv γ) s), hγ''_w,
      lorentzInner_smul_left, hγ''_P, hw2_exp, lorentzInner_smul_right, lorentzInner_add_right,
      lorentzInner_comm (deriv w s) (w s), h01, lorentzInner_smul_right,
      lorentzInner_comm (deriv w s) c, hc1, lorentzInner_smul_right, lorentzInner_add_right,
      lorentzInner_smul_left, lorentzInner_smul_left, hc0, lorentzInner_smul_right, hcc]
    have hdet' : δ * P * (δ * p₀ + δ * P * Q) + δ * P * (t * (-δ * (0 + Q * 0))) -
        (t * deriv (lorentzP γ w) s + t * (-δ * (t * 0 + t * (Q * -δ)))) -
        (P * p₀ + P ^ 2 * Q - deriv (lorentzP γ w) s * t - Q * t ^ 2) =
        (P * p₀ + P ^ 2 * Q - Q * t ^ 2) * (δ ^ 2 - 1) := by ring
    linear_combination hdet' + (P * p₀ + P ^ 2 * Q - Q * t ^ 2) * hδ_sq
  have hdet_Xst :
      det3 (PseudoEuclidean.coordPartial 0 (lorentzRuledSurface γ w) ![s, t])
        (PseudoEuclidean.coordPartial 1 (lorentzRuledSurface γ w) ![s, t])
        (PseudoEuclidean.secondPartial 0 1 (lorentzRuledSurface γ w) ![s, t]) = P := by
    rw [← lorentzInner_lorentzCross_eq_det3, hXnc, hXst, lorentzInner_sub_left,
      lorentzInner_smul_left, lorentzInner_smul_left, hdw_sq s hs, hc1]
    linear_combination P * hδ_sq
  have hdet_v :
      det3 (PseudoEuclidean.coordPartial 0 (lorentzRuledSurface γ w) ![s, t])
        (PseudoEuclidean.coordPartial 1 (lorentzRuledSurface γ w) ![s, t]) v =
        δ * P * lorentzInner (deriv w s) v - t * det3 (w s) (deriv w s) v := by
    rw [← lorentzInner_lorentzCross_eq_det3, hXnc, lorentzInner_sub_left, lorentzInner_smul_left,
      lorentzInner_smul_left, show c = lorentzCross (w s) (deriv w s) from rfl,
      lorentzInner_lorentzCross_eq_det3, mul_assoc]
  rw [hG, hF, hdisc, hXtt, det3_zero_right, mul_zero, add_zero, hdet_Xss, hdet_Xst, hdet_v] at hX
  have hmul := congrArg (fun x ↦ lorentzInner (lorentzRuledSurface γ w ![s, t]) v * x) hX
  have hne : lorentzInner (lorentzRuledSurface γ w ![s, t]) v ≠ 0 := hXv_pos.ne'
  have hrhs : lorentzInner (lorentzRuledSurface γ w ![s, t]) v *
      (-1 * α₃ * (-δ * (P ^ 2 - t ^ 2) / lorentzInner (lorentzRuledSurface γ w ![s, t]) v) *
        (δ * P * lorentzInner (deriv w s) v - t * det3 (w s) (deriv w s) v)) =
      α₃ * δ * (P ^ 2 - t ^ 2) *
        (δ * P * lorentzInner (deriv w s) v - t * det3 (w s) (deriv w s) v) := by
    field_simp [hne]
  rw [hrhs, hXv_eq] at hmul
  have halg :
      (P ^ 2 * Q * lorentzInner (γ s) v - α₃ * P ^ 3 * lorentzInner (deriv w s) v -
          P * p₀ * lorentzInner (γ s) v) +
        (-(deriv (lorentzP γ w) s * lorentzInner (γ s) v) +
          P ^ 2 * Q * lorentzInner (w s) v + α₃ * δ * P ^ 2 * det3 (w s) (deriv w s) v -
          P * p₀ * lorentzInner (w s) v) * t +
        (-(Q * lorentzInner (γ s) v) - deriv (lorentzP γ w) s * lorentzInner (w s) v +
          α₃ * P * lorentzInner (deriv w s) v) * t ^ 2 +
        (-(Q * lorentzInner (w s) v) - α₃ * δ * det3 (w s) (deriv w s) v) * t ^ 3 =
      (lorentzInner (γ s) v + t * lorentzInner (w s) v) *
        (1 * (P * p₀ + P ^ 2 * Q - deriv (lorentzP γ w) s * t - Q * t ^ 2) - 2 * p₀ * P +
          lorentzE (lorentzRuledSurface γ w) ![s, t] * 0) -
        α₃ * δ * (P ^ 2 - t ^ 2) *
          (δ * P * lorentzInner (deriv w s) v - t * det3 (w s) (deriv w s) v) +
        α₃ * (δ ^ 2 - 1) * P * (P ^ 2 - t ^ 2) * lorentzInner (deriv w s) v := by
    ring
  rw [halg]
  simp only [mul_zero, add_zero] at hmul ⊢
  rw [hmul, sub_self, zero_add]
  linear_combination (α₃ * P * (P ^ 2 - t ^ 2) * lorentzInner (deriv w s) v) * hδ_sq

end NonNullFrame

end Papers.arxiv_2308_05499

end
