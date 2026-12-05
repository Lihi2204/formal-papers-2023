module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Calogero-like model
   without rearrangement symmetry", arXiv:2312.13667 (v1), https://arxiv.org/abs/2312.13667,
   DOI: https://doi.org/10.3390/sym16010027. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13667.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Three-Body Jacobi Coordinates, Reduced Potential, and Weyl Wedges (`Section 3.1`)

Formalization of Section 3.1 and Figures 3–4 of M. Znojil, *Calogero-like model without
rearrangement symmetry* (`arXiv:2312.13667v1`), covering:

1. `Papers.arxiv_2312_13667.jacobiThree` and `invJacobiThree`: orthogonal Jacobi coordinate
   transformation `(x_0, x_1, x_2) ↦ (R, X, Y)` (`Eq. (13)`), orthogonality, and exact reduction
   of the 3-body Calogero potential and Laplacian (`Eq. (14)`).
2. `Papers.arxiv_2312_13667.literalPrintedReducedPotential` and
   `literal_eq14_mismatch_counterexample`: counterexample recording the missing factor `4` on the
   two oblique barriers `(√3 Y ± X)^{-2}` in the literal printed `Eq. (14)`.
3. `Papers.arxiv_2312_13667.wedge123`–`wedge132` and `mem_openWeylChamber_perm123_iff`–
   `polar_sector_five_mem_wedge312`: equivalence between the six open Weyl chambers `W_a ⊂ ℝ^3`,
   the six wedge sectors in `(X, Y)` (`Figure 3`), and the six polar-angle
   sectors `φ ∈ (m π / 3, (m + 1) π / 3)` (`Figure 4`).
-/

public section

namespace Papers.arxiv_2312_13667

open scoped BigOperators Topology
open Filter Set

/-! ### Private Algebraic and Calculus Helpers -/

private lemma sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma sq_sqrt_two : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma sq_sqrt_six : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
private lemma sqrt_three_ne_zero : Real.sqrt 3 ≠ 0 := by positivity
private lemma sqrt_two_ne_zero : Real.sqrt 2 ≠ 0 := by positivity
private lemma sqrt_six_ne_zero : Real.sqrt 6 ≠ 0 := by positivity

private lemma sqrt_six_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private lemma iteratedDeriv_two_eq {f f' : ℝ → ℝ} {x₀ f'' : ℝ}
    (hf : ∀ᶠ t in 𝓝 x₀, HasDerivAt f (f' t) t) (hf' : HasDerivAt f' f'' x₀) :
    iteratedDeriv 2 f x₀ = f'' := by
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  have hderiv : deriv f =ᶠ[𝓝 x₀] f' := hf.mono fun _ ht => ht.deriv
  rw [hderiv.deriv_eq, hf'.deriv]

private lemma differentiableAt_deriv_of_contDiffAt_two {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ 2 f x₀) : DifferentiableAt ℝ (deriv f) x₀ :=
  ((hf.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).differentiableAt one_ne_zero

/-! ### 1. `A = 3` Jacobi Coordinates, Reduced Potential (`Eq. (13)`–`(14)`), and Laplacian -/

/-- Three-body Jacobi coordinate map `(x_0, x_1, x_2) ↦ (R, X, Y)` (`Eq. (13)`). -/
@[expose] noncomputable def jacobiThree (x : Fin 3 → ℝ) : ℝ × ℝ × ℝ :=
  ((x 0 + x 1 + x 2) / Real.sqrt 3,
   (x 0 - x 1) / Real.sqrt 2,
   (x 0 + x 1 - 2 * x 2) / Real.sqrt 6)

/-- Inverse three-body Jacobi map `(R, X, Y) ↦ (x_0, x_1, x_2)`. -/
@[expose] noncomputable def invJacobiThree (R X Y : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => R / Real.sqrt 3 + X / Real.sqrt 2 + Y / Real.sqrt 6
  | ⟨1, _⟩ => R / Real.sqrt 3 - X / Real.sqrt 2 + Y / Real.sqrt 6
  | ⟨2, _⟩ => R / Real.sqrt 3 - 2 * Y / Real.sqrt 6

theorem jacobiThree_def (x : Fin 3 → ℝ) :
    jacobiThree x =
      ((x 0 + x 1 + x 2) / Real.sqrt 3,
       (x 0 - x 1) / Real.sqrt 2,
       (x 0 + x 1 - 2 * x 2) / Real.sqrt 6) :=
  rfl

@[simp]
theorem invJacobiThree_zero (R X Y : ℝ) :
    invJacobiThree R X Y 0 = R / Real.sqrt 3 + X / Real.sqrt 2 + Y / Real.sqrt 6 :=
  rfl

@[simp]
theorem invJacobiThree_one (R X Y : ℝ) :
    invJacobiThree R X Y 1 = R / Real.sqrt 3 - X / Real.sqrt 2 + Y / Real.sqrt 6 :=
  rfl

@[simp]
theorem invJacobiThree_two (R X Y : ℝ) :
    invJacobiThree R X Y 2 = R / Real.sqrt 3 - 2 * Y / Real.sqrt 6 :=
  rfl

@[simp]
theorem jacobiThree_invJacobiThree (R X Y : ℝ) :
    jacobiThree (invJacobiThree R X Y) = (R, X, Y) := by
  have h3 := sq_sqrt_three; have h2 := sq_sqrt_two; have h6 := sq_sqrt_six
  have hs3 := sqrt_three_ne_zero; have hs2 := sqrt_two_ne_zero; have hs6 := sqrt_six_ne_zero
  simp only [jacobiThree, invJacobiThree, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · field_simp; rw [h3]; ring
  · field_simp; rw [h2]; ring
  · field_simp; rw [h6]; ring

@[simp]
theorem invJacobiThree_jacobiThree (x : Fin 3 → ℝ) :
    invJacobiThree (jacobiThree x).1 (jacobiThree x).2.1 (jacobiThree x).2.2 = x := by
  have h3 := sq_sqrt_three; have h2 := sq_sqrt_two; have h6 := sq_sqrt_six
  have hs3 := sqrt_three_ne_zero; have hs2 := sqrt_two_ne_zero; have hs6 := sqrt_six_ne_zero
  ext i
  fin_cases i
  · simp only [jacobiThree, invJacobiThree]
    change ((x 0 + x 1 + x 2) / Real.sqrt 3) / Real.sqrt 3 +
        ((x 0 - x 1) / Real.sqrt 2) / Real.sqrt 2 +
        ((x 0 + x 1 - 2 * x 2) / Real.sqrt 6) / Real.sqrt 6 = x 0
    field_simp; rw [h3, h2, h6]; ring
  · simp only [jacobiThree, invJacobiThree]
    change ((x 0 + x 1 + x 2) / Real.sqrt 3) / Real.sqrt 3 -
        ((x 0 - x 1) / Real.sqrt 2) / Real.sqrt 2 +
        ((x 0 + x 1 - 2 * x 2) / Real.sqrt 6) / Real.sqrt 6 = x 1
    field_simp; rw [h3, h2, h6]; ring
  · simp only [jacobiThree, invJacobiThree]
    change ((x 0 + x 1 + x 2) / Real.sqrt 3) / Real.sqrt 3 -
        2 * ((x 0 + x 1 - 2 * x 2) / Real.sqrt 6) / Real.sqrt 6 = x 2
    field_simp; rw [h3, h6]; ring

theorem jacobiThree_norm_sq (x : Fin 3 → ℝ) :
    (jacobiThree x).1 ^ 2 + (jacobiThree x).2.1 ^ 2 + (jacobiThree x).2.2 ^ 2 =
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  have h3 := sq_sqrt_three; have h2 := sq_sqrt_two; have h6 := sq_sqrt_six
  simp only [jacobiThree, div_pow, h3, h2, h6]
  linarith [show 2 * (x 0 + x 1 + x 2) ^ 2 + 3 * (x 0 - x 1) ^ 2 + (x 0 + x 1 - 2 * x 2) ^ 2 =
      6 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) by ring]

theorem jacobiThree_pair_diff_sq (x : Fin 3 → ℝ) :
    (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 1 - x 2) ^ 2 =
      3 * ((jacobiThree x).2.1 ^ 2 + (jacobiThree x).2.2 ^ 2) := by
  have h2 := sq_sqrt_two; have h6 := sq_sqrt_six
  simp only [jacobiThree, div_pow, h2, h6]
  linarith [show 2 * ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 1 - x 2) ^ 2) =
      3 * (x 0 - x 1) ^ 2 + (x 0 + x 1 - 2 * x 2) ^ 2 by ring]

theorem jacobiThree_sub_zero_one (x : Fin 3 → ℝ) :
    x 0 - x 1 = Real.sqrt 2 * (jacobiThree x).2.1 := by
  have hs2 := sqrt_two_ne_zero; simp only [jacobiThree]; field_simp

theorem jacobiThree_sub_zero_two (x : Fin 3 → ℝ) :
    x 0 - x 2 = (Real.sqrt 3 * (jacobiThree x).2.2 + (jacobiThree x).2.1) / Real.sqrt 2 := by
  have h2 := sq_sqrt_two; have hs2 := sqrt_two_ne_zero; have hs3 := sqrt_three_ne_zero
  simp only [jacobiThree, sqrt_six_eq]; field_simp; linear_combination (x 0 - x 2) * h2

theorem jacobiThree_sub_one_two (x : Fin 3 → ℝ) :
    x 1 - x 2 = (Real.sqrt 3 * (jacobiThree x).2.2 - (jacobiThree x).2.1) / Real.sqrt 2 := by
  have h2 := sq_sqrt_two; have hs2 := sqrt_two_ne_zero; have hs3 := sqrt_three_ne_zero
  simp only [jacobiThree, sqrt_six_eq]; field_simp; linear_combination (x 1 - x 2) * h2

/-- Reduced center-of-mass-free 3-body Calogero potential on the `(X, Y)` plane (`Eq. (14)` with
the exact factor `4` on the two oblique barriers). -/
@[expose] noncomputable def reducedThreeBodyPotential (ω C X Y : ℝ) : ℝ :=
  (3 / 8 : ℝ) * ω ^ 2 * (X ^ 2 + Y ^ 2) + C / X ^ 2 +
    4 * C / (Real.sqrt 3 * Y - X) ^ 2 + 4 * C / (Real.sqrt 3 * Y + X) ^ 2

theorem reducedThreeBodyPotential_def (ω C X Y : ℝ) :
    reducedThreeBodyPotential ω C X Y =
      (3 / 8 : ℝ) * ω ^ 2 * (X ^ 2 + Y ^ 2) + C / X ^ 2 +
        4 * C / (Real.sqrt 3 * Y - X) ^ 2 + 4 * C / (Real.sqrt 3 * Y + X) ^ 2 :=
  rfl

/-- Literal printed expression in `Eq. (14)` of `Calogarar.tex` omitting the factor `4` on the
oblique denominators `(√3 Y ± X)^2`. -/
@[expose] noncomputable def literalPrintedReducedPotential (ω C X Y : ℝ) : ℝ :=
  (3 / 8 : ℝ) * ω ^ 2 * (X ^ 2 + Y ^ 2) + C / X ^ 2 +
    C / (Real.sqrt 3 * Y - X) ^ 2 + C / (Real.sqrt 3 * Y + X) ^ 2

theorem symmetricCalogeroPotential_three_eq_reduced (ω C : ℝ) (x : Fin 3 → ℝ) :
    symmetricCalogeroPotential ω C x =
      reducedThreeBodyPotential ω C (jacobiThree x).2.1 (jacobiThree x).2.2 := by
  have h2 := sq_sqrt_two
  have hexp : symmetricCalogeroPotential ω C x =
      (1 / 8 : ℝ) * ω ^ 2 * ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 1 - x 2) ^ 2) +
        2 * C / (x 0 - x 1) ^ 2 + 2 * C / (x 0 - x 2) ^ 2 + 2 * C / (x 1 - x 2) ^ 2 := by
    rw [symmetricCalogeroPotential_def]
    simp only [pairHarmonicTerm_def, pairInverseSqTerm_def, Fin.sum_univ_three]
    rw [show Finset.Ioi (0 : Fin 3) = {1, 2} by decide,
      show Finset.Ioi (1 : Fin 3) = {2} by decide,
      show Finset.Ioi (2 : Fin 3) = ∅ by decide]
    simp only [Finset.mem_singleton, Fin.reduceEq, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton, Finset.sum_empty]
    ring
  rw [hexp, jacobiThree_pair_diff_sq, jacobiThree_sub_zero_one, jacobiThree_sub_zero_two,
    jacobiThree_sub_one_two]
  simp only [reducedThreeBodyPotential, mul_pow, div_pow, h2, div_div_eq_mul_div]
  have h1 : 2 * C / (2 * (jacobiThree x).2.1 ^ 2) = C / (jacobiThree x).2.1 ^ 2 := by ring
  rw [h1]; ring

/-- Counterexample demonstrating that the literal printed formula in `Eq. (14)` (missing the factor
`4` on `(√3 Y ± X)^{-2}`) disagrees with `symmetricCalogeroPotential ω C x` at
`(R, X, Y) = (0, 1, 0)` and `C = 1` (`9 + 3/8 ω^2` vs `3 + 3/8 ω^2`). -/
theorem literal_eq14_mismatch_counterexample (ω : ℝ) :
    let x := invJacobiThree 0 1 0
    symmetricCalogeroPotential ω 1 x ≠ literalPrintedReducedPotential ω 1 1 0 := by
  intro x
  rw [symmetricCalogeroPotential_three_eq_reduced]
  have hJ := jacobiThree_invJacobiThree 0 1 0
  have hX : (jacobiThree x).2.1 = 1 := congrArg (fun p => p.2.1) hJ
  have hY : (jacobiThree x).2.2 = 0 := congrArg (fun p => p.2.2) hJ
  rw [hX, hY]
  simp only [reducedThreeBodyPotential, literalPrintedReducedPotential]
  intro h
  norm_num at h
  linarith

/-- Separation of the 3-body coordinate Laplacian into center-of-mass and `(X, Y)` Laplacians for
a product state `ψ x = Φ R * φ X Y` when `Φ''(R) = 0`. -/
theorem coordLaplacian_three_jacobi_sep {Φ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {x : Fin 3 → ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (jacobiThree x).1)
    (hΦ'' : iteratedDeriv 2 Φ (jacobiThree x).1 = 0)
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) ((jacobiThree x).2.1, (jacobiThree x).2.2)) :
    coordLaplacian (fun y => Φ (jacobiThree y).1 * φ (jacobiThree y).2.1 (jacobiThree y).2.2) x =
      Φ (jacobiThree x).1 *
        (iteratedDeriv 2 (fun t => φ t (jacobiThree x).2.2) (jacobiThree x).2.1 +
         iteratedDeriv 2 (fun t => φ (jacobiThree x).2.1 t) (jacobiThree x).2.2) := by
  set R₀ := (jacobiThree x).1; set X₀ := (jacobiThree x).2.1; set Y₀ := (jacobiThree x).2.2
  have hΦ_ev : ∀ᶠ r in 𝓝 R₀, ContDiffAt ℝ 2 Φ r := hΦ.eventually (by norm_num)
  have hφ_ev : ∀ᶠ p in 𝓝 (X₀, Y₀), ContDiffAt ℝ 2 (Function.uncurry φ) p :=
    hφ.eventually (by norm_num)
  let φ_X : ℝ × ℝ → ℝ := fun p => fderiv ℝ (Function.uncurry φ) p (1, 0)
  let φ_Y : ℝ × ℝ → ℝ := fun p => fderiv ℝ (Function.uncurry φ) p (0, 1)
  have hφ_X_cd : ContDiffAt ℝ 1 φ_X (X₀, Y₀) :=
    (hφ.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const
  have hφ_Y_cd : ContDiffAt ℝ 1 φ_Y (X₀, Y₀) :=
    (hφ.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const
  let φ_XX := fderiv ℝ φ_X (X₀, Y₀) (1, 0); let φ_XY := fderiv ℝ φ_X (X₀, Y₀) (0, 1)
  let φ_YX := fderiv ℝ φ_Y (X₀, Y₀) (1, 0); let φ_YY := fderiv ℝ φ_Y (X₀, Y₀) (0, 1)
  have hslice_X : iteratedDeriv 2 (fun t => φ t Y₀) X₀ = φ_XX := by
    have hev : ∀ᶠ t in 𝓝 X₀, ContDiffAt ℝ 2 (Function.uncurry φ) (t, Y₀) :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hφ_ev
    refine iteratedDeriv_two_eq (f' := fun t => φ_X (t, Y₀)) ?_ ?_
    · filter_upwards [hev] with t ht
      refine ((ht.differentiableAt (by decide)).hasFDerivAt.comp t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t Y₀))).hasDerivAt.congr_deriv ?_
      simp [φ_X]
    · refine ((hφ_X_cd.differentiableAt one_ne_zero).hasFDerivAt.comp X₀
        ((hasDerivAt_id X₀).prodMk (hasDerivAt_const X₀ Y₀))).hasDerivAt.congr_deriv ?_
      simp [φ_XX]
  have hslice_Y : iteratedDeriv 2 (fun t => φ X₀ t) Y₀ = φ_YY := by
    have hev : ∀ᶠ t in 𝓝 Y₀, ContDiffAt ℝ 2 (Function.uncurry φ) (X₀, t) :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hφ_ev
    refine iteratedDeriv_two_eq (f' := fun t => φ_Y (X₀, t)) ?_ ?_
    · filter_upwards [hev] with t ht
      refine ((ht.differentiableAt (by decide)).hasFDerivAt.comp t
        ((hasDerivAt_const t X₀).prodMk (hasDerivAt_id t))).hasDerivAt.congr_deriv ?_
      simp [φ_Y]
    · refine ((hφ_Y_cd.differentiableAt one_ne_zero).hasFDerivAt.comp Y₀
        ((hasDerivAt_const Y₀ X₀).prodMk (hasDerivAt_id Y₀))).hasDerivAt.congr_deriv ?_
      simp [φ_YY]
  have hΦ''_val : deriv (deriv Φ) R₀ = 0 := by rwa [iteratedDeriv_succ', iteratedDeriv_one] at hΦ''
  have hshift : ∀ (m : Fin 3) (a b c : ℝ),
      (∀ t : ℝ, jacobiThree (Function.update x m (x m + t)) =
        (R₀ + a * t, X₀ + b * t, Y₀ + c * t)) →
      iteratedDeriv 2 (fun t =>
        Φ (jacobiThree (Function.update x m t)).1 *
          φ (jacobiThree (Function.update x m t)).2.1 (jacobiThree (Function.update x m t)).2.2)
        (x m) =
        deriv (deriv Φ) R₀ * a ^ 2 * φ X₀ Y₀ +
        2 * deriv Φ R₀ * a * (b * φ_X (X₀, Y₀) + c * φ_Y (X₀, Y₀)) +
        Φ R₀ * (b ^ 2 * φ_XX + b * c * (φ_XY + φ_YX) + c ^ 2 * φ_YY) := by
    intro m a b c hjac
    let r : ℝ → ℝ := fun t => R₀ + a * t
    let q : ℝ → ℝ × ℝ := fun t => (X₀ + b * t, Y₀ + c * t)
    have hr0 : r 0 = R₀ := by simp [r]
    have hq0 : q 0 = (X₀, Y₀) := by simp [q]
    have hdr : ∀ t, HasDerivAt r a t := fun t => by
      have h : HasDerivAt (fun s => R₀ + a * s) (0 + a * 1) t :=
        (hasDerivAt_const t R₀).add ((hasDerivAt_id t).const_mul a)
      simpa [r] using h
    have hdq : ∀ t, HasDerivAt q (b, c) t := fun t =>
      (((hasDerivAt_const t X₀).add ((hasDerivAt_id t).const_mul b)).congr_deriv (by ring)).prodMk
        (((hasDerivAt_const t Y₀).add ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring))
    have hfirst : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => Φ (r s) * φ (q s).1 (q s).2)
        ((deriv Φ (r t) * a) * φ (q t).1 (q t).2 +
          Φ (r t) * (b * φ_X (q t) + c * φ_Y (q t))) t := by
      have hr_ev0 : ∀ᶠ y in 𝓝 (r 0), ContDiffAt ℝ 2 Φ y := by rwa [hr0]
      have hq_ev0 : ∀ᶠ p in 𝓝 (q 0), ContDiffAt ℝ 2 (Function.uncurry φ) p := by rwa [hq0]
      have hr_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 Φ (r t) :=
        (hdr 0).continuousAt.tendsto.eventually hr_ev0
      have hq_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (Function.uncurry φ) (q t) :=
        (hdq 0).continuousAt.tendsto.eventually hq_ev0
      filter_upwards [hr_ev, hq_ev] with t hrt hqt
      have h2f := (hqt.differentiableAt (by decide)).hasFDerivAt.comp t (hdq t)
      have h2 : HasDerivAt (fun s => φ (q s).1 (q s).2) (b * φ_X (q t) + c * φ_Y (q t)) t := by
        refine h2f.hasDerivAt.congr_deriv ?_
        have hbc : (b, c) = b • (1, 0) + c • (0, 1) := by ext <;> simp
        dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
        rw [hbc, one_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact ((hrt.differentiableAt (by decide)).hasDerivAt.comp t (hdr t)).mul h2
    have hdir : iteratedDeriv 2 (fun t => Φ (r t) * φ (q t).1 (q t).2) 0 =
        deriv (deriv Φ) R₀ * a ^ 2 * φ X₀ Y₀ +
        2 * deriv Φ R₀ * a * (b * φ_X (X₀, Y₀) + c * φ_Y (X₀, Y₀)) +
        Φ R₀ * (b ^ 2 * φ_XX + b * c * (φ_XY + φ_YX) + c ^ 2 * φ_YY) := by
      refine iteratedDeriv_two_eq hfirst ?_
      have hΦ1_at : HasDerivAt (deriv Φ) (deriv (deriv Φ) R₀) (r 0) :=
        hr0.symm ▸ (differentiableAt_deriv_of_contDiffAt_two hΦ).hasDerivAt
      have hdΦ1 := (hΦ1_at.comp (0 : ℝ) (hdr 0)).mul_const a
      have hΦ0_at : HasDerivAt Φ (deriv Φ R₀) (r 0) :=
        hr0.symm ▸ (hΦ.differentiableAt (by decide)).hasDerivAt
      have hdΦ0 := hΦ0_at.comp (0 : ℝ) (hdr 0)
      have hdφ0 :
          HasDerivAt (fun t => φ (q t).1 (q t).2) (b * φ_X (X₀, Y₀) + c * φ_Y (X₀, Y₀)) 0 := by
        have hφ0_at :
            HasFDerivAt (Function.uncurry φ) (fderiv ℝ (Function.uncurry φ) (X₀, Y₀)) (q 0) :=
          hq0.symm ▸ (hφ.differentiableAt (by decide)).hasFDerivAt
        refine (hφ0_at.comp (0 : ℝ) (hdq 0)).hasDerivAt.congr_deriv ?_
        have hbc : (b, c) = b • (1, 0) + c • (0, 1) := by ext <;> simp
        dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
        rw [hbc, one_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hdφX : HasDerivAt (fun t => φ_X (q t)) (b * φ_XX + c * φ_XY) 0 := by
        have hφX_at : HasFDerivAt φ_X (fderiv ℝ φ_X (X₀, Y₀)) (q 0) :=
          hq0.symm ▸ (hφ_X_cd.differentiableAt one_ne_zero).hasFDerivAt
        refine (hφX_at.comp (0 : ℝ) (hdq 0)).hasDerivAt.congr_deriv ?_
        have hbc : (b, c) = b • (1, 0) + c • (0, 1) := by ext <;> simp
        dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
        rw [hbc, one_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hdφY : HasDerivAt (fun t => φ_Y (q t)) (b * φ_YX + c * φ_YY) 0 := by
        have hφY_at : HasFDerivAt φ_Y (fderiv ℝ φ_Y (X₀, Y₀)) (q 0) :=
          hq0.symm ▸ (hφ_Y_cd.differentiableAt one_ne_zero).hasFDerivAt
        refine (hφY_at.comp (0 : ℝ) (hdq 0)).hasDerivAt.congr_deriv ?_
        have hbc : (b, c) = b • (1, 0) + c • (0, 1) := by ext <;> simp
        dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
        rw [hbc, one_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      refine ((hdΦ1.mul hdφ0).add
        (hdΦ0.mul ((hdφX.const_mul b).add (hdφY.const_mul c)))).congr_deriv ?_
      simp only [Function.comp_apply, Pi.add_apply, hr0, hq0]; ring
    let g : ℝ → ℝ := fun u =>
      Φ (jacobiThree (Function.update x m u)).1 *
        φ (jacobiThree (Function.update x m u)).2.1 (jacobiThree (Function.update x m u)).2.2
    have hcomp : iteratedDeriv 2 (fun t => g (x m + t)) 0 = iteratedDeriv 2 g (x m) := by
      simpa using congrFun (iteratedDeriv_comp_const_add 2 g (x m)) 0
    have hfun : (fun t => g (x m + t)) = fun t => Φ (r t) * φ (q t).1 (q t).2 := by
      ext t; simp [g, r, q, hjac t]
    rw [← hcomp, hfun]; exact hdir
  have hm0 := hshift 0 (1 / Real.sqrt 3) (1 / Real.sqrt 2) (1 / Real.sqrt 6) (fun t => by
    simp only [R₀, X₀, Y₀, jacobiThree, Function.update_self]
    ext <;> simp <;> ring)
  have hm1 := hshift 1 (1 / Real.sqrt 3) (-(1 / Real.sqrt 2)) (1 / Real.sqrt 6) (fun t => by
    simp only [R₀, X₀, Y₀, jacobiThree, Function.update_self]
    ext <;> simp <;> ring)
  have hm2 := hshift 2 (1 / Real.sqrt 3) 0 (-(2 / Real.sqrt 6)) (fun t => by
    simp only [R₀, X₀, Y₀, jacobiThree, Function.update_self]
    ext <;> simp <;> ring)
  have hsq2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, sq_sqrt_two]
  have hsq6 : (1 / Real.sqrt 6) ^ 2 = 1 / 6 := by rw [div_pow, one_pow, sq_sqrt_six]
  have hsq6' : (2 / Real.sqrt 6) ^ 2 = 4 / 6 := by rw [div_pow, sq_sqrt_six]; norm_num
  rw [coordLaplacian_def]
  simp only [Fin.sum_univ_three]
  rw [hm0, hm1, hm2, hΦ''_val, hslice_X, hslice_Y]
  simp only [neg_sq]
  rw [hsq2, hsq6, hsq6']
  ring

/-- Reduction of the 3-body Calogero operator `Eq. (1)` to the reduced `(X, Y)` operator
`Eq. (14)` for a separated state `ψ x = Φ R * φ X Y` with `Φ''(R) = 0`. -/
theorem calogeroOperatorApply_three_jacobi_sep (ω C : ℝ) {Φ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {x : Fin 3 → ℝ} (hΦ : ContDiffAt ℝ 2 Φ (jacobiThree x).1)
    (hΦ'' : iteratedDeriv 2 Φ (jacobiThree x).1 = 0)
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) ((jacobiThree x).2.1, (jacobiThree x).2.2)) :
    calogeroOperatorApply ω C
        (fun y => Φ (jacobiThree y).1 * φ (jacobiThree y).2.1 (jacobiThree y).2.2) x =
      Φ (jacobiThree x).1 *
        (-iteratedDeriv 2 (fun t => φ t (jacobiThree x).2.2) (jacobiThree x).2.1 -
         iteratedDeriv 2 (fun t => φ (jacobiThree x).2.1 t) (jacobiThree x).2.2 +
         reducedThreeBodyPotential ω C (jacobiThree x).2.1 (jacobiThree x).2.2 *
           φ (jacobiThree x).2.1 (jacobiThree x).2.2) := by
  rw [calogeroOperatorApply_def]
  rw [coordLaplacian_three_jacobi_sep hΦ hΦ'' hφ, symmetricCalogeroPotential_three_eq_reduced]
  ring

/-! ### 2. Six Wedge-Shaped Weyl Chambers (`Figures 3 & 4`) -/

/-- Ordering permutation `{123}` corresponding to `x_0 < x_1 < x_2`. -/
@[expose] def perm123 : Equiv.Perm (Fin 3) := 1

/-- Ordering permutation `{213}` corresponding to `x_1 < x_0 < x_2`. -/
@[expose] def perm213 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- Ordering permutation `{231}` corresponding to `x_1 < x_2 < x_0`. -/
@[expose] def perm231 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- Ordering permutation `{321}` corresponding to `x_2 < x_1 < x_0`. -/
@[expose] def perm321 : Equiv.Perm (Fin 3) := Equiv.swap 0 2

/-- Ordering permutation `{312}` corresponding to `x_2 < x_0 < x_1`. -/
@[expose] def perm312 : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2

/-- Ordering permutation `{132}` corresponding to `x_0 < x_2 < x_1`. -/
@[expose] def perm132 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- Open wedge in `(X, Y)` for chamber `{123}` (`√3 Y < X < 0`, `Figure 3`). -/
@[expose] def wedge123 : Set (ℝ × ℝ) := {p | Real.sqrt 3 * p.2 < p.1 ∧ p.1 < 0}

/-- Open wedge in `(X, Y)` for chamber `{213}` (`0 < X < -√3 Y`, `Figure 3`). -/
@[expose] def wedge213 : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < -Real.sqrt 3 * p.2}

/-- Open wedge in `(X, Y)` for chamber `{231}` (`max(√3 Y, -√3 Y) < X`, `Figure 3`). -/
@[expose] def wedge231 : Set (ℝ × ℝ) := {p | max (Real.sqrt 3 * p.2) (-Real.sqrt 3 * p.2) < p.1}

/-- Open wedge in `(X, Y)` for chamber `{321}` (`0 < X < √3 Y`, `Figure 3`). -/
@[expose] def wedge321 : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < Real.sqrt 3 * p.2}

/-- Open wedge in `(X, Y)` for chamber `{312}` (`-√3 Y < X < 0`, `Figure 3`). -/
@[expose] def wedge312 : Set (ℝ × ℝ) := {p | -Real.sqrt 3 * p.2 < p.1 ∧ p.1 < 0}

/-- Open wedge in `(X, Y)` for chamber `{132}` (`X < min(√3 Y, -√3 Y)`, `Figure 3`). -/
@[expose] def wedge132 : Set (ℝ × ℝ) := {p | p.1 < min (Real.sqrt 3 * p.2) (-Real.sqrt 3 * p.2)}

private lemma mem_openWeylChamber_three_iff (a : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    x ∈ openWeylChamber a ↔ x (a 0) < x (a 1) ∧ x (a 1) < x (a 2) := by
  simp only [mem_openWeylChamber_iff]
  refine ⟨fun h => ⟨h 0 1 (by decide), h 1 2 (by decide)⟩, fun ⟨h01, h12⟩ i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all; linarith

private lemma lt_zero_one_iff (x : Fin 3 → ℝ) : x 0 < x 1 ↔ (jacobiThree x).2.1 < 0 := by
  have hs2 : 0 < Real.sqrt 2 := by positivity
  rw [← sub_lt_zero, jacobiThree_sub_zero_one]; constructor <;> intro h <;> nlinarith

private lemma lt_one_zero_iff (x : Fin 3 → ℝ) : x 1 < x 0 ↔ 0 < (jacobiThree x).2.1 := by
  have hs2 : 0 < Real.sqrt 2 := by positivity
  rw [← sub_pos, jacobiThree_sub_zero_one]; constructor <;> intro h <;> nlinarith

private lemma lt_zero_two_iff (x : Fin 3 → ℝ) :
    x 0 < x 2 ↔ (jacobiThree x).2.1 < -Real.sqrt 3 * (jacobiThree x).2.2 := by
  have hs2 : 0 < Real.sqrt 2 := by positivity
  rw [← sub_lt_zero, jacobiThree_sub_zero_two, div_lt_iff₀ hs2, zero_mul]
  constructor <;> intro h <;> linarith

private lemma lt_two_zero_iff (x : Fin 3 → ℝ) :
    x 2 < x 0 ↔ -Real.sqrt 3 * (jacobiThree x).2.2 < (jacobiThree x).2.1 := by
  have hs2 : 0 < Real.sqrt 2 := by positivity
  rw [← sub_pos, jacobiThree_sub_zero_two, lt_div_iff₀ hs2, zero_mul]
  constructor <;> intro h <;> linarith

private lemma lt_one_two_iff (x : Fin 3 → ℝ) :
    x 1 < x 2 ↔ Real.sqrt 3 * (jacobiThree x).2.2 < (jacobiThree x).2.1 := by
  have hs2 : 0 < Real.sqrt 2 := by positivity
  rw [← sub_lt_zero, jacobiThree_sub_one_two, div_lt_iff₀ hs2, zero_mul]
  constructor <;> intro h <;> linarith

private lemma lt_two_one_iff (x : Fin 3 → ℝ) :
    x 2 < x 1 ↔ (jacobiThree x).2.1 < Real.sqrt 3 * (jacobiThree x).2.2 := by
  have hs2 : 0 < Real.sqrt 2 := by positivity
  rw [← sub_pos, jacobiThree_sub_one_two, lt_div_iff₀ hs2, zero_mul]
  constructor <;> intro h <;> linarith

theorem mem_openWeylChamber_perm123_iff (x : Fin 3 → ℝ) :
    x ∈ openWeylChamber perm123 ↔ ((jacobiThree x).2.1, (jacobiThree x).2.2) ∈ wedge123 := by
  rw [mem_openWeylChamber_three_iff, show perm123 0 = 0 by decide,
    show perm123 1 = 1 by decide, show perm123 2 = 2 by decide,
    lt_zero_one_iff, lt_one_two_iff, and_comm]; rfl

theorem mem_openWeylChamber_perm213_iff (x : Fin 3 → ℝ) :
    x ∈ openWeylChamber perm213 ↔ ((jacobiThree x).2.1, (jacobiThree x).2.2) ∈ wedge213 := by
  rw [mem_openWeylChamber_three_iff, show perm213 0 = 1 by decide,
    show perm213 1 = 0 by decide, show perm213 2 = 2 by decide,
    lt_one_zero_iff, lt_zero_two_iff]; rfl

theorem mem_openWeylChamber_perm231_iff (x : Fin 3 → ℝ) :
    x ∈ openWeylChamber perm231 ↔ ((jacobiThree x).2.1, (jacobiThree x).2.2) ∈ wedge231 := by
  rw [mem_openWeylChamber_three_iff, show perm231 0 = 1 by decide,
    show perm231 1 = 2 by decide, show perm231 2 = 0 by decide,
    lt_one_two_iff, lt_two_zero_iff]
  simp only [wedge231, Set.mem_ofPred_eq, max_lt_iff]

theorem mem_openWeylChamber_perm321_iff (x : Fin 3 → ℝ) :
    x ∈ openWeylChamber perm321 ↔ ((jacobiThree x).2.1, (jacobiThree x).2.2) ∈ wedge321 := by
  rw [mem_openWeylChamber_three_iff, show perm321 0 = 2 by decide,
    show perm321 1 = 1 by decide, show perm321 2 = 0 by decide,
    lt_two_one_iff, lt_one_zero_iff, and_comm]; rfl

theorem mem_openWeylChamber_perm312_iff (x : Fin 3 → ℝ) :
    x ∈ openWeylChamber perm312 ↔ ((jacobiThree x).2.1, (jacobiThree x).2.2) ∈ wedge312 := by
  rw [mem_openWeylChamber_three_iff, show perm312 0 = 2 by decide,
    show perm312 1 = 0 by decide, show perm312 2 = 1 by decide,
    lt_two_zero_iff, lt_zero_one_iff]; rfl

theorem mem_openWeylChamber_perm132_iff (x : Fin 3 → ℝ) :
    x ∈ openWeylChamber perm132 ↔ ((jacobiThree x).2.1, (jacobiThree x).2.2) ∈ wedge132 := by
  rw [mem_openWeylChamber_three_iff, show perm132 0 = 0 by decide,
    show perm132 1 = 2 by decide, show perm132 2 = 1 by decide,
    lt_zero_two_iff, lt_two_one_iff, and_comm]
  simp only [wedge132, Set.mem_ofPred_eq, lt_min_iff]

theorem polar_sector_zero_mem_wedge321 {ρ φ : ℝ} (hρ : 0 < ρ)
    (hφ0 : 0 < φ) (hφ1 : φ < Real.pi / 3) :
    (ρ * Real.sin φ, ρ * Real.cos φ) ∈ wedge321 := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hsub := Real.sin_pos_of_pos_of_lt_pi (show 0 < Real.pi / 3 - φ by linarith)
    (by linarith [Real.pi_pos])
  rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three] at hsub
  exact ⟨mul_pos hρ hsin, by nlinarith⟩

theorem polar_sector_one_mem_wedge231 {ρ φ : ℝ} (hρ : 0 < ρ)
    (hφ0 : Real.pi / 3 < φ) (hφ1 : φ < 2 * Real.pi / 3) :
    (ρ * Real.sin φ, ρ * Real.cos φ) ∈ wedge231 := by
  have hs1 := Real.sin_pos_of_pos_of_lt_pi (show 0 < φ - Real.pi / 3 by linarith)
    (by linarith [Real.pi_pos])
  have hs2 := Real.sin_pos_of_pos_of_lt_pi (show 0 < φ + Real.pi / 3 by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])
  rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three] at hs1
  rw [Real.sin_add, Real.sin_pi_div_three, Real.cos_pi_div_three] at hs2
  have h1 := mul_pos hρ hs1
  have h2 := mul_pos hρ hs2
  rw [show ρ * (Real.sin φ * (1 / 2) - Real.cos φ * (Real.sqrt 3 / 2)) =
      (ρ * Real.sin φ - Real.sqrt 3 * (ρ * Real.cos φ)) / 2 by ring] at h1
  rw [show ρ * (Real.sin φ * (1 / 2) + Real.cos φ * (Real.sqrt 3 / 2)) =
      (ρ * Real.sin φ + Real.sqrt 3 * (ρ * Real.cos φ)) / 2 by ring] at h2
  simp only [wedge231, Set.mem_ofPred_eq, max_lt_iff]
  exact ⟨by linarith, by linarith⟩

theorem polar_sector_two_mem_wedge213 {ρ φ : ℝ} (hρ : 0 < ρ)
    (hφ0 : 2 * Real.pi / 3 < φ) (hφ1 : φ < Real.pi) :
    (ρ * Real.sin φ, ρ * Real.cos φ) ∈ wedge213 := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hφ1
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < φ - 2 * Real.pi / 3 by linarith)
    (by linarith [Real.pi_pos])
  rw [Real.sin_sub, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.cos_pi_sub, Real.sin_pi_div_three, Real.cos_pi_div_three] at hs
  exact ⟨mul_pos hρ hsin, by nlinarith⟩

theorem polar_sector_three_mem_wedge123 {ρ φ : ℝ} (hρ : 0 < ρ)
    (hφ0 : Real.pi < φ) (hφ1 : φ < 4 * Real.pi / 3) :
    (ρ * Real.sin φ, ρ * Real.cos φ) ∈ wedge123 := by
  have h := polar_sector_zero_mem_wedge321 hρ (show 0 < φ - Real.pi by linarith)
    (show φ - Real.pi < Real.pi / 3 by linarith)
  simp only [wedge321, wedge123, Set.mem_ofPred_eq, Real.sin_sub_pi, Real.cos_sub_pi] at h ⊢
  exact ⟨by linarith, by linarith⟩

theorem polar_sector_four_mem_wedge132 {ρ φ : ℝ} (hρ : 0 < ρ)
    (hφ0 : 4 * Real.pi / 3 < φ) (hφ1 : φ < 5 * Real.pi / 3) :
    (ρ * Real.sin φ, ρ * Real.cos φ) ∈ wedge132 := by
  have h := polar_sector_one_mem_wedge231 hρ (show Real.pi / 3 < φ - Real.pi by linarith)
    (show φ - Real.pi < 2 * Real.pi / 3 by linarith)
  simp only [wedge231, wedge132, Set.mem_ofPred_eq, max_lt_iff, lt_min_iff,
    Real.sin_sub_pi, Real.cos_sub_pi] at h ⊢
  exact ⟨by linarith, by linarith⟩

theorem polar_sector_five_mem_wedge312 {ρ φ : ℝ} (hρ : 0 < ρ)
    (hφ0 : 5 * Real.pi / 3 < φ) (hφ1 : φ < 2 * Real.pi) :
    (ρ * Real.sin φ, ρ * Real.cos φ) ∈ wedge312 := by
  have h := polar_sector_two_mem_wedge213 hρ (show 2 * Real.pi / 3 < φ - Real.pi by linarith)
    (show φ - Real.pi < Real.pi by linarith)
  simp only [wedge213, wedge312, Set.mem_ofPred_eq, Real.sin_sub_pi, Real.cos_sub_pi] at h ⊢
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2312_13667
