module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi'an Li, Jinran Wu, Yujia Huang, Zhe Ding,
   Xin Tai, Liang Liu, You-Gan Wang, "Augmented physics informed extreme learning machine to
   solve the biharmonic equations via Fourier expansions", arXiv:2310.13947,
   https://arxiv.org/abs/2310.13947. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_13947/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2310_13947.Biharmonic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Analytical Biharmonic Benchmark Solutions (Section 4)

Formalizes the six analytical biharmonic benchmark problems (Examples 4.1–4.6) from Section 4 of
Xi'an Li et al., *Augmented physics informed extreme learning machine to solve the biharmonic
equations via Fourier expansions* (`arXiv:2310.13947`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2310_13947.dirichlet2DE1Sol`, `Papers.arxiv_2310_13947.dirichlet2DE1Rhs`,
  `Papers.arxiv_2310_13947.biharmonic_dirichlet2DE1Sol`,
  `Papers.arxiv_2310_13947.solvesBiharmonicDirichlet_dirichlet2DE1Sol`,
  `Papers.arxiv_2310_13947.dirichlet2DE1Sol_unique`: Example 4.1 2D polynomial Dirichlet benchmark
  on `[x₁min, x₁max] × [x₂min, x₂max]`, full Dirichlet BVP verification, and uniqueness.
- `Papers.arxiv_2310_13947.dirichlet2DE2Sol`, `Papers.arxiv_2310_13947.dirichlet2DE2Rhs`,
  `Papers.arxiv_2310_13947.dirichlet2DE2PrintedRhs`,
  `Papers.arxiv_2310_13947.biharmonic_dirichlet2DE2Sol`,
  `Papers.arxiv_2310_13947.dirichlet2DE2PrintedRhs_ne_biharmonic`: Example 4.2 2D
  trigonometric-exponential benchmark `sin(x₁) exp(cos(x₂))`, exact forcing `Δ² u`, and pointwise
  separation from the paper's printed formula at `(π / 2, 0)`.
- `Papers.arxiv_2310_13947.dirichlet3DE1Sol`, `Papers.arxiv_2310_13947.dirichlet3DE1Rhs`,
  `Papers.arxiv_2310_13947.biharmonic_dirichlet3DE1Sol`: Example 4.3 3D exponential benchmark
  `50 exp(-(1/4)(x₁ + x₂ + x₃))` and forcing `(225/128) exp(-(1/4)(x₁ + x₂ + x₃))`.
- `Papers.arxiv_2310_13947.navier2DE1Sol`, `Papers.arxiv_2310_13947.navier2DE1Laplacian`,
  `Papers.arxiv_2310_13947.navier2DE1Rhs`, `Papers.arxiv_2310_13947.laplacian_navier2DE1Sol`,
  `Papers.arxiv_2310_13947.biharmonic_navier2DE1Sol`,
  `Papers.arxiv_2310_13947.solvesBiharmonicNavier_navier2DE1Sol`: Example 4.4 2D radial-sine
  Navier benchmark `sin(x₁² + x₂²)` on rectangular domains.
- `Papers.arxiv_2310_13947.navier2DE2Sol`, `Papers.arxiv_2310_13947.laplacian_navier2DE2Sol`,
  `Papers.arxiv_2310_13947.biharmonic_navier2DE2Sol`: Example 4.5 2D harmonic/biharmonic
  benchmark `exp(x₁) sin(x₂)` with `Δ u = 0` and `Δ² u = 0`.
- `Papers.arxiv_2310_13947.navier3DE1Sol`, `Papers.arxiv_2310_13947.navier3DE1Laplacian`,
  `Papers.arxiv_2310_13947.navier3DE1Rhs`, `Papers.arxiv_2310_13947.laplacian_navier3DE1Sol`,
  `Papers.arxiv_2310_13947.biharmonic_navier3DE1Sol`,
  `Papers.arxiv_2310_13947.solvesBiharmonicNavier_navier3DE1Sol`: Example 4.6 3D product-sine
  Navier benchmark `sin(π x₁) sin(π x₂) sin(π x₃)` on spherical shells `{x | r₁ < ‖x‖ < r₂}`.

## Source correspondence

- `FELM2Biharmonic.tex` (Section 4):
  - Example 4.1: `dirichlet2DE1Sol`, `dirichlet2DE1Rhs`,
    `biharmonic_dirichlet2DE1Sol`, `solvesBiharmonicDirichlet_dirichlet2DE1Sol`,
    `dirichlet2DE1Sol_unique`.
  - Example 4.2: `dirichlet2DE2Sol`, `dirichlet2DE2Rhs`,
    `dirichlet2DE2PrintedRhs`, `biharmonic_dirichlet2DE2Sol`,
    `dirichlet2DE2PrintedRhs_ne_biharmonic`.
  - Example 4.3: `dirichlet3DE1Sol`, `dirichlet3DE1Rhs`,
    `biharmonic_dirichlet3DE1Sol`.
  - Example 4.4: `navier2DE1Sol`, `navier2DE1Laplacian`,
    `navier2DE1Rhs`, `laplacian_navier2DE1Sol`, `biharmonic_navier2DE1Sol`,
    `solvesBiharmonicNavier_navier2DE1Sol`.
  - Example 4.5: `navier2DE2Sol`, `laplacian_navier2DE2Sol`,
    `biharmonic_navier2DE2Sol`.
  - Example 4.6: `navier3DE1Sol`, `navier3DE1Laplacian`,
    `navier3DE1Rhs`, `laplacian_navier3DE1Sol`, `biharmonic_navier3DE1Sol`,
    `solvesBiharmonicNavier_navier3DE1Sol`.

## Formalization Notes

- Example 4.2: the printed source term contains `e^{\cos(x_2)}` in
  place of `\cos(x_2)` inside the second bracket `[\sin^2(x_2) - \cos(x_2)]` of `\Delta^2 u`.
  Formalized via `dirichlet2DE2Rhs` (exact), `dirichlet2DE2PrintedRhs` (printed), and
  `dirichlet2DE2PrintedRhs_ne_biharmonic`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2310_13947

open InnerProductSpace Laplacian PaperLib.Analysis
open scoped ContDiff RealInnerProductSpace

/-! ### Private Differential Helpers for Separated and Univariate Functions -/

section Helpers

private lemma hasDerivAt_of_eq {f g : ℝ → ℝ} {d d' t : ℝ}
    (h : HasDerivAt g d t) (hfg : f = g) (hd : d = d') :
    HasDerivAt f d' t :=
  hfg ▸ hd ▸ h

private lemma iteratedDeriv_two_of_hasDerivAt {f f' f'' : ℝ → ℝ}
    (hf' : ∀ t, HasDerivAt f (f' t) t) (hf'' : ∀ t, HasDerivAt f' (f'' t) t) (t : ℝ) :
    iteratedDeriv 2 f t = f'' t := by
  have hd1 : deriv f = f' := funext fun s ↦ (hf' s).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, (hf'' t).deriv]

private lemma laplacian_coord_factor {d : ℕ} (i : Fin d) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ φ (y i)) x = iteratedDeriv 2 φ (x i) := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ φ (y i)) =
      fun y ↦ φ (⟪EuclideanSpace.single i 1, y⟫_ℝ + 0) := by
    funext y; simp [EuclideanSpace.inner_single_left]
  have hnorm : (∑ j : Fin d, ((EuclideanSpace.single i (1 : ℝ)) j) ^ 2) = 1 := by
    simp [PiLp.single_apply]
  rw [hfun, laplacian_ridgeAtom hφ.contDiffAt, hnorm, one_mul]
  simp [EuclideanSpace.inner_single_left]

private lemma partialDeriv_coord_factor {d : ℕ} (i j : Fin d) {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (x : EuclideanSpace ℝ (Fin d)) :
    PDE.partialDeriv j (fun y : EuclideanSpace ℝ (Fin d) ↦ φ (y i)) x =
      if j = i then deriv φ (x i) else 0 := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ φ (y i)) =
      fun y ↦ φ (⟪EuclideanSpace.single i 1, y⟫_ℝ + 0) := by
    funext y; simp [EuclideanSpace.inner_single_left]
  rw [hfun, partialDeriv_ridgeAtom j (hφ _)]
  by_cases hji : j = i
  · subst hji; simp [EuclideanSpace.inner_single_left]
  · simp [EuclideanSpace.inner_single_left, hji]

private lemma laplacian_prod2 {g₀ g₁ : ℝ → ℝ} (hg₀ : ContDiff ℝ 2 g₀) (hg₁ : ContDiff ℝ 2 g₁)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ g₀ (y 0) * g₁ (y 1)) x =
      g₀ (x 0) * iteratedDeriv 2 g₁ (x 1) + g₁ (x 1) * iteratedDeriv 2 g₀ (x 0) := by
  have hcoord : ∀ i : Fin 2, ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have h0_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ g₀ (y 0)) x :=
    (hg₀.comp ((hcoord 0).of_le le_top)).contDiffAt
  have h1_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ g₁ (y 1)) x :=
    (hg₁.comp ((hcoord 1).of_le le_top)).contDiffAt
  have hgrad0 :
      ⟪PDE.spatialGrad (fun y : EuclideanSpace ℝ (Fin 2) ↦ g₀ (y 0)) x,
        PDE.spatialGrad (fun y : EuclideanSpace ℝ (Fin 2) ↦ g₁ (y 1)) x⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, PDE.spatialGrad_apply, Fin.sum_univ_two,
      partialDeriv_coord_factor 0 _ (hg₀.differentiable (by norm_num)) x,
      partialDeriv_coord_factor 1 _ (hg₁.differentiable (by norm_num)) x]
    norm_num
  rw [h0_cd.laplacian_fun_mul h1_cd,
    ← PDE.spatialGrad_eq_gradient, ← PDE.spatialGrad_eq_gradient,
    hgrad0, laplacian_coord_factor 0 hg₀ x, laplacian_coord_factor 1 hg₁ x]
  ring

private lemma laplacian_prod3 {g₀ g₁ g₂ : ℝ → ℝ}
    (hg₀ : ContDiff ℝ 2 g₀) (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ g₀ (y 0) * g₁ (y 1) * g₂ (y 2)) x =
      iteratedDeriv 2 g₀ (x 0) * g₁ (x 1) * g₂ (x 2) +
        g₀ (x 0) * iteratedDeriv 2 g₁ (x 1) * g₂ (x 2) +
        g₀ (x 0) * g₁ (x 1) * iteratedDeriv 2 g₂ (x 2) := by
  have hcoord : ∀ i : Fin 3, ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have h0_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ g₀ (y 0)) x :=
    (hg₀.comp ((hcoord 0).of_le le_top)).contDiffAt
  have h1_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ g₁ (y 1)) x :=
    (hg₁.comp ((hcoord 1).of_le le_top)).contDiffAt
  have h2_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ g₂ (y 2)) x :=
    (hg₂.comp ((hcoord 2).of_le le_top)).contDiffAt
  have hd0 := hg₀.differentiable (by norm_num)
  have hd1 := hg₁.differentiable (by norm_num)
  have hd2 := hg₂.differentiable (by norm_num)
  have hgrad01 :
      ⟪PDE.spatialGrad (fun y : EuclideanSpace ℝ (Fin 3) ↦ g₀ (y 0)) x,
        PDE.spatialGrad (fun y : EuclideanSpace ℝ (Fin 3) ↦ g₁ (y 1)) x⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, PDE.spatialGrad_apply, Fin.sum_univ_three,
      partialDeriv_coord_factor 0 _ hd0 x, partialDeriv_coord_factor 1 _ hd1 x]
    norm_num
  have hgrad01_2 :
      ⟪PDE.spatialGrad (fun y : EuclideanSpace ℝ (Fin 3) ↦ g₀ (y 0) * g₁ (y 1)) x,
        PDE.spatialGrad (fun y : EuclideanSpace ℝ (Fin 3) ↦ g₂ (y 2)) x⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, PDE.spatialGrad_apply, Fin.sum_univ_three,
      PDE.partialDeriv_fun_mul _ (h0_cd.differentiableAt (by norm_num))
        (h1_cd.differentiableAt (by norm_num)),
      partialDeriv_coord_factor 0 _ hd0 x, partialDeriv_coord_factor 1 _ hd1 x,
      partialDeriv_coord_factor 2 _ hd2 x]
    norm_num
  have hΔ01 : Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ g₀ (y 0) * g₁ (y 1)) x =
      g₀ (x 0) * iteratedDeriv 2 g₁ (x 1) + g₁ (x 1) * iteratedDeriv 2 g₀ (x 0) := by
    rw [h0_cd.laplacian_fun_mul h1_cd,
      ← PDE.spatialGrad_eq_gradient, ← PDE.spatialGrad_eq_gradient,
      hgrad01, laplacian_coord_factor 0 hg₀ x, laplacian_coord_factor 1 hg₁ x]
    ring
  rw [(h0_cd.mul h1_cd).laplacian_fun_mul h2_cd,
    ← PDE.spatialGrad_eq_gradient, ← PDE.spatialGrad_eq_gradient,
    hgrad01_2, hΔ01, laplacian_coord_factor 2 hg₂ x]
  ring

end Helpers

/-! ### Example 4.1: 2D Polynomial Dirichlet Benchmark -/

section Example41

/-- Exact analytical solution for Example 4.1 on
`[x₁min, x₁max] × [x₂min, x₂max]`:
`u(x₁, x₂) = ((x₁ - x₁min)(x₁max - x₁))² ((x₂ - x₂min)(x₂max - x₂))²`. -/
def dirichlet2DE1Sol (x₁min x₁max x₂min x₂max : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((x 0 - x₁min) * (x₁max - x 0)) ^ 2 * ((x 1 - x₂min) * (x₂max - x 1)) ^ 2

theorem dirichlet2DE1Sol_def (x₁min x₁max x₂min x₂max : ℝ) :
    dirichlet2DE1Sol x₁min x₁max x₂min x₂max = fun x ↦
      ((x 0 - x₁min) * (x₁max - x 0)) ^ 2 * ((x 1 - x₂min) * (x₂max - x 1)) ^ 2 := rfl

@[simp, grind =]
theorem dirichlet2DE1Sol_apply (x₁min x₁max x₂min x₂max : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dirichlet2DE1Sol x₁min x₁max x₂min x₂max x =
      ((x 0 - x₁min) * (x₁max - x 0)) ^ 2 * ((x 1 - x₂min) * (x₂max - x 1)) ^ 2 := rfl

/-- Exact biharmonic source term `f = Δ² u` for Example 4.1. -/
def dirichlet2DE1Rhs (x₁min x₁max x₂min x₂max : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  24 * (x 1 - x₂min) ^ 2 * (x₂max - x 1) ^ 2 + 24 * (x 0 - x₁min) ^ 2 * (x₁max - x 0) ^ 2 +
    2 * (2 * (x₁min + x₁max - 2 * x 0) ^ 2 - 4 * (x 0 - x₁min) * (x₁max - x 0)) *
      (2 * (x₂min + x₂max - 2 * x 1) ^ 2 - 4 * (x 1 - x₂min) * (x₂max - x 1))

theorem dirichlet2DE1Rhs_def (x₁min x₁max x₂min x₂max : ℝ) :
    dirichlet2DE1Rhs x₁min x₁max x₂min x₂max = fun x ↦
      24 * (x 1 - x₂min) ^ 2 * (x₂max - x 1) ^ 2 + 24 * (x 0 - x₁min) ^ 2 * (x₁max - x 0) ^ 2 +
        2 * (2 * (x₁min + x₁max - 2 * x 0) ^ 2 - 4 * (x 0 - x₁min) * (x₁max - x 0)) *
          (2 * (x₂min + x₂max - 2 * x 1) ^ 2 - 4 * (x 1 - x₂min) * (x₂max - x 1)) := rfl

@[simp, grind =]
theorem dirichlet2DE1Rhs_apply (x₁min x₁max x₂min x₂max : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dirichlet2DE1Rhs x₁min x₁max x₂min x₂max x =
      24 * (x 1 - x₂min) ^ 2 * (x₂max - x 1) ^ 2 + 24 * (x 0 - x₁min) ^ 2 * (x₁max - x 0) ^ 2 +
        2 * (2 * (x₁min + x₁max - 2 * x 0) ^ 2 - 4 * (x 0 - x₁min) * (x₁max - x 0)) *
          (2 * (x₂min + x₂max - 2 * x 1) ^ 2 - 4 * (x 1 - x₂min) * (x₂max - x 1)) := rfl

private def boxPoly1D (lo hi t : ℝ) : ℝ :=
  ((t - lo) * (hi - t)) ^ 2

private def boxPoly1D'' (lo hi t : ℝ) : ℝ :=
  2 * (lo + hi - 2 * t) ^ 2 - 4 * (t - lo) * (hi - t)

private lemma hasDerivAt_affineNeg (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c - s) (-1) t :=
  hasDerivAt_of_eq ((hasDerivAt_id t).neg.const_add c)
    (funext fun _ ↦ sub_eq_add_neg _ _) (by ring)

private lemma hasDerivAt_affineNegTwo (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c - 2 * s) (-2) t :=
  hasDerivAt_of_eq (((hasDerivAt_id t).const_mul 2).neg.const_add c)
    (funext fun _ ↦ sub_eq_add_neg _ _) (by ring)

private lemma hasDerivAt_boxQuad (lo hi t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s - lo) * (hi - s)) (lo + hi - 2 * t) t :=
  hasDerivAt_of_eq (((hasDerivAt_id t).sub_const lo).mul (hasDerivAt_affineNeg hi t))
    rfl (by simp only [id_eq]; ring)

private lemma hasDerivAt_boxPoly1D (lo hi t : ℝ) :
    HasDerivAt (boxPoly1D lo hi) (2 * ((t - lo) * (hi - t)) * (lo + hi - 2 * t)) t :=
  hasDerivAt_of_eq ((hasDerivAt_boxQuad lo hi t).fun_pow 2) rfl
    (by simp only [Nat.cast_ofNat]; ring)

private lemma hasDerivAt_boxPoly1D_deriv (lo hi t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2 * ((s - lo) * (hi - s)) * (lo + hi - 2 * s))
      (boxPoly1D'' lo hi t) t :=
  hasDerivAt_of_eq
    (((hasDerivAt_boxQuad lo hi t).const_mul 2).mul (hasDerivAt_affineNegTwo (lo + hi) t))
    rfl (by simp only [boxPoly1D'']; ring)

private lemma iteratedDeriv2_boxPoly1D (lo hi t : ℝ) :
    iteratedDeriv 2 (boxPoly1D lo hi) t = boxPoly1D'' lo hi t :=
  iteratedDeriv_two_of_hasDerivAt (hasDerivAt_boxPoly1D lo hi) (hasDerivAt_boxPoly1D_deriv lo hi) t

private lemma iteratedDeriv2_boxPoly1D'' (lo hi t : ℝ) :
    iteratedDeriv 2 (boxPoly1D'' lo hi) t = 24 := by
  have hf' : ∀ s, HasDerivAt (boxPoly1D'' lo hi) (-12 * (lo + hi - 2 * s)) s := fun s ↦
    hasDerivAt_of_eq
      ((((hasDerivAt_affineNegTwo (lo + hi) s).fun_pow 2).const_mul 2).add
        ((hasDerivAt_boxQuad lo hi s).const_mul (-4)))
      (funext fun _ ↦ by simp only [Pi.add_apply, boxPoly1D'']; ring)
      (by simp only [Nat.cast_ofNat]; ring)
  have hf'' : ∀ s, HasDerivAt (fun u : ℝ ↦ -12 * (lo + hi - 2 * u)) 24 s := fun s ↦
    hasDerivAt_of_eq ((hasDerivAt_affineNegTwo (lo + hi) s).const_mul (-12)) rfl (by ring)
  exact iteratedDeriv_two_of_hasDerivAt hf' hf'' t

/-- Pointwise biharmonic identity `Δ² u = dirichlet2DE1Rhs` for Example 4.1 across all of `ℝ²`. -/
theorem biharmonic_dirichlet2DE1Sol (x₁min x₁max x₂min x₂max : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    PDE.biharmonic (dirichlet2DE1Sol x₁min x₁max x₂min x₂max) x =
      dirichlet2DE1Rhs x₁min x₁max x₂min x₂max x := by
  have hφ1 : ContDiff ℝ 2 (boxPoly1D x₁min x₁max) := by unfold boxPoly1D; fun_prop
  have hφ2 : ContDiff ℝ 2 (boxPoly1D x₂min x₂max) := by unfold boxPoly1D; fun_prop
  have hψ1 : ContDiff ℝ 2 (boxPoly1D'' x₁min x₁max) := by unfold boxPoly1D''; fun_prop
  have hψ2 : ContDiff ℝ 2 (boxPoly1D'' x₂min x₂max) := by unfold boxPoly1D''; fun_prop
  have hΔ : Δ (dirichlet2DE1Sol x₁min x₁max x₂min x₂max) = fun y ↦
      boxPoly1D'' x₁min x₁max (y 0) * boxPoly1D x₂min x₂max (y 1) +
        boxPoly1D x₁min x₁max (y 0) * boxPoly1D'' x₂min x₂max (y 1) := by
    funext y
    change Δ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      boxPoly1D x₁min x₁max (z 0) * boxPoly1D x₂min x₂max (z 1)) y = _
    simp only [laplacian_prod2 hφ1 hφ2 y, iteratedDeriv2_boxPoly1D]
    ring
  have hcoord : ∀ i : Fin 2, ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hq0 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      boxPoly1D'' x₁min x₁max (y 0) * boxPoly1D x₂min x₂max (y 1)) x :=
    ((hψ1.comp ((hcoord 0).of_le le_top)).mul (hφ2.comp ((hcoord 1).of_le le_top))).contDiffAt
  have hq1 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      boxPoly1D x₁min x₁max (y 0) * boxPoly1D'' x₂min x₂max (y 1)) x :=
    ((hφ1.comp ((hcoord 0).of_le le_top)).mul (hψ2.comp ((hcoord 1).of_le le_top))).contDiffAt
  rw [PDE.biharmonic_apply, hΔ, laplacian_add_at hq0 hq1]
  simp only [laplacian_prod2 hψ1 hφ2 x, laplacian_prod2 hφ1 hψ2 x,
    iteratedDeriv2_boxPoly1D, iteratedDeriv2_boxPoly1D'']
  simp only [dirichlet2DE1Rhs_apply, boxPoly1D, boxPoly1D'']
  ring

/-- `dirichlet2DE1Sol` solves the homogeneous clamped biharmonic Dirichlet boundary value problem
(`g = 0`, `h = 0`, `f = dirichlet2DE1Rhs`) on `(x₁min, x₁max) × (x₂min, x₂max)`. -/
theorem solvesBiharmonicDirichlet_dirichlet2DE1Sol
    {x₁min x₁max x₂min x₂max : ℝ} (hx₁ : x₁min < x₁max) (hx₂ : x₂min < x₂max) :
    let a : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x₁min, x₂min]
    let b : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x₁max, x₂max]
    SolvesBiharmonicDirichlet (interior (PDE.euclideanBox a b))
      (boxOuterNormal a b) (dirichlet2DE1Rhs x₁min x₁max x₂min x₂max) 0 0
      (dirichlet2DE1Sol x₁min x₁max x₂min x₂max) := by
  intro a b
  have hab : ∀ i : Fin 2, a i < b i := fun i ↦ by fin_cases i <;> simpa [a, b]
  have hfr : frontier (interior (PDE.euclideanBox a b)) =
      frontier (PDE.euclideanBox a b) := frontier_interior_euclideanBox hab
  have hφ1_diff : Differentiable ℝ (boxPoly1D x₁min x₁max) := fun t ↦
    (hasDerivAt_boxPoly1D x₁min x₁max t).differentiableAt
  have hφ2_diff : Differentiable ℝ (boxPoly1D x₂min x₂max) := fun t ↦
    (hasDerivAt_boxPoly1D x₂min x₂max t).differentiableAt
  have hcoord : ∀ i : Fin 2, ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hdiff0 : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      boxPoly1D x₁min x₁max (y 0)) :=
    hφ1_diff.comp ((hcoord 0).differentiable (by norm_num))
  have hdiff1 : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      boxPoly1D x₂min x₂max (y 1)) :=
    hφ2_diff.comp ((hcoord 1).differentiable (by norm_num))
  refine ⟨fun x _ ↦ biharmonic_dirichlet2DE1Sol x₁min x₁max x₂min x₂max x, fun x hx ↦ ?_⟩
  have hx' : x ∈ frontier (PDE.euclideanBox a b) := hfr ▸ hx
  obtain ⟨i, hcase⟩ := boxOuterNormal_mem_frontier_cases hx'
  have hbdy_u : dirichlet2DE1Sol x₁min x₁max x₂min x₂max x = 0 := by
    rcases hcase with ⟨hb, _⟩ | ⟨ha, _⟩
    · fin_cases i
      · dsimp at hb; simp [dirichlet2DE1Sol_apply, b, hb]
      · dsimp at hb; simp [dirichlet2DE1Sol_apply, b, hb]
    · fin_cases i
      · dsimp at ha; simp [dirichlet2DE1Sol_apply, a, ha]
      · dsimp at ha; simp [dirichlet2DE1Sol_apply, a, ha]
  have hbdy_grad : PDE.spatialGrad (dirichlet2DE1Sol x₁min x₁max x₂min x₂max) x = 0 := by
    ext j
    rw [PDE.spatialGrad_apply, PiLp.zero_apply]
    change PDE.partialDeriv j (fun y : EuclideanSpace ℝ (Fin 2) ↦
      boxPoly1D x₁min x₁max (y 0) * boxPoly1D x₂min x₂max (y 1)) x = 0
    rw [PDE.partialDeriv_fun_mul j (hdiff0 x) (hdiff1 x),
      partialDeriv_coord_factor 0 j hφ1_diff x, partialDeriv_coord_factor 1 j hφ2_diff x,
      (hasDerivAt_boxPoly1D x₁min x₁max (x 0)).deriv,
      (hasDerivAt_boxPoly1D x₂min x₂max (x 1)).deriv]
    rcases hcase with ⟨hb, _⟩ | ⟨ha, _⟩
    · fin_cases i <;> fin_cases j <;> dsimp at hb <;> simp [boxPoly1D, b, hb]
    · fin_cases i <;> fin_cases j <;> dsimp at ha <;> simp [boxPoly1D, a, ha]
  refine ⟨hbdy_u, ?_⟩
  rw [normalDeriv_apply, hbdy_grad, inner_zero_left, Pi.zero_apply]

/-- Uniqueness corollary for Example 4.1: any `C⁴` solution `v` on an
open neighborhood of `[x₁min, x₁max] × [x₂min, x₂max]` to the same homogeneous clamped Dirichlet
biharmonic BVP agrees identically with `dirichlet2DE1Sol` on the closed rectangle. -/
theorem dirichlet2DE1Sol_unique
    {x₁min x₁max x₂min x₂max : ℝ} (hx₁ : x₁min < x₁max) (hx₂ : x₂min < x₂max) :
    let a : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x₁min, x₂min]
    let b : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x₁max, x₂max]
    ∀ {U : Set (EuclideanSpace ℝ (Fin 2))}, IsOpen U →
      PDE.euclideanBox a b ⊆ U →
      ∀ {v : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiffOn ℝ 4 v U →
      SolvesBiharmonicDirichlet (interior (PDE.euclideanBox a b))
        (boxOuterNormal a b) (dirichlet2DE1Rhs x₁min x₁max x₂min x₂max) 0 0 v →
      ∀ x ∈ PDE.euclideanBox a b,
        v x = dirichlet2DE1Sol x₁min x₁max x₂min x₂max x := by
  intro a b U hU hsub v hv_cd hv
  have hab : ∀ i : Fin 2, a i < b i := fun i ↦ by fin_cases i <;> simpa [a, b]
  have hu_cd : ContDiffOn ℝ 4 (dirichlet2DE1Sol x₁min x₁max x₂min x₂max) U := by
    unfold dirichlet2DE1Sol
    have hcoord : ∀ i : Fin 2, ContDiffOn ℝ 4 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) U :=
      fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn
    fun_prop
  exact biharmonicDirichlet_unique_on_euclideanBox (by decide : 0 < 2) hab hU hsub hv_cd hu_cd hv
    (solvesBiharmonicDirichlet_dirichlet2DE1Sol hx₁ hx₂)

end Example41

/-! ### Example 4.2: 2D Trigonometric-Exponential Benchmark -/

section Example42

/-- Exact analytical solution for Example 4.2:
`u(x₁, x₂) = sin(x₁) exp(cos(x₂))`. -/
def dirichlet2DE2Sol (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (x 0) * Real.exp (Real.cos (x 1))

theorem dirichlet2DE2Sol_def :
    dirichlet2DE2Sol = fun x ↦ Real.sin (x 0) * Real.exp (Real.cos (x 1)) := rfl

@[simp, grind =]
theorem dirichlet2DE2Sol_apply (x : EuclideanSpace ℝ (Fin 2)) :
    dirichlet2DE2Sol x = Real.sin (x 0) * Real.exp (Real.cos (x 1)) := rfl

/-- Exact biharmonic forcing term `f = Δ² u` for Example 4.2. -/
def dirichlet2DE2Rhs (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (x 0) * Real.exp (Real.cos (x 1)) -
    2 * Real.sin (x 0) * Real.exp (Real.cos (x 1)) * (Real.sin (x 1) ^ 2 - Real.cos (x 1)) +
    Real.sin (x 0) * Real.exp (Real.cos (x 1)) *
      (Real.sin (x 1) ^ 4 - 6 * Real.sin (x 1) ^ 2 * Real.cos (x 1) +
        3 * Real.cos (x 1) ^ 2 - 4 * Real.sin (x 1) ^ 2 + Real.cos (x 1))

theorem dirichlet2DE2Rhs_def :
    dirichlet2DE2Rhs = fun x ↦
      Real.sin (x 0) * Real.exp (Real.cos (x 1)) -
        2 * Real.sin (x 0) * Real.exp (Real.cos (x 1)) * (Real.sin (x 1) ^ 2 - Real.cos (x 1)) +
        Real.sin (x 0) * Real.exp (Real.cos (x 1)) *
          (Real.sin (x 1) ^ 4 - 6 * Real.sin (x 1) ^ 2 * Real.cos (x 1) +
            3 * Real.cos (x 1) ^ 2 - 4 * Real.sin (x 1) ^ 2 + Real.cos (x 1)) := rfl

@[simp, grind =]
theorem dirichlet2DE2Rhs_apply (x : EuclideanSpace ℝ (Fin 2)) :
    dirichlet2DE2Rhs x =
      Real.sin (x 0) * Real.exp (Real.cos (x 1)) -
        2 * Real.sin (x 0) * Real.exp (Real.cos (x 1)) * (Real.sin (x 1) ^ 2 - Real.cos (x 1)) +
        Real.sin (x 0) * Real.exp (Real.cos (x 1)) *
          (Real.sin (x 1) ^ 4 - 6 * Real.sin (x 1) ^ 2 * Real.cos (x 1) +
            3 * Real.cos (x 1) ^ 2 - 4 * Real.sin (x 1) ^ 2 + Real.cos (x 1)) := rfl

/-- Printed forcing formula in Example 4.2, in which `exp(cos(x₂))`
appears instead of `cos(x₂)` inside the second bracket `sin²(x₂) - cos(x₂)`. -/
def dirichlet2DE2PrintedRhs (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (x 0) * Real.exp (Real.cos (x 1)) -
    2 * Real.sin (x 0) * Real.exp (Real.cos (x 1)) *
      (Real.sin (x 1) ^ 2 - Real.exp (Real.cos (x 1))) +
    Real.sin (x 0) * Real.exp (Real.cos (x 1)) *
      (Real.sin (x 1) ^ 4 - 6 * Real.sin (x 1) ^ 2 * Real.cos (x 1) +
        3 * Real.cos (x 1) ^ 2 - 4 * Real.sin (x 1) ^ 2 + Real.cos (x 1))

theorem dirichlet2DE2PrintedRhs_def :
    dirichlet2DE2PrintedRhs = fun x ↦
      Real.sin (x 0) * Real.exp (Real.cos (x 1)) -
        2 * Real.sin (x 0) * Real.exp (Real.cos (x 1)) *
          (Real.sin (x 1) ^ 2 - Real.exp (Real.cos (x 1))) +
        Real.sin (x 0) * Real.exp (Real.cos (x 1)) *
          (Real.sin (x 1) ^ 4 - 6 * Real.sin (x 1) ^ 2 * Real.cos (x 1) +
            3 * Real.cos (x 1) ^ 2 - 4 * Real.sin (x 1) ^ 2 + Real.cos (x 1)) := rfl

@[simp, grind =]
theorem dirichlet2DE2PrintedRhs_apply (x : EuclideanSpace ℝ (Fin 2)) :
    dirichlet2DE2PrintedRhs x =
      Real.sin (x 0) * Real.exp (Real.cos (x 1)) -
        2 * Real.sin (x 0) * Real.exp (Real.cos (x 1)) *
          (Real.sin (x 1) ^ 2 - Real.exp (Real.cos (x 1))) +
        Real.sin (x 0) * Real.exp (Real.cos (x 1)) *
          (Real.sin (x 1) ^ 4 - 6 * Real.sin (x 1) ^ 2 * Real.cos (x 1) +
            3 * Real.cos (x 1) ^ 2 - 4 * Real.sin (x 1) ^ 2 + Real.cos (x 1)) := rfl

private lemma iteratedDeriv2_sin (t : ℝ) :
    iteratedDeriv 2 Real.sin t = -Real.sin t :=
  iteratedDeriv_two_of_hasDerivAt Real.hasDerivAt_sin Real.hasDerivAt_cos t

private def expCos (t : ℝ) : ℝ :=
  Real.exp (Real.cos t)

private def expCos'' (t : ℝ) : ℝ :=
  (Real.sin t ^ 2 - Real.cos t) * Real.exp (Real.cos t)

private def expCos'''' (t : ℝ) : ℝ :=
  (Real.sin t ^ 4 - 6 * Real.sin t ^ 2 * Real.cos t + 3 * Real.cos t ^ 2 -
    4 * Real.sin t ^ 2 + Real.cos t) * Real.exp (Real.cos t)

private lemma hasDerivAt_expCos (t : ℝ) :
    HasDerivAt expCos (-Real.sin t * Real.exp (Real.cos t)) t :=
  hasDerivAt_of_eq ((Real.hasDerivAt_exp (Real.cos t)).comp t (Real.hasDerivAt_cos t)) rfl
    (by ring)

private lemma iteratedDeriv2_expCos (t : ℝ) :
    iteratedDeriv 2 expCos t = expCos'' t := by
  refine iteratedDeriv_two_of_hasDerivAt hasDerivAt_expCos (fun s ↦ ?_) t
  exact hasDerivAt_of_eq ((Real.hasDerivAt_sin s).neg.mul (hasDerivAt_expCos s)) rfl
    (by simp only [Pi.neg_apply, expCos'', expCos]; ring)

private lemma iteratedDeriv2_expCos'' (t : ℝ) :
    iteratedDeriv 2 expCos'' t = expCos'''' t := by
  have hf' : ∀ s, HasDerivAt expCos''
      ((-Real.sin s ^ 3 + 3 * Real.sin s * Real.cos s + Real.sin s) * Real.exp (Real.cos s)) s :=
    fun s ↦ by
      have hp : HasDerivAt (fun u : ℝ ↦ Real.sin u ^ 2 - Real.cos u)
          (2 * Real.sin s * Real.cos s - (-Real.sin s)) s :=
        hasDerivAt_of_eq (((Real.hasDerivAt_sin s).fun_pow 2).sub (Real.hasDerivAt_cos s)) rfl
          (by simp only [Nat.cast_ofNat]; ring)
      exact hasDerivAt_of_eq (hp.mul (hasDerivAt_expCos s)) rfl (by simp only [expCos]; ring)
  refine iteratedDeriv_two_of_hasDerivAt hf' (fun s ↦ ?_) t
  have h1 : HasDerivAt (fun u : ℝ ↦ -Real.sin u ^ 3) (-3 * Real.sin s ^ 2 * Real.cos s) s :=
    hasDerivAt_of_eq ((Real.hasDerivAt_sin s).fun_pow 3).neg rfl
      (by simp only [Nat.cast_ofNat]; ring)
  have h2 : HasDerivAt (fun u : ℝ ↦ 3 * Real.sin u * Real.cos u)
      (3 * Real.cos s * Real.cos s + 3 * Real.sin s * (-Real.sin s)) s :=
    hasDerivAt_of_eq (((Real.hasDerivAt_sin s).const_mul 3).mul (Real.hasDerivAt_cos s)) rfl
      (by ring)
  exact hasDerivAt_of_eq (((h1.add h2).add (Real.hasDerivAt_sin s)).mul (hasDerivAt_expCos s)) rfl
    (by simp only [Pi.add_apply, expCos'''', expCos]; ring)

/-- Pointwise biharmonic identity `Δ² u = dirichlet2DE2Rhs` for Example 4.2 across all of `ℝ²`. -/
theorem biharmonic_dirichlet2DE2Sol (x : EuclideanSpace ℝ (Fin 2)) :
    PDE.biharmonic dirichlet2DE2Sol x = dirichlet2DE2Rhs x := by
  have hsin : ContDiff ℝ 2 Real.sin := Real.contDiff_sin
  have hexp0 : ContDiff ℝ 2 expCos := by unfold expCos; fun_prop
  have hexp2 : ContDiff ℝ 2 expCos'' := by unfold expCos''; fun_prop
  have hΔ : Δ dirichlet2DE2Sol = fun y ↦
      Real.sin (y 0) * expCos'' (y 1) - Real.sin (y 0) * expCos (y 1) := by
    funext y
    change Δ (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (z 0) * expCos (z 1)) y = _
    simp only [laplacian_prod2 hsin hexp0 y, iteratedDeriv2_sin, iteratedDeriv2_expCos]
    ring
  have hcoord : ∀ i : Fin 2, ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hq0 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (y 0) * expCos'' (y 1)) x :=
    ((hsin.comp ((hcoord 0).of_le le_top)).mul (hexp2.comp ((hcoord 1).of_le le_top))).contDiffAt
  have hq1 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (y 0) * expCos (y 1)) x :=
    ((hsin.comp ((hcoord 0).of_le le_top)).mul (hexp0.comp ((hcoord 1).of_le le_top))).contDiffAt
  rw [PDE.biharmonic_apply, hΔ, laplacian_sub_at hq0 hq1]
  simp only [laplacian_prod2 hsin hexp2 x, laplacian_prod2 hsin hexp0 x,
    iteratedDeriv2_sin, iteratedDeriv2_expCos, iteratedDeriv2_expCos'']
  simp only [dirichlet2DE2Rhs_apply, expCos, expCos'', expCos'''']
  ring

/-- Counterexample witness showing that Example 4.2's printed source formula
`dirichlet2DE2PrintedRhs` differs from `Δ² dirichlet2DE2Sol` at `(π / 2, 0)`. -/
theorem dirichlet2DE2PrintedRhs_ne_biharmonic :
    let x : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.pi / 2, 0]
    dirichlet2DE2PrintedRhs x ≠ PDE.biharmonic dirichlet2DE2Sol x := by
  intro x
  rw [biharmonic_dirichlet2DE2Sol x]
  have hx0 : x 0 = Real.pi / 2 := rfl
  have hx1 : x 1 = 0 := rfl
  simp only [dirichlet2DE2PrintedRhs_apply, dirichlet2DE2Rhs_apply, hx0, hx1,
    Real.sin_pi_div_two, Real.sin_zero, Real.cos_zero]
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  intro h_eq
  nlinarith

end Example42

/-! ### Example 4.3: 3D Exponential Dirichlet Benchmark -/

section Example43

/-- Exact analytical solution for Example 4.3:
`u(x₁, x₂, x₃) = 50 exp(-(1/4)(x₁ + x₂ + x₃))`. -/
def dirichlet3DE1Sol (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  50 * Real.exp (-(1 / 4 : ℝ) * (x 0 + x 1 + x 2))

theorem dirichlet3DE1Sol_def :
    dirichlet3DE1Sol = fun x ↦ 50 * Real.exp (-(1 / 4 : ℝ) * (x 0 + x 1 + x 2)) := rfl

@[simp, grind =]
theorem dirichlet3DE1Sol_apply (x : EuclideanSpace ℝ (Fin 3)) :
    dirichlet3DE1Sol x = 50 * Real.exp (-(1 / 4 : ℝ) * (x 0 + x 1 + x 2)) := rfl

/-- Exact biharmonic forcing term `f = Δ² u` for Example 4.3:
`f(x₁, x₂, x₃) = (225 / 128) exp(-(1/4)(x₁ + x₂ + x₃))`. -/
def dirichlet3DE1Rhs (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (225 / 128 : ℝ) * Real.exp (-(1 / 4 : ℝ) * (x 0 + x 1 + x 2))

theorem dirichlet3DE1Rhs_def :
    dirichlet3DE1Rhs = fun x ↦ (225 / 128 : ℝ) * Real.exp (-(1 / 4 : ℝ) * (x 0 + x 1 + x 2)) := rfl

@[simp, grind =]
theorem dirichlet3DE1Rhs_apply (x : EuclideanSpace ℝ (Fin 3)) :
    dirichlet3DE1Rhs x = (225 / 128 : ℝ) * Real.exp (-(1 / 4 : ℝ) * (x 0 + x 1 + x 2)) := rfl

private lemma iteratedDeriv4_exp (t : ℝ) :
    iteratedDeriv 4 Real.exp t = Real.exp t := by
  have hd : deriv Real.exp = Real.exp := funext fun s ↦ (Real.hasDerivAt_exp s).deriv
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd]

/-- Pointwise biharmonic identity `Δ² u = dirichlet3DE1Rhs` for Example 4.3 across all of `ℝ³`. -/
theorem biharmonic_dirichlet3DE1Sol (x : EuclideanSpace ℝ (Fin 3)) :
    PDE.biharmonic dirichlet3DE1Sol x = dirichlet3DE1Rhs x := by
  let w : EuclideanSpace ℝ (Fin 3) :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-(1 / 4 : ℝ), -(1 / 4 : ℝ), -(1 / 4 : ℝ)]
  have hw_inner : ∀ y : EuclideanSpace ℝ (Fin 3),
      ⟪w, y⟫_ℝ = -(1 / 4 : ℝ) * (y 0 + y 1 + y 2) := by
    intro y
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_three]
    change y 0 * (-(1 / 4 : ℝ)) + y 1 * (-(1 / 4 : ℝ)) + y 2 * (-(1 / 4 : ℝ)) = _
    ring
  have hfun : dirichlet3DE1Sol = fun y ↦ (50 : ℝ) * Real.exp (⟪w, y⟫_ℝ + 0) := by
    funext y
    simp only [dirichlet3DE1Sol_apply, add_zero, hw_inner y]
  have hnorm : (∑ i : Fin 3, (w i) ^ 2) = 3 / 16 := by
    simp only [Fin.sum_univ_three]
    change (-(1 / 4 : ℝ)) ^ 2 + (-(1 / 4 : ℝ)) ^ 2 + (-(1 / 4 : ℝ)) ^ 2 = 3 / 16
    norm_num
  rw [hfun, biharmonic_const_mul_at 50 (contDiffAt_ridgeAtom Real.contDiff_exp.contDiffAt),
    biharmonic_ridgeAtom Real.contDiff_exp.contDiffAt, iteratedDeriv4_exp, hnorm, add_zero,
    hw_inner x]
  simp only [dirichlet3DE1Rhs_apply]
  ring

end Example43

/-! ### Example 4.4: 2D Radial-Sine Navier Benchmark -/

section Example44

/-- Exact analytical solution for Example 4.4:
`u(x₁, x₂) = sin(x₁² + x₂²)`. -/
def navier2DE1Sol (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin ((x 0) ^ 2 + (x 1) ^ 2)

theorem navier2DE1Sol_def :
    navier2DE1Sol = fun x ↦ Real.sin ((x 0) ^ 2 + (x 1) ^ 2) := rfl

@[simp, grind =]
theorem navier2DE1Sol_apply (x : EuclideanSpace ℝ (Fin 2)) :
    navier2DE1Sol x = Real.sin ((x 0) ^ 2 + (x 1) ^ 2) := rfl

/-- Exact Laplacian `Δ u` (second-order Navier boundary data) for Example 4.4. -/
def navier2DE1Laplacian (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * Real.cos ((x 0) ^ 2 + (x 1) ^ 2) - 4 * (x 0) ^ 2 * Real.sin ((x 0) ^ 2 + (x 1) ^ 2) +
    2 * Real.cos ((x 0) ^ 2 + (x 1) ^ 2) - 4 * (x 1) ^ 2 * Real.sin ((x 0) ^ 2 + (x 1) ^ 2)

theorem navier2DE1Laplacian_def :
    navier2DE1Laplacian = fun x ↦
      2 * Real.cos ((x 0) ^ 2 + (x 1) ^ 2) - 4 * (x 0) ^ 2 * Real.sin ((x 0) ^ 2 + (x 1) ^ 2) +
        2 * Real.cos ((x 0) ^ 2 + (x 1) ^ 2) -
        4 * (x 1) ^ 2 * Real.sin ((x 0) ^ 2 + (x 1) ^ 2) := rfl

@[simp, grind =]
theorem navier2DE1Laplacian_apply (x : EuclideanSpace ℝ (Fin 2)) :
    navier2DE1Laplacian x =
      2 * Real.cos ((x 0) ^ 2 + (x 1) ^ 2) - 4 * (x 0) ^ 2 * Real.sin ((x 0) ^ 2 + (x 1) ^ 2) +
        2 * Real.cos ((x 0) ^ 2 + (x 1) ^ 2) -
        4 * (x 1) ^ 2 * Real.sin ((x 0) ^ 2 + (x 1) ^ 2) := rfl

/-- Exact biharmonic forcing term `f = Δ² u` for Example 4.4. -/
def navier2DE1Rhs (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  16 * (x 0) ^ 4 * Real.sin ((x 0) ^ 2 + (x 1) ^ 2) +
    16 * (x 1) ^ 4 * Real.sin ((x 0) ^ 2 + (x 1) ^ 2) -
    64 * (x 0) ^ 2 * Real.cos ((x 0) ^ 2 + (x 1) ^ 2) -
    64 * (x 1) ^ 2 * Real.cos ((x 0) ^ 2 + (x 1) ^ 2) +
    32 * (x 0) ^ 2 * (x 1) ^ 2 * Real.sin ((x 0) ^ 2 + (x 1) ^ 2) -
    32 * Real.sin ((x 0) ^ 2 + (x 1) ^ 2)

theorem navier2DE1Rhs_def :
    navier2DE1Rhs = fun x ↦
      16 * (x 0) ^ 4 * Real.sin ((x 0) ^ 2 + (x 1) ^ 2) +
        16 * (x 1) ^ 4 * Real.sin ((x 0) ^ 2 + (x 1) ^ 2) -
        64 * (x 0) ^ 2 * Real.cos ((x 0) ^ 2 + (x 1) ^ 2) -
        64 * (x 1) ^ 2 * Real.cos ((x 0) ^ 2 + (x 1) ^ 2) +
        32 * (x 0) ^ 2 * (x 1) ^ 2 * Real.sin ((x 0) ^ 2 + (x 1) ^ 2) -
        32 * Real.sin ((x 0) ^ 2 + (x 1) ^ 2) := rfl

@[simp, grind =]
theorem navier2DE1Rhs_apply (x : EuclideanSpace ℝ (Fin 2)) :
    navier2DE1Rhs x =
      16 * (x 0) ^ 4 * Real.sin ((x 0) ^ 2 + (x 1) ^ 2) +
        16 * (x 1) ^ 4 * Real.sin ((x 0) ^ 2 + (x 1) ^ 2) -
        64 * (x 0) ^ 2 * Real.cos ((x 0) ^ 2 + (x 1) ^ 2) -
        64 * (x 1) ^ 2 * Real.cos ((x 0) ^ 2 + (x 1) ^ 2) +
        32 * (x 0) ^ 2 * (x 1) ^ 2 * Real.sin ((x 0) ^ 2 + (x 1) ^ 2) -
        32 * Real.sin ((x 0) ^ 2 + (x 1) ^ 2) := rfl

private def sinSq (t : ℝ) : ℝ :=
  Real.sin (t ^ 2)

private def cosSq (t : ℝ) : ℝ :=
  Real.cos (t ^ 2)

private def sinSq'' (t : ℝ) : ℝ :=
  2 * Real.cos (t ^ 2) - 4 * t ^ 2 * Real.sin (t ^ 2)

private def cosSq'' (t : ℝ) : ℝ :=
  -2 * Real.sin (t ^ 2) - 4 * t ^ 2 * Real.cos (t ^ 2)

private def sinSq'''' (t : ℝ) : ℝ :=
  (16 * t ^ 4 - 12) * Real.sin (t ^ 2) - 48 * t ^ 2 * Real.cos (t ^ 2)

private def cosSq'''' (t : ℝ) : ℝ :=
  (16 * t ^ 4 - 12) * Real.cos (t ^ 2) + 48 * t ^ 2 * Real.sin (t ^ 2)

private lemma hasDerivAt_sinSq (t : ℝ) :
    HasDerivAt sinSq (2 * t * Real.cos (t ^ 2)) t :=
  hasDerivAt_of_eq ((Real.hasDerivAt_sin (t ^ 2)).comp t ((hasDerivAt_id t).fun_pow 2)) rfl
    (by simp only [Nat.cast_ofNat, id_eq]; ring)

private lemma hasDerivAt_cosSq (t : ℝ) :
    HasDerivAt cosSq (-2 * t * Real.sin (t ^ 2)) t :=
  hasDerivAt_of_eq ((Real.hasDerivAt_cos (t ^ 2)).comp t ((hasDerivAt_id t).fun_pow 2)) rfl
    (by simp only [Nat.cast_ofNat, id_eq]; ring)

private lemma iteratedDeriv2_sinSq (t : ℝ) :
    iteratedDeriv 2 sinSq t = sinSq'' t := by
  refine iteratedDeriv_two_of_hasDerivAt hasDerivAt_sinSq (fun s ↦ ?_) t
  exact hasDerivAt_of_eq (((hasDerivAt_id s).const_mul 2).mul (hasDerivAt_cosSq s)) rfl
    (by simp only [id_eq, sinSq'', cosSq]; ring)

private lemma iteratedDeriv2_cosSq (t : ℝ) :
    iteratedDeriv 2 cosSq t = cosSq'' t := by
  refine iteratedDeriv_two_of_hasDerivAt hasDerivAt_cosSq (fun s ↦ ?_) t
  exact hasDerivAt_of_eq (((hasDerivAt_id s).const_mul (-2)).mul (hasDerivAt_sinSq s)) rfl
    (by simp only [id_eq, cosSq'', sinSq]; ring)

private lemma iteratedDeriv2_sinSq'' (t : ℝ) :
    iteratedDeriv 2 sinSq'' t = sinSq'''' t := by
  have hf' : ∀ s, HasDerivAt sinSq''
      (-12 * s * Real.sin (s ^ 2) - 8 * s ^ 3 * Real.cos (s ^ 2)) s := fun s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ 2 * Real.cos (u ^ 2))
        (2 * (-2 * s * Real.sin (s ^ 2))) s := (hasDerivAt_cosSq s).const_mul 2
    have h2 : HasDerivAt (fun u : ℝ ↦ 4 * u ^ 2 * Real.sin (u ^ 2))
        (4 * (2 * s) * Real.sin (s ^ 2) + 4 * s ^ 2 * (2 * s * Real.cos (s ^ 2))) s :=
      hasDerivAt_of_eq
        ((((hasDerivAt_id s).fun_pow 2).const_mul 4).mul (hasDerivAt_sinSq s)) rfl
        (by simp only [Nat.cast_ofNat, id_eq, sinSq]; ring)
    exact hasDerivAt_of_eq (h1.sub h2) rfl (by ring)
  refine iteratedDeriv_two_of_hasDerivAt hf' (fun s ↦ ?_) t
  have h1 : HasDerivAt (fun u : ℝ ↦ -12 * u * Real.sin (u ^ 2))
      (-12 * Real.sin (s ^ 2) + (-12 * s) * (2 * s * Real.cos (s ^ 2))) s :=
    hasDerivAt_of_eq (((hasDerivAt_id s).const_mul (-12)).mul (hasDerivAt_sinSq s)) rfl
      (by simp only [id_eq, sinSq]; ring)
  have h2 : HasDerivAt (fun u : ℝ ↦ 8 * u ^ 3 * Real.cos (u ^ 2))
      (8 * (3 * s ^ 2) * Real.cos (s ^ 2) + 8 * s ^ 3 * (-2 * s * Real.sin (s ^ 2))) s :=
    hasDerivAt_of_eq
      ((((hasDerivAt_id s).fun_pow 3).const_mul 8).mul (hasDerivAt_cosSq s)) rfl
      (by simp only [Nat.cast_ofNat, id_eq, cosSq]; ring)
  exact hasDerivAt_of_eq (h1.sub h2) rfl (by simp only [sinSq'''']; ring)

private lemma iteratedDeriv2_cosSq'' (t : ℝ) :
    iteratedDeriv 2 cosSq'' t = cosSq'''' t := by
  have hf' : ∀ s, HasDerivAt cosSq''
      (-12 * s * Real.cos (s ^ 2) + 8 * s ^ 3 * Real.sin (s ^ 2)) s := fun s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -2 * Real.sin (u ^ 2))
        (-2 * (2 * s * Real.cos (s ^ 2))) s := (hasDerivAt_sinSq s).const_mul (-2)
    have h2 : HasDerivAt (fun u : ℝ ↦ 4 * u ^ 2 * Real.cos (u ^ 2))
        (4 * (2 * s) * Real.cos (s ^ 2) + 4 * s ^ 2 * (-2 * s * Real.sin (s ^ 2))) s :=
      hasDerivAt_of_eq
        ((((hasDerivAt_id s).fun_pow 2).const_mul 4).mul (hasDerivAt_cosSq s)) rfl
        (by simp only [Nat.cast_ofNat, id_eq, cosSq]; ring)
    exact hasDerivAt_of_eq (h1.sub h2) rfl (by ring)
  refine iteratedDeriv_two_of_hasDerivAt hf' (fun s ↦ ?_) t
  have h1 : HasDerivAt (fun u : ℝ ↦ -12 * u * Real.cos (u ^ 2))
      (-12 * Real.cos (s ^ 2) + (-12 * s) * (-2 * s * Real.sin (s ^ 2))) s :=
    hasDerivAt_of_eq (((hasDerivAt_id s).const_mul (-12)).mul (hasDerivAt_cosSq s)) rfl
      (by simp only [id_eq, cosSq]; ring)
  have h2 : HasDerivAt (fun u : ℝ ↦ 8 * u ^ 3 * Real.sin (u ^ 2))
      (8 * (3 * s ^ 2) * Real.sin (s ^ 2) + 8 * s ^ 3 * (2 * s * Real.cos (s ^ 2))) s :=
    hasDerivAt_of_eq
      ((((hasDerivAt_id s).fun_pow 3).const_mul 8).mul (hasDerivAt_sinSq s)) rfl
      (by simp only [Nat.cast_ofNat, id_eq, sinSq]; ring)
  exact hasDerivAt_of_eq (h1.add h2) rfl (by simp only [cosSq'''']; ring)

/-- Pointwise Laplacian identity `Δ u = navier2DE1Laplacian` for Example 4.4. -/
theorem laplacian_navier2DE1Sol (x : EuclideanSpace ℝ (Fin 2)) :
    Δ navier2DE1Sol x = navier2DE1Laplacian x := by
  have hs0 : ContDiff ℝ 2 sinSq := by unfold sinSq; fun_prop
  have hc0 : ContDiff ℝ 2 cosSq := by unfold cosSq; fun_prop
  have hcoord : ∀ i : Fin 2, ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hq0 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ sinSq (y 0) * cosSq (y 1)) x :=
    ((hs0.comp ((hcoord 0).of_le le_top)).mul (hc0.comp ((hcoord 1).of_le le_top))).contDiffAt
  have hq1 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ cosSq (y 0) * sinSq (y 1)) x :=
    ((hc0.comp ((hcoord 0).of_le le_top)).mul (hs0.comp ((hcoord 1).of_le le_top))).contDiffAt
  have hsplit : navier2DE1Sol = fun y ↦ sinSq (y 0) * cosSq (y 1) + cosSq (y 0) * sinSq (y 1) := by
    funext y
    simp only [navier2DE1Sol_apply, sinSq, cosSq, Real.sin_add]
  rw [hsplit, laplacian_add_at hq0 hq1]
  simp only [laplacian_prod2 hs0 hc0 x, laplacian_prod2 hc0 hs0 x,
    iteratedDeriv2_sinSq, iteratedDeriv2_cosSq]
  simp only [navier2DE1Laplacian_apply, sinSq, cosSq, sinSq'', cosSq'', Real.sin_add, Real.cos_add]
  ring

/-- Pointwise biharmonic identity `Δ² u = navier2DE1Rhs` for Example 4.4. -/
theorem biharmonic_navier2DE1Sol (x : EuclideanSpace ℝ (Fin 2)) :
    PDE.biharmonic navier2DE1Sol x = navier2DE1Rhs x := by
  have hs0 : ContDiff ℝ 2 sinSq := by unfold sinSq; fun_prop
  have hc0 : ContDiff ℝ 2 cosSq := by unfold cosSq; fun_prop
  have hs2 : ContDiff ℝ 2 sinSq'' := by unfold sinSq''; fun_prop
  have hc2 : ContDiff ℝ 2 cosSq'' := by unfold cosSq''; fun_prop
  have hcoord : ∀ i : Fin 2, ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hΔ : Δ navier2DE1Sol = fun y ↦
      (sinSq'' (y 0) * cosSq (y 1) + cosSq (y 0) * sinSq'' (y 1)) +
        (sinSq (y 0) * cosSq'' (y 1) + cosSq'' (y 0) * sinSq (y 1)) := by
    funext y
    rw [laplacian_navier2DE1Sol y]
    simp only [navier2DE1Laplacian_apply, sinSq, cosSq, sinSq'', cosSq'',
      Real.sin_add, Real.cos_add]
    ring
  have hp1 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      sinSq'' (y 0) * cosSq (y 1)) x :=
    ((hs2.comp ((hcoord 0).of_le le_top)).mul (hc0.comp ((hcoord 1).of_le le_top))).contDiffAt
  have hp2 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      cosSq (y 0) * sinSq'' (y 1)) x :=
    ((hc0.comp ((hcoord 0).of_le le_top)).mul (hs2.comp ((hcoord 1).of_le le_top))).contDiffAt
  have hp3 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      sinSq (y 0) * cosSq'' (y 1)) x :=
    ((hs0.comp ((hcoord 0).of_le le_top)).mul (hc2.comp ((hcoord 1).of_le le_top))).contDiffAt
  have hp4 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      cosSq'' (y 0) * sinSq (y 1)) x :=
    ((hc2.comp ((hcoord 0).of_le le_top)).mul (hs0.comp ((hcoord 1).of_le le_top))).contDiffAt
  rw [PDE.biharmonic_apply, hΔ, laplacian_add_at (hp1.add hp2) (hp3.add hp4),
    laplacian_add_at hp1 hp2, laplacian_add_at hp3 hp4]
  simp only [laplacian_prod2 hs2 hc0 x, laplacian_prod2 hc0 hs2 x,
    laplacian_prod2 hs0 hc2 x, laplacian_prod2 hc2 hs0 x,
    iteratedDeriv2_sinSq, iteratedDeriv2_cosSq, iteratedDeriv2_sinSq'', iteratedDeriv2_cosSq'']
  simp only [navier2DE1Rhs_apply, sinSq, cosSq, sinSq'', cosSq'', sinSq'''', cosSq'''',
    Real.sin_add, Real.cos_add]
  ring

/-- `navier2DE1Sol` solves the biharmonic Navier boundary value problem on
`[x₁min, x₁max] × [x₂min, x₂max]` with forcing `navier2DE1Rhs`, Dirichlet trace `navier2DE1Sol`,
and Laplacian trace `navier2DE1Laplacian`. -/
theorem solvesBiharmonicNavier_navier2DE1Sol (x₁min x₁max x₂min x₂max : ℝ) :
    let a : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x₁min, x₂min]
    let b : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x₁max, x₂max]
    SolvesBiharmonicNavier (interior (PDE.euclideanBox a b))
      navier2DE1Rhs navier2DE1Sol navier2DE1Laplacian navier2DE1Sol :=
  ⟨fun x _ ↦ biharmonic_navier2DE1Sol x, fun x _ ↦ ⟨rfl, laplacian_navier2DE1Sol x⟩⟩

end Example44

/-! ### Example 4.5: 2D Harmonic-Biharmonic Navier Benchmark -/

section Example45

/-- Exact analytical solution for Example 4.5:
`u(x₁, x₂) = exp(x₁) sin(x₂)`. -/
def navier2DE2Sol (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (x 0) * Real.sin (x 1)

theorem navier2DE2Sol_def :
    navier2DE2Sol = fun x ↦ Real.exp (x 0) * Real.sin (x 1) := rfl

@[simp, grind =]
theorem navier2DE2Sol_apply (x : EuclideanSpace ℝ (Fin 2)) :
    navier2DE2Sol x = Real.exp (x 0) * Real.sin (x 1) := rfl

private lemma iteratedDeriv2_exp (t : ℝ) :
    iteratedDeriv 2 Real.exp t = Real.exp t :=
  iteratedDeriv_two_of_hasDerivAt Real.hasDerivAt_exp Real.hasDerivAt_exp t

/-- Pointwise harmonicity `Δ u = 0` for Example 4.5. -/
theorem laplacian_navier2DE2Sol (x : EuclideanSpace ℝ (Fin 2)) :
    Δ navier2DE2Sol x = 0 := by
  change Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (y 0) * Real.sin (y 1)) x = 0
  rw [laplacian_prod2 Real.contDiff_exp Real.contDiff_sin x, iteratedDeriv2_exp, iteratedDeriv2_sin]
  ring

/-- Pointwise biharmonicity `Δ² u = 0` for Example 4.5. -/
theorem biharmonic_navier2DE2Sol (x : EuclideanSpace ℝ (Fin 2)) :
    PDE.biharmonic navier2DE2Sol x = 0 :=
  PDE.IsBiharmonicOn.of_laplacian_eq_zero isOpen_univ
    (fun y _ ↦ laplacian_navier2DE2Sol y) x trivial

end Example45

/-! ### Example 4.6: 3D Product-Sine Navier Benchmark on Shells -/

section Example46

/-- Exact analytical solution for Example 4.6:
`u(x₁, x₂, x₃) = sin(π x₁) sin(π x₂) sin(π x₃)`. -/
def navier3DE1Sol (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) * Real.sin (Real.pi * x 2)

theorem navier3DE1Sol_def :
    navier3DE1Sol = fun x ↦
      Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) * Real.sin (Real.pi * x 2) := rfl

@[simp, grind =]
theorem navier3DE1Sol_apply (x : EuclideanSpace ℝ (Fin 3)) :
    navier3DE1Sol x =
      Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) * Real.sin (Real.pi * x 2) := rfl

/-- Exact Laplacian `Δ u` (second-order Navier boundary data) for Example 4.6:
`k(x₁, x₂, x₃) = -3 π² sin(π x₁) sin(π x₂) sin(π x₃)`. -/
def navier3DE1Laplacian (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -3 * Real.pi ^ 2 *
    (Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) * Real.sin (Real.pi * x 2))

theorem navier3DE1Laplacian_def :
    navier3DE1Laplacian = fun x ↦
      -3 * Real.pi ^ 2 *
        (Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) * Real.sin (Real.pi * x 2)) := rfl

@[simp, grind =]
theorem navier3DE1Laplacian_apply (x : EuclideanSpace ℝ (Fin 3)) :
    navier3DE1Laplacian x =
      -3 * Real.pi ^ 2 *
        (Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) * Real.sin (Real.pi * x 2)) := rfl

/-- Exact biharmonic forcing term `f = Δ² u` for Example 4.6:
`f(x₁, x₂, x₃) = 9 π⁴ sin(π x₁) sin(π x₂) sin(π x₃)`. -/
def navier3DE1Rhs (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  9 * Real.pi ^ 4 *
    (Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) * Real.sin (Real.pi * x 2))

theorem navier3DE1Rhs_def :
    navier3DE1Rhs = fun x ↦
      9 * Real.pi ^ 4 *
        (Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) * Real.sin (Real.pi * x 2)) := rfl

@[simp, grind =]
theorem navier3DE1Rhs_apply (x : EuclideanSpace ℝ (Fin 3)) :
    navier3DE1Rhs x =
      9 * Real.pi ^ 4 *
        (Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) * Real.sin (Real.pi * x 2)) := rfl

private def sinPi (t : ℝ) : ℝ :=
  Real.sin (Real.pi * t)

private lemma iteratedDeriv2_sinPi (t : ℝ) :
    iteratedDeriv 2 sinPi t = -Real.pi ^ 2 * sinPi t := by
  have hf' : ∀ s, HasDerivAt sinPi (Real.pi * Real.cos (Real.pi * s)) s := fun s ↦
    hasDerivAt_of_eq
      ((Real.hasDerivAt_sin (Real.pi * s)).comp s ((hasDerivAt_id s).const_mul Real.pi))
      rfl (by ring)
  have hf'' : ∀ s, HasDerivAt (fun u : ℝ ↦ Real.pi * Real.cos (Real.pi * u))
      (-Real.pi ^ 2 * sinPi s) s := fun s ↦ by
    have hc : HasDerivAt (fun u : ℝ ↦ Real.cos (Real.pi * u))
        (-Real.sin (Real.pi * s) * Real.pi) s :=
      hasDerivAt_of_eq ((Real.hasDerivAt_cos (Real.pi * s)).comp s
        ((hasDerivAt_id s).const_mul Real.pi)) rfl (by ring)
    exact hasDerivAt_of_eq (hc.const_mul Real.pi) rfl (by simp only [sinPi]; ring)
  exact iteratedDeriv_two_of_hasDerivAt hf' hf'' t

/-- Pointwise Laplacian identity `Δ u = navier3DE1Laplacian` for Example 4.6. -/
theorem laplacian_navier3DE1Sol (x : EuclideanSpace ℝ (Fin 3)) :
    Δ navier3DE1Sol x = navier3DE1Laplacian x := by
  have hsinPi : ContDiff ℝ 2 sinPi := by unfold sinPi; fun_prop
  change Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ sinPi (y 0) * sinPi (y 1) * sinPi (y 2)) x = _
  simp only [laplacian_prod3 hsinPi hsinPi hsinPi x, iteratedDeriv2_sinPi]
  simp only [navier3DE1Laplacian_apply, sinPi]
  ring

/-- Pointwise biharmonic identity `Δ² u = navier3DE1Rhs` for Example 4.6. -/
theorem biharmonic_navier3DE1Sol (x : EuclideanSpace ℝ (Fin 3)) :
    PDE.biharmonic navier3DE1Sol x = navier3DE1Rhs x := by
  have hsinPi : ContDiff ℝ 2 sinPi := by unfold sinPi; fun_prop
  have hcoord : ∀ i : Fin 3, ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hΔ : Δ navier3DE1Sol = fun y ↦ (-3 * Real.pi ^ 2) * navier3DE1Sol y := by
    funext y
    rw [laplacian_navier3DE1Sol y, navier3DE1Laplacian_apply, navier3DE1Sol_apply]
  have hu_cd : ContDiffAt ℝ 2 navier3DE1Sol x :=
    (((hsinPi.comp ((hcoord 0).of_le le_top)).mul (hsinPi.comp ((hcoord 1).of_le le_top))).mul
      (hsinPi.comp ((hcoord 2).of_le le_top))).contDiffAt
  rw [PDE.biharmonic_apply, hΔ, laplacian_const_mul_at (-3 * Real.pi ^ 2) hu_cd,
    laplacian_navier3DE1Sol x]
  simp only [navier3DE1Laplacian_apply, navier3DE1Rhs_apply]
  ring

/-- `navier3DE1Sol` solves the biharmonic Navier boundary value problem on the spherical shell
`{x : EuclideanSpace ℝ (Fin 3) | r₁ < ‖x‖ ∧ ‖x‖ < r₂}` for any `0 < r₁` and `r₁ < r₂`. -/
theorem solvesBiharmonicNavier_navier3DE1Sol (r₁ r₂ : ℝ) :
    SolvesBiharmonicNavier {x : EuclideanSpace ℝ (Fin 3) | r₁ < ‖x‖ ∧ ‖x‖ < r₂}
      navier3DE1Rhs navier3DE1Sol navier3DE1Laplacian navier3DE1Sol :=
  ⟨fun x _ ↦ biharmonic_navier3DE1Sol x, fun x _ ↦ ⟨rfl, laplacian_navier3DE1Sol x⟩⟩

end Example46

end Papers.arxiv_2310_13947
