module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Castillo-Felisola, Bastian Grez, Jose
   Perdiguero, Aureliano Skirzewski, "Inflationary scenarios in an effective polynomial affine
   model of gravity", arXiv:2312.07312 (v1), https://arxiv.org/abs/2312.07312. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07312.VacuumParallel

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Vacuum Cosmological Solutions with Harmonic Curvature (`sec:codazzi-R`)

Formalization of Section 3.1.3 (`sec:codazzi-R`, `aff_inflation.tex:432-463`) of *Inflationary
scenarios in an effective polynomial affine model of gravity* (`arXiv:2312.07312v1`) under standard
Lean axioms: harmonic curvature equivalence `eq:harmonic-curvature`, complete constant-`h₀`
classification, explicit proper Codazzi (`M_iii(R) \ M_ii(R)`) witness on `ℝ × S³`, and the FRW
reduction `eq:harmonic-curvature-a`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_2312_07312

/-! ### Private Calculus Helpers -/

private lemma contDiffAt_two_derivs {a : ℝ → ℝ} {t : ℝ} (ha : ContDiffAt ℝ 2 a t) :
    HasDerivAt a (deriv a t) t ∧ HasDerivAt (deriv a) (deriv (deriv a) t) t ∧
      ContinuousAt a t := by
  have hd0 := ha.differentiableAt (by simp)
  have hd1 := (ha.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  exact ⟨hd0.hasDerivAt, hd1.hasDerivAt, hd0.continuousAt⟩

private lemma contDiffAt_three_derivs {a : ℝ → ℝ} {t : ℝ} (ha : ContDiffAt ℝ 3 a t) :
    HasDerivAt a (deriv a t) t ∧ HasDerivAt (deriv a) (deriv (deriv a) t) t ∧
      HasDerivAt (deriv (deriv a)) (deriv (deriv (deriv a)) t) t ∧ ContinuousAt a t := by
  obtain ⟨h0, h1, hc⟩ := contDiffAt_two_derivs (ha.of_le (by norm_num))
  have hd2 := ((ha.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
    (by norm_num)).differentiableAt (by simp)
  exact ⟨h0, h1, hd2.hasDerivAt, hc⟩

private lemma frw_h_g_derivs {a : ℝ → ℝ} {t : ℝ} (ha : ContDiffAt ℝ 3 a t) (ha_ne : a t ≠ 0) :
    deriv (fun s ↦ deriv a s / a s) t =
        (deriv (deriv a) t * a t - deriv a t ^ 2) / a t ^ 2 ∧
      deriv (fun s ↦ deriv (fun r ↦ deriv a r / a r) s) t +
          2 * (deriv a t / a t) * deriv (fun s ↦ deriv a s / a s) t =
        deriv (fun s ↦ deriv (deriv a) s / a s) t ∧
      deriv (fun s ↦ a s * deriv a s) t = deriv a t ^ 2 + a t * deriv (deriv a) t ∧
      deriv (deriv (fun s ↦ a s * deriv a s)) t =
        3 * deriv a t * deriv (deriv a) t + a t * deriv (deriv (deriv a)) t := by
  obtain ⟨h0, h1, h2, hc⟩ := contDiffAt_three_derivs ha
  have hdiv : HasDerivAt (fun s ↦ deriv a s / a s)
      ((deriv (deriv a) t * a t - deriv a t * deriv a t) / a t ^ 2) t := h1.fun_div h0 ha_ne
  have hmul : HasDerivAt (fun s ↦ a s * deriv a s)
      (deriv a t * deriv a t + a t * deriv (deriv a) t) t := h0.fun_mul h1
  have ha_ev : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 3 a s := ha.eventually (by simp)
  have hdh_ev : deriv (fun s ↦ deriv a s / a s) =ᶠ[𝓝 t]
      fun s ↦ deriv (deriv a) s / a s - (deriv a s / a s) ^ 2 := by
    filter_upwards [ha_ev, hc.eventually_ne ha_ne] with s hs_cd hs_ne
    obtain ⟨hs0, hs1, _, _⟩ := contDiffAt_three_derivs hs_cd
    rw [(hs1.fun_div hs0 hs_ne).deriv]; field_simp [hs_ne]
  have hdg_ev : deriv (fun s ↦ a s * deriv a s) =ᶠ[𝓝 t]
      fun s ↦ deriv a s ^ 2 + a s * deriv (deriv a) s := by
    filter_upwards [ha_ev] with s hs_cd
    obtain ⟨hs0, hs1, _, _⟩ := contDiffAt_three_derivs hs_cd
    rw [(hs0.fun_mul hs1).deriv]; ring
  have hd_sub : HasDerivAt (fun s ↦ deriv (deriv a) s / a s - (deriv a s / a s) ^ 2)
      ((deriv (deriv (deriv a)) t * a t - deriv (deriv a) t * deriv a t) / a t ^ 2 -
        2 * (deriv a t / a t) ^ 1 * deriv (fun s ↦ deriv a s / a s) t) t := by
    convert (h2.fun_div h0 ha_ne).fun_sub (hdiv.pow 2) using 1
    rw [hdiv.deriv]; norm_num
  have hd_g2 : HasDerivAt (fun s ↦ deriv a s ^ 2 + a s * deriv (deriv a) s)
      (2 * deriv a t ^ 1 * deriv (deriv a) t +
        (deriv a t * deriv (deriv a) t + a t * deriv (deriv (deriv a)) t)) t := by
    convert (h1.pow 2).fun_add (h0.fun_mul h2)
  refine ⟨by rw [hdiv.deriv]; ring, ?_, by rw [hmul.deriv]; ring, ?_⟩
  · rw [hdh_ev.deriv_eq, hd_sub.deriv, hdiv.deriv, (h2.fun_div h0 ha_ne).deriv]
    field_simp [ha_ne]; ring
  · rw [hdg_ev.deriv_eq, hd_g2.deriv]; ring

private lemma deriv_mul_sinh (c k t₀ : ℝ) :
    deriv (fun s ↦ c * Real.sinh (k * (s - t₀))) =
      fun s ↦ c * k * Real.cosh (k * (s - t₀)) := funext fun s ↦
  HasDerivAt.deriv (by
    convert (((Real.hasDerivAt_sinh (k * (s - t₀))).comp s
      (((hasDerivAt_id' s).sub_const t₀).const_mul k)).const_mul c) using 1
    · ext y; simp only [Function.comp_def]
    · ring)

private lemma deriv_mul_cosh (c k t₀ : ℝ) :
    deriv (fun s ↦ c * Real.cosh (k * (s - t₀))) =
      fun s ↦ c * k * Real.sinh (k * (s - t₀)) := funext fun s ↦
  HasDerivAt.deriv (by
    convert (((Real.hasDerivAt_cosh (k * (s - t₀))).comp s
      (((hasDerivAt_id' s).sub_const t₀).const_mul k)).const_mul c) using 1
    · ext y; simp only [Function.comp_def]
    · ring)

/-! ### Harmonic Curvature (`sec:codazzi-R`, `aff_inflation.tex:432-463`) -/

section HarmonicCurvature

/-- Harmonic curvature / Codazzi-Ricci field equation (`eq:harmonic-curvature`,
`aff_inflation.tex:436`): `4 g h² + 2 κ h + 2 g h' - g'' = 0`. -/
def harmonicCurvatureODE (κ : ℝ) (g h : ℝ → ℝ) (t : ℝ) : Prop :=
  4 * g t * h t ^ 2 + 2 * κ * h t + 2 * g t * deriv h t - deriv (deriv g) t = 0

theorem harmonicCurvatureODE_def :
    harmonicCurvatureODE = fun κ g h t ↦
      4 * g t * h t ^ 2 + 2 * κ * h t + 2 * g t * deriv h t - deriv (deriv g) t = 0 := by rfl

@[simp, grind =]
theorem harmonicCurvatureODE_iff (κ : ℝ) (g h : ℝ → ℝ) (t : ℝ) :
    harmonicCurvatureODE κ g h t ↔
      4 * g t * h t ^ 2 + 2 * κ * h t + 2 * g t * deriv h t - deriv (deriv g) t = 0 := by rfl

/-- **Global harmonic-curvature equivalence (`sec:codazzi-R`)**: the Ricci tensor of
`cosmologicalConn 0 g h` is Codazzi iff `harmonicCurvatureODE κ g h t` holds for all `t`. -/
theorem isCodazziBilin_cosmologicalConn_ricci_iff_harmonicCurvatureODE
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
    [Nonempty S] [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)]
    {g h : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {κ : ℝ} (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ (y : S) (u v : TangentSpace I y),
      (leviCivitaConnection I S).ricciTensor y u v = 2 * κ * inner ℝ u v) :
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := I) (S := S)
      (f := 0) contDiff_const hg hh
    IsCodazziBilin (cosmologicalConn (I := I) (S := S) 0 g h)
        (fun p ↦ ((cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor
          p).toContinuousBilinearMap) ↔
      ∀ t, harmonicCurvatureODE κ g h t := by
  intro _
  simpa only [harmonicCurvatureODE_iff] using
    isCodazziBilin_cosmologicalConn_ricci_iff hg hh hdim hRic

/-- Any solution of `parallelRicciODEs` satisfies `harmonicCurvatureODE` (Eq. 16 + Eq. 17). -/
theorem harmonicCurvatureODE_of_parallelRicciODEs {κ : ℝ} {g h : ℝ → ℝ} {t : ℝ}
    (hpar : parallelRicciODEs κ g h t) : harmonicCurvatureODE κ g h t := by
  rw [parallelRicciODEs_iff] at hpar; rw [harmonicCurvatureODE_iff]
  linarith [hpar.2.1, hpar.2.2]

/-- **General constant-`h₀` harmonic curvature solution (`aff_inflation.tex:441` Case (i))**:
for `h₀ ≠ 0`, `g(t) = A cosh(2 h₀ t) + B sinh(2 h₀ t) - κ / (2 h₀)` solves
`harmonicCurvatureODE κ g (fun _ ↦ h₀)` globally on `ℝ`. -/
theorem harmonicCurvatureODE_const_h_sol (κ A B : ℝ) {h₀ : ℝ} (hh₀ : h₀ ≠ 0) (t : ℝ) :
    harmonicCurvatureODE κ
      (fun s ↦ A * Real.cosh (2 * h₀ * s) + B * Real.sinh (2 * h₀ * s) - κ / (2 * h₀))
      (fun _ ↦ h₀) t := by
  let g1 : ℝ → ℝ := fun s ↦ A * Real.cosh (2 * h₀ * s)
  let g2 : ℝ → ℝ := fun s ↦ B * Real.sinh (2 * h₀ * s)
  let g : ℝ → ℝ := fun s ↦ g1 s + g2 s - κ / (2 * h₀)
  have hg1_d : Differentiable ℝ g1 := by fun_prop
  have hg2_d : Differentiable ℝ g2 := by fun_prop
  have hdg : deriv g = fun s ↦
      2 * h₀ * A * Real.sinh (2 * h₀ * s) + 2 * h₀ * B * Real.cosh (2 * h₀ * s) :=
    funext fun s ↦ by
      have h0 : g = fun r ↦ g1 r + g2 r - κ / (2 * h₀) := rfl
      have h1 : deriv g1 s = 2 * h₀ * A * Real.sinh (2 * h₀ * s) := by
        simp [g1, mul_comm, mul_assoc]
      have h2 : deriv g2 s = 2 * h₀ * B * Real.cosh (2 * h₀ * s) := by
        simp [g2, mul_comm, mul_assoc]
      rw [h0, deriv_sub_const, ((hg1_d s).hasDerivAt.fun_add (hg2_d s).hasDerivAt).deriv, h1, h2]
  have hd2g : deriv (deriv g) t =
      4 * h₀ ^ 2 * A * Real.cosh (2 * h₀ * t) + 4 * h₀ ^ 2 * B * Real.sinh (2 * h₀ * t) := by
    have hd1 : DifferentiableAt ℝ (fun s ↦ 2 * h₀ * A * Real.sinh (2 * h₀ * s)) t := by fun_prop
    have hd2 : DifferentiableAt ℝ (fun s ↦ 2 * h₀ * B * Real.cosh (2 * h₀ * s)) t := by fun_prop
    have k1 : deriv (fun s ↦ 2 * h₀ * A * Real.sinh (2 * h₀ * s)) t =
        4 * h₀ ^ 2 * A * Real.cosh (2 * h₀ * t) := by
      have h := congrFun (deriv_mul_sinh (2 * h₀ * A) (2 * h₀) 0) t
      simp only [sub_zero] at h; rw [h]; ring
    have k2 : deriv (fun s ↦ 2 * h₀ * B * Real.cosh (2 * h₀ * s)) t =
        4 * h₀ ^ 2 * B * Real.sinh (2 * h₀ * t) := by
      have h := congrFun (deriv_mul_cosh (2 * h₀ * B) (2 * h₀) 0) t
      simp only [sub_zero] at h; rw [h]; ring
    rw [hdg, (hd1.hasDerivAt.fun_add hd2.hasDerivAt).deriv, k1, k2]
  change harmonicCurvatureODE κ g (fun _ ↦ h₀) t
  rw [harmonicCurvatureODE_iff, deriv_const, hd2g]; dsimp only [g, g1, g2]
  field_simp [hh₀]; ring

/-- **Complete classification for constant `h = h₀ ≠ 0` harmonic curvature**: every global `C^2`
solution has the form `A cosh(2 h₀ t) + B sinh(2 h₀ t) - κ / (2 h₀)`. -/
theorem harmonicCurvatureODE_const_h_classify (κ : ℝ) {h₀ : ℝ} (hh₀ : h₀ ≠ 0)
    {g : ℝ → ℝ} (hg₁ : Differentiable ℝ g) (hg₂ : Differentiable ℝ (deriv g))
    (hsol : ∀ t, harmonicCurvatureODE κ g (fun _ ↦ h₀) t) :
    ∃ A B : ℝ, ∀ t,
      g t = A * Real.cosh (2 * h₀ * t) + B * Real.sinh (2 * h₀ * t) - κ / (2 * h₀) := by
  let y : ℝ → ℝ := fun t ↦ g t + κ / (2 * h₀)
  have hy₁ : Differentiable ℝ y := hg₁.add_const _
  have hdy : deriv y = deriv g := funext fun t ↦ by simp [y]
  have hy₂ : Differentiable ℝ (deriv y) := hdy ▸ hg₂
  have hy_ode : ∀ t, deriv (deriv y) t = 4 * h₀ ^ 2 * y t := fun t ↦ by
    have h := (harmonicCurvatureODE_iff κ g (fun _ ↦ h₀) t).mp (hsol t)
    rw [deriv_const, mul_zero, add_zero] at h
    rw [hdy]; dsimp only [y]; field_simp [hh₀]; linarith
  let u₁ : ℝ → ℝ := fun t ↦ (deriv y t + 2 * h₀ * y t) * Real.exp (-(2 * h₀ * t))
  let u₂ : ℝ → ℝ := fun t ↦ (deriv y t - 2 * h₀ * y t) * Real.exp (2 * h₀ * t)
  have hu₁_const : ∀ t, u₁ t = u₁ 0 := fun t ↦ is_const_of_deriv_eq_zero (by fun_prop) (fun s ↦ by
    have hd : HasDerivAt u₁
        ((deriv (deriv y) s + 2 * h₀ * deriv y s) * Real.exp (-(2 * h₀ * s)) +
          (deriv y s + 2 * h₀ * y s) * (Real.exp (-(2 * h₀ * s)) * -(2 * h₀))) s := by
      convert ((hy₂ s).hasDerivAt.fun_add ((hy₁ s).hasDerivAt.const_mul (2 * h₀))).fun_mul
        ((Real.hasDerivAt_exp (-(2 * h₀ * s))).comp s
          (((hasDerivAt_id' s).const_mul (2 * h₀)).fun_neg)) using 1
      · ext i; simp only [u₁, Function.comp_def]
      · simp only [Function.comp_def]; ring
    rw [hd.deriv, hy_ode s]; ring) t 0
  have hu₂_const : ∀ t, u₂ t = u₂ 0 := fun t ↦ is_const_of_deriv_eq_zero (by fun_prop) (fun s ↦ by
    have hd : HasDerivAt u₂
        ((deriv (deriv y) s - 2 * h₀ * deriv y s) * Real.exp (2 * h₀ * s) +
          (deriv y s - 2 * h₀ * y s) * (Real.exp (2 * h₀ * s) * (2 * h₀))) s := by
      convert ((hy₂ s).hasDerivAt.fun_sub ((hy₁ s).hasDerivAt.const_mul (2 * h₀))).fun_mul
        ((Real.hasDerivAt_exp (2 * h₀ * s)).comp s
          ((hasDerivAt_id' s).const_mul (2 * h₀))) using 1
      · ext i; simp only [u₂, Function.comp_def]
      · simp only [Function.comp_def]; ring
    rw [hd.deriv, hy_ode s]; ring) t 0
  refine ⟨(u₁ 0 - u₂ 0) / (4 * h₀), (u₁ 0 + u₂ 0) / (4 * h₀), fun t ↦ ?_⟩
  have he1 : deriv y t + 2 * h₀ * y t = u₁ 0 * Real.exp (2 * h₀ * t) := by
    have h := congrArg (· * Real.exp (2 * h₀ * t)) (hu₁_const t)
    dsimp only [u₁] at h
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
  have he2 : deriv y t - 2 * h₀ * y t = u₂ 0 * Real.exp (-(2 * h₀ * t)) := by
    have h := congrArg (· * Real.exp (-(2 * h₀ * t))) (hu₂_const t)
    dsimp only [u₂] at h
    rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h
  have hp : Real.cosh (2 * h₀ * t) + Real.sinh (2 * h₀ * t) = Real.exp (2 * h₀ * t) := by
    rw [add_comm]; exact Real.sinh_add_cosh _
  have hm : Real.cosh (2 * h₀ * t) - Real.sinh (2 * h₀ * t) = Real.exp (-(2 * h₀ * t)) := by
    rw [sub_eq_add_neg, ← Real.cosh_neg (2 * h₀ * t), ← Real.sinh_neg (2 * h₀ * t), add_comm]
    exact Real.sinh_add_cosh (-(2 * h₀ * t))
  have h4 : 4 * h₀ * y t = u₁ 0 * (Real.cosh (2 * h₀ * t) + Real.sinh (2 * h₀ * t)) -
      u₂ 0 * (Real.cosh (2 * h₀ * t) - Real.sinh (2 * h₀ * t)) := by rw [hp, hm]; linarith
  have h4ne : (4 : ℝ) ≠ 0 := by norm_num
  have hy_val : y t = ((u₁ 0 - u₂ 0) / (4 * h₀)) * Real.cosh (2 * h₀ * t) +
      ((u₁ 0 + u₂ 0) / (4 * h₀)) * Real.sinh (2 * h₀ * t) := by
    apply mul_left_cancel₀ (mul_ne_zero h4ne hh₀)
    calc 4 * h₀ * y t
        = u₁ 0 * (Real.cosh (2 * h₀ * t) + Real.sinh (2 * h₀ * t)) -
            u₂ 0 * (Real.cosh (2 * h₀ * t) - Real.sinh (2 * h₀ * t)) := h4
      _ = 4 * h₀ * (((u₁ 0 - u₂ 0) / (4 * h₀)) * Real.cosh (2 * h₀ * t) +
            ((u₁ 0 + u₂ 0) / (4 * h₀)) * Real.sinh (2 * h₀ * t)) := by
          field_simp [h4ne, hh₀]; ring
  dsimp only [y] at hy_val; linarith

/-- **Explicit proper Codazzi witness (`∈ M_iii(R) \ M_ii(R)`)**: `κ = 1, h(t) = 1, g(t) = -1/2`
solves `harmonicCurvatureODE` globally while violating `parallelRicciODEs` at every `t`. -/
theorem harmonicCurvatureODE_proper_witness (t : ℝ) :
    harmonicCurvatureODE 1 (fun _ ↦ (-1 / 2 : ℝ)) (fun _ ↦ (1 : ℝ)) t := by
  simp only [harmonicCurvatureODE_iff, deriv_const, show deriv (fun _ : ℝ ↦ (-1 / 2 : ℝ)) =
    fun _ ↦ 0 from funext fun s ↦ deriv_const s _]
  norm_num

theorem not_parallelRicciODEs_proper_witness (t : ℝ) :
    ¬ parallelRicciODEs 1 (fun _ ↦ (-1 / 2 : ℝ)) (fun _ ↦ (1 : ℝ)) t := by
  intro hpar
  have h16 := ((parallelRicciODEs_iff 1 (fun _ ↦ (-1 / 2 : ℝ)) (fun _ ↦ (1 : ℝ)) t).mp hpar).2.1
  rw [deriv_const, deriv_const] at h16; norm_num at h16

/-- **Concrete proper Codazzi Ricci manifold witness on `ℝ × S³` (`κ = 1`)**:
`(cosmologicalConn 0 (-1/2) 1).ricciTensor` is Codazzi, not parallel, and nonvanishing. -/
theorem proper_codazzi_ricci_sphere3 :
    let S₃ := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let _ : IsManifold (𝓡 3) ∞ S₃ := IsManifold.of_le (m := ∞) le_top
    let _ : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun y : S₃ ↦ TangentSpace (𝓡 3) y) := IsContMDiffRiemannianBundle.of_le le_top
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := 𝓡 3) (S := S₃)
      (f := 0) (g := fun _ ↦ (-1 / 2 : ℝ)) (h := fun _ ↦ 1)
      contDiff_const contDiff_const contDiff_const
    IsCodazziBilin (cosmologicalConn (I := 𝓡 3) (S := S₃) 0 (fun _ ↦ (-1 / 2 : ℝ)) (fun _ ↦ 1))
        (fun p ↦ ((cosmologicalConn (I := 𝓡 3) (S := S₃) 0 (fun _ ↦ (-1 / 2 : ℝ))
          (fun _ ↦ 1)).ricciTensor p).toContinuousBilinearMap) ∧
      ¬ IsParallelBilin (cosmologicalConn (I := 𝓡 3) (S := S₃) 0 (fun _ ↦ (-1 / 2 : ℝ))
          (fun _ ↦ 1))
        (fun p ↦ ((cosmologicalConn (I := 𝓡 3) (S := S₃) 0 (fun _ ↦ (-1 / 2 : ℝ))
          (fun _ ↦ 1)).ricciTensor p).toContinuousBilinearMap) ∧
      (cosmologicalConn (I := 𝓡 3) (S := S₃) 0 (fun _ ↦ (-1 / 2 : ℝ))
        (fun _ ↦ 1)).ricciTensor ≠ 0 := by
  intro S₃ _ _ _ _
  have _ := sphere3_nonempty
  have hnot_par : ¬ IsParallelBilin (cosmologicalConn (I := 𝓡 3) (S := S₃) 0
      (fun _ ↦ (-1 / 2 : ℝ)) (fun _ ↦ 1)) (fun p ↦ ((cosmologicalConn (I := 𝓡 3) (S := S₃) 0
        (fun _ ↦ (-1 / 2 : ℝ)) (fun _ ↦ 1)).ricciTensor p).toContinuousBilinearMap) := by
    intro hpar
    exact not_parallelRicciODEs_proper_witness 0 ((isParallelBilin_cosmologicalConn_ricci_iff
      contDiff_const contDiff_const sphere3_finrank sphere3_ricciTensor).mp hpar 0)
  exact ⟨(isCodazziBilin_cosmologicalConn_ricci_iff_harmonicCurvatureODE
      contDiff_const contDiff_const sphere3_finrank sphere3_ricciTensor).mpr
      harmonicCurvatureODE_proper_witness,
    hnot_par, fun hz ↦ hnot_par (isParallelBilin_of_eq_zero (by rw [hz]; rfl))⟩

/-- FRW harmonic curvature ODE (`eq:harmonic-curvature-a`, `aff_inflation.tex:453`):
`2 a' (κ + a'²) / a - a' a'' - a a''' = 0`. -/
def frwHarmonicCurvatureODE (κ : ℝ) (a : ℝ → ℝ) (t : ℝ) : Prop :=
  2 * deriv a t * (κ + deriv a t ^ 2) / a t -
    deriv a t * deriv (deriv a) t - a t * deriv (deriv (deriv a)) t = 0

theorem frwHarmonicCurvatureODE_def :
    frwHarmonicCurvatureODE = fun κ a t ↦
      2 * deriv a t * (κ + deriv a t ^ 2) / a t -
        deriv a t * deriv (deriv a) t - a t * deriv (deriv (deriv a)) t = 0 := by rfl

@[simp, grind =]
theorem frwHarmonicCurvatureODE_iff (κ : ℝ) (a : ℝ → ℝ) (t : ℝ) :
    frwHarmonicCurvatureODE κ a t ↔
      2 * deriv a t * (κ + deriv a t ^ 2) / a t -
        deriv a t * deriv (deriv a) t - a t * deriv (deriv (deriv a)) t = 0 := by rfl

/-- **FRW harmonic curvature reduction (`eq:harmonic-curvature-a`, `aff_inflation.tex:451-455`)**:
for `C^3` nonvanishing `a`, `harmonicCurvatureODE` for `g = a a'`, `h = a' / a` holds iff
`frwHarmonicCurvatureODE` holds. -/
theorem harmonicCurvatureODE_frw_iff {κ : ℝ} {a : ℝ → ℝ} {t : ℝ}
    (ha : ContDiffAt ℝ 3 a t) (ha_ne : a t ≠ 0) :
    harmonicCurvatureODE κ (fun s ↦ a s * deriv a s) (fun s ↦ deriv a s / a s) t ↔
      frwHarmonicCurvatureODE κ a t := by
  obtain ⟨hdh, _, _, hd2g⟩ := frw_h_g_derivs ha ha_ne
  simp only [harmonicCurvatureODE_iff, frwHarmonicCurvatureODE_iff]
  rw [hdh, hd2g]
  have heq : 4 * (a t * deriv a t) * (deriv a t / a t) ^ 2 + 2 * κ * (deriv a t / a t) +
      2 * (a t * deriv a t) * ((deriv (deriv a) t * a t - deriv a t ^ 2) / a t ^ 2) -
      (3 * deriv a t * deriv (deriv a) t + a t * deriv (deriv (deriv a)) t) =
      2 * deriv a t * (κ + deriv a t ^ 2) / a t -
        deriv a t * deriv (deriv a) t - a t * deriv (deriv (deriv a)) t := by
    field_simp [ha_ne]; ring
  rw [heq]

/-- **Global FRW Codazzi/harmonic-curvature equivalence**: for smooth nonvanishing `a`, the
Ricci tensor of the FRW Levi-Civita connection `cosmologicalConn 0 (a a') (a' / a)` is Codazzi
iff `frwHarmonicCurvatureODE κ a t` holds for all `t`. -/
theorem isCodazziBilin_frwMetric_ricci_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
    [Nonempty S] [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)]
    {κ : ℝ} (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ (y : S) (u v : TangentSpace I y),
      (leviCivitaConnection I S).ricciTensor y u v = 2 * κ * inner ℝ u v)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_ne : ∀ t, a t ≠ 0) :
    let g : ℝ → ℝ := fun s ↦ a s * deriv a s
    let h : ℝ → ℝ := fun s ↦ deriv a s / a s
    let hg : ContDiff ℝ ∞ g := ha.mul (ha.deriv' (n := ∞))
    let hh : ContDiff ℝ ∞ h := (ha.deriv' (n := ∞)).div ha ha_ne
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := I) (S := S)
      (f := 0) contDiff_const hg hh
    IsCodazziBilin (cosmologicalConn (I := I) (S := S) 0 g h)
        (fun p ↦ ((cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor
          p).toContinuousBilinearMap) ↔
      ∀ t, frwHarmonicCurvatureODE κ a t := by
  intro g h hg hh _
  exact (isCodazziBilin_cosmologicalConn_ricci_iff_harmonicCurvatureODE hg hh hdim hRic).trans
    (forall_congr' fun t ↦
      harmonicCurvatureODE_frw_iff ((ha.of_le (by simp)).contDiffAt) (ha_ne t))

end HarmonicCurvature

end Papers.arxiv_2312_07312
