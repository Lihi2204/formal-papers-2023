module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Kumar, "Pseudorandomness of the
   Schr\"odinger map equation", arXiv:2311.01611 (v1), https://arxiv.org/abs/2311.01611.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01611.HasimotoTransform

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Frenet-Serret Polar Hasimoto Form, Circular Helix Realization, and Galilean Invariance

This module formalizes the classical curvature-torsion polar Hasimoto transformation
$\psi(s, t) = \kappa(s, t) \exp(i \theta(s, t))$ for smooth Frenet-Serret frames solving the
Euclidean Schrödinger map equation, the explicit unit-speed circular helix realization, an explicit
counterexample to the omitted imaginary unit in `\label{eq:NLS-hyp}`, and Galilean boost
invariance of the cubic nonlinear Schrödinger equation with rational-time spatial shifts under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.01611».hasimoto_euclidean_frenet`
* `Papers.«arxiv-2311.01611».circularHelix_frenet_hasimoto`
* `Papers.«arxiv-2311.01611».erratum_hasimoto_missing_I_counterexample`
* `Papers.«arxiv-2311.01611».galileanWave`, `Papers.«arxiv-2311.01611».galileanWave_def`,
  `Papers.«arxiv-2311.01611».norm_galileanWave`,
  `Papers.«arxiv-2311.01611».galileanWave_zero`,
  `Papers.«arxiv-2311.01611».galileanWave_add`,
  `Papers.«arxiv-2311.01611».IsCubicNLS.galileanWave`,
  `Papers.«arxiv-2311.01611».galilean_rational_time_shift`

## Source correspondence

* `PseduorandomSME.tex` (`arXiv:2311.01611v1`), Sections 1--2: curvature-torsion polar Hasimoto
  transformation, explicit circular helix realization, Galilean boost invariance, and rational-time
  spatial shifts.
-/

public section

namespace Papers.arxiv_2311_01611

open scoped Matrix

private lemma hasDerivAt_ofReal_complex {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ ↦ (f τ : ℂ)) (f' : ℂ) t :=
  hf.ofReal_comp

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ x : ℝ}
    (h₀ : HasDerivAt f₀ d₀ x) (h₁ : HasDerivAt f₁ d₁ x) (h₂ : HasDerivAt f₂ d₂ x) :
    HasDerivAt (fun τ ↦ (![f₀ τ, f₁ τ, f₂ τ] : Fin 3 → ℝ)) ![d₀, d₁, d₂] x := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa using h₀
  · simpa using h₁
  · simpa using h₂

private lemma euclidCross_frenet {T n b : Fin 3 → ℝ}
    (hT : T ⬝ᵥ T = 1) (hn : n ⬝ᵥ n = 1) (hb : b ⬝ᵥ b = 1)
    (hTn : T ⬝ᵥ n = 0) (hTb : T ⬝ᵥ b = 0) (hnb : n ⬝ᵥ b = 0)
    (hdet : euclidTripleProduct T n b = 1) :
    T ⨯₃ n = b ∧ T ⨯₃ b = -n := by
  have hnf := isOrientedOrthonormalFrame_of_euclidFrame hT hn hb hTn hTb hnb hdet
  rw [VortexFilament.isOrientedOrthonormalFrame_iff] at hnf
  have hre : VortexFilament.reVec
      (VortexFilament.ofRealVec n + Complex.I • VortexFilament.ofRealVec b) = n := by
    ext i; simp [VortexFilament.reVec_apply, VortexFilament.ofRealVec_apply]
  have him : VortexFilament.imVec
      (VortexFilament.ofRealVec n + Complex.I • VortexFilament.ofRealVec b) = b := by
    ext i; simp [VortexFilament.imVec_apply, VortexFilament.ofRealVec_apply]
  rw [hre, him] at hnf
  exact ⟨hnf.2.1, hnf.2.2⟩

/-! ### Curvature-torsion polar Hasimoto form, circular helix realization, and erratum witness -/

/-- **Hasimoto transformation (Euclidean Frenet-Serret polar form)**: Given a smooth right-handed
orthonormal Frenet-Serret frame $(T, n, b)$ solving `IsEuclideanSME T` with curvature $\kappa$,
torsion $\tau$, torsion primitive $\theta$ ($\partial_s \theta = \tau$), commuting mixed partial
derivatives on $(T, n, b, \theta)$, and boundary gauge relation
$(\partial_t n(0, t)) \cdot b(0, t) - \partial_t \theta(0, t) = -(\kappa(0, t)^2 + A(t)) / 2$,
rotating $(n, b)$ by $-\theta(s, t)$ yields a parallel frame whose polar filament wave
`hasimotoWave κ θ` solves `IsCubicNLS 1 A (hasimotoWave κ θ)`. -/
theorem hasimoto_euclidean_frenet {T n b : ℝ → ℝ → Fin 3 → ℝ} {κ τ θ : ℝ → ℝ → ℝ} {A : ℝ → ℝ}
    (hSME : IsEuclideanSME T)
    (hT : ∀ s t, T s t ⬝ᵥ T s t = 1)
    (hn : ∀ s t, n s t ⬝ᵥ n s t = 1)
    (hb : ∀ s t, b s t ⬝ᵥ b s t = 1)
    (hTn : ∀ s t, T s t ⬝ᵥ n s t = 0)
    (hTb : ∀ s t, T s t ⬝ᵥ b s t = 0)
    (hnb : ∀ s t, n s t ⬝ᵥ b s t = 0)
    (hdet : ∀ s t, euclidTripleProduct (T s t) (n s t) (b s t) = 1)
    (hn_dt : ∀ s t, DifferentiableAt ℝ (n s) t)
    (hb_dt : ∀ s t, DifferentiableAt ℝ (b s) t)
    (hn_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ n u t) s)
    (hb_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ b u t) s)
    (hn_ts : ∀ s t, DifferentiableAt ℝ (fun u ↦ deriv (n u) t) s)
    (hb_ts : ∀ s t, DifferentiableAt ℝ (fun u ↦ deriv (b u) t) s)
    (hκ_dt : ∀ s t, DifferentiableAt ℝ (κ s) t)
    (hτ_dt : ∀ s t, DifferentiableAt ℝ (τ s) t)
    (hθ_dt : ∀ s t, DifferentiableAt ℝ (θ s) t)
    (hκ_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ κ u t) s)
    (hτ_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ τ u t) s)
    (hθ_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ θ u t) s)
    (hκ_dss : ∀ s t, DifferentiableAt ℝ (fun u ↦ deriv (fun v ↦ κ v t) u) s)
    (hθ_ts : ∀ s t, DifferentiableAt ℝ (fun u ↦ deriv (θ u) t) s)
    (hTs : ∀ s t, deriv (fun u ↦ T u t) s = κ s t • n s t)
    (hns : ∀ s t, deriv (fun u ↦ n u t) s = -(κ s t) • T s t + τ s t • b s t)
    (hbs : ∀ s t, deriv (fun u ↦ b u t) s = -(τ s t) • n s t)
    (hθs : ∀ s t, deriv (fun u ↦ θ u t) s = τ s t)
    (hcommT : ∀ s t, deriv (fun τ' ↦ deriv (fun u ↦ T u τ') s) t =
      deriv (fun u ↦ deriv (T u) t) s)
    (hcommn : ∀ s t, deriv (fun τ' ↦ deriv (fun u ↦ n u τ') s) t =
      deriv (fun u ↦ deriv (n u) t) s)
    (hcommb : ∀ s t, deriv (fun τ' ↦ deriv (fun u ↦ b u τ') s) t =
      deriv (fun u ↦ deriv (b u) t) s)
    (hcommθ : ∀ s t, deriv (fun τ' ↦ deriv (fun u ↦ θ u τ') s) t =
      deriv (fun u ↦ deriv (θ u) t) s)
    (hA : ∀ t, deriv (n 0) t ⬝ᵥ b 0 t - deriv (θ 0) t = -(κ 0 t ^ 2 + A t) / 2) :
    IsCubicNLS 1 A (hasimotoWave κ θ) := by
  rcases (isEuclideanSME_def T).mp hSME with ⟨hT_dt, _, _, _⟩
  let e₁ : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦ Real.cos (θ s t) • n s t - Real.sin (θ s t) • b s t
  let e₂ : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦ Real.sin (θ s t) • n s t + Real.cos (θ s t) • b s t
  let α : ℝ → ℝ → ℝ := fun s t ↦ κ s t * Real.cos (θ s t)
  let β : ℝ → ℝ → ℝ := fun s t ↦ κ s t * Real.sin (θ s t)
  let γ : ℝ → ℝ → ℝ := fun s t ↦ deriv (n s) t ⬝ᵥ b s t - deriv (θ s) t
  have hθ_hd_s : ∀ s t, HasDerivAt (fun u ↦ θ u t) (τ s t) s :=
    fun s t ↦ hθs s t ▸ (hθ_ds s t).hasDerivAt
  have he₁_hd_t : ∀ s t, HasDerivAt (e₁ s)
      (-(deriv (θ s) t) • e₂ s t + Real.cos (θ s t) • deriv (n s) t -
        Real.sin (θ s t) • deriv (b s) t) t := fun s t ↦ by
    refine ((((hθ_dt s t).hasDerivAt.cos).smul (hn_dt s t).hasDerivAt).sub
      (((hθ_dt s t).hasDerivAt.sin).smul (hb_dt s t).hasDerivAt)).congr_deriv ?_
    ext j; simp only [e₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have he₂_hd_t : ∀ s t, DifferentiableAt ℝ (e₂ s) t := fun s t ↦
    ((((hθ_dt s t).hasDerivAt.sin).smul (hn_dt s t).hasDerivAt).add
      (((hθ_dt s t).hasDerivAt.cos).smul (hb_dt s t).hasDerivAt)).differentiableAt
  have he₁_hd_s : ∀ s t, HasDerivAt (fun u ↦ e₁ u t) (-(α s t) • T s t) s := fun s t ↦ by
    refine ((((hθ_hd_s s t).cos).smul (hn_ds s t).hasDerivAt).sub
      (((hθ_hd_s s t).sin).smul (hb_ds s t).hasDerivAt)).congr_deriv ?_
    rw [hns s t, hbs s t]
    ext j; simp only [α, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have he₂_hd_s : ∀ s t, HasDerivAt (fun u ↦ e₂ u t) (-(β s t) • T s t) s := fun s t ↦ by
    refine ((((hθ_hd_s s t).sin).smul (hn_ds s t).hasDerivAt).add
      (((hθ_hd_s s t).cos).smul (hb_ds s t).hasDerivAt)).congr_deriv ?_
    rw [hns s t, hbs s t]
    ext j; simp only [β, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hα_hd_s : ∀ s t, HasDerivAt (fun u ↦ α u t)
      (deriv (fun v ↦ κ v t) s * Real.cos (θ s t) - κ s t * τ s t * Real.sin (θ s t)) s :=
    fun s t ↦ (((hκ_ds s t).hasDerivAt.mul (hθ_hd_s s t).cos).congr_deriv (by ring))
  have hβ_hd_s : ∀ s t, HasDerivAt (fun u ↦ β u t)
      (deriv (fun v ↦ κ v t) s * Real.sin (θ s t) + κ s t * τ s t * Real.cos (θ s t)) s :=
    fun s t ↦ (((hκ_ds s t).hasDerivAt.mul (hθ_hd_s s t).sin).congr_deriv (by ring))
  have hα_dss : ∀ s t, DifferentiableAt ℝ (fun u ↦ deriv (fun v ↦ α v t) u) s := fun s t ↦ by
    have heq : (fun u ↦ deriv (fun v ↦ α v t) u) = fun u ↦
        deriv (fun v ↦ κ v t) u * Real.cos (θ u t) - κ u t * τ u t * Real.sin (θ u t) :=
      funext fun u ↦ (hα_hd_s u t).deriv
    rw [heq]
    exact (((hκ_dss s t).mul (hθ_ds s t).cos).sub
      (((hκ_ds s t).mul (hτ_ds s t)).mul (hθ_ds s t).sin))
  have hβ_dss : ∀ s t, DifferentiableAt ℝ (fun u ↦ deriv (fun v ↦ β v t) u) s := fun s t ↦ by
    have heq : (fun u ↦ deriv (fun v ↦ β v t) u) = fun u ↦
        deriv (fun v ↦ κ v t) u * Real.sin (θ u t) + κ u t * τ u t * Real.cos (θ u t) :=
      funext fun u ↦ (hβ_hd_s u t).deriv
    rw [heq]
    exact (((hκ_dss s t).mul (hθ_ds s t).sin).add
      (((hκ_ds s t).mul (hτ_ds s t)).mul (hθ_ds s t).cos))
  have he₂_norm : ∀ s t, e₂ s t ⬝ᵥ e₂ s t = 1 := fun s t ↦ by
    dsimp only [e₂]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hn s t, hb s t, hnb s t, dotProduct_comm (b s t) (n s t)]
    nlinarith [Real.sin_sq_add_cos_sq (θ s t)]
  have hγ_eq : ∀ s t, γ s t = deriv (e₁ s) t ⬝ᵥ e₂ s t := fun s t ↦ by
    have hnt_n : deriv (n s) t ⬝ᵥ n s t = 0 := by
      have h0 : deriv (fun τ' ↦ n s τ' ⬝ᵥ n s τ') t = 0 := by simp only [hn, deriv_const]
      rw [(hasDerivAt_dotProduct_fin3 (hn_dt s t).hasDerivAt (hn_dt s t).hasDerivAt).deriv,
        dotProduct_comm (n s t) (deriv (n s) t)] at h0
      linarith
    have hbt_b : deriv (b s) t ⬝ᵥ b s t = 0 := by
      have h0 : deriv (fun τ' ↦ b s τ' ⬝ᵥ b s τ') t = 0 := by simp only [hb, deriv_const]
      rw [(hasDerivAt_dotProduct_fin3 (hb_dt s t).hasDerivAt (hb_dt s t).hasDerivAt).deriv,
        dotProduct_comm (b s t) (deriv (b s) t)] at h0
      linarith
    have hbt_n : deriv (b s) t ⬝ᵥ n s t = -(deriv (n s) t ⬝ᵥ b s t) := by
      have h0 : deriv (fun τ' ↦ n s τ' ⬝ᵥ b s τ') t = 0 := by simp only [hnb, deriv_const]
      rw [(hasDerivAt_dotProduct_fin3 (hn_dt s t).hasDerivAt (hb_dt s t).hasDerivAt).deriv,
        dotProduct_comm (n s t) (deriv (b s) t)] at h0
      linarith
    rw [(he₁_hd_t s t).deriv]
    simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, he₂_norm s t]
    dsimp only [e₂, γ]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hnt_n, hbt_b, hbt_n]
    linear_combination -(deriv (n s) t ⬝ᵥ b s t) * Real.cos_sq_add_sin_sq (θ s t)
  have hcomme₁ : ∀ s t, deriv (fun τ' ↦ deriv (fun u ↦ e₁ u τ') s) t =
      deriv (fun u ↦ deriv (e₁ u) t) s := fun s t ↦ by
    have hL : deriv (fun τ' ↦ deriv (fun u ↦ e₁ u τ') s) t =
        -(deriv (κ s) t * Real.cos (θ s t) - κ s t * deriv (θ s) t * Real.sin (θ s t)) • T s t -
          (κ s t * Real.cos (θ s t)) • deriv (T s) t := by
      have heq : (fun τ' ↦ deriv (fun u ↦ e₁ u τ') s) = fun τ' ↦ -(α s τ') • T s τ' :=
        funext fun τ' ↦ (he₁_hd_s s τ').deriv
      rw [heq]
      have hdαt : HasDerivAt (α s)
          (deriv (κ s) t * Real.cos (θ s t) - κ s t * deriv (θ s) t * Real.sin (θ s t)) t :=
        (((hκ_dt s t).hasDerivAt.mul (hθ_dt s t).hasDerivAt.cos).congr_deriv (by ring))
      have hder := ((hdαt.neg).smul (hT_dt s t).hasDerivAt).deriv
      change deriv (fun τ' ↦ -(α s τ') • T s τ') t = _ at hder
      rw [hder]; ext j
      simp only [α, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
    have hθ_st : deriv (fun u ↦ deriv (θ u) t) s = deriv (τ s) t := by
      rw [← hcommθ s t, show (fun τ' ↦ deriv (fun u ↦ θ u τ') s) = τ s from funext (hθs s)]
    have hn_st : deriv (fun u ↦ deriv (n u) t) s =
        -(deriv (κ s) t) • T s t - κ s t • deriv (T s) t +
          deriv (τ s) t • b s t + τ s t • deriv (b s) t := by
      rw [← hcommn s t, show (fun τ' ↦ deriv (fun u ↦ n u τ') s) =
        fun τ' ↦ -(κ s τ') • T s τ' + τ s τ' • b s τ' from funext (hns s)]
      have hder := ((((hκ_dt s t).hasDerivAt.neg).smul (hT_dt s t).hasDerivAt).add
        ((hτ_dt s t).hasDerivAt.smul (hb_dt s t).hasDerivAt)).deriv
      change deriv (fun τ' ↦ -(κ s τ') • T s τ' + τ s τ' • b s τ') t = _ at hder
      rw [hder]; ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
    have hb_st : deriv (fun u ↦ deriv (b u) t) s =
        -(deriv (τ s) t) • n s t - τ s t • deriv (n s) t := by
      rw [← hcommb s t, show (fun τ' ↦ deriv (fun u ↦ b u τ') s) =
        fun τ' ↦ -(τ s τ') • n s τ' from funext (hbs s)]
      have hder := (((hτ_dt s t).hasDerivAt.neg).smul (hn_dt s t).hasDerivAt).deriv
      change deriv (fun τ' ↦ -(τ s τ') • n s τ') t = _ at hder
      rw [hder]; ext j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
    have heqR : (fun u ↦ deriv (e₁ u) t) = fun u ↦
        -(deriv (θ u) t) • e₂ u t + Real.cos (θ u t) • deriv (n u) t -
          Real.sin (θ u t) • deriv (b u) t := funext fun u ↦ (he₁_hd_t u t).deriv
    rw [hL, heqR]
    have hderR := (((((hθ_ts s t).hasDerivAt.neg).smul (he₂_hd_s s t)).add
      ((hθ_hd_s s t).cos.smul (hn_ts s t).hasDerivAt)).sub
      ((hθ_hd_s s t).sin.smul (hb_ts s t).hasDerivAt)).deriv
    change deriv (fun u ↦ -(deriv (θ u) t) • e₂ u t + Real.cos (θ u t) • deriv (n u) t -
      Real.sin (θ u t) • deriv (b u) t) s = _ at hderR
    rw [hderR, hθ_st, hn_st, hb_st]
    ext j
    simp only [e₂, β, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have hmain := hasimoto_euclidean (T := T) (e₁ := e₁) (e₂ := e₂) (α := α) (β := β) (γ := γ)
    (A := A) hSME hT
    (fun s t ↦ by
      dsimp only [e₁]
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hn s t, hb s t, hnb s t, dotProduct_comm (b s t) (n s t)]
      nlinarith [Real.sin_sq_add_cos_sq (θ s t)])
    he₂_norm
    (fun s t ↦ by
      dsimp only [e₁]
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, hTn s t, hTb s t]; ring)
    (fun s t ↦ by
      dsimp only [e₂]
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hTn s t, hTb s t]; ring)
    (fun s t ↦ by
      dsimp only [e₁, e₂]
      simp only [sub_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hn s t, hb s t, hnb s t, dotProduct_comm (b s t) (n s t)]; ring)
    (fun s t ↦ by
      have hc := euclidCross_frenet (hT s t) (hn s t) (hb s t) (hTn s t) (hTb s t)
        (hnb s t) (hdet s t)
      rw [euclidTripleProduct_def]
      have hTe₁_cross : T s t ⨯₃ e₁ s t = e₂ s t := by
        dsimp only [e₁, e₂]
        rw [map_sub, map_smul, map_smul, hc.1, hc.2]
        ext j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
      rw [hTe₁_cross, he₂_norm s t])
    (fun s t ↦ (he₁_hd_t s t).differentiableAt) he₂_hd_t
    (fun s t ↦ (he₁_hd_s s t).differentiableAt) (fun s t ↦ (he₂_hd_s s t).differentiableAt)
    (fun s t ↦ (hκ_dt s t).mul (hθ_dt s t).cos) (fun s t ↦ (hκ_dt s t).mul (hθ_dt s t).sin)
    (fun s t ↦ (hα_hd_s s t).differentiableAt) (fun s t ↦ (hβ_hd_s s t).differentiableAt)
    hα_dss hβ_dss
    (fun s t ↦ ((hasDerivAt_dotProduct_fin3 (hn_ts s t).hasDerivAt
      (hb_ds s t).hasDerivAt).differentiableAt).sub (hθ_ts s t))
    (fun s t ↦ by
      rw [hTs s t]; ext j
      simp only [α, β, e₁, e₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      calc κ s t * n s t j
          = κ s t * (Real.cos (θ s t) ^ 2 + Real.sin (θ s t) ^ 2) * n s t j := by
              rw [Real.cos_sq_add_sin_sq, mul_one]
        _ = κ s t * Real.cos (θ s t) *
              (Real.cos (θ s t) * n s t j - Real.sin (θ s t) * b s t j) +
            κ s t * Real.sin (θ s t) *
              (Real.sin (θ s t) * n s t j + Real.cos (θ s t) * b s t j) := by ring)
    (fun s t ↦ (he₁_hd_s s t).deriv) (fun s t ↦ (he₂_hd_s s t).deriv)
    hcommT hcomme₁ hγ_eq
    (fun t ↦ by
      dsimp only [γ, α, β]
      have hsq : (κ 0 t * Real.cos (θ 0 t)) ^ 2 + (κ 0 t * Real.sin (θ 0 t)) ^ 2 = κ 0 t ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq (θ 0 t)]
      rw [hsq, hA t])
  convert hmain using 1
  ext s t; exact hasimotoWave_eq_cos_add_I_sin κ θ s t

/-- Explicit Frenet-Serret realization of `hasimoto_euclidean_frenet` along the unit-speed
translating-rotating circular helix $X(s, t) = (a \cos(s - b t), a \sin(s - b t), b s + a^2 t)$
($a^2 + b^2 = 1$) from `circularHelix_isEuclideanVFE`. -/
theorem circularHelix_frenet_hasimoto {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (A₀ : ℝ) :
    IsCubicNLS 1 (fun _ ↦ A₀)
      (hasimotoWave (fun _ _ ↦ a) (fun s t ↦ b * s + (-b ^ 2 + (a ^ 2 + A₀) / 2) * t)) := by
  let T : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦
    ![-a * Real.sin (s - b * t), a * Real.cos (s - b * t), b]
  let n : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦ ![-Real.cos (s - b * t), -Real.sin (s - b * t), 0]
  let bvec : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦
    ![b * Real.sin (s - b * t), -b * Real.cos (s - b * t), a]
  let ω : ℝ := -b ^ 2 + (a ^ 2 + A₀) / 2
  let θ : ℝ → ℝ → ℝ := fun s t ↦ b * s + ω * t
  have hph_s : ∀ s t, HasDerivAt (fun u : ℝ ↦ u - b * t) 1 s :=
    fun s t ↦ by simpa using (hasDerivAt_id' s).sub_const (b * t)
  have hph_t : ∀ s t, HasDerivAt (fun τ' : ℝ ↦ s - b * τ') (-b) t := fun s t ↦ by
    have hmul : HasDerivAt (fun τ' : ℝ ↦ b * τ') b t := by
      simpa using (hasDerivAt_id' t).const_mul b
    simpa using (hasDerivAt_const t s).fun_sub hmul
  have hT_eq : (fun s t ↦ deriv (fun u ↦
      (![a * Real.cos (u - b * t), a * Real.sin (u - b * t), b * u + a ^ 2 * t] : Fin 3 → ℝ)) s) =
      T := by
    ext s t i
    have hd : HasDerivAt (fun u : ℝ ↦
        (![a * Real.cos (u - b * t), a * Real.sin (u - b * t), b * u + a ^ 2 * t] : Fin 3 → ℝ))
        (T s t) s :=
      hasDerivAt_vec3 (((hph_s s t).cos.const_mul a).congr_deriv (by ring))
        (((hph_s s t).sin.const_mul a).congr_deriv (by ring))
        ((((hasDerivAt_id' s).const_mul b).add_const (a ^ 2 * t)).congr_deriv (by ring))
    rw [hd.deriv]
  have hSME : IsEuclideanSME T := hT_eq ▸ (circularHelix_isEuclideanVFE a b).tangent_isEuclideanSME
  have hT_hd_s : ∀ s t, HasDerivAt (fun u ↦ T u t) (a • n s t) s := fun s t ↦ by
    refine (hasDerivAt_vec3 ((hph_s s t).sin.const_mul (-a))
      ((hph_s s t).cos.const_mul a) (hasDerivAt_const s (b : ℝ))).congr_deriv ?_
    ext i; fin_cases i <;> simp [n]
  have hT_hd_t : ∀ s t, HasDerivAt (T s)
      ![a * b * Real.cos (s - b * t), a * b * Real.sin (s - b * t), 0] t := fun s t ↦ by
    refine (hasDerivAt_vec3 ((hph_t s t).sin.const_mul (-a))
      ((hph_t s t).cos.const_mul a) (hasDerivAt_const t (b : ℝ))).congr_deriv ?_
    ext i; fin_cases i <;> simp <;> ring
  have hn_hd_s : ∀ s t, HasDerivAt (fun u ↦ n u t) (-a • T s t + b • bvec s t) s := fun s t ↦ by
    refine (hasDerivAt_vec3 ((hph_s s t).cos.neg)
      ((hph_s s t).sin.neg) (hasDerivAt_const s (0 : ℝ))).congr_deriv ?_
    ext i; fin_cases i
    · simp [T, bvec]; linear_combination -Real.sin (s - b * t) * hab
    · simp [T, bvec]; linear_combination Real.cos (s - b * t) * hab
    · simp [T, bvec]; ring
  have hn_hd_t : ∀ s t, HasDerivAt (n s)
      ![-b * Real.sin (s - b * t), b * Real.cos (s - b * t), 0] t := fun s t ↦ by
    refine (hasDerivAt_vec3 ((hph_t s t).cos.neg)
      ((hph_t s t).sin.neg) (hasDerivAt_const t (0 : ℝ))).congr_deriv ?_
    ext i; fin_cases i <;> simp <;> ring
  have hb_hd_s : ∀ s t, HasDerivAt (fun u ↦ bvec u t) (-b • n s t) s := fun s t ↦ by
    refine (hasDerivAt_vec3 ((hph_s s t).sin.const_mul b)
      ((hph_s s t).cos.const_mul (-b)) (hasDerivAt_const s (a : ℝ))).congr_deriv ?_
    ext i; fin_cases i <;> simp [n]
  have hb_hd_t : ∀ s t, HasDerivAt (bvec s)
      ![-(b ^ 2) * Real.cos (s - b * t), -(b ^ 2) * Real.sin (s - b * t), 0] t := fun s t ↦ by
    refine (hasDerivAt_vec3 ((hph_t s t).sin.const_mul b)
      ((hph_t s t).cos.const_mul (-b)) (hasDerivAt_const t (a : ℝ))).congr_deriv ?_
    ext i; fin_cases i <;> simp <;> ring
  have hθ_hd_s : ∀ s t, HasDerivAt (fun u ↦ θ u t) b s :=
    fun s t ↦ by simpa [θ] using ((hasDerivAt_id' s).const_mul b).add_const (ω * t)
  have hθ_hd_t : ∀ s t, HasDerivAt (θ s) ω t :=
    fun s t ↦ by simpa [θ] using ((hasDerivAt_id' t).const_mul ω).const_add (b * s)
  exact hasimoto_euclidean_frenet (T := T) (n := n) (b := bvec)
    (κ := fun _ _ ↦ a) (τ := fun _ _ ↦ b) (θ := θ) (A := fun _ ↦ A₀) hSME
    (fun s t ↦ by
      rw [Matrix.vec3_dotProduct]; simp [T]; nlinarith [hab, Real.sin_sq_add_cos_sq (s - b * t)])
    (fun s t ↦ by
      rw [Matrix.vec3_dotProduct]; simp [n]; nlinarith [Real.sin_sq_add_cos_sq (s - b * t)])
    (fun s t ↦ by
      rw [Matrix.vec3_dotProduct]; simp [bvec]
      nlinarith [hab, Real.sin_sq_add_cos_sq (s - b * t)])
    (fun s t ↦ by rw [Matrix.vec3_dotProduct]; simp [T, n]; ring)
    (fun s t ↦ by
      rw [Matrix.vec3_dotProduct]; simp [T, bvec]
      linear_combination -(a * b) * Real.sin_sq_add_cos_sq (s - b * t))
    (fun s t ↦ by rw [Matrix.vec3_dotProduct]; simp [n, bvec]; ring)
    (fun s t ↦ by
      rw [euclidTripleProduct_def, cross_apply, Matrix.vec3_dotProduct]; simp [T, n, bvec]
      nlinarith [hab, Real.sin_sq_add_cos_sq (s - b * t)])
    (fun s t ↦ (hn_hd_t s t).differentiableAt)
    (fun s t ↦ (hb_hd_t s t).differentiableAt)
    (fun s t ↦ (hn_hd_s s t).differentiableAt)
    (fun s t ↦ (hb_hd_s s t).differentiableAt)
    (fun s t ↦ by
      have heq : (fun u ↦ deriv (n u) t) =
          fun u ↦ ![-b * Real.sin (u - b * t), b * Real.cos (u - b * t), 0] :=
        funext fun u ↦ (hn_hd_t u t).deriv
      rw [heq]
      exact (hasDerivAt_vec3 ((hph_s s t).sin.const_mul (-b))
        ((hph_s s t).cos.const_mul b) (hasDerivAt_const s (0 : ℝ))).differentiableAt)
    (fun s t ↦ by
      have heq : (fun u ↦ deriv (bvec u) t) =
          fun u ↦ ![-(b ^ 2) * Real.cos (u - b * t), -(b ^ 2) * Real.sin (u - b * t), 0] :=
        funext fun u ↦ (hb_hd_t u t).deriv
      rw [heq]
      exact (hasDerivAt_vec3 ((hph_s s t).cos.const_mul (-(b ^ 2)))
        ((hph_s s t).sin.const_mul (-(b ^ 2))) (hasDerivAt_const s (0 : ℝ))).differentiableAt)
    (fun _ _ ↦ differentiableAt_const a) (fun _ _ ↦ differentiableAt_const b)
    (fun s t ↦ (hθ_hd_t s t).differentiableAt)
    (fun _ _ ↦ differentiableAt_const a) (fun _ _ ↦ differentiableAt_const b)
    (fun s t ↦ (hθ_hd_s s t).differentiableAt)
    (fun _ _ ↦ by simp [differentiableAt_const])
    (fun s t ↦ by
      have heq : (fun u ↦ deriv (θ u) t) = fun _ ↦ ω := funext fun u ↦ (hθ_hd_t u t).deriv
      rw [heq]; exact differentiableAt_const ω)
    (fun s t ↦ (hT_hd_s s t).deriv) (fun s t ↦ (hn_hd_s s t).deriv)
    (fun s t ↦ (hb_hd_s s t).deriv) (fun s t ↦ (hθ_hd_s s t).deriv)
    (fun s t ↦ by
      have h1 : (fun τ' ↦ deriv (fun u ↦ T u τ') s) = fun τ' ↦ a • n s τ' :=
        funext fun τ' ↦ (hT_hd_s s τ').deriv
      have h2 : (fun u ↦ deriv (T u) t) =
          fun u ↦ ![a * b * Real.cos (u - b * t), a * b * Real.sin (u - b * t), 0] :=
        funext fun u ↦ (hT_hd_t u t).deriv
      rw [h1, h2]
      have hL := ((hn_hd_t s t).const_smul a).deriv
      have hR := (hasDerivAt_vec3 ((hph_s s t).cos.const_mul (a * b))
        ((hph_s s t).sin.const_mul (a * b)) (hasDerivAt_const s (0 : ℝ))).deriv
      change deriv (fun τ' ↦ a • n s τ') t = _ at hL
      rw [hL, hR]; ext i; fin_cases i <;> simp <;> ring)
    (fun s t ↦ by
      have h1 : (fun τ' ↦ deriv (fun u ↦ n u τ') s) = fun τ' ↦ -a • T s τ' + b • bvec s τ' :=
        funext fun τ' ↦ (hn_hd_s s τ').deriv
      have h2 : (fun u ↦ deriv (n u) t) =
          fun u ↦ ![-b * Real.sin (u - b * t), b * Real.cos (u - b * t), 0] :=
        funext fun u ↦ (hn_hd_t u t).deriv
      rw [h1, h2]
      have hL := (((hT_hd_t s t).const_smul (-a)).add ((hb_hd_t s t).const_smul b)).deriv
      have hR := (hasDerivAt_vec3 ((hph_s s t).sin.const_mul (-b))
        ((hph_s s t).cos.const_mul b) (hasDerivAt_const s (0 : ℝ))).deriv
      change deriv (fun τ' ↦ -a • T s τ' + b • bvec s τ') t = _ at hL
      rw [hL, hR]; ext i; fin_cases i
      · simp; linear_combination -(b * Real.cos (s - b * t)) * hab
      · simp; linear_combination -(b * Real.sin (s - b * t)) * hab
      · simp)
    (fun s t ↦ by
      have h1 : (fun τ' ↦ deriv (fun u ↦ bvec u τ') s) = fun τ' ↦ -b • n s τ' :=
        funext fun τ' ↦ (hb_hd_s s τ').deriv
      have h2 : (fun u ↦ deriv (bvec u) t) =
          fun u ↦ ![-(b ^ 2) * Real.cos (u - b * t), -(b ^ 2) * Real.sin (u - b * t), 0] :=
        funext fun u ↦ (hb_hd_t u t).deriv
      rw [h1, h2]
      have hL := ((hn_hd_t s t).const_smul (-b)).deriv
      have hR := (hasDerivAt_vec3 ((hph_s s t).cos.const_mul (-(b ^ 2)))
        ((hph_s s t).sin.const_mul (-(b ^ 2))) (hasDerivAt_const s (0 : ℝ))).deriv
      change deriv (fun τ' ↦ -b • n s τ') t = _ at hL
      rw [hL, hR]; ext i; fin_cases i <;> simp <;> ring)
    (fun s t ↦ by
      have h1 : (fun τ' ↦ deriv (fun u ↦ θ u τ') s) = fun _ ↦ b :=
        funext fun τ' ↦ (hθ_hd_s s τ').deriv
      have h2 : (fun u ↦ deriv (θ u) t) = fun _ ↦ ω := funext fun u ↦ (hθ_hd_t u t).deriv
      rw [h1, h2]; simp)
    (fun t ↦ by
      rw [(hn_hd_t 0 t).deriv, (hθ_hd_t 0 t).deriv, Matrix.vec3_dotProduct]
      simp [bvec, ω, zero_sub, Real.sin_neg, Real.cos_neg]
      linear_combination -(b ^ 2) * Real.sin_sq_add_cos_sq (b * t))

/-- **Erratum counterexample for the omitted imaginary unit $i$ in `\label{eq:NLS-hyp}`**
(`PseduorandomSME.tex`, line 152): for every nonzero constant curvature $\kappa \neq 0$, nonzero
constant torsion $\tau \neq 0$ (realized concretely on the unit-speed Euclidean VFE circular helix
with $\kappa = 3 / 5$ and $\tau = 4 / 5$), real torsion primitive $\theta$ satisfying
$\partial_s \theta = \tau$, and real gauge $A$, the literal real-exponential expression
$\kappa \exp(\theta(s, t))$ never solves `IsCubicNLS 1 A`, whereas `hasimotoWave` solves it. -/
theorem erratum_hasimoto_missing_I_counterexample :
    IsEuclideanVFE (fun s t ↦
      ![(3 / 5 : ℝ) * Real.cos (s - (4 / 5 : ℝ) * t),
        (3 / 5 : ℝ) * Real.sin (s - (4 / 5 : ℝ) * t),
        (4 / 5 : ℝ) * s + (3 / 5 : ℝ) ^ 2 * t]) ∧
    (∀ t, VortexFilament.IsArclengthParametrized (fun s ↦
      ![(3 / 5 : ℝ) * Real.cos (s - (4 / 5 : ℝ) * t),
        (3 / 5 : ℝ) * Real.sin (s - (4 / 5 : ℝ) * t),
        (4 / 5 : ℝ) * s + (3 / 5 : ℝ) ^ 2 * t])) ∧
    (∀ {κ τ : ℝ}, κ ≠ 0 → τ ≠ 0 → ∀ (θ : ℝ → ℝ → ℝ) (A : ℝ → ℝ),
      (∀ s t, deriv (fun u ↦ θ u t) s = τ) →
      ¬ IsCubicNLS 1 A (fun s t ↦ (κ : ℂ) * Complex.exp (θ s t : ℂ))) ∧
    IsCubicNLS 1 (fun _ ↦ 0)
      (hasimotoWave (fun _ _ ↦ 3 / 5)
        (fun s t ↦ (4 / 5 : ℝ) * s + (-(4 / 5 : ℝ) ^ 2 + (3 / 5 : ℝ) ^ 2 / 2) * t)) := by
  have hab : (3 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = 1 := by norm_num
  refine ⟨circularHelix_isEuclideanVFE (3 / 5) (4 / 5),
    circularHelix_isArclengthParametrized hab, ?_, ?_⟩
  · intro κ τ hκ hτ θ A hθs hNLS
    rcases (isCubicNLS_def 1 A _).mp hNLS with ⟨hdt, _, _, hpde⟩
    have hθ_hd : ∀ s, HasDerivAt (fun u ↦ θ u 0) τ s := fun s ↦ by
      have hdiff : DifferentiableAt ℝ (fun u ↦ θ u 0) s := by
        by_contra hnd; exact hτ ((hθs s 0).symm.trans (deriv_zero_of_not_differentiableAt hnd))
      exact hθs s 0 ▸ hdiff.hasDerivAt
    let g : ℝ → ℝ := fun s ↦ κ * Real.exp (θ s 0)
    have hg_ne : ∀ s, g s ≠ 0 := fun s ↦ mul_ne_zero hκ (Real.exp_ne_zero _)
    have hg_s : ∀ s, HasDerivAt g (τ * g s) s := fun s ↦ by
      refine (((hθ_hd s).exp).const_mul κ).congr_deriv ?_; simp only [g]; ring
    have hg_ss : ∀ s, HasDerivAt (fun u ↦ τ * g u) (τ ^ 2 * g s) s := fun s ↦
      ((hg_s s).const_mul τ).congr_deriv (by ring)
    have hψ_eq : ∀ s t, (κ : ℂ) * Complex.exp (θ s t : ℂ) = ((κ * Real.exp (θ s t) : ℝ) : ℂ) :=
      fun s t ↦ by rw [← Complex.ofReal_exp, Complex.ofReal_mul]
    have hψ_s : ∀ s, HasDerivAt (fun u ↦ (κ : ℂ) * Complex.exp (θ u 0 : ℂ))
        ((τ * g s : ℝ) : ℂ) s := fun s ↦
      (hasDerivAt_ofReal_complex (hg_s s)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ hψ_eq u 0)
    have hψ_ss : ∀ s, deriv (fun u ↦ deriv (fun v ↦ (κ : ℂ) * Complex.exp (θ v 0 : ℂ)) u) s =
        ((τ ^ 2 * g s : ℝ) : ℂ) := fun s ↦ by
      have heq : (fun u ↦ deriv (fun v ↦ (κ : ℂ) * Complex.exp (θ v 0 : ℂ)) u) =
          fun u ↦ ((τ * g u : ℝ) : ℂ) := funext fun u ↦ (hψ_s u).deriv
      rw [heq, (hasDerivAt_ofReal_complex (hg_ss s)).deriv]
    have him_dt : ∀ s, (deriv (fun t ↦ (κ : ℂ) * Complex.exp (θ s t : ℂ)) 0).im = 0 := fun s ↦ by
      have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hdt s 0).hasDerivAt
      have h0 : Complex.imCLM ∘ (fun t ↦ (κ : ℂ) * Complex.exp (θ s t : ℂ)) = fun _ ↦ 0 := by
        ext t; change ((κ : ℂ) * Complex.exp (θ s t : ℂ)).im = 0
        rw [hψ_eq s t, Complex.ofReal_im]
      rw [h0] at hd
      exact hd.unique (hasDerivAt_const 0 0)
    have hgsq_const : ∀ s, g s * g s = -A 0 - 2 * τ ^ 2 := fun s ↦ by
      have h0 := congr_arg Complex.im (hpde s 0)
      rw [him_dt s, hψ_ss s, hψ_eq s 0] at h0
      have hn : ‖((g s : ℝ) : ℂ)‖ ^ 2 = g s * g s := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
      change 0 = (Complex.I * ((τ ^ 2 * g s : ℝ) : ℂ) +
        (((1 : ℝ) : ℂ) * Complex.I / 2) * ((g s : ℝ) : ℂ) *
          ((‖((g s : ℝ) : ℂ)‖ ^ 2 : ℝ) + (A 0 : ℂ))).im at h0
      rw [hn] at h0
      have him_calc : (Complex.I * ((τ ^ 2 * g s : ℝ) : ℂ) +
          (((1 : ℝ) : ℂ) * Complex.I / 2) * ((g s : ℝ) : ℂ) *
            (((g s * g s : ℝ) : ℂ) + (A 0 : ℂ))).im =
          τ ^ 2 * g s + (1 / 2 : ℝ) * g s * (g s * g s + A 0) := by
        have hcoe : Complex.I * ((τ ^ 2 * g s : ℝ) : ℂ) +
            (((1 : ℝ) : ℂ) * Complex.I / 2) * ((g s : ℝ) : ℂ) *
              (((g s * g s : ℝ) : ℂ) + (A 0 : ℂ)) =
            (((τ ^ 2 * g s + (1 / 2 : ℝ) * g s * (g s * g s + A 0) : ℝ) : ℂ)) * Complex.I := by
          push_cast; ring
        rw [hcoe, Complex.mul_I_im, Complex.ofReal_re]
      rw [him_calc] at h0
      have hprod : g s * (2 * τ ^ 2 + g s * g s + A 0) = 0 := by linarith
      rcases mul_eq_zero.mp hprod with hgz | hlin
      · exact False.elim (hg_ne s hgz)
      · linarith
    have hd1 : HasDerivAt (fun s ↦ g s * g s) (τ * g 0 * g 0 + g 0 * (τ * g 0)) 0 :=
      (hg_s 0).mul (hg_s 0)
    have hd2 : HasDerivAt (fun s ↦ g s * g s) 0 0 :=
      (hasDerivAt_const 0 (-A 0 - 2 * τ ^ 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ hgsq_const s)
    have hzero : 2 * τ * (g 0 * g 0) = 0 := by linarith [hd1.unique hd2]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hτ) (mul_ne_zero (hg_ne 0) (hg_ne 0)) hzero
  · simpa using circularHelix_frenet_hasimoto hab 0

/-! ### Galilean boost invariance and rational-time spatial shift -/

/-- The Galilean boost of a wave function $\psi$ with wave-number parameter $\gamma \in \mathbb{R}$.
-/
noncomputable def galileanWave (γ : ℝ) (ψ : ℝ → ℝ → ℂ) (s t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (γ : ℂ) * (s : ℂ) - Complex.I * (γ : ℂ) ^ 2 * (t : ℂ)) *
    ψ (s - 2 * γ * t) t

/-- Unfolding formula for `galileanWave`. -/
theorem galileanWave_def (γ : ℝ) (ψ : ℝ → ℝ → ℂ) (s t : ℝ) :
    galileanWave γ ψ s t =
      Complex.exp (Complex.I * (γ : ℂ) * (s : ℂ) - Complex.I * (γ : ℂ) ^ 2 * (t : ℂ)) *
        ψ (s - 2 * γ * t) t := by rfl

/-- Galilean boost preserves pointwise wave amplitude up to spatial drift $s - 2\gamma t$. -/
@[simp, grind =] theorem norm_galileanWave (γ : ℝ) (ψ : ℝ → ℝ → ℂ) (s t : ℝ) :
    ‖galileanWave γ ψ s t‖ = ‖ψ (s - 2 * γ * t) t‖ := by
  rw [galileanWave_def, norm_mul]
  have harg : Complex.I * (γ : ℂ) * (s : ℂ) - Complex.I * (γ : ℂ) ^ 2 * (t : ℂ) =
      Complex.I * ((γ * s - γ ^ 2 * t : ℝ) : ℂ) := by push_cast; ring
  rw [harg, Complex.norm_exp_I_mul_ofReal, one_mul]

/-- Galilean boost at wave-number $\gamma = 0$ is the identity on wave functions. -/
@[simp, grind =] theorem galileanWave_zero (ψ : ℝ → ℝ → ℂ) (s t : ℝ) :
    galileanWave 0 ψ s t = ψ s t := by
  simp [galileanWave_def]

/-- Additive one-parameter group law for `galileanWave`. -/
theorem galileanWave_add (γ₁ γ₂ : ℝ) (ψ : ℝ → ℝ → ℂ) (s t : ℝ) :
    galileanWave γ₁ (galileanWave γ₂ ψ) s t = galileanWave (γ₁ + γ₂) ψ s t := by
  simp only [galileanWave_def, ← mul_assoc, ← Complex.exp_add]
  congr 1
  · congr 1; push_cast; ring
  · congr 1; ring

/-- **Galilean invariance of the cubic NLS**: If $\psi$ solves `IsCubicNLS sign A ψ` and satisfies
the directional chain rule along $t \mapsto \psi(s - 2\gamma t, t)$, then `galileanWave γ ψ`
also solves `IsCubicNLS sign A` with the same `sign` and gauge `A`. -/
theorem IsCubicNLS.galileanWave {sign : ℝ} {A : ℝ → ℝ} {ψ : ℝ → ℝ → ℂ} (γ : ℝ)
    (hψ : IsCubicNLS sign A ψ)
    (hchain : ∀ s t, HasDerivAt (fun τ ↦ ψ (s - 2 * γ * τ) τ)
      (deriv (ψ (s - 2 * γ * t)) t - (2 * γ : ℂ) * deriv (fun u ↦ ψ u t) (s - 2 * γ * t)) t) :
    IsCubicNLS sign A (Papers.arxiv_2311_01611.galileanWave γ ψ) := by
  rcases (isCubicNLS_def sign A ψ).mp hψ with ⟨_, hψ_s, hψ_ss, hψ_pde⟩
  let E : ℝ → ℝ → ℂ := fun s t ↦
    Complex.exp (Complex.I * (γ : ℂ) * (s : ℂ) - Complex.I * (γ : ℂ) ^ 2 * (t : ℂ))
  have hE_s : ∀ s t, HasDerivAt (fun u ↦ E u t) (Complex.I * (γ : ℂ) * E s t) s := fun s t ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦
        Complex.I * (γ : ℂ) * (u : ℂ) - Complex.I * (γ : ℂ) ^ 2 * (t : ℂ))
        (Complex.I * (γ : ℂ)) s := by
      simpa using ((hasDerivAt_ofReal_complex (hasDerivAt_id' s)).const_mul
        (Complex.I * (γ : ℂ))).sub_const (Complex.I * (γ : ℂ) ^ 2 * (t : ℂ))
    refine hlin.cexp.congr_deriv ?_; simp only [E]; ring
  have hE_t : ∀ s t, HasDerivAt (E s) (-(Complex.I * (γ : ℂ) ^ 2) * E s t) t := fun s t ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦
        Complex.I * (γ : ℂ) * (s : ℂ) - Complex.I * (γ : ℂ) ^ 2 * (τ : ℂ))
        (-(Complex.I * (γ : ℂ) ^ 2)) t := by
      simpa using ((hasDerivAt_ofReal_complex (hasDerivAt_id' t)).const_mul
        (Complex.I * (γ : ℂ) ^ 2)).const_sub (Complex.I * (γ : ℂ) * (s : ℂ))
    refine hlin.cexp.congr_deriv ?_; simp only [E]; ring
  have hshift_s : ∀ s t, HasDerivAt (fun u ↦ ψ (u - 2 * γ * t) t)
      (deriv (fun v ↦ ψ v t) (s - 2 * γ * t)) s := fun s t ↦ by
    simpa [Function.comp_def] using
      (hψ_s (s - 2 * γ * t) t).hasDerivAt.scomp s ((hasDerivAt_id' s).sub_const (2 * γ * t))
  have hshift_ss : ∀ s t, HasDerivAt (fun u ↦ deriv (fun v ↦ ψ v t) (u - 2 * γ * t))
      (deriv (fun v ↦ deriv (fun w ↦ ψ w t) v) (s - 2 * γ * t)) s := fun s t ↦ by
    simpa [Function.comp_def] using
      (hψ_ss (s - 2 * γ * t) t).hasDerivAt.scomp s ((hasDerivAt_id' s).sub_const (2 * γ * t))
  have hgs : ∀ s t, HasDerivAt (fun u ↦ Papers.arxiv_2311_01611.galileanWave γ ψ u t)
      (E s t * (Complex.I * (γ : ℂ) * ψ (s - 2 * γ * t) t +
        deriv (fun v ↦ ψ v t) (s - 2 * γ * t))) s := fun s t ↦ by
    change HasDerivAt (fun u ↦ E u t * ψ (u - 2 * γ * t) t) _ s
    convert (hE_s s t).mul (hshift_s s t) using 1; ring
  have hgss : ∀ s t, HasDerivAt
      (fun u ↦ deriv (fun w ↦ Papers.arxiv_2311_01611.galileanWave γ ψ w t) u)
      (E s t * (-(γ : ℂ) ^ 2 * ψ (s - 2 * γ * t) t +
        2 * Complex.I * (γ : ℂ) * deriv (fun v ↦ ψ v t) (s - 2 * γ * t) +
        deriv (fun v ↦ deriv (fun w ↦ ψ w t) v) (s - 2 * γ * t))) s := fun s t ↦ by
    have heq : (fun u ↦ deriv (fun w ↦ Papers.arxiv_2311_01611.galileanWave γ ψ w t) u) =
        fun u ↦ E u t * (Complex.I * (γ : ℂ) * ψ (u - 2 * γ * t) t +
          deriv (fun v ↦ ψ v t) (u - 2 * γ * t)) := funext fun u ↦ (hgs u t).deriv
    rw [heq]
    refine ((hE_s s t).mul (((hshift_s s t).const_mul (Complex.I * (γ : ℂ))).add
      (hshift_ss s t))).congr_deriv ?_
    simp only [Pi.add_apply]; ring_nf; rw [Complex.I_sq]; ring
  have hgt : ∀ s t, HasDerivAt (Papers.arxiv_2311_01611.galileanWave γ ψ s)
      (E s t * (-(Complex.I * (γ : ℂ) ^ 2) * ψ (s - 2 * γ * t) t +
        deriv (ψ (s - 2 * γ * t)) t -
        (2 * γ : ℂ) * deriv (fun u ↦ ψ u t) (s - 2 * γ * t))) t := fun s t ↦ by
    change HasDerivAt (fun τ ↦ E s τ * ψ (s - 2 * γ * τ) τ) _ t
    convert (hE_t s t).mul (hchain s t) using 1; ring
  rw [isCubicNLS_def]
  refine ⟨fun s t ↦ (hgt s t).differentiableAt, fun s t ↦ (hgs s t).differentiableAt,
    fun s t ↦ (hgss s t).differentiableAt, fun s t ↦ ?_⟩
  rw [(hgt s t).deriv, (hgss s t).deriv, norm_galileanWave, hψ_pde (s - 2 * γ * t) t]
  simp only [galileanWave_def]; ring_nf; rw [Complex.I_sq]; ring

/-- The rational-time Galilean spatial shift formula $2\gamma \cdot \frac{p}{q} \cdot
\frac{r^2}{2\pi} = \frac{\gamma r^2 p}{\pi q}$. -/
theorem galilean_rational_time_shift (γ r p q : ℝ) :
    2 * γ * ((p / q) * (r ^ 2 / (2 * Real.pi))) = γ * r ^ 2 * p / (Real.pi * q) := by
  ring

end Papers.arxiv_2311_01611
