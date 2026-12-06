module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuaifeng Li, Yasuhiro Miyazawa, Koshiro Yamaguchi, Panayotis G. Kevrekidis, and Jinkyu Yang,
"Geometry-informed dynamic mode decomposition in origami dynamics", arXiv:2303.04323 (v1),
https://arxiv.org/abs/2303.04323v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2303_04323.BlochEigenframes
public import Papers.arxiv_2303_04323.ZakPhase

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Continuum Non-Abelian Berry Connection and Parallel-Transport Wilson-Line ODE

Continuum non-Abelian Berry connection and Picard–Lindelöf Wilson-line ODE for the discrete
Wilson-loop limit (§III, Eq. (11)) of `arXiv:2303.04323v1`:
1. General `berryDerivMat` / `berryConnMat`: skew-Hermitianness, Hermitianness, overlap derivative.
2. Closed-form Kresling connection: diagonal `-h₀ / 2`, trace `-h₀`, non-Abelian off-diagonal
   coupling `kreslingBerryOffDiag`, and Brillouin-zone integral `-π` matching `zakPhaseTwoBandSum`.
3. Iterated `IsPicardLindelof` / `ODE_solution_unique` Wilson-line ODE, unitarity, Jacobi
   determinant ODE, quantized `det = -1` / principal Zak phase `+π` (`zakPhaseTwoBandSumPrincipal`),
   and `paperChain` instantiation.
-/

public section

open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_04323

section ContinuumBerryConnection

/-- Derivative overlap matrix `B_{a, b}(k) = ∑ i, star (U k a i) * ∂_k U_b(k)_i`, generating
the adjacent overlap `wilsonLinkMat (U k) (U (k + dk))`. -/
noncomputable def berryDerivMat {r N : ℕ} (U : ℝ → Fin r → Fin N → ℂ) (k : ℝ) :
    Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun a b ↦ ∑ i : Fin N, star (U k a i) * deriv (fun t ↦ U t b i) k

/-- Definitional unfolding of `berryDerivMat`. -/
theorem berryDerivMat_def {r N : ℕ} (U : ℝ → Fin r → Fin N → ℂ) (k : ℝ) :
    berryDerivMat U k =
      Matrix.of fun a b ↦ ∑ i : Fin N, star (U k a i) * deriv (fun t ↦ U t b i) k := by
  unfold berryDerivMat; rfl

/-- Entrywise formula for `berryDerivMat`. -/
@[simp]
theorem berryDerivMat_apply {r N : ℕ} (U : ℝ → Fin r → Fin N → ℂ) (k : ℝ) (a b : Fin r) :
    berryDerivMat U k a b = ∑ i : Fin N, star (U k a i) * deriv (fun t ↦ U t b i) k := by
  rw [berryDerivMat_def, Matrix.of_apply]

/-- Non-Abelian Berry connection matrix `𝒜(k) = i B(k)`. -/
noncomputable def berryConnMat {r N : ℕ} (U : ℝ → Fin r → Fin N → ℂ) (k : ℝ) :
    Matrix (Fin r) (Fin r) ℂ :=
  Complex.I • berryDerivMat U k

/-- Definitional unfolding of `berryConnMat`. -/
theorem berryConnMat_def {r N : ℕ} (U : ℝ → Fin r → Fin N → ℂ) (k : ℝ) :
    berryConnMat U k = Complex.I • berryDerivMat U k := by unfold berryConnMat; rfl

/-- Entrywise formula for `berryConnMat`. -/
@[simp]
theorem berryConnMat_apply {r N : ℕ} (U : ℝ → Fin r → Fin N → ℂ) (k : ℝ) (a b : Fin r) :
    berryConnMat U k a b = Complex.I * berryDerivMat U k a b := by
  rw [berryConnMat_def, Matrix.smul_apply, smul_eq_mul]

/-- Forward overlap `(a, b) ↦ ∑ i, star (U k a i) * U t b i` has derivative `berryDerivMat U k`
at `t = k` when `U` is differentiable at `k`. -/
theorem hasDerivAt_overlapMat_right {r N : ℕ} (U : ℝ → Fin r → Fin N → ℂ) (k : ℝ)
    (hdiff : ∀ a : Fin r, ∀ i : Fin N, DifferentiableAt ℝ (fun t ↦ U t a i) k) :
    ∀ a b : Fin r,
      HasDerivAt (fun t ↦ ∑ i : Fin N, star (U k a i) * U t b i) (berryDerivMat U k a b) k :=
  fun a b ↦ by
    simpa only [berryDerivMat_apply] using HasDerivAt.fun_sum fun i _ ↦
      (hdiff b i).hasDerivAt.const_mul (star (U k a i))

/-- **Skew-Hermitianness of `berryDerivMat`** for a differentiable frame orthonormal near `k`. -/
theorem berryDerivMat_conjTranspose_eq_neg {r N : ℕ} (U : ℝ → Fin r → Fin N → ℂ) (k : ℝ)
    (horth : ∀ᶠ t in nhds k, ∀ a b : Fin r,
      ∑ i : Fin N, star (U t a i) * U t b i = if a = b then 1 else 0)
    (hdiff : ∀ a : Fin r, ∀ i : Fin N, DifferentiableAt ℝ (fun t ↦ U t a i) k) :
    (berryDerivMat U k)ᴴ = -berryDerivMat U k := by
  ext a b
  have hprod : HasDerivAt (fun t ↦ ∑ i : Fin N, star (U t a i) * U t b i)
      (∑ i : Fin N, (star (deriv (fun t ↦ U t a i) k) * U k b i +
        star (U k a i) * deriv (fun t ↦ U t b i) k)) k :=
    HasDerivAt.fun_sum fun i _ ↦ ((hdiff a i).hasDerivAt.star).mul (hdiff b i).hasDerivAt
  have hderiv0 : ∑ i : Fin N, star (deriv (fun t ↦ U t a i) k) * U k b i +
      berryDerivMat U k a b = 0 := by
    rw [berryDerivMat_apply, ← Finset.sum_add_distrib]
    exact (hprod.congr_of_eventuallyEq (horth.mono fun t ht ↦ (ht a b).symm)).unique
      (hasDerivAt_const k _)
  rw [Matrix.neg_apply, Matrix.conjTranspose_apply, show star (berryDerivMat U k b a) =
      ∑ i : Fin N, star (deriv (fun t ↦ U t a i) k) * U k b i by
    simp only [berryDerivMat_apply, star_sum, star_mul, star_star]]
  exact eq_neg_of_add_eq_zero_left hderiv0

/-- **Hermitianness of `berryConnMat`** for a differentiable frame orthonormal near `k`. -/
theorem berryConnMat_isHermitian {r N : ℕ} (U : ℝ → Fin r → Fin N → ℂ) (k : ℝ)
    (horth : ∀ᶠ t in nhds k, ∀ a b : Fin r,
      ∑ i : Fin N, star (U t a i) * U t b i = if a = b then 1 else 0)
    (hdiff : ∀ a : Fin r, ∀ i : Fin N, DifferentiableAt ℝ (fun t ↦ U t a i) k) :
    (berryConnMat U k).IsHermitian := by
  rw [Matrix.IsHermitian, berryConnMat_def, Matrix.conjTranspose_smul,
    berryDerivMat_conjTranspose_eq_neg U k horth hdiff]
  ext a b; simp

/-- Off-diagonal coupling `α(k) = u_{e,2}(k) u_{o,2}(k) - u_{e,1}(k) u_{o,1}(k)` in
`berryDerivMat` / `berryConnMat` for both Kresling two-band eigenframes. -/
noncomputable def kreslingBerryOffDiag (c : AlternatingChainParams) (k : ℝ) : ℝ :=
  (evenLower2D c k).2 * (oddLower2D c k).2 - (evenLower2D c k).1 * (oddLower2D c k).1

/-- Definitional unfolding of `kreslingBerryOffDiag`. -/
theorem kreslingBerryOffDiag_def (c : AlternatingChainParams) (k : ℝ) :
    kreslingBerryOffDiag c k =
      (evenLower2D c k).2 * (oddLower2D c k).2 - (evenLower2D c k).1 * (oddLower2D c k).1 := by
  have _ := c.m; rfl

private lemma hasDerivAt_chiralPhase (c : AlternatingChainParams) (k : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ((t * c.h₀ : ℝ) : ℂ)))
      (Complex.I * (c.h₀ : ℂ) * Complex.exp (Complex.I * ((k * c.h₀ : ℝ) : ℂ))) k := by
  simpa [mul_comm] using
    (((by simpa using (hasDerivAt_id k).mul_const c.h₀ :
      HasDerivAt (fun t : ℝ ↦ t * c.h₀) c.h₀ k).ofReal_comp).const_mul Complex.I).cexp

private lemma unit_pair_dot_deriv_eq_zero {u : ℝ → ℝ × ℝ} {k u₁' u₂' : ℝ}
    (hnorm : ∀ᶠ t in nhds k, (u t).1 ^ 2 + (u t).2 ^ 2 = 1)
    (hd₁ : HasDerivAt (fun t ↦ (u t).1) u₁' k) (hd₂ : HasDerivAt (fun t ↦ (u t).2) u₂' k) :
    (u k).1 * u₁' + (u k).2 * u₂' = 0 := by
  have hsq : HasDerivAt (fun t ↦ (u t).1 ^ 2 + (u t).2 ^ 2)
      (2 * (u k).1 ^ 1 * u₁' + 2 * (u k).2 ^ 1 * u₂') k := (hd₁.pow 2).add (hd₂.pow 2)
  linarith [(hsq.congr_of_eventuallyEq (hnorm.mono fun _ ht ↦ ht.symm)).unique
    (hasDerivAt_const k (1 : ℝ))]

private noncomputable def chiralVec (c : AlternatingChainParams) (σ τ : ℂ) (u : ℝ → ℝ × ℝ)
    (t : ℝ) : Fin 4 → ℂ :=
  let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let e : ℂ := Complex.exp (Complex.I * ((t * c.h₀ : ℝ) : ℂ))
  ![s * (u t).1, σ * s * e * (u t).1, τ * Complex.I * s * (u t).2, Complex.I * s * e * (u t).2]

private lemma chiralVec_berry_entry (c : AlternatingChainParams) (σ₁ τ₁ σ₂ τ₂ : ℂ)
    (hσ₁ : star σ₁ = σ₁) (hτ₁ : star τ₁ = τ₁) (u v : ℝ → ℝ × ℝ) (k : ℝ)
    (hv : DifferentiableAt ℝ (fun t ↦ (v t).1) k ∧ DifferentiableAt ℝ (fun t ↦ (v t).2) k) :
    ∑ i : Fin 4, star (chiralVec c σ₁ τ₁ u k i) * deriv (fun t ↦ chiralVec c σ₂ τ₂ v t i) k =
      ((1 + σ₁ * σ₂) / 2) * ((u k).1 : ℂ) * ((deriv (fun t ↦ (v t).1) k : ℝ) : ℂ) +
      ((1 + τ₁ * τ₂) / 2) * ((u k).2 : ℂ) * ((deriv (fun t ↦ (v t).2) k : ℝ) : ℂ) +
      Complex.I * ((c.h₀ / 2 : ℝ) : ℂ) *
        (((u k).2 : ℂ) * ((v k).2 : ℂ) + σ₁ * σ₂ * ((u k).1 : ℂ) * ((v k).1 : ℂ)) := by
  have heph := hasDerivAt_chiralPhase c k
  have hd0 : HasDerivAt (fun t ↦ chiralVec c σ₂ τ₂ v t 0) _ k :=
    hv.1.hasDerivAt.ofReal_comp.const_mul _
  have hd1 : HasDerivAt (fun t ↦ chiralVec c σ₂ τ₂ v t 1) _ k :=
    (heph.const_mul _).fun_mul hv.1.hasDerivAt.ofReal_comp
  have hd2 : HasDerivAt (fun t ↦ chiralVec c σ₂ τ₂ v t 2) _ k :=
    hv.2.hasDerivAt.ofReal_comp.const_mul _
  have hd3 : HasDerivAt (fun t ↦ chiralVec c σ₂ τ₂ v t 3) _ k :=
    (heph.const_mul _).fun_mul hv.2.hasDerivAt.ofReal_comp
  have hstar_e : starRingEnd ℂ (Complex.exp (Complex.I * ((k * c.h₀ : ℝ) : ℂ))) =
      (Complex.exp (Complex.I * ((k * c.h₀ : ℝ) : ℂ)))⁻¹ := by
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, Complex.exp_neg]
  have hsqrt2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hsqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hv0 : chiralVec c σ₁ τ₁ u k 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (u k).1 := rfl
  have hv1 : chiralVec c σ₁ τ₁ u k 1 = σ₁ * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((k * c.h₀ : ℝ) : ℂ)) * (u k).1 := rfl
  have hv2 : chiralVec c σ₁ τ₁ u k 2 =
      τ₁ * Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) * (u k).2 := rfl
  have hv3 : chiralVec c σ₁ τ₁ u k 3 = Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((k * c.h₀ : ℝ) : ℂ)) * (u k).2 := rfl
  rw [Fin.sum_univ_four, hd0.deriv, hd1.deriv, hd2.deriv, hd3.deriv, hv0, hv1, hv2, hv3]
  simp only [Complex.star_def, map_mul, map_div₀, map_one, Complex.conj_I, Complex.conj_ofReal,
    hstar_e, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [show starRingEnd ℂ σ₁ = σ₁ from hσ₁, show starRingEnd ℂ τ₁ = τ₁ from hτ₁]
  field_simp [Complex.exp_ne_zero _, hsqrt2_ne]; rw [hsqrt2_sq, Complex.I_sq]; ring

private noncomputable def chiralFrame (c : AlternatingChainParams) (ue uo : ℝ → ℝ × ℝ)
    (t : ℝ) : Fin 2 → Fin 4 → ℂ :=
  ![chiralVec c 1 (-1) ue t, chiralVec c (-1) 1 uo t]

private lemma chiralFrame_zero (c : AlternatingChainParams) (ue uo : ℝ → ℝ × ℝ) (t : ℝ) :
    chiralFrame c ue uo t 0 = chiralVec c 1 (-1) ue t := rfl

private lemma chiralFrame_one (c : AlternatingChainParams) (ue uo : ℝ → ℝ × ℝ) (t : ℝ) :
    chiralFrame c ue uo t 1 = chiralVec c (-1) 1 uo t := rfl

private lemma kreslingLowerBlochFrameCont_eq_chiral (c : AlternatingChainParams) :
    kreslingLowerBlochFrameCont c = chiralFrame c (evenLower2D c) (oddLower2D c) := by
  funext t a i; rw [kreslingLowerBlochFrameCont_def, kreslingEvenLowerVec_def,
    kreslingOddLowerVec_def]
  fin_cases a <;> fin_cases i <;> (simp [chiralFrame, chiralVec, chiralBasisMat_def]; ring)

private lemma kreslingUpperBlochFrameCont_eq_chiral (c : AlternatingChainParams) :
    kreslingUpperBlochFrameCont c = chiralFrame c (evenUpper2D c) (oddUpper2D c) := by
  funext t a i; rw [kreslingUpperBlochFrameCont_def, kreslingEvenUpperVec_def,
    kreslingOddUpperVec_def]
  fin_cases a <;> fin_cases i <;> (simp [chiralFrame, chiralVec, chiralBasisMat_def]; ring)

private lemma berryDerivMat_chiralFrame (c : AlternatingChainParams) (ue uo : ℝ → ℝ × ℝ) (k : ℝ)
    (he : DifferentiableAt ℝ (fun t ↦ (ue t).1) k ∧ DifferentiableAt ℝ (fun t ↦ (ue t).2) k)
    (ho : DifferentiableAt ℝ (fun t ↦ (uo t).1) k ∧ DifferentiableAt ℝ (fun t ↦ (uo t).2) k)
    (hne : ∀ᶠ t in nhds k, (ue t).1 ^ 2 + (ue t).2 ^ 2 = 1)
    (hno : ∀ᶠ t in nhds k, (uo t).1 ^ 2 + (uo t).2 ^ 2 = 1) :
    let α : ℝ := (ue k).2 * (uo k).2 - (ue k).1 * (uo k).1
    berryDerivMat (chiralFrame c ue uo) k =
      (Complex.I * ((c.h₀ / 2 : ℝ) : ℂ)) • !![1, (α : ℂ); (α : ℂ), 1] := by
  intro α
  have hue_norm : ((ue k).1 : ℂ) ^ 2 + ((ue k).2 : ℂ) ^ 2 = 1 := by exact_mod_cast hne.self_of_nhds
  have huo_norm : ((uo k).1 : ℂ) ^ 2 + ((uo k).2 : ℂ) ^ 2 = 1 := by exact_mod_cast hno.self_of_nhds
  have hue_dot : ((ue k).1 : ℂ) * ((deriv (fun t ↦ (ue t).1) k : ℝ) : ℂ) +
      ((ue k).2 : ℂ) * ((deriv (fun t ↦ (ue t).2) k : ℝ) : ℂ) = 0 := by
    exact_mod_cast unit_pair_dot_deriv_eq_zero hne he.1.hasDerivAt he.2.hasDerivAt
  have huo_dot : ((uo k).1 : ℂ) * ((deriv (fun t ↦ (uo t).1) k : ℝ) : ℂ) +
      ((uo k).2 : ℂ) * ((deriv (fun t ↦ (uo t).2) k : ℝ) : ℂ) = 0 := by
    exact_mod_cast unit_pair_dot_deriv_eq_zero hno ho.1.hasDerivAt ho.2.hasDerivAt
  have h1 : star (1 : ℂ) = 1 := by simp
  have hn1 : star (-1 : ℂ) = -1 := by simp
  ext a b; fin_cases a <;> fin_cases b <;> dsimp <;> rw [berryDerivMat_apply]
  · simp only [chiralFrame_zero, chiralVec_berry_entry c 1 (-1) 1 (-1) h1 hn1 ue ue k he]
    linear_combination hue_dot + Complex.I * ((c.h₀ / 2 : ℝ) : ℂ) * hue_norm
  · simp only [chiralFrame_zero, chiralFrame_one,
      chiralVec_berry_entry c 1 (-1) (-1) 1 h1 hn1 ue uo k ho]; dsimp [α]; push_cast; ring
  · simp only [chiralFrame_zero, chiralFrame_one,
      chiralVec_berry_entry c (-1) 1 1 (-1) hn1 h1 uo ue k he]; dsimp [α]; push_cast; ring
  · simp only [chiralFrame_one, chiralVec_berry_entry c (-1) 1 (-1) 1 hn1 h1 uo uo k ho]
    linear_combination huo_dot + Complex.I * ((c.h₀ / 2 : ℝ) : ℂ) * huo_norm

private lemma cos_gt_neg_one_eventually (c : AlternatingChainParams) (k : ℝ)
    (hcos : -1 < Real.cos (k * c.h₀)) : ∀ᶠ t in nhds k, -1 < Real.cos (t * c.h₀) :=
  (isOpen_lt continuous_const
    (Real.continuous_cos.comp (continuous_id.mul continuous_const))).mem_nhds hcos

private lemma cos_gt_neg_one_of_mem_bz (c : AlternatingChainParams) (hh : 0 < c.h₀)
    {k : ℝ} (hk : k ∈ Set.Icc (-(Real.pi / (2 * c.h₀))) (Real.pi / (2 * c.h₀))) :
    -1 < Real.cos (k * c.h₀) := by
  have h1 : -(Real.pi / 2) ≤ k * c.h₀ := by
    calc -(Real.pi / 2) = -(Real.pi / (2 * c.h₀)) * c.h₀ := by field_simp [hh.ne']
      _ ≤ k * c.h₀ := mul_le_mul_of_nonneg_right hk.1 hh.le
  have h2 : k * c.h₀ ≤ Real.pi / 2 := by
    calc k * c.h₀ ≤ (Real.pi / (2 * c.h₀)) * c.h₀ := mul_le_mul_of_nonneg_right hk.2 hh.le
      _ = Real.pi / 2 := by field_simp [hh.ne']
  linarith [Real.cos_nonneg_of_mem_Icc ⟨h1, h2⟩]

/-- **Exact Closed-Form `berryDerivMat` (Lower Frame)** on `-1 < cos(k h₀)`. -/
theorem berryDerivMat_kreslingLower (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0) (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂)
    (k : ℝ) (hcos : -1 < Real.cos (k * c.h₀)) :
    berryDerivMat (kreslingLowerBlochFrameCont c) k =
      (Complex.I * ((c.h₀ / 2 : ℝ) : ℂ)) •
        !![1, (kreslingBerryOffDiag c k : ℂ); (kreslingBerryOffDiag c k : ℂ), 1] := by
  rw [kreslingLowerBlochFrameCont_eq_chiral, kreslingBerryOffDiag_def]
  have hnh := cos_gt_neg_one_eventually c k hcos
  exact berryDerivMat_chiralFrame c (evenLower2D c) (oddLower2D c) k
    (evenLower2D_differentiableAt c hm hj hκ₂ hγ hdet k hcos)
    (oddLower2D_differentiableAt c hm hj hκ₁ hγ hdet k hcos)
    (hnh.mono fun t ht ↦ evenLower2D_sq_sum c hm hj hκ₂ hγ t ht)
    (hnh.mono fun t ht ↦ oddLower2D_sq_sum c hm hj hκ₁ hγ t ht)

/-- **Upper/Lower Equality for `berryDerivMat`** on `-1 < cos(k h₀)`. -/
theorem berryDerivMat_kreslingUpper_eq_lower (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0)
    (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂) (k : ℝ) (hcos : -1 < Real.cos (k * c.h₀)) :
    berryDerivMat (kreslingUpperBlochFrameCont c) k =
      berryDerivMat (kreslingLowerBlochFrameCont c) k := by
  rw [berryDerivMat_kreslingLower c hm hj hκ₁ hκ₂ hγ hdet k hcos,
    kreslingUpperBlochFrameCont_eq_chiral]
  have hnh := cos_gt_neg_one_eventually c k hcos
  have h := berryDerivMat_chiralFrame c (evenUpper2D c) (oddUpper2D c) k
    (evenUpper2D_differentiableAt c hm hj hκ₂ hγ hdet k hcos)
    (oddUpper2D_differentiableAt c hm hj hκ₁ hγ hdet k hcos)
    (hnh.mono fun t ht ↦ evenUpper2D_sq_sum c hm hj hκ₂ hγ t ht)
    (hnh.mono fun t ht ↦ oddUpper2D_sq_sum c hm hj hκ₁ hγ t ht)
  have hα : (evenUpper2D c k).2 * (oddUpper2D c k).2 -
      (evenUpper2D c k).1 * (oddUpper2D c k).1 = kreslingBerryOffDiag c k := by
    rw [kreslingBerryOffDiag_def, evenUpper2D_def, oddUpper2D_def, evenLower2D_def, oddLower2D_def]
    dsimp only; ring
  rw [h, hα]

/-- **Exact Closed-Form `berryConnMat` (Lower Frame)** on `-1 < cos(k h₀)`. -/
theorem berryConnMat_kreslingLower (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0) (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂)
    (k : ℝ) (hcos : -1 < Real.cos (k * c.h₀)) :
    berryConnMat (kreslingLowerBlochFrameCont c) k =
      -((c.h₀ / 2 : ℝ) : ℂ) •
        !![1, (kreslingBerryOffDiag c k : ℂ); (kreslingBerryOffDiag c k : ℂ), 1] := by
  rw [berryConnMat_def, berryDerivMat_kreslingLower c hm hj hκ₁ hκ₂ hγ hdet k hcos, smul_smul]
  congr 1; linear_combination ((c.h₀ / 2 : ℝ) : ℂ) * Complex.I_sq

/-- **Upper/Lower Equality for `berryConnMat`** on `-1 < cos(k h₀)`. -/
theorem berryConnMat_kreslingUpper_eq_lower (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0)
    (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂) (k : ℝ) (hcos : -1 < Real.cos (k * c.h₀)) :
    berryConnMat (kreslingUpperBlochFrameCont c) k =
      berryConnMat (kreslingLowerBlochFrameCont c) k := by
  rw [berryConnMat_def, berryConnMat_def,
    berryDerivMat_kreslingUpper_eq_lower c hm hj hκ₁ hκ₂ hγ hdet k hcos]

/-- Diagonal entries `-h₀ / 2` and constant traces `i h₀` / `-h₀` on `-1 < cos(k h₀)`. -/
theorem trace_berryConnMat_kresling (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0) (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂)
    (k : ℝ) (hcos : -1 < Real.cos (k * c.h₀)) :
    (∀ a : Fin 2, berryConnMat (kreslingLowerBlochFrameCont c) k a a = -((c.h₀ / 2 : ℝ) : ℂ)) ∧
      (berryDerivMat (kreslingLowerBlochFrameCont c) k).trace = Complex.I * (c.h₀ : ℂ) ∧
      (berryDerivMat (kreslingUpperBlochFrameCont c) k).trace = Complex.I * (c.h₀ : ℂ) ∧
      (berryConnMat (kreslingLowerBlochFrameCont c) k).trace = -(c.h₀ : ℂ) ∧
      (berryConnMat (kreslingUpperBlochFrameCont c) k).trace = -(c.h₀ : ℂ) := by
  have hd := berryDerivMat_kreslingLower c hm hj hκ₁ hκ₂ hγ hdet k hcos
  have hc := berryConnMat_kreslingLower c hm hj hκ₁ hκ₂ hγ hdet k hcos
  have hud := berryDerivMat_kreslingUpper_eq_lower c hm hj hκ₁ hκ₂ hγ hdet k hcos
  have huc := berryConnMat_kreslingUpper_eq_lower c hm hj hκ₁ hκ₂ hγ hdet k hcos
  refine ⟨fun a ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc]; fin_cases a <;> simp
  · rw [hd, Matrix.trace_fin_two]; simp; ring
  · rw [hud, hd, Matrix.trace_fin_two]; simp; ring
  · rw [hc, Matrix.trace_fin_two]; simp; ring
  · rw [huc, hc, Matrix.trace_fin_two]; simp; ring

/-- **Non-Abelian Off-Diagonal Coupling Does Not Vanish**: when `2 κ₁ / m ≠ 2 κ₂ / j` and
`γ ≠ 0`, `kreslingBerryOffDiag c (π / (2 h₀)) ≠ 0`. -/
theorem kreslingBerryOffDiag_bzEdge_ne_zero (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hh : c.h₀ ≠ 0) (hγ : c.γ ≠ 0) (hneq : 2 * c.κ₁ / c.m ≠ 2 * c.κ₂ / c.j) :
    kreslingBerryOffDiag c (Real.pi / (2 * c.h₀)) ≠ 0 := by
  set u := 2 * c.κ₁ / c.m; set v := 2 * c.κ₂ / c.j
  set g₀ := 2 * c.γ / Real.sqrt (c.m * c.j)
  have hg₀_ne : g₀ ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hγ)
    (Real.sqrt_pos.mpr (mul_pos hm hj)).ne'
  set D := Real.sqrt ((u - v) ^ 2 + 4 * g₀ ^ 2)
  set pe₀ := v - u + D; set po₀ := u - v + D
  set ne₀ := Real.sqrt (pe₀ ^ 2 + 4 * g₀ ^ 2); set no₀ := Real.sqrt (po₀ ^ 2 + 4 * g₀ ^ 2)
  rw [kreslingBerryOffDiag_def, evenLower2D_def, oddLower2D_def]; dsimp only
  rw [show Real.pi / (2 * c.h₀) * c.h₀ = Real.pi / 2 by field_simp [hh],
    Real.cos_pi_div_two, Real.sin_pi_div_two]; simp only [sub_zero, mul_one, add_zero]
  rw [show (-2 * g₀ / ne₀) * (po₀ / no₀) - (pe₀ / ne₀) * (-2 * g₀ / no₀) =
      4 * g₀ * (v - u) / (ne₀ * no₀) by dsimp [pe₀, po₀]; ring]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hg₀_ne) (sub_ne_zero.mpr hneq.symm))
    (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))).ne'

/-- Skew-Hermitianness of `berryDerivMat` and Hermitianness of `berryConnMat` on
`-1 < cos(k h₀)` for both Kresling eigenframes. -/
theorem kresling_berryConn_hermitian (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0) (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂)
    (k : ℝ) (hcos : -1 < Real.cos (k * c.h₀)) :
    (berryDerivMat (kreslingLowerBlochFrameCont c) k)ᴴ =
        -berryDerivMat (kreslingLowerBlochFrameCont c) k ∧
      (berryConnMat (kreslingLowerBlochFrameCont c) k).IsHermitian ∧
      (berryDerivMat (kreslingUpperBlochFrameCont c) k)ᴴ =
        -berryDerivMat (kreslingUpperBlochFrameCont c) k ∧
      (berryConnMat (kreslingUpperBlochFrameCont c) k).IsHermitian := by
  have hd := berryDerivMat_kreslingLower c hm hj hκ₁ hκ₂ hγ hdet k hcos
  have hc := berryConnMat_kreslingLower c hm hj hκ₁ hκ₂ hγ hdet k hcos
  have hud := berryDerivMat_kreslingUpper_eq_lower c hm hj hκ₁ hκ₂ hγ hdet k hcos
  have huc := berryConnMat_kreslingUpper_eq_lower c hm hj hκ₁ hκ₂ hγ hdet k hcos
  have h1 : (berryDerivMat (kreslingLowerBlochFrameCont c) k)ᴴ =
      -berryDerivMat (kreslingLowerBlochFrameCont c) k := by
    rw [hd]; ext a b; fin_cases a <;> fin_cases b <;> simp
  have h2 : (berryConnMat (kreslingLowerBlochFrameCont c) k).IsHermitian := by
    rw [Matrix.IsHermitian, hc]; ext a b; fin_cases a <;> fin_cases b <;> simp
  exact ⟨h1, h2, by rwa [hud], by rwa [huc]⟩

/-- **Continuum Berry-Connection Trace Integral (`-π`)**: integrating `tr(berryConnMat)` over
`[-π / (2 h₀), π / (2 h₀)]` yields `-π` (and `∫ tr(berryDerivMat) = i π`) for both bands. -/
theorem intervalIntegral_trace_berryConnMat_kresling (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hh : 0 < c.h₀) (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0)
    (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂) :
    let kMin := -(Real.pi / (2 * c.h₀))
    let kMax := Real.pi / (2 * c.h₀)
    (∫ k in kMin..kMax, (berryDerivMat (kreslingLowerBlochFrameCont c) k).trace) =
        Complex.I * (Real.pi : ℂ) ∧
      (∫ k in kMin..kMax, (berryDerivMat (kreslingUpperBlochFrameCont c) k).trace) =
        Complex.I * (Real.pi : ℂ) ∧
      (∫ k in kMin..kMax, (berryConnMat (kreslingLowerBlochFrameCont c) k).trace) =
        -(Real.pi : ℂ) ∧
      (∫ k in kMin..kMax, (berryConnMat (kreslingUpperBlochFrameCont c) k).trace) =
        -(Real.pi : ℂ) := by
  intro kMin kMax
  have hk_le : kMin ≤ kMax := by
    dsimp [kMin, kMax]; linarith [div_pos Real.pi_pos (by positivity : 0 < 2 * c.h₀)]
  have hcos : ∀ k ∈ Set.uIcc kMin kMax, -1 < Real.cos (k * c.h₀) := fun k hk ↦
    cos_gt_neg_one_of_mem_bz c hh (Set.uIcc_of_le hk_le ▸ hk)
  have hlen : ((kMax - kMin : ℝ) : ℂ) * (c.h₀ : ℂ) = (Real.pi : ℂ) := by
    dsimp [kMin, kMax]; push_cast; field_simp [hh.ne']; ring
  have hint_d : (∫ k in kMin..kMax, (berryDerivMat (kreslingLowerBlochFrameCont c) k).trace) =
      Complex.I * (Real.pi : ℂ) := by
    rw [intervalIntegral.integral_congr fun k hk ↦
        (trace_berryConnMat_kresling c hm hj hκ₁ hκ₂ hγ hdet k (hcos k hk)).2.1,
      intervalIntegral.integral_const, Complex.real_smul]
    linear_combination Complex.I * hlen
  have hint_c : (∫ k in kMin..kMax, (berryConnMat (kreslingLowerBlochFrameCont c) k).trace) =
      -(Real.pi : ℂ) := by
    rw [intervalIntegral.integral_congr fun k hk ↦
        (trace_berryConnMat_kresling c hm hj hκ₁ hκ₂ hγ hdet k (hcos k hk)).2.2.2.1,
      intervalIntegral.integral_const, Complex.real_smul]
    linear_combination -hlen
  refine ⟨hint_d, ?_, hint_c, ?_⟩
  · rw [intervalIntegral.integral_congr fun k hk ↦ congrArg Matrix.trace
      (berryDerivMat_kreslingUpper_eq_lower c hm hj hκ₁ hκ₂ hγ hdet k (hcos k hk)), hint_d]
  · rw [intervalIntegral.integral_congr fun k hk ↦ congrArg Matrix.trace
      (berryConnMat_kreslingUpper_eq_lower c hm hj hκ₁ hκ₂ hγ hdet k (hcos k hk)), hint_c]

/-- **Discrete-to-Continuum Berry-Integral Agreement**: for all sufficiently fine meshes `N_k + 1`,
`zakPhaseTwoBandSum` equals the continuum trace integral `-π` on both bands. -/
theorem zakPhaseTwoBandSum_eventually_eq_continuum_berryIntegral (c : AlternatingChainParams)
    (hm : 0 < c.m) (hj : 0 < c.j) (hh : 0 < c.h₀) (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂)
    (hγ : c.γ ≠ 0) (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂) :
    ∀ᶠ N_k : ℕ in Filter.atTop,
      (zakPhaseTwoBandSum (kreslingLowerBlochFrame c (N_k + 1)) : ℂ) =
        ∫ k in -(Real.pi / (2 * c.h₀))..(Real.pi / (2 * c.h₀)),
          (berryConnMat (kreslingLowerBlochFrameCont c) k).trace ∧
      (zakPhaseTwoBandSum (kreslingUpperBlochFrame c (N_k + 1)) : ℂ) =
        ∫ k in -(Real.pi / (2 * c.h₀))..(Real.pi / (2 * c.h₀)),
          (berryConnMat (kreslingUpperBlochFrameCont c) k).trace := by
  have hint := intervalIntegral_trace_berryConnMat_kresling c hm hj hh hκ₁ hκ₂ hγ hdet
  filter_upwards [zakPhaseTwoBandSum_kresling_eventually_eq_neg_pi c hm hj hh.ne' hκ₁ hκ₂ hγ hdet]
    with N_k hN
  rw [hint.2.2.1, hint.2.2.2, hN.1, hN.2.1]; exact ⟨by simp, by simp⟩

end ContinuumBerryConnection

section WilsonLineODE

private lemma lipschitzWith_mul_right (A : Matrix (Fin 2) (Fin 2) ℂ) :
    LipschitzWith ‖A‖₊ (fun W : Matrix (Fin 2) (Fin 2) ℂ ↦ W * A) :=
  LipschitzWith.of_dist_le_mul fun W₁ W₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← sub_mul]
    exact (norm_mul_le (W₁ - W₂) A).trans_eq (mul_comm _ _)

/-- **Local `IsPicardLindelof` Hypothesis for `W'(k) = W(k) * B(k)`** when `‖B k‖₊ ≤ M` and
`M * (tmax - tmin) ≤ 1 / 2`. -/
theorem isPicardLindelof_mul_right {B : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {tmin tmax : ℝ}
    (hle : tmin ≤ tmax) (W₀ : Matrix (Fin 2) (Fin 2) ℂ) {M : NNReal}
    (hB_cont : ContinuousOn B (Set.Icc tmin tmax))
    (hB_bound : ∀ k ∈ Set.Icc tmin tmax, ‖B k‖₊ ≤ M)
    (hstep : (M : ℝ) * (tmax - tmin) ≤ 1 / 2) :
    IsPicardLindelof (fun k W ↦ W * B k) ⟨tmin, Set.left_mem_Icc.mpr hle⟩ W₀
      (2 * ‖W₀‖₊ + 1) 0 (M * (‖W₀‖₊ + (2 * ‖W₀‖₊ + 1))) M where
  lipschitzOnWith k hk := ((lipschitzWith_mul_right (B k)).weaken (hB_bound k hk)).lipschitzOnWith
  continuousOn W _ := continuousOn_const.mul hB_cont
  norm_le k hk W hW := by
    rw [Metric.mem_closedBall, dist_comm] at hW
    have hW_le : ‖W‖ ≤ ((‖W₀‖₊ + (2 * ‖W₀‖₊ + 1) : NNReal) : ℝ) := by
      calc ‖W‖ = dist W 0 := (dist_zero_right W).symm
        _ ≤ dist W W₀ + dist W₀ 0 := dist_triangle W W₀ 0
        _ ≤ (2 * ‖W₀‖₊ + 1 : NNReal) + ‖W₀‖ := by rw [dist_zero_right]; gcongr; rwa [dist_comm]
        _ = _ := by push_cast; ring
    calc ‖W * B k‖ ≤ ‖W‖ * ‖B k‖ := norm_mul_le W (B k)
      _ ≤ ((‖W₀‖₊ + (2 * ‖W₀‖₊ + 1) : NNReal) : ℝ) * (M : ℝ) :=
        mul_le_mul hW_le (hB_bound k hk) (norm_nonneg _) (by positivity)
      _ = ((M * (‖W₀‖₊ + (2 * ‖W₀‖₊ + 1)) : NNReal) : ℝ) := by push_cast; ring
  mul_max_le := by
    simp only [sub_self, max_eq_left (sub_nonneg.mpr hle), NNReal.coe_zero, sub_zero]
    have h : (M : ℝ) * ((‖W₀‖₊ : ℝ) + (2 * (‖W₀‖₊ : ℝ) + 1)) * (tmax - tmin) ≤
        2 * (‖W₀‖₊ : ℝ) + 1 := by nlinarith [NNReal.coe_nonneg ‖W₀‖₊]
    simpa using h

private lemma glue_wilsonLine {B : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a m b : ℝ} (ham : a ≤ m)
    (hmb : m ≤ b) {W₁ W₂ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hW₁ : ∀ k ∈ Set.Icc a m, HasDerivWithinAt W₁ (W₁ k * B k) (Set.Icc a m) k)
    (hW₂ : ∀ k ∈ Set.Icc m b, HasDerivWithinAt W₂ (W₂ k * B k) (Set.Icc m b) k)
    (hjoin : W₁ m = W₂ m) :
    let W : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ if k ≤ m then W₁ k else W₂ k
    W a = W₁ a ∧ ∀ k ∈ Set.Icc a b, HasDerivWithinAt W (W k * B k) (Set.Icc a b) k := by
  intro W; refine ⟨ite_eq_left_iff.mpr (absurd ham ·), fun k hk ↦ ?_⟩
  rcases lt_trichotomy k m with hlt | rfl | hgt
  · have hEq : W k = W₁ k := ite_eq_left_iff.mpr (absurd hlt.le ·)
    have hd := ((hW₁ k ⟨hk.1, hlt.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (inter_mem_nhdsWithin (Set.Icc a b) (Iio_mem_nhds hlt))
      fun _ ht ↦ ⟨ht.1.1, ht.2.le⟩)).congr_of_eventuallyEq (Filter.Eventually.mono
      (nhdsWithin_le_nhds (Iio_mem_nhds hlt)) fun _ ht ↦ ite_eq_left_iff.mpr (absurd ht.le ·)) hEq
    rwa [← hEq] at hd
  · have hEq1 : W k = W₁ k := ite_eq_left_iff.mpr (absurd le_rfl ·)
    have hEq2 : W k = W₂ k := hEq1.trans hjoin
    have h1 : HasDerivWithinAt W (W k * B k) (Set.Icc a k) k := by
      rw [hEq1]; exact (hW₁ k ⟨ham, le_rfl⟩).congr (fun _ ht ↦ ite_eq_left_iff.mpr (absurd ht.2 ·))
        hEq1
    have h2 : HasDerivWithinAt W (W k * B k) (Set.Icc k b) k := by
      rw [hEq2]; refine (hW₂ k ⟨le_rfl, hmb⟩).congr (fun t ht ↦ ?_) hEq2
      dsimp only [W]; split_ifs with htm
      · obtain rfl : t = k := le_antisymm htm ht.1; exact hjoin
      · rfl
    have hun := h1.union h2; rwa [Set.Icc_union_Icc_eq_Icc ham hmb] at hun
  · have hEq : W k = W₂ k := ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hgt)
    have hd := ((hW₂ k ⟨hgt.le, hk.2⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (inter_mem_nhdsWithin (Set.Icc a b) (Ioi_mem_nhds hgt))
      fun _ ht ↦ ⟨ht.2.le, ht.1.2⟩)).congr_of_eventuallyEq (Filter.Eventually.mono
      (nhdsWithin_le_nhds (Ioi_mem_nhds hgt)) fun _ ht ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt ht)) hEq
    rwa [← hEq] at hd

private lemma wilsonLine_exists_of_bound_steps {B : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a b : ℝ}
    (hab : a ≤ b) (hB_cont : ContinuousOn B (Set.Icc a b)) {M : NNReal}
    (hB_bound : ∀ k ∈ Set.Icc a b, ‖B k‖₊ ≤ M) (δ : ℝ) (hδ : 0 < δ) (hMδ : (M : ℝ) * δ ≤ 1 / 2) :
    ∀ n : ℕ, ∀ t₀ t₁ : ℝ, a ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ b → t₁ - t₀ ≤ (n : ℝ) * δ →
      ∀ W₀ : Matrix (Fin 2) (Fin 2) ℂ, ∃ W : ℝ → Matrix (Fin 2) (Fin 2) ℂ, W t₀ = W₀ ∧
        ∀ k ∈ Set.Icc t₀ t₁, HasDerivWithinAt W (W k * B k) (Set.Icc t₀ t₁) k
  | 0, t₀, t₁, ha, hle, hb, hdiff, W₀ =>
    have hsub := Set.Icc_subset_Icc ha hb
    (isPicardLindelof_mul_right hle W₀ (hB_cont.mono hsub) (fun k hk ↦ hB_bound k (hsub hk))
      (by simp only [Nat.cast_zero, zero_mul] at hdiff; rw [show t₁ - t₀ = 0 by linarith, mul_zero]
          norm_num)).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  | n + 1, t₀, t₁, ha, hle, hb, hdiff, W₀ => by
    by_cases hshort : t₁ - t₀ ≤ δ
    · have hsub := Set.Icc_subset_Icc ha hb
      exact (isPicardLindelof_mul_right hle W₀ (hB_cont.mono hsub) (fun k hk ↦ hB_bound k (hsub hk))
        ((mul_le_mul_of_nonneg_left hshort (NNReal.coe_nonneg M)).trans hMδ)
        ).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    · set m := t₀ + δ
      have ham : t₀ ≤ m := by dsimp [m]; linarith
      have hmb : m ≤ t₁ := by dsimp [m]; linarith [lt_of_not_ge hshort]
      have hsub1 := Set.Icc_subset_Icc ha (hmb.trans hb)
      obtain ⟨W₁, hW₁_init, hW₁_deriv⟩ := (isPicardLindelof_mul_right ham W₀ (hB_cont.mono hsub1)
        (fun k hk ↦ hB_bound k (hsub1 hk)) (by simpa [m, add_sub_cancel_left] using hMδ)
        ).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
      obtain ⟨W₂, hW₂_init, hW₂_deriv⟩ := wilsonLine_exists_of_bound_steps hab hB_cont hB_bound δ
        hδ hMδ n m t₁ (ha.trans ham) hmb hb (by dsimp [m]; push_cast at hdiff; linarith) (W₁ m)
      obtain ⟨hWa, hW⟩ := glue_wilsonLine ham hmb hW₁_deriv hW₂_deriv hW₂_init.symm
      exact ⟨_, hWa.trans hW₁_init, hW⟩

/-- **Global Existence via Iterated Picard–Lindelöf**: for any continuous `B` on `Icc a b`,
there exists a solution `W` to `W'(k) = W(k) * B(k)` on `Icc a b` with `W(a) = W₀`. -/
theorem wilsonLine_exists_of_continuousOn {B : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a b : ℝ}
    (hab : a ≤ b) (W₀ : Matrix (Fin 2) (Fin 2) ℂ) (hB : ContinuousOn B (Set.Icc a b)) :
    ∃ W : ℝ → Matrix (Fin 2) (Fin 2) ℂ, W a = W₀ ∧
      ∀ k ∈ Set.Icc a b, HasDerivWithinAt W (W k * B k) (Set.Icc a b) k := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  set M : NNReal := ⟨max C 1, by positivity⟩; set δ : ℝ := 1 / (2 * (M : ℝ))
  have hM_pos : (0 : ℝ) < (M : ℝ) := by change 0 < max C 1; positivity
  have hδ : 0 < δ := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hdiff : b - a ≤ (n : ℝ) * δ := by
    have := mul_lt_mul_of_pos_right hn hδ; rw [div_mul_cancel₀ _ hδ.ne'] at this; exact this.le
  exact wilsonLine_exists_of_bound_steps hab hB (fun k hk ↦ (hC k hk).trans (le_max_left _ _))
    δ hδ (by dsimp [δ]; field_simp [hM_pos.ne']; norm_num) n a b le_rfl hab le_rfl hdiff W₀

private def clampIcc (a b t : ℝ) : ℝ := max a (min b t)

private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (t : ℝ) : clampIcc a b t ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampIcc_of_mem {a b t : ℝ} (ht : t ∈ Set.Icc a b) : clampIcc a b t = t := by
  dsimp [clampIcc]; rw [min_eq_right ht.2, max_eq_right ht.1]

private lemma hasDerivWithinAt_Icc_to_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {a b k : ℝ} (hk : k ∈ Set.Ico a b)
    (hf : HasDerivWithinAt f f' (Set.Icc a b) k) : HasDerivWithinAt f f' (Set.Ici k) k := by
  refine hf.mono_of_mem_nhdsWithin (Filter.mem_of_superset ?_
    (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_left hk.1)))
  rw [show Set.Ico k b = Set.Ici k ∩ Set.Iio b from rfl]
  exact inter_mem_nhdsWithin _ (Iio_mem_nhds hk.2)

/-- **Uniqueness via `ODE_solution_unique`** on `Icc a b` for `W'(k) = W(k) * B(k)`. -/
theorem wilsonLine_unique {B : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a b : ℝ} (hab : a ≤ b)
    (hB : ContinuousOn B (Set.Icc a b)) {W₁ W₂ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hW₁ : ∀ k ∈ Set.Icc a b, HasDerivWithinAt W₁ (W₁ k * B k) (Set.Icc a b) k)
    (hW₂ : ∀ k ∈ Set.Icc a b, HasDerivWithinAt W₂ (W₂ k * B k) (Set.Icc a b) k)
    (ha : W₁ a = W₂ a) : Set.EqOn W₁ W₂ (Set.Icc a b) := by
  set Bext : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ B (clampIcc a b t)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  have hv : ∀ t : ℝ, LipschitzWith ⟨max C 0, le_max_right _ _⟩
      (fun W : Matrix (Fin 2) (Fin 2) ℂ ↦ W * Bext t) := fun t ↦
    (lipschitzWith_mul_right (Bext t)).weaken ((hC _ (clampIcc_mem hab t)).trans (le_max_left _ _))
  have hd : ∀ W : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ k ∈ Set.Icc a b, HasDerivWithinAt W (W k * B k) (Set.Icc a b) k) →
      ∀ k ∈ Set.Ico a b, HasDerivWithinAt W (W k * Bext k) (Set.Ici k) k := fun W hW k hk ↦ by
    have hmem := Set.Ico_subset_Icc_self hk
    rw [show Bext k = B k by dsimp [Bext]; rw [clampIcc_of_mem hmem]]
    exact hasDerivWithinAt_Icc_to_Ici (E := Matrix (Fin 2) (Fin 2) ℂ) hk (hW k hmem)
  exact ODE_solution_unique hv (fun k hk ↦ (hW₁ k hk).continuousWithinAt) (hd W₁ hW₁)
    (fun k hk ↦ (hW₂ k hk).continuousWithinAt) (hd W₂ hW₂) ha

/-- **Unitarity Along the Trajectory**: if `B` is continuous and skew-Hermitian on `Icc a b`,
any solution starting at `W a = 1` satisfies `(W k)ᴴ * W k = 1 ∧ W k * (W k)ᴴ = 1`. -/
theorem wilsonLine_unitary {B : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a b : ℝ} (hab : a ≤ b)
    (hB_cont : ContinuousOn B (Set.Icc a b))
    (hB_skew : ∀ k ∈ Set.Icc a b, (B k)ᴴ = -B k)
    {W : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hWa : W a = 1)
    (hW : ∀ k ∈ Set.Icc a b, HasDerivWithinAt W (W k * B k) (Set.Icc a b) k) :
    ∀ k ∈ Set.Icc a b, (W k)ᴴ * W k = 1 ∧ W k * (W k)ᴴ = 1 := by
  set P : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ (W k)ᴴ * W k
  set Bext : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ B (clampIcc a b t)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hB_cont
  set M : NNReal := ⟨2 * max C 0, by positivity⟩
  have hv : ∀ t : ℝ,
      LipschitzWith M (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X * Bext t - Bext t * X) := fun t ↦ by
    refine LipschitzWith.of_dist_le_mul fun X Y ↦ ?_
    have hB_le : ‖Bext t‖ ≤ max C 0 := (hC _ (clampIcc_mem hab t)).trans (le_max_left _ _)
    rw [dist_eq_norm, dist_eq_norm, show (X * Bext t - Bext t * X) - (Y * Bext t - Bext t * Y) =
      (X - Y) * Bext t - Bext t * (X - Y) by noncomm_ring]
    calc ‖(X - Y) * Bext t - Bext t * (X - Y)‖
        ≤ ‖(X - Y) * Bext t‖ + ‖Bext t * (X - Y)‖ := norm_sub_le _ _
      _ ≤ ‖X - Y‖ * ‖Bext t‖ + ‖Bext t‖ * ‖X - Y‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖X - Y‖ * max C 0 + max C 0 * ‖X - Y‖ := by gcongr
      _ = (M : ℝ) * ‖X - Y‖ := by change _ = 2 * max C 0 * ‖X - Y‖; ring
  have hP_deriv : ∀ k ∈ Set.Icc a b,
      HasDerivWithinAt P (P k * B k - B k * P k) (Set.Icc a b) k := fun k hk ↦ by
    have hmul := (hW k hk).star.fun_mul (hW k hk)
    rwa [show star (W k * B k) * W k + star (W k) * (W k * B k) = P k * B k - B k * P k by
      change (W k * B k)ᴴ * W k + (W k)ᴴ * (W k * B k) = P k * B k - B k * P k
      rw [Matrix.conjTranspose_mul, hB_skew k hk]; dsimp [P]; noncomm_ring] at hmul
  have hdP : ∀ k ∈ Set.Ico a b,
      HasDerivWithinAt P (P k * Bext k - Bext k * P k) (Set.Ici k) k := fun k hk ↦ by
    have hmem := Set.Ico_subset_Icc_self hk
    rw [show Bext k = B k by dsimp [Bext]; rw [clampIcc_of_mem hmem]]
    exact hasDerivWithinAt_Icc_to_Ici (E := Matrix (Fin 2) (Fin 2) ℂ) hk (hP_deriv k hmem)
  have hd1 : ∀ k ∈ Set.Ico a b, HasDerivWithinAt (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (1 * Bext k - Bext k * 1) (Set.Ici k) k := fun k _ ↦ by
    rw [one_mul, mul_one, sub_self]; exact hasDerivWithinAt_const k _ _
  have heq := ODE_solution_unique hv (fun k hk ↦ (hP_deriv k hk).continuousWithinAt) hdP
    continuousOn_const hd1 (by dsimp [P]; rw [hWa, Matrix.conjTranspose_one, Matrix.mul_one])
  intro k hk; exact ⟨heq hk, mul_eq_one_comm.mp (heq hk)⟩

private noncomputable def entryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm A i j)

/-- **`2 × 2` Jacobi Determinant Derivative**:
`HasDerivWithinAt (fun t ↦ (W t).det) (B.trace * (W k).det) S k`. -/
theorem hasDerivWithinAt_det_of_mul_right_finTwo {W : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {B : Matrix (Fin 2) (Fin 2) ℂ} {S : Set ℝ} {k : ℝ}
    (hW : HasDerivWithinAt W (W k * B) S k) :
    HasDerivWithinAt (fun t ↦ (W t).det) (B.trace * (W k).det) S k := by
  have he : ∀ i j : Fin 2, HasDerivWithinAt (fun t ↦ W t i j) ((W k * B) i j) S k :=
    fun i j ↦ (entryCLM i j).hasFDerivAt.comp_hasDerivWithinAt k hW
  rw [show (fun t ↦ (W t).det) = fun t ↦ W t 0 0 * W t 1 1 - W t 0 1 * W t 1 0 from
    funext fun t ↦ Matrix.det_fin_two (W t)]
  have hraw := ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
  rwa [show ((W k * B) 0 0 * W k 1 1 + W k 0 0 * (W k * B) 1 1) -
      ((W k * B) 0 1 * W k 1 0 + W k 0 1 * (W k * B) 1 0) = B.trace * (W k).det by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]; ring] at hraw

/-- **Jacobi–Liouville Determinant Formula**:
`(W k).det = Complex.exp (∫ s in a..k, (B s).trace)`. -/
theorem wilsonLine_det_eq_exp_integral_trace {B : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a b : ℝ}
    (hab : a ≤ b) (hB : ContinuousOn B (Set.Icc a b)) {W : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hWa : W a = 1) (hW : ∀ k ∈ Set.Icc a b, HasDerivWithinAt W (W k * B k) (Set.Icc a b) k) :
    ∀ k ∈ Set.Icc a b, (W k).det = Complex.exp (∫ s in a..k, (B s).trace) := by
  set Bext : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ B (clampIcc a b t)
  have hBext_cont : Continuous Bext := hB.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) (clampIcc_mem hab)
  set τ : ℝ → ℂ := fun t ↦ (Bext t).trace
  have hτ_cont : Continuous τ := by
    rw [show τ = fun t ↦ entryCLM 0 0 (Bext t) + entryCLM 1 1 (Bext t) from
      funext fun t ↦ Matrix.trace_fin_two (Bext t)]
    exact ((entryCLM 0 0).continuous.comp hBext_cont).add
      ((entryCLM 1 1).continuous.comp hBext_cont)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  set M : NNReal := ⟨2 * max C 0, by positivity⟩
  have hv : ∀ t : ℝ, LipschitzWith M (fun z : ℂ ↦ τ t * z) := fun t ↦
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      have hB_le : ‖Bext t‖ ≤ max C 0 := (hC _ (clampIcc_mem hab t)).trans (le_max_left _ _)
      have hτ_le : ‖τ t‖ ≤ (M : ℝ) := by
        dsimp [τ]; rw [Matrix.trace_fin_two]
        calc ‖Bext t 0 0 + Bext t 1 1‖ ≤ ‖Bext t 0 0‖ + ‖Bext t 1 1‖ := norm_add_le _ _
          _ ≤ ‖Bext t‖ + ‖Bext t‖ := add_le_add (Matrix.norm_apply_le_frobenius_norm _ 0 0)
              (Matrix.norm_apply_le_frobenius_norm _ 1 1)
          _ ≤ (M : ℝ) := by change _ ≤ 2 * max C 0; linarith
      rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_right hτ_le (norm_nonneg _)
  set f : ℝ → ℂ := fun k ↦ (W k).det; set g : ℝ → ℂ := fun k ↦ Complex.exp (∫ s in a..k, τ s)
  have hf_deriv : ∀ k ∈ Set.Icc a b, HasDerivWithinAt f ((B k).trace * f k) (Set.Icc a b) k :=
    fun k hk ↦ hasDerivWithinAt_det_of_mul_right_finTwo (hW k hk)
  have hdf : ∀ k ∈ Set.Ico a b, HasDerivWithinAt f (τ k * f k) (Set.Ici k) k := fun k hk ↦ by
    have hmem := Set.Ico_subset_Icc_self hk
    rw [show τ k = (B k).trace by dsimp [τ, Bext]; rw [clampIcc_of_mem hmem]]
    exact hasDerivWithinAt_Icc_to_Ici (E := ℂ) hk (hf_deriv k hmem)
  have hg_deriv : ∀ k : ℝ, HasDerivAt g (τ k * g k) k := fun k ↦ by
    simpa [g, mul_comm] using (hτ_cont.integral_hasStrictDerivAt a k).hasDerivAt.cexp
  have heq := ODE_solution_unique hv (fun k hk ↦ (hf_deriv k hk).continuousWithinAt) hdf
    (fun k _ ↦ (hg_deriv k).continuousAt.continuousWithinAt)
    (fun k _ ↦ (hg_deriv k).hasDerivWithinAt)
    (by dsimp [f, g]; rw [hWa, Matrix.det_one, intervalIntegral.integral_same, Complex.exp_zero])
  intro k hk
  refine (heq hk).trans (congrArg Complex.exp (intervalIntegral.integral_congr fun s hs ↦ ?_))
  dsimp [τ, Bext]; exact congrArg Matrix.trace (congrArg B (clampIcc_of_mem
    (let h := Set.uIcc_of_le hk.1 ▸ hs; ⟨h.1, h.2.trans hk.2⟩)))

end WilsonLineODE

section KreslingContinuumWilsonLine

private lemma continuousOn_berryDerivMat_kreslingLower (c : AlternatingChainParams)
    (hm : 0 < c.m) (hj : 0 < c.j) (hh : 0 < c.h₀) (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂)
    (hγ : c.γ ≠ 0) (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂) :
    ContinuousOn (berryDerivMat (kreslingLowerBlochFrameCont c))
      (Set.Icc (-(Real.pi / (2 * c.h₀))) (Real.pi / (2 * c.h₀))) := by
  set s := Set.Icc (-(Real.pi / (2 * c.h₀))) (Real.pi / (2 * c.h₀))
  have hα : ContinuousOn (kreslingBerryOffDiag c) s := fun k hk ↦ by
    have hcos := cos_gt_neg_one_of_mem_bz c hh hk
    have he := evenLower2D_differentiableAt c hm hj hκ₂ hγ hdet k hcos
    have ho := oddLower2D_differentiableAt c hm hj hκ₁ hγ hdet k hcos
    rw [show kreslingBerryOffDiag c = fun t ↦ (evenLower2D c t).2 * (oddLower2D c t).2 -
      (evenLower2D c t).1 * (oddLower2D c t).1 from funext (kreslingBerryOffDiag_def c)]
    exact ((he.2.continuousAt.mul ho.2.continuousAt).sub
      (he.1.continuousAt.mul ho.1.continuousAt)).continuousWithinAt
  have h1 : ContinuousOn (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) s := continuousOn_const
  have hX : ContinuousOn (fun _ : ℝ ↦ (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) s :=
    continuousOn_const
  set X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  set F : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦
    (Complex.I * ((c.h₀ / 2 : ℝ) : ℂ)) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (kreslingBerryOffDiag c k : ℂ) • X)
  have hF_cont : ContinuousOn F s :=
    (h1.add ((Complex.continuous_ofReal.comp_continuousOn hα).smul hX)).const_smul
      (Complex.I * ((c.h₀ / 2 : ℝ) : ℂ))
  refine hF_cont.congr fun k hk ↦ ?_
  rw [berryDerivMat_kreslingLower c hm hj hκ₁ hκ₂ hγ hdet k (cos_gt_neg_one_of_mem_bz c hh hk)]
  dsimp [F, X]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **Continuum Wilson-Line Theorem (Lower Band)** on `[-π / (2 h₀), π / (2 h₀)]`: unique unitary
solution `W`, Jacobi determinant ODE, `det W(kMax) = -1`, closed-loop `det = -1`, principal
Zak phase `+π`. -/
theorem wilsonLine_kreslingLower_existsUnique (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hh : 0 < c.h₀) (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0)
    (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂) :
    let kMin := -(Real.pi / (2 * c.h₀))
    let kMax := Real.pi / (2 * c.h₀)
    let U := kreslingLowerBlochFrameCont c
    let B := berryDerivMat U
    ∃ W : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      (W kMin = 1 ∧ ∀ k ∈ Set.Icc kMin kMax, HasDerivWithinAt W (W k * B k) (Set.Icc kMin kMax) k) ∧
      (∀ W' : ℝ → Matrix (Fin 2) (Fin 2) ℂ, W' kMin = 1 →
        (∀ k ∈ Set.Icc kMin kMax, HasDerivWithinAt W' (W' k * B k) (Set.Icc kMin kMax) k) →
        Set.EqOn W' W (Set.Icc kMin kMax)) ∧
      (∀ k ∈ Set.Icc kMin kMax, (W k)ᴴ * W k = 1 ∧ W k * (W k)ᴴ = 1) ∧
      (∀ k ∈ Set.Icc kMin kMax,
        HasDerivWithinAt (fun t ↦ (W t).det) ((B k).trace * (W k).det) (Set.Icc kMin kMax) k) ∧
      (W kMax).det = -1 ∧
      (W kMax * wilsonLinkMat (U kMax) (U kMin)).det = -1 ∧
      Complex.arg (star (W kMax * wilsonLinkMat (U kMax) (U kMin)).det) = Real.pi := by
  intro kMin kMax U B
  have hle : kMin ≤ kMax := by
    dsimp [kMin, kMax]; linarith [div_pos Real.pi_pos (by positivity : 0 < 2 * c.h₀)]
  have hB_cont := continuousOn_berryDerivMat_kreslingLower c hm hj hh hκ₁ hκ₂ hγ hdet
  have hB_skew : ∀ k ∈ Set.Icc kMin kMax, (B k)ᴴ = -B k := fun k hk ↦
    (kresling_berryConn_hermitian c hm hj hκ₁ hκ₂ hγ hdet k (cos_gt_neg_one_of_mem_bz c hh hk)).1
  obtain ⟨W, hW_init, hW_deriv⟩ := wilsonLine_exists_of_continuousOn hle 1 hB_cont
  have hdet_open : (W kMax).det = -1 := by
    rw [wilsonLine_det_eq_exp_integral_trace hle hB_cont hW_init hW_deriv kMax
      (Set.right_mem_Icc.mpr hle),
      (intervalIntegral_trace_berryConnMat_kresling c hm hj hh hκ₁ hκ₂ hγ hdet).1,
      mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
  have hedge_det : (wilsonLinkMat (U kMax) (U kMin)).det = 1 := by
    rw [wilsonLinkMat_kresling_bzEdge c hm hj hh.ne' hκ₁ hκ₂ hγ, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_sub,
      mul_neg, neg_neg]; split_ifs <;> norm_num
  have hdet_loop : (W kMax * wilsonLinkMat (U kMax) (U kMin)).det = -1 := by
    rw [Matrix.det_mul, hdet_open, hedge_det, mul_one]
  refine ⟨W, ⟨hW_init, hW_deriv⟩,
    fun W' hW'_init hW'_deriv ↦ wilsonLine_unique hle hB_cont hW'_deriv hW_deriv
      (hW'_init.trans hW_init.symm),
    wilsonLine_unitary hle hB_cont hB_skew hW_init hW_deriv,
    fun k hk ↦ hasDerivWithinAt_det_of_mul_right_finTwo (hW_deriv k hk),
    hdet_open, hdet_loop, ?_⟩
  rw [hdet_loop]; simp [Complex.arg_neg_one]

/-- **Continuum Wilson-Line Theorem (Upper Band)** on `[-π / (2 h₀), π / (2 h₀)]`: identical
unique unitary Wilson-line trajectory, Jacobi ODE, `det = -1`, and principal Zak phase `+π`. -/
theorem wilsonLine_kreslingUpper_existsUnique (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hh : 0 < c.h₀) (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0)
    (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂) :
    let kMin := -(Real.pi / (2 * c.h₀))
    let kMax := Real.pi / (2 * c.h₀)
    let U := kreslingUpperBlochFrameCont c
    let B := berryDerivMat U
    ∃ W : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      (W kMin = 1 ∧ ∀ k ∈ Set.Icc kMin kMax, HasDerivWithinAt W (W k * B k) (Set.Icc kMin kMax) k) ∧
      (∀ W' : ℝ → Matrix (Fin 2) (Fin 2) ℂ, W' kMin = 1 →
        (∀ k ∈ Set.Icc kMin kMax, HasDerivWithinAt W' (W' k * B k) (Set.Icc kMin kMax) k) →
        Set.EqOn W' W (Set.Icc kMin kMax)) ∧
      (∀ k ∈ Set.Icc kMin kMax, (W k)ᴴ * W k = 1 ∧ W k * (W k)ᴴ = 1) ∧
      (∀ k ∈ Set.Icc kMin kMax,
        HasDerivWithinAt (fun t ↦ (W t).det) ((B k).trace * (W k).det) (Set.Icc kMin kMax) k) ∧
      (W kMax).det = -1 ∧
      (W kMax * wilsonLinkMat (U kMax) (U kMin)).det = -1 ∧
      Complex.arg (star (W kMax * wilsonLinkMat (U kMax) (U kMin)).det) = Real.pi := by
  intro kMin kMax U B
  obtain ⟨W, hode, huniq, hunit, hjac, hdet_open, _, _⟩ :=
    wilsonLine_kreslingLower_existsUnique c hm hj hh hκ₁ hκ₂ hγ hdet
  have hBeq : ∀ k ∈ Set.Icc kMin kMax, B k = berryDerivMat (kreslingLowerBlochFrameCont c) k :=
    fun k hk ↦ berryDerivMat_kreslingUpper_eq_lower c hm hj hκ₁ hκ₂ hγ hdet k
      (cos_gt_neg_one_of_mem_bz c hh hk)
  refine ⟨W, ⟨hode.1, fun k hk ↦ by rw [hBeq k hk]; exact hode.2 k hk⟩,
    fun W' hW'₀ hW'd ↦ huniq W' hW'₀ fun k hk ↦ by rw [← hBeq k hk]; exact hW'd k hk,
    hunit, fun k hk ↦ by rw [hBeq k hk]; exact hjac k hk, hdet_open, ?_, ?_⟩
  all_goals rwa [wilsonLinkMat_kreslingUpper_eq_lower]

/-- **Concrete Instantiation on `paperChain` (Tables I–II, Section III)**: nonzero non-Abelian
coupling at `π / (2 h₀)`, Berry integral `-π`, and unique unitary Wilson lines with `det = -1`. -/
theorem continuumZakPhase_paperChain :
    let kMin := -(Real.pi / (2 * paperChain.h₀))
    let kMax := Real.pi / (2 * paperChain.h₀)
    kreslingBerryOffDiag paperChain kMax ≠ 0 ∧
      (∫ k in kMin..kMax, (berryConnMat (kreslingLowerBlochFrameCont paperChain) k).trace) =
        -(Real.pi : ℂ) ∧
      (∫ k in kMin..kMax, (berryConnMat (kreslingUpperBlochFrameCont paperChain) k).trace) =
        -(Real.pi : ℂ) ∧
      (∃ W : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
        (W kMin = 1 ∧ ∀ k ∈ Set.Icc kMin kMax,
          HasDerivWithinAt W
            (W k * berryDerivMat (kreslingLowerBlochFrameCont paperChain) k)
            (Set.Icc kMin kMax) k) ∧
        (∀ k ∈ Set.Icc kMin kMax, (W k)ᴴ * W k = 1) ∧
        (W kMax).det = -1 ∧
        (W kMax * wilsonLinkMat (kreslingLowerBlochFrameCont paperChain kMax)
          (kreslingLowerBlochFrameCont paperChain kMin)).det = -1) ∧
      (∃ W : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
        (W kMin = 1 ∧ ∀ k ∈ Set.Icc kMin kMax,
          HasDerivWithinAt W
            (W k * berryDerivMat (kreslingUpperBlochFrameCont paperChain) k)
            (Set.Icc kMin kMax) k) ∧
        (∀ k ∈ Set.Icc kMin kMax, (W k)ᴴ * W k = 1) ∧
        (W kMax).det = -1 ∧
        (W kMax * wilsonLinkMat (kreslingUpperBlochFrameCont paperChain kMax)
          (kreslingUpperBlochFrameCont paperChain kMin)).det = -1) := by
  have h11 := stiffnessCoeff11_paperTrussCell_mem; have h12 := stiffnessCoeff12_paperTrussCell_mem
  have h22 := stiffnessCoeff22_paperTrussCell_mem
  have hm : 0 < paperChain.m := by rw [paperChain_m]; norm_num
  have hj : 0 < paperChain.j := by rw [paperChain_j]; norm_num
  have hh : 0 < paperChain.h₀ := by rw [paperChain_h₀]; norm_num
  have hκ₁ : 0 < paperChain.κ₁ := by rw [paperChain_κ₁]; linarith [h11.1]
  have hκ₂ : 0 < paperChain.κ₂ := by rw [paperChain_κ₂]; linarith [h22.1]
  have hγ : paperChain.γ ≠ 0 := paperChain_gamma_ne_zero
  have hdet : paperChain.γ ^ 2 < paperChain.κ₁ * paperChain.κ₂ := by
    rw [paperChain_γ, paperChain_κ₁, paperChain_κ₂]; nlinarith [h11.1, h12.1, h12.2, h22.1]
  have hneq : 2 * paperChain.κ₁ / paperChain.m ≠ 2 * paperChain.κ₂ / paperChain.j := by
    rw [paperChain_m, paperChain_j, paperChain_κ₁, paperChain_κ₂]
    linarith [show (900000 : ℝ) < 2 * paperTrussCell.stiffnessCoeff11 / (588 / 10000) by
      linarith [h11.1],
      show 2 * paperTrussCell.stiffnessCoeff22 / (677 / 10000000) < 800000 by linarith [h22.2]]
  have hint := intervalIntegral_trace_berryConnMat_kresling paperChain hm hj hh hκ₁ hκ₂ hγ hdet
  obtain ⟨Wl, hWl_ode, _, hWl_unit, _, hWl_det, hWl_loop, _⟩ :=
    wilsonLine_kreslingLower_existsUnique paperChain hm hj hh hκ₁ hκ₂ hγ hdet
  obtain ⟨Wu, hWu_ode, _, hWu_unit, _, hWu_det, hWu_loop, _⟩ :=
    wilsonLine_kreslingUpper_existsUnique paperChain hm hj hh hκ₁ hκ₂ hγ hdet
  exact ⟨kreslingBerryOffDiag_bzEdge_ne_zero paperChain hm hj hh.ne' hγ hneq,
    hint.2.2.1, hint.2.2.2,
    ⟨Wl, hWl_ode, fun k hk ↦ (hWl_unit k hk).1, hWl_det, hWl_loop⟩,
    ⟨Wu, hWu_ode, fun k hk ↦ (hWu_unit k hk).1, hWu_det, hWu_loop⟩⟩

/-- Principal-branch `(-π, π]` representative of the discrete Eq. (11) sum `zakPhaseTwoBandSum`,
given by `arg(exp(i · zakPhaseTwoBandSum))`, reducing `zakPhaseTwoBandSum` modulo `2 π` so that
`-π ≡ +π (mod 2π)` evaluates to `+π`. -/
noncomputable def zakPhaseTwoBandSumPrincipal {N N_k : ℕ} [NeZero N_k]
    (U : Fin N_k → Fin 2 → Fin N → ℂ) : ℝ :=
  Complex.arg (Complex.exp (Complex.I * (zakPhaseTwoBandSum U : ℂ)))

/-- For all sufficiently fine meshes, the `(-π, π]` principal representative of `zakPhaseTwoBandSum`
equals `+π` and agrees identically with `zakPhaseTwoBand`. -/
theorem zakPhaseTwoBandSumPrincipal_kresling_eventually_eq_pi (c : AlternatingChainParams)
    (hm : 0 < c.m) (hj : 0 < c.j) (hh : 0 < c.h₀) (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂)
    (hγ : c.γ ≠ 0) (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂) :
    ∀ᶠ N_k : ℕ in Filter.atTop,
      zakPhaseTwoBandSumPrincipal (kreslingLowerBlochFrame c (N_k + 1)) = Real.pi ∧
      zakPhaseTwoBandSumPrincipal (kreslingUpperBlochFrame c (N_k + 1)) = Real.pi ∧
      zakPhaseTwoBandSumPrincipal (kreslingLowerBlochFrame c (N_k + 1)) =
        zakPhaseTwoBand (kreslingLowerBlochFrame c (N_k + 1)) ∧
      zakPhaseTwoBandSumPrincipal (kreslingUpperBlochFrame c (N_k + 1)) =
        zakPhaseTwoBand (kreslingUpperBlochFrame c (N_k + 1)) := by
  have hsum := zakPhaseTwoBandSum_kresling_eventually_eq_neg_pi c hm hj hh.ne' hκ₁ hκ₂ hγ hdet
  have hloop := zakPhaseTwoBand_kresling_eventually_eq_pi c hm hj hh.ne' hκ₁ hκ₂ hγ hdet
  filter_upwards [hsum, hloop] with N_k hs hl
  have hlo : zakPhaseTwoBandSumPrincipal (kreslingLowerBlochFrame c (N_k + 1)) = Real.pi := by
    rw [zakPhaseTwoBandSumPrincipal, hs.2.2.1, Complex.arg_neg_one]
  have hup : zakPhaseTwoBandSumPrincipal (kreslingUpperBlochFrame c (N_k + 1)) = Real.pi := by
    rw [zakPhaseTwoBandSumPrincipal, hs.2.2.2, Complex.arg_neg_one]
  exact ⟨hlo, hup, hlo.trans hl.2.2.2.1.symm, hup.trans hl.2.2.2.2.1.symm⟩

/-- Concrete instantiation on `paperChain`: `zakPhaseTwoBandSumPrincipal = +π = zakPhaseTwoBand`. -/
theorem zakPhaseTwoBandSumPrincipal_paperChain_eq_pi :
    ∀ᶠ N_k : ℕ in Filter.atTop,
      zakPhaseTwoBandSumPrincipal (kreslingLowerBlochFrame paperChain (N_k + 1)) = Real.pi ∧
      zakPhaseTwoBandSumPrincipal (kreslingUpperBlochFrame paperChain (N_k + 1)) = Real.pi := by
  obtain ⟨hm, hj, hh, hκ₁, hκ₂, hγ, hdet⟩ :=
    show 0 < paperChain.m ∧ 0 < paperChain.j ∧ 0 < paperChain.h₀ ∧ 0 < paperChain.κ₁ ∧
        0 < paperChain.κ₂ ∧ paperChain.γ ≠ 0 ∧ paperChain.γ ^ 2 < paperChain.κ₁ * paperChain.κ₂ by
      have h11 := stiffnessCoeff11_paperTrussCell_mem
      have h12 := stiffnessCoeff12_paperTrussCell_mem
      have h22 := stiffnessCoeff22_paperTrussCell_mem
      refine ⟨by rw [paperChain_m]; norm_num, by rw [paperChain_j]; norm_num,
        by rw [paperChain_h₀]; norm_num, by rw [paperChain_κ₁]; linarith [h11.1],
        by rw [paperChain_κ₂]; linarith [h22.1], paperChain_gamma_ne_zero, ?_⟩
      rw [paperChain_γ, paperChain_κ₁, paperChain_κ₂]; nlinarith [h11.1, h12.1, h12.2, h22.1]
  filter_upwards [zakPhaseTwoBandSumPrincipal_kresling_eventually_eq_pi
    paperChain hm hj hh hκ₁ hκ₂ hγ hdet] with N_k h
  exact ⟨h.1, h.2.1⟩

end KreslingContinuumWilsonLine

end Papers.arxiv_2303_04323

end
