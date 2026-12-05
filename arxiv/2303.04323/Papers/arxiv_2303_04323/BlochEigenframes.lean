module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuaifeng Li, Yasuhiro Miyazawa, Koshiro Yamaguchi, Panayotis G. Kevrekidis, and Jinkyu Yang,
"Geometry-informed dynamic mode decomposition in origami dynamics", arXiv:2303.04323 (v1),
https://arxiv.org/abs/2303.04323v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2303_04323/README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2303_04323.TopologicalChain

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Exact Orthonormal Bloch Eigenframes of the Kresling Origami Chain

Defines the exact orthonormal 2D chiral and 4D Bloch eigenvectors of the alternating-chirality
Kresling origami chain, verifies their orthonormality and eigenvalue equations, and establishes
`HasDerivAt` and `DifferentiableAt` regularity of all four 2D chiral eigenvector branches on the
domain `-1 < Real.cos (k * c.h₀)` under standard Lean axioms. -/

public section

open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_04323

section ExactBlochEigenframes

/-- Discrete Brillouin-zone wave-number grid `k_m = -π / (2 h₀) + m π / (N_k h₀)` spanning
`[-π / (2 h₀), π / (2 h₀))`. -/
noncomputable def bzGridPoint (c : AlternatingChainParams) (N_k : ℕ) (m : Fin N_k) : ℝ :=
  -(Real.pi / (2 * c.h₀)) + (m.val : ℝ) * Real.pi / ((N_k : ℝ) * c.h₀)

/-- Unit 2D eigenvector of the lower even chiral block `H_+(k)` (`μ_{+, -1}(k)`). -/
noncomputable def evenLower2D (c : AlternatingChainParams) (k : ℝ) : ℝ × ℝ :=
  let θ := k * c.h₀
  let ae := 2 * c.κ₁ / c.m * (1 - Real.cos θ)
  let be := 2 * c.κ₂ / c.j * (1 + Real.cos θ)
  let g := 2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin θ
  let de := Real.sqrt ((ae - be) ^ 2 + 4 * g ^ 2)
  let pe := be - ae + de
  let n := Real.sqrt (pe ^ 2 + 4 * g ^ 2)
  (pe / n, -2 * g / n)

/-- Unit 2D eigenvector of the upper even chiral block `H_+(k)` (`μ_{+, +1}(k)`). -/
noncomputable def evenUpper2D (c : AlternatingChainParams) (k : ℝ) : ℝ × ℝ :=
  let θ := k * c.h₀
  let ae := 2 * c.κ₁ / c.m * (1 - Real.cos θ)
  let be := 2 * c.κ₂ / c.j * (1 + Real.cos θ)
  let g := 2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin θ
  let de := Real.sqrt ((ae - be) ^ 2 + 4 * g ^ 2)
  let pe := be - ae + de
  let n := Real.sqrt (pe ^ 2 + 4 * g ^ 2)
  (2 * g / n, pe / n)

/-- Unit 2D eigenvector of the lower odd chiral block `H_-(k)` (`μ_{-, -1}(k)`). -/
noncomputable def oddLower2D (c : AlternatingChainParams) (k : ℝ) : ℝ × ℝ :=
  let θ := k * c.h₀
  let ao := 2 * c.κ₁ / c.m * (1 + Real.cos θ)
  let bo := 2 * c.κ₂ / c.j * (1 - Real.cos θ)
  let g := 2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin θ
  let do' := Real.sqrt ((ao - bo) ^ 2 + 4 * g ^ 2)
  let po := ao - bo + do'
  let n := Real.sqrt (po ^ 2 + 4 * g ^ 2)
  (-2 * g / n, po / n)

/-- Unit 2D eigenvector of the upper odd chiral block `H_-(k)` (`μ_{-, +1}(k)`). -/
noncomputable def oddUpper2D (c : AlternatingChainParams) (k : ℝ) : ℝ × ℝ :=
  let θ := k * c.h₀
  let ao := 2 * c.κ₁ / c.m * (1 + Real.cos θ)
  let bo := 2 * c.κ₂ / c.j * (1 - Real.cos θ)
  let g := 2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin θ
  let do' := Real.sqrt ((ao - bo) ^ 2 + 4 * g ^ 2)
  let po := ao - bo + do'
  let n := Real.sqrt (po ^ 2 + 4 * g ^ 2)
  (po / n, 2 * g / n)

/-- Exact 4D Bloch eigenvector for the lower even chiral band `μ_{+, -1}(k)`. -/
noncomputable def kreslingEvenLowerVec (c : AlternatingChainParams) (k : ℝ) : Fin 4 → ℂ :=
  chiralBasisMat c k *ᵥ ![(evenLower2D c k).1, (evenLower2D c k).2, 0, 0]

/-- Exact 4D Bloch eigenvector for the lower odd chiral band `μ_{-, -1}(k)`. -/
noncomputable def kreslingOddLowerVec (c : AlternatingChainParams) (k : ℝ) : Fin 4 → ℂ :=
  chiralBasisMat c k *ᵥ ![0, 0, (oddLower2D c k).1, (oddLower2D c k).2]

/-- Exact 4D Bloch eigenvector for the upper even chiral band `μ_{+, +1}(k)`. -/
noncomputable def kreslingEvenUpperVec (c : AlternatingChainParams) (k : ℝ) : Fin 4 → ℂ :=
  chiralBasisMat c k *ᵥ ![(evenUpper2D c k).1, (evenUpper2D c k).2, 0, 0]

/-- Exact 4D Bloch eigenvector for the upper odd chiral band `μ_{-, +1}(k)`. -/
noncomputable def kreslingOddUpperVec (c : AlternatingChainParams) (k : ℝ) : Fin 4 → ℂ :=
  chiralBasisMat c k *ᵥ ![0, 0, (oddUpper2D c k).1, (oddUpper2D c k).2]

/-- Continuum orthonormal two-band Bloch eigenframe spanning the lower band pair `(1, 2)`. -/
noncomputable def kreslingLowerBlochFrameCont (c : AlternatingChainParams) (k : ℝ) :
    Fin 2 → Fin 4 → ℂ :=
  ![kreslingEvenLowerVec c k, kreslingOddLowerVec c k]

/-- Continuum orthonormal two-band Bloch eigenframe spanning the upper band pair `(3, 4)`. -/
noncomputable def kreslingUpperBlochFrameCont (c : AlternatingChainParams) (k : ℝ) :
    Fin 2 → Fin 4 → ℂ :=
  ![kreslingEvenUpperVec c k, kreslingOddUpperVec c k]

/-- Discrete orthonormal two-band Bloch eigenframe spanning the lower band pair `(1, 2)` on
`bzGridPoint c N_k`. -/
noncomputable def kreslingLowerBlochFrame (c : AlternatingChainParams) (N_k : ℕ)
    (m : Fin N_k) : Fin 2 → Fin 4 → ℂ :=
  ![kreslingEvenLowerVec c (bzGridPoint c N_k m), kreslingOddLowerVec c (bzGridPoint c N_k m)]

/-- Discrete orthonormal two-band Bloch eigenframe spanning the upper band pair `(3, 4)` on
`bzGridPoint c N_k`. -/
noncomputable def kreslingUpperBlochFrame (c : AlternatingChainParams) (N_k : ℕ)
    (m : Fin N_k) : Fin 2 → Fin 4 → ℂ :=
  ![kreslingEvenUpperVec c (bzGridPoint c N_k m), kreslingOddUpperVec c (bzGridPoint c N_k m)]

theorem evenLower2D_def (c : AlternatingChainParams) (k : ℝ) :
    evenLower2D c k =
      let θ := k * c.h₀
      let ae := 2 * c.κ₁ / c.m * (1 - Real.cos θ)
      let be := 2 * c.κ₂ / c.j * (1 + Real.cos θ)
      let g := 2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin θ
      let de := Real.sqrt ((ae - be) ^ 2 + 4 * g ^ 2)
      let pe := be - ae + de
      let n := Real.sqrt (pe ^ 2 + 4 * g ^ 2)
      (pe / n, -2 * g / n) := by unfold evenLower2D; rfl

theorem evenUpper2D_def (c : AlternatingChainParams) (k : ℝ) :
    evenUpper2D c k =
      let θ := k * c.h₀
      let ae := 2 * c.κ₁ / c.m * (1 - Real.cos θ)
      let be := 2 * c.κ₂ / c.j * (1 + Real.cos θ)
      let g := 2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin θ
      let de := Real.sqrt ((ae - be) ^ 2 + 4 * g ^ 2)
      let pe := be - ae + de
      let n := Real.sqrt (pe ^ 2 + 4 * g ^ 2)
      (2 * g / n, pe / n) := by unfold evenUpper2D; rfl

theorem oddLower2D_def (c : AlternatingChainParams) (k : ℝ) :
    oddLower2D c k =
      let θ := k * c.h₀
      let ao := 2 * c.κ₁ / c.m * (1 + Real.cos θ)
      let bo := 2 * c.κ₂ / c.j * (1 - Real.cos θ)
      let g := 2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin θ
      let do' := Real.sqrt ((ao - bo) ^ 2 + 4 * g ^ 2)
      let po := ao - bo + do'
      let n := Real.sqrt (po ^ 2 + 4 * g ^ 2)
      (-2 * g / n, po / n) := by unfold oddLower2D; rfl

theorem oddUpper2D_def (c : AlternatingChainParams) (k : ℝ) :
    oddUpper2D c k =
      let θ := k * c.h₀
      let ao := 2 * c.κ₁ / c.m * (1 + Real.cos θ)
      let bo := 2 * c.κ₂ / c.j * (1 - Real.cos θ)
      let g := 2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin θ
      let do' := Real.sqrt ((ao - bo) ^ 2 + 4 * g ^ 2)
      let po := ao - bo + do'
      let n := Real.sqrt (po ^ 2 + 4 * g ^ 2)
      (po / n, 2 * g / n) := by unfold oddUpper2D; rfl

theorem kreslingEvenLowerVec_def (c : AlternatingChainParams) (k : ℝ) :
    kreslingEvenLowerVec c k =
      chiralBasisMat c k *ᵥ ![(evenLower2D c k).1, (evenLower2D c k).2, 0, 0] := by
  unfold kreslingEvenLowerVec; rfl

theorem kreslingOddLowerVec_def (c : AlternatingChainParams) (k : ℝ) :
    kreslingOddLowerVec c k =
      chiralBasisMat c k *ᵥ ![0, 0, (oddLower2D c k).1, (oddLower2D c k).2] := by
  unfold kreslingOddLowerVec; rfl

theorem kreslingEvenUpperVec_def (c : AlternatingChainParams) (k : ℝ) :
    kreslingEvenUpperVec c k =
      chiralBasisMat c k *ᵥ ![(evenUpper2D c k).1, (evenUpper2D c k).2, 0, 0] := by
  unfold kreslingEvenUpperVec; rfl

theorem kreslingOddUpperVec_def (c : AlternatingChainParams) (k : ℝ) :
    kreslingOddUpperVec c k =
      chiralBasisMat c k *ᵥ ![0, 0, (oddUpper2D c k).1, (oddUpper2D c k).2] := by
  unfold kreslingOddUpperVec; rfl

theorem kreslingLowerBlochFrameCont_def (c : AlternatingChainParams) (k : ℝ) :
    kreslingLowerBlochFrameCont c k =
      ![kreslingEvenLowerVec c k, kreslingOddLowerVec c k] := by
  unfold kreslingLowerBlochFrameCont; rfl

theorem kreslingUpperBlochFrameCont_def (c : AlternatingChainParams) (k : ℝ) :
    kreslingUpperBlochFrameCont c k =
      ![kreslingEvenUpperVec c k, kreslingOddUpperVec c k] := by
  unfold kreslingUpperBlochFrameCont; rfl

theorem kreslingLowerBlochFrame_def (c : AlternatingChainParams) (N_k : ℕ) (m : Fin N_k) :
    kreslingLowerBlochFrame c N_k m =
      ![kreslingEvenLowerVec c (bzGridPoint c N_k m),
        kreslingOddLowerVec c (bzGridPoint c N_k m)] := by
  unfold kreslingLowerBlochFrame; rfl

theorem kreslingUpperBlochFrame_def (c : AlternatingChainParams) (N_k : ℕ) (m : Fin N_k) :
    kreslingUpperBlochFrame c N_k m =
      ![kreslingEvenUpperVec c (bzGridPoint c N_k m),
        kreslingOddUpperVec c (bzGridPoint c N_k m)] := by
  unfold kreslingUpperBlochFrame; rfl


private lemma block_disc_pos_aux {u v σ : ℝ} (hσ : σ ≠ 0)
    (huv : σ ^ 2 < u * v) (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) :
    0 < (u * (1 - x) - v * (1 + x)) ^ 2 + 4 * (σ * y) ^ 2 := by
  set A₀ : ℝ := (u + v) ^ 2 - 4 * σ ^ 2
  have hA₀ : 0 < A₀ := by
    have hid : A₀ = (u - v) ^ 2 + 4 * (u * v - σ ^ 2) := by dsimp [A₀]; ring
    rw [hid]
    linarith [sq_nonneg (u - v)]
  have hid2 : A₀ * ((u * (1 - x) - v * (1 + x)) ^ 2 + 4 * (σ * y) ^ 2) =
      (A₀ * x - (u ^ 2 - v ^ 2)) ^ 2 + 16 * σ ^ 2 * (u * v - σ ^ 2) +
        4 * σ ^ 2 * A₀ * (x ^ 2 + y ^ 2 - 1) := by
    dsimp [A₀]; ring
  rw [hxy, sub_self, mul_zero, add_zero] at hid2
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hrhs : 0 < (A₀ * x - (u ^ 2 - v ^ 2)) ^ 2 + 16 * σ ^ 2 * (u * v - σ ^ 2) := by
    nlinarith [sq_nonneg (A₀ * x - (u ^ 2 - v ^ 2))]
  nlinarith

private lemma block_denom_pos_aux {u v σ : ℝ} (hv : 0 < v) (hσ : σ ≠ 0)
    (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) (hx : -1 < x) :
    0 < v * (1 + x) - u * (1 - x) +
      Real.sqrt ((u * (1 - x) - v * (1 + x)) ^ 2 + 4 * (σ * y) ^ 2) := by
  set a := u * (1 - x)
  set b := v * (1 + x)
  set g := σ * y
  set d := Real.sqrt ((a - b) ^ 2 + 4 * g ^ 2)
  have hd_sq : d ^ 2 = (a - b) ^ 2 + 4 * g ^ 2 := Real.sq_sqrt (by positivity)
  have hd_ge : 0 ≤ d := Real.sqrt_nonneg _
  by_cases hg : g = 0
  · have hy : y = 0 := (mul_eq_zero.mp hg).resolve_left hσ
    have hx2 : x ^ 2 = 1 := by nlinarith
    have hx1 : x = 1 := by nlinarith
    have ha0 : a = 0 := by dsimp [a]; rw [hx1]; ring
    have hbpos : 0 < b := by dsimp [b]; rw [hx1]; linarith
    linarith
  · have hlt : (a - b) ^ 2 < d ^ 2 := by rw [hd_sq]; nlinarith [sq_pos_of_ne_zero hg]
    by_contra hle
    push Not at hle
    nlinarith

/-- Non-vanishing even-block eigenvector denominator `b_e - a_e + d_e > 0` whenever
`m, j, κ₂ > 0`, `γ ≠ 0`, and `-1 < cos(k h₀)` (in particular on `[-π/(2h₀), π/(2h₀)]`). -/
theorem evenBlock_denom_pos (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0) (k : ℝ) (hcos : -1 < Real.cos (k * c.h₀)) :
    let θ := k * c.h₀
    let ae := 2 * c.κ₁ / c.m * (1 - Real.cos θ)
    let be := 2 * c.κ₂ / c.j * (1 + Real.cos θ)
    let g := 2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin θ
    0 < be - ae + Real.sqrt ((ae - be) ^ 2 + 4 * g ^ 2) := by
  have hmj : 0 < Real.sqrt (c.m * c.j) := Real.sqrt_pos.mpr (mul_pos hm hj)
  exact block_denom_pos_aux (by positivity)
    (div_ne_zero (mul_ne_zero two_ne_zero hγ) hmj.ne')
    (Real.cos (k * c.h₀)) (Real.sin (k * c.h₀)) (Real.cos_sq_add_sin_sq _) hcos

/-- Non-vanishing odd-block eigenvector denominator `a_o - b_o + d_o > 0` whenever
`m, j, κ₁ > 0`, `γ ≠ 0`, and `-1 < cos(k h₀)` (in particular on `[-π/(2h₀), π/(2h₀)]`). -/
theorem oddBlock_denom_pos (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hκ₁ : 0 < c.κ₁) (hγ : c.γ ≠ 0) (k : ℝ) (hcos : -1 < Real.cos (k * c.h₀)) :
    let θ := k * c.h₀
    let ao := 2 * c.κ₁ / c.m * (1 + Real.cos θ)
    let bo := 2 * c.κ₂ / c.j * (1 - Real.cos θ)
    let g := 2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin θ
    0 < ao - bo + Real.sqrt ((ao - bo) ^ 2 + 4 * g ^ 2) := by
  have hmj : 0 < Real.sqrt (c.m * c.j) := Real.sqrt_pos.mpr (mul_pos hm hj)
  have h := block_denom_pos_aux (u := 2 * c.κ₂ / c.j) (v := 2 * c.κ₁ / c.m)
    (σ := 2 * c.γ / Real.sqrt (c.m * c.j)) (by positivity)
    (div_ne_zero (mul_ne_zero two_ne_zero hγ) hmj.ne')
    (Real.cos (k * c.h₀)) (Real.sin (k * c.h₀)) (Real.cos_sq_add_sin_sq _) hcos
  convert h using 2
  ring_nf

/-- Non-vanishing even-block denominator on `0 ≤ cos(k h₀)`. -/
theorem evenBlock_denom_pos_of_cos_nonneg (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0)
    (k : ℝ) (hcos : 0 ≤ Real.cos (k * c.h₀)) :
    let θ := k * c.h₀
    let ae := 2 * c.κ₁ / c.m * (1 - Real.cos θ)
    let be := 2 * c.κ₂ / c.j * (1 + Real.cos θ)
    let g := 2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin θ
    0 < be - ae + Real.sqrt ((ae - be) ^ 2 + 4 * g ^ 2) :=
  evenBlock_denom_pos c hm hj hκ₂ hγ k (by linarith)

/-- Non-vanishing odd-block denominator on `0 ≤ cos(k h₀)`. -/
theorem oddBlock_denom_pos_of_cos_nonneg (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hκ₁ : 0 < c.κ₁) (hγ : c.γ ≠ 0)
    (k : ℝ) (hcos : 0 ≤ Real.cos (k * c.h₀)) :
    let θ := k * c.h₀
    let ao := 2 * c.κ₁ / c.m * (1 + Real.cos θ)
    let bo := 2 * c.κ₂ / c.j * (1 - Real.cos θ)
    let g := 2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin θ
    0 < ao - bo + Real.sqrt ((ao - bo) ^ 2 + 4 * g ^ 2) :=
  oddBlock_denom_pos c hm hj hκ₁ hγ k (by linarith)

private lemma even2D_denom_pos (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0) (k : ℝ) (hcos : -1 < Real.cos (k * c.h₀)) :
    let θ := k * c.h₀
    let ae := 2 * c.κ₁ / c.m * (1 - Real.cos θ)
    let be := 2 * c.κ₂ / c.j * (1 + Real.cos θ)
    let g := 2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin θ
    let de := Real.sqrt ((ae - be) ^ 2 + 4 * g ^ 2)
    0 < Real.sqrt ((be - ae + de) ^ 2 + 4 * g ^ 2) := by
  have hp := evenBlock_denom_pos c hm hj hκ₂ hγ k hcos
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (by positivity))

private lemma odd2D_denom_pos (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hκ₁ : 0 < c.κ₁) (hγ : c.γ ≠ 0) (k : ℝ) (hcos : -1 < Real.cos (k * c.h₀)) :
    let θ := k * c.h₀
    let ao := 2 * c.κ₁ / c.m * (1 + Real.cos θ)
    let bo := 2 * c.κ₂ / c.j * (1 - Real.cos θ)
    let g := 2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin θ
    let do' := Real.sqrt ((ao - bo) ^ 2 + 4 * g ^ 2)
    0 < Real.sqrt ((ao - bo + do') ^ 2 + 4 * g ^ 2) := by
  have hp := oddBlock_denom_pos c hm hj hκ₁ hγ k hcos
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (by positivity))

/-- Unit norm squared of `evenLower2D c k` whenever `-1 < cos(k h₀)`. -/
theorem evenLower2D_sq_sum (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0) (k : ℝ) (hcos : -1 < Real.cos (k * c.h₀)) :
    (evenLower2D c k).1 ^ 2 + (evenLower2D c k).2 ^ 2 = 1 := by
  have hn := (even2D_denom_pos c hm hj hκ₂ hγ k hcos).ne'
  dsimp [evenLower2D]
  set g := 2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀)
  set pe := 2 * c.κ₂ / c.j * (1 + Real.cos (k * c.h₀)) -
    2 * c.κ₁ / c.m * (1 - Real.cos (k * c.h₀)) +
    Real.sqrt ((2 * c.κ₁ / c.m * (1 - Real.cos (k * c.h₀)) -
      2 * c.κ₂ / c.j * (1 + Real.cos (k * c.h₀))) ^ 2 + 4 * g ^ 2)
  have hsq : Real.sqrt (pe ^ 2 + 4 * g ^ 2) ^ 2 = pe ^ 2 + 4 * g ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [div_pow, div_pow, ← add_div, hsq]
  have hne : pe ^ 2 + 4 * g ^ 2 ≠ 0 := fun h ↦ hn (by rw [h, Real.sqrt_zero])
  rw [show pe ^ 2 + (-2 * g) ^ 2 = pe ^ 2 + 4 * g ^ 2 by ring, div_self hne]

/-- Unit norm squared of `evenUpper2D c k` whenever `-1 < cos(k h₀)`. -/
theorem evenUpper2D_sq_sum (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0) (k : ℝ) (hcos : -1 < Real.cos (k * c.h₀)) :
    (evenUpper2D c k).1 ^ 2 + (evenUpper2D c k).2 ^ 2 = 1 := by
  have h := evenLower2D_sq_sum c hm hj hκ₂ hγ k hcos
  dsimp [evenUpper2D, evenLower2D] at h ⊢
  convert h using 1
  ring

/-- Unit norm squared of `oddLower2D c k` whenever `-1 < cos(k h₀)`. -/
theorem oddLower2D_sq_sum (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hκ₁ : 0 < c.κ₁) (hγ : c.γ ≠ 0) (k : ℝ) (hcos : -1 < Real.cos (k * c.h₀)) :
    (oddLower2D c k).1 ^ 2 + (oddLower2D c k).2 ^ 2 = 1 := by
  have hn := (odd2D_denom_pos c hm hj hκ₁ hγ k hcos).ne'
  dsimp [oddLower2D]
  set g := 2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀)
  set po := 2 * c.κ₁ / c.m * (1 + Real.cos (k * c.h₀)) -
    2 * c.κ₂ / c.j * (1 - Real.cos (k * c.h₀)) +
    Real.sqrt ((2 * c.κ₁ / c.m * (1 + Real.cos (k * c.h₀)) -
      2 * c.κ₂ / c.j * (1 - Real.cos (k * c.h₀))) ^ 2 + 4 * g ^ 2)
  have hsq : Real.sqrt (po ^ 2 + 4 * g ^ 2) ^ 2 = po ^ 2 + 4 * g ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [div_pow, div_pow, ← add_div, hsq]
  have hne : po ^ 2 + 4 * g ^ 2 ≠ 0 := fun h ↦ hn (by rw [h, Real.sqrt_zero])
  rw [show (-2 * g) ^ 2 + po ^ 2 = po ^ 2 + 4 * g ^ 2 by ring, div_self hne]

/-- Unit norm squared of `oddUpper2D c k` whenever `-1 < cos(k h₀)`. -/
theorem oddUpper2D_sq_sum (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hκ₁ : 0 < c.κ₁) (hγ : c.γ ≠ 0) (k : ℝ) (hcos : -1 < Real.cos (k * c.h₀)) :
    (oddUpper2D c k).1 ^ 2 + (oddUpper2D c k).2 ^ 2 = 1 := by
  have h := oddLower2D_sq_sum c hm hj hκ₁ hγ k hcos
  dsimp [oddUpper2D, oddLower2D] at h ⊢
  convert h using 1
  ring

private lemma mulVec_chiralBasisMat_dot (c : AlternatingChainParams) (k : ℝ) (u v : Fin 4 → ℂ) :
    ∑ i : Fin 4, starRingEnd ℂ ((chiralBasisMat c k *ᵥ u) i) * (chiralBasisMat c k *ᵥ v) i =
      ∑ j : Fin 4, starRingEnd ℂ (u j) * v j := by
  have hunit := chiralBasisMat_conjTranspose_mul_self c k
  have h1 : ∀ a b : Fin 4,
      ∑ i : Fin 4, starRingEnd ℂ (chiralBasisMat c k i a) * chiralBasisMat c k i b =
        if a = b then 1 else 0 := by
    intro a b
    have hij := congrFun (congrFun hunit a) b
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hij
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
  calc
    ∑ i : Fin 4, (∑ a : Fin 4, starRingEnd ℂ (chiralBasisMat c k i a) * starRingEnd ℂ (u a)) *
        (∑ b : Fin 4, chiralBasisMat c k i b * v b)
      = ∑ i : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          starRingEnd ℂ (u a) *
            (starRingEnd ℂ (chiralBasisMat c k i a) * chiralBasisMat c k i b) * v b := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
    _ = ∑ a : Fin 4, ∑ b : Fin 4,
          starRingEnd ℂ (u a) *
            (∑ i : Fin 4, starRingEnd ℂ (chiralBasisMat c k i a) * chiralBasisMat c k i b) *
            v b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ a : Fin 4, ∑ b : Fin 4,
          starRingEnd ℂ (u a) * (if a = b then (1 : ℂ) else 0) * v b := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [h1 a b]
    _ = ∑ a : Fin 4, starRingEnd ℂ (u a) * v a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp

/-- **Orthonormality of All Four Exact Bloch Eigenvectors**: for any `m, j, κ₁, κ₂ > 0`, `γ ≠ 0`,
and `-1 < cos(k h₀)`, the four Bloch eigenvectors `(kreslingEvenLowerVec, kreslingOddLowerVec,
kreslingEvenUpperVec, kreslingOddUpperVec)` are pairwise orthonormal in `ℂ⁴`. -/
theorem kreslingBlochVecs_orthonormal (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0)
    (k : ℝ) (hcos : -1 < Real.cos (k * c.h₀)) :
    let B : Fin 4 → Fin 4 → ℂ := ![
      kreslingEvenLowerVec c k, kreslingOddLowerVec c k,
      kreslingEvenUpperVec c k, kreslingOddUpperVec c k]
    ∀ a b : Fin 4, ∑ i : Fin 4, star (B a i) * B b i = if a = b then 1 else 0 := by
  intro B a b
  have hel : ((evenLower2D c k).1 : ℂ) ^ 2 + ((evenLower2D c k).2 : ℂ) ^ 2 = 1 := by
    exact_mod_cast evenLower2D_sq_sum c hm hj hκ₂ hγ k hcos
  have hol : ((oddLower2D c k).1 : ℂ) ^ 2 + ((oddLower2D c k).2 : ℂ) ^ 2 = 1 := by
    exact_mod_cast oddLower2D_sq_sum c hm hj hκ₁ hγ k hcos
  have he_orth : (evenLower2D c k).1 * (evenUpper2D c k).1 +
      (evenLower2D c k).2 * (evenUpper2D c k).2 = 0 := by
    dsimp [evenLower2D, evenUpper2D]; ring
  have ho_orth : (oddLower2D c k).1 * (oddUpper2D c k).1 +
      (oddLower2D c k).2 * (oddUpper2D c k).2 = 0 := by
    dsimp [oddLower2D, oddUpper2D]; ring
  have he_orthC : ((evenLower2D c k).1 : ℂ) * ((evenUpper2D c k).1 : ℂ) +
      ((evenLower2D c k).2 : ℂ) * ((evenUpper2D c k).2 : ℂ) = 0 := by exact_mod_cast he_orth
  have ho_orthC : ((oddLower2D c k).1 : ℂ) * ((oddUpper2D c k).1 : ℂ) +
      ((oddLower2D c k).2 : ℂ) * ((oddUpper2D c k).2 : ℂ) = 0 := by exact_mod_cast ho_orth
  have heu : ((evenUpper2D c k).1 : ℂ) ^ 2 + ((evenUpper2D c k).2 : ℂ) ^ 2 = 1 := by
    exact_mod_cast evenUpper2D_sq_sum c hm hj hκ₂ hγ k hcos
  have hou : ((oddUpper2D c k).1 : ℂ) ^ 2 + ((oddUpper2D c k).2 : ℂ) ^ 2 = 1 := by
    exact_mod_cast oddUpper2D_sq_sum c hm hj hκ₁ hγ k hcos
  fin_cases a <;> fin_cases b <;>
    dsimp [B, kreslingEvenLowerVec, kreslingOddLowerVec, kreslingEvenUpperVec,
      kreslingOddUpperVec] <;>
    rw [mulVec_chiralBasisMat_dot] <;>
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      map_zero, zero_mul, mul_zero, add_zero, zero_add, Complex.conj_ofReal] <;>
    first
    | linear_combination hel
    | linear_combination hol
    | linear_combination heu
    | linear_combination hou
    | linear_combination he_orthC
    | linear_combination ho_orthC

/-- Brillouin-zone grid coordinate identity `bzGridPoint c N_k m * c.h₀ = -π / 2 + m π / N_k`. -/
theorem bzGridPoint_mul_h₀ (c : AlternatingChainParams) (hh : c.h₀ ≠ 0)
    (N_k : ℕ) [NeZero N_k] (m : Fin N_k) :
    bzGridPoint c N_k m * c.h₀ = -(Real.pi / 2) + (m.val : ℝ) * Real.pi / (N_k : ℝ) := by
  have hN_pos : (0 : ℝ) < (N_k : ℝ) := Nat.cast_pos.mpr (NeZero.pos N_k)
  dsimp [bzGridPoint]
  field_simp [hh, hN_pos.ne']

/-- Nonnegativity of `cos(bzGridPoint c N_k m * c.h₀)` on the first Brillouin zone grid. -/
theorem bzGridPoint_cos_nonneg (c : AlternatingChainParams) (hh : c.h₀ ≠ 0)
    (N_k : ℕ) [NeZero N_k] (m : Fin N_k) :
    0 ≤ Real.cos (bzGridPoint c N_k m * c.h₀) := by
  rw [bzGridPoint_mul_h₀ c hh N_k m]
  apply Real.cos_nonneg_of_mem_Icc
  have hN_pos : (0 : ℝ) < (N_k : ℝ) := Nat.cast_pos.mpr (NeZero.pos N_k)
  have hm_nonneg : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg _
  have hm_lt : (m.val : ℝ) ≤ (N_k : ℝ) := (Nat.cast_lt.mpr m.isLt).le
  have hdiv_nonneg : 0 ≤ (m.val : ℝ) * Real.pi / (N_k : ℝ) := by positivity
  have hdiv_le : (m.val : ℝ) * Real.pi / (N_k : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hN_pos]
    nlinarith [Real.pi_pos]
  exact ⟨by linarith, by linarith⟩

private lemma symm2_explicit_lower_eig (a b g : ℝ) :
    let d := Real.sqrt ((a - b) ^ 2 + 4 * g ^ 2)
    let p := b - a + d
    let n := Real.sqrt (p ^ 2 + 4 * g ^ 2)
    let μ := (a + b + (-1) * d) / 2
    a * (p / n) + g * (-2 * g / n) = μ * (p / n) ∧
      g * (p / n) + b * (-2 * g / n) = μ * (-2 * g / n) := by
  intro d p n μ
  have hd2 : d ^ 2 = (a - b) ^ 2 + 4 * g ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : (a - μ) * p - 2 * g ^ 2 = 0 := by
    calc (a - μ) * p - 2 * g ^ 2
        = (d ^ 2 - ((a - b) ^ 2 + 4 * g ^ 2)) / 2 := by dsimp [μ, p]; ring
      _ = 0 := by rw [hd2]; ring
  have h2 : g * p + (b - μ) * (-2 * g) = 0 := by dsimp [μ, p]; ring
  constructor
  · exact sub_eq_zero.mp (calc a * (p / n) + g * (-2 * g / n) - μ * (p / n)
        = ((a - μ) * p - 2 * g ^ 2) / n := by ring
      _ = 0 := by rw [h1, zero_div])
  · exact sub_eq_zero.mp (calc g * (p / n) + b * (-2 * g / n) - μ * (-2 * g / n)
        = (g * p + (b - μ) * (-2 * g)) / n := by ring
      _ = 0 := by rw [h2, zero_div])

private lemma symm2_explicit_upper_eig (a b g : ℝ) :
    let d := Real.sqrt ((a - b) ^ 2 + 4 * g ^ 2)
    let p := b - a + d
    let n := Real.sqrt (p ^ 2 + 4 * g ^ 2)
    let μ := (a + b + 1 * d) / 2
    a * (2 * g / n) + g * (p / n) = μ * (2 * g / n) ∧
      g * (2 * g / n) + b * (p / n) = μ * (p / n) := by
  intro d p n μ
  have hd2 : d ^ 2 = (a - b) ^ 2 + 4 * g ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : (a - μ) * (2 * g) + g * p = 0 := by dsimp [μ, p]; ring
  have h2 : 2 * g ^ 2 + (b - μ) * p = 0 := by
    calc 2 * g ^ 2 + (b - μ) * p
        = (((a - b) ^ 2 + 4 * g ^ 2) - d ^ 2) / 2 := by dsimp [μ, p]; ring
      _ = 0 := by rw [hd2]; ring
  constructor
  · exact sub_eq_zero.mp (calc a * (2 * g / n) + g * (p / n) - μ * (2 * g / n)
        = ((a - μ) * (2 * g) + g * p) / n := by ring
      _ = 0 := by rw [h1, zero_div])
  · exact sub_eq_zero.mp (calc g * (2 * g / n) + b * (p / n) - μ * (p / n)
        = (2 * g ^ 2 + (b - μ) * p) / n := by ring
      _ = 0 := by rw [h2, zero_div])

private lemma symm2_explicit_odd_lower_eig (a b g : ℝ) :
    let d := Real.sqrt ((a - b) ^ 2 + 4 * g ^ 2)
    let p := a - b + d
    let n := Real.sqrt (p ^ 2 + 4 * g ^ 2)
    let μ := (a + b + (-1) * d) / 2
    a * (-2 * g / n) + g * (p / n) = μ * (-2 * g / n) ∧
      g * (-2 * g / n) + b * (p / n) = μ * (p / n) := by
  intro d p n μ
  have hd2 : d ^ 2 = (a - b) ^ 2 + 4 * g ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : (a - μ) * (-2 * g) + g * p = 0 := by dsimp [μ, p]; ring
  have h2 : -2 * g ^ 2 + (b - μ) * p = 0 := by
    calc -2 * g ^ 2 + (b - μ) * p
        = (d ^ 2 - ((a - b) ^ 2 + 4 * g ^ 2)) / 2 := by dsimp [μ, p]; ring
      _ = 0 := by rw [hd2]; ring
  exact ⟨sub_eq_zero.mp (calc a * (-2 * g / n) + g * (p / n) - μ * (-2 * g / n)
        = ((a - μ) * (-2 * g) + g * p) / n := by ring
      _ = 0 := by rw [h1, zero_div]),
    sub_eq_zero.mp (calc g * (-2 * g / n) + b * (p / n) - μ * (p / n)
        = (-2 * g ^ 2 + (b - μ) * p) / n := by ring
      _ = 0 := by rw [h2, zero_div])⟩

private lemma symm2_explicit_odd_upper_eig (a b g : ℝ) :
    let d := Real.sqrt ((a - b) ^ 2 + 4 * g ^ 2)
    let p := a - b + d
    let n := Real.sqrt (p ^ 2 + 4 * g ^ 2)
    let μ := (a + b + 1 * d) / 2
    a * (p / n) + g * (2 * g / n) = μ * (p / n) ∧
      g * (p / n) + b * (2 * g / n) = μ * (2 * g / n) := by
  intro d p n μ
  have hd2 : d ^ 2 = (a - b) ^ 2 + 4 * g ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : (a - μ) * p + 2 * g ^ 2 = 0 := by
    calc (a - μ) * p + 2 * g ^ 2
        = (((a - b) ^ 2 + 4 * g ^ 2) - d ^ 2) / 2 := by dsimp [μ, p]; ring
      _ = 0 := by rw [hd2]; ring
  have h2 : g * p + (b - μ) * (2 * g) = 0 := by dsimp [μ, p]; ring
  exact ⟨sub_eq_zero.mp (calc a * (p / n) + g * (2 * g / n) - μ * (p / n)
        = ((a - μ) * p + 2 * g ^ 2) / n := by ring
      _ = 0 := by rw [h1, zero_div]),
    sub_eq_zero.mp (calc g * (p / n) + b * (2 * g / n) - μ * (2 * g / n)
        = (g * p + (b - μ) * (2 * g)) / n := by ring
      _ = 0 := by rw [h2, zero_div])⟩

private lemma complex_ofReal_lincomb {a x b y μ z : ℝ} (h : a * x + b * y = μ * z) :
    (a : ℂ) * (x : ℂ) + (b : ℂ) * (y : ℂ) = (μ : ℂ) * (z : ℂ) := by
  exact_mod_cast h

private lemma mulVec_blochDynamicalMat_of_diag (c : AlternatingChainParams) (k : ℝ)
    (w : Fin 4 → ℂ) (μ : ℂ) (hdiag : chiralBlockDiagMat c k *ᵥ w = μ • w) :
    blochDynamicalMat c k *ᵥ (chiralBasisMat c k *ᵥ w) = μ • (chiralBasisMat c k *ᵥ w) := by
  calc blochDynamicalMat c k *ᵥ (chiralBasisMat c k *ᵥ w)
      = (chiralBasisMat c k * chiralBlockDiagMat c k) *ᵥ w := by
        rw [Matrix.mulVec_mulVec, blochDynamicalMat_mul_chiralBasisMat]
    _ = μ • (chiralBasisMat c k *ᵥ w) := by
        rw [← Matrix.mulVec_mulVec, hdiag, Matrix.mulVec_smul]

private lemma vec_ne_zero_of_norm_one {v : Fin 4 → ℂ}
    (hv : ∑ i : Fin 4, star (v i) * v i = 1) : v ≠ 0 := by
  intro h0
  simp [h0] at hv

/-- `kreslingEvenLowerVec c k` is a nonzero exact eigenvector of `blochDynamicalMat c k` with
eigenvalue `chiralBlockEvenEig c (-1) k`. -/
theorem kreslingEvenLowerVec_eigenvector (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0)
    (k : ℝ) (hcos : -1 < Real.cos (k * c.h₀)) :
    kreslingEvenLowerVec c k ≠ 0 ∧
      blochDynamicalMat c k *ᵥ kreslingEvenLowerVec c k =
        ((chiralBlockEvenEig c (-1) k : ℝ) : ℂ) • kreslingEvenLowerVec c k := by
  refine ⟨vec_ne_zero_of_norm_one
    (by simpa using kreslingBlochVecs_orthonormal c hm hj hκ₁ hκ₂ hγ k hcos 0 0), ?_⟩
  refine mulVec_blochDynamicalMat_of_diag c k _ _ (funext fun i ↦ ?_)
  have he := symm2_explicit_lower_eig (2 * c.κ₁ / c.m * (1 - Real.cos (k * c.h₀)))
    (2 * c.κ₂ / c.j * (1 + Real.cos (k * c.h₀)))
    (2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀))
  have he0 := complex_ofReal_lincomb he.1
  have he1 := complex_ofReal_lincomb he.2
  rw [chiralBlockDiagMat_def, chiralBlockEvenMat_def, chiralBlockEvenEig_def]
  fin_cases i
  · simpa [evenLower2D, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using he0
  · simpa [evenLower2D, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using he1
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- `kreslingOddLowerVec c k` is a nonzero exact eigenvector of `blochDynamicalMat c k` with
eigenvalue `chiralBlockOddEig c (-1) k`. -/
theorem kreslingOddLowerVec_eigenvector (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0)
    (k : ℝ) (hcos : -1 < Real.cos (k * c.h₀)) :
    kreslingOddLowerVec c k ≠ 0 ∧
      blochDynamicalMat c k *ᵥ kreslingOddLowerVec c k =
        ((chiralBlockOddEig c (-1) k : ℝ) : ℂ) • kreslingOddLowerVec c k := by
  refine ⟨vec_ne_zero_of_norm_one
    (by simpa using kreslingBlochVecs_orthonormal c hm hj hκ₁ hκ₂ hγ k hcos 1 1), ?_⟩
  refine mulVec_blochDynamicalMat_of_diag c k _ _ (funext fun i ↦ ?_)
  have ho := symm2_explicit_odd_lower_eig (2 * c.κ₁ / c.m * (1 + Real.cos (k * c.h₀)))
    (2 * c.κ₂ / c.j * (1 - Real.cos (k * c.h₀)))
    (2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀))
  have ho0 := complex_ofReal_lincomb ho.1
  have ho1 := complex_ofReal_lincomb ho.2
  rw [chiralBlockDiagMat_def, chiralBlockOddMat_def, chiralBlockOddEig_def]
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simpa [oddLower2D, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using ho0
  · simpa [oddLower2D, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using ho1

/-- `kreslingEvenUpperVec c k` is a nonzero exact eigenvector of `blochDynamicalMat c k` with
eigenvalue `chiralBlockEvenEig c 1 k`. -/
theorem kreslingEvenUpperVec_eigenvector (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0)
    (k : ℝ) (hcos : -1 < Real.cos (k * c.h₀)) :
    kreslingEvenUpperVec c k ≠ 0 ∧
      blochDynamicalMat c k *ᵥ kreslingEvenUpperVec c k =
        ((chiralBlockEvenEig c 1 k : ℝ) : ℂ) • kreslingEvenUpperVec c k := by
  refine ⟨vec_ne_zero_of_norm_one
    (by simpa using kreslingBlochVecs_orthonormal c hm hj hκ₁ hκ₂ hγ k hcos 2 2), ?_⟩
  refine mulVec_blochDynamicalMat_of_diag c k _ _ (funext fun i ↦ ?_)
  have he := symm2_explicit_upper_eig (2 * c.κ₁ / c.m * (1 - Real.cos (k * c.h₀)))
    (2 * c.κ₂ / c.j * (1 + Real.cos (k * c.h₀)))
    (2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀))
  have he0 := complex_ofReal_lincomb he.1
  have he1 := complex_ofReal_lincomb he.2
  rw [chiralBlockDiagMat_def, chiralBlockEvenMat_def, chiralBlockEvenEig_def]
  fin_cases i
  · simpa [evenUpper2D, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using he0
  · simpa [evenUpper2D, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using he1
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- `kreslingOddUpperVec c k` is a nonzero exact eigenvector of `blochDynamicalMat c k` with
eigenvalue `chiralBlockOddEig c 1 k`. -/
theorem kreslingOddUpperVec_eigenvector (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hκ₁ : 0 < c.κ₁) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0)
    (k : ℝ) (hcos : -1 < Real.cos (k * c.h₀)) :
    kreslingOddUpperVec c k ≠ 0 ∧
      blochDynamicalMat c k *ᵥ kreslingOddUpperVec c k =
        ((chiralBlockOddEig c 1 k : ℝ) : ℂ) • kreslingOddUpperVec c k := by
  refine ⟨vec_ne_zero_of_norm_one
    (by simpa using kreslingBlochVecs_orthonormal c hm hj hκ₁ hκ₂ hγ k hcos 3 3), ?_⟩
  refine mulVec_blochDynamicalMat_of_diag c k _ _ (funext fun i ↦ ?_)
  have ho := symm2_explicit_odd_upper_eig (2 * c.κ₁ / c.m * (1 + Real.cos (k * c.h₀)))
    (2 * c.κ₂ / c.j * (1 - Real.cos (k * c.h₀)))
    (2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀))
  have ho0 := complex_ofReal_lincomb ho.1
  have ho1 := complex_ofReal_lincomb ho.2
  rw [chiralBlockDiagMat_def, chiralBlockOddMat_def, chiralBlockOddEig_def]
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simpa [oddUpper2D, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using ho0
  · simpa [oddUpper2D, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using ho1

/-- The lower and upper chiral eigenvalue pairs `{μ_{+, -1}(k), μ_{-, -1}(k)}` and
`{μ_{+, +1}(k), μ_{-, +1}(k)}` span the exact lower band pair `{ω₁²(k), ω₂²(k)}` and upper band
pair `{ω₃²(k), ω₄²(k)}`. -/
theorem kreslingBlochBands_span (c : AlternatingChainParams) (k : ℝ) :
    ({chiralBlockEvenEig c (-1) k, chiralBlockOddEig c (-1) k} : Set ℝ) =
        {bandFreqSq₁ c k, bandFreqSq₂ c k} ∧
      ({chiralBlockEvenEig c 1 k, chiralBlockOddEig c 1 k} : Set ℝ) =
        {bandFreqSq₃ c k, bandFreqSq₄ c k} := by
  have hpair : ∀ x y : ℝ, ({x, y} : Set ℝ) = {min x y, max x y} := fun x y ↦ by
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, Set.pair_comm]
  exact ⟨hpair _ _, hpair _ _⟩

private lemma disc_pos_of_params {u v σ : ℝ} (hσ : σ ≠ 0) (huv : σ ^ 2 < u * v) (θ : ℝ) :
    0 < (u * (1 - Real.cos θ) - v * (1 + Real.cos θ)) ^ 2 + 4 * (σ * Real.sin θ) ^ 2 :=
  block_disc_pos_aux hσ huv (Real.cos θ) (Real.sin θ) (Real.cos_sq_add_sin_sq θ)

private lemma param_g0_sq_lt_uv (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂) :
    (2 * c.γ / Real.sqrt (c.m * c.j)) ^ 2 < (2 * c.κ₁ / c.m) * (2 * c.κ₂ / c.j) := by
  have hmj_pos : 0 < c.m * c.j := mul_pos hm hj
  have hsq : Real.sqrt (c.m * c.j) ^ 2 = c.m * c.j := Real.sq_sqrt hmj_pos.le
  calc (2 * c.γ / Real.sqrt (c.m * c.j)) ^ 2
      = 4 * c.γ ^ 2 / (c.m * c.j) := by rw [div_pow, mul_pow, hsq]; norm_num
    _ < 4 * (c.κ₁ * c.κ₂) / (c.m * c.j) := div_lt_div_of_pos_right (by linarith) hmj_pos
    _ = (2 * c.κ₁ / c.m) * (2 * c.κ₂ / c.j) := by ring

/-- Strictly positive even-block discriminant `(a_e - b_e)² + 4 g² > 0` for all wave numbers `k`
whenever `m, j > 0`, `γ ≠ 0`, and `γ² < κ₁ κ₂`. -/
theorem evenBlock_disc_pos (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hγ : c.γ ≠ 0) (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂) (k : ℝ) :
    let θ := k * c.h₀
    let ae := 2 * c.κ₁ / c.m * (1 - Real.cos θ)
    let be := 2 * c.κ₂ / c.j * (1 + Real.cos θ)
    let g := 2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin θ
    0 < (ae - be) ^ 2 + 4 * g ^ 2 := by
  have hmj : 0 < Real.sqrt (c.m * c.j) := Real.sqrt_pos.mpr (mul_pos hm hj)
  exact disc_pos_of_params (div_ne_zero (mul_ne_zero two_ne_zero hγ) hmj.ne')
    (param_g0_sq_lt_uv c hm hj hdet) (k * c.h₀)

private lemma block_eigen2D_c1 (u v σ h₀ : ℝ) (hσ : σ ≠ 0) (huv : σ ^ 2 < u * v) (hv : 0 < v) :
    let a : ℝ → ℝ := fun k ↦ u * (1 - Real.cos (k * h₀))
    let b : ℝ → ℝ := fun k ↦ v * (1 + Real.cos (k * h₀))
    let g : ℝ → ℝ := fun k ↦ σ * Real.sin (k * h₀)
    let p : ℝ → ℝ := fun k ↦ b k - a k + Real.sqrt ((a k - b k) ^ 2 + 4 * g k ^ 2)
    let n : ℝ → ℝ := fun k ↦ Real.sqrt (p k ^ 2 + 4 * g k ^ 2)
    ∃ f₁' f₂' : ℝ → ℝ,
      (∀ k, -1 < Real.cos (k * h₀) →
        HasDerivAt (fun t ↦ p t / n t) (f₁' k) k ∧
        HasDerivAt (fun t ↦ -2 * g t / n t) (f₂' k) k) ∧
      (∀ s : Set ℝ, (∀ k ∈ s, -1 < Real.cos (k * h₀)) →
        ContinuousOn f₁' s ∧ ContinuousOn f₂' s) := by
  intro a b g p n
  set Δ : ℝ → ℝ := fun k ↦ (a k - b k) ^ 2 + 4 * g k ^ 2
  set d : ℝ → ℝ := fun k ↦ Real.sqrt (Δ k)
  set M : ℝ → ℝ := fun k ↦ p k ^ 2 + 4 * g k ^ 2
  set a' : ℝ → ℝ := fun k ↦ u * (h₀ * Real.sin (k * h₀))
  set b' : ℝ → ℝ := fun k ↦ v * -(h₀ * Real.sin (k * h₀))
  set g' : ℝ → ℝ := fun k ↦ σ * (h₀ * Real.cos (k * h₀))
  set Δ' : ℝ → ℝ := fun k ↦ 2 * (a k - b k) * (a' k - b' k) + 4 * (2 * g k * g' k)
  set d' : ℝ → ℝ := fun k ↦ Δ' k / (2 * d k)
  set p' : ℝ → ℝ := fun k ↦ b' k - a' k + d' k
  set M' : ℝ → ℝ := fun k ↦ 2 * p k * p' k + 4 * (2 * g k * g' k)
  set n' : ℝ → ℝ := fun k ↦ M' k / (2 * n k)
  set f₁' : ℝ → ℝ := fun k ↦ (p' k * n k - p k * n' k) / n k ^ 2
  set f₂' : ℝ → ℝ := fun k ↦ ((-2 * g' k) * n k - (-2 * g k) * n' k) / n k ^ 2
  have hΔ_pos : ∀ k, 0 < Δ k := fun k ↦ disc_pos_of_params hσ huv (k * h₀)
  have hp_pos : ∀ k, -1 < Real.cos (k * h₀) → 0 < p k := fun k hcos ↦
    block_denom_pos_aux hv hσ (Real.cos (k * h₀)) (Real.sin (k * h₀))
      (Real.cos_sq_add_sin_sq _) hcos
  have hM_pos : ∀ k, -1 < Real.cos (k * h₀) → 0 < M k := fun k hcos ↦
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (hp_pos k hcos)) (by positivity)
  have hθ_d : ∀ k, HasDerivAt (fun t ↦ t * h₀) h₀ k := fun k ↦ by
    simpa using (hasDerivAt_id k).mul_const h₀
  have hcos_d : ∀ k, HasDerivAt (fun t ↦ Real.cos (t * h₀)) (-(h₀ * Real.sin (k * h₀))) k :=
    fun k ↦ by
      have h := (Real.hasDerivAt_cos (k * h₀)).comp k (hθ_d k)
      rwa [show -Real.sin (k * h₀) * h₀ = -(h₀ * Real.sin (k * h₀)) by ring] at h
  have hsin_d : ∀ k, HasDerivAt (fun t ↦ Real.sin (t * h₀)) (h₀ * Real.cos (k * h₀)) k :=
    fun k ↦ by
      have h := (Real.hasDerivAt_sin (k * h₀)).comp k (hθ_d k)
      rwa [show Real.cos (k * h₀) * h₀ = h₀ * Real.cos (k * h₀) by ring] at h
  have ha_d : ∀ k, HasDerivAt a (a' k) k := fun k ↦ by
    have h := ((hasDerivAt_const k (1 : ℝ)).sub (hcos_d k)).const_mul u
    rwa [show u * (0 - -(h₀ * Real.sin (k * h₀))) = a' k by dsimp [a']; ring] at h
  have hb_d : ∀ k, HasDerivAt b (b' k) k := fun k ↦ by
    have h := ((hasDerivAt_const k (1 : ℝ)).add (hcos_d k)).const_mul v
    rwa [show v * (0 + -(h₀ * Real.sin (k * h₀))) = b' k by dsimp [b']; ring] at h
  have hg_d : ∀ k, HasDerivAt g (g' k) k := fun k ↦ (hsin_d k).const_mul σ
  have hΔ_d : ∀ k, HasDerivAt Δ (Δ' k) k := fun k ↦ by
    have h := (((ha_d k).sub (hb_d k)).pow 2).add (((hg_d k).pow 2).const_mul 4)
    rwa [show ((2 : ℕ) : ℝ) * (a - b) k ^ (2 - 1) * (a' k - b' k) +
        4 * (((2 : ℕ) : ℝ) * g k ^ (2 - 1) * g' k) = Δ' k by dsimp [Δ']; norm_num] at h
  have hd_d : ∀ k, HasDerivAt d (d' k) k := fun k ↦ by
    have h := (Real.hasDerivAt_sqrt (hΔ_pos k).ne').comp k (hΔ_d k)
    rwa [show 1 / (2 * Real.sqrt (Δ k)) * Δ' k = d' k by dsimp [d', d]; ring] at h
  have hp_d : ∀ k, HasDerivAt p (p' k) k := fun k ↦ ((hb_d k).sub (ha_d k)).add (hd_d k)
  have hM_d : ∀ k, HasDerivAt M (M' k) k := fun k ↦ by
    have h := ((hp_d k).pow 2).add (((hg_d k).pow 2).const_mul 4)
    rwa [show ((2 : ℕ) : ℝ) * p k ^ (2 - 1) * p' k +
        4 * (((2 : ℕ) : ℝ) * g k ^ (2 - 1) * g' k) = M' k by dsimp [M']; norm_num] at h
  have hn_d : ∀ k, -1 < Real.cos (k * h₀) → HasDerivAt n (n' k) k := fun k hcos ↦ by
    have h := (Real.hasDerivAt_sqrt (hM_pos k hcos).ne').comp k (hM_d k)
    rwa [show 1 / (2 * Real.sqrt (M k)) * M' k = n' k by dsimp [n', n]; ring] at h
  refine ⟨f₁', f₂', fun k hcos ↦ ?_, fun s hs ↦ ?_⟩
  · have hn_ne : n k ≠ 0 := (Real.sqrt_pos.mpr (hM_pos k hcos)).ne'
    exact ⟨(hp_d k).div (hn_d k hcos) hn_ne,
      ((hg_d k).const_mul (-2)).div (hn_d k hcos) hn_ne⟩
  · have ha_c : Continuous a := by fun_prop
    have hb_c : Continuous b := by fun_prop
    have hg_c : Continuous g := by fun_prop
    have hΔ_c : Continuous Δ := by fun_prop
    have hd_c : Continuous d := hΔ_c.sqrt
    have hp_c : Continuous p := (hb_c.sub ha_c).add hd_c
    have hM_c : Continuous M := by fun_prop
    have hn_c : Continuous n := hM_c.sqrt
    have ha'_c : Continuous a' := by fun_prop
    have hb'_c : Continuous b' := by fun_prop
    have hg'_c : Continuous g' := by fun_prop
    have hΔ'_c : Continuous Δ' := by fun_prop
    have hd'_c : Continuous d' :=
      hΔ'_c.div (continuous_const.mul hd_c) fun k ↦
        mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hΔ_pos k)).ne'
    have hp'_c : Continuous p' := (hb'_c.sub ha'_c).add hd'_c
    have hM'_c : Continuous M' := by fun_prop
    have hn_ne_s : ∀ k ∈ s, n k ≠ 0 := fun k hk ↦ (Real.sqrt_pos.mpr (hM_pos k (hs k hk))).ne'
    have hn'_c : ContinuousOn n' s :=
      hM'_c.continuousOn.div (continuous_const.mul hn_c).continuousOn fun k hk ↦
        mul_ne_zero two_ne_zero (hn_ne_s k hk)
    exact ⟨((hp'_c.continuousOn.mul hn_c.continuousOn).sub
        (hp_c.continuousOn.mul hn'_c)).div (hn_c.continuousOn.pow 2)
        fun k hk ↦ pow_ne_zero 2 (hn_ne_s k hk),
      (((continuous_const.mul hg'_c).continuousOn.mul hn_c.continuousOn).sub
        ((continuous_const.mul hg_c).continuousOn.mul hn'_c)).div (hn_c.continuousOn.pow 2)
        fun k hk ↦ pow_ne_zero 2 (hn_ne_s k hk)⟩

/-- Continuous derivatives (`HasDerivAt` and `ContinuousOn`) for both components of
`evenLower2D c` on the domain `-1 < cos(k h₀)`. -/
theorem hasDerivAt_evenLower2D (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0) (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂) :
    ∃ f₁' f₂' : ℝ → ℝ,
      (∀ k, -1 < Real.cos (k * c.h₀) →
        HasDerivAt (fun t ↦ (evenLower2D c t).1) (f₁' k) k ∧
        HasDerivAt (fun t ↦ (evenLower2D c t).2) (f₂' k) k) ∧
      (∀ s : Set ℝ, (∀ k ∈ s, -1 < Real.cos (k * c.h₀)) →
        ContinuousOn f₁' s ∧ ContinuousOn f₂' s) := by
  have hmj : 0 < Real.sqrt (c.m * c.j) := Real.sqrt_pos.mpr (mul_pos hm hj)
  obtain ⟨f₁', f₂', hd, hc⟩ := block_eigen2D_c1 (2 * c.κ₁ / c.m) (2 * c.κ₂ / c.j)
    (2 * c.γ / Real.sqrt (c.m * c.j)) c.h₀
    (div_ne_zero (mul_ne_zero two_ne_zero hγ) hmj.ne') (param_g0_sq_lt_uv c hm hj hdet)
    (by positivity)
  exact ⟨f₁', f₂', fun k hcos ↦ hd k hcos, hc⟩

/-- Continuous derivatives (`HasDerivAt` and `ContinuousOn`) for both components of
`oddLower2D c` on the domain `-1 < cos(k h₀)`. -/
theorem hasDerivAt_oddLower2D (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hκ₁ : 0 < c.κ₁) (hγ : c.γ ≠ 0) (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂) :
    ∃ f₁' f₂' : ℝ → ℝ,
      (∀ k, -1 < Real.cos (k * c.h₀) →
        HasDerivAt (fun t ↦ (oddLower2D c t).1) (f₁' k) k ∧
        HasDerivAt (fun t ↦ (oddLower2D c t).2) (f₂' k) k) ∧
      (∀ s : Set ℝ, (∀ k ∈ s, -1 < Real.cos (k * c.h₀)) →
        ContinuousOn f₁' s ∧ ContinuousOn f₂' s) := by
  have hmj : 0 < Real.sqrt (c.m * c.j) := Real.sqrt_pos.mpr (mul_pos hm hj)
  obtain ⟨f₂', f₁', hd, hc⟩ := block_eigen2D_c1 (2 * c.κ₂ / c.j) (2 * c.κ₁ / c.m)
    (2 * c.γ / Real.sqrt (c.m * c.j)) c.h₀
    (div_ne_zero (mul_ne_zero two_ne_zero hγ) hmj.ne')
    (by linarith [param_g0_sq_lt_uv c hm hj hdet]) (by positivity)
  refine ⟨f₁', f₂', fun k hcos ↦ ?_, fun s hs ↦ ⟨(hc s hs).2, (hc s hs).1⟩⟩
  have hsq : ∀ t : ℝ, (2 * c.κ₁ / c.m * (1 + Real.cos (t * c.h₀)) -
        2 * c.κ₂ / c.j * (1 - Real.cos (t * c.h₀))) ^ 2 =
      (2 * c.κ₂ / c.j * (1 - Real.cos (t * c.h₀)) -
        2 * c.κ₁ / c.m * (1 + Real.cos (t * c.h₀))) ^ 2 := fun _ ↦ by ring
  have hk := hd k hcos
  refine ⟨hk.2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_),
    hk.1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)⟩
  · dsimp only [oddLower2D]; rw [hsq t]
  · dsimp only [oddLower2D]; rw [hsq t]

/-- Differentiability of both components of `evenLower2D c` at every `k` with `-1 < cos(k h₀)`. -/
theorem evenLower2D_differentiableAt (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0) (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂) (k : ℝ)
    (hcos : -1 < Real.cos (k * c.h₀)) :
    DifferentiableAt ℝ (fun t ↦ (evenLower2D c t).1) k ∧
      DifferentiableAt ℝ (fun t ↦ (evenLower2D c t).2) k := by
  obtain ⟨_, _, hd, _⟩ := hasDerivAt_evenLower2D c hm hj hκ₂ hγ hdet
  exact ⟨(hd k hcos).1.differentiableAt, (hd k hcos).2.differentiableAt⟩

/-- Differentiability of both components of `oddLower2D c` at every `k` with `-1 < cos(k h₀)`. -/
theorem oddLower2D_differentiableAt (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hκ₁ : 0 < c.κ₁) (hγ : c.γ ≠ 0) (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂) (k : ℝ)
    (hcos : -1 < Real.cos (k * c.h₀)) :
    DifferentiableAt ℝ (fun t ↦ (oddLower2D c t).1) k ∧
      DifferentiableAt ℝ (fun t ↦ (oddLower2D c t).2) k := by
  obtain ⟨_, _, hd, _⟩ := hasDerivAt_oddLower2D c hm hj hκ₁ hγ hdet
  exact ⟨(hd k hcos).1.differentiableAt, (hd k hcos).2.differentiableAt⟩

/-- Differentiability of both components of `evenUpper2D c` at every `k` with `-1 < cos(k h₀)`. -/
theorem evenUpper2D_differentiableAt (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hκ₂ : 0 < c.κ₂) (hγ : c.γ ≠ 0) (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂) (k : ℝ)
    (hcos : -1 < Real.cos (k * c.h₀)) :
    DifferentiableAt ℝ (fun t ↦ (evenUpper2D c t).1) k ∧
      DifferentiableAt ℝ (fun t ↦ (evenUpper2D c t).2) k := by
  have hd := evenLower2D_differentiableAt c hm hj hκ₂ hγ hdet k hcos
  have h1 : (fun t ↦ (evenUpper2D c t).1) = fun t ↦ -(evenLower2D c t).2 := by
    funext t; rw [evenUpper2D_def, evenLower2D_def]; dsimp only; ring
  have h2 : (fun t ↦ (evenUpper2D c t).2) = fun t ↦ (evenLower2D c t).1 := by
    funext t; rw [evenUpper2D_def, evenLower2D_def]
  rw [h1, h2]
  exact ⟨hd.2.neg, hd.1⟩

/-- Differentiability of both components of `oddUpper2D c` at every `k` with `-1 < cos(k h₀)`. -/
theorem oddUpper2D_differentiableAt (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hκ₁ : 0 < c.κ₁) (hγ : c.γ ≠ 0) (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂) (k : ℝ)
    (hcos : -1 < Real.cos (k * c.h₀)) :
    DifferentiableAt ℝ (fun t ↦ (oddUpper2D c t).1) k ∧
      DifferentiableAt ℝ (fun t ↦ (oddUpper2D c t).2) k := by
  have hd := oddLower2D_differentiableAt c hm hj hκ₁ hγ hdet k hcos
  have h1 : (fun t ↦ (oddUpper2D c t).1) = fun t ↦ (oddLower2D c t).2 := by
    funext t; rw [oddUpper2D_def, oddLower2D_def]
  have h2 : (fun t ↦ (oddUpper2D c t).2) = fun t ↦ -(oddLower2D c t).1 := by
    funext t; rw [oddUpper2D_def, oddLower2D_def]; dsimp only; ring
  rw [h1, h2]
  exact ⟨hd.2, hd.1.neg⟩

end ExactBlochEigenframes

end Papers.arxiv_2303_04323

end
