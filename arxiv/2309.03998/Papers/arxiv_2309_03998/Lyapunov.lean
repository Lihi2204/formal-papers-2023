module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Banert, Manu Upadhyaya, Pontus
   Giselsson, "The Chambolle--Pock method converges weakly with $\theta>1/2$ and
   $\tau\sigma\|L\|^2<4/(1+2\theta)$", arXiv:2309.03998, https://arxiv.org/abs/2309.03998, DOI:
   https://doi.org/10.1007/s11590-025-02250-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2309_03998.Defs

/-!
# Chambolle–Pock Primal–Dual Method: Lyapunov Coefficient and Three-Square Inequality

This module formalizes the Lyapunov energy nonnegativity and three-square descent inequality
(Lemmas 3 and 4, together with the boundary specialization from Section 6) of Banert, Upadhyaya,
and Giselsson (`arXiv:2309.03998`).

## Main declarations

* `Papers.«arxiv-2309.03998».lyapunovCoeff_nonneg` and
  `Papers.«arxiv-2309.03998».lyapunovCoeff_pos`: nonnegativity and strict positivity of the
  Lyapunov quadratic coefficient `8θ - τσ‖L‖²(4θ² + 1)` (Lemma 3).
* `Papers.«arxiv-2309.03998».lyapunovEnergy_nonneg`: nonnegativity `V_k ≥ 0` along
  Chambolle–Pock iterates (first assertion of Lemma 4).
* `Papers.«arxiv-2309.03998».lyapunov_inequality`: the three-square Lyapunov descent inequality
  bounding `V_{k+1} - V_k + F_k + G_k` (second assertion of Lemma 4).
* `Papers.«arxiv-2309.03998».lyapunov_inequality_boundary`: simplified two-square Lyapunov
  inequality on the boundary `τσ‖L‖² = 4 / (1 + 2θ)` with `θ > 1/2` (Section 6).

## Source correspondence

Read against `main.tex` (`arXiv:2309.03998`):

* `\label{lem:coeff_pos}` (lines 274–283): `Papers.«arxiv-2309.03998».lyapunovCoeff_pos`.
* `\label{lem:lyapunov-inequality}` (lines 285–400):
  `Papers.«arxiv-2309.03998».lyapunovEnergy_nonneg`,
  `Papers.«arxiv-2309.03998».lyapunov_inequality`.
* Section 6 boundary simplification (lines 537–554):
  `Papers.«arxiv-2309.03998».lyapunov_inequality_boundary`.
-/

namespace Papers.arxiv_2309_03998

public section

section Coefficients

/-- Nonnegativity of `8θ - τσ‖L‖²(4θ² + 1)` under the closed step-size condition
`θ ≥ 1/2`, `τ, σ > 0`, and `τσ‖L‖² ≤ 4 / (1 + 2θ)`. -/
theorem lyapunovCoeff_nonneg {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (L : H →L[ℝ] G)
    {τ σ θ : ℝ} (hθ : 1 / 2 ≤ θ) (hstep : τ * σ * ‖L‖ ^ 2 ≤ 4 / (1 + 2 * θ)) :
    0 ≤ 8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1) := by
  have hden : 0 < 1 + 2 * θ := by linarith
  have hquad : 0 < 4 * θ ^ 2 + 1 := by positivity
  have h1 : τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1) ≤ (4 / (1 + 2 * θ)) * (4 * θ ^ 2 + 1) :=
    mul_le_mul_of_nonneg_right hstep hquad.le
  have h2 : 0 ≤ (8 * θ - 4) / (1 + 2 * θ) := div_nonneg (by linarith) hden.le
  have hid : 8 * θ - (4 / (1 + 2 * θ)) * (4 * θ ^ 2 + 1) = (8 * θ - 4) / (1 + 2 * θ) := by
    field_simp
    ring
  linarith

/-- Lemma 3 (`\label{lem:coeff_pos}`): strict positivity `8θ - τσ‖L‖²(4θ² + 1) > 0` whenever
`θ ≥ 1/2`, `τσ‖L‖² ≤ 4 / (1 + 2θ)`, and at least one of the two inequalities is strict. -/
theorem lyapunovCoeff_pos {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (L : H →L[ℝ] G)
    {τ σ θ : ℝ} (hθ : 1 / 2 ≤ θ) (hstep : τ * σ * ‖L‖ ^ 2 ≤ 4 / (1 + 2 * θ))
    (hstrict : 1 / 2 < θ ∨ τ * σ * ‖L‖ ^ 2 < 4 / (1 + 2 * θ)) :
    0 < 8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1) := by
  have hden : 0 < 1 + 2 * θ := by linarith
  have hquad : 0 < 4 * θ ^ 2 + 1 := by positivity
  have hid : 8 * θ - (4 / (1 + 2 * θ)) * (4 * θ ^ 2 + 1) = (8 * θ - 4) / (1 + 2 * θ) := by
    field_simp
    ring
  rcases hstrict with hθ_gt | hstep_lt
  · have h1 : τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1) ≤ (4 / (1 + 2 * θ)) * (4 * θ ^ 2 + 1) :=
      mul_le_mul_of_nonneg_right hstep hquad.le
    have h2 : 0 < (8 * θ - 4) / (1 + 2 * θ) := div_pos (by linarith) hden
    linarith
  · have h1 : τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1) < (4 / (1 + 2 * θ)) * (4 * θ ^ 2 + 1) :=
      mul_lt_mul_of_pos_right hstep_lt hquad
    have h2 : 0 ≤ (8 * θ - 4) / (1 + 2 * θ) := div_nonneg (by linarith) hden.le
    linarith

end Coefficients

section PrivateInnerHelpers

private theorem norm_add_sq_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * inner ℝ a b + ‖b‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right, inner_add_right, real_inner_comm b a]
  ring

private theorem norm_sub_sq_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * inner ℝ a b + ‖b‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm b a]
  ring

private theorem norm_smul_sq_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (a : E) :
    ‖c • a‖ ^ 2 = c ^ 2 * ‖a‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private theorem inner_smul_left_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (a b : E) :
    inner ℝ (c • a) b = c * inner ℝ a b := by
  simp [inner_smul_left]

private theorem inner_smul_right_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) (c : ℝ) :
    inner ℝ a (c • b) = c * inner ℝ a b := by
  simp [inner_smul_right]

private theorem inner_neg_left_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) :
    inner ℝ (-a) b = -inner ℝ a b :=
  inner_neg_left a b

private theorem inner_neg_right_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) :
    inner ℝ a (-b) = -inner ℝ a b :=
  inner_neg_right a b

/-- First pure-Hilbert-space algebraic identity in Lemma 4 (lines 348–379 of `main.tex`). -/
private theorem lyapunov_hilbert_identity₁ {H G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (τ σ θ : ℝ) (hτ : 0 < τ) (hσ : 0 < σ)
    (u₁ u₂ dx : H) (w₁ w₂ v dy lz : G) :
    (θ - 1 / 2) * (-(1 / τ) * ‖u₂‖ ^ 2 + inner ℝ (-dy - v) w₂) +
      ((1 / τ) * inner ℝ (-u₂) (dx + u₂) + inner ℝ (-dy - v) (lz + w₂)) +
      (1 / 2) * ((1 / τ) * inner ℝ (-u₁) (-u₂) + inner ℝ (-dy) (-w₂)) +
      ((1 / σ) * inner ℝ (-v) (dy + v) + inner ℝ lz (dy + v) + θ * inner ℝ w₁ (dy + v)) +
      ((1 / (2 * τ)) * ‖dx + u₂‖ ^ 2 - (1 / (2 * τ)) * ‖dx‖ ^ 2) +
      ((1 / (2 * σ)) * ‖(dy + v) + (σ * θ) • w₂‖ ^ 2 -
        (1 / (2 * σ)) * ‖dy + (σ * θ) • w₁‖ ^ 2) +
      ((θ / (2 * τ)) * ‖u₂‖ ^ 2 - (σ * (4 * θ ^ 2 + 1) / 16) * ‖w₂‖ ^ 2 -
        (θ / (2 * τ)) * ‖u₁‖ ^ 2 + (σ * (4 * θ ^ 2 + 1) / 16) * ‖w₁‖ ^ 2) =
    -(1 / (2 * σ)) * ‖v - σ • (-(1 / 2 : ℝ) • w₂ + θ • w₁)‖ ^ 2 +
      (σ * (4 * θ ^ 2 + 1) / 16) * ‖w₂ - (4 * θ / (4 * θ ^ 2 + 1)) • w₁‖ ^ 2 -
      (θ / (2 * τ)) * ‖u₂‖ ^ 2 + (1 / (2 * τ)) * inner ℝ u₁ u₂ -
      (θ / (2 * τ)) * ‖u₁‖ ^ 2 +
      (σ * (4 * θ ^ 2 - 1) ^ 2 / (16 * (4 * θ ^ 2 + 1))) * ‖w₁‖ ^ 2 := by
  have hquad : 4 * θ ^ 2 + 1 ≠ 0 := by positivity
  simp only [norm_add_sq_real, norm_sub_sq_real, norm_smul_sq_real,
    inner_add_left, inner_add_right, inner_sub_left,
    inner_neg_left_real, inner_neg_right_real, inner_smul_left_real, inner_smul_right_real]
  rw [real_inner_self_eq_norm_sq v, real_inner_self_eq_norm_sq u₂,
    real_inner_comm u₂ u₁, real_inner_comm dx u₂, real_inner_comm v dy,
    real_inner_comm w₂ dy, real_inner_comm w₂ v, real_inner_comm w₁ w₂,
    real_inner_comm w₁ dy, real_inner_comm w₁ v, real_inner_comm lz dy,
    real_inner_comm lz v]
  set q : ℝ := 4 * θ ^ 2 + 1
  have hq : q ≠ 0 := hquad
  field_simp [hτ.ne', hσ.ne', hq]
  dsimp only [q]
  ring

/-- Second pure-Hilbert-space algebraic identity in Lemma 4 (lines 386–396 of `main.tex`). -/
private theorem lyapunov_hilbert_identity₂ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (τ σ θ normL : ℝ) (hτ : 0 < τ)
    (hcoeff : 8 * θ - τ * σ * normL ^ 2 * (4 * θ ^ 2 + 1) ≠ 0) (u₁ u₂ : H) :
    (σ * normL ^ 2 * (4 * θ ^ 2 + 1) / 16) * ‖u₂ - (4 * θ / (4 * θ ^ 2 + 1)) • u₁‖ ^ 2 -
      (θ / (2 * τ)) * ‖u₂‖ ^ 2 + (1 / (2 * τ)) * inner ℝ u₁ u₂ -
      (θ / (2 * τ)) * ‖u₁‖ ^ 2 +
      (σ * normL ^ 2 * (4 * θ ^ 2 - 1) ^ 2 / (16 * (4 * θ ^ 2 + 1))) * ‖u₁‖ ^ 2 =
    -((8 * θ - τ * σ * normL ^ 2 * (4 * θ ^ 2 + 1)) / (16 * τ)) *
        ‖u₂ - (4 * (1 - τ * σ * θ * normL ^ 2) /
          (8 * θ - τ * σ * normL ^ 2 * (4 * θ ^ 2 + 1))) • u₁‖ ^ 2 -
      ((4 * θ ^ 2 - 1) * (4 - τ * σ * normL ^ 2 * (2 * θ + 1)) *
        (4 - τ * σ * normL ^ 2 * (2 * θ - 1)) /
        (16 * τ * (8 * θ - τ * σ * normL ^ 2 * (4 * θ ^ 2 + 1)))) * ‖u₁‖ ^ 2 := by
  have hquad : 4 * θ ^ 2 + 1 ≠ 0 := by positivity
  simp only [norm_sub_sq_real, norm_smul_sq_real, inner_smul_right_real]
  rw [real_inner_comm u₂ u₁]
  set q : ℝ := 4 * θ ^ 2 + 1
  set c : ℝ := 8 * θ - τ * σ * normL ^ 2 * q
  have hq : q ≠ 0 := hquad
  have hc : c ≠ 0 := hcoeff
  field_simp [hτ.ne', hq, hc]
  dsimp only [c, q]
  ring

end PrivateInnerHelpers

section LyapunovInequality

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- First assertion of Lemma 4 (`\label{lem:lyapunov-inequality}`): under the standing convexity
assumptions and `θ ≥ 1/2`, `τ, σ > 0`, `τσ‖L‖² ≤ 4 / (1 + 2θ)`, the Lyapunov functional `V_k` is
nonnegative for every `k ≥ 0`. -/
theorem lyapunovEnergy_nonneg {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) {xStar : H} {yStar : G}
    (hkkt : IsKKTPoint f g L xStar yStar) {τ σ θ : ℝ}
    (hθ : 1 / 2 ≤ θ) (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : τ * σ * ‖L‖ ^ 2 ≤ 4 / (1 + 2 * θ)) (x₀ : H) (y₀ : G) (k : ℕ) :
    let x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
    let y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
    0 ≤ lyapunovEnergy f L τ σ θ xStar yStar x y k := by
  dsimp only
  set x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
  set y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
  have hFk : 0 ≤ primalGapSeq f L xStar yStar x k :=
    primalGapSeq_nonneg hf hf_conv hf_lsc hkkt hτ x₀ y₀ k
  have hθ_nonneg : 0 ≤ θ := by linarith
  have hterm1 : 0 ≤ θ * primalGapSeq f L xStar yStar x k := mul_nonneg hθ_nonneg hFk
  have hterm2 : 0 ≤ (1 / (2 * τ)) * ‖x (k + 1) - xStar‖ ^ 2 := by positivity
  have hterm3 :
      0 ≤ (1 / (2 * σ)) * ‖y k - yStar + (σ * θ) • (L (x (k + 1)) - L (x k))‖ ^ 2 := by
    positivity
  have hLip : ‖L (x (k + 1)) - L (x k)‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := by
    rw [← map_sub]
    have h1 : ‖L (x (k + 1) - x k)‖ ≤ ‖L‖ * ‖x (k + 1) - x k‖ := L.le_opNorm _
    calc
      ‖L (x (k + 1) - x k)‖ ^ 2 ≤ (‖L‖ * ‖x (k + 1) - x k‖) ^ 2 := by
        gcongr
      _ = ‖L‖ ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := by ring
  have hquad_nonneg : 0 ≤ σ * (4 * θ ^ 2 + 1) / 16 := by positivity
  have hcoeff := lyapunovCoeff_nonneg L hθ hstep
  have hterm45 :
      0 ≤ (θ / (2 * τ)) * ‖x (k + 1) - x k‖ ^ 2 -
        (σ * (4 * θ ^ 2 + 1) / 16) * ‖L (x (k + 1)) - L (x k)‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hLip hquad_nonneg
    have hlow :
        0 ≤ (1 / τ) * ((8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1)) / 16) *
          ‖x (k + 1) - x k‖ ^ 2 := by
      positivity
    have hid :
        (θ / (2 * τ)) * ‖x (k + 1) - x k‖ ^ 2 -
          (σ * (4 * θ ^ 2 + 1) / 16) * (‖L‖ ^ 2 * ‖x (k + 1) - x k‖ ^ 2) =
        (1 / τ) * ((8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1)) / 16) *
          ‖x (k + 1) - x k‖ ^ 2 := by
      field_simp [hτ.ne']
      ring
    linarith
  rw [lyapunovEnergy_def]
  linarith

/-- Second assertion of Lemma 4 (`\label{lem:lyapunov-inequality}`): the three-square Lyapunov
descent inequality for the extrapolated Chambolle–Pock iteration. -/
theorem lyapunov_inequality {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar) {τ σ θ : ℝ}
    (hθ : 1 / 2 ≤ θ) (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : τ * σ * ‖L‖ ^ 2 ≤ 4 / (1 + 2 * θ))
    (hstrict : 1 / 2 < θ ∨ τ * σ * ‖L‖ ^ 2 < 4 / (1 + 2 * θ))
    (x₀ : H) (y₀ : G) (k : ℕ) :
    let x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
    let y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
    let c₁ := 8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1)
    lyapunovEnergy f L τ σ θ xStar yStar x y (k + 1) -
        lyapunovEnergy f L τ σ θ xStar yStar x y k +
        primalGapSeq f L xStar yStar x k + dualGapSeq g L xStar yStar y k ≤
      -(1 / (2 * σ)) *
          ‖y (k + 1) - y k -
            σ • ((1 / 2 : ℝ) • (L (x (k + 1)) - L (x (k + 2))) -
              θ • (L (x k) - L (x (k + 1))))‖ ^ 2 -
        (c₁ / (16 * τ)) *
          ‖x (k + 2) - x (k + 1) -
            (4 * (1 - τ * σ * θ * ‖L‖ ^ 2) / c₁) • (x (k + 1) - x k)‖ ^ 2 -
        ((4 * θ ^ 2 - 1) * (4 - τ * σ * ‖L‖ ^ 2 * (2 * θ + 1)) *
          (4 - τ * σ * ‖L‖ ^ 2 * (2 * θ - 1)) / (16 * τ * c₁)) *
          ‖x (k + 1) - x k‖ ^ 2 := by
  dsimp only
  set x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
  set y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
  set u₁ := x (k + 1) - x k
  set u₂ := x (k + 2) - x (k + 1)
  set dx := x (k + 1) - xStar
  set w₁ := L (x (k + 1)) - L (x k)
  set w₂ := L (x (k + 2)) - L (x (k + 1))
  set v := y (k + 1) - y k
  set dy := y k - yStar
  set lz := L (x (k + 1)) - L xStar
  have hG := dualGapSeq_le_of_chambollePockIter (f := f) (τ := τ) (θ := θ)
    hg hg_conv hg_lsc hkkt hσ x₀ y₀ k
  have hF2 := primalGapSeq_succ_le_of_chambollePockIter (g := g) (L := L) (σ := σ) (θ := θ)
    hf hf_conv hf_lsc hkkt hτ x₀ y₀ k
  have hF3 := primalGapSeq_succ_sub_le_of_chambollePockIter (g := g) (L := L) (σ := σ) (θ := θ)
    hf hf_conv hf_lsc xStar yStar hτ x₀ y₀ k
  have hF4 := primalGapSeq_sub_succ_le_of_chambollePockIter (g := g) (L := L) (σ := σ) (θ := θ)
    hf hf_conv hf_lsc xStar yStar hτ x₀ y₀ k
  dsimp only [x, y] at hG hF2 hF3 hF4
  have hvec_u₁ : x k - x (k + 1) = -u₁ := by simp [u₁]
  have hvec_u₂ : x (k + 1) - x (k + 2) = -u₂ := by simp [u₂]
  have hvec_x2 : x (k + 2) - xStar = dx + u₂ := by simp [dx, u₂]
  have hvec_y1 : y (k + 1) - yStar = dy + v := by simp [dy, v]
  have hvec_dy : yStar - y k = -dy := by simp [dy]
  have hvec_dy1 : yStar - y (k + 1) = -dy - v := by simp [dy, v]
  have hvec_w1 : L (x k) - L (x (k + 1)) = -w₁ := by simp [w₁]
  have hvec_w2 : L (x (k + 1)) - L (x (k + 2)) = -w₂ := by simp [w₂]
  have hvec_lz2 : L (x (k + 2)) - L xStar = lz + w₂ := by simp [lz, w₂]
  have hG' : dualGapSeq g L xStar yStar y k ≤
      (1 / σ) * inner ℝ (-v) (dy + v) + inner ℝ lz (dy + v) + θ * inner ℝ w₁ (dy + v) := by
    have hv : y k - y (k + 1) = -v := by simp [v]
    rw [hv, hvec_y1] at hG
    exact hG
  have hF2' : primalGapSeq f L xStar yStar x (k + 1) ≤
      (1 / τ) * inner ℝ (-u₂) (dx + u₂) + inner ℝ (-dy - v) (lz + w₂) := by
    rw [hvec_u₂, hvec_x2, hvec_dy1, hvec_lz2] at hF2
    exact hF2
  have hF3' : primalGapSeq f L xStar yStar x (k + 1) - primalGapSeq f L xStar yStar x k ≤
      -(1 / τ) * ‖u₂‖ ^ 2 + inner ℝ (-dy - v) w₂ := by
    rw [hvec_dy1] at hF3
    exact hF3
  have hF4' : primalGapSeq f L xStar yStar x k - primalGapSeq f L xStar yStar x (k + 1) ≤
      (1 / τ) * inner ℝ (-u₁) (-u₂) + inner ℝ (-dy) (-w₂) := by
    rw [hvec_u₁, hvec_u₂, hvec_dy, hvec_w2] at hF4
    exact hF4
  have hgap_split :
      θ * primalGapSeq f L xStar yStar x (k + 1) - θ * primalGapSeq f L xStar yStar x k +
        primalGapSeq f L xStar yStar x k + dualGapSeq g L xStar yStar y k =
      (θ - 1 / 2) * (primalGapSeq f L xStar yStar x (k + 1) -
        primalGapSeq f L xStar yStar x k) +
        primalGapSeq f L xStar yStar x (k + 1) +
        (1 / 2) * (primalGapSeq f L xStar yStar x k -
          primalGapSeq f L xStar yStar x (k + 1)) +
        dualGapSeq g L xStar yStar y k := by
    ring
  have hθ_half : 0 ≤ θ - 1 / 2 := by linarith
  have hhalf_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hgap_bound := add_le_add
    (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hF3' hθ_half) hF2')
      (mul_le_mul_of_nonneg_left hF4' hhalf_nonneg))
    hG'
  have hV_diff :
      lyapunovEnergy f L τ σ θ xStar yStar x y (k + 1) -
        lyapunovEnergy f L τ σ θ xStar yStar x y k +
        primalGapSeq f L xStar yStar x k + dualGapSeq g L xStar yStar y k ≤
      (θ - 1 / 2) * (-(1 / τ) * ‖u₂‖ ^ 2 + inner ℝ (-dy - v) w₂) +
        ((1 / τ) * inner ℝ (-u₂) (dx + u₂) + inner ℝ (-dy - v) (lz + w₂)) +
        (1 / 2) * ((1 / τ) * inner ℝ (-u₁) (-u₂) + inner ℝ (-dy) (-w₂)) +
        ((1 / σ) * inner ℝ (-v) (dy + v) + inner ℝ lz (dy + v) + θ * inner ℝ w₁ (dy + v)) +
        ((1 / (2 * τ)) * ‖dx + u₂‖ ^ 2 - (1 / (2 * τ)) * ‖dx‖ ^ 2) +
        ((1 / (2 * σ)) * ‖(dy + v) + (σ * θ) • w₂‖ ^ 2 -
          (1 / (2 * σ)) * ‖dy + (σ * θ) • w₁‖ ^ 2) +
        ((θ / (2 * τ)) * ‖u₂‖ ^ 2 - (σ * (4 * θ ^ 2 + 1) / 16) * ‖w₂‖ ^ 2 -
          (θ / (2 * τ)) * ‖u₁‖ ^ 2 + (σ * (4 * θ ^ 2 + 1) / 16) * ‖w₁‖ ^ 2) := by
    rw [lyapunovEnergy_def, lyapunovEnergy_def]
    have hV_rewrite :
        θ * primalGapSeq f L xStar yStar x (k + 1) +
          (1 / (2 * τ)) * ‖x (k + 2) - xStar‖ ^ 2 +
          (1 / (2 * σ)) * ‖y (k + 1) - yStar + (σ * θ) • (L (x (k + 2)) - L (x (k + 1)))‖ ^ 2 +
          (θ / (2 * τ)) * ‖x (k + 2) - x (k + 1)‖ ^ 2 -
          (σ * (4 * θ ^ 2 + 1) / 16) * ‖L (x (k + 2)) - L (x (k + 1))‖ ^ 2 -
          (θ * primalGapSeq f L xStar yStar x k +
            (1 / (2 * τ)) * ‖x (k + 1) - xStar‖ ^ 2 +
            (1 / (2 * σ)) * ‖y k - yStar + (σ * θ) • (L (x (k + 1)) - L (x k))‖ ^ 2 +
            (θ / (2 * τ)) * ‖x (k + 1) - x k‖ ^ 2 -
            (σ * (4 * θ ^ 2 + 1) / 16) * ‖L (x (k + 1)) - L (x k)‖ ^ 2) +
          primalGapSeq f L xStar yStar x k + dualGapSeq g L xStar yStar y k =
        (θ - 1 / 2) * (primalGapSeq f L xStar yStar x (k + 1) -
          primalGapSeq f L xStar yStar x k) +
          primalGapSeq f L xStar yStar x (k + 1) +
          (1 / 2) * (primalGapSeq f L xStar yStar x k -
            primalGapSeq f L xStar yStar x (k + 1)) +
          dualGapSeq g L xStar yStar y k +
          ((1 / (2 * τ)) * ‖dx + u₂‖ ^ 2 - (1 / (2 * τ)) * ‖dx‖ ^ 2) +
          ((1 / (2 * σ)) * ‖(dy + v) + (σ * θ) • w₂‖ ^ 2 -
            (1 / (2 * σ)) * ‖dy + (σ * θ) • w₁‖ ^ 2) +
          ((θ / (2 * τ)) * ‖u₂‖ ^ 2 - (σ * (4 * θ ^ 2 + 1) / 16) * ‖w₂‖ ^ 2 -
            (θ / (2 * τ)) * ‖u₁‖ ^ 2 + (σ * (4 * θ ^ 2 + 1) / 16) * ‖w₁‖ ^ 2) := by
      simp only [← hvec_x2, ← hvec_y1, u₁, u₂, dx, w₁, w₂, dy]
      linarith [hgap_split]
    rw [hV_rewrite]
    linarith [hgap_bound]
  rw [lyapunov_hilbert_identity₁ τ σ θ hτ hσ u₁ u₂ dx w₁ w₂ v dy lz] at hV_diff
  have hLip₁ : ‖w₁‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖u₁‖ ^ 2 := by
    have hmap : w₁ = L u₁ := by simp [w₁, u₁]
    rw [hmap]
    calc
      ‖L u₁‖ ^ 2 ≤ (‖L‖ * ‖u₁‖) ^ 2 := by
        have := L.le_opNorm u₁
        gcongr
      _ = ‖L‖ ^ 2 * ‖u₁‖ ^ 2 := by ring
  have hLip₂ :
      ‖w₂ - (4 * θ / (4 * θ ^ 2 + 1)) • w₁‖ ^ 2 ≤
        ‖L‖ ^ 2 * ‖u₂ - (4 * θ / (4 * θ ^ 2 + 1)) • u₁‖ ^ 2 := by
    have hmap :
        w₂ - (4 * θ / (4 * θ ^ 2 + 1)) • w₁ = L (u₂ - (4 * θ / (4 * θ ^ 2 + 1)) • u₁) := by
      simp [w₁, w₂, u₁, u₂]
    rw [hmap]
    calc
      ‖L (u₂ - (4 * θ / (4 * θ ^ 2 + 1)) • u₁)‖ ^ 2 ≤
          (‖L‖ * ‖u₂ - (4 * θ / (4 * θ ^ 2 + 1)) • u₁‖) ^ 2 := by
        have := L.le_opNorm (u₂ - (4 * θ / (4 * θ ^ 2 + 1)) • u₁)
        gcongr
      _ = ‖L‖ ^ 2 * ‖u₂ - (4 * θ / (4 * θ ^ 2 + 1)) • u₁‖ ^ 2 := by ring
  have hquad_nonneg : 0 ≤ σ * (4 * θ ^ 2 + 1) / 16 := by positivity
  have hsq_nonneg : 0 ≤ σ * (4 * θ ^ 2 - 1) ^ 2 / (16 * (4 * θ ^ 2 + 1)) := by positivity
  have hcoeff_pos := lyapunovCoeff_pos L hθ hstep hstrict
  have hV_lip :
      lyapunovEnergy f L τ σ θ xStar yStar x y (k + 1) -
        lyapunovEnergy f L τ σ θ xStar yStar x y k +
        primalGapSeq f L xStar yStar x k + dualGapSeq g L xStar yStar y k ≤
      -(1 / (2 * σ)) * ‖v - σ • (-(1 / 2 : ℝ) • w₂ + θ • w₁)‖ ^ 2 +
        ((σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1) / 16) * ‖u₂ - (4 * θ / (4 * θ ^ 2 + 1)) • u₁‖ ^ 2 -
          (θ / (2 * τ)) * ‖u₂‖ ^ 2 + (1 / (2 * τ)) * inner ℝ u₁ u₂ -
          (θ / (2 * τ)) * ‖u₁‖ ^ 2 +
          (σ * ‖L‖ ^ 2 * (4 * θ ^ 2 - 1) ^ 2 / (16 * (4 * θ ^ 2 + 1))) * ‖u₁‖ ^ 2) := by
    have hb1 :
        (σ * (4 * θ ^ 2 + 1) / 16) * ‖w₂ - (4 * θ / (4 * θ ^ 2 + 1)) • w₁‖ ^ 2 ≤
          (σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1) / 16) * ‖u₂ - (4 * θ / (4 * θ ^ 2 + 1)) • u₁‖ ^ 2 := by
      calc
        (σ * (4 * θ ^ 2 + 1) / 16) * ‖w₂ - (4 * θ / (4 * θ ^ 2 + 1)) • w₁‖ ^ 2 ≤
            (σ * (4 * θ ^ 2 + 1) / 16) * (‖L‖ ^ 2 * ‖u₂ - (4 * θ / (4 * θ ^ 2 + 1)) • u₁‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hLip₂ hquad_nonneg
        _ = (σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1) / 16) *
            ‖u₂ - (4 * θ / (4 * θ ^ 2 + 1)) • u₁‖ ^ 2 := by
          ring
    have hb2 :
        (σ * (4 * θ ^ 2 - 1) ^ 2 / (16 * (4 * θ ^ 2 + 1))) * ‖w₁‖ ^ 2 ≤
          (σ * ‖L‖ ^ 2 * (4 * θ ^ 2 - 1) ^ 2 / (16 * (4 * θ ^ 2 + 1))) * ‖u₁‖ ^ 2 := by
      calc
        (σ * (4 * θ ^ 2 - 1) ^ 2 / (16 * (4 * θ ^ 2 + 1))) * ‖w₁‖ ^ 2 ≤
            (σ * (4 * θ ^ 2 - 1) ^ 2 / (16 * (4 * θ ^ 2 + 1))) * (‖L‖ ^ 2 * ‖u₁‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hLip₁ hsq_nonneg
        _ = (σ * ‖L‖ ^ 2 * (4 * θ ^ 2 - 1) ^ 2 / (16 * (4 * θ ^ 2 + 1))) * ‖u₁‖ ^ 2 := by
          ring
    linarith
  rw [lyapunov_hilbert_identity₂ τ σ θ ‖L‖ hτ hcoeff_pos.ne' u₁ u₂] at hV_lip
  have hw_eq : -(1 / 2 : ℝ) • w₂ + θ • w₁ =
      (1 / 2 : ℝ) • (L (x (k + 1)) - L (x (k + 2))) - θ • (L (x k) - L (x (k + 1))) := by
    dsimp only [w₁, w₂]
    module
  rw [hw_eq] at hV_lip
  dsimp only [u₁, u₂, v, x, y] at hV_lip
  linarith

/-- Boundary specialization of Lemma 4 (Section 6, lines 537–554 of `main.tex`):
when `θ > 1/2`, `τ, σ > 0`, and `τσ‖L‖² = 4 / (1 + 2θ)`, the Lyapunov inequality simplifies to
two nonpositive quadratic terms with `(2θ - 1) / (4τ(1 + 2θ)) * ‖x_{k+2} - x_k‖²`. -/
theorem lyapunov_inequality_boundary {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar) {τ σ θ : ℝ}
    (hθ : 1 / 2 < θ) (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : τ * σ * ‖L‖ ^ 2 = 4 / (1 + 2 * θ)) (x₀ : H) (y₀ : G) (k : ℕ) :
    let x := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).1
    let y := fun n ↦ (chambollePockIter f g L τ σ θ x₀ y₀ n).2
    lyapunovEnergy f L τ σ θ xStar yStar x y (k + 1) -
        lyapunovEnergy f L τ σ θ xStar yStar x y k +
        primalGapSeq f L xStar yStar x k + dualGapSeq g L xStar yStar y k ≤
      -(1 / (2 * σ)) *
          ‖y (k + 1) - y k -
            σ • ((1 / 2 : ℝ) • (L (x (k + 1)) - L (x (k + 2))) -
              θ • (L (x k) - L (x (k + 1))))‖ ^ 2 -
        ((2 * θ - 1) / (4 * τ * (1 + 2 * θ))) * ‖x (k + 2) - x k‖ ^ 2 := by
  dsimp only
  have hden : 1 + 2 * θ ≠ 0 := by linarith
  have hlyap := lyapunov_inequality hf hf_conv hf_lsc hg hg_conv hg_lsc hkkt
    hθ.le hτ hσ hstep.le (Or.inl hθ) x₀ y₀ k
  dsimp only at hlyap
  have hc1 :
      (8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1)) / (16 * τ) =
        (2 * θ - 1) / (4 * τ * (1 + 2 * θ)) := by
    rw [hstep]
    field_simp [hτ.ne', hden]
    ring
  have hc2 :
      4 * (1 - τ * σ * θ * ‖L‖ ^ 2) / (8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1)) = -1 := by
    have hmul : τ * σ * θ * ‖L‖ ^ 2 = (4 / (1 + 2 * θ)) * θ := by
      calc
        τ * σ * θ * ‖L‖ ^ 2 = (τ * σ * ‖L‖ ^ 2) * θ := by ring
        _ = (4 / (1 + 2 * θ)) * θ := by rw [hstep]
    rw [hmul, hstep]
    have hdenom_ne : 8 * θ - (4 / (1 + 2 * θ)) * (4 * θ ^ 2 + 1) ≠ 0 := by
      have hpos : 0 < (8 * θ - 4) / (1 + 2 * θ) := div_pos (by linarith) (by linarith)
      have hid : 8 * θ - (4 / (1 + 2 * θ)) * (4 * θ ^ 2 + 1) = (8 * θ - 4) / (1 + 2 * θ) := by
        field_simp [hden]
        ring
      linarith
    rw [div_eq_iff hdenom_ne]
    field_simp [hden]
    ring
  have hc3 :
      (4 * θ ^ 2 - 1) * (4 - τ * σ * ‖L‖ ^ 2 * (2 * θ + 1)) *
        (4 - τ * σ * ‖L‖ ^ 2 * (2 * θ - 1)) /
        (16 * τ * (8 * θ - τ * σ * ‖L‖ ^ 2 * (4 * θ ^ 2 + 1))) = 0 := by
    have hzero : 4 - τ * σ * ‖L‖ ^ 2 * (2 * θ + 1) = 0 := by
      rw [hstep]
      field_simp [hden]
      ring
    simp [hzero]
  rw [hc1, hc2, hc3, zero_mul, sub_zero] at hlyap
  have hdiff :
      (chambollePockIter f g L τ σ θ x₀ y₀ (k + 2)).1 -
        (chambollePockIter f g L τ σ θ x₀ y₀ (k + 1)).1 -
        (-1 : ℝ) • ((chambollePockIter f g L τ σ θ x₀ y₀ (k + 1)).1 -
          (chambollePockIter f g L τ σ θ x₀ y₀ k).1) =
      (chambollePockIter f g L τ σ θ x₀ y₀ (k + 2)).1 -
        (chambollePockIter f g L τ σ θ x₀ y₀ k).1 := by
    rw [neg_one_smul, sub_neg_eq_add]
    abel
  simpa only [hdiff] using hlyap

end LyapunovInequality

end

end Papers.arxiv_2309_03998
