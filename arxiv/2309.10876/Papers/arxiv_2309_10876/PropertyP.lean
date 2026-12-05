

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ross J. Kang, Matthieu Rosenfeld, "On
   Vizing's problem for triangle-free graphs", arXiv:2309.10876,
   https://arxiv.org/abs/2309.10876. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ReedConjecture
public import Papers.arxiv_2309_10876.Convexity

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-!
# Property `(P)`, Explicit Threshold `524`, and Molloy's Asymptotic Regime

Formalization (under standard Lean axioms) of Property `(P)`, its evaluation bridge to
`Real.hurleyPirotConvexFn`, the
explicit verification for `(524, 8, 1, ⌈(δ + 1) / 2⌉₊ + 1)` together with sharpness at `δ = 523`,
and the asymptotic `(1 + ε) Δ / log Δ` Property `(P)` witness underlying Molloy's triangle-free
colouring theorem, from Ross J. Kang and Matthieu Rosenfeld, *On Vizing's problem for triangle-free
graphs* (`arXiv:2309.10876`, `vizingq.tex`).

## Main declarations

- **Pointwise and uniform Property `(P)`**:
  - `SimpleGraph.HasPropertyPAt`: pointwise Property `(P)` at degree parameter `δ` with
    `SimpleGraph.hasPropertyPAt_def`, `SimpleGraph.hasPropertyPAt_iff`, order projections
    (`SimpleGraph.HasPropertyPAt.t_pos`, `SimpleGraph.HasPropertyPAt.t_lt_ell`,
    `SimpleGraph.HasPropertyPAt.ell_lt_k`, `SimpleGraph.HasPropertyPAt.k_lt_delta`,
    `SimpleGraph.HasPropertyPAt.ell_pos`, `SimpleGraph.HasPropertyPAt.k_pos`,
    `SimpleGraph.HasPropertyPAt.delta_pos`, `SimpleGraph.HasPropertyPAt.le_mul_rpow`),
    strict positivity `SimpleGraph.HasPropertyPAt.sub_mul_div_pos`, and convex-function bridge
    `SimpleGraph.HasPropertyPAt.le_hurleyPirotConvexFn`.
  - `SimpleGraph.HasPropertyP`: uniform Property `(P)` for all `δ ≥ Δ₀` with
    `SimpleGraph.hasPropertyP_def`, `SimpleGraph.hasPropertyP_iff`,
    `SimpleGraph.hasPropertyP_iff_forall_hasPropertyPAt`,
    `SimpleGraph.HasPropertyP.hasPropertyPAt`, `SimpleGraph.HasPropertyP.mono_delta0`,
    `SimpleGraph.HasPropertyP.t_pos`, `SimpleGraph.HasPropertyP.ell_pos`,
    `SimpleGraph.HasPropertyP.delta0_pos`, and
    `SimpleGraph.HasPropertyP.le_hurleyPirotConvexFn`.
- **Explicit threshold `Δ₀ = 524` and sharpness at `Δ₀ = 523`**:
  - `SimpleGraph.hasPropertyP_524_8_1_vizingTriangleFreeBound` and
    `SimpleGraph.hasPropertyP_524_8_1_ceil`: `(524, 8, 1, k)` satisfies Property `(P)` for
    `k(δ) = ⌈(δ + 1) / 2⌉₊ + 1 = vizingTriangleFreeBound δ`.
  - `SimpleGraph.not_hasPropertyPAt_523_8_1` and
    `SimpleGraph.not_hasPropertyP_523_8_1_vizingTriangleFreeBound`: sharpness of `Δ₀ = 524` for
    `(ℓ, t) = (8, 1)`.
- **Molloy's asymptotic `(1 + ε) Δ / log Δ` regime**:
  - `SimpleGraph.eventually_exists_hasPropertyPAt_molloy`: for every `ε > 0`, eventually as
    `Δ → ∞`, there exist `ℓ, t : ℕ` satisfying `HasPropertyPAt Δ ℓ t ⌊(1 + ε) * Δ / Real.log Δ⌋₊`.

## Source correspondence

Corresponds to `vizingq.tex`:
- Property `(P)` definition (lines 153–157) and Hurley--Pirot convex-function specialization
  (lines 203, 217–219): `SimpleGraph.HasPropertyPAt`, `SimpleGraph.HasPropertyP`,
  `SimpleGraph.HasPropertyPAt.le_hurleyPirotConvexFn`,
  `SimpleGraph.HasPropertyP.le_hurleyPirotConvexFn`.
- Explicit verification for `(524, 8, 1, k)` (Lemma 8, lines 222–240) and sharpness at `δ = 523`:
  `SimpleGraph.hasPropertyP_524_8_1_vizingTriangleFreeBound`,
  `SimpleGraph.hasPropertyP_524_8_1_ceil`, `SimpleGraph.not_hasPropertyPAt_523_8_1`,
  `SimpleGraph.not_hasPropertyP_523_8_1_vizingTriangleFreeBound`.
- `\label{thm:molloy}` (lines 46–48, asymptotic Property `(P)` parameter regime via Hurley and
  Pirot's method, lines 55–56): `SimpleGraph.eventually_exists_hasPropertyPAt_molloy`.

-/

@[expose] public section

namespace Papers.arxiv_2309_10876

open SimpleGraph

/-! ### 1. Pointwise and Uniform Property `(P)` -/

section Defs

/-- Pointwise Property `(P)` at degree parameter `δ` for integer parameters `ℓ`, `t`, and list-size
value `k`: `0 < t < ℓ < k < δ` together with the colouring-extension inequality
`(ℓ : ℝ) ≤ (k - t * δ / ℓ) * (1 - 1 / (t + 1)) ^ ((t + 1) * (δ - t * δ / ℓ) / (k - t * δ / ℓ))`. -/
def HasPropertyPAt (δ ℓ t k : ℕ) : Prop :=
  0 < t ∧ t < ℓ ∧ ℓ < k ∧ k < δ ∧
    (ℓ : ℝ) ≤ ((k : ℝ) - (t : ℝ) * δ / ℓ) *
      (1 - 1 / ((t : ℝ) + 1)) ^
        (((t : ℝ) + 1) * ((δ : ℝ) - (t : ℝ) * δ / ℓ) /
          ((k : ℝ) - (t : ℝ) * δ / ℓ))

/-- Definitional expansion of `SimpleGraph.HasPropertyPAt`. -/
theorem hasPropertyPAt_def (δ ℓ t k : ℕ) :
    HasPropertyPAt δ ℓ t k =
      (0 < t ∧ t < ℓ ∧ ℓ < k ∧ k < δ ∧
        (ℓ : ℝ) ≤ ((k : ℝ) - (t : ℝ) * δ / ℓ) *
          (1 - 1 / ((t : ℝ) + 1)) ^
            (((t : ℝ) + 1) * ((δ : ℝ) - (t : ℝ) * δ / ℓ) /
              ((k : ℝ) - (t : ℝ) * δ / ℓ))) :=
  rfl

@[simp, grind =]
theorem hasPropertyPAt_iff {δ ℓ t k : ℕ} :
    HasPropertyPAt δ ℓ t k ↔
      0 < t ∧ t < ℓ ∧ ℓ < k ∧ k < δ ∧
        (ℓ : ℝ) ≤ ((k : ℝ) - (t : ℝ) * δ / ℓ) *
          (1 - 1 / ((t : ℝ) + 1)) ^
            (((t : ℝ) + 1) * ((δ : ℝ) - (t : ℝ) * δ / ℓ) /
              ((k : ℝ) - (t : ℝ) * δ / ℓ)) :=
  Iff.rfl

/-- Under `HasPropertyPAt δ ℓ t k`, `t` is strictly positive. -/
theorem HasPropertyPAt.t_pos {δ ℓ t k : ℕ} (hP : HasPropertyPAt δ ℓ t k) : 0 < t :=
  hP.1

/-- Under `HasPropertyPAt δ ℓ t k`, `t < ℓ`. -/
theorem HasPropertyPAt.t_lt_ell {δ ℓ t k : ℕ} (hP : HasPropertyPAt δ ℓ t k) : t < ℓ :=
  hP.2.1

/-- Under `HasPropertyPAt δ ℓ t k`, `ℓ < k`. -/
theorem HasPropertyPAt.ell_lt_k {δ ℓ t k : ℕ} (hP : HasPropertyPAt δ ℓ t k) : ℓ < k :=
  hP.2.2.1

/-- Under `HasPropertyPAt δ ℓ t k`, `k < δ`. -/
theorem HasPropertyPAt.k_lt_delta {δ ℓ t k : ℕ} (hP : HasPropertyPAt δ ℓ t k) : k < δ :=
  hP.2.2.2.1

/-- Under `HasPropertyPAt δ ℓ t k`, `ℓ` is strictly positive. -/
theorem HasPropertyPAt.ell_pos {δ ℓ t k : ℕ} (hP : HasPropertyPAt δ ℓ t k) : 0 < ℓ :=
  hP.t_pos.trans hP.t_lt_ell

/-- Under `HasPropertyPAt δ ℓ t k`, `k` is strictly positive. -/
theorem HasPropertyPAt.k_pos {δ ℓ t k : ℕ} (hP : HasPropertyPAt δ ℓ t k) : 0 < k :=
  hP.ell_pos.trans hP.ell_lt_k

/-- Under `HasPropertyPAt δ ℓ t k`, `δ` is strictly positive. -/
theorem HasPropertyPAt.delta_pos {δ ℓ t k : ℕ} (hP : HasPropertyPAt δ ℓ t k) : 0 < δ :=
  hP.k_pos.trans hP.k_lt_delta

/-- Under `HasPropertyPAt δ ℓ t k`, the exponential lower bound on `ℓ` holds. -/
theorem HasPropertyPAt.le_mul_rpow {δ ℓ t k : ℕ} (hP : HasPropertyPAt δ ℓ t k) :
    (ℓ : ℝ) ≤ ((k : ℝ) - (t : ℝ) * δ / ℓ) *
      (1 - 1 / ((t : ℝ) + 1)) ^
        (((t : ℝ) + 1) * ((δ : ℝ) - (t : ℝ) * δ / ℓ) /
          ((k : ℝ) - (t : ℝ) * δ / ℓ)) :=
  hP.2.2.2.2

private lemma one_sub_one_div_add_one_pos {t : ℕ} (ht : 0 < t) :
    0 < 1 - 1 / ((t : ℝ) + 1) := by
  have ht_real : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hb : (1 : ℝ) < (t : ℝ) + 1 := by linarith
  have hb0 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  exact sub_pos.mpr ((div_lt_one hb0).mpr hb)

/-- Under `HasPropertyPAt δ ℓ t k`, the slack term `(k : ℝ) - (t : ℝ) * δ / ℓ` is strictly
positive, since `0 < (ℓ : ℝ)` and the exponential factor is strictly positive. -/
theorem HasPropertyPAt.sub_mul_div_pos {δ ℓ t k : ℕ} (hP : HasPropertyPAt δ ℓ t k) :
    0 < (k : ℝ) - (t : ℝ) * δ / ℓ := by
  have hℓ : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hP.ell_pos
  have hbase : 0 < 1 - 1 / ((t : ℝ) + 1) := one_sub_one_div_add_one_pos hP.t_pos
  have hpow :
      0 < (1 - 1 / ((t : ℝ) + 1)) ^
        (((t : ℝ) + 1) * ((δ : ℝ) - (t : ℝ) * δ / ℓ) /
          ((k : ℝ) - (t : ℝ) * δ / ℓ)) :=
    Real.rpow_pos_of_pos hbase _
  exact (mul_pos_iff_of_pos_right hpow).mp (hℓ.trans_le hP.le_mul_rpow)

/-- Pointwise Property `(P)` implies that `(ℓ : ℝ)` is bounded above by `Real.hurleyPirotConvexFn`
at parameters `c = (1 - 1 / (t + 1)) ^ (t + 1)`, `a = δ - k`, `b = t + 1`, and
`z = k - t * δ / ℓ`. -/
theorem HasPropertyPAt.le_hurleyPirotConvexFn {δ ℓ t k : ℕ}
    (hP : HasPropertyPAt δ ℓ t k) :
    (ℓ : ℝ) ≤ hurleyPirotConvexFn
      ((1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1))
      ((δ : ℝ) - k)
      ((t : ℝ) + 1)
      ((k : ℝ) - (t : ℝ) * δ / ℓ) := by
  have ht_real : (0 : ℝ) < t := Nat.cast_pos.mpr hP.t_pos
  have hb : (1 : ℝ) < (t : ℝ) + 1 := by linarith
  have hbase : 0 < 1 - 1 / ((t : ℝ) + 1) := one_sub_one_div_add_one_pos hP.t_pos
  have hc : 0 ≤ (1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1) :=
    Real.rpow_nonneg hbase.le _
  have hz : 0 < (k : ℝ) - (t : ℝ) * δ / ℓ := hP.sub_mul_div_pos
  have hz_ne : (k : ℝ) - (t : ℝ) * δ / ℓ ≠ 0 := hz.ne'
  rw [hurleyPirotConvexFn_of_pos hc hb hz]
  have hrhs :
      (1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1) * ((k : ℝ) - (t : ℝ) * δ / ℓ) *
        (1 - 1 / ((t : ℝ) + 1)) ^
          (((δ : ℝ) - k) * ((t : ℝ) + 1) / ((k : ℝ) - (t : ℝ) * δ / ℓ)) =
        ((k : ℝ) - (t : ℝ) * δ / ℓ) *
          (1 - 1 / ((t : ℝ) + 1)) ^
            (((t : ℝ) + 1) * ((δ : ℝ) - (t : ℝ) * δ / ℓ) /
              ((k : ℝ) - (t : ℝ) * δ / ℓ)) := by
    calc
      (1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1) * ((k : ℝ) - (t : ℝ) * δ / ℓ) *
          (1 - 1 / ((t : ℝ) + 1)) ^
            (((δ : ℝ) - k) * ((t : ℝ) + 1) / ((k : ℝ) - (t : ℝ) * δ / ℓ))
        = ((k : ℝ) - (t : ℝ) * δ / ℓ) *
            ((1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1) *
              (1 - 1 / ((t : ℝ) + 1)) ^
                (((δ : ℝ) - k) * ((t : ℝ) + 1) / ((k : ℝ) - (t : ℝ) * δ / ℓ))) := by ring
      _ = ((k : ℝ) - (t : ℝ) * δ / ℓ) *
            (1 - 1 / ((t : ℝ) + 1)) ^
              (((t : ℝ) + 1) +
                ((δ : ℝ) - k) * ((t : ℝ) + 1) / ((k : ℝ) - (t : ℝ) * δ / ℓ)) := by
            rw [← Real.rpow_add hbase]
      _ = ((k : ℝ) - (t : ℝ) * δ / ℓ) *
            (1 - 1 / ((t : ℝ) + 1)) ^
              (((t : ℝ) + 1) * ((δ : ℝ) - (t : ℝ) * δ / ℓ) /
                ((k : ℝ) - (t : ℝ) * δ / ℓ)) := by
            congr 2
            field_simp [hz_ne]
            ring
  rw [hrhs]
  exact hP.le_mul_rpow

/-- Uniform Property `(P)` for degree threshold `Δ₀`, parameters `ℓ`, `t`, and list-size function
`k : ℕ → ℕ`: for every integer `δ ≥ Δ₀`, `0 < t < ℓ < k δ < δ` and
`(ℓ : ℝ) ≤ (k δ - t * δ / ℓ) * (1 - 1 / (t + 1)) ^ ((t + 1) * (δ - t * δ / ℓ) / (k δ - t * δ / ℓ))`.
-/
def HasPropertyP (Δ₀ ℓ t : ℕ) (k : ℕ → ℕ) : Prop :=
  ∀ δ : ℕ, Δ₀ ≤ δ →
    0 < t ∧ t < ℓ ∧ ℓ < k δ ∧ k δ < δ ∧
      (ℓ : ℝ) ≤ ((k δ : ℝ) - (t : ℝ) * δ / ℓ) *
        (1 - 1 / ((t : ℝ) + 1)) ^
          (((t : ℝ) + 1) * ((δ : ℝ) - (t : ℝ) * δ / ℓ) /
            ((k δ : ℝ) - (t : ℝ) * δ / ℓ))

/-- Definitional expansion of `SimpleGraph.HasPropertyP`. -/
theorem hasPropertyP_def (Δ₀ ℓ t : ℕ) (k : ℕ → ℕ) :
    HasPropertyP Δ₀ ℓ t k =
      (∀ δ : ℕ, Δ₀ ≤ δ →
        0 < t ∧ t < ℓ ∧ ℓ < k δ ∧ k δ < δ ∧
          (ℓ : ℝ) ≤ ((k δ : ℝ) - (t : ℝ) * δ / ℓ) *
            (1 - 1 / ((t : ℝ) + 1)) ^
              (((t : ℝ) + 1) * ((δ : ℝ) - (t : ℝ) * δ / ℓ) /
                ((k δ : ℝ) - (t : ℝ) * δ / ℓ))) :=
  rfl

@[simp, grind =]
theorem hasPropertyP_iff {Δ₀ ℓ t : ℕ} {k : ℕ → ℕ} :
    HasPropertyP Δ₀ ℓ t k ↔
      ∀ δ : ℕ, Δ₀ ≤ δ →
        0 < t ∧ t < ℓ ∧ ℓ < k δ ∧ k δ < δ ∧
          (ℓ : ℝ) ≤ ((k δ : ℝ) - (t : ℝ) * δ / ℓ) *
            (1 - 1 / ((t : ℝ) + 1)) ^
              (((t : ℝ) + 1) * ((δ : ℝ) - (t : ℝ) * δ / ℓ) /
                ((k δ : ℝ) - (t : ℝ) * δ / ℓ)) :=
  Iff.rfl

/-- `HasPropertyP Δ₀ ℓ t k` holds if and only if `HasPropertyPAt δ ℓ t (k δ)` holds for every
`δ ≥ Δ₀`. -/
theorem hasPropertyP_iff_forall_hasPropertyPAt {Δ₀ ℓ t : ℕ} {k : ℕ → ℕ} :
    HasPropertyP Δ₀ ℓ t k ↔ ∀ δ : ℕ, Δ₀ ≤ δ → HasPropertyPAt δ ℓ t (k δ) :=
  Iff.rfl

/-- Specializing `HasPropertyP Δ₀ ℓ t k` at any `δ ≥ Δ₀` yields `HasPropertyPAt δ ℓ t (k δ)`. -/
theorem HasPropertyP.hasPropertyPAt {Δ₀ ℓ t : ℕ} {k : ℕ → ℕ}
    (hP : HasPropertyP Δ₀ ℓ t k) {δ : ℕ} (hδ : Δ₀ ≤ δ) :
    HasPropertyPAt δ ℓ t (k δ) :=
  hP δ hδ

/-- Monotonicity of `HasPropertyP` in the lower degree threshold `Δ₀`. -/
theorem HasPropertyP.mono_delta0 {Δ₀ Δ₀' ℓ t : ℕ} {k : ℕ → ℕ}
    (hP : HasPropertyP Δ₀ ℓ t k) (hΔ : Δ₀ ≤ Δ₀') :
    HasPropertyP Δ₀' ℓ t k :=
  fun δ hδ ↦ hP δ (hΔ.trans hδ)

/-- Under `HasPropertyP Δ₀ ℓ t k`, `t` is strictly positive. -/
theorem HasPropertyP.t_pos {Δ₀ ℓ t : ℕ} {k : ℕ → ℕ} (hP : HasPropertyP Δ₀ ℓ t k) :
    0 < t :=
  (hP.hasPropertyPAt le_rfl).t_pos

/-- Under `HasPropertyP Δ₀ ℓ t k`, `ℓ` is strictly positive. -/
theorem HasPropertyP.ell_pos {Δ₀ ℓ t : ℕ} {k : ℕ → ℕ} (hP : HasPropertyP Δ₀ ℓ t k) :
    0 < ℓ :=
  (hP.hasPropertyPAt le_rfl).ell_pos

/-- Under `HasPropertyP Δ₀ ℓ t k`, the degree threshold `Δ₀` is strictly positive. -/
theorem HasPropertyP.delta0_pos {Δ₀ ℓ t : ℕ} {k : ℕ → ℕ} (hP : HasPropertyP Δ₀ ℓ t k) :
    0 < Δ₀ :=
  (hP.hasPropertyPAt le_rfl).delta_pos

/-- Under `HasPropertyP Δ₀ ℓ t k`, for every `δ ≥ Δ₀`, `(ℓ : ℝ)` is bounded above by
`Real.hurleyPirotConvexFn` at `z = k δ - t * δ / ℓ`. -/
theorem HasPropertyP.le_hurleyPirotConvexFn {Δ₀ ℓ t : ℕ} {k : ℕ → ℕ}
    (hP : HasPropertyP Δ₀ ℓ t k) {δ : ℕ} (hδ : Δ₀ ≤ δ) :
    (ℓ : ℝ) ≤ hurleyPirotConvexFn
      ((1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1))
      ((δ : ℝ) - k δ)
      ((t : ℝ) + 1)
      ((k δ : ℝ) - (t : ℝ) * δ / ℓ) :=
  (hP.hasPropertyPAt hδ).le_hurleyPirotConvexFn

end Defs

/-! ### 2. Explicit Threshold `Δ₀ = 524` and Sharpness at `Δ₀ = 523` -/

section Threshold524

private lemma two_rpow_div_pow_eq {p q : ℕ} (hq : 0 < q) :
    ((2 : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q = (2 : ℝ) ^ p := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [← Real.rpow_natCast ((2 : ℝ) ^ ((p : ℝ) / (q : ℝ))) q,
    ← Real.rpow_mul two_pos.le, div_mul_cancel₀ _ hq_ne, Real.rpow_natCast]

private lemma one_half_rpow_eq_inv_two_rpow (x : ℝ) :
    (1 / 2 : ℝ) ^ x = ((2 : ℝ) ^ x)⁻¹ := by
  rw [one_div, Real.inv_rpow two_pos.le]

private lemma eight_le_mul_one_half_rpow {z₀ z e : ℝ} {p q : ℕ}
    (hq : 0 < q) (hz₀ : 0 < z₀) (hz : z₀ ≤ z) (he : e ≤ (p : ℝ) / (q : ℝ))
    (hpow : (8 : ℝ) ^ q * (2 : ℝ) ^ p ≤ z₀ ^ q) :
    (8 : ℝ) ≤ z * (1 / 2 : ℝ) ^ e := by
  have h2pow_pos : 0 < (2 : ℝ) ^ ((p : ℝ) / (q : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have h2e_pos : 0 < (2 : ℝ) ^ e := Real.rpow_pos_of_pos two_pos _
  have h2e_le : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ ((p : ℝ) / (q : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two he
  have h_inv_le : ((2 : ℝ) ^ ((p : ℝ) / (q : ℝ)))⁻¹ ≤ ((2 : ℝ) ^ e)⁻¹ :=
    inv_anti₀ h2e_pos h2e_le
  have h_lhs_le_z₀ : (8 : ℝ) * (2 : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ z₀ := by
    rw [← pow_le_pow_iff_left₀ (by positivity) hz₀.le hq.ne', mul_pow, two_rpow_div_pow_eq hq]
    exact hpow
  have h8_le : (8 : ℝ) ≤ z₀ * ((2 : ℝ) ^ ((p : ℝ) / (q : ℝ)))⁻¹ :=
    (le_mul_inv_iff₀ h2pow_pos).mpr h_lhs_le_z₀
  rw [one_half_rpow_eq_inv_two_rpow]
  calc
    (8 : ℝ) ≤ z₀ * ((2 : ℝ) ^ ((p : ℝ) / (q : ℝ)))⁻¹ := h8_le
    _ ≤ z * ((2 : ℝ) ^ e)⁻¹ := mul_le_mul hz h_inv_le (by positivity) (hz₀.le.trans hz)

private lemma mul_one_half_rpow_lt_eight {z e : ℝ} {p q : ℕ}
    (hq : 0 < q) (hz : 0 < z) (he : (p : ℝ) / (q : ℝ) ≤ e)
    (hpow : z ^ q < (8 : ℝ) ^ q * (2 : ℝ) ^ p) :
    z * (1 / 2 : ℝ) ^ e < (8 : ℝ) := by
  have h2pow_pos : 0 < (2 : ℝ) ^ ((p : ℝ) / (q : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have h2_le : (2 : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (2 : ℝ) ^ e :=
    Real.rpow_le_rpow_of_exponent_le one_le_two he
  have h_inv_le : ((2 : ℝ) ^ e)⁻¹ ≤ ((2 : ℝ) ^ ((p : ℝ) / (q : ℝ)))⁻¹ :=
    inv_anti₀ h2pow_pos h2_le
  have hz_lt : z < (8 : ℝ) * (2 : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
    rw [← pow_lt_pow_iff_left₀ hz.le (by positivity) hq.ne', mul_pow, two_rpow_div_pow_eq hq]
    exact hpow
  have h_lt8 : z * ((2 : ℝ) ^ ((p : ℝ) / (q : ℝ)))⁻¹ < (8 : ℝ) :=
    (mul_inv_lt_iff₀ h2pow_pos).mpr hz_lt
  rw [one_half_rpow_eq_inv_two_rpow]
  exact (mul_le_mul_of_nonneg_left h_inv_le hz.le).trans_lt h_lt8

private lemma half_add_three_halves_le_vizingTriangleFreeBound (δ : ℕ) :
    ((δ : ℝ) + 3) / 2 ≤ (vizingTriangleFreeBound δ : ℝ) := by
  have hnat : δ + 3 ≤ 2 * vizingTriangleFreeBound δ := by
    rw [vizingTriangleFreeBound_def]
    omega
  have hreal : (δ : ℝ) + 3 ≤ 2 * (vizingTriangleFreeBound δ : ℝ) := by exact_mod_cast hnat
  linarith

private lemma slack_vizingTriangleFreeBound_ge (δ : ℕ) :
    (3 * (δ : ℝ) + 12) / 8 ≤ (vizingTriangleFreeBound δ : ℝ) - (1 : ℝ) * δ / 8 := by
  have hk := half_add_three_halves_le_vizingTriangleFreeBound δ
  linarith

private lemma exp_vizingTriangleFreeBound_le {δ : ℕ} :
    (((1 : ℝ) + 1) * ((δ : ℝ) - (1 : ℝ) * δ / 8)) /
      ((vizingTriangleFreeBound δ : ℝ) - (1 : ℝ) * δ / 8) ≤
        (14 * (δ : ℝ)) / (3 * (δ : ℝ) + 12) := by
  have hz_low : (3 * (δ : ℝ) + 12) / 8 ≤ (vizingTriangleFreeBound δ : ℝ) - (1 : ℝ) * δ / 8 :=
    slack_vizingTriangleFreeBound_ge δ
  have hpos : 0 < (3 * (δ : ℝ) + 12) / 8 := by positivity
  have hnum_nonneg : 0 ≤ ((1 : ℝ) + 1) * ((δ : ℝ) - (1 : ℝ) * δ / 8) := by
    have hδ_nonneg : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
    linarith
  calc
    (((1 : ℝ) + 1) * ((δ : ℝ) - (1 : ℝ) * δ / 8)) /
        ((vizingTriangleFreeBound δ : ℝ) - (1 : ℝ) * δ / 8)
      ≤ (((1 : ℝ) + 1) * ((δ : ℝ) - (1 : ℝ) * δ / 8)) / ((3 * (δ : ℝ) + 12) / 8) :=
          div_le_div_of_nonneg_left hnum_nonneg hpos hz_low
    _ = (14 * (δ : ℝ)) / (3 * (δ : ℝ) + 12) := by
          have hden : 3 * (δ : ℝ) + 12 ≠ 0 := by positivity
          field_simp [hden]
          ring

/-- The quadruple `(524, 8, 1, vizingTriangleFreeBound)` satisfies Property `(P)`. -/
theorem hasPropertyP_524_8_1_vizingTriangleFreeBound :
    HasPropertyP 524 8 1 vizingTriangleFreeBound := by
  intro δ hδ
  have hord : 0 < 1 ∧ 1 < 8 ∧ 8 < vizingTriangleFreeBound δ ∧ vizingTriangleFreeBound δ < δ := by
    rw [vizingTriangleFreeBound_def]
    omega
  refine ⟨hord.1, hord.2.1, hord.2.2.1, hord.2.2.2, ?_⟩
  push_cast
  have hbase : (1 : ℝ) - 1 / ((1 : ℝ) + 1) = 1 / 2 := by norm_num
  rw [hbase]
  set z : ℝ := (vizingTriangleFreeBound δ : ℝ) - (1 : ℝ) * δ / 8
  set e : ℝ := (((1 : ℝ) + 1) * ((δ : ℝ) - (1 : ℝ) * δ / 8)) / z
  rcases eq_or_lt_of_le hδ with rfl | hδ525
  · have hk524 : vizingTriangleFreeBound 524 = 264 := by
      rw [vizingTriangleFreeBound_def]
    have hz524 : (1587 / 8 : ℝ) ≤ z := by
      simp only [z, hk524]
      norm_num
    have he524 : e ≤ (88 : ℝ) / 19 := by
      simp only [e, z, hk524]
      norm_num
    exact eight_le_mul_one_half_rpow (by positivity) (by norm_num) hz524 he524 (by norm_num)
  · have hz0 : (3 * (δ : ℝ) + 12) / 8 ≤ z := slack_vizingTriangleFreeBound_ge δ
    by_cases hδ528 : δ ≤ 528
    · have h525_real : (525 : ℝ) ≤ δ := by exact_mod_cast hδ525
      have h528_real : (δ : ℝ) ≤ 528 := by exact_mod_cast hδ528
      have hz_ge : (1587 / 8 : ℝ) ≤ z := by linarith
      have he_le : e ≤ (88 : ℝ) / 19 := by
        refine exp_vizingTriangleFreeBound_le.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      exact eight_le_mul_one_half_rpow (by positivity) (by norm_num) hz_ge he_le (by norm_num)
    · by_cases hδ539 : δ ≤ 539
      · have h529 : 529 ≤ δ := by omega
        have h529_real : (529 : ℝ) ≤ δ := by exact_mod_cast h529
        have h539_real : (δ : ℝ) ≤ 539 := by exact_mod_cast hδ539
        have hz_ge : (1599 / 8 : ℝ) ≤ z := by linarith
        have he_le : e ≤ (65 : ℝ) / 14 := by
          refine exp_vizingTriangleFreeBound_le.trans ?_
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        exact eight_le_mul_one_half_rpow (by positivity) (by norm_num) hz_ge he_le (by norm_num)
      · have h540 : 540 ≤ δ := by omega
        have h540_real : (540 : ℝ) ≤ δ := by exact_mod_cast h540
        have hz_ge : (204 : ℝ) ≤ z := by linarith
        have he_le : e ≤ (14 : ℝ) / 3 := by
          refine exp_vizingTriangleFreeBound_le.trans ?_
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        exact eight_le_mul_one_half_rpow (by positivity) (by norm_num) hz_ge he_le (by norm_num)

/-- The quadruple `(524, 8, 1, fun δ ↦ ⌈(δ + 1) / 2⌉₊ + 1)` satisfies Property `(P)`. -/
theorem hasPropertyP_524_8_1_ceil :
    HasPropertyP 524 8 1 (fun δ : ℕ ↦ ⌈((δ : ℝ) + 1) / 2⌉₊ + 1) := by
  simpa only [ceil_half_add_one_add_one_eq_vizingTriangleFreeBound] using
    hasPropertyP_524_8_1_vizingTriangleFreeBound

/-- Sharpness at `δ = 523`: `HasPropertyPAt 523 8 1 (vizingTriangleFreeBound 523)` fails because
`vizingTriangleFreeBound 523 = 263` gives `(263 - 523 / 8) * (1 / 2) ^ (7322 / 1581) < 8`. -/
theorem not_hasPropertyPAt_523_8_1 :
    ¬ HasPropertyPAt 523 8 1 (vizingTriangleFreeBound 523) := by
  intro hP
  have hle := hP.le_mul_rpow
  have hk523 : vizingTriangleFreeBound 523 = 263 := by
    rw [vizingTriangleFreeBound_def]
  rw [hk523] at hle
  push_cast at hle
  have hbase : (1 : ℝ) - 1 / ((1 : ℝ) + 1) = 1 / 2 := by norm_num
  rw [hbase] at hle
  have hlt :
      ((263 : ℝ) - 1 * 523 / 8) *
        (1 / 2 : ℝ) ^
          (((1 + 1) * ((523 : ℝ) - 1 * 523 / 8)) /
            ((263 : ℝ) - 1 * 523 / 8)) < (8 : ℝ) := by
    refine mul_one_half_rpow_lt_eight (p := 125) (q := 27)
      (by positivity) (by norm_num) (by norm_num) (by norm_num)
  exact hlt.not_ge hle

/-- Sharpness of the degree threshold `Δ₀ = 524` for `(ℓ, t) = (8, 1)`:
`HasPropertyP 523 8 1 vizingTriangleFreeBound` does not hold. -/
theorem not_hasPropertyP_523_8_1_vizingTriangleFreeBound :
    ¬ HasPropertyP 523 8 1 vizingTriangleFreeBound :=
  fun hP ↦ not_hasPropertyPAt_523_8_1 (hP.hasPropertyPAt le_rfl)

end Threshold524

/-! ### 3. Asymptotic Property `(P)` Regime for Molloy's `(1 + o(1)) Δ / log Δ` Bound -/

section MolloyRegime

private lemma mul_log_one_sub_one_div_add_one_ge {t : ℕ} (ht : 0 < t) :
    -((1 : ℝ) + 1 / (t : ℝ)) ≤ ((t : ℝ) + 1) * Real.log (1 - 1 / ((t : ℝ) + 1)) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have ht1_ne : (t : ℝ) + 1 ≠ 0 := ht1_pos.ne'
  have h_inv_eq : 1 - 1 / ((t : ℝ) + 1) = (((t : ℝ) + 1) / (t : ℝ))⁻¹ := by
    field_simp [ht_ne, ht1_ne]
    ring
  rw [h_inv_eq, Real.log_inv]
  have hlog_upper : Real.log (((t : ℝ) + 1) / (t : ℝ)) ≤ 1 / (t : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos ht1_pos ht_pos)
    have hsub : ((t : ℝ) + 1) / (t : ℝ) - 1 = 1 / (t : ℝ) := by
      field_simp [ht_ne]
      ring
    rwa [hsub] at h1
  have hmul :
      ((t : ℝ) + 1) * Real.log (((t : ℝ) + 1) / (t : ℝ)) ≤ 1 + 1 / (t : ℝ) := by
    calc
      ((t : ℝ) + 1) * Real.log (((t : ℝ) + 1) / (t : ℝ))
        ≤ ((t : ℝ) + 1) * (1 / (t : ℝ)) := mul_le_mul_of_nonneg_left hlog_upper ht1_pos.le
      _ = 1 + 1 / (t : ℝ) := by
          field_simp [ht_ne]
  linarith

private lemma hasPropertyPAt_molloy_of_bounds {ε ε' : ℝ} {t Δ : ℕ}
    (hε'_pos : 0 < ε') (hε'_le_ε : ε' ≤ ε) (ht_pos : 0 < t)
    (ht_inv_le : 1 / (t : ℝ) ≤ ε' / 4) (hΔ1 : 1 ≤ Δ)
    (hlog_gt : max 1 (1 + ε) < Real.log (Δ : ℝ))
    (hlog_lin : Real.log (Δ : ℝ) ≤ (ε' / 4) * (Δ : ℝ))
    (hlog_sq :
      (Real.log (Δ : ℝ)) ^ 2 ≤
        ((1 + ε' / 2) / (4 * (t : ℝ) / ε' + (t : ℝ) + 2)) *
          (Δ : ℝ) ^ ((ε' / 4) / (1 + ε' / 2))) :
    HasPropertyPAt Δ (⌈4 * (t : ℝ) / ε' * Real.log (Δ : ℝ)⌉₊ + t + 1) t
      ⌊(1 + ε) * (Δ : ℝ) / Real.log Δ⌋₊ := by
  have hε_pos : 0 < ε := hε'_pos.trans_le hε'_le_ε
  have ht_real_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
  have hlog_base_ge :
      -(1 + ε' / 4) ≤ ((t : ℝ) + 1) * Real.log (1 - 1 / ((t : ℝ) + 1)) := by
    have h1 := mul_log_one_sub_one_div_add_one_ge ht_pos
    linarith
  have hlog_base_neg : ((t : ℝ) + 1) * Real.log (1 - 1 / ((t : ℝ) + 1)) < 0 := by
    have hb_pos : 0 < 1 - 1 / ((t : ℝ) + 1) := one_sub_one_div_add_one_pos ht_pos
    have hb_lt1 : 1 - 1 / ((t : ℝ) + 1) < 1 := by
      have : 0 < 1 / ((t : ℝ) + 1) := by positivity
      linarith
    exact mul_neg_of_pos_of_neg (by positivity) (Real.log_neg hb_pos hb_lt1)
  set γ : ℝ := (ε' / 4) / (1 + ε' / 2)
  set Cℓ : ℝ := 4 * (t : ℝ) / ε' + (t : ℝ) + 2
  have hCℓ_pos : 0 < Cℓ := by positivity
  set L : ℝ := Real.log (Δ : ℝ)
  have h1_lt_L : 1 < L := (le_max_left 1 (1 + ε)).trans_lt hlog_gt
  have hL_pos : 0 < L := zero_lt_one.trans h1_lt_L
  have h1_eps_lt_L : 1 + ε < L := (le_max_right 1 (1 + ε)).trans_lt hlog_gt
  have hΔ_pos : (0 : ℝ) < Δ := Nat.cast_pos.mpr (by omega)
  set ℓ : ℕ := ⌈4 * (t : ℝ) / ε' * L⌉₊ + t + 1
  set K : ℕ := ⌊(1 + ε) * (Δ : ℝ) / L⌋₊
  have hℓ_upper : (ℓ : ℝ) ≤ Cℓ * L := by
    have hceil_lt : (⌈4 * (t : ℝ) / ε' * L⌉₊ : ℝ) < 4 * (t : ℝ) / ε' * L + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hℓ_cast : (ℓ : ℝ) = (⌈4 * (t : ℝ) / ε' * L⌉₊ : ℝ) + (t : ℝ) + 1 := by
      simp only [ℓ]; push_cast; ring
    have ht2_le : (t : ℝ) + 2 ≤ ((t : ℝ) + 2) * L :=
      le_mul_of_one_le_right (by positivity) h1_lt_L.le
    calc
      (ℓ : ℝ) ≤ (4 * (t : ℝ) / ε' * L + 1) + (t : ℝ) + 1 := by linarith
      _ = 4 * (t : ℝ) / ε' * L + ((t : ℝ) + 2) := by ring
      _ ≤ 4 * (t : ℝ) / ε' * L + ((t : ℝ) + 2) * L := by linarith
      _ = Cℓ * L := by simp only [Cℓ]; ring
  have hℓ_le_mid : (ℓ : ℝ) ≤ (1 + ε' / 2) * (Δ : ℝ) ^ γ / L := by
    rw [le_div_iff₀ hL_pos]
    calc
      (ℓ : ℝ) * L ≤ (Cℓ * L) * L := mul_le_mul_of_nonneg_right hℓ_upper hL_pos.le
      _ = Cℓ * L ^ 2 := by ring
      _ ≤ Cℓ * (((1 + ε' / 2) / Cℓ) * (Δ : ℝ) ^ γ) :=
          mul_le_mul_of_nonneg_left hlog_sq hCℓ_pos.le
      _ = (1 + ε' / 2) * (Δ : ℝ) ^ γ := by field_simp [hCℓ_pos.ne']
  have h1_le_frac : 1 ≤ (ε' / 4) * (Δ : ℝ) / L := (one_le_div hL_pos).mpr hlog_lin
  have hK_ge : (1 + 3 * ε' / 4) * (Δ : ℝ) / L ≤ (K : ℝ) := by
    have hfloor := (Nat.sub_one_lt_floor ((1 + ε) * (Δ : ℝ) / L)).le
    have hε_mono : (1 + ε') * (Δ : ℝ) / L ≤ (1 + ε) * (Δ : ℝ) / L :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hΔ_pos.le) hL_pos.le
    calc
      (1 + 3 * ε' / 4) * (Δ : ℝ) / L
        = (1 + ε') * (Δ : ℝ) / L - (ε' / 4) * (Δ : ℝ) / L := by ring
      _ ≤ (1 + ε) * (Δ : ℝ) / L - 1 := by linarith
      _ ≤ (K : ℝ) := hfloor
  refine ⟨ht_pos, by omega, ?_, ?_, ?_⟩
  · have hγ_lt_one : γ < 1 := by
      simp only [γ]; rw [div_lt_one (by positivity)]; linarith
    have hrpow_le_Δ : (Δ : ℝ) ^ γ ≤ (Δ : ℝ) := by
      have h1Δ : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1Δ hγ_lt_one.le
    have hmid_lt : (1 + ε' / 2) * (Δ : ℝ) ^ γ / L < (1 + 3 * ε' / 4) * (Δ : ℝ) / L := by
      refine div_lt_div_of_pos_right ?_ hL_pos
      calc
        (1 + ε' / 2) * (Δ : ℝ) ^ γ ≤ (1 + ε' / 2) * (Δ : ℝ) :=
            mul_le_mul_of_nonneg_left hrpow_le_Δ (by positivity)
        _ < (1 + 3 * ε' / 4) * (Δ : ℝ) := mul_lt_mul_of_pos_right (by linarith) hΔ_pos
    exact Nat.cast_lt.mp ((hℓ_le_mid.trans_lt hmid_lt).trans_le hK_ge)
  · rw [Nat.floor_lt (by positivity), div_lt_iff₀ hL_pos]
    exact (mul_lt_mul_of_pos_right h1_eps_lt_L hΔ_pos).trans_eq (mul_comm _ _)
  · have hℓ_ge_main : 4 * (t : ℝ) / ε' * L ≤ (ℓ : ℝ) :=
      (Nat.le_ceil _).trans (by simp only [ℓ]; push_cast; linarith)
    have htΔ_div_ℓ_le : (t : ℝ) * (Δ : ℝ) / (ℓ : ℝ) ≤ (ε' / 4) * (Δ : ℝ) / L := by
      calc
        (t : ℝ) * (Δ : ℝ) / (ℓ : ℝ)
          ≤ (t : ℝ) * (Δ : ℝ) / (4 * (t : ℝ) / ε' * L) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hℓ_ge_main
        _ = (ε' / 4) * (Δ : ℝ) / L := by
            field_simp [ht_real_pos.ne', hε'_pos.ne', hL_pos.ne']
    set z : ℝ := (K : ℝ) - (t : ℝ) * (Δ : ℝ) / (ℓ : ℝ)
    have hz_ge : (1 + ε' / 2) * (Δ : ℝ) / L ≤ z := by
      calc
        (1 + ε' / 2) * (Δ : ℝ) / L
          = (1 + 3 * ε' / 4) * (Δ : ℝ) / L - (ε' / 4) * (Δ : ℝ) / L := by ring
        _ ≤ (K : ℝ) - (t : ℝ) * (Δ : ℝ) / (ℓ : ℝ) := sub_le_sub hK_ge htΔ_div_ℓ_le
    have hz_pos : 0 < z := (by positivity : 0 < (1 + ε' / 2) * (Δ : ℝ) / L).trans_le hz_ge
    have ht_lt_ℓ_real : (t : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show t < ℓ by omega)
    have hℓ_real_pos : (0 : ℝ) < ℓ := ht_real_pos.trans ht_lt_ℓ_real
    have hnum_le_Δ : (Δ : ℝ) - (t : ℝ) * (Δ : ℝ) / (ℓ : ℝ) ≤ (Δ : ℝ) := by
      have : 0 ≤ (t : ℝ) * (Δ : ℝ) / (ℓ : ℝ) := by positivity
      linarith
    have hnum_nonneg : 0 ≤ (Δ : ℝ) - (t : ℝ) * (Δ : ℝ) / (ℓ : ℝ) := by
      have ht_div_lt : (t : ℝ) * (Δ : ℝ) / (ℓ : ℝ) < (Δ : ℝ) := by
        rw [div_lt_iff₀ hℓ_real_pos]
        exact (mul_lt_mul_of_pos_right ht_lt_ℓ_real hΔ_pos).trans_eq (mul_comm _ _)
      linarith
    have hratio_le :
        ((Δ : ℝ) - (t : ℝ) * (Δ : ℝ) / (ℓ : ℝ)) / z ≤ L / (1 + ε' / 2) := by
      calc
        ((Δ : ℝ) - (t : ℝ) * (Δ : ℝ) / (ℓ : ℝ)) / z
          ≤ (Δ : ℝ) / ((1 + ε' / 2) * (Δ : ℝ) / L) :=
            div_le_div₀ (by positivity) hnum_le_Δ (by positivity) hz_ge
        _ = L / (1 + ε' / 2) := by
            have h1e : 1 + ε' / 2 ≠ 0 := by positivity
            field_simp [hΔ_pos.ne', hL_pos.ne', h1e]
    have hbase_pos : 0 < 1 - 1 / ((t : ℝ) + 1) := one_sub_one_div_add_one_pos ht_pos
    have hexp_arg_ge :
        -(1 - γ) * L ≤
          Real.log (1 - 1 / ((t : ℝ) + 1)) *
            (((t : ℝ) + 1) * ((Δ : ℝ) - (t : ℝ) * (Δ : ℝ) / (ℓ : ℝ)) / z) := by
      set A : ℝ := -(((t : ℝ) + 1) * Real.log (1 - 1 / ((t : ℝ) + 1)))
      set B : ℝ := ((Δ : ℝ) - (t : ℝ) * (Δ : ℝ) / (ℓ : ℝ)) / z
      have hA_le : A ≤ 1 + ε' / 4 := by dsimp only [A]; linarith
      have hB_nonneg : 0 ≤ B := div_nonneg hnum_nonneg hz_pos.le
      have hAB_le : A * B ≤ (1 - γ) * L := by
        calc
          A * B ≤ (1 + ε' / 4) * (L / (1 + ε' / 2)) :=
            mul_le_mul hA_le hratio_le hB_nonneg (by positivity)
          _ = (1 - γ) * L := by
            simp only [γ]
            have h1e : 1 + ε' / 2 ≠ 0 := by positivity
            field_simp [h1e]
            ring
      have hrew :
          Real.log (1 - 1 / ((t : ℝ) + 1)) *
            (((t : ℝ) + 1) * ((Δ : ℝ) - (t : ℝ) * (Δ : ℝ) / (ℓ : ℝ)) / z) = -(A * B) := by
        dsimp only [A, B]; ring
      rw [hrew]; linarith
    have hrpow_ge :
        (Δ : ℝ) ^ (-(1 - γ)) ≤
          (1 - 1 / ((t : ℝ) + 1)) ^
            (((t : ℝ) + 1) * ((Δ : ℝ) - (t : ℝ) * (Δ : ℝ) / (ℓ : ℝ)) / z) := by
      rw [Real.rpow_def_of_pos hΔ_pos, Real.rpow_def_of_pos hbase_pos]
      have harg_eq : L * -(1 - γ) = -(1 - γ) * L := by ring
      rw [harg_eq]
      exact Real.exp_le_exp.mpr hexp_arg_ge
    have hΔ_rpow_combine : (Δ : ℝ) * (Δ : ℝ) ^ (-(1 - γ)) = (Δ : ℝ) ^ γ := by
      calc
        (Δ : ℝ) * (Δ : ℝ) ^ (-(1 - γ))
          = (Δ : ℝ) ^ (1 : ℝ) * (Δ : ℝ) ^ (-(1 - γ)) := by rw [Real.rpow_one]
        _ = (Δ : ℝ) ^ ((1 : ℝ) + -(1 - γ)) := (Real.rpow_add hΔ_pos _ _).symm
        _ = (Δ : ℝ) ^ γ := by congr 1; ring
    calc
      (ℓ : ℝ) ≤ (1 + ε' / 2) * (Δ : ℝ) ^ γ / L := hℓ_le_mid
      _ = ((1 + ε' / 2) * (Δ : ℝ) / L) * (Δ : ℝ) ^ (-(1 - γ)) := by
          rw [← hΔ_rpow_combine]; ring
      _ ≤ z *
          (1 - 1 / ((t : ℝ) + 1)) ^
            (((t : ℝ) + 1) * ((Δ : ℝ) - (t : ℝ) * (Δ : ℝ) / (ℓ : ℝ)) / z) :=
          mul_le_mul hz_ge hrpow_ge (Real.rpow_nonneg hΔ_pos.le _) hz_pos.le

/-- For every `ε > 0`, eventually as `Δ → ∞`, there exist integer parameters `ℓ` and `t` such that
`HasPropertyPAt Δ ℓ t ⌊(1 + ε) * Δ / Real.log Δ⌋₊` holds. -/
theorem eventually_exists_hasPropertyPAt_molloy {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Δ : ℕ in Filter.atTop,
      ∃ ℓ t : ℕ, HasPropertyPAt Δ ℓ t ⌊(1 + ε) * (Δ : ℝ) / Real.log Δ⌋₊ := by
  set ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le_ε : ε' ≤ ε := min_le_left ε 1
  set t : ℕ := ⌈4 / ε'⌉₊ + 1
  have ht_pos : 0 < t := Nat.succ_pos _
  have ht_real_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
  have ht_inv_le : 1 / (t : ℝ) ≤ ε' / 4 := by
    have h4_le_t : 4 / ε' ≤ (t : ℝ) :=
      (Nat.le_ceil _).trans (by simp only [t]; push_cast; linarith)
    rw [div_le_div_iff₀ ht_real_pos (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left h4_le_t hε'_pos.le
    have hcancel : ε' * (4 / ε') = 4 := mul_div_cancel₀ 4 hε'_pos.ne'
    linarith
  set γ : ℝ := (ε' / 4) / (1 + ε' / 2)
  have hγ_pos : 0 < γ := by positivity
  set Cℓ : ℝ := 4 * (t : ℝ) / ε' + (t : ℝ) + 2
  have hCℓ_pos : 0 < Cℓ := by positivity
  have hlog_tendsto : Filter.Tendsto (fun Δ : ℕ ↦ Real.log (Δ : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_Δ1 : ∀ᶠ Δ : ℕ in Filter.atTop, 1 ≤ Δ := Filter.eventually_ge_atTop 1
  have hev_log_big : ∀ᶠ Δ : ℕ in Filter.atTop, max 1 (1 + ε) < Real.log (Δ : ℝ) :=
    hlog_tendsto.eventually_gt_atTop (max 1 (1 + ε))
  have hev_log_linear : ∀ᶠ Δ : ℕ in Filter.atTop, Real.log (Δ : ℝ) ≤ (ε' / 4) * (Δ : ℝ) := by
    have ho := (isLittleO_log_rpow_atTop zero_lt_one).comp_tendsto tendsto_natCast_atTop_atTop
    filter_upwards [ho.bound (by positivity : 0 < ε' / 4), hev_log_big] with Δ hbound hlog_gt
    have hlog_pos : 0 < Real.log (Δ : ℝ) :=
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).trans hlog_gt
    have hΔ_nonneg : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
    simp only [Function.comp_apply, Real.rpow_one, Real.norm_eq_abs,
      abs_of_pos hlog_pos, abs_of_nonneg hΔ_nonneg] at hbound
    exact hbound
  have hev_log_sq :
      ∀ᶠ Δ : ℕ in Filter.atTop,
        (Real.log (Δ : ℝ)) ^ 2 ≤ ((1 + ε' / 2) / Cℓ) * (Δ : ℝ) ^ γ := by
    have ho :=
      (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hγ_pos).comp_tendsto tendsto_natCast_atTop_atTop
    filter_upwards [ho.bound (by positivity : 0 < (1 + ε' / 2) / Cℓ)] with Δ hbound
    have hrpow_nonneg : 0 ≤ (Δ : ℝ) ^ γ := Real.rpow_nonneg (Nat.cast_nonneg Δ) γ
    simp only [Function.comp_apply, Real.rpow_two, Real.norm_eq_abs,
      abs_of_nonneg hrpow_nonneg] at hbound
    rwa [abs_of_nonneg (sq_nonneg _)] at hbound
  filter_upwards [hev_Δ1, hev_log_big, hev_log_linear, hev_log_sq] with Δ hΔ1 hlog_gt hlog_lin
    hlog_sq
  exact ⟨_, t, hasPropertyPAt_molloy_of_bounds hε'_pos hε'_le_ε ht_pos ht_inv_le hΔ1 hlog_gt
    hlog_lin hlog_sq⟩

end MolloyRegime

end Papers.arxiv_2309_10876
