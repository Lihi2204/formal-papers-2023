module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takayuki Miura, Toshiki Shibahara, Masanobu
   Kii, Atsunori Ichikawa, Juko Yamamoto, Koji Chida, "On R\'{e}nyi Differential Privacy in
   Statistics-Based Synthetic Data Generation", arXiv:2303.17849 (v1),
   https://arxiv.org/abs/2303.17849v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17849.MatrixLemmas

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-Condition Algebra, Counterexamples, and Numerical Evaluations

Algebraic bounds and counterexamples supporting the bounded-condition analysis and numerical
evaluations of Miura et al. (`arXiv:2303.17849v1`) under standard Lean axioms (`main.tex:351-379`,
`556-598`):

1. **Direct $D_3 \to D_2$ bound**: `actualD32Bound`, `unboundedCond_succ_of_unboundedCond`,
   `actualD32Bound_le_epsAlpha2`, and `actualD32Bound_le_epsUnbounded`.
2. **Bounded-condition interval and `corBound` API**: `cor_interval_iff`, `exists_cor_p_iff`,
   `exists_cor_p_max_iff`, `corBoundSet_nonempty`, `corBoundSet_nonneg`, `corBound_nonneg`,
   `corBound_le_of_mem`, and the `c ≤ 1` emptiness failure (`corBoundSet_empty_of_cParam_le_one`,
   `corBound_eq_zero_of_cParam_le_one`, `corBoundSet_witness_empty_c_le_one`).
3. **Bounded-bridge counterexample ($D_3 \notin \mathcal{D}_\sigma$)**:
   `exists_adjacent_inSigmaClass_bridge_not_inSigmaClass`.
4. **Adult-dataset numerical sanity checks**: `tauParam_adult_eq`, `cParam_adult_10000_bounds`,
   `unboundedCond_adult_alpha4`, `boundedCond_adult_alpha4_10000_false`, and
   `boundedCond_adult_alpha4_large`.
-/

public section

open Set
open scoped Matrix

namespace Papers.arxiv_2303_17849

/-! ### Direct $D_3 \to D_2$ Bound and Monotonicity of `UnboundedCond` -/

section DirectD32Bound

/-- Direct Rényi divergence bound from the $(n + 1)$-record bridge dataset $D_3$ to the
$n$-record dataset $D_2$ at order $\beta$. -/
noncomputable def actualD32Bound (d : ℕ) (σ β : ℝ) (n : ℕ) : ℝ :=
  let τ := tauParam d σ
  β / 2 * (τ / (((n : ℝ) + β) * ((n : ℝ) + 1) - (β - 1) * (n : ℝ) * τ)) +
    β * (d : ℝ) / (2 * (β - 1)) * Real.log (((n : ℝ) + 1) / (n : ℝ)) -
    (d : ℝ) / (2 * (β - 1)) * Real.log (1 + β / (n : ℝ)) -
    1 / (2 * (β - 1)) * Real.log (min 1
      ((1 - (β - 1) * (n : ℝ) * τ / (((n : ℝ) + 1) * ((n : ℝ) + β))) *
        (1 + τ / ((n : ℝ) + 1)) ^ (β - 1)))

/-- Definitional unfolding for `actualD32Bound`. -/
theorem actualD32Bound_def (d : ℕ) (σ β : ℝ) (n : ℕ) :
    actualD32Bound d σ β n =
      let τ := tauParam d σ
      β / 2 * (τ / (((n : ℝ) + β) * ((n : ℝ) + 1) - (β - 1) * (n : ℝ) * τ)) +
        β * (d : ℝ) / (2 * (β - 1)) * Real.log (((n : ℝ) + 1) / (n : ℝ)) -
        (d : ℝ) / (2 * (β - 1)) * Real.log (1 + β / (n : ℝ)) -
        1 / (2 * (β - 1)) * Real.log (min 1
          ((1 - (β - 1) * (n : ℝ) * τ / (((n : ℝ) + 1) * ((n : ℝ) + β))) *
            (1 + τ / ((n : ℝ) + 1)) ^ (β - 1))) := by rfl

/-- Monotonicity of `UnboundedCond` from $n$ to $n + 1$ assuming $\frac{n + 1}{n + 2} < \tau$. -/
theorem unboundedCond_succ_of_tau_lt {d n : ℕ} {σ β : ℝ}
    (h : UnboundedCond d σ β n)
    (hτ : ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) < tauParam d σ) :
    UnboundedCond d σ β (n + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.pos_n
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hτ2_lt : ((n : ℝ) + 1) / ((n : ℝ) + 2) < tauParam d σ := by
    convert hτ using 2 <;> (push_cast; ring)
  have hτ2 : 0 < tauParam d σ * ((n : ℝ) + 2) - ((n : ℝ) + 1) := by
    linarith [(div_lt_iff₀ hn2_pos).mp hτ2_lt]
  have hnum : 0 < tauParam d σ * ((n : ℝ) ^ 2 + 3 * (n : ℝ) + 1) - (n : ℝ) * ((n : ℝ) + 1) := by
    have h1 := mul_lt_mul_of_pos_right ((div_lt_iff₀ hn1_pos).mp h.tau_gt)
      (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2)
    nlinarith [h.tau_pos]
  have hfrac : (n : ℝ) ^ 2 / (tauParam d σ * ((n : ℝ) + 1) - (n : ℝ)) ≤
      ((n : ℝ) + 1) ^ 2 / (tauParam d σ * ((n : ℝ) + 2) - ((n : ℝ) + 1)) := by
    rw [div_le_div_iff₀ h.tau_mul_add_one_sub_pos hτ2]; linarith
  have hc_le : cParam d σ n ≤ cParam d σ (n + 1) := by
    rw [cParam_def, cParam_def]
    refine le_min ((min_le_left _ _).trans (by push_cast; linarith)) ((min_le_right _ _).trans ?_)
    convert hfrac using 2 <;> (push_cast; ring)
  exact (unboundedCond_iff d σ β (n + 1)).mpr ⟨hτ, h.one_lt_alpha, h.lt_cParam.trans_le hc_le⟩

/-- Monotonicity of `UnboundedCond` from $n$ to $n + 1$ when $\sigma \le 1$. -/
theorem unboundedCond_succ_of_unboundedCond {d n : ℕ} {σ β : ℝ}
    (h : UnboundedCond d σ β n) (hσ₁ : σ ≤ 1) : UnboundedCond d σ β (n + 1) := by
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr h.pos_d
  have h4 : 4 ≤ tauParam d σ := by linarith [four_le_tauParam d h.pos_sigma hσ₁]
  have hlt1 : ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  exact unboundedCond_succ_of_tau_lt h (lt_of_lt_of_le hlt1 (by linarith))

private lemma piece1_t23_diff_le {d n : ℕ} {β : ℝ} (hn : 0 < n) (hd : 0 < d) (hβ : 1 < β) :
    β * (d : ℝ) / (2 * (β - 1)) * Real.log (((n : ℝ) + 1) / (n : ℝ)) -
      (d : ℝ) / (2 * (β - 1)) * Real.log (1 + β / (n : ℝ)) -
      (β * (d : ℝ) / (2 * (β - 1)) * Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) -
        (d : ℝ) / (2 * (β - 1)) * Real.log (1 + β / ((n : ℝ) + 1))) ≤
      β * (d : ℝ) / (2 * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + β)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hβ_pos : 0 < β := zero_lt_one.trans hβ; have hβ1_pos : 0 < β - 1 := sub_pos.mpr hβ
  let g : ℝ → ℝ := fun x ↦ β * Real.log (x + 1) - Real.log (x + β) - (β - 1) * Real.log x
  let g' : ℝ → ℝ := fun x ↦ -β * (β - 1) / (x * (x + 1) * (x + β))
  have hg_eq : ∀ {x : ℝ}, 0 < x →
      β * Real.log ((x + 1) / x) - Real.log (1 + β / x) = g x := fun {x} hx ↦ by
    rw [show 1 + β / x = (x + β) / x by field_simp,
      Real.log_div (by positivity) hx.ne', Real.log_div (by positivity) hx.ne']; dsimp [g]; ring
  have hderiv : ∀ x ∈ Icc (n : ℝ) ((n : ℝ) + 1), HasDerivAt g (g' x) x := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    have d1 : HasDerivAt (fun t ↦ β * Real.log (t + 1)) (β * (1 / (x + 1))) x := by
      simpa using (((hasDerivAt_id x).add_const 1).log (by linarith : x + 1 ≠ 0)).const_mul β
    have d2 : HasDerivAt (fun t ↦ Real.log (t + β)) (1 / (x + β)) x := by
      simpa using ((hasDerivAt_id x).add_const β).log (by linarith : x + β ≠ 0)
    have d3 : HasDerivAt (fun t ↦ (β - 1) * Real.log t) ((β - 1) * (1 / x)) x := by
      simpa using ((hasDerivAt_id x).log hx_pos.ne').const_mul (β - 1)
    rw [show g' x = β * (1 / (x + 1)) - 1 / (x + β) - (β - 1) * (1 / x) by
      dsimp [g']; field_simp; ring]
    exact (d1.sub d2).sub d3
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : (n : ℝ) < (n : ℝ) + 1)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hderiv x (Ioo_subset_Icc_self hx))
  have hξ_pos : 0 < ξ := hn_pos.trans hξ.1
  have hden_le : (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + β) ≤ ξ * (ξ + 1) * (ξ + β) := by
    have := hξ.1; gcongr
  have hg_sub : g (n : ℝ) - g ((n : ℝ) + 1) = β * (β - 1) / (ξ * (ξ + 1) * (ξ + β)) := by
    dsimp [g'] at hslope
    rw [show ((n : ℝ) + 1) - (n : ℝ) = 1 by ring, div_one,
      show -β * (β - 1) / (ξ * (ξ + 1) * (ξ + β)) =
        -(β * (β - 1) / (ξ * (ξ + 1) * (ξ + β))) by ring] at hslope; linarith
  have hg_le := hg_sub ▸ div_le_div_of_nonneg_left (by positivity : 0 ≤ β * (β - 1))
    (by positivity) hden_le
  have hlhs_eq :
      β * (d : ℝ) / (2 * (β - 1)) * Real.log (((n : ℝ) + 1) / (n : ℝ)) -
        (d : ℝ) / (2 * (β - 1)) * Real.log (1 + β / (n : ℝ)) -
        (β * (d : ℝ) / (2 * (β - 1)) * Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) -
          (d : ℝ) / (2 * (β - 1)) * Real.log (1 + β / ((n : ℝ) + 1))) =
        (d : ℝ) / (2 * (β - 1)) * (g (n : ℝ) - g ((n : ℝ) + 1)) := by
    have hA := hg_eq hn_pos; have hB := hg_eq (by positivity : (0 : ℝ) < (n : ℝ) + 1)
    rw [show ((n : ℝ) + 1) + 1 = (n : ℝ) + 2 by ring] at hB
    linear_combination (d : ℝ) / (2 * (β - 1)) * (hA - hB)
  have hmul := mul_le_mul_of_nonneg_left hg_le (by positivity : 0 ≤ (d : ℝ) / (2 * (β - 1)))
  have hrhs : (d : ℝ) / (2 * (β - 1)) *
      (β * (β - 1) / ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + β))) =
      β * (d : ℝ) / (2 * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + β)) := by field_simp
  linarith

private lemma piece1_t1_diff_ge {d n : ℕ} {σ β : ℝ}
    (h : UnboundedCond d σ β n) (hσ₁ : σ ≤ 1) :
    let τ := tauParam d σ
    let denAct := ((n : ℝ) + β) * ((n : ℝ) + 1) - (β - 1) * (n : ℝ) * τ
    let denEps := ((n : ℝ) + 1) * ((n : ℝ) + 1 + β) - β * ((n : ℝ) + 2) * τ
    β * (d : ℝ) / (2 * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + β)) ≤
      β / 2 * (τ / denEps) - β / 2 * (τ / denAct) := by
  intro τ denAct denEps
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr h.pos_n
  have hβ : 1 < β := h.one_lt_alpha; have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr h.pos_d
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr h.pos_d
  have hτ_ge_4d : 4 * (d : ℝ) ≤ τ := four_le_tauParam d h.pos_sigma hσ₁
  have hτ_ge_4 : 4 ≤ τ := by linarith
  have hsucc := unboundedCond_succ_of_unboundedCond h hσ₁
  have hdenEps_pos : 0 < denEps := by
    simpa [denEps, τ, Nat.cast_succ, add_assoc, one_add_one_eq_two] using hsucc.denom2_pos
  have hdiff_ge : 8 * β + 3 * (n : ℝ) - 1 ≤ denAct - denEps := by
    rw [show denAct - denEps = 2 * β * τ + (n : ℝ) * τ - (n : ℝ) - 1 by
      dsimp [denAct, denEps]; ring]
    nlinarith
  have hdenAct_pos : 0 < denAct := by linarith
  have hdenEps_le : denEps ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1 + β) := by
    have : 0 ≤ β * ((n : ℝ) + 2) * τ := by positivity
    dsimp [denEps]; linarith
  have hdenAct_le : denAct ≤ ((n : ℝ) + β) * ((n : ℝ) + 1) := by
    have := mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ.le) (Nat.cast_nonneg n)) h.tau_pos.le
    dsimp [denAct]; linarith
  have hpoly : ((n : ℝ) + 1) * ((n : ℝ) + 1 + β) ≤ 4 * (n : ℝ) * (8 * β + 3 * (n : ℝ) - 1) := by
    have : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr hn1; have : 0 ≤ β - 1 := sub_nonneg.mpr hβ.le
    nlinarith
  have hcleared : β * (d : ℝ) * denEps * denAct ≤
      β * τ * (denAct - denEps) * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + β) := by
    calc β * (d : ℝ) * denEps * denAct
        ≤ β * (d : ℝ) * (((n : ℝ) + 1) * ((n : ℝ) + 1 + β)) *
            (((n : ℝ) + β) * ((n : ℝ) + 1)) := by gcongr
      _ ≤ β * (d : ℝ) * (4 * (n : ℝ) * (8 * β + 3 * (n : ℝ) - 1)) *
            (((n : ℝ) + β) * ((n : ℝ) + 1)) := by gcongr
      _ = β * (4 * (d : ℝ)) * (8 * β + 3 * (n : ℝ) - 1) *
            (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + β) := by ring
      _ ≤ β * τ * (denAct - denEps) * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + β) := by
          gcongr; linarith
  have hdiv := div_le_div_of_nonneg_right hcleared
    (by positivity : 0 ≤ 2 * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + β) * denEps * denAct)
  rw [show β * (d : ℝ) * denEps * denAct /
      (2 * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + β) * denEps * denAct) =
      β * (d : ℝ) / (2 * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + β)) by field_simp,
    show β * τ * (denAct - denEps) * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + β) /
      (2 * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + β) * denEps * denAct) =
      β / 2 * (τ / denEps) - β / 2 * (τ / denAct) by field_simp] at hdiv
  exact hdiv

private noncomputable def aRatio (n : ℕ) (β t : ℝ) : ℝ :=
  (1 - (β - 1) * (n : ℝ) * t / (((n : ℝ) + 1) * ((n : ℝ) + β))) *
    (1 + t / ((n : ℝ) + 1)) ^ (β - 1)

private lemma aRatio_def (n : ℕ) (β t : ℝ) :
    aRatio n β t = (1 - (β - 1) * (n : ℝ) * t / (((n : ℝ) + 1) * ((n : ℝ) + β))) *
      (1 + t / ((n : ℝ) + 1)) ^ (β - 1) := by rfl

private noncomputable def eRatio (n : ℕ) (β t : ℝ) : ℝ :=
  (1 - β * ((n : ℝ) + 2) * t / (((n : ℝ) + 1 + β) * ((n : ℝ) + 1))) /
    (1 - t / ((n : ℝ) + 1)) ^ β

private lemma eRatio_def (n : ℕ) (β t : ℝ) :
    eRatio n β t = (1 - β * ((n : ℝ) + 2) * t / (((n : ℝ) + 1 + β) * ((n : ℝ) + 1))) /
      (1 - t / ((n : ℝ) + 1)) ^ β := by rfl

private def negP (n β t : ℝ) : ℝ :=
  (n + 1) ^ 3 - (2 * β * (n + 1) ^ 2 + 2 * n ^ 3 + 5 * n ^ 2 + 4 * n + 1) * t +
    (4 * β * (n + 1) ^ 2 + n * (3 * n ^ 2 + 7 * n + 4)) * t ^ 2 -
    (2 * β - 1) * n * (n + 2) * t ^ 3

private lemma negP_def (n β t : ℝ) :
    negP n β t = (n + 1) ^ 3 - (2 * β * (n + 1) ^ 2 + 2 * n ^ 3 + 5 * n ^ 2 + 4 * n + 1) * t +
      (4 * β * (n + 1) ^ 2 + n * (3 * n ^ 2 + 7 * n + 4)) * t ^ 2 -
      (2 * β - 1) * n * (n + 2) * t ^ 3 := by rfl

private lemma negP_nonneg_of_le_one {n β t : ℝ} (hβ_lo : 1 < β) (hβ_hi : β < n + 1)
    (ht₁ : t ≤ 1) : 0 ≤ negP n β t := by
  let p : ℝ := β - 1; let q : ℝ := n + 1 - β
  have hp : 0 < p := sub_pos.mpr hβ_lo; have hq : 0 < q := sub_pos.mpr hβ_hi
  let c0 := (n + 1) ^ 3
  let c1 := -(2 * β * (n + 1) ^ 2 + 2 * n ^ 3 + 5 * n ^ 2 + 4 * n + 1)
  let c2 := 4 * β * (n + 1) ^ 2 + n * (3 * n ^ 2 + 7 * n + 4)
  let c3 := -(2 * β - 1) * n * (n + 2)
  have hc3_le : c3 ≤ 0 := by
    have := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2 * β - 1) (by linarith : 0 ≤ n))
      (by linarith : 0 ≤ n + 2)
    dsimp [c3]; linarith
  have hle_quad : c0 + c1 * t + (c2 + c3) * t ^ 2 ≤ negP n β t := by
    rw [negP_def]
    have hmul : c3 * t ^ 2 ≤ c3 * t ^ 3 := mul_le_mul_of_nonpos_left (by nlinarith) hc3_le
    dsimp [c0, c1, c2, c3] at hmul ⊢; linarith
  have hc23_pos : 0 < c2 + c3 := by
    rw [show c2 + c3 = 5 * p ^ 3 + 13 * p ^ 2 * q + 11 * p * q ^ 2 + 3 * q ^ 3 + 14 * p ^ 2 +
        24 * p * q + 10 * q ^ 2 + 14 * p + 10 * q + 4 by
      dsimp [c2, c3]; rw [show β = 1 + p by dsimp [p]; ring,
        show n = p + q by dsimp [p, q]; ring]; ring]
    positivity
  have hneg_disc_pos : 0 < -(c1 ^ 2 - 4 * (c2 + c3) * c0) := by
    rw [show -(c1 ^ 2 - 4 * (c2 + c3) * c0) = 4 * p ^ 6 + 32 * p ^ 5 * q + 96 * p ^ 4 * q ^ 2 +
        144 * p ^ 3 * q ^ 3 + 116 * p ^ 2 * q ^ 4 + 48 * p * q ^ 5 + 8 * q ^ 6 + 28 * p ^ 5 +
        176 * p ^ 4 * q + 408 * p ^ 3 * q ^ 2 + 448 * p ^ 2 * q ^ 3 + 236 * p * q ^ 4 +
        48 * q ^ 5 + 83 * p ^ 4 + 388 * p ^ 3 * q + 642 * p ^ 2 * q ^ 2 + 452 * p * q ^ 3 +
        115 * q ^ 4 + 128 * p ^ 3 + 416 * p ^ 2 * q + 432 * p * q ^ 2 + 144 * q ^ 3 +
        106 * p ^ 2 + 212 * p * q + 102 * q ^ 2 + 44 * p + 40 * q + 7 by
      dsimp [c0, c1, c2, c3]; rw [show β = 1 + p by dsimp [p]; ring,
        show n = p + q by dsimp [p, q]; ring]; ring]
    positivity
  have hmul_pos : 0 < 4 * (c2 + c3) * (c0 + c1 * t + (c2 + c3) * t ^ 2) := by
    rw [show 4 * (c2 + c3) * (c0 + c1 * t + (c2 + c3) * t ^ 2) =
      (2 * (c2 + c3) * t + c1) ^ 2 + -(c1 ^ 2 - 4 * (c2 + c3) * c0) by ring]; positivity
  exact (by nlinarith : 0 ≤ c0 + c1 * t + (c2 + c3) * t ^ 2).trans hle_quad

private lemma negP_tmax_nonneg {n β : ℝ} (hβ_lo : 1 < β) (hβ_hi : β < n + 1) :
    0 ≤ negP n β (n * (n + β) / (β * (n + 1))) := by
  let p : ℝ := β - 1; let q : ℝ := n + 1 - β
  have hp : 0 < p := sub_pos.mpr hβ_lo; have hq : 0 < q := sub_pos.mpr hβ_hi
  have hβ_pos : 0 < β := zero_lt_one.trans hβ_lo; have hn_pos : 0 < n := by linarith
  have hnum_eq : negP n β (n * (n + β) / (β * (n + 1))) * (β * (n + 1)) ^ 3 =
      5 * p ^ 9 + 34 * p ^ 8 * q + 100 * p ^ 7 * q ^ 2 + 166 * p ^ 6 * q ^ 3 + 170 * p ^ 5 * q ^ 4
      + 110 * p ^ 4 * q ^ 5 + 44 * p ^ 3 * q ^ 6 + 10 * p ^ 2 * q ^ 7 + p * q ^ 8 + 47 * p ^ 8 +
      287 * p ^ 7 * q + 749 * p ^ 6 * q ^ 2 + 1087 * p ^ 5 * q ^ 3 + 955 * p ^ 4 * q ^ 4 +
      517 * p ^ 3 * q ^ 5 + 167 * p ^ 2 * q ^ 6 + 29 * p * q ^ 7 + 2 * q ^ 8 + 148 * p ^ 7 +
      793 * p ^ 6 * q + 1782 * p ^ 5 * q ^ 2 + 2171 * p ^ 4 * q ^ 3 + 1544 * p ^ 3 * q ^ 4 +
      639 * p ^ 2 * q ^ 5 + 142 * p * q ^ 6 + 13 * q ^ 7 + 197 * p ^ 6 + 940 * p ^ 5 * q +
      1821 * p ^ 4 * q ^ 2 + 1830 * p ^ 3 * q ^ 3 + 1005 * p ^ 2 * q ^ 4 + 286 * p * q ^ 5 +
      33 * q ^ 6 + 121 * p ^ 5 + 524 * p ^ 4 * q + 871 * p ^ 3 * q ^ 2 + 696 * p ^ 2 * q ^ 3 +
      268 * p * q ^ 4 + 40 * q ^ 5 + 33 * p ^ 4 + 131 * p ^ 3 * q + 182 * p ^ 2 * q ^ 2 +
      106 * p * q ^ 3 + 22 * q ^ 4 + 11 * p ^ 3 + 21 * p ^ 2 * q + 15 * p * q ^ 2 + 4 * q ^ 3 +
      12 * p ^ 2 + 11 * p * q + 2 * q ^ 2 + 6 * p + 3 * q + 1 := by
    rw [negP_def]; field_simp; rw [show β = 1 + p by dsimp [p]; ring,
      show n = p + q by dsimp [p, q]; ring]; ring
  have hnum_pos : 0 < negP n β (n * (n + β) / (β * (n + 1))) * (β * (n + 1)) ^ 3 := by
    rw [hnum_eq]; positivity
  exact le_of_lt (pos_of_mul_pos_left hnum_pos (by positivity : 0 ≤ (β * (n + 1)) ^ 3))

private lemma negP_nonneg_of_one_lt {n β t : ℝ} (hβ_lo : 1 < β) (hβ_hi : β < n + 1)
    (ht₁ : 1 < t) (ht_hi : t ≤ n * (n + β) / (β * (n + 1))) : 0 ≤ negP n β t := by
  let u : ℝ := t - 1; let umax : ℝ := n * (n + β) / (β * (n + 1)) - 1
  have hn_pos : 0 < n := by linarith
  have hβ_pos : 0 < β := zero_lt_one.trans hβ_lo
  have hu_pos : 0 < u := sub_pos.mpr ht₁; have hu_le : u ≤ umax := sub_le_sub_right ht_hi 1
  have humax_pos : 0 < umax := hu_pos.trans_le hu_le
  let k0 : ℝ := 2 * β + 2 * n ^ 3 + 6 * n ^ 2 + 5 * n
  let k1 : ℝ := 6 * β + 4 * n ^ 3 + 12 * n ^ 2 + 10 * n - 1
  let k2raw : ℝ := β * (-2 * n ^ 2 - 4 * n + 4) + 3 * n ^ 3 + 10 * n ^ 2 + 10 * n
  let c3 : ℝ := -(2 * β - 1) * n * (n + 2); let k2 : ℝ := k2raw + c3 * umax
  have hk0 : 0 < k0 := by dsimp [k0]; positivity
  have hk1 : 0 < k1 := by
    have : 1 ≤ n := by
      by_contra hlt; push Not at hlt
      have : n * (n + β) < β * (n + 1) := by nlinarith
      linarith [(le_div_iff₀ (by positivity : 0 < β * (n + 1))).mp (ht₁.le.trans ht_hi)]
    dsimp [k1]; nlinarith
  have hc3 : c3 ≤ 0 := by
    have : 0 ≤ (2 * β - 1) * n * (n + 2) := by
      have : 0 ≤ 2 * β - 1 := by linarith
      positivity
    dsimp [c3]; linarith
  have hexp : ∀ v : ℝ, negP n β (1 + v) = k0 + k1 * v + k2raw * v ^ 2 + c3 * v ^ 3 := fun v ↦ by
    rw [negP_def]; dsimp [k0, k1, k2raw, c3]; ring
  have hquad_le : k0 + k1 * u + k2 * u ^ 2 ≤ negP n β t := by
    rw [show t = 1 + u by dsimp [u]; ring, hexp u]
    have : c3 * u ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc3 (sq_nonneg u)
    have hcube : c3 * umax * u ^ 2 ≤ c3 * u ^ 3 := by nlinarith
    dsimp [k2]; linarith
  by_cases hk2 : 0 ≤ k2
  · exact (by positivity : 0 ≤ k0 + k1 * u + k2 * u ^ 2).trans hquad_le
  · push Not at hk2
    have htmax_nn : 0 ≤ k0 + k1 * umax + k2 * umax ^ 2 := by
      rw [show k0 + k1 * umax + k2 * umax ^ 2 = negP n β (1 + umax) by
        rw [hexp umax]; dsimp [k2]; ring, show 1 + umax = n * (n + β) / (β * (n + 1)) by
        dsimp [umax]; ring]
      exact negP_tmax_nonneg hβ_lo hβ_hi
    have hmul_nn : 0 ≤ umax * (k0 + k1 * u + k2 * u ^ 2) := by
      rw [show umax * (k0 + k1 * u + k2 * u ^ 2) = (umax - u) * k0 +
        u * (k0 + k1 * umax + k2 * umax ^ 2) + (-k2) * umax * u * (umax - u) by ring]
      have h1 := mul_nonneg (sub_nonneg.mpr hu_le) hk0.le
      have h2 := mul_nonneg hu_pos.le htmax_nn
      have h3 : 0 ≤ (-k2) * umax * u * (umax - u) := by
        have : 0 < -k2 := neg_pos.mpr hk2; have : 0 ≤ umax - u := sub_nonneg.mpr hu_le; positivity
      linarith
    exact (nonneg_of_mul_nonneg_right hmul_nn humax_pos).trans hquad_le

private lemma eRatio_le_aRatio {d n : ℕ} {σ β : ℝ}
    (h : UnboundedCond d σ β n) (hσ₁ : σ ≤ 1) :
    eRatio n β (tauParam d σ) ≤ aRatio n β (tauParam d σ) := by
  let τ := tauParam d σ; have hsucc := unboundedCond_succ_of_unboundedCond h hσ₁
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.pos_n
  have hβ_lo : 1 < β := h.one_lt_alpha; have hβ_pos : 0 < β := zero_lt_one.trans hβ_lo
  have hβ_hi : β < (n : ℝ) + 1 := h.alpha_lt_add_one; have hτ_pos : 0 < τ := h.tau_pos
  have hτ_ub : τ ≤ (n : ℝ) * ((n : ℝ) + β) / (β * ((n : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]; linarith [h.denom2_pos]
  have hτ_lt_n1 : τ < (n : ℝ) + 1 := by simpa [Nat.cast_succ] using hsucc.tau_lt_n
  have hden_eps_pos : 0 < ((n : ℝ) + 1) * ((n : ℝ) + 1 + β) - β * ((n : ℝ) + 2) * τ := by
    simpa [τ, Nat.cast_succ, add_assoc, one_add_one_eq_two] using hsucc.denom2_pos
  let A := ((n : ℝ) + 1) * ((n : ℝ) + β); let B := (β - 1) * (n : ℝ)
  let C := ((n : ℝ) + 1) * ((n : ℝ) + 1 + β); let D := β * ((n : ℝ) + 2); let M := (n : ℝ) + 1
  let F : ℝ → ℝ := fun t ↦ Real.log (A - B * t) + (β - 1) * Real.log (M + t) -
    Real.log (C - D * t) + β * Real.log (M - t)
  let F' : ℝ → ℝ := fun t ↦ β * (β - 1) * negP (n : ℝ) β t /
    ((M + t) * (M - t) * (A - B * t) * (C - D * t))
  have hAB : ∀ t ∈ Icc 0 τ, 0 < A - B * t := fun t ht ↦ by
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr h.pos_d
    have hτ4 : 4 ≤ τ := by linarith [four_le_tauParam d h.pos_sigma hσ₁]
    have hact : 0 < A - B * τ := by
      have : A - B * τ - C + D * τ = 2 * β * τ + (n : ℝ) * τ - (n : ℝ) - 1 := by
        dsimp [A, B, C, D]; ring
      dsimp [C, D] at this; nlinarith
    have : 0 ≤ B := mul_nonneg (sub_nonneg.mpr hβ_lo.le) hn_pos.le; nlinarith [ht.2]
  have hCD : ∀ t ∈ Icc 0 τ, 0 < C - D * t := fun t ht ↦ by
    have : 0 ≤ D := by positivity
    nlinarith [ht.2]
  have hMp : ∀ t ∈ Icc 0 τ, 0 < M + t := fun t ht ↦ by dsimp [M]; linarith [ht.1]
  have hMm : ∀ t ∈ Icc 0 τ, 0 < M - t := fun t ht ↦ by dsimp [M]; linarith [ht.2]
  have hderiv : ∀ t ∈ Icc 0 τ, HasDerivAt F (F' t) t := fun t ht ↦ by
    have h1 := hAB t ht; have h2 := hMp t ht; have h3 := hCD t ht; have h4 := hMm t ht
    have d1 : HasDerivAt (fun s ↦ Real.log (A - B * s)) ((0 - B * 1) / (A - B * t)) t := by
      simpa using ((hasDerivAt_const t A).sub ((hasDerivAt_id t).const_mul B)).log h1.ne'
    have d2 : HasDerivAt (fun s ↦ (β - 1) * Real.log (M + s))
        ((β - 1) * ((0 + 1) / (M + t))) t := by
      simpa using (((hasDerivAt_const t M).add (hasDerivAt_id t)).log h2.ne').const_mul (β - 1)
    have d3 : HasDerivAt (fun s ↦ Real.log (C - D * s)) ((0 - D * 1) / (C - D * t)) t := by
      simpa using ((hasDerivAt_const t C).sub ((hasDerivAt_id t).const_mul D)).log h3.ne'
    have d4 : HasDerivAt (fun s ↦ β * Real.log (M - s)) (β * ((0 - 1) / (M - t))) t := by
      simpa using (((hasDerivAt_const t M).sub (hasDerivAt_id t)).log h4.ne').const_mul β
    have hval : (0 - B * 1) / (A - B * t) + (β - 1) * ((0 + 1) / (M + t)) -
        (0 - D * 1) / (C - D * t) + β * ((0 - 1) / (M - t)) = F' t := by
      dsimp [F']
      rw [eq_div_iff (by positivity : (M + t) * (M - t) * (A - B * t) * (C - D * t) ≠ 0)]
      rw [add_mul, sub_mul, add_mul,
        show (0 - B * 1) / (A - B * t) * ((M + t) * (M - t) * (A - B * t) * (C - D * t)) =
          -B * (M + t) * (M - t) * (C - D * t) by
            rw [div_mul_eq_mul_div, div_eq_iff h1.ne']; ring,
        show (β - 1) * ((0 + 1) / (M + t)) * ((M + t) * (M - t) * (A - B * t) * (C - D * t)) =
          (β - 1) * (M - t) * (A - B * t) * (C - D * t) by
            rw [mul_div_assoc', div_mul_eq_mul_div, div_eq_iff h2.ne']; ring,
        show (0 - D * 1) / (C - D * t) * ((M + t) * (M - t) * (A - B * t) * (C - D * t)) =
          -D * (M + t) * (M - t) * (A - B * t) by
            rw [div_mul_eq_mul_div, div_eq_iff h3.ne']; ring,
        show β * ((0 - 1) / (M - t)) * ((M + t) * (M - t) * (A - B * t) * (C - D * t)) =
          -β * (M + t) * (A - B * t) * (C - D * t) by
            rw [mul_div_assoc', div_mul_eq_mul_div, div_eq_iff h4.ne']; ring]
      dsimp [A, B, C, D, M]; rw [negP_def]; ring
    rw [← hval]; exact ((d1.add d2).sub d3).add d4
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 τ)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ by
      have hti := interior_subset ht
      have h1 := hAB t hti; have h2 := hMp t hti; have h3 := hCD t hti; have h4 := hMm t hti
      have hnegP : 0 ≤ negP (n : ℝ) β t := by
        by_cases ht1 : t ≤ 1
        · exact negP_nonneg_of_le_one hβ_lo hβ_hi ht1
        · exact negP_nonneg_of_one_lt hβ_lo hβ_hi (not_le.mp ht1) (hti.2.trans hτ_ub)
      have hβ1 : 0 ≤ β - 1 := sub_nonneg.mpr hβ_lo.le; dsimp [F']; positivity
  have hF0_le := hmono (left_mem_Icc.mpr hτ_pos.le) (right_mem_Icc.mpr hτ_pos.le) hτ_pos.le
  have hτ_mem : τ ∈ Icc 0 τ := right_mem_Icc.mpr hτ_pos.le
  have hABτ := hAB τ hτ_mem; have hCDτ := hCD τ hτ_mem
  have hMpτ := hMp τ hτ_mem; have hMmτ := hMm τ hτ_mem
  have hA_pos : 0 < A := (by positivity); have hC_pos : 0 < C := by positivity
  have hM_pos : 0 < M := by positivity
  have ha1 : 1 - (β - 1) * (n : ℝ) * τ / (((n : ℝ) + 1) * ((n : ℝ) + β)) =
      (A - B * τ) / A := by dsimp [A, B]; field_simp
  have ha2 : 1 + τ / ((n : ℝ) + 1) = (M + τ) / M := by dsimp [M]; field_simp
  have he1 : 1 - β * ((n : ℝ) + 2) * τ / (((n : ℝ) + 1 + β) * ((n : ℝ) + 1)) =
      (C - D * τ) / C := by dsimp [C, D]; field_simp
  have he2 : 1 - τ / ((n : ℝ) + 1) = (M - τ) / M := by dsimp [M]; field_simp
  have ha_pos : 0 < aRatio n β τ := by
    rw [aRatio_def, ha1, ha2]
    exact mul_pos (div_pos hABτ hA_pos) (Real.rpow_pos_of_pos (div_pos hMpτ hM_pos) _)
  have he_pos : 0 < eRatio n β τ := by
    rw [eRatio_def, he1, he2]
    exact div_pos (div_pos hCDτ hC_pos) (Real.rpow_pos_of_pos (div_pos hMmτ hM_pos) _)
  have hlog_eq : Real.log (aRatio n β τ) - Real.log (eRatio n β τ) = F τ - F 0 := by
    rw [aRatio_def, eRatio_def, ha1, ha2, he1, he2,
      Real.log_mul (div_pos hABτ hA_pos).ne' (Real.rpow_pos_of_pos (div_pos hMpτ hM_pos) _).ne',
      Real.log_div hABτ.ne' hA_pos.ne', Real.log_rpow (div_pos hMpτ hM_pos),
      Real.log_div hMpτ.ne' hM_pos.ne',
      Real.log_div (div_pos hCDτ hC_pos).ne' (Real.rpow_pos_of_pos (div_pos hMmτ hM_pos) _).ne',
      Real.log_div hCDτ.ne' hC_pos.ne', Real.log_rpow (div_pos hMmτ hM_pos),
      Real.log_div hMmτ.ne' hM_pos.ne']
    dsimp [F]; simp only [mul_zero, sub_zero, add_zero]; ring
  exact (Real.log_le_log_iff he_pos ha_pos).mp (by linarith)

/-- Direct algebraic comparison: under `UnboundedCond d σ β n` and $\sigma \le 1$,
`actualD32Bound d σ β n ≤ epsAlpha2 d σ β (n + 1)`. -/
theorem actualD32Bound_le_epsAlpha2 {d n : ℕ} {σ β : ℝ}
    (h : UnboundedCond d σ β n) (hσ₁ : σ ≤ 1) :
    actualD32Bound d σ β n ≤ epsAlpha2 d σ β (n + 1) := by
  rw [actualD32Bound_def, epsAlpha2_def]
  have hsucc := unboundedCond_succ_of_unboundedCond h hσ₁
  have hp1 := piece1_t23_diff_le h.pos_n h.pos_d h.one_lt_alpha
  have hp2 := piece1_t1_diff_ge h hσ₁; have h4 := eRatio_le_aRatio h hσ₁
  have he_pos : 0 < eRatio n β (tauParam d σ) := by
    rw [eRatio_def]
    rw [show 1 - β * ((n : ℝ) + 2) * tauParam d σ / (((n : ℝ) + 1 + β) * ((n : ℝ) + 1)) =
        1 - β * (((n + 1 : ℕ) : ℝ) + 1) * tauParam d σ /
          ((((n + 1 : ℕ) : ℝ) + β) * ((n + 1 : ℕ) : ℝ)) by push_cast; ring,
      show 1 - tauParam d σ / ((n : ℝ) + 1) =
        1 - tauParam d σ / ((n + 1 : ℕ) : ℝ) by push_cast; ring]
    exact div_pos hsucc.one_sub_num2_pos (Real.rpow_pos_of_pos hsucc.one_sub_tau_div_pos β)
  have hlog := Real.log_le_log (lt_min zero_lt_one he_pos) (min_le_min le_rfl h4)
  have hβ1_pos : 0 < 1 / (2 * (β - 1)) := by have := sub_pos.mpr h.one_lt_alpha; positivity
  have ht4 := mul_le_mul_of_nonneg_left hlog hβ1_pos.le
  dsimp only
  rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring,
    show ((n + 1 : ℕ) : ℝ) + β = (n : ℝ) + 1 + β by push_cast; ring,
    show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; rfl, ← aRatio_def,
    show (1 - β * ((n : ℝ) + 2) * tauParam d σ / (((n : ℝ) + 1 + β) * ((n : ℝ) + 1))) /
      (1 - tauParam d σ / ((n : ℝ) + 1)) ^ β = eRatio n β (tauParam d σ) by rw [eRatio_def]]
  linarith

/-- Consequence for the unbounded bound: under `UnboundedCond d σ β n` and $\sigma \le 1$,
`actualD32Bound d σ β n ≤ epsUnbounded d σ β (n + 1)`. -/
theorem actualD32Bound_le_epsUnbounded {d n : ℕ} {σ β : ℝ}
    (h : UnboundedCond d σ β n) (hσ₁ : σ ≤ 1) :
    actualD32Bound d σ β n ≤ epsUnbounded d σ β (n + 1) := by
  rw [epsUnbounded_def]; exact (actualD32Bound_le_epsAlpha2 h hσ₁).trans (le_max_right _ _)

end DirectD32Bound

/-! ### Bounded-Condition Interval Equivalence and `corBound` API -/

section BoundedCorIntervalAndBound

/-- When $c > 1$, the condition $\alpha < \frac{c^2}{2c - 1}$ implies $\alpha < c$. -/
theorem lt_of_lt_sq_div {c α : ℝ} (hc : 1 < c) (hαc : α < c ^ 2 / (2 * c - 1)) : α < c := by
  have h2c : 0 < 2 * c - 1 := by linarith
  exact hαc.trans ((div_lt_iff₀ h2c).mpr (by nlinarith))

/-- Equivalence between the bounded-condition weak-triangle interval $\frac{c - 1}{c - \alpha} < p
< \frac{c}{\alpha}$ and $p > 1$, $p\alpha < c$, $\frac{p\alpha - 1}{p - 1} < c$. -/
theorem cor_interval_iff {c α : ℝ} (hc : 1 < c) (hα : 1 < α) (hαc : α < c ^ 2 / (2 * c - 1))
    (p : ℝ) :
    (c - 1) / (c - α) < p ∧ p < c / α ↔ 1 < p ∧ p * α < c ∧ (p * α - 1) / (p - 1) < c := by
  have hca_pos : 0 < c - α := sub_pos.mpr (lt_of_lt_sq_div hc hαc)
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have h1_lt_frac : 1 < (c - 1) / (c - α) := by rw [one_lt_div hca_pos]; linarith
  constructor
  · rintro ⟨hlo, hhi⟩
    have hp1 : 1 < p := h1_lt_frac.trans hlo
    have hmul := (div_lt_iff₀ hca_pos).mp hlo
    exact ⟨hp1, (lt_div_iff₀ hα_pos).mp hhi, (div_lt_iff₀ (sub_pos.mpr hp1)).mpr (by linarith)⟩
  · rintro ⟨hp1, hpα, hfrac⟩
    have hmul := (div_lt_iff₀ (sub_pos.mpr hp1)).mp hfrac
    exact ⟨(div_lt_iff₀ hca_pos).mpr (by linarith), (lt_div_iff₀ hα_pos).mpr hpα⟩

/-- Existence of $p \in \bigl(\frac{c - 1}{c - \alpha}, \frac{c}{\alpha}\bigr)$ for
$1 < \alpha < c$ is equivalent to $\alpha < \frac{c^2}{2c - 1}$. -/
theorem exists_cor_p_iff {c α : ℝ} (hα : 1 < α) (hαc : α < c) :
    (∃ p : ℝ, (c - 1) / (c - α) < p ∧ p < c / α) ↔ α < c ^ 2 / (2 * c - 1) := by
  have hca_pos : 0 < c - α := sub_pos.mpr hαc; have hα_pos : 0 < α := zero_lt_one.trans hα
  have h2c_pos : 0 < 2 * c - 1 := by linarith
  constructor
  · rintro ⟨p, hlo, hhi⟩
    have hgap := hlo.trans hhi; rw [div_lt_div_iff₀ hca_pos hα_pos] at hgap
    rw [lt_div_iff₀ h2c_pos]; linarith
  · intro hsq
    have hgap : (c - 1) / (c - α) < c / α := by
      rw [div_lt_div_iff₀ hca_pos hα_pos]; linarith [(lt_div_iff₀ h2c_pos).mp hsq]
    exact exists_between hgap

/-- Existence of $p > 1$ satisfying $\max\bigl\{p\alpha, \frac{p\alpha - 1}{p - 1}\bigr\} < c$
for $c > 1, \alpha > 1$ is equivalent to $\alpha < \frac{c^2}{2c - 1}$. -/
theorem exists_cor_p_max_iff {c α : ℝ} (hc : 1 < c) (hα : 1 < α) :
    (∃ p : ℝ, 1 < p ∧ p * α < c ∧ (p * α - 1) / (p - 1) < c) ↔ α < c ^ 2 / (2 * c - 1) := by
  constructor
  · rintro ⟨p, hp1, hpα, hfrac⟩
    have hαc : α < c := by nlinarith
    have h1 := (div_lt_iff₀ (sub_pos.mpr hp1)).mp hfrac
    exact (exists_cor_p_iff hα hαc).mp ⟨p, (div_lt_iff₀ (sub_pos.mpr hαc)).mpr (by linarith),
      (lt_div_iff₀ (zero_lt_one.trans hα)).mpr hpα⟩
  · intro hαc
    obtain ⟨p, hp⟩ := (exists_cor_p_iff hα (lt_of_lt_sq_div hc hαc)).mpr hαc
    exact ⟨p, (cor_interval_iff hc hα hαc p).mp hp⟩

/-- Nonemptiness of the feasible bounded-condition RDP set `corBoundSet`. -/
theorem corBoundSet_nonempty {d n : ℕ} {σ α : ℝ}
    (hc : 1 < cParam d σ n) (hα : 1 < α)
    (hαc : α < cParam d σ n ^ 2 / (2 * cParam d σ n - 1)) :
    (corBoundSet d σ α n).Nonempty := by
  obtain ⟨p, hp⟩ := (exists_cor_p_iff hα (lt_of_lt_sq_div hc hαc)).mpr hαc
  rw [corBoundSet_def]; exact ⟨_, p, hp.1, hp.2, rfl⟩

private lemma epsAlpha1_pos_of_lt_add_one {d m : ℕ} {σ β : ℝ}
    (hm : 0 < m) (hd : 0 < d) (hτ : 0 < tauParam d σ) (hβ : 1 < β)
    (hβm : β < (m : ℝ) + 1) : 0 < epsAlpha1 d σ β m := by
  rw [epsAlpha1_def]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hβ_pos : 0 < β := zero_lt_one.trans hβ; have hβ_sub : 0 < β - 1 := sub_pos.mpr hβ
  have hden1 : 0 < (m : ℝ) + 1 - β := sub_pos.mpr hβm
  have h1 : 0 < β / 2 * (tauParam d σ / (((m : ℝ) + 1) * ((m : ℝ) + 1 - β))) := by positivity
  have hbern : 1 - β / ((m : ℝ) + 1) ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ β := by
    have hb := one_sub_mul_le_rpow_one_sub hβ.le (by rw [div_le_one hm1_pos]; linarith :
      1 / ((m : ℝ) + 1) ≤ 1)
    rw [show 1 - 1 / ((m : ℝ) + 1) = (m : ℝ) / ((m : ℝ) + 1) by field_simp; ring] at hb
    rwa [show β / ((m : ℝ) + 1) = β * (1 / ((m : ℝ) + 1)) by ring]
  have hlog_le : Real.log (1 - β / ((m : ℝ) + 1)) ≤ β * Real.log ((m : ℝ) / ((m : ℝ) + 1)) := by
    have hlhs : 0 < 1 - β / ((m : ℝ) + 1) := by rw [sub_pos, div_lt_one hm1_pos]; exact hβm
    exact (Real.log_le_log hlhs hbern).trans_eq
      (Real.log_rpow (by positivity : (0 : ℝ) < (m : ℝ) / ((m : ℝ) + 1)) β)
  have h2 : 0 ≤ β * (d : ℝ) / (2 * (β - 1)) * Real.log ((m : ℝ) / ((m : ℝ) + 1)) -
      (d : ℝ) / (2 * (β - 1)) * Real.log (1 - β / ((m : ℝ) + 1)) := by
    rw [show β * (d : ℝ) / (2 * (β - 1)) * Real.log ((m : ℝ) / ((m : ℝ) + 1)) -
        (d : ℝ) / (2 * (β - 1)) * Real.log (1 - β / ((m : ℝ) + 1)) = (d : ℝ) / (2 * (β - 1)) *
          (β * Real.log ((m : ℝ) / ((m : ℝ) + 1)) - Real.log (1 - β / ((m : ℝ) + 1))) by ring]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hlog_le)
  set q := (1 + β * ((m : ℝ) * tauParam d σ / (((m : ℝ) + 1) * ((m : ℝ) + 1 - β)))) /
    (1 + tauParam d σ / ((m : ℝ) + 1)) ^ β
  have hlog_np : Real.log (min 1 q) ≤ 0 := by
    rw [← Real.log_one]; exact Real.log_le_log (lt_min zero_lt_one (by dsimp [q]; positivity))
      (min_le_left 1 q)
  have h3 : 0 ≤ -(1 / (2 * (β - 1)) * Real.log (min 1 q)) := by
    rw [neg_nonneg]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog_np
  dsimp only; linarith

/-- Every element of `corBoundSet` is nonnegative under $1 < \alpha < c$ and
$\frac{n}{n + 1} < \tau$. -/
theorem corBoundSet_nonneg {d n : ℕ} {σ α : ℝ}
    (hα : 1 < α) (hαc : α < cParam d σ n) (hτ : (n : ℝ) / ((n : ℝ) + 1) < tauParam d σ) :
    ∀ v ∈ corBoundSet d σ α n, 0 ≤ v := by
  intro v hv; rw [corBoundSet_def] at hv; obtain ⟨p, hlo, hhi, rfl⟩ := hv
  have hca_pos : 0 < cParam d σ n - α := sub_pos.mpr hαc
  have hp1 : 1 < p := (by rw [one_lt_div hca_pos]; linarith :
    1 < (cParam d σ n - 1) / (cParam d σ n - α)).trans hlo
  have hcond1 : UnboundedCond d σ (p * α) n := (unboundedCond_iff d σ (p * α) n).mpr
    ⟨hτ, by nlinarith, (lt_div_iff₀ (zero_lt_one.trans hα)).mp hhi⟩
  have hβ_gt1 : 1 < (p * α - 1) / (p - 1) := by rw [one_lt_div (sub_pos.mpr hp1)]; nlinarith
  have hβ_lt_n2 : (p * α - 1) / (p - 1) < ((n + 1 : ℕ) : ℝ) + 1 := by
    have h1 : (p * α - 1) / (p - 1) < cParam d σ n := by
      rw [div_lt_iff₀ (sub_pos.mpr hp1)]; linarith [(div_lt_iff₀ hca_pos).mp hlo]
    have h2 : cParam d σ n ≤ (n : ℝ) + 1 := by rw [cParam_def]; exact min_le_left _ _
    simp only [Nat.cast_succ]; linarith
  have heps2 : 0 ≤ epsUnbounded d σ ((p * α - 1) / (p - 1)) (n + 1) := by
    rw [epsUnbounded_def]
    exact le_max_of_le_left (epsAlpha1_pos_of_lt_add_one (Nat.succ_pos n) hcond1.pos_d
      hcond1.tau_pos hβ_gt1 hβ_lt_n2).le
  have hcoeff : 0 ≤ (α - 1 / p) / (α - 1) := by
    have h1p : 1 / p < 1 := by rw [div_lt_one (zero_lt_one.trans hp1)]; exact hp1
    exact div_nonneg (by linarith) (sub_pos.mpr hα).le
  exact add_nonneg (mul_nonneg hcoeff (epsUnbounded_nonneg hcond1)) heps2

/-- `corBoundSet` is bounded below under $1 < \alpha < c$ and $\frac{n}{n + 1} < \tau$. -/
theorem corBoundSet_bddBelow {d n : ℕ} {σ α : ℝ}
    (hα : 1 < α) (hαc : α < cParam d σ n) (hτ : (n : ℝ) / ((n : ℝ) + 1) < tauParam d σ) :
    BddBelow (corBoundSet d σ α n) := ⟨0, fun v hv ↦ corBoundSet_nonneg hα hαc hτ v hv⟩

/-- Nonnegativity of `corBound d σ α n` under $1 < \alpha < c$ and $\frac{n}{n + 1} < \tau$. -/
theorem corBound_nonneg {d n : ℕ} {σ α : ℝ}
    (hα : 1 < α) (hαc : α < cParam d σ n) (hτ : (n : ℝ) / ((n : ℝ) + 1) < tauParam d σ) :
    0 ≤ corBound d σ α n := by
  rw [corBound_def]; exact Real.sInf_nonneg (corBoundSet_nonneg hα hαc hτ)

/-- Upper bound `corBound d σ α n ≤ v` for any feasible member $v \in \mathrm{corBoundSet}$. -/
theorem corBound_le_of_mem {d n : ℕ} {σ α : ℝ}
    (hα : 1 < α) (hαc : α < cParam d σ n) (hτ : (n : ℝ) / ((n : ℝ) + 1) < tauParam d σ)
    {v : ℝ} (hv : v ∈ corBoundSet d σ α n) : corBound d σ α n ≤ v := by
  rw [corBound_def]; exact csInf_le (corBoundSet_bddBelow hα hαc hτ) hv

/-- Literal `cor:main-public` algebraic failure: when $\frac{1}{2} < c \le 1 < \alpha <
\frac{c^2}{2c - 1}$, $\frac{c}{\alpha} < \frac{c - 1}{c - \alpha}$, so `corBoundSet = ∅`. -/
theorem corBoundSet_empty_of_cParam_le_one {d n : ℕ} {σ α : ℝ}
    (hc_lo : 1 / 2 < cParam d σ n) (hc_hi : cParam d σ n ≤ 1)
    (hα : 1 < α) (hαc : α < cParam d σ n ^ 2 / (2 * cParam d σ n - 1)) :
    corBoundSet d σ α n = ∅ := by
  ext v; simp only [Set.mem_empty_iff_false, iff_false]; rw [corBoundSet_def]
  rintro ⟨p, hlo, hhi, -⟩
  have hα_pos : 0 < α := zero_lt_one.trans hα; have hαc_pos : 0 < α - cParam d σ n := by linarith
  have hne : cParam d σ n - α ≠ 0 := sub_ne_zero.mpr (by linarith)
  have hsq := (lt_div_iff₀ (by linarith : 0 < 2 * cParam d σ n - 1)).mp hαc
  have hgap : cParam d σ n / α < (cParam d σ n - 1) / (cParam d σ n - α) := by
    rw [show (cParam d σ n - 1) / (cParam d σ n - α) =
      (1 - cParam d σ n) / (α - cParam d σ n) by field_simp [hne, hαc_pos.ne']; ring,
      div_lt_div_iff₀ hα_pos hαc_pos]; linarith
  linarith

/-- When $\frac{1}{2} < c \le 1 < \alpha < \frac{c^2}{2c - 1}$, `corBound d σ α n = 0`. -/
theorem corBound_eq_zero_of_cParam_le_one {d n : ℕ} {σ α : ℝ}
    (hc_lo : 1 / 2 < cParam d σ n) (hc_hi : cParam d σ n ≤ 1)
    (hα : 1 < α) (hαc : α < cParam d σ n ^ 2 / (2 * cParam d σ n - 1)) :
    corBound d σ α n = 0 := by
  rw [corBound_def, corBoundSet_empty_of_cParam_le_one hc_lo hc_hi hα hαc, Real.sInf_empty]

/-- Concrete parameter witness for the literal `cor:main-public` failure when $c \le 1$
($d = 1, n = 4, \sigma = \frac{3}{4}, \alpha = \frac{11}{10}$). -/
theorem corBoundSet_witness_empty_c_le_one :
    tauParam 1 (3 / 4) = 16 / 3 ∧ cParam 1 (3 / 4) 4 = 12 / 17 ∧
    (1 / 2 : ℝ) < cParam 1 (3 / 4) 4 ∧ cParam 1 (3 / 4) 4 ≤ 1 ∧ (1 : ℝ) < 11 / 10 ∧
    (11 / 10 : ℝ) < cParam 1 (3 / 4) 4 ^ 2 / (2 * cParam 1 (3 / 4) 4 - 1) ∧
    corBoundSet 1 (3 / 4) (11 / 10) 4 = ∅ ∧ corBound 1 (3 / 4) (11 / 10) 4 = 0 := by
  have hτ : tauParam 1 (3 / 4) = 16 / 3 := by rw [tauParam_def]; norm_num
  have hc : cParam 1 (3 / 4) 4 = 12 / 17 := by rw [cParam_def, hτ]; norm_num
  have h1 : (1 / 2 : ℝ) < cParam 1 (3 / 4) 4 := by rw [hc]; norm_num
  have h2 : cParam 1 (3 / 4) 4 ≤ 1 := by rw [hc]; norm_num
  have h3 : (1 : ℝ) < 11 / 10 := by norm_num
  have h4 : (11 / 10 : ℝ) < cParam 1 (3 / 4) 4 ^ 2 / (2 * cParam 1 (3 / 4) 4 - 1) := by
    rw [hc]; norm_num
  exact ⟨hτ, hc, h1, h2, h3, h4,
    corBoundSet_empty_of_cParam_le_one h1 h2 h3 h4,
    corBound_eq_zero_of_cParam_le_one h1 h2 h3 h4⟩

end BoundedCorIntervalAndBound

/-! ### Bounded-Condition Bridge Counterexample ($D_3 \notin \mathcal{D}_\sigma$) -/

section BridgeCounterexample

private def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then a else b

private def swapFourFiveEquiv : Fin 6 ≃ Option (Fin 5) where
  toFun := ![some 0, some 1, some 2, some 3, none, some 4]
  invFun o := match o with
    | none => 4 | some 0 => 0 | some 1 => 1 | some 2 => 2 | some 3 => 3 | some 4 => 5
  left_inv j := by fin_cases j <;> rfl
  right_inv o := by cases o with | none => rfl | some k => fin_cases k <;> rfl

/-- Counterexample showing that the unbounded bridge dataset $D_3$ need not lie in
$\mathcal{D}_\sigma$ (`main.tex:368`): for $d = 2, n = 5, \sigma = \frac{4}{5}$, there exist
boundedly adjacent $D_1, D_2 \in \mathcal{D}_{4/5}$ whose extension $D_3 = \mathrm{snoc}(D_1,
D_2(4))$ satisfies `UnboundedAddAdj D₁ D₃` and `UnboundedAddAdj D₂ D₃`, yet
$D_3 \notin \mathcal{D}_{4/5}$. -/
theorem exists_adjacent_inSigmaClass_bridge_not_inSigmaClass :
    ∃ D₁ D₂ : Fin 5 → EuclideanSpace ℝ (Fin 2),
      InSigmaClass 2 5 (4 / 5) D₁ ∧ InSigmaClass 2 5 (4 / 5) D₂ ∧
      InformationTheory.AdjacentDatasets D₁ D₂ ∧
      let D₃ := Fin.snoc D₁ (D₂ 4)
      UnboundedAddAdj D₁ D₃ ∧ UnboundedAddAdj D₂ D₃ ∧ ¬ InSigmaClass 2 6 (4 / 5) D₃ := by
  let D₁ : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
    ![vec2 (-1) (-1), vec2 (-1) 1, vec2 1 (-1), vec2 1 1, vec2 1 0]
  let D₂ : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
    ![vec2 (-1) (-1), vec2 (-1) 1, vec2 1 (-1), vec2 1 1, vec2 (-1) 0]
  have hnorm₁ : IsNormalizedDataset D₁ := by
    rw [isNormalizedDataset_iff]; intro i; rw [isNormalizedRecord_iff]; intro j
    fin_cases i <;> fin_cases j <;> simp [D₁, vec2]
  have hnorm₂ : IsNormalizedDataset D₂ := by
    rw [isNormalizedDataset_iff]; intro i; rw [isNormalizedRecord_iff]; intro j
    fin_cases i <;> fin_cases j <;> simp [D₂, vec2]
  have hcov₁ : ∀ j k : Fin 2, sampleCov D₁ j k =
      if j = k then (if j = 0 then (24 / 25 : ℝ) else 4 / 5) else 0 := fun j k ↦ by
    rw [sampleCov_apply]; fin_cases j <;> fin_cases k <;>
      simp [Fin.sum_univ_five, sampleMean_apply, D₁, vec2] <;> norm_num
  have hcov₂ : ∀ j k : Fin 2, sampleCov D₂ j k =
      if j = k then (if j = 0 then (24 / 25 : ℝ) else 4 / 5) else 0 := fun j k ↦ by
    rw [sampleCov_apply]; fin_cases j <;> fin_cases k <;>
      simp [Fin.sum_univ_five, sampleMean_apply, D₂, vec2] <;> norm_num
  have hsig_of : ∀ (D : Fin 5 → EuclideanSpace ℝ (Fin 2)), IsNormalizedDataset D →
      (∀ j k : Fin 2, sampleCov D j k =
        if j = k then (if j = 0 then (24 / 25 : ℝ) else 4 / 5) else 0) →
      InSigmaClass 2 5 (4 / 5) D := fun D hnorm hcov ↦ by
    rw [inSigmaClass_iff]; refine ⟨hnorm, fun z hz ↦ ?_⟩
    have hnsq : (z 0) ^ 2 + (z 1) ^ 2 = 1 := by
      have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      linarith [(by rw [hz, one_pow] : ‖z‖ ^ 2 = 1)]
    have hquad : z.ofLp ⬝ᵥ (sampleCov D *ᵥ z.ofLp) = 24 / 25 * (z 0) ^ 2 + 4 / 5 * (z 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      rw [hcov 0 0, hcov 0 1, hcov 1 0, hcov 1 1]; simp; ring
    rw [hquad]; nlinarith
  have hadj : InformationTheory.AdjacentDatasets D₁ D₂ := by
    rw [InformationTheory.adjacentDatasets_iff]
    refine ⟨4, fun i hi ↦ ?_⟩; fin_cases i <;> simp_all [D₁, D₂]
  let D₃ : Fin 6 → EuclideanSpace ℝ (Fin 2) := Fin.snoc D₁ (D₂ 4)
  have hu₁ : UnboundedAddAdj D₁ D₃ := unboundedAddAdj_snoc D₁ (D₂ 4)
  have hu₂ : UnboundedAddAdj D₂ D₃ := by
    rw [unboundedAddAdj_iff]; refine ⟨D₁ 4, swapFourFiveEquiv, fun j ↦ ?_⟩; fin_cases j <;> rfl
  have hnot : ¬ InSigmaClass 2 6 (4 / 5) D₃ := by
    intro hD₃; let z : EuclideanSpace ℝ (Fin 2) := vec2 0 1
    have hz : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [z, vec2]
      nlinarith [norm_nonneg z]
    have hquad := hD₃.norm_eq_one_le hz
    have hD₃_eval : ∀ i : Fin 6, D₃ i = match i with
        | 0 => vec2 (-1) (-1) | 1 => vec2 (-1) 1 | 2 => vec2 1 (-1)
        | 3 => vec2 1 1 | 4 => vec2 1 0 | 5 => vec2 (-1) 0 := fun i ↦ by fin_cases i <;> rfl
    have hsc11 : sampleCov D₃ 1 1 = 2 / 3 := by
      rw [sampleCov_apply, sampleMean_apply, Fin.sum_univ_six, Fin.sum_univ_six]
      simp only [hD₃_eval, vec2]; norm_num
    have hval : z.ofLp ⬝ᵥ (sampleCov D₃ *ᵥ z.ofLp) = 2 / 3 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      rw [show z.ofLp 0 = 0 by simp [z, vec2], show z.ofLp 1 = 1 by simp [z, vec2], hsc11]; ring
    linarith
  exact ⟨D₁, D₂, hsig_of D₁ hnorm₁ hcov₁, hsig_of D₂ hnorm₂ hcov₂, hadj, hu₁, hu₂, hnot⟩

end BridgeCounterexample

/-! ### Section 5 Adult-Dataset Numerical Parameter Sanity Checks -/

section NumericalSanity

/-- Adult dataset setting $d = 6$, $\sigma = 0.01$ yields $\tau = 2400$ (`main.tex:557`). -/
theorem tauParam_adult_eq : tauParam 6 (1 / 100) = 2400 := by rw [tauParam_def]; norm_num

/-- At $d = 6, \sigma = 0.01, n = 10^4$, $c = 100000000 / 23992400 \in (4.167, 4.168)$ and
$\frac{c^2}{2c - 1} \in (2.367, 2.369)$ (`main.tex:574-578`). -/
theorem cParam_adult_10000_bounds :
    let c := cParam 6 (1 / 100) 10000
    c = 100000000 / 23992400 ∧ c ∈ Set.Ioo (4167 / 1000) (4168 / 1000) ∧
    c ^ 2 / (2 * c - 1) ∈ Set.Ioo (2367 / 1000) (2369 / 1000) := by
  have hc : cParam 6 (1 / 100) 10000 = 100000000 / 23992400 := by
    rw [cParam_def, tauParam_adult_eq]; norm_num
  refine ⟨hc, ?_, ?_⟩ <;> (rw [hc]; constructor <;> norm_num)

/-- Unbounded admissibility `UnboundedCond 6 (1/100) 4 n` holds for all four Adult sample
sizes $n \in \{10^4, 10^5, 10^6, 10^7\}$ (`main.tex:595-596`). -/
theorem unboundedCond_adult_alpha4 :
    UnboundedCond 6 (1 / 100) 4 (10 ^ 4) ∧ UnboundedCond 6 (1 / 100) 4 (10 ^ 5) ∧
    UnboundedCond 6 (1 / 100) 4 (10 ^ 6) ∧ UnboundedCond 6 (1 / 100) 4 (10 ^ 7) := by
  simp only [unboundedCond_iff, cParam_def, tauParam_adult_eq]
  repeat' first | refine ⟨?_, ?_⟩ | norm_num

/-- At $d = 6, \sigma = 0.01, \alpha = 4, n = 10^4$, the bounded condition $\alpha < \frac{c^2}{2c
- 1}$ fails (`main.tex:597`). -/
theorem boundedCond_adult_alpha4_10000_false :
    let c := cParam 6 (1 / 100) (10 ^ 4)
    ¬ ((4 : ℝ) < c ^ 2 / (2 * c - 1)) := by
  dsimp only; rw [cParam_def, tauParam_adult_eq]; norm_num

/-- At $d = 6, \sigma = 0.01, \alpha = 4$, the bounded condition $1 < c$ and
$4 < \frac{c^2}{2c - 1}$ holds for $n \in \{10^5, 10^6, 10^7\}$ (`main.tex:597`). -/
theorem boundedCond_adult_alpha4_large :
    (let c := cParam 6 (1 / 100) (10 ^ 5); 1 < c ∧ 4 < c ^ 2 / (2 * c - 1)) ∧
    (let c := cParam 6 (1 / 100) (10 ^ 6); 1 < c ∧ 4 < c ^ 2 / (2 * c - 1)) ∧
    (let c := cParam 6 (1 / 100) (10 ^ 7); 1 < c ∧ 4 < c ^ 2 / (2 * c - 1)) := by
  simp only [cParam_def, tauParam_adult_eq]
  repeat' first | refine ⟨?_, ?_⟩ | norm_num

end NumericalSanity

end Papers.arxiv_2303_17849
