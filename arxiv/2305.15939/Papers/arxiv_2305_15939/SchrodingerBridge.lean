module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ambre Chabert, "Weakly turbulent solution
   to Schr\"odinger equation on the two-dimensional torus with real potential decaying at
   infinity", arXiv:2305.15939 (v2), https://arxiv.org/abs/2305.15939 (DOI:
   https://doi.org/10.2140/apde.2025.18.2061). Original paper copyright (c) 2023-2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.PeriodicBox.Embedding
public import PaperLib.Analysis.Sobolev.PeriodicBox.Schrodinger
public import Papers.arxiv_2305_15939.PotentialSobolev

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Modal-to-Sobolev and Classical Physical-Space Schrödinger Bridge on $\mathbb{T}^2$

This module constructs the functional-analytic and classical PDE bridge from any smooth
weighted-$\ell^1$ Fourier-mode solution $b : \mathbb{Z}^2 \to \mathbb{R} \to \mathbb{C}$ of the
interaction-picture Fourier system $(\mathcal{FS})$ (`main.tex`,
Sec. 2.1, l. 167) to:

1. A $C^\infty$ Hilbert-space trajectory
   `modalToSobolev b hb_l1 s : ℝ → PeriodicBoxSobolev torusLen s` for every real Sobolev exponent
   `s : ℝ`, solving the abstract Schrödinger equation $i \partial_t u = -\Delta u + V u$ with exact
   conservation of the $L^2$ (`H^0`) norm.
2. A $C^\infty$ $2\pi$-periodic physical-space function
   `modalToPhys b hb_l1 : ℝ → (Fin 2 → ℝ) → ℂ` agreeing almost everywhere on $(0, 2\pi)^2$ with
   `toL2` of `modalToSobolev b hb_l1 0 t` and solving the classical pointwise Schrödinger PDE
   $i \partial_t u(t, x) = -\Delta_x u(t, x) + V(t, x) u(t, x)$ on all of
   $\mathbb{R} \times \mathbb{R}^2$, together with continuous descent of both `potentialPhys` and
   `modalToPhys` to the quotient 2-torus `Fin 2 → AddCircle (2 * Real.pi)` ($\mathbb{T}^2 :=
   \mathbb{R}^2 / (2\pi \mathbb{Z})^2$, `main.tex`, l. 87).

## Main declarations

* Cast-free box isometry & torus synthesis: `Papers.arxiv_2305_15939.torusSubZeroEquiv`,
  `Papers.arxiv_2305_15939.torusEval`, `Papers.arxiv_2305_15939.norm_torusEval_le`,
  `Papers.arxiv_2305_15939.continuous_torusEval`,
  `Papers.arxiv_2305_15939.torusEval_periodic`, `Papers.arxiv_2305_15939.torusEval_mul`,
  `Papers.arxiv_2305_15939.torusEval_potentialSobolev`,
  `Papers.arxiv_2305_15939.toL2_torusSubZeroEquiv_ae_eq_torusEval`.
* Modal-to-Sobolev lift & Hilbert-space Schrödinger equation:
  `Papers.arxiv_2305_15939.lpOneToSobolev`, `Papers.arxiv_2305_15939.modalToSobolev`,
  `Papers.arxiv_2305_15939.continuous_modalToSobolev`,
  `Papers.arxiv_2305_15939.hasDerivAt_modalToSobolev`,
  `Papers.arxiv_2305_15939.schrodinger_ode_modalToSobolev`,
  `Papers.arxiv_2305_15939.contDiff_modalToSobolev`,
  `Papers.arxiv_2305_15939.norm_modalToSobolev_zero_eq`.
* Spatial derivatives, smooth physical-space synthesis & classical PDE:
  `Papers.arxiv_2305_15939.partialSobolev`, `Papers.arxiv_2305_15939.modalToPhys`,
  `Papers.arxiv_2305_15939.modalToPhys_periodic`,
  `Papers.arxiv_2305_15939.toL2_modalToSobolev_ae_eq`,
  `Papers.arxiv_2305_15939.continuous_modalToPhys`,
  `Papers.arxiv_2305_15939.contDiff_modalToPhys`,
  `Papers.arxiv_2305_15939.classical_schrodinger_modalToPhys`,
  `Papers.arxiv_2305_15939.classical_schrodinger_neg_potential_ne`.
* Quotient 2-torus descent: `Papers.arxiv_2305_15939.torusQuotMk`,
  `Papers.arxiv_2305_15939.isOpenQuotientMap_torusQuotMk`,
  `Papers.arxiv_2305_15939.continuous_torusQuotMk`,
  `Papers.arxiv_2305_15939.surjective_torusQuotMk`,
  `Papers.arxiv_2305_15939.potentialTorus`,
  `Papers.arxiv_2305_15939.continuous_potentialTorus`,
  `Papers.arxiv_2305_15939.modalToTorus`,
  `Papers.arxiv_2305_15939.continuous_modalToTorus`.

## Source correspondence

* `main.tex`:
  * Sec. 1.1 quotient torus $\mathbb{T}^2 := \mathbb{R}^2 / (2\pi \mathbb{Z})^2$ (l. 87) and
    classical Schrödinger PDE (`\label{main}`, l. 89; `\label{result}`, l. 95).
  * Sec. 2.1 Fourier ansatz $u(t, x) = \sum_{n \in \mathbb{Z}^2} a_n(t) e^{i(n \cdot x - |n|^2 t)}$
    and reduction to $(\mathcal{FS})$ (ll. 155–175).

## Formalization Notes

* Uses the sign-corrected potential `potentialPhys` / `potentialSobolev` from `PotentialSobolev`
  (**Erratum 1**, `main.tex`, l. 162), under which $(\mathcal{FS})$ (l. 167) matches
  $i \partial_t u = -\Delta u + V u$ without sign flip;
  `Papers.arxiv_2305_15939.classical_schrodinger_neg_potential_ne` proves that replacing $V$ by
  $-V$ fails at every point where $V(t, x) \neq 0$ and $u(t, x) \neq 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15939

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace

/-! ### 1. Cast-Free Box Isometry and Pointwise Torus Synthesis -/

private lemma torusLen_sub_zero :
    (fun j : Fin 2 ↦ torusLen j - (0 : Fin 2 → ℝ) j) = torusLen := by ext j; simp

private lemma two_div_two_lt_of_one_lt {s : ℝ} (hs : 1 < s) : ((2 : ℕ) : ℝ) / 2 < s := by
  norm_num; exact hs

/-- Cast-free isometric linear equivalence between `PeriodicBox.PeriodicBoxSobolev torusLen s` and
`PeriodicBox.PeriodicBoxSobolev (fun j ↦ torusLen j - (0 : Fin 2 → ℝ) j) s`, preserving Fourier
coefficients definitionally. -/
def torusSubZeroEquiv (s : ℝ) :
    PeriodicBox.PeriodicBoxSobolev torusLen s ≃ₗᵢ[ℂ]
      PeriodicBox.PeriodicBoxSobolev (fun j ↦ torusLen j - (0 : Fin 2 → ℝ) j) s where
  toFun u := ⟨u.coeff, by simpa only [torusLen_sub_zero] using u.memℓp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v.coeff, by simpa only [torusLen_sub_zero] using v.memℓp⟩
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' u := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    let v : PeriodicBox.PeriodicBoxSobolev (fun j ↦ torusLen j - (0 : Fin 2 → ℝ) j) s :=
      ⟨u.coeff, by simpa only [torusLen_sub_zero] using u.memℓp⟩
    have hv := PeriodicBox.hasSum_norm_sq v
    change ‖v‖ ^ 2 = ‖u‖ ^ 2
    rw [show (fun k ↦ PeriodicBox.boxVol (fun j ↦ torusLen j - (0 : Fin 2 → ℝ) j) *
        (1 + PeriodicBox.freqSq (fun j ↦ torusLen j - (0 : Fin 2 → ℝ) j) k) ^ s *
        ‖v.coeff k‖ ^ 2) =
      fun k ↦ PeriodicBox.boxVol torusLen *
        (1 + PeriodicBox.freqSq torusLen k) ^ s * ‖u.coeff k‖ ^ 2 by
      ext k; simp only [torusLen_sub_zero]; rfl] at hv
    exact hv.unique (PeriodicBox.hasSum_norm_sq u)

/-- Definitional coefficient identity for `torusSubZeroEquiv`. -/
theorem torusSubZeroEquiv_def (s : ℝ) (u : PeriodicBox.PeriodicBoxSobolev torusLen s) :
    (torusSubZeroEquiv s u).coeff = u.coeff := by rfl

/-- Evaluation of Fourier coefficients under `torusSubZeroEquiv`. -/
@[grind =]
theorem torusSubZeroEquiv_coeff (s : ℝ) (u : PeriodicBox.PeriodicBoxSobolev torusLen s)
    (k : Fin 2 → ℤ) : (torusSubZeroEquiv s u).coeff k = u.coeff k := by rfl

/-- Evaluation of Fourier coefficients under `(torusSubZeroEquiv s).symm`. -/
@[grind =]
theorem torusSubZeroEquiv_symm_coeff (s : ℝ)
    (v : PeriodicBox.PeriodicBoxSobolev (fun j ↦ torusLen j - (0 : Fin 2 → ℝ) j) s)
    (k : Fin 2 → ℤ) : ((torusSubZeroEquiv s).symm v).coeff k = v.coeff k := by rfl

private def torusChar (k : Fin 2 → ℤ) (x : Fin 2 → ℝ) : ℂ :=
  Complex.exp (Complex.I * (((k 0 : ℝ) * x 0 + (k 1 : ℝ) * x 1 : ℝ) : ℂ))

private lemma norm_torusChar (k : Fin 2 → ℤ) (x : Fin 2 → ℝ) : ‖torusChar k x‖ = 1 := by
  dsimp only [torusChar]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private lemma boxChar_zero_torusLen (k : Fin 2 → ℤ) (x : Fin 2 → ℝ) :
    PeriodicBox.boxChar 0 torusLen k x = torusChar k x := by
  rw [PeriodicBox.boxChar_def, torusLen_sub_zero, torusChar]
  congr 2; rw [Fin.sum_univ_two, freq_torusLen, freq_torusLen]; simp

/-- Pointwise Fourier synthesis on `ℝ²` of `u : PeriodicBox.PeriodicBoxSobolev torusLen s`. -/
def torusEval {s : ℝ} (u : PeriodicBox.PeriodicBoxSobolev torusLen s) (x : Fin 2 → ℝ) : ℂ :=
  PeriodicBox.eval 0 torusLen (torusSubZeroEquiv s u) x

/-- Fourier-series expansion of `torusEval`. -/
theorem torusEval_def {s : ℝ} (u : PeriodicBox.PeriodicBoxSobolev torusLen s) (x : Fin 2 → ℝ) :
    torusEval u x =
      ∑' k : Fin 2 → ℤ,
        u.coeff k * Complex.exp (Complex.I * (((k 0 : ℝ) * x 0 + (k 1 : ℝ) * x 1 : ℝ) : ℂ)) := by
  rw [torusEval, PeriodicBox.eval_def]
  exact tsum_congr fun k ↦ by rw [torusSubZeroEquiv_coeff, boxChar_zero_torusLen]; rfl

@[simp, grind =]
theorem torusEval_inclusion {r s : ℝ} (h : r ≤ s)
    (u : PeriodicBox.PeriodicBoxSobolev torusLen s) (x : Fin 2 → ℝ) :
    torusEval (PeriodicBox.inclusion h u) x = torusEval u x := by
  simp [torusEval_def]

@[simp, grind =]
theorem torusEval_single {s : ℝ} (k : Fin 2 → ℤ) (c : ℂ) (x : Fin 2 → ℝ) :
    torusEval (PeriodicBox.single torusLen s k c) x =
      c * Complex.exp (Complex.I * (((k 0 : ℝ) * x 0 + (k 1 : ℝ) * x 1 : ℝ) : ℂ)) := by
  have hsingle : torusSubZeroEquiv s (PeriodicBox.single torusLen s k c) =
      PeriodicBox.single (fun j ↦ torusLen j - (0 : Fin 2 → ℝ) j) s k c := by
    ext m; rw [torusSubZeroEquiv_coeff, PeriodicBox.single_coeff, PeriodicBox.single_coeff]
  rw [torusEval, hsingle, PeriodicBox.eval_single, boxChar_zero_torusLen]; rfl

/-- Pointwise uniform bound `‖torusEval u x‖ ≤ embeddingConst torusLen s * ‖u‖` for `1 < s`. -/
theorem norm_torusEval_le {s : ℝ} (hs : 1 < s)
    (u : PeriodicBox.PeriodicBoxSobolev torusLen s) (x : Fin 2 → ℝ) :
    ‖torusEval u x‖ ≤ PeriodicBox.embeddingConst torusLen s * ‖u‖ := by
  have h := PeriodicBox.norm_eval_le 0 torusLen (two_div_two_lt_of_one_lt hs)
    (torusSubZeroEquiv s u) x
  have hemb : PeriodicBox.embeddingConst (fun j ↦ torusLen j - (0 : Fin 2 → ℝ) j) s =
      PeriodicBox.embeddingConst torusLen s := by rw [torusLen_sub_zero]
  rwa [hemb, LinearIsometryEquiv.norm_map] at h

/-- Continuity of `torusEval u` on `ℝ²` for `1 < s`. -/
theorem continuous_torusEval {s : ℝ} (hs : 1 < s)
    (u : PeriodicBox.PeriodicBoxSobolev torusLen s) :
    Continuous (torusEval u) :=
  PeriodicBox.continuous_eval 0 torusLen (two_div_two_lt_of_one_lt hs) (torusSubZeroEquiv s u)

/-- `2π`-periodicity of `torusEval u` in each spatial coordinate `j : Fin 2`. -/
theorem torusEval_periodic {s : ℝ} (u : PeriodicBox.PeriodicBoxSobolev torusLen s)
    (x : Fin 2 → ℝ) (j : Fin 2) :
    torusEval u (Function.update x j (x j + 2 * Real.pi)) = torusEval u x := by
  have hupd : Function.update x j (x j + 2 * Real.pi) =
      fun i : Fin 2 ↦ x i +
        ((Pi.single (M := fun _ : Fin 2 ↦ ℤ) j 1 i : ℤ) : ℝ) *
          (torusLen i - (0 : Fin 2 → ℝ) i) := by
    ext i; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [torusEval, torusEval, hupd]
  exact PeriodicBox.eval_periodic (fun i ↦ torusLen_pos i) (torusSubZeroEquiv s u) x
    (Pi.single (M := fun _ : Fin 2 ↦ ℤ) j 1)

/-- Multiplicativity of `torusEval` with respect to `PeriodicBox.mul` for `s > 1`. -/
theorem torusEval_mul {s : ℝ} (hs : (2 : ℝ) / 2 < s)
    (u v : PeriodicBox.PeriodicBoxSobolev torusLen s) (x : Fin 2 → ℝ) :
    torusEval (PeriodicBox.mul hs u v) x = torusEval u x * torusEval v x := by
  have hmul : torusSubZeroEquiv s (PeriodicBox.mul hs u v) =
      PeriodicBox.mul hs (torusSubZeroEquiv s u) (torusSubZeroEquiv s v) := by
    ext k; rw [torusSubZeroEquiv_coeff, PeriodicBox.mul_coeff, PeriodicBox.mul_coeff]; rfl
  rw [torusEval, hmul]
  exact PeriodicBox.eval_mul 0 torusLen hs (torusSubZeroEquiv s u) (torusSubZeroEquiv s v) x

private lemma torusEval_add {s : ℝ} (hs : 1 < s)
    (u v : PeriodicBox.PeriodicBoxSobolev torusLen s) (x : Fin 2 → ℝ) :
    torusEval (u + v) x = torusEval u x + torusEval v x := by
  rw [torusEval, map_add]
  exact PeriodicBox.eval_add 0 torusLen (two_div_two_lt_of_one_lt hs)
    (torusSubZeroEquiv s u) (torusSubZeroEquiv s v) x

private lemma torusEval_smul {s : ℝ} (c : ℂ)
    (u : PeriodicBox.PeriodicBoxSobolev torusLen s) (x : Fin 2 → ℝ) :
    torusEval (c • u) x = c * torusEval u x := by
  rw [torusEval, map_smul, PeriodicBox.eval_smul]; rfl

private lemma torusEval_neg {s : ℝ}
    (u : PeriodicBox.PeriodicBoxSobolev torusLen s) (x : Fin 2 → ℝ) :
    torusEval (-u) x = -torusEval u x := by
  rw [torusEval, map_neg, PeriodicBox.eval_neg]; rfl

private def torusEvalCLM {s : ℝ} (hs : 1 < s) (x : Fin 2 → ℝ) :
    PeriodicBox.PeriodicBoxSobolev torusLen s →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ torusEval u x
      map_add' := fun u v ↦ torusEval_add hs u v x
      map_smul' := fun c u ↦ torusEval_smul c u x }
    (PeriodicBox.embeddingConst torusLen s) (fun u ↦ norm_torusEval_le hs u x)

/-- Pointwise evaluation of `potentialSobolev s t` equals `(potentialPhys t x : ℂ)`. -/
theorem torusEval_potentialSobolev (s : ℝ) (t : ℝ) (x : Fin 2 → ℝ) :
    torusEval (potentialSobolev s t) x = (potentialPhys t x : ℂ) := by
  have hinc : torusEval (potentialSobolev s t) x = torusEval (potentialSobolev 2 t) x := by
    simp only [torusEval_def, potentialSobolev_coeff]
  rw [hinc, potentialSobolev_def, potentialModeSobolev_def]
  set k := activePotIdx t
  set c : ℂ := ((2 * potR k t * Real.sin ((normSqZ (resL k) : ℝ) * t) : ℝ) : ℂ)
  rw [torusEval_smul, torusEval_add one_lt_two, torusEval_single, torusEval_single,
    one_mul, one_mul]
  have hcos :
      Complex.exp (Complex.I * (((resL k 0 : ℝ) * x 0 + (resL k 1 : ℝ) * x 1 : ℝ) : ℂ)) +
      Complex.exp (Complex.I * ((((-resL k) 0 : ℝ) * x 0 + ((-resL k) 1 : ℝ) * x 1 : ℝ) : ℂ)) =
      2 * (Real.cos ((resL k 0 : ℝ) * x 0 + (resL k 1 : ℝ) * x 1) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    simp only [Pi.neg_apply, Int.cast_neg, neg_mul, ← neg_add, Complex.ofReal_neg, mul_neg]
    rw [mul_comm (((resL k 0 : ℝ) * x 0 + (resL k 1 : ℝ) * x 1 : ℝ) : ℂ) Complex.I]; ring
  rw [hcos, potentialPhys_def]
  simp only [c, k, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring

/-- Almost-everywhere agreement of `PeriodicBox.toL2` with `torusEval` on `(0, 2π)^2` for
`1 < s`. -/
theorem toL2_torusSubZeroEquiv_ae_eq_torusEval {s : ℝ} (hs : 1 < s)
    (u : PeriodicBox.PeriodicBoxSobolev torusLen s) :
    (PeriodicBox.toL2 0 torusLen torusLen_pos
      (torusSubZeroEquiv 0 (PeriodicBox.inclusion (by linarith : (0 : ℝ) ≤ s) u)) :
        (Fin 2 → ℝ) → ℂ) =ᵐ[volume.restrict (PeriodicBox.boxDomain 0 torusLen)]
      torusEval u := by
  have hs' := two_div_two_lt_of_one_lt hs
  have heq : torusSubZeroEquiv 0 (PeriodicBox.inclusion (by linarith : (0 : ℝ) ≤ s) u) =
      PeriodicBox.inclusion (PeriodicBox.nonneg_of_div_two_lt hs') (torusSubZeroEquiv s u) := by
    ext k
    rw [torusSubZeroEquiv_coeff, PeriodicBox.inclusion_coeff, PeriodicBox.inclusion_coeff,
      torusSubZeroEquiv_coeff]
  rw [heq]
  exact PeriodicBox.toL2_inclusion_ae_eq_eval 0 torusLen torusLen_pos hs' (torusSubZeroEquiv s u)

/-! ### 2. Modal-to-Sobolev Construction and Hilbert-Space Schrödinger Equation -/

private def lpOneToSobolevFun (r : ℝ) (x : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1) :
    PeriodicBox.PeriodicBoxSobolev torusLen r where
  coeff n := ((PeriodicBox.sobolevWeight torusLen r n)⁻¹ : ℂ) * x n
  memℓp := by
    have hx2 : Memℓp (x : (Fin 2 → ℤ) → ℂ) 2 :=
      (lp.memℓp x).of_exponent_ge (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    refine (hx2.const_smul (2 * Real.pi : ℝ)).mono' fun n ↦ ?_
    rw [Pi.smul_apply, norm_smul, norm_smul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (PeriodicBox.normWeight_nonneg _ _ _),
      Real.norm_of_nonneg (PeriodicBox.sobolevWeight_pos torusLen r n).le,
      Real.norm_of_nonneg Real.two_pi_pos.le, PeriodicBox.normWeight_def, boxVol_torusLen,
      Real.sqrt_sq Real.two_pi_pos.le]
    have hsw : PeriodicBox.sobolevWeight torusLen r n ≠ 0 :=
      (PeriodicBox.sobolevWeight_pos torusLen r n).ne'
    exact le_of_eq (by
      calc 2 * Real.pi * PeriodicBox.sobolevWeight torusLen r n *
            ((PeriodicBox.sobolevWeight torusLen r n)⁻¹ * ‖x n‖)
          = 2 * Real.pi * (PeriodicBox.sobolevWeight torusLen r n *
              (PeriodicBox.sobolevWeight torusLen r n)⁻¹) * ‖x n‖ := by ring
        _ = 2 * Real.pi * ‖x n‖ := by rw [mul_inv_cancel₀ hsw, mul_one])

private lemma norm_lpOneToSobolevFun_le (r : ℝ) (x : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1) :
    ‖lpOneToSobolevFun r x‖ ≤ 2 * Real.pi * ‖x‖ := by
  let u := lpOneToSobolevFun r x
  have hx_sum : HasSum (fun n ↦ ‖x n‖) ‖x‖ := by
    simpa using lp.hasSum_norm (p := 1) (by norm_num) x
  have hrhs : HasSum (fun n ↦ (2 * Real.pi) ^ 2 * ‖x‖ * ‖x n‖) ((2 * Real.pi * ‖x‖) ^ 2) := by
    have h1 := hx_sum.mul_left ((2 * Real.pi) ^ 2 * ‖x‖)
    rwa [show (2 * Real.pi) ^ 2 * ‖x‖ * ‖x‖ = (2 * Real.pi * ‖x‖) ^ 2 by ring] at h1
  have hsq : ‖u‖ ^ 2 ≤ (2 * Real.pi * ‖x‖) ^ 2 := by
    refine hasSum_le (fun n ↦ ?_) (PeriodicBox.hasSum_norm_sq u) hrhs
    have hxn : ‖x n‖ ≤ ‖x‖ := lp.norm_apply_le_norm one_ne_zero x n
    have hsw_pos := PeriodicBox.sobolevWeight_pos torusLen r n
    change PeriodicBox.boxVol torusLen * (1 + PeriodicBox.freqSq torusLen n) ^ r *
        ‖((PeriodicBox.sobolevWeight torusLen r n)⁻¹ : ℂ) * x n‖ ^ 2 ≤
      (2 * Real.pi) ^ 2 * ‖x‖ * ‖x n‖
    rw [boxVol_torusLen, ← PeriodicBox.sobolevWeight_sq, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hsw_pos.le]
    have h1 : PeriodicBox.sobolevWeight torusLen r n ^ 2 *
        ((PeriodicBox.sobolevWeight torusLen r n)⁻¹ * ‖x n‖) ^ 2 = ‖x n‖ * ‖x n‖ := by
      rw [mul_pow, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hsw_pos.ne'),
        one_mul, sq]
    calc (2 * Real.pi) ^ 2 * PeriodicBox.sobolevWeight torusLen r n ^ 2 *
          ((PeriodicBox.sobolevWeight torusLen r n)⁻¹ * ‖x n‖) ^ 2
        = (2 * Real.pi) ^ 2 * (PeriodicBox.sobolevWeight torusLen r n ^ 2 *
            ((PeriodicBox.sobolevWeight torusLen r n)⁻¹ * ‖x n‖) ^ 2) := by ring
      _ = (2 * Real.pi) ^ 2 * (‖x n‖ * ‖x n‖) := by rw [h1]
      _ ≤ (2 * Real.pi) ^ 2 * (‖x‖ * ‖x n‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hxn (norm_nonneg _)) (by positivity)
      _ = (2 * Real.pi) ^ 2 * ‖x‖ * ‖x n‖ := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- Continuous linear map `ℓ¹(ℤ², ℂ) →L[ℂ] PeriodicBoxSobolev torusLen r` dividing the `n`-th
mode by `sobolevWeight torusLen r n`. -/
def lpOneToSobolev (r : ℝ) :
    lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1 →L[ℂ] PeriodicBox.PeriodicBoxSobolev torusLen r :=
  LinearMap.mkContinuous
    { toFun := lpOneToSobolevFun r
      map_add' := fun x y ↦ by ext n; exact mul_add _ (x n) (y n)
      map_smul' := fun c x ↦ by ext n; exact mul_left_comm _ c (x n) }
    (2 * Real.pi) (norm_lpOneToSobolevFun_le r)

/-- Definitional expansion of `lpOneToSobolev`. -/
theorem lpOneToSobolev_def (r : ℝ) (x : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1) :
    (lpOneToSobolev r x).coeff =
      fun n ↦ ((PeriodicBox.sobolevWeight torusLen r n)⁻¹ : ℂ) * x n := by rfl

@[simp, grind =]
theorem lpOneToSobolev_coeff (r : ℝ) (x : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1) (n : Fin 2 → ℤ) :
    (lpOneToSobolev r x).coeff n =
      ((PeriodicBox.sobolevWeight torusLen r n)⁻¹ : ℂ) * x n := by rfl

/-- Pointwise norm bound `‖lpOneToSobolev r x‖ ≤ 2 * π * ‖x‖`. -/
theorem norm_lpOneToSobolev_le (r : ℝ) (x : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1) :
    ‖lpOneToSobolev r x‖ ≤ 2 * Real.pi * ‖x‖ :=
  norm_lpOneToSobolevFun_le r x

/-- Hilbert-space curve `modalToSobolev b hb_l1 s : ℝ → PeriodicBoxSobolev torusLen s` associated
to an interaction-picture mode family `b` via $u_n(t) = e^{-i |n|^2 t} b_n(t)$. -/
def modalToSobolev (b : (Fin 2 → ℤ) → ℝ → ℂ)
    (hb_l1 : ∀ r : ℝ, 0 ≤ r → ∃ F : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1, Continuous F ∧
      ∀ (t : ℝ) (n : Fin 2 → ℤ),
        (F t : (Fin 2 → ℤ) → ℂ) n = (PeriodicBox.sobolevWeight torusLen r n : ℂ) * b n t)
    (s : ℝ) (t : ℝ) : PeriodicBox.PeriodicBoxSobolev torusLen s :=
  PeriodicBox.inclusion (le_max_left s 0)
    (PeriodicBox.schrodinger torusLen (max s 0) t
      (lpOneToSobolev (max s 0) (Classical.choose (hb_l1 (max s 0) (le_max_right s 0)) t)))

/-- Definitional expansion of `modalToSobolev`. -/
theorem modalToSobolev_def (b : (Fin 2 → ℤ) → ℝ → ℂ)
    (hb_l1 : ∀ r : ℝ, 0 ≤ r → ∃ F : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1, Continuous F ∧
      ∀ (t : ℝ) (n : Fin 2 → ℤ),
        (F t : (Fin 2 → ℤ) → ℂ) n = (PeriodicBox.sobolevWeight torusLen r n : ℂ) * b n t)
    (s : ℝ) (t : ℝ) :
    modalToSobolev b hb_l1 s t =
      PeriodicBox.inclusion (le_max_left s 0)
        (PeriodicBox.schrodinger torusLen (max s 0) t
          (lpOneToSobolev (max s 0)
            (Classical.choose (hb_l1 (max s 0) (le_max_right s 0)) t))) := by rfl

section ModalSobolev

variable {b : (Fin 2 → ℤ) → ℝ → ℂ}
  (hb_l1 : ∀ r : ℝ, 0 ≤ r → ∃ F : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1, Continuous F ∧
    ∀ (t : ℝ) (n : Fin 2 → ℤ),
      (F t : (Fin 2 → ℤ) → ℂ) n = (PeriodicBox.sobolevWeight torusLen r n : ℂ) * b n t)

/-- Fourier coefficient of `modalToSobolev`: `(modalToSobolev b hb_l1 s t).coeff n` equals
`schrodingerPhase torusLen t n * b n t`, independent of the `Classical.choose` witness. -/
@[simp, grind =]
theorem modalToSobolev_coeff (s : ℝ) (t : ℝ) (n : Fin 2 → ℤ) :
    (modalToSobolev b hb_l1 s t).coeff n =
      PeriodicBox.schrodingerPhase torusLen t n * b n t := by
  rw [modalToSobolev_def, PeriodicBox.inclusion_coeff, PeriodicBox.schrodinger_coeff,
    lpOneToSobolev_coeff, (Classical.choose_spec (hb_l1 (max s 0) (le_max_right s 0))).2 t n]
  have hsw : (PeriodicBox.sobolevWeight torusLen (max s 0) n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (PeriodicBox.sobolevWeight_pos torusLen (max s 0) n).ne'
  rw [← mul_assoc ((PeriodicBox.sobolevWeight torusLen (max s 0) n : ℂ)⁻¹), inv_mul_cancel₀ hsw,
    one_mul]

/-- Explicit exponential form of `(modalToSobolev b hb_l1 s t).coeff n`. -/
theorem modalToSobolev_coeff_eq_exp (s : ℝ) (t : ℝ) (n : Fin 2 → ℤ) :
    (modalToSobolev b hb_l1 s t).coeff n =
      Complex.exp (-Complex.I * ((t * (normSqZ n : ℝ) : ℝ) : ℂ)) * b n t := by
  rw [modalToSobolev_coeff, PeriodicBox.schrodingerPhase_def, freqSq_torusLen]

/-- Compatibility of `modalToSobolev` with Sobolev inclusions `inclusion h`. -/
@[simp, grind =]
theorem inclusion_modalToSobolev {r s : ℝ} (h : r ≤ s) (t : ℝ) :
    PeriodicBox.inclusion h (modalToSobolev b hb_l1 s t) = modalToSobolev b hb_l1 r t := by
  ext n; simp

/-- Continuity of `modalToSobolev b hb_l1 s : ℝ → PeriodicBoxSobolev torusLen s` for every
`s : ℝ`. -/
theorem continuous_modalToSobolev (s : ℝ) :
    Continuous (modalToSobolev b hb_l1 s) :=
  (PeriodicBox.inclusion (le_max_left s 0)).continuous.comp <|
    PeriodicBox.continuous_schrodinger_uncurry.comp <|
      continuous_id.prodMk <|
        (lpOneToSobolev (max s 0)).continuous.comp
          (Classical.choose_spec (hb_l1 (max s 0) (le_max_right s 0))).1

private def mulCLM {s : ℝ} (hs : ((2 : ℕ) : ℝ) / 2 < s) :
    PeriodicBox.PeriodicBoxSobolev torusLen s →L[ℝ]
      PeriodicBox.PeriodicBoxSobolev torusLen s →L[ℝ]
      PeriodicBox.PeriodicBoxSobolev torusLen s :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (PeriodicBox.mul hs) (PeriodicBox.add_mul hs)
      (fun c u v ↦ by
        rw [← Complex.coe_smul, ← Complex.coe_smul]; exact PeriodicBox.smul_mul hs (c : ℂ) u v)
      (PeriodicBox.mul_add hs)
      (fun c u v ↦ by
        rw [← Complex.coe_smul, ← Complex.coe_smul]; exact PeriodicBox.mul_smul hs (c : ℂ) u v))
    (PeriodicBox.algConst torusLen s) (PeriodicBox.norm_mul_le hs)

private lemma mulCLM_apply {s : ℝ} (hs : ((2 : ℕ) : ℝ) / 2 < s)
    (u v : PeriodicBox.PeriodicBoxSobolev torusLen s) :
    mulCLM hs u v = PeriodicBox.mul hs u v := rfl

private lemma potR_eq_zero_of_nonpos (k : ℕ) {t : ℝ} (ht : t ≤ 0) : potR k t = 0 := by
  cases k with
  | zero => exact potR_zero_of_notMem (Or.inl ht)
  | succ j =>
      exact potR_succ_of_notMem j
        (Or.inl (by linarith [stageTime_nonneg j, stageTime_lt_midTime1 j]))

private lemma potV_eq_zero_of_nonpos (m : Fin 2 → ℤ) {t : ℝ} (ht : t ≤ 0) : potV m t = 0 := by
  rw [potV_def]; split_ifs with h
  · exact potR_eq_zero_of_nonpos _ ht
  · rfl

private lemma potentialSobolev_eq_zero_of_nonpos (s : ℝ) {t : ℝ} (ht : t ≤ 0) :
    potentialSobolev s t = 0 := by
  ext n
  rw [potentialSobolev_coeff, potV_eq_zero_of_nonpos n ht, mul_zero, zero_mul,
    Complex.ofReal_zero, PeriodicBox.zero_coeff]

private lemma neg_two_mul_I_mul_sin (θ : ℝ) :
    (-2 : ℂ) * Complex.I * (Real.sin θ : ℂ) =
      Complex.exp (-Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [Complex.ofReal_sin, Complex.sin]
  have h1 : -(θ : ℂ) * Complex.I = -Complex.I * (θ : ℂ) := by ring
  have h2 : (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := mul_comm _ _
  rw [h1, h2]
  calc (-2 : ℂ) * Complex.I *
        ((Complex.exp (-Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ : ℂ))) *
          Complex.I / 2)
      = -(Complex.I * Complex.I) *
          (Complex.exp (-Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ : ℂ))) := by ring
    _ = Complex.exp (-Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ : ℂ)) := by
        rw [Complex.I_mul_I, neg_neg, one_mul]

private lemma potential_mul_coeff_eq_sum {s : ℝ} (hs : ((2 : ℕ) : ℝ) / 2 < s)
    (u : PeriodicBox.PeriodicBoxSobolev torusLen s) (t : ℝ) (n : Fin 2 → ℤ) :
    ((-Complex.I) • PeriodicBox.mul hs (potentialSobolev s t) u).coeff n =
      ∑ m ∈ ({n - resL (activePotIdx t), n + resL (activePotIdx t)} : Finset (Fin 2 → ℤ)),
        (-Complex.I) * (u.coeff m * (potentialSobolev s t).coeff (n - m)) := by
  rw [PeriodicBox.smul_coeff, PeriodicBox.mul_comm hs, PeriodicBox.mul_coeff, ← tsum_mul_left]
  refine tsum_eq_sum fun m hm ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  have h1 : n - m ≠ resL (activePotIdx t) :=
    fun h ↦ hm.1 (by rw [show m = n - (n - m) by abel, h])
  have h2 : n - m ≠ -resL (activePotIdx t) :=
    fun h ↦ hm.2 (by rw [show m = n - (n - m) by abel, h, sub_neg_eq_add])
  have h0 : (potentialSobolev s t).coeff (n - m) = 0 := by
    rw [potentialSobolev_def, potentialModeSobolev_def, PeriodicBox.smul_coeff,
      PeriodicBox.add_coeff, PeriodicBox.single_coeff, PeriodicBox.single_coeff,
      ite_eq_right h1, ite_eq_right h2, add_zero, mul_zero]
  rw [h0, mul_zero, mul_zero]

section ModalODE

variable (hb_ode : ∀ (n : Fin 2 → ℤ) (t : ℝ),
  HasDerivAt (b n)
    (∑ m ∈ ({n - resL (activePotIdx t), n + resL (activePotIdx t)} : Finset (Fin 2 → ℤ)),
      b m t * (potV (n - m) t : ℂ) *
        (Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (t : ℂ)) -
          Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (t : ℂ)))) t)
include hb_ode

private lemma hasDerivAt_modalToSobolev_coeff
    {s : ℝ} (hs : ((2 : ℕ) : ℝ) / 2 < s) (t : ℝ) (n : Fin 2 → ℤ) :
    HasDerivAt (fun τ ↦ (modalToSobolev b hb_l1 s τ).coeff n)
      ((-Complex.I * (PeriodicBox.freqSq torusLen n : ℂ)) *
          (modalToSobolev b hb_l1 s t).coeff n +
        ((-Complex.I) • PeriodicBox.mul hs (potentialSobolev s t)
          (modalToSobolev b hb_l1 s t)).coeff n) t := by
  set c : ℂ := -Complex.I * (PeriodicBox.freqSq torusLen n : ℂ)
  have hph : HasDerivAt (fun τ : ℝ ↦ PeriodicBox.schrodingerPhase torusLen τ n)
      (c * PeriodicBox.schrodingerPhase torusLen t n) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ c * (τ : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul c
    have heq : (fun τ : ℝ ↦ PeriodicBox.schrodingerPhase torusLen τ n) =
        fun τ : ℝ ↦ Complex.exp (c * (τ : ℂ)) := by
      ext τ; rw [PeriodicBox.schrodingerPhase_def]; congr 1; simp only [c, Complex.ofReal_mul]; ring
    have hexp_t : Complex.exp (c * (t : ℂ)) * c =
        c * PeriodicBox.schrodingerPhase torusLen t n := by rw [congrFun heq t, mul_comm]
    rw [heq]; exact hlin.cexp.congr_deriv hexp_t
  have hprod := (hph.mul (hb_ode n t)).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ modalToSobolev_coeff hb_l1 s τ n)
  refine hprod.congr_deriv ?_
  rw [modalToSobolev_coeff hb_l1 s t n, mul_assoc c, potential_mul_coeff_eq_sum hs, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [modalToSobolev_coeff hb_l1 s t m, potentialSobolev_coeff, PeriodicBox.schrodingerPhase_def,
    PeriodicBox.schrodingerPhase_def, freqSq_torusLen, freqSq_torusLen]
  have hsub_sq : normSqZ (m - n) = normSqZ (n - m) := by rw [← normSqZ_neg (m - n), neg_sub]
  have hexp_p : Complex.exp (-Complex.I * ((t * (normSqZ n : ℝ) : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (t : ℂ)) =
      Complex.exp (-Complex.I * ((t * (normSqZ m : ℝ) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (((normSqZ (n - m) : ℝ) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, omegaPlus_def, hsub_sq]; congr 1; push_cast; ring
  have hexp_m : Complex.exp (-Complex.I * ((t * (normSqZ n : ℝ) : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (t : ℂ)) =
      Complex.exp (-Complex.I * ((t * (normSqZ m : ℝ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((normSqZ (n - m) : ℝ) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, omegaMinus_def, hsub_sq]; congr 1; push_cast; ring
  calc Complex.exp (-Complex.I * ((t * (normSqZ n : ℝ) : ℝ) : ℂ)) *
        (b m t * (potV (n - m) t : ℂ) *
          (Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (t : ℂ)) -
            Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (t : ℂ))))
      = b m t * (potV (n - m) t : ℂ) *
          (Complex.exp (-Complex.I * ((t * (normSqZ n : ℝ) : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (t : ℂ)) -
            Complex.exp (-Complex.I * ((t * (normSqZ n : ℝ) : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (t : ℂ))) := by ring
    _ = b m t * (potV (n - m) t : ℂ) *
          (Complex.exp (-Complex.I * ((t * (normSqZ m : ℝ) : ℝ) : ℂ)) *
            ((-2 : ℂ) * Complex.I * (Real.sin ((normSqZ (n - m) : ℝ) * t) : ℂ))) := by
        rw [hexp_p, hexp_m, neg_two_mul_I_mul_sin]; ring
    _ = _ := by simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring

private lemma modalToSobolev_eq_schrodinger_integral
    {s : ℝ} (hs : ((2 : ℕ) : ℝ) / 2 < s) (t : ℝ) :
    modalToSobolev b hb_l1 s t =
      PeriodicBox.schrodinger torusLen s t
        (modalToSobolev b hb_l1 s 0 +
          ∫ τ in (0 : ℝ)..t, PeriodicBox.schrodinger torusLen s (-τ)
            ((-Complex.I) • PeriodicBox.mul hs (potentialSobolev s τ)
              (modalToSobolev b hb_l1 s τ))) := by
  let u := modalToSobolev b hb_l1 s
  let g : ℝ → PeriodicBox.PeriodicBoxSobolev torusLen s :=
    fun τ ↦ (-Complex.I) • PeriodicBox.mul hs (potentialSobolev s τ) (u τ)
  have hg_cont : Continuous g :=
    (((mulCLM hs).continuous.comp (contDiff_potentialSobolev s (n := 0)).continuous).clm_apply
      (continuous_modalToSobolev hb_l1 s)).const_smul (-Complex.I)
  by_cases ht : 0 ≤ t
  · have hduh := (PeriodicBox.duhamel_iff_modal_ode ht
      (u := u) (g := g) (u₀ := u 0) hg_cont.continuousOn).2
      (fun k ↦ ⟨rfl, fun τ _ ↦
        (hasDerivAt_modalToSobolev_coeff hb_l1 hb_ode hs τ k).hasDerivWithinAt⟩)
      t ⟨ht, le_rfl⟩
    change u t = _
    rw [hduh, PeriodicBox.duhamel_eq_schrodinger_integral hg_cont.continuousOn, ← map_add]
  · have ht_le : t ≤ 0 := le_of_not_ge ht
    have hint0 : ∫ τ in (0 : ℝ)..t, PeriodicBox.schrodinger torusLen s (-τ) (g τ) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun τ hτ ↦ ?_,
        intervalIntegral.integral_zero]
      rw [Set.uIcc_of_ge ht_le] at hτ
      simp [g, potentialSobolev_eq_zero_of_nonpos s hτ.2]
    rw [hint0, add_zero]; ext n
    rw [PeriodicBox.schrodinger_coeff, modalToSobolev_coeff hb_l1 s t n,
      modalToSobolev_coeff hb_l1 s 0 n, PeriodicBox.schrodingerPhase_zero, one_mul]
    have hb_const : b n 0 - b n t = ∫ _τ in t..0, (0 : ℂ) := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ ↦ ?_)
        intervalIntegrable_const).symm
      rw [Set.uIcc_of_le ht_le] at hτ
      refine (hb_ode n τ).congr_deriv (Finset.sum_eq_zero fun m _ ↦ ?_)
      rw [potV_eq_zero_of_nonpos (n - m) hτ.2, Complex.ofReal_zero, mul_zero, zero_mul]
    rw [intervalIntegral.integral_const, smul_zero, sub_eq_zero] at hb_const; rw [hb_const]

/-- Time derivative of `modalToSobolev b hb_l1 s` in `PeriodicBoxSobolev torusLen s` for `s > 1`
under the interaction-picture ODE `hb_ode`: `∂_t u(t) = -i (-Δ u(t) + V(t) u(t))`. -/
theorem hasDerivAt_modalToSobolev {s : ℝ} (hs : (2 : ℝ) / 2 < s) (t : ℝ) :
    HasDerivAt (modalToSobolev b hb_l1 s)
      (-Complex.I • (PeriodicBox.negLaplacian torusLen s (modalToSobolev b hb_l1 (s + 2) t) +
        PeriodicBox.mul hs (potentialSobolev s t) (modalToSobolev b hb_l1 s t))) t := by
  have hs2 : ((2 : ℕ) : ℝ) / 2 < s + 2 := by linarith
  have hle : s ≤ s + 2 := by linarith
  let u₂ := modalToSobolev b hb_l1 (s + 2)
  let g₂ : ℝ → PeriodicBox.PeriodicBoxSobolev torusLen (s + 2) :=
    fun τ ↦ (-Complex.I) • PeriodicBox.mul hs2 (potentialSobolev (s + 2) τ) (u₂ τ)
  let φ : ℝ → PeriodicBox.PeriodicBoxSobolev torusLen (s + 2) :=
    fun τ ↦ PeriodicBox.schrodinger torusLen (s + 2) (-τ) (g₂ τ)
  let I : ℝ → PeriodicBox.PeriodicBoxSobolev torusLen (s + 2) :=
    fun τ ↦ u₂ 0 + ∫ σ in (0 : ℝ)..τ, φ σ
  have hg₂_cont : Continuous g₂ :=
    (((mulCLM hs2).continuous.comp
      (contDiff_potentialSobolev (s + 2) (n := 0)).continuous).clm_apply
      (continuous_modalToSobolev hb_l1 (s + 2))).const_smul (-Complex.I)
  have hφ_cont : Continuous φ :=
    PeriodicBox.continuous_schrodinger_uncurry.comp (continuous_id.neg.prodMk hg₂_cont)
  have hI_der : HasDerivAt I (φ t) t :=
    (intervalIntegral.integral_hasDerivAt_right
      (hφ_cont.intervalIntegrable 0 t) (hφ_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hφ_cont.continuousAt).const_add (u₂ 0)
  have hterm1 : Tendsto
      (fun τ : ℝ ↦ PeriodicBox.schrodinger torusLen s τ
        (PeriodicBox.inclusion hle ((τ - t)⁻¹ • (I τ - I t))))
      (𝓝[≠] t)
      (𝓝 ((-Complex.I) • PeriodicBox.mul hs (potentialSobolev s t)
        (modalToSobolev b hb_l1 s t))) := by
    have hslope : Tendsto (fun τ : ℝ ↦ (τ - t)⁻¹ • (I τ - I t)) (𝓝[≠] t) (𝓝 (φ t)) :=
      (hasDerivAt_iff_tendsto_slope.1 hI_der).congr fun τ ↦ slope_def_module I t τ
    have hcomp := (PeriodicBox.continuous_schrodinger_uncurry (L := torusLen) (s := s)).tendsto
      (t, PeriodicBox.inclusion hle (φ t)) |>.comp
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.prodMk_nhds
        ((PeriodicBox.inclusion hle).continuous.tendsto (φ t) |>.comp hslope))
    have hval : PeriodicBox.schrodinger torusLen s t (PeriodicBox.inclusion hle (φ t)) =
        (-Complex.I) • PeriodicBox.mul hs (potentialSobolev s t) (modalToSobolev b hb_l1 s t) := by
      rw [← PeriodicBox.schrodinger_comm_inclusion hle, PeriodicBox.schrodinger_comp_neg]
      ext k; simp [g₂, u₂, potentialSobolev_coeff]
    rwa [hval] at hcomp
  have hterm2 : Tendsto
      (fun τ : ℝ ↦ (τ - t)⁻¹ •
        (PeriodicBox.inclusion hle (PeriodicBox.schrodinger torusLen (s + 2) τ (I t)) -
          PeriodicBox.inclusion hle (PeriodicBox.schrodinger torusLen (s + 2) t (I t))))
      (𝓝[≠] t)
      (𝓝 (-Complex.I •
        PeriodicBox.negLaplacian torusLen s (modalToSobolev b hb_l1 (s + 2) t))) := by
    have hd := PeriodicBox.hasDerivAt_inclusion_schrodinger (s := s) t (I t)
    rw [← modalToSobolev_eq_schrodinger_integral hb_l1 hb_ode hs2 t] at hd
    exact (hasDerivAt_iff_tendsto_slope.1 hd).congr fun τ ↦ slope_def_module _ t τ
  rw [hasDerivAt_iff_tendsto_slope, smul_add]
  refine (hterm2.add hterm1).congr fun τ ↦ ?_
  rw [slope_def_module]
  have hτ : modalToSobolev b hb_l1 s τ =
      PeriodicBox.inclusion hle (PeriodicBox.schrodinger torusLen (s + 2) τ (I τ)) := by
    rw [← inclusion_modalToSobolev hb_l1 hle τ,
      modalToSobolev_eq_schrodinger_integral hb_l1 hb_ode hs2 τ]
  have ht0 : modalToSobolev b hb_l1 s t =
      PeriodicBox.inclusion hle (PeriodicBox.schrodinger torusLen (s + 2) t (I t)) := by
    rw [← inclusion_modalToSobolev hb_l1 hle t,
      modalToSobolev_eq_schrodinger_integral hb_l1 hb_ode hs2 t]
  rw [hτ, ht0, ← PeriodicBox.schrodinger_comm_inclusion hle τ,
    ← Complex.coe_smul ((τ - t)⁻¹) (I τ - I t), map_smul, map_smul,
    Complex.coe_smul, ← smul_add]
  congr 1
  rw [map_sub (PeriodicBox.schrodinger torusLen (s + 2) τ), map_sub (PeriodicBox.inclusion hle)]
  abel

/-- Abstract Hilbert-space Schrödinger equation `i ∂_t u(t) = -Δ u(t) + V(t) u(t)` in
`PeriodicBoxSobolev torusLen s` for `s > 1` under the interaction-picture ODE `hb_ode`. -/
theorem schrodinger_ode_modalToSobolev {s : ℝ} (hs : (2 : ℝ) / 2 < s) (t : ℝ) :
    Complex.I • deriv (modalToSobolev b hb_l1 s) t =
      PeriodicBox.negLaplacian torusLen s (modalToSobolev b hb_l1 (s + 2) t) +
        PeriodicBox.mul hs (potentialSobolev s t) (modalToSobolev b hb_l1 s t) := by
  rw [(hasDerivAt_modalToSobolev hb_l1 hb_ode hs t).deriv, smul_smul, mul_neg, Complex.I_mul_I,
    neg_neg, one_smul]

/-- Smoothness (`ContDiff ℝ n`) of `modalToSobolev b hb_l1 s` for every `s : ℝ` and `n : ℕ∞` under
the interaction-picture ODE `hb_ode`. -/
theorem contDiff_modalToSobolev (s : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (modalToSobolev b hb_l1 s) := by
  have hind : ∀ (k : ℕ) {r : ℝ}, ((2 : ℕ) : ℝ) / 2 < r →
      ContDiff ℝ k (modalToSobolev b hb_l1 r) := by
    intro k; induction k with
    | zero => intro r _; exact contDiff_zero.2 (continuous_modalToSobolev hb_l1 r)
    | succ k ih =>
        intro r hr
        rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 from rfl,
          contDiff_succ_iff_deriv]
        refine ⟨fun t ↦ (hasDerivAt_modalToSobolev hb_l1 hb_ode hr t).differentiableAt,
          by simp, ?_⟩
        have hder : deriv (modalToSobolev b hb_l1 r) = fun t ↦
            ((-Complex.I) • ContinuousLinearMap.id ℂ (PeriodicBox.PeriodicBoxSobolev torusLen r))
              (PeriodicBox.negLaplacian torusLen r (modalToSobolev b hb_l1 (r + 2) t) +
                mulCLM hr (potentialSobolev r t) (modalToSobolev b hb_l1 r t)) := by
          funext t; simp only [smul_apply, ContinuousLinearMap.id_apply, mulCLM_apply]
          exact (hasDerivAt_modalToSobolev hb_l1 hb_ode hr t).deriv
        rw [hder]
        have hlap : ContDiff ℝ k
            (fun t ↦ PeriodicBox.negLaplacian torusLen r (modalToSobolev b hb_l1 (r + 2) t)) :=
          ((PeriodicBox.negLaplacian torusLen r).restrictScalars ℝ).contDiff.comp
            (ih (by linarith : ((2 : ℕ) : ℝ) / 2 < r + 2))
        have hmul : ContDiff ℝ k
            (fun t ↦ mulCLM hr (potentialSobolev r t) (modalToSobolev b hb_l1 r t)) :=
          ((mulCLM hr).contDiff.comp (contDiff_potentialSobolev r)).clm_apply (ih hr)
        exact (((-Complex.I) • ContinuousLinearMap.id ℂ
          (PeriodicBox.PeriodicBoxSobolev torusLen r)).restrictScalars ℝ).contDiff.comp
          (hlap.add hmul)
  let r := max s 2
  have hr : ((2 : ℕ) : ℝ) / 2 < r := by linarith [le_max_right s 2]
  have htop_r : ContDiff ℝ ∞ (modalToSobolev b hb_l1 r) := contDiff_infty.2 fun k ↦ hind k hr
  have heq : modalToSobolev b hb_l1 s =
      ((PeriodicBox.inclusion (le_max_left s 2)).restrictScalars ℝ) ∘ modalToSobolev b hb_l1 r :=
    funext fun t ↦ (inclusion_modalToSobolev hb_l1 (le_max_left s 2) t).symm
  rw [heq]
  exact (((PeriodicBox.inclusion (le_max_left s 2)).restrictScalars ℝ).contDiff.comp htop_r).of_le
    (by exact_mod_cast (le_top : n ≤ ⊤))

/-- Exact conservation of the $L^2$ (`H^0`) norm along `modalToSobolev b hb_l1 0` under `hb_ode`. -/
theorem norm_modalToSobolev_zero_eq (t₁ t₂ : ℝ) :
    ‖modalToSobolev b hb_l1 0 t₁‖ = ‖modalToSobolev b hb_l1 0 t₂‖ := by
  let u₀ := modalToSobolev b hb_l1 0
  let u₀₂ := modalToSobolev b hb_l1 (0 + 2)
  let u₂ := modalToSobolev b hb_l1 2
  have h02 : (0 : ℝ) ≤ 2 := by norm_num
  have hs2 : (2 : ℝ) / 2 < 2 := by norm_num
  have hu₀_der : ∀ t : ℝ, HasDerivAt u₀
      ((-Complex.I) • (PeriodicBox.negLaplacian torusLen 0 (u₀₂ t) +
        PeriodicBox.inclusion h02 (PeriodicBox.mul hs2 (potentialSobolev 2 t) (u₂ t)))) t := by
    intro t
    have hd := (((PeriodicBox.inclusion (L := torusLen) h02).restrictScalars ℝ).hasFDerivAt
      |>.comp_hasDerivAt t (hasDerivAt_modalToSobolev hb_l1 hb_ode hs2 t)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ (inclusion_modalToSobolev hb_l1 h02 τ).symm)
    refine hd.congr_deriv ?_
    change PeriodicBox.inclusion h02 (-Complex.I •
      (PeriodicBox.negLaplacian torusLen 2 (modalToSobolev b hb_l1 (2 + 2) t) +
        PeriodicBox.mul hs2 (potentialSobolev 2 t) (u₂ t))) = _
    rw [map_smul, map_add]; congr 2; ext k; simp [u₀₂]
  have hsq_der : ∀ t : ℝ, HasDerivAt (fun τ ↦ ‖u₀ τ‖ ^ 2) 0 t := by
    intro t
    set w₁ := PeriodicBox.negLaplacian torusLen 0 (u₀₂ t)
    set w₂ := PeriodicBox.inclusion h02 (PeriodicBox.mul hs2 (potentialSobolev 2 t) (u₂ t))
    have hinn := (hu₀_der t).inner ℂ (hu₀_der t)
    have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hinn).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by
        change ‖u₀ τ‖ ^ 2 = (⟪u₀ τ, u₀ τ⟫_ℂ).re
        exact (inner_self_eq_norm_sq (𝕜 := ℂ) (u₀ τ)).symm)
    refine hre.congr_deriv ?_
    change (⟪u₀ t, (-Complex.I) • (w₁ + w₂)⟫_ℂ + ⟪(-Complex.I) • (w₁ + w₂), u₀ t⟫_ℂ).re = 0
    have hconj : ⟪(-Complex.I) • (w₁ + w₂), u₀ t⟫_ℂ =
        starRingEnd ℂ ⟪u₀ t, (-Complex.I) • (w₁ + w₂)⟫_ℂ := (inner_conj_symm _ _).symm
    rw [hconj, Complex.add_re, Complex.conj_re, inner_smul_right, inner_add_right]
    have him1 : (⟪u₀ t, w₁⟫_ℂ).im = 0 := by
      have him_sum := (PeriodicBox.hasSum_inner (u₀ t) w₁).mapL Complex.imCLM
      have hzero_term : (fun k ↦ Complex.imCLM
          (((PeriodicBox.boxVol torusLen * (1 + PeriodicBox.freqSq torusLen k) ^ (0 : ℝ) : ℝ) : ℂ) *
            starRingEnd ℂ ((u₀ t).coeff k) * w₁.coeff k)) = fun _ ↦ (0 : ℝ) := by
        ext k
        rw [Complex.imCLM_apply]
        have hk : w₁.coeff k = (PeriodicBox.freqSq torusLen k : ℂ) * (u₀ t).coeff k := by
          simp [w₁, u₀, u₀₂]
        rw [hk, show ((PeriodicBox.boxVol torusLen *
            (1 + PeriodicBox.freqSq torusLen k) ^ (0 : ℝ) : ℝ) : ℂ) *
            starRingEnd ℂ ((u₀ t).coeff k) *
            ((PeriodicBox.freqSq torusLen k : ℂ) * (u₀ t).coeff k) =
          ((PeriodicBox.boxVol torusLen * (1 + PeriodicBox.freqSq torusLen k) ^ (0 : ℝ) *
            PeriodicBox.freqSq torusLen k : ℝ) : ℂ) *
            (starRingEnd ℂ ((u₀ t).coeff k) * (u₀ t).coeff k) by push_cast; ring,
          Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]
      rw [hzero_term] at him_sum
      exact him_sum.unique hasSum_zero
    have him2 : (⟪u₀ t, w₂⟫_ℂ).im = 0 := by
      let μ := volume.restrict (PeriodicBox.boxDomain 0 torusLen)
      have hL2 : ⟪u₀ t, w₂⟫_ℂ =
          ⟪PeriodicBox.toL2 0 torusLen torusLen_pos (torusSubZeroEquiv 0 (u₀ t)),
            PeriodicBox.toL2 0 torusLen torusLen_pos (torusSubZeroEquiv 0 w₂)⟫_ℂ := by
        rw [PeriodicBox.inner_toL2, LinearIsometryEquiv.inner_map_map]
      rw [hL2, MeasureTheory.L2.inner_def]
      have hae1 : (PeriodicBox.toL2 0 torusLen torusLen_pos (torusSubZeroEquiv 0 (u₀ t)) :
          (Fin 2 → ℝ) → ℂ) =ᵐ[μ] torusEval (u₂ t) := by
        dsimp only [u₀, u₂]; rw [← inclusion_modalToSobolev hb_l1 h02 t]
        exact toL2_torusSubZeroEquiv_ae_eq_torusEval one_lt_two _
      have hae2 := toL2_torusSubZeroEquiv_ae_eq_torusEval one_lt_two
        (PeriodicBox.mul hs2 (potentialSobolev 2 t) (u₂ t))
      have hint_eq : (∫ x, ⟪(PeriodicBox.toL2 0 torusLen torusLen_pos
          (torusSubZeroEquiv 0 (u₀ t))) x,
          (PeriodicBox.toL2 0 torusLen torusLen_pos (torusSubZeroEquiv 0 w₂)) x⟫_ℂ ∂μ) =
          ∫ x, ((potentialPhys t x * ‖torusEval (u₂ t) x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
        refine integral_congr_ae ?_; filter_upwards [hae1, hae2] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply, torusEval_mul hs2, torusEval_potentialSobolev,
          mul_assoc, mul_comm (torusEval (u₂ t) x), Complex.conj_mul',
          ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      rw [hint_eq, integral_complex_ofReal, Complex.ofReal_im]
    have hre_negI : ((-Complex.I) * (⟪u₀ t, w₁⟫_ℂ + ⟪u₀ t, w₂⟫_ℂ)).re =
        (⟪u₀ t, w₁⟫_ℂ).im + (⟪u₀ t, w₂⟫_ℂ).im := by simp [Complex.mul_re]
    rw [hre_negI, him1, him2]; ring
  have hconst := is_const_of_deriv_eq_zero
    (fun t ↦ (hsq_der t).differentiableAt) (fun t ↦ (hsq_der t).deriv) t₁ t₂
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hconst

end ModalODE

end ModalSobolev

/-! ### 3. Spatial Derivatives, Smooth Physical-Space Synthesis, and Classical PDE -/

private lemma normWeight_partial_le (j : Fin 2) (s : ℝ) (k : Fin 2 → ℤ) :
    PeriodicBox.normWeight torusLen s k * |(k j : ℝ)| ≤
      PeriodicBox.normWeight torusLen (s + 1) k := by
  rw [PeriodicBox.normWeight_def torusLen (s + 1) k, PeriodicBox.sobolevWeight_add,
    ← mul_assoc (Real.sqrt _), ← PeriodicBox.normWeight_def]
  refine mul_le_mul_of_nonneg_left ?_ (PeriodicBox.normWeight_nonneg torusLen s k)
  rw [PeriodicBox.sobolevWeight_def, ← Real.sqrt_eq_rpow, Real.le_sqrt (abs_nonneg _)
    (by linarith [PeriodicBox.freqSq_nonneg torusLen k]), sq_abs, freqSq_torusLen,
    normSqZ_eq_sq_add_sq]
  fin_cases j <;> (push_cast; nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ)])

private def partialSobolevFun (j : Fin 2) (s : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev torusLen (s + 1)) :
    PeriodicBox.PeriodicBoxSobolev torusLen s where
  coeff k := Complex.I * (k j : ℂ) * u.coeff k
  memℓp := u.memℓp.mono' fun k ↦ by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (PeriodicBox.normWeight_nonneg _ _ _),
      Real.norm_of_nonneg (PeriodicBox.normWeight_nonneg _ _ _), norm_mul, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_intCast, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (normWeight_partial_le j s k) (norm_nonneg _)

private lemma norm_partialSobolevFun_le (j : Fin 2) (s : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev torusLen (s + 1)) :
    ‖partialSobolevFun j s u‖ ≤ ‖u‖ := by
  let v := partialSobolevFun j s u
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  refine hasSum_le (fun k ↦ ?_) (PeriodicBox.hasSum_norm_sq v) (PeriodicBox.hasSum_norm_sq u)
  rw [← PeriodicBox.normWeight_sq, ← PeriodicBox.normWeight_sq, ← mul_pow, ← mul_pow]
  refine pow_le_pow_left₀
    (mul_nonneg (PeriodicBox.normWeight_nonneg _ _ _) (norm_nonneg _)) ?_ 2
  change PeriodicBox.normWeight torusLen s k * ‖Complex.I * (k j : ℂ) * u.coeff k‖ ≤
    PeriodicBox.normWeight torusLen (s + 1) k * ‖u.coeff k‖
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (normWeight_partial_le j s k) (norm_nonneg _)

/-- Spatial partial derivative operator `∂_{x_j}` on `PeriodicBoxSobolev torusLen`, multiplying
the `k`-th Fourier coefficient by `i * k_j` and mapping `H^{s+1}` continuously into `H^s`. -/
def partialSobolev (j : Fin 2) (s : ℝ) :
    PeriodicBox.PeriodicBoxSobolev torusLen (s + 1) →L[ℂ]
      PeriodicBox.PeriodicBoxSobolev torusLen s :=
  LinearMap.mkContinuous
    { toFun := partialSobolevFun j s
      map_add' := fun u v ↦ by ext k; exact mul_add _ (u.coeff k) (v.coeff k)
      map_smul' := fun c u ↦ by ext k; exact mul_left_comm _ c (u.coeff k) }
    1 (fun u ↦ by rw [one_mul]; exact norm_partialSobolevFun_le j s u)

/-- Definitional expansion of `partialSobolev`. -/
theorem partialSobolev_def (j : Fin 2) (s : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev torusLen (s + 1)) :
    (partialSobolev j s u).coeff = fun k ↦ Complex.I * (k j : ℂ) * u.coeff k := by rfl

@[simp, grind =]
theorem partialSobolev_coeff (j : Fin 2) (s : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev torusLen (s + 1)) (k : Fin 2 → ℤ) :
    (partialSobolev j s u).coeff k = Complex.I * (k j : ℂ) * u.coeff k := by rfl

/-- Contraction bound `‖partialSobolev j s u‖ ≤ ‖u‖`. -/
theorem norm_partialSobolev_le (j : Fin 2) (s : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev torusLen (s + 1)) :
    ‖partialSobolev j s u‖ ≤ ‖u‖ :=
  norm_partialSobolevFun_le j s u

@[simp, grind =]
theorem inclusion_partialSobolev {r s : ℝ} (h : r ≤ s) (j : Fin 2)
    (u : PeriodicBox.PeriodicBoxSobolev torusLen (s + 1)) :
    PeriodicBox.inclusion h (partialSobolev j s u) =
      partialSobolev j r (PeriodicBox.inclusion (by linarith : r + 1 ≤ s + 1) u) := by
  ext k; simp

/-- Sum of second spatial partial derivatives equals `-negLaplacian`:
`(∂_{x_0}^2 + ∂_{x_1}^2) u = -(-Δ) u`. -/
theorem partialSobolev_sq_sum (s : ℝ) (u : PeriodicBox.PeriodicBoxSobolev torusLen (s + 2)) :
    partialSobolev 0 s
        (partialSobolev 0 (s + 1) (PeriodicBox.inclusion (by linarith : s + 1 + 1 ≤ s + 2) u)) +
      partialSobolev 1 s
        (partialSobolev 1 (s + 1) (PeriodicBox.inclusion (by linarith : s + 1 + 1 ≤ s + 2) u)) =
      -PeriodicBox.negLaplacian torusLen s u := by
  ext k
  simp only [PeriodicBox.add_coeff, partialSobolev_coeff, PeriodicBox.inclusion_coeff,
    PeriodicBox.neg_coeff, PeriodicBox.negLaplacian_coeff, freqSq_torusLen, normSqZ_eq_sq_add_sq]
  push_cast
  calc Complex.I * (k 0 : ℂ) * (Complex.I * (k 0 : ℂ) * u.coeff k) +
        Complex.I * (k 1 : ℂ) * (Complex.I * (k 1 : ℂ) * u.coeff k)
      = (Complex.I * Complex.I) * (((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) * u.coeff k) := by ring
    _ = -(((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) * u.coeff k) := by rw [Complex.I_mul_I, neg_one_mul]

private lemma norm_exp_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have hder : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ Complex.exp (Complex.I * (z : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (y : ℂ))) y := fun y ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ Complex.I * (z : ℂ)) Complex.I y := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).const_mul
        Complex.I
    simpa [mul_comm] using h1.cexp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := θ)
    (fun y _ ↦ hder y) ((by fun_prop : Continuous _).intervalIntegrable 0 θ)
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hftc; rw [← hftc]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := 0) (b := θ)
    (f := fun y : ℝ ↦ Complex.I * Complex.exp (Complex.I * (y : ℂ))) fun y _ ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_I_sub_one_sub_I_mul_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)‖ ≤ θ ^ 2 := by
  let ψ : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * (y : ℂ)) - 1 - Complex.I * (y : ℂ)
  have hder : ∀ y : ℝ, HasDerivAt ψ
      (Complex.I * (Complex.exp (Complex.I * (y : ℂ)) - 1)) y := fun y ↦ by
    have hlin : HasDerivAt (fun z : ℝ ↦ Complex.I * (z : ℂ)) Complex.I y := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).const_mul
        Complex.I
    have hexp : HasDerivAt (fun z : ℝ ↦ Complex.exp (Complex.I * (z : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (y : ℂ))) y := by
      simpa [mul_comm] using hlin.cexp
    exact ((hexp.sub_const 1).sub hlin).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := θ)
    (fun y _ ↦ hder y) ((by fun_prop : Continuous _).intervalIntegrable 0 θ)
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  rw [hψ0, sub_zero] at hftc; change ‖ψ θ‖ ≤ θ ^ 2; rw [← hftc]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := |θ|) (a := 0) (b := θ)
    (f := fun y : ℝ ↦ Complex.I * (Complex.exp (Complex.I * (y : ℂ)) - 1)) fun y hy ↦ by
      rw [norm_mul, Complex.norm_I, one_mul]
      refine (norm_exp_I_sub_one_le y).trans ?_; rw [Set.mem_uIoc] at hy
      rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact abs_le.2 ⟨by linarith [le_abs_self θ], by linarith [le_abs_self θ]⟩
      · exact abs_le.2 ⟨by linarith [neg_le_abs θ], by linarith [neg_le_abs θ]⟩
  exact hbd.trans_eq (by rw [sub_zero, ← sq, sq_abs])

private lemma summable_coeff_mul_torusChar
    (u : PeriodicBox.PeriodicBoxSobolev torusLen 2) (x : Fin 2 → ℝ) :
    Summable (fun k ↦ u.coeff k * torusChar k x) :=
  (PeriodicBox.summable_norm_coeff (by norm_num : ((2 : ℕ) : ℝ) / 2 < 2) u).of_norm_bounded
    fun k ↦ by rw [norm_mul, norm_torusChar, mul_one]

private lemma torusEval_eq_tsum_torusChar {s : ℝ}
    (u : PeriodicBox.PeriodicBoxSobolev torusLen s) (x : Fin 2 → ℝ) :
    torusEval u x = ∑' k : Fin 2 → ℤ, u.coeff k * torusChar k x :=
  torusEval_def u x

private lemma hasFDerivAt_torusEval_H4
    (u₄ : PeriodicBox.PeriodicBoxSobolev torusLen (2 + 2)) (x₀ : Fin 2 → ℝ) :
    HasFDerivAt (torusEval (PeriodicBox.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 2) u₄))
      (((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).smulRight
          (torusEval (partialSobolev 0 2
            (PeriodicBox.inclusion (by norm_num : (2 + 1 : ℝ) ≤ 2 + 2) u₄)) x₀)) +
        ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).smulRight
          (torusEval (partialSobolev 1 2
            (PeriodicBox.inclusion (by norm_num : (2 + 1 : ℝ) ≤ 2 + 2) u₄)) x₀))) x₀ := by
  set u₂ := PeriodicBox.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 2) u₄
  set u₃ := PeriodicBox.inclusion (by norm_num : (2 + 1 : ℝ) ≤ 2 + 2) u₄
  set p₀ := partialSobolev 0 2 u₃
  set p₁ := partialSobolev 1 2 u₃
  let v₂ : PeriodicBox.PeriodicBoxSobolev torusLen 2 :=
    u₂ + PeriodicBox.negLaplacian torusLen 2 u₄
  have hv₂_sum : Summable (fun k ↦ ‖v₂.coeff k‖) :=
    PeriodicBox.summable_norm_coeff (by norm_num : ((2 : ℕ) : ℝ) / 2 < 2) v₂
  let C : ℝ := 2 * ∑' k, ‖v₂.coeff k‖
  set L : (Fin 2 → ℝ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).smulRight (torusEval p₀ x₀) +
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).smulRight (torusEval p₁ x₀)
  have hquad : ∀ x : Fin 2 → ℝ,
      ‖torusEval u₂ x - torusEval u₂ x₀ - L (x - x₀)‖ ≤ C * ‖x - x₀‖ ^ 2 := by
    intro x
    set dx := x - x₀
    have hsum_x := summable_coeff_mul_torusChar u₂ x
    have hsum_x0 := summable_coeff_mul_torusChar u₂ x₀
    have hsum_p0 := (summable_coeff_mul_torusChar p₀ x₀).mul_left (dx 0 : ℂ)
    have hsum_p1 := (summable_coeff_mul_torusChar p₁ x₀).mul_left (dx 1 : ℂ)
    have hL_val : L dx = ∑' k, ((dx 0 : ℂ) * (p₀.coeff k * torusChar k x₀) +
        (dx 1 : ℂ) * (p₁.coeff k * torusChar k x₀)) := by
      change (dx 0) • torusEval p₀ x₀ + (dx 1) • torusEval p₁ x₀ = _
      rw [Complex.real_smul, Complex.real_smul, torusEval_eq_tsum_torusChar,
        torusEval_eq_tsum_torusChar, ← tsum_mul_left, ← tsum_mul_left,
        ← hsum_p0.tsum_add hsum_p1]
    have hdiff_eq : torusEval u₂ x - torusEval u₂ x₀ - L dx =
        ∑' k, ((u₂.coeff k * torusChar k x - u₂.coeff k * torusChar k x₀) -
          ((dx 0 : ℂ) * (p₀.coeff k * torusChar k x₀) +
            (dx 1 : ℂ) * (p₁.coeff k * torusChar k x₀))) := by
      rw [torusEval_eq_tsum_torusChar, torusEval_eq_tsum_torusChar, hL_val,
        ← hsum_x.tsum_sub hsum_x0, ← (hsum_x.sub hsum_x0).tsum_sub (hsum_p0.add hsum_p1)]
    have hterm_le : ∀ k : Fin 2 → ℤ,
        ‖(u₂.coeff k * torusChar k x - u₂.coeff k * torusChar k x₀) -
          ((dx 0 : ℂ) * (p₀.coeff k * torusChar k x₀) +
            (dx 1 : ℂ) * (p₁.coeff k * torusChar k x₀))‖ ≤
          2 * ‖v₂.coeff k‖ * ‖dx‖ ^ 2 := by
      intro k
      let θ : ℝ := (k 0 : ℝ) * dx 0 + (k 1 : ℝ) * dx 1
      have hchar_x : torusChar k x = torusChar k x₀ * Complex.exp (Complex.I * (θ : ℂ)) := by
        dsimp only [torusChar, θ, dx]
        rw [← Complex.exp_add]; congr 1; simp only [Pi.sub_apply]; push_cast; ring
      have hid : (u₂.coeff k * torusChar k x - u₂.coeff k * torusChar k x₀) -
          ((dx 0 : ℂ) * (p₀.coeff k * torusChar k x₀) +
            (dx 1 : ℂ) * (p₁.coeff k * torusChar k x₀)) =
          u₄.coeff k * torusChar k x₀ *
            (Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)) := by
        rw [hchar_x]
        simp only [u₂, u₃, p₀, p₁, PeriodicBox.inclusion_coeff, partialSobolev_coeff, θ]
        push_cast; ring
      have hdx0 : (dx 0) ^ 2 ≤ ‖dx‖ ^ 2 :=
        sq_le_sq.2 (by rw [abs_of_nonneg (norm_nonneg dx)]; exact norm_le_pi_norm dx 0)
      have hdx1 : (dx 1) ^ 2 ≤ ‖dx‖ ^ 2 :=
        sq_le_sq.2 (by rw [abs_of_nonneg (norm_nonneg dx)]; exact norm_le_pi_norm dx 1)
      have hθ_sq : θ ^ 2 ≤ 2 * (1 + PeriodicBox.freqSq torusLen k) * ‖dx‖ ^ 2 := by
        have hcs : θ ^ 2 ≤ 2 * ((k 0 : ℝ) ^ 2 * (dx 0) ^ 2 + (k 1 : ℝ) ^ 2 * (dx 1) ^ 2) := by
          dsimp only [θ]; nlinarith [sq_nonneg ((k 0 : ℝ) * dx 0 - (k 1 : ℝ) * dx 1)]
        have h1 : (k 0 : ℝ) ^ 2 * (dx 0) ^ 2 + (k 1 : ℝ) ^ 2 * (dx 1) ^ 2 ≤
            (1 + PeriodicBox.freqSq torusLen k) * ‖dx‖ ^ 2 := by
          rw [freqSq_torusLen, normSqZ_eq_sq_add_sq]; push_cast
          nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ), sq_nonneg ‖dx‖]
        linarith
      have hv₂_k : ‖v₂.coeff k‖ = (1 + PeriodicBox.freqSq torusLen k) * ‖u₄.coeff k‖ := by
        have hv_eq : v₂.coeff k = ((1 + PeriodicBox.freqSq torusLen k : ℝ) : ℂ) * u₄.coeff k := by
          simp only [v₂, u₂, PeriodicBox.add_coeff, PeriodicBox.inclusion_coeff,
            PeriodicBox.negLaplacian_coeff, Complex.ofReal_add, Complex.ofReal_one]; ring
        rw [hv_eq, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [PeriodicBox.freqSq_nonneg torusLen k])]
      rw [hid, norm_mul, norm_mul, norm_torusChar, mul_one, hv₂_k]
      calc ‖u₄.coeff k‖ * ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)‖
          ≤ ‖u₄.coeff k‖ * θ ^ 2 :=
            mul_le_mul_of_nonneg_left (norm_exp_I_sub_one_sub_I_mul_le θ) (norm_nonneg _)
        _ ≤ ‖u₄.coeff k‖ * (2 * (1 + PeriodicBox.freqSq torusLen k) * ‖dx‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hθ_sq (norm_nonneg _)
        _ = 2 * ((1 + PeriodicBox.freqSq torusLen k) * ‖u₄.coeff k‖) * ‖dx‖ ^ 2 := by ring
    rw [hdiff_eq]
    have hmaj : Summable (fun k ↦ 2 * ‖v₂.coeff k‖ * ‖dx‖ ^ 2) :=
      (hv₂_sum.mul_left 2).mul_right (‖dx‖ ^ 2)
    refine (norm_tsum_le_tsum_norm (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le)).trans ?_
    refine (Summable.tsum_le_tsum hterm_le
      (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le) hmaj).trans_eq ?_
    rw [tsum_mul_right, tsum_mul_left]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  have hC_pos : 0 < max C 0 + 1 := by positivity
  refine Metric.eventually_nhds_iff.2 ⟨ε / (max C 0 + 1), div_pos hε hC_pos, fun dx hdx ↦ ?_⟩
  rw [dist_zero_right] at hdx
  have h1 := hquad (x₀ + dx); simp only [add_sub_cancel_left] at h1
  calc ‖torusEval u₂ (x₀ + dx) - torusEval u₂ x₀ - L dx‖
      ≤ C * ‖dx‖ ^ 2 := h1
    _ ≤ (max C 0 + 1) * ‖dx‖ * ‖dx‖ := by
        have hle : C ≤ max C 0 + 1 := by linarith [le_max_left C 0]
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle (norm_nonneg dx)) (norm_nonneg dx)
    _ ≤ (max C 0 + 1) * (ε / (max C 0 + 1)) * ‖dx‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdx.le hC_pos.le) (norm_nonneg dx)
    _ = ε * ‖dx‖ := by rw [mul_div_cancel₀ _ hC_pos.ne']

private lemma hasDerivAt_torusEval_update (u₄ : PeriodicBox.PeriodicBoxSobolev torusLen (2 + 2))
    (x : Fin 2 → ℝ) (j : Fin 2) (y : ℝ) :
    HasDerivAt
      (fun z : ℝ ↦ torusEval (PeriodicBox.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 2) u₄)
        (Function.update x j z))
      (torusEval (partialSobolev j 2
        (PeriodicBox.inclusion (by norm_num : (2 + 1 : ℝ) ≤ 2 + 2) u₄))
        (Function.update x j y)) y := by
  have hd := (hasFDerivAt_torusEval_H4 u₄ (Function.update x j y)).comp_hasDerivAt y
    (hasDerivAt_update x j y)
  refine hd.congr_deriv ?_; fin_cases j <;> simp

private def IsSmoothTower
    (w : ∀ r : ℝ, ℝ → PeriodicBox.PeriodicBoxSobolev torusLen r) : Prop :=
  (∀ {r s : ℝ} (h : r ≤ s) (t : ℝ), PeriodicBox.inclusion h (w s t) = w r t) ∧
    (∀ r : ℝ, ContDiff ℝ ∞ (w r))

private lemma isSmoothTower_deriv {w : ∀ r : ℝ, ℝ → PeriodicBox.PeriodicBoxSobolev torusLen r}
    (hw : IsSmoothTower w) :
    IsSmoothTower (fun r t ↦ deriv (w r) t) :=
  ⟨fun {r s} h t ↦ by
    have hd : HasDerivAt (w s) (deriv (w s) t) t :=
      ((hw.2 s).differentiable (by simp)).differentiableAt.hasDerivAt
    have hc := (((PeriodicBox.inclusion (L := torusLen) h).restrictScalars ℝ).hasFDerivAt
      |>.comp_hasDerivAt t hd).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ (hw.1 h τ).symm)
    exact hc.deriv.symm,
    fun r ↦ (contDiff_infty_iff_deriv.mp (hw.2 r)).2⟩

private lemma isSmoothTower_partial {w : ∀ r : ℝ, ℝ → PeriodicBox.PeriodicBoxSobolev torusLen r}
    (hw : IsSmoothTower w) (j : Fin 2) :
    IsSmoothTower (fun r t ↦ partialSobolev j r (w (r + 1) t)) :=
  ⟨fun {r s} h t ↦ by
    rw [inclusion_partialSobolev h j, hw.1 (by linarith : r + 1 ≤ s + 1) t],
    fun r ↦ ((partialSobolev j r).restrictScalars ℝ).contDiff.comp (hw.2 (r + 1))⟩

private lemma hasFDerivAt_evalTower {w : ∀ r : ℝ, ℝ → PeriodicBox.PeriodicBoxSobolev torusLen r}
    (hw : IsSmoothTower w) (p : ℝ × (Fin 2 → ℝ)) :
    HasFDerivAt (fun q : ℝ × (Fin 2 → ℝ) ↦ torusEval (w 2 q.1) q.2)
      ((ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).smulRight (torusEval (deriv (w 2) p.1) p.2) +
        ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))).smulRight
          (torusEval (partialSobolev 0 2 (w (2 + 1) p.1)) p.2) +
        ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))).smulRight
          (torusEval (partialSobolev 1 2 (w (2 + 1) p.1)) p.2)) p := by
  rcases p with ⟨t₀, x₀⟩; set w₂' := deriv (w 2) t₀
  have hw₂_der : HasDerivAt (w 2) w₂' t₀ :=
    ((hw.2 2).differentiable (by simp)).differentiableAt.hasDerivAt
  have hx_fder := (hasFDerivAt_torusEval_H4 (w (2 + 2) t₀) x₀).comp (t₀, x₀)
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := Fin 2 → ℝ))
  rw [hw.1 (by norm_num : (2 : ℝ) ≤ 2 + 2) t₀,
    hw.1 (by norm_num : (2 + 1 : ℝ) ≤ 2 + 2) t₀] at hx_fder
  set L_t : ℝ × (Fin 2 → ℝ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).smulRight (torusEval w₂' x₀)
  have ht_fder : HasFDerivAt
      (fun q : ℝ × (Fin 2 → ℝ) ↦ torusEval (w 2 q.1) q.2 - torusEval (w 2 t₀) q.2)
      L_t (t₀, x₀) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
    let C₂ := PeriodicBox.embeddingConst torusLen 2
    have hC₂_pos : 0 < C₂ + 1 := by have := PeriodicBox.embeddingConst_nonneg torusLen 2; positivity
    have hev_t : ∀ᶠ dt : ℝ in 𝓝 0,
        ‖w 2 (t₀ + dt) - w 2 t₀ - dt • w₂'‖ ≤ (ε / (2 * (C₂ + 1))) * ‖dt‖ :=
      Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO_nhds_zero.1 hw₂_der.hasFDerivAt)
        (by positivity)
    have hev_x : ∀ᶠ dx : Fin 2 → ℝ in 𝓝 0,
        ‖torusEval w₂' (x₀ + dx) - torusEval w₂' x₀‖ < ε / 2 := by
      have hf : Continuous (fun dx : Fin 2 → ℝ ↦ torusEval w₂' (x₀ + dx)) :=
        (continuous_torusEval one_lt_two w₂').comp (continuous_const.add continuous_id)
      exact (tendsto_iff_norm_sub_tendsto_zero.1
        (by simpa only [add_zero] using hf.tendsto 0)).eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [hev_t.prod_nhds hev_x] with ⟨dt, dx⟩ ⟨hdt, hdx⟩
    simp only [Prod.fst_add, Prod.snd_add] at hdt hdx ⊢
    have hnorm_dt : |dt| ≤ ‖(dt, dx)‖ := le_max_left |dt| ‖dx‖
    have hsplit : (torusEval (w 2 (t₀ + dt)) (x₀ + dx) - torusEval (w 2 t₀) (x₀ + dx)) -
        (torusEval (w 2 t₀) x₀ - torusEval (w 2 t₀) x₀) - L_t (dt, dx) =
        torusEval (w 2 (t₀ + dt) - w 2 t₀ - dt • w₂') (x₀ + dx) +
          (dt : ℂ) * (torusEval w₂' (x₀ + dx) - torusEval w₂' x₀) := by
      have hsub : torusEval (w 2 (t₀ + dt) - w 2 t₀ - dt • w₂') (x₀ + dx) =
          torusEval (w 2 (t₀ + dt)) (x₀ + dx) - torusEval (w 2 t₀) (x₀ + dx) -
            (dt : ℂ) * torusEval w₂' (x₀ + dx) := by
        rw [sub_eq_add_neg, torusEval_add one_lt_two, torusEval_neg, sub_eq_add_neg,
          torusEval_add one_lt_two, torusEval_neg, ← Complex.coe_smul, torusEval_smul]; ring
      change (torusEval (w 2 (t₀ + dt)) (x₀ + dx) - torusEval (w 2 t₀) (x₀ + dx)) -
        (torusEval (w 2 t₀) x₀ - torusEval (w 2 t₀) x₀) - dt • torusEval w₂' x₀ = _
      rw [hsub, Complex.real_smul]; ring
    rw [hsplit]
    have hb1 : ‖torusEval (w 2 (t₀ + dt) - w 2 t₀ - dt • w₂') (x₀ + dx)‖ ≤
        (ε / 2) * ‖(dt, dx)‖ := by
      calc ‖torusEval (w 2 (t₀ + dt) - w 2 t₀ - dt • w₂') (x₀ + dx)‖
          ≤ C₂ * ‖w 2 (t₀ + dt) - w 2 t₀ - dt • w₂'‖ := norm_torusEval_le one_lt_two _ _
        _ ≤ (C₂ + 1) * ((ε / (2 * (C₂ + 1))) * ‖dt‖) :=
            mul_le_mul (by linarith) hdt (norm_nonneg _) hC₂_pos.le
        _ = (ε / 2) * |dt| := by rw [Real.norm_eq_abs]; field_simp [hC₂_pos.ne']
        _ ≤ (ε / 2) * ‖(dt, dx)‖ := mul_le_mul_of_nonneg_left hnorm_dt (by positivity)
    have hb2 : ‖(dt : ℂ) * (torusEval w₂' (x₀ + dx) - torusEval w₂' x₀)‖ ≤
        (ε / 2) * ‖(dt, dx)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |dt| * ‖torusEval w₂' (x₀ + dx) - torusEval w₂' x₀‖
          ≤ |dt| * (ε / 2) := mul_le_mul_of_nonneg_left hdx.le (abs_nonneg dt)
        _ = (ε / 2) * |dt| := mul_comm _ _
        _ ≤ (ε / 2) * ‖(dt, dx)‖ := mul_le_mul_of_nonneg_left hnorm_dt (by positivity)
    exact (norm_add_le _ _).trans (by linarith)
  have hsum : HasFDerivAt (fun q : ℝ × (Fin 2 → ℝ) ↦ torusEval (w 2 q.1) q.2) _ (t₀, x₀) :=
    (ht_fder.add hx_fder).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp [Pi.add_apply])
  refine hsum.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨dt, dx⟩; simp [L_t, add_assoc]

private lemma contDiff_evalTower {w : ∀ r : ℝ, ℝ → PeriodicBox.PeriodicBoxSobolev torusLen r}
    (hw : IsSmoothTower w) {n : ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × (Fin 2 → ℝ) ↦ torusEval (w 2 p.1) p.2) := by
  have hind : ∀ (k : ℕ) {w : ∀ r : ℝ, ℝ → PeriodicBox.PeriodicBoxSobolev torusLen r},
      IsSmoothTower w →
      ContDiff ℝ k (fun p : ℝ × (Fin 2 → ℝ) ↦ torusEval (w 2 p.1) p.2) := by
    intro k; induction k with
    | zero =>
        intro w hw
        exact contDiff_zero.2
          (Differentiable.continuous fun p ↦ (hasFDerivAt_evalTower hw p).differentiableAt)
    | succ k ih =>
        intro w hw
        rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 from rfl,
          contDiff_succ_iff_fderiv_apply]
        refine ⟨fun p ↦ (hasFDerivAt_evalTower hw p).differentiableAt, by simp, fun v ↦ ?_⟩
        have hfd : (fun p : ℝ × (Fin 2 → ℝ) ↦
            fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) ↦ torusEval (w 2 q.1) q.2) p v) =
            fun p ↦ v.1 • torusEval (deriv (w 2) p.1) p.2 +
              (v.2 0) • torusEval (partialSobolev 0 2 (w (2 + 1) p.1)) p.2 +
              (v.2 1) • torusEval (partialSobolev 1 2 (w (2 + 1) p.1)) p.2 := by
          ext p; rw [(hasFDerivAt_evalTower hw p).fderiv]; rfl
        rw [hfd]
        exact (((ih (isSmoothTower_deriv hw)).const_smul v.1).add
          ((ih (isSmoothTower_partial hw 0)).const_smul (v.2 0))).add
          ((ih (isSmoothTower_partial hw 1)).const_smul (v.2 1))
  exact (contDiff_infty.2 fun k ↦ hind k hw).of_le (by exact_mod_cast (le_top : n ≤ ⊤))

/-- Physical-space wave function `modalToPhys b hb_l1 t x` on `ℝ × ℝ²` obtained by pointwise
Fourier synthesis of `modalToSobolev b hb_l1 2 t`. -/
def modalToPhys (b : (Fin 2 → ℤ) → ℝ → ℂ)
    (hb_l1 : ∀ r : ℝ, 0 ≤ r → ∃ F : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1, Continuous F ∧
      ∀ (t : ℝ) (n : Fin 2 → ℤ),
        (F t : (Fin 2 → ℤ) → ℂ) n = (PeriodicBox.sobolevWeight torusLen r n : ℂ) * b n t)
    (t : ℝ) (x : Fin 2 → ℝ) : ℂ :=
  torusEval (modalToSobolev b hb_l1 2 t) x

/-- Definitional expansion of `modalToPhys`. -/
theorem modalToPhys_def (b : (Fin 2 → ℤ) → ℝ → ℂ)
    (hb_l1 : ∀ r : ℝ, 0 ≤ r → ∃ F : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1, Continuous F ∧
      ∀ (t : ℝ) (n : Fin 2 → ℤ),
        (F t : (Fin 2 → ℤ) → ℂ) n = (PeriodicBox.sobolevWeight torusLen r n : ℂ) * b n t)
    (t : ℝ) (x : Fin 2 → ℝ) :
    modalToPhys b hb_l1 t x = torusEval (modalToSobolev b hb_l1 2 t) x := by rfl

section ModalPhys

variable {b : (Fin 2 → ℤ) → ℝ → ℂ}
  (hb_l1 : ∀ r : ℝ, 0 ≤ r → ∃ F : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1, Continuous F ∧
    ∀ (t : ℝ) (n : Fin 2 → ℤ),
      (F t : (Fin 2 → ℤ) → ℂ) n = (PeriodicBox.sobolevWeight torusLen r n : ℂ) * b n t)

/-- `2π`-periodicity of `modalToPhys b hb_l1 t` in each spatial coordinate `j : Fin 2`. -/
theorem modalToPhys_periodic (t : ℝ) (x : Fin 2 → ℝ) (j : Fin 2) :
    modalToPhys b hb_l1 t (Function.update x j (x j + 2 * Real.pi)) = modalToPhys b hb_l1 t x :=
  torusEval_periodic (modalToSobolev b hb_l1 2 t) x j

/-- Almost-everywhere agreement on `(0, 2π)^2` between `toL2` of `modalToSobolev b hb_l1 0 t` and
the continuous periodic function `modalToPhys b hb_l1 t`. -/
theorem toL2_modalToSobolev_ae_eq (t : ℝ) :
    (PeriodicBox.toL2 0 torusLen torusLen_pos
      (torusSubZeroEquiv 0 (modalToSobolev b hb_l1 0 t)) : (Fin 2 → ℝ) → ℂ) =ᵐ[
        volume.restrict (PeriodicBox.boxDomain 0 torusLen)]
      modalToPhys b hb_l1 t := by
  rw [(inclusion_modalToSobolev hb_l1 (by norm_num : (0 : ℝ) ≤ 2) t).symm]
  exact toL2_torusSubZeroEquiv_ae_eq_torusEval one_lt_two (modalToSobolev b hb_l1 2 t)

/-- Joint continuity of `(t, x) ↦ modalToPhys b hb_l1 t x` on `ℝ × ℝ²` from the weighted-`ℓ¹`
regularity `hb_l1` alone. -/
theorem continuous_modalToPhys :
    Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ modalToPhys b hb_l1 p.1 p.2) := by
  rw [continuous_iff_continuousAt]; intro p₀; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let u := modalToSobolev b hb_l1 2
  let C₂ := PeriodicBox.embeddingConst torusLen 2
  have hu_cont : Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ u p.1) :=
    (continuous_modalToSobolev hb_l1 2).comp continuous_fst
  have hx_cont : Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ torusEval (u p₀.1) p.2) :=
    (continuous_torusEval one_lt_two (u p₀.1)).comp continuous_snd
  have hu_lim : Tendsto (fun p : ℝ × (Fin 2 → ℝ) ↦ C₂ * ‖u p.1 - u p₀.1‖) (𝓝 p₀) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.1 (hu_cont.tendsto p₀)).const_mul C₂
  have hx_lim : Tendsto (fun p : ℝ × (Fin 2 → ℝ) ↦ ‖torusEval (u p₀.1) p.2 -
      torusEval (u p₀.1) p₀.2‖) (𝓝 p₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (hx_cont.tendsto p₀)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) (by simpa using hu_lim.add hx_lim)
  have hsplit : modalToPhys b hb_l1 p.1 p.2 - modalToPhys b hb_l1 p₀.1 p₀.2 =
      torusEval (u p.1 - u p₀.1) p.2 + (torusEval (u p₀.1) p.2 - torusEval (u p₀.1) p₀.2) := by
    rw [modalToPhys_def, modalToPhys_def, sub_eq_add_neg (u p.1), torusEval_add one_lt_two,
      torusEval_neg]; ring
  rw [hsplit]
  exact (norm_add_le _ _).trans
    (add_le_add_left (norm_torusEval_le one_lt_two (u p.1 - u p₀.1) p.2) _)

section ClassicalPDE

variable (hb_ode : ∀ (n : Fin 2 → ℤ) (t : ℝ),
  HasDerivAt (b n)
    (∑ m ∈ ({n - resL (activePotIdx t), n + resL (activePotIdx t)} : Finset (Fin 2 → ℤ)),
      b m t * (potV (n - m) t : ℂ) *
        (Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (t : ℂ)) -
          Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (t : ℂ)))) t)
include hb_ode

/-- Joint smoothness `ContDiff ℝ n` of `(t, x) ↦ modalToPhys b hb_l1 t x` on `ℝ × ℝ²` under the
interaction-picture ODE `hb_ode`. -/
theorem contDiff_modalToPhys {n : ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × (Fin 2 → ℝ) ↦ modalToPhys b hb_l1 p.1 p.2) :=
  contDiff_evalTower ⟨fun h t ↦ inclusion_modalToSobolev hb_l1 h t,
    fun r ↦ contDiff_modalToSobolev hb_l1 hb_ode r⟩

/-- Classical pointwise Schrödinger PDE on `ℝ × ℝ²` under the interaction-picture ODE `hb_ode`:
`i ∂_t u(t, x) = -(∂_{x_0}^2 u(t, x) + ∂_{x_1}^2 u(t, x)) + V(t, x) u(t, x)`. -/
theorem classical_schrodinger_modalToPhys (t : ℝ) (x : Fin 2 → ℝ) :
    Complex.I * deriv (fun τ ↦ modalToPhys b hb_l1 τ x) t =
      -(iteratedDeriv 2 (fun y ↦ modalToPhys b hb_l1 t (Function.update x 0 y)) (x 0) +
        iteratedDeriv 2 (fun y ↦ modalToPhys b hb_l1 t (Function.update x 1 y)) (x 1)) +
      (potentialPhys t x : ℂ) * modalToPhys b hb_l1 t x := by
  have hs2 : (2 : ℝ) / 2 < 2 := by norm_num
  have ht_der : deriv (fun τ ↦ modalToPhys b hb_l1 τ x) t =
      torusEval (deriv (modalToSobolev b hb_l1 2) t) x := by
    have hd : HasDerivAt (modalToSobolev b hb_l1 2) (deriv (modalToSobolev b hb_l1 2) t) t :=
      (hasDerivAt_modalToSobolev hb_l1 hb_ode hs2 t).differentiableAt.hasDerivAt
    exact (((torusEvalCLM one_lt_two x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd).deriv
  have hx_der : ∀ j : Fin 2,
      iteratedDeriv 2 (fun y ↦ modalToPhys b hb_l1 t (Function.update x j y)) (x j) =
        torusEval (partialSobolev j 2 (partialSobolev j (2 + 1)
          (PeriodicBox.inclusion (by norm_num : (2 + 1 + 1 : ℝ) ≤ 2 + 2)
            (modalToSobolev b hb_l1 (2 + 2) t)))) x := by
    intro j
    have hd1 : deriv (fun y ↦ modalToPhys b hb_l1 t (Function.update x j y)) =
        fun y ↦ torusEval
          (PeriodicBox.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 2)
            (partialSobolev j (2 + 2) (modalToSobolev b hb_l1 (2 + 2 + 1) t)))
          (Function.update x j y) := by
      ext y
      have h1 := hasDerivAt_torusEval_update (modalToSobolev b hb_l1 (2 + 2) t) x j y
      rw [inclusion_modalToSobolev hb_l1 (by norm_num : (2 : ℝ) ≤ 2 + 2) t,
        inclusion_modalToSobolev hb_l1 (by norm_num : (2 + 1 : ℝ) ≤ 2 + 2) t] at h1
      rw [inclusion_partialSobolev (by norm_num : (2 : ℝ) ≤ 2 + 2) j,
        inclusion_modalToSobolev hb_l1 (by norm_num : (2 + 1 : ℝ) ≤ 2 + 2 + 1) t]
      exact h1.deriv
    have hd2 := hasDerivAt_torusEval_update
      (partialSobolev j (2 + 2) (modalToSobolev b hb_l1 (2 + 2 + 1) t)) x j (x j)
    rw [Function.update_eq_self, inclusion_partialSobolev (by norm_num : (2 + 1 : ℝ) ≤ 2 + 2) j,
      inclusion_modalToSobolev hb_l1 (by norm_num : (2 + 1 + 1 : ℝ) ≤ 2 + 2 + 1) t,
      ← inclusion_modalToSobolev hb_l1 (by norm_num : (2 + 1 + 1 : ℝ) ≤ 2 + 2) t] at hd2
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2.deriv]
  rw [ht_der, ← torusEval_smul, schrodinger_ode_modalToSobolev hb_l1 hb_ode hs2 t,
    torusEval_add one_lt_two, torusEval_mul hs2, torusEval_potentialSobolev, hx_der 0, hx_der 1,
    ← torusEval_add one_lt_two, partialSobolev_sq_sum 2 (modalToSobolev b hb_l1 (2 + 2) t),
    torusEval_neg, neg_neg, modalToPhys_def]

/-- Pointwise sign-sensitivity of the Schrödinger PDE under `hb_ode`: at any `(t, x)` where
`potentialPhys t x ≠ 0` and `modalToPhys b hb_l1 t x ≠ 0`, `modalToPhys b hb_l1` does not satisfy
the PDE with negated potential `-potentialPhys`. -/
theorem classical_schrodinger_neg_potential_ne
    {t : ℝ} {x : Fin 2 → ℝ} (hV : potentialPhys t x ≠ 0) (hu : modalToPhys b hb_l1 t x ≠ 0) :
    Complex.I * deriv (fun τ ↦ modalToPhys b hb_l1 τ x) t ≠
      -(iteratedDeriv 2 (fun y ↦ modalToPhys b hb_l1 t (Function.update x 0 y)) (x 0) +
        iteratedDeriv 2 (fun y ↦ modalToPhys b hb_l1 t (Function.update x 1 y)) (x 1)) +
      ((-potentialPhys t x : ℝ) : ℂ) * modalToPhys b hb_l1 t x := by
  intro heq
  rw [classical_schrodinger_modalToPhys hb_l1 hb_ode t x, Complex.ofReal_neg] at heq
  have h0 : ((2 : ℂ) * (potentialPhys t x : ℂ)) * modalToPhys b hb_l1 t x = 0 := by
    linear_combination add_left_cancel heq
  rcases mul_eq_zero.1 h0 with h2V | hu0
  · exact (mul_eq_zero.1 h2V).elim two_ne_zero fun hV0 ↦ hV (Complex.ofReal_eq_zero.1 hV0)
  · exact hu hu0

end ClassicalPDE

end ModalPhys

/-! ### 4. Canonical Quotient 2-Torus (`Fin 2 → AddCircle (2 * π)`) Descent -/

/-- Canonical quotient projection `ℝ² → Fin 2 → AddCircle (2 * π)`. -/
def torusQuotMk (x : Fin 2 → ℝ) : Fin 2 → AddCircle (2 * Real.pi) :=
  fun j ↦ (x j : AddCircle (2 * Real.pi))

/-- Definitional expansion of `torusQuotMk`. -/
theorem torusQuotMk_def (x : Fin 2 → ℝ) :
    torusQuotMk x = fun j ↦ (x j : AddCircle (2 * Real.pi)) := by rfl

@[simp, grind =]
theorem torusQuotMk_apply (x : Fin 2 → ℝ) (j : Fin 2) :
    torusQuotMk x j = (x j : AddCircle (2 * Real.pi)) := by rfl

/-- `torusQuotMk` is an open quotient map `ℝ² → Fin 2 → AddCircle (2 * π)`. -/
theorem isOpenQuotientMap_torusQuotMk : IsOpenQuotientMap torusQuotMk :=
  IsOpenQuotientMap.piMap fun _ ↦
    QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (2 * Real.pi))

/-- Continuity of `torusQuotMk`. -/
theorem continuous_torusQuotMk : Continuous torusQuotMk :=
  isOpenQuotientMap_torusQuotMk.continuous

/-- Surjectivity of `torusQuotMk`. -/
theorem surjective_torusQuotMk : Function.Surjective torusQuotMk :=
  isOpenQuotientMap_torusQuotMk.surjective

private lemma periodic_toIcoMod_eq {β : Type*} (f : (Fin 2 → ℝ) → β)
    (hf : ∀ (x : Fin 2 → ℝ) (j : Fin 2), f (Function.update x j (x j + 2 * Real.pi)) = f x)
    (x : Fin 2 → ℝ) :
    f (fun j ↦ (QuotientAddGroup.equivIcoMod Real.two_pi_pos 0 (torusQuotMk x j) : ℝ)) = f x := by
  have hcoord : ∀ (y : Fin 2 → ℝ) (j : Fin 2),
      f (Function.update y j (toIcoMod Real.two_pi_pos 0 (y j))) = f y := fun y j ↦ by
    have hper : Function.Periodic (fun z ↦ f (Function.update y j z)) (2 * Real.pi) := fun z ↦ by
      have hupd := hf (Function.update y j z) j
      rwa [Function.update_self, Function.update_idem] at hupd
    have hmod : toIcoMod Real.two_pi_pos 0 (y j) =
        y j + (-toIcoDiv Real.two_pi_pos 0 (y j)) • (2 * Real.pi) := by
      rw [add_comm, ← sub_eq_iff_eq_add]
      exact toIcoMod_sub_self (hp := Real.two_pi_pos) 0 (y j)
    rw [hmod]
    simpa only [Function.update_eq_self] using
      hper.zsmul (-toIcoDiv Real.two_pi_pos 0 (y j)) (y j)
  let x₀ := Function.update x 0 (toIcoMod Real.two_pi_pos 0 (x 0))
  have hx1 : (fun j ↦ (QuotientAddGroup.equivIcoMod Real.two_pi_pos 0 (torusQuotMk x j) : ℝ)) =
      Function.update x₀ 1 (toIcoMod Real.two_pi_pos 0 (x₀ 1)) := by
    ext j; fin_cases j <;> simp [x₀]
  rw [hx1, hcoord x₀ 1, hcoord x 0]

/-- Physical potential descended to the quotient 2-torus `Fin 2 → AddCircle (2 * π)`. -/
def potentialTorus (t : ℝ) (q : Fin 2 → AddCircle (2 * Real.pi)) : ℝ :=
  potentialPhys t fun j ↦ (QuotientAddGroup.equivIcoMod Real.two_pi_pos 0 (q j) : ℝ)

/-- Definitional expansion of `potentialTorus`. -/
theorem potentialTorus_def (t : ℝ) (q : Fin 2 → AddCircle (2 * Real.pi)) :
    potentialTorus t q =
      potentialPhys t fun j ↦ (QuotientAddGroup.equivIcoMod Real.two_pi_pos 0 (q j) : ℝ) := by rfl

@[simp, grind =]
theorem potentialTorus_torusQuotMk (t : ℝ) (x : Fin 2 → ℝ) :
    potentialTorus t (torusQuotMk x) = potentialPhys t x :=
  periodic_toIcoMod_eq (potentialPhys t) (potentialPhys_periodic t) x

/-- Joint continuity of `(t, q) ↦ potentialTorus t q` on `ℝ × (Fin 2 → AddCircle (2 * π))`. -/
theorem continuous_potentialTorus :
    Continuous (fun p : ℝ × (Fin 2 → AddCircle (2 * Real.pi)) ↦ potentialTorus p.1 p.2) := by
  rw [← (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_torusQuotMk).continuous_comp_iff]
  exact (contDiff_potentialPhys (n := 0)).continuous.congr fun ⟨t, x⟩ ↦
    (potentialTorus_torusQuotMk t x).symm

/-- Physical-space wave function descended to the quotient 2-torus `Fin 2 → AddCircle (2 * π)`. -/
def modalToTorus (b : (Fin 2 → ℤ) → ℝ → ℂ)
    (hb_l1 : ∀ r : ℝ, 0 ≤ r → ∃ F : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1, Continuous F ∧
      ∀ (t : ℝ) (n : Fin 2 → ℤ),
        (F t : (Fin 2 → ℤ) → ℂ) n = (PeriodicBox.sobolevWeight torusLen r n : ℂ) * b n t)
    (t : ℝ) (q : Fin 2 → AddCircle (2 * Real.pi)) : ℂ :=
  modalToPhys b hb_l1 t fun j ↦ (QuotientAddGroup.equivIcoMod Real.two_pi_pos 0 (q j) : ℝ)

/-- Definitional expansion of `modalToTorus`. -/
theorem modalToTorus_def (b : (Fin 2 → ℤ) → ℝ → ℂ)
    (hb_l1 : ∀ r : ℝ, 0 ≤ r → ∃ F : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1, Continuous F ∧
      ∀ (t : ℝ) (n : Fin 2 → ℤ),
        (F t : (Fin 2 → ℤ) → ℂ) n = (PeriodicBox.sobolevWeight torusLen r n : ℂ) * b n t)
    (t : ℝ) (q : Fin 2 → AddCircle (2 * Real.pi)) :
    modalToTorus b hb_l1 t q =
      modalToPhys b hb_l1 t fun j ↦
        (QuotientAddGroup.equivIcoMod Real.two_pi_pos 0 (q j) : ℝ) := by rfl

section ModalTorus

variable {b : (Fin 2 → ℤ) → ℝ → ℂ}
  (hb_l1 : ∀ r : ℝ, 0 ≤ r → ∃ F : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1, Continuous F ∧
    ∀ (t : ℝ) (n : Fin 2 → ℤ),
      (F t : (Fin 2 → ℤ) → ℂ) n = (PeriodicBox.sobolevWeight torusLen r n : ℂ) * b n t)

@[simp, grind =]
theorem modalToTorus_torusQuotMk (t : ℝ) (x : Fin 2 → ℝ) :
    modalToTorus b hb_l1 t (torusQuotMk x) = modalToPhys b hb_l1 t x :=
  periodic_toIcoMod_eq (modalToPhys b hb_l1 t) (modalToPhys_periodic hb_l1 t) x

/-- Joint continuity of `(t, q) ↦ modalToTorus b hb_l1 t q` on `ℝ × (Fin 2 → AddCircle (2 * π))`. -/
theorem continuous_modalToTorus :
    Continuous (fun p : ℝ × (Fin 2 → AddCircle (2 * Real.pi)) ↦ modalToTorus b hb_l1 p.1 p.2) := by
  rw [← (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_torusQuotMk).continuous_comp_iff]
  exact (continuous_modalToPhys hb_l1).congr fun ⟨t, x⟩ ↦
    (modalToTorus_torusQuotMk hb_l1 t x).symm

end ModalTorus

end Papers.arxiv_2305_15939
