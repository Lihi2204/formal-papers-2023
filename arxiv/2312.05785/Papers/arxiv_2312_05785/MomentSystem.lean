module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bertrand Ottino-Loffler, Gabriel Victora,
   "On Possible Indicators of Negative Selection in Germinal Centers", arXiv:2312.05785 (v1),
   https://arxiv.org/abs/2312.05785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2312_05785.SelectionModel
import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mutation-Count Moment System and Linear Transformation

Formalizes the mutation-count master ODEs, regular moment ODEs, matrix exponential determinant
degeneracy at phenotypic equilibrium, and the `(\mathcal{M}_k, \mathcal{S}_k)` change of
variables from Section V and Appendix C of Ottino-Loffler and Victora,
*On Possible Indicators of Negative Selection in Germinal Centers* (`arXiv:2312.05785v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Master ODEs `mutantHDot`, `mutantLDot` for mutation-count fractions `(h_m, \ell_m)` and
  derivation of the regular moment ODEs `momentHDot`, `momentLDot` (`\eqref{mHdot}`,
  `\eqref{mLdot}`) plus their neutral specialization (`\eqref{mHdot1}`, `\eqref{mLdot1}`),
- Block lower-triangular `6 × 6` moment matrix `matrixJ` and
  determinant identity `\det(J) = \det(J_D)^3`, vanishing at `h = h(r_B, r_D)`,
- Steady-state change of variables `(\mathcal{M}_k, \mathcal{S}_k)`, decoupled ODE system
  (`\eqref{eq_Mdot}`, `\eqref{eq_Sdot}`), explicit mean growth rate `\mu` (`\eqref{eq_mu}`),
  and nonnegativity / positivity of `\mu`.

## Main declarations

* `mutantHDot`, `mutantLDot`, `momentHDot`, `momentLDot`: mutation-count master and moment ODEs.
* `sum_mul_pow_shift`, `sum_mutantHDot_eq_momentHDot`, `sum_mutantLDot_eq_momentLDot`:
  derivation of regular moment equations from finite-support master ODEs.
* `momentHDot_neutral_at_cap`, `momentLDot_neutral_at_cap`: neutral (`r_B = r_D = 1`) forms.
* `matrixJD`, `matrixJS`, `matrixJ`, `det_matrixJD_eq`, `det_matrixJD_at_cap`,
  `det_matrixJ_eq`, `det_matrixJ_steadyState`: vectorized block matrix and singularity at `h`.
* `ssZB`, `ssG`, `momentTotal`, `momentAux`, `tau`, `coeffMM`, `coeffMS`, `coeffSM`, `coeffSS`,
  `mu`, `ode_momentTotal_momentAux`, `mu_eq_explicit`, `mu_nonneg`, `mu_pos_of_alpha_pos`:
  decoupled `(\mathcal{M}_k, \mathcal{S}_k)` system and asymptotic mean growth rate `\mu`.
-/

public section
noncomputable section

namespace Papers.arxiv_2312_05785

/-! ## Section V.1: Mutation-Count Master ODEs and Regular Moments -/

/-- Master ODE `\partial_t h_m` for the fraction of high-affinity cells with `m` mutations
(Section V, line 465). -/
@[expose] def mutantHDot (p : SelectionParams) (h h_m h_prev l_prev n N : ℝ) : ℝ :=
  (1 - p.rhoH) * (h_m * p.rB * normBirth p.rB h n N) +
    p.alphaH * (h_prev * p.rB * normBirth p.rB h n N) +
    p.betaL * (l_prev * normBirth p.rB h n N) -
    (h_m / p.rD) * normDeath p.rD h n N

/-- Master ODE `\partial_t \ell_m` for the fraction of low-affinity cells with `m` mutations
(Section V, line 467). -/
@[expose] def mutantLDot (p : SelectionParams) (h l_m l_prev h_prev n N : ℝ) : ℝ :=
  (1 - p.rhoL) * (l_m * normBirth p.rB h n N) +
    p.alphaL * (l_prev * normBirth p.rB h n N) +
    p.betaH * (h_prev * p.rB * normBirth p.rB h n N) -
    l_m * normDeath p.rD h n N

theorem mutantHDot_def (p : SelectionParams) (h h_m h_prev l_prev n N : ℝ) :
    mutantHDot p h h_m h_prev l_prev n N =
      (1 - p.rhoH) * (h_m * p.rB * normBirth p.rB h n N) +
        p.alphaH * (h_prev * p.rB * normBirth p.rB h n N) +
        p.betaL * (l_prev * normBirth p.rB h n N) -
        (h_m / p.rD) * normDeath p.rD h n N := rfl

theorem mutantLDot_def (p : SelectionParams) (h l_m l_prev h_prev n N : ℝ) :
    mutantLDot p h l_m l_prev h_prev n N =
      (1 - p.rhoL) * (l_m * normBirth p.rB h n N) +
        p.alphaL * (l_prev * normBirth p.rB h n N) +
        p.betaH * (h_prev * p.rB * normBirth p.rB h n N) -
        l_m * normDeath p.rD h n N := rfl

theorem twoDaughter_mutantHDot_eq_mutantHDot (q : TwoDaughterParams)
    (h h_m h_prev l_prev n N : ℝ) :
    twoDaughterMutantHDot q h h_m h_prev l_prev n N =
      mutantHDot q.toSelectionParams h h_m h_prev l_prev n N :=
  twoDaughter_mutantHDot_eq q h h_m h_prev l_prev n N

theorem twoDaughter_mutantLDot_eq_mutantLDot (q : TwoDaughterParams)
    (h l_m l_prev h_prev n N : ℝ) :
    twoDaughterMutantLDot q h l_m l_prev h_prev n N =
      mutantLDot q.toSelectionParams h l_m l_prev h_prev n N :=
  twoDaughter_mutantLDot_eq q h l_m l_prev h_prev n N

/-- Index-shift binomial identity for `m^k a_{m-1}` with `a_{-1} = 0` (Section V, line 479). -/
theorem sum_mul_pow_shift (a : ℕ → ℝ) (M k : ℕ) :
    ∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ k * (if m = 0 then 0 else a (m - 1)) =
      ∑ j ∈ Finset.range M,
        ((j : ℝ) ^ k + ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * (j : ℝ) ^ w) * a j := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, ↓reduceIte, mul_zero, add_zero, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_pow, Finset.sum_range_succ]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
  have hcomm :
      ∑ w ∈ Finset.range k, (j : ℝ) ^ w * (Nat.choose k w : ℝ) =
        ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * (j : ℝ) ^ w :=
    Finset.sum_congr rfl fun w _ ↦ mul_comm _ _
  rw [hcomm]
  ring

private lemma sum_range_eq_succ_of_eq_zero (f : ℕ → ℝ) (M : ℕ) (hM : f M = 0) (w : ℕ) :
    ∑ j ∈ Finset.range M, (j : ℝ) ^ w * f j =
      ∑ j ∈ Finset.range (M + 1), (j : ℝ) ^ w * f j := by
  rw [Finset.sum_range_succ, hM, mul_zero, add_zero]

/-- Regular `k`-th moment ODE `\partial_t \mathcal{H}_k` for high-affinity cells
(`\eqref{mHdot}`, line 474). -/
@[expose] def momentHDot (p : SelectionParams) (h n N : ℝ) (H L : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((1 - p.betaH) * p.rB * normBirth p.rB h n N - normDeath p.rD h n N / p.rD) * H k +
    p.betaL * normBirth p.rB h n N * L k +
    ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) *
      (p.rB * p.alphaH * normBirth p.rB h n N * H w + p.betaL * normBirth p.rB h n N * L w)

/-- Regular `k`-th moment ODE `\partial_t \mathcal{L}_k` for low-affinity cells
(`\eqref{mLdot}`, line 476). -/
@[expose] def momentLDot (p : SelectionParams) (h n N : ℝ) (H L : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((1 - p.betaL) * normBirth p.rB h n N - normDeath p.rD h n N) * L k +
    p.rB * p.betaH * normBirth p.rB h n N * H k +
    ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) *
      (p.rB * p.betaH * normBirth p.rB h n N * H w + p.alphaL * normBirth p.rB h n N * L w)

theorem momentHDot_def (p : SelectionParams) (h n N : ℝ) (H L : ℕ → ℝ) (k : ℕ) :
    momentHDot p h n N H L k =
      ((1 - p.betaH) * p.rB * normBirth p.rB h n N - normDeath p.rD h n N / p.rD) * H k +
        p.betaL * normBirth p.rB h n N * L k +
        ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) *
          (p.rB * p.alphaH * normBirth p.rB h n N * H w +
            p.betaL * normBirth p.rB h n N * L w) := rfl

theorem momentLDot_def (p : SelectionParams) (h n N : ℝ) (H L : ℕ → ℝ) (k : ℕ) :
    momentLDot p h n N H L k =
      ((1 - p.betaL) * normBirth p.rB h n N - normDeath p.rD h n N) * L k +
        p.rB * p.betaH * normBirth p.rB h n N * H k +
        ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) *
          (p.rB * p.betaH * normBirth p.rB h n N * H w +
            p.alphaL * normBirth p.rB h n N * L w) := rfl

private lemma sum_mul_pow_shift_of_eq_zero (a : ℕ → ℝ) (M k : ℕ) (hM : a M = 0) :
    ∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ k * (if m = 0 then 0 else a (m - 1)) =
      (∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ k * a m) +
        ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) *
          (∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ w * a m) := by
  rw [sum_mul_pow_shift a M k]
  simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  rw [sum_range_eq_succ_of_eq_zero a M hM k, Finset.sum_comm]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun w _ ↦ ?_)
  rw [← Finset.mul_sum, sum_range_eq_succ_of_eq_zero a M hM w]

/-- Derivation of `\partial_t \mathcal{H}_k` (`\eqref{mHdot}`) from the master ODEs
`\partial_t h_m` for distributions supported below `M` (`h_M = \ell_M = 0`). -/
theorem sum_mutantHDot_eq_momentHDot (p : SelectionParams) (h n N : ℝ)
    (h_m l_m : ℕ → ℝ) (M k : ℕ) (hM : h_m M = 0) (lM : l_m M = 0) :
    ∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ k *
        mutantHDot p h (h_m m) (if m = 0 then 0 else h_m (m - 1))
          (if m = 0 then 0 else l_m (m - 1)) n N =
      momentHDot p h n N
        (fun w ↦ ∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ w * h_m m)
        (fun w ↦ ∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ w * l_m m) k := by
  set zB := normBirth p.rB h n N
  set zD := normDeath p.rD h n N
  set H : ℕ → ℝ := fun w ↦ ∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ w * h_m m
  set L : ℕ → ℝ := fun w ↦ ∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ w * l_m m
  have h_expand :
      ∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ k *
          mutantHDot p h (h_m m) (if m = 0 then 0 else h_m (m - 1))
            (if m = 0 then 0 else l_m (m - 1)) n N =
        ((1 - p.rhoH) * p.rB * zB - zD / p.rD) * H k +
          p.alphaH * p.rB * zB *
            (∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ k * (if m = 0 then 0 else h_m (m - 1))) +
          p.betaL * zB *
            (∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ k * (if m = 0 then 0 else l_m (m - 1))) := by
    simp only [mutantHDot_def, zB, zD, H, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [h_expand, sum_mul_pow_shift_of_eq_zero h_m M k hM,
    sum_mul_pow_shift_of_eq_zero l_m M k lM, momentHDot_def, SelectionParams.rhoH_def]
  change ((1 - (p.alphaH + p.betaH)) * p.rB * zB - zD / p.rD) * H k +
      p.alphaH * p.rB * zB * (H k + ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * H w) +
      p.betaL * zB * (L k + ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * L w) =
    ((1 - p.betaH) * p.rB * zB - zD / p.rD) * H k + p.betaL * zB * L k +
      ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) *
        (p.rB * p.alphaH * zB * H w + p.betaL * zB * L w)
  simp only [mul_add, Finset.mul_sum]
  have h_sum_eq :
      ∑ w ∈ Finset.range k, p.alphaH * p.rB * zB * ((Nat.choose k w : ℝ) * H w) +
          ∑ w ∈ Finset.range k, p.betaL * zB * ((Nat.choose k w : ℝ) * L w) =
        ∑ w ∈ Finset.range k,
          ((Nat.choose k w : ℝ) * (p.rB * p.alphaH * zB * H w) +
            (Nat.choose k w : ℝ) * (p.betaL * zB * L w)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  linarith [h_sum_eq,
    show ((1 - (p.alphaH + p.betaH)) * p.rB * zB - zD / p.rD) * H k +
        p.alphaH * p.rB * zB * H k =
      ((1 - p.betaH) * p.rB * zB - zD / p.rD) * H k by ring]

/-- Derivation of `\partial_t \mathcal{L}_k` (`\eqref{mLdot}`) from the master ODEs
`\partial_t \ell_m` for distributions supported below `M` (`h_M = \ell_M = 0`). -/
theorem sum_mutantLDot_eq_momentLDot (p : SelectionParams) (h n N : ℝ)
    (h_m l_m : ℕ → ℝ) (M k : ℕ) (hM : h_m M = 0) (lM : l_m M = 0) :
    ∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ k *
        mutantLDot p h (l_m m) (if m = 0 then 0 else l_m (m - 1))
          (if m = 0 then 0 else h_m (m - 1)) n N =
      momentLDot p h n N
        (fun w ↦ ∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ w * h_m m)
        (fun w ↦ ∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ w * l_m m) k := by
  set zB := normBirth p.rB h n N
  set zD := normDeath p.rD h n N
  set H : ℕ → ℝ := fun w ↦ ∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ w * h_m m
  set L : ℕ → ℝ := fun w ↦ ∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ w * l_m m
  have h_expand :
      ∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ k *
          mutantLDot p h (l_m m) (if m = 0 then 0 else l_m (m - 1))
            (if m = 0 then 0 else h_m (m - 1)) n N =
        ((1 - p.rhoL) * zB - zD) * L k +
          p.alphaL * zB *
            (∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ k * (if m = 0 then 0 else l_m (m - 1))) +
          p.betaH * p.rB * zB *
            (∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ k * (if m = 0 then 0 else h_m (m - 1))) := by
    simp only [mutantLDot_def, zB, zD, L, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [h_expand, sum_mul_pow_shift_of_eq_zero h_m M k hM,
    sum_mul_pow_shift_of_eq_zero l_m M k lM, momentLDot_def, SelectionParams.rhoL_def]
  change ((1 - (p.alphaL + p.betaL)) * zB - zD) * L k +
      p.alphaL * zB * (L k + ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * L w) +
      p.betaH * p.rB * zB * (H k + ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * H w) =
    ((1 - p.betaL) * zB - zD) * L k + p.rB * p.betaH * zB * H k +
      ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) *
        (p.rB * p.betaH * zB * H w + p.alphaL * zB * L w)
  simp only [mul_add, Finset.mul_sum]
  have h_sum_eq :
      ∑ w ∈ Finset.range k, p.alphaL * zB * ((Nat.choose k w : ℝ) * L w) +
          ∑ w ∈ Finset.range k, p.betaH * p.rB * zB * ((Nat.choose k w : ℝ) * H w) =
        ∑ w ∈ Finset.range k,
          ((Nat.choose k w : ℝ) * (p.rB * p.betaH * zB * H w) +
            (Nat.choose k w : ℝ) * (p.alphaL * zB * L w)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  linarith [h_sum_eq,
    show ((1 - (p.alphaL + p.betaL)) * zB - zD) * L k + p.alphaL * zB * L k =
      ((1 - p.betaL) * zB - zD) * L k by ring]

/-- Neutral specialization (`r_B = r_D = 1`) of `\partial_t \mathcal{H}_k` at carrying capacity
`n = N` (`\eqref{mHdot1}`, line 948). -/
theorem momentHDot_neutral_at_cap (p : SelectionParams) (hrB : p.rB = 1) (hrD : p.rD = 1)
    (h : ℝ) {N : ℝ} (hN : 0 < N) (H L : ℕ → ℝ) (k : ℕ) :
    momentHDot p h N N H L k =
      (1 / 2) * (-p.betaH * H k + p.betaL * L k +
        ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * (p.alphaH * H w + p.betaL * L w)) := by
  rw [momentHDot_def, hrB, hrD, normBirth_at_cap hN, normDeath_at_cap hN]
  have h1 : (1 : ℝ) * h + (1 - h) = 1 := by ring
  have h2 : h / (1 : ℝ) + (1 - h) = 1 := by ring
  rw [h1, h2, div_one, div_one, mul_add, Finset.mul_sum]
  have hsum :
      ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * (1 * p.alphaH * (1 / 2) * H w +
          p.betaL * (1 / 2) * L w) =
        ∑ w ∈ Finset.range k,
          (1 / 2) * ((Nat.choose k w : ℝ) * (p.alphaH * H w + p.betaL * L w)) :=
    Finset.sum_congr rfl fun w _ ↦ by ring
  rw [hsum]
  ring

/-- Neutral specialization (`r_B = r_D = 1`) of `\partial_t \mathcal{L}_k` at carrying capacity
`n = N` (`\eqref{mLdot1}`, line 949). -/
theorem momentLDot_neutral_at_cap (p : SelectionParams) (hrB : p.rB = 1) (hrD : p.rD = 1)
    (h : ℝ) {N : ℝ} (hN : 0 < N) (H L : ℕ → ℝ) (k : ℕ) :
    momentLDot p h N N H L k =
      (1 / 2) * (-p.betaL * L k + p.betaH * H k +
        ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * (p.betaH * H w + p.alphaL * L w)) := by
  rw [momentLDot_def, hrB, hrD, normBirth_at_cap hN, normDeath_at_cap hN]
  have h1 : (1 : ℝ) * h + (1 - h) = 1 := by ring
  have h2 : h / (1 : ℝ) + (1 - h) = 1 := by ring
  rw [h1, h2, div_one, mul_add, Finset.mul_sum]
  have hsum :
      ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * (1 * p.betaH * (1 / 2) * H w +
          p.alphaL * (1 / 2) * L w) =
        ∑ w ∈ Finset.range k,
          (1 / 2) * ((Nat.choose k w : ℝ) * (p.betaH * H w + p.alphaL * L w)) :=
    Finset.sum_congr rfl fun w _ ↦ by ring
  rw [hsum]
  ring

/-! ## Appendix C: Matrix Exponential Formulation -/

/-- Diagonal `2 × 2` block `J_D` in the vectorized third-order moment ODE (Appendix C,
line 875). -/
@[expose] def matrixJD (p : SelectionParams) (h n N : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => p.rB * normBirth p.rB h n N * (1 - p.betaH) - normDeath p.rD h n N / p.rD
    | 0, 1 => p.betaL * normBirth p.rB h n N
    | 1, 0 => p.rB * normBirth p.rB h n N * p.betaH
    | _, _ => normBirth p.rB h n N * (1 - p.betaL) - normDeath p.rD h n N

/-- Subdiagonal `2 × 2` coupling block `J_S` in the vectorized third-order moment ODE
(Appendix C, line 883). -/
@[expose] def matrixJS (p : SelectionParams) (h n N : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => p.rB * p.alphaH * normBirth p.rB h n N
    | 0, 1 => p.betaL * normBirth p.rB h n N
    | 1, 0 => p.rB * normBirth p.rB h n N * p.betaH
    | _, _ => p.alphaL * normBirth p.rB h n N

/-- Block lower-triangular `6 × 6` dynamical matrix `J` for `(\mathcal{H}_1, \mathcal{L}_1,
\mathcal{H}_2, \mathcal{L}_2, \mathcal{H}_3, \mathcal{L}_3)^T` (Appendix C, line 866). -/
@[expose] def matrixJ (p : SelectionParams) (h n N : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    let bi : Fin 2 := ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩
    let bj : Fin 2 := ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
    if i.1 / 2 < j.1 / 2 then 0
    else if i.1 / 2 = j.1 / 2 then matrixJD p h n N bi bj
    else if i.1 / 2 = 1 ∧ j.1 / 2 = 0 then 2 * matrixJS p h n N bi bj
    else 3 * matrixJS p h n N bi bj

theorem matrixJD_def (p : SelectionParams) (h n N : ℝ) :
    matrixJD p h n N = Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => p.rB * normBirth p.rB h n N * (1 - p.betaH) - normDeath p.rD h n N / p.rD
      | 0, 1 => p.betaL * normBirth p.rB h n N
      | 1, 0 => p.rB * normBirth p.rB h n N * p.betaH
      | _, _ => normBirth p.rB h n N * (1 - p.betaL) - normDeath p.rD h n N := rfl

theorem matrixJS_def (p : SelectionParams) (h n N : ℝ) :
    matrixJS p h n N = Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => p.rB * p.alphaH * normBirth p.rB h n N
      | 0, 1 => p.betaL * normBirth p.rB h n N
      | 1, 0 => p.rB * normBirth p.rB h n N * p.betaH
      | _, _ => p.alphaL * normBirth p.rB h n N := rfl

theorem matrixJ_def (p : SelectionParams) (h n N : ℝ) :
    matrixJ p h n N = Matrix.of fun i j ↦
      let bi : Fin 2 := ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩
      let bj : Fin 2 := ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
      if i.1 / 2 < j.1 / 2 then 0
      else if i.1 / 2 = j.1 / 2 then matrixJD p h n N bi bj
      else if i.1 / 2 = 1 ∧ j.1 / 2 = 0 then 2 * matrixJS p h n N bi bj
      else 3 * matrixJS p h n N bi bj := rfl

/-- Explicit expansion of `\det(J_D)` (Appendix C, line 897). -/
theorem det_matrixJD_eq (p : SelectionParams) (h n N : ℝ) :
    let zB := normBirth p.rB h n N
    let zD := normDeath p.rD h n N
    (matrixJD p h n N).det =
      p.rB * zB ^ 2 * (1 - p.betaH) * (1 - p.betaL) -
        p.rB * zB * zD * (1 - p.betaH) -
        zB * zD * (1 - p.betaL) / p.rD +
        zD ^ 2 / p.rD -
        p.rB * p.betaH * p.betaL * zB ^ 2 := by
  dsimp only
  rw [matrixJD_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one]
  ring

/-- Factorization `\det(J_D) = 2 (r_D^{-1} - r_B) Z_B Z_D \partial_t h` at population carrying
capacity `n = N` (Appendix C, line 917). -/
theorem det_matrixJD_at_cap (p : SelectionParams) {h N : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hN : 0 < N) :
    (matrixJD p h N N).det =
      2 * (p.rD⁻¹ - p.rB) * normBirth p.rB h N N * normDeath p.rD h N N * hDot p h N N := by
  rw [det_matrixJD_eq, hDot_def, normBirth_at_cap hN, normDeath_at_cap hN]
  have hrD_ne : p.rD ≠ 0 := ne_of_gt p.rD_pos
  have hdenB_ne : p.rB * h + (1 - h) ≠ 0 :=
    ne_of_gt (rB_mul_h_add_one_sub_h_pos p.rB_pos hh0 hh1)
  have hdenD_pos := h_div_rD_add_one_sub_h_pos p.rD_pos hh0 hh1
  have hdenD_eq : h / p.rD + (1 - h) = (h + p.rD * (1 - h)) / p.rD := by field_simp
  have hdenD_num : h + p.rD * (1 - h) ≠ 0 := by
    rw [hdenD_eq] at hdenD_pos
    exact left_ne_zero_of_mul (ne_of_gt hdenD_pos)
  rw [hdenD_eq]
  set d := h + p.rD * (1 - h)
  field_simp
  ring

/-- Determinant of the `6 × 6` block lower-triangular matrix `J` equals `\det(J_D)^3`
(Appendix C, line 895). -/
theorem det_matrixJ_eq (p : SelectionParams) (h n N : ℝ) :
    (matrixJ p h n N).det = ((matrixJD p h n N).det) ^ 3 := by
  let e₁ : Fin 4 ⊕ Fin 2 ≃ Fin 6 := finSumFinEquiv
  let e₂ : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let J₄ : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j ↦
      let bi : Fin 2 := ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩
      let bj : Fin 2 := ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
      if i.1 / 2 < j.1 / 2 then 0
      else if i.1 / 2 = j.1 / 2 then matrixJD p h n N bi bj
      else 2 * matrixJS p h n N bi bj
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ 2 * matrixJS p h n N i j
  let C₂ : Matrix (Fin 2) (Fin 4) ℝ :=
    Matrix.of fun i j ↦ 3 * matrixJS p h n N i ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
  have hre₁ : (matrixJ p h n N).reindex e₁.symm e₁.symm =
      Matrix.fromBlocks J₄ 0 C₂ (matrixJD p h n N) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e₁, J₄, C₂, matrixJ_def, Matrix.fromBlocks, finSumFinEquiv]
  have hre₂ : J₄.reindex e₂.symm e₂.symm =
      Matrix.fromBlocks (matrixJD p h n N) 0 S₂ (matrixJD p h n N) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e₂, J₄, S₂, Matrix.fromBlocks, finSumFinEquiv]
  rw [← Matrix.det_reindex_self e₁.symm (matrixJ p h n N), hre₁,
    Matrix.det_fromBlocks_zero₁₂, ← Matrix.det_reindex_self e₂.symm J₄, hre₂,
    Matrix.det_fromBlocks_zero₁₂]
  ring

/-- Singular Jacobian degeneracy `\det(J) = 0` at phenotypic steady state `h = h(r_B, r_D)`
and carrying capacity `n = N` (Appendix C, line 919). -/
theorem det_matrixJ_steadyState (p : SelectionParams) {N : ℝ} (hN : 0 < N) :
    (matrixJ p (steadyStateH p) N N).det = 0 := by
  have hh := steadyStateH_mem_Ioo p
  rw [det_matrixJ_eq, det_matrixJD_at_cap p (le_of_lt hh.1) (le_of_lt hh.2) hN,
    hDot_at_cap_eq p (steadyStateH p) hN, steadyStateH_is_steadyState p]
  ring

/-- Constant forcing vector `\vec{v}` in `\partial_t \vec{m} = J \vec{m} + \vec{v}`
(Appendix C, line 864). -/
@[expose] def vecV (p : SelectionParams) (h n N H0 L0 : ℝ) : Fin 6 → ℝ :=
  fun i ↦
    if i.1 % 2 = 0 then
      p.rB * p.alphaH * normBirth p.rB h n N * H0 + p.betaL * normBirth p.rB h n N * L0
    else
      p.rB * p.betaH * normBirth p.rB h n N * H0 + p.alphaL * normBirth p.rB h n N * L0

theorem vecV_def (p : SelectionParams) (h n N H0 L0 : ℝ) :
    vecV p h n N H0 L0 = fun i ↦
      if i.1 % 2 = 0 then
        p.rB * p.alphaH * normBirth p.rB h n N * H0 + p.betaL * normBirth p.rB h n N * L0
      else
        p.rB * p.betaH * normBirth p.rB h n N * H0 + p.alphaL * normBirth p.rB h n N * L0 := rfl

/-- Vectorized identity `J \vec{m} + \vec{v} = \partial_t \vec{m}` matching the first three
pairs of regular moment ODEs (`\eqref{mHdot}`, `\eqref{mLdot}`) (Appendix C, line 862). -/
theorem matrixJ_mulVec_add_vecV_eq (p : SelectionParams) (h n N : ℝ) (H L : ℕ → ℝ) :
    (matrixJ p h n N).mulVec ![H 1, L 1, H 2, L 2, H 3, L 3] + vecV p h n N (H 0) (L 0) =
      ![momentHDot p h n N H L 1, momentLDot p h n N H L 1,
        momentHDot p h n N H L 2, momentLDot p h n N H L 2,
        momentHDot p h n N H L 3, momentLDot p h n N H L 3] := by
  ext i
  fin_cases i <;>
    simp [Matrix.vecHead, Matrix.vecTail, matrixJ_def, matrixJD_def, matrixJS_def, vecV_def,
      momentHDot_def, momentLDot_def, Finset.sum_range_succ, Nat.choose] <;>
    ring

/-- At carrying capacity `n = N > 0` and `0 ≤ h ≤ 1`, `J` is singular iff selection is neutral
(`r_B = r_D = 1`) or `h` is at phenotypic steady state (`\partial_t h = 0`) (Appendix C). -/
theorem det_matrixJ_eq_zero_iff_at_cap (p : SelectionParams) {h N : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hN : 0 < N) :
    (matrixJ p h N N).det = 0 ↔ (p.rB = 1 ∧ p.rD = 1) ∨ hDot p h N N = 0 := by
  rw [det_matrixJ_eq, pow_eq_zero_iff (by norm_num), det_matrixJD_at_cap p hh0 hh1 hN]
  have hzB : 0 < normBirth p.rB h N N := by
    rw [normBirth_at_cap hN]
    have := rB_mul_h_add_one_sub_h_pos p.rB_pos hh0 hh1
    positivity
  have hzD : 0 < normDeath p.rD h N N := by
    rw [normDeath_at_cap hN]
    have := h_div_rD_add_one_sub_h_pos p.rD_pos hh0 hh1
    positivity
  have hfac_ne : 2 * (p.rD⁻¹ - p.rB) * normBirth p.rB h N N * normDeath p.rD h N N = 0 ↔
      p.rB = 1 ∧ p.rD = 1 := by
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, ne_of_gt hzB, ne_of_gt hzD, or_false, false_or]
    constructor
    · intro hsub
      have hmul : p.rB * p.rD = 1 := by
        have hrD_ne : p.rD ≠ 0 := ne_of_gt p.rD_pos
        have heq : p.rD⁻¹ = p.rB := sub_eq_zero.mp hsub
        calc p.rB * p.rD = p.rD⁻¹ * p.rD := by rw [heq]
          _ = 1 := inv_mul_cancel₀ hrD_ne
      have hrB1 : p.rB = 1 := by nlinarith [p.rB_ge_one, p.rD_ge_one]
      have hrD1 : p.rD = 1 := by nlinarith [p.rB_ge_one, p.rD_ge_one]
      exact ⟨hrB1, hrD1⟩
    · rintro ⟨hrB1, hrD1⟩
      rw [hrB1, hrD1, inv_one, sub_self]
  rw [mul_eq_zero, hfac_ne]

/-- Exact matrix exponential solution `\vec{m}(t) = e^{J t} (\vec{m}(0) + J^{-1}\vec{v}) -
J^{-1}\vec{v}` of `\partial_t \vec{m} = J \vec{m} + \vec{v}` whenever `\det(J) \ne 0`
(Appendix C, line 891). -/
theorem matrixJ_exp_sol_hasDerivAt (p : SelectionParams) (h n N H0 L0 : ℝ) (m₀ : Fin 6 → ℝ)
    (hdet : (matrixJ p h n N).det ≠ 0) :
    let J := matrixJ p h n N
    let v := vecV p h n N H0 L0
    let invV := J⁻¹.mulVec v
    let m : ℝ → Fin 6 → ℝ := fun t ↦ (NormedSpace.exp (t • J)).mulVec (m₀ + invV) - invV
    m 0 = m₀ ∧ ∀ t : ℝ, HasDerivAt m (J.mulVec (m t) + v) t := by
  intro J v invV m
  have hJ_unit : IsUnit J.det := isUnit_iff_ne_zero.mpr hdet
  have hJJinv : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJ_unit
  refine ⟨?_, ?_⟩
  · dsimp only [m]
    simp [NormedSpace.exp_zero]
  · intro t
    have hexp := Matrix.hasDerivAt_exp_smul_mulVec J (m₀ + invV) t
    have hconst : HasDerivAt (fun _ : ℝ ↦ invV) 0 t := hasDerivAt_const t _
    convert hexp.sub hconst using 1
    dsimp only [m]
    rw [sub_zero, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    dsimp only [invV]
    rw [Matrix.mulVec_mulVec, hJJinv, Matrix.one_mulVec, sub_add_cancel]

/-! ## Section V.2: Change of Variables `(\mathcal{M}_k, \mathcal{S}_k)` and Prefactors -/

/-- Steady-state birth normalization `Z_B` evaluated at `h = steadyStateH p` and `n = N = 1`. -/
@[expose] def ssZB (p : SelectionParams) : ℝ := normBirth p.rB (steadyStateH p) 1 1

/-- Steady-state odds ratio `g = g(r_B r_D)`. -/
@[expose] def ssG (p : SelectionParams) : ℝ := gRatio p.betaH p.betaL (p.rB * p.rD)

theorem ssZB_def (p : SelectionParams) : ssZB p = normBirth p.rB (steadyStateH p) 1 1 := rfl
theorem ssG_def (p : SelectionParams) : ssG p = gRatio p.betaH p.betaL (p.rB * p.rD) := rfl

theorem ssZB_pos (p : SelectionParams) : 0 < ssZB p := by
  have hh := steadyStateH_mem_Ioo p
  rw [ssZB_def, normBirth_at_cap zero_lt_one]
  have hden := rB_mul_h_add_one_sub_h_pos p.rB_pos (le_of_lt hh.1) (le_of_lt hh.2)
  positivity

/-- Positivity `0 < g(r_B r_D)` of the steady-state odds ratio. -/
theorem ssG_pos (p : SelectionParams) : 0 < ssG p :=
  gRatio_pos p.betaH_pos p.betaL_pos (mul_pos p.rB_pos p.rD_pos)

/-- Overall population `k`-th mutation moment `\mathcal{M}_k = \mathcal{H}_k + \mathcal{L}_k`
(`\eqref{eq_Mdef_main}`, line 488). -/
@[expose] def momentTotal (H L : ℕ → ℝ) (k : ℕ) : ℝ := H k + L k

/-- Auxiliary decoupled `k`-th mutation moment `\mathcal{S}_k` (`\eqref{eq_Sdef_main}`,
line 489). -/
@[expose] def momentAux (p : SelectionParams) (H L : ℕ → ℝ) (k : ℕ) : ℝ :=
  (p.rB * ssZB p * p.betaH / (1 - steadyStateH p)) * H k +
    (ssZB p * p.betaL / steadyStateH p) * L k

theorem momentTotal_def (H L : ℕ → ℝ) (k : ℕ) : momentTotal H L k = H k + L k := rfl

theorem momentAux_def (p : SelectionParams) (H L : ℕ → ℝ) (k : ℕ) :
    momentAux p H L k =
      (p.rB * ssZB p * p.betaH / (1 - steadyStateH p)) * H k +
        (ssZB p * p.betaL / steadyStateH p) * L k := rfl

/-- Relaxation rate `\tau = Z_B (\beta_H / g + \beta_L r_B g)` (Section V, line 509). -/
@[expose] def tau (p : SelectionParams) : ℝ :=
  ssZB p * (p.betaH / ssG p + p.betaL * p.rB * ssG p)

/-- Coupling prefactor `M_M` in `\partial_t \mathcal{M}_k` (Section V, line 499). -/
@[expose] def coeffMM (p : SelectionParams) : ℝ :=
  ssZB p * ((p.rhoL * p.betaH - p.rB * p.rhoH * p.betaL * ssG p) /
    (p.betaH - p.betaL * ssG p))

/-- Coupling prefactor `M_S` in `\partial_t \mathcal{M}_k` (Section V, line 500). -/
@[expose] def coeffMS (p : SelectionParams) : ℝ :=
  (p.rB * p.rhoH - p.rhoL) /
    (p.rB * p.betaH / (1 - steadyStateH p) - p.betaL / steadyStateH p)

/-- Coupling prefactor `S_M` in `\partial_t \mathcal{S}_k` (Section V, line 504). -/
@[expose] def coeffSM (p : SelectionParams) : ℝ :=
  (p.rB * (ssZB p) ^ 2 * p.betaH * p.betaL /
      (p.rB * p.betaH * steadyStateH p - p.betaL * (1 - steadyStateH p))) *
    (p.betaH / ssG p - p.rB * p.betaL * ssG p + p.alphaL - p.rB * p.alphaH)

/-- Coupling prefactor `S_S` in `\partial_t \mathcal{S}_k` (Section V, line 505). -/
@[expose] def coeffSS (p : SelectionParams) : ℝ :=
  ssZB p * ((p.rB * p.betaH * p.alphaH + p.betaH * p.betaL * (p.rB * ssG p - 1) -
      p.alphaL * p.betaL * ssG p) /
    (p.betaH - ssG p * p.betaL))

/-- Asymptotic mean mutation accumulation rate `\mu = S_M / \tau + S_S` (Section V, line 542). -/
@[expose] def mu (p : SelectionParams) : ℝ :=
  coeffSM p / tau p + coeffSS p

theorem tau_def (p : SelectionParams) :
    tau p = ssZB p * (p.betaH / ssG p + p.betaL * p.rB * ssG p) := rfl

theorem coeffMM_def (p : SelectionParams) :
    coeffMM p = ssZB p * ((p.rhoL * p.betaH - p.rB * p.rhoH * p.betaL * ssG p) /
      (p.betaH - p.betaL * ssG p)) := rfl

theorem coeffMS_def (p : SelectionParams) :
    coeffMS p = (p.rB * p.rhoH - p.rhoL) /
      (p.rB * p.betaH / (1 - steadyStateH p) - p.betaL / steadyStateH p) := rfl

theorem coeffSM_def (p : SelectionParams) :
    coeffSM p = (p.rB * (ssZB p) ^ 2 * p.betaH * p.betaL /
        (p.rB * p.betaH * steadyStateH p - p.betaL * (1 - steadyStateH p))) *
      (p.betaH / ssG p - p.rB * p.betaL * ssG p + p.alphaL - p.rB * p.alphaH) := rfl

theorem coeffSS_def (p : SelectionParams) :
    coeffSS p = ssZB p * ((p.rB * p.betaH * p.alphaH + p.betaH * p.betaL * (p.rB * ssG p - 1) -
        p.alphaL * p.betaL * ssG p) /
      (p.betaH - ssG p * p.betaL)) := rfl

theorem mu_def (p : SelectionParams) : mu p = coeffSM p / tau p + coeffSS p := rfl

theorem tau_pos (p : SelectionParams) : 0 < tau p := by
  rw [tau_def]
  have hz := ssZB_pos p
  have hg := ssG_pos p
  have hH := p.betaH_pos
  have hL := p.betaL_pos
  have hrB := p.rB_pos
  positivity

/-- Positivity of `\beta_H - \beta_L g(r_B r_D)` under non-neutral selection `r_B r_D > 1`
(Appendix D, line 1000). -/
theorem betaH_sub_betaL_mul_ssG_pos (p : SelectionParams) (hsel : 1 < p.rB * p.rD) :
    0 < p.betaH - p.betaL * ssG p := by
  have hlt := gRatio_lt_of_one_lt p.betaH_pos p.betaH_lt_one p.betaL_pos hsel
  rw [← ssG_def] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt p.betaL_pos
  have hL_ne : p.betaL ≠ 0 := ne_of_gt p.betaL_pos
  have heq : p.betaL * (p.betaH / p.betaL) = p.betaH := by field_simp
  linarith

private lemma steadyStateH_one_sub_eq (p : SelectionParams) :
    1 - steadyStateH p = p.rB * ssG p / (1 + p.rB * ssG p) := by
  rw [steadyStateH_def, ← ssG_def]
  have hrB := p.rB_pos; have hg := ssG_pos p
  have h1 : 1 + p.rB * ssG p ≠ 0 := by positivity
  field_simp; ring

private lemma ssZB_eq_ssG (p : SelectionParams) :
    ssZB p = (1 + p.rB * ssG p) / (2 * p.rB * (1 + ssG p)) := by
  rw [ssZB_def, normBirth_at_cap zero_lt_one, steadyStateH_one_sub_eq, steadyStateH_def, ← ssG_def]
  have hrB := p.rB_pos; have hg := ssG_pos p
  have hrB_ne : p.rB ≠ 0 := ne_of_gt hrB
  have h1 : 1 + p.rB * ssG p ≠ 0 := by positivity
  have h2 : 1 + ssG p ≠ 0 := by positivity
  have h3 : p.rB * (1 / (1 + p.rB * ssG p)) + p.rB * ssG p / (1 + p.rB * ssG p) ≠ 0 := by
    have heq : p.rB * (1 / (1 + p.rB * ssG p)) + p.rB * ssG p / (1 + p.rB * ssG p) =
        p.rB * (1 + ssG p) / (1 + p.rB * ssG p) := by field_simp
    rw [heq]; positivity
  field_simp

private lemma steadyState_normDeath_eq_ssG (p : SelectionParams) :
    normDeath p.rD (steadyStateH p) 1 1 =
      p.rB * p.rD * (1 - p.betaH + p.betaL * ssG p) * ssZB p := by
  rw [normDeath_at_cap zero_lt_one, ssZB_eq_ssG, steadyStateH_one_sub_eq, steadyStateH_def,
    ← ssG_def]
  have hrB := p.rB_pos; have hrD := p.rD_pos; have hg := ssG_pos p
  have hrB_ne : p.rB ≠ 0 := ne_of_gt hrB; have hrD_ne : p.rD ≠ 0 := ne_of_gt hrD
  have h1 : 1 + p.rB * ssG p ≠ 0 := by positivity
  have h2 : 1 + ssG p ≠ 0 := by positivity
  have h3 : 1 + p.rB * p.rD * ssG p ≠ 0 := by positivity
  have hq := gRatio_quad p.betaH_pos p.betaL_pos (mul_pos hrB hrD)
  rw [← ssG_def] at hq
  have hden : 1 / (1 + p.rB * ssG p) / p.rD + p.rB * ssG p / (1 + p.rB * ssG p) ≠ 0 := by
    have heq : 1 / (1 + p.rB * ssG p) / p.rD + p.rB * ssG p / (1 + p.rB * ssG p) =
        (1 + p.rB * p.rD * ssG p) / (p.rD * (1 + p.rB * ssG p)) := by field_simp
    rw [heq]; positivity
  field_simp
  linarith [hq, show (1 + p.rB * ssG p * p.rD) * (1 - p.betaH + ssG p * p.betaL) - (1 + ssG p) =
    (p.betaL * (p.rB * p.rD)) * (ssG p) ^ 2 +
      ((p.rB * p.rD) * (1 - p.betaH) + p.betaL - 1) * ssG p - p.betaH by ring]

private lemma coeffH_eq_ssG (p : SelectionParams) :
    p.rB * ssZB p * p.betaH / (1 - steadyStateH p) =
      ssZB p * p.betaH * (1 + p.rB * ssG p) / ssG p := by
  rw [steadyStateH_one_sub_eq]
  have hrB := p.rB_pos; have hg := ssG_pos p
  have hrB_ne : p.rB ≠ 0 := ne_of_gt hrB; have hg_ne : ssG p ≠ 0 := ne_of_gt hg
  have h1 : 1 + p.rB * ssG p ≠ 0 := by positivity
  field_simp

private lemma coeffL_eq_ssG (p : SelectionParams) :
    ssZB p * p.betaL / steadyStateH p = ssZB p * p.betaL * (1 + p.rB * ssG p) := by
  rw [steadyStateH_def, ← ssG_def]
  have hrB := p.rB_pos; have hg := ssG_pos p
  have h1 : 1 + p.rB * ssG p ≠ 0 := by positivity
  field_simp

/-- Zeroth total moment `\mathcal{M}_0 = 1` when `H_0 = h` and `L_0 = 1 - h` (Section V,
line 536). -/
theorem momentTotal_zero (p : SelectionParams) (H L : ℕ → ℝ)
    (hH0 : H 0 = steadyStateH p) (hL0 : L 0 = 1 - steadyStateH p) :
    momentTotal H L 0 = 1 := by
  rw [momentTotal_def, hH0, hL0]; ring

/-- Zeroth auxiliary moment `\mathcal{S}_0 = \tau` when `H_0 = h` and `L_0 = 1 - h`
(Section V, line 536). -/
theorem momentAux_zero (p : SelectionParams) (H L : ℕ → ℝ)
    (hH0 : H 0 = steadyStateH p) (hL0 : L 0 = 1 - steadyStateH p) :
    momentAux p H L 0 = tau p := by
  rw [momentAux_def, hH0, hL0, coeffH_eq_ssG, coeffL_eq_ssG, steadyStateH_one_sub_eq,
    steadyStateH_def, ← ssG_def, tau_def]
  have hrB := p.rB_pos; have hg := ssG_pos p
  have hrB_ne : p.rB ≠ 0 := ne_of_gt hrB; have hg_ne : ssG p ≠ 0 := ne_of_gt hg
  have h1 : 1 + p.rB * ssG p ≠ 0 := by positivity
  field_simp

private lemma step_momentTotal_top (p : SelectionParams) (x y : ℝ) :
    (((1 - p.betaH) * p.rB * ssZB p - normDeath p.rD (steadyStateH p) 1 1 / p.rD) * x +
        p.betaL * ssZB p * y) +
      (((1 - p.betaL) * ssZB p - normDeath p.rD (steadyStateH p) 1 1) * y +
        p.rB * p.betaH * ssZB p * x) =
      -tau p * (x + y) +
        ((p.rB * ssZB p * p.betaH / (1 - steadyStateH p)) * x +
          (ssZB p * p.betaL / steadyStateH p) * y) := by
  rw [steadyState_normDeath_eq_ssG, coeffH_eq_ssG, coeffL_eq_ssG, tau_def]
  have hrB := p.rB_pos; have hrD := p.rD_pos; have hg := ssG_pos p
  have hrD_ne : p.rD ≠ 0 := ne_of_gt hrD; have hg_ne : ssG p ≠ 0 := ne_of_gt hg
  have hq := gRatio_quad p.betaH_pos p.betaL_pos (mul_pos hrB hrD)
  rw [← ssG_def] at hq
  field_simp
  linarith [mul_eq_zero_of_right (ssZB p * y) hq,
    show ssZB p * ssG p * (p.rB * (1 - p.betaH - (1 - p.betaH + p.betaL * ssG p)) * x +
          p.betaL * y + (y * (1 - p.betaL - p.rB * p.rD * (1 - p.betaH + p.betaL * ssG p)) +
            p.betaH * p.rB * x)) -
        ssZB p * (-((p.betaH + p.rB * p.betaL * ssG p ^ 2) * (x + y)) +
          (1 + p.rB * ssG p) * (p.betaH * x + p.betaL * ssG p * y)) =
      -(ssZB p * y) * ((p.betaL * (p.rB * p.rD)) * (ssG p) ^ 2 +
        ((p.rB * p.rD) * (1 - p.betaH) + p.betaL - 1) * ssG p - p.betaH) by ring]

private lemma step_momentTotal_lower (p : SelectionParams) (hsel : 1 < p.rB * p.rD) (x y : ℝ) :
    (p.rB * p.alphaH * ssZB p * x + p.betaL * ssZB p * y) +
      (p.rB * p.betaH * ssZB p * x + p.alphaL * ssZB p * y) =
      coeffMM p * (x + y) +
        coeffMS p * ((p.rB * ssZB p * p.betaH / (1 - steadyStateH p)) * x +
          (ssZB p * p.betaL / steadyStateH p) * y) := by
  have hdiff_ne : p.betaH - p.betaL * ssG p ≠ 0 := ne_of_gt (betaH_sub_betaL_mul_ssG_pos p hsel)
  have hg := ssG_pos p; have hg_ne : ssG p ≠ 0 := ne_of_gt hg
  have hrB := p.rB_pos; have hrB_ne : p.rB ≠ 0 := ne_of_gt hrB
  have h1 : 1 + p.rB * ssG p ≠ 0 := by positivity
  rw [coeffMM_def, coeffMS_def, coeffH_eq_ssG, coeffL_eq_ssG, steadyStateH_one_sub_eq,
    steadyStateH_def, ← ssG_def, SelectionParams.rhoH_def, SelectionParams.rhoL_def]
  have hden_ne : p.rB * p.betaH / (p.rB * ssG p / (1 + p.rB * ssG p)) -
      p.betaL / (1 / (1 + p.rB * ssG p)) ≠ 0 := by
    have heq : p.rB * p.betaH / (p.rB * ssG p / (1 + p.rB * ssG p)) -
        p.betaL / (1 / (1 + p.rB * ssG p)) =
        (1 + p.rB * ssG p) * (p.betaH - p.betaL * ssG p) / ssG p := by field_simp
    rw [heq]; positivity
  field_simp; ring

private lemma step_momentAux_top (p : SelectionParams) (x y : ℝ) :
    (p.rB * ssZB p * p.betaH / (1 - steadyStateH p)) *
        (((1 - p.betaH) * p.rB * ssZB p - normDeath p.rD (steadyStateH p) 1 1 / p.rD) * x +
          p.betaL * ssZB p * y) +
      (ssZB p * p.betaL / steadyStateH p) *
        (((1 - p.betaL) * ssZB p - normDeath p.rD (steadyStateH p) 1 1) * y +
          p.rB * p.betaH * ssZB p * x) = 0 := by
  rw [steadyState_normDeath_eq_ssG, coeffH_eq_ssG, coeffL_eq_ssG]
  have hrB := p.rB_pos; have hrD := p.rD_pos; have hg := ssG_pos p
  have hrD_ne : p.rD ≠ 0 := ne_of_gt hrD; have hg_ne : ssG p ≠ 0 := ne_of_gt hg
  have hq := gRatio_quad p.betaH_pos p.betaL_pos (mul_pos hrB hrD)
  rw [← ssG_def] at hq
  field_simp
  linarith [mul_eq_zero_of_right ((ssZB p) ^ 2 * p.betaL * (1 + p.rB * ssG p) * y) hq,
    show ssZB p ^ 2 * (1 + p.rB * ssG p) *
        (p.betaH * (p.rB * (1 - p.betaH - (1 - p.betaH + ssG p * p.betaL)) * x + p.betaL * y) +
          ssG p * p.betaL * (y * (1 - p.betaL - p.rB * p.rD * (1 - p.betaH + ssG p * p.betaL)) +
            p.betaH * p.rB * x)) =
      -((ssZB p) ^ 2 * p.betaL * (1 + p.rB * ssG p) * y) *
        ((p.betaL * (p.rB * p.rD)) * (ssG p) ^ 2 +
          ((p.rB * p.rD) * (1 - p.betaH) + p.betaL - 1) * ssG p - p.betaH) by ring]

private lemma coeffSM_den_ne (p : SelectionParams) (hsel : 1 < p.rB * p.rD) :
    p.rB * p.betaH * (1 / (1 + p.rB * ssG p)) -
      p.betaL * (p.rB * ssG p / (1 + p.rB * ssG p)) ≠ 0 := by
  have hdiff_pos := betaH_sub_betaL_mul_ssG_pos p hsel
  have hrB := p.rB_pos; have hg := ssG_pos p; have h1 : 1 + p.rB * ssG p ≠ 0 := by positivity
  have heq : p.rB * p.betaH * (1 / (1 + p.rB * ssG p)) -
      p.betaL * (p.rB * ssG p / (1 + p.rB * ssG p)) =
      p.rB * (p.betaH - p.betaL * ssG p) / (1 + p.rB * ssG p) := by field_simp
  rw [heq]; positivity

private lemma step_momentAux_lower (p : SelectionParams) (hsel : 1 < p.rB * p.rD) (x y : ℝ) :
    (p.rB * ssZB p * p.betaH / (1 - steadyStateH p)) *
        (p.rB * p.alphaH * ssZB p * x + p.betaL * ssZB p * y) +
      (ssZB p * p.betaL / steadyStateH p) *
        (p.rB * p.betaH * ssZB p * x + p.alphaL * ssZB p * y) =
      coeffSM p * (x + y) +
        coeffSS p * ((p.rB * ssZB p * p.betaH / (1 - steadyStateH p)) * x +
          (ssZB p * p.betaL / steadyStateH p) * y) := by
  have hdiff_ne : p.betaH - p.betaL * ssG p ≠ 0 := ne_of_gt (betaH_sub_betaL_mul_ssG_pos p hsel)
  have hdiff2_ne : p.betaH - ssG p * p.betaL ≠ 0 := by convert hdiff_ne using 1; ring
  have hg := ssG_pos p; have hg_ne : ssG p ≠ 0 := ne_of_gt hg
  have hrB := p.rB_pos; have h1 : 1 + p.rB * ssG p ≠ 0 := by positivity
  have hden_ne := coeffSM_den_ne p hsel
  rw [coeffSM_def, coeffSS_def, coeffH_eq_ssG, coeffL_eq_ssG, steadyStateH_one_sub_eq,
    steadyStateH_def, ← ssG_def]
  field_simp; ring

/-- Coupled steady-state ODE system for `(\mathcal{M}_k, \mathcal{S}_k)` (`\eqref{eq_Mdot}`,
`\eqref{eq_Sdot}`, lines 493–495) under non-neutral selection `r_B r_D > 1`. -/
theorem ode_momentTotal_momentAux (p : SelectionParams) (hsel : 1 < p.rB * p.rD)
    (H L : ℕ → ℝ) (k : ℕ) :
    momentHDot p (steadyStateH p) 1 1 H L k + momentLDot p (steadyStateH p) 1 1 H L k =
        -tau p * momentTotal H L k + momentAux p H L k +
          coeffMM p * ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * momentTotal H L w +
          coeffMS p * ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * momentAux p H L w ∧
      (p.rB * ssZB p * p.betaH / (1 - steadyStateH p)) *
          momentHDot p (steadyStateH p) 1 1 H L k +
        (ssZB p * p.betaL / steadyStateH p) *
          momentLDot p (steadyStateH p) 1 1 H L k =
        coeffSM p * ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * momentTotal H L w +
          coeffSS p * ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * momentAux p H L w := by
  refine ⟨?_, ?_⟩
  · simp only [momentHDot_def, momentLDot_def, ← ssZB_def, momentTotal_def, momentAux_def,
      Finset.mul_sum]
    have hsum :
        ∑ w ∈ Finset.range k, ((Nat.choose k w : ℝ) *
              (p.rB * p.alphaH * ssZB p * H w + p.betaL * ssZB p * L w) +
            (Nat.choose k w : ℝ) *
              (p.rB * p.betaH * ssZB p * H w + p.alphaL * ssZB p * L w)) =
          ∑ w ∈ Finset.range k, (coeffMM p * ((Nat.choose k w : ℝ) * (H w + L w)) +
            coeffMS p * ((Nat.choose k w : ℝ) *
              ((p.rB * ssZB p * p.betaH / (1 - steadyStateH p)) * H w +
                (ssZB p * p.betaL / steadyStateH p) * L w))) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hlow := step_momentTotal_lower p hsel (H w) (L w)
      calc _ = (Nat.choose k w : ℝ) *
              ((p.rB * p.alphaH * ssZB p * H w + p.betaL * ssZB p * L w) +
                (p.rB * p.betaH * ssZB p * H w + p.alphaL * ssZB p * L w)) := by ring
        _ = _ := by rw [hlow]; ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    linarith [step_momentTotal_top p (H k) (L k)]
  · simp only [momentHDot_def, momentLDot_def, ← ssZB_def, momentTotal_def, momentAux_def,
      Finset.mul_sum]
    rw [mul_add (p.rB * ssZB p * p.betaH / (1 - steadyStateH p)),
      mul_add (ssZB p * p.betaL / steadyStateH p)]
    simp only [Finset.mul_sum]
    have hsum :
        ∑ w ∈ Finset.range k, ((p.rB * ssZB p * p.betaH / (1 - steadyStateH p)) *
              ((Nat.choose k w : ℝ) *
                (p.rB * p.alphaH * ssZB p * H w + p.betaL * ssZB p * L w)) +
            (ssZB p * p.betaL / steadyStateH p) *
              ((Nat.choose k w : ℝ) *
                (p.rB * p.betaH * ssZB p * H w + p.alphaL * ssZB p * L w))) =
          ∑ w ∈ Finset.range k, (coeffSM p * ((Nat.choose k w : ℝ) * (H w + L w)) +
            coeffSS p * ((Nat.choose k w : ℝ) *
              ((p.rB * ssZB p * p.betaH / (1 - steadyStateH p)) * H w +
                (ssZB p * p.betaL / steadyStateH p) * L w))) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hlow := step_momentAux_lower p hsel (H w) (L w)
      calc _ = (Nat.choose k w : ℝ) *
              ((p.rB * ssZB p * p.betaH / (1 - steadyStateH p)) *
                  (p.rB * p.alphaH * ssZB p * H w + p.betaL * ssZB p * L w) +
                (ssZB p * p.betaL / steadyStateH p) *
                  (p.rB * p.betaH * ssZB p * H w + p.alphaL * ssZB p * L w)) := by ring
        _ = _ := by rw [hlow]; ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    linarith [step_momentAux_top p (H k) (L k)]

/-- Explicit formula for the mean mutation accumulation rate `\mu = S_M / \tau + S_S`
(`\eqref{eq_mu}`, line 544). -/
theorem mu_eq_explicit (p : SelectionParams) (hsel : 1 < p.rB * p.rD) :
    mu p = p.rB * ssZB p *
      ((p.alphaH * p.betaH / ssG p + p.alphaL * p.betaL * ssG p + 2 * p.betaH * p.betaL) /
        (p.betaH / ssG p + p.rB * p.betaL * ssG p)) := by
  have hdiff_ne : p.betaH - p.betaL * ssG p ≠ 0 := ne_of_gt (betaH_sub_betaL_mul_ssG_pos p hsel)
  have hdiff2_ne : p.betaH - ssG p * p.betaL ≠ 0 := by convert hdiff_ne using 1; ring
  have hz_ne : ssZB p ≠ 0 := ne_of_gt (ssZB_pos p)
  have hg := ssG_pos p; have hg_ne : ssG p ≠ 0 := ne_of_gt hg
  have hrB := p.rB_pos; have hH := p.betaH_pos; have hL := p.betaL_pos
  have h1 : 1 + p.rB * ssG p ≠ 0 := by positivity
  have htau_ne : p.betaH / ssG p + p.betaL * p.rB * ssG p ≠ 0 := by positivity
  have htau2_ne : p.betaH / ssG p + p.rB * p.betaL * ssG p ≠ 0 := by positivity
  have hden_ne := coeffSM_den_ne p hsel
  rw [mu_def, coeffSM_def, coeffSS_def, tau_def, steadyStateH_one_sub_eq, steadyStateH_def,
    ← ssG_def]
  field_simp; ring

/-- Nonnegativity `\mu \ge 0` of the mean mutation accumulation rate under `r_B r_D > 1`. -/
theorem mu_nonneg (p : SelectionParams) (hsel : 1 < p.rB * p.rD) : 0 ≤ mu p := by
  rw [mu_eq_explicit p hsel]
  have := p.rB_pos; have := ssZB_pos p; have := ssG_pos p
  have := p.alphaH_nonneg; have := p.alphaL_nonneg; have := p.betaH_pos; have := p.betaL_pos
  positivity

/-- Strict positivity `\mu > 0` of the mean mutation accumulation rate when `\alpha_H > 0` or
`\alpha_L > 0` under `r_B r_D > 1`. -/
theorem mu_pos_of_alpha_pos (p : SelectionParams) (hsel : 1 < p.rB * p.rD)
    (halpha : 0 < p.alphaH ∨ 0 < p.alphaL) : 0 < mu p := by
  rw [mu_eq_explicit p hsel]
  have := p.rB_pos; have := ssZB_pos p; have := ssG_pos p
  have := p.alphaH_nonneg; have := p.alphaL_nonneg; have := p.betaH_pos; have := p.betaL_pos
  rcases halpha with hα | hα <;> positivity

/-- Equivalence between `1 < r_B ∨ 1 < r_D` ("at least one of `r_B` and `r_D` larger than `1`")
and `1 < r_B * r_D` for `SelectionParams`. -/
theorem one_lt_rB_mul_rD_iff (p : SelectionParams) :
    (1 < p.rB ∨ 1 < p.rD) ↔ 1 < p.rB * p.rD := by
  constructor
  · rintro (hrB | hrD)
    · exact one_lt_mul_of_lt_of_le hrB p.rD_ge_one
    · exact one_lt_mul_of_le_of_lt p.rB_ge_one hrD
  · intro hmul
    by_contra hnot
    push Not at hnot
    have : p.rB * p.rD ≤ 1 := by nlinarith [p.rB_ge_one, p.rD_ge_one]
    linarith

/-- Unconditional strict positivity `0 < \mu` of the mean mutation accumulation rate under
`1 < r_B * r_D`, since `2 \beta_H \beta_L > 0` even when `\alpha_H = \alpha_L = 0`. -/
theorem mu_pos (p : SelectionParams) (hsel : 1 < p.rB * p.rD) : 0 < mu p := by
  rw [mu_eq_explicit p hsel]
  have := p.rB_pos; have := ssZB_pos p; have := ssG_pos p
  have := p.alphaH_nonneg; have := p.alphaL_nonneg; have := p.betaH_pos; have := p.betaL_pos
  positivity

end Papers.arxiv_2312_05785
