module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Györfi, Attila Lovas, Miklós
   Rásonyi, "On the strong stability of ergodic iterations", arXiv:2304.04657,
   https://arxiv.org/abs/2304.04657, DOI: https://doi.org/10.1017/jpr.2024.70. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Papers.arxiv_2304_04657.ContractiveIterations

import Mathlib.Probability.Independence.InfinitePi

/-!
# Generalized Autoregression and Top Lyapunov Exponent

This module formalizes Section 3 (*Generalized autoregression*) of Györfi, Lovas, and Rásonyi,
*On the strong stability of ergodic iterations* (`arXiv:2304.04657`) under standard Lean axioms:

- The affine autoregression step `autoregStep` ($X_{n+1} = A_{n+1} X_n + B_{n+1}$, `\eqref{arrec}`),
  its finite-dimensional matrix realization `autoregMatrixStep` on `EuclideanSpace ℝ (Fin d)` via
  `Matrix.toEuclideanLin`, ordered forward operator products `autoregProd`
  ($A_{k+m} \cdots A_{k+1}$), backward-indexed products `autoregNegProd`
  ($A_0 A_{-1} \cdots A_{-n}$), exact Lipschitz seminorm identities
  `lipSeminorm (iterSteps autoregStep Z k m ω) = ‖autoregProd A k m ω‖ₑ`, and two-sided
  stationary distributional equivalence between $A_0 \cdots A_{-n}$ and $A_{n+1} \cdots A_1$.
- **Proposition 3** (`autoreg_isStronglyStable`, `\eqref{lya}`), establishing strong stability of
  ergodic generalized autoregressions (reproving the sufficiency part of Bougerol and Picard,
  Theorem 2.5) under $\mathbb{E}[\log^+ \|A_0\|] < \infty$, $\mathbb{E}[\log^+ |B_0|] < \infty$,
  and $\mathbb{E}[\log \|A_0 \cdots A_{-n}\|] < 0$ for some $n \ge 0$, on real separable Banach
  spaces, `EuclideanSpace ℝ (Fin d)`, and `Matrix (Fin d) (Fin d) ℝ`.
- **Remark 5** (`ae_tendsto_autoregLyapunovExponent`, `exists_autoregLyapunovExponent`), proving
  the Furstenberg–Kesten almost sure convergence
  $\lim_{n \to \infty} \frac{1}{n} \log \|A_n A_{n-1} \cdots A_1\| = E$ to the top Lyapunov
  exponent $E \in [-\infty, \infty)$ under $\mathbb{E}[\log^+ \|A_0\|] < \infty$, together with
  strict negativity $E < 0$ under condition `\eqref{lya}`.
- The constant-gain least-squares stochastic gradient recursion `autoregLeastSquaresStep`
  (`\eqref{rec}`) and Cesàro trajectory average `autoregCesaroAvg`.
- An explicit two-dimensional non-vacuity witness (`exists_autoreg_twoStep_witness`) driven by
  i.i.d. coin flips where every single matrix has operator norm $\|A_i\| = 2 > 1$, while
  $\mathbb{E}[\log \|A_0 A_{-1}\|] = -\frac{1}{2}\log 2 < 0$ yields strong stability.

## Main declarations

- `Papers.arxiv_2304_04657.autoregStep`, `Papers.arxiv_2304_04657.autoregProd`,
  `Papers.arxiv_2304_04657.autoregNegProd`, `Papers.arxiv_2304_04657.autoregMatrixStep`,
  `Papers.arxiv_2304_04657.autoregMatrixProd`, `Papers.arxiv_2304_04657.autoregNegMatrixProd`.
- `Papers.arxiv_2304_04657.lipSeminorm_autoregStep`,
  `Papers.arxiv_2304_04657.lipSeminorm_iterSteps_autoregStep`,
  `Papers.arxiv_2304_04657.autoregNegProd_eq_autoregProd`,
  `Papers.arxiv_2304_04657.identDistrib_autoregNegProd_autoregProd`,
  `Papers.arxiv_2304_04657.identDistrib_norm_autoregNegProd_autoregProd`.
- `Papers.arxiv_2304_04657.autoreg_isStronglyStable_banach`,
  `Papers.arxiv_2304_04657.autoreg_isStronglyStable`,
  `Papers.arxiv_2304_04657.autoreg_isStronglyStable_log_lt_zero`,
  `Papers.arxiv_2304_04657.autoregMatrix_isStronglyStable`,
  `Papers.arxiv_2304_04657.autoregMatrix_isStronglyStable_log_lt_zero`.
- `Papers.arxiv_2304_04657.autoregPathLogCocycle`,
  `Papers.arxiv_2304_04657.autoregLyapunovExponent`,
  `Papers.arxiv_2304_04657.ae_tendsto_autoregLyapunovExponent`,
  `Papers.arxiv_2304_04657.exists_autoregLyapunovExponent`,
  `Papers.arxiv_2304_04657.exists_autoregMatrixLyapunovExponent`,
  `Papers.arxiv_2304_04657.autoregLyapunovExponent_neg_of_lya`.
- `Papers.arxiv_2304_04657.autoregLeastSquaresStep`,
  `Papers.arxiv_2304_04657.autoregCesaroAvg`,
  `Papers.arxiv_2304_04657.exists_autoreg_twoStep_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.04657`):
- Section 3 (`\eqref{arrec}`, lines 589–603): `autoregStep`, `autoregMatrixStep`, `autoregProd`,
  `autoregNegProd`, `lipSeminorm_iterSteps_autoregStep`.
- Section 3, Proposition 3 (`\eqref{lya}`, lines 612–632): `autoreg_isStronglyStable_banach`,
  `autoreg_isStronglyStable`, `autoreg_isStronglyStable_log_lt_zero`,
  `autoregMatrix_isStronglyStable`.
- Section 3, Remark 5 (lines 634–641): `autoregLyapunovExponent`,
  `ae_tendsto_autoregLyapunovExponent`, `exists_autoregLyapunovExponent`.
- Section 3 (`\eqref{rec}`, lines 663–670): `autoregLeastSquaresStep`, `autoregCesaroAvg`.

## Formalization Notes

None in this module.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_04657

section AutoregressionOperators

section StepAndAffineLip
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Generalized autoregression step $F(x, (A, B)) = A x + B$ on a real normed space `E`. -/
def autoregStep (x : E) (ab : (E →L[ℝ] E) × E) : E := ab.1 x + ab.2

/-- Definitional expansion of `autoregStep`. -/
lemma autoregStep_def (x : E) (ab : (E →L[ℝ] E) × E) : autoregStep x ab = ab.1 x + ab.2 := by rfl

@[simp, grind =]
lemma autoregStep_zero (ab : (E →L[ℝ] E) × E) : autoregStep (0 : E) ab = ab.2 := by
  simp [autoregStep_def]

/-- Linearity of state differences under `autoregStep`:
`autoregStep x ab - autoregStep y ab = ab.1 (x - y)`. -/
theorem autoregStep_sub (x y : E) (ab : (E →L[ℝ] E) × E) :
    autoregStep x ab - autoregStep y ab = ab.1 (x - y) := by
  rw [autoregStep_def, autoregStep_def, add_sub_add_right_eq_sub, ← map_sub]

/-- Continuity of `x ↦ autoregStep x ab` for fixed `(A, B)`. -/
@[fun_prop]
theorem continuous_autoregStep_left (ab : (E →L[ℝ] E) × E) :
    Continuous fun x ↦ autoregStep x ab :=
  (funext fun x ↦ autoregStep_def x ab) ▸ ab.1.continuous.add continuous_const

/-- Joint Borel measurability of `Function.uncurry autoregStep` on any second-countable real normed
space `E`. -/
theorem measurable_uncurry_autoregStep [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] : Measurable (Function.uncurry (autoregStep (E := E))) := by
  rw [show Function.uncurry (autoregStep (E := E)) =
      fun p : E × ((E →L[ℝ] E) × E) ↦ p.2.1 p.1 + p.2.2 from
    funext fun ⟨x, ab⟩ ↦ autoregStep_def x ab]
  exact continuous_add.measurable2
    (isBoundedBilinearMap_apply.continuous.measurable2
      (measurable_fst.comp measurable_snd) measurable_fst)
    (measurable_snd.comp measurable_snd)

/-- Exact Lipschitz seminorm of an affine map `x ↦ L x + b` on a real normed space `E`:
`lipSeminorm (fun x ↦ L x + b) = ‖L‖ₑ`. -/
theorem lipSeminorm_continuousLinearMap_add (L : E →L[ℝ] E) (b : E) :
    lipSeminorm (fun x : E ↦ L x + b) = ‖L‖ₑ := by
  have hle : lipSeminorm (fun x : E ↦ L x + b) ≤ ‖L‖ₑ := by
    rw [lipSeminorm_le_iff]; intro x y
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub,
      ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg L)]
    exact ENNReal.ofReal_le_ofReal (L.le_opNorm (x - y))
  refine le_antisymm hle ?_
  have hne_top : lipSeminorm (fun x : E ↦ L x + b) ≠ ⊤ := ne_top_of_le_ne_top eNorm_ne_top hle
  have hop : ‖L‖ ≤ (lipSeminorm (fun x : E ↦ L x + b)).toReal :=
    L.opNorm_le_bound ENNReal.toReal_nonneg fun x ↦ by
      simpa only [dist_eq_norm, add_sub_add_right_eq_sub, map_zero, sub_zero] using
        dist_le_toReal_lipSeminorm_mul hne_top x 0
  calc ‖L‖ₑ = ENNReal.ofReal ‖L‖ := (ofReal_norm L).symm
    _ ≤ ENNReal.ofReal (lipSeminorm (fun x : E ↦ L x + b)).toReal := ENNReal.ofReal_le_ofReal hop
    _ = lipSeminorm (fun x : E ↦ L x + b) := ENNReal.ofReal_toReal hne_top

/-- Exact Lipschitz seminorm of one autoregression step:
`lipSeminorm (fun x ↦ autoregStep x ab) = ‖ab.1‖ₑ`. -/
@[simp]
theorem lipSeminorm_autoregStep (ab : (E →L[ℝ] E) × E) :
    lipSeminorm (fun x ↦ autoregStep x ab) = ‖ab.1‖ₑ := by
  rw [show (fun x ↦ autoregStep x ab) = fun x ↦ ab.1 x + ab.2 from
    funext fun x ↦ autoregStep_def x ab, lipSeminorm_continuousLinearMap_add]

end StepAndAffineLip

section OperatorProducts
variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ordered `m`-step continuous linear operator product $A_{k+m}(\omega) \cdots A_{k+1}(\omega)$,
evaluating to `ContinuousLinearMap.id ℝ E` at `m = 0`. -/
def autoregProd (A : ℤ → Ω → E →L[ℝ] E) (k : ℤ) : ℕ → Ω → E →L[ℝ] E
  | 0, _ => ContinuousLinearMap.id ℝ E
  | m + 1, ω => (A (k + (m : ℤ) + 1) ω).comp (autoregProd A k m ω)

/-- Definitional expansion of `autoregProd` at zero steps. -/
lemma autoregProd_def (A : ℤ → Ω → E →L[ℝ] E) (k : ℤ) (ω : Ω) :
    autoregProd A k 0 ω = ContinuousLinearMap.id ℝ E := by rfl

@[simp, grind =]
lemma autoregProd_zero (A : ℤ → Ω → E →L[ℝ] E) (k : ℤ) (ω : Ω) :
    autoregProd A k 0 ω = ContinuousLinearMap.id ℝ E := by rfl

@[simp, grind =]
lemma autoregProd_succ (A : ℤ → Ω → E →L[ℝ] E) (k : ℤ) (m : ℕ) (ω : Ω) :
    autoregProd A k (m + 1) ω = (A (k + (m : ℤ) + 1) ω).comp (autoregProd A k m ω) := by rfl

/-- One-step evaluation of `autoregProd`. -/
@[grind =]
lemma autoregProd_one (A : ℤ → Ω → E →L[ℝ] E) (k : ℤ) (ω : Ω) :
    autoregProd A k 1 ω = A (k + 1) ω := by simp [ContinuousLinearMap.comp_id]

/-- Multiplicative splitting of `autoregProd` across `m₁ + m₂` steps. -/
theorem autoregProd_add (A : ℤ → Ω → E →L[ℝ] E) (k : ℤ) (m₁ m₂ : ℕ) (ω : Ω) :
    autoregProd A k (m₁ + m₂) ω =
      (autoregProd A (k + (m₁ : ℤ)) m₂ ω).comp (autoregProd A k m₁ ω) := by
  induction m₂ with
  | zero => simp [ContinuousLinearMap.id_comp]
  | succ m₂ ih =>
    have hidx : k + ((m₁ + m₂ : ℕ) : ℤ) + 1 = k + (m₁ : ℤ) + (m₂ : ℤ) + 1 := by omega
    rw [← add_assoc, autoregProd_succ, ih, autoregProd_succ, ← ContinuousLinearMap.comp_assoc,
      hidx]

/-- Right-factor peeling identity for `autoregProd`. -/
theorem autoregProd_succ_left (A : ℤ → Ω → E →L[ℝ] E) (k : ℤ) (m : ℕ) (ω : Ω) :
    autoregProd A k (m + 1) ω = (autoregProd A (k + 1) m ω).comp (A (k + 1) ω) := by
  rw [Nat.add_comm m 1, autoregProd_add, autoregProd_one]; simp

/-- Integer time-shift equivariance for `autoregProd`. -/
theorem autoregProd_shift_int (A : ℤ → Ω → E →L[ℝ] E) (r k : ℤ) (m : ℕ) (ω : Ω) :
    autoregProd (fun i ω' ↦ A (i + r) ω') k m ω = autoregProd A (k + r) m ω := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hidx : k + (m : ℤ) + 1 + r = k + r + (m : ℤ) + 1 := by omega
    rw [autoregProd_succ, autoregProd_succ, ih, hidx]

/-- Affine decomposition of `iterSteps autoregStep`: the `m`-step composition decomposes into the
linear part `autoregProd` plus the zero-initialized trajectory `iterSteps autoregStep Z k m ω 0`. -/
theorem iterSteps_autoregStep_eq (Z : ℤ → Ω → (E →L[ℝ] E) × E) (k : ℤ) (m : ℕ) (ω : Ω) (v : E) :
    iterSteps autoregStep Z k m ω v =
      autoregProd (fun i ω' ↦ (Z i ω').1) k m ω v + iterSteps autoregStep Z k m ω 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterSteps_succ, iterSteps_succ, ih, autoregStep_def, autoregStep_def, map_add,
      autoregProd_succ, ContinuousLinearMap.comp_apply, add_assoc]

/-- Exact Lipschitz seminorm of the `m`-step autoregression composition:
`lipSeminorm (iterSteps autoregStep Z k m ω) = ‖autoregProd (fun i ω' ↦ (Z i ω').1) k m ω‖ₑ`. -/
@[simp]
theorem lipSeminorm_iterSteps_autoregStep (Z : ℤ → Ω → (E →L[ℝ] E) × E) (k : ℤ) (m : ℕ) (ω : Ω) :
    lipSeminorm (iterSteps autoregStep Z k m ω) =
      ‖autoregProd (fun i ω' ↦ (Z i ω').1) k m ω‖ₑ := by
  rw [show iterSteps autoregStep Z k m ω =
      fun v ↦ autoregProd (fun i ω' ↦ (Z i ω').1) k m ω v + iterSteps autoregStep Z k m ω 0 from
    funext fun v ↦ iterSteps_autoregStep_eq Z k m ω v, lipSeminorm_continuousLinearMap_add]

/-- Backward-indexed operator product $A_0(\omega) A_{-1}(\omega) \cdots A_{-n}(\omega)$. -/
def autoregNegProd (A : ℤ → Ω → E →L[ℝ] E) : ℕ → Ω → E →L[ℝ] E
  | 0, ω => A 0 ω
  | n + 1, ω => (autoregNegProd A n ω).comp (A (-(n : ℤ) - 1) ω)

/-- Definitional expansion of `autoregNegProd` at `n = 0`. -/
lemma autoregNegProd_def (A : ℤ → Ω → E →L[ℝ] E) (ω : Ω) : autoregNegProd A 0 ω = A 0 ω := by rfl

@[simp, grind =]
lemma autoregNegProd_zero (A : ℤ → Ω → E →L[ℝ] E) (ω : Ω) : autoregNegProd A 0 ω = A 0 ω := by rfl

@[simp, grind =]
lemma autoregNegProd_succ (A : ℤ → Ω → E →L[ℝ] E) (n : ℕ) (ω : Ω) :
    autoregNegProd A (n + 1) ω = (autoregNegProd A n ω).comp (A (-(n : ℤ) - 1) ω) := by rfl

/-- Exact index correspondence between the backward-indexed product $A_0 A_{-1} \cdots A_{-n}$
and `autoregProd` starting after `-(n : ℤ) - 1` of length `n + 1`. -/
theorem autoregNegProd_eq_autoregProd (A : ℤ → Ω → E →L[ℝ] E) (n : ℕ) (ω : Ω) :
    autoregNegProd A n ω = autoregProd A (-(n : ℤ) - 1) (n + 1) ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hidx : -(((n + 1 : ℕ) : ℤ)) - 1 + 1 = -(n : ℤ) - 1 := by omega
    rw [autoregNegProd_succ, ih, autoregProd_succ_left A (-(((n + 1 : ℕ) : ℤ)) - 1) (n + 1) ω,
      hidx]

private lemma autoregProd_coord_shift (A : ℤ → Ω → E →L[ℝ] E) (k : ℤ) (m : ℕ) (ω : Ω) :
    autoregProd (fun i (x : ℤ → E →L[ℝ] E) ↦ x i) 0 m (twoSidedProcessShift A k ω) =
      autoregProd A k m ω := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hidx : (m : ℤ) + 1 + k = k + (m : ℤ) + 1 := by omega
    rw [autoregProd_succ, autoregProd_succ, ih, twoSidedProcessShift_apply, zero_add, hidx]

end OperatorProducts

section ProductMeasurabilityAndStationarity
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma measurable_autoregProd_apply [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {A : ℤ → Ω → E →L[ℝ] E} (hA : ∀ i : ℤ, Measurable (A i))
    (k : ℤ) (m : ℕ) (x : E) :
    Measurable (fun ω ↦ autoregProd A k m ω x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (fun ω ↦ autoregProd A k (m + 1) ω x) =
      fun ω ↦ A (k + (m : ℤ) + 1) ω (autoregProd A k m ω x) from funext fun _ ↦ rfl]
    exact isBoundedBilinearMap_apply.continuous.measurable2 (hA (k + (m : ℤ) + 1)) ih

/-- Measurability of the operator norm `ω ↦ ‖autoregProd A k m ω‖` on any second-countable real
normed space `E` whenever each `A i` is measurable. -/
theorem measurable_norm_autoregProd [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {A : ℤ → Ω → E →L[ℝ] E} (hA : ∀ i : ℤ, Measurable (A i)) (k : ℤ) (m : ℕ) :
    Measurable (fun ω ↦ ‖autoregProd A k m ω‖) := by
  have heq : (fun ω ↦ ‖autoregProd A k m ω‖) =
      fun ω ↦ (lipSeminorm (fun x : E ↦ autoregProd A k m ω x)).toReal := by
    ext ω
    rw [show (fun x : E ↦ autoregProd A k m ω x) = fun x : E ↦ autoregProd A k m ω x + 0 from
      funext fun _ ↦ (add_zero _).symm, lipSeminorm_continuousLinearMap_add, ← ofReal_norm,
      ENNReal.toReal_ofReal (norm_nonneg _)]
  rw [heq]
  exact ENNReal.measurable_toReal.comp
    (measurable_lipSeminorm (fun ω ↦ (autoregProd A k m ω).continuous)
      fun x ↦ measurable_autoregProd_apply hA k m x)

/-- Measurability of `autoregProd A k m` into `E →L[ℝ] E` when `E →L[ℝ] E` has second-countable
topology (in particular whenever `FiniteDimensional ℝ E`). -/
theorem measurable_autoregProd [SecondCountableTopology (E →L[ℝ] E)]
    {A : ℤ → Ω → E →L[ℝ] E} (hA : ∀ i : ℤ, Measurable (A i)) (k : ℤ) (m : ℕ) :
    Measurable (autoregProd A k m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    rw [show autoregProd A k (m + 1) =
      fun ω ↦ (A (k + (m : ℤ) + 1) ω).comp (autoregProd A k m ω) from funext fun _ ↦ rfl]
    exact (ContinuousLinearMap.compL ℝ E E E).isBoundedBilinearMap.continuous.measurable2
      (hA (k + (m : ℤ) + 1)) ih

/-- Under two-sided stationarity of `A`, the operator norm `‖autoregNegProd A n ω‖`
($\|A_0 \cdots A_{-n}\|$) has the same distribution as `‖autoregProd A 0 (n + 1) ω‖`
($\|A_{n+1} \cdots A_1\|$) on any second-countable real normed space `E`. -/
theorem identDistrib_norm_autoregNegProd_autoregProd [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} {A : ℤ → Ω → E →L[ℝ] E}
    (hA : IsTwoSidedStationaryProcess A μ) (n : ℕ) :
    IdentDistrib (fun ω ↦ ‖autoregNegProd A n ω‖) (fun ω ↦ ‖autoregProd A 0 (n + 1) ω‖) μ μ := by
  let Φ : (ℤ → E →L[ℝ] E) → ℝ := fun x ↦ ‖autoregProd (fun i y ↦ y i) 0 (n + 1) x‖
  have hid := (hA.twoSidedSlidingFactor
    (measurable_norm_autoregProd (fun i ↦ measurable_pi_apply i) 0 (n + 1))).identDistrib_coord
    (-(n : ℤ) - 1) 0
  have hl : twoSidedSlidingFactor Φ A (-(n : ℤ) - 1) = fun ω ↦ ‖autoregNegProd A n ω‖ :=
    funext fun _ ↦ by
      simp only [twoSidedSlidingFactor_apply, Φ, autoregProd_coord_shift,
        autoregNegProd_eq_autoregProd]
  have hr : twoSidedSlidingFactor Φ A 0 = fun ω ↦ ‖autoregProd A 0 (n + 1) ω‖ :=
    funext fun _ ↦ by simp only [twoSidedSlidingFactor_apply, Φ, autoregProd_coord_shift]
  rwa [hl, hr] at hid

/-- Under two-sided stationarity of `A`, the backward-indexed product `autoregNegProd A n`
($A_0 \cdots A_{-n}$) has the same distribution in `E →L[ℝ] E` as `autoregProd A 0 (n + 1)`
($A_{n+1} \cdots A_1$) whenever `SecondCountableTopology (E →L[ℝ] E)` holds (in particular on
`EuclideanSpace ℝ (Fin d)`). -/
theorem identDistrib_autoregNegProd_autoregProd [SecondCountableTopology (E →L[ℝ] E)]
    {μ : Measure Ω} {A : ℤ → Ω → E →L[ℝ] E}
    (hA : IsTwoSidedStationaryProcess A μ) (n : ℕ) :
    IdentDistrib (autoregNegProd A n) (autoregProd A 0 (n + 1)) μ μ := by
  let Φ : (ℤ → E →L[ℝ] E) → E →L[ℝ] E := fun x ↦ autoregProd (fun i y ↦ y i) 0 (n + 1) x
  have hid := (hA.twoSidedSlidingFactor
    (measurable_autoregProd (fun i ↦ measurable_pi_apply i) 0 (n + 1))).identDistrib_coord
    (-(n : ℤ) - 1) 0
  have hl : twoSidedSlidingFactor Φ A (-(n : ℤ) - 1) = autoregNegProd A n :=
    funext fun _ ↦ by
      simp only [twoSidedSlidingFactor_apply, Φ, autoregProd_coord_shift,
        autoregNegProd_eq_autoregProd]
  have hr : twoSidedSlidingFactor Φ A 0 = autoregProd A 0 (n + 1) :=
    funext fun _ ↦ by simp only [twoSidedSlidingFactor_apply, Φ, autoregProd_coord_shift]
  rwa [hl, hr] at hid

end ProductMeasurabilityAndStationarity

end AutoregressionOperators

section MatrixAutoregressionBridge

/-- Matrix autoregression step $F(x, (M, B)) = M x + B$ on `EuclideanSpace ℝ (Fin d)` realized via
`Matrix.toEuclideanLin`. -/
noncomputable def autoregMatrixStep {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (ab : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanLin ab.1 x + ab.2

/-- Definitional expansion of `autoregMatrixStep`. -/
lemma autoregMatrixStep_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (ab : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d)) :
    autoregMatrixStep x ab = Matrix.toEuclideanLin ab.1 x + ab.2 := by rfl

/-- Exact identification of `autoregMatrixStep` with `autoregStep` via `Matrix.toEuclideanCLM`. -/
@[simp, grind =]
theorem autoregMatrixStep_eq_autoregStep {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (ab : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d)) :
    autoregMatrixStep x ab =
      autoregStep x (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) ab.1, ab.2) := by rfl

/-- Ordered `m`-step square matrix product $M_{k+m}(\omega) \cdots M_{k+1}(\omega)$. -/
def autoregMatrixProd {Ω : Type*} {d : ℕ}
    (M : ℤ → Ω → Matrix (Fin d) (Fin d) ℝ) (k : ℤ) : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ
  | 0, _ => 1
  | m + 1, ω => M (k + (m : ℤ) + 1) ω * autoregMatrixProd M k m ω

/-- Definitional expansion of `autoregMatrixProd` at `m = 0`. -/
lemma autoregMatrixProd_def {Ω : Type*} {d : ℕ}
    (M : ℤ → Ω → Matrix (Fin d) (Fin d) ℝ) (k : ℤ) (ω : Ω) :
    autoregMatrixProd M k 0 ω = 1 := by rfl

@[simp, grind =]
lemma autoregMatrixProd_zero {Ω : Type*} {d : ℕ}
    (M : ℤ → Ω → Matrix (Fin d) (Fin d) ℝ) (k : ℤ) (ω : Ω) :
    autoregMatrixProd M k 0 ω = 1 := by rfl

@[simp, grind =]
lemma autoregMatrixProd_succ {Ω : Type*} {d : ℕ}
    (M : ℤ → Ω → Matrix (Fin d) (Fin d) ℝ) (k : ℤ) (m : ℕ) (ω : Ω) :
    autoregMatrixProd M k (m + 1) ω =
      M (k + (m : ℤ) + 1) ω * autoregMatrixProd M k m ω := by rfl

/-- Backward-indexed square matrix product $M_0(\omega) M_{-1}(\omega) \cdots M_{-n}(\omega)$. -/
def autoregNegMatrixProd {Ω : Type*} {d : ℕ}
    (M : ℤ → Ω → Matrix (Fin d) (Fin d) ℝ) : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ
  | 0, ω => M 0 ω
  | n + 1, ω => autoregNegMatrixProd M n ω * M (-(n : ℤ) - 1) ω

/-- Definitional expansion of `autoregNegMatrixProd` at `n = 0`. -/
lemma autoregNegMatrixProd_def {Ω : Type*} {d : ℕ}
    (M : ℤ → Ω → Matrix (Fin d) (Fin d) ℝ) (ω : Ω) :
    autoregNegMatrixProd M 0 ω = M 0 ω := by rfl

@[simp, grind =]
lemma autoregNegMatrixProd_zero {Ω : Type*} {d : ℕ}
    (M : ℤ → Ω → Matrix (Fin d) (Fin d) ℝ) (ω : Ω) :
    autoregNegMatrixProd M 0 ω = M 0 ω := by rfl

@[simp, grind =]
lemma autoregNegMatrixProd_succ {Ω : Type*} {d : ℕ}
    (M : ℤ → Ω → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (ω : Ω) :
    autoregNegMatrixProd M (n + 1) ω =
      autoregNegMatrixProd M n ω * M (-(n : ℤ) - 1) ω := by rfl

/-- `Matrix.toEuclideanCLM` intertwines `autoregMatrixProd` with `autoregProd`. -/
@[simp]
theorem toEuclideanCLM_autoregMatrixProd {Ω : Type*} {d : ℕ}
    (M : ℤ → Ω → Matrix (Fin d) (Fin d) ℝ) (k : ℤ) (m : ℕ) (ω : Ω) :
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (autoregMatrixProd M k m ω) =
      autoregProd (fun i ω' ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (M i ω')) k m ω := by
  induction m with
  | zero => simp [map_one, ContinuousLinearMap.one_def]
  | succ m ih =>
    rw [autoregMatrixProd_succ, map_mul, ih, autoregProd_succ, ContinuousLinearMap.mul_def]

/-- `Matrix.toEuclideanCLM` intertwines `autoregNegMatrixProd` with `autoregNegProd`. -/
@[simp]
theorem toEuclideanCLM_autoregNegMatrixProd {Ω : Type*} {d : ℕ}
    (M : ℤ → Ω → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (ω : Ω) :
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (autoregNegMatrixProd M n ω) =
      autoregNegProd (fun i ω' ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (M i ω')) n ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [autoregNegMatrixProd_succ, map_mul, ih, autoregNegProd_succ, ContinuousLinearMap.mul_def]

/-- Continuity and Borel measurability of `Matrix.toEuclideanCLM` on `Matrix (Fin d) (Fin d) ℝ`. -/
@[fun_prop]
theorem measurable_toEuclideanCLM (d : ℕ) :
    Measurable (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) :
      Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
    |>.continuous_of_finiteDimensional.measurable

/-- Multi-step equivalence between `autoregMatrixStep` and `autoregStep` along transformed pairs. -/
theorem iterSteps_autoregMatrixStep_eq {Ω : Type*} {d : ℕ}
    (Z : ℤ → Ω → Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d))
    (k : ℤ) (m : ℕ) (ω : Ω) (v : EuclideanSpace ℝ (Fin d)) :
    iterSteps autoregMatrixStep Z k m ω v =
      iterSteps autoregStep
        (fun i ω' ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (Z i ω').1, (Z i ω').2))
        k m ω v := by
  induction m with
  | zero => simp
  | succ m ih => rw [iterSteps_succ, iterSteps_succ, ih, autoregMatrixStep_eq_autoregStep]

end MatrixAutoregressionBridge

section Proposition3StrongStability

private lemma lintegral_erealLog_lt_of_integral_log_neg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf_pos : ∀ᵐ ω ∂μ, 0 < f ω)
    (hlog_int : Integrable (fun ω ↦ Real.log (f ω)) μ)
    (hlog_neg : ∫ ω, Real.log (f ω) ∂μ < 0) :
    (∫⁻ ω, ENNReal.ofReal (max (MeasureTheory.erealLog (f ω)).toReal 0) ∂μ) <
      ∫⁻ ω, (-MeasureTheory.erealLog (f ω)).toENNReal ∂μ := by
  let gPos : Ω → ℝ := fun ω ↦ max (Real.log (f ω)) 0
  let gNeg : Ω → ℝ := fun ω ↦ max (-Real.log (f ω)) 0
  have hgPos_int : Integrable gPos μ := hlog_int.pos_part
  have hgNeg_int : Integrable gNeg μ := hlog_int.neg.pos_part
  have hsplit : (fun ω ↦ Real.log (f ω)) = fun ω ↦ gPos ω - gNeg ω :=
    funext fun _ ↦ (max_zero_sub_max_neg_zero_eq_self _).symm
  have hint_lt : ∫ ω, gPos ω ∂μ < ∫ ω, gNeg ω ∂μ := by
    rw [hsplit, integral_sub hgPos_int hgNeg_int] at hlog_neg; linarith
  have hgNeg_pos : 0 < ∫ ω, gNeg ω ∂μ :=
    (integral_nonneg fun _ ↦ le_max_right _ _).trans_lt hint_lt
  have hae_pos : (fun ω ↦ ENNReal.ofReal (max (MeasureTheory.erealLog (f ω)).toReal 0)) =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (gPos ω) :=
    hf_pos.mono fun _ hp ↦ by
      dsimp only [gPos]; rw [MeasureTheory.erealLog_of_pos hp, EReal.toReal_coe]
  have hae_neg : (fun ω ↦ (-MeasureTheory.erealLog (f ω)).toENNReal) =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (gNeg ω) :=
    hf_pos.mono fun _ hp ↦ by
      dsimp only [gNeg]
      rw [MeasureTheory.erealLog_of_pos hp, ← EReal.coe_neg, EReal.real_coe_toENNReal,
        ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (by positivity)]
  rw [lintegral_congr_ae hae_pos, lintegral_congr_ae hae_neg,
    ← ofReal_integral_eq_lintegral_ofReal hgPos_int
      (Eventually.of_forall fun _ ↦ le_max_right _ _),
    ← ofReal_integral_eq_lintegral_ofReal hgNeg_int
      (Eventually.of_forall fun _ ↦ le_max_right _ _)]
  exact (ENNReal.ofReal_lt_ofReal_iff hgNeg_pos).mpr hint_lt

/-- Bougerol–Picard sufficiency on any real separable Banach space `E`: if the driving pair
`Z_i = (A_i, B_i)` is two-sided stationary and ergodic with
`Integrable (fun ω ↦ Real.posLog ‖A_0 ω‖) μ`, `Integrable (fun ω ↦ Real.posLog ‖B_0 ω‖) μ`, and
negative expected extended log-norm
`∫⁻ max (erealLog ‖A_0 ⋯ A_{-n}‖) 0 < ∫⁻ (-erealLog ‖A_0 ⋯ A_{-n}‖)` for some `n : ℕ`, then
`(autoregStep, Z)` is strongly stable under `μ`. -/
theorem autoreg_isStronglyStable_banach {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℤ → Ω → (E →L[ℝ] E) × E} (hZ : IsTwoSidedErgodicProcess Z μ)
    (hA_posLog : Integrable (fun ω ↦ Real.posLog ‖(Z 0 ω).1‖) μ)
    (hB_posLog : Integrable (fun ω ↦ Real.posLog ‖(Z 0 ω).2‖) μ) {n : ℕ}
    (hlya : (∫⁻ ω, ENNReal.ofReal
        (max (MeasureTheory.erealLog ‖autoregNegProd (fun i ω' ↦ (Z i ω').1) n ω‖).toReal 0) ∂μ) <
      ∫⁻ ω, (-MeasureTheory.erealLog ‖autoregNegProd (fun i ω' ↦ (Z i ω').1) n ω‖).toENNReal ∂μ) :
    IsStronglyStable autoregStep Z μ := by
  let A : ℤ → Ω → E →L[ℝ] E := fun i ω ↦ (Z i ω).1
  have hZ_stat := hZ.isTwoSidedStationaryProcess
  have hF0_posLog : Integrable (fun ω ↦ Real.posLog ‖autoregStep (0 : E) (Z 1 ω)‖) μ := by
    have hφ : Measurable (fun ab : (E →L[ℝ] E) × E ↦ Real.posLog ‖ab.2‖) :=
      Real.continuous_posLog.measurable.comp (continuous_norm.measurable.comp measurable_snd)
    have h1 : Integrable (fun ω ↦ Real.posLog ‖(Z 1 ω).2‖) μ :=
      ((hZ_stat.identDistrib_coord 0 1).comp hφ).integrable_iff.mp hB_posLog
    simpa only [autoregStep_zero] using h1
  have hlip_ne_top : ∀ᵐ ω ∂μ, lipSeminorm (fun x : E ↦ autoregStep x (Z 1 ω)) ≠ ⊤ :=
    Eventually.of_forall fun _ ↦ by rw [lipSeminorm_autoregStep]; exact eNorm_ne_top
  have hlip_posLog : Integrable
      (fun ω ↦ Real.posLog (lipSeminorm fun x : E ↦ autoregStep x (Z 1 ω)).toReal) μ := by
    have hφ : Measurable (fun ab : (E →L[ℝ] E) × E ↦ Real.posLog ‖ab.1‖) :=
      Real.continuous_posLog.measurable.comp (continuous_norm.measurable.comp measurable_fst)
    refine (((hZ_stat.identDistrib_coord 0 1).comp hφ).integrable_iff.mp hA_posLog).congr
      (Eventually.of_forall fun _ ↦ ?_)
    simp only [Function.comp_apply, lipSeminorm_autoregStep, ← ofReal_norm,
      ENNReal.toReal_ofReal (norm_nonneg _)]
  refine isStronglyStable_of_longRunContraction hZ measurable_uncurry_autoregStep
    continuous_autoregStep_left hF0_posLog hlip_ne_top hlip_posLog (Nat.succ_pos n) ?_
  have hid_norm := identDistrib_norm_autoregNegProd_autoregProd
    (hZ_stat.comp_measurable measurable_fst) n
  have hpos_meas :
      Measurable (fun t : ℝ ↦ ENNReal.ofReal (max (MeasureTheory.erealLog t).toReal 0)) :=
    ENNReal.measurable_ofReal.comp
      ((MeasureTheory.measurable_erealLog.ereal_toReal).max measurable_const)
  have hneg_meas : Measurable (fun t : ℝ ↦ (-MeasureTheory.erealLog t).toENNReal) :=
    MeasureTheory.measurable_erealLog.neg.ereal_toENNReal
  have hlog_eq : ∀ ω, ennrealLog (lipSeminorm (iterSteps autoregStep Z 0 (n + 1) ω)) =
      MeasureTheory.erealLog ‖autoregProd A 0 (n + 1) ω‖ := fun ω ↦ by
    rw [lipSeminorm_iterSteps_autoregStep, ← ofReal_norm, ennrealLog_ofReal (norm_nonneg _)]
  have hlhs : (∫⁻ ω, ENNReal.ofReal
      (max (ennrealLog (lipSeminorm (iterSteps autoregStep Z 0 (n + 1) ω))).toReal 0) ∂μ) =
      ∫⁻ ω, ENNReal.ofReal
        (max (MeasureTheory.erealLog ‖autoregNegProd A n ω‖).toReal 0) ∂μ := by
    simp_rw [hlog_eq]; exact ((hid_norm.comp hpos_meas).lintegral_eq).symm
  have hrhs : (∫⁻ ω, (-ennrealLog (lipSeminorm (iterSteps autoregStep Z 0 (n + 1) ω))).toENNReal
      ∂μ) = ∫⁻ ω, (-MeasureTheory.erealLog ‖autoregNegProd A n ω‖).toENNReal ∂μ := by
    simp_rw [hlog_eq]; exact ((hid_norm.comp hneg_meas).lintegral_eq).symm
  rwa [hlhs, hrhs]

/-- Strong stability of generalized autoregression on `EuclideanSpace ℝ (Fin d)` for a two-sided
stationary and ergodic pair `Z_i = (A_i, B_i)` satisfying $\mathbb{E}[\log^+ \|A_0\|] < \infty$,
$\mathbb{E}[\log^+ |B_0|] < \infty$, and $\mathbb{E}[\log \|A_0 \cdots A_{-n}\|] < 0$ for some
`n : ℕ`. -/
theorem autoreg_isStronglyStable {Ω : Type*} {d : ℕ} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℤ → Ω → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)}
    (hZ : IsTwoSidedErgodicProcess Z μ)
    (hA_posLog : Integrable (fun ω ↦ Real.posLog ‖(Z 0 ω).1‖) μ)
    (hB_posLog : Integrable (fun ω ↦ Real.posLog ‖(Z 0 ω).2‖) μ) {n : ℕ}
    (hlya : (∫⁻ ω, ENNReal.ofReal
        (max (MeasureTheory.erealLog ‖autoregNegProd (fun i ω' ↦ (Z i ω').1) n ω‖).toReal 0) ∂μ) <
      ∫⁻ ω, (-MeasureTheory.erealLog ‖autoregNegProd (fun i ω' ↦ (Z i ω').1) n ω‖).toENNReal ∂μ) :
    IsStronglyStable autoregStep Z μ :=
  autoreg_isStronglyStable_banach hZ hA_posLog hB_posLog hlya

/-- Integrable real-logarithm specialization of `autoreg_isStronglyStable_banach` when
`‖autoregNegProd A n ω‖ ≠ 0` `μ`-a.s. and `∫ ω, Real.log ‖autoregNegProd A n ω‖ ∂μ < 0`. -/
theorem autoreg_isStronglyStable_log_lt_zero {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℤ → Ω → (E →L[ℝ] E) × E} (hZ : IsTwoSidedErgodicProcess Z μ)
    (hA_posLog : Integrable (fun ω ↦ Real.posLog ‖(Z 0 ω).1‖) μ)
    (hB_posLog : Integrable (fun ω ↦ Real.posLog ‖(Z 0 ω).2‖) μ) {n : ℕ}
    (hne_zero : ∀ᵐ ω ∂μ, ‖autoregNegProd (fun i ω' ↦ (Z i ω').1) n ω‖ ≠ 0)
    (hlog_int : Integrable (fun ω ↦ Real.log ‖autoregNegProd (fun i ω' ↦ (Z i ω').1) n ω‖) μ)
    (hlog_neg : ∫ ω, Real.log ‖autoregNegProd (fun i ω' ↦ (Z i ω').1) n ω‖ ∂μ < 0) :
    IsStronglyStable autoregStep Z μ :=
  autoreg_isStronglyStable_banach hZ hA_posLog hB_posLog
    (lintegral_erealLog_lt_of_integral_log_neg
      (hne_zero.mono fun _ h ↦ lt_of_le_of_ne (norm_nonneg _) h.symm) hlog_int hlog_neg)

private lemma isStronglyStable_autoregMatrixStep_of_clm {Ω : Type*} {d : ℕ} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ℤ → Ω → Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d)}
    (hStable : IsStronglyStable autoregStep
      (fun i ω ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (Z i ω).1, (Z i ω).2)) μ) :
    IsStronglyStable autoregMatrixStep Z μ := by
  obtain ⟨VStar, hErg, hConv⟩ := isStronglyStable_iff.mp hStable
  have htraj : ∀ V : Ω → EuclideanSpace ℝ (Fin d),
      forwardIterRand autoregMatrixStep Z V = forwardIterRand autoregStep
        (fun i ω ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (Z i ω).1, (Z i ω).2)) V := by
    intro V; funext m; funext ω
    rw [forwardIterRand_def, forwardIterRand_def, forwardIter_def, forwardIter_def]
    exact iterSteps_autoregMatrixStep_eq Z 0 m ω (V ω)
  refine isStronglyStable_iff.mpr ⟨VStar, ?_, fun V hV ↦ ?_⟩
  · rwa [htraj VStar]
  · simpa only [htraj V, htraj VStar] using hConv V hV

/-- Strong stability of `autoregMatrixStep` on `Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d)`
under two-sided ergodicity, positive-log operator-norm and vector-norm integrability, and negative
expected extended log-operator-norm of the matrix product `autoregNegMatrixProd`. -/
theorem autoregMatrix_isStronglyStable {Ω : Type*} {d : ℕ} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℤ → Ω → Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d)}
    (hZ : IsTwoSidedErgodicProcess Z μ)
    (hM_posLog : Integrable
      (fun ω ↦ Real.posLog ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (Z 0 ω).1‖) μ)
    (hB_posLog : Integrable (fun ω ↦ Real.posLog ‖(Z 0 ω).2‖) μ) {n : ℕ}
    (hlya : (∫⁻ ω, ENNReal.ofReal (max (MeasureTheory.erealLog
        ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (autoregNegMatrixProd (fun i ω' ↦ (Z i ω').1) n ω)‖).toReal 0) ∂μ) <
      ∫⁻ ω, (-MeasureTheory.erealLog
        ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (autoregNegMatrixProd (fun i ω' ↦ (Z i ω').1) n ω)‖).toENNReal ∂μ) :
    IsStronglyStable autoregMatrixStep Z μ := by
  have hmap_meas : Measurable
      (fun ab : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) ab.1, ab.2)) :=
    ((measurable_toEuclideanCLM d).comp measurable_fst).prodMk measurable_snd
  exact isStronglyStable_autoregMatrixStep_of_clm (autoreg_isStronglyStable
    (hZ.comp_measurable hmap_meas) hM_posLog hB_posLog
    (by simpa only [toEuclideanCLM_autoregNegMatrixProd] using hlya))

/-- Integrable real-logarithm matrix specialization of `autoregMatrix_isStronglyStable`. -/
theorem autoregMatrix_isStronglyStable_log_lt_zero {Ω : Type*} {d : ℕ} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℤ → Ω → Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d)}
    (hZ : IsTwoSidedErgodicProcess Z μ)
    (hM_posLog : Integrable
      (fun ω ↦ Real.posLog ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (Z 0 ω).1‖) μ)
    (hB_posLog : Integrable (fun ω ↦ Real.posLog ‖(Z 0 ω).2‖) μ) {n : ℕ}
    (hne_zero : ∀ᵐ ω ∂μ,
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (autoregNegMatrixProd (fun i ω' ↦ (Z i ω').1) n ω)‖ ≠ 0)
    (hlog_int : Integrable (fun ω ↦ Real.log
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (autoregNegMatrixProd (fun i ω' ↦ (Z i ω').1) n ω)‖) μ)
    (hlog_neg : ∫ ω, Real.log
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (autoregNegMatrixProd (fun i ω' ↦ (Z i ω').1) n ω)‖ ∂μ < 0) :
    IsStronglyStable autoregMatrixStep Z μ := by
  have hmap_meas : Measurable
      (fun ab : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) ab.1, ab.2)) :=
    ((measurable_toEuclideanCLM d).comp measurable_fst).prodMk measurable_snd
  exact isStronglyStable_autoregMatrixStep_of_clm (autoreg_isStronglyStable_log_lt_zero
    (hZ.comp_measurable hmap_meas) hM_posLog hB_posLog
    (by simpa only [toEuclideanCLM_autoregNegMatrixProd] using hne_zero)
    (by simpa only [toEuclideanCLM_autoregNegMatrixProd] using hlog_int)
    (by simpa only [toEuclideanCLM_autoregNegMatrixProd] using hlog_neg))

end Proposition3StrongStability

section Remark5FurstenbergKesten

/-- Path-space extended log-operator-norm cocycle $F_n(\mathbf{x}) = \log \|x_n \cdots x_1\|$ on
`ℤ → E →L[ℝ] E`. -/
noncomputable def autoregPathLogCocycle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (x : ℤ → E →L[ℝ] E) : EReal :=
  MeasureTheory.erealLog ‖autoregProd (fun i y ↦ y i) 0 n x‖

/-- Definitional expansion of `autoregPathLogCocycle`. -/
lemma autoregPathLogCocycle_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (x : ℤ → E →L[ℝ] E) :
    autoregPathLogCocycle n x = MeasureTheory.erealLog ‖autoregProd (fun i y ↦ y i) 0 n x‖ := by
  rfl

/-- Canonical top Lyapunov exponent $E \in [-\infty, \infty)$ of a two-sided random continuous
linear operator sequence `A` under `μ`. -/
noncomputable def autoregLyapunovExponent {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (A : ℤ → Ω → E →L[ℝ] E) (μ : Measure Ω) : EReal :=
  ⨅ M : ℕ, (subadditiveConstant (truncatedCocycle (autoregPathLogCocycle (E := E)) M)
    (twoSidedPathLaw μ A) : EReal)

/-- Definitional expansion of `autoregLyapunovExponent`. -/
lemma autoregLyapunovExponent_def {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (A : ℤ → Ω → E →L[ℝ] E) (μ : Measure Ω) :
    autoregLyapunovExponent A μ =
      ⨅ M : ℕ, (subadditiveConstant (truncatedCocycle (autoregPathLogCocycle (E := E)) M)
        (twoSidedPathLaw μ A) : EReal) := by rfl

/-- The top Lyapunov exponent `autoregLyapunovExponent A μ` is strictly less than `⊤`. -/
theorem autoregLyapunovExponent_lt_top {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (A : ℤ → Ω → E →L[ℝ] E) (μ : Measure Ω) :
    autoregLyapunovExponent A μ < ⊤ :=
  autoregLyapunovExponent_def A μ ▸ (iInf_le (fun M : ℕ ↦ (subadditiveConstant
    (truncatedCocycle (autoregPathLogCocycle (E := E)) M)
      (twoSidedPathLaw μ A) : EReal)) 0).trans_lt (EReal.coe_lt_top _)

/-- The top Lyapunov exponent `autoregLyapunovExponent A μ` is never `⊤`. -/
theorem autoregLyapunovExponent_ne_top {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (A : ℤ → Ω → E →L[ℝ] E) (μ : Measure Ω) :
    autoregLyapunovExponent A μ ≠ ⊤ :=
  (autoregLyapunovExponent_lt_top A μ).ne

section LyapunovConvergence
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℤ → Ω → E →L[ℝ] E}

omit [IsProbabilityMeasure μ] in
private lemma isExtendedSubadditiveCocycle_autoregPathLogCocycle
    (hA : IsTwoSidedStationaryProcess A μ)
    (hA_posLog : Integrable (fun ω ↦ Real.posLog ‖A 0 ω‖) μ) :
    IsExtendedSubadditiveCocycle (twoSidedShift (E →L[ℝ] E))
      (autoregPathLogCocycle (E := E)) (twoSidedPathLaw μ A) := by
  have hmeas : ∀ ⦃n : ℕ⦄, 1 ≤ n → Measurable (autoregPathLogCocycle (E := E) n) := fun n _ ↦ by
    rw [show autoregPathLogCocycle (E := E) n =
        fun x ↦ MeasureTheory.erealLog ‖autoregProd (fun i y ↦ y i) 0 n x‖ from
      funext fun x ↦ autoregPathLogCocycle_def n x]
    exact MeasureTheory.measurable_erealLog.comp
      (measurable_norm_autoregProd (fun i ↦ measurable_pi_apply i) 0 n)
  have hnt : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ x : ℤ → E →L[ℝ] E, autoregPathLogCocycle n x ≠ ⊤ :=
    fun _ _ _ ↦ MeasureTheory.erealLog_ne_top _
  have hint : Integrable (fun x ↦ max (autoregPathLogCocycle (E := E) 1 x).toReal 0)
      (twoSidedPathLaw μ A) := by
    have hm1 : Measurable (fun x : ℤ → E →L[ℝ] E ↦ max (autoregPathLogCocycle 1 x).toReal 0) :=
      ((hmeas le_rfl).ereal_toReal).max measurable_const
    rw [twoSidedPathLaw_def, integrable_map_measure hm1.aestronglyMeasurable hA.aemeasurable_path]
    have hφ : Measurable (fun L : E →L[ℝ] E ↦ Real.posLog ‖L‖) :=
      Real.continuous_posLog.measurable.comp continuous_norm.measurable
    refine (((hA.identDistrib_coord 0 1).comp hφ).integrable_iff.mp hA_posLog).congr
      (Eventually.of_forall fun ω ↦ ?_)
    change Real.posLog ‖A 1 ω‖ =
      max (MeasureTheory.erealLog ‖autoregProd (fun i y ↦ y i) 0 1 (fun i ↦ A i ω)‖).toReal 0
    simp only [autoregProd_one, zero_add]
    rcases eq_or_lt_of_le (norm_nonneg (A 1 ω)) with h0 | hpos
    · rw [← h0]; simp [MeasureTheory.erealLog_zero, Real.posLog_def]
    · rw [MeasureTheory.erealLog_of_pos hpos, EReal.toReal_coe, Real.posLog_def]
      exact max_comm 0 (Real.log ‖A 1 ω‖)
  refine IsExtendedSubadditiveCocycle.of_forall_le hmeas hnt hint fun m n _ _ x ↦ ?_
  have hshift : ∀ k : ℕ, autoregProd (fun i y ↦ y i) (0 + (m : ℤ)) k x =
      autoregProd (fun i y ↦ y i) 0 k ((twoSidedShift (E →L[ℝ] E))^[m] x) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hidx : 0 + (m : ℤ) + (k : ℤ) + 1 = 0 + (k : ℤ) + 1 + (m : ℤ) := by omega
      rw [autoregProd_succ, autoregProd_succ, ih, twoSidedShift_iterate_apply, hidx]
  have hnorm_le : ‖autoregProd (fun i y ↦ y i) 0 (m + n) x‖ ≤
      ‖autoregProd (fun i y ↦ y i) 0 m x‖ *
        ‖autoregProd (fun i y ↦ y i) 0 n ((twoSidedShift (E →L[ℝ] E))^[m] x)‖ := by
    rw [autoregProd_add, hshift n, mul_comm]; exact ContinuousLinearMap.opNorm_comp_le _ _
  exact (MeasureTheory.erealLog_mono hnorm_le).trans_eq
    (MeasureTheory.erealLog_mul (norm_nonneg _) (norm_nonneg _))

private lemma ae_extendedSubadditiveLimit_eq_autoregLyapunovExponent
    (hA : IsTwoSidedErgodicProcess A μ)
    (hA_posLog : Integrable (fun ω ↦ Real.posLog ‖A 0 ω‖) μ) :
    ∀ᵐ x ∂(twoSidedPathLaw μ A),
      extendedSubadditiveLimit (twoSidedShift (E →L[ℝ] E))
        (autoregPathLogCocycle (E := E)) (twoSidedPathLaw μ A) x =
        autoregLyapunovExponent A μ := by
  let ρ := twoSidedPathLaw μ A
  have hmp := hA.isTwoSidedStationaryProcess.measurePreserving_twoSidedShift
  have hcoc := isExtendedSubadditiveCocycle_autoregPathLogCocycle hA.isTwoSidedStationaryProcess
    hA_posLog
  have hall : ∀ᵐ x ∂ρ, ∀ M : ℕ,
      subadditiveLimit (twoSidedShift (E →L[ℝ] E))
        (truncatedCocycle (autoregPathLogCocycle (E := E)) M) ρ x =
        subadditiveConstant (truncatedCocycle (autoregPathLogCocycle (E := E)) M) ρ :=
    ae_all_iff.mpr fun M ↦ hA.ergodic_twoSidedShift.subadditiveLimit_ae_eq_subadditiveConstant
      (hmp.isSubadditiveCocycle_truncatedCocycle hcoc M)
      (hmp.bddBelow_integral_div_truncatedCocycle hcoc M)
  filter_upwards [hall] with x hx
  rw [extendedSubadditiveLimit_def, autoregLyapunovExponent_def]
  exact iInf_congr fun M ↦ by dsimp only [ρ] at hx; rw [hx M]

private lemma inv_natCast_mul_erealLog_eq_div {t : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (((n : ℝ)⁻¹ : ℝ) : EReal) * MeasureTheory.erealLog t =
      MeasureTheory.erealLog t / (n : EReal) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases le_or_gt t 0 with ht | ht
  · rw [MeasureTheory.erealLog_of_nonpos ht,
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hn_pos)),
      show (n : EReal) = ((n : ℝ) : EReal) by simp,
      EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hn_pos) (EReal.coe_ne_top _)]
  · rw [MeasureTheory.erealLog_of_pos ht, show (n : EReal) = ((n : ℝ) : EReal) by simp,
      ← EReal.coe_mul, ← EReal.coe_div, div_eq_inv_mul]

/-- Furstenberg–Kesten almost sure convergence to `autoregLyapunovExponent A μ`: for any two-sided
stationary and ergodic operator sequence `A` on a real separable normed space `E` with
`Integrable (fun ω ↦ Real.posLog ‖A 0 ω‖) μ`,
$\frac{1}{n} \log \|A_n A_{n-1} \cdots A_1\| \to \mathrm{autoregLyapunovExponent}(A, \mu)$
`μ`-almost surely as $n \to \infty$. -/
theorem ae_tendsto_autoregLyapunovExponent (hA : IsTwoSidedErgodicProcess A μ)
    (hA_posLog : Integrable (fun ω ↦ Real.posLog ‖A 0 ω‖) μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * MeasureTheory.erealLog ‖autoregProd A 0 n ω‖)
      atTop (𝓝 (autoregLyapunovExponent A μ)) := by
  let ρ := twoSidedPathLaw μ A
  have hstat := hA.isTwoSidedStationaryProcess
  have hcoc := isExtendedSubadditiveCocycle_autoregPathLogCocycle hstat hA_posLog
  have hpath : ∀ᵐ x ∂ρ, Tendsto
      (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
        MeasureTheory.erealLog ‖autoregProd (fun i y ↦ y i) 0 n x‖)
      atTop (𝓝 (autoregLyapunovExponent A μ)) := by
    filter_upwards [ae_tendsto_extendedSubadditiveLimit hstat.measurePreserving_twoSidedShift hcoc,
      ae_extendedSubadditiveLimit_eq_autoregLyapunovExponent hA hA_posLog] with x hx_tend hx_eq
    exact hx_eq ▸ hx_tend.congr' ((eventually_ge_atTop 1).mono fun n hn ↦
      (inv_natCast_mul_erealLog_eq_div hn).symm)
  let W : ℤ → Ω → E →L[ℝ] E := fun j ↦ (hstat.aemeasurable j).mk (A j)
  have hAW : (fun ω j ↦ A j ω) =ᵐ[μ] (fun ω j ↦ W j ω) :=
    (ae_all_iff.mpr fun j ↦ (hstat.aemeasurable j).ae_eq_mk).mono fun _ h ↦ funext h
  have hmp : MeasurePreserving (fun ω j ↦ W j ω) μ ρ :=
    ⟨Measurable.of_eval fun j ↦ (hstat.aemeasurable j).measurable_mk,
      (Measure.map_congr hAW.symm).trans (twoSidedPathLaw_def μ A).symm⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae hpath, hAW] with ω hω heq
  rw [← heq] at hω
  exact hω.congr fun n ↦ by
    rw [show (fun j ↦ A j ω) = twoSidedProcessShift A 0 ω from funext fun _ ↦ by simp,
      autoregProd_coord_shift]

/-- Existential Furstenberg–Kesten theorem: under two-sided ergodicity of `A` and
`Integrable (fun ω ↦ Real.posLog ‖A 0 ω‖) μ`, there exists a constant `E_lyap : EReal`
(`E_lyap < ⊤`) such that
$\lim_{n \to \infty} \frac{1}{n} \log \|A_n A_{n-1} \cdots A_1\| = E_{\mathrm{lyap}}$
`μ`-almost surely. -/
theorem exists_autoregLyapunovExponent (hA : IsTwoSidedErgodicProcess A μ)
    (hA_posLog : Integrable (fun ω ↦ Real.posLog ‖A 0 ω‖) μ) :
    ∃ E_lyap : EReal, E_lyap < ⊤ ∧ ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * MeasureTheory.erealLog ‖autoregProd A 0 n ω‖)
      atTop (𝓝 E_lyap) :=
  ⟨autoregLyapunovExponent A μ, autoregLyapunovExponent_lt_top A μ,
    ae_tendsto_autoregLyapunovExponent hA hA_posLog⟩

/-- Whenever some backward product `autoregNegProd A n` has negative expected extended log-norm,
the top Lyapunov exponent `autoregLyapunovExponent A μ` is strictly negative (`< 0`). -/
theorem autoregLyapunovExponent_neg_of_lya (hA : IsTwoSidedErgodicProcess A μ)
    (hA_posLog : Integrable (fun ω ↦ Real.posLog ‖A 0 ω‖) μ) {n : ℕ}
    (hlya : (∫⁻ ω, ENNReal.ofReal
        (max (MeasureTheory.erealLog ‖autoregNegProd A n ω‖).toReal 0) ∂μ) <
      ∫⁻ ω, (-MeasureTheory.erealLog ‖autoregNegProd A n ω‖).toENNReal ∂μ) :
    autoregLyapunovExponent A μ < 0 := by
  let ρ := twoSidedPathLaw μ A
  have hstat := hA.isTwoSidedStationaryProcess
  have hcoc := isExtendedSubadditiveCocycle_autoregPathLogCocycle hstat hA_posLog
  have hid := identDistrib_norm_autoregNegProd_autoregProd hstat n
  have hpos_meas :
      Measurable (fun t : ℝ ↦ ENNReal.ofReal (max (MeasureTheory.erealLog t).toReal 0)) :=
    ENNReal.measurable_ofReal.comp
      ((MeasureTheory.measurable_erealLog.ereal_toReal).max measurable_const)
  have hneg_meas : Measurable (fun t : ℝ ↦ (-MeasureTheory.erealLog t).toENNReal) :=
    MeasureTheory.measurable_erealLog.neg.ereal_toENNReal
  have hmp_pos : Measurable (fun x : ℤ → E →L[ℝ] E ↦
      ENNReal.ofReal (max (autoregPathLogCocycle (n + 1) x).toReal 0)) :=
    ENNReal.measurable_ofReal.comp (((hcoc.measurable (Nat.succ_pos n)).ereal_toReal).max
      measurable_const)
  have hmp_neg : Measurable (fun x : ℤ → E →L[ℝ] E ↦
      (-autoregPathLogCocycle (E := E) (n + 1) x).toENNReal) :=
    (hcoc.measurable (Nat.succ_pos n)).neg.ereal_toENNReal
  have hneg_ρ : (∫⁻ x, ENNReal.ofReal (max (autoregPathLogCocycle (n + 1) x).toReal 0) ∂ρ) <
      ∫⁻ x, (-autoregPathLogCocycle (n + 1) x).toENNReal ∂ρ := by
    dsimp only [ρ]
    rw [twoSidedPathLaw_def, lintegral_map' hmp_pos.aemeasurable hstat.aemeasurable_path,
      lintegral_map' hmp_neg.aemeasurable hstat.aemeasurable_path]
    have hcoord : ∀ ω, autoregPathLogCocycle (n + 1) (fun i ↦ A i ω) =
        MeasureTheory.erealLog ‖autoregProd A 0 (n + 1) ω‖ := fun ω ↦ by
      rw [autoregPathLogCocycle_def,
        show (fun i ↦ A i ω) = twoSidedProcessShift A 0 ω from funext fun _ ↦ by simp,
        autoregProd_coord_shift]
    simp_rw [hcoord]
    have hl : (∫⁻ a, ENNReal.ofReal
        (max (MeasureTheory.erealLog ‖autoregProd A 0 (n + 1) a‖).toReal 0) ∂μ) =
        ∫⁻ a, ENNReal.ofReal
          (max (MeasureTheory.erealLog ‖autoregNegProd A n a‖).toReal 0) ∂μ :=
      ((hid.comp hpos_meas).lintegral_eq).symm
    have hr : (∫⁻ a, (-MeasureTheory.erealLog ‖autoregProd A 0 (n + 1) a‖).toENNReal ∂μ) =
        ∫⁻ a, (-MeasureTheory.erealLog ‖autoregNegProd A n a‖).toENNReal ∂μ :=
      ((hid.comp hneg_meas).lintegral_eq).symm
    rwa [hl, hr]
  obtain ⟨c, hc_neg, hc_ae⟩ :=
    hA.ergodic_twoSidedShift.exists_neg_bound_extendedSubadditiveLimit hcoc (Nat.succ_pos n)
      hneg_ρ
  have hcomb : ∀ᵐ _ ∂ρ, autoregLyapunovExponent A μ ≤ (c : EReal) := by
    filter_upwards [ae_extendedSubadditiveLimit_eq_autoregLyapunovExponent hA hA_posLog,
      hc_ae] with _ hx hle
    rwa [← hx]
  exact lt_of_le_of_lt hcomb.exists.choose_spec (EReal.coe_neg'.mpr hc_neg)

end LyapunovConvergence

/-- Matrix specialization of the Furstenberg–Kesten theorem for square matrix processes
`M : ℤ → Ω → Matrix (Fin d) (Fin d) ℝ`. -/
theorem exists_autoregMatrixLyapunovExponent {Ω : Type*} {d : ℕ} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℤ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM : IsTwoSidedErgodicProcess M μ)
    (hM_posLog : Integrable
      (fun ω ↦ Real.posLog ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (M 0 ω)‖) μ) :
    ∃ E_lyap : EReal, E_lyap < ⊤ ∧ ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * MeasureTheory.erealLog
        ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (autoregMatrixProd M 0 n ω)‖)
      atTop (𝓝 E_lyap) := by
  obtain ⟨E_lyap, hlt, hae⟩ := exists_autoregLyapunovExponent
    (hM.comp_measurable (measurable_toEuclideanCLM d)) hM_posLog
  exact ⟨E_lyap, hlt, hae.mono fun _ hω ↦ hω.congr fun _ ↦ by rw [toEuclideanCLM_autoregMatrixProd]⟩

end Remark5FurstenbergKesten

section LeastSquaresSGDAndWitness

/-- Constant-gain stochastic gradient recursion step
$F_{\mathrm{SGD}}(x, (A, V)) = x - \lambda (A x - V)$ for least-squares regression. -/
def autoregLeastSquaresStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam : ℝ) (x : E) (av : (E →L[ℝ] E) × E) : E :=
  x - lam • (av.1 x - av.2)

/-- Definitional expansion of `autoregLeastSquaresStep`. -/
lemma autoregLeastSquaresStep_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam : ℝ) (x : E) (av : (E →L[ℝ] E) × E) :
    autoregLeastSquaresStep lam x av = x - lam • (av.1 x - av.2) := by rfl

/-- Exact representation of `autoregLeastSquaresStep` as an instance of `autoregStep` with
operator $I - \lambda A$ and offset $\lambda V$. -/
theorem autoregLeastSquaresStep_eq_autoregStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam : ℝ) (x : E) (av : (E →L[ℝ] E) × E) :
    autoregLeastSquaresStep lam x av =
      autoregStep x (ContinuousLinearMap.id ℝ E - lam • av.1, lam • av.2) := by
  rw [autoregLeastSquaresStep_def, autoregStep_def]
  simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, smul_sub, sub_sub_eq_add_sub]
  abel

/-- Polyak–Ruppert Cesàro trajectory average $\bar{X}_n = \frac{1}{n} \sum_{i=1}^n X_i$. -/
noncomputable def autoregCesaroAvg {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) : E :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, X i ω

/-- Definitional expansion of `autoregCesaroAvg`. -/
lemma autoregCesaroAvg_def {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    autoregCesaroAvg X n ω = (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, X i ω := by rfl

private lemma opNorm_toEuclideanCLM_diagonal_fin2 (a b : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal ![a, b])‖ = max |a| |b| := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal, Pi.norm_def]
  have hsup : (Finset.univ : Finset (Fin 2)).sup (fun i ↦ ‖(![a, b] : Fin 2 → ℝ) i‖₊) =
      max ‖a‖₊ ‖b‖₊ := by
    rw [Fin.univ_succ, Finset.sup_cons, Finset.sup_map, Fin.univ_succ, Finset.sup_cons]; simp
  rw [hsup, NNReal.coe_max, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs]

/-- Genuine two-dimensional random matrix autoregression witness on `EuclideanSpace ℝ (Fin 2)`
driven by i.i.d. fair coin flips (`diag(2, 1/16)` and `diag(1/16, 2)`): every single matrix has
operator norm `‖(Z i ω).1‖ = 2 > 1` everywhere (so one-step contraction fails with
`∫ log ‖A_0‖ = log 2 > 0`), yet the two-step backward product `A_0 A_{-1}` (`n = 1`) satisfies
`∫ log ‖A_0 A_{-1}‖ = -(1 / 2) * log 2 < 0`, yielding both `IsStronglyStable` and a strictly
negative top Lyapunov exponent. -/
theorem exists_autoreg_twoStep_witness :
    ∃ (μ : Measure (ℤ → Bool))
      (Z : ℤ → (ℤ → Bool) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧ IsTwoSidedErgodicProcess Z μ ∧
      Integrable (fun ω ↦ Real.posLog ‖(Z 0 ω).1‖) μ ∧
      Integrable (fun ω ↦ Real.posLog ‖(Z 0 ω).2‖) μ ∧
      (∀ i : ℤ, ∀ ω : ℤ → Bool, ‖(Z i ω).1‖ = 2) ∧
      0 < ∫ ω, Real.log ‖(Z 0 ω).1‖ ∂μ ∧
      Integrable (fun ω ↦ Real.log ‖autoregNegProd (fun i ω' ↦ (Z i ω').1) 1 ω‖) μ ∧
      ∫ ω, Real.log ‖autoregNegProd (fun i ω' ↦ (Z i ω').1) 1 ω‖ ∂μ < 0 ∧
      autoregLyapunovExponent (fun i ω' ↦ (Z i ω').1) μ < 0 ∧
      IsStronglyStable autoregStep Z μ := by
  let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
  let matStep : Bool → Matrix (Fin 2) (Fin 2) ℝ :=
    fun b ↦ if b then Matrix.diagonal ![1 / 16, 2] else Matrix.diagonal ![2, 1 / 16]
  let A_step : Bool → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun b ↦ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (matStep b)
  let B_step : Bool → EuclideanSpace ℝ (Fin 2) :=
    fun b ↦ if b then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
  let Z : ℤ → (ℤ → Bool) →
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) :=
    fun i ω ↦ (A_step (ω i), B_step (ω i))
  have hZ_erg : IsTwoSidedErgodicProcess Z μ :=
    isTwoSidedErgodicProcess_coinFlip.comp_measurable
      (measurable_of_countable fun b : Bool ↦ (A_step b, B_step b))
  have hnorm_A : ∀ b : Bool, ‖A_step b‖ = 2 := fun b ↦ by
    cases b <;>
      simp only [A_step, matStep, Bool.false_eq_true, ↓reduceIte,
        opNorm_toEuclideanCLM_diagonal_fin2] <;> norm_num
  have hnorm_B : ∀ b : Bool, ‖B_step b‖ = 1 := fun b ↦ by
    cases b <;> simp [B_step, PiLp.norm_single]
  have hA_posLog : Integrable (fun ω ↦ Real.posLog ‖(Z 0 ω).1‖) μ := by
    rw [show (fun ω : ℤ → Bool ↦ Real.posLog ‖(Z 0 ω).1‖) = fun _ ↦ Real.posLog 2 from
      funext fun ω ↦ by dsimp [Z]; rw [hnorm_A]]
    exact integrable_const _
  have hB_posLog : Integrable (fun ω ↦ Real.posLog ‖(Z 0 ω).2‖) μ := by
    rw [show (fun ω : ℤ → Bool ↦ Real.posLog ‖(Z 0 ω).2‖) = fun _ ↦ 0 from
      funext fun ω ↦ by dsimp [Z]; rw [hnorm_B]; simp]
    exact integrable_zero _ _ _
  have hlog1_pos : 0 < ∫ ω, Real.log ‖(Z 0 ω).1‖ ∂μ := by
    rw [show (fun ω : ℤ → Bool ↦ Real.log ‖(Z 0 ω).1‖) = fun _ ↦ Real.log 2 from
      funext fun ω ↦ by dsimp [Z]; rw [hnorm_A], integral_const, probReal_univ, one_smul]
    exact Real.log_pos (by norm_num)
  let prodNorm : Bool × Bool → ℝ := fun p ↦ if p.1 == p.2 then 4 else 1 / 8
  have hprod_eq : ∀ ω : ℤ → Bool,
      ‖autoregNegProd (fun i ω' ↦ (Z i ω').1) 1 ω‖ = prodNorm (ω 0, ω (-1)) := fun ω ↦ by
    change ‖(A_step (ω 0)).comp (A_step (ω (-1)))‖ = prodNorm (ω 0, ω (-1))
    rw [← ContinuousLinearMap.mul_def, ← map_mul]
    cases ω 0 <;> cases ω (-1) <;>
      simp only [matStep, prodNorm, Bool.false_eq_true, ↓reduceIte, Matrix.diagonal_mul_diagonal]
    · rw [show (fun i : Fin 2 ↦ (![2, 1 / 16] : Fin 2 → ℝ) i * (![2, 1 / 16] : Fin 2 → ℝ) i) =
          ![4, 1 / 256] by ext i; fin_cases i <;> norm_num, opNorm_toEuclideanCLM_diagonal_fin2]
      norm_num
    · rw [show (fun i : Fin 2 ↦ (![2, 1 / 16] : Fin 2 → ℝ) i * (![1 / 16, 2] : Fin 2 → ℝ) i) =
          ![1 / 8, 1 / 8] by ext i; fin_cases i <;> norm_num, opNorm_toEuclideanCLM_diagonal_fin2]
      norm_num
    · rw [show (fun i : Fin 2 ↦ (![1 / 16, 2] : Fin 2 → ℝ) i * (![2, 1 / 16] : Fin 2 → ℝ) i) =
          ![1 / 8, 1 / 8] by ext i; fin_cases i <;> norm_num, opNorm_toEuclideanCLM_diagonal_fin2]
      norm_num
    · rw [show (fun i : Fin 2 ↦ (![1 / 16, 2] : Fin 2 → ℝ) i * (![1 / 16, 2] : Fin 2 → ℝ) i) =
          ![1 / 256, 4] by ext i; fin_cases i <;> norm_num, opNorm_toEuclideanCLM_diagonal_fin2]
      norm_num
  have hprod_pos : ∀ ω : ℤ → Bool, 0 < ‖autoregNegProd (fun i ω' ↦ (Z i ω').1) 1 ω‖ := fun ω ↦ by
    rw [hprod_eq]; cases ω 0 <;> cases ω (-1) <;> norm_num [prodNorm]
  have hpair_meas : Measurable (fun ω : ℤ → Bool ↦ (ω 0, ω (-1))) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply (-1))
  have hcoord_indep : iIndepFun (fun (i : ℤ) (ω : ℤ → Bool) ↦ ω i) μ :=
    iIndepFun_infinitePi (P := fun _ : ℤ ↦ uniformBoolMeasure) (X := fun _ ↦ id) fun _ ↦
      measurable_id
  have hmap_pair : μ.map (fun ω : ℤ → Bool ↦ (ω 0, ω (-1))) =
      uniformBoolMeasure.prod uniformBoolMeasure := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
      (measurable_pi_apply (-1)).aemeasurable).mp
        (hcoord_indep.indepFun (by decide : (0 : ℤ) ≠ -1)),
      Measure.infinitePi_map_eval (fun _ : ℤ ↦ uniformBoolMeasure) 0,
      Measure.infinitePi_map_eval (fun _ : ℤ ↦ uniformBoolMeasure) (-1)]
  have hlog2_int :
      Integrable (fun ω ↦ Real.log ‖autoregNegProd (fun i ω' ↦ (Z i ω').1) 1 ω‖) μ := by
    rw [show (fun ω ↦ Real.log ‖autoregNegProd (fun i ω' ↦ (Z i ω').1) 1 ω‖) =
        fun ω ↦ Real.log (prodNorm (ω 0, ω (-1))) from funext fun ω ↦ by rw [hprod_eq]]
    have hm : Measurable (fun ω : ℤ → Bool ↦ Real.log (prodNorm (ω 0, ω (-1)))) :=
      (measurable_of_countable fun p ↦ Real.log (prodNorm p)).comp hpair_meas
    refine Integrable.of_bound hm.aestronglyMeasurable
      (|Real.log 4| + |Real.log (1 / 8)|) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; cases ω 0 <;> cases ω (-1) <;> dsimp [prodNorm]
    · linarith [abs_nonneg (Real.log (1 / 8))]
    · linarith [abs_nonneg (Real.log 4)]
    · linarith [abs_nonneg (Real.log 4)]
    · linarith [abs_nonneg (Real.log (1 / 8))]
  have hlog2_neg : ∫ ω, Real.log ‖autoregNegProd (fun i ω' ↦ (Z i ω').1) 1 ω‖ ∂μ < 0 := by
    have heq : ∫ ω, Real.log ‖autoregNegProd (fun i ω' ↦ (Z i ω').1) 1 ω‖ ∂μ =
        ∫ p, Real.log (prodNorm p) ∂(μ.map (fun ω : ℤ → Bool ↦ (ω 0, ω (-1)))) := by
      rw [show (fun ω ↦ Real.log ‖autoregNegProd (fun i ω' ↦ (Z i ω').1) 1 ω‖) =
          fun ω ↦ Real.log (prodNorm (ω 0, ω (-1))) from funext fun ω ↦ by rw [hprod_eq]]
      exact (integral_map hpair_meas.aemeasurable
        (measurable_of_countable fun p ↦ Real.log (prodNorm p)).aestronglyMeasurable).symm
    rw [heq, hmap_pair, integral_fintype Integrable.of_finite, Fintype.sum_prod_type,
      Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have hm : ∀ a b : Bool,
        (uniformBoolMeasure.prod uniformBoolMeasure).real {(a, b)} = (1 / 4 : ℝ) := fun a b ↦ by
      rw [show ({(a, b)} : Set (Bool × Bool)) = {a} ×ˢ {b} by ext ⟨x, y⟩; simp,
        Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
        ← Measure.real_def, MeasureTheory.measureReal_uniformBoolMeasure_singleton a,
        MeasureTheory.measureReal_uniformBoolMeasure_singleton b]
      norm_num
    rw [hm true true, hm true false, hm false true, hm false false]; dsimp [prodNorm]
    have hsum : (1 / 4 : ℝ) * Real.log 4 + (1 / 4 : ℝ) * Real.log (1 / 8) +
        ((1 / 4 : ℝ) * Real.log (1 / 8) + (1 / 4 : ℝ) * Real.log 4) =
        (1 / 2 : ℝ) * (Real.log 4 + Real.log (1 / 8)) := by ring
    rw [hsum, ← Real.log_mul (by norm_num) (by norm_num)]
    exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))
  exact ⟨μ, Z, inferInstance, hZ_erg, hA_posLog, hB_posLog,
    fun _ ω ↦ hnorm_A (ω _), hlog1_pos, hlog2_int, hlog2_neg,
    autoregLyapunovExponent_neg_of_lya (hZ_erg.comp_measurable measurable_fst) hA_posLog
      (lintegral_erealLog_lt_of_integral_log_neg (Eventually.of_forall hprod_pos)
        hlog2_int hlog2_neg),
    autoreg_isStronglyStable_log_lt_zero hZ_erg hA_posLog hB_posLog
      (Eventually.of_forall fun ω ↦ (hprod_pos ω).ne') hlog2_int hlog2_neg⟩

end LeastSquaresSGDAndWitness

end Papers.arxiv_2304_04657
