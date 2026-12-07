module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ramona Anton, Nicolae Mihalache, and François
Vigneron, "A short ODE proof of the Fundamental Theorem of Algebra", arXiv:2304.03776 (v2),
https://arxiv.org/abs/2304.03776v2. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Dynamics.Polynomial.PostcriticallyFinite
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# The Continuous Newton Flow of a Complex Polynomial

This module constructs and analyzes the continuous Newton dynamical system
$\varphi_z'(t) = -P(\varphi_z(t)) / P'(\varphi_z(t))$ with $\varphi_z(0) = z$ for a complex
polynomial $P \in \mathbb{C}[X]$ away from its critical locus $\mathrm{Crit}(P)$, without invoking
algebraic closedness of $\mathbb{C}$:

1. **Newton vector field and local regularity**: `Papers.arxiv_2304_03776.newtonVectorField`
   defines $v_P(z) = -P(z) / P'(z)$, which vanishes at roots of $P$, is $C^1$-smooth over
   $\mathbb{R}$ and locally Lipschitz on the open domain `P.criticalPointsᶜ`, and has a removable
   singularity with limit $0$ at every root of a nonzero polynomial (including multiple roots).
2. **Maximal forward existence time and Newton flow**: via the autonomous Cauchy–Lipschitz and
   compact-exit theory on `P.criticalPointsᶜ`, `Papers.arxiv_2304_03776.maximalNewtonTime`
   defines the maximal forward horizon $T(z) \in [0, +\infty]$ ($T(z) > 0$ for
   $z \notin \mathrm{Crit}(P)$) and `Papers.arxiv_2304_03776.newtonFlow` defines the maximal
   trajectory $\varphi_z : \mathbb{R} \to \mathbb{C}$, together with local/global uniqueness,
   stationary solutions at roots (both globally on `Set.univ` for all roots and on
   `P.criticalPointsᶜ` for non-critical roots), and finite-time exit from every compact subset of
   `P.criticalPointsᶜ` when $T(z) < \infty$.
3. **Exponential Lyapunov law and iso-angle property**: Leibniz differentiation yields
   $\frac{d}{dt}[e^t P(\varphi_z(t))] = 0$, whence $P(\varphi_z(t)) = e^{-t} P(z)$,
   $\|P(\varphi_z(t))\| = e^{-t} \|P(z)\| \le \|P(z)\|$, and
   $\arg P(\varphi_z(t)) = \arg P(z)$ for all $z \notin \mathrm{Crit}(P)$ and $t \in [0, T(z))$.

## Main declarations

- `Papers.arxiv_2304_03776.newtonVectorField`,
  `Papers.arxiv_2304_03776.newtonVectorField_eq_zero_iff_of_notMem_criticalPoints`,
  `Papers.arxiv_2304_03776.contDiffOn_newtonVectorField`,
  `Papers.arxiv_2304_03776.locallyLipschitzOn_newtonVectorField`,
  `Papers.arxiv_2304_03776.tendsto_newtonVectorField_nhdsNE_zero_of_eval_eq_zero`: the Newton
  vector field $-P(z) / P'(z)$, its $C^1$ and locally Lipschitz regularity outside
  `P.criticalPoints`, and its limit $0$ at roots of nonzero $P$.
- `Papers.arxiv_2304_03776.maximalNewtonTime`, `Papers.arxiv_2304_03776.newtonFlow`: maximal
  forward existence time $T(z) \in \mathbb{R}_{\ge 0}^\infty$ and maximal forward Newton trajectory
  $\varphi_z$.
- `Papers.arxiv_2304_03776.isLocalForwardODESol_newtonFlow`,
  `Papers.arxiv_2304_03776.hasDerivWithinAt_newtonFlow_Ici`,
  `Papers.arxiv_2304_03776.hasDerivAt_newtonFlow`,
  `Papers.arxiv_2304_03776.continuousOn_newtonFlow`,
  `Papers.arxiv_2304_03776.eqOn_newtonFlow_of_isLocalForwardODESol`,
  `Papers.arxiv_2304_03776.eqOn_newtonFlow_of_isGlobalForwardODESol`: ODE solution, regularity,
  uniqueness, and maximality properties of `Papers.arxiv_2304_03776.newtonFlow`.
- `Papers.arxiv_2304_03776.isGlobalForwardODESol_const_univ_of_eval_eq_zero`,
  `Papers.arxiv_2304_03776.isGlobalForwardODESol_const_iff_of_notMem_criticalPoints`,
  `Papers.arxiv_2304_03776.maximalNewtonTime_eq_top_of_eval_eq_zero`,
  `Papers.arxiv_2304_03776.newtonFlow_eq_self_of_eval_eq_zero`,
  `Papers.arxiv_2304_03776.exists_compact_exit_newtonFlow_of_maximalNewtonTime_lt_top`:
  stationary zeros and finite-time compact exit from `P.criticalPointsᶜ`.
- `Papers.arxiv_2304_03776.hasDerivWithinAt_exp_mul_eval_newtonFlow_Ici`,
  `Papers.arxiv_2304_03776.hasDerivAt_exp_mul_eval_newtonFlow`,
  `Papers.arxiv_2304_03776.eval_newtonFlow`, `Papers.arxiv_2304_03776.norm_eval_newtonFlow`,
  `Papers.arxiv_2304_03776.norm_eval_newtonFlow_le`,
  `Papers.arxiv_2304_03776.arg_eval_newtonFlow`: Leibniz identity, exact exponential decay
  $P(\varphi_z(t)) = e^{-t} P(z)$, norm sublevel bound, and iso-angle invariance.

## Source correspondence

- Specification file: `FTA.tex` (`arXiv:2304.03776v2`).
- `\label{eq:newtonFlow}`: `Papers.arxiv_2304_03776.newtonVectorField`,
  `Papers.arxiv_2304_03776.newtonVectorField_eq_zero_of_eval_eq_zero`,
  `Papers.arxiv_2304_03776.newtonVectorField_eq_zero_iff_of_notMem_criticalPoints`,
  `Papers.arxiv_2304_03776.contDiffOn_newtonVectorField`,
  `Papers.arxiv_2304_03776.locallyLipschitzOn_newtonVectorField`,
  `Papers.arxiv_2304_03776.tendsto_newtonVectorField_nhdsNE_zero_of_eval_eq_zero`,
  `Papers.arxiv_2304_03776.maximalNewtonTime`, `Papers.arxiv_2304_03776.newtonFlow`,
  `Papers.arxiv_2304_03776.isLocalForwardODESol_newtonFlow`,
  `Papers.arxiv_2304_03776.hasDerivWithinAt_newtonFlow_Ici`,
  `Papers.arxiv_2304_03776.hasDerivAt_newtonFlow`,
  `Papers.arxiv_2304_03776.continuousOn_newtonFlow`,
  `Papers.arxiv_2304_03776.eqOn_newtonFlow_of_isLocalForwardODESol`,
  `Papers.arxiv_2304_03776.eqOn_newtonFlow_of_isGlobalForwardODESol`,
  `Papers.arxiv_2304_03776.isGlobalForwardODESol_const_univ_of_eval_eq_zero`,
  `Papers.arxiv_2304_03776.isGlobalForwardODESol_const_iff_of_notMem_criticalPoints`,
  `Papers.arxiv_2304_03776.maximalNewtonTime_eq_top_of_eval_eq_zero`,
  `Papers.arxiv_2304_03776.newtonFlow_eq_self_of_eval_eq_zero`,
  `Papers.arxiv_2304_03776.exists_compact_exit_newtonFlow_of_maximalNewtonTime_lt_top`.
- `\label{eq:Lyapunov}`: `Papers.arxiv_2304_03776.hasDerivWithinAt_exp_mul_eval_newtonFlow_Ici`,
  `Papers.arxiv_2304_03776.hasDerivAt_exp_mul_eval_newtonFlow`,
  `Papers.arxiv_2304_03776.eval_newtonFlow`, `Papers.arxiv_2304_03776.norm_eval_newtonFlow`,
  `Papers.arxiv_2304_03776.norm_eval_newtonFlow_le`,
  `Papers.arxiv_2304_03776.arg_eval_newtonFlow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03776

open Polynomial
open scoped ENNReal NNReal Polynomial Topology

/-! ### 1. Newton Vector Field and Regularity -/

/-- The Newton vector field $v_P(z) = -P(z) / P'(z)$ associated with a complex polynomial
$P \in \mathbb{C}[X]$. -/
noncomputable def newtonVectorField (P : ℂ[X]) (z : ℂ) : ℂ :=
  -P.eval z / P.derivative.eval z

/-- Definitional unfolding of `Papers.arxiv_2304_03776.newtonVectorField`. -/
lemma newtonVectorField_def (P : ℂ[X]) :
    newtonVectorField P = fun z ↦ -P.eval z / P.derivative.eval z := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2304_03776.newtonVectorField` at
$z \in \mathbb{C}$. -/
@[simp, grind =]
lemma newtonVectorField_apply (P : ℂ[X]) (z : ℂ) :
    newtonVectorField P z = -P.eval z / P.derivative.eval z := by
  rfl

/-- Every root $z \in \mathbb{C}$ of $P \in \mathbb{C}[X]$ is a zero of
`Papers.arxiv_2304_03776.newtonVectorField`. -/
lemma newtonVectorField_eq_zero_of_eval_eq_zero {P : ℂ[X]} {z : ℂ} (hz : P.eval z = 0) :
    newtonVectorField P z = 0 := by
  rw [newtonVectorField_apply, hz, neg_zero, zero_div]

/-- Outside `P.criticalPoints`, `Papers.arxiv_2304_03776.newtonVectorField P z` vanishes if and
only if $P(z) = 0$. -/
lemma newtonVectorField_eq_zero_iff_of_notMem_criticalPoints {P : ℂ[X]} {z : ℂ}
    (hz : z ∉ P.criticalPoints) :
    newtonVectorField P z = 0 ↔ P.eval z = 0 := by
  rw [mem_criticalPoints] at hz
  rw [newtonVectorField_apply, div_eq_zero_iff, neg_eq_zero]
  exact ⟨fun h ↦ h.elim id fun h' ↦ False.elim (hz h'), Or.inl⟩

private lemma isClosed_criticalPoints_aux (P : ℂ[X]) : IsClosed P.criticalPoints := by
  rw [criticalPoints_def]
  exact isClosed_eq P.derivative.continuous continuous_const

private lemma isOpen_compl_criticalPoints_aux (P : ℂ[X]) : IsOpen P.criticalPointsᶜ :=
  (isClosed_criticalPoints_aux P).isOpen_compl

private lemma contDiff_complex_eval (Q : ℂ[X]) : ContDiff ℂ 1 (fun z : ℂ ↦ Q.eval z) := by
  simpa only [coe_aeval_eq_eval] using Q.contDiff_aeval (𝕜 := ℂ) 1

/-- Outside `P.criticalPoints`, the Newton vector field
`Papers.arxiv_2304_03776.newtonVectorField` of $P \in \mathbb{C}[X]$ is $C^1$-smooth over
$\mathbb{R}$. -/
theorem contDiffOn_newtonVectorField (P : ℂ[X]) :
    ContDiffOn ℝ 1 (newtonVectorField P) P.criticalPointsᶜ := by
  rw [newtonVectorField_def]
  have hf : ContDiffOn ℂ 1 (fun z : ℂ ↦ -P.eval z / P.derivative.eval z) P.criticalPointsᶜ := by
    refine (contDiff_complex_eval P).neg.contDiffOn.div
      (contDiff_complex_eval P.derivative).contDiffOn fun z hz ↦ ?_
    rwa [Set.mem_compl_iff, mem_criticalPoints] at hz
  exact hf.restrict_scalars ℝ

/-- Outside `P.criticalPoints`, the Newton vector field
`Papers.arxiv_2304_03776.newtonVectorField` of $P \in \mathbb{C}[X]$ is locally Lipschitz. -/
theorem locallyLipschitzOn_newtonVectorField (P : ℂ[X]) :
    LocallyLipschitzOn P.criticalPointsᶜ (newtonVectorField P) := by
  intro z hz
  obtain ⟨K, U, hU, hlip⟩ :=
    ((contDiffOn_newtonVectorField P).contDiffAt
      ((isOpen_compl_criticalPoints_aux P).mem_nhds hz)).exists_lipschitzOnWith
  exact ⟨K, U, nhdsWithin_le_nhds hU, hlip⟩

private lemma derivative_X_sub_C_pow_succ (z : ℂ) (k : ℕ) :
    derivative ((X - C z) ^ (k + 1)) = C ((k + 1 : ℕ) : ℂ) * (X - C z) ^ k := by
  induction k with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, derivative_sub, derivative_X, derivative_C, sub_zero,
      Nat.cast_one, map_one, mul_one]
  | succ k ih =>
    rw [pow_succ _ (k + 1), derivative_mul, ih, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one, Nat.cast_succ (k + 1), map_add, map_one]
    ring

/-- Removable singularity of the Newton vector field at zeros (including multiple roots): if
$P \in \mathbb{C}[X]$ is nonzero and $P(z) = 0$, then $-P(w) / P'(w) \to 0$ as $w \to z$ with
$w \ne z$. -/
theorem tendsto_newtonVectorField_nhdsNE_zero_of_eval_eq_zero {P : ℂ[X]} (hP : P ≠ 0) {z : ℂ}
    (hz : P.eval z = 0) :
    Filter.Tendsto (newtonVectorField P) (𝓝[≠] z) (𝓝 0) := by
  have hm_pos : 0 < P.rootMultiplicity z := (rootMultiplicity_pos hP).mpr hz
  obtain ⟨Q, hfac, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP z
  have hQz : Q.eval z ≠ 0 := by
    rwa [dvd_iff_isRoot, IsRoot.def] at hndvd
  let k : ℕ := P.rootMultiplicity z - 1
  have hmk : P.rootMultiplicity z = k + 1 := (Nat.sub_add_cancel hm_pos).symm
  rw [hmk] at hfac
  let R : ℂ[X] := C ((k + 1 : ℕ) : ℂ) * Q + (X - C z) * Q.derivative
  have hP_eval : ∀ w : ℂ, P.eval w = (w - z) ^ k * ((w - z) * Q.eval w) := fun w ↦ by
    have hev := congr_arg (eval w) hfac
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hev
    rw [hev, pow_succ]
    ring
  have hP'_eq : P.derivative = (X - C z) ^ k * R := by
    rw [hfac, derivative_mul, derivative_X_sub_C_pow_succ]
    dsimp only [R]
    rw [pow_succ]
    ring
  have hP'_eval : ∀ w : ℂ, P.derivative.eval w = (w - z) ^ k * R.eval w := fun w ↦ by
    have hev := congr_arg (eval w) hP'_eq
    simpa only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] using hev
  have hRz : R.eval z ≠ 0 := by
    have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    simp only [R, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero]
    exact mul_ne_zero hk_ne hQz
  have hcont_num : Continuous (fun w : ℂ ↦ -(w - z) * Q.eval w) :=
    ((continuous_id.sub continuous_const).neg).mul Q.continuous
  have hlim_quot :
      Filter.Tendsto (fun w : ℂ ↦ (-(w - z) * Q.eval w) / R.eval w) (𝓝 z) (𝓝 0) := by
    have h0 : (-(z - z) * Q.eval z) / R.eval z = 0 := by simp
    rw [← h0]
    exact (hcont_num.continuousAt.tendsto).div (R.continuous.continuousAt.tendsto) hRz
  refine (tendsto_nhdsWithin_of_tendsto_nhds hlim_quot).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hwz : (w - z) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hw)
  rw [newtonVectorField_apply, hP_eval w, hP'_eval w,
    show -((w - z) ^ k * ((w - z) * Q.eval w)) = (w - z) ^ k * (-(w - z) * Q.eval w) by ring,
    mul_div_mul_left _ _ hwz]

/-! ### 2. Maximal Forward Existence Time and the Newton Flow -/

/-- The maximal forward existence time $T(z) \in [0, +\infty]$ of the Newton flow of
$P \in \mathbb{C}[X]$ starting at $z \in \mathbb{C}$ inside `P.criticalPointsᶜ` (equal to $0$ when
$z \in \mathrm{Crit}(P)$). -/
noncomputable def maximalNewtonTime (P : ℂ[X]) (z : ℂ) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' ODE.forwardExistenceSet (newtonVectorField P) P.criticalPointsᶜ z)

/-- Definitional unfolding of `Papers.arxiv_2304_03776.maximalNewtonTime`. -/
lemma maximalNewtonTime_def (P : ℂ[X]) (z : ℂ) :
    maximalNewtonTime P z =
      sSup (ENNReal.ofReal ''
        ODE.forwardExistenceSet (newtonVectorField P) P.criticalPointsᶜ z) := by
  rfl

/-- The forward Newton flow $\varphi_z : \mathbb{R} \to \mathbb{C}$ of a polynomial
$P \in \mathbb{C}[X]$ starting at $z \in \mathbb{C}$, agreeing at every forward horizon
$t \in [0, T(z))$ with the unique local forward ODE solution of
$\varphi_z' = -P(\varphi_z) / P'(\varphi_z)$ in `P.criticalPointsᶜ` and defaulting to $z$ outside
the forward existence set. -/
noncomputable def newtonFlow (P : ℂ[X]) (z : ℂ) : ℝ → ℂ :=
  Function.extend
    (Subtype.val : ODE.forwardExistenceSet (newtonVectorField P) P.criticalPointsᶜ z → ℝ)
    (fun t ↦ t.2.choose t.1) (fun _ ↦ z)

/-- Definitional unfolding of `Papers.arxiv_2304_03776.newtonFlow`. -/
lemma newtonFlow_def (P : ℂ[X]) (z : ℂ) :
    newtonFlow P z =
      Function.extend
        (Subtype.val : ODE.forwardExistenceSet (newtonVectorField P) P.criticalPointsᶜ z → ℝ)
        (fun t ↦ t.2.choose t.1) (fun _ ↦ z) := by
  rfl

private lemma notMem_forwardExistenceSet_of_mem_criticalPoints {P : ℂ[X]} {z : ℂ}
    (hz : z ∈ P.criticalPoints) (t : ℝ) :
    t ∉ ODE.forwardExistenceSet (newtonVectorField P) P.criticalPointsᶜ z := by
  rintro ⟨γ, hγ⟩
  have hmem := hγ.mem_domain ⟨le_rfl, hγ.nonneg⟩
  rw [hγ.apply_zero] at hmem
  exact hmem hz

private lemma newtonFlow_apply_of_mem_forwardExistenceSet {P : ℂ[X]} {z : ℂ} {t : ℝ}
    (ht : t ∈ ODE.forwardExistenceSet (newtonVectorField P) P.criticalPointsᶜ z) :
    newtonFlow P z t = ht.choose t := by
  rw [newtonFlow_def]
  exact Subtype.val_injective.extend_apply (fun s ↦ s.2.choose s.1) (fun _ ↦ z) ⟨t, ht⟩

private lemma newtonFlow_apply_of_notMem_forwardExistenceSet {P : ℂ[X]} {z : ℂ} {t : ℝ}
    (ht : t ∉ ODE.forwardExistenceSet (newtonVectorField P) P.criticalPointsᶜ z) :
    newtonFlow P z t = z := by
  rw [newtonFlow_def]
  exact Function.extend_apply' _ _ _ fun ⟨s, hs⟩ ↦ ht (hs ▸ s.2)

/-- Initial condition $\varphi_z(0) = z$ of `Papers.arxiv_2304_03776.newtonFlow` for all
$z \in \mathbb{C}$. -/
@[simp, grind =]
lemma newtonFlow_zero (P : ℂ[X]) (z : ℂ) : newtonFlow P z 0 = z := by
  by_cases h0 : (0 : ℝ) ∈ ODE.forwardExistenceSet (newtonVectorField P) P.criticalPointsᶜ z
  · rw [newtonFlow_apply_of_mem_forwardExistenceSet h0]
    exact h0.choose_spec.apply_zero
  · exact newtonFlow_apply_of_notMem_forwardExistenceSet h0

/-- At any critical point $z \in \mathrm{Crit}(P)$, `Papers.arxiv_2304_03776.newtonFlow` takes
the constant fallback value $z$. -/
@[simp, grind =]
lemma newtonFlow_of_mem_criticalPoints {P : ℂ[X]} {z : ℂ} (hz : z ∈ P.criticalPoints) (t : ℝ) :
    newtonFlow P z t = z :=
  newtonFlow_apply_of_notMem_forwardExistenceSet
    (notMem_forwardExistenceSet_of_mem_criticalPoints hz t)

/-- A nonnegative time $t \ge 0$ satisfies $\mathrm{ofReal}(t) < T(z)$ if and only if $t$ belongs
to `ODE.forwardExistenceSet (Papers.arxiv_2304_03776.newtonVectorField P) P.criticalPointsᶜ z`.
-/
lemma ofReal_lt_maximalNewtonTime_iff {P : ℂ[X]} {z : ℂ} {t : ℝ} (ht0 : 0 ≤ t) :
    ENNReal.ofReal t < maximalNewtonTime P z ↔
      t ∈ ODE.forwardExistenceSet (newtonVectorField P) P.criticalPointsᶜ z := by
  rw [maximalNewtonTime_def, lt_sSup_iff]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, htu⟩
    have hu_pos : 0 < u := by
      by_contra hle
      rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hle)] at htu
      exact htu.not_ge zero_le
    have hlt : t < u := (ENNReal.ofReal_lt_ofReal_iff hu_pos).mp htu
    exact ODE.icc_subset_forwardExistenceSet hu ⟨ht0, hlt.le⟩
  · intro ht
    obtain ⟨u, htu, hu⟩ :=
      ODE.exists_gt_mem_forwardExistenceSet (isOpen_compl_criticalPoints_aux P)
        (locallyLipschitzOn_newtonVectorField P) ht
    have hu_pos : 0 < u := ht0.trans_lt htu
    exact ⟨ENNReal.ofReal u, Set.mem_image_of_mem _ hu,
      (ENNReal.ofReal_lt_ofReal_iff hu_pos).mpr htu⟩

/-- For every non-critical starting point $z \notin \mathrm{Crit}(P)$, the maximal forward Newton
existence time $T(z)$ is strictly positive. -/
lemma maximalNewtonTime_pos {P : ℂ[X]} {z : ℂ} (hz : z ∉ P.criticalPoints) :
    0 < maximalNewtonTime P z := by
  rw [← ENNReal.ofReal_zero]
  exact (ofReal_lt_maximalNewtonTime_iff le_rfl).mpr (ODE.zero_mem_forwardExistenceSet hz)

/-- The maximal forward Newton time $T(z)$ vanishes if and only if $z \in \mathrm{Crit}(P)$. -/
@[simp, grind =]
lemma maximalNewtonTime_eq_zero_iff {P : ℂ[X]} {z : ℂ} :
    maximalNewtonTime P z = 0 ↔ z ∈ P.criticalPoints := by
  constructor
  · intro h0
    by_contra hz
    exact (maximalNewtonTime_pos hz).ne' h0
  · intro hz
    have hempty : ODE.forwardExistenceSet (newtonVectorField P) P.criticalPointsᶜ z = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (notMem_forwardExistenceSet_of_mem_criticalPoints hz)
    rw [maximalNewtonTime_def, hempty, Set.image_empty, sSup_empty, ENNReal.bot_eq_zero]

/-- Uniqueness and maximality for local forward Newton solutions: any local forward ODE solution
$\gamma$ on $[0, T]$ in `P.criticalPointsᶜ` starting at $z$ satisfies $T < T(z)$ and coincides with
`Papers.arxiv_2304_03776.newtonFlow P z` on $[0, T]$. -/
theorem eqOn_newtonFlow_of_isLocalForwardODESol {P : ℂ[X]} {z : ℂ} {T : ℝ} {γ : ℝ → ℂ}
    (hγ : ODE.IsLocalForwardODESol (newtonVectorField P) P.criticalPointsᶜ z T γ) :
    ENNReal.ofReal T < maximalNewtonTime P z ∧ Set.EqOn γ (newtonFlow P z) (Set.Icc 0 T) := by
  have hTS : T ∈ ODE.forwardExistenceSet (newtonVectorField P) P.criticalPointsᶜ z := ⟨γ, hγ⟩
  refine ⟨(ofReal_lt_maximalNewtonTime_iff hγ.nonneg).mpr hTS, fun t ht ↦ ?_⟩
  have htS : t ∈ ODE.forwardExistenceSet (newtonVectorField P) P.criticalPointsᶜ z :=
    ODE.icc_subset_forwardExistenceSet hTS ht
  rw [newtonFlow_apply_of_mem_forwardExistenceSet htS]
  exact ODE.eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_newtonVectorField P)
    (hγ.restrict_Icc ht.1 ht.2) htS.choose_spec ⟨ht.1, le_rfl⟩

/-- Uniqueness and maximality for global forward Newton solutions: any global forward ODE solution
$\gamma$ on $[0, \infty)$ in `P.criticalPointsᶜ` starting at $z$ forces $T(z) = \infty$ and
coincides with `Papers.arxiv_2304_03776.newtonFlow P z` on $[0, \infty)$. -/
theorem eqOn_newtonFlow_of_isGlobalForwardODESol {P : ℂ[X]} {z : ℂ} {γ : ℝ → ℂ}
    (hγ : ODE.IsGlobalForwardODESol (newtonVectorField P) P.criticalPointsᶜ z γ) :
    maximalNewtonTime P z = ⊤ ∧ Set.EqOn γ (newtonFlow P z) (Set.Ici 0) := by
  refine ⟨?_, fun t ht ↦
    (eqOn_newtonFlow_of_isLocalForwardODESol (hγ.restrict_Icc ht)).2 ⟨ht, le_rfl⟩⟩
  by_contra hne
  lift maximalNewtonTime P z to ℝ≥0 using hne with r hr
  have hlt := (eqOn_newtonFlow_of_isLocalForwardODESol (hγ.restrict_Icc r.coe_nonneg)).1
  rw [ENNReal.ofReal_coe_nnreal, ← hr] at hlt
  exact hlt.false

private lemma sSup_ofReal_Ico_eq {T : ℝ} (hT : 0 < T) :
    sSup (ENNReal.ofReal '' Set.Ico 0 T) = ENNReal.ofReal T := by
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact ENNReal.ofReal_le_ofReal ht.2.le
  · by_contra! hlt
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_between hlt
    lift q to ℝ≥0 using (hq_lt.trans_le le_top).ne
    rw [← ENNReal.ofReal_coe_nnreal] at hq_lt hq_gt
    have hr_lt : (q : ℝ) < T := (ENNReal.ofReal_lt_ofReal_iff hT).mp hq_lt
    have hle : ENNReal.ofReal (q : ℝ) ≤ sSup (ENNReal.ofReal '' Set.Ico 0 T) :=
      le_sSup ⟨(q : ℝ), ⟨q.coe_nonneg, hr_lt⟩, rfl⟩
    exact hq_gt.not_ge hle

/-- On every compact subinterval $[0, T]$ strictly before $T(z)$,
`Papers.arxiv_2304_03776.newtonFlow P z` is a local forward ODE solution of
$\varphi' = -P(\varphi) / P'(\varphi)$ in `P.criticalPointsᶜ` starting at
$z \notin \mathrm{Crit}(P)$. -/
theorem isLocalForwardODESol_newtonFlow {P : ℂ[X]} {z : ℂ} (hz : z ∉ P.criticalPoints) {T : ℝ}
    (hT0 : 0 ≤ T) (hT : ENNReal.ofReal T < maximalNewtonTime P z) :
    ODE.IsLocalForwardODESol (newtonVectorField P) P.criticalPointsᶜ z T (newtonFlow P z) := by
  rcases ODE.exists_globalForwardODESol_or_compact_exit (isOpen_compl_criticalPoints_aux P)
      (locallyLipschitzOn_newtonVectorField P) hz with
    ⟨x, hx, _⟩ | ⟨T_max, hT_pos, x, hS_eq, hx, _, _⟩
  · have hx_loc := hx.restrict_Icc hT0
    exact hx_loc.congr (eqOn_newtonFlow_of_isLocalForwardODESol hx_loc).2.symm
  · have hmax : maximalNewtonTime P z = ENNReal.ofReal T_max := by
      rw [maximalNewtonTime_def, hS_eq, sSup_ofReal_Ico_eq hT_pos]
    rw [hmax] at hT
    have hT_lt : T < T_max := (ENNReal.ofReal_lt_ofReal_iff hT_pos).mp hT
    have hx_loc := hx.restrict_Icc hT0 hT_lt
    exact hx_loc.congr (eqOn_newtonFlow_of_isLocalForwardODESol hx_loc).2.symm

/-- For $z \notin \mathrm{Crit}(P)$ and $t \in [0, T(z))$, the Newton trajectory point
`Papers.arxiv_2304_03776.newtonFlow P z t` avoids `P.criticalPoints`. -/
lemma newtonFlow_notMem_criticalPoints {P : ℂ[X]} {z : ℂ} (hz : z ∉ P.criticalPoints) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < maximalNewtonTime P z) :
    newtonFlow P z t ∉ P.criticalPoints :=
  (isLocalForwardODESol_newtonFlow hz ht0 ht).mem_domain ⟨ht0, le_rfl⟩

private lemma exists_gt_ofReal_lt_maximalNewtonTime {P : ℂ[X]} {z : ℂ} (hz : z ∉ P.criticalPoints)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < maximalNewtonTime P z) :
    ∃ T > t, ENNReal.ofReal T < maximalNewtonTime P z := by
  have htS : t ∈ ODE.forwardExistenceSet (newtonVectorField P) P.criticalPointsᶜ z :=
    ⟨newtonFlow P z, isLocalForwardODESol_newtonFlow hz ht0 ht⟩
  obtain ⟨T, htT, γ, hγ⟩ :=
    ODE.exists_gt_mem_forwardExistenceSet (isOpen_compl_criticalPoints_aux P)
      (locallyLipschitzOn_newtonVectorField P) htS
  exact ⟨T, htT, (eqOn_newtonFlow_of_isLocalForwardODESol hγ).1⟩

/-- Right-hand derivative of the Newton flow: for $z \notin \mathrm{Crit}(P)$ and
$t \in [0, T(z))$, `Papers.arxiv_2304_03776.newtonFlow P z` has right derivative
`Papers.arxiv_2304_03776.newtonVectorField P (Papers.arxiv_2304_03776.newtonFlow P z t)` at
$t$. -/
theorem hasDerivWithinAt_newtonFlow_Ici {P : ℂ[X]} {z : ℂ} (hz : z ∉ P.criticalPoints) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < maximalNewtonTime P z) :
    HasDerivWithinAt (newtonFlow P z) (newtonVectorField P (newtonFlow P z t)) (Set.Ici t) t := by
  obtain ⟨T, htT, hT_lt⟩ := exists_gt_ofReal_lt_maximalNewtonTime hz ht0 ht
  exact (isLocalForwardODESol_newtonFlow hz (ht0.trans htT.le) hT_lt).hasDerivWithinAt_Ici
    ⟨ht0, htT⟩

/-- Two-sided derivative of the Newton flow on $(0, T(z))$: for $z \notin \mathrm{Crit}(P)$ and
$0 < t < T(z)$, `Papers.arxiv_2304_03776.newtonFlow P z` has derivative
`Papers.arxiv_2304_03776.newtonVectorField P (Papers.arxiv_2304_03776.newtonFlow P z t)` at
$t$. -/
theorem hasDerivAt_newtonFlow {P : ℂ[X]} {z : ℂ} (hz : z ∉ P.criticalPoints) {t : ℝ}
    (ht0 : 0 < t) (ht : ENNReal.ofReal t < maximalNewtonTime P z) :
    HasDerivAt (newtonFlow P z) (newtonVectorField P (newtonFlow P z t)) t := by
  obtain ⟨T, htT, hT_lt⟩ := exists_gt_ofReal_lt_maximalNewtonTime hz ht0.le ht
  exact (isLocalForwardODESol_newtonFlow hz (ht0.le.trans htT.le) hT_lt).hasDerivAt ⟨ht0, htT⟩

/-- Continuity of the Newton flow `Papers.arxiv_2304_03776.newtonFlow P z` on its maximal forward
existence interval $\{t \in \mathbb{R} \mid 0 \le t \text{ and } \mathrm{ofReal}(t) < T(z)\}$. -/
theorem continuousOn_newtonFlow {P : ℂ[X]} {z : ℂ} (hz : z ∉ P.criticalPoints) :
    ContinuousOn (newtonFlow P z) {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < maximalNewtonTime P z} := by
  intro t ht
  obtain ⟨T, htT, hT_lt⟩ := exists_gt_ofReal_lt_maximalNewtonTime hz ht.1 ht.2
  have hcont :=
    (isLocalForwardODESol_newtonFlow hz (ht.1.trans htT.le) hT_lt).continuousOn t ⟨ht.1, htT.le⟩
  refine hcont.mono_of_mem_nhdsWithin ?_
  exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds htT)) fun s hs ↦
    ⟨hs.1.1, hs.2.le⟩

/-- Every root $z \in \mathbb{C}$ of $P \in \mathbb{C}[X]$ (including multiple roots, where
`Papers.arxiv_2304_03776.tendsto_newtonVectorField_nhdsNE_zero_of_eval_eq_zero` shows the
removable singularity has limit $0$) is a stationary global forward ODE solution of the extended
Newton vector field `Papers.arxiv_2304_03776.newtonVectorField P` on `Set.univ`. -/
theorem isGlobalForwardODESol_const_univ_of_eval_eq_zero {P : ℂ[X]} {z : ℂ}
    (h0 : P.eval z = 0) :
    ODE.IsGlobalForwardODESol (newtonVectorField P) Set.univ z (fun _ ↦ z) := by
  rw [ODE.isGlobalForwardODESol_iff]
  refine ⟨rfl, fun _ _ ↦ Set.mem_univ z, fun t _ ↦ ?_⟩
  rw [newtonVectorField_eq_zero_of_eval_eq_zero h0]
  exact (hasDerivAt_const t z).hasDerivWithinAt

private lemma isGlobalForwardODESol_const_of_eval_eq_zero {P : ℂ[X]} {z : ℂ}
    (hz : z ∉ P.criticalPoints) (h0 : P.eval z = 0) :
    ODE.IsGlobalForwardODESol (newtonVectorField P) P.criticalPointsᶜ z (fun _ ↦ z) := by
  rw [ODE.isGlobalForwardODESol_iff]
  refine ⟨rfl, fun _ _ ↦ hz, fun t _ ↦ ?_⟩
  rw [newtonVectorField_eq_zero_of_eval_eq_zero h0]
  exact (hasDerivAt_const t z).hasDerivWithinAt

/-- Outside `P.criticalPoints`, the constant trajectory $t \mapsto z$ is a global forward ODE
solution of `Papers.arxiv_2304_03776.newtonVectorField P` in `P.criticalPointsᶜ` if and only if
$P(z) = 0$. -/
theorem isGlobalForwardODESol_const_iff_of_notMem_criticalPoints {P : ℂ[X]} {z : ℂ}
    (hz : z ∉ P.criticalPoints) :
    ODE.IsGlobalForwardODESol (newtonVectorField P) P.criticalPointsᶜ z (fun _ ↦ z) ↔
      P.eval z = 0 := by
  refine ⟨fun h ↦ ?_, isGlobalForwardODESol_const_of_eval_eq_zero hz⟩
  have hd : HasDerivAt (fun _ : ℝ ↦ z) (newtonVectorField P z) 1 :=
    h.hasDerivAt (by norm_num : (0 : ℝ) < 1)
  have hv0 : newtonVectorField P z = 0 := hd.unique (hasDerivAt_const (1 : ℝ) z)
  exact (newtonVectorField_eq_zero_iff_of_notMem_criticalPoints hz).mp hv0

/-- Every non-critical root $z \notin \mathrm{Crit}(P)$ with $P(z) = 0$ has infinite maximal
forward Newton time $T(z) = \infty$. -/
theorem maximalNewtonTime_eq_top_of_eval_eq_zero {P : ℂ[X]} {z : ℂ} (hz : z ∉ P.criticalPoints)
    (h0 : P.eval z = 0) :
    maximalNewtonTime P z = ⊤ :=
  (eqOn_newtonFlow_of_isGlobalForwardODESol
    (isGlobalForwardODESol_const_of_eval_eq_zero hz h0)).1

/-- Every non-critical root $z \notin \mathrm{Crit}(P)$ with $P(z) = 0$ is a stationary solution
$\varphi_z(t) = z$ of the Newton flow for all $t \ge 0$. -/
theorem newtonFlow_eq_self_of_eval_eq_zero {P : ℂ[X]} {z : ℂ} (hz : z ∉ P.criticalPoints)
    (h0 : P.eval z = 0) {t : ℝ} (ht : 0 ≤ t) :
    newtonFlow P z t = z :=
  ((eqOn_newtonFlow_of_isGlobalForwardODESol
    (isGlobalForwardODESol_const_of_eval_eq_zero hz h0)).2 ht).symm

/-- Finite-time compact exit of the Newton flow: if $z \notin \mathrm{Crit}(P)$ and $T(z) < \infty$,
then $T(z) = \mathrm{ofReal}(T)$ for some $T > 0$ such that for every compact subset
$K \subseteq \mathbb{C} \setminus \mathrm{Crit}(P)$, the orbit $\varphi_z(t)$ eventually
permanently leaves $K$ before $T$. -/
theorem exists_compact_exit_newtonFlow_of_maximalNewtonTime_lt_top {P : ℂ[X]} {z : ℂ}
    (hz : z ∉ P.criticalPoints) (hfin : maximalNewtonTime P z < ⊤) :
    ∃ T : ℝ, 0 < T ∧ maximalNewtonTime P z = ENNReal.ofReal T ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ P.criticalPointsᶜ →
        ∃ t₀ ∈ Set.Ico 0 T, ∀ t ∈ Set.Ico t₀ T, newtonFlow P z t ∉ K := by
  rcases ODE.exists_globalForwardODESol_or_compact_exit (isOpen_compl_criticalPoints_aux P)
      (locallyLipschitzOn_newtonVectorField P) hz with
    ⟨x, hx, _⟩ | ⟨T_max, hT_pos, x, hS_eq, hx, _, hexit⟩
  · exact False.elim (hfin.ne (eqOn_newtonFlow_of_isGlobalForwardODESol hx).1)
  · have hmax : maximalNewtonTime P z = ENNReal.ofReal T_max := by
      rw [maximalNewtonTime_def, hS_eq, sSup_ofReal_Ico_eq hT_pos]
    refine ⟨T_max, hT_pos, hmax, fun K hK hKΩ ↦ ?_⟩
    obtain ⟨t₀, ht₀, hout⟩ := hexit K hK hKΩ
    refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
    have ht_ico : t ∈ Set.Ico 0 T_max := ⟨ht₀.1.trans ht.1, ht.2⟩
    have heq : x t = newtonFlow P z t :=
      (eqOn_newtonFlow_of_isLocalForwardODESol (hx.restrict_Icc ht_ico.1 ht_ico.2)).2
        ⟨ht_ico.1, le_rfl⟩
    rw [← heq]
    exact hout t ht

/-! ### 3. Exponential Lyapunov Law and Iso-Angle Property -/

private lemma newtonVectorField_mul_derivative_eval {P : ℂ[X]} {w : ℂ}
    (hw : w ∉ P.criticalPoints) :
    newtonVectorField P w * P.derivative.eval w = -P.eval w := by
  rw [mem_criticalPoints] at hw
  rw [newtonVectorField_apply, div_mul_cancel₀ _ hw]

/-- Leibniz right-derivative identity along the Newton flow: for $z \notin \mathrm{Crit}(P)$ and
$t \in [0, T(z))$, the function $s \mapsto e^s P(\varphi_z(s))$ has right derivative $0$ at $t$. -/
theorem hasDerivWithinAt_exp_mul_eval_newtonFlow_Ici {P : ℂ[X]} {z : ℂ}
    (hz : z ∉ P.criticalPoints) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ENNReal.ofReal t < maximalNewtonTime P z) :
    HasDerivWithinAt (fun s : ℝ ↦ (Real.exp s : ℂ) * P.eval (newtonFlow P z s))
      0 (Set.Ici t) t := by
  have hd_eval :
      HasDerivWithinAt (fun s : ℝ ↦ P.eval (newtonFlow P z s)) (-P.eval (newtonFlow P z t))
        (Set.Ici t) t := by
    have hd :=
      (P.hasDerivAt (newtonFlow P z t)).scomp_hasDerivWithinAt t
        (hasDerivWithinAt_newtonFlow_Ici hz ht0 ht)
    simpa only [Function.comp_def, smul_eq_mul,
      newtonVectorField_mul_derivative_eval (newtonFlow_notMem_criticalPoints hz ht0 ht)] using hd
  have hd_exp : HasDerivWithinAt (fun s : ℝ ↦ (Real.exp s : ℂ)) (Real.exp t : ℂ) (Set.Ici t) t :=
    (Real.hasDerivAt_exp t).ofReal_comp.hasDerivWithinAt
  exact (hd_exp.mul hd_eval).congr_deriv (by ring)

/-- Leibniz derivative identity along the Newton flow on $(0, T(z))$: for
$z \notin \mathrm{Crit}(P)$ and $0 < t < T(z)$, the function $s \mapsto e^s P(\varphi_z(s))$ has
two-sided derivative $0$ at $t$. -/
theorem hasDerivAt_exp_mul_eval_newtonFlow {P : ℂ[X]} {z : ℂ} (hz : z ∉ P.criticalPoints) {t : ℝ}
    (ht0 : 0 < t) (ht : ENNReal.ofReal t < maximalNewtonTime P z) :
    HasDerivAt (fun s : ℝ ↦ (Real.exp s : ℂ) * P.eval (newtonFlow P z s)) 0 t := by
  have hd_eval :
      HasDerivAt (fun s : ℝ ↦ P.eval (newtonFlow P z s)) (-P.eval (newtonFlow P z t)) t := by
    have hd := (P.hasDerivAt (newtonFlow P z t)).scomp t (hasDerivAt_newtonFlow hz ht0 ht)
    simpa only [Function.comp_def, smul_eq_mul,
      newtonVectorField_mul_derivative_eval (newtonFlow_notMem_criticalPoints hz ht0.le ht)]
      using hd
  have hd_exp : HasDerivAt (fun s : ℝ ↦ (Real.exp s : ℂ)) (Real.exp t : ℂ) t :=
    (Real.hasDerivAt_exp t).ofReal_comp
  exact (hd_exp.mul hd_eval).congr_deriv (by ring)

/-- Exact exponential Lyapunov law along the Newton flow: for every $z \notin \mathrm{Crit}(P)$ and
$t \in [0, T(z))$, $P(\varphi_z(t)) = e^{-t} P(z)$. -/
theorem eval_newtonFlow {P : ℂ[X]} {z : ℂ} (hz : z ∉ P.criticalPoints) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ENNReal.ofReal t < maximalNewtonTime P z) :
    P.eval (newtonFlow P z t) = (Real.exp (-t) : ℂ) * P.eval z := by
  let g : ℝ → ℂ := fun s ↦ (Real.exp s : ℂ) * P.eval (newtonFlow P z s)
  have hcont_flow : ContinuousOn (newtonFlow P z) (Set.Icc 0 t) :=
    (isLocalForwardODESol_newtonFlow hz ht0 ht).continuousOn
  have hcont_g : ContinuousOn g (Set.Icc 0 t) :=
    (Complex.continuous_ofReal.comp Real.continuous_exp).continuousOn.mul
      (P.continuous.comp_continuousOn hcont_flow)
  have hderiv_g : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt g 0 (Set.Ici s) s := fun s hs ↦ by
    have hs_lt : ENNReal.ofReal s < maximalNewtonTime P z :=
      ((ENNReal.ofReal_lt_ofReal_iff (hs.1.trans_lt hs.2)).mpr hs.2).trans ht
    exact hasDerivWithinAt_exp_mul_eval_newtonFlow_Ici hz hs.1 hs_lt
  have hconst : g t = g 0 :=
    constant_of_has_deriv_right_zero hcont_g hderiv_g t ⟨ht0, le_rfl⟩
  dsimp only [g] at hconst
  rw [Real.exp_zero, Complex.ofReal_one, one_mul, newtonFlow_zero] at hconst
  calc
    P.eval (newtonFlow P z t)
        = ((Real.exp (-t) : ℂ) * (Real.exp t : ℂ)) * P.eval (newtonFlow P z t) := by
          rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
            Complex.ofReal_one, one_mul]
    _ = (Real.exp (-t) : ℂ) * ((Real.exp t : ℂ) * P.eval (newtonFlow P z t)) := by ring
    _ = (Real.exp (-t) : ℂ) * P.eval z := by rw [hconst]

/-- Exponential norm decay along the Newton flow: for every $z \notin \mathrm{Crit}(P)$ and
$t \in [0, T(z))$, $\|P(\varphi_z(t))\| = e^{-t} \|P(z)\|$. -/
theorem norm_eval_newtonFlow {P : ℂ[X]} {z : ℂ} (hz : z ∉ P.criticalPoints) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < maximalNewtonTime P z) :
    ‖P.eval (newtonFlow P z t)‖ = Real.exp (-t) * ‖P.eval z‖ := by
  rw [eval_newtonFlow hz ht0 ht, norm_mul, Complex.norm_of_nonneg (Real.exp_pos (-t)).le]

/-- Sublevel confinement along the Newton flow: for every $z \notin \mathrm{Crit}(P)$ and
$t \in [0, T(z))$, $\|P(\varphi_z(t))\| \le \|P(z)\|$. -/
theorem norm_eval_newtonFlow_le {P : ℂ[X]} {z : ℂ} (hz : z ∉ P.criticalPoints) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < maximalNewtonTime P z) :
    ‖P.eval (newtonFlow P z t)‖ ≤ ‖P.eval z‖ := by
  rw [norm_eval_newtonFlow hz ht0 ht]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht0))

/-- Iso-angle invariance of the Newton flow: for every $z \notin \mathrm{Crit}(P)$ and
$t \in [0, T(z))$, $\arg P(\varphi_z(t)) = \arg P(z)$. -/
theorem arg_eval_newtonFlow {P : ℂ[X]} {z : ℂ} (hz : z ∉ P.criticalPoints) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < maximalNewtonTime P z) :
    Complex.arg (P.eval (newtonFlow P z t)) = Complex.arg (P.eval z) := by
  rw [eval_newtonFlow hz ht0 ht, Complex.arg_real_mul _ (Real.exp_pos (-t))]

end Papers.arxiv_2304_03776
