module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad Mashreghi, Thomas Ransford,
   "Asymptotically equicontinuous sequences of operators and a Banach-Steinhaus type theorem",
   arXiv:2302.06722, https://arxiv.org/abs/2302.06722v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Papers.arxiv_2302_06722.AsymptoticEquicontinuity
public import TauCeti.Analysis.Normed.Lp.Dual

import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Weak-$*$ Separation Examples and Counterexamples

Formalization of the two weak-$*$ separating examples from Section 1 (*Introduction*) of
Mashreghi and Ransford, *Asymptotically equicontinuous sequences of operators and a
Banach–Steinhaus type theorem* (`arXiv:2302.06722`):

1. **Example 1.4 (, `main.tex:139-151`)**: on $\ell^\infty \cong (\ell^1)^*$
   equipped with $\sigma(\ell^\infty, \ell^1)$, $c_0$ is weak-$*$ dense, the coordinate
   functionals $\pi_n$ satisfy $\|\pi_n\| = 1$ ($\sup_n \|\pi_n\| = 1 < \infty$) and
   $\pi_n(x) \to 0$ on $c_0$, yet $\pi_n(1, 1, \dots) = 1 \not\to 0$ and $(\pi_n)$ is not
   asymptotically equicontinuous.
2. **Example 1.5 (, `main.tex:159-171`)**: on $\ell^2 \cong (\ell^2)^*$
   equipped with the weak-$*$ topology, $\pi_n(x) \to 0$ everywhere, every weak-$*$
   $0$-neighborhood $U$ contains a non-zero subspace, there exists $n$ with $\pi_n(U) = \mathbb{R}$,
   and $(\pi_n)$ is not weak-$*$ equicontinuous.

## Main declarations

* `toWeakDualLp1`, `weakStarLp1Coord`, `lpInftyCoordFunctional`, `strongDualLp1Coord`,
  `c0InWeakDualLp1`, `dense_c0InWeakDualLp1`, `weakStarLp1Coord_counterexample`.
* `toWeakDualLp2`, `weakStarLp2Coord`, `erratum_weakStarLp2_nhds_not_forall_image_univ`,
  `erratum_weakStarLp2_nhds_image_eq_Ioo`, `not_forall_weakStarLp2_nhds_forall_image_univ`,
  `weakStarLp2_nhds_contains_nonzero_submodule`, `weakStarLp2_nhds_exists_image_univ`,
  `weakDualRealEquiv`, `not_equicontinuous_weakStarLp2Coord`,
  `not_equicontinuous_weakStarLp2Coord_weakDual`, `weakStarLp2Coord_counterexample`.

## Formalization notes

* `main.tex:165-169` (`Example \ref{X:equicts}`,
  `arXiv:2302.06722v1`): for the weak-$*$ $0$-neighborhood $U = \{x \in \ell^2 : |x_0| < 1\}$
  containing the non-zero subspace $\{x : x_0 = 0\}$, $T_0(U) = (-1, 1) \ne \mathbb{R}$
  (`erratum_weakStarLp2_nhds_image_eq_Ioo`, `erratum_weakStarLp2_nhds_not_forall_image_univ`,
  `not_forall_weakStarLp2_nhds_forall_image_univ`). Sharp replacement: there exists
  $n \in \mathbb{N}$ with $T_n(U) = \mathbb{R}$ (`weakStarLp2_nhds_exists_image_univ`), which
  yields the intended non-equicontinuity conclusion.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace Papers.arxiv_2302_06722

/-! ### 1. Weak-$*$ dual of `ℓ¹` (`ℓ^∞` with `σ(ℓ^∞, ℓ¹)`) -/

section WeakStarLp1

/-- Canonical identification of `ℓ^∞` (`lp (fun _ : ℕ ↦ ℝ) ∞`) with `WeakDual ℝ (lp _ 1)`. -/
noncomputable def toWeakDualLp1 :
    lp (fun _ : ℕ ↦ ℝ) ∞ ≃ₗ[ℝ] WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  (lp.dualEquiv ℝ ℕ ∞ 1 (by norm_num)).toLinearEquiv.trans StrongDual.toWeakDual

/-- Evaluation formula for `toWeakDualLp1 x` on `a : lp (fun _ : ℕ ↦ ℝ) 1`. -/
@[simp]
theorem toWeakDualLp1_apply (x : lp (fun _ : ℕ ↦ ℝ) ∞) (a : lp (fun _ : ℕ ↦ ℝ) 1) :
    toWeakDualLp1 x a = ∑' k : ℕ, (x : ℕ → ℝ) k * (a : ℕ → ℝ) k := by
  simp only [toWeakDualLp1, LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    StrongDual.toWeakDual_apply, lp.dualEquiv_apply]

/-- Evaluation of `toWeakDualLp1 x` at `lp.single 1 n 1` recovers `x n`. -/
theorem toWeakDualLp1_single (x : lp (fun _ : ℕ ↦ ℝ) ∞) (n : ℕ) :
    toWeakDualLp1 x (lp.single 1 n (1 : ℝ)) = (x : ℕ → ℝ) n := by
  simp only [toWeakDualLp1, LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    StrongDual.toWeakDual_apply, lp.dualEquiv_apply_single, mul_one]

/-- The `n`-th coordinate functional `π_n : WeakDual ℝ (lp _ 1) →L[ℝ] ℝ`. -/
noncomputable def weakStarLp1Coord (n : ℕ) : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun φ ↦ φ (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := WeakDual.eval_continuous (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ))

/-- Evaluation of `weakStarLp1Coord n` on `toWeakDualLp1 x` equals `x n`. -/
@[simp]
theorem weakStarLp1Coord_toWeakDualLp1 (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) ∞) :
    weakStarLp1Coord n (toWeakDualLp1 x) = (x : ℕ → ℝ) n := by
  change toWeakDualLp1 x (lp.single 1 n (1 : ℝ)) = (x : ℕ → ℝ) n
  exact toWeakDualLp1_single x n

/-- The `n`-th continuous coordinate functional `π_n : ℓ^∞ →L[ℝ] ℝ` for the sup-norm. -/
noncomputable def lpInftyCoordFunctional (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) ∞ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (x : ℕ → ℝ) n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun x ↦ by
      rw [one_mul]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero x n)

/-- Evaluation of `lpInftyCoordFunctional n` at `x` equals `x n`. -/
@[simp]
theorem lpInftyCoordFunctional_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) ∞) :
    lpInftyCoordFunctional n x = (x : ℕ → ℝ) n := by
  simp only [lpInftyCoordFunctional, LinearMap.mkContinuous_apply]
  rfl

/-- Compatibility between `weakStarLp1Coord` and `lpInftyCoordFunctional` via `toWeakDualLp1`. -/
theorem weakStarLp1Coord_toWeakDualLp1_eq (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) ∞) :
    weakStarLp1Coord n (toWeakDualLp1 x) = lpInftyCoordFunctional n x := by
  rw [weakStarLp1Coord_toWeakDualLp1, lpInftyCoordFunctional_apply]

/-- The operator norm of `lpInftyCoordFunctional n : ℓ^∞ →L[ℝ] ℝ` equals `1`. -/
theorem norm_lpInftyCoordFunctional (n : ℕ) : ‖lpInftyCoordFunctional n‖ = 1 := by
  apply le_antisymm
  · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · let e : lp (fun _ : ℕ ↦ ℝ) ∞ := lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n (1 : ℝ)
    have he_norm : ‖e‖ = 1 := by simp [e, lp.norm_single ENNReal.zero_lt_top]
    have he_val : ‖lpInftyCoordFunctional n e‖ = 1 := by simp [e]
    calc
      (1 : ℝ) = ‖lpInftyCoordFunctional n e‖ := he_val.symm
      _ ≤ ‖lpInftyCoordFunctional n‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ e
      _ = ‖lpInftyCoordFunctional n‖ := by rw [he_norm, mul_one]

/-- The operator norms `‖lpInftyCoordFunctional n‖` are bounded above. -/
theorem bddAbove_norm_lpInftyCoordFunctional :
    BddAbove (Set.range fun n : ℕ ↦ ‖lpInftyCoordFunctional n‖) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact (norm_lpInftyCoordFunctional n).le⟩

/-- The supremum of the operator norms of `lpInftyCoordFunctional n` is `1`. -/
theorem ciSup_norm_lpInftyCoordFunctional : (⨆ n : ℕ, ‖lpInftyCoordFunctional n‖) = 1 := by
  simp_rw [norm_lpInftyCoordFunctional]
  exact ciSup_const

/-- The `n`-th continuous coordinate evaluation functional on `StrongDual ℝ (lp _ 1)`. -/
noncomputable def strongDualLp1Coord (n : ℕ) :
    StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (lp.single 1 n (1 : ℝ))

/-- Evaluation of `strongDualLp1Coord n` on `φ : StrongDual ℝ (lp _ 1)`. -/
@[simp]
theorem strongDualLp1Coord_apply (n : ℕ) (φ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :
    strongDualLp1Coord n φ = φ (lp.single 1 n (1 : ℝ)) := by
  simp only [strongDualLp1Coord, ContinuousLinearMap.apply_apply]

/-- The strong dual operator norm of `strongDualLp1Coord n` equals `1`. -/
theorem norm_strongDualLp1Coord (n : ℕ) : ‖strongDualLp1Coord n‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
    have he1 : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ)‖ = 1 := by
      simp [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1)]
    rw [strongDualLp1Coord_apply]
    calc
      ‖φ (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ))‖ ≤
          ‖φ‖ * ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm φ _
      _ = 1 * ‖φ‖ := by rw [he1, mul_one, one_mul]
  · let φ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
      (lp.dualEquiv ℝ ℕ ∞ 1 (by norm_num)) (lp.single ∞ n (1 : ℝ))
    have hφ_norm : ‖φ‖ = 1 := by simp [φ, lp.norm_single ENNReal.zero_lt_top]
    have hφ_val : ‖strongDualLp1Coord n φ‖ = 1 := by
      simp [φ, strongDualLp1Coord_apply, lp.dualEquiv_apply_single]
    calc
      (1 : ℝ) = ‖strongDualLp1Coord n φ‖ := hφ_val.symm
      _ ≤ ‖strongDualLp1Coord n‖ * ‖φ‖ := ContinuousLinearMap.le_opNorm _ φ
      _ = ‖strongDualLp1Coord n‖ := by rw [hφ_norm, mul_one]

/-- The operator norms `‖strongDualLp1Coord n‖` are bounded above. -/
theorem bddAbove_norm_strongDualLp1Coord :
    BddAbove (Set.range fun n : ℕ ↦ ‖strongDualLp1Coord n‖) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact (norm_strongDualLp1Coord n).le⟩

/-- The supremum of the operator norms of `strongDualLp1Coord n` is `1`. -/
theorem ciSup_norm_strongDualLp1Coord : (⨆ n : ℕ, ‖strongDualLp1Coord n‖) = 1 := by
  simp_rw [norm_strongDualLp1Coord]
  exact ciSup_const

/-- Finite truncation of `x : lp (fun _ : ℕ ↦ ℝ) ∞` to coordinates `< N` in `c₀`. -/
noncomputable def truncToC0 (x : lp (fun _ : ℕ ↦ ℝ) ∞) (N : ℕ) :
    ZeroAtInftyContinuousMap ℕ ℝ where
  toFun k := if k < N then (x : ℕ → ℝ) k else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [@cocompact_eq_cofinite ℕ _ _, Nat.cofinite_eq_atTop]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    split_ifs with h
    · exact False.elim (not_lt_of_ge hk h)
    · rfl

/-- Evaluation of `truncToC0 x N` at `k`. -/
@[simp]
theorem truncToC0_apply (x : lp (fun _ : ℕ ↦ ℝ) ∞) (N k : ℕ) :
    truncToC0 x N k = if k < N then (x : ℕ → ℝ) k else 0 := by
  simp only [truncToC0]
  rfl

/-- The canonical image of `c₀` (`ZeroAtInftyContinuousMap ℕ ℝ`) inside `WeakDual ℝ (lp _ 1)`. -/
noncomputable def c0InWeakDualLp1 : Set (WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :=
  Set.range fun f : ZeroAtInftyContinuousMap ℕ ℝ ↦
    toWeakDualLp1 (ZeroAtInftyContinuousMap.toLpInfty ℝ f)

/-- `c₀` is weak-$*$ dense in `(ℓ^1)* ≅ ℓ^∞` (`WeakDual ℝ (lp _ 1)`). -/
theorem dense_c0InWeakDualLp1 : Dense c0InWeakDualLp1 := by
  rw [dense_iff_closure_eq]
  ext φ
  simp only [Set.mem_univ, iff_true]
  obtain ⟨x, rfl⟩ := toWeakDualLp1.surjective φ
  refine mem_closure_of_tendsto (b := atTop)
    (f := fun N : ℕ ↦ toWeakDualLp1 (ZeroAtInftyContinuousMap.toLpInfty ℝ (truncToC0 x N)))
    ?_ (Eventually.of_forall fun N ↦ ⟨truncToC0 x N, rfl⟩)
  rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
  intro a
  have hsum : HasSum (fun k : ℕ ↦ (x : ℕ → ℝ) k * (a : ℕ → ℝ) k) (toWeakDualLp1 x a) := by
    have hdu :=
      (lp.dualEquiv ℝ ℕ ∞ 1 (by norm_num) x).hasSum_smul_lp_single ENNReal.one_ne_top a
    rw [lp.dualEquiv_apply] at hdu
    rw [toWeakDualLp1_apply]
    exact hdu.congr_fun fun k ↦ by rw [lp.dualEquiv_apply_single, mul_one, smul_eq_mul, mul_comm]
  have hpartial : ∀ N : ℕ,
      topDualPairing ℝ (lp (fun _ : ℕ ↦ ℝ) 1)
        (toWeakDualLp1 (ZeroAtInftyContinuousMap.toLpInfty ℝ (truncToC0 x N))) a =
        ∑ k ∈ Finset.range N, (x : ℕ → ℝ) k * (a : ℕ → ℝ) k := by
    intro N
    change toWeakDualLp1 (ZeroAtInftyContinuousMap.toLpInfty ℝ (truncToC0 x N)) a = _
    rw [toWeakDualLp1_apply]
    have hfin :
        HasSum (fun k : ℕ ↦ if k < N then (x : ℕ → ℝ) k * (a : ℕ → ℝ) k else 0)
          (∑ k ∈ Finset.range N, if k < N then (x : ℕ → ℝ) k * (a : ℕ → ℝ) k else 0) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by rw [Finset.mem_range] at hk; simp [hk]
    have hsum_eq :
        (∑ k ∈ Finset.range N, if k < N then (x : ℕ → ℝ) k * (a : ℕ → ℝ) k else 0) =
          ∑ k ∈ Finset.range N, (x : ℕ → ℝ) k * (a : ℕ → ℝ) k :=
      Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_range] at hk; simp [hk]
    rw [← hsum_eq, ← hfin.tsum_eq]
    congr 1 with k
    rw [ZeroAtInftyContinuousMap.toLpInfty_apply, truncToC0_apply]
    split_ifs <;> simp
  simp_rw [hpartial]
  exact hsum.tendsto_sum_nat

/-- For every `φ ∈ c₀` (`c0InWeakDualLp1`), `weakStarLp1Coord n φ → 0` as `n → ∞`. -/
theorem weakStarLp1Coord_tendsto_zero_on_c0 {φ : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)}
    (hφ : φ ∈ c0InWeakDualLp1) :
    Tendsto (fun n ↦ weakStarLp1Coord n φ) atTop (𝓝 0) := by
  obtain ⟨f, rfl⟩ := hφ
  have hterm : ∀ n : ℕ,
      weakStarLp1Coord n (toWeakDualLp1 (ZeroAtInftyContinuousMap.toLpInfty ℝ f)) = f n := by
    intro n; rw [weakStarLp1Coord_toWeakDualLp1, ZeroAtInftyContinuousMap.toLpInfty_apply]
  simp_rw [hterm]
  have h0 := f.zero_at_infty'
  rwa [@cocompact_eq_cofinite ℕ _ _, Nat.cofinite_eq_atTop] at h0

/-- Counterexample (`Example \ref{X:weak*}`): `c₀` is weak-$*$ dense, `π_n(φ) → 0` on `c₀`, and
`‖π_n‖ = 1` (`sup_n ‖π_n‖ = 1 < ∞`), yet `π_n(1) = 1 ↛ 0` and `(π_n)` is not asymptotically
equicontinuous in the weak-$*$ topology. -/
theorem weakStarLp1Coord_counterexample :
    Dense c0InWeakDualLp1 ∧
      (∀ φ ∈ c0InWeakDualLp1, Tendsto (fun n ↦ weakStarLp1Coord n φ) atTop (𝓝 0)) ∧
      (∀ n : ℕ, ‖lpInftyCoordFunctional n‖ = 1) ∧
      BddAbove (Set.range fun n : ℕ ↦ ‖lpInftyCoordFunctional n‖) ∧
      (⨆ n : ℕ, ‖lpInftyCoordFunctional n‖) = 1 ∧
      (∀ n : ℕ, weakStarLp1Coord n (toWeakDualLp1 1) = 1) ∧
      ¬ Tendsto (fun n ↦ weakStarLp1Coord n (toWeakDualLp1 1)) atTop (𝓝 0) ∧
      ¬ IsAsymptoticallyEquicontinuousSeq weakStarLp1Coord := by
  have hdense := dense_c0InWeakDualLp1
  have hc0 : ∀ φ ∈ c0InWeakDualLp1, Tendsto (fun n ↦ weakStarLp1Coord n φ) atTop (𝓝 0) :=
    fun _ hφ ↦ weakStarLp1Coord_tendsto_zero_on_c0 hφ
  have hone : ∀ n : ℕ, weakStarLp1Coord n (toWeakDualLp1 1) = 1 := fun n ↦ by
    rw [weakStarLp1Coord_toWeakDualLp1, lp.infty_coeFn_one, Pi.one_apply]
  have hnot_lim : ¬ Tendsto (fun n ↦ weakStarLp1Coord n (toWeakDualLp1 1)) atTop (𝓝 0) := by
    intro hlim
    have hlim1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by simpa only [hone] using hlim
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hlim1 1 zero_lt_one).exists
    norm_num at hn
  have hnot_asymp : ¬ IsAsymptoticallyEquicontinuousSeq weakStarLp1Coord := by
    intro hasymp
    have hall := (tendsto_iff_tendsto_dense_and_isAsymptoticallyEquicontinuousSeq
      hdense weakStarLp1Coord 0).mpr ⟨fun φ hφ ↦ by simpa only [zero_apply] using hc0 φ hφ, hasymp⟩
    exact hnot_lim (by simpa only [zero_apply] using hall (toWeakDualLp1 1))
  exact ⟨hdense, hc0, norm_lpInftyCoordFunctional, bddAbove_norm_lpInftyCoordFunctional,
    ciSup_norm_lpInftyCoordFunctional, hone, hnot_lim, hnot_asymp⟩

end WeakStarLp1

/-! ### 2. Weak-$*$ / weak topology on `ℓ²` -/

section WeakStarLp2

/-- Canonical linear isomorphism between `ℓ²` (`lp (fun _ : ℕ ↦ ℝ) 2`) and
`WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)`. -/
noncomputable def toWeakDualLp2 :
    lp (fun _ : ℕ ↦ ℝ) 2 ≃ₗ[ℝ] WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  (lp.dualEquiv ℝ ℕ 2 2 (by norm_num)).toLinearEquiv.trans StrongDual.toWeakDual

/-- Evaluation formula for `toWeakDualLp2 x` on `y : lp (fun _ : ℕ ↦ ℝ) 2`. -/
@[simp]
theorem toWeakDualLp2_apply (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    toWeakDualLp2 x y = ∑' k : ℕ, (x : ℕ → ℝ) k * (y : ℕ → ℝ) k := by
  simp only [toWeakDualLp2, LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    StrongDual.toWeakDual_apply, lp.dualEquiv_apply]

/-- Evaluation of `toWeakDualLp2 x` at `lp.single 2 n 1` recovers `x n`. -/
theorem toWeakDualLp2_single (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    toWeakDualLp2 x (lp.single 2 n (1 : ℝ)) = (x : ℕ → ℝ) n := by
  simp only [toWeakDualLp2, LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    StrongDual.toWeakDual_apply, lp.dualEquiv_apply_single, mul_one]

/-- The `n`-th coordinate functional `π_n : WeakDual ℝ (lp _ 2) →L[ℝ] ℝ`. -/
noncomputable def weakStarLp2Coord (n : ℕ) : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun φ ↦ φ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := WeakDual.eval_continuous (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))

/-- Evaluation of `weakStarLp2Coord n` on `toWeakDualLp2 x` equals `x n`. -/
@[simp]
theorem weakStarLp2Coord_toWeakDualLp2 (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    weakStarLp2Coord n (toWeakDualLp2 x) = (x : ℕ → ℝ) n := by
  change toWeakDualLp2 x (lp.single 2 n (1 : ℝ)) = (x : ℕ → ℝ) n
  exact toWeakDualLp2_single x n

/-- For every `φ : WeakDual ℝ (lp _ 2)`, `weakStarLp2Coord n φ → 0` as `n → ∞`. -/
theorem weakStarLp2Coord_tendsto_zero (φ : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :
    Tendsto (fun n ↦ weakStarLp2Coord n φ) atTop (𝓝 0) := by
  obtain ⟨x, rfl⟩ := toWeakDualLp2.surjective φ
  simp_rw [weakStarLp2Coord_toWeakDualLp2]
  have hmem : Memℓp (x : ℕ → ℝ) 2 := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hmem
  have hsq : Tendsto (fun n : ℕ ↦ ‖(x : ℕ → ℝ) n‖ ^ (2 : ℝ)) atTop (𝓝 0) :=
    hmem.tendsto_atTop_zero
  rw [Metric.tendsto_nhds] at hsq ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsq (ε ^ 2) (sq_pos_of_pos hε))
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have h1 : ‖(x : ℕ → ℝ) n‖ ^ (2 : ℝ) < ε ^ 2 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      using hN n hn
  rw [Real.rpow_two, Real.norm_eq_abs] at h1
  rw [Real.dist_eq, sub_zero]
  nlinarith [abs_nonneg ((x : ℕ → ℝ) n)]

/-- For `U₀ = { φ | |φ (lp.single 2 0 1)| < 1 }`, `weakStarLp2Coord 0 '' U₀ = Set.Ioo (-1) 1`. -/
theorem erratum_weakStarLp2_nhds_image_eq_Ioo :
    { φ : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) | |φ (lp.single 2 0 (1 : ℝ))| < 1 } ∈
        𝓝 (0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      weakStarLp2Coord 0 ''
          { φ : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) | |φ (lp.single 2 0 (1 : ℝ))| < 1 } =
        Set.Ioo (-1 : ℝ) 1 := by
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
  have hU_open : IsOpen { φ : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) | |φ e0| < 1 } :=
    isOpen_lt (continuous_abs.comp (WeakDual.eval_continuous e0)) continuous_const
  have h0U : (0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∈
      { φ : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) | |φ e0| < 1 } := by
    change |(0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) e0| < 1
    have hz : (0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) e0 = 0 := rfl
    rw [hz, abs_zero]
    exact zero_lt_one
  refine ⟨hU_open.mem_nhds h0U, ?_⟩
  ext t
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Ioo]
  refine ⟨fun ⟨φ, hφ, hφt⟩ ↦ hφt ▸ abs_lt.mp hφ, fun ht ↦ ⟨t • toWeakDualLp2 e0, ?_, ?_⟩⟩
  · change |(t • toWeakDualLp2 e0) e0| < 1
    have heval : (t • toWeakDualLp2 e0) e0 = t * (toWeakDualLp2 e0 e0) := rfl
    rw [heval, toWeakDualLp2_single]
    simp only [e0, lp.single_apply_self, mul_one]
    exact abs_lt.mpr ht
  · simp only [map_smul, weakStarLp2Coord_toWeakDualLp2, e0, lp.single_apply_self, smul_eq_mul,
      mul_one]

/-- Counterexample to `main.tex:168`: `U₀ = { φ | |φ (lp.single 2 0 1)| < 1 }` is a weak-$*$
`0`-neighborhood containing a non-zero subspace, yet `weakStarLp2Coord 0 '' U₀ ≠ Set.univ`. -/
theorem erratum_weakStarLp2_nhds_not_forall_image_univ :
    ∃ U ∈ 𝓝 (0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)),
      (∃ W : Submodule ℝ (WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)), W ≠ ⊥ ∧ (W : Set _) ⊆ U) ∧
        weakStarLp2Coord 0 '' U ≠ Set.univ := by
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
  let U : Set (WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := { φ | |φ e0| < 1 }
  let W : Submodule ℝ (WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
    { carrier := { φ | φ e0 = 0 }
      add_mem' := fun {φ ψ} hφ hψ ↦ by change φ e0 + ψ e0 = 0; rw [hφ, hψ, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {φ} hφ ↦ by change c * φ e0 = 0; rw [hφ, mul_zero] }
  have hW_ne : W ≠ ⊥ := by
    intro hbot
    have hmem : toWeakDualLp2 (lp.single 2 1 (1 : ℝ)) ∈ W := by
      change toWeakDualLp2 (lp.single 2 1 (1 : ℝ)) e0 = 0
      rw [toWeakDualLp2_single, lp.single_apply_ne _ _ _ (by omega)]
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := congrArg (fun φ ↦ φ (lp.single 2 1 (1 : ℝ))) hmem
    rw [toWeakDualLp2_single, lp.single_apply_self] at h1
    change (1 : ℝ) = (0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (lp.single 2 1 (1 : ℝ)) at h1
    have hz : (0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (lp.single 2 1 (1 : ℝ)) = 0 := rfl
    rw [hz] at h1
    exact one_ne_zero h1
  have hWU : (W : Set _) ⊆ U := fun φ hφ ↦ by
    change |φ e0| < 1; have h0 : φ e0 = 0 := hφ; rw [h0, abs_zero]; exact zero_lt_one
  have himg : weakStarLp2Coord 0 '' U ≠ Set.univ := by
    rw [erratum_weakStarLp2_nhds_image_eq_Ioo.2]
    intro huniv
    have h1 : (1 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := huniv ▸ Set.mem_univ 1
    linarith [h1.2]
  exact ⟨U, erratum_weakStarLp2_nhds_image_eq_Ioo.1, ⟨W, hW_ne, hWU⟩, himg⟩

/-- Literal negation of `main.tex:168`: it is false that `weakStarLp2Coord n '' U = Set.univ`
for every weak-$*$ `0`-neighborhood `U` and every `n : ℕ`. -/
theorem not_forall_weakStarLp2_nhds_forall_image_univ :
    ¬ (∀ U ∈ 𝓝 (0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)),
      ∀ n : ℕ, weakStarLp2Coord n '' U = Set.univ) := by
  intro h
  obtain ⟨U, hU, _, himg⟩ := erratum_weakStarLp2_nhds_not_forall_image_univ
  exact himg (h U hU 0)

private theorem toWeakDualLp2_sum_single {m : ℕ} (c : Fin m → ℝ)
    (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    toWeakDualLp2 (∑ j : Fin m, c j • lp.single 2 j.1 (1 : ℝ)) y =
      ∑ j : Fin m, c j * (y : ℕ → ℝ) j.1 := by
  rw [toWeakDualLp2_apply]
  have hterm : ∀ k : ℕ,
      ((∑ j : Fin m, c j • lp.single 2 j.1 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) : ℕ → ℝ) k *
        (y : ℕ → ℝ) k =
        ∑ j : Fin m, ((c j • lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.1 (1 : ℝ) :
          lp (fun _ : ℕ ↦ ℝ) 2) : ℕ → ℝ) k * (y : ℕ → ℝ) k := fun k ↦ by
    rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_mul]
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum fun j _ ↦ ?_]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tsum_eq_single j.1]
    · simp
    · intro k hk; simp [hk]
  · refine summable_of_ne_finset_zero (s := {j.1}) fun k hk ↦ ?_
    rw [Finset.mem_singleton] at hk; simp [hk]

/-- Every weak-$*$ `0`-neighborhood `U` in `WeakDual ℝ (lp _ 2)` contains a non-zero subspace. -/
theorem weakStarLp2_nhds_contains_nonzero_submodule
    {U : Set (WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))}
    (hU : U ∈ 𝓝 (0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))) :
    ∃ W : Submodule ℝ (WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)), W ≠ ⊥ ∧ (W : Set _) ⊆ U := by
  obtain ⟨s, r, hr_pos, hsub⟩ :=
    ((WeakDual.withSeminorms ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).mem_nhds_iff 0 U).mp hU
  let W : Submodule ℝ (WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
    { carrier := { φ | ∀ y ∈ s, φ y = 0 }
      add_mem' := fun {φ ψ} hφ hψ y hy ↦ by
        change φ y + ψ y = 0; rw [hφ y hy, hψ y hy, add_zero]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c {φ} hφ y hy ↦ by change c * φ y = 0; rw [hφ y hy, mul_zero] }
  have hWU : (W : Set _) ⊆ U := fun φ hφ ↦ hsub <| by
    rw [Seminorm.mem_ball_zero]
    refine lt_of_le_of_lt (Seminorm.finset_sup_apply_le le_rfl fun y hy ↦ ?_) hr_pos
    rw [WeakDual.seminormFamily_apply, hφ y hy, norm_zero]
  let k := s.card
  let Φ : (Fin (k + 1) → ℝ) →ₗ[ℝ] (s → ℝ) :=
    { toFun := fun c y ↦ ∑ j : Fin (k + 1), c j * (y.1 : ℕ → ℝ) j.1
      map_add' := fun _ _ ↦ by ext y; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hfinrank : Module.finrank ℝ (s → ℝ) < Module.finrank ℝ (Fin (k + 1) → ℝ) := by
    simp only [Module.finrank_pi, Fintype.card_coe, Fintype.card_fin, k]; omega
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hfinrank
  rw [Submodule.ne_bot_iff] at hker_ne
  obtain ⟨c, hc_ker, hc_ne⟩ := hker_ne
  rw [LinearMap.mem_ker] at hc_ker
  let v : lp (fun _ : ℕ ↦ ℝ) 2 := ∑ j : Fin (k + 1), c j • lp.single 2 j.1 (1 : ℝ)
  have hv_ne : v ≠ 0 := by
    intro hv0; apply hc_ne; ext j
    have h0 : (v : ℕ → ℝ) j.1 = 0 := by rw [hv0, lp.coeFn_zero, Pi.zero_apply]
    simp only [v, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    rw [Finset.sum_eq_single j] at h0
    · simpa using h0
    · intro i _ hij; have hne : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h.symm); simp [hne]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hw_mem : toWeakDualLp2 v ∈ W := fun y hy ↦
    (toWeakDualLp2_sum_single c y).trans (congrFun hc_ker ⟨y, hy⟩)
  have hW_ne : W ≠ ⊥ := by
    intro hbot; rw [hbot, Submodule.mem_bot] at hw_mem
    exact hv_ne (toWeakDualLp2.injective (hw_mem.trans (map_zero toWeakDualLp2).symm))
  exact ⟨W, hW_ne, hWU⟩

/-- Sharp replacement for `main.tex:168`: for every weak-$*$ `0`-neighborhood `U`, there exists
`n : ℕ` with `weakStarLp2Coord n '' U = Set.univ`. -/
theorem weakStarLp2_nhds_exists_image_univ
    {U : Set (WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))}
    (hU : U ∈ 𝓝 (0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))) :
    ∃ n : ℕ, weakStarLp2Coord n '' U = Set.univ := by
  obtain ⟨W, hW_ne, hWU⟩ := weakStarLp2_nhds_contains_nonzero_submodule hU
  rw [Submodule.ne_bot_iff] at hW_ne
  obtain ⟨w, hwW, hw_ne⟩ := hW_ne
  obtain ⟨v, rfl⟩ := toWeakDualLp2.surjective w
  have hv_ne : v ≠ 0 := fun hv0 ↦ hw_ne (hv0 ▸ map_zero toWeakDualLp2)
  obtain ⟨n, hn⟩ := Function.ne_iff.mp (fun h ↦ hv_ne (lp.ext h))
  refine ⟨n, Set.eq_univ_of_forall fun t ↦ ?_⟩
  refine ⟨(t / (v : ℕ → ℝ) n) • toWeakDualLp2 v, hWU (W.smul_mem _ hwW), ?_⟩
  simp only [map_smul, weakStarLp2Coord_toWeakDualLp2, smul_eq_mul]
  exact div_mul_cancel₀ t hn

/-- Canonical continuous linear equivalence `WeakDual ℝ ℝ ≃L[ℝ] ℝ` via evaluation at `1`. -/
noncomputable def weakDualRealEquiv : WeakDual ℝ ℝ ≃L[ℝ] ℝ where
  toFun ψ := ψ 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t := StrongDual.toWeakDual (t • ContinuousLinearMap.id ℝ ℝ)
  left_inv ψ := ContinuousLinearMap.ext fun x ↦ by
    change (StrongDual.toWeakDual (ψ 1 • ContinuousLinearMap.id ℝ ℝ)) x = ψ x
    rw [StrongDual.toWeakDual_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  right_inv t := by
    change (StrongDual.toWeakDual (t • ContinuousLinearMap.id ℝ ℝ)) 1 = t
    rw [StrongDual.toWeakDual_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      mul_one]
  continuous_toFun := WeakDual.eval_continuous (1 : ℝ)
  continuous_invFun := by
    refine WeakDual.continuous_of_continuous_eval fun x ↦ ?_
    have hev : (fun t : ℝ ↦ (StrongDual.toWeakDual (t • ContinuousLinearMap.id ℝ ℝ)) x) =
        fun t : ℝ ↦ t * x := funext fun t ↦ by
      rw [StrongDual.toWeakDual_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [hev]
    exact continuous_mul_const x

/-- Forward evaluation formula for `weakDualRealEquiv`. -/
@[simp]
theorem weakDualRealEquiv_apply (ψ : WeakDual ℝ ℝ) : weakDualRealEquiv ψ = ψ 1 := by
  simp only [weakDualRealEquiv]
  rfl

/-- Inverse evaluation formula for `weakDualRealEquiv`. -/
@[simp]
theorem weakDualRealEquiv_symm_apply (t x : ℝ) : weakDualRealEquiv.symm t x = t * x := by
  simp only [weakDualRealEquiv]
  change (StrongDual.toWeakDual (t • ContinuousLinearMap.id ℝ ℝ)) x = t * x
  rw [StrongDual.toWeakDual_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]

/-- `weakStarLp2Coord` is neither equicontinuous at zero nor equicontinuous. -/
theorem not_equicontinuous_weakStarLp2Coord :
    ¬ LocallyConvex.IsEquicontinuousAtZero (fun n φ ↦ weakStarLp2Coord n φ) ∧
      ¬ Equicontinuous (fun n (φ : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ↦ weakStarLp2Coord n φ) := by
  have hnot0 : ¬ LocallyConvex.IsEquicontinuousAtZero (fun n φ ↦ weakStarLp2Coord n φ) := by
    intro heq
    obtain ⟨U, hU, hTU⟩ := heq (Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 one_pos)
    obtain ⟨n, hn⟩ := weakStarLp2_nhds_exists_image_univ hU
    obtain ⟨φ, hφU, hφ1⟩ := hn ▸ Set.mem_univ (1 : ℝ)
    have hlt : |weakStarLp2Coord n φ| < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hTU φ hφU n
    rw [hφ1, abs_one] at hlt
    exact lt_irrefl 1 hlt
  have hnoteq :
      ¬ Equicontinuous (fun n (φ : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ↦ weakStarLp2Coord n φ) := by
    intro heq
    have heq' :
        Equicontinuous (fun n (φ : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ↦
          (weakStarLp2Coord n).toAddMonoidHom φ) := heq
    rw [← LocallyConvex.isEquicontinuousAtZero_iff_equicontinuous] at heq'
    exact hnot0 heq'
  exact ⟨hnot0, hnoteq⟩

/-- Viewing `ℝ` as `WeakDual ℝ ℝ` via `weakDualRealEquiv`,
`n ↦ weakDualRealEquiv.symm.toContinuousLinearMap.comp (weakStarLp2Coord n)` is neither
equicontinuous at zero nor equicontinuous. -/
theorem not_equicontinuous_weakStarLp2Coord_weakDual :
    ¬ LocallyConvex.IsEquicontinuousAtZero
        (fun n (φ : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ↦
          (weakDualRealEquiv.symm.toContinuousLinearMap.comp (weakStarLp2Coord n)) φ) ∧
      ¬ @Equicontinuous _ _ _ _ (IsTopologicalAddGroup.rightUniformSpace (WeakDual ℝ ℝ))
        (fun n (φ : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ↦
          (weakDualRealEquiv.symm.toContinuousLinearMap.comp (weakStarLp2Coord n)) φ) := by
  have hnot0 :
      ¬ LocallyConvex.IsEquicontinuousAtZero
        (fun n (φ : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ↦
          (weakDualRealEquiv.symm.toContinuousLinearMap.comp (weakStarLp2Coord n)) φ) := by
    intro heq
    let V : Set (WeakDual ℝ ℝ) := { ψ | |ψ 1| < 1 }
    have hV_open : IsOpen V :=
      isOpen_lt (continuous_abs.comp (WeakDual.eval_continuous (1 : ℝ))) continuous_const
    have h0V : (0 : WeakDual ℝ ℝ) ∈ V := by
      change |(0 : WeakDual ℝ ℝ) 1| < 1
      have hz : (0 : WeakDual ℝ ℝ) 1 = 0 := rfl
      rw [hz, abs_zero]
      exact zero_lt_one
    obtain ⟨U, hU, hTU⟩ := heq V (hV_open.mem_nhds h0V)
    obtain ⟨n, hn⟩ := weakStarLp2_nhds_exists_image_univ hU
    obtain ⟨φ, hφU, hφ1⟩ := hn ▸ Set.mem_univ (1 : ℝ)
    have hlt : |weakStarLp2Coord n φ * 1| < 1 := by
      simpa only [V, Set.mem_ofPred_eq, ContinuousLinearMap.coe_comp,
        ContinuousLinearEquiv.coe_coe, Function.comp_apply,
        weakDualRealEquiv_symm_apply] using hTU φ hφU n
    rw [hφ1, mul_one, abs_one] at hlt
    exact lt_irrefl 1 hlt
  let _ : UniformSpace (WeakDual ℝ ℝ) := IsTopologicalAddGroup.rightUniformSpace (WeakDual ℝ ℝ)
  have _ : IsUniformAddGroup (WeakDual ℝ ℝ) := isUniformAddGroup_of_addCommGroup
  have hnoteq :
      ¬ Equicontinuous
        (fun n (φ : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ↦
          (weakDualRealEquiv.symm.toContinuousLinearMap.comp (weakStarLp2Coord n)) φ) := by
    intro heq
    have heq' :
        Equicontinuous
          (fun n (φ : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ↦
            (weakDualRealEquiv.symm.toContinuousLinearMap.comp
              (weakStarLp2Coord n)).toAddMonoidHom φ) := heq
    rw [← LocallyConvex.isEquicontinuousAtZero_iff_equicontinuous] at heq'
    exact hnot0 heq'
  exact ⟨hnot0, hnoteq⟩

/-- Full summary of the weak-$*$ `ℓ²` separating example (`Example \ref{X:equicts}`):
`π_n(φ) → 0` for every `φ ∈ (ℓ²)*` and `(π_n)` is asymptotically equicontinuous, yet `(π_n)` is
neither equicontinuous at zero nor equicontinuous (whether valued in `ℝ` or `WeakDual ℝ ℝ`). -/
theorem weakStarLp2Coord_counterexample :
    (∀ φ : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
        Tendsto (fun n ↦ weakStarLp2Coord n φ) atTop (𝓝 0)) ∧
      IsAsymptoticallyEquicontinuousSeq weakStarLp2Coord ∧
      ¬ LocallyConvex.IsEquicontinuousAtZero (fun n φ ↦ weakStarLp2Coord n φ) ∧
      ¬ Equicontinuous
          (fun n (φ : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ↦ weakStarLp2Coord n φ) ∧
      ¬ LocallyConvex.IsEquicontinuousAtZero
          (fun n (φ : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ↦
            (weakDualRealEquiv.symm.toContinuousLinearMap.comp (weakStarLp2Coord n)) φ) :=
  ⟨weakStarLp2Coord_tendsto_zero,
    isAsymptoticallyEquicontinuousSeq_of_forall_tendsto_zero weakStarLp2Coord_tendsto_zero,
    not_equicontinuous_weakStarLp2Coord.1, not_equicontinuous_weakStarLp2Coord.2,
    not_equicontinuous_weakStarLp2Coord_weakDual.1⟩

end WeakStarLp2

end Papers.arxiv_2302_06722
