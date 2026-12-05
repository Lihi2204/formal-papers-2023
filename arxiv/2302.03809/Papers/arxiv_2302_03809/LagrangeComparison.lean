module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Howard, "Shur type comparison theorems
   for affine curves with application to lattice point estimates", arXiv:2302.03809 (v1),
   https://arxiv.org/abs/2302.03809. Original paper copyright (c) 2023 Ralph Howard, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import PaperLib.Analysis.ODE.ParametricLinear

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Lagrange Kernels and Higher-Order Comparison Theorems for Initial Value Problems

This module formalizes the general `n`-th order linear initial value problem theory from Section 3
of Ralph Howard, *Shur type comparison theorems for affine curves with application to lattice point
estimates* (`arXiv:2302.03809v1`): monic `n`-th order linear ordinary differential operators, their
companion-matrix Lagrange kernels, variation-of-parameters representation and uniqueness for
inhomogeneous Cauchy problems, forward positivity of Lagrange kernels, and the higher-order
two-term comparison and endpoint-rigidity theorem.

## Main declarations

* `ODE.monicLinearOp`, `ODE.twoTermCoeff`, `ODE.lagrangeCompanion`, `ODE.lagrangeKernel`: the
  monic `n`-th order linear differential operator `y⁽ⁿ⁾ + ∑ⱼ aⱼ y⁽ʲ⁾`, its two-term specialization
  `y⁽ⁿ⁾ + κ y⁽ℓ⁾`, its companion matrix, and its Lagrange kernel constructed via
  `TauCeti.linearPropagator` and `TauCeti.extendIcc`, together with joint continuity, `Cⁿ`
  regularity, initial conditions, differential equation, and ODE uniqueness.
* `ODE.contDiffOn_integral_lagrangeKernel_mul`,
  `ODE.iteratedDerivWithin_integral_lagrangeKernel_mul`,
  `ODE.monicLinearOp_integral_lagrangeKernel_mul`,
  `ODE.eq_integral_lagrangeKernel_mul_of_monicLinearOp_eq`: variation-of-parameters solution and
  uniqueness for inhomogeneous Cauchy problems with zero initial data.
* `ODE.IsForwardPositiveOn`, `ODE.exists_ordConnected_isForwardPositiveOn_lagrangeKernel`,
  `ODE.comparison_ge_of_le_coeff`, `ODE.comparison_le_of_ge_coeff`,
  `ODE.comparison_eq_of_le_coeff_of_eq_right`, `ODE.comparison_eq_of_ge_coeff_of_eq_right`:
  forward positivity of kernels, local forward positivity near any basepoint, and `n`-th order
  two-term comparison inequalities with endpoint equality rigidity.

## Source correspondence

- Source file: `affine_lattice.tex` (`arXiv:2302.03809v1`),
  Section 3 (`\label{sec:initial_valus_problems}`).
- `\label{LKernel}`, `\eqref{eq:K_eqn}`, `\eqref{eq:K_initial}`: `ODE.monicLinearOp`,
  `ODE.twoTermCoeff`, `ODE.lagrangeCompanion`, `ODE.lagrangeKernel`,
  `ODE.lagrangeKernel_eq_linearPropagator_extendIcc`, `ODE.continuousOn_lagrangeKernel`,
  `ODE.contDiffOn_lagrangeKernel`, `ODE.monicLinearOp_lagrangeKernel`,
  `ODE.iteratedDerivWithin_lagrangeKernel_self_of_lt`,
  `ODE.iteratedDerivWithin_lagrangeKernel_self`, `ODE.eq_on_of_monicLinearOp_eq`,
  `ODE.eq_lagrangeKernel_of_monicLinearOp_eq_zero`.
- `\label{thm:LK-solves}`: `ODE.contDiffOn_integral_lagrangeKernel_mul`,
  `ODE.iteratedDerivWithin_integral_lagrangeKernel_mul`,
  `ODE.iteratedDerivWithin_integral_lagrangeKernel_mul_self`,
  `ODE.monicLinearOp_integral_lagrangeKernel_mul`,
  `ODE.eq_integral_lagrangeKernel_mul_of_monicLinearOp_eq`.
- `\label{K_is_pos}`: `ODE.IsForwardPositiveOn`,
  `ODE.exists_ordConnected_isForwardPositiveOn_lagrangeKernel`.
- `\label{thm:comp-y'>0}`, `\eqref{+3}`, `\eqref{+4}`: `ODE.comparison_ge_of_le_coeff`,
  `ODE.comparison_le_of_ge_coeff`, `ODE.comparison_eq_of_le_coeff_of_eq_right`,
  `ODE.comparison_eq_of_ge_coeff_of_eq_right`.
-/

public section

open Set Filter intervalIntegral
open scoped Matrix Matrix.Norms.Operator Topology ContDiff

namespace Papers.arxiv_2302_03809

/-! ### Interval and Matrix Calculus Helpers -/

private lemma min_mem_of_mem {I : Set ℝ} {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : min x y ∈ I := by
  rcases min_choice x y with h | h <;> rwa [h]

private lemma max_mem_of_mem {I : Set ℝ} {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : max x y ∈ I := by
  rcases max_choice x y with h | h <;> rwa [h]

private lemma uniqueDiffOn_of_ordConnected {I : Set ℝ} (hI : I.OrdConnected)
    (hne : I.Nontrivial) : UniqueDiffOn ℝ I := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hne
  refine uniqueDiffOn_convex hI.convex ?_
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact ⟨(x + y) / 2, mem_interior.2
      ⟨Ioo x y, Ioo_subset_Icc_self.trans (hI.out hx hy), isOpen_Ioo, by constructor <;> linarith⟩⟩
  · exact ⟨(y + x) / 2, mem_interior.2
      ⟨Ioo y x, Ioo_subset_Icc_self.trans (hI.out hy hx), isOpen_Ioo, by constructor <;> linarith⟩⟩

private lemma exists_Icc_mem_nhdsWithin_of_nontrivial {I : Set ℝ} (hne : I.Nontrivial)
    {r s₀ : ℝ} (hr : r ∈ I) (hs₀ : s₀ ∈ I) :
    ∃ c ∈ I, ∃ d ∈ I, c < d ∧ r ∈ Icc c d ∧ s₀ ∈ Icc c d ∧ Icc c d ∈ 𝓝[I] s₀ := by
  obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := hne
  let x := min (min r s₀) (min p₁ p₂)
  let y := max (max r s₀) (max p₁ p₂)
  have hxI : x ∈ I := min_mem_of_mem (min_mem_of_mem hr hs₀) (min_mem_of_mem hp₁ hp₂)
  have hyI : y ∈ I := max_mem_of_mem (max_mem_of_mem hr hs₀) (max_mem_of_mem hp₁ hp₂)
  have hxy : x < y := by
    have hp : min p₁ p₂ < max p₁ p₂ := by
      rcases lt_or_gt_of_ne hpne with h | h
      · simpa [min_eq_left h.le, max_eq_right h.le] using h
      · simpa [min_eq_right h.le, max_eq_left h.le] using h
    exact lt_of_le_of_lt (min_le_right _ _) (hp.trans_le (le_max_right _ _))
  have hc_ex : ∃ c ∈ I, c ≤ x ∧ Ici c ∈ 𝓝[I] s₀ := by
    by_cases hlt : ∃ c ∈ I, c < s₀
    · obtain ⟨c₀, hc₀, hc₀s⟩ := hlt
      exact ⟨min c₀ x, min_mem_of_mem hc₀ hxI, min_le_right _ _,
        nhdsWithin_le_nhds (Ici_mem_nhds ((min_le_left _ _).trans_lt hc₀s))⟩
    · push Not at hlt
      exact ⟨x, hxI, le_rfl, Filter.mem_of_superset self_mem_nhdsWithin fun u hu ↦
        ((min_le_left _ _).trans (min_le_right _ _)).trans (hlt u hu)⟩
  have hd_ex : ∃ d ∈ I, y ≤ d ∧ Iic d ∈ 𝓝[I] s₀ := by
    by_cases hgt : ∃ d ∈ I, s₀ < d
    · obtain ⟨d₀, hd₀, hd₀s⟩ := hgt
      exact ⟨max d₀ y, max_mem_of_mem hd₀ hyI, le_max_right _ _,
        nhdsWithin_le_nhds (Iic_mem_nhds (hd₀s.trans_le (le_max_left _ _)))⟩
    · push Not at hgt
      exact ⟨y, hyI, le_rfl, Filter.mem_of_superset self_mem_nhdsWithin fun u hu ↦
        (hgt u hu).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  obtain ⟨c, hcI, hcx, hc_nhds⟩ := hc_ex
  obtain ⟨d, hdI, hyd, hd_nhds⟩ := hd_ex
  exact ⟨c, hcI, d, hdI, hcx.trans_lt (hxy.trans_le hyd),
    ⟨hcx.trans ((min_le_left _ _).trans (min_le_left _ _)),
      ((le_max_left _ _).trans (le_max_left _ _)).trans hyd⟩,
    ⟨hcx.trans ((min_le_left _ _).trans (min_le_right _ _)),
      ((le_max_right _ _).trans (le_max_left _ _)).trans hyd⟩,
    inter_mem hc_nhds hd_nhds⟩

private lemma iteratedDerivWithin_mono {n : ℕ} {I J : Set ℝ} (hJI : J ⊆ I)
    (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J) {y : ℝ → ℝ} (hy : ContDiffOn ℝ n y I)
    {j : ℕ} (hj : j ≤ n) :
    EqOn (iteratedDerivWithin j y J) (iteratedDerivWithin j y I) J := by
  induction j with
  | zero => intro _ _; simp
  | succ j ih =>
    have hj_lt : j < n := Nat.lt_of_succ_le hj
    intro s hs
    have hdJ := ((hy.differentiableOn_iteratedDerivWithin (by exact_mod_cast hj_lt) hI s (hJI hs))
      |>.hasDerivWithinAt.mono hJI).congr (ih hj_lt.le) (ih hj_lt.le hs)
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, hdJ.derivWithin (hJ s hs)]

private noncomputable def matrixEntryCLM {k : ℕ} (i j : Fin k) :
    Matrix (Fin k) (Fin k) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1 fun A ↦ by
      rw [one_mul, Matrix.linfty_opNorm_def]
      exact_mod_cast (Finset.single_le_sum (f := fun l ↦ ‖A i l‖₊) (fun _ _ ↦ zero_le)
        (Finset.mem_univ j)).trans
        (Finset.le_sup (f := fun r ↦ ∑ l : Fin k, ‖A r l‖₊) (Finset.mem_univ i))

private lemma hasDerivAt_matrix_entry {k : ℕ} {X : ℝ → Matrix (Fin k) (Fin k) ℝ}
    {X' : Matrix (Fin k) (Fin k) ℝ} {t : ℝ} (hX : HasDerivAt X X' t) (i j : Fin k) :
    HasDerivAt (fun τ ↦ X τ i j) (X' i j) t :=
  (matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt t hX

private def matrixBasisElem {k : ℕ} (i j : Fin k) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i' j' ↦ if i' = i then if j' = j then 1 else 0 else 0

private lemma matrix_eq_sum_basis {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    A = ∑ i : Fin k, ∑ j : Fin k, A i j • matrixBasisElem i j := by
  ext i' j'; simp [matrixBasisElem, Matrix.sum_apply]

private lemma continuous_finset_sum_aux {X α : Type*} [TopologicalSpace X] [AddCommMonoid α]
    [TopologicalSpace α] [ContinuousAdd α] {k : ℕ} (s : Finset (Fin k)) {f : Fin k → X → α}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a _ ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum_univ {X α : Type*} [TopologicalSpace X] [AddCommMonoid α]
    [TopologicalSpace α] [ContinuousAdd α] {k : ℕ} {f : Fin k → X → α}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : Fin k, f i x) :=
  continuous_finset_sum_aux Finset.univ fun i _ ↦ hf i

private lemma continuousOn_sum_univ {X α : Type*} [TopologicalSpace X] [AddCommMonoid α]
    [TopologicalSpace α] [ContinuousAdd α] {S : Set X} {k : ℕ} {f : Fin k → X → α}
    (hf : ∀ i, ContinuousOn (f i) S) : ContinuousOn (fun x ↦ ∑ i : Fin k, f i x) S := by
  have h (s : Finset (Fin k)) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuousOn_const
    | insert a _ ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
  exact h Finset.univ

private lemma hasDerivAt_sum_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {f : Fin k → ℝ → E} {f' : Fin k → E} {t : ℝ}
    (hf : ∀ i, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun τ ↦ ∑ i : Fin k, f i τ) (∑ i : Fin k, f' i) t := by
  have h (s : Finset (Fin k)) : HasDerivAt (fun τ ↦ ∑ i ∈ s, f i τ) (∑ i ∈ s, f' i) t := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hasDerivAt_const t (0 : E)
    | insert a _ ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
  exact h Finset.univ

private lemma hasDerivWithinAt_sum_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set ℝ} {k : ℕ} {f : Fin k → ℝ → E} {f' : Fin k → E} {t : ℝ}
    (hf : ∀ i, HasDerivWithinAt (f i) (f' i) S t) :
    HasDerivWithinAt (fun τ ↦ ∑ i : Fin k, f i τ) (∑ i : Fin k, f' i) S t := by
  have h (s : Finset (Fin k)) : HasDerivWithinAt (fun τ ↦ ∑ i ∈ s, f i τ) (∑ i ∈ s, f' i) S t := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hasDerivWithinAt_const t S (0 : E)
    | insert a _ ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
  exact h Finset.univ

private lemma continuousOn_matrix_of_entries {X : Type*} [TopologicalSpace X] {k : ℕ}
    {S : Set X} {M : X → Matrix (Fin k) (Fin k) ℝ}
    (h : ∀ i j, ContinuousOn (fun x ↦ M x i j) S) : ContinuousOn M S := by
  rw [funext fun x ↦ matrix_eq_sum_basis (M x)]
  exact continuousOn_sum_univ fun i ↦ continuousOn_sum_univ fun j ↦ (h i j).smul continuousOn_const

private lemma hasDerivWithinAt_matrix_of_entries {k : ℕ} {S : Set ℝ}
    {M : ℝ → Matrix (Fin k) (Fin k) ℝ} {M' : Matrix (Fin k) (Fin k) ℝ}
    {t : ℝ} (h : ∀ i j, HasDerivWithinAt (fun τ ↦ M τ i j) (M' i j) S t) :
    HasDerivWithinAt M M' S t := by
  rw [funext fun τ ↦ matrix_eq_sum_basis (M τ), matrix_eq_sum_basis M']
  refine hasDerivWithinAt_sum_univ fun i ↦ hasDerivWithinAt_sum_univ fun j ↦ ?_
  exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (matrixBasisElem i j)).hasFDerivAt
    |>.comp_hasDerivWithinAt t (h i j)

private lemma matrix_eq_linearPropagator_mul_on_Icc {k : ℕ} {c d : ℝ} (hcd : c ≤ d)
    {M W : ℝ → Matrix (Fin k) (Fin k) ℝ} (hM : ContinuousOn M (Icc c d))
    (hW : ∀ t ∈ Icc c d, HasDerivWithinAt W (M t * W t) (Icc c d) t)
    {r s : ℝ} (hr : r ∈ Icc c d) (hs : s ∈ Icc c d) :
    W s = TauCeti.linearPropagator (TauCeti.extendIcc c d hcd M) s r * W r := by
  let Mext := TauCeti.extendIcc c d hcd M
  have hMext : Continuous Mext := TauCeti.continuous_extendIcc_of_continuousOn hcd hM
  let Q : ℝ → Matrix (Fin k) (Fin k) ℝ := fun t ↦ TauCeti.linearPropagator Mext r t * W t
  have hQderiv : ∀ t ∈ Icc c d, HasDerivWithinAt Q 0 (Icc c d) t := fun t ht ↦
    ((TauCeti.hasDerivWithinAt_linearPropagator_extendIcc_right hcd hM r ht).mul
      (hW t ht)).congr_deriv (by rw [neg_mul, Matrix.mul_assoc, neg_add_cancel])
  have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hQderiv
    (fun _ _ ↦ norm_zero.le) (convex_Icc c d) hr hs
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  calc W s = 1 * W s := (Matrix.one_mul _).symm
    _ = (TauCeti.linearPropagator Mext s r * TauCeti.linearPropagator Mext r s) * W s := by
          rw [TauCeti.linearPropagator_mul_swap hMext s r]
    _ = TauCeti.linearPropagator Mext s r * Q s := by simp [Q, Matrix.mul_assoc]
    _ = TauCeti.linearPropagator Mext s r * W r := by
          rw [hnorm]; simp [Q, TauCeti.linearPropagator_self hMext r]

private lemma contDiff_and_iteratedDeriv_of_chain {m : ℕ} {v : Fin (m + 1) → ℝ → ℝ}
    {g : ℝ → ℝ} (hg : Continuous g)
    (hd_lt : ∀ {i : Fin (m + 1)} (hi : (i : ℕ) < m) (s : ℝ),
      HasDerivAt (v i) (v ⟨(i : ℕ) + 1, Nat.add_lt_add_right hi 1⟩ s) s)
    (hd_last : ∀ s : ℝ, HasDerivAt (v (Fin.last m)) (g s) s) :
    ContDiff ℝ (m + 1) (v 0) ∧
    (∀ (j : ℕ) (hj : j < m + 1) (s : ℝ), iteratedDeriv j (v 0) s = v ⟨j, hj⟩ s) ∧
    (∀ s : ℝ, iteratedDeriv (m + 1) (v 0) s = g s) := by
  have hcd (p : ℕ) : p ≤ m → ContDiff ℝ (p + 1 : ℕ) (v ⟨m - p, by omega⟩) := by
    induction p with
    | zero =>
      intro _
      rw [show (⟨m - 0, by omega⟩ : Fin (m + 1)) = Fin.last m from Fin.ext (by simp [Fin.last])]
      refine contDiff_one_iff_deriv.2 ⟨fun s ↦ (hd_last s).differentiableAt, ?_⟩
      rwa [show deriv (v (Fin.last m)) = g from funext fun s ↦ (hd_last s).deriv]
    | succ p ih =>
      intro hp
      have hlt : m - (p + 1) < m := by omega
      have heq_idx : (⟨m - (p + 1) + 1, Nat.add_lt_add_right hlt 1⟩ : Fin (m + 1)) =
          ⟨m - p, by omega⟩ := Fin.ext (by dsimp; omega)
      have hd (s : ℝ) : HasDerivAt (v ⟨m - (p + 1), by omega⟩) (v ⟨m - p, by omega⟩ s) s := by
        simpa only [heq_idx] using hd_lt (i := ⟨m - (p + 1), by omega⟩) hlt s
      rw [show ((p + 1 + 1 : ℕ) : ℕ∞ω) = ((p + 1 : ℕ) : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
      refine ⟨fun s ↦ (hd s).differentiableAt, by simp, ?_⟩
      rw [show deriv (v ⟨m - (p + 1), by omega⟩) = v ⟨m - p, by omega⟩ from
        funext fun s ↦ (hd s).deriv]
      exact ih (by omega)
  have hiter (j : ℕ) : ∀ (hj : j < m + 1) (s : ℝ), iteratedDeriv j (v 0) s = v ⟨j, hj⟩ s := by
    induction j with
    | zero => intro _ _; simp
    | succ j ih =>
      intro hj s
      have hj_lt : j < m := Nat.lt_of_succ_lt_succ hj
      rw [iteratedDeriv_succ, show iteratedDeriv j (v 0) = v ⟨j, by omega⟩ from
        funext (ih (by omega))]
      exact (hd_lt (i := ⟨j, by omega⟩) hj_lt s).deriv
  refine ⟨by simpa using hcd m le_rfl, hiter, fun s ↦ ?_⟩
  rw [iteratedDeriv_succ, show iteratedDeriv m (v 0) = v (Fin.last m) from
    funext (hiter m (Nat.lt_succ_self m))]
  exact (hd_last s).deriv

/-! ### Monic Linear Differential Operators and the Lagrange Kernel -/

/-- The `n`-th order monic linear differential operator on an interval `I ⊆ ℝ` with lower-order
coefficient family `a : Fin n → ℝ → ℝ`, acting on `y : ℝ → ℝ` at `s : ℝ` by
`y⁽ⁿ⁾(s) + ∑ j : Fin n, a j s * y⁽ʲ⁾(s)` (where derivatives are taken within `I`). -/
@[expose] noncomputable def monicLinearOp (n : ℕ) (a : Fin n → ℝ → ℝ) (I : Set ℝ)
    (y : ℝ → ℝ) (s : ℝ) : ℝ :=
  iteratedDerivWithin n y I s + ∑ j : Fin n, a j s * iteratedDerivWithin (j : ℕ) y I s

/-- Function-level unfolding of `monicLinearOp`. -/
theorem monicLinearOp_def (n : ℕ) (a : Fin n → ℝ → ℝ) (I : Set ℝ) (y : ℝ → ℝ) :
    monicLinearOp n a I y = fun s ↦
      iteratedDerivWithin n y I s + ∑ j : Fin n, a j s * iteratedDerivWithin (j : ℕ) y I s := rfl

@[simp, grind =] theorem monicLinearOp_apply (n : ℕ) (a : Fin n → ℝ → ℝ) (I : Set ℝ) (y : ℝ → ℝ)
    (s : ℝ) : monicLinearOp n a I y s =
      iteratedDerivWithin n y I s + ∑ j : Fin n, a j s * iteratedDerivWithin (j : ℕ) y I s := rfl

theorem monicLinearOp_zero_fun (n : ℕ) (a : Fin n → ℝ → ℝ) (I : Set ℝ) (s : ℝ) :
    monicLinearOp n a I 0 s = 0 := by
  change monicLinearOp n a I (fun _ ↦ (0 : ℝ)) s = 0; simp [monicLinearOp_apply]

/-- Additivity of `monicLinearOp` on `C^n(I)` functions over a nontrivial order-connected
interval `I`. -/
theorem monicLinearOp_add {n : ℕ} {a : Fin n → ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hne : I.Nontrivial) {y₁ y₂ : ℝ → ℝ}
    (hy₁ : ContDiffOn ℝ n y₁ I) (hy₂ : ContDiffOn ℝ n y₂ I) {s : ℝ} (hs : s ∈ I) :
    monicLinearOp n a I (y₁ + y₂) s = monicLinearOp n a I y₁ s + monicLinearOp n a I y₂ s := by
  have hud := uniqueDiffOn_of_ordConnected hI hne
  simp only [monicLinearOp_apply, iteratedDerivWithin_add hs hud (hy₁ s hs) (hy₂ s hs)]
  have hsum : (∑ j : Fin n, a j s * iteratedDerivWithin (j : ℕ) (y₁ + y₂) I s) =
      (∑ j : Fin n, a j s * iteratedDerivWithin (j : ℕ) y₁ I s) +
      ∑ j : Fin n, a j s * iteratedDerivWithin (j : ℕ) y₂ I s := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : ((j : ℕ) : WithTop ℕ∞) ≤ n := by exact_mod_cast j.isLt.le
    rw [iteratedDerivWithin_add hs hud ((hy₁ s hs).of_le hj) ((hy₂ s hs).of_le hj), mul_add]
  linarith

/-- Scalar homogeneity of `monicLinearOp`. -/
theorem monicLinearOp_smul (n : ℕ) (a : Fin n → ℝ → ℝ) (I : Set ℝ)
    (c : ℝ) (y : ℝ → ℝ) (s : ℝ) :
    monicLinearOp n a I (c • y) s = c * monicLinearOp n a I y s := by
  simp only [monicLinearOp_apply, iteratedDerivWithin_const_smul_field, smul_eq_mul,
    mul_add, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Subtraction linearity of `monicLinearOp` on `C^n(I)` functions over a nontrivial
order-connected interval `I`. -/
theorem monicLinearOp_sub {n : ℕ} {a : Fin n → ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hne : I.Nontrivial) {y₁ y₂ : ℝ → ℝ}
    (hy₁ : ContDiffOn ℝ n y₁ I) (hy₂ : ContDiffOn ℝ n y₂ I) {s : ℝ} (hs : s ∈ I) :
    monicLinearOp n a I (y₁ - y₂) s = monicLinearOp n a I y₁ s - monicLinearOp n a I y₂ s := by
  have hneg : y₁ - y₂ = y₁ + (-1 : ℝ) • y₂ := by ext t; simp [sub_eq_add_neg]
  have hy₂' : ContDiffOn ℝ n ((-1 : ℝ) • y₂) I := hy₂.const_smul (-1 : ℝ)
  rw [hneg, monicLinearOp_add hI hne hy₁ hy₂' hs, monicLinearOp_smul]
  ring

/-- Single-term coefficient family placing `κ` in derivative slot `ℓ` and `0` elsewhere, encoding
the two-term operator `y ↦ y⁽ⁿ⁾ + κ y⁽ℓ⁾`. -/
@[expose] def twoTermCoeff (n ℓ : ℕ) (κ : ℝ → ℝ) : Fin n → ℝ → ℝ :=
  fun j s ↦ if (j : ℕ) = ℓ then κ s else 0

/-- Function-level unfolding of `twoTermCoeff`. -/
theorem twoTermCoeff_def (n ℓ : ℕ) (κ : ℝ → ℝ) :
    twoTermCoeff n ℓ κ = fun (j : Fin n) s ↦ if (j : ℕ) = ℓ then κ s else 0 := rfl

@[simp, grind =] theorem twoTermCoeff_apply (n ℓ : ℕ) (κ : ℝ → ℝ) (j : Fin n) (s : ℝ) :
    twoTermCoeff n ℓ κ j s = if (j : ℕ) = ℓ then κ s else 0 := rfl

/-- When `ℓ < n`, `monicLinearOp n (twoTermCoeff n ℓ κ)` simplifies to the two-term operator
`y⁽ⁿ⁾(s) + κ(s) y⁽ℓ⁾(s)`. -/
theorem monicLinearOp_twoTermCoeff {n ℓ : ℕ} (hℓ : ℓ < n) (κ : ℝ → ℝ) (I : Set ℝ)
    (y : ℝ → ℝ) (s : ℝ) :
    monicLinearOp n (twoTermCoeff n ℓ κ) I y s =
      iteratedDerivWithin n y I s + κ s * iteratedDerivWithin ℓ y I s := by
  simp only [monicLinearOp_apply, twoTermCoeff_apply]
  congr 1
  rw [Finset.sum_eq_single ⟨ℓ, hℓ⟩]
  · simp
  · intro j _ hj; simp [show (j : ℕ) ≠ ℓ from fun h ↦ hj (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Companion matrix of size `(m + 1) × (m + 1)` associated to the `(m + 1)`-st order monic linear
differential operator with lower-order coefficients `a : Fin (m + 1) → ℝ → ℝ`. -/
@[expose] def lagrangeCompanion (m : ℕ) (a : Fin (m + 1) → ℝ → ℝ) (t : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) + 1 = (j : ℕ) then 1 else if (i : ℕ) = m then -a j t else 0

/-- Function-level unfolding of `lagrangeCompanion`. -/
theorem lagrangeCompanion_def (m : ℕ) (a : Fin (m + 1) → ℝ → ℝ) :
    lagrangeCompanion m a = fun t ↦ Matrix.of fun (i j : Fin (m + 1)) ↦
      if (i : ℕ) + 1 = (j : ℕ) then 1 else if (i : ℕ) = m then -a j t else 0 := rfl

@[simp, grind =] theorem lagrangeCompanion_apply (m : ℕ) (a : Fin (m + 1) → ℝ → ℝ) (t : ℝ)
    (i j : Fin (m + 1)) :
    lagrangeCompanion m a t i j =
      if (i : ℕ) + 1 = (j : ℕ) then 1 else if (i : ℕ) = m then -a j t else 0 := rfl

private lemma extendIcc_lagrangeCompanion (m : ℕ) (a : Fin (m + 1) → ℝ → ℝ) {c d : ℝ}
    (hcd : c ≤ d) :
    TauCeti.extendIcc c d hcd (lagrangeCompanion m a) =
      lagrangeCompanion m (fun j ↦ TauCeti.extendIcc c d hcd (a j)) := by
  ext t i j; simp [TauCeti.extendIcc_apply, lagrangeCompanion_apply]

private lemma continuousOn_lagrangeCompanion {m : ℕ} {a : Fin (m + 1) → ℝ → ℝ} {S : Set ℝ}
    (ha : ∀ j, ContinuousOn (a j) S) : ContinuousOn (lagrangeCompanion m a) S := by
  refine continuousOn_matrix_of_entries fun i j ↦ ?_
  by_cases h1 : (i : ℕ) + 1 = (j : ℕ)
  · simpa [lagrangeCompanion_apply, h1] using
      (continuousOn_const : ContinuousOn (fun _ ↦ (1 : ℝ)) S)
  · by_cases h2 : (i : ℕ) = m
    · simpa [lagrangeCompanion_apply, h2, j.isLt.ne'] using (ha j).neg
    · simpa [lagrangeCompanion_apply, h1, h2] using
        (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) S)

private lemma continuous_extendIcc_family {k : ℕ} {a : Fin k → ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (ha : ∀ j, ContinuousOn (a j) I) {c d : ℝ}
    (hcI : c ∈ I) (hdI : d ∈ I) (hcd : c ≤ d) (j : Fin k) :
    Continuous (TauCeti.extendIcc c d hcd (a j)) :=
  TauCeti.continuous_extendIcc_of_continuousOn hcd ((ha j).mono (hI.out hcI hdI))

private lemma lagrangeCompanion_mul_apply_of_lt {m : ℕ} (a : Fin (m + 1) → ℝ → ℝ) (t : ℝ)
    (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {i : Fin (m + 1)} (hi : (i : ℕ) < m)
    (k : Fin (m + 1)) :
    (lagrangeCompanion m a t * X) i k = X ⟨(i : ℕ) + 1, Nat.add_lt_add_right hi 1⟩ k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨(i : ℕ) + 1, Nat.add_lt_add_right hi 1⟩]
  · simp
  · intro j _ hj
    simp [lagrangeCompanion_apply, show (i : ℕ) + 1 ≠ (j : ℕ) from fun h ↦ hj (Fin.ext h.symm),
      hi.ne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma lagrangeCompanion_mul_apply_last {m : ℕ} (a : Fin (m + 1) → ℝ → ℝ) (t : ℝ)
    (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (k : Fin (m + 1)) :
    (lagrangeCompanion m a t * X) (Fin.last m) k = ∑ j : Fin (m + 1), -a j t * X j k := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.last, lagrangeCompanion_apply, j.isLt.ne']

/-- The **Lagrange kernel** `K(s; r)` of the `n`-th order monic linear differential operator with
coefficients `a : Fin n → ℝ → ℝ`, defined for `n = m + 1` as the `(0, m)`-entry of the
two-parameter linear propagator of `lagrangeCompanion m a` clamped to `Icc (r ⊓ s) (r ⊔ s)`,
and `0` for `n = 0`. -/
@[expose] noncomputable def lagrangeKernel : (n : ℕ) → (Fin n → ℝ → ℝ) → ℝ → ℝ → ℝ
  | 0, _, _, _ => 0
  | m + 1, a, s, r =>
    (TauCeti.linearPropagator
      (TauCeti.extendIcc (r ⊓ s) (r ⊔ s) inf_le_sup (lagrangeCompanion m a)) s r) 0 (Fin.last m)

/-- Unfolded definition of `lagrangeKernel`. -/
theorem lagrangeKernel_def (n : ℕ) (a : Fin n → ℝ → ℝ) (s r : ℝ) :
    lagrangeKernel n a s r =
      match n, a with
      | 0, _ => 0
      | m + 1, a =>
        (TauCeti.linearPropagator
          (TauCeti.extendIcc (r ⊓ s) (r ⊔ s) inf_le_sup (lagrangeCompanion m a)) s r)
          0 (Fin.last m) := by cases n <;> rfl

@[simp, grind =] theorem lagrangeKernel_zero (a : Fin 0 → ℝ → ℝ) (s r : ℝ) :
    lagrangeKernel 0 a s r = 0 := rfl

theorem lagrangeKernel_succ (m : ℕ) (a : Fin (m + 1) → ℝ → ℝ) (s r : ℝ) :
    lagrangeKernel (m + 1) a s r =
      (TauCeti.linearPropagator
        (TauCeti.extendIcc (r ⊓ s) (r ⊔ s) inf_le_sup (lagrangeCompanion m a)) s r)
        0 (Fin.last m) := rfl

/-- Compatibility of `lagrangeKernel` with any ambient compact-interval clamping: on `[c, d]`
inside an order-connected interval `I` where the coefficients `a` are continuous,
`lagrangeKernel (m + 1) a s r` coincides with the `(0, m)`-entry of
`TauCeti.linearPropagator (TauCeti.extendIcc c d hcd (lagrangeCompanion m a)) s r`. -/
theorem lagrangeKernel_eq_linearPropagator_extendIcc {m : ℕ} {a : Fin (m + 1) → ℝ → ℝ}
    {I : Set ℝ} (hI : I.OrdConnected) (ha : ∀ j, ContinuousOn (a j) I)
    {c d : ℝ} (hc : c ∈ I) (hd : d ∈ I) (hcd : c ≤ d)
    {r s : ℝ} (hr : r ∈ Icc c d) (hs : s ∈ Icc c d) :
    lagrangeKernel (m + 1) a s r =
      (TauCeti.linearPropagator
        (TauCeti.extendIcc c d hcd (lagrangeCompanion m a)) s r) 0 (Fin.last m) := by
  rw [lagrangeKernel_succ]
  have hsub_uIcc : Icc (r ⊓ s) (r ⊔ s) ⊆ Icc c d := ordConnected_Icc.uIcc_subset hr hs
  have hMcd := continuousOn_lagrangeCompanion fun j ↦ (ha j).mono (hI.out hc hd)
  have hdiff := TauCeti.linearPropagator_sub_linearPropagator
    (TauCeti.continuous_extendIcc_of_continuousOn hcd hMcd)
    (TauCeti.continuous_extendIcc_of_continuousOn inf_le_sup (hMcd.mono hsub_uIcc)) s r
  have hzero : (∫ t in r..s,
      TauCeti.linearPropagator (TauCeti.extendIcc c d hcd (lagrangeCompanion m a)) s t *
        (TauCeti.extendIcc (r ⊓ s) (r ⊔ s) inf_le_sup (lagrangeCompanion m a) t -
          TauCeti.extendIcc c d hcd (lagrangeCompanion m a) t) *
        TauCeti.linearPropagator
          (TauCeti.extendIcc (r ⊓ s) (r ⊔ s) inf_le_sup (lagrangeCompanion m a)) t r) = 0 :=
    (intervalIntegral.integral_congr fun t ht ↦ by
      rw [TauCeti.extendIcc_of_mem inf_le_sup _ ht,
        TauCeti.extendIcc_of_mem hcd _ (hsub_uIcc ht), sub_self, mul_zero, zero_mul]).trans
      intervalIntegral.integral_zero
  rw [hzero, sub_eq_zero] at hdiff; rw [hdiff]

/-- Congruence of `lagrangeKernel` under coefficient equality on `uIcc r s`. -/
theorem lagrangeKernel_congr {n : ℕ} {a₁ a₂ : Fin n → ℝ → ℝ} {s r : ℝ}
    (h : ∀ j, EqOn (a₁ j) (a₂ j) (uIcc r s)) :
    lagrangeKernel n a₁ s r = lagrangeKernel n a₂ s r := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [lagrangeKernel_succ]
    have hext : TauCeti.extendIcc (r ⊓ s) (r ⊔ s) inf_le_sup (lagrangeCompanion m a₁) =
        TauCeti.extendIcc (r ⊓ s) (r ⊔ s) inf_le_sup (lagrangeCompanion m a₂) := by
      ext t i j
      simp [TauCeti.extendIcc_apply, lagrangeCompanion_apply,
        h j (Set.projIcc (r ⊓ s) (r ⊔ s) inf_le_sup t).2]
    rw [hext]

/-! ### Regularity, Initial Conditions, and Uniqueness of the Lagrange Kernel -/

private lemma clampedPropagator_contDiff_and_iteratedDeriv {m : ℕ} {aext : Fin (m + 1) → ℝ → ℝ}
    (haext : ∀ j, Continuous (aext j)) (r : ℝ) :
    ContDiff ℝ (m + 1)
      (fun τ ↦ TauCeti.linearPropagator (lagrangeCompanion m aext) τ r 0 (Fin.last m)) ∧
    (∀ (j : ℕ) (hj : j < m + 1) (s : ℝ),
      iteratedDeriv j
        (fun τ ↦ TauCeti.linearPropagator (lagrangeCompanion m aext) τ r 0 (Fin.last m)) s =
        TauCeti.linearPropagator (lagrangeCompanion m aext) s r ⟨j, hj⟩ (Fin.last m)) ∧
    (∀ s : ℝ,
      iteratedDeriv (m + 1)
        (fun τ ↦ TauCeti.linearPropagator (lagrangeCompanion m aext) τ r 0 (Fin.last m)) s =
        ∑ j : Fin (m + 1), -aext j s *
          TauCeti.linearPropagator (lagrangeCompanion m aext) s r j (Fin.last m)) := by
  have hM : Continuous (lagrangeCompanion m aext) :=
    continuousOn_univ.1 (continuousOn_lagrangeCompanion fun j ↦ (haext j).continuousOn)
  let v : Fin (m + 1) → ℝ → ℝ := fun i τ ↦
    TauCeti.linearPropagator (lagrangeCompanion m aext) τ r i (Fin.last m)
  have hv_cont (i : Fin (m + 1)) : Continuous (v i) :=
    (matrixEntryCLM i (Fin.last m)).continuous.comp
      ((TauCeti.continuous_linearPropagator hM).comp (continuous_id.prodMk continuous_const))
  refine contDiff_and_iteratedDeriv_of_chain
    (v := v) (g := fun s ↦ ∑ j : Fin (m + 1), -aext j s * v j s)
    (continuous_sum_univ fun j ↦ (haext j).neg.mul (hv_cont j))
    (fun {i} hi s ↦ ?_) (fun s ↦ ?_)
  · have hd := hasDerivAt_matrix_entry (TauCeti.hasDerivAt_linearPropagator_left hM s r) i
      (Fin.last m)
    rwa [lagrangeCompanion_mul_apply_of_lt aext s _ hi] at hd
  · have hd := hasDerivAt_matrix_entry (TauCeti.hasDerivAt_linearPropagator_left hM s r)
      (Fin.last m) (Fin.last m)
    rwa [lagrangeCompanion_mul_apply_last aext s] at hd

/-- **Joint continuity of the Lagrange kernel** on `I ×ˢ I` for any nontrivial order-connected
interval `I` on which the coefficients `a` are continuous. -/
theorem continuousOn_lagrangeKernel {n : ℕ} {a : Fin n → ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hne : I.Nontrivial) (ha : ∀ j, ContinuousOn (a j) I) :
    ContinuousOn (fun p : ℝ × ℝ ↦ lagrangeKernel n a p.1 p.2) (I ×ˢ I) := by
  cases n with
  | zero => exact continuousOn_const
  | succ m =>
    intro ⟨s₀, r₀⟩ ⟨hs₀, hr₀⟩
    obtain ⟨c₁, hc₁, d₁, hd₁, _, _, hs₀_mem, hnhds_s⟩ :=
      exists_Icc_mem_nhdsWithin_of_nontrivial hne hr₀ hs₀
    obtain ⟨c₂, hc₂, d₂, hd₂, _, _, hr₀_mem, hnhds_r⟩ :=
      exists_Icc_mem_nhdsWithin_of_nontrivial hne hs₀ hr₀
    let c := min c₁ c₂
    let d := max d₁ d₂
    have hcI : c ∈ I := min_mem_of_mem hc₁ hc₂
    have hdI : d ∈ I := max_mem_of_mem hd₁ hd₂
    have hcd : c ≤ d :=
      (min_le_left _ _).trans ((hs₀_mem.1.trans hs₀_mem.2).trans (le_max_left _ _))
    have hsub1 : Icc c₁ d₁ ⊆ Icc c d := Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
    have hsub2 : Icc c₂ d₂ ⊆ Icc c d := Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)
    have hMext := TauCeti.continuous_extendIcc_of_continuousOn hcd
      (continuousOn_lagrangeCompanion fun j ↦ (ha j).mono (hI.out hcI hdI))
    have hglob : Continuous (fun p : ℝ × ℝ ↦
        (TauCeti.linearPropagator (TauCeti.extendIcc c d hcd (lagrangeCompanion m a)) p.1 p.2)
          0 (Fin.last m)) :=
      (matrixEntryCLM 0 (Fin.last m)).continuous.comp (TauCeti.continuous_linearPropagator hMext)
    have hprod_nhds : Icc c d ×ˢ Icc c d ∈ 𝓝[I ×ˢ I] (s₀, r₀) := by
      rw [nhdsWithin_prod_eq]
      exact prod_mem_prod (Filter.mem_of_superset hnhds_s hsub1)
        (Filter.mem_of_superset hnhds_r hsub2)
    exact hglob.continuousWithinAt.congr_of_eventuallyEq
      (Filter.mem_of_superset hprod_nhds fun p hp ↦
        lagrangeKernel_eq_linearPropagator_extendIcc hI ha hcI hdI hcd hp.2 hp.1)
      (lagrangeKernel_eq_linearPropagator_extendIcc hI ha hcI hdI hcd
        (hsub2 hr₀_mem) (hsub1 hs₀_mem))

private lemma lagrangeKernel_clamped_eqOn {m : ℕ} {a : Fin (m + 1) → ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (ha : ∀ j, ContinuousOn (a j) I) {c d : ℝ}
    (hcI : c ∈ I) (hdI : d ∈ I) (hcd : c ≤ d) {r : ℝ} (hr : r ∈ Icc c d) :
    EqOn (fun u ↦ lagrangeKernel (m + 1) a u r)
      (fun u ↦ (TauCeti.linearPropagator
        (lagrangeCompanion m (fun k ↦ TauCeti.extendIcc c d hcd (a k))) u r) 0 (Fin.last m))
      (Icc c d) := fun u hu ↦ by
  dsimp only
  rw [lagrangeKernel_eq_linearPropagator_extendIcc hI ha hcI hdI hcd hr hu,
    extendIcc_lagrangeCompanion]

/-- **`C^n` regularity of the Lagrange kernel** in its target variable `s ∈ I`. -/
theorem contDiffOn_lagrangeKernel {n : ℕ} {a : Fin n → ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hne : I.Nontrivial) (ha : ∀ j, ContinuousOn (a j) I)
    {r : ℝ} (hr : r ∈ I) :
    ContDiffOn ℝ n (fun s ↦ lagrangeKernel n a s r) I := by
  cases n with
  | zero => exact contDiffOn_const
  | succ m =>
    intro s₀ hs₀
    obtain ⟨c, hcI, d, hdI, hcd, hr_mem, hs_mem, hnhds⟩ :=
      exists_Icc_mem_nhdsWithin_of_nontrivial hne hr hs₀
    have heq := lagrangeKernel_clamped_eqOn hI ha hcI hdI hcd.le hr_mem
    exact (clampedPropagator_contDiff_and_iteratedDeriv
      (continuous_extendIcc_family hI ha hcI hdI hcd.le) r).1.contDiffWithinAt
      |>.congr_of_eventuallyEq (Filter.mem_of_superset hnhds heq) (heq hs_mem)

private lemma iteratedDerivWithin_lagrangeKernel_eq_clamped {m : ℕ} {a : Fin (m + 1) → ℝ → ℝ}
    {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nontrivial) (ha : ∀ j, ContinuousOn (a j) I)
    {c d : ℝ} (hcI : c ∈ I) (hdI : d ∈ I) (hcd : c < d) {r s : ℝ}
    (hr : r ∈ Icc c d) (hs : s ∈ Icc c d) {j : ℕ} (hj : j ≤ m + 1) :
    iteratedDerivWithin j (fun u ↦ lagrangeKernel (m + 1) a u r) I s =
      iteratedDeriv j
        (fun u ↦ (TauCeti.linearPropagator
          (lagrangeCompanion m (fun k ↦ TauCeti.extendIcc c d hcd.le (a k))) u r)
            0 (Fin.last m)) s := by
  have hsub : Icc c d ⊆ I := hI.out hcI hdI
  rw [← iteratedDerivWithin_mono hsub (uniqueDiffOn_of_ordConnected hI hne) (uniqueDiffOn_Icc hcd)
    (contDiffOn_lagrangeKernel hI hne ha (hsub hr)) hj hs,
    iteratedDerivWithin_congr (lagrangeKernel_clamped_eqOn hI ha hcI hdI hcd.le hr) hs]
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hcd)
    ((clampedPropagator_contDiff_and_iteratedDeriv
      (continuous_extendIcc_family hI ha hcI hdI hcd.le) r).1.contDiffAt.of_le
      (by exact_mod_cast hj)) hs

/-- **Differential equation for the Lagrange kernel (`\eqref{eq:K_eqn}`):** for `1 ≤ n` and every
`r, s ∈ I`, `u ↦ lagrangeKernel n a u r` is annihilated by `monicLinearOp n a I` at `s`. -/
theorem monicLinearOp_lagrangeKernel {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hne : I.Nontrivial) (ha : ∀ j, ContinuousOn (a j) I)
    {r s : ℝ} (hr : r ∈ I) (hs : s ∈ I) :
    monicLinearOp n a I (fun u ↦ lagrangeKernel n a u r) s = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨c, hcI, d, hdI, hcd, hr_mem, hs_mem, _⟩ :=
    exists_Icc_mem_nhdsWithin_of_nontrivial hne hr hs
  obtain ⟨_, hiter_lt, hiter_top⟩ := clampedPropagator_contDiff_and_iteratedDeriv
    (continuous_extendIcc_family hI ha hcI hdI hcd.le) r
  simp only [monicLinearOp_apply,
    iteratedDerivWithin_lagrangeKernel_eq_clamped hI hne ha hcI hdI hcd hr_mem hs_mem le_rfl,
    hiter_top s]
  have hsum : (∑ j : Fin (m + 1),
      a j s * iteratedDerivWithin (j : ℕ) (fun u ↦ lagrangeKernel (m + 1) a u r) I s) =
      ∑ j : Fin (m + 1), a j s *
        (TauCeti.linearPropagator
          (lagrangeCompanion m (fun k ↦ TauCeti.extendIcc c d hcd.le (a k))) s r)
            j (Fin.last m) := Finset.sum_congr rfl fun j _ ↦ by
    rw [iteratedDerivWithin_lagrangeKernel_eq_clamped hI hne ha hcI hdI hcd hr_mem hs_mem
      j.isLt.le, hiter_lt j j.isLt s]
  rw [hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [TauCeti.extendIcc_of_mem hcd.le (a j) hs_mem]; ring

private lemma iteratedDerivWithin_lagrangeKernel_self_aux {m : ℕ} {a : Fin (m + 1) → ℝ → ℝ}
    {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nontrivial) (ha : ∀ j, ContinuousOn (a j) I)
    {r : ℝ} (hr : r ∈ I) {j : ℕ} (hj : j < m + 1) :
    iteratedDerivWithin j (fun u ↦ lagrangeKernel (m + 1) a u r) I r =
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ⟨j, hj⟩ (Fin.last m) := by
  obtain ⟨c, hcI, d, hdI, hcd, hr_mem, _, _⟩ := exists_Icc_mem_nhdsWithin_of_nontrivial hne hr hr
  have haext := continuous_extendIcc_family hI ha hcI hdI hcd.le
  have hM : Continuous (lagrangeCompanion m (fun k ↦ TauCeti.extendIcc c d hcd.le (a k))) :=
    continuousOn_univ.1 (continuousOn_lagrangeCompanion fun k ↦ (haext k).continuousOn)
  rw [iteratedDerivWithin_lagrangeKernel_eq_clamped hI hne ha hcI hdI hcd hr_mem hr_mem hj.le,
    (clampedPropagator_contDiff_and_iteratedDeriv haext r).2.1 j hj r,
    congrFun (congrFun (TauCeti.linearPropagator_self hM r) ⟨j, hj⟩) (Fin.last m)]

/-- **Lower initial conditions for the Lagrange kernel (`\eqref{eq:K_initial}`):** for `j < n - 1`
and `r ∈ I`, the `j`-th derivative of `u ↦ lagrangeKernel n a u r` within `I` at `r` vanishes. -/
theorem iteratedDerivWithin_lagrangeKernel_self_of_lt {n : ℕ} {a : Fin n → ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hne : I.Nontrivial) (ha : ∀ j, ContinuousOn (a j) I)
    {r : ℝ} (hr : r ∈ I) {j : ℕ} (hj : j < n - 1) :
    iteratedDerivWithin j (fun u ↦ lagrangeKernel n a u r) I r = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [iteratedDerivWithin_lagrangeKernel_self_aux hI hne ha hr (by omega)]
    simp [show (⟨j, by omega⟩ : Fin (m + 1)) ≠ Fin.last m from fun h ↦
      (show j < m by omega).ne (congrArg Fin.val h)]

/-- **Top initial condition for the Lagrange kernel (`\eqref{eq:K_initial}`):** for `1 ≤ n` and
`r ∈ I`, the `(n - 1)`-st derivative of `u ↦ lagrangeKernel n a u r` within `I` at `r` is `1`. -/
theorem iteratedDerivWithin_lagrangeKernel_self {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ → ℝ}
    {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nontrivial) (ha : ∀ j, ContinuousOn (a j) I)
    {r : ℝ} (hr : r ∈ I) :
    iteratedDerivWithin (n - 1) (fun u ↦ lagrangeKernel n a u r) I r = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, iteratedDerivWithin_lagrangeKernel_self_aux hI hne ha hr
    (Nat.lt_succ_self m)]
  exact Matrix.one_apply_eq (Fin.last m)

/-- **Uniqueness for `n`-th order linear initial value problems on `I`:** two `C^n(I)` functions
with identical `monicLinearOp n a I` values on `I` and identical derivatives of orders `< n` at
`r ∈ I` agree everywhere on `I`. -/
theorem eq_on_of_monicLinearOp_eq {n : ℕ} {a : Fin n → ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hne : I.Nontrivial) (ha : ∀ j, ContinuousOn (a j) I)
    {y₁ y₂ : ℝ → ℝ} (hy₁ : ContDiffOn ℝ n y₁ I) (hy₂ : ContDiffOn ℝ n y₂ I)
    (hode : ∀ s ∈ I, monicLinearOp n a I y₁ s = monicLinearOp n a I y₂ s)
    {r : ℝ} (hr : r ∈ I)
    (hinit : ∀ j < n, iteratedDerivWithin j y₁ I r = iteratedDerivWithin j y₂ I r) :
    ∀ s ∈ I, y₁ s = y₂ s := by
  cases n with
  | zero => intro s hs; simpa [monicLinearOp_apply] using hode s hs
  | succ m =>
    intro s hs
    let z := y₁ - y₂
    have hz : ContDiffOn ℝ (m + 1) z I := hy₁.sub hy₂
    have hud := uniqueDiffOn_of_ordConnected hI hne
    obtain ⟨c, hcI, d, hdI, hcd, hr_mem, hs_mem, _⟩ :=
      exists_Icc_mem_nhdsWithin_of_nontrivial hne hr hs
    have hsub : Icc c d ⊆ I := hI.out hcI hdI
    let W : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      fun t ↦ Matrix.of fun i _ ↦ iteratedDerivWithin (i : ℕ) z I t
    have hW_deriv : ∀ t ∈ Icc c d,
        HasDerivWithinAt W (lagrangeCompanion m a t * W t) (Icc c d) t := by
      intro t ht
      refine hasDerivWithinAt_matrix_of_entries fun i k ↦ ?_
      have hi_diff : HasDerivWithinAt (fun τ ↦ W τ i k)
          (iteratedDerivWithin ((i : ℕ) + 1) z I t) (Icc c d) t := by
        dsimp only [W, Matrix.of_apply]
        rw [iteratedDerivWithin_succ]
        exact (hz.differentiableOn_iteratedDerivWithin (by exact_mod_cast i.isLt) hud t (hsub ht))
          |>.hasDerivWithinAt.mono hsub
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hilt | hieq
      · rw [lagrangeCompanion_mul_apply_of_lt a t (W t) hilt k]; exact hi_diff
      · have hilast : i = Fin.last m := Fin.ext hieq
        subst hilast
        rw [lagrangeCompanion_mul_apply_last a t (W t) k]
        have hode_t : monicLinearOp (m + 1) a I z t = 0 := by
          rw [monicLinearOp_sub hI hne hy₁ hy₂ (hsub ht), hode t (hsub ht), sub_self]
        simp only [monicLinearOp_apply] at hode_t
        refine hi_diff.congr_deriv ?_
        dsimp only [W, Matrix.of_apply]
        rw [hieq]
        have hneg_sum : (∑ j : Fin (m + 1), -a j t * iteratedDerivWithin (j : ℕ) z I t) =
            -∑ j : Fin (m + 1), a j t * iteratedDerivWithin (j : ℕ) z I t := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ neg_mul _ _
        linarith
    have hWr : W r = 0 := by
      ext i k
      simp only [W, Matrix.of_apply, Matrix.zero_apply]
      rw [iteratedDerivWithin_sub hr hud ((hy₁ r hr).of_le (by exact_mod_cast i.isLt.le))
        ((hy₂ r hr).of_le (by exact_mod_cast i.isLt.le)), hinit i i.isLt, sub_self]
    have hWs := matrix_eq_linearPropagator_mul_on_Icc hcd.le
      (continuousOn_lagrangeCompanion fun j ↦ (ha j).mono hsub) hW_deriv hr_mem hs_mem
    rw [hWr, mul_zero] at hWs
    have h0 : W s 0 0 = 0 := by rw [hWs]; rfl
    simp only [W, Matrix.of_apply, Fin.val_zero, iteratedDerivWithin_zero, z, Pi.sub_apply] at h0
    exact sub_eq_zero.1 h0

/-- **Uniqueness characterization of the Lagrange kernel** among `C^n(I)` homogeneous solutions
satisfying the canonical initial conditions at `r ∈ I`. -/
theorem eq_lagrangeKernel_of_monicLinearOp_eq_zero {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ → ℝ}
    {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nontrivial) (ha : ∀ j, ContinuousOn (a j) I)
    {r : ℝ} (hr : r ∈ I) {y : ℝ → ℝ} (hy : ContDiffOn ℝ n y I)
    (hode : ∀ s ∈ I, monicLinearOp n a I y s = 0)
    (hinit_lt : ∀ j < n - 1, iteratedDerivWithin j y I r = 0)
    (hinit_top : iteratedDerivWithin (n - 1) y I r = 1) :
    ∀ s ∈ I, y s = lagrangeKernel n a s r := by
  refine eq_on_of_monicLinearOp_eq hI hne ha hy (contDiffOn_lagrangeKernel hI hne ha hr)
    (fun s hs ↦ (hode s hs).trans (monicLinearOp_lagrangeKernel hn hI hne ha hr hs).symm) hr ?_
  intro j hj
  rcases lt_or_eq_of_le (show j ≤ n - 1 by omega) with hj_lt | rfl
  · rw [hinit_lt j hj_lt, iteratedDerivWithin_lagrangeKernel_self_of_lt hI hne ha hr hj_lt]
  · rw [hinit_top, iteratedDerivWithin_lagrangeKernel_self hn hI hne ha hr]

/-! ### Variation-of-Parameters Solution of the Inhomogeneous Cauchy Problem -/

private lemma clampedDuhamel_contDiff_and_iteratedDeriv {m : ℕ}
    {aext : Fin (m + 1) → ℝ → ℝ} {fext : ℝ → ℝ}
    (haext : ∀ j, Continuous (aext j)) (hfext : Continuous fext) (r : ℝ) :
    let Mext := lagrangeCompanion m aext
    let Y : Fin (m + 1) → ℝ → ℝ := fun i s ↦
      ∫ t in r..s, (TauCeti.linearPropagator Mext s t) i (Fin.last m) * fext t
    ContDiff ℝ (m + 1) (Y 0) ∧
    (∀ (j : ℕ) (hj : j < m + 1) (s : ℝ), iteratedDeriv j (Y 0) s = Y ⟨j, hj⟩ s) ∧
    (∀ s : ℝ, iteratedDeriv (m + 1) (Y 0) s = fext s - ∑ j : Fin (m + 1), aext j s * Y j s) := by
  intro Mext Y
  have hMext : Continuous Mext :=
    continuousOn_univ.1 (continuousOn_lagrangeCompanion fun j ↦ (haext j).continuousOn)
  let Γ := TauCeti.dysonSeriesLeft Mext
  let Ψ := TauCeti.dysonSeries (-Mext)
  have hΓ_cont (i k : Fin (m + 1)) : Continuous (fun s ↦ Γ s i k) :=
    (matrixEntryCLM i k).continuous.comp (TauCeti.continuous_dysonSeriesLeft hMext)
  have hΨ_cont (k : Fin (m + 1)) : Continuous (fun t ↦ Ψ t k (Fin.last m) * fext t) :=
    ((matrixEntryCLM k (Fin.last m)).continuous.comp (TauCeti.continuous_dysonSeries hMext.neg)).mul
      hfext
  have hY_factor (i : Fin (m + 1)) (s : ℝ) :
      Y i s = ∑ k : Fin (m + 1), Γ s i k * ∫ t in r..s, Ψ t k (Fin.last m) * fext t := by
    have hfun : (fun t ↦ (TauCeti.linearPropagator Mext s t) i (Fin.last m) * fext t) =
        fun t ↦ ∑ k : Fin (m + 1), Γ s i k * (Ψ t k (Fin.last m) * fext t) := by
      ext t
      simp only [TauCeti.linearPropagator_def, Matrix.mul_apply, Finset.sum_mul, mul_assoc, Γ, Ψ]
    simp only [Y, hfun]
    have hint_sum : ∀ u : Finset (Fin (m + 1)),
        (∫ t in r..s, ∑ k ∈ u, Γ s i k * (Ψ t k (Fin.last m) * fext t)) =
          ∑ k ∈ u, Γ s i k * ∫ t in r..s, Ψ t k (Fin.last m) * fext t := fun u ↦ by
      induction u using Finset.induction_on with
      | empty => simp
      | insert a u' ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hi1 : IntervalIntegrable (fun t ↦ Γ s i a * (Ψ t a (Fin.last m) * fext t))
            MeasureTheory.volume r s :=
          ((hΨ_cont a).const_mul (Γ s i a)).intervalIntegrable r s
        have hc2 := continuous_finset_sum_aux u' fun b _ ↦ (hΨ_cont b).const_mul (Γ s i b)
        have hi2 : IntervalIntegrable (fun t ↦ ∑ b ∈ u', Γ s i b * (Ψ t b (Fin.last m) * fext t))
            MeasureTheory.volume r s := hc2.intervalIntegrable r s
        rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, ih]
    exact hint_sum Finset.univ
  have hY_cont (i : Fin (m + 1)) : Continuous (Y i) := by
    rw [funext (hY_factor i)]
    exact continuous_sum_univ fun k ↦ (hΓ_cont i k).mul
      (intervalIntegral.continuous_primitive
        (fun a b ↦ (hΨ_cont k).intervalIntegrable a b) r)
  have hY_deriv (i : Fin (m + 1)) (s : ℝ) :
      HasDerivAt (Y i)
        ((∑ l : Fin (m + 1), Mext s i l * Y l s) +
          (1 : Matrix _ _ ℝ) i (Fin.last m) * fext s) s := by
    rw [funext (hY_factor i)]
    have hd := hasDerivAt_sum_univ fun k ↦
      (hasDerivAt_matrix_entry (TauCeti.hasDerivAt_dysonSeriesLeft hMext s) i k).mul
        (((hΨ_cont k).integral_hasStrictDerivAt r s).hasDerivAt)
    refine hd.congr_deriv ?_
    rw [Finset.sum_add_distrib]
    congr 1
    · simp_rw [Matrix.mul_apply, Finset.sum_mul, hY_factor, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    · have h1 : (∑ k : Fin (m + 1), Γ s i k * (Ψ s k (Fin.last m) * fext s)) =
          ((Γ s * Ψ s) i (Fin.last m)) * fext s := by
        rw [Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h1, ← TauCeti.linearPropagator_def, TauCeti.linearPropagator_self hMext s]
  refine contDiff_and_iteratedDeriv_of_chain (v := Y)
    (g := fun s ↦ fext s - ∑ j : Fin (m + 1), aext j s * Y j s)
    (hfext.sub (continuous_sum_univ fun j ↦ (haext j).mul (hY_cont j)))
    (fun {i} hi s ↦ ?_) (fun s ↦ ?_)
  · refine (hY_deriv i s).congr_deriv ?_
    have hsum : (∑ l : Fin (m + 1), Mext s i l * Y l s) =
        Y ⟨(i : ℕ) + 1, Nat.add_lt_add_right hi 1⟩ s := by
      rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, Nat.add_lt_add_right hi 1⟩]
      · simp [Mext, lagrangeCompanion_apply]
      · intro l _ hl
        simp [Mext, lagrangeCompanion_apply,
          show (i : ℕ) + 1 ≠ (l : ℕ) from fun h ↦ hl (Fin.ext h.symm), hi.ne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hone : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i (Fin.last m) = 0 := by
      simp [show i ≠ Fin.last m from fun h ↦ hi.ne (congrArg Fin.val h)]
    rw [hsum, hone, zero_mul, add_zero]
  · refine (hY_deriv (Fin.last m) s).congr_deriv ?_
    have hsum : (∑ l : Fin (m + 1), Mext s (Fin.last m) l * Y l s) =
        -∑ j : Fin (m + 1), aext j s * Y j s := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp [Mext, Fin.last, lagrangeCompanion_apply, j.isLt.ne']
    have hone : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Fin.last m) (Fin.last m) = 1 := by simp
    rw [hsum, hone, one_mul, sub_eq_add_neg, add_comm]

private lemma duhamel_clamped_eqOn {m : ℕ} {a : Fin (m + 1) → ℝ → ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (hI : I.OrdConnected) (ha : ∀ j, ContinuousOn (a j) I)
    {c d : ℝ} (hcI : c ∈ I) (hdI : d ∈ I) (hcd : c ≤ d) {r : ℝ} (hr : r ∈ Icc c d) :
    EqOn (fun u ↦ ∫ t in r..u, lagrangeKernel (m + 1) a u t * f t)
      (fun u ↦ ∫ t in r..u,
        (TauCeti.linearPropagator
          (lagrangeCompanion m (fun k ↦ TauCeti.extendIcc c d hcd (a k))) u t)
            0 (Fin.last m) * TauCeti.extendIcc c d hcd f t)
      (Icc c d) := fun u hu ↦
  intervalIntegral.integral_congr fun t ht ↦ by
    have ht_cd : t ∈ Icc c d := ordConnected_Icc.uIcc_subset hr hu ht
    rw [lagrangeKernel_eq_linearPropagator_extendIcc hI ha hcI hdI hcd ht_cd hu,
      extendIcc_lagrangeCompanion, TauCeti.extendIcc_of_mem hcd f ht_cd]

/-- **`C^n` regularity of the Lagrange variation-of-parameters integral
(`\label{thm:LK-solves}`):** for `1 ≤ n`, continuous coefficients `a` and forcing `f` on `I`, and
`r ∈ I`, the integral `s ↦ ∫ t in r..s, lagrangeKernel n a s t * f t` belongs to `C^n(I)`. -/
theorem contDiffOn_integral_lagrangeKernel_mul {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ → ℝ}
    {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nontrivial)
    (ha : ∀ j, ContinuousOn (a j) I) (hf : ContinuousOn f I) {r : ℝ} (hr : r ∈ I) :
    ContDiffOn ℝ n (fun s ↦ ∫ t in r..s, lagrangeKernel n a s t * f t) I := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro s₀ hs₀
  obtain ⟨c, hcI, d, hdI, hcd, hr_mem, hs_mem, hnhds⟩ :=
    exists_Icc_mem_nhdsWithin_of_nontrivial hne hr hs₀
  have heq := duhamel_clamped_eqOn hI ha hcI hdI hcd.le hr_mem (f := f)
  exact (clampedDuhamel_contDiff_and_iteratedDeriv
    (continuous_extendIcc_family hI ha hcI hdI hcd.le)
    (TauCeti.continuous_extendIcc_of_continuousOn hcd.le (hf.mono (hI.out hcI hdI)))
    r).1.contDiffWithinAt.congr_of_eventuallyEq (Filter.mem_of_superset hnhds heq) (heq hs_mem)

private lemma iteratedDerivWithin_duhamel_eq_clamped {m : ℕ} {a : Fin (m + 1) → ℝ → ℝ}
    {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nontrivial)
    (ha : ∀ j, ContinuousOn (a j) I) (hf : ContinuousOn f I)
    {c d : ℝ} (hcI : c ∈ I) (hdI : d ∈ I) (hcd : c < d) {r s : ℝ}
    (hr : r ∈ Icc c d) (hs : s ∈ Icc c d) {j : ℕ} (hj : j ≤ m + 1) :
    iteratedDerivWithin j (fun u ↦ ∫ t in r..u, lagrangeKernel (m + 1) a u t * f t) I s =
      iteratedDeriv j
        (fun u ↦ ∫ t in r..u,
          (TauCeti.linearPropagator
            (lagrangeCompanion m (fun k ↦ TauCeti.extendIcc c d hcd.le (a k))) u t)
              0 (Fin.last m) * TauCeti.extendIcc c d hcd.le f t) s := by
  have hsub : Icc c d ⊆ I := hI.out hcI hdI
  rw [← iteratedDerivWithin_mono hsub (uniqueDiffOn_of_ordConnected hI hne) (uniqueDiffOn_Icc hcd)
    (contDiffOn_integral_lagrangeKernel_mul (Nat.le_add_left 1 m) hI hne ha hf (hsub hr)) hj hs,
    iteratedDerivWithin_congr (duhamel_clamped_eqOn hI ha hcI hdI hcd.le hr) hs]
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hcd)
    ((clampedDuhamel_contDiff_and_iteratedDeriv
      (continuous_extendIcc_family hI ha hcI hdI hcd.le)
      (TauCeti.continuous_extendIcc_of_continuousOn hcd.le (hf.mono hsub)) r).1.contDiffAt.of_le
      (by exact_mod_cast hj)) hs

/-- **Derivative formula under the integral sign for the Lagrange kernel
(`\label{thm:LK-solves}`):** for `j < n` and `s ∈ I`, the `j`-th derivative of
`s ↦ ∫ t in r..s, lagrangeKernel n a s t * f t` equals
`∫ t in r..s, (∂_s^j lagrangeKernel n a)(s; t) * f t`. -/
theorem iteratedDerivWithin_integral_lagrangeKernel_mul {n : ℕ} {a : Fin n → ℝ → ℝ}
    {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nontrivial)
    (ha : ∀ j, ContinuousOn (a j) I) (hf : ContinuousOn f I) {r : ℝ} (hr : r ∈ I)
    {j : ℕ} (hj : j < n) {s : ℝ} (hs : s ∈ I) :
    iteratedDerivWithin j (fun u ↦ ∫ t in r..u, lagrangeKernel n a u t * f t) I s =
      ∫ t in r..s, iteratedDerivWithin j (fun u ↦ lagrangeKernel n a u t) I s * f t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  obtain ⟨c, hcI, d, hdI, hcd, hr_mem, hs_mem, _⟩ :=
    exists_Icc_mem_nhdsWithin_of_nontrivial hne hr hs
  have haext := continuous_extendIcc_family hI ha hcI hdI hcd.le
  have hfext := TauCeti.continuous_extendIcc_of_continuousOn hcd.le (hf.mono (hI.out hcI hdI))
  rw [iteratedDerivWithin_duhamel_eq_clamped hI hne ha hf hcI hdI hcd hr_mem hs_mem hj.le,
    (clampedDuhamel_contDiff_and_iteratedDeriv haext hfext r).2.1 j hj s]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have ht_cd : t ∈ Icc c d := ordConnected_Icc.uIcc_subset hr_mem hs_mem ht
  rw [iteratedDerivWithin_lagrangeKernel_eq_clamped hI hne ha hcI hdI hcd ht_cd hs_mem hj.le,
    (clampedPropagator_contDiff_and_iteratedDeriv haext t).2.1 j hj s,
    TauCeti.extendIcc_of_mem hcd.le f ht_cd]

/-- **Zero initial data of the Lagrange variation-of-parameters integral
(`\label{thm:LK-solves}`):** all derivatives of orders `< n` vanish at the basepoint `r ∈ I`. -/
theorem iteratedDerivWithin_integral_lagrangeKernel_mul_self {n : ℕ} {a : Fin n → ℝ → ℝ}
    {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nontrivial)
    (ha : ∀ j, ContinuousOn (a j) I) (hf : ContinuousOn f I) {r : ℝ} (hr : r ∈ I)
    {j : ℕ} (hj : j < n) :
    iteratedDerivWithin j (fun s ↦ ∫ t in r..s, lagrangeKernel n a s t * f t) I r = 0 := by
  rw [iteratedDerivWithin_integral_lagrangeKernel_mul hI hne ha hf hr hj hr,
    intervalIntegral.integral_same]

/-- **Inhomogeneous differential equation for the Lagrange integral (`\label{thm:LK-solves}`):**
for `1 ≤ n`, `monicLinearOp n a I (fun s ↦ ∫ t in r..s, lagrangeKernel n a s t * f t) s = f s`
holds at every `s ∈ I`. -/
theorem monicLinearOp_integral_lagrangeKernel_mul {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ → ℝ}
    {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nontrivial)
    (ha : ∀ j, ContinuousOn (a j) I) (hf : ContinuousOn f I) {r s : ℝ} (hr : r ∈ I) (hs : s ∈ I) :
    monicLinearOp n a I (fun u ↦ ∫ t in r..u, lagrangeKernel n a u t * f t) s = f s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨c, hcI, d, hdI, hcd, hr_mem, hs_mem, _⟩ :=
    exists_Icc_mem_nhdsWithin_of_nontrivial hne hr hs
  have haext := continuous_extendIcc_family hI ha hcI hdI hcd.le
  have hfext := TauCeti.continuous_extendIcc_of_continuousOn hcd.le (hf.mono (hI.out hcI hdI))
  obtain ⟨_, hiter, htop⟩ := clampedDuhamel_contDiff_and_iteratedDeriv haext hfext r
  simp only [monicLinearOp_apply,
    iteratedDerivWithin_duhamel_eq_clamped hI hne ha hf hcI hdI hcd hr_mem hs_mem le_rfl,
    htop s, TauCeti.extendIcc_of_mem hcd.le f hs_mem]
  have hsum : (∑ j : Fin (m + 1),
      a j s * iteratedDerivWithin (j : ℕ)
        (fun u ↦ ∫ t in r..u, lagrangeKernel (m + 1) a u t * f t) I s) =
      ∑ j : Fin (m + 1), TauCeti.extendIcc c d hcd.le (a j) s *
        (∫ t in r..s, (TauCeti.linearPropagator (lagrangeCompanion m
          (fun k ↦ TauCeti.extendIcc c d hcd.le (a k))) s t) j (Fin.last m) *
            TauCeti.extendIcc c d hcd.le f t) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [iteratedDerivWithin_duhamel_eq_clamped hI hne ha hf hcI hdI hcd hr_mem hs_mem j.isLt.le,
        hiter j j.isLt s, TauCeti.extendIcc_of_mem hcd.le (a j) hs_mem]
  rw [hsum]; ring

/-- **Uniqueness of the inhomogeneous Cauchy solution (`\label{thm:LK-solves}`):** for `1 ≤ n`,
any `z ∈ C^n(I)` solving `monicLinearOp n a I z = f` on `I` with vanishing derivatives of orders
`< n` at `r ∈ I` is given by `z s = ∫ t in r..s, lagrangeKernel n a s t * f t` for all `s ∈ I`. -/
theorem eq_integral_lagrangeKernel_mul_of_monicLinearOp_eq {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℝ → ℝ} {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nontrivial)
    (ha : ∀ j, ContinuousOn (a j) I) (hf : ContinuousOn f I) {r : ℝ} (hr : r ∈ I)
    {z : ℝ → ℝ} (hz : ContDiffOn ℝ n z I)
    (hode : ∀ s ∈ I, monicLinearOp n a I z s = f s)
    (hinit : ∀ j < n, iteratedDerivWithin j z I r = 0) :
    ∀ s ∈ I, z s = ∫ t in r..s, lagrangeKernel n a s t * f t :=
  eq_on_of_monicLinearOp_eq hI hne ha hz
    (contDiffOn_integral_lagrangeKernel_mul hn hI hne ha hf hr)
    (fun s hs ↦ (hode s hs).trans
      (monicLinearOp_integral_lagrangeKernel_mul hn hI hne ha hf hr hs).symm)
    hr (fun j hj ↦ (hinit j hj).trans
      (iteratedDerivWithin_integral_lagrangeKernel_mul_self hI hne ha hf hr hj).symm)

/-! ### Forward Positivity and Higher-Order Comparison with Rigidity -/

/-- A two-variable kernel `K : ℝ → ℝ → ℝ` is **forward positive** on `I ⊆ ℝ` (`\label{K_is_pos}`)
if `0 ≤ K s r` whenever `r, s ∈ I` satisfy `r < s`. -/
@[expose] def IsForwardPositiveOn (K : ℝ → ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ r ∈ I, ∀ s ∈ I, r < s → 0 ≤ K s r

/-- Function-level unfolding of `IsForwardPositiveOn`. -/
theorem isForwardPositiveOn_def (K : ℝ → ℝ → ℝ) (I : Set ℝ) :
    IsForwardPositiveOn K I = ∀ r ∈ I, ∀ s ∈ I, r < s → 0 ≤ K s r := rfl

@[simp, grind =] theorem isForwardPositiveOn_iff {K : ℝ → ℝ → ℝ} {I : Set ℝ} :
    IsForwardPositiveOn K I ↔ ∀ r ∈ I, ∀ s ∈ I, r < s → 0 ≤ K s r := Iff.rfl

/-- Forward positivity is preserved under restriction to subsets. -/
theorem IsForwardPositiveOn.mono {K : ℝ → ℝ → ℝ} {I₁ I₂ : Set ℝ}
    (h : IsForwardPositiveOn K I₂) (hsub : I₁ ⊆ I₂) : IsForwardPositiveOn K I₁ :=
  fun r hr s hs hrs ↦ h r (hsub hr) s (hsub hs) hrs

/-- Local forward positivity near any basepoint `r ∈ I`: there exists a nontrivial order-connected
subinterval `I₀ ⊆ I` containing `r` on which `lagrangeKernel n a` is forward positive. -/
theorem exists_ordConnected_isForwardPositiveOn_lagrangeKernel {n : ℕ} {a : Fin n → ℝ → ℝ}
    {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nontrivial) (ha : ∀ j, ContinuousOn (a j) I)
    {r : ℝ} (hr : r ∈ I) :
    ∃ I₀ : Set ℝ, r ∈ I₀ ∧ I₀ ⊆ I ∧ I₀.Nontrivial ∧ I₀.OrdConnected ∧
      IsForwardPositiveOn (lagrangeKernel n a) I₀ := by
  cases n with
  | zero => exact ⟨I, hr, Subset.rfl, hne, hI, fun _ _ _ _ _ ↦ by simp⟩
  | succ m =>
    obtain ⟨p, hpI, hpr⟩ := hne.exists_ne r
    let c := min r p
    let d := max r p
    have hcI : c ∈ I := min_mem_of_mem hr hpI
    have hdI : d ∈ I := max_mem_of_mem hr hpI
    have hcd : c < d := by
      rcases lt_or_gt_of_ne hpr with h | h
      · simpa [c, d, min_eq_right h.le, max_eq_left h.le] using h
      · simpa [c, d, min_eq_left h.le, max_eq_right h.le] using h
    have haext := continuous_extendIcc_family hI ha hcI hdI hcd.le
    let Mext := lagrangeCompanion m (fun k ↦ TauCeti.extendIcc c d hcd.le (a k))
    have hMext : Continuous Mext :=
      continuousOn_univ.1 (continuousOn_lagrangeCompanion fun k ↦ (haext k).continuousOn)
    let F : ℝ × ℝ → ℝ := fun q ↦
      (TauCeti.linearPropagator Mext q.1 q.2) (Fin.last m) (Fin.last m)
    have hF_cont : Continuous F :=
      (matrixEntryCLM (Fin.last m) (Fin.last m)).continuous.comp
        (TauCeti.continuous_linearPropagator hMext)
    have hFrr : F (r, r) = 1 := by
      simpa [F] using
        congrFun (congrFun (TauCeti.linearPropagator_self hMext r) (Fin.last m)) (Fin.last m)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hF_cont.continuousAt (1 / 2) (by norm_num)
    let c' := max c (r - δ / 2)
    let d' := min d (r + δ / 2)
    have hr_mem : r ∈ Icc c' d' :=
      ⟨max_le (min_le_left r p) (by linarith), le_min (le_max_left r p) (by linarith)⟩
    have hcd' : c' < d' := by
      rcases lt_or_gt_of_ne hpr with h | h
      · exact (max_lt (by simpa [c, min_eq_right h.le] using h) (by linarith)).trans_le hr_mem.2
      · exact hr_mem.1.trans_lt (lt_min (by simpa [d, max_eq_right h.le] using h) (by linarith))
    have hsub_cd : Icc c' d' ⊆ Icc c d := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    refine ⟨Icc c' d', hr_mem, hsub_cd.trans (hI.out hcI hdI),
      ⟨c', left_mem_Icc.2 hcd'.le, d', right_mem_Icc.2 hcd'.le, hcd'.ne⟩, ordConnected_Icc,
      fun t ht s hs hts ↦ ?_⟩
    obtain ⟨hcd_g, hiter_lt, _⟩ := clampedPropagator_contDiff_and_iteratedDeriv haext t
    let g : ℝ → ℝ := fun u ↦ (TauCeti.linearPropagator Mext u t) 0 (Fin.last m)
    have hg_top_pos (u : ℝ) (hu : u ∈ Icc t s) : 0 ≤ iteratedDeriv m g u := by
      have hu' : u ∈ Icc c' d' := ⟨ht.1.trans hu.1, hu.2.trans hs.2⟩
      have hdist : dist (u, t) (r, r) < δ := by
        rw [Prod.dist_eq]
        refine max_lt ?_ ?_ <;> rw [Real.dist_eq, abs_lt]
        · exact ⟨by linarith [le_max_right c (r - δ / 2), hu'.1],
            by linarith [min_le_right d (r + δ / 2), hu'.2]⟩
        · exact ⟨by linarith [le_max_right c (r - δ / 2), ht.1],
            by linarith [min_le_right d (r + δ / 2), ht.2]⟩
      have hclose := hδ hdist
      rw [hFrr, Real.dist_eq] at hclose
      have hFpos : 0 ≤ F (u, t) := by linarith [(abs_lt.1 hclose).1]
      simpa [g, Mext, F] using (hiter_lt m (Nat.lt_succ_self m) u).symm ▸ hFpos
    have hind (q : ℕ) : q ≤ m → ∀ u ∈ Icc t s, 0 ≤ iteratedDeriv (m - q) g u := by
      induction q with
      | zero => intro _ u hu; simpa using hg_top_pos u hu
      | succ q ih =>
        intro hq u hu
        have hlt : m - (q + 1) < m := by omega
        let φ := iteratedDeriv (m - (q + 1)) g
        have hφ_diff : Differentiable ℝ φ := hcd_g.differentiable_iteratedDeriv (m - (q + 1))
          (by exact_mod_cast Nat.lt_succ_of_lt hlt)
        have hmono : MonotoneOn φ (Icc t s) :=
          monotoneOn_of_deriv_nonneg (convex_Icc t s) hφ_diff.continuous.continuousOn
            hφ_diff.differentiableOn fun x hx ↦ by
              rw [show deriv φ x = iteratedDeriv (m - q) g x by
                rw [show m - q = m - (q + 1) + 1 by omega, iteratedDeriv_succ]]
              rw [interior_Icc] at hx
              exact ih (by omega) x (Ioo_subset_Icc_self hx)
        have hφt : φ t = 0 := by
          have h1 := hiter_lt (m - (q + 1)) (by omega) t
          change φ t = _ at h1
          rw [h1, congrFun (congrFun (TauCeti.linearPropagator_self hMext t)
            ⟨m - (q + 1), by omega⟩) (Fin.last m)]
          simp [show (⟨m - (q + 1), by omega⟩ : Fin (m + 1)) ≠ Fin.last m from
            fun h ↦ hlt.ne (congrArg Fin.val h)]
        exact hφt ▸ hmono (left_mem_Icc.2 hts.le) hu hu.1
    have hgs := hind m le_rfl s (right_mem_Icc.2 hts.le)
    simp only [Nat.sub_self, iteratedDeriv_zero] at hgs
    rwa [lagrangeKernel_eq_linearPropagator_extendIcc hI ha hcI hdI hcd.le
      (hsub_cd ht) (hsub_cd hs), extendIcc_lagrangeCompanion]

private lemma exists_subinterval_dist_lt {a b t₀ δ : ℝ} (hab : a < b) (ht₀ : t₀ ∈ Icc a b)
    (hδ : 0 < δ) :
    ∃ c d : ℝ, a ≤ c ∧ c < d ∧ d ≤ b ∧ ∀ t ∈ Icc c d, dist t t₀ < δ := by
  refine ⟨max a (t₀ - δ / 2), min b (t₀ + δ / 2), le_max_left _ _, ?_, min_le_left _ _,
    fun t ht ↦ ?_⟩
  · by_cases hta : a < t₀
    · exact (max_lt hta (by linarith)).trans_le (le_min ht₀.2 (by linarith))
    · exact (max_le ht₀.1 (by linarith)).trans_lt
        (lt_min (lt_of_le_of_lt (le_of_not_gt hta) hab) (by linarith))
  · rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right a (t₀ - δ / 2), ht.1],
      by linarith [min_le_right b (t₀ + δ / 2), ht.2]⟩

private lemma exists_Subinterval_Ioo_of_continuousWithinAt_ne_zero {a b t₀ : ℝ} (hab : a < b)
    (ht₀ : t₀ ∈ Icc a b) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) (hne : g t₀ ≠ 0) :
    ∃ c d : ℝ, a ≤ c ∧ c < d ∧ d ≤ b ∧ ∀ t ∈ Ioo c d, g t ≠ 0 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1 (hg t₀ ht₀) (|g t₀| / 2)
    (half_pos (abs_pos.2 hne))
  obtain ⟨c, d, hac, hcd, hdb, hdist⟩ := exists_subinterval_dist_lt hab ht₀ hδ_pos
  refine ⟨c, d, hac, hcd, hdb, fun t ht hgt ↦ ?_⟩
  have hclose := hδ ⟨hac.trans ht.1.le, ht.2.le.trans hdb⟩ (hdist t (Ioo_subset_Icc_self ht))
  rw [hgt, Real.dist_eq, zero_sub, abs_neg] at hclose
  linarith [abs_pos.2 hne]

private lemma exists_mem_Ioo_of_ae_Icc {a b c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    {P : ℝ → Prop} (hP : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Icc a b)), P s) :
    ∃ t ∈ Ioo c d, P t := by
  have hsub : Ioo c d ⊆ Icc a b := Ioo_subset_Icc_self.trans (Icc_subset_Icc hac hdb)
  have hae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Ioo c d)), t ∈ Ioo c d ∧ P t :=
    (MeasureTheory.ae_restrict_mem measurableSet_Ioo).and
      (MeasureTheory.ae_restrict_of_ae_restrict_of_subset hsub hP)
  have hne_bot : (MeasureTheory.ae (MeasureTheory.volume.restrict (Ioo c d))).NeBot := by
    refine MeasureTheory.ae_neBot.2 ?_
    simp only [ne_eq, MeasureTheory.Measure.restrict_eq_zero, Real.volume_Ioo,
      ENNReal.ofReal_eq_zero, tsub_le_iff_right, zero_add, not_le]
    exact hcd
  exact hae.exists

private lemma exists_mem_Ioo_lagrangeKernel_ne_zero {m : ℕ} {a b c₁ d₁ : ℝ} (hab : a < b)
    (hac₁ : a ≤ c₁) (hc₁d₁ : c₁ < d₁) (hd₁b : d₁ ≤ b) {coeff : Fin (m + 1) → ℝ → ℝ}
    (hcoeff : ∀ j, ContinuousOn (coeff j) (Icc a b)) :
    ∃ t ∈ Ioo c₁ d₁, lagrangeKernel (m + 1) coeff b t ≠ 0 := by
  by_contra hzero
  push Not at hzero
  let M := lagrangeCompanion m coeff
  have hM : ContinuousOn M (Icc a b) := continuousOn_lagrangeCompanion hcoeff
  let Mext := TauCeti.extendIcc a b hab.le M
  have hMext : Continuous Mext := TauCeti.continuous_extendIcc_of_continuousOn hab.le hM
  let w : Fin (m + 1) → ℝ → ℝ := fun j t ↦ (TauCeti.linearPropagator Mext b t) 0 j
  have hw_last : ∀ t ∈ Ioo c₁ d₁, w (Fin.last m) t = 0 := by
    intro t ht
    have hK := lagrangeKernel_eq_linearPropagator_extendIcc ordConnected_Icc hcoeff
      (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab.le
      ⟨hac₁.trans ht.1.le, ht.2.le.trans hd₁b⟩ (right_mem_Icc.2 hab.le)
    simpa [w, Mext, M] using hK.symm.trans (hzero t ht)
  have hw_zero : ∀ (q : ℕ) (_ : q ≤ m), ∀ t ∈ Ioo c₁ d₁, w ⟨m - q, by omega⟩ t = 0 := by
    intro q
    induction q with
    | zero =>
      intro _ t ht
      have h0 : (⟨m - 0, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp [Fin.last])
      rw [h0]; exact hw_last t ht
    | succ q ih =>
      intro hq t ht
      let j₁ : Fin (m + 1) := ⟨m - q, by omega⟩
      let j₀ : Fin (m + 1) := ⟨m - (q + 1), by omega⟩
      have hq_le : q ≤ m := by omega
      have hd_zero : HasDerivAt (w j₁) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun u hu ↦
            show w j₁ u = 0 from ih hq_le u hu)
      have hd_prop : HasDerivAt (w j₁) (-((TauCeti.linearPropagator Mext b t * M t) 0 j₁)) t := by
        have hd0 := hasDerivAt_matrix_entry
          (TauCeti.hasDerivAt_linearPropagator_right hMext b t) 0 j₁
        have hMext_t : Mext t = M t :=
          TauCeti.extendIcc_of_mem hab.le M ⟨hac₁.trans ht.1.le, ht.2.le.trans hd₁b⟩
        rw [hMext_t, Matrix.neg_apply] at hd0
        exact hd0
      have hmul : (TauCeti.linearPropagator Mext b t * M t) 0 j₁ = w j₀ t := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j₀]
        · simp [M, lagrangeCompanion_apply, show (j₀ : ℕ) + 1 = (j₁ : ℕ) by dsimp [j₀, j₁]; omega,
            w]
        · intro i _ hi
          have h1 : (i : ℕ) + 1 ≠ (j₁ : ℕ) := fun h ↦
            hi (Fin.ext (by dsimp [j₀, j₁] at h ⊢; omega))
          by_cases h2 : (i : ℕ) = m
          · have hw_m : w i t = 0 := by
              have hi_eq : i = Fin.last m := Fin.ext (by simp [Fin.last, h2])
              rw [hi_eq]; exact hw_last t ht
            change w i t * _ = 0; rw [hw_m, zero_mul]
          · simp [M, lagrangeCompanion_apply, h1, h2]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmul] at hd_prop
      linarith [hd_prop.unique hd_zero]
  let t₀ := (c₁ + d₁) / 2
  have ht₀_mem : t₀ ∈ Ioo c₁ d₁ := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have hrow (j : Fin (m + 1)) : w j t₀ = 0 :=
    (Fin.ext (by dsimp; omega) : j = ⟨m - (m - (j : ℕ)), by omega⟩) ▸
      hw_zero (m - (j : ℕ)) (by omega) t₀ ht₀_mem
  have hswap := congrFun (congrFun (TauCeti.linearPropagator_mul_swap hMext b t₀) 0) 0
  rw [Matrix.mul_apply] at hswap
  have hsum0 : (∑ j : Fin (m + 1), w j t₀ * TauCeti.linearPropagator Mext t₀ b j 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hrow j, zero_mul]
  change (∑ j : Fin (m + 1), w j t₀ * _) = 1 at hswap
  linarith

private lemma nonneg_of_continuousOn_ae_pos {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b))
    (hpos : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Icc a b)), 0 < g s) :
    ∀ s ∈ Icc a b, 0 ≤ g s := by
  intro s₀ hs₀
  by_contra hlt
  push Not at hlt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1 (hg s₀ hs₀) (-g s₀ / 2) (by linarith)
  obtain ⟨c, d, hac, hcd, hdb, hdist⟩ := exists_subinterval_dist_lt hab hs₀ hδ_pos
  obtain ⟨t, ht, hgt⟩ := exists_mem_Ioo_of_ae_Icc hac hcd hdb hpos
  have hclose := hδ ⟨hac.trans ht.1.le, ht.2.le.trans hdb⟩ (hdist t (Ioo_subset_Icc_self ht))
  rw [Real.dist_eq] at hclose
  linarith [(abs_lt.1 hclose).2]

private lemma lagrangeKernel_nonneg_of_isForwardPositiveOn {n : ℕ} (hn : 1 ≤ n)
    {coeff : Fin n → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcoeff : ∀ j, ContinuousOn (coeff j) (Icc a b))
    (hpos : IsForwardPositiveOn (lagrangeKernel n coeff) (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a s) :
    0 ≤ lagrangeKernel n coeff s t := by
  have ht_ab : t ∈ Icc a b := ⟨ht.1, ht.2.trans hs.2⟩
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · exact hpos t ht_ab s hs hlt
  · have hne : (Icc a b).Nontrivial :=
      ⟨a, left_mem_Icc.2 hab.le, b, right_mem_Icc.2 hab.le, hab.ne⟩
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have h1 := iteratedDerivWithin_lagrangeKernel_self le_rfl ordConnected_Icc hne hcoeff ht_ab
      simp only [Nat.sub_self, iteratedDerivWithin_zero] at h1
      linarith
    · have h0 := iteratedDerivWithin_lagrangeKernel_self_of_lt ordConnected_Icc hne hcoeff ht_ab
        (j := 0) (by omega)
      simp only [iteratedDerivWithin_zero] at h0
      linarith

private lemma continuousOn_twoTermCoeff {n ℓ : ℕ} {κ : ℝ → ℝ} {S : Set ℝ}
    (hκ : ContinuousOn κ S) (j : Fin n) : ContinuousOn (twoTermCoeff n ℓ κ j) S := by
  unfold twoTermCoeff
  by_cases hj : (j : ℕ) = ℓ
  · simpa [hj] using hκ
  · simpa [hj] using (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) S)

private lemma comparison_sub_eq_integral {n ℓ : ℕ} {a b : ℝ} (hab : a < b) (hℓ : ℓ < n)
    {κ κBar f y yBar : ℝ → ℝ} (hκ : ContinuousOn κ (Icc a b))
    (hκBar : ContinuousOn κBar (Icc a b))
    (hy : ContDiffOn ℝ n y (Icc a b)) (hyBar : ContDiffOn ℝ n yBar (Icc a b))
    (hy_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin n y (Icc a b) s + κ s * iteratedDerivWithin ℓ y (Icc a b) s = f s)
    (hyBar_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin n yBar (Icc a b) s + κBar s * iteratedDerivWithin ℓ yBar (Icc a b) s =
        f s)
    (hinit : ∀ j < n, iteratedDerivWithin j y (Icc a b) a =
      iteratedDerivWithin j yBar (Icc a b) a) :
    ∀ s ∈ Icc a b, y s - yBar s =
      ∫ t in a..s, lagrangeKernel n (twoTermCoeff n ℓ κBar) s t *
        ((κBar t - κ t) * iteratedDerivWithin ℓ y (Icc a b) t) := by
  have hne : (Icc a b).Nontrivial := ⟨a, left_mem_Icc.2 hab.le, b, right_mem_Icc.2 hab.le, hab.ne⟩
  have hud := uniqueDiffOn_Icc hab
  have hg_cont : ContinuousOn
      (fun t ↦ (κBar t - κ t) * iteratedDerivWithin ℓ y (Icc a b) t) (Icc a b) :=
    (hκBar.sub hκ).mul (hy.continuousOn_iteratedDerivWithin (by exact_mod_cast hℓ.le) hud)
  refine eq_integral_lagrangeKernel_mul_of_monicLinearOp_eq (by omega) ordConnected_Icc hne
    (continuousOn_twoTermCoeff hκBar) hg_cont (left_mem_Icc.2 hab.le) (hy.sub hyBar)
    (fun s hs ↦ ?_) (fun j hj ↦ ?_)
  · change monicLinearOp n (twoTermCoeff n ℓ κBar) (Icc a b) (y - yBar) s = _
    rw [monicLinearOp_sub ordConnected_Icc hne hy hyBar hs,
      monicLinearOp_twoTermCoeff hℓ, monicLinearOp_twoTermCoeff hℓ]
    linarith [hy_ode s hs, hyBar_ode s hs]
  · change iteratedDerivWithin j (y - yBar) (Icc a b) a = 0
    rw [iteratedDerivWithin_sub (left_mem_Icc.2 hab.le) hud
      ((hy a (left_mem_Icc.2 hab.le)).of_le (by exact_mod_cast hj.le))
      ((hyBar a (left_mem_Icc.2 hab.le)).of_le (by exact_mod_cast hj.le)), hinit j hj, sub_self]

/-- **Higher-order two-term comparison inequality (`\label{thm:comp-y'>0}`, `\eqref{+3}`):**
if `κ ≤ κBar` on `[a, b]`, the Lagrange kernel of `yBar ↦ yBar⁽ⁿ⁾ + κBar yBar⁽ℓ⁾` is forward
positive on `[a, b]`, and `y⁽ℓ⁾ > 0` almost everywhere on `[a, b]`, then `yBar ≤ y` on `[a, b]`. -/
theorem comparison_ge_of_le_coeff {n ℓ : ℕ} {a b : ℝ} (hab : a < b) (hℓ : ℓ < n)
    {κ κBar f y yBar : ℝ → ℝ} (hκ : ContinuousOn κ (Icc a b))
    (hκBar : ContinuousOn κBar (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hy : ContDiffOn ℝ n y (Icc a b)) (hyBar : ContDiffOn ℝ n yBar (Icc a b))
    (hy_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin n y (Icc a b) s + κ s * iteratedDerivWithin ℓ y (Icc a b) s = f s)
    (hyBar_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin n yBar (Icc a b) s + κBar s * iteratedDerivWithin ℓ yBar (Icc a b) s =
        f s)
    (hinit : ∀ j < n, iteratedDerivWithin j y (Icc a b) a =
      iteratedDerivWithin j yBar (Icc a b) a)
    (ha_pos : IsForwardPositiveOn (lagrangeKernel n (twoTermCoeff n ℓ κBar)) (Icc a b))
    (hb_pos : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Icc a b)),
      0 < iteratedDerivWithin ℓ y (Icc a b) s)
    (hκ_le : ∀ s ∈ Icc a b, κ s ≤ κBar s) :
    ∀ s ∈ Icc a b, yBar s ≤ y s := by
  let _ := hf
  have hyℓ_nonneg := nonneg_of_continuousOn_ae_pos hab
    (hy.continuousOn_iteratedDerivWithin (by exact_mod_cast hℓ.le) (uniqueDiffOn_Icc hab)) hb_pos
  intro s hs
  suffices 0 ≤ y s - yBar s by linarith
  rw [comparison_sub_eq_integral hab hℓ hκ hκBar hy hyBar hy_ode hyBar_ode hinit s hs]
  refine intervalIntegral.integral_nonneg hs.1 fun t ht ↦ ?_
  have ht_ab : t ∈ Icc a b := ⟨ht.1, ht.2.trans hs.2⟩
  exact mul_nonneg
    (lagrangeKernel_nonneg_of_isForwardPositiveOn (by omega) hab (continuousOn_twoTermCoeff hκBar)
      ha_pos hs ht)
    (mul_nonneg (sub_nonneg.2 (hκ_le t ht_ab)) (hyℓ_nonneg t ht_ab))

/-- **Higher-order two-term comparison inequality (`\label{thm:comp-y'>0}`, `\eqref{+4}`):**
if `κBar ≤ κ` on `[a, b]`, the Lagrange kernel of `yBar ↦ yBar⁽ⁿ⁾ + κBar yBar⁽ℓ⁾` is forward
positive on `[a, b]`, and `y⁽ℓ⁾ > 0` almost everywhere on `[a, b]`, then `y ≤ yBar` on `[a, b]`. -/
theorem comparison_le_of_ge_coeff {n ℓ : ℕ} {a b : ℝ} (hab : a < b) (hℓ : ℓ < n)
    {κ κBar f y yBar : ℝ → ℝ} (hκ : ContinuousOn κ (Icc a b))
    (hκBar : ContinuousOn κBar (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hy : ContDiffOn ℝ n y (Icc a b)) (hyBar : ContDiffOn ℝ n yBar (Icc a b))
    (hy_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin n y (Icc a b) s + κ s * iteratedDerivWithin ℓ y (Icc a b) s = f s)
    (hyBar_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin n yBar (Icc a b) s + κBar s * iteratedDerivWithin ℓ yBar (Icc a b) s =
        f s)
    (hinit : ∀ j < n, iteratedDerivWithin j y (Icc a b) a =
      iteratedDerivWithin j yBar (Icc a b) a)
    (ha_pos : IsForwardPositiveOn (lagrangeKernel n (twoTermCoeff n ℓ κBar)) (Icc a b))
    (hb_pos : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Icc a b)),
      0 < iteratedDerivWithin ℓ y (Icc a b) s)
    (hκ_ge : ∀ s ∈ Icc a b, κBar s ≤ κ s) :
    ∀ s ∈ Icc a b, y s ≤ yBar s := by
  let _ := hf
  have hyℓ_nonneg := nonneg_of_continuousOn_ae_pos hab
    (hy.continuousOn_iteratedDerivWithin (by exact_mod_cast hℓ.le) (uniqueDiffOn_Icc hab)) hb_pos
  intro s hs
  have hsub := comparison_sub_eq_integral hab hℓ hκ hκBar hy hyBar hy_ode hyBar_ode hinit s hs
  suffices 0 ≤ yBar s - y s by linarith
  have hneg : yBar s - y s = ∫ t in a..s, lagrangeKernel n (twoTermCoeff n ℓ κBar) s t *
      ((κ t - κBar t) * iteratedDerivWithin ℓ y (Icc a b) t) := by
    rw [show yBar s - y s = -(y s - yBar s) by ring, hsub, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hneg]
  refine intervalIntegral.integral_nonneg hs.1 fun t ht ↦ ?_
  have ht_ab : t ∈ Icc a b := ⟨ht.1, ht.2.trans hs.2⟩
  exact mul_nonneg
    (lagrangeKernel_nonneg_of_isForwardPositiveOn (by omega) hab (continuousOn_twoTermCoeff hκBar)
      ha_pos hs ht)
    (mul_nonneg (sub_nonneg.2 (hκ_ge t ht_ab)) (hyℓ_nonneg t ht_ab))

private lemma eq_zero_on_Icc_of_nonneg_integral_eq_zero {a b : ℝ} (hab : a < b) {H : ℝ → ℝ}
    (hH_cont : ContinuousOn H (Icc a b)) (hH_nonneg : ∀ t ∈ Icc a b, 0 ≤ H t)
    (hint : ∫ t in a..b, H t = 0) :
    ∀ t ∈ Icc a b, H t = 0 := by
  intro t₀ ht₀
  by_contra hne
  have hpos : 0 < H t₀ := lt_of_le_of_ne (hH_nonneg t₀ ht₀) (Ne.symm hne)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1 (hH_cont t₀ ht₀) (H t₀ / 2)
    (half_pos hpos)
  obtain ⟨c, d, hac, hcd, hdb, hdist⟩ := exists_subinterval_dist_lt hab ht₀ hδ_pos
  have hint_sub (u v : ℝ) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
      IntervalIntegrable H MeasureTheory.volume u v :=
    (hH_cont.mono (Icc_subset_Icc hau hvb)).intervalIntegrable_of_Icc huv
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_sub a c le_rfl hac (hcd.le.trans hdb))
    (hint_sub c b hac (hcd.le.trans hdb) le_rfl)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hint_sub c d hac hcd.le hdb) (hint_sub d b (hac.trans hcd.le) hdb le_rfl)
  have h1 : 0 ≤ ∫ t in a..c, H t := intervalIntegral.integral_nonneg hac fun t ht ↦
    hH_nonneg t ⟨ht.1, ht.2.trans (hcd.le.trans hdb)⟩
  have h3 : 0 ≤ ∫ t in d..b, H t := intervalIntegral.integral_nonneg hdb fun t ht ↦
    hH_nonneg t ⟨(hac.trans hcd.le).trans ht.1, ht.2⟩
  have h2 : (d - c) * (H t₀ / 2) ≤ ∫ t in c..d, H t := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    refine intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const
      (hint_sub c d hac hcd.le hdb) fun t ht ↦ ?_
    have hclose := hδ ⟨hac.trans ht.1, ht.2.trans hdb⟩ (hdist t ht)
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.1 hclose).1]
  linarith [mul_pos (sub_pos.2 hcd) (half_pos hpos)]

private lemma comparison_rigidity_aux {n ℓ : ℕ} {a b : ℝ} (hab : a < b) (hℓ : ℓ < n)
    {κ κBar f y yBar : ℝ → ℝ} (hκ : ContinuousOn κ (Icc a b))
    (hκBar : ContinuousOn κBar (Icc a b))
    (hy : ContDiffOn ℝ n y (Icc a b)) (hyBar : ContDiffOn ℝ n yBar (Icc a b))
    (hy_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin n y (Icc a b) s + κ s * iteratedDerivWithin ℓ y (Icc a b) s = f s)
    (hyBar_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin n yBar (Icc a b) s + κBar s * iteratedDerivWithin ℓ yBar (Icc a b) s =
        f s)
    (hinit : ∀ j < n, iteratedDerivWithin j y (Icc a b) a =
      iteratedDerivWithin j yBar (Icc a b) a)
    (ha_pos : IsForwardPositiveOn (lagrangeKernel n (twoTermCoeff n ℓ κBar)) (Icc a b))
    (hb_pos : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Icc a b)),
      0 < iteratedDerivWithin ℓ y (Icc a b) s)
    {σ : ℝ} (hσ_ne : σ ≠ 0) (hdκ_nonneg : ∀ s ∈ Icc a b, 0 ≤ σ * (κBar s - κ s))
    (heq_b : y b = yBar b) :
    ∀ s ∈ Icc a b, κ s = κBar s ∧ y s = yBar s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have hne : (Icc a b).Nontrivial := ⟨a, left_mem_Icc.2 hab.le, b, right_mem_Icc.2 hab.le, hab.ne⟩
  have haBar := continuousOn_twoTermCoeff (n := m + 1) (ℓ := ℓ) hκBar
  have hyℓ_cont := hy.continuousOn_iteratedDerivWithin (by exact_mod_cast hℓ.le)
    (uniqueDiffOn_Icc hab)
  have hyℓ_nonneg := nonneg_of_continuousOn_ae_pos hab hyℓ_cont hb_pos
  have hKb_cont : ContinuousOn
      (fun t ↦ lagrangeKernel (m + 1) (twoTermCoeff (m + 1) ℓ κBar) b t) (Icc a b) :=
    (continuousOn_lagrangeKernel ordConnected_Icc hne haBar).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨right_mem_Icc.2 hab.le, ht⟩
  let H : ℝ → ℝ := fun t ↦ lagrangeKernel (m + 1) (twoTermCoeff (m + 1) ℓ κBar) b t *
    ((σ * (κBar t - κ t)) * iteratedDerivWithin ℓ y (Icc a b) t)
  have hH_cont : ContinuousOn H (Icc a b) :=
    hKb_cont.mul ((continuousOn_const.mul (hκBar.sub hκ)).mul hyℓ_cont)
  have hH_nonneg (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ H t :=
    mul_nonneg (lagrangeKernel_nonneg_of_isForwardPositiveOn (Nat.le_add_left 1 m) hab haBar ha_pos
      (right_mem_Icc.2 hab.le) ht) (mul_nonneg (hdκ_nonneg t ht) (hyℓ_nonneg t ht))
  have hsub_b := comparison_sub_eq_integral hab hℓ hκ hκBar hy hyBar hy_ode hyBar_ode hinit b
    (right_mem_Icc.2 hab.le)
  have hint_H : ∫ t in a..b, H t = 0 := by
    have hmul : ∫ t in a..b, H t = σ * (y b - yBar b) := by
      rw [hsub_b, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [H]; ring
    rw [hmul, heq_b, sub_self, mul_zero]
  have hH_zero := eq_zero_on_Icc_of_nonneg_integral_eq_zero hab hH_cont hH_nonneg hint_H
  have hκ_eq (s₀ : ℝ) (hs₀ : s₀ ∈ Icc a b) : κ s₀ = κBar s₀ := by
    by_contra hne_s₀
    have hdκ_ne : σ * (κBar s₀ - κ s₀) ≠ 0 := mul_ne_zero hσ_ne (sub_ne_zero.2 (Ne.symm hne_s₀))
    obtain ⟨c₁, d₁, hac₁, hc₁d₁, hd₁b, hdκ_pos⟩ :=
      exists_Subinterval_Ioo_of_continuousWithinAt_ne_zero hab hs₀
        (continuousOn_const.mul (hκBar.sub hκ)) hdκ_ne
    obtain ⟨t₁, ht₁, hKt₁⟩ := exists_mem_Ioo_lagrangeKernel_ne_zero hab hac₁ hc₁d₁ hd₁b haBar
    obtain ⟨c₂, d₂, hc₁c₂, hc₂d₂, hd₂d₁, hK_ne⟩ :=
      exists_Subinterval_Ioo_of_continuousWithinAt_ne_zero hc₁d₁ (Ioo_subset_Icc_self ht₁)
        (hKb_cont.mono (Icc_subset_Icc hac₁ hd₁b)) hKt₁
    obtain ⟨t₂, ht₂, hyℓ_t₂⟩ := exists_mem_Ioo_of_ae_Icc (hac₁.trans hc₁c₂) hc₂d₂
      (hd₂d₁.trans hd₁b) hb_pos
    have hHt₂ := hH_zero t₂ ⟨(hac₁.trans hc₁c₂).trans ht₂.1.le, ht₂.2.le.trans (hd₂d₁.trans hd₁b)⟩
    exact mul_ne_zero (hK_ne t₂ ht₂)
      (mul_ne_zero (hdκ_pos t₂ ⟨hc₁c₂.trans_lt ht₂.1, ht₂.2.trans_le hd₂d₁⟩) hyℓ_t₂.ne') hHt₂
  intro s hs
  refine ⟨hκ_eq s hs, ?_⟩
  have hsub_s := comparison_sub_eq_integral hab hℓ hκ hκBar hy hyBar hy_ode hyBar_ode hinit s hs
  have hzero_int : (∫ t in a..s, lagrangeKernel (m + 1) (twoTermCoeff (m + 1) ℓ κBar) s t *
      ((κBar t - κ t) * iteratedDerivWithin ℓ y (Icc a b) t)) = 0 := by
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [hκ_eq t (ordConnected_Icc.uIcc_subset (left_mem_Icc.2 hab.le) hs ht), sub_self, zero_mul,
      mul_zero]
  linarith

/-- **Endpoint equality rigidity (`\label{thm:comp-y'>0}`, `\eqref{+3}` case):**
under `κ ≤ κBar` on `[a, b]`, if `y b = yBar b`, then `κ = κBar` and `y = yBar` everywhere on
`[a, b]`. -/
theorem comparison_eq_of_le_coeff_of_eq_right {n ℓ : ℕ} {a b : ℝ} (hab : a < b) (hℓ : ℓ < n)
    {κ κBar f y yBar : ℝ → ℝ} (hκ : ContinuousOn κ (Icc a b))
    (hκBar : ContinuousOn κBar (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hy : ContDiffOn ℝ n y (Icc a b)) (hyBar : ContDiffOn ℝ n yBar (Icc a b))
    (hy_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin n y (Icc a b) s + κ s * iteratedDerivWithin ℓ y (Icc a b) s = f s)
    (hyBar_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin n yBar (Icc a b) s + κBar s * iteratedDerivWithin ℓ yBar (Icc a b) s =
        f s)
    (hinit : ∀ j < n, iteratedDerivWithin j y (Icc a b) a =
      iteratedDerivWithin j yBar (Icc a b) a)
    (ha_pos : IsForwardPositiveOn (lagrangeKernel n (twoTermCoeff n ℓ κBar)) (Icc a b))
    (hb_pos : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Icc a b)),
      0 < iteratedDerivWithin ℓ y (Icc a b) s)
    (hκ_le : ∀ s ∈ Icc a b, κ s ≤ κBar s) (heq_b : y b = yBar b) :
    ∀ s ∈ Icc a b, κ s = κBar s ∧ y s = yBar s := by
  let _ := hf
  exact comparison_rigidity_aux hab hℓ hκ hκBar hy hyBar hy_ode hyBar_ode hinit ha_pos hb_pos
    one_ne_zero (fun s hs ↦ by linarith [hκ_le s hs]) heq_b

/-- **Endpoint equality rigidity (`\label{thm:comp-y'>0}`, `\eqref{+4}` case):**
under `κBar ≤ κ` on `[a, b]`, if `y b = yBar b`, then `κ = κBar` and `y = yBar` everywhere on
`[a, b]`. -/
theorem comparison_eq_of_ge_coeff_of_eq_right {n ℓ : ℕ} {a b : ℝ} (hab : a < b) (hℓ : ℓ < n)
    {κ κBar f y yBar : ℝ → ℝ} (hκ : ContinuousOn κ (Icc a b))
    (hκBar : ContinuousOn κBar (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hy : ContDiffOn ℝ n y (Icc a b)) (hyBar : ContDiffOn ℝ n yBar (Icc a b))
    (hy_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin n y (Icc a b) s + κ s * iteratedDerivWithin ℓ y (Icc a b) s = f s)
    (hyBar_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin n yBar (Icc a b) s + κBar s * iteratedDerivWithin ℓ yBar (Icc a b) s =
        f s)
    (hinit : ∀ j < n, iteratedDerivWithin j y (Icc a b) a =
      iteratedDerivWithin j yBar (Icc a b) a)
    (ha_pos : IsForwardPositiveOn (lagrangeKernel n (twoTermCoeff n ℓ κBar)) (Icc a b))
    (hb_pos : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Icc a b)),
      0 < iteratedDerivWithin ℓ y (Icc a b) s)
    (hκ_ge : ∀ s ∈ Icc a b, κBar s ≤ κ s) (heq_b : y b = yBar b) :
    ∀ s ∈ Icc a b, κ s = κBar s ∧ y s = yBar s := by
  let _ := hf
  exact comparison_rigidity_aux hab hℓ hκ hκBar hy hyBar hy_ode hyBar_ode hinit ha_pos hb_pos
    (by norm_num : (-1 : ℝ) ≠ 0) (fun s hs ↦ by linarith [hκ_ge s hs]) heq_b

end Papers.arxiv_2302_03809

end

