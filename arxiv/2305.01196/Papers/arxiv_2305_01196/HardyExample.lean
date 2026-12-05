/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherwin Kouchekian, Boris Shektman, "On
   simultaneous similarity of families of commuting operators", arXiv:2305.01196 (v1),
   https://arxiv.org/abs/2305.01196v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01196.Defs
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction
public import TauCeti.Analysis.Fourier.Hardy.Toeplitz

/-!
# Univariate Hardy Space Counterexample (Example 3.3)

This module develops Example 3.3 from Section 3 of Kouchekian and Shekhtman, *On simultaneous
similarity of families of commuting operators* (`arXiv:2305.01196v1`), showing that equality of
polynomial vanishing sets for cyclic tuples does not imply simultaneous similarity on
infinite-dimensional Banach spaces:

1. **Multiplication by $z$ on $H^2(\mathbb{D})$ (`Papers.arxiv_2305_01196.DiskHardy.mulZ`)**:
   defined as the Toeplitz operator with symbol $e_1(t) = e^{2\pi i t}$ on `TauCeti.HardySpace`,
   acting as the forward shift on `hardyBasis` and as pointwise multiplication by $z$ under
   `diskFunction` on the open unit disk `Metric.ball (0 : ℂ) 1`.
2. **Cyclicity and trivial polynomial vanishing sets**: both $1$-tuples $A = (M_z)$ and
   $B = (2 M_z)$ have $u = (1)$ (`hardyBasis 0`) as a cyclic vector and share the trivial
   polynomial vanishing set $\{0\}$.
3. **Failure of simultaneous similarity (`example33_not_similar_of_eq_polyVanishingSet`)**:
   `TauCeti.HardySpace` is infinite-dimensional, and $\| (2 M_z)^n \| = 2^n \to \infty$ while
   $\| M_z^n \| = 1$, so $A$ and $B$ are not simultaneously similar.

## Main declarations

* `Papers.arxiv_2305_01196.DiskHardy.mulZ`,
  `Papers.arxiv_2305_01196.DiskHardy.mulZ_hardyBasis`,
  `Papers.arxiv_2305_01196.DiskHardy.isometry_mulZ`,
  `Papers.arxiv_2305_01196.DiskHardy.norm_mulZ_pow`: multiplication by $z$ on $H^2(\mathbb{D})$
  and its norm properties.
* `Papers.arxiv_2305_01196.DiskHardy.diskFunction_injective`,
  `Papers.arxiv_2305_01196.DiskHardy.diskFunction_mulZ`,
  `Papers.arxiv_2305_01196.DiskHardy.diskFunction_aeval_mulZ_one`: holomorphic disk realization
  of `mulZ` and polynomial evaluation at `1 = hardyBasis 0`.
* `Papers.arxiv_2305_01196.DiskHardy.isCyclicTuple_mulZ_one`,
  `Papers.arxiv_2305_01196.DiskHardy.isCyclicTuple_two_mulZ_one`,
  `Papers.arxiv_2305_01196.DiskHardy.polyVanishingSet_mulZ_one_eq_singleton_zero`,
  `Papers.arxiv_2305_01196.DiskHardy.polyVanishingSet_two_mulZ_one_eq_singleton_zero`: cyclicity
  and trivial polynomial vanishing sets for $M_z$ and $2 M_z$.
* `Papers.arxiv_2305_01196.DiskHardy.not_areSimultaneouslySimilar_mulZ_two_mulZ`,
  `Papers.arxiv_2305_01196.DiskHardy.not_finiteDimensional_hardySpace`,
  `Papers.arxiv_2305_01196.DiskHardy.example33_not_similar_of_eq_polyVanishingSet`: bundled
  Example 3.3 counterexample.

## Source correspondence

* `main.tex` (`arXiv:2305.01196v1`):
  - Section 3,  (lines 289–308):
    `Papers.arxiv_2305_01196.DiskHardy.mulZ`,
    `Papers.arxiv_2305_01196.DiskHardy.diskFunction_mulZ`,
    `Papers.arxiv_2305_01196.DiskHardy.diskFunction_aeval_mulZ_one`,
    `Papers.arxiv_2305_01196.DiskHardy.polyVanishingSet_mulZ_one_eq_singleton_zero`,
    `Papers.arxiv_2305_01196.DiskHardy.polyVanishingSet_two_mulZ_one_eq_singleton_zero`,
    `Papers.arxiv_2305_01196.DiskHardy.not_areSimultaneouslySimilar_mulZ_two_mulZ`,
    `Papers.arxiv_2305_01196.DiskHardy.example33_not_similar_of_eq_polyVanishingSet`.

## Formalization notes

None in Section 3 (see `Papers/arxiv_2305_01196/README.md`, `## Formalization Notes`, for
Section 4).
-/

public section

namespace Papers.arxiv_2305_01196.DiskHardy

open MeasureTheory TauCeti TauCeti.HardySpace
open scoped ENNReal

private theorem polynomial_eq_zero_of_eval_eq_zero_on_ball {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {q : Polynomial ℂ} (hq : ∀ z ∈ Metric.ball z₀ r, Polynomial.eval z q = 0) : q = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot q ?_
  let f : ℕ → ℂ := fun n ↦ z₀ + ((r / (n + 2 : ℝ) : ℝ) : ℂ)
  have hfinj : Function.Injective f := fun m n hmn ↦ by
    have hreal : r / (m + 2 : ℝ) = r / (n + 2 : ℝ) :=
      Complex.ofReal_injective (add_left_cancel hmn)
    have hmul : r * (n + 2 : ℝ) = r * (m + 2 : ℝ) := by
      linarith [(div_eq_div_iff (by positivity : (m + 2 : ℝ) ≠ 0)
        (by positivity : (n + 2 : ℝ) ≠ 0)).mp hreal]
    have hmn_real : (m : ℝ) = (n : ℝ) := by linarith [mul_left_cancel₀ hr.ne' hmul]
    exact_mod_cast hmn_real
  refine Set.infinite_of_injective_forall_mem hfinj fun n ↦ hq (f n) ?_
  rw [Metric.mem_ball, dist_eq_norm, show f n - z₀ = ((r / (n + 2 : ℝ) : ℝ) : ℂ) by simp [f],
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact div_lt_self hr (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- The operator $M_z$ of multiplication by the coordinate variable $z$ on the boundary Hardy space
$H^2(\mathbb{D})$, defined as the Toeplitz operator with symbol $e_1(t) = e^{2\pi i t}$. -/
noncomputable def mulZ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  TauCeti.toeplitz (fourierLp (T := 1) ∞ 1)

theorem mulZ_def : mulZ = TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) := by
  rw [mulZ]

/-- On the Hardy basis `eₙ`, multiplication by `z` acts as the unilateral forward shift
`eₙ ↦ eₙ₊₁`. -/
@[simp]
theorem mulZ_hardyBasis (n : ℕ) : mulZ (hardyBasis n) = hardyBasis (n + 1) :=
  TauCeti.toeplitz_fourierLp_one_hardyBasis n

/-- Multiplication by `z` is an isometry on `TauCeti.HardySpace`. -/
theorem isometry_mulZ : Isometry mulZ := by
  simpa only [mulZ_def, Nat.cast_one] using TauCeti.isometry_toeplitz_fourierLp_natCast 1

/-- Multiplication by `z` preserves the Hardy norm. -/
theorem norm_mulZ_apply (f : TauCeti.HardySpace) : ‖mulZ f‖ = ‖f‖ :=
  isometry_mulZ.norm_map_of_map_zero (map_zero _) f

private theorem mulZ_pow_hardyBasis (n k : ℕ) :
    (mulZ ^ n) (hardyBasis k) = hardyBasis (k + n) := by
  rw [mulZ_def, ← TauCeti.toeplitz_fourierLp_natCast n,
    TauCeti.toeplitz_fourierLp_natCast_hardyBasis, add_comm]

/-- Every power `mulZ ^ n` has operator norm `1`. -/
theorem norm_mulZ_pow (n : ℕ) : ‖mulZ ^ n‖ = 1 := by
  have hisom : Isometry (mulZ ^ n) := by
    rw [mulZ_def, ← TauCeti.toeplitz_fourierLp_natCast n]
    exact TauCeti.isometry_toeplitz_fourierLp_natCast n
  have hnorm : ∀ f : TauCeti.HardySpace, ‖(mulZ ^ n) f‖ = ‖f‖ :=
    hisom.norm_map_of_map_zero (map_zero _)
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by rw [one_mul, hnorm f]) ?_
  have hle := (mulZ ^ n).le_opNorm (hardyBasis 0)
  rw [hnorm, hardyBasis.orthonormal.1 0, mul_one] at hle
  exact hle

/-- Every power `mulZ ^ n` has strictly positive operator norm. -/
theorem norm_mulZ_pow_pos (n : ℕ) : 0 < ‖mulZ ^ n‖ := by
  rw [norm_mulZ_pow]
  exact zero_lt_one

/-- Two elements of `TauCeti.HardySpace` whose holomorphic disk functions agree on the open unit
disk `Metric.ball 0 1` are equal. -/
theorem diskFunction_injective {f g : TauCeti.HardySpace}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f.diskFunction z = g.diskFunction z) : f = g := by
  have hsub : Set.EqOn (f - g).diskFunction 0 (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have hadd := diskFunction_add (f - g) g (by simpa [Metric.mem_ball] using hz)
    rw [sub_add_cancel, h z hz] at hadd
    simp only [Pi.zero_apply]
    linear_combination -hadd
  exact sub_eq_zero.mp ((eqOn_diskFunction_zero_iff (f - g)).mp hsub)

/-- On the open unit disk, `mulZ` acts as pointwise multiplication by `z` on the holomorphic
realization `diskFunction`. -/
theorem diskFunction_mulZ (f : TauCeti.HardySpace) {z : ℂ} (hz : ‖z‖ < 1) :
    (mulZ f).diskFunction z = z * f.diskFunction z := by
  let ev : TauCeti.HardySpace →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ g.diskFunction z
        map_add' := fun g h ↦ diskFunction_add g h hz
        map_smul' := fun c g ↦ diskFunction_smul g c }
      (√(1 - ‖z‖ ^ 2))⁻¹
      (fun g ↦ by simpa [div_eq_mul_inv, mul_comm] using g.norm_diskFunction_le hz)
  have heq : ev.comp mulZ = z • ev := by
    refine ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr hardyBasis.dense_span) ?_
    rintro _ ⟨n, rfl⟩
    change (mulZ (hardyBasis n)).diskFunction z = z * (hardyBasis n).diskFunction z
    rw [mulZ_hardyBasis, diskFunction_hardyBasis, diskFunction_hardyBasis, pow_succ']
  exact DFunLike.congr_fun heq f

private theorem diskFunction_aeval_smul_mulZ_one (c : ℂ) (p : Polynomial ℂ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    (Polynomial.aeval (c • mulZ) p (hardyBasis 0)).diskFunction z =
      Polynomial.eval (c * z) p := by
  induction p using Polynomial.induction_on' with
  | add r s hr hs =>
    rw [map_add, add_apply, diskFunction_add _ _ hz, hr, hs, Polynomial.eval_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_pow, smul_apply, smul_apply, mulZ_pow_hardyBasis, zero_add, diskFunction_smul,
      diskFunction_smul, diskFunction_hardyBasis, Polynomial.eval_monomial, mul_pow]

/-- Evaluating a univariate polynomial `p` at `mulZ` applied to `1 = hardyBasis 0` realizes the
polynomial function `z ↦ p(z)` on the open unit disk. -/
theorem diskFunction_aeval_mulZ_one (p : Polynomial ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    (Polynomial.aeval mulZ p (hardyBasis 0)).diskFunction z = Polynomial.eval z p := by
  simpa only [one_smul, one_mul] using diskFunction_aeval_smul_mulZ_one 1 p hz

private theorem aevalOfCommute_smul_mulZ_one_eq_zero_iff {c : ℂ} (hc : c ≠ 0)
    (p : MvPolynomial (Fin 1) ℂ) :
    (MvPolynomial.aevalOfCommute (R := ℂ)
        (isCommutingTuple_of_subsingleton (fun _ : Fin 1 ↦ c • mulZ)) p)
        (hardyBasis 0) = 0 ↔ p = 0 := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ by simp [hp]⟩
  rw [aevalOfCommute_fin_one_eq_aeval] at hp
  set q : Polynomial ℂ := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) p
  have hq : q = 0 := by
    refine polynomial_eq_zero_of_eval_eq_zero_on_ball (z₀ := 0) (r := ‖c‖)
      (norm_pos_iff.mpr hc) fun w hw ↦ ?_
    have hw' : ‖w‖ < ‖c‖ := by simpa [Metric.mem_ball] using hw
    have hz : ‖c⁻¹ * w‖ < 1 := by
      rw [norm_mul, norm_inv]
      exact (inv_mul_lt_iff₀ (norm_pos_iff.mpr hc)).mpr (by simpa only [mul_one] using hw')
    have hev := diskFunction_aeval_smul_mulZ_one c q hz
    rw [hp, diskFunction_zero, mul_inv_cancel_left₀ hc] at hev
    exact hev.symm
  exact (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).injective (by simpa [q] using hq)

/-- A univariate polynomial `p` annihilates `1 = hardyBasis 0` under `mulZ` if and only if
`p = 0`. -/
theorem aevalOfCommute_mulZ_one_eq_zero_iff (p : MvPolynomial (Fin 1) ℂ) :
    (MvPolynomial.aevalOfCommute (R := ℂ)
        (isCommutingTuple_of_subsingleton (fun _ : Fin 1 ↦ mulZ)) p)
        (hardyBasis 0) = 0 ↔ p = 0 := by
  simpa only [one_smul] using aevalOfCommute_smul_mulZ_one_eq_zero_iff one_ne_zero p

/-- A univariate polynomial `p` annihilates `1 = hardyBasis 0` under `2 • mulZ` if and only if
`p = 0`. -/
theorem aevalOfCommute_two_mulZ_one_eq_zero_iff (p : MvPolynomial (Fin 1) ℂ) :
    (MvPolynomial.aevalOfCommute (R := ℂ)
        (isCommutingTuple_of_subsingleton (fun _ : Fin 1 ↦ (2 : ℂ) • mulZ)) p)
        (hardyBasis 0) = 0 ↔ p = 0 :=
  aevalOfCommute_smul_mulZ_one_eq_zero_iff (by norm_num : (2 : ℂ) ≠ 0) p

/-- The constant function `1 = hardyBasis 0` is a cyclic vector for `mulZ` on
`TauCeti.HardySpace`. -/
theorem isCyclicTuple_mulZ_one :
    IsCyclicTuple
      (isCommutingTuple_of_subsingleton (fun _ : Fin 1 ↦ mulZ))
      (fun _ : Fin 1 ↦ hardyBasis 0) := by
  rw [isCyclicTuple_singleton_iff_topologicalClosure_span_eq_top]
  have hrange : (Set.range fun n : ℕ ↦ (mulZ ^ n) (hardyBasis 0)) = Set.range hardyBasis := by
    ext x
    simp [mulZ_pow_hardyBasis]
  rw [hrange]
  exact hardyBasis.dense_span

/-- The constant function `1 = hardyBasis 0` is also a cyclic vector for `2 • mulZ` on
`TauCeti.HardySpace`. -/
theorem isCyclicTuple_two_mulZ_one :
    IsCyclicTuple
      (isCommutingTuple_of_subsingleton (fun _ : Fin 1 ↦ (2 : ℂ) • mulZ))
      (fun _ : Fin 1 ↦ hardyBasis 0) := by
  rw [isCyclicTuple_singleton_iff_topologicalClosure_span_eq_top]
  refine top_unique (hardyBasis.dense_span ▸
    Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_))
  rintro _ ⟨n, rfl⟩
  have hsmul := Submodule.smul_mem _ (((2 : ℂ) ^ n)⁻¹)
    (Submodule.subset_span (s := Set.range fun k : ℕ ↦ (((2 : ℂ) • mulZ) ^ k) (hardyBasis 0))
      ⟨n, rfl⟩)
  have heq : (((2 : ℂ) ^ n)⁻¹) • ((((2 : ℂ) • mulZ) ^ n) (hardyBasis 0)) = hardyBasis n := by
    rw [smul_pow, smul_apply, mulZ_pow_hardyBasis, zero_add, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0)), one_smul]
  rwa [heq] at hsmul

/-- The polynomial vanishing set of `(mulZ)` at `(hardyBasis 0)` is the zero singleton `{0}`. -/
theorem polyVanishingSet_mulZ_one_eq_singleton_zero :
    polyVanishingSet
      (isCommutingTuple_of_subsingleton (fun _ : Fin 1 ↦ mulZ))
      (fun _ : Fin 1 ↦ hardyBasis 0) = {0} := by
  ext p
  rw [mem_polyVanishingSet_iff, Fin.sum_univ_one,
    aevalOfCommute_mulZ_one_eq_zero_iff, Set.mem_singleton_iff, funext_iff]
  exact ⟨fun h i ↦ by fin_cases i; exact h, fun h ↦ h 0⟩

/-- The polynomial vanishing set of `(2 • mulZ)` at `(hardyBasis 0)` is the zero singleton
`{0}`. -/
theorem polyVanishingSet_two_mulZ_one_eq_singleton_zero :
    polyVanishingSet
      (isCommutingTuple_of_subsingleton (fun _ : Fin 1 ↦ (2 : ℂ) • mulZ))
      (fun _ : Fin 1 ↦ hardyBasis 0) = {0} := by
  ext p
  rw [mem_polyVanishingSet_iff, Fin.sum_univ_one,
    aevalOfCommute_two_mulZ_one_eq_zero_iff, Set.mem_singleton_iff, funext_iff]
  exact ⟨fun h i ↦ by fin_cases i; exact h, fun h ↦ h 0⟩

/-- `mulZ` and `2 • mulZ` are not simultaneously similar on `TauCeti.HardySpace`: if
`2A = S A S⁻¹`, then `2^n ‖A^n‖ = ‖S A^n S⁻¹‖ ≤ ‖S‖ ‖A^n‖ ‖S⁻¹‖` for all `n` with `‖A^n‖ = 1 > 0`,
contradicting `2^n → ∞`. -/
theorem not_areSimultaneouslySimilar_mulZ_two_mulZ :
    ¬ AreSimultaneouslySimilar
      (fun _ : Fin 1 ↦ mulZ) (fun _ : Fin 1 ↦ (2 : ℂ) • mulZ) := by
  intro hsim
  rw [areSimultaneouslySimilar_iff_continuousLinearEquiv] at hsim
  rcases hsim with ⟨S, hS⟩
  have hS0 : (2 : ℂ) • mulZ =
      S.toContinuousLinearMap * mulZ * S.symm.toContinuousLinearMap := hS 0
  have hpow : ∀ n : ℕ, (2 : ℂ) ^ n • (mulZ ^ n) =
      S.toContinuousLinearMap * (mulZ ^ n) * S.symm.toContinuousLinearMap := fun n ↦ by
    rw [← smul_pow, hS0]
    induction n with
    | zero => ext f; simp [ContinuousLinearMap.mul_def]
    | succ n ih => rw [pow_succ, pow_succ, ih]; ext f; simp [ContinuousLinearMap.mul_def]
  have hbound : ∀ n : ℕ, (2 : ℝ) ^ n ≤
      ‖(S : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)‖ *
        ‖(S.symm : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)‖ := fun n ↦ by
    have h1 : (2 : ℝ) ^ n * ‖mulZ ^ n‖ =
        ‖S.toContinuousLinearMap * (mulZ ^ n) * S.symm.toContinuousLinearMap‖ := by
      rw [← hpow n, norm_smul, norm_pow (2 : ℂ), Complex.norm_ofNat]
    have h2 : ‖S.toContinuousLinearMap * (mulZ ^ n) * S.symm.toContinuousLinearMap‖ ≤
        ‖(S : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)‖ * ‖mulZ ^ n‖ *
          ‖(S.symm : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    exact le_of_mul_le_mul_right (by linarith [h1, h2]) (norm_mulZ_pow_pos n)
  obtain ⟨n, hn⟩ := exists_nat_gt
    (‖(S : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)‖ *
      ‖(S.symm : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)‖)
  have hlt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
  linarith [hbound n]

/-- The boundary Hardy space `TauCeti.HardySpace` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_hardySpace : ¬ FiniteDimensional ℂ TauCeti.HardySpace := by
  intro hfin
  have hcard := hardyBasis.orthonormal.linearIndependent.lt_aleph0_of_finiteDimensional
  simp at hcard

/-- On the infinite-dimensional Hardy space `TauCeti.HardySpace`, the commuting $1$-tuples
`A = (mulZ)` and `B = (2 • mulZ)` are both cyclic with respect to `u = (hardyBasis 0)` and have
identical polynomial vanishing sets `{0}`, yet are not simultaneously similar. -/
theorem example33_not_similar_of_eq_polyVanishingSet :
    let A : Fin 1 → (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) := fun _ ↦ mulZ
    let B : Fin 1 → (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) := fun _ ↦ (2 : ℂ) • mulZ
    let u : Fin 1 → TauCeti.HardySpace := fun _ ↦ hardyBasis 0
    let hA : IsCommutingTuple A := isCommutingTuple_of_subsingleton A
    let hB : IsCommutingTuple B := isCommutingTuple_of_subsingleton B
    ¬ FiniteDimensional ℂ TauCeti.HardySpace ∧
      IsCyclicTuple hA u ∧
      IsCyclicTuple hB u ∧
      polyVanishingSet hA u = {0} ∧
      polyVanishingSet hB u = {0} ∧
      polyVanishingSet hA u = polyVanishingSet hB u ∧
      ¬ AreSimultaneouslySimilar A B :=
  ⟨not_finiteDimensional_hardySpace,
    isCyclicTuple_mulZ_one,
    isCyclicTuple_two_mulZ_one,
    polyVanishingSet_mulZ_one_eq_singleton_zero,
    polyVanishingSet_two_mulZ_one_eq_singleton_zero,
    polyVanishingSet_mulZ_one_eq_singleton_zero.trans
      polyVanishingSet_two_mulZ_one_eq_singleton_zero.symm,
    not_areSimultaneouslySimilar_mulZ_two_mulZ⟩

end Papers.arxiv_2305_01196.DiskHardy
