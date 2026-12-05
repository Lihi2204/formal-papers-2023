module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, "Prime Hasse principles via
   Diophantine second moments", arXiv:2304.08674, https://arxiv.org/abs/2304.08674, DOI:
   https://doi.org/10.56994/JAMR.003.001.001. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.SixCubesMoment
public import PaperLib.NumberTheory.GaussSum.CubicPrimePower
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Definitions for Prime Hasse Principles via Diophantine Second Moments

This module formalizes the core definitions and basic structural identities across Sections 1--5 of
Victor Y. Wang, *Prime Hasse principles via Diophantine second moments* (`arXiv:2304.08674v1`),
stated on the shared canonical carriers in `PaperLib.NumberTheory.Diophantine.SixCubesMoment`
and `PaperLib.NumberTheory.GaussSum.CubicPrimePower` under standard Lean axioms:

1. **Section 1 (Hasse-exceptional set and weighted representation counts)**:
   `hasseExceptionalSet` ($\mathcal{E}$, eq. `(1.1)`), the local congruence obstruction modulo $9$,
   and `repCountWeighted` ($N_{a, \nu}(X)$, eq. `(1.7)`) with finite-box and support reductions.
2. **Section 2 (Exponential sums, truncated singular series, variance, and weight classes)**:
   `shiftedCubicForm` ($F_a = F_0 - a$), `localExpSum` ($T_a(n)$, eq. `(2.1)`) together with its
   reality, `ZMod n` representation, and factorization into `GaussSum.cubicExpSum` cubes,
   `normedLocalExpSum` ($T^\natural_a(n)$), `truncatedSingularSeries` ($s_a(K)$, eq. `(2.2)`),
   `tensorSquareWeight` ($\nu^{\otimes 2}$, eq. `(2.3)`) with Sobolev/annular/cleanliness bounds,
   `fiberRealDensity` ($\sigma_{\infty, a, \nu}(X)$, eq. `(2.11)`), `approxVariance`
   ($\mathrm{Var}(X, K; d)$, eq. `(2.4)`), `fiberPadicDensity` ($\sigma_{p, a}$, eq. `(2.5)`),
   `sixCubesLocalSum` ($S^+_{\mathbf{0}}(n; d)$, eq. `(2.6)`), `IsVeryCleanWeight` (eq. `(2.21)`),
   `IsPermSymmetricWeight` (eq. `(2.22)`), and `l2NormSq` ($\|\nu\|_{L^2(\mathbb{R}^3)}^2$).
3. **Section 3 (Truncated singular series statistics and powerful-part sets)**:
   `mollifierSum` ($M_a(K)$, eq. `(3.1)`), `mollifiedCoeff` ($c_a(n)$), `squarefullPart`
   ($\mathrm{sq}(n)$), `cubefullPart` ($\mathrm{cub}(n)$), `nearlySquarefreeSet` ($\mathcal{S}(D)$),
   `nearlyCubefullSet` ($\mathcal{C}(D)$), `eulerFactorGamma` ($\gamma_p(a)$), `eulerProductGamma`
   ($\gamma(a)$), and `smallSingularSeriesSet` ($\mathscr{E}(K; \eta)$, eq. `(3.25)`).
4. **Sections 4--5 (Cuspidal weights and nonnegative cube representations)**:
   `cuspidalWeight` ($\nu^\star$, eq. `(4.1)`) and `nonnegCubesCount` ($r_3(a)$, §5).

## Main declarations

- `Papers.arxiv_2304_08674.hasseExceptionalSet`, `Papers.arxiv_2304_08674.repCountWeighted`,
  `Papers.arxiv_2304_08674.shiftedCubicForm`.
- `Papers.arxiv_2304_08674.localExpSum`, `Papers.arxiv_2304_08674.normedLocalExpSum`,
  `Papers.arxiv_2304_08674.truncatedSingularSeries`,
  `Papers.arxiv_2304_08674.tensorSquareWeight`, `Papers.arxiv_2304_08674.fiberRealDensity`,
  `Papers.arxiv_2304_08674.approxVariance`, `Papers.arxiv_2304_08674.fiberPadicDensity`,
  `Papers.arxiv_2304_08674.sixCubesLocalSum`, `Papers.arxiv_2304_08674.IsVeryCleanWeight`,
  `Papers.arxiv_2304_08674.IsPermSymmetricWeight`, `Papers.arxiv_2304_08674.l2NormSq`.
- `Papers.arxiv_2304_08674.mollifierSum`, `Papers.arxiv_2304_08674.mollifiedCoeff`,
  `Papers.arxiv_2304_08674.squarefullPart`, `Papers.arxiv_2304_08674.cubefullPart`,
  `Papers.arxiv_2304_08674.nearlySquarefreeSet`,
  `Papers.arxiv_2304_08674.nearlyCubefullSet`, `Papers.arxiv_2304_08674.eulerFactorGamma`,
  `Papers.arxiv_2304_08674.eulerProductGamma`,
  `Papers.arxiv_2304_08674.smallSingularSeriesSet`.
- `Papers.arxiv_2304_08674.cuspidalWeight`, `Papers.arxiv_2304_08674.nonnegCubesCount`.

## Source correspondence

* `arXiv:2304.08674v1` (`main.tex`):
  - `\label{EQN:define-Hasse-exceptional-set}` (`main.tex:197`): `hasseExceptionalSet`.
  - `\label{EQN:define-integral-point-count-N_a,nu(X)}` (`main.tex:347`): `repCountWeighted`.
  - `\label{EQN:define-T_a(n)}` (`main.tex:468`): `shiftedCubicForm`, `localExpSum`.
  - `\label{EQN:define-s_a(K)}` (`main.tex:477`): `truncatedSingularSeries`.
  - `\label{EQN:define-symmetric-separable-w-weight-from-nu}` (`main.tex:483`):
    `tensorSquareWeight`.
  - `\label{EQN:define-approximate-variance}` (`main.tex:488`): `approxVariance`.
  - `\label{EQN:define-F_a-p-adic-density}` (`main.tex:506`): `fiberPadicDensity`.
  - `\label{EQN:define-S^+_0(n;d)}` (`main.tex:522`): `sixCubesLocalSum`.
  - `\label{EQN:define-F_a-real-density}` (`main.tex:851`): `fiberRealDensity`.
  - `\label{EQN:condition-for-very-clean}` (`main.tex:1102`): `IsVeryCleanWeight`.
  - `\label{EQN:condition-for-symmetric}` (`main.tex:1107`): `IsPermSymmetricWeight`.
  - `\label{EQN:define-M_a(K)}` (`main.tex:1207`): `mollifierSum`, `normedLocalExpSum`,
    `squarefullPart`, `cubefullPart`, `nearlySquarefreeSet`, `nearlyCubefullSet`,
    `mollifiedCoeff`, `eulerFactorGamma`, `eulerProductGamma`.
  - `\label{EQN:define-admissible-integers-with-eta-bounded-s_a(K)}` (`main.tex:1722`):
    `smallSingularSeriesSet`.
  - `\label{EQN:define-key-weight-nu^star}` (`main.tex:1908`): `cuspidalWeight`.
  - `\label{SEC:nonnegative-cubes}` (`main.tex:2075`): `nonnegCubesCount`.

## Formalization Notes

None.
-/

public section

open Complex Diophantine Filter Finset Function MeasureTheory PaperLib
open scoped ContDiff Topology

namespace Papers.arxiv_2304_08674

/-! ### 1. Hasse-Exceptional Set and Weighted Representation Counts (§1) -/

/-- The Hasse-exceptional set $\mathcal{E} = \{a \in \mathbb{Z} : a \not\equiv \pm 4 \pmod 9\}
\setminus F_0(\mathbb{Z}^3)$ of locally admissible integers not represented as a sum of three
integer cubes. -/
def hasseExceptionalSet : Set ℤ :=
  {a : ℤ | ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9])} \ Set.range (sumThreeCubes (R := ℤ))

theorem hasseExceptionalSet_def :
    hasseExceptionalSet =
      {a : ℤ | ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9])} \
        Set.range (sumThreeCubes (R := ℤ)) := by rfl

@[simp, grind =]
theorem mem_hasseExceptionalSet_iff {a : ℤ} :
    a ∈ hasseExceptionalSet ↔
      ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) ∧ ¬ ∃ y : Fin 3 → ℤ, sumThreeCubes y = a := by
  simp [hasseExceptionalSet, Set.mem_range]

private lemma zmod_nine_cube_mem (x : ZMod 9) : x ^ 3 = 0 ∨ x ^ 3 = 1 ∨ x ^ 3 = 8 := by
  fin_cases x <;> decide

/-- Local obstruction modulo $9$: no integer $a \equiv \pm 4 \pmod 9$ is a sum of three cubes. -/
theorem not_mem_range_sumThreeCubes_of_modEq_nine {a : ℤ}
    (h : a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) :
    a ∉ Set.range (sumThreeCubes (R := ℤ)) := by
  rintro ⟨y, rfl⟩
  have hcast : ((sumThreeCubes y : ℤ) : ZMod 9) =
      (y 0 : ZMod 9) ^ 3 + (y 1 : ZMod 9) ^ 3 + (y 2 : ZMod 9) ^ 3 := by
    simp [sumThreeCubes_def]
  rcases h with h4 | hm4
  · have hmod : ((sumThreeCubes y : ℤ) : ZMod 9) = (4 : ZMod 9) :=
      (ZMod.intCast_eq_intCast_iff _ _ 9).mpr h4
    rw [hcast] at hmod
    rcases zmod_nine_cube_mem (y 0 : ZMod 9) with h0 | h0 | h0 <;>
      rcases zmod_nine_cube_mem (y 1 : ZMod 9) with h1 | h1 | h1 <;>
      rcases zmod_nine_cube_mem (y 2 : ZMod 9) with h2 | h2 | h2 <;>
      rw [h0, h1, h2] at hmod <;> revert hmod <;> decide
  · have hmod : ((sumThreeCubes y : ℤ) : ZMod 9) = (-4 : ZMod 9) :=
      (ZMod.intCast_eq_intCast_iff _ _ 9).mpr hm4
    rw [hcast] at hmod
    rcases zmod_nine_cube_mem (y 0 : ZMod 9) with h0 | h0 | h0 <;>
      rcases zmod_nine_cube_mem (y 1 : ZMod 9) with h1 | h1 | h1 <;>
      rcases zmod_nine_cube_mem (y 2 : ZMod 9) with h2 | h2 | h2 <;>
      rw [h0, h1, h2] at hmod <;> revert hmod <;> decide

/-- Weighted integral representation count $N_{a, \nu}(X) = \sum_{y \in \mathbb{Z}^3 : F_0(y) = a}
\nu(y / X)$. -/
noncomputable def repCountWeighted (a : ℤ) (ν : (Fin 3 → ℝ) → ℝ) (X : ℝ) : ℝ :=
  ∑' y : Fin 3 → ℤ, if sumThreeCubes y = a then ν (fun i ↦ (y i : ℝ) / X) else 0

theorem repCountWeighted_def (a : ℤ) (ν : (Fin 3 → ℝ) → ℝ) (X : ℝ) :
    repCountWeighted a ν X =
      ∑' y : Fin 3 → ℤ, if sumThreeCubes y = a then ν (fun i ↦ (y i : ℝ) / X) else 0 := by rfl

private lemma weight_div_eq_zero_of_notMem_Icc {ν : (Fin 3 → ℝ) → ℝ} {R X : ℝ}
    (hsupp : ∀ u ∈ tsupport ν, ‖u‖ ≤ R) (hX : 0 < X) {M : ℤ} (hM : R * X ≤ (M : ℝ))
    {y : Fin 3 → ℤ} (hy : y ∉ Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-M) M) :
    ν (fun i ↦ (y i : ℝ) / X) = 0 := by
  by_contra hne
  have hmem : (fun i ↦ (y i : ℝ) / X) ∈ tsupport ν :=
    subset_tsupport ν (Function.mem_support.mpr hne)
  have hnorm := hsupp _ hmem
  apply hy; rw [Fintype.mem_piFinset]; intro i
  have hi : |(y i : ℝ)| / X ≤ R := by
    have := (norm_le_pi_norm (fun j ↦ (y j : ℝ) / X) i).trans hnorm
    rwa [Real.norm_eq_abs, abs_div, abs_of_pos hX] at this
  have hcast := abs_le.mp (((div_le_iff₀ hX).mp hi).trans hM)
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hcast.1, by exact_mod_cast hcast.2⟩

/-- Finite-box reduction of `repCountWeighted` under `IsAnnularSupportBound ν B` and $0 < X$. -/
theorem repCountWeighted_eq_sum_Icc_of_isAnnularSupportBound (a : ℤ) {ν : (Fin 3 → ℝ) → ℝ}
    {B : ℕ} (hB : IsAnnularSupportBound ν B) {X : ℝ} (hX : 0 < X) {M : ℤ}
    (hM : (B : ℝ) * X ≤ (M : ℝ)) :
    repCountWeighted a ν X =
      ∑ y ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.Icc (-M) M),
        if sumThreeCubes y = a then ν (fun i ↦ (y i : ℝ) / X) else 0 := by
  rw [repCountWeighted_def]
  refine tsum_eq_sum fun y hy ↦ ?_
  split_ifs
  · exact weight_div_eq_zero_of_notMem_Icc
      (fun u hu ↦ ((isAnnularSupportBound_iff.mp hB).2 u hu).2) hX hM hy
  · rfl

/-- For any compactly supported $\nu$ and $0 < X$, `repCountWeighted a ν X` reduces to a finite
box $[-M, M]^3$. -/
theorem exists_finset_repCountWeighted_eq_sum {ν : (Fin 3 → ℝ) → ℝ} (hν : HasCompactSupport ν)
    {X : ℝ} (hX : 0 < X) :
    ∃ M : ℤ, 0 ≤ M ∧ ∀ a : ℤ,
      repCountWeighted a ν X =
        ∑ y ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.Icc (-M) M),
          if sumThreeCubes y = a then ν (fun i ↦ (y i : ℝ) / X) else 0 := by
  obtain ⟨R, hR⟩ := hν.isBounded.subset_closedBall (0 : Fin 3 → ℝ)
  set Rpos : ℝ := max R 0
  have hsupp : ∀ u ∈ tsupport ν, ‖u‖ ≤ Rpos := fun u hu ↦ by
    have huR : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hu
    exact huR.trans (le_max_left R 0)
  set M : ℤ := (Nat.ceil (Rpos * X) : ℤ)
  refine ⟨M, Nat.cast_nonneg _, fun a ↦ ?_⟩
  rw [repCountWeighted_def]
  refine tsum_eq_sum fun y hy ↦ ?_
  split_ifs
  · exact weight_div_eq_zero_of_notMem_Icc hsupp hX (by exact_mod_cast Nat.le_ceil _) hy
  · rfl

/-- Support bound on $a$: under `IsAnnularSupportBound ν B` and $0 < X$, `repCountWeighted a ν X`
vanishes whenever $|a| > 3 (B X)^3$. -/
theorem repCountWeighted_eq_zero_of_abs_gt {a : ℤ} {ν : (Fin 3 → ℝ) → ℝ} {B : ℕ}
    (hB : IsAnnularSupportBound ν B) {X : ℝ} (hX : 0 < X)
    (ha : 3 * ((B : ℝ) * X) ^ 3 < |(a : ℝ)|) :
    repCountWeighted a ν X = 0 := by
  rw [repCountWeighted_def]
  refine (tsum_congr fun y ↦ ?_).trans tsum_zero
  split_ifs with hya
  · by_contra hne
    have hmem : (fun i ↦ (y i : ℝ) / X) ∈ tsupport ν :=
      subset_tsupport ν (Function.mem_support.mpr hne)
    have hnorm := ((isAnnularSupportBound_iff.mp hB).2 _ hmem).2
    have hcoord : ∀ i : Fin 3, |(y i : ℝ)| ≤ (B : ℝ) * X := fun i ↦ by
      have hi : |(y i : ℝ)| / X ≤ (B : ℝ) := by
        have := (norm_le_pi_norm (fun j ↦ (y j : ℝ) / X) i).trans hnorm
        rwa [Real.norm_eq_abs, abs_div, abs_of_pos hX] at this
      exact (div_le_iff₀ hX).mp hi
    have hcube : ∀ i : Fin 3, |(y i : ℝ) ^ 3| ≤ ((B : ℝ) * X) ^ 3 := fun i ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 3
    have habs_a : |(a : ℝ)| ≤ 3 * ((B : ℝ) * X) ^ 3 := by
      have hcast : (a : ℝ) = (y 0 : ℝ) ^ 3 + (y 1 : ℝ) ^ 3 + (y 2 : ℝ) ^ 3 := by
        rw [← hya]; simp [sumThreeCubes_def]
      rw [hcast]
      calc
        |(y 0 : ℝ) ^ 3 + (y 1 : ℝ) ^ 3 + (y 2 : ℝ) ^ 3|
          ≤ |(y 0 : ℝ) ^ 3 + (y 1 : ℝ) ^ 3| + |(y 2 : ℝ) ^ 3| := abs_add_le _ _
        _ ≤ |(y 0 : ℝ) ^ 3| + |(y 1 : ℝ) ^ 3| + |(y 2 : ℝ) ^ 3| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ ((B : ℝ) * X) ^ 3 + ((B : ℝ) * X) ^ 3 + ((B : ℝ) * X) ^ 3 :=
            add_le_add (add_le_add (hcube 0) (hcube 1)) (hcube 2)
        _ = 3 * ((B : ℝ) * X) ^ 3 := by ring
    linarith
  · rfl

/-! ### 2. Exponential Sums, Densities, Variance, and Weight Classes (§2) -/

/-- Shifted ternary cubic polynomial $F_a(y) = F_0(y) - a$. -/
def shiftedCubicForm {R : Type*} [CommRing R] (a : R) (y : Fin 3 → R) : R :=
  sumThreeCubes y - a

theorem shiftedCubicForm_def {R : Type*} [CommRing R] (a : R) (y : Fin 3 → R) :
    shiftedCubicForm a y = sumThreeCubes y - a := by rfl

@[simp, grind =]
theorem shiftedCubicForm_zero_left {R : Type*} [CommRing R] (y : Fin 3 → R) :
    shiftedCubicForm (0 : R) y = sumThreeCubes y := by
  simp [shiftedCubicForm_def]

theorem map_shiftedCubicForm {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : R)
    (y : Fin 3 → R) :
    φ (shiftedCubicForm a y) = shiftedCubicForm (φ a) (fun i ↦ φ (y i)) := by
  simp [shiftedCubicForm_def, map_sumThreeCubes]

private noncomputable def localExpSumComplex (a : ℤ) (n : ℕ) : ℂ :=
  ∑ u ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n),
    ∑ y ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range n),
      GaussSum.modAddExp (n : ℤ) ((u : ℤ) * shiftedCubicForm a (fun i ↦ (y i : ℤ)))

/-- Local exponential sum $T_a(n) = \sum_{1 \le u \le n,\, \gcd(u, n) = 1}
\sum_{0 \le y_0, y_1, y_2 < n} e_n(u F_a(y))$, which is always real-valued. -/
noncomputable def localExpSum (a : ℤ) (n : ℕ) : ℝ :=
  (∑ u ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n),
    ∑ y ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range n),
      GaussSum.modAddExp (n : ℤ) ((u : ℤ) * shiftedCubicForm a (fun i ↦ (y i : ℤ)))).re

theorem localExpSum_def (a : ℤ) (n : ℕ) :
    localExpSum a n =
      (∑ u ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n),
        ∑ y ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range n),
          GaussSum.modAddExp (n : ℤ) ((u : ℤ) * shiftedCubicForm a (fun i ↦ (y i : ℤ)))).re := by
  rfl

@[simp, grind =]
theorem localExpSum_zero (a : ℤ) : localExpSum a 0 = 0 := by
  simp [localExpSum_def]

private lemma modAddExp_one_left (k : ℤ) : GaussSum.modAddExp 1 k = 1 := by
  have h0 : k ≡ 0 [ZMOD 1] := Int.modEq_iff_dvd.mpr ⟨-k, by ring⟩
  refine (GaussSum.modAddExp_congr one_ne_zero h0).trans ?_
  simp [GaussSum.modAddExp_def]

@[simp, grind =]
theorem localExpSum_one (a : ℤ) : localExpSum a 1 = 1 := by
  have h1 : (Finset.Icc 1 1).filter (Nat.Coprime · 1) = {1} := by decide
  have hpi : (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range 1) = {0} := by
    ext y
    simp only [Fintype.mem_piFinset, mem_range, Nat.lt_one_iff, Finset.mem_singleton]
    exact funext_iff.symm
  rw [localExpSum_def, h1, hpi]
  simp [modAddExp_one_left]

private lemma conj_modAddExp (m x : ℤ) :
    starRingEnd ℂ (GaussSum.modAddExp m x) = GaussSum.modAddExp m (-x) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [GaussSum.modAddExp_zero_left]
  · rw [GaussSum.modAddExp_def, GaussSum.modAddExp_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal, map_ofNat]

private lemma localExpSumComplex_conj (a : ℤ) (n : ℕ) :
    starRingEnd ℂ (localExpSumComplex a n) = localExpSumComplex a n := by
  rcases n with _ | _ | m
  · simp [localExpSumComplex]
  · have h1 : (Finset.Icc 1 1).filter (Nat.Coprime · 1) = {1} := by decide
    have hpi : (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range 1) = {0} := by
      ext y
      simp only [Fintype.mem_piFinset, mem_range, Nat.lt_one_iff, Finset.mem_singleton]
      exact funext_iff.symm
    rw [localExpSumComplex, h1, hpi]
    simp [modAddExp_one_left]
  · set N := m + 2
    have hN0 : (N : ℤ) ≠ 0 := by positivity
    rw [localExpSumComplex, map_sum]
    refine Finset.sum_nbij (fun u ↦ N - u) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [mem_filter, mem_Icc] at hu ⊢
      have hun : u ≠ N := by
        rintro rfl; have := hu.2; rw [Nat.coprime_self] at this; omega
      have hu_lt : u < N := lt_of_le_of_ne hu.1.2 hun
      exact ⟨⟨by omega, by omega⟩, (Nat.coprime_self_sub_left hu_lt.le).mpr hu.2⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [mem_coe, mem_filter, mem_Icc] at hu₁ hu₂
      dsimp only at heq; omega
    · intro v hv
      simp only [mem_coe, mem_filter, mem_Icc] at hv
      have hvn : v ≠ N := by
        rintro rfl; have := hv.2; rw [Nat.coprime_self] at this; omega
      have hv_lt : v < N := lt_of_le_of_ne hv.1.2 hvn
      refine ⟨N - v, ?_, by dsimp only; omega⟩
      simp only [mem_coe, mem_filter, mem_Icc]
      exact ⟨⟨by omega, by omega⟩, (Nat.coprime_self_sub_left hv_lt.le).mpr hv.2⟩
    · intro u hu
      simp only [mem_filter, mem_Icc] at hu
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [conj_modAddExp]
      refine GaussSum.modAddExp_congr hN0 ?_
      rw [Nat.cast_sub hu.1.2, Int.modEq_iff_dvd]
      exact ⟨shiftedCubicForm a (fun i ↦ (y i : ℤ)), by ring⟩

/-- The complex exponential sum defining `localExpSum` has zero imaginary part, so
`(localExpSum a n : ℂ)` equals the unprojected complex sum. -/
theorem coe_localExpSum (a : ℤ) (n : ℕ) :
    (localExpSum a n : ℂ) =
      ∑ u ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n),
        ∑ y ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range n),
          GaussSum.modAddExp (n : ℤ) ((u : ℤ) * shiftedCubicForm a (fun i ↦ (y i : ℤ))) := by
  change ((localExpSumComplex a n).re : ℂ) = localExpSumComplex a n
  have him : (localExpSumComplex a n).im = 0 :=
    Complex.conj_eq_iff_im.mp (localExpSumComplex_conj a n)
  calc ((localExpSumComplex a n).re : ℂ)
      = (localExpSumComplex a n).re + (localExpSumComplex a n).im * I := by simp [him]
    _ = localExpSumComplex a n := Complex.re_add_im _

/-- Factorization of `(localExpSum a n : ℂ)` in terms of univariate cubic exponential sums
`GaussSum.cubicExpSum`: $(T_a(n) : \mathbb{C}) = \sum_{\gcd(u, n) = 1} e_n(-u a) S(u; n)^3$. -/
theorem localExpSum_eq_sum_cubicExpSum (a : ℤ) (n : ℕ) :
    (localExpSum a n : ℂ) =
      ∑ u ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n),
        GaussSum.modAddExp (n : ℤ) (-(u : ℤ) * a) * GaussSum.cubicExpSum (u : ℤ) n ^ 3 := by
  rw [coe_localExpSum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hterm : ∀ y : Fin 3 → ℕ,
      GaussSum.modAddExp (n : ℤ) ((u : ℤ) * shiftedCubicForm a (fun i ↦ (y i : ℤ))) =
        GaussSum.modAddExp (n : ℤ) (-(u : ℤ) * a) *
          ∏ i : Fin 3, GaussSum.modAddExp (n : ℤ) ((u : ℤ) * (y i : ℤ) ^ 3) := by
    intro y
    rw [Fin.prod_univ_three, ← GaussSum.modAddExp_add, ← GaussSum.modAddExp_add,
      ← GaussSum.modAddExp_add]
    congr 1
    simp only [shiftedCubicForm_def, sumThreeCubes_def]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [← Finset.prod_univ_sum (t := fun _ : Fin 3 ↦ Finset.range n)
      (f := fun _ k ↦ GaussSum.modAddExp (n : ℤ) ((u : ℤ) * (k : ℤ) ^ 3)),
    Fin.prod_univ_three, ← GaussSum.cubicExpSum_def]
  ring

/-- Representation of `(localExpSum a n : ℂ)` as a sum over `(ZMod n)ˣ` and `Fin 3 → ZMod n` when
$n \ne 0$. -/
theorem localExpSum_eq_sum_zmod (a : ℤ) (n : ℕ) [NeZero n] :
    (localExpSum a n : ℂ) =
      ∑ u : (ZMod n)ˣ, ∑ y : Fin 3 → ZMod n,
        ZMod.stdAddChar ((u : ZMod n) * shiftedCubicForm (a : ZMod n) y) := by
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)) with rfl | hn2
  · rw [localExpSum_one, Fintype.sum_unique, Fintype.sum_unique]
    have hz : ((default : (ZMod 1)ˣ) : ZMod 1) * shiftedCubicForm (a : ZMod 1) default = 0 :=
      Subsingleton.elim _ _
    rw [hz, AddChar.map_zero_eq_one]
    norm_num
  · let _ : Fact (1 < n) := ⟨hn2⟩
    rw [localExpSum_eq_sum_cubicExpSum]
    have hinner : ∀ u : (ZMod n)ˣ,
        (∑ y : Fin 3 → ZMod n,
          ZMod.stdAddChar ((u : ZMod n) * shiftedCubicForm (a : ZMod n) y)) =
          ZMod.stdAddChar (-((u : ZMod n) * (a : ZMod n))) *
            (∑ x : ZMod n, ZMod.stdAddChar ((u : ZMod n) * x ^ 3)) ^ 3 := by
      intro u
      have hterm : ∀ y : Fin 3 → ZMod n,
          ZMod.stdAddChar ((u : ZMod n) * shiftedCubicForm (a : ZMod n) y) =
            ZMod.stdAddChar (-((u : ZMod n) * (a : ZMod n))) *
              ∏ i : Fin 3, ZMod.stdAddChar ((u : ZMod n) * y i ^ 3) := by
        intro y
        rw [Fin.prod_univ_three, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
          ← AddChar.map_add_eq_mul]
        congr 1
        simp only [shiftedCubicForm_def, sumThreeCubes_def]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [← Fintype.prod_sum
          (f := fun _ : Fin 3 ↦ fun x : ZMod n ↦ ZMod.stdAddChar ((u : ZMod n) * x ^ 3)),
        Fin.prod_univ_three]
      ring
    simp_rw [hinner]
    refine Finset.sum_bij (fun u hu ↦ ZMod.unitOfCoprime u (Finset.mem_filter.mp hu).2)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [mem_filter, mem_Icc] at hu₁ hu₂
      have hu₁_lt : u₁ < n := lt_of_le_of_ne hu₁.1.2 fun h ↦ by
        subst h; rw [Nat.coprime_self] at hu₁; omega
      have hu₂_lt : u₂ < n := lt_of_le_of_ne hu₂.1.2 fun h ↦ by
        subst h; rw [Nat.coprime_self] at hu₂; omega
      have hcoe : (u₁ : ZMod n) = (u₂ : ZMod n) := by
        simpa using congrArg (fun v : (ZMod n)ˣ ↦ (v : ZMod n)) heq
      rw [← ZMod.val_natCast_of_lt hu₁_lt, ← ZMod.val_natCast_of_lt hu₂_lt, hcoe]
    · intro v _
      set u := (v : ZMod n).val
      have hu_lt : u < n := ZMod.val_lt (v : ZMod n)
      have hu_cop : Nat.Coprime u n := ZMod.val_coe_unit_coprime v
      have hu_pos : 1 ≤ u := by
        by_contra h0
        have hu0 : (v : ZMod n).val = 0 := by omega
        have hv0 : (v : ZMod n) = 0 := by
          rw [← ZMod.natCast_zmod_val (v : ZMod n), hu0, Nat.cast_zero]
        exact v.ne_zero hv0
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu_pos, hu_lt.le⟩, hu_cop⟩, ?_⟩
      exact Units.ext (ZMod.natCast_zmod_val (v : ZMod n))
    · intro u _
      have hmod := GaussSum.modAddExp_natCast_eq_stdAddChar n (-(u : ℤ) * a)
      have hcub := GaussSum.cubicExpSum_eq_sum_zmod (u : ℤ) n
      simp only [ZMod.coe_unitOfCoprime, Int.cast_neg, Int.cast_mul, Int.cast_natCast,
        neg_mul] at hmod hcub ⊢
      rw [hmod, hcub]

/-- Congruence invariance $T_{a_1}(n) = T_{a_2}(n)$ when $a_1 \equiv a_2 \pmod n$. -/
theorem localExpSum_congr {a₁ a₂ : ℤ} {n : ℕ} (h : a₁ ≡ a₂ [ZMOD n]) :
    localExpSum a₁ n = localExpSum a₂ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · apply Complex.ofReal_injective
    rw [localExpSum_eq_sum_cubicExpSum, localExpSum_eq_sum_cubicExpSum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 1
    refine GaussSum.modAddExp_congr (by positivity) ?_
    exact (Int.ModEq.refl (-(u : ℤ))).mul h

/-- Trivial upper bound $|T_a(n)| \le n^4$. -/
theorem abs_localExpSum_le (a : ℤ) (n : ℕ) : |localExpSum a n| ≤ (n : ℝ) ^ 4 := by
  have hnorm : |localExpSum a n| = ‖(localExpSum a n : ℂ)‖ := (Complex.norm_real _).symm
  rw [hnorm, localExpSum_eq_sum_cubicExpSum]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ u ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n),
        ‖GaussSum.modAddExp (n : ℤ) (-(u : ℤ) * a) * GaussSum.cubicExpSum (u : ℤ) n ^ 3‖
      ≤ ∑ _u ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), (n : ℝ) ^ 3 := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        rw [norm_mul, GaussSum.norm_modAddExp, one_mul, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (GaussSum.norm_cubicExpSum_le (u : ℤ) n) 3
    _ ≤ (n : ℝ) * (n : ℝ) ^ 3 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcard : ((Finset.Icc 1 n).filter (Nat.Coprime · n)).card ≤ n :=
          (Finset.card_filter_le _ _).trans (by simp)
        exact_mod_cast hcard
    _ = (n : ℝ) ^ 4 := by ring

/-- Normalized local exponential sum $T^\natural_a(n) = n^{-2} T_a(n)$. -/
noncomputable def normedLocalExpSum (a : ℤ) (n : ℕ) : ℝ :=
  ((n : ℝ) ^ 2)⁻¹ * localExpSum a n

theorem normedLocalExpSum_def (a : ℤ) (n : ℕ) :
    normedLocalExpSum a n = ((n : ℝ) ^ 2)⁻¹ * localExpSum a n := by rfl

@[simp, grind =]
theorem normedLocalExpSum_zero (a : ℤ) : normedLocalExpSum a 0 = 0 := by
  simp [normedLocalExpSum_def]

@[simp, grind =]
theorem normedLocalExpSum_one (a : ℤ) : normedLocalExpSum a 1 = 1 := by
  simp [normedLocalExpSum_def]

theorem normedLocalExpSum_congr {a₁ a₂ : ℤ} {n : ℕ} (h : a₁ ≡ a₂ [ZMOD n]) :
    normedLocalExpSum a₁ n = normedLocalExpSum a₂ n := by
  rw [normedLocalExpSum_def, normedLocalExpSum_def, localExpSum_congr h]

theorem abs_normedLocalExpSum_le (a : ℤ) (n : ℕ) : |normedLocalExpSum a n| ≤ (n : ℝ) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [normedLocalExpSum_def, abs_mul, abs_of_pos (by positivity)]
    calc
      ((n : ℝ) ^ 2)⁻¹ * |localExpSum a n|
        ≤ ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_left (abs_localExpSum_le a n) (by positivity)
      _ = (n : ℝ) ^ 2 := by
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          field_simp

/-- Truncated singular series $s_a(K) = \sum_{1 \le n \le K} n^{-3} T_a(n)$. -/
noncomputable def truncatedSingularSeries (a : ℤ) (K : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 K, ((n : ℝ) ^ 3)⁻¹ * localExpSum a n

theorem truncatedSingularSeries_def (a : ℤ) (K : ℕ) :
    truncatedSingularSeries a K =
      ∑ n ∈ Finset.Icc 1 K, ((n : ℝ) ^ 3)⁻¹ * localExpSum a n := by rfl

@[simp, grind =]
theorem truncatedSingularSeries_zero (a : ℤ) : truncatedSingularSeries a 0 = 0 := by
  simp [truncatedSingularSeries_def]

@[simp, grind =]
theorem truncatedSingularSeries_one (a : ℤ) : truncatedSingularSeries a 1 = 1 := by
  simp [truncatedSingularSeries_def]

/-- Separable tensor-square weight $\nu^{\otimes 2}(x) = \nu(y) \nu(z)$ on $\mathbb{R}^6$. -/
def tensorSquareWeight (ν : (Fin 3 → ℝ) → ℝ) (x : Fin 6 → ℝ) : ℝ :=
  ν (firstThree x) * ν (lastThree x)

theorem tensorSquareWeight_def (ν : (Fin 3 → ℝ) → ℝ) :
    tensorSquareWeight ν = fun x ↦ ν (firstThree x) * ν (lastThree x) := by rfl

@[simp, grind =]
theorem tensorSquareWeight_apply (ν : (Fin 3 → ℝ) → ℝ) (x : Fin 6 → ℝ) :
    tensorSquareWeight ν x = ν (firstThree x) * ν (lastThree x) := by rfl

/-- Smoothness preservation for `tensorSquareWeight`. -/
theorem contDiff_tensorSquareWeight {n : WithTop ℕ∞} {ν : (Fin 3 → ℝ) → ℝ}
    (hν : ContDiff ℝ n ν) :
    ContDiff ℝ n (tensorSquareWeight ν) := by
  have hf : ContDiff ℝ n (firstThree (α := ℝ)) := contDiff_pi.mpr fun i ↦ by
    simpa only [firstThree_apply] using contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) (Fin.castAdd 3 i)
  have hl : ContDiff ℝ n (lastThree (α := ℝ)) := contDiff_pi.mpr fun i ↦ by
    simpa only [lastThree_apply] using contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) (i.addNat 3)
  exact (hν.comp hf).mul (hν.comp hl)

/-- Topological support inclusion $\mathrm{Supp}(\nu^{\otimes 2}) \subseteq
\{x \mid \pi_1(x) \in \mathrm{Supp}(\nu) \text{ and } \pi_2(x) \in \mathrm{Supp}(\nu)\}$. -/
theorem tsupport_tensorSquareWeight_subset (ν : (Fin 3 → ℝ) → ℝ) :
    tsupport (tensorSquareWeight ν) ⊆
      {x : Fin 6 → ℝ | firstThree x ∈ tsupport ν ∧ lastThree x ∈ tsupport ν} := by
  have hclosed : IsClosed {x : Fin 6 → ℝ |
      firstThree x ∈ tsupport ν ∧ lastThree x ∈ tsupport ν} := by
    have hc1 : Continuous (firstThree (α := ℝ)) := continuous_pi fun i ↦ by
      simpa only [firstThree_apply] using continuous_apply (Fin.castAdd 3 i)
    have hc2 : Continuous (lastThree (α := ℝ)) := continuous_pi fun i ↦ by
      simpa only [lastThree_apply] using continuous_apply (i.addNat 3)
    exact ((isClosed_tsupport ν).preimage hc1).inter ((isClosed_tsupport ν).preimage hc2)
  refine closure_minimal ?_ hclosed
  intro x hx
  simp only [Function.mem_support, tensorSquareWeight_apply] at hx
  exact ⟨subset_tsupport ν (Function.mem_support.mpr (left_ne_zero_of_mul hx)),
    subset_tsupport ν (Function.mem_support.mpr (right_ne_zero_of_mul hx))⟩

/-- Compact support preservation for `tensorSquareWeight`. -/
theorem hasCompactSupport_tensorSquareWeight {ν : (Fin 3 → ℝ) → ℝ} (hν : HasCompactSupport ν) :
    HasCompactSupport (tensorSquareWeight ν) := by
  let homeo : (Fin 3 → ℝ) × (Fin 3 → ℝ) ≃ₜ (Fin 6 → ℝ) :=
    { toFun := fun p ↦ appendThree p.1 p.2
      invFun := fun x ↦ (firstThree x, lastThree x)
      left_inv := fun p ↦ by simp
      right_inv := appendThree_firstThree_lastThree
      continuous_toFun := continuous_pi fun r ↦
        Fin.addCases (m := 3) (n := 3) (motive := fun r ↦ Continuous fun p :
          (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ appendThree p.1 p.2 r)
          (fun i ↦ by
            simp only [appendThree_castAdd]; exact (continuous_apply i).comp continuous_fst)
          (fun k ↦ by
            simp only [Fin.natAdd_eq_addNat, appendThree_addNat]
            exact (continuous_apply k).comp continuous_snd) r
      continuous_invFun := Continuous.prodMk
        (continuous_pi fun i ↦ by
          simpa only [firstThree_apply] using continuous_apply (Fin.castAdd 3 i))
        (continuous_pi fun k ↦ by
          simpa only [lastThree_apply] using continuous_apply (k.addNat 3)) }
  have hK : IsCompact (homeo '' (tsupport ν ×ˢ tsupport ν)) :=
    (hν.prod hν).image homeo.continuous
  refine HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ ?_
  have hmem := tsupport_tensorSquareWeight_subset ν (subset_tsupport _ hx)
  exact ⟨(firstThree x, lastThree x), hmem, appendThree_firstThree_lastThree x⟩

private lemma multiPartialDeriv_tensorSquareWeight (α : Fin 6 → ℕ) (ν : (Fin 3 → ℝ) → ℝ)
    (x : Fin 6 → ℝ) :
    multiPartialDeriv α (tensorSquareWeight ν) x =
      multiPartialDeriv (firstThree α) ν (firstThree x) *
        multiPartialDeriv (lastThree α) ν (lastThree x) := by
  let prodW (g h : (Fin 3 → ℝ) → ℝ) : (Fin 6 → ℝ) → ℝ :=
    fun z ↦ g (firstThree z) * h (lastThree z)
  have hcast : ∀ (i : Fin 3) (m : ℕ) (g h : (Fin 3 → ℝ) → ℝ),
      iteratedPartialDeriv (Fin.castAdd 3 i) m (prodW g h) =
        prodW (iteratedPartialDeriv i m g) h := by
    intro i m
    induction m with
    | zero => intro g h; simp
    | succ m ih =>
      intro g h
      rw [iteratedPartialDeriv_succ, ih, iteratedPartialDeriv_succ]
      ext z
      have hupd1 : ∀ t : ℝ, firstThree (Function.update z (Fin.castAdd 3 i) t) =
          Function.update (firstThree z) i t := by
        intro t; ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Function.update_of_ne (Fin.castAdd_injective 3 3 |>.ne hji),
            Function.update_of_ne hji]
      have hupd2 : ∀ t : ℝ, lastThree (Function.update z (Fin.castAdd 3 i) t) = lastThree z := by
        intro t; ext k
        have hne : k.addNat 3 ≠ Fin.castAdd 3 i := fun heq ↦ by
          have hv := congrArg Fin.val heq
          simp only [Fin.val_addNat, Fin.val_castAdd] at hv; omega
        simp [Function.update_of_ne hne]
      simp only [prodW, partialDerivCoord_apply, hupd1, hupd2, firstThree_apply]
      exact deriv_mul_const_field _
  have hnat : ∀ (k : Fin 3) (m : ℕ) (g h : (Fin 3 → ℝ) → ℝ),
      iteratedPartialDeriv (k.addNat 3) m (prodW g h) =
        prodW g (iteratedPartialDeriv k m h) := by
    intro k m
    induction m with
    | zero => intro g h; simp
    | succ m ih =>
      intro g h
      rw [iteratedPartialDeriv_succ, ih, iteratedPartialDeriv_succ]
      ext z
      have hupd1 : ∀ t : ℝ, firstThree (Function.update z (k.addNat 3) t) =
          firstThree z := by
        intro t; ext i
        have hne : Fin.castAdd 3 i ≠ k.addNat 3 := fun heq ↦ by
          have hv := congrArg Fin.val heq
          simp only [Fin.val_addNat, Fin.val_castAdd] at hv; omega
        simp [Function.update_of_ne hne]
      have hupd2 : ∀ t : ℝ, lastThree (Function.update z (k.addNat 3) t) =
          Function.update (lastThree z) k t := by
        intro t; ext j
        by_cases hjk : j = k
        · subst hjk; simp
        · have hjk' : j.addNat 3 ≠ k.addNat 3 := fun heq ↦ hjk <| Fin.ext <| by
            have hv := congrArg Fin.val heq; simp only [Fin.val_addNat] at hv; omega
          simp [Function.update_of_ne hjk', Function.update_of_ne hjk]
      simp only [prodW, partialDerivCoord_apply, hupd1, hupd2, lastThree_apply]
      exact deriv_const_mul_field _
  have hlist6 : List.ofFn (id : Fin 6 → Fin 6) =
      [Fin.castAdd 3 0, Fin.castAdd 3 1, Fin.castAdd 3 2,
       (0 : Fin 3).addNat 3, (1 : Fin 3).addNat 3, (2 : Fin 3).addNat 3] := by decide
  have hlist3 : List.ofFn (id : Fin 3 → Fin 3) = [0, 1, 2] := by decide
  change multiPartialDeriv α (prodW ν ν) x = _
  rw [multiPartialDeriv_def, multiPartialDeriv_def, multiPartialDeriv_def, hlist6, hlist3]
  simp only [List.foldr_cons, List.foldr_nil, hnat, hcast, firstThree_apply, lastThree_apply,
    prodW]

/-- Submultiplicativity $\|\nu^{\otimes 2}\|_{k, \infty} \le \|\nu\|_{k, \infty}^2$ for
$\nu \in C^\infty_c(\mathbb{R}^3)$. -/
theorem sobolevSupNorm_tensorSquareWeight_le (k : ℕ) {ν : (Fin 3 → ℝ) → ℝ}
    (hν : ContDiff ℝ ∞ ν) (hsupp : HasCompactSupport ν) :
    sobolevSupNorm k (tensorSquareWeight ν) ≤ sobolevSupNorm k ν ^ 2 := by
  rw [sobolevSupNorm_def]
  refine Finset.sup'_le _ _ fun α hα ↦ ?_
  have hsum : (∑ i : Fin 3, firstThree α i) + ∑ i : Fin 3, lastThree α i = ∑ r : Fin 6, α r := by
    simp only [firstThree_apply, lastThree_apply, ← Fin.natAdd_eq_addNat]
    exact (Fin.sum_univ_add (a := 3) (b := 3) α).symm
  have hα_le : ∑ r : Fin 6, α r ≤ k := mem_multiIndicesLe_iff.mp hα
  have hα1 : ∑ i : Fin 3, firstThree α i ≤ k := by omega
  have hα2 : ∑ i : Fin 3, lastThree α i ≤ k := by omega
  refine Real.sSup_le ?_ (sq_nonneg _)
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [multiPartialDeriv_tensorSquareWeight, abs_mul, sq]
  exact mul_le_mul
    (abs_multiPartialDeriv_le_sobolevSupNorm hα1 hν hsupp (firstThree x))
    (abs_multiPartialDeriv_le_sobolevSupNorm hα2 hν hsupp (lastThree x))
    (abs_nonneg _) (sobolevSupNorm_nonneg k ν)

/-- Annular support bound monotonicity $B(\nu^{\otimes 2}) \le B(\nu)$ when
$\nu \in C_c(\mathbb{R}^3)$ and $0 \notin \mathrm{Supp}(\nu)$. -/
theorem annularSupportBound_tensorSquareWeight_le {ν : (Fin 3 → ℝ) → ℝ}
    (hsupp : HasCompactSupport ν) (h0 : (0 : Fin 3 → ℝ) ∉ tsupport ν) :
    annularSupportBound (tensorSquareWeight ν) ≤ annularSupportBound ν := by
  have hB := isAnnularSupportBound_iff.mp (isAnnularSupportBound_annularSupportBound hsupp h0)
  refine annularSupportBound_le_of_isAnnularSupportBound
    (isAnnularSupportBound_iff.mpr ⟨hB.1, fun x hx ↦ ?_⟩)
  obtain ⟨hx1, hx2⟩ := tsupport_tensorSquareWeight_subset ν hx
  refine ⟨?_, ?_⟩
  · refine (hB.2 _ hx1).1.trans ?_
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ ?_
    simpa only [firstThree_apply] using norm_le_pi_norm x (Fin.castAdd 3 i)
  · refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun r ↦ ?_
    refine Fin.addCases (m := 3) (n := 3)
      (motive := fun r ↦ ‖x r‖ ≤ (annularSupportBound ν : ℝ)) ?_ ?_ r
    · intro i
      exact (show ‖x (Fin.castAdd 3 i)‖ ≤ ‖firstThree x‖ by
        simpa only [firstThree_apply] using norm_le_pi_norm (firstThree x) i).trans (hB.2 _ hx1).2
    · intro k
      simp only [Fin.natAdd_eq_addNat]
      exact (show ‖x (k.addNat 3)‖ ≤ ‖lastThree x‖ by
        simpa only [lastThree_apply] using norm_le_pi_norm (lastThree x) k).trans (hB.2 _ hx2).2

/-- If $\nu$ is clean on $\mathbb{R}^3$, then $\nu^{\otimes 2}$ is clean on $\mathbb{R}^6$. -/
theorem IsCleanWeight.tensorSquareWeight {ν : (Fin 3 → ℝ) → ℝ} (hν : IsCleanWeight ν) :
    IsCleanWeight (tensorSquareWeight ν) := by
  rw [isCleanWeight_iff, Set.disjoint_left]
  intro x hx hprod
  obtain ⟨hx1, hx2⟩ := tsupport_tensorSquareWeight_subset ν hx
  change ∏ r : Fin 6, x r = 0 at hprod
  rw [Fin.prod_univ_add (a := 3) (b := 3)] at hprod
  rcases mul_eq_zero.mp hprod with hp1 | hp2
  · exact Set.disjoint_left.mp (isCleanWeight_iff.mp hν) hx1
      (by change ∏ i : Fin 3, firstThree x i = 0; simpa only [firstThree_apply] using hp1)
  · exact Set.disjoint_left.mp (isCleanWeight_iff.mp hν) hx2 (by
      change ∏ i : Fin 3, lastThree x i = 0
      simpa only [lastThree_apply, ← Fin.natAdd_eq_addNat] using hp2)

/-- Fiber archimedean density
$\sigma_{\infty, a, \nu}(X) = \lim_{\varepsilon \to 0^+} (2\varepsilon)^{-1} X^{-3}
\int_{|F_a(y)/X^3| \le \varepsilon} \nu(y / X)\,dy$. -/
noncomputable def fiberRealDensity (a : ℝ) (ν : (Fin 3 → ℝ) → ℝ) (X : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε ↦
    (2 * ε)⁻¹ * (X ^ 3)⁻¹ *
      ∫ y in {y : Fin 3 → ℝ | |(sumThreeCubes y - a) / X ^ 3| ≤ ε}, ν (fun i ↦ y i / X)

theorem fiberRealDensity_def (a : ℝ) (ν : (Fin 3 → ℝ) → ℝ) (X : ℝ) :
    fiberRealDensity a ν X =
      limUnder (𝓝[>] (0 : ℝ)) fun ε ↦
        (2 * ε)⁻¹ * (X ^ 3)⁻¹ *
          ∫ y in {y : Fin 3 → ℝ | |(sumThreeCubes y - a) / X ^ 3| ≤ ε},
            ν (fun i ↦ y i / X) := by rfl

/-- $K$-approximate variance $\mathrm{Var}(X, K; d) = \sum_{a \in d\mathbb{Z}}
[N_{a, \nu}(X) - s_a(K) \sigma_{\infty, a, \nu}(X)]^2$. -/
noncomputable def approxVariance (ν : (Fin 3 → ℝ) → ℝ) (X K d : ℕ) : ℝ :=
  ∑' a : ℤ,
    if (d : ℤ) ∣ a then
      (repCountWeighted a ν (X : ℝ) -
        truncatedSingularSeries a K * fiberRealDensity (a : ℝ) ν (X : ℝ)) ^ 2
    else 0

theorem approxVariance_def (ν : (Fin 3 → ℝ) → ℝ) (X K d : ℕ) :
    approxVariance ν X K d =
      ∑' a : ℤ,
        if (d : ℤ) ∣ a then
          (repCountWeighted a ν (X : ℝ) -
            truncatedSingularSeries a K * fiberRealDensity (a : ℝ) ν (X : ℝ)) ^ 2
        else 0 := by rfl

@[simp, grind =]
theorem approxVariance_one (ν : (Fin 3 → ℝ) → ℝ) (X K : ℕ) :
    approxVariance ν X K 1 =
      ∑' a : ℤ,
        (repCountWeighted a ν (X : ℝ) -
          truncatedSingularSeries a K * fiberRealDensity (a : ℝ) ν (X : ℝ)) ^ 2 := by
  simp [approxVariance_def]

/-- For $1 \le d$, `approxVariance ν X K d` reindexes cleanly over $m \in \mathbb{Z}$ via
$a = d m$. -/
theorem approxVariance_eq_tsum_mul (ν : (Fin 3 → ℝ) → ℝ) (X K : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    approxVariance ν X K d =
      ∑' m : ℤ,
        (repCountWeighted ((d : ℤ) * m) ν (X : ℝ) -
          truncatedSingularSeries ((d : ℤ) * m) K *
            fiberRealDensity (((d : ℤ) * m : ℤ) : ℝ) ν (X : ℝ)) ^ 2 := by
  have hd0 : (d : ℤ) ≠ 0 := by positivity
  have hinj : Function.Injective (fun m : ℤ ↦ (d : ℤ) * m) := mul_right_injective₀ hd0
  rw [approxVariance_def, ← hinj.tsum_eq]
  · simp [dvd_mul_right]
  · intro a ha
    rw [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at ha
    obtain ⟨m, rfl⟩ := ha.1
    exact ⟨m, rfl⟩

/-- Fiber $p$-adic density $\sigma_{p, a} = \lim_{l \to \infty} p^{-2l}
\#\{y \in (\mathbb{Z}/p^l\mathbb{Z})^3 : F_a(y) = 0\}$. -/
noncomputable def fiberPadicDensity (p : ℕ) (a : ℤ) : ℝ :=
  limUnder atTop fun l : ℕ ↦
    ((p : ℝ) ^ (2 * l))⁻¹ *
      (Nat.card {y : Fin 3 → ZMod (p ^ l) // shiftedCubicForm (a : ZMod (p ^ l)) y = 0} : ℝ)

theorem fiberPadicDensity_def (p : ℕ) (a : ℤ) :
    fiberPadicDensity p a =
      limUnder atTop fun l : ℕ ↦
        ((p : ℝ) ^ (2 * l))⁻¹ *
          (Nat.card {y : Fin 3 → ZMod (p ^ l) //
            shiftedCubicForm (a : ZMod (p ^ l)) y = 0} : ℝ) := by rfl

/-- Finite `Finset.filter` representation of `fiberPadicDensity` when $p \ne 0$. -/
theorem fiberPadicDensity_eq_limUnder_finset_card (p : ℕ) [NeZero p] (a : ℤ) :
    fiberPadicDensity p a =
      limUnder atTop fun l : ℕ ↦
        ((p : ℝ) ^ (2 * l))⁻¹ *
          ((Finset.univ.filter fun y : Fin 3 → ZMod (p ^ l) ↦
            shiftedCubicForm (a : ZMod (p ^ l)) y = 0).card : ℝ) := by
  rw [fiberPadicDensity_def]
  congr 1
  ext l
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private noncomputable def sixCubesLocalSumComplex (n d : ℕ) : ℂ :=
  ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ Nat.lcm m d = n),
    ∑ u ∈ (Finset.Icc 1 m).filter (Nat.Coprime · m),
      ∑ x ∈ (Fintype.piFinset fun _ : Fin 6 ↦ Finset.range n).filter
          (fun x ↦ (d : ℤ) ∣ sumThreeCubes (firstThree fun i ↦ (x i : ℤ)) ∧
            (d : ℤ) ∣ sumThreeCubes (lastThree fun i ↦ (x i : ℤ))),
        GaussSum.modAddExp (m : ℤ) ((u : ℤ) * sixCubesForm (fun i ↦ (x i : ℤ)))

/-- Six-cubes complete local exponential sum $S^+_{\mathbf{0}}(n; d) =
\sum_{m \ge 1 : \mathrm{lcm}(m, d) = n} \sum_{u \in (\mathbb{Z}/m\mathbb{Z})^\times}
\sum_{x \in (\mathbb{Z}/n\mathbb{Z})^6 : d \mid F_0(y), F_0(z)} e_m(u F(x))$. -/
noncomputable def sixCubesLocalSum (n d : ℕ) : ℝ :=
  (∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ Nat.lcm m d = n),
    ∑ u ∈ (Finset.Icc 1 m).filter (Nat.Coprime · m),
      ∑ x ∈ (Fintype.piFinset fun _ : Fin 6 ↦ Finset.range n).filter
          (fun x ↦ (d : ℤ) ∣ sumThreeCubes (firstThree fun i ↦ (x i : ℤ)) ∧
            (d : ℤ) ∣ sumThreeCubes (lastThree fun i ↦ (x i : ℤ))),
        GaussSum.modAddExp (m : ℤ) ((u : ℤ) * sixCubesForm (fun i ↦ (x i : ℤ)))).re

theorem sixCubesLocalSum_def (n d : ℕ) :
    sixCubesLocalSum n d =
      (∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ Nat.lcm m d = n),
        ∑ u ∈ (Finset.Icc 1 m).filter (Nat.Coprime · m),
          ∑ x ∈ (Fintype.piFinset fun _ : Fin 6 ↦ Finset.range n).filter
              (fun x ↦ (d : ℤ) ∣ sumThreeCubes (firstThree fun i ↦ (x i : ℤ)) ∧
                (d : ℤ) ∣ sumThreeCubes (lastThree fun i ↦ (x i : ℤ))),
            GaussSum.modAddExp (m : ℤ) ((u : ℤ) * sixCubesForm (fun i ↦ (x i : ℤ)))).re := by
  rfl

@[simp, grind =]
theorem sixCubesLocalSum_zero_left (d : ℕ) : sixCubesLocalSum 0 d = 0 := by
  simp [sixCubesLocalSum_def]

@[simp, grind =]
theorem sixCubesLocalSum_zero_right (n : ℕ) : sixCubesLocalSum n 0 = 0 := by
  have hempty : (Finset.Icc 1 n).filter (fun m ↦ Nat.lcm m 0 = n) = ∅ := by
    ext m
    simp only [mem_filter, mem_Icc, Nat.lcm_zero_right, notMem_empty, iff_false, not_and]
    omega
  rw [sixCubesLocalSum_def, hempty]; simp

/-- Vanishing $S^+_{\mathbf{0}}(n; d) = 0$ whenever $d \nmid n$. -/
theorem sixCubesLocalSum_eq_zero_of_not_dvd {n d : ℕ} (hd : ¬ d ∣ n) :
    sixCubesLocalSum n d = 0 := by
  have hempty : (Finset.Icc 1 n).filter (fun m ↦ Nat.lcm m d = n) = ∅ := by
    ext m
    simp only [mem_filter, notMem_empty, iff_false, not_and]
    intro _ hlcm
    exact hd (hlcm ▸ Nat.dvd_lcm_right m d)
  rw [sixCubesLocalSum_def, hempty]; simp

private lemma sixCubesLocalSumComplex_eq_sum_normSq (n d : ℕ) :
    sixCubesLocalSumComplex n d =
      ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ Nat.lcm m d = n),
        ∑ u ∈ (Finset.Icc 1 m).filter (Nat.Coprime · m),
          (Complex.normSq
            (∑ y ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range n).filter
                (fun y ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (y i : ℤ))),
              GaussSum.modAddExp (m : ℤ) ((u : ℤ) * sumThreeCubes (fun i ↦ (y i : ℤ)))) : ℂ) := by
  rw [sixCubesLocalSumComplex]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  set S₃ := (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range n).filter
    (fun y ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (y i : ℤ)))
  set S₆ := (Fintype.piFinset fun _ : Fin 6 ↦ Finset.range n).filter
    (fun x ↦ (d : ℤ) ∣ sumThreeCubes (firstThree fun i ↦ (x i : ℤ)) ∧
      (d : ℤ) ∣ sumThreeCubes (lastThree fun i ↦ (x i : ℤ)))
  rw [← Complex.mul_conj, Finset.sum_mul]
  simp_rw [map_sum, Finset.mul_sum, ← Finset.sum_product']
  refine (Finset.sum_bij (fun (p : (Fin 3 → ℕ) × (Fin 3 → ℕ)) _ ↦ appendThree p.1 p.2)
    ?_ ?_ ?_ ?_).symm
  · rintro ⟨y, z⟩ hp
    simp only [mem_product, S₃, mem_filter, Fintype.mem_piFinset, mem_range] at hp
    simp only [S₆, mem_filter, Fintype.mem_piFinset, mem_range]
    refine ⟨fun r ↦ Fin.addCases (m := 3) (n := 3) (motive := fun r ↦ appendThree y z r < n)
      (fun i ↦ by simpa only [appendThree_castAdd] using hp.1.1 i)
      (fun k ↦ by simpa only [Fin.natAdd_eq_addNat, appendThree_addNat] using hp.2.1 k) r, ?_, ?_⟩
    · have hf : (firstThree fun i ↦ ((appendThree y z i : ℕ) : ℤ)) = fun i ↦ (y i : ℤ) := by
        ext i; simp
      simpa [hf] using hp.1.2
    · have hl : (lastThree fun i ↦ ((appendThree y z i : ℕ) : ℤ)) = fun i ↦ (z i : ℤ) := by
        ext i; simp
      simpa [hl] using hp.2.2
  · rintro ⟨y₁, z₁⟩ _ ⟨y₂, z₂⟩ _ heq
    have hy : y₁ = y₂ := by simpa using congrArg firstThree heq
    have hz : z₁ = z₂ := by simpa using congrArg lastThree heq
    exact Prod.ext hy hz
  · intro x hx
    simp only [S₆, mem_filter, Fintype.mem_piFinset, mem_range] at hx
    refine ⟨(firstThree x, lastThree x), ?_, appendThree_firstThree_lastThree x⟩
    simp only [mem_product, S₃, mem_filter, Fintype.mem_piFinset, mem_range]
    exact ⟨⟨fun i ↦ by simpa only [firstThree_apply] using hx.1 (Fin.castAdd 3 i),
        by simpa only [firstThree_def] using hx.2.1⟩,
      ⟨fun k ↦ by simpa only [lastThree_apply] using hx.1 (k.addNat 3),
        by simpa only [lastThree_def] using hx.2.2⟩⟩
  · rintro ⟨y, z⟩ _
    rw [conj_modAddExp, ← GaussSum.modAddExp_add]
    congr 1
    have hf : (firstThree fun i ↦ ((appendThree y z i : ℕ) : ℤ)) = fun i ↦ (y i : ℤ) := by
      ext i; simp
    have hl : (lastThree fun i ↦ ((appendThree y z i : ℕ) : ℤ)) = fun i ↦ (z i : ℤ) := by
      ext i; simp
    rw [sixCubesForm_def, hf, hl]
    ring

/-- The complex sum defining `sixCubesLocalSum` is purely real and nonnegative. -/
theorem coe_sixCubesLocalSum (n d : ℕ) :
    (sixCubesLocalSum n d : ℂ) =
      ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ Nat.lcm m d = n),
        ∑ u ∈ (Finset.Icc 1 m).filter (Nat.Coprime · m),
          ∑ x ∈ (Fintype.piFinset fun _ : Fin 6 ↦ Finset.range n).filter
              (fun x ↦ (d : ℤ) ∣ sumThreeCubes (firstThree fun i ↦ (x i : ℤ)) ∧
                (d : ℤ) ∣ sumThreeCubes (lastThree fun i ↦ (x i : ℤ))),
            GaussSum.modAddExp (m : ℤ) ((u : ℤ) * sixCubesForm (fun i ↦ (x i : ℤ))) := by
  change ((sixCubesLocalSumComplex n d).re : ℂ) = sixCubesLocalSumComplex n d
  have hreal := sixCubesLocalSumComplex_eq_sum_normSq n d
  have him : (sixCubesLocalSumComplex n d).im = 0 := by
    rw [hreal]; simp [Complex.im_sum]
  calc ((sixCubesLocalSumComplex n d).re : ℂ)
      = (sixCubesLocalSumComplex n d).re + (sixCubesLocalSumComplex n d).im * I := by simp [him]
    _ = sixCubesLocalSumComplex n d := Complex.re_add_im _

/-- Nonnegativity $0 \le S^+_{\mathbf{0}}(n; d)$ for all $n, d \in \mathbb{N}$. -/
theorem sixCubesLocalSum_nonneg (n d : ℕ) : 0 ≤ sixCubesLocalSum n d := by
  change 0 ≤ (sixCubesLocalSumComplex n d).re
  rw [sixCubesLocalSumComplex_eq_sum_normSq]
  simp only [Complex.re_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- Representation of `(sixCubesLocalSum n d : ℂ)` over `Fin 6 → ZMod n` via `ZMod.castHom` when
$n \ne 0$ and $d \mid n$. -/
theorem sixCubesLocalSum_eq_sum_zmod (n d : ℕ) [NeZero n] (hdn : d ∣ n) :
    (sixCubesLocalSum n d : ℂ) =
      ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ Nat.lcm m d = n),
        ∑ u ∈ (Finset.Icc 1 m).filter (Nat.Coprime · m),
          ∑ x ∈ Finset.univ.filter
              (fun x : Fin 6 → ZMod n ↦
                ZMod.castHom hdn (ZMod d) (sumThreeCubes (firstThree x)) = 0 ∧
                  ZMod.castHom hdn (ZMod d) (sumThreeCubes (lastThree x)) = 0),
            GaussSum.modAddExp (m : ℤ) ((u : ℤ) * sixCubesForm (fun i ↦ ((x i).val : ℤ))) := by
  rw [coe_sixCubesLocalSum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  refine Finset.sum_bij (fun x _ i ↦ (x i : ZMod n)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hx
    simp only [mem_filter, mem_univ, true_and]
    have hcast_y : ZMod.castHom hdn (ZMod d) (sumThreeCubes (firstThree fun i ↦ (x i : ZMod n))) =
        ((sumThreeCubes (firstThree fun i ↦ (x i : ℤ)) : ℤ) : ZMod d) := by
      rw [map_sumThreeCubes]
      simp only [sumThreeCubes_def, firstThree_apply, map_natCast, Int.cast_add, Int.cast_pow,
        Int.cast_natCast]
    have hcast_z : ZMod.castHom hdn (ZMod d) (sumThreeCubes (lastThree fun i ↦ (x i : ZMod n))) =
        ((sumThreeCubes (lastThree fun i ↦ (x i : ℤ)) : ℤ) : ZMod d) := by
      rw [map_sumThreeCubes]
      simp only [sumThreeCubes_def, lastThree_apply, map_natCast, Int.cast_add, Int.cast_pow,
        Int.cast_natCast]
    rw [hcast_y, hcast_z, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hx.2
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hx₁ hx₂
    ext i
    have hi := congr_fun heq i
    rw [← ZMod.val_natCast_of_lt (hx₁.1 i), ← ZMod.val_natCast_of_lt (hx₂.1 i), hi]
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    refine ⟨fun i ↦ (z i).val, ?_, ?_⟩
    · simp only [mem_filter, Fintype.mem_piFinset, mem_range]
      refine ⟨fun i ↦ ZMod.val_lt (z i), ?_⟩
      have hz_cast : ∀ r : Fin 6,
          ZMod.castHom hdn (ZMod d) (z r) = (((z r).val : ℤ) : ZMod d) := fun r ↦ by
        conv_lhs => rw [← ZMod.natCast_zmod_val (z r)]
        simp only [map_natCast, Int.cast_natCast]
      have hcast_y : ZMod.castHom hdn (ZMod d) (sumThreeCubes (firstThree z)) =
          ((sumThreeCubes (firstThree fun i ↦ ((z i).val : ℤ)) : ℤ) : ZMod d) := by
        rw [map_sumThreeCubes]
        simp only [sumThreeCubes_def, firstThree_apply, hz_cast, Int.cast_add, Int.cast_pow]
      have hcast_z : ZMod.castHom hdn (ZMod d) (sumThreeCubes (lastThree z)) =
          ((sumThreeCubes (lastThree fun i ↦ ((z i).val : ℤ)) : ℤ) : ZMod d) := by
        rw [map_sumThreeCubes]
        simp only [sumThreeCubes_def, lastThree_apply, hz_cast, Int.cast_add, Int.cast_pow]
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
        ← hcast_y, ← hcast_z]
      exact hz
    · ext i; exact ZMod.natCast_zmod_val (z i)
  · intro x hx
    simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hx
    have hval : ∀ i : Fin 6, ((x i : ZMod n).val : ℤ) = (x i : ℤ) := fun i ↦ by
      rw [ZMod.val_natCast_of_lt (hx.1 i)]
    simp_rw [hval]

/-- A weight $\nu : (\mathrm{Fin}\,3 \to \mathbb{R}) \to \mathbb{R}$ is *very clean* if its
topological support avoids $\{y \in \mathbb{R}^3 \mid
y_0 y_1 y_2 (y_0 + y_1)(y_0 + y_2)(y_1 + y_2) = 0\}$. -/
def IsVeryCleanWeight (ν : (Fin 3 → ℝ) → ℝ) : Prop :=
  Disjoint (tsupport ν)
    {y : Fin 3 → ℝ | y 0 * y 1 * y 2 * (y 0 + y 1) * (y 0 + y 2) * (y 1 + y 2) = 0}

theorem isVeryCleanWeight_def (ν : (Fin 3 → ℝ) → ℝ) :
    IsVeryCleanWeight ν =
      Disjoint (tsupport ν)
        {y : Fin 3 → ℝ | y 0 * y 1 * y 2 * (y 0 + y 1) * (y 0 + y 2) * (y 1 + y 2) = 0} := by rfl

@[simp, grind =]
theorem isVeryCleanWeight_iff {ν : (Fin 3 → ℝ) → ℝ} :
    IsVeryCleanWeight ν ↔
      Disjoint (tsupport ν)
        {y : Fin 3 → ℝ | y 0 * y 1 * y 2 * (y 0 + y 1) * (y 0 + y 2) * (y 1 + y 2) = 0} := by rfl

/-- Every very clean weight is clean (`IsCleanWeight ν`). -/
theorem IsVeryCleanWeight.isCleanWeight {ν : (Fin 3 → ℝ) → ℝ} (hν : IsVeryCleanWeight ν) :
    IsCleanWeight ν := by
  rw [isCleanWeight_iff, Set.disjoint_left]
  intro y hy hprod
  change ∏ i : Fin 3, y i = 0 at hprod
  rw [Fin.prod_univ_three] at hprod
  apply Set.disjoint_left.mp hν hy
  change y 0 * y 1 * y 2 * (y 0 + y 1) * (y 0 + y 2) * (y 1 + y 2) = 0
  rw [hprod]; ring

/-- Every very clean weight satisfies $0 \notin \mathrm{Supp}(\nu)$. -/
theorem IsVeryCleanWeight.zero_notMem_tsupport {ν : (Fin 3 → ℝ) → ℝ}
    (hν : IsVeryCleanWeight ν) :
    (0 : Fin 3 → ℝ) ∉ tsupport ν :=
  hν.isCleanWeight.zero_notMem_tsupport (by decide)

/-- Every $y \in \mathrm{Supp}(\nu)$ of a very clean weight satisfies $y_i + y_j \ne 0$ for all
$i \ne j$. -/
theorem IsVeryCleanWeight.pair_sum_ne_zero {ν : (Fin 3 → ℝ) → ℝ} (hν : IsVeryCleanWeight ν)
    {y : Fin 3 → ℝ} (hy : y ∈ tsupport ν) {i j : Fin 3} (hij : i ≠ j) :
    y i + y j ≠ 0 := by
  intro hsum
  apply Set.disjoint_left.mp hν hy
  change y 0 * y 1 * y 2 * (y 0 + y 1) * (y 0 + y 2) * (y 1 + y 2) = 0
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · change y 0 + y 1 = 0 at hsum; rw [hsum]; ring
  · change y 0 + y 2 = 0 at hsum; rw [hsum]; ring
  · change y 1 + y 0 = 0 at hsum; rw [add_comm] at hsum; rw [hsum]; ring
  · exact (hij rfl).elim
  · change y 1 + y 2 = 0 at hsum; rw [hsum]; ring
  · change y 2 + y 0 = 0 at hsum; rw [add_comm] at hsum; rw [hsum]; ring
  · change y 2 + y 1 = 0 at hsum; rw [add_comm] at hsum; rw [hsum]; ring
  · exact (hij rfl).elim

/-- A weight $\nu : (\mathrm{Fin}\,3 \to \mathbb{R}) \to \mathbb{R}$ is $S_3$-permutation symmetric
if $\nu(y \circ \sigma) = \nu(y)$ for all $\sigma \in S_3$. -/
def IsPermSymmetricWeight (ν : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 3)) (y : Fin 3 → ℝ), ν (y ∘ σ) = ν y

theorem isPermSymmetricWeight_def (ν : (Fin 3 → ℝ) → ℝ) :
    IsPermSymmetricWeight ν =
      ∀ (σ : Equiv.Perm (Fin 3)) (y : Fin 3 → ℝ), ν (y ∘ σ) = ν y := by rfl

@[simp, grind =]
theorem isPermSymmetricWeight_iff {ν : (Fin 3 → ℝ) → ℝ} :
    IsPermSymmetricWeight ν ↔
      ∀ (σ : Equiv.Perm (Fin 3)) (y : Fin 3 → ℝ), ν (y ∘ σ) = ν y := by rfl

/-- Squared $L^2$ norm $\|\nu\|_{L^2(\mathbb{R}^3)}^2 = \int_{\mathbb{R}^3} \nu(y)^2\,dy$. -/
noncomputable def l2NormSq (ν : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∫ y : Fin 3 → ℝ, (ν y) ^ 2

theorem l2NormSq_def (ν : (Fin 3 → ℝ) → ℝ) :
    l2NormSq ν = ∫ y : Fin 3 → ℝ, (ν y) ^ 2 := by rfl

theorem l2NormSq_nonneg (ν : (Fin 3 → ℝ) → ℝ) : 0 ≤ l2NormSq ν :=
  integral_nonneg fun y ↦ sq_nonneg (ν y)

/-! ### 3. Truncated Singular Series Statistics and Powerful Parts (§3) -/

/-- Approximate-inverse mollifier sum
$M_a(K) = \sum_{1 \le n \le K,\, \gcd(n, 30) = 1} \mu(n) n^{-3} T_a(n)$. -/
noncomputable def mollifierSum (a : ℤ) (K : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 K).filter (Nat.Coprime · 30),
    (ArithmeticFunction.moebius n : ℝ) * ((n : ℝ) ^ 3)⁻¹ * localExpSum a n

theorem mollifierSum_def (a : ℤ) (K : ℕ) :
    mollifierSum a K =
      ∑ n ∈ (Finset.Icc 1 K).filter (Nat.Coprime · 30),
        (ArithmeticFunction.moebius n : ℝ) * ((n : ℝ) ^ 3)⁻¹ * localExpSum a n := by rfl

@[simp, grind =]
theorem mollifierSum_zero (a : ℤ) : mollifierSum a 0 = 0 := by
  simp [mollifierSum_def]

@[simp, grind =]
theorem mollifierSum_one (a : ℤ) : mollifierSum a 1 = 1 := by
  have h1 : (Finset.Icc 1 1).filter (Nat.Coprime · 30) = {1} := by decide
  rw [mollifierSum_def, h1]; simp

/-- Dirichlet convolution coefficient
$c_a(n) = n^{-3} \sum_{n_1 n_2 = n,\, \gcd(n_2, 30) = 1} T_a(n_1) \mu(n_2) T_a(n_2)$. -/
noncomputable def mollifiedCoeff (a : ℤ) (n : ℕ) : ℝ :=
  ((n : ℝ) ^ 3)⁻¹ *
    ∑ d ∈ (Nat.divisorsAntidiagonal n).filter (fun p ↦ Nat.Coprime p.2 30),
      localExpSum a d.1 * (ArithmeticFunction.moebius d.2 : ℝ) * localExpSum a d.2

theorem mollifiedCoeff_def (a : ℤ) (n : ℕ) :
    mollifiedCoeff a n =
      ((n : ℝ) ^ 3)⁻¹ *
        ∑ d ∈ (Nat.divisorsAntidiagonal n).filter (fun p ↦ Nat.Coprime p.2 30),
          localExpSum a d.1 * (ArithmeticFunction.moebius d.2 : ℝ) * localExpSum a d.2 := by rfl

@[simp, grind =]
theorem mollifiedCoeff_zero (a : ℤ) : mollifiedCoeff a 0 = 0 := by
  simp [mollifiedCoeff_def]

@[simp, grind =]
theorem mollifiedCoeff_one (a : ℤ) : mollifiedCoeff a 1 = 1 := by
  have h1 : (Nat.divisorsAntidiagonal 1).filter (fun p ↦ Nat.Coprime p.2 30) = {(1, 1)} := by
    decide
  rw [mollifiedCoeff_def, h1]; simp

/-- Square-full part $\mathrm{sq}(n) = \prod_{p^2 \mid n} p^{v_p(n)}$ of $n \in \mathbb{N}$
(taking value $1$ at $n = 0$). -/
def squarefullPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p ↦ 2 ≤ n.factorization p), p ^ (n.factorization p)

theorem squarefullPart_def (n : ℕ) :
    squarefullPart n =
      ∏ p ∈ n.primeFactors.filter (fun p ↦ 2 ≤ n.factorization p),
        p ^ (n.factorization p) := by rfl

@[simp, grind =]
theorem squarefullPart_zero : squarefullPart 0 = 1 := by
  simp [squarefullPart_def]

@[simp, grind =]
theorem squarefullPart_one : squarefullPart 1 = 1 := by
  simp [squarefullPart_def]

theorem squarefullPart_pos (n : ℕ) : 0 < squarefullPart n := by
  rw [squarefullPart_def]
  refine Finset.prod_pos fun p hp ↦ pow_pos ?_ _
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)).pos

theorem squarefullPart_dvd (n : ℕ) : squarefullPart n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [squarefullPart_def]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn,
      Nat.prod_factorization_eq_prod_primeFactors]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

/-- Multiplicativity $\mathrm{sq}(m n) = \mathrm{sq}(m) \mathrm{sq}(n)$ on coprime $m, n$. -/
theorem squarefullPart_mul {m n : ℕ} (hcop : Nat.Coprime m n) :
    squarefullPart (m * n) = squarefullPart m * squarefullPart n := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Nat.coprime_zero_left] at hcop; subst hcop; simp
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.coprime_zero_right] at hcop; subst hcop; simp
  rw [squarefullPart_def, squarefullPart_def, squarefullPart_def,
    hcop.primeFactors_mul, Finset.filter_union]
  have hdisj : Disjoint
      (m.primeFactors.filter fun p ↦ 2 ≤ (m * n).factorization p)
      (n.primeFactors.filter fun p ↦ 2 ≤ (m * n).factorization p) :=
    (hcop.disjoint_primeFactors.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [Finset.prod_union hdisj, Nat.factorization_mul hm hn]
  congr 1
  · refine Finset.prod_congr ?_ fun p hp ↦ ?_
    · ext p
      simp only [mem_filter]
      refine and_congr_right fun hp ↦ ?_
      have hpn : n.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hdiv ↦
          Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, hdiv, hn⟩)
      simp [hpn]
    · have hp_mem := (Finset.mem_filter.mp hp).1
      have hpn : n.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hdiv ↦
          Finset.disjoint_left.mp hcop.disjoint_primeFactors hp_mem
            (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp_mem).1, hdiv, hn⟩)
      simp [hpn]
  · refine Finset.prod_congr ?_ fun p hp ↦ ?_
    · ext p
      simp only [mem_filter]
      refine and_congr_right fun hp ↦ ?_
      have hpm : m.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hdiv ↦
          Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, hdiv, hm⟩)
      simp [hpm]
    · have hp_mem := (Finset.mem_filter.mp hp).1
      have hpm : m.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hdiv ↦
          Finset.disjoint_right.mp hcop.disjoint_primeFactors hp_mem
            (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp_mem).1, hdiv, hm⟩)
      simp [hpm]

/-- Cube-full part $\mathrm{cub}(n) = \prod_{p^3 \mid n} p^{v_p(n)}$ of $n \in \mathbb{N}$
(taking value $1$ at $n = 0$). -/
def cubefullPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p ↦ 3 ≤ n.factorization p), p ^ (n.factorization p)

theorem cubefullPart_def (n : ℕ) :
    cubefullPart n =
      ∏ p ∈ n.primeFactors.filter (fun p ↦ 3 ≤ n.factorization p),
        p ^ (n.factorization p) := by rfl

@[simp, grind =]
theorem cubefullPart_zero : cubefullPart 0 = 1 := by
  simp [cubefullPart_def]

@[simp, grind =]
theorem cubefullPart_one : cubefullPart 1 = 1 := by
  simp [cubefullPart_def]

theorem cubefullPart_pos (n : ℕ) : 0 < cubefullPart n := by
  rw [cubefullPart_def]
  refine Finset.prod_pos fun p hp ↦ pow_pos ?_ _
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)).pos

theorem cubefullPart_dvd (n : ℕ) : cubefullPart n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [cubefullPart_def]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn,
      Nat.prod_factorization_eq_prod_primeFactors]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

/-- Multiplicativity $\mathrm{cub}(m n) = \mathrm{cub}(m) \mathrm{cub}(n)$ on coprime $m, n$. -/
theorem cubefullPart_mul {m n : ℕ} (hcop : Nat.Coprime m n) :
    cubefullPart (m * n) = cubefullPart m * cubefullPart n := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Nat.coprime_zero_left] at hcop; subst hcop; simp
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.coprime_zero_right] at hcop; subst hcop; simp
  rw [cubefullPart_def, cubefullPart_def, cubefullPart_def,
    hcop.primeFactors_mul, Finset.filter_union]
  have hdisj : Disjoint
      (m.primeFactors.filter fun p ↦ 3 ≤ (m * n).factorization p)
      (n.primeFactors.filter fun p ↦ 3 ≤ (m * n).factorization p) :=
    (hcop.disjoint_primeFactors.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [Finset.prod_union hdisj, Nat.factorization_mul hm hn]
  congr 1
  · refine Finset.prod_congr ?_ fun p hp ↦ ?_
    · ext p
      simp only [mem_filter]
      refine and_congr_right fun hp ↦ ?_
      have hpn : n.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hdiv ↦
          Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, hdiv, hn⟩)
      simp [hpn]
    · have hp_mem := (Finset.mem_filter.mp hp).1
      have hpn : n.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hdiv ↦
          Finset.disjoint_left.mp hcop.disjoint_primeFactors hp_mem
            (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp_mem).1, hdiv, hn⟩)
      simp [hpn]
  · refine Finset.prod_congr ?_ fun p hp ↦ ?_
    · ext p
      simp only [mem_filter]
      refine and_congr_right fun hp ↦ ?_
      have hpm : m.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hdiv ↦
          Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, hdiv, hm⟩)
      simp [hpm]
    · have hp_mem := (Finset.mem_filter.mp hp).1
      have hpm : m.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hdiv ↦
          Finset.disjoint_right.mp hcop.disjoint_primeFactors hp_mem
            (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp_mem).1, hdiv, hm⟩)
      simp [hpm]

/-- Set $\mathcal{S}(D) = \{a \in \mathbb{Z} \setminus \{0\} : \mathrm{sq}(|a|) \le D\}$ of
nonzero integers with $D$-bounded square-full part. -/
def nearlySquarefreeSet (D : ℝ) : Set ℤ :=
  {a : ℤ | a ≠ 0 ∧ (squarefullPart a.natAbs : ℝ) ≤ D}

theorem nearlySquarefreeSet_def (D : ℝ) :
    nearlySquarefreeSet D = {a : ℤ | a ≠ 0 ∧ (squarefullPart a.natAbs : ℝ) ≤ D} := by rfl

@[simp, grind =]
theorem mem_nearlySquarefreeSet_iff {D : ℝ} {a : ℤ} :
    a ∈ nearlySquarefreeSet D ↔ a ≠ 0 ∧ (squarefullPart a.natAbs : ℝ) ≤ D := by rfl

/-- For $n \in \mathbb{N}$, $(n : \mathbb{Z}) \in \mathcal{S}(1)$ holds if and only if $1 \le n$
and $n$ is `Squarefree`. -/
theorem natCast_mem_nearlySquarefreeSet_one_iff {n : ℕ} :
    (n : ℤ) ∈ nearlySquarefreeSet 1 ↔ 1 ≤ n ∧ Squarefree n := by
  rw [mem_nearlySquarefreeSet_iff, Int.natAbs_natCast]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hcast : ((squarefullPart n : ℝ) ≤ 1) ↔ squarefullPart n = 1 := by
      have hpos := squarefullPart_pos n
      exact ⟨fun h ↦ by
        have hle : squarefullPart n ≤ 1 := by exact_mod_cast h
        omega, fun h ↦ by simp [h]⟩
    rw [hcast, Nat.squarefree_iff_factorization_le_one hn]
    refine ⟨fun ⟨_, hsq⟩ ↦ ⟨hn1, fun p ↦ ?_⟩, fun ⟨_, hlt⟩ ↦ ⟨by positivity, ?_⟩⟩
    · by_contra! hp1
      have hp2 : 2 ≤ n.factorization p := by omega
      have hp_ne : n.factorization p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hp2)
      have hp_pf : p ∈ n.primeFactors :=
        Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hp_ne
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
      have hp_mem : p ∈ n.primeFactors.filter (fun q ↦ 2 ≤ n.factorization q) :=
        Finset.mem_filter.mpr ⟨hp_pf, hp2⟩
      have hdvd : p ^ (n.factorization p) ∣ squarefullPart n := by
        rw [squarefullPart_def]; exact Finset.dvd_prod_of_mem _ hp_mem
      rw [hsq, Nat.dvd_one] at hdvd
      have hgt : 1 < p ^ (n.factorization p) := one_lt_pow₀ hp_prime.one_lt hp_ne
      omega
    · rw [squarefullPart_def]
      refine Finset.prod_eq_one fun p hp ↦ ?_
      have h2 := (Finset.mem_filter.mp hp).2
      have := hlt p
      omega

/-- Set $\mathcal{C}(D) = \{a \in \mathbb{Z} \setminus \{0\} : \mathrm{cub}(|a|) \le D\}$ of
nonzero integers with $D$-bounded cube-full part. -/
def nearlyCubefullSet (D : ℝ) : Set ℤ :=
  {a : ℤ | a ≠ 0 ∧ (cubefullPart a.natAbs : ℝ) ≤ D}

theorem nearlyCubefullSet_def (D : ℝ) :
    nearlyCubefullSet D = {a : ℤ | a ≠ 0 ∧ (cubefullPart a.natAbs : ℝ) ≤ D} := by rfl

@[simp, grind =]
theorem mem_nearlyCubefullSet_iff {D : ℝ} {a : ℤ} :
    a ∈ nearlyCubefullSet D ↔ a ≠ 0 ∧ (cubefullPart a.natAbs : ℝ) ≤ D := by rfl

/-- Local mollified Euler factor $\gamma_p(a) = \sum_{l = 0}^\infty c_a(p^l)$. -/
noncomputable def eulerFactorGamma (p : ℕ) (a : ℤ) : ℝ :=
  ∑' l : ℕ, mollifiedCoeff a (p ^ l)

theorem eulerFactorGamma_def (p : ℕ) (a : ℤ) :
    eulerFactorGamma p a = ∑' l : ℕ, mollifiedCoeff a (p ^ l) := by rfl

/-- Global mollified Euler product $\gamma(a) = \prod_{p\text{ prime}} \gamma_p(a)$. -/
noncomputable def eulerProductGamma (a : ℤ) : ℝ :=
  ∏' p : {p : ℕ // p.Prime}, eulerFactorGamma p.1 a

theorem eulerProductGamma_def (a : ℤ) :
    eulerProductGamma a = ∏' p : {p : ℕ // p.Prime}, eulerFactorGamma p.1 a := by rfl

/-- Set $\mathscr{E}(K; \eta) = \{a \in \mathbb{Z} : a \not\equiv \pm 4 \pmod 9 \text{ and }
|s_a(K)| \le \eta\}$ of locally admissible integers with $\eta$-small truncated singular series. -/
noncomputable def smallSingularSeriesSet (K : ℕ) (η : ℝ) : Set ℤ :=
  {a : ℤ | ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) ∧ |truncatedSingularSeries a K| ≤ η}

theorem smallSingularSeriesSet_def (K : ℕ) (η : ℝ) :
    smallSingularSeriesSet K η =
      {a : ℤ | ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) ∧ |truncatedSingularSeries a K| ≤ η} := by rfl

@[simp, grind =]
theorem mem_smallSingularSeriesSet_iff {K : ℕ} {η : ℝ} {a : ℤ} :
    a ∈ smallSingularSeriesSet K η ↔
      ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) ∧ |truncatedSingularSeries a K| ≤ η := by rfl

/-! ### 4. Cuspidal Weights and Nonnegative Cubes (§4--§5) -/

/-- Cuspidal weight $\nu^\star(y) = w_0(F_0(y)) \int_1^R \prod_{l=0}^2 w_2(|y_l|/r)
\prod_{0 \le i < j \le 2} w_2(|y_i + y_j|/r)\,\frac{dr}{r}$. -/
noncomputable def cuspidalWeight (w₀ w₂ : ℝ → ℝ) (R : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  w₀ (sumThreeCubes y) *
    ∫ r in Set.Icc (1 : ℝ) R,
      ((∏ l : Fin 3, w₂ (|y l| / r)) *
        (w₂ (|y 0 + y 1| / r) * w₂ (|y 0 + y 2| / r) * w₂ (|y 1 + y 2| / r))) / r

theorem cuspidalWeight_def (w₀ w₂ : ℝ → ℝ) (R : ℝ) :
    cuspidalWeight w₀ w₂ R = fun y ↦
      w₀ (sumThreeCubes y) *
        ∫ r in Set.Icc (1 : ℝ) R,
          ((∏ l : Fin 3, w₂ (|y l| / r)) *
            (w₂ (|y 0 + y 1| / r) * w₂ (|y 0 + y 2| / r) * w₂ (|y 1 + y 2| / r))) / r := by rfl

@[simp, grind =]
theorem cuspidalWeight_apply (w₀ w₂ : ℝ → ℝ) (R : ℝ) (y : Fin 3 → ℝ) :
    cuspidalWeight w₀ w₂ R y =
      w₀ (sumThreeCubes y) *
        ∫ r in Set.Icc (1 : ℝ) R,
          ((∏ l : Fin 3, w₂ (|y l| / r)) *
            (w₂ (|y 0 + y 1| / r) * w₂ (|y 0 + y 2| / r) * w₂ (|y 1 + y 2| / r))) / r := by rfl

/-- `cuspidalWeight w₀ w₂ R` is $S_3$-permutation symmetric for all $w_0, w_2, R$. -/
theorem isPermSymmetricWeight_cuspidalWeight (w₀ w₂ : ℝ → ℝ) (R : ℝ) :
    IsPermSymmetricWeight (cuspidalWeight w₀ w₂ R) := by
  rw [isPermSymmetricWeight_iff]
  intro σ y
  rw [cuspidalWeight_apply, cuspidalWeight_apply, sumThreeCubes_comp_perm]
  congr 2
  ext r
  have hp1 : (∏ l : Fin 3, w₂ (|y (σ l)| / r)) = ∏ l : Fin 3, w₂ (|y l| / r) :=
    Equiv.prod_comp σ fun l ↦ w₂ (|y l| / r)
  have hp2_eq : ∀ z : Fin 3 → ℝ,
      w₂ (|z 0 + z 1| / r) * w₂ (|z 0 + z 2| / r) * w₂ (|z 1 + z 2| / r) =
        ∏ k : Fin 3, w₂ (|(∑ i : Fin 3, z i) - z k| / r) := by
    intro z
    rw [Fin.prod_univ_three, Fin.sum_univ_three]
    have h0 : z 0 + z 1 + z 2 - z 0 = z 1 + z 2 := by ring
    have h1 : z 0 + z 1 + z 2 - z 1 = z 0 + z 2 := by ring
    have h2 : z 0 + z 1 + z 2 - z 2 = z 0 + z 1 := by ring
    rw [h0, h1, h2]; ring
  have hsum : (∑ i : Fin 3, y (σ i)) = ∑ i : Fin 3, y i := Equiv.sum_comp σ y
  have hp2 : w₂ (|y (σ 0) + y (σ 1)| / r) * w₂ (|y (σ 0) + y (σ 2)| / r) *
      w₂ (|y (σ 1) + y (σ 2)| / r) =
      w₂ (|y 0 + y 1| / r) * w₂ (|y 0 + y 2| / r) * w₂ (|y 1 + y 2| / r) := by
    refine (hp2_eq (y ∘ σ)).trans ?_
    simp only [Function.comp_apply, hsum]
    exact (Equiv.prod_comp σ fun k ↦ w₂ (|(∑ i : Fin 3, y i) - y k| / r)).trans (hp2_eq y).symm
  simp only [Function.comp_apply, hp1, hp2]

/-- Count $r_3(a) = \#\{y \in \mathbb{N}^3 : y_0^3 + y_1^3 + y_2^3 = a\}$ of representations of
$a \in \mathbb{N}$ as a sum of three nonnegative cubes. -/
def nonnegCubesCount (a : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (a + 1)).filter
    fun y : Fin 3 → ℕ ↦ y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 = a).card

theorem nonnegCubesCount_def (a : ℕ) :
    nonnegCubesCount a =
      ((Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (a + 1)).filter
        fun y : Fin 3 → ℕ ↦ y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 = a).card := by rfl

@[simp, grind =]
theorem nonnegCubesCount_zero : nonnegCubesCount 0 = 1 := by
  have heq : ((Fintype.piFinset fun _ : Fin 3 ↦ Finset.range 1).filter
      fun y : Fin 3 → ℕ ↦ y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 = 0) = {0} := by
    ext y
    simp only [mem_filter, Fintype.mem_piFinset, mem_range, Nat.lt_one_iff, Finset.mem_singleton]
    refine ⟨fun h ↦ funext h.1, ?_⟩
    rintro rfl; simp
  rw [nonnegCubesCount_def, heq]; simp

/-- Unbounded subtype cardinality equivalence
`nonnegCubesCount a = Nat.card {y : Fin 3 → ℕ // y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 = a}`. -/
theorem nonnegCubesCount_eq_natCard (a : ℕ) :
    nonnegCubesCount a = Nat.card {y : Fin 3 → ℕ // y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 = a} := by
  set S := (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (a + 1)).filter
    fun y : Fin 3 → ℕ ↦ y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 = a
  have hle_cube : ∀ m : ℕ, m ≤ m ^ 3 := fun m ↦ by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · exact le_self_pow₀ (Nat.one_le_iff_ne_zero.mpr hm) (by decide)
  have heq : ∀ y : Fin 3 → ℕ, y ∈ S ↔ y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 = a := by
    intro y
    simp only [S, mem_filter, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff,
      and_iff_right_iff_imp]
    intro hsum i
    have hi3 : y i ^ 3 ≤ a := by
      fin_cases i
      · change y 0 ^ 3 ≤ a; omega
      · change y 1 ^ 3 ≤ a; omega
      · change y 2 ^ 3 ≤ a; omega
    exact (hle_cube (y i)).trans hi3
  let e : {y : Fin 3 → ℕ // y ∈ S} ≃ {y : Fin 3 → ℕ // y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 = a} :=
    { toFun := fun y ↦ ⟨y.1, (heq y.1).mp y.2⟩
      invFun := fun y ↦ ⟨y.1, (heq y.1).mpr y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [nonnegCubesCount_def, ← Fintype.card_coe S, ← Nat.card_eq_fintype_card, Nat.card_congr e]

/-- Equivalence with nonnegative integer representations
`{y : Fin 3 → ℤ // (∀ i, 0 ≤ y i) ∧ sumThreeCubes y = (a : ℤ)}`. -/
theorem nonnegCubesCount_eq_int_natCard (a : ℕ) :
    nonnegCubesCount a =
      Nat.card {y : Fin 3 → ℤ // (∀ i, 0 ≤ y i) ∧ sumThreeCubes y = (a : ℤ)} := by
  rw [nonnegCubesCount_eq_natCard]
  refine Nat.card_congr
    { toFun := fun y ↦ ⟨fun i ↦ (y.1 i : ℤ), fun _ ↦ Nat.cast_nonneg _, ?_⟩
      invFun := fun z ↦ ⟨fun i ↦ (z.1 i).toNat, ?_⟩
      left_inv := fun y ↦ Subtype.ext (funext fun i ↦ Int.toNat_natCast (y.1 i))
      right_inv := fun z ↦ Subtype.ext (funext fun i ↦ Int.toNat_of_nonneg (z.2.1 i)) }
  · rw [sumThreeCubes_def]
    exact_mod_cast y.2
  · have hz := z.2.2
    rw [sumThreeCubes_def] at hz
    have h0 := Int.toNat_of_nonneg (z.2.1 0)
    have h1 := Int.toNat_of_nonneg (z.2.1 1)
    have h2 := Int.toNat_of_nonneg (z.2.1 2)
    rw [← h0, ← h1, ← h2] at hz
    exact_mod_cast hz

end Papers.arxiv_2304_08674
