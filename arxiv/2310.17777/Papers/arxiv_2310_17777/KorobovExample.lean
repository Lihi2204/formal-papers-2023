module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onyekachi Emenike, Fred J. Hickernell,
   Peter Kritzer, "A unified treatment of tractability for approximation problems defined on
   Hilbert spaces", arXiv:2310.17777, https://arxiv.org/abs/2310.17777v2, DOI:
   https://doi.org/10.1016/j.jco.2024.101856. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.ExponentialKorobov
public import Papers.arxiv_2310_17777.Examples

import Mathlib.Analysis.PSeries

/-!
# Weighted Exponential Korobov Spaces as a Concrete Tractability Example

This module formalizes Appendix 1 ("A concrete example") of Emenike, Hickernell, and Kritzer (*A
Unified Treatment of Tractability for Approximation Problems Defined on Hilbert Spaces*),
connecting the weighted exponential Korobov Hilbert spaces `QMC.ExponentialKorobov` and their
`L²([0, 1]^d)` compact embeddings `QMC.korobovToL2` to the generalized tractability framework and
exponential strong polynomial tractability function
`Papers.arxiv_2310_17777.expStrongPolyTractFun`.

Given coordinate weight sequences `a b : ℕ → ℝ` and base decay parameter `ω : ℝ`, we define the
dimension-indexed `L²`-approximation problem family `Papers.arxiv_2310_17777.korobovSol a b ω`,
establish the singular-value bijection onto the Fourier lattice `ℤᵈ`, rewrite the
strong-tractability series over `ℤᵈ` together with its nonzero-frequency logarithmic upper bound,
prove that positive exponential growth `0 < liminf_{j → ∞} log(a_j) / (j + 1)` and reciprocal
summability `∑' j, (b_j)⁻¹ < ∞` imply exponential strong polynomial tractability, and exhibit a
concrete instantiated Korobov witness.

## Main declarations

* Korobov `L²`-approximation problem family: `Papers.arxiv_2310_17777.korobovPrefix`,
  `Papers.arxiv_2310_17777.korobovPrefix_def`, `Papers.arxiv_2310_17777.korobovPrefix_apply`,
  `Papers.arxiv_2310_17777.korobovSol`, `Papers.arxiv_2310_17777.korobovSol_def`,
  `Papers.arxiv_2310_17777.isCompactOperator_korobovSol`,
  `Papers.arxiv_2310_17777.infinite_pos_singularValue_korobovSol`.
* Singular-value lattice bijection and range identity:
  `Papers.arxiv_2310_17777.exists_equiv_singVal_korobovSol`,
  `Papers.arxiv_2310_17777.range_singVal_korobovSol_eq`.
* Fourier-lattice series identity and nonzero-frequency upper bound:
  `Papers.arxiv_2310_17777.korobov_expStrongPoly_tailSummable_iff`,
  `Papers.arxiv_2310_17777.korobov_expStrongPoly_tailSum_eq`,
  `Papers.arxiv_2310_17777.korobov_expStrongPoly_tailSum_le`.
* Exponential strong polynomial tractability sufficiency and concrete witnesses:
  `Papers.arxiv_2310_17777.isStronglyTractable_korobovSol_of_liminf_summable`,
  `Papers.arxiv_2310_17777.korobovWitness_isStronglyTractable`,
  `Papers.arxiv_2310_17777.korobovSuperExpWitness_isStronglyTractable`.

## Source correspondence

* `Submission_231023_arxiv.tex` (`arXiv:2310.17777v2`): Appendix 1
  ("A concrete example", lines 1371–1432).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_17777

open Filter Topology
open scoped NNReal

/-! ### 1. Korobov `L²`-Approximation Problem Family -/

section ProblemFamily

/-- Prefix truncation of a `0`-indexed parameter sequence `a : ℕ → ℝ` to the first `d` coordinates
`Fin (d : ℕ) → ℝ` (corresponding to `1`-indexed `a_1, …, a_d` via `j + 1`). -/
def korobovPrefix (a : ℕ → ℝ) (d : ℕ+) : Fin (d : ℕ) → ℝ :=
  fun j ↦ a (j : ℕ)

/-- Definitional formula for `korobovPrefix`. -/
theorem korobovPrefix_def (a : ℕ → ℝ) (d : ℕ+) :
    korobovPrefix a d = fun j : Fin (d : ℕ) ↦ a (j : ℕ) := by
  ext j
  rw [korobovPrefix]

@[simp]
theorem korobovPrefix_apply (a : ℕ → ℝ) (d : ℕ+) (j : Fin (d : ℕ)) :
    korobovPrefix a d j = a (j : ℕ) := by
  rw [korobovPrefix_def]

/-- The `d`-dimensional `L²([0, 1]^d)` approximation operator on the weighted exponential Korobov
space `QMC.ExponentialKorobov (korobovPrefix a d) (korobovPrefix b d) ω`. -/
noncomputable def korobovSol (a b : ℕ → ℝ) (ω : ℝ) (d : ℕ+) :
    QMC.ExponentialKorobov (korobovPrefix a d) (korobovPrefix b d) ω →L[ℂ]
      MeasureTheory.Lp ℂ 2
        (MeasureTheory.volume.restrict (PeriodicBox.boxDomain (0 : Fin (d : ℕ) → ℝ) 1)) :=
  QMC.korobovToL2 (korobovPrefix a d) (korobovPrefix b d) ω

/-- Definitional formula for `korobovSol`. -/
theorem korobovSol_def (a b : ℕ → ℝ) (ω : ℝ) (d : ℕ+) :
    korobovSol a b ω d = QMC.korobovToL2 (korobovPrefix a d) (korobovPrefix b d) ω := by
  rw [korobovSol]

/-- Every `korobovSol a b ω d` is a compact linear operator. -/
theorem isCompactOperator_korobovSol (a b : ℕ → ℝ) (ω : ℝ) (d : ℕ+) :
    IsCompactOperator (korobovSol a b ω d) := by
  rw [korobovSol_def]
  exact QMC.isCompactOperator_korobovToL2 (korobovPrefix a d) (korobovPrefix b d) ω

/-- Every `korobovSol a b ω d` has infinitely many strictly positive singular values. -/
theorem infinite_pos_singularValue_korobovSol (a b : ℕ → ℝ) (ω : ℝ) (d : ℕ+) :
    Set.Infinite {n : ℕ | 0 < (korobovSol a b ω d).singularValue n} := by
  refine (singVal_pos_iff_infinite (korobovSol a b ω) d).mp fun i ↦ ?_
  rw [singVal_def, korobovSol_def, NNReal.coe_pos]
  exact QMC.singularValue_korobovToL2_pos (korobovPrefix a d) (korobovPrefix b d) ω d.pos
    ((i : ℕ) - 1)

end ProblemFamily

/-! ### 2. Exact Singular-Value Bijection and Set Equality -/

section SingularValues

private lemma infinite_fin_pi_int (d : ℕ+) : Infinite (Fin (d : ℕ) → ℤ) := by
  let f : ℤ → Fin (d : ℕ) → ℤ := fun z _ ↦ z
  have hf : Function.Injective f := fun z₁ z₂ h ↦ congrFun h ⟨0, d.pos⟩
  exact Infinite.of_injective f hf

/-- `1`-indexed singular values of `korobovSol a b ω d` form a permutation of the inverse
square-root Korobov Fourier weights `QMC.korobovInvSqrtWeight` over `ℤᵈ`. -/
theorem exists_equiv_singVal_korobovSol (a b : ℕ → ℝ) (ω : ℝ) (d : ℕ+) :
    ∃ e : ℕ+ ≃ (Fin (d : ℕ) → ℤ), ∀ i : ℕ+,
      singVal (korobovSol a b ω) d i =
        QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω (e i) := by
  have : Infinite (Fin (d : ℕ) → ℤ) := infinite_fin_pi_int d
  obtain ⟨e₀, he₀⟩ := Function.exists_equiv_decreasingRearrangement
    (QMC.korobovInvSqrtWeight_pos (korobovPrefix a d) (korobovPrefix b d) ω)
    (QMC.tendsto_korobovInvSqrtWeight_cofinite (korobovPrefix a d) (korobovPrefix b d) ω)
  refine ⟨Equiv.pnatEquivNat.trans e₀, fun i ↦ ?_⟩
  rw [singVal_def, korobovSol_def, QMC.singularValue_korobovToL2]
  exact (he₀ ((i : ℕ) - 1)).symm

/-- The set of `1`-indexed singular values of `korobovSol a b ω d` equals the range of
`QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω` on `ℤᵈ`. -/
theorem range_singVal_korobovSol_eq (a b : ℕ → ℝ) (ω : ℝ) (d : ℕ+) :
    Set.range (singVal (korobovSol a b ω) d) =
      Set.range (QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω) := by
  obtain ⟨e, he⟩ := exists_equiv_singVal_korobovSol a b ω d
  have hcomp : singVal (korobovSol a b ω) d =
      QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω ∘ e :=
    funext he
  rw [hcomp, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]

end SingularValues

/-! ### 3. Fourier-Lattice Series Equivalence and Upper Bound -/

section LatticeSeries

/-- Summability of the full `1`-indexed singular-value series for `expStrongPolyTractFun` on
`korobovSol a b ω d` is equivalent to summability over the Fourier lattice `ℤᵈ`. -/
theorem korobov_expStrongPoly_tailSummable_iff (a b : ℕ → ℝ) (ω : ℝ) (d : ℕ+) (p : ℝ) :
    TailSummable
        (fun i ↦ (expStrongPolyTractFun (singVal (korobovSol a b ω) d i)⁻¹ 1 (fun _ ↦ p))⁻¹) 1 ↔
      Summable (fun h : Fin (d : ℕ) → ℤ ↦
        (max 1 (Real.log (1 +
          (QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω h)⁻¹)) ^ p)⁻¹) := by
  rw [tailSummable_one]
  obtain ⟨e, he⟩ := exists_equiv_singVal_korobovSol a b ω d
  let g : (Fin (d : ℕ) → ℤ) → ℝ := fun h ↦
    (max 1 (Real.log (1 +
      (QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω h)⁻¹)) ^ p)⁻¹
  have hfun : (fun i : ℕ+ ↦
      (expStrongPolyTractFun (singVal (korobovSol a b ω) d i)⁻¹ 1 (fun _ ↦ p))⁻¹) = g ∘ e := by
    funext i
    rw [Function.comp_apply, expStrongPolyTractFun_def, he i]
  rw [hfun]
  exact e.summable_iff

/-- Exact Fourier-lattice series formula for the full `1`-indexed singular-value series of
`expStrongPolyTractFun` on `korobovSol a b ω d`. -/
theorem korobov_expStrongPoly_tailSum_eq (a b : ℕ → ℝ) (ω : ℝ) (d : ℕ+) (p : ℝ) :
    tailSum
        (fun i ↦ (expStrongPolyTractFun (singVal (korobovSol a b ω) d i)⁻¹ 1 (fun _ ↦ p))⁻¹) 1 =
      ∑' h : Fin (d : ℕ) → ℤ,
        (max 1 (Real.log (1 +
          (QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω h)⁻¹)) ^ p)⁻¹ := by
  rw [tailSum_one]
  obtain ⟨e, he⟩ := exists_equiv_singVal_korobovSol a b ω d
  let g : (Fin (d : ℕ) → ℤ) → ℝ := fun h ↦
    (max 1 (Real.log (1 +
      (QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω h)⁻¹)) ^ p)⁻¹
  have hfun : (fun i : ℕ+ ↦
      (expStrongPolyTractFun (singVal (korobovSol a b ω) d i)⁻¹ 1 (fun _ ↦ p))⁻¹) = g ∘ e := by
    funext i
    rw [Function.comp_apply, expStrongPolyTractFun_def, he i]
  rw [hfun]
  exact e.tsum_eq g

private lemma max_one_log_two_rpow_inv (p : ℝ) :
    (max 1 (Real.log (1 + (1 : ℝ)⁻¹)) ^ p)⁻¹ = 1 := by
  have hlog : Real.log (1 + (1 : ℝ)⁻¹) ≤ 1 := by
    norm_num
    exact (Real.log_lt_iff_lt_exp zero_lt_two).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]) |>.le
  rw [max_eq_left hlog, Real.one_rpow, inv_one]

private lemma korobovInvSqrtWeight_inv_log_pos {a b : ℕ → ℝ} {ω : ℝ} {d : ℕ+}
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hω0 : 0 < ω) (hω1 : ω < 1)
    {h : Fin (d : ℕ) → ℤ} (hh : h ≠ 0) :
    0 < Real.log ((QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω h)⁻¹) := by
  have ha' : ∀ j : Fin (d : ℕ), 0 < korobovPrefix a d j := fun j ↦ ha (j : ℕ)
  have hb' : ∀ j : Fin (d : ℕ), 0 < korobovPrefix b d j := fun j ↦ hb (j : ℕ)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (d : ℕ), h j₀ ≠ 0 := Function.ne_iff.mp hh
  have habs : (1 : ℝ) ≤ |(h j₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hj₀
  have hterm_pos : 0 < korobovPrefix a d j₀ * |(h j₀ : ℝ)| ^ korobovPrefix b d j₀ :=
    mul_pos (ha' j₀) (Real.rpow_pos_of_pos (zero_lt_one.trans_le habs) _)
  have hsum_pos : 0 < ∑ j : Fin (d : ℕ),
      korobovPrefix a d j * |(h j : ℝ)| ^ korobovPrefix b d j := by
    have hle := Finset.single_le_sum
      (f := fun j : Fin (d : ℕ) ↦ korobovPrefix a d j * |(h j : ℝ)| ^ korobovPrefix b d j)
      (fun j _ ↦ mul_nonneg (ha' j).le (Real.rpow_nonneg (abs_nonneg _) _))
      (Finset.mem_univ j₀)
    exact lt_of_lt_of_le hterm_pos hle
  have hw_lt_one : QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω h < 1 := by
    rw [QMC.korobovInvSqrtWeight_of_pos ha' hb' hω0 hω1]
    exact Real.rpow_lt_one hω0.le hω1 (half_pos hsum_pos)
  have hw_pos := QMC.korobovInvSqrtWeight_pos (korobovPrefix a d) (korobovPrefix b d) ω h
  exact Real.log_pos ((one_lt_inv₀ hw_pos).mpr hw_lt_one)

/-- Nonzero-frequency logarithmic upper bound on the `expStrongPolyTractFun` series for
`korobovSol a b ω d`: separating `h = 0` (which contributes `1`) and dropping `max 1` and `1 +`
inside the logarithm bounds the series by
`1 + ∑' h ≠ 0, (log (korobovInvSqrtWeight … h)⁻¹) ^ (-p)`. -/
theorem korobov_expStrongPoly_tailSum_le {a b : ℕ → ℝ} {ω : ℝ} (d : ℕ+) {p : ℝ} (hp : 0 < p)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hω0 : 0 < ω) (hω1 : ω < 1)
    (hsum : Summable (fun h : {h : Fin (d : ℕ) → ℤ // h ≠ 0} ↦
      Real.log ((QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω h.1)⁻¹) ^
        (-p))) :
    tailSum
        (fun i ↦ (expStrongPolyTractFun (singVal (korobovSol a b ω) d i)⁻¹ 1 (fun _ ↦ p))⁻¹) 1 ≤
      1 + ∑' h : {h : Fin (d : ℕ) → ℤ // h ≠ 0},
        Real.log ((QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω h.1)⁻¹) ^
          (-p) := by
  classical
  rw [korobov_expStrongPoly_tailSum_eq a b ω d p]
  let f : (Fin (d : ℕ) → ℤ) → ℝ := fun h ↦
    (max 1 (Real.log (1 +
      (QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω h)⁻¹)) ^ p)⁻¹
  have hf_nn : ∀ h, 0 ≤ f h := fun h ↦
    inv_nonneg.mpr (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  have hf0 : f 0 = 1 := by
    dsimp [f]
    rw [QMC.korobovInvSqrtWeight_zero]
    exact max_one_log_two_rpow_inv p
  have hle_sub : ∀ h : {h : Fin (d : ℕ) → ℤ // h ≠ 0},
      f h.1 ≤ Real.log
        ((QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω h.1)⁻¹) ^ (-p) := by
    intro h
    have hw_pos := QMC.korobovInvSqrtWeight_pos (korobovPrefix a d) (korobovPrefix b d) ω h.1
    have hlog_pos := korobovInvSqrtWeight_inv_log_pos ha hb hω0 hω1 h.2
    have hlog_le : Real.log
        ((QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω h.1)⁻¹) ≤
        max 1 (Real.log (1 +
          (QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω h.1)⁻¹)) :=
      (Real.log_le_log (inv_pos.mpr hw_pos) (by linarith)).trans (le_max_right _ _)
    rw [Real.rpow_neg hlog_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hlog_pos p)
      (Real.rpow_le_rpow hlog_pos.le hlog_le hp.le)
  let s : Finset (Fin (d : ℕ) → ℤ) := {0}
  let e : ((s : Set (Fin (d : ℕ) → ℤ))ᶜ : Set (Fin (d : ℕ) → ℤ)) ≃
      {h : Fin (d : ℕ) → ℤ // h ≠ 0} :=
    { toFun := fun h ↦ ⟨h.1, by simpa [s] using h.2⟩
      invFun := fun h ↦ ⟨h.1, by simpa [s] using h.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub_sum : Summable (fun h : {h : Fin (d : ℕ) → ℤ // h ≠ 0} ↦ f h.1) :=
    Summable.of_nonneg_of_le (fun h ↦ hf_nn h.1) hle_sub hsum
  have hcompl_sum : Summable (fun h : ((s : Set (Fin (d : ℕ) → ℤ))ᶜ : Set (Fin (d : ℕ) → ℤ)) ↦
      f h.1) :=
    e.summable_iff.mpr hsub_sum
  have hf_sum : Summable f := (s.summable_compl_iff (f := f)).mp hcompl_sum
  have hsplit : ∑' h, f h = f 0 + ∑' h : {h : Fin (d : ℕ) → ℤ // h ≠ 0}, f h.1 := by
    rw [← hf_sum.sum_add_tsum_compl (s := s), Finset.sum_singleton]
    congr 1
    exact e.tsum_eq (fun h : {h : Fin (d : ℕ) → ℤ // h ≠ 0} ↦ f h.1)
  rw [hsplit, hf0]
  exact add_le_add_right (hsub_sum.tsum_le_tsum hle_sub hsum) 1

private lemma korobov_tailSummable_of_nonzero_log_summable
    {a b : ℕ → ℝ} {ω : ℝ} (d : ℕ+) {p : ℝ} (hp : 0 < p)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hω0 : 0 < ω) (hω1 : ω < 1)
    (hsum : Summable (fun h : {h : Fin (d : ℕ) → ℤ // h ≠ 0} ↦
      Real.log ((QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω h.1)⁻¹) ^
        (-p))) :
    TailSummable
      (fun i ↦ (expStrongPolyTractFun (singVal (korobovSol a b ω) d i)⁻¹ 1 (fun _ ↦ p))⁻¹) 1 := by
  classical
  rw [korobov_expStrongPoly_tailSummable_iff]
  let f : (Fin (d : ℕ) → ℤ) → ℝ := fun h ↦
    (max 1 (Real.log (1 +
      (QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω h)⁻¹)) ^ p)⁻¹
  let s : Finset (Fin (d : ℕ) → ℤ) := {0}
  let e : ((s : Set (Fin (d : ℕ) → ℤ))ᶜ : Set (Fin (d : ℕ) → ℤ)) ≃
      {h : Fin (d : ℕ) → ℤ // h ≠ 0} :=
    { toFun := fun h ↦ ⟨h.1, by simpa [s] using h.2⟩
      invFun := fun h ↦ ⟨h.1, by simpa [s] using h.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub : Summable (fun h : {h : Fin (d : ℕ) → ℤ // h ≠ 0} ↦ f h.1) := by
    refine Summable.of_nonneg_of_le
      (fun h ↦ inv_nonneg.mpr (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _))
      (fun h ↦ ?_) hsum
    have hw_pos := QMC.korobovInvSqrtWeight_pos (korobovPrefix a d) (korobovPrefix b d) ω h.1
    have hlog_pos := korobovInvSqrtWeight_inv_log_pos ha hb hω0 hω1 h.2
    have hlog_le : Real.log
        ((QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω h.1)⁻¹) ≤
        max 1 (Real.log (1 +
          (QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω h.1)⁻¹)) :=
      (Real.log_le_log (inv_pos.mpr hw_pos) (by linarith)).trans (le_max_right _ _)
    rw [Real.rpow_neg hlog_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hlog_pos p)
      (Real.rpow_le_rpow hlog_pos.le hlog_le hp.le)
  exact (s.summable_compl_iff (f := f)).mp (e.summable_iff.mpr hsub)

end LatticeSeries

/-! ### 4. Sufficiency Theorem for Exponential Strong Polynomial Tractability -/

section Sufficiency

private lemma exists_exp_lower_bound_of_liminf_pos {a : ℕ → ℝ}
    (ha_pos : ∀ j, 0 < a j) (ha_mono : Monotone a)
    (ha_liminf : (0 : EReal) < Filter.liminf
      (fun j : ℕ ↦ ((Real.log (a j) / ((j : ℝ) + 1) : ℝ) : EReal)) Filter.atTop) :
    ∃ A > (0 : ℝ), ∃ r > (1 : ℝ), ∀ j : ℕ, A * r ^ (j + 1) ≤ a j := by
  let uE : ℕ → EReal := fun j ↦ ((Real.log (a j) / ((j : ℝ) + 1) : ℝ) : EReal)
  have hc_exists : ∃ c : ℝ, 0 < c ∧ (c : EReal) < Filter.liminf uE Filter.atTop := by
    change (0 : EReal) < Filter.liminf uE Filter.atTop at ha_liminf
    cases hL : Filter.liminf uE Filter.atTop using EReal.rec with
    | bot =>
      rw [hL] at ha_liminf
      exact absurd ha_liminf not_lt_bot
    | coe y =>
      rw [hL, EReal.coe_pos] at ha_liminf
      exact ⟨y / 2, half_pos ha_liminf, EReal.coe_lt_coe_iff.mpr (half_lt_self ha_liminf)⟩
    | top =>
      exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
  obtain ⟨c, hc_pos, hc_lt⟩ := hc_exists
  have hev : ∀ᶠ j : ℕ in Filter.atTop, c < Real.log (a j) / ((j : ℝ) + 1) :=
    (Filter.eventually_lt_of_lt_liminf hc_lt).mono fun j hj ↦ EReal.coe_lt_coe_iff.mp hj
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let r : ℝ := Real.exp c
  have hr_gt_one : 1 < r := Real.one_lt_exp_iff.mpr hc_pos
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt_one
  let A : ℝ := min 1 (a 0 / r ^ (N + 1))
  have hA_pos : 0 < A := lt_min zero_lt_one (div_pos (ha_pos 0) (pow_pos hr_pos (N + 1)))
  refine ⟨A, hA_pos, r, hr_gt_one, fun j ↦ ?_⟩
  rcases lt_or_ge j N with hjN | hjN
  · have hpow_le : r ^ (j + 1) ≤ r ^ (N + 1) :=
      pow_le_pow_right₀ hr_gt_one.le (by omega)
    calc A * r ^ (j + 1)
        ≤ (a 0 / r ^ (N + 1)) * r ^ (N + 1) :=
          mul_le_mul (min_le_right _ _) hpow_le (pow_pos hr_pos _).le
            (div_pos (ha_pos 0) (pow_pos hr_pos _)).le
      _ = a 0 := div_mul_cancel₀ (a 0) (pow_pos hr_pos (N + 1)).ne'
      _ ≤ a j := ha_mono (Nat.zero_le j)
  · have huj : c < Real.log (a j) / ((j : ℝ) + 1) := hN j hjN
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hlogj : c * ((j : ℝ) + 1) ≤ Real.log (a j) :=
      ((lt_div_iff₀ hj1_pos).mp huj).le
    have hexpj : r ^ (j + 1) ≤ a j := by
      have h1 := Real.exp_le_exp.mpr hlogj
      rwa [Real.exp_log (ha_pos j),
        show c * ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) * c by push_cast; ring,
        Real.exp_nat_mul] at h1
    calc A * r ^ (j + 1)
        ≤ 1 * r ^ (j + 1) := mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_pos hr_pos _).le
      _ = r ^ (j + 1) := one_mul _
      _ ≤ a j := hexpj

private lemma korobov_amgm_prod_le {d : ℕ} {a b : ℕ → ℝ} {S : ℝ}
    (ha_pos : ∀ j, 0 < a j) (hb_pos : ∀ j, 0 < b j) (ha_mono : Monotone a)
    (hS_pos : 0 < S) (hθ_sum_le : ∑ j : Fin d, (b (j : ℕ) * S)⁻¹ ≤ 1)
    {h : Fin d → ℤ} (hh : h ≠ 0) :
    let u : Finset (Fin d) := Finset.univ.filter (fun j ↦ h j ≠ 0)
    let E : ℝ := ∑ j : Fin d, a (j : ℕ) * |(h j : ℝ)| ^ b (j : ℕ)
    (min 1 (a 0) ^ 2 / 2) * ∏ j ∈ u, |(h j : ℝ)| ^ S⁻¹ ≤ E := by
  classical
  intro u E
  let θ : Fin d → ℝ := fun j ↦ (b (j : ℕ) * S)⁻¹
  have hθ_pos : ∀ j : Fin d, 0 < θ j := fun j ↦ inv_pos.mpr (mul_pos (hb_pos (j : ℕ)) hS_pos)
  have hθ_u_le : ∑ j ∈ u, θ j ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg fun j ↦ (hθ_pos j).le).trans hθ_sum_le
  let s : Finset (Option (Fin d)) := insert none (u.map ⟨some, Option.some_injective _⟩)
  have hnone_mem : (none : Option (Fin d)) ∉ u.map ⟨some, Option.some_injective _⟩ := by simp
  let w : Option (Fin d) → ℝ := fun o ↦
    match o with
    | none => 1 - ∑ j ∈ u, θ j
    | some j => θ j
  let z : Option (Fin d) → ℝ := fun o ↦
    match o with
    | none => 1
    | some j => a (j : ℕ) * |(h j : ℝ)| ^ b (j : ℕ) / θ j
  have hw_nn : ∀ o ∈ s, 0 ≤ w o := by
    intro o _
    rcases o with _ | j
    · dsimp [w]; linarith
    · exact (hθ_pos j).le
  have hw_sum : ∑ o ∈ s, w o = 1 := by
    rw [Finset.sum_insert hnone_mem, Finset.sum_map]
    dsimp [w]
    ring
  have hz_nn : ∀ o ∈ s, 0 ≤ z o := by
    intro o _
    rcases o with _ | j
    · dsimp [z]; exact zero_le_one
    · dsimp [z]
      exact div_nonneg (mul_nonneg (ha_pos (j : ℕ)).le (Real.rpow_nonneg (abs_nonneg _) _))
        (hθ_pos j).le
  have hamgm := Real.geom_mean_le_arith_mean_weighted s w z hw_nn hw_sum hz_nn
  have hrhs_le : ∑ o ∈ s, w o * z o ≤ 1 + E := by
    rw [Finset.sum_insert hnone_mem, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hnone_le : w none * z none ≤ 1 := by
      dsimp [w, z]
      have hsum_nn : 0 ≤ ∑ j ∈ u, θ j := Finset.sum_nonneg fun j _ ↦ (hθ_pos j).le
      linarith
    have hsome_eq : ∑ j ∈ u, w (some j) * z (some j) = E := by
      have hcongr : ∑ j ∈ u, w (some j) * z (some j) =
          ∑ j ∈ u, a (j : ℕ) * |(h j : ℝ)| ^ b (j : ℕ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [w, z]
        exact mul_div_cancel₀ _ (hθ_pos j).ne'
      rw [hcongr]
      refine Finset.sum_subset (Finset.subset_univ u) fun j _ hju ↦ ?_
      have hj0 : h j = 0 := by simpa [u] using hju
      rw [hj0, Int.cast_zero, abs_zero, Real.zero_rpow (hb_pos (j : ℕ)).ne', mul_zero]
    linarith
  have hlhs_ge : min 1 (a 0) * ∏ j ∈ u, |(h j : ℝ)| ^ S⁻¹ ≤ ∏ o ∈ s, z o ^ w o := by
    rw [Finset.prod_insert hnone_mem, Finset.prod_map]
    simp only [Function.Embedding.coeFn_mk]
    have hnone_eq : z none ^ w none = 1 := by dsimp [z]; exact Real.one_rpow _
    rw [hnone_eq, one_mul]
    have hfactor : ∀ j ∈ u, z (some j) ^ w (some j) =
        (a (j : ℕ) / θ j) ^ θ j * |(h j : ℝ)| ^ S⁻¹ := by
      intro j _
      dsimp [w, z]
      have ha_div_nn : 0 ≤ a (j : ℕ) / θ j := div_nonneg (ha_pos (j : ℕ)).le (hθ_pos j).le
      have habs_nn : 0 ≤ |(h j : ℝ)| := abs_nonneg _
      rw [show a (j : ℕ) * |(h j : ℝ)| ^ b (j : ℕ) / θ j =
          (a (j : ℕ) / θ j) * |(h j : ℝ)| ^ b (j : ℕ) from mul_div_right_comm _ _ _,
        Real.mul_rpow ha_div_nn (Real.rpow_nonneg habs_nn _),
        ← Real.rpow_mul habs_nn]
      congr 2
      dsimp [θ]
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (hb_pos (j : ℕ)).ne', one_mul]
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_right ?_
      (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have htheta_le_one : ∀ j ∈ u, θ j ≤ 1 := fun j hj ↦
      (Finset.single_le_sum (fun k _ ↦ (hθ_pos k).le) hj).trans hθ_u_le
    have ha_ge : ∀ j ∈ u, min 1 (a 0) ^ θ j ≤ (a (j : ℕ) / θ j) ^ θ j := by
      intro j hj
      have hc0_pos : 0 < min 1 (a 0) := lt_min zero_lt_one (ha_pos 0)
      have haj : min 1 (a 0) ≤ a (j : ℕ) / θ j := by
        calc min 1 (a 0) ≤ a 0 := min_le_right _ _
          _ ≤ a (j : ℕ) := ha_mono (Nat.zero_le _)
          _ ≤ a (j : ℕ) / θ j := le_div_self (ha_pos (j : ℕ)).le (hθ_pos j) (htheta_le_one j hj)
      exact Real.rpow_le_rpow hc0_pos.le haj (hθ_pos j).le
    calc min 1 (a 0)
        = min 1 (a 0) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ min 1 (a 0) ^ (∑ j ∈ u, θ j) :=
          Real.rpow_le_rpow_of_exponent_ge (lt_min zero_lt_one (ha_pos 0))
            (min_le_left _ _) hθ_u_le
      _ = ∏ j ∈ u, min 1 (a 0) ^ θ j := by
          rw [← Real.rpow_sum_of_pos (lt_min zero_lt_one (ha_pos 0))]
      _ ≤ ∏ j ∈ u, (a (j : ℕ) / θ j) ^ θ j :=
          Finset.prod_le_prod₀
            (fun j _ ↦ Real.rpow_nonneg (lt_min zero_lt_one (ha_pos 0)).le _) ha_ge
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, h j₀ ≠ 0 := Function.ne_iff.mp hh
  have habs₀ : (1 : ℝ) ≤ |(h j₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hj₀
  have hE_ge_a0 : a 0 ≤ E := by
    have hterm : a 0 ≤ a (j₀ : ℕ) * |(h j₀ : ℝ)| ^ b (j₀ : ℕ) := by
      calc a 0 ≤ a (j₀ : ℕ) := ha_mono (Nat.zero_le _)
        _ = a (j₀ : ℕ) * 1 := (mul_one _).symm
        _ ≤ a (j₀ : ℕ) * |(h j₀ : ℝ)| ^ b (j₀ : ℕ) :=
            mul_le_mul_of_nonneg_left (Real.one_le_rpow habs₀ (hb_pos (j₀ : ℕ)).le)
              (ha_pos (j₀ : ℕ)).le
    exact hterm.trans (Finset.single_le_sum
      (f := fun j : Fin d ↦ a (j : ℕ) * |(h j : ℝ)| ^ b (j : ℕ))
      (fun j _ ↦ mul_nonneg (ha_pos (j : ℕ)).le (Real.rpow_nonneg (abs_nonneg _) _))
      (Finset.mem_univ j₀))
  have hc0_pos : 0 < min 1 (a 0) := lt_min zero_lt_one (ha_pos 0)
  have h1E : 1 + E ≤ (2 / min 1 (a 0)) * E := by
    have hc0_le_E : min 1 (a 0) ≤ E := (min_le_right _ _).trans hE_ge_a0
    have h1_le : 1 ≤ E / min 1 (a 0) := (one_le_div hc0_pos).mpr hc0_le_E
    have hE_le : E ≤ E / min 1 (a 0) :=
      le_div_self (lt_of_lt_of_le (ha_pos 0) hE_ge_a0).le hc0_pos (min_le_left _ _)
    linarith [show (2 / min 1 (a 0)) * E = E / min 1 (a 0) + E / min 1 (a 0) by ring]
  have hprod_le : min 1 (a 0) * ∏ j ∈ u, |(h j : ℝ)| ^ S⁻¹ ≤ (2 / min 1 (a 0)) * E :=
    (hlhs_ge.trans hamgm).trans (hrhs_le.trans h1E)
  have hmul := mul_le_mul_of_nonneg_left hprod_le (div_nonneg hc0_pos.le zero_le_two)
  calc (min 1 (a 0) ^ 2 / 2) * ∏ j ∈ u, |(h j : ℝ)| ^ S⁻¹
      = (min 1 (a 0) / 2) * (min 1 (a 0) * ∏ j ∈ u, |(h j : ℝ)| ^ S⁻¹) := by ring
    _ ≤ (min 1 (a 0) / 2) * ((2 / min 1 (a 0)) * E) := hmul
    _ = E := by field_simp [hc0_pos.ne']

private lemma summable_abs_nonzero_int_inv_sq :
    Summable (fun z : {z : ℤ // z ≠ 0} ↦ (|(z.1 : ℝ)| ^ (2 : ℝ))⁻¹) := by
  have hfull : Summable (fun z : ℤ ↦ (|(z : ℝ)| ^ (2 : ℝ))⁻¹) := by
    refine (Real.summable_abs_int_rpow (b := 2) one_lt_two).congr fun z ↦ ?_
    rw [Real.rpow_neg (abs_nonneg _)]
  exact hfull.subtype _

private lemma summable_and_tsum_fin_prod_const :
    ∀ (m : ℕ) {f : {z : ℤ // z ≠ 0} → ℝ}, (∀ z, 0 ≤ f z) → Summable f →
      Summable (fun k : Fin m → {z : ℤ // z ≠ 0} ↦ ∏ j : Fin m, f (k j)) ∧
        (∑' k : Fin m → {z : ℤ // z ≠ 0}, ∏ j : Fin m, f (k j)) = (∑' z, f z) ^ m
  | 0, f, _, _ => by
    have hsum : Summable (fun _ : Fin 0 → {z : ℤ // z ≠ 0} ↦ (1 : ℝ)) := Summable.of_finite
    refine ⟨hsum.congr fun _ ↦ by simp, ?_⟩
    simp
  | m + 1, f, hnn, hf => by
    obtain ⟨ih_sum, ih_eq⟩ := summable_and_tsum_fin_prod_const m hnn hf
    let e := Fin.consEquiv (fun _ : Fin (m + 1) ↦ {z : ℤ // z ≠ 0})
    have hprod_sum : Summable
        (fun p : {z : ℤ // z ≠ 0} × (Fin m → {z : ℤ // z ≠ 0}) ↦
          f p.1 * ∏ j : Fin m, f (p.2 j)) :=
      hf.mul_of_nonneg ih_sum hnn fun k ↦ Finset.prod_nonneg fun j _ ↦ hnn (k j)
    have hcomp : (fun k : Fin (m + 1) → {z : ℤ // z ≠ 0} ↦ ∏ j : Fin (m + 1), f (k j)) ∘ e =
        fun p : {z : ℤ // z ≠ 0} × (Fin m → {z : ℤ // z ≠ 0}) ↦
          f p.1 * ∏ j : Fin m, f (p.2 j) := by
      funext p
      simp [e, Fin.prod_univ_succ]
    refine ⟨e.summable_iff.mp (hcomp ▸ hprod_sum), ?_⟩
    rw [← e.tsum_eq, show (fun p : {z : ℤ // z ≠ 0} × (Fin m → {z : ℤ // z ≠ 0}) ↦
        ∏ j : Fin (m + 1), f (e p j)) =
      fun p ↦ f p.1 * ∏ j : Fin m, f (p.2 j) from hcomp,
      ← hf.tsum_mul_tsum ih_sum hprod_sum, ih_eq, pow_succ']

private lemma summable_and_tsum_pi_finset_nonzero {d : ℕ} (u : Finset (Fin d)) :
    let Z : ℝ := ∑' z : {z : ℤ // z ≠ 0}, (|(z.1 : ℝ)| ^ (2 : ℝ))⁻¹
    Summable (fun h : {h : Fin d → ℤ // ∀ j, h j ≠ 0 ↔ j ∈ u} ↦
        ∏ j ∈ u, (|(h.1 j : ℝ)| ^ (2 : ℝ))⁻¹) ∧
      (∑' h : {h : Fin d → ℤ // ∀ j, h j ≠ 0 ↔ j ∈ u},
        ∏ j ∈ u, (|(h.1 j : ℝ)| ^ (2 : ℝ))⁻¹) = Z ^ u.card := by
  classical
  intro Z
  let f : {z : ℤ // z ≠ 0} → ℝ := fun z ↦ (|(z.1 : ℝ)| ^ (2 : ℝ))⁻¹
  have hf_nn : ∀ z, 0 ≤ f z := fun z ↦ inv_nonneg.mpr (Real.rpow_nonneg (abs_nonneg _) _)
  obtain ⟨hfin_sum, hfin_eq⟩ :=
    summable_and_tsum_fin_prod_const u.card hf_nn summable_abs_nonzero_int_inv_sq
  let eu : Fin u.card ≃ u := u.equivFin.symm
  let equivH : (Fin u.card → {z : ℤ // z ≠ 0}) ≃ {h : Fin d → ℤ // ∀ j, h j ≠ 0 ↔ j ∈ u} :=
    { toFun := fun k ↦
        ⟨fun j ↦ if hj : j ∈ u then (k (eu.symm ⟨j, hj⟩)).1 else 0,
         fun j ↦ by
           by_cases hj : j ∈ u
           · simp [hj, (k (eu.symm ⟨j, hj⟩)).2]
           · simp [hj]⟩
      invFun := fun h i ↦ ⟨h.1 (eu i).1, (h.2 (eu i).1).mpr (eu i).2⟩
      left_inv := fun k ↦ by
        ext i
        have hi : (eu i).1 ∈ u := (eu i).2
        simp [hi]
      right_inv := fun h ↦ by
        ext j
        by_cases hj : j ∈ u
        · simp [hj]
        · have hj0 : h.1 j = 0 := by
            by_contra hne
            exact hj ((h.2 j).mp hne)
          simp [hj, hj0] }
  have hcomp :
      (fun h : {h : Fin d → ℤ // ∀ j, h j ≠ 0 ↔ j ∈ u} ↦
        ∏ j ∈ u, (|(h.1 j : ℝ)| ^ (2 : ℝ))⁻¹) ∘ equivH =
      fun k : Fin u.card → {z : ℤ // z ≠ 0} ↦ ∏ i : Fin u.card, f (k i) := by
    funext k
    dsimp [Function.comp_apply, equivH, f]
    rw [← Finset.prod_coe_sort u]
    refine Fintype.prod_equiv eu.symm _ _ fun j ↦ ?_
    simp [j.2]
  refine ⟨equivH.summable_iff.mp (hcomp ▸ hfin_sum), ?_⟩
  rw [← equivH.tsum_eq, show (fun k : Fin u.card → {z : ℤ // z ≠ 0} ↦
      ∏ j ∈ u, (|((equivH k).1 j : ℝ)| ^ (2 : ℝ))⁻¹) =
    fun k ↦ ∏ i : Fin u.card, f (k i) from hcomp, hfin_eq]

private lemma card_fin_Iio {d : ℕ} (m : Fin d) : (Finset.Iio m).card = (m : ℕ) := by
  have hmap : (Finset.Iio m).map ⟨Fin.val, Fin.val_injective⟩ = Finset.range (m : ℕ) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_Iio, Function.Embedding.coeFn_mk, Finset.mem_range]
    exact ⟨fun ⟨j, hj, hjk⟩ ↦ hjk ▸ hj, fun hk ↦ ⟨⟨k, hk.trans m.isLt⟩, hk, rfl⟩⟩
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, Finset.card_range]

private lemma card_support_max_eq (d : ℕ) {m : Fin d} :
    ((Finset.univ : Finset (Finset (Fin d))).filter
      (fun u : Finset (Fin d) ↦ ∃ hu : u.Nonempty, u.max' hu = m)).card = 2 ^ (m : ℕ) := by
  classical
  let S := (Finset.univ : Finset (Finset (Fin d))).filter
    (fun u : Finset (Fin d) ↦ ∃ hu : u.Nonempty, u.max' hu = m)
  let P := (Finset.Iio m).powerset
  let φ : Finset (Fin d) → Finset (Fin d) := fun t ↦ insert m t
  have hφ_inj : Set.InjOn φ P := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hm₁ : m ∉ t₁ := fun hm ↦ lt_irrefl m (Finset.mem_Iio.mp (Finset.mem_powerset.mp ht₁ hm))
    have hm₂ : m ∉ t₂ := fun hm ↦ lt_irrefl m (Finset.mem_Iio.mp (Finset.mem_powerset.mp ht₂ hm))
    have h1 : (insert m t₁).erase m = t₁ := Finset.erase_insert hm₁
    have h2 : (insert m t₂).erase m = t₂ := Finset.erase_insert hm₂
    have heq' : insert m t₁ = insert m t₂ := heq
    rw [← h1, ← h2, heq']
  have himg : P.image φ = S := by
    ext u
    simp only [P, S, φ, Finset.mem_image, Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨Finset.insert_nonempty m t, le_antisymm ?_ (Finset.le_max' _ m (by simp))⟩
      refine Finset.max'_le _ _ _ fun j hj ↦ ?_
      rcases Finset.mem_insert.mp hj with rfl | hjt
      · exact le_rfl
      · exact (Finset.mem_Iio.mp (ht hjt)).le
    · rintro ⟨hu, hmax⟩
      refine ⟨u.erase m, fun j hj ↦ ?_, Finset.insert_erase (hmax ▸ Finset.max'_mem u hu)⟩
      rcases Finset.mem_erase.mp hj with ⟨hjm, hju⟩
      exact Finset.mem_Iio.mpr (lt_of_le_of_ne (hmax ▸ Finset.le_max' u j hju) hjm)
  rw [show S.card = (P.image φ).card by rw [himg], Finset.card_image_of_injOn hφ_inj,
    Finset.card_powerset, card_fin_Iio m]

private lemma korobov_pointwise_log_rpow_le
    {a b : ℕ → ℝ} {ω A r S p₁ : ℝ} {d : ℕ+}
    (hω0 : 0 < ω) (hω1 : ω < 1)
    (ha_pos : ∀ j, 0 < a j) (hb_pos : ∀ j, 0 < b j) (ha_mono : Monotone a)
    (hA_pos : 0 < A) (hr_pos : 0 < r) (ha_exp : ∀ j, A * r ^ (j + 1) ≤ a j)
    (hS_pos : 0 < S) (hθ_sum_le : ∑ j : Fin (d : ℕ), (b (j : ℕ) * S)⁻¹ ≤ 1)
    (hp₁_pos : 0 < p₁)
    (u : {u : Finset (Fin (d : ℕ)) // u.Nonempty})
    (h : {h : Fin (d : ℕ) → ℤ // ∀ j, h j ≠ 0 ↔ j ∈ u.1}) :
    let p₂ : ℝ := 2 * S
    let p : ℝ := p₁ + p₂
    let κ : ℝ := -Real.log ω / 2
    let c₁ : ℝ := min 1 (a 0) ^ 2 / 2
    let C : ℝ := κ ^ (-p) * A ^ (-p₁) * c₁ ^ (-p₂)
    Real.log ((QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω h.1)⁻¹) ^
      (-p) ≤
      (C * (r ^ p₁)⁻¹ ^ ((u.1.max' u.2 : ℕ) + 1)) *
        ∏ j ∈ u.1, (|(h.1 j : ℝ)| ^ (2 : ℝ))⁻¹ := by
  classical
  intro p₂ p κ c₁ C
  have hh0 : h.1 ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := u.2
    exact fun hzero ↦ (h.2 j₀).mpr hj₀ (by simp [hzero])
  have hp₂_pos : 0 < p₂ := mul_pos zero_lt_two hS_pos
  have hκ_pos : 0 < κ := div_pos (neg_pos.mpr (Real.log_neg hω0 hω1)) zero_lt_two
  have hc₁_pos : 0 < c₁ := div_pos (sq_pos_of_pos (lt_min zero_lt_one (ha_pos 0))) zero_lt_two
  let E : ℝ := ∑ j : Fin (d : ℕ), a (j : ℕ) * |(h.1 j : ℝ)| ^ b (j : ℕ)
  let m : Fin (d : ℕ) := u.1.max' u.2
  have hm_nz : h.1 m ≠ 0 := (h.2 m).mpr (Finset.max'_mem u.1 u.2)
  have hm_abs : (1 : ℝ) ≤ |(h.1 m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_nz
  have hE_ge_exp : A * r ^ ((m : ℕ) + 1) ≤ E := by
    have h1 : A * r ^ ((m : ℕ) + 1) ≤ a (m : ℕ) := ha_exp (m : ℕ)
    have h2 : a (m : ℕ) ≤ a (m : ℕ) * |(h.1 m : ℝ)| ^ b (m : ℕ) :=
      le_mul_of_one_le_right (ha_pos (m : ℕ)).le (Real.one_le_rpow hm_abs (hb_pos (m : ℕ)).le)
    have h3 : a (m : ℕ) * |(h.1 m : ℝ)| ^ b (m : ℕ) ≤ E :=
      Finset.single_le_sum
        (f := fun j : Fin (d : ℕ) ↦ a (j : ℕ) * |(h.1 j : ℝ)| ^ b (j : ℕ))
        (fun j _ ↦ mul_nonneg (ha_pos (j : ℕ)).le (Real.rpow_nonneg (abs_nonneg _) _))
        (Finset.mem_univ m)
    exact h1.trans (h2.trans h3)
  have hu_eq : Finset.univ.filter (fun j : Fin (d : ℕ) ↦ h.1 j ≠ 0) = u.1 := by
    ext j; simp [h.2 j]
  have hE_ge_amgm : c₁ * ∏ j ∈ u.1, |(h.1 j : ℝ)| ^ S⁻¹ ≤ E := by
    have ham := korobov_amgm_prod_le ha_pos hb_pos ha_mono hS_pos hθ_sum_le hh0
    simpa only [hu_eq] using ham
  have hE_pos : 0 < E := lt_of_lt_of_le (mul_pos hA_pos (pow_pos hr_pos _)) hE_ge_exp
  have hlog_eq :
      Real.log ((QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω h.1)⁻¹) =
        κ * E := by
    have ha' : ∀ j : Fin (d : ℕ), 0 < korobovPrefix a d j := fun j ↦ ha_pos (j : ℕ)
    have hb' : ∀ j : Fin (d : ℕ), 0 < korobovPrefix b d j := fun j ↦ hb_pos (j : ℕ)
    rw [QMC.korobovInvSqrtWeight_of_pos ha' hb' hω0 hω1, Real.log_inv, Real.log_rpow hω0]
    simp only [korobovPrefix_apply, E, κ]
    ring
  have hg_split :
      Real.log ((QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω h.1)⁻¹) ^
        (-p) = κ ^ (-p) * E ^ (-p₁) * E ^ (-p₂) := by
    rw [hlog_eq, Real.mul_rpow hκ_pos.le hE_pos.le,
      show -p = -p₁ + -p₂ by dsimp [p]; ring,
      Real.rpow_add hE_pos, mul_assoc]
  have hEp₁ : E ^ (-p₁) ≤ A ^ (-p₁) * (r ^ p₁)⁻¹ ^ ((m : ℕ) + 1) := by
    have hbase_pos : 0 < A * r ^ ((m : ℕ) + 1) := mul_pos hA_pos (pow_pos hr_pos _)
    have h1 := Real.rpow_le_rpow_of_nonpos hbase_pos hE_ge_exp (neg_nonpos.mpr hp₁_pos.le)
    refine h1.trans_eq ?_
    rw [Real.mul_rpow hA_pos.le (pow_pos hr_pos _).le,
      ← Real.rpow_natCast r ((m : ℕ) + 1), ← Real.rpow_mul hr_pos.le,
      show (((m : ℕ) + 1 : ℕ) : ℝ) * -p₁ = -(p₁ * (((m : ℕ) + 1 : ℕ) : ℝ)) by ring,
      Real.rpow_neg hr_pos.le, Real.rpow_mul hr_pos.le, Real.rpow_natCast, inv_pow]
  have hprod_pos : 0 < ∏ j ∈ u.1, |(h.1 j : ℝ)| ^ S⁻¹ := by
    refine Finset.prod_pos fun j hj ↦ ?_
    have hj_abs : (0 : ℝ) < |(h.1 j : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr ((h.2 j).mpr hj))
    exact Real.rpow_pos_of_pos hj_abs _
  have hEp₂ : E ^ (-p₂) ≤ c₁ ^ (-p₂) * ∏ j ∈ u.1, (|(h.1 j : ℝ)| ^ (2 : ℝ))⁻¹ := by
    have hbase_pos : 0 < c₁ * ∏ j ∈ u.1, |(h.1 j : ℝ)| ^ S⁻¹ := mul_pos hc₁_pos hprod_pos
    have h1 := Real.rpow_le_rpow_of_nonpos hbase_pos hE_ge_amgm (neg_nonpos.mpr hp₂_pos.le)
    refine h1.trans_eq ?_
    rw [Real.mul_rpow hc₁_pos.le hprod_pos.le,
      ← Real.finsetProd_rpow u.1 _ (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (-p₂)]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_mul (abs_nonneg _),
      show S⁻¹ * -p₂ = -(2 : ℝ) by dsimp [p₂]; field_simp [hS_pos.ne'],
      Real.rpow_neg (abs_nonneg _)]
  rw [hg_split]
  have hmul12 : E ^ (-p₁) * E ^ (-p₂) ≤
      (A ^ (-p₁) * (r ^ p₁)⁻¹ ^ ((m : ℕ) + 1)) *
        (c₁ ^ (-p₂) * ∏ j ∈ u.1, (|(h.1 j : ℝ)| ^ (2 : ℝ))⁻¹) :=
    mul_le_mul hEp₁ hEp₂ (Real.rpow_nonneg hE_pos.le _)
      (mul_nonneg (Real.rpow_nonneg hA_pos.le _)
        (pow_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos hr_pos _).le) _))
  calc κ ^ (-p) * E ^ (-p₁) * E ^ (-p₂)
      = κ ^ (-p) * (E ^ (-p₁) * E ^ (-p₂)) := by ring
    _ ≤ κ ^ (-p) * ((A ^ (-p₁) * (r ^ p₁)⁻¹ ^ ((m : ℕ) + 1)) *
          (c₁ ^ (-p₂) * ∏ j ∈ u.1, (|(h.1 j : ℝ)| ^ (2 : ℝ))⁻¹)) :=
        mul_le_mul_of_nonneg_left hmul12 (Real.rpow_nonneg hκ_pos.le _)
    _ = (C * (r ^ p₁)⁻¹ ^ ((m : ℕ) + 1)) * ∏ j ∈ u.1, (|(h.1 j : ℝ)| ^ (2 : ℝ))⁻¹ := by
        dsimp [C]; ring

/-- **Sufficiency of exponential coordinate growth and reciprocal exponent summability.**
For non-decreasing positive weight sequences `a, b : ℕ → ℝ` and `ω ∈ (0, 1)`, if
`0 < liminf_{j → ∞} (log(a_j) / (j + 1) : EReal)` and `∑' j, (b_j)⁻¹ < ∞`, then `L²`-approximation
on the weighted exponential Korobov spaces `korobovSol a b ω` satisfies exponential strong
polynomial tractability for some positive exponent `p > 0`. -/
theorem isStronglyTractable_korobovSol_of_liminf_summable
    {a b : ℕ → ℝ} {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1)
    (ha_pos : ∀ j, 0 < a j) (hb_pos : ∀ j, 0 < b j)
    (ha_mono : Monotone a) (hb_mono : Monotone b)
    (ha_liminf : (0 : EReal) < Filter.liminf
      (fun j : ℕ ↦ ((Real.log (a j) / ((j : ℝ) + 1) : ℝ) : EReal)) Filter.atTop)
    (hb_sum : Summable (fun j : ℕ ↦ (b j)⁻¹)) :
    ∃ p : Fin 1 → ℝ, 0 < p 0 ∧
      IsStronglyTractable (s := 1) (korobovSol a b ω) expStrongPolyTractFun p := by
  classical
  obtain ⟨A, hA_pos, r, hr_gt_one, ha_exp⟩ :=
    exists_exp_lower_bound_of_liminf_pos ha_pos ha_mono ha_liminf
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt_one
  let S : ℝ := ∑' j : ℕ, (b j)⁻¹
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (inv_pos.mpr (hb_pos 0))
      (hb_sum.le_tsum 0 fun j _ ↦
        inv_nonneg.mpr ((hb_pos 0).le.trans (hb_mono (Nat.zero_le j))))
  let Z : ℝ := ∑' z : {z : ℤ // z ≠ 0}, (|(z.1 : ℝ)| ^ (2 : ℝ))⁻¹
  have hZ_ge_one : 1 ≤ Z := by
    let z₁ : {z : ℤ // z ≠ 0} := ⟨1, one_ne_zero⟩
    have hz₁_eq : (|(z₁.1 : ℝ)| ^ (2 : ℝ))⁻¹ = 1 := by simp [z₁]
    exact hz₁_eq ▸ summable_abs_nonzero_int_inv_sq.le_tsum z₁
      fun z _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (abs_nonneg _) _)
  have hZ_pos : 0 < Z := zero_lt_one.trans_le hZ_ge_one
  let p₁ : ℝ := (Real.log (4 * Z)) / Real.log r + 1
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr_gt_one
  have hp₁_pos : 0 < p₁ :=
    add_pos (div_pos (Real.log_pos (by linarith)) hlogr_pos) zero_lt_one
  have hr_p₁_gt : 2 * Z < r ^ p₁ := by
    have hlog_lt : Real.log (4 * Z) < Real.log r * p₁ := by
      dsimp [p₁]
      rw [mul_add, mul_div_cancel₀ _ hlogr_pos.ne', mul_one]
      linarith
    have hexp := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log (by positivity), ← Real.rpow_def_of_pos hr_pos] at hexp
    linarith
  let p₂ : ℝ := 2 * S
  let p : ℝ := p₁ + p₂
  have hp_pos : 0 < p := add_pos hp₁_pos (mul_pos zero_lt_two hS_pos)
  let q : ℝ := 2 * Z / r ^ p₁
  have hq_nonneg : 0 ≤ q := div_nonneg (by positivity) (Real.rpow_pos_of_pos hr_pos p₁).le
  have hq_lt_one : q < 1 := (div_lt_one (Real.rpow_pos_of_pos hr_pos p₁)).mpr hr_p₁_gt
  let κ : ℝ := -Real.log ω / 2
  have hκ_pos : 0 < κ := div_pos (neg_pos.mpr (Real.log_neg hω0 hω1)) zero_lt_two
  let c₁ : ℝ := min 1 (a 0) ^ 2 / 2
  have hc₁_pos : 0 < c₁ := div_pos (sq_pos_of_pos (lt_min zero_lt_one (ha_pos 0))) zero_lt_two
  let C : ℝ := κ ^ (-p) * A ^ (-p₁) * c₁ ^ (-p₂)
  have hC_nonneg : 0 ≤ C :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hκ_pos.le _) (Real.rpow_nonneg hA_pos.le _))
      (Real.rpow_nonneg hc₁_pos.le _)
  have hgeom_sum : Summable (fun m : ℕ ↦ C * (Z / r ^ p₁) * q ^ m) :=
    (summable_geometric_of_lt_one hq_nonneg hq_lt_one).mul_left (C * (Z / r ^ p₁))
  refine ⟨fun _ : Fin 1 ↦ p, hp_pos, isStronglyTractable_of_strongTractSumCond
    isTractabilityFun_expStrongPolyTractFun.toIsBaseTractabilityFun
    (isCompactOperator_korobovSol a b ω) (infinite_pos_singularValue_korobovSol a b ω)
    (p := fun _ : Fin 1 ↦ p) ?_⟩
  refine (strongTractSumCond_def (s := 1) (korobovSol a b ω) expStrongPolyTractFun
    (fun _ : Fin 1 ↦ p)).mpr ?_
  have hd_bound : ∀ d : ℕ+,
      Summable (fun h : {h : Fin (d : ℕ) → ℤ // h ≠ 0} ↦
        Real.log ((QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω h.1)⁻¹) ^
          (-p)) ∧
      (∑' h : {h : Fin (d : ℕ) → ℤ // h ≠ 0},
        Real.log ((QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω h.1)⁻¹) ^
          (-p)) ≤ ∑' m : ℕ, C * (Z / r ^ p₁) * q ^ m := by
    intro d
    have hθ_sum_le : ∑ j : Fin (d : ℕ), (b (j : ℕ) * S)⁻¹ ≤ 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ (b j * S)⁻¹),
        Finset.sum_congr rfl (fun j _ ↦ mul_inv (b j) S), ← Finset.sum_mul]
      calc (∑ j ∈ Finset.range (d : ℕ), (b j)⁻¹) * S⁻¹
          ≤ S * S⁻¹ := mul_le_mul_of_nonneg_right
              (hb_sum.sum_le_tsum (Finset.range (d : ℕ)) fun j _ ↦ inv_nonneg.mpr (hb_pos j).le)
              (inv_nonneg.mpr hS_pos.le)
        _ = 1 := mul_inv_cancel₀ hS_pos.ne'
    let g : {h : Fin (d : ℕ) → ℤ // h ≠ 0} → ℝ := fun h ↦
      Real.log ((QMC.korobovInvSqrtWeight (korobovPrefix a d) (korobovPrefix b d) ω h.1)⁻¹) ^ (-p)
    have hg_nn : ∀ h, 0 ≤ g h := fun h ↦
      Real.rpow_nonneg (korobovInvSqrtWeight_inv_log_pos ha_pos hb_pos hω0 hω1 h.2).le _
    let suppOf : {h : Fin (d : ℕ) → ℤ // h ≠ 0} → {u : Finset (Fin (d : ℕ)) // u.Nonempty} :=
      fun h ↦ ⟨Finset.univ.filter (fun j ↦ h.1 j ≠ 0), by
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp h.2
        exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩⟩
    let sigmaEquiv :
        (Σ u : {u : Finset (Fin (d : ℕ)) // u.Nonempty},
          {h : Fin (d : ℕ) → ℤ // ∀ j, h j ≠ 0 ↔ j ∈ u.1}) ≃
        {h : Fin (d : ℕ) → ℤ // h ≠ 0} :=
      { toFun := fun p ↦ ⟨p.2.1, by
          obtain ⟨j₀, hj₀⟩ := p.1.2
          exact fun hzero ↦ (p.2.2 j₀).mpr hj₀ (by simp [hzero])⟩
        invFun := fun h ↦ ⟨suppOf h, ⟨h.1, fun j ↦ by simp [suppOf]⟩⟩
        left_inv := fun p ↦ by
          rcases p with ⟨⟨u, hu⟩, ⟨h, hh⟩⟩
          have hu_eq : Finset.univ.filter (fun j ↦ h j ≠ 0) = u := by ext j; simp [hh j]
          subst hu_eq; rfl
        right_inv := fun _ ↦ rfl }
    have hfiber_sum : ∀ u : {u : Finset (Fin (d : ℕ)) // u.Nonempty},
        Summable (fun h : {h : Fin (d : ℕ) → ℤ // ∀ j, h j ≠ 0 ↔ j ∈ u.1} ↦
          g (sigmaEquiv ⟨u, h⟩)) ∧
        (∑' h : {h : Fin (d : ℕ) → ℤ // ∀ j, h j ≠ 0 ↔ j ∈ u.1},
          g (sigmaEquiv ⟨u, h⟩)) ≤
          C * (r ^ p₁)⁻¹ ^ ((u.1.max' u.2 : ℕ) + 1) * Z ^ ((u.1.max' u.2 : ℕ) + 1) := by
      intro u
      obtain ⟨hprod_s, hprod_eq⟩ := summable_and_tsum_pi_finset_nonzero u.1
      let c_u : ℝ := C * (r ^ p₁)⁻¹ ^ ((u.1.max' u.2 : ℕ) + 1)
      have hc_u_nn : 0 ≤ c_u :=
        mul_nonneg hC_nonneg (pow_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos hr_pos _).le) _)
      have hdom_u : Summable (fun h : {h : Fin (d : ℕ) → ℤ // ∀ j, h j ≠ 0 ↔ j ∈ u.1} ↦
          c_u * ∏ j ∈ u.1, (|(h.1 j : ℝ)| ^ (2 : ℝ))⁻¹) := hprod_s.mul_left c_u
      have hle_u : ∀ h : {h : Fin (d : ℕ) → ℤ // ∀ j, h j ≠ 0 ↔ j ∈ u.1},
          g (sigmaEquiv ⟨u, h⟩) ≤ c_u * ∏ j ∈ u.1, (|(h.1 j : ℝ)| ^ (2 : ℝ))⁻¹ :=
        fun h ↦ korobov_pointwise_log_rpow_le hω0 hω1 ha_pos hb_pos ha_mono hA_pos hr_pos ha_exp
          hS_pos hθ_sum_le hp₁_pos u h
      have hs_u : Summable (fun h : {h : Fin (d : ℕ) → ℤ // ∀ j, h j ≠ 0 ↔ j ∈ u.1} ↦
          g (sigmaEquiv ⟨u, h⟩)) :=
        Summable.of_nonneg_of_le (fun h ↦ hg_nn (sigmaEquiv ⟨u, h⟩)) hle_u hdom_u
      have hcard_le : u.1.card ≤ (u.1.max' u.2 : ℕ) + 1 := by
        have hsub : u.1 ⊆ Finset.Iic (u.1.max' u.2) :=
          fun j hj ↦ Finset.mem_Iic.mpr (Finset.le_max' u.1 j hj)
        have hcard_Iic : (Finset.Iic (u.1.max' u.2)).card = (u.1.max' u.2 : ℕ) + 1 := by
          let m := u.1.max' u.2
          have hins : Finset.Iic m = insert m (Finset.Iio m) := by ext j; simp [le_iff_eq_or_lt]
          rw [hins, Finset.card_insert_of_notMem (by simp), card_fin_Iio m]
        exact (Finset.card_le_card hsub).trans_eq hcard_Iic
      refine ⟨hs_u, ?_⟩
      calc (∑' h : {h : Fin (d : ℕ) → ℤ // ∀ j, h j ≠ 0 ↔ j ∈ u.1}, g (sigmaEquiv ⟨u, h⟩))
          ≤ ∑' h : {h : Fin (d : ℕ) → ℤ // ∀ j, h j ≠ 0 ↔ j ∈ u.1},
              c_u * ∏ j ∈ u.1, (|(h.1 j : ℝ)| ^ (2 : ℝ))⁻¹ :=
            hs_u.tsum_le_tsum hle_u hdom_u
        _ = c_u * Z ^ u.1.card := by rw [tsum_mul_left, hprod_eq]
        _ ≤ c_u * Z ^ ((u.1.max' u.2 : ℕ) + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hZ_ge_one hcard_le) hc_u_nn
    have hsigma_sum : Summable (fun p ↦ g (sigmaEquiv p)) :=
      (summable_sigma_of_nonneg fun p ↦ hg_nn (sigmaEquiv p)).mpr
        ⟨fun u ↦ (hfiber_sum u).1, Summable.of_finite⟩
    have hg_sum : Summable g := sigmaEquiv.summable_iff.mp hsigma_sum
    refine ⟨hg_sum, ?_⟩
    rw [← sigmaEquiv.tsum_eq g, hsigma_sum.tsum_sigma' (fun u ↦ (hfiber_sum u).1), tsum_fintype]
    have hfin_u_le :
        (∑ u : {u : Finset (Fin (d : ℕ)) // u.Nonempty},
          ∑' h : {h : Fin (d : ℕ) → ℤ // ∀ j, h j ≠ 0 ↔ j ∈ u.1}, g (sigmaEquiv ⟨u, h⟩)) ≤
        ∑ m : Fin (d : ℕ), C * (Z / r ^ p₁) * q ^ (m : ℕ) := by
      calc (∑ u : {u : Finset (Fin (d : ℕ)) // u.Nonempty},
            ∑' h : {h : Fin (d : ℕ) → ℤ // ∀ j, h j ≠ 0 ↔ j ∈ u.1}, g (sigmaEquiv ⟨u, h⟩))
          ≤ ∑ u : {u : Finset (Fin (d : ℕ)) // u.Nonempty},
              C * (r ^ p₁)⁻¹ ^ ((u.1.max' u.2 : ℕ) + 1) * Z ^ ((u.1.max' u.2 : ℕ) + 1) :=
            Finset.sum_le_sum fun u _ ↦ (hfiber_sum u).2
        _ = ∑ m : Fin (d : ℕ),
              ∑ u ∈ Finset.univ.filter
                (fun u : {u : Finset (Fin (d : ℕ)) // u.Nonempty} ↦ u.1.max' u.2 = m),
                C * (r ^ p₁)⁻¹ ^ ((m : ℕ) + 1) * Z ^ ((m : ℕ) + 1) := by
            rw [← Finset.sum_fiberwise (s := Finset.univ)
              (g := fun u : {u : Finset (Fin (d : ℕ)) // u.Nonempty} ↦ u.1.max' u.2)]
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun u hu ↦ ?_
            rw [(Finset.mem_filter.mp hu).2]
        _ = ∑ m : Fin (d : ℕ), C * (Z / r ^ p₁) * q ^ (m : ℕ) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard_sub :
                (Finset.univ.filter
                  (fun u : {u : Finset (Fin (d : ℕ)) // u.Nonempty} ↦ u.1.max' u.2 = m)).card =
                2 ^ (m : ℕ) := by
              rw [← card_support_max_eq (d : ℕ) (m := m)]
              have hmap_sub :
                  (Finset.univ.filter
                    (fun u : {u : Finset (Fin (d : ℕ)) // u.Nonempty} ↦ u.1.max' u.2 = m)).map
                    ⟨Subtype.val, Subtype.val_injective⟩ =
                  (Finset.univ : Finset (Finset (Fin (d : ℕ)))).filter
                    (fun u ↦ ∃ hu : u.Nonempty, u.max' hu = m) := by
                ext u
                simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                  Function.Embedding.coeFn_mk, Subtype.exists]
                exact ⟨fun ⟨_, hu, hmax, rfl⟩ ↦ ⟨hu, hmax⟩,
                  fun ⟨hu, hmax⟩ ↦ ⟨u, hu, hmax, rfl⟩⟩
              rw [← hmap_sub, Finset.card_map]
            rw [hcard_sub, Nat.cast_pow, Nat.cast_ofNat]
            dsimp [q]
            rw [div_pow, mul_pow, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, pow_succ, pow_succ]
            ring
    refine hfin_u_le.trans ?_
    rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ C * (Z / r ^ p₁) * q ^ m)]
    exact hgeom_sum.sum_le_tsum (Finset.range (d : ℕ)) fun m _ ↦
      mul_nonneg (mul_nonneg hC_nonneg (div_nonneg hZ_pos.le (Real.rpow_pos_of_pos hr_pos _).le))
        (pow_nonneg hq_nonneg m)
  refine ⟨(paramNonneg_def _).mpr fun _ ↦ hp_pos.le, 1, fun d ↦ ?_,
    ⟨1 + ∑' m : ℕ, C * (Z / r ^ p₁) * q ^ m, ?_⟩⟩
  · rw [PNat.val_ofNat]
    exact korobov_tailSummable_of_nonzero_log_summable d hp_pos ha_pos hb_pos hω0 hω1
      (hd_bound d).1
  · rintro _ ⟨d, rfl⟩
    rw [PNat.val_ofNat]
    exact (korobov_expStrongPoly_tailSum_le d hp_pos ha_pos hb_pos hω0 hω1 (hd_bound d).1).trans
      (add_le_add_right (hd_bound d).2 1)

end Sufficiency

/-! ### 5. Concrete Instantiated Korobov Witnesses -/

section ConcreteWitness

private lemma summable_inv_add_one_sq :
    Summable (fun j : ℕ ↦ (((j : ℝ) + 1) ^ 2)⁻¹) := by
  have hshift :
      (fun j : ℕ ↦ (((j : ℝ) + 1) ^ 2)⁻¹) =
        fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    ext j; push_cast; rfl
  rw [hshift]
  exact (Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective (add_left_injective 1)

/-- Concrete weighted exponential Korobov `L²`-approximation witness with
`a j = exp(j + 1)`, `b j = (j + 1) ^ 2`, and `ω = 1 / 2`: all hypotheses of
`isStronglyTractable_korobovSol_of_liminf_summable` hold (with finite positive `liminf = 1`), so
`korobovSol` satisfies exponential strong polynomial tractability. -/
theorem korobovWitness_isStronglyTractable :
    ∃ p : Fin 1 → ℝ, 0 < p 0 ∧
      IsStronglyTractable (s := 1)
        (korobovSol (fun j ↦ Real.exp ((j : ℝ) + 1)) (fun j ↦ ((j : ℝ) + 1) ^ 2) (1 / 2))
        expStrongPolyTractFun p := by
  refine isStronglyTractable_korobovSol_of_liminf_summable
    (by norm_num) (by norm_num)
    (fun j ↦ Real.exp_pos _)
    (fun j ↦ sq_pos_of_pos (by positivity))
    (fun i j hij ↦ Real.exp_le_exp.mpr (by linarith [Nat.cast_le (α := ℝ).mpr hij]))
    (fun i j hij ↦ pow_le_pow_left₀ (by positivity)
      (by linarith [Nat.cast_le (α := ℝ).mpr hij]) 2)
    ?_ summable_inv_add_one_sq
  have hconst :
      (fun j : ℕ ↦
        ((Real.log (Real.exp ((j : ℝ) + 1)) / ((j : ℝ) + 1) : ℝ) : EReal)) =
      fun _ ↦ ((1 : ℝ) : EReal) := by
    ext j
    rw [Real.log_exp, div_self (by positivity)]
  rw [hconst, Filter.liminf_const]
  exact EReal.coe_pos.mpr zero_lt_one

/-- Super-exponential weighted Korobov `L²`-approximation witness with
`a j = exp((j + 1) ^ 2)`, `b j = (j + 1) ^ 2`, and `ω = 1 / 2`: here
`log(a j) / (j + 1) = j + 1 → ∞` has `EReal`-valued `liminf = ⊤ > 0`, confirming that
`isStronglyTractable_korobovSol_of_liminf_summable` covers super-exponential weight growth. -/
theorem korobovSuperExpWitness_isStronglyTractable :
    ∃ p : Fin 1 → ℝ, 0 < p 0 ∧
      IsStronglyTractable (s := 1)
        (korobovSol (fun j ↦ Real.exp (((j : ℝ) + 1) ^ 2)) (fun j ↦ ((j : ℝ) + 1) ^ 2) (1 / 2))
        expStrongPolyTractFun p := by
  refine isStronglyTractable_korobovSol_of_liminf_summable
    (by norm_num) (by norm_num)
    (fun j ↦ Real.exp_pos _)
    (fun j ↦ sq_pos_of_pos (by positivity))
    (fun i j hij ↦ Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity)
      (by linarith [Nat.cast_le (α := ℝ).mpr hij]) 2))
    (fun i j hij ↦ pow_le_pow_left₀ (by positivity)
      (by linarith [Nat.cast_le (α := ℝ).mpr hij]) 2)
    ?_ summable_inv_add_one_sq
  have htend :
      Tendsto (fun j : ℕ ↦
        ((Real.log (Real.exp (((j : ℝ) + 1) ^ 2)) / ((j : ℝ) + 1) : ℝ) : EReal))
        atTop (𝓝 ⊤) := by
    have heq :
        (fun j : ℕ ↦
          ((Real.log (Real.exp (((j : ℝ) + 1) ^ 2)) / ((j : ℝ) + 1) : ℝ) : EReal)) =
        Real.toEReal ∘ fun j : ℕ ↦ (j : ℝ) + 1 := by
      ext j
      dsimp only [Function.comp_apply]
      rw [Real.log_exp, sq, mul_div_cancel_right₀ _ (by positivity)]
    rw [heq]
    exact EReal.tendsto_coe_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rw [htend.liminf_eq]
  exact EReal.zero_lt_top

end ConcreteWitness

end Papers.arxiv_2310_17777
