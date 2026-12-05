module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.LatticeFourier.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Algebra.Module.ZLattice.Scaling

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# Periodic Energy, Lattice Symmetries, Fourier Series, and Polynomial Structure

Formalizes the foundational lattice, periodic energy, Fourier-analytic, and symmetrized polynomial
structures from Section 1 and Sections 2.1–2.2 of Hardin and Tenpas, *Universally Optimal Periodic
Configurations in the Plane* (`arXiv:2307.15822v4`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_15822.periodicEnergy`, `Papers.arxiv_2307_15822.minPeriodicEnergy`,
  `Papers.arxiv_2307_15822.IsOptimalConfig`, `Papers.arxiv_2307_15822.IsRapidDecay`,
  `Papers.arxiv_2307_15822.periodizePotential`,
  `Papers.arxiv_2307_15822.gaussianPeriodicPotential`,
  `Papers.arxiv_2307_15822.summable_gaussianPeriodicPotential`,
  `Papers.arxiv_2307_15822.IsCosetReps`,
  `Papers.arxiv_2307_15822.IsLatticeUniversallyOptimal`,
  `Papers.arxiv_2307_15822.IsUniversallyOptimalLattice`.
* `Papers.arxiv_2307_15822.pointSymGroup`, `Papers.arxiv_2307_15822.coordRefl`,
  `Papers.arxiv_2307_15822.coordReflGroup`, `Papers.arxiv_2307_15822.rectLattice`,
  `Papers.arxiv_2307_15822.dual_rectLattice`.
* `Papers.arxiv_2307_15822.periodizePotential_sym_add`,
  `Papers.arxiv_2307_15822.fourierCoeff`, `Papers.arxiv_2307_15822.IsCPSD`,
  `Papers.arxiv_2307_15822.symmetrizeFunc`, `Papers.arxiv_2307_15822.isCPSD_symmetrizeFunc`,
  `Papers.arxiv_2307_15822.groupCfs`, `Papers.arxiv_2307_15822.groupCfs_integral`.
* `Papers.arxiv_2307_15822.symBasis`, `Papers.arxiv_2307_15822.cosTransform`,
  `Papers.arxiv_2307_15822.invCosTransform`, `Papers.arxiv_2307_15822.rectvars`,
  `Papers.arxiv_2307_15822.symPoly`, `Papers.arxiv_2307_15822.eval_symPoly`,
  `Papers.arxiv_2307_15822.polystruct`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.15822v4`):
* Section 1 (`\eqref{minEndef}`, `\eqref{Ffdef}`, `\eqref{genConfig}`):
  `periodicEnergy`, `minPeriodicEnergy`, `IsOptimalConfig`, `IsRapidDecay`, `periodizePotential`,
  `gaussianPeriodicPotential`, `IsCosetReps`, `IsLatticeUniversallyOptimal`,
  `IsUniversallyOptimalLattice`.
* Section 2.1 (`\label{lattbasics}`, `\eqref{FExp}`): `pointSymGroup`, `pointSymGroup_dual`,
  `fourierCoeff`, `IsCPSD`, `fourierCoeff_eq_of_hasSum_fourier`.
* Section 2.2 (`\label{G2invariance}`, `\eqref{CCdef}`, `\eqref{Ttransformation}`,
  `\eqref{tildeP}`): `periodizePotential_sym_add`,
  `groupCfs`, `groupCfs_integral`, `symBasis`, `rectLattice`, `coordReflGroup`, `rectvars`,
  `cosTransform`, `invCosTransform`, `symPoly`, `eval_symPoly`, `polystruct`.
* Section 2.3 Remark: `symmetrizeFunc`, `isCPSD_symmetrizeFunc`,
  `symmetrizeFunc_le`.

## Formalization Notes

None (in `\label{G2invariance}`, line 390 writes `x \in \R^2` for a lattice in `\R^d`; formalized
at natural dimension `d` in `periodizePotential_sym_add`, and in line 371 the integrand factor
`e^{-2\pi i v \cdot x} \, dx` is included in `fourierCoeff`).
-/

@[expose] public section

namespace Papers.arxiv_2307_15822

noncomputable section

open MeasureTheory Module Submodule
open scoped InnerProductSpace Pointwise ENNReal

/-! ### 1. Periodic Energy, Periodized Potentials, and Universal Optimality -/

section EnergyDefs

/-- Periodic `F`-energy `∑_{i} ∑_{j ≠ i} F (ω i - ω j)` of an `n`-point configuration `ω` in
`EuclideanSpace ℝ (Fin d)`. -/
def periodicEnergy {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F (ω i - ω j)

/-- Definitional unfolding of `periodicEnergy`. -/
theorem periodicEnergy_def {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) :
    periodicEnergy F ω = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F (ω i - ω j) := rfl

/-- Minimal discrete `n`-point periodic `F`-energy in `EuclideanSpace ℝ (Fin d)`. -/
def minPeriodicEnergy {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) : ℝ :=
  sInf {E | ∃ ω : Fin n → EuclideanSpace ℝ (Fin d), E = periodicEnergy F ω}

/-- Definitional unfolding of `minPeriodicEnergy`. -/
theorem minPeriodicEnergy_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) :
    minPeriodicEnergy F n =
      sInf {E | ∃ ω : Fin n → EuclideanSpace ℝ (Fin d), E = periodicEnergy F ω} := rfl

/-- An `n`-point configuration `ω` is `F`-optimal if it minimizes `periodicEnergy F` among all
`n`-point configurations in `EuclideanSpace ℝ (Fin d)`. -/
def IsOptimalConfig {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ ω' : Fin n → EuclideanSpace ℝ (Fin d), periodicEnergy F ω ≤ periodicEnergy F ω'

@[simp]
theorem isOptimalConfig_iff {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) : IsOptimalConfig F ω ↔
      ∀ ω' : Fin n → EuclideanSpace ℝ (Fin d), periodicEnergy F ω ≤ periodicEnergy F ω' := Iff.rfl

/-- Every `F`-optimal configuration achieves `minPeriodicEnergy F n`. -/
theorem IsOptimalConfig.eq_minPeriodicEnergy {d n : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {ω : Fin n → EuclideanSpace ℝ (Fin d)} (h : IsOptimalConfig F ω) :
    periodicEnergy F ω = minPeriodicEnergy F n :=
  le_antisymm (le_csInf ⟨_, ω, rfl⟩ fun _ ⟨_, hE⟩ ↦ hE ▸ h _)
    (csInf_le ⟨periodicEnergy F ω, fun _ ⟨_, hE⟩ ↦ hE ▸ h _⟩ ⟨ω, rfl⟩)

/-- A nonnegative radial profile `f : ℝ → ℝ` has `d`-rapid decay if `f (r ^ 2) ≤ C * r ^ (-s)`
for some `s > d`, `C > 0`, and all `r ≥ R > 0`. -/
def IsRapidDecay (d : ℕ) (f : ℝ → ℝ) : Prop :=
  (∀ r ≥ 0, 0 ≤ f r) ∧ ∃ s > (d : ℝ), ∃ C > 0, ∃ R > 0, ∀ r ≥ R, f (r ^ 2) ≤ C * r ^ (-s)

@[simp]
theorem isRapidDecay_iff (d : ℕ) (f : ℝ → ℝ) : IsRapidDecay d f ↔ (∀ r ≥ 0, 0 ≤ f r) ∧
    ∃ s > (d : ℝ), ∃ C > 0, ∃ R > 0, ∀ r ≥ R, f (r ^ 2) ≤ C * r ^ (-s) := Iff.rfl

/-- Every Gaussian radial profile `r ↦ exp (-a * r)` (`a > 0`) has `d`-rapid decay. -/
theorem isRapidDecay_exp (d : ℕ) {a : ℝ} (ha : 0 < a) :
    IsRapidDecay d (fun r ↦ Real.exp (-a * r)) := by
  refine ⟨fun _ _ ↦ (Real.exp_pos _).le, ((2 * (d + 1) : ℕ) : ℝ), by push_cast; linarith,
    ((d + 1).factorial : ℝ) / a ^ (d + 1), by positivity, 1, one_pos, fun r hr ↦ ?_⟩
  have h1 : Real.exp (-a * r ^ 2) = (Real.exp (a * r ^ 2))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  have h2 : (Real.exp (a * r ^ 2))⁻¹ ≤ ((d + 1).factorial : ℝ) / (a * r ^ 2) ^ (d + 1) := by
    rw [inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    exact Real.pow_div_factorial_le_exp (a * r ^ 2) (mul_nonneg ha.le (sq_nonneg r)) (d + 1)
  refine h1.le.trans (h2.trans_eq ?_)
  rw [mul_pow, ← pow_mul, mul_comm 2 (d + 1), div_mul_eq_div_div, div_eq_mul_inv,
    ← Real.rpow_natCast r, Real.rpow_neg (by linarith)]

/-- The `Λ`-periodization `F_{f, Λ}(x) = ∑' v : Λ, f (‖x + v‖ ^ 2)` of a profile `f : ℝ → ℝ`. -/
def periodizePotential {d : ℕ} (f : ℝ → ℝ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' v : Λ, f (‖x + (v : EuclideanSpace ℝ (Fin d))‖ ^ 2)

/-- Definitional unfolding of `periodizePotential`. -/
theorem periodizePotential_def {d : ℕ} (f : ℝ → ℝ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    periodizePotential f Λ x = ∑' v : Λ, f (‖x + (v : EuclideanSpace ℝ (Fin d))‖ ^ 2) := rfl

/-- Summability of the lattice series defining `periodizePotential f Λ x` under `IsRapidDecay`. -/
theorem summable_periodizePotential_of_isRapidDecay {d : ℕ} {f : ℝ → ℝ} (hf : IsRapidDecay d f)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (x : EuclideanSpace ℝ (Fin d)) :
    Summable fun v : Λ ↦ f (‖x + (v : EuclideanSpace ℝ (Fin d))‖ ^ 2) := by
  obtain ⟨hf_nn, s, hs, C, _, R, _, hbound⟩ := hf
  have hrank : Module.finrank ℤ Λ = d := by rw [ZLattice.rank ℝ Λ, finrank_euclideanSpace_fin]
  refine Summable.of_norm_bounded_eventually
    ((ZLattice.summable_norm_sub_rpow Λ (-s) (by rw [hrank]; linarith) (-x)).mul_left C) ?_
  have hfin : (Metric.closedBall (-x) R ∩ (Λ : Set (EuclideanSpace ℝ (Fin d)))).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall Λ.toAddSubgroup.isClosed_of_discreteTopology
  have hfin' : Set.Finite {v : Λ | (v : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall (-x) R} :=
    (hfin.preimage Subtype.coe_injective.injOn).subset fun v hv ↦ ⟨hv, v.2⟩
  filter_upwards [hfin'.compl_mem_cofinite] with v hv
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm,
    sub_neg_eq_add, not_le] at hv
  rw [Real.norm_of_nonneg (hf_nn _ (sq_nonneg _)), sub_neg_eq_add, add_comm]; exact hbound _ hv.le

/-- The Gaussian `Λ`-periodic potential `F_{a, Λ}(x) = ∑_{v ∈ Λ} exp (-a ‖x + v‖^2)`. -/
def gaussianPeriodicPotential {d : ℕ} (a : ℝ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  periodizePotential (fun r ↦ Real.exp (-a * r)) Λ x

/-- Definitional unfolding of `gaussianPeriodicPotential`. -/
theorem gaussianPeriodicPotential_def {d : ℕ} (a : ℝ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianPeriodicPotential a Λ x = periodizePotential (fun r ↦ Real.exp (-a * r)) Λ x := rfl

/-- Summability of the Gaussian lattice series for `a > 0`. -/
theorem summable_gaussianPeriodicPotential {d : ℕ} {a : ℝ} (ha : 0 < a)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ]
    (x : EuclideanSpace ℝ (Fin d)) :
    Summable fun v : Λ ↦ Real.exp (-a * ‖x + (v : EuclideanSpace ℝ (Fin d))‖ ^ 2) :=
  ZLattice.summable_exp_neg_mul_norm_add_sq Λ ha x

/-- Strict positivity of `gaussianPeriodicPotential a Λ x` for `a > 0`. -/
theorem gaussianPeriodicPotential_pos {d : ℕ} {a : ℝ} (ha : 0 < a)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ]
    (x : EuclideanSpace ℝ (Fin d)) : 0 < gaussianPeriodicPotential a Λ x :=
  lt_of_lt_of_le (Real.exp_pos _) ((summable_gaussianPeriodicPotential ha Λ x).le_tsum (0 : Λ)
    fun _ _ ↦ (Real.exp_pos _).le)

/-- `ω : Fin κ → EuclideanSpace ℝ (Fin d)` is a complete system of coset representatives for
`Λ ⧸ Φ`. -/
def IsCosetReps {d κ : ℕ} (Φ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (ω : Fin κ → EuclideanSpace ℝ (Fin d)) : Prop := (∀ i, ω i ∈ Λ) ∧ ∀ x ∈ Λ, ∃! i, x - ω i ∈ Φ

@[simp]
theorem isCosetReps_iff {d κ : ℕ} (Φ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (ω : Fin κ → EuclideanSpace ℝ (Fin d)) :
    IsCosetReps Φ Λ ω ↔ (∀ i, ω i ∈ Λ) ∧ ∀ x ∈ Λ, ∃! i, x - ω i ∈ Φ := Iff.rfl

/-- `IsCosetReps Φ Λ ω` holds iff `ω` induces a bijection onto `Λ ⧸ Φ.submoduleOf Λ`. -/
theorem isCosetReps_iff_bijective_quotient {d κ : ℕ}
    {Φ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))} (_hΦΛ : Φ ≤ Λ)
    (ω : Fin κ → EuclideanSpace ℝ (Fin d)) :
    IsCosetReps Φ Λ ω ↔ ∃ h : ∀ i, ω i ∈ Λ, Function.Bijective
      (fun i ↦ Submodule.Quotient.mk (p := Φ.submoduleOf Λ) ⟨ω i, h i⟩) := by
  constructor
  · rintro ⟨hmem, huniq⟩; refine ⟨hmem, fun i j hij ↦ (huniq (ω i) (hmem i)).unique (by simp)
      ((Submodule.Quotient.eq (Φ.submoduleOf Λ)).mp hij), fun q ↦ ?_⟩
    induction q using Submodule.Quotient.induction_on with | _ x =>
    obtain ⟨i, hi, _⟩ := huniq x.1 x.2
    exact ⟨i, eq_comm.mp ((Submodule.Quotient.eq (Φ.submoduleOf Λ)).mpr hi)⟩
  · rintro ⟨hmem, hinj, hsurj⟩; refine ⟨hmem, fun x hx ↦ ?_⟩
    obtain ⟨i, hi⟩ := hsurj (Submodule.Quotient.mk ⟨x, hx⟩)
    have hi' : x - ω i ∈ Φ := by
      rw [← neg_sub (ω i) x]; exact neg_mem ((Submodule.Quotient.eq (Φ.submoduleOf Λ)).mp hi)
    refine ⟨i, hi', fun j hj ↦ hinj ((Submodule.Quotient.eq (Φ.submoduleOf Λ)).mpr ?_)⟩
    change ω j - ω i ∈ Φ; rw [show ω j - ω i = (x - ω i) - (x - ω j) by abel]
    exact sub_mem hi' hj

/-- A configuration `ω` is `Λ`-universally optimal if it is `F_{a, Λ}`-optimal for all `a > 0`. -/
def IsLatticeUniversallyOptimal {d n : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ a > 0, IsOptimalConfig (gaussianPeriodicPotential a Λ) ω

@[simp]
theorem isLatticeUniversallyOptimal_iff {d n : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) : IsLatticeUniversallyOptimal Λ ω ↔
      ∀ a > 0, IsOptimalConfig (gaussianPeriodicPotential a Λ) ω := Iff.rfl

/-- A lattice `Λ` is universally optimal if every set of coset representatives for `Λ ⧸ Φ` over
every full-rank sublattice `Φ ≤ Λ` is `Φ`-universally optimal. -/
def IsUniversallyOptimalLattice {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Φ],
    IsZLattice ℝ Φ → Φ ≤ Λ → ∀ (n : ℕ) (ω : Fin n → EuclideanSpace ℝ (Fin d)),
      IsCosetReps Φ Λ ω → IsLatticeUniversallyOptimal Φ ω

theorem isUniversallyOptimalLattice_iff {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) :
    IsUniversallyOptimalLattice Λ ↔ ∀ (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
      [DiscreteTopology Φ], IsZLattice ℝ Φ → Φ ≤ Λ → ∀ (n : ℕ)
      (ω : Fin n → EuclideanSpace ℝ (Fin d)),
        IsCosetReps Φ Λ ω → IsLatticeUniversallyOptimal Φ ω := Iff.rfl

/-- Equivalence between full-rank sublattice quantification and finite-index sublattice
quantification in `IsUniversallyOptimalLattice`. -/
theorem isUniversallyOptimalLattice_iff_finiteIndex {d : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    IsUniversallyOptimalLattice Λ ↔ ∀ (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d))),
      Φ ≤ Λ → (Φ.submoduleOf Λ).toAddSubgroup.FiniteIndex → ∀ (n : ℕ)
      (ω : Fin n → EuclideanSpace ℝ (Fin d)),
        IsCosetReps Φ Λ ω → IsLatticeUniversallyOptimal Φ ω := by
  refine ⟨fun h Φ hΦ hfin n ω hω ↦ ?_, fun h Φ _ _ hΦ n ω hω ↦ ?_⟩
  · have : DiscreteTopology Φ := DiscreteTopology.of_continuous_injective
      (continuous_inclusion hΦ) (Submodule.inclusion_injective hΦ)
    refine h Φ ⟨?_⟩ hΦ n ω hω; rw [eq_top_iff, ← IsZLattice.span_top (K := ℝ) (L := Λ)]
    intro x hx; refine Submodule.span_induction (fun y hy ↦ ?_) (zero_mem _)
      (fun _ _ _ _ ↦ add_mem) (fun r _ _ ↦ Submodule.smul_mem _ r) hx
    have : Finite (↥Λ ⧸ (Φ.submoduleOf Λ).toAddSubgroup) :=
      AddSubgroup.finite_quotient_of_finiteIndex
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦
      QuotientAddGroup.mk (s := (Φ.submoduleOf Λ).toAddSubgroup) (k • (⟨y, hy⟩ : Λ)))
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
    have hmem : (b - a) • (⟨y, hy⟩ : Λ) ∈ Φ.submoduleOf Λ := by
      change (b - a) • (⟨y, hy⟩ : Λ) ∈ (Φ.submoduleOf Λ).toAddSubgroup
      rw [sub_nsmul _ hlt.le, add_comm]; exact QuotientAddGroup.eq.mp heq
    have hmy : ((b - a : ℕ) : ℝ) • y ∈ Φ := by rw [Nat.cast_smul_eq_nsmul]; exact hmem
    rw [show y = ((b - a : ℕ) : ℝ)⁻¹ • (((b - a : ℕ) : ℝ) • y) by
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hlt)), one_smul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmy)
  · have : Finite (↥Λ ⧸ (Φ.submoduleOf Λ).toAddSubgroup) := Finite.of_equiv (Fin n)
      (Equiv.ofBijective _ ((isCosetReps_iff_bijective_quotient hΦ ω).mp hω).choose_spec)
    exact h Φ hΦ ⟨by rw [AddSubgroup.index_eq_card]; exact Nat.card_pos.ne'⟩ n ω hω

end EnergyDefs

/-! ### 2. Lattice Symmetry Groups and Rectangular Lattices -/

section PointSymmetry

/-- The point symmetry group `G_Λ` of linear isometries mapping `Λ` onto `Λ`. -/
def pointSymGroup {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) :
    Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) where
  carrier := {σ | ∀ v, σ v ∈ Λ ↔ v ∈ Λ}
  one_mem' _ := Iff.rfl
  mul_mem' := fun {σ τ} hσ hτ v ↦ (hσ (τ v)).trans (hτ v)
  inv_mem' := fun {σ} hσ v ↦ by
    change σ.symm v ∈ Λ ↔ v ∈ Λ; rw [← hσ (σ.symm v), σ.apply_symm_apply]

@[simp] theorem mem_pointSymGroup_iff {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    σ ∈ pointSymGroup Λ ↔ ∀ v, σ v ∈ Λ ↔ v ∈ Λ := Iff.rfl

/-- Every point symmetry of `Λ` preserves the dual lattice `ZLattice.dual Λ`. -/
theorem pointSymGroup_le_pointSymGroup_dual {d : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) :
    pointSymGroup Λ ≤ pointSymGroup (ZLattice.dual Λ) := by
  intro σ hσ v; rw [mem_pointSymGroup_iff] at hσ; simp only [ZLattice.mem_dual]
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · obtain ⟨m, hm⟩ := h (σ y) ((hσ y).mpr hy); exact ⟨m, by rwa [σ.inner_map_map] at hm⟩
  · obtain ⟨m, hm⟩ := h (σ.symm y) (by rwa [← hσ (σ.symm y), σ.apply_symm_apply])
    exact ⟨m, by rwa [← σ.inner_map_map v (σ.symm y), σ.apply_symm_apply] at hm⟩

/-- The point symmetry group of `ZLattice.dual Λ` equals `pointSymGroup Λ`. -/
@[simp] theorem pointSymGroup_dual {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    pointSymGroup (ZLattice.dual Λ) = pointSymGroup Λ := by
  refine le_antisymm (fun σ hσ ↦ ?_) (pointSymGroup_le_pointSymGroup_dual Λ)
  have hdd := pointSymGroup_le_pointSymGroup_dual (ZLattice.dual Λ) hσ
  rwa [ZLattice.dual_dual] at hdd

/-- Nonzero scalar dilation preserves `pointSymGroup`. -/
@[simp] theorem pointSymGroup_smul {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    {c : ℝ} (hc : c ≠ 0) : pointSymGroup (c • Λ) = pointSymGroup Λ := by
  ext σ; simp only [mem_pointSymGroup_iff, Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨fun h v ↦ by simpa [map_smul, hc] using h (c • v), fun h v ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw, hwv⟩; refine ⟨σ.symm w, (h _).mp (by rwa [σ.apply_symm_apply]), ?_⟩
    apply σ.injective; rw [map_smul, σ.apply_symm_apply, hwv]
  · rintro ⟨w, hw, rfl⟩; exact ⟨σ w, (h w).mpr hw, (map_smul σ c w).symm⟩

/-- Action of `pointSymGroup Λ` on `ZLattice.dual Λ`. -/
instance instMulActionPointSymGroupDual {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) :
    MulAction (pointSymGroup Λ) (ZLattice.dual Λ) where
  smul σ v := ⟨σ.1 v.1, (pointSymGroup_le_pointSymGroup_dual Λ σ.2 v.1).mpr v.2⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

@[simp] theorem coe_pointSym_smul_dual {d : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    (σ : pointSymGroup Λ) (v : ZLattice.dual Λ) :
    ((σ • v : ZLattice.dual Λ) : EuclideanSpace ℝ (Fin d)) =
      σ.1 (v : EuclideanSpace ℝ (Fin d)) := rfl

@[simp] theorem pointSym_smul_dual_zero {d : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    (σ : pointSymGroup Λ) : (σ • (0 : ZLattice.dual Λ)) = 0 := Subtype.ext (map_zero σ.1)

/-- The point symmetry group of a full lattice is finite. -/
theorem finite_pointSymGroup {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] : Finite (pointSymGroup Λ) := by
  classical
  have := ZLattice.module_free ℝ Λ
  let bR := (Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ Λ
  let S (i : Module.Free.ChooseBasisIndex ℤ Λ) : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall 0 ‖bR i‖ ∩ (Λ : Set (EuclideanSpace ℝ (Fin d)))
  have : ∀ i, Finite (S i) := fun i ↦ (Metric.finite_isBounded_inter_isClosed
    DiscreteTopology.isDiscrete Metric.isBounded_closedBall
    Λ.toAddSubgroup.isClosed_of_discreteTopology).to_subtype
  let f : pointSymGroup Λ → ∀ i, S i := fun σ i ↦ ⟨σ.1 (bR i),
    ⟨by simp [Metric.mem_closedBall, dist_zero_right],
      ((mem_pointSymGroup_iff Λ σ.1).mp σ.2 (bR i)).mpr (by simp [bR])⟩⟩
  refine Finite.of_injective f fun σ₁ σ₂ h ↦ ?_; ext x i
  exact congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i)
    (LinearMap.congr_fun (bR.ext fun j ↦ congrArg Subtype.val (congrFun h j)) x)

/-- Noncomputable `Fintype` instance on `pointSymGroup Λ` for a full lattice `Λ`. -/
instance instFintypePointSymGroup {d : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    Fintype (pointSymGroup Λ) := @Fintype.ofFinite _ (finite_pointSymGroup Λ)

/-- Coordinate sign-flip isometry determined by `ε : Fin d → Bool`. -/
def signFlip {d : ℕ} (ε : Fin d → Bool) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 fun i ↦ if ε i then -x i else x i
  invFun x := WithLp.toLp 2 fun i ↦ if ε i then -x i else x i
  map_add' x y := by ext i; dsimp; split_ifs <;> ring
  map_smul' r x := by ext i; dsimp; split_ifs <;> ring
  left_inv x := by ext i; dsimp; split_ifs <;> simp
  right_inv x := by ext i; dsimp; split_ifs <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp; split_ifs <;> simp

@[simp] theorem signFlip_apply {d : ℕ} (ε : Fin d → Bool) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : signFlip ε x i = if ε i then -x i else x i := rfl

/-- Coordinate reflection `R_j` negating the `j`-th coordinate and fixing all others. -/
def coordRefl {d : ℕ} (j : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := signFlip (fun i ↦ decide (i = j))

@[simp] theorem coordRefl_apply {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    coordRefl j x i = if i = j then -x i else x i := by simp [coordRefl]

@[simp] theorem coordRefl_symm {d : ℕ} (j : Fin d) : (coordRefl j).symm = coordRefl j := by
  ext x i; rfl

/-- The coordinate reflection group `H` of order `2 ^ d` generated by `{coordRefl j | j}`. -/
def coordReflGroup (d : ℕ) :
    Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :=
  Subgroup.closure (Set.range coordRefl)

/-- Every coordinate reflection `coordRefl j` belongs to `coordReflGroup d`. -/
theorem coordRefl_mem_coordReflGroup {d : ℕ} (j : Fin d) :
    coordRefl j ∈ coordReflGroup d := Subgroup.subset_closure ⟨j, rfl⟩

private theorem signFlip_false (d : ℕ) : signFlip (fun _ : Fin d ↦ false) = 1 := by ext x i; simp

private theorem signFlip_mul {d : ℕ} (ε₁ ε₂ : Fin d → Bool) :
    signFlip ε₁ * signFlip ε₂ = signFlip (fun i ↦ xor (ε₁ i) (ε₂ i)) := by
  ext x i; change signFlip ε₁ (signFlip ε₂ x) i = _; simp only [signFlip_apply]
  cases ε₁ i <;> cases ε₂ i <;> simp

/-- Every coordinate sign flip belongs to `coordReflGroup d`. -/
theorem signFlip_mem_coordReflGroup {d : ℕ} (ε : Fin d → Bool) :
    signFlip ε ∈ coordReflGroup d := by
  have hrec : ∀ (l : List (Fin d)), l.Nodup →
      (l.map coordRefl).prod = signFlip (fun i ↦ decide (i ∈ l)) := fun l hl ↦ by
    induction l with
    | nil => simpa using (signFlip_false d).symm
    | cons j l ih =>
      rw [List.nodup_cons] at hl; rw [List.map_cons, List.prod_cons, ih hl.2,
        show coordRefl j = signFlip (fun i ↦ decide (i = j)) from rfl, signFlip_mul]
      congr 1; ext i; by_cases hij : i = j <;> by_cases hil : i ∈ l <;> simp [hij, hil, hl.1]
  rw [← show (((List.finRange d).filter fun i ↦ ε i).map coordRefl).prod = signFlip ε by
    rw [hrec _ ((List.nodup_finRange d).filter _)]; congr 1; ext i; simp [List.mem_filter]]
  exact (coordReflGroup d).list_prod_mem fun _ h ↦
    let ⟨j, _, hj⟩ := List.mem_map.mp h; hj ▸ coordRefl_mem_coordReflGroup j

private theorem mem_coordReflGroup_iff_exists_signFlip {d : ℕ}
    (σ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    σ ∈ coordReflGroup d ↔ ∃ ε : Fin d → Bool, signFlip ε = σ := by
  refine ⟨fun h ↦ ?_, fun ⟨ε, hε⟩ ↦ hε ▸ signFlip_mem_coordReflGroup ε⟩
  induction h using Subgroup.closure_induction with
  | mem _ hx => obtain ⟨j, rfl⟩ := hx; exact ⟨_, rfl⟩
  | one => exact ⟨_, signFlip_false d⟩
  | mul _ _ _ _ ih1 ih2 =>
    obtain ⟨ε₁, rfl⟩ := ih1; obtain ⟨ε₂, rfl⟩ := ih2; exact ⟨_, (signFlip_mul ε₁ ε₂).symm⟩
  | inv _ _ ih =>
    obtain ⟨ε, rfl⟩ := ih; refine ⟨ε, (inv_eq_of_mul_eq_one_right ?_).symm⟩
    rw [signFlip_mul]; convert signFlip_false d using 2; ext i; simp

/-- Canonical bijection between `Fin d → Bool` and `coordReflGroup d`. -/
def equivBoolCoordReflGroup (d : ℕ) : (Fin d → Bool) ≃ coordReflGroup d where
  toFun ε := ⟨signFlip ε, signFlip_mem_coordReflGroup ε⟩
  invFun σ := fun i ↦ decide (σ.1 (EuclideanSpace.single i (1 : ℝ)) i = -1)
  left_inv ε := by ext i; simp only [signFlip_apply, PiLp.single_apply]; cases ε i <;> norm_num
  right_inv σ := by
    obtain ⟨ε, hε⟩ := (mem_coordReflGroup_iff_exists_signFlip σ.1).mp σ.2
    refine Subtype.ext ?_; simp_rw [← hε]; ext x i
    simp only [signFlip_apply, PiLp.single_apply]; cases ε i <;> norm_num

/-- `Fintype` instance on `coordReflGroup d` induced by `equivBoolCoordReflGroup`. -/
instance instFintypeCoordReflGroup (d : ℕ) : Fintype (coordReflGroup d) :=
  Fintype.ofEquiv (Fin d → Bool) (equivBoolCoordReflGroup d)

@[simp] theorem card_coordReflGroup (d : ℕ) : Fintype.card (coordReflGroup d) = 2 ^ d := by
  rw [Fintype.card_congr (equivBoolCoordReflGroup d).symm, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

/-- The rectangular lattice `a₁ ℤ × ... × a_d ℤ ⊆ EuclideanSpace ℝ (Fin d)`. -/
def rectLattice {d : ℕ} (a : Fin d → ℝ) : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℤ (Set.range fun j ↦ (a j) • EuclideanSpace.single j (1 : ℝ))

/-- Definitional unfolding of `rectLattice`. -/
theorem rectLattice_def {d : ℕ} (a : Fin d → ℝ) : rectLattice a =
    Submodule.span ℤ (Set.range fun j ↦ (a j) • EuclideanSpace.single j (1 : ℝ)) := rfl

/-- Coordinate characterization of membership in `rectLattice a`. -/
theorem mem_rectLattice_iff {d : ℕ} (a : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ rectLattice a ↔ ∃ k : Fin d → ℤ, ∀ j, v j = (k j : ℝ) * a j := by
  rw [rectLattice_def, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, fun j ↦ by rw [← hk]; simp [Pi.single_apply, mul_comm]⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by ext j; simp [Pi.single_apply, hk j, mul_comm]⟩⟩

private def rectBasis {d : ℕ} {a : Fin d → ℝ} (ha : ∀ j, a j ≠ 0) :
    Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.unitsSMul fun j ↦ Units.mk0 (a j) (ha j)

/-- Discrete topology on `rectLattice a`. -/
instance instDiscreteTopologyRectLattice {d : ℕ} (a : Fin d → ℝ) :
    DiscreteTopology (rectLattice a) := by
  classical
  let s : Finset (Fin d) := Finset.univ.filter fun j ↦ a j ≠ 0
  let r : ℝ := if h : s.Nonempty then s.inf' h (fun j ↦ |a j|) else 1
  have hr : 0 < r := by
    dsimp only [r]; split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr fun j hj ↦ abs_pos.mpr (Finset.mem_filter.mp hj).2
    · exact zero_lt_one
  refine DiscreteTopology.of_forall_le_norm hr fun v hv ↦ ?_; by_contra! hlt; apply hv; ext j
  obtain ⟨k, hk⟩ := (mem_rectLattice_iff a v.1).mp v.2
  rw [show (0 : rectLattice a).1 j = 0 from rfl, hk j]
  by_cases haj : a j = 0
  · simp [haj]
  · have hj : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, haj⟩
    have hr_le : r ≤ |a j| := by
      dsimp only [r]; split_ifs with hs
      · exact Finset.inf'_le _ hj
      · exact absurd ⟨j, hj⟩ hs
    have hvj : |(v.1 j : ℝ)| ≤ ‖(v : EuclideanSpace ℝ (Fin d))‖ := by
      have hsq : (v.1 j) ^ 2 ≤ ‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      nlinarith [norm_nonneg (v : EuclideanSpace ℝ (Fin d)), abs_nonneg (v.1 j), sq_abs (v.1 j)]
    have h1 : |(k j : ℝ)| < 1 := by
      have hkj : |(k j : ℝ)| * |a j| < |a j| := by
        rw [← abs_mul, ← hk j]; exact hvj.trans_lt (hlt.trans_le hr_le)
      nlinarith [abs_pos.mpr haj]
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at h1; simp [Int.abs_lt_one_iff.mp h1]

/-- For nonzero side lengths `a`, `rectLattice a` is a full `ℤ`-lattice in `ℝ^d`. -/
theorem isZLattice_rectLattice {d : ℕ} {a : Fin d → ℝ} (ha : ∀ j, a j ≠ 0) :
    IsZLattice ℝ (rectLattice a) := by
  have heq : rectLattice a = Submodule.span ℤ (Set.range (rectBasis ha)) := by
    rw [rectLattice_def]; congr 1; ext x
    simp [rectBasis, Basis.unitsSMul_apply, Units.smul_def, OrthonormalBasis.coe_toBasis]
  convert instIsZLatticeRealSpan (rectBasis ha)

/-- The dual lattice of `rectLattice a` (`a j ≠ 0`) is `rectLattice (fun j ↦ (a j)⁻¹)`. -/
@[simp] theorem dual_rectLattice {d : ℕ} {a : Fin d → ℝ} (ha : ∀ j, a j ≠ 0) :
    ZLattice.dual (rectLattice a) = rectLattice (fun j ↦ (a j)⁻¹) := by
  ext v; rw [ZLattice.mem_dual, mem_rectLattice_iff]; constructor
  · intro hv; have hex : ∀ j, ∃ m : ℤ, v j * a j = m := fun j ↦ by
      obtain ⟨m, hm⟩ := hv _ (Submodule.subset_span ⟨j, rfl⟩)
      exact ⟨m, by
        simpa [real_inner_smul_right, EuclideanSpace.inner_single_right, mul_comm] using hm⟩
    choose m hm using hex
    exact ⟨m, fun j ↦ by rw [← hm j, mul_assoc, mul_inv_cancel₀ (ha j), mul_one]⟩
  · rintro ⟨k, hk⟩ w hw; obtain ⟨l, hl⟩ := (mem_rectLattice_iff a w).mp hw
    refine ⟨∑ j : Fin d, k j * l j, ?_⟩; rw [PiLp.inner_apply]; push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, hl j, hk j]; field_simp [ha j]

/-- Every rectangular lattice is invariant under `coordReflGroup d`. -/
theorem coordReflGroup_le_pointSymGroup_rectLattice {d : ℕ} (a : Fin d → ℝ) :
    coordReflGroup d ≤ pointSymGroup (rectLattice a) := by
  rw [coordReflGroup, Subgroup.closure_le]; rintro σ ⟨j, rfl⟩
  rw [SetLike.mem_coe, mem_pointSymGroup_iff]; intro v; simp only [mem_rectLattice_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨fun i ↦ if i = j then -k i else k i, fun i ↦ ?_⟩,
    fun ⟨k, hk⟩ ↦ ⟨fun i ↦ if i = j then -k i else k i, fun i ↦ ?_⟩⟩
  · have hi := hk i; rw [coordRefl_apply] at hi
    by_cases hij : i = j <;> simp [hij] at hi ⊢ <;> linarith
  · rw [coordRefl_apply, hk i]; dsimp only; split_ifs <;> simp

end PointSymmetry

/-! ### 3. Lattice and Symmetry Invariance of Periodized Potentials -/

section G2Invariance

/-- Full `S_Λ`-invariance of `periodizePotential f Λ`: for `σ ∈ pointSymGroup Λ` and `v ∈ Λ`,
`periodizePotential f Λ (σ x + v) = periodizePotential f Λ x`. -/
theorem periodizePotential_sym_add {d : ℕ} (f : ℝ → ℝ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    {σ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hσ : σ ∈ pointSymGroup Λ) {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ Λ)
    (x : EuclideanSpace ℝ (Fin d)) :
    periodizePotential f Λ (σ x + v) = periodizePotential f Λ x := by
  rw [mem_pointSymGroup_iff] at hσ
  let e : Λ ≃ Λ :=
    { toFun := fun u ↦ ⟨σ u.1 - v, sub_mem ((hσ u.1).mpr u.2) hv⟩
      invFun := fun w ↦ ⟨σ.symm (v + w.1),
        (hσ _).mp (by rw [σ.apply_symm_apply]; exact add_mem hv w.2)⟩
      left_inv := fun u ↦ Subtype.ext (by simp)
      right_inv := fun w ↦ Subtype.ext (by simp) }
  rw [periodizePotential_def, periodizePotential_def, ← e.tsum_eq]; refine tsum_congr fun u ↦ ?_
  rw [show σ x + v + (e u : EuclideanSpace ℝ (Fin d)) = σ (x + u.1) by
    change σ x + v + (σ u.1 - v) = σ (x + u.1); rw [map_add]; abel, σ.norm_map]

/-- Full `S_Λ`-invariance of `gaussianPeriodicPotential a Λ`. -/
theorem gaussianPeriodicPotential_sym_add {d : ℕ} (a : ℝ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    {σ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hσ : σ ∈ pointSymGroup Λ) {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ Λ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianPeriodicPotential a Λ (σ x + v) = gaussianPeriodicPotential a Λ x :=
  periodizePotential_sym_add _ Λ hσ hv x

end G2Invariance

/-! ### 4. Fourier Series, CPSD Functions, and Group Symmetry of Coefficients -/

section FourierAndCPSD

/-- Unit modulus of `exp(2πi r)` for `r : ℝ`. -/
theorem norm_exp_two_pi_I (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The `v`-th Fourier coefficient of `g` on `ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Λ)`. -/
def fourierCoeff {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {ι : Type*} (b : Basis ι ℤ Λ)
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (v : ZLattice.dual Λ) : ℂ :=
  (ZLattice.covolume Λ volume)⁻¹ •
    ∫ x in ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Λ),
      g x * Complex.exp (-2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)

/-- Definitional unfolding of `fourierCoeff`. -/
theorem fourierCoeff_def {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {ι : Type*} (b : Basis ι ℤ Λ)
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (v : ZLattice.dual Λ) :
    fourierCoeff Λ b g v = (ZLattice.covolume Λ volume)⁻¹ •
      ∫ x in ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Λ),
        g x * Complex.exp (-2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) := rfl

/-- Agreement between `fourierCoeff` and `PaperLib.MeasureTheory.fourierCoeffFD`. -/
theorem fourierCoeff_eq_fourierCoeffFD {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {ι : Type*} (b : Basis ι ℤ Λ)
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (v : ZLattice.dual Λ) :
    fourierCoeff Λ b g v =
      PaperLib.MeasureTheory.fourierCoeffFD Λ
        (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Λ)) g v := by
  let _ : Fintype ι := FiniteDimensional.fintypeBasisIndex (b.ofZLatticeBasis ℝ Λ)
  have hΩ := ZLattice.isAddFundamentalDomain b volume
  rw [fourierCoeff_def, PaperLib.MeasureTheory.fourierCoeffFD_def,
    PaperLib.MeasureTheory.integral_fundamentalDomainMeasure,
    ← ZLattice.covolume_eq_measure_fundamentalDomain Λ volume hΩ]
  congr 1; refine setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet _) fun x _ ↦ ?_
  rw [Real.fourierChar_apply, mul_comm (g x)]; congr 2; push_cast; ring

/-- `g` is conditionally positive semi-definite (`Λ`-CPSD) if it admits an absolutely convergent
Fourier series over `ZLattice.dual Λ` with nonnegative coefficients at all nonzero modes. -/
def IsCPSD {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ c : ZLattice.dual Λ → ℝ, Summable (fun v ↦ |c v|) ∧ (∀ v ≠ 0, 0 ≤ c v) ∧
    ∀ x : EuclideanSpace ℝ (Fin d), (g x : ℂ) = ∑' v : ZLattice.dual Λ,
      (c v : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)

@[simp]
theorem isCPSD_iff {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : IsCPSD Λ g ↔ ∃ c : ZLattice.dual Λ → ℝ,
      Summable (fun v ↦ |c v|) ∧ (∀ v ≠ 0, 0 ≤ c v) ∧ ∀ x : EuclideanSpace ℝ (Fin d),
        (g x : ℂ) = ∑' v : ZLattice.dual Λ, (c v : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) := Iff.rfl

/-- `Λ`-periodicity of any function given by a dual-lattice Fourier series. -/
theorem periodic_of_hasSum_fourier {d : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    {c : ZLattice.dual Λ → ℂ} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : ∀ x, g x = ∑' v : ZLattice.dual Λ,
      c v * Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫_ℝ))
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ Λ) (x : EuclideanSpace ℝ (Fin d)) :
    g (x + w) = g x := by
  rw [hg (x + w), hg x]; refine tsum_congr fun v ↦ ?_
  obtain ⟨m, hm⟩ := ZLattice.mem_dual.mp v.2 w hw
  rw [inner_add_right, hm, show 2 * Real.pi * Complex.I *
    ((⟪(v : EuclideanSpace ℝ (Fin d)), x⟫_ℝ + m : ℝ) : ℂ) =
    2 * Real.pi * Complex.I * (⟪(v : EuclideanSpace ℝ (Fin d)), x⟫_ℝ : ℂ) +
      (m : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Every `Λ`-CPSD function is `Λ`-periodic. -/
theorem IsCPSD.add_mem {d : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsCPSD Λ g)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ Λ) (x : EuclideanSpace ℝ (Fin d)) :
    g (x + w) = g x := by
  obtain ⟨c, _, _, hc⟩ := hg; exact Complex.ofReal_injective (periodic_of_hasSum_fourier hc hw x)

/-- Group-averaged symmetrization `g^sym(x) = |G_Λ|⁻¹ ∑_{σ ∈ G_Λ} g(σ x)`. -/
def symmetrizeFunc {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Fintype.card (pointSymGroup Λ) : ℝ)⁻¹ * ∑ σ : pointSymGroup Λ, g (σ.1 x)

/-- If `g ≤ F` and `F` is `G_Λ`-invariant, then `symmetrizeFunc Λ g ≤ F`. -/
theorem symmetrizeFunc_le {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {g F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hle : ∀ x, g x ≤ F x) (hF : ∀ σ ∈ pointSymGroup Λ, ∀ x, F (σ x) = F x)
    (x : EuclideanSpace ℝ (Fin d)) : symmetrizeFunc Λ g x ≤ F x := by
  rw [symmetrizeFunc]
  have hcard : (0 : ℝ) < Fintype.card (pointSymGroup Λ) := Nat.cast_pos.mpr Fintype.card_pos
  calc (Fintype.card (pointSymGroup Λ) : ℝ)⁻¹ * ∑ σ : pointSymGroup Λ, g (σ.1 x)
      ≤ (Fintype.card (pointSymGroup Λ) : ℝ)⁻¹ * ∑ σ : pointSymGroup Λ, F (σ.1 x) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hle _) (inv_nonneg.mpr hcard.le)
    _ = (Fintype.card (pointSymGroup Λ) : ℝ)⁻¹ * ∑ _σ : pointSymGroup Λ, F x := by
        congr 1; exact Finset.sum_congr rfl fun σ _ ↦ hF σ.1 σ.2 x
    _ = F x := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard.ne']

/-- If `g` is `Λ`-CPSD, then its group average `symmetrizeFunc Λ g` is also `Λ`-CPSD. -/
theorem isCPSD_symmetrizeFunc {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsCPSD Λ g) : IsCPSD Λ (symmetrizeFunc Λ g) := by
  obtain ⟨c, hc_sum, hc_nn, hc_eq⟩ := hg
  let N : ℝ := Fintype.card (pointSymGroup Λ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hperm_sum : ∀ σ : pointSymGroup Λ, Summable fun v : ZLattice.dual Λ ↦ |c (σ • v)| :=
    fun σ ↦ (MulAction.toPerm σ).summable_iff.mpr hc_sum
  refine ⟨fun v ↦ N⁻¹ * ∑ σ : pointSymGroup Λ, c (σ • v), ?_, ?_, fun x ↦ ?_⟩
  · refine Summable.of_norm_bounded
      ((summable_sum (s := Finset.univ) fun σ _ ↦ hperm_sum σ).mul_left N⁻¹) fun v ↦ ?_
    rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_pos (inv_pos.mpr hN)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN.le)
  · intro v hv
    refine mul_nonneg (inv_nonneg.mpr hN.le) (Finset.sum_nonneg fun σ _ ↦ hc_nn _ fun h0 ↦ hv ?_)
    have := congrArg (σ⁻¹ • ·) h0; simpa using this
  · rw [symmetrizeFunc]; push_cast
    simp_rw [hc_eq]
    have hσ_eq : ∀ σ : pointSymGroup Λ,
        (∑' v : ZLattice.dual Λ, (c v : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), σ.1 x⟫_ℝ)) =
        ∑' v : ZLattice.dual Λ, (c (σ • v) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) :=
      fun σ ↦ by
      rw [← (MulAction.toPerm σ).tsum_eq]
      refine tsum_congr fun v ↦ ?_
      change (c (σ • v) : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
        ⟪σ.1 (v : EuclideanSpace ℝ (Fin d)), σ.1 x⟫_ℝ) = _
      rw [σ.1.inner_map_map]
    simp_rw [hσ_eq]
    have hterm_sum : ∀ σ : pointSymGroup Λ, Summable fun v : ZLattice.dual Λ ↦
        (c (σ • v) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) := fun σ ↦
      Summable.of_norm_bounded (hperm_sum σ) fun v ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_two_pi_I, mul_one]
    rw [← Summable.tsum_finsetSum fun σ _ ↦ hterm_sum σ, ← tsum_mul_left]
    refine tsum_congr fun v ↦ ?_
    simp_rw [← Finset.sum_mul, ← mul_assoc]; rfl

/-- Fourier uniqueness: an absolutely convergent Fourier series recovers its coefficients. -/
theorem fourierCoeff_eq_of_hasSum_fourier {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {ι : Type*} (b : Basis ι ℤ Λ)
    {c : ZLattice.dual Λ → ℂ} (hc : Summable fun v ↦ ‖c v‖)
    {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : ∀ x, g x = ∑' v : ZLattice.dual Λ,
      c v * Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫_ℝ))
    (v₀ : ZLattice.dual Λ) : fourierCoeff Λ b g v₀ = c v₀ := by
  classical
  let _ : Fintype ι := FiniteDimensional.fintypeBasisIndex (b.ofZLatticeBasis ℝ Λ)
  let Ω := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Λ)
  have hΩ := ZLattice.isAddFundamentalDomain b volume
  let μ := PaperLib.MeasureTheory.fundamentalDomainMeasure Ω
  have : IsProbabilityMeasure μ :=
    PaperLib.MeasureTheory.isProbabilityMeasure_fundamentalDomainMeasure hΩ
  have : Countable (ZLattice.dual Λ) := inferInstance
  rw [fourierCoeff_eq_fourierCoeffFD Λ b g v₀, PaperLib.MeasureTheory.fourierCoeffFD_def]
  let term : ZLattice.dual Λ → EuclideanSpace ℝ (Fin d) → ℂ := fun v x ↦ c v * Complex.exp
    (2 * Real.pi * Complex.I * ⟪((v - v₀ : ZLattice.dual Λ) : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)
  have hfun : ∀ x, (Real.fourierChar (-⟪(v₀ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) : ℂ) * g x =
      ∑' v : ZLattice.dual Λ, term v x := fun x ↦ by
    rw [hg x, ← tsum_mul_left]; refine tsum_congr fun v ↦ ?_
    rw [Real.fourierChar_apply, ← mul_assoc, mul_comm _ (c v), mul_assoc, ← Complex.exp_add]
    congr 2; rw [AddSubgroupClass.coe_sub, inner_sub_left]; push_cast; ring
  have hdom : (∑' v : ZLattice.dual Λ, ∫⁻ x, ‖term v x‖ₑ ∂μ) ≠ ⊤ := by
    have hn : ∀ v x, ‖term v x‖ₑ = ‖c v‖ₑ := fun v x ↦ by
      rw [← ofReal_norm, ← ofReal_norm, norm_mul, norm_exp_two_pi_I, mul_one]
    simp_rw [hn, lintegral_const, measure_univ, mul_one]
    exact ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp (by simpa using hc))
  simp_rw [hfun]
  rw [MeasureTheory.integral_tsum (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) hdom]
  have horth : ∀ v : ZLattice.dual Λ, ∫ x, term v x ∂μ = if v = v₀ then c v₀ else 0 := fun v ↦ by
    dsimp only [term]; rw [integral_const_mul]
    have hchar : (fun x : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (2 * Real.pi * Complex.I *
        ⟪((v - v₀ : ZLattice.dual Λ) : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)) =
        PaperLib.MeasureTheory.latticeChar Λ (v - v₀) := by
      ext x
      rw [PaperLib.MeasureTheory.latticeChar_def, Real.fourierChar_apply]
      congr 1; push_cast; ring
    have hint : ∫ x, PaperLib.MeasureTheory.latticeChar Λ (v - v₀) x ∂μ =
        ⟪PaperLib.MeasureTheory.latticeFourierBasis Λ hΩ 0,
          PaperLib.MeasureTheory.latticeFourierBasis Λ hΩ (v - v₀)⟫_ℂ := by
      rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [PaperLib.MeasureTheory.coeFn_latticeFourierBasis Λ hΩ 0,
        PaperLib.MeasureTheory.coeFn_latticeFourierBasis Λ hΩ (v - v₀)] with x hx0 hxv
      have h0 : PaperLib.MeasureTheory.latticeChar Λ 0 x = 1 := by
        simp [PaperLib.MeasureTheory.latticeChar_def]
      rw [hx0, hxv, h0, RCLike.inner_apply, map_one, mul_one]
    rw [hchar, hint, orthonormal_iff_ite.mp
      (PaperLib.MeasureTheory.latticeFourierBasis Λ hΩ).orthonormal 0 (v - v₀)]
    by_cases hv : v = v₀
    · subst hv; simp
    · have hnz : (0 : ZLattice.dual Λ) ≠ v - v₀ := fun h ↦ hv (eq_of_sub_eq_zero h.symm)
      simp [hv, hnz]
  rw [tsum_eq_single v₀ fun v hv ↦ by simp [horth v, hv], horth v₀]; simp

/-- Pointwise symmetry equivalence for functions with absolutely convergent Fourier series:
`g (σ x) = g x` for all `x` iff `c (σ • v) = c v` for all `v ∈ ZLattice.dual Λ`. -/
theorem groupCfs {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (σ : pointSymGroup Λ)
    {c : ZLattice.dual Λ → ℂ} (hc : Summable fun v ↦ ‖c v‖) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : ∀ x, g x = ∑' v : ZLattice.dual Λ,
      c v * Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)) :
    (∀ x, g (σ.1 x) = g x) ↔ ∀ v : ZLattice.dual Λ, c (σ • v) = c v := by
  let e : ZLattice.dual Λ ≃ ZLattice.dual Λ := MulAction.toPerm σ
  have hcomp : ∀ x, g (σ.1 x) = ∑' v : ZLattice.dual Λ, c (σ • v) *
      Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) := fun x ↦ by
    rw [hg (σ.1 x), ← e.tsum_eq]; exact tsum_congr fun v ↦ by
      change c (σ • v) * Complex.exp (2 * Real.pi * Complex.I *
        ⟪σ.1 (v : EuclideanSpace ℝ (Fin d)), σ.1 x⟫_ℝ) = _
      rw [σ.1.inner_map_map]
  refine ⟨fun hinv v ↦ ?_,
    fun hinv x ↦ by rw [hcomp x, hg x]; exact tsum_congr fun v ↦ by rw [hinv v]⟩
  have hb := Module.Free.chooseBasis ℤ Λ
  have heq := fourierCoeff_eq_of_hasSum_fourier Λ hb (e.summable_iff.mpr hc)
    (fun x ↦ (hinv x).symm.trans (hcomp x)) v
  rw [fourierCoeff_eq_of_hasSum_fourier Λ hb hc hg v] at heq; exact heq.symm

/-- Real-valued specialization of `groupCfs`. -/
theorem groupCfs_real {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (σ : pointSymGroup Λ)
    {c : ZLattice.dual Λ → ℝ} (hc : Summable fun v ↦ |c v|) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ x, (g x : ℂ) = ∑' v : ZLattice.dual Λ,
      (c v : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)) :
    (∀ x, g (σ.1 x) = g x) ↔ ∀ v : ZLattice.dual Λ, c (σ • v) = c v := by
  have h := groupCfs Λ σ (by simpa [Complex.norm_real] using hc) hg
  exact ⟨fun hinv v ↦ Complex.ofReal_injective (h.mp (fun x ↦ congrArg _ (hinv x)) v),
    fun hinv x ↦ Complex.ofReal_injective (h.mpr (fun v ↦ congrArg _ (hinv v)) x)⟩

/-- `L²` integral form of `groupCfs`: for `Λ`-periodic `g ∈ L²(Ω_Λ)` and `σ ∈ pointSymGroup Λ`,
`g (σ x) = g x` almost everywhere iff `fourierCoeff Λ b g (σ • v) = fourierCoeff Λ b g v` for all
`v ∈ ZLattice.dual Λ`. -/
theorem groupCfs_integral {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {ι : Type*} (b : Basis ι ℤ Λ)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hper : ∀ v ∈ Λ, ∀ x, g (x + v) = g x)
    (hg : MeasureTheory.MemLp g 2
      (PaperLib.MeasureTheory.fundamentalDomainMeasure
        (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Λ))))
    (σ : pointSymGroup Λ) : ((fun x ↦ g (σ.1 x)) =ᵐ[volume] g) ↔
      ∀ v : ZLattice.dual Λ, fourierCoeff Λ b g (σ • v) = fourierCoeff Λ b g v := by
  let _ : Fintype ι := FiniteDimensional.fintypeBasisIndex (b.ofZLatticeBasis ℝ Λ)
  let Ω := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Λ)
  have hΩ := ZLattice.isAddFundamentalDomain b volume
  have hΩ' : IsAddFundamentalDomain Λ.toAddSubgroup Ω volume := hΩ
  have : Countable Λ.toAddSubgroup := inferInstanceAs (Countable Λ)
  have : VAddInvariantMeasure Λ.toAddSubgroup (EuclideanSpace ℝ (Fin d)) volume := inferInstance
  let eΛ : Λ.toAddSubgroup ≃ Λ.toAddSubgroup :=
    { toFun := fun w ↦ ⟨σ.1.symm w.1, ((mem_pointSymGroup_iff Λ σ.1).mp σ.2 (σ.1.symm w.1)).mp
        (by rw [σ.1.apply_symm_apply]; exact w.2)⟩
      invFun := fun w ↦ ⟨σ.1 w.1, ((mem_pointSymGroup_iff Λ σ.1).mp σ.2 w.1).mpr w.2⟩
      left_inv := fun w ↦ Subtype.ext (σ.1.apply_symm_apply w.1)
      right_inv := fun w ↦ Subtype.ext (σ.1.symm_apply_apply w.1) }
  have hσΩ : IsAddFundamentalDomain Λ.toAddSubgroup (σ.1 '' Ω) volume :=
    hΩ'.image_of_equiv σ.1.toEquiv σ.1.symm.measurePreserving.quasiMeasurePreserving eΛ
      fun w x ↦ by
        change σ.1 ((eΛ w : EuclideanSpace ℝ (Fin d)) + x) =
          (w : EuclideanSpace ℝ (Fin d)) + σ.1 x
        rw [map_add]; simp [eΛ]
  have hcoeff_eq : ∀ v : ZLattice.dual Λ,
      fourierCoeff Λ b g (σ • v) = fourierCoeff Λ b (fun x ↦ g (σ.1 x)) v := fun v ↦ by
    rw [fourierCoeff_def, fourierCoeff_def]; congr 1
    let F : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ g y * Complex.exp (-2 * Real.pi * Complex.I *
      ⟪((σ • v : ZLattice.dual Λ) : EuclideanSpace ℝ (Fin d)), y⟫_ℝ)
    have hF_per : ∀ (w : Λ.toAddSubgroup) (y : EuclideanSpace ℝ (Fin d)), F (w +ᵥ y) = F y :=
      fun w y ↦ by
        dsimp only [F]; change g (w.1 + y) * Complex.exp (-2 * Real.pi * Complex.I *
          ⟪((σ • v : ZLattice.dual Λ) : EuclideanSpace ℝ (Fin d)), w.1 + y⟫_ℝ) = _
        obtain ⟨m, hm⟩ := ZLattice.mem_dual.mp (σ • v).2 w.1 w.2
        rw [add_comm w.1 y, hper w.1 w.2 y, inner_add_right, hm]
        congr 1; rw [show -2 * Real.pi * Complex.I * ((⟪((σ • v : ZLattice.dual Λ) :
            EuclideanSpace ℝ (Fin d)), y⟫_ℝ + m : ℝ) : ℂ) = -2 * Real.pi * Complex.I *
            (⟪((σ • v : ZLattice.dual Λ) : EuclideanSpace ℝ (Fin d)), y⟫_ℝ : ℂ) +
            (-m : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_add,
          Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hΩ'.setIntegral_eq hσΩ hF_per,
      σ.1.measurePreserving.setIntegral_image_emb σ.1.toHomeomorph.measurableEmbedding F Ω]
    refine setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet _) fun x _ ↦ ?_
    dsimp only [F]; rw [coe_pointSym_smul_dual, σ.1.inner_map_map]
  refine ⟨fun hae v ↦ ?_, fun hinv ↦ ?_⟩
  · rw [hcoeff_eq v, fourierCoeff_eq_fourierCoeffFD, fourierCoeff_eq_fourierCoeffFD]
    exact PaperLib.MeasureTheory.fourierCoeffFD_congr_ae
      ((PaperLib.MeasureTheory.ae_fundamentalDomainMeasure_iff hΩ).mpr
        (ae_restrict_of_ae hae)) v
  · have hg_per : ∀ (w : Λ.toAddSubgroup) (x : EuclideanSpace ℝ (Fin d)), g (w +ᵥ x) = g x :=
      fun w x ↦ by change g (w.1 + x) = g x; rw [add_comm, hper w.1 w.2 x]
    have hg_memΩ := (PaperLib.MeasureTheory.memLp_fundamentalDomainMeasure_iff hΩ).mp hg
    have hg_mem_σΩ : MemLp g 2 (volume.restrict (σ.1 '' Ω)) := by
      have hasm := (hσΩ.aestronglyMeasurable_on_iff hΩ' hg_per).mpr hg_memΩ.aestronglyMeasurable
      have hlin := hσΩ.setLIntegral_eq hΩ' (fun x ↦ ‖g x‖ₑ ^ (2 : ℝ≥0∞).toReal)
        (fun w x ↦ by simp [hg_per])
      rw [memLp_iff, eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hasm, eLpNorm', hlin]
      have hlt := hg_memΩ.eLpNorm_lt_top
      rwa [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hg_memΩ.aestronglyMeasurable,
        eLpNorm'] at hlt
    have hgσ :
        MemLp (fun x ↦ g (σ.1 x)) 2 (PaperLib.MeasureTheory.fundamentalDomainMeasure Ω) :=
      (PaperLib.MeasureTheory.memLp_fundamentalDomainMeasure_iff hΩ).mpr
        (hg_mem_σΩ.comp_measurePreserving
          (σ.1.measurePreserving.restrict_image_emb σ.1.toHomeomorph.measurableEmbedding Ω))
    have hrepr : (PaperLib.MeasureTheory.latticeFourierBasis Λ hΩ).repr
          (hgσ.toLp (fun x ↦ g (σ.1 x))) =
        (PaperLib.MeasureTheory.latticeFourierBasis Λ hΩ).repr (hg.toLp g) := by
      ext v; rw [PaperLib.MeasureTheory.latticeFourierBasis_repr_apply,
        PaperLib.MeasureTheory.latticeFourierBasis_repr_apply,
        PaperLib.MeasureTheory.fourierCoeffFD_congr_ae hgσ.coeFn_toLp v,
        PaperLib.MeasureTheory.fourierCoeffFD_congr_ae hg.coeFn_toLp v,
        ← fourierCoeff_eq_fourierCoeffFD, ← fourierCoeff_eq_fourierCoeffFD, ← hcoeff_eq v, hinv v]
    have hae_Ω : ∀ᵐ x ∂(volume.restrict Ω), g (σ.1 x) = g x :=
      (PaperLib.MeasureTheory.ae_fundamentalDomainMeasure_iff hΩ).mp
        (hgσ.coeFn_toLp.symm.trans (by
          rw [(PaperLib.MeasureTheory.latticeFourierBasis Λ hΩ).repr.injective hrepr]
          exact hg.coeFn_toLp))
    let S : Set (EuclideanSpace ℝ (Fin d)) := {x | g (σ.1 x) ≠ g x}
    have hS_inv : ∀ w : Λ.toAddSubgroup, w +ᵥ S = S := fun w ↦ by
      ext x; simp only [S, Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_ofPred_eq]
      have h0 : (-w +ᵥ x : EuclideanSpace ℝ (Fin d)) = -w.1 + x := rfl
      have h1 : g (σ.1 (-w.1 + x)) = g (σ.1 x) := by
        rw [map_add, map_neg, add_comm]
        exact hper (-σ.1 w.1) (neg_mem (((mem_pointSymGroup_iff Λ σ.1).mp σ.2 w.1).mpr w.2)) _
      have h2 : g (-w.1 + x) = g x := by rw [add_comm]; exact hper (-w.1) (neg_mem w.2) x
      rw [h0, h1, h2]
    rw [ae_iff, Measure.restrict_apply₀' hΩ'.nullMeasurableSet] at hae_Ω
    change ∀ᵐ x ∂volume, g (σ.1 x) = g x; rw [ae_iff]
    exact hΩ'.measure_zero_of_invariant S hS_inv hae_Ω

end FourierAndCPSD

/-! ### 5. Symmetrized Basis Functions and Chebyshev Polynomial Structure -/

section SymBasisAndPoly

/-- Symmetrized exponential basis function `C_v^Γ(x) = |Γ|⁻¹ ∑ σ ∈ Γ, exp(2πi ⟪σ v, x⟫)`. -/
def symBasis {d : ℕ}
    (Γ : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))) [Fintype Γ]
    (v x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (Fintype.card Γ : ℂ)⁻¹ * ∑ σ : Γ, Complex.exp (2 * Real.pi * Complex.I * ⟪σ.1 v, x⟫_ℝ)

/-- Definitional unfolding of `symBasis`. -/
theorem symBasis_def {d : ℕ}
    (Γ : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))) [Fintype Γ]
    (v x : EuclideanSpace ℝ (Fin d)) : symBasis Γ v x =
      (Fintype.card Γ : ℂ)⁻¹ * ∑ σ : Γ, Complex.exp (2 * Real.pi * Complex.I * ⟪σ.1 v, x⟫_ℝ) := rfl

@[simp] theorem symBasis_smul_left {d : ℕ}
    (Γ : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))) [Fintype Γ]
    (τ : Γ) (v x : EuclideanSpace ℝ (Fin d)) : symBasis Γ (τ.1 v) x = symBasis Γ v x := by
  rw [symBasis_def, symBasis_def]; congr 1
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun _ ↦ rfl

@[simp] theorem symBasis_smul_right {d : ℕ}
    (Γ : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))) [Fintype Γ]
    (τ : Γ) (v x : EuclideanSpace ℝ (Fin d)) : symBasis Γ v (τ.1 x) = symBasis Γ v x := by
  rw [symBasis_def, symBasis_def]; congr 1
  refine (Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_).symm; dsimp; rw [τ.1.inner_map_map]

/-- `Λ`-periodicity of `symBasis Γ v` when `Γ ≤ pointSymGroup Λ` and `v ∈ ZLattice.dual Λ`. -/
theorem symBasis_add_mem {d : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    {Γ : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))} [Fintype Γ]
    (hΓ : Γ ≤ pointSymGroup Λ) {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ ZLattice.dual Λ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ Λ) (x : EuclideanSpace ℝ (Fin d)) :
    symBasis Γ v (x + w) = symBasis Γ v x := by
  rw [symBasis_def, symBasis_def]; congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  obtain ⟨m, hm⟩ :=
    ZLattice.mem_dual.mp ((pointSymGroup_le_pointSymGroup_dual Λ (hΓ σ.2) v).mpr hv) w hw
  rw [inner_add_right, hm, show 2 * Real.pi * Complex.I * ((⟪σ.1 v, x⟫_ℝ + m : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (⟪σ.1 v, x⟫_ℝ : ℂ) + (m : ℤ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

@[simp] theorem symBasis_zero_left {d : ℕ}
    (Γ : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))) [Fintype Γ]
    (x : EuclideanSpace ℝ (Fin d)) : symBasis Γ 0 x = 1 := by
  have hne : (Fintype.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [symBasis_def, mul_comm]

/-- Averaging `symBasis H` over a supergroup `G ≥ H` recovers `symBasis G`. -/
theorem symBasis_subgroup_avg {d : ℕ}
    {H G : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    [Fintype H] [Fintype G] (hHG : H ≤ G) (v x : EuclideanSpace ℝ (Fin d)) :
    symBasis G v x = (Fintype.card G : ℂ)⁻¹ * ∑ σ : G, symBasis H (σ.1 v) x := by
  have hH_ne : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [symBasis_def, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ h : H, ∑ σ : G, Complex.exp (2 * Real.pi * Complex.I * ⟪h.1 (σ.1 v), x⟫_ℝ) =
      ∑ σ : G, Complex.exp (2 * Real.pi * Complex.I * ⟪σ.1 v, x⟫_ℝ) := fun h ↦
    Fintype.sum_equiv (Equiv.mulLeft (⟨h.1, hHG h.2⟩ : G)) _ _ fun _ ↦ rfl
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hH_ne]

/-- The cosine change-of-variables map `T_a(x) = (cos(2π x₁ / a₁), ..., cos(2π x_d / a_d))`. -/
def cosTransform {d : ℕ} (a : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  fun i ↦ Real.cos (2 * Real.pi * x i / a i)

/-- Definitional unfolding of `cosTransform`. -/
theorem cosTransform_def {d : ℕ} (a : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cosTransform a x = fun i ↦ Real.cos (2 * Real.pi * x i / a i) := rfl

@[simp] theorem cosTransform_zero {d : ℕ} (a : Fin d → ℝ) : cosTransform a 0 = fun _ ↦ 1 := by
  ext i; simp [cosTransform_def]

/-- Principal inverse of `cosTransform a`, mapping `t ∈ [-1, 1]^d` to `EuclideanSpace ℝ (Fin d)`. -/
def invCosTransform {d : ℕ} (a : Fin d → ℝ) (t : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ a i * Real.arccos (t i) / (2 * Real.pi)

/-- Definitional unfolding of `invCosTransform`. -/
theorem invCosTransform_def {d : ℕ} (a : Fin d → ℝ) (t : Fin d → ℝ) :
    invCosTransform a t = WithLp.toLp 2 fun i ↦ a i * Real.arccos (t i) / (2 * Real.pi) := rfl

/-- Right-inverse property `cosTransform a (invCosTransform a t) = t` on `[-1, 1]^d`. -/
theorem cosTransform_invCosTransform {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, a i ≠ 0)
    {t : Fin d → ℝ} (ht : ∀ i, t i ∈ Set.Icc (-1) 1) :
    cosTransform a (invCosTransform a t) = t := by
  ext i; rw [cosTransform_def, invCosTransform_def]
  have harg : 2 * Real.pi * (a i * Real.arccos (t i) / (2 * Real.pi)) / a i =
      Real.arccos (t i) := by field_simp [ha i, Real.pi_ne_zero]
  change Real.cos (2 * Real.pi * (a i * Real.arccos (t i) / (2 * Real.pi)) / a i) = t i
  rw [harg, Real.cos_arccos (ht i).1 (ht i).2]

/-- `invCosTransform a (cosTransform a x)` differs from `x` by an element of `coordReflGroup d`
and a translation in `rectLattice a`. -/
theorem invCosTransform_cosTransform_eq_sym_add {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, a i ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) : ∃ h ∈ coordReflGroup d, ∃ v ∈ rectLattice a,
      invCosTransform a (cosTransform a x) = h x + v := by
  have hcoord : ∀ i : Fin d, ∃ (ε : Bool) (k : ℤ),
      a i * Real.arccos (Real.cos (2 * Real.pi * x i / a i)) / (2 * Real.pi) =
        (if ε then -x i else x i) + (k : ℝ) * a i := fun i ↦ by
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp (Real.cos_arccos
      (Real.neg_one_le_cos (2 * Real.pi * x i / a i))
      (Real.cos_le_one (2 * Real.pi * x i / a i))).symm
    · refine ⟨false, k, ?_⟩; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hk]
      field_simp [ha i, Real.pi_ne_zero]; ring
    · refine ⟨true, k, ?_⟩; simp only [↓reduceIte]; rw [hk]
      field_simp [ha i, Real.pi_ne_zero]; ring
  choose ε k hk using hcoord
  refine ⟨signFlip ε, signFlip_mem_coordReflGroup ε,
    WithLp.toLp 2 (fun i ↦ (k i : ℝ) * a i), (mem_rectLattice_iff a _).mpr ⟨k, fun _ ↦ rfl⟩, ?_⟩
  ext i; change a i * Real.arccos (Real.cos (2 * Real.pi * x i / a i)) / (2 * Real.pi) =
    signFlip ε x i + (k i : ℝ) * a i; rw [signFlip_apply, hk i]

/-- Any `S_Λ`-invariant function `F` satisfies `F (invCosTransform a (cosTransform a x)) = F x`
when `coordReflGroup d ≤ pointSymGroup Λ` and `rectLattice a ≤ Λ`. -/
theorem eq_of_S_invariance_invCosTransform {d : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))} (hH : coordReflGroup d ≤ pointSymGroup Λ)
    {a : Fin d → ℝ} (ha : ∀ i, a i ≠ 0) (hrect : rectLattice a ≤ Λ)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ σ ∈ pointSymGroup Λ, ∀ v ∈ Λ, ∀ x, F (σ x + v) = F x)
    (x : EuclideanSpace ℝ (Fin d)) : F (invCosTransform a (cosTransform a x)) = F x := by
  obtain ⟨h, hh, v, hv, heq⟩ := invCosTransform_cosTransform_eq_sym_add ha x
  rw [heq]; exact hF h (hH hh) v (hrect hv) x

/-- Product-of-cosines formula for `symBasis (coordReflGroup d) v x`. -/
theorem symBasis_coordReflGroup_eq_prod_cos {d : ℕ} (v x : EuclideanSpace ℝ (Fin d)) :
    symBasis (coordReflGroup d) v x = ∏ i : Fin d, (Real.cos (2 * Real.pi * v i * x i) : ℂ) := by
  rw [symBasis_def, card_coordReflGroup]
  have hsum_equiv : ∑ σ : coordReflGroup d, Complex.exp (2 * Real.pi * Complex.I * ⟪σ.1 v, x⟫_ℝ) =
      ∑ ε : Fin d → Bool, ∏ i : Fin d,
        Complex.exp (2 * Real.pi * Complex.I * ((if ε i then -v i else v i) * x i)) := by
    refine (Fintype.sum_equiv (equivBoolCoordReflGroup d) _ _ fun ε ↦ ?_).symm
    dsimp only [equivBoolCoordReflGroup, Equiv.coe_fn_mk]; rw [PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, conj_trivial, signFlip_apply, mul_comm (x _)]
    push_cast; rw [Finset.mul_sum, Complex.exp_sum]
  rw [hsum_equiv, ← Fintype.prod_sum (fun (i : Fin d) (b : Bool) ↦
    Complex.exp (2 * Real.pi * Complex.I * ((if b then -v i else v i) * x i)))]
  have hbool : ∀ i : Fin d, (∑ b : Bool,
      Complex.exp (2 * Real.pi * Complex.I * ((if b then -v i else v i) * x i))) =
      2 * (Real.cos (2 * Real.pi * v i * x i) : ℂ) := fun i ↦ by
    rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
    rw [show 2 * Real.pi * Complex.I * (↑(-v i) * ↑(x i)) =
        (-(2 * Real.pi * v i * x i : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show 2 * Real.pi * Complex.I * (↑(v i) * ↑(x i)) =
        ((2 * Real.pi * v i * x i : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  simp_rw [hbool, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2d : ((2 : ℂ) ^ d) ≠ 0 := pow_ne_zero d two_ne_zero
  push_cast; rw [← mul_assoc, inv_mul_cancel₀ h2d, one_mul]

/-- Tensor-product Chebyshev-T formula for `symBasis (coordReflGroup d) v x` when `v_i = k_i / a_i`.
-/
theorem symBasis_coordReflGroup_eq_prod_chebyshev {d : ℕ} (a : Fin d → ℝ) (k : Fin d → ℤ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ∀ i, v i = (k i : ℝ) / a i)
    (x : EuclideanSpace ℝ (Fin d)) : symBasis (coordReflGroup d) v x =
      ∏ i : Fin d, (((Polynomial.Chebyshev.T ℝ (k i).natAbs).eval
        (Real.cos (2 * Real.pi * x i / a i)) : ℝ) : ℂ) := by
  rw [symBasis_coordReflGroup_eq_prod_cos]
  refine Finset.prod_congr rfl fun i _ ↦ Complex.ofReal_inj.mpr ?_
  rw [hv i, Polynomial.Chebyshev.T_natAbs, Polynomial.Chebyshev.T_real_cos]; congr 1; ring

/-- For `rectLattice a` (`a i > 0`) and `v ∈ ZLattice.dual (rectLattice a)`, there exist integers
`k i` with `v i = k i / a i` and `symBasis (coordReflGroup d) v x = ∏ i, T_{|k_i|}(t_i)`. -/
theorem rectvars {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ ZLattice.dual (rectLattice a)) :
    ∃ k : Fin d → ℤ, (∀ i, v i = (k i : ℝ) / a i) ∧ ∀ x : EuclideanSpace ℝ (Fin d),
      symBasis (coordReflGroup d) v x = ∏ i : Fin d, (((Polynomial.Chebyshev.T ℝ (k i).natAbs).eval
        (Real.cos (2 * Real.pi * x i / a i)) : ℝ) : ℂ) := by
  rw [dual_rectLattice (fun i ↦ (ha i).ne'), mem_rectLattice_iff] at hv; obtain ⟨k, hk⟩ := hv
  exact ⟨k, fun i ↦ by rw [hk i, div_eq_mul_inv], fun x ↦
    symBasis_coordReflGroup_eq_prod_chebyshev a k (fun i ↦ by rw [hk i, div_eq_mul_inv]) x⟩

/-- Every full lattice invariant under `coordReflGroup d` contains a rectangular sublattice with
positive side lengths. -/
theorem exists_rectLattice_le_of_coordReflGroup_le {d : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hH : coordReflGroup d ≤ pointSymGroup Λ) :
    ∃ a : Fin d → ℝ, (∀ i, 0 < a i) ∧ rectLattice a ≤ Λ := by
  have hex : ∀ j : Fin d, ∃ w ∈ Λ, 0 < w j := fun j ↦ by
    by_contra hnone; push Not at hnone
    have hzero : ∀ w ∈ Λ, w j = 0 := fun w hw ↦ by
      have h1 := hnone w hw; have h2 := hnone (-w) (neg_mem hw); simp only [PiLp.neg_apply] at h2
      linarith
    have h1 := Submodule.span_induction (p := fun z _ ↦ z j = 0) (fun y hy ↦ hzero y hy) rfl
      (fun x y _ _ hx hy ↦ by simp [hx, hy]) (fun r x _ hx ↦ by simp [hx])
      (show EuclideanSpace.single j (1 : ℝ) ∈ Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin d)))
        by rw [IsZLattice.span_top]; trivial)
    simp at h1
  choose w hw hw_pos using hex
  refine ⟨fun j ↦ 2 * w j j, fun j ↦ by linarith [hw_pos j], ?_⟩
  rw [rectLattice_def, Submodule.span_le]; rintro x ⟨j, rfl⟩; dsimp only
  have hrefl : coordRefl j (w j) ∈ Λ :=
    ((mem_pointSymGroup_iff Λ (coordRefl j)).mp
      (hH (coordRefl_mem_coordReflGroup j)) (w j)).mpr (hw j)
  have hdiff : w j - coordRefl j (w j) = (2 * w j j) • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp only [PiLp.sub_apply, coordRefl_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply]
    split_ifs with hij <;> [subst hij; skip] <;> ring
  exact hdiff ▸ sub_mem (hw j) hrefl

/-- Canonical multivariate polynomial `P_v^Λ` representing `symBasis (pointSymGroup Λ) v` in
cosine coordinates `cosTransform a x`. -/
def symPoly {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {a : Fin d → ℝ} (_ha : ∀ i, 0 < a i)
    (_hrect : rectLattice a ≤ Λ) (v : ZLattice.dual Λ) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C (Fintype.card (pointSymGroup Λ) : ℝ)⁻¹ *
    ∑ σ : pointSymGroup Λ, ∏ i : Fin d,
      Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X i)
        (Polynomial.Chebyshev.T ℝ (round (σ.1 v.1 i * a i)).natAbs)

/-- Evaluation of `symPoly Λ ha hrect v` at `cosTransform a x` equals
`symBasis (pointSymGroup Λ) v x`. -/
theorem eval_symPoly {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (hH : coordReflGroup d ≤ pointSymGroup Λ)
    {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (hrect : rectLattice a ≤ Λ)
    (v : ZLattice.dual Λ) (x : EuclideanSpace ℝ (Fin d)) :
    (MvPolynomial.eval (cosTransform a x) (symPoly Λ ha hrect v) : ℂ) =
      symBasis (pointSymGroup Λ) (v : EuclideanSpace ℝ (Fin d)) x := by
  have heval : ∀ (i : Fin d) (n : ℕ) (t : Fin d → ℝ),
      MvPolynomial.eval t (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X i)
        (Polynomial.Chebyshev.T ℝ n)) = (Polynomial.Chebyshev.T ℝ n).eval (t i) := fun i n t ↦ by
    rw [Polynomial.hom_eval₂]
    have hcomp : (MvPolynomial.eval t).comp MvPolynomial.C = RingHom.id ℝ := by ext r; simp
    rw [hcomp, MvPolynomial.eval_X, Polynomial.eval₂_eq_eval_map, Polynomial.map_id]
  rw [symBasis_subgroup_avg hH, symPoly, map_mul, MvPolynomial.eval_C, map_sum]
  simp_rw [map_prod, heval]
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
  congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hσv_dual : σ.1 v.1 ∈ ZLattice.dual (rectLattice a) :=
    ZLattice.dual_anti hrect ((pointSymGroup_le_pointSymGroup_dual Λ σ.2 v.1).mpr v.2)
  have hk_eq : ∀ i : Fin d, σ.1 v.1 i = ((round (σ.1 v.1 i * a i) : ℤ) : ℝ) / a i := fun i ↦ by
    obtain ⟨m, hm⟩ := ZLattice.mem_dual.mp hσv_dual _ (Submodule.subset_span ⟨i, rfl⟩)
    dsimp only at hm
    rw [real_inner_smul_right, EuclideanSpace.inner_single_right, one_mul] at hm
    simp only [RCLike.conj_to_real] at hm
    rw [mul_comm] at hm; rw [hm, round_intCast]; field_simp [(ha i).ne']; exact hm
  rw [symBasis_coordReflGroup_eq_prod_chebyshev a _ hk_eq x, Complex.ofReal_prod]
  simp_rw [cosTransform_def]

/-- If `coordReflGroup d ≤ pointSymGroup Λ` for a full lattice `Λ`, then `Λ` contains
`rectLattice a` (`a i > 0`), and every `symBasis (pointSymGroup Λ) v x` is a multivariate
polynomial in `cosTransform a x`. -/
theorem polystruct {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (hH : coordReflGroup d ≤ pointSymGroup Λ) :
    ∃ a : Fin d → ℝ, (∀ i, 0 < a i) ∧ rectLattice a ≤ Λ ∧
      ∀ v : ZLattice.dual Λ, ∃ P : MvPolynomial (Fin d) ℝ, ∀ x : EuclideanSpace ℝ (Fin d),
        symBasis (pointSymGroup Λ) (v : EuclideanSpace ℝ (Fin d)) x =
          (MvPolynomial.eval (cosTransform a x) P : ℂ) := by
  obtain ⟨a, ha, hrect⟩ := exists_rectLattice_le_of_coordReflGroup_le Λ hH
  exact ⟨a, ha, hrect, fun v ↦ ⟨symPoly Λ ha hrect v, fun x ↦
    (eval_symPoly Λ hH ha hrect v x).symm⟩⟩

end SymBasisAndPoly

end

end Papers.arxiv_2307_15822
