module
/- Source paper attribution (adapted work):
   Authors: Keaton Coletti, Pawel Kalczynski, and Zvi Drezner.
   Title: "On the Combined Inverse-Square Effect of Multiple Point Sources in Multidimensional
   Space", arXiv:2305.02912 (v1), https://arxiv.org/abs/2305.02912v1.
   Copyright © 2023 Keaton Coletti, Pawel Kalczynski, and Zvi Drezner.
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 disclaimer of warranties).
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
   from the source preprint; nothing herein implies author or licensor endorsement. -/

public import PaperLib.Analysis.PotentialTheory.PointSourceExtrema
public import Mathlib.Analysis.InnerProductSpace.Harmonic.HarmonicContOnCl
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2305_02912.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.Normed.Module.Ball.Exterior

/-!
# Boundary Extrema of the Combined Inverse-Square Effect

This file formalizes Section 3 of Keaton Coletti, Pawel Kalczynski, and Zvi Drezner, *On the
Combined Inverse-Square Effect of Multiple Point Sources in Multidimensional Space*
(`arXiv:2305.02912v1`), instantiating `PaperLib.Analysis.PotentialTheory.PointSourceExtrema`
inside `namespace Papers.arxiv_2305_02912`.

## Source correspondence

- **Laplacian signs, subharmonicity, and second derivatives**:
  `laplacian_inverseSquareEffect_nonneg`, `laplacian_inverseSquareEffect_pos`,
  `laplacian_inverseSquareEffect_nonpos`, `laplacian_inverseSquareEffect_neg`,
  `laplacian_inverseSquareEffect_eq_zero_of_four`,
  `exists_secondPartialDeriv_inverseSquareEffect_pos`,
  `exists_secondPartialDeriv_inverseSquareEffect_neg`, `subharmonicOn_inverseSquareEffect`,
  `subharmonicOn_neg_inverseSquareEffect`, `not_isLocalMax_inverseSquareEffect`,
  `not_isLocalMin_inverseSquareEffect`.
- **Boundary extrema and `D = 4` harmonicity**:
  `mem_frontier_of_isMaxOn_inverseSquareEffect`, `exists_mem_frontier_isMaxOn_inverseSquareEffect`,
  `exists_mem_frontier_isMaxOn_inverseSquareEffect_of_nonempty`,
  `mem_frontier_of_isMinOn_inverseSquareEffect`, `exists_mem_frontier_isMinOn_inverseSquareEffect`,
  `exists_mem_frontier_isMinOn_inverseSquareEffect_of_nonempty`,
  `harmonicAt_inverseSquareEffect_four`, `harmonicOnNhd_inverseSquareEffect_compl_range`,
  `harmonicContOnCl_inverseSquareEffect_four`,
  `harmonicOnNhd_and_exists_mem_frontier_extrema_four`,
  `harmonicOnNhd_and_frontier_only_extrema_four`.
- **Witnesses and Section 3 errata**: `nonempty_source_configuration_witness`,
  `disconnectedTwoBalls`, `not_isPreconnected_closure_disconnectedTwoBalls`,
  `disconnectedTwoBalls_frontier_max_three`,
  `disconnectedTwoBalls_harmonic_and_frontier_extrema_four`,
  `not_exists_isMinOn_inverseSquareEffect_exterior_four` (boundedness is required for minimum
  attainment when `4 ≤ D`, even on connected exterior domains), and
  `secondPartialDeriv_eq_zero_forall_four_two_sources` (all four unmixed second partial
  derivatives can vanish simultaneously at `D = 4`).
-/

namespace Papers.arxiv_2305_02912

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped Topology ContDiff

/-! ### Sign of the Laplacian, Coordinate Second Derivatives, Harmonicity, and Subharmonicity -/

section LaplacianAndHarmonicity

/-- For `D ≤ 4` and nonnegative weights, `Δ (inverseSquareEffect S w) x ≥ 0` off `Set.range S`. -/
theorem laplacian_inverseSquareEffect_nonneg {D : ℕ} {ι : Type*} [Fintype ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hD : D ≤ 4) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, x ≠ S i) :
    0 ≤ Δ (inverseSquareEffect S w) x :=
  InnerProductSpace.laplacian_pointSourcePotential_nonneg (by simpa using hD) hw hx

/-- For `D < 4`, `Nonempty ι`, and positive weights, `0 < Δ (inverseSquareEffect S w) x`. -/
theorem laplacian_inverseSquareEffect_pos {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hD : D < 4) (hw : ∀ i, 0 < w i) (hx : ∀ i, x ≠ S i) :
    0 < Δ (inverseSquareEffect S w) x :=
  InnerProductSpace.laplacian_pointSourcePotential_pos (by simpa using hD) hw hx

/-- For `4 ≤ D` and nonnegative weights, `Δ (inverseSquareEffect S w) x ≤ 0` off `Set.range S`. -/
theorem laplacian_inverseSquareEffect_nonpos {D : ℕ} {ι : Type*} [Fintype ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hD : 4 ≤ D) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, x ≠ S i) :
    Δ (inverseSquareEffect S w) x ≤ 0 :=
  InnerProductSpace.laplacian_pointSourcePotential_nonpos (by simpa using hD) hw hx

/-- For `4 < D`, `Nonempty ι`, and positive weights, `Δ (inverseSquareEffect S w) x < 0`. -/
theorem laplacian_inverseSquareEffect_neg {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hD : 4 < D) (hw : ∀ i, 0 < w i) (hx : ∀ i, x ≠ S i) :
    Δ (inverseSquareEffect S w) x < 0 :=
  InnerProductSpace.laplacian_pointSourcePotential_neg (by simpa using hD) hw hx

/-- In `EuclideanSpace ℝ (Fin 4)`, `Δ (inverseSquareEffect S w) x = 0` away from all sources. -/
theorem laplacian_inverseSquareEffect_eq_zero_of_four {ι : Type*} [Fintype ι]
    {S : ι → EuclideanSpace ℝ (Fin 4)} {w : ι → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ∀ i, x ≠ S i) :
    Δ (inverseSquareEffect S w) x = 0 :=
  InnerProductSpace.laplacian_pointSourcePotential_eq_zero (by simp) hx

/-- For `D < 4`, at least one unmixed second coordinate partial derivative is strictly positive. -/
theorem exists_secondPartialDeriv_inverseSquareEffect_pos {D : ℕ} {ι : Type*} [Fintype ι]
    [Nonempty ι] {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hD : D < 4) (hw : ∀ i, 0 < w i) (hx : ∀ i, x ≠ S i) :
    ∃ k : Fin D, 0 < secondPartialDeriv k (inverseSquareEffect S w) x := by
  by_contra! hle
  have hsum : ∑ k : Fin D, secondPartialDeriv k (inverseSquareEffect S w) x ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦ hle k
  rw [sum_secondPartialDeriv_eq_laplacian] at hsum
  linarith [laplacian_inverseSquareEffect_pos hD hw hx]

/-- For `4 < D`, at least one unmixed second coordinate partial derivative is strictly negative. -/
theorem exists_secondPartialDeriv_inverseSquareEffect_neg {D : ℕ} {ι : Type*} [Fintype ι]
    [Nonempty ι] {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hD : 4 < D) (hw : ∀ i, 0 < w i) (hx : ∀ i, x ≠ S i) :
    ∃ k : Fin D, secondPartialDeriv k (inverseSquareEffect S w) x < 0 := by
  by_contra! hge
  have hsum : 0 ≤ ∑ k : Fin D, secondPartialDeriv k (inverseSquareEffect S w) x :=
    Finset.sum_nonneg fun k _ ↦ hge k
  rw [sum_secondPartialDeriv_eq_laplacian] at hsum
  linarith [laplacian_inverseSquareEffect_neg hD hw hx]

/-- In `EuclideanSpace ℝ (Fin 4)`, `inverseSquareEffect S w` is harmonic away from all sources. -/
theorem harmonicAt_inverseSquareEffect_four {ι : Type*} [Fintype ι]
    {S : ι → EuclideanSpace ℝ (Fin 4)} {w : ι → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ∀ i, x ≠ S i) :
    HarmonicAt (inverseSquareEffect S w) x :=
  InnerProductSpace.harmonicAt_pointSourcePotential (by simp) hx

/-- In `EuclideanSpace ℝ (Fin 4)`, `inverseSquareEffect S w` is harmonic on `(Set.range S)ᶜ`. -/
theorem harmonicOnNhd_inverseSquareEffect_compl_range {ι : Type*} [Fintype ι]
    (S : ι → EuclideanSpace ℝ (Fin 4)) (w : ι → ℝ) :
    HarmonicOnNhd (inverseSquareEffect S w) (Set.range S)ᶜ :=
  InnerProductSpace.harmonicOnNhd_pointSourcePotential_compl_range (by simp) S w

/-- In `EuclideanSpace ℝ (Fin 4)`, `inverseSquareEffect S w` satisfies `HarmonicContOnCl` on `Ω`
whenever `closure Ω` is disjoint from `Set.range S`. -/
theorem harmonicContOnCl_inverseSquareEffect_four {ι : Type*} [Fintype ι]
    {S : ι → EuclideanSpace ℝ (Fin 4)} {w : ι → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 4))}
    (hdisj : Disjoint (closure Ω) (Set.range S)) :
    HarmonicContOnCl (inverseSquareEffect S w) Ω :=
  InnerProductSpace.harmonicContOnCl_pointSourcePotential (by simp) hdisj

/-- For `D ≤ 4` and nonnegative weights, `inverseSquareEffect S w` is continuously subharmonic on
any set `U` disjoint from `Set.range S`. -/
theorem subharmonicOn_inverseSquareEffect {D : ℕ} {ι : Type*} [Fintype ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ} {U : Set (EuclideanSpace ℝ (Fin D))}
    (hD : D ≤ 4) (hw : ∀ i, 0 ≤ w i) (hU : Disjoint U (Set.range S)) :
    TauCeti.SubharmonicOn (inverseSquareEffect S w) U :=
  InnerProductSpace.subharmonicOn_pointSourcePotential (by simpa using hD) hw hU

/-- For `4 ≤ D` and nonnegative weights, `-inverseSquareEffect S w` is continuously subharmonic on
any set `U` disjoint from `Set.range S`. -/
theorem subharmonicOn_neg_inverseSquareEffect {D : ℕ} {ι : Type*} [Fintype ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ} {U : Set (EuclideanSpace ℝ (Fin D))}
    (hD : 4 ≤ D) (hw : ∀ i, 0 ≤ w i) (hU : Disjoint U (Set.range S)) :
    TauCeti.SubharmonicOn (-inverseSquareEffect S w) U :=
  InnerProductSpace.subharmonicOn_neg_pointSourcePotential (by simpa using hD) hw hU

end LaplacianAndHarmonicity

/-! ### Absence of Local Maxima and Local Minima Away from Point Sources -/

section NoLocalExtrema

/-- For `D ≤ 4` and positive weights, `inverseSquareEffect S w` has no local maximum off
`Set.range S`. -/
theorem not_isLocalMax_inverseSquareEffect {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hD : D ≤ 4) (hw : ∀ i, 0 < w i) (hx : ∀ i, x ≠ S i) :
    ¬ IsLocalMax (inverseSquareEffect S w) x :=
  InnerProductSpace.not_isLocalMax_pointSourcePotential (by simpa using hD) hw hx

/-- For `4 ≤ D` and positive weights, `inverseSquareEffect S w` has no local minimum off
`Set.range S`. -/
theorem not_isLocalMin_inverseSquareEffect {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hD : 4 ≤ D) (hw : ∀ i, 0 < w i) (hx : ∀ i, x ≠ S i) :
    ¬ IsLocalMin (inverseSquareEffect S w) x :=
  InnerProductSpace.not_isLocalMin_pointSourcePotential (by simpa using hD) hw hx

end NoLocalExtrema

/-! ### Boundary Location and Attainment of Global Extrema -/

section BoundaryExtrema

/-- For `D ≤ 4`, every global maximizer of `inverseSquareEffect S w` on `closure Ω` lies in
`frontier Ω`. -/
theorem mem_frontier_of_isMaxOn_inverseSquareEffect {D : ℕ} {ι : Type*} [Fintype ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin D))}
    (hw : ∀ i, 0 < w i) (hΩ : IsOpen Ω)
    (hdisj : Disjoint (closure Ω) (Set.range S))
    (hnc : ∃ x ∈ Ω, ∃ y ∈ Ω, inverseSquareEffect S w x ≠ inverseSquareEffect S w y)
    (hD : D ≤ 4) {x : EuclideanSpace ℝ (Fin D)} (hx : x ∈ closure Ω)
    (hmax : IsMaxOn (inverseSquareEffect S w) (closure Ω) x) :
    x ∈ frontier Ω :=
  InnerProductSpace.mem_frontier_of_isMaxOn_pointSourcePotential
    hw hΩ hdisj hnc (by simpa using hD) hx hmax

/-- For `D ≤ 4`, `inverseSquareEffect S w` attains a global maximum on `closure Ω` on
`frontier Ω`, and every maximizer on `closure Ω` lies in `frontier Ω`. -/
theorem exists_mem_frontier_isMaxOn_inverseSquareEffect {D : ℕ} {ι : Type*} [Fintype ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin D))}
    (hw : ∀ i, 0 < w i) (hΩ : IsOpen Ω)
    (hdisj : Disjoint (closure Ω) (Set.range S))
    (hnc : ∃ x ∈ Ω, ∃ y ∈ Ω, inverseSquareEffect S w x ≠ inverseSquareEffect S w y)
    (hD : D ≤ 4) :
    (∃ x ∈ frontier Ω, IsMaxOn (inverseSquareEffect S w) (closure Ω) x) ∧
      ∀ x ∈ closure Ω, IsMaxOn (inverseSquareEffect S w) (closure Ω) x → x ∈ frontier Ω :=
  InnerProductSpace.exists_mem_frontier_isMaxOn_pointSourcePotential
    hw hΩ hdisj hnc (by simpa using hD)

/-- Nonempty-domain specialization of `exists_mem_frontier_isMaxOn_inverseSquareEffect`. -/
theorem exists_mem_frontier_isMaxOn_inverseSquareEffect_of_nonempty {D : ℕ} {ι : Type*} [Fintype ι]
    [Nonempty ι] {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin D))}
    (hw : ∀ i, 0 < w i) (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hdisj : Disjoint (closure Ω) (Set.range S)) (hD : D ≤ 4) :
    (∃ x ∈ frontier Ω, IsMaxOn (inverseSquareEffect S w) (closure Ω) x) ∧
      ∀ x ∈ closure Ω, IsMaxOn (inverseSquareEffect S w) (closure Ω) x → x ∈ frontier Ω :=
  InnerProductSpace.exists_mem_frontier_isMaxOn_pointSourcePotential_of_nonempty
    hw hΩ hne hdisj (by simpa using hD)

/-- For `4 ≤ D`, every global minimizer of `inverseSquareEffect S w` on `closure Ω` lies in
`frontier Ω`. -/
theorem mem_frontier_of_isMinOn_inverseSquareEffect {D : ℕ} {ι : Type*} [Fintype ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin D))}
    (hw : ∀ i, 0 < w i) (hΩ : IsOpen Ω)
    (hdisj : Disjoint (closure Ω) (Set.range S))
    (hnc : ∃ x ∈ Ω, ∃ y ∈ Ω, inverseSquareEffect S w x ≠ inverseSquareEffect S w y)
    (hD : 4 ≤ D) {x : EuclideanSpace ℝ (Fin D)} (hx : x ∈ closure Ω)
    (hmin : IsMinOn (inverseSquareEffect S w) (closure Ω) x) :
    x ∈ frontier Ω :=
  InnerProductSpace.mem_frontier_of_isMinOn_pointSourcePotential
    hw hΩ hdisj hnc (by simpa using hD) hx hmin

/-- For `4 ≤ D` and bounded open `Ω`, `inverseSquareEffect S w` attains a global minimum on
`closure Ω` on `frontier Ω`, and every minimizer on `closure Ω` lies in `frontier Ω`. -/
theorem exists_mem_frontier_isMinOn_inverseSquareEffect {D : ℕ} {ι : Type*} [Fintype ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin D))}
    (hw : ∀ i, 0 < w i) (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hdisj : Disjoint (closure Ω) (Set.range S))
    (hnc : ∃ x ∈ Ω, ∃ y ∈ Ω, inverseSquareEffect S w x ≠ inverseSquareEffect S w y)
    (hD : 4 ≤ D) :
    (∃ x ∈ frontier Ω, IsMinOn (inverseSquareEffect S w) (closure Ω) x) ∧
      ∀ x ∈ closure Ω, IsMinOn (inverseSquareEffect S w) (closure Ω) x → x ∈ frontier Ω :=
  InnerProductSpace.exists_mem_frontier_isMinOn_pointSourcePotential
    hw hΩ hΩ_bdd hdisj hnc (by simpa using hD)

/-- Nonempty-domain specialization of `exists_mem_frontier_isMinOn_inverseSquareEffect`. -/
theorem exists_mem_frontier_isMinOn_inverseSquareEffect_of_nonempty {D : ℕ} {ι : Type*} [Fintype ι]
    [Nonempty ι] {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin D))}
    (hw : ∀ i, 0 < w i) (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hdisj : Disjoint (closure Ω) (Set.range S)) (hD : 4 ≤ D) :
    (∃ x ∈ frontier Ω, IsMinOn (inverseSquareEffect S w) (closure Ω) x) ∧
      ∀ x ∈ closure Ω, IsMinOn (inverseSquareEffect S w) (closure Ω) x → x ∈ frontier Ω :=
  InnerProductSpace.exists_mem_frontier_isMinOn_pointSourcePotential_of_nonempty
    hw hΩ hne hΩ_bdd hdisj (by simpa using hD)

/-- Combined Theorem 1: on a bounded open set `Ω` whose closure avoids the
positively weighted sources `S` and on which `inverseSquareEffect S w` is non-constant, global
maxima for `D ≤ 4` and global minima for `4 ≤ D` are attained on `closure Ω` and lie exclusively
in `frontier Ω`. -/
theorem theorem_one {D : ℕ} {ι : Type*} [Fintype ι]
    {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin D))}
    (hw : ∀ i, 0 < w i) (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hdisj : Disjoint (closure Ω) (Set.range S))
    (hnc : ∃ x ∈ Ω, ∃ y ∈ Ω, inverseSquareEffect S w x ≠ inverseSquareEffect S w y) :
    (D ≤ 4 → (∃ x ∈ frontier Ω, IsMaxOn (inverseSquareEffect S w) (closure Ω) x) ∧
      ∀ x ∈ closure Ω, IsMaxOn (inverseSquareEffect S w) (closure Ω) x → x ∈ frontier Ω) ∧
    (4 ≤ D → (∃ x ∈ frontier Ω, IsMinOn (inverseSquareEffect S w) (closure Ω) x) ∧
      ∀ x ∈ closure Ω, IsMinOn (inverseSquareEffect S w) (closure Ω) x → x ∈ frontier Ω) :=
  ⟨exists_mem_frontier_isMaxOn_inverseSquareEffect hw hΩ hdisj hnc,
   exists_mem_frontier_isMinOn_inverseSquareEffect hw hΩ hΩ_bdd hdisj hnc⟩

end BoundaryExtrema

/-! ### Four-Dimensional Harmonicity and Boundary Extrema -/

section DimensionFour

/-- In `EuclideanSpace ℝ (Fin 4)`, `inverseSquareEffect S w` is harmonic off `Set.range S` and
attains both a maximum and a minimum over `closure Ω` on `frontier Ω`. -/
theorem harmonicOnNhd_and_exists_mem_frontier_extrema_four {ι : Type*} [Fintype ι]
    (S : ι → EuclideanSpace ℝ (Fin 4)) (w : ι → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin 4))}
    (hne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hdisj : Disjoint (closure Ω) (Set.range S)) :
    HarmonicOnNhd (inverseSquareEffect S w) (Set.range S)ᶜ ∧
      (∃ x ∈ frontier Ω, IsMaxOn (inverseSquareEffect S w) (closure Ω) x) ∧
      (∃ x ∈ frontier Ω, IsMinOn (inverseSquareEffect S w) (closure Ω) x) :=
  InnerProductSpace.harmonicOnNhd_and_exists_mem_frontier_extrema_pointSourcePotential
    (by simp) S w hne hΩ_bdd hdisj

/-- In `EuclideanSpace ℝ (Fin 4)` with positive weights, `inverseSquareEffect S w` is harmonic
off `Set.range S`, attains both global extrema over `closure Ω` on `frontier Ω`, and has no
maximizers or minimizers outside `frontier Ω`. -/
theorem harmonicOnNhd_and_frontier_only_extrema_four {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ι → EuclideanSpace ℝ (Fin 4)} {w : ι → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 4))}
    (hw : ∀ i, 0 < w i) (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hdisj : Disjoint (closure Ω) (Set.range S)) :
    HarmonicOnNhd (inverseSquareEffect S w) (Set.range S)ᶜ ∧
      (∃ x ∈ frontier Ω, IsMaxOn (inverseSquareEffect S w) (closure Ω) x) ∧
      (∃ x ∈ frontier Ω, IsMinOn (inverseSquareEffect S w) (closure Ω) x) ∧
      (∀ x ∈ closure Ω, IsMaxOn (inverseSquareEffect S w) (closure Ω) x → x ∈ frontier Ω) ∧
      (∀ x ∈ closure Ω, IsMinOn (inverseSquareEffect S w) (closure Ω) x → x ∈ frontier Ω) :=
  InnerProductSpace.harmonicOnNhd_and_frontier_only_extrema_pointSourcePotential
    (by simp) hw hΩ hne hΩ_bdd hdisj

/-- Non-constancy form of Corollary 1 in `EuclideanSpace ℝ (Fin 4)`. -/
theorem harmonicOnNhd_and_frontier_only_extrema_four_of_nonconstant {ι : Type*} [Fintype ι]
    {S : ι → EuclideanSpace ℝ (Fin 4)} {w : ι → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 4))}
    (hw : ∀ i, 0 < w i) (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hdisj : Disjoint (closure Ω) (Set.range S))
    (hnc : ∃ x ∈ Ω, ∃ y ∈ Ω, inverseSquareEffect S w x ≠ inverseSquareEffect S w y) :
    HarmonicOnNhd (inverseSquareEffect S w) (Set.range S)ᶜ ∧
      (∃ x ∈ frontier Ω, IsMaxOn (inverseSquareEffect S w) (closure Ω) x) ∧
      (∃ x ∈ frontier Ω, IsMinOn (inverseSquareEffect S w) (closure Ω) x) ∧
      (∀ x ∈ closure Ω, IsMaxOn (inverseSquareEffect S w) (closure Ω) x → x ∈ frontier Ω) ∧
      (∀ x ∈ closure Ω, IsMinOn (inverseSquareEffect S w) (closure Ω) x → x ∈ frontier Ω) := by
  obtain ⟨hι, -, hne⟩ := nonempty_and_pos_dim_of_nonconstant hnc
  exact harmonicOnNhd_and_frontier_only_extrema_four hw hΩ hne hΩ_bdd hdisj

end DimensionFour

/-! ### Non-Vacuity Witness, Disconnected-Domain Benchmark, and Section 3 Counterexamples -/

section DisconnectedAndCounterexamples

/-- Union of two disjoint open balls of radius `1 / 2` centered at `-2 e₀` and `2 e₀` in
`EuclideanSpace ℝ (Fin D)` (`D ≥ 1`). -/
@[expose] noncomputable def disconnectedTwoBalls (D : ℕ) [NeZero D] :
    Set (EuclideanSpace ℝ (Fin D)) :=
  Metric.ball ((-2 : ℝ) • EuclideanSpace.single (0 : Fin D) (1 : ℝ)) (1 / 2) ∪
    Metric.ball ((2 : ℝ) • EuclideanSpace.single (0 : Fin D) (1 : ℝ)) (1 / 2)

/-- Definitional expansion of `disconnectedTwoBalls`. -/
theorem disconnectedTwoBalls_def (D : ℕ) [NeZero D] :
    disconnectedTwoBalls D =
      Metric.ball ((-2 : ℝ) • EuclideanSpace.single (0 : Fin D) (1 : ℝ)) (1 / 2) ∪
        Metric.ball ((2 : ℝ) • EuclideanSpace.single (0 : Fin D) (1 : ℝ)) (1 / 2) :=
  rfl

private theorem norm_smul_single_zero (D : ℕ) [NeZero D] (a : ℝ) :
    ‖a • EuclideanSpace.single (0 : Fin D) (1 : ℝ)‖ = |a| := by
  rw [norm_smul, Real.norm_eq_abs, show ‖EuclideanSpace.single (0 : Fin D) (1 : ℝ)‖ = 1 by simp,
    mul_one]

private theorem three_halves_le_norm_of_mem_closure_axisBall {D : ℕ} [NeZero D] {a : ℝ}
    (ha : |a| = 2) {x : EuclideanSpace ℝ (Fin D)}
    (hx : x ∈ closure (ball (a • EuclideanSpace.single (0 : Fin D) (1 : ℝ)) (1 / 2))) :
    (3 / 2 : ℝ) ≤ ‖x‖ := by
  have hcb := mem_closedBall.mp (closure_ball_subset_closedBall hx)
  rw [dist_comm, dist_eq_norm] at hcb
  linarith [norm_sub_norm_le (a • EuclideanSpace.single (0 : Fin D) (1 : ℝ)) x,
    norm_smul_single_zero D a]

private theorem norm_ge_three_halves_of_mem_closure_disconnectedTwoBalls (D : ℕ) [NeZero D]
    {x : EuclideanSpace ℝ (Fin D)} (hx : x ∈ closure (disconnectedTwoBalls D)) :
    (3 / 2 : ℝ) ≤ ‖x‖ := by
  rw [disconnectedTwoBalls_def, closure_union] at hx
  rcases hx with hx₁ | hx₂
  · exact three_halves_le_norm_of_mem_closure_axisBall (by norm_num) hx₁
  · exact three_halves_le_norm_of_mem_closure_axisBall (by norm_num) hx₂

/-- The closure of `disconnectedTwoBalls D` is not preconnected. -/
theorem not_isPreconnected_closure_disconnectedTwoBalls (D : ℕ) [NeZero D] :
    ¬ IsPreconnected (closure (disconnectedTwoBalls D)) := by
  intro hconn
  let c₁ : EuclideanSpace ℝ (Fin D) := (-2 : ℝ) • EuclideanSpace.single 0 1
  let c₂ : EuclideanSpace ℝ (Fin D) := (2 : ℝ) • EuclideanSpace.single 0 1
  have hsub : closure (disconnectedTwoBalls D) ⊆ ball c₁ 1 ∪ ball c₂ 1 := by
    rw [disconnectedTwoBalls_def, closure_union]
    exact Set.union_subset_union
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num)))
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num)))
  have hc₁ : c₁ ∈ closure (disconnectedTwoBalls D) ∩ ball c₁ 1 := by
    rw [disconnectedTwoBalls_def]
    exact ⟨subset_closure (Or.inl (mem_ball_self (by norm_num))), mem_ball_self one_pos⟩
  have hc₂ : c₂ ∈ closure (disconnectedTwoBalls D) ∩ ball c₂ 1 := by
    rw [disconnectedTwoBalls_def]
    exact ⟨subset_closure (Or.inr (mem_ball_self (by norm_num))), mem_ball_self one_pos⟩
  obtain ⟨x, -, hx₁, hx₂⟩ :=
    hconn (ball c₁ 1) (ball c₂ 1) isOpen_ball isOpen_ball hsub ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
  have hlt : dist c₁ c₂ < 2 := by
    linarith [dist_triangle_left c₁ c₂ x, mem_ball.mp hx₁, mem_ball.mp hx₂]
  have hdist : dist c₁ c₂ = 4 := by
    have hsub_c : c₁ - c₂ = (-4 : ℝ) • EuclideanSpace.single (0 : Fin D) (1 : ℝ) := by
      dsimp only [c₁, c₂]; rw [← sub_smul]; norm_num
    rw [dist_eq_norm, hsub_c, norm_smul_single_zero]; norm_num
  linarith

private theorem disjoint_closure_disconnectedTwoBalls_two_sources (D : ℕ) [NeZero D] :
    Disjoint (closure (disconnectedTwoBalls D))
      (Set.range ![(0 : EuclideanSpace ℝ (Fin D)),
        (1 / 2 : ℝ) • EuclideanSpace.single 0 1]) := by
  refine Set.disjoint_right.mpr ?_
  rintro _ ⟨i, rfl⟩ hx
  revert i hx
  refine Fin.forall_fin_two.mpr ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have hge := norm_ge_three_halves_of_mem_closure_disconnectedTwoBalls D h0
    rw [Matrix.cons_val_zero, norm_zero] at hge; linarith
  · have hge := norm_ge_three_halves_of_mem_closure_disconnectedTwoBalls D h1
    rw [Matrix.cons_val_one, Matrix.cons_val_zero, norm_smul_single_zero] at hge
    norm_num at hge

private theorem injective_two_sources (D : ℕ) [NeZero D] :
    Function.Injective ![(0 : EuclideanSpace ℝ (Fin D)),
      (1 / 2 : ℝ) • EuclideanSpace.single 0 1] := by
  have h01 : (0 : EuclideanSpace ℝ (Fin D)) ≠ (1 / 2 : ℝ) • EuclideanSpace.single 0 1 := by
    intro h
    have hnorm := congrArg norm h
    rw [norm_zero, norm_smul_single_zero] at hnorm; norm_num at hnorm
  exact Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ rfl, fun h ↦ (h01 h).elim⟩,
     Fin.forall_fin_two.mpr ⟨fun h ↦ (h01 h.symm).elim, fun _ ↦ rfl⟩⟩

/-- Joint non-vacuity witness showing that all standing hypotheses of Theorem 1
and Corollary 1 hold simultaneously in every dimension `D ≥ 1`. -/
theorem nonempty_source_configuration_witness (D : ℕ) [NeZero D] :
    let S : Fin 2 → EuclideanSpace ℝ (Fin D) := ![0, (1 / 2 : ℝ) • EuclideanSpace.single 0 1]
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let Ω : Set (EuclideanSpace ℝ (Fin D)) :=
      Metric.ball ((2 : ℝ) • EuclideanSpace.single 0 1) (1 / 2)
    Function.Injective S ∧ (∀ i, 0 < w i) ∧ IsOpen Ω ∧ Ω.Nonempty ∧
      Bornology.IsBounded Ω ∧ IsPreconnected Ω ∧ Disjoint (closure Ω) (Set.range S) ∧
      ∃ x ∈ Ω, ∃ y ∈ Ω, inverseSquareEffect S w x ≠ inverseSquareEffect S w y := by
  dsimp only
  let Ω : Set (EuclideanSpace ℝ (Fin D)) :=
    Metric.ball ((2 : ℝ) • EuclideanSpace.single 0 1) (1 / 2)
  have hne : Ω.Nonempty := ⟨(2 : ℝ) • EuclideanSpace.single 0 1, mem_ball_self (by norm_num)⟩
  have hdisj := (disjoint_closure_disconnectedTwoBalls_two_sources D).mono_left
    (closure_mono Set.subset_union_right)
  exact ⟨injective_two_sources D, fun _ ↦ one_pos, isOpen_ball, hne, isBounded_ball,
    (convex_ball _ _).isPreconnected, hdisj, exists_ne_inverseSquareEffect_of_isOpen
      (fun _ ↦ one_pos) isOpen_ball hne (hdisj.mono_left subset_closure)⟩

/-- Boundary-maximum instantiation in `D = 3` on `disconnectedTwoBalls 3`. -/
theorem disconnectedTwoBalls_frontier_max_three :
    let S : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![0, (1 / 2 : ℝ) • EuclideanSpace.single 0 1]
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := disconnectedTwoBalls 3
    ¬ IsPreconnected (closure Ω) ∧ Function.Injective S ∧
      (∃ x ∈ frontier Ω, IsMaxOn (inverseSquareEffect S w) (closure Ω) x) ∧
      ∀ x ∈ closure Ω, IsMaxOn (inverseSquareEffect S w) (closure Ω) x → x ∈ frontier Ω := by
  dsimp only
  have hmax := exists_mem_frontier_isMaxOn_inverseSquareEffect_of_nonempty
    (S := ![(0 : EuclideanSpace ℝ (Fin 3)), (1 / 2 : ℝ) • EuclideanSpace.single 0 1])
    (w := fun _ ↦ 1) (Ω := disconnectedTwoBalls 3)
    (fun _ ↦ one_pos) (isOpen_ball.union isOpen_ball)
    ⟨(-2 : ℝ) • EuclideanSpace.single 0 1, Or.inl (mem_ball_self (by norm_num))⟩
    (disjoint_closure_disconnectedTwoBalls_two_sources 3) (by decide)
  exact ⟨not_isPreconnected_closure_disconnectedTwoBalls 3, injective_two_sources 3,
    hmax.1, hmax.2⟩

/-- Four-dimensional harmonicity and frontier-only extrema on `disconnectedTwoBalls 4`. -/
theorem disconnectedTwoBalls_harmonic_and_frontier_extrema_four :
    let S : Fin 2 → EuclideanSpace ℝ (Fin 4) := ![0, (1 / 2 : ℝ) • EuclideanSpace.single 0 1]
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let Ω : Set (EuclideanSpace ℝ (Fin 4)) := disconnectedTwoBalls 4
    ¬ IsPreconnected (closure Ω) ∧ Function.Injective S ∧
      HarmonicOnNhd (inverseSquareEffect S w) (Set.range S)ᶜ ∧
      (∃ x ∈ frontier Ω, IsMaxOn (inverseSquareEffect S w) (closure Ω) x) ∧
      (∃ x ∈ frontier Ω, IsMinOn (inverseSquareEffect S w) (closure Ω) x) ∧
      (∀ x ∈ closure Ω, IsMaxOn (inverseSquareEffect S w) (closure Ω) x → x ∈ frontier Ω) ∧
      (∀ x ∈ closure Ω, IsMinOn (inverseSquareEffect S w) (closure Ω) x → x ∈ frontier Ω) := by
  dsimp only
  exact ⟨not_isPreconnected_closure_disconnectedTwoBalls 4, injective_two_sources 4,
    harmonicOnNhd_and_frontier_only_extrema_four (fun _ ↦ one_pos)
      (isOpen_ball.union isOpen_ball)
      ⟨(-2 : ℝ) • EuclideanSpace.single 0 1, Or.inl (mem_ball_self (by norm_num))⟩
      (isBounded_ball.union isBounded_ball)
      (disjoint_closure_disconnectedTwoBalls_two_sources 4)⟩

/-- On the connected unbounded exterior domain `Ω = {x : EuclideanSpace ℝ (Fin 4) | 1 < ‖x‖}`,
`Ω` and `closure Ω` are preconnected, yet no global minimum is attained on `closure Ω`. -/
theorem not_exists_isMinOn_inverseSquareEffect_exterior_four :
    let S : Fin 2 → EuclideanSpace ℝ (Fin 4) := ![0, (1 / 2 : ℝ) • EuclideanSpace.single 0 1]
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let Ω : Set (EuclideanSpace ℝ (Fin 4)) := {x | 1 < ‖x‖}
    Function.Injective S ∧ (∀ i, 0 < w i) ∧ IsOpen Ω ∧ Ω.Nonempty ∧
      IsPreconnected Ω ∧ IsPreconnected (closure Ω) ∧ Disjoint (closure Ω) (Set.range S) ∧
      (∃ x ∈ Ω, ∃ y ∈ Ω, inverseSquareEffect S w x ≠ inverseSquareEffect S w y) ∧
      ¬ ∃ x ∈ closure Ω, IsMinOn (inverseSquareEffect S w) (closure Ω) x := by
  dsimp only
  let S : Fin 2 → EuclideanSpace ℝ (Fin 4) := ![0, (1 / 2 : ℝ) • EuclideanSpace.single 0 1]
  let w : Fin 2 → ℝ := fun _ ↦ 1
  let Ω : Set (EuclideanSpace ℝ (Fin 4)) := {x | 1 < ‖x‖}
  have hw : ∀ i, 0 < w i := fun _ ↦ one_pos
  have hΩ_eq : Ω = (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)ᶜ := by
    ext x; simp [Ω, dist_eq_norm]
  have hΩ_conn : IsPreconnected Ω := by
    rw [hΩ_eq]
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
    exact (TauCeti.isPathConnected_compl_closedBall hrank 0 1).isConnected.isPreconnected
  have hΩ : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  have hne : Ω.Nonempty := ⟨(2 : ℝ) • EuclideanSpace.single 0 1, by
    simp only [Ω, Set.mem_ofPred_eq, norm_smul_single_zero]; norm_num⟩
  have hcl_sub : closure Ω ⊆ {x : EuclideanSpace ℝ (Fin 4) | 1 ≤ ‖x‖} :=
    closure_minimal (fun _ hx ↦ show (1 : ℝ) ≤ _ from le_of_lt hx)
      (isClosed_le continuous_const continuous_norm)
  have hdisj : Disjoint (closure Ω) (Set.range S) := by
    refine Set.disjoint_right.mpr ?_
    rintro _ ⟨i, rfl⟩ hx
    revert i hx
    refine Fin.forall_fin_two.mpr ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · have hge : 1 ≤ ‖(0 : EuclideanSpace ℝ (Fin 4))‖ := hcl_sub h0; rw [norm_zero] at hge; linarith
    · have hge : 1 ≤ ‖(1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)‖ := hcl_sub h1
      rw [norm_smul_single_zero] at hge; norm_num at hge
  have hnc := exists_ne_inverseSquareEffect_of_isOpen hw hΩ hne (hdisj.mono_left subset_closure)
  refine ⟨injective_two_sources 4, hw, hΩ, hne, hΩ_conn, hΩ_conn.closure, hdisj, hnc, ?_⟩
  rintro ⟨x, hx, hmin⟩
  have hx_pos : 0 < inverseSquareEffect S w x :=
    inverseSquareEffect_pos hw (ne_source_of_mem_of_disjoint hx hdisj)
  obtain ⟨K, hK, hK_lt⟩ := Filter.mem_cocompact.mp
    (tendsto_inverseSquareEffect_cocompact S w (Iio_mem_nhds hx_pos))
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin 4))
  let t : ℝ := max 2 (|R| + 1)
  let y : EuclideanSpace ℝ (Fin 4) := t • EuclideanSpace.single 0 1
  have hy_norm : ‖y‖ = t := by
    rw [norm_smul_single_zero, abs_of_nonneg (by linarith [le_max_left (2 : ℝ) (|R| + 1)])]
  have hyΩ : y ∈ Ω := by
    simp only [Ω, Set.mem_ofPred_eq, hy_norm]; linarith [le_max_left (2 : ℝ) (|R| + 1)]
  have hy_not_K : y ∉ K := fun hyK ↦ by
    have hyB : y ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) R := hR hyK
    rw [mem_ball_zero_iff, hy_norm] at hyB; linarith [le_abs_self R, le_max_right (2 : ℝ) (|R| + 1)]
  exact (hK_lt hy_not_K).not_ge (hmin (subset_closure hyΩ))

private theorem not_mem_closure_unitBall_of_four_le_sq {x₀ p : EuclideanSpace ℝ (Fin 4)}
    (hsq : 4 ≤ ‖x₀ - p‖ ^ 2) : p ∉ closure (Metric.ball x₀ 1) := by
  intro hp
  have hcb := mem_closedBall.mp (closure_ball_subset_closedBall hp)
  rw [dist_comm, dist_eq_norm] at hcb
  have hle : ‖x₀ - p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x₀ - p)]
  linarith

/-- At `x₀ = (1, 1, 1, 1)` in `EuclideanSpace ℝ (Fin 4)` with `S 0 = 0` and
`S 1 = (-1, -1, -1, -1)`, all four unmixed second partial derivatives vanish simultaneously. -/
theorem secondPartialDeriv_eq_zero_forall_four_two_sources :
    let S : Fin 2 → EuclideanSpace ℝ (Fin 4) := ![0, WithLp.toLp 2 fun _ ↦ (-1 : ℝ)]
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let Ω : Set (EuclideanSpace ℝ (Fin 4)) := Metric.ball x₀ 1
    S 0 ≠ S 1 ∧ (∀ i, 0 < w i) ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧
      IsPreconnected Ω ∧ x₀ ∈ Ω ∧ Disjoint (closure Ω) (Set.range S) ∧
      (∃ x ∈ Ω, ∃ y ∈ Ω, inverseSquareEffect S w x ≠ inverseSquareEffect S w y) ∧
      ∀ k : Fin 4, secondPartialDeriv k (inverseSquareEffect S w) x₀ = 0 := by
  dsimp only
  let S : Fin 2 → EuclideanSpace ℝ (Fin 4) := ![0, WithLp.toLp 2 fun _ ↦ (-1 : ℝ)]
  let w : Fin 2 → ℝ := fun _ ↦ 1
  let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let Ω : Set (EuclideanSpace ℝ (Fin 4)) := Metric.ball x₀ 1
  have hS_ne : S 0 ≠ S 1 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z.ofLp 0) h; simp [S] at h0
  have hx₀Ω : x₀ ∈ Ω := mem_ball_self one_pos
  have hnorm0 : ‖x₀ - S 0‖ ^ 2 = 4 := by rw [norm_sub_sq_eq_sum_coord]; simp [x₀, S]
  have hnorm1 : ‖x₀ - S 1‖ ^ 2 = 16 := by rw [norm_sub_sq_eq_sum_coord]; simp [x₀, S]; norm_num
  have hdisj : Disjoint (closure Ω) (Set.range S) := by
    refine Set.disjoint_right.mpr ?_
    rintro _ ⟨i, rfl⟩ hx
    revert i hx
    refine Fin.forall_fin_two.mpr
      ⟨not_mem_closure_unitBall_of_four_le_sq (by linarith),
       not_mem_closure_unitBall_of_four_le_sq (by linarith)⟩
  have hnc := exists_ne_inverseSquareEffect_of_isOpen (fun _ ↦ one_pos) isOpen_ball ⟨x₀, hx₀Ω⟩
    (hdisj.mono_left subset_closure)
  refine ⟨hS_ne, fun _ ↦ one_pos, isOpen_ball, isBounded_ball, (convex_ball x₀ 1).isPreconnected,
    hx₀Ω, hdisj, hnc, fun k ↦ ?_⟩
  have hx₀_ne : ∀ i, x₀ ≠ S i := ne_source_of_mem_of_disjoint (subset_closure hx₀Ω) hdisj
  rw [secondPartialDeriv_inverseSquareEffect_simplified hx₀_ne k, Fin.sum_univ_two]
  have hpow0 : ‖x₀ - S 0‖ ^ 6 = 64 := by
    calc ‖x₀ - S 0‖ ^ 6 = (‖x₀ - S 0‖ ^ 2) ^ 3 := by ring
      _ = 64 := by rw [hnorm0]; norm_num
  have hpow1 : ‖x₀ - S 1‖ ^ 6 = 4096 := by
    calc ‖x₀ - S 1‖ ^ 6 = (‖x₀ - S 1‖ ^ 2) ^ 3 := by ring
      _ = 4096 := by rw [hnorm1]; norm_num
  rw [hnorm0, hnorm1, hpow0, hpow1]
  simp only [x₀, S, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply, WithLp.ofLp_toLp]
  norm_num

end DisconnectedAndCounterexamples

end

end Papers.arxiv_2305_02912
