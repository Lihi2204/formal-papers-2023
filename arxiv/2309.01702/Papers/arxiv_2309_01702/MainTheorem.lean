module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Remy, Maria Suwińska, "On Gevrey
   regularity of solutions for inhomogeneous nonlinear moment partial differential equations",
   arXiv:2309.01702, https://arxiv.org/abs/2309.01702. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2309_01702.FussCatalan
public import Papers.arxiv_2309_01702.GevreySeries
public import Papers.arxiv_2309_01702.MomentDeriv
public import Papers.arxiv_2309_01702.MomentFunctions
public import Papers.arxiv_2309_01702.NagumoNorms
public import Papers.arxiv_2309_01702.NewtonPolygon
public import Papers.arxiv_2309_01702.Polydisc
public import Papers.arxiv_2309_01702.RegularityUpper
public import Papers.arxiv_2309_01702.SpacetimeDeriv

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Data.Fintype.BigOperators
import Papers.arxiv_2309_01702.NagumoDeriv
import Papers.arxiv_2309_01702.OptimalityCore
import Papers.arxiv_2309_01702.RegularMoments

/-!
# Majorant Series, Main Gevrey Regularity Theorem, and Analyticity Corollary

This module completes the formalization of Section 6.1 (Steps 3–4) and the main results of
Remy–Suwińska (`arXiv:2309.01702v1`, `nonlinear_moment_PDE_V11.tex`, lines 776–788 and
1154–1325):

* **Step 3 majorant data (`L1155–1187`, `L1246–1258`)**: `majorantG`, `majorantTermCoeff`,
  `majorantShiftExp`, `majorantAlpha`, `majorantH`, and `majorantV`.
* **Lemma 6.1 (`\label{MajorantGjsAlphaiqrjs}`, `L1159–1162`)**:
  `exists_geometric_bound_majorantG_of_bound`, `exists_geometric_bound_majorantG`,
  `exists_geometric_bound_majorantTermCoeff`, `exists_geometric_bound_majorantAlpha`,
  `exists_geometric_bound_majorantH_of_bound`, and `exists_geometric_bound_majorantH`.
* **Proposition 6.2 (`\label{MS}`, `L1189–1195`)**: `modifiedNagumoNorm_div_le_coeff_majorantV`.
* **Proposition 6.3 (`\label{boundvj}`, `L1237–1239`)**:
  `majorantV_convergent_and_geometric_bound`.
* **Corollary 6.4 (`\label{majNN}`, `L1297–1300`)**:
  `exists_modifiedNagumoNorm_bound_of_solution`.
* **Step 4 & Theorem 5.7 (`\label{GevreyRegularityTheorem}`, `L776–782`, `L1305–1325`)**:
  `isGevreyOrder_of_isGevreyOrder_rhs`, `gevreyRegularity_iff_of_ge_criticalValue`,
  `isGevreyOrder_formalSolution_iff_of_ge_criticalValue`, `isGevreyOrder_criticalValue_of_le`,
  `theorem_5_7_optimality`, and `exists_optimality_pde_witness`.
* **Corollary 5.8 (`L786–788`)**: `formalSolution_convergent_or_gevrey_of_convergent` and
  `formalSolution_convergent_or_gevrey_of_analytic`.

All declarations use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2309_01702

/-! ### Step 3 Majorant Data (`L1155–1187`, `L1246–1258`) -/

section MajorantData

/-- Majorant coefficient `g_{j, s} = ‖f_{j,*}‖_{(j+κ)α_σ, r, s} / (m₀(j+κ) Γ(1 + σ(j+κ)))`
(`L1156`). -/
noncomputable def majorantG {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) (σ r : ℝ)
    (f : PowerSeries (HolomorphicPolydisc eq.ρ)) (j : ℕ) : ℝ :=
  modifiedNagumoNorm (((j + eq.κ : ℕ) : ℝ) • alphaSigma eq σ) r eq.s
      (momentTimeCoeff eq.m₀ f j) /
    (momentSeq eq.m₀ (j + eq.κ) * Real.Gamma (1 + σ * ((j + eq.κ : ℕ) : ℝ)))

/-- Definitional unfolding of `majorantG`. -/
theorem majorantG_def {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) (σ r : ℝ)
    (f : PowerSeries (HolomorphicPolydisc eq.ρ)) (j : ℕ) :
    majorantG eq σ r f j =
      modifiedNagumoNorm (((j + eq.κ : ℕ) : ℝ) • alphaSigma eq σ) r eq.s
          (momentTimeCoeff eq.m₀ f j) /
        (momentSeq eq.m₀ (j + eq.κ) * Real.Gamma (1 + σ * ((j + eq.κ : ℕ) : ℝ))) := by
  rw [majorantG]

/-- Nonnegativity of `majorantG`. -/
theorem majorantG_nonneg {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N} {σ r : ℝ}
    (hσ : 0 ≤ σ) (hr₀ : 0 < r) (hrρ : r < minRadius eq.ρ)
    (f : PowerSeries (HolomorphicPolydisc eq.ρ)) (j : ℕ) :
    0 ≤ majorantG eq σ r f j := by
  rw [majorantG_def]
  have hs0 : ∀ d, 0 < eq.s d := fun d ↦ by linarith [eq.hs d]
  have hα : IsNagumoAlpha (((j + eq.κ : ℕ) : ℝ) • alphaSigma eq σ) :=
    (isNagumoAlpha_of_one_le (one_le_alphaSigma hσ)).natCast_smul (j + eq.κ)
  have hnum := modifiedNagumoNorm_nonneg hα hr₀ hrρ hs0 (momentTimeCoeff eq.m₀ f j)
  have hden : 0 < momentSeq eq.m₀ (j + eq.κ) * Real.Gamma (1 + σ * ((j + eq.κ : ℕ) : ℝ)) :=
    mul_pos (eq.hm₀.isMoment.momentSeq_pos _) (Real.Gamma_pos_of_pos (by positivity))
  exact div_nonneg hnum hden.le

/-- Majorant term coefficient
`C₅ ‖a_{k; j}‖_{j α_σ, r, s} / Γ(1 + σ j)` appearing in the Step 2 recurrence (`L1156`). -/
noncomputable def majorantTermCoeff {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (σ r C₅ : ℝ) (k : Fin eq.numTerms) (j : ℕ) : ℝ :=
  C₅ * modifiedNagumoNorm ((j : ℝ) • alphaSigma eq σ) r eq.s
      (timeTaylorCoeff eq.hρ₀ (eq.terms k).coeff j) /
    Real.Gamma (1 + σ * (j : ℝ))

/-- Definitional unfolding of `majorantTermCoeff`. -/
theorem majorantTermCoeff_def {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (σ r C₅ : ℝ) (k : Fin eq.numTerms) (j : ℕ) :
    majorantTermCoeff eq σ r C₅ k j =
      C₅ * modifiedNagumoNorm ((j : ℝ) • alphaSigma eq σ) r eq.s
          (timeTaylorCoeff eq.hρ₀ (eq.terms k).coeff j) /
        Real.Gamma (1 + σ * (j : ℝ)) := by
  rw [majorantTermCoeff]

/-- Nonnegativity of `majorantTermCoeff`. -/
theorem majorantTermCoeff_nonneg {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N} {σ r C₅ : ℝ}
    (hσ : 0 ≤ σ) (hr₀ : 0 < r) (hrρ : r < minRadius eq.ρ) (hC₅ : 0 ≤ C₅)
    (k : Fin eq.numTerms) (j : ℕ) :
    0 ≤ majorantTermCoeff eq σ r C₅ k j := by
  rw [majorantTermCoeff_def]
  have hs0 : ∀ d, 0 < eq.s d := fun d ↦ by linarith [eq.hs d]
  have hα : IsNagumoAlpha ((j : ℝ) • alphaSigma eq σ) :=
    (isNagumoAlpha_of_one_le (one_le_alphaSigma hσ)).natCast_smul j
  have hnorm := modifiedNagumoNorm_nonneg hα hr₀ hrρ hs0
    (timeTaylorCoeff eq.hρ₀ (eq.terms k).coeff j)
  have hG : 0 < Real.Gamma (1 + σ * (j : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
  exact div_nonneg (mul_nonneg hC₅ hnorm) hG.le

/-- Exponent shift `κ + v_k - ∑ ℓ, r_ℓ i_ℓ - 1` of term `k` in `majorantAlpha` (`L1250`). -/
def majorantShiftExp {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (k : Fin eq.numTerms) : ℕ :=
  eq.κ + (eq.terms k).v - (∑ ℓ : Fin (eq.terms k).n, (eq.terms k).r ℓ * (eq.terms k).i ℓ) - 1

/-- Definitional unfolding of `majorantShiftExp`. -/
theorem majorantShiftExp_def {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (k : Fin eq.numTerms) :
    majorantShiftExp eq k =
      eq.κ + (eq.terms k).v -
        (∑ ℓ : Fin (eq.terms k).n, (eq.terms k).r ℓ * (eq.terms k).i ℓ) - 1 := by
  rw [majorantShiftExp]

/-- Under `SatisfiesAss1 eq`, `majorantShiftExp eq k + 1 + ∑ ℓ, r_ℓ i_ℓ = eq.κ + (eq.terms k).v`
(`L1259`). -/
theorem majorantShiftExp_add_eq {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    (hAss1 : SatisfiesAss1 eq) (k : Fin eq.numTerms) :
    majorantShiftExp eq k + 1 +
        ∑ ℓ : Fin (eq.terms k).n, (eq.terms k).r ℓ * (eq.terms k).i ℓ =
      eq.κ + (eq.terms k).v := by
  rw [majorantShiftExp_def]
  have hlt := (satisfiesAss1_def eq).mp hAss1 k
  omega

/-- The majorant coefficient series `α(X)` (`L1250`). -/
noncomputable def majorantAlpha {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (σ r C₅ : ℝ) : PowerSeries ℝ :=
  ∑ k : Fin eq.numTerms,
    PowerSeries.X ^ majorantShiftExp eq k * PowerSeries.mk (majorantTermCoeff eq σ r C₅ k)

/-- Definitional unfolding of `majorantAlpha`. -/
theorem majorantAlpha_def {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) (σ r C₅ : ℝ) :
    majorantAlpha eq σ r C₅ =
      ∑ k : Fin eq.numTerms,
        PowerSeries.X ^ majorantShiftExp eq k *
          PowerSeries.mk (majorantTermCoeff eq σ r C₅ k) := by
  rw [majorantAlpha]

/-- Coefficient formula for `majorantAlpha eq σ r C₅`. -/
theorem coeff_majorantAlpha {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) (σ r C₅ : ℝ)
    (j : ℕ) :
    PowerSeries.coeff j (majorantAlpha eq σ r C₅) =
      ∑ k : Fin eq.numTerms,
        if majorantShiftExp eq k ≤ j then
          majorantTermCoeff eq σ r C₅ k (j - majorantShiftExp eq k)
        else 0 := by
  rw [majorantAlpha_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp

/-- Nonnegativity of every coefficient of `majorantAlpha`. -/
theorem coeff_majorantAlpha_nonneg {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N} {σ r C₅ : ℝ}
    (hσ : 0 ≤ σ) (hr₀ : 0 < r) (hrρ : r < minRadius eq.ρ) (hC₅ : 0 ≤ C₅) (j : ℕ) :
    0 ≤ PowerSeries.coeff j (majorantAlpha eq σ r C₅) := by
  rw [coeff_majorantAlpha]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs
  · exact majorantTermCoeff_nonneg hσ hr₀ hrρ hC₅ k _
  · exact le_rfl

/-- The majorant data series `h(X)` (`L1251–1258`). -/
noncomputable def majorantH {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) (σ r : ℝ)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ) (f : PowerSeries (HolomorphicPolydisc eq.ρ)) :
    PowerSeries ℝ :=
  PowerSeries.mk fun j ↦
    if j = 0 then 1 + modifiedNagumoNorm 0 r eq.s (φ ⟨0, eq.hκ⟩) / momentSeq eq.m₀ 0
    else if h : j < eq.κ then
      modifiedNagumoNorm ((j : ℝ) • alphaSigma eq σ) r eq.s (φ ⟨j, h⟩) /
        (momentSeq eq.m₀ j * Real.Gamma (1 + σ * (j : ℝ)))
    else majorantG eq σ r f (j - eq.κ)

/-- Definitional unfolding of `majorantH`. -/
theorem majorantH_def {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) (σ r : ℝ)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ) (f : PowerSeries (HolomorphicPolydisc eq.ρ)) :
    majorantH eq σ r φ f =
      PowerSeries.mk fun j ↦
        if j = 0 then 1 + modifiedNagumoNorm 0 r eq.s (φ ⟨0, eq.hκ⟩) / momentSeq eq.m₀ 0
        else if h : j < eq.κ then
          modifiedNagumoNorm ((j : ℝ) • alphaSigma eq σ) r eq.s (φ ⟨j, h⟩) /
            (momentSeq eq.m₀ j * Real.Gamma (1 + σ * (j : ℝ)))
        else majorantG eq σ r f (j - eq.κ) := by
  rw [majorantH]

/-- Constant coefficient `A₀ = 1 + ‖φ₀‖_{0, r, s} / m₀(0)` of `majorantH` (`L1256`). -/
@[simp]
theorem coeff_majorantH_zero {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) (σ r : ℝ)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ) (f : PowerSeries (HolomorphicPolydisc eq.ρ)) :
    PowerSeries.coeff 0 (majorantH eq σ r φ f) =
      1 + modifiedNagumoNorm 0 r eq.s (φ ⟨0, eq.hκ⟩) / momentSeq eq.m₀ 0 := by
  rw [majorantH_def, PowerSeries.coeff_mk]; simp

/-- Coefficient of `majorantH` at `0 < j < eq.κ` (`L1257`). -/
theorem coeff_majorantH_of_pos_lt {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) (σ r : ℝ)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ) (f : PowerSeries (HolomorphicPolydisc eq.ρ))
    {j : ℕ} (hj0 : j ≠ 0) (hjκ : j < eq.κ) :
    PowerSeries.coeff j (majorantH eq σ r φ f) =
      modifiedNagumoNorm ((j : ℝ) • alphaSigma eq σ) r eq.s (φ ⟨j, hjκ⟩) /
        (momentSeq eq.m₀ j * Real.Gamma (1 + σ * (j : ℝ))) := by
  rw [majorantH_def, PowerSeries.coeff_mk]
  split_ifs with h0
  · exact absurd h0 hj0
  · rfl

/-- Coefficient of `majorantH` at `eq.κ ≤ j` (`L1251`). -/
theorem coeff_majorantH_of_le {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) (σ r : ℝ)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ) (f : PowerSeries (HolomorphicPolydisc eq.ρ))
    {j : ℕ} (hjκ : eq.κ ≤ j) :
    PowerSeries.coeff j (majorantH eq σ r φ f) = majorantG eq σ r f (j - eq.κ) := by
  rw [majorantH_def, PowerSeries.coeff_mk]
  split_ifs with h0 h1
  · have := eq.hκ; omega
  · omega
  · rfl

/-- Lower bound `1 ≤ PowerSeries.coeff 0 (majorantH eq σ r φ f)`. -/
theorem one_le_coeff_zero_majorantH {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    {σ r : ℝ} (hr₀ : 0 < r) (hrρ : r < minRadius eq.ρ)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ) (f : PowerSeries (HolomorphicPolydisc eq.ρ)) :
    1 ≤ PowerSeries.coeff 0 (majorantH eq σ r φ f) := by
  have hs0 : ∀ d, 0 < eq.s d := fun d ↦ by linarith [eq.hs d]
  rw [coeff_majorantH_zero]
  have hnorm := modifiedNagumoNorm_nonneg isNagumoAlpha_zero hr₀ hrρ hs0 (φ ⟨0, eq.hκ⟩)
  linarith [div_nonneg hnorm (eq.hm₀.isMoment.momentSeq_pos 0).le]

/-- Nonnegativity of every coefficient of `majorantH`. -/
theorem coeff_majorantH_nonneg {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N} {σ r : ℝ}
    (hσ : 0 ≤ σ) (hr₀ : 0 < r) (hrρ : r < minRadius eq.ρ)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ) (f : PowerSeries (HolomorphicPolydisc eq.ρ))
    (j : ℕ) :
    0 ≤ PowerSeries.coeff j (majorantH eq σ r φ f) := by
  have hs0 : ∀ d, 0 < eq.s d := fun d ↦ by linarith [eq.hs d]
  rcases eq_or_ne j 0 with rfl | hj0
  · exact zero_le_one.trans (one_le_coeff_zero_majorantH hr₀ hrρ φ f)
  · by_cases hjκ : j < eq.κ
    · rw [coeff_majorantH_of_pos_lt eq σ r φ f hj0 hjκ]
      have hα := (isNagumoAlpha_of_one_le (one_le_alphaSigma (eq := eq) hσ)).natCast_smul j
      exact div_nonneg (modifiedNagumoNorm_nonneg hα hr₀ hrρ hs0 _)
        (mul_pos (eq.hm₀.isMoment.momentSeq_pos j) (Real.Gamma_pos_of_pos (by positivity))).le
    · rw [coeff_majorantH_of_le eq σ r φ f (not_lt.mp hjκ)]
      exact majorantG_nonneg hσ hr₀ hrρ f _

/-- The formal majorant series `V(X) = ∑_{j ≥ 0} v_j X^j` solving
`V(X) = X α(X) V(X)^{r̃} + h(X)` (`L1172–1187`, `L1246`, `L1263`). -/
noncomputable def majorantV {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) (σ r C₅ : ℝ)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ) (f : PowerSeries (HolomorphicPolydisc eq.ρ)) :
    PowerSeries ℝ :=
  majorantSolution (maxTotalOrder eq) (majorantAlpha eq σ r C₅) (majorantH eq σ r φ f)

/-- Definitional unfolding of `majorantV`. -/
theorem majorantV_def {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) (σ r C₅ : ℝ)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ) (f : PowerSeries (HolomorphicPolydisc eq.ρ)) :
    majorantV eq σ r C₅ φ f =
      majorantSolution (maxTotalOrder eq) (majorantAlpha eq σ r C₅)
        (majorantH eq σ r φ f) := by
  rw [majorantV]

/-- Functional equation `V(X) = X α(X) V(X)^{r̃} + h(X)` satisfied by `majorantV` (`L1246`). -/
theorem majorantV_eq {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) (σ r C₅ : ℝ)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ) (f : PowerSeries (HolomorphicPolydisc eq.ρ)) :
    majorantV eq σ r C₅ φ f =
      PowerSeries.X * majorantAlpha eq σ r C₅ *
          (majorantV eq σ r C₅ φ f) ^ maxTotalOrder eq +
        majorantH eq σ r φ f := by
  rw [majorantV_def]
  exact majorantSolution_eq _ _ _

/-- Zero-degree coefficient of `majorantV` (`L1178`). -/
@[simp]
theorem coeff_zero_majorantV {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) (σ r C₅ : ℝ)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ) (f : PowerSeries (HolomorphicPolydisc eq.ρ)) :
    PowerSeries.coeff 0 (majorantV eq σ r C₅ φ f) =
      1 + modifiedNagumoNorm 0 r eq.s (φ ⟨0, eq.hκ⟩) / momentSeq eq.m₀ 0 := by
  rw [majorantV_def, coeff_zero_majorantSolution, coeff_majorantH_zero]

/-- Lower bound `1 ≤ PowerSeries.coeff 0 (majorantV eq σ r C₅ φ f)` (`L1214`). -/
theorem one_le_coeff_zero_majorantV {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    {σ r C₅ : ℝ} (hr₀ : 0 < r) (hrρ : r < minRadius eq.ρ)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ) (f : PowerSeries (HolomorphicPolydisc eq.ρ)) :
    1 ≤ PowerSeries.coeff 0 (majorantV eq σ r C₅ φ f) := by
  rw [majorantV_def, coeff_zero_majorantSolution]
  exact one_le_coeff_zero_majorantH hr₀ hrρ φ f

/-- Nonnegativity of every coefficient of `majorantV`. -/
theorem coeff_majorantV_nonneg {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N} {σ r C₅ : ℝ}
    (hσ : 0 ≤ σ) (hr₀ : 0 < r) (hrρ : r < minRadius eq.ρ) (hC₅ : 0 ≤ C₅)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ) (f : PowerSeries (HolomorphicPolydisc eq.ρ))
    (j : ℕ) :
    0 ≤ PowerSeries.coeff j (majorantV eq σ r C₅ φ f) := by
  rw [majorantV_def]
  exact coeff_majorantSolution_nonneg _ (coeff_majorantAlpha_nonneg hσ hr₀ hrρ hC₅)
    (coeff_majorantH_nonneg hσ hr₀ hrρ φ f) j

end MajorantData

/-! ### Lemma 6.1 (`\label{MajorantGjsAlphaiqrjs}`, `L1159–1162`) -/

section Lemma61

private lemma exp_neg_two_le_gamma_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    Real.exp (-2) ≤ Real.Gamma x := by
  by_cases hx2 : 2 ≤ x
  · exact (Real.exp_le_one_iff.mpr (by norm_num)).trans
      (Real.Gamma_two ▸ Real.Gamma_strictMonoOn_Ici.monotoneOn (le_refl 2) hx2 hx2)
  · push Not at hx2
    have hpi : 1 ≤ Real.sqrt (2 * Real.pi) :=
      Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
    calc Real.exp (-2) = 1 * 1 * Real.exp (-2) := by ring
      _ ≤ Real.sqrt (2 * Real.pi) * x ^ (x - 1 / 2) * Real.exp (-x) :=
        mul_le_mul (mul_le_mul hpi (Real.one_le_rpow hx (by linarith)) zero_le_one
          (by positivity)) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
      _ ≤ Real.Gamma x := Real.stirling_le_Gamma_of_one_le hx

private lemma gamma_one_add_mul_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.Gamma (1 + x) * Real.Gamma (1 + y) ≤ Real.Gamma (1 + x + y) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos; · simp
  rcases eq_or_lt_of_le hy with rfl | hy_pos; · simp
  have hxy : 0 < x + y := add_pos hx_pos hy_pos
  have hconv1 := Real.convexOn_log_Gamma.2 (mem_Ioi.mpr zero_lt_one)
    (mem_Ioi.mpr (by linarith : 0 < 1 + x + y)) (div_nonneg hy_pos.le hxy.le)
    (div_nonneg hx_pos.le hxy.le) (by rw [← add_div, add_comm, div_self hxy.ne'])
  have hconv2 := Real.convexOn_log_Gamma.2 (mem_Ioi.mpr zero_lt_one)
    (mem_Ioi.mpr (by linarith : 0 < 1 + x + y)) (div_nonneg hx_pos.le hxy.le)
    (div_nonneg hy_pos.le hxy.le) (by rw [← add_div, div_self hxy.ne'])
  simp only [Function.comp_apply, Real.Gamma_one, Real.log_one, smul_eq_mul, mul_zero,
    zero_add] at hconv1 hconv2
  rw [show y / (x + y) * 1 + x / (x + y) * (1 + x + y) = 1 + x by field_simp [hxy.ne']; ring]
    at hconv1
  rw [show x / (x + y) * 1 + y / (x + y) * (1 + x + y) = 1 + y by field_simp [hxy.ne']; ring]
    at hconv2
  have hxG : 0 < Real.Gamma (1 + x) := Real.Gamma_pos_of_pos (by linarith)
  have hyG : 0 < Real.Gamma (1 + y) := Real.Gamma_pos_of_pos (by linarith)
  refine (Real.log_le_log_iff (mul_pos hxG hyG) (Real.Gamma_pos_of_pos (by linarith))).mp ?_
  rw [Real.log_mul hxG.ne' hyG.ne']
  have hab : x / (x + y) + y / (x + y) = 1 := by rw [← add_div, div_self hxy.ne']
  calc Real.log (Real.Gamma (1 + x)) + Real.log (Real.Gamma (1 + y))
      ≤ (x / (x + y) + y / (x + y)) * Real.log (Real.Gamma (1 + x + y)) := by linarith
    _ = Real.log (Real.Gamma (1 + x + y)) := by rw [hab, one_mul]

/-- **Lemma 6.1(1), fixed-radius form (`\label{MajorantGjsAlphaiqrjs}`, `L1159–1162`)**:
if `f` satisfies a uniform `σ`-Gevrey estimate on `uniformPolydisc N r`, then `majorantG eq σ r f`
satisfies a geometric bound `majorantG eq σ r f j ≤ C' * B'^j`. -/
theorem exists_geometric_bound_majorantG_of_bound {N : ℕ} [NeZero N]
    {eq : NonlinearMomentPDE N} {σ r C K : ℝ} (hσ : 0 ≤ σ) (hr₀ : 0 < r)
    (hrρ : r < minRadius eq.ρ) (hC : 0 < C) (hK : 0 < K)
    (f : PowerSeries (HolomorphicPolydisc eq.ρ))
    (hf : ∀ j : ℕ, ∀ x ∈ uniformPolydisc N r,
      ‖HolomorphicOn.extend (PowerSeries.coeff j f) x‖ ≤ C * K ^ j * Real.Gamma (1 + σ * (j : ℝ))) :
    ∃ C' > 0, ∃ B' > 0, ∀ j : ℕ, majorantG eq σ r f j ≤ C' * B' ^ j := by
  have hs0 : ∀ d, 0 < eq.s d := fun d ↦ by linarith [eq.hs d]
  obtain ⟨A, hA, B, hB, hA_bd⟩ := exists_modifiedNagumoNorm_natCast_smul_le hs0 hr₀ hrρ hσ hC hK
    (fun j ↦ PowerSeries.coeff j f) hf (one_le_alphaSigma hσ)
  obtain ⟨a₀, ha₀_pos, ha₀_le⟩ := eq.hm₀.exists_lower_ratio
  let β : Fin N → ℝ := (eq.κ : ℝ) • alphaSigma eq σ
  have hβ1 : ∀ d, 1 ≤ β d := fun d ↦ by
    simpa only [β, Pi.smul_apply, smul_eq_mul] using one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast eq.hκ : (1 : ℝ) ≤ eq.κ) (one_le_alphaSigma hσ d)
  let Gκ : ℝ := Real.Gamma (1 + σ * (eq.κ : ℝ))
  have hGκ_pos : 0 < Gκ := Real.Gamma_pos_of_pos (by positivity)
  refine ⟨r ^ coordSum β * A * (a₀⁻¹) ^ eq.κ * Gκ⁻¹,
    mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hr₀ _) hA)
      (pow_pos (inv_pos.mpr ha₀_pos) _)) (inv_pos.mpr hGκ_pos), B, hB, fun j ↦ ?_⟩
  have hm0_j_pos : 0 < momentSeq eq.m₀ j := eq.hm₀.isMoment.momentSeq_pos j
  have hm0_jk_pos : 0 < momentSeq eq.m₀ (j + eq.κ) := eq.hm₀.isMoment.momentSeq_pos (j + eq.κ)
  have hGj_pos : 0 < Real.Gamma (1 + σ * (j : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
  have hGjk_pos : 0 < Real.Gamma (1 + σ * ((j + eq.κ : ℕ) : ℝ)) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hα_j : IsNagumoAlpha ((j : ℝ) • alphaSigma eq σ) :=
    (isNagumoAlpha_of_one_le (one_le_alphaSigma hσ)).natCast_smul j
  have hshift_idx : ((j + eq.κ : ℕ) : ℝ) • alphaSigma eq σ =
      (j : ℝ) • alphaSigma eq σ + β := by
    ext d; simp only [β, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add]; ring
  have hnorm_shift :
      modifiedNagumoNorm (((j + eq.κ : ℕ) : ℝ) • alphaSigma eq σ) r eq.s
          (momentTimeCoeff eq.m₀ f j) ≤
        r ^ coordSum β * (momentSeq eq.m₀ j * (A * B ^ j * Real.Gamma (1 + σ * (j : ℝ)))) := by
    rw [hshift_idx]
    refine (modifiedNagumoNorm_add_le_rpow_mul hα_j hβ1 hr₀ hrρ hs0 _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hr₀ _).le
    rw [momentTimeCoeff_def, modifiedNagumoNorm_smul hα_j hr₀ hrρ hs0, Complex.norm_real,
      Real.norm_of_nonneg hm0_j_pos.le]
    exact mul_le_mul_of_nonneg_left (hA_bd j) hm0_j_pos.le
  have hm0_ratio : momentSeq eq.m₀ j / momentSeq eq.m₀ (j + eq.κ) ≤ (a₀⁻¹) ^ eq.κ := by
    have hprod_ge1 : (1 : ℝ) ≤ ∏ m ∈ Finset.range eq.κ, ((j : ℝ) + (m : ℝ) + 1) ^ eq.s₀ := by
      have hprod1 : (1 : ℝ) = ∏ _m ∈ Finset.range eq.κ, (1 : ℝ) := by simp
      rw [hprod1]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun m _ ↦
        Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) m])
          eq.hs₀.le
    exact (momentSeq_div_add_le eq.hm₀.isMoment ha₀_pos ha₀_le j eq.κ).trans
      (div_le_self (pow_nonneg (inv_pos.mpr ha₀_pos).le _) hprod_ge1)
  have hG_ratio : Real.Gamma (1 + σ * (j : ℝ)) / Real.Gamma (1 + σ * ((j + eq.κ : ℕ) : ℝ)) ≤
      Gκ⁻¹ := by
    have hmul := gamma_one_add_mul_le (mul_nonneg hσ (Nat.cast_nonneg j))
      (mul_nonneg hσ (Nat.cast_nonneg eq.κ))
    rw [show 1 + σ * (j : ℝ) + σ * (eq.κ : ℝ) = 1 + σ * ((j + eq.κ : ℕ) : ℝ) by
      push_cast; ring] at hmul
    rw [div_le_iff₀ hGjk_pos, inv_mul_eq_div, le_div_iff₀ hGκ_pos]
    exact hmul
  rw [majorantG_def]
  calc modifiedNagumoNorm (((j + eq.κ : ℕ) : ℝ) • alphaSigma eq σ) r eq.s
          (momentTimeCoeff eq.m₀ f j) /
        (momentSeq eq.m₀ (j + eq.κ) * Real.Gamma (1 + σ * ((j + eq.κ : ℕ) : ℝ)))
      ≤ (r ^ coordSum β * (momentSeq eq.m₀ j * (A * B ^ j * Real.Gamma (1 + σ * (j : ℝ))))) /
          (momentSeq eq.m₀ (j + eq.κ) * Real.Gamma (1 + σ * ((j + eq.κ : ℕ) : ℝ))) :=
        div_le_div_of_nonneg_right hnorm_shift (mul_pos hm0_jk_pos hGjk_pos).le
    _ = (r ^ coordSum β * A * B ^ j) * (momentSeq eq.m₀ j / momentSeq eq.m₀ (j + eq.κ)) *
          (Real.Gamma (1 + σ * (j : ℝ)) / Real.Gamma (1 + σ * ((j + eq.κ : ℕ) : ℝ))) := by
        ring
    _ ≤ (r ^ coordSum β * A * B ^ j) * ((a₀⁻¹) ^ eq.κ) * Gκ⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hm0_ratio (by positivity)) hG_ratio
          (div_nonneg hGj_pos.le hGjk_pos.le) (by positivity)
    _ = (r ^ coordSum β * A * (a₀⁻¹) ^ eq.κ * Gκ⁻¹) * B ^ j := by ring

/-- **Lemma 6.1(1) (`\label{MajorantGjsAlphaiqrjs}`, `L1159–1162`)**:
for any `σ`-Gevrey series `f`, there exist `0 < r < minRadius eq.ρ` and `C', B' > 0` such that
`majorantG eq σ r f j ≤ C' * B'^j` for all `j : ℕ`. -/
theorem exists_geometric_bound_majorantG {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    {σ : ℝ} {f : PowerSeries (HolomorphicPolydisc eq.ρ)} (hf : IsGevreyOrder σ f) :
    ∃ r > 0, r < minRadius eq.ρ ∧ ∃ C' > 0, ∃ B' > 0, ∀ j : ℕ,
      majorantG eq σ r f j ≤ C' * B' ^ j := by
  rw [isGevreyOrder_def] at hf
  obtain ⟨hσ, r, hr₀, hrρ, C, hC, K, hK, hbd⟩ := hf
  exact ⟨r, hr₀, hrρ, exists_geometric_bound_majorantG_of_bound hσ hr₀ hrρ hC hK f hbd⟩

/-- **Lemma 6.1(2) (`\label{MajorantGjsAlphaiqrjs}`, `L1159–1162`)**:
uniform geometric bound `majorantTermCoeff eq σ r C₅ k j ≤ C'' * B''^j` for all `k` and `j`. -/
theorem exists_geometric_bound_majorantTermCoeff {N : ℕ} [NeZero N]
    {eq : NonlinearMomentPDE N} {σ r C₅ : ℝ} (hσ : 0 ≤ σ) (hr₀ : 0 < r)
    (hrρ : r < minRadius eq.ρ) (hC₅ : 0 < C₅) :
    ∃ C'' > 0, ∃ B'' > 0, ∀ (k : Fin eq.numTerms) (j : ℕ),
      majorantTermCoeff eq σ r C₅ k j ≤ C'' * B'' ^ j := by
  have hs0 : ∀ d, 0 < eq.s d := fun d ↦ by linarith [eq.hs d]
  have hterm : ∀ k : Fin eq.numTerms, ∃ Ck > 0, ∃ Bk > 0, ∀ j : ℕ,
      majorantTermCoeff eq σ r C₅ k j ≤ Ck * Bk ^ j := fun k ↦ by
    obtain ⟨Ck0, hCk0, hcauchy⟩ := timeTaylorCoeff_cauchy_bound eq.hρ₀ (half_pos eq.hρ₀)
      (half_lt_self eq.hρ₀) (r' := fun _ ↦ r) (r := fun d ↦ (r + eq.ρ d) / 2)
      (fun _ ↦ hr₀.le) (fun d ↦ by linarith [lt_minRadius_iff.mp hrρ d])
      (fun d ↦ by linarith [lt_minRadius_iff.mp hrρ d]) (eq.terms k).coeff
    have hcauchy_G : ∀ j : ℕ, ∀ x ∈ uniformPolydisc N r,
        ‖HolomorphicOn.extend (timeTaylorCoeff eq.hρ₀ (eq.terms k).coeff j) x‖ ≤
          (Ck0 * Real.exp 2) * (eq.ρ₀ / 2)⁻¹ ^ j * Real.Gamma (1 + σ * (j : ℝ)) := by
      intro j x hx
      rw [uniformPolydisc_def] at hx
      have hG1 : 1 ≤ Real.exp 2 * Real.Gamma (1 + σ * (j : ℝ)) := by
        have hlo := exp_neg_two_le_gamma_of_one_le
          (by linarith [mul_nonneg hσ (Nat.cast_nonneg j)] : 1 ≤ 1 + σ * (j : ℝ))
        have := mul_le_mul_of_nonneg_left hlo (Real.exp_pos 2).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      calc ‖HolomorphicOn.extend (timeTaylorCoeff eq.hρ₀ (eq.terms k).coeff j) x‖
          ≤ Ck0 * (eq.ρ₀ / 2)⁻¹ ^ j := hcauchy j x hx
        _ ≤ (Ck0 * (eq.ρ₀ / 2)⁻¹ ^ j) * (Real.exp 2 * Real.Gamma (1 + σ * (j : ℝ))) :=
            le_mul_of_one_le_right
              (mul_nonneg hCk0.le (pow_nonneg (inv_nonneg.mpr (half_pos eq.hρ₀).le) j)) hG1
        _ = (Ck0 * Real.exp 2) * (eq.ρ₀ / 2)⁻¹ ^ j * Real.Gamma (1 + σ * (j : ℝ)) := by ring
    obtain ⟨Ak, hAk, Bk, hBk, hMNN⟩ := exists_modifiedNagumoNorm_natCast_smul_le hs0 hr₀ hrρ hσ
      (mul_pos hCk0 (Real.exp_pos 2)) (inv_pos.mpr (half_pos eq.hρ₀))
      (fun j ↦ timeTaylorCoeff eq.hρ₀ (eq.terms k).coeff j) hcauchy_G
      (one_le_alphaSigma (eq := eq) hσ)
    refine ⟨C₅ * Ak, mul_pos hC₅ hAk, Bk, hBk, fun j ↦ ?_⟩
    have hGj_pos : 0 < Real.Gamma (1 + σ * (j : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
    rw [majorantTermCoeff_def, div_le_iff₀ hGj_pos]
    calc C₅ * modifiedNagumoNorm ((j : ℝ) • alphaSigma eq σ) r eq.s
            (timeTaylorCoeff eq.hρ₀ (eq.terms k).coeff j)
        ≤ C₅ * (Ak * Bk ^ j * Real.Gamma (1 + σ * (j : ℝ))) :=
          mul_le_mul_of_nonneg_left (hMNN j) hC₅.le
      _ = C₅ * Ak * Bk ^ j * Real.Gamma (1 + σ * (j : ℝ)) := by ring
  choose Ck hCk Bk hBk hbd using hterm
  let k₀ : Fin eq.numTerms := ⟨0, eq.hnumTerms⟩
  let C'' : ℝ := Finset.univ.sup' ⟨k₀, Finset.mem_univ _⟩ Ck
  let B'' : ℝ := Finset.univ.sup' ⟨k₀, Finset.mem_univ _⟩ Bk
  refine ⟨C'', (hCk k₀).trans_le (Finset.le_sup' Ck (Finset.mem_univ _)),
    B'', (hBk k₀).trans_le (Finset.le_sup' Bk (Finset.mem_univ _)), fun k j ↦ ?_⟩
  exact (hbd k j).trans (mul_le_mul (Finset.le_sup' Ck (Finset.mem_univ k))
    (pow_le_pow_left₀ (hBk k).le (Finset.le_sup' Bk (Finset.mem_univ k)) j)
    (pow_nonneg (hBk k).le j) ((hCk k₀).trans_le (Finset.le_sup' Ck (Finset.mem_univ _))).le)

/-- Geometric coefficient bound on `majorantAlpha eq σ r C₅` (`L1159–1162`, `L1261`). -/
theorem exists_geometric_bound_majorantAlpha {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    {σ r C₅ : ℝ} (hσ : 0 ≤ σ) (hr₀ : 0 < r) (hrρ : r < minRadius eq.ρ) (hC₅ : 0 < C₅) :
    ∃ Cα > 0, ∃ Bα > 0, ∀ j : ℕ, PowerSeries.coeff j (majorantAlpha eq σ r C₅) ≤ Cα * Bα ^ j := by
  obtain ⟨C'', hC'', B'', _, hbd⟩ := exists_geometric_bound_majorantTermCoeff hσ hr₀ hrρ hC₅
  let Bα : ℝ := max 1 B''
  have hBα1 : 1 ≤ Bα := le_max_left 1 B''
  refine ⟨(eq.numTerms : ℝ) * C'',
    mul_pos (Nat.cast_pos.mpr eq.hnumTerms) hC'', Bα, zero_lt_one.trans_le hBα1, fun j ↦ ?_⟩
  rw [coeff_majorantAlpha]
  have hterm : ∀ k : Fin eq.numTerms,
      (if majorantShiftExp eq k ≤ j then
        majorantTermCoeff eq σ r C₅ k (j - majorantShiftExp eq k) else 0) ≤ C'' * Bα ^ j := by
    intro k; split_ifs with hk
    · exact (hbd k (j - majorantShiftExp eq k)).trans
        (mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (by linarith [le_max_right 1 B''] : 0 ≤ B'' )
            (le_max_right 1 B'') _).trans
            (pow_le_pow_right₀ hBα1 (Nat.sub_le j _))) hC''.le)
    · positivity
  exact (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

/-- Geometric coefficient bound on `majorantH eq σ r φ f` given a geometric bound on `majorantG`
(`L1159–1162`, `L1261`). -/
theorem exists_geometric_bound_majorantH_of_bound {N : ℕ} [NeZero N]
    {eq : NonlinearMomentPDE N} {σ r : ℝ} (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ)
    {f : PowerSeries (HolomorphicPolydisc eq.ρ)}
    (hG : ∃ C' > 0, ∃ B' > 0, ∀ j : ℕ, majorantG eq σ r f j ≤ C' * B' ^ j) :
    ∃ Ch > 0, ∃ Bh > 0, ∀ j : ℕ, PowerSeries.coeff j (majorantH eq σ r φ f) ≤ Ch * Bh ^ j := by
  obtain ⟨C', hC', B', hB', hG_bd⟩ := hG
  let k₀ : Fin eq.κ := ⟨0, eq.hκ⟩
  let Mφ : ℝ := Finset.univ.sup' ⟨k₀, Finset.mem_univ _⟩
    fun j : Fin eq.κ ↦ PowerSeries.coeff j.1 (majorantH eq σ r φ f)
  let Ch : ℝ := max C' Mφ
  let Bh : ℝ := max 1 B'
  have hCh : 0 < Ch := hC'.trans_le (le_max_left _ _)
  have hBh1 : 1 ≤ Bh := le_max_left 1 B'
  refine ⟨Ch, hCh, Bh, zero_lt_one.trans_le hBh1, fun j ↦ ?_⟩
  by_cases hj : j < eq.κ
  · have hle : PowerSeries.coeff j (majorantH eq σ r φ f) ≤ Ch :=
      (Finset.le_sup' (fun m : Fin eq.κ ↦ PowerSeries.coeff m.1 (majorantH eq σ r φ f))
        (Finset.mem_univ (⟨j, hj⟩ : Fin eq.κ))).trans (le_max_right _ _)
    exact hle.trans (le_mul_of_one_le_right hCh.le (one_le_pow₀ hBh1))
  · rw [coeff_majorantH_of_le eq σ r φ f (not_lt.mp hj)]
    calc majorantG eq σ r f (j - eq.κ) ≤ C' * B' ^ (j - eq.κ) := hG_bd _
      _ ≤ Ch * Bh ^ (j - eq.κ) :=
        mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hB'.le (le_max_right 1 B') _)
          (pow_nonneg hB'.le _) hCh.le
      _ ≤ Ch * Bh ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hBh1 (Nat.sub_le j eq.κ)) hCh.le

/-- Geometric coefficient bound on `majorantH eq σ r φ f` when `f` is `σ`-Gevrey on
`uniformPolydisc N r`. -/
theorem exists_geometric_bound_majorantH {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    {σ r C K : ℝ} (hσ : 0 ≤ σ) (hr₀ : 0 < r) (hrρ : r < minRadius eq.ρ) (hC : 0 < C)
    (hK : 0 < K) (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ)
    (f : PowerSeries (HolomorphicPolydisc eq.ρ))
    (hf : ∀ j : ℕ, ∀ x ∈ uniformPolydisc N r,
      ‖HolomorphicOn.extend (PowerSeries.coeff j f) x‖ ≤ C * K ^ j * Real.Gamma (1 + σ * (j : ℝ))) :
    ∃ Ch > 0, ∃ Bh > 0, ∀ j : ℕ, PowerSeries.coeff j (majorantH eq σ r φ f) ≤ Ch * Bh ^ j :=
  exists_geometric_bound_majorantH_of_bound φ
    (exists_geometric_bound_majorantG_of_bound hσ hr₀ hrρ hC hK f hf)

end Lemma61

/-! ### Propositions 6.2–6.3 and Corollary 6.4 -/

section MajorantComparisonAndBounds

private lemma sum_termFactor {N κ : ℕ} {ρ₀ : ℝ} {ρ : Fin N → ℝ}
    {M : Type*} [AddCommMonoid M] (t : MomentPdeTerm N κ ρ₀ ρ) (f : Fin t.n → M) :
    (∑ ℓ : Fin t.n, t.r ℓ • f ℓ) = ∑ a : Fin (termTotalOrder t), f (termFactorIndex t a) := by
  have h1 : (∑ ℓ : Fin t.n, t.r ℓ • f ℓ) = ∑ p : (ℓ : Fin t.n) × Fin (t.r ℓ), f p.1 := by
    rw [Fintype.sum_sigma (fun p : (ℓ : Fin t.n) × Fin (t.r ℓ) ↦ f p.1)]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by
      dsimp only; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have h2 := Fintype.sum_equiv finSigmaFinEquiv (fun p : (ℓ : Fin t.n) × Fin (t.r ℓ) ↦ f p.1)
    (fun a ↦ f (finSigmaFinEquiv.symm a).1) fun p ↦ by rw [Equiv.symm_apply_apply]
  exact h1.trans (h2.trans (Fintype.sum_equiv (finCongr (termTotalOrder_def t).symm) _ _
    fun a ↦ by rw [termFactorIndex_def]; rfl))

private lemma sum_castLE_dite_eq {R rMax : ℕ} (hRr : R ≤ rMax) (g : Fin R → ℕ) :
    (∑ b : Fin rMax, if hb : b.1 < R then g ⟨b.1, hb⟩ else 0) = ∑ a : Fin R, g a := by
  let g' : ℕ → ℕ := fun n ↦ if hn : n < R then g ⟨n, hn⟩ else 0
  rw [show (∑ b : Fin rMax, if hb : b.1 < R then g ⟨b.1, hb⟩ else 0) = ∑ b : Fin rMax, g' b.1
    from rfl, Fin.sum_univ_eq_sum_range g' rMax, ← Nat.add_sub_cancel' hRr, Finset.sum_range_add]
  have htail : ∑ m ∈ Finset.range (rMax - R), g' (R + m) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      dsimp only [g']; split_ifs with h
      · omega
      · rfl
  rw [htail, add_zero, ← Fin.sum_univ_eq_sum_range g' R]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [g']; split_ifs with h
  · rfl
  · exact absurd a.isLt h

private lemma prod_castLE_dite_le {R rMax : ℕ} (hRr : R ≤ rMax) (h_fun : Fin R → ℕ)
    {v : ℕ → ℝ} (hv_nn : ∀ a : Fin R, 0 ≤ v (h_fun a)) (hv0 : 1 ≤ v 0) :
    (∏ a : Fin R, v (h_fun a)) ≤
      ∏ b : Fin rMax, v (if hb : b.1 < R then h_fun ⟨b.1, hb⟩ else 0) := by
  let w' : ℕ → ℝ := fun n ↦ if hn : n < R then v (h_fun ⟨n, hn⟩) else v 0
  have hrew : (∏ b : Fin rMax, v (if hb : b.1 < R then h_fun ⟨b.1, hb⟩ else 0)) =
      ∏ b : Fin rMax, w' b.1 :=
    Finset.prod_congr rfl fun b _ ↦ by dsimp only [w']; split_ifs <;> rfl
  rw [hrew, Fin.prod_univ_eq_prod_range w' rMax, ← Nat.add_sub_cancel' hRr, Finset.prod_range_add]
  have hhead : ∏ n ∈ Finset.range R, w' n = ∏ a : Fin R, v (h_fun a) := by
    rw [← Fin.prod_univ_eq_prod_range w' R]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    dsimp only [w']; split_ifs with h
    · rfl
    · exact absurd a.isLt h
  have htail : 1 ≤ ∏ m ∈ Finset.range (rMax - R), w' (R + m) := by
    have hprod1 : (1 : ℝ) = ∏ _m ∈ Finset.range (rMax - R), (1 : ℝ) := by simp
    rw [hprod1]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun m _ ↦ ?_
    dsimp only [w']; split_ifs with h
    · omega
    · exact hv0
  rw [hhead]
  exact le_mul_of_one_le_right (Finset.prod_nonneg fun a _ ↦ hv_nn a) htail

private lemma coeff_mul_pow_nonneg {α w : PowerSeries ℝ} {r : ℕ}
    (hα : ∀ k, 0 ≤ PowerSeries.coeff k α) (hw : ∀ k, 0 ≤ PowerSeries.coeff k w) (m : ℕ) :
    0 ≤ PowerSeries.coeff m (α * w ^ r) := by
  rw [coeff_mul_pow_eq_sum_antidiagonalTuple]
  exact Finset.sum_nonneg fun t _ ↦
    mul_nonneg (hα (t 0)) (Finset.prod_nonneg fun i _ ↦ hw (t i.succ))

private lemma term_sum_le_coeff_X_pow_mul_pow {N κ : ℕ} {ρ₀ : ℝ} {ρ : Fin N → ℝ}
    (t : MomentPdeTerm N κ ρ₀ ρ) {E rMax j : ℕ}
    (hRr : termTotalOrder t ≤ rMax)
    (hS_add : E + 1 + ∑ ℓ : Fin t.n, t.r ℓ * t.i ℓ = κ + t.v)
    {β V : PowerSeries ℝ}
    (hβ_nn : ∀ m, 0 ≤ PowerSeries.coeff m β)
    (hv_nn : ∀ m, 0 ≤ PowerSeries.coeff m V)
    (hv0 : 1 ≤ PowerSeries.coeff 0 V) :
    (if t.v ≤ j then
      ∑ idx ∈ Finset.finsuppAntidiag
          (Finset.univ : Finset (Fin (termTotalOrder t + 1))) (j - t.v),
        PowerSeries.coeff (idx 0) β *
          ∏ a : Fin (termTotalOrder t),
            PowerSeries.coeff (idx a.succ + t.i (termFactorIndex t a)) V
    else 0) ≤
      PowerSeries.coeff (j + κ) (PowerSeries.X ^ (E + 1) * β * V ^ rMax) := by
  let R := termTotalOrder t
  by_cases hkv : t.v ≤ j
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkv h]
    have hE_le : E + 1 ≤ j + κ := by omega
    rw [coeff_X_pow_mul_pow_of_le (r := rMax) hE_le β V]
    let h_of : (Fin (R + 1) →₀ ℕ) → Fin R → ℕ :=
      fun idx a ↦ idx a.succ + t.i (termFactorIndex t a)
    let Φ : (Fin (R + 1) →₀ ℕ) → (Fin (rMax + 1) → ℕ) := fun idx ↦
      Fin.cons (idx 0) fun b : Fin rMax ↦
        if hb : b.1 < R then h_of idx ⟨b.1, hb⟩ else 0
    let s := Finset.finsuppAntidiag (Finset.univ : Finset (Fin (R + 1))) (j - t.v)
    let T := Finset.Nat.antidiagonalTuple (rMax + 1) (j + κ - (E + 1))
    have hΦ_mem : ∀ idx ∈ s, Φ idx ∈ T := fun idx hidx ↦ by
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ]
      simp only [Φ, Fin.cons_zero, Fin.cons_succ]
      rw [sum_castLE_dite_eq hRr (h_of idx)]
      have hsum_idx : ∑ b : Fin (R + 1), idx b = j - t.v :=
        (Finset.mem_finsuppAntidiag.mp hidx).1
      rw [Fin.sum_univ_succ] at hsum_idx
      have hsum_i : ∑ a : Fin R, t.i (termFactorIndex t a) =
          ∑ ℓ : Fin t.n, t.r ℓ * t.i ℓ := by
        have hs := sum_termFactor t t.i
        simp only [smul_eq_mul] at hs
        exact hs.symm
      have hsum_h : ∑ a : Fin R, h_of idx a =
          (∑ a : Fin R, idx a.succ) + ∑ ℓ : Fin t.n, t.r ℓ * t.i ℓ := by
        dsimp only [h_of]; rw [Finset.sum_add_distrib, hsum_i]
      rw [hsum_h, ← add_assoc, hsum_idx]
      omega
    have hΦ_inj : Set.InjOn Φ ↑s := fun idx₁ _ idx₂ _ heq ↦ by
      ext b
      refine Fin.cases ?_ (fun a ↦ ?_) b
      · simpa [Φ] using congrFun heq 0
      · have ha := congrFun heq (Fin.castLE hRr a).succ
        simp only [Φ, Fin.cons_succ, Fin.val_castLE, a.isLt, ↓reduceDIte, Fin.eta] at ha
        dsimp only [h_of] at ha; omega
    let f_term : (Fin (rMax + 1) → ℕ) → ℝ := fun p ↦
      PowerSeries.coeff (p 0) β * ∏ b : Fin rMax, PowerSeries.coeff (p b.succ) V
    have hterm_le : ∀ idx ∈ s,
        PowerSeries.coeff (idx 0) β *
            (∏ a : Fin R, PowerSeries.coeff (h_of idx a) V) ≤
          f_term (Φ idx) := fun idx _ ↦ by
      dsimp only [f_term]
      have h0 : Φ idx 0 = idx 0 := by simp [Φ]
      rw [h0]
      refine mul_le_mul_of_nonneg_left ?_ (hβ_nn (idx 0))
      simpa only [Φ, Fin.cons_succ] using
        prod_castLE_dite_le hRr (h_of idx) (v := fun m ↦ PowerSeries.coeff m V)
          (fun a ↦ hv_nn _) hv0
    calc ∑ idx ∈ s,
          PowerSeries.coeff (idx 0) β * ∏ a : Fin R, PowerSeries.coeff (h_of idx a) V
        ≤ ∑ idx ∈ s, f_term (Φ idx) := Finset.sum_le_sum hterm_le
      _ = ∑ p ∈ s.image Φ, f_term p := (Finset.sum_image (f := f_term) hΦ_inj).symm
      _ ≤ ∑ p ∈ T, f_term p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hΦ_mem)
            fun p _ _ ↦ mul_nonneg (hβ_nn (p 0)) (Finset.prod_nonneg fun b _ ↦ hv_nn (p b.succ))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkv,
      coeff_X_pow_mul_pow (r := rMax) (E + 1) (j + κ) β V]
    split_ifs with hE_le
    · exact Finset.sum_nonneg fun p _ ↦
        mul_nonneg (hβ_nn (p 0)) (Finset.prod_nonneg fun b _ ↦ hv_nn _)
    · exact le_rfl

/-- **Proposition 6.2 (`\label{MS}`, `L1189–1195`)**:
the normalized modified Nagumo norms of `u_{j,*}` are bounded above by the coefficients of the
majorant series `majorantV eq σ r C₅ φ f`. -/
theorem modifiedNagumoNorm_div_le_coeff_majorantV {N : ℕ} [NeZero N]
    {eq : NonlinearMomentPDE N} (hAss1 : SatisfiesAss1 eq)
    {φ : Fin eq.κ → HolomorphicPolydisc eq.ρ} {f u : PowerSeries (HolomorphicPolydisc eq.ρ)}
    (hsol : IsFormalSolution eq φ f u) {σ : ℝ} (hσc : criticalValue eq ≤ σ)
    {r : ℝ} (hr₀ : 0 < r) (hrρ : r < minRadius eq.ρ) {C₅ : ℝ} (hC₅ : 0 < C₅)
    (hC₅_rec : ∀ j : ℕ,
      modifiedNagumoNorm (((j + eq.κ : ℕ) : ℝ) • alphaSigma eq σ) r eq.s
          (momentTimeCoeff eq.m₀ u (j + eq.κ)) /
        (momentSeq eq.m₀ (j + eq.κ) * Real.Gamma (1 + σ * ((j + eq.κ : ℕ) : ℝ))) ≤
        modifiedNagumoNorm (((j + eq.κ : ℕ) : ℝ) • alphaSigma eq σ) r eq.s
            (momentTimeCoeff eq.m₀ f j) /
          (momentSeq eq.m₀ (j + eq.κ) * Real.Gamma (1 + σ * ((j + eq.κ : ℕ) : ℝ))) +
          ∑ k : Fin eq.numTerms, if (eq.terms k).v ≤ j then
            ∑ idx ∈ Finset.finsuppAntidiag Finset.univ (j - (eq.terms k).v),
              (C₅ * modifiedNagumoNorm ((idx 0 : ℝ) • alphaSigma eq σ) r eq.s
                  (timeTaylorCoeff eq.hρ₀ (eq.terms k).coeff (idx 0)) /
                Real.Gamma (1 + σ * (idx 0 : ℝ))) *
              ∏ a : Fin (termTotalOrder (eq.terms k)),
                let h := idx a.succ + (eq.terms k).i (termFactorIndex (eq.terms k) a)
                modifiedNagumoNorm ((h : ℝ) • alphaSigma eq σ) r eq.s
                    (momentTimeCoeff eq.m₀ u h) /
                  (momentSeq eq.m₀ h * Real.Gamma (1 + σ * (h : ℝ)))
          else 0)
    (j : ℕ) :
    0 ≤ modifiedNagumoNorm ((j : ℝ) • alphaSigma eq σ) r eq.s (momentTimeCoeff eq.m₀ u j) /
        (momentSeq eq.m₀ j * Real.Gamma (1 + σ * (j : ℝ))) ∧
      modifiedNagumoNorm ((j : ℝ) • alphaSigma eq σ) r eq.s (momentTimeCoeff eq.m₀ u j) /
        (momentSeq eq.m₀ j * Real.Gamma (1 + σ * (j : ℝ))) ≤
        PowerSeries.coeff j (majorantV eq σ r C₅ φ f) := by
  have hσ : 0 ≤ σ := (criticalValue_nonneg hAss1).trans hσc
  have hs0 : ∀ d, 0 < eq.s d := fun d ↦ by linarith [eq.hs d]
  let uNorm : ℕ → ℝ := fun m ↦
    modifiedNagumoNorm ((m : ℝ) • alphaSigma eq σ) r eq.s (momentTimeCoeff eq.m₀ u m) /
      (momentSeq eq.m₀ m * Real.Gamma (1 + σ * (m : ℝ)))
  let V : PowerSeries ℝ := majorantV eq σ r C₅ φ f
  let v : ℕ → ℝ := fun m ↦ PowerSeries.coeff m V
  have huNorm_nn : ∀ m : ℕ, 0 ≤ uNorm m := fun m ↦ by
    have hα := (isNagumoAlpha_of_one_le (one_le_alphaSigma (eq := eq) hσ)).natCast_smul m
    exact div_nonneg (modifiedNagumoNorm_nonneg hα hr₀ hrρ hs0 _)
      (mul_pos (eq.hm₀.isMoment.momentSeq_pos m) (Real.Gamma_pos_of_pos (by positivity))).le
  have hv_nn : ∀ m : ℕ, 0 ≤ v m :=
    coeff_majorantV_nonneg hσ hr₀ hrρ hC₅.le φ f
  have hv0 : 1 ≤ v 0 := one_le_coeff_zero_majorantV hr₀ hrρ φ f
  have hmain : ∀ m : ℕ, uNorm m ≤ v m := fun m ↦ by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases hm : m < eq.κ
      · have hinit := ((isFormalSolution_iff_recursion eq φ f u).mp hsol).1 ⟨m, hm⟩
        rcases eq_or_ne m 0 with rfl | hm0
        · dsimp only [uNorm, v, V]
          rw [hinit, Nat.cast_zero, zero_smul, mul_zero, add_zero, Real.Gamma_one, mul_one,
            coeff_zero_majorantV]
          linarith
        · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          dsimp only [uNorm, v, V]
          rw [hinit, majorantV_def, coeff_succ_majorantSolution,
            coeff_majorantH_of_pos_lt eq σ r φ f hm0 hm]
          exact le_add_of_nonneg_right (coeff_mul_pow_nonneg
            (coeff_majorantAlpha_nonneg hσ hr₀ hrρ hC₅.le)
            (fun k ↦ coeff_majorantSolution_nonneg _
              (coeff_majorantAlpha_nonneg hσ hr₀ hrρ hC₅.le)
              (coeff_majorantH_nonneg hσ hr₀ hrρ φ f) k) m')
      · obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = j + eq.κ :=
          ⟨m - eq.κ, (Nat.sub_add_cancel (not_lt.mp hm)).symm⟩
        have hrec_v : uNorm (j + eq.κ) ≤ majorantG eq σ r f j + ∑ k : Fin eq.numTerms,
            if (eq.terms k).v ≤ j then
              ∑ idx ∈ Finset.finsuppAntidiag
                  (Finset.univ : Finset (Fin (termTotalOrder (eq.terms k) + 1)))
                  (j - (eq.terms k).v),
                PowerSeries.coeff (idx 0) (PowerSeries.mk (majorantTermCoeff eq σ r C₅ k)) *
                  ∏ a : Fin (termTotalOrder (eq.terms k)),
                    v (idx a.succ + (eq.terms k).i (termFactorIndex (eq.terms k) a))
            else 0 := by
          refine (hC₅_rec j).trans (add_le_add (majorantG_def eq σ r f j).ge
            (Finset.sum_le_sum fun k _ ↦ ?_))
          split_ifs with hkv
          · refine Finset.sum_le_sum fun idx hidx ↦ ?_
            rw [PowerSeries.coeff_mk, majorantTermCoeff_def]
            refine mul_le_mul_of_nonneg_left
              (Finset.prod_le_prod₀ (fun _ _ ↦ huNorm_nn _) fun a _ ↦ ih _ ?_) ?_
            · have hle : idx a.succ ≤ j - (eq.terms k).v :=
                (Finset.mem_finsuppAntidiag.mp hidx).1 ▸
                  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a.succ)
              have hi := (eq.terms k).hi (termFactorIndex (eq.terms k) a)
              omega
            · rw [← majorantTermCoeff_def]
              exact majorantTermCoeff_nonneg hσ hr₀ hrρ hC₅.le k _
          · exact le_rfl
        have hv_split : v (j + eq.κ) =
            majorantG eq σ r f j +
              ∑ k : Fin eq.numTerms, PowerSeries.coeff (j + eq.κ)
                (PowerSeries.X ^ (majorantShiftExp eq k + 1) *
                  PowerSeries.mk (majorantTermCoeff eq σ r C₅ k) * V ^ maxTotalOrder eq) := by
          change PowerSeries.coeff (j + eq.κ) V = _
          conv_lhs => rw [show V = PowerSeries.X * majorantAlpha eq σ r C₅ * V ^ maxTotalOrder eq +
              majorantH eq σ r φ f from majorantV_eq eq σ r C₅ φ f,
            map_add, coeff_majorantH_of_le eq σ r φ f (Nat.le_add_left _ _), Nat.add_sub_cancel,
            add_comm]
          congr 1
          have hα_mul : PowerSeries.X * majorantAlpha eq σ r C₅ * V ^ maxTotalOrder eq =
              ∑ k : Fin eq.numTerms, PowerSeries.X ^ (majorantShiftExp eq k + 1) *
                PowerSeries.mk (majorantTermCoeff eq σ r C₅ k) * V ^ maxTotalOrder eq := by
            rw [majorantAlpha_def, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← mul_assoc, ← pow_succ']
          rw [hα_mul, map_sum]
        refine hrec_v.trans (hv_split ▸ add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_))
        exact term_sum_le_coeff_X_pow_mul_pow (eq.terms k) (termTotalOrder_le_maxTotalOrder eq k)
          (majorantShiftExp_add_eq hAss1 k)
          (fun m ↦ by
            rw [PowerSeries.coeff_mk]
            exact majorantTermCoeff_nonneg hσ hr₀ hrρ hC₅.le k m)
          hv_nn hv0
  exact ⟨huNorm_nn j, hmain j⟩

/-- **Proposition 6.3 (`\label{boundvj}`, `L1237–1239`)**:
given the geometric bound on `majorantG` from Lemma 6.1, `majorantV eq σ r C₅ φ f` is convergent
and complex-analytic on an open disc `Metric.ball 0 ρ'` (`ρ' > 0`) and satisfies a geometric
coefficient bound `PowerSeries.coeff j (majorantV eq σ r C₅ φ f) ≤ C' * K'^j`. -/
theorem majorantV_convergent_and_geometric_bound {N : ℕ} [NeZero N]
    {eq : NonlinearMomentPDE N} {σ r C₅ : ℝ} (hσ : 0 ≤ σ) (hr₀ : 0 < r)
    (hrρ : r < minRadius eq.ρ) (hC₅ : 0 < C₅)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ) {f : PowerSeries (HolomorphicPolydisc eq.ρ)}
    (hG : ∃ C' > 0, ∃ B' > 0, ∀ j : ℕ, majorantG eq σ r f j ≤ C' * B' ^ j) :
    (∃ ρ' > 0,
      (∀ z : ℂ, ‖z‖ < ρ' →
        Summable fun j : ℕ ↦
          ((PowerSeries.coeff j (majorantV eq σ r C₅ φ f) : ℝ) : ℂ) * z ^ j) ∧
      AnalyticOnNhd ℂ
        (fun z : ℂ ↦
          ∑' j : ℕ, ((PowerSeries.coeff j (majorantV eq σ r C₅ φ f) : ℝ) : ℂ) * z ^ j)
        (Metric.ball 0 ρ')) ∧
    (∃ C' > 0, ∃ K' > 0,
      ∀ j : ℕ, PowerSeries.coeff j (majorantV eq σ r C₅ φ f) ≤ C' * K' ^ j) := by
  have hr_ge : 1 ≤ maxTotalOrder eq := one_le_maxTotalOrder eq
  have hα_nn := coeff_majorantAlpha_nonneg (eq := eq) hσ hr₀ hrρ hC₅.le
  have hh_nn := coeff_majorantH_nonneg (eq := eq) hσ hr₀ hrρ φ f
  have hα_bd := exists_geometric_bound_majorantAlpha (eq := eq) hσ hr₀ hrρ hC₅
  have hh_bd := exists_geometric_bound_majorantH_of_bound φ hG
  rw [majorantV_def]
  exact ⟨exists_radius_summable_majorantSolution hr_ge hα_nn hh_nn hα_bd hh_bd,
    exists_geometric_bound_majorantSolution hr_ge hα_nn hh_nn hα_bd hh_bd⟩

/-- **Corollary 6.4 (`\label{majNN}`, `L1297–1300`)**:
for any `σ ≥ σ_c` and `σ`-Gevrey inhomogeneity `f`, the modified Nagumo norms of `u_{j,*}`
satisfy `‖u_{j,*}‖_{j α_σ, r, s} ≤ C' K'^j m₀(j) Γ(1 + σ j)` on some `0 < r < minRadius eq.ρ`. -/
theorem exists_modifiedNagumoNorm_bound_of_solution {N : ℕ} [NeZero N]
    {eq : NonlinearMomentPDE N} (hAss1 : SatisfiesAss1 eq)
    {φ : Fin eq.κ → HolomorphicPolydisc eq.ρ} {f u : PowerSeries (HolomorphicPolydisc eq.ρ)}
    (hsol : IsFormalSolution eq φ f u) {σ : ℝ} (hσc : criticalValue eq ≤ σ)
    (hf : IsGevreyOrder σ f) :
    ∃ r > 0, r < minRadius eq.ρ ∧ ∃ C' > 0, ∃ K' > 0, ∀ j : ℕ,
      modifiedNagumoNorm ((j : ℝ) • alphaSigma eq σ) r eq.s (momentTimeCoeff eq.m₀ u j) ≤
        C' * K' ^ j * momentSeq eq.m₀ j * Real.Gamma (1 + σ * (j : ℝ)) := by
  rw [isGevreyOrder_def] at hf
  obtain ⟨hσ, r, hr₀, hrρ, C₀, hC₀, K₀, hK₀, hf_bd⟩ := hf
  have hG := exists_geometric_bound_majorantG_of_bound hσ hr₀ hrρ hC₀ hK₀ f hf_bd
  obtain ⟨C₅, hC₅, hC₅_rec⟩ := stepTwo_recurrence_ineq hAss1 hsol hσc hr₀ hrρ
  obtain ⟨_, C', hC', K', hK', hv_bd⟩ :=
    majorantV_convergent_and_geometric_bound hσ hr₀ hrρ hC₅ φ hG
  refine ⟨r, hr₀, hrρ, C', hC', K', hK', fun j ↦ ?_⟩
  have hden_pos : 0 < momentSeq eq.m₀ j * Real.Gamma (1 + σ * (j : ℝ)) :=
    mul_pos (eq.hm₀.isMoment.momentSeq_pos j) (Real.Gamma_pos_of_pos (by positivity))
  have hms := (modifiedNagumoNorm_div_le_coeff_majorantV hAss1 hsol hσc hr₀ hrρ hC₅ hC₅_rec j).2
  have hle := (div_le_iff₀ hden_pos).mp (hms.trans (hv_bd j))
  exact hle.trans_eq (by ring)

end MajorantComparisonAndBounds

/-! ### Step 4 & Theorem 5.7 (`\label{GevreyRegularityTheorem}`, `L776–782`, `L1305–1325`) -/

section MainRegularityTheorem

/-- **Step 4 (`L1305–1310`) and Theorem 5.7(1), hard direction**:
if `u` formally solves `(EQ1)` with `σ`-Gevrey right-hand side `f` and `σ ≥ σ_c`, then `u` is
`σ`-Gevrey. -/
theorem isGevreyOrder_of_isGevreyOrder_rhs {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    (hAss1 : SatisfiesAss1 eq) {φ : Fin eq.κ → HolomorphicPolydisc eq.ρ}
    {f u : PowerSeries (HolomorphicPolydisc eq.ρ)} (hsol : IsFormalSolution eq φ f u)
    {σ : ℝ} (hσc : criticalValue eq ≤ σ) (hf : IsGevreyOrder σ f) :
    IsGevreyOrder σ u := by
  have hσ : 0 ≤ σ := (criticalValue_nonneg hAss1).trans hσc
  have hs0 : ∀ d, 0 < eq.s d := fun d ↦ by linarith [eq.hs d]
  obtain ⟨r, hr₀, hrρ, C', hC', K', hK', hMNN⟩ :=
    exists_modifiedNagumoNorm_bound_of_solution hAss1 hsol hσc hf
  let ρ' : ℝ := r / 2
  have hρ'₀ : 0 < ρ' := half_pos hr₀
  have hρ'r : ρ' < r := half_lt_self hr₀
  have hρ'ρ : ρ' < minRadius eq.ρ := hρ'r.trans hrρ
  obtain ⟨A, hA, hsup⟩ := exists_sup_norm_le_modifiedNagumoNorm hρ'₀ hρ'r hrρ hs0
  let B : ℝ := A ^ coordSum (alphaSigma eq σ)
  have hB : 0 < B := Real.rpow_pos_of_pos hA _
  refine (isGevreyOrder_iff_momentTimeCoeff eq.hm₀.isMoment σ u).mpr
    ⟨hσ, ρ', hρ'₀, hρ'ρ, C', hC', B * K', mul_pos hB hK', fun j x hx ↦ ?_⟩
  have hα_j : IsNagumoAlpha ((j : ℝ) • alphaSigma eq σ) :=
    (isNagumoAlpha_of_one_le (one_le_alphaSigma (eq := eq) hσ)).natCast_smul j
  have hApow : A ^ coordSum ((j : ℝ) • alphaSigma eq σ) = B ^ j := by
    rw [coordSum_smul, mul_comm, Real.rpow_mul hA.le, Real.rpow_natCast]
  calc ‖HolomorphicOn.extend (momentTimeCoeff eq.m₀ u j) x‖
      ≤ A ^ coordSum ((j : ℝ) • alphaSigma eq σ) *
          modifiedNagumoNorm ((j : ℝ) • alphaSigma eq σ) r eq.s (momentTimeCoeff eq.m₀ u j) :=
        hsup _ _ hα_j x hx
    _ = B ^ j *
          modifiedNagumoNorm ((j : ℝ) • alphaSigma eq σ) r eq.s (momentTimeCoeff eq.m₀ u j) := by
        rw [hApow]
    _ ≤ B ^ j * (C' * K' ^ j * momentSeq eq.m₀ j * Real.Gamma (1 + σ * (j : ℝ))) :=
        mul_le_mul_of_nonneg_left (hMNN j) (pow_nonneg hB.le j)
    _ = C' * (B * K') ^ j * momentSeq eq.m₀ j * Real.Gamma (1 + σ * (j : ℝ)) := by
        rw [mul_pow]; ring

/-- **Theorem 5.7(1) (`\label{GevreyRegularityTheorem}`, `L779`)**:
for any `σ ≥ criticalValue eq`, a formal solution `u` and inhomogeneity `f` of `(EQ1)` are
simultaneously `σ`-Gevrey (`IsGevreyOrder σ u ↔ IsGevreyOrder σ f`). -/
theorem gevreyRegularity_iff_of_ge_criticalValue {N : ℕ} [NeZero N]
    {eq : NonlinearMomentPDE N} (hAss1 : SatisfiesAss1 eq)
    {φ : Fin eq.κ → HolomorphicPolydisc eq.ρ} {f u : PowerSeries (HolomorphicPolydisc eq.ρ)}
    (hsol : IsFormalSolution eq φ f u) {σ : ℝ} (hσc : criticalValue eq ≤ σ) :
    IsGevreyOrder σ u ↔ IsGevreyOrder σ f :=
  ⟨isGevreyOrder_rhs_of_solution hsol, isGevreyOrder_of_isGevreyOrder_rhs hAss1 hsol hσc⟩

/-- **Theorem 5.7(1)** specialized to `u = formalSolution eq φ f`. -/
theorem isGevreyOrder_formalSolution_iff_of_ge_criticalValue {N : ℕ} [NeZero N]
    {eq : NonlinearMomentPDE N} (hAss1 : SatisfiesAss1 eq)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ) (f : PowerSeries (HolomorphicPolydisc eq.ρ))
    {σ : ℝ} (hσc : criticalValue eq ≤ σ) :
    IsGevreyOrder σ (formalSolution eq φ f) ↔ IsGevreyOrder σ f :=
  gevreyRegularity_iff_of_ge_criticalValue hAss1 (formalSolution_isFormalSolution eq φ f) hσc

/-- **Theorem 5.7(2), upper bound (`\label{GevreyRegularityTheorem}`, `L780`, `L1318–1322`)**:
if `f` is `σ`-Gevrey with `σ ≤ criticalValue eq`, then any formal solution `u` is
`(criticalValue eq)`-Gevrey. -/
theorem isGevreyOrder_criticalValue_of_le {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    (hAss1 : SatisfiesAss1 eq) {φ : Fin eq.κ → HolomorphicPolydisc eq.ρ}
    {f u : PowerSeries (HolomorphicPolydisc eq.ρ)} (hsol : IsFormalSolution eq φ f u)
    {σ : ℝ} (hσ : σ ≤ criticalValue eq) (hf : IsGevreyOrder σ f) :
    IsGevreyOrder (criticalValue eq) u :=
  isGevreyOrder_of_isGevreyOrder_rhs hAss1 hsol le_rfl (hf.mono hσ)

/-- **Theorem 5.7(2), sharpness (`\label{GevreyRegularityTheorem}`, `L780`, `L1324`, Prop. 6.7)**:
for any equation satisfying `ASS1`, `(slopeTerms eq).Nonempty`, and the structural hypotheses of
Proposition 6.7, there exist Cauchy data `φ`, `σ`-Gevrey right-hand side `f` (for every `σ ≥ 0`),
and formal solution `u` such that `u` is `(criticalValue eq)`-Gevrey and is `σ'`-Gevrey for no
`σ' < criticalValue eq`. -/
theorem theorem_5_7_optimality {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    (hρ_one : eq.ρ = fun _ : Fin N ↦ (1 : ℝ))
    (hAss1 : SatisfiesAss1 eq) (hS : (slopeTerms eq).Nonempty)
    {c_coeff : Fin eq.numTerms → ℝ} (hc_pos : ∀ k, 0 < c_coeff k)
    (hcoeff : ∀ k, (eq.terms k).coeff =
      algebraMap ℂ (HolomorphicPolydisc (Fin.cons eq.ρ₀ eq.ρ)) (c_coeff k : ℂ))
    {k_star : Fin eq.numTerms} (hk_star : k_star ∈ slopeTerms eq)
    (hmin : minSlope eq hS = edgeSlope eq k_star)
    {ℓ_star : Fin (eq.terms k_star).n}
    (hℓ_other : ∀ ℓ ≠ ℓ_star, (eq.terms k_star).i ℓ = 0 ∧ (eq.terms k_star).q ℓ = 0)
    (hr_star : (eq.terms k_star).r ℓ_star = 1) :
    ∃ (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ) (f u : PowerSeries (HolomorphicPolydisc eq.ρ)),
      IsFormalSolution eq φ f u ∧ (∀ σ ≥ 0, IsGevreyOrder σ f) ∧
        IsGevreyOrder (criticalValue eq) u ∧ ∀ σ' < criticalValue eq, ¬ IsGevreyOrder σ' u := by
  obtain ⟨φ, f, u, hsol, hf0, hnot⟩ := exists_optimality_data_of_exEq hρ_one hAss1 hS hc_pos
    hcoeff hk_star hmin hℓ_other hr_star
  exact ⟨φ, f, u, hsol, fun σ hσ ↦ hf0.mono hσ,
    isGevreyOrder_criticalValue_of_le hAss1 hsol (criticalValue_nonneg hAss1) hf0, hnot⟩

/-- Concrete non-vacuity witness for Theorem 5.7(2): there exists a `NonlinearMomentPDE 1` with
`criticalValue eq = 1`, Cauchy data `φ`, `σ`-Gevrey right-hand side `f` (for all `σ ≥ 0`), and
formal solution `u` that is `1`-Gevrey and `σ'`-Gevrey for no `σ' < 1`. -/
theorem exists_optimality_pde_witness :
    ∃ (eq : NonlinearMomentPDE 1),
      eq.ρ = (fun _ ↦ (1 : ℝ)) ∧ SatisfiesAss1 eq ∧ (slopeTerms eq).Nonempty ∧
        criticalValue eq = 1 ∧
        ∃ (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ) (f u : PowerSeries (HolomorphicPolydisc eq.ρ)),
          IsFormalSolution eq φ f u ∧ (∀ σ ≥ 0, IsGevreyOrder σ f) ∧
            IsGevreyOrder (criticalValue eq) u ∧
            (∀ σ' < criticalValue eq, ¬ IsGevreyOrder σ' u) := by
  obtain ⟨eq, hρ, hAss1, hS, hcrit, φ, f, u, hsol, hf0, hnot⟩ := exists_exEq_pde_witness
  exact ⟨eq, hρ, hAss1, hS, hcrit, φ, f, u, hsol, fun σ hσ ↦ hf0.mono hσ,
    isGevreyOrder_criticalValue_of_le hAss1 hsol (criticalValue_nonneg hAss1) hf0, hnot⟩

end MainRegularityTheorem

/-! ### Corollary 5.8 (`L786–788`) -/

section Corollary58

/-- **Corollary 5.8 (`L786–788`), Gevrey-0 formulation**:
if the inhomogeneity `f` is `0`-Gevrey (convergent), then any formal solution `u` is `0`-Gevrey
when `slopeTerms eq = ∅`, and `(minSlope eq hS)⁻¹`-Gevrey when `hS : (slopeTerms eq).Nonempty`. -/
theorem formalSolution_convergent_or_gevrey_of_convergent {N : ℕ} [NeZero N]
    {eq : NonlinearMomentPDE N} (hAss1 : SatisfiesAss1 eq)
    {φ : Fin eq.κ → HolomorphicPolydisc eq.ρ} {f u : PowerSeries (HolomorphicPolydisc eq.ρ)}
    (hsol : IsFormalSolution eq φ f u) (hf : IsGevreyOrder 0 f) :
    (slopeTerms eq = ∅ → IsGevreyOrder 0 u) ∧
      (∀ hS : (slopeTerms eq).Nonempty, IsGevreyOrder (minSlope eq hS)⁻¹ u) := by
  refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
  · have hσc : criticalValue eq = 0 := criticalValue_of_empty eq hS
    have hu := isGevreyOrder_criticalValue_of_le hAss1 hsol hσc.ge hf
    rwa [hσc] at hu
  · have hσc : criticalValue eq = (minSlope eq hS)⁻¹ := criticalValue_of_nonempty eq hS
    have hu := isGevreyOrder_criticalValue_of_le hAss1 hsol (criticalValue_nonneg hAss1) hf
    rwa [hσc] at hu

/-- **Corollary 5.8 (`L786–788`), spacetime-analytic formulation**:
if `f` comes from a convergent spacetime analytic function `f_an ∈ 𝒪(D_{ρ₀', ρ₁, …, ρ_N})`, then
any formal solution `u` converges to an analytic function near `0 ∈ ℂ^{N+1}` when
`slopeTerms eq = ∅`, and is `(minSlope eq hS)⁻¹`-Gevrey when `hS : (slopeTerms eq).Nonempty`. -/
theorem formalSolution_convergent_or_gevrey_of_analytic {N : ℕ} [NeZero N]
    {eq : NonlinearMomentPDE N} (hAss1 : SatisfiesAss1 eq)
    {φ : Fin eq.κ → HolomorphicPolydisc eq.ρ} {ρ₀' : ℝ} (hρ₀' : 0 < ρ₀')
    (f_an : HolomorphicPolydisc (Fin.cons ρ₀' eq.ρ))
    {u : PowerSeries (HolomorphicPolydisc eq.ρ)}
    (hsol : IsFormalSolution eq φ (ofAnalyticSpacetime hρ₀' eq.hρ f_an) u) :
    (slopeTerms eq = ∅ →
      ∃ (ρ₀'' : ℝ) (hρ₀'' : 0 < ρ₀'') (r : ℝ), 0 < r ∧
        ∃ (hr : r < minRadius eq.ρ)
          (U : HolomorphicPolydisc (Fin.cons ρ₀'' (fun _ ↦ r))),
          ∀ j : ℕ, timeTaylorCoeff hρ₀'' U j =
            HolomorphicOn.restrict (polydisc_mono (le_minRadius_iff.mp hr.le))
              (PowerSeries.coeff j u)) ∧
      (∀ hS : (slopeTerms eq).Nonempty, IsGevreyOrder (minSlope eq hS)⁻¹ u) := by
  have hf : IsGevreyOrder 0 (ofAnalyticSpacetime hρ₀' eq.hρ f_an) :=
    isGevreyOrder_zero_of_analytic hρ₀' eq.hρ f_an
  have hconv := formalSolution_convergent_or_gevrey_of_convergent hAss1 hsol hf
  exact ⟨fun hS ↦ exists_analytic_of_isGevreyOrder_zero (hconv.1 hS), hconv.2⟩

end Corollary58

end Papers.arxiv_2309_01702
