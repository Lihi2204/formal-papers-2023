module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Nenna, Paul Pegon, "Convergence rate
   of entropy-regularized multi-marginal optimal transport costs", arXiv:2307.03023v1,
   https://arxiv.org/abs/2307.03023, DOI: https://doi.org/10.4153/s0008414x24000257. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03023.ExampleEquivalences
public import Papers.arxiv_2307_03023.SemiConcaveUpperBound

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.InnerProductSpace.SquaredDistance

/-!
# Section 5 Examples, Matching Convergence Rates & Unit-Ball Witness

This module formalizes all Section 5 (`\label{sec:examples}`, Examples 5.1–5.4) convergence-rate
theorems from Nenna and Pegon (2024, `arXiv:2307.03023v1`), *Convergence rate of
entropy-regularized multi-marginal optimal transport costs*, together with a concrete non-vacuity
joint witness:

* **Two-marginal equal dimension (`example_two_marginals`, `example_two_marginals_matching`)**:
  for `c` $C^2$ on `∏_i X_i`, rate bounds
  `(r / 2) ε log(1 / ε) - C_lo ε ≤ MOT_ε - MOT_0 ≤ (d / 2) ε log(1 / ε) + C_hi ε`
  when `rank(D^2_{y_0 y_1} cChart) ≥ r`, matching when `r = d`.
* **Two-marginal unequal dimensions (`example_two_marginals_unequal`, `\label{ex_unequal}`)**:
  matching rate `(d_1 / 2) ε log(1 / ε)` when `d_1 ≤ d_0` and `rank(D^2_{y_0 y_1} cChart) ≥ d_1`.
* **Negative harmonic cost (`example_negativeHarmonicCost`,
  `example_negativeHarmonicCost_pairwise`)**: lower rate `d / 2` and upper rate
  `((m - 1) * d) / 2` for `c(x) = h(∑_i x_i)` with `D^2 h > 0` on `(ℝ^d)^m`, and for the
  equivalent pairwise negative quadratic cost `-∑_{i < j} ‖x_i - x_j‖^2`.
* **Concave sum-potential, Gangbo–Święch & barycenter rates (`example_negativeHarmonicCost_concave`,
  `example_gangboSwiechCost`, `example_weightedBarycenterCost`,
  `example_uniformUnweightedBarycenterCost`)**: matching rate `((m - 1) * d) / 2`.
* **Joint witness (`witness_matching_bound_m3_d2`)**: `m = 3`, `d = N = 2`, `X_i = ℝ^2`,
  `K_i = closedBall 0 1`, `μ_i = uniformUnitBallMeasure 2`, `c = gangboSwiechCost`, giving
  explicit rate `2 ε log(1 / ε)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2307_03023

/-! ### Two-Marginal Convergence Rates (Examples 5.1 & 5.2) -/

section TwoMarginals

private lemma example_two_marginals_general {N κ : ℕ} {d : Fin 2 → ℕ}
    {X : Fin 2 → Set (EuclideanSpace ℝ (Fin N))}
    (hX : ∀ i, IsC2Submanifold (d i) (X i))
    {K : Fin 2 → Set (EuclideanSpace ℝ (Fin N))}
    (hK : ∀ i, IsCompact (K i))
    (hKX : ∀ i, K i ⊆ X i)
    {μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin N))}
    [∀ i, IsProbabilityMeasure (μ i)]
    (hμK : ∀ i, μ i (K i)ᶜ = 0)
    (hμ_dens : ∀ i, MemLinftyHausdorff (d i) (X i) (μ i))
    {c : (Fin 2 → EuclideanSpace ℝ (Fin N)) → ℝ}
    (hc : IsC2OnProduct d X c)
    (hrank : ∀ x : Fin 2 → EuclideanSpace ℝ (Fin N), (∀ i, x i ∈ X i) →
      ∃ (W : Fin 2 → Set (EuclideanSpace ℝ (Fin N)))
        (R : Fin 2 → ℝ)
        (ψ : ∀ i : Fin 2, EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (d i)))
        (ψ_inv : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin N)),
        (∀ i, IsLocalC2Chart (X i) (x i) (W i) (R i) (ψ i) (ψ_inv i)) ∧
        κ ≤ Module.finrank ℝ (LinearMap.range
          (mixedHessianBlock (fun y ↦ c (fun i ↦ ψ_inv i (y i)))
            (fun i ↦ ψ i (x i)) 0 1))) :
    ∃ (ε₀ C_lo C_hi : ℝ), 0 < ε₀ ∧ 0 ≤ C_lo ∧ 0 ≤ C_hi ∧
      ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        (κ : ℝ) / 2 * ε * Real.log (1 / ε) - C_lo * ε ≤ motEps c ε μ - motZero c μ ∧
        motEps c ε μ - motZero c μ ≤
          ((d 0 : ℝ) + (d 1 : ℝ) - ((max (d 0) (d 1) : ℕ) : ℝ)) / 2 *
            ε * Real.log (1 / ε) + C_hi * ε := by
  have hPS : PositiveSignatureCondition N 2 d X c κ := by
    refine positiveSignatureCondition_two_marginals fun x hx ↦ ?_
    obtain ⟨W, R, ψ, ψ_inv, hchart, hrank_x⟩ := hrank x hx
    have hopen : IsOpen (Set.univ.pi fun i : Fin 2 ↦
        Metric.ball (0 : EuclideanSpace ℝ (Fin (d i))) (R i)) :=
      isOpen_set_pi finite_univ fun _ _ ↦ Metric.isOpen_ball
    have hy₀ : (fun i ↦ ψ i (x i)) ∈ Set.univ.pi fun i : Fin 2 ↦
        Metric.ball (0 : EuclideanSpace ℝ (Fin (d i))) (R i) :=
      fun i _ ↦ (hchart i).2.2.2.2.2.1 ⟨(hchart i).2.1, hx i⟩
    have hc_at : ContDiffAt ℝ 2 (fun y ↦ c (fun i ↦ ψ_inv i (y i))) (fun i ↦ ψ i (x i)) :=
      (hc.contDiffOn_chart hx hchart).contDiffAt (hopen.mem_nhds hy₀)
    exact ⟨W, R, ψ, ψ_inv, hchart, hc_at, hrank_x⟩
  obtain ⟨C_lo, hC_lo_nn, hlo⟩ :=
    prop_lower_bound hK hKX hμK hμ_dens hc hPS
  obtain ⟨ε₀, C_hi, hε₀, hC_hi_nn, hhi⟩ :=
    upper_bound_refined (by decide : 2 ≤ 2) hX hK hKX hμK hμ_dens hc
  have hsup : (Finset.univ : Finset (Fin 2)).sup d = max (d 0) (d 1) := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (max_le ?_ ?_)
    · fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact Finset.le_sup (f := d) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := d) (Finset.mem_univ 1)
  have hdim_eq : (1 / 2 : ℝ) * ((∑ i : Fin 2, (d i : ℝ)) - ((Finset.univ.sup d : ℕ) : ℝ)) =
      ((d 0 : ℝ) + (d 1 : ℝ) - ((max (d 0) (d 1) : ℕ) : ℝ)) / 2 := by
    rw [Fin.sum_univ_two, hsup]
    ring
  refine ⟨ε₀, C_lo, C_hi, hε₀, hC_lo_nn, hC_hi_nn, fun ε hε ↦ ⟨?_, ?_⟩⟩
  · have h1 := hlo ε hε.1
    linarith
  · have h2 := hhi ε hε
    rw [hdim_eq] at h2
    linarith

/-- Two-marginal entropic convergence rate bound on $d$-dimensional $C^2$ submanifolds when
`c` is $C^2$ on `X_0 × X_1` (`IsC2OnProduct`) and `D^2_{y_0 y_1} cChart` has local rank `≥ r`:
`(r / 2) ε log(1 / ε) - C_lo ε ≤ motEps - motZero ≤ (d / 2) ε log(1 / ε) + C_hi ε`. -/
theorem example_two_marginals {N d r : ℕ}
    {X : Fin 2 → Set (EuclideanSpace ℝ (Fin N))}
    (hX : ∀ i, IsC2Submanifold d (X i))
    {K : Fin 2 → Set (EuclideanSpace ℝ (Fin N))}
    (hK : ∀ i, IsCompact (K i))
    (hKX : ∀ i, K i ⊆ X i)
    {μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin N))}
    [∀ i, IsProbabilityMeasure (μ i)]
    (hμK : ∀ i, μ i (K i)ᶜ = 0)
    (hμ_dens : ∀ i, MemLinftyHausdorff d (X i) (μ i))
    {c : (Fin 2 → EuclideanSpace ℝ (Fin N)) → ℝ}
    (hc : IsC2OnProduct (fun _ ↦ d) X c)
    (hrank : ∀ x : Fin 2 → EuclideanSpace ℝ (Fin N), (∀ i, x i ∈ X i) →
      ∃ (W : Fin 2 → Set (EuclideanSpace ℝ (Fin N)))
        (R : Fin 2 → ℝ)
        (ψ : Fin 2 → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
        (ψ_inv : Fin 2 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)),
        (∀ i, IsLocalC2Chart (X i) (x i) (W i) (R i) (ψ i) (ψ_inv i)) ∧
        r ≤ Module.finrank ℝ (LinearMap.range
          (mixedHessianBlock (fun y ↦ c (fun i ↦ ψ_inv i (y i)))
            (fun i ↦ ψ i (x i)) 0 1))) :
    ∃ (ε₀ C_lo C_hi : ℝ), 0 < ε₀ ∧ 0 ≤ C_lo ∧ 0 ≤ C_hi ∧
      ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        (r : ℝ) / 2 * ε * Real.log (1 / ε) - C_lo * ε ≤ motEps c ε μ - motZero c μ ∧
        motEps c ε μ - motZero c μ ≤ (d : ℝ) / 2 * ε * Real.log (1 / ε) + C_hi * ε := by
  obtain ⟨ε₀, C_lo, C_hi, hε₀, hC_lo_nn, hC_hi_nn, hbound⟩ :=
    example_two_marginals_general (d := fun _ ↦ d) (κ := r)
      hX hK hKX hμK hμ_dens hc hrank
  have hdim : ((d : ℝ) + (d : ℝ) - ((max d d : ℕ) : ℝ)) / 2 = (d : ℝ) / 2 := by
    rw [max_self]
    ring
  refine ⟨ε₀, C_lo, C_hi, hε₀, hC_lo_nn, hC_hi_nn, fun ε hε ↦ ?_⟩
  simpa only [hdim] using hbound ε hε

/-- Matching two-marginal convergence rate `(d / 2) ε log(1 / ε)` when `c` is $C^2$ on
`X_0 × X_1` and `D^2_{y_0 y_1} cChart` has full rank `d`. -/
theorem example_two_marginals_matching {N d : ℕ}
    {X : Fin 2 → Set (EuclideanSpace ℝ (Fin N))}
    (hX : ∀ i, IsC2Submanifold d (X i))
    {K : Fin 2 → Set (EuclideanSpace ℝ (Fin N))}
    (hK : ∀ i, IsCompact (K i))
    (hKX : ∀ i, K i ⊆ X i)
    {μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin N))}
    [∀ i, IsProbabilityMeasure (μ i)]
    (hμK : ∀ i, μ i (K i)ᶜ = 0)
    (hμ_dens : ∀ i, MemLinftyHausdorff d (X i) (μ i))
    {c : (Fin 2 → EuclideanSpace ℝ (Fin N)) → ℝ}
    (hc : IsC2OnProduct (fun _ ↦ d) X c)
    (hrank : ∀ x : Fin 2 → EuclideanSpace ℝ (Fin N), (∀ i, x i ∈ X i) →
      ∃ (W : Fin 2 → Set (EuclideanSpace ℝ (Fin N)))
        (R : Fin 2 → ℝ)
        (ψ : Fin 2 → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
        (ψ_inv : Fin 2 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)),
        (∀ i, IsLocalC2Chart (X i) (x i) (W i) (R i) (ψ i) (ψ_inv i)) ∧
        d ≤ Module.finrank ℝ (LinearMap.range
          (mixedHessianBlock (fun y ↦ c (fun i ↦ ψ_inv i (y i)))
            (fun i ↦ ψ i (x i)) 0 1))) :
    ∃ (ε₀ C_lo C_hi : ℝ), 0 < ε₀ ∧ 0 ≤ C_lo ∧ 0 ≤ C_hi ∧
      ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        (d : ℝ) / 2 * ε * Real.log (1 / ε) - C_lo * ε ≤ motEps c ε μ - motZero c μ ∧
        motEps c ε μ - motZero c μ ≤ (d : ℝ) / 2 * ε * Real.log (1 / ε) + C_hi * ε :=
  example_two_marginals hX hK hKX hμK hμ_dens hc hrank

/-- Matching two-marginal convergence rate for unequal submanifold dimensions `d 1 ≤ d 0` when
`c` is $C^2$ on `X_0 × X_1` and `D^2_{y_0 y_1} cChart` has full rank `≥ d 1`, yielding the optimal
rate `(d 1 / 2) ε log(1 / ε)` governed by the lower-dimensional marginal. -/
theorem example_two_marginals_unequal {N : ℕ} {d : Fin 2 → ℕ} (hd : d 1 ≤ d 0)
    {X : Fin 2 → Set (EuclideanSpace ℝ (Fin N))}
    (hX : ∀ i, IsC2Submanifold (d i) (X i))
    {K : Fin 2 → Set (EuclideanSpace ℝ (Fin N))}
    (hK : ∀ i, IsCompact (K i))
    (hKX : ∀ i, K i ⊆ X i)
    {μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin N))}
    [∀ i, IsProbabilityMeasure (μ i)]
    (hμK : ∀ i, μ i (K i)ᶜ = 0)
    (hμ_dens : ∀ i, MemLinftyHausdorff (d i) (X i) (μ i))
    {c : (Fin 2 → EuclideanSpace ℝ (Fin N)) → ℝ}
    (hc : IsC2OnProduct d X c)
    (hrank : ∀ x : Fin 2 → EuclideanSpace ℝ (Fin N), (∀ i, x i ∈ X i) →
      ∃ (W : Fin 2 → Set (EuclideanSpace ℝ (Fin N)))
        (R : Fin 2 → ℝ)
        (ψ : ∀ i : Fin 2, EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (d i)))
        (ψ_inv : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin N)),
        (∀ i, IsLocalC2Chart (X i) (x i) (W i) (R i) (ψ i) (ψ_inv i)) ∧
        d 1 ≤ Module.finrank ℝ (LinearMap.range
          (mixedHessianBlock (fun y ↦ c (fun i ↦ ψ_inv i (y i)))
            (fun i ↦ ψ i (x i)) 0 1))) :
    ∃ (ε₀ C_lo C_hi : ℝ), 0 < ε₀ ∧ 0 ≤ C_lo ∧ 0 ≤ C_hi ∧
      ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        (d 1 : ℝ) / 2 * ε * Real.log (1 / ε) - C_lo * ε ≤ motEps c ε μ - motZero c μ ∧
        motEps c ε μ - motZero c μ ≤ (d 1 : ℝ) / 2 * ε * Real.log (1 / ε) + C_hi * ε := by
  obtain ⟨ε₀, C_lo, C_hi, hε₀, hC_lo_nn, hC_hi_nn, hbound⟩ :=
    example_two_marginals_general (κ := d 1) hX hK hKX hμK hμ_dens hc hrank
  have hdim : ((d 0 : ℝ) + (d 1 : ℝ) - ((max (d 0) (d 1) : ℕ) : ℝ)) / 2 = (d 1 : ℝ) / 2 := by
    rw [max_eq_left hd]
    ring
  refine ⟨ε₀, C_lo, C_hi, hε₀, hC_lo_nn, hC_hi_nn, fun ε hε ↦ ?_⟩
  simpa only [hdim] using hbound ε hε

end TwoMarginals

/-! ### Multi-Marginal Euclidean Rate Bounds (Examples 5.3 & 5.4) & Joint Witness -/

section MultiMarginalExamples

private lemma rate_bounds_univ {m d κ : ℕ} (hm : 2 ≤ m)
    {K : Fin m → Set (EuclideanSpace ℝ (Fin d))} (hK : ∀ i, IsCompact (K i))
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμK : ∀ i, μ i (K i)ᶜ = 0)
    (hμ_dens : ∀ i, MemLinftyHausdorff d Set.univ (μ i))
    {c : (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hc : IsC2OnProduct (fun _ ↦ d) (fun _ ↦ Set.univ) c)
    (hPS : PositiveSignatureCondition d m (fun _ ↦ d) (fun _ ↦ Set.univ) c κ) :
    ∃ (ε₀ C_lo C_hi : ℝ), 0 < ε₀ ∧ 0 ≤ C_lo ∧ 0 ≤ C_hi ∧
      ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        (κ : ℝ) / 2 * ε * Real.log (1 / ε) - C_lo * ε ≤ motEps c ε μ - motZero c μ ∧
        motEps c ε μ - motZero c μ ≤
          (((m - 1) * d : ℕ) : ℝ) / 2 * ε * Real.log (1 / ε) + C_hi * ε := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨C_lo, hC_lo_nn, hlo⟩ := prop_lower_bound hK (fun _ ↦ Set.subset_univ _)
    hμK hμ_dens hc hPS
  obtain ⟨ε₀, C_hi, hε₀, hC_hi_nn, hhi⟩ := upper_bound_refined hm
    (fun _ ↦ isC2Submanifold_univ d) hK (fun _ ↦ Set.subset_univ _) hμK hμ_dens hc
  have hsup : (Finset.univ : Finset (Fin m)).sup (fun _ ↦ d) = d :=
    le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl)
      (Finset.le_sup (f := fun _ : Fin m ↦ d) (Finset.mem_univ ⟨0, by omega⟩))
  have hdim_eq :
      (1 / 2 : ℝ) * ((∑ _i : Fin m, (d : ℝ)) -
        (((Finset.univ : Finset (Fin m)).sup (fun _ ↦ d) : ℕ) : ℝ)) =
        (((m - 1) * d : ℕ) : ℝ) / 2 := by
    rw [hsup, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    ring
  refine ⟨ε₀, C_lo, C_hi, hε₀, hC_lo_nn, hC_hi_nn, fun ε hε ↦ ⟨?_, ?_⟩⟩
  · have h1 := hlo ε hε.1
    linarith
  · have h2 := hhi ε hε
    rw [hdim_eq] at h2
    linarith

/-- Entropic convergence rate bounds for the negative harmonic / sum-potential cost
`negativeHarmonicCost h x = h(∑_i x_i)` on `(ℝ^d)^m` (`2 ≤ m`) with `h ∈ C^2` and strictly
positive Hessian `D^2 h > 0`: lower rate `d / 2` and upper rate `((m - 1) * d) / 2`. -/
theorem example_negativeHarmonicCost {m d : ℕ} (hm : 2 ≤ m)
    {K : Fin m → Set (EuclideanSpace ℝ (Fin d))} (hK : ∀ i, IsCompact (K i))
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμK : ∀ i, μ i (K i)ᶜ = 0)
    (hμ_dens : ∀ i, MemLinftyHausdorff d Set.univ (μ i))
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h)
    (hh_pos : ∀ z u : EuclideanSpace ℝ (Fin d), u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ h) z u u) :
    ∃ (ε₀ C_lo C_hi : ℝ), 0 < ε₀ ∧ 0 ≤ C_lo ∧ 0 ≤ C_hi ∧
      ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        (d : ℝ) / 2 * ε * Real.log (1 / ε) - C_lo * ε ≤
          motEps (negativeHarmonicCost h) ε μ - motZero (negativeHarmonicCost h) μ ∧
        motEps (negativeHarmonicCost h) ε μ - motZero (negativeHarmonicCost h) μ ≤
          (((m - 1) * d : ℕ) : ℝ) / 2 * ε * Real.log (1 / ε) + C_hi * ε := by
  have hc_c2 : ContDiff ℝ 2 (negativeHarmonicCost (m := m) (d := d) h) := by
    rw [negativeHarmonicCost_def]
    exact hh.comp (ContDiff.sum fun i _ ↦
      contDiff_apply ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) i)
  have hPS := (signature_negativeHarmonicCost hm hh hh_pos 0).2.2.2
  exact rate_bounds_univ hm hK hμK hμ_dens (IsC2OnProduct.of_contDiff hc_c2) hPS

/-- Entropic convergence rate bounds for the pairwise negative harmonic quadratic cost
`c(x) = -∑_{i < j} ‖x_i - x_j‖^2` on `(ℝ^d)^m` (`2 ≤ m`), proved via its marginal-shift
equivalence with `negativeHarmonicCost (fun z ↦ ‖z‖^2)`. -/
theorem example_negativeHarmonicCost_pairwise {m d : ℕ} (hm : 2 ≤ m)
    {K : Fin m → Set (EuclideanSpace ℝ (Fin d))} (hK : ∀ i, IsCompact (K i))
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμK : ∀ i, μ i (K i)ᶜ = 0)
    (hμ_dens : ∀ i, MemLinftyHausdorff d Set.univ (μ i)) :
    let c_pair : (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun x ↦ -∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), ‖x i - x j‖ ^ 2
    ∃ (ε₀ C_lo C_hi : ℝ), 0 < ε₀ ∧ 0 ≤ C_lo ∧ 0 ≤ C_hi ∧
      ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        (d : ℝ) / 2 * ε * Real.log (1 / ε) - C_lo * ε ≤ motEps c_pair ε μ - motZero c_pair μ ∧
        motEps c_pair ε μ - motZero c_pair μ ≤
          (((m - 1) * d : ℕ) : ℝ) / 2 * ε * Real.log (1 / ε) + C_hi * ε := by
  have : NeZero m := ⟨by omega⟩
  have h2nd : ∀ i, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (μ i) := fun i ↦ by
    obtain ⟨B, hB⟩ := (hK i).exists_bound_of_continuousOn
      ((continuous_norm.pow 2).continuousOn)
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.2 (hμK i))]
    exact Integrable.of_bound (continuous_norm.pow 2).aestronglyMeasurable (max B 0)
      ((ae_restrict_mem (hK i).isClosed.measurableSet).mono fun y hy ↦
        (hB y hy).trans (le_max_left _ _))
  have hh : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) := contDiff_norm_sq ℝ
  have hh_pos : ∀ z u : EuclideanSpace ℝ (Fin d), u ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (fun z ↦ ‖z‖ ^ 2)) z u u := fun z u hu ↦ by
    rw [TauCeti.fderiv_fderiv_norm_sq_apply, real_inner_self_eq_norm_sq]
    exact mul_pos zero_lt_two (sq_pos_of_pos (norm_pos_iff.mpr hu))
  obtain ⟨ε₀, C_lo, C_hi, hε₀, hC_lo_nn, hC_hi_nn, hbound⟩ :=
    example_negativeHarmonicCost hm hK hμK hμ_dens hh hh_pos
  refine ⟨ε₀, C_lo, C_hi, hε₀, hC_lo_nn, hC_hi_nn, fun ε hε ↦ ?_⟩
  have hgap :
      motEps (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦
          -∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), ‖x i - x j‖ ^ 2) ε μ -
        motZero (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦
          -∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), ‖x i - x j‖ ^ 2) μ =
      motEps (negativeHarmonicCost fun z ↦ ‖z‖ ^ 2) ε μ -
        motZero (negativeHarmonicCost fun z ↦ ‖z‖ ^ 2) μ := by
    rw [negativeHarmonicCost_sq_motEps_eq_neg_pairwise h2nd hε.1.le,
      negativeHarmonicCost_sq_motZero_eq_neg_pairwise h2nd]
    ring
  simpa only [hgap] using hbound ε hε

/-- Matching entropic convergence rate `(((m - 1) * d : ℕ) : ℝ) / 2 * ε * log(1 / ε)` for
the strictly concave sum-potential cost `negativeHarmonicCost h x = h(∑_i x_i)` on `(ℝ^d)^m`
(`2 ≤ m`) with `h ∈ C^2` and `D^2 h < 0` (Example 5.4). -/
theorem example_negativeHarmonicCost_concave {m d : ℕ} (hm : 2 ≤ m)
    {K : Fin m → Set (EuclideanSpace ℝ (Fin d))} (hK : ∀ i, IsCompact (K i))
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμK : ∀ i, μ i (K i)ᶜ = 0)
    (hμ_dens : ∀ i, MemLinftyHausdorff d Set.univ (μ i))
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h)
    (hh_neg : ∀ z u : EuclideanSpace ℝ (Fin d), u ≠ 0 → fderiv ℝ (fderiv ℝ h) z u u < 0) :
    ∃ (ε₀ C_lo C_hi : ℝ), 0 < ε₀ ∧ 0 ≤ C_lo ∧ 0 ≤ C_hi ∧
      ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        (((m - 1) * d : ℕ) : ℝ) / 2 * ε * Real.log (1 / ε) - C_lo * ε ≤
          motEps (negativeHarmonicCost h) ε μ - motZero (negativeHarmonicCost h) μ ∧
        motEps (negativeHarmonicCost h) ε μ - motZero (negativeHarmonicCost h) μ ≤
          (((m - 1) * d : ℕ) : ℝ) / 2 * ε * Real.log (1 / ε) + C_hi * ε := by
  have hc_c2 : ContDiff ℝ 2 (negativeHarmonicCost (m := m) (d := d) h) := by
    rw [negativeHarmonicCost_def]
    exact hh.comp (ContDiff.sum fun i _ ↦
      contDiff_apply ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) i)
  have hPS := (signature_negativeHarmonicCost_concave hm hh hh_neg 0).2.2.2
  exact rate_bounds_univ hm hK hμK hμ_dens (IsC2OnProduct.of_contDiff hc_c2) hPS

/-- Matching entropic convergence rate `(((m - 1) * d : ℕ) : ℝ) / 2 * ε * log(1 / ε)` for the
Gangbo–Święch multi-marginal quadratic cost `gangboSwiechCost` on `(ℝ^d)^m` (`2 ≤ m`). -/
theorem example_gangboSwiechCost {m d : ℕ} (hm : 2 ≤ m)
    {K : Fin m → Set (EuclideanSpace ℝ (Fin d))} (hK : ∀ i, IsCompact (K i))
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμK : ∀ i, μ i (K i)ᶜ = 0)
    (hμ_dens : ∀ i, MemLinftyHausdorff d Set.univ (μ i)) :
    ∃ (ε₀ C_lo C_hi : ℝ), 0 < ε₀ ∧ 0 ≤ C_lo ∧ 0 ≤ C_hi ∧
      ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        (((m - 1) * d : ℕ) : ℝ) / 2 * ε * Real.log (1 / ε) - C_lo * ε ≤
          motEps (gangboSwiechCost (m := m) (d := d)) ε μ -
            motZero (gangboSwiechCost (m := m) (d := d)) μ ∧
        motEps (gangboSwiechCost (m := m) (d := d)) ε μ -
            motZero (gangboSwiechCost (m := m) (d := d)) μ ≤
          (((m - 1) * d : ℕ) : ℝ) / 2 * ε * Real.log (1 / ε) + C_hi * ε :=
  rate_bounds_univ hm hK hμK hμ_dens (IsC2OnProduct.of_contDiff contDiff_gangboSwiechCost)
    (signature_gangboSwiechCost hm 0).2.2.2

/-- Matching entropic convergence rate `(((m - 1) * d : ℕ) : ℝ) / 2 * ε * log(1 / ε)` for the
weighted Euclidean Wasserstein barycenter cost `weightedBarycenterCost lam` on `(ℝ^d)^m`
(`2 ≤ m`, positive weights `0 < lam i` summing to `1`). -/
theorem example_weightedBarycenterCost {m d : ℕ} (hm : 2 ≤ m)
    {lam : Fin m → ℝ} (hlam_pos : ∀ i : Fin m, 0 < lam i) (hlam_sum : ∑ i : Fin m, lam i = 1)
    {K : Fin m → Set (EuclideanSpace ℝ (Fin d))} (hK : ∀ i, IsCompact (K i))
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμK : ∀ i, μ i (K i)ᶜ = 0)
    (hμ_dens : ∀ i, MemLinftyHausdorff d Set.univ (μ i)) :
    ∃ (ε₀ C_lo C_hi : ℝ), 0 < ε₀ ∧ 0 ≤ C_lo ∧ 0 ≤ C_hi ∧
      ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        (((m - 1) * d : ℕ) : ℝ) / 2 * ε * Real.log (1 / ε) - C_lo * ε ≤
          motEps (weightedBarycenterCost lam) ε μ - motZero (weightedBarycenterCost lam) μ ∧
        motEps (weightedBarycenterCost lam) ε μ - motZero (weightedBarycenterCost lam) μ ≤
          (((m - 1) * d : ℕ) : ℝ) / 2 * ε * Real.log (1 / ε) + C_hi * ε :=
  rate_bounds_univ hm hK hμK hμ_dens
    (IsC2OnProduct.of_contDiff (contDiff_weightedBarycenterCost lam))
    (signature_weightedBarycenterCost hm hlam_pos hlam_sum 0).2.2.2

/-- Matching entropic convergence rate `(((m - 1) * d : ℕ) : ℝ) / 2 * ε * log(1 / ε)` for the
uniform unweighted Euclidean barycenter cost `unweightedBarycenterCost lam` when
`∀ i, lam i = 1 / m` (`2 ≤ m`, Example 5.4). -/
theorem example_uniformUnweightedBarycenterCost {m d : ℕ} (hm : 2 ≤ m)
    {lam : Fin m → ℝ} (hlam : ∀ i : Fin m, lam i = 1 / (m : ℝ))
    {K : Fin m → Set (EuclideanSpace ℝ (Fin d))} (hK : ∀ i, IsCompact (K i))
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμK : ∀ i, μ i (K i)ᶜ = 0)
    (hμ_dens : ∀ i, MemLinftyHausdorff d Set.univ (μ i)) :
    ∃ (ε₀ C_lo C_hi : ℝ), 0 < ε₀ ∧ 0 ≤ C_lo ∧ 0 ≤ C_hi ∧
      ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        (((m - 1) * d : ℕ) : ℝ) / 2 * ε * Real.log (1 / ε) - C_lo * ε ≤
          motEps (unweightedBarycenterCost lam) ε μ -
            motZero (unweightedBarycenterCost lam) μ ∧
        motEps (unweightedBarycenterCost lam) ε μ -
            motZero (unweightedBarycenterCost lam) μ ≤
          (((m - 1) * d : ℕ) : ℝ) / 2 * ε * Real.log (1 / ε) + C_hi * ε := by
  have hPS_u : PositiveSignatureCondition d m (fun _ ↦ d) (fun _ ↦ Set.univ)
      (unweightedBarycenterCost lam) ((m - 1) * d) := by
    refine positiveSignatureCondition_of_univ_uniformMixedForm hm
      (contDiff_unweightedBarycenterCost lam) fun x ↦ ?_
    have hfun : unweightedBarycenterCost (d := d) lam =
        fun z ↦ (1 / (m : ℝ)) * gangboSwiechCost z :=
      funext (unweightedBarycenterCost_uniform_eq hlam)
    have hd1 : fderiv ℝ (fun z : Fin m → EuclideanSpace ℝ (Fin d) ↦
          (1 / (m : ℝ)) * gangboSwiechCost z) =
        fun z ↦ (1 / (m : ℝ)) • fderiv ℝ (gangboSwiechCost (m := m) (d := d)) z := by
      ext z u
      exact congrArg (fun L : (Fin m → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ ↦ L u)
        (fderiv_fun_const_smul
          (((contDiff_gangboSwiechCost (n := 2)).differentiable (by norm_num)) z)
          (1 / (m : ℝ)))
    have hd2 : fderiv ℝ (fderiv ℝ (fun z : Fin m → EuclideanSpace ℝ (Fin d) ↦
          (1 / (m : ℝ)) * gangboSwiechCost z)) x =
        (1 / (m : ℝ)) • fderiv ℝ (fderiv ℝ (gangboSwiechCost (m := m) (d := d))) x := by
      rw [hd1]
      exact fderiv_fun_const_smul
        ((((contDiff_gangboSwiechCost (n := 2)).fderiv_right (m := 1) le_rfl).differentiable
          (by norm_num)) x)
        (1 / (m : ℝ))
    have hform : uniformMixedForm (unweightedBarycenterCost lam) x =
        (1 / (m : ℝ)) • uniformMixedForm (gangboSwiechCost (m := m) (d := d)) x := by
      ext v w
      rw [uniformMixedForm_apply hm, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
        uniformMixedForm_apply hm, mul_left_comm (1 / (m : ℝ))]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mixedHessianBlock_apply, mixedHessianBlock_apply, hfun, hd2]
      simp only [smul_apply, smul_eq_mul]
    rw [hform, formSigPos_def]
    have hq :
        ((1 / (m : ℝ)) • uniformMixedForm (gangboSwiechCost (m := m) (d := d)) x).toQuadraticMap =
        (1 / (m : ℝ)) • (uniformMixedForm (gangboSwiechCost (m := m) (d := d)) x).toQuadraticMap :=
      by ext v; rfl
    rw [hq, QuadraticForm.sigPos_smul_of_pos _ (by positivity : (0 : ℝ) < 1 / (m : ℝ)),
      ← formSigPos_def]
    exact (signature_gangboSwiechCost hm (d := d) x).1.ge
  exact rate_bounds_univ hm hK hμK hμ_dens
    (IsC2OnProduct.of_contDiff (contDiff_unweightedBarycenterCost lam)) hPS_u

/-- Non-vacuity joint witness (`m = 3`, `d = 2`, `N = 2`, `X _ = Set.univ`,
`K _ = Metric.closedBall 0 1`, `μ _ = uniformUnitBallMeasure 2`, `c = gangboSwiechCost`):
simultaneously satisfies all hypotheses of `prop_lower_bound` and `upper_bound_refined`,
yielding explicit matching rate `2 ε log(1 / ε)`. -/
theorem witness_matching_bound_m3_d2 :
    let μ : Fin 3 → Measure (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ uniformUnitBallMeasure 2
    let c : (Fin 3 → EuclideanSpace ℝ (Fin 2)) → ℝ := gangboSwiechCost (m := 3) (d := 2)
    ∃ (ε₀ C_lo C_hi : ℝ), 0 < ε₀ ∧ 0 ≤ C_lo ∧ 0 ≤ C_hi ∧
      ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        2 * ε * Real.log (1 / ε) - C_lo * ε ≤ motEps c ε μ - motZero c μ ∧
        motEps c ε μ - motZero c μ ≤ 2 * ε * Real.log (1 / ε) + C_hi * ε := by
  dsimp only
  have hbound := example_gangboSwiechCost (m := 3) (d := 2) (by decide)
    (K := fun _ ↦ Metric.closedBall 0 1) (fun _ ↦ isCompact_closedBall 0 1)
    (μ := fun _ ↦ uniformUnitBallMeasure 2)
    (fun _ ↦ uniformUnitBallMeasure_compl_closedBall_eq_zero 2)
    (fun _ ↦ memLinftyHausdorff_uniformUnitBallMeasure 2)
  have hrate : (((3 - 1) * 2 : ℕ) : ℝ) / 2 = 2 := by norm_num
  simpa only [hrate] using hbound

end MultiMarginalExamples

end Papers.arxiv_2307_03023
