module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00350.GeometricConnectivity.ComponentMoments
public import Papers.arxiv_2310_00350.GeometricConnectivity.SecondMoment
public import Papers.arxiv_2310_00350.GeometricConnectivity.TorusPenrose
public import Papers.arxiv_2310_00350.GeometricConnectivity.LargeDiameter
public import Papers.arxiv_2310_00350.GeometricConnectivity.DimOneDisproof
public import PaperLib.Probability.StochasticGeometry.ClusterConnectivityConjecture

/-!
# Geometric Connectivity Thresholds on the Flat Torus $\mathbb{T}^d$ (Section 6.1)

This module re-exports all Section 6.1 and Appendix A geometric random-graph connectivity results
for the homogeneous Poisson random geometric graph $G(n, r)$ and its $k$-cluster filtration
$G^{(k)}(n, r)$ on the flat torus $\mathbb{T}^d$ from Bobrowski–Skraba (`arXiv:2310.00350v1`):

- `GeometricConnectivity.ComponentMoments`: first-moment bounds on $N_k$ and shared asymptotic
  lemmas.
- `GeometricConnectivity.SecondMoment`: second factorial moment bounds, **Proposition 6.3**
  (`prop:N_k`, both branches, all $d \ge 1, k \ge 1$), **Conjecture 6.4** 0-branch (all
  $d \ge 1, k \ge 1$), and **Theorem 6.1** (`thm:rg_conn`) $G(n, r)$ 0-branch (all $d \ge 1$,
  arbitrary $w(n) \to \infty$).
- `GeometricConnectivity.TorusPenrose`: bivariate Slivnyak–Mecke small-diameter component bound
  ($d \ge 2$).
- `GeometricConnectivity.LargeDiameter`: cyclic grid-box exclusion, deterministic $d \ge 2$
  slice-net confinement, radius monotonicity, and **Theorem 6.1** (`thm:rg_conn`) $G(n, r)$
  1-branch (all $d \ge 2$, arbitrary $w(n) \to \infty$).
- `GeometricConnectivity.DimOneDisproof`: disproof of the literal $d = 1$ cases of Theorem 6.1
  ($G(n, r)$) and Conjecture 6.4 for every $k \ge 1$.

In addition, this module assembles combined phase-transition dichotomies and proves the $k = 1$
exact dimension characterization `TorusGeometricKClusterConjecture d 1 ↔ 2 ≤ d` for `1 ≤ d`.

## Main declarations

- `Papers.arxiv_2310_00350.tendsto_torus_connected_dichotomy`: combined **Theorem 6.1**
  (`thm:rg_conn`) 1- and 0-branches for $G(n, r)$ on $\mathbb{T}^d$ ($d \ge 2$, arbitrary
  $w(n) \to \infty$).
- `Papers.arxiv_2310_00350.tendsto_torusNumComponents_dichotomy`: combined **Proposition 6.3**
  (`prop:N_k`) 1- and 0-branches for $N_k$ on $\mathbb{T}^d$ ($d \ge 1, k \ge 1$).
- `Papers.arxiv_2310_00350.torusGeometricKClusterConjecture_one_of_two_le_dim`,
  `Papers.arxiv_2310_00350.torusGeometricKClusterConjecture_one_iff_two_le_dim`: exact proof of
  `ProbabilityTheory.TorusGeometricKClusterConjecture d 1` for all `2 ≤ d` and equivalence with
  `2 ≤ d` for all `1 ≤ d`.
- `Papers.arxiv_2310_00350.tendsto_torusKClusterGraph_connected_zero`,
  `Papers.arxiv_2310_00350.tendsto_torusKClusterGraph_connected_one_of_conjecture`:
  correspondence of Conjecture 6.4 (`0`-branch unconditionally, `1`-branch under
  `TorusGeometricKClusterConjecture d k`) with the filtration graph `torusKClusterGraph`.

## Source correspondence

- `main.tex` Section 6.1 (`thm:rg_conn`, lines 479–485; `prop:N_k`, lines 508–515; Conjecture 6.4,
  lines 520–526) and Appendix A (lines 649–660).

## Formalization Notes

- `main.tex:479–485` (`thm:rg_conn`) and `main.tex:520–526` (Conjecture 6.4) omit the dimension
  hypothesis $d \ge 2$ for $G(n, r)$; `DimOneDisproof` disproves $d = 1$ for every $k \ge 1$, while
  `LargeDiameter` proves Theorem 6.1 for all $d \ge 2$.
-/

public section

namespace Papers.arxiv_2310_00350

open Dynamics Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

section CombinedResults

/-- **Theorem 6.1 (`thm:rg_conn`), $G(n, r)$ dichotomy** (`main.tex:479–485`): for every dimension
`2 ≤ d` and every diverging sequence $w(n) \to \infty$, the Poisson random geometric graph
$G(n, r_n)$ on $\mathbb{T}^d$ is asymptotically almost surely connected when
$n \omega_d r_n^d = \log n + w(n)$ and asymptotically almost surely disconnected when
$n \omega_d r_n^d = \log n - w(n)$. -/
theorem tendsto_torus_connected_dichotomy {d : ℕ} (hd : 2 ≤ d)
    {w : ℕ → ℝ} (hw_top : Tendsto w atTop atTop) :
    (∀ ⦃r : ℕ → ℝ≥0⦄,
      (∀ᶠ n : ℕ in atTop,
        (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d = Real.log (n : ℝ) + w n) →
      Tendsto (fun n : ℕ ↦
        (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
          {ω | (gilbertConfigGraph (r n : ℝ) ω).Connected})
        atTop (𝓝 1)) ∧
    (∀ ⦃r : ℕ → ℝ≥0⦄,
      (∀ᶠ n : ℕ in atTop,
        (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d = Real.log (n : ℝ) - w n) →
      Tendsto (fun n : ℕ ↦
        (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
          {ω | (gilbertConfigGraph (r n : ℝ) ω).Connected})
        atTop (𝓝 0)) :=
  ⟨fun {_} hr ↦ tendsto_torus_connected_one hd hw_top hr,
    fun {_} hr ↦ tendsto_torus_connected_zero (by omega) hw_top hr⟩

/-- **Proposition 6.3 (`prop:N_k`), full dichotomy** (`main.tex:508–515`, App. A `649–660`):
for all `1 ≤ d`, `1 ≤ k`, $w(n) \to \infty$ with $w(n) = o(\log \log n)$, $\mathbb{P}(N_k = 0)$
converges to `1` above the threshold $\log n - (d - 1)(k - 1) \log \log n + w(n)$ and to `0` below
the threshold $\log n - (d - 1)(k - 1) \log \log n - w(n)$. -/
theorem tendsto_torusNumComponents_dichotomy {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {w : ℕ → ℝ} (hw_top : Tendsto w atTop atTop)
    (hw_o : Tendsto (fun n : ℕ ↦ w n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0)) :
    (∀ ⦃r : ℕ → ℝ≥0⦄,
      (∀ᶠ n : ℕ in atTop,
        (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d =
          Real.log (n : ℝ) - ((d : ℝ) - 1) * ((k : ℝ) - 1) *
            Real.log (Real.log (n : ℝ)) + w n) →
      Tendsto (fun n : ℕ ↦
        (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
          {ω | torusNumComponents (r n : ℝ) k ω = 0})
        atTop (𝓝 1)) ∧
    (∀ ⦃r : ℕ → ℝ≥0⦄,
      (∀ᶠ n : ℕ in atTop,
        (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d =
          Real.log (n : ℝ) - ((d : ℝ) - 1) * ((k : ℝ) - 1) *
            Real.log (Real.log (n : ℝ)) - w n) →
      Tendsto (fun n : ℕ ↦
        (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
          {ω | torusNumComponents (r n : ℝ) k ω = 0})
        atTop (𝓝 0)) :=
  ⟨fun {_} hr ↦ tendsto_torusNumComponents_eq_zero_one hd hk hw_top hw_o hr,
    fun {_} hr ↦ tendsto_torusNumComponents_eq_zero_zero hd hk hw_top hw_o hr⟩

/-- The `k = 1` case of `ProbabilityTheory.TorusGeometricKClusterConjecture` holds for every
dimension `2 ≤ d` (Theorem 6.1, `main.tex:479–485, 528`). -/
theorem torusGeometricKClusterConjecture_one_of_two_le_dim {d : ℕ} (hd : 2 ≤ d) :
    TorusGeometricKClusterConjecture d 1 := by
  rw [torusGeometricKClusterConjecture_iff]
  intro w hw_top _ r hr
  have hr1 : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d = Real.log (n : ℝ) + w n := by
    filter_upwards [hr] with n hrn
    push_cast at hrn
    linarith
  refine (tendsto_torus_connected_one hd hw_top hr1).congr fun n ↦ ?_
  congr 1; ext ω
  have _ : Finite ω.pts := (torusConfig_pts_finite ω).to_subtype
  exact (SimpleGraph.kClusterSubgraph_one_connected_iff (gilbertConfigGraph (r n : ℝ) ω)).symm

/-- Exact dimension characterization for the `k = 1` torus connectivity threshold (`1 ≤ d`):
`TorusGeometricKClusterConjecture d 1` holds if and only if `2 ≤ d`. -/
theorem torusGeometricKClusterConjecture_one_iff_two_le_dim {d : ℕ} (hd : 1 ≤ d) :
    TorusGeometricKClusterConjecture d 1 ↔ 2 ≤ d := by
  constructor
  · intro hconj
    by_contra hlt
    have hd1 : d = 1 := by omega
    subst hd1
    exact not_torusGeometricKClusterConjecture_one (k := 1) le_rfl hconj
  · exact torusGeometricKClusterConjecture_one_of_two_le_dim

/-- **Conjecture 6.4, 0-branch for `torusKClusterGraph`** (`main.tex:520–526`): for all `1 ≤ d`
and `1 ≤ k`, below the threshold $\log n - (d - 1)(k - 1) \log \log n - w(n)$ with $w(n) \to \infty$
and $w(n) = o(\log \log n)$, $\mathbb{P}((torusKClusterGraph\ r_n\ k\ \omega).\mathrm{Connected})
\to 0$. -/
theorem tendsto_torusKClusterGraph_connected_zero {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {w : ℕ → ℝ} (hw_top : Tendsto w atTop atTop)
    (hw_o : Tendsto (fun n : ℕ ↦ w n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0))
    {r : ℕ → ℝ≥0}
    (hr : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d =
        Real.log (n : ℝ) - ((d : ℝ) - 1) * ((k : ℝ) - 1) *
          Real.log (Real.log (n : ℝ)) - w n) :
    Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | (torusKClusterGraph (r n) k ω).Connected})
      atTop (𝓝 0) := by
  refine (tendsto_torus_kCluster_connected_zero hd hk hw_top hw_o hr).congr fun n ↦ ?_
  congr 1; ext ω
  exact torusKClusterGraph_connected_iff_kClusterSubgraph (r n) k ω

/-- **Conjecture 6.4, conditional 1-branch for `torusKClusterGraph`** (`main.tex:520–526`):
assuming `TorusGeometricKClusterConjecture d k`, above the threshold
$\log n - (d - 1)(k - 1) \log \log n + w(n)$ with $w(n) \to \infty$ and $w(n) = o(\log \log n)$,
$\mathbb{P}((torusKClusterGraph\ r_n\ k\ \omega).\mathrm{Connected}) \to 1$. -/
theorem tendsto_torusKClusterGraph_connected_one_of_conjecture {d k : ℕ}
    (hconj : TorusGeometricKClusterConjecture d k)
    {w : ℕ → ℝ} (hw_top : Tendsto w atTop atTop)
    (hw_o : Tendsto (fun n : ℕ ↦ w n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0))
    {r : ℕ → ℝ≥0}
    (hr : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d =
        Real.log (n : ℝ) - ((d : ℝ) - 1) * ((k : ℝ) - 1) *
          Real.log (Real.log (n : ℝ)) + w n) :
    Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | (torusKClusterGraph (r n) k ω).Connected})
      atTop (𝓝 1) := by
  refine (hconj.tendsto_connected_one hw_top hw_o hr).congr fun n ↦ ?_
  congr 1; ext ω
  exact torusKClusterGraph_connected_iff_kClusterSubgraph (r n) k ω

end CombinedResults

end Papers.arxiv_2310_00350
