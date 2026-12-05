module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linus Bergqvist, "Necessary conditions on
   the support of RP-measures", arXiv:2304.03072 (v1), https://arxiv.org/abs/2304.03072v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.PolydiscBoundary.DecreasingGraph
public import PaperLib.Analysis.SeveralComplexVariables.PolydiscBoundary.LinearMeasureZero
public import PaperLib.Analysis.SeveralComplexVariables.PolydiscBoundary.RPMeasure
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Curve Support Obstructions and Hausdorff Dimension Bounds for RP-Measures

This module formalizes the second half of Section 2 (`lines 351--405`) of Linus Bergqvist,
*Necessary conditions on the support of RP-measures* (`arXiv:2304.03072v1`,
`main.tex`), establishing:
* polydisc-algebra interpolation recalls and restriction corollaries on compact subsets of strictly
  decreasing covering graphs in $\mathbb{T}^2$ (with the positive-slope diagonal-circle sharpness
  witness) and compact subsets of linear measure zero in $\mathbb{T}^n$;
* vanishing of every signed or positive RP-measure on $\mathbb{T}^2$ along compact subsets of the
  exponential covering image $\Phi(\Gamma_\psi)$ of the graph of an arbitrary strictly increasing
  function $\psi \colon \mathbb{R} \to \mathbb{R}$ (not assumed continuous), and non-containment
  of the support of any non-zero RP-measure in $\Phi(\Gamma_\psi)$;
* the anti-diagonal positive RP-measure witness
  `Papers.arxiv_2304_03072.polytorusAntiDiagMeasure` pushing one-dimensional Lebesgue measure on
  $[0, 2\pi)$ onto $\{\Phi(v, -v) : v \in [0, 2\pi)\} \subseteq \mathbb{T}^2$, proving sharpness of
  both the positive-slope hypothesis and the one-dimensional Hausdorff lower bound;
* vanishing of every signed or positive RP-measure on $\mathbb{T}^n$ ($n \ge 2$) on compact sets
  of linear measure zero, non-zero linear measure and Hausdorff dimension $\dim_{\mathrm{H}} \ge 1$
  of the support of every non-zero RP-measure on $\mathbb{T}^n$ ($n \ge 2$), and exact Hausdorff
  dimension $1$ for the support of `Papers.arxiv_2304_03072.polytorusAntiDiagMeasure`; and
* a compiling $n = 1$ disproof witnessing the necessity of $n \ge 2$ in the linear-measure-zero
  and Hausdorff-dimension support theorem.

## Main declarations

* Polydisc-algebra interpolation recalls and restriction corollaries:
  `Papers.arxiv_2304_03072.isInterpolationSet_polydiscBoundaryAlg_of_strictAnti_graph`,
  `Papers.arxiv_2304_03072.not_isInterpolationSet_polydiscBoundaryAlg_polytorusDiagTwo`,
  `Papers.arxiv_2304_03072.exists_domainAlg_restrict_eq_of_strictAnti_graph`,
  `Papers.arxiv_2304_03072.isInterpolationSet_polydiscBoundaryAlg_of_hasLinearMeasureZero`,
  `Papers.arxiv_2304_03072.exists_domainAlg_restrict_eq_of_hasLinearMeasureZero`.
* Strictly increasing graph obstructions on $\mathbb{T}^2$:
  `Papers.arxiv_2304_03072.variation_eq_zero_of_isRPMeasure_of_strictMono_graph`,
  `Papers.arxiv_2304_03072.apply_eq_zero_of_isRPMeasure_of_strictMono_graph`,
  `Papers.arxiv_2304_03072.measure_eq_zero_of_isPosRPMeasure_of_strictMono_graph`,
  `Papers.arxiv_2304_03072.not_support_subset_strictMono_graph_of_isRPMeasure`,
  `Papers.arxiv_2304_03072.not_support_subset_strictMono_graph_of_isPosRPMeasure`.
* Anti-diagonal positive RP-measure sharpness witness on $\mathbb{T}^2$:
  `Papers.arxiv_2304_03072.polytorusAntiDiagMeasure`,
  `Papers.arxiv_2304_03072.polytorusAntiDiagMeasure_def`,
  `Papers.arxiv_2304_03072.isFiniteMeasure_polytorusAntiDiagMeasure`,
  `Papers.arxiv_2304_03072.instIsFiniteMeasurePolytorusAntiDiagMeasure`,
  `Papers.arxiv_2304_03072.polytorusAntiDiagMeasure_ne_zero`,
  `Papers.arxiv_2304_03072.isPosRPMeasure_polytorusAntiDiagMeasure`,
  `Papers.arxiv_2304_03072.support_polytorusAntiDiagMeasure_subset`,
  `Papers.arxiv_2304_03072.dimH_support_polytorusAntiDiagMeasure_eq_one`.
* Linear-measure-zero nullity and Hausdorff dimension bounds ($n \ge 2$):
  `Papers.arxiv_2304_03072.variation_eq_zero_of_isRPMeasure_of_hasLinearMeasureZero`,
  `Papers.arxiv_2304_03072.apply_eq_zero_of_isRPMeasure_of_hasLinearMeasureZero`,
  `Papers.arxiv_2304_03072.measure_eq_zero_of_isPosRPMeasure_of_hasLinearMeasureZero`,
  `Papers.arxiv_2304_03072.not_hasLinearMeasureZero_support_of_isRPMeasure`,
  `Papers.arxiv_2304_03072.not_hasLinearMeasureZero_support_of_isPosRPMeasure`,
  `Papers.arxiv_2304_03072.one_le_dimH_support_of_isRPMeasure`,
  `Papers.arxiv_2304_03072.one_le_dimH_support_of_isPosRPMeasure`.
* Compiling $n = 1$ errata disproof:
  `Papers.arxiv_2304_03072.exists_counterexample_linearMeasureZero_rp_dim_one`.

## Source correspondence

In `main.tex` (`lines 351--405`, `arXiv:2304.03072v1`):
* Lemma 5 (`\label{curves negative slope}`, lines 353--356):
  `Papers.arxiv_2304_03072.isInterpolationSet_polydiscBoundaryAlg_of_strictAnti_graph`
  (recalling `Complex.isInterpolationSet_polydiscBoundaryAlg_of_strictAnti_graph`), together with
  `Papers.arxiv_2304_03072.exists_domainAlg_restrict_eq_of_strictAnti_graph`.
* Sharpness counterexample for Lemma 5 on positive slope $\psi(v) = v$ (lines 371--376):
  `Papers.arxiv_2304_03072.not_isInterpolationSet_polydiscBoundaryAlg_polytorusDiagTwo`
  (recalling `Complex.not_isInterpolationSet_polydiscBoundaryAlg_polytorusDiagTwo`).
* Theorem 3 (`\label{No RP positive slope}`, lines 360--369):
  `Papers.arxiv_2304_03072.variation_eq_zero_of_isRPMeasure_of_strictMono_graph`,
  `Papers.arxiv_2304_03072.apply_eq_zero_of_isRPMeasure_of_strictMono_graph`,
  `Papers.arxiv_2304_03072.measure_eq_zero_of_isPosRPMeasure_of_strictMono_graph`,
  `Papers.arxiv_2304_03072.not_support_subset_strictMono_graph_of_isRPMeasure`,
  `Papers.arxiv_2304_03072.not_support_subset_strictMono_graph_of_isPosRPMeasure`.
* Anti-diagonal positive RP-measure witness (lines 371--376 and sharpness remark on line 403):
  `Papers.arxiv_2304_03072.polytorusAntiDiagMeasure`,
  `Papers.arxiv_2304_03072.polytorusAntiDiagMeasure_def`,
  `Papers.arxiv_2304_03072.isFiniteMeasure_polytorusAntiDiagMeasure`,
  `Papers.arxiv_2304_03072.instIsFiniteMeasurePolytorusAntiDiagMeasure`,
  `Papers.arxiv_2304_03072.polytorusAntiDiagMeasure_ne_zero`,
  `Papers.arxiv_2304_03072.isPosRPMeasure_polytorusAntiDiagMeasure`,
  `Papers.arxiv_2304_03072.support_polytorusAntiDiagMeasure_subset`,
  `Papers.arxiv_2304_03072.dimH_support_polytorusAntiDiagMeasure_eq_one`.
* Lemma 6 (`\label{linear measure zero means interpolation}`, lines 384--386):
  `Papers.arxiv_2304_03072.isInterpolationSet_polydiscBoundaryAlg_of_hasLinearMeasureZero`
  (recalling `Complex.isInterpolationSet_polydiscBoundaryAlg_of_hasLinearMeasureZero`), together
  with `Papers.arxiv_2304_03072.exists_domainAlg_restrict_eq_of_hasLinearMeasureZero`.
* Theorem 4 (lines 390--399):
  `Papers.arxiv_2304_03072.variation_eq_zero_of_isRPMeasure_of_hasLinearMeasureZero`,
  `Papers.arxiv_2304_03072.apply_eq_zero_of_isRPMeasure_of_hasLinearMeasureZero`,
  `Papers.arxiv_2304_03072.measure_eq_zero_of_isPosRPMeasure_of_hasLinearMeasureZero`,
  `Papers.arxiv_2304_03072.not_hasLinearMeasureZero_support_of_isRPMeasure`,
  `Papers.arxiv_2304_03072.not_hasLinearMeasureZero_support_of_isPosRPMeasure`,
  `Papers.arxiv_2304_03072.one_le_dimH_support_of_isRPMeasure`,
  `Papers.arxiv_2304_03072.one_le_dimH_support_of_isPosRPMeasure`.

## Formalization Notes

**Dimension $n \ge 2$ in Theorem 4 (`main.tex` lines 390--399, `arXiv:2304.03072v1`)**: In
`main.tex` lines 390--395, the dimension hypothesis $n \ge 2$ is omitted, although the proof on
lines 397--399 invokes Lemma 2 to transfer annihilator-nullity for
$A_{\vec{0}}(\mathbb{D}^n)^\perp$ along $T_n(z_1, \dots, z_n) = (z_1, \dots, z_{n-1},
\overline{z_n})$ to $RP(\mathbb{T}^n)$. At $n = 1$, every signed Borel measure on $\mathbb{T}^1$ is
an RP-measure; in particular, the compact singleton $K = \{1\} \subseteq \mathbb{T}^1$ has linear
measure zero while the unit point mass $\nu = \delta_1$ is a non-zero positive RP-measure
satisfying $\nu(K) = 1 \ne 0$, $\mathrm{supp}(\nu) = \{1\}$ of linear measure zero, and
$\dim_{\mathrm{H}}(\mathrm{supp}(\nu)) = 0 < 1$. Disproved in
`Papers.arxiv_2304_03072.exists_counterexample_linearMeasureZero_rp_dim_one`; repaired by
requiring `2 ≤ n`.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_03072

open Complex MeasureTheory Metric PaperLib.PolydiscBoundary Set Topology
open scoped ENNReal NNReal Real

/-! ### Polydisc-Algebra Interpolation Recalls and Restriction Corollaries -/

/-- For any strictly decreasing function $\psi \colon \mathbb{R} \to \mathbb{R}$ (not assumed
continuous), every compact subset $K \subseteq \mathbb{T}^2$ of the exponential two-torus image
$\Phi(\Gamma_\psi)$ of its graph is an interpolation set for the bidisc boundary algebra
$A(\mathbb{T}^2)$. -/
theorem isInterpolationSet_polydiscBoundaryAlg_of_strictAnti_graph
    {ψ : ℝ → ℝ} (hψ : StrictAnti ψ) {K : Set (Fin 2 → Circle)} (hK : IsCompact K)
    (hKsub : K ⊆ polytorusExpCover 2 '' Set.range (fun x : ℝ ↦ ![x, ψ x])) :
    IsInterpolationSet (polydiscBoundaryAlg 2 : Set C(Fin 2 → Circle, ℂ)) K :=
  PaperLib.PolydiscBoundary.isInterpolationSet_polydiscBoundaryAlg_of_strictAnti_graph hψ hK hKsub

/-- Positive-slope sharpness witness: the compact diagonal circle
$K_+ = \{(\zeta, \zeta) : \zeta \in \mathbb{T}\} \subseteq \mathbb{T}^2$ (the covering image of the
positive-slope graph $\psi(v) = v$) is not an interpolation set for $A(\mathbb{T}^2)$. -/
theorem not_isInterpolationSet_polydiscBoundaryAlg_polytorusDiagTwo :
    ¬ IsInterpolationSet (polydiscBoundaryAlg 2 : Set C(Fin 2 → Circle, ℂ)) polytorusDiagTwo :=
  PaperLib.PolydiscBoundary.not_isInterpolationSet_polydiscBoundaryAlg_polytorusDiagTwo

/-- For any strictly decreasing function $\psi \colon \mathbb{R} \to \mathbb{R}$ (not assumed
continuous), any compact subset $K \subseteq \mathbb{T}^2$ contained in the exponential two-torus
image $\Phi(\Gamma_\psi)$ of its graph, and any $\varphi \in C(K, \mathbb{C})$, there exists $f$ in
the bidisc algebra $A(\mathbb{D}^2)$ whose boundary restriction to $K$ equals $\varphi$. -/
theorem exists_domainAlg_restrict_eq_of_strictAnti_graph
    {ψ : ℝ → ℝ} (hψ : StrictAnti ψ) {K : Set (Fin 2 → Circle)} (hK : IsCompact K)
    (hK_sub : K ⊆ polytorusExpCover 2 '' Set.range (fun x : ℝ ↦ ![x, ψ x]))
    (φ : C(K, ℂ)) :
    ∃ f : DomainAlg (ball (0 : Fin 2 → ℂ) 1), (polydiscToBoundary 2 f).restrict K = φ := by
  obtain ⟨g, hg, hres⟩ :=
    isInterpolationSet_iff.mp
      (PaperLib.PolydiscBoundary.isInterpolationSet_polydiscBoundaryAlg_of_strictAnti_graph
        hψ hK hK_sub) φ
  obtain ⟨f, rfl⟩ := mem_polydiscBoundaryAlg_iff.mp hg
  exact ⟨f, hres⟩

/-- Every compact subset $K \subseteq \mathbb{T}^n$ of linear measure zero is an interpolation set
for the polydisc boundary algebra $A(\mathbb{T}^n)$. -/
theorem isInterpolationSet_polydiscBoundaryAlg_of_hasLinearMeasureZero {n : ℕ}
    {K : Set (Fin n → Circle)} (hK : IsCompact K) (hlmz : HasLinearMeasureZero K) :
    IsInterpolationSet (polydiscBoundaryAlg n : Set C(Fin n → Circle, ℂ)) K :=
  PaperLib.PolydiscBoundary.isInterpolationSet_polydiscBoundaryAlg_of_hasLinearMeasureZero hK hlmz

/-- For any compact subset $K \subseteq \mathbb{T}^n$ of linear measure zero and any continuous
function $\varphi \in C(K, \mathbb{C})$, there exists $f$ in the polydisc algebra $A(\mathbb{D}^n)$
whose boundary restriction to $K$ equals $\varphi$. -/
theorem exists_domainAlg_restrict_eq_of_hasLinearMeasureZero {n : ℕ}
    {K : Set (Fin n → Circle)} (hK : IsCompact K) (hlin : HasLinearMeasureZero K)
    (φ : C(K, ℂ)) :
    ∃ f : DomainAlg (ball (0 : Fin n → ℂ) 1), (polydiscToBoundary n f).restrict K = φ := by
  obtain ⟨g, hg, hres⟩ :=
    isInterpolationSet_iff.mp
      (PaperLib.PolydiscBoundary.isInterpolationSet_polydiscBoundaryAlg_of_hasLinearMeasureZero
        hK hlin) φ
  obtain ⟨f, rfl⟩ := mem_polydiscBoundaryAlg_iff.mp hg
  exact ⟨f, hres⟩

/-! ### Private Helpers for Conjugation Nullity and Measure Supports -/

section Helpers

private lemma variation_eq_zero_of_isRPMeasure_of_isAnnihilatorNullSet_image {n : ℕ} (hn : 2 ≤ n)
    {K : Set (Fin n → Circle)} (hK : IsCompact K)
    (hnull : IsAnnihilatorNullSet
      (polydiscBoundaryAlg n : Set C(Fin n → Circle, ℂ))
      (polytorusLastConj n '' K))
    {ν : SignedMeasure (Fin n → Circle)} (hν : IsRPMeasure ν) :
    ν.variation K = 0 := by
  have hnull₀ := isAnnihilatorNullSet_polydiscBoundaryAlg_iff_polydiscZeroAxesSubmodule.mp hnull
  have hann := isSignedAnnihilatingMeasure_iff.mp
    (isSignedAnnihilatingMeasure_map_polytorusLastConj_of_isRPMeasure hn hν)
  have hvar := isAnnihilatorNullSet_iff.mp hnull₀ _ hann
  have hm : Measurable (polytorusLastConj n) :=
    (polytorusLastConj n).continuous.measurable
  have hTK_meas : MeasurableSet (polytorusLastConj n '' K) :=
    (hK.image (polytorusLastConj n).continuous).isClosed.measurableSet
  rwa [VectorMeasure.variation_scalarMeasureOfReal, variation_map_polytorusLastConj,
    Measure.map_apply hm hTK_meas, (polytorusLastConj n).injective.preimage_image] at hvar

private lemma measure_eq_zero_of_apply_support_eq_zero {n : ℕ}
    {ρ : Measure (Fin n → Circle)} (h : ρ ρ.support = 0) :
    ρ = 0 := by
  rw [← Measure.measure_univ_eq_zero, ← nonpos_iff_eq_zero]
  calc ρ Set.univ = ρ (ρ.support ∪ ρ.supportᶜ) := by rw [union_compl_self]
    _ ≤ ρ ρ.support + ρ ρ.supportᶜ := measure_union_le _ _
    _ = 0 := by rw [h, Measure.measure_compl_support, add_zero]

private lemma lipschitzWith_one_antiDiagCurve :
    LipschitzWith 1 (fun v : ℝ ↦ polytorusExpCover 2 ![v, -v]) :=
  LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
    rw [NNReal.coe_one, one_mul]
    refine ((lipschitzWith_one_polytorusExpCover 2).dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro i
    fin_cases i
    · change dist u v ≤ dist u v
      exact le_rfl
    · change dist (-u) (-v) ≤ dist u v
      rw [dist_neg_neg]

end Helpers

/-! ### Positive-Slope Graph Obstructions for RP-Measures on $\mathbb{T}^2$ -/

section StrictlyIncreasingGraph

/-- For any strictly increasing function $\psi \colon \mathbb{R} \to \mathbb{R}$ (not assumed
continuous), every compact subset $K \subseteq \mathbb{T}^2$ of the exponential two-torus image
$\Phi(\Gamma_\psi)$ of its graph has zero total variation $|\nu|(K) = 0$ for every signed
RP-measure $\nu$ on $\mathbb{T}^2$. -/
theorem variation_eq_zero_of_isRPMeasure_of_strictMono_graph
    {ψ : ℝ → ℝ} (hψ : StrictMono ψ) {K : Set (Fin 2 → Circle)} (hK : IsCompact K)
    (hK_sub : K ⊆ polytorusExpCover 2 '' Set.range (fun x : ℝ ↦ ![x, ψ x]))
    {ν : SignedMeasure (Fin 2 → Circle)} (hν : IsRPMeasure ν) :
    ν.variation K = 0 := by
  refine variation_eq_zero_of_isRPMeasure_of_isAnnihilatorNullSet_image (by decide) hK
    (isAnnihilatorNullSet_polydiscBoundaryAlg_of_strictAnti_graph hψ.neg
      (hK.image (polytorusLastConj 2).continuous) ?_) hν
  rintro _ ⟨ζ, hζK, rfl⟩
  obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hK_sub hζK
  refine ⟨![x, -ψ x], ⟨x, rfl⟩, ?_⟩
  ext i
  fin_cases i <;> simp [polytorusLastConj_apply, polytorusExpCover_apply]

/-- For any strictly increasing function $\psi \colon \mathbb{R} \to \mathbb{R}$, every compact
subset $K \subseteq \mathbb{T}^2$ of the exponential two-torus image $\Phi(\Gamma_\psi)$ satisfies
$\nu(K) = 0$ for every signed RP-measure $\nu$ on $\mathbb{T}^2$. -/
theorem apply_eq_zero_of_isRPMeasure_of_strictMono_graph
    {ψ : ℝ → ℝ} (hψ : StrictMono ψ) {K : Set (Fin 2 → Circle)} (hK : IsCompact K)
    (hK_sub : K ⊆ polytorusExpCover 2 '' Set.range (fun x : ℝ ↦ ![x, ψ x]))
    {ν : SignedMeasure (Fin 2 → Circle)} (hν : IsRPMeasure ν) :
    ν K = 0 :=
  (VectorMeasure.variation_apply_eq_zero hK.isClosed.measurableSet).mp
    (variation_eq_zero_of_isRPMeasure_of_strictMono_graph hψ hK hK_sub hν)
    K Subset.rfl hK.isClosed.measurableSet

/-- For any strictly increasing function $\psi \colon \mathbb{R} \to \mathbb{R}$, every compact
subset $K \subseteq \mathbb{T}^2$ of the exponential two-torus image $\Phi(\Gamma_\psi)$ satisfies
$\mu(K) = 0$ for every positive RP-measure $\mu$ on $\mathbb{T}^2$. -/
theorem measure_eq_zero_of_isPosRPMeasure_of_strictMono_graph
    {ψ : ℝ → ℝ} (hψ : StrictMono ψ) {K : Set (Fin 2 → Circle)} (hK : IsCompact K)
    (hK_sub : K ⊆ polytorusExpCover 2 '' Set.range (fun x : ℝ ↦ ![x, ψ x]))
    {μ : Measure (Fin 2 → Circle)} (hμ : IsPosRPMeasure μ) :
    μ K = 0 := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have h0 := apply_eq_zero_of_isRPMeasure_of_strictMono_graph hψ hK hK_sub
    (isPosRPMeasure_iff_of_isFiniteMeasure.mp hμ)
  rwa [Measure.toSignedMeasure_apply_measurable hK.isClosed.measurableSet,
    measureReal_eq_zero_iff] at h0

/-- For any strictly increasing function $\psi \colon \mathbb{R} \to \mathbb{R}$, no non-zero
signed RP-measure $\nu$ on $\mathbb{T}^2$ has total-variation support contained in the exponential
two-torus image $\Phi(\Gamma_\psi)$ of the graph of $\psi$. -/
theorem not_support_subset_strictMono_graph_of_isRPMeasure
    {ψ : ℝ → ℝ} (hψ : StrictMono ψ)
    {ν : SignedMeasure (Fin 2 → Circle)} (hν_ne : ν ≠ 0) (hν : IsRPMeasure ν) :
    ¬ ν.variation.support ⊆
      polytorusExpCover 2 '' Set.range (fun x : ℝ ↦ ![x, ψ x]) := fun hsub ↦
  hν_ne (VectorMeasure.variation_eq_zero.mp (measure_eq_zero_of_apply_support_eq_zero
    (variation_eq_zero_of_isRPMeasure_of_strictMono_graph hψ Measure.isClosed_support.isCompact
      hsub hν)))

/-- For any strictly increasing function $\psi \colon \mathbb{R} \to \mathbb{R}$, no non-zero
positive RP-measure $\mu$ on $\mathbb{T}^2$ has support contained in the exponential two-torus
image $\Phi(\Gamma_\psi)$ of the graph of $\psi$. -/
theorem not_support_subset_strictMono_graph_of_isPosRPMeasure
    {ψ : ℝ → ℝ} (hψ : StrictMono ψ)
    {μ : Measure (Fin 2 → Circle)} (hμ_ne : μ ≠ 0) (hμ : IsPosRPMeasure μ) :
    ¬ μ.support ⊆
      polytorusExpCover 2 '' Set.range (fun x : ℝ ↦ ![x, ψ x]) := fun hsub ↦
  hμ_ne (measure_eq_zero_of_apply_support_eq_zero
    (measure_eq_zero_of_isPosRPMeasure_of_strictMono_graph hψ Measure.isClosed_support.isCompact
      hsub hμ))

end StrictlyIncreasingGraph

/-! ### Anti-Diagonal Positive RP-Measure Sharpness Witness on $\mathbb{T}^2$ -/

section AntiDiagonalWitness

/-- Pushforward to $\mathbb{T}^2$ of one-dimensional Lebesgue measure on $[0, 2\pi)$ along the
anti-diagonal covering map $v \mapsto \Phi(v, -v) = (e^{iv}, e^{-iv})$. -/
@[expose] def polytorusAntiDiagMeasure : Measure (Fin 2 → Circle) :=
  Measure.map (fun v : ℝ ↦ polytorusExpCover 2 ![v, -v])
    (MeasureTheory.volume.restrict (Set.Ico 0 (2 * Real.pi)))

lemma polytorusAntiDiagMeasure_def :
    polytorusAntiDiagMeasure =
      Measure.map (fun v : ℝ ↦ polytorusExpCover 2 ![v, -v])
        (MeasureTheory.volume.restrict (Set.Ico 0 (2 * Real.pi))) := rfl

/-- The anti-diagonal measure `Papers.arxiv_2304_03072.polytorusAntiDiagMeasure` on
$\mathbb{T}^2$ is a finite Borel measure. -/
theorem isFiniteMeasure_polytorusAntiDiagMeasure :
    IsFiniteMeasure polytorusAntiDiagMeasure := by
  refine ⟨?_⟩
  rw [polytorusAntiDiagMeasure_def,
    Measure.map_apply lipschitzWith_one_antiDiagCurve.continuous.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Real.volume_Ico]
  exact ENNReal.ofReal_lt_top

/-- Finite-measure typeclass instance for
`Papers.arxiv_2304_03072.polytorusAntiDiagMeasure`. -/
scoped instance instIsFiniteMeasurePolytorusAntiDiagMeasure :
    IsFiniteMeasure polytorusAntiDiagMeasure :=
  isFiniteMeasure_polytorusAntiDiagMeasure

/-- The anti-diagonal measure `Papers.arxiv_2304_03072.polytorusAntiDiagMeasure` is non-zero. -/
theorem polytorusAntiDiagMeasure_ne_zero : polytorusAntiDiagMeasure ≠ 0 := fun h0 ↦ by
  have huniv : polytorusAntiDiagMeasure Set.univ = ENNReal.ofReal (2 * Real.pi) := by
    rw [polytorusAntiDiagMeasure_def,
      Measure.map_apply lipschitzWith_one_antiDiagCurve.continuous.measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
  rw [h0, FunLike.coe_zero, Pi.zero_apply] at huniv
  exact (ENNReal.ofReal_pos.mpr (mul_pos zero_lt_two Real.pi_pos)).ne huniv

/-- The anti-diagonal measure `Papers.arxiv_2304_03072.polytorusAntiDiagMeasure` is a positive
RP-measure on $\mathbb{T}^2$. -/
theorem isPosRPMeasure_polytorusAntiDiagMeasure :
    IsPosRPMeasure polytorusAntiDiagMeasure := by
  rw [isPosRPMeasure_two_iff]
  intro m₁ m₂ hm₁ hm₂
  let c : ℂ := ((m₁ + m₂ : ℕ) : ℂ) * Complex.I
  have hc_ne : c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Complex.I_ne_zero
  have hcont_fn : Continuous (fun ζ : Fin 2 → Circle ↦ (ζ 0 : ℂ) ^ m₁ * star (ζ 1 : ℂ) ^ m₂) :=
    ((continuous_subtype_val.comp (continuous_apply 0)).pow m₁).mul
      ((continuous_star.comp (continuous_subtype_val.comp (continuous_apply 1))).pow m₂)
  rw [polytorusAntiDiagMeasure_def,
    integral_map lipschitzWith_one_antiDiagCurve.continuous.aemeasurable
      hcont_fn.aestronglyMeasurable]
  have hfun : (fun v : ℝ ↦
      (polytorusExpCover 2 ![v, -v] 0 : ℂ) ^ m₁ *
        star (polytorusExpCover 2 ![v, -v] 1 : ℂ) ^ m₂) =
      fun v : ℝ ↦ Complex.exp (c * (v : ℂ)) := by
    ext v
    simp only [polytorusExpCover_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Circle.coe_exp, Complex.star_def, ← Complex.exp_conj, map_neg,
      map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul, neg_neg, Complex.ofReal_neg,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    dsimp only [c]
    push_cast
    ring
  rw [hfun, Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (mul_nonneg zero_le_two Real.pi_pos.le),
    integral_exp_mul_complex hc_ne]
  have hperiod : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have hexp : c * ((2 * Real.pi : ℝ) : ℂ) =
        ((m₁ + m₂ : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [c]; push_cast; ring
    rw [hexp]
    exact Complex.exp_nat_mul_two_pi_mul_I (m₁ + m₂)
  rw [hperiod, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

/-- The support of `Papers.arxiv_2304_03072.polytorusAntiDiagMeasure` is contained in the
exponential two-torus image of the anti-diagonal graph $\{(v, -v) : v \in \mathbb{R}\}$ of strictly
negative slope. -/
theorem support_polytorusAntiDiagMeasure_subset :
    polytorusAntiDiagMeasure.support ⊆
      polytorusExpCover 2 '' Set.range (fun v : ℝ ↦ ![v, -v]) := by
  let γ : ℝ → Fin 2 → Circle := fun v ↦ polytorusExpCover 2 ![v, -v]
  let K : Set (Fin 2 → Circle) := γ '' Set.Icc 0 (2 * Real.pi)
  have hK_closed : IsClosed K :=
    (isCompact_Icc.image lipschitzWith_one_antiDiagCurve.continuous).isClosed
  have hsupp_K : polytorusAntiDiagMeasure.support ⊆ K := by
    refine Measure.support_subset_of_isClosed hK_closed ?_
    rw [mem_ae_iff, polytorusAntiDiagMeasure_def,
      Measure.map_apply lipschitzWith_one_antiDiagCurve.continuous.measurable
        hK_closed.isOpen_compl.measurableSet,
      Measure.restrict_apply (hK_closed.isOpen_compl.measurableSet.preimage
        lipschitzWith_one_antiDiagCurve.continuous.measurable)]
    have hempty : γ ⁻¹' Kᶜ ∩ Set.Ico 0 (2 * Real.pi) = ∅ := by
      ext v
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false,
        not_and]
      intro hv_not hv_Ico
      exact hv_not ⟨v, Ico_subset_Icc_self hv_Ico, rfl⟩
    rw [hempty, measure_empty]
  refine hsupp_K.trans ?_
  rintro _ ⟨v, _, rfl⟩
  exact ⟨![v, -v], ⟨v, rfl⟩, rfl⟩

end AntiDiagonalWitness

/-! ### Linear-Measure-Zero Nullity and Hausdorff Dimension Bounds ($n \ge 2$) -/

section LinearMeasureZeroAndHausdorff

/-- For $n \ge 2$, every compact subset $K \subseteq \mathbb{T}^n$ of linear measure zero has zero
total variation $|\nu|(K) = 0$ for every signed RP-measure $\nu$ on $\mathbb{T}^n$. -/
theorem variation_eq_zero_of_isRPMeasure_of_hasLinearMeasureZero {n : ℕ} (hn : 2 ≤ n)
    {K : Set (Fin n → Circle)} (hK : IsCompact K) (hlin : HasLinearMeasureZero K)
    {ν : SignedMeasure (Fin n → Circle)} (hν : IsRPMeasure ν) :
    ν.variation K = 0 :=
  variation_eq_zero_of_isRPMeasure_of_isAnnihilatorNullSet_image hn hK
    (isAnnihilatorNullSet_polydiscBoundaryAlg_of_hasLinearMeasureZero
      (hK.image (polytorusLastConj n).continuous)
      ((IsometryEquiv.hasLinearMeasureZero_image_iff (polytorusLastConj n)).mpr hlin)) hν

/-- For $n \ge 2$, every compact subset $K \subseteq \mathbb{T}^n$ of linear measure zero satisfies
$\nu(K) = 0$ for every signed RP-measure $\nu$ on $\mathbb{T}^n$. -/
theorem apply_eq_zero_of_isRPMeasure_of_hasLinearMeasureZero {n : ℕ} (hn : 2 ≤ n)
    {K : Set (Fin n → Circle)} (hK : IsCompact K) (hlin : HasLinearMeasureZero K)
    {ν : SignedMeasure (Fin n → Circle)} (hν : IsRPMeasure ν) :
    ν K = 0 :=
  (VectorMeasure.variation_apply_eq_zero hK.isClosed.measurableSet).mp
    (variation_eq_zero_of_isRPMeasure_of_hasLinearMeasureZero hn hK hlin hν)
    K Subset.rfl hK.isClosed.measurableSet

/-- For $n \ge 2$, every compact subset $K \subseteq \mathbb{T}^n$ of linear measure zero satisfies
$\mu(K) = 0$ for every positive RP-measure $\mu$ on $\mathbb{T}^n$. -/
theorem measure_eq_zero_of_isPosRPMeasure_of_hasLinearMeasureZero {n : ℕ} (hn : 2 ≤ n)
    {K : Set (Fin n → Circle)} (hK : IsCompact K) (hlin : HasLinearMeasureZero K)
    {μ : Measure (Fin n → Circle)} (hμ : IsPosRPMeasure μ) :
    μ K = 0 := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have h0 := apply_eq_zero_of_isRPMeasure_of_hasLinearMeasureZero hn hK hlin
    (isPosRPMeasure_iff_of_isFiniteMeasure.mp hμ)
  rwa [Measure.toSignedMeasure_apply_measurable hK.isClosed.measurableSet,
    measureReal_eq_zero_iff] at h0

/-- For $n \ge 2$, the total-variation support of a non-zero signed RP-measure on $\mathbb{T}^n$
does not have linear measure zero. -/
theorem not_hasLinearMeasureZero_support_of_isRPMeasure {n : ℕ} (hn : 2 ≤ n)
    {ν : SignedMeasure (Fin n → Circle)} (hν_ne : ν ≠ 0) (hν : IsRPMeasure ν) :
    ¬ HasLinearMeasureZero ν.variation.support := fun hlin ↦
  hν_ne (VectorMeasure.variation_eq_zero.mp (measure_eq_zero_of_apply_support_eq_zero
    (variation_eq_zero_of_isRPMeasure_of_hasLinearMeasureZero hn
      Measure.isClosed_support.isCompact hlin hν)))

/-- For $n \ge 2$, the support of a non-zero positive RP-measure on $\mathbb{T}^n$ does not have
linear measure zero. -/
theorem not_hasLinearMeasureZero_support_of_isPosRPMeasure {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (Fin n → Circle)} (hμ_ne : μ ≠ 0) (hμ : IsPosRPMeasure μ) :
    ¬ HasLinearMeasureZero μ.support := fun hlin ↦
  hμ_ne (measure_eq_zero_of_apply_support_eq_zero
    (measure_eq_zero_of_isPosRPMeasure_of_hasLinearMeasureZero hn
      Measure.isClosed_support.isCompact hlin hμ))

/-- For $n \ge 2$, the total-variation support of any non-zero signed RP-measure on $\mathbb{T}^n$
has Hausdorff dimension at least $1$. -/
theorem one_le_dimH_support_of_isRPMeasure {n : ℕ} (hn : 2 ≤ n)
    {ν : SignedMeasure (Fin n → Circle)} (hν_ne : ν ≠ 0) (hν : IsRPMeasure ν) :
    1 ≤ dimH ν.variation.support :=
  one_le_dimH_of_not_hasLinearMeasureZero
    (not_hasLinearMeasureZero_support_of_isRPMeasure hn hν_ne hν)

/-- For $n \ge 2$, the support of any non-zero positive RP-measure on $\mathbb{T}^n$ has Hausdorff
dimension at least $1$. -/
theorem one_le_dimH_support_of_isPosRPMeasure {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (Fin n → Circle)} (hμ_ne : μ ≠ 0) (hμ : IsPosRPMeasure μ) :
    1 ≤ dimH μ.support :=
  one_le_dimH_of_not_hasLinearMeasureZero
    (not_hasLinearMeasureZero_support_of_isPosRPMeasure hn hμ_ne hμ)

/-- Sharpness of the one-dimensional Hausdorff support bound in dimension $n = 2$: the support of
the non-zero positive RP-measure `Papers.arxiv_2304_03072.polytorusAntiDiagMeasure` has Hausdorff
dimension exactly $1$. -/
theorem dimH_support_polytorusAntiDiagMeasure_eq_one :
    dimH polytorusAntiDiagMeasure.support = 1 := by
  refine le_antisymm ?_
    (one_le_dimH_support_of_isPosRPMeasure (by decide) polytorusAntiDiagMeasure_ne_zero
      isPosRPMeasure_polytorusAntiDiagMeasure)
  have hsub : polytorusAntiDiagMeasure.support ⊆
      (fun v : ℝ ↦ polytorusExpCover 2 ![v, -v]) '' Set.univ := by
    intro ζ hζ
    obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := support_polytorusAntiDiagMeasure_subset hζ
    exact ⟨v, mem_univ v, rfl⟩
  exact (dimH_mono hsub).trans
    ((lipschitzWith_one_antiDiagCurve.dimH_image_le Set.univ).trans_eq Real.dimH_univ)

end LinearMeasureZeroAndHausdorff

/-! ### Dimension $n = 1$ Errata Disproof -/

section ErrataCounterexample

/-- At dimension $n = 1$, the singleton $K = \{1\} \subseteq \mathbb{T}^1$ is compact and has
linear measure zero, while the unit point mass $\nu = \delta_1$ is a non-zero positive RP-measure
satisfying $\nu(K) \ne 0$, $\mathrm{supp}(\nu) = K$, `HasLinearMeasureZero ν.support`, and
$\dim_{\mathrm{H}}(\mathrm{supp}(\nu)) < 1$. -/
theorem exists_counterexample_linearMeasureZero_rp_dim_one :
    ∃ (K : Set (Fin 1 → Circle)) (ν : Measure (Fin 1 → Circle)),
      IsCompact K ∧ HasLinearMeasureZero K ∧ ν ≠ 0 ∧ IsPosRPMeasure ν ∧
      ν K ≠ 0 ∧ ν.support = K ∧ HasLinearMeasureZero ν.support ∧ dimH ν.support < 1 := by
  have hsupp : (Measure.dirac (1 : Fin 1 → Circle)).support = {1} := by
    refine Subset.antisymm (Measure.support_subset_of_isClosed isClosed_singleton ?_)
      (singleton_subset_iff.mpr ?_)
    · rw [mem_ae_iff, Measure.dirac_apply' 1 isClosed_singleton.isOpen_compl.measurableSet]
      simp
    · rw [Measure.support_eq_forall_isOpen]
      intro u hu1 hu_open
      rw [Measure.dirac_apply' 1 hu_open.measurableSet, indicator_of_mem hu1]
      exact zero_lt_one
  refine ⟨{1}, Measure.dirac 1, isCompact_singleton, hasLinearMeasureZero_singleton 1,
    Measure.dirac_ne_zero, isPosRPMeasure_dirac_one, ?_, hsupp,
    hsupp ▸ hasLinearMeasureZero_singleton 1, ?_⟩
  · rw [Measure.dirac_apply' 1 (measurableSet_singleton 1), indicator_of_mem (mem_singleton 1)]
    exact one_ne_zero
  · rw [hsupp, dimH_singleton]
    exact zero_lt_one

end ErrataCounterexample

end Papers.arxiv_2304_03072
