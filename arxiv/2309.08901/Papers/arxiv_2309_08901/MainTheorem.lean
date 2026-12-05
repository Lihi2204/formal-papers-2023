module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Te Ba, Chao Zheng, "Combinatorial curvature
   flows for generalized hyperbolic circle packings", arXiv:2309.08901,
   https://arxiv.org/abs/2309.08901. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2309_08901.CalabiFlows
public import Papers.arxiv_2309_08901.PCalabiFlow

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Main Longtime Equivalence Theorem and Concrete Tetrahedron Benchmarks

Unifies the combinatorial Calabi flow, fractional combinatorial Calabi flow, and combinatorial
$p$-th Calabi flow for generalized hyperbolic circle packings on closed connected triangulated
surfaces `DiscreteConformal.TriangulatedSurface V`, proved under standard Lean axioms.

## Main declarations

* `pCalabiOperator_two_eq_discreteLaplace`, `discretePLaplace_two_apply_eq_discreteLaplace_sub`,
  `pCalabiFlowField_two_eq_calabiFlowField`, `isPCalabiFlowSol_two_iff`,
  `discretePLaplace_two_const_one_ne_discreteLaplace`,
  `tetrahedron_discretePLaplace_two_ne_discreteLaplace`: $p = 2$ operator/flow comparison between
  $\Delta_p$, $\Delta_p + A$, and $\Delta$, together with the constant-function discrepancy witness.
* `CalabiFlowGlobalExpConverges`, `FractionalCalabiFlowGlobalExpConverges`,
  `PCalabiFlowGlobalConverges`, `calabiFlowGlobalExpConverges_iff_mem_curvaturePolytope`,
  `fractionalCalabiFlowGlobalExpConverges_iff_mem_curvaturePolytope`,
  `pCalabiFlowGlobalConverges_iff_mem_curvaturePolytope`, `main_theorem_tfae`,
  `main_theorem_full_tfae`: complete longtime existence, convergence, and admissible-polytope
  equivalence for all three combinatorial curvature flows.
* `mixedTetrahedronCurv`, `mixedTetrahedronTarget`, `mixedTetrahedronCurv_regimes_nonempty`,
  `mixedTetrahedronTarget_mem_curvaturePolytope`, `mixedTetrahedron_flows_converge`,
  `tetrahedron_const_three_mem_curvaturePolytope`,
  `tetrahedron_const_four_not_mem_curvaturePolytope`, `tetrahedron_const_four_no_calabiFlow_limit`:
  intended-domain non-vacuity witnesses on `DiscreteConformal.tetrahedronSurface`, including a
  genuine mixed metric simultaneously inhabiting hypercycle ($k < 1$), horocycle ($k = 1$), and
  ordinary-circle ($k > 1$) vertices, an explicit rational target in $\Omega$, and an explicit
  positive target outside $\Omega$.

## Source correspondence

Read against `paper_0915.tex`:
* Remark 1.6 (lines 301–303): $p = 2$ comparison of `discretePLaplace`, `pCalabiOperator`, and
  `discreteLaplace`, and reduction of `pCalabiFlowField` to `calabiFlowField`.
* Theorem 1.7 (`\label{Thm: main 1}`, lines 308–316): four-way equivalence `main_theorem_tfae`
  (and seven-way equivalence `main_theorem_full_tfae` including plain universal-initial-data
  convergence).

## Formalization Notes

* Remark 1.6 (lines 301–303 of `arXiv:2309.08901v1`) states that at $p = 2$ the discrete $p$-th
  Laplace operator $\Delta_p$ reduces to $\Delta$. In fact $\Delta_2 f_i = \Delta f_i - A_i f_i$
  (`discretePLaplace_two_apply_eq_discreteLaplace_sub`), so $\Delta_2(1) = 0 \ne A = \Delta(1)$ on
  every triangulated surface (`discretePLaplace_two_const_one_ne_discreteLaplace`,
  `tetrahedron_discretePLaplace_two_ne_discreteLaplace`), whereas $(\Delta_2 + A_i) f_i =
  \Delta f_i$ (`pCalabiOperator_two_eq_discreteLaplace`), so the combinatorial $p$-th Calabi flow
  itself reduces at $p = 2$ to the combinatorial Calabi flow
  (`pCalabiFlowField_two_eq_calabiFlowField`, `isPCalabiFlowSol_two_iff`).
-/

@[expose] public section

open Filter Function Matrix Real Set Topology
open DiscreteConformal (TriangulatedSurface tetrahedronSurface)

namespace Papers.arxiv_2309_08901

/-! ### 1. Direct $p = 2$ Operator and Flow Bridges (`discretePLaplace` vs `discreteLaplace`) -/

section PTwoComparison

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At $p = 2$, the shifted operator $\Delta_2 + A$ coincides identically with the discrete Laplace
operator $\Delta = -\Lambda$. -/
@[simp, grind =]
theorem pCalabiOperator_two_eq_discreteLaplace (T : TriangulatedSurface V) (K f : V → ℝ) :
    pCalabiOperator T 2 K f = discreteLaplace T K f := by
  rw [pCalabiOperator_two_eq_neg_curvatureJacobian_mulVec, discreteLaplace_def]

/-- Coordinatewise relation $\Delta_2 f_i = \Delta f_i - A_i f_i$ between the discrete $2$-Laplace
operator and the discrete Laplace operator. -/
theorem discretePLaplace_two_apply_eq_discreteLaplace_sub (T : TriangulatedSurface V)
    (K f : V → ℝ) (i : V) :
    discretePLaplace T 2 K f i = discreteLaplace T K f i - vertWeightA T K i * f i := by
  rw [discretePLaplace_two_apply_eq_neg_curvatureJacobian_sub, discreteLaplace_def]
  rfl

/-- At $p = 2$, the combinatorial $p$-th Calabi flow vector field coincides identically with the
combinatorial Calabi flow vector field. -/
@[simp, grind =]
theorem pCalabiFlowField_two_eq_calabiFlowField (T : TriangulatedSurface V) (Lhat K : V → ℝ) :
    pCalabiFlowField T 2 Lhat K = calabiFlowField T Lhat K := by
  rw [pCalabiFlowField_two_eq_neg_curvatureJacobian_mulVec, calabiFlowField_def,
    discreteLaplace_def]

/-- At $p = 2$, global forward solutions of the combinatorial $p$-th Calabi flow coincide with
global forward solutions of the combinatorial Calabi flow. -/
theorem isPCalabiFlowSol_two_iff {T : TriangulatedSurface V} {Lhat K₀ : V → ℝ}
    {K : ℝ → V → ℝ} :
    IsPCalabiFlowSol T 2 Lhat K₀ K ↔ IsCalabiFlowSol T Lhat K₀ K := by
  rw [isPCalabiFlowSol_iff, isCalabiFlowSol_iff,
    show pCalabiFlowField T 2 Lhat = calabiFlowField T Lhat from
      funext (pCalabiFlowField_two_eq_calabiFlowField T Lhat)]

/-- On every closed connected triangulated surface `T` and log-curvature configuration `K`, the
unshifted $2$-Laplacian $\Delta_2$ differs from $\Delta$ on the constant function `1` because
$\Delta_2(1) = 0$ whereas $\Delta(1)_i = A_i(K) < 0$. -/
theorem discretePLaplace_two_const_one_ne_discreteLaplace (T : TriangulatedSurface V)
    (K : V → ℝ) :
    discretePLaplace T 2 K (fun _ ↦ (1 : ℝ)) ≠ discreteLaplace T K (fun _ ↦ (1 : ℝ)) := by
  rw [discreteLaplace_def]
  exact discretePLaplace_two_const_one_ne T K

/-- Concrete witness on `tetrahedronSurface` at $K = 0$ showing that $\Delta_2(1) \ne \Delta(1)$,
whereas $(\Delta_2 + A) f = \Delta f$ for all `f : Fin 4 → ℝ`. -/
theorem tetrahedron_discretePLaplace_two_ne_discreteLaplace :
    discretePLaplace tetrahedronSurface 2 0 (fun _ ↦ (1 : ℝ)) ≠
      discreteLaplace tetrahedronSurface 0 (fun _ ↦ (1 : ℝ)) ∧
    ∀ f : Fin 4 → ℝ,
      pCalabiOperator tetrahedronSurface 2 0 f = discreteLaplace tetrahedronSurface 0 f :=
  ⟨discretePLaplace_two_const_one_ne_discreteLaplace tetrahedronSurface 0,
    pCalabiOperator_two_eq_discreteLaplace tetrahedronSurface 0⟩

end PTwoComparison

/-! ### 2. Four-Way and Seven-Way Longtime Equivalence Theorems -/

section MainEquivalence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Global existence, trajectory uniqueness, and exponential convergence of the combinatorial
Calabi flow from every initial datum `K₀ : V → ℝ` to a unique generalized hyperbolic circle packing
metric realizing prescribed total geodesic curvature `Lhat`. -/
def CalabiFlowGlobalExpConverges (T : TriangulatedSurface V) (Lhat : V → ℝ) : Prop :=
  ∃ (I₁ I₂ : Finset V) (khat Khat : V → ℝ),
    IsGenHypCirclePackingMetric I₁ I₂ khat ∧
    totalGeodesicCurvatureOfCurv T khat = Lhat ∧
    (∀ (I₁' I₂' : Finset V) (k' : V → ℝ),
      IsGenHypCirclePackingMetric I₁' I₂' k' ∧ totalGeodesicCurvatureOfCurv T k' = Lhat →
        I₁' = I₁ ∧ I₂' = I₂ ∧ k' = khat) ∧
    (fun i : V ↦ Real.exp (Khat i)) = khat ∧
    totalGeodesicCurvature T Khat = Lhat ∧
    ∀ K₀ : V → ℝ, ∃ K : ℝ → V → ℝ,
      IsCalabiFlowSol T Lhat K₀ K ∧
      (∀ K' : ℝ → V → ℝ, IsCalabiFlowSol T Lhat K₀ K' → ∀ t ≥ 0, K' t = K t) ∧
      ConvergesExponentially K Khat ∧
      ConvergesExponentially (fun t i ↦ Real.exp (K t i)) khat

/-- Definitional unfolding of `CalabiFlowGlobalExpConverges`. -/
lemma calabiFlowGlobalExpConverges_def (T : TriangulatedSurface V) (Lhat : V → ℝ) :
    CalabiFlowGlobalExpConverges T Lhat =
      ∃ (I₁ I₂ : Finset V) (khat Khat : V → ℝ),
        IsGenHypCirclePackingMetric I₁ I₂ khat ∧
        totalGeodesicCurvatureOfCurv T khat = Lhat ∧
        (∀ (I₁' I₂' : Finset V) (k' : V → ℝ),
          IsGenHypCirclePackingMetric I₁' I₂' k' ∧ totalGeodesicCurvatureOfCurv T k' = Lhat →
            I₁' = I₁ ∧ I₂' = I₂ ∧ k' = khat) ∧
        (fun i : V ↦ Real.exp (Khat i)) = khat ∧
        totalGeodesicCurvature T Khat = Lhat ∧
        ∀ K₀ : V → ℝ, ∃ K : ℝ → V → ℝ,
          IsCalabiFlowSol T Lhat K₀ K ∧
          (∀ K' : ℝ → V → ℝ, IsCalabiFlowSol T Lhat K₀ K' → ∀ t ≥ 0, K' t = K t) ∧
          ConvergesExponentially K Khat ∧
          ConvergesExponentially (fun t i ↦ Real.exp (K t i)) khat := rfl

/-- Global existence, trajectory uniqueness, and exponential convergence of the $2s$-th order
fractional combinatorial Calabi flow from every initial datum `K₀ : V → ℝ` to a unique generalized
hyperbolic circle packing metric realizing prescribed total geodesic curvature `Lhat`. -/
def FractionalCalabiFlowGlobalExpConverges (T : TriangulatedSurface V) (s : ℝ)
    (Lhat : V → ℝ) : Prop :=
  ∃ (I₁ I₂ : Finset V) (khat Khat : V → ℝ),
    IsGenHypCirclePackingMetric I₁ I₂ khat ∧
    totalGeodesicCurvatureOfCurv T khat = Lhat ∧
    (∀ (I₁' I₂' : Finset V) (k' : V → ℝ),
      IsGenHypCirclePackingMetric I₁' I₂' k' ∧ totalGeodesicCurvatureOfCurv T k' = Lhat →
        I₁' = I₁ ∧ I₂' = I₂ ∧ k' = khat) ∧
    (fun i : V ↦ Real.exp (Khat i)) = khat ∧
    totalGeodesicCurvature T Khat = Lhat ∧
    ∀ K₀ : V → ℝ, ∃ K : ℝ → V → ℝ,
      IsFractionalCalabiFlowSol T s Lhat K₀ K ∧
      (∀ K' : ℝ → V → ℝ, IsFractionalCalabiFlowSol T s Lhat K₀ K' → ∀ t ≥ 0, K' t = K t) ∧
      ConvergesExponentially K Khat ∧
      ConvergesExponentially (fun t i ↦ Real.exp (K t i)) khat

/-- Definitional unfolding of `FractionalCalabiFlowGlobalExpConverges`. -/
lemma fractionalCalabiFlowGlobalExpConverges_def (T : TriangulatedSurface V) (s : ℝ)
    (Lhat : V → ℝ) :
    FractionalCalabiFlowGlobalExpConverges T s Lhat =
      ∃ (I₁ I₂ : Finset V) (khat Khat : V → ℝ),
        IsGenHypCirclePackingMetric I₁ I₂ khat ∧
        totalGeodesicCurvatureOfCurv T khat = Lhat ∧
        (∀ (I₁' I₂' : Finset V) (k' : V → ℝ),
          IsGenHypCirclePackingMetric I₁' I₂' k' ∧ totalGeodesicCurvatureOfCurv T k' = Lhat →
            I₁' = I₁ ∧ I₂' = I₂ ∧ k' = khat) ∧
        (fun i : V ↦ Real.exp (Khat i)) = khat ∧
        totalGeodesicCurvature T Khat = Lhat ∧
        ∀ K₀ : V → ℝ, ∃ K : ℝ → V → ℝ,
          IsFractionalCalabiFlowSol T s Lhat K₀ K ∧
          (∀ K' : ℝ → V → ℝ, IsFractionalCalabiFlowSol T s Lhat K₀ K' → ∀ t ≥ 0, K' t = K t) ∧
          ConvergesExponentially K Khat ∧
          ConvergesExponentially (fun t i ↦ Real.exp (K t i)) khat := rfl

/-- Global existence and convergence of the combinatorial $p$-th Calabi flow from every initial
datum `K₀ : V → ℝ` to a unique generalized hyperbolic circle packing metric realizing prescribed
total geodesic curvature `Lhat`. -/
def PCalabiFlowGlobalConverges (T : TriangulatedSurface V) (p : ℝ) (Lhat : V → ℝ) : Prop :=
  ∃ (I₁ I₂ : Finset V) (khat Khat : V → ℝ),
    IsGenHypCirclePackingMetric I₁ I₂ khat ∧
    totalGeodesicCurvatureOfCurv T khat = Lhat ∧
    (∀ (I₁' I₂' : Finset V) (k' : V → ℝ),
      IsGenHypCirclePackingMetric I₁' I₂' k' ∧ totalGeodesicCurvatureOfCurv T k' = Lhat →
        I₁' = I₁ ∧ I₂' = I₂ ∧ k' = khat) ∧
    (fun i : V ↦ Real.exp (Khat i)) = khat ∧
    totalGeodesicCurvature T Khat = Lhat ∧
    ∀ K₀ : V → ℝ,
      (∃ K : ℝ → V → ℝ,
        IsPCalabiFlowSol T p Lhat K₀ K ∧
        Tendsto K atTop (𝓝 Khat) ∧
        Tendsto (fun t i ↦ Real.exp (K t i)) atTop (𝓝 khat)) ∧
      (∀ K : ℝ → V → ℝ, IsPCalabiFlowSol T p Lhat K₀ K →
        Tendsto K atTop (𝓝 Khat) ∧
        Tendsto (fun t i ↦ Real.exp (K t i)) atTop (𝓝 khat))

/-- Definitional unfolding of `PCalabiFlowGlobalConverges`. -/
lemma pCalabiFlowGlobalConverges_def (T : TriangulatedSurface V) (p : ℝ) (Lhat : V → ℝ) :
    PCalabiFlowGlobalConverges T p Lhat =
      ∃ (I₁ I₂ : Finset V) (khat Khat : V → ℝ),
        IsGenHypCirclePackingMetric I₁ I₂ khat ∧
        totalGeodesicCurvatureOfCurv T khat = Lhat ∧
        (∀ (I₁' I₂' : Finset V) (k' : V → ℝ),
          IsGenHypCirclePackingMetric I₁' I₂' k' ∧ totalGeodesicCurvatureOfCurv T k' = Lhat →
            I₁' = I₁ ∧ I₂' = I₂ ∧ k' = khat) ∧
        (fun i : V ↦ Real.exp (Khat i)) = khat ∧
        totalGeodesicCurvature T Khat = Lhat ∧
        ∀ K₀ : V → ℝ,
          (∃ K : ℝ → V → ℝ,
            IsPCalabiFlowSol T p Lhat K₀ K ∧
            Tendsto K atTop (𝓝 Khat) ∧
            Tendsto (fun t i ↦ Real.exp (K t i)) atTop (𝓝 khat)) ∧
          (∀ K : ℝ → V → ℝ, IsPCalabiFlowSol T p Lhat K₀ K →
            Tendsto K atTop (𝓝 Khat) ∧
            Tendsto (fun t i ↦ Real.exp (K t i)) atTop (𝓝 khat)) := rfl

/-- Equivalence between `CalabiFlowGlobalExpConverges T Lhat` and `Lhat ∈ curvaturePolytope T`,
routing necessity through ODE asymptotic stationarity. -/
theorem calabiFlowGlobalExpConverges_iff_mem_curvaturePolytope
    (T : TriangulatedSurface V) (Lhat : V → ℝ) :
    CalabiFlowGlobalExpConverges T Lhat ↔ Lhat ∈ curvaturePolytope T := by
  constructor
  · rintro ⟨_, _, _, Khat, _, _, _, _, _, hflow⟩
    refine mem_curvaturePolytope_of_forall_calabiFlow_converges fun K₀ ↦ ?_
    obtain ⟨K, hsol, _, hconv_K, _⟩ := hflow K₀
    exact ⟨K, Khat, hsol, hconv_K.tendsto⟩
  · intro hL
    obtain ⟨I₁, I₂, khat, Khat, hk_m, hk_c, hk_u, hexp, hKhat, _, hflow⟩ :=
      (calabiFlow_main_theorem T Lhat).2 hL
    refine ⟨I₁, I₂, khat, Khat, hk_m, hk_c, hk_u, hexp, hKhat, fun K₀ ↦ ?_⟩
    obtain ⟨K, hsol, huniq, _, hconv_K, hconv_exp⟩ := hflow K₀
    exact ⟨K, hsol, huniq, hconv_K, hconv_exp⟩

/-- Equivalence between `FractionalCalabiFlowGlobalExpConverges T s Lhat` and
`Lhat ∈ curvaturePolytope T` for every real order $s \in \mathbb{R}$, routing necessity through
ODE asymptotic stationarity. -/
theorem fractionalCalabiFlowGlobalExpConverges_iff_mem_curvaturePolytope
    (T : TriangulatedSurface V) (s : ℝ) (Lhat : V → ℝ) :
    FractionalCalabiFlowGlobalExpConverges T s Lhat ↔ Lhat ∈ curvaturePolytope T := by
  constructor
  · rintro ⟨_, _, _, Khat, _, _, _, _, _, hflow⟩
    refine mem_curvaturePolytope_of_forall_fractionalCalabiFlow_converges (s := s) fun K₀ ↦ ?_
    obtain ⟨K, hsol, _, hconv_K, _⟩ := hflow K₀
    exact ⟨K, Khat, hsol, hconv_K.tendsto⟩
  · intro hL
    obtain ⟨I₁, I₂, khat, Khat, hk_m, hk_c, hk_u, hexp, hKhat, _, hflow⟩ :=
      (fractionalCalabiFlow_main_theorem T s Lhat).2 hL
    refine ⟨I₁, I₂, khat, Khat, hk_m, hk_c, hk_u, hexp, hKhat, fun K₀ ↦ ?_⟩
    obtain ⟨K, hsol, huniq, _, hconv_K, hconv_exp⟩ := hflow K₀
    exact ⟨K, hsol, huniq, hconv_K, hconv_exp⟩

/-- Equivalence between `PCalabiFlowGlobalConverges T p Lhat` and `Lhat ∈ curvaturePolytope T` for
every $p > 1$, routing necessity through Lin–Zhang summation by parts and ODE asymptotic
stationarity. -/
theorem pCalabiFlowGlobalConverges_iff_mem_curvaturePolytope
    (T : TriangulatedSurface V) {p : ℝ} (hp : 1 < p) (Lhat : V → ℝ) :
    PCalabiFlowGlobalConverges T p Lhat ↔ Lhat ∈ curvaturePolytope T := by
  constructor
  · rintro ⟨_, _, _, Khat, _, _, _, _, _, hflow⟩
    refine mem_curvaturePolytope_of_forall_pCalabiFlow_converges hp fun K₀ ↦ ?_
    obtain ⟨⟨K, hsol, hlim, _⟩, _⟩ := hflow K₀
    exact ⟨K, Khat, hsol, hlim⟩
  · intro hL
    obtain ⟨I₁, I₂, khat, Khat, hk_m, hexp, hKhat, hk_c, hk_u, hflow⟩ :=
      (pCalabiFlow_main_theorem T Lhat hp).2 hL
    refine ⟨I₁, I₂, khat, Khat, hk_m, hk_c, hk_u, funext fun i ↦ (hexp i).symm, hKhat,
      fun K₀ ↦ ?_⟩
    obtain ⟨⟨K, hsol, _, hlim, hexp_lim⟩, hall⟩ := hflow K₀
    exact ⟨⟨K, hsol, hlim, hexp_lim⟩, hall⟩

/-- **Main four-way longtime equivalence**: for any closed connected triangulated surface `T`,
prescribed curvature profile `Lhat : V → ℝ`, fractional order `s : ℝ`, and exponent `p > 1`, the
following four statements are equivalent:
1. `Lhat ∈ curvaturePolytope T`;
2. `CalabiFlowGlobalExpConverges T Lhat` (global existence, uniqueness, and exponential convergence
   of the combinatorial Calabi flow to a unique generalized hyperbolic circle packing metric with
   total geodesic curvature `Lhat`);
3. `FractionalCalabiFlowGlobalExpConverges T s Lhat` (global existence, uniqueness, and exponential
   convergence of the $2s$-th order fractional combinatorial Calabi flow to a unique generalized
   hyperbolic circle packing metric with total geodesic curvature `Lhat`);
4. `PCalabiFlowGlobalConverges T p Lhat` (global existence and convergence of the combinatorial
   $p$-th Calabi flow to a unique generalized hyperbolic circle packing metric with total geodesic
   curvature `Lhat`). -/
theorem main_theorem_tfae (T : TriangulatedSurface V) (Lhat : V → ℝ) (s : ℝ)
    {p : ℝ} (hp : 1 < p) :
    List.TFAE
      [Lhat ∈ curvaturePolytope T,
       CalabiFlowGlobalExpConverges T Lhat,
       FractionalCalabiFlowGlobalExpConverges T s Lhat,
       PCalabiFlowGlobalConverges T p Lhat] := by
  refine List.tfae_of_forall (b := Lhat ∈ curvaturePolytope T) ?_
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact calabiFlowGlobalExpConverges_iff_mem_curvaturePolytope T Lhat
  · exact fractionalCalabiFlowGlobalExpConverges_iff_mem_curvaturePolytope T s Lhat
  · exact pCalabiFlowGlobalConverges_iff_mem_curvaturePolytope T hp Lhat

/-- **Extended seven-way longtime equivalence**: in addition to the four conditions of
`main_theorem_tfae`, plain universal-initial-data convergence (without assuming exponential rate or
presupposing that the limit realizes `Lhat`) of any of the three flows is also equivalent to
`Lhat ∈ curvaturePolytope T`. -/
theorem main_theorem_full_tfae (T : TriangulatedSurface V) (Lhat : V → ℝ) (s : ℝ)
    {p : ℝ} (hp : 1 < p) :
    List.TFAE
      [Lhat ∈ curvaturePolytope T,
       CalabiFlowGlobalExpConverges T Lhat,
       ∀ K₀ : V → ℝ, ∃ (K : ℝ → V → ℝ) (K_lim : V → ℝ),
         IsCalabiFlowSol T Lhat K₀ K ∧ Tendsto K atTop (𝓝 K_lim),
       FractionalCalabiFlowGlobalExpConverges T s Lhat,
       ∀ K₀ : V → ℝ, ∃ (K : ℝ → V → ℝ) (K_lim : V → ℝ),
         IsFractionalCalabiFlowSol T s Lhat K₀ K ∧ Tendsto K atTop (𝓝 K_lim),
       PCalabiFlowGlobalConverges T p Lhat,
       ∀ K₀ : V → ℝ, ∃ (K : ℝ → V → ℝ) (K_lim : V → ℝ),
         IsPCalabiFlowSol T p Lhat K₀ K ∧ Tendsto K atTop (𝓝 K_lim)] := by
  refine List.tfae_of_forall (b := Lhat ∈ curvaturePolytope T) ?_
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact calabiFlowGlobalExpConverges_iff_mem_curvaturePolytope T Lhat
  · exact (mem_curvaturePolytope_iff_forall_calabiFlow_converges (T := T) (Lhat := Lhat)).symm
  · exact fractionalCalabiFlowGlobalExpConverges_iff_mem_curvaturePolytope T s Lhat
  · exact (mem_curvaturePolytope_iff_forall_fractionalCalabiFlow_converges (T := T) s
      (Lhat := Lhat)).symm
  · exact pCalabiFlowGlobalConverges_iff_mem_curvaturePolytope T hp Lhat
  · exact pCalabiFlow_converges_iff_mem_curvaturePolytope T Lhat hp

end MainEquivalence

/-! ### 3. Concrete Intended-Domain Non-Vacuity Benchmarks on `tetrahedronSurface` -/

section ConcreteBenchmarks

/-- Mixed generalized hyperbolic circle packing curvature profile on `tetrahedronSurface` (`Fin 4`)
attaining all three geometric regimes simultaneously: a hypercycle at vertex `0` ($k_0 = 1/2 < 1$),
a horocycle at vertex `1` ($k_1 = 1$), and ordinary circles at vertices `2, 3` ($k_2 = 2 > 1$,
$k_3 = 3 > 1$). -/
noncomputable def mixedTetrahedronCurv : Fin 4 → ℝ
  | 0 => 1 / 2
  | 1 => 1
  | 2 => 2
  | 3 => 3

/-- Positivity of `mixedTetrahedronCurv` at every vertex of `tetrahedronSurface`. -/
theorem mixedTetrahedronCurv_pos (i : Fin 4) : 0 < mixedTetrahedronCurv i := by
  fin_cases i <;> norm_num [mixedTetrahedronCurv]

/-- Exact three-regime vertex partition of `mixedTetrahedronCurv` on `tetrahedronSurface`:
`I₁ = {0}`, `I₂ = {1}`, and `I₃ = {2, 3}`, all three simultaneously nonempty. -/
theorem mixedTetrahedronCurv_regimes_nonempty :
    hypercycleVerts mixedTetrahedronCurv = {0} ∧
    horocycleVerts mixedTetrahedronCurv = {1} ∧
    circleVerts mixedTetrahedronCurv = {2, 3} ∧
    (hypercycleVerts mixedTetrahedronCurv).Nonempty ∧
    (horocycleVerts mixedTetrahedronCurv).Nonempty ∧
    (circleVerts mixedTetrahedronCurv).Nonempty := by
  have h1 : hypercycleVerts mixedTetrahedronCurv = {0} := by
    ext i; rw [mem_hypercycleVerts_iff]; fin_cases i <;> norm_num [mixedTetrahedronCurv]
  have h2 : horocycleVerts mixedTetrahedronCurv = {1} := by
    ext i; rw [mem_horocycleVerts_iff]; fin_cases i <;> norm_num [mixedTetrahedronCurv]
  have h3 : circleVerts mixedTetrahedronCurv = {2, 3} := by
    ext i; rw [mem_circleVerts_iff]; fin_cases i <;> norm_num [mixedTetrahedronCurv]
  exact ⟨h1, h2, h3, h1 ▸ Finset.singleton_nonempty 0, h2 ▸ Finset.singleton_nonempty 1,
    h3 ▸ ⟨2, by simp⟩⟩

/-- Total geodesic curvature profile induced by `mixedTetrahedronCurv` on `tetrahedronSurface`. -/
noncomputable def mixedTetrahedronTarget : Fin 4 → ℝ :=
  totalGeodesicCurvatureOfCurv tetrahedronSurface mixedTetrahedronCurv

/-- `mixedTetrahedronTarget` belongs to `curvaturePolytope tetrahedronSurface`. -/
theorem mixedTetrahedronTarget_mem_curvaturePolytope :
    mixedTetrahedronTarget ∈ curvaturePolytope tetrahedronSurface :=
  totalGeodesicCurvatureOfCurv_mem_curvaturePolytope tetrahedronSurface mixedTetrahedronCurv_pos

/-- Joint intended-domain non-vacuity witness on `tetrahedronSurface`: for the genuinely mixed
three-regime target `mixedTetrahedronTarget`, all three combinatorial curvature flows (Calabi flow,
fractional Calabi flow of any order `s : ℝ`, and $p$-th Calabi flow for any `p > 1`) exist globally
and converge from every initial datum `K₀ : Fin 4 → ℝ` to the unique mixed generalized hyperbolic
circle packing metric `({0}, {1}, mixedTetrahedronCurv)`. -/
theorem mixedTetrahedron_flows_converge (s : ℝ) {p : ℝ} (hp : 1 < p) :
    IsGenHypCirclePackingMetric ({0} : Finset (Fin 4)) ({1} : Finset (Fin 4))
      mixedTetrahedronCurv ∧
    CalabiFlowGlobalExpConverges tetrahedronSurface mixedTetrahedronTarget ∧
    FractionalCalabiFlowGlobalExpConverges tetrahedronSurface s mixedTetrahedronTarget ∧
    PCalabiFlowGlobalConverges tetrahedronSurface p mixedTetrahedronTarget := by
  rcases mixedTetrahedronCurv_regimes_nonempty with ⟨hI₁, hI₂, _, _, _, _⟩
  have hmetric : IsGenHypCirclePackingMetric ({0} : Finset (Fin 4)) ({1} : Finset (Fin 4))
      mixedTetrahedronCurv := by
    rw [← hI₁, ← hI₂]
    exact isGenHypCirclePackingMetric_canonical mixedTetrahedronCurv_pos
  have hmem := mixedTetrahedronTarget_mem_curvaturePolytope
  exact ⟨hmetric,
    (calabiFlowGlobalExpConverges_iff_mem_curvaturePolytope tetrahedronSurface
      mixedTetrahedronTarget).mpr hmem,
    (fractionalCalabiFlowGlobalExpConverges_iff_mem_curvaturePolytope tetrahedronSurface s
      mixedTetrahedronTarget).mpr hmem,
    (pCalabiFlowGlobalConverges_iff_mem_curvaturePolytope tetrahedronSurface hp
      mixedTetrahedronTarget).mpr hmem⟩

/-- Explicit rational target inside $\Omega$: the constant profile `(3, 3, 3, 3)` belongs to
`curvaturePolytope tetrahedronSurface`, so all three flows converge globally from any initial
datum. -/
theorem tetrahedron_const_three_mem_curvaturePolytope :
    (fun _ : Fin 4 ↦ (3 : ℝ)) ∈ curvaturePolytope tetrahedronSurface := by
  rw [← totalGeodesicCurvature_tetrahedron_zero]
  exact totalGeodesicCurvature_mem_curvaturePolytope tetrahedronSurface 0

/-- Explicit positive target outside $\Omega$: the constant positive profile `(4, 4, 4, 4)` violates
the Gauss–Bonnet polytope inequality on `I = Finset.univ` (`16 ≥ 4π`), hence does not belong to
`curvaturePolytope tetrahedronSurface`. -/
theorem tetrahedron_const_four_not_mem_curvaturePolytope :
    (∀ i : Fin 4, 0 < (fun _ : Fin 4 ↦ (4 : ℝ)) i) ∧
    (fun _ : Fin 4 ↦ (4 : ℝ)) ∉ curvaturePolytope tetrahedronSurface := by
  refine ⟨fun _ ↦ by norm_num, fun hmem ↦ ?_⟩
  have huniv := hmem.2 Finset.univ Finset.univ_nonempty
  have hfaces : facesMeeting tetrahedronSurface Finset.univ = tetrahedronSurface.faces := by
    ext f
    simp only [mem_facesMeeting_iff, Finset.inter_univ, and_iff_left_iff_imp]
    exact face_nonempty tetrahedronSurface
  rw [hfaces, DiscreteConformal.tetrahedronSurface_card_faces] at huniv
  norm_num at huniv
  linarith [Real.pi_lt_four]

/-- Non-convergence witness outside $\Omega$: for the positive non-admissible target `(4, 4, 4, 4)`
on `tetrahedronSurface`, no global solution of the combinatorial Calabi flow, fractional Calabi
flow, or $p$-th Calabi flow ($p > 1$) from any initial datum `K₀` can converge as
$t \to +\infty$. -/
theorem tetrahedron_const_four_no_calabiFlow_limit (s : ℝ) {p : ℝ} (hp : 1 < p) :
    (¬ ∃ (K₀ : Fin 4 → ℝ) (K : ℝ → Fin 4 → ℝ) (K_lim : Fin 4 → ℝ),
        IsCalabiFlowSol tetrahedronSurface (fun _ ↦ 4) K₀ K ∧ Tendsto K atTop (𝓝 K_lim)) ∧
    (¬ ∃ (K₀ : Fin 4 → ℝ) (K : ℝ → Fin 4 → ℝ) (K_lim : Fin 4 → ℝ),
        IsFractionalCalabiFlowSol tetrahedronSurface s (fun _ ↦ 4) K₀ K ∧
          Tendsto K atTop (𝓝 K_lim)) ∧
    (¬ ∃ (K₀ : Fin 4 → ℝ) (K : ℝ → Fin 4 → ℝ) (K_lim : Fin 4 → ℝ),
        IsPCalabiFlowSol tetrahedronSurface p (fun _ ↦ 4) K₀ K ∧ Tendsto K atTop (𝓝 K_lim)) := by
  have hnot := tetrahedron_const_four_not_mem_curvaturePolytope.2
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, _, _, hsol, hlim⟩
    exact hnot (mem_curvaturePolytope_of_calabiFlow_tendsto hsol hlim).2
  · rintro ⟨_, _, _, hsol, hlim⟩
    exact hnot (mem_curvaturePolytope_of_fractionalCalabiFlow_tendsto hsol hlim).2
  · rintro ⟨_, _, _, hsol, hlim⟩
    exact hnot (mem_curvaturePolytope_of_pCalabiFlow_tendsto hp hsol hlim).2

end ConcreteBenchmarks

end Papers.arxiv_2309_08901
