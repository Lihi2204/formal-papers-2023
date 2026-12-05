module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucian Beznea, Alexandra Teodor, "Positive
   solutions to semilinear Dirichlet problems with general boundary data", arXiv:2312.00126,
   https://arxiv.org/abs/2312.00126. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianPotential.GreenPotentialRegularity
public import PaperLib.Probability.BrownianPotential.HarmonicResolutivity
public import TauCeti.Analysis.PDE.Perron.Regular

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Controlled Boundary Convergence and Dirichlet Solution Concepts

This module formalizes the function-space predicates, Cornea controlled boundary convergence
calculus, classical and weak semilinear Dirichlet solution concepts, and the stochastic controlled
Dirichlet theory for general nonnegative Borel boundary data from Sections 1–2.1 and the Appendix
of Lucian Beznea and Alexandra Teodor, *Positive solutions to semilinear Dirichlet problems with
general boundary data* (`arXiv:2312.00126`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_00126.supNormOn`, `Papers.arxiv_2312_00126.IsBddNonnegBorelOn`:
  supremum norm $\|\phi\|_\infty = \sup_{x \in S} |\phi(x)|$ on a domain $S$ and the class
  $b\mathcal{B}_+(A)$ of bounded nonnegative Borel measurable functions on $A$.
* `Papers.arxiv_2312_00126.tendstoControlled_limsup_characterization`,
  `Papers.arxiv_2312_00126.remark_2_1_iv_linear_combination`:
  extended-real $\limsup$ / $\top$ characterization of controlled boundary convergence
  $h \xrightarrow{k} f$ and closure under linear combinations $h_1 + \alpha h_2 \xrightarrow{k_1 +
  k_2} f_1 + \alpha f_2$ without openness restrictions on $D$.
* `Papers.arxiv_2312_00126.IsClassicalNonlinearDirichletSol`,
  `Papers.arxiv_2312_00126.prop_2_2_continuousOn_frontier`,
  `Papers.arxiv_2312_00126.not_exists_classicalNonlinearDirichletSol_of_not_continuousOn`:
  classical solutions of $\frac{1}{2}\Delta u - F(x, u) = 0$ with pointwise boundary trace $\phi$,
  automatic frontier continuity of $\phi$, and non-existence for discontinuous boundary data.
* `Papers.arxiv_2312_00126.IsWeakNonlinearDirichletSol`,
  `Papers.arxiv_2312_00126.isWeakNonlinearDirichletSol_iff_isWeakSchrodingerOn_div`:
  weak solutions of the semilinear Dirichlet problem under superharmonic-controlled boundary
  convergence and equivalence with `ProbabilityTheory.IsWeakSchrodingerOn` for nonvanishing
  interior solutions via the potential $q_u(x) = -F(x, u(x)) / u(x)$.
* `Papers.arxiv_2312_00126.IsClassicalDirichletSol`,
  `Papers.arxiv_2312_00126.IsClassicalDirichletSolvable`,
  `Papers.arxiv_2312_00126.isClassicalDirichletSolvable_iff_forall_exists_isBarrier`:
  classical harmonic Dirichlet solvability and equivalence with Perron–Wiener–Brelot barrier
  regularity on bounded open sets.
* `Papers.arxiv_2312_00126.IsControlledDirichletSol`,
  `Papers.arxiv_2312_00126.IsResolutiveBoundaryData`,
  `Papers.arxiv_2312_00126.remark_2_3_ii_classical_iff_bdd_control`,
  `Papers.arxiv_2312_00126.corollary_2_4_unique`,
  `Papers.arxiv_2312_00126.corollary_2_4_eqOn_zero`:
  harmonic Dirichlet solutions based on controlled convergence, equivalence with classical
  solutions under bounded controls, and uniqueness.
* `Papers.arxiv_2312_00126.theorem_2_5_stochastic_dirichlet_solution`,
  `Papers.arxiv_2312_00126.upperHemisphereIndicator_unitBall_three_benchmark`:
  existence, uniqueness, and Borel harmonic control representation $k = H_D g$ of the stochastic
  solution $H_D f$ for nonnegative Borel boundary data with $H_D f \not\equiv +\infty$, together
  with an explicit 3D unit-ball discontinuous hemisphere benchmark.

## Source correspondence

* `main.tex`:
  - Section 1 (`main.tex:118-144`, Eq. `(1.1)`): `IsClassicalNonlinearDirichletSol`.
  - Section 2 (`main.tex:198-213`, conditions `(*)` and `(**)`):
    `tendstoControlled_limsup_characterization`.
  - Remark 2.1(iv) (`main.tex:236-238`): `remark_2_1_iv_linear_combination`.
  - Section 2 (`main.tex:243-250`): `supNormOn`, `IsBddNonnegBorelOn`.
  - Proposition 2.2 (`main.tex:252-266`): `prop_2_2_continuousOn_frontier`,
    `not_exists_classicalNonlinearDirichletSol_of_not_continuousOn`.
  - Section 2 (`main.tex:269-282`): `IsWeakNonlinearDirichletSol`,
    `isWeakNonlinearDirichletSol_iff_isWeakSchrodingerOn_div`,
    `isWeakNonlinearDirichletSol_of_classical`.
  - Subsection 2.1 (`main.tex:285-321`): `IsClassicalDirichletSol`,
    `IsClassicalDirichletSolvable`, `isClassicalDirichletSolvable_iff_forall_exists_isBarrier`,
    `IsControlledDirichletSol`, `IsResolutiveBoundaryData`.
  - Remark 2.3(ii) (`main.tex:330-331`): `remark_2_3_ii_classical_iff_bdd_control`,
    `remark_2_3_ii_classical_iff_bdd_superharmonic_control`.
  - Corollary 2.4 (`main.tex:336-339`): `corollary_2_4_unique`, `corollary_2_4_eqOn_zero`.
  - Theorem 2.5 & Section 4 Appendix (`main.tex:355-366, 941-990`):
    `theorem_2_5_stochastic_dirichlet_solution`, `theorem_2_5_of_isBddNonnegBorelOn`.
-/

@[expose] public section

namespace Papers.arxiv_2312_00126

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric ProbabilityTheory Set
  TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Supremum Norm on a Domain and Bounded Nonnegative Borel Functions -/

/-- Supremum norm $\|\phi\|_\infty = \sup_{x \in S} |\phi(x)|$ of a real-valued function $\phi$
over a subset $S \subseteq X$. -/
noncomputable def supNormOn {X : Type*} (S : Set X) (ϕ : X → ℝ) : ℝ :=
  ⨆ x : S, |ϕ x|

/-- Explicit definitional unfolding of `supNormOn`. -/
theorem supNormOn_def {X : Type*} (S : Set X) (ϕ : X → ℝ) :
    supNormOn S ϕ = ⨆ x : S, |ϕ x| := rfl

/-- Representation of `supNormOn S ϕ` as the supremum of the image `(fun x ↦ |ϕ x|) '' S`. -/
theorem supNormOn_eq_sSup_image {X : Type*} (S : Set X) (ϕ : X → ℝ) :
    supNormOn S ϕ = sSup ((fun x ↦ |ϕ x|) '' S) := by
  rw [supNormOn_def, image_eq_range]
  rfl

/-- On the empty set, `supNormOn ∅ ϕ = 0`. -/
@[simp]
theorem supNormOn_empty {X : Type*} (ϕ : X → ℝ) :
    supNormOn (∅ : Set X) ϕ = 0 := by
  rw [supNormOn_eq_sSup_image, image_empty, Real.sSup_empty]

/-- `supNormOn S ϕ` is always nonnegative. -/
theorem supNormOn_nonneg {X : Type*} (S : Set X) (ϕ : X → ℝ) :
    0 ≤ supNormOn S ϕ :=
  Real.iSup_nonneg fun x ↦ abs_nonneg (ϕ x)

/-- Pointwise bound $|\phi(x)| \le \|\phi\|_{\infty, S}$ when $|\phi|$ is bounded above on $S$. -/
theorem abs_le_supNormOn {X : Type*} {S : Set X} {ϕ : X → ℝ}
    (hbdd : BddAbove ((fun x ↦ |ϕ x|) '' S)) {x : X} (hx : x ∈ S) :
    |ϕ x| ≤ supNormOn S ϕ := by
  rw [supNormOn_eq_sSup_image]
  exact le_csSup hbdd (mem_image_of_mem _ hx)

/-- Signed pointwise bound $\phi(x) \le \|\phi\|_{\infty, S}$ when $|\phi|$ is bounded above on
$S$. -/
theorem le_supNormOn {X : Type*} {S : Set X} {ϕ : X → ℝ}
    (hbdd : BddAbove ((fun x ↦ |ϕ x|) '' S)) {x : X} (hx : x ∈ S) :
    ϕ x ≤ supNormOn S ϕ :=
  (le_abs_self (ϕ x)).trans (abs_le_supNormOn hbdd hx)

/-- Upper bound criterion for `supNormOn` from a nonnegative uniform bound on $S$. -/
theorem supNormOn_le {X : Type*} {S : Set X} {ϕ : X → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x ∈ S, |ϕ x| ≤ M) :
    supNormOn S ϕ ≤ M := by
  rw [supNormOn_eq_sSup_image]
  exact Real.sSup_le (forall_mem_image.mpr hM) hM0

/-- Characterization of `supNormOn S ϕ ≤ M` when $|\phi|$ is bounded above on $S$ and $M \ge 0$. -/
theorem supNormOn_le_iff {X : Type*} {S : Set X} {ϕ : X → ℝ} {M : ℝ}
    (hbdd : BddAbove ((fun x ↦ |ϕ x|) '' S)) (hM0 : 0 ≤ M) :
    supNormOn S ϕ ≤ M ↔ ∀ x ∈ S, |ϕ x| ≤ M :=
  ⟨fun hle _ hx ↦ (abs_le_supNormOn hbdd hx).trans hle, supNormOn_le hM0⟩

/-- Characterization of `supNormOn S ϕ ≤ M` on a nonempty set $S$ when $|\phi|$ is bounded above on
$S$. -/
theorem supNormOn_le_iff_of_nonempty {X : Type*} {S : Set X} {ϕ : X → ℝ} {M : ℝ}
    (hbdd : BddAbove ((fun x ↦ |ϕ x|) '' S)) (hne : S.Nonempty) :
    supNormOn S ϕ ≤ M ↔ ∀ x ∈ S, |ϕ x| ≤ M := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨fun hle x hx ↦ (abs_le_supNormOn hbdd hx).trans hle, fun hM ↦ ?_⟩
  exact supNormOn_le ((abs_nonneg (ϕ x₀)).trans (hM x₀ hx₀)) hM

/-- Strict pointwise bound $|\phi(x)| < M$ when `supNormOn S ϕ < M` and $|\phi|$ is bounded above
on $S$. -/
theorem abs_lt_of_supNormOn_lt {X : Type*} {S : Set X} {ϕ : X → ℝ} {M : ℝ}
    (hbdd : BddAbove ((fun x ↦ |ϕ x|) '' S)) (hlt : supNormOn S ϕ < M)
    {x : X} (hx : x ∈ S) :
    |ϕ x| < M :=
  (abs_le_supNormOn hbdd hx).trans_lt hlt

/-- Class $b\mathcal{B}_+(A)$ of real-valued Borel measurable functions that are nonnegative and
bounded above on a set $A \subseteq X$. -/
def IsBddNonnegBorelOn {X : Type*} [MeasurableSpace X] (A : Set X) (ϕ : X → ℝ) : Prop :=
  Measurable ϕ ∧ (∀ x ∈ A, 0 ≤ ϕ x) ∧ ∃ M : ℝ, ∀ x ∈ A, ϕ x ≤ M

/-- Explicit definitional unfolding of `IsBddNonnegBorelOn`. -/
theorem isBddNonnegBorelOn_def {X : Type*} [MeasurableSpace X] (A : Set X) (ϕ : X → ℝ) :
    IsBddNonnegBorelOn A ϕ =
      (Measurable ϕ ∧ (∀ x ∈ A, 0 ≤ ϕ x) ∧ ∃ M : ℝ, ∀ x ∈ A, ϕ x ≤ M) := rfl

/-- Logical characterization of `IsBddNonnegBorelOn`. -/
@[simp, grind =]
theorem isBddNonnegBorelOn_iff {X : Type*} [MeasurableSpace X] {A : Set X} {ϕ : X → ℝ} :
    IsBddNonnegBorelOn A ϕ ↔
      Measurable ϕ ∧ (∀ x ∈ A, 0 ≤ ϕ x) ∧ ∃ M : ℝ, ∀ x ∈ A, ϕ x ≤ M := Iff.rfl

/-- Measurability extracted from `IsBddNonnegBorelOn`. -/
theorem IsBddNonnegBorelOn.measurable {X : Type*} [MeasurableSpace X] {A : Set X} {ϕ : X → ℝ}
    (h : IsBddNonnegBorelOn A ϕ) : Measurable ϕ :=
  h.1

/-- Nonnegativity on $A$ extracted from `IsBddNonnegBorelOn`. -/
theorem IsBddNonnegBorelOn.nonneg {X : Type*} [MeasurableSpace X] {A : Set X} {ϕ : X → ℝ}
    (h : IsBddNonnegBorelOn A ϕ) {x : X} (hx : x ∈ A) : 0 ≤ ϕ x :=
  h.2.1 x hx

/-- Existence of an upper bound on $A$ extracted from `IsBddNonnegBorelOn`. -/
theorem IsBddNonnegBorelOn.exists_upperBound {X : Type*} [MeasurableSpace X] {A : Set X}
    {ϕ : X → ℝ} (h : IsBddNonnegBorelOn A ϕ) : ∃ M : ℝ, ∀ x ∈ A, ϕ x ≤ M :=
  h.2.2

/-- Upper boundedness of $\phi(A)$ for $\phi \in b\mathcal{B}_+(A)$. -/
theorem IsBddNonnegBorelOn.bddAbove_image {X : Type*} [MeasurableSpace X] {A : Set X}
    {ϕ : X → ℝ} (h : IsBddNonnegBorelOn A ϕ) : BddAbove (ϕ '' A) := by
  obtain ⟨M, hM⟩ := h.2.2
  exact ⟨M, forall_mem_image.mpr hM⟩

/-- Upper boundedness of $\{|\phi(x)| : x \in A\}$ for $\phi \in b\mathcal{B}_+(A)$. -/
theorem IsBddNonnegBorelOn.bddAbove_abs_image {X : Type*} [MeasurableSpace X] {A : Set X}
    {ϕ : X → ℝ} (h : IsBddNonnegBorelOn A ϕ) :
    BddAbove ((fun x ↦ |ϕ x|) '' A) := by
  obtain ⟨M, hM⟩ := h.2.2
  refine ⟨max M 0, forall_mem_image.mpr fun x hx ↦ ?_⟩
  rw [abs_of_nonneg (h.2.1 x hx)]
  exact (hM x hx).trans (le_max_left M 0)

/-- Pointwise bound $|\phi(x)| \le \|\phi\|_{\infty, A}$ for $\phi \in b\mathcal{B}_+(A)$ and
$x \in A$. -/
theorem IsBddNonnegBorelOn.abs_le_supNormOn {X : Type*} [MeasurableSpace X] {A : Set X}
    {ϕ : X → ℝ} (h : IsBddNonnegBorelOn A ϕ) {x : X} (hx : x ∈ A) :
    |ϕ x| ≤ supNormOn A ϕ :=
  Papers.arxiv_2312_00126.abs_le_supNormOn h.bddAbove_abs_image hx

/-- Pointwise bound $\phi(x) \le \|\phi\|_{\infty, A}$ for $\phi \in b\mathcal{B}_+(A)$ and
$x \in A$. -/
theorem IsBddNonnegBorelOn.le_supNormOn {X : Type*} [MeasurableSpace X] {A : Set X}
    {ϕ : X → ℝ} (h : IsBddNonnegBorelOn A ϕ) {x : X} (hx : x ∈ A) :
    ϕ x ≤ supNormOn A ϕ :=
  Papers.arxiv_2312_00126.le_supNormOn h.bddAbove_abs_image hx

/-! ### 2. Controlled Boundary Convergence Characterization and Linearity -/

private lemma tendsto_ereal_coe_top_iff {α : Type*} {l : Filter α} {k : α → ℝ} :
    Tendsto (fun x ↦ (k x : EReal)) l (𝓝 (⊤ : EReal)) ↔ Tendsto k l atTop := by
  constructor
  · intro htop
    rw [Filter.tendsto_atTop]
    intro b
    have hev := htop.eventually (Ioi_mem_nhds (EReal.coe_lt_top b))
    filter_upwards [hev] with x hx
    exact (EReal.coe_lt_coe_iff.mp hx).le
  · intro htop
    rw [EReal.nhds_top']
    refine tendsto_iInf.mpr fun a ↦ tendsto_principal.mpr ?_
    filter_upwards [(Filter.tendsto_atTop.mp htop) (a + 1)] with x hx
    exact EReal.coe_lt_coe_iff.mpr (by linarith)

/-- Extended-real characterization of Cornea's controlled convergence $h \xrightarrow{k} f$:
$k \ge 0$ on $D$, and for every $A \subseteq D$ and $y \in \mathrm{frontier}\,D \cap
\mathrm{closure}\,A$:
1. if $\limsup_{A \ni x \to y} (k(x) : \mathrm{EReal}) < \top$, then $f(y) \in \mathbb{R}$ and
   $\lim_{A \ni x \to y} h(x) = f(y)$;
2. if $\lim_{A \ni x \to y} (k(x) : \mathrm{EReal}) = \top$, then
   $\lim_{A \ni x \to y} \frac{h(x)}{1 + k(x)} = 0$. -/
theorem tendstoControlled_limsup_characterization {X : Type*} [TopologicalSpace X]
    {D : Set X} {h k : X → ℝ} {f : X → EReal} :
    Filter.TendstoControlled D h k f ↔
      (∀ x ∈ D, 0 ≤ k x) ∧
        ∀ A : Set X, A ⊆ D → ∀ y ∈ frontier D ∩ closure A,
          (Filter.limsup (fun x ↦ (k x : EReal)) (𝓝[A] y) < ⊤ →
            f y ≠ ⊥ ∧ f y ≠ ⊤ ∧ Tendsto h (𝓝[A] y) (𝓝 (f y).toReal)) ∧
          (Tendsto (fun x ↦ (k x : EReal)) (𝓝[A] y) (𝓝 (⊤ : EReal)) →
            Tendsto (fun x ↦ h x / (1 + k x)) (𝓝[A] y) (𝓝 0)) := by
  rw [Filter.tendstoControlled_iff]
  refine and_congr_right fun hk ↦ forall₂_congr fun A hAD ↦ forall₂_congr fun y hy ↦ ?_
  rw [Filter.eventually_le_iff_limsup_lt_top hAD hy.2 hk, tendsto_ereal_coe_top_iff]

private lemma exists_strictMono_bddAbove_of_not_tendsto_atTop {a : ℕ → ℝ}
    (h : ¬ Tendsto a atTop atTop) :
    ∃ (M : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ j, a (φ j) ≤ M := by
  rw [Filter.tendsto_atTop] at h
  push Not at h
  obtain ⟨M, hM⟩ := h
  obtain ⟨φ, hφ_mono, hφM⟩ := extraction_of_frequently_atTop (hM.mono fun _ hn ↦ hn.le)
  exact ⟨M, φ, hφ_mono, hφM⟩

private lemma tendsto_sub_div_one_add_of_tendstoControlled {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [T1Space X] {D : Set X} {h k f : X → ℝ}
    (hc : Filter.TendstoControlled D h k (fun y ↦ (f y : EReal)))
    {y : X} (hy : y ∈ frontier D) :
    Tendsto (fun x ↦ (h x - f y) / (1 + k x)) (𝓝[D] y) (𝓝 0) := by
  rw [tendsto_iff_seq_tendsto]
  intro x hxlim
  by_contra hnot
  obtain ⟨s, hs0, hs_freq⟩ :
      ∃ ε > 0, ∃ᶠ n in atTop, ε ≤ |(h (x n) - f y) / (1 + k (x n))| := by
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    refine ⟨ε, hε, frequently_atTop.mpr fun N ↦ ?_⟩
    obtain ⟨n, hnN, hdist⟩ := hfreq N
    rw [Function.comp_apply, Real.dist_eq, sub_zero] at hdist
    exact ⟨n, hnN, hdist⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hxlim.eventually self_mem_nhdsWithin)
  obtain ⟨ψ, hψ_mono, hψ_ge⟩ := extraction_of_frequently_atTop hs_freq
  let z : ℕ → X := fun j ↦ x (ψ (j + N₀))
  have hzD : ∀ j, z j ∈ D := fun j ↦
    hN₀ (ψ (j + N₀)) ((Nat.le_add_left N₀ j).trans (hψ_mono.id_le _))
  have hz_tend : Tendsto z atTop (𝓝 y) :=
    (tendsto_nhdsWithin_iff.mp hxlim).1.comp
      (hψ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat N₀))
  have hz_err : ∀ j, s ≤ |(h (z j) - f y) / (1 + k (z j))| := fun j ↦ hψ_ge (j + N₀)
  by_cases hktop : Tendsto (fun j ↦ k (z j)) atTop atTop
  · obtain ⟨N₁, hN₁⟩ :=
      eventually_atTop.mp ((Filter.tendsto_atTop.mp hktop) (k y + 1))
    let z' : ℕ → X := fun j ↦ z (j + N₁)
    have hz'D : ∀ j, z' j ∈ D := fun j ↦ hzD (j + N₁)
    have hz'_ne : ∀ j, z' j ≠ y := by
      intro j hj
      have hk_ge := hN₁ (j + N₁) (Nat.le_add_left N₁ j)
      change k (z' j) ≥ k y + 1 at hk_ge
      rw [hj] at hk_ge
      linarith
    have hz'_tend : Tendsto z' atTop (𝓝 y) := hz_tend.comp (tendsto_add_atTop_nat N₁)
    have hktop' : Tendsto (fun j ↦ k (z' j)) atTop atTop :=
      hktop.comp (tendsto_add_atTop_nat N₁)
    have hB_sub : range z' ⊆ D := range_subset_iff.mpr hz'D
    have hyB : y ∈ frontier D ∩ closure (range z') :=
      ⟨hy, mem_closure_of_tendsto hz'_tend (Eventually.of_forall fun j ↦ mem_range_self j)⟩
    have hk_range : Tendsto k (𝓝[range z'] y) atTop := by
      rw [Filter.tendsto_atTop]
      intro L
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((Filter.tendsto_atTop.mp hktop') L)
      let F : Set X := z' '' Set.Iio N
      have hF_closed : IsClosed F := ((Set.finite_Iio N).image z').isClosed
      have hy_notF : y ∉ F := by
        rintro ⟨n, -, hn⟩
        exact hz'_ne n hn
      refine mem_nhdsWithin.mpr ⟨Fᶜ, hF_closed.isOpen_compl, hy_notF, ?_⟩
      rintro q ⟨hqF, n, rfl⟩
      have hnN : N ≤ n := by
        by_contra hlt
        exact hqF ⟨n, not_le.mp hlt, rfl⟩
      exact hN n hnN
    have hdivB := hc.tendsto_div_of_atTop hB_sub hyB hk_range
    have hz'_nhds : Tendsto z' atTop (𝓝[range z'] y) :=
      tendsto_nhdsWithin_iff.mpr ⟨hz'_tend, Eventually.of_forall fun j ↦ mem_range_self j⟩
    have h1 : Tendsto (fun j ↦ h (z' j) / (1 + k (z' j))) atTop (𝓝 0) := hdivB.comp hz'_nhds
    have h2 : Tendsto (fun j ↦ f y / (1 + k (z' j))) atTop (𝓝 0) := by
      have h1k : Tendsto (fun j ↦ 1 + k (z' j)) atTop atTop :=
        tendsto_const_nhds.add_atTop hktop'
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1k)
    have hdiff : Tendsto (fun j ↦ (h (z' j) - f y) / (1 + k (z' j))) atTop (𝓝 0) := by
      have hsub := h1.sub h2
      rw [sub_zero] at hsub
      exact hsub.congr fun j ↦ (sub_div _ _ _).symm
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hdiff) s hs0
    have hlt := hJ J le_rfl
    rw [Real.dist_eq, sub_zero] at hlt
    exact (hlt.not_ge (hz_err (J + N₁))).elim
  · obtain ⟨M, φ, hφ_mono, hφM⟩ := exists_strictMono_bddAbove_of_not_tendsto_atTop hktop
    let w : ℕ → X := fun j ↦ z (φ j)
    have hwD : ∀ j, w j ∈ D := fun j ↦ hzD (φ j)
    have hw_tend : Tendsto w atTop (𝓝 y) := hz_tend.comp hφ_mono.tendsto_atTop
    have hB_sub : range w ⊆ D := range_subset_iff.mpr hwD
    have hyB : y ∈ frontier D ∩ closure (range w) :=
      ⟨hy, mem_closure_of_tendsto hw_tend (Eventually.of_forall fun j ↦ mem_range_self j)⟩
    have hbddB : ∃ M : ℝ, ∀ᶠ q in 𝓝[range w] y, k q ≤ M :=
      ⟨M, eventually_mem_nhdsWithin.mono fun _ ⟨j, hj⟩ ↦ hj ▸ hφM j⟩
    have hlimB := (hc.tendsto_of_bddAbove hB_sub hyB hbddB).2.2
    rw [EReal.toReal_coe] at hlimB
    have hw_nhds : Tendsto w atTop (𝓝[range w] y) :=
      tendsto_nhdsWithin_iff.mpr ⟨hw_tend, Eventually.of_forall fun j ↦ mem_range_self j⟩
    have hhw : Tendsto (fun j ↦ h (w j)) atTop (𝓝 (f y)) := hlimB.comp hw_nhds
    have hsub0 : Tendsto (fun j ↦ |h (w j) - f y|) atTop (𝓝 0) := by
      simpa using (hhw.sub_const (f y)).abs
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hsub0) s hs0
    have hlt := hJ J le_rfl
    rw [Real.dist_eq, sub_zero, abs_abs] at hlt
    have hk0 : 0 ≤ k (w J) := hc.control_nonneg (w J) (hwD J)
    have h1k_pos : 0 < 1 + k (w J) := by linarith
    have hdiv_le : |(h (w J) - f y) / (1 + k (w J))| ≤ |h (w J) - f y| := by
      rw [abs_div, abs_of_pos h1k_pos]
      exact div_le_self (abs_nonneg _) (by linarith)
    exact ((hdiv_le.trans_lt hlt).not_ge (hz_err (φ J))).elim

/-- Linearity of controlled boundary convergence on subsets $D \subseteq \mathbb{R}^d$: if
$h_i \xrightarrow{k_i} f_i$ for real-valued boundary functions $f_1, f_2$ ($i = 1, 2$) and
$\alpha \in \mathbb{R}$, then $h_1 + \alpha h_2 \xrightarrow{k_1 + k_2} f_1 + \alpha f_2$. -/
theorem remark_2_1_iv_linear_combination {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {h₁ h₂ k₁ k₂ f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ} (α : ℝ)
    (hc₁ : Filter.TendstoControlled D h₁ k₁ (fun y ↦ (f₁ y : EReal)))
    (hc₂ : Filter.TendstoControlled D h₂ k₂ (fun y ↦ (f₂ y : EReal))) :
    Filter.TendstoControlled D (fun x ↦ h₁ x + α * h₂ x) (fun x ↦ k₁ x + k₂ x)
      (fun y ↦ ((f₁ y + α * f₂ y : ℝ) : EReal)) := by
  rw [Filter.tendstoControlled_iff]
  refine ⟨fun x hx ↦ add_nonneg (hc₁.control_nonneg x hx) (hc₂.control_nonneg x hx),
    fun A hAD y hy ↦ ?_⟩
  constructor
  · rintro ⟨M, hM⟩
    have hM₁ : ∀ᶠ x in 𝓝[A] y, k₁ x ≤ M := by
      filter_upwards [hM, self_mem_nhdsWithin] with x hx hxA
      linarith [hc₂.control_nonneg x (hAD hxA)]
    have hM₂ : ∀ᶠ x in 𝓝[A] y, k₂ x ≤ M := by
      filter_upwards [hM, self_mem_nhdsWithin] with x hx hxA
      linarith [hc₁.control_nonneg x (hAD hxA)]
    have hlim₁ : Tendsto h₁ (𝓝[A] y) (𝓝 (f₁ y)) := by
      simpa using (hc₁.tendsto_of_bddAbove hAD hy ⟨M, hM₁⟩).2.2
    have hlim₂ : Tendsto h₂ (𝓝[A] y) (𝓝 (f₂ y)) := by
      simpa using (hc₂.tendsto_of_bddAbove hAD hy ⟨M, hM₂⟩).2.2
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
    rw [EReal.toReal_coe]
    exact hlim₁.add (hlim₂.const_mul α)
  · intro htop
    have hr₁ := (tendsto_sub_div_one_add_of_tendstoControlled hc₁ hy.1).mono_left
      (nhdsWithin_mono y hAD)
    have hr₂ := (tendsto_sub_div_one_add_of_tendstoControlled hc₂ hy.1).mono_left
      (nhdsWithin_mono y hAD)
    have hr₁_norm : Tendsto (fun x ↦ ‖(h₁ x - f₁ y) / (1 + k₁ x)‖) (𝓝[A] y) (𝓝 0) := by
      simpa only [norm_zero] using hr₁.norm
    have hr₂_norm : Tendsto (fun x ↦ ‖(h₂ x - f₂ y) / (1 + k₂ x)‖) (𝓝[A] y) (𝓝 0) := by
      simpa only [norm_zero] using hr₂.norm
    have ht₁ : Tendsto (fun x ↦ (h₁ x - f₁ y) / (1 + k₁ x) *
        ((1 + k₁ x) / (1 + (k₁ x + k₂ x)))) (𝓝[A] y) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hr₁_norm
      filter_upwards [self_mem_nhdsWithin] with x hxA
      have hk1 : 0 ≤ k₁ x := hc₁.control_nonneg x (hAD hxA)
      have hk2 : 0 ≤ k₂ x := hc₂.control_nonneg x (hAD hxA)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have hfrac : |(1 + k₁ x) / (1 + (k₁ x + k₂ x))| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
        exact div_le_one_of_le₀ (by linarith) (by linarith)
      exact mul_le_of_le_one_right (abs_nonneg _) hfrac
    have ht₂ : Tendsto (fun x ↦ α * ((h₂ x - f₂ y) / (1 + k₂ x) *
        ((1 + k₂ x) / (1 + (k₁ x + k₂ x))))) (𝓝[A] y) (𝓝 0) := by
      have hinner : Tendsto (fun x ↦ (h₂ x - f₂ y) / (1 + k₂ x) *
          ((1 + k₂ x) / (1 + (k₁ x + k₂ x)))) (𝓝[A] y) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ hr₂_norm
        filter_upwards [self_mem_nhdsWithin] with x hxA
        have hk1 : 0 ≤ k₁ x := hc₁.control_nonneg x (hAD hxA)
        have hk2 : 0 ≤ k₂ x := hc₂.control_nonneg x (hAD hxA)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        have hfrac : |(1 + k₂ x) / (1 + (k₁ x + k₂ x))| ≤ 1 := by
          rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
          exact div_le_one_of_le₀ (by linarith) (by linarith)
        exact mul_le_of_le_one_right (abs_nonneg _) hfrac
      simpa using hinner.const_mul α
    have ht₃ : Tendsto (fun x ↦ (f₁ y + α * f₂ y) / (1 + (k₁ x + k₂ x))) (𝓝[A] y) (𝓝 0) := by
      have h1k : Tendsto (fun x ↦ 1 + (k₁ x + k₂ x)) (𝓝[A] y) atTop :=
        tendsto_const_nhds.add_atTop htop
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1k)
    have hsum : Tendsto (fun x ↦
        (h₁ x - f₁ y) / (1 + k₁ x) * ((1 + k₁ x) / (1 + (k₁ x + k₂ x))) +
        α * ((h₂ x - f₂ y) / (1 + k₂ x) * ((1 + k₂ x) / (1 + (k₁ x + k₂ x)))) +
        (f₁ y + α * f₂ y) / (1 + (k₁ x + k₂ x))) (𝓝[A] y) (𝓝 0) := by
      simpa using (ht₁.add ht₂).add ht₃
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hxA
    have hk1 : 0 ≤ k₁ x := hc₁.control_nonneg x (hAD hxA)
    have hk2 : 0 ≤ k₂ x := hc₂.control_nonneg x (hAD hxA)
    have hd1 : 1 + k₁ x ≠ 0 := by linarith
    have hd2 : 1 + k₂ x ≠ 0 := by linarith
    have hd12 : 1 + (k₁ x + k₂ x) ≠ 0 := by linarith
    field_simp [hd1, hd2, hd12]
    ring

/-! ### 3. Classical and Weak Semilinear Dirichlet Solution Concepts -/

/-- Classical solution $u \in C(D)$ of the semilinear Dirichlet problem
$\frac{1}{2}\Delta u(x) - F(x, u(x)) = 0$ on $D$ with pointwise boundary limit
$\lim_{D \ni x \to y} u(x) = \phi(y)$ for all $y \in \mathrm{frontier}\,D$. -/
def IsClassicalNonlinearDirichletSol {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ϕ u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn u D ∧
    (∀ x ∈ D, (1 / 2 : ℝ) * Δ u x - F x (u x) = 0) ∧
    ∀ y ∈ frontier D, Tendsto u (𝓝[D] y) (𝓝 (ϕ y))

/-- Explicit definitional unfolding of `IsClassicalNonlinearDirichletSol`. -/
theorem isClassicalNonlinearDirichletSol_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ϕ u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClassicalNonlinearDirichletSol D F ϕ u =
      (ContinuousOn u D ∧
        (∀ x ∈ D, (1 / 2 : ℝ) * Δ u x - F x (u x) = 0) ∧
        ∀ y ∈ frontier D, Tendsto u (𝓝[D] y) (𝓝 (ϕ y))) := rfl

/-- Logical characterization of `IsClassicalNonlinearDirichletSol`. -/
@[simp, grind =]
theorem isClassicalNonlinearDirichletSol_iff {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ϕ u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalNonlinearDirichletSol D F ϕ u ↔
      ContinuousOn u D ∧
        (∀ x ∈ D, (1 / 2 : ℝ) * Δ u x - F x (u x) = 0) ∧
        ∀ y ∈ frontier D, Tendsto u (𝓝[D] y) (𝓝 (ϕ y)) := Iff.rfl

/-- Necessary boundary continuity for classical semilinear Dirichlet solutions: if the semilinear
Dirichlet problem on $D$ with boundary data $\phi$ admits a classical solution $u$, then $\phi$ is
continuous on $\mathrm{frontier}\,D$. -/
theorem prop_2_2_continuousOn_frontier {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ϕ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsClassicalNonlinearDirichletSol D F ϕ u) :
    ContinuousOn ϕ (frontier D) :=
  Filter.continuousOn_frontier_of_tendsto_nhdsWithin hsol.2.2

/-- Non-existence of classical semilinear Dirichlet solutions for discontinuous boundary data: if
$\phi$ is not continuous on $\mathrm{frontier}\,D$, then no function $u$ satisfies
`IsClassicalNonlinearDirichletSol D F ϕ u`. -/
theorem not_exists_classicalNonlinearDirichletSol_of_not_continuousOn {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hdisc : ¬ ContinuousOn ϕ (frontier D)) :
    ¬ ∃ u, IsClassicalNonlinearDirichletSol D F ϕ u := by
  rintro ⟨u, hu⟩
  exact hdisc (prop_2_2_continuousOn_frontier hu)

/-- Weak solution $u \in C(D)$ to the semilinear Dirichlet problem associated with
$\frac{1}{2}\Delta u - F(\cdot, u) = 0$ on an open set $D \subseteq \mathbb{R}^d$ and boundary
datum $\phi$, attaining $\phi$ at $\mathrm{frontier}\,D$ in the sense of Cornea's controlled
convergence under a superharmonic control function $k$ on $D$. -/
def IsWeakNonlinearDirichletSol {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ϕ u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsOpen D ∧ ContinuousOn u D ∧ LocallyIntegrableOn u D volume ∧
    LocallyIntegrableOn (fun x ↦ F x (u x)) D volume ∧
    (∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
        (1 / 2 : ℝ) * (∫ x in D, u x * Δ ψ x) - ∫ x in D, F x (u x) * ψ x = 0) ∧
    ∃ k : EuclideanSpace ℝ (Fin d) → ℝ,
      InnerProductSpace.IsSuperharmonicOn k D ∧
        Filter.TendstoControlled D u k (fun y ↦ (ϕ y : EReal))

/-- Explicit definitional unfolding of `IsWeakNonlinearDirichletSol`. -/
theorem isWeakNonlinearDirichletSol_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ϕ u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsWeakNonlinearDirichletSol D F ϕ u =
      (IsOpen D ∧ ContinuousOn u D ∧ LocallyIntegrableOn u D volume ∧
        LocallyIntegrableOn (fun x ↦ F x (u x)) D volume ∧
        (∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
            (1 / 2 : ℝ) * (∫ x in D, u x * Δ ψ x) - ∫ x in D, F x (u x) * ψ x = 0) ∧
        ∃ k : EuclideanSpace ℝ (Fin d) → ℝ,
          InnerProductSpace.IsSuperharmonicOn k D ∧
            Filter.TendstoControlled D u k (fun y ↦ (ϕ y : EReal))) := rfl

/-- Logical characterization of `IsWeakNonlinearDirichletSol`. -/
@[simp, grind =]
theorem isWeakNonlinearDirichletSol_iff {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ϕ u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsWeakNonlinearDirichletSol D F ϕ u ↔
      IsOpen D ∧ ContinuousOn u D ∧ LocallyIntegrableOn u D volume ∧
        LocallyIntegrableOn (fun x ↦ F x (u x)) D volume ∧
        (∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
            (1 / 2 : ℝ) * (∫ x in D, u x * Δ ψ x) - ∫ x in D, F x (u x) * ψ x = 0) ∧
        ∃ k : EuclideanSpace ℝ (Fin d) → ℝ,
          InnerProductSpace.IsSuperharmonicOn k D ∧
            Filter.TendstoControlled D u k (fun y ↦ (ϕ y : EReal)) := Iff.rfl

/-- Bridge between weak semilinear Dirichlet solutions and weak steady Schrödinger solutions: when
$u(x) \neq 0$ for all $x \in D$, `IsWeakNonlinearDirichletSol D F ϕ u` is equivalent to continuity
of $u$ on $D$, `ProbabilityTheory.IsWeakSchrodingerOn D (fun x ↦ -F x (u x) / u x) u`, and
superharmonic-controlled boundary convergence to $\phi$. -/
theorem isWeakNonlinearDirichletSol_iff_isWeakSchrodingerOn_div {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ϕ u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_ne : ∀ x ∈ D, u x ≠ 0) :
    IsWeakNonlinearDirichletSol D F ϕ u ↔
      ContinuousOn u D ∧
        ProbabilityTheory.IsWeakSchrodingerOn D (fun x ↦ -F x (u x) / u x) u ∧
        ∃ k : EuclideanSpace ℝ (Fin d) → ℝ,
          InnerProductSpace.IsSuperharmonicOn k D ∧
            Filter.TendstoControlled D u k (fun y ↦ (ϕ y : EReal)) := by
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -F x (u x) / u x
  have hqu_eq : ∀ x ∈ D, (q * u) x = -F x (u x) := fun x hx ↦ by
    dsimp only [q, Pi.mul_apply]
    exact div_mul_cancel₀ (-F x (u x)) (hu_ne x hx)
  constructor
  · rintro ⟨hD, huc, hu_loc, hF_loc, hpde, hctrl⟩
    refine ⟨huc, ?_, hctrl⟩
    rw [ProbabilityTheory.isWeakSchrodingerOn_iff]
    refine ⟨hD, hu_loc, ?_, fun ψ hψ hsupp hsub ↦ ?_⟩
    · refine hF_loc.neg.congr ?_
      filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
      exact (hqu_eq x hx).symm
    · have h_int : (∫ x in D, q x * u x * ψ x) = -∫ x in D, F x (u x) * ψ x := by
        rw [← integral_neg]
        refine setIntegral_congr_fun hD.measurableSet fun x hx ↦ ?_
        have h1 : q x * u x = -F x (u x) := hqu_eq x hx
        rw [h1, neg_mul]
      rw [h_int, ← sub_eq_add_neg]
      exact hpde ψ hψ hsupp hsub
  · rintro ⟨huc, hsch, hctrl⟩
    rw [ProbabilityTheory.isWeakSchrodingerOn_iff] at hsch
    obtain ⟨hD, hu_loc, hqu_loc, hpde⟩ := hsch
    refine ⟨hD, huc, hu_loc, ?_, fun ψ hψ hsupp hsub ↦ ?_, hctrl⟩
    · refine hqu_loc.neg.congr ?_
      filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
      dsimp only [Pi.neg_apply, Pi.mul_apply, q]
      rw [div_mul_cancel₀ (-F x (u x)) (hu_ne x hx), neg_neg]
    · have h_int : (∫ x in D, q x * u x * ψ x) = -∫ x in D, F x (u x) * ψ x := by
        rw [← integral_neg]
        refine setIntegral_congr_fun hD.measurableSet fun x hx ↦ ?_
        have h1 : q x * u x = -F x (u x) := hqu_eq x hx
        rw [h1, neg_mul]
      have h0 := hpde ψ hψ hsupp hsub
      rw [h_int, ← sub_eq_add_neg] at h0
      exact h0

/-- Every $C^2(D)$ classical solution of the semilinear Dirichlet problem on an open set $D$ with
$F(\cdot, u(\cdot)) \in L^1_{\mathrm{loc}}(D)$ is also a weak solution (with zero superharmonic
control). -/
theorem isWeakNonlinearDirichletSol_of_classical {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ϕ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u D)
    (hF_loc : LocallyIntegrableOn (fun x ↦ F x (u x)) D volume)
    (hsol : IsClassicalNonlinearDirichletSol D F ϕ u) :
    IsWeakNonlinearDirichletSol D F ϕ u := by
  refine ⟨hD, hsol.1, hsol.1.locallyIntegrableOn hD.measurableSet, hF_loc,
    fun ψ hψ hsupp hsub ↦ ?_,
    0, InnerProductSpace.isSuperharmonicOn_zero hD,
    Filter.tendstoControlled_zero_control_iff.mpr hsol.2.2⟩
  let φ : 𝓓(⟨D, hD⟩, ℝ) := ⟨ψ, hψ, hsupp, hsub⟩
  have hφ : (φ : EuclideanSpace ℝ (Fin d) → ℝ) = ψ := rfl
  have huΩ : ContDiffOn ℝ 2 u (⟨D, hD⟩ : Opens (EuclideanSpace ℝ (Fin d))) := hu_c2
  have hgreen := huΩ.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
  rw [hφ] at hgreen
  have hΔ_sub : tsupport (Δ ψ) ⊆ D := (TauCeti.tsupport_laplacian_subset ψ).trans hsub
  have hLHS : (∫ x in D, u x * Δ ψ x) = ∫ x, Δ ψ x • u x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxD ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hxK ↦ hxD (hΔ_sub hxK), mul_zero]]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  have hRHS : (∫ x, ψ x • Δ u x) = ∫ x in D, Δ u x * ψ x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxD ↦ by
      rw [← hφ]; simp [φ.zero_on_compl hxD]]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  have hint_compact {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : LocallyIntegrableOn g D volume) :
      IntegrableOn (fun x ↦ g x * ψ x) D volume := by
    have hg_K : IntegrableOn g (tsupport ψ) volume := hg.integrableOn_compact_subset hsub hsupp
    obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuousOn hψ.continuous.continuousOn
    have hdom : Integrable (fun x ↦ (tsupport ψ).indicator (fun y ↦ C * ‖g y‖) x) volume :=
      (integrable_indicator_iff (isClosed_tsupport ψ).measurableSet).mpr (hg_K.norm.const_mul C)
    have hasm_K : AEStronglyMeasurable (fun x ↦ g x * ψ x) (volume.restrict (tsupport ψ)) :=
      hg_K.aestronglyMeasurable.mul hψ.continuous.aestronglyMeasurable.restrict
    have hasm : AEStronglyMeasurable (fun x ↦ g x * ψ x) volume := by
      have hind : (tsupport ψ).indicator (fun x ↦ g x * ψ x) = fun x ↦ g x * ψ x := by
        ext x
        by_cases hx : x ∈ tsupport ψ
        · exact indicator_of_mem hx _
        · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, mul_zero]
      rw [← hind]
      exact (aestronglyMeasurable_indicator_iff (isClosed_tsupport ψ).measurableSet).mpr hasm_K
    refine (hdom.mono' hasm (ae_of_all _ fun x ↦ ?_)).integrableOn
    by_cases hx : x ∈ tsupport ψ
    · rw [indicator_of_mem hx, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, mul_zero, norm_zero]
  have hΔu_int := hint_compact ((hu_c2.continuousOn_laplacian hD).locallyIntegrableOn
    hD.measurableSet)
  have hFu_int := hint_compact hF_loc
  rw [hLHS, hgreen, hRHS, ← integral_const_mul, ← integral_sub (hΔu_int.const_mul (1 / 2)) hFu_int]
  have hdiff : (∫ x in D, (1 / 2 : ℝ) * (Δ u x * ψ x) - F x (u x) * ψ x) =
      ∫ x in D, ((1 / 2 : ℝ) * Δ u x - F x (u x)) * ψ x :=
    setIntegral_congr_fun hD.measurableSet fun x _ ↦ by ring
  rw [hdiff]
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hsol.2.1 x hx, zero_mul]

/-! ### 4. Linear Classical and Controlled Dirichlet Problem -/

/-- Classical solution $h$ on $D \subseteq \mathbb{R}^d$ to the linear harmonic Dirichlet problem
with boundary data $f \colon \mathbb{R}^d \to \mathbb{R}$: $h$ is harmonic on $D$ and attains the
pointwise limit $\lim_{D \ni x \to y} h(x) = f(y)$ at every $y \in \mathrm{frontier}\,D$. -/
def IsClassicalDirichletSol {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f h : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  HarmonicOnNhd h D ∧ ∀ y ∈ frontier D, Tendsto h (𝓝[D] y) (𝓝 (f y))

/-- Explicit definitional unfolding of `IsClassicalDirichletSol`. -/
theorem isClassicalDirichletSol_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f h : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClassicalDirichletSol D f h =
      (HarmonicOnNhd h D ∧ ∀ y ∈ frontier D, Tendsto h (𝓝[D] y) (𝓝 (f y))) := rfl

/-- Logical characterization of `IsClassicalDirichletSol`. -/
@[simp, grind =]
theorem isClassicalDirichletSol_iff {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {f h : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalDirichletSol D f h ↔
      HarmonicOnNhd h D ∧ ∀ y ∈ frontier D, Tendsto h (𝓝[D] y) (𝓝 (f y)) := Iff.rfl

/-- Solvability of the classical harmonic Dirichlet problem on $D \subseteq \mathbb{R}^d$ for all
continuous boundary data $f \in C(\partial D)$. -/
def IsClassicalDirichletSolvable {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn f (frontier D) →
    ∃ h, IsClassicalDirichletSol D f h

/-- Explicit definitional unfolding of `IsClassicalDirichletSolvable`. -/
theorem isClassicalDirichletSolvable_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) :
    IsClassicalDirichletSolvable D =
      (∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn f (frontier D) →
        ∃ h, IsClassicalDirichletSol D f h) := rfl

/-- Logical characterization of `IsClassicalDirichletSolvable`. -/
@[simp, grind =]
theorem isClassicalDirichletSolvable_iff {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} :
    IsClassicalDirichletSolvable D ↔
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn f (frontier D) →
        ∃ h, IsClassicalDirichletSol D f h := Iff.rfl

/-- Perron–Wiener–Brelot regularity characterization: on a bounded open set $D \subseteq
\mathbb{R}^d$, the classical Dirichlet problem is solvable for every continuous boundary datum on
$\mathrm{frontier}\,D$ if and only if every boundary point of $D$ admits a barrier. -/
theorem isClassicalDirichletSolvable_iff_forall_exists_isBarrier {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D) :
    IsClassicalDirichletSolvable D ↔ ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w := by
  rw [TauCeti.forall_mem_frontier_exists_isBarrier_iff hD hbdd, isClassicalDirichletSolvable_iff]
  constructor
  · intro hsolv g hg
    classical
    obtain ⟨h, hh_harm, hh_lim⟩ := hsolv g hg
    let u : EuclideanSpace ℝ (Fin d) → ℝ := D.piecewise h g
    have hu_eq_D : EqOn u h D := fun x hx ↦ Set.piecewise_eq_of_mem _ _ _ hx
    have hu_eq_fr : EqOn u g (frontier D) := fun y hy ↦
      Set.piecewise_eq_of_notMem _ _ _ ((hD.frontier_eq ▸ hy).2)
    have hu_harm : HarmonicOnNhd u D := fun x hx ↦
      (harmonicAt_congr_nhds (Filter.mem_of_superset (hD.mem_nhds hx) fun _ hy ↦
        hu_eq_D hy)).mpr (hh_harm x hx)
    refine ⟨u, hu_harm, fun x hx_cl ↦ ?_, hu_eq_fr⟩
    by_cases hxD : x ∈ D
    · have hcont_h : ContinuousAt h x := hh_harm.continuousOn.continuousAt (hD.mem_nhds hxD)
      have hcongr : h =ᶠ[𝓝 x] u :=
        Filter.mem_of_superset (hD.mem_nhds hxD) fun _ hy ↦ (hu_eq_D hy).symm
      exact (hcont_h.congr hcongr).continuousWithinAt
    · have hx_fr : x ∈ frontier D := hD.frontier_eq.symm ▸ ⟨hx_cl, hxD⟩
      change Tendsto u (𝓝[closure D] x) (𝓝 (u x))
      rw [hu_eq_fr hx_fr, closure_eq_self_union_frontier, nhdsWithin_union, tendsto_sup]
      refine ⟨?_, ?_⟩
      · exact (hh_lim x hx_fr).congr'
          (Filter.mem_of_superset self_mem_nhdsWithin fun _ hy ↦ (hu_eq_D hy).symm)
      · exact (hg x hx_fr).tendsto.congr'
          (Filter.mem_of_superset self_mem_nhdsWithin fun _ hy ↦ (hu_eq_fr hy).symm)
  · intro hcl f hf
    obtain ⟨u, hu_harm, hu_cont, hu_eq⟩ := hcl f hf
    refine ⟨u, hu_harm, fun y hy ↦ ?_⟩
    rw [← hu_eq hy]
    exact (hu_cont y (frontier_subset_closure hy)).tendsto.mono_left
      (nhdsWithin_mono y subset_closure)

/-- Euclidean balls $B(c, R) \subset \mathbb{R}^d$ ($d \ge 3$, $R > 0$) satisfy
`IsClassicalDirichletSolvable`. -/
theorem isClassicalDirichletSolvable_ball {d : ℕ} (hd : 3 ≤ d)
    {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R) :
    IsClassicalDirichletSolvable (ball c R) :=
  (isClassicalDirichletSolvable_iff_forall_exists_isBarrier isOpen_ball isBounded_ball).mpr
    (ProbabilityTheory.isBarrier_ball hd hR)

/-- Solution $h$ on $D \subseteq \mathbb{R}^d$ to the linear harmonic Dirichlet problem based on
controlled convergence with extended-real boundary data $f \colon \mathbb{R}^d \to \mathrm{EReal}$:
$h$ is harmonic on $D$ and $h \xrightarrow{k} f$ for some superharmonic control $k$ on $D$. -/
def IsControlledDirichletSol {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EReal) (h : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  HarmonicOnNhd h D ∧
    ∃ k : EuclideanSpace ℝ (Fin d) → ℝ,
      InnerProductSpace.IsSuperharmonicOn k D ∧ Filter.TendstoControlled D h k f

/-- Explicit definitional unfolding of `IsControlledDirichletSol`. -/
theorem isControlledDirichletSol_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EReal) (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsControlledDirichletSol D f h =
      (HarmonicOnNhd h D ∧
        ∃ k : EuclideanSpace ℝ (Fin d) → ℝ,
          InnerProductSpace.IsSuperharmonicOn k D ∧ Filter.TendstoControlled D h k f) := rfl

/-- Logical characterization of `IsControlledDirichletSol`. -/
@[simp, grind =]
theorem isControlledDirichletSol_iff {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EReal} {h : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsControlledDirichletSol D f h ↔
      HarmonicOnNhd h D ∧
        ∃ k : EuclideanSpace ℝ (Fin d) → ℝ,
          InnerProductSpace.IsSuperharmonicOn k D ∧ Filter.TendstoControlled D h k f := Iff.rfl

/-- Resolutive extended-real boundary data $f \colon \mathbb{R}^d \to \mathrm{EReal}$ on
$D \subseteq \mathbb{R}^d$ for the Dirichlet problem based on controlled convergence. -/
def IsResolutiveBoundaryData {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EReal) : Prop :=
  InnerProductSpace.IsResolutiveControlled D f

/-- Explicit definitional unfolding of `IsResolutiveBoundaryData`. -/
theorem isResolutiveBoundaryData_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EReal) :
    IsResolutiveBoundaryData D f = InnerProductSpace.IsResolutiveControlled D f := rfl

/-- Logical characterization of `IsResolutiveBoundaryData`. -/
@[simp, grind =]
theorem isResolutiveBoundaryData_iff {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EReal} :
    IsResolutiveBoundaryData D f ↔ InnerProductSpace.IsResolutiveControlled D f := Iff.rfl

/-- `IsResolutiveBoundaryData D f` holds if and only if there exists a controlled harmonic Dirichlet
solution `IsControlledDirichletSol D f h`. -/
theorem isResolutiveBoundaryData_iff_exists_isControlledDirichletSol {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → EReal} :
    IsResolutiveBoundaryData D f ↔ ∃ h, IsControlledDirichletSol D f h := by
  rw [isResolutiveBoundaryData_iff, InnerProductSpace.isResolutiveControlled_iff]
  exact ⟨fun ⟨h, k, hh, hk, htc⟩ ↦ ⟨h, hh, k, hk, htc⟩,
    fun ⟨h, hh, k, hk, htc⟩ ↦ ⟨h, k, hh, hk, htc⟩⟩

/-- Equivalence between classical harmonic Dirichlet solutions and controlled convergence under a
bounded nonnegative control function: a harmonic function $h$ on $D$ solves the classical Dirichlet
problem with real-valued boundary data $f$ if and only if $h \xrightarrow{k} f$ for some bounded
nonnegative function $k$ on $D$. -/
theorem remark_2_3_ii_classical_iff_bdd_control {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {f h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : HarmonicOnNhd h D) :
    IsClassicalDirichletSol D f h ↔
      ∃ k : EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ x ∈ D, 0 ≤ k x) ∧ BddAbove (k '' D) ∧
          Filter.TendstoControlled D h k (fun y ↦ (f y : EReal)) := by
  rw [isClassicalDirichletSol_iff]
  constructor
  · rintro ⟨-, hlim⟩
    exact ⟨0, fun _ _ ↦ le_rfl, ⟨0, forall_mem_image.mpr fun _ _ ↦ le_rfl⟩,
      Filter.tendstoControlled_zero_control_iff.mpr hlim⟩
  · rintro ⟨k, hk0, ⟨M, hM⟩, htc⟩
    exact ⟨hh, (Filter.tendstoControlled_iff_tendsto_nhdsWithin_of_bddAbove hk0
      ⟨M, forall_mem_image.mp hM⟩).mp htc⟩

/-- Superharmonic-control formulation of the bounded-control classical Dirichlet equivalence on an
open set $D \subseteq \mathbb{R}^d$. -/
theorem remark_2_3_ii_classical_iff_bdd_superharmonic_control {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : HarmonicOnNhd h D) :
    IsClassicalDirichletSol D f h ↔
      ∃ k : EuclideanSpace ℝ (Fin d) → ℝ,
        InnerProductSpace.IsSuperharmonicOn k D ∧ BddAbove (k '' D) ∧
          Filter.TendstoControlled D h k (fun y ↦ (f y : EReal)) := by
  constructor
  · intro hcl
    exact ⟨0, InnerProductSpace.isSuperharmonicOn_zero hD,
      ⟨0, forall_mem_image.mpr fun _ _ ↦ le_rfl⟩,
      Filter.tendstoControlled_zero_control_iff.mpr hcl.2⟩
  · rintro ⟨k, -, hbdd, htc⟩
    exact (remark_2_3_ii_classical_iff_bdd_control hh).mpr ⟨k, htc.control_nonneg, hbdd, htc⟩

/-- Every classical Dirichlet solution on an open set $D$ is a controlled Dirichlet solution (with
control $k = 0$). -/
theorem IsClassicalDirichletSol.isControlledDirichletSol {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f h : EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsClassicalDirichletSol D f h) :
    IsControlledDirichletSol D (fun y ↦ (f y : EReal)) h :=
  ⟨hsol.1, 0, InnerProductSpace.isSuperharmonicOn_zero hD,
    Filter.tendstoControlled_zero_control_iff.mpr hsol.2⟩

private lemma nontrivial_euclideanSpace_of_one_le {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
    simp at h0⟩

/-- Uniqueness of solutions to the harmonic Dirichlet problem based on controlled convergence on
bounded open subsets $D \subseteq \mathbb{R}^d$ ($d \ge 1$). -/
theorem corollary_2_4_unique {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    {f : EuclideanSpace ℝ (Fin d) → EReal} {h₁ h₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol₁ : IsControlledDirichletSol D f h₁)
    (hsol₂ : IsControlledDirichletSol D f h₂) :
    EqOn h₁ h₂ D := by
  have := nontrivial_euclideanSpace_of_one_le hd
  obtain ⟨hh₁, k₁, hk₁, htc₁⟩ := hsol₁
  obtain ⟨hh₂, k₂, hk₂, htc₂⟩ := hsol₂
  exact hh₁.eqOn_of_tendstoControlled hD hbdd hh₂ hk₁ hk₂ htc₁ htc₂

/-- Zero-uniqueness for harmonic functions under superharmonic-controlled convergence: on a bounded
open set $D \subseteq \mathbb{R}^d$ ($d \ge 1$), if $u$ is harmonic on $D$, $k$ is superharmonic on
$D$, and $u \xrightarrow{k} 0$, then $u = 0$ on $D$. -/
theorem corollary_2_4_eqOn_zero {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    {u k : EuclideanSpace ℝ (Fin d) → ℝ} (hu : HarmonicOnNhd u D)
    (hk : InnerProductSpace.IsSuperharmonicOn k D)
    (htc : Filter.TendstoControlled D u k 0) :
    EqOn u 0 D := by
  have := nontrivial_euclideanSpace_of_one_le hd
  exact hu.eqOn_zero_of_tendstoControlled hD hbdd hk htc

/-! ### 5. Stochastic Solution to the Controlled Dirichlet Problem and 3D Benchmark -/

/-- Stochastic solution to the linear Dirichlet problem with general nonnegative Borel boundary
data: on a connected bounded open domain $D \subseteq \mathbb{R}^d$ ($d \ge 1$) on which the
classical Dirichlet problem is solvable, for every Borel measurable function $f$ that is
nonnegative on $\mathrm{frontier}\,D$ and satisfies $\int_{\partial D} f\,\mathrm{d}\omega_D^{x_0}
< \infty$ at some interior point $x_0 \in D$, the stochastic Dirichlet operator $H_D f$ is
$\omega_D^x$-integrable at every $x \in D$, is the unique solution to the controlled Dirichlet
problem on $D$ with boundary data $f$, and admits a real-valued harmonic control $k = H_D g$ for a
nonnegative Borel measurable function $g$. -/
theorem theorem_2_5_stochastic_dirichlet_solution {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    (hconn : IsConnected D) (hsolv : IsClassicalDirichletSolvable D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ y ∈ frontier D, 0 ≤ f y)
    (hfin : ∃ x₀ ∈ D,
      ∫⁻ z, ENNReal.ofReal (f z) ∂(ProbabilityTheory.brownianHarmonicMeasure d D x₀) < ⊤) :
    (∀ x ∈ D, Integrable f (ProbabilityTheory.brownianHarmonicMeasure d D x)) ∧
      IsControlledDirichletSol D (fun y ↦ (f y : EReal))
        (ProbabilityTheory.brownianHarmonicOp d D f) ∧
      (∀ h, IsControlledDirichletSol D (fun y ↦ (f y : EReal)) h →
        EqOn h (ProbabilityTheory.brownianHarmonicOp d D f) D) ∧
      ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
        Measurable g ∧ (∀ z, 0 ≤ g z) ∧
          (∀ x ∈ D, Integrable g (ProbabilityTheory.brownianHarmonicMeasure d D x)) ∧
          HarmonicOnNhd (ProbabilityTheory.brownianHarmonicOp d D g) D ∧
          Filter.TendstoControlled D (ProbabilityTheory.brownianHarmonicOp d D f)
            (ProbabilityTheory.brownianHarmonicOp d D g) (fun y ↦ (f y : EReal)) := by
  have hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w :=
    (isClassicalDirichletSolvable_iff_forall_exists_isBarrier hD hbdd).mp hsolv
  obtain ⟨x₀, hx₀, hx₀_lt⟩ := hfin
  have hae_nn : 0 ≤ᵐ[ProbabilityTheory.brownianHarmonicMeasure d D x₀] f :=
    (ProbabilityTheory.ae_mem_frontier_brownianHarmonicMeasure hD hx₀).mono hf_nn
  have hf₀ : Integrable f (ProbabilityTheory.brownianHarmonicMeasure d D x₀) :=
    ⟨hf_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hae_nn).mpr hx₀_lt⟩
  obtain ⟨hf_int, hf_harm, g, hgm, hg0, hgi, hgh, -, htc⟩ :=
    ProbabilityTheory.exists_harmonicOnNhd_tendstoControlled_brownianHarmonicOp_of_nonneg
      hd hD hbdd hconn.isPreconnected hreg hf_meas hf_nn hx₀ hf₀
  have hsol_f : IsControlledDirichletSol D (fun y ↦ (f y : EReal))
      (ProbabilityTheory.brownianHarmonicOp d D f) :=
    ⟨hf_harm, ProbabilityTheory.brownianHarmonicOp d D g, hgh.isSuperharmonicOn hD, htc⟩
  exact ⟨hf_int, hsol_f, fun h hh ↦ corollary_2_4_unique hd hD hbdd hh hsol_f,
    g, hgm, hg0, hgi, hgh, htc⟩

/-- Stochastic controlled Dirichlet existence, uniqueness, and Borel harmonic control
representation for bounded nonnegative Borel boundary data $f \in b\mathcal{B}_+(\partial D)$, for
which finiteness of the harmonic-measure integral holds automatically on any connected bounded open
domain $D$. -/
theorem theorem_2_5_of_isBddNonnegBorelOn {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    (hconn : IsConnected D) (hsolv : IsClassicalDirichletSolvable D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBddNonnegBorelOn (frontier D) f) :
    (∀ x ∈ D, Integrable f (ProbabilityTheory.brownianHarmonicMeasure d D x)) ∧
      IsControlledDirichletSol D (fun y ↦ (f y : EReal))
        (ProbabilityTheory.brownianHarmonicOp d D f) ∧
      (∀ h, IsControlledDirichletSol D (fun y ↦ (f y : EReal)) h →
        EqOn h (ProbabilityTheory.brownianHarmonicOp d D f) D) ∧
      ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
        Measurable g ∧ (∀ z, 0 ≤ g z) ∧
          (∀ x ∈ D, Integrable g (ProbabilityTheory.brownianHarmonicMeasure d D x)) ∧
          HarmonicOnNhd (ProbabilityTheory.brownianHarmonicOp d D g) D ∧
          Filter.TendstoControlled D (ProbabilityTheory.brownianHarmonicOp d D f)
            (ProbabilityTheory.brownianHarmonicOp d D g) (fun y ↦ (f y : EReal)) := by
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  obtain ⟨M, hM⟩ := hf.exists_upperBound
  have hfin : ∫⁻ z, ENNReal.ofReal (f z) ∂(ProbabilityTheory.brownianHarmonicMeasure d D x₀) <
      ⊤ := by
    have hae_le : (fun z ↦ ENNReal.ofReal (f z)) ≤ᵐ[
        ProbabilityTheory.brownianHarmonicMeasure d D x₀] fun _ ↦ ENNReal.ofReal (max M 0) :=
      (ProbabilityTheory.ae_mem_frontier_brownianHarmonicMeasure hD hx₀).mono fun z hz ↦
        ENNReal.ofReal_le_ofReal ((hM z hz).trans (le_max_left M 0))
    calc ∫⁻ z, ENNReal.ofReal (f z) ∂(ProbabilityTheory.brownianHarmonicMeasure d D x₀)
        ≤ ∫⁻ _z, ENNReal.ofReal (max M 0) ∂(ProbabilityTheory.brownianHarmonicMeasure d D x₀) :=
          lintegral_mono_ae hae_le
      _ < ⊤ := by
          rw [lintegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  exact theorem_2_5_stochastic_dirichlet_solution hd hD hbdd hconn hsolv hf.measurable hf.2.1
    ⟨x₀, hx₀, hfin⟩

/-- Indicator of the open upper half-space $\{y \in \mathbb{R}^3 : 0 < y_0\}$, used as a canonical
discontinuous bounded nonnegative Borel boundary datum on the unit sphere $S^2 = \partial B(0, 1)
\subset \mathbb{R}^3$. -/
noncomputable def upperHemisphereIndicatorThree : EuclideanSpace ℝ (Fin 3) → ℝ :=
  {y : EuclideanSpace ℝ (Fin 3) | 0 < y 0}.indicator 1

/-- Explicit definitional unfolding of `upperHemisphereIndicatorThree`. -/
theorem upperHemisphereIndicatorThree_def :
    upperHemisphereIndicatorThree = {y : EuclideanSpace ℝ (Fin 3) | 0 < y 0}.indicator 1 := rfl

/-- Domain-authentic 3D benchmark on the unit ball $D = B(0, 1) \subset \mathbb{R}^3$: the upper
hemisphere indicator $\phi = \mathbf{1}_{\{y_0 > 0\}}$ belongs to $b\mathcal{B}_+(\partial D)$ with
$\|\phi\|_{\infty, \partial D} = 1$, is discontinuous on $\partial D$ so that no classical
nonlinear Dirichlet solution exists for any nonlinearity $F$, yet $D$ satisfies
`IsClassicalDirichletSolvable` and $H_D \phi$ is the unique controlled harmonic Dirichlet solution
on $D$ with boundary data $\phi$. -/
theorem upperHemisphereIndicator_unitBall_three_benchmark :
    let D : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 1
    let ϕ : EuclideanSpace ℝ (Fin 3) → ℝ := upperHemisphereIndicatorThree
    IsClassicalDirichletSolvable D ∧
      IsBddNonnegBorelOn (frontier D) ϕ ∧
      supNormOn (frontier D) ϕ = 1 ∧
      ¬ ContinuousOn ϕ (frontier D) ∧
      (∀ F : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ,
        ¬ ∃ u, IsClassicalNonlinearDirichletSol D F ϕ u) ∧
      IsControlledDirichletSol D (fun y ↦ (ϕ y : EReal))
        (ProbabilityTheory.brownianHarmonicOp 3 D ϕ) ∧
      ∀ h, IsControlledDirichletSol D (fun y ↦ (ϕ y : EReal)) h →
        EqOn h (ProbabilityTheory.brownianHarmonicOp 3 D ϕ) D := by
  intro D ϕ
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 3)) :=
    nontrivial_euclideanSpace_of_one_le (by norm_num)
  have hfr_eq : frontier D = sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    frontier_ball 0 one_ne_zero
  have hsolv : IsClassicalDirichletSolvable D :=
    isClassicalDirichletSolvable_ball (by norm_num) zero_lt_one
  have hU_open : IsOpen {y : EuclideanSpace ℝ (Fin 3) | 0 < y 0} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
  have hϕ_bdd : IsBddNonnegBorelOn (frontier D) ϕ := by
    refine ⟨measurable_const.indicator hU_open.measurableSet,
      fun y _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y,
      1, fun y _ ↦ Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) y⟩
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have he₀_fr : e₀ ∈ frontier D := by
    rw [hfr_eq, mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [e₀]
  have he₁_fr : e₁ ∈ frontier D := by
    rw [hfr_eq, mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [e₁]
  have hϕ_e₀ : ϕ e₀ = 1 := by
    have h0 : 0 < e₀ 0 := by simp [e₀]
    exact Set.indicator_of_mem h0 1
  have hϕ_e₁ : ϕ e₁ = 0 := by
    have h0 : ¬ (0 < e₁ 0) := by simp [e₁]
    exact Set.indicator_of_notMem h0 1
  have hsup : supNormOn (frontier D) ϕ = 1 := by
    apply le_antisymm
    · exact supNormOn_le zero_le_one fun y hy ↦ by
        rw [abs_of_nonneg (hϕ_bdd.nonneg hy)]
        exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) y
    · have hle := hϕ_bdd.le_supNormOn he₀_fr
      rwa [hϕ_e₀] at hle
  have hnot_cont : ¬ ContinuousOn ϕ (frontier D) := by
    intro hcont
    let θ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    let yn : ℕ → EuclideanSpace ℝ (Fin 3) :=
      fun n ↦ Real.sin (θ n) • e₀ + Real.cos (θ n) • e₁
    have hyn_fr : ∀ n, yn n ∈ frontier D := by
      intro n
      rw [hfr_eq, mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [yn, e₀, e₁, Real.sin_sq_add_cos_sq]
    have hθ_lim : Tendsto θ atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hyn_lim : Tendsto yn atTop (𝓝 e₁) := by
      have hsin : Tendsto (fun n ↦ Real.sin (θ n)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sin.tendsto 0).comp hθ_lim
      have hcos : Tendsto (fun n ↦ Real.cos (θ n)) atTop (𝓝 1) := by
        simpa [Function.comp_def] using (Real.continuous_cos.tendsto 0).comp hθ_lim
      simpa [yn] using (hsin.smul_const e₀).add (hcos.smul_const e₁)
    have hyn_nhds : Tendsto yn atTop (𝓝[frontier D] e₁) :=
      tendsto_nhdsWithin_iff.mpr ⟨hyn_lim, Eventually.of_forall hyn_fr⟩
    have hϕ_lim : Tendsto (fun n ↦ ϕ (yn n)) atTop (𝓝 (ϕ e₁)) :=
      (hcont e₁ he₁_fr).tendsto.comp hyn_nhds
    have hϕ_yn : ∀ n, ϕ (yn n) = 1 := by
      intro n
      have hθ_pos : 0 < θ n := by dsimp [θ]; positivity
      have hθ_lt_pi : θ n < Real.pi := by
        have hle1 : θ n ≤ 1 / 2 := by
          dsimp [θ]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith [Real.two_le_pi]
      have hy0_pos : 0 < yn n 0 := by
        simp [yn, e₀, e₁, Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi]
      exact Set.indicator_of_mem hy0_pos 1
    have h10 : (1 : ℝ) = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hϕ_yn n).symm) (hϕ_e₁ ▸ hϕ_lim)
    norm_num at h10
  have hconn : IsConnected D :=
    ⟨nonempty_ball.mpr zero_lt_one, (convex_ball 0 1).isPreconnected⟩
  obtain ⟨-, hctrl_sol, huniq, -⟩ :=
    theorem_2_5_of_isBddNonnegBorelOn (by norm_num) isOpen_ball isBounded_ball hconn hsolv hϕ_bdd
  exact ⟨hsolv, hϕ_bdd, hsup, hnot_cont,
    fun F ↦ not_exists_classicalNonlinearDirichletSol_of_not_continuousOn hnot_cont,
    hctrl_sol, huniq⟩

end Papers.arxiv_2312_00126
