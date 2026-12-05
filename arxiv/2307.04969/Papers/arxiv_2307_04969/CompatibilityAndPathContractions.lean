module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Remarks on Fixed Point
   Assertions in Digital Topology, 7", arXiv:2307.04969, https://arxiv.org/abs/2307.04969v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2307_04969.DigitalMetricSpaces

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Ring

/-!
# Compatibility Conditions and Path-Length Contractions / Quasi-Contractions

This module formalizes Sections 4 and 5 of Laurence Boxer, *Remarks on Fixed Point Assertions in
Digital Topology, 7* (`arXiv:2307.04969`), analyzing compatible mappings (`\cite{DalalJAM}`) and
path-length contractions and Ćirić quasi-contractions (`\cite{GayaHema}`).

## Main declarations

- **Section 4 (`\cite{DalalJAM}`)**:
  - `Papers.arxiv_2307_04969.IsLimitSequenceCondition`,
    `Papers.arxiv_2307_04969.AreCompatible`, `Papers.arxiv_2307_04969.AreCompatibleTypeA`,
    `Papers.arxiv_2307_04969.AreCompatibleTypeP`: compatible mappings and compatible mappings
    of types (A) and (P) (Definition 4.1).
  - `Papers.arxiv_2307_04969.AreCompatibleTypeA.areCompatible_of_continuous`: compatibility
    from type (A) under continuity (Proposition 4.2).
  - `Papers.arxiv_2307_04969.IsUniformlyDiscrete.compatible_iff_typeA`,
    `Papers.arxiv_2307_04969.IsUniformlyDiscrete.compatible_iff_typeP`: equivalence of
    compatibility, type (A), and type (P) on uniformly discrete spaces (Theorem 4.3).
  - `Papers.arxiv_2307_04969.AreCompatible.tendsto_comp_left_of_continuousAt`,
    `Papers.arxiv_2307_04969.AreCompatible.tendsto_comp_right_of_continuousAt`,
    `Papers.arxiv_2307_04969.IsUniformlyDiscrete.tendsto_comp_of_compatible`: limit
    commutation with and without continuity (Propositions 4.4 and 4.5).
  - `Papers.arxiv_2307_04969.DalalAssertion31`,
    `not_cauchySeq_of_even_odd_dist_tendsto_zero`: Assertion 4.6 and counterexample to
    $d(y_{2n}, y_{2n+1}) \to 0$ implying
    Cauchyness.
- **Section 5 (`\cite{GayaHema}`)**:
  - `Papers.arxiv_2307_04969.shortestPath_cauchySeq_eventuallyConst`,
    `Papers.arxiv_2307_04969.shortestPath_tendsto_eventuallyEq`,
    `Papers.arxiv_2307_04969.shortestPath_completeSpace`: sequence convergence and completeness
    for the shortest-path metric (Section 5.1).
  - `Papers.arxiv_2307_04969.IsDigitalContraction`,
    `Papers.arxiv_2307_04969.GayaHemaAssertion31`,
    `Papers.arxiv_2307_04969.IsDigitalContraction.isConst_of_shortestPath`: digital
    contractions and constancy on connected shortest-path spaces (Definition 5.1, Assertion 5.2,
    Proposition 5.3).
  - `Papers.arxiv_2307_04969.IsQuasiContraction`,
    `Papers.arxiv_2307_04969.IsQuasiContraction.existsUnique_fixedPt_shortestPath`,
    `Papers.arxiv_2307_04969.IsQuasiContraction.eventually_iterate_eq_fixedPt_shortestPath`:
    Ćirić quasi-contractions, convergence and error bound (Theorem 5.5), and
    finite-time stabilization of iterates (Theorem 5.6).

## Source correspondence

- `main.tex` (`arXiv:2307.04969`, Sections 4–5):
  - Definition 4.1 (`\label{DalalMaps}`, lines 661–688), Proposition 4.2 (`\label{compatEquiv}`,
    lines 690–698), Theorem 4.3 (`\label{compatEquivs}`, lines 706–718), Proposition 4.4
    (`\label{compatLims}`, lines 725–740), Proposition 4.5 (`\label{betterCompatLims}`,
    lines 748–776), Assertion 4.6 (`\label{DalCompatibleAssert}`, lines 781–826).
  - Section 5.1 (lines 838–887), Definition 5.1 (`\label{contraction}`, lines 896–907),
    Assertion 5.2 (`\label{GH3.1}`, lines 911–919), Proposition 5.3 (lines 929–943),
    Definition 5.4 (`\label{quasicontraction}`, lines 946–962), Theorem 5.5 (`\label{GH3.4}`,
    lines 966–981), Theorem 5.6 (`\label{GH3.4simplified}`, lines 990–1009).

## Formalization Notes

None in Sections 4–5.
-/

@[expose] public section

namespace Papers.arxiv_2307_04969

section Compatibility

variable {X : Type*} [MetricSpace X]

/-- Common convergence condition $\lim_{n \to \infty} S(x_n) = \lim_{n \to \infty} T(x_n) = t$
used in Definition 4.1 (`\label{DalalMaps}`, equation `seqEqn`). -/
def IsLimitSequenceCondition (S T : X → X) (x : ℕ → X) (t : X) : Prop :=
  Filter.Tendsto (fun n ↦ S (x n)) Filter.atTop (nhds t) ∧
    Filter.Tendsto (fun n ↦ T (x n)) Filter.atTop (nhds t)

/-- Self-maps $S, T : X \to X$ are *compatible* (Definition 4.1(1)) if
$\lim_{n \to \infty} d(S(T(x_n)), T(S(x_n))) = 0$ whenever
$\lim_{n \to \infty} S(x_n) = \lim_{n \to \infty} T(x_n) = t$. -/
def AreCompatible (S T : X → X) : Prop :=
  ∀ (x : ℕ → X) (t : X), IsLimitSequenceCondition S T x t →
    Filter.Tendsto (fun n ↦ dist (S (T (x n))) (T (S (x n)))) Filter.atTop (nhds 0)

/-- Self-maps $S, T : X \to X$ are *compatible of type (A)* (Definition 4.1(2)) if
$\lim_{n \to \infty} d(S(T(x_n)), T(T(x_n))) = 0$ and
$\lim_{n \to \infty} d(T(S(x_n)), S(S(x_n))) = 0$ whenever
$\lim_{n \to \infty} S(x_n) = \lim_{n \to \infty} T(x_n) = t$. -/
def AreCompatibleTypeA (S T : X → X) : Prop :=
  ∀ (x : ℕ → X) (t : X), IsLimitSequenceCondition S T x t →
    Filter.Tendsto (fun n ↦ dist (S (T (x n))) (T (T (x n)))) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n ↦ dist (T (S (x n))) (S (S (x n)))) Filter.atTop (nhds 0)

/-- Self-maps $S, T : X \to X$ are *compatible of type (P)* (Definition 4.1(3)) if
$\lim_{n \to \infty} d(S(S(x_n)), T(T(x_n))) = 0$ whenever
$\lim_{n \to \infty} S(x_n) = \lim_{n \to \infty} T(x_n) = t$. -/
def AreCompatibleTypeP (S T : X → X) : Prop :=
  ∀ (x : ℕ → X) (t : X), IsLimitSequenceCondition S T x t →
    Filter.Tendsto (fun n ↦ dist (S (S (x n))) (T (T (x n)))) Filter.atTop (nhds 0)

/-- Proposition 4.2: If $S, T : X \to X$ are compatible of type (A) and
at least one of $S$ and $T$ is continuous, then $S$ and $T$ are compatible. -/
theorem AreCompatibleTypeA.areCompatible_of_continuous {S T : X → X}
    (hA : AreCompatibleTypeA S T) (hcont : Continuous S ∨ Continuous T) :
    AreCompatible S T := by
  intro x t hlim
  rcases hcont with hS | hT
  · have hSS : Filter.Tendsto (fun n ↦ S (S (x n))) Filter.atTop (nhds (S t)) :=
      (hS.tendsto t).comp hlim.1
    have hST : Filter.Tendsto (fun n ↦ S (T (x n))) Filter.atTop (nhds (S t)) :=
      (hS.tendsto t).comp hlim.2
    have hdist1 : Filter.Tendsto (fun n ↦ dist (S (T (x n))) (S (S (x n))))
        Filter.atTop (nhds (dist (S t) (S t))) := hST.dist hSS
    rw [dist_self] at hdist1
    have hdist2 := (hA x t hlim).2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hdist1.add hdist2) (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    simpa [dist_comm (T (S (x n))) (S (S (x n)))] using
      dist_triangle (S (T (x n))) (S (S (x n))) (T (S (x n)))
  · have hTS : Filter.Tendsto (fun n ↦ T (S (x n))) Filter.atTop (nhds (T t)) :=
      (hT.tendsto t).comp hlim.1
    have hTT : Filter.Tendsto (fun n ↦ T (T (x n))) Filter.atTop (nhds (T t)) :=
      (hT.tendsto t).comp hlim.2
    have hdist2 : Filter.Tendsto (fun n ↦ dist (T (T (x n))) (T (S (x n))))
        Filter.atTop (nhds (dist (T t) (T t))) := hTT.dist hTS
    rw [dist_self] at hdist2
    have hdist1 := (hA x t hlim).1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hdist1.add hdist2) (fun _ ↦ dist_nonneg) (fun n ↦ dist_triangle _ _ _)

private lemma IsUniformlyDiscrete.eq_of_isLimitSequenceCondition
    (hud : IsUniformlyDiscrete X) {S T : X → X} {x : ℕ → X} {t : X}
    (hlim : IsLimitSequenceCondition S T x t) :
    ∀ᶠ n in Filter.atTop, S (x n) = t ∧ T (x n) = t := by
  have hS := hud.tendsto_eventuallyEq hlim.1
  have hT := hud.tendsto_eventuallyEq hlim.2
  filter_upwards [hS, hT] with n hnS hnT
  exact ⟨hnS, hnT⟩

/-- Theorem 4.3 (`\label{compatEquivs}`, part 1): On a uniformly discrete metric space (in
particular, when $X$ is finite or endowed with an $\ell_p$ metric), $S$ and $T$ are compatible
if and only if they are compatible of type (A). -/
theorem IsUniformlyDiscrete.compatible_iff_typeA (hud : IsUniformlyDiscrete X) (S T : X → X) :
    AreCompatible S T ↔ AreCompatibleTypeA S T := by
  refine ⟨fun hC x t hlim ↦ ?_, fun hA x t hlim ↦ ?_⟩
  · have hev := hud.eq_of_isLimitSequenceCondition hlim
    have hC' := hC x t hlim
    have heq1 : (fun n ↦ dist (S (T (x n))) (T (T (x n)))) =ᶠ[Filter.atTop]
        (fun n ↦ dist (S (T (x n))) (T (S (x n)))) := by
      filter_upwards [hev] with n ⟨hnS, hnT⟩
      simp [hnS, hnT]
    have heq2 : (fun n ↦ dist (T (S (x n))) (S (S (x n)))) =ᶠ[Filter.atTop]
        (fun n ↦ dist (S (T (x n))) (T (S (x n)))) := by
      filter_upwards [hev] with n ⟨hnS, hnT⟩
      simp [hnS, hnT, dist_comm]
    exact ⟨hC'.congr' heq1.symm, hC'.congr' heq2.symm⟩
  · have hev := hud.eq_of_isLimitSequenceCondition hlim
    have hA' := (hA x t hlim).1
    have heq : (fun n ↦ dist (S (T (x n))) (T (S (x n)))) =ᶠ[Filter.atTop]
        (fun n ↦ dist (S (T (x n))) (T (T (x n)))) := by
      filter_upwards [hev] with n ⟨hnS, hnT⟩
      simp [hnS, hnT]
    exact hA'.congr' heq.symm

/-- Theorem 4.3 (`\label{compatEquivs}`, part 2): On a uniformly discrete metric space, $S$ and
$T$ are compatible if and only if they are compatible of type (P). -/
theorem IsUniformlyDiscrete.compatible_iff_typeP (hud : IsUniformlyDiscrete X) (S T : X → X) :
    AreCompatible S T ↔ AreCompatibleTypeP S T := by
  refine ⟨fun hC x t hlim ↦ ?_, fun hP x t hlim ↦ ?_⟩
  · have hev := hud.eq_of_isLimitSequenceCondition hlim
    have hC' := hC x t hlim
    have heq : (fun n ↦ dist (S (S (x n))) (T (T (x n)))) =ᶠ[Filter.atTop]
        (fun n ↦ dist (S (T (x n))) (T (S (x n)))) := by
      filter_upwards [hev] with n ⟨hnS, hnT⟩
      simp [hnS, hnT]
    exact hC'.congr' heq.symm
  · have hev := hud.eq_of_isLimitSequenceCondition hlim
    have hP' := hP x t hlim
    have heq : (fun n ↦ dist (S (T (x n))) (T (S (x n)))) =ᶠ[Filter.atTop]
        (fun n ↦ dist (S (S (x n))) (T (T (x n)))) := by
      filter_upwards [hev] with n ⟨hnS, hnT⟩
      simp [hnS, hnT]
    exact hP'.congr' heq.symm

/-- Proposition 4.4 (`\label{compatLims}`, part (a)): If $S$ and $T$ are compatible,
$\lim_{n \to \infty} S(x_n) = \lim_{n \to \infty} T(x_n) = t$, and $T$ is continuous at $t$,
then $\lim_{n \to \infty} S(T(x_n)) = T(t)$. -/
theorem AreCompatible.tendsto_comp_left_of_continuousAt {S T : X → X}
    (hC : AreCompatible S T) {x : ℕ → X} {t : X}
    (hlim : IsLimitSequenceCondition S T x t) (hTt : ContinuousAt T t) :
    Filter.Tendsto (fun n ↦ S (T (x n))) Filter.atTop (nhds (T t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hTS : Filter.Tendsto (fun n ↦ T (S (x n))) Filter.atTop (nhds (T t)) :=
    hTt.tendsto.comp hlim.1
  have hTS0 : Filter.Tendsto (fun n ↦ dist (T (S (x n))) (T t)) Filter.atTop (nhds 0) :=
    tendsto_iff_dist_tendsto_zero.mp hTS
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hC x t hlim).add hTS0) (fun _ ↦ dist_nonneg) (fun n ↦ dist_triangle _ _ _)

/-- Proposition 4.4 (`\label{compatLims}`, part (b)): If $S$ and $T$ are compatible,
$\lim_{n \to \infty} S(x_n) = \lim_{n \to \infty} T(x_n) = t$, and $S$ is continuous at $t$,
then $\lim_{n \to \infty} T(S(x_n)) = S(t)$. -/
theorem AreCompatible.tendsto_comp_right_of_continuousAt {S T : X → X}
    (hC : AreCompatible S T) {x : ℕ → X} {t : X}
    (hlim : IsLimitSequenceCondition S T x t) (hSt : ContinuousAt S t) :
    Filter.Tendsto (fun n ↦ T (S (x n))) Filter.atTop (nhds (S t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hST : Filter.Tendsto (fun n ↦ S (T (x n))) Filter.atTop (nhds (S t)) :=
    hSt.tendsto.comp hlim.2
  have hST0 : Filter.Tendsto (fun n ↦ dist (S (T (x n))) (S t)) Filter.atTop (nhds 0) :=
    tendsto_iff_dist_tendsto_zero.mp hST
  have hC' : Filter.Tendsto (fun n ↦ dist (T (S (x n))) (S (T (x n)))) Filter.atTop (nhds 0) := by
    simpa [dist_comm] using hC x t hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hC'.add hST0) (fun _ ↦ dist_nonneg) (fun n ↦ dist_triangle _ _ _)

/-- Proposition 4.5: On a uniformly discrete metric space, if $S$ and
$T$ are compatible and $\lim_{n \to \infty} S(x_n) = \lim_{n \to \infty} T(x_n) = t$, then
$\lim_{n \to \infty} S(T(x_n)) = T(t)$ and $\lim_{n \to \infty} T(S(x_n)) = S(t)$ without any
continuity assumption. -/
theorem IsUniformlyDiscrete.tendsto_comp_of_compatible (hud : IsUniformlyDiscrete X)
    {S T : X → X} (hC : AreCompatible S T) {x : ℕ → X} {t : X}
    (hlim : IsLimitSequenceCondition S T x t) :
    Filter.Tendsto (fun n ↦ S (T (x n))) Filter.atTop (nhds (T t)) ∧
    Filter.Tendsto (fun n ↦ T (S (x n))) Filter.atTop (nhds (S t)) := by
  have hS := hud.tendsto_eventuallyEq hlim.1
  have hT := hud.tendsto_eventuallyEq hlim.2
  obtain ⟨ε, hε, hsep⟩ := hud
  have hC0 := Metric.tendsto_atTop.mp (hC x t hlim) ε hε
  obtain ⟨N, hN⟩ := hC0
  have hC_ev : ∀ᶠ n in Filter.atTop, S (T (x n)) = T (S (x n)) := by
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn ↦ hsep _ _ ?_⟩
    have h0 := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h0
  have hST_ev : ∀ᶠ n in Filter.atTop, S (T (x n)) = T t := by
    filter_upwards [hS, hC_ev] with n hnS hcomm
    rw [hcomm, hnS]
  have hTS_ev : ∀ᶠ n in Filter.atTop, T (S (x n)) = S t := by
    filter_upwards [hT, hC_ev] with n hnT hcomm
    rw [← hcomm, hnT]
  exact ⟨tendsto_nhds_of_eventually_eq hST_ev, tendsto_nhds_of_eventually_eq hTS_ev⟩

/-- Statement of Assertion 4.6 (`\label{DalCompatibleAssert}`, Theorem 3.1 of `\cite{DalalJAM}`),
recorded as an unproven literature assertion in Section 4. -/
def DalalAssertion31 {Y : Type*} [MetricSpace Y] (A B S T : Y → Y) : Prop :=
  CompleteSpace Y →
  Set.range S ⊆ Set.range B →
  Set.range T ⊆ Set.range A →
  AreCompatible A S →
  AreCompatible B T →
  (Continuous S ∨ Continuous T ∨ Continuous A ∨ Continuous B) →
  (∃ φ : ℝ → ℝ, Continuous φ ∧ MonotoneOn φ (Set.Ici 0) ∧
    (∀ t > 0, φ t < t) ∧
    ∀ x y : Y, dist (S x) (T y) ≤ φ (max (dist (A x) (B y)) (max (dist (S x) (A x))
      (dist (S x) (B y))))) →
  ∃! z : Y, A z = z ∧ B z = z ∧ S z = z ∧ T z = z

/-- Counterexample confirming Section 4 (lines 814–823):
$\lim_{n \to \infty} d(y_{2n}, y_{2n+1}) = 0$ does not imply that $\{y_n\}_{n=0}^{\infty}$ is a
Cauchy sequence (witnessed by $y_n = \lfloor n / 2 \rfloor$ in $\mathbb{R}$). -/
theorem not_cauchySeq_of_even_odd_dist_tendsto_zero :
    let y : ℕ → ℝ := fun n ↦ ((n / 2 : ℕ) : ℝ)
    Filter.Tendsto (fun n ↦ dist (y (2 * n)) (y (2 * n + 1))) Filter.atTop (nhds 0) ∧
    ¬ CauchySeq y := by
  intro y
  refine ⟨?_, ?_⟩
  · have hzero : (fun n ↦ dist (y (2 * n)) (y (2 * n + 1))) = fun _ ↦ (0 : ℝ) := by
      ext n
      have hdiv : (2 * n + 1) / 2 = n := by omega
      simp [y, hdiv]
    rw [hzero]
    exact tendsto_const_nhds
  · intro hcauchy
    rw [Metric.cauchySeq_iff] at hcauchy
    obtain ⟨N, hN⟩ := hcauchy 1 zero_lt_one
    have hlt := hN (2 * N) (by omega) (2 * (N + 1)) (by omega)
    have h1 : y (2 * N) = (N : ℝ) := by simp [y]
    have h2 : y (2 * (N + 1)) = ((N + 1 : ℕ) : ℝ) := by simp [y]
    rw [h1, h2, Real.dist_eq] at hlt
    push_cast at hlt
    rw [abs_of_nonpos (by linarith)] at hlt
    linarith

end Compatibility

section PathLengthContractionsAndQuasiContractions

/-- Section 5.1 (Theorem 3.1 of `\cite{GayaHema}` / Proposition 3.5 of `\cite{HanBanach}`):
In a connected digital image endowed with the shortest-path metric, every Cauchy sequence is
eventually constant. -/
theorem shortestPath_cauchySeq_eventuallyConst {Y : Type*} {G : SimpleGraph Y} (hG : G.Connected)
    {u : ℕ → Y} (hu : CauchySeq (uniformSpace := (shortestPathMetricSpace hG).toUniformSpace) u) :
    Filter.EventuallyConst u Filter.atTop :=
  @IsUniformlyDiscrete.cauchySeq_eventuallyConst Y (shortestPathMetricSpace hG)
    (isUniformlyDiscrete_shortestPath hG) u hu

/-- Section 5.1 (Theorem 3.2 of `\cite{GayaHema}` / Proposition 3.9 of `\cite{HanBanach}`):
In a connected digital image endowed with the shortest-path metric, any convergent sequence is
eventually equal to its limit. -/
theorem shortestPath_tendsto_eventuallyEq {Y : Type*} {G : SimpleGraph Y} (hG : G.Connected)
    {u : ℕ → Y} {L : Y}
    (hu : Filter.Tendsto u Filter.atTop
      (@nhds Y (shortestPathMetricSpace hG).toUniformSpace.toTopologicalSpace L)) :
    ∀ᶠ n in Filter.atTop, u n = L :=
  @IsUniformlyDiscrete.tendsto_eventuallyEq Y (shortestPathMetricSpace hG)
    (isUniformlyDiscrete_shortestPath hG) u L hu

/-- Section 5.1 (Theorem 3.3 of `\cite{GayaHema}` / Theorem 3.11 of `\cite{HanBanach}`):
A connected digital image endowed with the shortest-path metric is a complete metric space. -/
theorem shortestPath_completeSpace {Y : Type*} {G : SimpleGraph Y} (hG : G.Connected) :
    @CompleteSpace Y (shortestPathMetricSpace hG).toUniformSpace :=
  @IsUniformlyDiscrete.completeSpace Y (shortestPathMetricSpace hG)
    (isUniformlyDiscrete_shortestPath hG)

/-- A self-mapping $S : Y \to Y$ on a metric space $(Y, d)$ is a *digital contraction mapping*
(Definition 5.1) if there exists $0 \le q < 1$ such that
$d(Sx, Sy) \le q\, d(x, y)$ for all $x, y \in Y$. -/
def IsDigitalContraction {Y : Type*} [MetricSpace Y] (S : Y → Y) : Prop :=
  ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x y : Y, dist (S x) (S y) ≤ q * dist x y

/-- Definitional unfolding of `IsDigitalContraction`. -/
lemma isDigitalContraction_def {Y : Type*} [MetricSpace Y] (S : Y → Y) :
    IsDigitalContraction S =
      (∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x y : Y, dist (S x) (S y) ≤ q * dist x y) := rfl

/-- Statement of Assertion 5.2 (`\label{GH3.1}`, Corollary 3.1 of `\cite{GayaHema}`). -/
def GayaHemaAssertion31 {Y : Type*} [MetricSpace Y] (S : Y → Y) : Prop :=
  IsDigitalContraction S → ∃! y : Y, S y = y

/-- Proposition 5.3: If $(Y, \kappa)$ is a connected digital image endowed with the shortest-path
metric $d$ and $S : Y \to Y$ is a digital contraction map, then $S$ is a constant map. -/
theorem IsDigitalContraction.isConst_of_shortestPath {Y : Type*} {G : SimpleGraph Y}
    (hG : G.Connected) {S : Y → Y}
    (hS : @IsDigitalContraction Y (shortestPathMetricSpace hG) S) (a b : Y) :
    S a = S b := by
  obtain ⟨q, _, hq1, hcontr⟩ := hS
  refine const_of_strictly_bounded_by_shortestPath_cont hG (g := id) ?_
    (isDigitallyContinuous_id G) a b
  intro x y hne
  have hpos : (0 : ℝ) < (G.dist x y : ℝ) :=
    lt_of_lt_of_le zero_lt_one (one_le_shortestPath_dist_of_ne hG hne)
  calc (G.dist (S x) (S y) : ℝ) ≤ q * (G.dist x y : ℝ) := hcontr x y
    _ < 1 * (G.dist x y : ℝ) := mul_lt_mul_of_pos_right hq1 hpos
    _ = (G.dist (id x) (id y) : ℝ) := one_mul _

/-- A self-mapping $S : Y \to Y$ on a metric space $(Y, d)$ is a *quasi-contraction*
(Definition 5.4, `\cite{Circ}`) if there exists $0 \le q < 1$ such
that $d(Sx, Sy) \le q \max \{d(x, y), d(x, Sx), d(y, Sy), d(x, Sy), d(y, Sx)\}$ for all
$x, y \in Y$. -/
def IsQuasiContraction {Y : Type*} [MetricSpace Y] (S : Y → Y) : Prop :=
  ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x y : Y,
    dist (S x) (S y) ≤
      q * max (dist x y) (max (dist x (S x)) (max (dist y (S y))
        (max (dist x (S y)) (dist y (S x)))))

/-- Definitional unfolding of `IsQuasiContraction`. -/
lemma isQuasiContraction_def {Y : Type*} [MetricSpace Y] (S : Y → Y) :
    IsQuasiContraction S =
      (∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x y : Y,
        dist (S x) (S y) ≤
          q * max (dist x y) (max (dist x (S x)) (max (dist y (S y))
            (max (dist x (S y)) (dist y (S x)))))) := rfl

section CiricOrbitBounds

variable {Y : Type*} [MetricSpace Y] {S : Y → Y} {q : ℝ}

private def orbitIndexSet (n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Iic n ×ˢ Finset.Iic n

private noncomputable def orbitDiam (S : Y → Y) (x : Y) (n : ℕ) : ℝ :=
  sSup ((fun p : ℕ × ℕ ↦ dist ((S^[p.1]) x) ((S^[p.2]) x)) ''
    (orbitIndexSet n : Set (ℕ × ℕ)))

private lemma orbitDiam_nonneg (x : Y) (n : ℕ) : 0 ≤ orbitDiam S x n := by
  have hmem : dist ((S^[0]) x) ((S^[0]) x) ∈
      (fun p : ℕ × ℕ ↦ dist ((S^[p.1]) x) ((S^[p.2]) x)) ''
        (orbitIndexSet n : Set (ℕ × ℕ)) :=
    ⟨(0, 0), by simp [orbitIndexSet], rfl⟩
  have hbdd : BddAbove ((fun p : ℕ × ℕ ↦ dist ((S^[p.1]) x) ((S^[p.2]) x)) ''
      (orbitIndexSet n : Set (ℕ × ℕ))) :=
    ((orbitIndexSet n).finite_toSet.image _).bddAbove
  exact (le_csSup hbdd hmem).trans_eq' (by simp)

private lemma dist_iterate_le_orbitDiam (x : Y) {n j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) :
    dist ((S^[j]) x) ((S^[k]) x) ≤ orbitDiam S x n := by
  have hbdd : BddAbove ((fun p : ℕ × ℕ ↦ dist ((S^[p.1]) x) ((S^[p.2]) x)) ''
      (orbitIndexSet n : Set (ℕ × ℕ))) :=
    ((orbitIndexSet n).finite_toSet.image _).bddAbove
  refine le_csSup hbdd ⟨(j, k), ?_, rfl⟩
  simp [orbitIndexSet, hj, hk]

private lemma dist_succ_iterate_le_mul_orbitDiam (hq0 : 0 ≤ q)
    (hcontr : ∀ a b : Y, dist (S a) (S b) ≤
      q * max (dist a b) (max (dist a (S a)) (max (dist b (S b))
        (max (dist a (S b)) (dist b (S a))))))
    (x : Y) {n j k : ℕ} (hj : j + 1 ≤ n) (hk : k + 1 ≤ n) :
    dist ((S^[j + 1]) x) ((S^[k + 1]) x) ≤ q * orbitDiam S x n := by
  have hj' : j ≤ n := Nat.le_of_succ_le hj
  have hk' : k ≤ n := Nat.le_of_succ_le hk
  rw [Function.iterate_succ_apply' S, Function.iterate_succ_apply' S]
  refine (hcontr ((S^[j]) x) ((S^[k]) x)).trans (mul_le_mul_of_nonneg_left ?_ hq0)
  refine max_le (dist_iterate_le_orbitDiam x hj' hk')
    (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
  · rw [← Function.iterate_succ_apply' S]; exact dist_iterate_le_orbitDiam x hj' hj
  · rw [← Function.iterate_succ_apply' S]; exact dist_iterate_le_orbitDiam x hk' hk
  · rw [← Function.iterate_succ_apply' S]; exact dist_iterate_le_orbitDiam x hj' hk
  · rw [← Function.iterate_succ_apply' S]; exact dist_iterate_le_orbitDiam x hk' hj

private lemma orbitDiam_le_geometric (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcontr : ∀ a b : Y, dist (S a) (S b) ≤
      q * max (dist a b) (max (dist a (S a)) (max (dist b (S b))
        (max (dist a (S b)) (dist b (S a))))))
    (x : Y) (n : ℕ) :
    orbitDiam S x n ≤ (1 / (1 - q)) * dist x (S x) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hle : orbitDiam S x n ≤ dist x (S x) + q * orbitDiam S x n := by
    have hnonempty : ((fun p : ℕ × ℕ ↦ dist ((S^[p.1]) x) ((S^[p.2]) x)) ''
        (orbitIndexSet n : Set (ℕ × ℕ))).Nonempty :=
      ⟨0, ⟨(0, 0), by simp [orbitIndexSet], by simp⟩⟩
    refine csSup_le hnonempty ?_
    rintro _ ⟨⟨j, k⟩, hjk, rfl⟩
    dsimp only
    simp only [orbitIndexSet, Finset.coe_product, Set.mem_prod, Finset.mem_coe,
      Finset.mem_Iic] at hjk
    cases j with
    | zero =>
      cases k with
      | zero =>
        simp only [Function.iterate_zero_apply, dist_self]
        nlinarith [orbitDiam_nonneg (S := S) x n, dist_nonneg (x := x) (y := S x)]
      | succ k' =>
        have htri : dist ((S^[0]) x) ((S^[k' + 1]) x) ≤
            dist x (S x) + dist ((S^[0 + 1]) x) ((S^[k' + 1]) x) := by
          simpa using dist_triangle x (S x) ((S^[k' + 1]) x)
        have hstep := dist_succ_iterate_le_mul_orbitDiam hq0 hcontr x
          (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ k') hjk.2)) hjk.2
        linarith
    | succ j' =>
      cases k with
      | zero =>
        rw [dist_comm]
        have htri : dist ((S^[0]) x) ((S^[j' + 1]) x) ≤
            dist x (S x) + dist ((S^[0 + 1]) x) ((S^[j' + 1]) x) := by
          simpa using dist_triangle x (S x) ((S^[j' + 1]) x)
        have hstep := dist_succ_iterate_le_mul_orbitDiam hq0 hcontr x
          (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ j') hjk.1)) hjk.1
        linarith
      | succ k' =>
        have hstep := dist_succ_iterate_le_mul_orbitDiam hq0 hcontr x hjk.1 hjk.2
        linarith [dist_nonneg (x := x) (y := S x)]
  rw [one_div, inv_mul_eq_div, le_div_iff₀ h1q]
  linarith

private lemma orbitDiam_iterate_le (hq0 : 0 ≤ q)
    (hcontr : ∀ a b : Y, dist (S a) (S b) ≤
      q * max (dist a b) (max (dist a (S a)) (max (dist b (S b))
        (max (dist a (S b)) (dist b (S a))))))
    (x : Y) (i m : ℕ) :
    orbitDiam S ((S^[i]) x) m ≤ q ^ i * orbitDiam S x (i + m) := by
  induction i generalizing m with
  | zero => simp
  | succ i ih =>
    have hstep : orbitDiam S ((S^[i + 1]) x) m ≤ q * orbitDiam S ((S^[i]) x) (m + 1) := by
      have hnonempty : ((fun p : ℕ × ℕ ↦
          dist ((S^[p.1]) ((S^[i + 1]) x)) ((S^[p.2]) ((S^[i + 1]) x))) ''
          (orbitIndexSet m : Set (ℕ × ℕ))).Nonempty :=
        ⟨0, ⟨(0, 0), by simp [orbitIndexSet], by simp⟩⟩
      refine csSup_le hnonempty ?_
      rintro _ ⟨⟨j, k⟩, hjk, rfl⟩
      dsimp only
      simp only [orbitIndexSet, Finset.coe_product, Set.mem_prod, Finset.mem_coe,
        Finset.mem_Iic] at hjk
      have h1 : (S^[j]) ((S^[i + 1]) x) = (S^[j + 1]) ((S^[i]) x) := by
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]; congr 1; omega
      have h2 : (S^[k]) ((S^[i + 1]) x) = (S^[k + 1]) ((S^[i]) x) := by
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]; congr 1; omega
      rw [h1, h2]
      exact dist_succ_iterate_le_mul_orbitDiam hq0 hcontr ((S^[i]) x)
        (Nat.add_le_add_right hjk.1 1) (Nat.add_le_add_right hjk.2 1)
    calc orbitDiam S ((S^[i + 1]) x) m
        ≤ q * orbitDiam S ((S^[i]) x) (m + 1) := hstep
      _ ≤ q * (q ^ i * orbitDiam S x (i + (m + 1))) :=
          mul_le_mul_of_nonneg_left (ih (m + 1)) hq0
      _ = q ^ (i + 1) * orbitDiam S x (i + 1 + m) := by
          have : i + (m + 1) = i + 1 + m := by omega
          rw [this, pow_succ']
          ring

private theorem existsUnique_fixedPt_of_uniformlyDiscrete_quasiContraction
    [Nonempty Y] (hud : IsUniformlyDiscrete Y) (hS : IsQuasiContraction S) :
    ∃ (q : ℝ) (u₁ : Y), 0 ≤ q ∧ q < 1 ∧
      (∀ x : Y, Filter.Tendsto (fun i ↦ (S^[i]) x) Filter.atTop (nhds u₁)) ∧
      (S u₁ = u₁ ∧ ∀ v : Y, S v = v → v = u₁) ∧
      (∀ (x : Y) (i : ℕ), dist ((S^[i]) x) u₁ ≤ (q ^ i / (1 - q)) * dist x (S x)) := by
  have hcomp : CompleteSpace Y := hud.completeSpace
  obtain ⟨q, hq0, hq1, hcontr⟩ := hS
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have huniq : ∀ u v : Y, S u = u → S v = v → u = v := by
    intro u v hu hv
    have hle := hcontr u v
    rw [hu, hv, dist_self, dist_self, dist_comm v u] at hle
    have hmax : max (dist u v) (max 0 (max 0 (max (dist u v) (dist u v)))) = dist u v := by
      simp [dist_nonneg]
    rw [hmax] at hle
    have hd0 : dist u v = 0 := by nlinarith [dist_nonneg (x := u) (y := v)]
    exact eq_of_dist_eq_zero hd0
  have hex_for : ∀ x : Y, ∃ u : Y,
      Filter.Tendsto (fun i ↦ (S^[i]) x) Filter.atTop (nhds u) ∧
      S u = u ∧
      ∀ i : ℕ, dist ((S^[i]) x) u ≤ (q ^ i / (1 - q)) * dist x (S x) := by
    intro x
    have hbound : ∀ i m : ℕ, i ≤ m →
        dist ((S^[i]) x) ((S^[m]) x) ≤ (q ^ i / (1 - q)) * dist x (S x) := by
      intro i m him
      have h1 : (S^[m]) x = (S^[m - i]) ((S^[i]) x) := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      have h2 : dist ((S^[i]) x) ((S^[m]) x) ≤ orbitDiam S ((S^[i]) x) (m - i) := by
        rw [h1]
        simpa using dist_iterate_le_orbitDiam ((S^[i]) x) (Nat.zero_le (m - i)) le_rfl
      calc dist ((S^[i]) x) ((S^[m]) x)
          ≤ orbitDiam S ((S^[i]) x) (m - i) := h2
        _ ≤ q ^ i * orbitDiam S x (i + (m - i)) := orbitDiam_iterate_le hq0 hcontr x i (m - i)
        _ ≤ q ^ i * ((1 / (1 - q)) * dist x (S x)) :=
            mul_le_mul_of_nonneg_left (orbitDiam_le_geometric hq0 hq1 hcontr x _)
              (pow_nonneg hq0 i)
        _ = (q ^ i / (1 - q)) * dist x (S x) := by ring
    have hcauchy : CauchySeq (fun i ↦ (S^[i]) x) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hlim0 : Filter.Tendsto (fun i : ℕ ↦ (q ^ i / (1 - q)) * dist x (S x))
          Filter.atTop (nhds 0) := by
        have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
        simpa using (hpow.div_const (1 - q)).mul_const (dist x (S x))
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim0 (ε / 2) (half_pos hε)
      refine ⟨N, fun m hm k hk ↦ ?_⟩
      have hN' : (q ^ N / (1 - q)) * dist x (S x) < ε / 2 := by
        have h0 := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (div_nonneg (pow_nonneg hq0 N) h1q.le)
          dist_nonneg)] at h0
        exact h0
      calc dist ((S^[m]) x) ((S^[k]) x)
          ≤ dist ((S^[m]) x) ((S^[N]) x) + dist ((S^[N]) x) ((S^[k]) x) := dist_triangle _ _ _
        _ = dist ((S^[N]) x) ((S^[m]) x) + dist ((S^[N]) x) ((S^[k]) x) := by rw [dist_comm]
        _ ≤ (q ^ N / (1 - q)) * dist x (S x) + (q ^ N / (1 - q)) * dist x (S x) :=
            add_le_add (hbound N m hm) (hbound N k hk)
        _ < ε / 2 + ε / 2 := add_lt_add hN' hN'
        _ = ε := add_halves ε
    obtain ⟨u, hu_lim⟩ := hcomp.complete hcauchy
    have hu_ev := hud.tendsto_eventuallyEq hu_lim
    rw [Filter.eventually_atTop] at hu_ev
    obtain ⟨N₀, hN₀⟩ := hu_ev
    have hu_fix : S u = u := by
      calc S u = S ((S^[N₀]) x) := by rw [hN₀ N₀ le_rfl]
        _ = (S^[N₀ + 1]) x := (Function.iterate_succ_apply' S N₀ x).symm
        _ = u := hN₀ (N₀ + 1) (Nat.le_succ N₀)
    refine ⟨u, hu_lim, hu_fix, fun i ↦ ?_⟩
    have hshift : Filter.Tendsto (fun k ↦ (S^[i + k]) x) Filter.atTop (nhds u) :=
      Filter.Tendsto.comp hu_lim (by simpa [Nat.add_comm] using Filter.tendsto_add_atTop_nat i)
    have hlim_dist : Filter.Tendsto (fun k ↦ dist ((S^[i]) x) ((S^[i + k]) x))
        Filter.atTop (nhds (dist ((S^[i]) x) u)) :=
      tendsto_const_nhds.dist hshift
    exact le_of_tendsto' hlim_dist fun k ↦ hbound i (i + k) (Nat.le_add_right i k)
  obtain ⟨x₀⟩ := ‹Nonempty Y›
  obtain ⟨u₁, _, hu₁_fix, _⟩ := hex_for x₀
  refine ⟨q, u₁, hq0, hq1, fun x ↦ ?_, ⟨hu₁_fix, fun v hv ↦ huniq v u₁ hv hu₁_fix⟩, fun x i ↦ ?_⟩
  · obtain ⟨ux, hux_lim, hux_fix, _⟩ := hex_for x
    rw [huniq ux u₁ hux_fix hu₁_fix] at hux_lim
    exact hux_lim
  · obtain ⟨ux, _, hux_fix, hux_err⟩ := hex_for x
    rw [huniq ux u₁ hux_fix hu₁_fix] at hux_err
    exact hux_err i

end CiricOrbitBounds

/-- Theorem 5.5 (`\label{GH3.4}`, Theorem 3.4 of `\cite{GayaHema}`): Let $(Y, d, \kappa)$ be a
connected digital metric space with the shortest-path metric $d$, and let $S : Y \to Y$ be a
quasi-contraction with constant $0 \le q < 1$. Then there exists $u_1 \in Y$ such that:
(a) for all $x \in Y$, $\lim_{i \to \infty} S^i x = u_1$;
(b) $u_1$ is the unique fixed point of $S$; and
(c) $d(S^i x, u_1) \le \frac{q^i}{1 - q} d(x, Sx)$ for all $x \in Y$ and $i \in \mathbb{N}$. -/
theorem IsQuasiContraction.existsUnique_fixedPt_shortestPath {Y : Type*} {G : SimpleGraph Y}
    (hG : G.Connected) {S : Y → Y}
    (hS : @IsQuasiContraction Y (shortestPathMetricSpace hG) S) :
    ∃ (q : ℝ) (u₁ : Y), 0 ≤ q ∧ q < 1 ∧
      (∀ x : Y, Filter.Tendsto (fun i ↦ (S^[i]) x) Filter.atTop
        (@nhds Y (shortestPathMetricSpace hG).toUniformSpace.toTopologicalSpace u₁)) ∧
      (S u₁ = u₁ ∧ ∀ v : Y, S v = v → v = u₁) ∧
      (∀ (x : Y) (i : ℕ),
        (G.dist ((S^[i]) x) u₁ : ℝ) ≤ (q ^ i / (1 - q)) * (G.dist x (S x) : ℝ)) :=
  @existsUnique_fixedPt_of_uniformlyDiscrete_quasiContraction Y (shortestPathMetricSpace hG) S
    hG.nonempty (isUniformlyDiscrete_shortestPath hG) hS

/-- Theorem 5.6: Let $(Y, d, \kappa)$ be a connected digital metric
space where $d$ is the shortest-path metric, and let $S : Y \to Y$ be a quasi-contraction. Then
there exists $u \in Y$ such that for every $x \in Y$ there exists $n_0 \in \mathbb{N}$ such that
$i \ge n_0 \implies S^i x = u$, and $u$ is the unique fixed point of $S$. -/
theorem IsQuasiContraction.eventually_iterate_eq_fixedPt_shortestPath {Y : Type*}
    {G : SimpleGraph Y} (hG : G.Connected) {S : Y → Y}
    (hS : @IsQuasiContraction Y (shortestPathMetricSpace hG) S) :
    ∃ u : Y, (∀ x : Y, ∃ n₀ : ℕ, ∀ i ≥ n₀, (S^[i]) x = u) ∧
      (S u = u ∧ ∀ v : Y, S v = v → v = u) := by
  obtain ⟨_, u₁, _, _, hlim, huniq, _⟩ :=
    IsQuasiContraction.existsUnique_fixedPt_shortestPath hG hS
  refine ⟨u₁, fun x ↦ ?_, huniq⟩
  have hev := @IsUniformlyDiscrete.tendsto_eventuallyEq Y (shortestPathMetricSpace hG)
    (isUniformlyDiscrete_shortestPath hG) _ _ (hlim x)
  rw [Filter.eventually_atTop] at hev
  exact hev

end PathLengthContractionsAndQuasiContractions

end Papers.arxiv_2307_04969
