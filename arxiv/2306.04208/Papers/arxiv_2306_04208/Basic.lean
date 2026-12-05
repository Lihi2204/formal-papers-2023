module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenzheng Guo, Jing Zhao, "Two-step
   inertial Bregman alternating structure-adapted proximal gradient descent algorithm for
   nonconvex and nonsmooth problems", arXiv:2306.04208 (v1), https://arxiv.org/abs/2306.04208.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.TrustRegion.ClusterSet
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import PaperLib.Optimization.FirstOrder.ProximalGradient
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Variational Preliminaries, Subdifferentials, and Kurdyka–Łojasiewicz Calculus

This module formalizes Section 2.1–2.2 of Chenzheng Guo and Jing Zhao,
*Two-step inertial Bregman alternating structure-adapted proximal gradient descent algorithm for
nonconvex and nonsmooth problems* (`arXiv:2306.04208v1`).

All definitions and statements use canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
`EuclideanSpace ℝ (Fin d)`, the Euclidean $\ell_2$ product space
`WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))`, Riesz-identified primal
subdifferentials `VariationalAnalysis.innerFrechetSubdiff` and
`VariationalAnalysis.innerLimitingSubdiff`, subdifferential Kurdyka–Łojasiewicz predicates
`VariationalAnalysis.HasLocalSubdiffKLAt` and `VariationalAnalysis.IsSubdiffKLFun`, and
`Optimization.clusterSet`.

## Main declarations

- Euclidean product helpers: `jointPair`, `inner_jointPair`, `norm_jointPair_sq`,
  `tendsto_jointPair_iff`.
- Effective domain, closed functions, and cluster sets: `effDom`, `IsClosedExtendedFun`,
  `mem_clusterSet_iff_strictMono_subseq`.
- Subdifferentials, Fermat's rule, and Descent lemma: `mem_innerFrechetSubdiff_iff_liminf`,
  `innerFrechetSubdiff_eq_empty_of_notMem_effDom`, `mem_innerLimitingSubdiff_iff_seq`,
  `innerFrechetSubdiff_subset_innerLimitingSubdiff_euc`, `convex_innerFrechetSubdiff_euc`,
  `isClosed_innerFrechetSubdiff_euc`, `isClosed_innerLimitingSubdiff_euc`,
  `mem_innerLimitingSubdiff_of_seq_tendsto`, `innerLimitingSubdiff_add_contDiff`,
  `critSet`, `fermat_rule`, `descent_lemma`.
- Kurdyka–Łojasiewicz property and Uniformized KŁ lemma:
  `hasLocalSubdiffKLAt_iff_infDist`, `isSubdiffKLFun_iff_forall_effDom`,
  `uniformized_kl_property`, `satisfiesSubdiffKLOn_power_iff_lojasiewiczProfile`.

## Source correspondence

- `ABPLM.tex`:
  - Section 2 (`\label{sect2}`, lines 221–228): `effDom`, `IsClosedExtendedFun`,
    `mem_clusterSet_iff_strictMono_subseq`.
  - Definition 2.1 (`\label{Def211}`, lines 230–240): `mem_innerFrechetSubdiff_iff_liminf`,
    `innerFrechetSubdiff_eq_empty_of_notMem_effDom`, `mem_innerLimitingSubdiff_iff_seq`.
  - Remark 2.1 (`\label{rem21}`, lines 242–254):
    `innerFrechetSubdiff_subset_innerLimitingSubdiff_euc`, `convex_innerFrechetSubdiff_euc`,
    `isClosed_innerFrechetSubdiff_euc`, `isClosed_innerLimitingSubdiff_euc`,
    `mem_innerLimitingSubdiff_of_seq_tendsto`, `innerLimitingSubdiff_add_contDiff`.
  - Lemma 2.1 (`\label{lem22}`, lines 256–260): `critSet`, `fermat_rule`.
  - Lemma 2.2 (`\label{lem23}`, lines 261–268): `descent_lemma`.
  - Definition 2.2 (`\label{Def21}`, lines 279–287): `hasLocalSubdiffKLAt_iff_infDist`,
    `isSubdiffKLFun_iff_forall_effDom`.
  - Lemma 2.3 (`\label{lem21}`, lines 289–293): `uniformized_kl_property`.

## Formalization Notes

None in this module (the standard convention that a local minimum of an extended-real objective
lies in its effective domain is stated explicitly in `fermat_rule`; see
`README.md#formalization-notes` for Section 3–4
notes).
-/

public section

namespace Papers.arxiv_2306_04208

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

/-! ### Euclidean $\ell_2$ Product Space Helpers -/

section JointProduct

/-- Bundles `x ∈ ℝⁿ` and `y ∈ ℝᵐ` into the Euclidean $\ell_2$ product space
`WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))`. -/
def jointPair {n m : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  WithLp.toLp 2 (x, y)

theorem jointPair_def {n m : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    jointPair x y = WithLp.toLp 2 (x, y) := by
  rfl

@[simp, grind =]
theorem jointPair_fst {n m : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    (jointPair x y).fst = x := by
  rfl

@[simp, grind =]
theorem jointPair_snd {n m : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    (jointPair x y).snd = y := by
  rfl

@[simp, grind =]
theorem jointPair_eta {n m : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    jointPair z.fst z.snd = z := by
  rfl

@[simp]
theorem jointPair_zero {n m : ℕ} :
    jointPair (0 : EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  rfl

@[simp]
theorem jointPair_add {n m : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    jointPair (x₁ + x₂) (y₁ + y₂) = jointPair x₁ y₁ + jointPair x₂ y₂ := by
  rfl

@[simp]
theorem jointPair_sub {n m : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    jointPair (x₁ - x₂) (y₁ - y₂) = jointPair x₁ y₁ - jointPair x₂ y₂ := by
  rfl

@[simp]
theorem jointPair_neg {n m : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    jointPair (-x) (-y) = -jointPair x y := by
  rfl

@[simp]
theorem jointPair_smul {n m : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    jointPair (c • x) (c • y) = c • jointPair x y := by
  rfl

@[simp]
theorem jointPair_eq_iff {n m : ℕ} {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    {y₁ y₂ : EuclideanSpace ℝ (Fin m)} :
    jointPair x₁ y₁ = jointPair x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun z ↦ z.fst) h,
      by simpa using congrArg (fun z ↦ z.snd) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Inner product on the $\ell_2$ joint space splits into the sum of block inner products. -/
theorem inner_jointPair {n m : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    ⟪jointPair x₁ y₁, jointPair x₂ y₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ := by
  rw [jointPair_def, jointPair_def, WithLp.prod_inner_apply]

/-- Squared Euclidean norm on the $\ell_2$ joint space equals `‖x‖ ^ 2 + ‖y‖ ^ 2`. -/
@[simp]
theorem norm_jointPair_sq {n m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖jointPair x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_jointPair, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

private lemma norm_joint_sq {n m : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 := by
  simpa using norm_jointPair_sq z.fst z.snd

/-- First-block norm bound `‖x‖ ≤ ‖jointPair x y‖`. -/
theorem norm_fst_le_jointPair {n m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖x‖ ≤ ‖jointPair x y‖ := by
  nlinarith [norm_jointPair_sq x y, sq_nonneg ‖y‖, norm_nonneg x, norm_nonneg (jointPair x y)]

/-- Second-block norm bound `‖y‖ ≤ ‖jointPair x y‖`. -/
theorem norm_snd_le_jointPair {n m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖y‖ ≤ ‖jointPair x y‖ := by
  nlinarith [norm_jointPair_sq x y, sq_nonneg ‖x‖, norm_nonneg y, norm_nonneg (jointPair x y)]

/-- Triangle bound `‖jointPair x y‖ ≤ ‖x‖ + ‖y‖`. -/
theorem norm_jointPair_le_add {n m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖jointPair x y‖ ≤ ‖x‖ + ‖y‖ := by
  have hsq : ‖jointPair x y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
    rw [norm_jointPair_sq]
    nlinarith [norm_nonneg x, norm_nonneg y]
  nlinarith [norm_nonneg (jointPair x y), norm_nonneg x, norm_nonneg y]

/-- Continuity of the first coordinate projection on the $\ell_2$ joint space. -/
theorem continuous_joint_fst {n m : ℕ} :
    Continuous (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦ z.fst) :=
  continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))).continuous

/-- Continuity of the second coordinate projection on the $\ell_2$ joint space. -/
theorem continuous_joint_snd {n m : ℕ} :
    Continuous (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦ z.snd) :=
  continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))).continuous

/-- Continuity of `jointPair` from the product topology into the $\ell_2$ joint space. -/
theorem continuous_jointPair_uncurry {n m : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      jointPair p.1 p.2) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))).symm.continuous.congr fun p ↦ by
      rw [jointPair_def]
      rfl

/-- Componentwise convergence characterization in the $\ell_2$ joint space. -/
theorem tendsto_jointPair_iff {ι : Type*} {l : Filter ι} {n m : ℕ}
    {x : ι → EuclideanSpace ℝ (Fin n)} {y : ι → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {y₀ : EuclideanSpace ℝ (Fin m)} :
    Tendsto (fun k ↦ jointPair (x k) (y k)) l (𝓝 (jointPair x₀ y₀)) ↔
      Tendsto x l (𝓝 x₀) ∧ Tendsto y l (𝓝 y₀) := by
  refine ⟨fun h ↦
    ⟨((continuous_joint_fst.tendsto (jointPair x₀ y₀)).comp h).congr fun k ↦ jointPair_fst _ _,
      ((continuous_joint_snd.tendsto (jointPair x₀ y₀)).comp h).congr fun k ↦ jointPair_snd _ _⟩,
    fun ⟨hx, hy⟩ ↦ ?_⟩
  exact (continuous_jointPair_uncurry.tendsto (x₀, y₀)).comp (hx.prodMk_nhds hy)

end JointProduct

/-! ### Effective Domain, Properness, Closed Functions, and Cluster Sets -/

section DomainAndCluster

/-- Effective domain `dom f = {x | f(x) < +∞}` of an extended-real function `f : E → EReal`. -/
def effDom {E : Type*} (f : E → EReal) : Set E :=
  {x | f x ≠ ⊤}

theorem effDom_def {E : Type*} (f : E → EReal) :
    effDom f = {x | f x ≠ ⊤} := by
  rfl

@[simp, grind =]
theorem mem_effDom_iff {E : Type*} {f : E → EReal} {x : E} :
    x ∈ effDom f ↔ f x ≠ ⊤ := by
  rfl

/-- Characterization of `effDom` via strict upper bound `f x < ⊤`. -/
theorem mem_effDom_iff_lt_top {E : Type*} {f : E → EReal} {x : E} :
    x ∈ effDom f ↔ f x < ⊤ := by
  rw [mem_effDom_iff, lt_top_iff_ne_top]

/-- `TauCeti.IsProper f` holds iff `f` never takes `⊥` (`-∞`) and `effDom f` is nonempty. -/
theorem isProper_iff_nonempty_effDom {E : Type*} {f : E → EReal} :
    TauCeti.IsProper f ↔ (∀ x, f x ≠ ⊥) ∧ (effDom f).Nonempty := by
  rw [TauCeti.isProper_iff, effDom_def]
  rfl

/-- If `f` never takes `⊥` and `x ∈ effDom f`, then `f x = ((f x).toReal : EReal)`. -/
theorem coe_toReal_of_mem_effDom {E : Type*} {f : E → EReal} {x : E}
    (hbot : ∀ z, f z ≠ ⊥) (hx : x ∈ effDom f) :
    ((f x).toReal : EReal) = f x :=
  EReal.coe_toReal (mem_effDom_iff.1 hx) (hbot x)

/-- A function `f : E → EReal` is a *closed extended-real function* if `effDom f` is closed and
`f` is lower semicontinuous on `effDom f`. -/
def IsClosedExtendedFun {E : Type*} [TopologicalSpace E] (f : E → EReal) : Prop :=
  IsClosed (effDom f) ∧ LowerSemicontinuousOn f (effDom f)

theorem isClosedExtendedFun_def {E : Type*} [TopologicalSpace E] (f : E → EReal) :
    IsClosedExtendedFun f = (IsClosed (effDom f) ∧ LowerSemicontinuousOn f (effDom f)) := by
  rfl

@[simp, grind =]
theorem isClosedExtendedFun_iff {E : Type*} [TopologicalSpace E] {f : E → EReal} :
    IsClosedExtendedFun f ↔ IsClosed (effDom f) ∧ LowerSemicontinuousOn f (effDom f) := by
  rfl

/-- Every closed extended-real function is globally lower semicontinuous on `E`. -/
theorem IsClosedExtendedFun.lowerSemicontinuous {E : Type*} [TopologicalSpace E] {f : E → EReal}
    (hf : IsClosedExtendedFun f) : LowerSemicontinuous f := by
  rw [isClosedExtendedFun_iff] at hf
  intro x b hb
  by_cases hx : x ∈ effDom f
  · have hwithin := hf.2 x hx b hb
    rw [eventually_nhdsWithin_iff] at hwithin
    filter_upwards [hwithin] with y hy
    by_cases hy_dom : y ∈ effDom f
    · exact hy hy_dom
    · rw [mem_effDom_iff, not_not] at hy_dom
      rw [hy_dom]
      exact hb.trans_le le_top
  · have hx_top : f x = ⊤ := not_ne_iff.1 (mt mem_effDom_iff.2 hx)
    have hopen : IsOpen (effDom f)ᶜ := hf.1.isOpen_compl
    filter_upwards [hopen.mem_nhds hx] with y hy
    have hy_top : f y = ⊤ := not_ne_iff.1 (mt mem_effDom_iff.2 hy)
    rwa [hy_top, ← hx_top]

/-- Continuity of `f : E → EReal` on `effDom f` (when `∀ x, f x ≠ ⊥`) is equivalent to continuity
of its real-valued trace `x ↦ (f x).toReal` on `effDom f`. -/
theorem continuousOn_effDom_iff_toReal {E : Type*} [TopologicalSpace E] {f : E → EReal}
    (hbot : ∀ x, f x ≠ ⊥) :
    ContinuousOn f (effDom f) ↔ ContinuousOn (fun x ↦ (f x).toReal) (effDom f) := by
  constructor
  · intro hf
    refine EReal.continuousOn_toReal.comp hf fun x hx hmem ↦ ?_
    rcases Set.mem_insert_iff.1 hmem with hfx | htop
    · exact hbot x hfx
    · exact mem_effDom_iff.1 hx (Set.mem_singleton_iff.1 htop)
  · intro hf
    have hcoe : ContinuousOn (fun x ↦ ((f x).toReal : EReal)) (effDom f) :=
      continuous_coe_real_ereal.comp_continuousOn hf
    exact hcoe.congr fun x hx ↦ (coe_toReal_of_mem_effDom hbot hx).symm

/-- Subsequential characterization of the limit set `Optimization.clusterSet u` (`ω(x_k)` /
`ℒ(z_0)`): in a first-countable space, `x ∈ clusterSet u` iff there exists a strictly increasing
index sequence `φ : ℕ → ℕ` such that `u (φ j) → x` as `j → ∞`. -/
theorem mem_clusterSet_iff_strictMono_subseq {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {u : ℕ → X} {x : X} :
    x ∈ Optimization.clusterSet u ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) := by
  rw [Optimization.mem_clusterSet_iff]
  refine ⟨subseq_tendsto_of_neBot, fun ⟨φ, hφ, hlim⟩ ↦ ?_⟩
  rw [MapClusterPt]
  exact ClusterPt.mono hlim.mapClusterPt
    (by rw [← Filter.map_map]; exact Filter.map_mono hφ.tendsto_atTop)

end DomainAndCluster

/-! ### Subdifferentials, Fermat's Rule, and Descent Lemma -/

section Subdifferentials

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Outside `effDom f`, the primal Fréchet subdifferential `innerFrechetSubdiff f x` is empty. -/
theorem innerFrechetSubdiff_eq_empty_of_notMem_effDom {f : H → EReal} {x : H}
    (hx : x ∉ effDom f) :
    VariationalAnalysis.innerFrechetSubdiff f x = ∅ := by
  have hx_top : f x = ⊤ := not_ne_iff.1 (mt mem_effDom_iff.2 hx)
  ext v
  simp [VariationalAnalysis.frechetSubdiff_of_eq_top hx_top]

/-- Outside `effDom f`, the primal limiting subdifferential `innerLimitingSubdiff f x` is empty. -/
theorem innerLimitingSubdiff_eq_empty_of_notMem_effDom {f : H → EReal} {x : H}
    (hx : x ∉ effDom f) :
    VariationalAnalysis.innerLimitingSubdiff f x = ∅ := by
  have hx_top : f x = ⊤ := not_ne_iff.1 (mt mem_effDom_iff.2 hx)
  ext v
  simp [VariationalAnalysis.limitingSubdiff_eq_empty_of_eq_top hx_top]

/-- Equivalence of `VariationalAnalysis.innerFrechetSubdiff f x` at `x ∈ effDom f` (for `f` never
taking `-∞`) with the difference-quotient `liminf` inequality
`0 ≤ liminf_{y → x, y ≠ x} (f(y) - f(x) - ⟨v, y - x⟩) / ‖x - y‖`. -/
theorem mem_innerFrechetSubdiff_iff_liminf {f : H → EReal} {x v : H}
    (hbot : ∀ z, f z ≠ ⊥) (hx : x ∈ effDom f) :
    v ∈ VariationalAnalysis.innerFrechetSubdiff f x ↔
      (0 : EReal) ≤ Filter.liminf
        (fun y ↦ (f y - (((f x).toReal + ⟪v, y - x⟫_ℝ : ℝ) : EReal)) /
          ((‖x - y‖ : ℝ) : EReal)) (𝓝[≠] x) := by
  let q : H → EReal := fun y ↦
    (f y - (((f x).toReal + ⟪v, y - x⟫_ℝ : ℝ) : EReal)) / ((‖x - y‖ : ℝ) : EReal)
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, VariationalAnalysis.mem_frechetSubdiff_iff]
  simp only [hbot x, ne_eq, not_false_eq_true, mem_effDom_iff.1 hx, true_and]
  have hstep : ∀ ε : ℝ, 0 < ε →
      (∀ᶠ y in 𝓝 x, (((f x).toReal + (innerSL ℝ v) (y - x) - ε * ‖y - x‖ : ℝ) : EReal) ≤ f y) →
      ∀ᶠ y in 𝓝[≠] x, ((-ε : ℝ) : EReal) ≤ q y := fun ε hε h ↦ by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds h, self_mem_nhdsWithin] with y hy hne
    have hn_pos : 0 < ‖x - y‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm (Set.mem_compl_singleton_iff.1 hne)))
    have hn_symm : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
    cases hfy : f y with
    | bot => exact absurd hfy (hbot y)
    | top =>
      dsimp only [q]
      rw [hfy, EReal.top_sub_coe,
        EReal.top_div_of_pos_ne_top (EReal.coe_pos.2 hn_pos) (EReal.coe_ne_top _)]
      exact le_top
    | coe ry =>
      rw [hfy, EReal.coe_le_coe_iff] at hy
      change (f x).toReal + ⟪v, y - x⟫_ℝ - ε * ‖y - x‖ ≤ ry at hy
      rw [hn_symm] at hy
      dsimp only [q]
      rw [hfy, ← EReal.coe_sub, ← EReal.coe_div, EReal.coe_le_coe_iff, le_div_iff₀ hn_pos]
      linarith
  constructor
  · intro h
    rw [Filter.liminf_eq]
    refine le_sSup_iff.2 fun b hb ↦ ?_
    by_cases hb0 : (0 : EReal) ≤ b
    · exact hb0
    · push Not at hb0
      cases b with
      | top => exact absurd hb0 (not_lt_of_ge le_top)
      | bot =>
        have h1 : ((-1 : ℝ) : EReal) ≤ ⊥ := hb (hstep 1 zero_lt_one (h 1 zero_lt_one))
        exact absurd h1 (not_le_of_gt (EReal.bot_lt_coe (-1)))
      | coe r =>
        have hr_neg : r < 0 := by exact_mod_cast hb0
        have hle2 : ((-(-r / 2) : ℝ) : EReal) ≤ (r : EReal) :=
          hb (hstep (-r / 2) (by linarith) (h (-r / 2) (by linarith)))
        have hr_le2 : -(-r / 2) ≤ r := EReal.coe_le_coe_iff.1 hle2
        linarith
  · intro hlim ε hε
    have hlt : ((-ε / 2 : ℝ) : EReal) < Filter.liminf q (𝓝[≠] x) := by
      have hneg : ((-ε / 2 : ℝ) : EReal) < ((0 : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.2 (by linarith)
      exact hneg.trans_le hlim
    rw [Filter.liminf_eq, lt_sSup_iff] at hlt
    obtain ⟨a, ha_ev, ha_gt⟩ := hlt
    rw [Set.mem_ofPred_eq, eventually_nhdsWithin_iff] at ha_ev
    filter_upwards [ha_ev] with y hy
    by_cases hyeq : y = x
    · subst hyeq
      simp only [sub_self, map_zero, norm_zero, mul_zero, add_zero, sub_zero]
      rw [coe_toReal_of_mem_effDom hbot hx]
    · have hqy : ((-ε / 2 : ℝ) : EReal) ≤ q y := ha_gt.le.trans (hy hyeq)
      have hn_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hyeq))
      have hn_symm : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
      cases hfy : f y with
      | bot => exact absurd hfy (hbot y)
      | top => exact le_top
      | coe ry =>
        dsimp only [q] at hqy
        rw [hfy, ← EReal.coe_sub, ← EReal.coe_div, EReal.coe_le_coe_iff,
          le_div_iff₀ hn_pos] at hqy
        rw [EReal.coe_le_coe_iff]
        change (f x).toReal + ⟪v, y - x⟫_ℝ - ε * ‖y - x‖ ≤ ry
        rw [hn_symm]
        nlinarith

/-- Sequential characterization of the limiting subdifferential `innerLimitingSubdiff f x` in a
complete inner product space (Definition 2.1(ii)). -/
theorem mem_innerLimitingSubdiff_iff_seq [CompleteSpace H] {f : H → EReal} {x v : H}
    (hbot : ∀ z, f z ≠ ⊥) :
    v ∈ VariationalAnalysis.innerLimitingSubdiff f x ↔
      x ∈ effDom f ∧ ∃ (u w : ℕ → H),
        (∀ k, w k ∈ VariationalAnalysis.innerFrechetSubdiff f (u k)) ∧
          Tendsto u atTop (𝓝 x) ∧
          Tendsto (fun k ↦ (f (u k)).toReal) atTop (𝓝 (f x).toReal) ∧
          Tendsto w atTop (𝓝 v) := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq]
  simp [mem_effDom_iff, hbot x]

/-- Every Fréchet subgradient belongs to the limiting subdifferential (Remark 2.1(a)). -/
theorem innerFrechetSubdiff_subset_innerLimitingSubdiff_euc (f : H → EReal) (x : H) :
    VariationalAnalysis.innerFrechetSubdiff f x ⊆
      VariationalAnalysis.innerLimitingSubdiff f x :=
  VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff f x

/-- Convexity of the Fréchet subdifferential `innerFrechetSubdiff f x` (Remark 2.1(a)). -/
theorem convex_innerFrechetSubdiff_euc (f : H → EReal) (x : H) :
    Convex ℝ (VariationalAnalysis.innerFrechetSubdiff f x) :=
  VariationalAnalysis.convex_innerFrechetSubdiff f x

/-- Closedness of the Fréchet subdifferential `innerFrechetSubdiff f x` (Remark 2.1(a)). -/
theorem isClosed_innerFrechetSubdiff_euc (f : H → EReal) (x : H) :
    IsClosed (VariationalAnalysis.innerFrechetSubdiff f x) :=
  VariationalAnalysis.isClosed_innerFrechetSubdiff f x

/-- Closedness of the limiting subdifferential `innerLimitingSubdiff f x` (Remark 2.1(a)). -/
theorem isClosed_innerLimitingSubdiff_euc (f : H → EReal) (x : H) :
    IsClosed (VariationalAnalysis.innerLimitingSubdiff f x) :=
  VariationalAnalysis.isClosed_innerLimitingSubdiff f x

/-- Sequential graph closedness of `innerLimitingSubdiff` (Remark 2.1(b)): if `v_k ∈ ∂f(x_k)`,
`(x_k, v_k) → (x, v)`, `x ∈ effDom f`, and `(f(x_k)).toReal → (f(x)).toReal`, then `v ∈ ∂f(x)`. -/
theorem mem_innerLimitingSubdiff_of_seq_tendsto {f : H → EReal} {x v : H} {u w : ℕ → H}
    (hbot : f x ≠ ⊥) (hx : x ∈ effDom f)
    (hw : ∀ k, w k ∈ VariationalAnalysis.innerLimitingSubdiff f (u k))
    (hu : Tendsto u atTop (𝓝 x))
    (hf : Tendsto (fun k ↦ (f (u k)).toReal) atTop (𝓝 (f x).toReal))
    (hv : Tendsto w atTop (𝓝 v)) :
    v ∈ VariationalAnalysis.innerLimitingSubdiff f x :=
  VariationalAnalysis.mem_limitingSubdiff_of_tendsto hbot (mem_effDom_iff.1 hx) hw hu hf
    (((innerSL ℝ).continuous.tendsto v).comp hv)

/-- Smooth perturbation rule for `innerLimitingSubdiff` (Remark 2.1(c)): if `h : H → ℝ` is `C¹`,
then `v ∈ ∂(f + h)(x) ↔ v - ∇h(x) ∈ ∂f(x)`. -/
theorem mem_innerLimitingSubdiff_add_contDiff_iff [CompleteSpace H] {f : H → EReal} {h : H → ℝ}
    {x v : H} (hh : ContDiff ℝ 1 h) :
    v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ f z + (h z : EReal)) x ↔
      v - gradient h x ∈ VariationalAnalysis.innerLimitingSubdiff f x := by
  have hgrad : fderiv ℝ h x = innerSL ℝ (gradient h x) :=
    (hh.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt.fderiv
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hh.contDiffAt,
    hgrad, ← map_sub, VariationalAnalysis.mem_innerLimitingSubdiff_iff]

/-- Set-level smooth perturbation identity `∂(f + h)(x) = ∂f(x) + {∇h(x)}` (Remark 2.1(c)). -/
theorem innerLimitingSubdiff_add_contDiff [CompleteSpace H] (f : H → EReal) {h : H → ℝ}
    (hh : ContDiff ℝ 1 h) (x : H) :
    VariationalAnalysis.innerLimitingSubdiff (fun z ↦ f z + (h z : EReal)) x =
      (fun u ↦ u + gradient h x) '' VariationalAnalysis.innerLimitingSubdiff f x := by
  ext v
  rw [mem_innerLimitingSubdiff_add_contDiff_iff hh, mem_image]
  exact ⟨fun hv ↦ ⟨v - gradient h x, hv, sub_add_cancel v (gradient h x)⟩,
    fun ⟨u, hu, huv⟩ ↦ by rwa [← huv, add_sub_cancel_right]⟩

/-- Set of limiting-critical points `crit f = {x | 0 ∈ ∂f(x)}`. -/
def critSet (f : H → EReal) : Set H :=
  {x | (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff f x}

theorem critSet_def (f : H → EReal) :
    critSet f = {x | (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff f x} := by
  rfl

@[simp, grind =]
theorem mem_critSet_iff {f : H → EReal} {x : H} :
    x ∈ critSet f ↔ (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff f x := by
  rfl

/-- Every critical point of `f` lies in `effDom f`. -/
theorem mem_effDom_of_mem_critSet {f : H → EReal} {x : H} (hx : x ∈ critSet f) :
    x ∈ effDom f :=
  mem_effDom_iff.2 (VariationalAnalysis.ne_top_of_mem_limitingSubdiff (mem_critSet_iff.1 hx))

/-- **Fermat's rule**: if `f : H → EReal` never takes `-∞` and attains a local
minimum at `xStar ∈ effDom f`, then `0 ∈ ∂f(xStar)` (`xStar ∈ critSet f`). -/
theorem fermat_rule {f : H → EReal} {xStar : H}
    (hbot : ∀ x, f x ≠ ⊥) (hx : xStar ∈ effDom f) (hmin : IsLocalMin f xStar) :
    (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff f xStar := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, map_zero]
  exact VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin (hbot xStar)
    (mem_effDom_iff.1 hx) hmin

/-- Global minimizer corollary of Fermat's rule: if `f` never takes `-∞` and `xStar ∈ effDom f`
minimizes `f` globally (`IsMinOn f Set.univ xStar`), then `0 ∈ ∂f(xStar)`. -/
theorem fermat_rule_of_isMinOn_univ {f : H → EReal} {xStar : H}
    (hbot : ∀ x, f x ≠ ⊥) (hx : xStar ∈ effDom f) (hmin : IsMinOn f Set.univ xStar) :
    (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff f xStar :=
  fermat_rule hbot hx (hmin.isLocalMin Filter.univ_mem)

/-- **Descent lemma** (`\label{lem23}`, eq. `(2.2)`): if `h : H → ℝ` is differentiable on a
complete inner product space `H` with `Lh`-Lipschitz gradient `∇h`, then
`h(u) ≤ h(v) + ⟨u - v, ∇h(v)⟩ + (Lh / 2) * ‖u - v‖ ^ 2` for all `u, v ∈ H`. -/
theorem descent_lemma [CompleteSpace H] {h : H → ℝ} {Lh : ℝ}
    (hh : Differentiable ℝ h)
    (hlip : ∀ u v : H, ‖gradient h u - gradient h v‖ ≤ Lh * ‖u - v‖) (u v : H) :
    h u ≤ h v + ⟪u - v, gradient h v⟫_ℝ + (Lh / 2) * ‖u - v‖ ^ 2 := by
  have h1 := TauCeti.apply_le_add_inner_add_div_norm_sq
    (fun z ↦ (hh z).hasGradientAt.hasFDerivAt) hlip v u
  rwa [real_inner_comm (u - v) (gradient h v)] at h1

end Subdifferentials

/-! ### Kurdyka–Łojasiewicz Property and Uniformized KŁ Lemma -/

section KurdykaLojasiewicz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For any function `f : H → EReal` never taking `-∞`, `VariationalAnalysis.IsSubdiffKLFun f` is
equivalent to satisfying `HasLocalSubdiffKLAt f x` at *every* point `x ∈ effDom f`
(Definition 2.2(ii)). -/
theorem isSubdiffKLFun_iff_forall_effDom {f : H → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    VariationalAnalysis.IsSubdiffKLFun f ↔
      ∀ x ∈ effDom f, VariationalAnalysis.HasLocalSubdiffKLAt f x := by
  rw [VariationalAnalysis.isSubdiffKLFun_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hne ↦ h x
    (let ⟨_, hξ⟩ := hne; mem_effDom_iff.2 (VariationalAnalysis.ne_top_of_mem_limitingSubdiff hξ))⟩
  by_cases hne : (VariationalAnalysis.limitingSubdiff f x).Nonempty
  · exact h x hne
  · refine VariationalAnalysis.hasLocalSubdiffKLAt_of_zero_notMem_limitingSubdiff
      (hbot x) (mem_effDom_iff.1 hx) ?_
    intro h0
    exact hne ⟨0, h0⟩

section CompleteKL

variable [CompleteSpace H]

private lemma innerSL_image_innerLimitingSubdiff (f : H → EReal) (x : H) :
    (InnerProductSpace.toDual ℝ H) '' VariationalAnalysis.innerLimitingSubdiff f x =
      VariationalAnalysis.limitingSubdiff f x := by
  ext ξ
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact hg
  · intro hξ
    refine ⟨(InnerProductSpace.toDual ℝ H).symm ξ, ?_,
      (InnerProductSpace.toDual ℝ H).apply_symm_apply ξ⟩
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff]
    change (InnerProductSpace.toDual ℝ H) ((InnerProductSpace.toDual ℝ H).symm ξ) ∈ _
    rwa [(InnerProductSpace.toDual ℝ H).apply_symm_apply]

/-- Primal `infDist` form of `SatisfiesSubdiffKLOn`: on any point `x ∈ U` with
`(f x).toReal ∈ (c_star, c_star + η)` and nonempty `innerLimitingSubdiff f x`,
`1 ≤ deriv ψ ((f x).toReal - c_star) * Metric.infDist 0 (innerLimitingSubdiff f x)`. -/
theorem one_le_deriv_mul_infDist_of_satisfiesSubdiffKLOn {f : H → EReal} {U : Set H}
    {c_star η : ℝ} {ψ : ℝ → ℝ}
    (hkl : VariationalAnalysis.SatisfiesSubdiffKLOn f U c_star η ψ)
    {x : H} (hxU : x ∈ U) (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤)
    (hval : (f x).toReal ∈ Set.Ioo c_star (c_star + η))
    (hne : (VariationalAnalysis.innerLimitingSubdiff f x).Nonempty) :
    1 ≤ deriv ψ ((f x).toReal - c_star) *
      Metric.infDist (0 : H) (VariationalAnalysis.innerLimitingSubdiff f x) := by
  have hne_dual : (VariationalAnalysis.limitingSubdiff f x).Nonempty := by
    rcases hne with ⟨g, hg⟩
    exact ⟨innerSL ℝ g, hg⟩
  have hc_pos : 0 < deriv ψ ((f x).toReal - c_star) :=
    hkl.1.deriv_pos ⟨sub_pos.2 hval.1, by linarith [hval.2]⟩
  have hdual := (VariationalAnalysis.infDist_zero_limitingSubdiff_iff_forall_le hne_dual
    hc_pos.le).1 (hkl.2 x hxU hbot htop hval)
  rwa [← innerSL_image_innerLimitingSubdiff f x, VariationalAnalysis.infDist_zero_image_toDual]
    at hdual

/-- Equivalence of `HasLocalSubdiffKLAt f xStar` with the primal `Metric.infDist` formulation of
Definition 2.2(i). -/
theorem hasLocalSubdiffKLAt_iff_infDist {f : H → EReal} {xStar : H} :
    VariationalAnalysis.HasLocalSubdiffKLAt f xStar ↔
      f xStar ≠ ⊥ ∧ xStar ∈ effDom f ∧
        ∃ U ∈ 𝓝 xStar, ∃ η ψ, TauCeti.IsDesingularizingOn η ψ ∧
          ∀ x ∈ U, f x ≠ ⊥ → x ∈ effDom f →
            (f x).toReal ∈ Set.Ioo (f xStar).toReal ((f xStar).toReal + η) →
            (VariationalAnalysis.innerLimitingSubdiff f x).Nonempty →
              1 ≤ deriv ψ ((f x).toReal - (f xStar).toReal) *
                Metric.infDist (0 : H) (VariationalAnalysis.innerLimitingSubdiff f x) := by
  rw [VariationalAnalysis.hasLocalSubdiffKLAt_iff, mem_effDom_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun U ↦
    and_congr_right fun _ ↦ exists_congr fun η ↦ exists_congr fun ψ ↦ ?_
  rw [VariationalAnalysis.satisfiesSubdiffKLOn_iff]
  refine and_congr_right fun hdes ↦ ⟨fun h x hxU hbot hxdom hval hne ↦
    one_le_deriv_mul_infDist_of_satisfiesSubdiffKLOn ⟨hdes, h⟩ hxU hbot
      (mem_effDom_iff.1 hxdom) hval hne,
    fun h x hxU hbot htop hval ξ hξ ↦ ?_⟩
  let g : H := (InnerProductSpace.toDual ℝ H).symm ξ
  have hg : g ∈ VariationalAnalysis.innerLimitingSubdiff f x := by
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff]
    change (InnerProductSpace.toDual ℝ H) g ∈ _
    simpa [g] using hξ
  have h1 := h x hxU hbot (mem_effDom_iff.2 htop) hval ⟨g, hg⟩
  have hle : Metric.infDist (0 : H) (VariationalAnalysis.innerLimitingSubdiff f x) ≤ ‖ξ‖ := by
    have hd : Metric.infDist (0 : H) (VariationalAnalysis.innerLimitingSubdiff f x) ≤
        dist (0 : H) g := Metric.infDist_le_dist_of_mem hg
    simpa [dist_zero_left, g, LinearIsometryEquiv.norm_map] using hd
  have hc_pos : 0 < deriv ψ ((f x).toReal - (f xStar).toReal) :=
    hdes.deriv_pos ⟨sub_pos.2 hval.1, by linarith [hval.2]⟩
  exact h1.trans (mul_le_mul_of_nonneg_left hle hc_pos.le)

/-- **Uniformized Kurdyka–Łojasiewicz property**: if `Ω` is a nonempty compact
set on which `f` takes a constant finite value `c_star` and `f` satisfies the KŁ property at each
point of `Ω`, then there exist `ε > 0`, `η > 0`, and a desingularizing function `φ` such that both
`SatisfiesSubdiffKLOn` and the primal `infDist` KŁ inequality hold on
`{x | Metric.infDist x Ω < ε}`. -/
theorem uniformized_kl_property {f : H → EReal} {Ω : Set H} {c_star : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hconst : ∀ x ∈ Ω, f x = (c_star : EReal))
    (hkl : ∀ x ∈ Ω, VariationalAnalysis.HasLocalSubdiffKLAt f x) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ φ : ℝ → ℝ,
      TauCeti.IsDesingularizingOn η φ ∧
      VariationalAnalysis.SatisfiesSubdiffKLOn f {x : H | Metric.infDist x Ω < ε} c_star η φ ∧
      ∀ x, Metric.infDist x Ω < ε → f x ≠ ⊥ → x ∈ effDom f →
        (f x).toReal ∈ Set.Ioo c_star (c_star + η) →
        (VariationalAnalysis.innerLimitingSubdiff f x).Nonempty →
          1 ≤ deriv φ ((f x).toReal - c_star) *
            Metric.infDist (0 : H) (VariationalAnalysis.innerLimitingSubdiff f x) := by
  obtain ⟨ε, hε, η, φ, hsat⟩ :=
    VariationalAnalysis.exists_uniform_subdiffKL_of_isCompact hΩ_comp hΩ_ne hconst hkl
  exact ⟨ε, hε, η, hsat.1.eta_pos, φ, hsat.1, hsat,
    fun x hx hbot hxdom hval hne ↦
      one_le_deriv_mul_infDist_of_satisfiesSubdiffKLOn hsat hx hbot
        (mem_effDom_iff.1 hxdom) hval hne⟩

end CompleteKL

/-- Equivalence of `SatisfiesSubdiffKLOn` for the power profile `t ↦ (C / θ) * t ^ θ` (`θ ∈ (0, 1]`,
`C > 0`) with `TauCeti.lojasiewiczProfile C (1 - θ)`. -/
theorem satisfiesSubdiffKLOn_power_iff_lojasiewiczProfile {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {U : Set E} {c_star η C θ : ℝ}
    (hη : 0 < η) (hC : 0 < C) (hθ : θ ∈ Set.Ioc 0 1) :
    VariationalAnalysis.SatisfiesSubdiffKLOn f U c_star η (fun t ↦ (C / θ) * t ^ θ) ↔
      VariationalAnalysis.SatisfiesSubdiffKLOn f U c_star η
        (TauCeti.lojasiewiczProfile C (1 - θ)) := by
  have h1θ : 1 - θ ∈ Set.Ico 0 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hdes_loj : TauCeti.IsDesingularizingOn η (TauCeti.lojasiewiczProfile C (1 - θ)) :=
    TauCeti.isDesingularizingOn_lojasiewiczProfile hη hC h1θ
  have heq_Ico : Set.EqOn (fun t : ℝ ↦ (C / θ) * t ^ θ)
      (TauCeti.lojasiewiczProfile C (1 - θ)) (Set.Ico 0 η) := fun t ht ↦ by
    rw [TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg h1θ.2 ht.1, sub_sub_cancel]
  have hev_eq : ∀ r : ℝ, 0 < r →
      (fun t : ℝ ↦ (C / θ) * t ^ θ) =ᶠ[𝓝 r] TauCeti.lojasiewiczProfile C (1 - θ) := fun r hr ↦ by
    filter_upwards [lt_mem_nhds hr] with t ht
    rw [TauCeti.lojasiewiczProfile_of_pos ht, sub_sub_cancel]
  have hdes_pow : TauCeti.IsDesingularizingOn η (fun t ↦ (C / θ) * t ^ θ) := by
    rw [TauCeti.isDesingularizingOn_iff]
    refine ⟨hη, ?_, hdes_loj.continuousOn.congr heq_Ico,
      hdes_loj.concaveOn.congr heq_Ico.symm, fun r hr ↦ ?_⟩
    · rw [Real.zero_rpow hθ.1.ne', mul_zero]
    · have hfeq := hev_eq r hr.1
      rw [hfeq.differentiableAt_iff, hfeq.deriv_eq]
      exact ⟨hdes_loj.differentiableAt hr, hdes_loj.deriv_pos hr⟩
  rw [VariationalAnalysis.satisfiesSubdiffKLOn_iff, VariationalAnalysis.satisfiesSubdiffKLOn_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨hdes_loj, fun x hx hbot htop hval ξ hξ ↦ ?_⟩,
    fun ⟨_, h⟩ ↦ ⟨hdes_pow, fun x hx hbot htop hval ξ hξ ↦ ?_⟩⟩
  · rw [← (hev_eq _ (sub_pos.2 hval.1)).deriv_eq]
    exact h x hx hbot htop hval ξ hξ
  · rw [(hev_eq _ (sub_pos.2 hval.1)).deriv_eq]
    exact h x hx hbot htop hval ξ hξ

end KurdykaLojasiewicz

end Papers.arxiv_2306_04208
