module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, Xuemei Liu, "An Inexact
   Deflected Subgradient Algorithm in Infinite Dimensional spaces", arXiv:2302.02072,
   https://arxiv.org/abs/2302.02072v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Papers.arxiv_2302_02072.WeakCompactness

import PaperLib.Analysis.NormedSpace.WeakTopology
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Primal–Dual Framework and General Augmented Lagrangians

This module formalizes Section 3.1 ("Theoretical Framework") of Regina S. Burachik and Xuemei Liu,
*"An Inexact Deflected Subgradient Algorithm in Infinite Dimensional spaces"*
(`arXiv:2302.02072v1`), under standard Lean axioms.

## Main declarations

* Dualizing parameterizations, weak level-compactness, and augmenting functions:
  `Papers.arxiv_2302_02072.IsDualizingParam`, `Papers.arxiv_2302_02072.perturbationFun`,
  `Papers.arxiv_2302_02072.IsWeaklyLevelCompact`, `Papers.arxiv_2302_02072.IsSeqWeakLsc`,
  `Papers.arxiv_2302_02072.IsZeroUniqueMinimizer`, `Papers.arxiv_2302_02072.IsCondCoercive`,
  `Papers.arxiv_2302_02072.IsAugmentingCoercive`,
  `Papers.arxiv_2302_02072.IsAugmentingCondCoercive`.
* Sequential weak lower semicontinuity of the perturbation function:
  `Papers.arxiv_2302_02072.seqWeakLsc_perturbationFun`,
  `Papers.arxiv_2302_02072.bot_lt_perturbationFun`.
* Standing framework hypotheses and augmented Lagrangian duality objects:
  `Papers.arxiv_2302_02072.IsNormBoundedBy`, `Papers.arxiv_2302_02072.IsInnerWeakUsc`,
  `Papers.arxiv_2302_02072.IsProperWeakLsc`,
  `Papers.arxiv_2302_02072.IsLevelWeaklyCompact`,
  `Papers.arxiv_2302_02072.IsProperWeakLevelCompact`,
  `Papers.arxiv_2302_02072.augLagTerm`, `Papers.arxiv_2302_02072.augLagrangian`,
  `Papers.arxiv_2302_02072.dualFun`, `Papers.arxiv_2302_02072.primalValue`,
  `Papers.arxiv_2302_02072.dualValue`, `Papers.arxiv_2302_02072.primalSolSet`,
  `Papers.arxiv_2302_02072.dualSolSet`,
  `Papers.arxiv_2302_02072.primalValue_eq_perturbationFun_zero`,
  `Papers.arxiv_2302_02072.primalValue_lt_top`.

## Source correspondence

* `main.tex`, `\label{def:PF}` (Definition 3.1):
  `IsDualizingParam`, `perturbationFun`.
* `main.tex`, `\label{level-f}` (Definition 3.2):
  `IsWeaklyLevelCompact`, `isWeaklyLevelCompact_iff_iUnion`.
* `main.tex`, `\label{def:seq-w-lsc}` (Definition 3.3) and
  `\label{rem:w_lsc}` (Remark 3.1): `IsSeqWeakLsc`, `IsWeakLsc.isSeqWeakLsc`.
* `main.tex`, `\label{def:assumptions_sigma}` (Definition 3.4):
  `IsZeroUniqueMinimizer`, `IsCondCoercive`, `IsAugmentingCoercive`, `IsAugmentingCondCoercive`.
* `main.tex`, `\label{Prop:lsc_perturb}` (Proposition 3.1):
  `seqWeakLsc_perturbationFun`.
* `main.tex`, lines 672–706 and `\label{rem:assumption_A}`
  (Remark 3.2): `IsNormBoundedBy`, `IsNormBoundedBy.map_zero`, `IsInnerWeakUsc`,
  `IsProperWeakLsc`, `IsLevelWeaklyCompact`, `IsProperWeakLevelCompact`.
* `main.tex`, `\label{def:basic}` (Definition 3.5) and
  `\label{eq:primal_perturb}` (Remark 3.3): `augLagTerm`, `augLagrangian`, `dualFun`,
  `primalValue`, `dualValue`, `primalSolSet`, `dualSolSet`,
  `primalValue_eq_perturbationFun_zero`, `primalValue_lt_top`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_02072

open Bornology Filter Function Metric Set Topology

/-! ### 1. Dualizing parameterizations, weak level-compactness, and augmenting functions -/

section ParameterizationAndAugmenting

variable {X H : Type*}

/-- A function $f : X \times H \to \overline{\mathbb{R}}$ is a dualizing parameterization for
$\varphi : X \to \overline{\mathbb{R}}$ when $f(x, 0) = \varphi(x)$ for every $x \in X$. -/
def IsDualizingParam [Zero H] (φ : X → EReal) (f : X × H → EReal) : Prop :=
  ∀ x : X, f (x, 0) = φ x

/-- Definitional unfolding of `IsDualizingParam`. -/
theorem isDualizingParam_def [Zero H] (φ : X → EReal) (f : X × H → EReal) :
    IsDualizingParam φ f ↔ ∀ x : X, f (x, 0) = φ x := Iff.rfl

/-- Simp characterization of `IsDualizingParam`. -/
@[simp, grind =]
theorem isDualizingParam_iff [Zero H] {φ : X → EReal} {f : X × H → EReal} :
    IsDualizingParam φ f ↔ ∀ x : X, f (x, 0) = φ x := Iff.rfl

/-- Evaluation of a dualizing parameterization at $z = 0$ recovers $\varphi$. -/
theorem IsDualizingParam.apply_zero [Zero H] {φ : X → EReal} {f : X × H → EReal}
    (hf : IsDualizingParam φ f) (x : X) : f (x, 0) = φ x := hf x

/-- The perturbation function $\beta(z) = \inf_{x \in X} f(x, z)$ induced by a parameterization
$f : X \times H \to \overline{\mathbb{R}}$. -/
noncomputable def perturbationFun (f : X × H → EReal) (z : H) : EReal :=
  ⨅ x : X, f (x, z)

/-- Definitional equality for `perturbationFun`. -/
theorem perturbationFun_def (f : X × H → EReal) (z : H) :
    perturbationFun f z = ⨅ x : X, f (x, z) := by rfl

/-- Pointwise evaluation of `perturbationFun`. -/
@[simp, grind =]
theorem perturbationFun_apply (f : X × H → EReal) (z : H) :
    perturbationFun f z = ⨅ x : X, f (x, z) := by rfl

/-- The perturbation function is a lower bound on $f(x, z)$ for every $x \in X$. -/
theorem perturbationFun_le (f : X × H → EReal) (x : X) (z : H) :
    perturbationFun f z ≤ f (x, z) := iInf_le (fun x' ↦ f (x', z)) x

/-- A function $f : X \times H \to \overline{\mathbb{R}}$ is weakly level-compact when for every
$\bar z \in H$ and $\alpha \in \mathbb{R}$, there exist a weakly open set $U \subseteq H$
containing $\bar z$ and a weakly compact set $B \subseteq X$ such that
$\{x \in X : f(x, z) \le \alpha\} \subseteq B$ for all $z \in U$. -/
def IsWeaklyLevelCompact [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H] (f : X × H → EReal) : Prop :=
  ∀ (zbar : H) (α : ℝ), ∃ (U : Set H) (B : Set X),
    IsWeaklyOpen U ∧ zbar ∈ U ∧ IsWeaklyCompact B ∧
      ∀ z ∈ U, sublevelSet (fun x ↦ f (x, z)) α ⊆ B

/-- Definitional unfolding of `IsWeaklyLevelCompact`. -/
theorem isWeaklyLevelCompact_def [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H] (f : X × H → EReal) :
    IsWeaklyLevelCompact f ↔
      ∀ (zbar : H) (α : ℝ), ∃ (U : Set H) (B : Set X),
        IsWeaklyOpen U ∧ zbar ∈ U ∧ IsWeaklyCompact B ∧
          ∀ z ∈ U, sublevelSet (fun x ↦ f (x, z)) α ⊆ B := Iff.rfl

/-- Simp characterization of `IsWeaklyLevelCompact`. -/
@[simp, grind =]
theorem isWeaklyLevelCompact_iff [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H] {f : X × H → EReal} :
    IsWeaklyLevelCompact f ↔
      ∀ (zbar : H) (α : ℝ), ∃ (U : Set H) (B : Set X),
        IsWeaklyOpen U ∧ zbar ∈ U ∧ IsWeaklyCompact B ∧
          ∀ z ∈ U, sublevelSet (fun x ↦ f (x, z)) α ⊆ B := Iff.rfl

/-- Union-of-sublevel-sets reformulation of `IsWeaklyLevelCompact`. -/
theorem isWeaklyLevelCompact_iff_iUnion [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H] {f : X × H → EReal} :
    IsWeaklyLevelCompact f ↔
      ∀ (zbar : H) (α : ℝ), ∃ (U : Set H) (B : Set X),
        IsWeaklyOpen U ∧ zbar ∈ U ∧ IsWeaklyCompact B ∧
          (⋃ z ∈ U, sublevelSet (fun x ↦ f (x, z)) α) ⊆ B := by
  simp only [IsWeaklyLevelCompact, iUnion₂_subset_iff]

/-- An extended-real function $\theta : H \to \overline{\mathbb{R}}$ is sequentially weakly lower
semicontinuous when $\theta(x) \le \liminf_{n \to \infty} \theta(u_n)$ whenever $u_n \rightharpoonup
x$ in `WeakSpace ℝ H`. -/
def IsSeqWeakLsc [SeminormedAddCommGroup H] [NormedSpace ℝ H] (θ : H → EReal) : Prop :=
  ∀ ⦃u : ℕ → H⦄ ⦃x : H⦄,
    Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H x)) →
      θ x ≤ liminf (fun n ↦ θ (u n)) atTop

/-- Definitional unfolding of `IsSeqWeakLsc`. -/
theorem isSeqWeakLsc_def [SeminormedAddCommGroup H] [NormedSpace ℝ H] (θ : H → EReal) :
    IsSeqWeakLsc θ ↔ ∀ ⦃u : ℕ → H⦄ ⦃x : H⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H x)) →
        θ x ≤ liminf (fun n ↦ θ (u n)) atTop := Iff.rfl

/-- Simp characterization of `IsSeqWeakLsc`. -/
@[simp, grind =]
theorem isSeqWeakLsc_iff [SeminormedAddCommGroup H] [NormedSpace ℝ H] {θ : H → EReal} :
    IsSeqWeakLsc θ ↔ ∀ ⦃u : ℕ → H⦄ ⦃x : H⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H x)) →
        θ x ≤ liminf (fun n ↦ θ (u n)) atTop := Iff.rfl

/-- Every weakly lower semicontinuous function is sequentially weakly lower semicontinuous. -/
theorem IsWeakLsc.isSeqWeakLsc [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {θ : H → EReal} (hθ : IsWeakLsc θ) : IsSeqWeakLsc θ :=
  fun _ _ hlim ↦ hθ.le_liminf_of_tendsto hlim

/-- Pointwise addition of sequentially weakly lower semicontinuous functions is sequentially weakly
lower semicontinuous in `EReal` (since `liminf u + liminf v ≤ liminf (u + v)` holds
unconditionally). -/
theorem IsSeqWeakLsc.add [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {θ₁ θ₂ : H → EReal} (h₁ : IsSeqWeakLsc θ₁) (h₂ : IsSeqWeakLsc θ₂) :
    IsSeqWeakLsc (fun z ↦ θ₁ z + θ₂ z) :=
  fun _ _ hlim ↦ (add_le_add (h₁ hlim) (h₂ hlim)).trans EReal.le_liminf_add

/-- Nonnegative real scalar multiplication preserves sequential weak lower semicontinuity. -/
theorem IsSeqWeakLsc.const_mul_of_nonneg [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {θ : H → EReal} (hθ : IsSeqWeakLsc θ) {c : ℝ} (hc : 0 ≤ c) :
    IsSeqWeakLsc (fun z ↦ (c : EReal) * θ z) := fun _ _ hlim ↦ by
  rw [EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc) (EReal.coe_ne_top c)]
  exact mul_le_mul_of_nonneg_left (hθ hlim) (EReal.coe_nonneg.mpr hc)

/-- A function $\sigma : H \to \overline{\mathbb{R}}$ has $0$ as its unique global minimizer with
value $0$ when $\sigma(0) = 0$ and $\arg\min_{z \in H} \sigma(z) = \{0\}$. -/
def IsZeroUniqueMinimizer [Zero H] (σ : H → EReal) : Prop :=
  σ 0 = 0 ∧ {z : H | IsMinOn σ univ z} = {0}

/-- Definitional unfolding of `IsZeroUniqueMinimizer`. -/
theorem isZeroUniqueMinimizer_def [Zero H] (σ : H → EReal) :
    IsZeroUniqueMinimizer σ ↔ σ 0 = 0 ∧ {z : H | IsMinOn σ univ z} = {0} := Iff.rfl

/-- Characterization of `IsZeroUniqueMinimizer σ` via `σ 0 = 0` and strict positivity away from
$0$. -/
@[simp, grind =]
theorem isZeroUniqueMinimizer_iff [Zero H] {σ : H → EReal} :
    IsZeroUniqueMinimizer σ ↔ σ 0 = 0 ∧ ∀ z : H, z ≠ 0 → 0 < σ z := by
  refine ⟨fun ⟨h0, hmin⟩ ↦ ⟨h0, fun z hz ↦ ?_⟩, fun ⟨h0, hpos⟩ ↦ ⟨h0, ?_⟩⟩
  · have h0_min : IsMinOn σ univ 0 := by
      have : (0 : H) ∈ {w : H | IsMinOn σ univ w} := by rw [hmin]; exact mem_singleton 0
      exact this
    have hle : 0 ≤ σ z := h0 ▸ isMinOn_iff.mp h0_min z (mem_univ z)
    refine hle.lt_of_ne' fun hsz ↦ hz ?_
    have hz_min : z ∈ {w : H | IsMinOn σ univ w} :=
      isMinOn_iff.mpr fun w _ ↦ by rw [hsz, ← h0]; exact isMinOn_iff.mp h0_min w (mem_univ w)
    rw [hmin] at hz_min
    exact mem_singleton_iff.mp hz_min
  · ext z
    simp only [mem_ofPred_eq, mem_singleton_iff, isMinOn_iff, mem_univ, forall_const]
    refine ⟨fun hz ↦ ?_, fun h ↦ ?_⟩
    · by_contra hne
      exact not_lt_of_ge (h0 ▸ hz 0) (hpos z hne)
    · subst h
      intro w
      rw [h0]
      by_cases hw : w = 0
      · rw [hw, h0]
      · exact (hpos w hw).le

/-- Under `IsZeroUniqueMinimizer σ`, every value of $\sigma$ is nonnegative. -/
theorem IsZeroUniqueMinimizer.nonneg [Zero H] {σ : H → EReal}
    (hσ : IsZeroUniqueMinimizer σ) (z : H) : 0 ≤ σ z := by
  rcases isZeroUniqueMinimizer_iff.mp hσ with ⟨h0, hpos⟩
  by_cases hz : z = 0
  · rw [hz, h0]
  · exact (hpos z hz).le

/-- Under `IsZeroUniqueMinimizer σ`, $\sigma(z) \le 0$ implies $z = 0$. -/
theorem IsZeroUniqueMinimizer.eq_zero_of_le_zero [Zero H] {σ : H → EReal}
    (hσ : IsZeroUniqueMinimizer σ) {z : H} (hz : σ z ≤ 0) : z = 0 := by
  by_contra hne
  exact not_lt_of_ge hz ((isZeroUniqueMinimizer_iff.mp hσ).2 z hne)

/-- Under `IsZeroUniqueMinimizer σ`, $\sigma(z) = 0$ if and only if $z = 0$. -/
theorem IsZeroUniqueMinimizer.eq_zero_iff [Zero H] {σ : H → EReal}
    (hσ : IsZeroUniqueMinimizer σ) {z : H} : σ z = 0 ↔ z = 0 :=
  ⟨fun hz ↦ hσ.eq_zero_of_le_zero hz.le, fun hz ↦ hz ▸ hσ.1⟩

/-- Conditional coercivity of $\sigma : H \to \overline{\mathbb{R}}$: existence of $K_\sigma > 0$
such that $\mathrm{lev}_\sigma(K_\sigma)$ is norm-bounded. -/
def IsCondCoercive [SeminormedAddCommGroup H] (σ : H → EReal) : Prop :=
  ∃ Kσ : ℝ, 0 < Kσ ∧ IsBounded (sublevelSet σ Kσ)

/-- Definitional unfolding of `IsCondCoercive`. -/
theorem isCondCoercive_def [SeminormedAddCommGroup H] (σ : H → EReal) :
    IsCondCoercive σ ↔ ∃ Kσ : ℝ, 0 < Kσ ∧ IsBounded (sublevelSet σ Kσ) := Iff.rfl

/-- Simp characterization of `IsCondCoercive`. -/
@[simp, grind =]
theorem isCondCoercive_iff [SeminormedAddCommGroup H] {σ : H → EReal} :
    IsCondCoercive σ ↔ ∃ Kσ : ℝ, 0 < Kσ ∧ IsBounded (sublevelSet σ Kσ) := Iff.rfl

/-- An augmenting function $\sigma : H \to \overline{\mathbb{R}}$ satisfying coercivity condition
(a) and zero-minimizer condition (b). -/
def IsAugmentingCoercive [SeminormedAddCommGroup H] [NormedSpace ℝ H] (σ : H → EReal) : Prop :=
  IsProper σ ∧ IsWeakLsc σ ∧ IsCoercive σ ∧ IsZeroUniqueMinimizer σ

/-- Definitional unfolding of `IsAugmentingCoercive`. -/
theorem isAugmentingCoercive_def [SeminormedAddCommGroup H] [NormedSpace ℝ H] (σ : H → EReal) :
    IsAugmentingCoercive σ ↔
      IsProper σ ∧ IsWeakLsc σ ∧ IsCoercive σ ∧ IsZeroUniqueMinimizer σ := Iff.rfl

/-- Simp characterization of `IsAugmentingCoercive`. -/
@[simp, grind =]
theorem isAugmentingCoercive_iff [SeminormedAddCommGroup H] [NormedSpace ℝ H] {σ : H → EReal} :
    IsAugmentingCoercive σ ↔
      IsProper σ ∧ IsWeakLsc σ ∧ IsCoercive σ ∧ IsZeroUniqueMinimizer σ := Iff.rfl

/-- An augmenting function $\sigma : H \to \overline{\mathbb{R}}$ satisfying conditional coercivity
at threshold $K_\sigma > 0$ (condition (a')) and zero-minimizer condition (b). -/
def IsAugmentingCondCoercive [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (σ : H → EReal) (Kσ : ℝ) : Prop :=
  IsProper σ ∧ IsWeakLsc σ ∧ 0 < Kσ ∧ IsBounded (sublevelSet σ Kσ) ∧ IsZeroUniqueMinimizer σ

/-- Definitional unfolding of `IsAugmentingCondCoercive`. -/
theorem isAugmentingCondCoercive_def [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (σ : H → EReal) (Kσ : ℝ) :
    IsAugmentingCondCoercive σ Kσ ↔
      IsProper σ ∧ IsWeakLsc σ ∧ 0 < Kσ ∧ IsBounded (sublevelSet σ Kσ) ∧
        IsZeroUniqueMinimizer σ := Iff.rfl

/-- Simp characterization of `IsAugmentingCondCoercive`. -/
@[simp, grind =]
theorem isAugmentingCondCoercive_iff [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {σ : H → EReal} {Kσ : ℝ} :
    IsAugmentingCondCoercive σ Kσ ↔
      IsProper σ ∧ IsWeakLsc σ ∧ 0 < Kσ ∧ IsBounded (sublevelSet σ Kσ) ∧
        IsZeroUniqueMinimizer σ := Iff.rfl

/-- Every coercive augmenting function is conditionally coercive at every threshold $K_\sigma > 0$.
-/
theorem IsAugmentingCoercive.isAugmentingCondCoercive [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {σ : H → EReal} (hσ : IsAugmentingCoercive σ) {Kσ : ℝ} (hKσ : 0 < Kσ) :
    IsAugmentingCondCoercive σ Kσ :=
  ⟨hσ.1, hσ.2.1, hKσ, isCoercive_iff_forall_sublevelSet_isBounded.mp hσ.2.2.1 Kσ, hσ.2.2.2⟩

/-- Every conditionally coercive augmenting function satisfies `IsCondCoercive`. -/
theorem IsAugmentingCondCoercive.isCondCoercive [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {σ : H → EReal} {Kσ : ℝ} (hσ : IsAugmentingCondCoercive σ Kσ) : IsCondCoercive σ :=
  ⟨Kσ, hσ.2.2.1, hσ.2.2.2.1⟩

/-- If $\sigma$ satisfies `IsCondCoercive` and $\sigma(w_k) \to 0$, then the sequence
$(w_k)_{k \in \mathbb{N}}$ is norm-bounded. -/
theorem IsCondCoercive.isBounded_range_of_tendsto_zero [NormedAddCommGroup H]
    {σ : H → EReal} (hσ : IsCondCoercive σ)
    {w : ℕ → H} (hw : Tendsto (fun k ↦ σ (w k)) atTop (𝓝 0)) :
    IsBounded (range w) := by
  obtain ⟨Kσ, hKσ, hbdd⟩ := hσ
  have hev : ∀ᶠ k in atTop, σ (w k) < (Kσ : EReal) :=
    hw.eventually (gt_mem_nhds (EReal.coe_pos.mpr hKσ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have htail : range (fun k : ℕ ↦ w (k + N)) ⊆ sublevelSet σ Kσ := by
    rintro _ ⟨k, rfl⟩
    exact mem_sublevelSet_iff.mpr (hN (k + N) (Nat.le_add_left N k)).le
  have hsub : range w ⊆ (image w (Finset.range N)) ∪ sublevelSet σ Kσ := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : k < N
    · exact Or.inl (mem_image_of_mem w (Finset.mem_range.mpr hk))
    · exact Or.inr (htail ⟨k - N, congr_arg w (Nat.sub_add_cancel (not_lt.mp hk))⟩)
  exact (((Finset.finite_toSet _).image w).isBounded.union hbdd).subset hsub

end ParameterizationAndAugmenting

/-! ### 2. Sequential weak lower semicontinuity of the perturbation function -/

section PerturbationSemicontinuity

/-- If $f : X \times H \to \overline{\mathbb{R}}$ is jointly weakly lower semicontinuous, then each
partial map $x \mapsto f(x, z)$ is weakly lower semicontinuous on $X$. -/
theorem IsWeakLsc.fst_of_prod {X H : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {f : X × H → EReal} (hf : IsWeakLsc f) (z : H) :
    IsWeakLsc (fun x ↦ f (x, z)) := by
  have hcont : Continuous (fun w : WeakSpace ℝ X ↦
      toWeakSpace ℝ (X × H) ((toWeakSpace ℝ X).symm w, z)) := by
    have heq : (fun w : WeakSpace ℝ X ↦
        toWeakSpace ℝ (X × H) ((toWeakSpace ℝ X).symm w, z)) =
        fun w ↦ (weakSpaceProdHomeomorph X H).symm (w, toWeakSpace ℝ H z) := by
      ext w; simp
    rw [heq]
    exact (weakSpaceProdHomeomorph X H).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  rw [isWeakLsc_iff] at hf ⊢
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using hf.comp hcont

/-- If $f : X \times H \to \overline{\mathbb{R}}$ is jointly weakly lower semicontinuous, then each
partial map $z \mapsto f(x, z)$ is weakly lower semicontinuous on $H$. -/
theorem IsWeakLsc.snd_of_prod {X H : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {f : X × H → EReal} (hf : IsWeakLsc f) (x : X) :
    IsWeakLsc (fun z ↦ f (x, z)) := by
  have hcont : Continuous (fun w : WeakSpace ℝ H ↦
      toWeakSpace ℝ (X × H) (x, (toWeakSpace ℝ H).symm w)) := by
    have heq : (fun w : WeakSpace ℝ H ↦
        toWeakSpace ℝ (X × H) (x, (toWeakSpace ℝ H).symm w)) =
        fun w ↦ (weakSpaceProdHomeomorph X H).symm (toWeakSpace ℝ X x, w) := by
      ext w; simp
    rw [heq]
    exact (weakSpaceProdHomeomorph X H).symm.continuous.comp
      (continuous_const.prodMk continuous_id)
  rw [isWeakLsc_iff] at hf ⊢
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using hf.comp hcont

/-- **Sequential weak lower semicontinuity of the perturbation function.** Let $X$ and $Z$ be real
normed spaces and let $f : X \times Z \to \overline{\mathbb{R}}$ be jointly weakly lower
semicontinuous and weakly level-compact. Then $\beta(z) = \inf_{x \in X} f(x, z)$ is sequentially
weakly lower semicontinuous on $Z$. -/
theorem seqWeakLsc_perturbationFun {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X × Z → EReal} (hf_lsc : IsWeakLsc f) (hf_wlc : IsWeaklyLevelCompact f) :
    IsSeqWeakLsc (perturbationFun f) := by
  intro u z₀ hlim
  refine EReal.ge_of_forall_gt_iff_ge.mp fun α hα ↦ ?_
  by_contra hnot
  push Not at hnot
  obtain ⟨α', hliminf_lt, hα'_lt⟩ := exists_between hnot
  lift α' to ℝ using ⟨hα'_lt.ne_top, by
    intro hbot
    rw [hbot] at hliminf_lt
    exact not_lt_bot hliminf_lt⟩
  obtain ⟨W, B, hW_open, hz₀_W, hB_wc, hWB⟩ := hf_wlc z₀ α'
  have hW_nhds : toWeakSpace ℝ Z '' W ∈ 𝓝 (toWeakSpace ℝ Z z₀) :=
    (isWeaklyOpen_iff.mp hW_open).mem_nhds (mem_image_of_mem _ hz₀_W)
  have hev_W : ∀ᶠ n in atTop, u n ∈ W := by
    filter_upwards [hlim.eventually hW_nhds] with n hn
    simpa only [mem_image, (toWeakSpace ℝ Z).injective.eq_iff, exists_eq_right] using hn
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev_W
  have hfreq : ∃ᶠ n in atTop, perturbationFun f (u n) < (α' : EReal) :=
    frequently_lt_of_liminf_lt (h := hliminf_lt)
  have hex_step : ∀ k : ℕ, ∃ n ≥ max n₀ k, ∃ x : X, f (x, u n) < (α' : EReal) := by
    intro k
    obtain ⟨n, hn_ge, hn_lt⟩ := (frequently_atTop.mp hfreq) (max n₀ k)
    rw [perturbationFun_apply, iInf_lt_iff] at hn_lt
    obtain ⟨x, hx⟩ := hn_lt
    exact ⟨n, hn_ge, x, hx⟩
  choose m hm_ge xk hxk using hex_step
  let step : ℕ → ℕ := fun prev ↦ m (prev + 1)
  let ν : ℕ → ℕ := fun k ↦ step^[k] (m 0)
  have hν_strict : StrictMono ν := strictMono_nat_of_lt_succ fun k ↦ by
    change step^[k] (m 0) < step^[k + 1] (m 0)
    rw [Function.iterate_succ_apply' step k (m 0)]
    change step^[k] (m 0) < m (step^[k] (m 0) + 1)
    have hge := hm_ge (step^[k] (m 0) + 1)
    omega
  let κ : ℕ → ℕ := fun k ↦ Nat.casesOn k 0 (fun j ↦ step^[j] (m 0) + 1)
  have hν_eq : ∀ k : ℕ, ν k = m (κ k) := by
    intro k
    cases k with
    | zero => rfl
    | succ j =>
      change step^[j + 1] (m 0) = m (step^[j] (m 0) + 1)
      rw [Function.iterate_succ_apply' step j (m 0)]
  let yk : ℕ → X := fun k ↦ xk (κ k)
  have hyk_B : ∀ k : ℕ, yk k ∈ B := by
    intro k
    have hm_n₀ : n₀ ≤ ν k := by
      rw [hν_eq k]
      exact (le_max_left n₀ (κ k)).trans (hm_ge (κ k))
    have hu_W : u (ν k) ∈ W := hn₀ (ν k) hm_n₀
    apply hWB (u (ν k)) hu_W
    rw [mem_sublevelSet_iff, hν_eq k]
    exact (hxk (κ k)).le
  have hB_seq : IsWeaklySeqCompact B := isWeaklyCompact_iff_isWeaklySeqCompact.mp hB_wc
  obtain ⟨xhat, _, ρ, hρ, hyk_lim⟩ := isWeaklySeqCompact_iff_subseq.mp hB_seq yk hyk_B
  have hu_lim : Tendsto (fun j ↦ toWeakSpace ℝ Z (u (ν (ρ j)))) atTop
      (𝓝 (toWeakSpace ℝ Z z₀)) := hlim.comp (hν_strict.comp hρ).tendsto_atTop
  have hprod_lim : Tendsto (fun j ↦ toWeakSpace ℝ (X × Z) (yk (ρ j), u (ν (ρ j)))) atTop
      (𝓝 (toWeakSpace ℝ (X × Z) (xhat, z₀))) :=
    tendsto_toWeakSpace_prod_iff.mpr ⟨hyk_lim, hu_lim⟩
  have hle1 : perturbationFun f z₀ ≤ f (xhat, z₀) := perturbationFun_le f xhat z₀
  have hle2 : f (xhat, z₀) ≤ liminf (fun j ↦ f (yk (ρ j), u (ν (ρ j)))) atTop :=
    hf_lsc.le_liminf_of_tendsto hprod_lim
  have hle3 : liminf (fun j ↦ f (yk (ρ j), u (ν (ρ j)))) atTop ≤ (α' : EReal) := by
    refine (liminf_le_liminf (Eventually.of_forall fun j ↦ ?_)).trans_eq
      (liminf_const (α' : EReal))
    change f (xk (κ (ρ j)), u (ν (ρ j))) ≤ (α' : EReal)
    rw [hν_eq (ρ j)]
    exact (hxk (κ (ρ j))).le
  have hcontra : (α : EReal) < (α' : EReal) := hα.trans_le (hle1.trans (hle2.trans hle3))
  exact not_lt_of_ge hα'_lt.le hcontra

/-- When $f : X \times H \to \overline{\mathbb{R}}$ is proper, jointly weakly lower semicontinuous,
and weakly level-compact, every value of $\beta(z) = \inf_{x \in X} f(x, z)$ strictly exceeds
$-\infty$. -/
theorem bot_lt_perturbationFun {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H] {f : X × H → EReal}
    (hf_prop : IsProper f) (hf_lsc : IsWeakLsc f) (hf_wlc : IsWeaklyLevelCompact f) (z : H) :
    ⊥ < perturbationFun f z := by
  rcases isProper_iff.mp hf_prop with ⟨hf_bot, _⟩
  by_cases htop : perturbationFun f z = ⊤
  · rw [htop]; exact bot_lt_top
  · obtain ⟨α, hα, _⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr htop)
    obtain ⟨x₁, hx₁⟩ := iInf_lt_iff.mp hα
    obtain ⟨U, B, _, hz_U, hB_wc, hUB⟩ := hf_wlc z α
    let L : Set X := sublevelSet (fun x ↦ f (x, z)) α
    have hL_wc : IsWeaklyCompact L := hB_wc.of_isWeaklyClosed_subset
      (isWeakLsc_sublevelSet_isWeaklyClosed (hf_lsc.fst_of_prod z) α) (hUB z hz_U)
    let ψ : WeakSpace ℝ X → EReal := fun w ↦ f ((toWeakSpace ℝ X).symm w, z)
    have hψ_prop : IsProper ψ := isProper_iff.mpr ⟨fun w ↦ hf_bot ((toWeakSpace ℝ X).symm w, z),
      ⟨toWeakSpace ℝ X x₁, mem_effectiveDomain_iff.mpr
        (by simpa [ψ] using hx₁.trans (EReal.coe_lt_top α))⟩⟩
    have hdomL : (effectiveDomain ψ ∩ (toWeakSpace ℝ X '' L)).Nonempty :=
      ⟨toWeakSpace ℝ X x₁,
        mem_effectiveDomain_iff.mpr (by simpa [ψ] using hx₁.trans (EReal.coe_lt_top α)),
        mem_image_of_mem _ (mem_sublevelSet_iff.mpr hx₁.le)⟩
    obtain ⟨_, ⟨w₀, ⟨x₀, hx₀_L, rfl⟩, hmin, _, _⟩⟩ := exists_isMinOn_and_bddBelow_of_isCompact
      hψ_prop (isWeakLsc_iff.mp (hf_lsc.fst_of_prod z)) (isWeaklyCompact_iff.mp hL_wc) hdomL
    have hx₀_le : ∀ x : X, f (x₀, z) ≤ f (x, z) := fun x ↦ by
      by_cases hxL : x ∈ L
      · simpa [ψ] using isMinOn_iff.mp hmin (toWeakSpace ℝ X x) (mem_image_of_mem _ hxL)
      · exact (mem_sublevelSet_iff.mp hx₀_L).trans
          (not_le.mp (mt (mem_sublevelSet_iff (g := fun x ↦ f (x, z))).mpr hxL)).le
    rw [le_antisymm (perturbationFun_le f x₀ z) (le_iInf hx₀_le)]
    exact hf_bot (x₀, z)

end PerturbationSemicontinuity

/-! ### 3. Standing framework hypotheses, augmented Lagrangian, and dual problem -/

section AugmentedLagrangianAndDual

variable {X H : Type*}

/-- Norm-domination condition $\|A(z)\| \le \sigma(z)$ for all $z \in H$ on a map $A : H \to H$
relative to an augmenting function $\sigma : H \to \overline{\mathbb{R}}$. -/
def IsNormBoundedBy [SeminormedAddCommGroup H] (A : H → H) (σ : H → EReal) : Prop :=
  ∀ z : H, ((‖A z‖ : ℝ) : EReal) ≤ σ z

/-- Definitional unfolding of `IsNormBoundedBy`. -/
theorem isNormBoundedBy_def [SeminormedAddCommGroup H] (A : H → H) (σ : H → EReal) :
    IsNormBoundedBy A σ ↔ ∀ z : H, ((‖A z‖ : ℝ) : EReal) ≤ σ z := Iff.rfl

/-- Simp characterization of `IsNormBoundedBy`. -/
@[simp, grind =]
theorem isNormBoundedBy_iff [SeminormedAddCommGroup H] {A : H → H} {σ : H → EReal} :
    IsNormBoundedBy A σ ↔ ∀ z : H, ((‖A z‖ : ℝ) : EReal) ≤ σ z := Iff.rfl

/-- Under `IsNormBoundedBy A σ`, if $\sigma(0) = 0$ then $A(0) = 0$. -/
theorem IsNormBoundedBy.map_zero [NormedAddCommGroup H] {A : H → H} {σ : H → EReal}
    (hA0 : IsNormBoundedBy A σ) (hσ0 : σ 0 = 0) : A 0 = 0 := by
  have hle : ‖A 0‖ ≤ 0 := EReal.coe_nonpos.mp (hσ0 ▸ hA0 0)
  exact norm_le_zero_iff.mp hle

/-- Weak upper semicontinuity of $z \mapsto \langle A(z), y \rangle$ for every $y \in H$. -/
def IsInnerWeakUsc [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (A : H → H) : Prop :=
  ∀ y : H, IsWeakUsc (fun z : H ↦ ((inner ℝ (A z) y : ℝ) : EReal))

/-- Definitional unfolding of `IsInnerWeakUsc`. -/
theorem isInnerWeakUsc_def [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (A : H → H) :
    IsInnerWeakUsc A ↔ ∀ y : H, IsWeakUsc (fun z : H ↦ ((inner ℝ (A z) y : ℝ) : EReal)) := Iff.rfl

/-- Simp characterization of `IsInnerWeakUsc`. -/
@[simp, grind =]
theorem isInnerWeakUsc_iff [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {A : H → H} :
    IsInnerWeakUsc A ↔ ∀ y : H, IsWeakUsc (fun z : H ↦ ((inner ℝ (A z) y : ℝ) : EReal)) := Iff.rfl

/-- Under `IsInnerWeakUsc A`, $z \mapsto -\langle A(z), y \rangle$ is weakly lower semicontinuous
for every $y \in H$. -/
theorem IsInnerWeakUsc.isWeakLsc_neg_inner [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H → H} (hA1 : IsInnerWeakUsc A) (y : H) :
    IsWeakLsc (fun z : H ↦ -((inner ℝ (A z) y : ℝ) : EReal)) :=
  isWeakLsc_neg_iff.mpr (hA1 y)

/-- Properness and weak lower semicontinuity of an objective function $\varphi : X \to
\overline{\mathbb{R}}$. -/
def IsProperWeakLsc [SeminormedAddCommGroup X] [NormedSpace ℝ X] (φ : X → EReal) : Prop :=
  IsProper φ ∧ IsWeakLsc φ

/-- Definitional unfolding of `IsProperWeakLsc`. -/
theorem isProperWeakLsc_def [SeminormedAddCommGroup X] [NormedSpace ℝ X] (φ : X → EReal) :
    IsProperWeakLsc φ ↔ IsProper φ ∧ IsWeakLsc φ := Iff.rfl

/-- Simp characterization of `IsProperWeakLsc`. -/
@[simp, grind =]
theorem isProperWeakLsc_iff [SeminormedAddCommGroup X] [NormedSpace ℝ X] {φ : X → EReal} :
    IsProperWeakLsc φ ↔ IsProper φ ∧ IsWeakLsc φ := Iff.rfl

/-- Weak compactness of every real sublevel set $\mathrm{lev}_\varphi(\alpha)$. -/
def IsLevelWeaklyCompact [SeminormedAddCommGroup X] [NormedSpace ℝ X] (φ : X → EReal) : Prop :=
  ∀ α : ℝ, IsWeaklyCompact (sublevelSet φ α)

/-- Definitional unfolding of `IsLevelWeaklyCompact`. -/
theorem isLevelWeaklyCompact_def [SeminormedAddCommGroup X] [NormedSpace ℝ X] (φ : X → EReal) :
    IsLevelWeaklyCompact φ ↔ ∀ α : ℝ, IsWeaklyCompact (sublevelSet φ α) := Iff.rfl

/-- Simp characterization of `IsLevelWeaklyCompact`. -/
@[simp, grind =]
theorem isLevelWeaklyCompact_iff [SeminormedAddCommGroup X] [NormedSpace ℝ X] {φ : X → EReal} :
    IsLevelWeaklyCompact φ ↔ ∀ α : ℝ, IsWeaklyCompact (sublevelSet φ α) := Iff.rfl

/-- Properness, joint weak lsc, and weak level-compactness of $f : X \times H \to
\overline{\mathbb{R}}$. -/
def IsProperWeakLevelCompact [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H] (f : X × H → EReal) : Prop :=
  IsProper f ∧ IsWeakLsc f ∧ IsWeaklyLevelCompact f

/-- Definitional unfolding of `IsProperWeakLevelCompact`. -/
theorem isProperWeakLevelCompact_def [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H] (f : X × H → EReal) :
    IsProperWeakLevelCompact f ↔ IsProper f ∧ IsWeakLsc f ∧ IsWeaklyLevelCompact f := Iff.rfl

/-- Simp characterization of `IsProperWeakLevelCompact`. -/
@[simp, grind =]
theorem isProperWeakLevelCompact_iff [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H] {f : X × H → EReal} :
    IsProperWeakLevelCompact f ↔ IsProper f ∧ IsWeakLsc f ∧ IsWeaklyLevelCompact f := Iff.rfl

/-- The integrand $f(x, z) - \langle A(z), y \rangle + c\,\sigma(z)$ of the augmented Lagrangian. -/
noncomputable def augLagTerm [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : X × H → EReal) (A : H → H) (σ : H → EReal)
    (x : X) (y : H) (c : ℝ) (z : H) : EReal :=
  f (x, z) - ((inner ℝ (A z) y : ℝ) : EReal) + (c : EReal) * σ z

/-- Definitional equality for `augLagTerm`. -/
theorem augLagTerm_def [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : X × H → EReal) (A : H → H) (σ : H → EReal) (x : X) (y : H) (c : ℝ) (z : H) :
    augLagTerm f A σ x y c z =
      f (x, z) - ((inner ℝ (A z) y : ℝ) : EReal) + (c : EReal) * σ z := by rfl

/-- Pointwise evaluation of `augLagTerm`. -/
@[simp, grind =]
theorem augLagTerm_apply [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : X × H → EReal) (A : H → H) (σ : H → EReal) (x : X) (y : H) (c : ℝ) (z : H) :
    augLagTerm f A σ x y c z =
      f (x, z) - ((inner ℝ (A z) y : ℝ) : EReal) + (c : EReal) * σ z := by rfl

/-- The augmented Lagrangian $\ell(x, y, c) = \inf_{z \in H} \{f(x, z) - \langle A(z), y \rangle
+ c\,\sigma(z)\}$. -/
noncomputable def augLagrangian [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : X × H → EReal) (A : H → H) (σ : H → EReal) (x : X) (y : H) (c : ℝ) : EReal :=
  ⨅ z : H, augLagTerm f A σ x y c z

/-- Definitional equality for `augLagrangian`. -/
theorem augLagrangian_def [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : X × H → EReal) (A : H → H) (σ : H → EReal) (x : X) (y : H) (c : ℝ) :
    augLagrangian f A σ x y c = ⨅ z : H, augLagTerm f A σ x y c z := by rfl

/-- Pointwise evaluation of `augLagrangian`. -/
@[simp, grind =]
theorem augLagrangian_apply [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : X × H → EReal) (A : H → H) (σ : H → EReal) (x : X) (y : H) (c : ℝ) :
    augLagrangian f A σ x y c = ⨅ z : H, augLagTerm f A σ x y c z := by rfl

/-- The dual function $q(y, c) = \inf_{x \in X} \ell(x, y, c)$. -/
noncomputable def dualFun [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : X × H → EReal) (A : H → H) (σ : H → EReal) (y : H) (c : ℝ) : EReal :=
  ⨅ x : X, augLagrangian f A σ x y c

/-- Definitional equality for `dualFun`. -/
theorem dualFun_def [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : X × H → EReal) (A : H → H) (σ : H → EReal) (y : H) (c : ℝ) :
    dualFun f A σ y c = ⨅ x : X, augLagrangian f A σ x y c := by rfl

/-- Pointwise evaluation of `dualFun`. -/
@[simp, grind =]
theorem dualFun_apply [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : X × H → EReal) (A : H → H) (σ : H → EReal) (y : H) (c : ℝ) :
    dualFun f A σ y c = ⨅ x : X, augLagrangian f A σ x y c := by rfl

/-- Expression of the dual function as a joint infimum over $(x, z) \in X \times H$. -/
theorem dualFun_eq_iInf_prod [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : X × H → EReal) (A : H → H) (σ : H → EReal) (y : H) (c : ℝ) :
    dualFun f A σ y c = ⨅ p : X × H, augLagTerm f A σ p.1 y c p.2 := by
  rw [dualFun_def]
  simp only [augLagrangian_apply, iInf_prod]

/-- Every value of `dualFun f A σ y c` is bounded above by `augLagTerm f A σ x y c z`. -/
theorem dualFun_le_augLagTerm [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : X × H → EReal) (A : H → H) (σ : H → EReal) (x : X) (y : H) (c : ℝ) (z : H) :
    dualFun f A σ y c ≤ augLagTerm f A σ x y c z := by
  rw [dualFun_eq_iInf_prod]
  exact iInf_le (fun p : X × H ↦ augLagTerm f A σ p.1 y c p.2) (x, z)

private lemma iInf_add_coe {ι : Type*} (u : ι → EReal) (b : ℝ) :
    (⨅ i, (u i + (b : EReal))) = (⨅ i, u i) + (b : EReal) := by
  refine le_antisymm ?_ (le_iInf fun i ↦ add_le_add_left (iInf_le u i) _)
  have h1 : (⨅ i, (u i + (b : EReal))) - (b : EReal) ≤ ⨅ i, u i :=
    le_iInf fun i ↦
      (EReal.sub_le_sub (iInf_le (fun j ↦ u j + (b : EReal)) i) le_rfl).trans_eq
        EReal.add_sub_cancel_right
  have h2 := add_le_add_left h1 (b : EReal)
  rwa [EReal.sub_add_cancel] at h2

private lemma iInf_add_const_of_iInf_ne_bot {ι : Type*} [Nonempty ι] {u : ι → EReal}
    (hu : (⨅ i, u i) ≠ ⊥) (b : EReal) :
    (⨅ i, (u i + b)) = (⨅ i, u i) + b := by
  have hui : ∀ i, u i ≠ ⊥ := fun i hi ↦ hu (le_bot_iff.mp (hi ▸ iInf_le u i))
  rcases eq_or_ne b ⊥ with rfl | hb_bot
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb_top
  · have hlhs : (⨅ i, (u i + ⊤)) = ⊤ := by simp [EReal.add_top_of_ne_bot (hui _)]
    rw [hlhs, EReal.add_top_of_ne_bot hu]
  · lift b to ℝ using ⟨hb_top, hb_bot⟩
    exact iInf_add_coe u b

/-- Under `IsProperWeakLevelCompact f`, the dual function rewrites in terms of the perturbation
function $\beta$ as $q(y, c) = \inf_{z \in H} \{\beta(z) - \langle A(z), y \rangle +
c\,\sigma(z)\}$. -/
theorem dualFun_eq_iInf_perturbationFun [NormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : X × H → EReal} (hf : IsProperWeakLevelCompact f) (A : H → H) (σ : H → EReal)
    (y : H) (c : ℝ) :
    dualFun f A σ y c =
      ⨅ z : H, (perturbationFun f z - ((inner ℝ (A z) y : ℝ) : EReal) + (c : EReal) * σ z) := by
  rw [dualFun_def]; simp_rw [augLagrangian_apply]; rw [iInf_comm]
  refine iInf_congr fun z ↦ ?_
  simp_rw [augLagTerm_apply]
  have hβ_bot : (⨅ x : X, f (x, z)) ≠ ⊥ := (bot_lt_perturbationFun hf.1 hf.2.1 hf.2.2 z).ne'
  have hstep1 :
      (⨅ x : X, (f (x, z) - ((inner ℝ (A z) y : ℝ) : EReal) + (c : EReal) * σ z)) =
        (⨅ x : X, (f (x, z) - ((inner ℝ (A z) y : ℝ) : EReal))) + (c : EReal) * σ z := by
    refine iInf_add_const_of_iInf_ne_bot ?_ ((c : EReal) * σ z)
    have heq : (⨅ x : X, (f (x, z) - ((inner ℝ (A z) y : ℝ) : EReal))) =
        (⨅ x : X, f (x, z)) + ((-inner ℝ (A z) y : ℝ) : EReal) := by
      simpa only [sub_eq_add_neg, EReal.coe_neg] using
        iInf_add_coe (fun x ↦ f (x, z)) (-inner ℝ (A z) y)
    rw [heq]; exact EReal.add_ne_bot_iff.mpr ⟨hβ_bot, EReal.coe_ne_bot _⟩
  rw [hstep1]; congr 1
  simpa only [sub_eq_add_neg, EReal.coe_neg, perturbationFun_apply] using
    iInf_add_coe (fun x ↦ f (x, z)) (-inner ℝ (A z) y)

/-- Also when $\sigma$ is finite-valued ($\sigma(z) \neq \top$ and $\sigma(z) \neq \bot$ for all
$z$), `dualFun` rewrites via `perturbationFun` without needing `IsProperWeakLevelCompact f`. -/
theorem dualFun_eq_iInf_perturbationFun_of_sigma_finite
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : X × H → EReal) (A : H → H) {σ : H → EReal}
    (hσ_bot : ∀ z, σ z ≠ ⊥) (hσ_top : ∀ z, σ z ≠ ⊤) (y : H) (c : ℝ) :
    dualFun f A σ y c =
      ⨅ z : H, (perturbationFun f z - ((inner ℝ (A z) y : ℝ) : EReal) + (c : EReal) * σ z) := by
  rw [dualFun_def]; simp_rw [augLagrangian_apply]; rw [iInf_comm]
  refine iInf_congr fun z ↦ ?_
  simp_rw [augLagTerm_apply]
  have hσz : σ z = ((σ z).toReal : EReal) := (EReal.coe_toReal (hσ_top z) (hσ_bot z)).symm
  rw [hσz]
  have hterm : ∀ x : X,
      f (x, z) - ((inner ℝ (A z) y : ℝ) : EReal) + (c : EReal) * ((σ z).toReal : EReal) =
        f (x, z) + ((-inner ℝ (A z) y + c * (σ z).toReal : ℝ) : EReal) := fun x ↦ by
    rw [← EReal.coe_mul, sub_eq_add_neg, ← EReal.coe_neg, add_assoc, ← EReal.coe_add]
  simp_rw [hterm]
  rw [iInf_add_coe, EReal.coe_add, ← add_assoc, EReal.coe_neg, ← sub_eq_add_neg, EReal.coe_mul,
    perturbationFun_apply]

/-- The primal optimal value $M_P = \inf_{x \in X} \varphi(x)$. -/
noncomputable def primalValue (φ : X → EReal) : EReal := ⨅ x : X, φ x

/-- Definitional equality for `primalValue`. -/
theorem primalValue_def (φ : X → EReal) : primalValue φ = ⨅ x : X, φ x := by rfl

/-- Simp characterization of `primalValue`. -/
@[simp, grind =]
theorem primalValue_eq_iInf (φ : X → EReal) : primalValue φ = ⨅ x : X, φ x := by rfl

/-- The primal optimal value bounds $\varphi(x)$ from below for every $x \in X$. -/
theorem primalValue_le (φ : X → EReal) (x : X) : primalValue φ ≤ φ x := iInf_le φ x

/-- The dual optimal value $M_D = \sup_{(y, c) \in H \times \mathbb{R}_+} q(y, c)$. -/
noncomputable def dualValue (q : H → ℝ → EReal) : EReal :=
  ⨆ (y : H) (c : {c : ℝ // 0 ≤ c}), q y c.1

/-- Definitional equality for `dualValue`. -/
theorem dualValue_def (q : H → ℝ → EReal) :
    dualValue q = ⨆ (y : H) (c : {c : ℝ // 0 ≤ c}), q y c.1 := by rfl

/-- For every $y \in H$ and $c \ge 0$, $q(y, c) \le M_D$. -/
theorem le_dualValue (q : H → ℝ → EReal) (y : H) {c : ℝ} (hc : 0 ≤ c) :
    q y c ≤ dualValue q := by
  rw [dualValue_def]; exact le_iSup_of_le y (le_iSup (fun c' : {r : ℝ // 0 ≤ r} ↦ q y c'.1) ⟨c, hc⟩)

/-- Upper-bound principle for `dualValue`: $M_D \le b$ iff $q(y, c) \le b$ for all $y \in H$ and
$c \ge 0$. -/
theorem dualValue_le_iff {q : H → ℝ → EReal} {b : EReal} :
    dualValue q ≤ b ↔ ∀ (y : H) (c : ℝ), 0 ≤ c → q y c ≤ b := by
  rw [dualValue_def]; simp only [iSup_le_iff, Subtype.forall]

/-- The primal solution set $S(P) = \{x \in X : \varphi(x) = M_P\}$. -/
def primalSolSet (φ : X → EReal) : Set X := {x : X | φ x = primalValue φ}

/-- Definitional equality for `primalSolSet`. -/
theorem primalSolSet_def (φ : X → EReal) : primalSolSet φ = {x : X | φ x = primalValue φ} := by rfl

/-- Membership in `primalSolSet φ` holds iff $\varphi(x) = M_P$. -/
@[simp, grind =]
theorem mem_primalSolSet_iff {φ : X → EReal} {x : X} :
    x ∈ primalSolSet φ ↔ φ x = primalValue φ := Iff.rfl

/-- The dual solution set $S(D) = \{(y, c) \in H \times \mathbb{R}_+ : q(y, c) = M_D\}$. -/
def dualSolSet (q : H → ℝ → EReal) : Set (H × ℝ) := {p : H × ℝ | 0 ≤ p.2 ∧ q p.1 p.2 = dualValue q}

/-- Definitional equality for `dualSolSet`. -/
theorem dualSolSet_def (q : H → ℝ → EReal) :
    dualSolSet q = {p : H × ℝ | 0 ≤ p.2 ∧ q p.1 p.2 = dualValue q} := by rfl

/-- Membership in `dualSolSet q` holds iff $0 \le c$ and $q(y, c) = M_D$. -/
@[simp, grind =]
theorem mem_dualSolSet_iff {q : H → ℝ → EReal} {p : H × ℝ} :
    p ∈ dualSolSet q ↔ 0 ≤ p.2 ∧ q p.1 p.2 = dualValue q := Iff.rfl

/-- If $f$ is a dualizing parameterization for $\varphi$, then $M_P = \beta(0)$. -/
theorem primalValue_eq_perturbationFun_zero [Zero H] {φ : X → EReal} {f : X × H → EReal}
    (hf : IsDualizingParam φ f) : primalValue φ = perturbationFun f 0 := by
  simp only [primalValue_eq_iInf, perturbationFun_apply, hf.apply_zero]

/-- If $\varphi$ is proper, then $M_P < +\infty$. -/
theorem primalValue_lt_top {φ : X → EReal} (hφ : IsProper φ) : primalValue φ < ⊤ := by
  obtain ⟨_, x₀, hx₀⟩ := isProper_iff.mp hφ
  exact (primalValue_le φ x₀).trans_lt (mem_effectiveDomain_iff.mp hx₀)

end AugmentedLagrangianAndDual

end Papers.arxiv_2302_02072
