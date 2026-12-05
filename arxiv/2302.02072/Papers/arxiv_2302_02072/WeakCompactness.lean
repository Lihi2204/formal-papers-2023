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

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Papers.arxiv_2302_02072.WeakTopology

import PaperLib.Analysis.NormedSpace.WeakTopology
import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak Compactness, Eberlein–Šmulian, Coercivity, and Existence of Minimizers

This module formalizes weak closure, weak compactness, weak sequential compactness, coercivity,
and the functional-analytic theorems and corollaries from Section 2 of Regina S. Burachik and
Xuemei Liu, *"An Inexact Deflected Subgradient Algorithm in Infinite Dimensional spaces"*
(`arXiv:2302.02072v1`), under standard Lean axioms.

## Main declarations

* Weak closure, weak compactness, weak sequential compactness, and coercivity:
  `Papers.arxiv_2302_02072.weakClosure`, `Papers.arxiv_2302_02072.IsWeaklyCompact`,
  `Papers.arxiv_2302_02072.IsRelWeaklyCompact`,
  `Papers.arxiv_2302_02072.isRelWeaklyCompact_iff_isWeaklyCompact_weakClosure`,
  `Papers.arxiv_2302_02072.IsWeaklyClosed.isWeaklyCompact_iff_isRelWeaklyCompact`,
  `Papers.arxiv_2302_02072.IsSeqCompactSet`, `Papers.arxiv_2302_02072.IsWeaklySeqCompact`,
  `Papers.arxiv_2302_02072.isWeaklySeqCompact_iff_subseq`,
  `Papers.arxiv_2302_02072.IsCoercive`,
  `Papers.arxiv_2302_02072.isCoercive_iff_forall_sublevelSet_isBounded`.
* Main theorems and corollaries of Section 2:
  `Papers.arxiv_2302_02072.IsWeaklyCompact.isWeaklyClosed`,
  `Papers.arxiv_2302_02072.openUnitBall_isRelWeaklyCompact_not_closed_lp2`,
  `Papers.arxiv_2302_02072.isWeaklyCompact_weakClosure_iff_isWeaklySeqCompact`,
  `Papers.arxiv_2302_02072.isWeaklyCompact_iff_isWeaklySeqCompact`,
  `Papers.arxiv_2302_02072.isWeaklyCompact_of_isBounded_isClosed_convex`,
  `Papers.arxiv_2302_02072.IsWeaklyCompact.isClosed_and_isBounded`,
  `Papers.arxiv_2302_02072.exists_weakly_convergent_subseq_of_isBounded`,
  `Papers.arxiv_2302_02072.isCoercive_iff_forall_sublevelSet_isWeaklyCompact`,
  `Papers.arxiv_2302_02072.sublevelSet_isClosed_and_isBounded_of_isCoercive`,
  `Papers.arxiv_2302_02072.exists_isMinOn_and_bddBelow_of_isCompact`.

## Source correspondence

* `main.tex`, `\label{lem:Weakly Closed}` (Fact 2.1):
  `IsWeaklyCompact.isWeaklyClosed`.
* `main.tex`, `\label{def:weakly_compact_coercive}`
  (Definition 2.2): `weakClosure`, `IsWeaklyCompact`, `IsRelWeaklyCompact`, `IsSeqCompactSet`,
  `IsWeaklySeqCompact`, `IsCoercive`.
* `main.tex`, `\label{th:ES}` (Theorem 2.1, Eberlein–Šmulian):
  `isWeaklyCompact_weakClosure_iff_isWeaklySeqCompact`, `isWeaklyCompact_iff_isWeaklySeqCompact`.
* `main.tex`, `\label{th:BA1}` (Theorem 2.2):
  `isWeaklyCompact_of_isBounded_isClosed_convex`.
* `main.tex`, `\label{cor:CCB}` (Corollary 2.1):
  `IsWeaklyCompact.isClosed_and_isBounded`.
* `main.tex`, `\label{th:3.18}` (Theorem 2.3):
  `exists_weakly_convergent_subseq_of_isBounded`.
* `main.tex`, `\label{cor:coer}` (Corollary 2.2):
  `isCoercive_iff_forall_sublevelSet_isWeaklyCompact`,
  `sublevelSet_isClosed_and_isBounded_of_isCoercive`.
* `main.tex`, `\label{th:existence}` (Theorem 2.4):
  `exists_isMinOn_and_bddBelow_of_isCompact`.

## Formalization Notes

* In `arXiv:2302.02072v1`, Definition 2.2(a) defines a set
  $A \subset X$ to be "weakly-compact" when its weak closure $\overline{A}^w$ is compact in the
  weak topology (i.e., *relatively* weakly compact, formalized as `IsRelWeaklyCompact`), whereas
  Fact 2.1 and Corollary 2.1 assert that every
  weakly compact set is weakly closed and norm-closed. Under the literal relative-compactness
  wording of Definition 2.2(a), the open unit ball $B(0, 1)$ in the real Hilbert space
  $\ell^2(\mathbb{N})$ is nonempty and has weakly compact weak closure $\overline{B}(0, 1)$, yet is
  neither weakly closed nor norm-closed (`openUnitBall_isRelWeaklyCompact_not_closed_lp2`). All
  theorems in Section 2 and subsequent sections hold under standard weak compactness `IsCompact` in
  the weak topology (`IsWeaklyCompact`), which coincides with `IsRelWeaklyCompact` on weakly closed
  sets (`IsWeaklyClosed.isWeaklyCompact_iff_isRelWeaklyCompact`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_02072

open Bornology Filter Function Metric Set Topology
open scoped ENNReal

/-! ### 1. Weak closure, weak compactness, sequential compactness, and coercivity -/

section WeakCompactnessAndCoercivity

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- The weak closure $\overline{A}^w$ of a subset $A \subseteq X$, obtained by taking the
topological closure of `toWeakSpace ℝ X '' A` in `WeakSpace ℝ X` and pulling back to $X$. -/
noncomputable def weakClosure (A : Set X) : Set X :=
  (toWeakSpace ℝ X).symm '' closure (toWeakSpace ℝ X '' A)

/-- Definitional equality for `weakClosure`. -/
theorem weakClosure_def (A : Set X) :
    weakClosure A = (toWeakSpace ℝ X).symm '' closure (toWeakSpace ℝ X '' A) := by rfl

/-- Image of `weakClosure A` in `WeakSpace ℝ X` equals `closure (toWeakSpace ℝ X '' A)`. -/
@[simp, grind =]
theorem toWeakSpace_image_weakClosure (A : Set X) :
    toWeakSpace ℝ X '' weakClosure A = closure (toWeakSpace ℝ X '' A) :=
  (toWeakSpace ℝ X).image_symm_image _

/-- Membership in `weakClosure A` holds iff `toWeakSpace ℝ X x ∈ closure (toWeakSpace ℝ X '' A)`. -/
@[simp, grind =]
theorem mem_weakClosure_iff {A : Set X} {x : X} :
    x ∈ weakClosure A ↔ toWeakSpace ℝ X x ∈ closure (toWeakSpace ℝ X '' A) := by
  rw [weakClosure, mem_image]
  exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun hx ↦ ⟨toWeakSpace ℝ X x, hx, by simp⟩⟩

/-- Every set is contained in its weak closure: $A \subseteq \overline{A}^w$. -/
theorem subset_weakClosure (A : Set X) : A ⊆ weakClosure A :=
  fun _ hx ↦ mem_weakClosure_iff.mpr (subset_closure (mem_image_of_mem _ hx))

/-- The weak closure $\overline{A}^w$ is always weakly closed. -/
theorem isWeaklyClosed_weakClosure (A : Set X) : IsWeaklyClosed (weakClosure A) := by
  rw [isWeaklyClosed_iff, toWeakSpace_image_weakClosure]; exact isClosed_closure

/-- A weakly closed set equals its own weak closure. -/
theorem IsWeaklyClosed.weakClosure_eq {A : Set X} (hA : IsWeaklyClosed A) : weakClosure A = A := by
  apply (toWeakSpace ℝ X).injective.image_injective
  rw [toWeakSpace_image_weakClosure, (isWeaklyClosed_iff.mp hA).closure_eq]

/-- Idempotence of weak closure. -/
@[simp, grind =]
theorem weakClosure_weakClosure (A : Set X) : weakClosure (weakClosure A) = weakClosure A :=
  (isWeaklyClosed_weakClosure A).weakClosure_eq

/-- For a convex subset $A \subseteq X$, the strong closure and weak closure coincide:
$\mathrm{cl}\,A = \overline{A}^w$. -/
theorem weakClosure_eq_closure_of_convex {A : Set X} (hA : Convex ℝ A) :
    weakClosure A = closure A := by
  have : LocallyConvexSpace ℝ X := NormedSpace.toLocallyConvexSpace
  apply (toWeakSpace ℝ X).injective.image_injective
  rw [toWeakSpace_image_weakClosure, hA.toWeakSpace_closure ℝ]

/-- A subset $K \subseteq X$ is weakly compact when its image in `WeakSpace ℝ X` is compact. -/
def IsWeaklyCompact (K : Set X) : Prop := IsCompact (toWeakSpace ℝ X '' K)

/-- Definitional unfolding of `IsWeaklyCompact`. -/
theorem isWeaklyCompact_def (K : Set X) : IsWeaklyCompact K ↔ IsCompact (toWeakSpace ℝ X '' K) :=
  Iff.rfl

/-- Simp characterization of `IsWeaklyCompact`. -/
@[simp, grind =]
theorem isWeaklyCompact_iff {K : Set X} : IsWeaklyCompact K ↔ IsCompact (toWeakSpace ℝ X '' K) :=
  Iff.rfl

/-- A subset $A \subseteq X$ is relatively weakly compact when the weak closure of its image in
`WeakSpace ℝ X` is compact (matching the literal wording of Definition 2.2(a) in the source). -/
def IsRelWeaklyCompact (A : Set X) : Prop := IsCompact (closure (toWeakSpace ℝ X '' A))

/-- Definitional unfolding of `IsRelWeaklyCompact`. -/
theorem isRelWeaklyCompact_def (A : Set X) :
    IsRelWeaklyCompact A ↔ IsCompact (closure (toWeakSpace ℝ X '' A)) := Iff.rfl

/-- Simp characterization of `IsRelWeaklyCompact`. -/
@[simp, grind =]
theorem isRelWeaklyCompact_iff {A : Set X} :
    IsRelWeaklyCompact A ↔ IsCompact (closure (toWeakSpace ℝ X '' A)) := Iff.rfl

/-- Relative weak compactness of $A$ is equivalent to weak compactness of $\overline{A}^w$. -/
theorem isRelWeaklyCompact_iff_isWeaklyCompact_weakClosure {A : Set X} :
    IsRelWeaklyCompact A ↔ IsWeaklyCompact (weakClosure A) := by
  rw [IsRelWeaklyCompact, IsWeaklyCompact, toWeakSpace_image_weakClosure]

/-- For a weakly closed set $K$, weak compactness and relative weak compactness coincide. -/
theorem IsWeaklyClosed.isWeaklyCompact_iff_isRelWeaklyCompact {K : Set X} (hK : IsWeaklyClosed K) :
    IsWeaklyCompact K ↔ IsRelWeaklyCompact K := by
  rw [isRelWeaklyCompact_iff_isWeaklyCompact_weakClosure, hK.weakClosure_eq]

/-- A weakly closed subset of a weakly compact set is weakly compact. -/
theorem IsWeaklyCompact.of_isWeaklyClosed_subset {K B : Set X}
    (hB : IsWeaklyCompact B) (hK : IsWeaklyClosed K) (hKB : K ⊆ B) : IsWeaklyCompact K :=
  hB.of_isClosed_subset (isWeaklyClosed_iff.mp hK) (image_mono hKB)

omit [NormedSpace ℝ X] in
/-- A subset $A \subseteq X$ is (strongly) sequentially compact when every sequence in $A$ has a
subsequence converging strongly to a limit in $A$. -/
def IsSeqCompactSet (A : Set X) : Prop := IsSeqCompact A

omit [NormedSpace ℝ X] in
/-- Definitional unfolding of `IsSeqCompactSet`. -/
theorem isSeqCompactSet_def (A : Set X) : IsSeqCompactSet A ↔ IsSeqCompact A := Iff.rfl

omit [NormedSpace ℝ X] in
/-- Explicit subsequence characterization of `IsSeqCompactSet`. -/
@[simp, grind =]
theorem isSeqCompactSet_iff_subseq {A : Set X} :
    IsSeqCompactSet A ↔
      ∀ u : ℕ → X, (∀ n, u n ∈ A) →
        ∃ x ∈ A, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 x) := Iff.rfl

/-- A subset $A \subseteq X$ is weakly sequentially compact when its image in `WeakSpace ℝ X` is
sequentially compact. -/
def IsWeaklySeqCompact (A : Set X) : Prop := IsSeqCompact (toWeakSpace ℝ X '' A)

/-- Definitional unfolding of `IsWeaklySeqCompact`. -/
theorem isWeaklySeqCompact_def (A : Set X) :
    IsWeaklySeqCompact A ↔ IsSeqCompact (toWeakSpace ℝ X '' A) := Iff.rfl

/-- Explicit subsequence characterization of `IsWeaklySeqCompact A`: every sequence in $A$ admits a
subsequence converging weakly to a limit in $A$. -/
theorem isWeaklySeqCompact_iff_subseq {A : Set X} :
    IsWeaklySeqCompact A ↔
      ∀ u : ℕ → X, (∀ n, u n ∈ A) →
        ∃ x ∈ A, ∃ σ : ℕ → ℕ, StrictMono σ ∧
          Tendsto (fun k ↦ toWeakSpace ℝ X (u (σ k))) atTop (𝓝 (toWeakSpace ℝ X x)) := by
  refine ⟨fun hA u hu ↦ ?_, fun hA w hw ↦ ?_⟩
  · obtain ⟨_, ⟨x, hxA, rfl⟩, σ, hσ, hlim⟩ := hA fun n ↦ mem_image_of_mem _ (hu n)
    exact ⟨x, hxA, σ, hσ, hlim⟩
  · choose u huA huw using hw
    obtain ⟨x, hxA, σ, hσ, hlim⟩ := hA u huA
    exact ⟨toWeakSpace ℝ X x, mem_image_of_mem _ hxA, σ, hσ,
      by simpa only [Function.comp_def, huw] using hlim⟩

omit [NormedSpace ℝ X] in
/-- An extended-real function $\varphi : X \to \overline{\mathbb{R}}$ is coercive when
$\lim_{\|x\| \to \infty} \varphi(x) = +\infty$ along the filter `Bornology.cobounded X`. -/
def IsCoercive (φ : X → EReal) : Prop := Tendsto φ (cobounded X) (𝓝 (⊤ : EReal))

omit [NormedSpace ℝ X] in
/-- Definitional unfolding of `IsCoercive`. -/
theorem isCoercive_def (φ : X → EReal) : IsCoercive φ ↔ Tendsto φ (cobounded X) (𝓝 (⊤ : EReal)) :=
  Iff.rfl

omit [NormedSpace ℝ X] in
/-- Simp characterization of `IsCoercive` via `Tendsto φ (cobounded X) (𝓝 ⊤)`. -/
@[simp, grind =]
theorem isCoercive_iff {φ : X → EReal} : IsCoercive φ ↔ Tendsto φ (cobounded X) (𝓝 (⊤ : EReal)) :=
  Iff.rfl

omit [NormedSpace ℝ X] in
/-- Equivalence between coercivity $\lim_{\|x\| \to \infty} \varphi(x) = +\infty$ and boundedness of
every real sublevel set $\mathrm{lev}_\varphi(\alpha)$. -/
theorem isCoercive_iff_forall_sublevelSet_isBounded {φ : X → EReal} :
    IsCoercive φ ↔ ∀ α : ℝ, IsBounded (sublevelSet φ α) := by
  simp_rw [IsCoercive, ← TauCeti.isNormCoercive_iff_tendsto_cobounded, TauCeti.isNormCoercive_iff,
    sublevelSet_def]

end WeakCompactnessAndCoercivity

/-! ### 2. Main functional-analytic theorems and corollaries of Section 2 -/

section MainPreliminariesTheorems

/-- Every weakly compact subset of a real normed space is weakly closed (since `WeakSpace ℝ X` is
Hausdorff by Hahn–Banach separation). -/
theorem IsWeaklyCompact.isWeaklyClosed {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hK : IsWeaklyCompact K) : IsWeaklyClosed K :=
  isWeaklyClosed_iff.mpr (IsCompact.isClosed hK)

/-- Counterexample on the real Hilbert space $\ell^2(\mathbb{N}) = \mathrm{lp}(\mathbb{N}, 2)$
showing that the open unit ball $B(0, 1)$ is nonempty and satisfies the literal relative weak
compactness condition `IsRelWeaklyCompact` ($\overline{B(0, 1)}^w = \overline{B}(0, 1)$ is weakly
compact), yet is neither weakly closed nor norm-closed. -/
theorem openUnitBall_isRelWeaklyCompact_not_closed_lp2 :
    let X := lp (fun _ : ℕ ↦ ℝ) 2
    let B : Set X := Metric.ball 0 1
    B.Nonempty ∧ IsRelWeaklyCompact B ∧ weakClosure B = Metric.closedBall 0 1 ∧
      ¬ IsWeaklyClosed B ∧ ¬ IsClosed B := by
  intro X B
  have hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ X) :=
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  have hwc : weakClosure B = Metric.closedBall (0 : X) 1 := by
    rw [weakClosure_eq_closure_of_convex (convex_ball (0 : X) 1), closure_ball (0 : X) one_ne_zero]
  have hrel : IsRelWeaklyCompact B := by
    rw [isRelWeaklyCompact_iff_isWeaklyCompact_weakClosure, hwc, IsWeaklyCompact]
    exact TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 1
  have hnot_closed : ¬ IsClosed B := fun hcl ↦ by
    have heq : Metric.closedBall (0 : X) 1 = B := by
      rw [← closure_ball (0 : X) one_ne_zero, hcl.closure_eq]
    let e₀ : X := lp.single 2 0 (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by
      change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1
      rw [lp.norm_single two_pos, norm_one]
    have he₀_b : e₀ ∈ B := heq ▸ mem_closedBall_zero_iff.mpr he₀_norm.le
    linarith [mem_ball_zero_iff.mp he₀_b]
  exact ⟨⟨0, Metric.mem_ball_self one_pos⟩, hrel, hwc, fun hwcl ↦ hnot_closed hwcl.isClosed,
    hnot_closed⟩

/-- **Eberlein–Šmulian theorem for weak closures.** In any real normed space $E$, the weak closure
$B = \overline{A}^w$ of $A \subseteq E$ is weakly compact if and only if $B$ is weakly sequentially
compact. -/
theorem isWeaklyCompact_weakClosure_iff_isWeaklySeqCompact {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Set E) :
    IsWeaklyCompact (weakClosure A) ↔ IsWeaklySeqCompact (weakClosure A) :=
  TauCeti.isCompact_toWeakSpace_iff_isSeqCompact

/-- **Eberlein–Šmulian theorem.** In any real normed space $E$, a subset $K \subseteq E$ is weakly
compact if and only if it is weakly sequentially compact. -/
theorem isWeaklyCompact_iff_isWeaklySeqCompact {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} :
    IsWeaklyCompact K ↔ IsWeaklySeqCompact K :=
  TauCeti.isCompact_toWeakSpace_iff_isSeqCompact

/-- Every bounded, norm-closed, convex subset $K$ of a reflexive real normed space $E$ is weakly
compact. -/
theorem isWeaklyCompact_of_isBounded_isClosed_convex {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {K : Set E} (hbdd : IsBounded K) (hcl : IsClosed K) (hconv : Convex ℝ K) :
    IsWeaklyCompact K :=
  TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hE hcl hconv hbdd

/-- Every weakly compact subset $K$ of a real normed space $X$ is norm-closed and norm-bounded. -/
theorem IsWeaklyCompact.isClosed_and_isBounded {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X} (hK : IsWeaklyCompact K) :
    IsClosed K ∧ IsBounded K :=
  ⟨hK.isWeaklyClosed.isClosed, by
    simpa only [preimage_image_eq K (toWeakSpace ℝ X).injective] using
      hK.isBounded_toWeakSpace_preimage⟩

/-- In a reflexive real normed space $X$, every norm-bounded sequence $(x_n)_{n \in \mathbb{N}}$
admits a weakly convergent subsequence $(x_{n_k})_{k \in \mathbb{N}}$. -/
theorem exists_weakly_convergent_subseq_of_isBounded {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {x : ℕ → X} (hbdd : IsBounded (range x)) :
    ∃ x₀ : X, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ X (x (σ k))) atTop (𝓝 (toWeakSpace ℝ X x₀)) :=
  TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hX hbdd) (fun n ↦ mem_range_self n)

/-- On a reflexive real normed space $X$, a weakly lower semicontinuous function
$\varphi : X \to \overline{\mathbb{R}}$ is coercive if and only if all of its real sublevel sets
$\mathrm{lev}_\varphi(\alpha)$ ($\alpha \in \mathbb{R}$) are weakly compact. -/
theorem isCoercive_iff_forall_sublevelSet_isWeaklyCompact {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {φ : X → EReal} (hφ : IsWeakLsc φ) :
    IsCoercive φ ↔ ∀ α : ℝ, IsWeaklyCompact (sublevelSet φ α) := by
  refine ⟨fun hcoerc α ↦ ?_, fun hwc ↦ isCoercive_iff_forall_sublevelSet_isBounded.mpr
    fun α ↦ (hwc α).isClosed_and_isBounded.2⟩
  rw [isWeaklyCompact_iff_isWeaklySeqCompact, isWeaklySeqCompact_iff_subseq]
  intro u hu
  have hbdd_u : IsBounded (range u) :=
    (isCoercive_iff_forall_sublevelSet_isBounded.mp hcoerc α).subset (range_subset_iff.mpr hu)
  obtain ⟨x₀, σ, hσ, hlim⟩ := exists_weakly_convergent_subseq_of_isBounded hX hbdd_u
  refine ⟨x₀, mem_sublevelSet_iff.mpr ?_, σ, hσ, hlim⟩
  exact (hφ.le_liminf_of_tendsto hlim).trans
    ((liminf_le_liminf (Eventually.of_forall fun k ↦
      mem_sublevelSet_iff.mp (hu (σ k)))).trans_eq (liminf_const (α : EReal)))

/-- When $\varphi : X \to \overline{\mathbb{R}}$ is weakly lower semicontinuous and coercive on a
reflexive real normed space $X$, every real sublevel set $\mathrm{lev}_\varphi(\alpha)$ is
norm-closed and norm-bounded. -/
theorem sublevelSet_isClosed_and_isBounded_of_isCoercive {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {φ : X → EReal} (hφ : IsWeakLsc φ) (hcoerc : IsCoercive φ) (α : ℝ) :
    IsClosed (sublevelSet φ α) ∧ IsBounded (sublevelSet φ α) :=
  ((isCoercive_iff_forall_sublevelSet_isWeaklyCompact hX hφ).mp hcoerc α).isClosed_and_isBounded

/-- Weierstrass existence theorem on any topological space $E$: if $\varphi : E \to
\overline{\mathbb{R}}$ is proper and lower semicontinuous, and $A \subseteq E$ is compact with
$\mathrm{dom}\,\varphi \cap A \neq \emptyset$, then $\varphi$ is bounded below on $A$ by a finite
real constant and attains a finite minimum on $A$. -/
theorem exists_isMinOn_and_bddBelow_of_isCompact {E : Type*} [TopologicalSpace E]
    {φ : E → EReal} (hproper : IsProper φ) (hlsc : LowerSemicontinuous φ)
    {A : Set E} (hA : IsCompact A) (hdomA : (effectiveDomain φ ∩ A).Nonempty) :
    (∃ b : ℝ, ∀ x ∈ A, (b : EReal) ≤ φ x) ∧
      ∃ x₀ ∈ A, IsMinOn φ A x₀ ∧ φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ := by
  obtain ⟨x₁, hx₁_dom, hx₁_A⟩ := hdomA
  obtain ⟨x₀, hx₀_A, hmin⟩ := (hlsc.lowerSemicontinuousOn A).exists_isMinOn ⟨x₁, hx₁_A⟩ hA
  have hx₀_ne_bot : φ x₀ ≠ ⊥ := hproper.ne_bot x₀
  have hx₀_ne_top : φ x₀ ≠ ⊤ :=
    (lt_of_le_of_lt (isMinOn_iff.mp hmin x₁ hx₁_A) (mem_effectiveDomain_iff.mp hx₁_dom)).ne
  refine ⟨⟨(φ x₀).toReal, fun x hx ↦ ?_⟩, x₀, hx₀_A, hmin, hx₀_ne_bot, hx₀_ne_top⟩
  rw [EReal.coe_toReal hx₀_ne_top hx₀_ne_bot]
  exact isMinOn_iff.mp hmin x hx

end MainPreliminariesTheorems

end Papers.arxiv_2302_02072
