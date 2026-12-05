module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Maleknia, Majid Soleimani-damaneh,
   "A descent subgradient method using Mifflin line search for nonsmooth nonconvex
   optimization", arXiv:2304.04028, https://arxiv.org/abs/2304.04028. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04028.LineSearch
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin

/-! # Computation of a `(δ, G_ε(x))`-Stationary Point (`arXiv:2304.04028`)

This module formalizes Section 4 and Appendix A of the
paper:
- sublevel sets `sublevelSet f α`, closedness/compactness under continuity and boundedness, and
  existence of a finite lower bound (`\eqref{L3-0}`);
- the adaptive subgradient reset rule `appendixAReset` (, `\eqref{A1}`, keeping
  the top-`l` active subgradients `χ_{[1]}, ..., χ_{[l]}` summing to at least `θ` together with
  `g*_k`), and the general validity predicate `IsValidReset` covering both unpruned `id` and
  `appendixAReset`;
- Algorithm 2 (`DG-SP`, ) and its reset variant, parameterized over
  any valid reset strategy `prune`;
- Lemma 4.1: finiteness of the set `\mathcal{A}` (`\eqref{Index-set}`) of
  descent iterations when Algorithm 2 does not terminate;
- Theorem 4.2: finite termination of Algorithm 2 (with or without the reset
  strategy) at a `(δ, G_ε(x))`-stationary point satisfying `f x_out ≤ f x₀`.

## Main declarations

- `Papers.arxiv_2304_04028.sublevelSet`: `α`-sublevel set `{x | f x ≤ α}`.
- `Papers.arxiv_2304_04028.IsValidReset`, `Papers.arxiv_2304_04028.activeResetSubgrads`,
  `Papers.arxiv_2304_04028.appendixAReset`: Appendix A reset rule.
- `Papers.arxiv_2304_04028.alg2GenState`, `alg2GenPoint`, `alg2GenWorkingSet`,
  `alg2GenGrad`, `alg2GenStopped`, `alg2GenBool`, `alg2DescentIdxSet`:
  Algorithm 2 parameterized by a working-set reset rule.
- `Papers.arxiv_2304_04028.alg2Gen_finite_descent_steps`: Lemma 4.1.
- `Papers.arxiv_2304_04028.alg2Gen_terminates`, `alg2_terminates`,
  `alg2Reset_terminates`: Theorem 4.2 and Remark 4.1.
- `Papers.arxiv_2304_04028.alg2OutputPoint`, `alg2OutputSet`, `alg2Output_spec`: packaged
  finite-termination output of `DG-SP`.

## Source correspondence

- `interactnlmsample.tex` (`arXiv:2304.04028`):
  Section 4 (, , `\eqref{Index-set}`, , ,
  ) and Appendix A (, `\eqref{A1}`, interpreting the active
  subgradient elements `\boldsymbol{\chi}_{[j]}` in place of the scalar symbol `\lambda_{[j]}`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2304_04028

open Filter Topology
open scoped InnerProductSpace

public section

section SublevelSets

variable {n : ℕ}

/-- The `α`-sublevel set `lev_α(f) = {x ∈ ℝ^n | f x ≤ α}`. -/
def sublevelSet (f : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | f x ≤ α}

/-- Definitional unfolding of `sublevelSet`. -/
theorem sublevelSet_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ) :
    sublevelSet f α = {x | f x ≤ α} := by
  rfl

/-- Membership characterization for `sublevelSet`. -/
@[simp]
theorem mem_sublevelSet {f : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sublevelSet f α ↔ f x ≤ α := by
  rfl

/-- Sublevel sets of a continuous function are closed. -/
theorem isClosed_sublevelSet {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) (α : ℝ) :
    IsClosed (sublevelSet f α) :=
  isClosed_le hf continuous_const

/-- Bounded sublevel sets of a continuous function on `ℝ^n` are compact. -/
theorem isCompact_sublevelSet {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) {α : ℝ}
    (hbd : Bornology.IsBounded (sublevelSet f α)) :
    IsCompact (sublevelSet f α) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_sublevelSet hf α) hbd

/-- Existence of a global lower bound `f* > -∞` when `sublevelSet f (f x₀)` is bounded
(`\eqref{L3-0}`). -/
theorem bddBelow_of_isBounded_sublevelSet {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Continuous f) (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) :
    ∃ fStar : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), fStar ≤ f x := by
  obtain ⟨xMin, hxMin, hmin⟩ :=
    (isCompact_sublevelSet hf hbd).exists_isMinOn ⟨x₀, mem_sublevelSet.2 le_rfl⟩ hf.continuousOn
  refine ⟨f xMin, fun x ↦ ?_⟩
  by_cases hx : f x ≤ f x₀
  · exact hmin hx
  · have h1 : f xMin ≤ f x₀ := mem_sublevelSet.1 hxMin
    linarith [not_le.1 hx]

end SublevelSets

section ResetStrategy

variable {n : ℕ}

/-- Validity condition for an optional working-set pruning/reset operator in Algorithm 2:
whenever `G` is nonempty, `prune G` is nonempty, remains
inside `convexHull ℝ G`, and retains `minNormConvHull G` in `convexHull ℝ (prune G)`. -/
def IsValidReset
    (prune : Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ G : Finset (EuclideanSpace ℝ (Fin n)), G.Nonempty →
    (prune G).Nonempty ∧
    (prune G : Set (EuclideanSpace ℝ (Fin n))) ⊆
      convexHull ℝ (G : Set (EuclideanSpace ℝ (Fin n))) ∧
    minNormConvHull G ∈ convexHull ℝ (prune G : Set (EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `IsValidReset`. -/
theorem isValidReset_def
    (prune : Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n))) :
    IsValidReset prune ↔
      ∀ G : Finset (EuclideanSpace ℝ (Fin n)), G.Nonempty →
        (prune G).Nonempty ∧
        (prune G : Set (EuclideanSpace ℝ (Fin n))) ⊆
          convexHull ℝ (G : Set (EuclideanSpace ℝ (Fin n))) ∧
        minNormConvHull G ∈ convexHull ℝ (prune G : Set (EuclideanSpace ℝ (Fin n))) := by
  rfl

/-- The identity map (Algorithm 2 without reset) is a valid reset rule. -/
theorem isValidReset_id : IsValidReset (id : Finset (EuclideanSpace ℝ (Fin n)) → Finset _) := by
  rw [isValidReset_def]
  intro G hG
  exact ⟨hG, subset_convexHull ℝ (G : Set (EuclideanSpace ℝ (Fin n))), minNormConvHull_mem hG⟩

private noncomputable def resetWeights {G : Finset (EuclideanSpace ℝ (Fin n))}
    (hG : G.Nonempty) : EuclideanSpace ℝ (Fin n) → ℝ := by
  classical
  exact Classical.choose (Finset.mem_convexHull'.1 (minNormConvHull_mem hG))

private lemma resetWeights_nonneg {G : Finset (EuclideanSpace ℝ (Fin n))} (hG : G.Nonempty) :
    ∀ g ∈ G, 0 ≤ resetWeights hG g := by
  classical
  exact (Classical.choose_spec (Finset.mem_convexHull'.1 (minNormConvHull_mem hG))).1

private lemma resetWeights_sum {G : Finset (EuclideanSpace ℝ (Fin n))} (hG : G.Nonempty) :
    ∑ g ∈ G, resetWeights hG g = 1 := by
  classical
  exact (Classical.choose_spec (Finset.mem_convexHull'.1 (minNormConvHull_mem hG))).2.1

private lemma resetWeights_combo {G : Finset (EuclideanSpace ℝ (Fin n))} (hG : G.Nonempty) :
    ∑ g ∈ G, resetWeights hG g • g = minNormConvHull G := by
  classical
  exact (Classical.choose_spec (Finset.mem_convexHull'.1 (minNormConvHull_mem hG))).2.2

private noncomputable def resetPerm {G : Finset (EuclideanSpace ℝ (Fin n))}
    (hG : G.Nonempty) : Equiv.Perm (Fin G.card) :=
  Tuple.sortDesc (fun j : Fin G.card ↦ resetWeights hG (G.equivFin.symm j).1)

private noncomputable def resetSortedElem {G : Finset (EuclideanSpace ℝ (Fin n))}
    (hG : G.Nonempty) (j : Fin G.card) : EuclideanSpace ℝ (Fin n) :=
  (G.equivFin.symm (resetPerm hG j)).1

private noncomputable def resetSortedWeight {G : Finset (EuclideanSpace ℝ (Fin n))}
    (hG : G.Nonempty) (j : Fin G.card) : ℝ :=
  resetWeights hG (resetSortedElem hG j)

private lemma resetSortedElem_mem {G : Finset (EuclideanSpace ℝ (Fin n))} (hG : G.Nonempty)
    (j : Fin G.card) :
    resetSortedElem hG j ∈ G :=
  (G.equivFin.symm (resetPerm hG j)).2

private lemma antitone_resetSortedWeight {G : Finset (EuclideanSpace ℝ (Fin n))}
    (hG : G.Nonempty) :
    Antitone (resetSortedWeight hG) := by
  intro i j hij
  exact Tuple.antitone_sortDesc
    (fun m : Fin G.card ↦ resetWeights hG (G.equivFin.symm m).1) hij

private noncomputable def resetPrefixSum {G : Finset (EuclideanSpace ℝ (Fin n))}
    (hG : G.Nonempty) (k : ℕ) : ℝ :=
  ∑ j : Fin G.card, if (j : ℕ) ≤ k then resetSortedWeight hG j else 0

private lemma resetPrefixSum_last {G : Finset (EuclideanSpace ℝ (Fin n))} (hG : G.Nonempty) :
    resetPrefixSum hG (G.card - 1) = 1 := by
  rw [resetPrefixSum]
  have hle : ∀ j : Fin G.card, (j : ℕ) ≤ G.card - 1 := fun j ↦ Nat.le_sub_one_of_lt j.isLt
  simp only [hle, ↓reduceIte]
  have hsum : (∑ j : Fin G.card, resetSortedWeight hG j) = ∑ g ∈ G, resetWeights hG g := by
    rw [← Finset.sum_coe_sort G (resetWeights hG)]
    exact Fintype.sum_equiv ((resetPerm hG).trans G.equivFin.symm)
      (fun j ↦ resetSortedWeight hG j) (fun x : G ↦ resetWeights hG x.1) (fun _ ↦ rfl)
  rw [hsum, resetWeights_sum hG]

private lemma exists_resetPrefixSum_ge {G : Finset (EuclideanSpace ℝ (Fin n))} (hG : G.Nonempty)
    {θ : ℝ} (hθ : θ ≤ 1) :
    ∃ k : ℕ, k < G.card ∧ θ ≤ resetPrefixSum hG k :=
  ⟨G.card - 1, Nat.sub_lt hG.card_pos zero_lt_one, hθ.trans_eq (resetPrefixSum_last hG).symm⟩

private noncomputable def resetCutIdx {G : Finset (EuclideanSpace ℝ (Fin n))} (hG : G.Nonempty)
    {θ : ℝ} (hθ : θ ≤ 1) : ℕ := by
  classical
  exact Nat.find (exists_resetPrefixSum_ge hG hθ)

private lemma theta_le_resetPrefixSum_cutIdx {G : Finset (EuclideanSpace ℝ (Fin n))}
    (hG : G.Nonempty) {θ : ℝ} (hθ : θ ≤ 1) :
    θ ≤ resetPrefixSum hG (resetCutIdx hG hθ) := by
  classical
  exact (Nat.find_spec (exists_resetPrefixSum_ge hG hθ)).2

/-- Top-weight active subgradient subset `{χ_{[1]}, ..., χ_{[l]}}` of `G` in Appendix A, keeping
the minimal prefix of descending convex-combination weights
whose sum reaches `θ`. -/
noncomputable def activeResetSubgrads (θ : ℝ) (G : Finset (EuclideanSpace ℝ (Fin n))) :
    Finset (EuclideanSpace ℝ (Fin n)) :=
  if h : G.Nonempty ∧ θ ≤ 1 then
    (Finset.univ.filter fun j : Fin G.card ↦ (j : ℕ) ≤ resetCutIdx h.1 h.2).image
      (resetSortedElem h.1)
  else
    G

/-- Every element retained by `activeResetSubgrads` belongs to `G`. -/
theorem activeResetSubgrads_subset (θ : ℝ) (G : Finset (EuclideanSpace ℝ (Fin n))) :
    activeResetSubgrads θ G ⊆ G := by
  unfold activeResetSubgrads
  split_ifs with h
  · intro g hg
    rcases Finset.mem_image.1 hg with ⟨j, _, rfl⟩
    exact resetSortedElem_mem h.1 j
  · exact Finset.Subset.rfl

/-- `activeResetSubgrads θ G` is nonempty whenever `G` is nonempty. -/
theorem activeResetSubgrads_nonempty {G : Finset (EuclideanSpace ℝ (Fin n))} (hG : G.Nonempty)
    (θ : ℝ) :
    (activeResetSubgrads θ G).Nonempty := by
  unfold activeResetSubgrads
  split_ifs with h
  · let j₀ : Fin G.card := ⟨0, h.1.card_pos⟩
    refine ⟨resetSortedElem h.1 j₀, Finset.mem_image.2 ⟨j₀, ?_, rfl⟩⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ j₀, Nat.zero_le _⟩
  · exact hG

/-- Whenever `G.Nonempty` and `θ ≤ 1`, there exist convex-combination weights `w` for
`minNormConvHull G`, a descending-weight enumeration `e : Fin G.card ≃ G`, and a minimal cutoff
index `l < G.card` such that the retained set `activeResetSubgrads θ G` equals the top `l + 1`
elements `{e 0, ..., e l}` whose weights sum to at least `θ`. -/
theorem activeResetSubgrads_prefix_prop {G : Finset (EuclideanSpace ℝ (Fin n))} (hG : G.Nonempty)
    {θ : ℝ} (hθ : θ ≤ 1) :
    ∃ (w : EuclideanSpace ℝ (Fin n) → ℝ) (e : Fin G.card ≃ G) (l : ℕ),
      (∀ g ∈ G, 0 ≤ w g) ∧
      (∑ g ∈ G, w g = 1) ∧
      (∑ g ∈ G, w g • g = minNormConvHull G) ∧
      Antitone (fun j : Fin G.card ↦ w (e j).1) ∧
      l < G.card ∧
      (θ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin G.card ↦ (j : ℕ) ≤ l), w (e j).1) ∧
      (∀ k < l, ∑ j ∈ Finset.univ.filter (fun j : Fin G.card ↦ (j : ℕ) ≤ k), w (e j).1 < θ) ∧
      activeResetSubgrads θ G =
        (Finset.univ.filter (fun j : Fin G.card ↦ (j : ℕ) ≤ l)).image (fun j ↦ (e j).1) := by
  classical
  refine ⟨resetWeights hG, (resetPerm hG).trans G.equivFin.symm, resetCutIdx hG hθ,
    resetWeights_nonneg hG, resetWeights_sum hG, resetWeights_combo hG, ?_, ?_, ?_, ?_, ?_⟩
  · exact antitone_resetSortedWeight hG
  · exact (Nat.find_spec (exists_resetPrefixSum_ge hG hθ)).1
  · have hsum := theta_le_resetPrefixSum_cutIdx hG hθ
    rw [resetPrefixSum, ← Finset.sum_filter] at hsum
    exact hsum
  · intro k hk
    have hnot : ¬ (k < G.card ∧ θ ≤ resetPrefixSum hG k) :=
      Nat.find_min (exists_resetPrefixSum_ge hG hθ) hk
    have hk_lt : k < G.card :=
      lt_trans hk (Nat.find_spec (exists_resetPrefixSum_ge hG hθ)).1
    have hlt : resetPrefixSum hG k < θ := lt_of_not_ge (fun hle ↦ hnot ⟨hk_lt, hle⟩)
    rw [resetPrefixSum, ← Finset.sum_filter] at hlt
    exact hlt
  · simp only [activeResetSubgrads, hG, hθ, and_self, ↓reduceDIte]
    rfl

/-- Appendix A adaptive reset rule (, `\eqref{A1}`): when `2 < M` and
`G.card = M - 1`, reduces `G` to `{χ_{[1]}, ..., χ_{[l]}} ∪ {minNormConvHull G}`; otherwise leaves
`G` unchanged. -/
noncomputable def appendixAReset (M : ℕ) (θ : ℝ) (G : Finset (EuclideanSpace ℝ (Fin n))) :
    Finset (EuclideanSpace ℝ (Fin n)) :=
  if 2 < M ∧ G.card = M - 1 then
    insert (minNormConvHull G) (activeResetSubgrads θ G)
  else
    G

/-- Definitional unfolding of `appendixAReset`. -/
theorem appendixAReset_def (M : ℕ) (θ : ℝ) (G : Finset (EuclideanSpace ℝ (Fin n))) :
    appendixAReset M θ G =
      if 2 < M ∧ G.card = M - 1 then
        insert (minNormConvHull G) (activeResetSubgrads θ G)
      else
        G := by
  rfl

/-- `appendixAReset M θ` satisfies `IsValidReset` for all `M : ℕ` and `θ : ℝ`, ensuring
Theorem 4.2 holds verbatim under the Appendix A reset strategy. -/
theorem isValidReset_appendixAReset (M : ℕ) (θ : ℝ) :
    IsValidReset (appendixAReset (n := n) M θ) := by
  rw [isValidReset_def]
  intro G hG
  rw [appendixAReset_def]
  split_ifs with htrig
  · refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
    · intro g hg
      rcases Finset.mem_coe.1 hg with hg'
      rcases Finset.mem_insert.1 hg' with rfl | hgSub
      · exact minNormConvHull_mem hG
      · exact subset_convexHull ℝ (G : Set (EuclideanSpace ℝ (Fin n)))
          (Finset.mem_coe.2 (activeResetSubgrads_subset θ G hgSub))
    · exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
  · exact ⟨hG, subset_convexHull ℝ (G : Set (EuclideanSpace ℝ (Fin n))), minNormConvHull_mem hG⟩

end ResetStrategy

section ApproxStationaryAlg

variable {n : ℕ}

/-- One step of Algorithm 2 with working-set pruning rule `prune`. -/
noncomputable def alg2GenState
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ}
    (hβ₁₂ : β₁ < β₂) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × Finset (EuclideanSpace ℝ (Fin n))
  | 0 => (x₀, {subgrad 0 x₀})
  | k + 1 =>
    let state := alg2GenState hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune x₀ k
    let xk := state.1
    let Gk := state.2
    let gk := minNormConvHull Gk
    if hle : ‖gk‖ ≤ δ then
      (xk, Gk)
    else
      have hgk_ne : gk ≠ 0 := by
        intro hzero
        apply hle
        rw [hzero, norm_zero]
        exact hδ.le
      let ξ : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦
        subgrad (k + 1) (xk + lsStep f ε β₁ xk gk t₀ (pickT k) i • descentDir gk)
      have hξ : ∀ i, ξ i ∈ VariationalAnalysis.clarkeGradSubdiff f
          (xk + lsStep f ε β₁ xk gk t₀ (pickT k) i • descentDir gk) :=
        fun i ↦ hsubgrad (k + 1) _
      let b := twoPointLineSearchBool hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε
        xk gk hgk_ne (pickT k) (hpick k) ξ hξ
      let s := twoPointLineSearchPoint hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε
        xk gk hgk_ne (pickT k) (hpick k) ξ hξ
      if b then
        (s, {subgrad (k + 1) s})
      else
        (xk, insert s (prune Gk))

/-- Iterate `x_k` at step `k` of Algorithm 2. -/
noncomputable def alg2GenPoint
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ}
    (hβ₁₂ : β₁ < β₂) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (alg2GenState hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune x₀ k).1

/-- Working set `G_ε(x_k)` at step `k` of Algorithm 2. -/
noncomputable def alg2GenWorkingSet
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ}
    (hβ₁₂ : β₁ < β₂) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Finset (EuclideanSpace ℝ (Fin n)) :=
  (alg2GenState hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune x₀ k).2

/-- Minimum-norm vector `g*_k = argmin {‖g‖ : g ∈ conv G_ε(x_k)}` at step `k` of Algorithm 2. -/
noncomputable def alg2GenGrad
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ}
    (hβ₁₂ : β₁ < β₂) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  minNormConvHull (alg2GenWorkingSet hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune x₀ k)

/-- Stopping predicate `‖g*_k‖ ≤ δ` (Line 4 of Algorithm 2, ). -/
def alg2GenStopped
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ}
    (hβ₁₂ : β₁ < β₂) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : Prop :=
  ‖alg2GenGrad hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune x₀ k‖ ≤ δ

/-- Definitional unfolding of `alg2GenStopped`. -/
theorem alg2GenStopped_def
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ}
    (hβ₁₂ : β₁ < β₂) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alg2GenStopped hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
        pickT hpick subgrad hsubgrad prune x₀ k ↔
      ‖alg2GenGrad hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
        pickT hpick subgrad hsubgrad prune x₀ k‖ ≤ δ := by
  rfl

/-- Line search indicator `I_k` returned by `T-PLS` at active step `k` of Algorithm 2
(`false` if Algorithm 2 has already stopped at `k`). -/
noncomputable def alg2GenBool
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ}
    (hβ₁₂ : β₁ < β₂) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : Bool :=
  let xk := alg2GenPoint hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune x₀ k
  let gk := alg2GenGrad hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune x₀ k
  if hle : ‖gk‖ ≤ δ then
    false
  else
    have hgk_ne : gk ≠ 0 := by
      intro hzero
      apply hle
      rw [hzero, norm_zero]
      exact hδ.le
    let ξ : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦
      subgrad (k + 1) (xk + lsStep f ε β₁ xk gk t₀ (pickT k) i • descentDir gk)
    have hξ : ∀ i, ξ i ∈ VariationalAnalysis.clarkeGradSubdiff f
        (xk + lsStep f ε β₁ xk gk t₀ (pickT k) i • descentDir gk) :=
      fun i ↦ hsubgrad (k + 1) _
    twoPointLineSearchBool hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε
      xk gk hgk_ne (pickT k) (hpick k) ξ hξ

/-- Index set `𝒜 = {k ∈ ℕ | ¬ stopped k ∧ I_k = 1}` of descent steps (`\eqref{Index-set}`). -/
def alg2DescentIdxSet
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ}
    (hβ₁₂ : β₁ < β₂) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) : Set ℕ :=
  {k : ℕ |
    ¬ alg2GenStopped hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
        pickT hpick subgrad hsubgrad prune x₀ k ∧
      alg2GenBool hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
        pickT hpick subgrad hsubgrad prune x₀ k = true}

@[simp]
theorem alg2GenPoint_zero
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ}
    (hβ₁₂ : β₁ < β₂) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    alg2GenPoint hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune x₀ 0 = x₀ := by
  rfl

@[simp]
theorem alg2GenWorkingSet_zero
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ}
    (hβ₁₂ : β₁ < β₂) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    alg2GenWorkingSet hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune x₀ 0 = {subgrad 0 x₀} := by
  rfl

/-- Every working set `G_ε(x_k)` along Algorithm 2 is nonempty. -/
theorem alg2GenWorkingSet_nonempty
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ}
    (hβ₁₂ : β₁ < β₂) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ k : ℕ, (alg2GenWorkingSet hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune x₀ k).Nonempty := by
  intro k
  induction k with
  | zero => exact Finset.singleton_nonempty _
  | succ k ih =>
    change (alg2GenState hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune x₀ (k + 1)).2.Nonempty
    rw [alg2GenState]
    dsimp only
    split_ifs
    · exact ih
    · exact Finset.singleton_nonempty _
    · exact Finset.insert_nonempty _ _

private lemma alg2Gen_step_spec
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ}
    (hε1 : ε ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let x := alg2GenPoint hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune x₀
    let G := alg2GenWorkingSet hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune x₀
    let g := alg2GenGrad hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune x₀
    (alg2GenStopped hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
        pickT hpick subgrad hsubgrad prune x₀ k →
      x (k + 1) = x k ∧ G (k + 1) = G k) ∧
    ((¬ alg2GenStopped hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
          pickT hpick subgrad hsubgrad prune x₀ k ∧
        alg2GenBool hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
          pickT hpick subgrad hsubgrad prune x₀ k = true) →
      f (x (k + 1)) - f (x k) ≤ -β₁ * tBar * δ ∧
      G (k + 1) = {subgrad (k + 1) (x (k + 1))}) ∧
    ((¬ alg2GenStopped hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
          pickT hpick subgrad hsubgrad prune x₀ k ∧
        alg2GenBool hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
          pickT hpick subgrad hsubgrad prune x₀ k = false) →
      x (k + 1) = x k ∧
      ∃ ξ : EuclideanSpace ℝ (Fin n),
        ξ ∈ goldsteinOpenSubdiff f ε (x k) ∧
        G (k + 1) = insert ξ (prune (G k)) ∧
        -(β₂ * ‖g k‖) ≤ ⟪ξ, descentDir (g k)⟫_ℝ) ∧
    f (x (k + 1)) ≤ f (x k) := by
  intro x G g
  by_cases hstop : alg2GenStopped hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune x₀ k
  · have hstop_st : ‖minNormConvHull (alg2GenState hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
        pickT hpick subgrad hsubgrad prune x₀ k).2‖ ≤ δ := hstop
    have hx_eq : x (k + 1) = x k := by
      change (alg2GenState hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
        pickT hpick subgrad hsubgrad prune x₀ (k + 1)).1 = x k
      rw [alg2GenState]
      dsimp only
      simp only [hstop_st, ↓reduceDIte]
      rfl
    have hG_eq : G (k + 1) = G k := by
      change (alg2GenState hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
        pickT hpick subgrad hsubgrad prune x₀ (k + 1)).2 = G k
      rw [alg2GenState]
      dsimp only
      simp only [hstop_st, ↓reduceDIte]
      rfl
    refine ⟨fun _ ↦ ⟨hx_eq, hG_eq⟩, fun h ↦ absurd hstop h.1, fun h ↦ absurd hstop h.1, ?_⟩
    rw [hx_eq]
  · have hgk_ne : g k ≠ 0 := by
      intro hzero
      apply hstop
      change ‖g k‖ ≤ δ
      rw [hzero, norm_zero]
      exact hδ.le
    have hδ_lt : δ < ‖g k‖ := lt_of_not_ge hstop
    have hnot_st : ¬ ‖minNormConvHull (alg2GenState hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
        pickT hpick subgrad hsubgrad prune x₀ k).2‖ ≤ δ := hstop
    let ξSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦
      subgrad (k + 1) (x k + lsStep f ε β₁ (x k) (g k) t₀ (pickT k) i • descentDir (g k))
    have hξSeq : ∀ i, ξSeq i ∈ VariationalAnalysis.clarkeGradSubdiff f
        (x k + lsStep f ε β₁ (x k) (g k) t₀ (pickT k) i • descentDir (g k)) :=
      fun i ↦ hsubgrad (k + 1) _
    have hspec := twoPointLineSearch_spec hf hwus hε1 hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε
      (x k) (g k) hgk_ne (pickT k) (hpick k) ξSeq hξSeq
    have hb_eq : alg2GenBool hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
        pickT hpick subgrad hsubgrad prune x₀ k =
        twoPointLineSearchBool hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε
          (x k) (g k) hgk_ne (pickT k) (hpick k) ξSeq hξSeq := by
      rw [alg2GenBool]
      dsimp only
      have hnot_g : ¬ ‖alg2GenGrad hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
          pickT hpick subgrad hsubgrad prune x₀ k‖ ≤ δ := hstop
      simp only [hnot_g, ↓reduceDIte]
      rfl
    cases hb_val : twoPointLineSearchBool hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε
        (x k) (g k) hgk_ne (pickT k) (hpick k) ξSeq hξSeq
    · obtain ⟨hs_mem, hs_cut⟩ := hspec.2 hb_val
      have hx_eq : x (k + 1) = x k := by
        change (alg2GenState hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
          pickT hpick subgrad hsubgrad prune x₀ (k + 1)).1 = x k
        rw [alg2GenState]
        dsimp only
        simp only [hnot_st, ↓reduceDIte]
        split_ifs with hb
        · exact absurd (hb.symm.trans hb_val) (by decide)
        · rfl
      have hG_eq : G (k + 1) = insert (twoPointLineSearchPoint hf hwus hβ₁₂ hζ0 htBar0 hp
          htBart₀ ht₀ε (x k) (g k) hgk_ne (pickT k) (hpick k) ξSeq hξSeq) (prune (G k)) := by
        change (alg2GenState hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
          pickT hpick subgrad hsubgrad prune x₀ (k + 1)).2 = _
        rw [alg2GenState]
        dsimp only
        simp only [hnot_st, ↓reduceDIte]
        split_ifs with hb
        · exact absurd (hb.symm.trans hb_val) (by decide)
        · rfl
      refine ⟨fun hs ↦ absurd hs hstop, fun h ↦ by simp [hb_eq, hb_val] at h, fun _ ↦ ?_, ?_⟩
      · exact ⟨hx_eq, _, hs_mem, hG_eq, hs_cut⟩
      · rw [hx_eq]
    · obtain ⟨τ, hτ_lo, _, _, hdec⟩ := hspec.1 hb_val
      have hx_eq : x (k + 1) = twoPointLineSearchPoint hf hwus hβ₁₂ hζ0 htBar0 hp
          htBart₀ ht₀ε (x k) (g k) hgk_ne (pickT k) (hpick k) ξSeq hξSeq := by
        change (alg2GenState hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
          pickT hpick subgrad hsubgrad prune x₀ (k + 1)).1 = _
        rw [alg2GenState]
        dsimp only
        simp only [hnot_st, ↓reduceDIte]
        split_ifs with hb
        · rfl
        · exact absurd hb_val hb
      have hG_eq : G (k + 1) = {subgrad (k + 1) (x (k + 1))} := by
        change (alg2GenState hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
          pickT hpick subgrad hsubgrad prune x₀ (k + 1)).2 = _
        rw [alg2GenState]
        dsimp only
        simp only [hnot_st, ↓reduceDIte]
        split_ifs with hb
        · dsimp only
          rw [hx_eq]
          rfl
        · exact absurd hb_val hb
      have hf_dec : f (x (k + 1)) - f (x k) ≤ -β₁ * tBar * δ := by
        rw [hx_eq]
        have h1 : β₁ * tBar * δ ≤ β₁ * τ * ‖g k‖ := by
          have h12 : β₁ * tBar ≤ β₁ * τ := mul_le_mul_of_nonneg_left hτ_lo hβ₁.le
          exact mul_le_mul h12 hδ_lt.le hδ.le (mul_nonneg hβ₁.le (htBar0.trans_le hτ_lo).le)
        linarith
      have hf_le : f (x (k + 1)) ≤ f (x k) := by
        have hpos : 0 ≤ β₁ * tBar * δ := mul_nonneg (mul_nonneg hβ₁.le htBar0.le) hδ.le
        linarith
      refine ⟨fun hs ↦ absurd hs hstop, fun _ ↦ ⟨hf_dec, hG_eq⟩,
        fun h ↦ by simp [hb_eq, hb_val] at h, hf_le⟩

/-- Along Algorithm 2, every working set `G_ε(x_k)` is contained in
`goldsteinOpenSubdiff f ε (x_k)`. -/
theorem alg2GenWorkingSet_subset
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ}
    (hε1 : ε ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (hprune : IsValidReset prune)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ k : ℕ, (alg2GenWorkingSet hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune x₀ k : Set (EuclideanSpace ℝ (Fin n))) ⊆
      goldsteinOpenSubdiff f ε
        (alg2GenPoint hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
          pickT hpick subgrad hsubgrad prune x₀ k) := by
  have hε0 : 0 < ε := htBar0.trans (htBart₀.trans ht₀ε)
  intro k
  induction k with
  | zero =>
    rw [alg2GenWorkingSet_zero, alg2GenPoint_zero]
    intro g hg
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hg
    subst hg
    exact clarkeGradSubdiff_subset_goldsteinOpenSubdiff (Metric.mem_ball_self hε0) (hsubgrad 0 x₀)
  | succ k ih =>
    have hstep := alg2Gen_step_spec hf hwus hε1 hβ₁ hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune x₀ k
    by_cases hstop : alg2GenStopped hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
        pickT hpick subgrad hsubgrad prune x₀ k
    · obtain ⟨hx_eq, hG_eq⟩ := hstep.1 hstop
      rw [hx_eq, hG_eq]
      exact ih
    · cases hb : alg2GenBool hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
          pickT hpick subgrad hsubgrad prune x₀ k
      · obtain ⟨hx_eq, ξ, hξ_mem, hG_eq, _⟩ := hstep.2.2.1 ⟨hstop, hb⟩
        have hGne := alg2GenWorkingSet_nonempty hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
          pickT hpick subgrad hsubgrad prune x₀ k
        have hprune_sub := (hprune _ hGne).2.1
        rw [hx_eq, hG_eq]
        intro g hg
        rcases Finset.mem_coe.1 hg with hg'
        rcases Finset.mem_insert.1 hg' with rfl | hg_prune
        · exact hξ_mem
        · exact convexHull_min ih (convex_goldsteinOpenSubdiff f ε _) (hprune_sub hg_prune)
      · obtain ⟨_, hG_eq⟩ := hstep.2.1 ⟨hstop, hb⟩
        rw [hG_eq]
        intro g hg
        rw [Finset.coe_singleton, Set.mem_singleton_iff] at hg
        subst hg
        exact clarkeGradSubdiff_subset_goldsteinOpenSubdiff (Metric.mem_ball_self hε0)
          (hsubgrad (k + 1) _)

/-- Monotone nonincrease of `f` along Algorithm 2 (`f x_k ≤ f x₀`). -/
theorem alg2GenPoint_f_le_init
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ}
    (hε1 : ε ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ k : ℕ, f (alg2GenPoint hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune x₀ k) ≤ f x₀ := by
  intro k
  induction k with
  | zero => rw [alg2GenPoint_zero]
  | succ k ih =>
    have hstep := alg2Gen_step_spec hf hwus hε1 hβ₁ hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune x₀ k
    exact hstep.2.2.2.trans ih

/-- **Lemma 4.1**: if `sublevelSet f (f x₀)` is bounded, then the active
descent-step index set `\mathcal{A}` (`\eqref{Index-set}`) is finite (in particular when
Algorithm 2 does not terminate). -/
theorem alg2Gen_finite_descent_steps
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ}
    (hε1 : ε ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) :
    (alg2DescentIdxSet hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune x₀).Finite := by
  classical
  set x := alg2GenPoint hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune x₀
  set A := alg2DescentIdxSet hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune x₀
  have hbound : ∀ k : ℕ,
      f (x k) + (((Finset.range k).filter (· ∈ A)).card : ℝ) * (β₁ * tBar * δ) ≤ f x₀ := by
    intro k
    induction k with
    | zero => simp [x]
    | succ k ih =>
      have hstep := alg2Gen_step_spec hf hwus hε1 hβ₁ hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
        pickT hpick subgrad hsubgrad prune x₀ k
      by_cases hkA : k ∈ A
      · have hfilt : (Finset.range (k + 1)).filter (· ∈ A) =
            insert k ((Finset.range k).filter (· ∈ A)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
          constructor
          · rintro ⟨hj, hjA⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | heq
            · exact Or.inr ⟨hlt, hjA⟩
            · exact Or.inl heq
          · rintro (rfl | ⟨hlt, hjA⟩)
            · exact ⟨Nat.lt_succ_self _, hkA⟩
            · exact ⟨lt_trans hlt (Nat.lt_succ_self _), hjA⟩
        have hnot : k ∉ (Finset.range k).filter (· ∈ A) := by simp
        have hcard : ((Finset.range (k + 1)).filter (· ∈ A)).card =
            ((Finset.range k).filter (· ∈ A)).card + 1 := by
          rw [hfilt, Finset.card_insert_of_notMem hnot]
        obtain ⟨hdec, _⟩ := hstep.2.1 hkA
        rw [hcard, Nat.cast_add, Nat.cast_one]
        linarith
      · have hfilt : (Finset.range (k + 1)).filter (· ∈ A) =
            (Finset.range k).filter (· ∈ A) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hj, hjA⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
            · exact ⟨hlt, hjA⟩
            · exact absurd hjA hkA
          · rintro ⟨hlt, hjA⟩
            exact ⟨lt_trans hlt (Nat.lt_succ_self _), hjA⟩
        rw [hfilt]
        linarith [hstep.2.2.2]
  by_contra hA_inf
  change A.Infinite at hA_inf
  obtain ⟨fStar, hfStar⟩ := bddBelow_of_isBounded_sublevelSet hf.continuous x₀ hbd
  have hstep_pos : 0 < β₁ * tBar * δ := mul_pos (mul_pos hβ₁ htBar0) hδ
  obtain ⟨N, hN⟩ := exists_nat_gt ((f x₀ - fStar) / (β₁ * tBar * δ))
  have hN_mul : f x₀ - fStar < (N : ℝ) * (β₁ * tBar * δ) :=
    (div_lt_iff₀ hstep_pos).1 hN
  let ψ : ℕ → ℕ := Nat.rec (Classical.choose hA_inf.nonempty)
    (fun _ prev ↦ Classical.choose (hA_inf.exists_gt prev))
  have hψ_mem : ∀ m : ℕ, ψ m ∈ A := by
    intro m
    cases m with
    | zero => exact Classical.choose_spec hA_inf.nonempty
    | succ m => exact (Classical.choose_spec (hA_inf.exists_gt (ψ m))).1
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦
    (Classical.choose_spec (hA_inf.exists_gt (ψ m))).2
  let k₀ : ℕ := ψ N + 1
  have hsub : (Finset.range N).image ψ ⊆ (Finset.range k₀).filter (· ∈ A) := by
    intro a ha
    rcases Finset.mem_image.1 ha with ⟨m, hm, rfl⟩
    have hmN : m < N := Finset.mem_range.1 hm
    exact Finset.mem_filter.2
      ⟨Finset.mem_range.2 (lt_of_lt_of_le (hψ_mono hmN) (Nat.le_succ (ψ N))), hψ_mem m⟩
  have hcard_ge : N ≤ ((Finset.range k₀).filter (· ∈ A)).card := by
    calc N = (Finset.range N).card := (Finset.card_range N).symm
      _ = ((Finset.range N).image ψ).card :=
          (Finset.card_image_of_injective _ hψ_mono.injective).symm
      _ ≤ ((Finset.range k₀).filter (· ∈ A)).card := Finset.card_le_card hsub
  have hk := hbound k₀
  have hfk_ge : fStar ≤ f (x k₀) := hfStar (x k₀)
  have hcard_mul : (N : ℝ) * (β₁ * tBar * δ) ≤
      (((Finset.range k₀).filter (· ∈ A)).card : ℝ) * (β₁ * tBar * δ) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard_ge) hstep_pos.le
  linarith

/-- **Theorem 4.2 (, Remark 4.1 )**: under weak upper semismoothness and
boundedness of `sublevelSet f (f x₀)`, Algorithm 2 with any valid working-set reset rule `prune`
terminates in finitely many iterations. -/
theorem alg2Gen_terminates
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ}
    (hε1 : ε ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (hprune : IsValidReset prune)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) :
    ∃ k : ℕ, alg2GenStopped hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune x₀ k := by
  by_contra hnoStop
  push Not at hnoStop
  set x := alg2GenPoint hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune x₀
  set G := alg2GenWorkingSet hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune x₀
  set g := alg2GenGrad hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune x₀
  set A := alg2DescentIdxSet hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune x₀
  have hA_fin := alg2Gen_finite_descent_steps hf hwus hε1 hβ₁ hβ₁₂ hζ0 htBar0 hp htBart₀
    ht₀ε hδ pickT hpick subgrad hsubgrad prune x₀ hbd
  have hK₀_ex : ∃ K₀ : ℕ, ∀ k, K₀ ≤ k → k ∉ A := by
    by_cases hAne : A.Nonempty
    · let F : Finset ℕ := hA_fin.toFinset
      have hFne : F.Nonempty := by
        obtain ⟨k, hk⟩ := hAne
        exact ⟨k, hA_fin.mem_toFinset.2 hk⟩
      refine ⟨F.max' hFne + 1, fun k hk hm ↦ ?_⟩
      have hle : k ≤ F.max' hFne := Finset.le_max' F k (hA_fin.mem_toFinset.2 hm)
      omega
    · refine ⟨0, fun k _ hm ↦ hAne ⟨k, hm⟩⟩
  obtain ⟨K₀, hK₀⟩ := hK₀_ex
  set xBar := x K₀
  have hx_const : ∀ m : ℕ, x (K₀ + m) = xBar := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hk_not : K₀ + m ∉ A := hK₀ (K₀ + m) (Nat.le_add_right K₀ m)
      have hb_false : alg2GenBool hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
          pickT hpick subgrad hsubgrad prune x₀ (K₀ + m) = false := by
        by_contra hb_true
        have htrue : alg2GenBool hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
            pickT hpick subgrad hsubgrad prune x₀ (K₀ + m) = true := by
          cases hbv : alg2GenBool hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
              pickT hpick subgrad hsubgrad prune x₀ (K₀ + m) <;> simp_all
        exact hk_not ⟨hnoStop (K₀ + m), htrue⟩
      have hstep := alg2Gen_step_spec hf hwus hε1 hβ₁ hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
        pickT hpick subgrad hsubgrad prune x₀ (K₀ + m)
      exact (hstep.2.2.1 ⟨hnoStop (K₀ + m), hb_false⟩).1.trans ih
  let S : Set (EuclideanSpace ℝ (Fin n)) := goldsteinOpenSubdiff f ε xBar
  have hS_comp : IsCompact S := isCompact_goldsteinOpenSubdiff hf ε xBar
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hS_comp.isBounded
  have hG_sub : ∀ k : ℕ, (G k : Set (EuclideanSpace ℝ (Fin n))) ⊆ goldsteinOpenSubdiff f ε (x k) :=
    alg2GenWorkingSet_subset hf hwus hε1 hβ₁ hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune hprune x₀
  have hG_ne : ∀ k : ℕ, (G k).Nonempty :=
    alg2GenWorkingSet_nonempty hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune x₀
  have hgK₀_mem : g K₀ ∈ S :=
    minNormConvHull_mem_of_subset (hG_ne K₀) (convex_goldsteinOpenSubdiff f ε xBar) (hG_sub K₀)
  have hD_nonneg : 0 ≤ D := by simpa using hD hgK₀_mem hgK₀_mem
  let C₁ : ℝ := ‖g K₀‖ + D
  have hC₁_bound : ∀ u ∈ S, ‖u‖ ≤ C₁ := by
    intro u hu
    have hdu : dist u (g K₀) ≤ D := hD hu hgK₀_mem
    have htri := norm_le_norm_add_norm_sub' u (g K₀)
    rw [← dist_eq_norm] at htri
    linarith
  let C₂ : ℝ := max C₁ δ
  have hδ_le_C₂ : δ ≤ C₂ := le_max_right C₁ δ
  have hC₁_le_C₂ : C₁ ≤ C₂ := le_max_left C₁ δ
  have hC₂_pos : 0 < C₂ := hδ.trans_le hδ_le_C₂
  have h1β₂_pos : 0 < 1 - β₂ := sub_pos.2 hβ₂1
  have h1β₂_lt : 1 - β₂ < 1 := by linarith
  let σ : ℝ := 1 - (1 - β₂) ^ 2 * δ ^ 2 / (4 * C₂ ^ 2)
  have h4C₂_pos : 0 < 4 * C₂ ^ 2 := by positivity
  have hσ_nonneg : 0 ≤ σ := by
    have hnum_le : (1 - β₂) ^ 2 * δ ^ 2 ≤ 4 * C₂ ^ 2 := by
      have h1 : (1 - β₂) ^ 2 ≤ 1 := by nlinarith
      have h2 : δ ^ 2 ≤ C₂ ^ 2 := by nlinarith
      nlinarith
    have hdiv_le : (1 - β₂) ^ 2 * δ ^ 2 / (4 * C₂ ^ 2) ≤ 1 := (div_le_one h4C₂_pos).2 hnum_le
    dsimp only [σ]
    linarith
  have hσ_lt_one : σ < 1 := by
    have hdiv_pos : 0 < (1 - β₂) ^ 2 * δ ^ 2 / (4 * C₂ ^ 2) := by positivity
    dsimp only [σ]
    linarith
  have hgeom : ∀ m : ℕ, ‖g (K₀ + m)‖ ^ 2 ≤ σ ^ m * ‖g K₀‖ ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      let k := K₀ + m
      have hk_not : k ∉ A := hK₀ k (Nat.le_add_right K₀ m)
      have hb_false : alg2GenBool hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
          pickT hpick subgrad hsubgrad prune x₀ k = false := by
        by_contra hb_true
        have htrue : alg2GenBool hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
            pickT hpick subgrad hsubgrad prune x₀ k = true := by
          cases hbv : alg2GenBool hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
              pickT hpick subgrad hsubgrad prune x₀ k <;> simp_all
        exact hk_not ⟨hnoStop k, htrue⟩
      have hstep := alg2Gen_step_spec hf hwus hε1 hβ₁ hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
        pickT hpick subgrad hsubgrad prune x₀ k
      obtain ⟨_, ξ, hξ_mem_xk, hG_eq, hcut⟩ := hstep.2.2.1 ⟨hnoStop k, hb_false⟩
      have hxk_eq : x k = xBar := hx_const m
      have hξ_mem : ξ ∈ S := by
        change ξ ∈ goldsteinOpenSubdiff f ε (x k) at hξ_mem_xk
        rwa [hxk_eq] at hξ_mem_xk
      have hgk_mem : g k ∈ S := by
        have hsub_k : (G k : Set (EuclideanSpace ℝ (Fin n))) ⊆ S := by
          have hsub_raw := hG_sub k
          rwa [hxk_eq] at hsub_raw
        exact minNormConvHull_mem_of_subset (hG_ne k) (convex_goldsteinOpenSubdiff f ε xBar) hsub_k
      have hξ_norm : ‖ξ‖ ≤ C₂ := (hC₁_bound ξ hξ_mem).trans hC₁_le_C₂
      have hgk_norm : ‖g k‖ ≤ C₂ := (hC₁_bound (g k) hgk_mem).trans hC₁_le_C₂
      have hdiff_norm : ‖ξ - g k‖ ≤ 2 * C₂ := by
        calc ‖ξ - g k‖ ≤ ‖ξ‖ + ‖g k‖ := norm_sub_le _ _
          _ ≤ C₂ + C₂ := add_le_add hξ_norm hgk_norm
          _ = 2 * C₂ := by ring
      have hdiff_sq : ‖ξ - g k‖ ^ 2 ≤ 4 * C₂ ^ 2 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hdiff_norm 2
        linarith
      have hδ_lt_k : δ < ‖g k‖ := lt_of_not_ge (hnoStop k)
      have hgk_pos : 0 < ‖g k‖ := hδ.trans hδ_lt_k
      have hinner_gk : ⟪ξ, g k⟫_ℝ ≤ β₂ * ‖g k‖ ^ 2 := by
        rw [inner_descentDir_eq] at hcut
        have hmul := mul_le_mul_of_nonneg_left hcut hgk_pos.le
        have hrhs : ‖g k‖ * (-‖g k‖⁻¹ * ⟪ξ, g k⟫_ℝ) = -⟪ξ, g k⟫_ℝ := by
          have hn : ‖g k‖ ≠ 0 := hgk_pos.ne'
          field_simp
        have hlhs : ‖g k‖ * -(β₂ * ‖g k‖) = -β₂ * ‖g k‖ ^ 2 := by ring
        rw [hlhs, hrhs] at hmul
        linarith
      let t : ℝ := (1 - β₂) * ‖g k‖ ^ 2 / (4 * C₂ ^ 2)
      have ht_nonneg : 0 ≤ t := by positivity
      have ht_le_one : t ≤ 1 := by
        refine (div_le_one h4C₂_pos).2 ?_
        have hgk_sq : ‖g k‖ ^ 2 ≤ C₂ ^ 2 := by nlinarith [norm_nonneg (g k)]
        nlinarith
      change G (k + 1) = insert ξ (prune (G k)) at hG_eq
      have hcombo_mem : (1 - t) • g k + t • ξ ∈
          convexHull ℝ (G (k + 1) : Set (EuclideanSpace ℝ (Fin n))) := by
        have hξ_in : ξ ∈ convexHull ℝ (G (k + 1) : Set (EuclideanSpace ℝ (Fin n))) := by
          apply subset_convexHull ℝ
          rw [hG_eq]
          exact Finset.mem_coe.2 (Finset.mem_insert_self _ _)
        have hgk_in : g k ∈ convexHull ℝ (G (k + 1) : Set (EuclideanSpace ℝ (Fin n))) := by
          rw [hG_eq]
          exact convexHull_mono (by simp) (hprune (G k) (hG_ne k)).2.2
        exact (convex_convexHull ℝ _).add_smul_sub_mem hgk_in hξ_in ⟨ht_nonneg, ht_le_one⟩
          |> fun h_aff ↦ by
            have heq : (1 - t) • g k + t • ξ = g k + t • (ξ - g k) := by module
            simpa [heq, AffineMap.lineMap_apply_module] using h_aff
      have hnorm_next : ‖g (k + 1)‖ ≤ ‖(1 - t) • g k + t • ξ‖ :=
        norm_minNormConvHull_le (hG_ne (k + 1)) hcombo_mem
      have hsq_next : ‖g (k + 1)‖ ^ 2 ≤ ‖(1 - t) • g k + t • ξ‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_next 2
      have hsplit : (1 - t) • g k + t • ξ = g k + t • (ξ - g k) := by module
      have hexp : ‖(1 - t) • g k + t • ξ‖ ^ 2 =
          ‖g k‖ ^ 2 + 2 * t * (⟪ξ, g k⟫_ℝ - ‖g k‖ ^ 2) + t ^ 2 * ‖ξ - g k‖ ^ 2 := by
        rw [hsplit, norm_add_sq_real, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg ht_nonneg, mul_pow]
        have him : ⟪g k, ξ - g k⟫_ℝ = ⟪ξ, g k⟫_ℝ - ‖g k‖ ^ 2 := by
          rw [inner_sub_right, real_inner_comm, real_inner_self_eq_norm_sq]
        rw [him]
        ring
      have hinner_diff : ⟪ξ, g k⟫_ℝ - ‖g k‖ ^ 2 ≤ -(1 - β₂) * ‖g k‖ ^ 2 := by linarith
      have hquad : ‖g (k + 1)‖ ^ 2 ≤
          ‖g k‖ ^ 2 + 2 * t * (-(1 - β₂) * ‖g k‖ ^ 2) + t ^ 2 * (4 * C₂ ^ 2) := by
        have h1 : 2 * t * (⟪ξ, g k⟫_ℝ - ‖g k‖ ^ 2) ≤ 2 * t * (-(1 - β₂) * ‖g k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hinner_diff (by linarith)
        have h2 : t ^ 2 * ‖ξ - g k‖ ^ 2 ≤ t ^ 2 * (4 * C₂ ^ 2) :=
          mul_le_mul_of_nonneg_left hdiff_sq (sq_nonneg t)
        linarith
      have hsimp_rhs :
          ‖g k‖ ^ 2 + 2 * t * (-(1 - β₂) * ‖g k‖ ^ 2) + t ^ 2 * (4 * C₂ ^ 2) =
            (1 - (1 - β₂) ^ 2 * ‖g k‖ ^ 2 / (4 * C₂ ^ 2)) * ‖g k‖ ^ 2 := by
        have hc0 : (4 * C₂ ^ 2 : ℝ) ≠ 0 := h4C₂_pos.ne'
        dsimp only [t]
        field_simp
        ring
      have hσ_mono : 1 - (1 - β₂) ^ 2 * ‖g k‖ ^ 2 / (4 * C₂ ^ 2) ≤ σ := by
        have hδsq : δ ^ 2 ≤ ‖g k‖ ^ 2 := by nlinarith
        have hcomp : (1 - β₂) ^ 2 * δ ^ 2 / (4 * C₂ ^ 2) ≤
            (1 - β₂) ^ 2 * ‖g k‖ ^ 2 / (4 * C₂ ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδsq (sq_nonneg _)) h4C₂_pos.le
        dsimp only [σ]
        linarith
      have hstep_sq : ‖g (k + 1)‖ ^ 2 ≤ σ * ‖g k‖ ^ 2 := by
        have h1 : ‖g (k + 1)‖ ^ 2 ≤
            (1 - (1 - β₂) ^ 2 * ‖g k‖ ^ 2 / (4 * C₂ ^ 2)) * ‖g k‖ ^ 2 :=
          hquad.trans_eq hsimp_rhs
        have h2 : (1 - (1 - β₂) ^ 2 * ‖g k‖ ^ 2 / (4 * C₂ ^ 2)) * ‖g k‖ ^ 2 ≤ σ * ‖g k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hσ_mono (sq_nonneg _)
        exact h1.trans h2
      calc ‖g (K₀ + (m + 1))‖ ^ 2
          = ‖g (k + 1)‖ ^ 2 := by simp [k, add_assoc]
        _ ≤ σ * ‖g k‖ ^ 2 := hstep_sq
        _ ≤ σ * (σ ^ m * ‖g K₀‖ ^ 2) := mul_le_mul_of_nonneg_left ih hσ_nonneg
        _ = σ ^ (m + 1) * ‖g K₀‖ ^ 2 := by rw [pow_succ']; ring
  have htend : Tendsto (fun m : ℕ ↦ σ ^ m * ‖g K₀‖ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hσ_nonneg hσ_lt_one).mul_const (‖g K₀‖ ^ 2)
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds (sq_pos_of_pos hδ))).exists
  have hδ_lt_m : δ < ‖g (K₀ + m)‖ := lt_of_not_ge (hnoStop (K₀ + m))
  have hsq_lt : δ ^ 2 < ‖g (K₀ + m)‖ ^ 2 := by nlinarith
  linarith [hgeom m]

/-- First stopping index of Algorithm 2 (`DG-SP`). -/
noncomputable def alg2GenOutputIdx
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ}
    (hε1 : ε ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (hprune : IsValidReset prune)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) : ℕ := by
  classical
  exact Nat.find (alg2Gen_terminates hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀
    ht₀ε hδ pickT hpick subgrad hsubgrad prune hprune x₀ hbd)

/-- Output point `DG-SP(x₀, ε, δ)` returned upon finite termination of Algorithm 2. -/
noncomputable def alg2GenOutputPoint
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ}
    (hε1 : ε ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (hprune : IsValidReset prune)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) :
    EuclideanSpace ℝ (Fin n) :=
  alg2GenPoint hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune x₀
    (alg2GenOutputIdx hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune hprune x₀ hbd)

/-- Final working set `G_ε(x_out)` returned upon finite termination of Algorithm 2. -/
noncomputable def alg2GenOutputSet
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ}
    (hε1 : ε ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (hprune : IsValidReset prune)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) :
    Finset (EuclideanSpace ℝ (Fin n)) :=
  alg2GenWorkingSet hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune x₀
    (alg2GenOutputIdx hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune hprune x₀ hbd)

/-- Postcondition for Algorithm 2 (`DG-SP`): the output point is `(δ, G_ε(x_out))`-stationary
and achieves objective value `f x_out ≤ f x₀`. -/
theorem alg2GenOutput_spec
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ}
    (hε1 : ε ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (prune : Finset (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n)))
    (hprune : IsValidReset prune)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) :
    let xOut := alg2GenOutputPoint hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune hprune x₀ hbd
    let GOut := alg2GenOutputSet hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune hprune x₀ hbd
    IsDeltaGStationary f ε δ GOut xOut ∧ f xOut ≤ f x₀ := by
  classical
  set k := alg2GenOutputIdx hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune hprune x₀ hbd
  have hstop : alg2GenStopped hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad prune x₀ k :=
    Nat.find_spec (alg2Gen_terminates hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀
      ht₀ε hδ pickT hpick subgrad hsubgrad prune hprune x₀ hbd)
  have hne := alg2GenWorkingSet_nonempty hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune x₀ k
  have hsub := alg2GenWorkingSet_subset hf hwus hε1 hβ₁ hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune hprune x₀ k
  have hle := alg2GenPoint_f_le_init hf hwus hε1 hβ₁ hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad prune x₀ k
  exact ⟨isDeltaGStationary_iff_norm_minNormConvHull_le.2 ⟨hne, hsub, hstop⟩, hle⟩

/-- Standard Algorithm 2 (, no working-set reset) finite termination.
-/
theorem alg2_terminates
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ}
    (hε1 : ε ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) :
    ∃ k : ℕ, alg2GenStopped hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad id x₀ k :=
  alg2Gen_terminates hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad id isValidReset_id x₀ hbd

/-- Output point of standard Algorithm 2 (`DG-SP`, without working-set reset). -/
noncomputable def alg2OutputPoint
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ}
    (hε1 : ε ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) :
    EuclideanSpace ℝ (Fin n) :=
  alg2GenOutputPoint hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad id isValidReset_id x₀ hbd

/-- Final working set of standard Algorithm 2 (`DG-SP`, without working-set reset). -/
noncomputable def alg2OutputSet
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ}
    (hε1 : ε ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) :
    Finset (EuclideanSpace ℝ (Fin n)) :=
  alg2GenOutputSet hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad id isValidReset_id x₀ hbd

/-- Postcondition for standard Algorithm 2 (`DG-SP`, without working-set reset). -/
theorem alg2Output_spec
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ}
    (hε1 : ε ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) :
    let xOut := alg2OutputPoint hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad x₀ hbd
    let GOut := alg2OutputSet hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad x₀ hbd
    IsDeltaGStationary f ε δ GOut xOut ∧ f xOut ≤ f x₀ :=
  alg2GenOutput_spec hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad id isValidReset_id x₀ hbd

/-- Finite termination of Algorithm 2 equipped with the Appendix A reset rule. -/
theorem alg2Reset_terminates
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hwus : IsWeaklyUpperSemismooth f)
    {ε β₁ β₂ ζ tBar t₀ δ : ℝ} {p : ℕ} (M : ℕ) (θ : ℝ)
    (hε1 : ε ≤ 1) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂1 : β₂ < 1) (hζ0 : 0 < ζ)
    (htBar0 : 0 < tBar) (hp : 0 < p) (htBart₀ : tBar < t₀) (ht₀ε : t₀ < ε)
    (hδ : 0 < δ)
    (pickT : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hpick : ∀ k i a b, a < b →
      pickT k i a b ∈ Set.Icc (a + ζ * (b - a)) (b - ζ * (b - a)))
    (subgrad : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsubgrad : ∀ k z, subgrad k z ∈ VariationalAnalysis.clarkeGradSubdiff f z)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbd : Bornology.IsBounded (sublevelSet f (f x₀))) :
    ∃ k : ℕ, alg2GenStopped hf hwus hβ₁₂ hζ0 htBar0 hp htBart₀ ht₀ε hδ
      pickT hpick subgrad hsubgrad (appendixAReset M θ) x₀ k :=
  alg2Gen_terminates hf hwus hε1 hβ₁ hβ₁₂ hβ₂1 hζ0 htBar0 hp htBart₀ ht₀ε hδ
    pickT hpick subgrad hsubgrad (appendixAReset M θ) (isValidReset_appendixAReset M θ) x₀ hbd

end ApproxStationaryAlg

end

end Papers.arxiv_2304_04028
