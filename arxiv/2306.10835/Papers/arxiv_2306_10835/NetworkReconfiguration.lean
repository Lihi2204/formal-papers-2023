module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Lesage-Landry, Julien Pallage,
   "Online Dynamic Submodular Optimization", arXiv:2306.10835 (v3),
   https://arxiv.org/abs/2306.10835.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Papers.arxiv_2306_10835.Greedy

import Mathlib.Data.Finset.SymmDiff

/-!
# Real-Time Distribution Network Reconfiguration

This module formalizes the single-feeder model and `OSGA` regret guarantee in Section 5.2 of
*Online Dynamic Submodular Optimization* (`arXiv:2306.10835v3` by Antoine Lesage-Landry and
Julien Pallage):

* **Active distribution lines and AC power-loss objective (Section 5.2, Eq. (18))**:
  active line sets `activeLines Lbar S = Lbar ∪ S`, AC active power-loss objective
  `networkReconfObj`, submodularity (`isSubmodular_networkReconfObj`), and nonnegativity
  (`networkReconfObj_nonneg`).
* **Weakly-meshed approximation (Section 5.2, Eq. (19))**: the active-line objective
  `weaklyMeshedObj` (matching Eq. (19) up to the `S`-independent static-line constant
  `∑ e ∈ Lbar, I e`, which vanishes when `Lbar = ∅`) and nonnegative shifted objective
  `weaklyMeshedNonnegObj`, submodularity (`isSubmodular_weaklyMeshedObj`), symmetric-difference
  Lipschitz regularity (`isSymmDiffLipschitz_weaklyMeshedObj`,
  `isSymmDiffLipschitz_weaklyMeshedNonnegObj`), Kruskal MST round-minimality
  (`kruskal_isRoundMinimizer_weaklyMeshed`), the `OSGA` dynamic regret bound
  `networkReconf_osga_dynamicRegret_le` via Theorem 3.4 (`osga_dynamicAlphaRegret_le`), and the
  historical `v1` constancy lemma `weaklyMeshedLiteralObj_eq_const`.

## Main declarations

* `activeLines`, `activeLines_def`, `activeLines_empty_left`, `mem_activeLines`.
* `networkReconfObj`, `networkReconfObj_def`, `isSubmodular_networkReconfObj`,
  `networkReconfObj_nonneg`.
* `weaklyMeshedLiteralObj`, `weaklyMeshedLiteralObj_def`, `weaklyMeshedLiteralObj_eq_const`.
* `weaklyMeshedObj`, `weaklyMeshedObj_def`, `isSubmodular_weaklyMeshedObj`,
  `isSymmDiffLipschitz_weaklyMeshedObj`, `weaklyMeshedNonnegObj`, `weaklyMeshedNonnegObj_def`,
  `weaklyMeshedNonnegObj_nonneg`, `weaklyMeshedNonnegObj_eq_of_isSpanningTree`,
  `isSymmDiffLipschitz_weaklyMeshedNonnegObj`.
* `kruskal_isRoundMinimizer_weaklyMeshed`,
  `networkReconf_osga_dynamicRegret_le_of_isRoundMinimizer`,
  `networkReconf_osga_dynamicRegret_le`.

## Source correspondence

* Section 5.2 (`Real-Time Network Reconfiguration`, Eqs. (18)–(19)):
  `activeLines`, `networkReconfObj`, `weaklyMeshedObj`, `weaklyMeshedNonnegObj`,
  `kruskal_isRoundMinimizer_weaklyMeshed`, `networkReconf_osga_dynamicRegret_le` (with
  `weaklyMeshedLiteralObj` and `weaklyMeshedLiteralObj_eq_const` retained as historical `v1`
  notes).

## Formalization notes

* In `arXiv:2306.10835v3` (Eq. (19)), the weakly-meshed objective is
  `f_t^WM(S_t) = ∑_{ij ∈ Lbar} I_{ij,t} + ∑_{ij ∈ L(S_t)} (-I_{ij,t})`, which differs from
  `weaklyMeshedObj` only by the `S_t`-independent static-line constant `∑_{ij ∈ Lbar} I_{ij,t}`
  (and coincides with `weaklyMeshedObj` in the all-switched `Lbar = ∅` setting of Section 5.2.3).
* `weaklyMeshedLiteralObj` and `weaklyMeshedLiteralObj_eq_const` record the earlier
  `arXiv:2306.10835v1` expression summing over `L(S_t) ∪ V` (already corrected in `v3` Eq. (19);
  see also `Papers.arxiv_2306_10835.Errata`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2306_10835

/-! ### Active powerlines, AC loss objective, and weakly-meshed objectives -/

section WeaklyMeshedObjectives

/-- Active distribution lines `Lbar ∪ S` formed by static lines `Lbar` and closed switches `S`. -/
def activeLines {V : Type*} [DecidableEq V] (Lbar S : Finset (Sym2 V)) : Finset (Sym2 V) :=
  Lbar ∪ S

/-- Definitional formula for `activeLines`. -/
theorem activeLines_def {V : Type*} [DecidableEq V] (Lbar S : Finset (Sym2 V)) :
    activeLines Lbar S = Lbar ∪ S :=
  rfl

/-- When there are no static lines (`Lbar = ∅`), `activeLines ∅ S = S`. -/
@[simp]
theorem activeLines_empty_left {V : Type*} [DecidableEq V] (S : Finset (Sym2 V)) :
    activeLines ∅ S = S := by
  simp [activeLines_def]

/-- Membership characterization of `activeLines`. -/
@[simp]
theorem mem_activeLines {V : Type*} [DecidableEq V] (Lbar S : Finset (Sym2 V)) (e : Sym2 V) :
    e ∈ activeLines Lbar S ↔ e ∈ Lbar ∨ e ∈ S := by
  simp [activeLines_def]

private lemma sum_inter_add_sum_sdiff_nr {α : Type*} [DecidableEq α]
    (A B : Finset α) (w : α → ℝ) :
    (∑ e ∈ A ∩ B, w e) + ∑ e ∈ A \ B, w e = ∑ e ∈ A, w e := by
  have hdisj : Disjoint (A ∩ B) (A \ B) :=
    Finset.disjoint_left.mpr fun e h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hun : A ∩ B ∪ A \ B = A := by
    ext e
    simp
  rw [← Finset.sum_union hdisj, hun]

private lemma isSubmodular_sum_activeLines {V : Type*} [DecidableEq V]
    (w : Sym2 V → ℝ) (Lbar : Finset (Sym2 V)) :
    TauCeti.IsSubmodular (fun S : Finset (Sym2 V) ↦ ∑ e ∈ activeLines Lbar S, w e) := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  simp only [activeLines_def]
  have hunion : Lbar ∪ (A ∪ B) = (Lbar ∪ A) ∪ (Lbar ∪ B) := by
    ext e
    simp only [Finset.mem_union]
    tauto
  have hinter : Lbar ∪ (A ∩ B) = (Lbar ∪ A) ∩ (Lbar ∪ B) :=
    Finset.union_inter_distrib_left Lbar A B
  rw [hunion, hinter]
  exact le_of_eq (Finset.sum_union_inter (s₁ := Lbar ∪ A) (s₂ := Lbar ∪ B) (f := w))

private lemma isSymmDiffLipschitz_sum_activeLines {V : Type*} [DecidableEq V]
    (w : Sym2 V → ℝ) (Lbar : Finset (Sym2 V)) (M : ℝ) (hw : ∀ e : Sym2 V, |w e| ≤ M) :
    IsSymmDiffLipschitz (fun S ↦ ∑ e ∈ activeLines Lbar S, w e) M := by
  rw [isSymmDiffLipschitz_def]
  intro S₁ S₂
  let X₁ : Finset (Sym2 V) := activeLines Lbar S₁
  let X₂ : Finset (Sym2 V) := activeLines Lbar S₂
  have hsub1 : X₁ \ X₂ ⊆ S₁ \ S₂ := by
    intro e he
    simp only [X₁, X₂, Finset.mem_sdiff, mem_activeLines, not_or] at he ⊢
    exact ⟨he.1.resolve_left he.2.1, he.2.2⟩
  have hsub2 : X₂ \ X₁ ⊆ S₂ \ S₁ := by
    intro e he
    simp only [X₁, X₂, Finset.mem_sdiff, mem_activeLines, not_or] at he ⊢
    exact ⟨he.1.resolve_left he.2.1, he.2.2⟩
  have hsymm_sub : symmDiff X₁ X₂ ⊆ symmDiff S₁ S₂ := by
    rw [Finset.symmDiff_def, Finset.symmDiff_def]
    exact Finset.union_subset (hsub1.trans Finset.subset_union_left)
      (hsub2.trans Finset.subset_union_right)
  have h1 : (∑ e ∈ X₁ ∩ X₂, w e) + ∑ e ∈ X₁ \ X₂, w e = ∑ e ∈ X₁, w e :=
    sum_inter_add_sum_sdiff_nr X₁ X₂ w
  have h2 : (∑ e ∈ X₁ ∩ X₂, w e) + ∑ e ∈ X₂ \ X₁, w e = ∑ e ∈ X₂, w e := by
    rw [Finset.inter_comm]
    exact sum_inter_add_sum_sdiff_nr X₂ X₁ w
  have hdiff : (∑ e ∈ X₁, w e) - ∑ e ∈ X₂, w e = (∑ e ∈ X₁ \ X₂, w e) - ∑ e ∈ X₂ \ X₁, w e := by
    rw [← h1, ← h2]
    ring
  have hdisjX : Disjoint (X₁ \ X₂) (X₂ \ X₁) :=
    Finset.disjoint_left.mpr fun e hA hB ↦
      (Finset.mem_sdiff.mp hB).2 (Finset.mem_sdiff.mp hA).1
  calc
    |(∑ e ∈ activeLines Lbar S₁, w e) - ∑ e ∈ activeLines Lbar S₂, w e|
        = |(∑ e ∈ X₁ \ X₂, w e) - ∑ e ∈ X₂ \ X₁, w e| := by rw [hdiff]
    _ ≤ |∑ e ∈ X₁ \ X₂, w e| + |∑ e ∈ X₂ \ X₁, w e| := abs_sub _ _
    _ ≤ (∑ e ∈ X₁ \ X₂, |w e|) + (∑ e ∈ X₂ \ X₁, |w e|) :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ e ∈ symmDiff X₁ X₂, |w e| := by
        rw [Finset.symmDiff_def, Finset.sum_union hdisjX]
    _ ≤ ∑ e ∈ symmDiff S₁ S₂, |w e| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsymm_sub fun e _ _ ↦ abs_nonneg (w e)
    _ ≤ ∑ _e ∈ symmDiff S₁ S₂, M := Finset.sum_le_sum fun e _ ↦ hw e
    _ = M * (symmDiffCard S₁ S₂ : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, symmDiffCard_def, mul_comm]

/-- Active power-loss objective `∑_{ij ∈ activeLines Lbar S} ‖v i - v j‖ ^ 2 * yStar s(i, j)`
for nodal voltages `v` and line conductances `yStar`. -/
noncomputable def networkReconfObj {V : Type*} [DecidableEq V] (v : V → ℂ)
    (yStar : Sym2 V → ℝ) (Lbar S : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ activeLines Lbar S,
    Sym2.lift
      ⟨fun i j ↦ ‖v i - v j‖ ^ 2 * yStar s(i, j),
        fun i j ↦ by
          dsimp only
          rw [norm_sub_rev, Sym2.eq_swap]⟩
      e

/-- Definitional formula for `networkReconfObj`. -/
theorem networkReconfObj_def {V : Type*} [DecidableEq V] (v : V → ℂ)
    (yStar : Sym2 V → ℝ) (Lbar S : Finset (Sym2 V)) :
    networkReconfObj v yStar Lbar S =
      ∑ e ∈ activeLines Lbar S,
        Sym2.lift
          ⟨fun i j ↦ ‖v i - v j‖ ^ 2 * yStar s(i, j),
            fun i j ↦ by
              dsimp only
              rw [norm_sub_rev, Sym2.eq_swap]⟩
          e :=
  rfl

/-- The AC active power-loss objective `networkReconfObj v yStar Lbar` is modular (hence
submodular) in `S`. -/
theorem isSubmodular_networkReconfObj {V : Type*} [DecidableEq V] (v : V → ℂ)
    (yStar : Sym2 V → ℝ) (Lbar : Finset (Sym2 V)) :
    TauCeti.IsSubmodular (networkReconfObj v yStar Lbar) :=
  isSubmodular_sum_activeLines _ Lbar

/-- For nonnegative line conductances `0 ≤ yStar e`, `0 ≤ networkReconfObj v yStar Lbar S`. -/
theorem networkReconfObj_nonneg {V : Type*} [DecidableEq V] (v : V → ℂ)
    {yStar : Sym2 V → ℝ} (hy : ∀ e : Sym2 V, 0 ≤ yStar e) (Lbar S : Finset (Sym2 V)) :
    0 ≤ networkReconfObj v yStar Lbar S := by
  refine Finset.sum_nonneg fun e _ ↦ ?_
  induction e using Sym2.inductionOn with | _ i j =>
    exact mul_nonneg (sq_nonneg _) (hy s(i, j))

/-- Historical `arXiv:2306.10835v1` weakly-meshed expression
`∑_{e ∈ activeLines Lbar S ∪ Finset.univ} (-I e)` (corrected in `arXiv:2306.10835v3`, Eq. (19)).
-/
def weaklyMeshedLiteralObj {V : Type*} [Fintype V] [DecidableEq V]
    (I : Sym2 V → ℝ) (Lbar S : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ activeLines Lbar S ∪ Finset.univ, (-I e)

/-- Definitional formula for `weaklyMeshedLiteralObj`. -/
theorem weaklyMeshedLiteralObj_def {V : Type*} [Fintype V] [DecidableEq V]
    (I : Sym2 V → ℝ) (Lbar S : Finset (Sym2 V)) :
    weaklyMeshedLiteralObj I Lbar S = ∑ e ∈ activeLines Lbar S ∪ Finset.univ, (-I e) :=
  rfl

/-- Because `activeLines Lbar S ∪ Finset.univ = Finset.univ`, `weaklyMeshedLiteralObj I Lbar` is
constant across all switch subsets `S₁, S₂`. -/
theorem weaklyMeshedLiteralObj_eq_const {V : Type*} [Fintype V] [DecidableEq V]
    (I : Sym2 V → ℝ) (Lbar S₁ S₂ : Finset (Sym2 V)) :
    weaklyMeshedLiteralObj I Lbar S₁ = weaklyMeshedLiteralObj I Lbar S₂ := by
  simp [weaklyMeshedLiteralObj_def]

/-- Active-line weakly-meshed network reconfiguration objective
`∑_{e ∈ activeLines Lbar S} (-I e)` (matching `arXiv:2306.10835v3`, Eq. (19), up to the
`S`-independent static-line constant `∑ e ∈ Lbar, I e`, and equal to Eq. (19) when `Lbar = ∅`). -/
def weaklyMeshedObj {V : Type*} [DecidableEq V]
    (I : Sym2 V → ℝ) (Lbar S : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ activeLines Lbar S, (-I e)

/-- Definitional formula for `weaklyMeshedObj`. -/
theorem weaklyMeshedObj_def {V : Type*} [DecidableEq V]
    (I : Sym2 V → ℝ) (Lbar S : Finset (Sym2 V)) :
    weaklyMeshedObj I Lbar S = ∑ e ∈ activeLines Lbar S, (-I e) :=
  rfl

/-- The repaired weakly-meshed objective `weaklyMeshedObj I Lbar` is submodular for any current
assignment `I` and static line set `Lbar`. -/
theorem isSubmodular_weaklyMeshedObj {V : Type*} [DecidableEq V]
    (I : Sym2 V → ℝ) (Lbar : Finset (Sym2 V)) :
    TauCeti.IsSubmodular (weaklyMeshedObj I Lbar) :=
  isSubmodular_sum_activeLines (fun e ↦ -I e) Lbar

/-- If `|I e| ≤ Imax` for all `e`, then `weaklyMeshedObj I Lbar` is `Imax`-Lipschitz with
respect to symmetric-difference cardinality. -/
theorem isSymmDiffLipschitz_weaklyMeshedObj {V : Type*} [DecidableEq V]
    {Imax : ℝ} {I : Sym2 V → ℝ} (hI : ∀ e : Sym2 V, |I e| ≤ Imax)
    (Lbar : Finset (Sym2 V)) :
    IsSymmDiffLipschitz (weaklyMeshedObj I Lbar) Imax :=
  isSymmDiffLipschitz_sum_activeLines (fun e ↦ -I e) Lbar Imax
    (fun e ↦ by simpa only [abs_neg] using hI e)

/-- Nonnegative shifted weakly-meshed objective `∑_{e ∈ activeLines Lbar S} (Imax - I e)`. -/
def weaklyMeshedNonnegObj {V : Type*} [DecidableEq V]
    (Imax : ℝ) (I : Sym2 V → ℝ) (Lbar S : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ activeLines Lbar S, (Imax - I e)

/-- Definitional formula for `weaklyMeshedNonnegObj`. -/
theorem weaklyMeshedNonnegObj_def {V : Type*} [DecidableEq V]
    (Imax : ℝ) (I : Sym2 V → ℝ) (Lbar S : Finset (Sym2 V)) :
    weaklyMeshedNonnegObj Imax I Lbar S = ∑ e ∈ activeLines Lbar S, (Imax - I e) :=
  rfl

/-- When `I e ≤ Imax` for all `e`, `weaklyMeshedNonnegObj Imax I Lbar S` is nonnegative. -/
theorem weaklyMeshedNonnegObj_nonneg {V : Type*} [DecidableEq V]
    {Imax : ℝ} {I : Sym2 V → ℝ} (hI : ∀ e : Sym2 V, I e ≤ Imax)
    (Lbar S : Finset (Sym2 V)) :
    0 ≤ weaklyMeshedNonnegObj Imax I Lbar S :=
  Finset.sum_nonneg fun e _ ↦ sub_nonneg.mpr (hI e)

/-- On any spanning tree `T` of `G` (with `Lbar = ∅`), `weaklyMeshedNonnegObj Imax I ∅ T` differs
from `weaklyMeshedObj I ∅ T` by `((Fintype.card V - 1 : ℕ) : ℝ) * Imax`. -/
theorem weaklyMeshedNonnegObj_eq_of_isSpanningTree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (Imax : ℝ) (I : Sym2 V → ℝ) {T : Finset (Sym2 V)}
    (hT : G.IsSpanningTree (T : Set (Sym2 V))) :
    weaklyMeshedNonnegObj Imax I ∅ T =
      ((Fintype.card V - 1 : ℕ) : ℝ) * Imax + weaklyMeshedObj I ∅ T := by
  rw [weaklyMeshedNonnegObj_def, weaklyMeshedObj_def, activeLines_empty_left]
  simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hT.card_eq]

/-- If `0 ≤ I e ≤ Imax` for all `e`, then `weaklyMeshedNonnegObj Imax I Lbar` is `Imax`-Lipschitz
with respect to symmetric-difference cardinality. -/
theorem isSymmDiffLipschitz_weaklyMeshedNonnegObj {V : Type*} [DecidableEq V]
    {Imax : ℝ} {I : Sym2 V → ℝ} (hI0 : ∀ e : Sym2 V, 0 ≤ I e)
    (hImax : ∀ e : Sym2 V, I e ≤ Imax) (Lbar : Finset (Sym2 V)) :
    IsSymmDiffLipschitz (weaklyMeshedNonnegObj Imax I Lbar) Imax := by
  refine isSymmDiffLipschitz_sum_activeLines (fun e ↦ Imax - I e) Lbar Imax fun e ↦ ?_
  rw [abs_of_nonneg (sub_nonneg.mpr (hImax e))]
  linarith [hI0 e]

end WeaklyMeshedObjectives

/-! ### Kruskal MST round minimality and `OSGA` regret bound -/

section KruskalOSGA

/-- Kruskal's minimum spanning tree `G.kruskalFinset τ` (for an edge ordering `τ` nondecreasing
along `e ↦ Imax - I e`) is a round minimizer over spanning trees of `G` for both
`weaklyMeshedNonnegObj Imax I ∅` and `weaklyMeshedObj I ∅`. -/
theorem kruskal_isRoundMinimizer_weaklyMeshed {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected)
    (Imax : ℝ) (I : Sym2 V → ℝ) {m : ℕ} (τ : Fin m ≃ ↥G.edgeFinset)
    (hτ : Monotone (fun i : Fin m ↦ Imax - I (τ i))) :
    IsRoundMinimizer {T' : Finset (Sym2 V) | G.IsSpanningTree T'}
        (weaklyMeshedNonnegObj Imax I ∅) (G.kruskalFinset τ) ∧
      IsRoundMinimizer {T' : Finset (Sym2 V) | G.IsSpanningTree T'}
        (weaklyMeshedObj I ∅) (G.kruskalFinset τ) := by
  have : Fintype V := Fintype.ofFinite V
  have hK_tree : G.IsSpanningTree (G.kruskalFinset τ) := hG.isSpanningTree_kruskalFinset τ
  have hnonneg_min :
      IsRoundMinimizer {T' : Finset (Sym2 V) | G.IsSpanningTree T'}
        (weaklyMeshedNonnegObj Imax I ∅) (G.kruskalFinset τ) := by
    refine ⟨hK_tree, fun T' hT' ↦ ?_⟩
    simpa only [weaklyMeshedNonnegObj_def, activeLines_empty_left] using
      hG.sum_kruskalFinset_le_sum_of_isSpanningTree hτ hT'
  refine ⟨hnonneg_min, ⟨hK_tree, fun T' hT' ↦ ?_⟩⟩
  have hle := hnonneg_min.le hT'
  rw [weaklyMeshedNonnegObj_eq_of_isSpanningTree Imax I hK_tree,
    weaklyMeshedNonnegObj_eq_of_isSpanningTree Imax I hT'] at hle
  linarith

private lemma dynamicRegret_weaklyMeshedNonnegObj_eq {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (T : ℕ) (Imax : ℝ) (I : Fin T → Sym2 V → ℝ)
    {S Sstar : Fin T → Finset (Sym2 V)}
    (hS : ∀ t : Fin T, G.IsSpanningTree (S t))
    (hSstar : ∀ t : Fin T, G.IsSpanningTree (Sstar t)) :
    dynamicRegret T (fun t S' ↦ weaklyMeshedNonnegObj Imax (I t) ∅ S') S Sstar =
      dynamicRegret T (fun t S' ↦ weaklyMeshedObj (I t) ∅ S') S Sstar := by
  have : Fintype V := Fintype.ofFinite V
  rw [dynamicRegret_eq_sum, dynamicRegret_eq_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [weaklyMeshedNonnegObj_eq_of_isSpanningTree Imax (I t) (hS t),
    weaklyMeshedNonnegObj_eq_of_isSpanningTree Imax (I t) (hSstar t)]
  ring

/-- `OSGA` dynamic regret bound for real-time network reconfiguration with Kruskal MST updates
against any sequence `Sstar` of round-optimal spanning trees, bounded via the path variation of
the Kruskal tree trajectory `t ↦ G.kruskalFinset (τ t)`. -/
theorem networkReconf_osga_dynamicRegret_le_of_isRoundMinimizer
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected)
    (T : ℕ) (Imax : ℝ) (I : Fin T → Sym2 V → ℝ)
    (hI0 : ∀ (t : Fin T) (e : Sym2 V), 0 ≤ I t e)
    (hImax : ∀ (t : Fin T) (e : Sym2 V), I t e ≤ Imax)
    {m : ℕ} (τ : Fin T → Fin m ≃ ↥G.edgeFinset)
    (hτ : ∀ t : Fin T, Monotone (fun i : Fin m ↦ Imax - I t (τ t i)))
    (S Sstar : Fin T → Finset (Sym2 V))
    (hS0 : ∀ hT : 0 < T, G.IsSpanningTree (S ⟨0, hT⟩))
    (hS_succ : ∀ t : Fin (T - 1),
      S ⟨t.1 + 1, by omega⟩ = G.kruskalFinset (τ ⟨t.1, by omega⟩))
    (hSstar : ∀ t : Fin T,
      IsRoundMinimizer {T' : Finset (Sym2 V) | G.IsSpanningTree T'}
        (weaklyMeshedObj (I t) ∅) (Sstar t)) :
    dynamicRegret T (fun t S' ↦ weaklyMeshedNonnegObj Imax (I t) ∅ S') S Sstar ≤
      (if hT : 0 < T then
        weaklyMeshedNonnegObj Imax (I ⟨0, hT⟩) ∅ (S ⟨0, hT⟩) -
          weaklyMeshedNonnegObj Imax (I ⟨0, hT⟩) ∅ (Sstar ⟨0, hT⟩)
      else 0) +
        (Imax * Real.sqrt (Fintype.card (Sym2 V) : ℝ)) *
          pathVariation T (fun t ↦ G.kruskalFinset (τ t)) ∧
    dynamicRegret T (fun t S' ↦ weaklyMeshedObj (I t) ∅ S') S Sstar ≤
      (if hT : 0 < T then
        weaklyMeshedObj (I ⟨0, hT⟩) ∅ (S ⟨0, hT⟩) -
          weaklyMeshedObj (I ⟨0, hT⟩) ∅ (Sstar ⟨0, hT⟩)
      else 0) +
        (Imax * Real.sqrt (Fintype.card (Sym2 V) : ℝ)) *
          pathVariation T (fun t ↦ G.kruskalFinset (τ t)) := by
  cases T with
  | zero =>
    simp only [dynamicRegret_def, dynamicAlphaRegret_zero, dite_eq_right (Nat.not_lt_zero 0),
      pathVariation_zero, mul_zero, add_zero, le_rfl, and_self]
  | succ T' =>
    let T : ℕ := T' + 1
    obtain ⟨v₀⟩ := hG.nonempty
    have hImax0 : 0 ≤ Imax :=
      (hI0 ⟨0, Nat.succ_pos T'⟩ s(v₀, v₀)).trans (hImax ⟨0, Nat.succ_pos T'⟩ s(v₀, v₀))
    let Sset : Set (Finset (Sym2 V)) := {T' : Finset (Sym2 V) | G.IsSpanningTree T'}
    let f : Fin T → Finset (Sym2 V) → ℝ := fun t S' ↦ weaklyMeshedNonnegObj Imax (I t) ∅ S'
    let StildeStar : Fin T → Finset (Sym2 V) := fun t ↦ G.kruskalFinset (τ t)
    have hkruskal :
        ∀ t : Fin T,
          IsRoundMinimizer Sset (f t) (StildeStar t) ∧
            IsRoundMinimizer Sset (weaklyMeshedObj (I t) ∅) (StildeStar t) :=
      fun t ↦ kruskal_isRoundMinimizer_weaklyMeshed hG Imax (I t) (τ t) (hτ t)
    have hosga : IsOSGASequence T Sset f S StildeStar :=
      ⟨hS0, fun t ↦ (hkruskal t).1, hS_succ⟩
    have hSstar_nonneg : ∀ t : Fin T, IsRoundMinimizer Sset (f t) (Sstar t) := by
      intro t
      refine ⟨(hSstar t).mem, fun U hU ↦ ?_⟩
      have hle := (hSstar t).le hU
      dsimp only [f]
      rw [weaklyMeshedNonnegObj_eq_of_isSpanningTree Imax (I t) (hSstar t).mem,
        weaklyMeshedNonnegObj_eq_of_isSpanningTree Imax (I t) hU]
      linarith
    have hreg :
        dynamicRegret T f S Sstar ≤
          (if hT : 0 < T then f ⟨0, hT⟩ (S ⟨0, hT⟩) - f ⟨0, hT⟩ (Sstar ⟨0, hT⟩) else 0) +
            (Imax * Real.sqrt (Fintype.card (Sym2 V) : ℝ)) * pathVariation T StildeStar := by
      rw [← dynamicAlphaRegret_one]
      have h := osga_dynamicAlphaRegret_le T Sset 1 1 Imax hImax0 f f S StildeStar Sstar
        (fun t ↦ isBetaApprox_self (f t))
        (fun t S' _ ↦ weaklyMeshedNonnegObj_nonneg (hImax t) ∅ S')
        (fun t ↦ isSymmDiffLipschitz_weaklyMeshedNonnegObj (hI0 t) (hImax t) ∅)
        hSstar_nonneg hosga le_rfl
      simpa only [one_mul, div_one] using h
    refine ⟨hreg, ?_⟩
    have hreg_eq :
        dynamicRegret T f S Sstar =
          dynamicRegret T (fun t S' ↦ weaklyMeshedObj (I t) ∅ S') S Sstar :=
      dynamicRegret_weaklyMeshedNonnegObj_eq T Imax I
        (fun t ↦ hosga.mem t) (fun t ↦ (hSstar t).mem)
    have hr0_eq :
        (if hT : 0 < T then f ⟨0, hT⟩ (S ⟨0, hT⟩) - f ⟨0, hT⟩ (Sstar ⟨0, hT⟩) else 0) =
          if hT : 0 < T then
            weaklyMeshedObj (I ⟨0, hT⟩) ∅ (S ⟨0, hT⟩) -
              weaklyMeshedObj (I ⟨0, hT⟩) ∅ (Sstar ⟨0, hT⟩)
          else 0 := by
      split_ifs with hT
      · simp only [f]
        rw [weaklyMeshedNonnegObj_eq_of_isSpanningTree Imax (I ⟨0, hT⟩) (hosga.mem ⟨0, hT⟩),
          weaklyMeshedNonnegObj_eq_of_isSpanningTree Imax (I ⟨0, hT⟩) (hSstar ⟨0, hT⟩).mem]
        ring
      · rfl
    rwa [hreg_eq, hr0_eq] at hreg

/-- `OSGA` dynamic regret bound for real-time network reconfiguration with Kruskal MST updates
`Sstar t = G.kruskalFinset (τ t)`, bounding dynamic regret on both `weaklyMeshedNonnegObj` and
`weaklyMeshedObj` in terms of `pathVariation T Sstar`. -/
theorem networkReconf_osga_dynamicRegret_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected)
    (T : ℕ) (Imax : ℝ) (I : Fin T → Sym2 V → ℝ)
    (hI0 : ∀ (t : Fin T) (e : Sym2 V), 0 ≤ I t e)
    (hImax : ∀ (t : Fin T) (e : Sym2 V), I t e ≤ Imax)
    {m : ℕ} (τ : Fin T → Fin m ≃ ↥G.edgeFinset)
    (hτ : ∀ t : Fin T, Monotone (fun i : Fin m ↦ Imax - I t (τ t i)))
    (S Sstar : Fin T → Finset (Sym2 V))
    (hS0 : ∀ hT : 0 < T, G.IsSpanningTree (S ⟨0, hT⟩))
    (hS_succ : ∀ t : Fin (T - 1),
      S ⟨t.1 + 1, by omega⟩ = G.kruskalFinset (τ ⟨t.1, by omega⟩))
    (hSstar : ∀ t : Fin T, Sstar t = G.kruskalFinset (τ t)) :
    dynamicRegret T (fun t S' ↦ weaklyMeshedNonnegObj Imax (I t) ∅ S') S Sstar ≤
      (if hT : 0 < T then
        weaklyMeshedNonnegObj Imax (I ⟨0, hT⟩) ∅ (S ⟨0, hT⟩) -
          weaklyMeshedNonnegObj Imax (I ⟨0, hT⟩) ∅ (Sstar ⟨0, hT⟩)
      else 0) +
        (Imax * Real.sqrt (Fintype.card (Sym2 V) : ℝ)) * pathVariation T Sstar ∧
    dynamicRegret T (fun t S' ↦ weaklyMeshedObj (I t) ∅ S') S Sstar ≤
      (if hT : 0 < T then
        weaklyMeshedObj (I ⟨0, hT⟩) ∅ (S ⟨0, hT⟩) -
          weaklyMeshedObj (I ⟨0, hT⟩) ∅ (Sstar ⟨0, hT⟩)
      else 0) +
        (Imax * Real.sqrt (Fintype.card (Sym2 V) : ℝ)) * pathVariation T Sstar := by
  have hmin :
      ∀ t : Fin T,
        IsRoundMinimizer {T' : Finset (Sym2 V) | G.IsSpanningTree T'}
          (weaklyMeshedObj (I t) ∅) (Sstar t) := fun t ↦
    hSstar t ▸ (kruskal_isRoundMinimizer_weaklyMeshed hG Imax (I t) (τ t) (hτ t)).2
  have h := networkReconf_osga_dynamicRegret_le_of_isRoundMinimizer hG T Imax I hI0 hImax
    τ hτ S Sstar hS0 hS_succ hmin
  have hseq : (fun t : Fin T ↦ G.kruskalFinset (τ t)) = Sstar := funext fun t ↦ (hSstar t).symm
  rwa [hseq] at h

end KruskalOSGA

end Papers.arxiv_2306_10835

end
