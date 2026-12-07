module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Roberson, Tim Seppelt, "Lasserre
   Hierarchy for Graph Isomorphism and Homomorphism Indistinguishability", arXiv:2302.10538,
   https://arxiv.org/abs/2302.10538, DOI: https://doi.org/10.46298/theoretics.24.20. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2302_10538.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.TFAE

/-!
# Sherali--Adams Hierarchy, Counting Logic $\mathsf{C}^t$, and $(t - 1)$-WL Equivalence

Formalizes Theorem 2.8 (`thm:sa`) parts `(1) ↔ (2) ↔ (4)` of Section 2.4 of
`final-theoretics.tex` (`arXiv:2302.10538v3`) under standard Lean
axioms: for all `t ≥ 1` and finite graphs `G` and `H`,
$$G \simeq_t^{\textup{SA}} H \iff G \equiv_{\mathsf{C}^t} H \iff G \equiv_{(t-1)\text{-WL}} H.$$

## Main declarations

* `Papers.arxiv_2302_10538.CountingFormula`, `CountingFormula.Eval`, `CountingEquiv`:
  $t$-variable first-order logic with counting quantifiers $\mathsf{C}^t$.
* `Papers.arxiv_2302_10538.WLColor`, `wlColor`, `WLEquivAt`, `WLEquiv`, `wlTupleColor`:
  the folklore $(t - 1)$-dimensional Weisfeiler--Leman refinement and stabilization.
* `Papers.arxiv_2302_10538.sheraliAdamsEquiv_implies_wlEquiv`: doubly stochastic
  marginalization from level-`t` Sherali--Adams feasibility to $(t - 1)$-WL indistinguishability.
* `Papers.arxiv_2302_10538.wlEquiv_iff_countingEquiv`: Cai--Fürer--Immerman equivalence
  between $(t - 1)$-WL and $\mathsf{C}^t$-sentence equivalence.
* `Papers.arxiv_2302_10538.wlEquiv_implies_sheraliAdamsEquiv`: explicit level-`t`
  Sherali--Adams solution from uniform weights on stabilized $\mathsf{C}^t$-types.
* `Papers.arxiv_2302_10538.sheraliAdamsEquiv_wl_counting_tfae`:
  `List.TFAE [SheraliAdamsEquiv t G H, CountingEquiv t G H, WLEquiv t G H]`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_10538

open SimpleGraph

section CountingLogic

/-- Formulas of `t`-variable first-order logic with counting quantifiers $\mathsf{C}^t$. -/
inductive CountingFormula (t : ℕ) : Type
  | eq (i j : Fin t) : CountingFormula t
  | adj (i j : Fin t) : CountingFormula t
  | not : CountingFormula t → CountingFormula t
  | and : CountingFormula t → CountingFormula t → CountingFormula t
  | count (n : ℕ) (i : Fin t) : CountingFormula t → CountingFormula t
  deriving DecidableEq

namespace CountingFormula

/-- Free variables appearing in a $\mathsf{C}^t$-formula. -/
@[expose] def freeVars {t : ℕ} : CountingFormula t → Finset (Fin t)
  | .eq i j => {i, j} | .adj i j => {i, j} | .not φ => φ.freeVars
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars | .count _ i φ => φ.freeVars.erase i

@[simp] lemma freeVars_eq {t : ℕ} (i j : Fin t) : (eq i j).freeVars = {i, j} := rfl
@[simp] lemma freeVars_adj {t : ℕ} (i j : Fin t) : (adj i j).freeVars = {i, j} := rfl
@[simp] lemma freeVars_not {t : ℕ} (φ : CountingFormula t) : (not φ).freeVars = φ.freeVars := rfl
@[simp] lemma freeVars_and {t : ℕ} (φ ψ : CountingFormula t) :
    (and φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp] lemma freeVars_count {t : ℕ} (n : ℕ) (i : Fin t) (φ : CountingFormula t) :
    (count n i φ).freeVars = φ.freeVars.erase i := rfl

/-- Quantifier depth of a $\mathsf{C}^t$-formula. -/
@[expose] def depth {t : ℕ} : CountingFormula t → ℕ
  | .eq _ _ => 0 | .adj _ _ => 0 | .not φ => φ.depth
  | .and φ ψ => max φ.depth ψ.depth | .count _ _ φ => φ.depth + 1

@[simp] lemma depth_eq {t : ℕ} (i j : Fin t) : (eq i j).depth = 0 := rfl
@[simp] lemma depth_adj {t : ℕ} (i j : Fin t) : (adj i j).depth = 0 := rfl
@[simp] lemma depth_not {t : ℕ} (φ : CountingFormula t) : (not φ).depth = φ.depth := rfl
@[simp] lemma depth_and {t : ℕ} (φ ψ : CountingFormula t) :
    (and φ ψ).depth = max φ.depth ψ.depth := rfl
@[simp] lemma depth_count {t : ℕ} (n : ℕ) (i : Fin t) (φ : CountingFormula t) :
    (count n i φ).depth = φ.depth + 1 := rfl

/-- A $\mathsf{C}^t$-formula is a sentence if it has no free variables. -/
@[expose] def IsSentence {t : ℕ} (φ : CountingFormula t) : Prop := φ.freeVars = ∅
lemma isSentence_def {t : ℕ} (φ : CountingFormula t) : φ.IsSentence = (φ.freeVars = ∅) := rfl
@[simp, grind =] lemma isSentence_iff {t : ℕ} {φ : CountingFormula t} :
    φ.IsSentence ↔ φ.freeVars = ∅ := Iff.rfl

/-- Satisfaction of a $\mathsf{C}^t$-formula in a graph `G` under variable assignment `a`. -/
@[expose] def Eval {t : ℕ} {V : Type*} (G : SimpleGraph V) : CountingFormula t → (Fin t → V) → Prop
  | .eq i j, a => a i = a j | .adj i j, a => G.Adj (a i) (a j)
  | .not φ, a => ¬ φ.Eval G a | .and φ ψ, a => φ.Eval G a ∧ ψ.Eval G a
  | .count n i φ, a => ∃ s : Finset V, s.card = n ∧ ∀ v ∈ s, φ.Eval G (Function.update a i v)
@[simp] lemma eval_eq {t : ℕ} {V : Type*} (G : SimpleGraph V) (i j : Fin t) (a : Fin t → V) :
    (eq i j).Eval G a ↔ a i = a j := Iff.rfl
@[simp] lemma eval_adj {t : ℕ} {V : Type*} (G : SimpleGraph V) (i j : Fin t) (a : Fin t → V) :
    (adj i j).Eval G a ↔ G.Adj (a i) (a j) := Iff.rfl
@[simp] lemma eval_not {t : ℕ} {V : Type*} (G : SimpleGraph V) (φ : CountingFormula t)
    (a : Fin t → V) : (not φ).Eval G a ↔ ¬ φ.Eval G a := Iff.rfl
@[simp] lemma eval_and {t : ℕ} {V : Type*} (G : SimpleGraph V) (φ ψ : CountingFormula t)
    (a : Fin t → V) : (and φ ψ).Eval G a ↔ φ.Eval G a ∧ ψ.Eval G a := Iff.rfl
@[simp] lemma eval_count {t : ℕ} {V : Type*} (G : SimpleGraph V) (n : ℕ) (i : Fin t)
    (φ : CountingFormula t) (a : Fin t → V) :
    (count n i φ).Eval G a ↔
      ∃ s : Finset V, s.card = n ∧ ∀ v ∈ s, φ.Eval G (Function.update a i v) := Iff.rfl

/-- Satisfaction depends only on the assignment restricted to `φ.freeVars`. -/
lemma eval_eq_of_eq_on_freeVars {t : ℕ} {V : Type*} {G : SimpleGraph V}
    {φ : CountingFormula t} {a b : Fin t → V} (hab : ∀ i ∈ φ.freeVars, a i = b i) :
    φ.Eval G a ↔ φ.Eval G b := by
  induction φ generalizing a b with
  | eq i j | adj i j => simp [hab i (by simp), hab j (by simp)]
  | not φ ih => exact not_congr (ih fun i hi ↦ hab i (by simpa using hi))
  | and φ ψ ihφ ihψ =>
    exact and_congr (ihφ fun i hi ↦ hab i (by simp [hi])) (ihψ fun i hi ↦ hab i (by simp [hi]))
  | count n i φ ih =>
    refine exists_congr fun s ↦ and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ih fun j hj ↦ ?_
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update, hji, hab j (Finset.mem_erase.mpr ⟨hji, hj⟩)]

/-- Satisfaction of a sentence does not depend on the variable assignment. -/
lemma IsSentence.eval_const {t : ℕ} {V : Type*} {G : SimpleGraph V}
    {φ : CountingFormula t} (hφ : φ.IsSentence) (a b : Fin t → V) :
    φ.Eval G a ↔ φ.Eval G b :=
  eval_eq_of_eq_on_freeVars fun i hi ↦ by rw [isSentence_iff] at hφ; simp [hφ] at hi

/-- Capture-avoiding variable permutation of a $\mathsf{C}^t$-formula. -/
@[expose] def rename {t : ℕ} (σ : Equiv.Perm (Fin t)) : CountingFormula t → CountingFormula t
  | .eq i j => .eq (σ i) (σ j) | .adj i j => .adj (σ i) (σ j)
  | .not φ => .not (φ.rename σ) | .and φ ψ => .and (φ.rename σ) (ψ.rename σ)
  | .count n i φ => .count n (σ i) (φ.rename σ)
lemma freeVars_rename {t : ℕ} (σ : Equiv.Perm (Fin t)) (φ : CountingFormula t) :
    (φ.rename σ).freeVars = φ.freeVars.image σ := by
  induction φ with
  | eq i j | adj i j => simp [rename, Finset.image_insert, Finset.image_singleton]
  | not φ ih => simp [rename, ih]
  | and φ ψ ihφ ihψ => simp [rename, ihφ, ihψ, Finset.image_union]
  | count n i φ ih =>
    ext j; simp only [rename, freeVars_count, ih, Finset.mem_erase, Finset.mem_image]
    exact ⟨fun ⟨hne, a, ha, heq⟩ ↦ ⟨a, ⟨fun h ↦ hne (heq ▸ h ▸ rfl), ha⟩, heq⟩,
      fun ⟨a, ⟨hne, ha⟩, heq⟩ ↦ ⟨heq ▸ σ.injective.ne hne, a, ha, heq⟩⟩
lemma eval_rename {t : ℕ} {V : Type*} (G : SimpleGraph V) (σ : Equiv.Perm (Fin t))
    (φ : CountingFormula t) (a : Fin t → V) : (φ.rename σ).Eval G a ↔ φ.Eval G (a ∘ σ) := by
  induction φ generalizing a with
  | eq i j | adj i j => simp [rename]
  | not φ ih => simp [rename, ih]
  | and φ ψ ihφ ihψ => simp [rename, ihφ, ihψ]
  | count n i φ ih =>
    refine exists_congr fun s ↦ and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_
    rw [ih, show Function.update a (σ i) v ∘ σ = Function.update (a ∘ σ) i v from funext fun j ↦
      by by_cases hj : j = i
         · subst hj; simp
         · simp [Function.update, hj, σ.injective.ne hj]]
end CountingFormula

private lemma eval_count_iff_card_filter {t : ℕ} {V : Type*} [Fintype V]
    (G : SimpleGraph V) (n : ℕ) (i : Fin t) (φ : CountingFormula t) (a : Fin t → V)
    [DecidablePred fun v : V ↦ φ.Eval G (Function.update a i v)] :
    (CountingFormula.count n i φ).Eval G a ↔
      n ≤ (Finset.univ.filter fun v : V ↦ φ.Eval G (Function.update a i v)).card :=
  ⟨fun ⟨_, hs_eq, hs⟩ ↦ hs_eq ▸ Finset.card_le_card fun v hv ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hs v hv⟩,
    fun hn ↦ by
      obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hn
      exact ⟨s, hs_card, fun _ hv ↦ (Finset.mem_filter.mp (hs_sub hv)).2⟩⟩

/-- Two finite graphs `G` and `H` are $\mathsf{C}^t$-equivalent if they satisfy the same
sentences of $t$-variable first-order logic with counting quantifiers. -/
@[expose] def CountingEquiv (t : ℕ) {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∀ φ : CountingFormula t, φ.IsSentence →
    ((∃ a : Fin t → V, φ.Eval G a) ↔ (∃ b : Fin t → W, φ.Eval H b))
lemma countingEquiv_def (t : ℕ) {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    CountingEquiv t G H =
      (∀ φ : CountingFormula t, φ.IsSentence →
        ((∃ a : Fin t → V, φ.Eval G a) ↔ (∃ b : Fin t → W, φ.Eval H b))) := rfl
lemma CountingEquiv.nonempty_iff {t : ℕ} (ht : 1 ≤ t) {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : CountingEquiv t G H) :
    Nonempty V ↔ Nonempty W := by
  let i0 : Fin t := ⟨0, ht⟩; let φ : CountingFormula t := .count 1 i0 (.eq i0 i0)
  have hV : (∃ a : Fin t → V, φ.Eval G a) ↔ Nonempty V :=
    ⟨fun ⟨a, _⟩ ↦ ⟨a i0⟩, fun ⟨v⟩ ↦ ⟨fun _ ↦ v, {v}, Finset.card_singleton v, by simp⟩⟩
  have hW : (∃ b : Fin t → W, φ.Eval H b) ↔ Nonempty W :=
    ⟨fun ⟨b, _⟩ ↦ ⟨b i0⟩, fun ⟨w⟩ ↦ ⟨fun _ ↦ w, {w}, Finset.card_singleton w, by simp⟩⟩
  exact hV.symm.trans ((h φ (by simp [φ, CountingFormula.isSentence_iff])).trans hW)

end CountingLogic

section FolkloreWL

private lemma count_map_univ {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) (b : β) :
    (Finset.univ.val.map f).count b = (Finset.univ.filter fun a ↦ f a = b).card := by
  classical
  rw [Multiset.count_map, ← Finset.card_val, ← Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

/-- Atomic equality and adjacency matrix of an `m`-tuple in a graph `G`. -/
@[expose] def relMat {m : ℕ} {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : Fin m → V) : Matrix (Fin m) (Fin m) (Bool × Bool) :=
  Matrix.of fun i j ↦ (decide (v i = v j), decide (G.Adj (v i) (v j)))
lemma relMat_eq_relMat_iff {m : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {g : Fin m → V} {h : Fin m → W} : relMat G g = relMat H h ↔ SameRelType G H g h := by
  rw [sameRelType_iff]; refine ⟨fun heq i j ↦ ?_, fun hs ↦ ?_⟩
  · simpa [relMat] using congrArg (fun M : Matrix (Fin m) (Fin m) (Bool × Bool) ↦ M i j) heq
  · ext i j <;> simp [relMat, (hs i j).1, (hs i j).2]

/-- Stratified `k`-tuple color space after `r` rounds of folklore `k`-WL refinement. -/
@[expose] def WLColor (k : ℕ) : ℕ → Type
  | 0 => Matrix (Fin k) (Fin k) (Bool × Bool)
  | r + 1 => WLColor k r ×
      Multiset (Matrix (Fin (k + 1)) (Fin (k + 1)) (Bool × Bool) × (Fin k → WLColor k r))

/-- One multiset entry produced by extending `k`-tuple `v` with vertex `w` at round `r`. -/
@[expose] def wlStepItem {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k r : ℕ) (wl : (Fin k → V) → WLColor k r)
    (v : Fin k → V) (w : V) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) (Bool × Bool) × (Fin k → WLColor k r) :=
  (relMat G (Fin.snoc v w), fun j ↦ wl (Function.update v j w))

/-- Color assigned by `r` rounds of folklore `k`-WL to a `k`-tuple `v : Fin k → V`. -/
@[expose] def wlColor {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : (r : ℕ) → (Fin k → V) → WLColor k r
  | 0, v => relMat G v
  | r + 1, v => (wlColor G k r v, Finset.univ.val.map (wlStepItem G k r (wlColor G k r) v))
@[simp] lemma wlColor_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (v : Fin k → V) : wlColor G k 0 v = relMat G v := rfl
@[simp] lemma wlColor_succ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k r : ℕ) (v : Fin k → V) :
    wlColor G k (r + 1) v =
      (wlColor G k r v, Finset.univ.val.map (wlStepItem G k r (wlColor G k r) v)) := rfl

/-- Round-`r` `(t - 1)`-WL equivalence between graphs `G` and `H`. -/
@[expose] def WLEquivAt (t r : ℕ) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableEq V := Classical.decEq V; let _ : DecidableEq W := Classical.decEq W
  let _ := Classical.decRel G.Adj; let _ := Classical.decRel H.Adj
  Finset.univ.val.map (wlColor G (t - 1) r) = Finset.univ.val.map (wlColor H (t - 1) r)

/-- `(t - 1)`-dimensional Weisfeiler--Leman indistinguishability `G ≡_{(t-1)-WL} H`. -/
@[expose] def WLEquiv (t : ℕ) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) : Prop := ∀ r : ℕ, WLEquivAt t r G H
lemma wlEquivAt_def (t r : ℕ) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    WLEquivAt t r G H =
      (let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
       let _ : DecidableEq V := Classical.decEq V; let _ : DecidableEq W := Classical.decEq W
       let _ := Classical.decRel G.Adj; let _ := Classical.decRel H.Adj
       Finset.univ.val.map (wlColor G (t - 1) r) =
         Finset.univ.val.map (wlColor H (t - 1) r)) := rfl
lemma wlEquiv_def (t : ℕ) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) : WLEquiv t G H = ∀ r : ℕ, WLEquivAt t r G H := rfl

lemma WLEquiv.card_eq {t : ℕ} (ht : 1 ≤ t) {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : WLEquiv t G H) :
    Fintype.card V = Fintype.card W := by
  by_cases h1 : t = 1
  · subst h1; have h1r := h 1; rw [wlEquivAt_def, Nat.sub_self] at h1r; dsimp only at h1r
    have hsum := congrArg (fun m : Multiset (WLColor 0 1) ↦ (m.map (·.2.card)).sum) h1r
    simp only [Multiset.map_map, Function.comp_def, wlColor_succ, Multiset.card_map,
      Finset.card_val, Finset.card_univ] at hsum
    change ∑ _ : Fin 0 → V, _ = ∑ _ : Fin 0 → W, _ at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      pow_zero, one_smul] at hsum
    convert hsum
  · have h0 := h 0; rw [wlEquivAt_def] at h0; dsimp only at h0
    have hcard := congrArg Multiset.card h0
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin] at hcard
    exact Nat.pow_left_injective (by omega : t - 1 ≠ 0) (by convert hcard)
lemma WLEquiv.nonempty_iff {t : ℕ} (ht : 1 ≤ t) {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : WLEquiv t G H) : Nonempty V ↔ Nonempty W := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
  simp only [← Fintype.card_pos_iff, h.card_eq ht]

/-- Forget the last `s` refinement rounds of a `WLColor k (r + s)` value. -/
@[expose] def wlColorProj {k r : ℕ} : (s : ℕ) → WLColor k (r + s) → WLColor k r
  | 0, c => c | s + 1, c => wlColorProj s c.1
@[simp] lemma wlColorProj_wlColor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k r s : ℕ) (v : Fin k → V) :
    wlColorProj s (wlColor G k (r + s) v) = wlColor G k r v := by
  induction s with | zero => rfl | succ s ih => exact ih

/-- If round `r` is not strictly refined by round `r + 1`, no further round refines it. -/
lemma wlColor_step_refine {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k r : ℕ)
    (hstab : ∀ u v : Fin k → V, wlColor G k r u = wlColor G k r v →
      wlColor G k (r + 1) u = wlColor G k (r + 1) v) :
    ∀ s : ℕ, ∀ u v : Fin k → V, wlColor G k r u = wlColor G k r v →
      wlColor G k (r + s) u = wlColor G k (r + s) v := by
  classical
  intro s; induction s with
  | zero => exact fun _ _ h ↦ h
  | succ s ih =>
    intro u v huv
    let f (c : WLColor k r) : WLColor k (r + s) :=
      if hc : ∃ x : Fin k → V, wlColor G k r x = c then wlColor G k (r + s) hc.choose
      else wlColor G k (r + s) u
    have hf (x : Fin k → V) : f (wlColor G k r x) = wlColor G k (r + s) x := by
      have hx : ∃ y : Fin k → V, wlColor G k r y = wlColor G k r x := ⟨x, rfl⟩
      simp only [f, hx, ↓reduceDIte]; exact ih hx.choose x hx.choose_spec
    have hbag := congrArg (Multiset.map
      (fun p : Matrix (Fin (k + 1)) (Fin (k + 1)) (Bool × Bool) × (Fin k → WLColor k r) ↦
        (p.1, fun j ↦ f (p.2 j)))) (congrArg Prod.snd (hstab u v huv))
    simp only [wlColor_succ, Multiset.map_map, Function.comp_def, wlStepItem, hf] at hbag
    exact Prod.ext (ih u v huv) hbag

/-- Folklore `k`-WL stabilizes within `(Fintype.card V)^k` rounds on `V`. -/
theorem wlColor_stabilizes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) {r : ℕ} (hr : (Fintype.card V) ^ k ≤ r) :
    ∀ s : ℕ, ∀ u v : Fin k → V, wlColor G k r u = wlColor G k r v →
      wlColor G k (r + s) u = wlColor G k (r + s) v := by
  classical
  let numC (i : ℕ) : ℕ := (Finset.univ.image (wlColor G k i)).card
  let fstC (i : ℕ) : WLColor k (i + 1) → WLColor k i := Prod.fst
  have himg (i : ℕ) : (Finset.univ.image (wlColor G k (i + 1))).image (fstC i) =
      Finset.univ.image (wlColor G k i) := Finset.ext fun c ↦ by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨a, rfl⟩, hc⟩ ↦ ⟨a, hc⟩, fun ⟨a, ha⟩ ↦ ⟨_, ⟨a, rfl⟩, ha⟩⟩
  have hle (i : ℕ) : numC i ≤ numC (i + 1) := by
    change (Finset.univ.image (wlColor G k i)).card ≤ _; rw [← himg i]; exact Finset.card_image_le
  have hex : ∃ i ≤ (Fintype.card V) ^ k, numC i = numC (i + 1) := by
    by_cases h0 : IsEmpty (Fin k → V)
    · exact ⟨0, Nat.zero_le _, by simp [numC, Finset.univ_eq_empty]⟩
    · obtain ⟨u⟩ := not_isEmpty_iff.mp h0
      have hpos : 0 < numC 0 :=
        Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
      by_contra! hne
      have hinc : ∀ j ≤ (Fintype.card V) ^ k, numC 0 + j ≤ numC j := fun j hj ↦ by
        induction j with | zero => simp | succ j ih =>
          have := Nat.lt_of_le_of_ne (hle j) (hne j (Nat.le_of_succ_le hj))
          have := ih (Nat.le_of_succ_le hj); omega
      have := hinc ((Fintype.card V) ^ k) le_rfl
      have hbd : numC ((Fintype.card V) ^ k) ≤ (Fintype.card V) ^ k :=
        Finset.card_image_le.trans (by simp [Fintype.card_fin])
      omega
  rcases hex with ⟨i, hi_le, hi_eq⟩
  have hstab_i : ∀ u v : Fin k → V, wlColor G k i u = wlColor G k i v →
      wlColor G k (i + 1) u = wlColor G k (i + 1) v := fun u v huv ↦
    Finset.injOn_of_card_image_eq (f := fstC i) (s := Finset.univ.image (wlColor G k (i + 1)))
      (by rw [himg i]; exact hi_eq) (Finset.mem_image_of_mem _ (Finset.mem_univ u))
      (Finset.mem_image_of_mem _ (Finset.mem_univ v)) huv
  intro s u v huv
  have huvi := congrArg (wlColorProj (r - i)) (show wlColor G k (i + (r - i)) u =
    wlColor G k (i + (r - i)) v by rwa [Nat.add_sub_cancel' (hi_le.trans hr)])
  simp only [wlColorProj_wlColor] at huvi
  have hres := wlColor_step_refine G k i hstab_i (r - i + s) u v huvi
  rwa [show i + (r - i + s) = r + s by omega] at hres

/-- Extend a permutation of `Fin k` to `Fin (k + 1)` fixing `Fin.last k`. -/
@[expose] def extendPerm {k : ℕ} (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.lastCases (Fin.last k) fun j ↦ (τ j).castSucc
  invFun := Fin.lastCases (Fin.last k) fun j ↦ (τ.symm j).castSucc
  left_inv := Fin.lastCases (by simp) fun j ↦ by simp
  right_inv := Fin.lastCases (by simp) fun j ↦ by simp
@[simp] lemma extendPerm_last {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    extendPerm τ (Fin.last k) = Fin.last k := by simp [extendPerm]
@[simp] lemma extendPerm_castSucc {k : ℕ} (τ : Equiv.Perm (Fin k)) (j : Fin k) :
    extendPerm τ j.castSucc = (τ j).castSucc := by simp [extendPerm]

/-- Action of `Equiv.Perm (Fin k)` on `WLColor k r`. -/
@[expose] def wlColorPerm {k : ℕ} (τ : Equiv.Perm (Fin k)) : ∀ {r : ℕ}, WLColor k r → WLColor k r
  | 0, M => Matrix.of fun i j ↦ M (τ i) (τ j)
  | _ + 1, (prev, bag) =>
    (wlColorPerm τ prev, bag.map fun p ↦
      (Matrix.of fun i j ↦ p.1 (extendPerm τ i) (extendPerm τ j),
        fun j ↦ wlColorPerm τ (p.2 (τ j))))
lemma wlColor_comp_perm {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (r : ℕ) (v : Fin k → V) (τ : Equiv.Perm (Fin k)) :
    wlColor G k r (v ∘ τ) = wlColorPerm τ (wlColor G k r v) := by
  induction r generalizing v with
  | zero => exact Matrix.ext fun _ _ ↦ rfl
  | succ r ih =>
    simp only [wlColor_succ, wlColorPerm, Multiset.map_map]
    refine Prod.ext (ih v) (Multiset.map_congr rfl fun w _ ↦ Prod.ext ?_ ?_)
    · have hsnoc : Fin.snoc (v ∘ τ) w = Fin.snoc v w ∘ extendPerm τ :=
        funext (Fin.lastCases (by simp) fun j ↦ by simp)
      refine Matrix.ext fun a b ↦ Prod.ext ?_ ?_ <;> simp [relMat, wlStepItem, hsnoc]
    · funext j
      have hupd : Function.update (v ∘ τ) j w = Function.update v (τ j) w ∘ τ := funext fun m ↦ by
        by_cases hm : m = j
        · subst hm; simp
        · simp [Function.update, hm, τ.injective.ne hm]
      simp only [Function.comp_apply, wlStepItem, hupd]; exact ih (Function.update v (τ j) w)

/-- `(k + 1)`-tuple color combining the atomic relation matrix and all `k`-tuple subcolors. -/
@[expose] def wlTupleColor {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k r : ℕ) (g : Fin (k + 1) → V) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) (Bool × Bool) × (Fin (k + 1) → WLColor k r) :=
  (relMat G g, fun i ↦ wlColor G k r (Fin.removeNth i g))
private noncomputable def insertAtPerm {k : ℕ} (i : Fin (k + 1)) : Equiv.Perm (Fin (k + 1)) :=
  Equiv.ofBijective (Fin.lastCases i i.succAbove) (by
    rw [Fintype.bijective_iff_injective_and_card]; refine ⟨fun a b hab ↦ ?_, rfl⟩; revert hab
    refine Fin.lastCases ?_ (fun ja ↦ ?_) a <;> refine Fin.lastCases ?_ (fun jb ↦ ?_) b <;>
      intro h <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
    exacts [rfl, absurd h.symm (i.succAbove_ne jb), absurd h (i.succAbove_ne ja),
      congrArg Fin.castSucc (Fin.succAbove_right_injective h)])
private lemma snoc_removeNth_comp_insertAtPerm_symm {k : ℕ} {α : Type*} (g : Fin (k + 1) → α)
    (i : Fin (k + 1)) (v : α) :
    Function.update g i v = Fin.snoc (Fin.removeNth i g) v ∘ (insertAtPerm i).symm := by
  funext p; by_cases hpi : p = i
  · subst hpi
    have hinv : (insertAtPerm p).symm p = Fin.last k :=
      (insertAtPerm p).symm_apply_eq.mpr (by simp [insertAtPerm])
    simp [hinv]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hpi
    have hinv : (insertAtPerm i).symm (i.succAbove j) = j.castSucc :=
      (insertAtPerm i).symm_apply_eq.mpr (by simp [insertAtPerm])
    simp [hinv, Function.update, Fin.succAbove_ne, Fin.removeNth]
private noncomputable def swapDropFun {k : ℕ} (i : Fin (k + 1)) (j a : Fin k) : Fin k :=
  if h : (i.succAbove j).succAbove a = i then j else (Fin.exists_succAbove_eq h).choose
private lemma swapDropFun_spec {k : ℕ} (i : Fin (k + 1)) (j a : Fin k) :
    (if swapDropFun i j a = j then i else i.succAbove (swapDropFun i j a)) =
      (i.succAbove j).succAbove a := by
  by_cases h : (i.succAbove j).succAbove a = i
  · simp [swapDropFun, h]
  · have hch := (Fin.exists_succAbove_eq h).choose_spec
    have hne : (Fin.exists_succAbove_eq h).choose ≠ j :=
      fun hc ↦ Fin.succAbove_ne (i.succAbove j) a (hch.symm.trans (congrArg i.succAbove hc))
    simp [swapDropFun, h, hne, hch]
private noncomputable def swapDropPerm {k : ℕ} (i : Fin (k + 1)) (j : Fin k) :
    Equiv.Perm (Fin k) :=
  Equiv.ofBijective (swapDropFun i j) (by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun a b hab ↦ Fin.succAbove_right_injective (p := i.succAbove j)
      (by rw [← swapDropFun_spec i j a, ← swapDropFun_spec i j b, hab]), rfl⟩)
private lemma removeNth_update_eq_comp {k : ℕ} {α : Type*} (g : Fin (k + 1) → α)
    (i : Fin (k + 1)) (j : Fin k) (v : α) :
    Fin.removeNth (i.succAbove j) (Function.update g i v) =
      Function.update (Fin.removeNth i g) j v ∘ swapDropPerm i j := by
  funext a; change Function.update g i v ((i.succAbove j).succAbove a) = _
  rw [← swapDropFun_spec i j a]
  change _ = Function.update (Fin.removeNth i g) j v (swapDropFun i j a)
  by_cases hm : swapDropFun i j a = j <;>
    simp [hm, Function.update, Fin.succAbove_ne, Fin.removeNth]
lemma wlTupleColor_update_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {k r : ℕ}
    {g : Fin (k + 1) → V} {h : Fin (k + 1) → W} (i : Fin (k + 1)) {v : V} {w : W}
    (hprev : wlColor G k r (Fin.removeNth i g) = wlColor H k r (Fin.removeNth i h))
    (hstep : wlStepItem G k r (wlColor G k r) (Fin.removeNth i g) v =
      wlStepItem H k r (wlColor H k r) (Fin.removeNth i h) w) :
    wlTupleColor G k r (Function.update g i v) = wlTupleColor H k r (Function.update h i w) := by
  have hrel := congrArg Prod.fst hstep; have hsub := fun j ↦ congrFun (congrArg Prod.snd hstep) j
  refine Prod.ext ?_ (funext fun p ↦ ?_)
  · rw [snoc_removeNth_comp_insertAtPerm_symm g i v, snoc_removeNth_comp_insertAtPerm_symm h i w]
    ext a b
    · exact congrArg (fun M ↦ (M ((insertAtPerm i).symm a) ((insertAtPerm i).symm b)).1) hrel
    · exact congrArg (fun M ↦ (M ((insertAtPerm i).symm a) ((insertAtPerm i).symm b)).2) hrel
  · dsimp only [wlTupleColor]; by_cases hpi : p = i
    · subst hpi
      have hg : Fin.removeNth p (Function.update g p v) = Fin.removeNth p g :=
        funext fun a ↦ by simp [Fin.removeNth, Function.update, Fin.succAbove_ne]
      have hh : Fin.removeNth p (Function.update h p w) = Fin.removeNth p h :=
        funext fun a ↦ by simp [Fin.removeNth, Function.update, Fin.succAbove_ne]
      rwa [hg, hh]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hpi
      rw [removeNth_update_eq_comp g i j v, removeNth_update_eq_comp h i j w,
        wlColor_comp_perm, wlColor_comp_perm]
      exact congrArg (wlColorPerm (swapDropPerm i j)) (hsub j)
private lemma removeNth_last_snoc {k : ℕ} {α : Type*} (g : Fin k → α) (v : α) :
    (Fin.last k).removeNth (α := fun _ ↦ α) (Fin.snoc g v) = g :=
  funext fun j ↦ by simp [Fin.removeNth]
private lemma snoc_eq_update_last {k : ℕ} {α : Type*} (g : Fin k → α) (v : α) :
    (Fin.snoc g v : Fin (k + 1) → α) = Function.update (Fin.snoc g v) (Fin.last k) v :=
  funext (Fin.lastCases (by simp) fun j ↦ by simp [Function.update, Fin.castSucc_ne_last])

lemma wlTupleColor_snoc_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {k r : ℕ}
    {g : Fin k → V} {h : Fin k → W} {v : V} {w : W}
    (hprev : wlColor G k r g = wlColor H k r h)
    (hstep : wlStepItem G k r (wlColor G k r) g v = wlStepItem H k r (wlColor H k r) h w) :
    wlTupleColor G k r (Fin.snoc g v) = wlTupleColor H k r (Fin.snoc h w) := by
  rw [snoc_eq_update_last g v, snoc_eq_update_last h w]
  exact wlTupleColor_update_eq (Fin.last k)
    (by simpa [removeNth_last_snoc] using hprev) (by simpa [removeNth_last_snoc] using hstep)

end FolkloreWL

section SheraliAdamsToWL

private def pairImage {m : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]
    (g : Fin m → V) (h : Fin m → W) : Finset (V × W) :=
  Finset.univ.image fun i : Fin m ↦ (g i, h i)
private lemma pairImage_card_le {m : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]
    (g : Fin m → V) (h : Fin m → W) : (pairImage g h).card ≤ m :=
  (Finset.card_image_le (f := fun i : Fin m ↦ (g i, h i))).trans (by simp)
private lemma pairImage_snoc {m : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]
    (g : Fin m → V) (h : Fin m → W) (v : V) (w : W) :
    pairImage (Fin.snoc g v) (Fin.snoc h w) = insert (v, w) (pairImage g h) := by
  ext p; simp only [pairImage, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ Fin.lastCases (Or.inl (by simp)) (fun j ↦ Or.inr ⟨j, by simp⟩) i,
    fun hp ↦ ?_⟩
  rcases hp with rfl | ⟨j, rfl⟩ <;> [exact ⟨Fin.last m, by simp⟩; exact ⟨j.castSucc, by simp⟩]
private lemma pairImage_update_subset {m : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]
    (g : Fin m → V) (h : Fin m → W) (j : Fin m) (v : V) (w : W) :
    pairImage (Function.update g j v) (Function.update h j w) ⊆ insert (v, w) (pairImage g h) := by
  intro p hp; simp only [pairImage, Finset.mem_image, Finset.mem_univ, true_and] at hp
  rcases hp with ⟨i, rfl⟩; by_cases hi : i = j
  · subst hi; simp
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by
      simp [Function.update, hi]⟩)

private lemma SheraliAdamsSol.val_le_of_subset {t : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (x : SheraliAdamsSol t G H) {I J : Finset (V × W)} (hIJ : I ⊆ J) (hJ : J.card ≤ t) :
    x.val J ≤ x.val I := by
  classical
  suffices h : ∀ n (J : Finset (V × W)),
      I ⊆ J → J.card ≤ t → (J \ I).card = n → x.val J ≤ x.val I from h (J \ I).card J hIJ hJ rfl
  intro n; induction n with
  | zero =>
    intro J hIJ _ h0; rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
    rw [Finset.Subset.antisymm h0 hIJ]
  | succ n ih =>
    intro J hIJ hJ hcard
    obtain ⟨⟨v, w⟩, hvw⟩ := Finset.card_pos.mp (by omega : 0 < (J \ I).card)
    have hv := (Finset.mem_sdiff.mp hvw).1; let K := J.erase (v, w)
    have ht : 1 ≤ t := Nat.succ_le_of_lt ((Finset.card_pos.mpr ⟨_, hv⟩).trans_le hJ)
    have hK : K.card ≤ t - 1 := by rw [Finset.card_erase_of_mem hv]; omega
    have hle : x.val J ≤ x.val K := by
      rw [← x.rowSum K hK v, ← Finset.insert_erase hv]
      exact Finset.single_le_sum (f := fun w' : W ↦ x.val (insert (v, w') K))
        (fun w' _ ↦ x.nonneg _ ((Finset.card_insert_le _ _).trans (by omega))) (Finset.mem_univ w)
    exact hle.trans (ih K (Finset.subset_erase.mpr ⟨hIJ, (Finset.mem_sdiff.mp hvw).2⟩)
      (Finset.card_erase_le.trans hJ) (by
        rw [show K \ I = (J \ I).erase (v, w) by ext q; simp [K]; tauto,
          Finset.card_erase_of_mem hvw, hcard, Nat.add_sub_cancel]))

private lemma SheraliAdamsSol.wlColor_eq_of_pos {t : ℕ} (ht : 1 ≤ t) {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (x : SheraliAdamsSol t G H) (r : ℕ) :
    ∀ g : Fin (t - 1) → V, ∀ h : Fin (t - 1) → W,
      0 < x.val (pairImage g h) → wlColor G (t - 1) r g = wlColor H (t - 1) r h := by
  classical
  induction r with
  | zero =>
    intro g h hpos
    have hiso : IsPartialIso G H (pairImage g h) := by_contra fun hnot ↦
      absurd (x.partialIso _ ((pairImage_card_le g h).trans (by omega)) hnot) hpos.ne'
    exact relMat_eq_relMat_iff.mpr ((isPartialIso_image_eq_iff_sameRelType G H g h).mp hiso)
  | succ r ih =>
    intro g h hpos; let k := t - 1; let I := pairImage g h
    have hIcard : I.card ≤ t - 1 := pairImage_card_le g h
    refine Prod.ext (ih g h hpos) (Multiset.ext.mpr fun item ↦ ?_)
    let A := Finset.univ.filter fun v : V ↦ wlStepItem G k r (wlColor G k r) g v = item
    let B := Finset.univ.filter fun w : W ↦ wlStepItem H k r (wlColor H k r) h w = item
    have hm_rel (v : V) (w : W) (hvw : 0 < x.val (insert (v, w) I)) :
        wlStepItem G k r (wlColor G k r) g v = wlStepItem H k r (wlColor H k r) h w := by
      have hcard : (insert (v, w) I).card ≤ t := (Finset.card_insert_le _ _).trans (by omega)
      have hiso : IsPartialIso G H (insert (v, w) I) := by_contra fun hnot ↦
        absurd (x.partialIso _ hcard hnot) hvw.ne'
      rw [← pairImage_snoc] at hiso
      refine Prod.ext (relMat_eq_relMat_iff.mpr
        ((isPartialIso_image_eq_iff_sameRelType G H _ _).mp hiso)) (funext fun j ↦ ih _ _ ?_)
      exact lt_of_lt_of_le hvw (x.val_le_of_subset (pairImage_update_subset g h j v w) hcard)
    have hrowA : ∀ v ∈ A, ∑ w ∈ B, x.val (insert (v, w) I) = x.val I := fun v hv ↦ by
      rw [Finset.sum_subset (Finset.subset_univ B) fun w _ hwB ↦ by_contra fun hnz ↦ hwB <|
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, (hm_rel v w <| lt_of_le_of_ne (x.nonneg _ <|
          (Finset.card_insert_le _ _).trans (by omega)) (Ne.symm hnz)).symm.trans
          (Finset.mem_filter.mp hv).2⟩]
      exact x.rowSum I hIcard v
    have hcolB : ∀ w ∈ B, ∑ v ∈ A, x.val (insert (v, w) I) = x.val I := fun w hw ↦ by
      rw [Finset.sum_subset (Finset.subset_univ A) fun v _ hvA ↦ by_contra fun hnz ↦ hvA <|
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, (hm_rel v w <| lt_of_le_of_ne (x.nonneg _ <|
          (Finset.card_insert_le _ _).trans (by omega)) (Ne.symm hnz)).trans
          (Finset.mem_filter.mp hw).2⟩]
      exact x.colSum I hIcard w
    have hcard_eq : (A.card : ℝ) * x.val I = (B.card : ℝ) * x.val I := by
      rw [← nsmul_eq_mul, ← Finset.sum_const,
        Finset.sum_congr (s₁ := A) rfl fun v hv ↦ (hrowA v hv).symm,
        Finset.sum_comm, Finset.sum_congr (s₁ := B) rfl hcolB, Finset.sum_const, nsmul_eq_mul]
    change (Finset.univ.val.map (wlStepItem G k r (wlColor G k r) g)).count item =
      (Finset.univ.val.map (wlStepItem H k r (wlColor H k r) h)).count item
    rw [count_map_univ, count_map_univ]; exact_mod_cast mul_right_cancel₀ hpos.ne' hcard_eq

private def finSnocEquiv (m : ℕ) (α : Type*) : (Fin m → α) × α ≃ (Fin (m + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun u := (Fin.init u, u (Fin.last m))
  left_inv p := Prod.ext (funext fun i ↦ by simp) (by simp)
  right_inv u := Fin.snoc_init_self u
private lemma SheraliAdamsSol.sum_pairImage_right {t : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (x : SheraliAdamsSol t G H) :
    ∀ {m : ℕ}, m ≤ t → ∀ g : Fin m → V, ∑ h : Fin m → W, x.val (pairImage g h) = 1
  | 0, _, g => by
    simp [show ∀ h : Fin 0 → W, pairImage g h = ∅ from fun _ ↦ by ext p; simp [pairImage],
      x.empty_eq_one]
  | m + 1, hm, g => by
    rw [← Equiv.sum_comp (finSnocEquiv m W), Fintype.sum_prod_type]
    have hrow (h' : Fin m → W) :
        ∑ w : W, x.val (pairImage g (finSnocEquiv m W (h', w))) =
          x.val (pairImage (Fin.init g) h') := by
      refine (Finset.sum_congr rfl fun w _ ↦ ?_).trans
        (x.rowSum (pairImage (Fin.init g) h') ((pairImage_card_le _ _).trans (by omega))
          (g (Fin.last m)))
      congr 1; conv_lhs => rw [← Fin.snoc_init_self g]; exact pairImage_snoc _ _ _ _
    simp_rw [hrow]; exact x.sum_pairImage_right (by omega) (Fin.init g)
private lemma SheraliAdamsSol.sum_pairImage_left {t : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (x : SheraliAdamsSol t G H) :
    ∀ {m : ℕ}, m ≤ t → ∀ h : Fin m → W, ∑ g : Fin m → V, x.val (pairImage g h) = 1
  | 0, _, h => by
    simp [show ∀ g : Fin 0 → V, pairImage g h = ∅ from fun _ ↦ by ext p; simp [pairImage],
      x.empty_eq_one]
  | m + 1, hm, h => by
    rw [← Equiv.sum_comp (finSnocEquiv m V), Fintype.sum_prod_type]
    have hcol (g' : Fin m → V) :
        ∑ v : V, x.val (pairImage (finSnocEquiv m V (g', v)) h) =
          x.val (pairImage g' (Fin.init h)) := by
      refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans
        (x.colSum (pairImage g' (Fin.init h)) ((pairImage_card_le _ _).trans (by omega))
          (h (Fin.last m)))
      congr 1; conv_lhs => rw [← Fin.snoc_init_self h]; exact pairImage_snoc _ _ _ _
    simp_rw [hcol]; exact x.sum_pairImage_left (by omega) (Fin.init h)

/-- `thm:sa` `(1) → (4)`: feasibility of the level-`t` Sherali--Adams relaxation implies
`(t - 1)`-WL indistinguishability for all `t ≥ 1`. -/
theorem sheraliAdamsEquiv_implies_wlEquiv {t : ℕ} (ht : 1 ≤ t) {V W : Type*}
    [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hSA : SheraliAdamsEquiv t G H) : WLEquiv t G H := by
  classical
  rw [sheraliAdamsEquiv_def] at hSA; rcases hSA with ⟨x⟩; intro r
  rw [wlEquivAt_def]; dsimp only; let k := t - 1
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableEq V := Classical.decEq V; let _ : DecidableEq W := Classical.decEq W
  let _ := Classical.decRel G.Adj; let _ := Classical.decRel H.Adj
  refine Multiset.ext.mpr fun c ↦ ?_
  let A := Finset.univ.filter fun g : Fin k → V ↦ wlColor G k r g = c
  let B := Finset.univ.filter fun h : Fin k → W ↦ wlColor H k r h = c
  have hzero (g : Fin k → V) (h : Fin k → W) (hne : wlColor G k r g ≠ wlColor H k r h) :
      x.val (pairImage g h) = 0 := by_contra fun hnz ↦ hne <| x.wlColor_eq_of_pos ht r g h
    (lt_of_le_of_ne (x.nonneg _ ((pairImage_card_le g h).trans (by omega))) (Ne.symm hnz))
  have hsumA : ∑ g ∈ A, ∑ h ∈ B, x.val (pairImage g h) = (A.card : ℝ) := by
    rw [Finset.sum_congr (s₁ := A) rfl fun g hg ↦ Finset.sum_subset (Finset.subset_univ B)
      fun h _ hwB ↦ hzero g h fun hgh ↦ hwB (Finset.mem_filter.mpr ⟨Finset.mem_univ h,
        hgh.symm.trans (Finset.mem_filter.mp hg).2⟩)]
    simp [x.sum_pairImage_right (by omega : k ≤ t)]
  have hsumB : ∑ h ∈ B, ∑ g ∈ A, x.val (pairImage g h) = (B.card : ℝ) := by
    rw [Finset.sum_congr (s₁ := B) rfl fun h hh ↦ Finset.sum_subset (Finset.subset_univ A)
      fun g _ hvA ↦ hzero g h fun hgh ↦ hvA (Finset.mem_filter.mpr ⟨Finset.mem_univ g,
        hgh.trans (Finset.mem_filter.mp hh).2⟩)]
    simp [x.sum_pairImage_left (by omega : k ≤ t)]
  rw [count_map_univ, count_map_univ]
  exact_mod_cast (by rw [← hsumA, ← hsumB, Finset.sum_comm] : (A.card : ℝ) = B.card)

end SheraliAdamsToWL

section WLToCounting

private lemma wlTupleColor_eval_iff {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {k : ℕ} (φ : CountingFormula (k + 1)) :
    ∀ {r : ℕ}, φ.depth ≤ r → ∀ {g : Fin (k + 1) → V} {h : Fin (k + 1) → W},
      wlTupleColor G k r g = wlTupleColor H k r h → (φ.Eval G g ↔ φ.Eval H h) := by
  classical
  induction φ with
  | eq i j => intro r _ g h htu; simp [(relMat_eq_relMat_iff.mp (congrArg Prod.fst htu) i j).1]
  | adj i j => intro r _ g h htu; simp [(relMat_eq_relMat_iff.mp (congrArg Prod.fst htu) i j).2]
  | not φ ih => intro r hr g h htu; exact not_congr (ih hr htu)
  | and φ ψ ihφ ihψ =>
    intro r hr g h htu; simp only [CountingFormula.depth_and, max_le_iff] at hr
    exact and_congr (ihφ hr.1 htu) (ihψ hr.2 htu)
  | count n i φ ih =>
    intro r hr g h htu; cases r with
    | zero => simp at hr
    | succ d =>
      have hd : φ.depth ≤ d := by simpa using hr
      have hci := congrFun (congrArg Prod.snd htu) i
      have hprev := congrArg Prod.fst hci; have hbag := congrArg Prod.snd hci
      dsimp only [wlTupleColor, wlColor_succ] at hprev hbag
      have himp (v : V) (w : W)
          (hvw : wlStepItem G k d (wlColor G k d) (Fin.removeNth i g) v =
            wlStepItem H k d (wlColor H k d) (Fin.removeNth i h) w) :
          φ.Eval G (Function.update g i v) ↔ φ.Eval H (Function.update h i w) :=
        ih hd (wlTupleColor_update_eq i hprev hvw)
      let vg := Finset.univ.filter fun v : V ↦ φ.Eval G (Function.update g i v)
      let wg := Finset.univ.filter fun w : W ↦ φ.Eval H (Function.update h i w)
      let items := vg.image (wlStepItem G k d (wlColor G k d) (Fin.removeNth i g))
      have hmemV (v : V) : wlStepItem G k d (wlColor G k d) (Fin.removeNth i g) v ∈ items ↔
          φ.Eval G (Function.update g i v) := by
        refine ⟨fun hv ↦ ?_, fun hv ↦ Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)⟩
        rcases Finset.mem_image.mp hv with ⟨v', hv', heq⟩
        have hmb : wlStepItem G k d (wlColor G k d) (Fin.removeNth i g) v' ∈
            Finset.univ.val.map (wlStepItem H k d (wlColor H k d) (Fin.removeNth i h)) :=
          hbag ▸ Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ v'))
        rcases Multiset.mem_map.mp hmb with ⟨w', -, hw'⟩
        exact (himp v w' (heq.symm.trans hw'.symm)).mpr
          ((himp v' w' hw'.symm).mp (Finset.mem_filter.mp hv').2)
      have hmemW (w : W) : wlStepItem H k d (wlColor H k d) (Fin.removeNth i h) w ∈ items ↔
          φ.Eval H (Function.update h i w) := by
        refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
        · rcases Finset.mem_image.mp hw with ⟨v', hv', heq⟩
          exact (himp v' w heq).mp (Finset.mem_filter.mp hv').2
        · have hmb : wlStepItem H k d (wlColor H k d) (Fin.removeNth i h) w ∈
              Finset.univ.val.map (wlStepItem G k d (wlColor G k d) (Fin.removeNth i g)) :=
            hbag.symm ▸ Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ w))
          rcases Multiset.mem_map.mp hmb with ⟨v', -, heq⟩
          exact Finset.mem_image.mpr
            ⟨v', Finset.mem_filter.mpr ⟨Finset.mem_univ v', (himp v' w heq).mpr hw⟩, heq⟩
      have hcard_eq : vg.card = wg.card := by
        have hfilt := congrArg (fun m ↦ (m.filter (· ∈ items)).card) hbag
        simp only [Multiset.filter_map, Multiset.card_map, Function.comp_apply,
          ← Finset.filter_val, Finset.card_val] at hfilt
        rwa [Finset.filter_congr fun v _ ↦ hmemV v, Finset.filter_congr fun w _ ↦ hmemW w] at hfilt
      rw [eval_count_iff_card_filter, eval_count_iff_card_filter]
      change n ≤ vg.card ↔ n ≤ wg.card; rw [hcard_eq]

/-- `thm:sa` `(4) → (2)`: `(t - 1)`-WL indistinguishability implies equivalence in $\mathsf{C}^t$
for all `t ≥ 1`. -/
theorem wlEquiv_implies_countingEquiv {t : ℕ} (ht : 1 ≤ t) {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hWL : WLEquiv t G H) : CountingEquiv t G H := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  by_cases hne : IsEmpty V
  · have hneW : IsEmpty W := not_nonempty_iff.mp fun hw ↦
      (not_nonempty_iff.mpr hne) ((hWL.nonempty_iff ht).mpr hw)
    intro φ _; exact iff_of_false (fun ⟨a, _⟩ ↦ hne.false (a 0)) (fun ⟨b, _⟩ ↦ hneW.false (b 0))
  · obtain ⟨v₀⟩ := not_isEmpty_iff.mp hne
    let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
    let _ : DecidableEq V := Classical.decEq V; let _ : DecidableEq W := Classical.decEq W
    let _ := Classical.decRel G.Adj; let _ := Classical.decRel H.Adj
    intro φ hsent; let r := φ.depth
    have hr1 := hWL (r + 1)
    rw [wlEquivAt_def, show (k + 1) - 1 = k by omega] at hr1; dsimp only at hr1
    let g' : Fin k → V := fun _ ↦ v₀
    have hmem : wlColor G k (r + 1) g' ∈ Finset.univ.val.map (wlColor H k (r + 1)) :=
      hr1 ▸ Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ g'))
    rcases Multiset.mem_map.mp hmem with ⟨h', -, hcol⟩
    have hbag := congrArg Prod.snd hcol.symm; simp only [wlColor_succ] at hbag
    have hmem_item : wlStepItem G k r (wlColor G k r) g' v₀ ∈
        Finset.univ.val.map (wlStepItem H k r (wlColor H k r) h') :=
      hbag ▸ Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ v₀))
    rcases Multiset.mem_map.mp hmem_item with ⟨w₀, -, hstep⟩
    have hev := wlTupleColor_eval_iff φ le_rfl
      (wlTupleColor_snoc_eq (congrArg Prod.fst hcol.symm) hstep.symm)
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨Fin.snoc h' w₀, hev.mp ((hsent.eval_const a (Fin.snoc g' v₀)).mp ha)⟩,
      fun ⟨b, hb⟩ ↦ ⟨Fin.snoc g' v₀, hev.mpr ((hsent.eval_const b (Fin.snoc h' w₀)).mp hb)⟩⟩

end WLToCounting

section CountingToWL

private def ttFormula (k : ℕ) : CountingFormula (k + 1) :=
  .count 0 (Fin.last k) (.eq (Fin.last k) (Fin.last k))
private def exactCount {t : ℕ} (n : ℕ) (i : Fin t) (φ : CountingFormula t) : CountingFormula t :=
  .and (.count n i φ) (.not (.count (n + 1) i φ))
private def conjList {t : ℕ} (base : CountingFormula t) :
    List (CountingFormula t) → CountingFormula t
  | [] => base | φ :: l => .and φ (conjList base l)
private def disjList (k : ℕ) (l : List (CountingFormula (k + 1))) : CountingFormula (k + 1) :=
  .not (conjList (ttFormula k) (l.map .not))
@[simp] private lemma freeVars_ttFormula (k : ℕ) : (ttFormula k).freeVars = ∅ := by simp [ttFormula]
@[simp] private lemma eval_ttFormula {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (a : Fin (k + 1) → V) : (ttFormula k).Eval G a :=
  ⟨∅, Finset.card_empty, fun _ hv ↦ absurd hv (Finset.notMem_empty _)⟩
private lemma mem_freeVars_exactCount {t : ℕ} {n : ℕ} {i j : Fin t} {φ : CountingFormula t} :
    j ∈ (exactCount n i φ).freeVars ↔ j ≠ i ∧ j ∈ φ.freeVars := by simp [exactCount]
private lemma eval_exactCount {t : ℕ} {V : Type*} [Fintype V] (G : SimpleGraph V)
    (n : ℕ) (i : Fin t) (φ : CountingFormula t) (a : Fin t → V)
    [DecidablePred fun v : V ↦ φ.Eval G (Function.update a i v)] :
    (exactCount n i φ).Eval G a ↔
      (Finset.univ.filter fun v : V ↦ φ.Eval G (Function.update a i v)).card = n := by
  simp only [exactCount, CountingFormula.eval_and, CountingFormula.eval_not,
    eval_count_iff_card_filter]; omega
private lemma freeVars_conjList {t : ℕ} (base : CountingFormula t) (l : List (CountingFormula t))
    (hbase : base.freeVars = ∅) :
    ∀ j, j ∈ (conjList base l).freeVars ↔ ∃ φ ∈ l, j ∈ φ.freeVars := by
  induction l with | nil => simp [conjList, hbase] | cons φ l ih => intro j; simp [conjList, ih]
private lemma eval_conjList {t : ℕ} {V : Type*} (G : SimpleGraph V) (base : CountingFormula t)
    (l : List (CountingFormula t)) (a : Fin t → V) :
    (conjList base l).Eval G a ↔ base.Eval G a ∧ ∀ φ ∈ l, φ.Eval G a := by
  induction l with | nil => simp [conjList] | cons φ l ih => simp [conjList, ih]; tauto
private lemma eval_disjList {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (l : List (CountingFormula (k + 1))) (a : Fin (k + 1) → V) :
    (disjList k l).Eval G a ↔ ∃ φ ∈ l, φ.Eval G a := by simp [disjList, eval_conjList]

private def padTuple {k m : ℕ} (_hm : m ≤ k + 1) {α : Type*} (a₀ : α) (g : Fin m → α) :
    Fin (k + 1) → α := fun i ↦ if hi : i.1 < m then g ⟨i.1, hi⟩ else a₀
private lemma padTuple_snoc_eq_update {k m : ℕ} (hm : m + 1 ≤ k + 1) {α : Type*} (a₀ : α)
    (g : Fin m → α) (v : α) :
    padTuple hm a₀ (Fin.snoc g v) = Function.update (padTuple (by omega) a₀ g) ⟨m, hm⟩ v := by
  funext i; by_cases hi : i.1 < m
  · simp [padTuple, hi, show i.1 < m + 1 by omega, show i ≠ ⟨m, hm⟩ from Fin.ne_of_lt hi,
      Function.update, Fin.snoc]
  · by_cases heq : i.1 = m
    · have hid : i = ⟨m, hm⟩ := Fin.ext heq; subst hid; simp [padTuple, Function.update, Fin.snoc]
    · simp [padTuple, hi, show ¬ i.1 < m + 1 by omega,
        show i ≠ ⟨m, hm⟩ from fun h ↦ heq (congrArg Fin.val h), Function.update]
private lemma padTuple_init_eq {k m : ℕ} (hm : m + 1 ≤ k + 1) {α : Type*} (a₀ : α)
    (u : Fin (m + 1) → α) {i : Fin (k + 1)} (hi : i.1 < m) :
    padTuple (Nat.le_of_succ_le hm) a₀ (Fin.init u) i = padTuple hm a₀ u i := by
  simp [padTuple, hi, show i.1 < m + 1 by omega, Fin.init]
private lemma padTuple_le_self {k : ℕ} {α : Type*} (a₀ : α) (g : Fin (k + 1) → α) :
    padTuple le_rfl a₀ g = g := funext fun i ↦ by simp [padTuple, i.isLt]

private def evalSum {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    [Nonempty V] [Nonempty W] (k m : ℕ) (hm : m ≤ k + 1) :
    (Fin m → V) ⊕ (Fin m → W) → CountingFormula (k + 1) → Prop
  | .inl g, φ => φ.Eval G (padTuple hm (Classical.arbitrary V) g)
  | .inr h, φ => φ.Eval H (padTuple hm (Classical.arbitrary W) h)
private def SameCSum {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    [Nonempty V] [Nonempty W] (k m : ℕ) (hm : m ≤ k + 1)
    (x y : (Fin m → V) ⊕ (Fin m → W)) : Prop :=
  ∀ φ : CountingFormula (k + 1), (∀ i ∈ φ.freeVars, i.1 < m) →
    (evalSum G H k m hm x φ ↔ evalSum G H k m hm y φ)
private lemma sameCSum_refl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Nonempty V] [Nonempty W] {k m : ℕ} {hm : m ≤ k + 1} (x : (Fin m → V) ⊕ (Fin m → W)) :
    SameCSum G H k m hm x x := fun _ _ ↦ Iff.rfl
private lemma sameCSum_symm {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Nonempty V] [Nonempty W] {k m : ℕ} {hm : m ≤ k + 1}
    {x y : (Fin m → V) ⊕ (Fin m → W)} (hxy : SameCSum G H k m hm x y) :
    SameCSum G H k m hm y x := fun φ hφ ↦ (hxy φ hφ).symm
private lemma sameCSum_trans {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Nonempty V] [Nonempty W] {k m : ℕ} {hm : m ≤ k + 1} {x y z : (Fin m → V) ⊕ (Fin m → W)}
    (hxy : SameCSum G H k m hm x y) (hyz : SameCSum G H k m hm y z) :
    SameCSum G H k m hm x z := fun φ hφ ↦ (hxy φ hφ).trans (hyz φ hφ)

private lemma sameCSum_relMat {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    [Nonempty V] [Nonempty W] {k m : ℕ} (hm : m ≤ k + 1)
    {x y : (Fin m → V) ⊕ (Fin m → W)} (hxy : SameCSum G H k m hm x y) :
    Sum.elim (relMat G) (relMat H) x = Sum.elim (relMat G) (relMat H) y := by
  have hfree (i j : Fin m) (a : Fin (k + 1))
      (ha : a ∈ ({⟨i.1, lt_of_lt_of_le i.isLt hm⟩, ⟨j.1, lt_of_lt_of_le j.isLt hm⟩} :
        Finset (Fin (k + 1)))) : a.1 < m := by
    rcases Finset.mem_insert.mp ha with rfl | ha' <;> simp_all
  cases x <;> cases y <;> ext i j <;> simp only [Sum.elim_inl, Sum.elim_inr, relMat,
    Matrix.of_apply, decide_eq_decide]
  all_goals first
    | exact by
        have h := hxy (.eq ⟨i.1, lt_of_lt_of_le i.isLt hm⟩ ⟨j.1, lt_of_lt_of_le j.isLt hm⟩)
          (hfree i j)
        simpa [evalSum, padTuple, i.isLt, j.isLt] using h
    | exact by
        have h := hxy (.adj ⟨i.1, lt_of_lt_of_le i.isLt hm⟩ ⟨j.1, lt_of_lt_of_le j.isLt hm⟩)
          (hfree i j)
        simpa [evalSum, padTuple, i.isLt, j.isLt] using h

private lemma sameCSum_snoc_restrict {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Nonempty V] [Nonempty W] {k m : ℕ} (hm : m + 1 ≤ k + 1)
    {x y : (Fin (m + 1) → V) ⊕ (Fin (m + 1) → W)} (hxy : SameCSum G H k (m + 1) hm x y) :
    SameCSum G H k m (Nat.le_of_succ_le hm)
      (Sum.map Fin.init Fin.init x) (Sum.map Fin.init Fin.init y) := fun φ hφ ↦ by
  have hz (z) : evalSum G H k m (Nat.le_of_succ_le hm) (Sum.map Fin.init Fin.init z) φ ↔
      evalSum G H k (m + 1) hm z φ := by
    cases z <;> exact CountingFormula.eval_eq_of_eq_on_freeVars fun i hi ↦
      padTuple_init_eq hm _ _ (hφ i hi)
  exact (hz x).trans ((hxy φ fun i hi ↦ lt_trans (hφ i hi) (Nat.lt_succ_self m)).trans (hz y).symm)

private def extPermK {k m : ℕ} (hm : m ≤ k + 1) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (k + 1)) where
  toFun i := if hi : i.1 < m then ⟨(σ ⟨i.1, hi⟩).1, lt_of_lt_of_le (σ _).isLt hm⟩ else i
  invFun i := if hi : i.1 < m then ⟨(σ.symm ⟨i.1, hi⟩).1, lt_of_lt_of_le (σ.symm _).isLt hm⟩ else i
  left_inv i := by by_cases hi : i.1 < m <;> simp [hi]
  right_inv i := by by_cases hi : i.1 < m <;> simp [hi]
private lemma padTuple_comp_extPermK {k m : ℕ} (hm : m ≤ k + 1) (τ : Equiv.Perm (Fin m))
    {α : Type*} (a₀ : α) (g : Fin m → α) :
    padTuple hm a₀ g ∘ extPermK hm τ = padTuple hm a₀ (g ∘ τ) := by
  funext i; by_cases hi : i.1 < m <;> simp [padTuple, extPermK, hi]

private lemma sameCSum_comp_perm {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Nonempty V] [Nonempty W] {k m : ℕ} (hm : m ≤ k + 1) (σ : Equiv.Perm (Fin m))
    (x y : (Fin m → V) ⊕ (Fin m → W)) :
    SameCSum G H k m hm (Sum.map (· ∘ σ) (· ∘ σ) x) (Sum.map (· ∘ σ) (· ∘ σ) y) ↔
      SameCSum G H k m hm x y := by
  have hev (z : (Fin m → V) ⊕ (Fin m → W)) (φ : CountingFormula (k + 1)) :
      evalSum G H k m hm (Sum.map (· ∘ σ) (· ∘ σ) z) (φ.rename (extPermK hm σ.symm)) ↔
        evalSum G H k m hm z φ := by
    cases z <;> simp only [Sum.map_inl, Sum.map_inr, evalSum, CountingFormula.eval_rename,
      padTuple_comp_extPermK, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have hev' (z : (Fin m → V) ⊕ (Fin m → W)) (φ : CountingFormula (k + 1)) :
      evalSum G H k m hm z (φ.rename (extPermK hm σ)) ↔
        evalSum G H k m hm (Sum.map (· ∘ σ) (· ∘ σ) z) φ := by
    cases z <;> simp only [Sum.map_inl, Sum.map_inr, evalSum, CountingFormula.eval_rename,
      padTuple_comp_extPermK]
  have hfree (τ : Equiv.Perm (Fin m)) (φ : CountingFormula (k + 1))
      (hφ : ∀ i ∈ φ.freeVars, i.1 < m) i (hi : i ∈ (φ.rename (extPermK hm τ)).freeVars) :
      i.1 < m := by
    rw [CountingFormula.freeVars_rename, Finset.mem_image] at hi
    rcases hi with ⟨a, ha, rfl⟩; simp [extPermK, hφ a ha]
  exact ⟨fun h φ hφ ↦ by rw [← hev x φ, ← hev y φ]; exact h _ (hfree σ.symm φ hφ),
    fun h φ hφ ↦ by rw [← hev' x φ, ← hev' y φ]; exact h _ (hfree σ φ hφ)⟩

private lemma exists_charCSum {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) [Nonempty V] [Nonempty W]
    (k m : ℕ) (hm : m ≤ k + 1) (x : (Fin m → V) ⊕ (Fin m → W)) :
    ∃ χ : CountingFormula (k + 1), (∀ i ∈ χ.freeVars, i.1 < m) ∧
      ∀ y : (Fin m → V) ⊕ (Fin m → W),
        evalSum G H k m hm y χ ↔ SameCSum G H k m hm x y := by
  classical
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
  let diff := Finset.univ.filter fun y : (Fin m → V) ⊕ (Fin m → W) ↦ ¬ SameCSum G H k m hm x y
  have hwit : ∀ y ∈ diff, ∃ φ : CountingFormula (k + 1),
      (∀ i ∈ φ.freeVars, i.1 < m) ∧ evalSum G H k m hm x φ ∧ ¬ evalSum G H k m hm y φ := by
    intro y hy; obtain ⟨φ, hφ, hne⟩ := by simpa [SameCSum] using (Finset.mem_filter.mp hy).2
    by_cases hx : evalSum G H k m hm x φ
    · exact ⟨φ, hφ, hx, fun hy' ↦ hne ⟨fun _ ↦ hy', fun _ ↦ hx⟩⟩
    · refine ⟨.not φ, hφ, by cases x <;> simpa [evalSum] using hx, ?_⟩
      cases y <;> simp only [evalSum, CountingFormula.eval_not, not_not] <;> tauto
  let form (y) := if hy : y ∈ diff then (hwit y hy).choose else ttFormula k
  let χ := conjList (ttFormula k) (diff.toList.map form)
  refine ⟨χ, fun i hi ↦ ?_, fun y ↦ ?_⟩
  · rw [freeVars_conjList _ _ (freeVars_ttFormula k)] at hi
    rcases hi with ⟨_, hψ, hmem⟩; rcases List.mem_map.mp hψ with ⟨y, hy, rfl⟩
    rw [Finset.mem_toList] at hy; simp only [form, hy, ↓reduceDIte] at hmem
    exact (hwit y hy).choose_spec.1 i hmem
  · have eval_conj (z) : evalSum G H k m hm z χ ↔ ∀ u ∈ diff, evalSum G H k m hm z (form u) := by
      cases z <;> simp only [evalSum, χ, eval_conjList, eval_ttFormula, true_and, List.mem_map,
        Finset.mem_toList] <;> exact ⟨fun h u hu ↦ h _ ⟨u, hu, rfl⟩,
          fun h _ ⟨u, hu, he⟩ ↦ he ▸ h u hu⟩
    rw [eval_conj y]; refine ⟨fun hall ↦ by_contra fun hnot ↦ ?_, fun hxy u hu ↦ ?_⟩
    · have hy : y ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hnot⟩
      exact (hwit y hy).choose_spec.2.2 (by simpa [form, hy] using hall y hy)
    · simp only [form, hu, ↓reduceDIte]
      exact (hxy _ (hwit u hu).choose_spec.1).mp (hwit u hu).choose_spec.2.1

private lemma card_filter_snoc {α : Type*} [Fintype α] {m : ℕ} (P : (Fin (m + 1) → α) → Prop)
    [DecidablePred P] (Q : (Fin m → α) → α → Prop) [∀ g, DecidablePred (Q g)]
    (hPQ : ∀ g v, P (Fin.snoc g v) ↔ Q g v) :
    (Finset.univ.filter P).card = ∑ g : Fin m → α, (Finset.univ.filter (Q g)).card := by
  classical
  have e₁ : {g' : Fin (m + 1) → α // P g'} ≃ {p : (Fin m → α) × α // Q p.1 p.2} :=
    ⟨fun ⟨g', hg'⟩ ↦ ⟨(finSnocEquiv m α).symm g',
        (hPQ _ _).mp (by simpa [finSnocEquiv, Fin.snoc_init_self] using hg')⟩,
      fun ⟨p, hp⟩ ↦ ⟨finSnocEquiv m α p, (hPQ p.1 p.2).mpr hp⟩,
      fun ⟨g', _⟩ ↦ Subtype.ext ((finSnocEquiv m α).apply_symm_apply g'),
      fun ⟨p, _⟩ ↦ Subtype.ext ((finSnocEquiv m α).symm_apply_apply p)⟩
  rw [← Fintype.card_subtype, Fintype.card_congr e₁, Fintype.card_subtype]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]

private lemma sum_eq_of_cSum_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [Nonempty V] [Nonempty W]
    {k m : ℕ} (hm : m ≤ k + 1) (fV : (Fin m → V) → ℕ) (fW : (Fin m → W) → ℕ)
    (hcard : ∀ x : (Fin m → V) ⊕ (Fin m → W),
      let _ := Classical.propDecidable
      (Finset.univ.filter fun g : Fin m → V ↦ SameCSum G H k m hm x (.inl g)).card =
        (Finset.univ.filter fun h : Fin m → W ↦ SameCSum G H k m hm x (.inr h)).card)
    (hcongr : ∀ x y : (Fin m → V) ⊕ (Fin m → W),
      SameCSum G H k m hm x y → Sum.elim fV fW x = Sum.elim fV fW y) :
    ∑ g : Fin m → V, fV g = ∑ h : Fin m → W, fW h := by
  classical
  let clsOf (x : (Fin m → V) ⊕ (Fin m → W)) := Finset.univ.filter (SameCSum G H k m hm x)
  let classes := (Finset.univ : Finset ((Fin m → V) ⊕ (Fin m → W))).image clsOf
  have hcls_eq (x y) : clsOf x = clsOf y ↔ SameCSum G H k m hm x y :=
    ⟨fun heq ↦ ((Finset.mem_filter.mp (heq ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_univ y, sameCSum_refl y⟩ : y ∈ clsOf x)).2),
      fun hxy ↦ Finset.ext fun z ↦ by
        simp only [clsOf, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨sameCSum_trans (sameCSum_symm hxy), sameCSum_trans hxy⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := classes)
      (g := fun g ↦ clsOf (.inl g)) (fun g _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)),
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := classes)
      (g := fun h ↦ clsOf (.inr h)) (fun h _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun C hC ↦ ?_; rcases Finset.mem_image.mp hC with ⟨rep, -, rfl⟩
  have hL : ∑ g ∈ Finset.univ.filter (fun g ↦ clsOf (.inl g) = clsOf rep), fV g =
      (Finset.univ.filter fun g ↦ SameCSum G H k m hm rep (.inl g)).card * Sum.elim fV fW rep := by
    rw [Finset.filter_congr fun g _ ↦ (hcls_eq (.inl g) rep).trans ⟨sameCSum_symm, sameCSum_symm⟩,
      ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun g hg ↦
      hcongr (.inl g) rep (sameCSum_symm (Finset.mem_filter.mp hg).2)
  have hR : ∑ h ∈ Finset.univ.filter (fun h ↦ clsOf (.inr h) = clsOf rep), fW h =
      (Finset.univ.filter fun h ↦ SameCSum G H k m hm rep (.inr h)).card * Sum.elim fV fW rep := by
    rw [Finset.filter_congr fun h _ ↦ (hcls_eq (.inr h) rep).trans ⟨sameCSum_symm, sameCSum_symm⟩,
      ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun h hh ↦
      hcongr (.inr h) rep (sameCSum_symm (Finset.mem_filter.mp hh).2)
  rw [hL, hR]; convert congrArg (· * Sum.elim fV fW rep) (hcard rep)

private lemma sameCSum_zero {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} [Nonempty V] [Nonempty W] {k : ℕ}
    (hC : CountingEquiv (k + 1) G H) (x y : (Fin 0 → V) ⊕ (Fin 0 → W)) :
    SameCSum G H k 0 (Nat.zero_le _) x y := by
  have h0 : SameCSum G H k 0 (Nat.zero_le _) (.inl Fin.elim0) (.inr Fin.elim0) := fun φ hφ ↦ by
    have hs : φ.IsSentence := CountingFormula.isSentence_iff.mpr
      (Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by have := hφ i hi; omega)
    have heq := hC φ hs; simp only [evalSum]
    exact ⟨fun hG ↦ (hs.eval_const (heq.mp ⟨_, hG⟩).choose _).mp (heq.mp ⟨_, hG⟩).choose_spec,
      fun hH ↦ (hs.eval_const (heq.mpr ⟨_, hH⟩).choose _).mp (heq.mpr ⟨_, hH⟩).choose_spec⟩
  rcases x with _ | _ <;> rcases y with _ | _ <;> simp only [Subsingleton.elim _ Fin.elim0]
  exacts [sameCSum_refl _, h0, sameCSum_symm h0, sameCSum_refl _]

private noncomputable def cSumExtCard {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [Nonempty V] [Nonempty W] {k m : ℕ}
    (hm : m + 1 ≤ k + 1) (χ : CountingFormula (k + 1)) : (Fin m → V) ⊕ (Fin m → W) → ℕ
  | .inl g => let _ := Classical.propDecidable
    (Finset.univ.filter fun v : V ↦
      χ.Eval G (padTuple hm (Classical.arbitrary V) (Fin.snoc g v))).card
  | .inr h => let _ := Classical.propDecidable
    (Finset.univ.filter fun w : W ↦
      χ.Eval H (padTuple hm (Classical.arbitrary W) (Fin.snoc h w))).card

private lemma cSum_snoc_deg_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [Nonempty V] [Nonempty W] {k m : ℕ}
    (hm : m + 1 ≤ k + 1) (χ : CountingFormula (k + 1)) (hχ_free : ∀ i ∈ χ.freeVars, i.1 < m + 1)
    {x y : (Fin m → V) ⊕ (Fin m → W)} (hxy : SameCSum G H k m (Nat.le_of_succ_le hm) x y) :
    cSumExtCard G H hm χ x = cSumExtCard G H hm χ y := by
  classical
  let n := cSumExtCard G H hm χ x; let ψ := exactCount n ⟨m, hm⟩ χ
  have hψ_free : ∀ i ∈ ψ.freeVars, i.1 < m := fun i hi ↦ by
    rw [mem_freeVars_exactCount] at hi
    have := hχ_free i hi.2; have : i.1 ≠ m := fun h ↦ hi.1 (Fin.ext h); omega
  have hev (z) : evalSum G H k m (Nat.le_of_succ_le hm) z ψ ↔ cSumExtCard G H hm χ z = n := by
    cases z <;> simp only [ψ, evalSum, eval_exactCount, padTuple_snoc_eq_update, cSumExtCard]
  exact ((hev y).mp ((hxy ψ hψ_free).mp ((hev x).mpr rfl))).symm

private lemma countingEquiv_card_cSum_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} [Nonempty V] [Nonempty W]
    {k : ℕ} (hC : CountingEquiv (k + 1) G H) :
    ∀ {m : ℕ} (hm : m ≤ k + 1) (x : (Fin m → V) ⊕ (Fin m → W)),
      let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite W; let _ := Classical.propDecidable
      (Finset.univ.filter fun g : Fin m → V ↦ SameCSum G H k m hm x (.inl g)).card =
        (Finset.univ.filter fun h : Fin m → W ↦ SameCSum G H k m hm x (.inr h)).card := by
  classical
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
  intro m; induction m with
  | zero =>
    intro hm x; simp [Finset.filter_true_of_mem fun g _ ↦ sameCSum_zero hC x (.inl g),
      Finset.filter_true_of_mem fun h _ ↦ sameCSum_zero hC x (.inr h)]
  | succ m ih =>
    intro hm x'; have hm' : m ≤ k + 1 := Nat.le_of_succ_le hm
    obtain ⟨χ, hχ_free, hχ_eval⟩ := exists_charCSum G H k (m + 1) hm x'
    have hL := card_filter_snoc (fun g' : Fin (m + 1) → V ↦ SameCSum G H k (m + 1) hm x' (.inl g'))
      _ (fun g v ↦ (hχ_eval (.inl (Fin.snoc g v))).symm)
    have hR := card_filter_snoc (fun h' : Fin (m + 1) → W ↦ SameCSum G H k (m + 1) hm x' (.inr h'))
      _ (fun h w ↦ (hχ_eval (.inr (Fin.snoc h w))).symm)
    have hsum : ∑ g : Fin m → V, cSumExtCard G H hm χ (.inl g) =
        ∑ h : Fin m → W, cSumExtCard G H hm χ (.inr h) :=
      sum_eq_of_cSum_congr hm' _ _ (ih hm') fun x y hxy ↦ by
        cases x <;> cases y <;> exact cSum_snoc_deg_eq hm χ hχ_free hxy
    dsimp only [cSumExtCard] at hsum; convert hL.trans (hsum.trans hR.symm)

private def wlSum {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k r : ℕ) : (Fin k → V) ⊕ (Fin k → W) → WLColor k r
  | .inl g => wlColor G k r g | .inr h => wlColor H k r h

private def stepItemSum {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] (k r : ℕ) :
    (Fin (k + 1) → V) ⊕ (Fin (k + 1) → W) →
      Matrix (Fin (k + 1)) (Fin (k + 1)) (Bool × Bool) × (Fin k → WLColor k r)
  | .inl g' =>
    (relMat G g', fun j ↦ wlColor G k r (Function.update (Fin.init g') j (g' (Fin.last k))))
  | .inr h' =>
    (relMat H h', fun j ↦ wlColor H k r (Function.update (Fin.init h') j (h' (Fin.last k))))

private lemma fin_init_comp_swap {k : ℕ} {α : Type*} (u : Fin (k + 1) → α) (j : Fin k) :
    Fin.init (u ∘ Equiv.swap j.castSucc (Fin.last k)) =
      Function.update (Fin.init u) j (u (Fin.last k)) := by
  funext m; by_cases hm : m = j
  · subst hm; simp [Fin.init]
  · simp [Fin.init, Function.update, hm, Equiv.swap_apply_of_ne_of_ne
      ((Fin.castSucc_injective k).ne hm) (Fin.castSucc_ne_last m)]

private lemma sameCSum_implies_wlSum_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [Nonempty V] [Nonempty W] {k : ℕ} :
    ∀ r : ℕ, ∀ {x y : (Fin k → V) ⊕ (Fin k → W)},
      SameCSum G H k k (Nat.le_succ k) x y → wlSum G H k r x = wlSum G H k r y := by
  classical
  intro r; induction r with
  | zero =>
    intro x y hxy; have hm := sameCSum_relMat (Nat.le_succ k) hxy; cases x <;> cases y <;> exact hm
  | succ r ih =>
    intro x y hxy
    have hitem {z₁ z₂ : (Fin (k + 1) → V) ⊕ (Fin (k + 1) → W)}
        (hz : SameCSum G H k (k + 1) le_rfl z₁ z₂) :
        stepItemSum G H k r z₁ = stepItemSum G H k r z₂ := by
      have hmat : (stepItemSum G H k r z₁).1 = (stepItemSum G H k r z₂).1 := by
        have hm := sameCSum_relMat le_rfl hz
        cases z₁ <;> cases z₂ <;> simpa only [stepItemSum, Sum.elim_inl, Sum.elim_inr] using hm
      refine Prod.ext hmat (funext fun j ↦ ?_)
      let σ := Equiv.swap j.castSucc (Fin.last k)
      have hsub := ih (sameCSum_snoc_restrict le_rfl ((sameCSum_comp_perm le_rfl σ z₁ z₂).mpr hz))
      cases z₁ <;> cases z₂ <;> simpa [stepItemSum, wlSum, σ, fin_init_comp_swap] using hsub
    have hbag_cnt (item) : (wlSum G H k (r + 1) x).2.count item =
        (wlSum G H k (r + 1) y).2.count item := by
      let S := Finset.univ.filter fun z : (Fin (k + 1) → V) ⊕ (Fin (k + 1) → W) ↦
        stepItemSum G H k r z = item
      let Φ := disjList k (S.toList.map fun z ↦ (exists_charCSum G H k (k + 1) le_rfl z).choose)
      have hΦ_eval (w : (Fin (k + 1) → V) ⊕ (Fin (k + 1) → W)) :
          evalSum G H k (k + 1) le_rfl w Φ ↔ stepItemSum G H k r w = item := by
        have hev : evalSum G H k (k + 1) le_rfl w Φ ↔ ∃ z ∈ S, evalSum G H k (k + 1) le_rfl w
            (exists_charCSum G H k (k + 1) le_rfl z).choose := by
          cases w <;> simp only [evalSum, Φ, eval_disjList, List.mem_map, Finset.mem_toList] <;>
            exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hze⟩ ↦ ⟨z, hz, hze⟩,
              fun ⟨z, hz, hze⟩ ↦ ⟨_, ⟨z, hz, rfl⟩, hze⟩⟩
        rw [hev]; refine ⟨fun ⟨z, hz, hze⟩ ↦ (hitem ((exists_charCSum G H k (k + 1)
            le_rfl z).choose_spec.2 w |>.mp hze)).symm.trans (Finset.mem_filter.mp hz).2,
          fun hw ↦ ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩,
            (exists_charCSum G H k (k + 1) le_rfl w).choose_spec.2 w |>.mpr (sameCSum_refl w)⟩⟩
      have hcount_wl : ∀ z : (Fin k → V) ⊕ (Fin k → W),
          (wlSum G H k (r + 1) z).2.count item = cSumExtCard G H le_rfl Φ z := by
        rintro (g | h) <;>
        · simp only [wlSum, wlColor_succ, count_map_univ, cSumExtCard]
          refine congrArg Finset.card (Finset.ext fun u ↦ ?_)
          first
          | have h1 := hΦ_eval (.inl (Fin.snoc g u))
          | have h1 := hΦ_eval (.inr (Fin.snoc h u))
          simp only [evalSum, padTuple_le_self, stepItemSum, Fin.init_snoc, Fin.snoc_last] at h1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, padTuple_le_self]
          simpa [wlStepItem] using h1.symm
      rw [hcount_wl x, hcount_wl y]; exact cSum_snoc_deg_eq le_rfl Φ (fun i _ ↦ i.isLt) hxy
    exact Prod.ext (by cases x <;> cases y <;> exact ih hxy) (Multiset.ext.mpr hbag_cnt)

/-- `thm:sa` `(2) → (4)`: equivalence in $\mathsf{C}^t$ implies `(t - 1)`-WL
indistinguishability for all `t ≥ 1`. -/
theorem countingEquiv_implies_wlEquiv {t : ℕ} (ht : 1 ≤ t) {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hC : CountingEquiv t G H) : WLEquiv t G H := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableEq V := Classical.decEq V; let _ : DecidableEq W := Classical.decEq W
  let _ := Classical.decRel G.Adj; let _ := Classical.decRel H.Adj
  intro r; rw [wlEquivAt_def]; dsimp only; rw [show (k + 1) - 1 = k by omega]
  by_cases hne : IsEmpty V
  · have hneW : IsEmpty W := not_nonempty_iff.mp fun hw ↦
      (not_nonempty_iff.mpr hne) ((hC.nonempty_iff ht).mpr hw)
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : wlColor G 0 r Fin.elim0 = wlColor H 0 r Fin.elim0 := by
        induction r with
        | zero => exact Matrix.ext fun i _ ↦ Fin.elim0 i
        | succ r ih => exact Prod.ext ih (by simp [wlColor_succ, Finset.univ_eq_empty])
      have hU1 : (Finset.univ : Finset (Fin 0 → V)).val = {Fin.elim0} := congrArg Finset.val <|
        Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun _ _ ↦ Subsingleton.elim _ _⟩
      have hU2 : (Finset.univ : Finset (Fin 0 → W)).val = {Fin.elim0} := congrArg Finset.val <|
        Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun _ _ ↦ Subsingleton.elim _ _⟩
      rw [hU1, hU2, Multiset.map_singleton, Multiset.map_singleton, h0]
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have : IsEmpty (Fin k → V) := ⟨fun g ↦ hne.false (g ⟨0, hk_pos⟩)⟩
      have : IsEmpty (Fin k → W) := ⟨fun h ↦ hneW.false (h ⟨0, hk_pos⟩)⟩
      simp [Finset.univ_eq_empty]
  · have hV : Nonempty V := not_isEmpty_iff.mp hne
    have hW : Nonempty W := (hC.nonempty_iff ht).mp hV
    refine Multiset.ext.mpr fun c ↦ ?_; rw [count_map_univ, count_map_univ]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact sum_eq_of_cSum_congr (Nat.le_succ k) _ _ (countingEquiv_card_cSum_eq hC (Nat.le_succ k))
      fun x y hxy ↦ by
        have heq := sameCSum_implies_wlSum_eq r hxy
        cases x <;> cases y <;> simp only [Sum.elim_inl, Sum.elim_inr, wlSum] at heq ⊢ <;>
          simp [heq]

/-- `thm:sa` `(2) ↔ (4)`: equivalence in $\mathsf{C}^t$ and `(t - 1)`-WL indistinguishability
coincide for all `t ≥ 1`. -/
theorem wlEquiv_iff_countingEquiv {t : ℕ} (ht : 1 ≤ t) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    WLEquiv t G H ↔ CountingEquiv t G H :=
  ⟨wlEquiv_implies_countingEquiv ht, countingEquiv_implies_wlEquiv ht⟩

end CountingToWL

section WLToSheraliAdams

private def existsEqAt {t : ℕ} (i j : Fin t) (φ : CountingFormula t) : CountingFormula t :=
  .count 1 i (.and (.eq i j) φ)
private lemma eval_existsEqAt {t : ℕ} {V : Type*} (G : SimpleGraph V) {i j : Fin t}
    (hij : i ≠ j) (φ : CountingFormula t) (a : Fin t → V) :
    (existsEqAt i j φ).Eval G a ↔ φ.Eval G (Function.update a i (a j)) := by
  simp only [existsEqAt, CountingFormula.eval_count, CountingFormula.eval_and,
    CountingFormula.eval_eq]
  refine ⟨fun ⟨s, hs1, hmem⟩ ↦ ?_, fun hφ ↦ ⟨{a j}, Finset.card_singleton _, fun v hv ↦ ?_⟩⟩
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hs1
    have hv := hmem v (Finset.mem_singleton_self v)
    simp only [Function.update_self, Function.update_of_ne hij.symm] at hv; exact hv.1 ▸ hv.2
  · rw [Finset.mem_singleton.mp hv]; simp [Function.update_of_ne hij.symm, hφ]

private lemma sameCSum_snoc_self_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Nonempty V] [Nonempty W] {k m : ℕ} (hm : m + 1 ≤ k + 1) (i₀ : Fin m)
    (x y : (Fin m → V) ⊕ (Fin m → W)) :
    SameCSum G H k (m + 1) hm
        (Sum.map (fun g ↦ Fin.snoc g (g i₀)) (fun h ↦ Fin.snoc h (h i₀)) x)
        (Sum.map (fun g ↦ Fin.snoc g (g i₀)) (fun h ↦ Fin.snoc h (h i₀)) y) ↔
      SameCSum G H k m (Nat.le_of_succ_le hm) x y := by
  refine ⟨fun hxy ↦ ?_, fun hxy φ hφ ↦ ?_⟩
  · have hres := sameCSum_snoc_restrict hm hxy
    cases x <;> cases y <;> simpa [Sum.map_map, Function.comp_def] using hres
  · let iM : Fin (k + 1) := ⟨m, hm⟩; let j0 : Fin (k + 1) := ⟨i₀.1, by omega⟩
    have hij : iM ≠ j0 := fun h ↦ absurd (congrArg Fin.val h).symm i₀.isLt.ne
    let ψ := existsEqAt iM j0 φ
    have hψ_free : ∀ i ∈ ψ.freeVars, i.1 < m := fun i hi ↦ by
      simp only [ψ, existsEqAt, CountingFormula.freeVars_count, CountingFormula.freeVars_and,
        CountingFormula.freeVars_eq, Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hi
      rcases hi with ⟨hne, (rfl | rfl) | hmem⟩
      exacts [absurd rfl hne, i₀.isLt,
        by have := hφ i hmem; have : i.1 ≠ m := fun h ↦ hne (Fin.ext h); omega]
    have hev (z : (Fin m → V) ⊕ (Fin m → W)) : evalSum G H k (m + 1) hm
        (Sum.map (fun g ↦ Fin.snoc g (g i₀)) (fun h ↦ Fin.snoc h (h i₀)) z) φ ↔
        evalSum G H k m (Nat.le_of_succ_le hm) z ψ := by
      cases z <;> simp only [Sum.map_inl, Sum.map_inr, evalSum, ψ, eval_existsEqAt G hij,
        eval_existsEqAt H hij, padTuple_snoc_eq_update hm, padTuple, iM, j0, i₀.isLt,
        ↓reduceDIte, Fin.eta]
    exact (hev x).trans ((hxy ψ hψ_free).trans (hev y).symm)

private noncomputable def saClassCardV {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) [Nonempty V] [Nonempty W]
    (k : ℕ) {m : ℕ} (hm : m ≤ k + 1) (x : (Fin m → V) ⊕ (Fin m → W)) : ℕ :=
  let _ := Classical.propDecidable
  (Finset.univ.filter fun g : Fin m → V ↦ SameCSum G H k m hm x (.inl g)).card
private noncomputable def saWeight {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) [Nonempty V] [Nonempty W]
    (k : ℕ) {m : ℕ} (hm : m ≤ k + 1) (g : Fin m → V) (h : Fin m → W) : ℝ :=
  let _ := Classical.propDecidable
  if SameCSum G H k m hm (.inl g) (.inr h) then (saClassCardV G H k hm (.inl g) : ℝ)⁻¹ else 0
private lemma sameCSum_swap {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Nonempty V] [Nonempty W] {k m : ℕ} {hm : m ≤ k + 1} (x y : (Fin m → V) ⊕ (Fin m → W)) :
    SameCSum H G k m hm (Sum.swap x) (Sum.swap y) ↔ SameCSum G H k m hm x y :=
  forall₂_congr fun _ _ ↦ by cases x <;> cases y <;> rfl

private lemma saWeight_symm {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [Nonempty V] [Nonempty W]
    {k m : ℕ} (hC : CountingEquiv (k + 1) G H) (hm : m ≤ k + 1) (g : Fin m → V) (h : Fin m → W) :
    saWeight H G k hm h g = saWeight G H k hm g h := by
  classical
  have hiff : SameCSum H G k m hm (.inl h) (.inr g) ↔ SameCSum G H k m hm (.inl g) (.inr h) :=
    (sameCSum_swap (.inr h) (.inl g)).trans ⟨sameCSum_symm, sameCSum_symm⟩
  by_cases hgh : SameCSum G H k m hm (.inl g) (.inr h)
  · have hEq : saClassCardV H G k hm (.inl h) = saClassCardV G H k hm (.inl g) := by
      rw [show saClassCardV H G k hm (.inl h) = (Finset.univ.filter fun h' : Fin m → W ↦
          SameCSum G H k m hm (.inl g) (.inr h')).card from
        congrArg Finset.card (Finset.ext fun h' ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (sameCSum_swap (.inr h) (.inr h')).trans
            ⟨sameCSum_trans hgh, sameCSum_trans (sameCSum_symm hgh)⟩)]
      dsimp only [saClassCardV]; convert (countingEquiv_card_cSum_eq hC hm (.inl g)).symm
    simp [saWeight, hgh, hiff.mpr hgh, hEq]
  · simp [saWeight, hgh, mt hiff.mp hgh]

private lemma saWeight_eq_of_equiv {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) [Nonempty V] [Nonempty W]
    (k : ℕ) {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ k + 1) (hm₂ : m₂ ≤ k + 1) (e : Fin m₁ ≃ Fin m₂)
    (g : Fin m₂ → V) (h : Fin m₂ → W) :
    saWeight G H k hm₁ (g ∘ e) (h ∘ e) = saWeight G H k hm₂ g h := by
  classical
  have hmeq : m₁ = m₂ := by simpa using Fintype.card_congr e
  subst hmeq; cases Subsingleton.elim hm₁ hm₂
  have hiff := sameCSum_comp_perm (G := G) (H := H) hm₁ e (.inl g) (.inr h)
  have hcard : saClassCardV G H k hm₁ (.inl (g ∘ e)) = saClassCardV G H k hm₁ (.inl g) := by
    refine Finset.card_nbij' (· ∘ e.symm) (· ∘ e) (fun g' hg' ↦ ?_) (fun g' hg' ↦ ?_)
      (fun u _ ↦ by ext i; simp) (fun u _ ↦ by ext i; simp) <;>
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hg' ⊢
    · simpa [Sum.map_inl, Function.comp_assoc] using
        (sameCSum_comp_perm (G := G) (H := H) hm₁ e.symm (.inl (g ∘ e)) (.inl g')).mpr hg'
    · exact (sameCSum_comp_perm (G := G) (H := H) hm₁ e (.inl g) (.inl g')).mpr hg'
  by_cases h1 : SameCSum G H k m₁ hm₁ (.inl (g ∘ e)) (.inr (h ∘ e))
  · simp only [saWeight, h1, hiff.mp h1, ↓reduceIte, hcard]
  · simp [saWeight, h1, mt hiff.mpr h1]

private lemma saWeight_snoc_self {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) [Nonempty V] [Nonempty W]
    (k : ℕ) {m : ℕ} (hm : m + 1 ≤ k + 1) (i₀ : Fin m) (g : Fin m → V) (h : Fin m → W) :
    saWeight G H k hm (Fin.snoc g (g i₀)) (Fin.snoc h (h i₀)) =
      saWeight G H k (Nat.le_of_succ_le hm) g h := by
  classical
  have hiff := sameCSum_snoc_self_iff (G := G) (H := H) hm i₀ (.inl g) (.inr h)
  have hcard : saClassCardV G H k hm (.inl (Fin.snoc g (g i₀))) =
      saClassCardV G H k (Nat.le_of_succ_le hm) (.inl g) := by
    refine Finset.card_nbij' (Fin.init : (Fin (m + 1) → V) → Fin m → V)
      (fun g' : Fin m → V ↦ Fin.snoc g' (g' i₀))
      (fun g'' hg'' ↦ ?_) (fun g' hg' ↦ ?_) (fun g'' hg'' ↦ ?_) (fun g' _ ↦ Fin.init_snoc _ _)
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hg'' ⊢
      simpa using sameCSum_snoc_restrict hm hg''
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hg' ⊢
      exact (sameCSum_snoc_self_iff hm i₀ (.inl g) (.inl g')).mpr hg'
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hg''
      have hi_lt : i₀.1 < m + 1 := Nat.lt_succ_of_lt i₀.isLt
      have heq_f := hg'' (.eq ⟨m, hm⟩ ⟨i₀.1, lt_of_lt_of_le hi_lt hm⟩) fun a ha ↦ by
        simp only [CountingFormula.freeVars_eq, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> simp [hi_lt]
      simp only [evalSum, CountingFormula.eval_eq, padTuple, Nat.lt_succ_self, ↓reduceDIte,
        hi_lt] at heq_f
      have hlast : g'' (Fin.last m) = Fin.init g'' i₀ := by
        rw [show Fin.last m = ⟨m, Nat.lt_succ_self m⟩ from rfl,
          show Fin.init g'' i₀ = g'' ⟨i₀.1, hi_lt⟩ from rfl, ← heq_f]
        change Fin.snoc (α := fun _ ↦ V) g (g i₀) (Fin.last m) =
          Fin.snoc (α := fun _ ↦ V) g (g i₀) i₀.castSucc
        simp
      dsimp only; rw [← hlast]; exact Fin.snoc_init_self g''
  by_cases h1 : SameCSum G H k (m + 1) hm (.inl (Fin.snoc g (g i₀))) (.inr (Fin.snoc h (h i₀)))
  · simp only [saWeight, h1, hiff.mp h1, ↓reduceIte, hcard]
  · simp [saWeight, h1, mt hiff.mpr h1]

private lemma saWeight_rowSum {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [Nonempty V] [Nonempty W] (k : ℕ) {m : ℕ}
    (hm : m + 1 ≤ k + 1) (g : Fin m → V) (h : Fin m → W) (v : V) :
    ∑ w : W, saWeight G H k hm (Fin.snoc g v) (Fin.snoc h w) =
      saWeight G H k (Nat.le_of_succ_le hm) g h := by
  classical
  by_cases hgh : SameCSum G H k m (Nat.le_of_succ_le hm) (.inl g) (.inr h)
  · obtain ⟨χ, hχ_free, hχ_eval⟩ := exists_charCSum G H k (m + 1) hm (.inl (Fin.snoc g v))
    let Am := Finset.univ.filter fun g' : Fin m → V ↦
      SameCSum G H k m (Nat.le_of_succ_le hm) (.inl g) (.inl g')
    let Am1 := Finset.univ.filter fun g'' : Fin (m + 1) → V ↦
      SameCSum G H k (m + 1) hm (.inl (Fin.snoc g v)) (.inl g'')
    let Bw := Finset.univ.filter fun w : W ↦
      SameCSum G H k (m + 1) hm (.inl (Fin.snoc g v)) (.inr (Fin.snoc h w))
    let degV (g' : Fin m → V) : ℕ := cSumExtCard G H hm χ (.inl g')
    have hAm1 : Am1.card = ∑ g' : Fin m → V, degV g' :=
      (card_filter_snoc _ _ fun g' v' ↦ (hχ_eval (.inl (Fin.snoc g' v'))).symm).trans
        (Finset.sum_congr rfl fun _ _ ↦ congrArg Finset.card (Finset.ext fun _ ↦ by simp; rfl))
    have hAm_sum : ∑ g' ∈ Am, degV g' = Am.card * degV g := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun g' hg' ↦
        (cSum_snoc_deg_eq hm χ hχ_free (Finset.mem_filter.mp hg').2).symm
    have hAm_zero : ∑ g' ∈ Finset.univ.filter (· ∉ Am), degV g' = 0 :=
      Finset.sum_eq_zero fun g' hg' ↦ Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun v' _ hv' ↦ (Finset.mem_filter.mp hg').2 <| Finset.mem_filter.mpr
          ⟨Finset.mem_univ g', by
            simpa using sameCSum_snoc_restrict hm ((hχ_eval (.inl (Fin.snoc g' v'))).mp hv')⟩)
    have hAm1_prod : Am1.card = Am.card * degV g := by
      rw [hAm1, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· ∈ Am)),
        Finset.filter_mem_eq_inter, Finset.univ_inter, hAm_sum, hAm_zero, add_zero]
    have hBw_eq : Bw.card = degV g := (congrArg Finset.card <| Finset.ext fun w ↦ by
      simp only [Bw, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hχ_eval (.inr (Fin.snoc h w))).symm).trans
      (cSum_snoc_deg_eq hm χ hχ_free hgh).symm
    have hpos_deg : 0 < degV g := by
      have hpos1 : 0 < Am1.card := Finset.card_pos.mpr
        ⟨Fin.snoc g v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sameCSum_refl _⟩⟩
      rw [hAm1_prod] at hpos1; exact Nat.pos_of_mul_pos_left hpos1
    have hAm1_c : saClassCardV G H k hm (.inl (Fin.snoc g v)) = Am1.card :=
      congrArg Finset.card (Finset.ext fun _ ↦ by simp [Am1])
    have hAm_c : saClassCardV G H k (Nat.le_of_succ_le hm) (.inl g) = Am.card :=
      congrArg Finset.card (Finset.ext fun _ ↦ by simp [Am])
    have hsumBw : ∑ w ∈ Bw, saWeight G H k hm (Fin.snoc g v) (Fin.snoc h w) =
        ∑ _w ∈ Bw, (Am1.card : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun w hw ↦ by simp [saWeight, (Finset.mem_filter.mp hw).2, hAm1_c]
    rw [← Finset.sum_subset (Finset.subset_univ Bw) (fun w _ hw ↦ by
      simp only [Bw, Finset.mem_filter, Finset.mem_univ, true_and] at hw; simp [saWeight, hw]),
      hsumBw]
    simp only [Finset.sum_const, nsmul_eq_mul, hAm1_prod, hBw_eq, Nat.cast_mul]
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos_deg.ne'), mul_one]
    simp [saWeight, hgh, hAm_c]
  · rw [Finset.sum_eq_zero fun w _ ↦ by
      simp only [saWeight]; split_ifs with h1
      exacts [absurd (by simpa using sameCSum_snoc_restrict hm h1) hgh, rfl]]
    simp [saWeight, hgh]

private lemma saWeight_colSum {V W : Type*} [Fintype V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} [Nonempty V] [Nonempty W] (k : ℕ) {m : ℕ}
    (hC : CountingEquiv (k + 1) G H) (hm : m + 1 ≤ k + 1)
    (g : Fin m → V) (h : Fin m → W) (w : W) :
    ∑ v : V, saWeight G H k hm (Fin.snoc g v) (Fin.snoc h w) =
      saWeight G H k (Nat.le_of_succ_le hm) g h := by
  let _ : Fintype W := Fintype.ofFinite W
  simp_rw [← saWeight_symm hC hm]
  rw [saWeight_rowSum k hm h g w, saWeight_symm hC (Nat.le_of_succ_le hm)]

/-- `thm:sa` `(4) → (1)`: `(t - 1)`-WL indistinguishability implies feasibility of the
level-`t` Sherali--Adams relaxation for all `t ≥ 1`. -/
theorem wlEquiv_implies_sheraliAdamsEquiv {t : ℕ} (ht : 1 ≤ t) {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hWL : WLEquiv t G H) : SheraliAdamsEquiv t G H := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [sheraliAdamsEquiv_def]; dsimp only
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableEq V := Classical.decEq V; let _ : DecidableEq W := Classical.decEq W
  let _ := Classical.decRel G.Adj; let _ := Classical.decRel H.Adj
  by_cases hne : IsEmpty V
  · have hneW : IsEmpty W := not_nonempty_iff.mp fun hw ↦
      (not_nonempty_iff.mpr hne) ((hWL.nonempty_iff ht).mpr hw)
    refine ⟨⟨fun I ↦ if I = ∅ then 1 else 0, fun I _ ↦ by split_ifs <;> norm_num,
      fun _ _ g ↦ hne.elim g, fun _ _ h ↦ hneW.elim h, fun I _ hnot ↦ ?_, rfl⟩⟩
    split_ifs with he
    exacts [absurd (he ▸ fun _ hp _ _ ↦ absurd hp (Finset.notMem_empty _)) hnot, rfl]
  · have hV : Nonempty V := not_isEmpty_iff.mp hne
    have hW : Nonempty W := (hWL.nonempty_iff ht).mp hV
    have hC : CountingEquiv (k + 1) G H := wlEquiv_implies_countingEquiv ht hWL
    let gOf (I : Finset (V × W)) : Fin I.card → V := fun i ↦ (I.equivFin.symm i).1.1
    let hOf (I : Finset (V × W)) : Fin I.card → W := fun i ↦ (I.equivFin.symm i).1.2
    let saVal (I : Finset (V × W)) : ℝ :=
      if hI : I.card ≤ k + 1 then saWeight G H k hI (gOf I) (hOf I) else 0
    have hsa_ins (I : Finset (V × W)) (hI : I.card ≤ k) (v : V) (w : W) :
        saVal (insert (v, w) I) =
          saWeight G H k (by omega) (Fin.snoc (gOf I) v) (Fin.snoc (hOf I) w) := by
      by_cases hmem : (v, w) ∈ I
      · rw [Finset.insert_eq_of_mem hmem]; let i₀ : Fin I.card := I.equivFin ⟨(v, w), hmem⟩
        simp only [saVal, (by omega : I.card ≤ k + 1), ↓reduceDIte]
        rw [show v = gOf I i₀ by simp [gOf, i₀], show w = hOf I i₀ by simp [hOf, i₀]]
        exact (saWeight_snoc_self G H k (by omega) i₀ (gOf I) (hOf I)).symm
      · let J := insert (v, w) I
        have hJ : J.card ≤ k + 1 := (Finset.card_insert_le _ _).trans (by omega)
        let e : Fin (I.card + 1) ≃ J :=
          { toFun := Fin.lastCases ⟨(v, w), Finset.mem_insert_self _ _⟩ fun j ↦
              ⟨(I.equivFin.symm j).1, Finset.mem_insert_of_mem (I.equivFin.symm j).2⟩
            invFun := fun p ↦ if hp : p.1 = (v, w) then Fin.last I.card
              else (I.equivFin ⟨p.1, (Finset.mem_insert.mp p.2).resolve_left hp⟩).castSucc
            left_inv := Fin.lastCases (by simp) fun j ↦ by
              simp [show (I.equivFin.symm j).1 ≠ (v, w) from fun hc ↦
                hmem (hc ▸ (I.equivFin.symm j).2)]
            right_inv := fun p ↦ by by_cases hp : p.1 = (v, w) <;> simp [hp, Subtype.ext_iff] }
        let τ : Fin J.card ≃ Fin (I.card + 1) := J.equivFin.symm.trans e.symm
        have hτ (i : Fin J.card) : (J.equivFin.symm i).1 =
            (Fin.snoc (α := fun _ ↦ V) (gOf I) v (τ i),
              Fin.snoc (α := fun _ ↦ W) (hOf I) w (τ i)) := by
          have h1 : (J.equivFin.symm i).1 = (e (τ i)).1 :=
            congrArg (·.1) (e.apply_symm_apply _).symm
          rw [h1]; generalize τ i = idx; induction idx using Fin.lastCases <;> simp [e, gOf, hOf]
        simp only [saVal, J, hJ, ↓reduceDIte]
        rw [show gOf J = Fin.snoc (gOf I) v ∘ τ from funext fun i ↦ congrArg Prod.fst (hτ i),
          show hOf J = Fin.snoc (hOf I) w ∘ τ from funext fun i ↦ congrArg Prod.snd (hτ i)]
        exact saWeight_eq_of_equiv G H k hJ (by omega) τ (Fin.snoc (gOf I) v) (Fin.snoc (hOf I) w)
    refine ⟨⟨saVal, fun I hI ↦ by simp only [saVal, hI, ↓reduceDIte, saWeight]; split_ifs <;>
      positivity, fun I hI v ↦ ?_, fun I hI w ↦ ?_, fun I hI hnot ↦ ?_, ?_⟩⟩
    · simp_rw [hsa_ins I (by omega) v]
      simpa [saVal, (by omega : I.card ≤ k + 1)] using
        saWeight_rowSum k (by omega) (gOf I) (hOf I) v
    · simp_rw [fun v ↦ hsa_ins I (by omega) v w]
      simpa [saVal, (by omega : I.card ≤ k + 1)] using
        saWeight_colSum k hC (by omega) (gOf I) (hOf I) w
    · simp only [saVal, hI, ↓reduceDIte, saWeight]; split_ifs with hcs
      · refine absurd ?_ hnot
        rw [← show pairImage (gOf I) (hOf I) = I from Finset.ext fun p ↦ by
          simp only [pairImage, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (I.equivFin.symm i).2,
            fun hp ↦ ⟨I.equivFin ⟨p, hp⟩, by simp [gOf, hOf]⟩⟩]
        exact (isPartialIso_image_eq_iff_sameRelType G H (gOf I) (hOf I)).mpr
          (relMat_eq_relMat_iff.mp (sameCSum_relMat hI hcs))
      · rfl
    · have h0 : (∅ : Finset (V × W)).card ≤ k + 1 := by simp
      let e0 : Fin (∅ : Finset (V × W)).card ≃ Fin 0 := finCongr Finset.card_empty
      simp only [saVal, h0, ↓reduceDIte]
      rw [show gOf ∅ = Fin.elim0 ∘ e0 from funext fun i ↦ Fin.elim0 (e0 i),
        show hOf ∅ = Fin.elim0 ∘ e0 from funext fun i ↦ Fin.elim0 (e0 i),
        saWeight_eq_of_equiv G H k h0 (Nat.zero_le _) e0 Fin.elim0 Fin.elim0]
      have hcard0 : saClassCardV G H k (Nat.zero_le _) (.inl Fin.elim0) = 1 := by
        simp [saClassCardV, Finset.filter_true_of_mem fun g _ ↦ sameCSum_zero hC _ (.inl g)]
      simp [saWeight, sameCSum_zero hC (.inl Fin.elim0) (.inr Fin.elim0), hcard0]

end WLToSheraliAdams

section MainTheorem

/-- `thm:sa` `(1) ↔ (4)`: feasibility of the level-`t` Sherali--Adams relaxation is equivalent
to `(t - 1)`-WL indistinguishability for all `t ≥ 1`. -/
theorem sheraliAdamsEquiv_iff_wlEquiv {t : ℕ} (ht : 1 ≤ t) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    SheraliAdamsEquiv t G H ↔ WLEquiv t G H :=
  ⟨sheraliAdamsEquiv_implies_wlEquiv ht, wlEquiv_implies_sheraliAdamsEquiv ht⟩

/-- `thm:sa` `(1) ↔ (2)`: feasibility of the level-`t` Sherali--Adams relaxation is equivalent
to $\mathsf{C}^t$-equivalence for all `t ≥ 1`. -/
theorem sheraliAdamsEquiv_iff_countingEquiv {t : ℕ} (ht : 1 ≤ t) {V W : Type*}
    [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    SheraliAdamsEquiv t G H ↔ CountingEquiv t G H :=
  (sheraliAdamsEquiv_iff_wlEquiv ht G H).trans (wlEquiv_iff_countingEquiv ht G H)

/-- Theorem `thm:sa` `(1) ↔ (2) ↔ (4)`: for all `t ≥ 1`, level-`t` Sherali--Adams feasibility,
$\mathsf{C}^t$-equivalence, and `(t - 1)`-WL indistinguishability are equivalent. -/
theorem sheraliAdamsEquiv_wl_counting_tfae {t : ℕ} (ht : 1 ≤ t) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    List.TFAE [SheraliAdamsEquiv t G H, CountingEquiv t G H, WLEquiv t G H] := by
  tfae_have 1 → 3 := sheraliAdamsEquiv_implies_wlEquiv ht
  tfae_have 3 → 2 := wlEquiv_implies_countingEquiv ht
  tfae_have 2 → 3 := countingEquiv_implies_wlEquiv ht
  tfae_have 3 → 1 := wlEquiv_implies_sheraliAdamsEquiv ht
  tfae_finish

end MainTheorem

end Papers.arxiv_2302_10538
