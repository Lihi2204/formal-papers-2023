

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ross J. Kang, Matthieu Rosenfeld, "On
   Vizing's problem for triangle-free graphs", arXiv:2309.10876,
   https://arxiv.org/abs/2309.10876. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GallaiTree

import PaperLib.Combinatorics.SimpleGraph.AlonTarsi
import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.LocalLemma
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Asymmetric List Coloring of Bipartite Graphs

Formalization (under standard Lean axioms) of the bipartite list-coloring results from Ross J. Kang
and Matthieu
Rosenfeld, *On Vizing's problem for triangle-free graphs* (`arXiv:2309.10876`,
`vizingq.tex`, Section 3).

For a finite bipartite simple graph `G` with vertex partition `A ∪ B = Set.univ`
(`G.IsBipartiteWith A B`) and partwise maximum degree bounds `ΔA` on `A` and `ΔB` on `B`, this
module establishes:

1. **Asymmetric `(kA, kB)`-list assignments and choosability** (`IsBipartiteListAssignment`,
   `IsBipartiteChoosable`), with part-symmetry, equivalence to lower-bounded list sizes, and
   polymorphic palette transfer.
2. **Unconditional `(⌈ΔA / 2⌉ + 1, ⌈ΔB / 2⌉ + 1)`-choosability** via the Alon--Tarsi theorem
   (`IsBipartiteWith.isBipartiteChoosable_ceil_half_add_one`), with `(3, 3)`-choosability and
   non-`(2, 2)`-choosability of $K_{3,3}$.
3. **Alon--Cambie--Kang Lovász Local Lemma criteria**
   (`IsBipartiteWith.isBipartiteChoosable_of_ack_transversals`,
   `IsBipartiteWith.isBipartiteChoosable_of_ack_coupon`,
   `IsBipartiteWith.isBipartiteChoosable_of_ack_lll`), proved unconditionally from
   `Finset.exists_forall_not_of_asymmetricLLL` via uniform random colorings on `B`, an involution
   proof of negative correlation, and elementary AM--GM and exponential Jensen bounds.
4. **Exact Table 1 ceiling evaluations and asymmetric half-degree regimes** (`ackTableOne`,
   `ceil_ackTransversalBound_eq_ackTableOne`, `ackTableOne_le_153`,
   `ack_coupon_le_one_of_165_le_of_56_le`, `ack_transversals_of_two_le_of_le_55_of_153_le`,
   `IsBipartiteWith.isBipartiteChoosable_ceil_half_add_one_of_asym`), plus concrete witnesses on
   $K_{56,165}$ and $K_{153,55}$.

## Main declarations

- `SimpleGraph.IsBipartiteListAssignment`, `SimpleGraph.isBipartiteListAssignment_def`,
  `SimpleGraph.isBipartiteListAssignment_iff`, `SimpleGraph.IsBipartiteListAssignment.symm`,
  `SimpleGraph.IsBipartiteChoosable`, `SimpleGraph.isBipartiteChoosable_def`,
  `SimpleGraph.isBipartiteChoosable_iff`, `SimpleGraph.IsBipartiteChoosable.symm`,
  `SimpleGraph.isBipartiteChoosable_iff_forall_le_card`,
  `SimpleGraph.IsBipartiteChoosable.hasListColoring_of_le_card`.
- `SimpleGraph.IsBipartiteWith.isBipartiteChoosable_ceil_half_add_one`,
  `SimpleGraph.isBipartiteChoosable_completeBipartiteGraph_three_three`,
  `SimpleGraph.not_isBipartiteChoosable_completeBipartiteGraph_three_two`.
- `SimpleGraph.IsBipartiteWith.isBipartiteChoosable_of_ack_transversals`,
  `SimpleGraph.IsBipartiteWith.isBipartiteChoosable_of_ack_coupon`,
  `SimpleGraph.IsBipartiteWith.isBipartiteChoosable_of_ack_lll`.
- `SimpleGraph.ackTableOne`, `SimpleGraph.ackTableOne_def`,
  `SimpleGraph.ceil_ackTransversalBound_eq_ackTableOne`, `SimpleGraph.ackTableOne_le_153`,
  `SimpleGraph.ack_coupon_le_one_of_165_le_of_56_le`,
  `SimpleGraph.ack_transversals_of_two_le_of_le_55_of_153_le`,
  `SimpleGraph.IsBipartiteWith.isBipartiteChoosable_ceil_half_add_one_of_asym`,
  `SimpleGraph.isBipartiteChoosable_completeBipartiteGraph_56_165`,
  `SimpleGraph.isBipartiteChoosable_completeBipartiteGraph_153_55`.

## Source correspondence

Corresponds to `vizingq.tex` (`\label{sec:bipartite}`,
lines 243--499):
- `\label{thm:zdenekobs}` (lines 250--259): imported via
  `SimpleGraph.IsBipartite.hasListColoring_of_ceil_half_degree_add_one_le`, with $K_{3,3}$
  sharpness in `SimpleGraph.isBipartiteChoosable_completeBipartiteGraph_three_three` and
  `SimpleGraph.not_isBipartiteChoosable_completeBipartiteGraph_three_two`.
- Asymmetric `(k_A, k_B)`-choosability definitions (line 265):
  `SimpleGraph.IsBipartiteListAssignment`, `SimpleGraph.IsBipartiteChoosable`,
  `SimpleGraph.isBipartiteChoosable_iff_forall_le_card`,
  `SimpleGraph.IsBipartiteChoosable.hasListColoring_of_le_card`.
- `\label{mainBipConj}` (lines 267--270):
  `SimpleGraph.IsBipartiteWith.isBipartiteChoosable_ceil_half_add_one`.
- `\label{mainBip}`, `\label{itm:transversals}`, `\label{itm:coupon}` (lines 277--286):
  `SimpleGraph.IsBipartiteWith.isBipartiteChoosable_of_ack_transversals`,
  `SimpleGraph.IsBipartiteWith.isBipartiteChoosable_of_ack_coupon`,
  `SimpleGraph.IsBipartiteWith.isBipartiteChoosable_of_ack_lll`.
- `\label{thm:asym}`, `\label{itm:one}`, `\label{itm:other}`, `\label{interGoal}`
  (lines 291--344): `SimpleGraph.ack_coupon_le_one_of_165_le_of_56_le`,
  `SimpleGraph.ack_transversals_of_two_le_of_le_55_of_153_le`,
  `SimpleGraph.IsBipartiteWith.isBipartiteChoosable_ceil_half_add_one_of_asym`.
- `\label{table1}` (lines 349--491): `SimpleGraph.ackTableOne`,
  `SimpleGraph.ceil_ackTransversalBound_eq_ackTableOne`, `SimpleGraph.ackTableOne_le_153`.

-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2309_10876

open SimpleGraph

/-! ### 1. Asymmetric Bipartite List Assignments and Choosability -/

section Defs

variable {V α : Type*}

/-- A list assignment `L : V → Finset α` is an asymmetric `(kA, kB)`-list assignment with respect
to vertex sets `A, B ⊆ V` if `#(L v) = kA` for all `v ∈ A` and `#(L v) = kB` for all `v ∈ B`. -/
def IsBipartiteListAssignment (A B : Set V) (kA kB : ℕ) (L : V → Finset α) : Prop :=
  (∀ v ∈ A, #(L v) = kA) ∧ (∀ v ∈ B, #(L v) = kB)

lemma isBipartiteListAssignment_def (A B : Set V) (kA kB : ℕ) (L : V → Finset α) :
    IsBipartiteListAssignment A B kA kB L =
      ((∀ v ∈ A, #(L v) = kA) ∧ (∀ v ∈ B, #(L v) = kB)) := rfl

@[simp, grind =]
theorem isBipartiteListAssignment_iff {A B : Set V} {kA kB : ℕ} {L : V → Finset α} :
    IsBipartiteListAssignment A B kA kB L ↔
      (∀ v ∈ A, #(L v) = kA) ∧ (∀ v ∈ B, #(L v) = kB) := Iff.rfl

/-- Swapping the vertex parts `A` and `B` together with the list sizes `kA` and `kB` preserves
`IsBipartiteListAssignment`. -/
theorem IsBipartiteListAssignment.symm {A B : Set V} {kA kB : ℕ} {L : V → Finset α}
    (h : IsBipartiteListAssignment A B kA kB L) :
    IsBipartiteListAssignment B A kB kA L :=
  ⟨h.2, h.1⟩

/-- A simple graph `G` on `V` is `(kA, kB)`-choosable with respect to vertex sets `A, B ⊆ V` if
`G` admits a proper `L`-list coloring for every `ℕ`-valued `(kA, kB)`-list assignment `L`. -/
def IsBipartiteChoosable (G : SimpleGraph V) (A B : Set V) (kA kB : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, IsBipartiteListAssignment A B kA kB L → G.HasListColoring L

lemma isBipartiteChoosable_def (G : SimpleGraph V) (A B : Set V) (kA kB : ℕ) :
    IsBipartiteChoosable G A B kA kB =
      ∀ L : V → Finset ℕ, IsBipartiteListAssignment A B kA kB L → G.HasListColoring L := rfl

@[simp, grind =]
theorem isBipartiteChoosable_iff {G : SimpleGraph V} {A B : Set V} {kA kB : ℕ} :
    IsBipartiteChoosable G A B kA kB ↔
      ∀ L : V → Finset ℕ, IsBipartiteListAssignment A B kA kB L → G.HasListColoring L := Iff.rfl

/-- Part-symmetry of `(kA, kB)`-choosability: if `G` is `(kA, kB)`-choosable with respect to
`(A, B)`, then `G` is `(kB, kA)`-choosable with respect to `(B, A)`. -/
theorem IsBipartiteChoosable.symm {G : SimpleGraph V} {A B : Set V} {kA kB : ℕ}
    (h : IsBipartiteChoosable G A B kA kB) :
    IsBipartiteChoosable G B A kB kA :=
  fun L hL ↦ h L hL.symm

/-- For disjoint vertex sets `A` and `B`, `(kA, kB)`-choosability with exact list sizes is
equivalent to admitting a proper `L`-list coloring whenever `kA ≤ #(L v)` on `A` and
`kB ≤ #(L v)` on `B`. -/
theorem isBipartiteChoosable_iff_forall_le_card {G : SimpleGraph V} {A B : Set V} {kA kB : ℕ}
    (hdisj : Disjoint A B) :
    IsBipartiteChoosable G A B kA kB ↔
      ∀ L : V → Finset ℕ, (∀ v ∈ A, kA ≤ #(L v)) → (∀ v ∈ B, kB ≤ #(L v)) →
        G.HasListColoring L := by
  classical
  refine ⟨fun h L hLA hLB ↦ ?_, fun h L hL ↦
    h L (fun v hv ↦ (hL.1 v hv).ge) (fun v hv ↦ (hL.2 v hv).ge)⟩
  let L' : V → Finset ℕ := fun v ↦
    if hvA : v ∈ A then (Finset.exists_subset_card_eq (hLA v hvA)).choose
    else if hvB : v ∈ B then (Finset.exists_subset_card_eq (hLB v hvB)).choose
    else L v
  have hL'_sub : ∀ v : V, L' v ⊆ L v := fun v ↦ by
    dsimp only [L']; split_ifs with hvA hvB
    · exact (Finset.exists_subset_card_eq (hLA v hvA)).choose_spec.1
    · exact (Finset.exists_subset_card_eq (hLB v hvB)).choose_spec.1
    · exact Finset.Subset.rfl
  have hL'_assign : IsBipartiteListAssignment A B kA kB L' := by
    refine ⟨fun v hvA ↦ ?_, fun v hvB ↦ ?_⟩
    · simp only [L', hvA, ↓reduceDIte]
      exact (Finset.exists_subset_card_eq (hLA v hvA)).choose_spec.2
    · have hvA : v ∉ A := Set.disjoint_right.mp hdisj hvB
      simp only [L', hvA, hvB, ↓reduceDIte]
      exact (Finset.exists_subset_card_eq (hLB v hvB)).choose_spec.2
  obtain ⟨c, hc⟩ := hasListColoring_iff.mp (h L' hL'_assign)
  exact hasListColoring_iff.mpr ⟨c, fun v ↦ hL'_sub v (hc v)⟩

/-- Polymorphic palette transfer on a finite vertex type: if `G` is `(kA, kB)`-choosable on
disjoint vertex sets `A` and `B`, then `G` admits a proper `L`-list coloring for every list
assignment `L : V → Finset α` into any color type `α` satisfying `kA ≤ #(L v)` on `A` and
`kB ≤ #(L v)` on `B`. -/
theorem IsBipartiteChoosable.hasListColoring_of_le_card [Finite V] {G : SimpleGraph V}
    {A B : Set V} {kA kB : ℕ} (h : IsBipartiteChoosable G A B kA kB) (hdisj : Disjoint A B)
    {L : V → Finset α} (hLA : ∀ v ∈ A, kA ≤ #(L v)) (hLB : ∀ v ∈ B, kB ≤ #(L v)) :
    G.HasListColoring L := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let U : Finset α := Finset.univ.biUnion L
  let φ : U ↪ ℕ :=
    ⟨fun u ↦ (U.equivFin u).1, fun _ _ heq ↦ U.equivFin.injective (Fin.ext heq)⟩
  let Lsub : V → Finset U := fun v ↦
    (L v).attach.map ⟨fun x ↦ ⟨x.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, x.2⟩⟩,
      fun _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq)⟩
  let Lnat : V → Finset ℕ := fun v ↦ (Lsub v).map φ
  have hcard : ∀ v : V, #(Lnat v) = #(L v) := fun v ↦ by simp [Lnat, Lsub]
  obtain ⟨cnat, hcnat⟩ := hasListColoring_iff.mp
    ((isBipartiteChoosable_iff_forall_le_card hdisj).mp h Lnat
      (fun v hv ↦ (hLA v hv).trans_eq (hcard v).symm)
      (fun v hv ↦ (hLB v hv).trans_eq (hcard v).symm))
  let pick : ∀ v : V, {u : U // u ∈ Lsub v ∧ φ u = cnat v} := fun v ↦
    ⟨(Finset.mem_map.mp (hcnat v)).choose, (Finset.mem_map.mp (hcnat v)).choose_spec⟩
  refine hasListColoring_iff.mpr ⟨Coloring.mk (fun v ↦ (pick v).1.1) ?_, fun v ↦ ?_⟩
  · intro u v hadj heq
    exact cnat.valid hadj (by rw [← (pick u).2.2, ← (pick v).2.2, Subtype.ext heq])
  · change (pick v).1.1 ∈ L v
    obtain ⟨x, _, hx_eq⟩ := Finset.mem_map.mp (pick v).2.1
    have hval : x.1 = (pick v).1.1 := congrArg (fun u : U ↦ u.1) hx_eq
    exact hval ▸ x.2

private lemma IsBipartiteWith.hasListColoring_of_partChoices {G : SimpleGraph V}
    {A B : Set V} (hBip : G.IsBipartiteWith A B) (hcov : A ∪ B = Set.univ)
    {L : V → Finset ℕ} (ca : A → ℕ) (cb : B → ℕ)
    (hca : ∀ a : A, ca a ∈ L a.1) (hcb : ∀ b : B, cb b ∈ L b.1)
    (hne : ∀ (a : A) (b : B), G.Adj a.1 b.1 → ca a ≠ cb b) :
    G.HasListColoring L := by
  classical
  let col : V → ℕ := fun v ↦
    if hvA : v ∈ A then ca ⟨v, hvA⟩ else if hvB : v ∈ B then cb ⟨v, hvB⟩ else 0
  refine hasListColoring_iff.mpr ⟨Coloring.mk col ?_, fun v ↦ ?_⟩
  · intro u v hadj
    rcases hBip.mem_of_adj hadj with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
    · have hv_notA : v ∉ A := Set.disjoint_right.mp hBip.disjoint hvB
      simp only [col, huA, hv_notA, hvB, ↓reduceDIte]; exact hne ⟨u, huA⟩ ⟨v, hvB⟩ hadj
    · have hu_notA : u ∉ A := Set.disjoint_right.mp hBip.disjoint huB
      simp only [col, hu_notA, huB, hvA, ↓reduceDIte]; exact (hne ⟨v, hvA⟩ ⟨u, huB⟩ hadj.symm).symm
  · change col v ∈ L v
    rcases (hcov ▸ Set.mem_univ v : v ∈ A ∪ B) with hvA | hvB
    · simp only [col, hvA, ↓reduceDIte]; exact hca ⟨v, hvA⟩
    · have hv_notA : v ∉ A := Set.disjoint_right.mp hBip.disjoint hvB
      simp only [col, hv_notA, hvB, ↓reduceDIte]; exact hcb ⟨v, hvB⟩

private lemma card_partNeighbors_le_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Set V} [Fintype B] (u : V) [DecidablePred (fun v : B ↦ G.Adj u v.1)] :
    #(Finset.univ.filter fun v : B ↦ G.Adj u v.1) ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree u]
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun v hv ↦ (mem_neighborFinset G u v.1).mpr (Finset.mem_filter.mp hv).2)
    (fun _ _ _ _ heq ↦ Subtype.ext heq)

private lemma IsBipartiteWith.isBipartiteChoosable_of_lt_left [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B : Set V} {ΔA kA kB : ℕ}
    (hBip : G.IsBipartiteWith A B) (hcov : A ∪ B = Set.univ)
    (hdegA : ∀ v ∈ A, G.degree v ≤ ΔA) (hlt : ΔA < kA) (hkB : 0 < kB) :
    IsBipartiteChoosable G A B kA kB := by
  classical
  intro L hL
  have hcb_ex : ∀ b : B, (L b.1).Nonempty := fun b ↦
    Finset.card_pos.mp (by rw [hL.2 b.1 b.2]; exact hkB)
  let cb : B → ℕ := fun b ↦ (hcb_ex b).choose
  have hca_ex : ∀ u : A, ∃ x ∈ L u.1, ∀ v : B, G.Adj u.1 v.1 → x ≠ cb v := fun u ↦ by
    let nb : Finset B := Finset.univ.filter fun v : B ↦ G.Adj u.1 v.1
    have hused_lt : #(nb.image cb) < #(L u.1) :=
      Finset.card_image_le.trans_lt
        (((card_partNeighbors_le_degree u.1).trans (hdegA u.1 u.2)).trans_lt
          (hlt.trans_eq (hL.1 u.1 u.2).symm))
    obtain ⟨x, hxL, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
    exact ⟨x, hxL, fun v hadj heq ↦ hx_not
      (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hadj⟩, heq.symm⟩)⟩
  exact IsBipartiteWith.hasListColoring_of_partChoices hBip hcov (fun u ↦ (hca_ex u).choose) cb
    (fun u ↦ (hca_ex u).choose_spec.1) (fun b ↦ (hcb_ex b).choose_spec)
    (fun u v hadj ↦ (hca_ex u).choose_spec.2 v hadj)

end Defs

/-! ### 2. Half-Degree Asymmetric Choosability via Alon--Tarsi and $K_{3,3}$ Sharpness -/

section AlonTarsiCorollary

private lemma ceil_half_nat_eq (n : ℕ) : ⌈(n : ℝ) / 2⌉₊ = (n + 1) / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.ceil_eq_iff (by omega : (n + 1) / 2 ≠ 0)]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [show (2 * m + 1) / 2 = m by omega, Nat.cast_sub (by omega : 1 ≤ m)]
      push_cast; constructor <;> linarith
    · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, Nat.add_sub_cancel]
      push_cast; constructor <;> linarith

private lemma completeBipartiteGraph_degree_inl (m n : ℕ) [DecidableRel
    (completeBipartiteGraph (Fin m) (Fin n)).Adj] (i : Fin m) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (Sum.inl i) = n := by
  rw [← card_neighborFinset_eq_degree]
  have hnb : (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (Sum.inl i) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x; cases x <;> simp [mem_neighborFinset]
  rw [hnb, Finset.card_map, Finset.card_fin]

private lemma completeBipartiteGraph_degree_inr (m n : ℕ) [DecidableRel
    (completeBipartiteGraph (Fin m) (Fin n)).Adj] (j : Fin n) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (Sum.inr j) = m := by
  rw [← card_neighborFinset_eq_degree]
  have hnb : (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (Sum.inr j) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x; cases x <;> simp [mem_neighborFinset]
  rw [hnb, Finset.card_map, Finset.card_fin]

/-- Any finite bipartite graph `G` with bipartition `A ∪ B = Set.univ` and partwise maximum
degrees at most `ΔA` on `A` and `ΔB` on `B` is `(⌈ΔA / 2⌉ + 1, ⌈ΔB / 2⌉ + 1)`-choosable. -/
theorem IsBipartiteWith.isBipartiteChoosable_ceil_half_add_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Set V} {ΔA ΔB : ℕ}
    (hBip : G.IsBipartiteWith A B) (hcov : A ∪ B = Set.univ)
    (hdegA : ∀ v ∈ A, G.degree v ≤ ΔA) (hdegB : ∀ v ∈ B, G.degree v ≤ ΔB) :
    IsBipartiteChoosable G A B (⌈(ΔA : ℝ) / 2⌉₊ + 1) (⌈(ΔB : ℝ) / 2⌉₊ + 1) := by
  intro L hL
  refine hBip.isBipartite.hasListColoring_of_ceil_half_degree_add_one_le fun v ↦ ?_
  rcases (hcov ▸ Set.mem_univ v : v ∈ A ∪ B) with hvA | hvB
  · rw [hL.1 v hvA]; gcongr; exact hdegA v hvA
  · rw [hL.2 v hvB]; gcongr; exact hdegB v hvB

/-- The complete bipartite graph $K_{3,3}$ (`ΔA = ΔB = 3`) is `(3, 3)`-choosable with respect to
its canonical bipartition. -/
theorem isBipartiteChoosable_completeBipartiteGraph_three_three :
    IsBipartiteChoosable (completeBipartiteGraph (Fin 3) (Fin 3))
      (Set.range Sum.inl) (Set.range Sum.inr) 3 3 := by
  classical
  have hBip := IsBipartiteWith.completeBipartiteGraph (Fin 3) (Fin 3)
  have h := IsBipartiteWith.isBipartiteChoosable_ceil_half_add_one hBip (ΔA := 3) (ΔB := 3)
    Set.range_inl_union_range_inr
    (by rintro _ ⟨i, rfl⟩; rw [completeBipartiteGraph_degree_inl])
    (by rintro _ ⟨j, rfl⟩; rw [completeBipartiteGraph_degree_inr])
  have hc3 : ⌈((3 : ℕ) : ℝ) / 2⌉₊ + 1 = 3 := by rw [ceil_half_nat_eq]
  rwa [hc3] at h

/-- Sharpness of the half-degree bound on $K_{3,3}$: the complete bipartite graph $K_{3,3}$ is
not `(2, 2)`-choosable with respect to its canonical bipartition. -/
theorem not_isBipartiteChoosable_completeBipartiteGraph_three_two :
    ¬ IsBipartiteChoosable (completeBipartiteGraph (Fin 3) (Fin 3))
      (Set.range Sum.inl) (Set.range Sum.inr) 2 2 := by
  intro hchoos
  let pairList : Fin 3 → Finset ℕ | 0 => {0, 1} | 1 => {0, 2} | 2 => {1, 2}
  let L : Fin 3 ⊕ Fin 3 → Finset ℕ := Sum.elim pairList pairList
  have hassign : IsBipartiteListAssignment (Set.range Sum.inl) (Set.range Sum.inr) 2 2 L :=
    ⟨by rintro _ ⟨i, rfl⟩; fin_cases i <;> decide,
     by rintro _ ⟨j, rfl⟩; fin_cases j <;> decide⟩
  obtain ⟨c, hc⟩ := hasListColoring_iff.mp (hchoos L hassign)
  have ha0 : c (Sum.inl 0) = 0 ∨ c (Sum.inl 0) = 1 := by simpa [L, pairList] using hc (Sum.inl 0)
  have ha1 : c (Sum.inl 1) = 0 ∨ c (Sum.inl 1) = 2 := by simpa [L, pairList] using hc (Sum.inl 1)
  have ha2 : c (Sum.inl 2) = 1 ∨ c (Sum.inl 2) = 2 := by simpa [L, pairList] using hc (Sum.inl 2)
  have hb0 : c (Sum.inr 0) = 0 ∨ c (Sum.inr 0) = 1 := by simpa [L, pairList] using hc (Sum.inr 0)
  have hb1 : c (Sum.inr 1) = 0 ∨ c (Sum.inr 1) = 2 := by simpa [L, pairList] using hc (Sum.inr 1)
  have hb2 : c (Sum.inr 2) = 1 ∨ c (Sum.inr 2) = 2 := by simpa [L, pairList] using hc (Sum.inr 2)
  have hne : ∀ i j : Fin 3, c (Sum.inl i) ≠ c (Sum.inr j) := fun i j ↦ c.valid (by simp)
  have h00 := hne 0 0; have h01 := hne 0 1; have h02 := hne 0 2
  have h10 := hne 1 0; have h11 := hne 1 1; have h12 := hne 1 2
  have h20 := hne 2 0; have h21 := hne 2 1; have h22 := hne 2 2
  omega

end AlonTarsiCorollary

/-! ### 3. Symmetric Lovász Local Lemma, Negative Correlation, and Alon--Cambie--Kang Lemma -/

section AlonCambieKangLLL

private lemma uniformProb_eq_div {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    Finset.uniformProb P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := rfl

private lemma exists_forall_not_of_symmetricLLL {α β I : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β] [Finite I]
    (supp : I → Finset α) (bad : I → (α → β) → Prop) [∀ i, DecidablePred (bad i)]
    (dep : I → Finset I) (p : ℝ) (d : ℕ) (hp0 : 0 ≤ p)
    (hloc : ∀ i f g, (∀ a ∈ supp i, f a = g a) → (bad i f ↔ bad i g))
    (hdep : ∀ i j, j ≠ i → j ∉ dep i → Disjoint (supp i) (supp j))
    (hdeg : ∀ i, #(dep i) ≤ d) (hprob : ∀ i, Finset.uniformProb (bad i) ≤ p)
    (hlll : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1) :
    ∃ f : α → β, ∀ i : I, ¬ bad i f := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine Finset.exists_forall_not_of_asymmetricLLL supp bad dep (fun _ ↦ 1 / 2)
      hloc hdep (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun i ↦ ?_)
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp (hdeg i)), Finset.prod_empty, mul_one]
    push_cast at hlll
    have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact (hprob i).trans (by nlinarith)
  · let x : ℝ := 1 / ((d : ℝ) + 1)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hx0 : 0 ≤ x := by positivity
    refine Finset.exists_forall_not_of_asymmetricLLL supp bad dep (fun _ ↦ x)
      hloc hdep (fun _ ↦ hx0) (fun _ ↦ (div_lt_one hd1_pos).mpr (by linarith)) (fun i ↦ ?_)
    have h1mx : 1 - x = (d : ℝ) / ((d : ℝ) + 1) := by dsimp only [x]; field_simp; ring
    have hratio_le_exp : (((d : ℝ) + 1) / (d : ℝ)) ^ d ≤ Real.exp 1 := by
      have hstep : ((d : ℝ) + 1) / (d : ℝ) ≤ Real.exp (1 / (d : ℝ)) := by
        rw [show ((d : ℝ) + 1) / (d : ℝ) = 1 / (d : ℝ) + 1 by field_simp; ring]
        exact Real.add_one_le_exp (1 / (d : ℝ))
      calc (((d : ℝ) + 1) / (d : ℝ)) ^ d
          ≤ (Real.exp (1 / (d : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) hstep d
        _ = Real.exp ((d : ℝ) * (1 / (d : ℝ))) := (Real.exp_nat_mul (1 / (d : ℝ)) d).symm
        _ = Real.exp 1 := by rw [mul_one_div_cancel hd_pos.ne']
    have hexp_inv_le : 1 / Real.exp 1 ≤ ((d : ℝ) / ((d : ℝ) + 1)) ^ d := by
      rw [div_le_iff₀' (Real.exp_pos 1)]
      have hpow_prod : (((d : ℝ) + 1) / (d : ℝ)) ^ d * ((d : ℝ) / ((d : ℝ) + 1)) ^ d = 1 := by
        rw [← mul_pow,
          show ((d : ℝ) + 1) / (d : ℝ) * ((d : ℝ) / ((d : ℝ) + 1)) = 1 by field_simp, one_pow]
      calc (1 : ℝ) = (((d : ℝ) + 1) / (d : ℝ)) ^ d * ((d : ℝ) / ((d : ℝ) + 1)) ^ d :=
            hpow_prod.symm
        _ ≤ Real.exp 1 * ((d : ℝ) / ((d : ℝ) + 1)) ^ d :=
            mul_le_mul_of_nonneg_right hratio_le_exp (by positivity)
    have hprod_ge : ((d : ℝ) / ((d : ℝ) + 1)) ^ d ≤ ∏ _j ∈ dep i, (1 - x) := by
      rw [Finset.prod_const, h1mx]
      exact pow_le_pow_of_le_one (by positivity) (by rw [div_le_one hd1_pos]; linarith) (hdeg i)
    have hp_bound : p ≤ x * (1 / Real.exp 1) := by
      dsimp only [x]
      have hden_pos : 0 < Real.exp 1 * ((d : ℝ) + 1) := by positivity
      have heq_rhs : 1 / ((d : ℝ) + 1) * (1 / Real.exp 1) = 1 / (Real.exp 1 * ((d : ℝ) + 1)) := by
        field_simp
      rw [heq_rhs, le_div_iff₀ hden_pos]; linarith
    exact (hprob i).trans (hp_bound.trans ((mul_le_mul_of_nonneg_left hexp_inv_le hx0).trans
      (mul_le_mul_of_nonneg_left hprod_ge hx0)))

private lemma uniformProb_eval_mem {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [Nonempty β] [DecidableEq β] (a₀ : α) (S : Finset β) :
    Finset.uniformProb (fun f : α → β ↦ f a₀ ∈ S) = (#S : ℝ) / (Fintype.card β : ℝ) := by
  rw [uniformProb_eq_div]
  let e : (α → β) ≃ β × ({a : α // a ≠ a₀} → β) :=
    { toFun := fun f ↦ (f a₀, fun a ↦ f a.1)
      invFun := fun p a ↦ if h : a = a₀ then p.1 else p.2 ⟨a, h⟩
      left_inv := fun f ↦ by funext a; by_cases h : a = a₀ <;> simp [h]
      right_inv := fun ⟨b, g⟩ ↦ Prod.ext (by simp) (by funext ⟨a, ha⟩; simp [ha]) }
  have hcard_filter : #(Finset.univ.filter (fun f : α → β ↦ f a₀ ∈ S)) =
      #S * Fintype.card ({a : α // a ≠ a₀} → β) := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun f _ ↦ e f) ?_ (fun _ _ _ _ heq ↦ e.injective heq) ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true] at hf ⊢
      exact hf
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_filter, true_and] at hp ⊢
      simpa [e] using hp
  have hcard_tot : Fintype.card (α → β) =
      Fintype.card β * Fintype.card ({a : α // a ≠ a₀} → β) := by
    rw [← Fintype.card_prod]; exact Fintype.card_congr e
  have hrest_ne : (Fintype.card ({a : α // a ≠ a₀} → β) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [hcard_filter, hcard_tot]; push_cast
  exact mul_div_mul_right (#S : ℝ) (Fintype.card β : ℝ) hrest_ne

private lemma uniformProb_forall_eq_of_injective {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [Nonempty β] [DecidableEq β] :
    ∀ {m : ℕ} (e : Fin m → α) (_he : Function.Injective e) (t : Fin m → β),
      Finset.uniformProb (fun f : α → β ↦ ∀ r : Fin m, f (e r) = t r) =
        (1 / (Fintype.card β : ℝ)) ^ m
  | 0, _, _, _ => by
    rw [Finset.uniformProb_congr (Q := fun _ ↦ True) (fun _ ↦ by simp),
      Finset.uniformProb_true, pow_zero]
  | m + 1, e, he, t => by
    rw [Finset.uniformProb_congr (fun _ ↦ Fin.forall_fin_succ),
      Finset.uniformProb_and_eq_mul_of_disjoint_support {e 0} _ _
        (fun f g hfg ↦ by rw [hfg (e 0) (Finset.mem_singleton_self _)])
        (fun f g hfg ↦ forall_congr' fun r ↦ by
          rw [hfg (e r.succ) (Finset.notMem_singleton.mpr fun h ↦ Fin.succ_ne_zero r (he h))])]
    have hc0 : Finset.uniformProb (fun f : α → β ↦ f (e 0) = t 0) =
        Finset.uniformProb (fun f : α → β ↦ f (e 0) ∈ ({t 0} : Finset β)) :=
      Finset.uniformProb_congr fun _ ↦ Finset.mem_singleton.symm
    rw [hc0, uniformProb_eval_mem, Finset.card_singleton, Nat.cast_one,
      uniformProb_forall_eq_of_injective (fun r ↦ e r.succ) (he.comp (Fin.succ_injective m))
        (fun r ↦ t r.succ), pow_succ']

private lemma uniformProb_forall_mem {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [Nonempty β] [DecidableEq β] (T : Finset α) (S : α → Finset β) :
    Finset.uniformProb (fun f : α → β ↦ ∀ u ∈ T, f u ∈ S u) =
      ∏ u ∈ T, (#(S u) : ℝ) / (Fintype.card β : ℝ) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.uniformProb_congr (Q := fun _ ↦ True) (fun _ ↦ by simp),
      Finset.uniformProb_true, Finset.prod_empty]
  | @insert u₀ T' hu₀ ih =>
    have hcongr : Finset.uniformProb (fun f : α → β ↦ ∀ u ∈ insert u₀ T', f u ∈ S u) =
        Finset.uniformProb (fun f : α → β ↦ f u₀ ∈ S u₀ ∧ ∀ u ∈ T', f u ∈ S u) :=
      Finset.uniformProb_congr fun f ↦ Finset.forall_mem_insert u₀ T' (fun u ↦ f u ∈ S u)
    rw [hcongr, Finset.uniformProb_and_eq_mul_of_disjoint_support {u₀} _ _
        (fun f g hfg ↦ by rw [hfg u₀ (Finset.mem_singleton_self _)])
        (fun f g hfg ↦ forall₂_congr fun u hu ↦ by
          rw [hfg u (Finset.notMem_singleton.mpr fun h ↦ hu₀ (h ▸ hu))]),
      uniformProb_eval_mem u₀ (S u₀), ih, Finset.prod_insert hu₀]

private lemma uniformProb_hitsAll_le_prod {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} [NeZero k] (L : α → Finset ℕ) (eb : ∀ u : α, Fin k ≃ L u)
    (T : Finset α) (S : Finset ℕ) :
    Finset.uniformProb (fun f : α → Fin k ↦ ∀ x ∈ S, ∃ u ∈ T, (eb u (f u)).1 = x) ≤
      ∏ x ∈ S, (1 - (1 - 1 / (k : ℝ)) ^ #(T.filter fun u ↦ x ∈ L u)) := by
  classical
  have hk_pos : 0 < k := NeZero.pos k
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.uniformProb_congr (Q := fun _ ↦ True) (fun _ ↦ by simp),
      Finset.uniformProb_true, Finset.prod_empty]
  | @insert x₀ S' hx₀ ih =>
    let hits : Finset ℕ → (α → Fin k) → Prop := fun U f ↦ ∀ x ∈ U, ∃ u ∈ T, (eb u (f u)).1 = x
    let A₀ : (α → Fin k) → Prop := fun f ↦ ∃ u ∈ T, (eb u (f u)).1 = x₀
    have hdecomp : Finset.uniformProb (hits (insert x₀ S')) =
        Finset.uniformProb (hits S') - Finset.uniformProb (fun f ↦ ¬ A₀ f ∧ hits S' f) := by
      have h1 := Finset.uniformProb_and_not A₀ (hits S')
      have h2 : Finset.uniformProb (fun f ↦ A₀ f ∧ hits S' f) =
          Finset.uniformProb (hits (insert x₀ S')) :=
        Finset.uniformProb_congr fun f ↦
          (Finset.forall_mem_insert x₀ S' (fun x ↦ ∃ u ∈ T, (eb u (f u)).1 = x)).symm
      linarith
    have hnotA₀_prob : Finset.uniformProb (fun f ↦ ¬ A₀ f) =
        (1 - 1 / (k : ℝ)) ^ #(T.filter fun u ↦ x₀ ∈ L u) := by
      let goodSet : α → Finset (Fin k) := fun u ↦ Finset.univ.filter fun c ↦ (eb u c).1 ≠ x₀
      rw [Finset.uniformProb_congr (fun f ↦ by simp [A₀, goodSet] :
          ∀ f : α → Fin k, (¬ A₀ f) ↔ ∀ u ∈ T, f u ∈ goodSet u),
        uniformProb_forall_mem T goodSet]
      have hfactor : ∀ u : α, (#(goodSet u) : ℝ) / (Fintype.card (Fin k) : ℝ) =
          if x₀ ∈ L u then 1 - 1 / (k : ℝ) else 1 := fun u ↦ by
        rw [Fintype.card_fin]
        by_cases hmem : x₀ ∈ L u
        · simp only [hmem, ↓reduceIte]
          let c₀ : Fin k := (eb u).symm ⟨x₀, hmem⟩
          have hge : goodSet u = Finset.univ.erase c₀ := by
            ext c
            simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
              and_true, c₀]
            exact ⟨fun hne hc_eq ↦ hne (by rw [hc_eq, Equiv.apply_symm_apply]),
              fun hc_ne hval_eq ↦ hc_ne ((eb u).eq_symm_apply.mpr (Subtype.ext hval_eq))⟩
          rw [hge, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_fin,
            Nat.cast_sub hk_pos, Nat.cast_one, sub_div, div_self hk_real.ne']
        · simp only [hmem, ↓reduceIte]
          have hge : goodSet u = Finset.univ := by
            ext c; simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact fun hval_eq ↦ hmem (hval_eq ▸ (eb u c).2)
          rw [hge, Finset.card_fin, div_self hk_real.ne']
      simp_rw [hfactor]
      rw [← Finset.prod_filter_mul_prod_filter_not T (fun u ↦ x₀ ∈ L u)]
      have htrue : ∏ u ∈ T.filter (fun u ↦ x₀ ∈ L u),
          (if x₀ ∈ L u then (1 : ℝ) - 1 / (k : ℝ) else 1) =
          (1 - 1 / (k : ℝ)) ^ #(T.filter fun u ↦ x₀ ∈ L u) := by
        have hcong : ∏ u ∈ T.filter (fun u ↦ x₀ ∈ L u),
            (if x₀ ∈ L u then (1 : ℝ) - 1 / (k : ℝ) else 1) =
            ∏ _u ∈ T.filter (fun u ↦ x₀ ∈ L u), ((1 : ℝ) - 1 / (k : ℝ)) :=
          Finset.prod_congr rfl fun u hu ↦ by
            split_ifs with h <;> [rfl; exact absurd (Finset.mem_filter.mp hu).2 h]
        rw [hcong, Finset.prod_const]
      have hfalse : ∏ u ∈ T.filter (fun u ↦ x₀ ∉ L u),
          (if x₀ ∈ L u then (1 : ℝ) - 1 / (k : ℝ) else 1) = 1 := by
        refine Finset.prod_eq_one fun u hu ↦ ?_
        split_ifs with h <;> [exact absurd h (Finset.mem_filter.mp hu).2; rfl]
      rw [htrue, hfalse, mul_one]
    have hpos_corr : Finset.uniformProb (fun f ↦ ¬ A₀ f) * Finset.uniformProb (hits S') ≤
        Finset.uniformProb (fun f ↦ ¬ A₀ f ∧ hits S' f) := by
      let N₀ := Finset.univ.filter (fun f : α → Fin k ↦ ¬ A₀ f)
      let H := Finset.univ.filter (hits S')
      let NH := Finset.univ.filter (fun f : α → Fin k ↦ ¬ A₀ f ∧ hits S' f)
      let Φ : (α → Fin k) × (α → Fin k) → (α → Fin k) × (α → Fin k) := fun p ↦
        (fun u ↦ if u ∈ T ∧ (eb u (p.2 u)).1 = x₀ then p.1 u else p.2 u,
         fun u ↦ if u ∈ T ∧ (eb u (p.2 u)).1 = x₀ then p.2 u else p.1 u)
      have hinv : ∀ p : (α → Fin k) × (α → Fin k), p.1 ∈ N₀ → Φ (Φ p) = p := by
        rintro ⟨g, f⟩ hg
        have hg_avoid : ∀ u ∈ T, (eb u (g u)).1 ≠ x₀ := by simpa [N₀, A₀] using hg
        apply Prod.ext <;> funext u <;> by_cases hT : u ∈ T <;> by_cases hf : (eb u (f u)).1 = x₀
        all_goals simp [Φ, hT, hf, hg_avoid]
      have hcard_prod : #N₀ * #H ≤ #NH * Fintype.card (α → Fin k) := by
        rw [← Finset.card_product, ← Finset.card_univ, ← Finset.card_product]
        refine Finset.card_le_card_of_injOn Φ ?_ (fun p₁ hp₁ p₂ hp₂ heq ↦ by
          rw [← hinv p₁ (Finset.mem_product.mp hp₁).1, heq,
            hinv p₂ (Finset.mem_product.mp hp₂).1])
        rintro ⟨g, f⟩ hp
        obtain ⟨hg, hf⟩ := Finset.mem_product.mp hp
        have hg_avoid : ∀ u ∈ T, (eb u (g u)).1 ≠ x₀ := by simpa [N₀, A₀] using hg
        have hf_hits : ∀ x ∈ S', ∃ u ∈ T, (eb u (f u)).1 = x := (Finset.mem_filter.mp hf).2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          Finset.mem_univ _⟩
        · rintro ⟨u, huT, hu_eq⟩
          dsimp only [Φ] at hu_eq
          split_ifs at hu_eq with hcond
          · exact hg_avoid u huT hu_eq
          · exact hcond ⟨huT, hu_eq⟩
        · intro x hxS'
          obtain ⟨u, huT, hfu⟩ := hf_hits x hxS'
          have hx_ne : x ≠ x₀ := fun h ↦ hx₀ (h ▸ hxS')
          exact ⟨u, huT, by simp [Φ, huT, hfu, hx_ne]⟩
      simp only [uniformProb_eq_div]
      have hNH_eq : #(Finset.univ.filter fun f : α → Fin k ↦ ¬ A₀ f ∧ hits S' f) = #NH := rfl
      have hN₀_eq : #(Finset.univ.filter fun f : α → Fin k ↦ ¬ A₀ f) = #N₀ := rfl
      have hH_eq : #(Finset.univ.filter (hits S')) = #H := rfl
      rw [hN₀_eq, hH_eq, hNH_eq]
      have htot_pos : (0 : ℝ) < (Fintype.card (α → Fin k) : ℝ) := by exact_mod_cast Fintype.card_pos
      rw [div_mul_div_comm, div_le_iff₀ (mul_pos htot_pos htot_pos)]
      have hcast : (#N₀ : ℝ) * (#H : ℝ) ≤ (#NH : ℝ) * (Fintype.card (α → Fin k) : ℝ) := by
        exact_mod_cast hcard_prod
      exact hcast.trans_eq (by field_simp [htot_pos.ne'])
    have h1m_nn : 0 ≤ 1 - (1 - 1 / (k : ℝ)) ^ #(T.filter fun u ↦ x₀ ∈ L u) := by
      have hr0 : 0 ≤ 1 - 1 / (k : ℝ) :=
        sub_nonneg.mpr ((div_le_one hk_real).mpr (by exact_mod_cast hk_pos))
      exact sub_nonneg.mpr (pow_le_one₀ hr0 (by linarith [one_div_pos.mpr hk_real]))
    rw [Finset.prod_insert hx₀]
    calc Finset.uniformProb (hits (insert x₀ S'))
        ≤ Finset.uniformProb (hits S') -
            Finset.uniformProb (fun f ↦ ¬ A₀ f) * Finset.uniformProb (hits S') := by linarith
      _ = (1 - (1 - 1 / (k : ℝ)) ^ #(T.filter fun u ↦ x₀ ∈ L u)) *
            Finset.uniformProb (hits S') := by rw [hnotA₀_prob]; ring
      _ ≤ (1 - (1 - 1 / (k : ℝ)) ^ #(T.filter fun u ↦ x₀ ∈ L u)) *
            ∏ x ∈ S', (1 - (1 - 1 / (k : ℝ)) ^ #(T.filter fun u ↦ x ∈ L u)) :=
          mul_le_mul_of_nonneg_left ih h1m_nn

private lemma prod_le_arith_mean_pow {ι : Type*} (S : Finset ι) (hS : 0 < #S) (g : ι → ℝ)
    (hg : ∀ x ∈ S, 0 ≤ g x) :
    ∏ x ∈ S, g x ≤ ((∑ x ∈ S, g x) / (#S : ℝ)) ^ #S := by
  have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS
  by_cases hsum : ∑ x ∈ S, g x = 0
  · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hS
    rw [Finset.prod_eq_zero hx₀ ((Finset.sum_eq_zero_iff_of_nonneg hg).mp hsum x₀ hx₀),
      hsum, zero_div, zero_pow hS.ne']
  · have hsum_pos : 0 < ∑ x ∈ S, g x := lt_of_le_of_ne (Finset.sum_nonneg hg) (Ne.symm hsum)
    let μ : ℝ := (∑ x ∈ S, g x) / (#S : ℝ)
    have hμ_pos : 0 < μ := div_pos hsum_pos hS_pos
    have hprod_ratio : ∏ x ∈ S, (g x / μ) ≤ 1 := by
      have hprod_exp : ∀ T : Finset ι, (∀ x ∈ T, 0 ≤ g x / μ) →
          ∏ x ∈ T, (g x / μ) ≤ ∏ x ∈ T, Real.exp (g x / μ - 1) := by
        classical
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a t hat ih =>
          rw [Finset.prod_insert hat, Finset.prod_insert hat]
          exact mul_le_mul (by linarith [Real.add_one_le_exp (g a / μ - 1)])
            (ih fun x hx ↦ hT x (Finset.mem_insert_of_mem hx))
            (Finset.prod_nonneg fun x hx ↦ hT x (Finset.mem_insert_of_mem hx))
            (Real.exp_nonneg _)
      calc ∏ x ∈ S, (g x / μ)
          ≤ ∏ x ∈ S, Real.exp (g x / μ - 1) :=
            hprod_exp S (fun x hx ↦ div_nonneg (hg x hx) hμ_pos.le)
        _ = Real.exp (∑ x ∈ S, (g x / μ - 1)) := (Real.exp_sum S _).symm
        _ = Real.exp 0 := by
            congr 1
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
            simp only [div_eq_mul_inv, ← Finset.sum_mul]
            dsimp only [μ]; field_simp [hS_pos.ne', hsum_pos.ne']; ring
        _ = 1 := Real.exp_zero
    rwa [Finset.prod_div_distrib, Finset.prod_const, div_le_one (pow_pos hμ_pos #S)] at hprod_ratio

private lemma rpow_arith_mean_le {ι : Type*} (S : Finset ι) (hS : 0 < #S) {r : ℝ} (hr : 0 < r)
    (z : ι → ℝ) :
    r ^ ((∑ x ∈ S, z x) / (#S : ℝ)) ≤ (∑ x ∈ S, r ^ (z x)) / (#S : ℝ) := by
  have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS
  let μ : ℝ := (∑ x ∈ S, z x) / (#S : ℝ)
  have hrμ_pos : 0 < r ^ μ := Real.rpow_pos_of_pos hr μ
  have hsum_ge : (#S : ℝ) ≤ (∑ x ∈ S, r ^ (z x)) / r ^ μ := by
    have hzero : ∑ x ∈ S, (Real.log r * (z x - μ) + 1) = (#S : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
      dsimp only [μ]
      have hcancel : ∑ x ∈ S, z x - (#S : ℝ) * ((∑ x ∈ S, z x) / (#S : ℝ)) = 0 := by
        field_simp [hS_pos.ne']; ring
      rw [hcancel, mul_zero, zero_add]
    have hsum_le : ∑ x ∈ S, (Real.log r * (z x - μ) + 1) ≤ ∑ x ∈ S, (r ^ (z x) / r ^ μ) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← Real.rpow_sub hr, Real.rpow_def_of_pos hr]
      exact Real.add_one_le_exp (Real.log r * (z x - μ))
    rw [hzero] at hsum_le
    simpa only [div_eq_mul_inv, Finset.sum_mul] using hsum_le
  rw [le_div_iff₀ hS_pos, mul_comm]
  exact (le_div_iff₀ hrμ_pos).mp hsum_ge

/-- **Alon--Cambie--Kang transversal LLL condition**: if `0 < kA`, `0 < kB`, and
`(e * kA * ΔB) ^ (1 / kA) * ΔA ≤ kB`, then any finite bipartite graph `G` with bipartition
`A ∪ B = Set.univ` and partwise maximum degrees at most `ΔA` on `A` and `ΔB` on `B` is
`(kA, kB)`-choosable. -/
theorem IsBipartiteWith.isBipartiteChoosable_of_ack_transversals {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Set V} {ΔA ΔB kA kB : ℕ}
    (hkA : 0 < kA) (hkB : 0 < kB)
    (hBip : G.IsBipartiteWith A B) (hcov : A ∪ B = Set.univ)
    (hdegA : ∀ v ∈ A, G.degree v ≤ ΔA) (hdegB : ∀ v ∈ B, G.degree v ≤ ΔB)
    (htrans : (Real.exp 1 * kA * ΔB) ^ ((1 : ℝ) / kA) * ΔA ≤ kB) :
    IsBipartiteChoosable G A B kA kB := by
  classical
  rcases lt_or_ge ΔA kA with hltA | hkA_le
  · exact IsBipartiteWith.isBipartiteChoosable_of_lt_left hBip hcov hdegA hltA hkB
  rcases Nat.eq_zero_or_pos ΔB with rfl | hΔB
  · exact (IsBipartiteWith.isBipartiteChoosable_of_lt_left hBip.symm (Set.union_comm A B ▸ hcov)
      hdegB hkB hkA).symm
  have hΔA : 0 < ΔA := lt_of_lt_of_le hkA hkA_le
  intro L hL
  have : Nonempty (Fin kB) := ⟨⟨0, hkB⟩⟩
  let eb : ∀ b : B, Fin kB ≃ L b.1 := fun b ↦ ((L b.1).equivFinOfCardEq (hL.2 b.1 b.2)).symm
  let ea : ∀ a : A, Fin kA ≃ L a.1 := fun a ↦ ((L a.1).equivFinOfCardEq (hL.1 a.1 a.2)).symm
  let Nb : A → Type _ := fun a ↦ {b : B // G.Adj a.1 b.1}
  have hcard_Nb : ∀ a : A, Fintype.card (Nb a) = G.degree a.1 := fun a ↦ by
    rw [← G.card_neighborFinset_eq_degree a.1, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun b ↦ ⟨b.1.1, (mem_neighborFinset G a.1 b.1.1).mpr b.2⟩
        invFun := fun w ↦
          let hadj := (mem_neighborFinset G a.1 w.1).mp w.2
          ⟨⟨w.1, hBip.mem_of_mem_adj a.2 hadj⟩, hadj⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  let Idx := Σ a : A, {g : Fin kA ↪ Nb a // ∀ r : Fin kA, (ea a r).1 ∈ L (g r).1.1}
  let supp : Idx → Finset B := fun i ↦ Finset.univ.image fun r : Fin kA ↦ (i.2.1 r).1
  let bad : Idx → (B → Fin kB) → Prop := fun i f ↦
    ∀ r : Fin kA, (eb (i.2.1 r).1 (f (i.2.1 r).1)).1 = (ea i.1 r).1
  let dep : Idx → Finset Idx := fun i ↦
    Finset.univ.filter fun j ↦ j ≠ i ∧ ¬ Disjoint (supp i) (supp j)
  have hloc : ∀ i f₁ f₂, (∀ b ∈ supp i, f₁ b = f₂ b) → (bad i f₁ ↔ bad i f₂) := fun i _ _ hfg ↦
    forall_congr' fun r ↦ by rw [hfg _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))]
  have hdep : ∀ i j, j ≠ i → j ∉ dep i → Disjoint (supp i) (supp j) := fun i j hne hj ↦ by
    by_contra hndisj; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne, hndisj⟩)
  have hprob : ∀ i : Idx, Finset.uniformProb (bad i) ≤ (1 / (kB : ℝ)) ^ kA := fun i ↦ by
    let e_inj : Fin kA → B := fun r ↦ (i.2.1 r).1
    have he_inj : Function.Injective e_inj := fun _ _ heq ↦ i.2.1.injective (Subtype.ext heq)
    let target : Fin kA → Fin kB := fun r ↦ (eb (i.2.1 r).1).symm ⟨(ea i.1 r).1, i.2.2 r⟩
    have hiff : ∀ f : B → Fin kB, bad i f ↔ ∀ r : Fin kA, f (e_inj r) = target r := fun f ↦
      forall_congr' fun r ↦ by
        have hsub : (eb (i.2.1 r).1 (f (i.2.1 r).1) : L (i.2.1 r).1.1) = ⟨(ea i.1 r).1, i.2.2 r⟩ ↔
            (eb (i.2.1 r).1 (f (i.2.1 r).1)).1 = (ea i.1 r).1 := Subtype.ext_iff
        exact hsub.symm.trans (eb (i.2.1 r).1).eq_symm_apply.symm
    rw [Finset.uniformProb_congr hiff, uniformProb_forall_eq_of_injective e_inj he_inj target,
      Fintype.card_fin]
  have hd_pos : 1 ≤ kA * ΔB * ΔA ^ kA := Nat.mul_pos (Nat.mul_pos hkA hΔB) (pow_pos hΔA kA)
  let d : ℕ := kA * ΔB * ΔA ^ kA - 1
  have hdeg : ∀ i : Idx, #(dep i) ≤ d := fun i ↦ by
    have hi_not : i ∉ dep i := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
    suffices hcard_ins : #(insert i (dep i)) ≤ kA * ΔB * ΔA ^ kA by
      rw [Finset.card_insert_of_notMem hi_not] at hcard_ins; omega
    let fib (r : Fin kA) (u : V) (s : Fin kA) : Finset Idx :=
      Finset.univ.filter fun j : Idx ↦ j.1.1 = u ∧ (j.2.1 s).1 = (i.2.1 r).1
    have hcov_ins : insert i (dep i) ⊆ Finset.univ.biUnion fun r : Fin kA ↦
        (G.neighborFinset (i.2.1 r).1.1).biUnion fun u ↦
          Finset.univ.biUnion fun s : Fin kA ↦ fib r u s := by
      intro j hj
      have hex : ∃ r s : Fin kA, (j.2.1 s).1 = (i.2.1 r).1 := by
        rcases Finset.mem_insert.mp hj with rfl | hj_dep
        · exact ⟨⟨0, hkA⟩, ⟨0, hkA⟩, rfl⟩
        · obtain ⟨b, hbi, hbj⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hj_dep).2.2
          obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hbi
          obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hbj
          exact ⟨r, s, hs.trans hr.symm⟩
      obtain ⟨r, s, hrs⟩ := hex
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_biUnion.mpr
        ⟨j.1.1, (mem_neighborFinset G _ _).mpr (hrs ▸ (j.2.1 s).2.symm), Finset.mem_biUnion.mpr
          ⟨s, Finset.mem_univ s, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl, hrs⟩⟩⟩⟩
    have hfib_le : ∀ (r : Fin kA) (u : V), u ∈ G.neighborFinset (i.2.1 r).1.1 →
        ∀ s : Fin kA, #(fib r u s) ≤ ΔA ^ (kA - 1) := by
      intro r u hu s
      have huA : u ∈ A := hBip.mem_of_mem_adj' (i.2.1 r).1.2
        ((mem_neighborFinset G (i.2.1 r).1.1 u).mp hu).symm
      let a₀ : A := ⟨u, huA⟩
      let restrict : {j : Idx // j ∈ fib r u s} → ({t : Fin kA // t ≠ s} → Nb a₀) :=
        fun ⟨j, hj⟩ t ↦ (Subtype.ext (Finset.mem_filter.mp hj).2.1 : j.1 = a₀) ▸ j.2.1 t.1
      have hres_inj : Function.Injective restrict := by
        rintro ⟨⟨a₁, g₁⟩, hj₁⟩ ⟨⟨a₂, g₂⟩, hj₂⟩ heq
        obtain ⟨hua₁, hs₁⟩ := (Finset.mem_filter.mp hj₁).2
        obtain ⟨hua₂, hs₂⟩ := (Finset.mem_filter.mp hj₂).2
        have ha₁ : a₁ = a₀ := Subtype.ext hua₁
        have ha₂ : a₂ = a₀ := Subtype.ext hua₂
        subst ha₁; subst ha₂
        refine Subtype.ext (congrArg (Sigma.mk a₀) (Subtype.ext (DFunLike.ext _ _ fun t ↦ ?_)))
        apply Subtype.ext
        by_cases hts : t = s
        · subst hts; exact hs₁.trans hs₂.symm
        · have hfun : restrict ⟨⟨a₀, g₁⟩, hj₁⟩ ⟨t, hts⟩ = restrict ⟨⟨a₀, g₂⟩, hj₂⟩ ⟨t, hts⟩ :=
            congrFun heq ⟨t, hts⟩
          exact congrArg Subtype.val hfun
      have hsub_card : Fintype.card {t : Fin kA // t ≠ s} = kA - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      calc #(fib r u s) = Fintype.card {j : Idx // j ∈ fib r u s} := (Fintype.card_coe _).symm
        _ ≤ Fintype.card ({t : Fin kA // t ≠ s} → Nb a₀) :=
            Fintype.card_le_of_injective restrict hres_inj
        _ = (G.degree u) ^ (kA - 1) := by
            rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, hsub_card, hcard_Nb a₀]
        _ ≤ ΔA ^ (kA - 1) := Nat.pow_le_pow_left (hdegA u huA) (kA - 1)
    calc #(insert i (dep i))
        ≤ ∑ r : Fin kA, ∑ u ∈ G.neighborFinset (i.2.1 r).1.1, ∑ s : Fin kA, #(fib r u s) :=
          ((Finset.card_le_card hcov_ins).trans Finset.card_biUnion_le).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
      _ ≤ ∑ r : Fin kA, ∑ _u ∈ G.neighborFinset (i.2.1 r).1.1, ∑ _s : Fin kA, ΔA ^ (kA - 1) :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun u hu ↦
            Finset.sum_le_sum fun s _ ↦ hfib_le r u hu s
      _ ≤ ∑ _r : Fin kA, ΔB * (kA * ΔA ^ (kA - 1)) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            card_neighborFinset_eq_degree, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (hdegB (i.2.1 r).1.1 (i.2.1 r).1.2)
      _ = kA * ΔB * (kA * ΔA ^ (kA - 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
      _ ≤ kA * ΔB * (ΔA * ΔA ^ (kA - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hkA_le)
      _ = kA * ΔB * ΔA ^ kA := by rw [← pow_succ', Nat.sub_add_cancel hkA]
  have hlll : Real.exp 1 * (1 / (kB : ℝ)) ^ kA * ((d : ℝ) + 1) ≤ 1 := by
    have hd_cast : (d : ℝ) + 1 = (kA : ℝ) * (ΔB : ℝ) * (ΔA : ℝ) ^ kA := by
      dsimp only [d]; rw [Nat.cast_sub hd_pos, Nat.cast_one, sub_add_cancel]; push_cast; ring
    rw [hd_cast, one_div_pow]
    have hkB_pos : (0 : ℝ) < kB := Nat.cast_pos.mpr hkB
    have hkA_pos : (0 : ℝ) < kA := Nat.cast_pos.mpr hkA
    have hpow_le := pow_le_pow_left₀ (by positivity) htrans kA
    rw [mul_pow, ← Real.rpow_natCast ((Real.exp 1 * (kA : ℝ) * (ΔB : ℝ)) ^ _),
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hkA_pos.ne', Real.rpow_one] at hpow_le
    have hdiv := (div_le_one (pow_pos hkB_pos kA)).mpr hpow_le
    linarith [show Real.exp 1 * (1 / (kB : ℝ) ^ kA) * ((kA : ℝ) * (ΔB : ℝ) * (ΔA : ℝ) ^ kA) =
      Real.exp 1 * (kA : ℝ) * (ΔB : ℝ) * (ΔA : ℝ) ^ kA / (kB : ℝ) ^ kA by ring]
  obtain ⟨f, hf⟩ := exists_forall_not_of_symmetricLLL supp bad dep ((1 / (kB : ℝ)) ^ kA) d
    (by positivity) hloc hdep hdeg hprob hlll
  have hex_good : ∀ a : A, ∃ r : Fin kA, ∀ b : Nb a, (eb b.1 (f b.1)).1 ≠ (ea a r).1 := fun a ↦ by
    by_contra hall; push Not at hall
    let g₀ : Fin kA → Nb a := fun r ↦ (hall r).choose
    have hg₀_eq : ∀ r : Fin kA, (eb (g₀ r).1 (f (g₀ r).1)).1 = (ea a r).1 :=
      fun r ↦ (hall r).choose_spec
    have hg₀_inj : Function.Injective g₀ := fun r₁ r₂ heq ↦
      (ea a).injective (Subtype.ext (by rw [← hg₀_eq r₁, ← hg₀_eq r₂, heq]))
    exact hf ⟨a, ⟨⟨g₀, hg₀_inj⟩, fun r ↦ hg₀_eq r ▸ (eb (g₀ r).1 (f (g₀ r).1)).2⟩⟩ hg₀_eq
  exact IsBipartiteWith.hasListColoring_of_partChoices hBip hcov
    (fun a ↦ (ea a (hex_good a).choose).1) (fun b ↦ (eb b (f b)).1)
    (fun a ↦ (ea a _).2) (fun b ↦ (eb b _).2)
    (fun a b hadj ↦ ((hex_good a).choose_spec ⟨b, hadj⟩).symm)

/-- **Alon--Cambie--Kang coupon-collector LLL condition**: if `0 < kA`, `0 < kB`, and
`e * (ΔA * (ΔB - 1) + 1) * (1 - (1 - 1 / kB) ^ (ΔA * min 1 (kB / kA))) ^ kA ≤ 1`, then any finite
bipartite graph `G` with bipartition `A ∪ B = Set.univ` and partwise maximum degrees at most `ΔA`
on `A` and `ΔB` on `B` is `(kA, kB)`-choosable. -/
theorem IsBipartiteWith.isBipartiteChoosable_of_ack_coupon {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Set V} {ΔA ΔB kA kB : ℕ}
    (hkA : 0 < kA) (hkB : 0 < kB)
    (hBip : G.IsBipartiteWith A B) (hcov : A ∪ B = Set.univ)
    (hdegA : ∀ v ∈ A, G.degree v ≤ ΔA) (hdegB : ∀ v ∈ B, G.degree v ≤ ΔB)
    (hcoupon : Real.exp 1 * ((ΔA : ℝ) * ((ΔB : ℝ) - 1) + 1) *
      (1 - (1 - 1 / (kB : ℝ)) ^ ((ΔA : ℝ) * min 1 ((kB : ℝ) / kA))) ^ kA ≤ 1) :
    IsBipartiteChoosable G A B kA kB := by
  classical
  rcases Nat.eq_zero_or_pos ΔA with rfl | hΔA
  · exact IsBipartiteWith.isBipartiteChoosable_of_lt_left hBip hcov hdegA hkA hkB
  rcases Nat.eq_zero_or_pos ΔB with rfl | hΔB
  · exact (IsBipartiteWith.isBipartiteChoosable_of_lt_left hBip.symm (Set.union_comm A B ▸ hcov)
      hdegB hkB hkA).symm
  have hkB_ge2 : 2 ≤ kB := by
    by_contra hlt2
    have hkB1 : kB = 1 := by omega
    subst hkB1
    have hexp_pos : 0 < (ΔA : ℝ) * min 1 ((1 : ℝ) / kA) :=
      mul_pos (Nat.cast_pos.mpr hΔA) (lt_min zero_lt_one (by positivity))
    have hzero_rpow : (1 - 1 / ((1 : ℕ) : ℝ)) ^ ((ΔA : ℝ) * min 1 (((1 : ℕ) : ℝ) / kA)) = 0 := by
      rw [Nat.cast_one, div_one, sub_self, Real.zero_rpow hexp_pos.ne']
    rw [hzero_rpow, sub_zero, one_pow, mul_one] at hcoupon
    have hA0 : (0 : ℝ) ≤ ΔA := Nat.cast_nonneg ΔA
    have hB1 : (1 : ℝ) ≤ ΔB := Nat.one_le_cast.mpr hΔB
    have hd1 : (1 : ℝ) ≤ (ΔA : ℝ) * ((ΔB : ℝ) - 1) + 1 := by nlinarith
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  intro L hL
  have : Nonempty (Fin kB) := ⟨⟨0, hkB⟩⟩
  have : NeZero kB := ⟨hkB.ne'⟩
  let eb : ∀ b : B, Fin kB ≃ L b.1 := fun b ↦ ((L b.1).equivFinOfCardEq (hL.2 b.1 b.2)).symm
  let supp : A → Finset B := fun a ↦ Finset.univ.filter fun b : B ↦ G.Adj a.1 b.1
  have hsupp_card : ∀ a : A, #(supp a) ≤ ΔA := fun a ↦
    (card_partNeighbors_le_degree a.1).trans (hdegA a.1 a.2)
  let bad : A → (B → Fin kB) → Prop := fun a f ↦
    ∀ x ∈ L a.1, ∃ b ∈ supp a, (eb b (f b)).1 = x
  let dep : A → Finset A := fun a ↦
    Finset.univ.filter fun a' ↦ a' ≠ a ∧ ¬ Disjoint (supp a) (supp a')
  have hloc : ∀ a f₁ f₂, (∀ b ∈ supp a, f₁ b = f₂ b) → (bad a f₁ ↔ bad a f₂) := fun _ _ _ hfg ↦
    forall₂_congr fun _ _ ↦ exists_congr fun b ↦ and_congr_right fun hb ↦ by rw [hfg b hb]
  have hdep : ∀ a₁ a₂, a₂ ≠ a₁ → a₂ ∉ dep a₁ → Disjoint (supp a₁) (supp a₂) :=
    fun a₁ a₂ hne ha₂ ↦ by
      by_contra hndisj; exact ha₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ a₂, hne, hndisj⟩)
  let d : ℕ := ΔA * (ΔB - 1)
  have hdeg : ∀ a : A, #(dep a) ≤ d := fun a ↦ by
    let fib : B → Finset A := fun b ↦ Finset.univ.filter fun a' : A ↦ a' ≠ a ∧ G.Adj a'.1 b.1
    have hsub : dep a ⊆ (supp a).biUnion fib := fun a' ha' ↦ by
      obtain ⟨hne, hndisj⟩ := (Finset.mem_filter.mp ha').2
      obtain ⟨b, hb_a, hb_a'⟩ := Finset.not_disjoint_iff.mp hndisj
      exact Finset.mem_biUnion.mpr ⟨b, hb_a, Finset.mem_filter.mpr
        ⟨Finset.mem_univ a', hne, (Finset.mem_filter.mp hb_a').2⟩⟩
    have hfib_le : ∀ b ∈ supp a, #(fib b) ≤ ΔB - 1 := fun b hb ↦ by
      have ha_mem : a.1 ∈ G.neighborFinset b.1 :=
        (mem_neighborFinset G b.1 a.1).mpr (Finset.mem_filter.mp hb).2.symm
      have hinj : #(fib b) ≤ #((G.neighborFinset b.1).erase a.1) :=
        Finset.card_le_card_of_injOn Subtype.val
          (fun a' ha' ↦ Finset.mem_erase.mpr
            ⟨fun hv ↦ (Finset.mem_filter.mp ha').2.1 (Subtype.ext hv),
              (mem_neighborFinset G b.1 a'.1).mpr (Finset.mem_filter.mp ha').2.2.symm⟩)
          (fun _ _ _ _ heq ↦ Subtype.ext heq)
      rw [Finset.card_erase_of_mem ha_mem, G.card_neighborFinset_eq_degree b.1] at hinj
      exact hinj.trans (Nat.sub_le_sub_right (hdegB b.1 b.2) 1)
    calc #(dep a) ≤ ∑ b ∈ supp a, #(fib b) :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ supp a, (ΔB - 1) := Finset.sum_le_sum hfib_le
      _ = #(supp a) * (ΔB - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ΔA * (ΔB - 1) := Nat.mul_le_mul_right _ (hsupp_card a)
  let r : ℝ := 1 - 1 / (kB : ℝ)
  have hkB_real : (0 : ℝ) < kB := Nat.cast_pos.mpr hkB
  have hkA_real : (0 : ℝ) < kA := Nat.cast_pos.mpr hkA
  have hr_pos : 0 < r := sub_pos.mpr ((div_lt_one hkB_real).mpr (by exact_mod_cast hkB_ge2))
  have hr_lt1 : r < 1 := by dsimp only [r]; linarith [one_div_pos.mpr hkB_real]
  let p : ℝ := (1 - r ^ ((ΔA : ℝ) * min 1 ((kB : ℝ) / kA))) ^ kA
  have hp0 : 0 ≤ p :=
    pow_nonneg (sub_nonneg.mpr (Real.rpow_le_one hr_pos.le hr_lt1.le (by positivity))) kA
  have hprob : ∀ a : A, Finset.uniformProb (bad a) ≤ p := fun a ↦ by
    let S := L a.1
    have hS_card : #S = kA := hL.1 a.1 a.2
    have hS_pos : 0 < #S := hS_card ▸ hkA
    let m : ℕ → ℕ := fun x ↦ #((supp a).filter fun b ↦ x ∈ L b.1)
    have hcorr := uniformProb_hitsAll_le_prod (fun b : B ↦ L b.1) eb (supp a) S
    have hsum_m_le1 : ∑ x ∈ S, m x ≤ kA * ΔA := by
      calc ∑ x ∈ S, m x ≤ ∑ _x ∈ S, ΔA :=
            Finset.sum_le_sum fun _ _ ↦ (Finset.card_filter_le _ _).trans (hsupp_card a)
        _ = kA * ΔA := by rw [Finset.sum_const, smul_eq_mul, hS_card]
    have hsum_m_le2 : ∑ x ∈ S, m x ≤ ΔA * kB := by
      have hswap : ∑ x ∈ S, m x = ∑ b ∈ supp a, #(S.filter fun x ↦ x ∈ L b.1) := by
        simp only [m, Finset.card_filter]; exact Finset.sum_comm
      rw [hswap]
      calc ∑ b ∈ supp a, #(S.filter fun x ↦ x ∈ L b.1)
          ≤ ∑ b ∈ supp a, #(L b.1) :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_le_card fun _ hx ↦ (Finset.mem_filter.mp hx).2
        _ = #(supp a) * kB := by
            rw [Finset.sum_congr rfl fun b _ ↦ hL.2 b.1 b.2, Finset.sum_const, smul_eq_mul]
        _ ≤ ΔA * kB := Nat.mul_le_mul_right kB (hsupp_card a)
    let μ : ℝ := (∑ x ∈ S, (m x : ℝ)) / (kA : ℝ)
    have hμ_le : μ ≤ (ΔA : ℝ) * min 1 ((kB : ℝ) / kA) := by
      rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg ΔA), mul_one, le_min_iff]
      refine ⟨(div_le_iff₀' hkA_real).mpr (by exact_mod_cast hsum_m_le1), ?_⟩
      rw [div_le_iff₀ hkA_real]
      have hcast : ∑ x ∈ S, (m x : ℝ) ≤ (ΔA : ℝ) * (kB : ℝ) := by exact_mod_cast hsum_m_le2
      exact hcast.trans_eq (by field_simp [hkA_real.ne'])
    have hamgm : ∏ x ∈ S, (1 - r ^ (m x)) ≤ ((∑ x ∈ S, (1 - r ^ (m x))) / (kA : ℝ)) ^ kA := by
      simpa [hS_card] using prod_le_arith_mean_pow S hS_pos (fun x ↦ 1 - r ^ (m x))
        (fun _ _ ↦ sub_nonneg.mpr (pow_le_one₀ hr_pos.le hr_lt1.le))
    have hjensen : r ^ μ ≤ (∑ x ∈ S, r ^ (m x)) / (kA : ℝ) := by
      simpa [Real.rpow_natCast, hS_card] using
        rpow_arith_mean_le S hS_pos hr_pos (fun x ↦ (m x : ℝ))
    have harith_le : (∑ x ∈ S, (1 - r ^ (m x))) / (kA : ℝ) ≤
        1 - r ^ ((ΔA : ℝ) * min 1 ((kB : ℝ) / kA)) := by
      have hsplit : (∑ x ∈ S, (1 - r ^ (m x))) / (kA : ℝ) =
          1 - (∑ x ∈ S, r ^ (m x)) / (kA : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, hS_card, nsmul_eq_mul, mul_one, sub_div,
          div_self hkA_real.ne']
      linarith [Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt1.le hμ_le]
    have harith_nn : 0 ≤ (∑ x ∈ S, (1 - r ^ (m x))) / (kA : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sub_nonneg.mpr (pow_le_one₀ hr_pos.le hr_lt1.le))
        hkA_real.le
    exact hcorr.trans (hamgm.trans (pow_le_pow_left₀ harith_nn harith_le kA))
  have hlll : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1 := by
    have hd_cast : (d : ℝ) + 1 = (ΔA : ℝ) * ((ΔB : ℝ) - 1) + 1 := by
      dsimp only [d]; push_cast; rw [Nat.cast_sub hΔB, Nat.cast_one]
    rw [hd_cast]; linarith
  obtain ⟨f, hf⟩ := exists_forall_not_of_symmetricLLL supp bad dep p d hp0 hloc hdep hdeg hprob
    hlll
  have hex_good : ∀ a : A, ∃ x ∈ L a.1, ∀ b ∈ supp a, (eb b (f b)).1 ≠ x := fun a ↦ by
    have hnot := hf a; dsimp only [bad] at hnot; push Not at hnot; exact hnot
  exact IsBipartiteWith.hasListColoring_of_partChoices hBip hcov
    (fun a ↦ (hex_good a).choose) (fun b ↦ (eb b (f b)).1)
    (fun a ↦ (hex_good a).choose_spec.1) (fun b ↦ (eb b _).2)
    (fun a b hadj ↦ ((hex_good a).choose_spec.2 b
      (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hadj⟩)).symm)

/-- **Alon--Cambie--Kang bipartite choosability lemma**: if `0 < kA`, `0 < kB`, and either the
transversal LLL inequality `(e * kA * ΔB) ^ (1 / kA) * ΔA ≤ kB` or the coupon-collector LLL
inequality `e * (ΔA * (ΔB - 1) + 1) * (1 - (1 - 1 / kB) ^ (ΔA * min 1 (kB / kA))) ^ kA ≤ 1` holds,
then any finite bipartite graph `G` with bipartition `A ∪ B = Set.univ` and partwise maximum
degrees at most `ΔA` on `A` and `ΔB` on `B` is `(kA, kB)`-choosable. -/
theorem IsBipartiteWith.isBipartiteChoosable_of_ack_lll {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Set V} {ΔA ΔB kA kB : ℕ}
    (hkA : 0 < kA) (hkB : 0 < kB)
    (hBip : G.IsBipartiteWith A B) (hcov : A ∪ B = Set.univ)
    (hdegA : ∀ v ∈ A, G.degree v ≤ ΔA) (hdegB : ∀ v ∈ B, G.degree v ≤ ΔB)
    (hcond : (Real.exp 1 * kA * ΔB) ^ ((1 : ℝ) / kA) * ΔA ≤ kB ∨
      Real.exp 1 * ((ΔA : ℝ) * ((ΔB : ℝ) - 1) + 1) *
        (1 - (1 - 1 / (kB : ℝ)) ^ ((ΔA : ℝ) * min 1 ((kB : ℝ) / kA))) ^ kA ≤ 1) :
    IsBipartiteChoosable G A B kA kB := by
  rcases hcond with htrans | hcoupon
  · exact IsBipartiteWith.isBipartiteChoosable_of_ack_transversals hkA hkB hBip hcov hdegA hdegB
      htrans
  · exact IsBipartiteWith.isBipartiteChoosable_of_ack_coupon hkA hkB hBip hcov hdegA hdegB hcoupon

end AlonCambieKangLLL

/-! ### 4. Table Evaluations and Asymmetric Half-Degree Choosability Regimes -/

section AsymmetricRegimes

/-- Exact integer ceiling values `⌈(e * kA * (2 * ΔA) ^ kA) ^ (1 / (kA - 1))⌉₊` (where
`kA = ⌈ΔA / 2⌉₊ + 1`) for `2 ≤ ΔA ≤ 55`, and `0` outside `{2, ..., 55}`. -/
def ackTableOne : ℕ → ℕ
  | 2 => 87 | 3 => 42 | 4 => 65 | 5 => 48 | 6 => 61 | 7 => 52 | 8 => 62 | 9 => 57 | 10 => 64
  | 11 => 61 | 12 => 67 | 13 => 65 | 14 => 70 | 15 => 69 | 16 => 74 | 17 => 73 | 18 => 78
  | 19 => 77 | 20 => 82 | 21 => 81 | 22 => 86 | 23 => 86 | 24 => 90 | 25 => 90 | 26 => 94
  | 27 => 94 | 28 => 98 | 29 => 98 | 30 => 102 | 31 => 102 | 32 => 106 | 33 => 107 | 34 => 110
  | 35 => 111 | 36 => 114 | 37 => 115 | 38 => 118 | 39 => 119 | 40 => 122 | 41 => 123 | 42 => 127
  | 43 => 128 | 44 => 131 | 45 => 132 | 46 => 135 | 47 => 136 | 48 => 139 | 49 => 140 | 50 => 143
  | 51 => 144 | 52 => 147 | 53 => 148 | 54 => 151 | 55 => 153
  | _ => 0

lemma ackTableOne_def (n : ℕ) :
    ackTableOne n = match n with
      | 2 => 87 | 3 => 42 | 4 => 65 | 5 => 48 | 6 => 61 | 7 => 52 | 8 => 62 | 9 => 57 | 10 => 64
      | 11 => 61 | 12 => 67 | 13 => 65 | 14 => 70 | 15 => 69 | 16 => 74 | 17 => 73 | 18 => 78
      | 19 => 77 | 20 => 82 | 21 => 81 | 22 => 86 | 23 => 86 | 24 => 90 | 25 => 90 | 26 => 94
      | 27 => 94 | 28 => 98 | 29 => 98 | 30 => 102 | 31 => 102 | 32 => 106 | 33 => 107
      | 34 => 110 | 35 => 111 | 36 => 114 | 37 => 115 | 38 => 118 | 39 => 119 | 40 => 122
      | 41 => 123 | 42 => 127 | 43 => 128 | 44 => 131 | 45 => 132 | 46 => 135 | 47 => 136
      | 48 => 139 | 49 => 140 | 50 => 143 | 51 => 144 | 52 => 147 | 53 => 148 | 54 => 151
      | 55 => 153 | _ => 0 := rfl

private lemma exp_one_rational_bounds :
    (271828 : ℝ) / 100000 < Real.exp 1 ∧ Real.exp 1 < (271829 : ℝ) / 100000 :=
  ⟨by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩

private lemma ackTableOne_nat_bounds :
    ∀ ΔA ∈ Finset.Icc 2 55,
      let kA := (ΔA + 1) / 2 + 1
      let t := ackTableOne ΔA
      1 ≤ t ∧ (t - 1) ^ (kA - 1) * 100000 < 271828 * kA * (2 * ΔA) ^ kA ∧
        271829 * kA * (2 * ΔA) ^ kA ≤ t ^ (kA - 1) * 100000 := by
  decide

/-- Every entry `ackTableOne ΔA` for `2 ≤ ΔA ≤ 55` equals the exact ceiling
`⌈(e * kA * (2 * ΔA) ^ kA) ^ (1 / (kA - 1))⌉₊` with `kA = ⌈ΔA / 2⌉₊ + 1`. -/
theorem ceil_ackTransversalBound_eq_ackTableOne :
    ∀ ΔA ∈ Finset.Icc (2 : ℕ) 55,
      let kA : ℕ := ⌈(ΔA : ℝ) / 2⌉₊ + 1
      ⌈(Real.exp 1 * kA * (2 * (ΔA : ℝ)) ^ kA) ^ ((1 : ℝ) / ((kA : ℝ) - 1))⌉₊ =
        ackTableOne ΔA := by
  intro ΔA hmem
  dsimp only
  obtain ⟨ht_pos, hlo_nat, hhi_nat⟩ := ackTableOne_nat_bounds ΔA hmem
  obtain ⟨h2, _⟩ := Finset.mem_Icc.mp hmem
  let kA : ℕ := ⌈(ΔA : ℝ) / 2⌉₊ + 1
  have hkA_eq : kA = (ΔA + 1) / 2 + 1 := by dsimp only [kA]; rw [ceil_half_nat_eq]
  let m : ℕ := kA - 1
  have hm_pos : 0 < m := by omega
  have hm_cast : (m : ℝ) = (kA : ℝ) - 1 := by
    dsimp only [m]; rw [Nat.cast_sub (by omega : 1 ≤ kA), Nat.cast_one]
  let t : ℕ := ackTableOne ΔA
  let a : ℝ := Real.exp 1 * (kA : ℝ) * (2 * (ΔA : ℝ)) ^ kA
  have ha_pos : 0 < a := by positivity
  obtain ⟨he_lo, he_hi⟩ := exp_one_rational_bounds
  have hlo_cast : ((t - 1 : ℕ) : ℝ) ^ m * 100000 < 271828 * (kA : ℝ) * (2 * (ΔA : ℝ)) ^ kA := by
    rw [← hkA_eq] at hlo_nat; exact_mod_cast hlo_nat
  have hhi_cast : 271829 * (kA : ℝ) * (2 * (ΔA : ℝ)) ^ kA ≤ (t : ℝ) ^ m * 100000 := by
    rw [← hkA_eq] at hhi_nat; exact_mod_cast hhi_nat
  have hfac_pos : 0 < (kA : ℝ) * (2 * (ΔA : ℝ)) ^ kA := by positivity
  have hlo_a : ((t - 1 : ℕ) : ℝ) ^ m < a := by
    have h1 : (271828 : ℝ) / 100000 * ((kA : ℝ) * (2 * (ΔA : ℝ)) ^ kA) < a := by
      dsimp only [a]; nlinarith
    linarith
  have hhi_a : a ≤ (t : ℝ) ^ m := by
    have h1 : a < (271829 : ℝ) / 100000 * ((kA : ℝ) * (2 * (ΔA : ℝ)) ^ kA) := by
      dsimp only [a]; nlinarith
    linarith
  change ⌈a ^ ((1 : ℝ) / ((kA : ℝ) - 1))⌉₊ = t
  rw [← hm_cast, Nat.ceil_eq_iff (by omega : t ≠ 0)]
  have hx_pow : (a ^ ((1 : ℝ) / (m : ℝ))) ^ m = a := by
    have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le, one_div_mul_cancel hm_real.ne',
      Real.rpow_one]
  refine ⟨?_, le_of_pow_le_pow_left₀ hm_pos.ne' (Nat.cast_nonneg t) (by rw [hx_pow]; exact hhi_a)⟩
  by_contra hle; push Not at hle
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg ha_pos.le _) hle m
  rw [hx_pow] at hpow
  linarith

/-- Every entry `ackTableOne ΔA` for `2 ≤ ΔA ≤ 55` is at most `153`. -/
theorem ackTableOne_le_153 : ∀ ΔA ∈ Finset.Icc 2 55, ackTableOne ΔA ≤ 153 := by
  decide

private lemma bernoulli_nonneg {x : ℝ} (hx : 0 ≤ x) : ∀ m : ℕ, 1 + (m : ℝ) * x ≤ (1 + x) ^ m
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right (bernoulli_nonneg hx m) (by linarith : 0 ≤ 1 + x)
    have hmx : 0 ≤ (m : ℝ) * x ^ 2 := by positivity
    nlinarith

private lemma one_sub_two_div_pow_mono :
    ∀ {m n : ℕ}, 1 ≤ m → m ≤ n →
      (1 - 2 / ((m : ℝ) + 2)) ^ (m + 3) ≤ (1 - 2 / ((n : ℝ) + 2)) ^ (n + 3) := by
  intro m n hm hmn
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih =>
    refine ih.trans ?_
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hm.trans hmk))
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by linarith
    have hk3_pos : (0 : ℝ) < (k : ℝ) + 3 := by linarith
    have ha_k : 1 - 2 / ((k : ℝ) + 2) = (k : ℝ) / ((k : ℝ) + 2) := by field_simp; ring
    have ha_k1 : 1 - 2 / (((k + 1 : ℕ) : ℝ) + 2) = ((k : ℝ) + 1) / ((k : ℝ) + 3) := by
      push_cast; field_simp; ring
    rw [ha_k, ha_k1]
    have hquot : (((k : ℝ) + 1) / ((k : ℝ) + 3)) / ((k : ℝ) / ((k : ℝ) + 2)) =
        1 + 2 / ((k : ℝ) * ((k : ℝ) + 3)) := by field_simp; ring
    have hbern := bernoulli_nonneg (x := 2 / ((k : ℝ) * ((k : ℝ) + 3))) (by positivity) (k + 3)
    have hlin : 1 + ((k + 3 : ℕ) : ℝ) * (2 / ((k : ℝ) * ((k : ℝ) + 3))) =
        ((k : ℝ) + 2) / (k : ℝ) := by push_cast; field_simp
    rw [hlin, ← hquot, div_pow] at hbern
    have hcomp : ((k : ℝ) + 3) / ((k : ℝ) + 1) ≤ ((k : ℝ) + 2) / (k : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) hk_pos]; nlinarith
    have hden_pos : 0 < ((k : ℝ) / ((k : ℝ) + 2)) ^ (k + 3) := pow_pos (by positivity) _
    have hstep := (le_div_iff₀ hden_pos).mp (hcomp.trans hbern)
    have hmul := mul_le_mul_of_nonneg_right hstep
      (show 0 ≤ ((k : ℝ) + 1) / ((k : ℝ) + 3) by positivity)
    have hlhs : ((k : ℝ) + 3) / ((k : ℝ) + 1) * ((k : ℝ) / ((k : ℝ) + 2)) ^ (k + 3) *
        (((k : ℝ) + 1) / ((k : ℝ) + 3)) = ((k : ℝ) / ((k : ℝ) + 2)) ^ (k + 3) := by field_simp
    rwa [hlhs, ← pow_succ] at hmul

private lemma quad_mul_pow_0874_anti :
    ∀ {q : ℕ}, 83 ≤ q →
      ((2 * q : ℝ) ^ 2) * (874 / 1000 : ℝ) ^ (q + 1) ≤
        ((166 : ℝ) ^ 2) * (874 / 1000 : ℝ) ^ 84 := by
  intro q hq
  induction hq with
  | refl => norm_num
  | @step m hm ih =>
    refine le_trans ?_ ih
    have hm_real : (83 : ℝ) ≤ m := Nat.cast_le.mpr hm
    have hratio : ((m : ℝ) + 1) ^ 2 * (874 / 1000 : ℝ) ≤ (m : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((m : ℝ) - 83)]
    calc (2 * ((m + 1 : ℕ) : ℝ)) ^ 2 * (874 / 1000 : ℝ) ^ (m + 1 + 1)
        = (4 * (874 / 1000 : ℝ) ^ (m + 1)) * (((m : ℝ) + 1) ^ 2 * (874 / 1000 : ℝ)) := by
          push_cast; rw [pow_succ]; ring
      _ ≤ (4 * (874 / 1000 : ℝ) ^ (m + 1)) * (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (2 * (m : ℝ)) ^ 2 * (874 / 1000 : ℝ) ^ (m + 1) := by ring

/-- Analytic verification of the Alon--Cambie--Kang coupon-collector condition for
`165 ≤ ΔA`, `56 ≤ ΔB`, and `ΔB ≤ ΔA` with `kA = ⌈ΔA / 2⌉₊ + 1` and `kB = ⌈ΔB / 2⌉₊ + 1`. -/
theorem ack_coupon_le_one_of_165_le_of_56_le {ΔA ΔB : ℕ}
    (hΔA : 165 ≤ ΔA) (hΔB : 56 ≤ ΔB) (hle : ΔB ≤ ΔA) :
    let kA : ℕ := ⌈(ΔA : ℝ) / 2⌉₊ + 1
    let kB : ℕ := ⌈(ΔB : ℝ) / 2⌉₊ + 1
    Real.exp 1 * ((ΔA : ℝ) * ((ΔB : ℝ) - 1) + 1) *
      (1 - (1 - 1 / (kB : ℝ)) ^ ((ΔA : ℝ) * min 1 ((kB : ℝ) / kA))) ^ kA ≤ 1 := by
  dsimp only
  let kA : ℕ := ⌈(ΔA : ℝ) / 2⌉₊ + 1
  let kB : ℕ := ⌈(ΔB : ℝ) / 2⌉₊ + 1
  have hkB_le_kA : kB ≤ kA := by dsimp only [kA, kB]; gcongr
  have hkA_pos : (0 : ℝ) < kA := by positivity
  have hkB_pos : (0 : ℝ) < kB := by positivity
  have hmin : min 1 ((kB : ℝ) / kA) = (kB : ℝ) / kA :=
    min_eq_right ((div_le_one hkA_pos).mpr (Nat.cast_le.mpr hkB_le_kA))
  have hkB_hi : (kB : ℝ) ≤ (ΔB : ℝ) / 2 + 3 / 2 := by
    dsimp only [kB]; rw [ceil_half_nat_eq]
    have hdiv_r : (2 : ℝ) * (((ΔB + 1) / 2 : ℕ) : ℝ) ≤ (ΔB : ℝ) + 1 := by
      exact_mod_cast Nat.mul_div_le (ΔB + 1) 2
    push_cast; linarith
  have hkA_lo : (ΔA : ℝ) / 2 < kA := by
    have hle_c : (ΔA : ℝ) / 2 ≤ ⌈(ΔA : ℝ) / 2⌉₊ := Nat.le_ceil _
    dsimp only [kA]; push_cast; linarith
  have hΔA_pos : (0 : ℝ) < ΔA := by positivity
  have hexp_le : (ΔA : ℝ) * min 1 ((kB : ℝ) / kA) ≤ (ΔB : ℝ) + 3 := by
    rw [hmin]
    calc (ΔA : ℝ) * ((kB : ℝ) / kA)
        ≤ (ΔA : ℝ) * (((ΔB : ℝ) / 2 + 3 / 2) / ((ΔA : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hkB_hi (by positivity) hkA_lo.le)
            hΔA_pos.le
      _ = (ΔB : ℝ) + 3 := by field_simp [hΔA_pos.ne']
  have hkB_lo : ((ΔB : ℝ) + 2) / 2 ≤ kB := by
    have hle_c : (ΔB : ℝ) / 2 ≤ ⌈(ΔB : ℝ) / 2⌉₊ := Nat.le_ceil _
    dsimp only [kB]; push_cast; linarith
  have hbase_lo : 1 - 2 / ((ΔB : ℝ) + 2) ≤ 1 - 1 / (kB : ℝ) := by
    have h := one_div_le_one_div_of_le (show 0 < ((ΔB : ℝ) + 2) / 2 by positivity) hkB_lo
    have hrew : 1 / (((ΔB : ℝ) + 2) / 2) = 2 / ((ΔB : ℝ) + 2) := by field_simp
    linarith
  have hbase56_pos : 0 < 1 - 2 / ((ΔB : ℝ) + 2) := by
    have hB_r : (56 : ℝ) ≤ ΔB := Nat.cast_le.mpr hΔB
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hr_lt1 : 1 - 1 / (kB : ℝ) < 1 := by linarith [one_div_pos.mpr hkB_pos]
  have hrpow_ge :
      (1 - 2 / ((ΔB : ℝ) + 2)) ^ (ΔB + 3) ≤
        (1 - 1 / (kB : ℝ)) ^ ((ΔA : ℝ) * min 1 ((kB : ℝ) / kA)) := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge (hbase56_pos.trans_le hbase_lo) hr_lt1.le hexp_le
    have h2 : (1 - 2 / ((ΔB : ℝ) + 2)) ^ ((ΔB : ℝ) + 3) ≤
        (1 - 1 / (kB : ℝ)) ^ ((ΔB : ℝ) + 3) :=
      Real.rpow_le_rpow hbase56_pos.le hbase_lo (by positivity)
    have h2_eq : (1 - 2 / ((ΔB : ℝ) + 2)) ^ (ΔB + 3) =
        (1 - 2 / ((ΔB : ℝ) + 2)) ^ ((ΔB : ℝ) + 3) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    exact (h2_eq.trans_le h2).trans h1
  have hmono56 : (28 / 29 : ℝ) ^ 59 ≤ (1 - 2 / ((ΔB : ℝ) + 2)) ^ (ΔB + 3) := by
    have h := one_sub_two_div_pow_mono (m := 56) (n := ΔB) (by omega) hΔB
    have h56 : (1 - 2 / (((56 : ℕ) : ℝ) + 2)) ^ (56 + 3) = (28 / 29 : ℝ) ^ 59 := by
      congr 1; norm_num
    rwa [h56] at h
  have h0126 : (126 / 1000 : ℝ) < (28 / 29 : ℝ) ^ 59 := by norm_num
  have hfactor_le :
      1 - (1 - 1 / (kB : ℝ)) ^ ((ΔA : ℝ) * min 1 ((kB : ℝ) / kA)) ≤ 874 / 1000 := by
    linarith [hmono56.trans hrpow_ge]
  have hfactor_nn : 0 ≤ 1 - (1 - 1 / (kB : ℝ)) ^ ((ΔA : ℝ) * min 1 ((kB : ℝ) / kA)) :=
    sub_nonneg.mpr (Real.rpow_le_one (hbase56_pos.trans_le hbase_lo).le hr_lt1.le (by positivity))
  have hdeg_sq : (ΔA : ℝ) * ((ΔB : ℝ) - 1) + 1 ≤ (ΔA : ℝ) ^ 2 := by
    have hle_r : (ΔB : ℝ) ≤ ΔA := Nat.cast_le.mpr hle
    have h1_r : (1 : ℝ) ≤ ΔA := by exact_mod_cast (by omega : 1 ≤ ΔA)
    nlinarith
  let q : ℕ := ⌈(ΔA : ℝ) / 2⌉₊
  have hq_eq : q = (ΔA + 1) / 2 := ceil_half_nat_eq ΔA
  have hq_ge83 : 83 ≤ q := by omega
  have hΔA_le_2q : (ΔA : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast (by omega : ΔA ≤ 2 * q)
  obtain ⟨_, he_hi⟩ := exp_one_rational_bounds
  calc Real.exp 1 * ((ΔA : ℝ) * ((ΔB : ℝ) - 1) + 1) *
        (1 - (1 - 1 / (kB : ℝ)) ^ ((ΔA : ℝ) * min 1 ((kB : ℝ) / kA))) ^ kA
      ≤ Real.exp 1 * (ΔA : ℝ) ^ 2 * (874 / 1000 : ℝ) ^ kA :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdeg_sq (Real.exp_pos 1).le)
          (pow_le_pow_left₀ hfactor_nn hfactor_le kA) (pow_nonneg hfactor_nn kA) (by positivity)
    _ ≤ Real.exp 1 * ((2 * (q : ℝ)) ^ 2 * (874 / 1000 : ℝ) ^ (q + 1)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΔA_pos.le hΔA_le_2q 2) (by positivity))
          (Real.exp_pos 1).le
    _ ≤ Real.exp 1 * ((166 : ℝ) ^ 2 * (874 / 1000 : ℝ) ^ 84) :=
        mul_le_mul_of_nonneg_left (quad_mul_pow_0874_anti hq_ge83) (Real.exp_pos 1).le
    _ ≤ (271829 : ℝ) / 100000 * ((166 : ℝ) ^ 2 * (874 / 1000 : ℝ) ^ 84) :=
        mul_le_mul_of_nonneg_right he_hi.le (by positivity)
    _ ≤ 1 := by norm_num

/-- Analytic verification of the Alon--Cambie--Kang transversal condition for `2 ≤ ΔA ≤ 55` and
`153 ≤ ΔB` with `kA = ⌈ΔA / 2⌉₊ + 1` and `kB = ⌈ΔB / 2⌉₊ + 1`. -/
theorem ack_transversals_of_two_le_of_le_55_of_153_le {ΔA ΔB : ℕ}
    (h2 : 2 ≤ ΔA) (h55 : ΔA ≤ 55) (h153 : 153 ≤ ΔB) :
    let kA : ℕ := ⌈(ΔA : ℝ) / 2⌉₊ + 1
    let kB : ℕ := ⌈(ΔB : ℝ) / 2⌉₊ + 1
    (Real.exp 1 * kA * ΔB) ^ ((1 : ℝ) / kA) * ΔA ≤ kB := by
  dsimp only
  let kA : ℕ := ⌈(ΔA : ℝ) / 2⌉₊ + 1
  let kB : ℕ := ⌈(ΔB : ℝ) / 2⌉₊ + 1
  have hmem : ΔA ∈ Finset.Icc (2 : ℕ) 55 := Finset.mem_Icc.mpr ⟨h2, h55⟩
  have hceil_le :
      ⌈(Real.exp 1 * (kA : ℝ) * (2 * (ΔA : ℝ)) ^ kA) ^ ((1 : ℝ) / ((kA : ℝ) - 1))⌉₊ ≤ ΔB := by
    rw [ceil_ackTransversalBound_eq_ackTableOne ΔA hmem]
    exact (ackTableOne_le_153 ΔA hmem).trans h153
  have hrpow_le_B :
      (Real.exp 1 * (kA : ℝ) * (2 * (ΔA : ℝ)) ^ kA) ^ ((1 : ℝ) / ((kA : ℝ) - 1)) ≤ ΔB :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
  have hkA_ge2 : 2 ≤ kA := by
    have hkA_eq : kA = (ΔA + 1) / 2 + 1 := by dsimp only [kA]; rw [ceil_half_nat_eq]
    omega
  have hm_cast : ((kA - 1 : ℕ) : ℝ) = (kA : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ kA), Nat.cast_one]
  have hbase1_pos : 0 < Real.exp 1 * (kA : ℝ) * (2 * (ΔA : ℝ)) ^ kA := by positivity
  have hpow_m : Real.exp 1 * (kA : ℝ) * (2 * (ΔA : ℝ)) ^ kA ≤ (ΔB : ℝ) ^ (kA - 1) := by
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg hbase1_pos.le _) hrpow_le_B (kA - 1)
    have hm_real : (0 : ℝ) < (kA : ℝ) - 1 := by
      linarith [show (2 : ℝ) ≤ kA by exact_mod_cast hkA_ge2]
    rwa [← Real.rpow_natCast, hm_cast, ← Real.rpow_mul hbase1_pos.le,
      one_div_mul_cancel hm_real.ne', Real.rpow_one] at hp
  have hmul_B : (Real.exp 1 * (kA : ℝ) * (ΔB : ℝ)) * (2 * (ΔA : ℝ)) ^ kA ≤ (ΔB : ℝ) ^ kA := by
    have h := mul_le_mul_of_nonneg_right hpow_m (Nat.cast_nonneg ΔB)
    have hpow_succ : (ΔB : ℝ) ^ (kA - 1) * (ΔB : ℝ) = (ΔB : ℝ) ^ kA := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ kA)]
    linarith
  have hlhs_pow :
      ((Real.exp 1 * (kA : ℝ) * (ΔB : ℝ)) ^ ((1 : ℝ) / (kA : ℝ)) * (ΔA : ℝ)) ^ kA ≤
        ((ΔB : ℝ) / 2) ^ kA := by
    have hkA_real : (0 : ℝ) < kA := by positivity
    rw [mul_pow, ← Real.rpow_natCast ((Real.exp 1 * (kA : ℝ) * (ΔB : ℝ)) ^ _),
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hkA_real.ne', Real.rpow_one, div_pow,
      le_div_iff₀ (by positivity)]
    calc Real.exp 1 * (kA : ℝ) * (ΔB : ℝ) * (ΔA : ℝ) ^ kA * (2 : ℝ) ^ kA
        = (Real.exp 1 * (kA : ℝ) * (ΔB : ℝ)) * (2 * (ΔA : ℝ)) ^ kA := by rw [mul_pow]; ring
      _ ≤ (ΔB : ℝ) ^ kA := hmul_B
  have hle_half : (Real.exp 1 * (kA : ℝ) * (ΔB : ℝ)) ^ ((1 : ℝ) / (kA : ℝ)) * (ΔA : ℝ) ≤
      (ΔB : ℝ) / 2 :=
    le_of_pow_le_pow_left₀ (by omega : kA ≠ 0) (by positivity) hlhs_pow
  have hc : (ΔB : ℝ) / 2 ≤ ⌈(ΔB : ℝ) / 2⌉₊ := Nat.le_ceil _
  have hkB_ge : (ΔB : ℝ) / 2 ≤ ((⌈(ΔB : ℝ) / 2⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact hle_half.trans hkB_ge

/-- Asymmetric half-degree bipartite choosability derived purely from the Alon--Cambie--Kang
Lovász Local Lemma criterion: any finite bipartite graph `G` with bipartition `A ∪ B = Set.univ`
and partwise maximum degrees at most `ΔA` on `A` and `ΔB` on `B` is
`(⌈ΔA / 2⌉₊ + 1, ⌈ΔB / 2⌉₊ + 1)`-choosable whenever `(165 ≤ ΔA ∧ 56 ≤ ΔB ∧ ΔB ≤ ΔA)`,
`(ΔA ≤ 55 ∧ 153 ≤ ΔB)`, or either symmetric condition with `ΔA` and `ΔB` exchanged holds. -/
theorem IsBipartiteWith.isBipartiteChoosable_ceil_half_add_one_of_asym {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Set V} {ΔA ΔB : ℕ}
    (hBip : G.IsBipartiteWith A B) (hcov : A ∪ B = Set.univ)
    (hdegA : ∀ v ∈ A, G.degree v ≤ ΔA) (hdegB : ∀ v ∈ B, G.degree v ≤ ΔB)
    (hasym : (165 ≤ ΔA ∧ 56 ≤ ΔB ∧ ΔB ≤ ΔA) ∨ (ΔA ≤ 55 ∧ 153 ≤ ΔB) ∨
      (165 ≤ ΔB ∧ 56 ≤ ΔA ∧ ΔA ≤ ΔB) ∨ (ΔB ≤ 55 ∧ 153 ≤ ΔA)) :
    IsBipartiteChoosable G A B (⌈(ΔA : ℝ) / 2⌉₊ + 1) (⌈(ΔB : ℝ) / 2⌉₊ + 1) := by
  have hcore : ∀ {G' : SimpleGraph V} [DecidableRel G'.Adj] {A' B' : Set V} {dA dB : ℕ},
      G'.IsBipartiteWith A' B' → A' ∪ B' = Set.univ →
      (∀ v ∈ A', G'.degree v ≤ dA) → (∀ v ∈ B', G'.degree v ≤ dB) →
      ((165 ≤ dA ∧ 56 ≤ dB ∧ dB ≤ dA) ∨ (dA ≤ 55 ∧ 153 ≤ dB)) →
      IsBipartiteChoosable G' A' B' (⌈(dA : ℝ) / 2⌉₊ + 1) (⌈(dB : ℝ) / 2⌉₊ + 1) := by
    intro G' _ A' B' dA dB hB' hcov' hdA hdB hcond
    rcases hcond with ⟨h165, h56, hle⟩ | ⟨h55, h153⟩
    · exact IsBipartiteWith.isBipartiteChoosable_of_ack_lll (Nat.succ_pos _) (Nat.succ_pos _)
        hB' hcov' hdA hdB (Or.inr (ack_coupon_le_one_of_165_le_of_56_le h165 h56 hle))
    · rcases lt_or_ge dA 2 with hdA_lt2 | hdA_ge2
      · exact IsBipartiteWith.isBipartiteChoosable_of_lt_left hB' hcov' hdA
          (by rw [ceil_half_nat_eq]; omega) (Nat.succ_pos _)
      · exact IsBipartiteWith.isBipartiteChoosable_of_ack_lll (Nat.succ_pos _) (Nat.succ_pos _)
          hB' hcov' hdA hdB
          (Or.inl (ack_transversals_of_two_le_of_le_55_of_153_le hdA_ge2 h55 h153))
  rcases hasym with h1 | h2 | h3 | h4
  · exact hcore hBip hcov hdegA hdegB (Or.inl h1)
  · exact hcore hBip hcov hdegA hdegB (Or.inr h2)
  · exact (hcore hBip.symm (Set.union_comm A B ▸ hcov) hdegB hdegA (Or.inl h3)).symm
  · exact (hcore hBip.symm (Set.union_comm A B ▸ hcov) hdegB hdegA (Or.inr h4)).symm

/-- Non-vacuous intended-domain witness in the coupon-collector regime (`ΔA = 165`, `ΔB = 56`):
$K_{56,165}$ is `(84, 29)`-choosable via
`IsBipartiteWith.isBipartiteChoosable_ceil_half_add_one_of_asym`. -/
theorem isBipartiteChoosable_completeBipartiteGraph_56_165 :
    IsBipartiteChoosable (completeBipartiteGraph (Fin 56) (Fin 165))
      (Set.range Sum.inl) (Set.range Sum.inr) 84 29 := by
  classical
  have hBip := IsBipartiteWith.completeBipartiteGraph (Fin 56) (Fin 165)
  have h := IsBipartiteWith.isBipartiteChoosable_ceil_half_add_one_of_asym hBip
    (ΔA := 165) (ΔB := 56) Set.range_inl_union_range_inr
    (by rintro _ ⟨i, rfl⟩; rw [completeBipartiteGraph_degree_inl])
    (by rintro _ ⟨j, rfl⟩; rw [completeBipartiteGraph_degree_inr])
    (Or.inl ⟨le_rfl, le_rfl, by omega⟩)
  have hc165 : ⌈((165 : ℕ) : ℝ) / 2⌉₊ + 1 = 84 := by rw [ceil_half_nat_eq]
  have hc56 : ⌈((56 : ℕ) : ℝ) / 2⌉₊ + 1 = 29 := by rw [ceil_half_nat_eq]
  rwa [hc165, hc56] at h

/-- Non-vacuous intended-domain witness in the transversal regime (`ΔA = 55`, `ΔB = 153`):
$K_{153,55}$ is `(29, 78)`-choosable via
`IsBipartiteWith.isBipartiteChoosable_ceil_half_add_one_of_asym`. -/
theorem isBipartiteChoosable_completeBipartiteGraph_153_55 :
    IsBipartiteChoosable (completeBipartiteGraph (Fin 153) (Fin 55))
      (Set.range Sum.inl) (Set.range Sum.inr) 29 78 := by
  classical
  have hBip := IsBipartiteWith.completeBipartiteGraph (Fin 153) (Fin 55)
  have h := IsBipartiteWith.isBipartiteChoosable_ceil_half_add_one_of_asym hBip
    (ΔA := 55) (ΔB := 153) Set.range_inl_union_range_inr
    (by rintro _ ⟨i, rfl⟩; rw [completeBipartiteGraph_degree_inl])
    (by rintro _ ⟨j, rfl⟩; rw [completeBipartiteGraph_degree_inr])
    (Or.inr (Or.inl ⟨le_rfl, le_rfl⟩))
  have hc55 : ⌈((55 : ℕ) : ℝ) / 2⌉₊ + 1 = 29 := by rw [ceil_half_nat_eq]
  have hc153 : ⌈((153 : ℕ) : ℝ) / 2⌉₊ + 1 = 78 := by rw [ceil_half_nat_eq]
  rwa [hc55, hc153] at h

end AsymmetricRegimes

end Papers.arxiv_2309_10876
