/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinxin Ma, Hongliang Lu, "A
   characterization on orientations of graphs avoiding given lists on out-degrees",
   arXiv:2310.15650, https://arxiv.org/abs/2310.15650v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_15650/README.md.
-/

public import Papers.arxiv_2310_15650.MainTheorem

/-!
# Section 3 Corollaries and Akbari Partial Resolution

This module formalizes Section 3 corollaries and remarks of Xinxin Ma and Hongliang Lu,
*A characterization on orientations of graphs avoiding given lists on out-degrees*
(`arXiv:2310.15650v1`), and derives the upstream
`Graph.NoConsecutiveForbiddenOrientationHypothesis`:

* `corollary_1` (`\label{cor1}`, `L297-303`): connected dense pairs with
  `|F(v)| ≤ (d_G(v) - 1) / 2` admit an `H`-orientation.
* `remark_cor1` (`L307-313`): sharpening requiring `2 * |F(x)| ≤ d_G(x) + 1` with no consecutive
  forbidden values at all vertices, and `2 * |F(u)| < d_G(u)` at a single non-cut vertex `u`.
* `corollary_2` and `corollary_2_ceil` (`\label{cor2}`, `L317-319`): parity-list specialization on
  connected graphs with nonempty `H(v)`.
* `noConsecutiveForbiddenOrientationHypothesis_holds`: full multi-component deduction of
  `Graph.NoConsecutiveForbiddenOrientationHypothesis`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.15650v1`):

* Corollary `\label{cor1}` (`L297-303`): `corollary_1`.
* Remark (`L307-313`): `remark_cor1`.
* Corollary `\label{cor2}` (`L317-319`): `corollary_2`, `corollary_2_ceil`.
* Abstract / Section 1 (`L64`, `L90`): `noConsecutiveForbiddenOrientationHypothesis_holds`.

## Formalization Notes

* Abstract bound discrepancy at `main.tex:64` (`arXiv:2310.15650v1`): the corollary summary
  (fifth sentence) of the Abstract states `|F(v)| ≤ (d_G(v) + 1)/2` rather than
  `|F(v)| ≤ (d_G(v) - 1)/2`; disproved on `K₃` by `counterexample_abstract_corollary`
  (in `Witnesses.lean`) and proved in sharp form by `corollary_1` and `remark_cor1`.
-/

public section

open Finset Set Graph
open scoped Graph

namespace Papers.arxiv_2310_15650

universe u v

section ConsecutiveCounting

/-- If `∀ k ≤ d, k ∈ F ↔ k ∉ H` and `2 * F.card < d`, then `H` contains two consecutive
integers in `[0, d]`. -/
theorem exists_consecutive_of_two_mul_lt {d : ℕ} {F : Finset ℕ} {H : Set ℕ}
    (hF : ∀ k ≤ d, k ∈ F ↔ k ∉ H) (hcard : 2 * F.card < d) :
    ∃ i : ℕ, i + 1 ≤ d ∧ i ∈ H ∧ i + 1 ∈ H := by
  by_contra hno
  push Not at hno
  let f : Fin ((d + 1) / 2) → ℕ := fun j ↦ if 2 * j.1 ∈ F then 2 * j.1 else 2 * j.1 + 1
  have hf_mem : ∀ j ∈ (Finset.univ : Finset (Fin ((d + 1) / 2))), f j ∈ F := by
    intro j _
    have hj_le : 2 * j.1 + 1 ≤ d := by omega
    dsimp only [f]
    split_ifs with h2j
    · exact h2j
    · have h2j_H : 2 * j.1 ∈ H := not_not.mp ((hF (2 * j.1) (by omega)).not.mp h2j)
      have h2j1_notH : 2 * j.1 + 1 ∉ H := hno (2 * j.1) hj_le h2j_H
      exact (hF (2 * j.1 + 1) hj_le).mpr h2j1_notH
  have hf_inj : Set.InjOn f (Finset.univ : Finset (Fin ((d + 1) / 2))) := by
    intro j₁ _ j₂ _ heq
    apply Fin.ext
    have hdiv : f j₁ / 2 = f j₂ / 2 := congrArg (· / 2) heq
    dsimp only [f] at hdiv
    split_ifs at hdiv <;> omega
  have hle_card := Finset.card_le_card_of_injOn f hf_mem hf_inj
  rw [Finset.card_univ, Fintype.card_fin] at hle_card
  omega

/-- Any set containing two consecutive natural numbers cannot have fixed parity. -/
theorem not_hasFixedParity_of_consecutive {H : Set ℕ} {i : ℕ} (h0 : i ∈ H) (h1 : i + 1 ∈ H) :
    ¬ HasFixedParity H := by
  intro hpar
  rcases (hasFixedParity_def H).mp hpar with hodd | heven
  · have hi0 := ((isOddSet_def H).mp hodd).2 i h0
    have hi1 := ((isOddSet_def H).mp hodd).2 (i + 1) h1
    rw [Nat.odd_iff] at hi0 hi1
    omega
  · have hi0 := ((isEvenSet_def H).mp heven).2 i h0
    have hi1 := ((isEvenSet_def H).mp heven).2 (i + 1) h1
    rw [Nat.even_iff] at hi0 hi1
    omega

end ConsecutiveCounting

section PaperCorollaries

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- **Corollary `\label{cor1}`**: Let `(G, H)` be dense and `F(v) = [0, d_G(v)] \ H(v)` for all
`v ∈ V(G)`. If `|F(v)| ≤ (d_G(v) - 1) / 2` (exact integer form `2 * (F v).card < G.degree v.1`)
for every `v ∈ V(G)`, then `G` admits an `H`-orientation. -/
theorem corollary_1 (G : Graph α β) [G.Loopless] [Fintype E(G)] [Finite V(G)]
    {H : V(G) → Set ℕ} (hH : IsDense G H) (F : V(G) → Finset ℕ)
    (hF : ∀ v : V(G), ∀ k ≤ G.degree v.1, k ∈ F v ↔ k ∉ H v)
    (hcard : ∀ v : V(G), 2 * (F v).card < G.degree v.1) :
    HasHOrientation G H := by
  obtain ⟨v₀, hnotcut⟩ := exists_not_isCutVertex_of_connected hH.connected
  obtain ⟨i, _, hi0, hi1⟩ := exists_consecutive_of_two_mul_lt (hF v₀) (hcard v₀)
  have hnotfix : ¬ HasFixedParity (H v₀) := not_hasFixedParity_of_consecutive hi0 hi1
  by_contra hno
  exact hnotfix (lemma_2_conn_parity G hH hno v₀ hnotcut)

/-- **Remark (`L307-313`)**: Let `G` be connected and `F : V(G) → Finset ℕ` satisfy
`2 * (F x).card ≤ G.degree x.1 + 1` with no two consecutive integers in `F x ∩ [0, d_G(x)]` for
all `x ∈ V(G)`. If there exists a non-cut vertex `u ∈ V(G)` with `2 * (F u).card < G.degree u.1`,
then `G` admits an `F`-avoiding orientation. -/
theorem remark_cor1 (G : Graph α β) [G.Loopless] [Fintype E(G)] [Finite V(G)]
    (hconn : G.Connected) (F : V(G) → Finset ℕ)
    (hbound : ∀ x : V(G), 2 * (F x).card ≤ G.degree x.1 + 1)
    (hnoconsec : ∀ x : V(G), ∀ i : ℕ, i + 1 ≤ G.degree x.1 → i ∈ F x → i + 1 ∉ F x)
    (hnoncut : ∃ u : V(G), ¬ G.IsCutVertex u.1 ∧ 2 * (F u).card < G.degree u.1) :
    ∃ o : G.Orientation, o.IsAvoiding F := by
  let H : V(G) → Set ℕ := fun x ↦ {k ∈ Set.Icc 0 (G.degree x.1) | k ∉ F x}
  have hH_ne : ∀ x : V(G), (H x).Nonempty := by
    intro x
    have hlt : (F x).card < (Finset.Icc 0 (G.degree x.1)).card := by
      have hx := hbound x
      rw [Nat.card_Icc]
      omega
    have hsub_ne : (Finset.Icc 0 (G.degree x.1) \ F x).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have hc := Finset.card_le_card hempty
      omega
    obtain ⟨k, hk⟩ := hsub_ne
    rw [Finset.mem_sdiff, Finset.mem_Icc] at hk
    exact ⟨k, hk.1, hk.2⟩
  have hH_dense : IsDense G H := by
    refine ⟨hconn, hH_ne, fun x _ hk ↦ hk.1, fun x i hid hi_not ↦ ?_⟩
    have hi_Icc : i ∈ Set.Icc 0 (G.degree x.1) := ⟨Nat.zero_le _, by omega⟩
    have hiF : i ∈ F x := by
      by_contra hnotF
      exact hi_not ⟨hi_Icc, hnotF⟩
    exact ⟨⟨Nat.zero_le _, hid⟩, hnoconsec x i hid hiF⟩
  have hF_iff : ∀ v : V(G), ∀ k ≤ G.degree v.1, k ∈ F v ↔ k ∉ H v := by
    intro v k hkd
    simp only [H, Set.mem_ofPred_eq, Set.mem_Icc, Nat.zero_le, hkd, true_and, not_not]
  obtain ⟨u, hnotcut, hcard_u⟩ := hnoncut
  obtain ⟨i, _, hi0, hi1⟩ := exists_consecutive_of_two_mul_lt (hF_iff u) hcard_u
  have hnotfix : ¬ HasFixedParity (H u) := not_hasFixedParity_of_consecutive hi0 hi1
  have hhas : HasHOrientation G H := by
    by_contra hno
    exact hnotfix (lemma_2_conn_parity G hH_dense hno u hnotcut)
  rw [hasHOrientation_def] at hhas
  obtain ⟨o, ho⟩ := hhas
  exact ⟨o, (isHOrientation_iff_isAvoiding G o H F hF_iff).mp ho⟩

/-- **Corollary `\label{cor2}`** (bounded `[0, d_G(v)]` form): on a connected finite loopless
multigraph `G`, if for every `v ∈ V(G)`, `H v` is nonempty and equals either
`{k ∈ [0, d_G(v)] | Even k}` or `{k ∈ [0, d_G(v)] | Odd k}`, and `|V^1_0| ≡ e(G) [MOD 2]`, then
`G` admits an `H`-orientation. -/
theorem corollary_2 (G : Graph α β) [G.Loopless] [Fintype E(G)] [Finite V(G)]
    (hconn : G.Connected) {H : V(G) → Set ℕ}
    (hne : ∀ v : V(G), (H v).Nonempty)
    (hpar : ∀ v : V(G), H v = {k ∈ Set.Icc 0 (G.degree v.1) | Even k} ∨
      H v = {k ∈ Set.Icc 0 (G.degree v.1) | Odd k})
    (hmod : (V1Init G H).ncard ≡ E(G).ncard [MOD 2]) :
    HasHOrientation G H := by
  have hdense : IsDense G H := by
    refine ⟨hconn, hne, fun v k hk ↦ ?_, fun v i hid hi_not ↦ ?_⟩
    · rcases hpar v with h | h <;> rw [h] at hk <;> exact hk.1
    · rcases hpar v with he | ho
      · rw [he] at hi_not ⊢
        simp only [Set.mem_ofPred_eq, Set.mem_Icc, Nat.zero_le, true_and, not_and] at hi_not ⊢
        have hi_odd : ¬ Even i := hi_not (by omega)
        rw [Nat.not_even_iff_odd] at hi_odd
        exact ⟨hid, by rcases hi_odd with ⟨m, rfl⟩; exact ⟨m + 1, by omega⟩⟩
      · rw [ho] at hi_not ⊢
        simp only [Set.mem_ofPred_eq, Set.mem_Icc, Nat.zero_le, true_and, not_and] at hi_not ⊢
        have hi_even : ¬ Odd i := hi_not (by omega)
        rw [Nat.not_odd_iff_even] at hi_even
        exact ⟨hid, by rcases hi_even with ⟨m, rfl⟩; exact ⟨m, by omega⟩⟩
  have hfix : ∀ v : V(G), HasFixedParity (H v) := by
    intro v
    rcases hpar v with he | ho
    · refine (hasFixedParity_def _).mpr (Or.inr ((isEvenSet_def _).mpr ⟨hne v, fun k hk ↦ ?_⟩))
      rw [he] at hk; exact hk.2
    · refine (hasFixedParity_def _).mpr (Or.inl ((isOddSet_def _).mpr ⟨hne v, fun k hk ↦ ?_⟩))
      rw [ho] at hk; exact hk.2
  refine (theorem_main G hdense).mpr ?_
  rintro ⟨T, hbad⟩
  have hsteps_nil : T.steps = [] := by
    cases hst : T.steps with
    | nil => rfl
    | cons hd tl =>
      exfalso
      have hmem : hd.1 ∈ T.steps.map Prod.fst := by rw [hst]; simp
      have hnot := (T.covers_unfixed hd.1).mp hmem
      exact hnot (mem_V1Init_union_V2Init_iff.mpr (hfix hd.1))
  have hV1_eq : T.V1 = V1Init G H := by
    rw [ParityTrace.V1_def, hsteps_nil, traceSets_nil]
  rw [hV1_eq] at hbad
  exact hbad hmod

/-- **Corollary `\label{cor2}`** (literal ceiling-bound form from `L318`): allowing
`H v ∈ {{0, 2, ..., 2⌈d_G(v)/2⌉}, {1, 3, ..., 2⌈d_G(v)/2⌉ - 1}}` on a connected finite loopless
multigraph `G` with nonempty `H v` (excluding `d_G(v) = 0` with empty odd list),
`|V^1_0| ≡ e(G) [MOD 2]` implies `HasHOrientation G H`. -/
theorem corollary_2_ceil (G : Graph α β) [G.Loopless] [Fintype E(G)] [Finite V(G)]
    (hconn : G.Connected) {H : V(G) → Set ℕ}
    (hne : ∀ v : V(G), (H v).Nonempty)
    (hpar : ∀ v : V(G),
      H v = {k ∈ Set.Icc 0 (2 * ((G.degree v.1 + 1) / 2)) | Even k} ∨
      H v = {k ∈ Set.Icc 0 (2 * ((G.degree v.1 + 1) / 2) - 1) | Odd k})
    (hmod : (V1Init G H).ncard ≡ E(G).ncard [MOD 2]) :
    HasHOrientation G H := by
  let H' : V(G) → Set ℕ := fun v ↦ H v ∩ Set.Icc 0 (G.degree v.1)
  have hpar' : ∀ v : V(G), H' v = {k ∈ Set.Icc 0 (G.degree v.1) | Even k} ∨
      H' v = {k ∈ Set.Icc 0 (G.degree v.1) | Odd k} := by
    intro v
    rcases hpar v with he | ho
    · left
      ext k
      simp only [H', he, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Nat.zero_le,
        true_and]
      exact ⟨fun ⟨⟨_, hke⟩, hkd⟩ ↦ ⟨hkd, hke⟩, fun ⟨hkd, hke⟩ ↦ ⟨⟨by omega, hke⟩, hkd⟩⟩
    · right
      ext k
      simp only [H', ho, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Nat.zero_le,
        true_and]
      refine ⟨fun ⟨⟨_, hko⟩, hkd⟩ ↦ ⟨hkd, hko⟩, fun ⟨hkd, hko⟩ ↦ ⟨⟨?_, hko⟩, hkd⟩⟩
      rw [Nat.odd_iff] at hko
      omega
  have hne' : ∀ v : V(G), (H' v).Nonempty := by
    intro v
    rcases hpar' v with he | ho
    · rw [he]
      exact ⟨0, ⟨Nat.zero_le _, Nat.zero_le _⟩, Even.zero⟩
    · obtain ⟨k₀, hk₀⟩ := hne v
      rcases hpar v with hev | hod
      · exfalso
        have heq0 : H' v = {k ∈ Set.Icc 0 (G.degree v.1) | Even k} := by
          ext k
          simp only [H', hev, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Nat.zero_le,
            true_and]
          exact ⟨fun ⟨⟨_, hke⟩, hkd⟩ ↦ ⟨hkd, hke⟩, fun ⟨hkd, hke⟩ ↦ ⟨⟨by omega, hke⟩, hkd⟩⟩
        rw [ho] at heq0
        have h0 : 0 ∈ {k ∈ Set.Icc 0 (G.degree v.1) | Even k} :=
          ⟨⟨le_rfl, Nat.zero_le _⟩, Even.zero⟩
        rw [← heq0] at h0
        exact Nat.not_odd_zero h0.2
      · rw [hod] at hk₀
        have hk₀_odd := hk₀.2
        have hk₀_le := hk₀.1.2
        rw [Nat.odd_iff] at hk₀_odd
        have hdeg_pos : 1 ≤ G.degree v.1 := by omega
        rw [ho]
        exact ⟨1, ⟨Nat.zero_le _, hdeg_pos⟩, odd_one⟩
  have hV1 : V1Init G H' = V1Init G H := by
    ext v
    simp only [mem_V1Init, isOddSet_def]
    rcases hpar v with he | ho
    · have h0_in : 0 ∈ H v := by rw [he]; exact ⟨⟨le_rfl, Nat.zero_le _⟩, Even.zero⟩
      have h0_in' : 0 ∈ H' v := ⟨h0_in, le_rfl, Nat.zero_le _⟩
      exact iff_of_false (fun h ↦ Nat.not_odd_zero (h.2 0 h0_in'))
        (fun h ↦ Nat.not_odd_zero (h.2 0 h0_in))
    · refine iff_of_true ⟨hne' v, fun k hk ↦ ?_⟩ ⟨hne v, fun k hk ↦ ?_⟩
      · exact (ho ▸ hk.1).2
      · exact (ho ▸ hk).2
  have hmod' : (V1Init G H').ncard ≡ E(G).ncard [MOD 2] := hV1 ▸ hmod
  have hhas := corollary_2 G hconn hne' hpar' hmod'
  rw [hasHOrientation_def] at hhas
  obtain ⟨o, ho⟩ := hhas
  rw [isHOrientation_def] at ho
  rw [hasHOrientation_def]
  exact ⟨o, (isHOrientation_def G o H).mpr fun v ↦ (ho v).1⟩

end PaperCorollaries

section UpstreamHypothesis

variable {α : Type u} {β : Type v}

private lemma noConsecutive_of_forall_hole_le_one {d : ℕ} {F : Finset ℕ}
    (hhole : ∀ I, Graph.IsHole F d I → I.card ≤ 1) :
    ∀ i : ℕ, i + 1 ≤ d → i ∈ F → i + 1 ∉ F := by
  intro i hid hiF hi1F
  obtain ⟨a, b, hai, hib, hbd, habF, ha0, hbd'⟩ := Graph.exists_isHole_mem (by omega : i ≤ d) hiF
  have hb_ge : i + 1 ≤ b := by
    by_contra hlt
    have hbi : b = i := by omega
    subst hbi
    rcases hbd' with rfl | hnotF
    · omega
    · exact hnotF hi1F
  have hI : Graph.IsHole F d (Finset.Icc a b) :=
    (Graph.isHole_def F d (Finset.Icc a b)).mpr
      ⟨a, b, hai.trans hib, hbd, rfl, habF, ha0, hbd'⟩
  have hcard := hhole (Finset.Icc a b) hI
  rw [Nat.card_Icc] at hcard
  omega

private lemma degree_component_eq {G : Graph α β} [G.Loopless] [Finite E(G)]
    (C : G.ConnectedComponent) {w : α} (hw : w ∈ V(C.1)) :
    C.1.degree w = G.degree w := by
  have hC_loop : C.1.Loopless := ⟨fun e z hz ↦ G.not_isLoopAt e z (hz.mono C.property.le)⟩
  have hE_fin : Finite E(C.1) :=
    Set.Finite.to_subtype ((Set.toFinite E(G)).subset C.property.le.edgeSet_mono)
  have hinc : C.1.incidenceSet w = G.incidenceSet w := by
    ext e
    simp only [Graph.mem_incidenceSet]
    exact C.property.isClosedSubgraph.inc_congr hw
  rw [C.1.degree_eq_incidenceCount, Graph.incidenceCount_def, hinc,
    G.degree_eq_incidenceCount, Graph.incidenceCount_def]

private lemma noConsec_comp_orient {G : Graph α β} [G.Loopless] [Finite E(G)] [Finite V(G)]
    (F : V(G) → Finset ℕ) (hcard : ∀ v : V(G), 2 * (F v).card < G.degree v.1)
    (hhole : ∀ v : V(G), ∀ I, Graph.IsHole (F v) (G.degree v.1) I → I.card ≤ 1)
    (C : G.ConnectedComponent) [Fintype E(C.1)] :
    ∃ oC : C.1.Orientation, ∀ w : V(C.1),
      oC.outdegree w ∉ F ⟨w.1, C.property.le.vertexSet_mono w.2⟩ := by
  have _ : C.1.Loopless := ⟨fun e z hz ↦ G.not_isLoopAt e z (hz.mono C.property.le)⟩
  have _ : Finite V(C.1) :=
    Set.Finite.to_subtype ((Set.toFinite V(G)).subset C.property.le.vertexSet_mono)
  let FC : V(C.1) → Finset ℕ := fun w ↦ F ⟨w.1, C.property.le.vertexSet_mono w.2⟩
  let HC : V(C.1) → Set ℕ := fun w ↦ {k ∈ Set.Icc 0 (C.1.degree w.1) | k ∉ FC w}
  have hdeg_eq : ∀ w : V(C.1), C.1.degree w.1 = G.degree w.1 :=
    fun w ↦ degree_component_eq C w.2
  have hcard_C : ∀ w : V(C.1), 2 * (FC w).card < C.1.degree w.1 := by
    intro w
    rw [hdeg_eq w]
    exact hcard ⟨w.1, C.property.le.vertexSet_mono w.2⟩
  have hHC_ne : ∀ w : V(C.1), (HC w).Nonempty := by
    intro w
    have hc := hcard_C w
    have hlt : (FC w).card < (Finset.Icc 0 (C.1.degree w.1)).card := by
      rw [Nat.card_Icc]
      omega
    have hsub_ne : (Finset.Icc 0 (C.1.degree w.1) \ FC w).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have hle := Finset.card_le_card hempty
      omega
    obtain ⟨k, hk⟩ := hsub_ne
    rw [Finset.mem_sdiff, Finset.mem_Icc] at hk
    exact ⟨k, hk.1, hk.2⟩
  have hHC_dense : IsDense C.1 HC := by
    refine ⟨C.property.connected, hHC_ne, fun w _ hk ↦ hk.1, fun w i hid hi_not ↦ ?_⟩
    have hi_Icc : i ∈ Set.Icc 0 (C.1.degree w.1) := ⟨Nat.zero_le _, by omega⟩
    have hiF : i ∈ FC w := by
      by_contra hnotF
      exact hi_not ⟨hi_Icc, hnotF⟩
    let wG : V(G) := ⟨w.1, C.property.le.vertexSet_mono w.2⟩
    have hidG : i + 1 ≤ G.degree wG.1 := hdeg_eq w ▸ hid
    have hi1_notF : i + 1 ∉ FC w :=
      noConsecutive_of_forall_hole_le_one (hhole wG) i hidG hiF
    exact ⟨⟨Nat.zero_le _, hid⟩, hi1_notF⟩
  have hF_iff : ∀ w : V(C.1), ∀ k ≤ C.1.degree w.1, k ∈ FC w ↔ k ∉ HC w := by
    intro w k hkd
    simp only [HC, Set.mem_ofPred_eq, Set.mem_Icc, Nat.zero_le, hkd, true_and, not_not]
  obtain ⟨oC, hoC⟩ :=
    (hasHOrientation_def C.1 HC).mp (corollary_1 C.1 hHC_dense FC hF_iff hcard_C)
  refine ⟨oC, fun w ↦ ?_⟩
  have hmem := (isHOrientation_def C.1 oC HC).mp hoC w
  exact hmem.2

/-- Verification of Ma and Lu's (2023) `Graph.NoConsecutiveForbiddenOrientationHypothesis` for
arbitrary (possibly disconnected, possibly empty) finite loopless multigraphs. -/
theorem noConsecutiveForbiddenOrientationHypothesis_holds :
    Graph.NoConsecutiveForbiddenOrientationHypothesis.{u, v} := by
  rw [Graph.noConsecutiveForbiddenOrientationHypothesis_def]
  intro α β G _ _ _ F hcard hhole
  classical
  let instE : ∀ C : G.ConnectedComponent, Fintype E(C.1) := fun C ↦
    have _ : Finite E(C.1) :=
      Set.Finite.to_subtype ((Set.toFinite E(G)).subset C.property.le.edgeSet_mono)
    Fintype.ofFinite E(C.1)
  have hcomp_orient : ∀ C : G.ConnectedComponent,
      ∃ oC : C.1.Orientation, ∀ w : V(C.1),
        @Graph.Orientation.outdegree _ _ _ (instE C) oC w ∉
          F ⟨w.1, C.property.le.vertexSet_mono w.2⟩ :=
    fun C ↦ @noConsec_comp_orient α β G _ _ _ F hcard hhole C (instE C)
  choose oC hoC using hcomp_orient
  have huniq_edge : ∀ e : E(G), ∃! C : G.ConnectedComponent, e.1 ∈ E(C.1) := by
    intro e
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
    let C := G.connectedComponentOf x hxy.left_mem
    have hxC : x ∈ V(C.1) := Graph.mem_vertexSet_connectedComponentOf_self hxy.left_mem
    have heC : e.1 ∈ E(C.1) := ((C.property.isClosedSubgraph.isLink_congr hxC).mpr hxy).edge_mem
    refine ⟨C, heC, fun C' heC' ↦ ?_⟩
    obtain ⟨a, b, hab⟩ := C'.1.exists_isLink_of_mem_edgeSet heC'
    have habG := hab.mono C'.property.le
    rcases IsLink.eq_and_eq_or_eq_and_eq hxy habG with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact C'.eq_of_mem_of_mem hab.left_mem hxC
    · exact C'.eq_of_mem_of_mem hab.right_mem hxC
  let compOfEdge : E(G) → G.ConnectedComponent := fun e ↦ (huniq_edge e).exists.choose
  have hcomp_edge : ∀ e : E(G), e.1 ∈ E((compOfEdge e).1) :=
    fun e ↦ (huniq_edge e).exists.choose_spec
  let o : G.Orientation :=
    { tail := fun e ↦
        ⟨((oC (compOfEdge e)).tail ⟨e.1, hcomp_edge e⟩).1,
          (compOfEdge e).property.le.vertexSet_mono
            ((oC (compOfEdge e)).tail ⟨e.1, hcomp_edge e⟩).2⟩
      head := fun e ↦
        ⟨((oC (compOfEdge e)).head ⟨e.1, hcomp_edge e⟩).1,
          (compOfEdge e).property.le.vertexSet_mono
            ((oC (compOfEdge e)).head ⟨e.1, hcomp_edge e⟩).2⟩
      isLink := fun e ↦
        ((oC (compOfEdge e)).isLink ⟨e.1, hcomp_edge e⟩).mono (compOfEdge e).property.le }
  refine ⟨o, (Graph.Orientation.isAvoiding_def o F).mpr fun v ↦ ?_⟩
  let C := G.connectedComponentOf v.1 v.2
  have hvC : v.1 ∈ V(C.1) := Graph.mem_vertexSet_connectedComponentOf_self v.2
  let _ : Fintype E(C.1) := instE C
  have htail_eq : ∀ {e : β} {C₁ C₂ : G.ConnectedComponent} (hC : C₁ = C₂)
      {he₁ : e ∈ E(C₁.1)} {he₂ : e ∈ E(C₂.1)},
      ((oC C₁).tail ⟨e, he₁⟩).1 = ((oC C₂).tail ⟨e, he₂⟩).1 := by
    rintro _ _ _ rfl _ _; rfl
  have hout_eq : o.outdegree v = (oC C).outdegree ⟨v.1, hvC⟩ := by
    rw [o.outdegree_def, (oC C).outdegree_def]
    refine Finset.card_bij (fun e he ↦ ⟨e.1, by
      have htail : (o.tail e).1 = v.1 := congrArg Subtype.val (Finset.mem_filter.mp he).2
      have hmem_comp : v.1 ∈ V((compOfEdge e).1) :=
        htail ▸ ((oC (compOfEdge e)).tail ⟨e.1, hcomp_edge e⟩).2
      have hCeq : compOfEdge e = C := (compOfEdge e).eq_of_mem_of_mem hmem_comp hvC
      exact hCeq ▸ hcomp_edge e⟩) ?_ ?_ ?_
    · intro e he
      have htail : (o.tail e).1 = v.1 := congrArg Subtype.val (Finset.mem_filter.mp he).2
      have hmem_comp : v.1 ∈ V((compOfEdge e).1) :=
        htail ▸ ((oC (compOfEdge e)).tail ⟨e.1, hcomp_edge e⟩).2
      have hCeq : compOfEdge e = C := (compOfEdge e).eq_of_mem_of_mem hmem_comp hvC
      have hval : ((oC C).tail ⟨e.1, hCeq ▸ hcomp_edge e⟩).1 = v.1 :=
        (htail_eq hCeq.symm).trans htail
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hval⟩
    · intro e₁ _ e₂ _ heq
      exact Subtype.ext (Subtype.mk.inj heq)
    · rintro ⟨e, heC⟩ he
      have heG : e ∈ E(G) := C.property.le.edgeSet_mono heC
      have hCeq : compOfEdge ⟨e, heG⟩ = C := (huniq_edge ⟨e, heG⟩).unique (hcomp_edge ⟨e, heG⟩) heC
      have htailC : ((oC C).tail ⟨e, heC⟩).1 = v.1 :=
        congrArg Subtype.val (Finset.mem_filter.mp he).2
      have htailG : (o.tail ⟨e, heG⟩).1 = v.1 :=
        (htail_eq hCeq).trans htailC
      exact ⟨⟨e, heG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext htailG⟩, rfl⟩
  rw [hout_eq]
  exact hoC C ⟨v.1, hvC⟩

end UpstreamHypothesis

end Papers.arxiv_2310_15650
