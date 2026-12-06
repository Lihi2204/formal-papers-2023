module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Ravindra, Sanghita Ghosh, and
   Abraham V. M., "Odd sun-free Triangulated Graphs are $S$-perfect", arXiv:2305.03540 (v1),
   https://arxiv.org/abs/2305.03540v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03540.Errata.ExtendedSunRemark

import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Errata 4–6 Counterexamples: Simplicial Vertices, Nested Neighborhoods & Simplicial Attachment

Formal Lean 4 counterexamples on genuine `SimpleGraph` carriers for Errata 4–6 in
Ravindra, Ghosh, and Abraham, *Odd sun-free Triangulated Graphs are $S$-perfect*
(`main.tex`, `arXiv:2305.03540v1`).

## Main declarations

- **Erratum 4 (Lemma `\ref{anyv}` proof — simplicial vertex without chordality)**:
  `sIndepNumber_cycleGraph_five`, `dominationNumber_cycleGraph_five`,
  `isMinimalSImperfect_cycleGraph_five`, `cycleGraph_five_not_isChordal`,
  `not_isSimplicial_cycleGraph_five`.
- **Erratum 5 (Lemma `\ref{neighbor}` — nested neighborhoods in minimal $S$-imperfect graphs)**:
  `sIndepNumber_sunGraphFin_three`, `dominationNumber_sunGraphFin_three`,
  `isMinimalSImperfect_sunGraphFin_three`, `isChordal_sunGraphFin_three`,
  `exists_closedNeighborSet_subset_sunGraphFin_three`,
  `exists_neighborSet_subset_sunGraphFin_three`.
- **Erratum 6 (Lemma `\ref{lemma2.9}` — attaching a simplicial vertex to $C_5$)**:
  `c5AppendNbrs`, `c5AppendSimplicial`, `c5AppendSimplicialDeleteVertexFiveIso`,
  `isMinimalSImperfect_deleteVertex_five_c5AppendSimplicial`,
  `isSimplicial_c5AppendSimplicial_five`, `not_isSimplicial_c5AppendSimplicial_zero_one`,
  `sIndepNumber_c5AppendSimplicial`, `dominationNumber_c5AppendSimplicial`.

## Source correspondence

`main.tex` (`arXiv:2305.03540v1`): lines 162–177 and 194–200.

## Formalization Notes

Formal counterexamples for Errata 4–6 of `arXiv:2305.03540v1`.
-/

@[expose] public section

namespace Papers.arxiv_2305_03540

open SimpleGraph

section StructuralHelpers

private lemma fin_ne_add_one_err4 {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) : i ≠ i + 1 := by
  intro h; have hv := congrArg Fin.val (add_left_cancel (show i + 1 = i + 0 by simpa using h.symm))
  simp [Nat.mod_eq_of_lt (by omega : 1 < k)] at hv

private lemma fin_ne_add_two_err4 {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) : i ≠ i + 1 + 1 := by
  intro h; have hv := congrArg Fin.val
    (add_left_cancel (show i + (1 + 1) = i + 0 by simpa [add_assoc] using h.symm))
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k),
    Nat.mod_eq_of_lt (by omega : 2 < k)] at hv

private lemma fin_sub_one_ne_err4 {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) : i - 1 ≠ i := fun h ↦
  fin_ne_add_one_err4 hk i (by have := congrArg (· + 1) h; rwa [sub_add_cancel] at this)

lemma errata_isSIndep_disjoint_check {V : Type*} (G : SimpleGraph V) (T : Finset V)
    (h : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∀ z : V, ¬ ((z = x ∨ G.Adj x z) ∧ (z = y ∨ G.Adj y z))) :
    IsSIndepSet G (T : Set V) := fun _ hx _ hy hne ↦ Set.disjoint_left.mpr fun z hzx hzy ↦
  h _ hx _ hy hne z ⟨(G.mem_closedNeighborSet _ _).mp hzx, (G.mem_closedNeighborSet _ _).mp hzy⟩

lemma errata_not_both_cl_at {V : Type*} {G : SimpleGraph V} {T : Finset V}
    (hT : IsSIndepSet G (T : Set V)) (z : V) {a b : V} (ha : a ∈ T) (hb : b ∈ T) (hne : a ≠ b)
    (hza : z = a ∨ G.Adj a z) (hzb : z = b ∨ G.Adj b z) : False :=
  Set.disjoint_left.mp (hT ha hb hne) ((G.mem_closedNeighborSet _ _).mp hza)
    ((G.mem_closedNeighborSet _ _).mp hzb)

lemma errata_sIndepNumber_eq_one_of_common_cl {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V)
    (h : ∀ a b : V, a ≠ b → ∃ z : V, (z = a ∨ G.Adj a z) ∧ (z = b ∨ G.Adj b z)) :
    sIndepNumber G = 1 := by
  refine le_antisymm ?_ (one_le_sIndepNumber_of_nonempty G)
  obtain ⟨T, hT, hcard⟩ := exists_isSIndepSet_card_eq_sIndepNumber G
  rw [← hcard, Finset.card_le_one]
  intro x hx y hy; by_contra hne; obtain ⟨z, hzx, hzy⟩ := h x y hne
  exact errata_not_both_cl_at hT z hx hy hne hzx hzy

lemma errata_dominationNumber_eq_two_of_witness {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (D₀ : Finset V) (hcard0 : D₀.card = 2)
    (hdom : ∀ u : V, u ∈ D₀ ∨ ∃ v ∈ D₀, G.Adj u v) (hno1 : ∀ x : V, ∃ u : V, u ≠ x ∧ ¬ G.Adj u x) :
    G.dominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · rw [← hcard0]
    exact G.dominationNumber_le_of_isDominatingSet fun u hu ↦ (hdom u).resolve_left hu
  · by_contra! hlt
    obtain ⟨D, hD, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
    have hpos : 0 < D.card := by rw [hcard]; exact G.one_le_dominationNumber_of_nonempty
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp (by omega : D.card = 1)
    obtain ⟨u, hu, hnadj⟩ := hno1 c
    obtain ⟨d, hd, hadj⟩ := hD u (by simpa using hu)
    exact hnadj ((Finset.mem_singleton.mp hd) ▸ hadj)

end StructuralHelpers

/-! ### Erratum 4 (Lemma `\ref{anyv}` proof: simplicial vertex requires chordality) -/

section Erratum4

/-- The $S$-independence number of `cycleGraph 5` is `1`. -/
theorem sIndepNumber_cycleGraph_five : sIndepNumber (cycleGraph 5) = 1 :=
  errata_sIndepNumber_eq_one_of_common_cl (cycleGraph 5) (by decide)

/-- The domination number of `cycleGraph 5` is `2`. -/
theorem dominationNumber_cycleGraph_five : (cycleGraph 5).dominationNumber = 2 :=
  errata_dominationNumber_eq_two_of_witness (cycleGraph 5) {0, 2}
    (by decide) (by decide) (by decide)

/-- `cycleGraph 5` is minimal $S$-imperfect. -/
theorem isMinimalSImperfect_cycleGraph_five : IsMinimalSImperfect (cycleGraph 5) := by
  refine ⟨by rw [dominationNumber_cycleGraph_five, sIndepNumber_cycleGraph_five]; decide,
    fun v ↦ isSPerfect_of_isAcyclic ?_⟩
  have hlt : ∀ w : Fin 5, w ≠ v → (w - v - 1).val < 4 := fun w hw ↦ by
    revert hw; fin_cases v <;> fin_cases w <;> decide
  have step : ∀ a b : Fin 5, a ≠ v → b ≠ v → (cycleGraph 5).Adj a b →
      (b - v - 1).val ≤ (a - v - 1).val → b = a - 1 := fun a b ha hb hab hle ↦ by
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with h | h
    · have hlt_a := hlt a ha
      have hval : (b - v - 1).val = (a - v - 1).val + 1 := by
        rw [show b - v - 1 = (a - v - 1) + 1 by rw [h]; abel, Fin.val_add, Fin.val_one,
          Nat.mod_eq_of_lt (by omega : (a - v - 1).val + 1 < 5)]
      omega
    · exact eq_sub_of_add_eq h.symm
  refine isAcyclic_of_forall_adj_le_eq (fun w : {x : Fin 5 // x ≠ v} ↦ (w.1 - v - 1).val)
    fun a b c hab hac hle1 hle2 ↦ Subtype.ext ?_
  rw [deleteVertex_adj] at hab hac
  exact (step a.1 b.1 a.2 b.2 hab hle1).trans (step a.1 c.1 a.2 c.2 hac hle2).symm

/-- `cycleGraph 5` is not chordal (triangulated). -/
theorem cycleGraph_five_not_isChordal : ¬ (cycleGraph 5).IsChordal := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  exact fun h ↦ (h 5 (by decide)).false Embedding.refl

/-- No vertex of `cycleGraph 5` is simplicial (refuting the opening claim of Lemma `\ref{anyv}`'s
proof in `arXiv:2305.03540v1` that every minimal $S$-imperfect graph has a simplicial vertex). -/
theorem not_isSimplicial_cycleGraph_five (v : Fin 5) : ¬ (cycleGraph 5).IsSimplicial v := by
  intro hv
  have hadj := hv (x := v - 1) (by simp [cycleGraph_neighborSet])
    (y := v + 1) (by simp [cycleGraph_neighborSet]) (by fin_cases v <;> decide)
  fin_cases v <;> exact absurd hadj (by decide)

end Erratum4

section SunDeletion

private lemma no_two_by_two_ones_of_isOddCycleSubmatrix {m n R : Type*} [Zero R] [One R]
    [NeZero (1 : R)] {A : Matrix m n R} {k : ℕ} {f : Fin k → m} {g : Fin k → n}
    (hC : A.IsOddCycleSubmatrix k f g) {i₁ i₂ j₁ j₂ : Fin k} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂)
    (h11 : A (f i₁) (g j₁) = 1) (h12 : A (f i₁) (g j₂) = 1)
    (h21 : A (f i₂) (g j₁) = 1) (h22 : A (f i₂) (g j₂) = 1) : False := by
  have hk : 3 ≤ k := hC.2.1; let _ : NeZero k := ⟨by omega⟩
  rw [Matrix.isOddCycleSubmatrix_iff_add_one] at hC
  have hit {i j : Fin k} (h : A (f i) (g j) = 1) : j = i ∨ j = i + 1 := by
    by_contra hnot; have h0 := hC.2.2.2.2 i j; simp only [hnot, ↓reduceIte] at h0
    exact one_ne_zero (h.symm.trans h0)
  rcases hit h11 with rfl | rfl <;> rcases hit h12 with rfl | rfl
  · exact hj rfl
  · rcases hit h21 with h21' | h21' <;> rcases hit h22 with h22' | h22'
    exacts [hi h21', hi h21', fin_ne_add_two_err4 hk i₂ (h22'.symm.trans (congrArg (· + 1) h21')),
      hi (add_right_cancel h22')]
  · rcases hit h21 with h21' | h21' <;> rcases hit h22 with h22' | h22'
    exacts [hi h22', fin_ne_add_two_err4 hk i₂ (h21'.symm.trans (congrArg (· + 1) h22')), hi h22',
      hi (add_right_cancel h21')]
  · exact hj rfl

private lemma errata_cycleGraph_five_triangle_free : ∀ x y z : Fin 5,
    ¬ ((cycleGraph 5).Adj x y ∧ (cycleGraph 5).Adj y z ∧ (cycleGraph 5).Adj z x) := by decide

private lemma fin3_sub_one : (1 : Fin 3) - 1 = 0 ∧ (2 : Fin 3) - 1 = 1 ∧ (0 : Fin 3) - 1 = 2 := by
  decide

private lemma fin_cycle_cover_contra {k m : ℕ} [NeZero k] [NeZero m]
    (hk : k = 3 ∨ k = 5) (hm : 3 ≤ m) (hmodd : Odd m) (a b : Fin m → Fin k)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hstep : ∀ j : Fin m, (a (j - 1) = b j ∨ a (j - 1) = b j + 1) ∧
      (a j = b j ∨ a j = b j + 1))
    (hmiss : (∃ c : Fin k, ∀ i : Fin m, a i ≠ c) ∨ (∃ c : Fin k, ∀ j : Fin m, b j ≠ c)) :
    False := by
  have hk3 : 3 ≤ k := by omega
  have hmk : m ≤ k := by simpa using Fintype.card_le_of_injective a ha
  have hadj : ∀ j : Fin m, (cycleGraph k).Adj (a (j - 1)) (a j) := fun j ↦ by
    have hne : a (j - 1) ≠ a j := ha.ne (fin_sub_one_ne_err4 hm j)
    rcases (hstep j).1 with h1 | h1 <;> rcases (hstep j).2 with h2 | h2
    · exact (hne (h1.trans h2.symm)).elim
    · rw [h1, h2]; exact TauCeti.cycleGraph_adj_add_one hk3 (b j)
    · rw [h1, h2]; exact (TauCeti.cycleGraph_adj_add_one hk3 (b j)).symm
    · exact (hne (h1.trans h2.symm)).elim
  have hmeq : m = k := by
    rcases hk with rfl | rfl
    · omega
    · by_contra hne; have hm3 : m = 3 := by obtain ⟨t, rfl⟩ := hmodd; omega
      subst hm3
      exact errata_cycleGraph_five_triangle_free (a 0) (a 1) (a 2)
        ⟨fin3_sub_one.1 ▸ hadj 1, fin3_sub_one.2.1 ▸ hadj 2, fin3_sub_one.2.2 ▸ hadj 0⟩
  subst hmeq
  rcases hmiss with ⟨c, hc⟩ | ⟨c, hc⟩
  · obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.mp ha c; exact hc i hi
  · obtain ⟨j, hj⟩ := Finite.injective_iff_surjective.mp hb c; exact hc j hj

/-- Deleting any single vertex from `completeSunFin 3` or `completeSunFin 5` leaves a graph
with a balanced closed-neighborhood matrix. -/
lemma errata_isBalanced_closedNeighborMatrix_deleteVertex_completeSunFin
    {k : ℕ} [NeZero k] (hk : k = 3 ∨ k = 5) (v : Fin k ⊕ Fin k) :
    (closedNeighborMatrix ((completeSunFin k).deleteVertex v)).IsBalanced := by
  classical
  refine ⟨isZeroOne_closedNeighborMatrix _, fun m f g hC ↦ ?_⟩
  have hm : 3 ≤ m := hC.2.1; have hmodd : Odd m := hC.1; let _ : NeZero m := ⟨by omega⟩
  have hC' := hC; rw [Matrix.isOddCycleSubmatrix_iff_add_one] at hC'
  rcases hC' with ⟨_, _, hf, hg, hent⟩
  have hdel {x y : {z : Fin k ⊕ Fin k // z ≠ v}} :
      closedNeighborMatrix ((completeSunFin k).deleteVertex v) x y = 1 ↔
        y.1 ∈ (completeSunFin k).closedNeighborSet x.1 := by
    rw [closedNeighborMatrix_apply_eq_one_iff, mem_closedNeighborSet, mem_closedNeighborSet,
      Subtype.ext_iff, deleteVertex_adj]
  have hmem (i j : Fin m) :
      (g j).1 ∈ (completeSunFin k).closedNeighborSet (f i).1 ↔ j = i ∨ j = i + 1 := by
    rw [← hdel, hent i j]; split_ifs with h <;> simp [h]
  have hf' : Function.Injective (fun i ↦ (f i).1) := fun _ _ h ↦ hf (Subtype.ext h)
  have hg' : Function.Injective (fun j ↦ (g j).1) := fun _ _ h ↦ hg (Subtype.ext h)
  have inl_cl (a b : Fin k) : Sum.inl b ∈ (completeSunFin k).closedNeighborSet (.inl a) := by
    by_cases h : a = b <;> simp [mem_closedNeighborSet, h]
  have inr_cl_inr {a b : Fin k} (h : Sum.inr b ∈ (completeSunFin k).closedNeighborSet (.inr a)) :
      b = a := Sum.inr.inj (((mem_closedNeighborSet _ _ _).mp h).resolve_right (by simp))
  have row_inr {i : Fin m} {a : Fin k} (hi : (f i).1 = .inr a) :
      (∃ b, (g i).1 = .inl b) ∨ (∃ b, (g (i + 1)).1 = .inl b) := by
    rcases h_i : (g i).1 with x | x
    · exact Or.inl ⟨x, rfl⟩
    · rcases h_i1 : (g (i + 1)).1 with y | y
      · exact Or.inr ⟨y, rfl⟩
      · have h1 := inr_cl_inr (hi ▸ h_i ▸ (hmem i i).mpr (Or.inl rfl))
        have h2 := inr_cl_inr (hi ▸ h_i1 ▸ (hmem i (i + 1)).mpr (Or.inr rfl))
        exact (hg'.ne (fin_ne_add_one_err4 hm i)
          (h_i.trans (h_i1 ▸ congrArg Sum.inr (h1.trans h2.symm)))).elim
  have col_inr {j : Fin m} {b : Fin k} (hj : (g j).1 = .inr b) :
      (∃ a, (f (j - 1)).1 = .inl a) ∨ (∃ a, (f j).1 = .inl a) := by
    rcases h_m1 : (f (j - 1)).1 with x | x
    · exact Or.inl ⟨x, rfl⟩
    · rcases h_j : (f j).1 with y | y
      · exact Or.inr ⟨y, rfl⟩
      · have h1 := inr_cl_inr (h_m1 ▸ hj ▸ (hmem (j - 1) j).mpr (Or.inr (sub_add_cancel j 1).symm))
        have h2 := inr_cl_inr (h_j ▸ hj ▸ (hmem j j).mpr (Or.inl rfl))
        exact (hf'.ne (fin_sub_one_ne_err4 hm j)
          (h_m1.trans (h_j ▸ congrArg Sum.inr (h1.symm.trans h2)))).elim
  have not_two_both :
      ¬ ((∃ i₁ i₂, i₁ ≠ i₂ ∧ (∃ a₁, (f i₁).1 = .inl a₁) ∧ (∃ a₂, (f i₂).1 = .inl a₂)) ∧
        (∃ j₁ j₂, j₁ ≠ j₂ ∧ (∃ b₁, (g j₁).1 = .inl b₁) ∧ (∃ b₂, (g j₂).1 = .inl b₂))) := by
    rintro ⟨⟨i₁, i₂, hi, ⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩, ⟨j₁, j₂, hj, ⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩⟩
    exact no_two_by_two_ones_of_isOddCycleSubmatrix hC hi hj
      (hdel.mpr (ha₁ ▸ hb₁ ▸ inl_cl a₁ b₁)) (hdel.mpr (ha₁ ▸ hb₂ ▸ inl_cl a₁ b₂))
      (hdel.mpr (ha₂ ▸ hb₁ ▸ inl_cl a₂ b₁)) (hdel.mpr (ha₂ ▸ hb₂ ▸ inl_cl a₂ b₂))
  have not_one_col :
      ¬ (∃ j₀, (∃ d, (g j₀).1 = .inl d) ∧ ∀ j, j ≠ j₀ → ∃ c, (g j).1 = .inr c) := by
    rintro ⟨j₀, ⟨d, hd⟩, hall⟩
    have hr0 := (fin_ne_add_one_err4 hm j₀).symm; have hr1 := (fin_ne_add_two_err4 hm j₀).symm
    have hfr : ∃ a, (f (j₀ + 1)).1 = .inr a := by
      rcases h : (f (j₀ + 1)).1 with a | a
      · rcases (hmem (j₀ + 1) j₀).mp (h ▸ hd ▸ inl_cl a d) with h' | h'
        exacts [(hr0 h'.symm).elim, (hr1 h'.symm).elim]
      · exact ⟨a, rfl⟩
    obtain ⟨a, ha⟩ := hfr
    rcases row_inr ha with ⟨b, hb⟩ | ⟨b, hb⟩
    · obtain ⟨c, hc⟩ := hall _ hr0; cases hb.symm.trans hc
    · obtain ⟨c, hc⟩ := hall _ hr1; cases hb.symm.trans hc
  have not_one_row :
      ¬ (∃ i₀, (∃ a, (f i₀).1 = .inl a) ∧ ∀ i, i ≠ i₀ → ∃ c, (f i).1 = .inr c) := by
    rintro ⟨i₀, ⟨a, ha⟩, hall⟩
    have hs0 := (fin_ne_add_one_err4 hm i₀).symm; have hs1 := (fin_ne_add_two_err4 hm i₀).symm
    have hgs : ∃ b, (g (i₀ + 1 + 1)).1 = .inr b := by
      rcases h : (g (i₀ + 1 + 1)).1 with b | b
      · rcases (hmem i₀ (i₀ + 1 + 1)).mp (ha ▸ h ▸ inl_cl a b) with h' | h'
        exacts [(hs1 h').elim, ((fin_ne_add_one_err4 hm (i₀ + 1)).symm h').elim]
      · exact ⟨b, rfl⟩
    obtain ⟨b, hb⟩ := hgs
    rcases col_inr hb with ⟨c, hc⟩ | ⟨c, hc⟩
    · rw [add_sub_cancel_right] at hc; obtain ⟨d, hd⟩ := hall _ hs0; cases hc.symm.trans hd
    · obtain ⟨d, hd⟩ := hall _ hs1; cases hc.symm.trans hd
  have hpart : ((∀ i, ∃ a, (f i).1 = .inl a) ∧ (∀ j, ∃ b, (g j).1 = .inr b)) ∨
      ((∀ i, ∃ a, (f i).1 = .inr a) ∧ (∀ j, ∃ b, (g j).1 = .inl b)) := by
    by_cases hginl : ∃ j b, (g j).1 = .inl b
    · obtain ⟨j₀, b₀, hj0⟩ := hginl
      have hj1 : ∃ j₁, j₁ ≠ j₀ ∧ ∃ b₁, (g j₁).1 = .inl b₁ := by
        by_contra! hno; apply not_one_col; refine ⟨j₀, ⟨b₀, hj0⟩, fun j hj ↦ ?_⟩
        rcases hgj : (g j).1 with b | b
        · exact (hno j hj b hgj).elim
        · exact ⟨b, rfl⟩
      obtain ⟨j₁, hj10, b₁, hj1⟩ := hj1
      have hfinr : ∀ i, ∃ a, (f i).1 = .inr a := fun i ↦ by
        rcases hfi : (f i).1 with a | a
        · have hi1 : ∃ i₁, i₁ ≠ i ∧ ∃ a₁, (f i₁).1 = .inl a₁ := by
            by_contra! hno; apply not_one_row; refine ⟨i, ⟨a, hfi⟩, fun r hr ↦ ?_⟩
            rcases hfr : (f r).1 with c | c
            · exact (hno r hr c hfr).elim
            · exact ⟨c, rfl⟩
          obtain ⟨i₁, hi10, a₁, hi1⟩ := hi1
          exact (not_two_both ⟨⟨i, i₁, hi10.symm, ⟨a, hfi⟩, ⟨a₁, hi1⟩⟩,
            ⟨j₀, j₁, hj10.symm, ⟨b₀, hj0⟩, ⟨b₁, hj1⟩⟩⟩).elim
        · exact ⟨a, rfl⟩
      refine Or.inr ⟨hfinr, fun j ↦ ?_⟩
      rcases hgj : (g j).1 with b | b
      · exact ⟨b, rfl⟩
      · rcases col_inr hgj with ⟨a, ha⟩ | ⟨a, ha⟩
        · obtain ⟨c, hc⟩ := hfinr (j - 1); cases ha.symm.trans hc
        · obtain ⟨c, hc⟩ := hfinr j; cases ha.symm.trans hc
    · push Not at hginl
      have hginr : ∀ j, ∃ b, (g j).1 = .inr b := fun j ↦ by
        rcases hgj : (g j).1 with b | b
        · exact (hginl j b hgj).elim
        · exact ⟨b, rfl⟩
      refine Or.inl ⟨fun i ↦ ?_, hginr⟩
      rcases hfi : (f i).1 with a | a
      · exact ⟨a, rfl⟩
      · rcases row_inr hfi with ⟨b, hb⟩ | ⟨b, hb⟩
        exacts [(hginl i b hb).elim, (hginl (i + 1) b hb).elim]
  rcases hpart with ⟨hfi, hgj⟩ | ⟨hfi, hgj⟩
  · choose a ha using hfi; choose b hb using hgj
    refine fin_cycle_cover_contra hk hm hmodd a b
      (fun i₁ i₂ h ↦ hf' ((ha i₁).trans ((congrArg Sum.inl h).trans (ha i₂).symm)))
      (fun j₁ j₂ h ↦ hg' ((hb j₁).trans ((congrArg Sum.inr h).trans (hb j₂).symm))) (fun j ↦ ?_) ?_
    · have h1 := (hmem (j - 1) j).mpr (Or.inr (sub_add_cancel j 1).symm)
      have h2 := (hmem j j).mpr (Or.inl rfl)
      rw [ha (j - 1), hb j, mem_closedNeighborSet] at h1
      rw [ha j, hb j, mem_closedNeighborSet] at h2
      exact ⟨(completeSunFin_adj_inl_inr _ _).mp (h1.resolve_left (by simp)),
        (completeSunFin_adj_inl_inr _ _).mp (h2.resolve_left (by simp))⟩
    · rcases v with c | c
      · exact Or.inl ⟨c, fun i heq ↦ (f i).2 (ha i ▸ congrArg Sum.inl heq)⟩
      · exact Or.inr ⟨c, fun j heq ↦ (g j).2 (hb j ▸ congrArg Sum.inr heq)⟩
  · choose a ha using hfi; choose b hb using hgj
    refine fin_cycle_cover_contra hk hm hmodd (fun j ↦ b (j + 1)) a
      (fun i₁ i₂ h ↦ add_right_cancel
        (hg' ((hb (i₁ + 1)).trans ((congrArg Sum.inl h).trans (hb (i₂ + 1)).symm))))
      (fun j₁ j₂ h ↦ hf' ((ha j₁).trans ((congrArg Sum.inr h).trans (ha j₂).symm))) (fun j ↦ ?_) ?_
    · have h1 := (hmem j j).mpr (Or.inl rfl); have h2 := (hmem j (j + 1)).mpr (Or.inr rfl)
      rw [ha j, hb j, mem_closedNeighborSet] at h1
      rw [ha j, hb (j + 1), mem_closedNeighborSet] at h2; rw [sub_add_cancel]
      exact ⟨(completeSunFin_adj_inr_inl _ _).mp (h1.resolve_left (by simp)),
        (completeSunFin_adj_inr_inl _ _).mp (h2.resolve_left (by simp))⟩
    · rcases v with c | c
      · exact Or.inl ⟨c, fun i heq ↦ (g (i + 1)).2 (hb (i + 1) ▸ congrArg Sum.inl heq)⟩
      · exact Or.inr ⟨c, fun j heq ↦ (f j).2 (ha j ▸ congrArg Sum.inr heq)⟩

end SunDeletion

/-! ### Erratum 5 (Lemma `\ref{neighbor}`: nested neighborhoods in minimal $S$-imperfect) -/

section Erratum5

private def sunGraphFinThreeIsoCompleteSunFinThree : sunGraphFin 3 ≃g completeSunFin 3 where
  toFun := id; invFun := id; left_inv := fun _ ↦ rfl; right_inv := fun _ ↦ rfl
  map_rel_iff' := by
    rintro (i | i) (j | j)
    exacts [(by decide : ∀ a b : Fin 3, a ≠ b ↔ a ≠ b ∧ (b = a + 1 ∨ a = b + 1)) i j,
      Iff.rfl, Iff.rfl, Iff.rfl]

private lemma sIndepNumber_completeSunFin_three : sIndepNumber (completeSunFin 3) = 1 :=
  errata_sIndepNumber_eq_one_of_common_cl (completeSunFin 3) (by decide)

private lemma dominationNumber_completeSunFin_three : (completeSunFin 3).dominationNumber = 2 :=
  errata_dominationNumber_eq_two_of_witness (completeSunFin 3) {.inl 0, .inl 1}
    (by decide) (by decide) (by decide)

/-- The $S$-independence number of `sunGraphFin 3` is `1`. -/
theorem sIndepNumber_sunGraphFin_three : sIndepNumber (sunGraphFin 3) = 1 :=
  (iso_sIndepNumber_eq sunGraphFinThreeIsoCompleteSunFinThree).trans
    sIndepNumber_completeSunFin_three

/-- The domination number of `sunGraphFin 3` is `2`. -/
theorem dominationNumber_sunGraphFin_three : (sunGraphFin 3).dominationNumber = 2 :=
  sunGraphFinThreeIsoCompleteSunFinThree.dominationNumber_eq.trans
    dominationNumber_completeSunFin_three

/-- `sunGraphFin 3` is minimal $S$-imperfect. -/
theorem isMinimalSImperfect_sunGraphFin_three : IsMinimalSImperfect (sunGraphFin 3) := by
  rw [iso_isMinimalSImperfect_iff sunGraphFinThreeIsoCompleteSunFinThree]
  exact ⟨by rw [dominationNumber_completeSunFin_three, sIndepNumber_completeSunFin_three]; decide,
    fun v ↦ isSPerfect_of_isBalanced_closedNeighborMatrix
      (errata_isBalanced_closedNeighborMatrix_deleteVertex_completeSunFin (Or.inl rfl) v)⟩

/-- `sunGraphFin 3` is chordal. -/
theorem isChordal_sunGraphFin_three : (sunGraphFin 3).IsChordal :=
  sunGraphFinThreeIsoCompleteSunFinThree.isChordal_iff.mpr isChordal_completeSunFin

/-- In `sunGraphFin 3`, the closed neighborhood of `.inr 0` is a subset of that of `.inl 0`
(refuting Lemma `\ref{neighbor}` of `arXiv:2305.03540v1`). -/
theorem exists_closedNeighborSet_subset_sunGraphFin_three :
    ∃ u v : Fin 3 ⊕ Fin 3, u ≠ v ∧
      (sunGraphFin 3).closedNeighborSet u ⊆ (sunGraphFin 3).closedNeighborSet v := by
  refine ⟨.inr 0, .inl 0, by decide, fun w hw ↦ ?_⟩
  rw [mem_closedNeighborSet, ← sunGraphFinThreeIsoCompleteSunFinThree.map_adj_iff] at hw ⊢
  exact (by decide : ∀ x : Fin 3 ⊕ Fin 3, (x = .inr 0 ∨ (completeSunFin 3).Adj (.inr 0) x) →
    (x = .inl 0 ∨ (completeSunFin 3).Adj (.inl 0) x)) w hw

/-- In `sunGraphFin 3`, the open neighborhood of `.inr 0` is a subset of that of `.inl 2`. -/
theorem exists_neighborSet_subset_sunGraphFin_three :
    ∃ u v : Fin 3 ⊕ Fin 3, u ≠ v ∧
      (sunGraphFin 3).neighborSet u ⊆ (sunGraphFin 3).neighborSet v := by
  refine ⟨.inr 0, .inl 2, by decide, fun w hw ↦ ?_⟩
  rw [mem_neighborSet, ← sunGraphFinThreeIsoCompleteSunFinThree.map_adj_iff] at hw ⊢
  exact (by decide : ∀ x : Fin 3 ⊕ Fin 3, (completeSunFin 3).Adj (.inr 0) x →
    (completeSunFin 3).Adj (.inl 2) x) w hw

end Erratum5

/-! ### Erratum 6 (Lemma `\ref{lemma2.9}`: attaching a simplicial vertex to $C_5$) -/

section Erratum6

/-- Adjacency list of `c5AppendSimplicial` on `Fin 6`. -/
def c5AppendNbrs (u : Fin 6) : List (Fin 6) :=
  match u.val with
  | 0 => [4, 1, 5] | 1 => [0, 2, 5] | 2 => [1, 3]
  | 3 => [2, 4] | 4 => [3, 0] | 5 => [0, 1] | _ => []

/-- `6`-vertex graph obtained by attaching a simplicial vertex `5` to the edge `{0, 1}` of `C_5`,
refuting Lemma `\ref{lemma2.9}` of `arXiv:2305.03540v1`. -/
def c5AppendSimplicial : SimpleGraph (Fin 6) where
  Adj u v := v ∈ c5AppendNbrs u
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency in `c5AppendSimplicial`. -/
instance instDecidableRelC5AppendSimplicialAdj : DecidableRel c5AppendSimplicial.Adj := fun u v ↦
  inferInstanceAs (Decidable (v ∈ c5AppendNbrs u))

lemma c5AppendSimplicial_def : c5AppendSimplicial =
    ⟨fun u v ↦ v ∈ c5AppendNbrs u, c5AppendSimplicial.symm, c5AppendSimplicial.loopless⟩ := rfl

@[simp, grind =] lemma c5AppendSimplicial_adj (u v : Fin 6) :
    c5AppendSimplicial.Adj u v ↔ v ∈ c5AppendNbrs u := Iff.rfl

/-- Deleting vertex `5` from `c5AppendSimplicial` recovers `cycleGraph 5`. -/
def c5AppendSimplicialDeleteVertexFiveIso :
    c5AppendSimplicial.deleteVertex 5 ≃g cycleGraph 5 where
  toFun x := ⟨x.1.val, by have := x.1.isLt; have h5 : x.1.val ≠ 5 := fun h ↦ x.2 (Fin.ext h); omega⟩
  invFun i := ⟨⟨i.val, by omega⟩, fun h ↦
    by have h5 := congrArg Fin.val h; change i.val = 5 at h5; omega⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl
  map_rel_iff' {a b} := by
    change (cycleGraph 5).Adj _ _ ↔ c5AppendSimplicial.Adj a.1 b.1; revert a b; decide

/-- `c5AppendSimplicial.deleteVertex 5` is minimal $S$-imperfect. -/
theorem isMinimalSImperfect_deleteVertex_five_c5AppendSimplicial :
    IsMinimalSImperfect (c5AppendSimplicial.deleteVertex 5) :=
  (iso_isMinimalSImperfect_iff c5AppendSimplicialDeleteVertexFiveIso).mpr
    isMinimalSImperfect_cycleGraph_five

/-- Vertex `5` is simplicial in `c5AppendSimplicial`. -/
theorem isSimplicial_c5AppendSimplicial_five : c5AppendSimplicial.IsSimplicial 5 := by
  intro x hx y hy hne; revert hx hy hne; revert x y; decide

/-- Neither endpoint of `{0, 1}` is simplicial in `c5AppendSimplicial`. -/
theorem not_isSimplicial_c5AppendSimplicial_zero_one :
    ¬ c5AppendSimplicial.IsSimplicial 0 ∧ ¬ c5AppendSimplicial.IsSimplicial 1 :=
  ⟨fun h ↦ absurd (h (x := 4) (by decide) (y := 1) (by decide) (by decide)) (by decide),
   fun h ↦ absurd (h (x := 0) (by decide) (y := 2) (by decide) (by decide)) (by decide)⟩

/-- The $S$-independence number of `c5AppendSimplicial` is `2`. -/
theorem sIndepNumber_c5AppendSimplicial : sIndepNumber c5AppendSimplicial = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨T, hT, hcard⟩ := exists_isSIndepSet_card_eq_sIndepNumber c5AppendSimplicial
    rw [← hcard]
    have le1 (B : Finset (Fin 6)) (c : Fin 6)
        (hB : ∀ z ∈ B, c = z ∨ c5AppendSimplicial.Adj z c) : (T ∩ B).card ≤ 1 :=
      Finset.card_le_one.mpr fun x hx y hy ↦ by_contra fun hne ↦
        errata_not_both_cl_at hT c (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hne
          (hB x (Finset.mem_inter.mp hx).2) (hB y (Finset.mem_inter.mp hy).2)
    have h1 := le1 {5, 0, 1, 2} 1 (by decide); have h2 := le1 {3, 4} 3 (by decide)
    have hunion : T ⊆ (T ∩ {5, 0, 1, 2}) ∪ (T ∩ {3, 4}) := fun x hx ↦ by
      rcases (by decide : ∀ a : Fin 6, a ∈ ({5, 0, 1, 2} : Finset (Fin 6)) ∨
          a ∈ ({3, 4} : Finset (Fin 6))) x with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, h⟩)
    exact (Finset.card_le_card hunion).trans (Finset.card_union_le _ _ |>.trans (by omega))
  · simpa using card_le_sIndepNumber_of_isSIndepSet
      (errata_isSIndep_disjoint_check c5AppendSimplicial {5, 3} (by decide))

/-- The domination number of `c5AppendSimplicial` is `2`, refuting Lemma `\ref{lemma2.9}`. -/
theorem dominationNumber_c5AppendSimplicial : c5AppendSimplicial.dominationNumber = 2 := by
  refine le_antisymm ?_
    (sIndepNumber_c5AppendSimplicial ▸ sIndepNumber_le_dominationNumber c5AppendSimplicial)
  have hdom : ∀ u : Fin 6, u ∈ ({0, 3} : Finset (Fin 6)) ∨
      ∃ v ∈ ({0, 3} : Finset (Fin 6)), c5AppendSimplicial.Adj u v := by decide
  simpa using c5AppendSimplicial.dominationNumber_le_of_isDominatingSet
    (fun u hu ↦ (hdom u).resolve_left hu)

end Erratum6

end Papers.arxiv_2305_03540
