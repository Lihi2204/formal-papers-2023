module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: János Barát, Zoltán L. Blázsik, "General
   sharp upper bounds on the total coalition number", arXiv:2301.09979,
   https://arxiv.org/abs/2301.09979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2301_09979.Basic

/-!
# General Quadratic Upper Bound on the Total Coalition Number

Formalizes the structural matching-neighborhood bound on `totalCoalitionGraph G P` and Section 3's
quadratic upper bound on `totalCoalitionNumber G` in terms of `G.maxDegree` (including the improved
bound when `G.maxDegree` is odd), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_09979.edgeOutsideNeighbors`: vertices outside a matching adjacent to an
  endpoint of a matching edge in $TCG(G, \Psi)$.
- `Papers.arxiv_2301_09979.card_parts_le_maxMatchingSize_mul`:
  $|\Psi| \le \nu(TCG(G, \Psi))(\Delta(G) - \nu(TCG(G, \Psi)) + 2)$ for every total coalition
  partition $\Psi$ of an isolate-free graph $G$.
- `Papers.arxiv_2301_09979.totalCoalitionNumber_mul_four_le`:
  $4 \cdot TC(G) \le (\Delta(G) + 2)^2$.
- `Papers.arxiv_2301_09979.totalCoalitionNumber_le_div_four`:
  $TC(G) \le (\Delta(G) + 2)^2 / 4$.
- `Papers.arxiv_2301_09979.totalCoalitionNumber_le_real`:
  $(TC(G) : \mathbb{R}) \le \left(\frac{\Delta(G) + 2}{2}\right)^2$.
- `Papers.arxiv_2301_09979.totalCoalitionNumber_le_of_odd_maxDegree`:
  $TC(G) \le \frac{\Delta(G) + 1}{2} \cdot \frac{\Delta(G) + 3}{2}$ when $\Delta(G)$ is odd.

## Source correspondence

Corresponds to Section 3 of `arXiv:2301.09979`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_09979

open SimpleGraph PaperLib.SimpleGraph

section MatchingStructure

variable {V : Type*}

/-- Vertices of $TCG(G, P)$ outside `edgeMatchingVerts M` that are adjacent to at least one
endpoint of the matching edge `e`. -/
noncomputable def edgeOutsideNeighbors [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) (M : Finset (Sym2 P.parts))
    (e : Sym2 P.parts) : Finset P.parts := by
  classical
  exact Finset.univ.filter fun X ↦
    X ∉ edgeMatchingVerts M ∧ ∃ A ∈ e, (totalCoalitionGraph G P).Adj A X

@[simp]
lemma mem_edgeOutsideNeighbors [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) (M : Finset (Sym2 P.parts))
    (e : Sym2 P.parts) (X : P.parts) :
    X ∈ edgeOutsideNeighbors G P M e ↔
      X ∉ edgeMatchingVerts M ∧ ∃ A ∈ e, (totalCoalitionGraph G P).Adj A X := by
  classical
  simp [edgeOutsideNeighbors]

lemma exists_mem_edgeOutsideNeighbors_of_notMem [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsTotalCoalitionPartition G P)
    {M : Finset (Sym2 P.parts)}
    (hM : (totalCoalitionGraph G P).IsMatchingSet (M : Set (Sym2 P.parts)))
    (hMcard : M.card = (totalCoalitionGraph G P).maxMatchingSize)
    {X : P.parts} (hX : X ∉ edgeMatchingVerts M) :
    ∃ e ∈ M, X ∈ edgeOutsideNeighbors G P M e := by
  classical
  obtain ⟨A, hXA⟩ := hP.hasNoIsolatedVertices_totalCoalitionGraph X
  have hAX : (totalCoalitionGraph G P).Adj A X := hXA.symm
  have hA_mem : A ∈ edgeMatchingVerts M := by
    by_contra hA
    let M' : Finset (Sym2 P.parts) := insert s(A, X) M
    have hnotM : s(A, X) ∉ M := fun hmem ↦
      hX ((mem_edgeMatchingVerts_iff).mpr ⟨s(A, X), hmem, Sym2.mem_mk_right A X⟩)
    have hM' : (totalCoalitionGraph G P).IsMatchingSet (M' : Set (Sym2 P.parts)) := by
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, M'] at he
        rcases he with rfl | heM
        · exact hAX
        · exact hM.1 heM
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, M'] at he₁ he₂
        rcases he₁ with rfl | he₁M <;> rcases he₂ with rfl | he₂M
        · exact (hne rfl).elim
        · rw [Set.disjoint_left]
          intro Z hZ1 hZ2
          have hZ_vm : Z ∈ edgeMatchingVerts M :=
            (mem_edgeMatchingVerts_iff).mpr ⟨e₂, he₂M, hZ2⟩
          rcases Sym2.mem_iff.mp hZ1 with rfl | rfl
          · exact hA hZ_vm
          · exact hX hZ_vm
        · rw [Set.disjoint_left]
          intro Z hZ1 hZ2
          have hZ_vm : Z ∈ edgeMatchingVerts M :=
            (mem_edgeMatchingVerts_iff).mpr ⟨e₁, he₁M, hZ1⟩
          rcases Sym2.mem_iff.mp hZ2 with rfl | rfl
          · exact hA hZ_vm
          · exact hX hZ_vm
        · exact hM.2 he₁M he₂M hne
    have hcard_le := hM'.card_le_maxMatchingSize
    rw [Finset.card_insert_of_notMem hnotM, hMcard] at hcard_le
    omega
  obtain ⟨e, heM, hAe⟩ := (mem_edgeMatchingVerts_iff).mp hA_mem
  exact ⟨e, heM, (mem_edgeOutsideNeighbors G P M e X).mpr ⟨hX, A, hAe, hAX⟩⟩

lemma not_adj_distinct_endpoints_of_maxMatching [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {P : Finpartition (Finset.univ : Finset V)} {M : Finset (Sym2 P.parts)}
    (hM : (totalCoalitionGraph G P).IsMatchingSet (M : Set (Sym2 P.parts)))
    (hMcard : M.card = (totalCoalitionGraph G P).maxMatchingSize)
    {A B X₁ X₂ : P.parts} (he : s(A, B) ∈ M)
    (hX₁ : X₁ ∉ edgeMatchingVerts M) (hX₂ : X₂ ∉ edgeMatchingVerts M) (hXne : X₁ ≠ X₂)
    (hAX₁ : (totalCoalitionGraph G P).Adj A X₁) (hBX₂ : (totalCoalitionGraph G P).Adj B X₂) :
    False := by
  classical
  have hAB : A ≠ B := by simpa using hM.not_isDiag he
  have hA_vm : A ∈ edgeMatchingVerts M :=
    (mem_edgeMatchingVerts_iff).mpr ⟨s(A, B), he, Sym2.mem_mk_left A B⟩
  have hB_vm : B ∈ edgeMatchingVerts M :=
    (mem_edgeMatchingVerts_iff).mpr ⟨s(A, B), he, Sym2.mem_mk_right A B⟩
  have hAX₁_ne : s(A, X₁) ≠ s(B, X₂) := by
    intro h
    have hmem : X₁ ∈ s(B, X₂) := h ▸ Sym2.mem_mk_right A X₁
    rcases Sym2.mem_iff.mp hmem with rfl | hEq
    · exact hX₁ hB_vm
    · exact hXne hEq
  have h1_notMem : s(A, X₁) ∉ M.erase s(A, B) := fun h ↦
    hX₁ ((mem_edgeMatchingVerts_iff).mpr ⟨s(A, X₁), Finset.mem_of_mem_erase h,
      Sym2.mem_mk_right A X₁⟩)
  have h2_notMem : s(B, X₂) ∉ M.erase s(A, B) := fun h ↦
    hX₂ ((mem_edgeMatchingVerts_iff).mpr ⟨s(B, X₂), Finset.mem_of_mem_erase h,
      Sym2.mem_mk_right B X₂⟩)
  let M' : Finset (Sym2 P.parts) := insert s(A, X₁) (insert s(B, X₂) (M.erase s(A, B)))
  have hM' : (totalCoalitionGraph G P).IsMatchingSet (M' : Set (Sym2 P.parts)) := by
    refine ⟨fun e he' ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, M'] at he'
      rcases he' with rfl | rfl | heM
      · exact hAX₁
      · exact hBX₂
      · exact hM.1 (Finset.mem_of_mem_erase heM)
    · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, M'] at he₁ he₂
      rcases he₁ with rfl | rfl | he₁M <;> rcases he₂ with rfl | rfl | he₂M
      · exact (hne rfl).elim
      · rw [Set.disjoint_left]
        intro Z hZ1 hZ2
        rcases Sym2.mem_iff.mp hZ1 with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hZ2 with hZB | hZX₂
        · exact hAB hZB
        · exact hX₂ (hZX₂ ▸ hA_vm)
        · exact hX₁ (hZB ▸ hB_vm)
        · exact hXne hZX₂
      · rw [Set.disjoint_left]
        intro Z hZ1 hZ2
        have he₂_mem : e₂ ∈ M := Finset.mem_of_mem_erase he₂M
        have he₂_ne : e₂ ≠ s(A, B) := Finset.ne_of_mem_erase he₂M
        rcases Sym2.mem_iff.mp hZ1 with hZA | hZX
        · exact Set.disjoint_left.mp (hM.2 he he₂_mem he₂_ne.symm)
            (hZA ▸ Sym2.mem_mk_left A B) hZ2
        · exact hX₁ (hZX ▸ (mem_edgeMatchingVerts_iff).mpr ⟨e₂, he₂_mem, hZ2⟩)
      · rw [Set.disjoint_left]
        intro Z hZ1 hZ2
        rcases Sym2.mem_iff.mp hZ1 with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hZ2 with hZA | hZX₁
        · exact hAB hZA.symm
        · exact hX₁ (hZX₁ ▸ hB_vm)
        · exact hX₂ (hZA ▸ hA_vm)
        · exact hXne hZX₁.symm
      · exact (hne rfl).elim
      · rw [Set.disjoint_left]
        intro Z hZ1 hZ2
        have he₂_mem : e₂ ∈ M := Finset.mem_of_mem_erase he₂M
        have he₂_ne : e₂ ≠ s(A, B) := Finset.ne_of_mem_erase he₂M
        rcases Sym2.mem_iff.mp hZ1 with hZB | hZX
        · exact Set.disjoint_left.mp (hM.2 he he₂_mem he₂_ne.symm)
            (hZB ▸ Sym2.mem_mk_right A B) hZ2
        · exact hX₂ (hZX ▸ (mem_edgeMatchingVerts_iff).mpr ⟨e₂, he₂_mem, hZ2⟩)
      · rw [Set.disjoint_left]
        intro Z hZ1 hZ2
        have he₁_mem : e₁ ∈ M := Finset.mem_of_mem_erase he₁M
        have he₁_ne : e₁ ≠ s(A, B) := Finset.ne_of_mem_erase he₁M
        rcases Sym2.mem_iff.mp hZ2 with hZA | hZX
        · exact Set.disjoint_left.mp (hM.2 he he₁_mem he₁_ne.symm)
            (hZA ▸ Sym2.mem_mk_left A B) hZ1
        · exact hX₁ (hZX ▸ (mem_edgeMatchingVerts_iff).mpr ⟨e₁, he₁_mem, hZ1⟩)
      · rw [Set.disjoint_left]
        intro Z hZ1 hZ2
        have he₁_mem : e₁ ∈ M := Finset.mem_of_mem_erase he₁M
        have he₁_ne : e₁ ≠ s(A, B) := Finset.ne_of_mem_erase he₁M
        rcases Sym2.mem_iff.mp hZ2 with hZB | hZX
        · exact Set.disjoint_left.mp (hM.2 he he₁_mem he₁_ne.symm)
            (hZB ▸ Sym2.mem_mk_right A B) hZ1
        · exact hX₂ (hZX ▸ (mem_edgeMatchingVerts_iff).mpr ⟨e₁, he₁_mem, hZ1⟩)
      · exact hM.2 (Finset.mem_of_mem_erase he₁M) (Finset.mem_of_mem_erase he₂M) hne
  have hcard_le := hM'.card_le_maxMatchingSize
  have hcard_M' : M'.card = M.card + 1 := by
    have hnot1 : s(A, X₁) ∉ insert s(B, X₂) (M.erase s(A, B)) := by
      simp [hAX₁_ne, h1_notMem]
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem h2_notMem,
      Finset.card_erase_of_mem he]
    have hpos : 0 < M.card := Finset.card_pos.mpr ⟨s(A, B), he⟩
    omega
  rw [hcard_M', hMcard] at hcard_le
  omega

lemma exists_unique_endpoint_adj_of_two_le_card [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {P : Finpartition (Finset.univ : Finset V)} {M : Finset (Sym2 P.parts)}
    (hM : (totalCoalitionGraph G P).IsMatchingSet (M : Set (Sym2 P.parts)))
    (hMcard : M.card = (totalCoalitionGraph G P).maxMatchingSize)
    {e : Sym2 P.parts} (he : e ∈ M) (hcard : 2 ≤ (edgeOutsideNeighbors G P M e).card) :
    ∃ A ∈ e, ∃ B ∈ e, A ≠ B ∧
      ∀ X ∈ edgeOutsideNeighbors G P M e,
        (totalCoalitionGraph G P).Adj A X ∧ ¬ (totalCoalitionGraph G P).Adj B X := by
  classical
  have hnd : ¬ e.IsDiag := hM.not_isDiag he
  induction e using Sym2.ind with | _ A B =>
  have hAB : A ≠ B := by simpa using hnd
  obtain ⟨X₁, hX₁, X₂, hX₂, hne⟩ := Finset.one_lt_card.mp hcard
  have hX₁' := (mem_edgeOutsideNeighbors G P M s(A, B) X₁).mp hX₁
  have hX₂' := (mem_edgeOutsideNeighbors G P M s(A, B) X₂).mp hX₂
  by_cases hA : ∀ X ∈ edgeOutsideNeighbors G P M s(A, B),
      (totalCoalitionGraph G P).Adj A X ∧ ¬ (totalCoalitionGraph G P).Adj B X
  · exact ⟨A, Sym2.mem_mk_left A B, B, Sym2.mem_mk_right A B, hAB, hA⟩
  · push Not at hA
    obtain ⟨Y, hY, hYA⟩ := hA
    have hY' := (mem_edgeOutsideNeighbors G P M s(A, B) Y).mp hY
    have hBY : (totalCoalitionGraph G P).Adj B Y := by
      by_cases hAY : (totalCoalitionGraph G P).Adj A Y
      · exact hYA hAY
      · obtain ⟨C, hCe, hCY⟩ := hY'.2
        rcases Sym2.mem_iff.mp hCe with rfl | rfl
        · exact (hAY hCY).elim
        · exact hCY
    have hnotA : ∀ X ∈ edgeOutsideNeighbors G P M s(A, B),
        X ≠ Y → ¬ (totalCoalitionGraph G P).Adj A X := by
      intro X hX hXY hAX
      have hX' := (mem_edgeOutsideNeighbors G P M s(A, B) X).mp hX
      exact not_adj_distinct_endpoints_of_maxMatching hM hMcard he hX'.1 hY'.1 hXY hAX hBY
    have hB_other : ∀ X ∈ edgeOutsideNeighbors G P M s(A, B),
        X ≠ Y → (totalCoalitionGraph G P).Adj B X := by
      intro X hX hXY
      obtain ⟨C, hCe, hCX⟩ := ((mem_edgeOutsideNeighbors G P M s(A, B) X).mp hX).2
      rcases Sym2.mem_iff.mp hCe with rfl | rfl
      · exact (hnotA X hX hXY hCX).elim
      · exact hCX
    obtain ⟨Z, hZ, hZY⟩ : ∃ Z ∈ edgeOutsideNeighbors G P M s(A, B), Z ≠ Y := by
      by_cases h1 : X₁ = Y
      · exact ⟨X₂, hX₂, h1 ▸ hne.symm⟩
      · exact ⟨X₁, hX₁, h1⟩
    have hZ' := (mem_edgeOutsideNeighbors G P M s(A, B) Z).mp hZ
    have hBZ := hB_other Z hZ hZY
    have hnotAY : ¬ (totalCoalitionGraph G P).Adj A Y := fun hAY ↦
      not_adj_distinct_endpoints_of_maxMatching hM hMcard he hY'.1 hZ'.1 hZY.symm hAY hBZ
    refine ⟨B, Sym2.mem_mk_right A B, A, Sym2.mem_mk_left A B, hAB.symm, fun X hX ↦ ?_⟩
    by_cases hXY : X = Y
    · subst hXY; exact ⟨hBY, hnotAY⟩
    · exact ⟨hB_other X hX hXY, hnotA X hX hXY⟩

lemma card_edgeOutsideNeighbors_add_card_le_maxDegree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsTotalCoalitionPartition G P) {M : Finset (Sym2 P.parts)}
    (hM : (totalCoalitionGraph G P).IsMatchingSet (M : Set (Sym2 P.parts)))
    {e : Sym2 P.parts} (he : e ∈ M) {A B : P.parts} (hAe : A ∈ e) (hBe : B ∈ e) (hAB : A ≠ B)
    (hall : ∀ X ∈ edgeOutsideNeighbors G P M e, (totalCoalitionGraph G P).Adj A X) :
    (edgeOutsideNeighbors G P M e).card + M.card ≤ G.maxDegree := by
  classical
  have hnotA : ¬ IsTotalDominatingSet G (A.1 : Set V) := hP.1 A.1 A.2
  rw [isTotalDominatingSet_iff, not_forall] at hnotA
  obtain ⟨v, hv⟩ := hnotA
  push Not at hv
  have hwit_adj : ∀ {C : P.parts}, (totalCoalitionGraph G P).Adj A C →
      ∃ w ∈ G.neighborFinset v, w ∈ C.1 := by
    intro C hAC
    obtain ⟨w, hwAC, hvw⟩ := hAC.2.2.2 v
    rcases hwAC with hwA | hwC
    · exact (hv w hwA hvw).elim
    · exact ⟨w, (mem_neighborFinset G v w).mpr hvw, Finset.mem_coe.mp hwC⟩
  have hAB_adj : (totalCoalitionGraph G P).Adj A B := by
    have he_edge : e ∈ (totalCoalitionGraph G P).edgeSet := hM.1 he
    induction e using Sym2.ind with | _ C D =>
    rcases Sym2.mem_iff.mp hAe with rfl | rfl <;>
      rcases Sym2.mem_iff.mp hBe with rfl | rfl
    · exact (hAB rfl).elim
    · exact he_edge
    · exact he_edge.symm
    · exact (hAB rfl).elim
  let witOut : edgeOutsideNeighbors G P M e → {w : V // w ∈ G.neighborFinset v} := fun X ↦
    let h := hwit_adj (hall X.1 X.2)
    ⟨h.choose, h.choose_spec.1⟩
  have hwitOut_mem : ∀ X, (witOut X).1 ∈ X.1.1 := fun X ↦
    (hwit_adj (hall X.1 X.2)).choose_spec.2
  let wB := hwit_adj hAB_adj
  have hwB_N : wB.choose ∈ G.neighborFinset v := wB.choose_spec.1
  have hwB_mem : wB.choose ∈ B.1 := wB.choose_spec.2
  have hM_wit : ∀ e' ∈ M.erase e,
      ∃ C ∈ e', ∃ w ∈ G.neighborFinset v, w ∈ C.1 := by
    intro e' he'
    have he'_mem : e' ∈ M := Finset.mem_of_mem_erase he'
    have he'_edge : e' ∈ (totalCoalitionGraph G P).edgeSet := hM.1 he'_mem
    induction e' using Sym2.ind with | _ C D =>
    obtain ⟨w, hwCD, hvw⟩ := he'_edge.2.2.2 v
    rcases hwCD with hwC | hwD
    · exact ⟨C, Sym2.mem_mk_left C D, w, (mem_neighborFinset G v w).mpr hvw,
        Finset.mem_coe.mp hwC⟩
    · exact ⟨D, Sym2.mem_mk_right C D, w, (mem_neighborFinset G v w).mpr hvw,
        Finset.mem_coe.mp hwD⟩
  let cls : (edgeOutsideNeighbors G P M e ⊕ Unit ⊕ (M.erase e)) → P.parts := fun x ↦ match x with
    | .inl X => X.1
    | .inr (.inl ()) => B
    | .inr (.inr e') => (hM_wit e'.1 e'.2).choose
  let wit : (edgeOutsideNeighbors G P M e ⊕ Unit ⊕ (M.erase e)) → G.neighborFinset v :=
    fun x ↦ match x with
    | .inl X => witOut X
    | .inr (.inl ()) => ⟨wB.choose, hwB_N⟩
    | .inr (.inr e') =>
        let h := (hM_wit e'.1 e'.2).choose_spec.2
        ⟨h.choose, h.choose_spec.1⟩
  have hwit_mem : ∀ x, (wit x).1 ∈ (cls x).1 := fun x ↦ match x with
    | .inl X => hwitOut_mem X
    | .inr (.inl ()) => hwB_mem
    | .inr (.inr e') => (hM_wit e'.1 e'.2).choose_spec.2.choose_spec.2
  have hcls_inj : Function.Injective cls := by
    intro x y hxy
    rcases x with X | (⟨⟩ | e₁) <;> rcases y with Y | (⟨⟩ | e₂)
    · exact congrArg Sum.inl (Subtype.ext hxy)
    · dsimp only [cls] at hxy
      have hXnot := ((mem_edgeOutsideNeighbors G P M e X.1).mp X.2).1
      have hBvm : B ∈ edgeMatchingVerts M := (mem_edgeMatchingVerts_iff).mpr ⟨e, he, hBe⟩
      exact (hXnot (hxy ▸ hBvm)).elim
    · dsimp only [cls] at hxy
      have hXnot := ((mem_edgeOutsideNeighbors G P M e X.1).mp X.2).1
      have hCmem : (hM_wit e₂.1 e₂.2).choose ∈ e₂.1 := (hM_wit e₂.1 e₂.2).choose_spec.1
      have hCvm : (hM_wit e₂.1 e₂.2).choose ∈ edgeMatchingVerts M :=
        (mem_edgeMatchingVerts_iff).mpr ⟨e₂.1, Finset.mem_of_mem_erase e₂.2, hCmem⟩
      exact (hXnot (hxy ▸ hCvm)).elim
    · dsimp only [cls] at hxy
      have hYnot := ((mem_edgeOutsideNeighbors G P M e Y.1).mp Y.2).1
      have hBvm : B ∈ edgeMatchingVerts M := (mem_edgeMatchingVerts_iff).mpr ⟨e, he, hBe⟩
      exact (hYnot (hxy ▸ hBvm)).elim
    · rfl
    · dsimp only [cls] at hxy
      have hCmem : (hM_wit e₂.1 e₂.2).choose ∈ e₂.1 := (hM_wit e₂.1 e₂.2).choose_spec.1
      have hdisj := hM.2 he (Finset.mem_of_mem_erase e₂.2) (Finset.ne_of_mem_erase e₂.2).symm
      exact (Set.disjoint_left.mp hdisj hBe (hxy ▸ hCmem)).elim
    · dsimp only [cls] at hxy
      have hYnot := ((mem_edgeOutsideNeighbors G P M e Y.1).mp Y.2).1
      have hCmem : (hM_wit e₁.1 e₁.2).choose ∈ e₁.1 := (hM_wit e₁.1 e₁.2).choose_spec.1
      have hCvm : (hM_wit e₁.1 e₁.2).choose ∈ edgeMatchingVerts M :=
        (mem_edgeMatchingVerts_iff).mpr ⟨e₁.1, Finset.mem_of_mem_erase e₁.2, hCmem⟩
      exact (hYnot (hxy ▸ hCvm)).elim
    · dsimp only [cls] at hxy
      have hCmem : (hM_wit e₁.1 e₁.2).choose ∈ e₁.1 := (hM_wit e₁.1 e₁.2).choose_spec.1
      have hdisj := hM.2 he (Finset.mem_of_mem_erase e₁.2) (Finset.ne_of_mem_erase e₁.2).symm
      exact (Set.disjoint_left.mp hdisj hBe (hxy ▸ hCmem)).elim
    · dsimp only [cls] at hxy
      by_cases he12 : e₁.1 = e₂.1
      · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext he12)
      · have hdisj := hM.2 (Finset.mem_of_mem_erase e₁.2) (Finset.mem_of_mem_erase e₂.2) he12
        have hC₁ : (hM_wit e₁.1 e₁.2).choose ∈ e₁.1 := (hM_wit e₁.1 e₁.2).choose_spec.1
        have hC₂ : (hM_wit e₂.1 e₂.2).choose ∈ e₂.1 := (hM_wit e₂.1 e₂.2).choose_spec.1
        exact (Set.disjoint_left.mp hdisj hC₁ (hxy ▸ hC₂)).elim
  have hwit_inj : Function.Injective wit := by
    intro x y hxy
    apply hcls_inj
    apply Subtype.ext
    by_contra hne
    have hdisj := P.disjoint (cls x).2 (cls y).2 hne
    exact Finset.disjoint_left.mp hdisj (hwit_mem x) (congrArg Subtype.val hxy ▸ hwit_mem y)
  have hle_card := Fintype.card_le_of_injective wit hwit_inj
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_unit,
    card_neighborFinset_eq_degree, Finset.card_erase_of_mem he] at hle_card
  have hMpos : 1 ≤ M.card := Finset.one_le_card.mpr ⟨e, he⟩
  have hdeg : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
  omega

lemma card_edgeOutsideNeighbors_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsTotalCoalitionPartition G P) {M : Finset (Sym2 P.parts)}
    (hM : (totalCoalitionGraph G P).IsMatchingSet (M : Set (Sym2 P.parts)))
    (hMcard : M.card = (totalCoalitionGraph G P).maxMatchingSize)
    (hlt : M.card < G.maxDegree) {e : Sym2 P.parts} (he : e ∈ M) :
    (edgeOutsideNeighbors G P M e).card ≤ G.maxDegree - M.card := by
  by_cases hle1 : (edgeOutsideNeighbors G P M e).card ≤ 1
  · omega
  · have h2 : 2 ≤ (edgeOutsideNeighbors G P M e).card := by omega
    obtain ⟨A, hAe, B, hBe, hAB, hall⟩ :=
      exists_unique_endpoint_adj_of_two_le_card hM hMcard he h2
    have hsum := card_edgeOutsideNeighbors_add_card_le_maxDegree hP hM he hAe hBe hAB
      (fun X hX ↦ (hall X hX).1)
    omega

/-- For any total coalition partition `P` of an isolate-free graph `G`, letting
$m = \nu(TCG(G, P))$, the number of classes satisfies
$|P| \le m(\Delta(G) - m + 2)$. -/
theorem card_parts_le_maxMatchingSize_mul [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices)
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsTotalCoalitionPartition G P) :
    P.parts.card ≤ (totalCoalitionGraph G P).maxMatchingSize *
      (G.maxDegree - (totalCoalitionGraph G P).maxMatchingSize + 2) := by
  classical
  cases isEmpty_or_nonempty V
  · have hemp : P.parts = ∅ := by
      ext A
      simp only [Finset.notMem_empty, iff_false]
      intro hA
      obtain ⟨v, _⟩ := P.nonempty_of_mem_parts hA
      exact isEmptyElim v
    simp [hemp]
  obtain ⟨M, hM, hMcard⟩ := (totalCoalitionGraph G P).exists_isMatchingSet_card_eq_maxMatchingSize
  have hm_le : (totalCoalitionGraph G P).maxMatchingSize ≤ G.maxDegree :=
    totalCoalitionGraph_maxMatchingSize_le P
  rcases eq_or_lt_of_le hm_le with heq | hlt
  · have hMcard' : M.card = G.maxDegree := hMcard.trans heq
    obtain ⟨_, _, hparts⟩ := forall_of_totalCoalitionGraph_maxMatchingSize_eq hG hM hMcard'
    rw [heq, Nat.sub_self, zero_add, mul_comm, hparts]
  · have hlt' : M.card < G.maxDegree := hMcard.symm ▸ hlt
    have hcov : Finset.univ \ edgeMatchingVerts M ⊆ M.biUnion (edgeOutsideNeighbors G P M) := by
      intro X hX
      rw [Finset.mem_sdiff] at hX
      obtain ⟨e, heM, heOut⟩ := exists_mem_edgeOutsideNeighbors_of_notMem hP hM hMcard hX.2
      exact Finset.mem_biUnion.mpr ⟨e, heM, heOut⟩
    have h_out : (Finset.univ \ edgeMatchingVerts M).card ≤
        M.card * (G.maxDegree - M.card) := by
      calc
        (Finset.univ \ edgeMatchingVerts M).card
            ≤ (M.biUnion (edgeOutsideNeighbors G P M)).card := Finset.card_le_card hcov
        _ ≤ ∑ e ∈ M, (edgeOutsideNeighbors G P M e).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ M, (G.maxDegree - M.card) := Finset.sum_le_sum fun e he ↦
              card_edgeOutsideNeighbors_le hP hM hMcard hlt' he
        _ = M.card * (G.maxDegree - M.card) := by simp
    have h_part : P.parts.card =
        (edgeMatchingVerts M).card + (Finset.univ \ edgeMatchingVerts M).card := by
      have hcard_univ : (Finset.univ : Finset P.parts).card =
          (edgeMatchingVerts M).card + (Finset.univ \ edgeMatchingVerts M).card := by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
      simpa [Fintype.card_coe] using hcard_univ
    rw [h_part, hM.card_edgeMatchingVerts, ← hMcard]
    calc
      2 * M.card + (Finset.univ \ edgeMatchingVerts M).card
          ≤ 2 * M.card + M.card * (G.maxDegree - M.card) := Nat.add_le_add_left h_out _
      _ = M.card * (G.maxDegree - M.card + 2) := by ring

end MatchingStructure

/-! ### 2. Quadratic Upper Bound (Section 3) -/

section QuadraticBounds

variable {V : Type*}

private lemma four_mul_product_le_sq_add_two {m Δ : ℕ} (hm : m ≤ Δ) :
    4 * (m * (Δ - m + 2)) ≤ (Δ + 2) ^ 2 := by
  let b := Δ - m + 2
  have hb : Δ + 2 = m + b := by omega
  change 4 * (m * b) ≤ (Δ + 2) ^ 2
  rw [hb]
  rcases le_total m b with h | h
  · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h
    rw [hc]
    calc
      4 * (m * (m + c)) = 4 * m ^ 2 + 4 * m * c := by ring
      _ ≤ 4 * m ^ 2 + 4 * m * c + c ^ 2 := Nat.le_add_right _ _
      _ = (m + (m + c)) ^ 2 := by ring
  · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h
    rw [hc]
    calc
      4 * ((b + c) * b) = 4 * b ^ 2 + 4 * b * c := by ring
      _ ≤ 4 * b ^ 2 + 4 * b * c + c ^ 2 := Nat.le_add_right _ _
      _ = (b + c + b) ^ 2 := by ring

private lemma product_le_of_odd {m Δ : ℕ} (hm : m ≤ Δ) (hodd : Odd Δ) :
    m * (Δ - m + 2) ≤ ((Δ + 1) / 2) * ((Δ + 3) / 2) := by
  obtain ⟨r, rfl⟩ := hodd
  have hr1 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
  have hr2 : (2 * r + 1 + 3) / 2 = r + 2 := by omega
  rw [hr1, hr2]
  let b := 2 * r + 1 - m + 2
  have hb : m + b = 2 * r + 3 := by omega
  change m * b ≤ (r + 1) * (r + 2)
  have hmul4 : 4 * (m * b) ≤ 4 * ((r + 1) * (r + 2)) := by
    rcases le_total m b with h | h
    · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h
      have hc1 : 1 ≤ c := by omega
      have hsq : 1 ≤ c ^ 2 := Nat.one_le_pow 2 c hc1
      have hid : (2 * r + 3) ^ 2 = 4 * (m * b) + c ^ 2 := by
        rw [← hb, hc]; ring
      have hsq_eq : (2 * r + 3) ^ 2 = 4 * ((r + 1) * (r + 2)) + 1 := by ring
      omega
    · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h
      have hc1 : 1 ≤ c := by omega
      have hsq : 1 ≤ c ^ 2 := Nat.one_le_pow 2 c hc1
      have hid : (2 * r + 3) ^ 2 = 4 * (m * b) + c ^ 2 := by
        rw [← hb, hc]; ring
      have hsq_eq : (2 * r + 3) ^ 2 = 4 * ((r + 1) * (r + 2)) + 1 := by ring
      omega
  omega

/-- For any finite simple isolate-free graph `G`, $4 \cdot TC(G) \le (\Delta(G) + 2)^2$. -/
theorem totalCoalitionNumber_mul_four_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices) :
    4 * totalCoalitionNumber G ≤ (G.maxDegree + 2) ^ 2 := by
  rcases Nat.eq_zero_or_pos (totalCoalitionNumber G) with h0 | hpos
  · simp [h0]
  · obtain ⟨P, hP, hcard⟩ := exists_isOptimalTotalCoalitionPartition_of_pos hpos
    rw [← hcard]
    have h1 := Nat.mul_le_mul_left 4 (card_parts_le_maxMatchingSize_mul hG hP)
    have h2 := four_mul_product_le_sq_add_two (totalCoalitionGraph_maxMatchingSize_le (G := G) P)
    exact h1.trans h2

/-- For any finite simple isolate-free graph `G`, $TC(G) \le \lfloor (\Delta(G) + 2)^2 / 4 \rfloor$.
-/
theorem totalCoalitionNumber_le_div_four [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices) :
    totalCoalitionNumber G ≤ (G.maxDegree + 2) ^ 2 / 4 := by
  have h := totalCoalitionNumber_mul_four_le hG
  omega

/-- Real-valued quadratic upper bound on the total coalition number:
$(TC(G) : \mathbb{R}) \le \left(\frac{\Delta(G) + 2}{2}\right)^2$. -/
theorem totalCoalitionNumber_le_real [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices) :
    (totalCoalitionNumber G : ℝ) ≤ (((G.maxDegree : ℝ) + 2) / 2) ^ 2 := by
  have h : (4 : ℝ) * (totalCoalitionNumber G : ℝ) ≤ ((G.maxDegree : ℝ) + 2) ^ 2 := by
    exact_mod_cast totalCoalitionNumber_mul_four_le hG
  linarith

/-- When $\Delta(G)$ is odd, $TC(G) \le \frac{\Delta(G) + 1}{2} \cdot \frac{\Delta(G) + 3}{2}$. -/
theorem totalCoalitionNumber_le_of_odd_maxDegree [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices) (hodd : Odd G.maxDegree) :
    totalCoalitionNumber G ≤ ((G.maxDegree + 1) / 2) * ((G.maxDegree + 3) / 2) := by
  refine totalCoalitionNumber_le_of_forall_isTotalCoalitionPartition fun P hP ↦ ?_
  exact (card_parts_le_maxMatchingSize_mul hG hP).trans
    (product_le_of_odd (totalCoalitionGraph_maxMatchingSize_le P) hodd)

end QuadraticBounds

end Papers.arxiv_2301_09979
