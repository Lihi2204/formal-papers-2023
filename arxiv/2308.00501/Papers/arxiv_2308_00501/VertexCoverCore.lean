module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00501.Odometer

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2: Vertex-Cover Twin-Class Core Solver

This module defines the twin-class vertex-cover solver `vcStep` / `vcSolve` underlying Proposition 3
(`\label{prop:fpt-for-vc}`), proves its exact soundness and completeness for any duplicate-free
vertex cover `X` of `G.induced`, and establishes polynomial-time certificates for `matchesMask`,
`vcDeleteOne`, `vcTestMask`, and `vcStep`.

## Main definitions

* `Papers.«arxiv-2308.00501».matchesMask`: check whether `v`'s `X`-neighborhood matches `mask`.
* `Papers.«arxiv-2308.00501».vcDeleteOne`: apply one vertex-cover or twin-class deletion choice.
* `Papers.«arxiv-2308.00501».vcTestMask`: test whether the `mask`-subset of `X \ D` anchors a
  `K_{i, j}` in `deleteVerts G D`.
* `Papers.«arxiv-2308.00501».vcStep`, `vcSolve`: exact vertex-cover BFVD solver.

## Main results

* `Papers.«arxiv-2308.00501».vcTestMask_all_iff_isBicliqueFree`: biclique-freeness test over `X`.
* `Papers.«arxiv-2308.00501».twin_iso_of_same_class_counts`: twin-exchange graph isomorphism.
* `Papers.«arxiv-2308.00501».vcStep_spec`, `vcSolve_eq_true_iff`: exact solver correctness.
* `Papers.«arxiv-2308.00501».computableInPolyTime_vcStep`: polynomial-time step certificate.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Twin-class vertex-cover solver definitions -/

/-- Test whether vertex `v`'s neighborhood inside `X` matches the bitmask `mask`. -/
def matchesMask (G : Graph) (X : List ℕ) (mask : ℕ) (v : ℕ) : Bool :=
  X.zipIdx.all (fun p => G.adjBool v p.1 == mask.testBit p.2)

/-- Apply one deletion choice in `0 .. X.length + 2 ^ X.length` to a candidate solution `D`:
* `0`: skip;
* `1 .. X.length`: delete the `(choice - 1)`-th vertex of `X`;
* `X.length + 1 + mask`: delete the first undeleted vertex outside `X` matching `mask`. -/
def vcDeleteOne (G : Graph) (X : List ℕ) (D : List ℕ) (choice : ℕ) : List ℕ :=
  if choice == 0 then D
  else if choice ≤ X.length then
    let v := X.getD (choice - 1) 0
    if D.any (· == v) then D else v :: D
  else
    let mask := choice - (X.length + 1)
    match (G.distinctVertices.filter (fun v =>
        !X.any (· == v) && !D.any (· == v) && matchesMask G X mask v)).head? with
    | some v => v :: D
    | none => D

/-- Check that the subset of `X \ D` indexed by `mask` does not form either side of a `K_{i, j}`
in `deleteVerts G D`. -/
def vcTestMask (G : Graph) (X D : List ℕ) (i j mask : ℕ) : Bool :=
  let G' := deleteVerts G D
  let A := (subsetByMask X mask).filter (fun v => !D.any (· == v))
  let B := commonNeighbors G' A
  !((A.length == i && decide (j ≤ B.length)) || (A.length == j && decide (i ≤ B.length)))

/-- One step of the vertex-cover BFVD solver over `(digits, mask, okSoFar, found)`. -/
def vcStep (G : Graph) (X : List ℕ) (i j base lim : ℕ)
    (st : List ℕ × ℕ × Bool × Bool) : List ℕ × ℕ × Bool × Bool :=
  let digits := st.1
  let mask := st.2.1
  let okSoFar := st.2.2.1
  let found := st.2.2.2
  let D := digits.foldl (vcDeleteOne G X) []
  let ok := okSoFar && vcTestMask G X D i j mask
  if mask + 1 < lim then (digits, mask + 1, ok, found)
  else (nextOdometer base digits, 0, true, found || ok)

/-- Exact \textsc{BFVD} decider parameterized by any duplicate-free vertex cover `X` of `G`. -/
def vcSolve (G : Graph) (X : List ℕ) (i j k : ℕ) : Bool :=
  if X.length ≤ k then true
  else
    let lim := 2 ^ X.length
    let base := 1 + X.length + lim
    ((vcStep G X i j base lim)^[base ^ k * lim] (List.replicate k 0, 0, true, false)).2.2.2

/-- Iterating `vcStep` preserves the digit list length. -/
theorem vcStep_iterate_length (G : Graph) (X : List ℕ) (i j base lim n : ℕ)
    (s : List ℕ × ℕ × Bool × Bool) :
    ((vcStep G X i j base lim)^[n] s).1.length = s.1.length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [vcStep]
    split_ifs
    · exact ih
    · rw [length_nextOdometer]; exact ih

/-- Iterating `vcStep` preserves the mask bound `< lim` whenever `0 < lim`. -/
theorem vcStep_iterate_mask_lt (G : Graph) (X : List ℕ) (i j base lim n : ℕ)
    (hlim : 0 < lim) (s : List ℕ × ℕ × Bool × Bool) (hs : s.2.1 < lim) :
    ((vcStep G X i j base lim)^[n] s).2.1 < lim := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [vcStep]
    split_ifs with hlt
    · exact hlt
    · exact hlim

/-- Value of `vcSolve` when `X.length ≤ k`. -/
theorem vcSolve_of_le (G : Graph) (X : List ℕ) (i j k : ℕ) (h : X.length ≤ k) :
    vcSolve G X i j k = true := by
  simp [vcSolve, h]

/-- Value of `vcSolve` when `k < X.length`. -/
theorem vcSolve_of_lt (G : Graph) (X : List ℕ) (i j k : ℕ) (h : k < X.length) :
    vcSolve G X i j k =
      ((vcStep G X i j (1 + X.length + 2 ^ X.length) (2 ^ X.length))^[
        (1 + X.length + 2 ^ X.length) ^ k * 2 ^ X.length]
        (List.replicate k 0, 0, true, false)).2.2.2 := by
  simp [vcSolve, Nat.not_le_of_lt h]

/-! ### Soundness and completeness of `vcTestMask`, `twin_iso`, `vcStep`, and `vcSolve` -/

/-- Exact characterization of `IsBicliqueFree (deleteVerts G D).induced i j` via `vcTestMask`
whenever `X` is a duplicate-free vertex cover of `G.induced`. -/
theorem vcTestMask_all_iff_isBicliqueFree {G : Graph} {X D : List ℕ} {i j : ℕ}
    (hXnd : X.Nodup) (hXmem : ∀ v ∈ X, v ∈ G.vertices)
    (hXvc : G.induced.IsVertexCover { v : { u // u ∈ G.vertices } | v.1 ∈ X })
    (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (∀ mask < 2 ^ X.length, vcTestMask G X D i j mask = true) ↔
      IsBicliqueFree (deleteVerts G D).induced i j := by
  classical
  rw [isBicliqueFree_iff, hasBiclique_iff]
  constructor
  · intro hall ⟨S, T, hST⟩
    obtain ⟨_, hScard, hTcard, hadjST⟩ := isBiclique_iff.mp hST
    have hside : (∀ s ∈ S, s.1 ∈ X) ∨ (∀ t ∈ T, t.1 ∈ X) := by
      by_contra hnot
      push Not at hnot
      obtain ⟨⟨s, hs, hsX⟩, ⟨t, ht, htX⟩⟩ := hnot
      have hadj' : G.induced.Adj ⟨s.1, (mem_deleteVerts_vertices.mp s.2).1⟩
          ⟨t.1, (mem_deleteVerts_vertices.mp t.2).1⟩ :=
        (deleteVerts_induced_adj_iff G D s t).mp (hadjST s hs t ht)
      rcases hXvc hadj' with h | h
      · exact hsX h
      · exact htX h
    rcases hside with hSX | hTX
    · obtain ⟨mask, hmask_lt, hmask⟩ := exists_mask_subsetByMask hXnd (fun v => ∃ s ∈ S, s.1 = v)
      have hok := hall mask hmask_lt
      let G' := deleteVerts G D
      set A := (subsetByMask X mask).filter (fun v => !D.any (· == v))
      set B := commonNeighbors G' A
      have hAnd : A.Nodup := (nodup_subsetByMask hXnd mask).filter _
      have hA_iff : ∀ s : { u // u ∈ G'.vertices }, s ∈ S ↔ s.1 ∈ A := by
        intro s
        simp only [A, List.mem_filter, hmask s.1, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
        constructor
        · intro hs
          have hsD : s.1 ∉ D := (mem_deleteVerts_vertices.mp s.2).2
          exact ⟨⟨hSX s hs, ⟨s, hs, rfl⟩⟩, fun d hd hds => hsD (hds ▸ hd)⟩
        · rintro ⟨⟨_, ⟨s', hs', hss'⟩⟩, _⟩
          exact Subtype.ext hss' ▸ hs'
      have hAlen : A.length = i := by
        have himg : S.image Subtype.val = A.toFinset := by
          ext v
          simp only [Finset.mem_image, List.mem_toFinset]
          constructor
          · rintro ⟨s, hs, rfl⟩; exact (hA_iff s).mp hs
          · intro hv
            have hv' := List.mem_filter.mp hv
            obtain ⟨_, ⟨s, hs, rfl⟩⟩ := (hmask v).mp hv'.1
            exact ⟨s, hs, rfl⟩
        rw [← List.toFinset_card_of_nodup hAnd, ← himg,
          Finset.card_image_of_injective S Subtype.val_injective, hScard]
      have hT_sub_B : ∀ t ∈ T, t.1 ∈ B := by
        intro t ht
        rw [mem_commonNeighbors_iff]
        refine ⟨t.2, fun a ha => ?_⟩
        obtain ⟨_, ⟨s, hs, rfl⟩⟩ := (hmask a).mp (List.mem_filter.mp ha).1
        exact (Graph.adjBool_eq_true_iff G' s.1 t.1).mpr (hadjST s hs t ht)
      have hBge : j ≤ B.length := by
        have hinj : T.image Subtype.val ⊆ B.toFinset := by
          intro v hv
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
          exact List.mem_toFinset.mpr (hT_sub_B t ht)
        calc j = T.card := hTcard.symm
          _ = (T.image Subtype.val).card :=
            (Finset.card_image_of_injective T Subtype.val_injective).symm
          _ ≤ B.toFinset.card := Finset.card_le_card hinj
          _ ≤ B.length := List.toFinset_card_le B
      simp only [vcTestMask, G', A, B, hAlen, beq_self_eq_true, hBge, decide_true, Bool.and_true,
        Bool.true_or, Bool.not_true, Bool.false_eq_true] at hok
    · obtain ⟨mask, hmask_lt, hmask⟩ := exists_mask_subsetByMask hXnd (fun v => ∃ t ∈ T, t.1 = v)
      have hok := hall mask hmask_lt
      let G' := deleteVerts G D
      set A := (subsetByMask X mask).filter (fun v => !D.any (· == v))
      set B := commonNeighbors G' A
      have hAnd : A.Nodup := (nodup_subsetByMask hXnd mask).filter _
      have hA_iff : ∀ t : { u // u ∈ G'.vertices }, t ∈ T ↔ t.1 ∈ A := by
        intro t
        simp only [A, List.mem_filter, hmask t.1, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
        constructor
        · intro ht
          have htD : t.1 ∉ D := (mem_deleteVerts_vertices.mp t.2).2
          exact ⟨⟨hTX t ht, ⟨t, ht, rfl⟩⟩, fun d hd hdt => htD (hdt ▸ hd)⟩
        · rintro ⟨⟨_, ⟨t', ht', htt'⟩⟩, _⟩
          exact Subtype.ext htt' ▸ ht'
      have hAlen : A.length = j := by
        have himg : T.image Subtype.val = A.toFinset := by
          ext v
          simp only [Finset.mem_image, List.mem_toFinset]
          constructor
          · rintro ⟨t, ht, rfl⟩; exact (hA_iff t).mp ht
          · intro hv
            have hv' := List.mem_filter.mp hv
            obtain ⟨_, ⟨t, ht, rfl⟩⟩ := (hmask v).mp hv'.1
            exact ⟨t, ht, rfl⟩
        rw [← List.toFinset_card_of_nodup hAnd, ← himg,
          Finset.card_image_of_injective T Subtype.val_injective, hTcard]
      have hS_sub_B : ∀ s ∈ S, s.1 ∈ B := by
        intro s hs
        rw [mem_commonNeighbors_iff]
        refine ⟨s.2, fun a ha => ?_⟩
        obtain ⟨_, ⟨t, ht, rfl⟩⟩ := (hmask a).mp (List.mem_filter.mp ha).1
        exact (Graph.adjBool_eq_true_iff G' t.1 s.1).mpr (hadjST s hs t ht).symm
      have hBge : i ≤ B.length := by
        have hinj : S.image Subtype.val ⊆ B.toFinset := by
          intro v hv
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
          exact List.mem_toFinset.mpr (hS_sub_B s hs)
        calc i = S.card := hScard.symm
          _ = (S.image Subtype.val).card :=
            (Finset.card_image_of_injective S Subtype.val_injective).symm
          _ ≤ B.toFinset.card := Finset.card_le_card hinj
          _ ≤ B.length := List.toFinset_card_le B
      simp only [vcTestMask, G', A, B, hAlen, beq_self_eq_true, hBge, decide_true, Bool.and_true,
        Bool.or_true, Bool.not_true, Bool.false_eq_true] at hok
  · intro hno mask _
    by_contra hfalse
    have hnot : vcTestMask G X D i j mask = false := Bool.eq_false_iff.mpr hfalse
    let G' := deleteVerts G D
    set A := (subsetByMask X mask).filter (fun v => !D.any (· == v))
    set B := commonNeighbors G' A
    have hAnd : A.Nodup := (nodup_subsetByMask hXnd mask).filter _
    have hBnd : B.Nodup := nodup_commonNeighbors G' A
    have hA : ∀ a ∈ A, a ∈ G'.vertices := fun a ha => by
      have ha' := List.mem_filter.mp ha
      have haX : a ∈ X := (subsetByMask_sublist X mask).subset ha'.1
      have haD : a ∉ D := fun h => by
        have h2 := ha'.2
        simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h2
        exact h2 a h rfl
      exact mem_deleteVerts_vertices.mpr ⟨hXmem a haX, haD⟩
    have hB : ∀ b ∈ B, b ∈ G'.vertices := fun b hb => (mem_commonNeighbors_iff.mp hb).1
    have hadj : ∀ a ∈ A, ∀ b ∈ B, G'.adjBool a b = true := fun a ha b hb =>
      (mem_commonNeighbors_iff.mp hb).2 a ha
    simp only [vcTestMask, Bool.not_eq_false', Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hnot
    rcases hnot with ⟨hAi, hBj⟩ | ⟨hAj, hBi⟩
    · obtain ⟨S, T, hST, _, _⟩ := exists_biclique_of_pair hAnd hBnd hA hB hadj hAi hBj hj
      exact hno ⟨S, T, hST⟩
    · obtain ⟨T, S, hTS, _, _⟩ := exists_biclique_of_pair hAnd hBnd hA hB hadj hAj hBi hi
      exact hno ⟨S, T, hTS.symm⟩

/-- Twin-exchange graph isomorphism: if two deletion sets `D₁, D₂` agree on a vertex cover `X`
and leave the same number of undeleted vertices in every `X`-neighborhood twin class of `V \ X`,
then `(deleteVerts G D₁).induced` and `(deleteVerts G D₂).induced` are isomorphic. -/
theorem twin_iso_of_same_class_counts {G : Graph} {X D₁ D₂ : List ℕ}
    (hXvc : G.induced.IsVertexCover { v : { u // u ∈ G.vertices } | v.1 ∈ X })
    (hXeq : ∀ v ∈ X, v ∈ D₁ ↔ v ∈ D₂)
    (hcard : ∀ mask < 2 ^ X.length,
      (Finset.univ.filter (fun v : { u // u ∈ (deleteVerts G D₁).vertices } =>
        v.1 ∉ X ∧ matchesMask G X mask v.1 = true)).card =
      (Finset.univ.filter (fun v : { u // u ∈ (deleteVerts G D₂).vertices } =>
        v.1 ∉ X ∧ matchesMask G X mask v.1 = true)).card) :
    Nonempty ((deleteVerts G D₁).induced ≃g (deleteVerts G D₂).induced) := by
  classical
  let V₁ := { u // u ∈ (deleteVerts G D₁).vertices }
  let V₂ := { u // u ∈ (deleteVerts G D₂).vertices }
  have hex_mask : ∀ v : ℕ, ∃ mask < 2 ^ X.length, matchesMask G X mask v = true := by
    intro v
    let S : Finset ℕ := (Finset.range X.length).filter (fun idx => G.adjBool v (X.getD idx 0))
    have hex : ∀ (T : Finset ℕ), (∀ k ∈ T, k < X.length) →
        ∃ mask < 2 ^ X.length, ∀ k, mask.testBit k = decide (k ∈ T) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; exact ⟨0, Nat.two_pow_pos X.length, fun k => by simp⟩
      | insert a s ha ih =>
        intro hlt
        obtain ⟨m, hm, hbit⟩ := ih (fun k hk => hlt k (Finset.mem_insert_of_mem hk))
        have ha_lt : a < X.length := hlt a (Finset.mem_insert_self a s)
        refine ⟨2 ^ a ||| m, Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by omega) ha_lt) hm,
          fun k => ?_⟩
        rw [Nat.testBit_or, Nat.testBit_two_pow, hbit k]
        by_cases hka : k = a
        · subst hka; simp
        · simp [hka, Ne.symm hka]
    obtain ⟨mask, hmask_lt, hbit⟩ :=
      hex S (fun k hk => Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    refine ⟨mask, hmask_lt, ?_⟩
    simp only [matchesMask, List.all_eq_true, beq_iff_eq]
    intro p hp
    have hp' := List.mem_zipIdx_iff_getElem?.mp hp
    have hp_get : X[p.2]? = some p.1 := by simpa using hp'
    have hlt : p.2 < X.length := (List.getElem?_eq_some_iff.mp hp_get).1
    have hp1 : X[p.2] = p.1 := (List.getElem?_eq_some_iff.mp hp_get).2
    rw [hbit p.2]
    cases h : G.adjBool v p.1 <;> simp [S, hlt, hp1, -Graph.adjBool_eq_true_iff, h]
  let maskOf (v : ℕ) : Fin (2 ^ X.length) :=
    ⟨Classical.choose (hex_mask v), (Classical.choose_spec (hex_mask v)).1⟩
  have hmaskOf_spec : ∀ v, matchesMask G X (maskOf v).1 v = true := fun v =>
    (Classical.choose_spec (hex_mask v)).2
  have hmask_uniq : ∀ {v m₁ m₂}, m₁ < 2 ^ X.length → m₂ < 2 ^ X.length →
      matchesMask G X m₁ v = true → matchesMask G X m₂ v = true → m₁ = m₂ := by
    intro v m₁ m₂ hm₁ hm₂ h1 h2
    apply Nat.eq_of_testBit_eq
    intro idx
    by_cases hlt : idx < X.length
    · have hmem : (X[idx], idx) ∈ X.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]; simp [List.getElem?_eq_getElem hlt]
      have e1 := List.all_eq_true.mp h1 (X[idx], idx) hmem
      have e2 := List.all_eq_true.mp h2 (X[idx], idx) hmem
      simp only [beq_iff_eq] at e1 e2
      rw [← e1, ← e2]
    · rw [Nat.testBit_eq_false_of_lt (hm₁.trans_le (Nat.pow_le_pow_right (by omega)
        (Nat.le_of_not_lt hlt))),
        Nat.testBit_eq_false_of_lt (hm₂.trans_le (Nat.pow_le_pow_right (by omega)
        (Nat.le_of_not_lt hlt)))]
  let cls₁ (m : Fin (2 ^ X.length)) : Finset V₁ :=
    Finset.univ.filter (fun v : V₁ => v.1 ∉ X ∧ matchesMask G X m.1 v.1 = true)
  let cls₂ (m : Fin (2 ^ X.length)) : Finset V₂ :=
    Finset.univ.filter (fun v : V₂ => v.1 ∉ X ∧ matchesMask G X m.1 v.1 = true)
  have hcls_eq : ∀ m, (cls₁ m).card = (cls₂ m).card := fun m => hcard m.1 m.2
  let fibEquiv (m : Fin (2 ^ X.length)) : (cls₁ m : Type) ≃ (cls₂ m : Type) :=
    Fintype.equivOfCardEq (by simp [hcls_eq m])
  let toFun : V₁ → V₂ := fun v =>
    if hvX : v.1 ∈ X then
      ⟨v.1, mem_deleteVerts_vertices.mpr
        ⟨(mem_deleteVerts_vertices.mp v.2).1,
          (hXeq v.1 hvX).not.mp (mem_deleteVerts_vertices.mp v.2).2⟩⟩
    else
      (fibEquiv (maskOf v.1) ⟨v, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hvX, hmaskOf_spec v.1⟩⟩).1
  let invFun : V₂ → V₁ := fun v =>
    if hvX : v.1 ∈ X then
      ⟨v.1, mem_deleteVerts_vertices.mpr
        ⟨(mem_deleteVerts_vertices.mp v.2).1,
          (hXeq v.1 hvX).not.mpr (mem_deleteVerts_vertices.mp v.2).2⟩⟩
    else
      ((fibEquiv (maskOf v.1)).symm ⟨v, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hvX, hmaskOf_spec v.1⟩⟩).1
  have hto_notX : ∀ (v : V₁) (hvX : v.1 ∉ X),
      (toFun v).1 ∉ X ∧ matchesMask G X (maskOf v.1).1 (toFun v).1 = true := by
    intro v hvX
    have hmem := (fibEquiv (maskOf v.1) ⟨v, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hvX, hmaskOf_spec v.1⟩⟩).2
    simpa [toFun, hvX, cls₂] using (Finset.mem_filter.mp hmem).2
  have hinv_notX : ∀ (v : V₂) (hvX : v.1 ∉ X),
      (invFun v).1 ∉ X ∧ matchesMask G X (maskOf v.1).1 (invFun v).1 = true := by
    intro v hvX
    have hmem := ((fibEquiv (maskOf v.1)).symm ⟨v, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hvX, hmaskOf_spec v.1⟩⟩).2
    simpa [invFun, hvX, cls₁] using (Finset.mem_filter.mp hmem).2
  have hcast_symm : ∀ {m₁ m₂ : Fin (2 ^ X.length)} (hm : m₁ = m₂) (x : cls₁ m₁) (y : cls₂ m₂),
      y.1 = (fibEquiv m₁ x).1 → ((fibEquiv m₂).symm y).1 = x.1 := by
    rintro m₁ _ rfl x y hy
    have : y = fibEquiv m₁ x := Subtype.ext hy
    rw [this, Equiv.symm_apply_apply]
  have hcast_fwd : ∀ {m₁ m₂ : Fin (2 ^ X.length)} (hm : m₁ = m₂) (y : cls₂ m₁) (x : cls₁ m₂),
      x.1 = ((fibEquiv m₁).symm y).1 → (fibEquiv m₂ x).1 = y.1 := by
    rintro m₁ _ rfl y x hx
    have : x = (fibEquiv m₁).symm y := Subtype.ext hx
    rw [this, Equiv.apply_symm_apply]
  have hleft' : Function.LeftInverse invFun toFun := by
    intro v
    by_cases hvX : v.1 ∈ X
    · simp [toFun, invFun, hvX]
    · obtain ⟨hnotX, hmatch⟩ := hto_notX v hvX
      have hm_eq : maskOf v.1 = maskOf (toFun v).1 :=
        Fin.ext (hmask_uniq (maskOf _).2 (maskOf _).2 hmatch (hmaskOf_spec _))
      dsimp only [invFun]
      simp only [hnotX, ↓reduceDIte]
      exact hcast_symm hm_eq ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvX, hmaskOf_spec v.1⟩⟩
        ⟨toFun v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotX, hmaskOf_spec (toFun v).1⟩⟩
        (by simp [toFun, hvX])
  have hright' : Function.RightInverse invFun toFun := by
    intro v
    by_cases hvX : v.1 ∈ X
    · simp [toFun, invFun, hvX]
    · obtain ⟨hnotX, hmatch⟩ := hinv_notX v hvX
      have hm_eq : maskOf v.1 = maskOf (invFun v).1 :=
        Fin.ext (hmask_uniq (maskOf _).2 (maskOf _).2 hmatch (hmaskOf_spec _))
      dsimp only [toFun]
      simp only [hnotX, ↓reduceDIte]
      exact hcast_fwd hm_eq ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvX, hmaskOf_spec v.1⟩⟩
        ⟨invFun v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotX, hmaskOf_spec (invFun v).1⟩⟩
        (by simp [invFun, hvX])
  have hadj_iff : ∀ u v : V₁,
      (deleteVerts G D₂).induced.Adj (toFun u) (toFun v) ↔
      (deleteVerts G D₁).induced.Adj u v := by
    have hmatch_adj : ∀ {a b x : ℕ}, x ∈ X →
        matchesMask G X (maskOf a).1 b = true →
        (G.adjBool b x = G.adjBool a x) := by
      intro a b x hx hmb
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
      have hmem : (X[idx], idx) ∈ X.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]; simp [List.getElem?_eq_getElem hidx]
      have eb := List.all_eq_true.mp hmb (X[idx], idx) hmem
      have ea := List.all_eq_true.mp (hmaskOf_spec a) (X[idx], idx) hmem
      simp only [beq_iff_eq] at eb ea
      rw [eb, ea]
    intro u v
    by_cases huX : u.1 ∈ X <;> by_cases hvX : v.1 ∈ X
    · rw [deleteVerts_induced_adj_iff, deleteVerts_induced_adj_iff]
      simp [toFun, huX, hvX]
    · obtain ⟨_, hv_match⟩ := hto_notX v hvX
      have hu_eq : (toFun u).1 = u.1 := by simp [toFun, huX]
      have hsame := hmatch_adj huX hv_match
      rw [deleteVerts_induced_adj_iff, deleteVerts_induced_adj_iff,
        Graph.induced_adj, Graph.induced_adj, hu_eq,
        SimpleGraph.adj_comm (G := G.toSimpleGraph) u.1,
        SimpleGraph.adj_comm (G := G.toSimpleGraph) u.1,
        ← Graph.adjBool_eq_true_iff, ← Graph.adjBool_eq_true_iff, hsame]
    · obtain ⟨_, hu_match⟩ := hto_notX u huX
      have hv_eq : (toFun v).1 = v.1 := by simp [toFun, hvX]
      have hsame := hmatch_adj hvX hu_match
      rw [deleteVerts_induced_adj_iff, deleteVerts_induced_adj_iff,
        Graph.induced_adj, Graph.induced_adj, hv_eq,
        ← Graph.adjBool_eq_true_iff, ← Graph.adjBool_eq_true_iff, hsame]
    · obtain ⟨hu_notX, _⟩ := hto_notX u huX
      obtain ⟨hv_notX, _⟩ := hto_notX v hvX
      constructor
      · intro hadj
        have hG := (deleteVerts_induced_adj_iff G D₂ (toFun u) (toFun v)).mp hadj
        rcases hXvc hG with h | h
        · exact (hu_notX h).elim
        · exact (hv_notX h).elim
      · intro hadj
        have hG := (deleteVerts_induced_adj_iff G D₁ u v).mp hadj
        rcases hXvc hG with h | h
        · exact (huX h).elim
        · exact (hvX h).elim
  exact ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := hleft'
    right_inv := hright'
    map_rel_iff' := fun {u} {v} => hadj_iff u v
  }⟩

/-- Exact invariant of `vcStep` across `t = q * lim + mask` iterations. -/
theorem vcStep_spec (G : Graph) (X : List ℕ) (i j base lim k : ℕ) (hlim : 0 < lim) (t : ℕ) :
    let st := (vcStep G X i j base lim)^[t] (List.replicate k 0, 0, true, false)
    st.1 = (nextOdometer base)^[t / lim] (List.replicate k 0) ∧
    st.2.1 = t % lim ∧
    (st.2.2.1 = true ↔ ∀ m < t % lim,
      vcTestMask G X (st.1.foldl (vcDeleteOne G X) []) i j m = true) ∧
    (st.2.2.2 = true ↔ ∃ q < t / lim, ∀ m < lim,
      vcTestMask G X (((nextOdometer base)^[q] (List.replicate k 0)).foldl (vcDeleteOne G X) [])
        i j m = true) := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hd, hm, hok, hfound⟩ := ih
    set st := (vcStep G X i j base lim)^[t] (List.replicate k 0, 0, true, false)
    have hlt : t % lim < lim := Nat.mod_lt t hlim
    dsimp only [vcStep]
    rw [hd, hm]
    split_ifs with hnext
    · have hdiv := Nat.div_add_mod t lim
      have hdecomp : t + 1 = (t % lim + 1) + lim * (t / lim) := by omega
      have hq : (t + 1) / lim = t / lim := by
        rw [hdecomp, Nat.add_mul_div_left _ _ hlim, Nat.div_eq_of_lt hnext, Nat.zero_add]
      have hr : (t + 1) % lim = t % lim + 1 := by
        rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hnext]
      refine ⟨by rw [hq], by rw [hr], ?_, ?_⟩
      · rw [hr, Bool.and_eq_true, hok, hd]
        constructor
        · rintro ⟨hprev, hcur⟩ m hm_lt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm_lt with h1 | rfl
          · exact hprev m h1
          · exact hcur
        · intro hall
          exact ⟨fun m hm1 => hall m (Nat.lt_succ_of_lt hm1), hall (t % lim) (Nat.lt_succ_self _)⟩
      · rw [hq]; exact hfound
    · have heq : t % lim + 1 = lim := by omega
      have hdiv := Nat.div_add_mod t lim
      have ht1 : t + 1 = (t / lim + 1) * lim := by
        calc t + 1 = lim * (t / lim) + (t % lim + 1) := by omega
          _ = lim * (t / lim) + lim := by rw [heq]
          _ = (t / lim + 1) * lim := by ring
      have hq : (t + 1) / lim = t / lim + 1 := by rw [ht1, Nat.mul_div_cancel _ hlim]
      have hr : (t + 1) % lim = 0 := by rw [ht1, Nat.mul_mod_left]
      refine ⟨by rw [hq, Function.iterate_succ_apply'], by rw [hr], by rw [hr]; simp, ?_⟩
      rw [hq, Bool.or_eq_true, Bool.and_eq_true, hfound, hok, hd]
      constructor
      · rintro (⟨q, hq_lt, hq_ok⟩ | ⟨hprev, hcur⟩)
        · exact ⟨q, Nat.lt_succ_of_lt hq_lt, hq_ok⟩
        · refine ⟨t / lim, Nat.lt_succ_self _, fun m hm_lt => ?_⟩
          have hm' : m < t % lim + 1 := by omega
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with h1 | rfl
          · exact hprev m h1
          · exact hcur
      · rintro ⟨q, hq_lt, hq_ok⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq_lt with h1 | rfl
        · exact Or.inl ⟨q, h1, hq_ok⟩
        · exact Or.inr ⟨fun m hm1 => hq_ok m (hm1.trans hlt), hq_ok (t % lim) hlt⟩

/-- Exact soundness and completeness of `vcSolve`: for any duplicate-free vertex cover `X` of
`G.induced` and `1 ≤ i ≤ j`, `vcSolve G X i j k = true ↔ HasBFVDSolution G.induced i j k`. -/
theorem vcSolve_eq_true_iff {G : Graph} {X : List ℕ} {i j k : ℕ}
    (hXnd : X.Nodup) (hXmem : ∀ v ∈ X, v ∈ G.vertices)
    (hXvc : G.induced.IsVertexCover { v : { u // u ∈ G.vertices } | v.1 ∈ X })
    (hi : 1 ≤ i) (hij : i ≤ j) :
    vcSolve G X i j k = true ↔ HasBFVDSolution G.induced i j k := by
  classical
  have hj : 1 ≤ j := hi.trans hij
  unfold vcSolve
  by_cases hXk : X.length ≤ k
  · simp only [hXk, ↓reduceIte, true_iff]
    rw [hasBFVDSolution_induced_iff_exists_list]
    refine ⟨X, hXnd, hXmem, hXk, isBicliqueFree_of_edgeless hi hj ?_⟩
    ext u v
    simp only [bot_adj, iff_false]
    intro hadj
    have hG := (deleteVerts_induced_adj_iff G X u v).mp hadj
    rcases hXvc hG with h | h
    · exact (mem_deleteVerts_vertices.mp u.2).2 h
    · exact (mem_deleteVerts_vertices.mp v.2).2 h
  · simp only [hXk, ↓reduceIte]
    set lim := 2 ^ X.length
    set base := 1 + X.length + lim
    have hlim : 0 < lim := Nat.two_pow_pos X.length
    have hbase : 1 ≤ base := by omega
    have hspec := vcStep_spec G X i j base lim k hlim (base ^ k * lim)
    have hdiv : base ^ k * lim / lim = base ^ k := Nat.mul_div_cancel _ hlim
    rw [hspec.2.2.2, hdiv]
    constructor
    · rintro ⟨q, _, hq_ok⟩
      set digits := (nextOdometer base)^[q] (List.replicate k 0)
      set D := digits.foldl (vcDeleteOne G X) []
      have hD_inv : ∀ (cs : List ℕ) (acc : List ℕ),
          acc.Nodup → (∀ v ∈ acc, v ∈ G.vertices) →
          let res := cs.foldl (vcDeleteOne G X) acc
          res.Nodup ∧ (∀ v ∈ res, v ∈ G.vertices) ∧ res.length ≤ acc.length + cs.length := by
        intro cs
        induction cs with
        | nil => intro acc h1 h2; exact ⟨h1, h2, by simp⟩
        | cons c cs ih =>
          intro acc h1 h2
          dsimp only [List.foldl_cons]
          have hstep_ok : (vcDeleteOne G X acc c).Nodup ∧
              (∀ v ∈ vcDeleteOne G X acc c, v ∈ G.vertices) ∧
              (vcDeleteOne G X acc c).length ≤ acc.length + 1 := by
            unfold vcDeleteOne
            dsimp only
            split_ifs with h0 hle hmem_acc
            · exact ⟨h1, h2, Nat.le_succ _⟩
            · exact ⟨h1, h2, Nat.le_succ _⟩
            · have hv_mem : X.getD (c - 1) 0 ∈ X := by
                have hc_pos : c ≠ 0 := by simpa using h0
                have hlt : c - 1 < X.length := by omega
                rw [List.getD_eq_getElem _ _ hlt]
                exact List.getElem_mem hlt
              have hv_not : X.getD (c - 1) 0 ∉ acc :=
                fun h => hmem_acc (List.any_eq_true.mpr ⟨_, h, by simp⟩)
              refine ⟨List.nodup_cons.mpr ⟨hv_not, h1⟩, fun v hv => ?_, by simp⟩
              rcases List.mem_cons.mp hv with rfl | hv'
              · exact hXmem _ hv_mem
              · exact h2 v hv'
            · cases hhead : (G.distinctVertices.filter (fun v =>
                !X.any (· == v) && !acc.any (· == v) &&
                  matchesMask G X (c - (X.length + 1)) v)).head? with
              | none => exact ⟨h1, h2, Nat.le_succ _⟩
              | some v =>
                obtain ⟨_, hfilt_eq⟩ := List.head?_eq_some_iff.mp hhead
                have hv_filt : v ∈ G.distinctVertices.filter (fun v =>
                    !X.any (· == v) && !acc.any (· == v) &&
                      matchesMask G X (c - (X.length + 1)) v) := by
                  rw [hfilt_eq]; exact List.mem_cons_self ..
                have hv' := List.mem_filter.mp hv_filt
                have hvG : v ∈ G.vertices := Graph.mem_distinctVertices.mp hv'.1
                have hv_not : v ∉ acc := by
                  have h := hv'.2
                  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
                    beq_iff_eq] at h
                  intro hmem; exact h.1.2 v hmem rfl
                refine ⟨List.nodup_cons.mpr ⟨hv_not, h1⟩, fun u hu => ?_, by simp⟩
                rcases List.mem_cons.mp hu with rfl | hu'
                · exact hvG
                · exact h2 u hu'
          obtain ⟨h1', h2', h3'⟩ := ih _ hstep_ok.1 hstep_ok.2.1
          refine ⟨h1', h2', ?_⟩
          simp only [List.length_cons]; omega
      obtain ⟨hDnd, hDmem, hDlen⟩ := hD_inv digits [] List.nodup_nil (fun _ h => by cases h)
      have hdig_len : digits.length = k := by
        simpa [digits] using length_iterate_nextOdometer base q (List.replicate k 0)
      rw [hasBFVDSolution_induced_iff_exists_list]
      exact ⟨D, hDnd, hDmem, by simpa [hdig_len] using hDlen,
        (vcTestMask_all_iff_isBicliqueFree hXnd hXmem hXvc hi hj).mp hq_ok⟩
    · intro hsol
      rw [hasBFVDSolution_induced_iff_exists_list] at hsol
      obtain ⟨Dstar, hDstar_nd, hDstar_mem, hDstar_len, hDstar_free⟩ := hsol
      have hex_mask : ∀ v : ℕ, ∃ mask < lim, matchesMask G X mask v = true := by
        intro v
        let S : Finset ℕ := (Finset.range X.length).filter (fun idx => G.adjBool v (X.getD idx 0))
        have hex : ∀ (T : Finset ℕ), (∀ idx ∈ T, idx < X.length) →
            ∃ mask < lim, ∀ idx, mask.testBit idx = decide (idx ∈ T) := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; exact ⟨0, hlim, fun _ => by simp⟩
          | insert a s ha ih =>
            intro hlt
            obtain ⟨m, hm, hbit⟩ := ih (fun idx hidx => hlt idx (Finset.mem_insert_of_mem hidx))
            have ha_lt : a < X.length := hlt a (Finset.mem_insert_self a s)
            refine ⟨2 ^ a ||| m, Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by omega) ha_lt) hm,
              fun idx => ?_⟩
            rw [Nat.testBit_or, Nat.testBit_two_pow, hbit idx]
            by_cases hka : idx = a
            · subst hka; simp
            · simp [hka, Ne.symm hka]
        obtain ⟨mask, hmask_lt, hbit⟩ :=
          hex S (fun idx hidx => Finset.mem_range.mp (Finset.mem_filter.mp hidx).1)
        refine ⟨mask, hmask_lt, ?_⟩
        simp only [matchesMask, List.all_eq_true, beq_iff_eq]
        intro p hp
        have hp_get : X[p.2]? = some p.1 := by simpa using List.mem_zipIdx_iff_getElem?.mp hp
        have hlt : p.2 < X.length := (List.getElem?_eq_some_iff.mp hp_get).1
        have hp1 : X[p.2] = p.1 := (List.getElem?_eq_some_iff.mp hp_get).2
        rw [hbit p.2]
        cases h : G.adjBool v p.1 <;> simp [S, hlt, hp1, -Graph.adjBool_eq_true_iff, h]
      let maskOf (v : ℕ) : ℕ := Classical.choose (hex_mask v)
      have hmaskOf_lt : ∀ v, maskOf v < lim := fun v => (Classical.choose_spec (hex_mask v)).1
      have hmaskOf_spec : ∀ v, matchesMask G X (maskOf v) v = true := fun v =>
        (Classical.choose_spec (hex_mask v)).2
      have hmask_uniq : ∀ {v m₁ m₂}, m₁ < lim → m₂ < lim →
          matchesMask G X m₁ v = true → matchesMask G X m₂ v = true → m₁ = m₂ := by
        intro v m₁ m₂ hm₁ hm₂ h1 h2
        apply Nat.eq_of_testBit_eq
        intro idx
        by_cases hlt : idx < X.length
        · have hmem : (X[idx], idx) ∈ X.zipIdx := by
            rw [List.mem_zipIdx_iff_getElem?]; simp [List.getElem?_eq_getElem hlt]
          have e1 := List.all_eq_true.mp h1 (X[idx], idx) hmem
          have e2 := List.all_eq_true.mp h2 (X[idx], idx) hmem
          simp only [beq_iff_eq] at e1 e2
          rw [← e1, ← e2]
        · rw [Nat.testBit_eq_false_of_lt (hm₁.trans_le (Nat.pow_le_pow_right (by omega)
            (Nat.le_of_not_lt hlt))),
            Nat.testBit_eq_false_of_lt (hm₂.trans_le (Nat.pow_le_pow_right (by omega)
            (Nat.le_of_not_lt hlt)))]
      let dxList : List ℕ := Dstar.filter (fun v => X.any (· == v))
      let diList : List ℕ := Dstar.filter (fun v => !X.any (· == v))
      let choicesX : List ℕ := dxList.map (fun v => X.idxOf v + 1)
      let choicesI : List ℕ := diList.map (fun v => X.length + 1 + maskOf v)
      have hsum_len : choicesX.length + choicesI.length = Dstar.length := by
        simp only [choicesX, choicesI, List.length_map, dxList, diList]
        exact (List.length_eq_length_filter_add (fun v => X.any (· == v)) (l := Dstar)).symm
      let target : List ℕ := choicesX ++ choicesI ++ List.replicate (k - Dstar.length) 0
      have htarget_len : target.length = k := by
        simp only [target, List.length_append, List.length_replicate, hsum_len]
        omega
      have htarget_lt : ∀ c ∈ target, c < base := by
        intro c hc
        rcases List.mem_append.mp hc with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h1
            have hvX : v ∈ X := by
              have := (List.mem_filter.mp hv).2
              obtain ⟨w, hw, hweq⟩ := List.any_eq_true.mp this
              exact (beq_iff_eq.mp hweq) ▸ hw
            have := List.idxOf_lt_length_of_mem hvX
            omega
          · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h2
            have := hmaskOf_lt v
            omega
        · rw [(List.mem_replicate.mp h3).2]; omega
      obtain ⟨hq_lt, hq_eq⟩ := exists_iter_nextOdometer hbase htarget_len htarget_lt
      refine ⟨odomVal base target, hq_lt, ?_⟩
      rw [hq_eq]
      set D := target.foldl (vcDeleteOne G X) []
      have hfold_X : ∀ (xs acc : List ℕ),
          acc.Nodup → (∀ v ∈ acc, v ∈ X) → (∀ v ∈ xs, v ∈ X) →
          let res := (xs.map (fun v => X.idxOf v + 1)).foldl (vcDeleteOne G X) acc
          res.Nodup ∧ (∀ v, v ∈ res ↔ v ∈ acc ∨ v ∈ xs) := by
        intro xs
        induction xs with
        | nil => intro acc hnd _ _; exact ⟨hnd, fun v => by simp⟩
        | cons u xs ih =>
          intro acc hnd hacc hxs
          simp only [List.map_cons, List.foldl_cons]
          have huX : u ∈ X := hxs u (List.mem_cons_self ..)
          have hidx_lt : X.idxOf u < X.length := List.idxOf_lt_length_of_mem huX
          have hget : X.getD (X.idxOf u) 0 = u := by
            rw [List.getD_eq_getElem _ _ hidx_lt]; exact List.getElem_idxOf hidx_lt
          have hstep_eq : vcDeleteOne G X acc (X.idxOf u + 1) =
              if acc.any (· == u) then acc else u :: acc := by
            unfold vcDeleteOne
            have h0 : (X.idxOf u + 1 == 0) = false := by simp
            have hle : X.idxOf u + 1 ≤ X.length := by omega
            simp only [h0, Bool.false_eq_true, ↓reduceIte, hle, Nat.add_sub_cancel, hget]
          rw [hstep_eq]
          by_cases hu : acc.any (· == u) = true
          · simp only [hu, ↓reduceIte]
            have hu_mem : u ∈ acc := by
              obtain ⟨w, hw, hweq⟩ := List.any_eq_true.mp hu
              exact (beq_iff_eq.mp hweq) ▸ hw
            obtain ⟨h1, h2⟩ := ih acc hnd hacc (fun v hv => hxs v (List.mem_cons_of_mem _ hv))
            refine ⟨h1, fun v => ?_⟩
            rw [h2 v, List.mem_cons]
            constructor
            · rintro (h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
            · rintro (h | rfl | h)
              · exact Or.inl h
              · exact Or.inl hu_mem
              · exact Or.inr h
          · have huf := Bool.eq_false_iff.mpr hu
            simp only [huf, Bool.false_eq_true, ↓reduceIte]
            have hu_not : u ∉ acc := fun h => hu (List.any_eq_true.mpr ⟨u, h, by simp⟩)
            obtain ⟨h1, h2⟩ := ih (u :: acc) (List.nodup_cons.mpr ⟨hu_not, hnd⟩)
              (fun v hv => by
                rcases List.mem_cons.mp hv with rfl | hv'
                · exact huX
                · exact hacc v hv')
              (fun v hv => hxs v (List.mem_cons_of_mem _ hv))
            refine ⟨h1, fun v => ?_⟩
            rw [h2 v, List.mem_cons, List.mem_cons]
            tauto
      have hdx_subX : ∀ v ∈ dxList, v ∈ X := fun v hv => by
        obtain ⟨w, hw, hweq⟩ := List.any_eq_true.mp (List.mem_filter.mp hv).2
        exact (beq_iff_eq.mp hweq) ▸ hw
      obtain ⟨hDX_nd, hDX_mem⟩ :=
        hfold_X dxList [] List.nodup_nil (fun _ h => by cases h) hdx_subX
      set DX := choicesX.foldl (vcDeleteOne G X) []
      have hfold_I : ∀ (us acc : List ℕ),
          acc.Nodup → (∀ v ∈ acc, v ∈ G.vertices) →
          us.Nodup → (∀ u ∈ us, u ∈ G.vertices ∧ u ∉ X) →
          (∀ m < lim,
            (acc.filter (fun v => !X.any (· == v) && matchesMask G X m v)).length +
            (us.filter (fun u => maskOf u == m)).length ≤
            (G.distinctVertices.filter
              (fun v => !X.any (· == v) && matchesMask G X m v)).length) →
          let res := (us.map (fun u => X.length + 1 + maskOf u)).foldl (vcDeleteOne G X) acc
          res.Nodup ∧ (∀ v ∈ res, v ∈ G.vertices) ∧
          (∀ v ∈ X, v ∈ res ↔ v ∈ acc) ∧
          ∀ m < lim,
            (res.filter (fun v => !X.any (· == v) && matchesMask G X m v)).length =
            (acc.filter (fun v => !X.any (· == v) && matchesMask G X m v)).length +
            (us.filter (fun u => maskOf u == m)).length := by
        intro us
        induction us with
        | nil =>
          intro acc hnd hmem _ _ _
          exact ⟨hnd, hmem, fun _ _ => Iff.rfl, fun _ _ => by simp⟩
        | cons u us ih =>
          intro acc hnd hmem hus_nd hus_mem hcap
          simp only [List.map_cons, List.foldl_cons]
          have hstep_eq : vcDeleteOne G X acc (X.length + 1 + maskOf u) =
              match (G.distinctVertices.filter (fun v =>
                !X.any (· == v) && !acc.any (· == v) && matchesMask G X (maskOf u) v)).head? with
              | some v => v :: acc
              | none => acc := by
            unfold vcDeleteOne
            have h0 : (X.length + 1 + maskOf u == 0) = false := by simp
            have hle : ¬ (X.length + 1 + maskOf u ≤ X.length) := by omega
            have hsub : X.length + 1 + maskOf u - (X.length + 1) = maskOf u := by omega
            simp only [h0, Bool.false_eq_true, ↓reduceIte, hle, hsub]
          rw [hstep_eq]
          set cand := G.distinctVertices.filter (fun v =>
            !X.any (· == v) && !acc.any (· == v) && matchesMask G X (maskOf u) v)
          have hcand_ne : cand ≠ [] := by
            intro hnil
            have hsub_acc : (G.distinctVertices.filter (fun v =>
                !X.any (· == v) && matchesMask G X (maskOf u) v)).length ≤
                (acc.filter (fun v => !X.any (· == v) && matchesMask G X (maskOf u) v)).length := by
              have hinj : (G.distinctVertices.filter (fun v =>
                  !X.any (· == v) && matchesMask G X (maskOf u) v)).toFinset ⊆
                  (acc.filter
                    (fun v => !X.any (· == v) && matchesMask G X (maskOf u) v)).toFinset := by
                intro v hv
                rw [List.mem_toFinset, List.mem_filter] at hv ⊢
                refine ⟨?_, hv.2⟩
                by_contra hv_not
                have hmem_cand : v ∈ cand := by
                  simp only [cand, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
                    List.any_eq_false, beq_iff_eq]
                  have hv2 := (Bool.and_eq_true _ _).mp hv.2
                  refine ⟨hv.1, ⟨?_, fun x hx hxv => hv_not (hxv ▸ hx)⟩, hv2.2⟩
                  simpa [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] using hv2.1
                rw [hnil] at hmem_cand
                cases hmem_cand
              rw [← List.toFinset_card_of_nodup ((Graph.nodup_distinctVertices G).filter _),
                ← List.toFinset_card_of_nodup (hnd.filter _)]
              exact Finset.card_le_card hinj
            have hcap_u := hcap (maskOf u) (hmaskOf_lt u)
            simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons] at hcap_u
            omega
          obtain ⟨v₀, rest, hcand_eq⟩ := List.exists_cons_of_ne_nil hcand_ne
          rw [hcand_eq, List.head?_cons]
          have hv₀_mem : v₀ ∈ cand := by rw [hcand_eq]; exact List.mem_cons_self ..
          have hv₀_f := List.mem_filter.mp hv₀_mem
          have hv₀_G : v₀ ∈ G.vertices := Graph.mem_distinctVertices.mp hv₀_f.1
          have hv₀_p := hv₀_f.2
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hv₀_p
          have hv₀_notX : v₀ ∉ X := fun h => hv₀_p.1.1 v₀ h rfl
          have hv₀_notAcc : v₀ ∉ acc := fun h => hv₀_p.1.2 v₀ h rfl
          have hv₀_match : matchesMask G X (maskOf u) v₀ = true := hv₀_p.2
          have hacc'_filter : ∀ m < lim,
              ((v₀ :: acc).filter (fun v => !X.any (· == v) && matchesMask G X m v)).length =
              (acc.filter (fun v => !X.any (· == v) && matchesMask G X m v)).length +
              (if maskOf u == m then 1 else 0) := by
            intro m hm
            rw [List.filter_cons]
            have hnotX_b : (!X.any (· == v₀)) = true := by
              simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
              intro w hw hwv; exact hv₀_notX (hwv ▸ hw)
            by_cases hmu : maskOf u = m
            · subst hmu
              simp [hnotX_b, hv₀_match]
            · have hm_false : matchesMask G X m v₀ = false := by
                by_contra htr
                have htr' := Bool.eq_true_of_not_eq_false htr
                exact hmu (hmask_uniq (hmaskOf_lt u) hm hv₀_match htr')
              simp [hnotX_b, hm_false, hmu]
          have hcap' : ∀ m < lim,
              ((v₀ :: acc).filter (fun v => !X.any (· == v) && matchesMask G X m v)).length +
              (us.filter (fun u' => maskOf u' == m)).length ≤
              (G.distinctVertices.filter
                (fun v => !X.any (· == v) && matchesMask G X m v)).length := by
            intro m hm
            rw [hacc'_filter m hm]
            have hcm := hcap m hm
            rw [List.filter_cons] at hcm
            split_ifs at hcm ⊢
            · simp only [List.length_cons] at hcm; omega
            · omega
          obtain ⟨h1, h2, h3, h4⟩ := ih (v₀ :: acc) (List.nodup_cons.mpr ⟨hv₀_notAcc, hnd⟩)
            (fun w hw => by
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact hv₀_G
              · exact hmem w hw')
            (List.nodup_cons.mp hus_nd).2
            (fun w hw => hus_mem w (List.mem_cons_of_mem _ hw)) hcap'
          refine ⟨h1, h2, fun v hvX => ?_, fun m hm => ?_⟩
          · rw [h3 v hvX, List.mem_cons]
            exact ⟨fun h => h.resolve_left (fun heq => hv₀_notX (heq ▸ hvX)), Or.inr⟩
          · rw [h4 m hm, hacc'_filter m hm, List.filter_cons]
            split_ifs <;> simp ; omega
      have hdi_nd : diList.Nodup := hDstar_nd.filter _
      have hdi_mem : ∀ u ∈ diList, u ∈ G.vertices ∧ u ∉ X := fun u hu => by
        have hu' := List.mem_filter.mp hu
        refine ⟨hDstar_mem u hu'.1, fun h => ?_⟩
        have h2 := hu'.2
        simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h2
        exact h2 u h rfl
      have hDX_G : ∀ v ∈ DX, v ∈ G.vertices := fun v hv =>
        hXmem v (hdx_subX v (((hDX_mem v).mp hv).resolve_left (by simp)))
      have hDX_noI : ∀ m,
          (DX.filter (fun v => !X.any (· == v) && matchesMask G X m v)).length = 0 := by
        intro m
        apply List.length_eq_zero_iff.mpr
        rw [List.filter_eq_nil_iff]
        intro v hv
        have hvX : v ∈ X := hdx_subX v (((hDX_mem v).mp hv).resolve_left (by simp))
        simp [hvX]
      have hcap0 : ∀ m < lim,
          (DX.filter (fun v => !X.any (· == v) && matchesMask G X m v)).length +
          (diList.filter (fun u => maskOf u == m)).length ≤
          (G.distinctVertices.filter
            (fun v => !X.any (· == v) && matchesMask G X m v)).length := by
        intro m _
        rw [hDX_noI m, Nat.zero_add]
        rw [← List.toFinset_card_of_nodup (hdi_nd.filter _),
          ← List.toFinset_card_of_nodup ((Graph.nodup_distinctVertices G).filter _)]
        refine Finset.card_le_card fun v hv => ?_
        rw [List.mem_toFinset, List.mem_filter] at hv ⊢
        have hdi_v := hdi_mem v hv.1
        have hvm : maskOf v = m := beq_iff_eq.mp hv.2
        refine ⟨Graph.mem_distinctVertices.mpr hdi_v.1, ?_⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
        exact ⟨fun w hw hwv => hdi_v.2 (hwv ▸ hw), hvm ▸ hmaskOf_spec v⟩
      obtain ⟨hDI_nd, hDI_G, hDI_X, hDI_cnt⟩ :=
        hfold_I diList DX hDX_nd hDX_G hdi_nd hdi_mem hcap0
      have hfold_zeros : ∀ m (acc : List ℕ),
          (List.replicate m 0).foldl (vcDeleteOne G X) acc = acc := by
        intro m; induction m with
        | zero => intro acc; rfl
        | succ m ih => intro acc; simp [List.replicate_succ, vcDeleteOne, ih]
      have hD_eq : D = choicesI.foldl (vcDeleteOne G X) DX := by
        simp only [D, target, List.foldl_append, hfold_zeros, DX]
      have hXeq : ∀ v ∈ X, v ∈ D ↔ v ∈ Dstar := by
        intro v hvX
        rw [hD_eq, hDI_X v hvX, hDX_mem v]
        simp only [List.not_mem_nil, false_or, dxList, List.mem_filter, List.any_eq_true,
          beq_iff_eq]
        exact ⟨fun h => h.1, fun h => ⟨h, v, hvX, rfl⟩⟩
      have hcard_eq : ∀ mask < 2 ^ X.length,
          (Finset.univ.filter (fun v : { u // u ∈ (deleteVerts G D).vertices } =>
            v.1 ∉ X ∧ matchesMask G X mask v.1 = true)).card =
          (Finset.univ.filter (fun v : { u // u ∈ (deleteVerts G Dstar).vertices } =>
            v.1 ∉ X ∧ matchesMask G X mask v.1 = true)).card := by
        intro mask hmask_lt
        have hcount_del : ∀ (L : List ℕ), L.Nodup → (∀ v ∈ L, v ∈ G.vertices) →
            (Finset.univ.filter (fun v : { u // u ∈ (deleteVerts G L).vertices } =>
              v.1 ∉ X ∧ matchesMask G X mask v.1 = true)).card +
            (L.filter (fun v => !X.any (· == v) && matchesMask G X mask v)).length =
            (G.distinctVertices.filter
              (fun v => !X.any (· == v) && matchesMask G X mask v)).length := by
          intro L hLnd hLmem
          let all := (G.distinctVertices.filter
            (fun v => !X.any (· == v) && matchesMask G X mask v)).toFinset
          let del := (L.filter (fun v => !X.any (· == v) && matchesMask G X mask v)).toFinset
          let surv := (Finset.univ.filter (fun v : { u // u ∈ (deleteVerts G L).vertices } =>
            v.1 ∉ X ∧ matchesMask G X mask v.1 = true)).image Subtype.val
          have hsub : del ⊆ all := by
            intro v hv
            rw [List.mem_toFinset, List.mem_filter] at hv ⊢
            exact ⟨Graph.mem_distinctVertices.mpr (hLmem v hv.1), hv.2⟩
          have hsurv_eq : surv = all \ del := by
            ext v
            simp only [surv, all, del, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_sdiff, List.mem_toFinset, List.mem_filter,
              Graph.mem_distinctVertices, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
              beq_iff_eq]
            constructor
            · rintro ⟨⟨w, hw⟩, ⟨hwX, hwm⟩, rfl⟩
              obtain ⟨hwG, hwL⟩ := mem_deleteVerts_vertices.mp hw
              exact ⟨⟨hwG, ⟨fun u hu huw => hwX (huw ▸ hu), hwm⟩⟩, fun h => hwL h.1⟩
            · rintro ⟨⟨hvG, hvX, hvm⟩, hnot⟩
              have hvX' : v ∉ X := fun h => hvX v h rfl
              have hvL : v ∉ L := fun h => hnot ⟨h, hvX, hvm⟩
              exact ⟨⟨v, mem_deleteVerts_vertices.mpr ⟨hvG, hvL⟩⟩, ⟨hvX', hvm⟩, rfl⟩
          have hc1 : surv.card =
              (Finset.univ.filter (fun v : { u // u ∈ (deleteVerts G L).vertices } =>
                v.1 ∉ X ∧ matchesMask G X mask v.1 = true)).card :=
            Finset.card_image_of_injective _ Subtype.val_injective
          have hc2 : del.card =
              (L.filter (fun v => !X.any (· == v) && matchesMask G X mask v)).length :=
            List.toFinset_card_of_nodup (hLnd.filter _)
          have hc3 : all.card = (G.distinctVertices.filter (fun v =>
              !X.any (· == v) && matchesMask G X mask v)).length :=
            List.toFinset_card_of_nodup ((Graph.nodup_distinctVertices G).filter _)
          rw [← hc1, hsurv_eq, Finset.card_sdiff_of_subset hsub, ← hc2, ← hc3]
          have := Finset.card_le_card hsub
          omega
        have hcD := hcount_del D (hD_eq ▸ hDI_nd) (hD_eq ▸ hDI_G)
        have hcS := hcount_del Dstar hDstar_nd hDstar_mem
        have hdel_eq : (D.filter (fun v => !X.any (· == v) && matchesMask G X mask v)).length =
            (Dstar.filter (fun v => !X.any (· == v) && matchesMask G X mask v)).length := by
          rw [hD_eq, hDI_cnt mask hmask_lt, hDX_noI mask, Nat.zero_add]
          have hfilt_eq : diList.filter (fun u => maskOf u == mask) =
              Dstar.filter (fun v => !X.any (· == v) && matchesMask G X mask v) := by
            simp only [diList, List.filter_filter]
            apply List.filter_congr
            intro u _
            by_cases huX : (!X.any (· == u)) = true
            · simp only [huX, Bool.true_and, Bool.and_true]
              by_cases hm : maskOf u = mask
              · subst hm; simp [hmaskOf_spec u]
              · have hfalse : matchesMask G X mask u = false := by
                  by_contra htr
                  exact hm (hmask_uniq (hmaskOf_lt u) hmask_lt (hmaskOf_spec u)
                    (Bool.eq_true_of_not_eq_false htr))
                simp [hm, hfalse]
            · have hf := Bool.eq_false_iff.mpr huX
              simp [hf]
          rw [hfilt_eq]
        omega
      obtain ⟨iso⟩ := twin_iso_of_same_class_counts hXvc hXeq hcard_eq
      have hD_free : IsBicliqueFree (deleteVerts G D).induced i j :=
        (isBicliqueFree_iso_iff iso).mpr hDstar_free
      exact (vcTestMask_all_iff_isBicliqueFree hXnd hXmem hXvc hi hj).mpr hD_free

/-! ### Polynomial-time certificates for `matchesMask`, `vcDeleteOne`, `vcTestMask`, `vcStep` -/

/-- `matchesMask` is computable in polynomial time. -/
theorem computableInPolyTime_matchesMask :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × (ℕ × ℕ) => matchesMask p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)) encBool := by
  let encIn := encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)
  have hG : ComputableInPolyTime (fun p : (Graph × List ℕ) × (ℕ × ℕ) => p.1.1) encIn encGraph :=
    (fst encGraph (encList encNat)).comp (fst _ _)
  have hX : ComputableInPolyTime (fun p : (Graph × List ℕ) × (ℕ × ℕ) => p.1.2)
      encIn (encList encNat) := (snd encGraph (encList encNat)).comp (fst _ _)
  have hmask : ComputableInPolyTime (fun p : (Graph × List ℕ) × (ℕ × ℕ) => p.2.1) encIn encNat :=
    (fst encNat encNat).comp (snd _ _)
  have hv : ComputableInPolyTime (fun p : (Graph × List ℕ) × (ℕ × ℕ) => p.2.2) encIn encNat :=
    (snd encNat encNat).comp (snd _ _)
  have hzip := (zipIdx encNat).comp hX
  unfold matchesMask
  refine allWithInput (test := fun p q => p.1.1.adjBool p.2.2 q.1 == p.2.1.testBit q.2) hzip ?_
  let encQ := encPair encNat encUnary
  have hG' := hG.comp (fst encIn encQ)
  have hv' := hv.comp (fst encIn encQ)
  have hmask' := hmask.comp (fst encIn encQ)
  have hq1 := (fst encNat encUnary).comp (snd encIn encQ)
  have hq2 := (snd encNat encUnary).comp (snd encIn encQ)
  have hadj := Graph.computableInPolyTime_adjBool.comp ((hG'.prod hv').prod hq1)
  have htb := binary_testBit hmask' hq2
  exact ComputableInPolyTime.beq hadj htb

/-- `vcDeleteOne` is computable in polynomial time. -/
theorem computableInPolyTime_vcDeleteOne :
    ComputableInPolyTime
      (fun p : (Graph × List ℕ) × (List ℕ × ℕ) => vcDeleteOne p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encGraph (encList encNat)) (encPair (encList encNat) encNat))
      (encList encNat) := by
  let encIn := encPair (encPair encGraph (encList encNat)) (encPair (encList encNat) encNat)
  have hG : ComputableInPolyTime (fun p : (Graph × List ℕ) × (List ℕ × ℕ) => p.1.1)
      encIn encGraph := (fst encGraph (encList encNat)).comp (fst _ _)
  have hX : ComputableInPolyTime (fun p : (Graph × List ℕ) × (List ℕ × ℕ) => p.1.2)
      encIn (encList encNat) := (snd encGraph (encList encNat)).comp (fst _ _)
  have hD : ComputableInPolyTime (fun p : (Graph × List ℕ) × (List ℕ × ℕ) => p.2.1)
      encIn (encList encNat) := (fst (encList encNat) encNat).comp (snd _ _)
  have hc : ComputableInPolyTime (fun p : (Graph × List ℕ) × (List ℕ × ℕ) => p.2.2)
      encIn encNat := (snd (encList encNat) encNat).comp (snd _ _)
  have hXlen_u : ComputableInPolyTime (fun p : (Graph × List ℕ) × (List ℕ × ℕ) => p.1.2.length)
      encIn encUnary := (length_list encNat).comp hX
  have hXlen_b : ComputableInPolyTime (fun p : (Graph × List ℕ) × (List ℕ × ℕ) => p.1.2.length)
      encIn encNat := unary_to_binary.comp hXlen_u
  have hc0 := ComputableInPolyTime.beq hc (const 0)
  have hcle := binary_le.comp (hc.prod hXlen_b)
  have hvX : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × (List ℕ × ℕ) => p.1.2.getD (p.2.2 - 1) 0) encIn encNat :=
    listGetD_binary (0 : ℕ) hX (binary_sub.comp (hc.prod (const 1)))
  have hv_in_D := anyWithInput (test := fun p x => x == p.1.2.getD (p.2.2 - 1) 0) hD
    (ComputableInPolyTime.beq (snd encIn encNat) (hvX.comp (fst encIn encNat)))
  have hbranchX := ComputableInPolyTime.ite hv_in_D hD ((cons encNat).comp (hvX.prod hD))
  have hmask := binary_sub.comp (hc.prod (binary_add.comp (hXlen_b.prod (const 1))))
  have hdv : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × (List ℕ × ℕ) => p.1.1.distinctVertices) encIn (encList encNat) :=
    (by fun_prop : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat)).comp hG
  have hfilt : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × (List ℕ × ℕ) => p.1.1.distinctVertices.filter (fun v =>
        !p.1.2.any (· == v) && !p.2.1.any (· == v) &&
          matchesMask p.1.1 p.1.2 (p.2.2 - (p.1.2.length + 1)) v))
      encIn (encList encNat) := by
    refine filterWithInput
      (test := fun p v => !p.1.2.any (· == v) && !p.2.1.any (· == v) &&
        matchesMask p.1.1 p.1.2 (p.2.2 - (p.1.2.length + 1)) v) hdv ?_
    have hX' := hX.comp (fst encIn encNat)
    have hD' := hD.comp (fst encIn encNat)
    have hv' := snd encIn encNat
    have hnotX := bool_not.comp (anyWithInput (test := fun q x => x == q.2) hX'
      (ComputableInPolyTime.beq (snd _ encNat) (hv'.comp (fst _ encNat))))
    have hnotD := bool_not.comp (anyWithInput (test := fun q x => x == q.2) hD'
      (ComputableInPolyTime.beq (snd _ encNat) (hv'.comp (fst _ encNat))))
    have hmat := computableInPolyTime_matchesMask.comp
      (((hG.comp (fst encIn encNat)).prod hX').prod
        ((hmask.comp (fst encIn encNat)).prod hv'))
    exact (bool_and.comp ((bool_and.comp (hnotX.prod hnotD)).prod hmat)).of_enc_eq fun _ => rfl
  have hhead : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × (List ℕ × ℕ) =>
        (p.1.1.distinctVertices.filter (fun v =>
          !p.1.2.any (· == v) && !p.2.1.any (· == v) &&
            matchesMask p.1.1 p.1.2 (p.2.2 - (p.1.2.length + 1)) v)).head?)
      encIn (encOption encNat) :=
    ((head? encNat).comp hfilt).of_enc_eq fun _ => rfl
  have hbranchI : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × (List ℕ × ℕ) =>
        match (p.1.1.distinctVertices.filter (fun v =>
          !p.1.2.any (· == v) && !p.2.1.any (· == v) &&
            matchesMask p.1.1 p.1.2 (p.2.2 - (p.1.2.length + 1)) v)).head? with
        | some v => v :: p.2.1
        | none => p.2.1)
      encIn (encList encNat) := by
    have hbody : ComputableInPolyTime
        (fun q : ((Graph × List ℕ) × (List ℕ × ℕ)) × ℕ => q.2 :: q.1.2.1)
        (encPair encIn encNat) (encList encNat) :=
      ((cons encNat).comp ((snd encIn encNat).prod (hD.comp (fst encIn encNat)))).of_enc_eq
        fun _ => rfl
    exact (optionElimWithInput (body := fun p v => v :: p.2.1) hhead hD hbody).of_enc_eq fun p => by
      cases (p.1.1.distinctVertices.filter (fun v =>
        !p.1.2.any (· == v) && !p.2.1.any (· == v) &&
          matchesMask p.1.1 p.1.2 (p.2.2 - (p.1.2.length + 1)) v)).head? <;> rfl
  have hinner : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × (List ℕ × ℕ) =>
        if p.2.2 ≤ p.1.2.length then
          let v := p.1.2.getD (p.2.2 - 1) 0
          if p.2.1.any (· == v) then p.2.1 else v :: p.2.1
        else
          let mask := p.2.2 - (p.1.2.length + 1)
          match (p.1.1.distinctVertices.filter (fun v =>
              !p.1.2.any (· == v) && !p.2.1.any (· == v) && matchesMask p.1.1 p.1.2 mask v)).head?
          with
          | some v => v :: p.2.1
          | none => p.2.1)
      encIn (encList encNat) :=
    (ComputableInPolyTime.ite hcle hbranchX hbranchI).of_enc_eq fun p => by
      simp only [Function.comp_apply, decide_eq_true_eq]
  unfold vcDeleteOne
  exact (ComputableInPolyTime.ite hc0 hD hinner).of_enc_eq fun p => by
    dsimp only [Function.comp_apply]

/-- `vcTestMask` is computable in polynomial time (with `i, j, mask` in binary). -/
theorem computableInPolyTime_vcTestMask :
    ComputableInPolyTime
      (fun p : (Graph × List ℕ × List ℕ) × (ℕ × ℕ × ℕ) =>
        vcTestMask p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
        (encPair encNat (encPair encNat encNat)))
      encBool := by
  let encIn := encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
    (encPair encNat (encPair encNat encNat))
  have hG : ComputableInPolyTime (fun p : (Graph × List ℕ × List ℕ) × (ℕ × ℕ × ℕ) => p.1.1)
      encIn encGraph := (fst encGraph _).comp (fst _ _)
  have hX : ComputableInPolyTime (fun p : (Graph × List ℕ × List ℕ) × (ℕ × ℕ × ℕ) => p.1.2.1)
      encIn (encList encNat) := (fst (encList encNat) _).comp ((snd encGraph _).comp (fst _ _))
  have hD : ComputableInPolyTime (fun p : (Graph × List ℕ × List ℕ) × (ℕ × ℕ × ℕ) => p.1.2.2)
      encIn (encList encNat) := (snd (encList encNat) _).comp ((snd encGraph _).comp (fst _ _))
  have hi : ComputableInPolyTime (fun p : (Graph × List ℕ × List ℕ) × (ℕ × ℕ × ℕ) => p.2.1)
      encIn encNat := (fst encNat _).comp (snd _ _)
  have hj : ComputableInPolyTime (fun p : (Graph × List ℕ × List ℕ) × (ℕ × ℕ × ℕ) => p.2.2.1)
      encIn encNat := (fst encNat encNat).comp ((snd encNat _).comp (snd _ _))
  have hmask : ComputableInPolyTime (fun p : (Graph × List ℕ × List ℕ) × (ℕ × ℕ × ℕ) => p.2.2.2)
      encIn encNat := (snd encNat encNat).comp ((snd encNat _).comp (snd _ _))
  have hG' := computableInPolyTime_deleteVerts.comp (hG.prod hD)
  have hsub := computableInPolyTime_subsetByMask.comp (hX.prod hmask)
  have hA : ComputableInPolyTime
      (fun p : (Graph × List ℕ × List ℕ) × (ℕ × ℕ × ℕ) =>
        (subsetByMask p.1.2.1 p.2.2.2).filter (fun v => !p.1.2.2.any (· == v)))
      encIn (encList encNat) :=
    filterWithInput (test := fun p v => !p.1.2.2.any (· == v)) hsub
      ((bool_not.comp (anyWithInput (test := fun q x => x == q.2)
        (hD.comp (fst encIn encNat))
        (ComputableInPolyTime.beq (snd _ encNat)
          ((snd encIn encNat).comp (fst _ encNat))))).of_enc_eq fun _ => rfl)
  have hB := computableInPolyTime_commonNeighbors.comp (hG'.prod hA)
  have hAlen := unary_to_binary.comp ((length_list encNat).comp hA)
  have hBlen := unary_to_binary.comp ((length_list encNat).comp hB)
  have hc1 := bool_and.comp
    ((ComputableInPolyTime.beq hAlen hi).prod (binary_le.comp (hj.prod hBlen)))
  have hc2 := bool_and.comp
    ((ComputableInPolyTime.beq hAlen hj).prod (binary_le.comp (hi.prod hBlen)))
  unfold vcTestMask
  exact (bool_not.comp (bool_or.comp (hc1.prod hc2))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_vcDeleteFold :
    ComputableInPolyTime
      (fun p : (Graph × List ℕ) × List ℕ => p.2.foldl (vcDeleteOne p.1.1 p.1.2) [])
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) (encList encNat) := by
  let encGX := encPair encGraph (encList encNat)
  let encIn := encPair encGX (encList encNat)
  have hvcStep : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × List ℕ) × ℕ => vcDeleteOne q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair encGX (encList encNat)) encNat) (encList encNat) :=
    (computableInPolyTime_vcDeleteOne.comp
      (((fst encGX (encList encNat)).comp (fst _ encNat)).prod
        (((snd encGX (encList encNat)).comp (fst _ encNat)).prod (snd _ encNat)))).of_enc_eq
      fun _ => rfl
  refine foldlWith (encA := encNat) (encL := encList encNat) (encP := encGX)
    (encB := encList encNat) (par := Prod.fst) (list := Prod.snd)
    (init := fun _ => []) (step := fun gx D c => vcDeleteOne gx.1 gx.2 D c)
    (fst encGX (encList encNat)) (snd encGX (encList encNat))
    (const (encOut := encList encNat) []) hvcStep
    (B := fun p => (encIn p).length + (encIn p).length + 1)
    ((PolyBounded.self.add PolyBounded.self).add (PolyBounded.const 1)) (by
      intro p r _
      have hstep_sub : ∀ (cs acc : List ℕ),
          acc.Nodup → (∀ v ∈ acc, v ∈ p.1.1.vertices ∨ v ∈ p.1.2 ∨ v = 0) →
          let res := cs.foldl (vcDeleteOne p.1.1 p.1.2) acc
          res.Nodup ∧ (∀ v ∈ res, v ∈ p.1.1.vertices ∨ v ∈ p.1.2 ∨ v = 0) := by
        intro cs
        induction cs with
        | nil => intro acc h1 h2; exact ⟨h1, h2⟩
        | cons c cs ih =>
          intro acc h1 h2
          dsimp only [List.foldl_cons]
          apply ih
          · unfold vcDeleteOne
            dsimp only
            split_ifs with h0 hle hmem_acc
            · exact h1
            · exact h1
            · exact List.nodup_cons.mpr
                ⟨fun h => hmem_acc (List.any_eq_true.mpr ⟨_, h, by simp⟩), h1⟩
            · cases hhead : (p.1.1.distinctVertices.filter (fun v =>
                !p.1.2.any (· == v) && !acc.any (· == v) &&
                  matchesMask p.1.1 p.1.2 (c - (p.1.2.length + 1)) v)).head? with
              | none => exact h1
              | some v =>
                obtain ⟨_, hfilt_eq⟩ := List.head?_eq_some_iff.mp hhead
                have hv_f := List.mem_filter.mp (by rw [hfilt_eq]; exact List.mem_cons_self ..)
                have hv_not : v ∉ acc := by
                  have h := hv_f.2
                  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
                    beq_iff_eq] at h
                  intro hm; exact h.1.2 v hm rfl
                exact List.nodup_cons.mpr ⟨hv_not, h1⟩
          · unfold vcDeleteOne
            dsimp only
            split_ifs with h0 hle hmem_acc
            · exact h2
            · exact h2
            · intro v hv
              rcases List.mem_cons.mp hv with rfl | hv'
              · by_cases hlt : c - 1 < p.1.2.length
                · rw [List.getD_eq_getElem _ _ hlt]
                  exact Or.inr (Or.inl (List.getElem_mem hlt))
                · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
                  exact Or.inr (Or.inr rfl)
              · exact h2 v hv'
            · cases hhead : (p.1.1.distinctVertices.filter (fun v =>
                !p.1.2.any (· == v) && !acc.any (· == v) &&
                  matchesMask p.1.1 p.1.2 (c - (p.1.2.length + 1)) v)).head? with
              | none => exact h2
              | some v =>
                obtain ⟨_, hfilt_eq⟩ := List.head?_eq_some_iff.mp hhead
                have hv_f := List.mem_filter.mp (by rw [hfilt_eq]; exact List.mem_cons_self ..)
                intro u hu
                rcases List.mem_cons.mp hu with rfl | hu'
                · exact Or.inl (Graph.mem_distinctVertices.mp hv_f.1)
                · exact h2 u hu'
      obtain ⟨hnd, hsub⟩ :=
        hstep_sub (p.2.take r) [] List.nodup_nil (fun _ h => by cases h)
      have hle := length_encList_nodup_subset_le hnd (ys := p.1.1.vertices ++ p.1.2 ++ [0])
        (fun v hv => by
          rcases hsub v hv with h1 | h2 | rfl
          · exact List.mem_append_left _ (List.mem_append_left _ h1)
          · exact List.mem_append_left _ (List.mem_append_right _ h2)
          · exact List.mem_append_right _ (List.mem_singleton_self 0))
      have hG_le : (encList encNat p.1.1.vertices).length ≤ (encIn p).length :=
        ((by enc_len [encGraph_apply] :
            (encList encNat p.1.1.vertices).length ≤ (encGraph p.1.1).length).trans
          (length_le_encPair_left _ _ p.1)).trans (length_le_encPair_left _ _ p)
      have hX_le : (encList encNat p.1.2).length ≤ (encIn p).length :=
        (length_le_encPair_right _ _ p.1).trans (length_le_encPair_left _ _ p)
      have h0_len : (encList encNat [0]).length = 1 := by
        rw [encList_cons, encList_nil, List.append_nil, length_frame]
        change 2 * (0 : ℕ).bits.length + 1 = 1
        simp
      rw [encList_append, encList_append, List.length_append, List.length_append, h0_len] at hle
      have hpos_in : 1 ≤ (encIn p).length := by
        rw [length_encPair]; omega
      exact hle.trans (by omega))

/-- `vcStep` is computable in polynomial time (given `(G, X, i, j, base, lim)` and state). -/
theorem computableInPolyTime_vcStep :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × ℕ × Bool × Bool) =>
        vcStep p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat))
          (encPair encNat (encPair encNat (encPair encNat encNat))))
        (encPair (encList encNat) (encPair encNat (encPair encBool encBool))))
      (encPair (encList encNat) (encPair encNat (encPair encBool encBool))) := by
  let encP := encPair (encPair encGraph (encList encNat))
    (encPair encNat (encPair encNat (encPair encNat encNat)))
  let encS := encPair (encList encNat) (encPair encNat (encPair encBool encBool))
  let encIn := encPair encP encS
  have hG : ComputableInPolyTime (fun p : _ × _ => p.1.1.1) encIn encGraph :=
    ((fst encGraph _).comp ((fst _ _).comp (fst encP encS))).of_enc_eq fun _ => rfl
  have hX : ComputableInPolyTime (fun p : _ × _ => p.1.1.2) encIn (encList encNat) :=
    ((snd encGraph _).comp ((fst _ _).comp (fst encP encS))).of_enc_eq fun _ => rfl
  have hi : ComputableInPolyTime (fun p : _ × _ => p.1.2.1) encIn encNat :=
    ((fst encNat _).comp ((snd _ _).comp (fst encP encS))).of_enc_eq fun _ => rfl
  have hj : ComputableInPolyTime (fun p : _ × _ => p.1.2.2.1) encIn encNat :=
    ((fst encNat _).comp ((snd encNat _).comp ((snd _ _).comp (fst encP encS)))).of_enc_eq
      fun _ => rfl
  have hbase : ComputableInPolyTime (fun p : _ × _ => p.1.2.2.2.1) encIn encNat :=
    ((fst encNat encNat).comp ((snd encNat _).comp ((snd encNat _).comp
      ((snd _ _).comp (fst encP encS))))).of_enc_eq fun _ => rfl
  have hlim : ComputableInPolyTime (fun p : _ × _ => p.1.2.2.2.2) encIn encNat :=
    ((snd encNat encNat).comp ((snd encNat _).comp ((snd encNat _).comp
      ((snd _ _).comp (fst encP encS))))).of_enc_eq fun _ => rfl
  have hdig : ComputableInPolyTime (fun p : _ × _ => p.2.1) encIn (encList encNat) :=
    ((fst (encList encNat) _).comp (snd encP encS)).of_enc_eq fun _ => rfl
  have hmask : ComputableInPolyTime (fun p : _ × _ => p.2.2.1) encIn encNat :=
    ((fst encNat _).comp ((snd (encList encNat) _).comp (snd encP encS))).of_enc_eq fun _ => rfl
  have hokSoFar : ComputableInPolyTime (fun p : _ × _ => p.2.2.2.1) encIn encBool :=
    ((fst encBool encBool).comp
      ((snd encNat _).comp ((snd (encList encNat) _).comp (snd encP encS)))).of_enc_eq fun _ => rfl
  have hfound : ComputableInPolyTime (fun p : _ × _ => p.2.2.2.2) encIn encBool :=
    ((snd encBool encBool).comp
      ((snd encNat _).comp ((snd (encList encNat) _).comp (snd encP encS)))).of_enc_eq fun _ => rfl
  have hD : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × ℕ × Bool × Bool) =>
        p.2.1.foldl (vcDeleteOne p.1.1.1 p.1.1.2) [])
      encIn (encList encNat) :=
    (computableInPolyTime_vcDeleteFold.comp ((hG.prod hX).prod hdig)).of_enc_eq fun _ => rfl
  have hok := bool_and.comp (hokSoFar.prod
    (computableInPolyTime_vcTestMask.comp
      ((hG.prod (hX.prod hD)).prod (hi.prod (hj.prod hmask)))))
  have hm1 := binary_add.comp (hmask.prod (const 1))
  have hlt := binary_lt.comp (hm1.prod hlim)
  have hbr1 : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × ℕ × Bool × Bool) =>
        (p.2.1, p.2.2.1 + 1,
          p.2.2.2.1 && vcTestMask p.1.1.1 p.1.1.2
            (p.2.1.foldl (vcDeleteOne p.1.1.1 p.1.1.2) []) p.1.2.1 p.1.2.2.1 p.2.2.1,
          p.2.2.2.2))
      encIn encS :=
    (hdig.prod (hm1.prod (hok.prod hfound))).of_enc_eq fun _ => rfl
  have hbr2 : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × ℕ × Bool × Bool) =>
        (nextOdometer p.1.2.2.2.1 p.2.1, 0, true,
          p.2.2.2.2 || (p.2.2.2.1 && vcTestMask p.1.1.1 p.1.1.2
            (p.2.1.foldl (vcDeleteOne p.1.1.1 p.1.1.2) []) p.1.2.1 p.1.2.2.1 p.2.2.1)))
      encIn encS :=
    ((computableInPolyTime_nextOdometer.comp (hbase.prod hdig)).prod
      ((const (encOut := encNat) 0).prod
        ((const (encOut := encBool) true).prod (bool_or.comp (hfound.prod hok))))).of_enc_eq
      fun _ => rfl
  unfold vcStep
  exact (ComputableInPolyTime.ite hlt hbr1 hbr2).of_enc_eq fun _ => by
    simp only [Function.comp_apply, decide_eq_true_eq, encS]

end Papers.arxiv_2308_00501
