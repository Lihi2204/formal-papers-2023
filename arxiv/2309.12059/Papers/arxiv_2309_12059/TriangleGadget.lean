module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anantha Padmanabha, Luc Segoufin, Cristina
   Sirangelo, "A Dichotomy in the Complexity of Consistent Query Answering for Two Atom Queries
   With Self-Join", arXiv:2309.12059, https://arxiv.org/abs/2309.12059, DOI:
   https://doi.org/10.1145/3651137. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12059.Defs
public import Papers.arxiv_2309_12059.ForkGadget
import Papers.arxiv_2309_12059.TripathBase
import Papers.arxiv_2309_12059.TripathRefresh
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Alternating-chain triangle-tripath gadget database (Section 10)

This module constructs the `(k + 2) × (k + 1)` alternating-chain grid database `triGridDB` from a
nice triangle-tripath `T` and proves its structural confinement properties together with
`Certain q (triGridDB ...).toFinset`, used for the `C_q^k` lower bound in `TriangleLowerBound.lean`.

## Main definitions

* `triGridDB`: alternating-chain grid database with `k + 2` shared `u₂`-blocks and `k + 1` chains.
* `factChain`: unique chain-index extractor for every fact in `triGridDB`.

## Main results

* `tri_cross_copy_same_cell`: every `q`-solution stays inside a single cell of `triGridDB`.
* `triGridDB_certain`: every repair of `triGridDB` satisfies `q`.
-/

public section

namespace Papers.arxiv_2309_12059

/-! ### Alternating-chain grid gadget for `Theorem 10.1` -/

/-- Substitution renaming `T` into cell `(i, j)` of the `Cert_k` lower-bound grid gadget. -/
@[expose] def triSubst (x y z c₀ c₁ c₂ : ℕ) (i j : ℕ) (w : ℕ) : ℕ :=
  if w == x then forkCodec (6, i, j, 0, 0)
  else if w == y then forkCodec (6, i, j, 1, 0)
  else if w == z then forkCodec (6, i, j, 2, 0)
  else if w == c₀ then forkCodec (1, i + i % 2, j, 0, 0)
  else if w == c₁ then forkCodec (2, i / 2, j, 0, 0)
  else if w == c₂ then forkCodec (5, i, 0, 0, 0)
  else forkCodec (0, w, 0, 0, 0)

private def triTag (n : ℕ) : ℕ :=
  match forkCodec.decode? n with
  | some (t, _, _, _, _) => t
  | none => 99

private theorem triTag_codec (t a b c d : ℕ) : triTag (forkCodec (t, a, b, c, d)) = t := by
  simp [triTag, forkCodec.decode?_apply]

private theorem triTag_triSubst_lt_seven (x y z c₀ c₁ c₂ i j w : ℕ) :
    triTag (triSubst x y z c₀ c₁ c₂ i j w) < 7 := by
  unfold triSubst; split_ifs <;> simp [triTag_codec]

/-- Left-inverse projection recovering original template domain constants from `triSubst`. -/
def triProj (x y z c₀ c₁ c₂ : ℕ) (n : ℕ) : ℕ :=
  match forkCodec.decode? n with
  | some (0, w, _, _, _) => w
  | some (1, _, _, _, _) => c₀
  | some (2, _, _, _, _) => c₁
  | some (5, _, _, _, _) => c₂
  | some (6, _, _, m, _) => if m == 0 then x else if m == 1 then y else z
  | _ => 0

theorem triProj_triSubst (x y z c₀ c₁ c₂ i j w : ℕ) :
    triProj x y z c₀ c₁ c₂ (triSubst x y z c₀ c₁ c₂ i j w) = w := by
  unfold triSubst
  split_ifs with hx hy hz h0 h1 h2
  · simp only [beq_iff_eq] at hx; subst hx; simp [triProj, forkCodec.decode?_apply]
  · simp only [beq_iff_eq] at hy; subst hy; simp [triProj, forkCodec.decode?_apply]
  · simp only [beq_iff_eq] at hz; subst hz; simp [triProj, forkCodec.decode?_apply]
  · simp only [beq_iff_eq] at h0; subst h0; simp [triProj, forkCodec.decode?_apply]
  · simp only [beq_iff_eq] at h1; subst h1; simp [triProj, forkCodec.decode?_apply]
  · simp only [beq_iff_eq] at h2; subst h2; simp [triProj, forkCodec.decode?_apply]
  · simp [triProj, forkCodec.decode?_apply]

private theorem triSubst_eq_tag6_imp {x y z c₀ c₁ c₂ i₁ j₁ m i₂ j₂ w : ℕ}
    (h : triSubst x y z c₀ c₁ c₂ i₂ j₂ w = forkCodec (6, i₁, j₁, m, 0)) :
    i₂ = i₁ ∧ j₂ = j₁ := by
  unfold triSubst at h
  split_ifs at h <;> (have ht := forkCodec.injective h; simp only [Prod.mk.injEq] at ht)
  · exact ⟨ht.2.1, ht.2.2.1⟩
  · exact ⟨ht.2.1, ht.2.2.1⟩
  · exact ⟨ht.2.1, ht.2.2.1⟩
  · omega
  · omega
  · omega
  · omega

private def triChainOfNat (n : ℕ) : Option ℕ :=
  match forkCodec.decode? n with
  | some (6, _, j, _, _) => some j
  | some (7, _, _, j, _) => some j
  | _ => none

/-- Extracts the chain index `j` from any fact in `triGridDB`. -/
def factChain {S : Schema} (a : Fact ℕ S.arity) : ℕ :=
  ((List.finRange S.arity).findSome? fun pos => triChainOfNat (a pos)).getD 0

private theorem triChainOfNat_triSubst_imp {x y z c₀ c₁ c₂ i j w j' : ℕ}
    (h : triChainOfNat (triSubst x y z c₀ c₁ c₂ i j w) = some j') : j' = j := by
  unfold triSubst at h
  split_ifs at h <;> simp [triChainOfNat, forkCodec.decode?_apply] at h
  · exact h.symm
  · exact h.symm
  · exact h.symm

private theorem factChain_eq_of_spec {S : Schema} {a : Fact ℕ S.arity} {j : ℕ}
    (hex : ∃ pos : Fin S.arity, triChainOfNat (a pos) = some j)
    (hall : ∀ pos : Fin S.arity, ∀ j', triChainOfNat (a pos) = some j' → j' = j) :
    factChain a = j := by
  unfold factChain
  cases hf : (List.finRange S.arity).findSome? fun pos => triChainOfNat (a pos) with
  | none =>
    rcases hex with ⟨pos, hpos⟩
    have hnone := List.findSome?_eq_none_iff.mp hf pos (List.mem_finRange pos)
    rw [hpos] at hnone; cases hnone
  | some j' =>
    rcases List.exists_of_findSome?_eq_some hf with ⟨pos, -, hpos⟩
    exact hall pos j' hpos

/-- Facts contributed by cell `(i, j)` of the triangle-tripath grid, including boundary dummies. -/
@[expose] def triCellFacts {S : Schema} {q : Query S} (T : Tripath (α := ℕ) q)
    (x y z c₀ c₁ c₂ k : ℕ) (i : Fin (k + 2)) (j : Fin (k + 1)) : List (Fact ℕ S.arity) :=
  let σ := triSubst x y z c₀ c₁ c₂ i.1 j.1
  let main := (tripathAllFacts T).map fun a => σ ∘ a
  let dL := if i.1 = 0 then [dummyFact S 0 0 j.1 (σ ∘ T.u₀)] else []
  let dR := if i.1 = k + 1 then
      [if (k + 1) % 2 = 0 then dummyFact S 1 (k + 1) j.1 (σ ∘ T.u₁)
       else dummyFact S 1 (k + 1) j.1 (σ ∘ T.u₀)]
    else []
  main ++ dL ++ dR

theorem mem_triCellFacts_iff {S : Schema} {q : Query S} (T : Tripath (α := ℕ) q)
    (x y z c₀ c₁ c₂ k : ℕ) (i : Fin (k + 2)) (j : Fin (k + 1)) (a : Fact ℕ S.arity) :
    a ∈ triCellFacts T x y z c₀ c₁ c₂ k i j ↔
      (∃ a₀ ∈ tripathAllFacts T, triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ a₀ = a) ∨
      (i.1 = 0 ∧ a = dummyFact S 0 0 j.1 (triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ T.u₀)) ∨
      (i.1 = k + 1 ∧ a = if (k + 1) % 2 = 0 then
        dummyFact S 1 (k + 1) j.1 (triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ T.u₁)
        else dummyFact S 1 (k + 1) j.1 (triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ T.u₀)) := by
  unfold triCellFacts
  simp only [List.mem_append, List.mem_map, or_assoc]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · split_ifs at h with hi0
      · simp only [List.mem_singleton] at h; exact Or.inr (Or.inl ⟨hi0, h⟩)
      · simp at h
    · by_cases hik : i.1 = k + 1
      · simp only [hik, ↓reduceIte, List.mem_singleton] at h
        exact Or.inr (Or.inr ⟨hik, by rwa [hik]⟩)
      · simp [hik] at h
  · rintro (h | ⟨hi0, rfl⟩ | ⟨hik, rfl⟩)
    · exact Or.inl h
    · right; left; simp [hi0]
    · right; right; simp [hik]

/-- The `(k + 2) × (k + 1)` grid database separating `Certain q` from `CertK q k`. -/
@[expose] def triGridDB {S : Schema} {q : Query S} (T : Tripath (α := ℕ) q)
    (x y z c₀ c₁ c₂ k : ℕ) : List (Fact ℕ S.arity) :=
  (List.finRange (k + 2)).flatMap fun i =>
    (List.finRange (k + 1)).flatMap fun j => triCellFacts T x y z c₀ c₁ c₂ k i j

theorem mem_triGridDB_iff {S : Schema} {q : Query S} (T : Tripath (α := ℕ) q)
    (x y z c₀ c₁ c₂ k : ℕ) (a : Fact ℕ S.arity) :
    a ∈ (triGridDB T x y z c₀ c₁ c₂ k).toFinset ↔
      ∃ (i : Fin (k + 2)) (j : Fin (k + 1)), a ∈ triCellFacts T x y z c₀ c₁ c₂ k i j := by
  simp [triGridDB, List.mem_flatMap, List.mem_finRange]

private theorem tri_key_tag_lt_seven {S : Schema} {q : Query S} {T : Tripath (α := ℕ) q}
    {x y z c₀ c₁ c₂ k : ℕ} {a : Fact ℕ S.arity}
    (ha : a ∈ (triGridDB T x y z c₀ c₁ c₂ k).toFinset) {w : ℕ} (hw : w ∈ key S a) :
    triTag w < 7 := by
  rcases (mem_triGridDB_iff T x y z c₀ c₁ c₂ k a).mp ha with ⟨i, j, ha_c⟩
  unfold triCellFacts at ha_c; simp only [List.mem_append, List.mem_map] at ha_c
  rcases Finset.mem_image.mp hw with ⟨p, -, rfl⟩
  rcases ha_c with (⟨a₀, -, rfl⟩ | hL) | hR
  · exact triTag_triSubst_lt_seven _ _ _ _ _ _ _ _ _
  · split_ifs at hL with hi0
    · simp only [List.mem_singleton] at hL; subst hL
      simp only [bkey_apply, dummyFact_apply, p.2, ↓reduceIte]
      exact triTag_triSubst_lt_seven _ _ _ _ _ _ _ _ _
    · simp at hL
  · split_ifs at hR with hik hev
    · simp only [List.mem_singleton] at hR; subst hR
      simp only [bkey_apply, dummyFact_apply, p.2, ↓reduceIte]
      exact triTag_triSubst_lt_seven _ _ _ _ _ _ _ _ _
    · simp only [List.mem_singleton] at hR; subst hR
      simp only [bkey_apply, dummyFact_apply, p.2, ↓reduceIte]
      exact triTag_triSubst_lt_seven _ _ _ _ _ _ _ _ _
    · simp at hR

theorem tri_dummy_no_sol_left {S : Schema} {q : Query S} (htwd : TwoWayDet q)
    {T : Tripath (α := ℕ) q} {x y z c₀ c₁ c₂ k side ci li : ℕ} {u b : Fact ℕ S.arity}
    (hb : b ∈ (triGridDB T x y z c₀ c₁ c₂ k).toFinset) :
    ¬MatchesPair q (dummyFact S side ci li u) b := by
  intro hsol
  obtain ⟨vB, hvB_kB, hvB_nkA⟩ := exists_keyB_not_keyA htwd
  rcases Finset.mem_image.mp (htwd.2.2.2 hvB_kB) with ⟨j, -, hj⟩
  have hj_ge : S.keyArity ≤ j.1 := by
    by_contra hlt; exact hvB_nkA (Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, hj⟩)
  rcases Finset.mem_image.mp hvB_kB with ⟨i, -, hi⟩
  simp only [bkey_apply] at hi
  rcases hsol with ⟨μ, hμA, hμB⟩
  have hmem : dummyFact S side ci li u j ∈ key S b :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by
      simp only [bkey_apply]; rw [← hμB, hi, ← hj, hμA]⟩
  have hlt := tri_key_tag_lt_seven hb hmem
  have hdj : dummyFact S side ci li u j = forkCodec (7, side, ci, li, j.1) :=
    dummyFact_apply_of_ge S side ci li u hj_ge
  rw [hdj, triTag_codec] at hlt; omega

theorem tri_dummy_no_sol_right {S : Schema} {q : Query S} (htwd : TwoWayDet q)
    {T : Tripath (α := ℕ) q} {x y z c₀ c₁ c₂ k side ci li : ℕ} {u a : Fact ℕ S.arity}
    (ha : a ∈ (triGridDB T x y z c₀ c₁ c₂ k).toFinset) :
    ¬MatchesPair q a (dummyFact S side ci li u) := by
  intro hsol
  obtain ⟨vA, hvA_kA, hvA_nkB⟩ := exists_keyA_not_keyB htwd
  rcases Finset.mem_image.mp (htwd.2.2.1 hvA_kA) with ⟨j, -, hj⟩
  have hj_ge : S.keyArity ≤ j.1 := by
    by_contra hlt; exact hvA_nkB (Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, hj⟩)
  rcases Finset.mem_image.mp hvA_kA with ⟨i, -, hi⟩
  simp only [bkey_apply] at hi
  rcases hsol with ⟨μ, hμA, hμB⟩
  have hmem : dummyFact S side ci li u j ∈ key S a :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by
      simp only [bkey_apply]; rw [← hμA, hi, ← hj, hμB]⟩
  have hlt := tri_key_tag_lt_seven ha hmem
  have hdj : dummyFact S side ci li u j = forkCodec (7, side, ci, li, j.1) :=
    dummyFact_apply_of_ge S side ci li u hj_ge
  rw [hdj, triTag_codec] at hlt; omega

private theorem every_fact_has_xyz_in_adom {S : Schema} {q : Query S} (htwd : TwoWayDet q)
    {T : Tripath (α := ℕ) q} {x y z : ℕ}
    (hL2 : 2 ≤ T.leftBranch.length) (hR2 : 2 ≤ T.rightBranch.length)
    (hcond3 : ∀ a ∈ T.toDatabase, a ≠ T.u₀ → a ≠ T.u₁ → a ≠ T.u₂ →
      x ∈ key S a ∨ y ∈ key S a ∨ z ∈ key S a)
    {a : Fact ℕ S.arity} (ha : a ∈ T.toDatabase) :
    ∃ pos : Fin S.arity, a pos = x ∨ a pos = y ∨ a pos = z := by
  have hof_key : ∀ b ∈ T.toDatabase, b ≠ T.u₀ → b ≠ T.u₁ → b ≠ T.u₂ →
      MatchesUnord q a b → ∃ pos : Fin S.arity, a pos = x ∨ a pos = y ∨ a pos = z := by
    intro b hb hb0 hb1 hb2 hab
    rcases hcond3 b hb hb0 hb1 hb2 with hx | hy | hz
    · obtain ⟨pos, hpos⟩ := exists_pos_eq_of_matchesUnord_mem_key htwd hab hx
      exact ⟨pos, Or.inl hpos⟩
    · obtain ⟨pos, hpos⟩ := exists_pos_eq_of_matchesUnord_mem_key htwd hab hy
      exact ⟨pos, Or.inr (Or.inl hpos)⟩
    · obtain ⟨pos, hpos⟩ := exists_pos_eq_of_matchesUnord_mem_key htwd hab hz
      exact ⟨pos, Or.inr (Or.inr hpos)⟩
  by_cases ha0 : a = T.u₀
  · subst ha0
    have h1 : 1 < T.stem.length := by have := T.stem_len; omega
    have hsk : slotKey T (0, 1) = some (bkey S (T.stem[1]'h1).2) :=
      (T.stem_blocks 1 h1 (by omega)).1 ▸ slotKey_stem T h1
    have hnt := nonterminal_of_slot T hsk (by simp) (by simp) (by simp)
    exact hof_key (T.stem[1]'h1).2 (stem_snd_mem_toDatabase T h1 (by omega))
      hnt.1 hnt.2.1 hnt.2.2 (T.stem_edges 0 (by omega))
  · by_cases ha1 : a = T.u₁
    · subst ha1
      have hidx : T.leftBranch.length - 2 + 1 < T.leftBranch.length := by omega
      have hsk : slotKey T (1, T.leftBranch.length - 2) =
          some (bkey S (T.leftBranch[T.leftBranch.length - 2]'(by omega)).1) :=
        (T.left_blocks (T.leftBranch.length - 2) (by omega) hidx).1.symm ▸
          slotKey_left T (by omega)
      have hnt := nonterminal_of_slot T hsk (by simp) (by simp; omega) (by simp)
      have hedge : MatchesUnord q (T.leftBranch[T.leftBranch.length - 2]'(by omega)).1 T.u₁ := by
        have h := T.left_edges (T.leftBranch.length - 2) hidx
        have heq : T.leftBranch.length - 2 + 1 = T.leftBranch.length - 1 := by omega
        simpa [T.u₁_eq_leftBranch_last, heq] using h
      exact hof_key _ (left_fst_mem_toDatabase T hidx) hnt.1 hnt.2.1 hnt.2.2 hedge.symm
    · by_cases ha2 : a = T.u₂
      · subst ha2
        have hidx : T.rightBranch.length - 2 + 1 < T.rightBranch.length := by omega
        have hsk : slotKey T (2, T.rightBranch.length - 2) =
            some (bkey S (T.rightBranch[T.rightBranch.length - 2]'(by omega)).1) :=
          (T.right_blocks (T.rightBranch.length - 2) (by omega) hidx).1.symm ▸
            slotKey_right T (by omega)
        have hnt := nonterminal_of_slot T hsk (by simp) (by simp) (by simp; omega)
        have hedge : MatchesUnord q
            (T.rightBranch[T.rightBranch.length - 2]'(by omega)).1 T.u₂ := by
          have h := T.right_edges (T.rightBranch.length - 2) hidx
          have heq : T.rightBranch.length - 2 + 1 = T.rightBranch.length - 1 := by omega
          simpa [T.u₂_eq_rightBranch_last, heq] using h
        exact hof_key _ (right_fst_mem_toDatabase T hidx) hnt.1 hnt.2.1 hnt.2.2 hedge.symm
      · rcases hcond3 a ha ha0 ha1 ha2 with hx | hy | hz
        · rcases Finset.mem_image.mp hx with ⟨p, -, hp⟩
          exact ⟨⟨p.1, Nat.lt_of_lt_of_le p.2 S.keyArity_le⟩, Or.inl hp⟩
        · rcases Finset.mem_image.mp hy with ⟨p, -, hp⟩
          exact ⟨⟨p.1, Nat.lt_of_lt_of_le p.2 S.keyArity_le⟩, Or.inr (Or.inl hp)⟩
        · rcases Finset.mem_image.mp hz with ⟨p, -, hp⟩
          exact ⟨⟨p.1, Nat.lt_of_lt_of_le p.2 S.keyArity_le⟩, Or.inr (Or.inr hp)⟩

theorem factChain_copy {S : Schema} {q : Query S} (htwd : TwoWayDet q)
    {T : Tripath (α := ℕ) q} {x y z c₀ c₁ c₂ i j : ℕ}
    (hL2 : 2 ≤ T.leftBranch.length) (hR2 : 2 ≤ T.rightBranch.length)
    (hcond3 : ∀ a ∈ T.toDatabase, a ≠ T.u₀ → a ≠ T.u₁ → a ≠ T.u₂ →
      x ∈ key S a ∨ y ∈ key S a ∨ z ∈ key S a)
    {a : Fact ℕ S.arity} (ha : a ∈ T.toDatabase) :
    factChain (triSubst x y z c₀ c₁ c₂ i j ∘ a) = j := by
  apply factChain_eq_of_spec
  · obtain ⟨pos, hpos⟩ := every_fact_has_xyz_in_adom htwd hL2 hR2 hcond3 ha
    refine ⟨pos, ?_⟩
    simp only [Function.comp_apply, triSubst]
    rcases hpos with hx | hy | hz
    · simp [hx, triChainOfNat, forkCodec.decode?_apply]
    · by_cases hyx : y = x
      · simp [hy, hyx, triChainOfNat, forkCodec.decode?_apply]
      · simp [hy, hyx, triChainOfNat, forkCodec.decode?_apply]
    · by_cases hzx : z = x
      · simp [hz, hzx, triChainOfNat, forkCodec.decode?_apply]
      · by_cases hzy : z = y
        · have hyx : y ≠ x := hzy ▸ hzx
          simp [hz, hzy, hyx, triChainOfNat, forkCodec.decode?_apply]
        · simp [hz, hzx, hzy, triChainOfNat, forkCodec.decode?_apply]
  · intro pos j' h
    exact triChainOfNat_triSubst_imp h

theorem factChain_dummy {S : Schema} {q : Query S} (htwd : TwoWayDet q)
    {x y z c₀ c₁ c₂ side ci i j : ℕ} (u : Fact ℕ S.arity) :
    factChain (dummyFact S side ci j (triSubst x y z c₀ c₁ c₂ i j ∘ u)) = j := by
  apply factChain_eq_of_spec
  · obtain ⟨vB, hvB_kB, hvB_nkA⟩ := exists_keyB_not_keyA htwd
    rcases Finset.mem_image.mp (htwd.2.2.2 hvB_kB) with ⟨pos, -, hpos⟩
    have hge : S.keyArity ≤ pos.1 := by
      by_contra hlt
      exact hvB_nkA (Finset.mem_image.mpr ⟨⟨pos.1, by omega⟩, Finset.mem_univ _, hpos⟩)
    refine ⟨pos, ?_⟩
    rw [dummyFact_apply_of_ge S side ci j _ hge]
    simp [triChainOfNat, forkCodec.decode?_apply]
  · intro pos j' h
    rw [dummyFact_apply] at h
    split_ifs at h with hlt
    · exact triChainOfNat_triSubst_imp h
    · simp [triChainOfNat, forkCodec.decode?_apply] at h; exact h.symm

theorem tri_cross_copy_same_cell {S : Schema} {q : Query S} (htwd : TwoWayDet q)
    {T : Tripath (α := ℕ) q} {x y z c₀ c₁ c₂ : ℕ}
    (hx_d : x ∈ key S T.d) (hz_f : z ∈ key S T.f)
    (hx0 : x ∉ key S T.u₀) (hx1 : x ∉ key S T.u₁) (hx2 : x ∉ key S T.u₂)
    (hz0 : z ∉ key S T.u₀) (hz1 : z ∉ key S T.u₁) (hz2 : z ∉ key S T.u₂)
    (hsn : T.SolutionNice)
    (hcond3 : ∀ a ∈ T.toDatabase, a ≠ T.u₀ → a ≠ T.u₁ → a ≠ T.u₂ →
      x ∈ key S a ∨ y ∈ key S a ∨ z ∈ key S a)
    {k : ℕ} {i₁ i₂ : Fin (k + 2)} {j₁ j₂ : Fin (k + 1)}
    {a b : Fact ℕ S.arity} (ha : a ∈ T.toDatabase) (hb : b ∈ T.toDatabase)
    (hsol : MatchesPair q (triSubst x y z c₀ c₁ c₂ i₁.1 j₁.1 ∘ a)
      (triSubst x y z c₀ c₁ c₂ i₂.1 j₂.1 ∘ b)) :
    i₁ = i₂ ∧ j₁ = j₂ ∧
      ((a, b) ∈ T.enforcedPairs ∨ (a = T.f ∧ b = T.d) ∨ (a = T.d ∧ b = T.f)) := by
  have hproj : MatchesPair q a b := by
    have hm := matchesPair_map (triProj x y z c₀ c₁ c₂) hsol
    have h1 : triProj x y z c₀ c₁ c₂ ∘ (triSubst x y z c₀ c₁ c₂ i₁.1 j₁.1 ∘ a) = a := by
      funext p; exact triProj_triSubst _ _ _ _ _ _ _ _ _
    have h2 : triProj x y z c₀ c₁ c₂ ∘ (triSubst x y z c₀ c₁ c₂ i₂.1 j₂.1 ∘ b) = b := by
      funext p; exact triProj_triSubst _ _ _ _ _ _ _ _ _
    rwa [h1, h2] at hm
  have hcase := hsn a ha b hb hproj
  have hnt : (a ≠ T.u₀ ∧ a ≠ T.u₁ ∧ a ≠ T.u₂) ∨ (b ≠ T.u₀ ∧ b ≠ T.u₁ ∧ b ≠ T.u₂) := by
    rcases hcase with henf | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases T.mem_enforcedPairs_iff.mp henf with
        ⟨i, hlt, hi⟩ | ⟨i, hlt, hi⟩ | ⟨i, hlt, hi⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hs := nonterminal_of_slot T
          ((T.stem_blocks (i + 1) hlt (by omega)).1 ▸ slotKey_stem T hlt)
          (by simp) (by simp) (by simp)
        rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr hs
        · exact Or.inl hs
      · have hs := nonterminal_of_slot T
          ((T.left_blocks i (by omega) hlt).1.symm ▸ slotKey_left T (by omega))
          (by simp) (by simp; omega) (by simp)
        rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl hs
        · exact Or.inr hs
      · have hs := nonterminal_of_slot T
          ((T.right_blocks i (by omega) hlt).1.symm ▸ slotKey_right T (by omega))
          (by simp) (by simp) (by simp; omega)
        rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl hs
        · exact Or.inr hs
      · exact Or.inl ⟨fun h => hx0 (h ▸ hx_d), fun h => hx1 (h ▸ hx_d), fun h => hx2 (h ▸ hx_d)⟩
      · exact Or.inr ⟨fun h => hx0 (h ▸ hx_d), fun h => hx1 (h ▸ hx_d), fun h => hx2 (h ▸ hx_d)⟩
      · exact Or.inr ⟨fun h => hz0 (h ▸ hz_f), fun h => hz1 (h ▸ hz_f), fun h => hz2 (h ▸ hz_f)⟩
      · exact Or.inl ⟨fun h => hz0 (h ▸ hz_f), fun h => hz1 (h ▸ hz_f), fun h => hz2 (h ▸ hz_f)⟩
    · exact Or.inl ⟨fun h => hz0 (h ▸ hz_f), fun h => hz1 (h ▸ hz_f), fun h => hz2 (h ▸ hz_f)⟩
    · exact Or.inr ⟨fun h => hz0 (h ▸ hz_f), fun h => hz1 (h ▸ hz_f), fun h => hz2 (h ▸ hz_f)⟩
  have htag6 : ∀ (i j : ℕ) (u : Fact ℕ S.arity), u ∈ T.toDatabase →
      u ≠ T.u₀ → u ≠ T.u₁ → u ≠ T.u₂ →
      ∃ m, forkCodec (6, i, j, m, 0) ∈ key S (triSubst x y z c₀ c₁ c₂ i j ∘ u) := by
    intro i j u hu hu0 hu1 hu2
    rcases hcond3 u hu hu0 hu1 hu2 with hxm | hym | hzm
    · exact ⟨0, by rw [key_map]; exact Finset.mem_image.mpr ⟨x, hxm, by simp [triSubst]⟩⟩
    · by_cases hyx : y = x
      · exact ⟨0, by rw [key_map]; exact Finset.mem_image.mpr ⟨y, hym, by simp [triSubst, hyx]⟩⟩
      · exact ⟨1, by rw [key_map]; exact Finset.mem_image.mpr ⟨y, hym, by simp [triSubst, hyx]⟩⟩
    · by_cases hzx : z = x
      · exact ⟨0, by rw [key_map]; exact Finset.mem_image.mpr ⟨z, hzm, by simp [triSubst, hzx]⟩⟩
      · by_cases hzy : z = y
        · have hyx : y ≠ x := hzy ▸ hzx
          exact ⟨1, by
            rw [key_map]; exact Finset.mem_image.mpr ⟨z, hzm, by simp [triSubst, hzy, hyx]⟩⟩
        · exact ⟨2, by
            rw [key_map]; exact Finset.mem_image.mpr ⟨z, hzm, by simp [triSubst, hzx, hzy]⟩⟩
  have hval : i₁.1 = i₂.1 ∧ j₁.1 = j₂.1 := by
    rcases hnt with ⟨ha0, ha1, ha2⟩ | ⟨hb0, hb1, hb2⟩
    · rcases htag6 i₁.1 j₁.1 a ha ha0 ha1 ha2 with ⟨m, hm⟩
      obtain ⟨p, hp⟩ := exists_pos_eq_of_matchesUnord_mem_key htwd (Or.inl hsol).symm hm
      have h := triSubst_eq_tag6_imp hp
      exact ⟨h.1.symm, h.2.symm⟩
    · rcases htag6 i₂.1 j₂.1 b hb hb0 hb1 hb2 with ⟨m, hm⟩
      obtain ⟨p, hp⟩ := exists_pos_eq_of_matchesUnord_mem_key htwd (Or.inl hsol) hm
      exact triSubst_eq_tag6_imp hp
  exact ⟨Fin.ext hval.1, Fin.ext hval.2, hcase⟩

private theorem tri_keyEq_copy_iff {S : Schema} {q : Query S} {T : Tripath (α := ℕ) q}
    {x y z c₀ c₁ c₂ : ℕ}
    (hx_d : x ∈ key S T.d) (hz_f : z ∈ key S T.f)
    (hx0 : x ∉ key S T.u₀) (hx1 : x ∉ key S T.u₁) (hx2 : x ∉ key S T.u₂)
    (hy0 : y ∉ key S T.u₀) (hy1 : y ∉ key S T.u₁) (hy2 : y ∉ key S T.u₂)
    (hz0 : z ∉ key S T.u₀) (hz1 : z ∉ key S T.u₁) (hz2 : z ∉ key S T.u₂)
    (hcond3 : ∀ a ∈ T.toDatabase, a ≠ T.u₀ → a ≠ T.u₁ → a ≠ T.u₂ →
      x ∈ key S a ∨ y ∈ key S a ∨ z ∈ key S a)
    (hc0 : c₀ ∈ key S T.u₀) (hc0_u : ∀ a ∈ T.toDatabase, a ≠ T.u₀ → c₀ ∉ key S a)
    (hc1 : c₁ ∈ key S T.u₁) (hc1_u : ∀ a ∈ T.toDatabase, a ≠ T.u₁ → c₁ ∉ key S a)
    (hc2 : c₂ ∈ key S T.u₂) (hc2_u : ∀ a ∈ T.toDatabase, a ≠ T.u₂ → c₂ ∉ key S a)
    {k : ℕ} {i₁ i₂ : Fin (k + 2)} {j₁ j₂ : Fin (k + 1)}
    {a b : Fact ℕ S.arity} (ha : a ∈ T.toDatabase) (hb : b ∈ T.toDatabase)
    (hkeq : KeyEq S (triSubst x y z c₀ c₁ c₂ i₁.1 j₁.1 ∘ a)
      (triSubst x y z c₀ c₁ c₂ i₂.1 j₂.1 ∘ b)) :
    KeyEq S a b ∧
      ((a = T.u₀ ∧ b = T.u₀ ∧ i₁.1 + i₁.1 % 2 = i₂.1 + i₂.1 % 2 ∧ j₁ = j₂) ∨
       (a = T.u₁ ∧ b = T.u₁ ∧ i₁.1 / 2 = i₂.1 / 2 ∧ j₁ = j₂) ∨
       (a = T.u₂ ∧ b = T.u₂ ∧ i₁ = i₂) ∨
       (i₁ = i₂ ∧ j₁ = j₂)) := by
  obtain ⟨-, -, hu01, hu02, hu12, hc0x, hc0y, hc0z, hc1x, hc1y, hc1z, hc2x, hc2y, hc2z,
      hc01, hc02, hc12⟩ :=
    tripath_keys_distinct_of_nice T hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
      hc0 hc0_u hc1 hc1_u hc2
  have hproj : KeyEq S a b := by
    funext p
    have hp := congrArg (triProj x y z c₀ c₁ c₂) (congrFun hkeq p)
    simpa [bkey_apply, triProj_triSubst] using hp
  refine ⟨hproj, ?_⟩
  by_cases ha0 : a = T.u₀
  · subst ha0
    have hb0 : b = T.u₀ := by
      by_contra hne; exact hc0_u b hb hne (key_eq_of_keyEq hproj ▸ hc0)
    subst hb0; left; refine ⟨rfl, rfl, ?_⟩
    rcases Finset.mem_image.mp hc0 with ⟨p, -, hp⟩
    simp only [bkey_apply] at hp
    have he := congrFun hkeq p
    simp only [bkey_apply, Function.comp_apply, hp, triSubst, beq_iff_eq,
      hc0x, hc0y, hc0z, ↓reduceIte] at he
    have ht := forkCodec.injective he; simp only [Prod.mk.injEq] at ht
    exact ⟨ht.2.1, Fin.ext ht.2.2.1⟩
  · by_cases ha1 : a = T.u₁
    · subst ha1
      have hb1 : b = T.u₁ := by
        by_contra hne; exact hc1_u b hb hne (key_eq_of_keyEq hproj ▸ hc1)
      subst hb1; right; left; refine ⟨rfl, rfl, ?_⟩
      rcases Finset.mem_image.mp hc1 with ⟨p, -, hp⟩
      simp only [bkey_apply] at hp
      have he := congrFun hkeq p
      simp only [bkey_apply, Function.comp_apply, hp, triSubst, beq_iff_eq,
        hc1x, hc1y, hc1z, hc01.symm, ↓reduceIte] at he
      have ht := forkCodec.injective he; simp only [Prod.mk.injEq] at ht
      exact ⟨ht.2.1, Fin.ext ht.2.2.1⟩
    · by_cases ha2 : a = T.u₂
      · subst ha2
        have hb2 : b = T.u₂ := by
          by_contra hne; exact hc2_u b hb hne (key_eq_of_keyEq hproj ▸ hc2)
        subst hb2; right; right; left; refine ⟨rfl, rfl, ?_⟩
        rcases Finset.mem_image.mp hc2 with ⟨p, -, hp⟩
        simp only [bkey_apply] at hp
        have he := congrFun hkeq p
        simp only [bkey_apply, Function.comp_apply, hp, triSubst, beq_iff_eq,
          hc2x, hc2y, hc2z, hc02.symm, hc12.symm, ↓reduceIte] at he
        have ht := forkCodec.injective he; simp only [Prod.mk.injEq] at ht
        exact Fin.ext ht.2.1
      · right; right; right
        have hval : i₁.1 = i₂.1 ∧ j₁.1 = j₂.1 := by
          rcases hcond3 a ha ha0 ha1 ha2 with hxm | hym | hzm
          · rcases Finset.mem_image.mp hxm with ⟨p, -, hp⟩
            simp only [bkey_apply] at hp
            have he := congrFun hkeq p; simp only [bkey_apply, Function.comp_apply] at he
            have hlhs : triSubst x y z c₀ c₁ c₂ i₁.1 j₁.1
                (a ⟨p.1, Nat.lt_of_lt_of_le p.2 S.keyArity_le⟩) =
                forkCodec (6, i₁.1, j₁.1, 0, 0) := by rw [hp]; simp [triSubst]
            rw [hlhs] at he
            have h := triSubst_eq_tag6_imp he.symm; exact ⟨h.1.symm, h.2.symm⟩
          · rcases Finset.mem_image.mp hym with ⟨p, -, hp⟩
            simp only [bkey_apply] at hp
            have he := congrFun hkeq p; simp only [bkey_apply, Function.comp_apply] at he
            by_cases hyx : y = x
            · have hlhs : triSubst x y z c₀ c₁ c₂ i₁.1 j₁.1
                  (a ⟨p.1, Nat.lt_of_lt_of_le p.2 S.keyArity_le⟩) =
                  forkCodec (6, i₁.1, j₁.1, 0, 0) := by rw [hp]; simp [triSubst, hyx]
              rw [hlhs] at he
              have h := triSubst_eq_tag6_imp he.symm; exact ⟨h.1.symm, h.2.symm⟩
            · have hlhs : triSubst x y z c₀ c₁ c₂ i₁.1 j₁.1
                  (a ⟨p.1, Nat.lt_of_lt_of_le p.2 S.keyArity_le⟩) =
                  forkCodec (6, i₁.1, j₁.1, 1, 0) := by rw [hp]; simp [triSubst, hyx]
              rw [hlhs] at he
              have h := triSubst_eq_tag6_imp he.symm; exact ⟨h.1.symm, h.2.symm⟩
          · rcases Finset.mem_image.mp hzm with ⟨p, -, hp⟩
            simp only [bkey_apply] at hp
            have he := congrFun hkeq p; simp only [bkey_apply, Function.comp_apply] at he
            by_cases hzx : z = x
            · have hlhs : triSubst x y z c₀ c₁ c₂ i₁.1 j₁.1
                  (a ⟨p.1, Nat.lt_of_lt_of_le p.2 S.keyArity_le⟩) =
                  forkCodec (6, i₁.1, j₁.1, 0, 0) := by rw [hp]; simp [triSubst, hzx]
              rw [hlhs] at he
              have h := triSubst_eq_tag6_imp he.symm; exact ⟨h.1.symm, h.2.symm⟩
            · by_cases hzy : z = y
              · have hyx : y ≠ x := hzy ▸ hzx
                have hlhs : triSubst x y z c₀ c₁ c₂ i₁.1 j₁.1
                    (a ⟨p.1, Nat.lt_of_lt_of_le p.2 S.keyArity_le⟩) =
                    forkCodec (6, i₁.1, j₁.1, 1, 0) := by rw [hp]; simp [triSubst, hzy, hyx]
                rw [hlhs] at he
                have h := triSubst_eq_tag6_imp he.symm; exact ⟨h.1.symm, h.2.symm⟩
              · have hlhs : triSubst x y z c₀ c₁ c₂ i₁.1 j₁.1
                    (a ⟨p.1, Nat.lt_of_lt_of_le p.2 S.keyArity_le⟩) =
                    forkCodec (6, i₁.1, j₁.1, 2, 0) := by rw [hp]; simp [triSubst, hzx, hzy]
                rw [hlhs] at he
                have h := triSubst_eq_tag6_imp he.symm; exact ⟨h.1.symm, h.2.symm⟩
        exact ⟨Fin.ext hval.1, Fin.ext hval.2⟩

theorem tri_bkey_u₀_eq {S : Schema} {q : Query S} {T : Tripath (α := ℕ) q}
    {x y z c₀ c₁ c₂ : ℕ}
    (hx0 : x ∉ key S T.u₀) (hy0 : y ∉ key S T.u₀) (hz0 : z ∉ key S T.u₀)
    (hc1_u : ∀ a ∈ T.toDatabase, a ≠ T.u₁ → c₁ ∉ key S a)
    (hc2_u : ∀ a ∈ T.toDatabase, a ≠ T.u₂ → c₂ ∉ key S a)
    (hu01 : T.u₀ ≠ T.u₁) (hu02 : T.u₀ ≠ T.u₂)
    {i₁ i₂ j : ℕ} (hi : i₁ + i₁ % 2 = i₂ + i₂ % 2) :
    KeyEq S (triSubst x y z c₀ c₁ c₂ i₁ j ∘ T.u₀) (triSubst x y z c₀ c₁ c₂ i₂ j ∘ T.u₀) := by
  funext p
  have hm : T.u₀ ⟨p.1, Nat.lt_of_lt_of_le p.2 S.keyArity_le⟩ ∈ key S T.u₀ :=
    Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
  simp only [bkey_apply, Function.comp_apply, triSubst, beq_iff_eq,
    show T.u₀ ⟨p.1, _⟩ ≠ x from fun h => hx0 (h ▸ hm),
    show T.u₀ ⟨p.1, _⟩ ≠ y from fun h => hy0 (h ▸ hm),
    show T.u₀ ⟨p.1, _⟩ ≠ z from fun h => hz0 (h ▸ hm),
    show T.u₀ ⟨p.1, _⟩ ≠ c₁ from fun h => hc1_u T.u₀ T.u₀_mem_toDatabase hu01 (h ▸ hm),
    show T.u₀ ⟨p.1, _⟩ ≠ c₂ from fun h => hc2_u T.u₀ T.u₀_mem_toDatabase hu02 (h ▸ hm),
    ↓reduceIte, hi]

theorem tri_bkey_u₁_eq {S : Schema} {q : Query S} {T : Tripath (α := ℕ) q}
    {x y z c₀ c₁ c₂ : ℕ}
    (hx1 : x ∉ key S T.u₁) (hy1 : y ∉ key S T.u₁) (hz1 : z ∉ key S T.u₁)
    (hc0_u : ∀ a ∈ T.toDatabase, a ≠ T.u₀ → c₀ ∉ key S a)
    (hc2_u : ∀ a ∈ T.toDatabase, a ≠ T.u₂ → c₂ ∉ key S a)
    (hu10 : T.u₁ ≠ T.u₀) (hu12 : T.u₁ ≠ T.u₂)
    {i₁ i₂ j : ℕ} (hi : i₁ / 2 = i₂ / 2) :
    KeyEq S (triSubst x y z c₀ c₁ c₂ i₁ j ∘ T.u₁) (triSubst x y z c₀ c₁ c₂ i₂ j ∘ T.u₁) := by
  funext p
  have hm : T.u₁ ⟨p.1, Nat.lt_of_lt_of_le p.2 S.keyArity_le⟩ ∈ key S T.u₁ :=
    Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
  simp only [bkey_apply, Function.comp_apply, triSubst, beq_iff_eq,
    show T.u₁ ⟨p.1, _⟩ ≠ x from fun h => hx1 (h ▸ hm),
    show T.u₁ ⟨p.1, _⟩ ≠ y from fun h => hy1 (h ▸ hm),
    show T.u₁ ⟨p.1, _⟩ ≠ z from fun h => hz1 (h ▸ hm),
    show T.u₁ ⟨p.1, _⟩ ≠ c₀ from fun h => hc0_u T.u₁ T.u₁_mem_toDatabase hu10 (h ▸ hm),
    show T.u₁ ⟨p.1, _⟩ ≠ c₂ from fun h => hc2_u T.u₁ T.u₁_mem_toDatabase hu12 (h ▸ hm),
    ↓reduceIte, hi]

theorem tri_bkey_u₂_eq {S : Schema} {q : Query S} {T : Tripath (α := ℕ) q}
    {x y z c₀ c₁ c₂ : ℕ}
    (hx2 : x ∉ key S T.u₂) (hy2 : y ∉ key S T.u₂) (hz2 : z ∉ key S T.u₂)
    (hc0_u : ∀ a ∈ T.toDatabase, a ≠ T.u₀ → c₀ ∉ key S a)
    (hc1_u : ∀ a ∈ T.toDatabase, a ≠ T.u₁ → c₁ ∉ key S a)
    (hu20 : T.u₂ ≠ T.u₀) (hu21 : T.u₂ ≠ T.u₁)
    (i j₁ j₂ : ℕ) :
    KeyEq S (triSubst x y z c₀ c₁ c₂ i j₁ ∘ T.u₂) (triSubst x y z c₀ c₁ c₂ i j₂ ∘ T.u₂) := by
  funext p
  have hm : T.u₂ ⟨p.1, Nat.lt_of_lt_of_le p.2 S.keyArity_le⟩ ∈ key S T.u₂ :=
    Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
  simp only [bkey_apply, Function.comp_apply, triSubst, beq_iff_eq,
    show T.u₂ ⟨p.1, _⟩ ≠ x from fun h => hx2 (h ▸ hm),
    show T.u₂ ⟨p.1, _⟩ ≠ y from fun h => hy2 (h ▸ hm),
    show T.u₂ ⟨p.1, _⟩ ≠ z from fun h => hz2 (h ▸ hm),
    show T.u₂ ⟨p.1, _⟩ ≠ c₀ from fun h => hc0_u T.u₂ T.u₂_mem_toDatabase hu20 (h ▸ hm),
    show T.u₂ ⟨p.1, _⟩ ≠ c₁ from fun h => hc1_u T.u₂ T.u₂_mem_toDatabase hu21 (h ▸ hm),
    ↓reduceIte]

/-! ### Soundness (`Certain q (triGridDB ...).toFinset`) -/

theorem triGridDB_certain {S : Schema} {q : Query S}
    {T : Tripath (α := ℕ) q} (htri : T.IsTriangleTripath)
    {x y z c₀ c₁ c₂ : ℕ}
    (hx_d : x ∈ key S T.d) (hz_f : z ∈ key S T.f)
    (hx0 : x ∉ key S T.u₀) (hx1 : x ∉ key S T.u₁) (hx2 : x ∉ key S T.u₂)
    (hy0 : y ∉ key S T.u₀) (hy1 : y ∉ key S T.u₁) (hy2 : y ∉ key S T.u₂)
    (hz0 : z ∉ key S T.u₀) (hz1 : z ∉ key S T.u₁) (hz2 : z ∉ key S T.u₂)
    (hcond3 : ∀ a ∈ T.toDatabase, a ≠ T.u₀ → a ≠ T.u₁ → a ≠ T.u₂ →
      x ∈ key S a ∨ y ∈ key S a ∨ z ∈ key S a)
    (hc0 : c₀ ∈ key S T.u₀) (hc0_u : ∀ a ∈ T.toDatabase, a ≠ T.u₀ → c₀ ∉ key S a)
    (hc1 : c₁ ∈ key S T.u₁) (hc1_u : ∀ a ∈ T.toDatabase, a ≠ T.u₁ → c₁ ∉ key S a)
    (hc2 : c₂ ∈ key S T.u₂) (hc2_u : ∀ a ∈ T.toDatabase, a ≠ T.u₂ → c₂ ∉ key S a)
    (k : ℕ) :
    Certain q (triGridDB T x y z c₀ c₁ c₂ k).toFinset := by
  obtain ⟨-, -, hu01, hu02, hu12, -⟩ := tripath_keys_distinct_of_nice T hx_d hz_f hx0 hx1 hx2
    hy0 hy1 hy2 hz0 hz1 hz2 hc0 hc0_u hc1 hc1_u hc2
  let D := (triGridDB T x y z c₀ c₁ c₂ k).toFinset
  intro r hr
  by_contra hnosol
  have hr_sub := (isRepair_iff.mp hr).1
  have hr_cov := (isRepair_iff.mp hr).2.2
  have hmap_unord : ∀ (σ : ℕ → ℕ) {a b : Fact ℕ S.arity},
      MatchesUnord q a b → MatchesUnord q (σ ∘ a) (σ ∘ b) := fun σ _ _ h =>
    h.elim (fun h => Or.inl (matchesPair_map σ h)) (fun h => Or.inr (matchesPair_map σ h))
  have hnosol_unord : ∀ a ∈ r, ∀ b ∈ r, ¬MatchesUnord q a b := fun a ha b hb hab => by
    rcases hab with h | h
    · exact hnosol ⟨a, ha, b, hb, h⟩
    · exact hnosol ⟨b, hb, a, ha, h⟩
  have hcopy_mem : ∀ (i : Fin (k + 2)) (j : Fin (k + 1)) (a₀ : Fact ℕ S.arity),
      a₀ ∈ T.toDatabase → triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ a₀ ∈ D := by
    intro i j a₀ ha₀
    rw [mem_triGridDB_iff]
    refine ⟨i, j, ?_⟩
    unfold triCellFacts
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨a₀, mem_toDatabase_iff_tripathAllFacts.mp ha₀, rfl⟩))
  have hblock_nt : ∀ (i : Fin (k + 2)) (j : Fin (k + 1)) (a₀ : Fact ℕ S.arity),
      a₀ ∈ T.toDatabase → a₀ ≠ T.u₀ → a₀ ≠ T.u₁ → a₀ ≠ T.u₂ →
      ∀ b ∈ D, KeyEq S b (triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ a₀) →
        ∃ b₀ ∈ T.toDatabase, b = triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ b₀ ∧ KeyEq S b₀ a₀ := by
    intro i j a₀ ha₀ ha0 ha1 ha2 b hbD hkeq
    rcases (mem_triGridDB_iff T x y z c₀ c₁ c₂ k b).mp hbD with ⟨iB, jB, hb_c⟩
    unfold triCellFacts at hb_c; simp only [List.mem_append, List.mem_map] at hb_c
    rcases hb_c with (⟨b₀, hb₀, rfl⟩ | hL) | hR
    · have hb₀_m := mem_toDatabase_iff_tripathAllFacts.mpr hb₀
      obtain ⟨hkeq0, hcase⟩ := tri_keyEq_copy_iff hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
        hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u hb₀_m ha₀ hkeq
      rcases hcase with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨rfl, rfl⟩
      · exact absurd h ha0
      · exact absurd h ha1
      · exact absurd h ha2
      · exact ⟨b₀, hb₀_m, rfl, hkeq0⟩
    · exfalso
      split_ifs at hL with hi0
      · simp only [List.mem_singleton] at hL; subst hL
        have hkeq' := (bkey_dummyFact_eq S _ _ _ _).symm.trans hkeq
        obtain ⟨hkeq0, -⟩ := tri_keyEq_copy_iff hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
          hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u T.u₀_mem_toDatabase ha₀ hkeq'
        exact hc0_u a₀ ha₀ ha0 (key_eq_of_keyEq hkeq0 ▸ hc0)
      · simp at hL
    · exfalso
      split_ifs at hR with hik hev
      · simp only [List.mem_singleton] at hR; subst hR
        have hkeq' := (bkey_dummyFact_eq S _ _ _ _).symm.trans hkeq
        obtain ⟨hkeq0, -⟩ := tri_keyEq_copy_iff hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
          hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u T.u₁_mem_toDatabase ha₀ hkeq'
        exact hc1_u a₀ ha₀ ha1 (key_eq_of_keyEq hkeq0 ▸ hc1)
      · simp only [List.mem_singleton] at hR; subst hR
        have hkeq' := (bkey_dummyFact_eq S _ _ _ _).symm.trans hkeq
        obtain ⟨hkeq0, -⟩ := tri_keyEq_copy_iff hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
          hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u T.u₀_mem_toDatabase ha₀ hkeq'
        exact hc0_u a₀ ha₀ ha0 (key_eq_of_keyEq hkeq0 ▸ hc0)
      · simp at hR
  -- Propagation from terminals to center facts `e, d, f` in a single cell `(i, j)`.
  have hu0_forces_e : ∀ (i : Fin (k + 2)) (j : Fin (k + 1)),
      triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ T.u₀ ∈ r →
      triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ T.e ∈ r := by
    intro i j hu0_r
    let σ := triSubst x y z c₀ c₁ c₂ i.1 j.1
    have hstem : ∀ m (hm : m < T.stem.length), σ ∘ (T.stem[m]'hm).1 ∈ r := by
      intro m
      induction m with
      | zero => intro _; exact hu0_r
      | succ m ih =>
        intro hm1
        have hm0 : m < T.stem.length := by omega
        have hprev : σ ∘ (T.stem[m]'hm0).1 ∈ r := ih hm0
        have ha_m := stem_fst_mem_toDatabase T hm1
        have hnt := nonterminal_of_slot T (slotKey_stem T hm1) (by simp) (by simp) (by simp)
        obtain ⟨b, hb_r, hkeq⟩ := hr_cov (σ ∘ (T.stem[m + 1]'hm1).1) (hcopy_mem i j _ ha_m)
        obtain ⟨b₀, hb₀_m, rfl, hkeq0⟩ :=
          hblock_nt i j _ ha_m hnt.1 hnt.2.1 hnt.2.2 b (hr_sub hb_r) hkeq.symm
        rcases mem_stem_block_of_keyEq T hm1 (by omega) hb₀_m hkeq0 with rfl | rfl
        · exact hb_r
        · exact absurd (hmap_unord σ (T.stem_edges m hm1)) (hnosol_unord _ hprev _ hb_r)
    exact hstem (T.stem.length - 1) (by have := T.stem_len; omega)
  have hu1_forces_d : ∀ (i : Fin (k + 2)) (j : Fin (k + 1)),
      triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ T.u₁ ∈ r →
      triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ T.d ∈ r := by
    intro i j hu1_r
    let σ := triSubst x y z c₀ c₁ c₂ i.1 j.1
    have hleft : ∀ d (hd : d < T.leftBranch.length),
        σ ∘ (T.leftBranch[T.leftBranch.length - 1 - d]'(by omega)).2 ∈ r := by
      intro d
      induction d with
      | zero => intro _; simpa [T.u₁_eq_leftBranch_last] using hu1_r
      | succ d ih =>
        intro hd1
        have hcur : σ ∘ (T.leftBranch[T.leftBranch.length - 1 - d]'(by omega)).2 ∈ r :=
          ih (by omega)
        set idx := T.leftBranch.length - 1 - (d + 1)
        have hidx1 : idx + 1 < T.leftBranch.length := by omega
        have hidx_eq : idx + 1 = T.leftBranch.length - 1 - d := by omega
        have ha_m := left_snd_mem_toDatabase T (by omega : idx < T.leftBranch.length)
        have hnt := nonterminal_of_slot T (slotKey_left T (by omega : idx < T.leftBranch.length))
          (by simp) (by simp; omega) (by simp)
        obtain ⟨b, hb_r, hkeq⟩ :=
          hr_cov (σ ∘ (T.leftBranch[idx]'(by omega)).2) (hcopy_mem i j _ ha_m)
        obtain ⟨b₀, hb₀_m, rfl, hkeq0⟩ :=
          hblock_nt i j _ ha_m hnt.1 hnt.2.1 hnt.2.2 b (hr_sub hb_r) hkeq.symm
        rcases mem_left_block_of_keyEq T hidx1 hb₀_m hkeq0 with rfl | rfl
        · have hedge : MatchesUnord q (T.leftBranch[idx]'(by omega)).1
              (T.leftBranch[T.leftBranch.length - 1 - d]'(by omega)).2 := by
            simpa [hidx_eq] using T.left_edges idx hidx1
          exact absurd (hmap_unord σ hedge) (hnosol_unord _ hb_r _ hcur)
        · exact hb_r
    have h0 := hleft (T.leftBranch.length - 1) (by have := T.left_len; omega)
    have hsub : T.leftBranch.length - 1 - (T.leftBranch.length - 1) = 0 := by omega
    simpa [T.d_eq_leftBranch_zero, hsub] using h0
  have hu2_forces_f : ∀ (i : Fin (k + 2)) (j : Fin (k + 1)),
      triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ T.u₂ ∈ r →
      triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ T.f ∈ r := by
    intro i j hu2_r
    let σ := triSubst x y z c₀ c₁ c₂ i.1 j.1
    have hright : ∀ d (hd : d < T.rightBranch.length),
        σ ∘ (T.rightBranch[T.rightBranch.length - 1 - d]'(by omega)).2 ∈ r := by
      intro d
      induction d with
      | zero => intro _; simpa [T.u₂_eq_rightBranch_last] using hu2_r
      | succ d ih =>
        intro hd1
        have hcur : σ ∘ (T.rightBranch[T.rightBranch.length - 1 - d]'(by omega)).2 ∈ r :=
          ih (by omega)
        set idx := T.rightBranch.length - 1 - (d + 1)
        have hidx1 : idx + 1 < T.rightBranch.length := by omega
        have hidx_eq : idx + 1 = T.rightBranch.length - 1 - d := by omega
        have ha_m := right_snd_mem_toDatabase T (by omega : idx < T.rightBranch.length)
        have hnt := nonterminal_of_slot T (slotKey_right T (by omega : idx < T.rightBranch.length))
          (by simp) (by simp) (by simp; omega)
        obtain ⟨b, hb_r, hkeq⟩ :=
          hr_cov (σ ∘ (T.rightBranch[idx]'(by omega)).2) (hcopy_mem i j _ ha_m)
        obtain ⟨b₀, hb₀_m, rfl, hkeq0⟩ :=
          hblock_nt i j _ ha_m hnt.1 hnt.2.1 hnt.2.2 b (hr_sub hb_r) hkeq.symm
        rcases mem_right_block_of_keyEq T hidx1 hb₀_m hkeq0 with rfl | rfl
        · have hedge : MatchesUnord q (T.rightBranch[idx]'(by omega)).1
              (T.rightBranch[T.rightBranch.length - 1 - d]'(by omega)).2 := by
            simpa [hidx_eq] using T.right_edges idx hidx1
          exact absurd (hmap_unord σ hedge) (hnosol_unord _ hb_r _ hcur)
        · exact hb_r
    have h0 := hright (T.rightBranch.length - 1) (by have := T.right_len; omega)
    have hsub : T.rightBranch.length - 1 - (T.rightBranch.length - 1) = 0 := by omega
    simpa [T.f_eq_rightBranch_zero, hsub] using h0
  -- Single-cell mutual exclusion between `{u₀, u₁, u₂}` (uses triangle edge `q(f, d)`!).
  have hcell_01 : ∀ (i : Fin (k + 2)) (j : Fin (k + 1)),
      triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ T.u₀ ∈ r →
      triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ T.u₁ ∉ r := fun i j h0 h1 =>
    hnosol ⟨_, hu1_forces_d i j h1, _, hu0_forces_e i j h0, matchesPair_map _ T.center_de⟩
  have hcell_02 : ∀ (i : Fin (k + 2)) (j : Fin (k + 1)),
      triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ T.u₀ ∈ r →
      triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ T.u₂ ∉ r := fun i j h0 h2 =>
    hnosol ⟨_, hu0_forces_e i j h0, _, hu2_forces_f i j h2, matchesPair_map _ T.center_ef⟩
  have hcell_12 : ∀ (i : Fin (k + 2)) (j : Fin (k + 1)),
      triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ T.u₁ ∈ r →
      triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ T.u₂ ∉ r := fun i j h1 h2 =>
    hnosol ⟨_, hu2_forces_f i j h2, _, hu1_forces_d i j h1, matchesPair_map _ htri⟩
  -- Shared block between adjacent cells `(i, j)` and `(i + 1, j)`.
  let leftTerm (i : ℕ) : Fact ℕ S.arity := if i % 2 = 0 then T.u₀ else T.u₁
  let rightTerm (i : ℕ) : Fact ℕ S.arity := if i % 2 = 0 then T.u₁ else T.u₀
  have hstep_adj : ∀ (i : ℕ) (hi : i + 1 < k + 2) (j : Fin (k + 1)),
      triSubst x y z c₀ c₁ c₂ i j.1 ∘ rightTerm i ∈ r ∨
      triSubst x y z c₀ c₁ c₂ (i + 1) j.1 ∘ leftTerm (i + 1) ∈ r := by
    intro i hi j
    by_cases hev : i % 2 = 0
    · have hrt : rightTerm i = T.u₁ := by simp [rightTerm, hev]
      have hlt : leftTerm (i + 1) = T.u₁ := by simp [leftTerm, show (i + 1) % 2 ≠ 0 by omega]
      rw [hrt, hlt]
      obtain ⟨b, hb_r, hkeq⟩ := hr_cov (triSubst x y z c₀ c₁ c₂ i j.1 ∘ T.u₁)
        (hcopy_mem ⟨i, by omega⟩ j T.u₁ T.u₁_mem_toDatabase)
      rcases (mem_triGridDB_iff T x y z c₀ c₁ c₂ k b).mp (hr_sub hb_r) with ⟨iB, jB, hb_c⟩
      unfold triCellFacts at hb_c; simp only [List.mem_append, List.mem_map] at hb_c
      rcases hb_c with (⟨b₀, hb₀, rfl⟩ | hL) | hR
      · have hb₀_m := mem_toDatabase_iff_tripathAllFacts.mpr hb₀
        obtain ⟨hkeq0, hcase⟩ := tri_keyEq_copy_iff (i₁ := iB) (i₂ := ⟨i, by omega⟩)
          hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
          hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u hb₀_m T.u₁_mem_toDatabase hkeq.symm
        rcases hcase with ⟨-, h, -⟩ | ⟨rfl, -, hdiv, rfl⟩ | ⟨-, h, -⟩ | ⟨rfl, rfl⟩
        · exact absurd h.symm hu01
        · simp only at hdiv; have hiB : iB.1 = i ∨ iB.1 = i + 1 := by omega
          rcases hiB with h1 | h2
          · left; simpa [h1] using hb_r
          · right; simpa [h2] using hb_r
        · exact absurd h hu12
        · have hb1 : b₀ = T.u₁ := by
            by_contra hne; exact hc1_u b₀ hb₀_m hne (key_eq_of_keyEq hkeq0.symm ▸ hc1)
          subst hb1; left; exact hb_r
      · exfalso
        split_ifs at hL with hi0
        · simp only [List.mem_singleton] at hL; subst hL
          have hkeq' := (bkey_dummyFact_eq S _ _ _ _).symm.trans hkeq.symm
          obtain ⟨hkeq0, -⟩ := tri_keyEq_copy_iff (i₁ := iB) (i₂ := ⟨i, by omega⟩)
            hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
            hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u T.u₀_mem_toDatabase T.u₁_mem_toDatabase hkeq'
          exact hc0_u T.u₁ T.u₁_mem_toDatabase hu01.symm (key_eq_of_keyEq hkeq0 ▸ hc0)
        · simp at hL
      · exfalso
        split_ifs at hR with hik hevk
        · simp only [List.mem_singleton] at hR; subst hR
          have hkeq' := (bkey_dummyFact_eq S _ _ _ _).symm.trans hkeq.symm
          obtain ⟨-, hcase⟩ := tri_keyEq_copy_iff (i₁ := iB) (i₂ := ⟨i, by omega⟩)
            hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
            hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u T.u₁_mem_toDatabase T.u₁_mem_toDatabase hkeq'
          rcases hcase with ⟨-, h, -⟩ | ⟨-, -, hdiv, -⟩ | ⟨-, h, -⟩ | ⟨heq, -⟩
          · exact absurd h.symm hu01
          · simp only at hdiv; omega
          · exact absurd h hu12
          · simp only [Fin.ext_iff] at heq; omega
        · simp only [List.mem_singleton] at hR; subst hR
          have hkeq' := (bkey_dummyFact_eq S _ _ _ _).symm.trans hkeq.symm
          obtain ⟨hkeq0, -⟩ := tri_keyEq_copy_iff (i₁ := iB) (i₂ := ⟨i, by omega⟩)
            hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
            hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u T.u₀_mem_toDatabase T.u₁_mem_toDatabase hkeq'
          exact hc0_u T.u₁ T.u₁_mem_toDatabase hu01.symm (key_eq_of_keyEq hkeq0 ▸ hc0)
        · simp at hR
    · have hrt : rightTerm i = T.u₀ := by simp [rightTerm, hev]
      have hlt : leftTerm (i + 1) = T.u₀ := by simp [leftTerm, show (i + 1) % 2 = 0 by omega]
      rw [hrt, hlt]
      obtain ⟨b, hb_r, hkeq⟩ := hr_cov (triSubst x y z c₀ c₁ c₂ i j.1 ∘ T.u₀)
        (hcopy_mem ⟨i, by omega⟩ j T.u₀ T.u₀_mem_toDatabase)
      rcases (mem_triGridDB_iff T x y z c₀ c₁ c₂ k b).mp (hr_sub hb_r) with ⟨iB, jB, hb_c⟩
      unfold triCellFacts at hb_c; simp only [List.mem_append, List.mem_map] at hb_c
      rcases hb_c with (⟨b₀, hb₀, rfl⟩ | hL) | hR
      · have hb₀_m := mem_toDatabase_iff_tripathAllFacts.mpr hb₀
        obtain ⟨hkeq0, hcase⟩ := tri_keyEq_copy_iff (i₁ := iB) (i₂ := ⟨i, by omega⟩)
          hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
          hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u hb₀_m T.u₀_mem_toDatabase hkeq.symm
        rcases hcase with ⟨rfl, -, hmod, rfl⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨rfl, rfl⟩
        · simp only at hmod; have hiB : iB.1 = i ∨ iB.1 = i + 1 := by omega
          rcases hiB with h1 | h2
          · left; simpa [h1] using hb_r
          · right; simpa [h2] using hb_r
        · exact absurd h hu01
        · exact absurd h hu02
        · have hb0 : b₀ = T.u₀ := by
            by_contra hne; exact hc0_u b₀ hb₀_m hne (key_eq_of_keyEq hkeq0.symm ▸ hc0)
          subst hb0; left; exact hb_r
      · exfalso
        split_ifs at hL with hi0
        · simp only [List.mem_singleton] at hL; subst hL
          have hkeq' := (bkey_dummyFact_eq S _ _ _ _).symm.trans hkeq.symm
          obtain ⟨-, hcase⟩ := tri_keyEq_copy_iff (i₁ := iB) (i₂ := ⟨i, by omega⟩)
            hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
            hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u T.u₀_mem_toDatabase T.u₀_mem_toDatabase hkeq'
          rcases hcase with ⟨-, -, hmod, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨heq, -⟩
          · simp only at hmod; omega
          · exact absurd h hu01
          · exact absurd h hu02
          · simp only [Fin.ext_iff] at heq; omega
        · simp at hL
      · exfalso
        split_ifs at hR with hik hevk
        · simp only [List.mem_singleton] at hR; subst hR
          have hkeq' := (bkey_dummyFact_eq S _ _ _ _).symm.trans hkeq.symm
          obtain ⟨hkeq0, -⟩ := tri_keyEq_copy_iff (i₁ := iB) (i₂ := ⟨i, by omega⟩)
            hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
            hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u T.u₁_mem_toDatabase T.u₀_mem_toDatabase hkeq'
          exact hc1_u T.u₀ T.u₀_mem_toDatabase hu01 (key_eq_of_keyEq hkeq0 ▸ hc1)
        · simp only [List.mem_singleton] at hR; subst hR
          have hkeq' := (bkey_dummyFact_eq S _ _ _ _).symm.trans hkeq.symm
          obtain ⟨-, hcase⟩ := tri_keyEq_copy_iff (i₁ := iB) (i₂ := ⟨i, by omega⟩)
            hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
            hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u T.u₀_mem_toDatabase T.u₀_mem_toDatabase hkeq'
          rcases hcase with ⟨-, -, hmod, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨heq, -⟩
          · simp only at hmod; omega
          · exact absurd h hu01
          · exact absurd h hu02
          · simp only [Fin.ext_iff] at heq; omega
        · simp at hR
  -- Chain mutual exclusion: at most one `i` has `u₂(i, j) ∈ r` per chain `j`.
  have hchain_excl : ∀ (j : Fin (k + 1)) (i₁ i₂ : Fin (k + 2)), i₁.1 < i₂.1 →
      triSubst x y z c₀ c₁ c₂ i₁.1 j.1 ∘ T.u₂ ∈ r →
      triSubst x y z c₀ c₁ c₂ i₂.1 j.1 ∘ T.u₂ ∉ r := by
    intro j i₁ i₂ hlt hu2_1 hu2_2
    have hprop_r : ∀ d, i₁.1 + 1 + d < k + 2 →
        triSubst x y z c₀ c₁ c₂ (i₁.1 + 1 + d) j.1 ∘ leftTerm (i₁.1 + 1 + d) ∈ r := by
      intro d
      induction d with
      | zero =>
        intro hbd
        rcases hstep_adj i₁.1 (by omega) j with hrt | hlt'
        · exfalso
          by_cases hev : i₁.1 % 2 = 0
          · simp only [rightTerm, hev, ↓reduceIte] at hrt
            exact hcell_12 i₁ j hrt hu2_1
          · simp only [rightTerm, hev, ↓reduceIte] at hrt
            exact hcell_02 i₁ j hrt hu2_1
        · simpa using hlt'
      | succ d ih =>
        intro hbd
        have hprev := ih (by omega)
        set m := i₁.1 + 1 + d
        rcases hstep_adj m (by omega) j with hrt | hlt'
        · exfalso
          by_cases hev : m % 2 = 0
          · simp only [leftTerm, hev, ↓reduceIte] at hprev
            simp only [rightTerm, hev, ↓reduceIte] at hrt
            exact hcell_01 ⟨m, by omega⟩ j hprev hrt
          · simp only [leftTerm, hev, ↓reduceIte] at hprev
            simp only [rightTerm, hev, ↓reduceIte] at hrt
            exact hcell_01 ⟨m, by omega⟩ j hrt hprev
        · simpa [m, Nat.add_assoc] using hlt'
    have hfin := hprop_r (i₂.1 - (i₁.1 + 1)) (by omega)
    have hidx : i₁.1 + 1 + (i₂.1 - (i₁.1 + 1)) = i₂.1 := by omega
    rw [hidx] at hfin
    by_cases hev : i₂.1 % 2 = 0
    · simp only [leftTerm, hev, ↓reduceIte] at hfin
      exact hcell_02 i₂ j hfin hu2_2
    · simp only [leftTerm, hev, ↓reduceIte] at hfin
      exact hcell_12 i₂ j hfin hu2_2
  -- Cover `Block_A(i)` for every `i : Fin (k + 2)` and apply pigeonhole!
  have hcovA : ∀ i : Fin (k + 2), ∃ j : Fin (k + 1),
      triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ T.u₂ ∈ r := by
    intro i
    obtain ⟨b, hb_r, hkeq⟩ := hr_cov (triSubst x y z c₀ c₁ c₂ i.1 0 ∘ T.u₂)
      (hcopy_mem i ⟨0, Nat.zero_lt_succ k⟩ T.u₂ T.u₂_mem_toDatabase)
    rcases (mem_triGridDB_iff T x y z c₀ c₁ c₂ k b).mp (hr_sub hb_r) with ⟨iB, jB, hb_c⟩
    unfold triCellFacts at hb_c; simp only [List.mem_append, List.mem_map] at hb_c
    rcases hb_c with (⟨b₀, hb₀, rfl⟩ | hL) | hR
    · have hb₀_m := mem_toDatabase_iff_tripathAllFacts.mpr hb₀
      obtain ⟨hkeq0, hcase⟩ := tri_keyEq_copy_iff (j₂ := ⟨0, Nat.zero_lt_succ k⟩)
        hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
        hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u hb₀_m T.u₂_mem_toDatabase hkeq.symm
      rcases hcase with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨rfl, -, rfl⟩ | ⟨rfl, -⟩
      · exact absurd h.symm hu02
      · exact absurd h.symm hu12
      · exact ⟨jB, hb_r⟩
      · have hb2 : b₀ = T.u₂ := by
          by_contra hne; exact hc2_u b₀ hb₀_m hne (key_eq_of_keyEq hkeq0.symm ▸ hc2)
        subst hb2; exact ⟨jB, hb_r⟩
    · exfalso
      split_ifs at hL with hi0
      · simp only [List.mem_singleton] at hL; subst hL
        have hkeq' := (bkey_dummyFact_eq S _ _ _ _).symm.trans hkeq.symm
        obtain ⟨hkeq0, -⟩ := tri_keyEq_copy_iff (j₂ := ⟨0, Nat.zero_lt_succ k⟩)
          hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
          hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u T.u₀_mem_toDatabase T.u₂_mem_toDatabase hkeq'
        exact hc0_u T.u₂ T.u₂_mem_toDatabase hu02.symm (key_eq_of_keyEq hkeq0 ▸ hc0)
      · simp at hL
    · exfalso
      split_ifs at hR with hik hevk
      · simp only [List.mem_singleton] at hR; subst hR
        have hkeq' := (bkey_dummyFact_eq S _ _ _ _).symm.trans hkeq.symm
        obtain ⟨hkeq0, -⟩ := tri_keyEq_copy_iff (j₂ := ⟨0, Nat.zero_lt_succ k⟩)
          hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
          hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u T.u₁_mem_toDatabase T.u₂_mem_toDatabase hkeq'
        exact hc1_u T.u₂ T.u₂_mem_toDatabase hu12.symm (key_eq_of_keyEq hkeq0 ▸ hc1)
      · simp only [List.mem_singleton] at hR; subst hR
        have hkeq' := (bkey_dummyFact_eq S _ _ _ _).symm.trans hkeq.symm
        obtain ⟨hkeq0, -⟩ := tri_keyEq_copy_iff (j₂ := ⟨0, Nat.zero_lt_succ k⟩)
          hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
          hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u T.u₀_mem_toDatabase T.u₂_mem_toDatabase hkeq'
        exact hc0_u T.u₂ T.u₂_mem_toDatabase hu02.symm (key_eq_of_keyEq hkeq0 ▸ hc0)
      · simp at hR
  let g : Fin (k + 2) → Fin (k + 1) := fun i => (hcovA i).choose
  have hlt_card : Fintype.card (Fin (k + 1)) < Fintype.card (Fin (k + 2)) := by simp
  obtain ⟨i₁, i₂, hne, hgeq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt_card
  have h1 : triSubst x y z c₀ c₁ c₂ i₁.1 (g i₁).1 ∘ T.u₂ ∈ r := (hcovA i₁).choose_spec
  have h2 : triSubst x y z c₀ c₁ c₂ i₂.1 (g i₂).1 ∘ T.u₂ ∈ r := (hcovA i₂).choose_spec
  rw [← hgeq] at h2
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hchain_excl (g i₁) i₁ i₂ hlt h1 h2
  · exact hchain_excl (g i₁) i₂ i₁ hgt h2 h1


end Papers.arxiv_2309_12059
