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

public import Papers.arxiv_2309_12059.TripathVarNice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Nodup

/-!
# Universal three-edge zig-zag splice gadgets

This module defines the syntactic predicates `SAL` and `SAR` together with the single-edge 3-edge
zig-zag splice gadget (`DirSplice` and `EdgeSplice`) and its internal/cross-edge solution exclusion
lemmas, used by `TripathSplice` to prove `SolutionNice` for spliced tripaths.

## Main definitions

* `SAL`, `SAR`: syntactic non-key sharing conditions (`SAL q` iff every non-key `atomA` position
  has `atomB` outside `vars atomA`; `SAR q` is the symmetric condition for `q.swap`).
* `SpliceTag`, `SpliceDom`: fresh tag domain for edge splices.
* `DirSplice`, `EdgeSplice`: directed and undirected 3-edge zig-zag splice gadgets.
* `spliceStemList`, `spliceBranchList`: list-level spliced stem and branch builders.

## Main results

* `not_sal_and_sar`: no `TwoWayDet` query satisfies both `SAL q` and `SAR q`.
* `dirSplice_internal_solutions`: complete classification of solutions inside a single `DirSplice`.
* `not_matchesPair_typeA_orig`, `not_matchesPair_orig_typeB`, `not_matchesPair_freshF_orig`,
  `not_matchesPair_nonA_typeA_of_not_sal`, `not_matchesPair_typeB_nonB_of_not_sar`: cross-edge
  solution exclusion lemmas.
-/

public section

namespace Papers.arxiv_2309_12059

/-! ### `SAL` and `SAR` syntactic predicates -/

/-- `SAL q`: every non-key position `j` of `q.atomA` has `q.atomB j ∉ vars q.atomA`. -/
@[expose] def SAL {S : Schema} (q : Query S) : Prop :=
  ∀ j : Fin S.arity, q.atomA j ∉ key S q.atomA → q.atomB j ∉ vars q.atomA

/-- `SAR q`: symmetric condition for `q.swap`. -/
@[expose] def SAR {S : Schema} (q : Query S) : Prop :=
  ∀ j : Fin S.arity, q.atomB j ∉ key S q.atomB → q.atomA j ∉ vars q.atomB

theorem sar_iff_sal_swap {S : Schema} (q : Query S) : SAR q ↔ SAL q.swap := Iff.rfl

theorem sal_iff_sar_swap {S : Schema} (q : Query S) : SAL q ↔ SAR q.swap := Iff.rfl

/-- No `TwoWayDet` query satisfies both `SAL q` and `SAR q`. -/
theorem not_sal_and_sar {S : Schema} {q : Query S} (htwd : TwoWayDet q) :
    ¬(SAL q ∧ SAR q) := by
  rintro ⟨hsal, hsar⟩
  obtain ⟨v, hvA, hvB⟩ := exists_keyA_not_keyB htwd
  have hv_vB : v ∈ vars q.atomB := htwd.2.2.1 hvA
  rcases Finset.mem_image.mp hv_vB with ⟨j, -, hj⟩
  have hAj_not_vB : q.atomA j ∉ vars q.atomB := hsar j (hj.symm ▸ hvB)
  have hAj_not_kA : q.atomA j ∉ key S q.atomA := fun hk => hAj_not_vB (htwd.2.2.1 hk)
  have hBj_not_vA : q.atomB j ∉ vars q.atomA := hsal j hAj_not_kA
  have hv_vA : v ∈ vars q.atomA := by
    rcases Finset.mem_image.mp hvA with ⟨i, -, rfl⟩
    exact Finset.mem_image.mpr
      ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩, Finset.mem_univ _, rfl⟩
  exact hBj_not_vA (hj.symm ▸ hv_vA)

/-! ### Domain tags and single-edge 3-edge zig-zag splice -/

/-- Fresh tag domain for the universal 3-edge zig-zag splice:
- `Sum.inl x`: original domain values;
- `Sum.inr (eid, sub, v)`: fresh variable `v` at edge id `eid` (`0` = stem, `1` = left, `2` = right,
  `3` = fresh `f` non-`vars(A)` vars) and sub-tag `sub ∈ Fin 3`. -/
abbrev SpliceTag := (Fin 4 × ℕ) × Fin 3 × ℕ

/-- Extended domain `α ⊕ SpliceTag` used by the universal 3-edge zig-zag splice. -/
abbrev SpliceDom (α : Type*) := α ⊕ SpliceTag

/-- One directed 3-edge zig-zag splice for an edge `q(u, v)` with identifier `eid`. -/
structure DirSplice {α : Type*} {S : Schema} (q : Query S) (eid : Fin 4 × ℕ) where
  /-- Left endpoint fact carrying `key(u)`. -/
  u' : Fact (SpliceDom α) S.arity
  /-- First middle block partner matched from `u'`. -/
  m₁b : Fact (SpliceDom α) S.arity
  /-- First middle block partner matched into `m₂b`. -/
  m₁a : Fact (SpliceDom α) S.arity
  /-- Second middle block partner matched from `m₁a`. -/
  m₂b : Fact (SpliceDom α) S.arity
  /-- Second middle block partner matched into `v'`. -/
  m₂a : Fact (SpliceDom α) S.arity
  /-- Right endpoint fact carrying `key(v)`. -/
  v' : Fact (SpliceDom α) S.arity
  key_u' : ∀ i : Fin S.keyArity, ∃ x : α, bkey S u' i = Sum.inl x
  key_v' : ∀ i : Fin S.keyArity, ∃ x : α, bkey S v' i = Sum.inl x
  m₁_key : KeyEq S m₁a m₁b
  m₁_ne : m₁a ≠ m₁b
  m₂_key : KeyEq S m₂a m₂b
  m₂_ne : m₂a ≠ m₂b
  e1 : MatchesPair q u' m₁b
  e2 : MatchesPair q m₂b m₁a
  e3 : MatchesPair q m₂a v'
  /-- `u'` uses `Sum.inl` on `key(A)` and `Sum.inr (eid, 0, w)` on `w ∉ key(A)`. -/
  u'_spec : ∀ j : Fin S.arity,
    (q.atomA j ∈ key S q.atomA → ∃ x : α, u' j = Sum.inl x) ∧
    (q.atomA j ∉ key S q.atomA → u' j = Sum.inr (eid, 0, q.atomA j))
  /-- `m₁b` uses `Sum.inl` on `key(A)` and `Sum.inr (eid, 0, w)` outside `key(A)`. -/
  m₁b_spec : ∀ j : Fin S.arity,
    (q.atomB j ∈ key S q.atomA → ∃ x : α, m₁b j = Sum.inl x) ∧
    (q.atomB j ∉ key S q.atomA → m₁b j = Sum.inr (eid, 0, q.atomB j))
  /-- `m₁a` uses `Sum.inl` on `key(A) ∩ key(B)`, tag `0` on `key(B) \ key(A)`, tag `1` outside
  `key(B)`. -/
  m₁a_spec : ∀ j : Fin S.arity,
    (q.atomB j ∈ key S q.atomA ∧ q.atomB j ∈ key S q.atomB → ∃ x : α, m₁a j = Sum.inl x) ∧
    (q.atomB j ∉ key S q.atomA ∧ q.atomB j ∈ key S q.atomB →
      m₁a j = Sum.inr (eid, 0, q.atomB j)) ∧
    (q.atomB j ∉ key S q.atomB → m₁a j = Sum.inr (eid, 1, q.atomB j))
  /-- `m₂b` uses `Sum.inl` on `key(A) ∩ key(B)`, tag `0` on `key(B) \ key(A)`, tag `1` outside
  `key(B)`. -/
  m₂b_spec : ∀ j : Fin S.arity,
    (q.atomA j ∈ key S q.atomA ∧ q.atomA j ∈ key S q.atomB → ∃ x : α, m₂b j = Sum.inl x) ∧
    (q.atomA j ∉ key S q.atomA ∧ q.atomA j ∈ key S q.atomB →
      m₂b j = Sum.inr (eid, 0, q.atomA j)) ∧
    (q.atomA j ∉ key S q.atomB → m₂b j = Sum.inr (eid, 1, q.atomA j))
  /-- `m₂a` uses `Sum.inl` on `key(B)`, tag `1` on `key(A) \ key(B)`, tag `2` outside
  `key(A) ∪ key(B)`. -/
  m₂a_spec : ∀ j : Fin S.arity,
    (q.atomA j ∈ key S q.atomB → ∃ x : α, m₂a j = Sum.inl x) ∧
    (q.atomA j ∈ key S q.atomA ∧ q.atomA j ∉ key S q.atomB →
      m₂a j = Sum.inr (eid, 1, q.atomA j)) ∧
    (q.atomA j ∉ key S q.atomA ∧ q.atomA j ∉ key S q.atomB →
      m₂a j = Sum.inr (eid, 2, q.atomA j))
  /-- `v'` uses `Sum.inl` on `key(B)`, tag `1` on `key(A) \ key(B)`, tag `2` outside
  `key(A) ∪ key(B)`. -/
  v'_spec : ∀ j : Fin S.arity,
    (q.atomB j ∈ key S q.atomB → ∃ x : α, v' j = Sum.inl x) ∧
    (q.atomB j ∈ key S q.atomA ∧ q.atomB j ∉ key S q.atomB →
      v' j = Sum.inr (eid, 1, q.atomB j)) ∧
    (q.atomB j ∉ key S q.atomA ∧ q.atomB j ∉ key S q.atomB →
      v' j = Sum.inr (eid, 2, q.atomB j))

/-- Build a directed 3-edge splice from `MatchesPair q u v`. -/
noncomputable def mkDirSplice {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (eid : Fin 4 × ℕ) {u v : Fact α S.arity} (huv : MatchesPair q u v) :
    { ds : DirSplice (α := α) q eid //
      bkey S ds.u' = Sum.inl ∘ bkey S u ∧ bkey S ds.v' = Sum.inl ∘ bkey S v } := by
  classical
  let μ := huv.choose
  have hμA : ∀ i, μ (q.atomA i) = u i := huv.choose_spec.1
  have hμB : ∀ i, μ (q.atomB i) = v i := huv.choose_spec.2
  let μ₁ : ℕ → SpliceDom α := fun w =>
    if w ∈ key S q.atomA then Sum.inl (μ w) else Sum.inr (eid, 0, w)
  let μ₂ : ℕ → SpliceDom α := fun w =>
    if w ∈ key S q.atomB then μ₁ w else Sum.inr (eid, 1, w)
  let μ₃ : ℕ → SpliceDom α := fun w =>
    if w ∈ key S q.atomA then μ₂ w
    else if w ∈ key S q.atomB then Sum.inl (μ w)
    else Sum.inr (eid, 2, w)
  let u' : Fact (SpliceDom α) S.arity := μ₁ ∘ q.atomA
  let m₁b : Fact (SpliceDom α) S.arity := μ₁ ∘ q.atomB
  let m₁a : Fact (SpliceDom α) S.arity := μ₂ ∘ q.atomB
  let m₂b : Fact (SpliceDom α) S.arity := μ₂ ∘ q.atomA
  let m₂a : Fact (SpliceDom α) S.arity := μ₃ ∘ q.atomA
  let v' : Fact (SpliceDom α) S.arity := μ₃ ∘ q.atomB
  have hku' : bkey S u' = Sum.inl ∘ bkey S u := by
    funext i
    have hi : q.atomA ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ ∈ key S q.atomA :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simp only [bkey_apply, u', Function.comp_apply, μ₁, hi, ↓reduceIte, hμA]
  have hkv' : bkey S v' = Sum.inl ∘ bkey S v := by
    funext i
    have hi : q.atomB ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ ∈ key S q.atomB :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simp only [bkey_apply, v', Function.comp_apply, μ₃, μ₂, μ₁, hi, ↓reduceIte]
    split_ifs <;> simp [hμB]
  have hm₁_key : KeyEq S m₁a m₁b := by
    funext i
    have hi : q.atomB ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ ∈ key S q.atomB :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simp only [bkey_apply, m₁a, m₁b, Function.comp_apply, μ₂, hi, ↓reduceIte]
  have hm₁_ne : m₁a ≠ m₁b := by
    intro heq
    obtain ⟨v₀, hv₀A, hv₀B⟩ := exists_keyA_not_keyB htwd
    rcases Finset.mem_image.mp (htwd.2.2.1 hv₀A) with ⟨j, -, hj⟩
    have h0 := congrFun heq j
    simp only [m₁a, m₁b, Function.comp_apply, hj, μ₂, μ₁, hv₀A, hv₀B, ↓reduceIte] at h0
    cases h0
  have hm₂_key : KeyEq S m₂a m₂b := by
    funext i
    have hi : q.atomA ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ ∈ key S q.atomA :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simp only [bkey_apply, m₂a, m₂b, Function.comp_apply, μ₃, hi, ↓reduceIte]
  have hm₂_ne : m₂a ≠ m₂b := by
    intro heq
    obtain ⟨w₀, hw₀B, hw₀A⟩ := exists_keyB_not_keyA htwd
    rcases Finset.mem_image.mp (htwd.2.2.2 hw₀B) with ⟨j, -, hj⟩
    have h0 := congrFun heq j
    simp only [m₂a, m₂b, Function.comp_apply, hj, μ₃, μ₂, μ₁, hw₀A, hw₀B, ↓reduceIte] at h0
    cases h0
  refine ⟨{
    u' := u', m₁b := m₁b, m₁a := m₁a, m₂b := m₂b, m₂a := m₂a, v' := v'
    key_u' := fun i => ⟨bkey S u i, congrFun hku' i⟩
    key_v' := fun i => ⟨bkey S v i, congrFun hkv' i⟩
    m₁_key := hm₁_key, m₁_ne := hm₁_ne, m₂_key := hm₂_key, m₂_ne := hm₂_ne
    e1 := ⟨μ₁, fun _ => rfl, fun _ => rfl⟩
    e2 := ⟨μ₂, fun _ => rfl, fun _ => rfl⟩
    e3 := ⟨μ₃, fun _ => rfl, fun _ => rfl⟩
    u'_spec := fun j => ⟨fun h => ⟨μ (q.atomA j), by simp [u', μ₁, h]⟩,
      fun h => by simp [u', μ₁, h]⟩
    m₁b_spec := fun j => ⟨fun h => ⟨μ (q.atomB j), by simp [m₁b, μ₁, h]⟩,
      fun h => by simp [m₁b, μ₁, h]⟩
    m₁a_spec := fun j =>
      ⟨fun ⟨hA, hB⟩ => ⟨μ (q.atomB j), by simp [m₁a, μ₂, μ₁, hA, hB]⟩,
       fun ⟨hA, hB⟩ => by simp [m₁a, μ₂, μ₁, hA, hB],
       fun hB => by simp [m₁a, μ₂, hB]⟩
    m₂b_spec := fun j =>
      ⟨fun ⟨hA, hB⟩ => ⟨μ (q.atomA j), by simp [m₂b, μ₂, μ₁, hA, hB]⟩,
       fun ⟨hA, hB⟩ => by simp [m₂b, μ₂, μ₁, hA, hB],
       fun hB => by simp [m₂b, μ₂, hB]⟩
    m₂a_spec := fun j =>
      ⟨fun hB => ⟨μ (q.atomA j), by
        simp only [m₂a, Function.comp_apply, μ₃, μ₂, μ₁, hB, ↓reduceIte]
        split_ifs <;> rfl⟩,
       fun ⟨hA, hB⟩ => by simp [m₂a, μ₃, μ₂, hA, hB],
       fun ⟨hA, hB⟩ => by simp [m₂a, μ₃, hA, hB]⟩
    v'_spec := fun j =>
      ⟨fun hB => ⟨μ (q.atomB j), by
        simp only [v', Function.comp_apply, μ₃, μ₂, μ₁, hB, ↓reduceIte]
        split_ifs <;> rfl⟩,
       fun ⟨hA, hB⟩ => by simp [v', μ₃, μ₂, hA, hB],
       fun ⟨hA, hB⟩ => by simp [v', μ₃, hA, hB]⟩
  }, hku', hkv'⟩

/-! ### Tag-disjointness and extra-solution exclusion lemmas for `DirSplice` -/

/-- A fact has an original (`Sum.inl`) key if every key coordinate is `Sum.inl _`. -/
@[expose] def HasOrigKey {α : Type*} {S : Schema} (a : Fact (SpliceDom α) S.arity) : Prop :=
  ∀ i : Fin S.keyArity, ∃ x : α, bkey S a i = Sum.inl x

/-- A fact has no tags from `eid` if no coordinate has `Sum.inr (eid, _, _)`. -/
@[expose] def AvoidsEid {α : Type*} {S : Schema} (eid : Fin 4 × ℕ)
    (a : Fact (SpliceDom α) S.arity) : Prop :=
  ∀ j : Fin S.arity, ∀ sub : Fin 3, ∀ w : ℕ, a j ≠ Sum.inr (eid, sub, w)

/-- A fact has no sub-tag `sub` from `eid`. -/
@[expose] def AvoidsSub {α : Type*} {S : Schema} (eid : Fin 4 × ℕ) (sub : Fin 3)
    (a : Fact (SpliceDom α) S.arity) : Prop :=
  ∀ j : Fin S.arity, ∀ w : ℕ, a j ≠ Sum.inr (eid, sub, w)

theorem dirSplice_m₁_has_tag0_in_key {α : Type*} [DecidableEq α] {S : Schema}
    {q : Query S} (htwd : TwoWayDet q) {eid : Fin 4 × ℕ} (ds : DirSplice (α := α) q eid) :
    ∃ w₀ : ℕ, Sum.inr (eid, 0, w₀) ∈ key S ds.m₁b ∧ Sum.inr (eid, 0, w₀) ∈ key S ds.m₁a := by
  obtain ⟨w₀, hw₀B, hw₀A⟩ := exists_keyB_not_keyA htwd
  rcases Finset.mem_image.mp hw₀B with ⟨i, -, hi⟩
  simp only [bkey_apply] at hi
  refine ⟨w₀, ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
    simpa [bkey_apply, hi] using (ds.m₁b_spec ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩).2
      (hi.symm ▸ hw₀A)
  · rw [key_eq_of_keyEq ds.m₁_key]
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
    simpa [bkey_apply, hi] using (ds.m₁b_spec ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩).2
      (hi.symm ▸ hw₀A)

theorem dirSplice_m₂_has_tag1_in_key {α : Type*} [DecidableEq α] {S : Schema}
    {q : Query S} (htwd : TwoWayDet q) {eid : Fin 4 × ℕ} (ds : DirSplice (α := α) q eid) :
    ∃ v₀ : ℕ, Sum.inr (eid, 1, v₀) ∈ key S ds.m₂b ∧ Sum.inr (eid, 1, v₀) ∈ key S ds.m₂a := by
  obtain ⟨v₀, hv₀A, hv₀B⟩ := exists_keyA_not_keyB htwd
  rcases Finset.mem_image.mp hv₀A with ⟨i, -, hi⟩
  simp only [bkey_apply] at hi
  refine ⟨v₀, ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
    simpa [bkey_apply, hi] using (ds.m₂b_spec ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩).2.2
      (hi.symm ▸ hv₀B)
  · rw [key_eq_of_keyEq ds.m₂_key]
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
    simpa [bkey_apply, hi] using (ds.m₂b_spec ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩).2.2
      (hi.symm ▸ hv₀B)

theorem dirSplice_mid_not_avoidsEid {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {eid : Fin 4 × ℕ} (ds : DirSplice (α := α) q eid) :
    ¬AvoidsEid eid ds.m₁b ∧ ¬AvoidsEid eid ds.m₁a ∧
    ¬AvoidsEid eid ds.m₂b ∧ ¬AvoidsEid eid ds.m₂a := by
  classical
  obtain ⟨w₀, hm1b, hm1a⟩ := dirSplice_m₁_has_tag0_in_key htwd ds
  obtain ⟨v₀, hm2b, hm2a⟩ := dirSplice_m₂_has_tag1_in_key htwd ds
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases Finset.mem_image.mp hm1b with ⟨i, -, hi⟩; exact h _ 0 w₀ hi
  · rcases Finset.mem_image.mp hm1a with ⟨i, -, hi⟩; exact h _ 0 w₀ hi
  · rcases Finset.mem_image.mp hm2b with ⟨i, -, hi⟩; exact h _ 1 v₀ hi
  · rcases Finset.mem_image.mp hm2a with ⟨i, -, hi⟩; exact h _ 1 v₀ hi

theorem dirSplice_m₁_not_origKey {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {eid : Fin 4 × ℕ} (ds : DirSplice (α := α) q eid)
    {a : Fact (SpliceDom α) S.arity} (ha : HasOrigKey a) :
    ¬KeyEq S ds.m₁b a ∧ ¬KeyEq S ds.m₁a a := by
  classical
  obtain ⟨w₀, hm1b, _⟩ := dirSplice_m₁_has_tag0_in_key htwd ds
  have hne : ¬KeyEq S ds.m₁b a := by
    intro hkeq
    rw [key_eq_of_keyEq hkeq] at hm1b
    rcases Finset.mem_image.mp hm1b with ⟨i, -, hi⟩
    rcases ha i with ⟨x, hx⟩
    rw [hx] at hi
    cases hi
  exact ⟨hne, fun h => hne (ds.m₁_key.symm.trans h)⟩

theorem dirSplice_m₂_not_origKey {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {eid : Fin 4 × ℕ} (ds : DirSplice (α := α) q eid)
    {a : Fact (SpliceDom α) S.arity} (ha : HasOrigKey a) :
    ¬KeyEq S ds.m₂b a ∧ ¬KeyEq S ds.m₂a a := by
  classical
  obtain ⟨v₀, hm2b, _⟩ := dirSplice_m₂_has_tag1_in_key htwd ds
  have hne : ¬KeyEq S ds.m₂b a := by
    intro hkeq
    rw [key_eq_of_keyEq hkeq] at hm2b
    rcases Finset.mem_image.mp hm2b with ⟨i, -, hi⟩
    rcases ha i with ⟨x, hx⟩
    rw [hx] at hi
    cases hi
  exact ⟨hne, fun h => hne (ds.m₂_key.symm.trans h)⟩

theorem dirSplice_m₁_not_keyEq_m₂ {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {eid : Fin 4 × ℕ} (ds : DirSplice (α := α) q eid) :
    ¬KeyEq S ds.m₁b ds.m₂b := by
  classical
  obtain ⟨v₀, hm2b, _⟩ := dirSplice_m₂_has_tag1_in_key htwd ds
  intro hkeq
  rw [← key_eq_of_keyEq hkeq] at hm2b
  rcases Finset.mem_image.mp hm2b with ⟨i, -, hi⟩
  by_cases hA : q.atomB ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ ∈ key S q.atomA
  · rcases (ds.m₁b_spec _).1 hA with ⟨x, hx⟩
    simp only [bkey_apply] at hi
    rw [hx] at hi
    cases hi
  · have h0 := (ds.m₁b_spec ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩).2 hA
    simp only [bkey_apply] at hi
    rw [h0] at hi
    cases hi

theorem dirSplice_diff_eid_keys {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {e₁ e₂ : Fin 4 × ℕ} (hne : e₁ ≠ e₂)
    (ds₁ : DirSplice (α := α) q e₁) (ds₂ : DirSplice (α := α) q e₂) :
    ¬KeyEq S ds₁.m₁b ds₂.m₁b ∧ ¬KeyEq S ds₁.m₁b ds₂.m₂b ∧
    ¬KeyEq S ds₁.m₂b ds₂.m₁b ∧ ¬KeyEq S ds₁.m₂b ds₂.m₂b := by
  classical
  have hm_only : ∀ {eid : Fin 4 × ℕ} (ds : DirSplice (α := α) q eid) (i : Fin S.keyArity),
      (∃ x : α, bkey S ds.m₁b i = Sum.inl x) ∨
        (∃ sub w, bkey S ds.m₁b i = Sum.inr (eid, sub, w)) := by
    intro eid ds i
    by_cases hA : q.atomB ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ ∈ key S q.atomA
    · exact Or.inl ((ds.m₁b_spec _).1 hA)
    · exact Or.inr ⟨0, _, (ds.m₁b_spec _).2 hA⟩
  have hm2_only : ∀ {eid : Fin 4 × ℕ} (ds : DirSplice (α := α) q eid) (i : Fin S.keyArity),
      (∃ x : α, bkey S ds.m₂b i = Sum.inl x) ∨
        (∃ sub w, bkey S ds.m₂b i = Sum.inr (eid, sub, w)) := by
    intro eid ds i
    by_cases hB : q.atomA ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ ∈ key S q.atomB
    · by_cases hA : q.atomA ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ ∈ key S q.atomA
      · exact Or.inl ((ds.m₂b_spec _).1 ⟨hA, hB⟩)
      · exact Or.inr ⟨0, _, (ds.m₂b_spec _).2.1 ⟨hA, hB⟩⟩
    · exact Or.inr ⟨1, _, (ds.m₂b_spec _).2.2 hB⟩
  obtain ⟨w₀, hw1, _⟩ := dirSplice_m₁_has_tag0_in_key htwd ds₁
  obtain ⟨v₀, hv1, _⟩ := dirSplice_m₂_has_tag1_in_key htwd ds₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hk; rw [key_eq_of_keyEq hk] at hw1
    rcases Finset.mem_image.mp hw1 with ⟨i, -, hi⟩
    rcases hm_only ds₂ i with ⟨x, hx⟩ | ⟨sub, w, hx⟩ <;> rw [hx] at hi
    · cases hi
    · exact hne (Prod.mk.inj (Sum.inr.inj hi)).1.symm
  · intro hk; rw [key_eq_of_keyEq hk] at hw1
    rcases Finset.mem_image.mp hw1 with ⟨i, -, hi⟩
    rcases hm2_only ds₂ i with ⟨x, hx⟩ | ⟨sub, w, hx⟩ <;> rw [hx] at hi
    · cases hi
    · exact hne (Prod.mk.inj (Sum.inr.inj hi)).1.symm
  · intro hk; rw [key_eq_of_keyEq hk] at hv1
    rcases Finset.mem_image.mp hv1 with ⟨i, -, hi⟩
    rcases hm_only ds₂ i with ⟨x, hx⟩ | ⟨sub, w, hx⟩ <;> rw [hx] at hi
    · cases hi
    · exact hne (Prod.mk.inj (Sum.inr.inj hi)).1.symm
  · intro hk; rw [key_eq_of_keyEq hk] at hv1
    rcases Finset.mem_image.mp hv1 with ⟨i, -, hi⟩
    rcases hm2_only ds₂ i with ⟨x, hx⟩ | ⟨sub, w, hx⟩ <;> rw [hx] at hi
    · cases hi
    · exact hne (Prod.mk.inj (Sum.inr.inj hi)).1.symm

theorem dirSplice_u'_avoids12 {α : Type*} {S : Schema} {q : Query S} {eid : Fin 4 × ℕ}
    (ds : DirSplice (α := α) q eid) :
    AvoidsSub eid 1 ds.u' ∧ AvoidsSub eid 2 ds.u' := by
  refine ⟨fun j w h => ?_, fun j w h => ?_⟩ <;>
  · by_cases hA : q.atomA j ∈ key S q.atomA
    · rcases (ds.u'_spec j).1 hA with ⟨x, hx⟩; rw [hx] at h; cases h
    · rw [(ds.u'_spec j).2 hA] at h; cases h

theorem dirSplice_m₁b_avoids12 {α : Type*} {S : Schema} {q : Query S} {eid : Fin 4 × ℕ}
    (ds : DirSplice (α := α) q eid) :
    AvoidsSub eid 1 ds.m₁b ∧ AvoidsSub eid 2 ds.m₁b := by
  refine ⟨fun j w h => ?_, fun j w h => ?_⟩ <;>
  · by_cases hA : q.atomB j ∈ key S q.atomA
    · rcases (ds.m₁b_spec j).1 hA with ⟨x, hx⟩; rw [hx] at h; cases h
    · rw [(ds.m₁b_spec j).2 hA] at h; cases h

theorem dirSplice_m₂a_avoids0 {α : Type*} {S : Schema} {q : Query S} {eid : Fin 4 × ℕ}
    (ds : DirSplice (α := α) q eid) : AvoidsSub eid 0 ds.m₂a := by
  intro j w h
  by_cases hB : q.atomA j ∈ key S q.atomB
  · rcases (ds.m₂a_spec j).1 hB with ⟨x, hx⟩; rw [hx] at h; cases h
  · by_cases hA : q.atomA j ∈ key S q.atomA
    · rw [(ds.m₂a_spec j).2.1 ⟨hA, hB⟩] at h; cases h
    · rw [(ds.m₂a_spec j).2.2 ⟨hA, hB⟩] at h; cases h

theorem dirSplice_v'_avoids0 {α : Type*} {S : Schema} {q : Query S} {eid : Fin 4 × ℕ}
    (ds : DirSplice (α := α) q eid) : AvoidsSub eid 0 ds.v' := by
  intro j w h
  by_cases hB : q.atomB j ∈ key S q.atomB
  · rcases (ds.v'_spec j).1 hB with ⟨x, hx⟩; rw [hx] at h; cases h
  · by_cases hA : q.atomB j ∈ key S q.atomA
    · rw [(ds.v'_spec j).2.1 ⟨hA, hB⟩] at h; cases h
    · rw [(ds.v'_spec j).2.2 ⟨hA, hB⟩] at h; cases h

theorem dirSplice_u'_ne_of_avoids0 {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {eid : Fin 4 × ℕ} (ds : DirSplice (α := α) q eid)
    {x : Fact (SpliceDom α) S.arity} (hx : AvoidsSub eid 0 x) : ds.u' ≠ x := by
  intro heq
  obtain ⟨w₀, hw₀B, hw₀A⟩ := exists_keyB_not_keyA htwd
  rcases Finset.mem_image.mp (htwd.2.2.2 hw₀B) with ⟨j, -, hj⟩
  have h0 := (ds.u'_spec j).2 (hj.symm ▸ hw₀A)
  exact hx j w₀ (heq ▸ (hj ▸ h0))

theorem dirSplice_v'_ne_of_avoids1 {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {eid : Fin 4 × ℕ} (ds : DirSplice (α := α) q eid)
    {x : Fact (SpliceDom α) S.arity} (hx : AvoidsSub eid 1 x) : ds.v' ≠ x := by
  intro heq
  obtain ⟨v₀, hv₀A, hv₀B⟩ := exists_keyA_not_keyB htwd
  rcases Finset.mem_image.mp (htwd.2.2.1 hv₀A) with ⟨j, -, hj⟩
  have h0 := (ds.v'_spec j).2.1 ⟨hj.symm ▸ hv₀A, hj.symm ▸ hv₀B⟩
  exact hx j v₀ (heq ▸ (hj ▸ h0))

/-- No fact avoiding `eid` can match `m₁b`, `m₁a`, `m₂b`, or `m₂a` in either direction. -/
theorem dirSplice_not_matches_of_avoidsEid {α : Type*} {S : Schema}
    {q : Query S} (htwd : TwoWayDet q) {eid : Fin 4 × ℕ} (ds : DirSplice (α := α) q eid)
    {x : Fact (SpliceDom α) S.arity} (hx : AvoidsEid eid x) :
    ¬MatchesUnord q ds.m₁b x ∧ ¬MatchesUnord q ds.m₁a x ∧
    ¬MatchesUnord q ds.m₂b x ∧ ¬MatchesUnord q ds.m₂a x := by
  classical
  obtain ⟨w₀, hm1b, hm1a⟩ := dirSplice_m₁_has_tag0_in_key htwd ds
  obtain ⟨v₀, hm2b, hm2a⟩ := dirSplice_m₂_has_tag1_in_key htwd ds
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨j, hj⟩ := exists_pos_eq_of_matchesUnord_mem_key htwd h.symm hm1b
    exact hx j 0 w₀ hj
  · obtain ⟨j, hj⟩ := exists_pos_eq_of_matchesUnord_mem_key htwd h.symm hm1a
    exact hx j 0 w₀ hj
  · obtain ⟨j, hj⟩ := exists_pos_eq_of_matchesUnord_mem_key htwd h.symm hm2b
    exact hx j 1 v₀ hj
  · obtain ⟨j, hj⟩ := exists_pos_eq_of_matchesUnord_mem_key htwd h.symm hm2a
    exact hx j 1 v₀ hj

/-- `q(m₁a, u')` is impossible for every `TwoWayDet` query `q`. -/
theorem dirSplice_not_m₁a_u' {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {eid : Fin 4 × ℕ} (ds : DirSplice (α := α) q eid) :
    ¬MatchesPair q ds.m₁a ds.u' := by
  rintro ⟨τ, hA, hB⟩
  obtain ⟨w₀, hw₀B, hw₀A⟩ := exists_keyB_not_keyA htwd
  rcases Finset.mem_image.mp hw₀B with ⟨i, -, hi⟩
  simp only [bkey_apply] at hi
  let ii : Fin S.arity := ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩
  have hm1a_i : ds.m₁a ii = Sum.inr (eid, 0, w₀) := by
    simpa [ii, hi] using (ds.m₁a_spec ii).2.1 ⟨hi.symm ▸ hw₀A, hi.symm ▸ hw₀B⟩
  have hτAi : τ (q.atomA ii) = Sum.inr (eid, 0, w₀) := (hA ii).trans hm1a_i
  have hAi_kA : q.atomA ii ∈ key S q.atomA :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hAi_not_kB : q.atomA ii ∉ key S q.atomB := by
    intro hAi_kB
    rcases Finset.mem_image.mp hAi_kB with ⟨i', -, hi'⟩
    simp only [bkey_apply] at hi'
    have hu'i' : ds.u' ⟨i'.1, Nat.lt_of_lt_of_le i'.2 S.keyArity_le⟩ =
        Sum.inr (eid, 0, w₀) := by
      rw [← hB _, hi', hτAi]
    rcases ds.key_u' i' with ⟨x, hx⟩
    simp only [bkey_apply] at hx
    rw [hx] at hu'i'
    cases hu'i'
  rcases Finset.mem_image.mp (htwd.2.2.1 hAi_kA) with ⟨j, -, hj⟩
  have hu'j : ds.u' j = Sum.inr (eid, 0, w₀) := by rw [← hB j, hj, hτAi]
  have hAj_eq : q.atomA j = w₀ := by
    by_cases hAj_kA : q.atomA j ∈ key S q.atomA
    · rcases (ds.u'_spec j).1 hAj_kA with ⟨x, hx⟩; rw [hx] at hu'j; cases hu'j
    · rw [(ds.u'_spec j).2 hAj_kA] at hu'j
      exact (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj hu'j)).2).2
  have hm1a_j_tag1 : ds.m₁a j = Sum.inr (eid, 1, q.atomB j) :=
    (ds.m₁a_spec j).2.2 (hj.symm ▸ hAi_not_kB)
  have hm1a_j_u' : ds.m₁a j = ds.u' ii := by
    rw [← hA j, hAj_eq, ← hi, hB ii]
  rcases ds.key_u' i with ⟨x, hx⟩
  simp only [bkey_apply] at hx
  rw [hm1a_j_tag1, hx] at hm1a_j_u'
  cases hm1a_j_u'

/-- `q(v', m₂b)` is impossible for every `TwoWayDet` query `q`. -/
theorem dirSplice_not_v'_m₂b {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {eid : Fin 4 × ℕ} (ds : DirSplice (α := α) q eid) :
    ¬MatchesPair q ds.v' ds.m₂b := by
  rintro ⟨τ, hA, hB⟩
  obtain ⟨v₀, hv₀A, hv₀B⟩ := exists_keyA_not_keyB htwd
  rcases Finset.mem_image.mp hv₀A with ⟨i, -, hi⟩
  simp only [bkey_apply] at hi
  let ii : Fin S.arity := ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩
  have hm2b_i : ds.m₂b ii = Sum.inr (eid, 1, v₀) := by
    simpa [ii, hi] using (ds.m₂b_spec ii).2.2 (hi.symm ▸ hv₀B)
  have hτBi : τ (q.atomB ii) = Sum.inr (eid, 1, v₀) := (hB ii).trans hm2b_i
  have hBi_kB : q.atomB ii ∈ key S q.atomB :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hBi_not_kA : q.atomB ii ∉ key S q.atomA := by
    intro hBi_kA
    rcases Finset.mem_image.mp hBi_kA with ⟨i', -, hi'⟩
    simp only [bkey_apply] at hi'
    have hv'i' : ds.v' ⟨i'.1, Nat.lt_of_lt_of_le i'.2 S.keyArity_le⟩ =
        Sum.inr (eid, 1, v₀) := by
      rw [← hA _, hi', hτBi]
    rcases ds.key_v' i' with ⟨x, hx⟩
    simp only [bkey_apply] at hx
    rw [hx] at hv'i'
    cases hv'i'
  rcases Finset.mem_image.mp (htwd.2.2.2 hBi_kB) with ⟨j, -, hj⟩
  have hv'j : ds.v' j = Sum.inr (eid, 1, v₀) := by rw [← hA j, hj, hτBi]
  have hBj_eq : q.atomB j = v₀ := by
    by_cases hBj_kB : q.atomB j ∈ key S q.atomB
    · rcases (ds.v'_spec j).1 hBj_kB with ⟨x, hx⟩; rw [hx] at hv'j; cases hv'j
    · by_cases hBj_kA : q.atomB j ∈ key S q.atomA
      · rw [(ds.v'_spec j).2.1 ⟨hBj_kA, hBj_kB⟩] at hv'j
        exact (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj hv'j)).2).2
      · rw [(ds.v'_spec j).2.2 ⟨hBj_kA, hBj_kB⟩] at hv'j; cases hv'j
  have hm2b_j_tag0 : ds.m₂b j = Sum.inr (eid, 0, q.atomA j) :=
    (ds.m₂b_spec j).2.1 ⟨hj.symm ▸ hBi_not_kA, hj.symm ▸ hBi_kB⟩
  have hm2b_j_v' : ds.m₂b j = ds.v' ii := by
    rw [← hB j, hBj_eq, ← hi, hA ii]
  rcases ds.key_v' i with ⟨x, hx⟩
  simp only [bkey_apply] at hx
  rw [hm2b_j_tag0, hx] at hm2b_j_v'
  cases hm2b_j_v'

/-- Inside a single `DirSplice`, the only solutions involving any of `m₁b, m₁a, m₂b, m₂a` are the
three enforced edges `(u', m₁b)`, `(m₂b, m₁a)`, `(m₂a, v')` (in either direction). -/
theorem dirSplice_internal_solutions {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {eid : Fin 4 × ℕ} (ds : DirSplice (α := α) q eid)
    {a b : Fact (SpliceDom α) S.arity}
    (ha : a = ds.u' ∨ a = ds.m₁b ∨ a = ds.m₁a ∨ a = ds.m₂b ∨ a = ds.m₂a ∨ a = ds.v')
    (hb : b = ds.u' ∨ b = ds.m₁b ∨ b = ds.m₁a ∨ b = ds.m₂b ∨ b = ds.m₂a ∨ b = ds.v')
    (hmid : (a = ds.m₁b ∨ a = ds.m₁a ∨ a = ds.m₂b ∨ a = ds.m₂a) ∨
      (b = ds.m₁b ∨ b = ds.m₁a ∨ b = ds.m₂b ∨ b = ds.m₂a))
    (huv_ne : ¬KeyEq S ds.u' ds.v')
    (hab : MatchesPair q a b) :
    (a = ds.u' ∧ b = ds.m₁b) ∨ (a = ds.m₁b ∧ b = ds.u') ∨
    (a = ds.m₂b ∧ b = ds.m₁a) ∨ (a = ds.m₁a ∧ b = ds.m₂b) ∨
    (a = ds.m₂a ∧ b = ds.v') ∨ (a = ds.v' ∧ b = ds.m₂a) := by
  classical
  have hm1_u := (dirSplice_m₁_not_origKey htwd ds ds.key_u')
  have hm1_v := (dirSplice_m₁_not_origKey htwd ds ds.key_v')
  have hm2_u := (dirSplice_m₂_not_origKey htwd ds ds.key_u')
  have hm2_v := (dirSplice_m₂_not_origKey htwd ds ds.key_v')
  have hm12 := dirSplice_m₁_not_keyEq_m₂ htwd ds
  obtain ⟨w₀, hw1b, hw1a⟩ := dirSplice_m₁_has_tag0_in_key htwd ds
  obtain ⟨v₀, hv2b, hv2a⟩ := dirSplice_m₂_has_tag1_in_key htwd ds
  have hnot_u_m1a : ¬MatchesPair q ds.u' ds.m₁a := by
    rintro ⟨τ, hA, hB⟩
    obtain ⟨v₁, hv1A, hv1B⟩ := exists_keyA_not_keyB htwd
    rcases Finset.mem_image.mp hv1A with ⟨i, -, hi⟩
    simp only [bkey_apply] at hi
    rcases Finset.mem_image.mp (htwd.2.2.1 hv1A) with ⟨j, -, hj⟩
    have hm1aj := (ds.m₁a_spec j).2.2 (hj.symm ▸ hv1B)
    have hEq : ds.m₁a j = bkey S ds.u' i := by
      simp only [bkey_apply]; rw [← hB j, hj, ← hi, hA _]
    rcases ds.key_u' i with ⟨x, hx⟩
    rw [hm1aj, hx] at hEq; cases hEq
  have hnot_m2b_v' : ¬MatchesPair q ds.m₂b ds.v' := by
    rintro ⟨τ, hA, hB⟩
    obtain ⟨w₁, hw1B, hw1A⟩ := exists_keyB_not_keyA htwd
    rcases Finset.mem_image.mp hw1B with ⟨i, -, hi⟩
    simp only [bkey_apply] at hi
    rcases Finset.mem_image.mp (htwd.2.2.2 hw1B) with ⟨j, -, hj⟩
    have hm2bj := (ds.m₂b_spec j).2.1 ⟨hj.symm ▸ hw1A, hj.symm ▸ hw1B⟩
    have hEq : ds.m₂b j = bkey S ds.v' i := by
      simp only [bkey_apply]; rw [← hA j, hj, ← hi, hB _]
    rcases ds.key_v' i with ⟨x, hx⟩
    rw [hm2bj, hx] at hEq; cases hEq
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hmid with (h | h | h | h) | (h | h | h | h) <;>
      first | exact False.elim (hm1_u.1 (h ▸ rfl)) | exact False.elim (hm1_u.2 (h ▸ rfl))
            | exact False.elim (hm2_u.1 (h ▸ rfl)) | exact False.elim (hm2_u.2 (h ▸ rfl))
  · exact Or.inl ⟨rfl, rfl⟩
  · exact False.elim (hnot_u_m1a hab)
  · exact False.elim (hm12 (keyEq_right_of_twoWayDet htwd ds.e1 hab).symm)
  · exact False.elim
      (hm12 (ds.m₂_key.symm.trans (keyEq_right_of_twoWayDet htwd ds.e1 hab)).symm)
  · rcases hmid with (h | h | h | h) | (h | h | h | h) <;>
      first | exact False.elim (hm1_u.1 (h ▸ rfl)) | exact False.elim (hm1_u.2 (h ▸ rfl))
            | exact False.elim (hm2_u.1 (h ▸ rfl)) | exact False.elim (hm2_u.2 (h ▸ rfl))
            | exact False.elim (hm1_v.1 (h ▸ rfl)) | exact False.elim (hm1_v.2 (h ▸ rfl))
            | exact False.elim (hm2_v.1 (h ▸ rfl)) | exact False.elim (hm2_v.2 (h ▸ rfl))
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact False.elim (hm1_u.1 (keyEq_left_of_twoWayDet htwd ds.e1 hab))
  · exact False.elim (hm12 (keyEq_left_of_twoWayDet htwd ds.e2 hab))
  · obtain ⟨j, hj⟩ := exists_pos_eq_of_matchesUnord_mem_key htwd (Or.inl hab) hv2b
    exact False.elim ((dirSplice_m₁b_avoids12 ds).1 j v₀ hj)
  · obtain ⟨j, hj⟩ := exists_pos_eq_of_matchesUnord_mem_key htwd (Or.inl hab) hv2a
    exact False.elim ((dirSplice_m₁b_avoids12 ds).1 j v₀ hj)
  · exact False.elim (hm12 (keyEq_left_of_twoWayDet htwd ds.e3 hab |>.trans ds.m₂_key))
  · exact False.elim (dirSplice_not_m₁a_u' htwd ds hab)
  · exact False.elim (hm1_u.2 (keyEq_left_of_twoWayDet htwd ds.e1 hab))
  · exact False.elim (hm12 (ds.m₁_key.symm.trans (keyEq_left_of_twoWayDet htwd ds.e2 hab)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · obtain ⟨j, hj⟩ := exists_pos_eq_of_matchesUnord_mem_key htwd (Or.inr hab) hw1a
    exact False.elim (dirSplice_m₂a_avoids0 ds j w₀ hj)
  · exact False.elim (hm12 (ds.m₁_key.symm.trans
      ((keyEq_left_of_twoWayDet htwd ds.e3 hab).trans ds.m₂_key)))
  · exact False.elim (hm1_u.2 (keyEq_right_of_twoWayDet htwd ds.e2 hab).symm)
  · obtain ⟨j, hj⟩ := exists_pos_eq_of_matchesUnord_mem_key htwd (Or.inr hab) hv2b
    exact False.elim ((dirSplice_m₁b_avoids12 ds).1 j v₀ hj)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact False.elim (hm12 (keyEq_right_of_twoWayDet htwd ds.e2 hab |>.trans ds.m₁_key).symm)
  · exact False.elim (hm12
      ((ds.m₂_key.symm.trans (keyEq_right_of_twoWayDet htwd ds.e2 hab)).trans ds.m₁_key).symm)
  · exact False.elim (hnot_m2b_v' hab)
  · exact False.elim (huv_ne (keyEq_right_of_twoWayDet htwd ds.e3 hab))
  · obtain ⟨j, hj⟩ := exists_pos_eq_of_matchesUnord_mem_key htwd (Or.inl hab) hw1b
    exact False.elim (dirSplice_m₂a_avoids0 ds j w₀ hj)
  · obtain ⟨j, hj⟩ := exists_pos_eq_of_matchesUnord_mem_key htwd (Or.inl hab) hw1a
    exact False.elim (dirSplice_m₂a_avoids0 ds j w₀ hj)
  · exact False.elim (hm2_v.1 (keyEq_right_of_twoWayDet htwd ds.e3 hab))
  · exact False.elim (hm2_v.2 (keyEq_right_of_twoWayDet htwd ds.e3 hab))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  · rcases hmid with (h | h | h | h) | (h | h | h | h) <;>
      first | exact False.elim (hm1_u.1 (h ▸ rfl)) | exact False.elim (hm1_u.2 (h ▸ rfl))
            | exact False.elim (hm2_u.1 (h ▸ rfl)) | exact False.elim (hm2_u.2 (h ▸ rfl))
            | exact False.elim (hm1_v.1 (h ▸ rfl)) | exact False.elim (hm1_v.2 (h ▸ rfl))
            | exact False.elim (hm2_v.1 (h ▸ rfl)) | exact False.elim (hm2_v.2 (h ▸ rfl))
  · exact False.elim (huv_ne (keyEq_left_of_twoWayDet htwd ds.e1 hab).symm)
  · exact False.elim (hm2_v.1 (keyEq_left_of_twoWayDet htwd ds.e2 hab).symm)
  · exact False.elim (dirSplice_not_v'_m₂b htwd ds hab)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  · rcases hmid with (h | h | h | h) | (h | h | h | h) <;>
      first | exact False.elim (hm1_v.1 (h ▸ rfl)) | exact False.elim (hm1_v.2 (h ▸ rfl))
            | exact False.elim (hm2_v.1 (h ▸ rfl)) | exact False.elim (hm2_v.2 (h ▸ rfl))

/-- Classification of original-block facts in a spliced tripath. -/
inductive OrigFactKind {α : Type*} {S : Schema} (q : Query S)
    (a : Fact (SpliceDom α) S.arity) : Prop where
  /-- Pure `Sum.inl` center fact (`d`, `e`, or `f` on triangles). -/
  | centerInl (h : ∀ j : Fin S.arity, ∃ x : α, a j = Sum.inl x)
  /-- Refreshed `f` on a fork-tripath under `SAL q`: `Sum.inl` on `vars(A)`, tag `(3, 0, 0, w)` on
  `w ∉ vars(A)`. -/
  | freshF (hsal : SAL q)
      (hspec : ∀ j : Fin S.arity,
        (q.atomB j ∈ vars q.atomA → ∃ x : α, a j = Sum.inl x) ∧
        (q.atomB j ∉ vars q.atomA → a j = Sum.inr ((3, 0), 0, q.atomB j)))
  /-- Type-A endpoint (`u'` of a `DirSplice` with id `eid`, `eid.1 ≠ 3`). -/
  | typeA (eid : Fin 4 × ℕ) (heid : eid.1 ≠ 3) (ds : DirSplice (α := α) q eid) (heq : a = ds.u')
  /-- Type-B endpoint (`v'` of a `DirSplice` with id `eid`, `eid.1 ≠ 3`). -/
  | typeB (eid : Fin 4 × ℕ) (heid : eid.1 ≠ 3) (ds : DirSplice (α := α) q eid) (heq : a = ds.v')

theorem origFactKind_hasOrigKey {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {a : Fact (SpliceDom α) S.arity} (hk : OrigFactKind q a) :
    HasOrigKey a := by
  intro i
  rcases hk with h | ⟨_, hspec⟩ | ⟨_, _, ds, rfl⟩ | ⟨_, _, ds, rfl⟩
  · exact h _
  · exact (hspec _).1 (htwd.2.2.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  · exact ds.key_u' i
  · exact ds.key_v' i

/-- `q(Type A, b)` is impossible for ANY original-block fact `b`. -/
theorem not_matchesPair_typeA_orig {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {eid : Fin 4 × ℕ} (ds : DirSplice (α := α) q eid)
    {b : Fact (SpliceDom α) S.arity} (hb : HasOrigKey b) :
    ¬MatchesPair q ds.u' b := by
  rintro ⟨τ, hA, hB⟩
  obtain ⟨w₀, hw₀B, hw₀A⟩ := exists_keyB_not_keyA htwd
  rcases Finset.mem_image.mp hw₀B with ⟨i, -, hi⟩
  simp only [bkey_apply] at hi
  rcases Finset.mem_image.mp (htwd.2.2.2 hw₀B) with ⟨j, -, hj⟩
  have huj := (ds.u'_spec j).2 (hj.symm ▸ hw₀A)
  have hEq : ds.u' j = bkey S b i := by simp only [bkey_apply]; rw [← hA j, hj, ← hi, hB _]
  rcases hb i with ⟨x, hx⟩
  rw [huj, hx] at hEq; cases hEq

/-- `q(a, Type B)` is impossible for ANY original-block fact `a`. -/
theorem not_matchesPair_orig_typeB {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {a : Fact (SpliceDom α) S.arity} (ha : HasOrigKey a)
    {eid : Fin 4 × ℕ} (ds : DirSplice (α := α) q eid) :
    ¬MatchesPair q a ds.v' := by
  rintro ⟨τ, hA, hB⟩
  obtain ⟨v₀, hv₀A, hv₀B⟩ := exists_keyA_not_keyB htwd
  rcases Finset.mem_image.mp hv₀A with ⟨i, -, hi⟩
  simp only [bkey_apply] at hi
  rcases Finset.mem_image.mp (htwd.2.2.1 hv₀A) with ⟨j, -, hj⟩
  have hvj := (ds.v'_spec j).2.1 ⟨hj.symm ▸ hv₀A, hj.symm ▸ hv₀B⟩
  have hEq : ds.v' j = bkey S a i := by simp only [bkey_apply]; rw [← hB j, hj, ← hi, hA _]
  rcases ha i with ⟨x, hx⟩
  rw [hvj, hx] at hEq; cases hEq

/-- `q(freshF, b)` is impossible for ANY original-block fact `b` under `SAL q`. -/
theorem not_matchesPair_freshF_orig {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (hsal : SAL q) {a b : Fact (SpliceDom α) S.arity}
    (hspec : ∀ j : Fin S.arity,
      (q.atomB j ∈ vars q.atomA → ∃ x : α, a j = Sum.inl x) ∧
      (q.atomB j ∉ vars q.atomA → a j = Sum.inr ((3, 0), 0, q.atomB j)))
    (hb : HasOrigKey b) : ¬MatchesPair q a b := by
  rintro ⟨τ, hA, hB⟩
  obtain ⟨w₀, hw₀B, hw₀A⟩ := exists_keyB_not_keyA htwd
  rcases Finset.mem_image.mp hw₀B with ⟨i, -, hi⟩
  simp only [bkey_apply] at hi
  rcases Finset.mem_image.mp (htwd.2.2.2 hw₀B) with ⟨j, -, hj⟩
  have hBj_not_vA : q.atomB j ∉ vars q.atomA := hsal j (hj.symm ▸ hw₀A)
  have haj := (hspec j).2 hBj_not_vA
  have hEq : a j = bkey S b i := by simp only [bkey_apply]; rw [← hA j, hj, ← hi, hB _]
  rcases hb i with ⟨x, hx⟩
  rw [haj, hx] at hEq; cases hEq

/-- Under `¬SAL q`, `q(a, Type A)` is impossible for every `centerInl`, `freshF`, or `typeB` fact
`a`. -/
theorem not_matchesPair_nonA_typeA_of_not_sal {α : Type*} {S : Schema} {q : Query S}
    (hnsal : ¬SAL q) {a : Fact (SpliceDom α) S.arity}
    (ha_no0 : ∀ eid : Fin 4 × ℕ, eid.1 ≠ 3 → AvoidsSub eid 0 a)
    {eid : Fin 4 × ℕ} (heid3 : eid.1 ≠ 3) (ds : DirSplice (α := α) q eid) :
    ¬MatchesPair q a ds.u' := by
  rintro ⟨τ, hA, hB⟩
  unfold SAL at hnsal
  push Not at hnsal
  rcases hnsal with ⟨j, hAj_not_kA, hBj_vA⟩
  rcases Finset.mem_image.mp hBj_vA with ⟨k, -, hk⟩
  have hEq : a k = ds.u' j := by rw [← hA k, hk, hB j]
  rw [(ds.u'_spec j).2 hAj_not_kA] at hEq
  exact ha_no0 eid heid3 k _ hEq

/-- Under `¬SAR q`, `q(Type B, b)` is impossible for every `centerInl`, `freshF`, or `typeA` fact
`b`. -/
theorem not_matchesPair_typeB_nonB_of_not_sar {α : Type*} {S : Schema} {q : Query S}
    (hnsar : ¬SAR q) {eid : Fin 4 × ℕ} (ds : DirSplice (α := α) q eid)
    {b : Fact (SpliceDom α) S.arity}
    (hb_no12 : AvoidsSub eid 1 b ∧ AvoidsSub eid 2 b) :
    ¬MatchesPair q ds.v' b := by
  rintro ⟨τ, hA, hB⟩
  unfold SAR at hnsar
  push Not at hnsar
  rcases hnsar with ⟨j, hBj_not_kB, hAj_vB⟩
  rcases Finset.mem_image.mp hAj_vB with ⟨k, -, hk⟩
  have hEq : b k = ds.v' j := by rw [← hB k, hk, hA j]
  by_cases hBj_kA : q.atomB j ∈ key S q.atomA
  · rw [(ds.v'_spec j).2.1 ⟨hBj_kA, hBj_not_kB⟩] at hEq
    exact hb_no12.1 k _ hEq
  · rw [(ds.v'_spec j).2.2 ⟨hBj_kA, hBj_not_kB⟩] at hEq
    exact hb_no12.2 k _ hEq

/-! ### Undirected edge splice wrapper (orienting each edge cleanly) -/

/-- A single undirected edge splice between `u` and `v`, recording which orientation was used. -/
structure EdgeSplice {α : Type*} {S : Schema} (q : Query S) (eid : Fin 4 × ℕ) where
  /-- `true` when oriented `u → v` (`AB`), `false` when oriented `v → u` (`BA`). -/
  isAB : Bool
  /-- Underlying directed 3-edge zig-zag splice. -/
  ds : DirSplice (α := α) q eid
  /-- Endpoint fact aligned with `u`'s block key. -/
  leftEnd : Fact (SpliceDom α) S.arity
  /-- First middle block's left-facing fact. -/
  m₁a : Fact (SpliceDom α) S.arity
  /-- First middle block's right-facing fact. -/
  m₁b : Fact (SpliceDom α) S.arity
  /-- Second middle block's left-facing fact. -/
  m₂a : Fact (SpliceDom α) S.arity
  /-- Second middle block's right-facing fact. -/
  m₂b : Fact (SpliceDom α) S.arity
  /-- Endpoint fact aligned with `v`'s block key. -/
  rightEnd : Fact (SpliceDom α) S.arity
  def_ab : isAB = true →
    leftEnd = ds.u' ∧ m₁a = ds.m₁a ∧ m₁b = ds.m₁b ∧
    m₂a = ds.m₂a ∧ m₂b = ds.m₂b ∧ rightEnd = ds.v'
  def_ba : isAB = false →
    leftEnd = ds.v' ∧ m₁a = ds.m₂b ∧ m₁b = ds.m₂a ∧
    m₂a = ds.m₁b ∧ m₂b = ds.m₁a ∧ rightEnd = ds.u'

/-- Constructs an `EdgeSplice` preferring `AB` orientation whenever `MatchesPair q u v` holds. -/
noncomputable def mkEdgeSplicePreferAB {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (eid : Fin 4 × ℕ) {u v : Fact α S.arity} (huv : MatchesUnord q u v) :
    { es : EdgeSplice (α := α) q eid //
      bkey S es.leftEnd = Sum.inl ∘ bkey S u ∧
      bkey S es.rightEnd = Sum.inl ∘ bkey S v ∧
      (MatchesPair q u v → es.isAB = true) } := by
  classical
  by_cases hab : MatchesPair q u v
  · let r := mkDirSplice htwd eid hab
    refine ⟨{
      isAB := true, ds := r.1
      leftEnd := r.1.u', m₁a := r.1.m₁a, m₁b := r.1.m₁b
      m₂a := r.1.m₂a, m₂b := r.1.m₂b, rightEnd := r.1.v'
      def_ab := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      def_ba := fun h => by cases h
    }, r.2.1, r.2.2, fun _ => rfl⟩
  · have hba : MatchesPair q v u := huv.resolve_left hab
    let r := mkDirSplice htwd eid hba
    refine ⟨{
      isAB := false, ds := r.1
      leftEnd := r.1.v', m₁a := r.1.m₂b, m₁b := r.1.m₂a
      m₂a := r.1.m₁b, m₂b := r.1.m₁a, rightEnd := r.1.u'
      def_ab := fun h => by cases h
      def_ba := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    }, r.2.2, r.2.1, fun h => False.elim (hab h)⟩

/-- Constructs an `EdgeSplice` preferring `BA` orientation whenever `MatchesPair q v u` holds. -/
noncomputable def mkEdgeSplicePreferBA {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (eid : Fin 4 × ℕ) {u v : Fact α S.arity} (huv : MatchesUnord q u v) :
    { es : EdgeSplice (α := α) q eid //
      bkey S es.leftEnd = Sum.inl ∘ bkey S u ∧
      bkey S es.rightEnd = Sum.inl ∘ bkey S v ∧
      (MatchesPair q v u → es.isAB = false) } := by
  classical
  by_cases hba : MatchesPair q v u
  · let r := mkDirSplice htwd eid hba
    refine ⟨{
      isAB := false, ds := r.1
      leftEnd := r.1.v', m₁a := r.1.m₂b, m₁b := r.1.m₂a
      m₂a := r.1.m₁b, m₂b := r.1.m₁a, rightEnd := r.1.u'
      def_ab := fun h => by cases h
      def_ba := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    }, r.2.2, r.2.1, fun _ => rfl⟩
  · have hab : MatchesPair q u v := huv.resolve_right hba
    let r := mkDirSplice htwd eid hab
    refine ⟨{
      isAB := true, ds := r.1
      leftEnd := r.1.u', m₁a := r.1.m₁a, m₁b := r.1.m₁b
      m₂a := r.1.m₂a, m₂b := r.1.m₂b, rightEnd := r.1.v'
      def_ab := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      def_ba := fun h => by cases h
    }, r.2.1, r.2.2, fun h => False.elim (hba h)⟩

theorem edgeSplice_edges {α : Type*} {S : Schema} {q : Query S} {eid : Fin 4 × ℕ}
    (es : EdgeSplice (α := α) q eid) :
    MatchesUnord q es.leftEnd es.m₁b ∧
    MatchesUnord q es.m₁a es.m₂b ∧
    MatchesUnord q es.m₂a es.rightEnd ∧
    KeyEq S es.m₁a es.m₁b ∧ es.m₁a ≠ es.m₁b ∧
    KeyEq S es.m₂a es.m₂b ∧ es.m₂a ≠ es.m₂b := by
  cases h : es.isAB
  · rcases es.def_ba h with ⟨h1, h2, h3, h4, h5, h6⟩
    rw [h1, h2, h3, h4, h5, h6]
    exact ⟨Or.inr es.ds.e3, Or.inl es.ds.e2, Or.inr es.ds.e1,
      es.ds.m₂_key.symm, es.ds.m₂_ne.symm, es.ds.m₁_key.symm, es.ds.m₁_ne.symm⟩
  · rcases es.def_ab h with ⟨h1, h2, h3, h4, h5, h6⟩
    rw [h1, h2, h3, h4, h5, h6]
    exact ⟨Or.inl es.ds.e1, Or.inr es.ds.e2, Or.inl es.ds.e3,
      es.ds.m₁_key, es.ds.m₁_ne, es.ds.m₂_key, es.ds.m₂_ne⟩

theorem edgeSplice_end_avoids_other_eid {α : Type*} {S : Schema} {q : Query S}
    {eid e₂ : Fin 4 × ℕ} (hne : eid ≠ e₂) (es : EdgeSplice (α := α) q eid) :
    AvoidsEid e₂ es.leftEnd ∧ AvoidsEid e₂ es.rightEnd ∧
    AvoidsEid e₂ es.m₁a ∧ AvoidsEid e₂ es.m₁b ∧
    AvoidsEid e₂ es.m₂a ∧ AvoidsEid e₂ es.m₂b := by
  have hu' : AvoidsEid e₂ es.ds.u' := fun j sub w h => by
    by_cases hA : q.atomA j ∈ key S q.atomA
    · rcases (es.ds.u'_spec j).1 hA with ⟨x, hx⟩; rw [hx] at h; cases h
    · rw [(es.ds.u'_spec j).2 hA] at h; exact hne (Prod.mk.inj (Sum.inr.inj h)).1
  have hv' : AvoidsEid e₂ es.ds.v' := fun j sub w h => by
    by_cases hB : q.atomB j ∈ key S q.atomB
    · rcases (es.ds.v'_spec j).1 hB with ⟨x, hx⟩; rw [hx] at h; cases h
    · by_cases hA : q.atomB j ∈ key S q.atomA
      · rw [(es.ds.v'_spec j).2.1 ⟨hA, hB⟩] at h; exact hne (Prod.mk.inj (Sum.inr.inj h)).1
      · rw [(es.ds.v'_spec j).2.2 ⟨hA, hB⟩] at h; exact hne (Prod.mk.inj (Sum.inr.inj h)).1
  have hm1b : AvoidsEid e₂ es.ds.m₁b := fun j sub w h => by
    by_cases hA : q.atomB j ∈ key S q.atomA
    · rcases (es.ds.m₁b_spec j).1 hA with ⟨x, hx⟩; rw [hx] at h; cases h
    · rw [(es.ds.m₁b_spec j).2 hA] at h; exact hne (Prod.mk.inj (Sum.inr.inj h)).1
  have hm1a : AvoidsEid e₂ es.ds.m₁a := fun j sub w h => by
    by_cases hB : q.atomB j ∈ key S q.atomB
    · by_cases hA : q.atomB j ∈ key S q.atomA
      · rcases (es.ds.m₁a_spec j).1 ⟨hA, hB⟩ with ⟨x, hx⟩; rw [hx] at h; cases h
      · rw [(es.ds.m₁a_spec j).2.1 ⟨hA, hB⟩] at h; exact hne (Prod.mk.inj (Sum.inr.inj h)).1
    · rw [(es.ds.m₁a_spec j).2.2 hB] at h; exact hne (Prod.mk.inj (Sum.inr.inj h)).1
  have hm2b : AvoidsEid e₂ es.ds.m₂b := fun j sub w h => by
    by_cases hB : q.atomA j ∈ key S q.atomB
    · by_cases hA : q.atomA j ∈ key S q.atomA
      · rcases (es.ds.m₂b_spec j).1 ⟨hA, hB⟩ with ⟨x, hx⟩; rw [hx] at h; cases h
      · rw [(es.ds.m₂b_spec j).2.1 ⟨hA, hB⟩] at h; exact hne (Prod.mk.inj (Sum.inr.inj h)).1
    · rw [(es.ds.m₂b_spec j).2.2 hB] at h; exact hne (Prod.mk.inj (Sum.inr.inj h)).1
  have hm2a : AvoidsEid e₂ es.ds.m₂a := fun j sub w h => by
    by_cases hB : q.atomA j ∈ key S q.atomB
    · rcases (es.ds.m₂a_spec j).1 hB with ⟨x, hx⟩; rw [hx] at h; cases h
    · by_cases hA : q.atomA j ∈ key S q.atomA
      · rw [(es.ds.m₂a_spec j).2.1 ⟨hA, hB⟩] at h; exact hne (Prod.mk.inj (Sum.inr.inj h)).1
      · rw [(es.ds.m₂a_spec j).2.2 ⟨hA, hB⟩] at h; exact hne (Prod.mk.inj (Sum.inr.inj h)).1
  cases h : es.isAB
  · rcases es.def_ba h with ⟨h1, h2, h3, h4, h5, h6⟩
    rw [h1, h2, h3, h4, h5, h6]; exact ⟨hv', hu', hm2b, hm2a, hm1b, hm1a⟩
  · rcases es.def_ab h with ⟨h1, h2, h3, h4, h5, h6⟩
    rw [h1, h2, h3, h4, h5, h6]; exact ⟨hu', hv', hm1a, hm1b, hm2a, hm2b⟩

theorem edgeSplice_ends_ne_of_avoidsEid {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {eid : Fin 4 × ℕ} (es : EdgeSplice (α := α) q eid)
    {x : Fact (SpliceDom α) S.arity} (hx : AvoidsEid eid x) :
    es.leftEnd ≠ x ∧ es.rightEnd ≠ x := by
  have hx0 : AvoidsSub eid 0 x := fun j w => hx j 0 w
  have hx1 : AvoidsSub eid 1 x := fun j w => hx j 1 w
  cases h : es.isAB
  · rcases es.def_ba h with ⟨h1, -, -, -, -, h6⟩
    rw [h1, h6]
    exact ⟨dirSplice_v'_ne_of_avoids1 htwd es.ds hx1, dirSplice_u'_ne_of_avoids0 htwd es.ds hx0⟩
  · rcases es.def_ab h with ⟨h1, -, -, -, -, h6⟩
    rw [h1, h6]
    exact ⟨dirSplice_u'_ne_of_avoids0 htwd es.ds hx0, dirSplice_v'_ne_of_avoids1 htwd es.ds hx1⟩

theorem edgeSplice_end_kinds {α : Type*} {S : Schema} {q : Query S} {eid : Fin 4 × ℕ}
    (heid : eid.1 ≠ 3) (es : EdgeSplice (α := α) q eid) :
    OrigFactKind q es.leftEnd ∧ OrigFactKind q es.rightEnd := by
  cases h : es.isAB
  · rcases es.def_ba h with ⟨h1, -, -, -, -, h6⟩
    exact ⟨OrigFactKind.typeB eid heid es.ds h1, OrigFactKind.typeA eid heid es.ds h6⟩
  · rcases es.def_ab h with ⟨h1, -, -, -, -, h6⟩
    exact ⟨OrigFactKind.typeA eid heid es.ds h1, OrigFactKind.typeB eid heid es.ds h6⟩

theorem edgeSplice_mid_ne_origKey {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {eid : Fin 4 × ℕ} (es : EdgeSplice (α := α) q eid)
    (a : Fact α S.arity) :
    bkey S es.m₁a ≠ Sum.inl ∘ bkey S a ∧ bkey S es.m₁b ≠ Sum.inl ∘ bkey S a ∧
    bkey S es.m₂a ≠ Sum.inl ∘ bkey S a ∧ bkey S es.m₂b ≠ Sum.inl ∘ bkey S a := by
  have hk : HasOrigKey (Sum.inl ∘ a) := fun i => ⟨bkey S a i, rfl⟩
  have h1 := dirSplice_m₁_not_origKey htwd es.ds hk
  have h2 := dirSplice_m₂_not_origKey htwd es.ds hk
  cases h : es.isAB
  · rcases es.def_ba h with ⟨-, h2a, h2b, h3a, h3b, -⟩
    rw [h2a, h2b, h3a, h3b]; exact ⟨h2.1, h2.2, h1.1, h1.2⟩
  · rcases es.def_ab h with ⟨-, h2a, h2b, h3a, h3b, -⟩
    rw [h2a, h2b, h3a, h3b]; exact ⟨h1.2, h1.1, h2.2, h2.1⟩

theorem edgeSplice_mid_diff_eid {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {e₁ e₂ : Fin 4 × ℕ} (es₁ : EdgeSplice (α := α) q e₁)
    (es₂ : EdgeSplice (α := α) q e₂) (h12 : e₁ ≠ e₂) :
    bkey S es₁.m₁a ≠ bkey S es₂.m₁a ∧ bkey S es₁.m₁a ≠ bkey S es₂.m₂a ∧
    bkey S es₁.m₂a ≠ bkey S es₂.m₁a ∧ bkey S es₁.m₂a ≠ bkey S es₂.m₂a ∧
    bkey S es₁.m₁b ≠ bkey S es₂.m₁b ∧ bkey S es₁.m₁b ≠ bkey S es₂.m₂b ∧
    bkey S es₁.m₂b ≠ bkey S es₂.m₁b ∧ bkey S es₁.m₂b ≠ bkey S es₂.m₂b ∧
    bkey S es₁.m₁a ≠ bkey S es₂.m₁b ∧ bkey S es₁.m₁a ≠ bkey S es₂.m₂b ∧
    bkey S es₁.m₂a ≠ bkey S es₂.m₁b ∧ bkey S es₁.m₂a ≠ bkey S es₂.m₂b := by
  have hd := dirSplice_diff_eid_keys htwd h12 es₁.ds es₂.ds
  have hmk1 := (edgeSplice_edges es₁).2.2.2
  have hmk2 := (edgeSplice_edges es₂).2.2.2
  have hm11 : bkey S es₁.m₁b ≠ bkey S es₂.m₁b ∧ bkey S es₁.m₁b ≠ bkey S es₂.m₂b ∧
      bkey S es₁.m₂b ≠ bkey S es₂.m₁b ∧ bkey S es₁.m₂b ≠ bkey S es₂.m₂b := by
    cases h1 : es₁.isAB <;> cases h2 : es₂.isAB
    · rcases es₁.def_ba h1 with ⟨-, -, h1b, -, h2b, -⟩
      rcases es₂.def_ba h2 with ⟨-, -, h3b, -, h4b, -⟩
      rw [h1b, h2b, h3b, h4b]
      exact ⟨fun h => hd.2.2.2 (es₁.ds.m₂_key.symm.trans (h.trans es₂.ds.m₂_key)),
        fun h => hd.2.2.1 (es₁.ds.m₂_key.symm.trans (h.trans es₂.ds.m₁_key)),
        fun h => hd.2.1 (es₁.ds.m₁_key.symm.trans (h.trans es₂.ds.m₂_key)),
        fun h => hd.1 (es₁.ds.m₁_key.symm.trans (h.trans es₂.ds.m₁_key))⟩
    · rcases es₁.def_ba h1 with ⟨-, -, h1b, -, h2b, -⟩
      rcases es₂.def_ab h2 with ⟨-, -, h3b, -, h4b, -⟩
      rw [h1b, h2b, h3b, h4b]
      exact ⟨fun h => hd.2.2.1 (es₁.ds.m₂_key.symm.trans h),
        fun h => hd.2.2.2 (es₁.ds.m₂_key.symm.trans h),
        fun h => hd.1 (es₁.ds.m₁_key.symm.trans h),
        fun h => hd.2.1 (es₁.ds.m₁_key.symm.trans h)⟩
    · rcases es₁.def_ab h1 with ⟨-, -, h1b, -, h2b, -⟩
      rcases es₂.def_ba h2 with ⟨-, -, h3b, -, h4b, -⟩
      rw [h1b, h2b, h3b, h4b]
      exact ⟨fun h => hd.2.1 (h.trans es₂.ds.m₂_key),
        fun h => hd.1 (h.trans es₂.ds.m₁_key),
        fun h => hd.2.2.2 (h.trans es₂.ds.m₂_key),
        fun h => hd.2.2.1 (h.trans es₂.ds.m₁_key)⟩
    · rcases es₁.def_ab h1 with ⟨-, -, h1b, -, h2b, -⟩
      rcases es₂.def_ab h2 with ⟨-, -, h3b, -, h4b, -⟩
      rw [h1b, h2b, h3b, h4b]
      exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2⟩
  exact ⟨fun h => hm11.1 (hmk1.1.symm.trans (h.trans hmk2.1)),
    fun h => hm11.2.1 (hmk1.1.symm.trans (h.trans hmk2.2.2.1)),
    fun h => hm11.2.2.1 (hmk1.2.2.1.symm.trans (h.trans hmk2.1)),
    fun h => hm11.2.2.2 (hmk1.2.2.1.symm.trans (h.trans hmk2.2.2.1)),
    hm11.1, hm11.2.1, hm11.2.2.1, hm11.2.2.2,
    fun h => hm11.1 (hmk1.1.symm.trans h),
    fun h => hm11.2.1 (hmk1.1.symm.trans h),
    fun h => hm11.2.2.1 (hmk1.2.2.1.symm.trans h),
    fun h => hm11.2.2.2 (hmk1.2.2.1.symm.trans h)⟩

theorem edgeSplice_mid_same_eid {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {eid : Fin 4 × ℕ} (es : EdgeSplice (α := α) q eid) :
    bkey S es.m₁a ≠ bkey S es.m₂a ∧ bkey S es.m₁b ≠ bkey S es.m₂b := by
  have h12 := dirSplice_m₁_not_keyEq_m₂ htwd es.ds
  have hmk := (edgeSplice_edges es).2.2.2
  cases h : es.isAB
  · rcases es.def_ba h with ⟨-, -, h1b, -, h2b, -⟩
    have hb : bkey S es.m₁b ≠ bkey S es.m₂b := by
      rw [h1b, h2b]; intro heq
      exact h12 (es.ds.m₁_key.symm.trans (heq.symm.trans es.ds.m₂_key))
    exact ⟨fun heq => hb (hmk.1.symm.trans (heq.trans hmk.2.2.1)), hb⟩
  · rcases es.def_ab h with ⟨-, -, h1b, -, h2b, -⟩
    have hb : bkey S es.m₁b ≠ bkey S es.m₂b := by rw [h1b, h2b]; exact h12
    exact ⟨fun heq => hb (hmk.1.symm.trans (heq.trans hmk.2.2.1)), hb⟩

/-! ### List-level spliced stem and branch builders and indexing lemmas -/

/-- Build a spliced stem list from `T.stem` (each original edge replaced by 3 edges). -/
noncomputable def spliceStemList {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (T : Tripath (α := α) q) :
    List (Fact (SpliceDom α) S.arity × Fact (SpliceDom α) S.arity) :=
  let m := T.stem.length
  let es (i : ℕ) (hi : i + 1 < m) :=
    (mkEdgeSplicePreferAB htwd (0, i) (T.stem_edges i hi)).1
  (List.range (3 * (m - 1) + 1)).map fun idx =>
    let i := idx / 3
    let r := idx % 3
    if hlast : idx = 3 * (m - 1) then
      (Sum.inl ∘ T.e, (es (m - 2) (by have := T.stem_len; omega)).rightEnd)
    else if hi : i + 1 < m then
      let cur := es i hi
      if r = 0 then
        if hpos : 0 < i then
          (cur.leftEnd, (es (i - 1) (by omega)).rightEnd)
        else (cur.leftEnd, cur.leftEnd)
      else if r = 1 then (cur.m₁a, cur.m₁b)
      else (cur.m₂a, cur.m₂b)
    else (Sum.inl ∘ T.e, Sum.inl ∘ T.e)

/-- Build a spliced branch list (for `leftBranch` or `rightBranch`) with center fact `cFact`
at index `0`'s second coordinate (`d` or `f`/`f_fresh`). -/
noncomputable def spliceBranchList {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (branchId : Fin 4)
    (l : List (Fact α S.arity × Fact α S.arity))
    (hedges : ∀ i (hi : i + 1 < l.length), MatchesUnord q (l[i]).1 (l[i + 1]).2)
    (cFact : Fact (SpliceDom α) S.arity) :
    List (Fact (SpliceDom α) S.arity × Fact (SpliceDom α) S.arity) :=
  let n := l.length
  if hn1 : n ≤ 1 then [(cFact, cFact)]
  else
    let es (i : ℕ) (hi : i + 1 < n) :=
      (mkEdgeSplicePreferBA htwd (branchId, i) (hedges i hi)).1
    (List.range (3 * (n - 1) + 1)).map fun idx =>
      let i := idx / 3
      let r := idx % 3
      if hlast : idx = 3 * (n - 1) then
        ((es (n - 2) (by omega)).rightEnd, (es (n - 2) (by omega)).rightEnd)
      else if hi : i + 1 < n then
        let cur := es i hi
        if r = 0 then
          if hpos : 0 < i then
            (cur.leftEnd, (es (i - 1) (by omega)).rightEnd)
          else (cur.leftEnd, cFact)
        else if r = 1 then (cur.m₁a, cur.m₁b)
        else (cur.m₂a, cur.m₂b)
      else (cFact, cFact)

theorem spliceBranchList_length {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (bId : Fin 4) (l : List (Fact α S.arity × Fact α S.arity))
    (hl1 : 1 ≤ l.length)
    (hedges : ∀ i (hi : i + 1 < l.length), MatchesUnord q (l[i]).1 (l[i + 1]).2)
    (cFact : Fact (SpliceDom α) S.arity) :
    (spliceBranchList htwd bId l hedges cFact).length = 3 * (l.length - 1) + 1 := by
  dsimp only [spliceBranchList]
  split_ifs with h
  · have : l.length = 1 := by omega
    simp [this]
  · simp

theorem spliceBranchList_specs {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (bId : Fin 4) (l : List (Fact α S.arity × Fact α S.arity))
    (hl1 : 1 ≤ l.length)
    (hedges : ∀ i (hi : i + 1 < l.length), MatchesUnord q (l[i]).1 (l[i + 1]).2)
    (cFact : Fact (SpliceDom α) S.arity) :
    let B := spliceBranchList htwd bId l hedges cFact
    B.length = 3 * (l.length - 1) + 1 ∧
    (B[0]'(by rw [spliceBranchList_length htwd bId l hl1 hedges cFact]; omega)).2 = cFact ∧
    (∀ h2 : 2 ≤ l.length,
      B[0]'(by rw [spliceBranchList_length htwd bId l hl1 hedges cFact]; omega) =
        ((mkEdgeSplicePreferBA htwd (bId, 0) (hedges 0 (by omega))).1.leftEnd, cFact) ∧
      B[3 * (l.length - 1)]'(by rw [spliceBranchList_length htwd bId l hl1 hedges cFact]; omega) =
        ((mkEdgeSplicePreferBA htwd (bId, l.length - 2)
            (hedges (l.length - 2) (by omega))).1.rightEnd,
          (mkEdgeSplicePreferBA htwd (bId, l.length - 2)
            (hedges (l.length - 2) (by omega))).1.rightEnd) ∧
      (∀ i (hi : i + 1 < l.length) (hpos : 0 < i),
        B[3 * i]'(by rw [spliceBranchList_length htwd bId l hl1 hedges cFact]; omega) =
          ((mkEdgeSplicePreferBA htwd (bId, i) (hedges i hi)).1.leftEnd,
            (mkEdgeSplicePreferBA htwd (bId, i - 1) (hedges (i - 1) (by omega))).1.rightEnd)) ∧
      (∀ i (hi : i + 1 < l.length),
        B[3 * i + 1]'(by rw [spliceBranchList_length htwd bId l hl1 hedges cFact]; omega) =
          ((mkEdgeSplicePreferBA htwd (bId, i) (hedges i hi)).1.m₁a,
            (mkEdgeSplicePreferBA htwd (bId, i) (hedges i hi)).1.m₁b)) ∧
      (∀ i (hi : i + 1 < l.length),
        B[3 * i + 2]'(by rw [spliceBranchList_length htwd bId l hl1 hedges cFact]; omega) =
          ((mkEdgeSplicePreferBA htwd (bId, i) (hedges i hi)).1.m₂a,
            (mkEdgeSplicePreferBA htwd (bId, i) (hedges i hi)).1.m₂b))) := by
  have hlenB := spliceBranchList_length htwd bId l hl1 hedges cFact
  have hmk_eq : ∀ {j k : ℕ} (hj : j + 1 < l.length) (hk : k + 1 < l.length), j = k →
      let a := (mkEdgeSplicePreferBA htwd (bId, j) (hedges j hj)).1
      let b := (mkEdgeSplicePreferBA htwd (bId, k) (hedges k hk)).1
      a.leftEnd = b.leftEnd ∧ a.rightEnd = b.rightEnd ∧
      a.m₁a = b.m₁a ∧ a.m₁b = b.m₁b ∧ a.m₂a = b.m₂a ∧ a.m₂b = b.m₂b := by
    rintro j _ hj _ rfl; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hget : ∀ (h2 : 2 ≤ l.length) (k : ℕ) (hk : k < 3 * (l.length - 1) + 1),
      (spliceBranchList htwd bId l hedges cFact)[k]'(by omega) =
        if hlast : k = 3 * (l.length - 1) then
          ((mkEdgeSplicePreferBA htwd (bId, l.length - 2)
              (hedges (l.length - 2) (by omega))).1.rightEnd,
            (mkEdgeSplicePreferBA htwd (bId, l.length - 2)
              (hedges (l.length - 2) (by omega))).1.rightEnd)
        else if hi : k / 3 + 1 < l.length then
          if k % 3 = 0 then
            if hpos : 0 < k / 3 then
              ((mkEdgeSplicePreferBA htwd (bId, k / 3) (hedges (k / 3) hi)).1.leftEnd,
                (mkEdgeSplicePreferBA htwd (bId, k / 3 - 1)
                  (hedges (k / 3 - 1) (by omega))).1.rightEnd)
            else ((mkEdgeSplicePreferBA htwd (bId, k / 3) (hedges (k / 3) hi)).1.leftEnd, cFact)
          else if k % 3 = 1 then
            ((mkEdgeSplicePreferBA htwd (bId, k / 3) (hedges (k / 3) hi)).1.m₁a,
              (mkEdgeSplicePreferBA htwd (bId, k / 3) (hedges (k / 3) hi)).1.m₁b)
          else
            ((mkEdgeSplicePreferBA htwd (bId, k / 3) (hedges (k / 3) hi)).1.m₂a,
              (mkEdgeSplicePreferBA htwd (bId, k / 3) (hedges (k / 3) hi)).1.m₂b)
        else (cFact, cFact) := by
    intro h2 k hk
    have hnot1 : ¬(l.length ≤ 1) := by omega
    simp only [spliceBranchList, hnot1, ↓reduceDIte, List.getElem_map]
    have hrg : (List.range (3 * (l.length - 1) + 1))[k]'(by simp; omega) = k :=
      List.getElem_range (by simp; omega)
    generalize (List.range (3 * (l.length - 1) + 1))[k]'(by simp; omega) = m at hrg ⊢
    subst hrg; rfl
  refine ⟨hlenB, ?_, ?_⟩
  · by_cases h2 : 2 ≤ l.length
    · rw [hget h2 0 (by omega)]
      have hne : (0 : ℕ) ≠ 3 * (l.length - 1) := by omega
      have hlt : (0 : ℕ) + 1 < l.length := by omega
      simp [hne, hlt]
    · have h1 : l.length ≤ 1 := by omega
      simp [spliceBranchList, h1]
  · intro h2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hget h2 0 (by omega)]
      have hne : (0 : ℕ) ≠ 3 * (l.length - 1) := by omega
      have hlt : (0 : ℕ) + 1 < l.length := by omega
      simp [hne, hlt]
    · rw [hget h2 (3 * (l.length - 1)) (by omega)]
      simp
    · intro i hi hpos
      rw [hget h2 (3 * i) (by omega)]
      have hne : 3 * i ≠ 3 * (l.length - 1) := by omega
      have hdiv : 3 * i / 3 = i := by omega
      have hlt' : 3 * i / 3 + 1 < l.length := by omega
      have hpos' : 0 < 3 * i / 3 := by omega
      have hmod : 3 * i % 3 = 0 := by omega
      simp only [hne, ↓reduceDIte, hlt', hmod, ↓reduceIte, hpos']
      exact Prod.ext (hmk_eq hlt' hi hdiv).1 (hmk_eq (by omega) (by omega) (by omega)).2.1
    · intro i hi
      rw [hget h2 (3 * i + 1) (by omega)]
      have hne : 3 * i + 1 ≠ 3 * (l.length - 1) := by omega
      have hdiv : (3 * i + 1) / 3 = i := by omega
      have hlt' : (3 * i + 1) / 3 + 1 < l.length := by omega
      have hmod : (3 * i + 1) % 3 = 1 := by omega
      simp only [hne, ↓reduceDIte, hlt', hmod, ↓reduceIte]
      exact Prod.ext (hmk_eq hlt' hi hdiv).2.2.1 (hmk_eq hlt' hi hdiv).2.2.2.1
    · intro i hi
      rw [hget h2 (3 * i + 2) (by omega)]
      have hne : 3 * i + 2 ≠ 3 * (l.length - 1) := by omega
      have hdiv : (3 * i + 2) / 3 = i := by omega
      have hlt' : (3 * i + 2) / 3 + 1 < l.length := by omega
      have hmod : (3 * i + 2) % 3 = 2 := by omega
      simp only [hne, ↓reduceDIte, hlt', hmod, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      exact Prod.ext (hmk_eq hlt' hi hdiv).2.2.2.2.1 (hmk_eq hlt' hi hdiv).2.2.2.2.2

theorem spliceBranchList_bkey {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (bId : Fin 4) (l : List (Fact α S.arity × Fact α S.arity))
    (hl1 : 1 ≤ l.length)
    (hedges : ∀ i (hi : i + 1 < l.length), MatchesUnord q (l[i]).1 (l[i + 1]).2)
    (cFact : Fact (SpliceDom α) S.arity)
    (hcKey : bkey S cFact = Sum.inl ∘ bkey S (l[0]'(by omega)).2) :
    let B := spliceBranchList htwd bId l hedges cFact
    ∀ idx (hidx : idx < B.length),
    (idx % 3 = 0 ∧ bkey S (B[idx]).2 = Sum.inl ∘
      bkey S (l[idx / 3]'(by
        have hlen : B.length = 3 * (l.length - 1) + 1 :=
          spliceBranchList_length htwd bId l hl1 hedges cFact
        omega)).2) ∨
    (idx % 3 = 1 ∧ ∃ hi : idx / 3 + 1 < l.length,
      bkey S (B[idx]).2 =
        bkey S (mkEdgeSplicePreferBA htwd (bId, idx / 3) (hedges _ hi)).1.m₁b) ∨
    (idx % 3 = 2 ∧ ∃ hi : idx / 3 + 1 < l.length,
      bkey S (B[idx]).2 =
        bkey S (mkEdgeSplicePreferBA htwd (bId, idx / 3) (hedges _ hi)).1.m₂b) := by
  intro B idx hidx
  have hsp := spliceBranchList_specs htwd bId l hl1 hedges cFact
  have hlenB : B.length = 3 * (l.length - 1) + 1 := hsp.1
  by_cases h2 : 2 ≤ l.length
  · have hmod : idx % 3 = 0 ∨ idx % 3 = 1 ∨ idx % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2m
    · left; refine ⟨h0, ?_⟩
      by_cases hlast : idx = 3 * (l.length - 1)
      · subst hlast
        rw [(hsp.2.2 h2).2.1]
        have hdiv : 3 * (l.length - 1) / 3 = l.length - 1 := by omega
        have hsub : l.length - 2 + 1 = l.length - 1 := by omega
        simpa [hdiv, hsub] using
          (mkEdgeSplicePreferBA htwd (bId, l.length - 2) (hedges (l.length - 2) (by omega))).2.2.1
      · by_cases hpos : 0 < idx / 3
        · have hi : idx / 3 + 1 < l.length := by omega
          have heq : B[idx] = B[3 * (idx / 3)]'(by omega) := by congr 1; omega
          rw [heq, (hsp.2.2 h2).2.2.1 _ hi hpos]
          have hsub : idx / 3 - 1 + 1 = idx / 3 := by omega
          simpa [hsub] using
            (mkEdgeSplicePreferBA htwd (bId, idx / 3 - 1) (hedges (idx / 3 - 1) (by omega))).2.2.1
        · have hiz : idx / 3 = 0 := by omega
          have heq : B[idx] = B[0]'(by omega) := by congr 1; omega
          rw [heq, hsp.2.1]; simpa [hiz] using hcKey
    · right; left; refine ⟨h1, by omega, ?_⟩
      have hi : idx / 3 + 1 < l.length := by omega
      have heq : B[idx] = B[3 * (idx / 3) + 1]'(by omega) := by congr 1; omega
      rw [heq, (hsp.2.2 h2).2.2.2.1 _ hi]
    · right; right; refine ⟨h2m, by omega, ?_⟩
      have hi : idx / 3 + 1 < l.length := by omega
      have heq : B[idx] = B[3 * (idx / 3) + 2]'(by omega) := by congr 1; omega
      rw [heq, (hsp.2.2 h2).2.2.2.2 _ hi]
  · left
    have hidx0 : idx = 0 := by omega
    subst hidx0
    refine ⟨rfl, ?_⟩
    rw [hsp.2.1]; exact hcKey

theorem spliceBranchList_blocks_edges {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (bId : Fin 4) (l : List (Fact α S.arity × Fact α S.arity))
    (hl1 : 1 ≤ l.length)
    (hblks : ∀ i (hi : i < l.length), i + 1 < l.length →
      KeyEq S (l[i]).1 (l[i]).2 ∧ (l[i]).1 ≠ (l[i]).2)
    (hedges : ∀ i (hi : i + 1 < l.length), MatchesUnord q (l[i]).1 (l[i + 1]).2)
    (cFact : Fact (SpliceDom α) S.arity)
    (hcKey : bkey S cFact = Sum.inl ∘ bkey S (l[0]'(by omega)).2)
    (hcAv : ∀ i : ℕ, AvoidsEid (bId, i) cFact) :
    let B := spliceBranchList htwd bId l hedges cFact
    (∀ idx (hi : idx < B.length), idx + 1 < B.length →
      KeyEq S (B[idx]).1 (B[idx]).2 ∧ (B[idx]).1 ≠ (B[idx]).2) ∧
    (∀ idx (hi : idx + 1 < B.length), MatchesUnord q (B[idx]).1 (B[idx + 1]).2) := by
  intro B
  have hsp := spliceBranchList_specs htwd bId l hl1 hedges cFact
  have hlenB : B.length = 3 * (l.length - 1) + 1 := hsp.1
  refine ⟨fun idx hi hlt => ?_, fun idx hi => ?_⟩
  · have h2 : 2 ≤ l.length := by omega
    have hmod : idx % 3 = 0 ∨ idx % 3 = 1 ∨ idx % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2m
    · have hi3 : idx / 3 + 1 < l.length := by omega
      by_cases hpos : 0 < idx / 3
      · have heq : B[idx] = B[3 * (idx / 3)]'(by omega) := by congr 1; omega
        rw [heq, (hsp.2.2 h2).2.2.1 _ hi3 hpos]
        have hblk := hblks (idx / 3) (by omega) hi3
        refine ⟨?_, ?_⟩
        · change bkey S _ = bkey S _
          rw [(mkEdgeSplicePreferBA htwd (bId, idx / 3) (hedges _ hi3)).2.1,
            (mkEdgeSplicePreferBA htwd (bId, idx / 3 - 1) (hedges _ (by omega))).2.2.1]
          have hsub : idx / 3 - 1 + 1 = idx / 3 := by omega
          funext k; simp only [Function.comp_apply, hsub]
          exact congrArg Sum.inl (congrFun hblk.1 k)
        · exact (edgeSplice_ends_ne_of_avoidsEid htwd _
            (edgeSplice_end_avoids_other_eid (by simp; omega) _).2.1).1
      · have hiz : idx / 3 = 0 := by omega
        have heq : B[idx] = B[0]'(by omega) := by congr 1; omega
        rw [heq, (hsp.2.2 h2).1]
        have hblk := hblks 0 (by omega) (by omega)
        refine ⟨?_, ?_⟩
        · change bkey S _ = bkey S _
          rw [(mkEdgeSplicePreferBA htwd (bId, 0) (hedges 0 (by omega))).2.1, hcKey]
          funext k; exact congrArg Sum.inl (congrFun hblk.1 k)
        · exact (edgeSplice_ends_ne_of_avoidsEid htwd _ (hcAv 0)).1
    · have hi3 : idx / 3 + 1 < l.length := by omega
      have heq : B[idx] = B[3 * (idx / 3) + 1]'(by omega) := by congr 1; omega
      rw [heq, (hsp.2.2 h2).2.2.2.1 _ hi3]
      have he := edgeSplice_edges (mkEdgeSplicePreferBA htwd (bId, idx / 3) (hedges _ hi3)).1
      exact ⟨he.2.2.2.1, he.2.2.2.2.1⟩
    · have hi3 : idx / 3 + 1 < l.length := by omega
      have heq : B[idx] = B[3 * (idx / 3) + 2]'(by omega) := by congr 1; omega
      rw [heq, (hsp.2.2 h2).2.2.2.2 _ hi3]
      have he := edgeSplice_edges (mkEdgeSplicePreferBA htwd (bId, idx / 3) (hedges _ hi3)).1
      exact ⟨he.2.2.2.2.2.1, he.2.2.2.2.2.2⟩
  · have h2 : 2 ≤ l.length := by omega
    have hmod : idx % 3 = 0 ∨ idx % 3 = 1 ∨ idx % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2m
    · have hi3 : idx / 3 + 1 < l.length := by omega
      have heq2 : B[idx + 1] = B[3 * (idx / 3) + 1]'(by omega) := by congr 1; omega
      rw [heq2, (hsp.2.2 h2).2.2.2.1 _ hi3]
      by_cases hpos : 0 < idx / 3
      · have heq1 : B[idx] = B[3 * (idx / 3)]'(by omega) := by congr 1; omega
        rw [heq1, (hsp.2.2 h2).2.2.1 _ hi3 hpos]
        exact (edgeSplice_edges _).1
      · have hiz : idx / 3 = 0 := by omega
        have heq1 : B[idx] = B[0]'(by omega) := by congr 1; omega
        rw [heq1, (hsp.2.2 h2).1]
        have hm1 : (mkEdgeSplicePreferBA htwd (bId, idx / 3) (hedges (idx / 3) hi3)).1.m₁b =
            (mkEdgeSplicePreferBA htwd (bId, 0) (hedges 0 (by omega))).1.m₁b := by
          have h' : ∀ {j k : ℕ} (hj : j + 1 < l.length) (hk : k + 1 < l.length), j = k →
              (mkEdgeSplicePreferBA htwd (bId, j) (hedges j hj)).1.m₁b =
              (mkEdgeSplicePreferBA htwd (bId, k) (hedges k hk)).1.m₁b := by
            rintro j _ hj _ rfl; rfl
          exact h' hi3 (by omega) hiz
        rw [hm1]
        exact (edgeSplice_edges _).1
    · have hi3 : idx / 3 + 1 < l.length := by omega
      have heq1 : B[idx] = B[3 * (idx / 3) + 1]'(by omega) := by congr 1; omega
      have heq2 : B[idx + 1] = B[3 * (idx / 3) + 2]'(by omega) := by congr 1; omega
      rw [heq1, heq2, (hsp.2.2 h2).2.2.2.1 _ hi3, (hsp.2.2 h2).2.2.2.2 _ hi3]
      exact (edgeSplice_edges _).2.1
    · have hi3 : idx / 3 + 1 < l.length := by omega
      have heq1 : B[idx] = B[3 * (idx / 3) + 2]'(by omega) := by congr 1; omega
      rw [heq1, (hsp.2.2 h2).2.2.2.2 _ hi3]
      by_cases hlast : idx + 1 = 3 * (l.length - 1)
      · have heq2 : B[idx + 1] = B[3 * (l.length - 1)]'(by omega) := by congr 1
        rw [heq2, (hsp.2.2 h2).2.1]
        have hid : idx / 3 = l.length - 2 := by omega
        have hm2 : (mkEdgeSplicePreferBA htwd (bId, idx / 3) (hedges (idx / 3) hi3)).1.m₂a =
            (mkEdgeSplicePreferBA htwd (bId, l.length - 2)
              (hedges (l.length - 2) (by omega))).1.m₂a := by
          have h' : ∀ {j k : ℕ} (hj : j + 1 < l.length) (hk : k + 1 < l.length), j = k →
              (mkEdgeSplicePreferBA htwd (bId, j) (hedges j hj)).1.m₂a =
              (mkEdgeSplicePreferBA htwd (bId, k) (hedges k hk)).1.m₂a := by
            rintro j _ hj _ rfl; rfl
          exact h' hi3 (by omega) hid
        rw [hm2]
        exact (edgeSplice_edges _).2.2.1
      · have hi3' : (idx / 3 + 1) + 1 < l.length := by omega
        have heq2 : B[idx + 1] = B[3 * (idx / 3 + 1)]'(by omega) := by congr 1; omega
        rw [heq2, (hsp.2.2 h2).2.2.1 _ hi3' (by omega)]
        exact (edgeSplice_edges _).2.2.1

theorem spliceBranchList_nodup {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (bId : Fin 4) (l : List (Fact α S.arity × Fact α S.arity))
    (hl1 : 1 ≤ l.length)
    (hedges : ∀ i (hi : i + 1 < l.length), MatchesUnord q (l[i]).1 (l[i + 1]).2)
    (cFact : Fact (SpliceDom α) S.arity)
    (hcKey : bkey S cFact = Sum.inl ∘ bkey S (l[0]'(by omega)).2)
    (hnd_orig : (l.map fun p => bkey S p.2).Nodup) :
    ((spliceBranchList htwd bId l hedges cFact).map fun p => bkey S p.2).Nodup := by
  have hnd_g := List.nodup_iff_injective_getElem.mp hnd_orig
  have hbk := spliceBranchList_bkey htwd bId l hl1 hedges cFact hcKey
  have hlenB := spliceBranchList_length htwd bId l hl1 hedges cFact
  rw [List.nodup_iff_injective_getElem]
  intro a b hab
  have ha_lt : a.1 < (spliceBranchList htwd bId l hedges cFact).length := by simpa using a.2
  have hb_lt : b.1 < (spliceBranchList htwd bId l hedges cFact).length := by simpa using b.2
  simp only [List.getElem_map] at hab
  rcases hbk a.1 ha_lt with ⟨ha0, hka⟩ | ⟨ha1, hia, hka⟩ | ⟨ha2, hia, hka⟩ <;>
  rcases hbk b.1 hb_lt with ⟨hb0, hkb⟩ | ⟨hb1, hib, hkb⟩ | ⟨hb2, hib, hkb⟩
  · rw [hka, hkb] at hab
    have hkeq : bkey S (l[a.1 / 3]'(by omega)).2 = bkey S (l[b.1 / 3]'(by omega)).2 :=
      funext fun i => Sum.inl.inj (congrFun hab i)
    have hdiv : a.1 / 3 = b.1 / 3 := by
      have := congrArg Fin.val (hnd_g (a₁ := ⟨a.1 / 3, by simp; omega⟩)
        (a₂ := ⟨b.1 / 3, by simp; omega⟩) (by simpa using hkeq))
      simpa using this
    exact Fin.ext (by omega)
  · rw [hka, hkb] at hab
    exact False.elim ((edgeSplice_mid_ne_origKey htwd _ _).2.1 hab.symm)
  · rw [hka, hkb] at hab
    exact False.elim ((edgeSplice_mid_ne_origKey htwd _ _).2.2.2 hab.symm)
  · rw [hka, hkb] at hab
    exact False.elim ((edgeSplice_mid_ne_origKey htwd _ _).2.1 hab)
  · rw [hka, hkb] at hab
    by_cases hdiv : a.1 / 3 = b.1 / 3
    · exact Fin.ext (by omega)
    · exact False.elim ((edgeSplice_mid_diff_eid htwd _ _ (by simp [hdiv])).2.2.2.2.1 hab)
  · rw [hka, hkb] at hab
    by_cases hdiv : a.1 / 3 = b.1 / 3
    · have hm1 : (mkEdgeSplicePreferBA htwd (bId, a.1 / 3) (hedges (a.1 / 3) hia)).1.m₁b =
          (mkEdgeSplicePreferBA htwd (bId, b.1 / 3) (hedges (b.1 / 3) hib)).1.m₁b := by
        have h' : ∀ {j k : ℕ} (hj : j + 1 < l.length) (hk : k + 1 < l.length), j = k →
            (mkEdgeSplicePreferBA htwd (bId, j) (hedges j hj)).1.m₁b =
            (mkEdgeSplicePreferBA htwd (bId, k) (hedges k hk)).1.m₁b := by
          rintro j _ hj _ rfl; rfl
        exact h' hia hib hdiv
      rw [hm1] at hab
      exact False.elim ((edgeSplice_mid_same_eid htwd _).2 hab)
    · exact False.elim ((edgeSplice_mid_diff_eid htwd _ _ (by simp [hdiv])).2.2.2.2.2.1 hab)
  · rw [hka, hkb] at hab
    exact False.elim ((edgeSplice_mid_ne_origKey htwd _ _).2.2.2 hab)
  · rw [hka, hkb] at hab
    by_cases hdiv : a.1 / 3 = b.1 / 3
    · have hm2 : (mkEdgeSplicePreferBA htwd (bId, a.1 / 3) (hedges (a.1 / 3) hia)).1.m₂b =
          (mkEdgeSplicePreferBA htwd (bId, b.1 / 3) (hedges (b.1 / 3) hib)).1.m₂b := by
        have h' : ∀ {j k : ℕ} (hj : j + 1 < l.length) (hk : k + 1 < l.length), j = k →
            (mkEdgeSplicePreferBA htwd (bId, j) (hedges j hj)).1.m₂b =
            (mkEdgeSplicePreferBA htwd (bId, k) (hedges k hk)).1.m₂b := by
          rintro j _ hj _ rfl; rfl
        exact h' hia hib hdiv
      rw [hm2] at hab
      exact False.elim ((edgeSplice_mid_same_eid htwd _).2 hab.symm)
    · exact False.elim ((edgeSplice_mid_diff_eid htwd _ _ (by simp [hdiv])).2.2.2.2.2.2.1 hab)
  · rw [hka, hkb] at hab
    by_cases hdiv : a.1 / 3 = b.1 / 3
    · exact Fin.ext (by omega)
    · exact False.elim ((edgeSplice_mid_diff_eid htwd _ _ (by simp [hdiv])).2.2.2.2.2.2.2.1 hab)

theorem spliceStemList_length {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (T : Tripath (α := α) q) :
    (spliceStemList htwd T).length = 3 * (T.stem.length - 1) + 1 := by
  simp [spliceStemList]

theorem spliceStemList_specs {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (T : Tripath (α := α) q) :
    (spliceStemList htwd T).length = 3 * (T.stem.length - 1) + 1 ∧
    (spliceStemList htwd T)[3 * (T.stem.length - 1)]'(by rw [spliceStemList_length]; omega) =
      (Sum.inl ∘ T.e,
        (mkEdgeSplicePreferAB htwd (0, T.stem.length - 2)
          (T.stem_edges (T.stem.length - 2) (by have := T.stem_len; omega))).1.rightEnd) ∧
    (spliceStemList htwd T)[0]'(by rw [spliceStemList_length]; omega) =
      ((mkEdgeSplicePreferAB htwd (0, 0)
          (T.stem_edges 0 (by have := T.stem_len; omega))).1.leftEnd,
        (mkEdgeSplicePreferAB htwd (0, 0)
          (T.stem_edges 0 (by have := T.stem_len; omega))).1.leftEnd) ∧
    (∀ i (hi : i + 1 < T.stem.length) (hpos : 0 < i),
      (spliceStemList htwd T)[3 * i]'(by rw [spliceStemList_length]; omega) =
        ((mkEdgeSplicePreferAB htwd (0, i) (T.stem_edges i hi)).1.leftEnd,
          (mkEdgeSplicePreferAB htwd (0, i - 1) (T.stem_edges (i - 1) (by omega))).1.rightEnd)) ∧
    (∀ i (hi : i + 1 < T.stem.length),
      (spliceStemList htwd T)[3 * i + 1]'(by rw [spliceStemList_length]; omega) =
        ((mkEdgeSplicePreferAB htwd (0, i) (T.stem_edges i hi)).1.m₁a,
          (mkEdgeSplicePreferAB htwd (0, i) (T.stem_edges i hi)).1.m₁b)) ∧
    (∀ i (hi : i + 1 < T.stem.length),
      (spliceStemList htwd T)[3 * i + 2]'(by rw [spliceStemList_length]; omega) =
        ((mkEdgeSplicePreferAB htwd (0, i) (T.stem_edges i hi)).1.m₂a,
          (mkEdgeSplicePreferAB htwd (0, i) (T.stem_edges i hi)).1.m₂b)) := by
  have hmS2 : 2 ≤ T.stem.length := T.stem_len
  have hmk_eq : ∀ {j k : ℕ} (hj : j + 1 < T.stem.length) (hk : k + 1 < T.stem.length), j = k →
      let a := (mkEdgeSplicePreferAB htwd (0, j) (T.stem_edges j hj)).1
      let b := (mkEdgeSplicePreferAB htwd (0, k) (T.stem_edges k hk)).1
      a.leftEnd = b.leftEnd ∧ a.rightEnd = b.rightEnd ∧
      a.m₁a = b.m₁a ∧ a.m₁b = b.m₁b ∧ a.m₂a = b.m₂a ∧ a.m₂b = b.m₂b := by
    rintro j _ hj _ rfl; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hget : ∀ k (hk : k < 3 * (T.stem.length - 1) + 1),
      (spliceStemList htwd T)[k]'(by rw [spliceStemList_length]; omega) =
        if hlast : k = 3 * (T.stem.length - 1) then
          (Sum.inl ∘ T.e,
            (mkEdgeSplicePreferAB htwd (0, T.stem.length - 2)
              (T.stem_edges (T.stem.length - 2) (by omega))).1.rightEnd)
        else if hi : k / 3 + 1 < T.stem.length then
          if k % 3 = 0 then
            if hpos : 0 < k / 3 then
              ((mkEdgeSplicePreferAB htwd (0, k / 3) (T.stem_edges (k / 3) hi)).1.leftEnd,
                (mkEdgeSplicePreferAB htwd (0, k / 3 - 1)
                  (T.stem_edges (k / 3 - 1) (by omega))).1.rightEnd)
            else ((mkEdgeSplicePreferAB htwd (0, k / 3) (T.stem_edges (k / 3) hi)).1.leftEnd,
              (mkEdgeSplicePreferAB htwd (0, k / 3) (T.stem_edges (k / 3) hi)).1.leftEnd)
          else if k % 3 = 1 then
            ((mkEdgeSplicePreferAB htwd (0, k / 3) (T.stem_edges (k / 3) hi)).1.m₁a,
              (mkEdgeSplicePreferAB htwd (0, k / 3) (T.stem_edges (k / 3) hi)).1.m₁b)
          else
            ((mkEdgeSplicePreferAB htwd (0, k / 3) (T.stem_edges (k / 3) hi)).1.m₂a,
              (mkEdgeSplicePreferAB htwd (0, k / 3) (T.stem_edges (k / 3) hi)).1.m₂b)
        else (Sum.inl ∘ T.e, Sum.inl ∘ T.e) := by
    intro k hk
    simp only [spliceStemList, List.getElem_map]
    have hrg : (List.range (3 * (T.stem.length - 1) + 1))[k]'(by simp; omega) = k :=
      List.getElem_range (by simp; omega)
    generalize (List.range (3 * (T.stem.length - 1) + 1))[k]'(by simp; omega) = m at hrg ⊢
    subst hrg; rfl
  refine ⟨spliceStemList_length htwd T, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hget (3 * (T.stem.length - 1)) (by omega)]; simp
  · rw [hget 0 (by omega)]
    have h0 : (0 : ℕ) ≠ 3 * (T.stem.length - 1) := by omega
    have h1 : (0 : ℕ) + 1 < T.stem.length := by omega
    simp [h0, h1]
  · intro i hi hpos
    rw [hget (3 * i) (by omega)]
    have hne : 3 * i ≠ 3 * (T.stem.length - 1) := by omega
    have hdiv : 3 * i / 3 = i := by omega
    have hlt' : 3 * i / 3 + 1 < T.stem.length := by omega
    have hpos' : 0 < 3 * i / 3 := by omega
    have hmod : 3 * i % 3 = 0 := by omega
    simp only [hne, ↓reduceDIte, hlt', hmod, ↓reduceIte, hpos']
    exact Prod.ext (hmk_eq hlt' hi hdiv).1 (hmk_eq (by omega) (by omega) (by omega)).2.1
  · intro i hi
    rw [hget (3 * i + 1) (by omega)]
    have hne : 3 * i + 1 ≠ 3 * (T.stem.length - 1) := by omega
    have hdiv : (3 * i + 1) / 3 = i := by omega
    have hlt' : (3 * i + 1) / 3 + 1 < T.stem.length := by omega
    have hmod : (3 * i + 1) % 3 = 1 := by omega
    simp only [hne, ↓reduceDIte, hlt', hmod, ↓reduceIte]
    exact Prod.ext (hmk_eq hlt' hi hdiv).2.2.1 (hmk_eq hlt' hi hdiv).2.2.2.1
  · intro i hi
    rw [hget (3 * i + 2) (by omega)]
    have hne : 3 * i + 2 ≠ 3 * (T.stem.length - 1) := by omega
    have hdiv : (3 * i + 2) / 3 = i := by omega
    have hlt' : (3 * i + 2) / 3 + 1 < T.stem.length := by omega
    have hmod : (3 * i + 2) % 3 = 2 := by omega
    simp only [hne, ↓reduceDIte, hlt', hmod, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
    exact Prod.ext (hmk_eq hlt' hi hdiv).2.2.2.2.1 (hmk_eq hlt' hi hdiv).2.2.2.2.2

end Papers.arxiv_2309_12059
