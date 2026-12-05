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
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Nodup

/-!
# Fundamental properties of two-way-det queries and tripaths

This file establishes `Lemma 7.1` (`lemma-key inclusion consequence`, `main.tex:641-653`) together
with core structural lemmas for `Tripath`, homomorphism / product functoriality of `MatchesPair`,
and domain-transport to `ℕ`.

## Main results

* `lemma_key_inclusion_consequence` (`Lemma 7.1` / `lemma-key inclusion consequence`): for any
  `TwoWayDet` query `q` and facts `a, b, c`, if `q(a, b)` then `q(a, c) → c ~ b` and
  `q(c, b) → c ~ a`.
* `twoWayDet_keyArity_pos`: every `TwoWayDet` query has `0 < S.keyArity`.
* `Tripath.isBranching_center`: the center `(T.d, T.e, T.f)` of any tripath is a branching triple.
* `Tripath.admitsTripath_of_exists`, `Tripath.admitsForkTripath_of_exists`, and
  `Tripath.admitsTriangleTripath_of_exists`: transporting any tripath over an arbitrary domain `α`
  to `ℕ`.
-/

public section

namespace Papers.arxiv_2309_12059

/-! ### `Lemma 7.1` (`lemma-key inclusion consequence`) -/

/-- `Lemma 7.1` (`lemma-key inclusion consequence`, `main.tex:641-653`): in a `TwoWayDet` query,
if `q(a, b)` holds, then any `c` with `q(a, c)` is key-equal to `b`, and any `c` with `q(c, b)`
is key-equal to `a`. -/
theorem lemma_key_inclusion_consequence {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {a b c : Fact α S.arity} (hab : MatchesPair q a b) :
    (MatchesPair q a c → KeyEq S c b) ∧ (MatchesPair q c b → KeyEq S c a) := by
  rcases hab with ⟨μ, hμA, hμB⟩
  refine ⟨fun ⟨ν, hνA, hνB⟩ => ?_, fun ⟨ν, hνA, hνB⟩ => ?_⟩
  · funext i
    have hmem : q.atomB ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ ∈ vars q.atomA :=
      htwd.2.2.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rcases Finset.mem_image.mp hmem with ⟨j, -, hj⟩
    simp only [bkey_apply]
    calc
      c ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩
        = ν (q.atomB ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩) := (hνB _).symm
      _ = ν (q.atomA j) := by rw [hj]
      _ = a j := hνA j
      _ = μ (q.atomA j) := (hμA j).symm
      _ = μ (q.atomB ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩) := by rw [hj]
      _ = b ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ := hμB _
  · funext i
    have hmem : q.atomA ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ ∈ vars q.atomB :=
      htwd.2.2.1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rcases Finset.mem_image.mp hmem with ⟨j, -, hj⟩
    simp only [bkey_apply]
    calc
      c ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩
        = ν (q.atomA ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩) := (hνA _).symm
      _ = ν (q.atomB j) := by rw [hj]
      _ = b j := hνB j
      _ = μ (q.atomB j) := (hμB j).symm
      _ = μ (q.atomA ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩) := by rw [hj]
      _ = a ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ := hμA _

theorem keyEq_right_of_twoWayDet {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {a b c : Fact α S.arity} (hab : MatchesPair q a b)
    (hac : MatchesPair q a c) : KeyEq S c b :=
  (lemma_key_inclusion_consequence htwd hab).1 hac

theorem keyEq_left_of_twoWayDet {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {a b c : Fact α S.arity} (hab : MatchesPair q a b)
    (hcb : MatchesPair q c b) : KeyEq S c a :=
  (lemma_key_inclusion_consequence htwd hab).2 hcb

theorem twoWayDet_keyArity_pos {S : Schema} {q : Query S} (htwd : TwoWayDet q) :
    0 < S.keyArity := by
  by_contra h0
  have hzero : S.keyArity = 0 := Nat.eq_zero_of_not_pos h0
  apply htwd.1
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨i, -, -⟩
  exact False.elim (Nat.not_lt_zero i.1 (hzero ▸ i.2))

theorem key_nonempty_of_keyArity_pos {α : Type*} [DecidableEq α] {S : Schema}
    (hpos : 0 < S.keyArity) (a : Fact α S.arity) : (key S a).Nonempty :=
  ⟨bkey S a ⟨0, hpos⟩, Finset.mem_image.mpr ⟨⟨0, hpos⟩, Finset.mem_univ _, rfl⟩⟩

theorem gSet_nonempty_of_keyArity_pos {α : Type*} [DecidableEq α] {S : Schema}
    (hpos : 0 < S.keyArity) (d e f : Fact α S.arity) : (gSet S d e f).Nonempty := by
  rcases gSet_mem_triple S d e f with h | h | h <;> rw [h]
  · exact key_nonempty_of_keyArity_pos hpos d
  · exact key_nonempty_of_keyArity_pos hpos e
  · exact key_nonempty_of_keyArity_pos hpos f

theorem card_key_le {α : Type*} [DecidableEq α] (S : Schema) (a : Fact α S.arity) :
    (key S a).card ≤ S.keyArity := by
  calc
    (key S a).card ≤ (Finset.univ : Finset (Fin S.keyArity)).card := Finset.card_image_le
    _ = S.keyArity := by simp

theorem key_eq_of_keyEq {α : Type*} [DecidableEq α] {S : Schema} {a b : Fact α S.arity}
    (h : KeyEq S a b) : key S a = key S b :=
  h.key_eq

theorem gSet_congr {α : Type*} [DecidableEq α] {S : Schema}
    {d d' e e' f f' : Fact α S.arity}
    (hd : KeyEq S d d') (he : KeyEq S e e') (hf : KeyEq S f f') :
    gSet S d e f = gSet S d' e' f' :=
  gSet_eq_of_key_eq (key_eq_of_keyEq hd) (key_eq_of_keyEq he) (key_eq_of_keyEq hf)

/-! ### Homomorphism and product functoriality of `MatchesPair` -/

theorem matchesUnord_swap_iff {α : Type*} {S : Schema} {q : Query S} {a b : Fact α S.arity} :
    MatchesUnord q.swap a b ↔ MatchesUnord q a b := by
  simp [matchesUnord_iff, matchesPair_swap_iff, or_comm]

theorem MatchesUnord.map {α β : Type*} {S : Schema} {q : Query S}
    (f : α → β) {a b : Fact α S.arity} (h : MatchesUnord q a b) :
    MatchesUnord q (f ∘ a) (f ∘ b) :=
  h.elim (fun h1 => Or.inl (matchesPair_map f h1)) (fun h2 => Or.inr (matchesPair_map f h2))

theorem matchesPair_map_iff {α β : Type*} {S : Schema} {q : Query S}
    {f : α → β} (hf : Function.Injective f) {a b : Fact α S.arity} :
    MatchesPair q (f ∘ a) (f ∘ b) ↔ MatchesPair q a b := by
  constructor
  · rintro ⟨μ, hA, hB⟩
    have hmem : ∀ v, v ∈ vars q.atomA ∨ v ∈ vars q.atomB → ∃ x : α, f x = μ v := by
      intro v hv
      rcases hv with h | h
      · rcases Finset.mem_image.mp h with ⟨i, -, rfl⟩
        exact ⟨a i, (hA i).symm⟩
      · rcases Finset.mem_image.mp h with ⟨i, -, rfl⟩
        exact ⟨b i, (hB i).symm⟩
    classical
    refine ⟨fun v => if hv : v ∈ vars q.atomA ∨ v ∈ vars q.atomB then (hmem v hv).choose
      else a ⟨0, S.arity_pos⟩, fun i => ?_, fun i => ?_⟩
    · have hi : q.atomA i ∈ vars q.atomA ∨ q.atomA i ∈ vars q.atomB :=
        Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      simp only [hi, ↓reduceDIte]
      exact hf ((hmem (q.atomA i) hi).choose_spec.trans (hA i))
    · have hi : q.atomB i ∈ vars q.atomA ∨ q.atomB i ∈ vars q.atomB :=
        Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      simp only [hi, ↓reduceDIte]
      exact hf ((hmem (q.atomB i) hi).choose_spec.trans (hB i))
  · exact matchesPair_map f

theorem matchesPair_prod_iff {α β : Type*} {S : Schema} {q : Query S}
    {a₁ a₂ : Fact α S.arity} {b₁ b₂ : Fact β S.arity} :
    MatchesPair q (fun i => (a₁ i, b₁ i)) (fun i => (a₂ i, b₂ i)) ↔
      MatchesPair q a₁ a₂ ∧ MatchesPair q b₁ b₂ := by
  constructor
  · rintro ⟨μ, hA, hB⟩
    exact ⟨⟨Prod.fst ∘ μ, fun i => congrArg Prod.fst (hA i), fun i => congrArg Prod.fst (hB i)⟩,
      ⟨Prod.snd ∘ μ, fun i => congrArg Prod.snd (hA i), fun i => congrArg Prod.snd (hB i)⟩⟩
  · rintro ⟨⟨μ₁, hA₁, hB₁⟩, ⟨μ₂, hA₂, hB₂⟩⟩
    exact ⟨fun v => (μ₁ v, μ₂ v), fun i => Prod.ext (hA₁ i) (hA₂ i),
      fun i => Prod.ext (hB₁ i) (hB₂ i)⟩

theorem keyEq_map_iff {α β : Type*} {S : Schema} {f : α → β} (hf : Function.Injective f)
    {a b : Fact α S.arity} : KeyEq S (f ∘ a) (f ∘ b) ↔ KeyEq S a b := by
  constructor
  · intro h
    funext i
    exact hf (congrFun h i)
  · intro h
    funext i
    exact congrArg f (congrFun h i)

theorem key_map {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Schema)
    (f : α → β) (a : Fact α S.arity) :
    key S (f ∘ a) = (key S a).image f :=
  key_map_comp S f a

theorem key_map_subset_iff {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Schema)
    {f : α → β} (hf : Function.Injective f) (a b : Fact α S.arity) :
    key S (f ∘ a) ⊆ key S (f ∘ b) ↔ key S a ⊆ key S b := by
  rw [key_map, key_map]
  exact Finset.image_subset_image_iff hf

theorem gSet_map {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Schema)
    {f : α → β} (hf : Function.Injective f) (d e f' : Fact α S.arity) :
    gSet S (f ∘ d) (f ∘ e) (f ∘ f') = (gSet S d e f').image f :=
  gSet_map_of_key_sub_iff S f
    (key_map_subset_iff S hf d e) (key_map_subset_iff S hf f' e)
    (key_map_subset_iff S hf d f') (key_map_subset_iff S hf f' d)

/-! ### `Tripath` membership, center, swap, and injective map helpers -/

namespace Tripath

private def stemFactsList {α : Type*} {S : Schema}
    (l : List (Fact α S.arity × Fact α S.arity)) : List (Fact α S.arity) :=
  match l with
  | [] => []
  | r :: rest => r.1 :: rest.flatMap fun p => [p.1, p.2]

private theorem mem_stemFacts_aux {α : Type*} {S : Schema} :
    ∀ (l : List (Fact α S.arity × Fact α S.arity)) (i : ℕ) (hi : i < l.length),
      (l[i]).1 ∈ stemFactsList l
  | [], _, hi => by simp at hi
  | r :: rest, 0, _ => List.mem_cons_self
  | r :: rest, i + 1, hi => by
    apply List.mem_cons_of_mem
    rw [List.mem_flatMap]
    exact ⟨rest[i]'(by simpa using hi), List.getElem_mem _, by simp⟩

private theorem mem_stemFacts_snd_aux {α : Type*} {S : Schema} :
    ∀ (l : List (Fact α S.arity × Fact α S.arity)) (i : ℕ) (hi : i < l.length), 0 < i →
      (l[i]).2 ∈ stemFactsList l
  | [], _, hi, _ => by simp at hi
  | _ :: _, 0, _, hpos => by omega
  | r :: rest, i + 1, hi, _ => by
    apply List.mem_cons_of_mem
    rw [List.mem_flatMap]
    exact ⟨rest[i]'(by simpa using hi), List.getElem_mem _, by simp⟩

theorem mem_stemFacts_fst {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) {i : ℕ} (hi : i < T.stem.length) :
    (T.stem[i]).1 ∈ T.stemFacts :=
  mem_stemFacts_aux T.stem i hi

theorem mem_stemFacts_snd {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) {i : ℕ} (hi : i < T.stem.length) (hpos : 0 < i) :
    (T.stem[i]).2 ∈ T.stemFacts :=
  mem_stemFacts_snd_aux T.stem i hi hpos

theorem mem_branchFacts_snd {α : Type*} {S : Schema} :
    ∀ (l : List (Fact α S.arity × Fact α S.arity)) (i : ℕ) (hi : i < l.length),
      (l[i]).2 ∈ branchFacts l
  | [], _, hi => by simp at hi
  | [_], 0, _ => by simp [branchFacts]
  | [_], _ + 1, hi => by simp at hi
  | _ :: q :: rest, 0, _ => by simp [branchFacts]
  | _ :: q :: rest, i + 1, hi => by
    simp only [branchFacts, List.mem_cons]
    right; right
    exact mem_branchFacts_snd (q :: rest) i (by simpa using hi)

theorem mem_branchFacts_fst {α : Type*} {S : Schema} :
    ∀ (l : List (Fact α S.arity × Fact α S.arity)) (i : ℕ) (hi : i + 1 < l.length),
      (l[i]'(by omega)).1 ∈ branchFacts l
  | [], _, hi => by simp at hi
  | [_], _, hi => by simp at hi
  | _ :: q :: rest, 0, _ => by simp [branchFacts]
  | _ :: q :: rest, i + 1, hi => by
    simp only [branchFacts, List.mem_cons]
    right; right
    exact mem_branchFacts_fst (q :: rest) i (by simpa using hi)

variable {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}

theorem u₀_mem_toDatabase (T : Tripath (α := α) q) : T.u₀ ∈ T.toDatabase :=
  T.mem_toDatabase_iff.mpr (Or.inl (T.mem_stemFacts_fst (i := 0) (by have := T.stem_len; omega)))

theorem e_mem_toDatabase (T : Tripath (α := α) q) : T.e ∈ T.toDatabase :=
  T.mem_toDatabase_iff.mpr
    (Or.inl (T.mem_stemFacts_fst (i := T.stem.length - 1) (by have := T.stem_len; omega)))

theorem d_mem_toDatabase (T : Tripath (α := α) q) : T.d ∈ T.toDatabase :=
  T.mem_toDatabase_iff.mpr
    (Or.inr (Or.inl (mem_branchFacts_snd T.leftBranch 0 (by have := T.left_len; omega))))

theorem u₁_mem_toDatabase (T : Tripath (α := α) q) : T.u₁ ∈ T.toDatabase :=
  T.mem_toDatabase_iff.mpr (Or.inr (Or.inl
    (mem_branchFacts_snd T.leftBranch (T.leftBranch.length - 1) (by have := T.left_len; omega))))

theorem f_mem_toDatabase (T : Tripath (α := α) q) : T.f ∈ T.toDatabase :=
  T.mem_toDatabase_iff.mpr
    (Or.inr (Or.inr (mem_branchFacts_snd T.rightBranch 0 (by have := T.right_len; omega))))

theorem u₂_mem_toDatabase (T : Tripath (α := α) q) : T.u₂ ∈ T.toDatabase :=
  T.mem_toDatabase_iff.mpr (Or.inr (Or.inr
    (mem_branchFacts_snd T.rightBranch (T.rightBranch.length - 1) (by have := T.right_len; omega))))

theorem isBranching_center (T : Tripath (α := α) q) : IsBranching q T.d T.e T.f := by
  have hse : bkey S T.e ∈ T.stem.map (fun p => bkey S p.1) :=
    List.mem_map.mpr ⟨T.stem[T.stem.length - 1]'(by have := T.stem_len; omega),
      List.getElem_mem _, rfl⟩
  have hld : bkey S T.d ∈ T.leftBranch.map (fun p => bkey S p.2) :=
    List.mem_map.mpr ⟨T.leftBranch[0]'(by have := T.left_len; omega),
      List.getElem_mem _, rfl⟩
  have hrf : bkey S T.f ∈ T.rightBranch.map (fun p => bkey S p.2) :=
    List.mem_map.mpr ⟨T.rightBranch[0]'(by have := T.right_len; omega),
      List.getElem_mem _, rfl⟩
  have hnd := T.keys_nodup
  rw [List.nodup_append, List.nodup_append] at hnd
  refine ⟨T.center_de, T.center_ef, ?_, ?_, ?_⟩
  · intro hde
    exact hnd.1.2.2 _ hse _ hld (Eq.symm hde)
  · intro hef
    exact hnd.2.2 _ (List.mem_append_left _ hse) _ hrf hef
  · intro hdf
    exact hnd.2.2 _ (List.mem_append_right _ hld) _ hrf hdf

/-- Map a tripath along an injective function `g : α → β`. -/
def map {β : Type*} [DecidableEq β] (T : Tripath (α := α) q) {g : α → β}
    (hg : Function.Injective g) : Tripath (α := β) q where
  stem := T.stem.map fun p => (g ∘ p.1, g ∘ p.2)
  leftBranch := T.leftBranch.map fun p => (g ∘ p.1, g ∘ p.2)
  rightBranch := T.rightBranch.map fun p => (g ∘ p.1, g ∘ p.2)
  stem_len := by simp [T.stem_len]
  left_len := by simp [T.left_len]
  right_len := by simp [T.right_len]
  stem_blocks i hi hpos := by
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    have h := T.stem_blocks i hi hpos
    exact ⟨(keyEq_map_iff hg).mpr h.1, fun heq => h.2 (funext fun j => hg (congrFun heq j))⟩
  left_blocks i hi hlt := by
    simp only [List.length_map] at hi hlt
    simp only [List.getElem_map]
    have h := T.left_blocks i hi hlt
    exact ⟨(keyEq_map_iff hg).mpr h.1, fun heq => h.2 (funext fun j => hg (congrFun heq j))⟩
  right_blocks i hi hlt := by
    simp only [List.length_map] at hi hlt
    simp only [List.getElem_map]
    have h := T.right_blocks i hi hlt
    exact ⟨(keyEq_map_iff hg).mpr h.1, fun heq => h.2 (funext fun j => hg (congrFun heq j))⟩
  keys_nodup := by
    have hinj : Function.Injective (fun k : Fin S.keyArity → α => g ∘ k) :=
      fun _ _ h => funext fun i => hg (congrFun h i)
    have hmap : ((T.stem.map fun p => (g ∘ p.1, g ∘ p.2)).map fun p => bkey S p.1) ++
        ((T.leftBranch.map fun p => (g ∘ p.1, g ∘ p.2)).map fun p => bkey S p.2) ++
        ((T.rightBranch.map fun p => (g ∘ p.1, g ∘ p.2)).map fun p => bkey S p.2) =
        ((T.stem.map fun p => bkey S p.1) ++ (T.leftBranch.map fun p => bkey S p.2) ++
          (T.rightBranch.map fun p => bkey S p.2)).map (fun k => g ∘ k) := by
      simp only [List.map_append, List.map_map, Function.comp_def, List.append_assoc]
      rfl
    rw [hmap]
    exact T.keys_nodup.map hinj
  stem_edges i hi := by
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact (T.stem_edges i hi).map g
  left_edges i hi := by
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact (T.left_edges i hi).map g
  right_edges i hi := by
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact (T.right_edges i hi).map g
  center_de := by
    simp only [List.length_map, List.getElem_map]
    exact matchesPair_map g T.center_de
  center_ef := by
    simp only [List.length_map, List.getElem_map]
    exact matchesPair_map g T.center_ef
  escape_root := by
    simp only [List.length_map, List.getElem_map, gSet_map S hg, key_map]
    rw [Finset.image_subset_image_iff hg]
    exact T.escape_root
  escape_left := by
    simp only [List.length_map, List.getElem_map, gSet_map S hg, key_map]
    rw [Finset.image_subset_image_iff hg]
    exact T.escape_left
  escape_right := by
    simp only [List.length_map, List.getElem_map, gSet_map S hg, key_map]
    rw [Finset.image_subset_image_iff hg]
    exact T.escape_right

theorem map_isForkTripath_iff {β : Type*} [DecidableEq β]
    (T : Tripath (α := α) q) {g : α → β} (hg : Function.Injective g) :
    (T.map hg).IsForkTripath ↔ T.IsForkTripath := by
  rw [isForkTripath_iff, isForkTripath_iff, f_eq_rightBranch_zero, d_eq_leftBranch_zero,
    f_eq_rightBranch_zero, d_eq_leftBranch_zero]
  simp only [Tripath.map, List.getElem_map]
  exact not_congr (matchesPair_map_iff hg)

theorem map_isTriangleTripath_iff {β : Type*} [DecidableEq β]
    (T : Tripath (α := α) q) {g : α → β} (hg : Function.Injective g) :
    (T.map hg).IsTriangleTripath ↔ T.IsTriangleTripath := by
  rw [isTriangleTripath_iff, isTriangleTripath_iff, f_eq_rightBranch_zero, d_eq_leftBranch_zero,
    f_eq_rightBranch_zero, d_eq_leftBranch_zero]
  simp only [Tripath.map, List.getElem_map]
  exact matchesPair_map_iff hg

/-- Every tripath over an arbitrary domain `α` can be re-encoded into a tripath over `ℕ` via a
finite injection of its active domain. -/
theorem exists_nat_tripath (T : Tripath (α := α) q) :
    ∃ T' : Tripath (α := ℕ) q,
      (T.IsForkTripath → T'.IsForkTripath) ∧ (T.IsTriangleTripath → T'.IsTriangleTripath) := by
  classical
  let pairs := T.stem ++ T.leftBranch ++ T.rightBranch
  let dom : Finset α :=
    pairs.toFinset.biUnion fun p =>
      (Finset.univ.image p.1) ∪ (Finset.univ.image p.2)
  let domList : List α := dom.toList
  have hmem_dom : ∀ p ∈ pairs, ∀ i : Fin S.arity, p.1 i ∈ dom ∧ p.2 i ∈ dom := by
    intro p hp i
    refine ⟨Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp,
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩,
      Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp,
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩⟩
  let enc : α → ℕ := fun x => domList.idxOf x
  have henc_inj : Set.InjOn enc (dom : Set α) := by
    intro x hx y hy hxy
    have hx' : x ∈ domList := Finset.mem_toList.mpr hx
    have hy' : y ∈ domList := Finset.mem_toList.mpr hy
    have hlt1 : domList.idxOf x < domList.length := List.idxOf_lt_length_iff.mpr hx'
    have hlt2 : domList.idxOf y < domList.length := List.idxOf_lt_length_iff.mpr hy'
    calc
      x = domList[domList.idxOf x]'hlt1 := (List.getElem_idxOf hlt1).symm
      _ = domList[domList.idxOf y]'hlt2 := by simp [enc] at hxy; simp [hxy]
      _ = y := List.getElem_idxOf hlt2
  let factEnc : Fact α S.arity → Fact ℕ S.arity := fun a => enc ∘ a
  have hkey_inj : ∀ a b : Fact α S.arity,
      (∀ i, a i ∈ dom) → (∀ i, b i ∈ dom) →
      (KeyEq S (factEnc a) (factEnc b) ↔ KeyEq S a b) := by
    intro a b ha hb
    constructor
    · intro h
      funext i
      exact henc_inj (ha _) (hb _) (congrFun h i)
    · intro h
      funext i
      exact congrArg enc (congrFun h i)
  have hsub_iff : ∀ a b : Fact α S.arity,
      (∀ i, a i ∈ dom) → (∀ i, b i ∈ dom) →
      (key S (factEnc a) ⊆ key S (factEnc b) ↔ key S a ⊆ key S b) := by
    intro a b ha hb
    constructor
    · intro h x hx
      rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
      have hmem : enc (bkey S a i) ∈ key S (factEnc b) :=
        h (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      rcases Finset.mem_image.mp hmem with ⟨j, -, hj⟩
      have heq : bkey S b j = bkey S a i := henc_inj (hb _) (ha _) hj
      rw [← heq]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    · intro h y hy
      rcases Finset.mem_image.mp hy with ⟨i, -, rfl⟩
      have hmem : bkey S a i ∈ key S b := h (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      rcases Finset.mem_image.mp hmem with ⟨j, -, hj⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, congrArg enc hj⟩
  have hgSet_eq : ∀ d e f : Fact α S.arity,
      (∀ i, d i ∈ dom) → (∀ i, e i ∈ dom) → (∀ i, f i ∈ dom) →
      gSet S (factEnc d) (factEnc e) (factEnc f) = (gSet S d e f).image enc := by
    intro d e f hd he hf
    exact gSet_map_of_key_sub_iff S enc
      (hsub_iff d e hd he) (hsub_iff f e hf he) (hsub_iff d f hd hf) (hsub_iff f d hf hd)
  have hstem_dom : ∀ i (hi : i < T.stem.length),
      (∀ j, (T.stem[i]).1 j ∈ dom) ∧ (∀ j, (T.stem[i]).2 j ∈ dom) := by
    intro i hi
    have hp : T.stem[i] ∈ pairs :=
      List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem hi))
    exact ⟨fun j => (hmem_dom _ hp j).1, fun j => (hmem_dom _ hp j).2⟩
  have hleft_dom : ∀ i (hi : i < T.leftBranch.length),
      (∀ j, (T.leftBranch[i]).1 j ∈ dom) ∧ (∀ j, (T.leftBranch[i]).2 j ∈ dom) := by
    intro i hi
    have hp : T.leftBranch[i] ∈ pairs :=
      List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem hi))
    exact ⟨fun j => (hmem_dom _ hp j).1, fun j => (hmem_dom _ hp j).2⟩
  have hright_dom : ∀ i (hi : i < T.rightBranch.length),
      (∀ j, (T.rightBranch[i]).1 j ∈ dom) ∧ (∀ j, (T.rightBranch[i]).2 j ∈ dom) := by
    intro i hi
    have hp : T.rightBranch[i] ∈ pairs :=
      List.mem_append_right _ (List.getElem_mem hi)
    exact ⟨fun j => (hmem_dom _ hp j).1, fun j => (hmem_dom _ hp j).2⟩
  let T' : Tripath (α := ℕ) q := {
    stem := T.stem.map fun p => (factEnc p.1, factEnc p.2)
    leftBranch := T.leftBranch.map fun p => (factEnc p.1, factEnc p.2)
    rightBranch := T.rightBranch.map fun p => (factEnc p.1, factEnc p.2)
    stem_len := by simp [T.stem_len]
    left_len := by simp [T.left_len]
    right_len := by simp [T.right_len]
    stem_blocks := fun i hi hpos => by
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      have h := T.stem_blocks i hi hpos
      have hd := hstem_dom i hi
      exact ⟨(hkey_inj _ _ hd.1 hd.2).mpr h.1,
        fun heq => h.2 (funext fun j => henc_inj (hd.1 j) (hd.2 j) (congrFun heq j))⟩
    left_blocks := fun i hi hlt => by
      simp only [List.length_map] at hi hlt
      simp only [List.getElem_map]
      have h := T.left_blocks i hi hlt
      have hd := hleft_dom i hi
      exact ⟨(hkey_inj _ _ hd.1 hd.2).mpr h.1,
        fun heq => h.2 (funext fun j => henc_inj (hd.1 j) (hd.2 j) (congrFun heq j))⟩
    right_blocks := fun i hi hlt => by
      simp only [List.length_map] at hi hlt
      simp only [List.getElem_map]
      have h := T.right_blocks i hi hlt
      have hd := hright_dom i hi
      exact ⟨(hkey_inj _ _ hd.1 hd.2).mpr h.1,
        fun heq => h.2 (funext fun j => henc_inj (hd.1 j) (hd.2 j) (congrFun heq j))⟩
    keys_nodup := by
      have hmap : ((T.stem.map fun p => (factEnc p.1, factEnc p.2)).map fun p => bkey S p.1) ++
          ((T.leftBranch.map fun p => (factEnc p.1, factEnc p.2)).map fun p => bkey S p.2) ++
          ((T.rightBranch.map fun p => (factEnc p.1, factEnc p.2)).map fun p => bkey S p.2) =
          ((T.stem.map fun p => bkey S p.1) ++ (T.leftBranch.map fun p => bkey S p.2) ++
            (T.rightBranch.map fun p => bkey S p.2)).map (fun k => enc ∘ k) := by
        simp only [List.map_append, List.map_map, Function.comp_def, factEnc, List.append_assoc]
        rfl
      rw [hmap]
      apply List.Nodup.map_on _ T.keys_nodup
      intro k₁ hk₁ k₂ hk₂ heq
      have hdom : ∀ k ∈ (T.stem.map fun p => bkey S p.1) ++
          (T.leftBranch.map fun p => bkey S p.2) ++
          (T.rightBranch.map fun p => bkey S p.2), ∀ i : Fin S.keyArity, k i ∈ dom := by
        intro k hk i
        simp only [List.mem_append, List.mem_map] at hk
        rcases hk with (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
        · exact (hmem_dom p (List.mem_append_left _ (List.mem_append_left _ hp)) _).1
        · exact (hmem_dom p (List.mem_append_left _ (List.mem_append_right _ hp)) _).2
        · exact (hmem_dom p (List.mem_append_right _ hp) _).2
      funext i
      exact henc_inj (hdom k₁ hk₁ i) (hdom k₂ hk₂ i) (congrFun heq i)
    stem_edges := fun i hi => by
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (T.stem_edges i hi).map enc
    left_edges := fun i hi => by
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (T.left_edges i hi).map enc
    right_edges := fun i hi => by
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (T.right_edges i hi).map enc
    center_de := by
      simp only [List.length_map, List.getElem_map]
      exact matchesPair_map enc T.center_de
    center_ef := by
      simp only [List.length_map, List.getElem_map]
      exact matchesPair_map enc T.center_ef
    escape_root := by
      simp only [List.length_map, List.getElem_map]
      have hd := (hleft_dom 0 (by have := T.left_len; omega)).2
      have he := (hstem_dom (T.stem.length - 1) (by have := T.stem_len; omega)).1
      have hf := (hright_dom 0 (by have := T.right_len; omega)).2
      have hr := (hstem_dom 0 (by have := T.stem_len; omega)).1
      rw [hgSet_eq _ _ _ hd he hf]
      intro hsub
      apply T.escape_root
      intro x hx
      have hx' : enc x ∈ key S (factEnc (T.stem[0]'(by have := T.stem_len; omega)).1) :=
        hsub (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      rcases Finset.mem_image.mp hx' with ⟨j, -, hj⟩
      have hxdom : x ∈ dom := by
        rcases Finset.mem_image.mp (gSet_subset_key_e S _ _ _ hx) with ⟨i, -, rfl⟩
        exact he _
      have heq : bkey S (T.stem[0]'(by have := T.stem_len; omega)).1 j = x :=
        henc_inj (hr _) hxdom hj
      rw [← heq]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    escape_left := by
      simp only [List.length_map, List.getElem_map]
      have hd := (hleft_dom 0 (by have := T.left_len; omega)).2
      have he := (hstem_dom (T.stem.length - 1) (by have := T.stem_len; omega)).1
      have hf := (hright_dom 0 (by have := T.right_len; omega)).2
      have hl := (hleft_dom (T.leftBranch.length - 1) (by have := T.left_len; omega)).2
      rw [hgSet_eq _ _ _ hd he hf]
      intro hsub
      apply T.escape_left
      intro x hx
      have hx' : enc x ∈ key S (factEnc
          (T.leftBranch[T.leftBranch.length - 1]'(by have := T.left_len; omega)).2) :=
        hsub (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      rcases Finset.mem_image.mp hx' with ⟨j, -, hj⟩
      have hxdom : x ∈ dom := by
        rcases Finset.mem_image.mp (gSet_subset_key_e S _ _ _ hx) with ⟨i, -, rfl⟩
        exact he _
      have heq :
          bkey S (T.leftBranch[T.leftBranch.length - 1]'(by have := T.left_len; omega)).2 j = x :=
        henc_inj (hl _) hxdom hj
      rw [← heq]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    escape_right := by
      simp only [List.length_map, List.getElem_map]
      have hd := (hleft_dom 0 (by have := T.left_len; omega)).2
      have he := (hstem_dom (T.stem.length - 1) (by have := T.stem_len; omega)).1
      have hf := (hright_dom 0 (by have := T.right_len; omega)).2
      have hr := (hright_dom (T.rightBranch.length - 1) (by have := T.right_len; omega)).2
      rw [hgSet_eq _ _ _ hd he hf]
      intro hsub
      apply T.escape_right
      intro x hx
      have hx' : enc x ∈ key S (factEnc
          (T.rightBranch[T.rightBranch.length - 1]'(by have := T.right_len; omega)).2) :=
        hsub (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      rcases Finset.mem_image.mp hx' with ⟨j, -, hj⟩
      have hxdom : x ∈ dom := by
        rcases Finset.mem_image.mp (gSet_subset_key_e S _ _ _ hx) with ⟨i, -, rfl⟩
        exact he _
      have heq :
          bkey S (T.rightBranch[T.rightBranch.length - 1]'(by have := T.right_len; omega)).2 j =
            x := henc_inj (hr _) hxdom hj
      rw [← heq]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  }
  have hT'f : T'.f = factEnc T.f := by
    rw [T'.f_eq_rightBranch_zero, T.f_eq_rightBranch_zero]; simp [T']
  have hT'd : T'.d = factEnc T.d := by
    rw [T'.d_eq_leftBranch_zero, T.d_eq_leftBranch_zero]; simp [T']
  refine ⟨T', ?_, ?_⟩
  · intro hfork hmatch
    rw [hT'f, hT'd] at hmatch
    rcases hmatch with ⟨μ, hA, hB⟩
    apply hfork
    have hf := (hright_dom 0 (by have := T.right_len; omega)).2
    have hd := (hleft_dom 0 (by have := T.left_len; omega)).2
    have hmem : ∀ v, v ∈ vars q.atomA ∨ v ∈ vars q.atomB → ∃ x ∈ dom, enc x = μ v := by
      intro v hv
      rcases hv with h | h
      · rcases Finset.mem_image.mp h with ⟨i, -, rfl⟩
        exact ⟨T.f i, hf i, (hA i).symm⟩
      · rcases Finset.mem_image.mp h with ⟨i, -, rfl⟩
        exact ⟨T.d i, hd i, (hB i).symm⟩
    let x₀ : α := T.d ⟨0, S.arity_pos⟩
    refine ⟨fun v => if hv : v ∈ vars q.atomA ∨ v ∈ vars q.atomB then (hmem v hv).choose else x₀,
      fun i => ?_, fun i => ?_⟩
    · have hi : q.atomA i ∈ vars q.atomA ∨ q.atomA i ∈ vars q.atomB :=
        Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      simp only [hi, ↓reduceDIte]
      exact henc_inj (hmem _ hi).choose_spec.1 (hf i) ((hmem _ hi).choose_spec.2.trans (hA i))
    · have hi : q.atomB i ∈ vars q.atomA ∨ q.atomB i ∈ vars q.atomB :=
        Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      simp only [hi, ↓reduceDIte]
      exact henc_inj (hmem _ hi).choose_spec.1 (hd i) ((hmem _ hi).choose_spec.2.trans (hB i))
  · intro htri
    change MatchesPair q T'.f T'.d
    rw [hT'f, hT'd]
    exact matchesPair_map enc htri

theorem admitsTripath_of_exists (T : Tripath (α := α) q) : AdmitsTripath q :=
  ⟨(T.exists_nat_tripath).choose⟩

theorem admitsForkTripath_of_exists (T : Tripath (α := α) q) (hf : T.IsForkTripath) :
    AdmitsForkTripath q := by
  obtain ⟨T', h, -⟩ := T.exists_nat_tripath
  exact ⟨T', h hf⟩

theorem admitsTriangleTripath_of_exists (T : Tripath (α := α) q) (ht : T.IsTriangleTripath) :
    AdmitsTriangleTripath q := by
  obtain ⟨T', -, h⟩ := T.exists_nat_tripath
  exact ⟨T', h ht⟩

/-- Swapping `q = AB` to `q.swap = BA` swaps the left and right branches of a tripath. -/
@[expose] def swap (T : Tripath (α := α) q) : Tripath (α := α) q.swap where
  stem := T.stem
  leftBranch := T.rightBranch
  rightBranch := T.leftBranch
  stem_len := T.stem_len
  left_len := T.right_len
  right_len := T.left_len
  stem_blocks := T.stem_blocks
  left_blocks := T.right_blocks
  right_blocks := T.left_blocks
  keys_nodup := by
    have hnd := T.keys_nodup
    simp only [List.nodup_append] at hnd ⊢
    refine ⟨⟨hnd.1.1, hnd.2.1, fun a ha b hb => hnd.2.2 a (List.mem_append_left _ ha) b hb⟩,
      hnd.1.2.1, fun a ha b hb => ?_⟩
    rcases List.mem_append.mp ha with ha1 | ha2
    · exact hnd.1.2.2 a ha1 b hb
    · exact fun heq => hnd.2.2 b (List.mem_append_right _ hb) a ha2 heq.symm
  stem_edges i hi := matchesUnord_swap_iff.mpr (T.stem_edges i hi)
  left_edges i hi := matchesUnord_swap_iff.mpr (T.right_edges i hi)
  right_edges i hi := matchesUnord_swap_iff.mpr (T.left_edges i hi)
  center_de := matchesPair_swap_iff.mpr T.center_ef
  center_ef := matchesPair_swap_iff.mpr T.center_de
  escape_root := by
    rw [gSet_symm_df]
    exact T.escape_root
  escape_left := by
    rw [gSet_symm_df]
    exact T.escape_right
  escape_right := by
    rw [gSet_symm_df]
    exact T.escape_left

@[simp] theorem swap_stem (T : Tripath (α := α) q) : T.swap.stem = T.stem := rfl
@[simp] theorem swap_leftBranch (T : Tripath (α := α) q) : T.swap.leftBranch = T.rightBranch := rfl
@[simp] theorem swap_rightBranch (T : Tripath (α := α) q) : T.swap.rightBranch = T.leftBranch := rfl
@[simp] theorem swap_d (T : Tripath (α := α) q) : T.swap.d = T.f := rfl
@[simp] theorem swap_e (T : Tripath (α := α) q) : T.swap.e = T.e := rfl
@[simp] theorem swap_f (T : Tripath (α := α) q) : T.swap.f = T.d := rfl
@[simp] theorem swap_u₀ (T : Tripath (α := α) q) : T.swap.u₀ = T.u₀ := rfl
@[simp] theorem swap_u₁ (T : Tripath (α := α) q) : T.swap.u₁ = T.u₂ := rfl
@[simp] theorem swap_u₂ (T : Tripath (α := α) q) : T.swap.u₂ = T.u₁ := rfl

theorem swap_isForkTripath_iff (T : Tripath (α := α) q) :
    T.swap.IsForkTripath ↔ T.IsForkTripath := by
  rw [isForkTripath_iff, isForkTripath_iff, swap_f, swap_d, matchesPair_swap_iff]

theorem swap_isTriangleTripath_iff (T : Tripath (α := α) q) :
    T.swap.IsTriangleTripath ↔ T.IsTriangleTripath := by
  rw [isTriangleTripath_iff, isTriangleTripath_iff, swap_f, swap_d, matchesPair_swap_iff]

theorem swap_toDatabase (T : Tripath (α := α) q) : T.swap.toDatabase = T.toDatabase := by
  ext a
  simp only [mem_toDatabase_iff, swap_leftBranch, swap_rightBranch]
  have hs : T.swap.stemFacts = T.stemFacts := by
    cases h : T.stem with
    | nil => have := T.stem_len; simp [h] at this
    | cons r rest =>
      rw [stemFacts_eq_of_cons T h,
        stemFacts_eq_of_cons T.swap (show T.swap.stem = r :: rest by simp [h])]
  rw [hs]; tauto

end Tripath

end Papers.arxiv_2309_12059
