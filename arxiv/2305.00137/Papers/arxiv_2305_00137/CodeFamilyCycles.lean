module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Yang, Robert Calderbank,
   "Spatially-Coupled QLDPC Codes", arXiv:2305.00137 (v6), https://arxiv.org/abs/2305.00137,
   DOI: https://doi.org/10.22331/q-2025-04-07-1693. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00137.GradientOptimizationExpectation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Partitioning Decoding, Canonical Cycles, and Fast Modulo-10 Evaluators

Infrastructure supporting the machine-checked Table I and II verification in
`CodeFamilyTables.lean`, under standard Lean axioms:

1. **Partitioning decoding (`SC_QLDPC_QuantumJournal.tex:1374` footnote)**: `decodeEntry m₁ m₂ d`
   maps integers `0 ≤ d < (m₁ + 1) * (m₂ + 1)` to `(⌊d / (m₂ + 1)⌋, d mod (m₂ + 1))` in
   `Fin (m₁ + 1) × Fin (m₂ + 1)`.
2. **Comparison identity**: `lemma2N8Literal_add_eq_repaired` relates the literal eq. (61) and
   repaired Lemma 2 `N_8` counts via `248 * n_{4,0,0}^A * n_{4,0,0}^B` and `124 * s_{4,4}^{rep}`.
3. **Canonical unoriented cycle families (`allOnesC4Set`, `allOnesC6Set`, `allOnesC8ESSet`)**:
   explicit `Nodup` enumerations of unoriented 4-, 6-, and edge-simple 8-cycles on
   `allOnesMatrix 3 n`, paired with pure-`Nat` alternating-sum evaluator bridges.
-/

public section

namespace Papers.arxiv_2305_00137

open scoped BigOperators

/-! ### Section 1: Partitioning-Matrix Decoding (`SC_QLDPC_QuantumJournal.tex:1374`) -/

section PartitionDecode

/-- Decode an integer partitioning entry `d` into `Fin (m₁ + 1) × Fin (m₂ + 1)` via
`(⌊d / (m₂ + 1)⌋ mod (m₁ + 1), d mod (m₂ + 1))`, matching `SC_QLDPC_QuantumJournal.tex:1374`. -/
def decodeEntry (m₁ m₂ d : ℕ) : Fin (m₁ + 1) × Fin (m₂ + 1) :=
  (⟨(d / (m₂ + 1)) % (m₁ + 1), Nat.mod_lt _ (Nat.succ_pos m₁)⟩,
   ⟨d % (m₂ + 1), Nat.mod_lt _ (Nat.succ_pos m₂)⟩)

theorem decodeEntry_def (m₁ m₂ d : ℕ) :
    decodeEntry m₁ m₂ d =
      (⟨(d / (m₂ + 1)) % (m₁ + 1), Nat.mod_lt _ (Nat.succ_pos m₁)⟩,
       ⟨d % (m₂ + 1), Nat.mod_lt _ (Nat.succ_pos m₂)⟩) := by rfl

@[simp]
theorem decodeEntry_fst_val (m₁ m₂ d : ℕ) :
    (decodeEntry m₁ m₂ d).1.val = (d / (m₂ + 1)) % (m₁ + 1) := by rfl

@[simp]
theorem decodeEntry_snd_val (m₁ m₂ d : ℕ) :
    (decodeEntry m₁ m₂ d).2.val = d % (m₂ + 1) := by rfl

theorem decodeEntry_fst_val_of_lt {m₁ m₂ d : ℕ} (hd : d < (m₁ + 1) * (m₂ + 1)) :
    (decodeEntry m₁ m₂ d).1.val = d / (m₂ + 1) := by
  rw [decodeEntry_fst_val, Nat.mod_eq_of_lt]
  exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])

/-- Encode a pair `(i, j) : Fin (m₁ + 1) × Fin (m₂ + 1)` back to `{0, ..., (m₁+1)*(m₂+1) - 1}`. -/
def encodeEntry (m₁ m₂ : ℕ) (x : Fin (m₁ + 1) × Fin (m₂ + 1)) : ℕ :=
  x.1.val * (m₂ + 1) + x.2.val

theorem encodeEntry_def (m₁ m₂ : ℕ) (x : Fin (m₁ + 1) × Fin (m₂ + 1)) :
    encodeEntry m₁ m₂ x = x.1.val * (m₂ + 1) + x.2.val := by rfl

theorem encodeEntry_lt (m₁ m₂ : ℕ) (x : Fin (m₁ + 1) × Fin (m₂ + 1)) :
    encodeEntry m₁ m₂ x < (m₁ + 1) * (m₂ + 1) := by
  rw [encodeEntry_def]
  have h1 : x.1.val ≤ m₁ := Nat.le_of_lt_succ x.1.isLt
  have h2 : x.2.val < m₂ + 1 := x.2.isLt
  nlinarith

theorem decodeEntry_encodeEntry (m₁ m₂ : ℕ) (x : Fin (m₁ + 1) × Fin (m₂ + 1)) :
    decodeEntry m₁ m₂ (encodeEntry m₁ m₂ x) = x := by
  ext
  · rw [decodeEntry_fst_val_of_lt (encodeEntry_lt m₁ m₂ x), encodeEntry_def]
    have hdiv : (x.1.val * (m₂ + 1) + x.2.val) / (m₂ + 1) = x.1.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos m₂),
        Nat.div_eq_of_lt x.2.isLt, Nat.zero_add]
    exact hdiv
  · rw [decodeEntry_snd_val, encodeEntry_def, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt x.2.isLt]

theorem encodeEntry_decodeEntry_of_lt {m₁ m₂ d : ℕ} (hd : d < (m₁ + 1) * (m₂ + 1)) :
    encodeEntry m₁ m₂ (decodeEntry m₁ m₂ d) = d := by
  rw [encodeEntry_def, decodeEntry_fst_val_of_lt hd, decodeEntry_snd_val, Nat.mul_comm,
    Nat.div_add_mod]

/-- Decode an integer matrix `M` into a `Fin (m₁ + 1) × Fin (m₂ + 1)` partitioning matrix. -/
def partOfIntMatrix (m₁ m₂ : ℕ) {r n : ℕ} (M : Matrix (Fin r) (Fin n) ℕ) :
    Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)) :=
  Matrix.of fun i j ↦ decodeEntry m₁ m₂ (M i j)

theorem partOfIntMatrix_def (m₁ m₂ : ℕ) {r n : ℕ} (M : Matrix (Fin r) (Fin n) ℕ) :
    partOfIntMatrix m₁ m₂ M = Matrix.of fun i j ↦ decodeEntry m₁ m₂ (M i j) := by rfl

@[simp]
theorem partOfIntMatrix_apply (m₁ m₂ : ℕ) {r n : ℕ} (M : Matrix (Fin r) (Fin n) ℕ)
    (i : Fin r) (j : Fin n) :
    partOfIntMatrix m₁ m₂ M i j = decodeEntry m₁ m₂ (M i j) := by rfl

end PartitionDecode

/-! ### Section 2: General `List`-to-`Finset` Counting & `ZMod 10` Bridges -/

section ListCountBridges

private theorem nodup_flatMap_of_inj {α β : Type*} (l : List α) (f : α → List β)
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a₁ a₂ x, a₁ ∈ l → a₂ ∈ l → x ∈ f a₁ → x ∈ f a₂ → a₁ = a₂) :
    (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf, ?_⟩
  rw [List.pairwise_iff_get]
  intro i j hij x hx1 hx2
  exact absurd (hdisj _ _ x (List.get_mem _ _) (List.get_mem _ _) hx1 hx2)
    (hl.get_inj_iff.ne.mpr hij.ne)

private theorem countP_pmap_subtype {α : Type*} (l : List α) (p : α → Prop)
    (hp : ∀ x ∈ l, p x) (b : {x : α // p x} → Bool) (b₀ : α → Bool)
    (hb : ∀ x hx, b ⟨x, hx⟩ = b₀ x) :
    (l.pmap Subtype.mk hp).countP b = l.countP b₀ := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.pmap_cons, List.countP_cons, hb a (hp a (by simp))]
    rw [ih (fun x hx ↦ hp x (by simp [hx]))]

private theorem card_filter_toFinset_of_nodup {α : Type*} [DecidableEq α] (l : List α)
    (hl : l.Nodup) (q : α → Prop) [DecidablePred q] :
    (l.toFinset.filter q).card = l.countP (fun x ↦ decide (q x)) := by
  have h : l.toFinset.filter q = (l.filter (fun x ↦ decide (q x))).toFinset := by
    ext x; simp
  rw [h, List.toFinset_card_of_nodup (hl.filter _), List.countP_eq_length_filter]

private theorem card_filter_map_pmap {α β : Type*} (l : List α)
    (hl : l.Nodup) (p_valid : α → Prop) (hp : ∀ x ∈ l, p_valid x)
    [DecidableEq {x : α // p_valid x}]
    (f : {x : α // p_valid x} → β) (hf : Function.Injective f)
    (q : β → Prop) [DecidablePred q] (b : α → Bool)
    (hq : ∀ x (hx : p_valid x), decide (q (f ⟨x, hx⟩)) = b x) :
    (((l.pmap Subtype.mk hp).toFinset.map ⟨f, hf⟩).filter q).card = l.countP b := by
  rw [Finset.filter_map, Finset.card_map]
  have hnodup : (l.pmap Subtype.mk hp).Nodup :=
    hl.pmap (fun _ _ _ _ h ↦ congrArg Subtype.val h)
  rw [card_filter_toFinset_of_nodup _ hnodup]
  exact countP_pmap_subtype l p_valid hp _ b (fun x hx ↦ hq x hx)

private theorem card_map_pmap {α β : Type*} (l : List α)
    (hl : l.Nodup) (p_valid : α → Prop) (hp : ∀ x ∈ l, p_valid x)
    [DecidableEq {x : α // p_valid x}]
    (f : {x : α // p_valid x} → β) (hf : Function.Injective f) :
    ((l.pmap Subtype.mk hp).toFinset.map ⟨f, hf⟩).card = l.length := by
  have hnodup : (l.pmap Subtype.mk hp).Nodup :=
    hl.pmap (fun _ _ _ _ h ↦ congrArg Subtype.val h)
  rw [Finset.card_map, List.toFinset_card_of_nodup hnodup, List.length_pmap]

private theorem zmod10_sub_eq_natCast {a b K : ℕ} (hb : b ≤ 10 * K) :
    (((a : ℤ) - (b : ℤ)) : ZMod 10) = (((a + 10 * K - b : ℕ) % 10 : ℕ) : ZMod 10) := by
  have hle : b ≤ a + 10 * K := le_trans hb (Nat.le_add_left _ _)
  have hcast : ((a + 10 * K - b : ℕ) : ℤ) = (a : ℤ) + ((10 * K : ℕ) : ℤ) - (b : ℤ) := by
    omega
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul]
  simp only [CharP.cast_eq_zero, zero_mul, add_zero]
  push_cast
  ring

private theorem zmod10_natCast_eq_zero_iff {u : ℕ} :
    ((u : ℕ) : ZMod 10) = 0 ↔ u % 10 = 0 := by
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

private theorem zmod10_pair_eq_iff {u₁ u₂ : ℕ} (hu₁ : u₁ < 10) (hu₂ : u₂ < 10)
    (v : ZMod 10 × ZMod 10) :
    (((u₁ : ZMod 10), (u₂ : ZMod 10)) = v) ↔ (u₁, u₂) = (v.1.val, v.2.val) := by
  constructor
  · intro h
    have h1 : (u₁ : ZMod 10) = v.1 := congrArg Prod.fst h
    have h2 : (u₂ : ZMod 10) = v.2 := congrArg Prod.snd h
    exact Prod.ext
      (by rw [← h1, ZMod.val_natCast_of_lt hu₁])
      (by rw [← h2, ZMod.val_natCast_of_lt hu₂])
  · intro h
    have h1 : u₁ = v.1.val := congrArg Prod.fst h
    have h2 : u₂ = v.2.val := congrArg Prod.snd h
    exact Prod.ext
      (by rw [h1, ZMod.natCast_zmod_val])
      (by rw [h2, ZMod.natCast_zmod_val])

private theorem zmod10_neg_val (v : ZMod 10) : (-v).val = (10 - v.val) % 10 := by
  have hv : v.val < 10 := v.val_lt
  have hcast : (-v : ZMod 10) = (((10 - v.val : ℕ) % 10 : ℕ) : ZMod 10) := by
    rw [ZMod.natCast_mod, Nat.cast_sub hv.le, ZMod.natCast_self, ZMod.natCast_zmod_val,
      zero_sub]
  rw [hcast, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))]

/-- Algebraic identity connecting `lemma2N8Literal` and `lemma2N8Repaired`: summing over all
ordered `v ≠ (0, 0)` double-counts every cross pair relative to `lemma2N8Repaired`, leaving
`lemma2N8Literal + 248 * n_{4,0,0}^A * n_{4,0,0}^B = lemma2N8Repaired + 124 * s_{4,4}^{rep}`. -/
theorem lemma2N8Literal_add_eq_repaired {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (C4A : Finset (CycleCandidate A 2)) (C6A : Finset (CycleCandidate A 3))
    (C8A : Finset (CycleCandidate A 4)) (C4B : Finset (CycleCandidate B 2))
    (C6B : Finset (CycleCandidate B 3)) (C8B : Finset (CycleCandidate B 4))
    (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂]
    (PA : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (PB : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1))) :
    lemma2N8Literal C4A C6A C8A C4B C6B C8B L₁ L₂ PA PB +
        248 * countAltModVal C4A L₁ L₂ PA (0, 0) * countAltModVal C4B L₁ L₂ PB (0, 0) =
      lemma2N8Repaired C4A C6A C8A C4B C6B C8B L₁ L₂ PA PB +
        124 * ∑ v : ZMod L₁ × ZMod L₂,
          countAltModVal C4A L₁ L₂ PA v *
            (countAltModVal C4B L₁ L₂ PB v + countAltModVal C4B L₁ L₂ PB (-v)) := by
  let a : ZMod L₁ × ZMod L₂ → ℕ := countAltModVal C4A L₁ L₂ PA
  let b : ZMod L₁ × ZMod L₂ → ℕ := countAltModVal C4B L₁ L₂ PB
  have hneg : ∑ v : ZMod L₁ × ZMod L₂, a (-v) * (b v + b (-v)) =
      ∑ v : ZMod L₁ × ZMod L₂, a v * (b v + b (-v)) := by
    rw [← Equiv.sum_comp (Equiv.neg (ZMod L₁ × ZMod L₂))
      (fun v ↦ a v * (b v + b (-v)))]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [add_comm]
  have hfull : ∑ v : ZMod L₁ × ZMod L₂, (a v + a (-v)) * (b v + b (-v)) =
      2 * ∑ v : ZMod L₁ × ZMod L₂, a v * (b v + b (-v)) := by
    have hsplit : (∑ v : ZMod L₁ × ZMod L₂, (a v + a (-v)) * (b v + b (-v))) =
        (∑ v : ZMod L₁ × ZMod L₂, a v * (b v + b (-v))) +
          (∑ v : ZMod L₁ × ZMod L₂, a (-v) * (b v + b (-v))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hsplit, hneg]; ring
  have herase : 4 * a (0, 0) * b (0, 0) +
      ∑ v ∈ (Finset.univ.erase (0, 0) : Finset (ZMod L₁ × ZMod L₂)),
        (a v + a (-v)) * (b v + b (-v)) =
      2 * ∑ v : ZMod L₁ × ZMod L₂, a v * (b v + b (-v)) := by
    rw [← hfull, ← Finset.add_sum_erase _ _ (Finset.mem_univ ((0 : ZMod L₁), (0 : ZMod L₂)))]
    simp only [Prod.neg_mk, neg_zero]
    ring
  rw [lemma2N8Literal_def, lemma2N8Repaired_def]
  have hterm : 124 * (2 * a (0, 0) * b (0, 0) +
        ∑ v ∈ (Finset.univ.erase (0, 0) : Finset (ZMod L₁ × ZMod L₂)),
          (a v + a (-v)) * (b v + b (-v))) +
      248 * a (0, 0) * b (0, 0) =
      124 * ∑ v : ZMod L₁ × ZMod L₂, a v * (b v + b (-v)) +
        124 * ∑ v : ZMod L₁ × ZMod L₂, a v * (b v + b (-v)) := by
    calc 124 * (2 * a (0, 0) * b (0, 0) +
          ∑ v ∈ (Finset.univ.erase (0, 0) : Finset (ZMod L₁ × ZMod L₂)),
            (a v + a (-v)) * (b v + b (-v))) +
          248 * a (0, 0) * b (0, 0)
        = 124 * (4 * a (0, 0) * b (0, 0) +
            ∑ v ∈ (Finset.univ.erase (0, 0) : Finset (ZMod L₁ × ZMod L₂)),
              (a v + a (-v)) * (b v + b (-v))) := by ring
      _ = 124 * (2 * ∑ v : ZMod L₁ × ZMod L₂, a v * (b v + b (-v))) := by rw [herase]
      _ = 124 * ∑ v : ZMod L₁ × ZMod L₂, a v * (b v + b (-v)) +
            124 * ∑ v : ZMod L₁ × ZMod L₂, a v * (b v + b (-v)) := by ring
  dsimp only [a, b] at hterm
  linarith

end ListCountBridges

/-! ### Section 3: Canonical Unoriented Cycle Sets on `allOnesMatrix 3 n` -/

section CanonicalCycles

private theorem cand_nextIdx_eq {r n g : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B g) (k : Fin g) :
    C.nextIdx k = ⟨(k.val + 1) % g, Nat.mod_lt _ (by have := C.hg; omega)⟩ := rfl

private theorem cand_altSumInt_eq {r n g m : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B g) (P : Matrix (Fin r) (Fin n) (Fin (m + 1))) :
    C.altSumInt P = ∑ k : Fin g,
      (((P (C.rows k) (C.cols k) : ℕ) : ℤ) -
        ((P (C.rows k) (C.cols (C.nextIdx k)) : ℕ) : ℤ)) := rfl

private theorem vec3_0 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private theorem vec3_1 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private theorem vec3_2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl
private theorem vec4_0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private theorem vec4_1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private theorem vec4_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private theorem vec4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

/-- Tuple encoding an unoriented 4-cycle `(r₀ < r₁, c₀ < c₁)` on `allOnesMatrix 3 n`. -/
abbrev C4Tuple (n : ℕ) := Fin 3 × Fin 3 × Fin n × Fin n

/-- Raw list of all canonical 4-cycle tuples `(r₀ < r₁, c₀ < c₁)` on `allOnesMatrix 3 n`. -/
def c4RawList (n : ℕ) : List (C4Tuple n) :=
  ([(0, 1), (0, 2), (1, 2)] : List (Fin 3 × Fin 3)).flatMap fun r ↦
    (List.finRange n).flatMap fun c₀ ↦
      ((List.finRange n).filter (fun c₁ ↦ decide (c₀ < c₁))).map fun c₁ ↦
        (r.1, r.2, c₀, c₁)

private theorem c4RawList_nodup (n : ℕ) : (c4RawList n).Nodup := by
  apply nodup_flatMap_of_inj
  · decide
  · intro r _
    apply nodup_flatMap_of_inj (List.finRange n) _ (List.nodup_finRange n)
    · intro c₀ _
      refine ((List.nodup_finRange n).filter _).map ?_
      intro a b h; exact congrArg (fun t ↦ t.2.2.2) h
    · intro c₁ c₂ x _ _ hx1 hx2
      simp only [List.mem_map] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, heq⟩
      exact (congrArg (fun t ↦ t.2.2.1) heq).symm
  · intro r₁ r₂ x _ _ hx1 hx2
    simp only [List.mem_flatMap, List.mem_map] at hx1 hx2
    rcases hx1 with ⟨_, _, _, _, rfl⟩
    rcases hx2 with ⟨_, _, _, _, heq⟩
    exact Prod.ext (congrArg Prod.fst heq).symm (congrArg (fun t ↦ t.2.1) heq).symm

private theorem c4RawList_valid (n : ℕ) :
    ∀ t ∈ c4RawList n, t.1 < t.2.1 ∧ t.2.2.1 < t.2.2.2 := by
  intro t ht
  simp only [c4RawList, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with ⟨r, hr, c₀, _, c₁, ⟨_, hc01⟩, rfl⟩
  have hlt : c₀ < c₁ := by simpa using hc01
  rcases hr with rfl | rfl | rfl <;> exact ⟨by simp, hlt⟩

private def c4CandOf {n : ℕ} (t : {t : C4Tuple n // t.1 < t.2.1 ∧ t.2.2.1 < t.2.2.2}) :
    CycleCandidate (allOnesMatrix 3 n) 2 where
  hg := le_rfl
  cols := ![t.1.2.2.1, t.1.2.2.2]
  rows := ![t.1.1, t.1.2.1]
  cols_ne_next := fun k ↦ by
    have hlt := t.2.2
    fin_cases k <;> [exact hlt.ne; exact hlt.ne.symm]
  rows_ne_next := fun k ↦ by
    have hlt := t.2.1
    fin_cases k <;> [exact hlt.ne; exact hlt.ne.symm]
  edge_left := fun _ ↦ allOnesMatrix_apply _ _ _ _
  edge_right := fun _ ↦ allOnesMatrix_apply _ _ _ _

private theorem c4CandOf_inj {n : ℕ} : Function.Injective (@c4CandOf n) := by
  intro a b hab
  have hr0 : (c4CandOf a).rows 0 = (c4CandOf b).rows 0 := by rw [hab]
  have hr1 : (c4CandOf a).rows 1 = (c4CandOf b).rows 1 := by rw [hab]
  have hc0 : (c4CandOf a).cols 0 = (c4CandOf b).cols 0 := by rw [hab]
  have hc1 : (c4CandOf a).cols 1 = (c4CandOf b).cols 1 := by rw [hab]
  exact Subtype.ext (Prod.ext hr0 (Prod.ext hr1 (Prod.ext hc0 hc1)))

/-- Canonical finite set of unoriented 4-cycle candidates on `allOnesMatrix 3 n`. -/
def allOnesC4Set (n : ℕ) : Finset (CycleCandidate (allOnesMatrix 3 n) 2) :=
  ((c4RawList n).pmap Subtype.mk (c4RawList_valid n)).toFinset.map ⟨c4CandOf, c4CandOf_inj⟩

theorem allOnesC4Set_card (n : ℕ) : (allOnesC4Set n).card = (c4RawList n).length :=
  card_map_pmap _ (c4RawList_nodup n) _ (c4RawList_valid n) c4CandOf c4CandOf_inj

/-- Tuple encoding an unoriented 6-cycle `(c₀, c₁, c₂)` on `allOnesMatrix 3 n`
(`rows = ![0, 1, 2]`). -/
abbrev C6Tuple (n : ℕ) := Fin n × Fin n × Fin n

/-- Raw list of all canonical 6-cycle tuples `(c₀, c₁, c₂)` on `allOnesMatrix 3 n`. -/
def c6RawList (n : ℕ) : List (C6Tuple n) :=
  (List.finRange n).flatMap fun c₀ ↦
    ((List.finRange n).filter (fun c₁ ↦ decide (c₁ ≠ c₀))).flatMap fun c₁ ↦
      ((List.finRange n).filter (fun c₂ ↦ decide (c₂ ≠ c₀ ∧ c₂ ≠ c₁))).map fun c₂ ↦
        (c₀, c₁, c₂)

private theorem c6RawList_nodup (n : ℕ) : (c6RawList n).Nodup := by
  apply nodup_flatMap_of_inj (List.finRange n) _ (List.nodup_finRange n)
  · intro c₀ _
    apply nodup_flatMap_of_inj ((List.finRange n).filter _) _
      ((List.nodup_finRange n).filter _)
    · intro c₁ _
      refine ((List.nodup_finRange n).filter _).map ?_
      intro a b h; exact congrArg (fun t ↦ t.2.2) h
    · intro a b x _ _ hx1 hx2
      simp only [List.mem_map] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, heq⟩
      exact (congrArg (fun t ↦ t.2.1) heq).symm
  · intro a b x _ _ hx1 hx2
    simp only [List.mem_flatMap, List.mem_map] at hx1 hx2
    rcases hx1 with ⟨_, _, _, _, rfl⟩
    rcases hx2 with ⟨_, _, _, _, heq⟩
    exact (congrArg Prod.fst heq).symm

private theorem c6RawList_valid (n : ℕ) :
    ∀ t ∈ c6RawList n, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
  intro t ht
  simp only [c6RawList, List.mem_flatMap, List.mem_map, List.mem_filter] at ht
  rcases ht with ⟨c₀, _, c₁, ⟨_, hc10⟩, c₂, ⟨_, hc2⟩, rfl⟩
  have h10 : c₁ ≠ c₀ := by simpa using hc10
  have h201 : c₂ ≠ c₀ ∧ c₂ ≠ c₁ := by simpa using hc2
  exact ⟨h10.symm, h201.2.symm, h201.1⟩

private def c6CandOf {n : ℕ} (t : {t : C6Tuple n // t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1}) :
    CycleCandidate (allOnesMatrix 3 n) 3 where
  hg := by decide
  cols := ![t.1.1, t.1.2.1, t.1.2.2]
  rows := ![0, 1, 2]
  cols_ne_next := fun k ↦ by
    rcases t.2 with ⟨h01, h12, h20⟩
    fin_cases k <;> assumption
  rows_ne_next := fun k ↦ by fin_cases k <;> decide
  edge_left := fun _ ↦ allOnesMatrix_apply _ _ _ _
  edge_right := fun _ ↦ allOnesMatrix_apply _ _ _ _

private theorem c6CandOf_inj {n : ℕ} : Function.Injective (@c6CandOf n) := by
  intro a b hab
  have hc0 : (c6CandOf a).cols 0 = (c6CandOf b).cols 0 := by rw [hab]
  have hc1 : (c6CandOf a).cols 1 = (c6CandOf b).cols 1 := by rw [hab]
  have hc2 : (c6CandOf a).cols 2 = (c6CandOf b).cols 2 := by rw [hab]
  exact Subtype.ext (Prod.ext hc0 (Prod.ext hc1 hc2))

/-- Canonical finite set of unoriented 6-cycle candidates on `allOnesMatrix 3 n`. -/
def allOnesC6Set (n : ℕ) : Finset (CycleCandidate (allOnesMatrix 3 n) 3) :=
  ((c6RawList n).pmap Subtype.mk (c6RawList_valid n)).toFinset.map ⟨c6CandOf, c6CandOf_inj⟩

theorem allOnesC6Set_card (n : ℕ) : (allOnesC6Set n).card = (c6RawList n).length :=
  card_map_pmap _ (c6RawList_nodup n) _ (c6RawList_valid n) c6CandOf c6CandOf_inj

/-- Tuple `(r₀, r₁, r₃, c₀, c₁, c₂, c₃)` encoding an unoriented edge-simple 8-cycle candidate
`rows = ![r₀, r₁, r₀, r₃]`, `cols = ![c₀, c₁, c₂, c₃]` on `allOnesMatrix 3 n`. -/
abbrev C8Tuple (n : ℕ) := Fin 3 × Fin 3 × Fin 3 × Fin n × Fin n × Fin n × Fin n

/-- Raw list of all canonical edge-simple 8-cycle tuples on `allOnesMatrix 3 n`. -/
def c8RawList (n : ℕ) : List (C8Tuple n) :=
  ([(0, 1, 1), (0, 2, 2), (1, 2, 2), (0, 1, 2), (1, 0, 2), (2, 0, 1)] :
      List (Fin 3 × Fin 3 × Fin 3)).flatMap fun r ↦
    if r.2.1 = r.2.2 then
      (List.finRange n).flatMap fun c₀ ↦
        ((List.finRange n).filter (fun c₁ ↦ decide (c₀ < c₁))).flatMap fun c₁ ↦
          ((List.finRange n).filter (fun c₂ ↦ decide (c₀ < c₂ ∧ c₂ ≠ c₁))).flatMap fun c₂ ↦
            ((List.finRange n).filter (fun c₃ ↦
                decide (c₀ < c₃ ∧ c₃ ≠ c₁ ∧ c₃ ≠ c₂))).map fun c₃ ↦
              (r.1, r.2.1, r.2.2, c₀, c₁, c₂, c₃)
    else
      (List.finRange n).flatMap fun c₀ ↦
        ((List.finRange n).filter (fun c₃ ↦ decide (c₀ < c₃))).flatMap fun c₃ ↦
          ((List.finRange n).filter (fun c₁ ↦ decide (c₁ ≠ c₀ ∧ c₁ ≠ c₃))).flatMap fun c₁ ↦
            ((List.finRange n).filter (fun c₂ ↦
                decide (c₂ ≠ c₀ ∧ c₂ ≠ c₃ ∧ c₂ ≠ c₁))).map fun c₂ ↦
              (r.1, r.2.1, r.2.2, c₀, c₁, c₂, c₃)

private theorem c8RawList_nodup (n : ℕ) : (c8RawList n).Nodup := by
  apply nodup_flatMap_of_inj
  · decide
  · intro r _
    by_cases h : r.2.1 = r.2.2
    · simp only [h, ↓reduceIte]
      apply nodup_flatMap_of_inj (List.finRange n) _ (List.nodup_finRange n)
      · intro c₀ _
        apply nodup_flatMap_of_inj ((List.finRange n).filter _) _
          ((List.nodup_finRange n).filter _)
        · intro c₁ _
          apply nodup_flatMap_of_inj ((List.finRange n).filter _) _
            ((List.nodup_finRange n).filter _)
          · intro c₂ _
            refine ((List.nodup_finRange n).filter _).map ?_
            intro a b heq; exact congrArg (fun t ↦ t.2.2.2.2.2.2) heq
          · intro a b x _ _ hx1 hx2
            simp only [List.mem_map] at hx1 hx2
            rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, heq⟩
            exact (congrArg (fun t ↦ t.2.2.2.2.2.1) heq).symm
        · intro a b x _ _ hx1 hx2
          simp only [List.mem_flatMap, List.mem_map] at hx1 hx2
          rcases hx1 with ⟨_, _, _, _, rfl⟩; rcases hx2 with ⟨_, _, _, _, heq⟩
          exact (congrArg (fun t ↦ t.2.2.2.2.1) heq).symm
      · intro a b x _ _ hx1 hx2
        simp only [List.mem_flatMap, List.mem_map] at hx1 hx2
        rcases hx1 with ⟨_, _, _, _, _, _, rfl⟩
        rcases hx2 with ⟨_, _, _, _, _, _, heq⟩
        exact (congrArg (fun t ↦ t.2.2.2.1) heq).symm
    · simp only [h, ↓reduceIte]
      apply nodup_flatMap_of_inj (List.finRange n) _ (List.nodup_finRange n)
      · intro c₀ _
        apply nodup_flatMap_of_inj ((List.finRange n).filter _) _
          ((List.nodup_finRange n).filter _)
        · intro c₃ _
          apply nodup_flatMap_of_inj ((List.finRange n).filter _) _
            ((List.nodup_finRange n).filter _)
          · intro c₁ _
            refine ((List.nodup_finRange n).filter _).map ?_
            intro a b heq; exact congrArg (fun t ↦ t.2.2.2.2.2.1) heq
          · intro a b x _ _ hx1 hx2
            simp only [List.mem_map] at hx1 hx2
            rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, heq⟩
            exact (congrArg (fun t ↦ t.2.2.2.2.1) heq).symm
        · intro a b x _ _ hx1 hx2
          simp only [List.mem_flatMap, List.mem_map] at hx1 hx2
          rcases hx1 with ⟨_, _, _, _, rfl⟩; rcases hx2 with ⟨_, _, _, _, heq⟩
          exact (congrArg (fun t ↦ t.2.2.2.2.2.2) heq).symm
      · intro a b x _ _ hx1 hx2
        simp only [List.mem_flatMap, List.mem_map] at hx1 hx2
        rcases hx1 with ⟨_, _, _, _, _, _, rfl⟩
        rcases hx2 with ⟨_, _, _, _, _, _, heq⟩
        exact (congrArg (fun t ↦ t.2.2.2.1) heq).symm
  · intro a b x _ _ hx1 hx2
    have hmem : ∀ (r : Fin 3 × Fin 3 × Fin 3) (x : C8Tuple n), x ∈ (if r.2.1 = r.2.2 then
          (List.finRange n).flatMap fun c₀ ↦
            ((List.finRange n).filter (fun c₁ ↦ decide (c₀ < c₁))).flatMap fun c₁ ↦
              ((List.finRange n).filter (fun c₂ ↦ decide (c₀ < c₂ ∧ c₂ ≠ c₁))).flatMap fun c₂ ↦
                ((List.finRange n).filter (fun c₃ ↦
                    decide (c₀ < c₃ ∧ c₃ ≠ c₁ ∧ c₃ ≠ c₂))).map fun c₃ ↦
                  (r.1, r.2.1, r.2.2, c₀, c₁, c₂, c₃)
        else
          (List.finRange n).flatMap fun c₀ ↦
            ((List.finRange n).filter (fun c₃ ↦ decide (c₀ < c₃))).flatMap fun c₃ ↦
              ((List.finRange n).filter (fun c₁ ↦ decide (c₁ ≠ c₀ ∧ c₁ ≠ c₃))).flatMap fun c₁ ↦
                ((List.finRange n).filter (fun c₂ ↦
                    decide (c₂ ≠ c₀ ∧ c₂ ≠ c₃ ∧ c₂ ≠ c₁))).map fun c₂ ↦
                  (r.1, r.2.1, r.2.2, c₀, c₁, c₂, c₃)) →
        (x.1, x.2.1, x.2.2.1) = r := by
      intro r x hx
      split_ifs at hx <;>
        · simp only [List.mem_flatMap, List.mem_map] at hx
          rcases hx with ⟨_, _, _, _, _, _, _, _, rfl⟩; rfl
    exact (hmem a x hx1).symm.trans (hmem b x hx2)

private abbrev C8Valid {n : ℕ} (t : C8Tuple n) : Prop :=
  let (r₀, r₁, r₃, c₀, c₁, c₂, c₃) := t
  r₀ ≠ r₁ ∧ r₀ ≠ r₃ ∧ c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₀ ≠ c₃ ∧ c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃

private theorem c8RawList_valid (n : ℕ) : ∀ t ∈ c8RawList n, C8Valid t := by
  intro t ht
  simp only [c8RawList, List.mem_flatMap] at ht
  rcases ht with ⟨r, hr, hrt⟩
  have hrow : r.1 ≠ r.2.1 ∧ r.1 ≠ r.2.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  by_cases heq : r.2.1 = r.2.2
  · simp only [heq, ↓reduceIte, List.mem_flatMap, List.mem_map, List.mem_filter] at hrt
    rcases hrt with ⟨c₀, _, c₁, ⟨_, hc01⟩, c₂, ⟨_, hc02⟩, c₃, ⟨_, hc03⟩, rfl⟩
    have h01 : c₀ < c₁ := by simpa using hc01
    have h02 : c₀ < c₂ ∧ c₂ ≠ c₁ := by simpa using hc02
    have h03 : c₀ < c₃ ∧ c₃ ≠ c₁ ∧ c₃ ≠ c₂ := by simpa using hc03
    exact ⟨hrow.2, hrow.2, h01.ne, h02.1.ne, h03.1.ne, h02.2.symm, h03.2.1.symm, h03.2.2.symm⟩
  · simp only [heq, ↓reduceIte, List.mem_flatMap, List.mem_map, List.mem_filter] at hrt
    rcases hrt with ⟨c₀, _, c₃, ⟨_, hc03⟩, c₁, ⟨_, hc1⟩, c₂, ⟨_, hc2⟩, rfl⟩
    have h03 : c₀ < c₃ := by simpa using hc03
    have h1 : c₁ ≠ c₀ ∧ c₁ ≠ c₃ := by simpa using hc1
    have h2 : c₂ ≠ c₀ ∧ c₂ ≠ c₃ ∧ c₂ ≠ c₁ := by simpa using hc2
    exact ⟨hrow.1, hrow.2, h1.1.symm, h2.1.symm, h03.ne, h2.2.2.symm, h1.2, h2.2.1⟩

private def c8CandOf {n : ℕ} (t : {t : C8Tuple n // C8Valid t}) :
    CycleCandidate (allOnesMatrix 3 n) 4 where
  hg := by decide
  cols := ![t.1.2.2.2.1, t.1.2.2.2.2.1, t.1.2.2.2.2.2.1, t.1.2.2.2.2.2.2]
  rows := ![t.1.1, t.1.2.1, t.1.1, t.1.2.2.1]
  cols_ne_next := fun k ↦ by
    rcases t.2 with ⟨_, _, h01, _, h03, h12, _, h23⟩
    fin_cases k
    · exact h01
    · exact h12
    · exact h23
    · exact h03.symm
  rows_ne_next := fun k ↦ by
    rcases t.2 with ⟨hr01, hr03, _⟩
    fin_cases k
    · exact hr01
    · exact hr01.symm
    · exact hr03
    · exact hr03.symm
  edge_left := fun _ ↦ allOnesMatrix_apply _ _ _ _
  edge_right := fun _ ↦ allOnesMatrix_apply _ _ _ _

private theorem c8CandOf_inj {n : ℕ} : Function.Injective (@c8CandOf n) := by
  intro a b hab
  have hr0 : (c8CandOf a).rows 0 = (c8CandOf b).rows 0 := by rw [hab]
  have hr1 : (c8CandOf a).rows 1 = (c8CandOf b).rows 1 := by rw [hab]
  have hr3 : (c8CandOf a).rows 3 = (c8CandOf b).rows 3 := by rw [hab]
  have hc0 : (c8CandOf a).cols 0 = (c8CandOf b).cols 0 := by rw [hab]
  have hc1 : (c8CandOf a).cols 1 = (c8CandOf b).cols 1 := by rw [hab]
  have hc2 : (c8CandOf a).cols 2 = (c8CandOf b).cols 2 := by rw [hab]
  have hc3 : (c8CandOf a).cols 3 = (c8CandOf b).cols 3 := by rw [hab]
  exact Subtype.ext (Prod.ext hr0 (Prod.ext hr1 (Prod.ext hr3
    (Prod.ext hc0 (Prod.ext hc1 (Prod.ext hc2 hc3))))))

private instance instDecidableEqC8Valid (n : ℕ) :
    DecidableEq {t : C8Tuple n // C8Valid t}
  | ⟨(a1, a2, a3, a4, a5, a6, a7), ha⟩, ⟨(b1, b2, b3, b4, b5, b6, b7), hb⟩ =>
    if h1 : a1 = b1 then
      if h2 : a2 = b2 then
        if h3 : a3 = b3 then
          if h4 : a4 = b4 then
            if h5 : a5 = b5 then
              if h6 : a6 = b6 then
                if h7 : a7 = b7 then by
                  subst h1 h2 h3 h4 h5 h6 h7; exact isTrue rfl
                else isFalse fun e ↦ h7 (congrArg (fun x ↦ x.1.2.2.2.2.2.2) e)
              else isFalse fun e ↦ h6 (congrArg (fun x ↦ x.1.2.2.2.2.2.1) e)
            else isFalse fun e ↦ h5 (congrArg (fun x ↦ x.1.2.2.2.2.1) e)
          else isFalse fun e ↦ h4 (congrArg (fun x ↦ x.1.2.2.2.1) e)
        else isFalse fun e ↦ h3 (congrArg (fun x ↦ x.1.2.2.1) e)
      else isFalse fun e ↦ h2 (congrArg (fun x ↦ x.1.2.1) e)
    else isFalse fun e ↦ h1 (congrArg (fun x ↦ x.1.1) e)

/-- Canonical finite set of unoriented edge-simple 8-cycle candidates on `allOnesMatrix 3 n`. -/
def allOnesC8ESSet (n : ℕ) : Finset (CycleCandidate (allOnesMatrix 3 n) 4) :=
  ((c8RawList n).pmap Subtype.mk (c8RawList_valid n)).toFinset.map ⟨c8CandOf, c8CandOf_inj⟩

theorem allOnesC8ESSet_card (n : ℕ) : (allOnesC8ESSet n).card = (c8RawList n).length :=
  card_map_pmap _ (c8RawList_nodup n) _ (c8RawList_valid n) c8CandOf c8CandOf_inj

/-- Every candidate in `allOnesC8ESSet n` is edge-simple (`IsEdgeSimple`). -/
theorem allOnesC8ESSet_isEdgeSimple (n : ℕ) :
    ∀ C ∈ allOnesC8ESSet n, C.IsEdgeSimple := by
  intro C hC
  rw [allOnesC8ESSet, Finset.mem_map] at hC
  rcases hC with ⟨t, _, rfl⟩
  rcases t with ⟨⟨r₀, r₁, r₃, c₀, c₁, c₂, c₃⟩,
    ⟨hr01, hr03, hc01, hc02, hc03, hc12, hc13, hc23⟩⟩
  rw [CycleCandidate.isEdgeSimple_def]
  intro a b hab
  have hr : (c8CandOf ⟨(r₀, r₁, r₃, c₀, c₁, c₂, c₃),
      ⟨hr01, hr03, hc01, hc02, hc03, hc12, hc13, hc23⟩⟩).edgeList a =
      (c8CandOf ⟨(r₀, r₁, r₃, c₀, c₁, c₂, c₃),
      ⟨hr01, hr03, hc01, hc02, hc03, hc12, hc13, hc23⟩⟩).edgeList b := hab
  have hrow : ((c8CandOf ⟨(r₀, r₁, r₃, c₀, c₁, c₂, c₃),
      ⟨hr01, hr03, hc01, hc02, hc03, hc12, hc13, hc23⟩⟩).edgeList a).1.1 =
      ((c8CandOf ⟨(r₀, r₁, r₃, c₀, c₁, c₂, c₃),
      ⟨hr01, hr03, hc01, hc02, hc03, hc12, hc13, hc23⟩⟩).edgeList b).1.1 :=
    congrArg (fun e ↦ e.1.1) hr
  have hcol : ((c8CandOf ⟨(r₀, r₁, r₃, c₀, c₁, c₂, c₃),
      ⟨hr01, hr03, hc01, hc02, hc03, hc12, hc13, hc23⟩⟩).edgeList a).1.2 =
      ((c8CandOf ⟨(r₀, r₁, r₃, c₀, c₁, c₂, c₃),
      ⟨hr01, hr03, hc01, hc02, hc03, hc12, hc13, hc23⟩⟩).edgeList b).1.2 :=
    congrArg (fun e ↦ e.1.2) hr
  rcases a with a | a <;> rcases b with b | b <;>
    fin_cases a <;> fin_cases b <;>
    simp only [CycleCandidate.edgeList_inl, CycleCandidate.edgeList_inr,
      cand_nextIdx_eq, c8CandOf] at hrow hcol <;>
    first
    | rfl
    | exact absurd hcol hc01 | exact absurd hcol.symm hc01
    | exact absurd hcol hc02 | exact absurd hcol.symm hc02
    | exact absurd hcol hc03 | exact absurd hcol.symm hc03
    | exact absurd hcol hc12 | exact absurd hcol.symm hc12
    | exact absurd hcol hc13 | exact absurd hcol.symm hc13
    | exact absurd hcol hc23 | exact absurd hcol.symm hc23
    | exact absurd hrow hr01 | exact absurd hrow.symm hr01
    | exact absurd hrow hr03 | exact absurd hrow.symm hr03

private theorem c4RawList_length (n : ℕ) :
    (c4RawList n).length =
      (([(0, 1), (0, 2), (1, 2)] : List (Fin 3 × Fin 3)).map fun _ ↦
        ((List.finRange n).map fun c₀ ↦
          ((List.finRange n).filter (fun c₁ ↦ decide (c₀ < c₁))).length).sum).sum := by
  simp only [c4RawList, List.length_flatMap, List.length_map]

private theorem c6RawList_length (n : ℕ) :
    (c6RawList n).length =
      ((List.finRange n).map fun c₀ ↦
        (((List.finRange n).filter (fun c₁ ↦ decide (c₁ ≠ c₀))).map fun c₁ ↦
          ((List.finRange n).filter (fun c₂ ↦ decide (c₂ ≠ c₀ ∧ c₂ ≠ c₁))).length).sum).sum := by
  simp only [c6RawList, List.length_flatMap, List.length_map]

private theorem c8RawList_length (n : ℕ) :
    (c8RawList n).length =
      (([(0, 1, 1), (0, 2, 2), (1, 2, 2), (0, 1, 2), (1, 0, 2), (2, 0, 1)] :
          List (Fin 3 × Fin 3 × Fin 3)).map fun r ↦
        if r.2.1 = r.2.2 then
          ((List.finRange n).map fun c₀ ↦
            (((List.finRange n).filter (fun c₁ ↦ decide (c₀ < c₁))).map fun c₁ ↦
              (((List.finRange n).filter (fun c₂ ↦ decide (c₀ < c₂ ∧ c₂ ≠ c₁))).map fun c₂ ↦
                ((List.finRange n).filter (fun c₃ ↦
                  decide (c₀ < c₃ ∧ c₃ ≠ c₁ ∧ c₃ ≠ c₂))).length).sum).sum).sum
        else
          ((List.finRange n).map fun c₀ ↦
            (((List.finRange n).filter (fun c₃ ↦ decide (c₀ < c₃))).map fun c₃ ↦
              (((List.finRange n).filter (fun c₁ ↦ decide (c₁ ≠ c₀ ∧ c₁ ≠ c₃))).map fun c₁ ↦
                ((List.finRange n).filter (fun c₂ ↦
                  decide (c₂ ≠ c₀ ∧ c₂ ≠ c₃ ∧ c₂ ≠ c₁))).length).sum).sum).sum).sum := by
  simp only [c8RawList, List.length_flatMap]
  refine congrArg List.sum (List.map_congr_left fun r _ ↦ ?_)
  split_ifs <;> simp only [List.length_flatMap, List.length_map]

/-- Concrete sizes of the canonical cycle sets for `n = 7` and `n = 8`. -/
theorem allOnesCycleSet_cards :
    (allOnesC4Set 8).card = 84 ∧ (allOnesC6Set 8).card = 336 ∧
      (allOnesC8ESSet 8).card = 3780 ∧
    (allOnesC4Set 7).card = 63 ∧ (allOnesC6Set 7).card = 210 ∧
      (allOnesC8ESSet 7).card = 1890 := by
  simp only [allOnesC4Set_card, allOnesC6Set_card, allOnesC8ESSet_card,
    c4RawList_length, c6RawList_length, c8RawList_length]
  decide

end CanonicalCycles

/-! ### Section 4: Fast `Nat` Alternating-Sum Evaluators Modulo 10 -/

section FastEvaluators

/-- Recursive integer summation `∑_{j=0}^{k-1} f (i + j)` for kernel reduction. -/
@[expose] def sumLoop : ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, _, _ => 0
  | k + 1, i, f => f i + sumLoop k (i + 1) f

@[simp]
theorem sumLoop_zero (i : ℕ) (f : ℕ → ℕ) : sumLoop 0 i f = 0 := by rfl

@[simp]
theorem sumLoop_succ (k i : ℕ) (f : ℕ → ℕ) :
    sumLoop (k + 1) i f = f i + sumLoop k (i + 1) f := by rfl

private theorem sum_map_finRange_shift (n i : ℕ) (f : Fin n → ℕ) (g : ℕ → ℕ)
    (h : ∀ c : Fin n, f c = g (i + c.val)) :
    ((List.finRange n).map f).sum = sumLoop n i g := by
  induction n generalizing i with
  | zero => simp [sumLoop]
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, sumLoop,
      h 0, Fin.val_zero, add_zero]
    congr 1
    exact ih (i + 1) (f ∘ Fin.succ) fun c ↦ by
      simpa [Function.comp, Nat.add_assoc, Nat.add_comm 1 c.val] using h c.succ

private theorem countP_finRange_shift (n i : ℕ) (b : Fin n → Bool) (g : ℕ → Bool)
    (h : ∀ c : Fin n, b c = g (i + c.val)) :
    (List.finRange n).countP b = sumLoop n i (fun k ↦ if g k then 1 else 0) := by
  induction n generalizing i with
  | zero => simp [sumLoop]
  | succ n ih =>
    rw [List.finRange_succ, List.countP_cons, List.countP_map, sumLoop,
      h 0, Fin.val_zero, add_zero]
    rw [ih (i + 1) (b ∘ Fin.succ) fun c ↦ by
      simpa [Function.comp, Nat.add_assoc, Nat.add_comm 1 c.val] using h c.succ]
    cases g i <;> simp [Nat.add_comm]

private theorem sum_map_finRange {n : ℕ} (f : Fin n → ℕ) (g : ℕ → ℕ)
    (h : ∀ c : Fin n, f c = g c.val) :
    ((List.finRange n).map f).sum = sumLoop n 0 g :=
  sum_map_finRange_shift n 0 f g (fun c ↦ by simpa using h c)

private theorem sum_map_filter_list {α : Type*} (l : List α) (q : α → Bool) (f : α → ℕ) :
    ((l.filter q).map f).sum = (l.map fun c ↦ if q c then f c else 0).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases q a <;> simp [ih]

private theorem sumLoop_congr {n i : ℕ} {f₁ f₂ : ℕ → ℕ}
    (h : ∀ k < n, f₁ (i + k) = f₂ (i + k)) :
    sumLoop n i f₁ = sumLoop n i f₂ := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [sumLoop]
    have h0 : f₁ i = f₂ i := by simpa using h 0 (Nat.zero_lt_succ n)
    rw [h0]
    congr 1
    exact ih fun k hk ↦ by
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using h (k + 1) (Nat.succ_lt_succ hk)

private theorem countP_map_filter_finRange {α : Type*} (n : ℕ) (q : Fin n → Bool)
    (f : Fin n → α) (p : α → Bool) (g : ℕ → ℕ)
    (hg : ∀ c : Fin n, g c.val = if q c then (if p (f c) then 1 else 0) else 0) :
    (((List.finRange n).filter q).map f).countP p = sumLoop n 0 g := by
  rw [List.countP_map, List.countP_filter,
    countP_finRange_shift n 0 _ (fun k ↦ g k == 1) (fun c ↦ by
      simp only [Nat.zero_add, Function.comp, hg c]
      by_cases hq : q c = true <;> by_cases hp : p (f c) = true <;> simp [hq, hp])]
  refine sumLoop_congr fun k hk ↦ ?_
  have hc := hg ⟨k, hk⟩
  simp only [Nat.zero_add] at hc ⊢
  rw [hc]
  by_cases hq : q ⟨k, hk⟩ = true <;> by_cases hp : p (f ⟨k, hk⟩) = true <;> simp [hq, hp]

private theorem countP_flatMap_finRange {α : Type*} (n : ℕ) (f : Fin n → List α)
    (p : α → Bool) (g : ℕ → ℕ) (hg : ∀ c : Fin n, (f c).countP p = g c.val) :
    ((List.finRange n).flatMap f).countP p = sumLoop n 0 g := by
  rw [List.countP_flatMap]
  exact sum_map_finRange _ g hg

private theorem countP_flatMap_filter_finRange {α : Type*} (n : ℕ) (q : Fin n → Bool)
    (f : Fin n → List α) (p : α → Bool) (g : ℕ → ℕ)
    (hg : ∀ c : Fin n, g c.val = if q c then (f c).countP p else 0) :
    (((List.finRange n).filter q).flatMap f).countP p = sumLoop n 0 g := by
  rw [List.countP_flatMap, sum_map_filter_list]
  exact sum_map_finRange (fun c ↦ if q c then (f c).countP p else 0) g
    fun c ↦ (hg c).symm

/-- Decoded row `r` of integer partitioning matrix `M` as a list of `(a, b)` pairs. -/
@[expose] def decodeRow {n : ℕ} (m₁ m₂ : ℕ) (M : Matrix (Fin 3) (Fin n) ℕ) (r : Fin 3) :
    List (ℕ × ℕ) :=
  (List.finRange n).map fun c ↦ ((M r c / (m₂ + 1)) % (m₁ + 1), M r c % (m₂ + 1))

private theorem getD_cons_zero {α : Type*} (a : α) (l : List α) (d : α) :
    (a :: l).getD 0 d = a := rfl

private theorem getD_cons_succ {α : Type*} (a : α) (l : List α) (k : ℕ) (d : α) :
    (a :: l).getD (k + 1) d = l.getD k d := rfl

private theorem getD_map_finRange {α : Type*} (n : ℕ) (f : Fin n → α) (d : α) (c : Fin n) :
    ((List.finRange n).map f).getD c.val d = f c := by
  induction n with
  | zero => exact Fin.elim0 c
  | succ n ih =>
    refine Fin.cases ?_ (fun c' ↦ ?_) c
    · simp [List.finRange_succ]
    · simp only [List.finRange_succ, List.map_cons, List.map_map, Fin.val_succ, getD_cons_succ]
      exact ih (f ∘ Fin.succ) c'

private theorem getD_decodeRow {n m₁ m₂ : ℕ} (M : Matrix (Fin 3) (Fin n) ℕ)
    (r : Fin 3) (c : Fin n) :
    (decodeRow m₁ m₂ M r).getD c.val (0, 0) =
      ((decodeEntry m₁ m₂ (M r c)).1.val, (decodeEntry m₁ m₂ (M r c)).2.val) := by
  rw [decodeRow, getD_map_finRange]; rfl

/-- Selector returning one of three decoded rows `r0, r1, r2` by index. -/
@[expose] def rowOf3 (r0 r1 r2 : List (ℕ × ℕ)) : ℕ → List (ℕ × ℕ)
  | 0 => r0
  | 1 => r1
  | _ => r2

/-- List of 2D alternating sums modulo `(10, 10)` over all canonical 4-cycles from decoded rows. -/
@[expose] def c4RowList (n m₁ m₂ : ℕ) (r0 r1 r2 : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ([(0, 1), (0, 2), (1, 2)] : List (ℕ × ℕ)).flatMap fun r ↦
    let ra := rowOf3 r0 r1 r2 r.1; let rb := rowOf3 r0 r1 r2 r.2
    (List.range n).flatMap fun c₀ ↦
      ((List.range n).filter (fun c₁ ↦ decide (c₀ < c₁))).map fun c₁ ↦
        let d00 := ra.getD c₀ (0, 0); let d01 := ra.getD c₁ (0, 0)
        let d11 := rb.getD c₁ (0, 0); let d10 := rb.getD c₀ (0, 0)
        ((d00.1 + d11.1 + 10 * (m₁ + 1) - (d01.1 + d10.1)) % 10,
         (d00.2 + d11.2 + 10 * (m₂ + 1) - (d01.2 + d10.2)) % 10)

theorem c4RowList_def (n m₁ m₂ : ℕ) (r0 r1 r2 : List (ℕ × ℕ)) :
    c4RowList n m₁ m₂ r0 r1 r2 = ([(0, 1), (0, 2), (1, 2)] : List (ℕ × ℕ)).flatMap fun r ↦
      let ra := rowOf3 r0 r1 r2 r.1; let rb := rowOf3 r0 r1 r2 r.2
      (List.range n).flatMap fun c₀ ↦
        ((List.range n).filter (fun c₁ ↦ decide (c₀ < c₁))).map fun c₁ ↦
          let d00 := ra.getD c₀ (0, 0); let d01 := ra.getD c₁ (0, 0)
          let d11 := rb.getD c₁ (0, 0); let d10 := rb.getD c₀ (0, 0)
          ((d00.1 + d11.1 + 10 * (m₁ + 1) - (d01.1 + d10.1)) % 10,
           (d00.2 + d11.2 + 10 * (m₂ + 1) - (d01.2 + d10.2)) % 10) := by rfl

private def c4PairMod10 {n : ℕ} (m₁ m₂ : ℕ) (M : Matrix (Fin 3) (Fin n) ℕ)
    (t : C4Tuple n) : ℕ × ℕ :=
  let (r₀, r₁, c₀, c₁) := t
  let d00 := decodeEntry m₁ m₂ (M r₀ c₀); let d01 := decodeEntry m₁ m₂ (M r₀ c₁)
  let d11 := decodeEntry m₁ m₂ (M r₁ c₁); let d10 := decodeEntry m₁ m₂ (M r₁ c₀)
  ((d00.1.val + d11.1.val + 10 * (m₁ + 1) - (d01.1.val + d10.1.val)) % 10,
   (d00.2.val + d11.2.val + 10 * (m₂ + 1) - (d01.2.val + d10.2.val)) % 10)

private def c4ListMod10 {n : ℕ} (m₁ m₂ : ℕ) (M : Matrix (Fin 3) (Fin n) ℕ) : List (ℕ × ℕ) :=
  (c4RawList n).map (c4PairMod10 m₁ m₂ M)

private theorem map_fin_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  refine List.ext_getElem (by simp) fun i _ _ ↦ by simp

private theorem c4_rowPair_eq {n m₁ m₂ : ℕ} (M : Matrix (Fin 3) (Fin n) ℕ) (r₀ r₁ : Fin 3) :
    ((List.finRange n).flatMap fun c₀ ↦
        ((List.finRange n).filter (fun c₁ ↦ decide (c₀ < c₁))).map fun c₁ ↦
          c4PairMod10 m₁ m₂ M (r₀, r₁, c₀, c₁)) =
      let ra := decodeRow m₁ m₂ M r₀; let rb := decodeRow m₁ m₂ M r₁
      (List.range n).flatMap fun c₀ ↦
        ((List.range n).filter (fun c₁ ↦ decide (c₀ < c₁))).map fun c₁ ↦
          let d00 := ra.getD c₀ (0, 0); let d01 := ra.getD c₁ (0, 0)
          let d11 := rb.getD c₁ (0, 0); let d10 := rb.getD c₀ (0, 0)
          ((d00.1 + d11.1 + 10 * (m₁ + 1) - (d01.1 + d10.1)) % 10,
           (d00.2 + d11.2 + 10 * (m₂ + 1) - (d01.2 + d10.2)) % 10) := by
  rw [← map_fin_val_finRange n, List.flatMap_map]
  congr 1; funext c₀
  have hfilt : ((List.finRange n).map Fin.val).filter (fun c₁ ↦ decide (c₀.val < c₁)) =
      ((List.finRange n).filter (fun c₁ ↦ decide (c₀ < c₁))).map Fin.val := by
    rw [List.filter_map]; rfl
  rw [hfilt, List.map_map]; congr 1; funext c₁
  simp only [Function.comp_apply, c4PairMod10, getD_decodeRow]

private theorem c4ListMod10_eq_c4RowList {n m₁ m₂ : ℕ} (M : Matrix (Fin 3) (Fin n) ℕ) :
    c4ListMod10 m₁ m₂ M =
      c4RowList n m₁ m₂ (decodeRow m₁ m₂ M 0) (decodeRow m₁ m₂ M 1) (decodeRow m₁ m₂ M 2) := by
  simp only [c4ListMod10, c4RawList, c4RowList, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_append, List.map_flatMap, List.map_map, Function.comp_def]
  rw [show rowOf3 (decodeRow m₁ m₂ M 0) (decodeRow m₁ m₂ M 1) (decodeRow m₁ m₂ M 2) 0 =
      decodeRow m₁ m₂ M 0 from rfl,
    show rowOf3 (decodeRow m₁ m₂ M 0) (decodeRow m₁ m₂ M 1) (decodeRow m₁ m₂ M 2) 1 =
      decodeRow m₁ m₂ M 1 from rfl,
    show rowOf3 (decodeRow m₁ m₂ M 0) (decodeRow m₁ m₂ M 1) (decodeRow m₁ m₂ M 2) 2 =
      decodeRow m₁ m₂ M 2 from rfl]
  rw [c4_rowPair_eq M 0 1, c4_rowPair_eq M 0 2, c4_rowPair_eq M 1 2]

/-- Fast `(4,4)`-pair count `∑_{x ∈ lA} (count(x, lB) + count(-x mod 10, lB))`. -/
@[expose] def s44Fast (lA lB : List (ℕ × ℕ)) : ℕ :=
  (lA.map fun x ↦ lB.count x + lB.count ((10 - x.1) % 10, (10 - x.2) % 10)).sum

theorem s44Fast_def (lA lB : List (ℕ × ℕ)) :
    s44Fast lA lB =
      (lA.map fun x ↦ lB.count x + lB.count ((10 - x.1) % 10, (10 - x.2) % 10)).sum := by rfl

/-- Fast zero-alternating-sum 6-cycle count modulo `(10, 10)` from decoded rows. -/
@[expose] def c6LoopCount (m₁ m₂ n : ℕ) (r0 r1 r2 : List (ℕ × ℕ)) : ℕ :=
  sumLoop n 0 fun c₀ ↦
    let d00 := r0.getD c₀ (0, 0); let d20 := r2.getD c₀ (0, 0)
    sumLoop n 0 fun c₁ ↦ if c₁ == c₀ then 0 else
      let d01 := r0.getD c₁ (0, 0); let d11 := r1.getD c₁ (0, 0)
      sumLoop n 0 fun c₂ ↦ if c₂ == c₀ || c₂ == c₁ then 0 else
        let d12 := r1.getD c₂ (0, 0); let d22 := r2.getD c₂ (0, 0)
        let s1 := d00.1 + d11.1 + d22.1 + 10 * (m₁ + 1) - (d01.1 + d12.1 + d20.1)
        let s2 := d00.2 + d11.2 + d22.2 + 10 * (m₂ + 1) - (d01.2 + d12.2 + d20.2)
        if s1 % 10 == 0 && s2 % 10 == 0 then 1 else 0

/-- Fast zero-alternating-sum 2-row edge-simple 8-cycle count modulo `(10, 10)`. -/
@[expose] def c8Pat1Count (m₁ m₂ n : ℕ) (ra rb : List (ℕ × ℕ)) : ℕ :=
  sumLoop n 0 fun c₀ ↦
    let d00 := ra.getD c₀ (0, 0); let d30 := rb.getD c₀ (0, 0)
    sumLoop n 0 fun c₁ ↦ if !(c₀ < c₁) then 0 else
      let d01 := ra.getD c₁ (0, 0); let d11 := rb.getD c₁ (0, 0)
      sumLoop n 0 fun c₂ ↦ if !(c₀ < c₂ && c₂ != c₁) then 0 else
        let d12 := rb.getD c₂ (0, 0); let d02 := ra.getD c₂ (0, 0)
        sumLoop n 0 fun c₃ ↦ if !(c₀ < c₃ && c₃ != c₁ && c₃ != c₂) then 0 else
          let d03 := ra.getD c₃ (0, 0); let d33 := rb.getD c₃ (0, 0)
          let s1 := d00.1 + d11.1 + d02.1 + d33.1 + 10 * (m₁ + 1) -
            (d01.1 + d12.1 + d03.1 + d30.1)
          let s2 := d00.2 + d11.2 + d02.2 + d33.2 + 10 * (m₂ + 1) -
            (d01.2 + d12.2 + d03.2 + d30.2)
          if s1 % 10 == 0 && s2 % 10 == 0 then 1 else 0

theorem c8Pat1Count_def (m₁ m₂ n : ℕ) (ra rb : List (ℕ × ℕ)) :
    c8Pat1Count m₁ m₂ n ra rb = sumLoop n 0 fun c₀ ↦
      let d00 := ra.getD c₀ (0, 0); let d30 := rb.getD c₀ (0, 0)
      sumLoop n 0 fun c₁ ↦ if !(c₀ < c₁) then 0 else
        let d01 := ra.getD c₁ (0, 0); let d11 := rb.getD c₁ (0, 0)
        sumLoop n 0 fun c₂ ↦ if !(c₀ < c₂ && c₂ != c₁) then 0 else
          let d12 := rb.getD c₂ (0, 0); let d02 := ra.getD c₂ (0, 0)
          sumLoop n 0 fun c₃ ↦ if !(c₀ < c₃ && c₃ != c₁ && c₃ != c₂) then 0 else
            let d03 := ra.getD c₃ (0, 0); let d33 := rb.getD c₃ (0, 0)
            let s1 := d00.1 + d11.1 + d02.1 + d33.1 + 10 * (m₁ + 1) - (d01.1 + d12.1 + d03.1 +
              d30.1)
            let s2 := d00.2 + d11.2 + d02.2 + d33.2 + 10 * (m₂ + 1) - (d01.2 + d12.2 + d03.2 +
              d30.2)
            if s1 % 10 == 0 && s2 % 10 == 0 then 1 else 0 := by rfl

/-- Fast zero-alternating-sum 3-row edge-simple 8-cycle count modulo `(10, 10)`. -/
@[expose] def c8Pat2Count (m₁ m₂ n : ℕ) (ra rb rc : List (ℕ × ℕ)) : ℕ :=
  sumLoop n 0 fun c₀ ↦
    let d00 := ra.getD c₀ (0, 0); let d30 := rc.getD c₀ (0, 0)
    sumLoop n 0 fun c₃ ↦ if !(c₀ < c₃) then 0 else
      let d03 := ra.getD c₃ (0, 0); let d33 := rc.getD c₃ (0, 0)
      sumLoop n 0 fun c₁ ↦ if !(c₁ != c₀ && c₁ != c₃) then 0 else
        let d01 := ra.getD c₁ (0, 0); let d11 := rb.getD c₁ (0, 0)
        sumLoop n 0 fun c₂ ↦ if !(c₂ != c₀ && c₂ != c₃ && c₂ != c₁) then 0 else
          let d12 := rb.getD c₂ (0, 0); let d02 := ra.getD c₂ (0, 0)
          let s1 := d00.1 + d11.1 + d02.1 + d33.1 + 10 * (m₁ + 1) -
            (d01.1 + d12.1 + d03.1 + d30.1)
          let s2 := d00.2 + d11.2 + d02.2 + d33.2 + 10 * (m₂ + 1) -
            (d01.2 + d12.2 + d03.2 + d30.2)
          if s1 % 10 == 0 && s2 % 10 == 0 then 1 else 0

theorem c8Pat2Count_def (m₁ m₂ n : ℕ) (ra rb rc : List (ℕ × ℕ)) :
    c8Pat2Count m₁ m₂ n ra rb rc = sumLoop n 0 fun c₀ ↦
      let d00 := ra.getD c₀ (0, 0); let d30 := rc.getD c₀ (0, 0)
      sumLoop n 0 fun c₃ ↦ if !(c₀ < c₃) then 0 else
        let d03 := ra.getD c₃ (0, 0); let d33 := rc.getD c₃ (0, 0)
        sumLoop n 0 fun c₁ ↦ if !(c₁ != c₀ && c₁ != c₃) then 0 else
          let d01 := ra.getD c₁ (0, 0); let d11 := rb.getD c₁ (0, 0)
          sumLoop n 0 fun c₂ ↦ if !(c₂ != c₀ && c₂ != c₃ && c₂ != c₁) then 0 else
            let d12 := rb.getD c₂ (0, 0); let d02 := ra.getD c₂ (0, 0)
            let s1 := d00.1 + d11.1 + d02.1 + d33.1 + 10 * (m₁ + 1) - (d01.1 + d12.1 + d03.1 +
              d30.1)
            let s2 := d00.2 + d11.2 + d02.2 + d33.2 + 10 * (m₂ + 1) - (d01.2 + d12.2 + d03.2 +
              d30.2)
            if s1 % 10 == 0 && s2 % 10 == 0 then 1 else 0 := by rfl

/-- Total zero-alternating-sum edge-simple 8-cycle count modulo `(10, 10)` from decoded rows. -/
@[expose] def c8LoopCount (m₁ m₂ n : ℕ) (r0 r1 r2 : List (ℕ × ℕ)) : ℕ :=
  c8Pat1Count m₁ m₂ n r0 r1 + c8Pat1Count m₁ m₂ n r0 r2 + c8Pat1Count m₁ m₂ n r1 r2 +
    c8Pat2Count m₁ m₂ n r0 r1 r2 + c8Pat2Count m₁ m₂ n r1 r0 r2 + c8Pat2Count m₁ m₂ n r2 r0 r1

theorem c8LoopCount_def (m₁ m₂ n : ℕ) (r0 r1 r2 : List (ℕ × ℕ)) :
    c8LoopCount m₁ m₂ n r0 r1 r2 =
      c8Pat1Count m₁ m₂ n r0 r1 + c8Pat1Count m₁ m₂ n r0 r2 + c8Pat1Count m₁ m₂ n r1 r2 +
        c8Pat2Count m₁ m₂ n r0 r1 r2 + c8Pat2Count m₁ m₂ n r1 r0 r2 +
        c8Pat2Count m₁ m₂ n r2 r0 r1 := by rfl

private theorem nextIdx_fin2_0 {r n : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B 2) : C.nextIdx 0 = 1 := rfl
private theorem nextIdx_fin2_1 {r n : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B 2) : C.nextIdx 1 = 0 := rfl
private theorem nextIdx_fin3_0 {r n : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B 3) : C.nextIdx 0 = 1 := rfl
private theorem nextIdx_fin3_1 {r n : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B 3) : C.nextIdx 1 = 2 := rfl
private theorem nextIdx_fin3_2 {r n : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B 3) : C.nextIdx 2 = 0 := rfl
private theorem nextIdx_fin4_0 {r n : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B 4) : C.nextIdx 0 = 1 := rfl
private theorem nextIdx_fin4_1 {r n : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B 4) : C.nextIdx 1 = 2 := rfl
private theorem nextIdx_fin4_2 {r n : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B 4) : C.nextIdx 2 = 3 := rfl
private theorem nextIdx_fin4_3 {r n : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B 4) : C.nextIdx 3 = 0 := rfl

private theorem c4CandOf_altSum2DMod {n m₁ m₂ : ℕ} (M : Matrix (Fin 3) (Fin n) ℕ)
    (t : {t : C4Tuple n // t.1 < t.2.1 ∧ t.2.2.1 < t.2.2.2}) :
    (c4CandOf t).altSum2DMod 10 10 (partOfIntMatrix m₁ m₂ M) =
      (((c4PairMod10 m₁ m₂ M t.1).1 : ZMod 10), ((c4PairMod10 m₁ m₂ M t.1).2 : ZMod 10)) := by
  have hb1 : (decodeEntry m₁ m₂ (M t.1.1 t.1.2.2.2)).1.val +
      (decodeEntry m₁ m₂ (M t.1.2.1 t.1.2.2.1)).1.val ≤ 10 * (m₁ + 1) := by
    have h1 := (decodeEntry m₁ m₂ (M t.1.1 t.1.2.2.2)).1.isLt
    have h2 := (decodeEntry m₁ m₂ (M t.1.2.1 t.1.2.2.1)).1.isLt
    omega
  have hb2 : (decodeEntry m₁ m₂ (M t.1.1 t.1.2.2.2)).2.val +
      (decodeEntry m₁ m₂ (M t.1.2.1 t.1.2.2.1)).2.val ≤ 10 * (m₂ + 1) := by
    have h1 := (decodeEntry m₁ m₂ (M t.1.1 t.1.2.2.2)).2.isLt
    have h2 := (decodeEntry m₁ m₂ (M t.1.2.1 t.1.2.2.1)).2.isLt
    omega
  rw [CycleCandidate.altSum2DMod_eq_cast, CycleCandidate.altSum2DInt_def]
  ext
  · simp only [cand_altSumInt_eq, Fin.sum_univ_two, c4CandOf, nextIdx_fin2_0, nextIdx_fin2_1,
      Matrix.map_apply, partOfIntMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_add, Int.cast_sub, Int.cast_natCast, c4PairMod10]
    rw [show ((decodeEntry m₁ m₂ (M t.1.1 t.1.2.2.1)).1.val : ZMod 10) -
        (decodeEntry m₁ m₂ (M t.1.1 t.1.2.2.2)).1.val +
        ((decodeEntry m₁ m₂ (M t.1.2.1 t.1.2.2.2)).1.val -
        (decodeEntry m₁ m₂ (M t.1.2.1 t.1.2.2.1)).1.val) =
        ((((decodeEntry m₁ m₂ (M t.1.1 t.1.2.2.1)).1.val +
          (decodeEntry m₁ m₂ (M t.1.2.1 t.1.2.2.2)).1.val : ℕ) : ℤ) -
          (((decodeEntry m₁ m₂ (M t.1.1 t.1.2.2.2)).1.val +
          (decodeEntry m₁ m₂ (M t.1.2.1 t.1.2.2.1)).1.val : ℕ) : ℤ) : ZMod 10) by
        push_cast; ring,
      zmod10_sub_eq_natCast hb1]
  · simp only [cand_altSumInt_eq, Fin.sum_univ_two, c4CandOf, nextIdx_fin2_0, nextIdx_fin2_1,
      Matrix.map_apply, partOfIntMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_add, Int.cast_sub, Int.cast_natCast, c4PairMod10]
    rw [show ((decodeEntry m₁ m₂ (M t.1.1 t.1.2.2.1)).2.val : ZMod 10) -
        (decodeEntry m₁ m₂ (M t.1.1 t.1.2.2.2)).2.val +
        ((decodeEntry m₁ m₂ (M t.1.2.1 t.1.2.2.2)).2.val -
        (decodeEntry m₁ m₂ (M t.1.2.1 t.1.2.2.1)).2.val) =
        ((((decodeEntry m₁ m₂ (M t.1.1 t.1.2.2.1)).2.val +
          (decodeEntry m₁ m₂ (M t.1.2.1 t.1.2.2.2)).2.val : ℕ) : ℤ) -
          (((decodeEntry m₁ m₂ (M t.1.1 t.1.2.2.2)).2.val +
          (decodeEntry m₁ m₂ (M t.1.2.1 t.1.2.2.1)).2.val : ℕ) : ℤ) : ZMod 10) by
        push_cast; ring,
      zmod10_sub_eq_natCast hb2]

private theorem c4CandOf_altSum2DMod_fst_lt {n m₁ m₂ : ℕ} (M : Matrix (Fin 3) (Fin n) ℕ)
    (t : C4Tuple n) :
    (c4PairMod10 m₁ m₂ M t).1 < 10 ∧ (c4PairMod10 m₁ m₂ M t).2 < 10 :=
  ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

private theorem countAltModVal_c4 {n m₁ m₂ : ℕ} (M : Matrix (Fin 3) (Fin n) ℕ)
    (v : ZMod 10 × ZMod 10) :
    countAltModVal (allOnesC4Set n) 10 10 (partOfIntMatrix m₁ m₂ M) v =
      (c4ListMod10 m₁ m₂ M).count (v.1.val, v.2.val) := by
  rw [countAltModVal_def, allOnesC4Set]
  rw [card_filter_map_pmap (c4RawList n) (c4RawList_nodup n) _ (c4RawList_valid n)
    c4CandOf c4CandOf_inj _ (fun t ↦ decide (c4PairMod10 m₁ m₂ M t = (v.1.val, v.2.val)))]
  · rw [c4ListMod10]
    induction (c4RawList n) with
    | nil => rfl
    | cons a l ih =>
      simp only [List.countP_cons, List.map_cons, List.count_cons, ih]
      cases h : decide (c4PairMod10 m₁ m₂ M a = (v.1.val, v.2.val)) <;> simp_all
  · intro x hx
    rw [c4CandOf_altSum2DMod M ⟨x, hx⟩]
    have hlt := c4CandOf_altSum2DMod_fst_lt (m₁ := m₁) (m₂ := m₂) M x
    exact decide_eq_decide.mpr (zmod10_pair_eq_iff hlt.1 hlt.2 v)

theorem countAltModVal_c4_zero_eq_rowList {n m₁ m₂ : ℕ} (M : Matrix (Fin 3) (Fin n) ℕ) :
    countAltModVal (allOnesC4Set n) 10 10 (partOfIntMatrix m₁ m₂ M) (0, 0) =
      (c4RowList n m₁ m₂ (decodeRow m₁ m₂ M 0) (decodeRow m₁ m₂ M 1)
        (decodeRow m₁ m₂ M 2)).count (0, 0) := by
  rw [countAltModVal_c4, c4ListMod10_eq_c4RowList]; rfl

theorem countAltModZero_c4_eq_rowList {n m₁ m₂ : ℕ} (M : Matrix (Fin 3) (Fin n) ℕ) :
    countAltModZero (allOnesC4Set n) 10 10 (partOfIntMatrix m₁ m₂ M) =
      (c4RowList n m₁ m₂ (decodeRow m₁ m₂ M 0) (decodeRow m₁ m₂ M 1)
        (decodeRow m₁ m₂ M 2)).count (0, 0) := by
  rw [countAltModZero_def, ← countAltModVal_def, countAltModVal_c4_zero_eq_rowList]

private theorem sum_count_mul_eq_map_sum (l : List (ℕ × ℕ)) (hl : ∀ x ∈ l, x.1 < 10 ∧ x.2 < 10)
    (g : ℕ × ℕ → ℕ) :
    (∑ v : ZMod 10 × ZMod 10, l.count (v.1.val, v.2.val) * g (v.1.val, v.2.val)) =
      (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hl a (by simp)
    have ht : ∀ x ∈ t, x.1 < 10 ∧ x.2 < 10 := fun x hx ↦ hl x (by simp [hx])
    simp only [List.map_cons, List.sum_cons, List.count_cons]
    have hsplit : (∑ v : ZMod 10 × ZMod 10,
        (t.count (v.1.val, v.2.val) +
          if (a == (v.1.val, v.2.val)) = true then 1 else 0) * g (v.1.val, v.2.val)) =
        (∑ v : ZMod 10 × ZMod 10, t.count (v.1.val, v.2.val) * g (v.1.val, v.2.val)) +
          (∑ v : ZMod 10 × ZMod 10,
            if (v.1.val, v.2.val) = a then g (v.1.val, v.2.val) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have heq : (a == (v.1.val, v.2.val)) = true ↔ (v.1.val, v.2.val) = a := by
        rw [beq_iff_eq, eq_comm]
      by_cases h : (v.1.val, v.2.val) = a
      · have hbeq : (a == (v.1.val, v.2.val)) = true := heq.mpr h
        rw [hbeq, h]
        simp [add_mul]
      · have hne : (a == (v.1.val, v.2.val)) = false :=
          Bool.eq_false_iff.mpr (mt heq.mp h)
        rw [hne]
        simp [h]
    let v₀ : ZMod 10 × ZMod 10 := ((a.1 : ZMod 10), (a.2 : ZMod 10))
    have hv₀ : (v₀.1.val, v₀.2.val) = a :=
      Prod.ext (ZMod.val_natCast_of_lt ha.1) (ZMod.val_natCast_of_lt ha.2)
    have hsingle : (∑ v : ZMod 10 × ZMod 10,
        if (v.1.val, v.2.val) = a then g (v.1.val, v.2.val) else 0) = g a := by
      rw [Finset.sum_eq_single v₀]
      · simp [hv₀]
      · intro v _ hvne
        have hne : (v.1.val, v.2.val) ≠ a := fun h ↦ hvne (by
          have h1 : (v.1.val : ZMod 10) = (a.1 : ZMod 10) :=
            congrArg (fun x : ℕ × ℕ ↦ (x.1 : ZMod 10)) h
          have h2 : (v.2.val : ZMod 10) = (a.2 : ZMod 10) :=
            congrArg (fun x : ℕ × ℕ ↦ (x.2 : ZMod 10)) h
          exact Prod.ext
            (by rw [← ZMod.natCast_zmod_val v.1, h1])
            (by rw [← ZMod.natCast_zmod_val v.2, h2]))
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ v₀) hm
    rw [hsplit, ih ht, hsingle, add_comm]

theorem s44_c4_eq_rowList {n₁ n₂ m₁ m₂ : ℕ}
    (MA : Matrix (Fin 3) (Fin n₁) ℕ) (MB : Matrix (Fin 3) (Fin n₂) ℕ) :
    (∑ v : ZMod 10 × ZMod 10,
      countAltModVal (allOnesC4Set n₁) 10 10 (partOfIntMatrix m₁ m₂ MA) v *
        (countAltModVal (allOnesC4Set n₂) 10 10 (partOfIntMatrix m₁ m₂ MB) v +
         countAltModVal (allOnesC4Set n₂) 10 10 (partOfIntMatrix m₁ m₂ MB) (-v))) =
      s44Fast
        (c4RowList n₁ m₁ m₂ (decodeRow m₁ m₂ MA 0) (decodeRow m₁ m₂ MA 1)
          (decodeRow m₁ m₂ MA 2))
        (c4RowList n₂ m₁ m₂ (decodeRow m₁ m₂ MB 0) (decodeRow m₁ m₂ MB 1)
          (decodeRow m₁ m₂ MB 2)) := by
  simp only [countAltModVal_c4, Prod.fst_neg, Prod.snd_neg, zmod10_neg_val]
  have hl : ∀ x ∈ c4ListMod10 m₁ m₂ MA, x.1 < 10 ∧ x.2 < 10 := by
    intro x hx
    rw [c4ListMod10, List.mem_map] at hx
    rcases hx with ⟨t, _, rfl⟩
    exact c4CandOf_altSum2DMod_fst_lt MA t
  rw [sum_count_mul_eq_map_sum _ hl
    (fun x ↦ (c4ListMod10 m₁ m₂ MB).count x +
      (c4ListMod10 m₁ m₂ MB).count ((10 - x.1) % 10, (10 - x.2) % 10))]
  rw [c4ListMod10_eq_c4RowList MA, c4ListMod10_eq_c4RowList MB]; rfl

private theorem c6CandOf_altSum2DMod_iff {n m₁ m₂ : ℕ} (M : Matrix (Fin 3) (Fin n) ℕ)
    (t : {t : C6Tuple n // t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1}) :
    (c6CandOf t).altSum2DMod 10 10 (partOfIntMatrix m₁ m₂ M) = (0, 0) ↔
      let r0 := decodeRow m₁ m₂ M 0
      let r1 := decodeRow m₁ m₂ M 1
      let r2 := decodeRow m₁ m₂ M 2
      let d00 := r0.getD t.1.1.val (0, 0)
      let d01 := r0.getD t.1.2.1.val (0, 0)
      let d11 := r1.getD t.1.2.1.val (0, 0)
      let d12 := r1.getD t.1.2.2.val (0, 0)
      let d22 := r2.getD t.1.2.2.val (0, 0)
      let d20 := r2.getD t.1.1.val (0, 0)
      (d00.1 + d11.1 + d22.1 + 10 * (m₁ + 1) - (d01.1 + d12.1 + d20.1)) % 10 = 0 ∧
      (d00.2 + d11.2 + d22.2 + 10 * (m₂ + 1) - (d01.2 + d12.2 + d20.2)) % 10 = 0 := by
  have hb1 : (decodeEntry m₁ m₂ (M 0 t.1.2.1)).1.val +
      (decodeEntry m₁ m₂ (M 1 t.1.2.2)).1.val +
      (decodeEntry m₁ m₂ (M 2 t.1.1)).1.val ≤ 10 * (m₁ + 1) := by
    have h1 := (decodeEntry m₁ m₂ (M 0 t.1.2.1)).1.isLt
    have h2 := (decodeEntry m₁ m₂ (M 1 t.1.2.2)).1.isLt
    have h3 := (decodeEntry m₁ m₂ (M 2 t.1.1)).1.isLt
    omega
  have hb2 : (decodeEntry m₁ m₂ (M 0 t.1.2.1)).2.val +
      (decodeEntry m₁ m₂ (M 1 t.1.2.2)).2.val +
      (decodeEntry m₁ m₂ (M 2 t.1.1)).2.val ≤ 10 * (m₂ + 1) := by
    have h1 := (decodeEntry m₁ m₂ (M 0 t.1.2.1)).2.isLt
    have h2 := (decodeEntry m₁ m₂ (M 1 t.1.2.2)).2.isLt
    have h3 := (decodeEntry m₁ m₂ (M 2 t.1.1)).2.isLt
    omega
  have hcast : (c6CandOf t).altSum2DMod 10 10 (partOfIntMatrix m₁ m₂ M) =
      (((((decodeEntry m₁ m₂ (M 0 t.1.1)).1.val + (decodeEntry m₁ m₂ (M 1 t.1.2.1)).1.val +
            (decodeEntry m₁ m₂ (M 2 t.1.2.2)).1.val + 10 * (m₁ + 1) -
            ((decodeEntry m₁ m₂ (M 0 t.1.2.1)).1.val + (decodeEntry m₁ m₂ (M 1 t.1.2.2)).1.val +
              (decodeEntry m₁ m₂ (M 2 t.1.1)).1.val) : ℕ) % 10 : ℕ) : ZMod 10),
       ((((decodeEntry m₁ m₂ (M 0 t.1.1)).2.val + (decodeEntry m₁ m₂ (M 1 t.1.2.1)).2.val +
            (decodeEntry m₁ m₂ (M 2 t.1.2.2)).2.val + 10 * (m₂ + 1) -
            ((decodeEntry m₁ m₂ (M 0 t.1.2.1)).2.val + (decodeEntry m₁ m₂ (M 1 t.1.2.2)).2.val +
              (decodeEntry m₁ m₂ (M 2 t.1.1)).2.val) : ℕ) % 10 : ℕ) : ZMod 10)) := by
    rw [CycleCandidate.altSum2DMod_eq_cast, CycleCandidate.altSum2DInt_def]
    ext
    · simp only [cand_altSumInt_eq, Fin.sum_univ_three, c6CandOf, nextIdx_fin3_0,
        nextIdx_fin3_1, nextIdx_fin3_2, Matrix.map_apply, partOfIntMatrix_apply,
        vec3_0, vec3_1, vec3_2, Int.cast_add, Int.cast_sub, Int.cast_natCast]
      rw [show ((decodeEntry m₁ m₂ (M 0 t.1.1)).1.val : ZMod 10) -
          (decodeEntry m₁ m₂ (M 0 t.1.2.1)).1.val +
          ((decodeEntry m₁ m₂ (M 1 t.1.2.1)).1.val -
          (decodeEntry m₁ m₂ (M 1 t.1.2.2)).1.val) +
          ((decodeEntry m₁ m₂ (M 2 t.1.2.2)).1.val -
          (decodeEntry m₁ m₂ (M 2 t.1.1)).1.val) =
          ((((decodeEntry m₁ m₂ (M 0 t.1.1)).1.val + (decodeEntry m₁ m₂ (M 1 t.1.2.1)).1.val +
            (decodeEntry m₁ m₂ (M 2 t.1.2.2)).1.val : ℕ) : ℤ) -
            (((decodeEntry m₁ m₂ (M 0 t.1.2.1)).1.val + (decodeEntry m₁ m₂ (M 1 t.1.2.2)).1.val +
              (decodeEntry m₁ m₂ (M 2 t.1.1)).1.val : ℕ) : ℤ) : ZMod 10) by
          push_cast; ring,
        zmod10_sub_eq_natCast hb1]
    · simp only [cand_altSumInt_eq, Fin.sum_univ_three, c6CandOf, nextIdx_fin3_0,
        nextIdx_fin3_1, nextIdx_fin3_2, Matrix.map_apply, partOfIntMatrix_apply,
        vec3_0, vec3_1, vec3_2, Int.cast_add, Int.cast_sub, Int.cast_natCast]
      rw [show ((decodeEntry m₁ m₂ (M 0 t.1.1)).2.val : ZMod 10) -
          (decodeEntry m₁ m₂ (M 0 t.1.2.1)).2.val +
          ((decodeEntry m₁ m₂ (M 1 t.1.2.1)).2.val -
          (decodeEntry m₁ m₂ (M 1 t.1.2.2)).2.val) +
          ((decodeEntry m₁ m₂ (M 2 t.1.2.2)).2.val -
          (decodeEntry m₁ m₂ (M 2 t.1.1)).2.val) =
          ((((decodeEntry m₁ m₂ (M 0 t.1.1)).2.val + (decodeEntry m₁ m₂ (M 1 t.1.2.1)).2.val +
            (decodeEntry m₁ m₂ (M 2 t.1.2.2)).2.val : ℕ) : ℤ) -
            (((decodeEntry m₁ m₂ (M 0 t.1.2.1)).2.val + (decodeEntry m₁ m₂ (M 1 t.1.2.2)).2.val +
              (decodeEntry m₁ m₂ (M 2 t.1.1)).2.val : ℕ) : ℤ) : ZMod 10) by
          push_cast; ring,
        zmod10_sub_eq_natCast hb2]
  rw [hcast, Prod.mk.injEq]
  simp only [getD_decodeRow, zmod10_natCast_eq_zero_iff, Nat.mod_mod]

private theorem fin_ne_decide_eq_bne {n : ℕ} (a b : Fin n) :
    decide (a ≠ b) = (a.val != b.val) := by
  rw [Bool.eq_iff_iff]
  simp [bne_iff_ne, Fin.ext_iff]

private theorem fin_lt_decide_eq {n : ℕ} (a b : Fin n) :
    decide (a < b) = decide (a.val < b.val) :=
  decide_eq_decide.mpr Fin.lt_def

theorem countAltModZero_c6_eq_loop {n m₁ m₂ : ℕ} (M : Matrix (Fin 3) (Fin n) ℕ) :
    countAltModZero (allOnesC6Set n) 10 10 (partOfIntMatrix m₁ m₂ M) =
      c6LoopCount m₁ m₂ n (decodeRow m₁ m₂ M 0) (decodeRow m₁ m₂ M 1)
        (decodeRow m₁ m₂ M 2) := by
  let r0 := decodeRow m₁ m₂ M 0
  let r1 := decodeRow m₁ m₂ M 1
  let r2 := decodeRow m₁ m₂ M 2
  let pred : C6Tuple n → Bool := fun (c₀, c₁, c₂) ↦
    let d00 := r0.getD c₀.val (0, 0); let d01 := r0.getD c₁.val (0, 0)
    let d11 := r1.getD c₁.val (0, 0); let d12 := r1.getD c₂.val (0, 0)
    let d22 := r2.getD c₂.val (0, 0); let d20 := r2.getD c₀.val (0, 0)
    ((d00.1 + d11.1 + d22.1 + 10 * (m₁ + 1) - (d01.1 + d12.1 + d20.1)) % 10 == 0) &&
    ((d00.2 + d11.2 + d22.2 + 10 * (m₂ + 1) - (d01.2 + d12.2 + d20.2)) % 10 == 0)
  rw [countAltModZero_def, allOnesC6Set,
    card_filter_map_pmap (c6RawList n) (c6RawList_nodup n) _ (c6RawList_valid n)
      c6CandOf c6CandOf_inj _ pred]
  · rw [c6RawList, c6LoopCount]
    refine countP_flatMap_finRange n _ pred _ fun c₀ ↦ ?_
    refine countP_flatMap_filter_finRange n _ _ pred _ fun c₁ ↦ ?_
    have hq1 : decide (c₁ ≠ c₀) = !(c₁.val == c₀.val) := by
      rw [fin_ne_decide_eq_bne]; rfl
    cases hb1 : decide (c₁ ≠ c₀)
    · have hc10 : (c₁.val == c₀.val) = true := by
        cases h : (c₁.val == c₀.val) <;> simp_all
      rw [hc10]; rfl
    · have hc10 : (c₁.val == c₀.val) = false := by
        cases h : (c₁.val == c₀.val) <;> simp_all
      rw [hc10]
      dsimp only
      simp only [↓reduceIte]
      symm
      refine countP_map_filter_finRange n _ _ pred _ fun c₂ ↦ ?_
      have hq2 : decide (c₂ ≠ c₀ ∧ c₂ ≠ c₁) = !(c₂.val == c₀.val || c₂.val == c₁.val) := by
        rw [Bool.decide_and, fin_ne_decide_eq_bne, fin_ne_decide_eq_bne, Bool.not_or]; rfl
      cases hb2 : decide (c₂ ≠ c₀ ∧ c₂ ≠ c₁)
      · have hc2 : (c₂.val == c₀.val || c₂.val == c₁.val) = true := by
          cases h : (c₂.val == c₀.val || c₂.val == c₁.val) <;> simp_all
        rw [hc2]; rfl
      · have hc2 : (c₂.val == c₀.val || c₂.val == c₁.val) = false := by
          cases h : (c₂.val == c₀.val || c₂.val == c₁.val) <;> simp_all
        rw [hc2]; rfl
  · intro x hx
    simp only [c6CandOf_altSum2DMod_iff M ⟨x, hx⟩, pred, Bool.decide_and, r0, r1, r2]
    rfl

private theorem c8CandOf_altSum2DMod_iff {n m₁ m₂ : ℕ} (M : Matrix (Fin 3) (Fin n) ℕ)
    (t : {t : C8Tuple n // C8Valid t}) :
    (c8CandOf t).altSum2DMod 10 10 (partOfIntMatrix m₁ m₂ M) = (0, 0) ↔
      let ra := decodeRow m₁ m₂ M t.1.1
      let rb := decodeRow m₁ m₂ M t.1.2.1
      let rc := decodeRow m₁ m₂ M t.1.2.2.1
      let d00 := ra.getD t.1.2.2.2.1.val (0, 0)
      let d01 := ra.getD t.1.2.2.2.2.1.val (0, 0)
      let d11 := rb.getD t.1.2.2.2.2.1.val (0, 0)
      let d12 := rb.getD t.1.2.2.2.2.2.1.val (0, 0)
      let d02 := ra.getD t.1.2.2.2.2.2.1.val (0, 0)
      let d03 := ra.getD t.1.2.2.2.2.2.2.val (0, 0)
      let d33 := rc.getD t.1.2.2.2.2.2.2.val (0, 0)
      let d30 := rc.getD t.1.2.2.2.1.val (0, 0)
      (d00.1 + d11.1 + d02.1 + d33.1 + 10 * (m₁ + 1) - (d01.1 + d12.1 + d03.1 + d30.1)) % 10 =
        0 ∧
      (d00.2 + d11.2 + d02.2 + d33.2 + 10 * (m₂ + 1) - (d01.2 + d12.2 + d03.2 + d30.2)) % 10 =
        0 := by
  let r₀ := t.1.1; let r₁ := t.1.2.1; let r₃ := t.1.2.2.1
  let c₀ := t.1.2.2.2.1; let c₁ := t.1.2.2.2.2.1
  let c₂ := t.1.2.2.2.2.2.1; let c₃ := t.1.2.2.2.2.2.2
  have hb1 : (decodeEntry m₁ m₂ (M r₀ c₁)).1.val + (decodeEntry m₁ m₂ (M r₁ c₂)).1.val +
      (decodeEntry m₁ m₂ (M r₀ c₃)).1.val + (decodeEntry m₁ m₂ (M r₃ c₀)).1.val ≤
      10 * (m₁ + 1) := by
    have h1 := (decodeEntry m₁ m₂ (M r₀ c₁)).1.isLt
    have h2 := (decodeEntry m₁ m₂ (M r₁ c₂)).1.isLt
    have h3 := (decodeEntry m₁ m₂ (M r₀ c₃)).1.isLt
    have h4 := (decodeEntry m₁ m₂ (M r₃ c₀)).1.isLt
    omega
  have hb2 : (decodeEntry m₁ m₂ (M r₀ c₁)).2.val + (decodeEntry m₁ m₂ (M r₁ c₂)).2.val +
      (decodeEntry m₁ m₂ (M r₀ c₃)).2.val + (decodeEntry m₁ m₂ (M r₃ c₀)).2.val ≤
      10 * (m₂ + 1) := by
    have h1 := (decodeEntry m₁ m₂ (M r₀ c₁)).2.isLt
    have h2 := (decodeEntry m₁ m₂ (M r₁ c₂)).2.isLt
    have h3 := (decodeEntry m₁ m₂ (M r₀ c₃)).2.isLt
    have h4 := (decodeEntry m₁ m₂ (M r₃ c₀)).2.isLt
    omega
  have hcast : (c8CandOf t).altSum2DMod 10 10 (partOfIntMatrix m₁ m₂ M) =
      (((((decodeEntry m₁ m₂ (M r₀ c₀)).1.val + (decodeEntry m₁ m₂ (M r₁ c₁)).1.val +
            (decodeEntry m₁ m₂ (M r₀ c₂)).1.val + (decodeEntry m₁ m₂ (M r₃ c₃)).1.val +
            10 * (m₁ + 1) -
            ((decodeEntry m₁ m₂ (M r₀ c₁)).1.val + (decodeEntry m₁ m₂ (M r₁ c₂)).1.val +
              (decodeEntry m₁ m₂ (M r₀ c₃)).1.val +
              (decodeEntry m₁ m₂ (M r₃ c₀)).1.val) : ℕ) % 10 : ℕ) : ZMod 10),
       ((((decodeEntry m₁ m₂ (M r₀ c₀)).2.val + (decodeEntry m₁ m₂ (M r₁ c₁)).2.val +
            (decodeEntry m₁ m₂ (M r₀ c₂)).2.val + (decodeEntry m₁ m₂ (M r₃ c₃)).2.val +
            10 * (m₂ + 1) -
            ((decodeEntry m₁ m₂ (M r₀ c₁)).2.val + (decodeEntry m₁ m₂ (M r₁ c₂)).2.val +
              (decodeEntry m₁ m₂ (M r₀ c₃)).2.val +
              (decodeEntry m₁ m₂ (M r₃ c₀)).2.val) : ℕ) % 10 : ℕ) : ZMod 10)) := by
    rw [CycleCandidate.altSum2DMod_eq_cast, CycleCandidate.altSum2DInt_def]
    ext
    · simp only [cand_altSumInt_eq, Fin.sum_univ_four, c8CandOf, nextIdx_fin4_0, nextIdx_fin4_1,
        nextIdx_fin4_2, nextIdx_fin4_3, Matrix.map_apply, partOfIntMatrix_apply,
        vec4_0, vec4_1, vec4_2, vec4_3, Int.cast_add, Int.cast_sub, Int.cast_natCast]
      rw [show ((decodeEntry m₁ m₂ (M r₀ c₀)).1.val : ZMod 10) -
          (decodeEntry m₁ m₂ (M r₀ c₁)).1.val +
          ((decodeEntry m₁ m₂ (M r₁ c₁)).1.val - (decodeEntry m₁ m₂ (M r₁ c₂)).1.val) +
          ((decodeEntry m₁ m₂ (M r₀ c₂)).1.val - (decodeEntry m₁ m₂ (M r₀ c₃)).1.val) +
          ((decodeEntry m₁ m₂ (M r₃ c₃)).1.val - (decodeEntry m₁ m₂ (M r₃ c₀)).1.val) =
          ((((decodeEntry m₁ m₂ (M r₀ c₀)).1.val + (decodeEntry m₁ m₂ (M r₁ c₁)).1.val +
            (decodeEntry m₁ m₂ (M r₀ c₂)).1.val +
            (decodeEntry m₁ m₂ (M r₃ c₃)).1.val : ℕ) : ℤ) -
            (((decodeEntry m₁ m₂ (M r₀ c₁)).1.val + (decodeEntry m₁ m₂ (M r₁ c₂)).1.val +
              (decodeEntry m₁ m₂ (M r₀ c₃)).1.val +
              (decodeEntry m₁ m₂ (M r₃ c₀)).1.val : ℕ) : ℤ) : ZMod 10) by
          push_cast; ring,
        zmod10_sub_eq_natCast hb1]
    · simp only [cand_altSumInt_eq, Fin.sum_univ_four, c8CandOf, nextIdx_fin4_0, nextIdx_fin4_1,
        nextIdx_fin4_2, nextIdx_fin4_3, Matrix.map_apply, partOfIntMatrix_apply,
        vec4_0, vec4_1, vec4_2, vec4_3, Int.cast_add, Int.cast_sub, Int.cast_natCast]
      rw [show ((decodeEntry m₁ m₂ (M r₀ c₀)).2.val : ZMod 10) -
          (decodeEntry m₁ m₂ (M r₀ c₁)).2.val +
          ((decodeEntry m₁ m₂ (M r₁ c₁)).2.val - (decodeEntry m₁ m₂ (M r₁ c₂)).2.val) +
          ((decodeEntry m₁ m₂ (M r₀ c₂)).2.val - (decodeEntry m₁ m₂ (M r₀ c₃)).2.val) +
          ((decodeEntry m₁ m₂ (M r₃ c₃)).2.val - (decodeEntry m₁ m₂ (M r₃ c₀)).2.val) =
          ((((decodeEntry m₁ m₂ (M r₀ c₀)).2.val + (decodeEntry m₁ m₂ (M r₁ c₁)).2.val +
            (decodeEntry m₁ m₂ (M r₀ c₂)).2.val +
            (decodeEntry m₁ m₂ (M r₃ c₃)).2.val : ℕ) : ℤ) -
            (((decodeEntry m₁ m₂ (M r₀ c₁)).2.val + (decodeEntry m₁ m₂ (M r₁ c₂)).2.val +
              (decodeEntry m₁ m₂ (M r₀ c₃)).2.val +
              (decodeEntry m₁ m₂ (M r₃ c₀)).2.val : ℕ) : ℤ) : ZMod 10) by
          push_cast; ring,
        zmod10_sub_eq_natCast hb2]
  dsimp only [r₀, r₁, r₃, c₀, c₁, c₂, c₃] at hcast
  rw [hcast, Prod.mk.injEq]
  simp only [getD_decodeRow, zmod10_natCast_eq_zero_iff, Nat.mod_mod]

private def c8Pred {n : ℕ} (m₁ m₂ : ℕ) (M : Matrix (Fin 3) (Fin n) ℕ) : C8Tuple n → Bool
  | (r₀, r₁, r₃, c₀, c₁, c₂, c₃) =>
    let ra := decodeRow m₁ m₂ M r₀
    let rb := decodeRow m₁ m₂ M r₁
    let rc := decodeRow m₁ m₂ M r₃
    let d00 := ra.getD c₀.val (0, 0); let d01 := ra.getD c₁.val (0, 0)
    let d11 := rb.getD c₁.val (0, 0); let d12 := rb.getD c₂.val (0, 0)
    let d02 := ra.getD c₂.val (0, 0); let d03 := ra.getD c₃.val (0, 0)
    let d33 := rc.getD c₃.val (0, 0); let d30 := rc.getD c₀.val (0, 0)
    ((d00.1 + d11.1 + d02.1 + d33.1 + 10 * (m₁ + 1) - (d01.1 + d12.1 + d03.1 + d30.1)) % 10 ==
      0) &&
    ((d00.2 + d11.2 + d02.2 + d33.2 + 10 * (m₂ + 1) - (d01.2 + d12.2 + d03.2 + d30.2)) % 10 ==
      0)

private theorem c8Pat1_countP_eq {n m₁ m₂ : ℕ} (M : Matrix (Fin 3) (Fin n) ℕ) (r₀ r₁ : Fin 3) :
    ((List.finRange n).flatMap fun c₀ ↦
      ((List.finRange n).filter (fun c₁ ↦ decide (c₀ < c₁))).flatMap fun c₁ ↦
        ((List.finRange n).filter (fun c₂ ↦ decide (c₀ < c₂ ∧ c₂ ≠ c₁))).flatMap fun c₂ ↦
          ((List.finRange n).filter (fun c₃ ↦
              decide (c₀ < c₃ ∧ c₃ ≠ c₁ ∧ c₃ ≠ c₂))).map fun c₃ ↦
            (r₀, r₁, r₁, c₀, c₁, c₂, c₃)).countP (c8Pred m₁ m₂ M) =
      c8Pat1Count m₁ m₂ n (decodeRow m₁ m₂ M r₀) (decodeRow m₁ m₂ M r₁) := by
  rw [c8Pat1Count]
  refine countP_flatMap_finRange n _ (c8Pred m₁ m₂ M) _ fun c₀ ↦ ?_
  refine countP_flatMap_filter_finRange n _ _ (c8Pred m₁ m₂ M) _ fun c₁ ↦ ?_
  have hq1 : (decide (c₀.val < c₁.val)) = decide (c₀ < c₁) := (fin_lt_decide_eq c₀ c₁).symm
  change (if !(decide (c₀.val < c₁.val)) = true then _ else _) = _
  rw [hq1]
  cases decide (c₀ < c₁)
  · rfl
  · dsimp only
    simp only [↓reduceIte, Bool.not_true, decide_true]
    symm
    refine countP_flatMap_filter_finRange n _ _ (c8Pred m₁ m₂ M) _ fun c₂ ↦ ?_
    have hq2 : (decide (c₀.val < c₂.val) && c₂.val != c₁.val) = decide (c₀ < c₂ ∧ c₂ ≠ c₁) := by
      rw [Bool.decide_and, fin_lt_decide_eq, fin_ne_decide_eq_bne]
    change (if !(decide (c₀.val < c₂.val) && c₂.val != c₁.val) = true then _ else _) = _
    rw [hq2]
    cases decide (c₀ < c₂ ∧ c₂ ≠ c₁)
    · rfl
    · simp only [↓reduceIte, Bool.not_true, decide_true]
      symm
      refine countP_map_filter_finRange n _ _ (c8Pred m₁ m₂ M) _ fun c₃ ↦ ?_
      have hq3 : (decide (c₀.val < c₃.val) && c₃.val != c₁.val && c₃.val != c₂.val) =
          decide (c₀ < c₃ ∧ c₃ ≠ c₁ ∧ c₃ ≠ c₂) := by
        rw [Bool.decide_and, Bool.decide_and, fin_lt_decide_eq, fin_ne_decide_eq_bne,
          fin_ne_decide_eq_bne, Bool.and_assoc]
      change (if !(decide (c₀.val < c₃.val) && c₃.val != c₁.val && c₃.val != c₂.val) = true
        then _ else _) = _
      rw [hq3]
      cases decide (c₀ < c₃ ∧ c₃ ≠ c₁ ∧ c₃ ≠ c₂) <;> rfl

private theorem c8Pat2_countP_eq {n m₁ m₂ : ℕ} (M : Matrix (Fin 3) (Fin n) ℕ)
    (r₀ r₁ r₃ : Fin 3) :
    ((List.finRange n).flatMap fun c₀ ↦
      ((List.finRange n).filter (fun c₃ ↦ decide (c₀ < c₃))).flatMap fun c₃ ↦
        ((List.finRange n).filter (fun c₁ ↦ decide (c₁ ≠ c₀ ∧ c₁ ≠ c₃))).flatMap fun c₁ ↦
          ((List.finRange n).filter (fun c₂ ↦
              decide (c₂ ≠ c₀ ∧ c₂ ≠ c₃ ∧ c₂ ≠ c₁))).map fun c₂ ↦
            (r₀, r₁, r₃, c₀, c₁, c₂, c₃)).countP (c8Pred m₁ m₂ M) =
      c8Pat2Count m₁ m₂ n (decodeRow m₁ m₂ M r₀) (decodeRow m₁ m₂ M r₁)
        (decodeRow m₁ m₂ M r₃) := by
  rw [c8Pat2Count]
  refine countP_flatMap_finRange n _ (c8Pred m₁ m₂ M) _ fun c₀ ↦ ?_
  refine countP_flatMap_filter_finRange n _ _ (c8Pred m₁ m₂ M) _ fun c₃ ↦ ?_
  have hq3 : (decide (c₀.val < c₃.val)) = decide (c₀ < c₃) := (fin_lt_decide_eq c₀ c₃).symm
  change (if !(decide (c₀.val < c₃.val)) = true then _ else _) = _
  rw [hq3]
  cases decide (c₀ < c₃)
  · rfl
  · dsimp only
    simp only [↓reduceIte, Bool.not_true, decide_true]
    symm
    refine countP_flatMap_filter_finRange n _ _ (c8Pred m₁ m₂ M) _ fun c₁ ↦ ?_
    have hq1 : (c₁.val != c₀.val && c₁.val != c₃.val) = decide (c₁ ≠ c₀ ∧ c₁ ≠ c₃) := by
      rw [Bool.decide_and, fin_ne_decide_eq_bne, fin_ne_decide_eq_bne]
    change (if !(c₁.val != c₀.val && c₁.val != c₃.val) = true then _ else _) = _
    rw [hq1]
    cases decide (c₁ ≠ c₀ ∧ c₁ ≠ c₃)
    · rfl
    · simp only [↓reduceIte, Bool.not_true, decide_true]
      symm
      refine countP_map_filter_finRange n _ _ (c8Pred m₁ m₂ M) _ fun c₂ ↦ ?_
      have hq2 : (c₂.val != c₀.val && c₂.val != c₃.val && c₂.val != c₁.val) =
          decide (c₂ ≠ c₀ ∧ c₂ ≠ c₃ ∧ c₂ ≠ c₁) := by
        rw [Bool.decide_and, Bool.decide_and, fin_ne_decide_eq_bne, fin_ne_decide_eq_bne,
          fin_ne_decide_eq_bne, Bool.and_assoc]
      change (if !(c₂.val != c₀.val && c₂.val != c₃.val && c₂.val != c₁.val) = true
        then _ else _) = _
      rw [hq2]
      cases decide (c₂ ≠ c₀ ∧ c₂ ≠ c₃ ∧ c₂ ≠ c₁) <;> rfl

theorem countAltModZero_c8_eq_loop {n m₁ m₂ : ℕ} (M : Matrix (Fin 3) (Fin n) ℕ) :
    countAltModZero (allOnesC8ESSet n) 10 10 (partOfIntMatrix m₁ m₂ M) =
      c8LoopCount m₁ m₂ n (decodeRow m₁ m₂ M 0) (decodeRow m₁ m₂ M 1)
        (decodeRow m₁ m₂ M 2) := by
  rw [countAltModZero_def, allOnesC8ESSet,
    card_filter_map_pmap (c8RawList n) (c8RawList_nodup n) _ (c8RawList_valid n)
      c8CandOf c8CandOf_inj _ (c8Pred m₁ m₂ M)]
  · rw [c8RawList, List.countP_flatMap]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Function.comp_apply]
    split_ifs <;> try contradiction
    rw [c8Pat1_countP_eq M 0 1, c8Pat1_countP_eq M 0 2, c8Pat1_countP_eq M 1 2,
      c8Pat2_countP_eq M 0 1 2, c8Pat2_countP_eq M 1 0 2, c8Pat2_countP_eq M 2 0 1,
      c8LoopCount]
    ring
  · intro x hx
    simp only [c8CandOf_altSum2DMod_iff M ⟨x, hx⟩, c8Pred, Bool.decide_and]
    rfl

theorem numEdges_allOnes (r n : ℕ) : numEdges (allOnesMatrix r n) = r * n := by
  rw [numEdges_def]
  have hf : (Finset.univ.filter fun p : Fin r × Fin n ↦ allOnesMatrix r n p.1 p.2 = 1) =
      Finset.univ := by
    ext p; simp [allOnesMatrix_apply]
  rw [hf, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

end FastEvaluators

end Papers.arxiv_2305_00137
