module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09234.FOActiveTypes
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Primary-Coordinate Self-Monotonicity and Box Witnesses for Active Types

This module proves that every realizable active type `α : ActiveSpec Γ I.qRank ctx.numChains E`
(whose realizations lie in `I.dom u` on a valid word `u` with chains of length `≥ 256`) has a
primary chain, primary coordinate, and direction (`asc` or `desc`) with self-monotonicity at
gap `20` on `[12, len - 12)` and localized `[t - 2, t + 2]` box witnesses.

## Main definitions

* `Papers.arxiv_2301_09234.ActiveSpec.PrimInfo`: primary chain, direction, coordinate selector,
  gap-`20` self-monotonicity on `[12, len - 12)`, and box witnesses.

## Main results

* `Papers.arxiv_2301_09234.ActiveSpec.exists_primInfo`: every realizable active type in
  `I.dom u` admits a `PrimInfo`.
-/

public section

namespace Papers.arxiv_2301_09234

open FirstOrder FirstOrder.Language Cslib.Logic.WordMSO Cslib.Logic.FO

/-! ## Canonical block representatives and finite order-iso uniqueness -/

/-- Any `1`-pebble rank type realized in some block of `ch` is realized in every block. -/
theorem HomogChain.exists_rep1 {Γ : Type*} {u : List Γ} {q : ℕ}
    (ch : HomogChain u (q + 2)) {τ : RankType (wordLanguage Γ) q 1}
    (hτ : ∃ (i₀ : Fin ch.len) (x₀ : Fin (ch.block i₀).length),
      wordRankType q (ch.block i₀) ![x₀] = τ)
    (i : Fin ch.len) :
    ∃ x : Fin (ch.block i).length, wordRankType q (ch.block i) ![x] = τ := by
  rcases hτ with ⟨i₀, x₀, hx₀⟩
  obtain ⟨x, hx⟩ := ch.exists_of_rankType1 (x₀ := x₀) i
  exact ⟨x, (wordRankType_eq_iff.2 (hx.mono (by omega))).symm.trans hx₀⟩

/-- Any `2`-pebble rank type realized in some block of `ch` is realized in every block. -/
theorem HomogChain.exists_rep2 {Γ : Type*} {u : List Γ} {q : ℕ}
    (ch : HomogChain u (q + 2)) {τ : RankType (wordLanguage Γ) q 2}
    (hτ : ∃ (i₀ : Fin ch.len) (x₀ y₀ : Fin (ch.block i₀).length),
      wordRankType q (ch.block i₀) ![x₀, y₀] = τ)
    (i : Fin ch.len) :
    ∃ xy : Fin (ch.block i).length × Fin (ch.block i).length,
      wordRankType q (ch.block i) ![xy.1, xy.2] = τ := by
  rcases hτ with ⟨i₀, x₀, y₀, hxy₀⟩
  obtain ⟨xy, hxy⟩ := ch.exists_pair_of_ref x₀ y₀ i
  exact ⟨xy, (wordRankType_eq_iff.2 hxy).symm.trans hxy₀⟩

/-- Uniqueness of order isomorphisms from `Fin d` to a linear order. -/
private theorem orderIso_fin_unique {α : Type*} [LinearOrder α] {d : ℕ}
    (f g : Fin d ≃o α) : f = g := by
  have hle : ∀ (f g : Fin d ≃o α) (n : ℕ) (i : Fin d), i.1 = n → f i ≤ g i := by
    intro f g n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i rfl
      by_contra hnot
      have hlt : g i < f i := lt_of_not_ge hnot
      let j := f.symm (g i)
      have hjlt : j < i := by simpa [j] using f.symm.lt_iff_lt.2 hlt
      have hfj : f j = g i := f.apply_symm_apply (g i)
      have hle' : f j ≤ g j := ih j.1 hjlt j rfl
      rw [hfj] at hle'
      exact not_lt_of_ge hle' (g.strictMono hjlt)
  ext i
  exact le_antisymm (hle f g i.1 i rfl) (hle g f i.1 i rfl)

/-! ## Single-chain EF transfer lemmas for `Rect2SpacedInv`, `Tri2SpacedInv`, and lifting -/

/-- `2`-pebble same-chain EF transfer for 2-spaced indices `a₁, a₂` vs `b₁, b₂` (allowing `a₁ = a₂`)
using a single canonical representative family `r`. -/
private theorem homogChain_ef_2pebbles {Γ : Type*} {u : List Γ} {q : ℕ}
    (ch : HomogChain u (q + 2))
    (r : ∀ i : Fin ch.len, Fin (ch.block i).length)
    (hr : ∀ i₁ i₂, WordDuplicatorWins q (ch.block i₁) (ch.block i₂) ![r i₁] ![r i₂])
    {a₁ a₂ b₁ b₂ : Fin ch.len}
    (ha1 : 1 ≤ a₁.1 ∧ a₁.1 + 1 < ch.len) (ha2 : 1 ≤ a₂.1 ∧ a₂.1 + 1 < ch.len)
    (hb1 : 1 ≤ b₁.1 ∧ b₁.1 + 1 < ch.len) (hb2 : 1 ≤ b₂.1 ∧ b₂.1 + 1 < ch.len)
    (hspa : Spaced2 a₁.1 a₂.1) (hspb : Spaced2 b₁.1 b₂.1)
    (hlt : a₁ < a₂ ↔ b₁ < b₂) (heq : a₁ = a₂ ↔ b₁ = b₂)
    (A B : Fin 2 → Fin ch.word.length)
    (hA0 : (A 0).1 = (ch.bdry a₁.castSucc - ch.bdry 0) + (r a₁).1)
    (hA1 : (A 1).1 = (ch.bdry a₂.castSucc - ch.bdry 0) + (r a₂).1)
    (hB0 : (B 0).1 = (ch.bdry b₁.castSucc - ch.bdry 0) + (r b₁).1)
    (hB1 : (B 1).1 = (ch.bdry b₂.castSucc - ch.bdry 0) + (r b₂).1) :
    WordDuplicatorWins q ch.word ch.word A B := by
  have h1vec : ∀ {i : Fin ch.len}, (fun _ : Fin 1 => r i) = ![r i] := fun {_} =>
    funext fun j => by fin_cases j; rfl
  rcases lt_trichotomy a₁ a₂ with h1 | rfl | h1
  · have h2 : b₁ < b₂ := hlt.1 h1
    have hga : a₁.1 + 2 ≤ a₂.1 := by
      have : a₁.1 < a₂.1 := h1; rcases hspa with h | h | h <;> omega
    have hgb : b₁.1 + 2 ≤ b₂.1 := by
      have : b₁.1 < b₂.1 := h2; rcases hspb with h | h | h <;> omega
    refine ch.ef_equiv_intervals (by omega) 2
      ![a₁.1, a₂.1] ![a₁.1, a₂.1] ![b₁.1, b₂.1] ![b₁.1, b₂.1]
      (fun t => by fin_cases t <;> simp <;> omega) (fun t => by fin_cases t <;> simp)
      (fun t => by fin_cases t <;> simp <;> omega)
      (fun t ht => by have ht0 : t = 0 := (by omega); simp only [ht0]; exact hga)
      (fun t => by fin_cases t <;> simp <;> omega) (fun t => by fin_cases t <;> simp)
      (fun t => by fin_cases t <;> simp <;> omega)
      (fun t ht => by have ht0 : t = 0 := (by omega); simp only [ht0]; exact hgb)
      (fun _ => 1) (fun | 0, _ => r a₁ | 1, _ => r a₂) (fun | 0, _ => r b₁ | 1, _ => r b₂)
      (fun t => by
        fin_cases t
        · dsimp only [Matrix.cons_val_zero]; rw [h1vec, h1vec]; exact hr a₁ b₁
        · dsimp only [Matrix.cons_val_one]; rw [h1vec, h1vec]; exact hr a₂ b₂)
      (fun p : Fin 2 => ⟨p, 0⟩) A B
      (fun p => by fin_cases p <;> [exact hA0; exact hA1])
      (fun p => by fin_cases p <;> [exact hB0; exact hB1])
  · have h2 : b₁ = b₂ := heq.1 rfl
    subst h2
    refine ch.ef_equiv_intervals (by omega) 1 (fun _ => a₁.1) (fun _ => a₁.1)
      (fun _ => b₁.1) (fun _ => b₁.1)
      (fun _ => ha1.1) (fun _ => le_refl _) (fun _ => ha1.2) (fun _ ht => by omega)
      (fun _ => hb1.1) (fun _ => le_refl _) (fun _ => hb1.2) (fun _ ht => by omega)
      (fun _ => 1) (fun _ _ => r a₁) (fun _ _ => r b₁)
      (fun _ => by rw [h1vec, h1vec]; exact hr a₁ b₁)
      (fun _ => ⟨0, 0⟩) A B
      (fun p => by fin_cases p <;> [exact hA0; exact hA1])
      (fun p => by fin_cases p <;> [exact hB0; exact hB1])
  · have h2 : b₂ < b₁ := by
      rcases lt_trichotomy b₁ b₂ with h | rfl | h
      · exact absurd (hlt.2 h) (not_lt.2 (le_of_lt h1))
      · exact absurd (heq.2 rfl) (ne_of_gt h1)
      · exact h
    have hga : a₂.1 + 2 ≤ a₁.1 := by
      have : a₂.1 < a₁.1 := h1; rcases hspa with h | h | h <;> omega
    have hgb : b₂.1 + 2 ≤ b₁.1 := by
      have : b₂.1 < b₁.1 := h2; rcases hspb with h | h | h <;> omega
    refine ch.ef_equiv_intervals (by omega) 2
      ![a₂.1, a₁.1] ![a₂.1, a₁.1] ![b₂.1, b₁.1] ![b₂.1, b₁.1]
      (fun t => by fin_cases t <;> simp <;> omega) (fun t => by fin_cases t <;> simp)
      (fun t => by fin_cases t <;> simp <;> omega)
      (fun t ht => by have ht0 : t = 0 := (by omega); simp only [ht0]; exact hga)
      (fun t => by fin_cases t <;> simp <;> omega) (fun t => by fin_cases t <;> simp)
      (fun t => by fin_cases t <;> simp <;> omega)
      (fun t ht => by have ht0 : t = 0 := (by omega); simp only [ht0]; exact hgb)
      (fun _ => 1) (fun | 0, _ => r a₂ | 1, _ => r a₁) (fun | 0, _ => r b₂ | 1, _ => r b₁)
      (fun t => by
        fin_cases t
        · dsimp only [Matrix.cons_val_zero]; rw [h1vec, h1vec]; exact hr a₂ b₂
        · dsimp only [Matrix.cons_val_one]; rw [h1vec, h1vec]; exact hr a₁ b₁)
      (fun p : Fin 2 => ⟨if p = 0 then 1 else 0, 0⟩) A B
      (fun p => by fin_cases p <;> [exact hA0; exact hA1])
      (fun p => by fin_cases p <;> [exact hB0; exact hB1])

/-- `4`-pebble same-chain EF transfer for arbitrary 2-spaced tuples `a, b : Fin 4 → Fin ch.len`
with the same order type, using simultaneous 2-pebble representatives `(rx, ry)`. -/
private theorem homogChain_ef_4pebbles {Γ : Type*} {u : List Γ} {q : ℕ}
    (ch : HomogChain u (q + 2))
    (rx ry : ∀ i : Fin ch.len, Fin (ch.block i).length)
    (hxy : ∀ i₁ i₂,
      WordDuplicatorWins q (ch.block i₁) (ch.block i₂) ![rx i₁, ry i₁] ![rx i₂, ry i₂])
    (a b : Fin 4 → Fin ch.len) (sel : Fin 4 → Fin 2)
    (ha_in : ∀ k, 1 ≤ (a k).1 ∧ (a k).1 + 1 < ch.len)
    (hb_in : ∀ k, 1 ≤ (b k).1 ∧ (b k).1 + 1 < ch.len)
    (hspa : ∀ u v, Spaced2 (a u).1 (a v).1) (hspb : ∀ u v, Spaced2 (b u).1 (b v).1)
    (hord : ∀ u v, (a u < a v ↔ b u < b v) ∧ (a u = a v ↔ b u = b v))
    (A B : Fin 4 → Fin ch.word.length)
    (hA : ∀ k, (A k).1 = (ch.bdry (a k).castSucc - ch.bdry 0) +
      ((![rx (a k), ry (a k)] : Fin 2 → Fin (ch.block (a k)).length) (sel k)).1)
    (hB : ∀ k, (B k).1 = (ch.bdry (b k).castSucc - ch.bdry 0) +
      ((![rx (b k), ry (b k)] : Fin 2 → Fin (ch.block (b k)).length) (sel k)).1) :
    WordDuplicatorWins q ch.word ch.word A B := by
  classical
  let Aset : Finset (Fin ch.len) := Finset.univ.image a
  let Bset : Finset (Fin ch.len) := Finset.univ.image b
  have ha_mem : ∀ k, a k ∈ Aset := fun k => Finset.mem_image.2 ⟨k, Finset.mem_univ k, rfl⟩
  have hb_mem : ∀ k, b k ∈ Bset := fun k => Finset.mem_image.2 ⟨k, Finset.mem_univ k, rfl⟩
  let toB : Aset → Bset := fun x =>
    let k := Classical.choose (Finset.mem_image.1 x.2)
    ⟨b k, hb_mem k⟩
  let toA : Bset → Aset := fun y =>
    let k := Classical.choose (Finset.mem_image.1 y.2)
    ⟨a k, ha_mem k⟩
  have htoB_a : ∀ k, (toB ⟨a k, ha_mem k⟩).1 = b k := fun k => by
    dsimp only [toB]
    have hspec := (Classical.choose_spec (Finset.mem_image.1 (ha_mem k))).2
    exact (hord _ k).2.1 hspec
  have htoA_b : ∀ k, (toA ⟨b k, hb_mem k⟩).1 = a k := fun k => by
    dsimp only [toA]
    have hspec := (Classical.choose_spec (Finset.mem_image.1 (hb_mem k))).2
    exact (hord _ k).2.2 hspec
  let iso : Aset ≃o Bset :=
    { toFun := toB
      invFun := toA
      left_inv := fun x => by
        rcases Finset.mem_image.1 x.2 with ⟨k, _, hk⟩
        apply Subtype.ext
        have hx : x = ⟨a k, ha_mem k⟩ := Subtype.ext hk.symm
        have h1 : toB ⟨a k, ha_mem k⟩ = ⟨b k, hb_mem k⟩ := Subtype.ext (htoB_a k)
        rw [hx, h1]; exact htoA_b k
      right_inv := fun y => by
        rcases Finset.mem_image.1 y.2 with ⟨k, _, hk⟩
        apply Subtype.ext
        have hy : y = ⟨b k, hb_mem k⟩ := Subtype.ext hk.symm
        have h1 : toA ⟨b k, hb_mem k⟩ = ⟨a k, ha_mem k⟩ := Subtype.ext (htoA_b k)
        rw [hy, h1]; exact htoB_a k
      map_rel_iff' := fun {x₁ x₂} => by
        rcases Finset.mem_image.1 x₁.2 with ⟨k₁, _, hk₁⟩
        rcases Finset.mem_image.1 x₂.2 with ⟨k₂, _, hk₂⟩
        have h1 : x₁ = ⟨a k₁, ha_mem k₁⟩ := Subtype.ext hk₁.symm
        have h2 : x₂ = ⟨a k₂, ha_mem k₂⟩ := Subtype.ext hk₂.symm
        rw [h1, h2]
        change (toB ⟨a k₁, ha_mem k₁⟩).1 ≤ (toB ⟨a k₂, ha_mem k₂⟩).1 ↔ a k₁ ≤ a k₂
        rw [htoB_a k₁, htoB_a k₂, le_iff_lt_or_eq, le_iff_lt_or_eq]
        exact or_congr (hord k₁ k₂).1.symm (hord k₁ k₂).2.symm }
  have hcard : Aset.card = Bset.card := by
    simpa [Fintype.card_coe] using Fintype.card_congr iso.toEquiv
  let fA : Fin Aset.card ≃o Aset := Aset.orderIsoOfFin rfl
  let fB : Fin Aset.card ≃o Bset := Bset.orderIsoOfFin hcard.symm
  have hiso_eq : fA.trans iso = fB := orderIso_fin_unique (fA.trans iso) fB
  have hsymm_eq : ∀ k : Fin 4, fA.symm ⟨a k, ha_mem k⟩ = fB.symm ⟨b k, hb_mem k⟩ := fun k => by
    apply fB.injective
    rw [fB.apply_symm_apply, ← hiso_eq]
    simp only [OrderIso.trans_apply, fA.apply_symm_apply]
    exact Subtype.ext (htoB_a k)
  refine ch.ef_equiv_intervals (by omega) Aset.card
    (fun t => (fA t).1.1) (fun t => (fA t).1.1)
    (fun t => (fB t).1.1) (fun t => (fB t).1.1)
    (fun t => by rcases Finset.mem_image.1 (fA t).2 with ⟨k, _, hk⟩; rw [← hk]; exact (ha_in k).1)
    (fun _ => le_refl _)
    (fun t => by rcases Finset.mem_image.1 (fA t).2 with ⟨k, _, hk⟩; rw [← hk]; exact (ha_in k).2)
    (fun t ht => by
      rcases Finset.mem_image.1 (fA ⟨t, by omega⟩).2 with ⟨k₁, _, hk₁⟩
      rcases Finset.mem_image.1 (fA ⟨t + 1, ht⟩).2 with ⟨k₂, _, hk₂⟩
      have hlt : (fA ⟨t, by omega⟩).1.1 < (fA ⟨t + 1, ht⟩).1.1 :=
        fA.strictMono (Fin.mk_lt_mk.2 (by omega))
      rw [← hk₁, ← hk₂] at hlt ⊢
      rcases hspa k₁ k₂ with h | h | h <;> omega)
    (fun t => by rcases Finset.mem_image.1 (fB t).2 with ⟨k, _, hk⟩; rw [← hk]; exact (hb_in k).1)
    (fun _ => le_refl _)
    (fun t => by rcases Finset.mem_image.1 (fB t).2 with ⟨k, _, hk⟩; rw [← hk]; exact (hb_in k).2)
    (fun t ht => by
      rcases Finset.mem_image.1 (fB ⟨t, by omega⟩).2 with ⟨k₁, _, hk₁⟩
      rcases Finset.mem_image.1 (fB ⟨t + 1, ht⟩).2 with ⟨k₂, _, hk₂⟩
      have hlt : (fB ⟨t, by omega⟩).1.1 < (fB ⟨t + 1, ht⟩).1.1 :=
        fB.strictMono (Fin.mk_lt_mk.2 (by omega))
      rw [← hk₁, ← hk₂] at hlt ⊢
      rcases hspb k₁ k₂ with h | h | h <;> omega)
    (fun _ => 2)
    (fun t => ![rx (fA t).1, ry (fA t).1])
    (fun t => ![rx (fB t).1, ry (fB t).1])
    (fun t => hxy (fA t).1 (fB t).1)
    (fun k => ⟨fA.symm ⟨a k, ha_mem k⟩, sel k⟩) A B
    (fun k => by
      rw [hA k]
      have hfk : (fA (fA.symm ⟨a k, ha_mem k⟩)).1 = a k :=
        congrArg Subtype.val (fA.apply_symm_apply ⟨a k, ha_mem k⟩)
      have hdep : ∀ x y : Fin ch.len, x = y →
          ch.bdry x.castSucc - ch.bdry 0 +
            ((![rx x, ry x] : Fin 2 → Fin (ch.block x).length) (sel k)).1 =
          ch.bdry y.castSucc - ch.bdry 0 +
            ((![rx y, ry y] : Fin 2 → Fin (ch.block y).length) (sel k)).1 := by
        rintro x _ rfl; rfl
      exact hdep (a k) _ hfk.symm)
    (fun k => by
      rw [hB k]
      have hfk : (fB (fA.symm ⟨a k, ha_mem k⟩)).1 = b k := by
        rw [hsymm_eq k]
        exact congrArg Subtype.val (fB.apply_symm_apply ⟨b k, hb_mem k⟩)
      have hdep : ∀ x y : Fin ch.len, x = y →
          ch.bdry x.castSucc - ch.bdry 0 +
            ((![rx x, ry x] : Fin 2 → Fin (ch.block x).length) (sel k)).1 =
          ch.bdry y.castSucc - ch.bdry 0 +
            ((![rx y, ry y] : Fin 2 → Fin (ch.block y).length) (sel k)).1 := by
        rintro x _ rfl; rfl
      exact hdep (b k) _ hfk.symm)

/-- `4`-pebble same-chain EF transfer when all 4 block indices `a : Fin 4 → Fin ch.len` are
pairwise 2-spaced and distinct (allowing arbitrary per-pebble offsets of matching 1-pebble
rank types on the exact same 4 blocks!). -/
private theorem homogChain_ef_4distinct {Γ : Type*} {u : List Γ} {q : ℕ}
    (ch : HomogChain u (q + 2))
    (a : Fin 4 → Fin ch.len)
    (ha_in : ∀ k, 1 ≤ (a k).1 ∧ (a k).1 + 1 < ch.len)
    (hdist : ∀ k₁ k₂, k₁ ≠ k₂ → (a k₁).1 + 2 ≤ (a k₂).1 ∨ (a k₂).1 + 2 ≤ (a k₁).1)
    (ox oy : ∀ k : Fin 4, Fin (ch.block (a k)).length)
    (hmatch : ∀ k, WordDuplicatorWins q (ch.block (a k)) (ch.block (a k)) ![ox k] ![oy k])
    (A B : Fin 4 → Fin ch.word.length)
    (hA : ∀ k, (A k).1 = (ch.bdry (a k).castSucc - ch.bdry 0) + (ox k).1)
    (hB : ∀ k, (B k).1 = (ch.bdry (a k).castSucc - ch.bdry 0) + (oy k).1) :
    WordDuplicatorWins q ch.word ch.word A B := by
  classical
  have hinj : Function.Injective a := fun k₁ k₂ heq => by
    by_contra hne
    rcases hdist k₁ k₂ hne with h | h <;> rw [heq] at h <;> omega
  let Aset : Finset (Fin ch.len) := Finset.univ.image a
  have ha_mem : ∀ k, a k ∈ Aset := fun k => Finset.mem_image.2 ⟨k, Finset.mem_univ k, rfl⟩
  let fA : Fin Aset.card ≃o Aset := Aset.orderIsoOfFin rfl
  let invK : Fin Aset.card → Fin 4 := fun t => Classical.choose (Finset.mem_image.1 (fA t).2)
  have hinvK : ∀ t, a (invK t) = (fA t).1 := fun t =>
    (Classical.choose_spec (Finset.mem_image.1 (fA t).2)).2
  have hinvK_a : ∀ k, invK (fA.symm ⟨a k, ha_mem k⟩) = k := fun k => hinj (by
    rw [hinvK]; exact congrArg Subtype.val (fA.apply_symm_apply ⟨a k, ha_mem k⟩))
  refine ch.ef_equiv_intervals (by omega) Aset.card
    (fun t => (a (invK t)).1) (fun t => (a (invK t)).1)
    (fun t => (a (invK t)).1) (fun t => (a (invK t)).1)
    (fun t => (ha_in (invK t)).1) (fun _ => le_refl _) (fun t => (ha_in (invK t)).2)
    (fun t ht => by
      have hlt : (a (invK ⟨t, by omega⟩)).1 < (a (invK ⟨t + 1, ht⟩)).1 := by
        rw [hinvK, hinvK]; exact fA.strictMono (Fin.mk_lt_mk.2 (by omega))
      have hne : invK ⟨t, by omega⟩ ≠ invK ⟨t + 1, ht⟩ := fun h => by rw [h] at hlt; omega
      rcases hdist _ _ hne with h | h <;> omega)
    (fun t => (ha_in (invK t)).1) (fun _ => le_refl _) (fun t => (ha_in (invK t)).2)
    (fun t ht => by
      have hlt : (a (invK ⟨t, by omega⟩)).1 < (a (invK ⟨t + 1, ht⟩)).1 := by
        rw [hinvK, hinvK]; exact fA.strictMono (Fin.mk_lt_mk.2 (by omega))
      have hne : invK ⟨t, by omega⟩ ≠ invK ⟨t + 1, ht⟩ := fun h => by rw [h] at hlt; omega
      rcases hdist _ _ hne with h | h <;> omega)
    (fun _ => 1)
    (fun t _ => ox (invK t)) (fun t _ => oy (invK t))
    (fun t => by
      have h1 : (fun _ : Fin 1 => ox (invK t)) = ![ox (invK t)] :=
        funext fun j => by fin_cases j; rfl
      have h2 : (fun _ : Fin 1 => oy (invK t)) = ![oy (invK t)] :=
        funext fun j => by fin_cases j; rfl
      rw [h1, h2]; exact hmatch (invK t))
    (fun k => ⟨fA.symm ⟨a k, ha_mem k⟩, 0⟩) A B
    (fun k => by
      rw [hA k]
      have hdep : ∀ k₁ k₂ : Fin 4, k₁ = k₂ →
          ch.bdry (a k₁).castSucc - ch.bdry 0 + (ox k₁).1 =
          ch.bdry (a k₂).castSucc - ch.bdry 0 + (ox k₂).1 := by rintro k₁ _ rfl; rfl
      exact hdep k _ (hinvK_a k).symm)
    (fun k => by
      rw [hB k]
      have hdep : ∀ k₁ k₂ : Fin 4, k₁ = k₂ →
          ch.bdry (a k₁).castSucc - ch.bdry 0 + (oy k₁).1 =
          ch.bdry (a k₂).castSucc - ch.bdry 0 + (oy k₂).1 := by rintro k₁ _ rfl; rfl
      exact hdep k _ (hinvK_a k).symm)

/-- Relative position of an in-chain word index `x` inside `ch.word`. -/
private def HomogChain.relPos {Γ : Type*} {u : List Γ} {n : ℕ} (ch : HomogChain u n)
    (x : Fin u.length) (hx : ch.bdry 0 ≤ x.1 ∧ x.1 < ch.bdry (Fin.last ch.len)) :
    Fin ch.word.length :=
  ⟨x.1 - ch.bdry 0, by
    rw [HomogChain.word_eq_slice, ch.slice_length (Nat.zero_le _) (le_refl _)]
    have h0 : ch.bdry ⟨0, by omega⟩ = ch.bdry 0 := rfl
    have hL : ch.bdry ⟨ch.len, by omega⟩ = ch.bdry (Fin.last ch.len) := rfl
    omega⟩

/-- Lift a single-chain 4-pebble EF strategy on chain `c` to `u` (when all 4 pebbles lie in `c`). -/
private theorem multiChain_ef_of_singleChain4 {Γ : Type*} {u : List Γ} {q : ℕ}
    (ctx : MultiChainCtx u (q + 2)) (c : Fin ctx.numChains)
    (A B : Fin 4 → Fin u.length)
    (hInA : ∀ k, (ctx.chain c).bdry 0 ≤ (A k).1 ∧
      (A k).1 < (ctx.chain c).bdry (Fin.last (ctx.chain c).len))
    (hInB : ∀ k, (ctx.chain c).bdry 0 ≤ (B k).1 ∧
      (B k).1 < (ctx.chain c).bdry (Fin.last (ctx.chain c).len))
    (hwin : WordDuplicatorWins q (ctx.chain c).word (ctx.chain c).word
      (fun k => (ctx.chain c).relPos (A k) (hInA k))
      (fun k => (ctx.chain c).relPos (B k) (hInB k))) :
    WordDuplicatorWins q u u A B := by
  refine ctx.ef_equiv A B (fun _ => some c) (fun _ h => by cases h)
    (fun k c' h => by rcases Option.some.inj h with rfl; exact hInA k)
    (fun k c' h => by rcases Option.some.inj h with rfl; exact hInB k) fun c' => ?_
  by_cases hcc : c = c'
  · subst hcc
    have hps : (List.finRange 4).filter (fun _ => decide (some c = some c)) = List.finRange 4 := by
      simp
    have hlen : ((List.finRange 4).filter (fun _ => decide (some c = some c))).length = 4 := by
      rw [hps, List.length_finRange]
    let ρ : Fin ((List.finRange 4).filter (fun _ => decide (some c = some c))).length → Fin 4 :=
      fun j => j.cast hlen
    have hre := wordDuplicatorWins_comp_reindex ρ hwin
    have hget : ∀ j : Fin ((List.finRange 4).filter (fun _ => decide (some c = some c))).length,
        ((List.finRange 4).filter (fun _ => decide (some c = some c)))[j.1]'j.2 = ρ j := fun j => by
      have := List.getElem_of_eq hps j.2
      rw [this, List.getElem_finRange]; rfl
    convert hre using 1
    · funext j; exact Fin.ext (by
        change (A (((List.finRange 4).filter _)[j.1]'j.2)).1 - _ = (A (ρ j)).1 - _
        rw [hget j])
    · funext j; exact Fin.ext (by
        change (B (((List.finRange 4).filter _)[j.1]'j.2)).1 - _ = (B (ρ j)).1 - _
        rw [hget j])
  · have hps : (List.finRange 4).filter (fun _ => decide (some c = some c')) = [] := by
      rw [List.filter_eq_nil_iff]; intro _ _; simp [hcc]
    have hlen : ((List.finRange 4).filter (fun _ => decide (some c = some c'))).length = 0 := by
      rw [hps]; rfl
    convert wordDuplicatorWins_comp_reindex (fun j : Fin ((List.finRange 4).filter _).length =>
        j.cast hlen) (WordDuplicatorWins.refl q (ctx.chain c').word Fin.elim0) using 1 <;>
      (funext j; exact (j.cast hlen).elim0)

/-! ## `PrimInfo` and primary-coordinate self-monotonicity theorem -/

/-- Primary chain, direction, coordinate selector, gap-`20` self-monotonicity on `[12, len - 12)`,
and localized `[t - 2, t + 2]` box witnesses for a realizable active type `α`. -/
structure ActiveSpec.PrimInfo {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ} {E : ℕ}
    (ctx : MultiChainCtx u (I.qRank + 2)) (extPos : Fin E → Fin u.length)
    (α : ActiveSpec Γ I.qRank ctx.numChains E) where
  /-- Primary homogeneous chain. -/
  chain : Fin ctx.numChains
  /-- Direction: `false` = ascending, `true` = descending. -/
  desc : Bool
  /-- Whether the primary coordinate is `p.1` (`false`) or `p.2` (`true`). -/
  useSecond : Bool
  /-- The primary coordinate indeed lands in `chain`. -/
  coordChain_eq : α.coordChain (if useSecond then 1 else 0) = some chain
  /-- Self-monotonicity at gap `20` on `[12, len - 12)`. -/
  self_mono : ∀ {p q : Fin u.length × Fin u.length}
    {i j : Fin (ctx.chain chain).len}
    {oi : Fin ((ctx.chain chain).block i).length}
    {oj : Fin ((ctx.chain chain).block j).length},
    α.RealizesMargin ctx extPos 12 p → α.RealizesMargin ctx extPos 12 q →
    (if useSecond then p.2 else p.1) = ctx.posOf chain i oi →
    (if useSecond then q.2 else q.1) = ctx.posOf chain j oj →
    i.1 + 20 ≤ j.1 →
    (if desc then I.relLt u q p else I.relLt u p q)
  /-- Localized box witness at any `t` with margin `loB + 2` and secondary-chain choice `s`. -/
  box_witness : ∀ (loB : ℕ) (_hloB : 2 ≤ loB)
    (t : Fin (ctx.chain chain).len)
    (_ht : loB + 2 ≤ t.1 ∧ t.1 + loB + 2 < (ctx.chain chain).len)
    (s : ∀ c : Fin ctx.numChains, Fin (ctx.chain c).len)
    (_hs : ∀ c, loB ≤ (s c).1 ∧ (s c).1 + loB < (ctx.chain c).len),
    ∃ (p : Fin u.length × Fin u.length)
      (ot : Fin ((ctx.chain chain).block t).length),
      α.RealizesMargin ctx extPos loB p ∧
      (if useSecond then p.2 else p.1) = ctx.posOf chain t ot ∧
      α.InChainBox ctx p chain (t.1 - 2) (t.1 + 2) ∧
      (∀ c' : Fin ctx.numChains, c' ≠ chain → α.InChainBox ctx p c' (s c').1 (s c').1)

/-- Unified 1D `PrimInfo` constructor for all five 1-index types (`diag`, `adjUp`, `adjDown`,
`extRight`, `extLeft`). -/
private theorem primInfo_of_1d {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ} (hvalid : ∃ v, I.Represents u v) {E : ℕ}
    (ctx : MultiChainCtx u (I.qRank + 2)) (hlen : ∀ c, chainMinLen ≤ (ctx.chain c).len)
    (extPos : Fin E → Fin u.length) (hext : ∀ e, ctx.IsExtPos (extPos e))
    {α : ActiveSpec Γ I.qRank ctx.numChains E}
    (hdom : ∀ p, α.RealizesMargin ctx extPos 2 p → p ∈ I.dom u)
    (c : Fin ctx.numChains) (useSecond : Bool)
    (hcc : α.coordChain (if useSecond then 1 else 0) = some c)
    (honly : ∀ c' : Fin ctx.numChains, c' ≠ c → ¬ α.usesChain c')
    (hbox_real : ∀ {p : Fin u.length × Fin u.length} {i : Fin (ctx.chain c).len}
      {oi : Fin ((ctx.chain c).block i).length},
      α.RealizesMargin ctx extPos 12 p →
      (if useSecond then p.2 else p.1) = ctx.posOf c i oi →
      α.InChainBox ctx p c i.1 (i.1 + 1))
    (hbw : ∀ (loB : ℕ) (_hloB : 2 ≤ loB)
      (t : Fin (ctx.chain c).len)
      (_ht : loB + 2 ≤ t.1 ∧ t.1 + loB + 2 < (ctx.chain c).len)
      (s : ∀ c' : Fin ctx.numChains, Fin (ctx.chain c').len)
      (_hs : ∀ c', loB ≤ (s c').1 ∧ (s c').1 + loB < (ctx.chain c').len),
      ∃ (p : Fin u.length × Fin u.length)
        (ot : Fin ((ctx.chain c).block t).length),
        α.RealizesMargin ctx extPos loB p ∧
        (if useSecond then p.2 else p.1) = ctx.posOf c t ot ∧
        α.InChainBox ctx p c (t.1 - 2) (t.1 + 2) ∧
        (∀ c' : Fin ctx.numChains, c' ≠ c → α.InChainBox ctx p c' (s c').1 (s c').1)) :
    Nonempty (α.PrimInfo I ctx extPos) := by
  let _ := domElemLinearOrder I hvalid
  have hmc : chainMinLen ≤ (ctx.chain c).len := hlen c
  let s₀ : ∀ c' : Fin ctx.numChains, Fin (ctx.chain c').len := fun c' =>
    ⟨14, by have := hlen c'; rw [chainMinLen_eq] at *; omega⟩
  have hs₀ : ∀ c', 12 ≤ (s₀ c').1 ∧ (s₀ c').1 + 12 < (ctx.chain c').len := fun c' => by
    have := hlen c'; dsimp only [s₀]; rw [chainMinLen_eq] at *; omega
  obtain ⟨w₁, ow₁, hw1_r, hw1_p, hw1_b, _⟩ := hbw 12 (by omega)
    ⟨14, by rw [chainMinLen_eq] at *; omega⟩
    (by dsimp only; rw [chainMinLen_eq] at *; omega) s₀ hs₀
  obtain ⟨w₂, ow₂, hw2_r, hw2_p, hw2_b, _⟩ := hbw 12 (by omega)
    ⟨20, by rw [chainMinLen_eq] at *; omega⟩
    (by dsimp only; rw [chainMinLen_eq] at *; omega) s₀ hs₀
  have hne : (⟨w₁, hdom w₁ (hw1_r.mono (by omega))⟩ : DomElem I u) ≠
      ⟨w₂, hdom w₂ (hw2_r.mono (by omega))⟩ := by
    intro heq
    have hval : w₁ = w₂ := congrArg DomElem.val heq
    have hcoord : ctx.posOf c ⟨14, by rw [chainMinLen_eq] at *; omega⟩ ow₁ =
        ctx.posOf c ⟨20, by rw [chainMinLen_eq] at *; omega⟩ ow₂ := by
      cases useSecond <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw1_p hw2_p <;>
        rw [← hw1_p, ← hw2_p, hval]
    have hbeq := congrArg Fin.val (ctx.posOf_block_eq c hcoord)
    dsimp only at hbeq; omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨⟨c, false, useSecond, hcc, ?_, hbw⟩⟩
    intro p q i j oi oj hp hq hpi hqj hij
    have hef := α.ef_equiv_pair_sep ctx extPos hext
      (hp.mono (by omega)) (hw1_r.mono (by omega)) (hq.mono (by omega)) (hw2_r.mono (by omega))
      fun c' hc' _ => by
        by_cases hcc' : c' = c
        · subst hcc'
          left
          refine ⟨i.1, i.1 + 1, j.1, j.1 + 1, 14 - 2, 14 + 2, 20 - 2, 20 + 2,
            hbox_real hp hpi, hbox_real hq hqj, by omega, hw1_b, hw2_b, by omega⟩
        · exact absurd hc' (honly c' hcc')
    exact (I.relLt_iff_of_ef (le_refl _) hef).2 hlt
  · refine ⟨⟨c, true, useSecond, hcc, ?_, hbw⟩⟩
    intro p q i j oi oj hp hq hpi hqj hij
    have hef := α.ef_equiv_pair_sep ctx extPos hext
      (hq.mono (by omega)) (hw2_r.mono (by omega)) (hp.mono (by omega)) (hw1_r.mono (by omega))
      fun c' hc' _ => by
        by_cases hcc' : c' = c
        · subst hcc'
          right
          refine ⟨j.1, j.1 + 1, i.1, i.1 + 1, 20 - 2, 20 + 2, 14 - 2, 14 + 2,
            hbox_real hq hqj, hbox_real hp hpi, by omega, hw2_b, hw1_b, by omega⟩
        · exact absurd hc' (honly c' hcc')
    exact (I.relLt_iff_of_ef (le_refl _) hef).2 hgt

/-- Lift two 2-pebble EF strategies on distinct chains `c₁ ≠ c₂` to `![x₁, y₁, x₂, y₂]`. -/
private theorem multiChain_ef_2chains {Γ : Type*} {u : List Γ} {q : ℕ}
    (ctx : MultiChainCtx u (q + 2)) {c₁ c₂ : Fin ctx.numChains} (hne : c₁ ≠ c₂)
    (A B : Fin 4 → Fin u.length)
    (hInA1 : ∀ k : Fin 2, (ctx.chain c₁).bdry 0 ≤ (A (if k = 0 then 0 else 2)).1 ∧
      (A (if k = 0 then 0 else 2)).1 < (ctx.chain c₁).bdry (Fin.last (ctx.chain c₁).len))
    (hInA2 : ∀ k : Fin 2, (ctx.chain c₂).bdry 0 ≤ (A (if k = 0 then 1 else 3)).1 ∧
      (A (if k = 0 then 1 else 3)).1 < (ctx.chain c₂).bdry (Fin.last (ctx.chain c₂).len))
    (hInB1 : ∀ k : Fin 2, (ctx.chain c₁).bdry 0 ≤ (B (if k = 0 then 0 else 2)).1 ∧
      (B (if k = 0 then 0 else 2)).1 < (ctx.chain c₁).bdry (Fin.last (ctx.chain c₁).len))
    (hInB2 : ∀ k : Fin 2, (ctx.chain c₂).bdry 0 ≤ (B (if k = 0 then 1 else 3)).1 ∧
      (B (if k = 0 then 1 else 3)).1 < (ctx.chain c₂).bdry (Fin.last (ctx.chain c₂).len))
    (hwin1 : WordDuplicatorWins q (ctx.chain c₁).word (ctx.chain c₁).word
      (fun k : Fin 2 => (ctx.chain c₁).relPos (A (if k = 0 then 0 else 2)) (hInA1 k))
      (fun k : Fin 2 => (ctx.chain c₁).relPos (B (if k = 0 then 0 else 2)) (hInB1 k)))
    (hwin2 : WordDuplicatorWins q (ctx.chain c₂).word (ctx.chain c₂).word
      (fun k : Fin 2 => (ctx.chain c₂).relPos (A (if k = 0 then 1 else 3)) (hInA2 k))
      (fun k : Fin 2 => (ctx.chain c₂).relPos (B (if k = 0 then 1 else 3)) (hInB2 k))) :
    WordDuplicatorWins q u u A B := by
  let inCh : Fin 4 → Option (Fin ctx.numChains) := ![some c₁, some c₂, some c₁, some c₂]
  refine ctx.ef_equiv A B inCh (fun k h => by fin_cases k <;> simp [inCh] at h)
    (fun k c h => by
      fin_cases k
      · rcases Option.some.inj h with rfl; exact hInA1 0
      · rcases Option.some.inj h with rfl; exact hInA2 0
      · rcases Option.some.inj h with rfl; exact hInA1 1
      · rcases Option.some.inj h with rfl; exact hInA2 1)
    (fun k c h => by
      fin_cases k
      · rcases Option.some.inj h with rfl; exact hInB1 0
      · rcases Option.some.inj h with rfl; exact hInB2 0
      · rcases Option.some.inj h with rfl; exact hInB1 1
      · rcases Option.some.inj h with rfl; exact hInB2 1) fun c => ?_
  by_cases hc1 : c = c₁
  · subst hc1
    have hps : (List.finRange 4).filter (fun k => decide (inCh k = some c)) = [0, 2] := by
      change List.filter (fun k => decide (inCh k = some c)) [0, 1, 2, 3] = [0, 2]
      simp [inCh, Ne.symm hne]
    have hlen : ((List.finRange 4).filter (fun k => decide (inCh k = some c))).length = 2 := by
      rw [hps]; rfl
    have hside : ∀ (X : Fin 4 → Fin u.length)
        (j : Fin ((List.finRange 4).filter (fun k => decide (inCh k = some c))).length),
        (X (((List.finRange 4).filter (fun k => decide (inCh k = some c)))[j.1]'j.2)).1 -
          (ctx.chain c).bdry 0 =
        (X (if j.cast hlen = 0 then 0 else 2)).1 - (ctx.chain c).bdry 0 := fun X j => by
      have hget := List.getElem_of_eq hps j.2
      have hlt : j.1 < 2 := by have := j.2; omega
      have : j.1 = 0 ∨ j.1 = 1 := by omega
      rcases this with hj | hj
      · have hj' : j.cast hlen = 0 := Fin.ext hj
        simp only [hj', ↓reduceIte]; rw [hget]; simp [hj]
      · have hj' : j.cast hlen = 1 := Fin.ext hj
        simp only [hj', show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte]; rw [hget]; simp [hj]
    have hre := wordDuplicatorWins_comp_reindex (fun j : Fin _ => j.cast hlen) hwin1
    convert hre using 1 <;> (funext j; exact Fin.ext (hside _ j))
  · by_cases hc2 : c = c₂
    · subst hc2
      have hps : (List.finRange 4).filter (fun k => decide (inCh k = some c)) = [1, 3] := by
        change List.filter (fun k => decide (inCh k = some c)) [0, 1, 2, 3] = [1, 3]
        simp [inCh, hne]
      have hlen : ((List.finRange 4).filter (fun k => decide (inCh k = some c))).length = 2 := by
        rw [hps]; rfl
      have hside : ∀ (X : Fin 4 → Fin u.length)
          (j : Fin ((List.finRange 4).filter (fun k => decide (inCh k = some c))).length),
          (X (((List.finRange 4).filter (fun k => decide (inCh k = some c)))[j.1]'j.2)).1 -
            (ctx.chain c).bdry 0 =
          (X (if j.cast hlen = 0 then 1 else 3)).1 - (ctx.chain c).bdry 0 := fun X j => by
        have hget := List.getElem_of_eq hps j.2
        have hlt : j.1 < 2 := by have := j.2; omega
        have : j.1 = 0 ∨ j.1 = 1 := by omega
        rcases this with hj | hj
        · have hj' : j.cast hlen = 0 := Fin.ext hj
          simp only [hj', ↓reduceIte]; rw [hget]; simp [hj]
        · have hj' : j.cast hlen = 1 := Fin.ext hj
          simp only [hj', show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte]; rw [hget]; simp [hj]
      have hre := wordDuplicatorWins_comp_reindex (fun j : Fin _ => j.cast hlen) hwin2
      convert hre using 1 <;> (funext j; exact Fin.ext (hside _ j))
    · have hps : (List.finRange 4).filter (fun k => decide (inCh k = some c)) = [] := by
        change List.filter (fun k => decide (inCh k = some c)) [0, 1, 2, 3] = []
        simp [inCh, Ne.symm hc1, Ne.symm hc2]
      have hlen : ((List.finRange 4).filter (fun k => decide (inCh k = some c))).length = 0 := by
        rw [hps]; rfl
      convert wordDuplicatorWins_comp_reindex (fun j : Fin ((List.finRange 4).filter _).length =>
          j.cast hlen) (WordDuplicatorWins.refl q (ctx.chain c).word Fin.elim0) using 1 <;>
        (funext j; exact (j.cast hlen).elim0)

/-- Among `{12, 15, 18}`, at least one index is 2-spaced from both `a` and `b`. -/
private theorem exists_spaced2_in_12_18 (a b : ℕ) :
    ∃ m : ℕ, 12 ≤ m ∧ m ≤ 18 ∧
      (m + 2 ≤ a ∨ a + 2 ≤ m) ∧ (m + 2 ≤ b ∨ b + 2 ≤ m) := by
  by_cases h12 : (12 + 2 ≤ a ∨ a + 2 ≤ 12) ∧ (12 + 2 ≤ b ∨ b + 2 ≤ 12)
  · exact ⟨12, le_refl _, by omega, h12.1, h12.2⟩
  · by_cases h15 : (15 + 2 ≤ a ∨ a + 2 ≤ 15) ∧ (15 + 2 ≤ b ∨ b + 2 ≤ 15)
    · exact ⟨15, by omega, by omega, h15.1, h15.2⟩
    · exact ⟨18, by omega, le_refl _, by omega, by omega⟩

/-- `PrimInfo` for `ActiveSpec.rect c₁ c₂ hne τ₁ τ₂`. -/
private theorem primInfo_rect {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ} (hvalid : ∃ v, I.Represents u v) {E : ℕ}
    (ctx : MultiChainCtx u (I.qRank + 2)) (hlen : ∀ c, chainMinLen ≤ (ctx.chain c).len)
    (extPos : Fin E → Fin u.length) (hext : ∀ e, ctx.IsExtPos (extPos e))
    {c₁ c₂ : Fin ctx.numChains} (hne : c₁ ≠ c₂)
    (τ₁ τ₂ : RankType (wordLanguage Γ) I.qRank 1)
    (hreal : ∃ p, (ActiveSpec.rect c₁ c₂ hne τ₁ τ₂).RealizesMargin ctx extPos 2 p)
    (hdom : ∀ p, (ActiveSpec.rect c₁ c₂ hne τ₁ τ₂).RealizesMargin ctx extPos 2 p → p ∈ I.dom u) :
    Nonempty ((ActiveSpec.rect c₁ c₂ hne τ₁ τ₂).PrimInfo I ctx extPos) := by
  classical
  let _ := domElemLinearOrder I hvalid
  let α : ActiveSpec Γ I.qRank ctx.numChains E := .rect c₁ c₂ hne τ₁ τ₂
  rcases hreal with ⟨_, i₀, j₀, ox₀, oy₀, _, _, _, _, htx₀, hty₀⟩
  let r₁ : ∀ i : Fin (ctx.chain c₁).len, Fin ((ctx.chain c₁).block i).length := fun i =>
    Classical.choose ((ctx.chain c₁).exists_rep1 ⟨i₀, ox₀, htx₀⟩ i)
  have hr₁ : ∀ i, wordRankType I.qRank ((ctx.chain c₁).block i) ![r₁ i] = τ₁ := fun i =>
    Classical.choose_spec ((ctx.chain c₁).exists_rep1 ⟨i₀, ox₀, htx₀⟩ i)
  let r₂ : ∀ j : Fin (ctx.chain c₂).len, Fin ((ctx.chain c₂).block j).length := fun j =>
    Classical.choose ((ctx.chain c₂).exists_rep1 ⟨j₀, oy₀, hty₀⟩ j)
  have hr₂ : ∀ j, wordRankType I.qRank ((ctx.chain c₂).block j) ![r₂ j] = τ₂ := fun j =>
    Classical.choose_spec ((ctx.chain c₂).exists_rep1 ⟨j₀, oy₀, hty₀⟩ j)
  have hm₁ : chainMinLen ≤ (ctx.chain c₁).len := hlen c₁
  have hm₂ : chainMinLen ≤ (ctx.chain c₂).len := hlen c₂
  let mkP : ∀ (i : Fin (ctx.chain c₁).len) (j : Fin (ctx.chain c₂).len),
      Fin u.length × Fin u.length := fun i j => (ctx.posOf c₁ i (r₁ i), ctx.posOf c₂ j (r₂ j))
  have hmkP_real : ∀ (loB : ℕ) (i : Fin (ctx.chain c₁).len) (j : Fin (ctx.chain c₂).len),
      InMargin (ctx.chain c₁) loB i → InMargin (ctx.chain c₂) loB j →
      α.RealizesMargin ctx extPos loB (mkP i j) := fun loB i j hi hj =>
    ⟨i, j, r₁ i, r₂ j, hi, hj, rfl, rfl, hr₁ i, hr₂ j⟩
  have hmkP_box1 : ∀ i j, α.InChainBox ctx (mkP i j) c₁ i.1 i.1 := fun i j =>
    ⟨fun _ => ⟨i, r₁ i, rfl, le_refl _, le_refl _⟩, fun h => absurd (Option.some.inj h).symm hne⟩
  have hmkP_box2 : ∀ i j, α.InChainBox ctx (mkP i j) c₂ j.1 j.1 := fun i j =>
    ⟨fun h => absurd (Option.some.inj h) hne, fun _ => ⟨j, r₂ j, rfl, le_refl _, le_refl _⟩⟩
  let f : Fin ((ctx.chain c₁).len - 4) × Fin ((ctx.chain c₂).len - 4) → DomElem I u := fun x =>
    let i : Fin (ctx.chain c₁).len := ⟨x.1.1 + 2, by omega⟩
    let j : Fin (ctx.chain c₂).len := ⟨x.2.1 + 2, by omega⟩
    ⟨mkP i j, hdom (mkP i j) (hmkP_real 2 i j
      ⟨by dsimp [i]; omega, by dsimp [i]; omega⟩ ⟨by dsimp [j]; omega, by dsimp [j]; omega⟩)⟩
  have hfinj : Function.Injective f := fun x y h => by
    have hv := Prod.mk.inj (congrArg DomElem.val h)
    have h1 := congrArg Fin.val (ctx.posOf_block_eq c₁ hv.1)
    have h2 := congrArg Fin.val (ctx.posOf_block_eq c₂ hv.2)
    refine Prod.ext (Fin.ext (by dsimp only at h1; omega)) (Fin.ext (by dsimp only at h2; omega))
  have hfinv : Rect2SpacedInv f :=
    fun i₁ i₂ i₁' i₂' j₁ j₂ j₁' j₂' hi1 hi2 hj1 hj2 hlti heqi hltj heqj => by
    let a₁ : Fin (ctx.chain c₁).len := ⟨i₁.1 + 2, by omega⟩
    let a₂ : Fin (ctx.chain c₁).len := ⟨i₂.1 + 2, by omega⟩
    let a₁' : Fin (ctx.chain c₁).len := ⟨i₁'.1 + 2, by omega⟩
    let a₂' : Fin (ctx.chain c₁).len := ⟨i₂'.1 + 2, by omega⟩
    let b₁ : Fin (ctx.chain c₂).len := ⟨j₁.1 + 2, by omega⟩
    let b₂ : Fin (ctx.chain c₂).len := ⟨j₂.1 + 2, by omega⟩
    let b₁' : Fin (ctx.chain c₂).len := ⟨j₁'.1 + 2, by omega⟩
    let b₂' : Fin (ctx.chain c₂).len := ⟨j₂'.1 + 2, by omega⟩
    have hef : WordDuplicatorWins I.qRank u u
        ![(mkP a₁ b₁).1, (mkP a₁ b₁).2, (mkP a₂ b₂).1, (mkP a₂ b₂).2]
        ![(mkP a₁' b₁').1, (mkP a₁' b₁').2, (mkP a₂' b₂').1, (mkP a₂' b₂').2] := by
      refine multiChain_ef_2chains ctx hne _ _
        (fun k => by fin_cases k <;> exact ctx.posOf_in_chain c₁ _ _)
        (fun k => by fin_cases k <;> exact ctx.posOf_in_chain c₂ _ _)
        (fun k => by fin_cases k <;> exact ctx.posOf_in_chain c₁ _ _)
        (fun k => by fin_cases k <;> exact ctx.posOf_in_chain c₂ _ _) ?_ ?_
      · refine homogChain_ef_2pebbles (ctx.chain c₁) r₁
          (fun x y => wordRankType_eq_iff.1 ((hr₁ x).trans (hr₁ y).symm))
          (a₁ := a₁) (a₂ := a₂) (b₁ := a₁') (b₂ := a₂')
          ⟨by dsimp [a₁]; omega, by dsimp [a₁]; omega⟩
          ⟨by dsimp [a₂]; omega, by dsimp [a₂]; omega⟩
          ⟨by dsimp [a₁']; omega, by dsimp [a₁']; omega⟩
          ⟨by dsimp [a₂']; omega, by dsimp [a₂']; omega⟩
          (by simp only [spaced2_iff] at hi1 ⊢; dsimp only [a₁, a₂]; omega)
          (by simp only [spaced2_iff] at hi2 ⊢; dsimp only [a₁', a₂']; omega)
          (by simp only [Fin.lt_def] at hlti ⊢; dsimp only [a₁, a₂, a₁', a₂']; omega)
          (by simp only [Fin.ext_iff] at heqi ⊢; dsimp only [a₁, a₂, a₁', a₂']; omega) _ _
          (by simp [HomogChain.relPos, mkP, MultiChainCtx.posOf_val]
              have := (ctx.chain c₁).bdry_le (Fin.zero_le a₁.castSucc); omega)
          (by simp [HomogChain.relPos, mkP, MultiChainCtx.posOf_val]
              have := (ctx.chain c₁).bdry_le (Fin.zero_le a₂.castSucc); omega)
          (by simp [HomogChain.relPos, mkP, MultiChainCtx.posOf_val]
              have := (ctx.chain c₁).bdry_le (Fin.zero_le a₁'.castSucc); omega)
          (by simp [HomogChain.relPos, mkP, MultiChainCtx.posOf_val]
              have := (ctx.chain c₁).bdry_le (Fin.zero_le a₂'.castSucc); omega)
      · refine homogChain_ef_2pebbles (ctx.chain c₂) r₂
          (fun x y => wordRankType_eq_iff.1 ((hr₂ x).trans (hr₂ y).symm))
          (a₁ := b₁) (a₂ := b₂) (b₁ := b₁') (b₂ := b₂')
          ⟨by dsimp [b₁]; omega, by dsimp [b₁]; omega⟩
          ⟨by dsimp [b₂]; omega, by dsimp [b₂]; omega⟩
          ⟨by dsimp [b₁']; omega, by dsimp [b₁']; omega⟩
          ⟨by dsimp [b₂']; omega, by dsimp [b₂']; omega⟩
          (by simp only [spaced2_iff] at hj1 ⊢; dsimp only [b₁, b₂]; omega)
          (by simp only [spaced2_iff] at hj2 ⊢; dsimp only [b₁', b₂']; omega)
          (by simp only [Fin.lt_def] at hltj ⊢; dsimp only [b₁, b₂, b₁', b₂']; omega)
          (by simp only [Fin.ext_iff] at heqj ⊢; dsimp only [b₁, b₂, b₁', b₂']; omega) _ _
          (by simp [HomogChain.relPos, mkP, MultiChainCtx.posOf_val]
              have := (ctx.chain c₂).bdry_le (Fin.zero_le b₁.castSucc); omega)
          (by simp [HomogChain.relPos, mkP, MultiChainCtx.posOf_val]
              have := (ctx.chain c₂).bdry_le (Fin.zero_le b₂.castSucc); omega)
          (by simp [HomogChain.relPos, mkP, MultiChainCtx.posOf_val]
              have := (ctx.chain c₂).bdry_le (Fin.zero_le b₁'.castSucc); omega)
          (by simp [HomogChain.relPos, mkP, MultiChainCtx.posOf_val]
              have := (ctx.chain c₂).bdry_le (Fin.zero_le b₂'.castSucc); omega)
    exact I.relLt_iff_of_ef (le_refl _) hef
  have hbw1 : ∀ (loB : ℕ) (_hloB : 2 ≤ loB) (t : Fin (ctx.chain c₁).len)
      (_ht : loB + 2 ≤ t.1 ∧ t.1 + loB + 2 < (ctx.chain c₁).len)
      (s : ∀ c : Fin ctx.numChains, Fin (ctx.chain c).len)
      (_hs : ∀ c, loB ≤ (s c).1 ∧ (s c).1 + loB < (ctx.chain c).len),
      ∃ (p : Fin u.length × Fin u.length) (ot : Fin ((ctx.chain c₁).block t).length),
        α.RealizesMargin ctx extPos loB p ∧ p.1 = ctx.posOf c₁ t ot ∧
        α.InChainBox ctx p c₁ (t.1 - 2) (t.1 + 2) ∧
        (∀ c' : Fin ctx.numChains, c' ≠ c₁ → α.InChainBox ctx p c' (s c').1 (s c').1) := by
    intro loB _ t ht s hs
    refine ⟨mkP t (s c₂), r₁ t,
      hmkP_real loB t (s c₂) ⟨by omega, by omega⟩ (hs c₂), rfl,
      ⟨fun _ => ⟨t, r₁ t, rfl, by omega, by omega⟩, fun h => absurd (Option.some.inj h).symm hne⟩,
      fun c' hc' => ?_⟩
    by_cases hc2 : c' = c₂
    · subst hc2; exact hmkP_box2 t (s c')
    · exact ⟨fun h => absurd (Option.some.inj h).symm hc',
             fun h => absurd (Option.some.inj h).symm hc2⟩
  have hbw2 : ∀ (loB : ℕ) (_hloB : 2 ≤ loB) (t : Fin (ctx.chain c₂).len)
      (_ht : loB + 2 ≤ t.1 ∧ t.1 + loB + 2 < (ctx.chain c₂).len)
      (s : ∀ c : Fin ctx.numChains, Fin (ctx.chain c).len)
      (_hs : ∀ c, loB ≤ (s c).1 ∧ (s c).1 + loB < (ctx.chain c).len),
      ∃ (p : Fin u.length × Fin u.length) (ot : Fin ((ctx.chain c₂).block t).length),
        α.RealizesMargin ctx extPos loB p ∧ p.2 = ctx.posOf c₂ t ot ∧
        α.InChainBox ctx p c₂ (t.1 - 2) (t.1 + 2) ∧
        (∀ c' : Fin ctx.numChains, c' ≠ c₂ → α.InChainBox ctx p c' (s c').1 (s c').1) := by
    intro loB _ t ht s hs
    refine ⟨mkP (s c₁) t, r₂ t,
      hmkP_real loB (s c₁) t (hs c₁) ⟨by omega, by omega⟩, rfl,
      ⟨fun h => absurd (Option.some.inj h) hne, fun _ => ⟨t, r₂ t, rfl, by omega, by omega⟩⟩,
      fun c' hc' => ?_⟩
    by_cases hc1 : c' = c₁
    · subst hc1; exact hmkP_box1 (s c') t
    · exact ⟨fun h => absurd (Option.some.inj h).symm hc1,
             fun h => absurd (Option.some.inj h).symm hc'⟩
  have hrect_bridge : ∀ (desc : Bool) {p q : Fin u.length × Fin u.length}
      (ip im iq : Fin (ctx.chain c₁).len) (jp jm jq : Fin (ctx.chain c₂).len),
      α.RealizesMargin ctx extPos 2 p → α.RealizesMargin ctx extPos 2 q →
      (hip : InMargin (ctx.chain c₁) 2 ip) → (hjp : InMargin (ctx.chain c₂) 2 jp) →
      (him : InMargin (ctx.chain c₁) 2 im) → (hjm : InMargin (ctx.chain c₂) 2 jm) →
      (hiq : InMargin (ctx.chain c₁) 2 iq) → (hjq : InMargin (ctx.chain c₂) 2 jq) →
      α.InChainBox ctx p c₁ ip.1 ip.1 → α.InChainBox ctx p c₂ jp.1 jp.1 →
      α.InChainBox ctx q c₁ iq.1 iq.1 → α.InChainBox ctx q c₂ jq.1 jq.1 →
      (ip.1 + 2 ≤ im.1 ∨ im.1 + 2 ≤ ip.1) → (jp.1 + 2 ≤ jm.1 ∨ jm.1 + 2 ≤ jp.1) →
      (im.1 + 2 ≤ iq.1 ∨ iq.1 + 2 ≤ im.1) → (jm.1 + 2 ≤ jq.1 ∨ jq.1 + 2 ≤ jm.1) →
      (let a1 : Fin ((ctx.chain c₁).len - 4) := ⟨ip.1 - 2, by have := hip.1; have := hip.2; omega⟩
        let a2 : Fin ((ctx.chain c₁).len - 4) := ⟨im.1 - 2, by have := him.1; have := him.2; omega⟩
        let a3 : Fin ((ctx.chain c₁).len - 4) := ⟨iq.1 - 2, by have := hiq.1; have := hiq.2; omega⟩
        let b1 : Fin ((ctx.chain c₂).len - 4) := ⟨jp.1 - 2, by have := hjp.1; have := hjp.2; omega⟩
        let b2 : Fin ((ctx.chain c₂).len - 4) := ⟨jm.1 - 2, by have := hjm.1; have := hjm.2; omega⟩
        let b3 : Fin ((ctx.chain c₂).len - 4) := ⟨jq.1 - 2, by have := hjq.1; have := hjq.2; omega⟩
        (if desc then f (a2, b2) < f (a1, b1) else f (a1, b1) < f (a2, b2)) ∧
        (if desc then f (a3, b3) < f (a2, b2) else f (a2, b2) < f (a3, b3))) →
      (if desc then I.relLt u q p else I.relLt u p q) := by
    intro desc p q ip im iq jp jm jq hp hq hip hjp him hjm hiq hjq
      hpb1 hpb2 hqb1 hqb2 h1i h1j h2i h2j hfs
    dsimp only at hfs
    have hpm_real : α.RealizesMargin ctx extPos 2 (mkP im jm) := hmkP_real 2 im jm him hjm
    have hef1 : WordDuplicatorWins I.qRank u u
        ![p.1, p.2, (mkP im jm).1, (mkP im jm).2]
        ![(mkP ip jp).1, (mkP ip jp).2, (mkP im jm).1, (mkP im jm).2] := by
      refine α.ef_equiv_pair_sep ctx extPos hext hp (hmkP_real 2 ip jp hip hjp)
        hpm_real hpm_real fun c hc _ => ?_
      rcases hc with h | h <;> rcases Option.some.inj h with rfl
      · rcases h1i with h | h
        · exact Or.inl ⟨ip.1, ip.1, im.1, im.1, ip.1, ip.1, im.1, im.1,
            hpb1, hmkP_box1 im jm, h, hmkP_box1 ip jp, hmkP_box1 im jm, h⟩
        · exact Or.inr ⟨ip.1, ip.1, im.1, im.1, ip.1, ip.1, im.1, im.1,
            hpb1, hmkP_box1 im jm, h, hmkP_box1 ip jp, hmkP_box1 im jm, h⟩
      · rcases h1j with h | h
        · exact Or.inl ⟨jp.1, jp.1, jm.1, jm.1, jp.1, jp.1, jm.1, jm.1,
            hpb2, hmkP_box2 im jm, h, hmkP_box2 ip jp, hmkP_box2 im jm, h⟩
        · exact Or.inr ⟨jp.1, jp.1, jm.1, jm.1, jp.1, jp.1, jm.1, jm.1,
            hpb2, hmkP_box2 im jm, h, hmkP_box2 ip jp, hmkP_box2 im jm, h⟩
    have hef2 : WordDuplicatorWins I.qRank u u
        ![(mkP im jm).1, (mkP im jm).2, q.1, q.2]
        ![(mkP im jm).1, (mkP im jm).2, (mkP iq jq).1, (mkP iq jq).2] := by
      refine α.ef_equiv_pair_sep ctx extPos hext hpm_real hpm_real
        hq (hmkP_real 2 iq jq hiq hjq) fun c hc _ => ?_
      rcases hc with h | h <;> rcases Option.some.inj h with rfl
      · rcases h2i with h | h
        · exact Or.inl ⟨im.1, im.1, iq.1, iq.1, im.1, im.1, iq.1, iq.1,
            hmkP_box1 im jm, hqb1, h, hmkP_box1 im jm, hmkP_box1 iq jq, h⟩
        · exact Or.inr ⟨im.1, im.1, iq.1, iq.1, im.1, im.1, iq.1, iq.1,
            hmkP_box1 im jm, hqb1, h, hmkP_box1 im jm, hmkP_box1 iq jq, h⟩
      · rcases h2j with h | h
        · exact Or.inl ⟨jm.1, jm.1, jq.1, jq.1, jm.1, jm.1, jq.1, jq.1,
            hmkP_box2 im jm, hqb2, h, hmkP_box2 im jm, hmkP_box2 iq jq, h⟩
        · exact Or.inr ⟨jm.1, jm.1, jq.1, jq.1, jm.1, jm.1, jq.1, jq.1,
            hmkP_box2 im jm, hqb2, h, hmkP_box2 im jm, hmkP_box2 iq jq, h⟩
    have hfx : ∀ (a : Fin (ctx.chain c₁).len) (b : Fin (ctx.chain c₂).len)
        (ha : InMargin (ctx.chain c₁) 2 a) (hb : InMargin (ctx.chain c₂) 2 b),
        (f (⟨a.1 - 2, by have := ha.1; have := ha.2; omega⟩,
            ⟨b.1 - 2, by have := hb.1; have := hb.2; omega⟩)).val = mkP a b := fun a b ha hb => by
      dsimp only [f]
      have h1 : (⟨a.1 - 2 + 2, by omega⟩ : Fin (ctx.chain c₁).len) = a :=
        Fin.ext (by dsimp only; have := ha.1; omega)
      have h2 : (⟨b.1 - 2 + 2, by omega⟩ : Fin (ctx.chain c₂).len) = b :=
        Fin.ext (by dsimp only; have := hb.1; omega)
      rw [h1, h2]
    rcases hfs with ⟨hf1, hf2⟩
    cases desc
    · have ha : I.relLt u (mkP ip jp) (mkP im jm) := by
        change I.relLt u _ _ at hf1; rwa [hfx ip jp hip hjp, hfx im jm him hjm] at hf1
      have hb : I.relLt u (mkP im jm) (mkP iq jq) := by
        change I.relLt u _ _ at hf2; rwa [hfx im jm him hjm, hfx iq jq hiq hjq] at hf2
      exact lt_trans (α := DomElem I u) (a := ⟨p, hdom p hp⟩) (b := ⟨mkP im jm, hdom _ hpm_real⟩)
        (c := ⟨q, hdom q hq⟩)
        ((I.relLt_iff_of_ef (le_refl _) hef1).2 ha) ((I.relLt_iff_of_ef (le_refl _) hef2).2 hb)
    · have ha : I.relLt u (mkP im jm) (mkP ip jp) := by
        change I.relLt u _ _ at hf1; rwa [hfx ip jp hip hjp, hfx im jm him hjm] at hf1
      have hb : I.relLt u (mkP iq jq) (mkP im jm) := by
        change I.relLt u _ _ at hf2; rwa [hfx im jm him hjm, hfx iq jq hiq hjq] at hf2
      have hsw : ∀ {x y x' y' : Fin u.length × Fin u.length},
          WordDuplicatorWins I.qRank u u ![x.1, x.2, y.1, y.2] ![x'.1, x'.2, y'.1, y'.2] →
          WordDuplicatorWins I.qRank u u ![y.1, y.2, x.1, x.2] ![y'.1, y'.2, x'.1, x'.2] := by
        intro x y x' y' h
        have hr := wordDuplicatorWins_comp_reindex (![2, 3, 0, 1] : Fin 4 → Fin 4) h
        have h1 : (![x.1, x.2, y.1, y.2] ∘ ![2, 3, 0, 1]) = ![y.1, y.2, x.1, x.2] := by
          funext k; fin_cases k <;> rfl
        have h2 : (![x'.1, x'.2, y'.1, y'.2] ∘ ![2, 3, 0, 1]) = ![y'.1, y'.2, x'.1, x'.2] := by
          funext k; fin_cases k <;> rfl
        rwa [h1, h2] at hr
      exact lt_trans (α := DomElem I u) (a := ⟨q, hdom q hq⟩) (b := ⟨mkP im jm, hdom _ hpm_real⟩)
        (c := ⟨p, hdom p hp⟩)
        ((I.relLt_iff_of_ef (le_refl _) (hsw hef2)).2 hb)
        ((I.relLt_iff_of_ef (le_refl _) (hsw hef1)).2 ha)
  have hstep_c1 : ∀ (desc : Bool)
      (hf : ∀ i₁ i₂ j₁ j₂, i₁.1 + 4 ≤ i₂.1 →
        if desc then f (i₂, j₂) < f (i₁, j₁) else f (i₁, j₁) < f (i₂, j₂)),
      ∀ {p q : Fin u.length × Fin u.length} {i₁ i₂ : Fin (ctx.chain c₁).len}
        {o₁ : Fin ((ctx.chain c₁).block i₁).length} {o₂ : Fin ((ctx.chain c₁).block i₂).length},
        α.RealizesMargin ctx extPos 12 p → α.RealizesMargin ctx extPos 12 q →
        p.1 = ctx.posOf c₁ i₁ o₁ → q.1 = ctx.posOf c₁ i₂ o₂ → i₁.1 + 20 ≤ i₂.1 →
        (if desc then I.relLt u q p else I.relLt u p q) := by
    intro desc hf p q i₁ i₂ o₁ o₂ hp hq hp1 hq1 hij
    have ⟨ip, jp, oxp, oyp, hip, hjp, hpp1, hpp2, _, _⟩ := hp
    have ⟨iq, jq, oxq, oyq, hiq, hjq, hqq1, hqq2, _, _⟩ := hq
    have hip_eq : ip = i₁ := ctx.posOf_block_eq c₁ (hpp1.symm.trans hp1)
    have hiq_eq : iq = i₂ := ctx.posOf_block_eq c₁ (hqq1.symm.trans hq1)
    subst ip iq
    obtain ⟨jm, hjm1, hjm2, hsp1, hsp2⟩ := exists_spaced2_in_12_18 jp.1 jq.1
    let im : Fin (ctx.chain c₁).len := ⟨i₁.1 + 4, by have := hiq.2; omega⟩
    let jmf : Fin (ctx.chain c₂).len := ⟨jm, by rw [chainMinLen_eq] at *; omega⟩
    refine hrect_bridge desc i₁ im i₂ jp jmf jq (hp.mono (by omega)) (hq.mono (by omega))
      (hip.mono (by omega)) (hjp.mono (by omega))
      ⟨by dsimp [im]; have := hip.1; omega, by dsimp [im]; have := hiq.2; omega⟩
      ⟨by dsimp [jmf]; rw [chainMinLen_eq] at *; omega,
        by dsimp [jmf]; rw [chainMinLen_eq] at *; omega⟩
      (hiq.mono (by omega)) (hjq.mono (by omega))
      ⟨fun _ => ⟨i₁, oxp, hpp1, le_refl _, le_refl _⟩, fun h => absurd (Option.some.inj h).symm hne⟩
      ⟨fun h => absurd (Option.some.inj h) hne, fun _ => ⟨jp, oyp, hpp2, le_refl _, le_refl _⟩⟩
      ⟨fun _ => ⟨i₂, oxq, hqq1, le_refl _, le_refl _⟩, fun h => absurd (Option.some.inj h).symm hne⟩
      ⟨fun h => absurd (Option.some.inj h) hne, fun _ => ⟨jq, oyq, hqq2, le_refl _, le_refl _⟩⟩
      (Or.inl (by dsimp [im]; omega)) (Or.symm hsp1) (Or.inl (by dsimp [im]; omega)) hsp2
      ⟨hf _ _ _ _ (by dsimp only [im]; have := hip.1; omega),
       hf _ _ _ _ (by dsimp only [im]; have := hip.1; omega)⟩
  have hstep_c2 : ∀ (desc : Bool)
      (hf : ∀ i₁ i₂ j₁ j₂, j₁.1 + 4 ≤ j₂.1 →
        if desc then f (i₂, j₂) < f (i₁, j₁) else f (i₁, j₁) < f (i₂, j₂)),
      ∀ {p q : Fin u.length × Fin u.length} {j₁ j₂ : Fin (ctx.chain c₂).len}
        {o₁ : Fin ((ctx.chain c₂).block j₁).length} {o₂ : Fin ((ctx.chain c₂).block j₂).length},
        α.RealizesMargin ctx extPos 12 p → α.RealizesMargin ctx extPos 12 q →
        p.2 = ctx.posOf c₂ j₁ o₁ → q.2 = ctx.posOf c₂ j₂ o₂ → j₁.1 + 20 ≤ j₂.1 →
        (if desc then I.relLt u q p else I.relLt u p q) := by
    intro desc hf p q j₁ j₂ o₁ o₂ hp hq hp2 hq2 hjj
    have ⟨ip, jp, oxp, oyp, hip, hjp, hpp1, hpp2, _, _⟩ := hp
    have ⟨iq, jq, oxq, oyq, hiq, hjq, hqq1, hqq2, _, _⟩ := hq
    have hjp_eq : jp = j₁ := ctx.posOf_block_eq c₂ (hpp2.symm.trans hp2)
    have hjq_eq : jq = j₂ := ctx.posOf_block_eq c₂ (hqq2.symm.trans hq2)
    subst jp jq
    obtain ⟨im, him1, him2, hsp1, hsp2⟩ := exists_spaced2_in_12_18 ip.1 iq.1
    let imf : Fin (ctx.chain c₁).len := ⟨im, by rw [chainMinLen_eq] at *; omega⟩
    let jm : Fin (ctx.chain c₂).len := ⟨j₁.1 + 4, by have := hjq.2; omega⟩
    refine hrect_bridge desc ip imf iq j₁ jm j₂ (hp.mono (by omega)) (hq.mono (by omega))
      (hip.mono (by omega)) (hjp.mono (by omega))
      ⟨by dsimp [imf]; rw [chainMinLen_eq] at *; omega,
        by dsimp [imf]; rw [chainMinLen_eq] at *; omega⟩
      ⟨by dsimp [jm]; have := hjp.1; omega, by dsimp [jm]; have := hjq.2; omega⟩
      (hiq.mono (by omega)) (hjq.mono (by omega))
      ⟨fun _ => ⟨ip, oxp, hpp1, le_refl _, le_refl _⟩, fun h => absurd (Option.some.inj h).symm hne⟩
      ⟨fun h => absurd (Option.some.inj h) hne, fun _ => ⟨j₁, oyp, hpp2, le_refl _, le_refl _⟩⟩
      ⟨fun _ => ⟨iq, oxq, hqq1, le_refl _, le_refl _⟩, fun h => absurd (Option.some.inj h).symm hne⟩
      ⟨fun h => absurd (Option.some.inj h) hne, fun _ => ⟨j₂, oyq, hqq2, le_refl _, le_refl _⟩⟩
      (Or.symm hsp1) (Or.inl (by dsimp [jm]; omega)) hsp2 (Or.inl (by dsimp [jm]; omega))
      ⟨hf _ _ _ _ (by dsimp only [jm]; have := hjp.1; omega),
       hf _ _ _ _ (by dsimp only [jm]; have := hjp.1; omega)⟩
  rcases rect_2spaced_order_dichotomy (by rw [chainMinLen_eq] at *; omega)
      (by rw [chainMinLen_eq] at *; omega) f hfinj hfinv with h1 | h2 | h3 | h4
  · exact ⟨⟨c₁, false, false, rfl, hstep_c1 false h1, hbw1⟩⟩
  · exact ⟨⟨c₁, true, false, rfl, hstep_c1 true h2, hbw1⟩⟩
  · exact ⟨⟨c₂, false, true, rfl, hstep_c2 false h3, hbw2⟩⟩
  · exact ⟨⟨c₂, true, true, rfl, hstep_c2 true h4, hbw2⟩⟩

/-- Pairwise 2-spacedness on a 4-tuple from the 6 unordered pairwise conditions. -/
private theorem spaced2_four {m : ℕ} {a b c d : Fin m}
    (hab : a.1 + 2 ≤ b.1 ∨ b.1 + 2 ≤ a.1) (hac : a.1 + 2 ≤ c.1 ∨ c.1 + 2 ≤ a.1)
    (had : a.1 + 2 ≤ d.1 ∨ d.1 + 2 ≤ a.1) (hbc : b.1 + 2 ≤ c.1 ∨ c.1 + 2 ≤ b.1)
    (hbd : b.1 + 2 ≤ d.1 ∨ d.1 + 2 ≤ b.1) (hcd : c.1 + 2 ≤ d.1 ∨ d.1 + 2 ≤ c.1) :
    ∀ u v : Fin 4, u ≠ v →
      (![a, b, c, d] u).1 + 2 ≤ (![a, b, c, d] v).1 ∨
      (![a, b, c, d] v).1 + 2 ≤ (![a, b, c, d] u).1 := by
  intro u v hne; fin_cases u <;> fin_cases v
  all_goals first
    | exact absurd rfl hne | exact hab | exact hac | exact had | exact hbc | exact hbd | exact hcd
    | exact hab.symm | exact hac.symm | exact had.symm
    | exact hbc.symm | exact hbd.symm | exact hcd.symm

/-- Representative replacement for a 2-spaced triangular pair against a disjoint witness. -/
private theorem tri_rep_lift {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ} (ctx : MultiChainCtx u (I.qRank + 2))
    (c : Fin ctx.numChains) (τ₁ τ₂ : RankType (wordLanguage Γ) I.qRank 1) (swapped : Bool)
    (r₁ r₂ : ∀ i : Fin (ctx.chain c).len, Fin ((ctx.chain c).block i).length)
    (hr₁ : ∀ i, wordRankType I.qRank ((ctx.chain c).block i) ![r₁ i] = τ₁)
    (hr₂ : ∀ i, wordRankType I.qRank ((ctx.chain c).block i) ![r₂ i] = τ₂)
    {p : Fin u.length × Fin u.length} {lo hi lm hm' : Fin (ctx.chain c).len}
    {ox : Fin ((ctx.chain c).block (if swapped then hi else lo)).length}
    {oy : Fin ((ctx.chain c).block (if swapped then lo else hi)).length}
    (hlo : InMargin (ctx.chain c) 2 lo) (hhi : InMargin (ctx.chain c) 2 hi)
    (hlm : InMargin (ctx.chain c) 2 lm) (hhm : InMargin (ctx.chain c) 2 hm')
    (hp1 : p.1 = ctx.posOf c (if swapped then hi else lo) ox)
    (hp2 : p.2 = ctx.posOf c (if swapped then lo else hi) oy)
    (htx : wordRankType I.qRank ((ctx.chain c).block (if swapped then hi else lo)) ![ox] = τ₁)
    (hty : wordRankType I.qRank ((ctx.chain c).block (if swapped then lo else hi)) ![oy] = τ₂)
    (hdist4 : ∀ u v : Fin 4, u ≠ v →
      (![lo, hi, lm, hm'] u).1 + 2 ≤ (![lo, hi, lm, hm'] v).1 ∨
      (![lo, hi, lm, hm'] v).1 + 2 ≤ (![lo, hi, lm, hm'] u).1) :
    let mkP := fun (l h : Fin (ctx.chain c).len) =>
      if swapped then (ctx.posOf c h (r₁ h), ctx.posOf c l (r₂ l))
      else (ctx.posOf c l (r₁ l), ctx.posOf c h (r₂ h))
    (I.relLt u p (mkP lm hm') ↔ I.relLt u (mkP lo hi) (mkP lm hm')) ∧
    (I.relLt u (mkP lm hm') p ↔ I.relLt u (mkP lm hm') (mkP lo hi)) := by
  intro mkP
  let a : Fin 4 → Fin (ctx.chain c).len :=
    if swapped then ![hi, lo, hm', lm] else ![lo, hi, lm, hm']
  have hdist : ∀ k₁ k₂, k₁ ≠ k₂ → (a k₁).1 + 2 ≤ (a k₂).1 ∨ (a k₂).1 + 2 ≤ (a k₁).1 := by
    intro k₁ k₂ hne
    let perm : Fin 4 → Fin 4 := if swapped then ![1, 0, 3, 2] else ![0, 1, 2, 3]
    have hne' : perm k₁ ≠ perm k₂ := fun h => hne (by
      cases swapped <;> fin_cases k₁ <;> fin_cases k₂ <;> simp [perm] at h ⊢)
    have ha_p : ∀ k, a k = ![lo, hi, lm, hm'] (perm k) := fun k => by
      cases swapped <;> fin_cases k <;> rfl
    rw [ha_p k₁, ha_p k₂]; exact hdist4 _ _ hne'
  let oxF : ∀ k : Fin 4, Fin ((ctx.chain c).block (a k)).length := fun k =>
    match k with
    | 0 => by cases swapped <;> exact ox
    | 1 => by cases swapped <;> exact oy
    | 2 => by cases swapped <;> [exact r₁ lm; exact r₁ hm']
    | 3 => by cases swapped <;> [exact r₂ hm'; exact r₂ lm]
  let oyF : ∀ k : Fin 4, Fin ((ctx.chain c).block (a k)).length := fun k =>
    match k with
    | 0 => by cases swapped <;> [exact r₁ lo; exact r₁ hi]
    | 1 => by cases swapped <;> [exact r₂ hi; exact r₂ lo]
    | 2 => by cases swapped <;> [exact r₁ lm; exact r₁ hm']
    | 3 => by cases swapped <;> [exact r₂ hm'; exact r₂ lm]
  have hef : WordDuplicatorWins I.qRank u u
      ![p.1, p.2, (mkP lm hm').1, (mkP lm hm').2]
      ![(mkP lo hi).1, (mkP lo hi).2, (mkP lm hm').1, (mkP lm hm').2] := by
    refine multiChain_ef_of_singleChain4 ctx c _ _
      (fun k => by
        cases swapped <;> fin_cases k <;>
          simp only [mkP, hp1, hp2, Bool.false_eq_true, ↓reduceIte] <;>
          exact ctx.posOf_in_chain c _ _)
      (fun k => by cases swapped <;> fin_cases k <;> exact ctx.posOf_in_chain c _ _) ?_
    refine homogChain_ef_4distinct (ctx.chain c) a
      (fun k => by
        cases swapped <;> fin_cases k <;> dsimp only [a] <;>
          first
          | exact hlo.mono (by omega)
          | exact hhi.mono (by omega)
          | exact hlm.mono (by omega)
          | exact hhm.mono (by omega))
      hdist oxF oyF
      (fun k => by
        cases swapped <;> fin_cases k <;> dsimp only [oxF, oyF, a]
        · exact wordRankType_eq_iff.1 (htx.trans (hr₁ lo).symm)
        · exact wordRankType_eq_iff.1 (hty.trans (hr₂ hi).symm)
        · exact WordDuplicatorWins.refl _ _ _
        · exact WordDuplicatorWins.refl _ _ _
        · exact wordRankType_eq_iff.1 (htx.trans (hr₁ hi).symm)
        · exact wordRankType_eq_iff.1 (hty.trans (hr₂ lo).symm)
        · exact WordDuplicatorWins.refl _ _ _
        · exact WordDuplicatorWins.refl _ _ _) _ _
      (fun k => by
        have h0 := (ctx.chain c).bdry_le (Fin.zero_le (a k).castSucc)
        cases swapped <;> fin_cases k <;>
          simp [HomogChain.relPos, mkP, a, oxF, hp1, hp2,
            MultiChainCtx.posOf_val] at h0 ⊢ <;> omega)
      (fun k => by
        have h0 := (ctx.chain c).bdry_le (Fin.zero_le (a k).castSucc)
        cases swapped <;> fin_cases k <;>
          simp [HomogChain.relPos, mkP, a, oyF, MultiChainCtx.posOf_val] at h0 ⊢ <;> omega)
  have hswap := wordDuplicatorWins_comp_reindex (![2, 3, 0, 1] : Fin 4 → Fin 4) hef
  have h1 : (![p.1, p.2, (mkP lm hm').1, (mkP lm hm').2] ∘ ![2, 3, 0, 1]) =
      ![(mkP lm hm').1, (mkP lm hm').2, p.1, p.2] := by funext k; fin_cases k <;> rfl
  have h2 : (![(mkP lo hi).1, (mkP lo hi).2, (mkP lm hm').1, (mkP lm hm').2] ∘ ![2, 3, 0, 1]) =
      ![(mkP lm hm').1, (mkP lm hm').2, (mkP lo hi).1, (mkP lo hi).2] := by
    funext k; fin_cases k <;> rfl
  rw [h1, h2] at hswap
  exact ⟨I.relLt_iff_of_ef (le_refl _) hef, I.relLt_iff_of_ef (le_refl _) hswap⟩

/-- Unified `PrimInfo` for `upperTri` (`swapped = false`) and `lowerTri` (`swapped = true`). -/
private theorem primInfo_tri {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ} (hvalid : ∃ v, I.Represents u v) {E : ℕ}
    (ctx : MultiChainCtx u (I.qRank + 2)) (hlen : ∀ c, chainMinLen ≤ (ctx.chain c).len)
    (extPos : Fin E → Fin u.length)
    (c : Fin ctx.numChains) (τ₁ τ₂ : RankType (wordLanguage Γ) I.qRank 1) (swapped : Bool)
    (hreal : ∃ p, (if swapped then ActiveSpec.lowerTri c τ₁ τ₂
        else ActiveSpec.upperTri c τ₁ τ₂).RealizesMargin ctx extPos 2 p)
    (hdom : ∀ p, (if swapped then ActiveSpec.lowerTri c τ₁ τ₂
        else ActiveSpec.upperTri c τ₁ τ₂).RealizesMargin ctx extPos 2 p → p ∈ I.dom u) :
    Nonempty ((if swapped then ActiveSpec.lowerTri c τ₁ τ₂
      else ActiveSpec.upperTri c τ₁ τ₂).PrimInfo I ctx extPos) := by
  classical
  let _ := domElemLinearOrder I hvalid
  let α : ActiveSpec Γ I.qRank ctx.numChains E :=
    if swapped then .lowerTri c τ₁ τ₂ else .upperTri c τ₁ τ₂
  have hm : chainMinLen ≤ (ctx.chain c).len := hlen c
  let i0 : Fin (ctx.chain c).len := ⟨0, by rw [chainMinLen_eq] at *; omega⟩
  obtain ⟨x₀, hx₀, y₀, hy₀⟩ :
      ∃ x₀ : Fin ((ctx.chain c).block i0).length,
        wordRankType I.qRank ((ctx.chain c).block i0) ![x₀] = τ₁ ∧
      ∃ y₀ : Fin ((ctx.chain c).block i0).length,
        wordRankType I.qRank ((ctx.chain c).block i0) ![y₀] = τ₂ := by
    cases swapped <;> simp only [Bool.false_eq_true, ↓reduceIte] at hreal <;>
    · rcases hreal with ⟨_, i₀, j₀, ox₀, oy₀, _, _, _, _, _, htx, hty⟩
      obtain ⟨x₀, hx₀⟩ := (ctx.chain c).exists_rep1 ⟨i₀, ox₀, htx⟩ i0
      obtain ⟨y₀, hy₀⟩ := (ctx.chain c).exists_rep1 ⟨j₀, oy₀, hty⟩ i0
      exact ⟨x₀, hx₀, y₀, hy₀⟩
  let pairRep : ∀ i : Fin (ctx.chain c).len,
      Fin ((ctx.chain c).block i).length × Fin ((ctx.chain c).block i).length := fun i =>
    Classical.choose ((ctx.chain c).exists_pair_of_ref x₀ y₀ i)
  have hpair_ef : ∀ i : Fin (ctx.chain c).len,
      WordDuplicatorWins I.qRank ((ctx.chain c).block i0) ((ctx.chain c).block i)
        ![x₀, y₀] ![(pairRep i).1, (pairRep i).2] := fun i =>
    Classical.choose_spec ((ctx.chain c).exists_pair_of_ref x₀ y₀ i)
  let r₁ : ∀ i : Fin (ctx.chain c).len, Fin ((ctx.chain c).block i).length := fun i => (pairRep i).1
  let r₂ : ∀ i : Fin (ctx.chain c).len, Fin ((ctx.chain c).block i).length := fun i => (pairRep i).2
  have hr₁ : ∀ i, wordRankType I.qRank ((ctx.chain c).block i) ![r₁ i] = τ₁ := fun i => by
    have h1 := wordDuplicatorWins_comp_reindex (![0] : Fin 1 → Fin 2) (hpair_ef i)
    rw [show (![x₀, y₀] ∘ ![0]) = ![x₀] from funext fun j => by fin_cases j; rfl,
        show (![r₁ i, r₂ i] ∘ ![0]) = ![r₁ i] from funext fun j => by fin_cases j; rfl] at h1
    exact (wordRankType_eq_iff.2 h1).symm.trans hx₀
  have hr₂ : ∀ i, wordRankType I.qRank ((ctx.chain c).block i) ![r₂ i] = τ₂ := fun i => by
    have h1 := wordDuplicatorWins_comp_reindex (![1] : Fin 1 → Fin 2) (hpair_ef i)
    rw [show (![x₀, y₀] ∘ ![1]) = ![y₀] from funext fun j => by fin_cases j; rfl,
        show (![r₁ i, r₂ i] ∘ ![1]) = ![r₂ i] from funext fun j => by fin_cases j; rfl] at h1
    exact (wordRankType_eq_iff.2 h1).symm.trans hy₀
  have hxy : ∀ i₁ i₂, WordDuplicatorWins I.qRank ((ctx.chain c).block i₁) ((ctx.chain c).block i₂)
      ![r₁ i₁, r₂ i₁] ![r₁ i₂, r₂ i₂] := fun i₁ i₂ => (hpair_ef i₁).symm.trans (hpair_ef i₂)
  -- `mkP lo hi` puts the smaller block at `lo` and larger block at `hi`.
  let mkP : ∀ (lo hi : Fin (ctx.chain c).len), Fin u.length × Fin u.length := fun lo hi =>
    if swapped then (ctx.posOf c hi (r₁ hi), ctx.posOf c lo (r₂ lo))
    else (ctx.posOf c lo (r₁ lo), ctx.posOf c hi (r₂ hi))
  have hmkP_real : ∀ (loB : ℕ) (lo hi : Fin (ctx.chain c).len),
      InMargin (ctx.chain c) loB lo → InMargin (ctx.chain c) loB hi → lo.1 + 2 ≤ hi.1 →
      α.RealizesMargin ctx extPos loB (mkP lo hi) := fun loB lo hi hlo hhi hlt => by
    cases swapped
    · exact ⟨lo, hi, r₁ lo, r₂ hi, hlo, hhi, hlt, rfl, rfl, hr₁ lo, hr₂ hi⟩
    · exact ⟨hi, lo, r₁ hi, r₂ lo, hhi, hlo, hlt, rfl, rfl, hr₁ hi, hr₂ lo⟩
  let TriDom := { p : Fin ((ctx.chain c).len - 4) × Fin ((ctx.chain c).len - 4) //
      p.1.1 + 2 ≤ p.2.1 }
  let f : TriDom → DomElem I u := fun x =>
    let lo : Fin (ctx.chain c).len := ⟨x.1.1.1 + 2, by omega⟩
    let hi : Fin (ctx.chain c).len := ⟨x.1.2.1 + 2, by omega⟩
    ⟨mkP lo hi, hdom (mkP lo hi)
      (hmkP_real 2 lo hi ⟨by dsimp [lo]; omega, by dsimp [lo]; omega⟩
        ⟨by dsimp [hi]; omega, by dsimp [hi]; omega⟩ (by have := x.2; dsimp [lo, hi]; omega))⟩
  have hfinj : Function.Injective f := fun x y h => by
    have hv := Prod.mk.inj (congrArg DomElem.val h)
    cases swapped <;> simp only [f, mkP, Bool.false_eq_true, ↓reduceIte] at hv
    · have h1 := congrArg Fin.val (ctx.posOf_block_eq c hv.1)
      have h2 := congrArg Fin.val (ctx.posOf_block_eq c hv.2)
      exact Subtype.ext (Prod.ext (Fin.ext (by dsimp at h1; omega))
        (Fin.ext (by dsimp at h2; omega)))
    · have h1 := congrArg Fin.val (ctx.posOf_block_eq c hv.2)
      have h2 := congrArg Fin.val (ctx.posOf_block_eq c hv.1)
      exact Subtype.ext (Prod.ext (Fin.ext (by dsimp at h1; omega))
        (Fin.ext (by dsimp at h2; omega)))
  have hfinv : Tri2SpacedInv f := fun p q p' q' hsp hsp' hord => by
    let mk4 (x y : TriDom) : Fin 4 → Fin (ctx.chain c).len :=
      if swapped then
        ![⟨x.1.2.1 + 2, by omega⟩, ⟨x.1.1.1 + 2, by omega⟩,
          ⟨y.1.2.1 + 2, by omega⟩, ⟨y.1.1.1 + 2, by omega⟩]
      else
        ![⟨x.1.1.1 + 2, by omega⟩, ⟨x.1.2.1 + 2, by omega⟩,
          ⟨y.1.1.1 + 2, by omega⟩, ⟨y.1.2.1 + 2, by omega⟩]
    let a := mk4 p q; let b := mk4 p' q'
    let perm : Fin 4 → Fin 4 := if swapped then ![1, 0, 3, 2] else ![0, 1, 2, 3]
    have ha_eq : ∀ k, (a k).1 = (tuple4 p.1.1 p.1.2 q.1.1 q.1.2 (perm k)).1 + 2 := fun k => by
      cases swapped <;> fin_cases k <;> rfl
    have hb_eq : ∀ k, (b k).1 = (tuple4 p'.1.1 p'.1.2 q'.1.1 q'.1.2 (perm k)).1 + 2 := fun k => by
      cases swapped <;> fin_cases k <;> rfl
    have hef : WordDuplicatorWins I.qRank u u
        ![(f p).val.1, (f p).val.2, (f q).val.1, (f q).val.2]
        ![(f p').val.1, (f p').val.2, (f q').val.1, (f q').val.2] := by
      refine multiChain_ef_of_singleChain4 ctx c _ _
        (fun k => by cases swapped <;> fin_cases k <;> exact ctx.posOf_in_chain c _ _)
        (fun k => by cases swapped <;> fin_cases k <;> exact ctx.posOf_in_chain c _ _) ?_
      refine homogChain_ef_4pebbles (ctx.chain c) r₁ r₂ hxy a b ![0, 1, 0, 1]
        (fun k => by cases swapped <;> fin_cases k <;> simp [a, mk4] <;> omega)
        (fun k => by cases swapped <;> fin_cases k <;> simp [b, mk4] <;> omega)
        (fun u v => by
          have := hsp (perm u) (perm v)
          simp only [spaced2_iff] at this ⊢; rw [ha_eq u, ha_eq v]; omega)
        (fun u v => by
          have := hsp' (perm u) (perm v)
          simp only [spaced2_iff] at this ⊢; rw [hb_eq u, hb_eq v]; omega)
        (fun u v => by
          have h := hord (perm u) (perm v)
          have h1 : _ ↔ _ := h.1
          have h2 := h.2; rw [Fin.ext_iff, Fin.ext_iff] at h2
          exact ⟨by simp only [Fin.lt_def, ha_eq, hb_eq]; omega,
                 by simp only [Fin.ext_iff, ha_eq, hb_eq]; omega⟩) _ _
        (fun k => by
          have h0 := (ctx.chain c).bdry_le (Fin.zero_le (a k).castSucc)
          cases swapped <;> fin_cases k <;>
            simp [HomogChain.relPos, f, mkP, a, mk4, MultiChainCtx.posOf_val] at h0 ⊢ <;> omega)
        (fun k => by
          have h0 := (ctx.chain c).bdry_le (Fin.zero_le (b k).castSucc)
          cases swapped <;> fin_cases k <;>
            simp [HomogChain.relPos, f, mkP, b, mk4, MultiChainCtx.posOf_val] at h0 ⊢ <;> omega)
    exact I.relLt_iff_of_ef (le_refl _) hef
  let hrep_lift := fun {p lo hi lm hm' ox oy} hlo hhi hlm hhm hp1 hp2 htx hty hdist4 =>
    tri_rep_lift I ctx c τ₁ τ₂ swapped r₁ r₂ hr₁ hr₂ (p := p) (lo := lo) (hi := hi) (lm := lm)
      (hm' := hm') (ox := ox) (oy := oy) hlo hhi hlm hhm hp1 hp2 htx hty hdist4
  -- Box witnesses for small-block (`useSmall = true`) vs large-block (`useSmall = false`) primary.
  have hbw : ∀ (useSmall : Bool),
      let useSec : Bool := if useSmall then swapped else !swapped
      ∀ (loB : ℕ) (_hloB : 2 ≤ loB) (t : Fin (ctx.chain c).len)
        (_ht : loB + 2 ≤ t.1 ∧ t.1 + loB + 2 < (ctx.chain c).len)
        (s : ∀ c' : Fin ctx.numChains, Fin (ctx.chain c').len)
        (_hs : ∀ c', loB ≤ (s c').1 ∧ (s c').1 + loB < (ctx.chain c').len),
        ∃ (p : Fin u.length × Fin u.length) (ot : Fin ((ctx.chain c).block t).length),
          α.RealizesMargin ctx extPos loB p ∧
          (if useSec then p.2 else p.1) = ctx.posOf c t ot ∧
          α.InChainBox ctx p c (t.1 - 2) (t.1 + 2) ∧
          (∀ c' : Fin ctx.numChains, c' ≠ c → α.InChainBox ctx p c' (s c').1 (s c').1) := by
    intro useSmall useSec loB _ t ht s _
    cases useSmall
    · let lo : Fin (ctx.chain c).len := ⟨t.1 - 2, by omega⟩
      refine ⟨mkP lo t, if swapped then r₁ t else r₂ t,
        hmkP_real loB lo t ⟨by dsimp [lo]; omega, by dsimp [lo]; omega⟩ ⟨by omega, by omega⟩
          (by dsimp [lo]; omega),
        by cases swapped <;> rfl,
        by cases swapped
           · exact ⟨fun _ => ⟨lo, r₁ lo, rfl, by dsimp [lo]; omega, by dsimp [lo]; omega⟩,
               fun _ => ⟨t, r₂ t, rfl, by omega, by omega⟩⟩
           · exact ⟨fun _ => ⟨t, r₁ t, rfl, by omega, by omega⟩,
               fun _ => ⟨lo, r₂ lo, rfl, by dsimp [lo]; omega, by dsimp [lo]; omega⟩⟩,
        fun c' hc' => by cases swapped <;>
          exact ⟨fun h => absurd (Option.some.inj h).symm hc',
                 fun h => absurd (Option.some.inj h).symm hc'⟩⟩
    · let hi : Fin (ctx.chain c).len := ⟨t.1 + 2, by omega⟩
      refine ⟨mkP t hi, if swapped then r₂ t else r₁ t,
        hmkP_real loB t hi ⟨by omega, by omega⟩ ⟨by dsimp [hi]; omega, by dsimp [hi]; omega⟩
          (by dsimp [hi]; omega),
        by cases swapped <;> rfl,
        by cases swapped
           · exact ⟨fun _ => ⟨t, r₁ t, rfl, by omega, by omega⟩,
               fun _ => ⟨hi, r₂ hi, rfl, by dsimp [hi]; omega, by dsimp [hi]; omega⟩⟩
           · exact ⟨fun _ => ⟨hi, r₁ hi, rfl, by dsimp [hi]; omega, by dsimp [hi]; omega⟩,
               fun _ => ⟨t, r₂ t, rfl, by omega, by omega⟩⟩,
        fun c' hc' => by cases swapped <;>
          exact ⟨fun h => absurd (Option.some.inj h).symm hc',
                 fun h => absurd (Option.some.inj h).symm hc'⟩⟩
  -- Lifting small-block and large-block gap-8 monotonicity on `f` to gap-20 on `[12, m - 12)`.
  have hbridge : ∀ (desc : Bool) {p q : Fin u.length × Fin u.length}
      (i₁ j₁ im jm i₂ j₂ : Fin (ctx.chain c).len),
      α.RealizesMargin ctx extPos 12 p → α.RealizesMargin ctx extPos 12 q →
      (hi₁ : InMargin (ctx.chain c) 4 i₁) → (hj₁ : InMargin (ctx.chain c) 4 j₁) →
      (hij₁ : i₁.1 + 2 ≤ j₁.1) →
      (him : InMargin (ctx.chain c) 4 im) → (hjm : InMargin (ctx.chain c) 4 jm) →
      (hijm : im.1 + 2 ≤ jm.1) →
      (hi₂ : InMargin (ctx.chain c) 4 i₂) → (hj₂ : InMargin (ctx.chain c) 4 j₂) →
      (hij₂ : i₂.1 + 2 ≤ j₂.1) →
      ((I.relLt u p (mkP im jm) ↔ I.relLt u (mkP i₁ j₁) (mkP im jm)) ∧
       (I.relLt u (mkP im jm) p ↔ I.relLt u (mkP im jm) (mkP i₁ j₁))) →
      ((I.relLt u q (mkP im jm) ↔ I.relLt u (mkP i₂ j₂) (mkP im jm)) ∧
       (I.relLt u (mkP im jm) q ↔ I.relLt u (mkP im jm) (mkP i₂ j₂))) →
      (let mkT (a b : Fin (ctx.chain c).len) (ha : InMargin (ctx.chain c) 4 a)
            (hb : InMargin (ctx.chain c) 4 b) (hab : a.1 + 2 ≤ b.1) : TriDom :=
          ⟨(⟨a.1 - 2, by have := ha.1; have := ha.2; omega⟩,
            ⟨b.1 - 2, by have := hb.1; have := hb.2; omega⟩), by dsimp only; have := ha.1; omega⟩
        let xp := mkT i₁ j₁ hi₁ hj₁ hij₁
        let xm := mkT im jm him hjm hijm
        let xq := mkT i₂ j₂ hi₂ hj₂ hij₂
        (if desc then f xm < f xp else f xp < f xm) ∧
        (if desc then f xq < f xm else f xm < f xq)) →
      (if desc then I.relLt u q p else I.relLt u p q) := by
    intro desc p q i₁ j₁ im jm i₂ j₂ hp hq hi₁ hj₁ hij₁ him hjm hijm hi₂ hj₂ hij₂ hlif1 hlif2 hfs
    dsimp only at hfs
    have hfx : ∀ (a b : Fin (ctx.chain c).len) (ha : InMargin (ctx.chain c) 4 a)
        (hb : InMargin (ctx.chain c) 4 b) (hab : a.1 + 2 ≤ b.1),
        (f ⟨(⟨a.1 - 2, by have := ha.1; have := ha.2; omega⟩,
             ⟨b.1 - 2, by have := hb.1; have := hb.2; omega⟩),
             by dsimp only; have := ha.1; omega⟩).val = mkP a b := fun a b ha hb hab => by
      dsimp only [f]
      rw [show (⟨a.1 - 2 + 2, by omega⟩ : Fin (ctx.chain c).len) = a from
            Fin.ext (by dsimp only; have := ha.1; omega),
          show (⟨b.1 - 2 + 2, by omega⟩ : Fin (ctx.chain c).len) = b from
            Fin.ext (by dsimp only; have := hb.1; omega)]
    have hfxp := hfx i₁ j₁ hi₁ hj₁ hij₁
    have hfxm := hfx im jm him hjm hijm
    have hfxq := hfx i₂ j₂ hi₂ hj₂ hij₂
    cases desc
    · rcases hfs with ⟨hf1, hf2⟩
      have ha : I.relLt u (mkP i₁ j₁) (mkP im jm) := by
        change I.relLt u _ _ at hf1; rwa [hfxp, hfxm] at hf1
      have hb : I.relLt u (mkP im jm) (mkP i₂ j₂) := by
        change I.relLt u _ _ at hf2; rwa [hfxm, hfxq] at hf2
      exact lt_trans (α := DomElem I u)
        (a := ⟨p, hdom p (hp.mono (by omega))⟩)
        (b := ⟨mkP im jm, hdom _ (hmkP_real 2 im jm (him.mono (by omega)) (hjm.mono (by omega))
          hijm)⟩)
        (c := ⟨q, hdom q (hq.mono (by omega))⟩) (hlif1.1.2 ha) (hlif2.2.2 hb)
    · rcases hfs with ⟨hf1, hf2⟩
      have ha : I.relLt u (mkP im jm) (mkP i₁ j₁) := by
        change I.relLt u _ _ at hf1; rwa [hfxp, hfxm] at hf1
      have hb : I.relLt u (mkP i₂ j₂) (mkP im jm) := by
        change I.relLt u _ _ at hf2; rwa [hfxm, hfxq] at hf2
      exact lt_trans (α := DomElem I u)
        (a := ⟨q, hdom q (hq.mono (by omega))⟩)
        (b := ⟨mkP im jm, hdom _ (hmkP_real 2 im jm (him.mono (by omega)) (hjm.mono (by omega))
          hijm)⟩)
        (c := ⟨p, hdom p (hp.mono (by omega))⟩) (hlif2.1.2 hb) (hlif1.2.2 ha)
  have hlift_small : ∀ (desc : Bool)
      (hf : ∀ x y : TriDom,
        4 ≤ x.1.1.1 → x.1.2.1 + 4 ≤ (ctx.chain c).len - 4 →
        4 ≤ y.1.1.1 → y.1.2.1 + 4 ≤ (ctx.chain c).len - 4 →
        x.1.1.1 + 8 ≤ y.1.1.1 → if desc then f y < f x else f x < f y),
      ∀ {p q : Fin u.length × Fin u.length} {i₁ i₂ : Fin (ctx.chain c).len}
        {o₁ : Fin ((ctx.chain c).block i₁).length} {o₂ : Fin ((ctx.chain c).block i₂).length},
        α.RealizesMargin ctx extPos 12 p → α.RealizesMargin ctx extPos 12 q →
        (if swapped then p.2 else p.1) = ctx.posOf c i₁ o₁ →
        (if swapped then q.2 else q.1) = ctx.posOf c i₂ o₂ → i₁.1 + 20 ≤ i₂.1 →
        (if desc then I.relLt u q p else I.relLt u p q) := by
    intro desc hf p q i₁ i₂ o₁ o₂ hp hq hpi hqi hij
    have extract : ∀ {r : Fin u.length × Fin u.length} {lo : Fin (ctx.chain c).len}
        {olo : Fin ((ctx.chain c).block lo).length},
        α.RealizesMargin ctx extPos 12 r → (if swapped then r.2 else r.1) = ctx.posOf c lo olo →
        ∃ (hi : Fin (ctx.chain c).len)
          (ox : Fin ((ctx.chain c).block (if swapped then hi else lo)).length)
          (oy : Fin ((ctx.chain c).block (if swapped then lo else hi)).length),
          InMargin (ctx.chain c) 12 lo ∧ InMargin (ctx.chain c) 12 hi ∧ lo.1 + 2 ≤ hi.1 ∧
          r.1 = ctx.posOf c (if swapped then hi else lo) ox ∧
          r.2 = ctx.posOf c (if swapped then lo else hi) oy ∧
          wordRankType I.qRank ((ctx.chain c).block (if swapped then hi else lo)) ![ox] = τ₁ ∧
          wordRankType I.qRank ((ctx.chain c).block (if swapped then lo else hi)) ![oy] = τ₂ := by
      intro r lo olo hr hro
      cases swapped <;> simp only [α, Bool.false_eq_true, ↓reduceIte] at hr hro ⊢
      · rcases hr with ⟨i, j, ox, oy, hi, hj, hlt, hr1, hr2, htx, hty⟩
        have := ctx.posOf_block_eq c (hr1.symm.trans hro); subst this
        exact ⟨j, ox, oy, hi, hj, hlt, hr1, hr2, htx, hty⟩
      · rcases hr with ⟨i, j, ox, oy, hi, hj, hlt, hr1, hr2, htx, hty⟩
        have := ctx.posOf_block_eq c (hr2.symm.trans hro); subst this
        exact ⟨i, ox, oy, hj, hi, hlt, hr1, hr2, htx, hty⟩
    obtain ⟨j₁, oxp, oyp, hi₁, hj₁, hij₁, hpp1, hpp2, htxp, htyp⟩ := extract hp hpi
    obtain ⟨j₂, oxq, oyq, hi₂, hj₂, hij₂, hqq1, hqq2, htxq, htyq⟩ := extract hq hqi
    obtain ⟨im_n, him1, him2, him_j1⟩ : ∃ im : ℕ, i₁.1 + 8 ≤ im ∧ im + 8 ≤ i₂.1 ∧
        (im + 2 ≤ j₁.1 ∨ j₁.1 + 2 ≤ im) := by
      by_cases h : i₁.1 + 8 + 2 ≤ j₁.1 ∨ j₁.1 + 2 ≤ i₁.1 + 8
      · exact ⟨i₁.1 + 8, le_refl _, by omega, h⟩
      · exact ⟨i₁.1 + 11, by omega, by omega, Or.inr (by omega)⟩
    let im : Fin (ctx.chain c).len := ⟨im_n, by have := hi₂.2; omega⟩
    let jm : Fin (ctx.chain c).len := ⟨(ctx.chain c).len - 8, by rw [chainMinLen_eq] at *; omega⟩
    have him_m : InMargin (ctx.chain c) 6 im :=
      ⟨by dsimp only [im]; have := hi₁.1; omega, by dsimp only [im]; have := hi₂.2; omega⟩
    have hjm_m : InMargin (ctx.chain c) 6 jm :=
      ⟨by dsimp only [jm]; rw [chainMinLen_eq] at *; omega,
       by dsimp only [jm]; rw [chainMinLen_eq] at *; omega⟩
    have hlif1 := hrep_lift (hi₁.mono (by omega)) (hj₁.mono (by omega))
      (him_m.mono (by omega)) (hjm_m.mono (by omega)) hpp1 hpp2 htxp htyp
      (spaced2_four (Or.inl hij₁) (Or.inl (by dsimp only [im]; omega))
        (Or.inl (by dsimp only [jm]; have := hi₁.2; omega)) (Or.symm him_j1)
        (Or.inl (by dsimp only [jm]; have := hj₁.2; omega))
        (Or.inl (by dsimp only [im, jm]; have := hi₂.2; omega)))
    have hlif2 := hrep_lift (hi₂.mono (by omega)) (hj₂.mono (by omega))
      (him_m.mono (by omega)) (hjm_m.mono (by omega)) hqq1 hqq2 htxq htyq
      (spaced2_four (Or.inl hij₂) (Or.inr (by dsimp only [im]; omega))
        (Or.inl (by dsimp only [jm]; have := hi₂.2; omega))
        (Or.inr (by dsimp only [im]; omega))
        (Or.inl (by dsimp only [jm]; have := hj₂.2; omega))
        (Or.inl (by dsimp only [im, jm]; have := hi₂.2; omega)))
    refine hbridge desc i₁ j₁ im jm i₂ j₂ hp hq (hi₁.mono (by omega)) (hj₁.mono (by omega)) hij₁
      (him_m.mono (by omega)) (hjm_m.mono (by omega)) (by dsimp only [im, jm]; have := hi₂.2; omega)
      (hi₂.mono (by omega)) (hj₂.mono (by omega)) hij₂ hlif1 hlif2 ⟨?_, ?_⟩
    · exact hf _ _ (by dsimp only; have := hi₁.1; omega) (by dsimp only; have := hj₁.2; omega)
        (by dsimp only [im]; have := hi₁.1; omega)
        (by dsimp only [jm]; rw [chainMinLen_eq] at *; omega)
        (by dsimp only [im]; have := hi₁.1; omega)
    · exact hf _ _ (by dsimp only [im]; have := hi₁.1; omega)
        (by dsimp only [jm]; rw [chainMinLen_eq] at *; omega)
        (by dsimp only; have := hi₂.1; omega) (by dsimp only; have := hj₂.2; omega)
        (by dsimp only [im]; have := hi₁.1; omega)
  have hlift_large : ∀ (desc : Bool)
      (hf : ∀ x y : TriDom,
        4 ≤ x.1.1.1 → x.1.2.1 + 4 ≤ (ctx.chain c).len - 4 →
        4 ≤ y.1.1.1 → y.1.2.1 + 4 ≤ (ctx.chain c).len - 4 →
        x.1.2.1 + 8 ≤ y.1.2.1 → if desc then f y < f x else f x < f y),
      ∀ {p q : Fin u.length × Fin u.length} {j₁ j₂ : Fin (ctx.chain c).len}
        {o₁ : Fin ((ctx.chain c).block j₁).length} {o₂ : Fin ((ctx.chain c).block j₂).length},
        α.RealizesMargin ctx extPos 12 p → α.RealizesMargin ctx extPos 12 q →
        (if !swapped then p.2 else p.1) = ctx.posOf c j₁ o₁ →
        (if !swapped then q.2 else q.1) = ctx.posOf c j₂ o₂ → j₁.1 + 20 ≤ j₂.1 →
        (if desc then I.relLt u q p else I.relLt u p q) := by
    intro desc hf p q j₁ j₂ o₁ o₂ hp hq hpj hqj hjj
    have extract : ∀ {r : Fin u.length × Fin u.length} {hi : Fin (ctx.chain c).len}
        {ohi : Fin ((ctx.chain c).block hi).length},
        α.RealizesMargin ctx extPos 12 r → (if !swapped then r.2 else r.1) = ctx.posOf c hi ohi →
        ∃ (lo : Fin (ctx.chain c).len)
          (ox : Fin ((ctx.chain c).block (if swapped then hi else lo)).length)
          (oy : Fin ((ctx.chain c).block (if swapped then lo else hi)).length),
          InMargin (ctx.chain c) 12 lo ∧ InMargin (ctx.chain c) 12 hi ∧ lo.1 + 2 ≤ hi.1 ∧
          r.1 = ctx.posOf c (if swapped then hi else lo) ox ∧
          r.2 = ctx.posOf c (if swapped then lo else hi) oy ∧
          wordRankType I.qRank ((ctx.chain c).block (if swapped then hi else lo)) ![ox] = τ₁ ∧
          wordRankType I.qRank ((ctx.chain c).block (if swapped then lo else hi)) ![oy] = τ₂ := by
      intro r hi ohi hr hro
      cases swapped <;>
        simp only [α, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr hro ⊢
      · rcases hr with ⟨i, j, ox, oy, hii, hj, hlt, hr1, hr2, htx, hty⟩
        have := ctx.posOf_block_eq c (hr2.symm.trans hro); subst this
        exact ⟨i, ox, oy, hii, hj, hlt, hr1, hr2, htx, hty⟩
      · rcases hr with ⟨i, j, ox, oy, hii, hj, hlt, hr1, hr2, htx, hty⟩
        have := ctx.posOf_block_eq c (hr1.symm.trans hro); subst this
        exact ⟨j, ox, oy, hj, hii, hlt, hr1, hr2, htx, hty⟩
    obtain ⟨i₁, oxp, oyp, hi₁, hj₁, hij₁, hpp1, hpp2, htxp, htyp⟩ := extract hp hpj
    obtain ⟨i₂, oxq, oyq, hi₂, hj₂, hij₂, hqq1, hqq2, htxq, htyq⟩ := extract hq hqj
    obtain ⟨jm_n, hjm1, hjm2, hjm_i2⟩ : ∃ jm : ℕ, j₁.1 + 8 ≤ jm ∧ jm + 8 ≤ j₂.1 ∧
        (jm + 2 ≤ i₂.1 ∨ i₂.1 + 2 ≤ jm) := by
      by_cases h : j₁.1 + 8 + 2 ≤ i₂.1 ∨ i₂.1 + 2 ≤ j₁.1 + 8
      · exact ⟨j₁.1 + 8, le_refl _, by omega, h⟩
      · exact ⟨j₁.1 + 11, by omega, by omega, Or.inr (by omega)⟩
    let im : Fin (ctx.chain c).len := ⟨8, by rw [chainMinLen_eq] at *; omega⟩
    let jm : Fin (ctx.chain c).len := ⟨jm_n, by have := hj₂.2; omega⟩
    have him_m : InMargin (ctx.chain c) 6 im :=
      ⟨by dsimp only [im]; rw [chainMinLen_eq] at *; omega,
        by dsimp only [im]; rw [chainMinLen_eq] at *; omega⟩
    have hjm_m : InMargin (ctx.chain c) 6 jm :=
      ⟨by dsimp only [jm]; have := hj₁.1; omega, by dsimp only [jm]; have := hj₂.2; omega⟩
    have hlif1 := hrep_lift (hi₁.mono (by omega)) (hj₁.mono (by omega))
      (him_m.mono (by omega)) (hjm_m.mono (by omega)) hpp1 hpp2 htxp htyp
      (spaced2_four (Or.inl hij₁) (Or.inr (by dsimp only [im]; have := hi₁.1; omega))
        (Or.inl (by dsimp only [jm]; omega)) (Or.inr (by dsimp only [im]; have := hj₁.1; omega))
        (Or.inl (by dsimp only [jm]; omega))
        (Or.inl (by dsimp only [im, jm]; have := hj₁.1; omega)))
    have hlif2 := hrep_lift (hi₂.mono (by omega)) (hj₂.mono (by omega))
      (him_m.mono (by omega)) (hjm_m.mono (by omega)) hqq1 hqq2 htxq htyq
      (spaced2_four (Or.inl hij₂) (Or.inr (by dsimp only [im]; have := hi₂.1; omega))
        (Or.symm hjm_i2) (Or.inr (by dsimp only [im]; have := hj₂.1; omega))
        (Or.inr (by dsimp only [jm]; omega))
        (Or.inl (by dsimp only [im, jm]; have := hj₁.1; omega)))
    refine hbridge desc i₁ j₁ im jm i₂ j₂ hp hq (hi₁.mono (by omega)) (hj₁.mono (by omega)) hij₁
      (him_m.mono (by omega)) (hjm_m.mono (by omega)) (by dsimp only [im, jm]; have := hj₁.1; omega)
      (hi₂.mono (by omega)) (hj₂.mono (by omega)) hij₂ hlif1 hlif2 ⟨?_, ?_⟩
    · exact hf _ _ (by dsimp only; have := hi₁.1; omega) (by dsimp only; have := hj₁.2; omega)
        (by dsimp only [im]; omega) (by dsimp only [jm]; have := hj₂.2; omega)
        (by dsimp only [jm]; have := hj₁.1; omega)
    · exact hf _ _ (by dsimp only [im]; omega) (by dsimp only [jm]; have := hj₂.2; omega)
        (by dsimp only; have := hi₂.1; omega) (by dsimp only; have := hj₂.2; omega)
        (by dsimp only [jm]; have := hj₁.1; omega)
  rcases tri_2spaced_order_dichotomy (by rw [chainMinLen_eq] at *; omega) f hfinj hfinv with
    h1 | h2 | h3 | h4
  · exact ⟨⟨c, false, swapped, by cases swapped <;> rfl, hlift_small false h1, hbw true⟩⟩
  · exact ⟨⟨c, true, swapped, by cases swapped <;> rfl, hlift_small true h2, hbw true⟩⟩
  · exact ⟨⟨c, false, !swapped, by cases swapped <;> rfl, hlift_large false h3, hbw false⟩⟩
  · exact ⟨⟨c, true, !swapped, by cases swapped <;> rfl, hlift_large true h4, hbw false⟩⟩

/-- **Primary-Coordinate Monotonicity Theorem**: every realizable active type `α` whose
realizations belong to `I.dom u` admits a `PrimInfo` (primary chain, direction, gap-`20`
self-monotonicity on `[12, len - 12)`, and box witnesses). -/
theorem ActiveSpec.exists_primInfo {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ} (hvalid : ∃ v, I.Represents u v) {E : ℕ}
    (ctx : MultiChainCtx u (I.qRank + 2)) (hlen : ∀ c, chainMinLen ≤ (ctx.chain c).len)
    (extPos : Fin E → Fin u.length) (hext : ∀ e, ctx.IsExtPos (extPos e))
    (α : ActiveSpec Γ I.qRank ctx.numChains E)
    (hreal : ∃ p, α.RealizesMargin ctx extPos 2 p)
    (hdom : ∀ p, α.RealizesMargin ctx extPos 2 p → p ∈ I.dom u) :
    Nonempty (α.PrimInfo I ctx extPos) := by
  cases α with
  | rect c₁ c₂ hne τ₁ τ₂ =>
    exact primInfo_rect I hvalid ctx hlen extPos hext hne τ₁ τ₂ hreal hdom
  | upperTri c τ₁ τ₂ =>
    exact primInfo_tri I hvalid ctx hlen extPos c τ₁ τ₂ false hreal hdom
  | lowerTri c τ₁ τ₂ =>
    exact primInfo_tri I hvalid ctx hlen extPos c τ₁ τ₂ true hreal hdom
  | diag c τ =>
    rcases hreal with ⟨_, i₀, ox₀, oy₀, _, _, _, ht₀⟩
    refine primInfo_of_1d I hvalid ctx hlen extPos hext hdom c false rfl
      (fun c' hc' huse => by rcases huse with h | h <;> exact hc' (Option.some.inj h).symm)
      (fun {p i oi} hp hpi => by
        rcases hp with ⟨i', ox, oy, _, hp1, hp2, _⟩
        have hEq := ctx.posOf_block_eq c (hp1.symm.trans hpi); subst i'
        exact ⟨fun _ => ⟨i, ox, hp1, le_refl _, by omega⟩,
               fun _ => ⟨i, oy, hp2, le_refl _, by omega⟩⟩)
      (fun loB _ t ht _ _ => by
        obtain ⟨⟨ox, oy⟩, hxy⟩ := (ctx.chain c).exists_rep2 ⟨i₀, ox₀, oy₀, ht₀⟩ t
        exact ⟨(ctx.posOf c t ox, ctx.posOf c t oy), ox,
          ⟨t, ox, oy, ⟨by omega, by omega⟩, rfl, rfl, hxy⟩, rfl,
          ⟨fun _ => ⟨t, ox, rfl, by omega, by omega⟩, fun _ => ⟨t, oy, rfl, by omega, by omega⟩⟩,
          fun c' hc' => ⟨fun h => absurd (Option.some.inj h).symm hc',
                         fun h => absurd (Option.some.inj h).symm hc'⟩⟩)
  | adjUp c τ₁ τ₂ =>
    rcases hreal with ⟨_, i₀, j₀, ox₀, oy₀, _, _, _, _, _, htx₀, hty₀⟩
    refine primInfo_of_1d I hvalid ctx hlen extPos hext hdom c false rfl
      (fun c' hc' huse => by rcases huse with h | h <;> exact hc' (Option.some.inj h).symm)
      (fun {p i oi} hp hpi => by
        rcases hp with ⟨i', j', ox, oy, _, _, hij, hp1, hp2, _, _⟩
        have hEq := ctx.posOf_block_eq c (hp1.symm.trans hpi); subst i'
        exact ⟨fun _ => ⟨i, ox, hp1, le_refl _, by omega⟩,
               fun _ => ⟨j', oy, hp2, by omega, by omega⟩⟩)
      (fun loB _ t ht _ _ => by
        let t1 : Fin (ctx.chain c).len := ⟨t.1 + 1, by omega⟩
        obtain ⟨ox, hox⟩ := (ctx.chain c).exists_rep1 ⟨i₀, ox₀, htx₀⟩ t
        obtain ⟨oy, hoy⟩ := (ctx.chain c).exists_rep1 ⟨j₀, oy₀, hty₀⟩ t1
        exact ⟨(ctx.posOf c t ox, ctx.posOf c t1 oy), ox,
          ⟨t, t1, ox, oy, ⟨by omega, by omega⟩, ⟨by dsimp [t1]; omega, by dsimp [t1]; omega⟩,
            rfl, rfl, rfl, hox, hoy⟩, rfl,
          ⟨fun _ => ⟨t, ox, rfl, by omega, by omega⟩,
           fun _ => ⟨t1, oy, rfl, by dsimp [t1]; omega, by dsimp [t1]; omega⟩⟩,
          fun c' hc' => ⟨fun h => absurd (Option.some.inj h).symm hc',
                         fun h => absurd (Option.some.inj h).symm hc'⟩⟩)
  | adjDown c τ₁ τ₂ =>
    rcases hreal with ⟨_, i₀, j₀, ox₀, oy₀, _, _, _, _, _, htx₀, hty₀⟩
    refine primInfo_of_1d I hvalid ctx hlen extPos hext hdom c true rfl
      (fun c' hc' huse => by rcases huse with h | h <;> exact hc' (Option.some.inj h).symm)
      (fun {p i oi} hp hpi => by
        rcases hp with ⟨i', j', ox, oy, _, _, hij, hp1, hp2, _, _⟩
        have hEq := ctx.posOf_block_eq c (hp2.symm.trans hpi); subst j'
        exact ⟨fun _ => ⟨i', ox, hp1, by omega, by omega⟩,
               fun _ => ⟨i, oy, hp2, le_refl _, by omega⟩⟩)
      (fun loB _ t ht _ _ => by
        let t1 : Fin (ctx.chain c).len := ⟨t.1 + 1, by omega⟩
        obtain ⟨ox, hox⟩ := (ctx.chain c).exists_rep1 ⟨i₀, ox₀, htx₀⟩ t1
        obtain ⟨oy, hoy⟩ := (ctx.chain c).exists_rep1 ⟨j₀, oy₀, hty₀⟩ t
        exact ⟨(ctx.posOf c t1 ox, ctx.posOf c t oy), oy,
          ⟨t1, t, ox, oy, ⟨by dsimp [t1]; omega, by dsimp [t1]; omega⟩, ⟨by omega, by omega⟩,
            rfl, rfl, rfl, hox, hoy⟩, rfl,
          ⟨fun _ => ⟨t1, ox, rfl, by dsimp [t1]; omega, by dsimp [t1]; omega⟩,
           fun _ => ⟨t, oy, rfl, by omega, by omega⟩⟩,
          fun c' hc' => ⟨fun h => absurd (Option.some.inj h).symm hc',
                         fun h => absurd (Option.some.inj h).symm hc'⟩⟩)
  | extRight c e τ =>
    rcases hreal with ⟨_, i₀, ox₀, _, _, _, ht₀⟩
    refine primInfo_of_1d I hvalid ctx hlen extPos hext hdom c false rfl
      (fun c' hc' huse => by
        rcases huse with h | h
        · exact hc' (Option.some.inj h).symm
        · cases h)
      (fun {p i oi} hp hpi => by
        rcases hp with ⟨i', ox, _, hp1, _, _⟩
        have hEq := ctx.posOf_block_eq c (hp1.symm.trans hpi); subst i'
        exact ⟨fun _ => ⟨i, ox, hp1, le_refl _, by omega⟩, fun h => by cases h⟩)
      (fun loB _ t ht _ _ => by
        obtain ⟨ox, hox⟩ := (ctx.chain c).exists_rep1 ⟨i₀, ox₀, ht₀⟩ t
        exact ⟨(ctx.posOf c t ox, extPos e), ox,
          ⟨t, ox, ⟨by omega, by omega⟩, rfl, rfl, hox⟩, rfl,
          ⟨fun _ => ⟨t, ox, rfl, by omega, by omega⟩, fun h => by cases h⟩,
          fun c' hc' => ⟨fun h => absurd (Option.some.inj h).symm hc', fun h => by cases h⟩⟩)
  | extLeft c e τ =>
    rcases hreal with ⟨_, j₀, oy₀, _, _, _, ht₀⟩
    refine primInfo_of_1d I hvalid ctx hlen extPos hext hdom c true rfl
      (fun c' hc' huse => by
        rcases huse with h | h
        · cases h
        · exact hc' (Option.some.inj h).symm)
      (fun {p i oi} hp hpi => by
        rcases hp with ⟨j', oy, _, _, hp2, _⟩
        have hEq := ctx.posOf_block_eq c (hp2.symm.trans hpi); subst j'
        exact ⟨(fun h => by cases h), fun _ => ⟨i, oy, hp2, le_refl _, by omega⟩⟩)
      (fun loB _ t ht _ _ => by
        obtain ⟨oy, hoy⟩ := (ctx.chain c).exists_rep1 ⟨j₀, oy₀, ht₀⟩ t
        exact ⟨(extPos e, ctx.posOf c t oy), oy,
          ⟨t, oy, ⟨by omega, by omega⟩, rfl, rfl, hoy⟩, rfl,
          ⟨(fun h => by cases h), fun _ => ⟨t, oy, rfl, by omega, by omega⟩⟩,
          fun c' hc' => ⟨(fun h => by cases h), fun h => absurd (Option.some.inj h).symm hc'⟩⟩)

end Papers.arxiv_2301_09234
