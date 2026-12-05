module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Greg Bodwin, Lily Wang, "Improved Shortest Path Restoration Lemmas for Multiple Edge
   Failures: Trade-offs Between Fault-tolerance and Subpaths", arXiv:2309.07964 (v1),
   https://arxiv.org/abs/2309.07964v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2309_07964.LowerBound

import Mathlib.Tactic.Ring
import Papers.arxiv_2309_07964.BaselineRestoration

/-!
# Section 3 Counterexample & Sharpness Witnesses (`arXiv:2309.07964v1`, Section 3)

Explicit counterexample witnessing the Section 3 `G_f` construction discrepancy in
`arXiv:2309.07964v1`, alongside a sharpness witness for the `ℕ`-valued variant `IsRestorableNat`:

1. Literal graph `literalTexGf g` (`0 ≤ k ≤ g - 3` chord indexing with single-edge outer spine
   `E₃`): at `g = 4` (`f = 8`, `N = 31` vertices), the chord set `F = E₁ ∪ E₂` has only
   `4 < 8` edges, and even against `f' = 4` faults the spine path `1 — 2 — ... — 31` splits at
   `x = 16` into `1 — ... — 16` (shortest avoiding the `2`-edge fault set
   `F₁ = {(16, 17), (8, 30)}`) and `16 — ... — 31` (shortest avoiding the `2`-edge fault set
   `F₂ = {(15, 16), (2, 24)}`), both of size `2 ≤ |F| - 2`.
2. Sharpness of `2k ≤ f` in the `ℕ`-valued variant `IsRestorableNat`: while the primary signed-`ℤ`
   predicate `IsRestorable` needs no `2k ≤ f` bound (`isRestorable_two_mul_div_sub_two_false`),
   in `ℕ` subtraction `f / k - 2` truncates to `0` when `f < 2k`, so at `f = 2`, `k = 2` both
   `(2k, f / k - 2) = (4, 0)` and `(2k - 1, f / k - 2) = (3, 0)` hold in `IsRestorableNat` by the
   Original Restoration Lemma (`f + 1 = 3 ≤ 4`).

## Main declarations

- `Papers.arxiv_2309_07964.literalTexGf`: the literal Section 3 lower-bound graph `G_f`.
- `Papers.arxiv_2309_07964.literalTexGf_counterexample`: explicit counterexample in
  `literalTexGf 4` (`31` vertices, `4` chords).
- `Papers.arxiv_2309_07964.isRestorableNat_trunc_counterexample`: sharpness witness at `f = 2`,
  `k = 2` showing `2k ≤ f` is required for the `ℕ`-truncated variant `IsRestorableNat`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.07964v1`, Section 3):
- Literal `G_f` definition: `literalTexGf`,
  `literalTexGf_counterexample`.
- Domain sharpness for `IsRestorableNat`: `isRestorableNat_trunc_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for mathematical discussion of `literalTexGf` and the
repairs formalized in `BlockGadget`, `GluedGadget`, and `LowerBound`.
-/

universe u

namespace Papers.arxiv_2309_07964

@[expose] public section

open SimpleGraph

section ErrataCounterexamples

private lemma pow_two_ge_of_le {a b : ℕ} (hab : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) hab

/-- Literal graph `G_f` as written in Section 3 (`g = f / 2`, `0 ≤ k ≤ g - 3`, `1`-indexed
vertices `{1, ..., 2^{g+1} - 1}` shifted to `Fin (2 ^ (g + 1) - 1)`). -/
def literalTexGf (g : ℕ) : SimpleGraph (Fin (2 ^ (g + 1) - 1)) where
  Adj u v :=
    (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∨
    (∃ k, k + 3 ≤ g ∧
      (s(u.1 + 1, v.1 + 1) = s(2 ^ k, 2 ^ (g + 1) - 2 ^ (k + 2)) ∨
       s(u.1 + 1, v.1 + 1) = s(2 ^ (k + 2), 2 ^ (g + 1) - 2 ^ k)))
  symm := ⟨by
    intro u v h
    rcases h with (h | h) | ⟨k, hk, h1 | h2⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨k, hk, Or.inl (by rw [Sym2.eq_swap]; exact h1)⟩
    · exact Or.inr ⟨k, hk, Or.inr (by rw [Sym2.eq_swap]; exact h2)⟩⟩
  loopless := ⟨by
    intro u h
    rcases h with (h | h) | ⟨k, hk, h1 | h2⟩
    · omega
    · omega
    · have hle1 : 2 ^ k ≤ 2 ^ (g - 3) := pow_two_ge_of_le (by omega)
      have hle2 : 2 ^ (k + 2) ≤ 2 ^ (g - 1) := pow_two_ge_of_le (by omega)
      have hpow1 : 2 ^ (g + 1) = 4 * 2 ^ (g - 1) := by
        calc
          2 ^ (g + 1) = 2 ^ ((g - 1) + 2) := by congr 1; omega
          _ = 4 * 2 ^ (g - 1) := by ring
      have hpow2 : 2 ^ (g - 1) = 4 * 2 ^ (g - 3) := by
        calc
          2 ^ (g - 1) = 2 ^ ((g - 3) + 2) := by congr 1; omega
          _ = 4 * 2 ^ (g - 3) := by ring
      rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
    · have hle1 : 2 ^ k ≤ 2 ^ (g - 3) := pow_two_ge_of_le (by omega)
      have hle2 : 2 ^ (k + 2) ≤ 2 ^ (g - 1) := pow_two_ge_of_le (by omega)
      have hpow1 : 2 ^ (g + 1) = 4 * 2 ^ (g - 1) := by
        calc
          2 ^ (g + 1) = 2 ^ ((g - 1) + 2) := by congr 1; omega
          _ = 4 * 2 ^ (g - 1) := by ring
      have hpow2 : 2 ^ (g - 1) = 4 * 2 ^ (g - 3) := by
        calc
          2 ^ (g - 1) = 2 ^ ((g - 3) + 2) := by congr 1; omega
          _ = 4 * 2 ^ (g - 3) := by ring
      rcases Sym2.eq_iff.mp h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega⟩

private def literalTexAdjBool (g : ℕ) (u v : Fin (2 ^ (g + 1) - 1)) : Bool :=
  (u.1 + 1 == v.1 || v.1 + 1 == u.1) ||
    (List.range (g - 2)).any fun k ↦
      s(u.1 + 1, v.1 + 1) == s(2 ^ k, 2 ^ (g + 1) - 2 ^ (k + 2)) ||
      s(u.1 + 1, v.1 + 1) == s(2 ^ (k + 2), 2 ^ (g + 1) - 2 ^ k)

private lemma literalTexGf_adj_iff_bool (g : ℕ) (u v : Fin (2 ^ (g + 1) - 1)) :
    (literalTexGf g).Adj u v ↔ literalTexAdjBool g u v = true := by
  simp only [literalTexGf, literalTexAdjBool, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
    List.mem_range]
  constructor
  · rintro (h | ⟨k, hk, h'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, by omega, h'⟩
  · rintro (h | ⟨k, hk, h'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, by omega, h'⟩

private instance instDecidableRelLiteralTexGfAdj (g : ℕ) :
    DecidableRel (literalTexGf g).Adj := fun u v ↦
  decidable_of_iff (literalTexAdjBool g u v = true) (literalTexGf_adj_iff_bool g u v).symm

private lemma literalTexGf_adj_succ (g a : ℕ) (ha1 : a + 1 < 2 ^ (g + 1) - 1) :
    (literalTexGf g).Adj ⟨a, by omega⟩ ⟨a + 1, ha1⟩ :=
  Or.inl (Or.inl rfl)

private def literalTexPath (g : ℕ) :
    ∀ (a b : ℕ) (hab : a ≤ b) (hb : b < 2 ^ (g + 1) - 1),
      (literalTexGf g).Walk ⟨a, Nat.lt_of_le_of_lt hab hb⟩ ⟨b, hb⟩
  | a, b, hab, hb =>
    if h : a = b then
      Walk.nil.copy rfl (Fin.ext h)
    else
      Walk.cons (literalTexGf_adj_succ g a (by omega))
        (literalTexPath g (a + 1) b (by omega) hb)
termination_by a b _ _ => b - a

private lemma literalTexPath_self (g a : ℕ) (ha : a < 2 ^ (g + 1) - 1) :
    literalTexPath g a a le_rfl ha = Walk.nil := by
  rw [literalTexPath]
  simp

private lemma literalTexPath_step (g a b : ℕ) (hab : a < b) (hb : b < 2 ^ (g + 1) - 1) :
    literalTexPath g a b hab.le hb =
      Walk.cons (literalTexGf_adj_succ g a (by omega))
        (literalTexPath g (a + 1) b hab hb) := by
  rw [literalTexPath]
  split_ifs with h
  · exact absurd h (by omega)
  · rfl

private lemma length_literalTexPath (g a b : ℕ) (hab : a ≤ b) (hb : b < 2 ^ (g + 1) - 1) :
    (literalTexPath g a b hab hb).length = b - a := by
  by_cases h : a = b
  · subst h
    rw [literalTexPath_self]
    simp
  · have hlt : a < b := Nat.lt_of_le_of_ne hab h
    rw [literalTexPath_step g a b hlt hb, Walk.length_cons,
      length_literalTexPath g (a + 1) b hlt hb]
    omega
termination_by b - a

private lemma literalTexPath_edges (g a b : ℕ) (hab : a ≤ b) (hb : b < 2 ^ (g + 1) - 1) :
    ∀ e ∈ (literalTexPath g a b hab hb).edges,
      ∃ i : Fin (2 ^ (g + 1) - 2), a ≤ i.1 ∧ i.1 < b ∧
        e = s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩) := by
  intro e he
  by_cases h : a = b
  · subst h
    rw [literalTexPath_self] at he
    simp at he
  · have hlt : a < b := Nat.lt_of_le_of_ne hab h
    rw [literalTexPath_step g a b hlt hb, Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨⟨a, by omega⟩, le_rfl, hlt, rfl⟩
    · obtain ⟨i, hai, hib, hi⟩ := literalTexPath_edges g (a + 1) b hlt hb e he'
      exact ⟨i, by omega, hib, hi⟩
termination_by b - a

private lemma literalTexPath_append (g a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c < 2 ^ (g + 1) - 1) :
    literalTexPath g a c (hab.trans hbc) hc =
      (literalTexPath g a b hab (Nat.lt_of_le_of_lt hbc hc)).append
        (literalTexPath g b c hbc hc) := by
  by_cases h : a = b
  · subst h
    rw [literalTexPath_self, Walk.nil_append]
  · have hlt : a < b := Nat.lt_of_le_of_ne hab h
    rw [literalTexPath_step g a c (lt_of_lt_of_le hlt hbc) hc,
      literalTexPath_step g a b hlt (Nat.lt_of_le_of_lt hbc hc), Walk.cons_append]
    exact congrArg (Walk.cons _) (literalTexPath_append g (a + 1) b c hlt hbc hc)
termination_by b - a

private lemma shortest_of_unit_potential {V : Type*} (G : SimpleGraph V) (F : Set (Sym2 V))
    (φ : V → ℕ)
    (hφ : ∀ ⦃x y : V⦄, (G.deleteEdges F).Adj x y → φ x ≤ φ y + 1 ∧ φ y ≤ φ x + 1)
    {s t : V} (p : G.Walk s t) (hp_avoid : ∀ e ∈ p.edges, e ∉ F)
    (hlen : p.length + φ s = φ t) :
    IsReplacementPathFor G F p := by
  rw [isReplacementPathFor_iff_forall_le]
  refine ⟨hp_avoid, fun r hr ↦ ?_⟩
  have hwalk : ∀ {u v : V} (w : (G.deleteEdges F).Walk u v), φ v ≤ φ u + w.length := by
    intro u v w
    induction w with
    | nil => simp
    | cons hadj w' ih =>
      have h1 := (hφ hadj).2
      rw [Walk.length_cons]
      omega
  have hw := hwalk (walkToDeleteEdges F r hr)
  rw [length_walkToDeleteEdges] at hw
  omega

/-- **Section 3 `G_f` Counterexample (`literalTexGf_counterexample`)**:
In literal `literalTexGf 4` (`f = 8`, `g = 4`, `N = 31` vertices), the chord set
`F = E₁ ∪ E₂ = {(1, 28), (2, 24), (4, 31), (8, 30)}` has only `4 < 8` edges, and even relative
to `f' = 4` faults the outer path `1 — 2 — ... — 31` splits at `x = 16` into `1 — ... — 16`
(shortest avoiding `F₁ = {(16, 17), (8, 30)}`, `F₁.card = 2 ≤ 4 - 2`) and `16 — ... — 31`
(shortest avoiding `F₂ = {(15, 16), (2, 24)}`, `F₂.card = 2 ≤ 4 - 2`). -/
theorem literalTexGf_counterexample :
    let F : Finset (Sym2 (Fin 31)) :=
      {s(⟨0, by omega⟩, ⟨27, by omega⟩), s(⟨1, by omega⟩, ⟨23, by omega⟩),
       s(⟨3, by omega⟩, ⟨30, by omega⟩), s(⟨7, by omega⟩, ⟨29, by omega⟩)}
    let F₁ : Finset (Sym2 (Fin 31)) :=
      {s(⟨15, by omega⟩, ⟨16, by omega⟩), s(⟨7, by omega⟩, ⟨29, by omega⟩)}
    let F₂ : Finset (Sym2 (Fin 31)) :=
      {s(⟨14, by omega⟩, ⟨15, by omega⟩), s(⟨1, by omega⟩, ⟨23, by omega⟩)}
    F.card = 4 ∧ F₁.card = 2 ∧ F₂.card = 2 ∧
    ∃ (p : (literalTexGf 4).Walk ⟨0, by omega⟩ ⟨30, by omega⟩)
      (p₁ : (literalTexGf 4).Walk ⟨0, by omega⟩ ⟨15, by omega⟩)
      (p₂ : (literalTexGf 4).Walk ⟨15, by omega⟩ ⟨30, by omega⟩),
      p = p₁.append p₂ ∧
      IsReplacementPathFor (literalTexGf 4) (F : Set (Sym2 (Fin 31))) p ∧
      IsReplacementPathFor (literalTexGf 4) (F₁ : Set (Sym2 (Fin 31))) p₁ ∧
      IsReplacementPathFor (literalTexGf 4) (F₂ : Set (Sym2 (Fin 31))) p₂ := by
  intro F F₁ F₂
  have hF_card : F.card = 4 := by decide
  have hF1_card : F₁.card = 2 := by decide
  have hF2_card : F₂.card = 2 := by decide
  refine ⟨hF_card, hF1_card, hF2_card, ?_⟩
  let p := literalTexPath 4 0 30 (by omega) (by decide)
  let p₁ := literalTexPath 4 0 15 (by omega) (by decide)
  let p₂ := literalTexPath 4 15 30 (by omega) (by decide)
  have happ : p = p₁.append p₂ :=
    literalTexPath_append 4 0 15 30 (by omega) (by omega) (by decide)
  have hspine_not_F : ∀ i : Fin 30,
      s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩) ∉ F := by decide
  have hspine_not_F1 : ∀ i : Fin 30, i.1 < 15 →
      s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩) ∉ F₁ := by decide
  have hspine_not_F2 : ∀ i : Fin 30, 15 ≤ i.1 →
      s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩) ∉ F₂ := by decide
  refine ⟨p, p₁, p₂, happ, ?_, ?_, ?_⟩
  · refine shortest_of_unit_potential (literalTexGf 4) (F : Set (Sym2 (Fin 31)))
      (fun u ↦ u.1) (fun x y hadj ↦ ?_) p (fun e he ↦ ?_)
      (by dsimp only [p]; rw [length_literalTexPath])
    · revert x y hadj
      decide
    · obtain ⟨i, _, _, rfl⟩ := literalTexPath_edges 4 0 30 (by omega) (by decide) e he
      exact hspine_not_F i
  · let φ₁ : Fin 31 → ℕ := fun u ↦
      if u.1 ≤ 15 then u.1
      else min (1 + (if u.1 ≤ 27 then 27 - u.1 else u.1 - 27))
        (min (2 + (if u.1 ≤ 23 then 23 - u.1 else u.1 - 23)) (4 + (30 - u.1)))
    refine shortest_of_unit_potential (literalTexGf 4) (F₁ : Set (Sym2 (Fin 31)))
      φ₁ (fun x y hadj ↦ ?_) p₁ (fun e he ↦ ?_)
      (by dsimp only [p₁, φ₁]; rw [length_literalTexPath]; decide)
    · revert x y hadj
      decide
    · obtain ⟨i, _, hi, rfl⟩ := literalTexPath_edges 4 0 15 (by omega) (by decide) e he
      exact hspine_not_F1 i hi
  · let φ₂ : Fin 31 → ℕ := fun u ↦
      if 15 ≤ u.1 then u.1 - 15
      else min (13 + u.1)
        (min (15 + (if u.1 ≤ 7 then 7 - u.1 else u.1 - 7))
             (16 + (if u.1 ≤ 3 then 3 - u.1 else u.1 - 3)))
    refine shortest_of_unit_potential (literalTexGf 4) (F₂ : Set (Sym2 (Fin 31)))
      φ₂ (fun x y hadj ↦ ?_) p₂ (fun e he ↦ ?_)
      (by dsimp only [p₂, φ₂]; rw [length_literalTexPath]; decide)
    · revert x y hadj
      decide
    · obtain ⟨i, hi, _, rfl⟩ := literalTexPath_edges 4 15 30 (by omega) (by decide) e he
      exact hspine_not_F2 i hi

/-- **Domain Sharpness for `IsRestorableNat` (`isRestorableNat_trunc_counterexample`)**:
When `f < 2k`, `f / k - 2` truncates to `0` in `ℕ`: at `f = 2` and `k = 2`, both
`(2k, f / k - 2) = (4, 0)` and `(2k - 1, f / k - 2) = (3, 0)` hold in `IsRestorableNat` by the
Original Restoration Lemma (`f + 1 = 3 ≤ 4`), confirming that `2k ≤ f` is required for the
`ℕ`-truncated companion theorems (whereas signed `IsRestorable` needs no `2k ≤ f` bound). -/
theorem isRestorableNat_trunc_counterexample :
    IsRestorableNat.{u} 2 (2 * 2) (2 / 2 - 2) ∧
    IsRestorableNat.{u} 2 (2 * 2 - 1) (2 / 2 - 2) := by
  have h30 : IsRestorableNat.{u} 2 3 0 := isRestorableNat_add_one_zero.{u} 2
  have h40 : IsRestorableNat.{u} 2 4 0 := by
    rw [isRestorableNat_def] at h30 ⊢
    exact isRestorable_add_one_left h30
  exact ⟨h40, h30⟩

end ErrataCounterexamples

end

end Papers.arxiv_2309_07964
