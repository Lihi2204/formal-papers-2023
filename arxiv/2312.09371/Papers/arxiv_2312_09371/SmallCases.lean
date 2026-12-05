module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehyun Lee, Melissa Keranen, "Uniformly
   resolvable decompositions of $K_v-I$ into $5$-stars", arXiv:2312.09371,
   https://arxiv.org/abs/2312.09371v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09371.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

/-!
# Section 6 Small-Case Constructions (`v = 42`, `v = 102`, and `v = 12`)

This module formalizes the small-order constructions from Section 6 of Jehyun Lee and Melissa
Keranen, *Uniformly resolvable decompositions of $K_v - I$ into $5$-stars* (`arXiv:2312.09371v1`),
under standard Lean axioms:

- Lemma 6.1 (`v = 42`, `g = 7`): the cyclic Part I base `5`-star factor `baseFactor_v42` and the
  six balanced star arrays `balancedStarArrays_v42` from Figure 1.
- Lemma 6.2 (`v = 102`, `g = 17`): the cyclic Part I base `5`-star factor `baseFactor_v102`
  (`F₁ ∪ F₂ ∪ F₃`) and the six balanced star arrays `balancedStarArrays_v102` from Figure 2.
- Lemma 6.3 (`v = 12`): the direct decomposition of `K₁₂ - I` into `6` uniform `5`-star factors
  (`starFactorDecomp_v12` and `decomp_v12`).

## Main declarations

- `Papers.arxiv_2312_09371.baseFactor_v42`: Part I base `5`-star factor on `Fin 42` (`g = 7`).
- `Papers.arxiv_2312_09371.balancedStarArrays_v42`: balanced star arrays `T₀, ..., T₅` for
  `baseFactor_v42`.
- `Papers.arxiv_2312_09371.baseFactor_v102`: Part I base `5`-star factor on `Fin 102` (`g = 17`).
- `Papers.arxiv_2312_09371.balancedStarArrays_v102`: balanced star arrays `T₀, ..., T₅` for
  `baseFactor_v102`.
- `Papers.arxiv_2312_09371.starFactorDecomp_v12`,
  `Papers.arxiv_2312_09371.decomp_v12`: explicit `6`-factor `5`-star decomposition of `K₁₂ - I`.

## Source correspondence

- `main.tex` (`arXiv:2312.09371v1`), Section 6, lines 1063–1425:
  Lemma 6.1 (`\label{t1v42}`, lines 1063–1200, Figure 1 `\label{v42pic}`),
  Lemma 6.2 (`\label{t5v102}`, lines 1204–1403, Figure 2 `\label{v102pic}`), and
  Lemma 6.3 (`\label{t2v12}`, lines 1406–1425).

## Formalization Notes

In Figure 1 (`main.tex`, lines 1167–1172), the table `T_3` was duplicated into `T_4`: in `s_1`
and `s_6`, the wrap-around edges starting in `V_4` are `28` (`28 ≡ 4 (mod 6)`, difference `14`)
and `34` (`34 ≡ 4 (mod 6)`, difference `13`), so `T_4^1` has row `[13, 14, *, *, *]` and row 3 of
`T_4^2` is `[19, 20, 15, 16, 17]`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_09371

open SimpleGraph

/-! ### Shared finite-verification helpers for Part I base factors and balanced star arrays -/

private def vec5 {α : Type*} (x₀ x₁ x₂ x₃ x₄ : α) (k : Fin 5) : α :=
  match k.val with
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂
  | 3 => x₃
  | _ => x₄

private def someRow5 (x₀ x₁ x₂ x₃ x₄ : ℕ) : Fin 5 → Option ℕ :=
  vec5 (some x₀) (some x₁) (some x₂) (some x₃) (some x₄)

private def partRow2 (x₀ x₁ : ℕ) : Fin 5 → Option ℕ :=
  vec5 (some x₀) (some x₁) none none none

private def mkRawStar5 {v : ℕ} (c x₀ x₁ x₂ x₃ x₄ : Fin v) : RawStar (Fin v) 5 where
  center := c
  leaves := vec5 x₀ x₁ x₂ x₃ x₄

private def starVertexVal {v : ℕ} (s : RawStar (Fin v) 5) : Unit ⊕ Fin 5 → ℕ
  | .inl _ => s.center.val
  | .inr k => (s.leaves k).val

private theorem starVertexVal_eq_val {v : ℕ} (s : RawStar (Fin v) 5) (x : Unit ⊕ Fin 5) :
    starVertexVal s x = (s.vertex x).val := by
  cases x with
  | inl u =>
    cases u
    rw [starVertexVal, RawStar.vertex_inl]
  | inr k =>
    rw [starVertexVal, RawStar.vertex_inr]

private def allStarSlots (g : ℕ) : List (Fin g × (Unit ⊕ Fin 5)) :=
  (List.finRange g).flatMap fun a ↦
    (a, .inl ()) :: (List.finRange 5).map fun k ↦ (a, .inr k)

private theorem mem_allStarSlots {g : ℕ} (p : Fin g × (Unit ⊕ Fin 5)) : p ∈ allStarSlots g := by
  rw [allStarSlots, List.mem_flatMap]
  refine ⟨p.1, List.mem_finRange p.1, ?_⟩
  rcases p with ⟨a, ⟨⟨⟩⟩ | k⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)

private def allGridSlots (r c : ℕ) : List (Fin r × Fin c) :=
  (List.finRange r).flatMap fun a ↦ (List.finRange c).map fun k ↦ (a, k)

private theorem mem_allGridSlots {r c : ℕ} (p : Fin r × Fin c) : p ∈ allGridSlots r c := by
  rw [allGridSlots, List.mem_flatMap]
  exact ⟨p.1, List.mem_finRange p.1, List.mem_map.mpr ⟨p.2, List.mem_finRange p.2, rfl⟩⟩

private theorem nodup_map_injOn {α β : Type*} (f : α → β) :
    ∀ {l : List α}, (l.map f).Nodup → ∀ ⦃x⦄, x ∈ l → ∀ ⦃y⦄, y ∈ l → f x = f y → x = y
  | [], _, _, hx, _, _, _ => nomatch hx
  | _ :: l, h, x, hx, y, hy, hxy => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (hxy ▸ List.mem_map_of_mem hy') h.1
    · exact absurd (hxy.symm ▸ List.mem_map_of_mem hx') h.1
    · exact nodup_map_injOn f h.2 hx' hy' hxy

private theorem injective_of_nodup_grid {r c : ℕ} {β : Type*} (f : Fin r × Fin c → β)
    (hn : ((allGridSlots r c).map f).Nodup) : Function.Injective f :=
  fun x y hxy ↦ nodup_map_injOn f hn (mem_allGridSlots x) (mem_allGridSlots y) hxy

private theorem bijective_vertex_of_nodup {g : ℕ} (stars : Fin g → RawStar (Fin (6 * g)) 5)
    (hn : ((allStarSlots g).map (fun p ↦ starVertexVal (stars p.1) p.2)).Nodup) :
    Function.Bijective (fun p : Fin g × (Unit ⊕ Fin 5) ↦ (stars p.1).vertex p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun p₁ p₂ hp ↦ ?_, by simp [Fintype.card_prod, Fintype.card_sum]; omega⟩
  apply nodup_map_injOn (fun p ↦ starVertexVal (stars p.1) p.2) hn
    (mem_allStarSlots p₁) (mem_allStarSlots p₂)
  rw [starVertexVal_eq_val, starVertexVal_eq_val]
  exact congrArg Fin.val hp

private theorem edge_eq_of_val {g : ℕ} (hg : 0 < g)
    (stars : Fin g → RawStar (Fin (6 * g)) 5)
    (eStart : Fin g → Fin 5 → Fin (6 * g)) (cDiff : Fin g → Fin 5 → ℕ)
    (h : ∀ (a : Fin g) (k : Fin 5),
      ((stars a).center.val = (eStart a k).val ∧
          ((stars a).leaves k).val = ((eStart a k).val + cDiff a k) % (6 * g)) ∨
        ((stars a).center.val = ((eStart a k).val + cDiff a k) % (6 * g) ∧
          ((stars a).leaves k).val = (eStart a k).val)) :
    ∀ a k,
      s((stars a).center, (stars a).leaves k) =
        s(eStart a k,
          ⟨((eStart a k).val + cDiff a k) % (6 * g),
            Nat.mod_lt _ (Nat.mul_pos (by decide) hg)⟩) := by
  intro a k
  rw [Sym2.eq_iff]
  rcases h a k with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨Fin.ext h₁, Fin.ext h₂⟩
  · exact Or.inr ⟨Fin.ext h₁, Fin.ext h₂⟩

private theorem injective_res_diff_of_nodup {g : ℕ}
    (eStart : Fin g → Fin 5 → Fin (6 * g)) (cDiff : Fin g → Fin 5 → ℕ)
    (hn : ((allGridSlots g 5).map
      (fun p ↦ 6 * cDiff p.1 p.2 + (eStart p.1 p.2).val % 6)).Nodup) :
    Function.Injective (fun p : Fin g × Fin 5 ↦
      ((⟨(eStart p.1 p.2).val % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6), cDiff p.1 p.2)) := by
  have hinj := injective_of_nodup_grid
    (fun p : Fin g × Fin 5 ↦ 6 * cDiff p.1 p.2 + (eStart p.1 p.2).val % 6) hn
  intro p₁ p₂ hp
  have h1 : (eStart p₁.1 p₁.2).val % 6 = (eStart p₂.1 p₂.2).val % 6 :=
    congrArg (fun q ↦ q.1.val) hp
  have h2 : cDiff p₁.1 p₁.2 = cDiff p₂.1 p₂.2 := congrArg Prod.snd hp
  exact hinj (by dsimp; rw [h1, h2])

private theorem covers_mul_six_of_fin {g : ℕ}
    (eStart : Fin g → Fin 5 → Fin (6 * g)) (cDiff : Fin g → Fin 5 → ℕ)
    (hc : ∀ (i : Fin 6) (d : Fin (3 * g)), 1 ≤ d.val → d.val % 6 = 0 →
      ∃ (a : Fin g) (k : Fin 5), (eStart a k).val % 6 = i.val ∧ cDiff a k = d.val) :
    ∀ (i : Fin 6) (d : ℕ), 1 ≤ d → d < 3 * g → d % 6 = 0 →
      ∃ p : Fin g × Fin 5, (eStart p.1 p.2).val % 6 = i.val ∧ cDiff p.1 p.2 = d := by
  intro i d hd1 hdlt hd6
  obtain ⟨a, k, hres, hdiff⟩ := hc i ⟨d, hdlt⟩ hd1 hd6
  exact ⟨(a, k), hres, hdiff⟩

private def optEntryOk (g : ℕ) (j : Fin 5) : Option ℕ → Bool
  | none => true
  | some d => decide (d < 3 * g ∧ d % 6 = j.val + 1)

private def mkBalancedStarArray {g : ℕ} (B : PartIBaseFactor g) (i : Fin 6)
    (r1 r2 : ℕ) (a₀ : Fin r1)
    (T1 : Fin r1 → Fin 5 → Option ℕ) (T2 : Fin r2 → Fin 5 → ℕ)
    (hrows : r1 + r2 = (6 * g - 2 + 11) / 12 := by decide)
    (hrem : ((6 * g - 2) / 2) % 6 < 5 := by decide)
    (ht1_ok : ∀ (a : Fin r1) (j : Fin 5), optEntryOk g j (T1 a j) = true := by decide)
    (ht2_ok : ∀ (b : Fin r2) (j : Fin 5),
      T2 b j < 3 * g ∧ T2 b j % 6 = j.val + 1 := by decide)
    (hshape₀ : ∀ j : Fin 5,
      ((T1 a₀ j).isSome = true ↔ j.val < ((6 * g - 2) / 2) % 6) := by decide)
    (hshape_other : ∀ a : Fin r1, a ≠ a₀ → ∀ j : Fin 5,
      (T1 a j).isSome = true := by decide)
    (ht1_inj : ∀ (a₁ : Fin r1) (j₁ : Fin 5) (a₂ : Fin r1) (j₂ : Fin 5),
      (T1 a₁ j₁).isSome = true → T1 a₁ j₁ = T1 a₂ j₂ → a₁ = a₂ ∧ j₁ = j₂ := by decide)
    (ht2_nodup : ((allGridSlots r2 5).map (fun q ↦ T2 q.1 q.2)).Nodup := by decide)
    (hdisj : ∀ (a : Fin r1) (j₁ : Fin 5) (b : Fin r2) (j₂ : Fin 5),
      T1 a j₁ ≠ some (T2 b j₂) := by decide)
    (ht1_partI : ∀ d : Fin (3 * g),
      (∃ a j, T1 a j = some d.val) ↔
        (d.val % 6 ≠ 0 ∧ ∃ (a : Fin g) (k : Fin 5),
          (B.edgeStart a k).val % 6 = i.val ∧ B.cycDiff a k = d.val) := by decide)
    (hunion : ∀ d : Fin (3 * g),
      ((∃ a j, T1 a j = some d.val) ∨ (∃ b j, T2 b j = d.val)) ↔
        (d.val ≤ (6 * g - 2) / 2 ∧ d.val % 6 ≠ 0) := by decide) :
    BalancedStarArray B i where
  r1 := r1
  r2 := r2
  rows_eq := hrows
  T1 := T1
  T2 := T2
  t1_mod_six a j d hd := by
    have h := ht1_ok a j
    rw [hd, optEntryOk, decide_eq_true_eq] at h
    exact h.2
  t2_mod_six b j := (ht2_ok b j).2
  t1_shape := Or.inr ⟨hrem, a₀, hshape₀, hshape_other⟩
  t1_injective a₁ j₁ a₂ j₂ d h₁ h₂ :=
    ht1_inj a₁ j₁ a₂ j₂ (by rw [h₁]; rfl) (by rw [h₁, h₂])
  t2_injective := injective_of_nodup_grid (fun q ↦ T2 q.1 q.2) ht2_nodup
  disjoint_t1_t2 := hdisj
  t1_iff_partI d := by
    by_cases hd : d < 3 * g
    · refine (ht1_partI ⟨d, hd⟩).trans (and_congr_right fun _ ↦ ?_)
      constructor
      · rintro ⟨a, k, hres, hdiff⟩
        exact ⟨(a, k), Fin.ext (by rw [PartIBaseFactor.val_resClass]; exact hres), hdiff⟩
      · rintro ⟨⟨a, k⟩, hres, hdiff⟩
        exact ⟨a, k, by rw [← PartIBaseFactor.val_resClass, hres], hdiff⟩
    · constructor
      · rintro ⟨a, j, haj⟩
        have h := ht1_ok a j
        rw [haj, optEntryOk, decide_eq_true_eq] at h
        exact absurd h.1 hd
      · rintro ⟨-, p, -, hdiff⟩
        exact absurd (hdiff ▸ B.cycDiff_lt p.1 p.2) hd
  union_iff_mem_dPrime d := by
    by_cases hd : d < 3 * g
    · exact hunion ⟨d, hd⟩
    · constructor
      · rintro (⟨a, j, haj⟩ | ⟨b, j, rfl⟩)
        · have h := ht1_ok a j
          rw [haj, optEntryOk, decide_eq_true_eq] at h
          exact absurd h.1 hd
        · exact absurd (ht2_ok b j).1 hd
      · rintro ⟨hle, -⟩
        have hg := B.g_pos
        omega

/-! ### Lemma 6.1: `v = 42` (`g = 7`) base factor and balanced star arrays -/

private def stars_v42 (a : Fin 7) : RawStar (Fin (6 * 7)) 5 :=
  match a.val with
  | 0 => mkRawStar5 36 37 38 39 40 41
  | 1 => mkRawStar5 0 6 12 18 28 35
  | 2 => mkRawStar5 1 7 13 19 29 30
  | 3 => mkRawStar5 2 8 14 20 24 31
  | 4 => mkRawStar5 3 9 15 21 25 32
  | 5 => mkRawStar5 4 10 16 22 26 33
  | _ => mkRawStar5 5 11 17 23 27 34

private def edgeStart_v42 (a : Fin 7) : Fin 5 → Fin (6 * 7) :=
  match a.val with
  | 0 => vec5 36 36 36 36 36
  | 1 => vec5 0 0 0 28 35
  | 2 => vec5 1 1 1 29 30
  | 3 => vec5 2 2 2 24 31
  | 4 => vec5 3 3 3 25 32
  | 5 => vec5 4 4 4 26 33
  | _ => vec5 5 5 5 27 34

private def cycDiff_v42 (a : Fin 7) : Fin 5 → ℕ :=
  match a.val with
  | 0 => vec5 1 2 3 4 5
  | 1 => vec5 6 12 18 14 7
  | 2 => vec5 6 12 18 14 13
  | 3 => vec5 6 12 18 20 13
  | 4 => vec5 6 12 18 20 13
  | 5 => vec5 6 12 18 20 13
  | _ => vec5 6 12 18 20 13

/-- The cyclic Part I base `5`-star factor on `Fin 42` (`g = 7`) consisting of `7` vertex-disjoint
`5`-stars avoiding the antipodal difference `21` and covering every multiple of `6` in
`{1, ..., 20}` across all six residue classes modulo `6`. -/
def baseFactor_v42 : PartIBaseFactor 7 where
  g_pos := by decide
  baseStars := stars_v42
  bijective_vertex := bijective_vertex_of_nodup stars_v42 (by decide)
  edgeStart := edgeStart_v42
  cycDiff := cycDiff_v42
  one_le_cycDiff := by decide
  cycDiff_lt := by decide
  edge_eq := edge_eq_of_val (by decide) stars_v42 edgeStart_v42 cycDiff_v42 (by decide)
  injective_res_diff := injective_res_diff_of_nodup edgeStart_v42 cycDiff_v42 (by decide)
  covers_mul_six := covers_mul_six_of_fin edgeStart_v42 cycDiff_v42 (by decide)

private def t1_v42_0 (r : Fin 2) : Fin 5 → Option ℕ :=
  match r.val with
  | 0 => someRow5 1 2 3 4 5
  | _ => partRow2 13 20

private def t2_v42_0 (r : Fin 2) : Fin 5 → ℕ :=
  match r.val with
  | 0 => vec5 7 8 9 10 11
  | _ => vec5 19 14 15 16 17

private def t1_v42_123 (_ : Fin 1) : Fin 5 → Option ℕ :=
  partRow2 13 20

private def t2_v42_123 (r : Fin 3) : Fin 5 → ℕ :=
  match r.val with
  | 0 => vec5 1 2 3 4 5
  | 1 => vec5 7 8 9 10 11
  | _ => vec5 19 14 15 16 17

private def t1_v42_4 (_ : Fin 1) : Fin 5 → Option ℕ :=
  partRow2 13 14

private def t2_v42_4 (r : Fin 3) : Fin 5 → ℕ :=
  match r.val with
  | 0 => vec5 1 2 3 4 5
  | 1 => vec5 7 8 9 10 11
  | _ => vec5 19 20 15 16 17

private def t1_v42_5 (_ : Fin 1) : Fin 5 → Option ℕ :=
  partRow2 7 14

private def t2_v42_5 (r : Fin 3) : Fin 5 → ℕ :=
  match r.val with
  | 0 => vec5 1 2 3 4 5
  | 1 => vec5 13 8 9 10 11
  | _ => vec5 19 20 15 16 17

/-- The six balanced star arrays `T₀, ..., T₅` associated with `baseFactor_v42` (`v = 42`). -/
def balancedStarArrays_v42 : (i : Fin 6) → BalancedStarArray baseFactor_v42 i
  | ⟨0, _⟩ => mkBalancedStarArray baseFactor_v42 0 2 2 1 t1_v42_0 t2_v42_0
  | ⟨1, _⟩ => mkBalancedStarArray baseFactor_v42 1 1 3 0 t1_v42_123 t2_v42_123
  | ⟨2, _⟩ => mkBalancedStarArray baseFactor_v42 2 1 3 0 t1_v42_123 t2_v42_123
  | ⟨3, _⟩ => mkBalancedStarArray baseFactor_v42 3 1 3 0 t1_v42_123 t2_v42_123
  | ⟨4, _⟩ => mkBalancedStarArray baseFactor_v42 4 1 3 0 t1_v42_4 t2_v42_4
  | ⟨5, _⟩ => mkBalancedStarArray baseFactor_v42 5 1 3 0 t1_v42_5 t2_v42_5
  | ⟨_ + 6, h⟩ => absurd h (by omega)

/-! ### Lemma 6.2: `v = 102` (`g = 17`) base factor and balanced star arrays -/

private def stars_v102 (a : Fin 17) : RawStar (Fin (6 * 17)) 5 :=
  match a.val with
  | 0 => mkRawStar5 0 6 12 18 24 30
  | 1 => mkRawStar5 1 7 13 19 25 31
  | 2 => mkRawStar5 2 8 14 20 26 32
  | 3 => mkRawStar5 3 9 15 21 27 33
  | 4 => mkRawStar5 4 10 16 22 28 34
  | 5 => mkRawStar5 5 11 17 23 29 35
  | 6 => mkRawStar5 36 72 78 84 94 101
  | 7 => mkRawStar5 37 73 79 85 95 96
  | 8 => mkRawStar5 38 74 80 86 90 97
  | 9 => mkRawStar5 39 75 81 87 91 98
  | 10 => mkRawStar5 40 76 82 88 92 99
  | 11 => mkRawStar5 41 77 83 89 93 100
  | 12 => mkRawStar5 42 49 50 51 52 53
  | 13 => mkRawStar5 43 54 56 57 58 59
  | 14 => mkRawStar5 44 60 61 63 64 65
  | 15 => mkRawStar5 45 66 67 68 70 71
  | _ => mkRawStar5 46 47 48 55 62 69

private def edgeStart_v102 (a : Fin 17) : Fin 5 → Fin (6 * 17) :=
  match a.val with
  | 0 => vec5 0 0 0 0 0
  | 1 => vec5 1 1 1 1 1
  | 2 => vec5 2 2 2 2 2
  | 3 => vec5 3 3 3 3 3
  | 4 => vec5 4 4 4 4 4
  | 5 => vec5 5 5 5 5 5
  | 6 => vec5 36 36 36 94 101
  | 7 => vec5 37 37 37 95 96
  | 8 => vec5 38 38 38 90 97
  | 9 => vec5 39 39 39 91 98
  | 10 => vec5 40 40 40 92 99
  | 11 => vec5 41 41 41 93 100
  | 12 => vec5 42 42 42 42 42
  | 13 => vec5 43 43 43 43 43
  | 14 => vec5 44 44 44 44 44
  | 15 => vec5 45 45 45 45 45
  | _ => vec5 46 46 46 46 46

private def cycDiff_v102 (a : Fin 17) : Fin 5 → ℕ :=
  match a.val with
  | 0 => vec5 6 12 18 24 30
  | 1 => vec5 6 12 18 24 30
  | 2 => vec5 6 12 18 24 30
  | 3 => vec5 6 12 18 24 30
  | 4 => vec5 6 12 18 24 30
  | 5 => vec5 6 12 18 24 30
  | 6 => vec5 36 42 48 44 37
  | 7 => vec5 36 42 48 44 43
  | 8 => vec5 36 42 48 50 43
  | 9 => vec5 36 42 48 50 43
  | 10 => vec5 36 42 48 50 43
  | 11 => vec5 36 42 48 50 43
  | 12 => vec5 7 8 9 10 11
  | 13 => vec5 11 13 14 15 16
  | 14 => vec5 16 17 19 20 21
  | 15 => vec5 21 22 23 25 26
  | _ => vec5 1 2 9 16 23

/-- The cyclic Part I base `5`-star factor on `Fin 102` (`g = 17`) consisting of `17`
vertex-disjoint `5`-stars avoiding the antipodal difference `51` and covering every multiple of `6`
in `{1, ..., 50}` across all six residue classes modulo `6`. -/
def baseFactor_v102 : PartIBaseFactor 17 where
  g_pos := by decide
  baseStars := stars_v102
  bijective_vertex := bijective_vertex_of_nodup stars_v102 (by decide)
  edgeStart := edgeStart_v102
  cycDiff := cycDiff_v102
  one_le_cycDiff := by decide
  cycDiff_lt := by decide
  edge_eq := edge_eq_of_val (by decide) stars_v102 edgeStart_v102 cycDiff_v102 (by decide)
  injective_res_diff := injective_res_diff_of_nodup edgeStart_v102 cycDiff_v102 (by decide)
  covers_mul_six := covers_mul_six_of_fin edgeStart_v102 cycDiff_v102 (by decide)

private def t1_v102_0 (r : Fin 2) : Fin 5 → Option ℕ :=
  match r.val with
  | 0 => someRow5 7 8 9 10 11
  | _ => partRow2 43 50

private def t2_v102_0 (r : Fin 7) : Fin 5 → ℕ :=
  match r.val with
  | 0 => vec5 1 2 3 4 5
  | 1 => vec5 13 14 15 16 17
  | 2 => vec5 19 20 21 22 23
  | 3 => vec5 25 26 27 28 29
  | 4 => vec5 31 32 33 34 35
  | 5 => vec5 37 38 39 40 41
  | _ => vec5 49 44 45 46 47

private def t1_v102_1 (r : Fin 2) : Fin 5 → Option ℕ :=
  match r.val with
  | 0 => someRow5 13 14 15 16 11
  | _ => partRow2 43 50

private def t2_v102_1 (r : Fin 7) : Fin 5 → ℕ :=
  match r.val with
  | 0 => vec5 1 2 3 4 5
  | 1 => vec5 7 8 9 10 17
  | 2 => vec5 19 20 21 22 23
  | 3 => vec5 25 26 27 28 29
  | 4 => vec5 31 32 33 34 35
  | 5 => vec5 37 38 39 40 41
  | _ => vec5 49 44 45 46 47

private def t1_v102_2 (r : Fin 2) : Fin 5 → Option ℕ :=
  match r.val with
  | 0 => someRow5 19 20 21 16 17
  | _ => partRow2 43 50

private def t2_v102_2 (r : Fin 7) : Fin 5 → ℕ :=
  match r.val with
  | 0 => vec5 1 2 3 4 5
  | 1 => vec5 7 8 9 10 11
  | 2 => vec5 13 14 15 22 23
  | 3 => vec5 25 26 27 28 29
  | 4 => vec5 31 32 33 34 35
  | 5 => vec5 37 38 39 40 41
  | _ => vec5 49 44 45 46 47

private def t1_v102_3 (r : Fin 2) : Fin 5 → Option ℕ :=
  match r.val with
  | 0 => someRow5 25 26 21 22 23
  | _ => partRow2 43 50

private def t2_v102_3 (r : Fin 7) : Fin 5 → ℕ :=
  match r.val with
  | 0 => vec5 1 2 3 4 5
  | 1 => vec5 7 8 9 10 11
  | 2 => vec5 13 14 15 16 17
  | 3 => vec5 19 20 27 28 29
  | 4 => vec5 31 32 33 34 35
  | 5 => vec5 37 38 39 40 41
  | _ => vec5 49 44 45 46 47

private def t1_v102_4 (r : Fin 2) : Fin 5 → Option ℕ :=
  match r.val with
  | 0 => someRow5 1 2 9 16 23
  | _ => partRow2 43 44

private def t2_v102_4 (r : Fin 7) : Fin 5 → ℕ :=
  match r.val with
  | 0 => vec5 7 8 3 4 5
  | 1 => vec5 13 14 15 10 11
  | 2 => vec5 19 20 21 22 17
  | 3 => vec5 25 26 27 28 29
  | 4 => vec5 31 32 33 34 35
  | 5 => vec5 37 38 39 40 41
  | _ => vec5 49 50 45 46 47

private def t1_v102_5 (_ : Fin 1) : Fin 5 → Option ℕ :=
  partRow2 37 44

private def t2_v102_5 (r : Fin 8) : Fin 5 → ℕ :=
  match r.val with
  | 0 => vec5 1 2 3 4 5
  | 1 => vec5 7 8 9 10 11
  | 2 => vec5 13 14 15 16 17
  | 3 => vec5 19 20 21 22 23
  | 4 => vec5 25 26 27 28 29
  | 5 => vec5 31 32 33 34 35
  | 6 => vec5 43 38 39 40 41
  | _ => vec5 49 50 45 46 47

/-- The six balanced star arrays `T₀, ..., T₅` associated with `baseFactor_v102` (`v = 102`). -/
def balancedStarArrays_v102 : (i : Fin 6) → BalancedStarArray baseFactor_v102 i
  | ⟨0, _⟩ => mkBalancedStarArray baseFactor_v102 0 2 7 1 t1_v102_0 t2_v102_0
  | ⟨1, _⟩ => mkBalancedStarArray baseFactor_v102 1 2 7 1 t1_v102_1 t2_v102_1
  | ⟨2, _⟩ => mkBalancedStarArray baseFactor_v102 2 2 7 1 t1_v102_2 t2_v102_2
  | ⟨3, _⟩ => mkBalancedStarArray baseFactor_v102 3 2 7 1 t1_v102_3 t2_v102_3
  | ⟨4, _⟩ => mkBalancedStarArray baseFactor_v102 4 2 7 1 t1_v102_4 t2_v102_4
  | ⟨5, _⟩ => mkBalancedStarArray baseFactor_v102 5 1 8 0 t1_v102_5 t2_v102_5
  | ⟨_ + 6, h⟩ => absurd h (by omega)

/-! ### Lemma 6.3: Direct `6`-factor `5`-star decomposition for `v = 12` -/

private abbrev G12 : SimpleGraph (Fin 12) :=
  completeGraph (Fin 12) \ (antipodalSubgraph 12).spanningCoe

private theorem g12_adj_iff (u w : Fin 12) :
    G12.Adj u w ↔ u ≠ w ∧ (u.val + 6) % 12 ≠ w.val := by
  rw [G12, sdiff_adj, Subgraph.spanningCoe_adj, adj_antipodalSubgraph]
  have heven : Even 12 := ⟨6, rfl⟩
  exact ⟨fun ⟨hne, hnot⟩ ↦ ⟨hne, fun hmod ↦ hnot ⟨heven, hne, hmod⟩⟩,
    fun ⟨hne, hmod⟩ ↦ ⟨hne, fun ⟨_, _, h⟩ ↦ hmod h⟩⟩

private def rawStar_v12 (j : Fin 6) (a : Fin 2) : RawStar (Fin 12) 5 where
  center := ⟨(j.val + 6 * a.val) % 12, Nat.mod_lt _ (by decide)⟩
  leaves k := ⟨(j.val + 6 * a.val + k.val + 1) % 12, Nat.mod_lt _ (by decide)⟩

private theorem bijective_rawStar_v12 (j : Fin 6) :
    Function.Bijective (fun p : Fin 2 × (Unit ⊕ Fin 5) ↦ (rawStar_v12 j p.1).vertex p.2) := by
  have hn : ∀ j : Fin 6,
      ((allStarSlots 2).map (fun p ↦ starVertexVal (rawStar_v12 j p.1) p.2)).Nodup := by decide
  exact bijective_vertex_of_nodup (g := 2) (rawStar_v12 j) (hn j)

private theorem adj_rawStar_v12 (j : Fin 6) (a : Fin 2) (k : Fin 5) :
    G12.Adj (rawStar_v12 j a).center ((rawStar_v12 j a).leaves k) := by
  rw [g12_adj_iff]
  revert j a k
  decide

private def allV12EdgeSlots : List ((Fin 6 × Fin 2) × Fin 5) :=
  (allGridSlots 6 2).flatMap fun qa ↦ (List.finRange 5).map fun k ↦ (qa, k)

private theorem mem_allV12EdgeSlots (x : (Fin 6 × Fin 2) × Fin 5) : x ∈ allV12EdgeSlots := by
  rw [allV12EdgeSlots, List.mem_flatMap]
  exact ⟨x.1, mem_allGridSlots x.1, List.mem_map.mpr ⟨x.2, List.mem_finRange x.2, rfl⟩⟩

private def v12Edge (x : (Fin 6 × Fin 2) × Fin 5) : Sym2 (Fin 12) :=
  s((rawStar_v12 x.1.1 x.1.2).center, (rawStar_v12 x.1.1 x.1.2).leaves x.2)

private theorem injective_v12Edge : Function.Injective v12Edge := by
  have hn : (allV12EdgeSlots.map v12Edge).Nodup := by decide
  exact fun x y hxy ↦
    nodup_map_injOn v12Edge hn (mem_allV12EdgeSlots x) (mem_allV12EdgeSlots y) hxy

private theorem covers_g12_edges (u w : Fin 12) (hne : u ≠ w)
    (hnantip : (u.val + 6) % 12 ≠ w.val) :
    ∃ (j : Fin 6) (a : Fin 2) (k : Fin 5), v12Edge ((j, a), k) = s(u, w) := by
  revert u w hne hnantip
  decide

/-- The graph `K₁₂ - I` (with `I = antipodalSubgraph 12`) admits a resolvable decomposition into
`6` uniform `5`-star factors. -/
theorem starFactorDecomp_v12 :
    IsStarFactorDecomposition 5 (completeGraph (Fin 12) \ (antipodalSubgraph 12).spanningCoe) := by
  have hfac : ∀ j : Fin 6, ∃ hs : ∀ a : Fin 2, (rawStar_v12 j a).IsEmbeddedIn G12,
      IsUniformFactor G12 (starModel 5) (fun a ↦ (rawStar_v12 j a).toSubgraph G12 (hs a)) :=
    fun j ↦ isUniformFactor_of_bijective_stars G12 (rawStar_v12 j)
      (bijective_rawStar_v12 j) (adj_rawStar_v12 j)
  choose hs hUniform using hfac
  rw [isStarFactorDecomposition_iff]
  refine ⟨6, fun _ ↦ Fin 2, fun j a ↦ (rawStar_v12 j a).toSubgraph G12 (hs j a), hUniform, ?_⟩
  rw [isSubgraphDecomposition_iff]
  refine ⟨?_, ?_⟩
  · intro ⟨j₁, a₁⟩ ⟨j₂, a₂⟩ hne
    rw [Set.disjoint_left]
    intro e he₁ he₂
    rw [RawStar.edgeSet_toSubgraph] at he₁ he₂
    obtain ⟨k₁, rfl⟩ := he₁
    obtain ⟨k₂, hk₂⟩ := he₂
    have hv : v12Edge ((j₁, a₁), k₁) = v12Edge ((j₂, a₂), k₂) := hk₂.symm
    have heq := injective_v12Edge hv
    rcases Prod.mk.inj heq with ⟨hqa, -⟩
    rcases Prod.mk.inj hqa with ⟨rfl, rfl⟩
    exact hne rfl
  · apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun q ↦ Subgraph.edgeSet_subset _
    · intro e he
      induction e using Sym2.ind with
      | _ u w =>
        rw [mem_edgeSet, g12_adj_iff] at he
        obtain ⟨j, a, k, hk⟩ := covers_g12_edges u w he.1 he.2
        rw [Set.mem_iUnion]
        refine ⟨⟨j, a⟩, ?_⟩
        rw [RawStar.edgeSet_toSubgraph]
        exact ⟨k, hk⟩

/-- When `v = 12`, there exists a `1`-factor `I` of `K₁₂` and a decomposition of `K₁₂ - I` into
`5`-star factors. -/
theorem decomp_v12 : HasKvMinusIDecomp 5 12 := by
  rw [hasKvMinusIDecomp_iff]
  exact ⟨antipodalSubgraph 12, isPerfectMatching_antipodalSubgraph ⟨6, rfl⟩, starFactorDecomp_v12⟩

end Papers.arxiv_2312_09371
