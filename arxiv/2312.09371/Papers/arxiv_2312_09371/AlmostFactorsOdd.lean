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

public import Papers.arxiv_2312_09371.AlmostFactorBase

/-!
# Almost $5$-Star Factors with Odd $t \in \{1, 3, 5\}$

This module formalizes Section 3.1 (Lemmas 3.1, 3.2, and 3.3) of Jehyun Lee and Melissa Keranen,
*Uniformly resolvable decompositions of $K_v - I$ into $5$-stars* (`arXiv:2312.09371v1`), under
standard Lean axioms:

- `Papers.arxiv_2312_09371.blueprint_t1`, `Papers.arxiv_2312_09371.almost_factor_t1`:
  almost `5`-star factors with `t = 1` on `30m + 7` vertices for `m ≥ 1`.
- `Papers.arxiv_2312_09371.blueprint_t3`, `Papers.arxiv_2312_09371.almost_factor_t3`:
  almost `5`-star factors with `t = 3` on `30m + 27` vertices for `m ≥ 0`.
- `Papers.arxiv_2312_09371.blueprint_t5`, `Papers.arxiv_2312_09371.almost_factor_t5`:
  almost `5`-star factors with `t = 5` on `30m + 17` vertices for `m ≥ 1`.

## Main declarations

- `Papers.arxiv_2312_09371.blueprint_t1`
- `Papers.arxiv_2312_09371.almost_factor_t1`
- `Papers.arxiv_2312_09371.blueprint_t3`
- `Papers.arxiv_2312_09371.almost_factor_t3`
- `Papers.arxiv_2312_09371.blueprint_t5`
- `Papers.arxiv_2312_09371.almost_factor_t5`

## Source correspondence

- `main.tex` (`arXiv:2312.09371v1`), Section 3.1, lines 185–486.

## Formalization Notes

In the even-`m` case of Lemma 3.2 (`t = 3`, `g = 30m + 27`), the internal choices of the mixed
star `M` and little prime star `L` are shifted so that `L` uses forward differences `15m + 8` and
`15m + 12` rather than `15m + 13`, ensuring all lifted Part I edges avoid the antipodal
`1`-factor `I` while preserving the exact statement of Lemma 3.2; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_09371

open SimpleGraph

/-! ### Shared odd-`t` blueprint combinators -/

private abbrev StarLtG (g c l₀ l₁ l₂ l₃ l₄ : ℕ) : Prop :=
  c < g ∧ l₀ < g ∧ l₁ < g ∧ l₂ < g ∧ l₃ < g ∧ l₄ < g

private abbrev LeavesDistinct (l₀ l₁ l₂ l₃ l₄ : ℕ) : Prop :=
  l₀ ≠ l₁ ∧ l₀ ≠ l₂ ∧ l₀ ≠ l₃ ∧ l₀ ≠ l₄ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₁ ≠ l₄ ∧
    l₂ ≠ l₃ ∧ l₂ ≠ l₄ ∧ l₃ ≠ l₄

private abbrev PureDiffOk (g A d : ℕ) : Prop :=
  (6 * A < d ∨ d % 6 = 0) ∧ 1 ≤ d ∧ d ≤ (g - 1) / 2

private def mkStar5 {g : ℕ} (c l₀ l₁ l₂ l₃ l₄ : ℕ)
    (h : StarLtG g c l₀ l₁ l₂ l₃ l₄) : RawStar (Fin g) 5 where
  center := ⟨c, h.1⟩
  leaves k := ⟨if k.val = 0 then l₀ else if k.val = 1 then l₁ else if k.val = 2 then l₂
    else if k.val = 3 then l₃ else l₄, by split_ifs <;> omega⟩

private theorem mkStar5_center_lt {g : ℕ} {c l₀ l₁ l₂ l₃ l₄ : ℕ} (h : StarLtG g c l₀ l₁ l₂ l₃ l₄)
    (hlt : c < l₀ ∧ c < l₁ ∧ c < l₂ ∧ c < l₃ ∧ c < l₄) (k : Fin 5) :
    (mkStar5 c l₀ l₁ l₂ l₃ l₄ h).center < (mkStar5 c l₀ l₁ l₂ l₃ l₄ h).leaves k := by
  change c < ((mkStar5 c l₀ l₁ l₂ l₃ l₄ h).leaves k).val
  dsimp only [mkStar5]; split_ifs <;> omega

private theorem mkStar5_leaves_inj {g : ℕ} {c l₀ l₁ l₂ l₃ l₄ : ℕ} (h : StarLtG g c l₀ l₁ l₂ l₃ l₄)
    (hneq : LeavesDistinct l₀ l₁ l₂ l₃ l₄) :
    Function.Injective (fun k : Fin 5 ↦ ((mkStar5 c l₀ l₁ l₂ l₃ l₄ h).leaves k).val) := by
  intro k₁ k₂ heq; have := k₁.isLt; have := k₂.isLt; dsimp only [mkStar5] at heq
  exact Fin.ext (by split_ifs at heq <;> omega)

private theorem mkStar5_leaves_ne {g : ℕ} {c l₀ l₁ l₂ l₃ l₄ w : ℕ}
    (h : StarLtG g c l₀ l₁ l₂ l₃ l₄) (hne : w ≠ l₀ ∧ w ≠ l₁ ∧ w ≠ l₂ ∧ w ≠ l₃ ∧ w ≠ l₄)
    (k : Fin 5) : w ≠ ((mkStar5 c l₀ l₁ l₂ l₃ l₄ h).leaves k).val := by
  dsimp only [mkStar5]; split_ifs <;> omega

private theorem mkStar5_leaves_ne_symm {g : ℕ} {c l₀ l₁ l₂ l₃ l₄ w : ℕ}
    (h : StarLtG g c l₀ l₁ l₂ l₃ l₄) (hne : l₀ ≠ w ∧ l₁ ≠ w ∧ l₂ ≠ w ∧ l₃ ≠ w ∧ l₄ ≠ w)
    (k : Fin 5) : ((mkStar5 c l₀ l₁ l₂ l₃ l₄ h).leaves k).val ≠ w := by
  dsimp only [mkStar5]; split_ifs <;> omega

private theorem mkStar5_mixed_vertex_inj {g t : ℕ} {c l₀ l₁ l₂ l₃ l₄ : ℕ}
    (h : StarLtG g c l₀ l₁ l₂ l₃ l₄) (hlt : c < l₀ ∧ c < l₁ ∧ c < l₂ ∧ c < l₃ ∧ c < l₄)
    (hneq : LeavesDistinct l₀ l₁ l₂ l₃ l₄) :
    Function.Injective (fun p : Fin (t % 2) × (Unit ⊕ Fin 5) ↦
      (mkStar5 c l₀ l₁ l₂ l₃ l₄ h).vertex p.2) := by
  rintro ⟨m₁, ⟨⟩ | k₁⟩ ⟨m₂, ⟨⟩ | k₂⟩ heq <;> have hv := congrArg Fin.val heq <;>
    simp only [RawStar.vertex_inl, RawStar.vertex_inr] at hv
  · have hm : m₁.val = m₂.val := by have := m₁.isLt; have := m₂.isLt; omega
    exact Prod.ext (Fin.ext hm) rfl
  · exact absurd hv (ne_of_lt (mkStar5_center_lt h hlt k₂))
  · exact absurd hv.symm (ne_of_lt (mkStar5_center_lt h hlt k₁))
  · have hm : m₁.val = m₂.val := by have := m₁.isLt; have := m₂.isLt; omega
    exact Prod.ext (Fin.ext hm) (congrArg Sum.inr (mkStar5_leaves_inj h hneq hv))

private theorem mkStar5_pure_range {g A : ℕ} {c l₀ l₁ l₂ l₃ l₄ : ℕ}
    (h : StarLtG g c l₀ l₁ l₂ l₃ l₄)
    (hr : PureDiffOk g A (l₀ - c) ∧ PureDiffOk g A (l₁ - c) ∧ PureDiffOk g A (l₂ - c))
    (k : Fin 3) :
    PureDiffOk g A (((mkStar5 c l₀ l₁ l₂ l₃ l₄ h).leaves ⟨k.val, by have := k.isLt; omega⟩).val -
      (mkStar5 c l₀ l₁ l₂ l₃ l₄ h).center.val) := by
  have := k.isLt; dsimp only [mkStar5, PureDiffOk]; split_ifs <;> omega

private theorem mkStar5_pure_inj {g t : ℕ} {c l₀ l₁ l₂ l₃ l₄ : ℕ}
    (h : StarLtG g c l₀ l₁ l₂ l₃ l₄) (hlt : c < l₀ ∧ c < l₁ ∧ c < l₂ ∧ c < l₃ ∧ c < l₄)
    (hneq : LeavesDistinct l₀ l₁ l₂ l₃ l₄) :
    Function.Injective (fun p : Fin (t % 2) × Fin 3 ↦
      ((mkStar5 c l₀ l₁ l₂ l₃ l₄ h).leaves ⟨p.2.val, by have := p.2.isLt; omega⟩).val -
        (mkStar5 c l₀ l₁ l₂ l₃ l₄ h).center.val) := by
  rintro ⟨m₁, k₁⟩ ⟨m₂, k₂⟩ heq
  have hm : m₁.val = m₂.val := by have := m₁.isLt; have := m₂.isLt; omega
  have := k₁.isLt; have := k₂.isLt; dsimp only [mkStar5] at heq
  have hk : k₁.val = k₂.val := by split_ifs at heq <;> omega
  exact Prod.ext (Fin.ext hm) (Fin.ext hk)

private theorem mkStar5_pure_diff_ne {g : ℕ} {c l₀ l₁ l₂ l₃ l₄ d : ℕ}
    (h : StarLtG g c l₀ l₁ l₂ l₃ l₄) (hd : d ≠ l₀ - c ∧ d ≠ l₁ - c ∧ d ≠ l₂ - c) (k : Fin 3) :
    d ≠ ((mkStar5 c l₀ l₁ l₂ l₃ l₄ h).leaves ⟨k.val, by have := k.isLt; omega⟩).val -
      (mkStar5 c l₀ l₁ l₂ l₃ l₄ h).center.val := by
  have := k.isLt; dsimp only [mkStar5]; split_ifs <;> omega

private theorem mkStar5_prime_range {g lo hi : ℕ} {c l₀ l₁ l₂ l₃ l₄ : ℕ}
    (h : StarLtG g c l₀ l₁ l₂ l₃ l₄)
    (hr : (hi - lo < l₃ - c ∧ l₃ - c ≤ (g - 1) / 2) ∧ (hi - lo < l₄ - c ∧ l₄ - c ≤ (g - 1) / 2))
    (k : Fin 2) :
    hi - lo < ((mkStar5 c l₀ l₁ l₂ l₃ l₄ h).leaves ⟨k.val + 3, by have := k.isLt; omega⟩).val -
      (mkStar5 c l₀ l₁ l₂ l₃ l₄ h).center.val ∧
    ((mkStar5 c l₀ l₁ l₂ l₃ l₄ h).leaves ⟨k.val + 3, by have := k.isLt; omega⟩).val -
      (mkStar5 c l₀ l₁ l₂ l₃ l₄ h).center.val ≤ (g - 1) / 2 := by
  have := k.isLt; dsimp only [mkStar5]; split_ifs <;> first | contradiction | omega

private theorem mkStar5_prime_inj {g t : ℕ} {c l₀ l₁ l₂ l₃ l₄ : ℕ}
    (h : StarLtG g c l₀ l₁ l₂ l₃ l₄) (hlt : c < l₀ ∧ c < l₁ ∧ c < l₂ ∧ c < l₃ ∧ c < l₄)
    (hneq : LeavesDistinct l₀ l₁ l₂ l₃ l₄) :
    Function.Injective (fun p : Fin (t % 2) × Fin 2 ↦
      ((mkStar5 c l₀ l₁ l₂ l₃ l₄ h).leaves ⟨p.2.val + 3, by have := p.2.isLt; omega⟩).val -
        (mkStar5 c l₀ l₁ l₂ l₃ l₄ h).center.val) := by
  rintro ⟨m₁, k₁⟩ ⟨m₂, k₂⟩ heq
  have hm : m₁.val = m₂.val := by have := m₁.isLt; have := m₂.isLt; omega
  have := k₁.isLt; have := k₂.isLt; dsimp only [mkStar5] at heq
  have hk : k₁.val = k₂.val := by split_ifs at heq <;> first | contradiction | omega
  exact Prod.ext (Fin.ext hm) (Fin.ext hk)

private theorem mkStar5_prime_diff_ne {g : ℕ} {c l₀ l₁ l₂ l₃ l₄ d : ℕ}
    (h : StarLtG g c l₀ l₁ l₂ l₃ l₄) (hd : l₃ - c ≠ d ∧ l₄ - c ≠ d) (k : Fin 2) :
    ((mkStar5 c l₀ l₁ l₂ l₃ l₄ h).leaves ⟨k.val + 3, by have := k.isLt; omega⟩).val -
      (mkStar5 c l₀ l₁ l₂ l₃ l₄ h).center.val ≠ d := by
  have := k.isLt; dsimp only [mkStar5]; split_ifs <;> first | contradiction | omega

private def iso3 {g : ℕ} (x₀ x₁ x₂ : ℕ) (h : x₀ < g ∧ x₁ < g ∧ x₂ < g) (r : Fin 3) : Fin g :=
  ⟨if r.val = 0 then x₀ else if r.val = 1 then x₁ else x₂, by split_ifs <;> omega⟩

private theorem iso3_strictMono {g : ℕ} {x₀ x₁ x₂ : ℕ} (h : x₀ < g ∧ x₁ < g ∧ x₂ < g)
    (hlt : x₀ < x₁ ∧ x₁ < x₂) : StrictMono (iso3 x₀ x₁ x₂ h) := by
  intro a b hab; have ha : a.val < b.val := hab; have := a.isLt; have := b.isLt
  change (iso3 x₀ x₁ x₂ h a).val < (iso3 x₀ x₁ x₂ h b).val; dsimp only [iso3]; split_ifs <;> omega

private def iso5 {g : ℕ} (x₀ x₁ x₂ x₃ x₄ : ℕ)
    (h : x₀ < g ∧ x₁ < g ∧ x₂ < g ∧ x₃ < g ∧ x₄ < g) (r : Fin 5) : Fin g :=
  ⟨if r.val = 0 then x₀ else if r.val = 1 then x₁ else if r.val = 2 then x₂
    else if r.val = 3 then x₃ else x₄, by split_ifs <;> omega⟩

private theorem iso5_strictMono {g : ℕ} {x₀ x₁ x₂ x₃ x₄ : ℕ}
    (h : x₀ < g ∧ x₁ < g ∧ x₂ < g ∧ x₃ < g ∧ x₄ < g)
    (hlt : x₀ < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < x₄) : StrictMono (iso5 x₀ x₁ x₂ x₃ x₄ h) := by
  intro a b hab; have ha : a.val < b.val := hab; have := a.isLt; have := b.isLt
  change (iso5 x₀ x₁ x₂ x₃ x₄ h a).val < (iso5 x₀ x₁ x₂ x₃ x₄ h b).val
  dsimp only [iso5]; split_ifs <;> omega

private theorem iso_prime_diff_inj {g t : ℕ} {isoVerts : Fin t → Fin g}
    (hiso_mono : StrictMono isoVerts) :
    Function.Injective (fun r : Fin (t - 1) ↦
      (isoVerts ⟨r.val + 1, by have := r.isLt; omega⟩).val -
        (isoVerts ⟨0, by have := r.isLt; omega⟩).val) := by
  intro r₁ r₂ h; dsimp only at h
  have h1 : (isoVerts ⟨0, by have := r₁.isLt; omega⟩).val <
      (isoVerts ⟨r₁.val + 1, by have := r₁.isLt; omega⟩).val :=
    hiso_mono (by change (0 : ℕ) < r₁.val + 1; omega)
  have h2 : (isoVerts ⟨0, by have := r₂.isLt; omega⟩).val <
      (isoVerts ⟨r₂.val + 1, by have := r₂.isLt; omega⟩).val :=
    hiso_mono (by change (0 : ℕ) < r₂.val + 1; omega)
  have heq : (⟨r₁.val + 1, by have := r₁.isLt; omega⟩ : Fin t) =
      ⟨r₂.val + 1, by have := r₂.isLt; omega⟩ :=
    hiso_mono.injective (Fin.ext (by omega))
  injection heq with hv; exact Fin.ext (by omega)

private theorem injective_sum_elim {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) (hdisj : ∀ a b, f a ≠ g b) :
    Function.Injective (Sum.elim f g) := by
  rintro (a₁ | b₁) (a₂ | b₂) h
  · exact congrArg Sum.inl (hf h)
  · exact absurd h (hdisj a₁ b₂)
  · exact absurd h.symm (hdisj a₂ b₁)
  · exact congrArg Sum.inr (hg h)

private theorem p1PureStars_diff_spec {g A : ℕ} (hA : 6 * A ≤ g) (a : Fin A) (k : Fin 5) :
    1 ≤ ((p1PureStars A hA a).leaves k).val - ((p1PureStars A hA a).center).val ∧
    ((p1PureStars A hA a).leaves k).val - ((p1PureStars A hA a).center).val ≤ 6 * A ∧
    (((p1PureStars A hA a).leaves k).val - ((p1PureStars A hA a).center).val) % 6 ≠ 0 :=
  (mem_diff_p1PureStars_iff hA _).mp ⟨(a, k), rfl⟩

private def appendPureStars {g A B nPure : ℕ} (hAB : A + B = nPure) (hA : 6 * A ≤ g)
    (S₂ : Fin B → RawStar (Fin g) 5) (idx : Fin nPure) : RawStar (Fin g) 5 :=
  if h : idx.val < A then p1PureStars A hA ⟨idx.val, h⟩
  else S₂ ⟨idx.val - A, by have := idx.isLt; omega⟩

private theorem appendPureStars_of_lt {g A B nPure : ℕ} (hAB : A + B = nPure) (hA : 6 * A ≤ g)
    (S₂ : Fin B → RawStar (Fin g) 5) (idx : Fin nPure) (h : idx.val < A) :
    appendPureStars hAB hA S₂ idx = p1PureStars A hA ⟨idx.val, h⟩ := by
  dsimp [appendPureStars]; split_ifs; rfl

private theorem appendPureStars_of_ge {g A B nPure : ℕ} (hAB : A + B = nPure) (hA : 6 * A ≤ g)
    (S₂ : Fin B → RawStar (Fin g) 5) (idx : Fin nPure) (h : ¬ idx.val < A) :
    appendPureStars hAB hA S₂ idx = S₂ ⟨idx.val - A, by have := idx.isLt; omega⟩ := by
  dsimp [appendPureStars]; split_ifs; rfl

private theorem appendPureStars_center_lt {g A B nPure : ℕ} (hAB : A + B = nPure) (hA : 6 * A ≤ g)
    (S₂ : Fin B → RawStar (Fin g) 5) (hS2_lt : ∀ b k, ((S₂ b).center).val < ((S₂ b).leaves k).val)
    (idx : Fin nPure) (k : Fin 5) :
    (appendPureStars hAB hA S₂ idx).center < (appendPureStars hAB hA S₂ idx).leaves k := by
  by_cases h : idx.val < A
  · rw [appendPureStars_of_lt hAB hA S₂ idx h]; exact center_lt_leaves_p1PureStars hA _ k
  · rw [appendPureStars_of_ge hAB hA S₂ idx h]; exact hS2_lt _ k

private theorem appendPureStars_vertex_inj {g A B nPure : ℕ} (hAB : A + B = nPure) (hA : 6 * A ≤ g)
    (S₂ : Fin B → RawStar (Fin g) 5) (hS2_lt : ∀ b k, ((S₂ b).center).val < ((S₂ b).leaves k).val)
    (hge_S2 : ∀ b, 6 * A ≤ ((S₂ b).center).val)
    (hS2_c_disj : ∀ b₁ b₂ k, (((S₂ b₁).center).val = ((S₂ b₂).center).val → b₁.val = b₂.val) ∧
      ((S₂ b₁).center).val ≠ ((S₂ b₂).leaves k).val)
    (hS2_ll : ∀ b₁ k₁ b₂ k₂, ((S₂ b₁).leaves k₁).val = ((S₂ b₂).leaves k₂).val →
      b₁.val = b₂.val ∧ k₁.val = k₂.val) :
    Function.Injective
      (fun p : Fin nPure × (Unit ⊕ Fin 5) ↦ (appendPureStars hAB hA S₂ p.1).vertex p.2) := by
  have hge_v : ∀ b x, 6 * A ≤ ((S₂ b).vertex x).val := by
    rintro b (⟨⟩ | k)
    · simp only [RawStar.vertex_inl]; exact hge_S2 b
    · simp only [RawStar.vertex_inr]; exact le_trans (hge_S2 b) (le_of_lt (hS2_lt b k))
  rintro ⟨idx₁, x₁⟩ ⟨idx₂, x₂⟩ h
  have hv := congrArg Fin.val h; dsimp only at hv
  by_cases h₁ : idx₁.val < A <;> by_cases h₂ : idx₂.val < A
  · rw [appendPureStars_of_lt hAB hA S₂ idx₁ h₁, appendPureStars_of_lt hAB hA S₂ idx₂ h₂] at hv
    have hinj := injective_vertex_p1PureStars hA
      (a₁ := (⟨idx₁.val, h₁⟩, x₁)) (a₂ := (⟨idx₂.val, h₂⟩, x₂)) (Fin.ext hv)
    injection hinj with ha hx; injection ha with hval; exact Prod.ext (Fin.ext hval) hx
  · rw [appendPureStars_of_lt hAB hA S₂ idx₁ h₁, appendPureStars_of_ge hAB hA S₂ idx₂ h₂] at hv
    have := vertex_lt_p1PureStars hA ⟨idx₁.val, h₁⟩ x₁
    have := hge_v ⟨idx₂.val - A, by have := idx₂.isLt; omega⟩ x₂; omega
  · rw [appendPureStars_of_ge hAB hA S₂ idx₁ h₁, appendPureStars_of_lt hAB hA S₂ idx₂ h₂] at hv
    have := vertex_lt_p1PureStars hA ⟨idx₂.val, h₂⟩ x₂
    have := hge_v ⟨idx₁.val - A, by have := idx₁.isLt; omega⟩ x₁; omega
  · rw [appendPureStars_of_ge hAB hA S₂ idx₁ h₁, appendPureStars_of_ge hAB hA S₂ idx₂ h₂] at hv
    rcases x₁ with ⟨⟩ | k₁ <;> rcases x₂ with ⟨⟩ | k₂ <;>
      simp only [RawStar.vertex_inl, RawStar.vertex_inr] at hv
    · have hb := (hS2_c_disj _ _ 0).1 hv; dsimp only at hb
      have hval : idx₁.val = idx₂.val := by omega
      exact Prod.ext (Fin.ext hval) rfl
    · exact absurd hv (hS2_c_disj _ _ k₂).2
    · exact absurd hv.symm (hS2_c_disj _ _ k₁).2
    · obtain ⟨hb, hk⟩ := hS2_ll _ k₁ _ k₂ hv; dsimp only at hb
      have hval : idx₁.val = idx₂.val := by omega
      exact Prod.ext (Fin.ext hval) (congrArg Sum.inr (Fin.ext hk))

private theorem appendPureStars_disj_M_iso {g t A B nPure : ℕ} {mc ml₀ ml₁ ml₂ ml₃ ml₄ : ℕ}
    (hAB : A + B = nPure) (hA : 6 * A ≤ g) (hM_lt_g : StarLtG g mc ml₀ ml₁ ml₂ ml₃ ml₄)
    (hM_ge : 6 * A ≤ mc) (hM_lt : mc < ml₀ ∧ mc < ml₁ ∧ mc < ml₂ ∧ mc < ml₃ ∧ mc < ml₄)
    (S₂ : Fin B → RawStar (Fin g) 5) (isoVerts : Fin t → Fin g)
    (hge_iso : ∀ r, 6 * A ≤ (isoVerts r).val)
    (hS2_M_v : ∀ b k,
      let c := ((S₂ b).center).val; let l := ((S₂ b).leaves k).val
      (c ≠ mc ∧ c ≠ ml₀ ∧ c ≠ ml₁ ∧ c ≠ ml₂ ∧ c ≠ ml₃ ∧ c ≠ ml₄) ∧
      (l ≠ mc ∧ l ≠ ml₀ ∧ l ≠ ml₁ ∧ l ≠ ml₂ ∧ l ≠ ml₃ ∧ l ≠ ml₄))
    (hS2_iso : ∀ b r, ((S₂ b).center).val ≠ (isoVerts r).val ∧
      ∀ k, ((S₂ b).leaves k).val ≠ (isoVerts r).val)
    (p : Fin nPure × (Unit ⊕ Fin 5)) (q : (Fin (t % 2) × (Unit ⊕ Fin 5)) ⊕ Fin t) :
    (appendPureStars hAB hA S₂ p.1).vertex p.2 ≠
      Sum.elim (fun r : Fin (t % 2) × (Unit ⊕ Fin 5) ↦
        (mkStar5 mc ml₀ ml₁ ml₂ ml₃ ml₄ hM_lt_g).vertex r.2) isoVerts q := by
  have hge_M : ∀ y, 6 * A ≤ ((mkStar5 mc ml₀ ml₁ ml₂ ml₃ ml₄ hM_lt_g).vertex y).val := by
    rintro (⟨⟩ | k)
    · simp only [RawStar.vertex_inl]; exact hM_ge
    · simp only [RawStar.vertex_inr]; exact le_trans hM_ge (le_of_lt (mkStar5_center_lt _ hM_lt k))
  rcases p with ⟨idx, x⟩; rcases q with ⟨_, y⟩ | r <;> intro h <;>
    have hv := congrArg Fin.val h <;> dsimp only [Sum.elim_inl, Sum.elim_inr] at hv <;>
    by_cases h₁ : idx.val < A
  · rw [appendPureStars_of_lt hAB hA S₂ idx h₁] at hv
    exact ne_of_lt (lt_of_lt_of_le (vertex_lt_p1PureStars hA ⟨idx.val, h₁⟩ x) (hge_M y)) hv
  · rw [appendPureStars_of_ge hAB hA S₂ idx h₁] at hv
    rcases x with ⟨⟩ | k₁ <;> rcases y with ⟨⟩ | k₂ <;>
      simp only [RawStar.vertex_inl, RawStar.vertex_inr] at hv
    · exact (hS2_M_v _ 0).1.1 hv
    · exact mkStar5_leaves_ne hM_lt_g (hS2_M_v _ 0).1.2 k₂ hv
    · exact (hS2_M_v _ k₁).2.1 hv
    · exact mkStar5_leaves_ne hM_lt_g (hS2_M_v _ k₁).2.2 k₂ hv
  · rw [appendPureStars_of_lt hAB hA S₂ idx h₁] at hv
    exact ne_of_lt (lt_of_lt_of_le (vertex_lt_p1PureStars hA ⟨idx.val, h₁⟩ x) (hge_iso r)) hv
  · rw [appendPureStars_of_ge hAB hA S₂ idx h₁] at hv
    rcases x with ⟨⟩ | k <;> simp only [RawStar.vertex_inl, RawStar.vertex_inr] at hv
    · exact (hS2_iso _ r).1 hv
    · exact (hS2_iso _ r).2 k hv

private theorem appendPureStars_diff_inj {g A B nPure : ℕ} (hAB : A + B = nPure) (hA : 6 * A ≤ g)
    (S₂ : Fin B → RawStar (Fin g) 5)
    (hS2_dr : ∀ (b : Fin B) (k : Fin 5),
      PureDiffOk g A (((S₂ b).leaves k).val - ((S₂ b).center).val))
    (hS2_diff_inj : ∀ b₁ k₁ b₂ k₂,
      ((S₂ b₁).leaves k₁).val - ((S₂ b₁).center).val =
        ((S₂ b₂).leaves k₂).val - ((S₂ b₂).center).val →
      b₁.val = b₂.val ∧ k₁.val = k₂.val) :
    Function.Injective (fun p : Fin nPure × Fin 5 ↦
      ((appendPureStars hAB hA S₂ p.1).leaves p.2).val -
        ((appendPureStars hAB hA S₂ p.1).center).val) := by
  rintro ⟨idx₁, k₁⟩ ⟨idx₂, k₂⟩ h; dsimp only at h
  by_cases h₁ : idx₁.val < A <;> by_cases h₂ : idx₂.val < A
  · rw [appendPureStars_of_lt hAB hA S₂ idx₁ h₁, appendPureStars_of_lt hAB hA S₂ idx₂ h₂] at h
    have hinj := injective_diff_p1PureStars hA
      (a₁ := (⟨idx₁.val, h₁⟩, k₁)) (a₂ := (⟨idx₂.val, h₂⟩, k₂)) h
    injection hinj with ha hk; injection ha with hval; exact Prod.ext (Fin.ext hval) hk
  · rw [appendPureStars_of_lt hAB hA S₂ idx₁ h₁, appendPureStars_of_ge hAB hA S₂ idx₂ h₂] at h
    have := p1PureStars_diff_spec hA ⟨idx₁.val, h₁⟩ k₁
    have := (hS2_dr ⟨idx₂.val - A, by have := idx₂.isLt; omega⟩ k₂).1; omega
  · rw [appendPureStars_of_ge hAB hA S₂ idx₁ h₁, appendPureStars_of_lt hAB hA S₂ idx₂ h₂] at h
    have := p1PureStars_diff_spec hA ⟨idx₂.val, h₂⟩ k₂
    have := (hS2_dr ⟨idx₁.val - A, by have := idx₁.isLt; omega⟩ k₁).1; omega
  · rw [appendPureStars_of_ge hAB hA S₂ idx₁ h₁, appendPureStars_of_ge hAB hA S₂ idx₂ h₂] at h
    obtain ⟨hb, hk⟩ := hS2_diff_inj _ k₁ _ k₂ h; dsimp only at hb
    have hval : idx₁.val = idx₂.val := by omega
    exact Prod.ext (Fin.ext hval) (Fin.ext hk)

private theorem appendPureStars_pure_range {g t A B nPure : ℕ} {mc ml₀ ml₁ ml₂ ml₃ ml₄ : ℕ}
    (hAB : A + B = nPure) (hA : 6 * A ≤ g) (hA_half : 6 * A - 1 ≤ (g - 1) / 2)
    (hM_lt_g : StarLtG g mc ml₀ ml₁ ml₂ ml₃ ml₄)
    (hM_pr : PureDiffOk g A (ml₀ - mc) ∧ PureDiffOk g A (ml₁ - mc) ∧ PureDiffOk g A (ml₂ - mc))
    (S₂ : Fin B → RawStar (Fin g) 5)
    (hS2_dr : ∀ (b : Fin B) (k : Fin 5),
      PureDiffOk g A (((S₂ b).leaves k).val - ((S₂ b).center).val))
    (e : (Fin nPure × Fin 5) ⊕ (Fin (t % 2) × Fin 3)) :
    let d := Sum.elim
      (fun p : Fin nPure × Fin 5 ↦
        ((appendPureStars hAB hA S₂ p.1).leaves p.2).val -
          ((appendPureStars hAB hA S₂ p.1).center).val)
      (fun p : Fin (t % 2) × Fin 3 ↦
        ((mkStar5 mc ml₀ ml₁ ml₂ ml₃ ml₄ hM_lt_g).leaves
          ⟨p.2.val, by have := p.2.isLt; omega⟩).val -
          (mkStar5 mc ml₀ ml₁ ml₂ ml₃ ml₄ hM_lt_g).center.val) e
    1 ≤ d ∧ d ≤ (g - 1) / 2 := by
  rcases e with ⟨idx, k⟩ | ⟨_, k⟩
  · change 1 ≤ ((appendPureStars hAB hA S₂ idx).leaves k).val -
        ((appendPureStars hAB hA S₂ idx).center).val ∧
      ((appendPureStars hAB hA S₂ idx).leaves k).val -
        ((appendPureStars hAB hA S₂ idx).center).val ≤ (g - 1) / 2
    by_cases h : idx.val < A
    · rw [appendPureStars_of_lt hAB hA S₂ idx h]
      have := p1PureStars_diff_spec hA ⟨idx.val, h⟩ k; omega
    · rw [appendPureStars_of_ge hAB hA S₂ idx h]
      exact (hS2_dr ⟨idx.val - A, by have := idx.isLt; omega⟩ k).2
  · exact (mkStar5_pure_range hM_lt_g hM_pr k).2

private theorem appendPureStars_disj_M_diff {g t A B nPure : ℕ} {mc ml₀ ml₁ ml₂ ml₃ ml₄ : ℕ}
    (hAB : A + B = nPure) (hA : 6 * A ≤ g) (hM_lt_g : StarLtG g mc ml₀ ml₁ ml₂ ml₃ ml₄)
    (hM_pr : PureDiffOk g A (ml₀ - mc) ∧ PureDiffOk g A (ml₁ - mc) ∧ PureDiffOk g A (ml₂ - mc))
    (S₂ : Fin B → RawStar (Fin g) 5)
    (hdisj_S2_M_diff : ∀ (b : Fin B) (k : Fin 5),
      let d := ((S₂ b).leaves k).val - ((S₂ b).center).val
      d ≠ ml₀ - mc ∧ d ≠ ml₁ - mc ∧ d ≠ ml₂ - mc)
    (p : Fin nPure × Fin 5) (q : Fin (t % 2) × Fin 3) :
    ((appendPureStars hAB hA S₂ p.1).leaves p.2).val -
        ((appendPureStars hAB hA S₂ p.1).center).val ≠
      ((mkStar5 mc ml₀ ml₁ ml₂ ml₃ ml₄ hM_lt_g).leaves
        ⟨q.2.val, by have := q.2.isLt; omega⟩).val -
        (mkStar5 mc ml₀ ml₁ ml₂ ml₃ ml₄ hM_lt_g).center.val := by
  rcases p with ⟨idx, k₁⟩; rcases q with ⟨_, k₂⟩; dsimp only; intro h
  by_cases h₁ : idx.val < A
  · rw [appendPureStars_of_lt hAB hA S₂ idx h₁] at h
    have := p1PureStars_diff_spec hA ⟨idx.val, h₁⟩ k₁
    have := (mkStar5_pure_range (A := A) hM_lt_g hM_pr k₂).1; omega
  · rw [appendPureStars_of_ge hAB hA S₂ idx h₁] at h
    exact mkStar5_pure_diff_ne hM_lt_g (hdisj_S2_M_diff _ k₁) k₂ h

private theorem appendPureStars_unused_bounds {g t A B nPure lo hi : ℕ}
    {mc ml₀ ml₁ ml₂ ml₃ ml₄ : ℕ}
    (hAB : A + B = nPure) (hA : 6 * A ≤ g) (ht_odd : t % 2 = 1)
    (hM_lt_g : StarLtG g mc ml₀ ml₁ ml₂ ml₃ ml₄)
    (S₂ : Fin B → RawStar (Fin g) 5) (isoVerts : Fin t → Fin g)
    (hunused_ge : ∀ v : Fin g, 6 * A ≤ v.val →
      (mc ≠ v.val ∧ ml₀ ≠ v.val ∧ ml₁ ≠ v.val ∧ ml₂ ≠ v.val ∧ ml₃ ≠ v.val ∧ ml₄ ≠ v.val) →
      (∀ r : Fin t, (isoVerts r).val ≠ v.val) →
      (∀ b, ((S₂ b).center).val ≠ v.val) → (∀ b k, ((S₂ b).leaves k).val ≠ v.val) →
      lo ≤ v.val ∧ v.val ≤ hi)
    (v : Fin g)
    (hnot : ∀ x, Sum.elim
      (fun p : Fin nPure × (Unit ⊕ Fin 5) ↦ (appendPureStars hAB hA S₂ p.1).vertex p.2)
      (Sum.elim
        (fun p : Fin (t % 2) × (Unit ⊕ Fin 5) ↦
          (mkStar5 mc ml₀ ml₁ ml₂ ml₃ ml₄ hM_lt_g).vertex p.2)
        isoVerts) x ≠ v) :
    lo ≤ v.val ∧ v.val ≤ hi := by
  by_cases hvA : v.val < 6 * A
  · obtain ⟨⟨a, x⟩, hax⟩ := mem_p1PureStars_of_lt hA hvA
    exfalso; let idx : Fin nPure := ⟨a.val, by have := a.isLt; omega⟩
    apply hnot (.inl (idx, x)); dsimp only [Sum.elim_inl]
    rw [appendPureStars_of_lt hAB hA S₂ idx a.isLt]; exact hax
  · let h0 : Fin (t % 2) := ⟨0, by omega⟩
    have hMc : mc ≠ v.val := fun hc ↦ hnot (.inr (.inl (h0, .inl ()))) (by
      simp only [Sum.elim_inr, Sum.elim_inl, RawStar.vertex_inl, mkStar5]; exact Fin.ext hc)
    have hMl : ∀ k : Fin 5, ((mkStar5 mc ml₀ ml₁ ml₂ ml₃ ml₄ hM_lt_g).leaves k).val ≠ v.val :=
      fun k hk ↦ hnot (.inr (.inl (h0, .inr k))) (by
        simp only [Sum.elim_inr, Sum.elim_inl, RawStar.vertex_inr]; exact Fin.ext hk)
    refine hunused_ge v (by omega) ⟨hMc, hMl 0, hMl 1, hMl 2, hMl 3, hMl 4⟩
      (fun r hr ↦ hnot (.inr (.inr r)) (Fin.ext hr)) ?_ ?_
    · intro b hb; let idx : Fin nPure := ⟨A + b.val, by have := b.isLt; omega⟩
      apply hnot (.inl (idx, .inl ())); dsimp only [Sum.elim_inl]
      rw [appendPureStars_of_ge hAB hA S₂ idx (by change ¬ A + b.val < A; omega),
        RawStar.vertex_inl]; ext; simpa [idx] using hb
    · intro b k hbk; let idx : Fin nPure := ⟨A + b.val, by have := b.isLt; omega⟩
      apply hnot (.inl (idx, .inr k)); dsimp only [Sum.elim_inl]
      rw [appendPureStars_of_ge hAB hA S₂ idx (by change ¬ A + b.val < A; omega),
        RawStar.vertex_inr]; ext; simpa [idx] using hbk

private def ofGreedyWithP1 {g t : ℕ}
    (A B nPure nPrime lo hi mc ml₀ ml₁ ml₂ ml₃ ml₄ : ℕ)
    (hAB : A + B = nPure) (hA : 6 * A ≤ g) (ht_odd : t % 2 = 1)
    (harith : 12 ≤ g ∧ t < 6 ∧ g % 6 = t ∧ 6 * A - 1 ≤ (g - 1) / 2 ∧
      6 * nPure + 6 * (t % 2) + 6 * nPrime + t = g ∧ 5 * nPure + 3 * (t % 2) = (g - 1) / 2 ∧
      6 * (hi - lo) + 5 < 3 * g)
    (hM_ok : StarLtG g mc ml₀ ml₁ ml₂ ml₃ ml₄ ∧ 6 * A ≤ mc ∧
      (mc < ml₀ ∧ mc < ml₁ ∧ mc < ml₂ ∧ mc < ml₃ ∧ mc < ml₄) ∧
      LeavesDistinct ml₀ ml₁ ml₂ ml₃ ml₄ ∧
      (PureDiffOk g A (ml₀ - mc) ∧ PureDiffOk g A (ml₁ - mc) ∧ PureDiffOk g A (ml₂ - mc)) ∧
      ((hi - lo < ml₃ - mc ∧ ml₃ - mc ≤ (g - 1) / 2) ∧
        (hi - lo < ml₄ - mc ∧ ml₄ - mc ≤ (g - 1) / 2)))
    (S₂ : Fin B → RawStar (Fin g) 5) (isoVerts : Fin t → Fin g) (hiso_mono : StrictMono isoVerts)
    (hS2_bk : ∀ (b : Fin B) (k : Fin 5),
      let c := ((S₂ b).center).val; let l := ((S₂ b).leaves k).val
      c < l ∧ 6 * A ≤ c ∧
      ((c ≠ mc ∧ c ≠ ml₀ ∧ c ≠ ml₁ ∧ c ≠ ml₂ ∧ c ≠ ml₃ ∧ c ≠ ml₄) ∧
        (l ≠ mc ∧ l ≠ ml₀ ∧ l ≠ ml₁ ∧ l ≠ ml₂ ∧ l ≠ ml₃ ∧ l ≠ ml₄)) ∧
      (l - c ≠ ml₀ - mc ∧ l - c ≠ ml₁ - mc ∧ l - c ≠ ml₂ - mc) ∧ PureDiffOk g A (l - c))
    (hS2_c_disj : ∀ b₁ b₂ k, (((S₂ b₁).center).val = ((S₂ b₂).center).val → b₁.val = b₂.val) ∧
      ((S₂ b₁).center).val ≠ ((S₂ b₂).leaves k).val)
    (hS2_pair : ∀ b₁ k₁ b₂ k₂,
      (((S₂ b₁).leaves k₁).val = ((S₂ b₂).leaves k₂).val → b₁.val = b₂.val ∧ k₁.val = k₂.val) ∧
      (((S₂ b₁).leaves k₁).val - ((S₂ b₁).center).val =
        ((S₂ b₂).leaves k₂).val - ((S₂ b₂).center).val → b₁.val = b₂.val ∧ k₁.val = k₂.val))
    (hS2_iso : ∀ b r, ((S₂ b).center).val ≠ (isoVerts r).val ∧
      ∀ k, ((S₂ b).leaves k).val ≠ (isoVerts r).val)
    (hiso_M : ∀ r,
      let x := (isoVerts r).val
      6 * A ≤ x ∧ mc ≠ x ∧ ml₀ ≠ x ∧ ml₁ ≠ x ∧ ml₂ ≠ x ∧ ml₃ ≠ x ∧ ml₄ ≠ x)
    (hunused_ge : ∀ v : Fin g, 6 * A ≤ v.val →
      (mc ≠ v.val ∧ ml₀ ≠ v.val ∧ ml₁ ≠ v.val ∧ ml₂ ≠ v.val ∧ ml₃ ≠ v.val ∧ ml₄ ≠ v.val) →
      (∀ r : Fin t, (isoVerts r).val ≠ v.val) →
      (∀ b, ((S₂ b).center).val ≠ v.val) → (∀ b k, ((S₂ b).leaves k).val ≠ v.val) →
      lo ≤ v.val ∧ v.val ≤ hi)
    (hiso_ok : ∀ r : Fin (t - 1),
      let d := (isoVerts ⟨r.val + 1, by have := r.isLt; omega⟩).val -
        (isoVerts ⟨0, by have := r.isLt; omega⟩).val
      (hi - lo < d ∧ d ≤ (g - 1) / 2) ∧ (ml₃ - mc ≠ d ∧ ml₄ - mc ≠ d) ∧
        6 * d + (5 - r.val) < 3 * g) :
    AlmostFactorBlueprint g t :=
  AlmostFactorBlueprint.ofGreedy harith.1 harith.2.1 harith.2.2.1 nPure nPrime
    (appendPureStars hAB hA S₂) (fun _ ↦ mkStar5 mc ml₀ ml₁ ml₂ ml₃ ml₄ hM_ok.1)
    isoVerts hiso_mono harith.2.2.2.2.1 harith.2.2.2.2.2.1
    (injective_sum_elim
      (appendPureStars_vertex_inj hAB hA S₂ (fun b k ↦ (hS2_bk b k).1)
        (fun b ↦ (hS2_bk b 0).2.1) hS2_c_disj (fun b₁ k₁ b₂ k₂ ↦ (hS2_pair b₁ k₁ b₂ k₂).1))
      (injective_sum_elim (mkStar5_mixed_vertex_inj hM_ok.1 hM_ok.2.2.1 hM_ok.2.2.2.1)
        hiso_mono.injective (by
          rintro ⟨_, ⟨⟩ | k⟩ r h <;> have hv := congrArg Fin.val h <;>
            simp only [RawStar.vertex_inl, RawStar.vertex_inr] at hv
          · exact (hiso_M r).2.1 hv
          · exact mkStar5_leaves_ne_symm hM_ok.1 (hiso_M r).2.2 k hv))
      (appendPureStars_disj_M_iso hAB hA hM_ok.1 hM_ok.2.1 hM_ok.2.2.1 S₂ isoVerts
        (fun r ↦ (hiso_M r).1) (fun b k ↦ (hS2_bk b k).2.2.1) hS2_iso))
    (appendPureStars_center_lt hAB hA S₂ (fun b k ↦ (hS2_bk b k).1))
    (fun _ k ↦ mkStar5_center_lt hM_ok.1 hM_ok.2.2.1 k)
    (appendPureStars_pure_range hAB hA harith.2.2.2.1 hM_ok.1 hM_ok.2.2.2.2.1 S₂
      (fun b k ↦ (hS2_bk b k).2.2.2.2))
    (injective_sum_elim
      (appendPureStars_diff_inj hAB hA S₂ (fun b k ↦ (hS2_bk b k).2.2.2.2)
        (fun b₁ k₁ b₂ k₂ ↦ (hS2_pair b₁ k₁ b₂ k₂).2))
      (mkStar5_pure_inj hM_ok.1 hM_ok.2.2.1 hM_ok.2.2.2.1)
      (appendPureStars_disj_M_diff hAB hA hM_ok.1 hM_ok.2.2.2.2.1 S₂
        (fun b k ↦ (hS2_bk b k).2.2.2.1)))
    lo hi harith.2.2.2.2.2.2
    (appendPureStars_unused_bounds hAB hA ht_odd hM_ok.1 S₂ isoVerts hunused_ge)
    (Sum.rec (fun ⟨_, k⟩ ↦ mkStar5_prime_range hM_ok.1 hM_ok.2.2.2.2.2 k)
      (fun r ↦ (hiso_ok r).1))
    (injective_sum_elim (mkStar5_prime_inj hM_ok.1 hM_ok.2.2.1 hM_ok.2.2.2.1)
      (iso_prime_diff_inj hiso_mono)
      (fun ⟨_, k⟩ r ↦ mkStar5_prime_diff_ne hM_ok.1 (hiso_ok r).2.1 k))
    (fun r ↦ (hiso_ok r).2.2)

/-! ### `t = 1`, `g = 30m + 7` (`m ≥ 1`) -/

private def p2_t1_odd (m : ℕ) (b : Fin ((m - 1) / 2)) : RawStar (Fin (30 * m + 7)) 5 where
  center := ⟨15 * m + 3 + (b.val + 1), by have := b.isLt; omega⟩
  leaves k := ⟨30 * m + 18 - 29 * (b.val + 1) - 6 * k.val, by
    have := b.isLt; have := k.isLt; omega⟩

private def blueprint_t1_odd (m : ℕ) (hm : 1 ≤ m) (hodd : m % 2 = 1) :
    AlmostFactorBlueprint (30 * m + 7) 1 :=
  ofGreedyWithP1 ((5 * m + 1) / 2) ((m - 1) / 2) (3 * m) (2 * m) (15 * m + 4) (30 * m + 2)
    (15 * m + 3) (30 * m + 6) (30 * m) (30 * m - 6) (30 * m + 4) (30 * m + 3)
    (by omega) (by omega) rfl (by omega) (by omega)
    (p2_t1_odd m) (fun _ ↦ ⟨30 * m + 5, by omega⟩)
    (fun a b hab ↦ absurd hab (by have := a.isLt; have := b.isLt; omega))
    (fun b k ↦ by have := b.isLt; have := k.isLt; dsimp only [p2_t1_odd, PureDiffOk]; omega)
    (fun b₁ b₂ k ↦ by
      have := b₁.isLt; have := b₂.isLt; have := k.isLt; dsimp only [p2_t1_odd]; omega)
    (fun b₁ k₁ b₂ k₂ ↦ by
      have := b₁.isLt; have := b₂.isLt; have := k₁.isLt; have := k₂.isLt
      dsimp only [p2_t1_odd]; omega)
    (fun b _ ↦ ⟨by have := b.isLt; dsimp only [p2_t1_odd]; omega,
      fun k ↦ by have := b.isLt; have := k.isLt; dsimp only [p2_t1_odd]; omega⟩)
    (fun _ ↦ by dsimp only; omega)
    (fun v hvA hM hiso _ _ ↦ by
      have hv := v.isLt; have hi0 : 30 * m + 5 ≠ v.val := hiso 0; omega)
    (fun r ↦ Fin.elim0 r)

private def p2_t1_even (m : ℕ) (b : Fin (m / 2)) : RawStar (Fin (30 * m + 7)) 5 where
  center := ⟨if b.val + 1 ≤ 3 then 15 * m - 1 + (b.val + 1) else 15 * m + (b.val + 1), by
    have := b.isLt; split_ifs <;> omega⟩
  leaves k := ⟨if b.val + 1 ≤ 3 then 30 * m + 29 - 29 * (b.val + 1) - 6 * k.val
    else 30 * m + 30 - 29 * (b.val + 1) - 6 * k.val, by
    have := b.isLt; have := k.isLt; split_ifs <;> omega⟩

private def blueprint_t1_even (m : ℕ) (hm : 1 ≤ m) (heven : m % 2 = 0) :
    AlmostFactorBlueprint (30 * m + 7) 1 :=
  ofGreedyWithP1 ((5 * m) / 2) (m / 2) (3 * m) (2 * m) (15 * m + 1) (30 * m - 1)
    (15 * m + 3) (30 * m + 6) (30 * m + 5) (30 * m + 4) (30 * m + 3) (30 * m + 2)
    (by omega) (by omega) rfl (by omega) (by omega)
    (p2_t1_even m) (fun _ ↦ ⟨30 * m + 1, by omega⟩)
    (fun a b hab ↦ absurd hab (by have := a.isLt; have := b.isLt; omega))
    (fun b k ↦ by
      have := b.isLt; have := k.isLt; dsimp only [p2_t1_even, PureDiffOk]; split_ifs <;> omega)
    (fun b₁ b₂ k ↦ by
      have := b₁.isLt; have := b₂.isLt; have := k.isLt
      dsimp only [p2_t1_even]; split_ifs <;> omega)
    (fun b₁ k₁ b₂ k₂ ↦ by
      have := b₁.isLt; have := b₂.isLt; have := k₁.isLt; have := k₂.isLt
      dsimp only [p2_t1_even]; split_ifs <;> omega)
    (fun b _ ↦ ⟨by have := b.isLt; dsimp only [p2_t1_even]; split_ifs <;> omega,
      fun k ↦ by have := b.isLt; have := k.isLt; dsimp only [p2_t1_even]; split_ifs <;> omega⟩)
    (fun _ ↦ by dsimp only; omega)
    (fun v hvA hM hiso hS2c hS2l ↦ by
      have hv := v.isLt; let b0 : Fin (m / 2) := ⟨0, by omega⟩
      have hb0c : 15 * m - 1 + 1 ≠ v.val := hS2c b0
      have hb0l : 30 * m + 29 - 29 * 1 - 6 * 0 ≠ v.val := hS2l b0 0
      have hi0 : 30 * m + 1 ≠ v.val := hiso 0; omega)
    (fun r ↦ Fin.elim0 r)

/-- Structured almost `5`-star factor blueprint with `t = 1` on `30m + 7` vertices (`m ≥ 1`). -/
def blueprint_t1 (m : ℕ) (hm : 1 ≤ m) : AlmostFactorBlueprint (30 * m + 7) 1 :=
  if h : m % 2 = 1 then blueprint_t1_odd m hm h else blueprint_t1_even m hm (by omega)

/-- Existence of an almost `5`-star factor with `t = 1` on `30m + 7` vertices (`m ≥ 1`) with no
wrap-around edges, `1 ≤ count ≤ 2` on forward differences `{1, ..., 15m + 3}`, and one mixed
star. -/
theorem almost_factor_t1 (m : ℕ) (hm : 1 ≤ m) :
    ∃ (κ : Type) (_ : Fintype κ) (stars : κ → (completeGraph (Fin (30 * m + 7))).Subgraph)
      (iso : Set (Fin (30 * m + 7))) (littleStar : (completeGraph (Fin (30 * m + 7))).Subgraph)
      (isPrime : Sym2 (Fin (30 * m + 7)) → Bool),
      let starEdges := ⋃ a, (stars a).edgeSet
      let allEdges := starEdges ∪ littleStar.edgeSet
      IsAlmostStarFactor 5 1 stars iso littleStar ∧
      DistinguishesDifferences isPrime allEdges ∧
      (∀ e ∈ allEdges, IsForwardEdge e ∧ ¬ IsWrapAroundEdge e) ∧
      (∀ d, 1 ≤ d → d ≤ 15 * m + 3 →
        1 ≤ {e ∈ starEdges | IsForwardEdge e ∧ sym2Diff e = d}.ncard ∧
        {e ∈ allEdges | IsForwardEdge e ∧ sym2Diff e = d}.ncard ≤ 2) ∧
      ({a : κ | IsMixedSubgraph isPrime (stars a)}.ncard = 1) ∧
      IsPrimeSubgraph isPrime littleStar := by
  have hdiv : (30 * m + 7 - 1) / 2 = 15 * m + 3 := by omega
  have h := (blueprint_t1 m hm).exists_almostStarFactor; rw [hdiv] at h; exact h

/-! ### `t = 3`, `g = 30m + 27` (`m ≥ 0`) -/

private def p02_t3_odd (m : ℕ) (b : Fin ((m - 1) / 2 + 1)) :
    RawStar (Fin (30 * m + 27)) 5 where
  center := ⟨if b.val = 0 then 15 * m + 13
    else if b.val ≤ 2 then 15 * m + 10 + b.val
    else 15 * m + 11 + b.val, by have := b.isLt; split_ifs <;> omega⟩
  leaves k := ⟨if b.val = 0 then 30 * m + 26 - k.val
    else if b.val ≤ 2 then 30 * m + 25 - 29 * b.val - 6 * k.val
    else 30 * m + 26 - 29 * b.val - 6 * k.val, by
    have := b.isLt; have := k.isLt; split_ifs <;> omega⟩

private def iso_t3_odd (m : ℕ) : Fin 3 → Fin (30 * m + 27) :=
  iso3 (15 * m + 9) (30 * m + 20) (30 * m + 21) (by omega)

private def blueprint_t3_odd (m : ℕ) (hodd : m % 2 = 1) :
    AlmostFactorBlueprint (30 * m + 27) 3 :=
  ofGreedyWithP1 ((5 * m + 3) / 2) ((m - 1) / 2 + 1) (3 * m + 2) (2 * m + 1)
    (15 * m + 11) (30 * m + 17)
    (15 * m + 10) (30 * m + 13) (30 * m + 7) (30 * m + 1) (30 * m + 19) (30 * m + 18)
    (by omega) (by omega) rfl (by omega) (by omega)
    (p02_t3_odd m) (iso_t3_odd m) (iso3_strictMono _ (by omega))
    (fun b k ↦ by
      have := b.isLt; have := k.isLt; dsimp only [p02_t3_odd, PureDiffOk]; split_ifs <;> omega)
    (fun b₁ b₂ k ↦ by
      have := b₁.isLt; have := b₂.isLt; have := k.isLt
      dsimp only [p02_t3_odd]; split_ifs <;> omega)
    (fun b₁ k₁ b₂ k₂ ↦ by
      have := b₁.isLt; have := b₂.isLt; have := k₁.isLt; have := k₂.isLt
      dsimp only [p02_t3_odd]; split_ifs <;> omega)
    (fun b r ↦ ⟨by have := b.isLt; dsimp only [p02_t3_odd, iso_t3_odd, iso3]; split_ifs <;> omega,
      fun k ↦ by
        have := b.isLt; have := k.isLt
        dsimp only [p02_t3_odd, iso_t3_odd, iso3]; split_ifs <;> omega⟩)
    (fun r ↦ by dsimp only [iso_t3_odd, iso3]; split_ifs <;> omega)
    (fun v hvA hM hiso _ hS2l ↦ by
      have hv := v.isLt; let b0 : Fin ((m - 1) / 2 + 1) := ⟨0, by omega⟩
      have hi0 : 15 * m + 9 ≠ v.val := hiso 0
      have hi1 : 30 * m + 20 ≠ v.val := hiso 1; have hi2 : 30 * m + 21 ≠ v.val := hiso 2
      have hp0 : 30 * m + 26 - 0 ≠ v.val := hS2l b0 0
      have hp1 : 30 * m + 26 - 1 ≠ v.val := hS2l b0 1
      have hp2 : 30 * m + 26 - 2 ≠ v.val := hS2l b0 2
      have hp3 : 30 * m + 26 - 3 ≠ v.val := hS2l b0 3
      have hp4 : 30 * m + 26 - 4 ≠ v.val := hS2l b0 4; omega)
    (fun r ↦ by
      have := r.isLt; dsimp only [iso_t3_odd, iso3]; split_ifs <;> first | contradiction | omega)

private def p2_t3_even (m : ℕ) (b : Fin (m / 2)) : RawStar (Fin (30 * m + 27)) 5 where
  center := ⟨15 * m + 13 + (b.val + 1), by have := b.isLt; omega⟩
  leaves k := ⟨30 * m + 43 - 29 * (b.val + 1) - 6 * k.val, by
    have := b.isLt; have := k.isLt; omega⟩

private def iso_t3_even (m : ℕ) : Fin 3 → Fin (30 * m + 27) :=
  iso3 (15 * m + 12) (30 * m + 20) (30 * m + 24) (by omega)

private def blueprint_t3_even (m : ℕ) (heven : m % 2 = 0) :
    AlmostFactorBlueprint (30 * m + 27) 3 :=
  ofGreedyWithP1 ((5 * m + 4) / 2) (m / 2) (3 * m + 2) (2 * m + 1)
    (15 * m + 14) (30 * m + 21)
    (15 * m + 13) (30 * m + 26) (30 * m + 25) (30 * m + 19) (30 * m + 23) (30 * m + 22)
    (by omega) (by omega) rfl (by omega) (by omega)
    (p2_t3_even m) (iso_t3_even m) (iso3_strictMono _ (by omega))
    (fun b k ↦ by have := b.isLt; have := k.isLt; dsimp only [p2_t3_even, PureDiffOk]; omega)
    (fun b₁ b₂ k ↦ by
      have := b₁.isLt; have := b₂.isLt; have := k.isLt; dsimp only [p2_t3_even]; omega)
    (fun b₁ k₁ b₂ k₂ ↦ by
      have := b₁.isLt; have := b₂.isLt; have := k₁.isLt; have := k₂.isLt
      dsimp only [p2_t3_even]; omega)
    (fun b r ↦ ⟨by have := b.isLt; dsimp only [p2_t3_even, iso_t3_even, iso3]; split_ifs <;> omega,
      fun k ↦ by
        have := b.isLt; have := k.isLt
        dsimp only [p2_t3_even, iso_t3_even, iso3]; split_ifs <;> omega⟩)
    (fun r ↦ by dsimp only [iso_t3_even, iso3]; split_ifs <;> omega)
    (fun v hvA hM hiso _ _ ↦ by
      have hv := v.isLt
      have hi0 : 15 * m + 12 ≠ v.val := hiso 0; have hi2 : 30 * m + 24 ≠ v.val := hiso 2; omega)
    (fun r ↦ by
      have := r.isLt; dsimp only [iso_t3_even, iso3]; split_ifs <;> first | contradiction | omega)

/-- Structured almost `5`-star factor blueprint with `t = 3` on `30m + 27` vertices (`m ≥ 0`). -/
def blueprint_t3 (m : ℕ) : AlmostFactorBlueprint (30 * m + 27) 3 :=
  if h : m % 2 = 1 then blueprint_t3_odd m h else blueprint_t3_even m (by omega)

/-- Existence of an almost `5`-star factor with `t = 3` on `30m + 27` vertices (`m ≥ 0`) with no
wrap-around edges, `1 ≤ count ≤ 2` on forward differences `{1, ..., 15m + 13}`, one mixed star,
and a prime `2`-star on the `3` isolated vertices. -/
theorem almost_factor_t3 (m : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (stars : κ → (completeGraph (Fin (30 * m + 27))).Subgraph)
      (iso : Set (Fin (30 * m + 27))) (littleStar : (completeGraph (Fin (30 * m + 27))).Subgraph)
      (isPrime : Sym2 (Fin (30 * m + 27)) → Bool),
      let starEdges := ⋃ a, (stars a).edgeSet
      let allEdges := starEdges ∪ littleStar.edgeSet
      IsAlmostStarFactor 5 3 stars iso littleStar ∧
      DistinguishesDifferences isPrime allEdges ∧
      (∀ e ∈ allEdges, IsForwardEdge e ∧ ¬ IsWrapAroundEdge e) ∧
      (∀ d, 1 ≤ d → d ≤ 15 * m + 13 →
        1 ≤ {e ∈ starEdges | IsForwardEdge e ∧ sym2Diff e = d}.ncard ∧
        {e ∈ allEdges | IsForwardEdge e ∧ sym2Diff e = d}.ncard ≤ 2) ∧
      ({a : κ | IsMixedSubgraph isPrime (stars a)}.ncard = 1) ∧
      IsPrimeSubgraph isPrime littleStar := by
  have hdiv : (30 * m + 27 - 1) / 2 = 15 * m + 13 := by omega
  have h := (blueprint_t3 m).exists_almostStarFactor; rw [hdiv] at h; exact h

/-! ### `t = 5`, `g = 30m + 17` (`m ≥ 1`) -/

private def p2_t5_odd (m : ℕ) (b : Fin ((m - 1) / 2)) : RawStar (Fin (30 * m + 17)) 5 where
  center := ⟨15 * m + 10 + (b.val + 1), by have := b.isLt; omega⟩
  leaves k := ⟨30 * m + 25 - 29 * (b.val + 1) - 6 * k.val, by
    have := b.isLt; have := k.isLt; omega⟩

private def iso_t5_odd (m : ℕ) : Fin 5 → Fin (30 * m + 17) :=
  iso5 (15 * m + 9) (30 * m + 12) (30 * m + 14) (30 * m + 15) (30 * m + 16) (by omega)

private def blueprint_t5_odd (m : ℕ) (hm : 1 ≤ m) (hodd : m % 2 = 1) :
    AlmostFactorBlueprint (30 * m + 17) 5 :=
  ofGreedyWithP1 ((5 * m + 3) / 2) ((m - 1) / 2) (3 * m + 1) (2 * m)
    (15 * m + 11) (30 * m + 9)
    (15 * m + 10) (30 * m + 13) (30 * m + 7) (30 * m + 1) (30 * m + 11) (30 * m + 10)
    (by omega) (by omega) rfl (by omega) (by omega)
    (p2_t5_odd m) (iso_t5_odd m) (iso5_strictMono _ (by omega))
    (fun b k ↦ by have := b.isLt; have := k.isLt; dsimp only [p2_t5_odd, PureDiffOk]; omega)
    (fun b₁ b₂ k ↦ by
      have := b₁.isLt; have := b₂.isLt; have := k.isLt; dsimp only [p2_t5_odd]; omega)
    (fun b₁ k₁ b₂ k₂ ↦ by
      have := b₁.isLt; have := b₂.isLt; have := k₁.isLt; have := k₂.isLt
      dsimp only [p2_t5_odd]; omega)
    (fun b r ↦ ⟨by have := b.isLt; dsimp only [p2_t5_odd, iso_t5_odd, iso5]; split_ifs <;> omega,
      fun k ↦ by
        have := b.isLt; have := k.isLt
        dsimp only [p2_t5_odd, iso_t5_odd, iso5]; split_ifs <;> omega⟩)
    (fun r ↦ by dsimp only [iso_t5_odd, iso5]; split_ifs <;> omega)
    (fun v hvA hM hiso _ _ ↦ by
      have hv := v.isLt; have hi0 : 15 * m + 9 ≠ v.val := hiso 0
      have hi1 : 30 * m + 12 ≠ v.val := hiso 1; have hi2 : 30 * m + 14 ≠ v.val := hiso 2
      have hi3 : 30 * m + 15 ≠ v.val := hiso 3; have hi4 : 30 * m + 16 ≠ v.val := hiso 4
      omega)
    (fun r ↦ by
      have := r.isLt; dsimp only [iso_t5_odd, iso5]; split_ifs <;> first | contradiction | omega)

private def p2_t5_even (m : ℕ) (hm : 1 ≤ m) (heven : m % 2 = 0) (b : Fin (m / 2)) :
    RawStar (Fin (30 * m + 17)) 5 where
  center := ⟨if b.val = 0 then 15 * m + 7 else 15 * m + 7 + (b.val + 1), by
    have := b.isLt; split_ifs <;> omega⟩
  leaves k := ⟨if b.val = 0 then 30 * m + 7 - 6 * k.val
    else 30 * m + 37 - 29 * (b.val + 1) - 6 * k.val, by
    have := b.isLt; have := k.isLt; split_ifs <;> omega⟩

private def iso_t5_even (m : ℕ) : Fin 5 → Fin (30 * m + 17) :=
  iso5 (15 * m + 8) (30 * m + 8) (30 * m + 9) (30 * m + 15) (30 * m + 16) (by omega)

private def blueprint_t5_even (m : ℕ) (hm : 1 ≤ m) (heven : m % 2 = 0) :
    AlmostFactorBlueprint (30 * m + 17) 5 :=
  ofGreedyWithP1 ((5 * m + 2) / 2) (m / 2) (3 * m + 1) (2 * m)
    (15 * m + 9) (30 * m + 6)
    (15 * m + 6) (30 * m + 14) (30 * m + 13) (30 * m + 12) (30 * m + 11) (30 * m + 10)
    (by omega) (by omega) rfl (by omega) (by omega)
    (p2_t5_even m hm heven) (iso_t5_even m) (iso5_strictMono _ (by omega))
    (fun b k ↦ by
      have := b.isLt; have := k.isLt; dsimp only [p2_t5_even, PureDiffOk]; split_ifs <;> omega)
    (fun b₁ b₂ k ↦ by
      have := b₁.isLt; have := b₂.isLt; have := k.isLt
      dsimp only [p2_t5_even]; split_ifs <;> omega)
    (fun b₁ k₁ b₂ k₂ ↦ by
      have := b₁.isLt; have := b₂.isLt; have := k₁.isLt; have := k₂.isLt
      dsimp only [p2_t5_even]; split_ifs <;> omega)
    (fun b r ↦ ⟨by have := b.isLt; dsimp only [p2_t5_even, iso_t5_even, iso5]; split_ifs <;> omega,
      fun k ↦ by
        have := b.isLt; have := k.isLt
        dsimp only [p2_t5_even, iso_t5_even, iso5]; split_ifs <;> omega⟩)
    (fun r ↦ by dsimp only [iso_t5_even, iso5]; split_ifs <;> omega)
    (fun v hvA hM hiso hS2c hS2l ↦ by
      have hv := v.isLt; let b0 : Fin (m / 2) := ⟨0, by omega⟩
      have hb0c : 15 * m + 7 ≠ v.val := hS2c b0
      have hb0l : 30 * m + 7 - 6 * 0 ≠ v.val := hS2l b0 0
      have hi0 : 15 * m + 8 ≠ v.val := hiso 0; have hi1 : 30 * m + 8 ≠ v.val := hiso 1
      have hi2 : 30 * m + 9 ≠ v.val := hiso 2; have hi3 : 30 * m + 15 ≠ v.val := hiso 3
      have hi4 : 30 * m + 16 ≠ v.val := hiso 4; omega)
    (fun r ↦ by
      have := r.isLt; dsimp only [iso_t5_even, iso5]; split_ifs <;> first | contradiction | omega)

/-- Structured almost `5`-star factor blueprint with `t = 5` on `30m + 17` vertices (`m ≥ 1`). -/
def blueprint_t5 (m : ℕ) (hm : 1 ≤ m) : AlmostFactorBlueprint (30 * m + 17) 5 :=
  if h : m % 2 = 1 then blueprint_t5_odd m hm h else blueprint_t5_even m hm (by omega)

/-- Existence of an almost `5`-star factor with `t = 5` on `30m + 17` vertices (`m ≥ 1`) with no
wrap-around edges, `1 ≤ count ≤ 2` on forward differences `{1, ..., 15m + 8}`, one mixed star,
and a prime `4`-star on the `5` isolated vertices. -/
theorem almost_factor_t5 (m : ℕ) (hm : 1 ≤ m) :
    ∃ (κ : Type) (_ : Fintype κ) (stars : κ → (completeGraph (Fin (30 * m + 17))).Subgraph)
      (iso : Set (Fin (30 * m + 17))) (littleStar : (completeGraph (Fin (30 * m + 17))).Subgraph)
      (isPrime : Sym2 (Fin (30 * m + 17)) → Bool),
      let starEdges := ⋃ a, (stars a).edgeSet
      let allEdges := starEdges ∪ littleStar.edgeSet
      IsAlmostStarFactor 5 5 stars iso littleStar ∧
      DistinguishesDifferences isPrime allEdges ∧
      (∀ e ∈ allEdges, IsForwardEdge e ∧ ¬ IsWrapAroundEdge e) ∧
      (∀ d, 1 ≤ d → d ≤ 15 * m + 8 →
        1 ≤ {e ∈ starEdges | IsForwardEdge e ∧ sym2Diff e = d}.ncard ∧
        {e ∈ allEdges | IsForwardEdge e ∧ sym2Diff e = d}.ncard ≤ 2) ∧
      ({a : κ | IsMixedSubgraph isPrime (stars a)}.ncard = 1) ∧
      IsPrimeSubgraph isPrime littleStar := by
  have hdiv : (30 * m + 17 - 1) / 2 = 15 * m + 8 := by omega
  have h := (blueprint_t5 m hm).exists_almostStarFactor
  rw [hdiv] at h; exact h

end Papers.arxiv_2312_09371
