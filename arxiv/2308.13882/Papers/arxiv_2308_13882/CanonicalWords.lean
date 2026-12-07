module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jarosław Grytczuk, Bartłomiej Pawlik, and Mariusz Pleszczyński, "Variations on shuffle squares",
arXiv:2308.13882 (v2), https://arxiv.org/abs/2308.13882v2. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Data.List.Lex
public import Papers.arxiv_2308_13882.CoveringNumbers

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Pi

/-!
# Canonical Words $C_k$, Double-Factorial Enumeration, and Covering Reduction

This module formalizes the canonical double-occurrence word theory from Section 2.4 ("Large
alphabets and canonical words", lines 234–236) of Jarosław Grytczuk, Bartłomiej Pawlik, and
Mariusz Pleszczyński, *Variations on shuffle squares* (`arXiv:2308.13882v2`):

1. **Canonical words $C_k$ (`IsCanonicalWord`, `canonicalWords`)**: double-occurrence words on
   `Fin k` that are lexicographically least in their alphabet-permutation orbit, together with
   computable decidability and the strictly increasing first-occurrence index characterization
   (`isCanonicalWord_iff_idxOf_lt`).
2. **Exact enumeration $|C_k| = \frac{(2k)!}{k! \cdot 2^k}$ (`card_canonicalWords_mul`,
   `card_canonicalWords`)**: proved via a free `Equiv.Perm (Fin k)` orbit decomposition from
   double-occurrence words and a `List.stdPerm` × sign-mask bijection with
   `Equiv.Perm (Fin (2 * k))`, plus the small evaluations $|C_2| = 3$ and $|C_3| = 15$.
3. **Covering-set reduction to $C_k$ (`isPermCoveringSet_iff_forall_canonicalWords`)**: every even
   $k$-ary word of length $2k$ is a letterwise image of a canonical word in $C_k$, so a set of
   permutations covers `evenWords k k` if and only if it covers `canonicalWords k`.

## Main declarations

- `IsCanonicalWord`, `isCanonicalWord_def`, `isCanonicalWord_iff`,
  `instDecidableIsCanonicalWord`, `canonicalWords`, `canonicalWords_def`, `mem_canonicalWords`,
  `IsCanonicalWord.length_eq`, `canonicalWords_subset_evenWords`,
  `isCanonicalWord_iff_idxOf_lt`: canonical words $C_k$ and first-occurrence characterization.
- `card_canonicalWords_mul`, `card_canonicalWords`, `card_canonicalWords_two`,
  `card_canonicalWords_three`: exact cardinality $|C_k| = \frac{(2k)!}{k! \cdot 2^k}$ and initial
  values.
- `isPermCoveringSet_iff_forall_canonicalWords`: reduction of `IsPermCoveringSet k k` to
  `canonicalWords k`.

## Source correspondence

- `Variations.tex`, Section 2.4 (lines 234–236):
  - Canonical words $C_k$ as lexicographically least double-occurrence words up to alphabet
    permutations and initial values $|C_2| = 3$, $|C_3| = 15$ (line 234): `IsCanonicalWord`,
    `canonicalWords`, `isCanonicalWord_iff_idxOf_lt`, `card_canonicalWords_two`,
    `card_canonicalWords_three`.
  - Exact formula $|C_k| = \frac{(2k)!}{k! \cdot 2^k}$ (line 234): `card_canonicalWords_mul`,
    `card_canonicalWords`.
  - Reduction of covering sets at $n = k$ from $E_{2k}$ to $C_k$ (lines 234–236):
    `isPermCoveringSet_iff_forall_canonicalWords`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_13882

open List

/-! ### 1. Canonical double-occurrence words $C_k$ and first-occurrence characterization -/

/-- A word `w : List (Fin k)` is a *canonical word* (`w ∈ C_k`) if every letter in `Fin k` occurs
exactly twice in `w` and `w` is lexicographically least among all alphabet-permuted words `w.map σ`
for `σ : Equiv.Perm (Fin k)`. -/
def IsCanonicalWord (k : ℕ) (w : List (Fin k)) : Prop :=
  (∀ a : Fin k, w.count a = 2) ∧ ∀ σ : Equiv.Perm (Fin k), w ≤ w.map σ

lemma isCanonicalWord_def (k : ℕ) (w : List (Fin k)) :
    IsCanonicalWord k w = ((∀ a : Fin k, w.count a = 2) ∧ ∀ σ : Equiv.Perm (Fin k), w ≤ w.map σ) :=
  rfl

@[simp, grind =]
theorem isCanonicalWord_iff {k : ℕ} {w : List (Fin k)} :
    IsCanonicalWord k w ↔ (∀ a : Fin k, w.count a = 2) ∧ ∀ σ : Equiv.Perm (Fin k), w ≤ w.map σ :=
  Iff.rfl

/-- Computable decidability of `IsCanonicalWord`. -/
instance instDecidableIsCanonicalWord (k : ℕ) (w : List (Fin k)) :
    Decidable (IsCanonicalWord k w) :=
  inferInstanceAs (Decidable ((∀ a : Fin k, w.count a = 2) ∧ ∀ σ : Equiv.Perm (Fin k), w ≤ w.map σ))

/-- The finite set of all double-occurrence words on `Fin k` (words of length `2 * k` in which every
letter in `Fin k` appears exactly twice). -/
def doubleOccWords (k : ℕ) : Finset (List (Fin k)) :=
  ((Finset.univ : Finset (Fin (2 * k) → Fin k)).image List.ofFn).filter
    fun w ↦ ∀ a : Fin k, w.count a = 2

private lemma sum_count_fin_can {k : ℕ} (w : List (Fin k)) :
    ∑ a : Fin k, w.count a = w.length := by
  induction w with
  | nil => simp
  | cons c w ih =>
    have hcongr : ∑ a : Fin k, (c :: w).count a =
        ∑ a : Fin k, (w.count a + if a = c then 1 else 0) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hac : a = c
      · subst hac; simp
      · simp [count_cons_of_ne (Ne.symm hac), hac]
    rw [hcongr, Finset.sum_add_distrib, ih, Finset.sum_ite_eq']
    simp

private lemma length_of_forall_count_eq_two {k : ℕ} {w : List (Fin k)}
    (hw : ∀ a : Fin k, w.count a = 2) : w.length = 2 * k := by
  have hsum := sum_count_fin_can w
  simp only [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

private lemma mem_doubleOccWords {k : ℕ} {w : List (Fin k)} :
    w ∈ doubleOccWords k ↔ ∀ a : Fin k, w.count a = 2 := by
  simp only [doubleOccWords, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨?_, hw⟩⟩
  have hlen := length_of_forall_count_eq_two hw
  refine ⟨fun i ↦ w.get (i.cast hlen.symm), ?_⟩
  exact ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp

/-- The finite set $C_k$ of all canonical $k$-ary words (double-occurrence words on `Fin k` that are
lexicographically minimal under alphabet permutations). -/
def canonicalWords (k : ℕ) : Finset (List (Fin k)) :=
  (doubleOccWords k).filter fun w ↦ ∀ σ : Equiv.Perm (Fin k), w ≤ w.map σ

lemma canonicalWords_def (k : ℕ) :
    canonicalWords k = (doubleOccWords k).filter fun w ↦ ∀ σ : Equiv.Perm (Fin k), w ≤ w.map σ :=
  rfl

@[simp, grind =]
theorem mem_canonicalWords {k : ℕ} {w : List (Fin k)} :
    w ∈ canonicalWords k ↔ IsCanonicalWord k w := by
  rw [canonicalWords_def, Finset.mem_filter, mem_doubleOccWords, isCanonicalWord_iff]

/-- Every canonical word in $C_k$ has length `2 * k`. -/
theorem IsCanonicalWord.length_eq {k : ℕ} {w : List (Fin k)} (hw : IsCanonicalWord k w) :
    w.length = 2 * k :=
  length_of_forall_count_eq_two hw.1

/-- Every canonical word in $C_k$ is an even $k$-ary word of length `2 * k`. -/
theorem canonicalWords_subset_evenWords (k : ℕ) : canonicalWords k ⊆ evenWords k k := by
  intro w hw
  have hcan := mem_canonicalWords.mp hw
  exact mem_evenWords.mpr ⟨hcan.length_eq, fun a ↦ ⟨1, hcan.1 a⟩⟩

private lemma getElem_ne_of_lt_idxOf {α : Type*} [DecidableEq α] {w : List α} {a : α} {j : ℕ}
    (hj : j < w.length) (hlt : j < w.idxOf a) : w[j] ≠ a := by
  intro heq
  have hmem : a ∈ w := heq ▸ List.getElem_mem hj
  have hj_take : j < (w.take (w.idxOf a)).length := by rw [length_take]; omega
  have htake_mem : (w.take (w.idxOf a))[j] ∈ w.take (w.idxOf a) := List.getElem_mem hj_take
  have htake : a ∈ w.take (w.idxOf a) := by rwa [getElem_take, heq] at htake_mem
  exact absurd ((mem_take_iff_idxOf_lt hmem).mp htake) (lt_irrefl _)

private lemma lex_lt_of_first_diff {α : Type*} [LinearOrder α] {u v : List α} {i : ℕ}
    (hiu : i < u.length) (hiv : i < v.length)
    (heq : ∀ j : ℕ, (hj : j < i) → u[j]'(lt_trans hj hiu) = v[j]'(lt_trans hj hiv))
    (hlt : u[i] < v[i]) : u < v := by
  induction i generalizing u v with
  | zero =>
    rcases u with _ | ⟨x, u'⟩; · simp at hiu
    rcases v with _ | ⟨y, v'⟩; · simp at hiv
    exact Lex.rel hlt
  | succ i ih =>
    rcases u with _ | ⟨x, u'⟩; · simp at hiu
    rcases v with _ | ⟨y, v'⟩; · simp at hiv
    have hxy : x = y := heq 0 (Nat.zero_lt_succ i)
    subst hxy
    exact Lex.cons (ih (Nat.lt_of_succ_lt_succ hiu) (Nat.lt_of_succ_lt_succ hiv)
      (fun j hj ↦ heq (j + 1) (Nat.succ_lt_succ hj)) hlt)

private lemma first_diff_of_le {α : Type*} [LinearOrder α] {u v : List α}
    (hlen : u.length = v.length) (hle : u ≤ v) (hne : u ≠ v) :
    ∃ i : ℕ, ∃ (hiu : i < u.length),
      (∀ j : ℕ, (hj : j < i) → u[j]'(lt_trans hj hiu) = v[j]'(hlen ▸ lt_trans hj hiu)) ∧
      u[i]'hiu < v[i]'(hlen ▸ hiu) := by
  have hlt : List.Lex (· < ·) u v := by
    rcases le_iff_lt_or_eq.mp hle with h | rfl
    · exact h
    · exact absurd rfl hne
  clear hle
  induction u generalizing v with
  | nil =>
    cases length_eq_zero_iff.mp hlen.symm
    exact absurd rfl hne
  | cons x u' ih =>
    rcases v with _ | ⟨y, v'⟩
    · simp at hlen
    · cases hlt with
      | rel hxy =>
        exact ⟨0, Nat.zero_lt_succ _, fun j hj ↦ False.elim (Nat.not_lt_zero j hj), hxy⟩
      | cons hrest =>
        have hlen' : u'.length = v'.length := by simpa using hlen
        have hne' : u' ≠ v' := fun h ↦ hne (congrArg (x :: ·) h)
        obtain ⟨i, hiu, hpref, hi_lt⟩ := ih hlen' hne' hrest
        refine ⟨i + 1, Nat.succ_lt_succ hiu, fun j hj ↦ ?_, hi_lt⟩
        rcases j with _ | j
        · rfl
        · exact hpref j (Nat.lt_of_succ_lt_succ hj)

private lemma idxOf_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : List α) {f : α → β} (hf : Function.Injective f) (a : α) :
    (w.map f).idxOf (f a) = w.idxOf a := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    by_cases hba : b = a
    · subst hba; simp
    · have hfb : f b ≠ f a := fun h ↦ hba (hf h)
      rw [map_cons, idxOf_cons_ne _ hfb, idxOf_cons_ne _ hba, ih]

/-- First-occurrence characterization of canonical words: a word `w : List (Fin k)` belongs to $C_k$
if and only if every letter occurs twice and `a < b` implies `w.idxOf a < w.idxOf b`. -/
theorem isCanonicalWord_iff_idxOf_lt {k : ℕ} {w : List (Fin k)} :
    IsCanonicalWord k w ↔
      (∀ a : Fin k, w.count a = 2) ∧ ∀ a b : Fin k, a < b → w.idxOf a < w.idxOf b := by
  rw [isCanonicalWord_iff]
  refine ⟨fun ⟨hc, hlex⟩ ↦ ⟨hc, fun a b hab ↦ ?_⟩, fun ⟨hc, hidx⟩ ↦ ⟨hc, fun σ ↦ ?_⟩⟩
  · have ha_lt : w.idxOf a < w.length :=
      idxOf_lt_length_iff.mpr (count_pos_iff.mp (by rw [hc a]; omega))
    have hb_lt : w.idxOf b < w.length :=
      idxOf_lt_length_iff.mpr (count_pos_iff.mp (by rw [hc b]; omega))
    by_contra hnot
    have hle_ba : w.idxOf b ≤ w.idxOf a := Nat.le_of_not_lt hnot
    have hne_idx : w.idxOf b ≠ w.idxOf a := by
      intro heq
      have h1 : w[w.idxOf b] = b := getElem_idxOf hb_lt
      have h2 : w[w.idxOf a] = a := getElem_idxOf ha_lt
      have hidx_eq : w[w.idxOf b]'hb_lt = w[w.idxOf a]'ha_lt := by simp [heq]
      exact ne_of_lt hab (h1.symm.trans (hidx_eq.trans h2)).symm
    have hlt_ba : w.idxOf b < w.idxOf a := lt_of_le_of_ne hle_ba hne_idx
    let σ : Equiv.Perm (Fin k) := Equiv.swap a b
    have hmap_lt : w.map σ < w := by
      refine lex_lt_of_first_diff (i := w.idxOf b) (by simpa using hb_lt) hb_lt (fun j hj ↦ ?_) ?_
      · rw [getElem_map]
        have hjw : j < w.length := lt_trans hj hb_lt
        exact Equiv.swap_apply_of_ne_of_ne (getElem_ne_of_lt_idxOf hjw (lt_trans hj hlt_ba))
          (getElem_ne_of_lt_idxOf hjw hj)
      · simp only [getElem_map, getElem_idxOf hb_lt, σ, Equiv.swap_apply_right]
        exact hab
    exact not_lt_of_ge (hlex σ) hmap_lt
  · by_cases heq : w = w.map σ
    · exact le_of_eq heq
    · by_contra hnot
      have hlt_map : w.map σ < w := lt_of_not_ge hnot
      obtain ⟨i, hi_map, hpref, hi_lt⟩ :=
        first_diff_of_le (by simp) (le_of_lt hlt_map) (Ne.symm heq)
      have hiw : i < w.length := by simpa using hi_map
      let c : Fin k := w[i]
      have hsc_lt : σ c < c := by simpa [c] using hi_lt
      have hidx_lt : w.idxOf (σ c) < w.idxOf c := hidx (σ c) c hsc_lt
      have hic_le : w.idxOf c ≤ i := by
        by_contra hgt
        exact getElem_ne_of_lt_idxOf hiw (Nat.lt_of_not_le hgt) rfl
      have hj_lt_i : w.idxOf (σ c) < i := lt_of_lt_of_le hidx_lt hic_le
      have hjw : w.idxOf (σ c) < w.length := lt_trans hj_lt_i hiw
      have hpref_j := hpref (w.idxOf (σ c)) hj_lt_i
      rw [getElem_map, getElem_idxOf hjw] at hpref_j
      have hc_eq : σ c = c := σ.injective hpref_j
      rw [hc_eq] at hsc_lt
      exact lt_irrefl c hsc_lt

/-! ### 2. Exact cardinality $|C_k| = \frac{(2k)!}{k! \cdot 2^k}$ -/

private lemma eq_one_of_strictMono_perm {k : ℕ} {τ : Equiv.Perm (Fin k)} (hτ : StrictMono τ) :
    τ = 1 := by
  ext i
  change (τ i).val = i.val
  suffices ∀ m : ℕ, ∀ x : Fin k, x.val = m → τ x = x from congrArg Fin.val (this i.val i rfl)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x hxm
    have hge : x ≤ τ x := hτ.id_le x
    by_contra hne
    have hlt : x < τ x := lt_of_le_of_ne hge (Ne.symm hne)
    let y : Fin k := τ.symm x
    have hty : τ y = x := τ.apply_symm_apply x
    have hyx : y < x := by
      by_contra hnot
      have hxy : x ≤ y := le_of_not_gt hnot
      have hle_xy : τ x ≤ τ y := hτ.monotone hxy
      rw [hty] at hle_xy
      exact not_lt_of_ge hle_xy hlt
    have hy_fix : τ y = y := ih y.val (by subst hxm; exact hyx) y rfl
    exact ne_of_lt hyx (hy_fix.symm.trans hty)

private lemma surj_canonicalWords_orbit {k : ℕ} {u : List (Fin k)}
    (hcu : ∀ a : Fin k, u.count a = 2) :
    ∃ (w : List (Fin k)) (σ : Equiv.Perm (Fin k)), IsCanonicalWord k w ∧ w.map σ = u := by
  let f : Fin k → ℕ := fun a ↦ u.idxOf a
  have hf_inj : Function.Injective f := by
    intro a b hab
    have ha_lt : u.idxOf a < u.length :=
      idxOf_lt_length_iff.mpr (count_pos_iff.mp (by rw [hcu a]; omega))
    have hb_lt : u.idxOf b < u.length :=
      idxOf_lt_length_iff.mpr (count_pos_iff.mp (by rw [hcu b]; omega))
    have h1 : u[u.idxOf a] = a := getElem_idxOf ha_lt
    have h2 : u[u.idxOf b] = b := getElem_idxOf hb_lt
    have hidx_eq : u[u.idxOf a]'ha_lt = u[u.idxOf b]'hb_lt := by congr 1
    exact h1.symm.trans (hidx_eq.trans h2)
  let σ : Equiv.Perm (Fin k) := Tuple.sort f
  let w : List (Fin k) := u.map σ.symm
  have hu_eq : w.map σ = u := by
    simp only [w, map_map]
    have hcomp : (σ ∘ σ.symm : Fin k → Fin k) = id := by ext x; simp
    rw [hcomp, map_id]
  refine ⟨w, σ, isCanonicalWord_iff_idxOf_lt.mpr ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩, hu_eq⟩
  · have ha : a = σ.symm (σ a) := (σ.symm_apply_apply a).symm
    rw [ha, count_map_of_injective u σ.symm σ.symm.injective, hcu]
  · have hwa : w.idxOf a = f (σ a) := by
      have ha : a = σ.symm (σ a) := (σ.symm_apply_apply a).symm
      conv_lhs => rw [ha]
      exact idxOf_map_injective u σ.symm.injective (σ a)
    have hwb : w.idxOf b = f (σ b) := by
      have hb : b = σ.symm (σ b) := (σ.symm_apply_apply b).symm
      conv_lhs => rw [hb]
      exact idxOf_map_injective u σ.symm.injective (σ b)
    rw [hwa, hwb]
    have hle : f (σ a) ≤ f (σ b) := (Tuple.monotone_sort f) (le_of_lt hab)
    have hne : f (σ a) ≠ f (σ b) := fun h ↦ ne_of_lt hab (σ.injective (hf_inj h))
    exact lt_of_le_of_ne hle hne

private lemma doubleOccWords_equiv_canonicalWords_prod (k : ℕ) :
    (canonicalWords k).card * k.factorial = (doubleOccWords k).card := by
  let φ : List (Fin k) × Equiv.Perm (Fin k) → List (Fin k) := fun p ↦ p.1.map p.2
  have hmaps : ∀ p ∈ canonicalWords k ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k))),
      φ p ∈ doubleOccWords k := by
    rintro ⟨w, σ⟩ hp
    have hcan := mem_canonicalWords.mp (Finset.mem_product.mp hp).1
    refine mem_doubleOccWords.mpr fun b ↦ ?_
    have hb : b = σ (σ.symm b) := (σ.apply_symm_apply b).symm
    rw [hb, count_map_of_injective w σ σ.injective, hcan.1]
  have hinj : ∀ p₁ ∈ canonicalWords k ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k))),
      ∀ p₂ ∈ canonicalWords k ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k))),
      φ p₁ = φ p₂ → p₁ = p₂ := by
    rintro ⟨w₁, σ₁⟩ hp₁ ⟨w₂, σ₂⟩ hp₂ heq
    dsimp only [φ] at heq
    have hc₁ := isCanonicalWord_iff_idxOf_lt.mp
      (mem_canonicalWords.mp (Finset.mem_product.mp hp₁).1)
    have hc₂ := isCanonicalWord_iff_idxOf_lt.mp
      (mem_canonicalWords.mp (Finset.mem_product.mp hp₂).1)
    let τ : Equiv.Perm (Fin k) := σ₂⁻¹ * σ₁
    have hw_map : w₂ = w₁.map τ := by
      calc w₂ = (w₂.map σ₂).map σ₂.symm := by rw [map_map]; simp [Function.comp_def]
        _ = (w₁.map σ₁).map σ₂.symm := by rw [heq]
        _ = w₁.map τ := by rw [map_map]; rfl
    have hτ_mono : StrictMono τ := by
      intro a b hab
      have hidx₂ : w₂.idxOf (τ a) = w₁.idxOf a := by
        rw [hw_map]; exact idxOf_map_injective w₁ τ.injective a
      have hidx₂' : w₂.idxOf (τ b) = w₁.idxOf b := by
        rw [hw_map]; exact idxOf_map_injective w₁ τ.injective b
      have hlt_idx : w₂.idxOf (τ a) < w₂.idxOf (τ b) := by
        rw [hidx₂, hidx₂']; exact hc₁.2 a b hab
      by_contra hnot
      rcases lt_or_eq_of_le (le_of_not_gt hnot) with hlt_ba | heq_ab
      · exact lt_asymm hlt_idx (hc₂.2 (τ b) (τ a) hlt_ba)
      · rw [heq_ab] at hlt_idx; exact lt_irrefl _ hlt_idx
    have hτ1 : τ = 1 := eq_one_of_strictMono_perm hτ_mono
    have hσ : σ₁ = σ₂ := (eq_of_inv_mul_eq_one hτ1).symm
    subst hσ
    have hw12 : w₁ = w₂ := by rw [hw_map, hτ1]; simp
    subst hw12; rfl
  have hsurj : ∀ u ∈ doubleOccWords k,
      ∃ p ∈ canonicalWords k ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k))), φ p = u := by
    intro u hu
    obtain ⟨w, σ, hw, hwu⟩ := surj_canonicalWords_orbit (mem_doubleOccWords.mp hu)
    exact ⟨(w, σ), Finset.mem_product.mpr ⟨mem_canonicalWords.mpr hw, Finset.mem_univ σ⟩, hwu⟩
  have hbij := Finset.card_bij (fun p _ ↦ φ p) hmaps hinj
    (fun b hb ↦ let ⟨a, ha, hab⟩ := hsurj b hb; ⟨a, ha, hab⟩)
  simpa [Finset.card_product, Fintype.card_perm, Fintype.card_fin] using hbij

private def maskFlipFun (k : ℕ) (m : Fin k → Bool) (j : Fin (2 * k)) : Fin (2 * k) :=
  if m ⟨j.val / 2, by omega⟩ then ⟨j.val / 2 * 2 + (1 - j.val % 2), by omega⟩ else j

private lemma maskFlipFun_invol (k : ℕ) (m : Fin k → Bool) (j : Fin (2 * k)) :
    maskFlipFun k m (maskFlipFun k m j) = j := by
  by_cases hm : m ⟨j.val / 2, by omega⟩
  · have hstep : maskFlipFun k m j = ⟨j.val / 2 * 2 + (1 - j.val % 2), by omega⟩ := by
      simp [maskFlipFun, hm]
    rw [hstep]
    have hdiv : (⟨(j.val / 2 * 2 + (1 - j.val % 2)) / 2, by omega⟩ : Fin k) =
        ⟨j.val / 2, by omega⟩ := by ext; dsimp only; omega
    simp only [maskFlipFun, hdiv, hm, ↓reduceIte]
    ext; dsimp only; omega
  · simp [maskFlipFun, hm]

private lemma maskFlipFun_div2 (k : ℕ) (m : Fin k → Bool) (j : Fin (2 * k)) :
    (maskFlipFun k m j).val / 2 = j.val / 2 := by
  simp only [maskFlipFun]
  split_ifs
  · dsimp only; omega
  · rfl

private def maskPerm (k : ℕ) (m : Fin k → Bool) : Equiv.Perm (Fin (2 * k)) :=
  { toFun := maskFlipFun k m
    invFun := maskFlipFun k m
    left_inv := maskFlipFun_invol k m
    right_inv := maskFlipFun_invol k m }

private def wordOfPerm (k : ℕ) (π : Equiv.Perm (Fin (2 * k))) : List (Fin k) :=
  List.ofFn fun i : Fin (2 * k) ↦ ⟨(π i).val / 2, by omega⟩

private def maskOfPerm (k : ℕ) (π : Equiv.Perm (Fin (2 * k))) (a : Fin k) : Bool :=
  decide (π.symm ⟨2 * a.val + 1, by omega⟩ < π.symm ⟨2 * a.val, by omega⟩)

private def permOfWordMask {k : ℕ} (w : List (Fin k)) (m : Fin k → Bool) :
    Equiv.Perm (Fin (2 * k)) :=
  if hlen : w.length = 2 * k then
    maskPerm k m * ((finCongr hlen).permCongr w.stdPerm)
  else 1

private lemma count_wordOfPerm (k : ℕ) (π : Equiv.Perm (Fin (2 * k))) (a : Fin k) :
    (wordOfPerm k π).count a = 2 := by
  let g : Fin (2 * k) → Fin k := fun j ↦ ⟨j.val / 2, by omega⟩
  have hperm : (wordOfPerm k π).Perm (List.ofFn g) := Equiv.Perm.ofFn_comp_perm π g
  rw [hperm.count_eq, ← card_letterPositions]
  have hlen : (List.ofFn g).length = 2 * k := length_ofFn
  have hset : (List.ofFn g).letterPositions a =
      ({⟨2 * a.val, by rw [hlen]; omega⟩, ⟨2 * a.val + 1, by rw [hlen]; omega⟩} :
        Finset (Fin (List.ofFn g).length)) := by
    ext j
    simp only [mem_letterPositions, get_ofFn, g, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, Fin.val_cast]
    have hj : j.val < 2 * k := by have := j.isLt; omega
    omega
  rw [hset, Finset.card_pair]
  intro h; have := congrArg Fin.val h; dsimp only at this; omega

private lemma lexNormalForm_eq_ofFn_div2 {k : ℕ} {w : List (Fin k)}
    (hw : ∀ a : Fin k, w.count a = 2) :
    w.lexNormalForm = List.ofFn (fun j : Fin (2 * k) ↦ ⟨j.val / 2, by omega⟩) := by
  let g : Fin (2 * k) → Fin k := fun j ↦ ⟨j.val / 2, by omega⟩
  have hg_cnt : ∀ a : Fin k, (List.ofFn g).count a = 2 := by
    simpa [wordOfPerm] using count_wordOfPerm k 1
  have hperm : w.Perm (List.ofFn g) := perm_iff_count.mpr fun a ↦ (hw a).trans (hg_cnt a).symm
  rw [lexNormalForm_eq_iff_perm.mpr hperm, lexNormalForm_eq_self_iff, pairwise_iff_getElem]
  intro i j _ _ hij
  simp only [List.getElem_ofFn, g, Fin.le_def]
  omega

private lemma get_stdPerm_div2 {k : ℕ} {w : List (Fin k)} (hw : ∀ a : Fin k, w.count a = 2)
    (i : Fin w.length) : (w.stdPerm i).val / 2 = (w.get i).val := by
  have heq : List.ofFn (fun j : Fin w.length ↦ w.get (w.stdPerm.symm j)) =
      List.ofFn (fun j : Fin (2 * k) ↦ ⟨j.val / 2, by omega⟩) :=
    w.ofFn_get_comp_symm_stdPerm.trans (lexNormalForm_eq_ofFn_div2 hw)
  have hopt := congrArg (fun l : List (Fin k) ↦ l[(w.stdPerm i).val]?) heq
  have hlen1 : (w.stdPerm i).val <
      (List.ofFn (fun j : Fin w.length ↦ w.get (w.stdPerm.symm j))).length := by
    rw [length_ofFn]; exact (w.stdPerm i).isLt
  have hlen2 : (w.stdPerm i).val <
      (List.ofFn (fun j : Fin (2 * k) ↦ (⟨j.val / 2, by omega⟩ : Fin k))).length := by
    rw [← heq]; exact hlen1
  rw [getElem?_eq_getElem hlen1, getElem?_eq_getElem hlen2, Option.some_inj,
    List.getElem_ofFn, List.getElem_ofFn] at hopt
  have hmk : (⟨(w.stdPerm i).val, (w.stdPerm i).isLt⟩ : Fin w.length) = w.stdPerm i := rfl
  rw [hmk, w.stdPerm.symm_apply_apply] at hopt
  exact (congrArg Fin.val hopt).symm

private lemma wordOfPerm_permOfWordMask {k : ℕ} {w : List (Fin k)}
    (hw : ∀ a : Fin k, w.count a = 2) (hlen : w.length = 2 * k) (m : Fin k → Bool) :
    wordOfPerm k (permOfWordMask w m) = w := by
  refine ext_getElem (by simp [wordOfPerm, hlen]) fun i hi₁ hi₂ ↦ ?_
  simp only [wordOfPerm, List.getElem_ofFn, permOfWordMask, hlen, ↓reduceDIte,
    Equiv.Perm.mul_apply]
  change (⟨(maskFlipFun k m (((finCongr hlen).permCongr w.stdPerm) ⟨i, by omega⟩)).val / 2, _⟩ :
    Fin k) = w[i]
  ext; dsimp only
  rw [maskFlipFun_div2]
  have hval : (((finCongr hlen).permCongr w.stdPerm) ⟨i, by omega⟩).val =
      (w.stdPerm ⟨i, hi₂⟩).val := by simp
  rw [hval, get_stdPerm_div2 hw ⟨i, hi₂⟩]; rfl

private lemma maskOfPerm_permOfWordMask {k : ℕ} {w : List (Fin k)}
    (hw : ∀ a : Fin k, w.count a = 2) (hlen : w.length = 2 * k) (m : Fin k → Bool) :
    maskOfPerm k (permOfWordMask w m) = m := by
  ext a
  simp only [maskOfPerm, permOfWordMask, hlen, ↓reduceDIte]
  let σ : Equiv.Perm (Fin (2 * k)) := (finCongr hlen).permCongr w.stdPerm
  have hsymm_app : ∀ x : Fin (2 * k), (maskPerm k m * σ).symm x = σ.symm (maskFlipFun k m x) := by
    intro x
    apply (maskPerm k m * σ).injective
    simp only [Equiv.apply_symm_apply, Equiv.Perm.mul_apply]
    exact (maskFlipFun_invol k m x).symm
  rw [hsymm_app, hsymm_app]
  let j₀ : Fin (2 * k) := ⟨2 * a.val, by omega⟩
  let j₁ : Fin (2 * k) := ⟨2 * a.val + 1, by omega⟩
  have hσ_sp : ∀ x : Fin (2 * k), w.stdPerm ((σ.symm x).cast hlen.symm) = x.cast hlen.symm := by
    intro x
    have happ : σ (σ.symm x) = x := σ.apply_symm_apply x
    have happv : (σ (σ.symm x)).val = x.val := congrArg Fin.val happ
    exact Fin.ext happv
  have hlt_σ : σ.symm j₀ < σ.symm j₁ := by
    let i₀ : Fin w.length := (σ.symm j₀).cast hlen.symm
    let i₁ : Fin w.length := (σ.symm j₁).cast hlen.symm
    have hsp₀ : w.stdPerm i₀ = j₀.cast hlen.symm := hσ_sp j₀
    have hsp₁ : w.stdPerm i₁ = j₁.cast hlen.symm := hσ_sp j₁
    have hget₀ : (w.get i₀).val = a.val := by
      rw [← get_stdPerm_div2 hw i₀, hsp₀]; dsimp [j₀]; omega
    have hget₁ : (w.get i₁).val = a.val := by
      rw [← get_stdPerm_div2 hw i₁, hsp₁]; dsimp [j₁]; omega
    have hget_eq : w.get i₀ = w.get i₁ := Fin.ext (hget₀.trans hget₁.symm)
    have hsp_lt : w.stdPerm i₀ < w.stdPerm i₁ := by
      rw [hsp₀, hsp₁, Fin.lt_def]; dsimp [j₀, j₁]; omega
    rcases w.stdPerm_lt_iff.mp hsp_lt with hlt_g | ⟨_, hi_lt⟩
    · exact absurd hlt_g (by rw [hget_eq]; exact lt_irrefl _)
    · exact hi_lt
  have hj₀_div : (⟨j₀.val / 2, by omega⟩ : Fin k) = a := by ext; dsimp [j₀]; omega
  have hj₁_div : (⟨j₁.val / 2, by omega⟩ : Fin k) = a := by ext; dsimp [j₁]; omega
  cases hm : m a
  · have hf₀ : maskFlipFun k m j₀ = j₀ := by simp [maskFlipFun, hj₀_div, hm]
    have hf₁ : maskFlipFun k m j₁ = j₁ := by simp [maskFlipFun, hj₁_div, hm]
    change decide (σ.symm (maskFlipFun k m j₁) < σ.symm (maskFlipFun k m j₀)) = false
    rw [hf₀, hf₁, decide_eq_false_iff_not]; exact not_lt_of_gt hlt_σ
  · have hf₀ : maskFlipFun k m j₀ = j₁ := by
      simp only [maskFlipFun, hj₀_div, hm, ↓reduceIte]; ext; dsimp [j₀, j₁]; omega
    have hf₁ : maskFlipFun k m j₁ = j₀ := by
      simp only [maskFlipFun, hj₁_div, hm, ↓reduceIte]; ext; dsimp [j₀, j₁]; omega
    change decide (σ.symm (maskFlipFun k m j₁) < σ.symm (maskFlipFun k m j₀)) = true
    rw [hf₀, hf₁, decide_eq_true_iff]; exact hlt_σ

private lemma permOfWordMask_wordOfPerm {k : ℕ} (π : Equiv.Perm (Fin (2 * k))) :
    permOfWordMask (wordOfPerm k π) (maskOfPerm k π) = π := by
  have hlen : (wordOfPerm k π).length = 2 * k := length_ofFn
  simp only [permOfWordMask, hlen, ↓reduceDIte]
  let τ : Equiv.Perm (Fin (wordOfPerm k π).length) :=
    (finCongr hlen).symm.permCongr (maskPerm k (maskOfPerm k π) * π)
  have hτ_eq : τ = (wordOfPerm k π).stdPerm := by
    rw [eq_stdPerm_iff]
    intro i₁ i₂
    let x₁ : Fin (2 * k) := i₁.cast hlen
    let x₂ : Fin (2 * k) := i₂.cast hlen
    have hτ₁ : (τ i₁).val = (maskFlipFun k (maskOfPerm k π) (π x₁)).val := by simp [τ, x₁, maskPerm]
    have hτ₂ : (τ i₂).val = (maskFlipFun k (maskOfPerm k π) (π x₂)).val := by simp [τ, x₂, maskPerm]
    have hg₁ : ((wordOfPerm k π).get i₁).val = (π x₁).val / 2 := by
      rw [get_eq_getElem]; simp [wordOfPerm]; rfl
    have hg₂ : ((wordOfPerm k π).get i₂).val = (π x₂).val / 2 := by
      rw [get_eq_getElem]; simp [wordOfPerm]; rfl
    rw [Fin.lt_def, hτ₁, hτ₂, Fin.lt_def, Fin.ext_iff, Fin.lt_def, hg₁, hg₂]
    change (maskFlipFun k (maskOfPerm k π) (π x₁)).val <
        (maskFlipFun k (maskOfPerm k π) (π x₂)).val ↔
      (π x₁).val / 2 < (π x₂).val / 2 ∨ (π x₁).val / 2 = (π x₂).val / 2 ∧ x₁.val < x₂.val
    by_cases hdiv : (π x₁).val / 2 = (π x₂).val / 2
    · have ha_lt : (π x₁).val / 2 < k := by omega
      let a : Fin k := ⟨(π x₁).val / 2, ha_lt⟩
      by_cases hx_eq : x₁ = x₂
      · rw [hx_eq]; simp
      · have hpx_ne : (π x₁).val ≠ (π x₂).val := fun h ↦ hx_eq (π.injective (Fin.ext h))
        let j₀ : Fin (2 * k) := ⟨2 * a.val, by omega⟩
        let j₁ : Fin (2 * k) := ⟨2 * a.val + 1, by omega⟩
        have hdj₀ : (⟨j₀.val / 2, by omega⟩ : Fin k) = a := by ext; dsimp [j₀]; omega
        have hdj₁ : (⟨j₁.val / 2, by omega⟩ : Fin k) = a := by ext; dsimp [j₁]; omega
        have hcases : (π x₁ = j₀ ∧ π x₂ = j₁) ∨ (π x₁ = j₁ ∧ π x₂ = j₀) := by
          rcases (by dsimp [a] at *; omega :
            ((π x₁).val = 2 * a.val ∧ (π x₂).val = 2 * a.val + 1) ∨
            ((π x₁).val = 2 * a.val + 1 ∧ (π x₂).val = 2 * a.val)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
          · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
        rcases hcases with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · have hs0 : π.symm j₀ = x₁ := π.symm_apply_eq.mpr hx1.symm
          have hs1 : π.symm j₁ = x₂ := π.symm_apply_eq.mpr hx2.symm
          rw [hx1, hx2]
          by_cases hlt_x : x₁ < x₂
          · have hm : maskOfPerm k π a = false := by
              simp [maskOfPerm, j₀, j₁, hs0, hs1, not_lt_of_gt hlt_x]
            have hf0 : (maskFlipFun k (maskOfPerm k π) j₀).val = 2 * a.val := by
              simp [maskFlipFun, hm, j₀]
            have hf1 : (maskFlipFun k (maskOfPerm k π) j₁).val = 2 * a.val + 1 := by
              simp [maskFlipFun, hdj₁, hm, j₁]
            rw [hf0, hf1]
            have : x₁.val < x₂.val := hlt_x; omega
          · have hgt_x : x₂ < x₁ := lt_of_le_of_ne (le_of_not_gt hlt_x) (Ne.symm hx_eq)
            have hm : maskOfPerm k π a = true := by simp [maskOfPerm, j₀, j₁, hs0, hs1, hgt_x]
            have hf0 : (maskFlipFun k (maskOfPerm k π) j₀).val = 2 * a.val + 1 := by
              simp only [maskFlipFun, hdj₀, hm, ↓reduceIte]; dsimp [j₀]; omega
            have hf1 : (maskFlipFun k (maskOfPerm k π) j₁).val = 2 * a.val := by
              simp only [maskFlipFun, hdj₁, hm, ↓reduceIte]; dsimp [j₁]; omega
            rw [hf0, hf1]
            have : x₂.val < x₁.val := hgt_x; omega
        · have hs1 : π.symm j₁ = x₁ := π.symm_apply_eq.mpr hx1.symm
          have hs0 : π.symm j₀ = x₂ := π.symm_apply_eq.mpr hx2.symm
          rw [hx1, hx2]
          by_cases hlt_x : x₁ < x₂
          · have hm : maskOfPerm k π a = true := by simp [maskOfPerm, j₀, j₁, hs0, hs1, hlt_x]
            have hf1 : (maskFlipFun k (maskOfPerm k π) j₁).val = 2 * a.val := by
              simp only [maskFlipFun, hdj₁, hm, ↓reduceIte]; dsimp [j₁]; omega
            have hf0 : (maskFlipFun k (maskOfPerm k π) j₀).val = 2 * a.val + 1 := by
              simp only [maskFlipFun, hdj₀, hm, ↓reduceIte]; dsimp [j₀]; omega
            rw [hf1, hf0]
            have : x₁.val < x₂.val := hlt_x; omega
          · have hgt_x : x₂ < x₁ := lt_of_le_of_ne (le_of_not_gt hlt_x) (Ne.symm hx_eq)
            have hm : maskOfPerm k π a = false := by
              simp [maskOfPerm, j₀, j₁, hs0, hs1, not_lt_of_gt hgt_x]
            have hf1 : (maskFlipFun k (maskOfPerm k π) j₁).val = 2 * a.val + 1 := by
              simp [maskFlipFun, hdj₁, hm, j₁]
            have hf0 : (maskFlipFun k (maskOfPerm k π) j₀).val = 2 * a.val := by
              simp [maskFlipFun, hm, j₀]
            rw [hf1, hf0]
            have : x₂.val < x₁.val := hgt_x; omega
    · have hd1 := maskFlipFun_div2 k (maskOfPerm k π) (π x₁)
      have hd2 := maskFlipFun_div2 k (maskOfPerm k π) (π x₂)
      omega
  have hcongr : (finCongr hlen).permCongr (wordOfPerm k π).stdPerm =
      maskPerm k (maskOfPerm k π) * π := by
    rw [← hτ_eq]; ext x; simp [τ]
  rw [hcongr, ← mul_assoc]
  have hinv : maskPerm k (maskOfPerm k π) * maskPerm k (maskOfPerm k π) = 1 := by
    ext x; exact congrArg Fin.val (maskFlipFun_invol k (maskOfPerm k π) x)
  rw [hinv, one_mul]

private lemma card_doubleOccWords_mul_two_pow (k : ℕ) :
    (doubleOccWords k).card * 2 ^ k = (2 * k).factorial := by
  let S_dom := doubleOccWords k ×ˢ (Finset.univ : Finset (Fin k → Bool))
  have hbij := Finset.card_bij (fun p _ ↦ permOfWordMask p.1 p.2)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have hw₁ := mem_doubleOccWords.mp (Finset.mem_product.mp hp₁).1
      have hw₂ := mem_doubleOccWords.mp (Finset.mem_product.mp hp₂).1
      have hl₁ := length_of_forall_count_eq_two hw₁
      have hl₂ := length_of_forall_count_eq_two hw₂
      have hw_eq : p₁.1 = p₂.1 := by
        calc p₁.1 = wordOfPerm k (permOfWordMask p₁.1 p₁.2) :=
              (wordOfPerm_permOfWordMask hw₁ hl₁ p₁.2).symm
          _ = wordOfPerm k (permOfWordMask p₂.1 p₂.2) := by rw [heq]
          _ = p₂.1 := wordOfPerm_permOfWordMask hw₂ hl₂ p₂.2
      have hm_eq : p₁.2 = p₂.2 := by
        calc p₁.2 = maskOfPerm k (permOfWordMask p₁.1 p₁.2) :=
              (maskOfPerm_permOfWordMask hw₁ hl₁ p₁.2).symm
          _ = maskOfPerm k (permOfWordMask p₂.1 p₂.2) := by rw [heq]
          _ = p₂.2 := maskOfPerm_permOfWordMask hw₂ hl₂ p₂.2
      exact Prod.ext hw_eq hm_eq)
    (fun π _ ↦
      ⟨(wordOfPerm k π, maskOfPerm k π),
        Finset.mem_product.mpr ⟨mem_doubleOccWords.mpr (count_wordOfPerm k π), Finset.mem_univ _⟩,
        permOfWordMask_wordOfPerm π⟩)
  simpa [S_dom, Finset.card_product, Fintype.card_perm, Fintype.card_fin] using hbij

/-- Exact multiplicative identity $|C_k| \cdot (k! \cdot 2^k) = (2k)!$ for the number of canonical
words over a $k$-letter alphabet. -/
theorem card_canonicalWords_mul (k : ℕ) :
    (canonicalWords k).card * (k.factorial * 2 ^ k) = (2 * k).factorial := by
  rw [← Nat.mul_assoc, doubleOccWords_equiv_canonicalWords_prod, card_doubleOccWords_mul_two_pow]

/-- Exact formula $|C_k| = \frac{(2k)!}{k! \cdot 2^k}$ for the number of canonical words over a
$k$-letter alphabet. -/
theorem card_canonicalWords (k : ℕ) :
    (canonicalWords k).card = (2 * k).factorial / (k.factorial * 2 ^ k) := by
  have hpos : 0 < k.factorial * 2 ^ k := Nat.mul_pos (Nat.factorial_pos k) (by positivity)
  rw [← card_canonicalWords_mul k, Nat.mul_div_cancel _ hpos]

/-- For $k = 2$, there are $|C_2| = 3$ canonical words (`AABB`, `ABAB`, `ABBA`). -/
theorem card_canonicalWords_two : (canonicalWords 2).card = 3 := by
  rw [card_canonicalWords]; decide

/-- For $k = 3$, there are $|C_3| = 15$ canonical words. -/
theorem card_canonicalWords_three : (canonicalWords 3).card = 15 := by
  rw [card_canonicalWords]; decide

/-! ### 3. Reduction of permutation covering sets at $n = k$ to $C_k$ -/

private lemma exists_doubleOcc_lift_of_evenWords {k : ℕ} {w : List (Fin k)}
    (hw : w ∈ evenWords k k) :
    ∃ (u : List (Fin k)) (f : Fin k → Fin k), (∀ a : Fin k, u.count a = 2) ∧ u.map f = w := by
  obtain ⟨hlen, hev⟩ := mem_evenWords.mp hw
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [Nat.mul_zero, length_eq_zero_iff] at hlen; subst hlen
    exact ⟨[], id, fun a ↦ Fin.elim0 a, rfl⟩
  · let w_fn : Fin (2 * k) → Fin k := fun i ↦ w.get (i.cast hlen.symm)
    let π : Equiv.Perm (Fin (2 * k)) := Tuple.sort w_fn
    let f : Fin k → Fin k := fun r ↦ w_fn (π ⟨2 * r.val, by omega⟩)
    let u_sorted : Fin (2 * k) → Fin k := fun j ↦ ⟨j.val / 2, by omega⟩
    let u : List (Fin k) := List.ofFn fun i : Fin (2 * k) ↦ u_sorted (π.symm i)
    have hpair_eq : ∀ r : Fin k,
        w_fn (π ⟨2 * r.val + 1, by omega⟩) = w_fn (π ⟨2 * r.val, by omega⟩) := by
      intro r
      let sorted_list : List (Fin k) := List.ofFn (w_fn ∘ π)
      have hperm_sorted : sorted_list.Perm w := by
        have hw_eq : List.ofFn w_fn = w :=
          ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [w_fn]
        exact (Equiv.Perm.ofFn_comp_perm π w_fn).trans (by rw [hw_eq])
      have hmono : Monotone (w_fn ∘ π) := Tuple.monotone_sort w_fn
      by_contra hne
      have hle : (w_fn ∘ π) ⟨2 * r.val, by omega⟩ ≤ (w_fn ∘ π) ⟨2 * r.val + 1, by omega⟩ :=
        hmono (Fin.mk_le_mk.mpr (by omega))
      have hlt : (w_fn ∘ π) ⟨2 * r.val, by omega⟩ < (w_fn ∘ π) ⟨2 * r.val + 1, by omega⟩ :=
        lt_of_le_of_ne hle (Ne.symm hne)
      let c := (w_fn ∘ π) ⟨2 * r.val, by omega⟩
      have hcard_le : (Finset.univ.filter fun j : Fin (2 * k) ↦ (w_fn ∘ π) j ≤ c).card =
          2 * r.val + 1 := by
        have hset : (Finset.univ.filter fun j : Fin (2 * k) ↦ (w_fn ∘ π) j ≤ c) =
            Finset.univ.filter (fun j : Fin (2 * k) ↦ j.val < 2 * r.val + 1) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
          · by_contra hge
            have hgt : c < (w_fn ∘ π) j :=
              lt_of_lt_of_le hlt (hmono (Fin.mk_le_mk.mpr (by omega)))
            exact not_lt_of_ge hj hgt
          · exact hmono (Fin.mk_le_mk.mpr (by omega))
        rw [hset]
        exact (Finset.card_bij (fun j _ ↦ j.val)
          (fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_range.mpr hj)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, by rw [Finset.mem_range] at hm; omega⟩,
            by rw [Finset.mem_range] at hm; simp only [Finset.mem_filter, Finset.mem_univ,
              true_and]; exact hm, rfl⟩)).trans (Finset.card_range _)
      have hbiU : (Finset.univ.filter fun j : Fin (2 * k) ↦ (w_fn ∘ π) j ≤ c) =
          (Finset.univ.filter fun b : Fin k ↦ b ≤ c).biUnion
            (fun b ↦ Finset.univ.filter fun j : Fin (2 * k) ↦ (w_fn ∘ π) j = b) := by
        ext j; simp
      have hdisj : Set.PairwiseDisjoint (Finset.univ.filter fun b : Fin k ↦ b ≤ c : Set (Fin k))
          (fun b ↦ Finset.univ.filter fun j : Fin (2 * k) ↦ (w_fn ∘ π) j = b) := by
        intro b₁ _ b₂ _ hne_b
        refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact hne_b (hj₁.symm.trans hj₂)
      have heven_card : Even (Finset.univ.filter fun j : Fin (2 * k) ↦ (w_fn ∘ π) j ≤ c).card := by
        rw [hbiU, Finset.card_biUnion hdisj]
        refine Finset.even_sum _ fun b _ ↦ ?_
        have hfb_card : (Finset.univ.filter fun j : Fin (2 * k) ↦ (w_fn ∘ π) j = b).card =
            sorted_list.count b := by
          rw [← card_letterPositions]
          refine Finset.card_bij (fun j _ ↦ j.cast (by simp [sorted_list]))
            (fun j hj ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              rw [mem_letterPositions]; simpa [sorted_list, get_ofFn] using hj)
            (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun j hj ↦ ⟨j.cast (by simp [sorted_list]), by
              rw [mem_letterPositions] at hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hval : sorted_list.get j = (w_fn ∘ π) (j.cast (by simp [sorted_list])) := by
                simp only [sorted_list, get_eq_getElem, List.getElem_ofFn]; rfl
              rwa [← hval], by ext; rfl⟩)
        rw [hfb_card, hperm_sorted.count_eq]
        exact hev b
      rw [hcard_le] at heven_card
      obtain ⟨m, hm⟩ := heven_card
      omega
    refine ⟨u, f, fun a ↦ ?_, ?_⟩
    · have hu_perm : u.Perm (List.ofFn u_sorted) :=
        Equiv.Perm.ofFn_comp_perm π.symm u_sorted
      rw [hu_perm.count_eq, ← card_letterPositions]
      have hlen_u : (List.ofFn u_sorted).length = 2 * k := length_ofFn
      have htwo : ((List.ofFn u_sorted).letterPositions a).card =
          ({⟨2 * a.val, by rw [hlen_u]; omega⟩,
            ⟨2 * a.val + 1, by rw [hlen_u]; omega⟩} :
            Finset (Fin (List.ofFn u_sorted).length)).card := by
        refine congrArg Finset.card ?_
        ext j
        simp only [mem_letterPositions, get_ofFn, u_sorted, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]
        have hj : j.val < 2 * k := by have := j.isLt; omega
        omega
      rw [htwo, Finset.card_pair]
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    · refine ext_getElem (by simp [u, hlen]) fun i hi₁ hi₂ ↦ ?_
      simp only [getElem_map, u, List.getElem_ofFn, u_sorted]
      have hik : i < 2 * k := by rw [length_map, length_ofFn] at hi₁; exact hi₁
      let j := π.symm ⟨i, hik⟩
      have hij : π j = ⟨i, hik⟩ := π.apply_symm_apply _
      have hj_lt : j.val / 2 < k := by have := j.isLt; omega
      have hmod : j.val % 2 = 0 ∨ j.val % 2 = 1 := Nat.mod_two_eq_zero_or_one j.val
      rcases hmod with hj0 | hj1
      · have hj_eq : (⟨2 * (j.val / 2), by omega⟩ : Fin (2 * k)) = j :=
          Fin.ext (by dsimp only; omega)
        have hf_arg :
            (⟨(π.symm ⟨i, by rw [length_map, length_ofFn] at hi₁; exact hi₁⟩).val / 2,
              by have := (π.symm ⟨i, by rw [length_map, length_ofFn] at hi₁; exact hi₁⟩).isLt
                 omega⟩ : Fin k) = ⟨j.val / 2, hj_lt⟩ := rfl
        change f ⟨(π.symm ⟨i, by rw [length_map, length_ofFn] at hi₁; exact hi₁⟩).val / 2, _⟩ = w[i]
        rw [hf_arg]
        dsimp only [f]
        rw [hj_eq, hij]
        rfl
      · have hj_eq : (⟨2 * (j.val / 2) + 1, by omega⟩ : Fin (2 * k)) = j :=
          Fin.ext (by dsimp only; omega)
        have hp := hpair_eq ⟨j.val / 2, hj_lt⟩
        have hf_arg :
            (⟨(π.symm ⟨i, by rw [length_map, length_ofFn] at hi₁; exact hi₁⟩).val / 2,
              by have := (π.symm ⟨i, by rw [length_map, length_ofFn] at hi₁; exact hi₁⟩).isLt
                 omega⟩ : Fin k) = ⟨j.val / 2, hj_lt⟩ := rfl
        change f ⟨(π.symm ⟨i, by rw [length_map, length_ofFn] at hi₁; exact hi₁⟩).val / 2, _⟩ = w[i]
        rw [hf_arg]
        dsimp only [f]
        rw [← hp, hj_eq, hij]
        rfl

/-- Covering-set reduction to canonical words ($C_k$): a set of permutations
`X : Finset (Equiv.Perm (Fin k))` covers all even $k$-ary words of length $2k$ if and only if `X`
covers all canonical words `w ∈ canonicalWords k`. -/
theorem isPermCoveringSet_iff_forall_canonicalWords (k : ℕ) (X : Finset (Equiv.Perm (Fin k))) :
    IsPermCoveringSet k k X ↔ ∀ w ∈ canonicalWords k, ∃ γ ∈ X, IsShufflePermSquare γ w := by
  rw [isPermCoveringSet_iff]
  refine ⟨fun h w hw ↦ h w (canonicalWords_subset_evenWords k hw), fun h w hw ↦ ?_⟩
  obtain ⟨u, f, hcu, rfl⟩ := exists_doubleOcc_lift_of_evenWords hw
  obtain ⟨w₀, σ, hw₀, rfl⟩ := surj_canonicalWords_orbit hcu
  obtain ⟨γ, hγX, hγw₀⟩ := h w₀ (mem_canonicalWords.mpr hw₀)
  refine ⟨γ, hγX, ?_⟩
  rw [map_map]
  exact hγw₀.map (f ∘ σ)

end Papers.arxiv_2308_13882
