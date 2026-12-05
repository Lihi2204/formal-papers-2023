module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalie Behague, Akina Kuperus, Natasha
   Morrison, Ashna Wright, "Improved Bounds for Cross-Sperner Systems", arXiv:2302.02516,
   https://arxiv.org/abs/2302.02516, DOI: https://doi.org/10.37236/11860. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02516.Comparability

import Mathlib.Tactic

/-!
# Comparability Number of the Star-Like Antichain

This module constructs the $(k - 1)$-element star-like antichain
$\mathcal{A} = \{F_0, \dots, F_{k-2}\} \subseteq \mathcal{P}(\mathrm{Fin}\ n)$ with
$F_i = \{i\} \cup \{n - \ell, \dots, n - 1\}$ (for $k - 1 + \ell \le n$) and computes the exact
cardinalities of its upward closure, downward closure, poset convex hull, and comparability
number:
$$c(\mathcal{A}) = k \cdot 2^{\ell} + 2^{n - \ell}\Bigl(1 - \frac{1}{2^{k-1}}\Bigr) - (k - 1).$$

## Main declarations

- `Papers.arxiv_2302_02516.tailBlock`: common tail set
  $\{x \in \mathrm{Fin}\ n : n - \ell \le x\}$.
- `Papers.arxiv_2302_02516.starAntichainMember`: $F_i = \{i\} \cup G(n, \ell)$.
- `Papers.arxiv_2302_02516.starAntichain`: the antichain $\mathcal{A} = \{F_0, \dots, F_{k-2}\}$.
- `Papers.arxiv_2302_02516.compNum_starAntichain`: exact comparability number formula
  (Lemma `lem:antichain`).

## Source correspondence

From `sperner20230201.tex` (arXiv:2302.02516):

- Section 4.1: `tailBlock`, `starAntichainMember`, `starAntichain`,
  `card_upsetClosure_starAntichain`, `card_downsetClosure_starAntichain`,
  `posetConvexHull_starAntichain`, `compNum_starAntichain`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_02516

open Finset

section AntichainCounting

/-- The common tail set $G(n, \ell) = \{x \in \mathrm{Fin}\ n : n - \ell \le x\}$ of size $\ell$
(when $\ell \le n$). -/
def tailBlock (n ℓ : ℕ) : Finset (Fin n) :=
  univ.filter fun x : Fin n ↦ n - ℓ ≤ x.val

/-- The $i$-th set $F_i = \{i\} \cup G(n, \ell)$ in the antichain construction of Section 4.1,
indexed by $i \in \mathrm{Fin}\ (k - 1)$ assuming $k - 1 + \ell \le n$. -/
def starAntichainMember {n k ℓ : ℕ} (h : k - 1 + ℓ ≤ n) (i : Fin (k - 1)) : Finset (Fin n) :=
  insert ⟨i.val, by omega⟩ (tailBlock n ℓ)

/-- The antichain $\mathcal{A} = \{F_0, \dots, F_{k-2}\} \subseteq \mathcal{P}(\mathrm{Fin}\ n)$
with $F_i = \{i\} \cup \{n - \ell, \dots, n - 1\}$. -/
def starAntichain {n k ℓ : ℕ} (h : k - 1 + ℓ ≤ n) : Finset (Finset (Fin n)) :=
  univ.image (starAntichainMember h)

/-- Definitional unfolding of `tailBlock`. -/
lemma tailBlock_def (n ℓ : ℕ) :
    tailBlock n ℓ = univ.filter fun x : Fin n ↦ n - ℓ ≤ x.val :=
  rfl

/-- Definitional unfolding of `starAntichainMember`. -/
lemma starAntichainMember_def {n k ℓ : ℕ} (h : k - 1 + ℓ ≤ n) (i : Fin (k - 1)) :
    starAntichainMember h i = insert ⟨i.val, by omega⟩ (tailBlock n ℓ) :=
  rfl

/-- Definitional unfolding of `starAntichain`. -/
lemma starAntichain_def {n k ℓ : ℕ} (h : k - 1 + ℓ ≤ n) :
    starAntichain h = univ.image (starAntichainMember h) :=
  rfl

/-- Each `starAntichainMember h i` belongs to `starAntichain h`. -/
lemma starAntichainMember_mem_starAntichain {n k ℓ : ℕ} (h : k - 1 + ℓ ≤ n) (i : Fin (k - 1)) :
    starAntichainMember h i ∈ starAntichain h :=
  mem_image_of_mem _ (mem_univ i)

/-- Cardinality of `tailBlock n ℓ` is `ℓ` when `ℓ ≤ n`. -/
lemma card_tailBlock {n ℓ : ℕ} (hℓ : ℓ ≤ n) : #(tailBlock n ℓ) = ℓ := by
  let f : Fin ℓ → Fin n := fun j ↦ ⟨n - ℓ + j.val, by omega⟩
  have hinj : Function.Injective f := fun j₁ j₂ hj ↦
    Fin.ext (by
      have hval : (f j₁).val = (f j₂).val := congrArg Fin.val hj
      dsimp only [f] at hval
      omega)
  have hEq : tailBlock n ℓ = univ.image f := by
    ext x
    simp only [tailBlock, mem_filter, mem_univ, true_and, mem_image, f]
    constructor
    · intro hx
      exact ⟨⟨x.val - (n - ℓ), by omega⟩, by ext; dsimp; omega⟩
    · rintro ⟨j, rfl⟩
      dsimp only
      omega
  rw [hEq, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

/-- Distinct members of `starAntichain h` are incomparable under inclusion. -/
lemma starAntichainMember_incomparable {n k ℓ : ℕ} (h : k - 1 + ℓ ≤ n) {i j : Fin (k - 1)}
    (hij : i ≠ j) : ¬ starAntichainMember h i ⊆ starAntichainMember h j := by
  intro hsub
  have hmem : (⟨i.val, by omega⟩ : Fin n) ∈ starAntichainMember h j :=
    hsub (mem_insert_self _ _)
  simp only [starAntichainMember, tailBlock, mem_insert, mem_filter, mem_univ, true_and] at hmem
  rcases hmem with heq | hge
  · have hval : i.val = j.val := by simpa using congrArg Fin.val heq
    exact hij (Fin.ext hval)
  · have := i.isLt; omega

/-- `starAntichainMember h` is injective on `Fin (k - 1)`. -/
lemma starAntichainMember_injective {n k ℓ : ℕ} (h : k - 1 + ℓ ≤ n) :
    Function.Injective (starAntichainMember h) := fun i j hij ↦ by
  by_contra hne
  exact starAntichainMember_incomparable h hne (hij ▸ Subset.rfl)

/-- Cardinality of `starAntichain h` is `k - 1`. -/
lemma card_starAntichain {n k ℓ : ℕ} (h : k - 1 + ℓ ≤ n) :
    #(starAntichain h) = k - 1 := by
  rw [starAntichain, card_image_of_injective _ (starAntichainMember_injective h), card_univ,
    Fintype.card_fin]

/-- Cardinality of the upward closure of `starAntichain h`:
$|\mathcal{U}_{\mathcal{A}}| = 2^{n - \ell} - 2^{n - \ell - (k - 1)}$. -/
lemma card_upsetClosure_starAntichain {n k ℓ : ℕ} (h : k - 1 + ℓ ≤ n) :
    #(upsetClosure (starAntichain h)) = 2 ^ (n - ℓ) - 2 ^ (n - ℓ - (k - 1)) := by
  set allTail : Finset (Finset (Fin n)) := univ.filter fun X ↦ tailBlock n ℓ ⊆ X
  set avoidHead : Finset (Finset (Fin n)) :=
    univ.filter fun X ↦ tailBlock n ℓ ⊆ X ∧ ∀ x ∈ X, ¬ x.val < k - 1
  have hSub : avoidHead ⊆ allTail := fun X hX ↦ by
    simp only [avoidHead, allTail, mem_filter, mem_univ, true_and] at hX ⊢
    exact hX.1
  have hEq : upsetClosure (starAntichain h) = allTail \ avoidHead := by
    ext X
    simp only [mem_upsetClosure, starAntichain, mem_image, mem_univ, true_and, mem_sdiff,
      allTail, avoidHead, mem_filter, not_and, not_forall, not_not]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hsub⟩
      have hT : tailBlock n ℓ ⊆ X := (subset_insert _ _).trans hsub
      refine ⟨hT, fun _ ↦ ⟨⟨i.val, by omega⟩, hsub (mem_insert_self _ _), i.isLt⟩⟩
    · rintro ⟨hT, hEx⟩
      obtain ⟨x, hxX, hxlt⟩ := hEx hT
      refine ⟨starAntichainMember h ⟨x.val, hxlt⟩, ⟨⟨x.val, hxlt⟩, rfl⟩, ?_⟩
      exact insert_subset hxX hT
  have hAllCard : #allTail = 2 ^ (n - ℓ) := by
    have h1 : allTail = upsetClosure {tailBlock n ℓ} := by
      ext X; simp [allTail]
    rw [h1, card_upsetClosure_singleton, Fintype.card_fin, card_tailBlock (by omega)]
  have hAvoidCard : #avoidHead = 2 ^ (n - ℓ - (k - 1)) := by
    let freeSet : Finset (Fin n) := univ.filter fun x : Fin n ↦ k - 1 ≤ x.val ∧ x.val < n - ℓ
    have hFreeCard : #freeSet = n - ℓ - (k - 1) := by
      let f : Fin (n - ℓ - (k - 1)) → Fin n := fun j ↦ ⟨k - 1 + j.val, by omega⟩
      have hinj : Function.Injective f := fun j₁ j₂ hj ↦
        Fin.ext (by
          have hval : (f j₁).val = (f j₂).val := congrArg Fin.val hj
          dsimp only [f] at hval
          omega)
      have hfeq : freeSet = univ.image f := by
        ext x
        simp only [freeSet, mem_filter, mem_univ, true_and, mem_image, f]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨x.val - (k - 1), by omega⟩, by ext; dsimp; omega⟩
        · rintro ⟨j, rfl⟩
          dsimp only
          have := j.isLt
          exact ⟨by omega, by omega⟩
      rw [hfeq, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    have hDisj : Disjoint (tailBlock n ℓ) freeSet := by
      rw [disjoint_left]; intro x h1 h2
      simp only [tailBlock, freeSet, mem_filter, mem_univ, true_and] at h1 h2
      omega
    have hAvoidEq : avoidHead = freeSet.powerset.image (fun T ↦ tailBlock n ℓ ∪ T) := by
      ext X
      simp only [avoidHead, mem_filter, mem_univ, true_and, mem_image, mem_powerset]
      constructor
      · rintro ⟨hT, hno⟩
        refine ⟨X \ tailBlock n ℓ, ?_, union_sdiff_of_subset hT⟩
        intro x hx
        rw [mem_sdiff] at hx
        simp only [freeSet, tailBlock, mem_filter, mem_univ, true_and] at hx ⊢
        have := hno x hx.1
        omega
      · rintro ⟨T, hTsub, rfl⟩
        refine ⟨subset_union_left, fun x hx ↦ ?_⟩
        rcases mem_union.mp hx with hxt | hxf
        · simp only [tailBlock, mem_filter, mem_univ, true_and] at hxt; omega
        · have hxf' := hTsub hxf
          simp only [freeSet, mem_filter, mem_univ, true_and] at hxf'; omega
    have hinj :
        Set.InjOn (fun T ↦ tailBlock n ℓ ∪ T) (freeSet.powerset : Set (Finset (Fin n))) := by
      intro T₁ hT₁ T₂ hT₂ hU
      rw [mem_coe, mem_powerset] at hT₁ hT₂
      have hd₁ : Disjoint T₁ (tailBlock n ℓ) := (hDisj.mono_right hT₁).symm
      have hd₂ : Disjoint T₂ (tailBlock n ℓ) := (hDisj.mono_right hT₂).symm
      have h1 : (tailBlock n ℓ ∪ T₁) \ tailBlock n ℓ = T₁ := by
        rw [union_sdiff_left, hd₁.sdiff_eq_left]
      have h2 : (tailBlock n ℓ ∪ T₂) \ tailBlock n ℓ = T₂ := by
        rw [union_sdiff_left, hd₂.sdiff_eq_left]
      have hU' : tailBlock n ℓ ∪ T₁ = tailBlock n ℓ ∪ T₂ := hU
      rw [← h1, hU', h2]
    rw [hAvoidEq, card_image_of_injOn hinj, card_powerset, hFreeCard]
  rw [hEq, card_sdiff_of_subset hSub, hAllCard, hAvoidCard]

/-- Cardinality of the downward closure of `starAntichain h` when $k \ge 2$:
$|\mathcal{D}_{\mathcal{A}}| = k \cdot 2^{\ell}$. -/
lemma card_downsetClosure_starAntichain {n k ℓ : ℕ} (hk : 2 ≤ k) (h : k - 1 + ℓ ≤ n) :
    #(downsetClosure (starAntichain h)) = k * 2 ^ ℓ := by
  set base := (tailBlock n ℓ).powerset
  set copy : Fin (k - 1) → Finset (Finset (Fin n)) :=
    fun i ↦ base.image (insert (⟨i.val, by omega⟩ : Fin n))
  have hEq : downsetClosure (starAntichain h) = base ∪ univ.biUnion copy := by
    ext X
    simp only [mem_downsetClosure, starAntichain, mem_image, mem_univ, true_and, mem_union,
      base, copy, mem_powerset, mem_biUnion]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hsub⟩
      by_cases hi : (⟨i.val, by omega⟩ : Fin n) ∈ X
      · right
        refine ⟨i, X.erase ⟨i.val, by omega⟩, ?_, insert_erase hi⟩
        intro y hy
        have hy' := mem_erase.mp hy
        have := hsub hy'.2
        simp only [starAntichainMember, mem_insert] at this
        exact this.resolve_left hy'.1
      · left
        intro y hy
        have := hsub hy
        simp only [starAntichainMember, mem_insert] at this
        exact this.resolve_left (fun hEq ↦ hi (hEq ▸ hy))
    · rintro (hX | ⟨i, Y, hY, rfl⟩)
      · exact ⟨starAntichainMember h ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩,
          hX.trans (subset_insert _ _)⟩
      · exact ⟨starAntichainMember h i, ⟨i, rfl⟩, insert_subset_insert _ hY⟩
  have hDisjBase : Disjoint base (univ.biUnion copy) := by
    rw [disjoint_left]
    intro X hXb hXc
    obtain ⟨i, -, hY⟩ := mem_biUnion.mp hXc
    obtain ⟨Y, -, rfl⟩ := mem_image.mp hY
    have hmem := mem_powerset.mp hXb (mem_insert_self _ Y)
    simp only [tailBlock, mem_filter, mem_univ, true_and] at hmem
    have := i.isLt; omega
  have hDisjCopy : Pairwise fun i j : Fin (k - 1) ↦ Disjoint (copy i) (copy j) := by
    intro i j hij
    rw [disjoint_left]
    intro X hXi hXj
    obtain ⟨Y₁, hY₁, rfl⟩ := mem_image.mp hXi
    obtain ⟨Y₂, hY₂, hEq⟩ := mem_image.mp hXj
    have hmem : (⟨i.val, by omega⟩ : Fin n) ∈ insert (⟨j.val, by omega⟩ : Fin n) Y₂ := by
      rw [hEq]; exact mem_insert_self _ _
    rcases mem_insert.mp hmem with hji | hY₂mem
    · have hval : i.val = j.val := by simpa using congrArg Fin.val hji
      exact hij (Fin.ext hval)
    · have ht := mem_powerset.mp hY₂ hY₂mem
      simp only [tailBlock, mem_filter, mem_univ, true_and] at ht
      have := i.isLt; omega
  have hCopyCard : ∀ i : Fin (k - 1), #(copy i) = 2 ^ ℓ := fun i ↦ by
    have hinj :
        Set.InjOn (insert (⟨i.val, by omega⟩ : Fin n)) (base : Set (Finset (Fin n))) := by
      intro Y₁ hY₁ Y₂ hY₂ hEq
      have hnot₁ : (⟨i.val, by omega⟩ : Fin n) ∉ Y₁ := fun hm ↦ by
        have ht := mem_powerset.mp (mem_coe.mp hY₁) hm
        simp only [tailBlock, mem_filter, mem_univ, true_and] at ht
        have := i.isLt; omega
      have hnot₂ : (⟨i.val, by omega⟩ : Fin n) ∉ Y₂ := fun hm ↦ by
        have ht := mem_powerset.mp (mem_coe.mp hY₂) hm
        simp only [tailBlock, mem_filter, mem_univ, true_and] at ht
        have := i.isLt; omega
      have := congrArg (fun S : Finset (Fin n) ↦ S.erase ⟨i.val, by omega⟩) hEq
      simpa [erase_insert hnot₁, erase_insert hnot₂] using this
    rw [card_image_of_injOn hinj, card_powerset, card_tailBlock (by omega)]
  rw [hEq, card_union_of_disjoint hDisjBase, card_biUnion (fun i _ j _ hij ↦ hDisjCopy hij)]
  rw [sum_congr rfl (fun i _ ↦ hCopyCard i), sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    card_powerset, card_tailBlock (by omega)]
  have hsum : 2 ^ ℓ + (k - 1) * 2 ^ ℓ = k * 2 ^ ℓ := by
    calc 2 ^ ℓ + (k - 1) * 2 ^ ℓ = (1 + (k - 1)) * 2 ^ ℓ := by ring
      _ = k * 2 ^ ℓ := by congr 1; omega
  exact hsum

/-- Since `starAntichain h` is an antichain, its poset convex hull equals itself. -/
lemma posetConvexHull_starAntichain {n k ℓ : ℕ} (h : k - 1 + ℓ ≤ n) :
    posetConvexHull (starAntichain h) = starAntichain h := by
  refine Subset.antisymm ?_ (subset_posetConvexHull _)
  intro Z hZ
  obtain ⟨⟨X, hX, hXZ⟩, ⟨Y, hY, hZY⟩⟩ := mem_posetConvexHull.mp hZ
  obtain ⟨i, _, rfl⟩ := mem_image.mp hX
  obtain ⟨j, _, rfl⟩ := mem_image.mp hY
  have hij : i = j := by
    by_contra hne
    exact starAntichainMember_incomparable h hne (hXZ.trans hZY)
  subst hij
  have hEq : Z = starAntichainMember h i := Subset.antisymm hZY hXZ
  exact hEq ▸ mem_image_of_mem _ (mem_univ i)

/-- Exact comparability number of the antichain $\mathcal{A} = \{F_0, \dots, F_{k-2}\}$ where
$F_i = \{i\} \cup \{n - \ell, \dots, n - 1\}$:
$c(\mathcal{A}) = k \cdot 2^{\ell} + 2^{n - \ell}(1 - 2^{-(k - 1)}) - (k - 1)$. -/
theorem compNum_starAntichain {n k ℓ : ℕ} (hk : 2 ≤ k) (h : k - 1 + ℓ ≤ n) :
    (compNum (starAntichain h) : ℝ) =
      (k : ℝ) * (2 : ℝ) ^ ℓ + (2 : ℝ) ^ (n - ℓ) * (1 - 1 / (2 : ℝ) ^ (k - 1)) -
        ((k - 1 : ℕ) : ℝ) := by
  have hIE := compNum_add_card_posetConvexHull (starAntichain h)
  rw [posetConvexHull_starAntichain h, card_starAntichain h, card_upsetClosure_starAntichain h,
    card_downsetClosure_starAntichain hk h] at hIE
  have hpow_le : 2 ^ (n - ℓ - (k - 1)) ≤ 2 ^ (n - ℓ) :=
    Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  have hIER : (compNum (starAntichain h) : ℝ) + ((k - 1 : ℕ) : ℝ) =
      ((2 ^ (n - ℓ) - 2 ^ (n - ℓ - (k - 1)) : ℕ) : ℝ) + (k : ℝ) * (2 : ℝ) ^ ℓ := by
    exact_mod_cast hIE
  rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hIER
  have hsplit : (2 : ℝ) ^ (n - ℓ) = (2 : ℝ) ^ (n - ℓ - (k - 1)) * (2 : ℝ) ^ (k - 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have h2pos : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
  have hfrac : (2 : ℝ) ^ (n - ℓ) * (1 - 1 / (2 : ℝ) ^ (k - 1)) =
      (2 : ℝ) ^ (n - ℓ) - (2 : ℝ) ^ (n - ℓ - (k - 1)) := by
    rw [mul_sub, mul_one, mul_one_div, hsplit, mul_div_cancel_right₀ _ h2pos, ← hsplit]
  linarith

end AntichainCounting

end Papers.arxiv_2302_02516
