module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruizhong Wei, "Combinatorial Analysis of
   Coded Caching Schemes", arXiv:2311.15178 (v1), https://arxiv.org/abs/2311.15178. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2311_15178.BasicBounds
public import Papers.arxiv_2311_15178.Defs
public import Papers.arxiv_2311_15178.RPDA

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimum Delivery Packets $s(F, K, Z)$ for $Z = 1$ and $F = 4$

Exact determinations and structural bounds for the minimum number of delivery packets
$s(F, K, Z)$ in placement delivery arrays when $Z = 1$ or when $F = 4, Z = 2$, together with
general empty-cell sharing and maximum-frequency bounds. (The $F = 5$ cases are formalized in
`Papers.arxiv_2311_15178.SmallFFive`.)

## Main declarations

* `Papers.arxiv_2311_15178.sharesEmptyCell`, `Papers.arxiv_2311_15178.sharedSymbols`,
  `Papers.arxiv_2311_15178.card_sharedSymbols_le_sub`,
  `Papers.arxiv_2311_15178.card_sharedSymbols_le_pred`,
  `Papers.arxiv_2311_15178.card_sharedSymbols_le`: empty-cell sharing predicate and upper
  bounds $\le \min(F - Z, K - 1)$ on the number of symbols sharing an empty cell.
* `Papers.arxiv_2311_15178.minPackets_z_one`: exact formula
  $s(F, \ell F + i, 1) = \ell F(F - 1)/2 + i(i - 1)/2 + i(F - i)$ for $1 \le F$ and $i < F$.
* `Papers.arxiv_2311_15178.symCols`, `Papers.arxiv_2311_15178.card_ge_of_symFreq_eq_succ`:
  the column support of a symbol and the lower bound $|S| \ge (F - Z - 1)(Z + 1) + 1$ when some
  symbol attains the maximum frequency $Z + 1$.
* `Papers.arxiv_2311_15178.example44LeftRaw`,
  `Papers.arxiv_2311_15178.not_isPDA_example44LeftRaw`,
  `Papers.arxiv_2311_15178.example44Left`,
  `Papers.arxiv_2311_15178.minPackets_five_five_three`,
  `Papers.arxiv_2311_15178.example44Right`,
  `Papers.arxiv_2311_15178.minPackets_six_four_three`: refutation of the literal $5 \times 5$
  grid in Example 4.4, a valid replacement $4$-$\mathrm{PDA}(5, 5, 3)$, the
  $4$-$\mathrm{PDA}(6, 4, 3)$ grid, and proofs that $s(5, 5, 3) = s(6, 4, 3) = 4$.
* `Papers.arxiv_2311_15178.minPackets_four_one_two`,
  `Papers.arxiv_2311_15178.minPackets_four_two_two`,
  `Papers.arxiv_2311_15178.minPackets_four_three_two`,
  `Papers.arxiv_2311_15178.minPackets_four_four_two`,
  `Papers.arxiv_2311_15178.minPackets_four_two`,
  `Papers.arxiv_2311_15178.minPackets_four_two_eq_ceil`: small cases and complete classification
  of $s(4, K, 2)$ for all $K \in \mathbb{N}$.

## Source correspondence

Corresponds to `optimal-4.tex` (`arXiv:2311.15178v1`), Section 4.1
(`$s(F,K,Z)$ for small $F$`, lines 889–1110):
* Lemma `\label{l.share}` (lines 904–911): `Papers.arxiv_2311_15178.sharesEmptyCell`,
  `Papers.arxiv_2311_15178.sharedSymbols`, `Papers.arxiv_2311_15178.card_sharedSymbols_le_sub`,
  `Papers.arxiv_2311_15178.card_sharedSymbols_le_pred`,
  `Papers.arxiv_2311_15178.card_sharedSymbols_le`.
* Theorem `\label{t.z=1}` (lines 915–940): `Papers.arxiv_2311_15178.minPackets_z_one`.
* Lemma `\label{l.appear}` (lines 950–959): `Papers.arxiv_2311_15178.symCols`,
  `Papers.arxiv_2311_15178.card_ge_of_symFreq_eq_succ`.
* Example `\label{e.553}` (lines 961–997): `Papers.arxiv_2311_15178.example44LeftRaw`,
  `Papers.arxiv_2311_15178.not_isPDA_example44LeftRaw`,
  `Papers.arxiv_2311_15178.example44Left`, `Papers.arxiv_2311_15178.minPackets_five_five_three`,
  `Papers.arxiv_2311_15178.example44Right`,
  `Papers.arxiv_2311_15178.minPackets_six_four_three`.
* Lemma `\label{l.small}` and Figure `\label{f.small}` (lines 1002–1062):
  `Papers.arxiv_2311_15178.minPackets_four_one_two`,
  `Papers.arxiv_2311_15178.minPackets_four_two_two`,
  `Papers.arxiv_2311_15178.minPackets_four_three_two`,
  `Papers.arxiv_2311_15178.minPackets_four_four_two`.
* Theorem `\label{t.s(4,k,2)}` (lines 1076–1108): `Papers.arxiv_2311_15178.minPackets_four_two`,
  `Papers.arxiv_2311_15178.minPackets_four_two_eq_ceil`.

## Formalization Notes

In Example `\label{e.553}` (left $5 \times 5$ grid, lines 967–979 of `arXiv:2311.15178v1`),
symbol `1` is placed at $(0, 0)$ and $(4, 2)$ while symbol `3` (rather than an empty cell) is
placed at $(0, 2)$, violating condition 4 of Definition `\label{def-PDA}`. The valid replacement
array `example44Left` establishes the stated value $s(5, 5, 3) = 4$.
-/

@[expose] public section

namespace Papers.arxiv_2311_15178

section SharedEmptyCells

/-- An empty cell `(j₀, k₀)` of `R` is shared by symbol `t` if `R j₀ k₀ = none` and `t` appears
both in row `j₀` and in column `k₀`. -/
def sharesEmptyCell {F K : ℕ} {S : Type*} (R : Fin F → Fin K → Option S)
    (j₀ : Fin F) (k₀ : Fin K) (t : S) : Prop :=
  R j₀ k₀ = none ∧ (∃ k : Fin K, R j₀ k = some t) ∧ (∃ j : Fin F, R j k₀ = some t)

/-- Definitional unfolding of `Papers.arxiv_2311_15178.sharesEmptyCell`. -/
theorem sharesEmptyCell_def {F K : ℕ} {S : Type*} (R : Fin F → Fin K → Option S)
    (j₀ : Fin F) (k₀ : Fin K) (t : S) :
    sharesEmptyCell R j₀ k₀ t ↔
      R j₀ k₀ = none ∧ (∃ k : Fin K, R j₀ k = some t) ∧ (∃ j : Fin F, R j k₀ = some t) :=
  Iff.rfl

@[simp]
theorem sharesEmptyCell_iff {F K : ℕ} {S : Type*} (R : Fin F → Fin K → Option S)
    (j₀ : Fin F) (k₀ : Fin K) (t : S) :
    sharesEmptyCell R j₀ k₀ t ↔
      R j₀ k₀ = none ∧ (∃ k : Fin K, R j₀ k = some t) ∧ (∃ j : Fin F, R j k₀ = some t) :=
  Iff.rfl

private lemma card_le_of_exists_unique {α β : Type*} (S : Finset α) (T : Finset β)
    (P : α → β → Prop)
    (hex : ∀ a ∈ S, ∃ b ∈ T, P a b)
    (hinj : ∀ a₁ ∈ S, ∀ a₂ ∈ S, ∀ b ∈ T, P a₁ b → P a₂ b → a₁ = a₂) :
    S.card ≤ T.card := by
  classical
  calc
    S.card = ∑ _a ∈ S, 1 := by simp
    _ ≤ ∑ a ∈ S, (T.filter (P a ·)).card := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      obtain ⟨b, hbT, hab⟩ := hex a ha
      exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbT, hab⟩⟩
    _ = ∑ b ∈ T, (S.filter (P · b)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    _ ≤ ∑ _b ∈ T, 1 := by
      refine Finset.sum_le_sum fun b hb ↦ Finset.card_le_one.mpr ?_
      intro a₁ ha₁ a₂ ha₂
      exact hinj a₁ (Finset.mem_filter.mp ha₁).1 a₂ (Finset.mem_filter.mp ha₂).1 b hb
        (Finset.mem_filter.mp ha₁).2 (Finset.mem_filter.mp ha₂).2
    _ = T.card := by simp

/-- The finset of occurring symbols in `R` that share the empty cell `(j₀, k₀)`. -/
noncomputable def sharedSymbols {F K : ℕ} {S : Type*} [DecidableEq S]
    (R : Fin F → Fin K → Option S) (j₀ : Fin F) (k₀ : Fin K) : Finset S :=
  @Finset.filter S (sharesEmptyCell R j₀ k₀) (Classical.decPred _) (usedSymbols R)

/-- Definitional unfolding of `Papers.arxiv_2311_15178.sharedSymbols`. -/
theorem sharedSymbols_def {F K : ℕ} {S : Type*} [DecidableEq S]
    (R : Fin F → Fin K → Option S) (j₀ : Fin F) (k₀ : Fin K) :
    sharedSymbols R j₀ k₀ =
      @Finset.filter S (sharesEmptyCell R j₀ k₀) (Classical.decPred _) (usedSymbols R) :=
  rfl

@[simp]
theorem mem_sharedSymbols {F K : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} {j₀ : Fin F} {k₀ : Fin K} {t : S} :
    t ∈ sharedSymbols R j₀ k₀ ↔ sharesEmptyCell R j₀ k₀ t := by
  classical
  simp only [sharedSymbols_def, Finset.mem_filter, and_iff_right_iff_imp, sharesEmptyCell_iff]
  rintro ⟨_, ⟨k, hk⟩, _⟩
  exact mem_usedSymbols.mpr ⟨j₀, k, hk⟩

/-- In a `PDA(F, K, Z)` with `Z ≤ F`, at most `F - Z` symbols share any empty cell `(j₀, k₀)`. -/
theorem card_sharedSymbols_le_sub {F K Z : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) (hZ : Z ≤ F)
    (j₀ : Fin F) (k₀ : Fin K) :
    (sharedSymbols R j₀ k₀).card ≤ F - Z := by
  let FilledCol : Finset (Fin F) := Finset.univ.filter fun j : Fin F ↦ (R j k₀).isSome
  have hle : (sharedSymbols R j₀ k₀).card ≤ FilledCol.card := by
    refine card_le_of_exists_unique (sharedSymbols R j₀ k₀) FilledCol
      (fun t j ↦ R j k₀ = some t) ?_ ?_
    · intro t ht
      obtain ⟨_, _, j, hj⟩ := mem_sharedSymbols.mp ht
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simp [hj]⟩, hj⟩
    · intro t₁ _ t₂ _ j _ h₁ h₂
      exact Option.some.inj (h₁.symm.trans h₂)
  exact hle.trans (hR.card_filled_col hZ k₀).le

/-- At most `K - 1` symbols in `R` share any empty cell `(j₀, k₀)`. -/
theorem card_sharedSymbols_le_pred {F K : ℕ} {S : Type*} [DecidableEq S]
    (R : Fin F → Fin K → Option S) (j₀ : Fin F) (k₀ : Fin K) :
    (sharedSymbols R j₀ k₀).card ≤ K - 1 := by
  let OtherCols : Finset (Fin K) := Finset.univ.erase k₀
  have hle : (sharedSymbols R j₀ k₀).card ≤ OtherCols.card := by
    refine card_le_of_exists_unique (sharedSymbols R j₀ k₀) OtherCols
      (fun t k ↦ R j₀ k = some t) ?_ ?_
    · intro t ht
      obtain ⟨hnone, ⟨k, hk⟩, _⟩ := mem_sharedSymbols.mp ht
      have hne : k ≠ k₀ := by
        rintro rfl
        rw [hnone] at hk
        cases hk
      exact ⟨k, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩, hk⟩
    · intro t₁ _ t₂ _ k _ h₁ h₂
      exact Option.some.inj (h₁.symm.trans h₂)
  refine hle.trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]

/-- In a `PDA(F, K, Z)` with `Z ≤ F`, the number of symbols sharing an empty cell is
at most `F - Z` when `F ≤ K`, and at most `K - 1` otherwise. -/
theorem card_sharedSymbols_le {F K Z : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) (hZ : Z ≤ F)
    (j₀ : Fin F) (k₀ : Fin K) :
    (sharedSymbols R j₀ k₀).card ≤ if F ≤ K then F - Z else K - 1 := by
  split_ifs
  · exact card_sharedSymbols_le_sub hR hZ j₀ k₀
  · exact card_sharedSymbols_le_pred R j₀ k₀

end SharedEmptyCells

section ZOneOptimality

private def diagSubArray (F i : ℕ) (hi : i ≤ F) :
    Fin F → Fin i → Option (Fin F × Fin F) :=
  fun j k ↦
    if j.val = k.val then
      none
    else
      some (⟨min j.val k.val, by omega⟩, ⟨max j.val k.val, by omega⟩)

private lemma diagSubArray_eq_none_iff {F i : ℕ} {hi : i ≤ F} {j : Fin F} {k : Fin i} :
    diagSubArray F i hi j k = none ↔ j.val = k.val := by
  dsimp only [diagSubArray]
  split_ifs with h
  · simp [h]
  · simp [h]

private lemma diagSubArray_eq_some_iff {F i : ℕ} {hi : i ≤ F} {j : Fin F} {k : Fin i}
    {p : Fin F × Fin F} :
    diagSubArray F i hi j k = some p ↔
      j.val ≠ k.val ∧ min j.val k.val = p.1.val ∧ max j.val k.val = p.2.val := by
  dsimp only [diagSubArray]
  split_ifs with h
  · simp [h]
  · simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff, h, ne_eq, not_false_eq_true, true_and]

private lemma isPDA_diagSubArray (F i : ℕ) (hi : i ≤ F) :
    IsPDA F i 1 (diagSubArray F i hi) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    have hfilt :
        (Finset.univ.filter fun j : Fin F ↦ (diagSubArray F i hi j k).isNone) =
          {⟨k.val, lt_of_lt_of_le k.isLt hi⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Option.isNone_iff_eq_none, diagSubArray_eq_none_iff, Fin.ext_iff]
    rw [hfilt, Finset.card_singleton]
  · intro j k₁ k₂ p h₁ h₂
    obtain ⟨_, hmin₁, hmax₁⟩ := diagSubArray_eq_some_iff.mp h₁
    obtain ⟨_, hmin₂, hmax₂⟩ := diagSubArray_eq_some_iff.mp h₂
    exact Fin.ext (by omega)
  · intro k j₁ j₂ p h₁ h₂
    obtain ⟨_, hmin₁, hmax₁⟩ := diagSubArray_eq_some_iff.mp h₁
    obtain ⟨_, hmin₂, hmax₂⟩ := diagSubArray_eq_some_iff.mp h₂
    exact Fin.ext (by omega)
  · intro j₁ j₂ k₁ k₂ p hne h₁ h₂
    obtain ⟨hne₁, hmin₁, hmax₁⟩ := diagSubArray_eq_some_iff.mp h₁
    obtain ⟨hne₂, hmin₂, hmax₂⟩ := diagSubArray_eq_some_iff.mp h₂
    have hnot : ¬(j₁.val = j₂.val ∧ k₁.val = k₂.val) := by
      rintro ⟨hj, hk⟩
      exact hne (Prod.ext (Fin.ext hj) (Fin.ext hk))
    exact ⟨diagSubArray_eq_none_iff.mpr (by omega), diagSubArray_eq_none_iff.mpr (by omega)⟩

private lemma card_upper_pairs_range (i : ℕ) :
    ((Finset.range i ×ˢ Finset.range i).filter fun p : ℕ × ℕ ↦ p.1 < p.2).card =
      i * (i - 1) / 2 := by
  let A : Finset (ℕ × ℕ) := (Finset.range i ×ˢ Finset.range i).filter fun p ↦ p.1 < p.2
  let B : Finset (ℕ × ℕ) := (Finset.range i ×ˢ Finset.range i).filter fun p ↦ p.2 < p.1
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have h1 := (Finset.mem_filter.mp hpA).2
    have h2 := (Finset.mem_filter.mp hpB).2
    omega
  have hunion : A ∪ B = (Finset.range i).offDiag := by
    ext ⟨x, y⟩
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_offDiag]
    omega
  have hswap : B = A.image Prod.swap := by
    ext ⟨x, y⟩
    simp only [A, B, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy⟩, hlt⟩
      exact ⟨y, x, ⟨⟨hy, hx⟩, hlt⟩, rfl, rfl⟩
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, hlt⟩, rfl, rfl⟩
      exact ⟨⟨hb, ha⟩, hlt⟩
  have hB : B.card = A.card := by
    rw [hswap, Finset.card_image_of_injective _ Prod.swap_injective]
  have hoff : (Finset.range i).offDiag.card = i * (i - 1) := by
    rw [Finset.offDiag_card, Finset.card_range, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hsum : 2 * A.card = i * (i - 1) := by
    rw [two_mul]
    nth_rw 2 [← hB]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hoff]
  rw [← hsum, Nat.mul_div_right A.card (by decide)]

private lemma card_usedSymbols_diagSubArray_le (F i : ℕ) (hi : i < F) :
    (usedSymbols (diagSubArray F i (Nat.le_of_lt hi))).card ≤
      i * (i - 1) / 2 + i * (F - i) := by
  let A : Finset (ℕ × ℕ) := (Finset.range i ×ˢ Finset.range i).filter fun p ↦ p.1 < p.2
  let B : Finset (ℕ × ℕ) := Finset.range i ×ˢ Finset.Ico i F
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have h1 : p.2 < i :=
      Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpA).1).2
    have h2 : i ≤ p.2 := (Finset.mem_Ico.mp (Finset.mem_product.mp hpB).2).1
    omega
  have hB_card : B.card = i * (F - i) := by
    rw [Finset.card_product, Finset.card_range, Nat.card_Ico]
  let f : Fin F × Fin F → ℕ × ℕ := fun p ↦ (p.1.val, p.2.val)
  have hf_inj : Function.Injective f := fun p₁ p₂ h ↦
    Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  have hsub : (usedSymbols (diagSubArray F i (Nat.le_of_lt hi))).image f ⊆ A ∪ B := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases mem_usedSymbols.mp hp with ⟨j, k, hjk⟩
    obtain ⟨hne, hmin, hmax⟩ := diagSubArray_eq_some_iff.mp hjk
    have hp1_lt_p2 : p.1.val < p.2.val := by omega
    have hp1_lt_i : p.1.val < i := by have := k.isLt; omega
    have hp2_lt_F : p.2.val < F := p.2.isLt
    dsimp only [f]
    by_cases hp2_lt_i : p.2.val < i
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp1_lt_i, Finset.mem_range.mpr hp2_lt_i⟩,
         hp1_lt_p2⟩
    · apply Finset.mem_union_right
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hp1_lt_i, Finset.mem_Ico.mpr ⟨by omega, hp2_lt_F⟩⟩
  calc
    (usedSymbols (diagSubArray F i (Nat.le_of_lt hi))).card
        = ((usedSymbols (diagSubArray F i (Nat.le_of_lt hi))).image f).card :=
          (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ = A.card + B.card := Finset.card_union_of_disjoint hdisj
    _ = i * (i - 1) / 2 + i * (F - i) := by rw [card_upper_pairs_range i, hB_card]

private lemma minPackets_mul_z_one_le (F : ℕ) (hF : 1 ≤ F) :
    ∀ l : ℕ, minPackets F (l * F) 1 hF ≤ l * (F * (F - 1) / 2)
  | 0 => by
    rw [Nat.zero_mul, Nat.zero_mul, minPackets_zero_cols F 1 hF]
  | l + 1 => by
    rw [Nat.succ_mul, Nat.succ_mul]
    calc
      minPackets F (l * F + F) 1 hF ≤ minPackets F (l * F) 1 hF + minPackets F F 1 hF :=
        minPackets_add_le hF (l * F) F
      _ ≤ l * (F * (F - 1) / 2) + F * (F - 1) / 2 := by
        rw [minPackets_diag_one F hF]
        exact Nat.add_le_add_right (minPackets_mul_z_one_le F hF l) _

private lemma minPackets_z_one_le (F l i : ℕ) (hF : 1 ≤ F) (hi : i < F) :
    minPackets F (l * F + i) 1 (by omega) ≤
      l * (F * (F - 1) / 2) + i * (i - 1) / 2 + i * (F - i) := by
  calc
    minPackets F (l * F + i) 1 (by omega)
        ≤ minPackets F (l * F) 1 hF + minPackets F i 1 hF :=
          minPackets_add_le hF (l * F) i
    _ ≤ l * (F * (F - 1) / 2) + (i * (i - 1) / 2 + i * (F - i)) :=
          Nat.add_le_add (minPackets_mul_z_one_le F hF l)
            ((minPackets_le_of_usedSymbols hF (isPDA_diagSubArray F i (Nat.le_of_lt hi))).trans
              (card_usedSymbols_diagSubArray_le F i hi))
    _ = l * (F * (F - 1) / 2) + i * (i - 1) / 2 + i * (F - i) := by omega

private lemma even_mul_pred (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  have heven : ∃ m, n * (n - 1) = 2 * m := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · refine ⟨(2 * k + 1) * k, ?_⟩
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub]
      ring
  rcases heven with ⟨m, hm⟩
  rw [hm, Nat.mul_div_cancel_left m (by decide)]

private lemma le_card_z_one {F l i : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin (l * F + i) → Option S}
    (hF : 1 ≤ F) (hi : i < F) (hR : IsPDA F (l * F + i) 1 R) :
    l * (F * (F - 1) / 2) + i * (i - 1) / 2 + i * (F - i) ≤ (usedSymbols R).card := by
  classical
  let K := l * F + i
  have hcol_emp : ∀ k : Fin K, ∃ j : Fin F, emptyRows R k = {j} := by
    intro k
    exact Finset.card_eq_one.mp (hR.card_emptyRows k)
  choose emptyRow hemptyRow using hcol_emp
  have hemptyRow_iff : ∀ (k : Fin K) (j : Fin F), R j k = none ↔ j = emptyRow k := by
    intro k j
    rw [← mem_emptyRows, hemptyRow k, Finset.mem_singleton]
  let n : Fin F → ℕ := fun j ↦ (Finset.univ.filter fun k : Fin K ↦ emptyRow k = j).card
  let D : Fin F → Finset (Fin K) := fun j ↦
    Finset.univ.filter fun k : Fin K ↦ ∃ t : S, R j k = some t ∧ symFreq R t = 2
  let d : Fin F → ℕ := fun j ↦ (D j).card
  have hn_sum : ∑ j : Fin F, n j = K := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := emptyRow)
      (s := (Finset.univ : Finset (Fin K))) (t := (Finset.univ : Finset (Fin F)))
      (fun k _ ↦ Finset.mem_univ _)
    simpa [n, Finset.card_univ, Fintype.card_fin] using hfib.symm
  have hd_sum : ∑ j : Fin F, d j = 2 * freqCount R 2 := by
    let P2 : Finset (Fin F × Fin K) :=
      (Finset.univ (α := Fin F × Fin K)).filter fun p ↦
        ∃ t : S, R p.1 p.2 = some t ∧ symFreq R t = 2
    have hP2_rows : P2.card = ∑ j : Fin F, d j := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
        (fun p _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmap : P2.filter (fun p ↦ p.1 = j) = (D j).map
          ⟨fun k ↦ (j, k), fun k₁ k₂ h ↦ congrArg Prod.snd h⟩ := by
        ext ⟨j', k⟩
        simp only [P2, D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · rintro ⟨hex, rfl⟩
          exact ⟨k, hex, rfl⟩
        · rintro ⟨k', hex, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨hex, rfl⟩
      rw [hmap, Finset.card_map]
    let S2 : Finset S := (usedSymbols R).filter fun t ↦ symFreq R t = 2
    have hP2_syms : P2.card = 2 * S2.card := by
      have hmaps : ∀ p ∈ P2, ∃ t ∈ S2, R p.1 p.2 = some t := by
        intro p hp
        rcases (Finset.mem_filter.mp hp).2 with ⟨t, ht, hfreq⟩
        exact ⟨t, Finset.mem_filter.mpr ⟨mem_usedSymbols.mpr ⟨p.1, p.2, ht⟩, hfreq⟩, ht⟩
      have hpart : P2.card = ∑ t ∈ S2,
          (P2.filter fun p ↦ R p.1 p.2 = some t).card := by
        have hbi : P2 = S2.biUnion fun t ↦ P2.filter fun p ↦ R p.1 p.2 = some t := by
          ext p
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · intro hp
            obtain ⟨t, htS2, hpt⟩ := hmaps p hp
            exact ⟨t, htS2, hp, hpt⟩
          · rintro ⟨_, _, hp, _⟩
            exact hp
        conv_lhs => rw [hbi]
        rw [Finset.card_biUnion]
        intro t₁ _ t₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp₁ hp₂
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        rw [h1] at h2
        exact hne (Option.some.inj h2)
      rw [hpart]
      have hterm : ∀ t ∈ S2, (P2.filter fun p ↦ R p.1 p.2 = some t).card = 2 := by
        intro t ht
        have hfreq : symFreq R t = 2 := (Finset.mem_filter.mp ht).2
        have hfilt : (P2.filter fun p ↦ R p.1 p.2 = some t) =
            (Finset.univ.filter fun p : Fin F × Fin K ↦ R p.1 p.2 = some t) := by
          ext p
          simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · exact fun h ↦ h.2
          · intro hp
            exact ⟨⟨t, hp, hfreq⟩, hp⟩
        rw [hfilt, ← symFreq_def, hfreq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    rw [← hP2_rows, hP2_syms, freqCount_def]
  have hd_le_sub : ∀ j : Fin F, d j + n j ≤ K := by
    intro j
    let E : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ emptyRow k = j
    have hdisj : Disjoint (D j) E := by
      rw [Finset.disjoint_left]
      intro k hkD hkE
      obtain ⟨t, ht, _⟩ := (Finset.mem_filter.mp hkD).2
      have hemp : emptyRow k = j := (Finset.mem_filter.mp hkE).2
      have hnone : R j k = none := (hemptyRow_iff k j).mpr hemp.symm
      rw [hnone] at ht
      cases ht
    calc
      d j + n j = (D j ∪ E).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_le_univ _
      _ = K := by simp
  have hd_le_mul : ∀ j : Fin F, d j ≤ (F - 1) * n j := by
    intro j
    let E : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ emptyRow k = j
    let Target : Finset (Fin F × Fin K) := (Finset.univ.erase j) ×ˢ E
    have hle : d j ≤ Target.card := by
      refine card_le_of_exists_unique (D j) Target
        (fun k p ↦ ∃ t : S, R j k = some t ∧ R p.1 p.2 = some t) ?_ ?_
      · intro k hk
        obtain ⟨t, hjk, hfreq⟩ := (Finset.mem_filter.mp hk).2
        let Cells : Finset (Fin F × Fin K) :=
          (Finset.univ (α := Fin F × Fin K)).filter fun q ↦ R q.1 q.2 = some t
        have hjk_mem : (j, k) ∈ Cells := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩
        have herase_card : (Cells.erase (j, k)).card = 1 := by
          have hc := Finset.card_erase_add_one hjk_mem
          rw [← symFreq_def, hfreq] at hc
          omega
        obtain ⟨⟨j', k'⟩, hmem_er⟩ :=
          Finset.card_pos.mp (by omega : 0 < (Cells.erase (j, k)).card)
        rcases Finset.mem_erase.mp hmem_er with ⟨hne_pair, hmem_cells⟩
        have hj'k' : R j' k' = some t := (Finset.mem_filter.mp hmem_cells).2
        obtain ⟨hj_ne, _⟩ := hR.ne_of_eq_some hne_pair hj'k' hjk
        obtain ⟨_, hjk'_none⟩ := hR.rect_empty hne_pair hj'k' hjk
        have hek' : emptyRow k' = j := ((hemptyRow_iff k' j).mp hjk'_none).symm
        exact ⟨(j', k'), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ _⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hek'⟩⟩, t, hjk, hj'k'⟩
      · rintro k₁ _ k₂ _ ⟨j', k'⟩ _ ⟨t₁, hk₁_eq, hf₁_eq⟩ ⟨t₂, hk₂_eq, hf₂_eq⟩
        have ht_eq : t₁ = t₂ := Option.some.inj (hf₁_eq.symm.trans hf₂_eq)
        exact hR.row_inj hk₁_eq (ht_eq ▸ hk₂_eq)
    refine hle.trans ?_
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
  let Big : Finset (Fin F) := Finset.univ.filter fun j : Fin F ↦ l + 1 ≤ n j
  let Small : Finset (Fin F) := Finset.univ.filter fun j : Fin F ↦ ¬(l + 1 ≤ n j)
  let a := Big.card
  let Sbig := ∑ j ∈ Big, n j
  let Ssmall := ∑ j ∈ Small, n j
  have hpart_d : ∑ j : Fin F, d j = (∑ j ∈ Big, d j) + (∑ j ∈ Small, d j) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin F ↦ l + 1 ≤ n j) d).symm
  have hpart_n : K = Sbig + Ssmall := by
    rw [← hn_sum]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin F ↦ l + 1 ≤ n j) n).symm
  have hcard_part : a + Small.card = F := by
    simpa [a, Big, Small] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin F)))
        (fun j : Fin F ↦ l + 1 ≤ n j)
  have ha_le : a ≤ F := by omega
  have hBig_d : (∑ j ∈ Big, d j) + Sbig ≤ a * K := by
    calc
      (∑ j ∈ Big, d j) + Sbig = ∑ j ∈ Big, (d j + n j) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ _j ∈ Big, K := Finset.sum_le_sum fun j _ ↦ hd_le_sub j
      _ = a * K := by simp [a]
  have hSmall_d : ∑ j ∈ Small, d j ≤ (F - 1) * Ssmall := by
    calc
      ∑ j ∈ Small, d j ≤ ∑ j ∈ Small, (F - 1) * n j :=
        Finset.sum_le_sum fun j _ ↦ hd_le_mul j
      _ = (F - 1) * Ssmall := (Finset.mul_sum _ _ _).symm
  have hSbig_ge1 : a * (l + 1) ≤ Sbig := by
    calc
      a * (l + 1) = ∑ _j ∈ Big, (l + 1) := by simp [a]
      _ ≤ ∑ j ∈ Big, n j := Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2
  have hSsmall_le : Ssmall ≤ (F - a) * l := by
    calc
      Ssmall ≤ ∑ _j ∈ Small, l := Finset.sum_le_sum fun j hj ↦ by
        have := (Finset.mem_filter.mp hj).2
        omega
      _ = Small.card * l := by simp
      _ = (F - a) * l := by rw [show Small.card = F - a by omega]
  have hSbig_ge2 : a * l + i ≤ Sbig := by
    have hfl : (F - a) * l + a * l = F * l := by
      rw [← Nat.add_mul, Nat.sub_add_cancel ha_le]
    have hfl' : F * l = l * F := Nat.mul_comm F l
    have hK_eq : K = l * F + i := rfl
    rw [hK_eq] at hpart_n
    omega
  have hF_split : Sbig + (F - 1) * Sbig = F * Sbig := by
    have : 1 + (F - 1) = F := by omega
    calc
      Sbig + (F - 1) * Sbig = (1 + (F - 1)) * Sbig := by ring
      _ = F * Sbig := by rw [this]
  have hcomb : (∑ j : Fin F, d j) + F * Sbig ≤ (a + F - 1) * K := by
    calc
      (∑ j : Fin F, d j) + F * Sbig
          = ((∑ j ∈ Big, d j) + Sbig) + (∑ j ∈ Small, d j) + (F - 1) * Sbig := by
            rw [hpart_d, ← hF_split]
            ring
      _ ≤ a * K + (F - 1) * Ssmall + (F - 1) * Sbig := by
            exact Nat.add_le_add (Nat.add_le_add hBig_d hSmall_d) le_rfl
      _ = a * K + (F - 1) * K := by
            rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_comm Ssmall Sbig, ← hpart_n]
      _ = (a + F - 1) * K := by
            have : a + (F - 1) = a + F - 1 := by omega
            rw [← Nat.add_mul, this]
  have h2freq2 : 2 * freqCount R 2 ≤ l * F * (F - 1) + i * (i - 1) := by
    rw [← hd_sum]
    have haF1 : 1 ≤ a + F := by omega
    by_cases hai : a ≤ i
    · have hFS : F * (a * l + i) ≤ F * Sbig := Nat.mul_le_mul_left F hSbig_ge2
      have h1 : (∑ j : Fin F, d j) + F * (a * l + i) ≤ (a + F - 1) * (l * F + i) :=
        (Nat.add_le_add_left hFS _).trans hcomb
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · have ha0 : a = 0 := by omega
        rw [ha0] at h1
        simp only [Nat.zero_mul, Nat.add_zero, Nat.mul_zero, Nat.zero_add] at h1
        have hF_eq : (F - 1) * (l * F) = l * F * (F - 1) := by ring
        omega
      · have hai2 : a * i ≤ i * i := Nat.mul_le_mul_right i hai
        have hF_sub : (a + F - 1) * (l * F + i) + i =
            F * (a * l + i) + l * F * (F - 1) + a * i := by
          zify [haF1, hF]
          ring
        have hii : i * (i - 1) + i = i * i := by
          zify [hi_pos]
          ring
        omega
    · have hai_gt : i + 1 ≤ a := by omega
      have hFS : F * (a * (l + 1)) ≤ F * Sbig := Nat.mul_le_mul_left F hSbig_ge1
      have h1 : (∑ j : Fin F, d j) + F * (a * (l + 1)) ≤ (a + F - 1) * (l * F + i) :=
        (Nat.add_le_add_left hFS _).trans hcomb
      have hFi : (i + 1) * (F - i) ≤ a * (F - i) := Nat.mul_le_mul_right (F - i) hai_gt
      have hF_sub : (a + F - 1) * (l * F + i) + a * (F - i) =
          F * (a * (l + 1)) + l * F * (F - 1) + i * (F - 1) := by
        zify [haF1, hF, Nat.le_of_lt hi]
        ring
      have h_id : i * (F - 1) + (F - i) = (i + 1) * (F - i) + i * (i - 1) := by
        rcases Nat.eq_zero_or_pos i with rfl | hi_pos
        · simp
        · zify [hF, hi_pos, Nat.le_of_lt hi]
          ring
      omega
  have hsum_card : freqCount R 1 + freqCount R 2 = (usedSymbols R).card := by
    have h := sum_freqCount_eq_card hR
    rw [show (1 : ℕ) + 1 = 2 by rfl] at h
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)] at h
    exact h
  have hsum_mul : freqCount R 1 + 2 * freqCount R 2 = (l * F + i) * (F - 1) := by
    have h := sum_mul_freqCount_eq hR hF
    rw [show (1 : ℕ) + 1 = 2 by rfl] at h
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide), one_mul] at h
    exact h
  have hident : 2 * ((l * F + i) * (F - 1)) =
      (l * F * (F - 1) + i * (i - 1)) +
        2 * (l * (F * (F - 1) / 2) + i * (i - 1) / 2 + i * (F - i)) := by
    have hmul2 :
        2 * (l * (F * (F - 1) / 2) + i * (i - 1) / 2 + i * (F - i)) =
          l * (2 * (F * (F - 1) / 2)) + 2 * (i * (i - 1) / 2) + 2 * i * (F - i) := by
      ring
    rw [hmul2, even_mul_pred F, even_mul_pred i]
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simp only [Nat.add_zero, Nat.zero_sub, Nat.mul_zero, Nat.zero_mul]
      ring
    · zify [hF, hi_pos, Nat.le_of_lt hi]
      ring
  omega

/-- Exact value of the minimum delivery packet count `s(F, l * F + i, 1)` for `1 ≤ F` and
`i < F`. -/
theorem minPackets_z_one (F l i : ℕ) (hF : 1 ≤ F) (hi : i < F) :
    minPackets F (l * F + i) 1 (by omega) =
      l * (F * (F - 1) / 2) + i * (i - 1) / 2 + i * (F - i) := by
  apply le_antisymm
  · exact minPackets_z_one_le F l i hF hi
  · refine le_minPackets (by omega) fun s ⟨R, hR⟩ ↦ ?_
    exact (le_card_z_one hF hi hR).trans (by simpa using card_usedSymbols_le R)

end ZOneOptimality

section MaxFreqAndExample44

/-- The finset of column indices in which symbol `t` appears in `R`. -/
def symCols {F K : ℕ} {S : Type*} [DecidableEq S]
    (R : Fin F → Fin K → Option S) (t : S) : Finset (Fin K) :=
  Finset.univ.filter fun k : Fin K ↦ ∃ j : Fin F, R j k = some t

/-- Definitional unfolding of `Papers.arxiv_2311_15178.symCols`. -/
theorem symCols_def {F K : ℕ} {S : Type*} [DecidableEq S]
    (R : Fin F → Fin K → Option S) (t : S) :
    symCols R t = Finset.univ.filter fun k : Fin K ↦ ∃ j : Fin F, R j k = some t :=
  rfl

@[simp]
theorem mem_symCols {F K : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} {t : S} {k : Fin K} :
    k ∈ symCols R t ↔ ∃ j : Fin F, R j k = some t := by
  simp [symCols]

/-- In a PDA, the number of distinct columns containing symbol `t` equals `symFreq R t`. -/
theorem card_symCols_eq_symFreq {F K Z : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) (t : S) :
    (symCols R t).card = symFreq R t := by
  let P : Finset (Fin F × Fin K) :=
    (Finset.univ (α := Fin F × Fin K)).filter fun p ↦ R p.1 p.2 = some t
  have hinj : Set.InjOn Prod.snd (P : Set (Fin F × Fin K)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext (hR.col_inj hp₁.2 (heq ▸ hp₂.2)) heq
  have himg : P.image Prod.snd = symCols R t := by
    ext k
    simp [P, symCols]
  rw [← himg, Finset.card_image_of_injOn hinj, symFreq_def]

/-- If some symbol appears `Z + 1` times in a `PDA(F, K, Z)`, then at least
`(F - Z - 1) * (Z + 1) + 1` distinct symbols appear in the array. -/
theorem card_ge_of_symFreq_eq_succ {F K Z : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R)
    (hex : ∃ t : S, symFreq R t = Z + 1) :
    (F - Z - 1) * (Z + 1) + 1 ≤ (usedSymbols R).card := by
  rcases hex with ⟨t, ht⟩
  have ht_mem : t ∈ usedSymbols R :=
    symFreq_pos_iff_mem_usedSymbols.mp (by rw [ht]; exact Nat.succ_pos Z)
  let Rows : Finset (Fin F) := symRows R t
  let Cols : Finset (Fin K) := symCols R t
  let OutRows : Finset (Fin F) := Finset.univ \ Rows
  have hRows_card : Rows.card = Z + 1 := (card_symRows_eq_symFreq hR t).trans ht
  have hCols_card : Cols.card = Z + 1 := (card_symCols_eq_symFreq hR t).trans ht
  have hOut_card : OutRows.card = F - Z - 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hRows_card,
      Nat.sub_sub]
  have hcol_emp : ∀ k ∈ Cols, emptyRows R k ⊆ Rows := by
    intro k hk
    obtain ⟨j₀, hj₀⟩ := mem_symCols.mp hk
    have hj₀_mem : j₀ ∈ Rows := mem_symRows.mpr ⟨k, hj₀⟩
    have herase_sub : Rows.erase j₀ ⊆ emptyRows R k := by
      intro j hj
      rcases Finset.mem_erase.mp hj with ⟨hne_j, hj_rows⟩
      obtain ⟨k', hk'⟩ := mem_symRows.mp hj_rows
      have hne_pair : (j, k') ≠ (j₀, k) := fun h ↦ hne_j (Prod.mk.inj h).1
      exact mem_emptyRows.mpr (hR.rect_empty_left hne_pair hk' hj₀)
    have herase_card : (Rows.erase j₀).card = Z := by
      rw [Finset.card_erase_of_mem hj₀_mem, hRows_card, Nat.add_sub_cancel]
    have heq : Rows.erase j₀ = emptyRows R k :=
      Finset.eq_of_subset_of_card_le herase_sub (by rw [hR.card_emptyRows k, herase_card])
    exact heq ▸ Finset.erase_subset j₀ Rows
  have hfilled : ∀ p ∈ OutRows ×ˢ Cols, ∃ u ∈ (usedSymbols R).erase t, R p.1 p.2 = some u := by
    rintro ⟨j, k⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hj_out, hk_cols⟩
    have hj_not_rows : j ∉ Rows := (Finset.mem_sdiff.mp hj_out).2
    have hj_not_emp : j ∉ emptyRows R k := fun h ↦ hj_not_rows (hcol_emp k hk_cols h)
    have hne_none : R j k ≠ none := fun h ↦ hj_not_emp (mem_emptyRows.mpr h)
    rcases Option.ne_none_iff_exists'.mp hne_none with ⟨u, hu⟩
    have hu_ne : u ≠ t := by
      rintro rfl
      exact hj_not_rows (mem_symRows.mpr ⟨k, hu⟩)
    exact ⟨u, Finset.mem_erase.mpr ⟨hu_ne, mem_usedSymbols.mpr ⟨j, k, hu⟩⟩, hu⟩
  have hle : (OutRows ×ˢ Cols).card ≤ ((usedSymbols R).erase t).card := by
    refine card_le_of_exists_unique (OutRows ×ˢ Cols) ((usedSymbols R).erase t)
      (fun p u ↦ R p.1 p.2 = some u) hfilled ?_
    rintro ⟨j₁, k₁⟩ hp₁ ⟨j₂, k₂⟩ hp₂ u _ h1 h2
    by_contra hne
    have hnone : R j₁ k₂ = none := hR.rect_empty_left hne h1 h2
    have hj₁_out : j₁ ∈ OutRows := (Finset.mem_product.mp hp₁).1
    have hk₂_cols : k₂ ∈ Cols := (Finset.mem_product.mp hp₂).2
    obtain ⟨u', _, hu'⟩ := hfilled (j₁, k₂) (Finset.mem_product.mpr ⟨hj₁_out, hk₂_cols⟩)
    rw [hnone] at hu'
    cases hu'
  have hcard_pos : 1 ≤ (usedSymbols R).card := Finset.card_pos.mpr ⟨t, ht_mem⟩
  rw [Finset.card_product, hOut_card, hCols_card, Finset.card_erase_of_mem ht_mem] at hle
  omega

private lemma min_appear_le_minPackets (F K Z : ℕ) (hZ1 : 1 ≤ Z) (hZF : Z ≤ F) :
    min ((F - Z - 1) * (Z + 1) + 1) ((K * (F - Z) + (Z - 1)) / Z) ≤ minPackets F K Z hZF := by
  classical
  refine le_minPackets hZF fun s ⟨R, hR⟩ ↦ ?_
  by_cases hex : ∃ t : Fin s, symFreq R t = Z + 1
  · exact (min_le_left _ _).trans
      ((card_ge_of_symFreq_eq_succ hR hex).trans (by simpa using card_usedSymbols_le R))
  · push Not at hex
    have hle : ∀ t ∈ usedSymbols R, symFreq R t ≤ Z := by
      intro t _
      have := symFreq_le_succ_empty hR t
      have := hex t
      omega
    have hsum : K * (F - Z) ≤ Z * (usedSymbols R).card := by
      calc
        K * (F - Z) = ∑ i ∈ Finset.Icc 1 (Z + 1), i * freqCount R i :=
          (sum_mul_freqCount_eq hR hZF).symm
        _ = ∑ t ∈ usedSymbols R, symFreq R t := by
          have hmaps : ∀ t ∈ usedSymbols R, symFreq R t ∈ Finset.Icc 1 (Z + 1) := fun t ht ↦
            Finset.mem_Icc.mpr ⟨symFreq_pos_iff_mem_usedSymbols.mpr ht, symFreq_le_succ_empty hR t⟩
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hconst : ∑ t ∈ (usedSymbols R).filter (fun t ↦ symFreq R t = i), symFreq R t =
              ∑ _t ∈ (usedSymbols R).filter (fun t ↦ symFreq R t = i), i :=
            Finset.sum_congr rfl fun t ht ↦ (Finset.mem_filter.mp ht).2
          rw [hconst, Finset.sum_const, smul_eq_mul, freqCount_def, Nat.mul_comm]
        _ ≤ ∑ _t ∈ usedSymbols R, Z := Finset.sum_le_sum hle
        _ = Z * (usedSymbols R).card := by simp [Nat.mul_comm]
    have hdiv : (K * (F - Z) + (Z - 1)) / Z ≤ (usedSymbols R).card :=
      (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < Z)).mpr (Nat.add_le_add_right hsum (Z - 1))
    exact (min_le_right _ _).trans
      (hdiv.trans (by simpa using card_usedSymbols_le R))

private lemma isPDA_ofNatGrid_four {K Z s : ℕ} {g : Fin 4 → Fin K → ℕ}
    (hg : ∀ j k, g j k ≤ s)
    (hcol : ∀ k : Fin K, (Finset.univ.filter fun j : Fin 4 ↦ g j k = 0).card = Z)
    (hrow_inj : ∀ j : Fin 4, ∀ k₁ : Fin K, g j k₁ ≠ 0 →
      ∀ k₂ : Fin K, g j k₁ = g j k₂ → k₁ = k₂)
    (hcol_inj : ∀ k : Fin K, ∀ j₁ : Fin 4, g j₁ k ≠ 0 →
      ∀ j₂ : Fin 4, g j₁ k = g j₂ k → j₁ = j₂)
    (hrect0 : ∀ k₁ : Fin K, g 0 k₁ ≠ 0 → ∀ j₂ : Fin 4, ∀ k₂ : Fin K,
      g 0 k₁ = g j₂ k₂ → (0, k₁) ≠ (j₂, k₂) → g 0 k₂ = 0 ∧ g j₂ k₁ = 0)
    (hrect1 : ∀ k₁ : Fin K, g 1 k₁ ≠ 0 → ∀ j₂ : Fin 4, ∀ k₂ : Fin K,
      g 1 k₁ = g j₂ k₂ → (1, k₁) ≠ (j₂, k₂) → g 1 k₂ = 0 ∧ g j₂ k₁ = 0)
    (hrect2 : ∀ k₁ : Fin K, g 2 k₁ ≠ 0 → ∀ j₂ : Fin 4, ∀ k₂ : Fin K,
      g 2 k₁ = g j₂ k₂ → (2, k₁) ≠ (j₂, k₂) → g 2 k₂ = 0 ∧ g j₂ k₁ = 0)
    (hrect3 : ∀ k₁ : Fin K, g 3 k₁ ≠ 0 → ∀ j₂ : Fin 4, ∀ k₂ : Fin K,
      g 3 k₁ = g j₂ k₂ → (3, k₁) ≠ (j₂, k₂) → g 3 k₂ = 0 ∧ g j₂ k₁ = 0) :
    IsPDA 4 K Z (ofNatGrid (s := s) g) := by
  rw [isPDA_ofNatGrid_iff hg]
  refine ⟨hcol, hrow_inj, hcol_inj, ?_⟩
  intro j₁
  rcases j₁ with ⟨_ | _ | _ | _ | _, hj₁⟩
  · exact hrect0
  · exact hrect1
  · exact hrect2
  · exact hrect3
  · omega

private lemma isPDA_ofNatGrid_five {K Z s : ℕ} {g : Fin 5 → Fin K → ℕ}
    (hg : ∀ j k, g j k ≤ s)
    (hcol : ∀ k : Fin K, (Finset.univ.filter fun j : Fin 5 ↦ g j k = 0).card = Z)
    (hrow_inj : ∀ j : Fin 5, ∀ k₁ : Fin K, g j k₁ ≠ 0 →
      ∀ k₂ : Fin K, g j k₁ = g j k₂ → k₁ = k₂)
    (hcol_inj : ∀ k : Fin K, ∀ j₁ : Fin 5, g j₁ k ≠ 0 →
      ∀ j₂ : Fin 5, g j₁ k = g j₂ k → j₁ = j₂)
    (hrect0 : ∀ k₁ : Fin K, g 0 k₁ ≠ 0 → ∀ j₂ : Fin 5, ∀ k₂ : Fin K,
      g 0 k₁ = g j₂ k₂ → (0, k₁) ≠ (j₂, k₂) → g 0 k₂ = 0 ∧ g j₂ k₁ = 0)
    (hrect1 : ∀ k₁ : Fin K, g 1 k₁ ≠ 0 → ∀ j₂ : Fin 5, ∀ k₂ : Fin K,
      g 1 k₁ = g j₂ k₂ → (1, k₁) ≠ (j₂, k₂) → g 1 k₂ = 0 ∧ g j₂ k₁ = 0)
    (hrect2 : ∀ k₁ : Fin K, g 2 k₁ ≠ 0 → ∀ j₂ : Fin 5, ∀ k₂ : Fin K,
      g 2 k₁ = g j₂ k₂ → (2, k₁) ≠ (j₂, k₂) → g 2 k₂ = 0 ∧ g j₂ k₁ = 0)
    (hrect3 : ∀ k₁ : Fin K, g 3 k₁ ≠ 0 → ∀ j₂ : Fin 5, ∀ k₂ : Fin K,
      g 3 k₁ = g j₂ k₂ → (3, k₁) ≠ (j₂, k₂) → g 3 k₂ = 0 ∧ g j₂ k₁ = 0)
    (hrect4 : ∀ k₁ : Fin K, g 4 k₁ ≠ 0 → ∀ j₂ : Fin 5, ∀ k₂ : Fin K,
      g 4 k₁ = g j₂ k₂ → (4, k₁) ≠ (j₂, k₂) → g 4 k₂ = 0 ∧ g j₂ k₁ = 0) :
    IsPDA 5 K Z (ofNatGrid (s := s) g) := by
  rw [isPDA_ofNatGrid_iff hg]
  refine ⟨hcol, hrow_inj, hcol_inj, ?_⟩
  intro j₁
  rcases j₁ with ⟨_ | _ | _ | _ | _ | _, hj₁⟩
  · exact hrect0
  · exact hrect1
  · exact hrect2
  · exact hrect3
  · exact hrect4
  · omega

private lemma isPDA_ofNatGrid_six {K Z s : ℕ} {g : Fin 6 → Fin K → ℕ}
    (hg : ∀ j k, g j k ≤ s)
    (hcol : ∀ k : Fin K, (Finset.univ.filter fun j : Fin 6 ↦ g j k = 0).card = Z)
    (hrow_inj : ∀ j : Fin 6, ∀ k₁ : Fin K, g j k₁ ≠ 0 →
      ∀ k₂ : Fin K, g j k₁ = g j k₂ → k₁ = k₂)
    (hcol_inj : ∀ k : Fin K, ∀ j₁ : Fin 6, g j₁ k ≠ 0 →
      ∀ j₂ : Fin 6, g j₁ k = g j₂ k → j₁ = j₂)
    (hrect0 : ∀ k₁ : Fin K, g 0 k₁ ≠ 0 → ∀ j₂ : Fin 6, ∀ k₂ : Fin K,
      g 0 k₁ = g j₂ k₂ → (0, k₁) ≠ (j₂, k₂) → g 0 k₂ = 0 ∧ g j₂ k₁ = 0)
    (hrect1 : ∀ k₁ : Fin K, g 1 k₁ ≠ 0 → ∀ j₂ : Fin 6, ∀ k₂ : Fin K,
      g 1 k₁ = g j₂ k₂ → (1, k₁) ≠ (j₂, k₂) → g 1 k₂ = 0 ∧ g j₂ k₁ = 0)
    (hrect2 : ∀ k₁ : Fin K, g 2 k₁ ≠ 0 → ∀ j₂ : Fin 6, ∀ k₂ : Fin K,
      g 2 k₁ = g j₂ k₂ → (2, k₁) ≠ (j₂, k₂) → g 2 k₂ = 0 ∧ g j₂ k₁ = 0)
    (hrect3 : ∀ k₁ : Fin K, g 3 k₁ ≠ 0 → ∀ j₂ : Fin 6, ∀ k₂ : Fin K,
      g 3 k₁ = g j₂ k₂ → (3, k₁) ≠ (j₂, k₂) → g 3 k₂ = 0 ∧ g j₂ k₁ = 0)
    (hrect4 : ∀ k₁ : Fin K, g 4 k₁ ≠ 0 → ∀ j₂ : Fin 6, ∀ k₂ : Fin K,
      g 4 k₁ = g j₂ k₂ → (4, k₁) ≠ (j₂, k₂) → g 4 k₂ = 0 ∧ g j₂ k₁ = 0)
    (hrect5 : ∀ k₁ : Fin K, g 5 k₁ ≠ 0 → ∀ j₂ : Fin 6, ∀ k₂ : Fin K,
      g 5 k₁ = g j₂ k₂ → (5, k₁) ≠ (j₂, k₂) → g 5 k₂ = 0 ∧ g j₂ k₁ = 0) :
    IsPDA 6 K Z (ofNatGrid (s := s) g) := by
  rw [isPDA_ofNatGrid_iff hg]
  refine ⟨hcol, hrow_inj, hcol_inj, ?_⟩
  intro j₁
  rcases j₁ with ⟨_ | _ | _ | _ | _ | _ | _, hj₁⟩
  · exact hrect0
  · exact hrect1
  · exact hrect2
  · exact hrect3
  · exact hrect4
  · exact hrect5
  · omega

/-- Explicit 4-symbol `5 × 5` candidate grid with 3 empty cells per column whose `(0, 0)` and
`(4, 2)` entries equal `1` while `(0, 2)` equals `3`. -/
def example44LeftRaw : Fin 5 → Fin 5 → Option (Fin 4) :=
  ofNatGrid (s := 4) fun j k ↦
    match (j.val, k.val) with
    | (0, 0) | (2, 1) | (4, 2) => 1
    | (1, 0) | (3, 1) | (4, 3) => 2
    | (0, 2) | (1, 4) | (2, 3) => 3
    | (3, 4) => 4
    | _ => 0

/-- `example44LeftRaw` fails the PDA rectangle condition at `(0, 0)` and `(4, 2)`. -/
theorem not_isPDA_example44LeftRaw : ¬IsPDA 5 5 3 example44LeftRaw := by
  intro hR
  have h1 : example44LeftRaw 0 0 = some 0 := by decide
  have h2 : example44LeftRaw 4 2 = some 0 := by decide
  have hnone := hR.rect_empty_left (by decide : ((0 : Fin 5), (0 : Fin 5)) ≠ (4, 2)) h1 h2
  have h3 : example44LeftRaw 0 2 = some 2 := by decide
  rw [h3] at hnone
  cases hnone

/-- Explicit optimal `4`-`PDA(5, 5, 3)` array. -/
def example44Left : Fin 5 → Fin 5 → Option (Fin 4) :=
  ofNatGrid (s := 4) fun j k ↦
    match (j.val, k.val) with
    | (0, 0) | (1, 1) | (2, 2) => 1
    | (3, 0) | (4, 1) => 2
    | (0, 3) | (3, 2) | (4, 4) => 3
    | (1, 3) | (2, 4) => 4
    | _ => 0

/-- `example44Left` is a valid `PDA(5, 5, 3)` over `Fin 4`. -/
theorem isPDA_example44Left : IsPDA 5 5 3 example44Left :=
  isPDA_ofNatGrid_five (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The minimum number of delivery packets for `F = 5`, `K = 5`, `Z = 3` is `4`. -/
theorem minPackets_five_five_three : minPackets 5 5 3 (by decide) = 4 := by
  apply le_antisymm
  · simpa using minPackets_le_of_isPDA (by decide) isPDA_example44Left
  · simpa using min_appear_le_minPackets 5 5 3 (by decide) (by decide)

/-- `example44Left` is an optimal `PDA(5, 5, 3)`. -/
theorem isOptimalPDA_example44Left : IsOptimalPDA 5 5 3 (by decide) example44Left :=
  IsOptimalPDA.of_le_minPackets isPDA_example44Left
    (by rw [Fintype.card_fin, minPackets_five_five_three])

/-- Explicit optimal `4`-`PDA(6, 4, 3)` array. -/
def example44Right : Fin 6 → Fin 4 → Option (Fin 4) :=
  ofNatGrid (s := 4) fun j k ↦
    match (j.val, k.val) with
    | (0, 2) | (1, 1) | (2, 0) => 1
    | (2, 3) | (4, 2) | (5, 1) => 2
    | (1, 3) | (3, 2) | (5, 0) => 3
    | (0, 3) | (3, 1) | (4, 0) => 4
    | _ => 0

/-- `example44Right` is a valid `PDA(6, 4, 3)` over `Fin 4`. -/
theorem isPDA_example44Right : IsPDA 6 4 3 example44Right :=
  isPDA_ofNatGrid_six (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The minimum number of delivery packets for `F = 6`, `K = 4`, `Z = 3` is `4`. -/
theorem minPackets_six_four_three : minPackets 6 4 3 (by decide) = 4 := by
  apply le_antisymm
  · simpa using minPackets_le_of_isPDA (by decide) isPDA_example44Right
  · simpa using min_appear_le_minPackets 6 4 3 (by decide) (by decide)

/-- `example44Right` is an optimal `PDA(6, 4, 3)`. -/
theorem isOptimalPDA_example44Right : IsOptimalPDA 6 4 3 (by decide) example44Right :=
  IsOptimalPDA.of_le_minPackets isPDA_example44Right
    (by rw [Fintype.card_fin, minPackets_six_four_three])

end MaxFreqAndExample44

section SmallF4Z2

private lemma natCeil_div_eq (a b : ℕ) (hb : 0 < b) :
    Nat.ceil ((a : ℚ) / (b : ℚ)) = (a + (b - 1)) / b := by
  have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ hb_pos]
    have hmul : a ≤ ((a + (b - 1)) / b) * b := by
      have hd := Nat.div_add_mod (a + (b - 1)) b
      have hm := Nat.mod_lt (a + (b - 1)) hb
      rw [Nat.mul_comm] at hd
      omega
    exact_mod_cast hmul
  · have hceil : (a : ℚ) / (b : ℚ) ≤ (Nat.ceil ((a : ℚ) / (b : ℚ)) : ℚ) := Nat.le_ceil _
    rw [div_le_iff₀ hb_pos] at hceil
    have hmul : a ≤ Nat.ceil ((a : ℚ) / (b : ℚ)) * b := by exact_mod_cast hceil
    rw [Nat.mul_comm] at hmul
    exact (Nat.div_le_iff_le_mul_add_pred hb).mpr (Nat.add_le_add_right hmul (b - 1))

/-- Explicit optimal `2`-`PDA(4, 2, 2)` array. -/
def fig1Grid2 : Fin 4 → Fin 2 → Option (Fin 2) :=
  ofNatGrid (s := 2) fun j k ↦
    match (j.val, k.val) with
    | (0, 0) | (2, 1) => 1
    | (1, 0) | (3, 1) => 2
    | _ => 0

/-- `fig1Grid2` is a valid `PDA(4, 2, 2)` over `Fin 2`. -/
theorem isPDA_fig1Grid2 : IsPDA 4 2 2 fig1Grid2 :=
  isPDA_ofNatGrid_four (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Explicit optimal `3`-`PDA(4, 3, 2)` array. -/
def fig1Grid3 : Fin 4 → Fin 3 → Option (Fin 3) :=
  ofNatGrid (s := 3) fun j k ↦
    match (j.val, k.val) with
    | (0, 0) | (3, 1) => 1
    | (1, 0) | (3, 2) => 2
    | (0, 2) | (2, 1) => 3
    | _ => 0

/-- `fig1Grid3` is a valid `PDA(4, 3, 2)` over `Fin 3`. -/
theorem isPDA_fig1Grid3 : IsPDA 4 3 2 fig1Grid3 :=
  isPDA_ofNatGrid_four (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Explicit optimal `4`-`PDA(4, 4, 2)` array. -/
def fig1Grid4 : Fin 4 → Fin 4 → Option (Fin 4) :=
  ofNatGrid (s := 4) fun j k ↦
    match (j.val, k.val) with
    | (0, 0) | (2, 1) => 1
    | (1, 0) | (3, 1) => 2
    | (0, 2) | (2, 3) => 3
    | (1, 2) | (3, 3) => 4
    | _ => 0

/-- `fig1Grid4` is a valid `PDA(4, 4, 2)` over `Fin 4`. -/
theorem isPDA_fig1Grid4 : IsPDA 4 4 2 fig1Grid4 :=
  isPDA_ofNatGrid_four (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Exact minimum packet count `s(4, 1, 2) = 2`. -/
theorem minPackets_four_one_two : minPackets 4 1 2 (by decide) = 2 := by
  simpa using minPackets_sub_of_mul_le 4 1 2 (by decide) (by decide)

/-- Exact minimum packet count `s(4, 2, 2) = 2`. -/
theorem minPackets_four_two_two : minPackets 4 2 2 (by decide) = 2 := by
  simpa using minPackets_two 4 2 (by decide)

/-- Exact minimum packet count `s(4, 3, 2) = 3`. -/
theorem minPackets_four_three_two : minPackets 4 3 2 (by decide) = 3 := by
  apply le_antisymm
  · simpa using minPackets_le_of_isPDA (by decide) isPDA_fig1Grid3
  · simpa using min_appear_le_minPackets 4 3 2 (by decide) (by decide)

/-- Exact minimum packet count `s(4, 4, 2) = 4`. -/
theorem minPackets_four_four_two : minPackets 4 4 2 (by decide) = 4 := by
  apply le_antisymm
  · simpa using minPackets_le_of_isPDA (by decide) isPDA_fig1Grid4
  · simpa using min_appear_le_minPackets 4 4 2 (by decide) (by decide)

private lemma minPackets_four_two_le (K : ℕ) :
    minPackets 4 K 2 (by decide) ≤
      if K % 6 = 0 ∨ K % 6 = 2 ∨ K % 6 = 5 then
        (2 * K + 2) / 3
      else
        (2 * K + 2) / 3 + 1 := by
  have hmul : ∀ m : ℕ, 1 ≤ m → minPackets 4 (6 * m) 2 (by decide) ≤ 4 * m := by
    intro m hm
    rcases exists_isRPDA_four_six_mul m hm with ⟨R, hR⟩
    simpa using minPackets_le_of_isPDA (by decide) hR.1
  have hsub : ∀ m : ℕ, 1 ≤ m → minPackets 4 (6 * m - 1) 2 (by decide) ≤ 4 * m := by
    intro m hm
    rcases exists_isRPDA_four_six_mul_sub_one m hm with ⟨R, hR⟩
    simpa using minPackets_le_of_isPDA (by decide) hR.1
  let l := K / 6
  let r := K % 6
  have hK : K = 6 * l + r := (Nat.div_add_mod K 6).symm
  have hr : r < 6 := Nat.mod_lt K (by decide)
  have h0 : minPackets 4 (6 * l) 2 (by decide) ≤ 4 * l := by
    rcases Nat.eq_zero_or_pos l with hl0 | hl_pos
    · simp [hl0, minPackets_zero_cols 4 2 (by decide)]
    · exact hmul l hl_pos
  split_ifs with hcase
  · rcases hcase with hr0 | hr2 | hr5
    · have hK_eq : K = 6 * l := by omega
      rw [hK_eq]
      exact h0.trans (by omega)
    · have hK_eq : K = 6 * l + 2 := by omega
      rw [hK_eq]
      have hle2 := minPackets_add_le (by decide : 2 ≤ 4) (6 * l) 2
      rw [minPackets_four_two_two] at hle2
      omega
    · have hK_eq : K = 6 * (l + 1) - 1 := by omega
      rw [hK_eq]
      exact (hsub (l + 1) (by omega)).trans (by omega)
  · by_cases hr1 : r = 1
    · have hle1 : minPackets 4 K 2 (by decide) ≤ minPackets 4 (6 * l + 2) 2 (by decide) :=
        minPackets_mono_K (by decide) (by omega)
      have hle2 := minPackets_add_le (by decide : 2 ≤ 4) (6 * l) 2
      rw [minPackets_four_two_two] at hle2
      omega
    · by_cases hr3 : r = 3
      · have hK_eq : K = 6 * l + 3 := by omega
        rw [hK_eq]
        have hle3 := minPackets_add_le (by decide : 2 ≤ 4) (6 * l) 3
        rw [minPackets_four_three_two] at hle3
        omega
      · have hle : minPackets 4 K 2 (by decide) ≤
            minPackets 4 (6 * (l + 1) - 1) 2 (by decide) :=
          minPackets_mono_K (by decide) (by omega)
        have hsub' := hsub (l + 1) (by omega)
        omega

private lemma le_minPackets_four_two (K : ℕ) :
    (if K % 6 = 0 ∨ K % 6 = 2 ∨ K % 6 = 5 then
      (2 * K + 2) / 3
    else
      (2 * K + 2) / 3 + 1) ≤ minPackets 4 K 2 (by decide) := by
  have hceil : (2 * K + 2) / 3 ≤ minPackets 4 K 2 (by decide) := by
    have h := ceil_div_le_minPackets 4 K 2 (by decide)
    simpa [Nat.mul_comm] using h
  split_ifs with hcase
  · exact hceil
  · by_contra hlt
    classical
    have hle_s : minPackets 4 K 2 (by decide) ≤ (2 * K + 2) / 3 := by omega
    let s := (2 * K + 2) / 3
    obtain ⟨R, hR⟩ := minPackets_spec 4 K 2 (by decide)
    have hs_eq : minPackets 4 K 2 (by decide) = s := le_antisymm hle_s hceil
    generalize minPackets 4 K 2 (by decide) = n at R hR hs_eq
    subst hs_eq
    by_cases hmod3 : K % 6 = 3
    · have heq : Fintype.card (Fin s) * (2 + 1) = K * (4 - 2) := by
        rw [Fintype.card_fin]
        omega
      have hdvd := dvd_choose_of_isPDA_eq_div hR (by decide) heq
      have hch : Nat.choose 4 2 = 6 := by decide
      rw [hch] at hdvd
      omega
    · have hmod14 : K % 6 = 1 ∨ K % 6 = 4 := by omega
      have hcard_le : (usedSymbols R).card ≤ s := by
        simpa using card_usedSymbols_le R
      have hsum_card : freqCount R 1 + freqCount R 2 + freqCount R 3 = (usedSymbols R).card := by
        have h := sum_freqCount_eq_card hR
        rw [show (2 : ℕ) + 1 = 3 by rfl] at h
        have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
        rw [hIcc] at h
        simpa [add_assoc] using h
      have hsum_mul :
          freqCount R 1 + 2 * freqCount R 2 + 3 * freqCount R 3 = 2 * K := by
        have h := sum_mul_freqCount_eq hR (by decide : 2 ≤ 4)
        rw [show (2 : ℕ) + 1 = 3 by rfl] at h
        have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
        rw [hIcc] at h
        have hmul : K * (4 - 2) = 2 * K := by omega
        rw [hmul] at h
        simpa [add_assoc] using h
      have ha1 : freqCount R 1 = 0 := by omega
      have ha2 : freqCount R 2 = 1 := by omega
      have hall_ne1 : ∀ t ∈ usedSymbols R, symFreq R t ≠ 1 := by
        intro t ht h1
        have hmem : t ∈ (usedSymbols R).filter (fun u ↦ symFreq R u = 1) :=
          Finset.mem_filter.mpr ⟨ht, h1⟩
        have hpos : 0 < freqCount R 1 := by
          rw [freqCount_def]
          exact Finset.card_pos.mpr ⟨t, hmem⟩
        omega
      have hex_t0 : ∃ t₀ ∈ usedSymbols R, symFreq R t₀ = 2 ∧
          ∀ t ∈ usedSymbols R, symFreq R t = 2 → t = t₀ := by
        have hc : ((usedSymbols R).filter (fun u ↦ symFreq R u = 2)).card = 1 := by
          rw [← freqCount_def, ha2]
        obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp hc
        have ht₀_mem : t₀ ∈ (usedSymbols R).filter (fun u ↦ symFreq R u = 2) := by
          rw [ht₀]
          exact Finset.mem_singleton_self t₀
        refine ⟨t₀, (Finset.mem_filter.mp ht₀_mem).1, (Finset.mem_filter.mp ht₀_mem).2, ?_⟩
        intro t ht h2
        have hmem : t ∈ (usedSymbols R).filter (fun u ↦ symFreq R u = 2) :=
          Finset.mem_filter.mpr ⟨ht, h2⟩
        rw [ht₀] at hmem
        exact Finset.mem_singleton.mp hmem
      rcases hex_t0 with ⟨t₀, ht₀_used, ht₀_freq, ht₀_uniq⟩
      have hall_freq3 : ∀ t ∈ usedSymbols R, t ≠ t₀ → symFreq R t = 3 := by
        intro t ht hne
        have hpos := symFreq_pos_iff_mem_usedSymbols.mpr ht
        have hle := symFreq_le_succ_empty hR t
        have hne1 := hall_ne1 t ht
        have hne2 : symFreq R t ≠ 2 := fun h2 ↦ hne (ht₀_uniq t ht h2)
        omega
      obtain ⟨j₁, k₁, hj₁k₁⟩ := mem_usedSymbols.mp ht₀_used
      let E₁ : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ R j₁ k = none
      let RowSyms : Finset (Fin s) :=
        (usedSymbols R).filter fun t ↦ ∃ k : Fin K, R j₁ k = some t
      have hcol_sum : ∑ k ∈ E₁, (sharedSymbols R j₁ k).card = 2 * E₁.card := by
        have hterm : ∀ k ∈ E₁, (sharedSymbols R j₁ k).card = 2 := by
          intro k hk
          have hk_none : R j₁ k = none := (Finset.mem_filter.mp hk).2
          have hle2 : (sharedSymbols R j₁ k).card ≤ 2 := by
            simpa using card_sharedSymbols_le_sub hR (by decide : 2 ≤ 4) j₁ k
          let FilledCol : Finset (Fin 4) := Finset.univ.filter fun j : Fin 4 ↦ (R j k).isSome
          have hFilled_card : FilledCol.card = 2 := by
            simpa using hR.card_filled_col (by decide : 2 ≤ 4) k
          have hge2 : FilledCol.card ≤ (sharedSymbols R j₁ k).card := by
            refine card_le_of_exists_unique FilledCol (sharedSymbols R j₁ k)
              (fun j u ↦ R j k = some u) ?_ ?_
            · intro j hj
              have hj_some : (R j k).isSome := (Finset.mem_filter.mp hj).2
              rcases Option.isSome_iff_exists.mp hj_some with ⟨u, hjk⟩
              have hu_used : u ∈ usedSymbols R := mem_usedSymbols.mpr ⟨j, k, hjk⟩
              have hu_row : ∃ k' : Fin K, R j₁ k' = some u := by
                by_cases hut0 : u = t₀
                · exact ⟨k₁, hut0 ▸ hj₁k₁⟩
                · have hu3 : symFreq R u = 3 := hall_freq3 u hu_used hut0
                  have hrows_card : (symRows R u).card = 3 :=
                    (card_symRows_eq_symFreq hR u).trans hu3
                  have herase_pos : 0 < (FilledCol.erase j).card := by
                    rw [Finset.card_erase_of_mem hj, hFilled_card]
                    decide
                  obtain ⟨j', hj'_er⟩ := Finset.card_pos.mp herase_pos
                  rcases Finset.mem_erase.mp hj'_er with ⟨hj'_ne, hj'_fil⟩
                  have hj'_not_row : j' ∉ symRows R u := by
                    intro hj'_in
                    obtain ⟨c, hc⟩ := mem_symRows.mp hj'_in
                    have hne_pair : (j, k) ≠ (j', c) := fun h ↦ hj'_ne (Prod.mk.inj h).1.symm
                    have hnone := hR.rect_empty_right hne_pair hjk hc
                    have hsome := (Finset.mem_filter.mp hj'_fil).2
                    rw [hnone] at hsome
                    cases hsome
                  have hsub : symRows R u ⊆ Finset.univ.erase j' := by
                    intro r hr
                    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ r⟩
                    rintro rfl
                    exact hj'_not_row hr
                  have heq_rows : symRows R u = Finset.univ.erase j' :=
                    Finset.eq_of_subset_of_card_le hsub (by
                      rw [Finset.card_erase_of_mem (Finset.mem_univ j'),
                        Finset.card_univ, Fintype.card_fin, hrows_card])
                  have hj₁_ne_j' : j₁ ≠ j' := by
                    rintro rfl
                    have hsome := (Finset.mem_filter.mp hj'_fil).2
                    rw [hk_none] at hsome
                    cases hsome
                  have hj₁_in : j₁ ∈ symRows R u := by
                    rw [heq_rows]
                    exact Finset.mem_erase.mpr ⟨hj₁_ne_j', Finset.mem_univ j₁⟩
                  exact mem_symRows.mp hj₁_in
              exact ⟨u, mem_sharedSymbols.mpr ⟨hk_none, hu_row, j, hjk⟩, hjk⟩
            · intro r₁ _ r₂ _ u _ h1 h2
              exact hR.col_inj h1 h2
          omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      have hsym_sum : ∑ k ∈ E₁, (sharedSymbols R j₁ k).card =
          1 + 2 * (RowSyms.erase t₀).card := by
        have hswap : ∑ k ∈ E₁, (sharedSymbols R j₁ k).card =
            ∑ t ∈ RowSyms, (E₁.filter (sharesEmptyCell R j₁ · t)).card := by
          have h1 : ∀ k ∈ E₁, (sharedSymbols R j₁ k).card =
              ∑ t ∈ RowSyms, if sharesEmptyCell R j₁ k t then 1 else 0 := by
            intro k _
            have hsub : sharedSymbols R j₁ k ⊆ RowSyms := by
              intro t ht
              obtain ⟨_, ⟨c, hc⟩, _⟩ := mem_sharedSymbols.mp ht
              exact Finset.mem_filter.mpr ⟨mem_usedSymbols.mpr ⟨j₁, c, hc⟩, c, hc⟩
            rw [← Finset.card_filter]
            have hfilt_eq : RowSyms.filter (sharesEmptyCell R j₁ k) = sharedSymbols R j₁ k := by
              ext t
              simp only [Finset.mem_filter, mem_sharedSymbols]
              constructor
              · exact fun h ↦ h.2
              · intro ht
                exact ⟨hsub (mem_sharedSymbols.mpr ht), ht⟩
            rw [hfilt_eq]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.card_filter]
        rw [hswap]
        have hterm : ∀ t ∈ RowSyms,
            (E₁.filter (sharesEmptyCell R j₁ · t)).card = symFreq R t - 1 := by
          intro t ht
          obtain ⟨c, hc⟩ := (Finset.mem_filter.mp ht).2
          have hfilt_eq : E₁.filter (sharesEmptyCell R j₁ · t) = (symCols R t).erase c := by
            ext k
            simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and, sharesEmptyCell_iff,
              Finset.mem_erase, mem_symCols]
            constructor
            · rintro ⟨hk_none, _, _, j, hjk⟩
              have hne : k ≠ c := by
                rintro rfl
                rw [hk_none] at hc
                cases hc
              exact ⟨hne, j, hjk⟩
            · rintro ⟨hne, j, hjk⟩
              have hne_pair : (j₁, c) ≠ (j, k) := fun h ↦ hne (Prod.mk.inj h).2.symm
              exact ⟨hR.rect_empty_left hne_pair hc hjk, hR.rect_empty_left hne_pair hc hjk,
                ⟨c, hc⟩, j, hjk⟩
          have hc_mem : c ∈ symCols R t := mem_symCols.mpr ⟨j₁, hc⟩
          rw [hfilt_eq, Finset.card_erase_of_mem hc_mem, card_symCols_eq_symFreq hR t]
        rw [Finset.sum_congr rfl hterm]
        have ht₀_row : t₀ ∈ RowSyms := Finset.mem_filter.mpr ⟨ht₀_used, k₁, hj₁k₁⟩
        rw [← Finset.add_sum_erase RowSyms _ ht₀_row, ht₀_freq]
        have herase_term : ∀ t ∈ RowSyms.erase t₀, symFreq R t - 1 = 2 := by
          intro t ht
          rcases Finset.mem_erase.mp ht with ⟨hne, ht_row⟩
          have hu := hall_freq3 t (Finset.mem_filter.mp ht_row).1 hne
          omega
        rw [Finset.sum_congr rfl herase_term, Finset.sum_const, smul_eq_mul]
        omega
      omega

/-- Exact minimum packet count `s(4, K, 2)` for all `K : ℕ`. -/
theorem minPackets_four_two (K : ℕ) :
    minPackets 4 K 2 (by decide) =
      if K % 6 = 0 ∨ K % 6 = 2 ∨ K % 6 = 5 then
        (2 * K + 2) / 3
      else
        (2 * K + 2) / 3 + 1 :=
  le_antisymm (minPackets_four_two_le K) (le_minPackets_four_two K)

/-- Exact minimum packet count `s(4, K, 2)` expressed using `Nat.ceil ((2 * K : ℚ) / 3)`. -/
theorem minPackets_four_two_eq_ceil (K : ℕ) :
    minPackets 4 K 2 (by decide) =
      if K % 6 = 0 ∨ K % 6 = 2 ∨ K % 6 = 5 then
        Nat.ceil ((2 * K : ℚ) / 3)
      else
        Nat.ceil ((2 * K : ℚ) / 3) + 1 := by
  rw [minPackets_four_two K]
  have hceil : Nat.ceil ((2 * K : ℚ) / 3) = (2 * K + 2) / 3 := by
    simpa [Nat.cast_mul] using natCeil_div_eq (2 * K) 3 (by decide)
  rw [hceil]

end SmallF4Z2

end Papers.arxiv_2311_15178
