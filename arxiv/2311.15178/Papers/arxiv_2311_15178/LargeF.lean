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

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2311_15178.BasicBounds
public import Papers.arxiv_2311_15178.Defs
public import Papers.arxiv_2311_15178.GeneralRPDA
public import Papers.arxiv_2311_15178.SmallF

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimum Delivery Packets $s(F, K, Z)$ for Large $F$

Optimality of the transposed binomial-column placement delivery array
$\mathrm{PDA}(\binom{K}{t}, K, \binom{K - 1}{t - 1})$, row-frequency and full-row structural
bounds, and exact determination of $s(F, 4, 3)$ for all $F \ge 4$.

## Main declarations

* `Papers.arxiv_2311_15178.symFreq_le_succ_rowEmpty`,
  `Papers.arxiv_2311_15178.sum_rowEmpty_eq`,
  `Papers.arxiv_2311_15178.card_fullRows_ge`,
  `Papers.arxiv_2311_15178.card_ge_add_minPackets_of_fullRow`,
  `Papers.arxiv_2311_15178.minPackets_succ_le_add`: row-based symbol frequency upper bound,
  empty-cell sum identity, lower bound $F - KZ$ on the number of all-filled rows, and exact
  row-deletion / row-insertion packet bounds.
* `Papers.arxiv_2311_15178.choose_sub_one_le`,
  `Papers.arxiv_2311_15178.choose_mul_sub_div_eq`,
  `Papers.arxiv_2311_15178.minPackets_choose_largeF`,
  `Papers.arxiv_2311_15178.minPackets_choose_largeF_div`,
  `Papers.arxiv_2311_15178.isOptimalPDA_transpose_generalRPDA`: exact determination
  $s(\binom{K}{t}, K, \binom{K - 1}{t - 1}) = \binom{K}{t + 1} = \binom{K}{t}(K - t) / (t + 1)$
  for $1 \le t \le K$ under standard Lean axioms.
* `Papers.arxiv_2311_15178.fig4Grid5`, `Papers.arxiv_2311_15178.fig4Grid6`,
  `Papers.arxiv_2311_15178.fig4Grid7`, `Papers.arxiv_2311_15178.pda743OptGrid`,
  `Papers.arxiv_2311_15178.fig4Grid8`, `Papers.arxiv_2311_15178.fig4Grid9`,
  `Papers.arxiv_2311_15178.fig4Grid9Sub8`,
  `Papers.arxiv_2311_15178.card_ge_of_two_freqThree_four_three`,
  `Papers.arxiv_2311_15178.minPackets_four_four_three`,
  `Papers.arxiv_2311_15178.minPackets_five_four_three`,
  `Papers.arxiv_2311_15178.minPackets_seven_four_three`,
  `Papers.arxiv_2311_15178.minPackets_seven_four_three_ne_eight`,
  `Papers.arxiv_2311_15178.minPackets_eight_four_three`,
  `Papers.arxiv_2311_15178.minPackets_nine_four_three`: Figure 6 arrays, the optimal
  $7$-$\mathrm{PDA}(7, 4, 3)$ grid, the remark verifying that the first $8$ rows of `fig4Grid9`
  form a $\mathrm{PDA}(8, 4, 2)$, and exact values of $s(F, 4, 3)$ for $4 \le F \le 9$.
* `Papers.arxiv_2311_15178.fig5Grid10`, `Papers.arxiv_2311_15178.fig5Grid11`,
  `Papers.arxiv_2311_15178.fig5Grid12`,
  `Papers.arxiv_2311_15178.minPackets_ten_four_three`,
  `Papers.arxiv_2311_15178.minPackets_eleven_four_three`,
  `Papers.arxiv_2311_15178.minPackets_twelve_four_three`,
  `Papers.arxiv_2311_15178.minPackets_four_three_ge_twelve`: Figure 7 arrays, exact values of
  $s(F, 4, 3)$ for $F \in \{10, 11, 12\}$, and the closed-form formula $s(F, 4, 3) = 4F - 30$ for
  all $F \ge 12$.

## Source correspondence

Corresponds to `optimal-4.tex` (`arXiv:2311.15178v1`), Section 4.2
(`$s(F, K, Z)$ for large $F$`, lines 1312–1665):
* Theorem 4.13 (`\label{t.largeF}`, lines 1344–1351):
  `Papers.arxiv_2311_15178.minPackets_choose_largeF`,
  `Papers.arxiv_2311_15178.minPackets_choose_largeF_div`,
  `Papers.arxiv_2311_15178.isOptimalPDA_transpose_generalRPDA`.
* Lemma 4.14 and Figure 6 (`\label{f.largeF}`, lines 1358–1550):
  `Papers.arxiv_2311_15178.fig4Grid5`, `Papers.arxiv_2311_15178.fig4Grid6`,
  `Papers.arxiv_2311_15178.fig4Grid7`, `Papers.arxiv_2311_15178.pda743OptGrid`,
  `Papers.arxiv_2311_15178.fig4Grid8`, `Papers.arxiv_2311_15178.fig4Grid9`,
  `Papers.arxiv_2311_15178.minPackets_four_four_three`,
  `Papers.arxiv_2311_15178.minPackets_five_four_three`,
  `Papers.arxiv_2311_15178.minPackets_seven_four_three`,
  `Papers.arxiv_2311_15178.minPackets_eight_four_three`,
  `Papers.arxiv_2311_15178.minPackets_nine_four_three`.
* Remark 4.15 on `PDA(8, 4, 2)` (lines 1442–1445): `Papers.arxiv_2311_15178.fig4Grid9Sub8`,
  `Papers.arxiv_2311_15178.isPDA_fig4Grid9Sub8`.
* Lemma 4.16 and Figure 7 (`\label{f.largeF2}`, lines 1553–1647):
  `Papers.arxiv_2311_15178.fig5Grid10`, `Papers.arxiv_2311_15178.fig5Grid11`,
  `Papers.arxiv_2311_15178.fig5Grid12`,
  `Papers.arxiv_2311_15178.minPackets_ten_four_three`,
  `Papers.arxiv_2311_15178.minPackets_eleven_four_three`,
  `Papers.arxiv_2311_15178.minPackets_twelve_four_three`.
* Theorem 4.17 on $s(F, 4, 3) = 4F - 30$ (lines 1650–1659):
  `Papers.arxiv_2311_15178.minPackets_four_three_ge_twelve`.
* Remark 4.18 on $F > KZ$ (lines 1661–1665):
  `Papers.arxiv_2311_15178.card_fullRows_ge`,
  `Papers.arxiv_2311_15178.card_ge_add_minPackets_of_fullRow`.

## Formalization Notes

* Lemma 4.14 (`\label{l.F4-9}`, line 1359 and case $F = 7$, lines 1372–1395 of
  `arXiv:2311.15178v1`): the source paper states $s(7, 4, 3) = 8$ by claiming $a_3 \le 1$ in the
  case of two $3$-element rows sharing one symbol. In fact
  `Papers.arxiv_2311_15178.pda743OptGrid` shares symbol `1` across its two $3$-element rows while
  achieving $(a_1, a_2, a_3) = (0, 5, 2)$, giving a valid $7$-$\mathrm{PDA}(7, 4, 3)$; combined with
  the double-counting lower bound this proves the sharp value $s(7, 4, 3) = 7$
  (`Papers.arxiv_2311_15178.minPackets_seven_four_three`,
  `Papers.arxiv_2311_15178.minPackets_seven_four_three_ne_eight`).
-/

@[expose] public section

namespace Papers.arxiv_2311_15178

section RowEmptyAndFullRows

/-- In a `PDA(F, K, Z)`, if symbol `t` appears in row `j`, then its frequency `symFreq R t` is at
most one plus the number of empty cells in row `j`. -/
theorem symFreq_le_succ_rowEmpty {F K Z : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) {j : Fin F} {k : Fin K} {t : S}
    (hjk : R j k = some t) :
    symFreq R t ≤ (Finset.univ.filter fun c : Fin K ↦ R j c = none).card + 1 := by
  let P : Finset (Fin F × Fin K) :=
    (Finset.univ (α := Fin F × Fin K)).filter fun p ↦ R p.1 p.2 = some t
  have hp₀ : (j, k) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩
  let P' : Finset (Fin F × Fin K) := P.erase (j, k)
  have hcard : P.card = P'.card + 1 := (Finset.card_erase_add_one hp₀).symm
  have hinj : Set.InjOn Prod.snd (P' : Set (Fin F × Fin K)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hp₁' := Finset.mem_of_mem_erase hp₁
    have hp₂' := Finset.mem_of_mem_erase hp₂
    rw [Finset.mem_filter] at hp₁' hp₂'
    exact Prod.ext (hR.col_inj hp₁'.2 (heq ▸ hp₂'.2)) heq
  have hsub : P'.image Prod.snd ⊆ Finset.univ.filter fun c : Fin K ↦ R j c = none := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨⟨j', k'⟩, hp', rfl⟩
    rcases Finset.mem_erase.mp hp' with ⟨hne, hp_mem⟩
    have hj'k' : R j' k' = some t := (Finset.mem_filter.mp hp_mem).2
    have hnone : R j k' = none := hR.rect_empty_left hne.symm hjk hj'k'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone⟩
  have hle : P'.card ≤ (Finset.univ.filter fun c : Fin K ↦ R j c = none).card := by
    calc
      P'.card = (P'.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.filter fun c : Fin K ↦ R j c = none).card := Finset.card_le_card hsub
  rw [symFreq_def]
  change P.card ≤ _
  rw [hcard]
  exact Nat.add_le_add_right hle 1

/-- In a `PDA(F, K, Z)`, the row empty-cell counts sum to `K * Z`. -/
theorem sum_rowEmpty_eq {F K Z : ℕ} {S : Type*} {R : Fin F → Fin K → Option S}
    (hR : IsPDA F K Z R) :
    ∑ j : Fin F, (Finset.univ.filter fun k : Fin K ↦ R j k = none).card = K * Z := by
  classical
  calc
    ∑ j : Fin F, (Finset.univ.filter fun k : Fin K ↦ R j k = none).card
        = ∑ j : Fin F, ∑ k : Fin K, if R j k = none then 1 else 0 := by
            simp_rw [Finset.card_filter]
    _ = ∑ k : Fin K, ∑ j : Fin F, if R j k = none then 1 else 0 := Finset.sum_comm
    _ = ∑ k : Fin K, (emptyRows R k).card := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.card_filter]
          congr 1
          ext j
          simp
    _ = ∑ _k : Fin K, Z := Finset.sum_congr rfl fun k _ ↦ hR.card_emptyRows k
    _ = K * Z := by simp

/-- In any `PDA(F, K, Z)`, at least `F - K * Z` rows contain no empty cells. -/
theorem card_fullRows_ge {F K Z : ℕ} {S : Type*} {R : Fin F → Fin K → Option S}
    (hR : IsPDA F K Z R) :
    F - K * Z ≤ (Finset.univ.filter fun j : Fin F ↦ ∀ k : Fin K, (R j k).isSome).card := by
  let Full : Finset (Fin F) := Finset.univ.filter fun j : Fin F ↦ ∀ k : Fin K, (R j k).isSome
  let NonFull : Finset (Fin F) := Finset.univ.filter fun j : Fin F ↦ ¬∀ k : Fin K, (R j k).isSome
  have hsplit : Full.card + NonFull.card = F := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin F)))
      (fun j : Fin F ↦ ∀ k : Fin K, (R j k).isSome)
    simpa [Full, NonFull] using h
  have hle : NonFull.card ≤ K * Z := by
    calc
      NonFull.card = ∑ _j ∈ NonFull, 1 := by simp
      _ ≤ ∑ j ∈ NonFull, (Finset.univ.filter fun k : Fin K ↦ R j k = none).card := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hnot : ¬∀ k : Fin K, (R j k).isSome := (Finset.mem_filter.mp hj).2
            push Not at hnot
            rcases hnot with ⟨k, hk⟩
            have hnone : R j k = none := Option.not_isSome_iff_eq_none.mp hk
            exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone⟩⟩
      _ ≤ ∑ j : Fin F, (Finset.univ.filter fun k : Fin K ↦ R j k = none).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = K * Z := sum_rowEmpty_eq hR
  change F - K * Z ≤ Full.card
  omega

/-- If a `PDA(F + 1, K, Z)` over `S` contains a row `j₀` with no empty cells, then the `K` symbols
in row `j₀` are pairwise distinct and absent from all other rows, giving
`K + minPackets F K Z hZ ≤ Fintype.card S`. -/
theorem card_ge_add_minPackets_of_fullRow {F K Z : ℕ} {S : Type*} [Fintype S]
    {R : Fin (F + 1) → Fin K → Option S} (hR : IsPDA (F + 1) K Z R) (hZ : Z ≤ F)
    {j₀ : Fin (F + 1)} (hfull : ∀ k : Fin K, (R j₀ k).isSome) :
    K + minPackets F K Z hZ ≤ Fintype.card S := by
  classical
  let ι : Fin F ↪ Fin (F + 1) := j₀.succAboveEmb
  have hrange : ∀ j : Fin (F + 1), j ∉ Set.range ι → j = j₀ := by
    intro j hj
    by_contra hne
    rcases Fin.exists_succAbove_eq hne with ⟨i, rfl⟩
    exact hj ⟨i, rfl⟩
  let R' : Fin F → Fin K → Option S := subRows ι R
  have hR' : IsPDA F K Z R' := hR.subRows_of_empty_outside ι fun j hj k ↦ (hrange j hj) ▸ hfull k
  let RowSyms : Finset S := (Finset.univ (α := Fin K)).biUnion fun k ↦ (R j₀ k).toFinset
  have hRowSyms_card : RowSyms.card = K := by
    rw [Finset.card_biUnion]
    · have h1 : ∀ k ∈ (Finset.univ : Finset (Fin K)), (R j₀ k).toFinset.card = 1 := by
        intro k _
        rcases Option.isSome_iff_exists.mp (hfull k) with ⟨t, ht⟩
        simp [ht]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
    · intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro t ht₁ ht₂
      simp only [Option.mem_toFinset] at ht₁ ht₂
      exact hne (hR.row_inj ht₁ ht₂)
  have hdisj : Disjoint RowSyms (usedSymbols R') := by
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    rcases Finset.mem_biUnion.mp ht₁ with ⟨k₁, _, hk₁⟩
    have h₁ : R j₀ k₁ = some t := Option.mem_toFinset.mp hk₁
    rcases mem_usedSymbols.mp ht₂ with ⟨i, k₂, h₂⟩
    have hne : (j₀, k₁) ≠ (ι i, k₂) := by
      intro heq
      exact Fin.succAbove_ne j₀ i (Prod.mk.inj heq).1.symm
    have hnone : R j₀ k₂ = none := hR.rect_empty_left hne h₁ h₂
    have hsome := hfull k₂
    simp [hnone] at hsome
  have hmin : minPackets F K Z hZ ≤ (usedSymbols R').card := minPackets_le_of_usedSymbols hZ hR'
  have hunion : (RowSyms ∪ usedSymbols R').card ≤ Fintype.card S := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hRowSyms_card] at hunion
  omega

/-- Appending one all-filled row with `K` fresh symbols to a `PDA(F, K, Z)` increases the packet
count by at most `K`: `minPackets (F + 1) K Z _ ≤ minPackets F K Z hZ + K`. -/
theorem minPackets_succ_le_add {F K Z : ℕ} (hZ : Z ≤ F) :
    minPackets (F + 1) K Z (Nat.le_succ_of_le hZ) ≤ minPackets F K Z hZ + K := by
  rcases minPackets_spec F K Z hZ with ⟨R, hR⟩
  let s := minPackets F K Z hZ
  let R' : Fin (F + 1) → Fin K → Option (Fin s ⊕ Fin K) :=
    fun j k ↦ Fin.lastCases (some (Sum.inr k)) (fun i ↦ (R i k).map Sum.inl) j
  have hinr : ∀ {j k k'}, R' j k = some (Sum.inr k') → j = Fin.last F ∧ k = k' := by
    intro j k k' h
    refine Fin.lastCases ?_ ?_ j h
    · intro h
      simp only [R', Fin.lastCases_last, Option.some.injEq, Sum.inr.injEq] at h
      exact ⟨rfl, h⟩
    · intro i h
      simp only [R', Fin.lastCases_castSucc, Option.map_eq_some_iff] at h
      rcases h with ⟨_, _, heq⟩; cases heq
  have hinl : ∀ {j k u}, R' j k = some (Sum.inl u) →
      ∃ i : Fin F, j = i.castSucc ∧ R i k = some u := by
    intro j k u h
    refine Fin.lastCases ?_ ?_ j h
    · intro h; simp [R'] at h
    · intro i h
      simp only [R', Fin.lastCases_castSucc, Option.map_eq_some_iff] at h
      rcases h with ⟨u', hu', heq⟩
      exact ⟨i, rfl, Sum.inl.inj heq ▸ hu'⟩
  have hR' : IsPDA (F + 1) K Z R' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      have hmap :
          (Finset.univ.filter fun j : Fin (F + 1) ↦ (R' j k).isNone) =
            (Finset.univ.filter fun i : Fin F ↦ (R i k).isNone).map Fin.castSuccEmb := by
        ext j
        rw [Finset.mem_map]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.coe_castSuccEmb]
        refine Fin.lastCases ?_ ?_ j
        · simp only [R', Fin.lastCases_last, Option.isNone_some, Bool.false_eq_true, false_iff,
            not_exists, not_and]
          exact fun i _ ↦ Fin.castSucc_ne_last i
        · intro i
          simp only [R', Fin.lastCases_castSucc, Option.isNone_map]
          exact ⟨fun hi ↦ ⟨i, hi, rfl⟩, fun ⟨i', hi', heq⟩ ↦ (Fin.castSucc_inj.mp heq) ▸ hi'⟩
      rw [hmap, Finset.card_map, hR.card_empty_col k]
    · intro j k₁ k₂ t h₁ h₂
      rcases t with u | k'
      · obtain ⟨i₁, rfl, hu₁⟩ := hinl h₁
        obtain ⟨i₂, hi, hu₂⟩ := hinl h₂
        exact hR.row_inj hu₁ ((Fin.castSucc_inj.mp hi).symm ▸ hu₂)
      · exact (hinr h₁).2.trans (hinr h₂).2.symm
    · intro k j₁ j₂ t h₁ h₂
      rcases t with u | k'
      · obtain ⟨i₁, rfl, hu₁⟩ := hinl h₁
        obtain ⟨i₂, rfl, hu₂⟩ := hinl h₂
        exact congrArg Fin.castSucc (hR.col_inj hu₁ hu₂)
      · exact (hinr h₁).1.trans (hinr h₂).1.symm
    · intro j₁ j₂ k₁ k₂ t hne h₁ h₂
      rcases t with u | k'
      · obtain ⟨i₁, rfl, hu₁⟩ := hinl h₁
        obtain ⟨i₂, rfl, hu₂⟩ := hinl h₂
        have hne' : (i₁, k₁) ≠ (i₂, k₂) := fun h ↦
          hne (Prod.ext (congrArg Fin.castSucc (Prod.mk.inj h).1) (Prod.mk.inj h).2)
        obtain ⟨hl, hr⟩ := hR.rect_empty hne' hu₁ hu₂
        simp [R', hl, hr]
      · obtain ⟨rfl, rfl⟩ := hinr h₁
        obtain ⟨rfl, rfl⟩ := hinr h₂
        exact False.elim (hne rfl)
  have hle := minPackets_le_of_isPDA (Nat.le_succ_of_le hZ) hR'
  simpa [s, Fintype.card_sum, Fintype.card_fin] using hle

end RowEmptyAndFullRows

section TheoremLargeF

/-- For `1 ≤ t ≤ K`, `Nat.choose (K - 1) (t - 1) ≤ Nat.choose K t`. -/
theorem choose_sub_one_le (K t : ℕ) (ht : 1 ≤ t) (htK : t ≤ K) :
    Nat.choose (K - 1) (t - 1) ≤ Nat.choose K t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ K)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [Nat.add_sub_cancel, Nat.choose_succ_succ']
  exact Nat.le_add_right _ _

/-- Binomial identity `(Nat.choose K t * (K - t)) / (t + 1) = Nat.choose K (t + 1)`. -/
theorem choose_mul_sub_div_eq (K t : ℕ) :
    (Nat.choose K t * (K - t)) / (t + 1) = Nat.choose K (t + 1) := by
  rw [← Nat.choose_succ_right_eq K t, Nat.mul_div_cancel _ (Nat.succ_pos t)]

private lemma succ_mul_choose_eq :
    ∀ k r : ℕ, (k + 1) * Nat.choose k r = (r + 1) * Nat.choose (k + 1) (r + 1)
  | 0, 0 => rfl
  | 0, r + 1 => by
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 < r + 1),
      Nat.choose_eq_zero_of_lt (by omega : 1 < r + 2)]
    simp
  | k + 1, 0 => by simp
  | k + 1, r + 1 => by
    have h1 := succ_mul_choose_eq k r
    have h2 := succ_mul_choose_eq k (r + 1)
    have h3 : Nat.choose (k + 1) (r + 1) = Nat.choose k r + Nat.choose k (r + 1) :=
      Nat.choose_succ_succ' k r
    have h4 :
        Nat.choose (k + 2) (r + 2) = Nat.choose (k + 1) (r + 1) + Nat.choose (k + 1) (r + 2) :=
      Nat.choose_succ_succ' (k + 1) (r + 1)
    calc
      (k + 2) * Nat.choose (k + 1) (r + 1)
          = (k + 1) * (Nat.choose k r + Nat.choose k (r + 1)) + Nat.choose (k + 1) (r + 1) := by
              rw [← h3]; ring
      _ = (k + 1) * Nat.choose k r + (k + 1) * Nat.choose k (r + 1) +
            Nat.choose (k + 1) (r + 1) := by ring
      _ = (r + 1) * Nat.choose (k + 1) (r + 1) + (r + 2) * Nat.choose (k + 1) (r + 2) +
            Nat.choose (k + 1) (r + 1) := by rw [h1, h2]
      _ = (r + 2) * (Nat.choose (k + 1) (r + 1) + Nat.choose (k + 1) (r + 2)) := by ring
      _ = (r + 2) * Nat.choose (k + 2) (r + 2) := by rw [h4]

private lemma rat_tangent_ineq (K t x : ℚ) (hK : 0 ≤ K) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    (K - t) / (t + 1) - (K + 1) / ((t + 1) ^ 2) * (x - t) ≤ (K - x) / (x + 1) := by
  have hx1 : 0 < x + 1 := by linarith
  have ht1 : 0 < t + 1 := by linarith
  have hdiff :
      (K - x) / (x + 1) - ((K - t) / (t + 1) - (K + 1) / ((t + 1) ^ 2) * (x - t)) =
        (K + 1) * (x - t) ^ 2 / ((x + 1) * (t + 1) ^ 2) := by
    have hx0 : x + 1 ≠ 0 := ne_of_gt hx1
    have ht0 : t + 1 ≠ 0 := ne_of_gt ht1
    field_simp
    ring
  have hnonneg : 0 ≤ (K + 1) * (x - t) ^ 2 / ((x + 1) * (t + 1) ^ 2) := by
    apply div_nonneg
    · exact mul_nonneg (by linarith) (sq_nonneg _)
    · exact mul_nonneg (le_of_lt hx1) (sq_nonneg _)
  linarith

/-- For `1 ≤ t ≤ K`, the minimum number of delivery packets of a
`PDA(Nat.choose K t, K, Nat.choose (K - 1) (t - 1))` is `Nat.choose K (t + 1)`. -/
theorem minPackets_choose_largeF (K t : ℕ) (ht : 1 ≤ t) (htK : t ≤ K) :
    minPackets (Nat.choose K t) K (Nat.choose (K - 1) (t - 1)) (choose_sub_one_le K t ht htK) =
      Nat.choose K (t + 1) := by
  apply le_antisymm
  · simpa [Fintype.card_fin] using
      minPackets_le_of_isPDA (choose_sub_one_le K t ht htK) (isPDA_transpose_generalRPDA K t ht)
  · refine le_minPackets (choose_sub_one_le K t ht htK) fun s ⟨R, hR⟩ ↦ ?_
    let F := Nat.choose K t
    let Z := Nat.choose (K - 1) (t - 1)
    let e : Fin F → ℕ := fun j ↦ (Finset.univ.filter fun k : Fin K ↦ R j k = none).card
    have he_le : ∀ j : Fin F, e j ≤ K := fun j ↦ by
      simpa [e] using Finset.card_le_univ (Finset.univ.filter fun k : Fin K ↦ R j k = none)
    have hKZ : K * Z = t * F := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ K)
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ht
      simpa [F, Z, Nat.add_sub_cancel] using succ_mul_choose_eq k r
    have hsum_e_rat : ∑ j : Fin F, ((e j : ℚ) - (t : ℚ)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Nat.cast_sum, (sum_rowEmpty_eq hR).trans hKZ, Nat.cast_mul, mul_comm]
      ring
    let w : Fin F × Fin K → ℚ := fun p ↦
      match R p.1 p.2 with
      | none => 0
      | some u => (symFreq R u : ℚ)⁻¹
    have hsum_upper : ∑ j : Fin F, ∑ k : Fin K, w (j, k) = ((usedSymbols R).card : ℚ) := by
      have hprod : ∑ j : Fin F, ∑ k : Fin K, w (j, k) = ∑ p : Fin F × Fin K, w p := by
        rw [← Finset.univ_product_univ, Finset.sum_product]
      rw [hprod]
      have hsplit : ∑ p : Fin F × Fin K, w p =
          ∑ p ∈ (Finset.univ (α := Fin F × Fin K)).filter (fun p ↦ (R p.1 p.2).isSome), w p := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun p : Fin F × Fin K ↦ (R p.1 p.2).isSome)]
        have h0 :
            ∑ p ∈ Finset.univ.filter (fun p : Fin F × Fin K ↦ ¬(R p.1 p.2).isSome), w p = 0 :=
          Finset.sum_eq_zero fun p hp ↦ by
            simp [w, Option.not_isSome_iff_eq_none.mp (Finset.mem_filter.mp hp).2]
        rw [h0, add_zero]
      rw [hsplit]
      have hmaps : ∀ p ∈ (Finset.univ (α := Fin F × Fin K)).filter (fun p ↦ (R p.1 p.2).isSome),
          R p.1 p.2 ∈ (usedSymbols R).image some := fun p hp ↦ by
        rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hp).2 with ⟨u, hu⟩
        exact Finset.mem_image.mpr ⟨u, mem_usedSymbols.mpr ⟨p.1, p.2, hu⟩, hu.symm⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps,
        Finset.sum_image fun _ _ _ _ h ↦ Option.some.inj h]
      have hterm : ∀ u ∈ usedSymbols R,
          ∑ p ∈ ((Finset.univ (α := Fin F × Fin K)).filter fun p ↦ (R p.1 p.2).isSome).filter
            (fun p ↦ R p.1 p.2 = some u), w p = 1 := fun u hu ↦ by
        have hpos : (0 : ℚ) < (symFreq R u : ℚ) :=
          Nat.cast_pos.mpr (symFreq_pos_iff_mem_usedSymbols.mpr hu)
        have hfilt :
            ((Finset.univ (α := Fin F × Fin K)).filter fun p ↦ (R p.1 p.2).isSome).filter
              (fun p ↦ R p.1 p.2 = some u) =
              (Finset.univ (α := Fin F × Fin K)).filter fun p ↦ R p.1 p.2 = some u := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          intro hpu; simp [hpu]
        rw [hfilt, Finset.sum_congr rfl (g := fun _ ↦ (symFreq R u : ℚ)⁻¹)
          fun p hp ↦ by simp [w, (Finset.mem_filter.mp hp).2],
          Finset.sum_const, nsmul_eq_mul, ← symFreq_def, mul_inv_cancel₀ (ne_of_gt hpos)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hrow_ge : ∀ j : Fin F,
        ((K : ℚ) - (e j : ℚ)) / ((e j : ℚ) + 1) ≤ ∑ k : Fin K, w (j, k) := fun j ↦ by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin K ↦ R j k = none)]
      have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ R j k = none), w (j, k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by simp [w, (Finset.mem_filter.mp hk).2]
      rw [h0, zero_add]
      have hcard_ne : (Finset.univ.filter fun k : Fin K ↦ ¬R j k = none).card = K - e j := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K)))
          fun k : Fin K ↦ R j k = none
        rw [Finset.card_univ, Fintype.card_fin] at h; change e j + _ = K at h; omega
      calc
        ((K : ℚ) - (e j : ℚ)) / ((e j : ℚ) + 1)
            = ((K - e j : ℕ) : ℚ) * ((e j : ℚ) + 1)⁻¹ := by
                rw [Nat.cast_sub (he_le j), div_eq_mul_inv]
        _ = ∑ _k ∈ Finset.univ.filter (fun k : Fin K ↦ ¬R j k = none), ((e j : ℚ) + 1)⁻¹ := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_ne]
        _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ ¬R j k = none), w (j, k) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rcases Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hk).2 with ⟨u, hu⟩
              have hfreq_pos : (0 : ℚ) < (symFreq R u : ℚ) :=
                Nat.cast_pos.mpr (symFreq_pos_iff_mem_usedSymbols.mpr
                  (mem_usedSymbols.mpr ⟨j, k, hu⟩))
              have hfreq_le : (symFreq R u : ℚ) ≤ (e j : ℚ) + 1 := by
                exact_mod_cast symFreq_le_succ_rowEmpty hR hu
              simpa [w, hu] using (inv_le_inv₀ (by positivity) hfreq_pos).mpr hfreq_le
    have hchoose_rat :
        (Nat.choose K (t + 1) : ℚ) = (F : ℚ) * (((K : ℚ) - (t : ℚ)) / ((t : ℚ) + 1)) := by
      have hmul : Nat.choose K (t + 1) * (t + 1) = F * (K - t) := by
        simpa [F] using Nat.choose_succ_right_eq K t
      have hcast : (Nat.choose K (t + 1) : ℚ) * ((t + 1 : ℕ) : ℚ) =
          (F : ℚ) * ((K - t : ℕ) : ℚ) := by exact_mod_cast hmul
      rw [mul_div_assoc', eq_div_iff (by positivity : (t : ℚ) + 1 ≠ 0)]
      simpa [Nat.cast_sub htK] using hcast
    have hrat_bound : (Nat.choose K (t + 1) : ℚ) ≤ (s : ℚ) := by
      calc
        (Nat.choose K (t + 1) : ℚ)
            = ∑ j : Fin F, (((K : ℚ) - (t : ℚ)) / ((t : ℚ) + 1) -
                ((K : ℚ) + 1) / (((t : ℚ) + 1) ^ 2) * ((e j : ℚ) - (t : ℚ))) := by
              rw [hchoose_rat, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_e_rat, mul_zero, sub_zero]
        _ ≤ ∑ j : Fin F, ((K : ℚ) - (e j : ℚ)) / ((e j : ℚ) + 1) :=
              Finset.sum_le_sum fun j _ ↦
                rat_tangent_ineq K t (e j) (Nat.cast_nonneg K) (Nat.cast_nonneg t)
                  (Nat.cast_nonneg (e j))
        _ ≤ ∑ j : Fin F, ∑ k : Fin K, w (j, k) := Finset.sum_le_sum fun j _ ↦ hrow_ge j
        _ = ((usedSymbols R).card : ℚ) := hsum_upper
        _ ≤ (s : ℚ) := by
              exact_mod_cast (by simpa using card_usedSymbols_le R : (usedSymbols R).card ≤ s)
    exact_mod_cast hrat_bound

/-- Division form of `minPackets_choose_largeF`: for `1 ≤ t ≤ K`,
`s(Nat.choose K t, K, Nat.choose (K - 1) (t - 1)) = (Nat.choose K t * (K - t)) / (t + 1)`. -/
theorem minPackets_choose_largeF_div (K t : ℕ) (ht : 1 ≤ t) (htK : t ≤ K) :
    minPackets (Nat.choose K t) K (Nat.choose (K - 1) (t - 1)) (choose_sub_one_le K t ht htK) =
      (Nat.choose K t * (K - t)) / (t + 1) := by
  rw [minPackets_choose_largeF K t ht htK, choose_mul_sub_div_eq K t]

/-- For `1 ≤ t ≤ K`, the transpose of `generalRPDA K t` is an optimal
`PDA(Nat.choose K t, K, Nat.choose (K - 1) (t - 1))`. -/
theorem isOptimalPDA_transpose_generalRPDA (K t : ℕ) (ht : 1 ≤ t) (htK : t ≤ K) :
    IsOptimalPDA (Nat.choose K t) K (Nat.choose (K - 1) (t - 1))
      (choose_sub_one_le K t ht htK) (transposePDA (generalRPDA K t)) := by
  refine IsOptimalPDA.of_le_minPackets (isPDA_transpose_generalRPDA K t ht) ?_
  rw [Fintype.card_fin, minPackets_choose_largeF K t ht htK]

end TheoremLargeF

section LemmaF4To9

private lemma isPDA_ofNatGrid_split {F K Z s : ℕ} {g : Fin F → Fin K → ℕ}
    (hg : ∀ j k, g j k ≤ s)
    (hcol : ∀ k : Fin K, (Finset.univ.filter fun j : Fin F ↦ g j k = 0).card = Z)
    (hrow : ∀ j : Fin F, ∀ k₁ : Fin K, g j k₁ ≠ 0 →
      ∀ k₂ : Fin K, g j k₁ = g j k₂ → k₁ = k₂)
    (hcol_inj : ∀ k : Fin K, ∀ j₁ : Fin F, g j₁ k ≠ 0 →
      ∀ j₂ : Fin F, g j₁ k = g j₂ k → j₁ = j₂)
    (hrect : ∀ j₁ : Fin F, ∀ k₁ : Fin K, g j₁ k₁ ≠ 0 → ∀ j₂ : Fin F, ∀ k₂ : Fin K,
      g j₁ k₁ = g j₂ k₂ → (j₁, k₁) ≠ (j₂, k₂) → g j₁ k₂ = 0 ∧ g j₂ k₁ = 0) :
    IsPDA F K Z (ofNatGrid (s := s) g) :=
  (isPDA_ofNatGrid_iff hg).mpr ⟨hcol, hrow, hcol_inj, hrect⟩

private lemma card_le_of_exists_unique {α β : Type*} (A : Finset α) (B : Finset β)
    (P : α → β → Prop)
    (hex : ∀ a ∈ A, ∃ b ∈ B, P a b)
    (hinj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b ∈ B, P a₁ b → P a₂ b → a₁ = a₂) :
    A.card ≤ B.card := by
  classical
  calc
    A.card = ∑ _a ∈ A, 1 := by simp
    _ ≤ ∑ a ∈ A, (B.filter (P a ·)).card := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          obtain ⟨b, hbB, hab⟩ := hex a ha
          exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbB, hab⟩⟩
    _ = ∑ b ∈ B, (A.filter (P · b)).card := by
          simp_rw [Finset.card_filter]
          exact Finset.sum_comm
    _ ≤ ∑ _b ∈ B, 1 := by
          refine Finset.sum_le_sum fun b hb ↦ Finset.card_le_one.mpr ?_
          intro a₁ ha₁ a₂ ha₂
          exact hinj a₁ (Finset.mem_filter.mp ha₁).1 a₂ (Finset.mem_filter.mp ha₂).1 b hb
            (Finset.mem_filter.mp ha₁).2 (Finset.mem_filter.mp ha₂).2
    _ = B.card := by simp

private lemma sum_symFreq_eq {F K Z : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) (hZ : Z ≤ F) :
    ∑ t ∈ usedSymbols R, symFreq R t = K * (F - Z) := by
  have hmaps : ∀ t ∈ usedSymbols R, symFreq R t ∈ Finset.Icc 1 (Z + 1) := fun t ht ↦
    Finset.mem_Icc.mpr ⟨symFreq_pos_iff_mem_usedSymbols.mpr ht, symFreq_le_succ_empty hR t⟩
  rw [← sum_mul_freqCount_eq hR hZ, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst : ∑ t ∈ (usedSymbols R).filter (fun t ↦ symFreq R t = i), symFreq R t =
      ∑ _t ∈ (usedSymbols R).filter (fun t ↦ symFreq R t = i), i :=
    Finset.sum_congr rfl fun t ht ↦ (Finset.mem_filter.mp ht).2
  rw [hconst, Finset.sum_const, smul_eq_mul, freqCount_def, Nat.mul_comm]

private lemma sum_card_sharedSymbols_eq {F K Z : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) :
    ∑ j : Fin F, ∑ k ∈ (Finset.univ.filter fun k : Fin K ↦ R j k = none),
      (sharedSymbols R j k).card =
      ∑ t ∈ usedSymbols R, symFreq R t * (symFreq R t - 1) := by
  classical
  have hlhs :
      ∑ j : Fin F, ∑ k ∈ (Finset.univ.filter fun k : Fin K ↦ R j k = none),
        (sharedSymbols R j k).card =
      ∑ p : Fin F × Fin K, ∑ t ∈ usedSymbols R, if sharesEmptyCell R p.1 p.2 t then 1 else 0 := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin K))
      (fun k : Fin K ↦ R j k = none)]
    have hzero :
        ∑ k ∈ (Finset.univ.filter fun k : Fin K ↦ ¬R j k = none),
          ∑ t ∈ usedSymbols R, (if sharesEmptyCell R j k t then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun t _ ↦ ?_
      have hne : R j k ≠ none := (Finset.mem_filter.mp hk).2
      simp [sharesEmptyCell_iff, hne]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sharedSymbols_def, Finset.card_filter]
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.card_filter]
  let Pairs : Finset (Fin F × Fin K) := symRows R t ×ˢ symCols R t
  let Occ : Finset (Fin F × Fin K) :=
    (Finset.univ (α := Fin F × Fin K)).filter fun p ↦ R p.1 p.2 = some t
  let Shr : Finset (Fin F × Fin K) :=
    (Finset.univ (α := Fin F × Fin K)).filter fun p ↦ sharesEmptyCell R p.1 p.2 t
  have hsub : Occ ⊆ Pairs := by
    intro p hp
    have hpt : R p.1 p.2 = some t := (Finset.mem_filter.mp hp).2
    exact Finset.mem_product.mpr ⟨mem_symRows.mpr ⟨p.2, hpt⟩, mem_symCols.mpr ⟨p.1, hpt⟩⟩
  have hshreq : Shr = Pairs \ Occ := by
    ext ⟨j, k⟩
    simp only [Shr, Pairs, Occ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_product, mem_symRows, mem_symCols, sharesEmptyCell_iff]
    constructor
    · rintro ⟨hnone, hr, hc⟩
      refine ⟨⟨hr, hc⟩, ?_⟩
      simp [hnone]
    · rintro ⟨⟨⟨k₁, hk₁⟩, ⟨j₁, hj₁⟩⟩, hne_some⟩
      have hne_pair : (j, k₁) ≠ (j₁, k) := by
        intro heq
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact hne_some hk₁
      exact ⟨hR.rect_empty_left hne_pair hk₁ hj₁, ⟨k₁, hk₁⟩, ⟨j₁, hj₁⟩⟩
  change Shr.card = symFreq R t * (symFreq R t - 1)
  rw [hshreq, Finset.card_sdiff_of_subset hsub, Finset.card_product,
    card_symRows_eq_symFreq hR t, card_symCols_eq_symFreq hR t]
  change symFreq R t * symFreq R t - symFreq R t = symFreq R t * (symFreq R t - 1)
  rw [Nat.mul_sub_left_distrib, Nat.mul_one]

private lemma card_sharedSymbols_le_rowFilled {F K : ℕ} {S : Type*} [DecidableEq S]
    (R : Fin F → Fin K → Option S) (j : Fin F) (k : Fin K) :
    (sharedSymbols R j k).card ≤ K - (Finset.univ.filter fun c : Fin K ↦ R j c = none).card := by
  let FilledRow : Finset (Fin K) := Finset.univ.filter fun c : Fin K ↦ (R j c).isSome
  have hcard : FilledRow.card = K - (Finset.univ.filter fun c : Fin K ↦ R j c = none).card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K)))
      fun c : Fin K ↦ R j c = none
    have hnot : (Finset.univ.filter fun c : Fin K ↦ ¬R j c = none) = FilledRow := by
      ext c
      simp [FilledRow, Option.isSome_iff_ne_none]
    rw [hnot, Finset.card_univ, Fintype.card_fin] at h
    omega
  rw [← hcard]
  refine card_le_of_exists_unique (sharedSymbols R j k) FilledRow (fun t c ↦ R j c = some t) ?_ ?_
  · intro t ht
    obtain ⟨_, ⟨c, hc⟩, _⟩ := mem_sharedSymbols.mp ht
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hc]⟩, hc⟩
  · intro t₁ _ t₂ _ c _ h₁ h₂
    exact Option.some.inj (h₁.symm.trans h₂)

private lemma four_sub_mul_le (x : ℕ) (hx : x ≤ 4) : x * (4 - x) ≤ 2 + x := by
  rcases x with _ | _ | _ | _ | _ | _ <;> omega

private lemma four_mul_le_six_add_mul_pred (m : ℕ) (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
    4 * m ≤ 6 + m * (m - 1) := by
  rcases m with _ | _ | _ | _ | _ <;> omega

/-- Explicit optimal `3`-`PDA(5, 4, 3)` array. -/
def fig4Grid5 : Fin 5 → Fin 4 → Option (Fin 3) :=
  ofNatGrid (s := 3) fun j k ↦
    (([[1, 0, 0, 2], [0, 1, 0, 3], [0, 0, 1, 0], [0, 2, 0, 0], [3, 0, 2, 0]] :
      List (List ℕ)).getD j.val []).getD k.val 0

/-- Definitional unfolding of `Papers.arxiv_2311_15178.fig4Grid5`. -/
theorem fig4Grid5_def :
    fig4Grid5 = ofNatGrid (s := 3) (fun j k ↦
      (([[1, 0, 0, 2], [0, 1, 0, 3], [0, 0, 1, 0], [0, 2, 0, 0], [3, 0, 2, 0]] :
        List (List ℕ)).getD j.val []).getD k.val 0) :=
  rfl

/-- `fig4Grid5` is a valid `PDA(5, 4, 3)` over `Fin 3`. -/
theorem isPDA_fig4Grid5 : IsPDA 5 4 3 fig4Grid5 := by
  rw [fig4Grid5_def]
  refine isPDA_ofNatGrid_split (by decide) (by decide) (by decide) (by decide) fun j₁ ↦ ?_
  fin_cases j₁ <;> decide

/-- Explicit optimal `4`-`PDA(6, 4, 3)` array. -/
def fig4Grid6 : Fin 6 → Fin 4 → Option (Fin 4) :=
  ofNatGrid (s := 4) fun j k ↦
    (([[2, 1, 0, 0], [3, 0, 1, 0], [4, 0, 0, 1], [0, 3, 2, 0], [0, 4, 0, 2], [0, 0, 4, 3]] :
      List (List ℕ)).getD j.val []).getD k.val 0

/-- Definitional unfolding of `Papers.arxiv_2311_15178.fig4Grid6`. -/
theorem fig4Grid6_def :
    fig4Grid6 = ofNatGrid (s := 4) (fun j k ↦
      (([[2, 1, 0, 0], [3, 0, 1, 0], [4, 0, 0, 1], [0, 3, 2, 0], [0, 4, 0, 2], [0, 0, 4, 3]] :
        List (List ℕ)).getD j.val []).getD k.val 0) :=
  rfl

/-- `fig4Grid6` is a valid `PDA(6, 4, 3)` over `Fin 4`. -/
theorem isPDA_fig4Grid6 : IsPDA 6 4 3 fig4Grid6 := by
  rw [fig4Grid6_def]
  refine isPDA_ofNatGrid_split (by decide) (by decide) (by decide) (by decide) fun j₁ ↦ ?_
  fin_cases j₁ <;> decide

/-- `fig4Grid6` is an optimal `PDA(6, 4, 3)`. -/
theorem isOptimalPDA_fig4Grid6 : IsOptimalPDA 6 4 3 (by decide) fig4Grid6 :=
  IsOptimalPDA.of_le_minPackets isPDA_fig4Grid6
    (by rw [Fintype.card_fin, minPackets_six_four_three])

/-- Explicit `8`-`PDA(7, 4, 3)` array with an all-filled bottom row. -/
def fig4Grid7 : Fin 7 → Fin 4 → Option (Fin 8) :=
  ofNatGrid (s := 8) fun j k ↦
    (([[1, 0, 0, 3], [0, 1, 0, 2], [0, 0, 1, 4], [2, 3, 0, 0],
       [4, 0, 3, 0], [0, 4, 2, 0], [5, 6, 7, 8]] :
      List (List ℕ)).getD j.val []).getD k.val 0

/-- Definitional unfolding of `Papers.arxiv_2311_15178.fig4Grid7`. -/
theorem fig4Grid7_def :
    fig4Grid7 = ofNatGrid (s := 8) (fun j k ↦
      (([[1, 0, 0, 3], [0, 1, 0, 2], [0, 0, 1, 4], [2, 3, 0, 0],
         [4, 0, 3, 0], [0, 4, 2, 0], [5, 6, 7, 8]] :
        List (List ℕ)).getD j.val []).getD k.val 0) :=
  rfl

/-- `fig4Grid7` is a valid `PDA(7, 4, 3)` over `Fin 8`. -/
theorem isPDA_fig4Grid7 : IsPDA 7 4 3 fig4Grid7 := by
  rw [fig4Grid7_def]
  refine isPDA_ofNatGrid_split (by decide) (by decide) (by decide) (by decide) fun j₁ ↦ ?_
  fin_cases j₁ <;> decide

/-- Explicit optimal `7`-`PDA(7, 4, 3)` array witnessing `s(7, 4, 3) = 7` (strictly improving on
`fig4Grid7`). -/
def pda743OptGrid : Fin 7 → Fin 4 → Option (Fin 7) :=
  ofNatGrid (s := 7) fun j k ↦
    (([[1, 0, 4, 5], [0, 1, 6, 7], [0, 5, 2, 0], [0, 4, 0, 2],
       [6, 0, 0, 3], [7, 0, 3, 0], [2, 3, 0, 0]] :
      List (List ℕ)).getD j.val []).getD k.val 0

/-- Definitional unfolding of `Papers.arxiv_2311_15178.pda743OptGrid`. -/
theorem pda743OptGrid_def :
    pda743OptGrid = ofNatGrid (s := 7) (fun j k ↦
      (([[1, 0, 4, 5], [0, 1, 6, 7], [0, 5, 2, 0], [0, 4, 0, 2],
         [6, 0, 0, 3], [7, 0, 3, 0], [2, 3, 0, 0]] :
        List (List ℕ)).getD j.val []).getD k.val 0) :=
  rfl

/-- `pda743OptGrid` is a valid `PDA(7, 4, 3)` over `Fin 7`. -/
theorem isPDA_pda743OptGrid : IsPDA 7 4 3 pda743OptGrid := by
  rw [pda743OptGrid_def]
  refine isPDA_ofNatGrid_split (by decide) (by decide) (by decide) (by decide) fun j₁ ↦ ?_
  fin_cases j₁ <;> decide

/-- Explicit optimal `10`-`PDA(8, 4, 3)` array. -/
def fig4Grid8 : Fin 8 → Fin 4 → Option (Fin 10) :=
  ofNatGrid (s := 10) fun j k ↦
    (([[1, 0, 0, 5], [0, 1, 0, 6], [0, 0, 1, 7], [3, 2, 0, 8],
       [4, 0, 2, 9], [0, 4, 3, 0], [7, 5, 6, 0], [10, 9, 8, 0]] :
      List (List ℕ)).getD j.val []).getD k.val 0

/-- Definitional unfolding of `Papers.arxiv_2311_15178.fig4Grid8`. -/
theorem fig4Grid8_def :
    fig4Grid8 = ofNatGrid (s := 10) (fun j k ↦
      (([[1, 0, 0, 5], [0, 1, 0, 6], [0, 0, 1, 7], [3, 2, 0, 8],
         [4, 0, 2, 9], [0, 4, 3, 0], [7, 5, 6, 0], [10, 9, 8, 0]] :
        List (List ℕ)).getD j.val []).getD k.val 0) :=
  rfl

/-- `fig4Grid8` is a valid `PDA(8, 4, 3)` over `Fin 10`. -/
theorem isPDA_fig4Grid8 : IsPDA 8 4 3 fig4Grid8 := by
  rw [fig4Grid8_def]
  refine isPDA_ofNatGrid_split (by decide) (by decide) (by decide) (by decide) fun j₁ ↦ ?_
  fin_cases j₁ <;> decide

/-- Explicit optimal `12`-`PDA(9, 4, 3)` array with an all-empty bottom row. -/
def fig4Grid9 : Fin 9 → Fin 4 → Option (Fin 12) :=
  ofNatGrid (s := 12) fun j k ↦
    (([[1, 2, 3, 0], [0, 4, 5, 1], [4, 0, 6, 2], [5, 6, 0, 3], [7, 8, 9, 0],
       [0, 10, 11, 7], [11, 12, 0, 9], [10, 0, 12, 8], [0, 0, 0, 0]] :
      List (List ℕ)).getD j.val []).getD k.val 0

/-- Definitional unfolding of `Papers.arxiv_2311_15178.fig4Grid9`. -/
theorem fig4Grid9_def :
    fig4Grid9 = ofNatGrid (s := 12) (fun j k ↦
      (([[1, 2, 3, 0], [0, 4, 5, 1], [4, 0, 6, 2], [5, 6, 0, 3], [7, 8, 9, 0],
         [0, 10, 11, 7], [11, 12, 0, 9], [10, 0, 12, 8], [0, 0, 0, 0]] :
        List (List ℕ)).getD j.val []).getD k.val 0) :=
  rfl

/-- `fig4Grid9` is a valid `PDA(9, 4, 3)` over `Fin 12`. -/
theorem isPDA_fig4Grid9 : IsPDA 9 4 3 fig4Grid9 := by
  rw [fig4Grid9_def]
  refine isPDA_ofNatGrid_split (by decide) (by decide) (by decide) (by decide) fun j₁ ↦ ?_
  fin_cases j₁ <;> decide

/-- The first `8` rows of `fig4Grid9` (deleting its all-empty last row), forming a
`12`-`PDA(8, 4, 2)`. -/
def fig4Grid9Sub8 : Fin 8 → Fin 4 → Option (Fin 12) :=
  subRows (Fin.castLEEmb (by decide : 8 ≤ 9)) fig4Grid9

/-- Definitional unfolding of `Papers.arxiv_2311_15178.fig4Grid9Sub8`. -/
theorem fig4Grid9Sub8_def :
    fig4Grid9Sub8 = subRows (Fin.castLEEmb (by decide : 8 ≤ 9)) fig4Grid9 :=
  rfl

/-- Deleting the all-empty bottom row of `fig4Grid9` produces a valid `12`-`PDA(8, 4, 2)`. -/
theorem isPDA_fig4Grid9Sub8 : IsPDA 8 4 2 fig4Grid9Sub8 := by
  rw [fig4Grid9Sub8_def, fig4Grid9_def]
  refine isPDA_ofNatGrid_split (by decide) (by decide) (by decide) (by decide) fun j₁ ↦ ?_
  fin_cases j₁ <;> decide

/-- Exact value `s(4, 4, 3) = 1`. -/
theorem minPackets_four_four_three : minPackets 4 4 3 (by decide) = 1 := by
  simpa using minPackets_sub_one 4 4 (by decide)

/-- Exact value `s(5, 4, 3) = 3`. -/
theorem minPackets_five_four_three : minPackets 5 4 3 (by decide) = 3 := by
  apply le_antisymm
  · simpa using minPackets_le_of_isPDA (by decide) isPDA_fig4Grid5
  · refine le_minPackets (by decide) fun s ⟨R, hR⟩ ↦ ?_
    by_cases h4 : ∃ t : Fin s, symFreq R t = 4
    · have hge := card_ge_of_symFreq_eq_succ hR h4
      have hle : (usedSymbols R).card ≤ s := by simpa using card_usedSymbols_le R
      omega
    · push Not at h4
      have hsum : 8 ≤ 3 * (usedSymbols R).card := by
        calc
          8 = 4 * (5 - 3) := by decide
          _ = ∑ t ∈ usedSymbols R, symFreq R t := (sum_symFreq_eq hR (by decide)).symm
          _ ≤ ∑ _t ∈ usedSymbols R, 3 := Finset.sum_le_sum fun t _ ↦ by
                have := symFreq_le_succ_empty hR t
                have := h4 t
                omega
          _ = 3 * (usedSymbols R).card := by simp [Nat.mul_comm]
      have hle : (usedSymbols R).card ≤ s := by simpa using card_usedSymbols_le R
      omega

/-- `fig4Grid5` is an optimal `PDA(5, 4, 3)`. -/
theorem isOptimalPDA_fig4Grid5 : IsOptimalPDA 5 4 3 (by decide) fig4Grid5 :=
  IsOptimalPDA.of_le_minPackets isPDA_fig4Grid5
    (by rw [Fintype.card_fin, minPackets_five_four_three])

/-- Exact value `s(7, 4, 3) = 7`. -/
theorem minPackets_seven_four_three : minPackets 7 4 3 (by decide) = 7 := by
  apply le_antisymm
  · simpa using minPackets_le_of_isPDA (by decide) isPDA_pda743OptGrid
  · refine le_minPackets (by decide) fun s ⟨R, hR⟩ ↦ ?_
    by_cases h4 : ∃ t : Fin s, symFreq R t = 4
    · have hge := card_ge_of_symFreq_eq_succ hR h4
      have hle : (usedSymbols R).card ≤ s := by simpa using card_usedSymbols_le R
      omega
    · push Not at h4
      let e : Fin 7 → ℕ := fun j ↦ (Finset.univ.filter fun k : Fin 4 ↦ R j k = none).card
      have he_le : ∀ j : Fin 7, e j ≤ 4 := fun j ↦ by
        simpa [e] using Finset.card_le_univ (Finset.univ.filter fun k : Fin 4 ↦ R j k = none)
      have hshare_ub : ∑ t ∈ usedSymbols R, symFreq R t * (symFreq R t - 1) ≤ 26 := by
        calc
          ∑ t ∈ usedSymbols R, symFreq R t * (symFreq R t - 1)
              = ∑ j : Fin 7, ∑ k ∈ (Finset.univ.filter fun k : Fin 4 ↦ R j k = none),
                  (sharedSymbols R j k).card := (sum_card_sharedSymbols_eq hR).symm
          _ ≤ ∑ j : Fin 7, ∑ _k ∈ (Finset.univ.filter fun k : Fin 4 ↦ R j k = none), (4 - e j) :=
                Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
                  card_sharedSymbols_le_rowFilled R j k
          _ = ∑ j : Fin 7, e j * (4 - e j) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ j : Fin 7, (2 + e j) :=
                Finset.sum_le_sum fun j _ ↦ four_sub_mul_le (e j) (he_le j)
          _ = 14 + ∑ j : Fin 7, e j := by rw [Finset.sum_add_distrib]; simp
          _ = 26 := by rw [sum_rowEmpty_eq hR]
      have hlin :
          4 * ∑ t ∈ usedSymbols R, symFreq R t ≤
            6 * (usedSymbols R).card + ∑ t ∈ usedSymbols R, symFreq R t * (symFreq R t - 1) := by
        calc
          4 * ∑ t ∈ usedSymbols R, symFreq R t
              = ∑ t ∈ usedSymbols R, 4 * symFreq R t := Finset.mul_sum _ _ _
          _ ≤ ∑ t ∈ usedSymbols R, (6 + symFreq R t * (symFreq R t - 1)) := by
                refine Finset.sum_le_sum fun t ht ↦ ?_
                have hpos : 1 ≤ symFreq R t := symFreq_pos_iff_mem_usedSymbols.mpr ht
                have hlt : symFreq R t ≤ 3 := by
                  have := symFreq_le_succ_empty hR t
                  have := h4 t
                  omega
                exact four_mul_le_six_add_mul_pred _ hpos hlt
          _ = 6 * (usedSymbols R).card + ∑ t ∈ usedSymbols R, symFreq R t * (symFreq R t - 1) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      have hsum : ∑ t ∈ usedSymbols R, symFreq R t = 16 := sum_symFreq_eq hR (by decide)
      have hle : (usedSymbols R).card ≤ s := by simpa using card_usedSymbols_le R
      omega

/-- `pda743OptGrid` is an optimal `PDA(7, 4, 3)`. -/
theorem isOptimalPDA_pda743OptGrid : IsOptimalPDA 7 4 3 (by decide) pda743OptGrid :=
  IsOptimalPDA.of_le_minPackets isPDA_pda743OptGrid
    (by rw [Fintype.card_fin, minPackets_seven_four_three])

/-- The minimum delivery packet count `s(7, 4, 3)` differs from `8`. -/
theorem minPackets_seven_four_three_ne_eight : minPackets 7 4 3 (by decide) ≠ 8 := by
  rw [minPackets_seven_four_three]
  decide

/-- If a `PDA(F, 4, 3)` contains at least two distinct symbols of frequency `3`, then at least
`4 * F - 21` distinct symbols appear in the array. -/
theorem card_ge_of_two_freqThree_four_three {F : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin 4 → Option S} (hR : IsPDA F 4 3 R) (h3 : 2 ≤ freqCount R 3) :
    4 * F - 21 ≤ (usedSymbols R).card := by
  classical
  have h1lt : 1 < ((usedSymbols R).filter fun t ↦ symFreq R t = 3).card := by
    rw [← freqCount_def]; omega
  obtain ⟨t₁, ht₁_mem, t₂, ht₂_mem, hne_t⟩ := Finset.one_lt_card.mp h1lt
  have ht₁_used : t₁ ∈ usedSymbols R := (Finset.mem_filter.mp ht₁_mem).1
  have ht₁_freq : symFreq R t₁ = 3 := (Finset.mem_filter.mp ht₁_mem).2
  have ht₂_used : t₂ ∈ usedSymbols R := (Finset.mem_filter.mp ht₂_mem).1
  have ht₂_freq : symFreq R t₂ = 3 := (Finset.mem_filter.mp ht₂_mem).2
  let R₁ := symRows R t₁; let R₂ := symRows R t₂
  let C₁ := symCols R t₁; let C₂ := symCols R t₂
  have hR₁_card : R₁.card = 3 := (card_symRows_eq_symFreq hR t₁).trans ht₁_freq
  have hR₂_card : R₂.card = 3 := (card_symRows_eq_symFreq hR t₂).trans ht₂_freq
  have hC₁_card : C₁.card = 3 := (card_symCols_eq_symFreq hR t₁).trans ht₁_freq
  have hC₂_card : C₂.card = 3 := (card_symCols_eq_symFreq hR t₂).trans ht₂_freq
  have hcol_emp_inter : ∀ {t : S} {k : Fin 4}, symFreq R t = 3 → k ∈ symCols R t →
      (emptyRows R k ∩ symRows R t).card = 2 := by
    intro t k hft hk
    obtain ⟨j₀, hj₀⟩ := mem_symCols.mp hk
    have heq : emptyRows R k ∩ symRows R t = (symRows R t).erase j₀ := by
      ext j
      simp only [Finset.mem_inter, mem_emptyRows, Finset.mem_erase]
      refine ⟨fun ⟨hn, hs⟩ ↦ ⟨fun h ↦ (by subst h; rw [hn] at hj₀; cases hj₀), hs⟩,
        fun ⟨hne_j, hs⟩ ↦ ?_⟩
      obtain ⟨k', hk'⟩ := mem_symRows.mp hs
      exact ⟨hR.rect_empty_left (fun h ↦ hne_j (Prod.mk.inj h).1) hk' hj₀, hs⟩
    rw [heq, Finset.card_erase_of_mem (mem_symRows.mpr ⟨k, hj₀⟩), card_symRows_eq_symFreq hR t, hft]
  have hrow_inter_col : ∀ r ∈ R₁ ∩ R₂, ∃ k₁ ∈ C₁ \ C₂, R r k₁ = some t₁ := by
    intro r hr
    obtain ⟨k₁, hk₁⟩ := mem_symRows.mp (Finset.mem_inter.mp hr).1
    obtain ⟨k₂, hk₂⟩ := mem_symRows.mp (Finset.mem_inter.mp hr).2
    have hk_ne : k₁ ≠ k₂ := fun h ↦ hne_t (Option.some.inj ((h ▸ hk₁).symm.trans hk₂))
    have hk₁_not : k₁ ∉ C₂ := fun hk₁C₂ ↦ by
      obtain ⟨r₂, hr₂k₁⟩ := mem_symCols.mp hk₁C₂
      have hnone := hR.rect_empty_left (fun h ↦ hk_ne (Prod.mk.inj h).2.symm) hk₂ hr₂k₁
      rw [hk₁] at hnone; cases hnone
    exact ⟨k₁, Finset.mem_sdiff.mpr ⟨mem_symCols.mpr ⟨r, hk₁⟩, hk₁_not⟩, hk₁⟩
  have hC_ne : C₁ ≠ C₂ := by
    intro heq
    have hR_disj : Disjoint R₁ R₂ := by
      rw [Finset.disjoint_iff_inter_eq_empty, Finset.eq_empty_iff_forall_notMem]
      intro r hr
      obtain ⟨k₁, hk₁, _⟩ := hrow_inter_col r hr
      rw [heq, Finset.sdiff_self] at hk₁
      exact Finset.notMem_empty k₁ hk₁
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < C₁.card)
    have ha₂ : a ∈ C₂ := heq ▸ ha
    have hcard_le := Finset.card_le_card
      (Finset.union_subset (Finset.inter_subset_left (s₁ := emptyRows R a) (s₂ := R₁))
        (Finset.inter_subset_left (s₁ := emptyRows R a) (s₂ := R₂)))
    rw [Finset.card_union_of_disjoint
      (hR_disj.mono Finset.inter_subset_right Finset.inter_subset_right),
      hcol_emp_inter ht₁_freq ha, hcol_emp_inter ht₂_freq ha₂, hR.card_emptyRows a] at hcard_le
    omega
  have hC_inter_card : (C₁ ∩ C₂).card = 2 := by
    have hcu := Finset.card_union_add_card_inter C₁ C₂
    have hle : (C₁ ∪ C₂).card ≤ 4 := by simpa using Finset.card_le_univ (C₁ ∪ C₂)
    have hlt : (C₁ ∩ C₂).card < 3 := by
      by_contra hge
      exact hC_ne ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))
    omega
  have hC_union_univ : C₁ ∪ C₂ = Finset.univ := by
    apply Finset.eq_univ_of_card
    have := Finset.card_union_add_card_inter C₁ C₂
    simp only [Fintype.card_fin]; omega
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp (by
    have := Finset.card_sdiff_add_card_inter C₁ C₂; omega : (C₁ \ C₂).card = 1)
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp (by
    have := Finset.card_sdiff_add_card_inter C₂ C₁; rw [Finset.inter_comm] at this; omega
    : (C₂ \ C₁).card = 1)
  have hc_mem : c ∈ C₁ \ C₂ := hc_eq ▸ Finset.mem_singleton_self c
  have hd_mem : d ∈ C₂ \ C₁ := hd_eq ▸ Finset.mem_singleton_self d
  have hcd_ne : c ≠ d := fun h ↦
    (Finset.mem_sdiff.mp hc_mem).2 (h ▸ (Finset.mem_sdiff.mp hd_mem).1)
  have hcol_cases : ∀ k : Fin 4, k ∈ C₁ ∩ C₂ ∨ k = c ∨ k = d := fun k ↦ by
    rcases Finset.mem_union.mp (hC_union_univ ▸ Finset.mem_univ k) with hk₁ | hk₂
    · by_cases hk₂ : k ∈ C₂
      · exact Or.inl (Finset.mem_inter.mpr ⟨hk₁, hk₂⟩)
      · exact Or.inr (Or.inl (Finset.mem_singleton.mp (hc_eq ▸ Finset.mem_sdiff.mpr ⟨hk₁, hk₂⟩)))
    · by_cases hk₁ : k ∈ C₁
      · exact Or.inl (Finset.mem_inter.mpr ⟨hk₁, hk₂⟩)
      · exact Or.inr (Or.inr (Finset.mem_singleton.mp (hd_eq ▸ Finset.mem_sdiff.mpr ⟨hk₂, hk₁⟩)))
  have hR_inter_le : (R₁ ∩ R₂).card ≤ 1 := Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦ by
    obtain ⟨k₁, hk₁, h1⟩ := hrow_inter_col r₁ hr₁
    obtain ⟨k₂, hk₂, h2⟩ := hrow_inter_col r₂ hr₂
    rw [hc_eq, Finset.mem_singleton] at hk₁ hk₂; subst hk₁ hk₂
    exact hR.col_inj h1 h2
  have hcol_inter_sub : ∀ a ∈ C₁ ∩ C₂, emptyRows R a ⊆ R₁ ∪ R₂ ∧ (R₁ ∩ R₂).card = 1 := by
    intro a ha
    let E₁ := emptyRows R a ∩ R₁; let E₂ := emptyRows R a ∩ R₂
    have hE₁ : E₁.card = 2 := hcol_emp_inter ht₁_freq (Finset.mem_inter.mp ha).1
    have hE₂ : E₂.card = 2 := hcol_emp_inter ht₂_freq (Finset.mem_inter.mp ha).2
    have hsub_u : E₁ ∪ E₂ ⊆ emptyRows R a :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hsub_i : E₁ ∩ E₂ ⊆ R₁ ∩ R₂ := fun r hr ↦
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hr).1).2,
        (Finset.mem_inter.mp (Finset.mem_inter.mp hr).2).2⟩
    have hcu := Finset.card_union_add_card_inter E₁ E₂
    have hle_u : (E₁ ∪ E₂).card ≤ 3 := (Finset.card_le_card hsub_u).trans (hR.card_emptyRows a).le
    have hle_i : (E₁ ∩ E₂).card ≤ (R₁ ∩ R₂).card := Finset.card_le_card hsub_i
    have hEq_u : E₁ ∪ E₂ = emptyRows R a :=
      Finset.eq_of_subset_of_card_le hsub_u (by rw [hR.card_emptyRows a]; omega)
    exact ⟨hEq_u ▸ Finset.union_subset_union Finset.inter_subset_right Finset.inter_subset_right,
      by omega⟩
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < (C₁ ∩ C₂).card)
  have hR_union_card : (R₁ ∪ R₂).card = 5 := by
    have := (hcol_inter_sub a₀ ha₀).2; have := Finset.card_union_add_card_inter R₁ R₂; omega
  have hout_le : ∀ {t : S} {k : Fin 4}, symFreq R t = 3 → k ∈ symCols R t →
      symRows R t ⊆ R₁ ∪ R₂ → (emptyRows R k \ (R₁ ∪ R₂)).card ≤ 1 := by
    intro t k hft hk hsubR
    have hsub : emptyRows R k \ (R₁ ∪ R₂) ⊆ emptyRows R k \ (emptyRows R k ∩ symRows R t) :=
      fun r hr ↦ Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hr).1,
        fun hi ↦ (Finset.mem_sdiff.mp hr).2 (hsubR (Finset.mem_inter.mp hi).2)⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hR.card_emptyRows k,
      hcol_emp_inter hft hk] at hle
    exact hle
  have hc_out_le : (emptyRows R c \ (R₁ ∪ R₂)).card ≤ 1 :=
    hout_le ht₁_freq (Finset.mem_sdiff.mp hc_mem).1 Finset.subset_union_left
  have hd_out_le : (emptyRows R d \ (R₁ ∪ R₂)).card ≤ 1 :=
    hout_le ht₂_freq (Finset.mem_sdiff.mp hd_mem).1 Finset.subset_union_right
  let Rrest : Finset (Fin F) := Finset.univ \ (R₁ ∪ R₂)
  have hRrest_card : Rrest.card = F - 5 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hR_union_card]
  let FilledRest : Finset (Fin F × Fin 4) :=
    (Rrest ×ˢ Finset.univ).filter fun p ↦ (R p.1 p.2).isSome
  let EmptyRest : Finset (Fin F × Fin 4) :=
    (Rrest ×ˢ Finset.univ).filter fun p ↦ ¬(R p.1 p.2).isSome
  have hsplit_rest : FilledRest.card + EmptyRest.card = 4 * (F - 5) := by
    have h := Finset.card_filter_add_card_filter_not (s := Rrest ×ˢ (Finset.univ : Finset (Fin 4)))
      fun p : Fin F × Fin 4 ↦ (R p.1 p.2).isSome
    rw [Finset.card_product, hRrest_card, Finset.card_univ, Fintype.card_fin, Nat.mul_comm] at h
    exact h
  have hEmptyRest_le : EmptyRest.card ≤ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := (Finset.univ : Finset (Fin 4)))
      (fun _ _ ↦ Finset.mem_univ _)]
    have hcol_card : ∀ k : Fin 4,
        (EmptyRest.filter fun p ↦ p.2 = k).card = (emptyRows R k \ (R₁ ∪ R₂)).card := fun k ↦ by
      have hmap : EmptyRest.filter (fun p ↦ p.2 = k) =
          (emptyRows R k \ (R₁ ∪ R₂)).map ⟨fun r ↦ (r, k), fun _ _ h ↦ congrArg Prod.fst h⟩ := by
        ext ⟨r, k'⟩
        rw [Finset.mem_map]
        simp only [EmptyRest, Rrest, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
          Finset.mem_univ, true_and, and_true, mem_emptyRows, Option.not_isSome_iff_eq_none]
        exact ⟨fun ⟨⟨hnot, hn⟩, hk⟩ ↦ hk ▸ ⟨r, ⟨hn, hnot⟩, rfl⟩, fun ⟨_, ⟨hn, hnot⟩, heq⟩ ↦ by
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨⟨hnot, hn⟩, rfl⟩⟩
      rw [hmap, Finset.card_map]
    have hpart : (Finset.univ : Finset (Fin 4)) = (C₁ ∩ C₂) ∪ {c, d} := by
      ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        true_iff]; exact hcol_cases k
    have hdisj : Disjoint (C₁ ∩ C₂) ({c, d} : Finset (Fin 4)) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        rcases Finset.mem_insert.mp h2 with rfl | hkd
        · exact (Finset.mem_sdiff.mp hc_mem).2 (Finset.mem_inter.mp h1).2
        · exact (Finset.mem_sdiff.mp hd_mem).2
            (Finset.mem_singleton.mp hkd ▸ (Finset.mem_inter.mp h1).1)
    rw [Finset.sum_congr rfl fun k _ ↦ hcol_card k, hpart, Finset.sum_union hdisj,
      Finset.sum_pair hcd_ne, Finset.sum_eq_zero fun a ha ↦ Finset.card_eq_zero.mpr
        (Finset.sdiff_eq_empty_iff_subset.mpr (hcol_inter_sub a ha).1), zero_add]
    omega
  have hr_not_of : ∀ {p : Fin F × Fin 4}, p ∈ FilledRest → p.1 ∉ R₁ ∪ R₂ := fun hp ↦
    (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
  let Bad : Finset (Fin F × Fin 4) := FilledRest.filter fun p ↦ p.2 = d ∧ R p.1 c = none
  have hBad_sub : Bad ⊆ FilledRest := Finset.filter_subset _ _
  have hBad_le : Bad.card ≤ 1 := by
    refine (card_le_of_exists_unique Bad (emptyRows R c \ (R₁ ∪ R₂)) (fun p r ↦ p.1 = r)
      ?_ ?_).trans hc_out_le
    · rintro ⟨r, k⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hpF, _, hrc⟩
      exact ⟨r, Finset.mem_sdiff.mpr ⟨mem_emptyRows.mpr hrc, hr_not_of hpF⟩, rfl⟩
    · rintro ⟨r₁, k₁⟩ hp₁ ⟨r₂, k₂⟩ hp₂ _ _ hr₁ hr₂
      exact Prod.ext (hr₁.trans hr₂.symm)
        ((Finset.mem_filter.mp hp₁).2.1.trans (Finset.mem_filter.mp hp₂).2.1.symm)
  let Good : Finset (Fin F × Fin 4) := FilledRest \ Bad
  have hGood_card : Good.card + Bad.card = FilledRest.card := by
    have := Finset.card_le_card hBad_sub
    have hs := Finset.card_sdiff_of_subset hBad_sub
    change Good.card = FilledRest.card - Bad.card at hs; omega
  have hGood_le : Good.card ≤ ((usedSymbols R) \ {t₁, t₂}).card := by
    refine card_le_of_exists_unique Good ((usedSymbols R) \ {t₁, t₂})
      (fun p u ↦ R p.1 p.2 = some u) ?_ ?_
    · rintro ⟨r, k⟩ hp
      have hpF := (Finset.mem_sdiff.mp hp).1
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hpF).2 with ⟨u, hu⟩
      have hu_not : u ∉ ({t₁, t₂} : Finset S) := fun hmem ↦ by
        rcases Finset.mem_insert.mp hmem with rfl | hu2
        · exact hr_not_of hpF (Finset.mem_union_left R₂ (mem_symRows.mpr ⟨k, hu⟩))
        · rw [Finset.mem_singleton] at hu2; subst hu2
          exact hr_not_of hpF (Finset.mem_union_right R₁ (mem_symRows.mpr ⟨k, hu⟩))
      exact ⟨u, Finset.mem_sdiff.mpr ⟨mem_usedSymbols.mpr ⟨r, k, hu⟩, hu_not⟩, hu⟩
    · rintro ⟨r₁, k₁⟩ hp₁ ⟨r₂, k₂⟩ hp₂ u _ h1 h2
      by_contra hne_p
      obtain ⟨_, hk_ne⟩ := hR.ne_of_eq_some hne_p h1 h2
      obtain ⟨h12_none, h21_none⟩ := hR.rect_empty hne_p h1 h2
      have hp₁F := (Finset.mem_sdiff.mp hp₁).1; have hp₂F := (Finset.mem_sdiff.mp hp₂).1
      have hcd_mem : ∀ {r : Fin F} {k : Fin 4}, r ∉ R₁ ∪ R₂ → R r k = none → k = c ∨ k = d :=
        fun hr_not hn ↦ (hcol_cases _).resolve_left fun hkI ↦
          hr_not ((hcol_inter_sub _ hkI).1 (mem_emptyRows.mpr hn))
      rcases hcd_mem (hr_not_of hp₁F) h12_none with rfl | rfl
      · rcases hcd_mem (hr_not_of hp₂F) h21_none with rfl | rfl
        · exact hk_ne rfl
        · exact (Finset.mem_sdiff.mp hp₁).2 (Finset.mem_filter.mpr ⟨hp₁F, rfl, h12_none⟩)
      · rcases hcd_mem (hr_not_of hp₂F) h21_none with rfl | rfl
        · exact (Finset.mem_sdiff.mp hp₂).2 (Finset.mem_filter.mpr ⟨hp₂F, rfl, h21_none⟩)
        · exact hk_ne rfl
  have hsub_pair : ({t₁, t₂} : Finset S) ⊆ usedSymbols R := fun u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | hu2
    · exact ht₁_used
    · exact Finset.mem_singleton.mp hu2 ▸ ht₂_used
  have hcard_ge2 : 2 ≤ (usedSymbols R).card := by
    simpa [Finset.card_pair hne_t] using Finset.card_le_card hsub_pair
  rw [Finset.card_sdiff_of_subset hsub_pair, Finset.card_pair hne_t] at hGood_le
  omega

private lemma card_ge_of_no_four_le_one_three {F : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin 4 → Option S} (hR : IsPDA F 4 3 R) (h3F : 3 ≤ F)
    (h4 : ¬∃ t : S, symFreq R t = 4) (h3 : freqCount R 3 ≤ 1) :
    4 * (F - 3) ≤ 2 * (usedSymbols R).card + 1 := by
  push Not at h4
  have hsum : ∑ i ∈ Finset.Icc 1 4, i * freqCount R i = 4 * (F - 3) :=
    sum_mul_freqCount_eq hR h3F
  have hcard : ∑ i ∈ Finset.Icc 1 4, freqCount R i = (usedSymbols R).card :=
    sum_freqCount_eq_card hR
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have hfc4 : freqCount R 4 = 0 := by
    rw [freqCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _
    exact h4 t
  rw [hIcc] at hsum hcard
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.sum_singleton, hfc4, one_mul, mul_zero, add_zero] at hsum hcard
  omega

private lemma card_ge_of_four_three {F : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin 4 → Option S} (hR : IsPDA F 4 3 R) (hF : 8 ≤ F) :
    2 * F - 6 ≤ (usedSymbols R).card := by
  by_cases h4 : ∃ t : S, symFreq R t = 4
  · have := card_ge_of_symFreq_eq_succ hR h4; omega
  · by_cases h3 : 2 ≤ freqCount R 3
    · have := card_ge_of_two_freqThree_four_three hR h3; omega
    · have := card_ge_of_no_four_le_one_three hR (by omega) h4 (by omega); omega

/-- Exact value `s(8, 4, 3) = 10`. -/
theorem minPackets_eight_four_three : minPackets 8 4 3 (by decide) = 10 := by
  apply le_antisymm
  · simpa using minPackets_le_of_isPDA (by decide) isPDA_fig4Grid8
  · refine le_minPackets (by decide) fun s ⟨R, hR⟩ ↦ ?_
    exact (card_ge_of_four_three hR (by decide)).trans (by simpa using card_usedSymbols_le R)

/-- `fig4Grid8` is an optimal `PDA(8, 4, 3)`. -/
theorem isOptimalPDA_fig4Grid8 : IsOptimalPDA 8 4 3 (by decide) fig4Grid8 :=
  IsOptimalPDA.of_le_minPackets isPDA_fig4Grid8
    (by rw [Fintype.card_fin, minPackets_eight_four_three])

/-- Exact value `s(9, 4, 3) = 12`. -/
theorem minPackets_nine_four_three : minPackets 9 4 3 (by decide) = 12 := by
  apply le_antisymm
  · simpa using minPackets_le_of_isPDA (by decide) isPDA_fig4Grid9
  · refine le_minPackets (by decide) fun s ⟨R, hR⟩ ↦ ?_
    exact (card_ge_of_four_three hR (by decide)).trans (by simpa using card_usedSymbols_le R)

/-- `fig4Grid9` is an optimal `PDA(9, 4, 3)`. -/
theorem isOptimalPDA_fig4Grid9 : IsOptimalPDA 9 4 3 (by decide) fig4Grid9 :=
  IsOptimalPDA.of_le_minPackets isPDA_fig4Grid9
    (by rw [Fintype.card_fin, minPackets_nine_four_three])

end LemmaF4To9

section LemmaF10To12AndTheorem

/-- Explicit optimal `14`-`PDA(10, 4, 3)` array. -/
def fig5Grid10 : Fin 10 → Fin 4 → Option (Fin 14) :=
  ofNatGrid (s := 14) fun j k ↦
    (([[1, 0, 2, 4], [0, 1, 3, 5], [3, 2, 0, 6], [5, 4, 6, 0], [8, 7, 0, 12],
       [9, 0, 7, 10], [0, 9, 8, 11], [11, 10, 12, 0], [0, 14, 0, 13], [14, 0, 13, 0]] :
      List (List ℕ)).getD j.val []).getD k.val 0

/-- Definitional unfolding of `Papers.arxiv_2311_15178.fig5Grid10`. -/
theorem fig5Grid10_def :
    fig5Grid10 = ofNatGrid (s := 14) (fun j k ↦
      (([[1, 0, 2, 4], [0, 1, 3, 5], [3, 2, 0, 6], [5, 4, 6, 0], [8, 7, 0, 12],
         [9, 0, 7, 10], [0, 9, 8, 11], [11, 10, 12, 0], [0, 14, 0, 13], [14, 0, 13, 0]] :
        List (List ℕ)).getD j.val []).getD k.val 0) :=
  rfl

/-- `fig5Grid10` is a valid `PDA(10, 4, 3)` over `Fin 14`. -/
theorem isPDA_fig5Grid10 : IsPDA 10 4 3 fig5Grid10 := by
  rw [fig5Grid10_def]
  refine isPDA_ofNatGrid_split (by decide) (by decide) (by decide) (by decide) fun j₁ ↦ ?_
  fin_cases j₁ <;> decide

/-- Explicit optimal `17`-`PDA(11, 4, 3)` array extending the top `8` rows of `fig5Grid10` with a
`3 × 4` bottom block. -/
def fig5Grid11 : Fin 11 → Fin 4 → Option (Fin 17) :=
  ofNatGrid (s := 17) fun j k ↦
    (([[1, 0, 2, 4], [0, 1, 3, 5], [3, 2, 0, 6], [5, 4, 6, 0], [8, 7, 0, 12],
       [9, 0, 7, 10], [0, 9, 8, 11], [11, 10, 12, 0], [13, 14, 0, 16], [15, 0, 14, 17],
       [0, 15, 13, 0]] :
      List (List ℕ)).getD j.val []).getD k.val 0

/-- Definitional unfolding of `Papers.arxiv_2311_15178.fig5Grid11`. -/
theorem fig5Grid11_def :
    fig5Grid11 = ofNatGrid (s := 17) (fun j k ↦
      (([[1, 0, 2, 4], [0, 1, 3, 5], [3, 2, 0, 6], [5, 4, 6, 0], [8, 7, 0, 12],
         [9, 0, 7, 10], [0, 9, 8, 11], [11, 10, 12, 0], [13, 14, 0, 16], [15, 0, 14, 17],
         [0, 15, 13, 0]] :
        List (List ℕ)).getD j.val []).getD k.val 0) :=
  rfl

/-- `fig5Grid11` is a valid `PDA(11, 4, 3)` over `Fin 17`. -/
theorem isPDA_fig5Grid11 : IsPDA 11 4 3 fig5Grid11 := by
  rw [fig5Grid11_def]
  refine isPDA_ofNatGrid_split (by decide) (by decide) (by decide) (by decide) fun j₁ ↦ ?_
  fin_cases j₁ <;> decide

/-- Explicit optimal `18`-`PDA(12, 4, 3)` array extending the top `8` rows of `fig5Grid10` with a
`4 × 4` bottom block. -/
def fig5Grid12 : Fin 12 → Fin 4 → Option (Fin 18) :=
  ofNatGrid (s := 18) fun j k ↦
    (([[1, 0, 2, 4], [0, 1, 3, 5], [3, 2, 0, 6], [5, 4, 6, 0], [8, 7, 0, 12],
       [9, 0, 7, 10], [0, 9, 8, 11], [11, 10, 12, 0], [13, 14, 16, 0], [17, 15, 0, 16],
       [18, 0, 15, 14], [0, 18, 17, 13]] :
      List (List ℕ)).getD j.val []).getD k.val 0

/-- Definitional unfolding of `Papers.arxiv_2311_15178.fig5Grid12`. -/
theorem fig5Grid12_def :
    fig5Grid12 = ofNatGrid (s := 18) (fun j k ↦
      (([[1, 0, 2, 4], [0, 1, 3, 5], [3, 2, 0, 6], [5, 4, 6, 0], [8, 7, 0, 12],
         [9, 0, 7, 10], [0, 9, 8, 11], [11, 10, 12, 0], [13, 14, 16, 0], [17, 15, 0, 16],
         [18, 0, 15, 14], [0, 18, 17, 13]] :
        List (List ℕ)).getD j.val []).getD k.val 0) :=
  rfl

/-- `fig5Grid12` is a valid `PDA(12, 4, 3)` over `Fin 18`. -/
theorem isPDA_fig5Grid12 : IsPDA 12 4 3 fig5Grid12 := by
  rw [fig5Grid12_def]
  refine isPDA_ofNatGrid_split (by decide) (by decide) (by decide) (by decide) fun j₁ ↦ ?_
  fin_cases j₁ <;> decide

/-- Exact value `s(10, 4, 3) = 14`. -/
theorem minPackets_ten_four_three : minPackets 10 4 3 (by decide) = 14 := by
  apply le_antisymm
  · simpa using minPackets_le_of_isPDA (by decide) isPDA_fig5Grid10
  · refine le_minPackets (by decide) fun s ⟨R, hR⟩ ↦ ?_
    exact (card_ge_of_four_three hR (by decide)).trans (by simpa using card_usedSymbols_le R)

/-- `fig5Grid10` is an optimal `PDA(10, 4, 3)`. -/
theorem isOptimalPDA_fig5Grid10 : IsOptimalPDA 10 4 3 (by decide) fig5Grid10 :=
  IsOptimalPDA.of_le_minPackets isPDA_fig5Grid10
    (by rw [Fintype.card_fin, minPackets_ten_four_three])

/-- Exact value `s(11, 4, 3) = 17`. -/
theorem minPackets_eleven_four_three : minPackets 11 4 3 (by decide) = 17 := by
  apply le_antisymm
  · simpa using minPackets_le_of_isPDA (by decide) isPDA_fig5Grid11
  · refine le_minPackets (by decide) fun s ⟨R, hR⟩ ↦ ?_
    by_cases hfull : ∃ j₀ : Fin 11, ∀ k : Fin 4, (R j₀ k).isSome
    · rcases hfull with ⟨j₀, hj₀⟩
      have hge := card_ge_add_minPackets_of_fullRow hR (by decide : 3 ≤ 10) hj₀
      rw [minPackets_ten_four_three, Fintype.card_fin] at hge; omega
    · push Not at hfull
      let e : Fin 11 → ℕ := fun j ↦ (Finset.univ.filter fun k : Fin 4 ↦ R j k = none).card
      have he_pos : ∀ j : Fin 11, 1 ≤ e j := fun j ↦ by
        rcases hfull j with ⟨k, hk⟩
        exact Finset.card_pos.mpr
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.not_isSome_iff_eq_none.mp hk⟩⟩
      have hsum_sub : ∑ j : Fin 11, (e j - 1) = 1 := by
        have hadd : ∑ j : Fin 11, (e j - 1) + 11 = ∑ j : Fin 11, e j := by
          calc
            ∑ j : Fin 11, (e j - 1) + 11 = ∑ j : Fin 11, (e j - 1) + ∑ _j : Fin 11, 1 := by simp
            _ = ∑ j : Fin 11, (e j - 1 + 1) := Finset.sum_add_distrib.symm
            _ = ∑ j : Fin 11, e j := Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (he_pos j)
        have hsum_e : ∑ j : Fin 11, e j = 12 := sum_rowEmpty_eq hR
        omega
      obtain ⟨r₀, _, hr₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (by omega : ∑ j : Fin 11, (e j - 1) ≠ 0)
      have hsplit : (e r₀ - 1) + ∑ j ∈ Finset.univ.erase r₀, (e j - 1) = 1 := by
        simpa using (Finset.add_sum_erase Finset.univ (fun j : Fin 11 ↦ e j - 1)
          (Finset.mem_univ r₀)).trans hsum_sub
      have he_r₀ : e r₀ = 2 := by omega
      have he_other : ∀ j : Fin 11, j ≠ r₀ → e j = 1 := fun j hj ↦ by
        have hj0 := Finset.sum_eq_zero_iff.mp (by omega : ∑ i ∈ Finset.univ.erase r₀, (e i - 1) = 0)
          j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        have := he_pos j; omega
      have hcol_uniq : ∀ {r : Fin 11} {c₁ c₂ : Fin 4},
          r ≠ r₀ → R r c₁ = none → R r c₂ = none → c₁ = c₂ := fun hr h1 h2 ↦
        Finset.card_le_one.mp (he_other _ hr).le
          _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
      have hfreq_le2 : ∀ t : Fin s, symFreq R t ≤ 2 := fun t ↦ by
        by_contra hgt
        have hcard : 3 ≤ (symRows R t).card := by rw [card_symRows_eq_symFreq hR t]; omega
        have herase : 0 < ((symRows R t).erase r₀).card := by
          by_cases hmem : r₀ ∈ symRows R t
          · rw [Finset.card_erase_of_mem hmem]; omega
          · rw [Finset.erase_eq_of_notMem hmem]; omega
        obtain ⟨j, hj⟩ := Finset.card_pos.mp herase
        rcases Finset.mem_erase.mp hj with ⟨hj_ne, hj_sym⟩
        obtain ⟨k, hjk⟩ := mem_symRows.mp hj_sym
        have hle : symFreq R t ≤ e j + 1 := symFreq_le_succ_rowEmpty hR hjk
        have := he_other j hj_ne; omega
      let E₀ : Finset (Fin 4) := Finset.univ.filter fun c : Fin 4 ↦ R r₀ c = none
      let F₀ : Finset (Fin 4) := Finset.univ \ E₀
      have hE₀_card : E₀.card = 2 := he_r₀
      have hF₀_card : F₀.card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hE₀_card]
      let RowF : Finset (Fin 11) := F₀.biUnion (emptyRows R)
      have hRowF_card : RowF.card = 6 := by
        rw [Finset.card_biUnion]
        · rw [Finset.sum_congr rfl fun c _ ↦ hR.card_emptyRows c, Finset.sum_const, smul_eq_mul,
            hF₀_card]
        · intro c₁ hc₁ c₂ _ hne
          refine Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦ ?_
          have h1 : R r c₁ = none := mem_emptyRows.mp hr₁
          have hr_ne : r ≠ r₀ := fun h ↦
            (Finset.mem_sdiff.mp hc₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ h1⟩)
          exact hne (hcol_uniq hr_ne h1 (mem_emptyRows.mp hr₂))
      let RowE : Finset (Fin 11) := E₀.biUnion fun c ↦ (emptyRows R c).erase r₀
      have hRowE_card : RowE.card = 4 := by
        rw [Finset.card_biUnion]
        · have hterm : ∀ c ∈ E₀, ((emptyRows R c).erase r₀).card = 2 := fun c hc ↦ by
            rw [Finset.card_erase_of_mem (mem_emptyRows.mpr (Finset.mem_filter.mp hc).2),
              hR.card_emptyRows c]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hE₀_card]
        · intro c₁ _ c₂ _ hne
          exact Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦ hne (hcol_uniq (Finset.mem_erase.mp hr₁).1
            (mem_emptyRows.mp (Finset.mem_erase.mp hr₁).2)
            (mem_emptyRows.mp (Finset.mem_erase.mp hr₂).2))
      let A : Finset (Fin 11 × Fin 4) := RowF ×ˢ E₀
      let B : Finset (Fin 11 × Fin 4) := insert r₀ RowE ×ˢ F₀
      have hA_card : A.card = 12 := by rw [Finset.card_product, hRowF_card, hE₀_card]
      have hB_card : B.card = 10 := by
        rw [Finset.card_product, Finset.card_insert_of_notMem (by simp [RowE]), hRowE_card,
          hF₀_card]
      have hA_filled : ∀ p ∈ A, ∃ t : Fin s, R p.1 p.2 = some t := by
        rintro ⟨r, c⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hrF, hcE⟩
        rcases Finset.mem_biUnion.mp hrF with ⟨c', hc'F, hrc'⟩
        have hrc'_none : R r c' = none := mem_emptyRows.mp hrc'
        have hr_ne : r ≠ r₀ := fun h ↦
          (Finset.mem_sdiff.mp hc'F).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hrc'_none⟩)
        have hcc'_ne : c ≠ c' := fun h ↦ (Finset.mem_sdiff.mp hc'F).2 (h ▸ hcE)
        exact Option.ne_none_iff_exists'.mp fun hnone ↦ hcc'_ne (hcol_uniq hr_ne hnone hrc'_none)
      let A₁ := A.filter fun p ↦ ∃ t, R p.1 p.2 = some t ∧ symFreq R t = 1
      let A₂ := A.filter fun p ↦ ∃ t, R p.1 p.2 = some t ∧ symFreq R t = 2
      have hA_split : A₁.card + A₂.card = 12 := by
        have hdisj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
          rcases (Finset.mem_filter.mp h1).2 with ⟨t₁, ht₁, hf₁⟩
          rcases (Finset.mem_filter.mp h2).2 with ⟨t₂, ht₂, hf₂⟩
          have hteq : t₁ = t₂ := Option.some.inj (ht₁.symm.trans ht₂); subst hteq; omega
        have hunion : A₁ ∪ A₂ = A := by
          ext p; simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter]
          refine ⟨fun h ↦ h.elim And.left And.left, fun hp ↦ ?_⟩
          obtain ⟨t, ht⟩ := hA_filled p hp
          have hpos : 1 ≤ symFreq R t :=
            symFreq_pos_iff_mem_usedSymbols.mpr (mem_usedSymbols.mpr ⟨p.1, p.2, ht⟩)
          have := hfreq_le2 t
          by_cases h1 : symFreq R t = 1
          · exact Or.inl ⟨hp, t, ht, h1⟩
          · exact Or.inr ⟨hp, t, ht, by omega⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion, hA_card]
      have hA₂_le : A₂.card ≤ 10 := by
        rw [← hB_card]
        refine card_le_of_exists_unique A₂ B
          (fun p q ↦ p ≠ q ∧ ∃ t : Fin s, R p.1 p.2 = some t ∧ R q.1 q.2 = some t) ?_ ?_
        · rintro ⟨r, c⟩ hp
          rcases Finset.mem_filter.mp hp with ⟨hpA, t, hrc, hft⟩
          rcases Finset.mem_product.mp hpA with ⟨hrF, hcE⟩
          rcases Finset.mem_biUnion.mp hrF with ⟨c'', hc''F, hrc''⟩
          have hrc''_none : R r c'' = none := mem_emptyRows.mp hrc''
          have hr_ne : r ≠ r₀ := fun h ↦ (Finset.mem_sdiff.mp hc''F).2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hrc''_none⟩)
          let Occ := (Finset.univ (α := Fin 11 × Fin 4)).filter fun q ↦ R q.1 q.2 = some t
          have hmem_occ : (r, c) ∈ Occ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrc⟩
          obtain ⟨⟨r', c'⟩, hq_er⟩ := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem hmem_occ]; change symFreq R t - 1 > 0; omega)
          rcases Finset.mem_erase.mp hq_er with ⟨hne_q, hq_occ⟩
          have hr'c' : R r' c' = some t := (Finset.mem_filter.mp hq_occ).2
          obtain ⟨hrc'_none, hr'c_none⟩ := hR.rect_empty hne_q.symm hrc hr'c'
          have hc'_eq : c' = c'' := hcol_uniq hr_ne hrc'_none hrc''_none
          have hr'_mem : r' ∈ insert r₀ RowE := by
            by_cases hr'0 : r' = r₀
            · exact hr'0 ▸ Finset.mem_insert_self r₀ RowE
            · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
                ⟨c, hcE, Finset.mem_erase.mpr ⟨hr'0, mem_emptyRows.mpr hr'c_none⟩⟩)
          exact ⟨(r', c'), Finset.mem_product.mpr ⟨hr'_mem, hc'_eq ▸ hc''F⟩,
            hne_q.symm, t, hrc, hr'c'⟩
        · intro p₁ hp₁ p₂ hp₂ q _ ⟨hne₁, t₁, hp₁t, hqt₁⟩ ⟨hne₂, t₂, hp₂t, hqt₂⟩
          have hteq : t₁ = t₂ := Option.some.inj (hqt₁.symm.trans hqt₂); subst hteq
          rcases (Finset.mem_filter.mp hp₁).2 with ⟨t', hp₁t', hft'⟩
          have ht'eq : t' = t₁ := Option.some.inj (hp₁t'.symm.trans hp₁t); subst ht'eq
          let Occ := (Finset.univ (α := Fin 11 × Fin 4)).filter fun p ↦ R p.1 p.2 = some t'
          have hq_mem : q ∈ Occ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqt₁⟩
          have hcard1 : (Occ.erase q).card ≤ 1 := by
            rw [Finset.card_erase_of_mem hq_mem]; change symFreq R t' - 1 ≤ 1; omega
          exact Finset.card_le_one.mp hcard1
            p₁ (Finset.mem_erase.mpr ⟨hne₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁t⟩⟩)
            p₂ (Finset.mem_erase.mpr ⟨hne₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂t⟩⟩)
      have hA₁_le_fc1 : A₁.card ≤ freqCount R 1 := by
        rw [freqCount_def]
        refine card_le_of_exists_unique A₁ ((usedSymbols R).filter fun t ↦ symFreq R t = 1)
          (fun p t ↦ R p.1 p.2 = some t) ?_ ?_
        · intro p hp
          rcases (Finset.mem_filter.mp hp).2 with ⟨t, hpt, hft⟩
          exact ⟨t, Finset.mem_filter.mpr ⟨mem_usedSymbols.mpr ⟨p.1, p.2, hpt⟩, hft⟩, hpt⟩
        · intro p₁ _ p₂ _ t ht h1 h2
          let Occ := (Finset.univ (α := Fin 11 × Fin 4)).filter fun p ↦ R p.1 p.2 = some t
          exact Finset.card_le_one.mp ((Finset.mem_filter.mp ht).2.le : Occ.card ≤ 1)
            p₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
            p₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
      have hsum : ∑ t ∈ usedSymbols R, symFreq R t = 32 := sum_symFreq_eq hR (by decide)
      have hbd : ∑ t ∈ usedSymbols R, symFreq R t + freqCount R 1 ≤ 2 * (usedSymbols R).card := by
        have h1 :
            ∑ t ∈ usedSymbols R, (symFreq R t + if symFreq R t = 1 then 1 else 0) ≤
              ∑ _t ∈ usedSymbols R, 2 := Finset.sum_le_sum fun t _ ↦ by
                have := hfreq_le2 t; split_ifs <;> omega
        rw [Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const, smul_eq_mul,
          Nat.mul_comm] at h1
        exact h1
      have hle : (usedSymbols R).card ≤ s := by simpa using card_usedSymbols_le R
      omega

/-- `fig5Grid11` is an optimal `PDA(11, 4, 3)`. -/
theorem isOptimalPDA_fig5Grid11 : IsOptimalPDA 11 4 3 (by decide) fig5Grid11 :=
  IsOptimalPDA.of_le_minPackets isPDA_fig5Grid11
    (by rw [Fintype.card_fin, minPackets_eleven_four_three])

/-- Exact value `s(12, 4, 3) = 18`. -/
theorem minPackets_twelve_four_three : minPackets 12 4 3 (by decide) = 18 := by
  apply le_antisymm
  · simpa using minPackets_le_of_isPDA (by decide) isPDA_fig5Grid12
  · refine le_minPackets (by decide) fun s ⟨R, hR⟩ ↦ ?_
    exact (card_ge_of_four_three hR (by decide)).trans (by simpa using card_usedSymbols_le R)

/-- `fig5Grid12` is an optimal `PDA(12, 4, 3)`. -/
theorem isOptimalPDA_fig5Grid12 : IsOptimalPDA 12 4 3 (by decide) fig5Grid12 :=
  IsOptimalPDA.of_le_minPackets isPDA_fig5Grid12
    (by rw [Fintype.card_fin, minPackets_twelve_four_three])

/-- For every `F ≥ 12`, the minimum number of delivery packets of a `PDA(F, 4, 3)` is
`4 * F - 30`. -/
theorem minPackets_four_three_ge_twelve (F : ℕ) (hF : 12 ≤ F) :
    minPackets F 4 3 (by omega) = 4 * F - 30 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hF
  induction d with
  | zero => exact minPackets_twelve_four_three
  | succ n ih =>
    have hstep : 12 + (n + 1) = (12 + n) + 1 := by omega
    have hZ : 3 ≤ 12 + n := by omega
    apply le_antisymm
    · have hle := minPackets_succ_le_add (F := 12 + n) (K := 4) (Z := 3) hZ
      have heq : minPackets (12 + (n + 1)) 4 3 (by omega) =
          minPackets ((12 + n) + 1) 4 3 (Nat.le_succ_of_le hZ) := by
        congr 1
      rw [heq]
      have hih := ih (by omega)
      omega
    · refine le_minPackets (by omega) fun s ⟨R, hR⟩ ↦ ?_
      have hfull_pos : 0 < (Finset.univ.filter fun j : Fin (12 + (n + 1)) ↦
          ∀ k : Fin 4, (R j k).isSome).card := by
        have hge := card_fullRows_ge hR
        omega
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hfull_pos
      have hfull : ∀ k : Fin 4, (R j₀ k).isSome := (Finset.mem_filter.mp hj₀).2
      let R' : Fin ((12 + n) + 1) → Fin 4 → Option (Fin s) := fun j k ↦ R (j.cast hstep.symm) k
      have hR' : IsPDA ((12 + n) + 1) 4 3 R' := hR
      have hfull' : ∀ k : Fin 4, (R' (j₀.cast hstep) k).isSome := hfull
      have hge := card_ge_add_minPackets_of_fullRow hR' hZ hfull'
      have hih := ih (by omega)
      simp only [Fintype.card_fin] at hge
      omega

end LemmaF10To12AndTheorem

end Papers.arxiv_2311_15178
