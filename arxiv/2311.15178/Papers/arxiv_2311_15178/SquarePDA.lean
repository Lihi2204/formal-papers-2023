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
public import Papers.arxiv_2311_15178.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_15178.BasicBounds
import Papers.arxiv_2311_15178.GeneralRPDA
import Papers.arxiv_2311_15178.SmallF
import Papers.arxiv_2311_15178.SmallFFive

/-!
# Square Placement Delivery Arrays, $s(F, F, 2)$ Recursion, and Doubling

Optimal square placement delivery arrays ($F = K$), general sub-PDA frequency-reduction bounds,
the exact families $s(3t, 3t, 3t - 2) = 3$, $s(8, 8, 5) = s(12, 12, 9) = 6$, the recursive
determination of $s(F, F, 2)$ for all $F \ge 3$, complete tables for $F = K = 6$ and
$F = K = 7$, and the doubling construction $\mathrm{PDA}(F, K, Z) \to \mathrm{PDA}(2F, 2K, F + Z)$.

## Main declarations

* `Papers.arxiv_2311_15178.lt_of_symFreq_pos`,
  `Papers.arxiv_2311_15178.card_ge_succ_minPackets_of_symFreq`,
  `Papers.arxiv_2311_15178.card_ge_of_all_symFreq_le`: sub-PDA frequency-reduction lower bound
  and uniform frequency-cap lower bound.
* `Papers.arxiv_2311_15178.base331Grid`, `Papers.arxiv_2311_15178.isPDA_base331Grid`,
  `Papers.arxiv_2311_15178.minPackets_three_mul`, `Papers.arxiv_2311_15178.example664`,
  `Papers.arxiv_2311_15178.isOptimalPDA_example664`: diagonal blow-up family
  $s(3t, 3t, 3t - 2) = 3$ and the $6 \times 6$ optimal example.
* `Papers.arxiv_2311_15178.base441Grid`, `Papers.arxiv_2311_15178.isPDA_base441Grid`,
  `Papers.arxiv_2311_15178.exists_pda_four_mul`, `Papers.arxiv_2311_15178.example885`,
  `Papers.arxiv_2311_15178.minPackets_eight_eight_five`,
  `Papers.arxiv_2311_15178.isOptimalPDA_example885`,
  `Papers.arxiv_2311_15178.minPackets_twelve_twelve_nine`: $6$-$\mathrm{PDA}(4t, 4t, 4t - 3)$
  family and optimality for $t = 2, 3$.
* `Papers.arxiv_2311_15178.fig6Grid3`, `Papers.arxiv_2311_15178.fig6Grid4`,
  `Papers.arxiv_2311_15178.fig6Grid5`, `Papers.arxiv_2311_15178.squareTwoSeq`,
  `Papers.arxiv_2311_15178.exists_pda_square_two_emptyDiag`,
  `Papers.arxiv_2311_15178.minPackets_square_two_eq`,
  `Papers.arxiv_2311_15178.minPackets_three_three_two`,
  `Papers.arxiv_2311_15178.minPackets_five_five_two`,
  `Papers.arxiv_2311_15178.minPackets_square_two_small`,
  `Papers.arxiv_2311_15178.minPackets_square_two_rec`: recursive construction with empty main
  diagonal and exact determination of $s(F, F, 2)$ for all $F \ge 3$.
* `Papers.arxiv_2311_15178.fig7Grid662`, `Papers.arxiv_2311_15178.fig7Grid663`,
  `Papers.arxiv_2311_15178.minPackets_six_six_one`,
  `Papers.arxiv_2311_15178.minPackets_six_six_two`,
  `Papers.arxiv_2311_15178.minPackets_six_six_three`,
  `Papers.arxiv_2311_15178.minPackets_six_six_four`,
  `Papers.arxiv_2311_15178.minPackets_six_six_five`,
  `Papers.arxiv_2311_15178.minPackets_six_six`: exact values of $s(6, 6, Z)$ for $1 \le Z \le 5$.
* `Papers.arxiv_2311_15178.fig8Grid773`, `Papers.arxiv_2311_15178.fig8Grid774`,
  `Papers.arxiv_2311_15178.fig8Grid775`, `Papers.arxiv_2311_15178.fig9Grid775`,
  `Papers.arxiv_2311_15178.minPackets_seven_seven_three`,
  `Papers.arxiv_2311_15178.minPackets_seven_seven_four`,
  `Papers.arxiv_2311_15178.minPackets_seven_seven_five`,
  `Papers.arxiv_2311_15178.isOptimalPDA_fig9Grid775`,
  `Papers.arxiv_2311_15178.freqCount_fig8Grid775_ne_fig9Grid775`: exact values of
  $s(7, 7, Z)$ for $Z \in \{3, 4, 5\}$ and distinct frequency distributions for optimal
  $\mathrm{PDA}(7, 7, 5)$ arrays.
* `Papers.arxiv_2311_15178.exists_isPDA_twice`,
  `Papers.arxiv_2311_15178.minPackets_twice_of_isRPDA`,
  `Papers.arxiv_2311_15178.minPackets_eight_twelve_six`,
  `Papers.arxiv_2311_15178.minPackets_ten_twenty_eight`: doubling construction and optimality
  corollary applied to $\mathrm{RPDA}(4, 6, 2)$ and $\mathrm{RPDA}(5, 10, 3)$.

## Source correspondence

Corresponds to `optimal-4.tex` (`arXiv:2311.15178v1`),
Section 4.3 (`Some more examples`, lines 1667–2084):
* Lemma `\label{l.3t}` and Example (lines 1671–1712): `base331Grid`, `minPackets_three_mul`,
  `example664`, `isOptimalPDA_example664`.
* Remarks and Example (lines 1714–1769): `base441Grid`, `exists_pda_four_mul`, `example885`,
  `minPackets_eight_eight_five`, `isOptimalPDA_example885`, `minPackets_twelve_twelve_nine`.
* Lemma `\label{l.FF2}` and Figure `\label{f.FF2s}` (lines 1771–1825): `fig6Grid3`, `fig6Grid4`,
  `fig6Grid5`, `minPackets_three_three_two`, `minPackets_five_five_two`,
  `minPackets_square_two_small`.
* Theorem `\label{t.FF2}` (lines 1830–1868): `squareTwoSeq`, `exists_pda_square_two_emptyDiag`,
  `minPackets_square_two_eq`, `minPackets_square_two_rec`.
* Lemma and Figure `\label{f.F=K}` (lines 1872–1929): `fig7Grid662`, `fig7Grid663`,
  `minPackets_six_six_one`, `minPackets_six_six_two`, `minPackets_six_six_three`,
  `minPackets_six_six_four`, `minPackets_six_six_five`, `minPackets_six_six`.
* Lemma `\label{l.F=K7}` and Figure `\label{f.F=K7}` (lines 1932–2026): `fig8Grid773`,
  `fig8Grid774`, `fig8Grid775`, `minPackets_seven_seven_three`, `minPackets_seven_seven_four`,
  `minPackets_seven_seven_five`.
* Example and Figure `\label{f.more}` (lines 2028–2057): `fig9Grid775`,
  `isOptimalPDA_fig9Grid775`, `freqCount_fig8Grid775_ne_fig9Grid775`.
* Lemma `\label{l.twice}`, Corollary, and Example (lines 2061–2083): `exists_isPDA_twice`,
  `minPackets_twice_of_isRPDA`, `minPackets_eight_twelve_six`, `minPackets_ten_twenty_eight`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_15178

section SubPDAReduction

private def castArray {F F' K K' : ℕ} {S : Type*} (hF : F = F') (hK : K = K')
    (R : Fin F → Fin K → Option S) : Fin F' → Fin K' → Option S :=
  fun j k ↦ R (j.cast hF.symm) (k.cast hK.symm)

private lemma isPDA_castArray {F F' K K' Z Z' : ℕ} {S : Type*} {R : Fin F → Fin K → Option S}
    (hF : F = F') (hK : K = K') (hZ : Z = Z') (hR : IsPDA F K Z R) :
    IsPDA F' K' Z' (castArray hF hK R) := by
  subst hF; subst hK; subst hZ
  exact hR

/-- If some symbol appears at least once in a `PDA(F, K, Z)`, then `Z < F`. -/
theorem lt_of_symFreq_pos {F K Z : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) {t : S} (hpos : 0 < symFreq R t) :
    Z < F := by
  obtain ⟨j, k, hjk⟩ := mem_usedSymbols.mp (symFreq_pos_iff_mem_usedSymbols.mp hpos)
  have hsub : emptyRows R k ⊆ Finset.univ.erase j := by
    intro r hr
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ r⟩
    rintro rfl
    have hnone := mem_emptyRows.mp hr
    rw [hjk] at hnone
    cases hnone
  have hle : Z ≤ F - 1 := by
    calc
      Z = (emptyRows R k).card := (hR.card_emptyRows k).symm
      _ ≤ (Finset.univ.erase j).card := Finset.card_le_card hsub
      _ = F - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
          Fintype.card_fin]
  have hj : j.val < F := j.isLt
  omega

/-- Sub-PDA reduction bound: if a symbol `t` occurs `m ≥ 1` times in a `PDA(F, K, Z)` over a
finite alphabet `S`, then restricting to the `F - m` rows outside `symRows R t` and the `m`
columns in `symCols R t` yields a `PDA(F - m, m, Z + 1 - m)` avoiding `t`, so
`1 + minPackets (F - m) m (Z + 1 - m) _ ≤ Fintype.card S`. -/
theorem card_ge_succ_minPackets_of_symFreq {F K Z m : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) {t : S}
    (hm : symFreq R t = m) (hm1 : 1 ≤ m) :
    1 + minPackets (F - m) m (Z + 1 - m)
        (Nat.sub_le_sub_right (lt_of_symFreq_pos hR (hm ▸ hm1)) m) ≤
      Fintype.card S := by
  classical
  have hZF : Z < F := lt_of_symFreq_pos hR (hm ▸ hm1)
  have hmZ : m ≤ Z + 1 := hm ▸ symFreq_le_succ_empty hR t
  let Rows : Finset (Fin F) := symRows R t
  let Cols : Finset (Fin K) := symCols R t
  let OutRows : Finset (Fin F) := Finset.univ \ Rows
  have hRows_card : Rows.card = m := (card_symRows_eq_symFreq hR t).trans hm
  have hCols_card : Cols.card = m := (card_symCols_eq_symFreq hR t).trans hm
  have hOut_card : OutRows.card = F - m := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hRows_card]
  let eRow : Fin (F - m) ≃ {j : Fin F // j ∈ OutRows} :=
    (finCongr hOut_card.symm).trans OutRows.equivFin.symm
  let eCol : Fin m ≃ {k : Fin K // k ∈ Cols} :=
    (finCongr hCols_card.symm).trans Cols.equivFin.symm
  let R' : Fin (F - m) → Fin m → Option {u : S // u ≠ t} :=
    fun j k ↦
      match h : R (eRow j).val (eCol k).val with
      | none => none
      | some u =>
        if hu : u = t then none
        else some ⟨u, hu⟩
  have hne_t : ∀ (j : Fin (F - m)) (k : Fin m), R (eRow j).val (eCol k).val ≠ some t := by
    intro j k heq
    have hnot : (eRow j).val ∉ Rows := (Finset.mem_sdiff.mp (eRow j).prop).2
    exact hnot (mem_symRows.mpr ⟨(eCol k).val, heq⟩)
  have hR'_none : ∀ (j : Fin (F - m)) (k : Fin m),
      R' j k = none ↔ R (eRow j).val (eCol k).val = none := by
    intro j k
    dsimp only [R']
    split
    · next h => simp [h]
    · next u h =>
      have hu : u ≠ t := fun hut ↦ hne_t j k (hut ▸ h)
      rw [dite_eq_right hu]
      simp [h]
  have hR'_some : ∀ (j : Fin (F - m)) (k : Fin m) (u : {u : S // u ≠ t}),
      R' j k = some u ↔ R (eRow j).val (eCol k).val = some u.val := by
    intro j k u
    dsimp only [R']
    split
    · next h => simp [h]
    · next v h =>
      have hv : v ≠ t := fun hvt ↦ hne_t j k (hvt ▸ h)
      rw [dite_eq_right hv]
      simp [h, Subtype.ext_iff]
  have hR' : IsPDA (F - m) m (Z + 1 - m) R' := by
    rw [isPDA_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      obtain ⟨j₀, hj₀⟩ := mem_symCols.mp (eCol k).prop
      have hj₀_mem : j₀ ∈ Rows := mem_symRows.mpr ⟨(eCol k).val, hj₀⟩
      have herase_sub : Rows.erase j₀ ⊆ emptyRows R (eCol k).val := by
        intro r hr
        rcases Finset.mem_erase.mp hr with ⟨hne, hr_in⟩
        obtain ⟨c, hc⟩ := mem_symRows.mp hr_in
        exact mem_emptyRows.mpr (hR.rect_empty_left (fun h ↦ hne (Prod.mk.inj h).1) hc hj₀)
      have hj₀_not_emp : j₀ ∉ emptyRows R (eCol k).val := by
        intro hmem
        have hnone := mem_emptyRows.mp hmem
        rw [hj₀] at hnone
        cases hnone
      have hsdiff_eq : emptyRows R (eCol k).val \ Rows =
          emptyRows R (eCol k).val \ Rows.erase j₀ := by
        ext r
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · rintro ⟨hr_emp, hr_not⟩
          exact ⟨hr_emp, fun h ↦ hr_not h.2⟩
        · rintro ⟨hr_emp, hr_not⟩
          refine ⟨hr_emp, fun hr_in ↦ hr_not ⟨?_, hr_in⟩⟩
          rintro rfl
          exact hj₀_not_emp hr_emp
      have hcard_sdiff : (emptyRows R (eCol k).val \ Rows).card = Z + 1 - m := by
        rw [hsdiff_eq, Finset.card_sdiff_of_subset herase_sub, hR.card_emptyRows (eCol k).val,
          Finset.card_erase_of_mem hj₀_mem, hRows_card]
        omega
      have hbij :
          (Finset.univ.filter fun j : Fin (F - m) ↦ R' j k = none).card =
            (emptyRows R (eCol k).val \ Rows).card := by
        refine Finset.card_bij (fun j _ ↦ (eRow j).val) ?_ ?_ ?_
        · intro j hj
          have hnone := (hR'_none j k).mp (Finset.mem_filter.mp hj).2
          exact Finset.mem_sdiff.mpr
            ⟨mem_emptyRows.mpr hnone, (Finset.mem_sdiff.mp (eRow j).prop).2⟩
        · intro j₁ _ j₂ _ heq
          exact eRow.injective (Subtype.ext heq)
        · intro r hr
          rcases Finset.mem_sdiff.mp hr with ⟨hr_emp, hr_not⟩
          have hr_out : r ∈ OutRows := Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr_not⟩
          refine ⟨eRow.symm ⟨r, hr_out⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [hR'_none]
            have hval : (eRow (eRow.symm ⟨r, hr_out⟩)).val = r :=
              congrArg Subtype.val (eRow.apply_symm_apply ⟨r, hr_out⟩)
            rw [hval]
            exact mem_emptyRows.mp hr_emp
          · exact congrArg Subtype.val (eRow.apply_symm_apply ⟨r, hr_out⟩)
      rw [hbij, hcard_sdiff]
    · intro j k₁ k₂ u h₁ h₂
      exact eCol.injective (Subtype.ext
        (hR.row_inj ((hR'_some j k₁ u).mp h₁) ((hR'_some j k₂ u).mp h₂)))
    · intro k j₁ j₂ u h₁ h₂
      exact eRow.injective (Subtype.ext
        (hR.col_inj ((hR'_some j₁ k u).mp h₁) ((hR'_some j₂ k u).mp h₂)))
    · intro j₁ j₂ k₁ k₂ u hne h₁ h₂
      have hne' : ((eRow j₁).val, (eCol k₁).val) ≠ ((eRow j₂).val, (eCol k₂).val) := by
        intro h
        rcases Prod.mk.inj h with ⟨hj, hk⟩
        exact hne (Prod.ext (eRow.injective (Subtype.ext hj)) (eCol.injective (Subtype.ext hk)))
      obtain ⟨hl, hr⟩ := hR.rect_empty hne' ((hR'_some j₁ k₁ u).mp h₁) ((hR'_some j₂ k₂ u).mp h₂)
      exact ⟨(hR'_none j₁ k₂).mpr hl, (hR'_none j₂ k₁).mpr hr⟩
  have hle := minPackets_le_of_isPDA (Nat.sub_le_sub_right hZF m) hR'
  have hcard_sub : Fintype.card {u : S // u ≠ t} = Fintype.card S - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hposS : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨t⟩
  rw [hcard_sub] at hle
  change minPackets (F - m) m (Z + 1 - m) _ ≤ Fintype.card S - 1 at hle
  omega

/-- Uniform frequency-cap lower bound: if every occurring symbol in a `PDA(F, K, Z)` over `S`
appears at most `d` times (`1 ≤ d`), then `K * (F - Z) ≤ d * Fintype.card S`. -/
theorem card_ge_of_all_symFreq_le {F K Z d : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) (hZ : Z ≤ F)
    (hd : ∀ t ∈ usedSymbols R, symFreq R t ≤ d) :
    K * (F - Z) ≤ d * Fintype.card S := by
  calc
    K * (F - Z) = ∑ i ∈ Finset.Icc 1 (Z + 1), i * freqCount R i :=
      (sum_mul_freqCount_eq hR hZ).symm
    _ = ∑ t ∈ usedSymbols R, symFreq R t := by
      have hmaps : ∀ t ∈ usedSymbols R, symFreq R t ∈ Finset.Icc 1 (Z + 1) := fun t ht ↦
        Finset.mem_Icc.mpr ⟨symFreq_pos_iff_mem_usedSymbols.mpr ht, symFreq_le_succ_empty hR t⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hconst : ∑ t ∈ (usedSymbols R).filter (fun t ↦ symFreq R t = i), symFreq R t =
          ∑ _t ∈ (usedSymbols R).filter (fun t ↦ symFreq R t = i), i :=
        Finset.sum_congr rfl fun t ht ↦ (Finset.mem_filter.mp ht).2
      rw [hconst, Finset.sum_const, smul_eq_mul, freqCount_def, Nat.mul_comm]
    _ ≤ ∑ _t ∈ usedSymbols R, d := Finset.sum_le_sum hd
    _ = d * (usedSymbols R).card := by simp [Nat.mul_comm]
    _ ≤ d * Fintype.card S := Nat.mul_le_mul_left d (card_usedSymbols_le R)

end SubPDAReduction

section BlowupFamilies

private lemma isPDA_ofNatGrid_small {F K Z s : ℕ} {g : Fin F → Fin K → ℕ}
    (hg : ∀ j k, g j k ≤ s := by decide)
    (hcol : ∀ k : Fin K, (Finset.univ.filter fun j : Fin F ↦ g j k = 0).card = Z := by decide)
    (hrow : ∀ j : Fin F, ∀ k₁ : Fin K, g j k₁ ≠ 0 →
      ∀ k₂ : Fin K, g j k₁ = g j k₂ → k₁ = k₂ := by decide)
    (hcol_inj : ∀ k : Fin K, ∀ j₁ : Fin F, g j₁ k ≠ 0 →
      ∀ j₂ : Fin F, g j₁ k = g j₂ k → j₁ = j₂ := by decide)
    (hrect : ∀ j₁ : Fin F, ∀ k₁ : Fin K, g j₁ k₁ ≠ 0 →
      ∀ j₂ k₂, g j₁ k₁ = g j₂ k₂ → (j₁, k₁) ≠ (j₂, k₂) → g j₁ k₂ = 0 ∧ g j₂ k₁ = 0 := by decide) :
    IsPDA F K Z (ofNatGrid (s := s) g) :=
  (isPDA_ofNatGrid_iff hg).mpr ⟨hcol, hrow, hcol_inj, hrect⟩

/-- Optimal `3`-`PDA(3, 3, 1)` base grid for the `3t × 3t` diagonal blow-up family. -/
def base331Grid : Fin 3 → Fin 3 → Option (Fin 3) :=
  ofNatGrid (s := 3) fun j k ↦ match (j.val, k.val) with
    | (0, 1) | (1, 0) => 3 | (0, 2) | (2, 0) => 2 | (1, 2) | (2, 1) => 1 | _ => 0

/-- Definitional unfolding of `Papers.arxiv_2311_15178.base331Grid`. -/
theorem base331Grid_def :
    base331Grid = ofNatGrid (s := 3) fun j k ↦ match (j.val, k.val) with
      | (0, 1) | (1, 0) => 3 | (0, 2) | (2, 0) => 2 | (1, 2) | (2, 1) => 1 | _ => 0 :=
  rfl

/-- `base331Grid` is a valid `PDA(3, 3, 1)` over `Fin 3`. -/
theorem isPDA_base331Grid : IsPDA 3 3 1 base331Grid := isPDA_ofNatGrid_small

/-- For every `t ≥ 1`, the minimum number of delivery packets for `(3t, 3t, 3t - 2)` is `3`. -/
theorem minPackets_three_mul (t : ℕ) (ht : 1 ≤ t) :
    minPackets (3 * t) (3 * t) (3 * t - 2) (by omega) = 3 := by
  apply le_antisymm
  · have hblow := isPDA_base331Grid.diagBlowup (by omega : 0 < t)
    have hcast := isPDA_castArray (Z' := 3 * t - 2)
      (Nat.mul_comm t 3) (Nat.mul_comm t 3) (by omega) hblow
    simpa using minPackets_le_of_isPDA (by omega) hcast
  · have hlow := ceil_div_le_minPackets (3 * t) (3 * t) (3 * t - 2) (by omega)
    rw [(by omega : 3 * t - (3 * t - 2) = 2), (by omega : 3 * t - 2 + 1 = 3 * t - 1)] at hlow
    have h3 : 3 ≤ (3 * t * 2 + (3 * t - 2)) / (3 * t - 1) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 3 * t - 1)]; omega
    exact h3.trans hlow

/-- Optimal `3`-`PDA(6, 6, 4)` obtained as the `2`-fold diagonal blow-up of `base331Grid`. -/
def example664 : Fin 6 → Fin 6 → Option (Fin 3) := diagBlowup 2 base331Grid

/-- Definitional unfolding of `Papers.arxiv_2311_15178.example664`. -/
theorem example664_def : example664 = diagBlowup 2 base331Grid := rfl

/-- `example664` is an optimal `PDA(6, 6, 4)` over `Fin 3`. -/
theorem isOptimalPDA_example664 : IsOptimalPDA 6 6 4 (by decide) example664 := by
  have hpda : IsPDA 6 6 4 example664 := by
    simpa [example664_def] using isPDA_base331Grid.diagBlowup (by decide : 0 < 2)
  refine IsOptimalPDA.of_le_minPackets hpda ?_
  rw [Fintype.card_fin, minPackets_three_mul 2 (by decide)]

/-- Base `6`-`PDA(4, 4, 1)` grid for the `4t × 4t` diagonal blow-up family. -/
def base441Grid : Fin 4 → Fin 4 → Option (Fin 6) :=
  ofNatGrid (s := 6) fun j k ↦ match (j.val, k.val) with
    | (0, 0) | (3, 3) => 1 | (0, 1) | (2, 3) => 2 | (1, 1) | (2, 2) => 3
    | (0, 2) | (1, 3) => 4 | (1, 0) | (3, 2) => 5 | (2, 0) | (3, 1) => 6 | _ => 0

/-- Definitional unfolding of `Papers.arxiv_2311_15178.base441Grid`. -/
theorem base441Grid_def :
    base441Grid = ofNatGrid (s := 6) fun j k ↦ match (j.val, k.val) with
      | (0, 0) | (3, 3) => 1 | (0, 1) | (2, 3) => 2 | (1, 1) | (2, 2) => 3
      | (0, 2) | (1, 3) => 4 | (1, 0) | (3, 2) => 5 | (2, 0) | (3, 1) => 6 | _ => 0 :=
  rfl

/-- `base441Grid` is a valid `PDA(4, 4, 1)` over `Fin 6`. -/
theorem isPDA_base441Grid : IsPDA 4 4 1 base441Grid := isPDA_ofNatGrid_small

/-- For every `t ≥ 1`, there exists a `6`-`PDA(4t, 4t, 4t - 3)` obtained by diagonal blow-up of
`base441Grid`. -/
theorem exists_pda_four_mul (t : ℕ) (ht : 1 ≤ t) :
    ∃ R : Fin (4 * t) → Fin (4 * t) → Option (Fin 6),
      IsPDA (4 * t) (4 * t) (4 * t - 3) R := by
  have hblow := isPDA_base441Grid.diagBlowup (by omega : 0 < t)
  exact ⟨castArray (Nat.mul_comm t 4) (Nat.mul_comm t 4) (diagBlowup t base441Grid),
    isPDA_castArray (Nat.mul_comm t 4) (Nat.mul_comm t 4) (by omega) hblow⟩

/-- Optimal `6`-`PDA(8, 8, 5)` obtained as the `2`-fold diagonal blow-up of `base441Grid`. -/
def example885 : Fin 8 → Fin 8 → Option (Fin 6) := diagBlowup 2 base441Grid

/-- Definitional unfolding of `Papers.arxiv_2311_15178.example885`. -/
theorem example885_def : example885 = diagBlowup 2 base441Grid := rfl

/-- Exact minimum packet count `s(8, 8, 5) = 6`. -/
theorem minPackets_eight_eight_five : minPackets 8 8 5 (by decide) = 6 := by
  apply le_antisymm
  · obtain ⟨R, hR⟩ := exists_pda_four_mul 2 (by decide)
    simpa using minPackets_le_of_isPDA (by decide) hR
  · refine le_minPackets (by decide) fun s ⟨R, hR⟩ ↦ ?_
    by_cases h6 : ∃ t : Fin s, symFreq R t = 6
    · obtain ⟨t, ht⟩ := h6
      have hred := card_ge_succ_minPackets_of_symFreq hR ht (by decide)
      change 1 + minPackets 2 6 0 (by decide) ≤ Fintype.card (Fin s) at hred
      rw [minPackets_zero, Fintype.card_fin] at hred; omega
    · by_cases h5 : ∃ t : Fin s, symFreq R t = 5
      · obtain ⟨t, ht⟩ := h5
        have hred := card_ge_succ_minPackets_of_symFreq hR ht (by decide)
        change 1 + minPackets 3 5 1 (by decide) ≤ Fintype.card (Fin s) at hred
        have h351 : minPackets 3 5 1 (by decide) = 6 := by
          simpa using minPackets_z_one 3 1 2 (by decide) (by decide)
        rw [h351, Fintype.card_fin] at hred; omega
      · push Not at h6 h5
        have hmul := card_ge_of_all_symFreq_le (d := 4) hR (by decide) fun t _ ↦ by
          have := symFreq_le_succ_empty hR t; have := h6 t; have := h5 t; omega
        rw [Fintype.card_fin] at hmul; omega

/-- `example885` is an optimal `PDA(8, 8, 5)` over `Fin 6`. -/
theorem isOptimalPDA_example885 : IsOptimalPDA 8 8 5 (by decide) example885 := by
  have hpda : IsPDA 8 8 5 example885 := by
    simpa [example885_def] using isPDA_base441Grid.diagBlowup (by decide : 0 < 2)
  refine IsOptimalPDA.of_le_minPackets hpda ?_
  rw [Fintype.card_fin, minPackets_eight_eight_five]

/-- Exact minimum packet count `s(12, 12, 9) = 6`. -/
theorem minPackets_twelve_twelve_nine : minPackets 12 12 9 (by decide) = 6 := by
  apply le_antisymm
  · obtain ⟨R, hR⟩ := exists_pda_four_mul 3 (by decide)
    simpa using minPackets_le_of_isPDA (by decide) hR
  · refine le_minPackets (by decide) fun s ⟨R, hR⟩ ↦ ?_
    by_cases h10 : ∃ t : Fin s, symFreq R t = 10
    · obtain ⟨t, ht⟩ := h10
      have hred := card_ge_succ_minPackets_of_symFreq hR ht (by decide)
      change 1 + minPackets 2 10 0 (by decide) ≤ Fintype.card (Fin s) at hred
      rw [minPackets_zero, Fintype.card_fin] at hred; omega
    · by_cases h9 : ∃ t : Fin s, symFreq R t = 9
      · obtain ⟨t, ht⟩ := h9
        have hred := card_ge_succ_minPackets_of_symFreq hR ht (by decide)
        change 1 + minPackets 3 9 1 (by decide) ≤ Fintype.card (Fin s) at hred
        have hc : 9 ≤ minPackets 3 9 1 (by decide) := by
          simpa using ceil_div_le_minPackets 3 9 1 (by decide)
        rw [Fintype.card_fin] at hred; omega
      · by_cases h8 : ∃ t : Fin s, symFreq R t = 8
        · obtain ⟨t, ht⟩ := h8
          have hred := card_ge_succ_minPackets_of_symFreq hR ht (by decide)
          change 1 + minPackets 4 8 2 (by decide) ≤ Fintype.card (Fin s) at hred
          have hc : 6 ≤ minPackets 4 8 2 (by decide) := by
            simpa using ceil_div_le_minPackets 4 8 2 (by decide)
          rw [Fintype.card_fin] at hred; omega
        · by_cases h7 : ∃ t : Fin s, symFreq R t = 7
          · obtain ⟨t, ht⟩ := h7
            have hred := card_ge_succ_minPackets_of_symFreq hR ht (by decide)
            change 1 + minPackets 5 7 3 (by decide) ≤ Fintype.card (Fin s) at hred
            have h573 : minPackets 5 7 3 (by decide) = 5 :=
              minPackets_five_three_le_ten.2.2.2.2.2.2.1
            rw [h573, Fintype.card_fin] at hred; omega
          · push Not at h10 h9 h8 h7
            have hmul := card_ge_of_all_symFreq_le (d := 6) hR (by decide) fun t _ ↦ by
              have := symFreq_le_succ_empty hR t
              have := h10 t; have := h9 t; have := h8 t; have := h7 t; omega
            rw [Fintype.card_fin] at hmul; omega

end BlowupFamilies

section SquareTwoRecursion

/-- Optimal `1`-`PDA(3, 3, 2)` with empty main diagonal. -/
def fig6Grid3 : Fin 3 → Fin 3 → Option (Fin 1) :=
  ofNatGrid (s := 1) fun j k ↦ match (j.val, k.val) with
    | (0, 2) | (1, 0) | (2, 1) => 1 | _ => 0

/-- Definitional unfolding of `Papers.arxiv_2311_15178.fig6Grid3`. -/
theorem fig6Grid3_def :
    fig6Grid3 = ofNatGrid (s := 1) fun j k ↦ match (j.val, k.val) with
      | (0, 2) | (1, 0) | (2, 1) => 1 | _ => 0 :=
  rfl

/-- `fig6Grid3` is a valid `PDA(3, 3, 2)` over `Fin 1`. -/
theorem isPDA_fig6Grid3 : IsPDA 3 3 2 fig6Grid3 := isPDA_ofNatGrid_small

/-- Optimal `4`-`PDA(4, 4, 2)` with empty main diagonal. -/
def fig6Grid4 : Fin 4 → Fin 4 → Option (Fin 4) :=
  ofNatGrid (s := 4) fun j k ↦ match (j.val, k.val) with
    | (0, 2) | (1, 0) | (2, 1) => 1 | (0, 3) | (3, 0) => 2
    | (1, 3) | (3, 1) => 3 | (3, 2) => 4 | _ => 0

/-- Definitional unfolding of `Papers.arxiv_2311_15178.fig6Grid4`. -/
theorem fig6Grid4_def :
    fig6Grid4 = ofNatGrid (s := 4) fun j k ↦ match (j.val, k.val) with
      | (0, 2) | (1, 0) | (2, 1) => 1 | (0, 3) | (3, 0) => 2
      | (1, 3) | (3, 1) => 3 | (3, 2) => 4 | _ => 0 :=
  rfl

/-- `fig6Grid4` is a valid `PDA(4, 4, 2)` over `Fin 4`. -/
theorem isPDA_fig6Grid4 : IsPDA 4 4 2 fig6Grid4 := isPDA_ofNatGrid_small

/-- Optimal `7`-`PDA(5, 5, 2)` with empty main diagonal. -/
def fig6Grid5 : Fin 5 → Fin 5 → Option (Fin 7) :=
  ofNatGrid (s := 7) fun j k ↦ match (j.val, k.val) with
    | (0, 2) | (1, 0) | (2, 1) => 1 | (0, 3) | (3, 0) => 2 | (1, 3) | (3, 1) => 3
    | (2, 3) | (3, 2) => 4 | (0, 4) | (4, 0) => 5 | (1, 4) | (4, 1) => 6
    | (2, 4) | (4, 2) => 7 | _ => 0

/-- Definitional unfolding of `Papers.arxiv_2311_15178.fig6Grid5`. -/
theorem fig6Grid5_def :
    fig6Grid5 = ofNatGrid (s := 7) fun j k ↦ match (j.val, k.val) with
      | (0, 2) | (1, 0) | (2, 1) => 1 | (0, 3) | (3, 0) => 2 | (1, 3) | (3, 1) => 3
      | (2, 3) | (3, 2) => 4 | (0, 4) | (4, 0) => 5 | (1, 4) | (4, 1) => 6
      | (2, 4) | (4, 2) => 7 | _ => 0 :=
  rfl

/-- `fig6Grid5` is a valid `PDA(5, 5, 2)` over `Fin 7`. -/
theorem isPDA_fig6Grid5 : IsPDA 5 5 2 fig6Grid5 := isPDA_ofNatGrid_small

/-- Recursive sequence giving the exact value of `s(F, F, 2)` for `F ≥ 3`: `1, 4, 7` at
`F = 3, 4, 5`, and `3 * F - 8 + squareTwoSeq (F - 3)` for `F ≥ 6`. -/
def squareTwoSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 4
  | 5 => 7
  | n + 6 => 3 * (n + 6) - 8 + squareTwoSeq (n + 3)

/-- Base value `squareTwoSeq 3 = 1`. -/
theorem squareTwoSeq_three : squareTwoSeq 3 = 1 :=
  rfl

/-- Base value `squareTwoSeq 4 = 4`. -/
theorem squareTwoSeq_four : squareTwoSeq 4 = 4 :=
  rfl

/-- Base value `squareTwoSeq 5 = 7`. -/
theorem squareTwoSeq_five : squareTwoSeq 5 = 7 :=
  rfl

/-- Recurrence relation `squareTwoSeq (F + 3) = 3 * (F + 3) - 8 + squareTwoSeq F` for `3 ≤ F`. -/
theorem squareTwoSeq_add_three (F : ℕ) (hF : 3 ≤ F) :
    squareTwoSeq (F + 3) = 3 * (F + 3) - 8 + squareTwoSeq F := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hF
  rfl

/-- Upper comparison `2 * squareTwoSeq F ≤ F * (F - 2)` for all `3 ≤ F`. -/
theorem two_mul_squareTwoSeq_le (F : ℕ) (hF : 3 ≤ F) :
    2 * squareTwoSeq F ≤ F * (F - 2) := by
  induction F using Nat.strongRecOn with
  | ind F ih =>
    by_cases h6 : F < 6
    · rcases (by omega : F = 3 ∨ F = 4 ∨ F = 5) with rfl | rfl | rfl <;> decide
    · have hF3 : 3 ≤ F - 3 := by omega
      have hrec : squareTwoSeq F = 3 * F - 8 + squareTwoSeq (F - 3) := by
        have := squareTwoSeq_add_three (F - 3) hF3
        rwa [Nat.sub_add_cancel (by omega : 3 ≤ F)] at this
      have hih := ih (F - 3) (by omega) hF3
      have halg : (F - 3) * (F - 3 - 2) + 2 * (3 * F - 8) + 1 = F * (F - 2) := by
        zify [(by omega : 3 ≤ F), (by omega : 2 ≤ F - 3), (by omega : 8 ≤ 3 * F),
          (by omega : 2 ≤ F)]
        ring
      omega

private def liftSquareTwo (F s : ℕ) (R : Fin F → Fin F → Option (Fin s)) :
    Fin (F + 3) → Fin (F + 3) → Option (Fin (1 + 3 * F + s)) :=
  fun j k ↦
    if hj : j.val < 3 then
      if hk : k.val < 3 then
        (fig6Grid3 ⟨j.val, hj⟩ ⟨k.val, hk⟩).map fun _ ↦ ⟨0, by omega⟩
      else
        some ⟨1 + 3 * (k.val - 3) + j.val, by omega⟩
    else
      if hk : k.val < 3 then
        some ⟨1 + 3 * (j.val - 3) + k.val, by omega⟩
      else
        (R ⟨j.val - 3, by omega⟩ ⟨k.val - 3, by omega⟩).map fun u ↦ ⟨1 + 3 * F + u.val, by omega⟩

private lemma liftSquareTwo_diag {F s : ℕ} {R : Fin F → Fin F → Option (Fin s)}
    (hdiag : ∀ i : Fin F, R i i = none) (j : Fin (F + 3)) :
    liftSquareTwo F s R j j = none := by
  dsimp only [liftSquareTwo]
  by_cases hj : j.val < 3
  · rw [dite_eq_left hj, dite_eq_left hj]
    have h0 : ∀ a : Fin 3, fig6Grid3 a a = none := by decide
    rw [h0 ⟨j.val, hj⟩]; rfl
  · rw [dite_eq_right hj, dite_eq_right hj, hdiag ⟨j.val - 3, by omega⟩]; rfl

private lemma liftSquareTwo_eq_some_zero {F s : ℕ} {R : Fin F → Fin F → Option (Fin s)}
    {j k : Fin (F + 3)} {t : Fin (1 + 3 * F + s)} (ht : t.val = 0)
    (h : liftSquareTwo F s R j k = some t) :
    ∃ (hj : j.val < 3) (hk : k.val < 3), fig6Grid3 ⟨j.val, hj⟩ ⟨k.val, hk⟩ = some 0 := by
  dsimp only [liftSquareTwo] at h
  by_cases hj : j.val < 3 <;> by_cases hk : k.val < 3
  · rw [dite_eq_left hj, dite_eq_left hk, Option.map_eq_some_iff] at h
    rcases h with ⟨a, ha, _⟩
    exact ⟨hj, hk, Subsingleton.elim a 0 ▸ ha⟩
  · rw [dite_eq_left hj, dite_eq_right hk, Option.some.injEq] at h
    have hv := congrArg Fin.val h; dsimp only at hv; omega
  · rw [dite_eq_right hj, dite_eq_left hk, Option.some.injEq] at h
    have hv := congrArg Fin.val h; dsimp only at hv; omega
  · rw [dite_eq_right hj, dite_eq_right hk, Option.map_eq_some_iff] at h
    rcases h with ⟨_, _, htu⟩
    have hv := congrArg Fin.val htu; dsimp only at hv; omega

private lemma liftSquareTwo_eq_some_mid {F s : ℕ} {R : Fin F → Fin F → Option (Fin s)}
    {j k : Fin (F + 3)} {t : Fin (1 + 3 * F + s)} (ht1 : 1 ≤ t.val) (ht2 : t.val < 1 + 3 * F)
    (h : liftSquareTwo F s R j k = some t) :
    (j.val = (t.val - 1) % 3 ∧ k.val = (t.val - 1) / 3 + 3) ∨
      (j.val = (t.val - 1) / 3 + 3 ∧ k.val = (t.val - 1) % 3) := by
  dsimp only [liftSquareTwo] at h
  by_cases hj : j.val < 3 <;> by_cases hk : k.val < 3
  · rw [dite_eq_left hj, dite_eq_left hk, Option.map_eq_some_iff] at h
    rcases h with ⟨_, _, htu⟩
    have hv := congrArg Fin.val htu; dsimp only at hv; omega
  · rw [dite_eq_left hj, dite_eq_right hk, Option.some.injEq] at h
    have hv := congrArg Fin.val h; dsimp only at hv; omega
  · rw [dite_eq_right hj, dite_eq_left hk, Option.some.injEq] at h
    have hv := congrArg Fin.val h; dsimp only at hv; omega
  · rw [dite_eq_right hj, dite_eq_right hk, Option.map_eq_some_iff] at h
    rcases h with ⟨_, _, htu⟩
    have hv := congrArg Fin.val htu; dsimp only at hv; omega

private lemma liftSquareTwo_eq_some_high {F s : ℕ} {R : Fin F → Fin F → Option (Fin s)}
    {j k : Fin (F + 3)} {t : Fin (1 + 3 * F + s)} (ht : 1 + 3 * F ≤ t.val)
    (h : liftSquareTwo F s R j k = some t) :
    ∃ (hj : ¬(j.val < 3)) (hk : ¬(k.val < 3)),
      R ⟨j.val - 3, by omega⟩ ⟨k.val - 3, by omega⟩ =
        some ⟨t.val - (1 + 3 * F), by omega⟩ := by
  dsimp only [liftSquareTwo] at h
  by_cases hj : j.val < 3 <;> by_cases hk : k.val < 3
  · rw [dite_eq_left hj, dite_eq_left hk, Option.map_eq_some_iff] at h
    rcases h with ⟨_, _, htu⟩
    have hv := congrArg Fin.val htu; dsimp only at hv; omega
  · rw [dite_eq_left hj, dite_eq_right hk, Option.some.injEq] at h
    have hv := congrArg Fin.val h; dsimp only at hv; omega
  · rw [dite_eq_right hj, dite_eq_left hk, Option.some.injEq] at h
    have hv := congrArg Fin.val h; dsimp only at hv; omega
  · rw [dite_eq_right hj, dite_eq_right hk, Option.map_eq_some_iff] at h
    rcases h with ⟨u, hu, htu⟩
    have hv := congrArg Fin.val htu; dsimp only at hv
    refine ⟨hj, hk, ?_⟩
    convert hu using 2
    exact Fin.ext (by dsimp only; omega)

private lemma isPDA_liftSquareTwo {F s : ℕ} {R : Fin F → Fin F → Option (Fin s)}
    (hR : IsPDA F F 2 R) (hdiag : ∀ i : Fin F, R i i = none) :
    IsPDA (F + 3) (F + 3) 2 (liftSquareTwo F s R) := by
  rw [isPDA_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : k.val < 3
    · have hbij :
          (Finset.univ.filter fun j : Fin (F + 3) ↦ liftSquareTwo F s R j k = none).card =
            (emptyRows fig6Grid3 ⟨k.val, hk⟩).card := by
        refine Finset.card_bij (fun j hj ↦ ⟨j.val, by
          by_contra hge
          have hnone := (Finset.mem_filter.mp hj).2
          dsimp only [liftSquareTwo] at hnone
          rw [dite_eq_right hge, dite_eq_left hk] at hnone; cases hnone⟩) ?_ ?_ ?_
        · intro j hj
          have hnone := (Finset.mem_filter.mp hj).2
          have hj3 : j.val < 3 := by
            by_contra hge
            dsimp only [liftSquareTwo] at hnone
            rw [dite_eq_right hge, dite_eq_left hk] at hnone; cases hnone
          dsimp only [liftSquareTwo] at hnone
          rw [dite_eq_left hj3, dite_eq_left hk, Option.map_eq_none_iff] at hnone
          exact mem_emptyRows.mpr hnone
        · intro j₁ _ j₂ _ heq
          exact Fin.ext (Fin.mk.inj heq)
        · intro r hr
          refine ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
          dsimp only [liftSquareTwo]
          rw [dite_eq_left r.isLt, dite_eq_left hk, mem_emptyRows.mp hr]; rfl
      rw [hbij, isPDA_fig6Grid3.card_emptyRows ⟨k.val, hk⟩]
    · have hbij :
          (Finset.univ.filter fun j : Fin (F + 3) ↦ liftSquareTwo F s R j k = none).card =
            (emptyRows R ⟨k.val - 3, by omega⟩).card := by
        refine Finset.card_bij (fun j _ ↦ ⟨j.val - 3, by omega⟩) ?_ ?_ ?_
        · intro j hj
          have hnone := (Finset.mem_filter.mp hj).2
          have hj3 : ¬(j.val < 3) := fun hlt ↦ by
            dsimp only [liftSquareTwo] at hnone
            rw [dite_eq_left hlt, dite_eq_right hk] at hnone; cases hnone
          dsimp only [liftSquareTwo] at hnone
          rw [dite_eq_right hj3, dite_eq_right hk, Option.map_eq_none_iff] at hnone
          exact mem_emptyRows.mpr hnone
        · intro j₁ hj₁ j₂ hj₂ heq
          have hj₁3 : ¬(j₁.val < 3) := fun hlt ↦ by
            have hnone := (Finset.mem_filter.mp hj₁).2
            dsimp only [liftSquareTwo] at hnone
            rw [dite_eq_left hlt, dite_eq_right hk] at hnone; cases hnone
          have hj₂3 : ¬(j₂.val < 3) := fun hlt ↦ by
            have hnone := (Finset.mem_filter.mp hj₂).2
            dsimp only [liftSquareTwo] at hnone
            rw [dite_eq_left hlt, dite_eq_right hk] at hnone; cases hnone
          have hv := Fin.mk.inj heq
          exact Fin.ext (by omega)
        · intro r hr
          refine ⟨⟨r.val + 3, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Fin.ext (by dsimp only; omega)⟩
          dsimp only [liftSquareTwo]
          rw [dite_eq_right (by omega : ¬(r.val + 3 < 3)), dite_eq_right hk]
          have hsub : (⟨r.val + 3 - 3, by omega⟩ : Fin F) = r := Fin.ext (by dsimp only; omega)
          rw [hsub, mem_emptyRows.mp hr]; rfl
      rw [hbij, hR.card_emptyRows ⟨k.val - 3, by omega⟩]
  · intro j k₁ k₂ t h₁ h₂
    rcases (by omega : t.val = 0 ∨ (1 ≤ t.val ∧ t.val < 1 + 3 * F) ∨ 1 + 3 * F ≤ t.val)
      with ht0 | ⟨ht1, ht2⟩ | hthi
    · obtain ⟨hj, hk₁, ha₁⟩ := liftSquareTwo_eq_some_zero ht0 h₁
      obtain ⟨_, hk₂, ha₂⟩ := liftSquareTwo_eq_some_zero ht0 h₂
      exact Fin.ext (Fin.mk.inj (isPDA_fig6Grid3.row_inj ha₁ ha₂))
    · have hp₁ := liftSquareTwo_eq_some_mid ht1 ht2 h₁
      have hp₂ := liftSquareTwo_eq_some_mid ht1 ht2 h₂
      exact Fin.ext (by omega)
    · obtain ⟨hj, hk₁, ha₁⟩ := liftSquareTwo_eq_some_high hthi h₁
      obtain ⟨_, hk₂, ha₂⟩ := liftSquareTwo_eq_some_high hthi h₂
      have hcol := Fin.mk.inj (hR.row_inj ha₁ ha₂)
      exact Fin.ext (by omega)
  · intro k j₁ j₂ t h₁ h₂
    rcases (by omega : t.val = 0 ∨ (1 ≤ t.val ∧ t.val < 1 + 3 * F) ∨ 1 + 3 * F ≤ t.val)
      with ht0 | ⟨ht1, ht2⟩ | hthi
    · obtain ⟨hj₁, hk, ha₁⟩ := liftSquareTwo_eq_some_zero ht0 h₁
      obtain ⟨hj₂, _, ha₂⟩ := liftSquareTwo_eq_some_zero ht0 h₂
      exact Fin.ext (Fin.mk.inj (isPDA_fig6Grid3.col_inj ha₁ ha₂))
    · have hp₁ := liftSquareTwo_eq_some_mid ht1 ht2 h₁
      have hp₂ := liftSquareTwo_eq_some_mid ht1 ht2 h₂
      exact Fin.ext (by omega)
    · obtain ⟨hj₁, hk, ha₁⟩ := liftSquareTwo_eq_some_high hthi h₁
      obtain ⟨hj₂, _, ha₂⟩ := liftSquareTwo_eq_some_high hthi h₂
      have hrow := Fin.mk.inj (hR.col_inj ha₁ ha₂)
      exact Fin.ext (by omega)
  · intro j₁ j₂ k₁ k₂ t hne h₁ h₂
    rcases (by omega : t.val = 0 ∨ (1 ≤ t.val ∧ t.val < 1 + 3 * F) ∨ 1 + 3 * F ≤ t.val)
      with ht0 | ⟨ht1, ht2⟩ | hthi
    · obtain ⟨hj₁, hk₁, ha₁⟩ := liftSquareTwo_eq_some_zero ht0 h₁
      obtain ⟨hj₂, hk₂, ha₂⟩ := liftSquareTwo_eq_some_zero ht0 h₂
      have hne' : ((⟨j₁.val, hj₁⟩ : Fin 3), (⟨k₁.val, hk₁⟩ : Fin 3)) ≠
          (⟨j₂.val, hj₂⟩, ⟨k₂.val, hk₂⟩) := by
        intro h; rcases Prod.mk.inj h with ⟨hj, hk⟩
        exact hne (Prod.ext (Fin.ext (Fin.mk.inj hj)) (Fin.ext (Fin.mk.inj hk)))
      obtain ⟨hl, hr⟩ := isPDA_fig6Grid3.rect_empty hne' ha₁ ha₂
      dsimp only [liftSquareTwo]
      rw [dite_eq_left hj₁, dite_eq_left hk₂, dite_eq_left hj₂, dite_eq_left hk₁, hl, hr]
      exact ⟨rfl, rfl⟩
    · have hp₁ := liftSquareTwo_eq_some_mid ht1 ht2 h₁
      have hp₂ := liftSquareTwo_eq_some_mid ht1 ht2 h₂
      have hnot : ¬(j₁.val = j₂.val ∧ k₁.val = k₂.val) := fun ⟨hj, hk⟩ ↦
        hne (Prod.ext (Fin.ext hj) (Fin.ext hk))
      have hjk1 : j₁ = k₂ := Fin.ext (by omega)
      have hjk2 : j₂ = k₁ := Fin.ext (by omega)
      rw [hjk1, hjk2]
      exact ⟨liftSquareTwo_diag hdiag k₂, liftSquareTwo_diag hdiag k₁⟩
    · obtain ⟨hj₁, hk₁, ha₁⟩ := liftSquareTwo_eq_some_high hthi h₁
      obtain ⟨hj₂, hk₂, ha₂⟩ := liftSquareTwo_eq_some_high hthi h₂
      have hne' : ((⟨j₁.val - 3, by omega⟩ : Fin F), (⟨k₁.val - 3, by omega⟩ : Fin F)) ≠
          (⟨j₂.val - 3, by omega⟩, ⟨k₂.val - 3, by omega⟩) := by
        intro h; rcases Prod.mk.inj h with ⟨hj, hk⟩
        have hvj := Fin.mk.inj hj; have hvk := Fin.mk.inj hk
        have hj_eq : j₁ = j₂ := Fin.ext (by omega)
        have hk_eq : k₁ = k₂ := Fin.ext (by omega)
        exact hne (Prod.ext hj_eq hk_eq)
      obtain ⟨hl, hr⟩ := hR.rect_empty hne' ha₁ ha₂
      dsimp only [liftSquareTwo]
      rw [dite_eq_right hj₁, dite_eq_right hk₂, dite_eq_right hj₂, dite_eq_right hk₁, hl, hr]
      exact ⟨rfl, rfl⟩

/-- For every `F ≥ 3`, there exists a `PDA(F, F, 2)` over `Fin (squareTwoSeq F)` whose main
diagonal is completely empty. -/
theorem exists_pda_square_two_emptyDiag (F : ℕ) (hF : 3 ≤ F) :
    ∃ R : Fin F → Fin F → Option (Fin (squareTwoSeq F)),
      IsPDA F F 2 R ∧ ∀ j : Fin F, R j j = none := by
  induction F using Nat.strongRecOn with
  | ind F ih =>
    by_cases h6 : F < 6
    · have hd3 : ∀ j : Fin 3, fig6Grid3 j j = none := by decide
      have hd4 : ∀ j : Fin 4, fig6Grid4 j j = none := by decide
      have hd5 : ∀ j : Fin 5, fig6Grid5 j j = none := by decide
      rcases (by omega : F = 3 ∨ F = 4 ∨ F = 5) with rfl | rfl | rfl
      · exact ⟨fig6Grid3, isPDA_fig6Grid3, hd3⟩
      · exact ⟨fig6Grid4, isPDA_fig6Grid4, hd4⟩
      · exact ⟨fig6Grid5, isPDA_fig6Grid5, hd5⟩
    · have hF3 : 3 ≤ F - 3 := by omega
      obtain ⟨R, hR, hdiag⟩ := ih (F - 3) (by omega) hF3
      have hcard : 1 + 3 * (F - 3) + squareTwoSeq (F - 3) = squareTwoSeq F := by
        have hrec := squareTwoSeq_add_three (F - 3) hF3
        rw [Nat.sub_add_cancel (by omega : 3 ≤ F)] at hrec
        omega
      let eSym : Fin (1 + 3 * (F - 3) + squareTwoSeq (F - 3)) ↪ Fin (squareTwoSeq F) :=
        (finCongr hcard).toEmbedding
      let R' := mapSymbols eSym (liftSquareTwo (F - 3) (squareTwoSeq (F - 3)) R)
      have hR' : IsPDA (F - 3 + 3) (F - 3 + 3) 2 R' :=
        (isPDA_liftSquareTwo hR hdiag).mapSymbols eSym
      have hF_eq : F - 3 + 3 = F := Nat.sub_add_cancel (by omega)
      refine ⟨castArray hF_eq hF_eq R', isPDA_castArray hF_eq hF_eq rfl hR', fun j ↦ ?_⟩
      dsimp only [castArray, R', mapSymbols_apply]
      rw [liftSquareTwo_diag hdiag]
      rfl

private def IsPartialPDA (F K Z : ℕ) {S : Type*} (R : Fin F → Fin K → Option S) : Prop :=
  (∀ k : Fin K, (emptyRows R k).card ≤ Z) ∧
  (∀ j : Fin F, ∀ k₁ k₂ : Fin K, ∀ t : S, R j k₁ = some t → R j k₂ = some t → k₁ = k₂) ∧
  (∀ k : Fin K, ∀ j₁ j₂ : Fin F, ∀ t : S, R j₁ k = some t → R j₂ k = some t → j₁ = j₂) ∧
  (∀ j₁ j₂ : Fin F, ∀ k₁ k₂ : Fin K, ∀ t : S,
    (j₁, k₁) ≠ (j₂, k₂) → R j₁ k₁ = some t → R j₂ k₂ = some t →
      R j₁ k₂ = none ∧ R j₂ k₁ = none)

private lemma isPartialPDA_of_isPDA {F K Z : ℕ} {S : Type*} {R : Fin F → Fin K → Option S}
    (hR : IsPDA F K Z R) : IsPartialPDA F K Z R :=
  ⟨fun k ↦ (hR.card_emptyRows k).le, hR.2.1, hR.2.2.1, hR.2.2.2⟩

private lemma partial_card_symRows {F K Z : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} (hR : IsPartialPDA F K Z R) (t : S) :
    (symRows R t).card = symFreq R t := by
  let P : Finset (Fin F × Fin K) :=
    (Finset.univ (α := Fin F × Fin K)).filter fun p ↦ R p.1 p.2 = some t
  have hinj : Set.InjOn Prod.fst (P : Set (Fin F × Fin K)) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext heq (hR.2.1 _ _ _ _ hp₁.2 (heq ▸ hp₂.2))
  have himg : P.image Prod.fst = symRows R t := by ext j; simp [P, mem_symRows]
  rw [← himg, Finset.card_image_of_injOn hinj, symFreq_def]

private lemma partial_card_symCols {F K Z : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} (hR : IsPartialPDA F K Z R) (t : S) :
    (symCols R t).card = symFreq R t := by
  let P : Finset (Fin F × Fin K) :=
    (Finset.univ (α := Fin F × Fin K)).filter fun p ↦ R p.1 p.2 = some t
  have hinj : Set.InjOn Prod.snd (P : Set (Fin F × Fin K)) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext (hR.2.2.1 _ _ _ _ hp₁.2 (heq ▸ hp₂.2)) heq
  have himg : P.image Prod.snd = symCols R t := by ext k; simp [P, mem_symCols]
  rw [← himg, Finset.card_image_of_injOn hinj, symFreq_def]

private lemma partial_symFreq_le {F K Z : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} (hR : IsPartialPDA F K Z R) (t : S) :
    symFreq R t ≤ Z + 1 := by
  let P : Finset (Fin F × Fin K) :=
    (Finset.univ (α := Fin F × Fin K)).filter fun p ↦ R p.1 p.2 = some t
  rw [symFreq_def]
  change P.card ≤ Z + 1
  by_cases hne : P.Nonempty
  · rcases hne with ⟨⟨j₀, k₀⟩, hp₀⟩
    have hj₀k₀ : R j₀ k₀ = some t := (Finset.mem_filter.mp hp₀).2
    let P' : Finset (Fin F × Fin K) := P.erase (j₀, k₀)
    have hcard : P.card = P'.card + 1 := (Finset.card_erase_add_one hp₀).symm
    have hinj : Set.InjOn Prod.fst (P' : Set (Fin F × Fin K)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hp₁' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hp₁)
      have hp₂' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hp₂)
      exact Prod.ext heq (hR.2.1 _ _ _ _ hp₁'.2 (heq ▸ hp₂'.2))
    have hsub : P'.image Prod.fst ⊆ emptyRows R k₀ := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨⟨j', k'⟩, hp', rfl⟩
      rcases Finset.mem_erase.mp hp' with ⟨hne_pair, hp_mem⟩
      exact mem_emptyRows.mpr (hR.2.2.2 _ _ _ _ _ hne_pair (Finset.mem_filter.mp hp_mem).2 hj₀k₀).1
    have hle : P'.card ≤ Z := by
      calc
        P'.card = (P'.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (emptyRows R k₀).card := Finset.card_le_card hsub
        _ ≤ Z := hR.1 k₀
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma partial_square_two_le_card (F : ℕ) (hF : 3 ≤ F) :
    ∀ {S : Type*} [Fintype S] {R : Fin F → Fin F → Option S},
      IsPartialPDA F F 2 R → squareTwoSeq F ≤ Fintype.card S := by
  induction F using Nat.strongRecOn with
  | ind F ih =>
    intro S _ R hR
    classical
    by_cases hex : ∃ t₀ : S, symFreq R t₀ = 3
    · obtain ⟨t₀, ht₀⟩ := hex
      let R₀ : Finset (Fin F) := symRows R t₀
      let C₀ : Finset (Fin F) := symCols R t₀
      let OutR : Finset (Fin F) := Finset.univ \ R₀
      let OutC : Finset (Fin F) := Finset.univ \ C₀
      have hR₀_card : R₀.card = 3 := (partial_card_symRows hR t₀).trans ht₀
      have hC₀_card : C₀.card = 3 := (partial_card_symCols hR t₀).trans ht₀
      have hOutR_card : OutR.card = F - 3 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hR₀_card]
      have hOutC_card : OutC.card = F - 3 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hC₀_card]
      have hcol_emp : ∀ k ∈ C₀, emptyRows R k ⊆ R₀ := by
        intro k hk
        obtain ⟨j₀, hj₀⟩ := mem_symCols.mp hk
        have hj₀_mem : j₀ ∈ R₀ := mem_symRows.mpr ⟨k, hj₀⟩
        have hsub : R₀.erase j₀ ⊆ emptyRows R k := by
          intro r hr
          rcases Finset.mem_erase.mp hr with ⟨hne, hr_in⟩
          obtain ⟨c, hc⟩ := mem_symRows.mp hr_in
          exact mem_emptyRows.mpr
            (hR.2.2.2 _ _ _ _ _ (fun h ↦ hne (Prod.mk.inj h).1) hc hj₀).1
        have hcard_er : (R₀.erase j₀).card = 2 := by
          rw [Finset.card_erase_of_mem hj₀_mem, hR₀_card]
        have heq : R₀.erase j₀ = emptyRows R k :=
          Finset.eq_of_subset_of_card_le hsub ((hR.1 k).trans hcard_er.symm.le)
        exact heq ▸ Finset.erase_subset j₀ R₀
      have hA_filled : ∀ p ∈ OutR ×ˢ C₀, (R p.1 p.2).isSome := by
        rintro ⟨j, k⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hj_out, hk_in⟩
        rw [Option.isSome_iff_ne_none]
        intro hnone
        exact (Finset.mem_sdiff.mp hj_out).2 (hcol_emp k hk_in (mem_emptyRows.mpr hnone))
      let fA : {p : Fin F × Fin F // p ∈ OutR ×ˢ C₀} → S :=
        fun p ↦ Option.get (R p.val.1 p.val.2) (hA_filled p.val p.prop)
      have hfA_eq : ∀ p : {p : Fin F × Fin F // p ∈ OutR ×ˢ C₀},
          R p.val.1 p.val.2 = some (fA p) :=
        fun p ↦ (Option.some_get (hA_filled p.val p.prop)).symm
      have hfA_inj : Function.Injective fA := by
        intro p₁ p₂ heq
        by_contra hne
        have hne_val : p₁.val ≠ p₂.val := fun h ↦ hne (Subtype.ext h)
        have hnone := (hR.2.2.2 _ _ _ _ _ hne_val (hfA_eq p₁) (heq ▸ hfA_eq p₂)).1
        have hmem : (p₁.val.1, p₂.val.2) ∈ OutR ×ˢ C₀ :=
          Finset.mem_product.mpr ⟨(Finset.mem_product.mp p₁.prop).1,
            (Finset.mem_product.mp p₂.prop).2⟩
        have hsome := hA_filled _ hmem
        rw [hnone] at hsome
        cases hsome
      let S_A : Finset S := Finset.univ.image fA
      have hSA_card : S_A.card = 3 * (F - 3) := by
        rw [Finset.card_image_of_injective _ hfA_inj, Finset.card_univ, Fintype.card_coe,
          Finset.card_product, hOutR_card, hC₀_card, Nat.mul_comm]
      have ht₀_not_SA : t₀ ∉ S_A := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨p, _, hp_eq⟩
        have hR_eq : R p.val.1 p.val.2 = some t₀ := hp_eq ▸ hfA_eq p
        exact (Finset.mem_sdiff.mp (Finset.mem_product.mp p.prop).1).2
          (mem_symRows.mpr ⟨p.val.2, hR_eq⟩)
      let Used0 : Finset S := insert t₀ S_A
      have hUsed0_card : Used0.card = 1 + 3 * (F - 3) := by
        rw [Finset.card_insert_of_notMem ht₀_not_SA, hSA_card]; omega
      have hUsed0_le : 1 + 3 * (F - 3) ≤ Fintype.card S :=
        hUsed0_card ▸ Finset.card_le_univ Used0
      by_cases h6 : F < 6
      · rcases (by omega : F = 3 ∨ F = 4 ∨ F = 5) with rfl | rfl | rfl
        · exact hUsed0_le
        · exact hUsed0_le
        · exact hUsed0_le
      · have hF3 : 3 ≤ F - 3 := by omega
        let eRow : Fin (F - 3) ≃ {j : Fin F // j ∈ OutR} :=
          (finCongr hOutR_card.symm).trans OutR.equivFin.symm
        let eCol : Fin (F - 3) ≃ {k : Fin F // k ∈ OutC} :=
          (finCongr hOutC_card.symm).trans OutC.equivFin.symm
        have hC_disj : ∀ (j k : Fin (F - 3)) (u : S),
            R (eRow j).val (eCol k).val = some u → u ∉ Used0 := by
          intro j k u hjk hu
          rcases Finset.mem_insert.mp hu with rfl | huA
          · exact (Finset.mem_sdiff.mp (eRow j).prop).2 (mem_symRows.mpr ⟨(eCol k).val, hjk⟩)
          · rcases Finset.mem_image.mp huA with ⟨p, _, rfl⟩
            have hne_pair : (p.val.1, p.val.2) ≠ ((eRow j).val, (eCol k).val) := by
              intro h
              have hk_eq := (Prod.mk.inj h).2
              exact (Finset.mem_sdiff.mp (eCol k).prop).2
                (hk_eq ▸ (Finset.mem_product.mp p.prop).2)
            have hnone := (hR.2.2.2 _ _ _ _ _ hne_pair (hfA_eq p) hjk).2
            have hmem : ((eRow j).val, p.val.2) ∈ OutR ×ˢ C₀ :=
              Finset.mem_product.mpr ⟨(eRow j).prop, (Finset.mem_product.mp p.prop).2⟩
            have hsome := hA_filled _ hmem
            rw [hnone] at hsome
            cases hsome
        let R' : Fin (F - 3) → Fin (F - 3) → Option {u : S // u ∉ Used0} :=
          fun j k ↦
            match h : R (eRow j).val (eCol k).val with
            | none => none
            | some u => if hu : u ∉ Used0 then some ⟨u, hu⟩ else none
        have hR'_none : ∀ j k, R' j k = none ↔ R (eRow j).val (eCol k).val = none := by
          intro j k
          dsimp only [R']
          split
          · next h => simp [h]
          · next u h =>
            rw [dite_eq_left (hC_disj j k u h)]
            simp [h]
        have hR'_some : ∀ j k (u : {u : S // u ∉ Used0}),
            R' j k = some u ↔ R (eRow j).val (eCol k).val = some u.val := by
          intro j k u
          dsimp only [R']
          split
          · next h => simp [h]
          · next v h =>
            rw [dite_eq_left (hC_disj j k v h)]
            simp [h, Subtype.ext_iff]
        have hR' : IsPartialPDA (F - 3) (F - 3) 2 R' := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro k
            have hle : (emptyRows R' k).card ≤ (emptyRows R (eCol k).val).card := by
              refine Finset.card_le_card_of_injOn (fun j ↦ (eRow j).val) ?_ ?_
              · intro j hj
                rw [Finset.mem_coe, mem_emptyRows] at hj ⊢
                exact (hR'_none j k).mp hj
              · intro j₁ _ j₂ _ heq
                exact eRow.injective (Subtype.ext heq)
            exact hle.trans (hR.1 (eCol k).val)
          · intro j k₁ k₂ u h₁ h₂
            exact eCol.injective (Subtype.ext
              (hR.2.1 _ _ _ _ ((hR'_some j k₁ u).mp h₁) ((hR'_some j k₂ u).mp h₂)))
          · intro k j₁ j₂ u h₁ h₂
            exact eRow.injective (Subtype.ext
              (hR.2.2.1 _ _ _ _ ((hR'_some j₁ k u).mp h₁) ((hR'_some j₂ k u).mp h₂)))
          · intro j₁ j₂ k₁ k₂ u hne h₁ h₂
            have hne' : ((eRow j₁).val, (eCol k₁).val) ≠ ((eRow j₂).val, (eCol k₂).val) := by
              intro h
              rcases Prod.mk.inj h with ⟨hj, hk⟩
              exact hne
                (Prod.ext (eRow.injective (Subtype.ext hj)) (eCol.injective (Subtype.ext hk)))
            obtain ⟨hl, hr⟩ :=
              hR.2.2.2 _ _ _ _ _ hne' ((hR'_some j₁ k₁ u).mp h₁) ((hR'_some j₂ k₂ u).mp h₂)
            exact ⟨(hR'_none j₁ k₂).mpr hl, (hR'_none j₂ k₁).mpr hr⟩
        have hih := ih (F - 3) (by omega) hF3 hR'
        have hcard_rem : Fintype.card {u : S // u ∉ Used0} = Fintype.card S - Used0.card := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe]
        rw [hcard_rem, hUsed0_card] at hih
        have hrec := squareTwoSeq_add_three (F - 3) hF3
        rw [Nat.sub_add_cancel (by omega : 3 ≤ F)] at hrec
        omega
    · push Not at hex
      have hle2 : ∀ t : S, symFreq R t ≤ 2 := fun t ↦ by
        have := partial_symFreq_le hR t
        have := hex t
        omega
      let Filled : Finset (Fin F × Fin F) :=
        (Finset.univ (α := Fin F × Fin F)).filter fun p ↦ (R p.1 p.2).isSome
      have hFilled_ge : F * (F - 2) ≤ Filled.card := by
        have hfib : Filled.card = ∑ k : Fin F, (Filled.filter fun p ↦ p.2 = k).card :=
          Finset.card_eq_sum_card_fiberwise fun p _ ↦ Finset.mem_univ p.2
        have hcol : ∀ k : Fin F, F - 2 ≤ (Filled.filter fun p ↦ p.2 = k).card := by
          intro k
          have hbij :
              (Filled.filter fun p ↦ p.2 = k).card =
                (Finset.univ.filter fun j : Fin F ↦ (R j k).isSome).card := by
            refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
            · intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hpF, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpF).2⟩
            · intro p₁ hp₁ p₂ hp₂ heq
              exact Prod.ext heq
                ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
            · intro j hj
              exact ⟨(j, k), Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩, rfl⟩
          have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin F)))
            fun j : Fin F ↦ (R j k).isNone
          have hneg :
              (Finset.univ.filter fun j : Fin F ↦ ¬(R j k).isNone) =
                (Finset.univ.filter fun j : Fin F ↦ (R j k).isSome) := by
            ext j; simp [Option.isSome_iff_ne_none, Option.isNone_iff_eq_none]
          rw [hneg, Finset.card_univ, Fintype.card_fin] at hsum
          have hemp := hR.1 k
          rw [emptyRows_def] at hemp
          rw [hbij]; omega
        calc
          F * (F - 2) = ∑ _k : Fin F, (F - 2) := by simp
          _ ≤ ∑ k : Fin F, (Filled.filter fun p ↦ p.2 = k).card :=
            Finset.sum_le_sum fun k _ ↦ hcol k
          _ = Filled.card := hfib.symm
      have hFilled_le : Filled.card ≤ 2 * Fintype.card S := by
        have hmaps : ∀ p ∈ Filled, R p.1 p.2 ∈ (Finset.univ : Finset S).image some := by
          intro p hp
          rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hp).2 with ⟨t, ht⟩
          exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht.symm⟩
        have hsum : Filled.card = ∑ t : S, symFreq R t := by
          rw [Finset.card_eq_sum_card_fiberwise hmaps,
            Finset.sum_image fun _ _ _ _ h ↦ Option.some.inj h]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hfilt : (Filled.filter fun p ↦ R p.1 p.2 = some t) =
              ((Finset.univ (α := Fin F × Fin F)).filter fun p ↦ R p.1 p.2 = some t) := by
            ext p
            simp only [Filled, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
            intro hp; simp [hp]
          rw [hfilt, symFreq_def]
        calc
          Filled.card = ∑ t : S, symFreq R t := hsum
          _ ≤ ∑ _t : S, 2 := Finset.sum_le_sum fun t _ ↦ hle2 t
          _ = 2 * Fintype.card S := by simp [Nat.mul_comm]
      have hsq := two_mul_squareTwoSeq_le F hF
      omega

/-- Exact value `s(F, F, 2) = squareTwoSeq F` for every `F ≥ 3`. -/
theorem minPackets_square_two_eq (F : ℕ) (hF : 3 ≤ F) :
    minPackets F F 2 (by omega) = squareTwoSeq F := by
  apply le_antisymm
  · obtain ⟨R, hR, _⟩ := exists_pda_square_two_emptyDiag F hF
    simpa using minPackets_le_of_isPDA (by omega) hR
  · refine le_minPackets (by omega) fun s ⟨R, hR⟩ ↦ ?_
    simpa using partial_square_two_le_card F hF (isPartialPDA_of_isPDA hR)

/-- Exact minimum packet count `s(3, 3, 2) = 1`. -/
theorem minPackets_three_three_two : minPackets 3 3 2 (by decide) = 1 :=
  minPackets_square_two_eq 3 (by decide)

/-- Exact minimum packet count `s(5, 5, 2) = 7`. -/
theorem minPackets_five_five_two : minPackets 5 5 2 (by decide) = 7 :=
  minPackets_square_two_eq 5 (by decide)

/-- Small square cases `s(3, 3, 2) = 1`, `s(4, 4, 2) = 4`, and `s(5, 5, 2) = 7`. -/
theorem minPackets_square_two_small :
    minPackets 3 3 2 (by decide) = 1 ∧
      minPackets 4 4 2 (by decide) = 4 ∧
      minPackets 5 5 2 (by decide) = 7 :=
  ⟨minPackets_three_three_two, minPackets_four_four_two, minPackets_five_five_two⟩

/-- Recursive formula `s(F, F, 2) = 3 * F - 8 + s(F - 3, F - 3, 2)` for all `F ≥ 6`. -/
theorem minPackets_square_two_rec (F : ℕ) (hF : 6 ≤ F) :
    minPackets F F 2 (by omega) =
      3 * F - 8 + minPackets (F - 3) (F - 3) 2 (by omega) := by
  rw [minPackets_square_two_eq F (by omega), minPackets_square_two_eq (F - 3) (by omega)]
  have hrec := squareTwoSeq_add_three (F - 3) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 3 ≤ F)] at hrec

end SquareTwoRecursion

section SixBySix

private lemma isPDA_ofNatGrid_six {K Z s : ℕ} {g : Fin 6 → Fin K → ℕ}
    (hg : ∀ j k, g j k ≤ s := by decide)
    (hcol : ∀ k : Fin K, (Finset.univ.filter fun j : Fin 6 ↦ g j k = 0).card = Z := by decide)
    (hrow : ∀ j : Fin 6, ∀ k₁ : Fin K, g j k₁ ≠ 0 →
      ∀ k₂ : Fin K, g j k₁ = g j k₂ → k₁ = k₂ := by decide)
    (hcol_inj : ∀ k : Fin K, ∀ j₁ : Fin 6, g j₁ k ≠ 0 →
      ∀ j₂ : Fin 6, g j₁ k = g j₂ k → j₁ = j₂ := by decide)
    (h0 : ∀ k₁ : Fin K, g 0 k₁ ≠ 0 → ∀ j₂ : Fin 6, ∀ k₂ : Fin K,
      g 0 k₁ = g j₂ k₂ → (0, k₁) ≠ (j₂, k₂) → g 0 k₂ = 0 ∧ g j₂ k₁ = 0 := by decide)
    (h1 : ∀ k₁ : Fin K, g 1 k₁ ≠ 0 → ∀ j₂ : Fin 6, ∀ k₂ : Fin K,
      g 1 k₁ = g j₂ k₂ → (1, k₁) ≠ (j₂, k₂) → g 1 k₂ = 0 ∧ g j₂ k₁ = 0 := by decide)
    (h2 : ∀ k₁ : Fin K, g 2 k₁ ≠ 0 → ∀ j₂ : Fin 6, ∀ k₂ : Fin K,
      g 2 k₁ = g j₂ k₂ → (2, k₁) ≠ (j₂, k₂) → g 2 k₂ = 0 ∧ g j₂ k₁ = 0 := by decide)
    (h3 : ∀ k₁ : Fin K, g 3 k₁ ≠ 0 → ∀ j₂ : Fin 6, ∀ k₂ : Fin K,
      g 3 k₁ = g j₂ k₂ → (3, k₁) ≠ (j₂, k₂) → g 3 k₂ = 0 ∧ g j₂ k₁ = 0 := by decide)
    (h4 : ∀ k₁ : Fin K, g 4 k₁ ≠ 0 → ∀ j₂ : Fin 6, ∀ k₂ : Fin K,
      g 4 k₁ = g j₂ k₂ → (4, k₁) ≠ (j₂, k₂) → g 4 k₂ = 0 ∧ g j₂ k₁ = 0 := by decide)
    (h5 : ∀ k₁ : Fin K, g 5 k₁ ≠ 0 → ∀ j₂ : Fin 6, ∀ k₂ : Fin K,
      g 5 k₁ = g j₂ k₂ → (5, k₁) ≠ (j₂, k₂) → g 5 k₂ = 0 ∧ g j₂ k₁ = 0 := by decide) :
    IsPDA 6 K Z (ofNatGrid (s := s) g) := by
  rw [isPDA_ofNatGrid_iff hg]
  refine ⟨hcol, hrow, hcol_inj, fun j₁ ↦ ?_⟩
  rcases j₁ with ⟨_ | _ | _ | _ | _ | _ | _, hj₁⟩
  exacts [h0, h1, h2, h3, h4, h5, by omega]

/-- Optimal `11`-`PDA(6, 6, 2)` array. -/
def fig7Grid662 : Fin 6 → Fin 6 → Option (Fin 11) :=
  ofNatGrid (s := 11) fun j k ↦ match (j.val, k.val) with
    | (0, 2) | (1, 0) | (2, 1) => 1 | (0, 3) | (3, 0) => 2 | (1, 3) | (3, 1) => 3
    | (2, 3) | (3, 2) => 4 | (0, 4) | (4, 0) => 5 | (1, 4) | (4, 1) => 6
    | (2, 4) | (4, 2) => 7 | (0, 5) | (5, 0) => 8 | (1, 5) | (5, 1) => 9
    | (2, 5) | (5, 2) => 10 | (3, 4) | (4, 5) | (5, 3) => 11 | _ => 0

/-- Definitional unfolding of `Papers.arxiv_2311_15178.fig7Grid662`. -/
theorem fig7Grid662_def :
    fig7Grid662 = ofNatGrid (s := 11) fun j k ↦ match (j.val, k.val) with
      | (0, 2) | (1, 0) | (2, 1) => 1 | (0, 3) | (3, 0) => 2 | (1, 3) | (3, 1) => 3
      | (2, 3) | (3, 2) => 4 | (0, 4) | (4, 0) => 5 | (1, 4) | (4, 1) => 6
      | (2, 4) | (4, 2) => 7 | (0, 5) | (5, 0) => 8 | (1, 5) | (5, 1) => 9
      | (2, 5) | (5, 2) => 10 | (3, 4) | (4, 5) | (5, 3) => 11 | _ => 0 :=
  rfl

/-- `fig7Grid662` is a valid `PDA(6, 6, 2)` over `Fin 11`. -/
theorem isPDA_fig7Grid662 : IsPDA 6 6 2 fig7Grid662 := isPDA_ofNatGrid_six

/-- Optimal `6`-`PDA(6, 6, 3)` array. -/
def fig7Grid663 : Fin 6 → Fin 6 → Option (Fin 6) :=
  ofNatGrid (s := 6) fun j k ↦ match (j.val, k.val) with
    | (0, 0) | (1, 1) | (2, 2) => 1 | (0, 3) | (3, 2) | (4, 1) => 2
    | (0, 4) | (1, 5) | (5, 2) => 3 | (1, 3) | (2, 4) | (4, 0) => 4
    | (3, 4) | (4, 5) | (5, 3) => 5 | (2, 5) | (3, 0) | (5, 1) => 6 | _ => 0

/-- Definitional unfolding of `Papers.arxiv_2311_15178.fig7Grid663`. -/
theorem fig7Grid663_def :
    fig7Grid663 = ofNatGrid (s := 6) fun j k ↦ match (j.val, k.val) with
      | (0, 0) | (1, 1) | (2, 2) => 1 | (0, 3) | (3, 2) | (4, 1) => 2
      | (0, 4) | (1, 5) | (5, 2) => 3 | (1, 3) | (2, 4) | (4, 0) => 4
      | (3, 4) | (4, 5) | (5, 3) => 5 | (2, 5) | (3, 0) | (5, 1) => 6 | _ => 0 :=
  rfl

/-- `fig7Grid663` is a valid `PDA(6, 6, 3)` over `Fin 6`. -/
theorem isPDA_fig7Grid663 : IsPDA 6 6 3 fig7Grid663 := isPDA_ofNatGrid_six

/-- Exact minimum packet count `s(6, 6, 1) = 15`. -/
theorem minPackets_six_six_one : minPackets 6 6 1 (by decide) = 15 :=
  minPackets_diag_one 6 (by decide)

/-- Exact minimum packet count `s(6, 6, 2) = 11`. -/
theorem minPackets_six_six_two : minPackets 6 6 2 (by decide) = 11 :=
  minPackets_square_two_eq 6 (by decide)

/-- Exact minimum packet count `s(6, 6, 3) = 6`. -/
theorem minPackets_six_six_three : minPackets 6 6 3 (by decide) = 6 := by
  apply le_antisymm
  · simpa using minPackets_le_of_isPDA (by decide) isPDA_fig7Grid663
  · refine le_minPackets (by decide) fun s ⟨R, hR⟩ ↦ ?_
    by_cases h4 : ∃ t : Fin s, symFreq R t = 4
    · obtain ⟨t, ht⟩ := h4
      have hred := card_ge_succ_minPackets_of_symFreq hR ht (by decide)
      change 1 + minPackets 2 4 0 (by decide) ≤ Fintype.card (Fin s) at hred
      rw [minPackets_zero, Fintype.card_fin] at hred; omega
    · push Not at h4
      have hmul := card_ge_of_all_symFreq_le (d := 3) hR (by decide) fun t _ ↦ by
        have := symFreq_le_succ_empty hR t; have := h4 t; omega
      rw [Fintype.card_fin] at hmul; omega

/-- Exact minimum packet count `s(6, 6, 4) = 3`. -/
theorem minPackets_six_six_four : minPackets 6 6 4 (by decide) = 3 :=
  minPackets_three_mul 2 (by decide)

/-- Exact minimum packet count `s(6, 6, 5) = 1`. -/
theorem minPackets_six_six_five : minPackets 6 6 5 (by decide) = 1 :=
  minPackets_sub_one 6 6 (by decide)

/-- Complete determination of `s(6, 6, Z)` for `1 ≤ Z ≤ 5`. -/
theorem minPackets_six_six :
    minPackets 6 6 1 (by decide) = 15 ∧ minPackets 6 6 2 (by decide) = 11 ∧
      minPackets 6 6 3 (by decide) = 6 ∧ minPackets 6 6 4 (by decide) = 3 ∧
      minPackets 6 6 5 (by decide) = 1 :=
  ⟨minPackets_six_six_one, minPackets_six_six_two, minPackets_six_six_three,
    minPackets_six_six_four, minPackets_six_six_five⟩

end SixBySix

section SevenBySeven

private lemma isPDA_ofNatGrid_seven {K Z s : ℕ} {g : Fin 7 → Fin K → ℕ}
    (hg : ∀ j k, g j k ≤ s := by decide)
    (hcol : ∀ k : Fin K, (Finset.univ.filter fun j : Fin 7 ↦ g j k = 0).card = Z := by decide)
    (hrow : ∀ j : Fin 7, ∀ k₁ : Fin K, g j k₁ ≠ 0 →
      ∀ k₂ : Fin K, g j k₁ = g j k₂ → k₁ = k₂ := by decide)
    (hcol_inj : ∀ k : Fin K, ∀ j₁ : Fin 7, g j₁ k ≠ 0 →
      ∀ j₂ : Fin 7, g j₁ k = g j₂ k → j₁ = j₂ := by decide)
    (h0 : ∀ k₁ : Fin K, g 0 k₁ ≠ 0 → ∀ j₂ : Fin 7, ∀ k₂ : Fin K,
      g 0 k₁ = g j₂ k₂ → (0, k₁) ≠ (j₂, k₂) → g 0 k₂ = 0 ∧ g j₂ k₁ = 0 := by decide)
    (h1 : ∀ k₁ : Fin K, g 1 k₁ ≠ 0 → ∀ j₂ : Fin 7, ∀ k₂ : Fin K,
      g 1 k₁ = g j₂ k₂ → (1, k₁) ≠ (j₂, k₂) → g 1 k₂ = 0 ∧ g j₂ k₁ = 0 := by decide)
    (h2 : ∀ k₁ : Fin K, g 2 k₁ ≠ 0 → ∀ j₂ : Fin 7, ∀ k₂ : Fin K,
      g 2 k₁ = g j₂ k₂ → (2, k₁) ≠ (j₂, k₂) → g 2 k₂ = 0 ∧ g j₂ k₁ = 0 := by decide)
    (h3 : ∀ k₁ : Fin K, g 3 k₁ ≠ 0 → ∀ j₂ : Fin 7, ∀ k₂ : Fin K,
      g 3 k₁ = g j₂ k₂ → (3, k₁) ≠ (j₂, k₂) → g 3 k₂ = 0 ∧ g j₂ k₁ = 0 := by decide)
    (h4 : ∀ k₁ : Fin K, g 4 k₁ ≠ 0 → ∀ j₂ : Fin 7, ∀ k₂ : Fin K,
      g 4 k₁ = g j₂ k₂ → (4, k₁) ≠ (j₂, k₂) → g 4 k₂ = 0 ∧ g j₂ k₁ = 0 := by decide)
    (h5 : ∀ k₁ : Fin K, g 5 k₁ ≠ 0 → ∀ j₂ : Fin 7, ∀ k₂ : Fin K,
      g 5 k₁ = g j₂ k₂ → (5, k₁) ≠ (j₂, k₂) → g 5 k₂ = 0 ∧ g j₂ k₁ = 0 := by decide)
    (h6 : ∀ k₁ : Fin K, g 6 k₁ ≠ 0 → ∀ j₂ : Fin 7, ∀ k₂ : Fin K,
      g 6 k₁ = g j₂ k₂ → (6, k₁) ≠ (j₂, k₂) → g 6 k₂ = 0 ∧ g j₂ k₁ = 0 := by decide) :
    IsPDA 7 K Z (ofNatGrid (s := s) g) := by
  rw [isPDA_ofNatGrid_iff hg]
  refine ⟨hcol, hrow, hcol_inj, fun j₁ ↦ ?_⟩
  rcases j₁ with ⟨_ | _ | _ | _ | _ | _ | _ | _, hj₁⟩
  exacts [h0, h1, h2, h3, h4, h5, h6, by omega]

/-- Optimal `10`-`PDA(7, 7, 3)` array. -/
def fig8Grid773 : Fin 7 → Fin 7 → Option (Fin 10) :=
  ofNatGrid (s := 10) fun j k ↦ match (j.val, k.val) with
    | (0, 0) | (1, 1) | (2, 2) => 1 | (0, 3) | (3, 1) | (4, 2) => 2
    | (1, 3) | (3, 0) | (5, 2) => 3 | (2, 3) | (4, 0) | (5, 1) => 4
    | (1, 4) | (2, 5) | (6, 0) => 5 | (0, 4) | (2, 6) | (6, 1) => 6
    | (0, 5) | (1, 6) | (6, 2) => 7 | (4, 4) | (5, 5) | (6, 3) => 8
    | (3, 4) | (5, 6) => 9 | (3, 5) | (4, 6) => 10 | _ => 0

/-- Definitional unfolding of `Papers.arxiv_2311_15178.fig8Grid773`. -/
theorem fig8Grid773_def :
    fig8Grid773 = ofNatGrid (s := 10) fun j k ↦ match (j.val, k.val) with
      | (0, 0) | (1, 1) | (2, 2) => 1 | (0, 3) | (3, 1) | (4, 2) => 2
      | (1, 3) | (3, 0) | (5, 2) => 3 | (2, 3) | (4, 0) | (5, 1) => 4
      | (1, 4) | (2, 5) | (6, 0) => 5 | (0, 4) | (2, 6) | (6, 1) => 6
      | (0, 5) | (1, 6) | (6, 2) => 7 | (4, 4) | (5, 5) | (6, 3) => 8
      | (3, 4) | (5, 6) => 9 | (3, 5) | (4, 6) => 10 | _ => 0 :=
  rfl

/-- `fig8Grid773` is a valid `PDA(7, 7, 3)` over `Fin 10`. -/
theorem isPDA_fig8Grid773 : IsPDA 7 7 3 fig8Grid773 := isPDA_ofNatGrid_seven

/-- Optimal `6`-`PDA(7, 7, 4)` array. -/
def fig8Grid774 : Fin 7 → Fin 7 → Option (Fin 6) :=
  ofNatGrid (s := 6) fun j k ↦ match (j.val, k.val) with
    | (0, 0) | (1, 1) | (2, 2) | (3, 3) => 1 | (0, 4) | (1, 5) | (4, 2) | (5, 3) => 2
    | (2, 6) | (4, 1) | (6, 3) => 3 | (0, 6) | (3, 5) | (5, 1) | (6, 2) => 4
    | (2, 5) | (4, 0) | (6, 4) => 5 | (1, 6) | (3, 4) | (5, 0) => 6 | _ => 0

/-- Definitional unfolding of `Papers.arxiv_2311_15178.fig8Grid774`. -/
theorem fig8Grid774_def :
    fig8Grid774 = ofNatGrid (s := 6) fun j k ↦ match (j.val, k.val) with
      | (0, 0) | (1, 1) | (2, 2) | (3, 3) => 1 | (0, 4) | (1, 5) | (4, 2) | (5, 3) => 2
      | (2, 6) | (4, 1) | (6, 3) => 3 | (0, 6) | (3, 5) | (5, 1) | (6, 2) => 4
      | (2, 5) | (4, 0) | (6, 4) => 5 | (1, 6) | (3, 4) | (5, 0) => 6 | _ => 0 :=
  rfl

/-- `fig8Grid774` is a valid `PDA(7, 7, 4)` over `Fin 6`. -/
theorem isPDA_fig8Grid774 : IsPDA 7 7 4 fig8Grid774 := isPDA_ofNatGrid_seven

/-- Optimal `4`-`PDA(7, 7, 5)` array with symbol frequency profile `(1, 0, 0, 2, 1, 0)`. -/
def fig8Grid775 : Fin 7 → Fin 7 → Option (Fin 4) :=
  ofNatGrid (s := 4) fun j k ↦ match (j.val, k.val) with
    | (0, 0) | (1, 1) | (2, 2) | (3, 3) | (4, 4) => 1 | (2, 6) | (3, 5) | (5, 0) | (6, 1) => 2
    | (0, 6) | (1, 5) | (5, 3) | (6, 4) => 3 | (5, 2) => 4 | _ => 0

/-- Definitional unfolding of `Papers.arxiv_2311_15178.fig8Grid775`. -/
theorem fig8Grid775_def :
    fig8Grid775 = ofNatGrid (s := 4) fun j k ↦ match (j.val, k.val) with
      | (0, 0) | (1, 1) | (2, 2) | (3, 3) | (4, 4) => 1 | (2, 6) | (3, 5) | (5, 0) | (6, 1) => 2
      | (0, 6) | (1, 5) | (5, 3) | (6, 4) => 3 | (5, 2) => 4 | _ => 0 :=
  rfl

/-- `fig8Grid775` is a valid `PDA(7, 7, 5)` over `Fin 4`. -/
theorem isPDA_fig8Grid775 : IsPDA 7 7 5 fig8Grid775 := isPDA_ofNatGrid_seven

/-- Alternative optimal `4`-`PDA(7, 7, 5)` array with frequency profile `(0, 1, 0, 3, 0, 0)`. -/
def fig9Grid775 : Fin 7 → Fin 7 → Option (Fin 4) :=
  ofNatGrid (s := 4) fun j k ↦ match (j.val, k.val) with
    | (0, 0) | (1, 1) | (2, 2) | (3, 3) => 1 | (0, 6) | (1, 5) | (2, 4) | (4, 3) => 2
    | (3, 4) | (4, 2) | (5, 1) | (6, 0) => 3 | (5, 5) | (6, 6) => 4 | _ => 0

/-- Definitional unfolding of `Papers.arxiv_2311_15178.fig9Grid775`. -/
theorem fig9Grid775_def :
    fig9Grid775 = ofNatGrid (s := 4) fun j k ↦ match (j.val, k.val) with
      | (0, 0) | (1, 1) | (2, 2) | (3, 3) => 1 | (0, 6) | (1, 5) | (2, 4) | (4, 3) => 2
      | (3, 4) | (4, 2) | (5, 1) | (6, 0) => 3 | (5, 5) | (6, 6) => 4 | _ => 0 :=
  rfl

/-- `fig9Grid775` is a valid `PDA(7, 7, 5)` over `Fin 4`. -/
theorem isPDA_fig9Grid775 : IsPDA 7 7 5 fig9Grid775 := isPDA_ofNatGrid_seven

/-- Exact minimum packet count `s(7, 7, 3) = 10`. -/
theorem minPackets_seven_seven_three : minPackets 7 7 3 (by decide) = 10 := by
  apply le_antisymm
  · simpa using minPackets_le_of_isPDA (by decide) isPDA_fig8Grid773
  · refine le_minPackets (by decide) fun s ⟨R, hR⟩ ↦ ?_
    by_cases h4 : ∃ t : Fin s, symFreq R t = 4
    · obtain ⟨t, ht⟩ := h4
      have hred := card_ge_succ_minPackets_of_symFreq hR ht (by decide)
      change 1 + minPackets 3 4 0 (by decide) ≤ Fintype.card (Fin s) at hred
      rw [minPackets_zero, Fintype.card_fin] at hred; omega
    · push Not at h4
      have hmul := card_ge_of_all_symFreq_le (d := 3) hR (by decide) fun t _ ↦ by
        have := symFreq_le_succ_empty hR t; have := h4 t; omega
      rw [Fintype.card_fin] at hmul; omega

/-- Exact minimum packet count `s(7, 7, 4) = 6`. -/
theorem minPackets_seven_seven_four : minPackets 7 7 4 (by decide) = 6 := by
  apply le_antisymm
  · simpa using minPackets_le_of_isPDA (by decide) isPDA_fig8Grid774
  · refine le_minPackets (by decide) fun s ⟨R, hR⟩ ↦ ?_
    by_cases h5 : ∃ t : Fin s, symFreq R t = 5
    · obtain ⟨t, ht⟩ := h5
      have hred := card_ge_succ_minPackets_of_symFreq hR ht (by decide)
      change 1 + minPackets 2 5 0 (by decide) ≤ Fintype.card (Fin s) at hred
      rw [minPackets_zero, Fintype.card_fin] at hred; omega
    · push Not at h5
      have hmul := card_ge_of_all_symFreq_le (d := 4) hR (by decide) fun t _ ↦ by
        have := symFreq_le_succ_empty hR t; have := h5 t; omega
      rw [Fintype.card_fin] at hmul; omega

/-- Exact minimum packet count `s(7, 7, 5) = 4`. -/
theorem minPackets_seven_seven_five : minPackets 7 7 5 (by decide) = 4 := by
  apply le_antisymm
  · simpa using minPackets_le_of_isPDA (by decide) isPDA_fig8Grid775
  · refine le_minPackets (by decide) fun s ⟨R, hR⟩ ↦ ?_
    by_cases h6 : ∃ t : Fin s, symFreq R t = 6
    · obtain ⟨t, ht⟩ := h6
      have hred := card_ge_succ_minPackets_of_symFreq hR ht (by decide)
      change 1 + minPackets 1 6 0 (by decide) ≤ Fintype.card (Fin s) at hred
      rw [minPackets_zero, Fintype.card_fin] at hred; omega
    · by_cases h5 : ∃ t : Fin s, symFreq R t = 5
      · obtain ⟨t, ht⟩ := h5
        have hred := card_ge_succ_minPackets_of_symFreq hR ht (by decide)
        change 1 + minPackets 2 5 1 (by decide) ≤ Fintype.card (Fin s) at hred
        have h251 : minPackets 2 5 1 (by decide) = 3 := minPackets_sub_one 2 5 (by decide)
        rw [h251, Fintype.card_fin] at hred; omega
      · push Not at h6 h5
        have hmul := card_ge_of_all_symFreq_le (d := 4) hR (by decide) fun t _ ↦ by
          have := symFreq_le_succ_empty hR t; have := h6 t; have := h5 t; omega
        rw [Fintype.card_fin] at hmul; omega

/-- `fig9Grid775` is an optimal `PDA(7, 7, 5)` over `Fin 4`. -/
theorem isOptimalPDA_fig9Grid775 : IsOptimalPDA 7 7 5 (by decide) fig9Grid775 :=
  IsOptimalPDA.of_le_minPackets isPDA_fig9Grid775
    (by rw [Fintype.card_fin, minPackets_seven_seven_five])

/-- The two optimal `PDA(7, 7, 5)` arrays `fig8Grid775` and `fig9Grid775` have distinct
frequency distributions: `fig8Grid775` has a symbol of frequency `5`, whereas `fig9Grid775`
has none. -/
theorem freqCount_fig8Grid775_ne_fig9Grid775 :
    freqCount fig8Grid775 5 = 1 ∧ freqCount fig9Grid775 5 = 0 ∧
      freqCount fig8Grid775 5 ≠ freqCount fig9Grid775 5 := by
  decide

end SevenBySeven

section Doubling

/-- Doubling construction: any `PDA(F, K, Z)` over `S` yields a `PDA(2F, 2K, F + Z)` over the
same symbol alphabet `S` via `diagBlowup 2`. -/
theorem exists_isPDA_twice {F K Z : ℕ} {S : Type*} {R : Fin F → Fin K → Option S}
    (hR : IsPDA F K Z R) :
    IsPDA (2 * F) (2 * K) (F + Z) (diagBlowup 2 R) := by
  simpa using hR.diagBlowup (by decide : 0 < 2)

private lemma natCeil_div_succ_eq (a d : ℕ) :
    Nat.ceil ((a : ℚ) / ((d + 1 : ℕ) : ℚ)) = (a + d) / (d + 1) := by
  have hd_pos : 0 < d + 1 := Nat.add_one_pos d
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ (Nat.cast_pos.mpr hd_pos)]
    have hd := Nat.div_add_mod (a + d) (d + 1)
    have hm := Nat.mod_lt (a + d) hd_pos
    exact_mod_cast (by rw [Nat.mul_comm] at hd; omega : a ≤ ((a + d) / (d + 1)) * (d + 1))
  · have hq : (a : ℚ) ≤ (Nat.ceil ((a : ℚ) / ((d + 1 : ℕ) : ℚ)) : ℚ) * ((d + 1 : ℕ) : ℚ) :=
      (div_le_iff₀ (Nat.cast_pos.mpr hd_pos)).mp (Nat.le_ceil _)
    have hmul : a ≤ Nat.ceil ((a : ℚ) / ((d + 1 : ℕ) : ℚ)) * (d + 1) := by exact_mod_cast hq
    rw [Nat.mul_comm] at hmul
    exact (Nat.div_le_iff_le_mul_add_pred hd_pos).mpr (by omega)

/-- Optimality of the doubling construction for RPDAs: if `R` is an `RPDA(F, K, Z)` with `Z ≤ F`
and `⌈2K(F - Z) / (F + Z + 1)⌉ = ⌈K(F - Z) / (Z + 1)⌉`, then
`s(2F, 2K, F + Z) = ⌈K(F - Z) / (Z + 1)⌉`. -/
theorem minPackets_twice_of_isRPDA {F K Z : ℕ} (hZ : Z ≤ F) {S : Type*} [Fintype S]
    {R : Fin F → Fin K → Option S}
    (heq : Nat.ceil ((2 * K * (F - Z) : ℚ) / ((F + Z + 1 : ℕ) : ℚ)) =
      Nat.ceil ((K * (F - Z) : ℚ) / ((Z + 1 : ℕ) : ℚ)))
    (hR : IsRPDA F K Z R) :
    minPackets (2 * F) (2 * K) (F + Z) (by omega) =
      Nat.ceil ((K * (F - Z) : ℚ) / ((Z + 1 : ℕ) : ℚ)) := by
  apply le_antisymm
  · rcases isRPDA_def.mp hR with ⟨hpda, hcard⟩
    have hle := minPackets_le_of_isPDA (by omega : F + Z ≤ 2 * F) (exists_isPDA_twice hpda)
    have hceil : Nat.ceil ((K * (F - Z) : ℚ) / ((Z + 1 : ℕ) : ℚ)) =
        (K * (F - Z) + Z) / (Z + 1) := by
      have hc := natCeil_div_succ_eq (K * (F - Z)) Z
      rw [Nat.cast_mul, Nat.cast_sub hZ] at hc; exact hc
    rw [hceil, ← hcard]; exact hle
  · have hlow := natCeil_le_minPackets (2 * F) (2 * K) (F + Z) (by omega)
    have hnum : ((2 * K : ℕ) : ℚ) * (((2 * F : ℕ) : ℚ) - ((F + Z : ℕ) : ℚ)) =
        (2 * K * (F - Z) : ℚ) := by push_cast; ring
    rw [hnum, heq] at hlow; exact hlow

/-- Exact minimum packet count `s(8, 12, 6) = 4`, obtained by doubling `example211`
(`RPDA(4, 6, 2)`). -/
theorem minPackets_eight_twelve_six : minPackets 8 12 6 (by decide) = 4 := by
  have h1 : Nat.ceil ((2 * (6 : ℕ) * ((4 : ℕ) - (2 : ℕ)) : ℚ) / ((4 + 2 + 1 : ℕ) : ℚ)) = 4 := by
    have := natCeil_div_succ_eq 24 6; norm_num at this ⊢; exact this
  have h2 : Nat.ceil (((6 : ℕ) * ((4 : ℕ) - (2 : ℕ)) : ℚ) / ((2 + 1 : ℕ) : ℚ)) = 4 := by
    norm_num
  have h := minPackets_twice_of_isRPDA (by decide : 2 ≤ 4) (h1.trans h2.symm) isRPDA_example211
  rw [h2] at h; exact h

/-- Exact minimum packet count `s(10, 20, 8) = 5`, obtained by doubling `generalRPDA 5 3`
(`RPDA(5, 10, 3)`). -/
theorem minPackets_ten_twenty_eight : minPackets 10 20 8 (by decide) = 5 := by
  have hch : Nat.choose 5 3 = 10 := by decide
  have hrpda : IsRPDA 5 10 3 (castArray rfl hch (generalRPDA 5 3)) := by
    rcases isRPDA_def.mp (isRPDA_generalRPDA 5 3) with ⟨hpda, hcard⟩
    refine isRPDA_def.mpr ⟨isPDA_castArray rfl hch rfl hpda, ?_⟩
    rw [hch] at hcard; exact hcard
  have h1 : Nat.ceil ((2 * (10 : ℕ) * ((5 : ℕ) - (3 : ℕ)) : ℚ) / ((5 + 3 + 1 : ℕ) : ℚ)) = 5 := by
    have := natCeil_div_succ_eq 40 8; norm_num at this ⊢; exact this
  have h2 : Nat.ceil (((10 : ℕ) * ((5 : ℕ) - (3 : ℕ)) : ℚ) / ((3 + 1 : ℕ) : ℚ)) = 5 := by
    norm_num
  have h := minPackets_twice_of_isRPDA (by decide : 3 ≤ 5) (h1.trans h2.symm) hrpda
  rw [h2] at h; exact h

end Doubling

end Papers.arxiv_2311_15178
