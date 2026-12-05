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

public import Mathlib.Data.Rat.Lemmas
public import Papers.arxiv_2311_15178.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Restricted Placement Delivery Arrays: Necessary Conditions, Niu–Cao Bound, and Column Operations

Necessary parameter inequalities, the Niu–Cao recursive lower bound on the number of delivery
packets, the binomial divisibility theorem for exact-division RPDAs, baseline infinite RPDA
families, and column-replication / column-deletion constructions.

## Main declarations

* `Papers.arxiv_2311_15178.rpda_necessary_K`, `Papers.arxiv_2311_15178.rpda_necessary_K_rat`:
  necessary lower bound
  $K > (Z + 1)(F - Z - 1) / (F - Z)$ for the existence of an $\mathrm{RPDA}(F, K, Z)$ with
  $Z < F$ and $K \ge 1$.
* `Papers.arxiv_2311_15178.niuCaoBound`, `Papers.arxiv_2311_15178.niuCaoBound_zero`,
  `Papers.arxiv_2311_15178.niuCaoBound_succ`,
  `Papers.arxiv_2311_15178.niuCaoBound_le_usedSymbols`,
  `Papers.arxiv_2311_15178.niuCaoBound_le_card`,
  `Papers.arxiv_2311_15178.niuCaoBound_le_minPackets`: the Niu–Cao recursive lower bound on the
  number of
  symbols and minimum delivery packets $s(F, K, Z)$ for any $\mathrm{PDA}(F, K, Z)$ with $Z \le F$.
* `Papers.arxiv_2311_15178.dvd_choose_of_isPDA_eq_div`,
  `Papers.arxiv_2311_15178.exists_mul_choose_of_isPDA_eq_div`:
  exact-division optimality $|S|(Z + 1) = K(F - Z)$ with $Z < F$ forces $\binom{F}{Z} \mid K$.
* `Papers.arxiv_2311_15178.exists_isRPDA_diag_one`,
  `Papers.arxiv_2311_15178.exists_isRPDA_sub_one`: existence of
  $\mathrm{RPDA}(F, F, 1)$ and $\mathrm{RPDA}(F, K, F - 1)$ for all $F \ge 2$.
* `Papers.arxiv_2311_15178.exists_isRPDA_mul`, `Papers.arxiv_2311_15178.exists_isRPDA_sub`:
  horizontal replication
  $\mathrm{RPDA}(F, \ell K, Z)$ and column deletion $\mathrm{RPDA}(F, K - x, Z)$ when
  $(Z + 1) \mid K(F - Z)$ and $x(F - Z) < Z + 1$.
* `Papers.arxiv_2311_15178.exists_isRPDA_four_six_mul`,
  `Papers.arxiv_2311_15178.exists_isRPDA_four_six_mul_sub_one`:
  infinite families $\mathrm{RPDA}(4, 6\ell, 2)$ and $\mathrm{RPDA}(4, 6\ell - 1, 2)$ for all
  $\ell \ge 1$.

## Source correspondence

Corresponds to `optimal-4.tex` (`arXiv:2311.15178v1`):
* Lemma `\label{l.necessary}` (Section 3, lines 462–472):
  `Papers.arxiv_2311_15178.rpda_necessary_K`,
  `Papers.arxiv_2311_15178.rpda_necessary_K_rat`.
* Lemma `\label{l.boundNC}` (Section 3, lines 476–484): `Papers.arxiv_2311_15178.niuCaoBound`,
  `Papers.arxiv_2311_15178.niuCaoBound_le_usedSymbols`,
  `Papers.arxiv_2311_15178.niuCaoBound_le_card`,
  `Papers.arxiv_2311_15178.niuCaoBound_le_minPackets`.
* Theorem `\label{t.rpda}` (Section 3, lines 488–517):
  `Papers.arxiv_2311_15178.dvd_choose_of_isPDA_eq_div`,
  `Papers.arxiv_2311_15178.exists_mul_choose_of_isPDA_eq_div`.
* Theorem (Section 3, lines 523–525, via Lemmas `\label{l.z=1}` and `\label{l.simple}` item 3):
  `Papers.arxiv_2311_15178.exists_isRPDA_diag_one`,
  `Papers.arxiv_2311_15178.exists_isRPDA_sub_one`.
* Lemma `\label{l.times}` (Section 3, lines 529–537): `Papers.arxiv_2311_15178.exists_isRPDA_mul`.
* Lemma `\label{l.minus}` (Section 3, lines 542–555): `Papers.arxiv_2311_15178.exists_isRPDA_sub`.
* Lemma `\label{l.462}` (Section 3, lines 564–569, via Example `\label{e.2}`):
  `Papers.arxiv_2311_15178.exists_isRPDA_four_six_mul`,
  `Papers.arxiv_2311_15178.exists_isRPDA_four_six_mul_sub_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_15178

section NecessaryCondition

private theorem sub_le_card_of_isPDA {F K Z : ℕ} {S : Type*} [Fintype S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) (hZ : Z ≤ F) (hK : 1 ≤ K) :
    F - Z ≤ Fintype.card S := by
  let k₀ : Fin K := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hK⟩
  let Filled : Finset (Fin F) := Finset.univ.filter fun j : Fin F ↦ (R j k₀).isSome
  let f : {j : Fin F // j ∈ Filled} → S := fun ⟨j, hj⟩ ↦
    Option.get (R j k₀) (Finset.mem_filter.mp hj).2
  have hinj : Function.Injective f := by
    intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq
    have h₁ : R j₁ k₀ = some (f ⟨j₁, hj₁⟩) :=
      (Option.some_get (Finset.mem_filter.mp hj₁).2).symm
    have h₂ : R j₂ k₀ = some (f ⟨j₂, hj₂⟩) :=
      (Option.some_get (Finset.mem_filter.mp hj₂).2).symm
    exact Subtype.ext (hR.col_inj h₁ (heq ▸ h₂))
  have hcard_sub : Fintype.card {j : Fin F // j ∈ Filled} = F - Z := by
    rw [Fintype.card_coe]
    exact hR.card_filled_col hZ k₀
  exact hcard_sub ▸ Fintype.card_le_of_injective f hinj

/-- Any `RPDA(F, K, Z)` with `Z < F` and `1 ≤ K` satisfies `(Z + 1) * (F - Z - 1) < K * (F - Z)`. -/
theorem rpda_necessary_K {F K Z : ℕ} {S : Type*} [Fintype S]
    {R : Fin F → Fin K → Option S} (hR : IsRPDA F K Z R) (hZ : Z < F) (hK : 1 ≤ K) :
    (Z + 1) * (F - Z - 1) < K * (F - Z) := by
  obtain ⟨hPDA, hcard⟩ := isRPDA_def.mp hR
  have hle : F - Z ≤ (K * (F - Z) + Z) / (Z + 1) :=
    hcard ▸ sub_le_card_of_isPDA hPDA (Nat.le_of_lt hZ) hK
  have hmul : (Z + 1) * (F - Z) ≤ K * (F - Z) + Z := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos Z)).mp hle
  have hsub : (Z + 1) * (F - Z - 1) + (Z + 1) = (Z + 1) * (F - Z) := by
    calc
      (Z + 1) * (F - Z - 1) + (Z + 1) = (Z + 1) * (F - Z - 1 + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      _ = (Z + 1) * (F - Z) := by
        rw [Nat.sub_add_cancel (by omega)]
  omega

/-- Rational form of the necessary condition for `RPDA(F, K, Z)`:
`((Z + 1) * (F - Z - 1) : ℚ) / (F - Z : ℚ) < K`. -/
theorem rpda_necessary_K_rat {F K Z : ℕ} {S : Type*} [Fintype S]
    {R : Fin F → Fin K → Option S} (hR : IsRPDA F K Z R) (hZ : Z < F) (hK : 1 ≤ K) :
    ((Z + 1) * (F - Z - 1) : ℚ) / (F - Z : ℚ) < K := by
  have hnat : (Z + 1) * (F - Z - 1) < K * (F - Z) := rpda_necessary_K hR hZ hK
  have hpos : (0 : ℚ) < (F : ℚ) - (Z : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hZ)
  rw [div_lt_iff₀ hpos]
  have hcast : ((Z + 1) * (F - Z - 1) : ℚ) < ((K * (F - Z) : ℕ) : ℚ) := by
    have h1 : ((F - Z - 1 : ℕ) : ℚ) = (F : ℚ) - (Z : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (Nat.le_of_lt hZ), Nat.cast_one]
    have h2 : (((Z + 1) * (F - Z - 1) : ℕ) : ℚ) = ((Z + 1) * (F - Z - 1) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, h1]
    rw [← h2]
    exact Nat.cast_lt.mpr hnat
  have hkrhs : ((K * (F - Z) : ℕ) : ℚ) = (K : ℚ) * ((F : ℚ) - (Z : ℚ)) := by
    rw [Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt hZ)]
  rwa [hkrhs] at hcast

end NecessaryCondition

section NiuCaoBound

/-- The Niu–Cao recursive lower bound on the number of symbols in a `PDA(Z + d, K, Z)`. -/
def niuCaoBound : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d + 1, K, Z =>
    let c := ((d + 1) * K + (Z + d)) / (Z + d + 1)
    c + niuCaoBound d c Z

/-- Base case of `Papers.arxiv_2311_15178.niuCaoBound` when `F - Z = 0`. -/
@[simp]
theorem niuCaoBound_zero (K Z : ℕ) : niuCaoBound 0 K Z = 0 :=
  rfl

/-- Recursive step of `Papers.arxiv_2311_15178.niuCaoBound` at `d + 1`. -/
@[simp]
theorem niuCaoBound_succ (d K Z : ℕ) :
    niuCaoBound (d + 1) K Z =
      ((d + 1) * K + (Z + d)) / (Z + d + 1) +
        niuCaoBound d (((d + 1) * K + (Z + d)) / (Z + d + 1)) Z :=
  rfl

private theorem mul_le_mul_ceil_div (a b : ℕ) (hb : 0 < b) :
    a ≤ b * ((a + (b - 1)) / b) := by
  have hdiv := Nat.div_add_mod (a + (b - 1)) b
  have hmod := Nat.mod_lt (a + (b - 1)) hb
  omega

private theorem exists_row_ge_ceil {F K Z : ℕ} {S : Type*}
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) (hZ : Z < F) :
    ∃ j₀ : Fin F,
      ((F - Z) * K + (F - 1)) / F ≤
        (Finset.univ.filter fun k : Fin K ↦ (R j₀ k).isSome).card := by
  let Filled : Finset (Fin F × Fin K) :=
    (Finset.univ (α := Fin F × Fin K)).filter fun p ↦ (R p.1 p.2).isSome
  let rowCard : Fin F → ℕ := fun j ↦
    (Finset.univ.filter fun k : Fin K ↦ (R j k).isSome).card
  have hsum : ∑ j : Fin F, rowCard j = (F - Z) * K := by
    have hfib :
        Filled.card = ∑ j : Fin F, (Filled.filter fun p ↦ p.1 = j).card :=
      Finset.card_eq_sum_card_fiberwise fun p _ ↦ Finset.mem_univ p.1
    have hrow : ∀ j : Fin F, (Filled.filter fun p ↦ p.1 = j).card = rowCard j := by
      intro j
      have hmap :
          (Filled.filter fun p ↦ p.1 = j) =
            (Finset.univ.filter fun k : Fin K ↦ (R j k).isSome).map
              ⟨fun k ↦ (j, k), fun k₁ k₂ h ↦ congrArg Prod.snd h⟩ := by
        ext ⟨j', k⟩
        rw [Finset.mem_map]
        simp only [Filled, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hsome, rfl⟩
          exact ⟨k, hsome, rfl⟩
        · rintro ⟨k', hsome, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨hsome, rfl⟩
      rw [hmap, Finset.card_map]
    rw [← Finset.sum_congr rfl fun j _ ↦ hrow j, ← hfib,
      total_filled_cells hR (Nat.le_of_lt hZ), Nat.mul_comm]
  by_cases hc0 : ((F - Z) * K + (F - 1)) / F = 0
  · exact ⟨⟨0, by omega⟩, by omega⟩
  · by_contra hlt
    push Not at hlt
    have hle : ∀ j : Fin F, rowCard j ≤ ((F - Z) * K + (F - 1)) / F - 1 := fun j ↦ by
      have hlt_j : (Finset.univ.filter fun k : Fin K ↦ (R j k).isSome).card <
          ((F - Z) * K + (F - 1)) / F := hlt j
      dsimp only [rowCard]
      omega
    have hsum_le :
        ∑ j : Fin F, rowCard j ≤
          ∑ _j : Fin F, (((F - Z) * K + (F - 1)) / F - 1) :=
      Finset.sum_le_sum fun j _ ↦ hle j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsum] at hsum_le
    set c := ((F - Z) * K + (F - 1)) / F
    have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc0
    have hdiv : F * c + ((F - Z) * K + (F - 1)) % F = (F - Z) * K + (F - 1) :=
      Nat.div_add_mod ((F - Z) * K + (F - 1)) F
    have hmul_sub : F * (c - 1) + F = F * c := by
      calc
        F * (c - 1) + F = F * (c - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = F * c := by rw [Nat.sub_add_cancel hc1]
    omega

private theorem niuCaoBound_le_usedSymbols_aux :
    ∀ (d F K Z : ℕ) {S : Type*} [DecidableEq S] {R : Fin F → Fin K → Option S},
      IsPDA F K Z R → Z ≤ F → F - Z = d → niuCaoBound d K Z ≤ (usedSymbols R).card
  | 0, F, K, Z, S, _, R, _, _, _ => by
    rw [niuCaoBound_zero]
    exact Nat.zero_le _
  | m + 1, F, K, Z, S, _, R, hR, hZ, hd => by
    have hZlt : Z < F := by omega
    have hF : F = Z + m + 1 := by omega
    obtain ⟨j₀, hj₀⟩ := exists_row_ge_ceil hR hZlt
    let c : ℕ := ((m + 1) * K + (Z + m)) / (Z + m + 1)
    have hc_eq : ((F - Z) * K + (F - 1)) / F = c := by
      have hF1 : F - 1 = Z + m := by omega
      rw [hd, hF1, hF]
    have hc : c ≤ (Finset.univ.filter fun k : Fin K ↦ (R j₀ k).isSome).card := by
      rwa [← hc_eq]
    let RowCols : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ (R j₀ k).isSome
    let eCols : Fin RowCols.card ≃ {k : Fin K // k ∈ RowCols} := RowCols.equivFin.symm
    let ι : Fin c ↪ Fin K :=
      ⟨fun k ↦ (eCols (Fin.castLE hc k)).val,
        fun k₁ k₂ h ↦ Fin.castLE_injective hc (eCols.injective (Subtype.ext h))⟩
    have hι_some : ∀ k : Fin c, (R j₀ (ι k)).isSome = true := fun k ↦
      (Finset.mem_filter.mp (eCols (Fin.castLE hc k)).prop).2
    let eF : Fin (Z + m + 1) ≃ Fin F := finCongr hF.symm
    let j₀' : Fin (Z + m + 1) := eF.symm j₀
    let rowEmb : Fin (Z + m) ↪ Fin F := (Fin.succAboveEmb j₀').trans eF.toEmbedding
    have hrow_ne : ∀ i : Fin (Z + m), rowEmb i ≠ j₀ := by
      intro i heq
      have h1 : j₀' = j₀'.succAbove i := eF.symm_apply_eq.mpr heq.symm
      exact Fin.succAbove_ne j₀' i h1.symm
    have hout : ∀ j : Fin F, j ∉ Set.range rowEmb → ∀ k : Fin c, (subCols ι R j k).isSome := by
      intro j hnot k
      have hj_eq : j = j₀ := by
        by_contra hne
        have hne' : eF.symm j ≠ j₀' := fun heq ↦
          hne (eF.symm.injective heq)
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne'
        exact hnot ⟨i, (congrArg eF hi).trans (eF.apply_symm_apply j)⟩
      rw [subCols_apply, hj_eq]
      exact hι_some k
    let R' : Fin (Z + m) → Fin c → Option S := subRows rowEmb (subCols ι R)
    have hR' : IsPDA (Z + m) c Z R' :=
      (hR.subCols ι).subRows_of_empty_outside rowEmb hout
    let rowSym : Fin c → S := fun k ↦ Option.get (R j₀ (ι k)) (hι_some k)
    have hrowSym_eq : ∀ k : Fin c, R j₀ (ι k) = some (rowSym k) := fun k ↦
      (Option.some_get (hι_some k)).symm
    have hrowSym_inj : Function.Injective rowSym := by
      intro k₁ k₂ heq
      have h₁ := hrowSym_eq k₁
      have h₂ := hrowSym_eq k₂
      rw [heq] at h₁
      exact ι.injective (hR.row_inj h₁ h₂)
    let RowSyms : Finset S := Finset.univ.image rowSym
    have hRowSyms_card : RowSyms.card = c := by
      rw [Finset.card_image_of_injective _ hrowSym_inj, Finset.card_univ, Fintype.card_fin]
    have hRowSyms_sub : RowSyms ⊆ usedSymbols R := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨k, _, rfl⟩
      exact mem_usedSymbols.mpr ⟨j₀, ι k, hrowSym_eq k⟩
    have hUsed'_sub : usedSymbols R' ⊆ usedSymbols R := by
      intro t ht
      rcases mem_usedSymbols.mp ht with ⟨i, k, hik⟩
      exact mem_usedSymbols.mpr ⟨rowEmb i, ι k, hik⟩
    have hdisj : Disjoint RowSyms (usedSymbols R') := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rcases Finset.mem_image.mp ht1 with ⟨k₁, _, rfl⟩
      rcases mem_usedSymbols.mp ht2 with ⟨i, k₂, hik₂⟩
      have h1 : R j₀ (ι k₁) = some (rowSym k₁) := hrowSym_eq k₁
      have h2 : R (rowEmb i) (ι k₂) = some (rowSym k₁) := hik₂
      by_cases hk : k₁ = k₂
      · subst hk
        exact hrow_ne i (hR.col_inj h2 h1)
      · have hne : (j₀, ι k₁) ≠ (rowEmb i, ι k₂) := fun hpair ↦
          hk (ι.injective (Prod.mk.inj hpair).2)
        have hnone : R j₀ (ι k₂) = none := hR.rect_empty_left hne h1 h2
        rw [hrowSym_eq k₂] at hnone
        cases hnone
    have hunion_le : c + (usedSymbols R').card ≤ (usedSymbols R).card := by
      calc
        c + (usedSymbols R').card = RowSyms.card + (usedSymbols R').card := by
          rw [hRowSyms_card]
        _ = (RowSyms ∪ usedSymbols R').card :=
          (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (usedSymbols R).card :=
          Finset.card_le_card (Finset.union_subset hRowSyms_sub hUsed'_sub)
    have ih := niuCaoBound_le_usedSymbols_aux m (Z + m) c Z hR'
      (Nat.le_add_right Z m) (Nat.add_sub_cancel_left Z m)
    rw [niuCaoBound_succ]
    exact Nat.add_le_add_left ih c |>.trans hunion_le

/-- The Niu–Cao bound is at most the number of occurring symbols in any `PDA(F, K, Z)` with
`Z ≤ F`. -/
theorem niuCaoBound_le_usedSymbols {F K Z : ℕ} {S : Type*} [DecidableEq S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) (hZ : Z ≤ F) :
    niuCaoBound (F - Z) K Z ≤ (usedSymbols R).card :=
  niuCaoBound_le_usedSymbols_aux (F - Z) F K Z hR hZ rfl

/-- The Niu–Cao bound is at most `Fintype.card S` for any `PDA(F, K, Z)` over a finite alphabet
`S` with `Z ≤ F`. -/
theorem niuCaoBound_le_card {F K Z : ℕ} {S : Type*} [Fintype S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) (hZ : Z ≤ F) :
    niuCaoBound (F - Z) K Z ≤ Fintype.card S := by
  classical
  exact (niuCaoBound_le_usedSymbols hR hZ).trans (card_usedSymbols_le R)

/-- The Niu–Cao bound is a lower bound on the minimum number of delivery packets
`minPackets F K Z hZ`. -/
theorem niuCaoBound_le_minPackets (F K Z : ℕ) (hZ : Z ≤ F) :
    niuCaoBound (F - Z) K Z ≤ minPackets F K Z hZ := by
  refine le_minPackets hZ fun s ⟨R, hR⟩ ↦ ?_
  simpa using niuCaoBound_le_card hR hZ

end NiuCaoBound

section BinomialDivisibility

private theorem mul_le_niuCaoBound_mul (d K Z : ℕ) :
    d * K ≤ niuCaoBound d K Z * (Z + 1) := by
  induction d generalizing K with
  | zero => simp
  | succ d ih =>
    simp only [niuCaoBound_succ]
    set c := ((d + 1) * K + (Z + d)) / (Z + d + 1)
    have hceil : (d + 1) * K ≤ c * (Z + d + 1) := by
      rw [Nat.mul_comm c (Z + d + 1)]
      exact mul_le_mul_ceil_div ((d + 1) * K) (Z + d + 1) (Nat.succ_pos (Z + d))
    have hsplit : c * (Z + d + 1) = c * (Z + 1) + d * c := by
      rw [show Z + d + 1 = (Z + 1) + d by omega, Nat.mul_add, Nat.mul_comm c d]
    have hsum : (c + niuCaoBound d c Z) * (Z + 1) = c * (Z + 1) + niuCaoBound d c Z * (Z + 1) :=
      Nat.add_mul c (niuCaoBound d c Z) (Z + 1)
    have ihc := ih c
    omega

private theorem choose_dvd_of_niuCaoBound_mul_eq (d K Z : ℕ)
    (heq : niuCaoBound d K Z * (Z + 1) = d * K) :
    Nat.choose (Z + d) Z ∣ K := by
  induction d generalizing K with
  | zero =>
    simp
  | succ d ih =>
    simp only [niuCaoBound_succ] at heq
    set c := ((d + 1) * K + (Z + d)) / (Z + d + 1)
    have hceil : (d + 1) * K ≤ c * (Z + d + 1) := by
      rw [Nat.mul_comm c (Z + d + 1)]
      exact mul_le_mul_ceil_div ((d + 1) * K) (Z + d + 1) (Nat.succ_pos (Z + d))
    have ih_le : d * c ≤ niuCaoBound d c Z * (Z + 1) := mul_le_niuCaoBound_mul d c Z
    have hsplit : c * (Z + d + 1) = c * (Z + 1) + d * c := by
      rw [show Z + d + 1 = (Z + 1) + d by omega, Nat.mul_add, Nat.mul_comm c d]
    have hsum : (c + niuCaoBound d c Z) * (Z + 1) = c * (Z + 1) + niuCaoBound d c Z * (Z + 1) :=
      Nat.add_mul c (niuCaoBound d c Z) (Z + 1)
    have hc_exact : c * (Z + d + 1) = (d + 1) * K := by omega
    have ih_eq : niuCaoBound d c Z * (Z + 1) = d * c := by omega
    rcases ih c ih_eq with ⟨q, hq⟩
    have hchoose :
        Nat.choose (Z + d) Z * (Z + d + 1) = Nat.choose (Z + d + 1) Z * (d + 1) := by
      have hsub : Z + d + 1 - Z = d + 1 := by omega
      rw [Nat.choose_mul_succ_eq (Z + d) Z, hsub]
    have hmul : (d + 1) * K = (d + 1) * (Nat.choose (Z + d + 1) Z * q) := by
      calc
        (d + 1) * K = c * (Z + d + 1) := hc_exact.symm
        _ = (Nat.choose (Z + d) Z * q) * (Z + d + 1) := by rw [hq]
        _ = (Nat.choose (Z + d) Z * (Z + d + 1)) * q := by
          rw [Nat.mul_assoc, Nat.mul_comm q (Z + d + 1), ← Nat.mul_assoc]
        _ = (Nat.choose (Z + d + 1) Z * (d + 1)) * q := by rw [hchoose]
        _ = (d + 1) * (Nat.choose (Z + d + 1) Z * q) := by
          rw [Nat.mul_assoc, Nat.mul_comm (d + 1) q, ← Nat.mul_assoc, Nat.mul_comm _ (d + 1)]
    refine ⟨q, ?_⟩
    rw [show Z + (d + 1) = Z + d + 1 by omega]
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) hmul

/-- If a `PDA(F, K, Z)` with `Z < F` satisfies `Fintype.card S * (Z + 1) = K * (F - Z)`, then
`Nat.choose F Z` divides `K`. -/
theorem dvd_choose_of_isPDA_eq_div {F K Z : ℕ} {S : Type*} [Fintype S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) (hZ : Z < F)
    (hcard : Fintype.card S * (Z + 1) = K * (F - Z)) :
    Nat.choose F Z ∣ K := by
  have hle1 : niuCaoBound (F - Z) K Z * (Z + 1) ≤ (F - Z) * K := by
    calc
      niuCaoBound (F - Z) K Z * (Z + 1) ≤ Fintype.card S * (Z + 1) :=
        Nat.mul_le_mul_right (Z + 1) (niuCaoBound_le_card hR (Nat.le_of_lt hZ))
      _ = K * (F - Z) := hcard
      _ = (F - Z) * K := Nat.mul_comm K (F - Z)
  have hle2 : (F - Z) * K ≤ niuCaoBound (F - Z) K Z * (Z + 1) :=
    mul_le_niuCaoBound_mul (F - Z) K Z
  have hdvd := choose_dvd_of_niuCaoBound_mul_eq (F - Z) K Z (le_antisymm hle1 hle2)
  rwa [Nat.add_sub_of_le (Nat.le_of_lt hZ)] at hdvd

/-- If a `PDA(F, K, Z)` with `Z < F` and `1 ≤ K` satisfies
`Fintype.card S * (Z + 1) = K * (F - Z)`, then `K = l * Nat.choose F Z` for some `1 ≤ l`. -/
theorem exists_mul_choose_of_isPDA_eq_div {F K Z : ℕ} {S : Type*} [Fintype S]
    {R : Fin F → Fin K → Option S} (hR : IsPDA F K Z R) (hZ : Z < F) (hK : 1 ≤ K)
    (hcard : Fintype.card S * (Z + 1) = K * (F - Z)) :
    ∃ l : ℕ, 1 ≤ l ∧ K = l * Nat.choose F Z := by
  obtain ⟨l, hl⟩ := dvd_choose_of_isPDA_eq_div hR hZ hcard
  refine ⟨l, ?_, hl.trans (Nat.mul_comm _ _)⟩
  by_contra hzero
  have hl0 : l = 0 := by omega
  rw [hl0, Nat.mul_zero] at hl
  omega

end BinomialDivisibility

section BaselineConstructions

private def pairCode (a b : ℕ) : ℕ :=
  b * (b - 1) / 2 + a

private theorem pairCode_lt {a b F : ℕ} (hab : a < b) (hbF : b < F) :
    pairCode a b < F * (F - 1) / 2 := by
  have hb1 : 1 ≤ b := by omega
  have htri : (b + 1) * b / 2 = b * (b - 1) / 2 + b := by
    simpa [Nat.add_sub_cancel] using Nat.triangle_succ b
  have hmul : (b + 1) * b ≤ F * (F - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hdiv : (b + 1) * b / 2 ≤ F * (F - 1) / 2 :=
    Nat.div_le_div_right hmul
  dsimp only [pairCode]
  omega

private theorem pairCode_inj {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (heq : pairCode a₁ b₁ = pairCode a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hb_eq : b₁ = b₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have htri : (b₁ + 1) * b₁ / 2 = b₁ * (b₁ - 1) / 2 + b₁ := by
        simpa [Nat.add_sub_cancel] using Nat.triangle_succ b₁
      have hdiv : (b₁ + 1) * b₁ / 2 ≤ b₂ * (b₂ - 1) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
      dsimp only [pairCode] at heq
      omega
    · have htri : (b₂ + 1) * b₂ / 2 = b₂ * (b₂ - 1) / 2 + b₂ := by
        simpa [Nat.add_sub_cancel] using Nat.triangle_succ b₂
      have hdiv : (b₂ + 1) * b₂ / 2 ≤ b₁ * (b₁ - 1) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
      dsimp only [pairCode] at heq
      omega
  subst hb_eq
  dsimp only [pairCode] at heq
  exact ⟨by omega, rfl⟩

private def diagOneArray (F : ℕ) (j k : Fin F) : Option (Fin (F * (F - 1) / 2)) :=
  if h : j = k then
    none
  else
    some ⟨pairCode (min j.val k.val) (max j.val k.val),
      pairCode_lt (by omega) (max_lt j.isLt k.isLt)⟩

private theorem diagOneArray_symm (F : ℕ) (j k : Fin F) :
    diagOneArray F j k = diagOneArray F k j := by
  dsimp only [diagOneArray]
  by_cases h : j = k
  · subst h
    simp
  · have h' : k ≠ j := Ne.symm h
    rw [dite_eq_right h, dite_eq_right h']
    simp only [Nat.min_comm, Nat.max_comm]

private theorem diagOneArray_eq_some_iff {F : ℕ} {j k : Fin F}
    {t : Fin (F * (F - 1) / 2)} :
    diagOneArray F j k = some t ↔
      j ≠ k ∧ pairCode (min j.val k.val) (max j.val k.val) = t.val := by
  dsimp only [diagOneArray]
  by_cases h : j = k
  · rw [dite_eq_left h]
    simp [h]
  · rw [dite_eq_right h]
    simp [h, Fin.ext_iff]

/-- For every `F ≥ 2`, there exists an `RPDA(F, F, 1)` over `Fin (F * (F - 1) / 2)`. -/
theorem exists_isRPDA_diag_one (F : ℕ) (hF : 2 ≤ F) :
    ∃ R : Fin F → Fin F → Option (Fin (F * (F - 1) / 2)), IsRPDA F F 1 R := by
  refine ⟨diagOneArray F, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro k
    have hfilt :
        (Finset.univ.filter fun j : Fin F ↦ (diagOneArray F j k).isNone) = {k} := by
      ext j
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and]
      dsimp only [diagOneArray]
      by_cases h : j = k
      · rw [dite_eq_left h]
        simp [h]
      · rw [dite_eq_right h]
        simp [h]
    rw [hfilt, Finset.card_singleton]
  · intro j k₁ k₂ t h₁ h₂
    obtain ⟨hne₁, hc₁⟩ := diagOneArray_eq_some_iff.mp h₁
    obtain ⟨hne₂, hc₂⟩ := diagOneArray_eq_some_iff.mp h₂
    obtain ⟨hmin, hmax⟩ := pairCode_inj (by omega) (by omega) (hc₁.trans hc₂.symm)
    exact Fin.ext (by omega)
  · intro k j₁ j₂ t h₁ h₂
    rw [diagOneArray_symm F j₁ k] at h₁
    rw [diagOneArray_symm F j₂ k] at h₂
    obtain ⟨hne₁, hc₁⟩ := diagOneArray_eq_some_iff.mp h₁
    obtain ⟨hne₂, hc₂⟩ := diagOneArray_eq_some_iff.mp h₂
    obtain ⟨hmin, hmax⟩ := pairCode_inj (by omega) (by omega) (hc₁.trans hc₂.symm)
    exact Fin.ext (by omega)
  · intro j₁ j₂ k₁ k₂ t hne h₁ h₂
    obtain ⟨hne₁, hc₁⟩ := diagOneArray_eq_some_iff.mp h₁
    obtain ⟨hne₂, hc₂⟩ := diagOneArray_eq_some_iff.mp h₂
    obtain ⟨hmin, hmax⟩ := pairCode_inj (by omega) (by omega) (hc₁.trans hc₂.symm)
    have hne_val : ¬(j₁.val = j₂.val ∧ k₁.val = k₂.val) := by
      rintro ⟨hj, hk⟩
      exact hne (Prod.ext (Fin.ext hj) (Fin.ext hk))
    have hcross : j₁ = k₂ ∧ j₂ = k₁ := ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    rcases hcross with ⟨rfl, rfl⟩
    simp [diagOneArray]
  · rw [Fintype.card_fin]
    have heven : 2 ∣ F * (F - 1) := by
      rcases Nat.even_or_odd F with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m * (F - 1), by rw [hm, Nat.add_mul, Nat.two_mul]⟩
      · have hsub : F - 1 = 2 * m := by omega
        exact ⟨F * m, by rw [hsub, ← Nat.mul_assoc, Nat.mul_comm F 2, Nat.mul_assoc]⟩
    rcases heven with ⟨q, hq⟩
    rw [hq, Nat.mul_div_cancel_left q (by decide), show 1 + 1 = 2 by omega,
      Nat.mul_add_div (by decide : 0 < 2) q 1]
    omega

private def subOneArray (F K : ℕ) (hF : 2 ≤ F) (j : Fin F) (k : Fin K) :
    Option (Fin ((K + F - 1) / F)) :=
  if h : j.val = k.val % F then
    some ⟨k.val / F, (Nat.le_div_iff_mul_le (by omega)).mpr (by
      have hmul : (k.val / F).succ * F = (k.val / F) * F + F := by
        rw [Nat.succ_mul]
      have hle : (k.val / F) * F ≤ k.val := Nat.div_mul_le_self k.val F
      have hk : k.val < K := k.isLt
      omega)⟩
  else
    none

private theorem subOneArray_eq_some_iff {F K : ℕ} {hF : 2 ≤ F} {j : Fin F} {k : Fin K}
    {t : Fin ((K + F - 1) / F)} :
    subOneArray F K hF j k = some t ↔ j.val = k.val % F ∧ k.val / F = t.val := by
  dsimp only [subOneArray]
  by_cases h : j.val = k.val % F
  · rw [dite_eq_left h]
    simp [h, Fin.ext_iff]
  · rw [dite_eq_right h]
    simp [h]

/-- For every `F ≥ 2` and `K : ℕ`, there exists an `RPDA(F, K, F - 1)` over
`Fin ((K + F - 1) / F)`. -/
theorem exists_isRPDA_sub_one (F K : ℕ) (hF : 2 ≤ F) :
    ∃ R : Fin F → Fin K → Option (Fin ((K + F - 1) / F)), IsRPDA F K (F - 1) R := by
  refine ⟨subOneArray F K hF, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro k
    let j₀ : Fin F := ⟨k.val % F, Nat.mod_lt k.val (by omega)⟩
    have hfilt :
        (Finset.univ.filter fun j : Fin F ↦ (subOneArray F K hF j k).isNone) =
          Finset.univ.erase j₀ := by
      ext j
      rw [Finset.mem_filter, Finset.mem_erase]
      simp only [Finset.mem_univ, and_true, j₀]
      dsimp only [subOneArray]
      by_cases h : j.val = k.val % F
      · rw [dite_eq_left h]
        simp [Fin.ext_iff, h]
      · rw [dite_eq_right h]
        simp [Fin.ext_iff, h]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
  · intro j k₁ k₂ t h₁ h₂
    obtain ⟨hm₁, hd₁⟩ := subOneArray_eq_some_iff.mp h₁
    obtain ⟨hm₂, hd₂⟩ := subOneArray_eq_some_iff.mp h₂
    have hk₁ := Nat.div_add_mod k₁.val F
    have hk₂ := Nat.div_add_mod k₂.val F
    rw [hd₁] at hk₁
    rw [hd₂] at hk₂
    exact Fin.ext (by omega)
  · intro k j₁ j₂ t h₁ h₂
    obtain ⟨hm₁, _⟩ := subOneArray_eq_some_iff.mp h₁
    obtain ⟨hm₂, _⟩ := subOneArray_eq_some_iff.mp h₂
    exact Fin.ext (by omega)
  · intro j₁ j₂ k₁ k₂ t hne h₁ h₂
    obtain ⟨hm₁, hd₁⟩ := subOneArray_eq_some_iff.mp h₁
    obtain ⟨hm₂, hd₂⟩ := subOneArray_eq_some_iff.mp h₂
    have hj_ne : j₁.val ≠ j₂.val := by
      intro hj_eq
      have hk₁ : F * t.val + k₁.val % F = k₁.val := by
        simpa [hd₁] using Nat.div_add_mod k₁.val F
      have hk₂ : F * t.val + k₂.val % F = k₂.val := by
        simpa [hd₂] using Nat.div_add_mod k₂.val F
      have hk_eq : k₁.val = k₂.val :=
        hk₁.symm.trans (by rw [← hm₁, hj_eq, hm₂, hk₂])
      exact hne (Prod.ext (Fin.ext hj_eq) (Fin.ext hk_eq))
    have h12 : ¬(j₁.val = k₂.val % F) := by omega
    have h21 : ¬(j₂.val = k₁.val % F) := by omega
    simp [subOneArray, h12, h21]
  · rw [Fintype.card_fin]
    have h1 : F - (F - 1) = 1 := by omega
    have h2 : F - 1 + 1 = F := by omega
    rw [h1, h2, Nat.mul_one]
    congr 1
    omega

end BaselineConstructions

section ColumnOperations

private theorem exists_isPDA_mul {F K Z s : ℕ} {R : Fin F → Fin K → Option (Fin s)}
    (hR : IsPDA F K Z R) :
    ∀ l : ℕ, 1 ≤ l →
      ∃ R' : Fin F → Fin (l * K) → Option (Fin (l * s)), IsPDA F (l * K) Z R'
  | 0, hl => by omega
  | 1, _ =>
    ⟨mapSymbols (finCongr (Nat.one_mul s)).symm.toEmbedding
      (subCols (finCongr (Nat.one_mul K)).toEmbedding R),
      (hR.subCols _).mapSymbols _⟩
  | m + 2, _ => by
    obtain ⟨Rₘ, hRₘ⟩ := exists_isPDA_mul hR (m + 1) (by omega)
    let colEmb : Fin ((m + 2) * K) ↪ Fin ((m + 1) * K + K) :=
      (finCongr (Nat.succ_mul (m + 1) K)).toEmbedding
    let symEmb : Fin ((m + 1) * s) ⊕ Fin s ↪ Fin ((m + 2) * s) :=
      (finSumFinEquiv.trans (finCongr (Nat.succ_mul (m + 1) s).symm)).toEmbedding
    exact ⟨mapSymbols symEmb (subCols colEmb (hConcat Rₘ R)),
      ((hRₘ.hConcat hR).subCols colEmb).mapSymbols symEmb⟩

private theorem eq_zero_of_isRPDA_self {F K s : ℕ} {R : Fin F → Fin K → Option (Fin s)}
    (hR : IsRPDA F K F R) : s = 0 := by
  have h1 : s = (K * (F - F) + F) / (F + 1) := by simpa using (isRPDA_def.mp hR).2
  rw [h1, Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.div_eq_of_lt (Nat.lt_succ_self F)]

private theorem eq_of_isRPDA_of_dvd {F K Z s q : ℕ} {R : Fin F → Fin K → Option (Fin s)}
    (hR : IsRPDA F K Z R) (hq : K * (F - Z) = (Z + 1) * q) : s = q := by
  have h1 : s = (K * (F - Z) + Z) / (Z + 1) := by simpa using (isRPDA_def.mp hR).2
  rw [h1, hq, Nat.mul_add_div (Nat.succ_pos Z), Nat.div_eq_of_lt (Nat.lt_succ_self Z),
    Nat.add_zero]

/-- If `(Z + 1) ∣ K * (F - Z)` and there exists an `RPDA(F, K, Z)` over `Fin s`, then for every
`1 ≤ l` there exists an `RPDA(F, l * K, Z)` over `Fin (l * s)`. -/
theorem exists_isRPDA_mul {F K Z s : ℕ} (hZ : Z ≤ F) (hdvd : (Z + 1) ∣ K * (F - Z))
    {R : Fin F → Fin K → Option (Fin s)} (hR : IsRPDA F K Z R) (l : ℕ) (hl : 1 ≤ l) :
    ∃ R' : Fin F → Fin (l * K) → Option (Fin (l * s)), IsRPDA F (l * K) Z R' := by
  obtain ⟨R', hR'⟩ := exists_isPDA_mul (isRPDA_def.mp hR).1 l hl
  refine ⟨R', isRPDA_def.mpr ⟨hR', ?_⟩⟩
  rw [Fintype.card_fin]
  rcases eq_or_lt_of_le hZ with rfl | _
  · rw [eq_zero_of_isRPDA_self hR, Nat.mul_zero, Nat.sub_self, Nat.mul_zero, Nat.zero_add,
      Nat.div_eq_of_lt (Nat.lt_succ_self Z)]
  · rcases hdvd with ⟨q, hq⟩
    rw [eq_of_isRPDA_of_dvd hR hq, Nat.mul_assoc, hq, ← Nat.mul_assoc l (Z + 1) q,
      Nat.mul_comm l (Z + 1), Nat.mul_assoc (Z + 1) l q,
      Nat.mul_add_div (Nat.succ_pos Z), Nat.div_eq_of_lt (Nat.lt_succ_self Z), Nat.add_zero]

/-- If `(Z + 1) ∣ K * (F - Z)` and there exists an `RPDA(F, K, Z)` over `Fin s`, then deleting
`x ≤ K` columns with `x * (F - Z) < Z + 1` yields an `RPDA(F, K - x, Z)` over `Fin s`. -/
theorem exists_isRPDA_sub {F K Z s : ℕ} (hZ : Z ≤ F) (hdvd : (Z + 1) ∣ K * (F - Z))
    {R : Fin F → Fin K → Option (Fin s)} (hR : IsRPDA F K Z R) {x : ℕ}
    (hxK : x ≤ K) (hx : x * (F - Z) < Z + 1) :
    ∃ R' : Fin F → Fin (K - x) → Option (Fin s), IsRPDA F (K - x) Z R' := by
  refine ⟨subCols (Fin.castLEEmb (Nat.sub_le K x)) R,
    isRPDA_def.mpr ⟨(isRPDA_def.mp hR).1.subCols (Fin.castLEEmb (Nat.sub_le K x)), ?_⟩⟩
  rw [Fintype.card_fin]
  rcases eq_or_lt_of_le hZ with rfl | _
  · rw [eq_zero_of_isRPDA_self hR, Nat.sub_self, Nat.mul_zero, Nat.zero_add,
      Nat.div_eq_of_lt (Nat.lt_succ_self Z)]
  · rcases hdvd with ⟨q, hq⟩
    rw [eq_of_isRPDA_of_dvd hR hq]
    have hsum : (K - x) * (F - Z) + Z = (Z + 1) * q + (Z - x * (F - Z)) := by
      have hkx : (K - x) * (F - Z) + x * (F - Z) = K * (F - Z) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hxK]
      omega
    rw [hsum, Nat.mul_add_div (Nat.succ_pos Z), Nat.div_eq_of_lt (by omega), Nat.add_zero]

private def pda462Grid (j : Fin 4) (k : Fin 6) : ℕ :=
  match j.val, k.val with
  | 0, 3 => 4 | 0, 4 => 3 | 0, 5 => 2
  | 1, 1 => 4 | 1, 2 => 3 | 1, 5 => 1
  | 2, 0 => 4 | 2, 2 => 2 | 2, 4 => 1
  | 3, 0 => 3 | 3, 1 => 2 | 3, 3 => 1
  | _, _ => 0

private def pda462RectRow (j₁ : Fin 4) : Prop :=
  ∀ k₁ : Fin 6, pda462Grid j₁ k₁ ≠ 0 →
    ∀ j₂ : Fin 4, ∀ k₂ : Fin 6, pda462Grid j₁ k₁ = pda462Grid j₂ k₂ →
      (j₁, k₁) ≠ (j₂, k₂) → pda462Grid j₁ k₂ = 0 ∧ pda462Grid j₂ k₁ = 0

private theorem pda462RectRow_zero : pda462RectRow 0 := by
  dsimp only [pda462RectRow]; decide

private theorem pda462RectRow_one : pda462RectRow 1 := by
  dsimp only [pda462RectRow]; decide

private theorem pda462RectRow_two : pda462RectRow 2 := by
  dsimp only [pda462RectRow]; decide

private theorem pda462RectRow_three : pda462RectRow 3 := by
  dsimp only [pda462RectRow]; decide

private theorem exists_isRPDA_four_six :
    ∃ R : Fin 4 → Fin 6 → Option (Fin 4), IsRPDA 4 6 2 R := by
  have hg : ∀ j : Fin 4, ∀ k : Fin 6, pda462Grid j k ≤ 4 := by decide
  refine ⟨ofNatGrid (s := 4) pda462Grid, isRPDA_def.mpr ⟨?_, by decide⟩⟩
  rw [isPDA_ofNatGrid_iff hg]
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro j₁
  rcases j₁ with ⟨_ | _ | _ | _ | _, hj₁⟩
  · exact pda462RectRow_zero
  · exact pda462RectRow_one
  · exact pda462RectRow_two
  · exact pda462RectRow_three
  · omega

/-- For every `l ≥ 1`, there exists an `RPDA(4, 6 * l, 2)` over `Fin (4 * l)`. -/
theorem exists_isRPDA_four_six_mul (l : ℕ) (hl : 1 ≤ l) :
    ∃ R : Fin 4 → Fin (6 * l) → Option (Fin (4 * l)), IsRPDA 4 (6 * l) 2 R := by
  obtain ⟨R₀, hR₀⟩ := exists_isRPDA_four_six
  obtain ⟨R₁, hR₁⟩ := exists_isRPDA_mul (by decide) (by decide) hR₀ l hl
  obtain ⟨hPDA₁, hcard₁⟩ := isRPDA_def.mp hR₁
  let colEmb : Fin (6 * l) ↪ Fin (l * 6) := (finCongr (Nat.mul_comm (6 : ℕ) l)).toEmbedding
  let symEmb : Fin (l * 4) ↪ Fin (4 * l) := (finCongr (Nat.mul_comm l (4 : ℕ))).toEmbedding
  refine ⟨mapSymbols symEmb (subCols colEmb R₁),
    isRPDA_def.mpr ⟨(hPDA₁.subCols colEmb).mapSymbols symEmb, ?_⟩⟩
  simpa [Nat.mul_comm l 6, Nat.mul_comm l 4] using hcard₁

/-- For every `l ≥ 1`, there exists an `RPDA(4, 6 * l - 1, 2)` over `Fin (4 * l)`. -/
theorem exists_isRPDA_four_six_mul_sub_one (l : ℕ) (hl : 1 ≤ l) :
    ∃ R : Fin 4 → Fin (6 * l - 1) → Option (Fin (4 * l)), IsRPDA 4 (6 * l - 1) 2 R := by
  obtain ⟨R, hR⟩ := exists_isRPDA_four_six_mul l hl
  exact exists_isRPDA_sub (x := 1) (by decide) ⟨4 * l, by omega⟩ hR (by omega) (by decide)

end ColumnOperations

end Papers.arxiv_2311_15178
