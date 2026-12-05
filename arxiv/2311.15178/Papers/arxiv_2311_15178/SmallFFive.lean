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
import Papers.arxiv_2311_15178.SmallF

/-!
# Minimum Delivery Packets $s(F, K, Z)$ for $F = 5$

Exact determinations of the minimum number of delivery packets $s(5, K, Z)$ in placement
delivery arrays when $F = 5$ and $Z \in \{2, 3\}$.

## Main declarations

* `Papers.arxiv_2311_15178.fig2Grid1`, `isPDA_fig2Grid1`, `fig2Grid2`, `not_isPDA_fig2Grid2`,
  `small53Grid3`, `isPDA_small53Grid3`, `fig2Grid3`, `not_isPDA_fig2Grid3`, `small53Grid4`,
  `isPDA_small53Grid4`, `fig2Grid4`, `isPDA_fig2Grid4`, `rpda5103Grid`, `isRPDA_rpda5103Grid`:
  small $F = 5, Z = 3$ arrays, refutations of literal $5 \times 3$ and $5 \times 4$ figure grids,
  and valid replacement arrays.
* `Papers.arxiv_2311_15178.minPackets_five_three_le_ten`, `minPackets_five_three`,
  `minPackets_five_three_eq_ceil`: values for $1 \le K \le 10$ and full formula for $s(5, K, 3)$.
* `Papers.arxiv_2311_15178.pda572Grid`, `isPDA_pda572Grid`, `minPackets_five_seven_two`,
  `minPackets_five_two_le_ten`, `minPackets_five_two`: explicit $9$-$\mathrm{PDA}(5, 7, 2)$ proving
  $s(5, 7, 2) = 9$, values for $3 \le K \le 10$, and full formula for $s(5, K, 2)$.

## Source correspondence

Corresponds to `optimal-4.tex` (`arXiv:2311.15178v1`), Section 4.1:
* Lemma `\label{l.small5-3}`, Figure `\label{f.small5-3}`: `minPackets_five_three_le_ten`.
* Theorem `\label{t.s(5,k,3)}`: `minPackets_five_three`, `minPackets_five_three_eq_ceil`.
* Lemma `\label{l.s(5,K,2)}`, Figure `\label{f.5K2}`: `minPackets_five_seven_two`,
  `minPackets_five_two_le_ten`.
* Theorem `\label{t.s(5,k,2)}`: `minPackets_five_two`.

## Formalization Notes

Two compiled-source discrepancies appear in lines 1112–1304 of `arXiv:2311.15178v1`:
1. In Figure `\label{f.small5-3}` ($5 \times 3$ and $5 \times 4$ grids), symbol `1` at $(0, 0)$ and
   $(4, 2)$ forces $(0, 2)$ to be empty under Definition `\label{def-PDA}`, contradicting entry `3`;
   `small53Grid3` and `small53Grid4` establish $s(5, 3, 3) = 3$ and $s(5, 4, 3) = 3$.
2. Lemma `\label{l.s(5,K,2)}` (and Figure `\label{f.5K2}`) states $s(5, 7, 2) = 10$, whereas
   Theorem `\label{t.s(5,k,2)}` gives $s(5, 7, 2) = 9$; `pda572Grid` establishes $s(5, 7, 2) = 9$.
-/

@[expose] public section

namespace Papers.arxiv_2311_15178

section Helpers

private lemma card_le_of_exists_unique {α β : Type*} (S : Finset α) (T : Finset β)
    (P : α → β → Prop)
    (hex : ∀ a ∈ S, ∃ b ∈ T, P a b)
    (hinj : ∀ a₁ ∈ S, ∀ a₂ ∈ S, ∀ b ∈ T, P a₁ b → P a₂ b → a₁ = a₂) :
    S.card ≤ T.card := by
  classical
  calc S.card = ∑ _a ∈ S, 1 := by simp
    _ ≤ ∑ a ∈ S, (T.filter (P a ·)).card := Finset.sum_le_sum fun a ha ↦
        let ⟨b, hbT, hab⟩ := hex a ha; Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbT, hab⟩⟩
    _ = ∑ b ∈ T, (S.filter (P · b)).card := by simp_rw [Finset.card_filter]; exact Finset.sum_comm
    _ ≤ ∑ _b ∈ T, 1 := Finset.sum_le_sum fun b hb ↦ Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ ↦
        hinj a₁ (Finset.mem_filter.mp ha₁).1 a₂ (Finset.mem_filter.mp ha₂).1 b hb
          (Finset.mem_filter.mp ha₁).2 (Finset.mem_filter.mp ha₂).2
    _ = T.card := by simp

private lemma natCeil_div_eq (a b : ℕ) (hb : 0 < b) :
    Nat.ceil ((a : ℚ) / (b : ℚ)) = (a + (b - 1)) / b := by
  have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ hb_pos]
    have hd := Nat.div_add_mod (a + (b - 1)) b; have hm := Nat.mod_lt (a + (b - 1)) hb
    exact_mod_cast (by rw [Nat.mul_comm] at hd; omega : a ≤ ((a + (b - 1)) / b) * b)
  · have hmul : a ≤ Nat.ceil ((a : ℚ) / (b : ℚ)) * b := by
      exact_mod_cast (div_le_iff₀ hb_pos).mp (Nat.le_ceil ((a : ℚ) / (b : ℚ)))
    rw [Nat.mul_comm] at hmul
    exact (Nat.div_le_iff_le_mul_add_pred hb).mpr (Nat.add_le_add_right hmul (b - 1))

private lemma isPDA_ofNatGrid_five {K Z s : ℕ} {g : Fin 5 → Fin K → ℕ}
    (hg : ∀ j k, g j k ≤ s := by decide)
    (hcol : ∀ k : Fin K, (Finset.univ.filter fun j : Fin 5 ↦ g j k = 0).card = Z := by decide)
    (hrow_inj : ∀ j : Fin 5, ∀ k₁ : Fin K, g j k₁ ≠ 0 →
      ∀ k₂ : Fin K, g j k₁ = g j k₂ → k₁ = k₂ := by decide)
    (hcol_inj : ∀ k : Fin K, ∀ j₁ : Fin 5, g j₁ k ≠ 0 →
      ∀ j₂ : Fin 5, g j₁ k = g j₂ k → j₁ = j₂ := by decide)
    (hrect : ∀ j₁ : Fin 5, ∀ k₁ : Fin K, g j₁ k₁ ≠ 0 →
      ∀ j₂ k₂, g j₁ k₁ = g j₂ k₂ → (j₁, k₁) ≠ (j₂, k₂) → g j₁ k₂ = 0 ∧ g j₂ k₁ = 0 := by decide) :
    IsPDA 5 K Z (ofNatGrid (s := s) g) :=
  (isPDA_ofNatGrid_iff hg).mpr ⟨hcol, hrow_inj, hcol_inj, hrect⟩

private lemma card_empty_add_filled_row {F K s : ℕ} (R : Fin F → Fin K → Option (Fin s))
    (r : Fin F) :
    (Finset.univ.filter fun k : Fin K ↦ R r k = none).card +
      (Finset.univ.filter fun k : Fin K ↦ (R r k).isSome).card = K := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K)))
    (fun k : Fin K ↦ R r k = none)
  rw [(by ext k; simp [Option.isSome_iff_ne_none] :
    (Finset.univ.filter fun k : Fin K ↦ ¬(R r k = none)) =
      Finset.univ.filter fun k : Fin K ↦ (R r k).isSome), Finset.card_univ, Fintype.card_fin] at h
  exact h

private lemma sum_fiber_card {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β)
    (f : α → β) (hf : ∀ a ∈ S, f a ∈ T) :
    (∑ b ∈ T, (S.filter fun a ↦ f a = b).card) = S.card := by
  simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  have h2 : ∀ a ∈ S, (∑ b ∈ T, if f a = b then (1 : ℕ) else 0) = 1 := fun a ha ↦ by
    have heq : T.filter (fun b ↦ f a = b) = {f a} := by
      ext b; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2.symm, fun h ↦ by subst h; exact ⟨hf a ha, rfl⟩⟩
    rw [← Finset.card_filter, heq, Finset.card_singleton]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_one]

private lemma card_filledRow_eq_rowSyms {F K Z s : ℕ} {R : Fin F → Fin K → Option (Fin s)}
    (hR : IsPDA F K Z R) (r : Fin F) :
    (Finset.univ.filter fun k : Fin K ↦ (R r k).isSome).card =
      ((usedSymbols R).filter fun t ↦ r ∈ symRows R t).card := by
  refine Finset.card_bij (fun k hk ↦ Option.get (R r k) (Finset.mem_filter.mp hk).2)
    (fun k hk ↦ let heq := (Option.some_get (Finset.mem_filter.mp hk).2).symm
      Finset.mem_filter.mpr ⟨mem_usedSymbols.mpr ⟨r, k, heq⟩, mem_symRows.mpr ⟨k, heq⟩⟩)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      have h1 := (Option.some_get (Finset.mem_filter.mp hk₁).2).symm
      have h2 := (Option.some_get (Finset.mem_filter.mp hk₂).2).symm
      rw [heq] at h1; exact hR.row_inj h1 h2)
    (fun t ht ↦ let ⟨k, hk⟩ := mem_symRows.mp (Finset.mem_filter.mp ht).2
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, by simp [hk]⟩, by simp [hk]⟩)

private lemma sum_card_sharedSymbols_row {F K Z s : ℕ} {R : Fin F → Fin K → Option (Fin s)}
    (hR : IsPDA F K Z R) (r : Fin F) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ R r k = none), (sharedSymbols R r k).card) =
      ∑ t ∈ (usedSymbols R).filter (fun t ↦ r ∈ symRows R t), (symFreq R t - 1) := by
  classical
  let Er : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ R r k = none
  let RowSyms : Finset (Fin s) := (usedSymbols R).filter fun t ↦ r ∈ symRows R t
  have hswap : ∑ k ∈ Er, (sharedSymbols R r k).card =
      ∑ t ∈ RowSyms, (Er.filter (sharesEmptyCell R r · t)).card := by
    have h1 : ∀ k ∈ Er, (sharedSymbols R r k).card =
        ∑ t ∈ RowSyms, if sharesEmptyCell R r k t then 1 else 0 := fun k _ ↦ by
      have hsub : sharedSymbols R r k ⊆ RowSyms := fun t ht ↦ by
        obtain ⟨_, ⟨c, hc⟩, _⟩ := mem_sharedSymbols.mp ht
        exact Finset.mem_filter.mpr ⟨mem_usedSymbols.mpr ⟨r, c, hc⟩, mem_symRows.mpr ⟨c, hc⟩⟩
      have hfilt_eq : RowSyms.filter (sharesEmptyCell R r k) = sharedSymbols R r k := by
        ext t; simp only [Finset.mem_filter, mem_sharedSymbols]
        exact ⟨fun h ↦ h.2, fun ht ↦ ⟨hsub (mem_sharedSymbols.mpr ht), ht⟩⟩
      rw [← Finset.card_filter, hfilt_eq]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [Finset.card_filter]
  rw [hswap]; refine Finset.sum_congr rfl fun t ht ↦ ?_
  obtain ⟨c, hc⟩ := mem_symRows.mp (Finset.mem_filter.mp ht).2
  have hfilt_eq : Er.filter (sharesEmptyCell R r · t) = (symCols R t).erase c := by
    ext k; simp only [Er, Finset.mem_filter, Finset.mem_univ, true_and, sharesEmptyCell_iff,
      Finset.mem_erase, mem_symCols]
    refine ⟨?_, fun ⟨hne, j, hjk⟩ ↦ ?_⟩
    · rintro ⟨hk_none, _, _, j, hjk⟩
      refine ⟨fun heq ↦ ?_, j, hjk⟩; rw [heq, hc] at hk_none; cases hk_none
    · have hne_pair : (r, c) ≠ (j, k) := fun h ↦ hne (Prod.mk.inj h).2.symm
      exact ⟨hR.rect_empty_left hne_pair hc hjk, hR.rect_empty_left hne_pair hc hjk,
        ⟨c, hc⟩, j, hjk⟩
  rw [hfilt_eq, Finset.card_erase_of_mem (mem_symCols.mpr ⟨r, hc⟩), card_symCols_eq_symFreq hR t]

private lemma symFreq_ne_of_freqCount_zero {F K s : ℕ} {R : Fin F → Fin K → Option (Fin s)}
    {d : ℕ} (hd : freqCount R d = 0) {t : Fin s} (ht : t ∈ usedSymbols R) : symFreq R t ≠ d :=
  fun h ↦ by
    have : 0 < freqCount R d := by
      rw [freqCount_def]; exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, h⟩⟩
    omega

private lemma not_isPDA_ofNatGrid_rect {F K Z s : ℕ} (g : Fin F → Fin K → ℕ)
    {j₁ j₂ : Fin F} {k₁ k₂ : Fin K} (hne : (j₁, k₁) ≠ (j₂, k₂))
    (h1 : g j₁ k₁ = g j₂ k₂) (h1nz : 1 ≤ g j₁ k₁) (hle : g j₁ k₁ ≤ s)
    (h2nz : 1 ≤ g j₁ k₂) (hle2 : g j₁ k₂ ≤ s) :
    ¬IsPDA F K Z (ofNatGrid (s := s) g) := fun hR ↦ by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g j₁ k₁ ≠ 0)
  have hm' : g j₂ k₂ = m.succ := h1.symm.trans hm
  have ht1 : ofNatGrid (s := s) g j₁ k₁ = some ⟨m, by omega⟩ := by
    rw [ofNatGrid_def, hm]; simp [(by omega : m < s)]
  have ht2 : ofNatGrid (s := s) g j₂ k₂ = some ⟨m, by omega⟩ := by
    rw [ofNatGrid_def, hm']; simp [(by omega : m < s)]
  have hnone := hR.rect_empty_left hne ht1 ht2
  obtain ⟨m₂, hm₂⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g j₁ k₂ ≠ 0)
  rw [ofNatGrid_def, hm₂] at hnone; simp [(by omega : m₂ < s)] at hnone

end Helpers

section SmallF5Z3

/-- Explicit optimal `2`-`PDA(5, 2, 3)` array. -/
def fig2Grid1 : Fin 5 → Fin 2 → Option (Fin 2) :=
  ofNatGrid (s := 2) fun j k ↦ match (j.val, k.val) with
    | (0, 0) | (2, 1) => 1 | (1, 0) | (3, 1) => 2 | _ => 0

/-- `fig2Grid1` is a valid `PDA(5, 2, 3)` over `Fin 2`. -/
theorem isPDA_fig2Grid1 : IsPDA 5 2 3 fig2Grid1 := isPDA_ofNatGrid_five

/-- Explicit 3-symbol `5 × 3` candidate grid whose `(0, 0)` and `(4, 2)` entries equal `1` while
`(0, 2)` equals `3`. -/
def fig2Grid2 : Fin 5 → Fin 3 → Option (Fin 3) :=
  ofNatGrid (s := 3) fun j k ↦ match (j.val, k.val) with
    | (0, 0) | (2, 1) | (4, 2) => 1 | (1, 0) | (3, 1) => 2 | (0, 2) => 3 | _ => 0

/-- `fig2Grid2` fails the PDA rectangle condition at `(0, 0)` and `(4, 2)`. -/
theorem not_isPDA_fig2Grid2 : ¬IsPDA 5 3 3 fig2Grid2 :=
  not_isPDA_ofNatGrid_rect _ (j₁ := 0) (k₁ := 0) (j₂ := 4) (k₂ := 2) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Explicit optimal `3`-`PDA(5, 3, 3)` array. -/
def small53Grid3 : Fin 5 → Fin 3 → Option (Fin 3) :=
  ofNatGrid (s := 3) fun j k ↦ match (j.val, k.val) with
    | (0, 0) | (1, 1) | (2, 2) => 1 | (3, 1) | (4, 2) => 2 | (4, 0) => 3 | _ => 0

/-- `small53Grid3` is a valid `PDA(5, 3, 3)` over `Fin 3`. -/
theorem isPDA_small53Grid3 : IsPDA 5 3 3 small53Grid3 := isPDA_ofNatGrid_five

/-- Explicit 3-symbol `5 × 4` candidate grid whose `(0, 0)` and `(4, 2)` entries equal `1` while
`(0, 2)` equals `3`. -/
def fig2Grid3 : Fin 5 → Fin 4 → Option (Fin 3) :=
  ofNatGrid (s := 3) fun j k ↦ match (j.val, k.val) with
    | (0, 0) | (2, 1) | (4, 2) => 1 | (1, 0) | (3, 1) | (4, 3) => 2 | (0, 2) | (2, 3) => 3 | _ => 0

/-- `fig2Grid3` fails the PDA rectangle condition at `(0, 0)` and `(4, 2)`. -/
theorem not_isPDA_fig2Grid3 : ¬IsPDA 5 4 3 fig2Grid3 :=
  not_isPDA_ofNatGrid_rect _ (j₁ := 0) (k₁ := 0) (j₂ := 4) (k₂ := 2) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Explicit optimal `3`-`PDA(5, 4, 3)` array. -/
def small53Grid4 : Fin 5 → Fin 4 → Option (Fin 3) :=
  ofNatGrid (s := 3) fun j k ↦ match (j.val, k.val) with
    | (0, 0) | (1, 1) | (2, 2) => 1 | (0, 3) | (3, 1) | (4, 2) => 2 | (1, 3) | (4, 0) => 3 | _ => 0

/-- `small53Grid4` is a valid `PDA(5, 4, 3)` over `Fin 3`. -/
theorem isPDA_small53Grid4 : IsPDA 5 4 3 small53Grid4 := isPDA_ofNatGrid_five

/-- Explicit optimal `4`-`PDA(5, 6, 3)` array. -/
def fig2Grid4 : Fin 5 → Fin 6 → Option (Fin 4) :=
  ofNatGrid (s := 4) fun j k ↦ match (j.val, k.val) with
    | (0, 0) | (1, 1) | (2, 2) => 1 | (1, 3) | (2, 4) | (3, 0) => 2
    | (0, 3) | (2, 5) | (3, 1) => 3 | (0, 4) | (1, 5) | (4, 2) => 4 | _ => 0

/-- `fig2Grid4` is a valid `PDA(5, 6, 3)` over `Fin 4`. -/
theorem isPDA_fig2Grid4 : IsPDA 5 6 3 fig2Grid4 := isPDA_ofNatGrid_five

/-- The canonical `5`-`RPDA(5, 10, 3)` array. -/
def rpda5103Grid : Fin 5 → Fin 10 → Option (Fin 5) :=
  ofNatGrid (s := 5) fun j k ↦ match (j.val, k.val) with
    | (1, 9) | (2, 8) | (3, 7) | (4, 6) => 1 | (0, 9) | (2, 5) | (3, 4) | (4, 3) => 2
    | (0, 8) | (1, 5) | (3, 2) | (4, 1) => 3 | (0, 7) | (1, 4) | (2, 2) | (4, 0) => 4
    | (0, 6) | (1, 3) | (2, 1) | (3, 0) => 5 | _ => 0

/-- `rpda5103Grid` is a valid `PDA(5, 10, 3)` over `Fin 5`. -/
theorem isPDA_rpda5103Grid : IsPDA 5 10 3 rpda5103Grid := isPDA_ofNatGrid_five

/-- `rpda5103Grid` is a restricted PDA (`RPDA(5, 10, 3)`). -/
theorem isRPDA_rpda5103Grid : IsRPDA 5 10 3 rpda5103Grid :=
  isRPDA_def.mpr ⟨isPDA_rpda5103Grid, by decide⟩

private lemma minPackets_five_three_le (K : ℕ) :
    minPackets 5 K 3 (by decide) ≤
      if K % 10 = 0 ∨ K % 10 = 9 then (K + 1) / 2 else (K + 1) / 2 + 1 := by
  have hmul : ∀ m : ℕ, 1 ≤ m → minPackets 5 (10 * m) 3 (by decide) ≤ 5 * m := fun m hm ↦ by
    rcases exists_isRPDA_mul (by decide : 3 ≤ 5) (by decide) isRPDA_rpda5103Grid m hm with ⟨R, hR⟩
    have hle := minPackets_le_of_isPDA (by decide : 3 ≤ 5) hR.1
    rw [Fintype.card_fin] at hle; simpa [Nat.mul_comm] using hle
  have hsub : ∀ m : ℕ, 1 ≤ m → minPackets 5 (10 * m - 1) 3 (by decide) ≤ 5 * m := fun m hm ↦ by
    rcases exists_isRPDA_mul (by decide : 3 ≤ 5) (by decide) isRPDA_rpda5103Grid m hm with ⟨R, hR⟩
    rcases exists_isRPDA_sub (by decide : 3 ≤ 5) (by omega) hR (x := 1) (by omega) (by decide)
      with ⟨R', hR'⟩
    have hle := minPackets_le_of_isPDA (by decide : 3 ≤ 5) hR'.1
    rw [Fintype.card_fin] at hle; simpa [Nat.mul_comm] using hle
  have hsmall : ∀ r < 9, minPackets 5 r 3 (by decide) ≤ (r + 1) / 2 + 1 := fun r hr ↦ by
    have h2 : minPackets 5 2 3 (by decide) ≤ 2 := by
      simpa using minPackets_le_of_isPDA (by decide) isPDA_fig2Grid1
    have h4 : minPackets 5 4 3 (by decide) ≤ 3 := by
      simpa using minPackets_le_of_isPDA (by decide) isPDA_small53Grid4
    have h6 : minPackets 5 6 3 (by decide) ≤ 4 := by
      simpa using minPackets_le_of_isPDA (by decide) isPDA_fig2Grid4
    have h9 : minPackets 5 9 3 (by decide) ≤ 5 := by simpa using hsub 1 (by decide)
    rcases (by omega : r = 0 ∨ (1 ≤ r ∧ r ≤ 2) ∨ (3 ≤ r ∧ r ≤ 4) ∨
        (5 ≤ r ∧ r ≤ 6) ∨ (7 ≤ r ∧ r ≤ 8))
      with rfl | ⟨_, hr2⟩ | ⟨_, hr4⟩ | ⟨_, hr6⟩ | ⟨_, hr8⟩
    · simp [minPackets_zero_cols 5 3 (by decide)]
    · have := minPackets_mono_K (by decide : 3 ≤ 5) hr2; omega
    · have := minPackets_mono_K (by decide : 3 ≤ 5) hr4; omega
    · have := minPackets_mono_K (by decide : 3 ≤ 5) hr6; omega
    · have := minPackets_mono_K (by decide : 3 ≤ 5) (by omega : r ≤ 9); omega
  let l := K / 10; let r := K % 10
  have hK : K = 10 * l + r := (Nat.div_add_mod K 10).symm
  have hr : r < 10 := Nat.mod_lt K (by decide)
  have hbase : minPackets 5 (10 * l) 3 (by decide) ≤ 5 * l := by
    rcases Nat.eq_zero_or_pos l with hl0 | hl_pos
    · simp [hl0, minPackets_zero_cols 5 3 (by decide)]
    · exact hmul l hl_pos
  split_ifs with h09
  · rcases h09 with hr0 | hr9
    · rw [(by omega : K = 10 * l)]; exact hbase.trans (by omega)
    · rw [(by omega : K = 10 * (l + 1) - 1)]; exact (hsub (l + 1) (by omega)).trans (by omega)
  · have hadd := minPackets_add_le (by decide : 3 ≤ 5) (10 * l) r
    have := hsmall r (by omega); rw [← hK] at hadd; omega

private lemma le_minPackets_five_three (K : ℕ) :
    (if K % 10 = 0 ∨ K % 10 = 9 then (K + 1) / 2 else (K + 1) / 2 + 1) ≤
      minPackets 5 K 3 (by decide) := by
  have hceil : (K + 1) / 2 ≤ minPackets 5 K 3 (by decide) := by
    have h := ceil_div_le_minPackets 5 K 3 (by decide)
    have heq : (K * (5 - 3) + 3) / (3 + 1) = (K + 1) / 2 := by omega
    rwa [heq] at h
  split_ifs with hcase
  · exact hceil
  · by_contra hlt
    classical
    have hle_s : minPackets 5 K 3 (by decide) ≤ (K + 1) / 2 := by omega
    let s := (K + 1) / 2
    obtain ⟨R, hR⟩ := minPackets_spec 5 K 3 (by decide)
    have hs_eq : minPackets 5 K 3 (by decide) = s := le_antisymm hle_s hceil
    generalize minPackets 5 K 3 (by decide) = n at R hR hs_eq
    subst hs_eq
    by_cases hmod2 : K % 2 = 0
    · have heq : Fintype.card (Fin s) * (3 + 1) = K * (5 - 3) := by rw [Fintype.card_fin]; omega
      have hdvd := dvd_choose_of_isPDA_eq_div hR (by decide) heq
      rw [(by decide : Nat.choose 5 3 = 10)] at hdvd; omega
    · have hcard_le : (usedSymbols R).card ≤ s := by simpa using card_usedSymbols_le R
      have hsum_card : freqCount R 1 + freqCount R 2 + freqCount R 3 + freqCount R 4 =
          (usedSymbols R).card := by
        have h := sum_freqCount_eq_card hR
        rw [show (3 : ℕ) + 1 = 4 by rfl, (by decide : Finset.Icc 1 4 = {1, 2, 3, 4})] at h
        simpa [add_assoc] using h
      have hsum_mul : freqCount R 1 + 2 * freqCount R 2 + 3 * freqCount R 3 + 4 * freqCount R 4 =
          2 * K := by
        have h := sum_mul_freqCount_eq hR (by decide : 3 ≤ 5)
        rw [show (3 : ℕ) + 1 = 4 by rfl, (by decide : Finset.Icc 1 4 = {1, 2, 3, 4}),
          (by omega : K * (5 - 3) = 2 * K)] at h
        simpa [add_assoc] using h
      have ha1 : freqCount R 1 = 0 := by omega
      have ha23 : 2 * freqCount R 2 + freqCount R 3 = 2 := by omega
      let S4 : Finset (Fin s) := (usedSymbols R).filter fun t ↦ symFreq R t = 4
      let Slow : Finset (Fin s) := (usedSymbols R).filter fun t ↦ symFreq R t ≤ 3
      have hS4_card : S4.card = freqCount R 4 := (freqCount_def R 4).symm
      have hSlow_card : Slow.card = freqCount R 2 + freqCount R 3 := by
        have hSlow_eq : (usedSymbols R).filter (fun t ↦ ¬symFreq R t = 4) = Slow := by
          ext t; simp only [Slow, Finset.mem_filter]
          exact ⟨fun ⟨hu, hne⟩ ↦ ⟨hu, by have := symFreq_le_succ_empty hR t; omega⟩,
            fun ⟨hu, hle⟩ ↦ ⟨hu, by omega⟩⟩
        have hpart := (Finset.card_filter_add_card_filter_not (s := usedSymbols R)
          (fun t ↦ symFreq R t = 4)).symm
        rw [hSlow_eq] at hpart; change _ = S4.card + Slow.card at hpart; omega
      have hrow_rel : ∀ r : Fin 5,
          5 * (S4.filter fun t ↦ r ∉ symRows R t).card +
            (Finset.univ.filter fun k : Fin K ↦
              (R r k).isSome ∧ ∃ r' : Fin 5, r' ≠ r ∧ ∃ t' ∈ Slow, R r' k = some t').card =
          freqCount R 4 + (Slow.filter fun t ↦ r ∈ symRows R t).card := fun r ↦ by
        let nr := (S4.filter fun t ↦ r ∉ symRows R t).card
        let FilledRow : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ (R r k).isSome
        let Dr : Finset (Fin K) := FilledRow.filter fun k : Fin K ↦
          ∃ r' : Fin 5, r' ≠ r ∧ ∃ t' ∈ Slow, R r' k = some t'
        let Rest : Finset (Fin K) := FilledRow.filter fun k : Fin K ↦
          ¬(∃ r' : Fin 5, r' ≠ r ∧ ∃ t' ∈ Slow, R r' k = some t')
        have hDr_eq : Dr = Finset.univ.filter fun k : Fin K ↦
            (R r k).isSome ∧ ∃ r' : Fin 5, r' ≠ r ∧ ∃ t' ∈ Slow, R r' k = some t' := by
          ext k; simp [Dr, FilledRow]
        rw [← hDr_eq]
        have hfr_syms : FilledRow.card = (S4.filter fun t ↦ r ∈ symRows R t).card +
            (Slow.filter fun t ↦ r ∈ symRows R t).card := by
          let RowSyms : Finset (Fin s) := (usedSymbols R).filter fun t ↦ r ∈ symRows R t
          have hpart := (Finset.card_filter_add_card_filter_not (s := RowSyms)
            (fun t ↦ symFreq R t = 4)).symm
          have h1 : RowSyms.filter (fun t ↦ symFreq R t = 4) =
              S4.filter (fun t ↦ r ∈ symRows R t) := by
            ext t; simp only [RowSyms, S4, Finset.mem_filter]; tauto
          have h2 : RowSyms.filter (fun t ↦ ¬(symFreq R t = 4)) =
              Slow.filter (fun t ↦ r ∈ symRows R t) := by
            ext t; simp only [RowSyms, Slow, Finset.mem_filter]
            exact ⟨fun ⟨⟨hu, hr⟩, hne⟩ ↦ ⟨⟨hu, by have := symFreq_le_succ_empty hR t; omega⟩, hr⟩,
              fun ⟨⟨hu, hle⟩, hr⟩ ↦ ⟨⟨hu, hr⟩, by omega⟩⟩
          rw [card_filledRow_eq_rowSyms hR r, hpart, h1, h2]
        have hS4_split : freqCount R 4 = nr + (S4.filter fun t ↦ r ∈ symRows R t).card := by
          rw [← hS4_card]; simpa [nr] using (Finset.card_filter_add_card_filter_not (s := S4)
            (fun t ↦ r ∉ symRows R t)).symm
        have hpart : FilledRow.card = Dr.card + Rest.card :=
          (Finset.card_filter_add_card_filter_not _).symm
        let Target := (S4.filter fun t ↦ r ∉ symRows R t) ×ˢ (Finset.univ.erase r)
        have hcol2 : ∀ k : Fin K, (Finset.univ.filter fun j : Fin 5 ↦ (R j k).isSome).card = 2 :=
          fun k ↦ by simpa using hR.card_filled_col (by decide : 3 ≤ 5) k
        have hle1 : Rest.card ≤ Target.card := by
          refine card_le_of_exists_unique Rest Target (fun k p ↦ p.2 ≠ r ∧ R p.2 k = some p.1) ?_
            (fun _ _ _ _ _ _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hR.row_inj h1 h2)
          intro k hk
          let FilledCol := Finset.univ.filter fun j : Fin 5 ↦ (R j k).isSome
          have hr_mem : r ∈ FilledCol := Finset.mem_filter.mpr
            ⟨Finset.mem_univ r, (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2⟩
          obtain ⟨r', hr'_er⟩ := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem hr_mem, hcol2 k]; decide : 0 < (FilledCol.erase r).card)
          rcases Finset.mem_erase.mp hr'_er with ⟨hr'_ne, hr'_fil⟩
          rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hr'_fil).2 with ⟨t', ht'_eq⟩
          have ht'_used : t' ∈ usedSymbols R := mem_usedSymbols.mpr ⟨r', k, ht'_eq⟩
          have ht'_4 : symFreq R t' = 4 := by
            have : ¬(symFreq R t' ≤ 3) := fun hle3 ↦ (Finset.mem_filter.mp hk).2
              ⟨r', hr'_ne, t', Finset.mem_filter.mpr ⟨ht'_used, hle3⟩, ht'_eq⟩
            have := symFreq_le_succ_empty hR t'; omega
          have hr_not_in : r ∉ symRows R t' := fun hr_in ↦ by
            obtain ⟨c, hc⟩ := mem_symRows.mp hr_in
            have hnone := hR.rect_empty_left (fun h ↦ hr'_ne (Prod.mk.inj h).1.symm) hc ht'_eq
            have hsome := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
            rw [hnone] at hsome; cases hsome
          exact ⟨(t', r'), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨ht'_used, ht'_4⟩, hr_not_in⟩,
             Finset.mem_erase.mpr ⟨hr'_ne, Finset.mem_univ r'⟩⟩, hr'_ne, ht'_eq⟩
        have hle2 : Target.card ≤ Rest.card := by
          refine card_le_of_exists_unique Target Rest (fun p k ↦ p.2 ≠ r ∧ R p.2 k = some p.1) ?_ ?_
          · rintro ⟨t', r'⟩ hp
            rcases Finset.mem_product.mp hp with ⟨ht'_S4, hr'_er⟩
            rcases Finset.mem_filter.mp ht'_S4 with ⟨ht'_filt, hr_not_in⟩
            have ht'_4 : symFreq R t' = 4 := (Finset.mem_filter.mp ht'_filt).2
            have hr'_ne : r' ≠ r := (Finset.mem_erase.mp hr'_er).1
            have hrows_card : (symRows R t').card = 4 := (card_symRows_eq_symFreq hR t').trans ht'_4
            have heq_rows : symRows R t' = Finset.univ.erase r := Finset.eq_of_subset_of_card_le
              (fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hr_not_in (h ▸ hx), Finset.mem_univ x⟩)
              (by rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
                Fintype.card_fin, hrows_card])
            obtain ⟨k, hk_eq⟩ := mem_symRows.mp
              (heq_rows ▸ Finset.mem_erase.mpr ⟨hr'_ne, Finset.mem_univ r'⟩)
            have hemp_eq : (symRows R t').erase r' = emptyRows R k := Finset.eq_of_subset_of_card_le
              (fun x hx ↦ by
                rcases Finset.mem_erase.mp hx with ⟨hx_ne, hx_in⟩
                obtain ⟨c, hc⟩ := mem_symRows.mp hx_in
                exact mem_emptyRows.mpr
                  (hR.rect_empty_left (fun h ↦ hx_ne (Prod.mk.inj h).1) hc hk_eq))
              (by rw [hR.card_emptyRows k, Finset.card_erase_of_mem (mem_symRows.mpr ⟨k, hk_eq⟩),
                hrows_card])
            have hr_some : (R r k).isSome := by
              rw [Option.isSome_iff_ne_none]; intro hnone
              exact hr_not_in (Finset.mem_of_mem_erase (hemp_eq ▸ mem_emptyRows.mpr hnone))
            refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ k, hr_some⟩,
              ?_⟩, hr'_ne, hk_eq⟩
            rintro ⟨r'', hr''_ne, t'', ht''_slow, hr''_eq⟩
            have hr''_eq_r' : r'' = r' := by
              by_contra hne
              have : r'' ∈ emptyRows R k := hemp_eq ▸ Finset.mem_erase.mpr
                ⟨hne, heq_rows ▸ Finset.mem_erase.mpr ⟨hr''_ne, Finset.mem_univ r''⟩⟩
              rw [mem_emptyRows, hr''_eq] at this; cases this
            subst hr''_eq_r'; rw [hk_eq] at hr''_eq
            have hle3 : symFreq R t' ≤ 3 :=
              (Option.some.inj hr''_eq) ▸ (Finset.mem_filter.mp ht''_slow).2
            omega
          · rintro ⟨t₁, r₁⟩ _ ⟨t₂, r₂⟩ _ k hk ⟨hr₁_ne, h1⟩ ⟨hr₂_ne, h2⟩
            let FilledCol := Finset.univ.filter fun j : Fin 5 ↦ (R j k).isSome
            have hr_mem : r ∈ FilledCol := Finset.mem_filter.mpr
              ⟨Finset.mem_univ r, (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2⟩
            have hr_eq : r₁ = r₂ := Finset.card_le_one.mp
              (by rw [Finset.card_erase_of_mem hr_mem, hcol2 k] : (FilledCol.erase r).card ≤ 1)
              r₁ (Finset.mem_erase.mpr ⟨hr₁_ne, Finset.mem_filter.mpr
                ⟨Finset.mem_univ r₁, by simp [h1]⟩⟩)
              r₂ (Finset.mem_erase.mpr ⟨hr₂_ne, Finset.mem_filter.mpr
                ⟨Finset.mem_univ r₂, by simp [h2]⟩⟩)
            subst hr_eq; rw [h1] at h2; exact Prod.ext (Option.some.inj h2) rfl
        have hTarget_card : Target.card = 4 * nr := by
          rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ r),
            Finset.card_univ, Fintype.card_fin]; simpa [nr] using Nat.mul_comm nr 4
        have hRest_eq : Rest.card = 4 * nr := (le_antisymm hle1 hle2).trans hTarget_card
        omega
      have hex_r₀ : ∃ r₀ : Fin 5, ∀ t ∈ Slow, r₀ ∈ symRows R t := by
        by_cases ha2_one : freqCount R 2 = 1
        · obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp (by omega : Slow.card = 1)
          obtain ⟨r₀, k₀, hr₀k₀⟩ := mem_usedSymbols.mp
            (Finset.mem_filter.mp (ht₀ ▸ Finset.mem_singleton_self t₀)).1
          exact ⟨r₀, fun t ht ↦ by
            rw [ht₀, Finset.mem_singleton] at ht; subst ht; exact mem_symRows.mpr ⟨k₀, hr₀k₀⟩⟩
        · obtain ⟨t₁, t₂, _, hSlow_eq⟩ := Finset.card_eq_two.mp (by omega : Slow.card = 2)
          have hfreq3 : ∀ t ∈ Slow, symFreq R t = 3 := fun t ht ↦ by
            have ht_u := (Finset.mem_filter.mp ht).1
            have := symFreq_pos_iff_mem_usedSymbols.mpr ht_u; have := (Finset.mem_filter.mp ht).2
            have := symFreq_ne_of_freqCount_zero ha1 ht_u
            have := symFreq_ne_of_freqCount_zero (by omega : freqCount R 2 = 0) ht_u; omega
          have hr1_card : (symRows R t₁).card = 3 :=
            (card_symRows_eq_symFreq hR t₁).trans (hfreq3 t₁ (by rw [hSlow_eq]; simp))
          have hr2_card : (symRows R t₂).card = 3 :=
            (card_symRows_eq_symFreq hR t₂).trans (hfreq3 t₂ (by rw [hSlow_eq]; simp))
          obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (by
            have := Finset.card_union_add_card_inter (symRows R t₁) (symRows R t₂)
            have : (symRows R t₁ ∪ symRows R t₂).card ≤ 5 := by
              simpa using Finset.card_le_univ (symRows R t₁ ∪ symRows R t₂)
            omega : 0 < (symRows R t₁ ∩ symRows R t₂).card)
          rcases Finset.mem_inter.mp hr₀ with ⟨hr₁, hr₂⟩
          refine ⟨r₀, fun t ht ↦ ?_⟩
          rw [hSlow_eq] at ht; rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact hr₁
          · exact Finset.mem_singleton.mp ht' ▸ hr₂
      obtain ⟨r₀, hr₀_all⟩ := hex_r₀
      have hd_eq : (Finset.univ.filter fun k : Fin K ↦
          (R r₀ k).isSome ∧ ∃ r' : Fin 5, r' ≠ r₀ ∧ ∃ t' ∈ Slow, R r' k = some t').card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro k _ ⟨hr₀_some, r', hr'_ne, t', ht'_slow, hr'_eq⟩
        obtain ⟨c, hc⟩ := mem_symRows.mp (hr₀_all t' ht'_slow)
        have hnone := hR.rect_empty_left (fun h ↦ hr'_ne (Prod.mk.inj h).1.symm) hc hr'_eq
        rw [hnone] at hr₀_some; cases hr₀_some
      have hrel := hrow_rel r₀
      rw [Finset.filter_true_of_mem hr₀_all, hd_eq] at hrel; omega

/-- Exact minimum packet count `s(5, K, 3)` for all `K : ℕ`. -/
theorem minPackets_five_three (K : ℕ) :
    minPackets 5 K 3 (by decide) =
      if K % 10 = 0 ∨ K % 10 = 9 then (K + 1) / 2 else (K + 1) / 2 + 1 :=
  le_antisymm (minPackets_five_three_le K) (le_minPackets_five_three K)

/-- Exact minimum packet count `s(5, K, 3)` expressed using `Nat.ceil ((K : ℚ) / 2)`. -/
theorem minPackets_five_three_eq_ceil (K : ℕ) :
    minPackets 5 K 3 (by decide) =
      if K % 10 = 0 ∨ K % 10 = 9 then Nat.ceil ((K : ℚ) / 2) else Nat.ceil ((K : ℚ) / 2) + 1 := by
  rw [minPackets_five_three K, show Nat.ceil ((K : ℚ) / 2) = (K + 1) / 2 from
    by simpa using natCeil_div_eq K 2 (by decide)]

/-- Explicit values of `s(5, K, 3)` for `1 ≤ K ≤ 10`. -/
theorem minPackets_five_three_le_ten :
    minPackets 5 1 3 (by decide) = 2 ∧ minPackets 5 2 3 (by decide) = 2 ∧
    minPackets 5 3 3 (by decide) = 3 ∧ minPackets 5 4 3 (by decide) = 3 ∧
    minPackets 5 5 3 (by decide) = 4 ∧ minPackets 5 6 3 (by decide) = 4 ∧
    minPackets 5 7 3 (by decide) = 5 ∧ minPackets 5 8 3 (by decide) = 5 ∧
    minPackets 5 9 3 (by decide) = 5 ∧ minPackets 5 10 3 (by decide) = 5 := by
  simp only [minPackets_five_three]; decide

end SmallF5Z3

section SmallF5Z2

private def pda512Grid : Fin 5 → Fin 1 → Option (Fin 3) :=
  ofNatGrid (s := 3) fun j _ ↦ match j.val with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 0

private lemma isPDA_pda512Grid : IsPDA 5 1 2 pda512Grid := isPDA_ofNatGrid_five

/-- Explicit optimal `5`-`PDA(5, 3, 2)` array. -/
def pda532Grid : Fin 5 → Fin 3 → Option (Fin 5) :=
  ofNatGrid (s := 5) fun j k ↦ match (j.val, k.val) with
    | (0, 0) | (3, 1) => 1 | (1, 0) | (4, 1) => 2 | (2, 0) | (3, 2) => 3
    | (1, 2) | (2, 1) => 4 | (0, 2) => 5 | _ => 0

/-- `pda532Grid` is a valid `PDA(5, 3, 2)` over `Fin 5`. -/
theorem isPDA_pda532Grid : IsPDA 5 3 2 pda532Grid := isPDA_ofNatGrid_five

/-- Explicit optimal `6`-`PDA(5, 4, 2)` array. -/
def pda542Grid : Fin 5 → Fin 4 → Option (Fin 6) :=
  ofNatGrid (s := 6) fun j k ↦ match (j.val, k.val) with
    | (0, 0) | (3, 1) => 1 | (1, 0) | (4, 2) => 2 | (2, 0) | (3, 3) => 3
    | (0, 2) | (1, 1) => 4 | (0, 3) | (2, 1) => 5 | (1, 3) | (2, 2) => 6 | _ => 0

/-- `pda542Grid` is a valid `PDA(5, 4, 2)` over `Fin 6`. -/
theorem isPDA_pda542Grid : IsPDA 5 4 2 pda542Grid := isPDA_ofNatGrid_five

/-- An optimal `7`-`PDA(5, 5, 2)` array. -/
def pda552Grid : Fin 5 → Fin 5 → Option (Fin 7) :=
  ofNatGrid (s := 7) fun j k ↦ match (j.val, k.val) with
    | (0, 2) | (1, 0) | (2, 1) => 1 | (0, 3) | (3, 0) => 2 | (1, 3) | (3, 1) => 3
    | (2, 3) | (3, 2) => 4 | (0, 4) | (4, 0) => 5 | (1, 4) | (4, 1) => 6
    | (2, 4) | (4, 2) => 7 | _ => 0

/-- `pda552Grid` is a valid `PDA(5, 5, 2)` over `Fin 7`. -/
theorem isPDA_pda552Grid : IsPDA 5 5 2 pda552Grid := isPDA_ofNatGrid_five

/-- Explicit optimal `8`-`PDA(5, 6, 2)` array. -/
def pda562Grid : Fin 5 → Fin 6 → Option (Fin 8) :=
  ofNatGrid (s := 8) fun j k ↦ match (j.val, k.val) with
    | (0, 2) | (1, 0) | (2, 1) => 1 | (2, 4) | (3, 5) | (4, 3) => 2 | (0, 3) | (3, 0) => 3
    | (1, 3) | (3, 1) => 4 | (1, 4) | (3, 2) => 5 | (0, 5) | (4, 0) => 6
    | (0, 4) | (4, 1) => 7 | (1, 5) | (4, 2) => 8 | _ => 0

/-- `pda562Grid` is a valid `PDA(5, 6, 2)` over `Fin 8`. -/
theorem isPDA_pda562Grid : IsPDA 5 6 2 pda562Grid := isPDA_ofNatGrid_five

/-- Explicit optimal `9`-`PDA(5, 7, 2)` array obtained by deleting 3 columns of `rpda5102Grid`. -/
def pda572Grid : Fin 5 → Fin 7 → Option (Fin 9) :=
  ofNatGrid (s := 9) fun j k ↦ match (j.val, k.val) with
    | (2, 0) | (1, 1) | (0, 4) => 1 | (3, 0) | (1, 2) | (0, 5) => 2 | (4, 0) | (1, 3) | (0, 6) => 3
    | (3, 1) | (2, 2) => 4 | (4, 1) | (2, 3) => 5 | (4, 2) | (3, 3) => 6
    | (3, 4) | (2, 5) => 7 | (4, 4) | (2, 6) => 8 | (4, 5) | (3, 6) => 9 | _ => 0

/-- `pda572Grid` is a valid `PDA(5, 7, 2)` over `Fin 9`. -/
theorem isPDA_pda572Grid : IsPDA 5 7 2 pda572Grid := isPDA_ofNatGrid_five

/-- The canonical `10`-`RPDA(5, 10, 2)` array. -/
def rpda5102Grid : Fin 5 → Fin 10 → Option (Fin 10) :=
  ofNatGrid (s := 10) fun j k ↦ match (j.val, k.val) with
    | (2, 0) | (1, 1) | (0, 4) => 1 | (3, 0) | (1, 2) | (0, 5) => 2 | (4, 0) | (1, 3) | (0, 6) => 3
    | (3, 1) | (2, 2) | (0, 7) => 4 | (4, 1) | (2, 3) | (0, 8) => 5 | (4, 2) | (3, 3) | (0, 9) => 6
    | (3, 4) | (2, 5) | (1, 7) => 7 | (4, 4) | (2, 6) | (1, 8) => 8 | (4, 5) | (3, 6) | (1, 9) => 9
    | (4, 7) | (3, 8) | (2, 9) => 10 | _ => 0

/-- `rpda5102Grid` is a valid `PDA(5, 10, 2)` over `Fin 10`. -/
theorem isPDA_rpda5102Grid : IsPDA 5 10 2 rpda5102Grid := isPDA_ofNatGrid_five

/-- `rpda5102Grid` is a restricted PDA (`RPDA(5, 10, 2)`). -/
theorem isRPDA_rpda5102Grid : IsRPDA 5 10 2 rpda5102Grid :=
  isRPDA_def.mpr ⟨isPDA_rpda5102Grid, by decide⟩

private lemma minPackets_five_two_le (K : ℕ) :
    minPackets 5 K 2 (by decide) ≤
      if K % 10 = 0 then K else if K % 10 = 9 then K + 1 else K + 2 := by
  have hmul : ∀ m : ℕ, 1 ≤ m → minPackets 5 (10 * m) 2 (by decide) ≤ 10 * m := fun m hm ↦ by
    rcases exists_isRPDA_mul (by decide : 2 ≤ 5) (by decide) isRPDA_rpda5102Grid m hm with ⟨R, hR⟩
    have hle := minPackets_le_of_isPDA (by decide : 2 ≤ 5) hR.1
    rw [Fintype.card_fin] at hle; simpa [Nat.mul_comm] using hle
  have hsmall : ∀ r < 9, minPackets 5 r 2 (by decide) ≤ r + 2 := fun r hr ↦ by
    have h10 : minPackets 5 10 2 (by decide) ≤ 10 := by simpa using hmul 1 (by decide)
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [minPackets_zero_cols 5 2 (by decide)]
    · simpa using minPackets_le_of_isPDA (by decide) isPDA_pda512Grid
    · simpa using (minPackets_two 5 2 (by decide)).le
    · simpa using minPackets_le_of_isPDA (by decide) isPDA_pda532Grid
    · simpa using minPackets_le_of_isPDA (by decide) isPDA_pda542Grid
    · simpa using minPackets_le_of_isPDA (by decide) isPDA_pda552Grid
    · simpa using minPackets_le_of_isPDA (by decide) isPDA_pda562Grid
    · simpa using minPackets_le_of_isPDA (by decide) isPDA_pda572Grid
    · have := minPackets_mono_K (by decide : 2 ≤ 5) (by decide : 8 ≤ 10); omega
  let l := K / 10; let r := K % 10
  have hK : K = 10 * l + r := (Nat.div_add_mod K 10).symm
  have hr : r < 10 := Nat.mod_lt K (by decide)
  have hbase : minPackets 5 (10 * l) 2 (by decide) ≤ 10 * l := by
    rcases Nat.eq_zero_or_pos l with hl0 | hl_pos
    · simp [hl0, minPackets_zero_cols 5 2 (by decide)]
    · exact hmul l hl_pos
  split_ifs with h0 h9
  · rw [(by omega : K = 10 * l)]; exact hbase
  · have := minPackets_mono_K (by decide : 2 ≤ 5) (by omega : K ≤ 10 * (l + 1))
    have := hmul (l + 1) (by omega); omega
  · have hadd := minPackets_add_le (by decide : 2 ≤ 5) (10 * l) r
    have := hsmall r (by omega); rw [← hK] at hadd; omega

private lemma emptyRows_eq_erase_of_symFreq_three {K s : ℕ} {R : Fin 5 → Fin K → Option (Fin s)}
    (hR : IsPDA 5 K 2 R) {j : Fin 5} {k : Fin K} {t : Fin s}
    (hjk : R j k = some t) (ht : symFreq R t = 3) :
    (symRows R t).card = 3 ∧ emptyRows R k = (symRows R t).erase j := by
  have hrows : (symRows R t).card = 3 := (card_symRows_eq_symFreq hR t).trans ht
  refine ⟨hrows, (Finset.eq_of_subset_of_card_le (fun r hr ↦ ?_) (by
    rw [hR.card_emptyRows k, Finset.card_erase_of_mem (mem_symRows.mpr ⟨k, hjk⟩), hrows])).symm⟩
  rcases Finset.mem_erase.mp hr with ⟨hne, hr_in⟩
  obtain ⟨c, hc⟩ := mem_symRows.mp hr_in
  exact mem_emptyRows.mpr (hR.rect_empty_left (fun h ↦ hne (Prod.mk.inj h).1) hc hjk)

private lemma card_sharedSymbols_le_three {K s : ℕ} {R : Fin 5 → Fin K → Option (Fin s)}
    (hR : IsPDA 5 K 2 R) (r : Fin 5) (k : Fin K) :
    (sharedSymbols R r k).card ≤ 3 := by
  rw [← (by simpa using hR.card_filled_col (by decide : 2 ≤ 5) k :
    (Finset.univ.filter fun j : Fin 5 ↦ (R j k).isSome).card = 3)]
  refine card_le_of_exists_unique _ _ (fun u j ↦ R j k = some u) (fun u hu ↦ ?_)
    (fun _ _ _ _ _ _ h1 h2 ↦ by rw [h1] at h2; exact Option.some.inj h2)
  obtain ⟨_, _, j, hjk⟩ := mem_sharedSymbols.mp hu
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simp [hjk]⟩, hjk⟩

private lemma sum_sharedSymbols_row_eq {K s : ℕ} {R : Fin 5 → Fin K → Option (Fin s)}
    (hR : IsPDA 5 K 2 R) (r : Fin 5)
    (h1 : ∀ t ∈ usedSymbols R, r ∈ symRows R t → symFreq R t ≠ 1) :
    let Er := Finset.univ.filter fun k : Fin K ↦ R r k = none
    let S2 := (usedSymbols R).filter fun t ↦ symFreq R t = 2
    let c2 := (S2.filter fun t ↦ r ∈ symRows R t).card
    (∑ k ∈ Er, (sharedSymbols R r k).card) + c2 =
      2 * (Finset.univ.filter fun k : Fin K ↦ (R r k).isSome).card := by
  dsimp only; rw [sum_card_sharedSymbols_row hR r, card_filledRow_eq_rowSyms hR r]
  let RowSyms := (usedSymbols R).filter fun t ↦ r ∈ symRows R t
  have hpart := (Finset.sum_filter_add_sum_filter_not RowSyms (fun t ↦ symFreq R t = 2)
    (fun t ↦ symFreq R t - 1)).symm
  have hR2_eq : RowSyms.filter (fun t ↦ symFreq R t = 2) =
      ((usedSymbols R).filter fun t ↦ symFreq R t = 2).filter fun t ↦ r ∈ symRows R t := by
    ext t; simp only [RowSyms, Finset.mem_filter]; tauto
  have ht2 : ∀ t ∈ RowSyms.filter (fun t ↦ symFreq R t = 2), symFreq R t - 1 = 1 := fun t ht ↦ by
    have := (Finset.mem_filter.mp ht).2; omega
  have hR2_sum : (∑ t ∈ RowSyms.filter (fun t ↦ symFreq R t = 2), (symFreq R t - 1)) =
      (RowSyms.filter fun t ↦ symFreq R t = 2).card := by
    rw [Finset.sum_congr rfl ht2, Finset.sum_const, smul_eq_mul, mul_one]
  have ht3 : ∀ t ∈ RowSyms.filter (fun t ↦ ¬symFreq R t = 2), symFreq R t - 1 = 2 := fun t ht ↦ by
    rcases Finset.mem_filter.mp ht with ⟨ht_row, hne2⟩
    rcases Finset.mem_filter.mp ht_row with ⟨ht_u, hr_in⟩
    have := symFreq_pos_iff_mem_usedSymbols.mpr ht_u
    have := symFreq_le_succ_empty hR t; have := h1 t ht_u hr_in; omega
  have hR3_sum : (∑ t ∈ RowSyms.filter (fun t ↦ ¬symFreq R t = 2), (symFreq R t - 1)) =
      2 * (RowSyms.filter fun t ↦ ¬symFreq R t = 2).card := by
    rw [Finset.sum_congr rfl ht3, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hcard := Finset.card_filter_add_card_filter_not (s := RowSyms) (fun t ↦ symFreq R t = 2)
  change (∑ t ∈ RowSyms, (symFreq R t - 1)) + _ = 2 * RowSyms.card
  rw [← hR2_eq, hpart, hR2_sum, hR3_sum]; omega

private lemma five_row_empty_bounds {K s : ℕ} {R : Fin 5 → Fin K → Option (Fin s)}
    (hR : IsPDA 5 K 2 R) (ha1 : freqCount R 1 = 0) (ha2 : freqCount R 2 = 3) (r : Fin 5) :
    let Er := Finset.univ.filter fun k : Fin K ↦ R r k = none
    let S2 := (usedSymbols R).filter fun t ↦ symFreq R t = 2
    let c2 := (S2.filter fun t ↦ r ∈ symRows R t).card
    let B := ∑ u ∈ S2.filter (fun u ↦ r ∉ symRows R u),
      ((symCols R u).filter fun k : Fin K ↦ R r k = none).card
    2 * K - 3 ≤ 5 * Er.card ∧ c2 ≤ 3 ∧ B ≤ 2 * (3 - c2) ∧ 5 * Er.card + c2 = 2 * K + B := by
  dsimp only
  let Er : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ R r k = none
  let FilledRow : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ (R r k).isSome
  have hEr_part : Er.card + FilledRow.card = K := card_empty_add_filled_row R r
  let S2 : Finset (Fin s) := (usedSymbols R).filter fun t ↦ symFreq R t = 2
  have hS2_card : S2.card = 3 := (freqCount_def R 2).symm.trans ha2
  have hne1 : ∀ t ∈ usedSymbols R, symFreq R t ≠ 1 := fun t ht h1 ↦ by
    have : 0 < freqCount R 1 := by
      rw [freqCount_def]; exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, h1⟩⟩
    omega
  have hall_23 : ∀ t ∈ usedSymbols R, symFreq R t = 2 ∨ symFreq R t = 3 := fun t ht ↦ by
    have := symFreq_pos_iff_mem_usedSymbols.mpr ht
    have := symFreq_le_succ_empty hR t; have := hne1 t ht; omega
  let c2 := (S2.filter fun t ↦ r ∈ symRows R t).card
  let OutS2 : Finset (Fin s) := S2.filter fun u ↦ r ∉ symRows R u
  have hc2_out : c2 + OutS2.card = 3 := by
    rw [← hS2_card]; exact Finset.card_filter_add_card_filter_not _
  have hsym_sum : (∑ k ∈ Er, (sharedSymbols R r k).card) + c2 = 2 * FilledRow.card :=
    sum_sharedSymbols_row_eq hR r fun t ht _ ↦ hne1 t ht
  let B := ∑ u ∈ OutS2, ((symCols R u).filter fun k : Fin K ↦ R r k = none).card
  have hcol_sum : (∑ k ∈ Er, (sharedSymbols R r k).card) + B = 3 * Er.card := by
    have hper : ∀ k ∈ Er,
        (sharedSymbols R r k).card + (OutS2.filter fun u ↦ k ∈ symCols R u).card = 3 :=
      fun k hk ↦ by
      have hk_none : R r k = none := (Finset.mem_filter.mp hk).2
      let ColSyms : Finset (Fin s) :=
        (usedSymbols R).filter fun u ↦ ∃ j : Fin 5, R j k = some u
      have hColSyms_card : ColSyms.card = 3 := by
        rw [← (by simpa using hR.card_filled_col (by decide : 2 ≤ 5) k :
          (Finset.univ.filter fun j : Fin 5 ↦ (R j k).isSome).card = 3)]
        symm
        refine Finset.card_bij (fun j hj ↦ Option.get (R j k) (Finset.mem_filter.mp hj).2)
          (fun j hj ↦ by
            have heq : R j k = some (Option.get (R j k) (Finset.mem_filter.mp hj).2) :=
              (Option.some_get _).symm
            exact Finset.mem_filter.mpr ⟨mem_usedSymbols.mpr ⟨j, k, heq⟩, j, heq⟩)
          (fun j₁ hj₁ j₂ hj₂ heq ↦ by
            have h1 : R j₁ k = some (Option.get (R j₁ k) (Finset.mem_filter.mp hj₁).2) :=
              (Option.some_get _).symm
            have h2 : R j₂ k = some (Option.get (R j₂ k) (Finset.mem_filter.mp hj₂).2) :=
              (Option.some_get _).symm
            rw [heq] at h1; exact hR.col_inj h1 h2)
          (fun u hu ↦ by
            obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hu).2
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simp [hj]⟩, by simp [hj]⟩)
      have hpart := Finset.card_filter_add_card_filter_not (s := ColSyms) (fun u ↦ r ∈ symRows R u)
      have h1 : ColSyms.filter (fun u ↦ r ∈ symRows R u) = sharedSymbols R r k := by
        ext u; simp only [ColSyms, Finset.mem_filter, mem_sharedSymbols]
        exact ⟨fun ⟨⟨_, j, hjk⟩, hr_in⟩ ↦ ⟨hk_none, mem_symRows.mp hr_in, j, hjk⟩,
          fun ⟨_, hr_row, j, hjk⟩ ↦
            ⟨⟨mem_usedSymbols.mpr ⟨j, k, hjk⟩, j, hjk⟩, mem_symRows.mpr hr_row⟩⟩
      have h2 : ColSyms.filter (fun u ↦ ¬(r ∈ symRows R u)) =
          OutS2.filter (fun u ↦ k ∈ symCols R u) := by
        ext u; simp only [ColSyms, OutS2, S2, Finset.mem_filter, mem_symCols]
        refine ⟨?_, fun ⟨⟨⟨hu_u, _⟩, hr_not⟩, j, hjk⟩ ↦ ⟨⟨hu_u, j, hjk⟩, hr_not⟩⟩
        rintro ⟨⟨hu_u, j, hjk⟩, hr_not⟩
        rcases hall_23 u hu_u with h2 | h3
        · exact ⟨⟨⟨hu_u, h2⟩, hr_not⟩, j, hjk⟩
        · obtain ⟨_, hemp⟩ := emptyRows_eq_erase_of_symFreq_three hR hjk h3
          have hr_emp : r ∈ emptyRows R k := mem_emptyRows.mpr hk_none
          rw [hemp] at hr_emp; exact absurd (Finset.mem_of_mem_erase hr_emp) hr_not
      rw [h1, h2] at hpart; omega
    have hsum1 := Finset.sum_congr rfl hper
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm] at hsum1
    have hswap : (∑ k ∈ Er, (OutS2.filter fun u ↦ k ∈ symCols R u).card) = B := by
      rw [Finset.sum_congr rfl (fun k _ ↦ Finset.card_filter _ _), Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [← Finset.card_filter]; congr 1; ext k; simp [Er, and_comm]
    omega
  have hc2_le3 : c2 ≤ 3 := (Finset.card_filter_le _ _).trans hS2_card.le
  have hOut_card : OutS2.card = 3 - c2 := by omega
  have hB_le : B ≤ 2 * (3 - c2) := by
    calc B ≤ ∑ _u ∈ OutS2, 2 := Finset.sum_le_sum fun u hu ↦ (Finset.card_filter_le _ _).trans
          ((card_symCols_eq_symFreq hR u).trans
            (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2).le
      _ = 2 * (3 - c2) := by rw [Finset.sum_const, smul_eq_mul, hOut_card, Nat.mul_comm]
  change 2 * K - 3 ≤ 5 * Er.card ∧ c2 ≤ 3 ∧ B ≤ 2 * (3 - c2) ∧ 5 * Er.card + c2 = 2 * K + B
  exact ⟨by omega, hc2_le3, hB_le, by omega⟩

private lemma five_row_a11_lower {K s : ℕ} {R : Fin 5 → Fin K → Option (Fin s)}
    (hR : IsPDA 5 K 2 R) (ha1 : freqCount R 1 = 1) (ha2 : freqCount R 2 = 1) :
    ∃ r₁ : Fin 5, ∀ r : Fin 5, r ≠ r₁ →
      2 * K - 1 ≤ 5 * (Finset.univ.filter fun k : Fin K ↦ R r k = none).card := by
  obtain ⟨t₁, ht₁_eq⟩ := Finset.card_eq_one.mp ((freqCount_def R 1).symm.trans ha1)
  have ht₁_mem : t₁ ∈ (usedSymbols R).filter fun t ↦ symFreq R t = 1 :=
    ht₁_eq ▸ Finset.mem_singleton_self t₁
  obtain ⟨r₁, k₁, hr₁k₁⟩ := mem_usedSymbols.mp (Finset.mem_filter.mp ht₁_mem).1
  refine ⟨r₁, fun r hr_ne ↦ ?_⟩
  let Er : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ R r k = none
  have hEr_part := card_empty_add_filled_row R r
  have hne1 : ∀ t ∈ usedSymbols R, r ∈ symRows R t → symFreq R t ≠ 1 := fun t ht hr h1 ↦ by
    have hm : t ∈ (usedSymbols R).filter (fun u ↦ symFreq R u = 1) := Finset.mem_filter.mpr ⟨ht, h1⟩
    rw [ht₁_eq, Finset.mem_singleton] at hm
    obtain ⟨c, hc⟩ := mem_symRows.mp (hm ▸ hr)
    have h2 : 2 ≤ (symCols R t₁).card := by
      have := Finset.card_le_card (Finset.insert_subset (mem_symCols.mpr ⟨r₁, hr₁k₁⟩)
        (Finset.singleton_subset_iff.mpr (mem_symCols.mpr ⟨r, hc⟩)))
      rwa [Finset.card_pair (by rintro rfl; exact hr_ne (hR.col_inj hc hr₁k₁))] at this
    rw [card_symCols_eq_symFreq hR t₁, (Finset.mem_filter.mp ht₁_mem).2] at h2; omega
  have hsym := sum_sharedSymbols_row_eq hR r hne1; dsimp only at hsym
  have hc2_le1 : (((usedSymbols R).filter fun t ↦ symFreq R t = 2).filter
      fun t ↦ r ∈ symRows R t).card ≤ 1 :=
    (Finset.card_filter_le _ _).trans ((freqCount_def R 2).symm.trans ha2).le
  have hle_3Er : (∑ k ∈ Er, (sharedSymbols R r k).card) ≤ 3 * Er.card :=
    (Finset.sum_le_sum fun k (_ : k ∈ Er) ↦ card_sharedSymbols_le_three hR r k).trans_eq
      (by simp [Nat.mul_comm] : (∑ _k ∈ Er, 3) = 3 * Er.card)
  change 2 * K - 1 ≤ 5 * Er.card
  have hle2 : 2 * (Finset.univ.filter fun k : Fin K ↦ (R r k).isSome).card ≤ 3 * Er.card + 1 := by
    have hsum_le : (∑ k ∈ Er, (sharedSymbols R r k).card) +
        (((usedSymbols R).filter fun t ↦ symFreq R t = 2).filter
          fun t ↦ r ∈ symRows R t).card ≤ 3 * Er.card + 1 := Nat.add_le_add hle_3Er hc2_le1
    linarith [hsym]
  have hEr_part' : Er.card + (Finset.univ.filter fun k : Fin K ↦ (R r k).isSome).card = K :=
    hEr_part
  omega

private def nthBit (m : ℕ) : ℕ → Bool
  | 0 => m % 2 == 1
  | k + 1 => nthBit (m / 2) k

private def foldBits {α : Type*} (f : α → Bool) : List α → ℕ
  | [] => 0
  | x :: xs => 2 * foldBits f xs + if f x then 1 else 0

private lemma foldBits_lt {α : Type*} (f : α → Bool) : ∀ l : List α, foldBits f l < 2 ^ l.length
  | [] => by simp [foldBits]
  | x :: xs => by
    have ih := foldBits_lt f xs; simp only [foldBits, List.length_cons, pow_succ']
    by_cases hx : f x
    · simp [hx]; omega
    · simp [hx]; omega

private lemma nthBit_foldBits {α : Type*} (f : α → Bool) :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length), nthBit (foldBits f l) i = f l[i]
  | [], _, hi => by simp at hi
  | x :: _, 0, _ => by
    simp only [foldBits, nthBit, List.getElem_cons_zero]; by_cases hx : f x <;> simp [hx]
  | x :: xs, i + 1, hi => by
    have hdiv : (2 * foldBits f xs + if f x then 1 else 0) / 2 = foldBits f xs := by
      by_cases hx : f x
      · simp [hx]; omega
      · simp [hx]
    simp only [foldBits, nthBit, hdiv, List.getElem_cons_succ]
    exact nthBit_foldBits f xs i (by simp at hi; omega)

private def pairs5 : Finset (Finset (Fin 5)) := (Finset.univ : Finset (Fin 5)).powersetCard 2
private def triples5 : Finset (Finset (Fin 5)) := (Finset.univ : Finset (Fin 5)).powersetCard 3

private def pairOf : Fin 10 → Finset (Fin 5)
  | 0 => {0, 1} | 1 => {0, 2} | 2 => {0, 3} | 3 => {0, 4} | 4 => {1, 2}
  | 5 => {1, 3} | 6 => {1, 4} | 7 => {2, 3} | 8 => {2, 4} | _ => {3, 4}

private def tripleOf : Fin 10 → Finset (Fin 5)
  | 0 => {0, 1, 2} | 1 => {0, 1, 3} | 2 => {0, 1, 4} | 3 => {0, 2, 3} | 4 => {0, 2, 4}
  | 5 => {0, 3, 4} | 6 => {1, 2, 3} | 7 => {1, 2, 4} | 8 => {1, 3, 4} | _ => {2, 3, 4}

private def pairBits : Fin 10 → ℕ
  | 0 => 3 | 1 => 5 | 2 => 9 | 3 => 17 | 4 => 6 | 5 => 10 | 6 => 18 | 7 => 12 | 8 => 20 | _ => 24

private def tripleBits : Fin 10 → ℕ
  | 0 => 7 | 1 => 11 | 2 => 19 | 3 => 13 | 4 => 21 | 5 => 25 | 6 => 14 | 7 => 22 | 8 => 26 | _ => 28

private def checkMask (m : ℕ) : Bool :=
  let sc := (List.finRange 10).countP fun j ↦ nthBit m j.val
  let cc := (List.finRange 10).countP fun i ↦
    (List.finRange 10).any fun j ↦ nthBit m j.val && ((pairBits i &&& tripleBits j) == pairBits i)
  (sc == 0 && cc == 0) || (sc == 10 && cc == 10) || (sc == 9 && cc == 10) ||
  (decide (sc + 2 ≤ cc) && (!(sc == 2 || sc == 3 || sc == 5 || sc == 6) || decide (sc + 3 ≤ cc)) &&
    (!(sc == 4 && cc == 6) || (List.finRange 5).any fun r ↦ (List.finRange 10).all fun i ↦
      !nthBit (pairBits i) r.val || !((List.finRange 10).any fun j ↦
        nthBit m j.val && ((pairBits i &&& tripleBits j) == pairBits i))))

private lemma all_checkMask_grid :
    ∀ a ∈ List.range 32, ∀ b ∈ List.range 32, checkMask (32 * a + b) = true := by decide

private lemma all_checkMask (m : ℕ) (hm : m < 1024) : checkMask m = true := by
  have h := all_checkMask_grid (m / 32) (List.mem_range.mpr (by omega))
    (m % 32) (List.mem_range.mpr (by omega))
  rwa [Nat.div_add_mod m 32] at h

private lemma checkMask_spec (sc cc : ℕ) (p : Bool) :
    ((sc == 0 && cc == 0) || (sc == 10 && cc == 10) || (sc == 9 && cc == 10) ||
      (decide (sc + 2 ≤ cc) && (!(sc == 2 || sc == 3 || sc == 5 || sc == 6) ||
        decide (sc + 3 ≤ cc)) && (!(sc == 4 && cc == 6) || p))) = true →
    (sc = 0 ∧ cc = 0) ∨ (sc = 10 ∧ cc = 10) ∨ (sc = 9 ∧ cc = 10) ∨
      (sc + 2 ≤ cc ∧ ((sc = 2 ∨ sc = 3 ∨ sc = 5 ∨ sc = 6) → sc + 3 ≤ cc) ∧
        (sc = 4 → cc = 6 → p = true)) := by
  cases p <;> simp only [beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    Bool.false_eq_true, or_false] <;> tauto

private lemma card_filter_fin10 (p : Fin 10 → Bool) :
    (Finset.univ.filter fun j : Fin 10 ↦ p j = true).card = (List.finRange 10).countP p := by
  have heq : Finset.univ.filter (fun j : Fin 10 ↦ p j = true) =
      ((List.finRange 10).filter p).toFinset := by ext j; simp
  rw [heq, List.toFinset_card_of_nodup ((List.nodup_finRange 10).filter p),
    List.countP_eq_length_filter]

private lemma pairs_triples_cov_bound
    (S : Finset (Finset (Fin 5))) (hS : S ⊆ triples5) :
    let Cov := pairs5.filter fun P ↦ ∃ T ∈ S, P ⊆ T
    (S.card = 0 ∧ Cov.card = 0) ∨ (S.card = 10 ∧ Cov.card = 10) ∨ (S.card = 9 ∧ Cov.card = 10) ∨
    (S.card + 2 ≤ Cov.card ∧
      ((S.card = 2 ∨ S.card = 3 ∨ S.card = 5 ∨ S.card = 6) → S.card + 3 ≤ Cov.card) ∧
      (S.card = 4 → Cov.card = 6 → ∃ r : Fin 5, ∀ P ∈ pairs5, r ∈ P → ¬(∃ T ∈ S, P ⊆ T))) := by
  classical
  dsimp only
  let Cov := pairs5.filter fun P ↦ ∃ T ∈ S, P ⊆ T
  have hdec : Function.Injective pairOf ∧ Function.Injective tripleOf ∧
      Finset.univ.image pairOf = pairs5 ∧ Finset.univ.image tripleOf = triples5 ∧
      (∀ i j : Fin 10,
        decide (pairOf i ⊆ tripleOf j) = ((pairBits i &&& tripleBits j) == pairBits i)) ∧
      (∀ (r : Fin 5) (i : Fin 10), decide (r ∈ pairOf i) = nthBit (pairBits i) r.val) := by
    decide
  rcases hdec with ⟨hpair_inj, htriple_inj, hpair_img, htriple_img, hinc, hmem⟩
  let p : Fin 10 → Bool := fun j ↦ decide (tripleOf j ∈ S)
  let m := foldBits p (List.finRange 10)
  have hm_lt : m < 1024 := by simpa [m] using foldBits_lt p (List.finRange 10)
  have hm_bit : ∀ j : Fin 10, nthBit m j.val = decide (tripleOf j ∈ S) := fun j ↦ by
    simpa [m, p] using nthBit_foldBits p (List.finRange 10) j.val (by simp)
  have hS_img : (Finset.univ.filter fun j : Fin 10 ↦ nthBit m j.val = true).image tripleOf = S := by
    ext T; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hm_bit,
      decide_eq_true_eq]
    exact ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hTS ↦
      let ⟨j, _, hj⟩ := Finset.mem_image.mp (htriple_img.symm ▸ hS hTS); ⟨j, hj ▸ hTS, hj⟩⟩
  have hCov_iff : ∀ i : Fin 10,
      ((List.finRange 10).any fun j ↦
        nthBit m j.val && ((pairBits i &&& tripleBits j) == pairBits i)) = true ↔
      ∃ T ∈ S, pairOf i ⊆ T := fun i ↦ by
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, hm_bit, ← hinc,
      decide_eq_true_eq]
    exact ⟨by rintro ⟨j, hjS, hij⟩; exact ⟨tripleOf j, hjS, hij⟩, fun ⟨T, hTS, hPT⟩ ↦
      let ⟨j, _, hj⟩ := Finset.mem_image.mp (htriple_img.symm ▸ hS hTS); ⟨j, hj ▸ hTS, hj ▸ hPT⟩⟩
  have hCov_img : (Finset.univ.filter fun i : Fin 10 ↦
      ((List.finRange 10).any fun j ↦
        nthBit m j.val && ((pairBits i &&& tripleBits j) == pairBits i)) = true).image pairOf =
      Cov := by
    ext P; simp only [Cov, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hCov_iff]
    exact ⟨by rintro ⟨i, hi, rfl⟩; exact ⟨hpair_img ▸ Finset.mem_image_of_mem _
        (Finset.mem_univ i), hi⟩, fun ⟨hPp, hP⟩ ↦
      let ⟨i, _, hi⟩ := Finset.mem_image.mp (hpair_img.symm ▸ hPp); ⟨i, hi ▸ hP, hi⟩⟩
  have hchk := all_checkMask m hm_lt; dsimp only [checkMask] at hchk
  rw [← card_filter_fin10, ← Finset.card_image_of_injective _ htriple_inj, hS_img,
    ← card_filter_fin10, ← Finset.card_image_of_injective _ hpair_inj, hCov_img] at hchk
  rcases checkMask_spec S.card Cov.card _ hchk with h0 | h10 | h9 | ⟨hle2, h2356, h46⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h10)
  · exact Or.inr (Or.inr (Or.inl h9))
  · refine Or.inr (Or.inr (Or.inr ⟨hle2, h2356, fun h4 h6 ↦ ?_⟩))
    have hall := h46 h4 h6
    simp only [List.any_eq_true, List.all_eq_true, List.mem_finRange, true_and, Bool.or_eq_true,
      Bool.not_eq_true'] at hall
    obtain ⟨r, hr⟩ := hall; refine ⟨r, fun P hPp hrP hex ↦ ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hpair_img.symm ▸ hPp)
    have hri := hr i trivial; rw [← hmem r i, decide_eq_true hrP] at hri
    simp only [Bool.true_eq_false, false_or] at hri
    have htrue := (hCov_iff i).mpr hex; rw [hri] at htrue; exact Bool.false_ne_true htrue

private lemma pairs_triples_layer_bound
    (x z : Finset (Fin 5) → ℕ) (K a3 : ℕ)
    (hxz : ∀ T ∈ triples5, ∀ P ∈ pairs5, P ⊆ T → z T ≤ x P)
    (hx_sum : (∑ P ∈ pairs5, x P) = K) (hz_sum : (∑ T ∈ triples5, z T) = a3)
    (hK0 : K % 10 ≠ 0) (hK9 : K % 10 ≠ 9) :
    a3 ≠ K ∧ (2 ≤ K → a3 = K - 1 → ∃ P₀ ∈ pairs5, ∃ m : ℕ, K = 10 * m + 1 ∧
        ∀ P ∈ pairs5, x P = if P = P₀ then m + 1 else m) ∧
      (2 ≤ K → a3 = K - 2 →
        (∃ r : Fin 5, 5 * (∑ P ∈ pairs5.filter (fun P ↦ r ∈ P), x P) < 2 * K - 3) ∨
        (∃ P₀ ∈ pairs5, ∃ T₀ ∈ triples5, ∃ m : ℕ, 1 ≤ m ∧ K = 10 * m + 1 ∧
          (∀ P ∈ pairs5, x P = if P = P₀ then m + 1 else m) ∧
          (∀ T ∈ triples5, z T = if T = T₀ then m - 1 else m))) := by
  classical
  have hPairs_card : pairs5.card = 10 := by decide
  have hTriples_card : triples5.card = 10 := by decide
  have hTriples_ne : triples5.Nonempty := by decide
  have hP_in_T : ∀ P ∈ pairs5, ∃ T ∈ triples5, P ⊆ T := by decide
  have hdeg_pair : ∀ r : Fin 5, (pairs5.filter (fun P ↦ r ∈ P)).card = 4 := by decide
  let m := triples5.inf' hTriples_ne z
  have hm_le_z : ∀ T ∈ triples5, m ≤ z T := fun _ hT ↦ Finset.inf'_le z hT
  have hm_le_x : ∀ P ∈ pairs5, m ≤ x P := fun P hP ↦
    let ⟨T, hT, hPT⟩ := hP_in_T P hP; (hm_le_z T hT).trans (hxz T hT P hP hPT)
  let x' : Finset (Fin 5) → ℕ := fun P ↦ x P - m
  let z' : Finset (Fin 5) → ℕ := fun T ↦ z T - m
  have hx'_sum : (∑ P ∈ pairs5, x' P) + 10 * m = K := by
    have h1 := Finset.sum_congr rfl fun P hP ↦ Nat.sub_add_cancel (hm_le_x P hP)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hPairs_card, hx_sum] at h1; omega
  have hz'_sum : (∑ T ∈ triples5, z' T) + 10 * m = a3 := by
    have h1 := Finset.sum_congr rfl fun T hT ↦ Nat.sub_add_cancel (hm_le_z T hT)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hTriples_card, hz_sum] at h1; omega
  have hxz' : ∀ T ∈ triples5, ∀ P ∈ pairs5, P ⊆ T → z' T ≤ x' P :=
    fun T hT P hP hPT ↦ Nat.sub_le_sub_right (hxz T hT P hP hPT) m
  have hex_m0 : ∃ T₀ ∈ triples5, z' T₀ = 0 :=
    let ⟨T₀, hT₀, hm_eq⟩ := Finset.exists_mem_eq_inf' hTriples_ne z
    ⟨T₀, hT₀, Nat.sub_eq_zero_of_le hm_eq.symm.le⟩
  have hz'_le_sup : ∀ T ∈ triples5, z' T ≤ triples5.sup' hTriples_ne z' :=
    fun _ hT ↦ Finset.le_sup' z' hT
  have hex_sup : ∃ T₁ ∈ triples5, z' T₁ = triples5.sup' hTriples_ne z' :=
    let ⟨T₁, hT₁, hT₁_eq⟩ := Finset.exists_mem_eq_sup' hTriples_ne z'; ⟨T₁, hT₁, hT₁_eq.symm⟩
  generalize hM_def : triples5.sup' hTriples_ne z' = M
  rw [hM_def] at hz'_le_sup hex_sup; clear hM_def
  let Sh : ℕ → Finset (Finset (Fin 5)) := fun h ↦ triples5.filter fun T ↦ h + 1 ≤ z' T
  let Covh : ℕ → Finset (Finset (Fin 5)) := fun h ↦ pairs5.filter fun P ↦ ∃ T ∈ Sh h, P ⊆ T
  have hSh_le9 : ∀ h : ℕ, (Sh h).card ≤ 9 := fun h ↦ by
    obtain ⟨T₀, hT₀, hz0⟩ := hex_m0
    exact (Finset.card_le_card (t := triples5.erase T₀) fun T hT ↦ by
      rcases Finset.mem_filter.mp hT with ⟨hTt, hh⟩
      exact Finset.mem_erase.mpr ⟨fun heq ↦ by rw [heq] at hh; omega, hTt⟩).trans
      (by rw [Finset.card_erase_of_mem hT₀, hTriples_card])
  have hz'_layers : ∑ T ∈ triples5, z' T = ∑ h ∈ Finset.range M, (Sh h).card := by
    have h1 : ∀ T ∈ triples5, z' T = ∑ h ∈ Finset.range M, if h + 1 ≤ z' T then 1 else 0 :=
      fun T hT ↦ by
        have hle := hz'_le_sup T hT
        have hfilt : (Finset.range M).filter (fun h ↦ h + 1 ≤ z' T) = Finset.range (z' T) := by
          ext h; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [← Finset.card_filter, hfilt, Finset.card_range]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ ↦ by rw [Finset.card_filter]
  have hx'_layers : ∑ h ∈ Finset.range M, (Covh h).card ≤ ∑ P ∈ pairs5, x' P := by
    have hswap : ∑ h ∈ Finset.range M, (Covh h).card =
        ∑ P ∈ pairs5, ((Finset.range M).filter fun h ↦ P ∈ Covh h).card := by
      rw [Finset.sum_congr rfl (fun h _ ↦ Finset.card_filter _ _), Finset.sum_comm]
      exact Finset.sum_congr rfl fun P hP ↦ by
        rw [Finset.card_filter]; exact Finset.sum_congr rfl fun h _ ↦ by simp [Covh, hP]
    rw [hswap]
    refine Finset.sum_le_sum fun P hP ↦ (Finset.card_le_card fun h hh ↦ ?_).trans
      (by rw [Finset.card_range])
    rcases Finset.mem_filter.mp hh with ⟨_, hPC⟩
    rcases Finset.mem_filter.mp hPC with ⟨_, T, hTS, hPT⟩
    rcases Finset.mem_filter.mp hTS with ⟨hTt, hhT⟩
    have := hxz' T hTt P hP hPT; rw [Finset.mem_range]; omega
  have hlayer_diff : ∀ h ∈ Finset.range M,
      ((Sh h).card = 0 ∧ (Covh h).card = 0) ∨
      ((Sh h).card = 9 ∧ (Covh h).card = 10) ∨ ((Sh h).card + 2 ≤ (Covh h).card) := fun h _ ↦ by
    rcases pairs_triples_cov_bound (Sh h) (Finset.filter_subset _ _) with
      h0 | ⟨h10, _⟩ | h9 | ⟨h2, _, _⟩
    · exact Or.inl h0
    · have := hSh_le9 h; omega
    · exact Or.inr (Or.inl h9)
    · exact Or.inr (Or.inr h2)
  have hdiff_ge : ∀ h ∈ Finset.range M, (Sh h).card ≤ (Covh h).card := fun h hh ↦ by
    rcases hlayer_diff h hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h2 <;> omega
  have hcov_mono : ∀ h₁ h₂ : ℕ, h₁ ≤ h₂ → Covh h₂ ⊆ Covh h₁ := fun h₁ h₂ hle P hP ↦ by
    rcases Finset.mem_filter.mp hP with ⟨hPp, T, hTS, hPT⟩
    rcases Finset.mem_filter.mp hTS with ⟨hTt, hh₂⟩
    exact Finset.mem_filter.mpr ⟨hPp, T, Finset.mem_filter.mpr ⟨hTt, by omega⟩, hPT⟩
  have hex_sum_r : ∀ (r : Fin 5) (c : ℕ), (∀ P ∈ pairs5, r ∈ P → x P = c) →
      (∑ P ∈ pairs5.filter (fun P ↦ r ∈ P), x P) = 4 * c := fun r c hc ↦ by
    rw [Finset.sum_congr rfl fun P hP ↦
      hc P (Finset.mem_filter.mp hP).1 (Finset.mem_filter.mp hP).2,
      Finset.sum_const, smul_eq_mul, hdeg_pair r]
  have htop_step : 1 ≤ M → ((Sh (M - 1)).card = 9 ∧ (Covh (M - 1)).card = 10) ∨
      (Sh (M - 1)).card + 2 ≤ (Covh (M - 1)).card := fun hM_pos ↦ by
    have : 1 ≤ (Sh (M - 1)).card :=
      let ⟨T₁, hT₁, _⟩ := hex_sup; Finset.card_pos.mpr ⟨T₁, Finset.mem_filter.mpr ⟨hT₁, by omega⟩⟩
    rcases hlayer_diff (M - 1) (Finset.mem_range.mpr (by omega)) with ⟨h0, _⟩ | h9 | h2
    · omega
    · exact Or.inl h9
    · exact Or.inr h2
  have h9_bounds : 1 ≤ M → (Sh (M - 1)).card = 9 → (Covh (M - 1)).card = 10 →
      10 * M ≤ (∑ P ∈ pairs5, x' P) ∧ (∑ T ∈ triples5, z' T) ≤ 10 * M - 1 ∧
        (∀ P ∈ pairs5, m + M ≤ x P) := fun hM_pos h9 h10 ↦ by
    have hall_cov10 : ∀ h ∈ Finset.range M, (Covh h).card = 10 := fun h hh ↦ by
      have : (Covh h).card ≤ 10 := (Finset.card_filter_le _ _).trans hPairs_card.le
      have : 10 ≤ (Covh h).card := h10 ▸ Finset.card_le_card
        (hcov_mono h (M - 1) (by rw [Finset.mem_range] at hh; omega)); omega
    have hcov_sum := (Finset.sum_congr rfl hall_cov10).trans
      (by rw [Finset.sum_const, smul_eq_mul, Finset.card_range, Nat.mul_comm] :
        (∑ _h ∈ Finset.range M, 10) = 10 * M)
    have hsh_sum : ∑ h ∈ Finset.range M, (Sh h).card ≤ 10 * M - 1 := by
      have her_mem : M - 1 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
      have := (Finset.sum_le_sum fun h (hh : h ∈ (Finset.range M).erase (M - 1)) ↦
        (hdiff_ge h (Finset.mem_of_mem_erase hh)).trans
          (hall_cov10 h (Finset.mem_of_mem_erase hh)).le).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem her_mem,
          Finset.card_range, Nat.mul_comm])
      have := Finset.add_sum_erase (Finset.range M) (fun h ↦ (Sh h).card) her_mem; omega
    refine ⟨by omega, by omega, fun P hP ↦ ?_⟩
    have hcov_eq_all : Covh (M - 1) = pairs5 :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [h10, hPairs_card])
    rcases Finset.mem_filter.mp (hcov_eq_all ▸ hP : P ∈ Covh (M - 1)) with ⟨_, T, hTS, hPT⟩
    rcases Finset.mem_filter.mp hTS with ⟨hTt, hhT⟩
    have := hxz T hTt P hP hPT; dsimp only [z'] at hhT; omega
  have huniq_add1 : ∀ (g : Finset (Fin 5) → ℕ) (U : Finset (Finset (Fin 5))) (b : ℕ),
      (∀ u ∈ U, b ≤ g u) → (∑ u ∈ U, (g u - b)) = 1 →
      ∃ u₀ ∈ U, ∀ u ∈ U, g u = if u = u₀ then b + 1 else b := fun g U b hb hsum ↦ by
    let F := U.filter fun u ↦ 1 ≤ g u - b
    have hle1 : F.card ≤ 1 := (by simp : F.card = ∑ _u ∈ F, 1).trans_le
      ((Finset.sum_le_sum fun _ hu ↦ (Finset.mem_filter.mp hu).2).trans
        ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hsum.le))
    have hpos : 0 < F.card := by
      by_contra h0; have : ∑ u ∈ U, (g u - b) = 0 := Finset.sum_eq_zero fun u hu ↦ by
        by_contra hne; exact h0 (Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, by omega⟩⟩)
      omega
    obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp (by omega : F.card = 1)
    have hu₀_mem : u₀ ∈ F := hu₀ ▸ Finset.mem_singleton_self u₀
    refine ⟨u₀, (Finset.mem_filter.mp hu₀_mem).1, fun u hu ↦ ?_⟩
    have hle_sum := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu).trans hsum.le
    have hbu := hb u hu
    by_cases heq : u = u₀
    · subst heq; have := (Finset.mem_filter.mp hu₀_mem).2; simp; omega
    · have : ¬(1 ≤ g u - b) := fun h1 ↦ (by rw [hu₀]; simp [heq] : u ∉ F)
        (Finset.mem_filter.mpr ⟨hu, h1⟩)
      simp [heq]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro ha3
    have hall_eq : ∀ h ∈ Finset.range M, (Sh h).card = (Covh h).card := fun h hh ↦ by
      by_contra hne; have := Finset.sum_lt_sum hdiff_ge
        ⟨h, hh, lt_of_le_of_ne (hdiff_ge h hh) hne⟩; omega
    have hz0 : ∑ T ∈ triples5, z' T = 0 := by
      rw [hz'_layers]; refine Finset.sum_eq_zero fun h hh ↦ ?_
      have := hall_eq h hh; rcases hlayer_diff h hh with ⟨h0, _⟩ | ⟨h9, h10⟩ | h2 <;> omega
    omega
  · intro hK2 ha3
    by_cases hM0 : M = 0
    · have hz0 : ∑ T ∈ triples5, z' T = 0 := by rw [hz'_layers, hM0]; simp
      obtain ⟨P₀, hP₀, hP₀_eq⟩ :=
        huniq_add1 x pairs5 m hm_le_x (by dsimp only [x'] at hx'_sum; omega)
      exact ⟨P₀, hP₀, m, by omega, hP₀_eq⟩
    · have hM_pos : 1 ≤ M := Nat.pos_of_ne_zero hM0
      have htop_mem : M - 1 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
      rcases htop_step hM_pos with ⟨h9, h10⟩ | h2
      · obtain ⟨h1, h2, _⟩ := h9_bounds hM_pos h9 h10; omega
      · have := Finset.sum_le_sum fun h (hh : h ∈ (Finset.range M).erase (M - 1)) ↦
          hdiff_ge h (Finset.mem_of_mem_erase hh)
        have := Finset.add_sum_erase (Finset.range M) (fun h ↦ (Sh h).card) htop_mem
        have := Finset.add_sum_erase (Finset.range M) (fun h ↦ (Covh h).card) htop_mem; omega
  · intro hK2 ha3
    by_cases hM0 : M = 0
    · left; have hz0 : ∑ T ∈ triples5, z' T = 0 := by rw [hz'_layers, hM0]; simp
      have hx2 : ∑ P ∈ pairs5, x' P = 2 := by omega
      have hex_r : ∃ r : Fin 5, ∀ P ∈ pairs5, r ∈ P → x' P = 0 := by
        by_contra hnone; push Not at hnone
        let Supp := pairs5.filter fun P ↦ 1 ≤ x' P
        have hSupp_le : Supp.card ≤ 2 := (by simp : Supp.card = ∑ _P ∈ Supp, 1).trans_le
          ((Finset.sum_le_sum fun _ hP ↦ (Finset.mem_filter.mp hP).2).trans
            ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hx2.le))
        have h2_sum : (∑ _P ∈ Supp, 2) = 2 * Supp.card := by simp [Nat.mul_comm]
        have hbi_le : (Supp.biUnion id).card ≤ 4 := (Finset.card_biUnion_le).trans
          (((Finset.sum_le_sum fun P hP ↦
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP).1).2.le).trans_eq h2_sum).trans
            (by omega))
        obtain ⟨r, hr⟩ := Finset.card_pos.mp (by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin]; omega : 0 < (Finset.univ \ Supp.biUnion id).card)
        obtain ⟨P, hPp, hrP, hxP⟩ := hnone r
        exact (Finset.mem_sdiff.mp hr).2
          (Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr ⟨hPp, by omega⟩, hrP⟩)
      obtain ⟨r, hr0⟩ := hex_r; refine ⟨r, ?_⟩
      rw [hex_sum_r r m (fun P hPp hrP ↦ by
        have := hm_le_x P hPp; have h0 := hr0 P hPp hrP; dsimp only [x'] at h0; omega)]; omega
    · have hM_pos : 1 ≤ M := Nat.pos_of_ne_zero hM0
      have htop_mem : M - 1 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
      rcases htop_step hM_pos with ⟨h9, h10⟩ | h2
      · right; obtain ⟨hcov_ge, hsh_le, hx_mM⟩ := h9_bounds hM_pos h9 h10
        have hx_sum1 : ∑ P ∈ pairs5, (x P - (m + M)) = 1 := by
          have h1 := Finset.sum_congr rfl fun P hP ↦ Nat.sub_add_cancel (hx_mM P hP)
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hPairs_card, hx_sum] at h1
          omega
        obtain ⟨P₀, hP₀, hP₀_eq⟩ := huniq_add1 x pairs5 (m + M) hx_mM hx_sum1
        have hz_le_mM : ∀ T ∈ triples5, z T ≤ m + M := fun T hT ↦ by
          have := hz'_le_sup T hT; have := hm_le_z T hT; dsimp only [z'] at *; omega
        have hz_sum1 : ∑ T ∈ triples5, ((2 * (m + M) - z T) - (m + M)) = 1 := by
          have h1 := Finset.sum_congr rfl (fun T hT ↦
            (by have := hz_le_mM T hT; omega : ((2 * (m + M) - z T) - (m + M)) + z T = m + M))
          rw [Finset.sum_add_distrib, hz_sum, Finset.sum_const, smul_eq_mul, hTriples_card] at h1
          omega
        obtain ⟨T₀, hT₀, hT₀_eq⟩ := huniq_add1 (fun T ↦ 2 * (m + M) - z T) triples5 (m + M)
          (fun T hT ↦ by have := hz_le_mM T hT; omega) hz_sum1
        refine ⟨P₀, hP₀, T₀, hT₀, m + M, by omega, by omega, hP₀_eq, fun T hT ↦ ?_⟩
        have h1 := hT₀_eq T hT; have h2 := hz_le_mM T hT
        by_cases heq : T = T₀ <;> simp [heq] at h1 ⊢ <;> omega
      · left; have hM1 : M = 1 := by
          by_contra hne1
          have h0_mem : 0 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
          have := Finset.sum_le_sum fun h (hh : h ∈ (Finset.range M).erase (M - 1)) ↦
            hdiff_ge h (Finset.mem_of_mem_erase hh)
          have := Finset.add_sum_erase (Finset.range M) (fun h ↦ (Sh h).card) htop_mem
          have := Finset.add_sum_erase (Finset.range M) (fun h ↦ (Covh h).card) htop_mem
          have h0_eq : (Sh 0).card = (Covh 0).card := by
            by_contra h0ne; have hlt_sum : ∑ i ∈ (Finset.range M).erase (M - 1), (Sh i).card <
                ∑ i ∈ (Finset.range M).erase (M - 1), (Covh i).card := Finset.sum_lt_sum
              (fun h hh ↦ hdiff_ge h (Finset.mem_of_mem_erase hh))
              ⟨0, Finset.mem_erase.mpr ⟨Nat.ne_of_lt (by omega), h0_mem⟩,
                lt_of_le_of_ne (hdiff_ge 0 h0_mem) h0ne⟩; omega
          have h0_pos : 1 ≤ (Sh 0).card := by
            obtain ⟨T₁, hT₁, _⟩ := hex_sup
            exact Finset.card_pos.mpr ⟨T₁, Finset.mem_filter.mpr ⟨hT₁, by omega⟩⟩
          rcases hlayer_diff 0 h0_mem with ⟨h0a, _⟩ | ⟨h9, h10⟩ | h2' <;> omega
        rw [show M - 1 = 0 by omega] at h2
        have hCov0_eq : Covh 0 = pairs5.filter (fun P ↦ ∃ T ∈ Sh 0, P ⊆ T) := rfl
        have hz'_eq : ∑ T ∈ triples5, z' T = (Sh 0).card := by rw [hz'_layers, hM1]; simp
        have hx_le_cov : (Covh 0).card ≤ ∑ P ∈ pairs5, x' P := by simpa [hM1, Covh] using hx'_layers
        have hge1 : ∀ P ∈ Covh 0, 1 ≤ x' P := fun P hP ↦ by
          rcases Finset.mem_filter.mp hP with ⟨hPp, T, hTS, hPT⟩
          rcases Finset.mem_filter.mp hTS with ⟨hTt, hhT⟩
          have := hxz' T hTt P hPp hPT; omega
        have hsum_split := Finset.sum_sdiff (f := x') (Finset.filter_subset
          (fun P ↦ ∃ T ∈ Sh 0, P ⊆ T) pairs5)
        rw [← hCov0_eq] at hsum_split
        have hin_ge : (Covh 0).card ≤ ∑ P ∈ Covh 0, x' P :=
          (by simp : (Covh 0).card = ∑ _P ∈ Covh 0, 1).trans_le (Finset.sum_le_sum hge1)
        have hcov_le_sum : (Covh 0).card ≤ ∑ P ∈ pairs5, x' P := by omega
        have hcov_le10 : (Covh 0).card ≤ 10 := (Finset.card_filter_le _ _).trans hPairs_card.le
        have h0_pos : 1 ≤ (Sh 0).card := by
          obtain ⟨T₁, hT₁, _⟩ := hex_sup
          exact Finset.card_pos.mpr ⟨T₁, Finset.mem_filter.mpr ⟨hT₁, by omega⟩⟩
        have hcov_eq : (Covh 0).card = (Sh 0).card + 2 := by omega
        have hx'_eq : ∑ P ∈ pairs5, x' P = (Covh 0).card := by omega
        have hx'_zero : ∀ P ∈ pairs5, P ∉ Covh 0 → x' P = 0 := fun P hPp hnotC ↦ by
          have := Finset.single_le_sum (f := x') (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_sdiff.mpr ⟨hPp, hnotC⟩); omega
        have hcov_le8 : (Covh 0).card ≤ 8 := by
          by_contra hgt9
          have h910 : (Covh 0).card = 9 ∨ (Covh 0).card = 10 := by omega
          rcases h910 with h9 | h10 <;> omega
        have hcov_b := pairs_triples_cov_bound (Sh 0) (Finset.filter_subset _ _)
        dsimp only at hcov_b; rw [← hCov0_eq] at hcov_b
        rcases hcov_b with ⟨h0, _⟩ | ⟨h10, _⟩ | ⟨h9, _⟩ | ⟨_, hnot2356, h4_ex⟩
        · omega
        · omega
        · omega
        · have hne2356 : ¬((Sh 0).card = 2 ∨ (Sh 0).card = 3 ∨
              (Sh 0).card = 5 ∨ (Sh 0).card = 6) := fun hm ↦ by have := hnot2356 hm; omega
          have hex_r : ∃ r : Fin 5, ∀ P ∈ pairs5, r ∈ P → P ∉ Covh 0 := by
            rcases (by omega : (Sh 0).card = 1 ∨ (Sh 0).card = 4) with h1 | h4
            · obtain ⟨T₀, hT₀⟩ := Finset.card_eq_one.mp h1
              obtain ⟨r, hr⟩ := Finset.card_pos.mp (by
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
                  Finset.card_univ, Fintype.card_fin,
                  (Finset.mem_powersetCard.mp (Finset.filter_subset _ _
                    (hT₀ ▸ Finset.mem_singleton_self T₀))).2]
                decide : 0 < (Finset.univ \ T₀).card)
              refine ⟨r, fun P _ hrP hPC ↦ ?_⟩
              rcases Finset.mem_filter.mp hPC with ⟨_, T, hTS, hPT⟩
              rw [hT₀, Finset.mem_singleton] at hTS
              exact (Finset.mem_sdiff.mp hr).2 (hTS ▸ hPT hrP)
            · have hcov6 : (Covh 0).card = 6 := by omega
              obtain ⟨r, hr⟩ := h4_ex h4 hcov6
              exact ⟨r, fun P hPp hrP hPC ↦ hr P hPp hrP (Finset.mem_filter.mp hPC).2⟩
          obtain ⟨r, hr⟩ := hex_r; refine ⟨r, ?_⟩
          rw [hex_sum_r r m (fun P hPp hrP ↦ by
            have h0 := hx'_zero P hPp (hr P hPp hrP); dsimp only [x'] at h0
            have := hm_le_x P hPp; omega)]; omega

private lemma le_minPackets_five_two (K : ℕ) :
    (if K % 10 = 0 then K else if K % 10 = 9 then K + 1 else K + 2) ≤
      minPackets 5 K 2 (by decide) := by
  have hceil : K ≤ minPackets 5 K 2 (by decide) := by
    have h := ceil_div_le_minPackets 5 K 2 (by decide)
    have heq : (K * (5 - 2) + 2) / (2 + 1) = K := by omega
    rwa [heq] at h
  have hnot_eqK : minPackets 5 K 2 (by decide) = K → K % 10 = 0 := by
    have aux : ∀ K' m, (∃ R : Fin 5 → Fin K' → Option (Fin m), IsPDA 5 K' 2 R) →
        m = K' → K' % 10 = 0 := by
      rintro K' m ⟨R, hR⟩ rfl
      have heq : Fintype.card (Fin m) * (2 + 1) = m * (5 - 2) := by rw [Fintype.card_fin]
      have hdvd := dvd_choose_of_isPDA_eq_div hR (by decide) heq
      rw [(by decide : Nat.choose 5 2 = 10)] at hdvd; omega
    exact fun hmin ↦ aux K _ (minPackets_spec 5 K 2 (by decide)) hmin
  split_ifs with h0 h9
  · exact hceil
  · by_contra hlt; have h0' := hnot_eqK (le_antisymm (by omega) hceil); omega
  · by_contra hlt
    have hle_s : minPackets 5 K 2 (by decide) ≤ K + 1 := by omega
    have hK2 : 2 ≤ K := by
      rcases K with _ | _ | K
      · simp at h0
      · exfalso; obtain ⟨R₁, hR₁⟩ := minPackets_spec 5 1 2 (by decide)
        change ¬(3 ≤ minPackets 5 1 2 (by decide)) at hlt
        generalize minPackets 5 1 2 (by decide) = m₁ at R₁ hR₁ hlt
        have := hR₁.card_filled_col (by decide : 2 ≤ 5) 0
        have : (Finset.univ.filter fun j : Fin 5 ↦ (R₁ j 0).isSome).card ≤ m₁ :=
          (card_le_of_exists_unique _ Finset.univ (fun j t ↦ R₁ j 0 = some t)
            (fun j hj ↦ let ⟨t, ht⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hj).2
              ⟨t, Finset.mem_univ t, ht⟩)
            (fun _ _ _ _ _ _ h1 h2 ↦ hR₁.col_inj h1 h2)).trans (by simp)
        omega
      · omega
    have hge_s : K + 1 ≤ minPackets 5 K 2 (by decide) := by
      by_contra hlt'; exact h0 (hnot_eqK (le_antisymm (by omega) hceil))
    obtain ⟨R, hR⟩ := minPackets_spec 5 K 2 (by decide)
    have hs_eq : minPackets 5 K 2 (by decide) = K + 1 := le_antisymm hle_s hge_s
    generalize minPackets 5 K 2 (by decide) = n at R hR hs_eq; subst hs_eq
    have hcard_le : (usedSymbols R).card ≤ K + 1 := by simpa using card_usedSymbols_le R
    have hsum_card : freqCount R 1 + freqCount R 2 + freqCount R 3 = (usedSymbols R).card := by
      have h := sum_freqCount_eq_card hR
      rw [show (2 : ℕ) + 1 = 3 by rfl, (by decide : Finset.Icc 1 3 = {1, 2, 3})] at h
      simpa [add_assoc] using h
    have hsum_mul : freqCount R 1 + 2 * freqCount R 2 + 3 * freqCount R 3 = 3 * K := by
      have h := sum_mul_freqCount_eq hR (by decide : 2 ≤ 5)
      rw [show (2 : ℕ) + 1 = 3 by rfl, (by decide : Finset.Icc 1 3 = {1, 2, 3}),
        (by omega : K * (5 - 2) = 3 * K)] at h
      simpa [add_assoc] using h
    let x : Finset (Fin 5) → ℕ :=
      fun P ↦ (Finset.univ.filter fun k : Fin K ↦ emptyRows R k = P).card
    let z : Finset (Fin 5) → ℕ :=
      fun T ↦ ((usedSymbols R).filter fun t ↦ symFreq R t = 3 ∧ symRows R t = T).card
    have hemp_in : ∀ k : Fin K, emptyRows R k ∈ pairs5 := fun k ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hR.card_emptyRows k⟩
    have hx_sum : (∑ P ∈ pairs5, x P) = K := by
      simpa [x] using sum_fiber_card Finset.univ pairs5 (emptyRows R) fun k _ ↦ hemp_in k
    have hz_sum : (∑ T ∈ triples5, z T) = freqCount R 3 := by
      have h1 := sum_fiber_card ((usedSymbols R).filter fun t ↦ symFreq R t = 3) triples5
        (symRows R) fun t ht ↦ Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (card_symRows_eq_symFreq hR t).trans (Finset.mem_filter.mp ht).2⟩
      have hfilt : ∀ T : Finset (Fin 5),
          (((usedSymbols R).filter fun t ↦ symFreq R t = 3).filter fun t ↦ symRows R t = T) =
            (usedSymbols R).filter fun t ↦ symFreq R t = 3 ∧ symRows R t = T := fun T ↦ by
        ext t; simp only [Finset.mem_filter, and_assoc]
      have h2 := h1; simp_rw [hfilt] at h2
      exact h2.trans (by rw [freqCount_def])
    have hxz : ∀ T ∈ triples5, ∀ P ∈ pairs5, P ⊆ T → z T ≤ x P := fun T hT P hP hPT ↦ by
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPT, (Finset.mem_powersetCard.mp hT).2,
          (Finset.mem_powersetCard.mp hP).2]; decide : 0 < (T \ P).card)
      rcases Finset.mem_sdiff.mp hj with ⟨hjT, hj_not_P⟩
      have hP_eq : T.erase j = P := Finset.eq_of_subset_of_card_le
        (fun y hy ↦ by
          rcases Finset.mem_erase.mp hy with ⟨hy_ne, hyT⟩; by_contra hyP
          have := Finset.card_le_card (Finset.insert_subset hjT (Finset.insert_subset hyT hPT))
          rw [Finset.card_insert_of_notMem (by simp [hy_ne.symm, hj_not_P]),
            Finset.card_insert_of_notMem hyP, (Finset.mem_powersetCard.mp hP).2,
            (Finset.mem_powersetCard.mp hT).2] at this; omega)
        (by rw [Finset.card_erase_of_mem hjT, (Finset.mem_powersetCard.mp hT).2,
          (Finset.mem_powersetCard.mp hP).2])
      refine card_le_of_exists_unique _ _ (fun t k ↦ R j k = some t)
        (fun t ht ↦ ?_) (fun _ _ _ _ _ _ h1 h2 ↦ by rw [h1] at h2; exact Option.some.inj h2)
      rcases Finset.mem_filter.mp ht with ⟨_, ht3, hrows⟩
      obtain ⟨k, hjk⟩ := mem_symRows.mp (hrows.symm ▸ hjT)
      obtain ⟨_, hemp⟩ := emptyRows_eq_erase_of_symFreq_three hR hjk ht3
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, by rw [hemp, hrows, hP_eq]⟩, hjk⟩
    have hEr_eq : ∀ r : Fin 5,
        (Finset.univ.filter fun k : Fin K ↦ R r k = none).card =
          ∑ P ∈ pairs5.filter (fun P ↦ r ∈ P), x P := fun r ↦ by
      refine (sum_fiber_card (Finset.univ.filter fun k : Fin K ↦ R r k = none)
        (pairs5.filter fun P ↦ r ∈ P) (emptyRows R) fun k hk ↦
          Finset.mem_filter.mpr
            ⟨hemp_in k, mem_emptyRows.mpr (Finset.mem_filter.mp hk).2⟩).symm.trans
        (Finset.sum_congr rfl fun P hP ↦ ?_)
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, heq⟩ ↦ heq,
        fun heq ↦ ⟨mem_emptyRows.mp (heq ▸ (Finset.mem_filter.mp hP).2), heq⟩⟩
    obtain ⟨hne_K, hK_sub1, hK_sub2⟩ :=
      pairs_triples_layer_bound x z K (freqCount R 3) hxz hx_sum hz_sum h0 h9
    have hcases : (freqCount R 1 = 0 ∧ freqCount R 2 = 0) ∨
        (freqCount R 1 = 1 ∧ freqCount R 2 = 1) ∨ (freqCount R 1 = 0 ∧ freqCount R 2 = 3) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : freqCount R 1 ≤ 1) with ha1 | ha1 <;>
        (rw [ha1] at hsum_card hsum_mul; omega)
    rcases hcases with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
    · exact hne_K (by omega)
    · obtain ⟨P₀, hP₀, m, hKm, hxP⟩ := hK_sub1 hK2 (by omega)
      obtain ⟨r₁, hr₁⟩ := five_row_a11_lower hR ha1 ha2
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (by
        rw [Finset.card_sdiff, Finset.card_erase_of_mem (Finset.mem_univ r₁),
          Finset.card_univ, Fintype.card_fin]
        have : (P₀ ∩ Finset.univ.erase r₁).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_left).trans (Finset.mem_powersetCard.mp hP₀).2.le
        omega : 0 < ((Finset.univ.erase r₁) \ P₀).card)
      rcases Finset.mem_sdiff.mp hr with ⟨hr_er, hr_not_P₀⟩
      have hEr_4m : (Finset.univ.filter fun k : Fin K ↦ R r k = none).card = 4 * m := by
        rw [hEr_eq r, Finset.sum_congr rfl (fun P hP ↦ by
          have := hxP P (Finset.mem_filter.mp hP).1
          have hne : P ≠ P₀ := fun h ↦ hr_not_P₀ (h ▸ (Finset.mem_filter.mp hP).2)
          simpa [hne] using this), Finset.sum_const, smul_eq_mul,
          (by decide : ∀ u : Fin 5, (pairs5.filter (fun P ↦ u ∈ P)).card = 4) r, Nat.mul_comm]
      have := hr₁ r (Finset.mem_erase.mp hr_er).1; omega
    · rcases hK_sub2 hK2 (by omega) with ⟨r, hr⟩ | ⟨P₀, hP₀, T₀, hT₀, m, hm1, hKm, hxP, hzT⟩
      · have hb := five_row_empty_bounds hR ha1 ha2 r; dsimp only at hb
        rcases hb with ⟨hlow, _, _, _⟩; rw [hEr_eq r] at hlow; omega
      · have hEr_val : ∀ u : Fin 5,
            (Finset.univ.filter fun k : Fin K ↦ R u k = none).card =
              4 * m + if u ∈ P₀ then 1 else 0 := fun u ↦ by
          rw [hEr_eq u, Finset.sum_congr rfl (fun P hP ↦ by
            have := hxP P (Finset.mem_filter.mp hP).1; split_ifs at this ⊢ <;> omega :
            ∀ P ∈ pairs5.filter (fun P ↦ u ∈ P), x P = m + if P = P₀ then 1 else 0),
            Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
            (by decide : ∀ v : Fin 5, (pairs5.filter (fun P ↦ v ∈ P)).card = 4) u,
            Finset.sum_ite_eq']
          by_cases hu : u ∈ P₀ <;> simp [hP₀, hu, Nat.mul_comm]
        let S2 := (usedSymbols R).filter fun t ↦ symFreq R t = 2
        have hc2_out : ∀ u : Fin 5, u ∉ P₀ →
            (S2.filter fun t ↦ u ∈ symRows R t).card = 2 ∧
              (∑ v ∈ S2.filter (fun v ↦ u ∉ symRows R v),
                ((symCols R v).filter fun k : Fin K ↦ R u k = none).card) = 0 := fun u huP ↦ by
          have hb := five_row_empty_bounds hR ha1 ha2 u; dsimp only at hb
          rcases hb with ⟨_, hc2_le, hB_le, heq⟩
          have hEu := hEr_val u; simp only [huP, ↓reduceIte, add_zero] at hEu
          let B := ∑ v ∈ S2.filter (fun v ↦ u ∉ symRows R v),
            ((symCols R v).filter fun k : Fin K ↦ R u k = none).card
          have h5 : 5 * (Finset.univ.filter fun k : Fin K ↦ R u k = none).card = 20 * m := by
            omega
          have heq' : 20 * m + (S2.filter fun t ↦ u ∈ symRows R t).card = 2 * K + B :=
            h5 ▸ heq
          have hB_le' : B ≤ 2 * (3 - (S2.filter fun t ↦ u ∈ symRows R t).card) := hB_le
          omega
        have hc2_in : ∀ u ∈ P₀, (S2.filter fun t ↦ u ∈ symRows R t).card = 0 := by
          have htot : ∑ u ∈ (Finset.univ : Finset (Fin 5)),
              (S2.filter fun t ↦ u ∈ symRows R t).card = 6 := by
            simp only [Finset.card_filter]; rw [Finset.sum_comm, Finset.sum_congr rfl
              (fun t ht ↦ by rw [← Finset.card_filter, (by ext u; simp :
                Finset.univ.filter (fun u : Fin 5 ↦ u ∈ symRows R t) = symRows R t),
                (card_symRows_eq_symFreq hR t).trans (Finset.mem_filter.mp ht).2]),
              Finset.sum_const, smul_eq_mul, (freqCount_def R 2).symm.trans ha2]
          have hsdiff := Finset.sum_sdiff
            (f := fun u : Fin 5 ↦ (S2.filter fun t ↦ u ∈ symRows R t).card) (Finset.subset_univ P₀)
          have hout := (Finset.sum_congr rfl
            (fun u hu ↦ (hc2_out u (Finset.mem_sdiff.mp hu).2).1)).trans
            (by rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff,
              Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
              (Finset.mem_powersetCard.mp hP₀).2])
          intro u huP; have := Finset.single_le_sum
            (f := fun v : Fin 5 ↦ (S2.filter fun t ↦ v ∈ symRows R t).card)
            (fun _ _ ↦ Nat.zero_le _) huP; omega
        have hex_r_ne2 : ∃ r ∈ T₀, ∀ k : Fin K, emptyRows R k = T₀.erase r →
            ∀ u, R r k = some u → symFreq R u ≠ 2 := by
          by_cases hex_in : ∃ r ∈ T₀, r ∈ P₀
          · obtain ⟨r, hrT, hrP⟩ := hex_in; refine ⟨r, hrT, fun k _ u hrk hu2 ↦ ?_⟩
            have hc := hc2_in r hrP; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
            exact hc (Finset.mem_filter.mpr ⟨mem_usedSymbols.mpr ⟨r, k, hrk⟩, hu2⟩)
              (mem_symRows.mpr ⟨k, hrk⟩)
          · push Not at hex_in
            obtain ⟨r, hrT⟩ := Finset.card_pos.mp
              (by rw [(Finset.mem_powersetCard.mp hT₀).2]; decide : 0 < T₀.card)
            refine ⟨r, hrT, fun k hk u hrk hu2 ↦ ?_⟩
            obtain ⟨b, hbT, hb_not⟩ := Finset.not_subset.mp (fun hsub ↦ by
              have := Finset.card_le_card hsub
              rw [(Finset.mem_powersetCard.mp hT₀).2,
                (card_symRows_eq_symFreq hR u).trans hu2] at this; omega : ¬(T₀ ⊆ symRows R u))
            have := (hc2_out b (hex_in b hbT)).2
            have hu_out : u ∈ S2.filter (fun v ↦ b ∉ symRows R v) := Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨mem_usedSymbols.mpr ⟨r, k, hrk⟩, hu2⟩, hb_not⟩
            have := Finset.single_le_sum
              (f := fun v ↦ ((symCols R v).filter fun c : Fin K ↦ R b c = none).card)
              (fun _ _ ↦ Nat.zero_le _) hu_out
            have hb_none : R b k = none := mem_emptyRows.mp (by
              rw [hk]; exact Finset.mem_erase.mpr
                ⟨fun h ↦ hb_not (by rw [h]; exact mem_symRows.mpr ⟨k, hrk⟩), hbT⟩)
            have hcol_mem : k ∈ (symCols R u).filter fun c : Fin K ↦ R b c = none :=
              Finset.mem_filter.mpr ⟨mem_symCols.mpr ⟨r, hrk⟩, hb_none⟩
            have := Finset.card_pos.mpr ⟨k, hcol_mem⟩
            omega
        obtain ⟨r, hrT, hr_ne2⟩ := hex_r_ne2; let P := T₀.erase r
        have hP_pairs : P ∈ pairs5 := Finset.mem_powersetCard.mpr
          ⟨(Finset.erase_subset _ _).trans (Finset.mem_powersetCard.mp hT₀).1,
           by rw [Finset.card_erase_of_mem hrT, (Finset.mem_powersetCard.mp hT₀).2]⟩
        have hle_xz : x P ≤ z T₀ := by
          refine card_le_of_exists_unique _ _ (fun k u ↦ R r k = some u)
            (fun k hk ↦ ?_) (fun _ _ _ _ _ _ h1 h2 ↦ hR.row_inj h1 h2)
          have hk_eq : emptyRows R k = P := (Finset.mem_filter.mp hk).2
          rcases Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr fun hnone ↦
            Finset.notMem_erase r T₀ (by
              have hmem : r ∈ emptyRows R k := mem_emptyRows.mpr hnone; rwa [hk_eq] at hmem))
            with ⟨u, hrk⟩
          have hu_used : u ∈ usedSymbols R := mem_usedSymbols.mpr ⟨r, k, hrk⟩
          have := symFreq_ne_of_freqCount_zero ha1 hu_used
          have hu3 : symFreq R u = 3 := by
            have := symFreq_pos_iff_mem_usedSymbols.mpr hu_used
            have := symFreq_le_succ_empty hR u; have := hr_ne2 k hk_eq u hrk; omega
          obtain ⟨_, hemp⟩ := emptyRows_eq_erase_of_symFreq_three hR hrk hu3
          exact ⟨u, Finset.mem_filter.mpr ⟨hu_used, hu3, by
            rw [← Finset.insert_erase (mem_symRows.mpr ⟨k, hrk⟩), ← hemp, hk_eq,
              Finset.insert_erase hrT]⟩, hrk⟩
        have := hxP P hP_pairs; have hzT₀_eq := hzT T₀ hT₀; simp at hzT₀_eq
        split_ifs at this <;> omega

/-- Exact minimum packet count `s(5, K, 2)` for all `K : ℕ`. -/
theorem minPackets_five_two (K : ℕ) :
    minPackets 5 K 2 (by decide) =
      if K % 10 = 0 then K else if K % 10 = 9 then K + 1 else K + 2 :=
  le_antisymm (minPackets_five_two_le K) (le_minPackets_five_two K)

/-- Exact minimum packet count `s(5, K, 2)` for `3 ≤ K ≤ 10` (correcting `s(5, 7, 2) = 9`). -/
theorem minPackets_five_two_le_ten :
    minPackets 5 3 2 (by decide) = 5 ∧ minPackets 5 4 2 (by decide) = 6 ∧
    minPackets 5 5 2 (by decide) = 7 ∧ minPackets 5 6 2 (by decide) = 8 ∧
    minPackets 5 7 2 (by decide) = 9 ∧ minPackets 5 8 2 (by decide) = 10 ∧
    minPackets 5 9 2 (by decide) = 10 ∧ minPackets 5 10 2 (by decide) = 10 := by
  simp only [minPackets_five_two]; decide

/-- Exact minimum packet count `s(5, 7, 2) = 9`. -/
theorem minPackets_five_seven_two : minPackets 5 7 2 (by decide) = 9 :=
  minPackets_five_two_le_ten.2.2.2.2.1

end SmallF5Z2

end Papers.arxiv_2311_15178
