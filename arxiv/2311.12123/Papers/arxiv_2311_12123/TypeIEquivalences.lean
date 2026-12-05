module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Beem, Mario Martone, Matteo
   Sacchi, Palash Singh, Jake Stedman, "Simplifying the Type $A$ Argyres-Douglas Landscape",
   arXiv:2311.12123 (v1), https://arxiv.org/abs/2311.12123. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12123.TypeIGauging
public import Papers.arxiv_2311_12123.Quiver3d

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Type I Equivalences, 3d Reduction Matches, and Exceptional Recovery

Formalization of Sections 3.1, 3.3.3, and 3.4 of Beem--Martone--Sacchi--Singh--Stedman
(`arXiv:2311.12123v1`):

1. **Unconditional box-complementation (`eq:iso2`, `eq:isoconj`)**: gcd invariance,
   `boxesUpToCol_complementPartition`, Coulomb branch spectrum equality, $(c, a)$ central charge
   equality, `regPunctureSimpleFactorRank` match, and exact IR flavour central charge equality
   without coprimality assumptions, plus `complementPartitionWithZeros` extensions.
2. **Unconditional column-addition (`eq:isoql`, `eq:isopl`, `eq:zeroflavcc`)**: Coulomb branch
   spectrum equality, vanishing $\mathfrak{su}(l)$ central charge `k_{su(l)}^{IR} = 0`, unchanged
   $\mathfrak{su}(l_\alpha)$ levels for $\alpha < p$, and $(c, a)$ central charge equality.
3. **Principal specializations and 3d reduction matches (`eq:iso1`, `eq:iso2full`,
   `eq:isospecialcaseXie`, L1097--1334)**: exact $T_\rho^\sigma(\mathfrak{su}(N))$ gauge/flavour
   rank matches and twisted free hypermultiplet counts for `eq:isoql` and `eq:iso2full`.
4. **Recoveries from `eq:typeIwEMD` (Sections 3.3.3 & 3.4, L2225--2335)**: coprime recovery
   `gauging_coprime_recovers_complement`, isolated $A_1$ equivalences `eq:TypeISU2Equiv`,
   non-coprime column addition `gauging_addFullCols`, and `m = 2` gauging duality
   `gauging_m2_ones_vs_complement`.

## Source correspondence (`main.tex`, `arXiv:2311.12123v1`)

- `subsec:typeIisowoEMD` (`eq:iso1`, `eq:isoql`, `eq:zeroflavcc`, `eq:iso2`, `eq:iso2full`,
  `eq:isospecialcaseXie`, L1046--1404): `coulombSpectrum_complementPartition`,
  `cCentralChargeIR_complementPartition`, `aCentralChargeIR_complementPartition`,
  `flavourCentralChargeIR_complementPartition`, `coulombSpectrum_addFullCols`,
  `flavourCentralChargeIR_addFullCols_self`, `flavourCentralChargeIR_addFullCols_of_le`,
  `cCentralChargeIR_addFullCols`, `aCentralChargeIR_addFullCols`, `equiv_iso1_emptyPuncture`,
  `equiv_iso2full_maximalPuncture`, `equiv_isospecialcaseXie`, `typeI3dRed_isoql_3d_match`,
  `typeI3dRed_iso2full_3d_match`.
- `subsec:gauging_generalities` & `subsec:typeIisowEMD` (`eq:TypeISU2Equiv`, `eq:isopl`,
  `eq:isoconj`, L2220--2337): `gauging_coprime_recovers_complement`, `typeISU2_ones_equiv`,
  `typeISU2_indiscrete_equiv`, `gauging_addFullCols`, `gauging_m2_ones_vs_complement`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2311_12123

open scoped BigOperators

/-! ### 1. Unconditional Invariants under Box Complementation (`eq:iso2`, `eq:isoconj`) -/

section BoxComplementEquivalences

/-- GCD invariance under Type I box complementation: `gcd p (p * Y.parts.card - N) = gcd p N`. -/
theorem gcd_p_sub_mul_card {p N : ℕ} (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p) :
    Nat.gcd p (p * Y.parts.card - N) = Nat.gcd p N := by
  have hle := le_mul_card_of_forall_le Y hY
  have hsub : p * Y.parts.card - N + N = p * Y.parts.card := Nat.sub_add_cancel hle
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have hdiv : Nat.gcd p (p * Y.parts.card - N) ∣ p * Y.parts.card - N + N := by
      rw [hsub]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    exact (Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp hdiv
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have hdiv : Nat.gcd p N ∣ p * Y.parts.card - N + N := by
      rw [hsub]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    exact (Nat.dvd_add_left (Nat.gcd_dvd_right _ _)).mp hdiv

/-- Column box-count formula under `complementPartition`:
`boxesUpToCol Y^c (p - k) + N = boxesUpToCol Y k + (p - k) * Y.parts.card`. -/
theorem boxesUpToCol_complementPartition {p k N : ℕ} (hk : k ≤ p) (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y < p) :
    boxesUpToCol (complementPartition p Y hY) (p - k) + N =
      boxesUpToCol Y k + (p - k) * Y.parts.card := by
  have hsum : ∀ s : Multiset ℕ, (∀ y ∈ s, y < p) →
      (s.map fun y ↦ min (p - k) (p - y)).sum + s.sum =
        (s.map (min k)).sum + (p - k) * s.card := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro has
      have ha := has a (Multiset.mem_cons_self a s)
      have hih := ih fun y hy ↦ has y (Multiset.mem_cons_of_mem hy)
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.mul_succ]
      omega
  rw [boxesUpToCol_def, boxesUpToCol_def, complementPartition_parts, Multiset.map_map]
  simpa only [Function.comp_def, Y.parts_sum] using hsum Y.parts hY

private theorem comp_pair_arith {p L N i k : ℕ} (hp : 0 < p) (hk : k < p) (hle : N ≤ p * L)
    (hgt : p < i * p - k * N) :
    N + 2 ≤ i + (p - k) * L ∧
      (i + (p - k) * L - N) * p - (p - k) * (p * L - N) = i * p - k * N := by
  have hL : ((p * L - N : ℕ) : ℤ) = (p : ℤ) * (L : ℤ) - (N : ℤ) := by
    rw [Nat.cast_sub hle, Nat.cast_mul]
  have hkZ : ((p - k : ℕ) : ℤ) = (p : ℤ) - (k : ℤ) := Nat.cast_sub hk.le
  have hz : ((i : ℤ) + ((p - k : ℕ) : ℤ) * (L : ℤ) - (N : ℤ)) * (p : ℤ) -
      ((p - k : ℕ) : ℤ) * ((p * L - N : ℕ) : ℤ) = (i : ℤ) * (p : ℤ) - (k : ℤ) * (N : ℤ) := by
    rw [hL, hkZ]; ring
  have hge : 1 < (i : ℤ) + ((p - k : ℕ) : ℤ) * (L : ℤ) - (N : ℤ) := by
    refine lt_of_mul_lt_mul_right ?_ (by positivity : (0 : ℤ) ≤ (p : ℤ))
    have hpZ : (p : ℤ) < (i : ℤ) * (p : ℤ) - (k : ℤ) * (N : ℤ) := by
      have : k * N ≤ i * p := by omega
      exact_mod_cast hgt
    have hnonneg : (0 : ℤ) ≤ ((p - k : ℕ) : ℤ) * ((p * L - N : ℕ) : ℤ) := by positivity
    linarith
  have hN2 : N + 2 ≤ i + (p - k) * L := by omega
  refine ⟨hN2, ?_⟩
  have hzNat : (((i + (p - k) * L - N : ℕ) : ℤ) * (p : ℤ) -
      ((p - k : ℕ) : ℤ) * ((p * L - N : ℕ) : ℤ)) = (i : ℤ) * (p : ℤ) - (k : ℤ) * (N : ℤ) := by
    rw [Nat.cast_sub (by omega : N ≤ i + (p - k) * L), Nat.cast_add, Nat.cast_mul]; exact hz
  omega

private theorem coulombSpectrum_complementPartition_le {p N : ℕ} (hp : 0 < p) (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y < p) :
    coulombSpectrum p N N Y ≤
      coulombSpectrum p (p * Y.parts.card - N) (p * Y.parts.card - N)
        (complementPartition p Y hY) := by
  let L := Y.parts.card
  let N' := p * L - N
  let Y' := complementPartition p Y hY
  let f : ℕ × ℕ → ℕ × ℕ := fun x ↦ (x.1 + (p - x.2) * L - N, p - x.2)
  have hle : N ≤ p * L := le_mul_card_of_forall_le Y fun y hy ↦ (hY y hy).le
  have hnodup : ((coulombPairs p N N Y).map f).Nodup :=
    (nodup_coulombPairs p N N Y).map_on fun ⟨i₁, k₁⟩ h₁ ⟨i₂, k₂⟩ h₂ heq ↦ by
      rw [mem_coulombPairs] at h₁ h₂
      have h1 := (comp_pair_arith hp h₁.2.2.2.1 hle h₁.2.2.2.2.2).1
      have h2 := (comp_pair_arith hp h₂.2.2.2.1 hle h₂.2.2.2.2.2).1
      rcases Prod.mk.inj heq with ⟨hi, hk⟩
      have hk_eq : k₁ = k₂ := by dsimp only [f] at hk; omega
      subst hk_eq; dsimp only [f] at hi; ext <;> omega
  have hsub : (coulombPairs p N N Y).map f ⊆ coulombPairs p N' N' Y' := by
    rintro ⟨i', k'⟩ hx
    rcases List.mem_map.mp hx with ⟨⟨i, k⟩, hmem, heq⟩
    rw [mem_coulombPairs] at hmem
    rcases hmem with ⟨_, _, hk1, hk2, hbox, hgt⟩
    obtain ⟨hN2, hnum⟩ := comp_pair_arith hp hk2 hle hgt
    have hboxc := boxesUpToCol_complementPartition hk2.le Y hY
    have hbox' : i + (p - k) * L - N ≤ boxesUpToCol Y' (p - k) := by
      dsimp only [L, Y']; omega
    rw [← heq, mem_coulombPairs]; dsimp only [f, N']
    exact ⟨by omega, hbox'.trans (boxesUpToCol_le_N Y' _), by omega, by omega, hbox',
      by dsimp only [L] at hnum; rw [hnum]; exact hgt⟩
  have hmap : (coulombPairs p N N Y).map (fun x ↦ ((x.1 * p - x.2 * N : ℕ) : ℚ) / (p : ℚ)) =
      ((coulombPairs p N N Y).map f).map
        (fun x ↦ ((x.1 * p - x.2 * N' : ℕ) : ℚ) / (p : ℚ)) := by
    rw [List.map_map]; refine List.map_congr_left fun ⟨i, k⟩ hmem ↦ ?_
    rw [mem_coulombPairs] at hmem
    have hnum := (comp_pair_arith hp hmem.2.2.2.1 hle hmem.2.2.2.2.2).2
    simp only [Function.comp_def, f, N', L]; rw [hnum]
  rw [coulombSpectrum_def, coulombSpectrum_def, hmap, ← Multiset.map_coe, ← Multiset.map_coe]
  exact Multiset.map_le_map (Multiset.coe_le.mpr (hnodup.subperm fun _ h ↦ hsub h))

/-- **Unconditional Coulomb branch spectrum invariance under box complementation**
(`eq:iso2`, `eq:isoconj`): holds for every `p > 0` and partition `Y` with parts `< p`, without any
coprimality hypothesis on `gcd(p, N)`. -/
theorem coulombSpectrum_complementPartition {p N : ℕ} (hp : 0 < p) (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y < p) :
    coulombSpectrum p N N Y =
      coulombSpectrum p (p * Y.parts.card - N) (p * Y.parts.card - N)
        (complementPartition p Y hY) := by
  refine le_antisymm (coulombSpectrum_complementPartition_le hp Y hY) ?_
  have hinv := coulombSpectrum_complementPartition_le hp (complementPartition p Y hY)
    (complementPartition_lt p Y hY)
  have heq : p * (complementPartition p Y hY).parts.card - (p * Y.parts.card - N) = N :=
    complementPartition_sum_invol p Y hY
  have hcast : ∀ {M₁ M₂ : ℕ} (hM : M₁ = M₂) (P₁ : Nat.Partition M₁) (P₂ : Nat.Partition M₂),
      P₁.parts = P₂.parts → coulombSpectrum p M₁ M₁ P₁ = coulombSpectrum p M₂ M₂ P₂ := by
    rintro M₁ _ rfl P₁ P₂ hp'; obtain rfl := Nat.Partition.ext hp'; rfl
  exact hinv.trans_eq (hcast heq _ Y (complementPartition_complementPartition_parts p Y hY))

private theorem card_filter_lt_sub_eq_Ico {p j : ℕ} (_hj1 : 1 ≤ j) (hj2 : j < p)
    (s : Multiset ℕ) (hs : ∀ y ∈ s, y < p) :
    ((s.map (p - ·)).filter (j < ·)).card = s.card - (s.filter (p - 1 - j < ·)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have hih := ih fun y hy ↦ hs y (Multiset.mem_cons_of_mem hy)
    have hle : (s.filter (p - 1 - j < ·)).card ≤ s.card := Multiset.card_le_card (s.filter_le _)
    simp only [Multiset.map_cons, Multiset.filter_cons, Multiset.card_cons]
    by_cases h1 : p - 1 - j < a
    · have h2 : ¬ j < p - a := by omega
      simp only [h1, h2, ↓reduceIte, Multiset.singleton_add, Multiset.card_cons, zero_add]; omega
    · have h2 : j < p - a := by omega
      simp only [h1, h2, ↓reduceIte, Multiset.singleton_add, Multiset.card_cons, zero_add]; omega

/-- Conjugate column-square sum identity for `complementPartition`. -/
theorem sum_sq_conjugate_complementPartition {p N : ℕ} (hp : 0 < p) (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y < p) :
    ((((complementPartition p Y hY).conjugate.parts.map (· ^ 2)).sum : ℕ) : ℤ) =
      (((Y.conjugate.parts.map (· ^ 2)).sum : ℕ) : ℤ) +
        (p : ℤ) * (Y.parts.card : ℤ) ^ 2 - 2 * (Y.parts.card : ℤ) * (N : ℤ) := by
  have hYle : ∀ y ∈ Y.parts, y ≤ p := fun y hy ↦ (hY y hy).le
  have hbound : ∀ z ∈ (complementPartition p Y hY).parts, z ≤ p :=
    fun z hz ↦ (complementPartition_lt p Y hY z hz).le
  have h0 : ((((complementPartition p Y hY).parts.filter (0 < ·)).card : ℕ) : ℤ) =
      (Y.parts.card : ℤ) := by
    rw [Nat.Partition.filter_pos_parts, complementPartition_card]
  have hpos : ∑ j ∈ Finset.Ico 1 p,
      ((((complementPartition p Y hY).parts.filter (j < ·)).card : ℕ) : ℤ) ^ 2 =
      ∑ t ∈ Finset.range (p - 1),
        ((Y.parts.card : ℤ) - ((Y.parts.filter (t < ·)).card : ℤ)) ^ 2 :=
    Finset.sum_bij (fun j _ ↦ p - 1 - j)
      (fun j hj ↦ by rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega)
      (fun j₁ h₁ j₂ h₂ heq ↦ by rw [Finset.mem_Ico] at h₁ h₂; omega)
      (fun t ht ↦ by
        rw [Finset.mem_range] at ht
        exact ⟨p - 1 - t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        rw [complementPartition_parts, card_filter_lt_sub_eq_Ico hj.1 hj.2 Y.parts hY,
          Nat.cast_sub (Multiset.card_le_card (Y.parts.filter_le _))])
  have hbox : ∑ t ∈ Finset.range p, ((Y.parts.filter (t < ·)).card : ℤ) = (N : ℤ) := by
    exact_mod_cast (boxesUpToCol_eq_sum_range_filter Y p).symm.trans (boxesUpToCol_eq_N Y hYle)
  have hfull : ∑ t ∈ Finset.range p,
      ((Y.parts.card : ℤ) - ((Y.parts.filter (t < ·)).card : ℤ)) ^ 2 =
      (p : ℤ) * (Y.parts.card : ℤ) ^ 2 - 2 * (Y.parts.card : ℤ) * (N : ℤ) +
        ∑ t ∈ Finset.range p, ((Y.parts.filter (t < ·)).card : ℤ) ^ 2 := by
    rw [Finset.sum_congr rfl fun t _ ↦ show
        ((Y.parts.card : ℤ) - ((Y.parts.filter (t < ·)).card : ℤ)) ^ 2 =
          (Y.parts.card : ℤ) ^ 2 - 2 * (Y.parts.card : ℤ) * ((Y.parts.filter (t < ·)).card : ℤ) +
            ((Y.parts.filter (t < ·)).card : ℤ) ^ 2 by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum, hbox]
  have hsplit : ∑ t ∈ Finset.range p,
      ((Y.parts.card : ℤ) - ((Y.parts.filter (t < ·)).card : ℤ)) ^ 2 =
      (∑ t ∈ Finset.range (p - 1),
        ((Y.parts.card : ℤ) - ((Y.parts.filter (t < ·)).card : ℤ)) ^ 2) +
        ((Y.parts.card : ℤ) - ((Y.parts.filter (p - 1 < ·)).card : ℤ)) ^ 2 := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, Finset.sum_range_succ]
  have hlast : (Y.parts.filter (p - 1 < ·)).card = 0 :=
    Multiset.card_eq_zero.mpr (Multiset.filter_eq_nil.mpr fun a ha ↦ by have := hY a ha; omega)
  have hsqY : (((Y.conjugate.parts.map (· ^ 2)).sum : ℕ) : ℤ) =
      ∑ t ∈ Finset.range p, ((Y.parts.filter (t < ·)).card : ℤ) ^ 2 := by
    rw [Y.sum_map_conjugate_parts (· ^ 2) (by norm_num) hYle, Nat.cast_sum]
    simp only [Nat.cast_pow]
  conv_lhs =>
    rw [(complementPartition p Y hY).sum_map_conjugate_parts (· ^ 2) (by norm_num) hbound,
      Nat.cast_sum, show Finset.range p = insert 0 (Finset.Ico 1 p) by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
  simp only [Nat.cast_pow]; rw [h0, hpos]; rw [hlast, Nat.cast_zero, sub_zero] at hsplit
  linear_combination hfull - hsplit - hsqY

private theorem pos_sub_mul_card_of_pos {p N : ℕ} (hN : 0 < N) (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y < p) : 0 < p * Y.parts.card - N := by
  have hne : Y.parts ≠ 0 := fun h0 ↦ by have := Y.parts_sum; rw [h0] at this; simp at this; omega
  rcases Multiset.exists_mem_of_ne_zero hne with ⟨y₀, hy₀⟩
  have hlt := hY y₀ hy₀
  have hmem : p - y₀ ∈ (complementPartition p Y hY).parts := by
    rw [complementPartition_parts]; exact Multiset.mem_map.mpr ⟨y₀, hy₀, rfl⟩
  exact lt_of_lt_of_le (by omega : 0 < p - y₀)
    (Multiset.le_sum_of_mem hmem |>.trans_eq (complementPartition p Y hY).parts_sum)

/-- **Unconditional conformal central charge $c$ invariance under box complementation**
(`eq:iso2`, `eq:isoconj`): holds for every `0 < p`, `0 < N`, and `Y` with parts `< p`. -/
theorem cCentralChargeIR_complementPartition {p N : ℕ} (hp : 0 < p) (hN : 0 < N)
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y < p) :
    cCentralChargeIR p N N Y =
      cCentralChargeIR p (p * Y.parts.card - N) (p * Y.parts.card - N)
        (complementPartition p Y hY) := by
  have hN' : 0 < p * Y.parts.card - N := pos_sub_mul_card_of_pos hN Y hY
  have hle : N ≤ p * Y.parts.card := le_mul_card_of_forall_le Y fun y hy ↦ (hY y hy).le
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have h1 := c_sub_a_IR_typeI hp hN Y
  have h2 := c_sub_a_IR_typeI hp hN' (complementPartition p Y hY)
  rw [gcd_p_sub_mul_card Y fun y hy ↦ (hY y hy).le] at h2
  have hsqQ : ((((complementPartition p Y hY).conjugate.parts.map (· ^ 2)).sum : ℕ) : ℚ) =
      (((Y.conjugate.parts.map (· ^ 2)).sum : ℕ) : ℚ) +
        (p : ℚ) * (Y.parts.card : ℚ) ^ 2 - 2 * (Y.parts.card : ℚ) * (N : ℚ) := by
    have hZ := congrArg (Int.cast : ℤ → ℚ) (sum_sq_conjugate_complementPartition hp Y hY)
    simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_ofNat] using hZ
  have hN'Q : ((p * Y.parts.card - N : ℕ) : ℚ) = (p : ℚ) * (Y.parts.card : ℚ) - (N : ℚ) := by
    rw [Nat.cast_sub hle, Nat.cast_mul]
  have hca : 48 * (cCentralChargeIR p N N Y - aCentralChargeIR p N N Y) =
      48 * (cCentralChargeIR p (p * Y.parts.card - N) (p * Y.parts.card - N)
        (complementPartition p Y hY) -
        aCentralChargeIR p (p * Y.parts.card - N) (p * Y.parts.card - N)
          (complementPartition p Y hY)) := by
    rw [h1, h2, hsqQ, hN'Q]; field_simp; ring
  have hst := congrArg shapereTachikawa (coulombSpectrum_complementPartition hp Y hY)
  rw [← two_mul_aIR_sub_cIR, ← two_mul_aIR_sub_cIR] at hst
  linarith

/-- **Unconditional conformal central charge $a$ invariance under box complementation**
(`eq:iso2`, `eq:isoconj`): holds for every `0 < p`, `0 < N`, and `Y` with parts `< p`. -/
theorem aCentralChargeIR_complementPartition {p N : ℕ} (hp : 0 < p) (hN : 0 < N)
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y < p) :
    aCentralChargeIR p N N Y =
      aCentralChargeIR p (p * Y.parts.card - N) (p * Y.parts.card - N)
        (complementPartition p Y hY) := by
  have hc := cCentralChargeIR_complementPartition hp hN Y hY
  have hst := congrArg shapereTachikawa (coulombSpectrum_complementPartition hp Y hY)
  rw [← two_mul_aIR_sub_cIR, ← two_mul_aIR_sub_cIR] at hst; linarith

/-- Matching simple-factor rank
$\mathfrak{su}(l_\alpha) \leftrightarrow \mathfrak{su}(l_{p-\alpha})$ under
`complementPartition` for every `α < p`. -/
theorem regPunctureSimpleFactorRank_complementPartition {p N α : ℕ} (hα : α < p)
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y < p) :
    regPunctureSimpleFactorRank (complementPartition p Y hY) (p - α) =
      regPunctureSimpleFactorRank Y α := by
  rw [regPunctureSimpleFactorRank_def, regPunctureSimpleFactorRank_def,
    complementPartition_count p Y hY hα]

private theorem flavour_term_eq_min_max {p α y : ℕ} (hp : 0 < p) (hα : 1 ≤ α) (hy : 1 ≤ y) :
    2 * (α : ℚ) * (y : ℚ) - 2 * (α : ℚ) * (y : ℚ) / (p : ℚ) - 4 * ngPairCount α y =
      2 * ((min α y : ℕ) : ℚ) * ((p : ℚ) - ((max α y : ℕ) : ℚ)) / (p : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [ngPairCount_eq_min_max hα hy]
  rcases le_total α y with h | h
  · rw [min_eq_left h, max_eq_right h, Nat.cast_mul, Nat.cast_sub hy, Nat.cast_one]
    field_simp; ring
  · rw [min_eq_right h, max_eq_left h, Nat.cast_mul, Nat.cast_sub hα, Nat.cast_one]
    field_simp; ring

/-- **Unconditional IR flavour central charge invariance under box complementation**
(`eq:iso2`, `eq:isoconj`): for `1 ≤ α < p`, the $\mathfrak{su}(l_{p - \alpha})$ level of `[Y^c]`
equals the $\mathfrak{su}(l_\alpha)$ level of `[Y]`. -/
theorem flavourCentralChargeIR_complementPartition {p N α : ℕ} (hp : 0 < p) (hα1 : 1 ≤ α)
    (hαp : α < p) (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y < p) :
    flavourCentralChargeIR p (p * Y.parts.card - N) (p * Y.parts.card - N)
        (complementPartition p Y hY) (p - α) =
      flavourCentralChargeIR p N N Y α := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hsum_parts : ∀ {M : ℕ} (P : Nat.Partition M) {β : ℕ} (hβ : 1 ≤ β),
      flavourCentralChargeIR p M M P β =
        (P.parts.map fun y ↦
          2 * ((min β y : ℕ) : ℚ) * ((p : ℚ) - ((max β y : ℕ) : ℚ)) / (p : ℚ)).sum := by
    intro M P β hβ
    rw [flavourCentralChargeIR_def, flavourCentralChargeUV_typeI hp.ne' M, kNG_eq_sum_parts,
      show (M : ℚ) = (P.parts.map (Nat.cast : ℕ → ℚ)).sum by rw [← Nat.cast_multiset_sum,
        P.parts_sum]]
    have hlhs_gen : ∀ s : Multiset ℕ,
        (β : ℚ) * (2 * (((p : ℚ) - 1) * (s.map (Nat.cast : ℕ → ℚ)).sum / (p : ℚ))) +
          (-4) * (s.map (ngPairCount β)).sum =
        (s.map fun y : ℕ ↦
          2 * (β : ℚ) * (y : ℚ) - 2 * (β : ℚ) * (y : ℚ) / (p : ℚ) -
            4 * ngPairCount β y).sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        rw [← ih]; field_simp; ring
    rw [hlhs_gen]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun y hy ↦ ?_)
    exact flavour_term_eq_min_max hp hβ (P.parts_pos hy)
  rw [hsum_parts (complementPartition p Y hY) (by omega), hsum_parts Y hα1,
    complementPartition_parts, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun y hy ↦ ?_)
  have hy1 : 1 ≤ y := Y.parts_pos hy
  have hyp : y < p := hY y hy
  simp only [Function.comp_def]
  have hmin : min (p - α) (p - y) = p - max α y := by omega
  have hmax : max (p - α) (p - y) = p - min α y := by omega
  rw [hmin, hmax, Nat.cast_sub (by omega : max α y ≤ p),
    Nat.cast_sub (by omega : min α y ≤ p)]; ring

end BoxComplementEquivalences

/-! ### 2. Unconditional Column Addition (`eq:isoql`, `eq:isopl`, `eq:zeroflavcc`) -/

section ColumnAdditionEquivalences

private theorem addCols_pair_arith {p l N i k : ℕ} (hk : k < p) (hgt : p < i * p - k * N) :
    (i + k * l) * p - k * (p * l + N) = i * p - k * N := by
  have hle : k * N ≤ i * p := by omega
  have h1 : k * (p * l + N) = k * l * p + k * N := by ring
  have h2 : (i + k * l) * p = i * p + k * l * p := by ring
  rw [h1, h2]; omega

private theorem addCols_pair_back_lt {p l N i' k : ℕ} (hp : 0 < p)
    (hgt : p < i' * p - k * (p * l + N)) : k * l + 2 ≤ i' := by
  have h1 : p + k * (p * l + N) < i' * p := by omega
  have h2 : (k * l + 1) * p + k * N = p + k * (p * l + N) := by ring
  have h3 : (k * l + 1) * p < i' * p := by omega
  exact Nat.lt_of_mul_lt_mul_right h3

/-- **Unconditional Coulomb branch spectrum invariance under column addition** (`eq:isoql`,
`eq:isopl`): adding `l` columns of height `p` preserves `coulombSpectrum` for all `p > 0` and
arbitrary partitions `Y : Nat.Partition N`. -/
theorem coulombSpectrum_addFullCols {p l N : ℕ} (hp : 0 < p) (Y : Nat.Partition N) :
    coulombSpectrum p (p * l + N) (p * l + N) (addFullCols p l hp Y) =
      coulombSpectrum p N N Y := by
  let f : ℕ × ℕ → ℕ × ℕ := fun x ↦ (x.1 + x.2 * l, x.2)
  have hnodup : ((coulombPairs p N N Y).map f).Nodup :=
    (nodup_coulombPairs p N N Y).map_on fun ⟨i₁, k₁⟩ _ ⟨i₂, k₂⟩ _ heq ↦ by
      rcases Prod.mk.inj heq with ⟨hi, hk⟩
      have hk_eq : k₁ = k₂ := hk
      subst hk_eq; dsimp only [f] at hi; ext <;> omega
  have hperm : ((coulombPairs p N N Y).map f).Perm
      (coulombPairs p (p * l + N) (p * l + N) (addFullCols p l hp Y)) := by
    rw [List.perm_ext_iff_of_nodup hnodup (nodup_coulombPairs _ _ _ _)]
    rintro ⟨i', k'⟩; rw [List.mem_map, mem_coulombPairs]; constructor
    · rintro ⟨⟨i, k⟩, hmem, heq⟩
      rw [mem_coulombPairs] at hmem
      rcases hmem with ⟨hi2, hiN, hk1, hkp, hbox, hgt⟩
      have hbox' := boxesUpToCol_addFullCols p l hp Y k
      rw [min_eq_left hkp.le, mul_comm l k] at hbox'
      have hnum := addCols_pair_arith (l := l) hkp hgt
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; dsimp only [f]
      have hbox_le : i + k * l ≤ boxesUpToCol (addFullCols p l hp Y) k := by omega
      exact ⟨by omega, hbox_le.trans (boxesUpToCol_le_N _ _), hk1, hkp, hbox_le, by omega⟩
    · rintro ⟨_, _, hk1, hkp, hbox, hgt⟩
      have hge := addCols_pair_back_lt hp hgt
      have hbox' := boxesUpToCol_addFullCols p l hp Y k'
      rw [min_eq_left hkp.le, mul_comm l k'] at hbox'
      have hboxY : i' - k' * l ≤ boxesUpToCol Y k' := by omega
      have hnum : (i' - k' * l) * p - k' * N = i' * p - k' * (p * l + N) := by
        have h1 : (i' - k' * l) * p + k' * l * p = i' * p := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : k' * l ≤ i')]
        have h2 : k' * (p * l + N) = k' * l * p + k' * N := by ring
        omega
      refine ⟨(i' - k' * l, k'), ?_, Prod.ext (by dsimp only [f]; omega) rfl⟩
      rw [mem_coulombPairs]
      exact ⟨by omega, hboxY.trans (boxesUpToCol_le_N Y k'), hk1, hkp, hboxY, by omega⟩
  have hmap : ((coulombPairs p N N Y).map f).map
        (fun x ↦ ((x.1 * p - x.2 * (p * l + N) : ℕ) : ℚ) / (p : ℚ)) =
      (coulombPairs p N N Y).map (fun x ↦ ((x.1 * p - x.2 * N : ℕ) : ℚ) / (p : ℚ)) := by
    rw [List.map_map]; refine List.map_congr_left fun ⟨i, k⟩ hmem ↦ ?_
    rw [mem_coulombPairs] at hmem
    simp only [Function.comp_def, f, addCols_pair_arith (l := l) hmem.2.2.2.1 hmem.2.2.2.2.2]
  rw [coulombSpectrum_def, coulombSpectrum_def, ← hmap, Multiset.coe_eq_coe]
  exact hperm.symm.map _

/-- Zero-padded `complementPartitionWithZeros` leaves Coulomb branch spectrum invariant for
all `p > 0` and `Y` with parts `< p`. -/
theorem coulombSpectrum_complementPartitionWithZeros {p l N : ℕ} (hp : 0 < p)
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y < p) :
    coulombSpectrum p N N Y =
      coulombSpectrum p (p * (Y.parts.card + l) - N) (p * (Y.parts.card + l) - N)
        (complementPartitionWithZeros p l Y fun y hy ↦ (hY y hy).le) := by
  have hle : N ≤ p * Y.parts.card := le_mul_card_of_forall_le Y fun y hy ↦ (hY y hy).le
  have hM : p * (Y.parts.card + l) - N = p * l + (p * Y.parts.card - N) := by
    rw [Nat.mul_add, mul_comm p l]; omega
  have hcast : ∀ {M₁ M₂ : ℕ} (h : M₁ = M₂) (P₁ : Nat.Partition M₁) (P₂ : Nat.Partition M₂),
      P₁.parts = P₂.parts → coulombSpectrum p M₁ M₁ P₁ = coulombSpectrum p M₂ M₂ P₂ := by
    rintro M₁ _ rfl P₁ P₂ hp'; obtain rfl := Nat.Partition.ext hp'; rfl
  exact (coulombSpectrum_complementPartition hp Y hY).trans
    ((coulombSpectrum_addFullCols (l := l) hp (complementPartition p Y hY)).symm.trans
      (hcast hM.symm _ _ (complementPartitionWithZeros_eq_addFullCols_parts p l hp Y hY).symm))

/-- Complementing `[p^l, Y]` via `complementPartitionWithZeros p 0` preserves `coulombSpectrum` for
all `p > 0` and `Y` with parts `< p`. -/
theorem coulombSpectrum_complementPartitionWithZeros_addFullCols {p l N : ℕ} (hp : 0 < p)
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y < p) :
    coulombSpectrum p N N Y =
      coulombSpectrum p (p * (addFullCols p l hp Y).parts.card - (p * l + N))
        (p * (addFullCols p l hp Y).parts.card - (p * l + N))
        (complementPartitionWithZeros p 0 (addFullCols p l hp Y)
          (addFullCols_le p l hp Y fun y hy ↦ (hY y hy).le)) := by
  have hM : p * (addFullCols p l hp Y).parts.card - (p * l + N) = p * Y.parts.card - N := by
    rw [addFullCols_card, Nat.mul_add]; omega
  have hcast : ∀ {M₁ M₂ : ℕ} (h : M₁ = M₂) (P₁ : Nat.Partition M₁) (P₂ : Nat.Partition M₂),
      P₁.parts = P₂.parts → coulombSpectrum p M₁ M₁ P₁ = coulombSpectrum p M₂ M₂ P₂ := by
    rintro M₁ _ rfl P₁ P₂ hp'; obtain rfl := Nat.Partition.ext hp'; rfl
  exact (coulombSpectrum_complementPartition hp Y hY).trans
    (hcast hM.symm _ _ (complementPartitionWithZeros_addFullCols_parts p l hp Y hY).symm)

/-- Conjugate column-square sum identity under `addFullCols`: adding `l` columns of height `p`
adds `p * l ^ 2 + 2 * l * N` to `∑ (Y^T_j)^2` whenever all parts of `Y` are `≤ p`. -/
theorem sum_sq_conjugate_addFullCols {p l N : ℕ} (hp : 0 < p) (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y ≤ p) :
    ((addFullCols p l hp Y).conjugate.parts.map (· ^ 2)).sum =
      p * l ^ 2 + 2 * l * N + (Y.conjugate.parts.map (· ^ 2)).sum := by
  have hle' := addFullCols_le p l hp Y hY
  rw [(addFullCols p l hp Y).sum_map_conjugate_parts (· ^ 2) (by norm_num) hle',
    Y.sum_map_conjugate_parts (· ^ 2) (by norm_num) hY]
  have hbox : ∑ j ∈ Finset.range p, (Y.parts.filter (j < ·)).card = N :=
    (boxesUpToCol_eq_sum_range_filter Y p).symm.trans (boxesUpToCol_eq_N Y hY)
  have hterm : ∀ j ∈ Finset.range p,
      ((addFullCols p l hp Y).parts.filter (j < ·)).card ^ 2 =
        l ^ 2 + 2 * l * (Y.parts.filter (j < ·)).card + (Y.parts.filter (j < ·)).card ^ 2 := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [addFullCols_parts, Multiset.filter_add, Multiset.card_add,
      Multiset.filter_eq_self.mpr fun z hz ↦ by rw [(Multiset.mem_replicate.mp hz).2]; exact hj,
      Multiset.card_replicate]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, smul_eq_mul, ← Finset.mul_sum, hbox]

/-- Vanishing of $\mathfrak{su}(l)$ IR flavour central charge under `addFullCols` (`eq:zeroflavcc`,
L1088): if every part of `Y` is at most `p`, the $\mathfrak{su}(l)$ symmetry from `[p^l, Y]` has
`k^{IR}_{su(l_p)} = 0`. -/
theorem flavourCentralChargeIR_addFullCols_self {p l N : ℕ} (hp : 0 < p) (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y ≤ p) :
    flavourCentralChargeIR p (p * l + N) (p * l + N) (addFullCols p l hp Y) p = 0 :=
  flavourCentralChargeIR_typeI_eq_zero_of_le hp _ (addFullCols_le p l hp Y hY)

/-- **Unconditional IR flavour central charge invariance under column addition**: for all
`1 ≤ α ≤ p` (without coprimality or restrictions on `Y`), adding `l` columns of height `p` leaves
$k_{\mathfrak{su}(l_\alpha)}^{\mathrm{IR}}$ invariant (`L1065--1091`). -/
theorem flavourCentralChargeIR_addFullCols_of_le {p l N α : ℕ} (hp : 0 < p) (hα1 : 1 ≤ α)
    (hαp : α ≤ p) (Y : Nat.Partition N) :
    flavourCentralChargeIR p (p * l + N) (p * l + N) (addFullCols p l hp Y) α =
      flavourCentralChargeIR p N N Y α := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [flavourCentralChargeIR_def, flavourCentralChargeIR_def,
    flavourCentralChargeUV_typeI hp.ne' (p * l + N), flavourCentralChargeUV_typeI hp.ne' N,
    kNG_eq_sum_parts, kNG_eq_sum_parts, addFullCols_parts, Multiset.map_add, Multiset.sum_add,
    Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul,
    ngPairCount_eq_min_max hα1 hp, min_eq_left hαp, max_eq_right hαp, Nat.cast_mul,
    Nat.cast_sub hp, Nat.cast_one]
  push_cast; field_simp; ring

/-- **Unconditional conformal central charge $c$ invariance under column addition** (`eq:isoql`,
`eq:isopl`): holds for every `0 < p`, `0 < N`, and `Y` with parts `≤ p`. -/
theorem cCentralChargeIR_addFullCols {p l N : ℕ} (hp : 0 < p) (hN : 0 < N)
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p) :
    cCentralChargeIR p (p * l + N) (p * l + N) (addFullCols p l hp Y) =
      cCentralChargeIR p N N Y := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have h1 := c_sub_a_IR_typeI hp (by omega : 1 ≤ p * l + N) (addFullCols p l hp Y)
  have h2 := c_sub_a_IR_typeI hp hN Y
  rw [Nat.gcd_mul_left_add_right] at h1
  have hsq : ((((addFullCols p l hp Y).conjugate.parts.map (· ^ 2)).sum : ℕ) : ℚ) =
      (p : ℚ) * (l : ℚ) ^ 2 + 2 * (l : ℚ) * (N : ℚ) +
        (((Y.conjugate.parts.map (· ^ 2)).sum : ℕ) : ℚ) := by
    exact_mod_cast sum_sq_conjugate_addFullCols hp Y hY
  have hca : cCentralChargeIR p (p * l + N) (p * l + N) (addFullCols p l hp Y) -
      aCentralChargeIR p (p * l + N) (p * l + N) (addFullCols p l hp Y) =
      cCentralChargeIR p N N Y - aCentralChargeIR p N N Y := by
    have h48 : 48 * (cCentralChargeIR p (p * l + N) (p * l + N) (addFullCols p l hp Y) -
        aCentralChargeIR p (p * l + N) (p * l + N) (addFullCols p l hp Y)) =
        48 * (cCentralChargeIR p N N Y - aCentralChargeIR p N N Y) := by
      rw [h1, h2, hsq]; push_cast; field_simp; ring
    linarith
  have hst := congrArg shapereTachikawa (coulombSpectrum_addFullCols (l := l) hp Y)
  rw [← two_mul_aIR_sub_cIR, ← two_mul_aIR_sub_cIR] at hst
  linarith

/-- **Unconditional conformal central charge $a$ invariance under column addition** (`eq:isoql`,
`eq:isopl`): holds for every `0 < p`, `0 < N`, and `Y` with parts `≤ p`. -/
theorem aCentralChargeIR_addFullCols {p l N : ℕ} (hp : 0 < p) (hN : 0 < N)
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p) :
    aCentralChargeIR p (p * l + N) (p * l + N) (addFullCols p l hp Y) =
      aCentralChargeIR p N N Y := by
  have hc := cCentralChargeIR_addFullCols (l := l) hp hN Y hY
  have hst := congrArg shapereTachikawa (coulombSpectrum_addFullCols (l := l) hp Y)
  rw [← two_mul_aIR_sub_cIR, ← two_mul_aIR_sub_cIR] at hst; linarith

/-- **Unconditional conformal central charge $c$ invariance under `complementPartitionWithZeros`**
for all `0 < p`, `0 < N`, and `Y` with parts `< p`. -/
theorem cCentralChargeIR_complementPartitionWithZeros {p l N : ℕ} (hp : 0 < p) (hN : 0 < N)
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y < p) :
    cCentralChargeIR p N N Y =
      cCentralChargeIR p (p * (Y.parts.card + l) - N) (p * (Y.parts.card + l) - N)
        (complementPartitionWithZeros p l Y fun y hy ↦ (hY y hy).le) := by
  have hle : N ≤ p * Y.parts.card := le_mul_card_of_forall_le Y fun y hy ↦ (hY y hy).le
  have hM : p * (Y.parts.card + l) - N = p * l + (p * Y.parts.card - N) := by
    rw [Nat.mul_add, mul_comm p l]; omega
  have hN' : 0 < p * Y.parts.card - N := pos_sub_mul_card_of_pos hN Y hY
  have hcast : ∀ {M₁ M₂ : ℕ} (h : M₁ = M₂) (P₁ : Nat.Partition M₁) (P₂ : Nat.Partition M₂),
      P₁.parts = P₂.parts → cCentralChargeIR p M₁ M₁ P₁ = cCentralChargeIR p M₂ M₂ P₂ := by
    rintro M₁ _ rfl P₁ P₂ hp'; obtain rfl := Nat.Partition.ext hp'; rfl
  exact (cCentralChargeIR_complementPartition hp hN Y hY).trans
    ((cCentralChargeIR_addFullCols (l := l) hp hN' (complementPartition p Y hY)
      fun z hz ↦ (complementPartition_lt p Y hY z hz).le).symm.trans
      (hcast hM.symm _ _ (complementPartitionWithZeros_eq_addFullCols_parts p l hp Y hY).symm))

/-- **Unconditional conformal central charge $a$ invariance under `complementPartitionWithZeros`**
for all `0 < p`, `0 < N`, and `Y` with parts `< p`. -/
theorem aCentralChargeIR_complementPartitionWithZeros {p l N : ℕ} (hp : 0 < p) (hN : 0 < N)
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y < p) :
    aCentralChargeIR p N N Y =
      aCentralChargeIR p (p * (Y.parts.card + l) - N) (p * (Y.parts.card + l) - N)
        (complementPartitionWithZeros p l Y fun y hy ↦ (hY y hy).le) := by
  have hc := cCentralChargeIR_complementPartitionWithZeros (l := l) hp hN Y hY
  have hst := congrArg shapereTachikawa
    (coulombSpectrum_complementPartitionWithZeros (l := l) hp Y hY)
  rw [← two_mul_aIR_sub_cIR, ← two_mul_aIR_sub_cIR] at hst; linarith

end ColumnAdditionEquivalences

/-! ### 3. Principal Specializations and 3d Reduction Matches (`L1097--1341`) -/

section SpecializationsAnd3dMatch

private theorem inv_of_parts {p M₁ M₂ : ℕ} (hM : M₁ = M₂) (P₁ : Nat.Partition M₁)
    (P₂ : Nat.Partition M₂) (hp' : P₁.parts = P₂.parts) :
    coulombSpectrum p M₁ M₁ P₁ = coulombSpectrum p M₂ M₂ P₂ ∧
      cCentralChargeIR p M₁ M₁ P₁ = cCentralChargeIR p M₂ M₂ P₂ ∧
      aCentralChargeIR p M₁ M₁ P₁ = aCentralChargeIR p M₂ M₂ P₂ ∧
      ∀ α, regPunctureSimpleFactorRank P₁ α = regPunctureSimpleFactorRank P₂ α ∧
        flavourCentralChargeIR p M₁ M₁ P₁ α = flavourCentralChargeIR p M₂ M₂ P₂ α := by
  subst hM; obtain rfl := Nat.Partition.ext hp'; exact ⟨rfl, rfl, rfl, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- **Empty-puncture $(A_{N-1}, A_{k-1}) \cong (A_{k-1}, A_{N-1})$ equivalence** (`eq:iso1`,
L1052): for `0 < N < p`, $D_p(\mathfrak{sl}_N, [N])$ and $D_p(\mathfrak{sl}_{p-N}, [p - N])$
share identical Coulomb branch spectra, central charges `(c, a)`, and zero regular-puncture
flavour rank. -/
theorem equiv_iso1_emptyPuncture {p N : ℕ} (hN : 0 < N) (hNp : N < p) :
    let Y1 := Nat.Partition.indiscrete N
    let Y2 := Nat.Partition.indiscrete (p - N)
    coulombSpectrum p N N Y1 = coulombSpectrum p (p - N) (p - N) Y2 ∧
      cCentralChargeIR p N N Y1 = cCentralChargeIR p (p - N) (p - N) Y2 ∧
      aCentralChargeIR p N N Y1 = aCentralChargeIR p (p - N) (p - N) Y2 ∧
      regPunctureFlavourRank Y1 = 0 ∧ regPunctureFlavourRank Y2 = 0 := by
  intro Y1 Y2
  have hY : ∀ y ∈ Y1.parts, y < p := fun y hy ↦ by
    rw [Nat.Partition.indiscrete_parts hN.ne', Multiset.mem_singleton] at hy; omega
  have hsz : p * Y1.parts.card - N = p - N := by
    rw [Nat.Partition.indiscrete_parts hN.ne', Multiset.card_singleton, mul_one]
  have hpts : (complementPartition p Y1 hY).parts = Y2.parts := by
    rw [complementPartition_parts, Nat.Partition.indiscrete_parts hN.ne',
      Nat.Partition.indiscrete_parts (by omega : p - N ≠ 0), Multiset.map_singleton]
  obtain ⟨hcbT, hcT, haT, _⟩ := inv_of_parts hsz (complementPartition p Y1 hY) Y2 hpts
  exact ⟨(coulombSpectrum_complementPartition (by omega) Y1 hY).trans hcbT,
    (cCentralChargeIR_complementPartition (by omega) hN Y1 hY).trans hcT,
    (aCentralChargeIR_complementPartition (by omega) hN Y1 hY).trans haT,
    regPunctureFlavourRank_indiscrete N, regPunctureFlavourRank_indiscrete (p - N)⟩

/-- **Maximal-to-rectangular Type I equivalence** (`eq:iso2full`, L1233): for `1 < p` and `0 < N`,
$D_p(\mathfrak{sl}_N, [1^N])$ and $D_p(\mathfrak{sl}_{(p-1)N}, [(p-1)^N])$ share Coulomb branch
spectrum, `(c, a)`, $\mathfrak{su}(N)$ rank, and flavour central charge
`k^{IR}_{su(N)}([(p-1)^N]) = k^{UV}_{su(N)}([1^N])`. -/
theorem equiv_iso2full_maximalPuncture {p N : ℕ} (hp : 1 < p) (hN : 0 < N) :
    let Y1 := TauCeti.Nat.Partition.ones N
    let Y2 := rectPartition (p - 1) N (by omega)
    coulombSpectrum p N N Y1 = coulombSpectrum p ((p - 1) * N) ((p - 1) * N) Y2 ∧
      cCentralChargeIR p N N Y1 = cCentralChargeIR p ((p - 1) * N) ((p - 1) * N) Y2 ∧
      aCentralChargeIR p N N Y1 = aCentralChargeIR p ((p - 1) * N) ((p - 1) * N) Y2 ∧
      regPunctureSimpleFactorRank Y2 (p - 1) = regPunctureSimpleFactorRank Y1 1 ∧
      flavourCentralChargeIR p ((p - 1) * N) ((p - 1) * N) Y2 (p - 1) =
        flavourCentralChargeIR p N N Y1 1 := by
  intro Y1 Y2
  have hY : ∀ y ∈ Y1.parts, y < p := fun y hy ↦ by
    rw [TauCeti.Nat.Partition.ones_parts] at hy; rw [(Multiset.mem_replicate.mp hy).2]; exact hp
  have hsz : p * Y1.parts.card - N = (p - 1) * N := by
    rw [TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate, Nat.sub_mul, one_mul]
  have hpts := complementPartition_ones_parts p N hp
  obtain ⟨hcbT, hcT, haT, hα⟩ := inv_of_parts hsz (complementPartition p Y1 hY) Y2 hpts
  exact ⟨(coulombSpectrum_complementPartition (by omega) Y1 hY).trans hcbT,
    (cCentralChargeIR_complementPartition (by omega) hN Y1 hY).trans hcT,
    (aCentralChargeIR_complementPartition (by omega) hN Y1 hY).trans haT,
    ((hα (p - 1)).1.symm.trans (regPunctureSimpleFactorRank_complementPartition (by omega) Y1 hY)),
    (hα (p - 1)).2.symm.trans
      (flavourCentralChargeIR_complementPartition (by omega) le_rfl (by omega) Y1 hY)⟩

/-- **Xie level-rank hook duality** (`eq:isospecialcaseXie`, L1338): for `0 < N + l` and
`N + l < q`, $D_q(\mathfrak{sl}_{q-N}, [q - N - l, 1^l])$ and
$D_q(\mathfrak{sl}_{ql + N}, [(q - 1)^l, N + l])$ share Coulomb branch spectrum, `(c, a)`, and
$\mathfrak{su}(l)$ flavour central charge. -/
theorem equiv_isospecialcaseXie {q N l : ℕ} (hpos : 0 < N + l) (hlt : N + l < q) :
    let Y1 : Nat.Partition (q - N) :=
      { parts := (q - N - l) ::ₘ Multiset.replicate l 1
        parts_pos := by
          intro y hy
          rcases Multiset.mem_cons.mp hy with rfl | h
          · omega
          · rw [(Multiset.mem_replicate.mp h).2]; exact Nat.one_pos
        parts_sum := by simp; omega }
    let hY1 : ∀ y ∈ Y1.parts, y < q := fun y hy ↦ by
      change y ∈ (q - N - l) ::ₘ Multiset.replicate l 1 at hy
      rcases Multiset.mem_cons.mp hy with rfl | h
      · omega
      · rw [(Multiset.mem_replicate.mp h).2]; omega
    let Y2 : Nat.Partition (q * l + N) :=
      { parts := Multiset.replicate l (q - 1) + {N + l}
        parts_pos := by
          intro y hy
          rcases Multiset.mem_add.mp hy with h | h
          · rw [(Multiset.mem_replicate.mp h).2]; omega
          · rw [Multiset.mem_singleton.mp h]; exact hpos
        parts_sum := by
          rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, Multiset.sum_singleton]
          have : l * (q - 1) + l = l * q := by rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
          rw [mul_comm q l]; omega }
    (complementPartition q Y1 hY1).parts = Y2.parts ∧
      coulombSpectrum q (q - N) (q - N) Y1 = coulombSpectrum q (q * l + N) (q * l + N) Y2 ∧
      cCentralChargeIR q (q - N) (q - N) Y1 = cCentralChargeIR q (q * l + N) (q * l + N) Y2 ∧
      aCentralChargeIR q (q - N) (q - N) Y1 = aCentralChargeIR q (q * l + N) (q * l + N) Y2 ∧
      flavourCentralChargeIR q (q * l + N) (q * l + N) Y2 (q - 1) =
        flavourCentralChargeIR q (q - N) (q - N) Y1 1 := by
  intro Y1 hY1 Y2
  have hsz : q * Y1.parts.card - (q - N) = q * l + N := by
    change q * ((q - N - l) ::ₘ Multiset.replicate l 1).card - (q - N) = q * l + N
    rw [Multiset.card_cons, Multiset.card_replicate, Nat.mul_succ]; omega
  have hpts : (complementPartition q Y1 hY1).parts = Y2.parts := by
    rw [complementPartition_parts]
    change Multiset.map (q - ·) ((q - N - l) ::ₘ Multiset.replicate l 1) =
      Multiset.replicate l (q - 1) + {N + l}
    rw [Multiset.map_cons, Multiset.map_replicate, show q - (q - N - l) = N + l by omega,
      ← Multiset.singleton_add, add_comm]
  obtain ⟨hcbT, hcT, haT, hα⟩ := inv_of_parts hsz (complementPartition q Y1 hY1) Y2 hpts
  exact ⟨hpts,
    (coulombSpectrum_complementPartition (by omega) Y1 hY1).trans hcbT,
    (cCentralChargeIR_complementPartition (by omega) (by omega) Y1 hY1).trans hcT,
    (aCentralChargeIR_complementPartition (by omega) (by omega) Y1 hY1).trans haT,
    (hα (q - 1)).2.symm.trans
      (flavourCentralChargeIR_complementPartition (by omega) le_rfl (by omega) Y1 hY1)⟩

/-- **Exact 3d reduction match for `eq:isoql`** (Section 3.1, `eq:1106`, L1095--1212):
for `0 < N`, `0 < q`, `Nat.Coprime q N`, and `l : ℕ`, let `σ' = [q^l, 1^N]` and `ρ'` be the
coprime 3d reduction partition `typeI3dRedPartition q (q * l + N)`. Then:
1. `Nat.Coprime q (q * l + N)` (purely unitary $T_{\rho'}^{\sigma'}$ quiver);
2. `typeI3dRedFreeHypers q (q * l + N) = typeI3dRedFreeHypers q N` for all `N, q, l`;
3. `σ'.conjugate.Dominates ρ'`;
4. for `1 < q`, `tRhoSigmaFlavor σ' 1 = N` and `tRhoSigmaFlavor σ' q = l` (the `l` decoupled D5);
5. when `N < q`, `ρ'.parts = [(l + 1)^N, l^{q - N}]`, and for all `1 ≤ i ≤ q`,
   `tRhoSigmaGaugeInt ρ' σ' i = if i < N then N - i else 0`, matching $T(\mathfrak{su}(N))$
   (`1 ≤ i < N`) together with `q - N` rank-zero nodes (`N ≤ i ≤ q`);
6. when `q < N`, for every `i ≤ q`, `tRhoSigmaGaugeInt ρ' σ' i = tRhoSigmaGaugeInt ρ [1^N] i`. -/
theorem typeI3dRed_isoql_3d_match {q N : ℕ} (hq : 0 < q) (hN : 0 < N) (hcop : Nat.Coprime q N)
    (l : ℕ) :
    let σ' := addFullCols q l hq (TauCeti.Nat.Partition.ones N)
    let ρ' := typeI3dRedPartition q (q * l + N) hq
    let ρ := typeI3dRedPartition q N hq
    Nat.Coprime q (q * l + N) ∧
      typeI3dRedFreeHypers q (q * l + N) = typeI3dRedFreeHypers q N ∧
      σ'.conjugate.Dominates ρ' ∧
      (1 < q → tRhoSigmaFlavor σ' 1 = N ∧ tRhoSigmaFlavor σ' q = l) ∧
      (N < q → (0 < l → ρ'.parts = Multiset.replicate N (l + 1) + Multiset.replicate (q - N) l) ∧
        (l = 0 → ρ'.parts = Multiset.replicate N 1) ∧
        ∀ i, 1 ≤ i → i ≤ q →
          tRhoSigmaGaugeInt ρ' σ' i = if i < N then ((N - i : ℕ) : ℤ) else 0) ∧
      (q < N → ∀ i, i ≤ q → tRhoSigmaGaugeInt ρ' σ' i =
        tRhoSigmaGaugeInt ρ (TauCeti.Nat.Partition.ones N) i) := by
  intro σ' ρ' ρ
  have hcop' : Nat.Coprime q (q * l + N) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_mul_left_add_right]; exact hcop.gcd_eq_one
  have hfree : typeI3dRedFreeHypers q (q * l + N) = typeI3dRedFreeHypers q N := by
    rw [typeI3dRedFreeHypers_def, typeI3dRedFreeHypers_def,
      show Nat.gcd N q = 1 from hcop.symm.gcd_eq_one,
      show Nat.gcd (q * l + N) q = 1 from hcop'.symm.gcd_eq_one]
    dsimp only
    simp only [Nat.div_one, one_mul, typeI3dRedX_def]
    rcases eq_or_ne l 0 with rfl | hl0
    · simp
    · have hnot : ¬ (q * l + N ≤ q) := by
        have := Nat.mul_le_mul_left q (by omega : 1 ≤ l); omega
      rw [ite_eq_right hnot, typeI3dRedMA_def, typeI3dRedMB_def]
      have hx' : (q * l + N) / q = l + N / q := by rw [Nat.mul_add_div hq]
      rw [hx']
      have hB' : (q * l + N) - q * (l + N / q) = N % q := by
        have := Nat.div_add_mod N q; rw [Nat.mul_add]; omega
      have hA' : q * (l + N / q + 1) - (q * l + N) = q - N % q := by
        have := Nat.div_add_mod N q; rw [Nat.mul_add, Nat.mul_add]; omega
      rw [hB', hA']
      split_ifs with hle
      · have hmod : N % q = N ∨ q = N := by
          rcases hle.lt_or_eq with hlt | rfl
          · exact Or.inl (Nat.mod_eq_of_lt hlt)
          · exact Or.inr rfl
        rcases hmod with hm | rfl
        · rw [hm]
        · have hq1 : q = 1 := (Nat.gcd_self q).symm.trans hcop.gcd_eq_one
          subst hq1; simp
      · rw [typeI3dRedMA_def, typeI3dRedMB_def]
        have hB : N - q * (N / q) = N % q := by have := Nat.div_add_mod N q; omega
        have hA : q * (N / q + 1) - N = q - N % q := by
          have := Nat.div_add_mod N q; rw [Nat.mul_add_one]; omega
        rw [hB, hA]
  have hflav : 1 < q → tRhoSigmaFlavor σ' 1 = N ∧ tRhoSigmaFlavor σ' q = l := fun hq1 ↦ by
    rw [tRhoSigmaFlavor_def, tRhoSigmaFlavor_def, addFullCols_count_ne q l hq _ hq1.ne,
      addFullCols_count_self, TauCeti.Nat.Partition.ones_parts, Multiset.count_replicate,
      Multiset.count_replicate, ite_eq_left rfl, ite_eq_right hq1.ne, zero_add]
    exact ⟨rfl, rfl⟩
  have hlt_match : N < q →
      (0 < l → ρ'.parts = Multiset.replicate N (l + 1) + Multiset.replicate (q - N) l) ∧
        (l = 0 → ρ'.parts = Multiset.replicate N 1) ∧
        ∀ i, 1 ≤ i → i ≤ q →
          tRhoSigmaGaugeInt ρ' σ' i = if i < N then ((N - i : ℕ) : ℤ) else 0 := fun hNq ↦ by
    rcases eq_or_ne l 0 with rfl | hl0
    · have h0 : q * 0 + N = N := by omega
      have hρ' : ρ'.parts = (TauCeti.Nat.Partition.ones N).parts := by
        have hpart := typeI3dRedPartition_of_le hq (by omega : q * 0 + N ≤ q)
        change (typeI3dRedPartition q (q * 0 + N) hq).parts = _
        rw [hpart, TauCeti.Nat.Partition.ones_parts, h0, TauCeti.Nat.Partition.ones_parts]
      have hσ' : σ'.parts = (TauCeti.Nat.Partition.ones N).parts := by
        change (addFullCols q 0 hq (TauCeti.Nat.Partition.ones N)).parts = _
        rw [addFullCols_parts, Multiset.replicate_zero, zero_add]
      refine ⟨fun h ↦ (Nat.lt_irrefl 0 h).elim,
        fun _ ↦ hρ'.trans (TauCeti.Nat.Partition.ones_parts N), fun i hi1 hiq ↦ ?_⟩
      have hcast : ∀ {M₁ M₂ : ℕ} (hM : M₁ = M₂) (P₁ : Nat.Partition M₁) (P₂ : Nat.Partition M₂)
          (Q₁ : Nat.Partition M₁) (Q₂ : Nat.Partition M₂),
          P₁.parts = P₂.parts → Q₁.parts = Q₂.parts →
          tRhoSigmaGaugeInt P₁ Q₁ i = tRhoSigmaGaugeInt P₂ Q₂ i := by
        rintro M₁ _ rfl P₁ P₂ Q₁ Q₂ hp1 hq1'
        obtain rfl := Nat.Partition.ext hp1; obtain rfl := Nat.Partition.ext hq1'; rfl
      rw [hcast h0 ρ' (TauCeti.Nat.Partition.ones N) σ' (TauCeti.Nat.Partition.ones N) hρ' hσ']
      by_cases hiN : i < N
      · rw [ite_eq_left hiN, tSuN_gauge_eq hi1 hiN.le]
      · rw [ite_eq_right hiN, tRhoSigmaGaugeInt_of_card_le _ _ (by
            rw [TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate]; omega),
          boxesUpToCol_ones, ite_eq_right (by omega : i ≠ 0), sub_self]
    · have hqle : q ≤ q * l + N := by
        have := Nat.mul_le_mul_left q (by omega : 1 ≤ l); omega
      have hdiv : (q * l + N) / q = l := by rw [Nat.mul_add_div hq, Nat.div_eq_of_lt hNq, add_zero]
      have hB : typeI3dRedMB q (q * l + N) ((q * l + N) / q) = N := by
        rw [hdiv, typeI3dRedMB_def]; omega
      have hA : typeI3dRedMA q (q * l + N) ((q * l + N) / q) = q - N := by
        rw [hdiv, typeI3dRedMA_def, Nat.mul_add_one]; omega
      have hpts : ρ'.parts = Multiset.replicate N (l + 1) + Multiset.replicate (q - N) l := by
        rw [show ρ'.parts = _ from typeI3dRedPartition_parts_of_le hq hqle, hB, hA, hdiv]
      have hsort : ρ'.parts.sort (· ≥ ·) =
          List.replicate N (l + 1) ++ List.replicate (q - N) l := by
        rw [hpts, ← Multiset.coe_replicate, ← Multiset.coe_replicate, Multiset.coe_add,
          Multiset.coe_sort]
        exact List.mergeSort_of_pairwise (List.pairwise_append.mpr
          ⟨List.pairwise_replicate.mpr (Or.inr (decide_eq_true le_rfl)),
            List.pairwise_replicate.mpr (Or.inr (decide_eq_true le_rfl)), fun a ha b hb ↦ by
              rw [(List.mem_replicate.mp ha).2, (List.mem_replicate.mp hb).2]
              exact decide_eq_true (Nat.le_succ _)⟩)
      refine ⟨fun _ ↦ hpts, fun h ↦ (hl0 h).elim, fun i _ hiq ↦ ?_⟩
      rw [tRhoSigmaGaugeInt_eq_boxes_sub, boxesUpToCol_addFullCols, min_eq_left hiq,
        boxesUpToCol_ones, ite_eq_right (by omega : i ≠ 0), hsort]
      by_cases hiN : i < N
      · rw [ite_eq_left hiN, List.take_append_of_le_length (by simp; omega), List.take_replicate,
          min_eq_left hiN.le, List.sum_replicate, smul_eq_mul]
        have hsub1 : N - i = l * i + N - i * (l + 1) := by
          rw [Nat.mul_add_one, mul_comm l i]; omega
        have hle1 : i * (l + 1) ≤ l * i + N := by
          rw [Nat.mul_add_one, mul_comm l i]; omega
        rw [hsub1, Nat.cast_sub hle1]
      · rw [ite_eq_right hiN, List.take_append, List.take_of_length_le (by simp; omega),
          List.length_replicate, List.take_replicate, min_eq_left (by omega : i - N ≤ q - N),
          List.sum_append, List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul]
        have hsum1 : N * (l + 1) + (i - N) * l = l * i + N := by
          zify [show N ≤ i by omega]; ring
        rw [hsum1, sub_self]
  have hgt_match : q < N → ∀ i, i ≤ q →
      tRhoSigmaGaugeInt ρ' σ' i = tRhoSigmaGaugeInt ρ (TauCeti.Nat.Partition.ones N) i := by
    intro hqN i hiq
    have hqle' : q ≤ q * l + N := by nlinarith
    have hdiv : (q * l + N) / q = l + N / q := Nat.mul_add_div hq l N
    have hB' : typeI3dRedMB q (q * l + N) ((q * l + N) / q) = typeI3dRedMB q N (N / q) := by
      rw [typeI3dRedMB_def, typeI3dRedMB_def, hdiv, Nat.mul_add]; omega
    have hA' : typeI3dRedMA q (q * l + N) ((q * l + N) / q) = typeI3dRedMA q N (N / q) := by
      rw [typeI3dRedMA_def, typeI3dRedMA_def, hdiv, Nat.mul_add_one q (l + N / q),
        Nat.mul_add q l (N / q), Nat.mul_add_one q (N / q)]; omega
    have hsρ' : ρ'.parts.sort (· ≥ ·) =
        List.replicate (typeI3dRedMB q N (N / q)) (N / q + l + 1) ++
          List.replicate (typeI3dRedMA q N (N / q)) (N / q + l) := by
      have hp1 : ρ'.parts = Multiset.replicate (typeI3dRedMB q N (N / q)) (N / q + l + 1) +
          Multiset.replicate (typeI3dRedMA q N (N / q)) (N / q + l) := by
        rw [show ρ'.parts = _ from typeI3dRedPartition_parts_of_le hq hqle', hB', hA', hdiv,
          show l + N / q + 1 = N / q + l + 1 by omega, show l + N / q = N / q + l by omega]
      rw [hp1, ← Multiset.coe_replicate, ← Multiset.coe_replicate, Multiset.coe_add,
        Multiset.coe_sort]
      exact List.mergeSort_of_pairwise (List.pairwise_append.mpr
        ⟨List.pairwise_replicate.mpr (Or.inr (decide_eq_true le_rfl)),
          List.pairwise_replicate.mpr (Or.inr (decide_eq_true le_rfl)), fun a ha b hb ↦ by
            rw [(List.mem_replicate.mp ha).2, (List.mem_replicate.mp hb).2]
            exact decide_eq_true (Nat.le_succ _)⟩)
    have hsρ : ρ.parts.sort (· ≥ ·) =
        List.replicate (typeI3dRedMB q N (N / q)) (N / q + 1) ++
          List.replicate (typeI3dRedMA q N (N / q)) (N / q) := by
      rw [typeI3dRedPartition_parts_of_le hq hqN.le, ← Multiset.coe_replicate,
        ← Multiset.coe_replicate, Multiset.coe_add, Multiset.coe_sort]
      exact List.mergeSort_of_pairwise (List.pairwise_append.mpr
        ⟨List.pairwise_replicate.mpr (Or.inr (decide_eq_true le_rfl)),
          List.pairwise_replicate.mpr (Or.inr (decide_eq_true le_rfl)), fun a ha b hb ↦ by
            rw [(List.mem_replicate.mp ha).2, (List.mem_replicate.mp hb).2]
            exact decide_eq_true (Nat.le_succ _)⟩)
    have hs1 : ρ'.parts.sort (· ≥ ·) = (ρ.parts.sort (· ≥ ·)).map (· + l) := by
      rw [hsρ', hsρ, List.map_append, List.map_replicate, List.map_replicate,
        show N / q + 1 + l = N / q + l + 1 by omega]
    have htake_map : ∀ (L : List ℕ) (k : ℕ), (L.map (· + l)).take k = (L.take k).map (· + l) :=
      fun L ↦ by
        induction L with
        | nil => intro _; simp
        | cons a s ih =>
          intro k; cases k with
          | zero => simp
          | succ k => simp only [List.map_cons, List.take_succ_cons, ih]
    have hgen : ∀ L : List ℕ, (L.map (· + l)).sum = L.sum + l * L.length := by
      intro L
      induction L with
      | nil => simp
      | cons a s ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
    have hlenρ : (ρ.parts.sort (· ≥ ·)).length = q := by
      rw [Multiset.length_sort, typeI3dRedPartition_parts_of_le hq hqN.le, Multiset.card_add,
        Multiset.card_replicate, Multiset.card_replicate, add_comm, (typeI3dRed_params hq).1]
    have hsum_take : ((ρ'.parts.sort (· ≥ ·)).take i).sum =
        ((ρ.parts.sort (· ≥ ·)).take i).sum + l * min i q := by
      rw [hs1, htake_map, hgen, List.length_take, hlenρ]
    rw [tRhoSigmaGaugeInt_eq_boxes_sub, tRhoSigmaGaugeInt_eq_boxes_sub, boxesUpToCol_addFullCols,
      hsum_take, min_eq_left hiq]; push_cast; ring
  have hdom : σ'.conjugate.Dominates ρ' := by
    rw [← tRhoSigmaGaugeInt_nonneg_Icc_iff_dominates]
    intro i hi1 hi_card
    rcases lt_trichotomy N q with hNq | rfl | hqN
    · rcases eq_or_ne l 0 with rfl | hl0
      · have h0 : q * 0 + N = N := by omega
        have hρ' : ρ'.parts = (TauCeti.Nat.Partition.ones N).parts := by
          have hpart := typeI3dRedPartition_of_le hq (by omega : q * 0 + N ≤ q)
          change (typeI3dRedPartition q (q * 0 + N) hq).parts = _
          rw [hpart, TauCeti.Nat.Partition.ones_parts, h0, TauCeti.Nat.Partition.ones_parts]
        have hcard : ρ'.parts.card ≤ q := by
          rw [hρ', TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate]; exact hNq.le
        rw [(hlt_match hNq).2.2 i hi1 (hi_card.trans hcard)]
        split_ifs <;> positivity
      · have hcard : ρ'.parts.card ≤ q := by
          rw [(hlt_match hNq).1 (Nat.pos_of_ne_zero hl0), Multiset.card_add,
            Multiset.card_replicate, Multiset.card_replicate]
          omega
        rw [(hlt_match hNq).2.2 i hi1 (hi_card.trans hcard)]
        split_ifs <;> positivity
    · have hN1 : N = 1 := (hcop.gcd_eq_one ▸ Nat.gcd_self N).symm
      have hcard : ρ'.parts.card = 1 := by
        rw [show ρ'.parts = _ from typeI3dRedPartition_parts_of_le hq (by rw [hN1]; omega),
          Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate, add_comm,
          (typeI3dRed_params hq).1, hN1]
      have hi_eq : i = ρ'.parts.card := by omega
      rw [hi_eq, tRhoSigmaGaugeInt_of_card_le ρ' σ' le_rfl,
        boxesUpToCol_eq_N σ' (fun y hy ↦ by
          rw [show σ' = addFullCols N l hq (TauCeti.Nat.Partition.ones N) from rfl,
            addFullCols_parts, Multiset.mem_add] at hy
          rcases hy with hy | hy
          · rw [(Multiset.mem_replicate.mp hy).2, hcard]; exact hN1.le
          · rw [TauCeti.Nat.Partition.ones_parts] at hy
            rw [(Multiset.mem_replicate.mp hy).2, hcard]),
        sub_self]
    · have hcard : ρ'.parts.card = q := by
        rw [show ρ'.parts = _ from typeI3dRedPartition_parts_of_le hq (by nlinarith),
          Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate, add_comm,
          (typeI3dRed_params hq).1]
      rw [hgt_match hqN i (hi_card.trans hcard.le)]
      have hconj : (TauCeti.Nat.Partition.ones N).conjugate = Nat.Partition.indiscrete N := by
        rw [← Nat.Partition.sum_sq_conjugate_parts_eq_self_iff, Nat.Partition.conjugate_conjugate,
          TauCeti.Nat.Partition.ones_parts]
        simp
      have hdom0 : (TauCeti.Nat.Partition.ones N).conjugate.Dominates ρ := by
        rw [hconj]; exact Nat.Partition.indiscrete_dominates ρ
      exact (tRhoSigmaGaugeInt_nonneg_iff_dominates ρ _).mpr hdom0 i
  exact ⟨hcop', hfree, hdom, hflav, hlt_match, hgt_match⟩

/-- **Exact 3d reduction match for `eq:iso2full`** (`1 < N < q`, `Nat.Coprime q N`,
L1238--1334): for `σ'' = [(q - 1)^N]` and `ρ'' = typeI3dRedPartition q ((q - 1) * N)`,
1. `typeI3dRedFreeHypers q ((q - 1) * N) = typeI3dRedFreeHypers q N`;
2. `ρ''.parts = [N^{q - N}, (N - 1)^N]`;
3. `σ''.conjugate.Dominates ρ''` (`T_{ρ''}^{σ''}` is good);
4. `tRhoSigmaFlavor σ'' (q - 1) = N` (and `0` for `i ≠ q - 1`);
5. for all `1 ≤ i < q`,
   `tRhoSigmaGaugeInt ρ'' σ'' i = if i ≤ q - N then 0 else i - (q - N)`, together with the
   boundary value `tRhoSigmaGaugeInt ρ'' σ'' q = 0`, matching `q - N` decoupled NS5-branes
   (`i ≤ q - N`) together with the $T(\mathfrak{su}(N))$ gauge ranks `1, ..., N - 1`. -/
theorem typeI3dRed_iso2full_3d_match {q N : ℕ} (hN : 1 < N) (hNq : N < q)
    (hcop : Nat.Coprime q N) :
    let σ'' := rectPartition (q - 1) N (by omega)
    let ρ'' := typeI3dRedPartition q ((q - 1) * N) (by omega)
    typeI3dRedFreeHypers q ((q - 1) * N) = typeI3dRedFreeHypers q N ∧
      ρ''.parts = Multiset.replicate (q - N) N + Multiset.replicate N (N - 1) ∧
      σ''.conjugate.Dominates ρ'' ∧
      tRhoSigmaFlavor σ'' (q - 1) = N ∧ (∀ i, i ≠ q - 1 → tRhoSigmaFlavor σ'' i = 0) ∧
      (∀ i, 1 ≤ i → i < q →
        tRhoSigmaGaugeInt ρ'' σ'' i = if i ≤ q - N then 0 else ((i - (q - N) : ℕ) : ℤ)) ∧
      tRhoSigmaGaugeInt ρ'' σ'' q = 0 := by
  intro σ'' ρ''
  have hq : 0 < q := by omega
  have hN1 : 1 ≤ N := by omega
  have hcop' : Nat.Coprime ((q - 1) * N) q :=
    Nat.Coprime.mul_left (by rw [show q = (q - 1) + 1 by omega]; simp) hcop.symm
  have hdiv : ((q - 1) * N) / q = N - 1 := by
    have hmul : (q - 1) * N = q * (N - 1) + (q - N) := by
      have : (q - 1) * N + N = q * N := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      have : q * (N - 1) + q = q * N := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hN1]
      omega
    rw [hmul, Nat.mul_add_div hq, Nat.div_eq_of_lt (by omega : q - N < q), add_zero]
  have hB : typeI3dRedMB q ((q - 1) * N) (((q - 1) * N) / q) = q - N := by
    rw [hdiv, typeI3dRedMB_def]
    have : (q - 1) * N + N = q * N := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    have : q * (N - 1) + q = q * N := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hN1]
    omega
  have hA : typeI3dRedMA q ((q - 1) * N) (((q - 1) * N) / q) = N := by
    rw [hdiv, typeI3dRedMA_def, Nat.sub_add_cancel hN1]
    have : (q - 1) * N + N = q * N := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hlt_q : q < (q - 1) * N := calc
    q < (q - 1) * 2 := by omega
    _ ≤ (q - 1) * N := Nat.mul_le_mul_left _ hN
  have hle : q ≤ (q - 1) * N := hlt_q.le
  have hpts : ρ''.parts = Multiset.replicate (q - N) N + Multiset.replicate N (N - 1) := by
    rw [show ρ''.parts = _ from typeI3dRedPartition_parts_of_le hq hle, hB, hA, hdiv,
      Nat.sub_add_cancel hN1]
  have hfree : typeI3dRedFreeHypers q ((q - 1) * N) = typeI3dRedFreeHypers q N := by
    rw [typeI3dRedFreeHypers_def, typeI3dRedFreeHypers_def,
      show Nat.gcd N q = 1 from hcop.symm.gcd_eq_one,
      show Nat.gcd ((q - 1) * N) q = 1 from hcop'.gcd_eq_one]
    dsimp only
    simp only [Nat.div_one, one_mul, typeI3dRedX_def,
      ite_eq_right hlt_q.not_ge, ite_eq_left hNq.le, hB, hA]
    rw [mul_comm (q - N - 1) (N - 1)]
  have hflav1 : tRhoSigmaFlavor σ'' (q - 1) = N := by
    rw [tRhoSigmaFlavor_def, rectPartition_parts, Multiset.count_replicate, ite_eq_left rfl]
  have hflav0 : ∀ i, i ≠ q - 1 → tRhoSigmaFlavor σ'' i = 0 := fun i hi ↦ by
    rw [tRhoSigmaFlavor_def, rectPartition_parts, Multiset.count_replicate, ite_eq_right hi.symm]
  have hsort : ρ''.parts.sort (· ≥ ·) =
      List.replicate (q - N) N ++ List.replicate N (N - 1) := by
    rw [hpts, ← Multiset.coe_replicate, ← Multiset.coe_replicate, Multiset.coe_add,
      Multiset.coe_sort]
    exact List.mergeSort_of_pairwise (List.pairwise_append.mpr
      ⟨List.pairwise_replicate.mpr (Or.inr (decide_eq_true le_rfl)),
        List.pairwise_replicate.mpr (Or.inr (decide_eq_true le_rfl)), fun a ha b hb ↦ by
          rw [(List.mem_replicate.mp ha).2, (List.mem_replicate.mp hb).2]
          exact decide_eq_true (Nat.sub_le N 1)⟩)
  have hgauge : ∀ i, 1 ≤ i → i < q →
      tRhoSigmaGaugeInt ρ'' σ'' i = if i ≤ q - N then 0 else ((i - (q - N) : ℕ) : ℤ) := by
    intro i _ hiq
    rw [tRhoSigmaGaugeInt_eq_boxes_sub, boxesUpToCol_def, rectPartition_parts,
      Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, hsort]
    by_cases hle' : i ≤ q - N
    · rw [ite_eq_left hle', min_eq_left (by omega : i ≤ q - 1),
        List.take_append_of_le_length (by simp; omega), List.take_replicate,
        min_eq_left hle', List.sum_replicate, smul_eq_mul, mul_comm N i, sub_self]
    · rw [ite_eq_right hle', List.take_append, List.take_of_length_le (by simp; omega),
        List.length_replicate, List.take_replicate, min_eq_left (by omega : i - (q - N) ≤ N),
        List.sum_append, List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul,
        min_eq_left (by omega : i ≤ q - 1)]
      have hsum : (q - N) * N + (i - (q - N)) * (N - 1) + (i - (q - N)) = i * N := by
        have h1 : (i - (q - N)) * (N - 1) + (i - (q - N)) = (i - (q - N)) * N := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hN1]
        rw [add_assoc, h1, ← Nat.add_mul, Nat.add_sub_of_le (by omega : q - N ≤ i)]
      have hlt_mul : (q - N) * N + (i - (q - N)) * (N - 1) ≤ i * N := by omega
      rw [mul_comm N i, ← Nat.cast_sub hlt_mul]; exact congrArg Nat.cast (by omega)
  have hgauge_q : tRhoSigmaGaugeInt ρ'' σ'' q = 0 := by
    rw [tRhoSigmaGaugeInt_eq_boxes_sub, boxesUpToCol_def, rectPartition_parts,
      Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, hsort,
      min_eq_right (by omega : q - 1 ≤ q),
      List.take_of_length_le (by simp; omega), List.sum_append, List.sum_replicate,
      List.sum_replicate, smul_eq_mul, smul_eq_mul]
    have hsum : (q - N) * N + N * (N - 1) = (q - 1) * N := by
      zify [hNq.le, hN1, show 1 ≤ q by omega]; ring
    rw [hsum, mul_comm N (q - 1), sub_self]
  have hdom : σ''.conjugate.Dominates ρ'' := by
    rw [← tRhoSigmaGaugeInt_nonneg_Icc_iff_dominates]
    intro i hi1 hi_card
    have hcard : ρ''.parts.card = q := by
      rw [hpts, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate]; omega
    rw [hcard] at hi_card
    rcases eq_or_lt_of_le hi_card with rfl | hi_lt
    · rw [hgauge_q]
    · rw [hgauge i hi1 hi_lt]; split_ifs <;> positivity
  exact ⟨hfree, hpts, hdom, hflav1, hflav0, hgauge, hgauge_q⟩

end SpecializationsAnd3dMatch

/-! ### 4. Recoveries from `eq:typeIwEMD` (Sections 3.3.3 & 3.4, `L2225--2335`) -/

section RecoveriesFromGauging

private theorem trivial_sl1_invariants (q : ℕ) (hq : 1 ≤ q) :
    coulombSpectrum q 1 1 (TauCeti.Nat.Partition.ones 1) = 0 ∧
      cCentralChargeIR q 1 1 (TauCeti.Nat.Partition.ones 1) = 0 ∧
      aCentralChargeIR q 1 1 (TauCeti.Nat.Partition.ones 1) = 0 := by
  have hcb : coulombSpectrum q 1 1 (TauCeti.Nat.Partition.ones 1) = 0 := by
    rw [coulombSpectrum_def, Multiset.coe_eq_zero, List.map_eq_nil_iff,
      List.eq_nil_iff_forall_not_mem]
    rintro ⟨i, k⟩ hmem; rw [mem_coulombPairs] at hmem; omega
  have hst : 2 * aCentralChargeIR q 1 1 (TauCeti.Nat.Partition.ones 1) -
      cCentralChargeIR q 1 1 (TauCeti.Nat.Partition.ones 1) = 0 := by
    rw [two_mul_aIR_sub_cIR, hcb, shapereTachikawa_zero]
  have hbound : ∀ y ∈ (TauCeti.Nat.Partition.ones 1).parts, y ≤ 1 := fun y hy ↦ by
    rw [TauCeti.Nat.Partition.ones_parts] at hy; rw [(Multiset.mem_replicate.mp hy).2]
  have hsq : ((TauCeti.Nat.Partition.ones 1).conjugate.parts.map (· ^ 2)).sum = 1 := by
    rw [(TauCeti.Nat.Partition.ones 1).sum_map_conjugate_parts (· ^ 2) (by norm_num) hbound,
      Finset.range_one, Finset.sum_singleton, Nat.Partition.filter_pos_parts,
      TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate]
    norm_num
  have hca := c_sub_a_IR_typeI hq le_rfl (TauCeti.Nat.Partition.ones 1)
  rw [Nat.gcd_one_right, hsq] at hca
  have hca0 : cCentralChargeIR q 1 1 (TauCeti.Nat.Partition.ones 1) -
      aCentralChargeIR q 1 1 (TauCeti.Nat.Partition.ones 1) = 0 := by
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : 48 * (cCentralChargeIR q 1 1 (TauCeti.Nat.Partition.ones 1) -
        aCentralChargeIR q 1 1 (TauCeti.Nat.Partition.ones 1)) * (q : ℚ) = 0 := by
      rw [hca]; ring
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hq0)).resolve_left (by norm_num)
  exact ⟨hcb, by linarith, by linarith⟩

/-- **Coprime recovery of `eq:iso2` from `eq:Ytilde` / `eq:typeIwEMD`** (`L2225--2231`):
when `gcd p N = 1` and all parts of `Y` are `< p`, `rGauge = 0`, `yTildeZeroCount = 0`,
`yTildeNegParts = 0`, `gaugingBotSize = 0`, and `gaugingTopPartition` coincides with
`complementPartition p Y hY`. -/
theorem gauging_coprime_recovers_complement {p N : ℕ} (hcop : Nat.Coprime p N)
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y < p) :
    rGauge p N Y = 0 ∧ yTildeZeroCount (p / Nat.gcd p N) Y = 0 ∧
      yTildeNegParts (p / Nat.gcd p N) Y = 0 ∧ gaugingBotSize p N = 0 ∧
      gaugingTopSize p N Y = p * Y.parts.card - N ∧
      (gaugingTopPartition p N Y fun y hy ↦ (hY y hy).le).parts =
        (complementPartition p Y hY).parts := by
  have hgcd : Nat.gcd p N = 1 := hcop.gcd_eq_one
  have hbox : boxesUpToCol Y p = N := boxesUpToCol_eq_N Y fun y hy ↦ (hY y hy).le
  have hr : rGauge p N Y = 0 := by
    rw [rGauge_def, hgcd, Nat.div_one, Nat.div_one, hbox, Nat.sub_self]
  have hN0 : yTildeZeroCount (p / Nat.gcd p N) Y = 0 := by
    rw [yTildeZeroCount_def, hgcd, Nat.div_one]
    exact Multiset.count_eq_zero.mpr fun hm ↦ (hY p hm).ne rfl
  have hneg : yTildeNegParts (p / Nat.gcd p N) Y = 0 := by
    rw [yTildeNegParts_def, hgcd, Nat.div_one,
      Multiset.filter_eq_nil.mpr fun a ha ↦ by have := hY a ha; omega, Multiset.map_zero]
  have hbot : gaugingBotSize p N = 0 := by rw [gaugingBotSize_def, hgcd, Nat.div_one, Nat.sub_self]
  have htop : gaugingTopSize p N Y = p * Y.parts.card - N := by
    rw [gaugingTopSize_def, hgcd, Nat.div_one, Nat.div_one]
  refine ⟨hr, hN0, hneg, hbot, htop, ?_⟩
  rw [gaugingTopPartition_parts, hr, Multiset.replicate_zero, add_zero, yTildePosParts_def, hgcd,
    Nat.div_one, Multiset.filter_eq_self.mpr fun a ha ↦ hY a ha, complementPartition_parts]

/-- **Recovery of `eq:TypeISU2Equiv` (top)** (`eq:TypeISU2Equiv`, L1347, L2244): for all `κ ≥ 1`,
$D_{2\kappa+2}(\mathfrak{sl}_2, [1^2]) \cong D_{\kappa+1}(\mathfrak{sl}_{2\kappa+1}, [\kappa^2, 1])
\cong D_{\kappa+1}(\mathfrak{sl}_{\kappa+2}, [\kappa, 1^2])$ via trivial $\mathfrak{su}(1)$
gauging (`rGauge = 1`). -/
theorem typeISU2_ones_equiv {κ : ℕ} (hκ : 1 ≤ κ) :
    let Y1 := TauCeti.Nat.Partition.ones 2
    let hY1 : ∀ y ∈ Y1.parts, y ≤ 2 * κ + 2 := fun y hy ↦ by
      rw [TauCeti.Nat.Partition.ones_parts] at hy; rw [Multiset.eq_of_mem_replicate hy]; omega
    let Ytop := gaugingTopPartition (2 * κ + 2) 2 Y1 hY1
    let Yhook := hookPartition κ 2 (by omega)
    let hNtop_eq : gaugingTopSize (2 * κ + 2) 2 Y1 = 2 * κ + 1 := by
      have hgcd : Nat.gcd (2 * κ + 2) 2 = 2 :=
        Nat.dvd_antisymm (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd ⟨κ + 1, by ring⟩ dvd_rfl)
      rw [gaugingTopSize_def, hgcd, show (2 * κ + 2) / 2 = κ + 1 by omega,
        TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate]; omega
    rGauge (2 * κ + 2) 2 Y1 = 1 ∧ gaugingTopSize (2 * κ + 2) 2 Y1 = 2 * κ + 1 ∧
      Ytop.parts = ({κ, κ, 1} : Multiset ℕ) ∧
      coulombSpectrum (2 * κ + 2) 2 2 Y1 =
        coulombSpectrum (κ + 1) (2 * κ + 1) (2 * κ + 1) (hNtop_eq ▸ Ytop) ∧
      coulombSpectrum (2 * κ + 2) 2 2 Y1 = coulombSpectrum (κ + 1) (κ + 2) (κ + 2) Yhook ∧
      cCentralChargeIR (2 * κ + 2) 2 2 Y1 = cCentralChargeIR (κ + 1) (κ + 2) (κ + 2) Yhook ∧
      aCentralChargeIR (2 * κ + 2) 2 2 Y1 = aCentralChargeIR (κ + 1) (κ + 2) (κ + 2) Yhook := by
  intro Y1 hY1 Ytop Yhook hNtop_eq
  have hgcd : Nat.gcd (2 * κ + 2) 2 = 2 :=
    Nat.dvd_antisymm (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd ⟨κ + 1, by ring⟩ dvd_rfl)
  have hq : (2 * κ + 2) / Nat.gcd (2 * κ + 2) 2 = κ + 1 := by rw [hgcd]; omega
  have hn : 2 / Nat.gcd (2 * κ + 2) 2 = 1 := by rw [hgcd]
  have hcard : Y1.parts.card = 2 := by simp [Y1, TauCeti.Nat.Partition.ones_parts]
  have hr : rGauge (2 * κ + 2) 2 Y1 = 1 := by
    rw [rGauge_def, hq, hn, boxesUpToCol_ones]; simp
  have hNtop : gaugingTopSize (2 * κ + 2) 2 Y1 = 2 * κ + 1 := hNtop_eq
  have hNbot : gaugingBotSize (2 * κ + 2) 2 = 1 := by rw [gaugingBotSize_def, hn]
  have hYtop_parts : Ytop.parts = ({κ, κ, 1} : Multiset ℕ) := by
    rw [gaugingTopPartition_parts, yTildePosParts_def, hq, hr, TauCeti.Nat.Partition.ones_parts]
    have hfilt : (Multiset.replicate 2 1).filter (· < κ + 1) = Multiset.replicate 2 1 :=
      Multiset.filter_eq_self.mpr fun a ha ↦ by rw [Multiset.eq_of_mem_replicate ha]; omega
    rw [hfilt, Multiset.map_replicate, show κ + 1 - 1 = κ by omega]
    change ({κ, κ} : Multiset ℕ) + {1} = {κ, κ, 1}; simp
  have hbot_parts : (gaugingBotPartition (2 * κ + 2) 2 Y1 hY1).parts =
      (TauCeti.Nat.Partition.ones 1).parts := by
    rw [gaugingBotPartition_parts, yTildeNegParts_def, hq, hr, TauCeti.Nat.Partition.ones_parts,
      TauCeti.Nat.Partition.ones_parts, Multiset.filter_eq_nil.mpr fun a ha ↦ by
        rw [Multiset.eq_of_mem_replicate ha]; omega, Multiset.map_zero, zero_add]
  have hN0 : yTildeZeroCount (κ + 1) Y1 = 0 := by
    rw [yTildeZeroCount_def, TauCeti.Nat.Partition.ones_parts, Multiset.count_replicate]
    split_ifs <;> omega
  have hcb := gauging_coulombSpectrum_eq (p := 2 * κ + 2) (N := 2) (by omega) (by omega) Y1 hY1
  have hc := gauging_cCentralCharge_eq (p := 2 * κ + 2) (N := 2) (by omega) (by omega) (by omega)
    Y1 hY1 (by omega)
  have ha := gauging_aCentralCharge_eq (p := 2 * κ + 2) (N := 2) (by omega) (by omega) (by omega)
    Y1 hY1 (by omega)
  obtain ⟨hcb1, hc1, ha1⟩ := trivial_sl1_invariants (κ + 1) (by omega)
  have hcastBot : ∀ {M : ℕ} (hM : M = 1) (P : Nat.Partition M), P.parts =
      (TauCeti.Nat.Partition.ones 1).parts →
      coulombSpectrum (κ + 1) M M P = 0 ∧ cCentralChargeIR (κ + 1) M M P = 0 ∧
      aCentralChargeIR (κ + 1) M M P = 0 := by
    rintro _ rfl P hp'; obtain rfl := Nat.Partition.ext hp'; exact ⟨hcb1, hc1, ha1⟩
  obtain ⟨hcbB, hcB, haB⟩ := hcastBot hNbot _ hbot_parts
  have hqbot : (Nat.gcd (2 * κ + 2) 2 - 1) * ((2 * κ + 2) / Nat.gcd (2 * κ + 2) 2) = κ + 1 := by
    rw [hq, hgcd]; omega
  rw [hqbot, hq, hr, hcbB, show vectorMultipletCB 1 = 0 by simp [vectorMultipletCB_def],
    add_zero, add_zero] at hcb
  rw [hqbot, hq, hr, hN0, hcB, show cVector 1 = 0 by simp [cVector_def],
    show cFundHyper 0 1 = 0 by simp [cFundHyper_def], add_zero, add_zero, add_zero] at hc
  rw [hqbot, hq, hr, hN0, haB, show aVector 1 = 0 by simp [aVector_def],
    show aFundHyper 0 1 = 0 by simp [aFundHyper_def], add_zero, add_zero, add_zero] at ha
  have hhook_lt : ∀ y ∈ Yhook.parts, y < κ + 1 := fun y hy ↦ by
    rw [hookPartition_parts, Multiset.mem_cons] at hy
    rcases hy with rfl | h
    · omega
    · rw [(Multiset.mem_replicate.mp h).2]; omega
  have hcomp_size : (κ + 1) * Yhook.parts.card - (κ + 2) = 2 * κ + 1 := by
    rw [hookPartition_parts, Multiset.card_cons, Multiset.card_replicate]
    omega
  have hcomp_parts :
      (complementPartition (κ + 1) Yhook hhook_lt).parts = ({κ, κ, 1} : Multiset ℕ) := by
    rw [complementPartition_parts, hookPartition_parts, Multiset.map_cons,
      Multiset.map_replicate, show κ + 1 - κ = 1 by omega, show κ + 1 - 1 = κ by omega]
    simp only [Multiset.insert_eq_cons, Multiset.replicate_succ, Multiset.replicate_zero,
      Multiset.cons_zero]
    rw [Multiset.cons_swap 1 κ]; congr 1; exact Multiset.cons_swap 1 κ 0
  have hcastS : ∀ {M₁ M₂ : ℕ} (hM : M₁ = M₂) (P₁ : Nat.Partition M₁),
      coulombSpectrum (κ + 1) M₁ M₁ P₁ = coulombSpectrum (κ + 1) M₂ M₂ (hM ▸ P₁) := by
    rintro M₁ _ rfl P₁; rfl
  obtain ⟨hcbT, hcT, haT, _⟩ := inv_of_parts (hNtop.trans hcomp_size.symm) Ytop
    (complementPartition (κ + 1) Yhook hhook_lt) (hYtop_parts.trans hcomp_parts.symm)
  exact ⟨hr, hNtop, hYtop_parts, hcb.trans (hcastS hNtop_eq Ytop),
    hcb.trans (hcbT.trans (coulombSpectrum_complementPartition (by omega) Yhook hhook_lt).symm),
    hc.trans (hcT.trans (cCentralChargeIR_complementPartition (by omega) (by omega) Yhook
      hhook_lt).symm),
    ha.trans (haT.trans (aCentralChargeIR_complementPartition (by omega) (by omega) Yhook
      hhook_lt).symm)⟩

/-- **Recovery of `eq:TypeISU2Equiv` (bottom)** (`eq:TypeISU2Equiv`, L1348, L2260): for all `κ ≥ 2`,
$D_{2\kappa+2}(\mathfrak{sl}_2, [2]) \cong D_{\kappa+1}(\mathfrak{sl}_\kappa, [\kappa - 1, 1])
\cong D_{\kappa+1}(\mathfrak{sl}_{\kappa+2}, [\kappa, 2])$. -/
theorem typeISU2_indiscrete_equiv {κ : ℕ} (hκ : 2 ≤ κ) :
    let Y1 := Nat.Partition.indiscrete 2
    let hY1 : ∀ y ∈ Y1.parts, y ≤ 2 * κ + 2 := fun y hy ↦ by
      rw [Nat.Partition.indiscrete_parts (by omega), Multiset.mem_singleton] at hy; omega
    let Ytop := gaugingTopPartition (2 * κ + 2) 2 Y1 hY1
    let Ytwo := twoRowPartition κ hκ
    rGauge (2 * κ + 2) 2 Y1 = 1 ∧ gaugingTopSize (2 * κ + 2) 2 Y1 = κ ∧
      Ytop.parts = ({κ - 1, 1} : Multiset ℕ) ∧
      coulombSpectrum (2 * κ + 2) 2 2 Y1 = coulombSpectrum (κ + 1) (κ + 2) (κ + 2) Ytwo ∧
      cCentralChargeIR (2 * κ + 2) 2 2 Y1 = cCentralChargeIR (κ + 1) (κ + 2) (κ + 2) Ytwo ∧
      aCentralChargeIR (2 * κ + 2) 2 2 Y1 = aCentralChargeIR (κ + 1) (κ + 2) (κ + 2) Ytwo := by
  intro Y1 hY1 Ytop Ytwo
  have hgcd : Nat.gcd (2 * κ + 2) 2 = 2 :=
    Nat.dvd_antisymm (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd ⟨κ + 1, by ring⟩ dvd_rfl)
  have hq : (2 * κ + 2) / Nat.gcd (2 * κ + 2) 2 = κ + 1 := by rw [hgcd]; omega
  have hn : 2 / Nat.gcd (2 * κ + 2) 2 = 1 := by rw [hgcd]
  have hparts1 : Y1.parts = {2} := Nat.Partition.indiscrete_parts (by omega)
  have hr : rGauge (2 * κ + 2) 2 Y1 = 1 := by
    rw [rGauge_def, hq, hn, show Y1 = Nat.Partition.indiscrete 2 from rfl,
      boxesUpToCol_indiscrete]; omega
  have hNtop : gaugingTopSize (2 * κ + 2) 2 Y1 = κ := by
    rw [gaugingTopSize_def, hq, hn, hparts1, Multiset.card_singleton]; omega
  have hNbot : gaugingBotSize (2 * κ + 2) 2 = 1 := by rw [gaugingBotSize_def, hn]
  have hYtop_parts : Ytop.parts = ({κ - 1, 1} : Multiset ℕ) := by
    rw [gaugingTopPartition_parts, yTildePosParts_def, hq, hr, hparts1,
      Multiset.filter_eq_self.mpr fun a ha ↦ by rw [Multiset.mem_singleton.mp ha]; omega,
      Multiset.map_singleton, show κ + 1 - 2 = κ - 1 by omega]
    rw [Multiset.replicate_one, Multiset.singleton_add]
    simp [Multiset.insert_eq_cons]
  have hbot_parts : (gaugingBotPartition (2 * κ + 2) 2 Y1 hY1).parts =
      (TauCeti.Nat.Partition.ones 1).parts := by
    rw [gaugingBotPartition_parts, yTildeNegParts_def, hq, hr, hparts1,
      TauCeti.Nat.Partition.ones_parts, Multiset.filter_eq_nil.mpr fun a ha ↦ by
        rw [Multiset.mem_singleton.mp ha]; omega, Multiset.map_zero, zero_add]
  have hN0 : yTildeZeroCount (κ + 1) Y1 = 0 := by
    rw [yTildeZeroCount_def, hparts1, Multiset.count_singleton]
    split_ifs <;> omega
  have hcb := gauging_coulombSpectrum_eq (p := 2 * κ + 2) (N := 2) (by omega) (by omega) Y1 hY1
  have hc := gauging_cCentralCharge_eq (p := 2 * κ + 2) (N := 2) (by omega) (by omega) (by omega)
    Y1 hY1 (by omega)
  have ha := gauging_aCentralCharge_eq (p := 2 * κ + 2) (N := 2) (by omega) (by omega) (by omega)
    Y1 hY1 (by omega)
  obtain ⟨hcb1, hc1, ha1⟩ := trivial_sl1_invariants (κ + 1) (by omega)
  have hcastBot : ∀ {M : ℕ} (hM : M = 1) (P : Nat.Partition M), P.parts =
      (TauCeti.Nat.Partition.ones 1).parts →
      coulombSpectrum (κ + 1) M M P = 0 ∧ cCentralChargeIR (κ + 1) M M P = 0 ∧
      aCentralChargeIR (κ + 1) M M P = 0 := by
    rintro _ rfl P hp'; obtain rfl := Nat.Partition.ext hp'; exact ⟨hcb1, hc1, ha1⟩
  obtain ⟨hcbB, hcB, haB⟩ := hcastBot hNbot _ hbot_parts
  have hqbot : (Nat.gcd (2 * κ + 2) 2 - 1) * ((2 * κ + 2) / Nat.gcd (2 * κ + 2) 2) = κ + 1 := by
    rw [hq, hgcd]; omega
  rw [hqbot, hq, hr, hcbB, show vectorMultipletCB 1 = 0 by simp [vectorMultipletCB_def],
    add_zero, add_zero] at hcb
  rw [hqbot, hq, hr, hN0, hcB, show cVector 1 = 0 by simp [cVector_def],
    show cFundHyper 0 1 = 0 by simp [cFundHyper_def], add_zero, add_zero, add_zero] at hc
  rw [hqbot, hq, hr, hN0, haB, show aVector 1 = 0 by simp [aVector_def],
    show aFundHyper 0 1 = 0 by simp [aFundHyper_def], add_zero, add_zero, add_zero] at ha
  have htwo_lt : ∀ y ∈ Ytwo.parts, y < κ + 1 := fun y hy ↦ by
    rw [twoRowPartition_parts] at hy
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy; omega
  have hcomp_size : (κ + 1) * Ytwo.parts.card - (κ + 2) = κ := by
    rw [twoRowPartition_parts]
    simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton]; omega
  have hcomp_parts :
      (complementPartition (κ + 1) Ytwo htwo_lt).parts = ({κ - 1, 1} : Multiset ℕ) := by
    rw [complementPartition_parts, twoRowPartition_parts, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton, show κ + 1 - κ = 1 by omega,
      show κ + 1 - 2 = κ - 1 by omega]
    exact Multiset.pair_comm 1 (κ - 1)
  obtain ⟨hcbT, hcT, haT, _⟩ := inv_of_parts (hNtop.trans hcomp_size.symm) Ytop
    (complementPartition (κ + 1) Ytwo htwo_lt) (hYtop_parts.trans hcomp_parts.symm)
  exact ⟨hr, hNtop, hYtop_parts,
    hcb.trans (hcbT.trans (coulombSpectrum_complementPartition (by omega) Ytwo htwo_lt).symm),
    hc.trans (hcT.trans (cCentralChargeIR_complementPartition (by omega) (by omega) Ytwo
      htwo_lt).symm),
    ha.trans (haT.trans (aCentralChargeIR_complementPartition (by omega) (by omega) Ytwo
      htwo_lt).symm)⟩

/-- **Non-coprime column-addition gauging invariance** (`eq:isopl`, L2294--2306): adding `l`
columns of height `p` preserves `rGauge`, `yTildeZeroCount`, `gaugingTopSize`, and
`gaugingTopPartition`, while adding `l` columns of height `(m - 1) * q` to `gaugingBotPartition`. -/
theorem gauging_addFullCols {p N : ℕ} (hp : 0 < p) (hm : 2 ≤ Nat.gcd p N)
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p) (l : ℕ) :
    let Y' := addFullCols p l hp Y
    let hY' : ∀ y ∈ Y'.parts, y ≤ p := addFullCols_le p l hp Y hY
    Nat.gcd p (p * l + N) = Nat.gcd p N ∧ rGauge p (p * l + N) Y' = rGauge p N Y ∧
      yTildeZeroCount (p / Nat.gcd p (p * l + N)) Y' = yTildeZeroCount (p / Nat.gcd p N) Y ∧
      gaugingTopSize p (p * l + N) Y' = gaugingTopSize p N Y ∧
      (gaugingTopPartition p (p * l + N) Y' hY').parts = (gaugingTopPartition p N Y hY).parts ∧
      (gaugingBotPartition p (p * l + N) Y' hY').parts =
        (addFullCols ((Nat.gcd p N - 1) * (p / Nat.gcd p N)) l
          (Nat.mul_pos (by omega) (div_gcd_pos_left hp N))
          (gaugingBotPartition p N Y hY)).parts := by
  intro Y' hY'
  have hgcd : Nat.gcd p (p * l + N) = Nat.gcd p N := by rw [Nat.gcd_mul_left_add_right]
  have hmpos : 0 < Nat.gcd p N := by omega
  have hq := div_gcd_pos_left hp N
  have hqp : p / Nat.gcd p N < p := by
    have := Nat.mul_lt_mul_of_pos_right (by omega : 1 < Nat.gcd p N) hq
    rwa [one_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_left p N)] at this
  have hdivN : (p * l + N) / Nat.gcd p N = (p / Nat.gcd p N) * l + N / Nat.gcd p N := by
    rw [show p * l = Nat.gcd p N * ((p / Nat.gcd p N) * l) by
      rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left p N)],
      Nat.mul_add_div hmpos]
  have hbox : boxesUpToCol Y' (p / Nat.gcd p N) =
      (p / Nat.gcd p N) * l + boxesUpToCol Y (p / Nat.gcd p N) := by
    rw [boxesUpToCol_addFullCols, min_eq_left hqp.le, mul_comm]
  have hr : rGauge p (p * l + N) Y' = rGauge p N Y := by
    rw [rGauge_def, rGauge_def, hgcd, hdivN, hbox]; omega
  have hN0 : yTildeZeroCount (p / Nat.gcd p (p * l + N)) Y' =
      yTildeZeroCount (p / Nat.gcd p N) Y := by
    rw [yTildeZeroCount_def, yTildeZeroCount_def, hgcd, addFullCols_count_ne p l hp Y hqp.ne]
  have htop_size : gaugingTopSize p (p * l + N) Y' = gaugingTopSize p N Y := by
    rw [gaugingTopSize_def, gaugingTopSize_def, hgcd, hdivN, addFullCols_card, mul_add]; omega
  have hrep_lt : (Multiset.replicate l p).filter (· < p / Nat.gcd p N) = 0 :=
    Multiset.filter_eq_nil.mpr fun x hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; omega
  have hrep_gt : (Multiset.replicate l p).filter (p / Nat.gcd p N < ·) = Multiset.replicate l p :=
    Multiset.filter_eq_self.mpr fun x hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; exact hqp
  have hpsub : p - p / Nat.gcd p N = (Nat.gcd p N - 1) * (p / Nat.gcd p N) := by
    have : (Nat.gcd p N - 1) * (p / Nat.gcd p N) + p / Nat.gcd p N = p := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hmpos, Nat.mul_div_cancel' (Nat.gcd_dvd_left p N)]
    omega
  refine ⟨hgcd, hr, hN0, htop_size, ?_, ?_⟩
  · rw [gaugingTopPartition_parts, gaugingTopPartition_parts, yTildePosParts_def,
      yTildePosParts_def, hgcd, hr, addFullCols_parts, Multiset.filter_add, hrep_lt, zero_add]
  · rw [gaugingBotPartition_parts, addFullCols_parts, gaugingBotPartition_parts, yTildeNegParts_def,
      yTildeNegParts_def, hgcd, hr, addFullCols_parts, Multiset.filter_add, hrep_gt,
      Multiset.map_add, Multiset.map_replicate, hpsub, add_assoc]

/-- Iterated step invariance (`L2302--2308`): at any step `k ≤ m - 1`, adding `l` columns of
height `p` produces `l` extra columns of height `(m - k) * q` on the `k`-th bottom partition,
reconciling the terminal coprime `eq:isoql` equivalence (`k = m - 1`). -/
theorem iterGaugingBotParts_addFullCols {p N k l : ℕ} (hp : 0 < p) (hm : 1 ≤ Nat.gcd p N)
    (hk : k ≤ Nat.gcd p N - 1) (Y : Nat.Partition N) :
    iterGaugingBotParts p (p * l + N) (addFullCols p l hp Y) k =
      Multiset.replicate l ((Nat.gcd p N - k) * (p / Nat.gcd p N)) +
        iterGaugingBotParts p N Y k := by
  have hgcd : Nat.gcd p (p * l + N) = Nat.gcd p N := by rw [Nat.gcd_mul_left_add_right]
  have hq := div_gcd_pos_left hp N
  have hp_eq : Nat.gcd p N * (p / Nat.gcd p N) = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p N)
  have hN_eq : Nat.gcd p N * (N / Nat.gcd p N) = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right p N)
  have hkqp : k * (p / Nat.gcd p N) < p := by
    have : (k + 1) * (p / Nat.gcd p N) ≤ Nat.gcd p N * (p / Nat.gcd p N) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_one_mul] at this; omega
  have hdivN : (p * l + N) / Nat.gcd p N = l * (p / Nat.gcd p N) + N / Nat.gcd p N := by
    have hpl : p * l = Nat.gcd p N * (l * (p / Nat.gcd p N)) := by
      calc p * l = (Nat.gcd p N * (p / Nat.gcd p N)) * l := by rw [hp_eq]
        _ = Nat.gcd p N * (l * (p / Nat.gcd p N)) := by ring
    rw [hpl, Nat.mul_add_div hm]
  have hsub_eq : p - k * (p / Nat.gcd p N) = (Nat.gcd p N - k) * (p / Nat.gcd p N) := by
    rw [Nat.sub_mul, hp_eq]
  rw [iterGaugingBotParts_def, iterGaugingBotParts_def, hgcd, addFullCols_parts,
    Multiset.filter_add,
    Multiset.filter_eq_self.mpr (fun x hx ↦ by rw [(Multiset.mem_replicate.mp hx).2]; exact hkqp),
    Multiset.map_add, Multiset.map_replicate, hsub_eq, boxesUpToCol_addFullCols,
    min_eq_left hkqp.le, hdivN, show k * (l * (p / Nat.gcd p N) + N / Nat.gcd p N) =
      l * (k * (p / Nat.gcd p N)) + k * (N / Nat.gcd p N) by ring, add_assoc]
  exact congrArg (Multiset.replicate l ((Nat.gcd p N - k) * (p / Nat.gcd p N)) + ·)
    (congrArg (_ + ·) (congrArg (Multiset.replicate · 1) (Nat.add_sub_add_left _ _ _)))

/-- **Non-coprime box-complementation gauging equivalence** (`eq:isoconj` at `m = 2`, L2325--2331):
for `1 < q`, `0 < N`, `gcd(2q, N) = 2`, both $D_{2q}(\mathfrak{sl}_N, [1^N])$ and
$D_{2q}(\mathfrak{sl}_{(2q-1)N}, [(2q-1)^N])$ decompose into the same coprime factors
$D_q(\mathfrak{sl}_{qN - N/2}, [(q-1)^N, 1^{N/2}])$ and $D_q(\mathfrak{sl}_{N/2}, [1^{N/2}])$
with swapped top/bottom roles under $\mathfrak{su}(N/2)$ gauging, hence share CB spectrum and
$(c, a)$. -/
theorem gauging_m2_ones_vs_complement {q N : ℕ} (hq : 1 < q) (hN : 0 < N)
    (hm : Nat.gcd (2 * q) N = 2) :
    let Y1 := TauCeti.Nat.Partition.ones N
    let Y2 := rectPartition (2 * q - 1) N (by omega)
    let hY1 : ∀ y ∈ Y1.parts, y ≤ 2 * q := fun y hy ↦ by
      rw [TauCeti.Nat.Partition.ones_parts] at hy; rw [Multiset.eq_of_mem_replicate hy]; omega
    let hY2 : ∀ y ∈ Y2.parts, y ≤ 2 * q := fun y hy ↦ by
      rw [rectPartition_parts] at hy; rw [Multiset.eq_of_mem_replicate hy]; omega
    Nat.gcd (2 * q) ((2 * q - 1) * N) = 2 ∧
      rGauge (2 * q) N Y1 = N / 2 ∧ rGauge (2 * q) ((2 * q - 1) * N) Y2 = N / 2 ∧
      (gaugingTopPartition (2 * q) N Y1 hY1).parts =
        (gaugingBotPartition (2 * q) ((2 * q - 1) * N) Y2 hY2).parts ∧
      (gaugingBotPartition (2 * q) N Y1 hY1).parts =
        (gaugingTopPartition (2 * q) ((2 * q - 1) * N) Y2 hY2).parts ∧
      coulombSpectrum (2 * q) N N Y1 =
        coulombSpectrum (2 * q) ((2 * q - 1) * N) ((2 * q - 1) * N) Y2 ∧
      cCentralChargeIR (2 * q) N N Y1 =
        cCentralChargeIR (2 * q) ((2 * q - 1) * N) ((2 * q - 1) * N) Y2 ∧
      aCentralChargeIR (2 * q) N N Y1 =
        aCentralChargeIR (2 * q) ((2 * q - 1) * N) ((2 * q - 1) * N) Y2 := by
  intro Y1 Y2 hY1 hY2
  have h2N : 2 ∣ N := hm ▸ Nat.gcd_dvd_right (2 * q) N
  have hN2 : 2 * (N / 2) = N := Nat.mul_div_cancel' h2N
  have hN2_pos : 1 ≤ N / 2 := by omega
  have hcop : Nat.Coprime (2 * q) (2 * q - 1) := by
    rw [show 2 * q = (2 * q - 1) + 1 by omega]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hgcd2 : Nat.gcd (2 * q) ((2 * q - 1) * N) = 2 := by
    rw [hcop.symm.gcd_mul_left_cancel_right, hm]
  have hq1 : (2 * q) / Nat.gcd (2 * q) N = q := by rw [hm, Nat.mul_div_cancel_left _ (by decide)]
  have hq2 : (2 * q) / Nat.gcd (2 * q) ((2 * q - 1) * N) = q := by
    rw [hgcd2, Nat.mul_div_cancel_left _ (by decide)]
  have hdiv2 : ((2 * q - 1) * N) / 2 = (2 * q - 1) * (N / 2) := Nat.mul_div_assoc _ h2N
  have hbox1 : boxesUpToCol Y1 q = N :=
    boxesUpToCol_ones N q |>.trans (ite_eq_right (by omega : q ≠ 0))
  have hbox2 : boxesUpToCol Y2 q = q * N := by
    rw [boxesUpToCol_def, rectPartition_parts, Multiset.map_replicate, Multiset.sum_replicate,
      smul_eq_mul, min_eq_left (by omega : q ≤ 2 * q - 1), mul_comm]
  have hqN : q * N = (2 * q - 1) * (N / 2) + N / 2 := by
    calc q * N = q * (2 * (N / 2)) := by rw [hN2]
      _ = 2 * q * (N / 2) := by ring
      _ = (2 * q - 1 + 1) * (N / 2) := by rw [Nat.sub_add_cancel (by omega)]
      _ = (2 * q - 1) * (N / 2) + N / 2 := by rw [Nat.add_one_mul]
  have hmul2N : (2 * q - 1) * N = (2 * q - 1) * (N / 2) + (2 * q - 1) * (N / 2) := by
    calc (2 * q - 1) * N = (2 * q - 1) * (2 * (N / 2)) := by rw [hN2]
      _ = (2 * q - 1) * (N / 2) + (2 * q - 1) * (N / 2) := by ring
  have hr1 : rGauge (2 * q) N Y1 = N / 2 := by rw [rGauge_def, hq1, hm, hbox1]; omega
  have hr2 : rGauge (2 * q) ((2 * q - 1) * N) Y2 = N / 2 := by
    rw [rGauge_def, hq2, hgcd2, hbox2, hdiv2, hqN]; omega
  have hT1 : (gaugingTopPartition (2 * q) N Y1 hY1).parts =
      Multiset.replicate N (q - 1) + Multiset.replicate (N / 2) 1 := by
    rw [gaugingTopPartition_parts, yTildePosParts_def, hq1, hr1, TauCeti.Nat.Partition.ones_parts,
      Multiset.filter_eq_self.mpr fun a ha ↦ by rw [Multiset.eq_of_mem_replicate ha]; omega,
      Multiset.map_replicate]
  have hB1 : (gaugingBotPartition (2 * q) N Y1 hY1).parts = Multiset.replicate (N / 2) 1 := by
    rw [gaugingBotPartition_parts, yTildeNegParts_def, hq1, hr1, TauCeti.Nat.Partition.ones_parts,
      Multiset.filter_eq_nil.mpr fun a ha ↦ by rw [Multiset.eq_of_mem_replicate ha]; omega,
      Multiset.map_zero, zero_add]
  have hT2 : (gaugingTopPartition (2 * q) ((2 * q - 1) * N) Y2 hY2).parts =
      Multiset.replicate (N / 2) 1 := by
    rw [gaugingTopPartition_parts, yTildePosParts_def, hq2, hr2, rectPartition_parts,
      Multiset.filter_eq_nil.mpr fun a ha ↦ by rw [Multiset.eq_of_mem_replicate ha]; omega,
      Multiset.map_zero, zero_add]
  have hB2 : (gaugingBotPartition (2 * q) ((2 * q - 1) * N) Y2 hY2).parts =
      Multiset.replicate N (q - 1) + Multiset.replicate (N / 2) 1 := by
    rw [gaugingBotPartition_parts, yTildeNegParts_def, hq2, hr2, rectPartition_parts,
      Multiset.filter_eq_self.mpr fun a ha ↦ by rw [Multiset.eq_of_mem_replicate ha]; omega,
      Multiset.map_replicate, show 2 * q - 1 - q = q - 1 by omega]
  have hN0_1 : yTildeZeroCount q Y1 = 0 := by
    rw [yTildeZeroCount_def, TauCeti.Nat.Partition.ones_parts, Multiset.count_replicate]
    split_ifs <;> omega
  have hN0_2 : yTildeZeroCount q Y2 = 0 := by
    rw [yTildeZeroCount_def, rectPartition_parts, Multiset.count_replicate]
    split_ifs <;> omega
  have hS1 : gaugingTopSize (2 * q) N Y1 = gaugingBotSize (2 * q) ((2 * q - 1) * N) := by
    rw [gaugingTopSize_def, gaugingBotSize_def, hq1, hm, hgcd2, hdiv2,
      TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate, hqN, hmul2N]
    omega
  have hS2 : gaugingBotSize (2 * q) N = gaugingTopSize (2 * q) ((2 * q - 1) * N) Y2 := by
    rw [gaugingBotSize_def, gaugingTopSize_def, hq2, hm, hgcd2, hdiv2, rectPartition_parts,
      Multiset.card_replicate, hqN]
    omega
  obtain ⟨hcbA, hcA, haA, _⟩ := inv_of_parts hS1 _ _ (hT1.trans hB2.symm)
  obtain ⟨hcbB, hcB, haB, _⟩ := inv_of_parts hS2 _ _ (hB1.trans hT2.symm)
  have hcb1 := gauging_coulombSpectrum_eq (p := 2 * q) (by omega) (by omega) Y1 hY1
  have hcb2 := gauging_coulombSpectrum_eq (p := 2 * q) (by omega) (by omega) Y2 hY2
  have hc1 := gauging_cCentralCharge_eq (p := 2 * q) (by omega) hN (by omega) Y1 hY1 (by omega)
  have hc2 := gauging_cCentralCharge_eq (p := 2 * q) (by omega) (Nat.mul_pos (by omega) hN)
    (by omega) Y2 hY2 (by omega)
  have ha1 := gauging_aCentralCharge_eq (p := 2 * q) (by omega) hN (by omega) Y1 hY1 (by omega)
  have ha2 := gauging_aCentralCharge_eq (p := 2 * q) (by omega) (Nat.mul_pos (by omega) hN)
    (by omega) Y2 hY2 (by omega)
  rw [hq1, hm, show (2 - 1) * q = q by omega, hr1] at hcb1
  rw [hq1, hm, show (2 - 1) * q = q by omega, hr1, hN0_1] at hc1 ha1
  rw [hq2, hgcd2, show (2 - 1) * q = q by omega, hr2] at hcb2
  rw [hq2, hgcd2, show (2 - 1) * q = q by omega, hr2, hN0_2] at hc2 ha2
  refine ⟨hgcd2, hr1, hr2, hT1.trans hB2.symm, hB1.trans hT2.symm, ?_, ?_, ?_⟩
  · rw [hcb1, hcb2, hcbA, hcbB, add_comm (coulombSpectrum q _ _ (gaugingBotPartition _ _ Y2 hY2))]
  · rw [hc1, hc2, hcA, hcB]; ring
  · rw [ha1, ha2, haA, haB]; ring

end RecoveriesFromGauging

end Papers.arxiv_2311_12123
