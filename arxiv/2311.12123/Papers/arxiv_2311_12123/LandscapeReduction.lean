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

public import Papers.arxiv_2311_12123.TypeIEquivalences

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Landscape Reduction to Type I Theories

Formalization of Section 4.1 (`subsec:isostate`) of Beem--Martone--Sacchi--Singh--Stedman
(`arXiv:2311.12123v2`): the general reduction $D_p^b(\mathfrak{sl}_N, [Y]) \cong
D_p(\mathfrak{sl}_{(N-b)p+b}, [(p-1)^{N-b}, Y]) \otimes H_{\mathrm{free}}$
(`eq:GentypeIiso`, `eq:GentypeIisofree`), irregular gcd invariance, manifest flavour rank
conservation and $\mathfrak{su}(N-b) \oplus \mathfrak{su}(l_{p-1}) \hookrightarrow
\mathfrak{su}(N-b+l_{p-1})$ symmetry enhancement, exact IR flavour central charge shifts by
$(N-b)(i-p+1)$ fundamental hypermultiplets, general Coulomb branch spectrum bijection, exact
Type II (`b = N - 1`, `eq:typeItypeIIeq`) UV/IR $(c, a)$ central charge identities, and the
empty-puncture Type II chain `L2399--L2403`.

## Source correspondence (`main.tex`, `arXiv:2311.12123v2`)

- `subsec:isostate` (`eq:GentypeIiso`, `eq:GentypeIisofree`, `eq:typeItypeIIeq`, L2352--2407):
  `gcd_landscapeReduction`, `regPunctureFlavourRank_higgsPartitionR1`,
  `manifestFlavourRank_landscapeReduction`, `higgsPartitionR1_count_pred`,
  `flavourCentralChargeIR_higgsPartitionR1_of_le`, `flavourCentralChargeIR_higgsPartitionR1_pred`,
  `flavourCentralChargeIR_higgsPartitionR1_add_free`, `boxesUpToCol_higgsPartitionR1_le`,
  `coulombSpectrum_landscapeReduction`, `adRank_landscapeReduction`,
  `shapereTachikawa_landscapeReduction`, `adRank_typeII_ones`, `c_sub_a_UV_typeII`,
  `cCentralChargeUV_typeII_eq_typeI`, `aCentralChargeUV_typeII_eq_typeI`,
  `cCentralChargeIR_typeII_eq`, `aCentralChargeIR_typeII_eq`, `equiv_typeII_emptyPuncture`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2311_12123

open scoped BigOperators

/-! ### 1. GCD Invariance, Flavour Ranks, and Flavour Central Charges -/

section FlavourAndSpectrum

/-- GCD invariance under the landscape reduction `N ↦ (N - b) * p + b` (L2377):
`gcd ((N - b) * p + b) p = gcd b p`. -/
theorem gcd_landscapeReduction (p b N : ℕ) :
    Nat.gcd ((N - b) * p + b) p = Nat.gcd b p := by
  rw [Nat.gcd_comm, mul_comm (N - b) p, Nat.gcd_mul_left_add_right, Nat.gcd_comm]

/-- Regular-puncture flavour rank of `[(p - 1)^{N - b}, Y]`. -/
theorem regPunctureFlavourRank_higgsPartitionR1 (p b N : ℕ) (hp : 2 ≤ p) (hbN : b ≤ N)
    (Y : Nat.Partition N) :
    regPunctureFlavourRank (higgsPartitionR1 p b N hp hbN Y) = (N - b) + Y.parts.card - 1 := by
  rw [regPunctureFlavourRank_eq_card_sub_one, higgsPartitionR1_parts, Multiset.card_add,
    Multiset.card_replicate]

/-- **Total manifest flavour rank conservation** (L2374--2380): for `2 ≤ p`, `0 < N`, `b ≤ N`,
`manifestFlavourRank p ((N - b) * p + b) ((N - b) * p + b) [(p - 1)^{N - b}, Y]` equals
`manifestFlavourRank p b N Y`. -/
theorem manifestFlavourRank_landscapeReduction {p b N : ℕ} (hp : 2 ≤ p) (hN : 0 < N)
    (hbN : b ≤ N) (Y : Nat.Partition N) :
    manifestFlavourRank p ((N - b) * p + b) ((N - b) * p + b)
        (higgsPartitionR1 p b N hp hbN Y) =
      manifestFlavourRank p b N Y := by
  have hcard : 1 ≤ Y.parts.card := by
    by_contra h0
    have hs := Y.parts_sum
    rw [Multiset.card_eq_zero.mp (by omega : Y.parts.card = 0), Multiset.sum_zero] at hs
    omega
  have hm : 1 ≤ Nat.gcd b p := Nat.gcd_pos_of_pos_right b (by omega)
  rw [manifestFlavourRank_def, manifestFlavourRank_def, irregFlavourRank_typeI,
    irregFlavourRank_def, gcd_landscapeReduction, regPunctureFlavourRank_higgsPartitionR1,
    regPunctureFlavourRank_eq_card_sub_one]
  omega

/-- **Symmetry enhancement multiplicity** (L2380--2381): in `[(p - 1)^{N - b}, Y]`, the
multiplicity of `p - 1` equals `(N - b) + Y.parts.count (p - 1)`, while all parts `α ≠ p - 1`
retain their multiplicities from `Y`. -/
theorem higgsPartitionR1_count_pred (p b N : ℕ) (hp : 2 ≤ p) (hbN : b ≤ N) (Y : Nat.Partition N)
    {α : ℕ} :
    (higgsPartitionR1 p b N hp hbN Y).parts.count (p - 1) =
        (N - b) + Y.parts.count (p - 1) ∧
      (α ≠ p - 1 →
        (higgsPartitionR1 p b N hp hbN Y).parts.count α = Y.parts.count α) := by
  rw [higgsPartitionR1_parts, Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
    Multiset.count_replicate]
  refine ⟨by simp, fun hne ↦ by simp [hne.symm]⟩

private theorem flavourCentralChargeIR_higgsPartitionR1_diff {p b N α : ℕ} (hp : 2 ≤ p)
    (hbN : b ≤ N) (Y : Nat.Partition N) :
    flavourCentralChargeIR p ((N - b) * p + b) ((N - b) * p + b)
        (higgsPartitionR1 p b N hp hbN Y) α -
      flavourCentralChargeIR p b N Y α =
      2 * ((α : ℚ) * ((p : ℚ) - 2) - 2 * ngPairCount α (p - 1)) * ((N - b : ℕ) : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hUV : flavourCentralChargeUV p ((N - b) * p + b) ((N - b) * p + b) -
      flavourCentralChargeUV p b N = 2 * ((p : ℚ) - 2) * ((N - b : ℕ) : ℚ) := by
    rw [flavourCentralChargeUV_def, flavourCentralChargeUV_def]
    push_cast
    rw [Nat.cast_sub hbN]
    field_simp; ring
  have hkNG : kNG (higgsPartitionR1 p b N hp hbN Y) α - kNG Y α =
      -4 * ((N - b : ℕ) : ℚ) * ngPairCount α (p - 1) := by
    rw [kNG_eq_sum_parts, kNG_eq_sum_parts, higgsPartitionR1_parts, Multiset.map_add,
      Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
    ring
  rw [flavourCentralChargeIR_def, flavourCentralChargeIR_def]
  linear_combination (α : ℚ) * hUV + hkNG

/-- **IR flavour central charge equality for $\alpha \le p - 1$** (L2370--2381): for `2 ≤ p`,
`b ≤ N`, and `1 ≤ α ≤ p - 1`, `flavourCentralChargeIR` of `[(p - 1)^{N - b}, Y]` equals that of
`D_p^b(sl_N, [Y])`. -/
theorem flavourCentralChargeIR_higgsPartitionR1_of_le {p b N α : ℕ} (hp : 2 ≤ p) (hbN : b ≤ N)
    (hα1 : 1 ≤ α) (hαp : α ≤ p - 1) (Y : Nat.Partition N) :
    flavourCentralChargeIR p ((N - b) * p + b) ((N - b) * p + b)
        (higgsPartitionR1 p b N hp hbN Y) α =
      flavourCentralChargeIR p b N Y α := by
  have hdiff := flavourCentralChargeIR_higgsPartitionR1_diff (α := α) hp hbN Y
  have hng : 2 * ngPairCount α (p - 1) = (α : ℚ) * ((p : ℚ) - 2) := by
    rw [ngPairCount_eq_min_max hα1 (by omega : 1 ≤ p - 1), min_eq_left hαp, max_eq_right hαp,
      Nat.cast_mul, show p - 1 - 1 = p - 2 by omega, Nat.cast_sub hp]
    push_cast; ring
  rw [hng, sub_self, mul_zero, zero_mul] at hdiff
  linarith

/-- **Irregular $\mathfrak{su}(N-b)$ level identification at $\alpha = p - 1$** (L2380--2381):
whenever every part of `Y` is at most `p - 1` (in particular `[Y] = [1^N]`), the IR level at
`p - 1` on `[(p - 1)^{N - b}, Y]` equals `flavourCentralChargeIrreg p b N`. -/
theorem flavourCentralChargeIR_higgsPartitionR1_pred {p b N : ℕ} (hp : 2 ≤ p) (hbN : b ≤ N)
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p - 1) :
    flavourCentralChargeIR p ((N - b) * p + b) ((N - b) * p + b)
        (higgsPartitionR1 p b N hp hbN Y) (p - 1) =
      flavourCentralChargeIrreg p b N := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [flavourCentralChargeIR_higgsPartitionR1_of_le hp hbN (by omega) le_rfl Y,
    flavourCentralChargeIR_def, flavourCentralChargeUV_def, kNG_of_le_alpha Y (by omega) hY,
    flavourCentralChargeIrreg_def, Nat.cast_sub hbN, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  field_simp; ring

/-- **IR flavour central charge shift by free fundamental hypermultiplets** (L2370): for `p ≤ α`,
the interacting Type I theory has `k^{IR}` reduced by `2 * (N - b) * (α - p + 1)`, accounted for by
the `(N - b) * (α - p + 1)` free fundamental hypermultiplets of $\mathfrak{su}(l_\alpha)$. -/
theorem flavourCentralChargeIR_higgsPartitionR1_add_free {p b N α : ℕ} (hp : 2 ≤ p) (hbN : b ≤ N)
    (hα : p ≤ α) (Y : Nat.Partition N) :
    flavourCentralChargeIR p b N Y α =
      flavourCentralChargeIR p ((N - b) * p + b) ((N - b) * p + b)
          (higgsPartitionR1 p b N hp hbN Y) α +
        2 * (((N - b) * (α - p + 1) : ℕ) : ℚ) := by
  have hdiff := flavourCentralChargeIR_higgsPartitionR1_diff (α := α) hp hbN Y
  have hng : 2 * ngPairCount α (p - 1) = ((p : ℚ) - 1) * ((α : ℚ) - 1) := by
    rw [ngPairCount_eq_min_max (by omega : 1 ≤ α) (by omega : 1 ≤ p - 1),
      min_eq_right (by omega : p - 1 ≤ α), max_eq_left (by omega : p - 1 ≤ α),
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ α),
      Nat.cast_one]
    ring
  rw [hng] at hdiff
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hα, Nat.cast_one]
  linarith

/-- Box count in the first `k ≤ p - 1` columns of `[(p - 1)^{N - b}, Y]`. -/
theorem boxesUpToCol_higgsPartitionR1_le {p b N k : ℕ} (hp : 2 ≤ p) (hbN : b ≤ N)
    (hk : k ≤ p - 1) (Y : Nat.Partition N) :
    boxesUpToCol (higgsPartitionR1 p b N hp hbN Y) k = k * (N - b) + boxesUpToCol Y k := by
  rw [boxesUpToCol_def, boxesUpToCol_def, higgsPartitionR1_parts, Multiset.map_add,
    Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul,
    min_eq_left hk, mul_comm]

private theorem landscape_pair_arith {p b N i k : ℕ} (_hbN : b ≤ N) (hgt : p < i * p - k * b) :
    (i + k * (N - b)) * p - k * ((N - b) * p + b) = i * p - k * b := by
  have h1 : k * ((N - b) * p + b) = k * (N - b) * p + k * b := by ring
  have h2 : (i + k * (N - b)) * p = i * p + k * (N - b) * p := by ring
  rw [h1, h2]; omega

private theorem landscape_pair_back_lt {p b N i' k : ℕ} (hp : 0 < p)
    (hgt : p < i' * p - k * ((N - b) * p + b)) : k * (N - b) + 2 ≤ i' := by
  have h1 : p + k * ((N - b) * p + b) < i' * p := by omega
  have h2 : (k * (N - b) + 1) * p + k * b = p + k * ((N - b) * p + b) := by ring
  have h3 : (k * (N - b) + 1) * p < i' * p := by omega
  exact Nat.lt_of_mul_lt_mul_right h3

/-- **General Coulomb branch spectrum equivalence** (`eq:GentypeIiso`, L2361): for all `2 ≤ p`,
`b ≤ N`, and any partition `Y : Nat.Partition N`, `D_p^b(sl_N, [Y])` and
`D_p(sl_{(N-b)p+b}, [(p-1)^{N-b}, Y])` have identical Coulomb branch spectra. -/
theorem coulombSpectrum_landscapeReduction {p b N : ℕ} (hp : 2 ≤ p) (hbN : b ≤ N)
    (Y : Nat.Partition N) :
    coulombSpectrum p ((N - b) * p + b) ((N - b) * p + b) (higgsPartitionR1 p b N hp hbN Y) =
      coulombSpectrum p b N Y := by
  let N' := (N - b) * p + b
  let Y' := higgsPartitionR1 p b N hp hbN Y
  let f : ℕ × ℕ → ℕ × ℕ := fun x ↦ (x.1 + x.2 * (N - b), x.2)
  have hnodup : ((coulombPairs p b N Y).map f).Nodup :=
    (nodup_coulombPairs p b N Y).map_on fun ⟨i₁, k₁⟩ _ ⟨i₂, k₂⟩ _ heq ↦ by
      rcases Prod.mk.inj heq with ⟨hi, hk⟩
      have hkeq : k₁ = k₂ := hk
      subst hkeq; dsimp only [f] at hi; ext <;> omega
  have hperm : ((coulombPairs p b N Y).map f).Perm (coulombPairs p N' N' Y') := by
    rw [List.perm_ext_iff_of_nodup hnodup (nodup_coulombPairs p N' N' Y')]
    rintro ⟨i', k'⟩; rw [List.mem_map, mem_coulombPairs]; constructor
    · rintro ⟨⟨i, k⟩, hmem, heq⟩
      rw [mem_coulombPairs] at hmem
      rcases hmem with ⟨hi2, _, hk1, hkp, hbox, hgt⟩
      have hbox' := boxesUpToCol_higgsPartitionR1_le hp hbN (by omega : k ≤ p - 1) Y
      have hnum := landscape_pair_arith hbN hgt
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; dsimp only [f]
      have hbox_le : i + k * (N - b) ≤ boxesUpToCol Y' k := by dsimp only [Y']; omega
      exact ⟨by omega, hbox_le.trans (boxesUpToCol_le_N Y' k), hk1, hkp, hbox_le,
        by dsimp only [N']; omega⟩
    · rintro ⟨_, _, hk1, hkp, hbox, hgt⟩
      have hge := landscape_pair_back_lt (by omega : 0 < p) hgt
      have hbox' := boxesUpToCol_higgsPartitionR1_le hp hbN (by omega : k' ≤ p - 1) Y
      have hboxY : i' - k' * (N - b) ≤ boxesUpToCol Y k' := by
        change i' ≤ boxesUpToCol (higgsPartitionR1 p b N hp hbN Y) k' at hbox; omega
      have hnum : (i' - k' * (N - b)) * p - k' * b = i' * p - k' * N' := by
        have h1 : (i' - k' * (N - b)) * p + k' * (N - b) * p = i' * p := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : k' * (N - b) ≤ i')]
        have h2 : k' * N' = k' * (N - b) * p + k' * b := by dsimp only [N']; ring
        omega
      refine ⟨(i' - k' * (N - b), k'), ?_, Prod.ext (by dsimp only [f]; omega) rfl⟩
      rw [mem_coulombPairs]
      exact ⟨by omega, hboxY.trans (boxesUpToCol_le_N Y k'), hk1, hkp, hboxY, by omega⟩
  have hmap : ((coulombPairs p b N Y).map f).map
        (fun x ↦ ((x.1 * p - x.2 * N' : ℕ) : ℚ) / (p : ℚ)) =
      (coulombPairs p b N Y).map (fun x ↦ ((x.1 * p - x.2 * b : ℕ) : ℚ) / (p : ℚ)) := by
    rw [List.map_map]; refine List.map_congr_left fun ⟨i, k⟩ hmem ↦ ?_
    rw [mem_coulombPairs] at hmem
    simp only [Function.comp_def, f, N', landscape_pair_arith hbN hmem.2.2.2.2.2]
  rw [coulombSpectrum_def, coulombSpectrum_def, ← hmap, Multiset.coe_eq_coe]
  exact hperm.symm.map _

/-- Rank equality under the landscape reduction `eq:GentypeIiso`. -/
theorem adRank_landscapeReduction {p b N : ℕ} (hp : 2 ≤ p) (hbN : b ≤ N)
    (Y : Nat.Partition N) :
    adRank p ((N - b) * p + b) ((N - b) * p + b) (higgsPartitionR1 p b N hp hbN Y) =
      adRank p b N Y := by
  rw [adRank_def, adRank_def, coulombSpectrum_landscapeReduction hp hbN Y]

/-- Shapere--Tachikawa combination `2 * a - c` equality under `eq:GentypeIiso`. -/
theorem shapereTachikawa_landscapeReduction {p b N : ℕ} (hp : 2 ≤ p) (hbN : b ≤ N)
    (Y : Nat.Partition N) :
    shapereTachikawa (coulombSpectrum p ((N - b) * p + b) ((N - b) * p + b)
        (higgsPartitionR1 p b N hp hbN Y)) =
      shapereTachikawa (coulombSpectrum p b N Y) :=
  congrArg shapereTachikawa (coulombSpectrum_landscapeReduction hp hbN Y)

end FlavourAndSpectrum

/-! ### 2. Type II (`b = N - 1`) Exact Central Charge Match and Empty-Puncture Chain -/

section TypeIIReduction

private theorem range'_append_last (s n : ℕ) :
    List.range' s (n + 1) = List.range' s n ++ [s + n] := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, ih (s + 1), List.range'_succ, List.cons_append]
    simp only [show s + 1 + n = s + (n + 1) by omega]

private theorem coulombPairs_typeII_ones_eq {p N : ℕ} (hp : 2 ≤ p) (hN : 2 ≤ N) :
    coulombPairs p (N - 1) N (TauCeti.Nat.Partition.ones N) =
      coulombPairs p (N - 1) (N - 1) (TauCeti.Nat.Partition.ones (N - 1)) ++
        ((List.range' 1 (p - 1)).map (N, ·)) := by
  have hrange : List.range' 2 (N + 1 - 2) = List.range' 2 ((N - 1) + 1 - 2) ++ [N] := by
    rw [show N + 1 - 2 = (N - 1 + 1 - 2) + 1 by omega, range'_append_last,
      show 2 + (N - 1 + 1 - 2) = N by omega]
  rw [coulombPairs_def, coulombPairs_def, hrange, List.flatMap_append, List.flatMap_singleton]
  congr 1
  · refine List.flatMap_congr fun i hi ↦ ?_
    rw [List.mem_range'_1] at hi
    congr 1; refine List.filter_congr fun k hk ↦ ?_
    rw [List.mem_range'_1] at hk
    have h1 : i ≤ N ↔ True := iff_true_intro (by omega)
    have h2 : i ≤ N - 1 ↔ True := iff_true_intro (by omega)
    simp only [boxesUpToCol_ones, show k ≠ 0 by omega, ↓reduceIte, h1, h2]
  · have hflt : (List.range' 1 (p - 1)).filter
        (fun k ↦ N ≤ boxesUpToCol (TauCeti.Nat.Partition.ones N) k ∧ p < N * p - k * (N - 1)) =
        List.range' 1 (p - 1) := by
      refine List.filter_eq_self.mpr fun k hk ↦ ?_
      rw [List.mem_range'_1] at hk
      rw [boxesUpToCol_ones, ite_eq_right (by omega : k ≠ 0), decide_eq_true_iff]
      refine ⟨le_rfl, ?_⟩
      have hmul1 : N * p = (N - 1) * p + p := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      have hlt : k * (N - 1) < (N - 1) * p := by
        rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_left (by omega : k < p) (by omega : 0 < N - 1)
      omega
    rw [hflt]

/-- **Exact Type II maximal-puncture Coulomb rank**: for `1 ≤ p` and `1 ≤ N`,
`2 * adRank p (N - 1) N [1^N] + (N + gcd(p, N - 1)) = p * N + 1`. -/
theorem adRank_typeII_ones {p N : ℕ} (hp : 1 ≤ p) (hN : 1 ≤ N) :
    2 * adRank p (N - 1) N (TauCeti.Nat.Partition.ones N) + (N + Nat.gcd p (N - 1)) =
      p * N + 1 := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have h0 : adRank p 0 1 (TauCeti.Nat.Partition.ones 1) = 0 := by
      rw [adRank_def, coulombSpectrum_def, coulombPairs_def]; simp
    simp [h0]; ring
  · rcases eq_or_lt_of_le hp with rfl | hp2
    · have h0 : adRank 1 (N - 1) N (TauCeti.Nat.Partition.ones N) = 0 := by
        rw [adRank_def, coulombSpectrum_def, coulombPairs_def]; simp
      simp [h0]
    · have hsplit : adRank p (N - 1) N (TauCeti.Nat.Partition.ones N) =
        adRank p (N - 1) (N - 1) (TauCeti.Nat.Partition.ones (N - 1)) + (p - 1) := by
        rw [adRank_def, coulombSpectrum_def, Multiset.coe_card, List.length_map,
          coulombPairs_typeII_ones_eq hp2 hN2, List.length_append, List.length_map,
          List.length_range', adRank_def, coulombSpectrum_def, Multiset.coe_card, List.length_map]
      have htypeI := adRank_typeI_ones hp (by omega : 1 ≤ N - 1)
      have hmul : p * (N - 1) + p = p * N := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hN]
      omega

private theorem shapereTachikawa_typeII_ones_eq {p N : ℕ} (hp : 2 ≤ p) (hN : 2 ≤ N) :
    shapereTachikawa (coulombSpectrum p (N - 1) N (TauCeti.Nat.Partition.ones N)) =
      shapereTachikawa (coulombSpectrum p (N - 1) (N - 1) (TauCeti.Nat.Partition.ones (N - 1))) +
        ((N : ℚ) * ((p : ℚ) - 1)) / 4 := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcb : coulombSpectrum p (N - 1) N (TauCeti.Nat.Partition.ones N) =
      coulombSpectrum p (N - 1) (N - 1) (TauCeti.Nat.Partition.ones (N - 1)) +
        ↑((List.range' 1 (p - 1)).map fun k ↦ ((N * p - k * (N - 1) : ℕ) : ℚ) / (p : ℚ)) := by
    rw [coulombSpectrum_def, coulombSpectrum_def, coulombPairs_typeII_ones_eq hp hN,
      List.map_append, ← Multiset.coe_add, List.map_map]
    rfl
  rw [hcb, shapereTachikawa_add]; congr 1
  rw [shapereTachikawa_def, Multiset.map_coe, Multiset.sum_coe, List.map_map]
  have hsum : ∑ k ∈ Finset.Ico 1 p, (2 * (((N * p - k * (N - 1) : ℕ) : ℚ) / (p : ℚ)) - 1) =
      (N : ℚ) * ((p : ℚ) - 1) := by
    have h1 : ∀ k ∈ Finset.Ico 1 p,
        2 * (((N * p - k * (N - 1) : ℕ) : ℚ) / (p : ℚ)) - 1 =
          1 + 2 * (((N : ℚ) - 1) / (p : ℚ)) * ((p : ℚ) - (k : ℚ)) := fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      have hle : k * (N - 1) ≤ N * p :=
        (Nat.mul_le_mul hk.2.le (Nat.sub_le N 1)).trans_eq (Nat.mul_comm p N)
      rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N),
        Nat.cast_one]
      field_simp; ring
    have htri : 2 * ∑ k ∈ Finset.Ico 1 p, ((p : ℚ) - (k : ℚ)) = (p : ℚ) * ((p : ℚ) - 1) := by
      clear h1 hcb hp0
      induction p, hp using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m), Nat.cast_add, Nat.cast_one,
          show (m : ℚ) + 1 - (m : ℚ) = 1 by ring,
          show ∑ k ∈ Finset.Ico 1 m, ((m : ℚ) + 1 - (k : ℚ)) =
            ∑ k ∈ Finset.Ico 1 m, (((m : ℚ) - (k : ℚ)) + 1) from
            Finset.sum_congr rfl fun _ _ ↦ by ring,
          Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
          Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        linarith
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, ← Finset.mul_sum]
    have hmul : (((N : ℚ) - 1) / (p : ℚ)) *
        (2 * ∑ k ∈ Finset.Ico 1 p, ((p : ℚ) - (k : ℚ))) =
        (((N : ℚ) - 1) / (p : ℚ)) * ((p : ℚ) * ((p : ℚ) - 1)) := by rw [htri]
    have hdiv : (((N : ℚ) - 1) / (p : ℚ)) * ((p : ℚ) * ((p : ℚ) - 1)) =
        ((N : ℚ) - 1) * ((p : ℚ) - 1) := by field_simp
    linarith
  have hlist : ((List.range' 1 (p - 1)).map
      ((fun Δ ↦ 2 * Δ - 1) ∘ fun k ↦ ((N * p - k * (N - 1) : ℕ) : ℚ) / (p : ℚ))).sum =
      ∑ k ∈ Finset.Ico 1 p, (2 * (((N * p - k * (N - 1) : ℕ) : ℚ) / (p : ℚ)) - 1) := by
    have hfg : ∀ (n : ℕ) (g : ℕ → ℚ),
        ((List.range' 1 n).map g).sum = ∑ k ∈ Finset.Ico 1 (1 + n), g k := fun n g ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [range'_append_last, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ih, show 1 + (n + 1) = (1 + n) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega)]
    rw [hfg (p - 1), show 1 + (p - 1) = p by omega]
    rfl
  rw [hlist, hsum]; ring

/-- **Closed form for Type II UV $48(c - a)$** (`2 ≤ p`, `1 ≤ N`). -/
theorem c_sub_a_UV_typeII {p N : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N) :
    48 * (cCentralChargeUV p (N - 1) N - aCentralChargeUV p (N - 1) N) =
      (N : ℚ) ^ 2 - 1 -
        (((N - 1 : ℕ) : ℚ) ^ 2 - (Nat.gcd p (N - 1) : ℚ) ^ 2) / (p : ℚ) +
        (Nat.gcd p (N - 1) : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have hcb : coulombSpectrum p 0 1 (TauCeti.Nat.Partition.ones 1) = 0 := by
      rw [coulombSpectrum_def, coulombPairs_def]; simp
    have hr : adRank p 0 1 (TauCeti.Nat.Partition.ones 1) = 0 := by
      rw [adRank_def, hcb, Multiset.card_zero]
    have hUV : cCentralChargeUV p 0 1 = (p : ℚ) / 12 := by
      rw [cCentralChargeUV_def, hr, manifestFlavourRank_typeII_ones p 1 le_rfl, deltaMaxUV_def]
      simp
    have ha : aCentralChargeUV p 0 1 = (p : ℚ) / 24 := by
      rw [aCentralChargeUV_def, hcb, shapereTachikawa_zero, add_zero, hUV]; ring
    rw [hUV, ha]; simp; field_simp; ring
  · have hst := shapereTachikawa_typeII_ones_eq hp hN2
    have htypeI := c_sub_a_UV_typeI (by omega : 1 ≤ p) (by omega : 1 ≤ N - 1)
    have hI24 : 24 * cCentralChargeUV p (N - 1) (N - 1) -
        24 * shapereTachikawa
          (coulombSpectrum p (N - 1) (N - 1) (TauCeti.Nat.Partition.ones (N - 1))) =
        48 * (cCentralChargeUV p (N - 1) (N - 1) - aCentralChargeUV p (N - 1) (N - 1)) := by
      linarith [two_mul_aUV_sub_cUV p (N - 1) (N - 1)]
    have hII24 : 48 * (cCentralChargeUV p (N - 1) N - aCentralChargeUV p (N - 1) N) =
        24 * cCentralChargeUV p (N - 1) N -
          24 * shapereTachikawa
            (coulombSpectrum p (N - 1) N (TauCeti.Nat.Partition.ones N)) := by
      linarith [two_mul_aUV_sub_cUV p (N - 1) N]
    have hrII : (2 * (adRank p (N - 1) N (TauCeti.Nat.Partition.ones N) : ℚ) +
        (N : ℚ) + (Nat.gcd p (N - 1) : ℚ)) = (p : ℚ) * (N : ℚ) + 1 := by
      have h := congrArg (Nat.cast (R := ℚ)) (adRank_typeII_ones (by omega : 1 ≤ p) hN)
      push_cast at h; linarith
    have hrI : (2 * (adRank p (N - 1) (N - 1) (TauCeti.Nat.Partition.ones (N - 1)) : ℚ) +
        ((p : ℚ) + ((N - 1 : ℕ) : ℚ) + (Nat.gcd p (N - 1) : ℚ))) =
        (p : ℚ) * ((N - 1 : ℕ) : ℚ) + 2 := by
      have h := congrArg (Nat.cast (R := ℚ))
        (adRank_typeI_ones (by omega : 1 ≤ p) (by omega : 1 ≤ N - 1))
      push_cast at h; linarith
    have hcII : cCentralChargeUV p (N - 1) N =
        ((p : ℚ) * (N : ℚ)) * ((N : ℚ) - ((N - 1 : ℕ) : ℚ) / (p : ℚ)) / 12 +
          (adRank p (N - 1) N (TauCeti.Nat.Partition.ones N) : ℚ) / 6 := by
      rw [cCentralChargeUV_def, manifestFlavourRank_typeII_ones p N hN, deltaMaxUV_def]
      have hcoeff : ((2 * adRank p (N - 1) N (TauCeti.Nat.Partition.ones N) +
          (Nat.gcd (N - 1) p + (N - 1)) : ℕ) : ℚ) = (p : ℚ) * (N : ℚ) := by
        rw [Nat.gcd_comm] at hrII
        push_cast; rw [Nat.cast_sub hN, Nat.cast_one]; linarith
      rw [hcoeff]
    have hcI : cCentralChargeUV p (N - 1) (N - 1) =
        ((p : ℚ) * ((N - 1 : ℕ) : ℚ) - (p : ℚ)) *
          (((N - 1 : ℕ) : ℚ) - ((N - 1 : ℕ) : ℚ) / (p : ℚ)) / 12 +
          (adRank p (N - 1) (N - 1) (TauCeti.Nat.Partition.ones (N - 1)) : ℚ) / 6 := by
      rw [cCentralChargeUV_def, manifestFlavourRank_typeI_ones p (N - 1), deltaMaxUV_def]
      have hgcd : 1 ≤ Nat.gcd (N - 1) p := Nat.gcd_pos_of_pos_right (N - 1) (by omega)
      have hcoeff : ((2 * adRank p (N - 1) (N - 1) (TauCeti.Nat.Partition.ones (N - 1)) +
          (Nat.gcd (N - 1) p - 1 + (N - 1 - 1)) : ℕ) : ℚ) =
          (p : ℚ) * ((N - 1 : ℕ) : ℚ) - (p : ℚ) := by
        rw [Nat.gcd_comm] at hrI
        push_cast; rw [Nat.cast_sub hgcd, Nat.cast_sub (by omega : 1 ≤ N - 1), Nat.cast_one]
        linarith
      rw [hcoeff]
    have hN1 : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := Nat.cast_sub hN
    have hrII_eq : (adRank p (N - 1) N (TauCeti.Nat.Partition.ones N) : ℚ) =
        (adRank p (N - 1) (N - 1) (TauCeti.Nat.Partition.ones (N - 1)) : ℚ) + (p : ℚ) - 1 := by
      rw [hN1] at hrI
      linarith [hrII, hrI]
    have hdiff_c : 24 * cCentralChargeUV p (N - 1) N -
        24 * cCentralChargeUV p (N - 1) (N - 1) =
        6 * (p : ℚ) * (N : ℚ) - 4 * (N : ℚ) := by
      rw [hcII, hcI, hN1, hrII_eq]; field_simp; ring
    rw [hII24, hst]
    have hkey : 24 * cCentralChargeUV p (N - 1) N -
        24 * (shapereTachikawa
          (coulombSpectrum p (N - 1) (N - 1) (TauCeti.Nat.Partition.ones (N - 1))) +
          (N : ℚ) * ((p : ℚ) - 1) / 4) =
        48 * (cCentralChargeUV p (N - 1) (N - 1) - aCentralChargeUV p (N - 1) (N - 1)) +
          2 * (N : ℚ) := by
      linarith [hI24, hdiff_c]
    rw [hkey, htypeI, hN1]; field_simp; ring

private theorem sum_sq_conjugate_higgsPartitionR2 {p N : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N) :
    ((((higgsPartitionR2 p (N - 1) N hp (Nat.sub_le N 1)).conjugate.parts.map
        (fun x : ℕ ↦ x ^ 2)).sum : ℕ) : ℚ) =
      ((N + 1 : ℕ) : ℚ) ^ 2 + ((p - 2 : ℕ) : ℚ) := by
  let Y2 := higgsPartitionR2 p (N - 1) N hp (Nat.sub_le N 1)
  have hbN1 : N - (N - 1) = 1 := by omega
  have hle : ∀ y ∈ Y2.parts, y ≤ p + N - 1 := fun y hy ↦ by
    dsimp only [Y2] at hy
    rw [higgsPartitionR2_parts, Multiset.mem_add] at hy
    rcases hy with h | h <;> rw [(Multiset.mem_replicate.mp h).2] <;> omega
  have hrange : Finset.range (p + N - 1) =
      insert 0 (Finset.Ico 1 (p - 1) ∪ Finset.Ico (p - 1) (p + N - 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.Ico 1 (p - 1)) (Finset.Ico (p - 1) (p + N - 1)) :=
    Finset.Ico_disjoint_Ico_consecutive _ _ _
  have h0not : 0 ∉ Finset.Ico 1 (p - 1) ∪ Finset.Ico (p - 1) (p + N - 1) := by
    simp only [Finset.mem_union, Finset.mem_Ico]; omega
  have hflt0 : (Y2.parts.filter (0 < ·)).card = N + 1 := by
    rw [Nat.Partition.filter_pos_parts]
    dsimp only [Y2]; rw [higgsPartitionR2_parts, Multiset.card_add, Multiset.card_replicate,
      Multiset.card_replicate, hbN1]; ring
  have hflt1 : ∀ k ∈ Finset.Ico 1 (p - 1), (Y2.parts.filter (k < ·)).card = 1 := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk
    dsimp only [Y2]
    rw [higgsPartitionR2_parts, hbN1, Multiset.replicate_one, Multiset.filter_add,
      Multiset.card_add, Multiset.filter_singleton, ite_eq_left (by omega : k < p - 1),
      Multiset.filter_eq_nil.mpr (fun x hx ↦ by rw [(Multiset.mem_replicate.mp hx).2]; omega),
      Multiset.card_singleton, Multiset.card_zero]
  have hflt2 : ∀ k ∈ Finset.Ico (p - 1) (p + N - 1), (Y2.parts.filter (k < ·)).card = 0 :=
    fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      dsimp only [Y2]
      rw [higgsPartitionR2_parts, hbN1, Multiset.replicate_one, Multiset.filter_add,
        Multiset.card_add, Multiset.filter_singleton, ite_eq_right (by omega : ¬ k < p - 1),
        Multiset.filter_eq_nil.mpr (fun x hx ↦ by rw [(Multiset.mem_replicate.mp hx).2]; omega)]
      simp
  have hsum : (Y2.conjugate.parts.map (fun x : ℕ ↦ x ^ 2)).sum =
      ∑ k ∈ Finset.range (p + N - 1), (Y2.parts.filter (k < ·)).card ^ 2 :=
    Y2.sum_map_conjugate_parts (· ^ 2) (by norm_num) hle
  have hs1 : ∑ k ∈ Finset.Ico 1 (p - 1), (Y2.parts.filter (k < ·)).card ^ 2 = p - 2 := by
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hflt1 k hk]]
    simp [Nat.sub_sub]
  have hs2 : ∑ k ∈ Finset.Ico (p - 1) (p + N - 1), (Y2.parts.filter (k < ·)).card ^ 2 = 0 := by
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hflt2 k hk]]
    simp
  rw [hsum, hrange, Finset.sum_insert h0not, Finset.sum_union hdisj, hflt0, hs1, hs2, add_zero]
  push_cast; ring

private theorem cCentralChargeIR_cast {p M₁ M₂ : ℕ} (hM : M₁ = M₂) (P : Nat.Partition M₁) :
    cCentralChargeIR p M₁ M₁ P = cCentralChargeIR p M₂ M₂ (hM ▸ P) := by
  subst hM; rfl

private theorem aCentralChargeIR_cast {p M₁ M₂ : ℕ} (hM : M₁ = M₂) (P : Nat.Partition M₁) :
    aCentralChargeIR p M₁ M₁ P = aCentralChargeIR p M₂ M₂ (hM ▸ P) := by
  subst hM; rfl

private theorem sum_sq_conjugate_cast {M₁ M₂ : ℕ} (hM : M₁ = M₂) (P : Nat.Partition M₁) :
    ((hM ▸ P : Nat.Partition M₂).conjugate.parts.map (fun x : ℕ ↦ x ^ 2)).sum =
      (P.conjugate.parts.map (fun x : ℕ ↦ x ^ 2)).sum := by
  subst hM; rfl

/-- **Type II vs Type I UV central charge $c$ equivalence** (`eq:typeItypeIIeq`, L2388): for
`2 ≤ p` and `1 ≤ N`, `cCentralChargeUV p (N - 1) N` equals `cCentralChargeIR` of
$D_p(\mathfrak{sl}_{p+N-1}, [p - 1, 1^N])$. -/
theorem cCentralChargeUV_typeII_eq_typeI {p N : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N) :
    cCentralChargeUV p (N - 1) N =
      cCentralChargeIR p ((N - (N - 1)) * p + (N - 1)) ((N - (N - 1)) * p + (N - 1))
        (higgsPartitionR2 p (N - 1) N hp (Nat.sub_le N 1)) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : (N - (N - 1)) * p + (N - 1) = p + N - 1 := by
    rw [show N - (N - 1) = 1 by omega, one_mul]; omega
  have hR2eq : higgsPartitionR2 p (N - 1) N hp (Nat.sub_le N 1) =
      higgsPartitionR1 p (N - 1) N hp (Nat.sub_le N 1) (TauCeti.Nat.Partition.ones N) :=
    Nat.Partition.ext (by simp [higgsPartitionR2_parts, higgsPartitionR1_parts,
      TauCeti.Nat.Partition.ones_parts])
  have hst := shapereTachikawa_landscapeReduction (b := N - 1) hp (Nat.sub_le N 1)
    (TauCeti.Nat.Partition.ones N)
  rw [← hR2eq, ← two_mul_aUV_sub_cUV, ← two_mul_aIR_sub_cIR] at hst
  have h1 := c_sub_a_UV_typeII hp hN
  have h2 := c_sub_a_IR_typeI (by omega : 1 ≤ p) (by omega : 1 ≤ p + N - 1)
    (hsub ▸ higgsPartitionR2 p (N - 1) N hp (Nat.sub_le N 1))
  have hgcd : Nat.gcd p (p + N - 1) = Nat.gcd p (N - 1) := by
    rw [show p + N - 1 = (N - 1) + p by omega, Nat.gcd_add_self_right]
  have hsq : (((((hsub ▸ higgsPartitionR2 p (N - 1) N hp (Nat.sub_le N 1)) :
      Nat.Partition (p + N - 1)).conjugate.parts.map (· ^ 2)).sum : ℕ) : ℚ) =
      ((N + 1 : ℕ) : ℚ) ^ 2 + ((p - 2 : ℕ) : ℚ) := by
    rw [sum_sq_conjugate_cast hsub _]
    exact sum_sq_conjugate_higgsPartitionR2 hp hN
  rw [hgcd, hsq] at h2
  have hN1 : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := Nat.cast_sub hN
  have hp2 : ((p - 2 : ℕ) : ℚ) = (p : ℚ) - 2 := Nat.cast_sub hp
  have hN1p : ((p + N - 1 : ℕ) : ℚ) = (p : ℚ) + (N : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hca : cCentralChargeUV p (N - 1) N - aCentralChargeUV p (N - 1) N =
      cCentralChargeIR p ((N - (N - 1)) * p + (N - 1)) ((N - (N - 1)) * p + (N - 1))
          (higgsPartitionR2 p (N - 1) N hp (Nat.sub_le N 1)) -
        aCentralChargeIR p ((N - (N - 1)) * p + (N - 1)) ((N - (N - 1)) * p + (N - 1))
          (higgsPartitionR2 p (N - 1) N hp (Nat.sub_le N 1)) := by
    rw [cCentralChargeIR_cast hsub _, aCentralChargeIR_cast hsub _]
    have h48 : 48 * (cCentralChargeUV p (N - 1) N - aCentralChargeUV p (N - 1) N) =
        48 * (cCentralChargeIR p (p + N - 1) (p + N - 1)
            (hsub ▸ higgsPartitionR2 p (N - 1) N hp (Nat.sub_le N 1)) -
          aCentralChargeIR p (p + N - 1) (p + N - 1)
            (hsub ▸ higgsPartitionR2 p (N - 1) N hp (Nat.sub_le N 1))) := by
      rw [h1, h2, hN1, hp2, hN1p, Nat.cast_add, Nat.cast_one]; field_simp; ring
    linarith
  linarith

/-- **Type II vs Type I UV central charge $a$ equivalence** (`eq:typeItypeIIeq`, L2388). -/
theorem aCentralChargeUV_typeII_eq_typeI {p N : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N) :
    aCentralChargeUV p (N - 1) N =
      aCentralChargeIR p ((N - (N - 1)) * p + (N - 1)) ((N - (N - 1)) * p + (N - 1))
        (higgsPartitionR2 p (N - 1) N hp (Nat.sub_le N 1)) := by
  have hR2eq : higgsPartitionR2 p (N - 1) N hp (Nat.sub_le N 1) =
      higgsPartitionR1 p (N - 1) N hp (Nat.sub_le N 1) (TauCeti.Nat.Partition.ones N) :=
    Nat.Partition.ext (by simp [higgsPartitionR2_parts, higgsPartitionR1_parts,
      TauCeti.Nat.Partition.ones_parts])
  have hc := cCentralChargeUV_typeII_eq_typeI hp hN
  have hst := shapereTachikawa_landscapeReduction (b := N - 1) hp (Nat.sub_le N 1)
    (TauCeti.Nat.Partition.ones N)
  rw [← hR2eq, ← two_mul_aUV_sub_cUV, ← two_mul_aIR_sub_cIR] at hst
  linarith

/-- **Type II vs Type I IR central charge $c$ equivalence with $H_{\mathrm{free}}$**
(`eq:typeItypeIIeq`, L2388--2395): for all `2 ≤ p`, `1 ≤ N`, and any partition
`Y : Nat.Partition N`,
`cCentralChargeIR p (N - 1) N Y = cCentralChargeIR p (p+N-1) (p+N-1) [(p-1), Y] + H_free / 12`. -/
theorem cCentralChargeIR_typeII_eq {p N : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N) (Y : Nat.Partition N) :
    cCentralChargeIR p (N - 1) N Y =
      cCentralChargeIR p ((N - (N - 1)) * p + (N - 1)) ((N - (N - 1)) * p + (N - 1))
          (higgsPartitionR1 p (N - 1) N hp (Nat.sub_le N 1) Y) +
        (hFreeFormula p (N - 1) N Y : ℚ) / 12 := by
  have hst := shapereTachikawa_landscapeReduction (b := N - 1) hp (Nat.sub_le N 1) Y
  have hUVc := cCentralChargeUV_typeII_eq_typeI hp hN
  have hUVa := aCentralChargeUV_typeII_eq_typeI hp hN
  have hR2 := aIR_sub_cIR_eq p ((N - (N - 1)) * p + (N - 1)) ((N - (N - 1)) * p + (N - 1))
    (higgsPartitionR2 p (N - 1) N hp (Nat.sub_le N 1))
  have hng : (ngCount (higgsPartitionR1 p (N - 1) N hp (Nat.sub_le N 1) Y) : ℚ) -
      (ngCount (higgsPartitionR2 p (N - 1) N hp (Nat.sub_le N 1)) : ℚ) - (ngCount Y : ℚ) =
      (hFreeFormula p (N - 1) N Y : ℚ) := by
    exact_mod_cast hFree_eq_ngCount_diff p (N - 1) N hp (Nat.sub_le N 1) Y
  rw [cCentralChargeIR_def, cCentralChargeIR_def]
  linarith

/-- **Type II vs Type I IR central charge $a$ equivalence with $H_{\mathrm{free}}$**
(`eq:typeItypeIIeq`, L2388--2395): for all `2 ≤ p`, `1 ≤ N`, and any partition
`Y : Nat.Partition N`,
`aCentralChargeIR p (N - 1) N Y = aCentralChargeIR p (p+N-1) (p+N-1) [(p-1), Y] + H_free / 24`. -/
theorem aCentralChargeIR_typeII_eq {p N : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N) (Y : Nat.Partition N) :
    aCentralChargeIR p (N - 1) N Y =
      aCentralChargeIR p ((N - (N - 1)) * p + (N - 1)) ((N - (N - 1)) * p + (N - 1))
          (higgsPartitionR1 p (N - 1) N hp (Nat.sub_le N 1) Y) +
        (hFreeFormula p (N - 1) N Y : ℚ) / 24 := by
  have hc := cCentralChargeIR_typeII_eq hp hN Y
  have hst := shapereTachikawa_landscapeReduction (b := N - 1) hp (Nat.sub_le N 1) Y
  rw [← two_mul_aIR_sub_cIR, ← two_mul_aIR_sub_cIR] at hst
  linarith

/-- **Empty-puncture Type II equivalence chain** (L2399--2403): for `1 ≤ N` and `N < p`,
$D_p^{N-1}(\mathfrak{sl}_N, [N])$, $D_p(\mathfrak{sl}_{p+N-1}, [p - 1, N])$, and
$D_p(\mathfrak{sl}_{p-N+1}, [p - N, 1])$ share identical Coulomb branch spectra, conformal
central charges $(c, a)$, and total manifest flavour ranks, with `H_free = 0`. -/
theorem equiv_typeII_emptyPuncture {p N : ℕ} (hN : 1 ≤ N) (hNp : N < p) :
    let Y1 := Nat.Partition.indiscrete N
    let Y2 := higgsPartitionR1 p (N - 1) N (by omega) (Nat.sub_le N 1) Y1
    let N2 := (N - (N - 1)) * p + (N - 1)
    let Y3 : Nat.Partition (p - N + 1) :=
      { parts := {p - N, 1}
        parts_pos := fun {y} hy ↦ by
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
          omega
        parts_sum := by simp }
    hFreeFormula p (N - 1) N Y1 = 0 ∧
      coulombSpectrum p (N - 1) N Y1 = coulombSpectrum p N2 N2 Y2 ∧
      coulombSpectrum p (N - 1) N Y1 = coulombSpectrum p (p - N + 1) (p - N + 1) Y3 ∧
      cCentralChargeIR p (N - 1) N Y1 = cCentralChargeIR p N2 N2 Y2 ∧
      cCentralChargeIR p (N - 1) N Y1 = cCentralChargeIR p (p - N + 1) (p - N + 1) Y3 ∧
      aCentralChargeIR p (N - 1) N Y1 = aCentralChargeIR p N2 N2 Y2 ∧
      aCentralChargeIR p (N - 1) N Y1 = aCentralChargeIR p (p - N + 1) (p - N + 1) Y3 ∧
      manifestFlavourRank p (N - 1) N Y1 = manifestFlavourRank p N2 N2 Y2 ∧
      manifestFlavourRank p (N - 1) N Y1 = manifestFlavourRank p (p - N + 1) (p - N + 1) Y3 := by
  intro Y1 Y2 N2 Y3
  have hp2 : 2 ≤ p := by omega
  have hY1_le : ∀ y ∈ Y1.parts, y ≤ p - 1 := fun y hy ↦ by
    rw [Nat.Partition.indiscrete_parts (by omega), Multiset.mem_singleton] at hy; omega
  have hfree : hFreeFormula p (N - 1) N Y1 = 0 := hFreeFormula_of_le p (N - 1) N Y1 hY1_le
  have hY2_lt : ∀ y ∈ Y2.parts, y < p := fun y hy ↦ by
    dsimp only [Y2] at hy
    rw [higgsPartitionR1_parts, Multiset.mem_add] at hy
    rcases hy with h | h
    · rw [(Multiset.mem_replicate.mp h).2]; omega
    · have := hY1_le y h; omega
  have hN2_pos : 0 < N2 := by
    have hbN1 : N - (N - 1) = 1 := by omega
    dsimp only [N2]; rw [hbN1]; omega
  have hcomp_size : p * Y2.parts.card - N2 = p - N + 1 := by
    have hbN1 : N - (N - 1) = 1 := by omega
    dsimp only [Y2, N2]
    rw [higgsPartitionR1_parts, hbN1, Multiset.replicate_one, Multiset.card_add,
      Multiset.card_singleton, Nat.Partition.indiscrete_parts (by omega),
      Multiset.card_singleton]; omega
  have hcomp_parts : (complementPartition p Y2 hY2_lt).parts = Y3.parts := by
    have hbN1 : N - (N - 1) = 1 := by omega
    dsimp only [Y2, Y3]
    rw [complementPartition_parts, higgsPartitionR1_parts, hbN1, Multiset.replicate_one,
      Nat.Partition.indiscrete_parts (by omega), Multiset.map_add, Multiset.map_singleton,
      Multiset.map_singleton, show p - (p - 1) = 1 by omega, add_comm, Multiset.singleton_add,
      Multiset.insert_eq_cons]
  have hcast : ∀ {M₁ M₂ : ℕ} (hM : M₁ = M₂) (P₁ : Nat.Partition M₁) (P₂ : Nat.Partition M₂),
      P₁.parts = P₂.parts →
      coulombSpectrum p M₁ M₁ P₁ = coulombSpectrum p M₂ M₂ P₂ ∧
        cCentralChargeIR p M₁ M₁ P₁ = cCentralChargeIR p M₂ M₂ P₂ ∧
        aCentralChargeIR p M₁ M₁ P₁ = aCentralChargeIR p M₂ M₂ P₂ ∧
        manifestFlavourRank p M₁ M₁ P₁ = manifestFlavourRank p M₂ M₂ P₂ := by
    rintro M₁ _ rfl P₁ P₂ hp'
    obtain rfl := Nat.Partition.ext hp'
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hcomp_gcd : Nat.gcd (p - N + 1) p = Nat.gcd N2 p := by
    have h1 : p * Y2.parts.card - N2 = p - N + 1 := hcomp_size
    rw [← h1]
    exact (Nat.gcd_comm _ p).trans ((gcd_p_sub_mul_card Y2 fun y hy ↦ (hY2_lt y hy).le).trans
      (Nat.gcd_comm p N2))
  have hcb12 := (coulombSpectrum_landscapeReduction (b := N - 1) hp2 (Nat.sub_le N 1) Y1).symm
  have hc12 := cCentralChargeIR_typeII_eq hp2 hN Y1
  have ha12 := aCentralChargeIR_typeII_eq hp2 hN Y1
  rw [hfree, Nat.cast_zero, zero_div, add_zero] at hc12 ha12
  obtain ⟨hcbC, hcC, haC, _⟩ := hcast hcomp_size (complementPartition p Y2 hY2_lt) Y3 hcomp_parts
  have hcb23 := (coulombSpectrum_complementPartition (by omega) Y2 hY2_lt).trans hcbC
  have hc23 := (cCentralChargeIR_complementPartition (by omega) hN2_pos Y2 hY2_lt).trans hcC
  have ha23 := (aCentralChargeIR_complementPartition (by omega) hN2_pos Y2 hY2_lt).trans haC
  have hflv12 := (manifestFlavourRank_landscapeReduction hp2 hN (Nat.sub_le N 1) Y1).symm
  have hflv23 : manifestFlavourRank p N2 N2 Y2 =
      manifestFlavourRank p (p - N + 1) (p - N + 1) Y3 := by
    have hcard2 : Y2.parts.card = 2 := by
      have hbN1 : N - (N - 1) = 1 := by omega
      dsimp only [Y2]
      rw [higgsPartitionR1_parts, hbN1, Multiset.replicate_one, Multiset.card_add,
        Multiset.card_singleton, Nat.Partition.indiscrete_parts (by omega),
        Multiset.card_singleton]
    have hcard3 : Y3.parts.card = 2 := by dsimp only [Y3]; simp
    rw [manifestFlavourRank_def, manifestFlavourRank_def, irregFlavourRank_typeI,
      irregFlavourRank_typeI, regPunctureFlavourRank_eq_card_sub_one,
      regPunctureFlavourRank_eq_card_sub_one, hcard2, hcard3, hcomp_gcd]
  exact ⟨hfree, hcb12, hcb12.trans hcb23, hc12, hc12.trans hc23, ha12, ha12.trans ha23, hflv12,
    hflv12.trans hflv23⟩

end TypeIIReduction

end Papers.arxiv_2311_12123
