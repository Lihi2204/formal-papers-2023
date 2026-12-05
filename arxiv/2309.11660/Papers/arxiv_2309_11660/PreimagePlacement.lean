module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John C. Mayer, Michael J. Moorman, Gabriel
   B. Quijano, Matthew C. Williams, "Counting Rotational Sets for Laminations of the Unit Disk
   from First Principles", arXiv:2309.11660, https://arxiv.org/abs/2309.11660v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11660.PlacementModel

/-!
# Inverse Preimage Extraction and Placement Bijection (`arXiv:2309.11660`)

Constructs the inverse map `rotationalSetToPlacement` extracting the multiset of non-principal
zero-preimage gap indices from any rotational set `P ∈ rotationalSets d p q k`, establishes the
explicit bijection `rotationalSetsEquivValidPlacements`, and proves the sharp bounds on the number
of occupied intra-group gaps.

## Main declarations

- `totalPreimageGapCount`, `preimageGapCount`: multiplicity of zero-preimages (respectively
  non-principal zero-preimages) of `circleMulMap d` lying in gap `g : Fin (q * k + 1)` of `P`.
- `rotationalSetToMultiset`, `rotationalSetToPlacement`: canonical extraction of the size-`(d - 2)`
  gap multiset from `P ∈ rotationalSets d p q k`.
- `rotationalSetsEquivValidPlacements`, `card_rotationalSets_eq_card_validPlacements`: explicit
  bijection `rotationalSets d p q k ≃ validPlacements d q k` and `|\mathcal{B}| = |P|`.
- `intraGaps`, `card_intraGaps`, `card_intraSupport_bounds`,
  `exists_validPlacement_card_intraSupport`: sharp bounds `k - 1 ≤ i ≤ min (q * (k - 1)) (d - 2)`
  on the number of occupied intra-group gaps.

## Source correspondence

- `main.tex` (`arXiv:2309.11660v1`):
  - Section 2 (Definition 19, intra-group gaps) & Section 3.1 (Theorem 21 `\label{count}`,
    Lemma 22): `preimageGapCount`, `rotationalSetsEquivValidPlacements`,
    `card_rotationalSets_eq_card_validPlacements`, `intraGaps`.
  - Section 3.1 (Lemma 23, range of $i$, and cardinality of $\psi$): `card_intraGaps`,
    `card_intraSupport_bounds`, `exists_validPlacement_card_intraSupport`.

## Formalization Notes

- Because multiple preimages of `0` may occupy the same gap, `rotationalSetToPlacement` produces
  a multiset (`Sym (Fin (q * k + 1)) (d - 2)`) rather than a subset; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_11660

open Dynamics Function Set

section PreimageExtraction

private lemma mod_add_cancel {a N : ℕ} (ha : a < N) (c : ℕ) :
    (a + c + (N - c % N)) % N = a := by
  have hlt := Nat.mod_lt c (lt_of_le_of_lt (Nat.zero_le a) ha)
  have hz : (c + (N - c % N)) % N = 0 := by
    nth_rw 1 [← Nat.div_add_mod c N]
    rw [add_assoc, Nat.add_sub_cancel' hlt.le,
      show N * (c / N) + N = N * (c / N + 1) by ring, Nat.mul_mod_right]
  rw [Nat.add_assoc, Nat.add_mod, hz, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ha]

private lemma shift_fin_bijective {N : ℕ} (hN : 0 < N) (c : ℕ) :
    Function.Bijective (fun j : Fin N ↦ (⟨(j.1 + c) % N, Nat.mod_lt _ hN⟩ : Fin N)) := by
  refine Finite.injective_iff_bijective.mp fun a b hab ↦ Fin.ext ?_
  have heq := congrArg Fin.val hab; dsimp only at heq
  rw [← mod_add_cancel a.isLt c, ← mod_add_cancel b.isLt c]
  conv_lhs => rw [Nat.add_mod, heq, ← Nat.add_mod]

private lemma add_mul_mod_mul {i r p q k : ℕ} (hq : 0 < q) (hr : r < k) :
    (i * k + r + p * k) % (q * k) = ((i + p) % q) * k + r := by
  rw [show i * k + r + p * k = (i + p) * k + r by ring]
  conv_lhs => rw [← Nat.div_add_mod (i + p) q]
  rw [Nat.add_mul, mul_assoc q, Nat.add_assoc,
    show q * ((i + p) / q * k) = (q * k) * ((i + p) / q) by ring, Nat.mul_add_mod_self_left]
  exact Nat.mod_eq_of_lt (by nlinarith [Nat.mod_lt (i + p) hq])

/-- Count of nonzero zero-preimages `{m / d : 1 ≤ m < d}` lying in gap `g` of `P`. -/
noncomputable def totalPreimageGapCount (d q k : ℕ) (P : Finset UnitAddCircle)
    (g : Fin (q * k + 1)) : ℕ :=
  let := Classical.decEq (Finset UnitAddCircle)
  ((Finset.Ico 1 d).filter
    (fun m : ℕ ↦ gapIndexOf P (((m : ℝ) / d : ℝ) : UnitAddCircle) = g.1)).card

/-- Definitional unfolding of `totalPreimageGapCount`. -/
lemma totalPreimageGapCount_def (d q k : ℕ) (P : Finset UnitAddCircle) (g : Fin (q * k + 1)) :
    totalPreimageGapCount d q k P g =
      ((Finset.Ico 1 d).filter
        (fun m : ℕ ↦ gapIndexOf P (((m : ℝ) / d : ℝ) : UnitAddCircle) = g.1)).card := by
  rfl

/-- Count of non-principal zero-preimages in gap `g` of `P`, subtracting `1` from the
principal gap index `principalGapIndex p q k`. -/
noncomputable def preimageGapCount (d p q k : ℕ) (P : Finset UnitAddCircle)
    (g : Fin (q * k + 1)) : ℕ :=
  totalPreimageGapCount d q k P g - if g.1 = principalGapIndex p q k then 1 else 0

/-- Definitional unfolding of `preimageGapCount`. -/
lemma preimageGapCount_def (d p q k : ℕ) (P : Finset UnitAddCircle) (g : Fin (q * k + 1)) :
    preimageGapCount d p q k P g =
      totalPreimageGapCount d q k P g - if g.1 = principalGapIndex p q k then 1 else 0 := by
  rfl

/-- Gap multiset of non-principal zero-preimages extracted from `P`. -/
noncomputable def rotationalSetToMultiset (d p q k : ℕ) (P : Finset UnitAddCircle) :
    Multiset (Fin (q * k + 1)) :=
  Finset.univ.sum fun g : Fin (q * k + 1) ↦
    Multiset.replicate (preimageGapCount d p q k P g) g

/-- Definitional unfolding of `rotationalSetToMultiset`. -/
lemma rotationalSetToMultiset_def (d p q k : ℕ) (P : Finset UnitAddCircle) :
    rotationalSetToMultiset d p q k P =
      Finset.univ.sum fun g : Fin (q * k + 1) ↦
        Multiset.replicate (preimageGapCount d p q k P g) g := by
  rfl

private lemma principalGapIndex_lt_succ (p q k : ℕ) : principalGapIndex p q k < q * k + 1 :=
  Nat.lt_succ_of_le (principalGapIndex_le p q k)

private lemma totalPreimageGapCount_principal_pos {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) :
    1 ≤ totalPreimageGapCount d q k P
      ⟨principalGapIndex p q k, principalGapIndex_lt_succ p q k⟩ := by
  have hd_pos : 0 < d := zero_lt_one.trans hP.one_lt_degree
  obtain ⟨z, hmz, hzgap⟩ := exists_isPrincipalPreimageZero hP
  have hg := principalGapIndex_le p q k
  rw [← hP.card_eq] at hg
  obtain ⟨hz0, _, hgap⟩ := (mem_gapArc_iff_gapIndexOf hg z).mp hzgap
  obtain ⟨m, hm⟩ := (circleMulMap_eq_zero_iff hd_pos z).mp hmz
  have hm0 : 0 < m.1 := Nat.pos_of_ne_zero fun h0 ↦ hz0 (by rw [hm, h0]; simp)
  rw [totalPreimageGapCount_def]
  refine Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨m.1, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hm0, m.isLt⟩, ?_⟩⟩)
  rw [← hm, hgap]

private lemma sum_totalPreimageGapCount {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) :
    ∑ g : Fin (q * k + 1), totalPreimageGapCount d q k P g = d - 1 := by
  simp_rw [totalPreimageGapCount_def]
  have hpart := (Finset.card_eq_sum_card_fiberwise (s := Finset.Ico (1 : ℕ) d) (t := Finset.univ)
    (f := fun m : ℕ ↦ (⟨gapIndexOf P (((m : ℝ) / d : ℝ) : UnitAddCircle),
      Nat.lt_succ_of_le (hP.card_eq ▸ gapIndexOf_le_card P _)⟩ : Fin (q * k + 1)))
    (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [Nat.card_Ico] at hpart
  convert hpart using 1
  refine Finset.sum_congr rfl fun g _ ↦ congrArg Finset.card ?_
  ext m
  simp [Fin.ext_iff]

private lemma totalPreimageGapCount_eq_sum_sub {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) :
    ∑ g : Fin (q * k + 1), preimageGapCount d p q k P g = d - 2 := by
  have hd := hP.one_lt_degree
  let g₀ : Fin (q * k + 1) := ⟨principalGapIndex p q k, principalGapIndex_lt_succ p q k⟩
  have h1 : ∀ g : Fin (q * k + 1),
      preimageGapCount d p q k P g + (if g.1 = principalGapIndex p q k then 1 else 0) =
        totalPreimageGapCount d q k P g := fun g ↦ by
    rw [preimageGapCount_def]
    by_cases heq : g.1 = principalGapIndex p q k
    · have hg_eq : g = g₀ := Fin.ext heq
      subst hg_eq
      split_ifs
      exact Nat.sub_add_cancel (totalPreimageGapCount_principal_pos hP)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]; omega
  have hsum := Finset.sum_congr rfl fun g (_ : g ∈ Finset.univ) ↦ h1 g
  rw [Finset.sum_add_distrib, sum_totalPreimageGapCount hP] at hsum
  have h1sum : ∑ g : Fin (q * k + 1), (if g.1 = principalGapIndex p q k then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single g₀]
    · simp [g₀]
    · intro g _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hne
    · intro hnot; exact (hnot (Finset.mem_univ g₀)).elim
  omega

/-- Extraction of a valid size-`(d - 2)` placement `Sym (Fin (q * k + 1)) (d - 2)` from any
rotational set `P` (guarded with a default element outside `rotationalSets d p q k`). -/
noncomputable def rotationalSetToPlacement (d p q k : ℕ) (P : Finset UnitAddCircle) :
    Sym (Fin (q * k + 1)) (d - 2) :=
  let := Classical.decPred (· ∈ rotationalSets d p q k)
  if h : P ∈ rotationalSets d p q k then
    ⟨rotationalSetToMultiset d p q k P, by
      rw [rotationalSetToMultiset_def, Multiset.card_sum]
      simp_rw [Multiset.card_replicate]
      exact totalPreimageGapCount_eq_sum_sub ((mem_rotationalSets_iff d p q k P).mp h)⟩
  else
    Sym.replicate (d - 2) ⟨0, Nat.zero_lt_succ _⟩

private lemma multiset_count_rotationalSetToMultiset (d p q k : ℕ) (P : Finset UnitAddCircle)
    (g : Fin (q * k + 1)) :
    Multiset.count g (rotationalSetToMultiset d p q k P) = preimageGapCount d p q k P g := by
  rw [rotationalSetToMultiset_def, Multiset.count_sum']
  simp_rw [Multiset.count_replicate]
  rw [Finset.sum_eq_single g]
  · simp
  · intro h _ hne; exact ite_eq_right_iff.mpr fun heq ↦ absurd heq hne
  · intro hnot; exact (hnot (Finset.mem_univ g)).elim

private lemma count_rotationalSetToPlacement {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : P ∈ rotationalSets d p q k) (g : Fin (q * k + 1)) :
    Multiset.count g (rotationalSetToPlacement d p q k P).val = preimageGapCount d p q k P g := by
  simp only [rotationalSetToPlacement, hP, ↓reduceDIte, multiset_count_rotationalSetToMultiset]

private lemma exists_preimage_gapIndexOf_mod_eq {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) (r : Fin k) (hr : r.1 ≠ 0) :
    ∃ m ∈ Finset.Ico (1 : ℕ) d, gapIndexOf P (((m : ℝ) / d : ℝ) : UnitAddCircle) % k = r.1 := by
  have hd := hP.one_lt_degree
  have hd_pos : 0 < d := zero_lt_one.trans hd
  have hcard := hP.card_eq
  have hr_lt := r.isLt
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hP.period_pos) with hq1 | hq
  · have hq_eq : q = 1 := hq1.symm
    have hk_lt : r.1 < P.card := by rw [hcard, hq_eq, one_mul]; exact hr_lt
    have hk0_lt : r.1 - 1 < P.card := by omega
    let x_lo := spatialPoint P ⟨r.1 - 1, hk0_lt⟩
    let x_hi := spatialPoint P ⟨r.1, hk_lt⟩
    have hfix_lo : (circleMulMap d)^[1] x_lo = x_lo := by
      simpa [hq_eq] using hP.iterate_period_eq_self (spatialPoint_mem P ⟨r.1 - 1, hk0_lt⟩)
    have hfix_hi : (circleMulMap d)^[1] x_hi = x_hi := by
      simpa [hq_eq] using hP.iterate_period_eq_self (spatialPoint_mem P ⟨r.1, hk_lt⟩)
    obtain ⟨m₀, hm₀⟩ := (iterate_circleMulMap_eq_self_iff hd zero_lt_one x_lo).mp hfix_lo
    obtain ⟨m₁, hm₁⟩ := (iterate_circleMulMap_eq_self_iff hd zero_lt_one x_hi).mp hfix_hi
    have hxlo_eq : x_lo = (((m₀.1 : ℝ) / ((d - 1 : ℕ) : ℝ)) : UnitAddCircle) := by
      simpa [Nat.pow_one] using hm₀
    have hxhi_eq : x_hi = (((m₁.1 : ℝ) / ((d - 1 : ℕ) : ℝ)) : UnitAddCircle) := by
      simpa [Nat.pow_one] using hm₁
    have hm₀_lt : m₀.1 < d - 1 := by simpa [Nat.pow_one] using m₀.isLt
    have hm₁_lt : m₁.1 < d - 1 := by simpa [Nat.pow_one] using m₁.isLt
    have hcoord_lo : UnitAddCircle.coord x_lo = (m₀.1 : ℝ) / ((d - 1 : ℕ) : ℝ) := by
      rw [hxlo_eq]
      exact UnitAddCircle.coord_coe_of_mem_Ico
        ⟨by positivity, (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr hm₀_lt)⟩
    have hcoord_hi : UnitAddCircle.coord x_hi = (m₁.1 : ℝ) / ((d - 1 : ℕ) : ℝ) := by
      rw [hxhi_eq]
      exact UnitAddCircle.coord_coe_of_mem_Ico
        ⟨by positivity, (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr hm₁_lt)⟩
    have hm_lt : m₀.1 < m₁.1 := by
      have hclt : UnitAddCircle.coord x_lo < UnitAddCircle.coord x_hi :=
        (coord_spatialPoint_lt_iff P _ _).mpr (Fin.mk_lt_mk.mpr (by omega))
      rw [hcoord_lo, hcoord_hi, div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr (by omega))] at hclt
      exact Nat.cast_lt.mp hclt
    have hdig_lt : baseDigit d x_lo < baseDigit d x_hi := by
      have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simpa using Nat.cast_sub hd.le
      have hb0 : baseDigit d x_lo = m₀.1 := by
        rw [baseDigit_def, hcoord_lo, mul_div_assoc', Nat.floor_eq_iff (by positivity)]
        refine ⟨?_, ?_⟩
        · rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega)), hd1]; nlinarith
        · rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega)), hd1]
          have : (m₀.1 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hm₀_lt
          linarith
      have hb1 : baseDigit d x_hi = m₁.1 := by
        rw [baseDigit_def, hcoord_hi, mul_div_assoc', Nat.floor_eq_iff (by positivity)]
        refine ⟨?_, ?_⟩
        · rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega)), hd1]; nlinarith
        · rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega)), hd1]
          have : (m₁.1 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hm₁_lt
          linarith
      omega
    let m := baseDigit d x_hi
    have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hdig_lt
    have hm_d : m < d := baseDigit_lt hd_pos _
    let z : UnitAddCircle := (((m : ℝ) / d : ℝ) : UnitAddCircle)
    have hzc : UnitAddCircle.coord z = (m : ℝ) / d := coord_div_nat_coe hm_d
    have hd_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    have h1 : UnitAddCircle.coord x_lo < UnitAddCircle.coord z := by
      rw [hzc, lt_div_iff₀ hd_r, mul_comm]
      exact (Nat.floor_lt (mul_nonneg hd_r.le (UnitAddCircle.coord_nonneg _))).mp hdig_lt
    have h2_le : UnitAddCircle.coord z ≤ UnitAddCircle.coord x_hi := by
      rw [hzc, div_le_iff₀ hd_r, mul_comm]
      exact Nat.floor_le (mul_nonneg hd_r.le (UnitAddCircle.coord_nonneg _))
    have hgap : gapIndexOf P z = r.1 := le_antisymm
      ((gapIndexOf_le_iff P ⟨r.1, hk_lt⟩ z).mpr h2_le)
      ((le_gapIndexOf_iff (Nat.pos_of_ne_zero hr) hk_lt.le z).mpr h1)
    exact ⟨m, Finset.mem_Ico.mpr ⟨hm_pos, hm_d⟩,
      by dsimp only [z] at hgap; rw [hgap, Nat.mod_eq_of_lt hr_lt]⟩
  · have hidx : ∀ i : Fin q, i.1 * k + r.1 < P.card := fun i ↦ by
      rw [hcard]; nlinarith [i.isLt]
    let x_lo : Fin q → UnitAddCircle := fun i ↦
      spatialPoint P ⟨i.1 * k + (r.1 - 1), by have := hidx i; omega⟩
    let x_hi : Fin q → UnitAddCircle := fun i ↦ spatialPoint P ⟨i.1 * k + r.1, hidx i⟩
    let len : Fin q → ℝ := fun i ↦ UnitAddCircle.coord (x_hi i) - UnitAddCircle.coord (x_lo i)
    have hlen_pos : ∀ i : Fin q, 0 < len i := fun i ↦ by
      dsimp only [len, x_lo, x_hi]; rw [sub_pos, coord_spatialPoint_lt_iff, Fin.lt_def]
      dsimp only; omega
    let σ : Fin q → Fin q := fun i ↦ ⟨(i.1 + p) % q, Nat.mod_lt _ hP.period_pos⟩
    have hstep_len : ∀ i : Fin q,
        (baseDigit d (x_hi i) : ℝ) - (baseDigit d (x_lo i) : ℝ) =
          (d : ℝ) * len i - len (σ i) := fun i ↦ by
      have hm_lo : circleMulMap d (x_lo i) = x_lo (σ i) := by
        dsimp only [x_lo, σ]; rw [hP.shift]
        exact congrArg (spatialPoint P) (Fin.ext (by
          dsimp only; rw [hcard, add_mul_mod_mul hP.period_pos (by omega)]))
      have hm_hi : circleMulMap d (x_hi i) = x_hi (σ i) := by
        dsimp only [x_hi, σ]; rw [hP.shift]
        exact congrArg (spatialPoint P) (Fin.ext (by
          dsimp only; rw [hcard, add_mul_mod_mul hP.period_pos hr_lt]))
      have h1 := coord_mul_eq_baseDigit_add d (x_lo i)
      have h2 := coord_mul_eq_baseDigit_add d (x_hi i)
      rw [hm_lo] at h1; rw [hm_hi] at h2; dsimp only [len]; linarith
    have hsum_len : ∑ i : Fin q, len (σ i) = ∑ i : Fin q, len i :=
      Fintype.sum_bijective σ (shift_fin_bijective hP.period_pos p) _ _ fun _ ↦ rfl
    have hsum_pos : 0 < ∑ i : Fin q,
        ((baseDigit d (x_hi i) : ℝ) - (baseDigit d (x_lo i) : ℝ)) := by
      simp_rw [hstep_len, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_len]
      have hs_pos : 0 < ∑ i : Fin q, len i := Finset.sum_pos (fun i _ ↦ hlen_pos i)
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hP.period_pos⟩⟩)
      have hd_gt : (1 : ℝ) < d := Nat.one_lt_cast.mpr hd; nlinarith
    obtain ⟨i, hi_dig⟩ : ∃ i : Fin q, baseDigit d (x_lo i) < baseDigit d (x_hi i) := by
      by_contra hnot; push Not at hnot
      have hle0 : ∑ i : Fin q, ((baseDigit d (x_hi i) : ℝ) - (baseDigit d (x_lo i) : ℝ)) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ sub_nonpos.mpr (Nat.cast_le.mpr (hnot i))
      linarith
    let m := baseDigit d (x_hi i)
    have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hi_dig
    have hm_d : m < d := baseDigit_lt hd_pos _
    let z : UnitAddCircle := (((m : ℝ) / d : ℝ) : UnitAddCircle)
    have hzc : UnitAddCircle.coord z = (m : ℝ) / d := coord_div_nat_coe hm_d
    have hd_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    have h1 : UnitAddCircle.coord (x_lo i) < UnitAddCircle.coord z := by
      rw [hzc, lt_div_iff₀ hd_r, mul_comm]
      exact (Nat.floor_lt (mul_nonneg hd_r.le (UnitAddCircle.coord_nonneg _))).mp hi_dig
    have h2_le : UnitAddCircle.coord z ≤ UnitAddCircle.coord (x_hi i) := by
      rw [hzc, div_le_iff₀ hd_r, mul_comm]
      exact Nat.floor_le (mul_nonneg hd_r.le (UnitAddCircle.coord_nonneg _))
    have hi_lt := hidx i
    have hidx_eq : (⟨i.1 * k + r.1 - 1, by omega⟩ : Fin P.card) =
        ⟨i.1 * k + (r.1 - 1), by omega⟩ :=
      Fin.ext (Nat.add_sub_assoc (Nat.pos_of_ne_zero hr) _)
    have hgap : gapIndexOf P z = i.1 * k + r.1 := le_antisymm
      ((gapIndexOf_le_iff P ⟨i.1 * k + r.1, hi_lt⟩ z).mpr h2_le)
      ((le_gapIndexOf_iff (Nat.add_pos_right _ (Nat.pos_of_ne_zero hr)) hi_lt.le z).mpr
        (by rw [hidx_eq]; exact h1))
    exact ⟨m, Finset.mem_Ico.mpr ⟨hm_pos, hm_d⟩,
      by dsimp only [z] at hgap; rw [hgap, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt]⟩

/-- For every `P ∈ rotationalSets d p q k`, `rotationalSetToPlacement d p q k P` belongs to
`validPlacements d q k`. -/
theorem rotationalSetToPlacement_mem_validPlacements {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : P ∈ rotationalSets d p q k) :
    rotationalSetToPlacement d p q k P ∈ validPlacements d q k := by
  classical
  have hP' := (mem_rotationalSets_iff d p q k P).mp hP
  rw [mem_validPlacements_iff]
  intro r hr
  obtain ⟨m, hm, hmod⟩ := exists_preimage_gapIndexOf_mod_eq hP' r hr
  let g : Fin (q * k + 1) :=
    ⟨gapIndexOf P (((m : ℝ) / d : ℝ) : UnitAddCircle),
      Nat.lt_succ_of_le (hP'.card_eq ▸ gapIndexOf_le_card P _)⟩
  refine ⟨g, ?_, hmod⟩
  change g ∈ (rotationalSetToPlacement d p q k P).val
  rw [← Multiset.count_pos, count_rotationalSetToPlacement hP g, preimageGapCount_def]
  have hne_prin : g.1 ≠ principalGapIndex p q k := fun heq ↦ by
    have : g.1 % k = 0 := by rw [heq, principalGapIndex_def, Nat.mul_mod_left]
    exact hr (hmod.symm.trans this)
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_prin), Nat.sub_zero,
    totalPreimageGapCount_def, Finset.card_pos]
  exact ⟨m, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩

end PreimageExtraction

section PlacementBijection

private lemma cumDigit_rotationalSetToPlacement {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : P ∈ rotationalSets d p q k) (j : Fin (q * k)) :
    cumDigit p q k (rotationalSetToPlacement d p q k P) j =
      baseDigit d (spatialPoint P
        ⟨j.1, lt_of_lt_of_eq j.isLt ((mem_rotationalSets_iff d p q k P).mp hP).card_eq.symm⟩) := by
  classical
  have hP' := (mem_rotationalSets_iff d p q k P).mp hP
  have hd_pos : 0 < d := zero_lt_one.trans hP'.one_lt_degree
  let j' : Fin P.card := ⟨j.1, lt_of_lt_of_eq j.isLt hP'.card_eq.symm⟩
  rw [baseDigit_spatialPoint_eq_card_filter_gapIndexOf hd_pos P j', cumDigit_def]
  have hmult : ∀ g : Fin (q * k + 1),
      gapMultiplicity p q k (rotationalSetToPlacement d p q k P) g =
        totalPreimageGapCount d q k P g := fun g ↦ by
    rw [gapMultiplicity_def]
    change Multiset.count g (rotationalSetToPlacement d p q k P).val +
      (if g.1 = principalGapIndex p q k then 1 else 0) = totalPreimageGapCount d q k P g
    rw [count_rotationalSetToPlacement hP g, preimageGapCount_def]
    by_cases heq : g.1 = principalGapIndex p q k
    · have hg₀ : g = ⟨principalGapIndex p q k, principalGapIndex_lt_succ p q k⟩ := Fin.ext heq
      subst hg₀
      split_ifs
      exact Nat.sub_add_cancel (totalPreimageGapCount_principal_pos hP')
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]; omega
  simp_rw [hmult]
  have hle_sum : ∑ g : Fin (q * k + 1),
      (if g.1 ≤ j.1 then totalPreimageGapCount d q k P g else 0) =
      ∑ g ∈ Finset.univ.filter (fun g : Fin (q * k + 1) ↦ g.1 ≤ j.1),
        totalPreimageGapCount d q k P g := by
    rw [Finset.sum_filter]
  rw [hle_sum]
  simp_rw [totalPreimageGapCount_def]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.Ico (1 : ℕ) d).filter
      (fun m : ℕ ↦ gapIndexOf P (((m : ℝ) / d : ℝ) : UnitAddCircle) ≤ j'.1))
    (t := Finset.univ.filter (fun g : Fin (q * k + 1) ↦ g.1 ≤ j.1))
    (f := fun m : ℕ ↦ (⟨gapIndexOf P (((m : ℝ) / d : ℝ) : UnitAddCircle),
      Nat.lt_succ_of_le (hP'.card_eq ▸ gapIndexOf_le_card P _)⟩ : Fin (q * k + 1)))
    (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩)
  rw [hpart]
  symm
  refine Finset.sum_congr rfl fun g hg ↦ congrArg Finset.card ?_
  ext m
  simp only [Finset.mem_filter]
  have hgj : g.1 ≤ j.1 := (Finset.mem_filter.mp hg).2
  constructor
  · rintro ⟨⟨hm_ico, _⟩, hfeq⟩
    exact ⟨hm_ico, congrArg Fin.val hfeq⟩
  · rintro ⟨hm_ico, hgeq⟩
    exact ⟨⟨hm_ico, hgeq ▸ hgj⟩, Fin.ext hgeq⟩

/-- Left inverse: reconstructing from `rotationalSetToPlacement` recovers `P`. -/
theorem placementToRotationalSet_rotationalSetToPlacement {d p q k : ℕ}
    {P : Finset UnitAddCircle} (hP : P ∈ rotationalSets d p q k) :
    placementToRotationalSet d p q k (rotationalSetToPlacement d p q k P) = P := by
  have hP' := (mem_rotationalSets_iff d p q k P).mp hP
  have hs := rotationalSetToPlacement_mem_validPlacements hP
  have hmem'' := placementToRotationalSet_mem_rotationalSets hP'.one_lt_degree hP'.period_pos
    hP'.orbits_pos hP'.coprime hs
  have hP'' := (mem_rotationalSets_iff d p q k _).mp hmem''
  conv_lhs => rw [← biUnion_rotationalOrbitSlice hP''.card_eq]
  conv_rhs => rw [← biUnion_rotationalOrbitSlice hP'.card_eq]
  refine Finset.biUnion_congr rfl fun m hm ↦ ?_
  have hm_lt := Finset.mem_range.mp hm
  refine eq_of_isRotationalOrbit_of_baseDigit_eq
    (isRotationalOrbit_rotationalOrbitSlice hP'' hm_lt)
    (isRotationalOrbit_rotationalOrbitSlice hP' hm_lt) fun i ↦ ?_
  have hslice_eq : ∀ {Q : Finset UnitAddCircle} (hQ : IsRotationalSet d p q k Q)
      (hcard_O : (rotationalOrbitSlice Q q k m).card = q) (r : Fin q),
      spatialPoint (rotationalOrbitSlice Q q k m) ⟨r.1, lt_of_lt_of_eq r.isLt hcard_O.symm⟩ =
        spatialPoint Q ⟨r.1 * k + m, by rw [hQ.card_eq]; nlinarith [r.isLt]⟩ := by
    intro Q hQ hcard_O r
    let O := rotationalOrbitSlice Q q k m
    let f : Fin O.card → UnitAddCircle := fun a ↦
      spatialPoint Q ⟨a.1 * k + m, by
        rw [hQ.card_eq]; have := lt_of_lt_of_eq a.isLt hcard_O; nlinarith⟩
    have hf_mono : StrictMono (fun a ↦ UnitAddCircle.coord (f a)) := fun a b hab ↦ by
      dsimp only [f]; rw [coord_spatialPoint_lt_iff, Fin.lt_def]
      nlinarith [show a.1 < b.1 from hab, hQ.orbits_pos]
    have hf_range : Set.range f = (O : Set UnitAddCircle) := by
      ext x; simp only [Set.mem_range, Finset.mem_coe, O, mem_rotationalOrbitSlice_iff]
      refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨j, hj_lt, hj_mod, hj_eq⟩ ↦ ?_⟩
      · have ha_q : a.1 < q := lt_of_lt_of_eq a.isLt hcard_O
        exact ⟨⟨a.1 * k + m, by rw [hQ.card_eq]; nlinarith⟩, by nlinarith,
          by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hm_lt], ha⟩
      · refine ⟨⟨j.1 / k, hcard_O.symm ▸ Nat.div_lt_of_lt_mul (mul_comm q k ▸ hj_lt)⟩, ?_⟩
        rw [← hj_eq]; exact congrArg (spatialPoint Q) (Fin.ext (by
          dsimp only [f]; rw [← hj_mod, mul_comm (j.1 / k) k, Nat.div_add_mod]))
    have hf_eq := eq_spatialPoint_of_strictMono_range hf_mono hf_range
    exact (congrFun hf_eq ⟨r.1, lt_of_lt_of_eq r.isLt hcard_O.symm⟩).symm
  have hO'' := card_rotationalOrbitSlice hm_lt hP''.card_eq
  have hO' := card_rotationalOrbitSlice hm_lt hP'.card_eq
  have h1 := hslice_eq hP'' hO'' i
  have h2 := hslice_eq hP' hO' i
  have hdig1 : baseDigit d (spatialPoint (rotationalOrbitSlice
      (placementToRotationalSet d p q k (rotationalSetToPlacement d p q k P)) q k m)
      ⟨i.1, hO''.symm ▸ i.isLt⟩) =
      cumDigit p q k (rotationalSetToPlacement d p q k P)
        ⟨i.1 * k + m, by nlinarith [i.isLt]⟩ := by
    convert congrArg (baseDigit d) h1 using 1
    rw [spatialPoint_placementToRotationalSet hP'.one_lt_degree hP'.period_pos hP'.orbits_pos
      hP'.coprime hs, baseDigit_placementPoint hP'.one_lt_degree hP'.period_pos hP'.orbits_pos
      hP'.coprime]
  have hdig2 : baseDigit d (spatialPoint (rotationalOrbitSlice P q k m) ⟨i.1, hO'.symm ▸ i.isLt⟩) =
      cumDigit p q k (rotationalSetToPlacement d p q k P)
        ⟨i.1 * k + m, by nlinarith [i.isLt]⟩ := by
    convert congrArg (baseDigit d) h2 using 1
    exact cumDigit_rotationalSetToPlacement hP ⟨i.1 * k + m, by nlinarith [i.isLt]⟩
  exact hdig1.trans hdig2.symm

/-- Right inverse: extracting from `placementToRotationalSet` recovers `s`. -/
theorem rotationalSetToPlacement_placementToRotationalSet {d p q k : ℕ} (hd : 1 < d) (hq : 0 < q)
    (hk : 0 < k) (hcop : Nat.Coprime p q) {s : Sym (Fin (q * k + 1)) (d - 2)}
    (hs : s ∈ validPlacements d q k) :
    rotationalSetToPlacement d p q k (placementToRotationalSet d p q k s) = s := by
  classical
  have hmem := placementToRotationalSet_mem_rotationalSets hd hq hk hcop hs
  let P := placementToRotationalSet d p q k s
  have hcum_eq : ∀ j : Fin (q * k),
      cumDigit p q k (rotationalSetToPlacement d p q k P) j = cumDigit p q k s j := fun j ↦ by
    rw [cumDigit_rotationalSetToPlacement hmem,
      spatialPoint_placementToRotationalSet hd hq hk hcop hs,
      baseDigit_placementPoint hd hq hk hcop s]
  have hmult_eq : ∀ g : Fin (q * k + 1),
      gapMultiplicity p q k (rotationalSetToPlacement d p q k P) g =
        gapMultiplicity p q k s g := fun g ↦ by
    have hqk : 0 < q * k := Nat.mul_pos hq hk
    rcases eq_or_ne g.1 0 with h0 | hpos
    · have hg0 : g = ⟨0, Nat.lt_succ_of_lt hqk⟩ := Fin.ext h0
      subst hg0
      have hz := hcum_eq ⟨0, hqk⟩
      rw [cumDigit_def, cumDigit_def] at hz
      have hsingle : ∀ u : Sym (Fin (q * k + 1)) (d - 2),
          (∑ x : Fin (q * k + 1), if x.1 ≤ 0 then gapMultiplicity p q k u x else 0) =
            gapMultiplicity p q k u ⟨0, Nat.lt_succ_of_lt hqk⟩ := fun u ↦ by
        rw [Finset.sum_eq_single ⟨0, Nat.lt_succ_of_lt hqk⟩]
        · simp
        · intro x _ hne
          exact ite_eq_right_iff.mpr fun hx ↦ absurd (Fin.ext (Nat.le_zero.mp hx)) hne
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      simpa only [hsingle] using hz
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ g.isLt) with hlt | hlast
      · have hsuc₁ := cumDigit_succ (p := p) (rotationalSetToPlacement d p q k P)
          ⟨g.1 - 1, by omega⟩ (by dsimp only; omega)
        have hsuc₂ := cumDigit_succ (p := p) s ⟨g.1 - 1, by omega⟩ (by dsimp only; omega)
        have hce₁ := hcum_eq ⟨g.1 - 1, by omega⟩
        have hce₂ := hcum_eq ⟨g.1, hlt⟩
        have hfin₁ : (⟨(⟨g.1 - 1, by omega⟩ : Fin (q * k)).1 + 1, by dsimp only; omega⟩ :
            Fin (q * k)) = ⟨g.1, hlt⟩ := Fin.ext (by dsimp only; omega)
        have hfin₂ : (⟨(⟨g.1 - 1, by omega⟩ : Fin (q * k)).1 + 1, by dsimp only; omega⟩ :
            Fin (q * k + 1)) = g := Fin.ext (by dsimp only; omega)
        rw [hfin₁] at hsuc₁ hsuc₂
        rw [hfin₂] at hsuc₁ hsuc₂
        omega
      · have hg_eq : g = ⟨q * k, Nat.lt_succ_self _⟩ := Fin.ext hlast
        subst hg_eq
        have hs₁ := sum_gapMultiplicity (p := p) hd (rotationalSetToPlacement d p q k P)
        have hs₂ := sum_gapMultiplicity (p := p) hd s
        have hsplit : ∀ u : Sym (Fin (q * k + 1)) (d - 2),
            ∑ x : Fin (q * k + 1), gapMultiplicity p q k u x =
              cumDigit p q k u ⟨q * k - 1, Nat.sub_lt hqk zero_lt_one⟩ +
                gapMultiplicity p q k u ⟨q * k, Nat.lt_succ_self _⟩ := fun u ↦ by
          rw [cumDigit_def]
          have hadd : ∀ x : Fin (q * k + 1),
              (if x.1 ≤ q * k - 1 then gapMultiplicity p q k u x else 0) +
                (if x = ⟨q * k, Nat.lt_succ_self _⟩ then gapMultiplicity p q k u x else 0) =
                gapMultiplicity p q k u x := fun x ↦ by
            by_cases hxeq : x = ⟨q * k, Nat.lt_succ_self _⟩
            · subst hxeq
              have hnot : ¬ (q * k ≤ q * k - 1) := by omega
              simp [hnot]
            · have hle : x.1 ≤ q * k - 1 := by
                have := x.isLt
                have hne : x.1 ≠ q * k := fun h ↦ hxeq (Fin.ext h)
                omega
              simp [hle, hxeq]
          have hsingle : gapMultiplicity p q k u ⟨q * k, Nat.lt_succ_self _⟩ =
              ∑ x : Fin (q * k + 1),
                if x = ⟨q * k, Nat.lt_succ_self _⟩ then gapMultiplicity p q k u x else 0 := by
            rw [Finset.sum_eq_single ⟨q * k, Nat.lt_succ_self _⟩]
            · simp
            · intro x _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
            · intro hnot; exact (hnot (Finset.mem_univ _)).elim
          rw [hsingle, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ (hadd x).symm
        rw [hsplit] at hs₁ hs₂
        have hce := hcum_eq ⟨q * k - 1, Nat.sub_lt hqk zero_lt_one⟩
        omega
  refine Subtype.ext (Multiset.ext.mpr fun g ↦ ?_)
  have hm := hmult_eq g
  simp only [gapMultiplicity_def] at hm
  exact Nat.add_right_cancel hm

/-- Explicit bijection between `rotationalSets d p q k` and `validPlacements d q k`. -/
noncomputable def rotationalSetsEquivValidPlacements {d p q k : ℕ} (hd : 1 < d) (hq : 0 < q)
    (hk : 0 < k) (hcop : Nat.Coprime p q) :
    (rotationalSets d p q k) ≃ (validPlacements d q k) where
  toFun P := ⟨rotationalSetToPlacement d p q k P.1,
    rotationalSetToPlacement_mem_validPlacements P.2⟩
  invFun s := ⟨placementToRotationalSet d p q k s.1,
    placementToRotationalSet_mem_rotationalSets hd hq hk hcop s.2⟩
  left_inv P := Subtype.ext (placementToRotationalSet_rotationalSetToPlacement P.2)
  right_inv s := Subtype.ext (rotationalSetToPlacement_placementToRotationalSet hd hq hk hcop s.2)

/-- Equicardinality of rotational sets and valid preimage placements (`|\mathcal{B}| = |P|`). -/
theorem card_rotationalSets_eq_card_validPlacements {d p q k : ℕ} (hd : 1 < d) (hq : 0 < q)
    (hk : 0 < k) (hcop : Nat.Coprime p q) :
    (rotationalSets d p q k).card = (validPlacements d q k).card := by
  simpa only [Fintype.card_coe] using
    Fintype.card_congr (rotationalSetsEquivValidPlacements hd hq hk hcop)

end PlacementBijection

section IntraGroupSupport

/-- Set $\psi$ of intra-group gap indices `g : Fin (q * k + 1)` with `g.1 % k ≠ 0`. -/
def intraGaps (q k : ℕ) : Finset (Fin (q * k + 1)) :=
  Finset.univ.filter (fun g ↦ g.1 % k ≠ 0)

/-- Definitional unfolding of `intraGaps`. -/
lemma intraGaps_def (q k : ℕ) :
    intraGaps q k = Finset.univ.filter (fun g : Fin (q * k + 1) ↦ g.1 % k ≠ 0) := by rfl

/-- Membership characterization for `intraGaps`. -/
@[simp, grind =] lemma mem_intraGaps_iff (q k : ℕ) (g : Fin (q * k + 1)) :
    g ∈ intraGaps q k ↔ g.1 % k ≠ 0 := by
  simp [intraGaps_def]

/-- Exact cardinality `|ψ| = q * (k - 1)` when `0 < k`. -/
theorem card_intraGaps (q : ℕ) {k : ℕ} (hk : 0 < k) :
    (intraGaps q k).card = q * (k - 1) := by
  let f : Fin q × Fin (k - 1) → Fin (q * k + 1) := fun ⟨i, r⟩ ↦
    ⟨i.1 * k + (r.1 + 1), by nlinarith [i.isLt, r.isLt, Nat.sub_add_cancel hk]⟩
  have hf_inj : Function.Injective f := fun ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ heq ↦ by
    have hv := congrArg Fin.val heq
    dsimp only [f] at hv
    have hr₁ : r₁.1 + 1 < k := by omega
    have hr₂ : r₂.1 + 1 < k := by omega
    have hdiv1 : (i₁.1 * k + (r₁.1 + 1)) / k = i₁.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hr₁, zero_add]
    have hdiv2 : (i₂.1 * k + (r₂.1 + 1)) / k = i₂.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hr₂, zero_add]
    have hi : i₁ = i₂ := Fin.ext (by rw [← hdiv1, ← hdiv2, hv])
    subst hi
    have hr_val : r₁.1 = r₂.1 := by nlinarith
    exact Prod.ext rfl (Fin.ext hr_val)
  have himg : intraGaps q k = Finset.univ.image f := by
    ext g
    simp only [mem_intraGaps_iff, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · intro hmod
      have hlt_qk : g.1 < q * k := by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ g.isLt) with hqkeq | hlt
        · rw [hqkeq, Nat.mul_mod_left] at hmod; exact absurd rfl hmod
        · exact hlt
      refine ⟨⟨g.1 / k, Nat.div_lt_of_lt_mul (mul_comm q k ▸ hlt_qk)⟩,
        ⟨g.1 % k - 1, by have := Nat.mod_lt g.1 hk; omega⟩, Fin.ext ?_⟩
      dsimp only [f]
      have hm_pos : 1 ≤ g.1 % k := Nat.pos_of_ne_zero hmod
      have hdiv := Nat.div_add_mod g.1 k
      rw [Nat.sub_add_cancel hm_pos, mul_comm (g.1 / k) k]
      exact hdiv
    · rintro ⟨i, r, rfl⟩
      dsimp only [f]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      omega
  rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

/-- Sharp bounds on the number of occupied intra-group gaps of any valid placement:
`k - 1 ≤ (intraSupport q k s).card ≤ min (q * (k - 1)) (d - 2)`. -/
theorem card_intraSupport_bounds {d q k : ℕ} (hk : 0 < k)
    {s : Sym (Fin (q * k + 1)) (d - 2)} (hs : s ∈ validPlacements d q k) :
    k - 1 ≤ (intraSupport q k s).card ∧
      (intraSupport q k s).card ≤ min (q * (k - 1)) (d - 2) := by
  have hlo : k - 1 ≤ (intraSupport q k s).card := by
    have hsub : Finset.Ico 1 k ⊆ (intraSupport q k s).image (fun g ↦ g.1 % k) := fun r hr ↦ by
      have hr' := Finset.mem_Ico.mp hr
      have hr_ne : (⟨r, hr'.2⟩ : Fin k).1 ≠ 0 := by dsimp only; omega
      obtain ⟨g, hgs, hgr⟩ := (mem_validPlacements_iff s).mp hs ⟨r, hr'.2⟩ hr_ne
      have hg_ne : g.1 % k ≠ 0 := by rw [hgr]; exact hr_ne
      exact Finset.mem_image.mpr ⟨g, (mem_intraSupport_iff s g).mpr ⟨hgs, hg_ne⟩, hgr⟩
    calc k - 1 = (Finset.Ico 1 k).card := (Nat.card_Ico 1 k).symm
      _ ≤ ((intraSupport q k s).image (fun g ↦ g.1 % k)).card := Finset.card_le_card hsub
      _ ≤ (intraSupport q k s).card := Finset.card_image_le
  have hhi_gaps : (intraSupport q k s).card ≤ q * (k - 1) := by
    rw [← card_intraGaps q hk]
    exact Finset.card_le_card fun g hg ↦
      (mem_intraGaps_iff q k g).mpr ((mem_intraSupport_iff s g).mp hg).2
  have hhi_deg : (intraSupport q k s).card ≤ d - 2 := by
    classical
    calc (intraSupport q k s).card
        = ∑ _g ∈ intraSupport q k s, 1 := by simp
      _ ≤ ∑ g ∈ intraSupport q k s, Multiset.count g s.val := by
          refine Finset.sum_le_sum fun g hg ↦ ?_
          exact Multiset.count_pos.mpr ((mem_intraSupport_iff s g).mp hg).1
      _ ≤ ∑ g : Fin (q * k + 1), Multiset.count g s.val :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = d - 2 := by
          have hsub : s.val.toFinset ⊆ (Finset.univ : Finset (Fin (q * k + 1))) :=
            Finset.subset_univ _
          calc ∑ g : Fin (q * k + 1), Multiset.count g s.val
              = ∑ g ∈ s.val.toFinset, Multiset.count g s.val := by
                symm; refine Finset.sum_subset hsub fun g _ hg ↦ ?_
                exact Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hg)
            _ = s.val.card := Multiset.toFinset_sum_count_eq s.val
            _ = d - 2 := s.prop
  exact ⟨hlo, le_min hhi_gaps hhi_deg⟩

/-- Every integer `i` in `[k - 1, min (q * (k - 1)) (d - 2)]` is realized as
`(intraSupport q k s).card` by some `s ∈ validPlacements d q k`. -/
theorem exists_validPlacement_card_intraSupport {d q k i : ℕ} (hq : 0 < q) (hk : 0 < k)
    (hlo : k - 1 ≤ i) (hhi : i ≤ min (q * (k - 1)) (d - 2)) :
    ∃ s ∈ validPlacements d q k, (intraSupport q k s).card = i := by
  have hhi_gaps : i ≤ q * (k - 1) := le_trans hhi (min_le_left _ _)
  have hhi_deg : i ≤ d - 2 := le_trans hhi (min_le_right _ _)
  let baseSet : Finset (Fin (q * k + 1)) :=
    (Finset.Ico 1 k).attach.image fun r ↦ ⟨r.1, by
      have := (Finset.mem_Ico.mp r.2).2
      nlinarith⟩
  have hbase_sub : baseSet ⊆ intraGaps q k := fun g hg ↦ by
    rw [Finset.mem_image] at hg
    obtain ⟨r, _, rfl⟩ := hg
    have hr := Finset.mem_Ico.mp r.2
    exact (mem_intraGaps_iff q k _).mpr (by dsimp only; rw [Nat.mod_eq_of_lt hr.2]; omega)
  have hbase_card : baseSet.card = k - 1 := by
    rw [Finset.card_image_of_injective _ fun a b hab ↦ Subtype.ext (congrArg Fin.val hab),
      Finset.card_attach, Nat.card_Ico]
  have hrem_le : i - (k - 1) ≤ (intraGaps q k \ baseSet).card := by
    rw [Finset.card_sdiff_of_subset hbase_sub, card_intraGaps q hk, hbase_card]
    omega
  obtain ⟨extra, hextra_sub, hextra_card⟩ := Finset.exists_subset_card_eq hrem_le
  let T : Finset (Fin (q * k + 1)) := baseSet ∪ extra
  have hdisj : Disjoint baseSet extra := Finset.disjoint_left.mpr fun x hx hxe ↦
    (Finset.mem_sdiff.mp (hextra_sub hxe)).2 hx
  have hT_card : T.card = i := by
    rw [Finset.card_union_of_disjoint hdisj, hbase_card, hextra_card]
    omega
  have hT_sub : T ⊆ intraGaps q k := Finset.union_subset hbase_sub
    (hextra_sub.trans Finset.sdiff_subset)
  let g₀ : Fin (q * k + 1) := ⟨0, Nat.zero_lt_succ _⟩
  let m : Multiset (Fin (q * k + 1)) := T.val + Multiset.replicate (d - 2 - i) g₀
  have hm_card : m.card = d - 2 := by
    rw [Multiset.card_add, Finset.card_val, hT_card, Multiset.card_replicate]
    omega
  let s : Sym (Fin (q * k + 1)) (d - 2) := ⟨m, hm_card⟩
  refine ⟨s, (mem_validPlacements_iff s).mpr fun r hr ↦ ?_, ?_⟩
  · have hr_lt := r.isLt
    let g_r : Fin (q * k + 1) := ⟨r.1, by nlinarith⟩
    have hgr_base : g_r ∈ baseSet := Finset.mem_image.mpr
      ⟨⟨r.1, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hr, hr_lt⟩⟩, Finset.mem_attach _ _, rfl⟩
    have hgr_s : g_r ∈ s := by
      change g_r ∈ m
      exact Multiset.mem_add.mpr (Or.inl (Finset.mem_union_left extra hgr_base))
    exact ⟨g_r, hgr_s, by dsimp only [g_r]; exact Nat.mod_eq_of_lt hr_lt⟩
  · have hintra_eq : intraSupport q k s = T := by
      ext g
      rw [mem_intraSupport_iff]
      change (g ∈ m ∧ g.1 % k ≠ 0) ↔ g ∈ T
      rw [Multiset.mem_add, Multiset.mem_replicate]
      constructor
      · rintro ⟨hg | ⟨_, rfl⟩, hmod⟩
        · exact hg
        · exact absurd (Nat.zero_mod k) hmod
      · intro hgT
        exact ⟨Or.inl hgT, (mem_intraGaps_iff q k g).mp (hT_sub hgT)⟩
    rw [hintra_eq, hT_card]

end IntraGroupSupport

end Papers.arxiv_2309_11660
