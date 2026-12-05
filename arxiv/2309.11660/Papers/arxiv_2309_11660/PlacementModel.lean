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

public import Mathlib.Data.Sym.Basic
public import Papers.arxiv_2309_11660.Setup

import Mathlib.Data.Finset.Sym

/-!
# Preimage Placement Reconstruction of Rotational Sets (`arXiv:2309.11660`)

Defines the multiset preimage-placement model `validPlacements d q k` from Section 3.1 of
Mayer–Moorman–Quijano–Williams, *Counting Rotational Sets for Laminations of the Unit Disk from
First Principles* (`arXiv:2309.11660`), and proves that every `s ∈ validPlacements d q k`
reconstructs a genuine rotational set `placementToRotationalSet d p q k s ∈ rotationalSets d p q k`
whose spatial ordering matches `placementPoint d p q k s`.

## Main declarations

- `validPlacements`, `mem_validPlacements_iff`, `intraSupport`: multisets of size `d - 2` on
  `Fin (q * k + 1)` meeting every nonzero congruence class modulo `k`.
- `gapMultiplicity`, `cumDigit`, `placementPointReal`, `placementPoint`,
  `placementToRotationalSet`: periodic-point reconstruction from gap multiplicities.
- `strictMono_placementPointReal`, `spatialPoint_placementToRotationalSet`,
  `baseDigit_placementPoint`, `isRotationalSet_placementToRotationalSet`: proof that the
  reconstructed points are strictly ordered in `[0, 1)` and form a rotational set in
  `rotationalSets d p q k`.

## Source correspondence

- `main.tex` (`arXiv:2309.11660v1`):
  - Section 3.1 (Theorem 21 `\label{count}`, placement-to-rotational-set reconstruction in
    Lemma 22): `validPlacements`, `gapMultiplicity`, `cumDigit`, `placementPoint`,
    `placementToRotationalSet`, `isRotationalSet_placementToRotationalSet`.

## Formalization Notes

- As formalized here, the preimage-placement collection $P$ consists of multisets of size $d - 2$
  (`Sym (Fin (q * k + 1)) (d - 2)`) rather than subsets, matching Section 3.1's subsequent remark
  that multiple preimages may occupy the same gap. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_11660

open Dynamics Function Set

section PlacementDefinition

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

/-- Valid preimage placements of $d - 2$ non-principal zero-preimages into the gaps
`0, 1, ..., q * k`, hitting every nonzero residue class modulo `k`. -/
def validPlacements (d q k : ℕ) : Finset (Sym (Fin (q * k + 1)) (d - 2)) :=
  Finset.univ.filter (fun s ↦ ∀ r : Fin k, r.1 ≠ 0 → ∃ g ∈ s, g.1 % k = r.1)

/-- Definitional unfolding of `validPlacements`. -/
lemma validPlacements_def (d q k : ℕ) :
    validPlacements d q k =
      Finset.univ.filter (fun s ↦ ∀ r : Fin k, r.1 ≠ 0 → ∃ g ∈ s, g.1 % k = r.1) := by rfl

/-- Membership characterization for `validPlacements d q k`. -/
@[simp, grind =] theorem mem_validPlacements_iff {d q k : ℕ}
    (s : Sym (Fin (q * k + 1)) (d - 2)) :
    s ∈ validPlacements d q k ↔ ∀ r : Fin k, r.1 ≠ 0 → ∃ g ∈ s, g.1 % k = r.1 := by
  simp [validPlacements_def]

/-- Multiplicity of all non-zero preimages of `0` placed in gap `g : Fin (q * k + 1)` by `s`,
including `+1` at `principalGapIndex p q k`. -/
def gapMultiplicity (p q k : ℕ) {n : ℕ} (s : Sym (Fin (q * k + 1)) n)
    (g : Fin (q * k + 1)) : ℕ :=
  Multiset.count g s + if g.1 = principalGapIndex p q k then 1 else 0

/-- Definitional unfolding of `gapMultiplicity`. -/
lemma gapMultiplicity_def (p q k : ℕ) {n : ℕ} (s : Sym (Fin (q * k + 1)) n)
    (g : Fin (q * k + 1)) :
    gapMultiplicity p q k s g =
      Multiset.count g s + if g.1 = principalGapIndex p q k then 1 else 0 := by rfl

/-- Cumulative number of non-zero preimages in gaps `≤ j.1`, giving the base-$d$ digit at spatial
index `j`. -/
def cumDigit (p q k : ℕ) {n : ℕ} (s : Sym (Fin (q * k + 1)) n) (j : Fin (q * k)) : ℕ :=
  ∑ g : Fin (q * k + 1), if g.1 ≤ j.1 then gapMultiplicity p q k s g else 0

/-- Definitional unfolding of `cumDigit`. -/
lemma cumDigit_def (p q k : ℕ) {n : ℕ} (s : Sym (Fin (q * k + 1)) n) (j : Fin (q * k)) :
    cumDigit p q k s j =
      ∑ g : Fin (q * k + 1), if g.1 ≤ j.1 then gapMultiplicity p q k s g else 0 := by rfl

/-- Occupied intra-group gap indices of a multiset placement `s`. -/
def intraSupport (q k : ℕ) {n : ℕ} (s : Sym (Fin (q * k + 1)) n) :
    Finset (Fin (q * k + 1)) :=
  Finset.univ.filter (fun g ↦ g ∈ s ∧ g.1 % k ≠ 0)

/-- Definitional unfolding of `intraSupport`. -/
lemma intraSupport_def (q k : ℕ) {n : ℕ} (s : Sym (Fin (q * k + 1)) n) :
    intraSupport q k s = Finset.univ.filter (fun g ↦ g ∈ s ∧ g.1 % k ≠ 0) := by rfl

/-- Membership characterization for `intraSupport`. -/
@[simp, grind =] lemma mem_intraSupport_iff {q k n : ℕ} (s : Sym (Fin (q * k + 1)) n)
    (g : Fin (q * k + 1)) : g ∈ intraSupport q k s ↔ g ∈ s ∧ g.1 % k ≠ 0 := by
  simp [intraSupport_def]

end PlacementDefinition

section ForwardReconstruction

private lemma sum_multiset_count_fin {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (s : Sym α n) : ∑ g : α, Multiset.count g s = n := by
  classical
  have hsub : s.val.toFinset ⊆ (Finset.univ : Finset α) := Finset.subset_univ _
  calc ∑ g : α, Multiset.count g s.val
      = ∑ g ∈ s.val.toFinset, Multiset.count g s.val := by
        symm; refine Finset.sum_subset hsub fun g _ hg ↦ ?_
        exact Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hg)
    _ = s.val.card := Multiset.toFinset_sum_count_eq s.val
    _ = n := s.prop

private lemma principalGapIndex_lt (p q k : ℕ) : principalGapIndex p q k < q * k + 1 := by
  rw [principalGapIndex_def]
  have hle : (q - p % q) * k ≤ q * k := Nat.mul_le_mul_right k (Nat.sub_le q (p % q))
  omega

/-- Total preimage multiplicity across all `q * k + 1` gaps is `d - 1`. -/
theorem sum_gapMultiplicity {d p q k : ℕ} (hd : 1 < d)
    (s : Sym (Fin (q * k + 1)) (d - 2)) :
    ∑ g : Fin (q * k + 1), gapMultiplicity p q k s g = d - 1 := by
  simp_rw [gapMultiplicity_def, Finset.sum_add_distrib]
  rw [sum_multiset_count_fin s]
  let g₀ : Fin (q * k + 1) := ⟨principalGapIndex p q k, principalGapIndex_lt p q k⟩
  have h1 : ∑ g : Fin (q * k + 1), (if g.1 = principalGapIndex p q k then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single g₀]
    · simp [g₀]
    · intro g _ hne; exact ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext heq) hne
    · intro hnot; exact (hnot (Finset.mem_univ g₀)).elim
  omega

private lemma cumDigit_zero {p q k n : ℕ} (s : Sym (Fin (q * k + 1)) n) (hqk : 0 < q * k) :
    cumDigit p q k s ⟨0, hqk⟩ = gapMultiplicity p q k s ⟨0, Nat.lt_succ_of_lt hqk⟩ := by
  rw [cumDigit_def, Finset.sum_eq_single ⟨0, Nat.lt_succ_of_lt hqk⟩]
  · simp
  · intro g _ hne
    have h0 : g.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
    exact ite_eq_right_iff.mpr fun hle ↦ absurd (Nat.le_zero.mp hle) h0
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- Cumulative preimage digits `cumDigit` are monotone in spatial index `j`. -/
theorem cumDigit_mono {p q k n : ℕ} (s : Sym (Fin (q * k + 1)) n)
    {j₁ j₂ : Fin (q * k)} (hle : j₁ ≤ j₂) :
    cumDigit p q k s j₁ ≤ cumDigit p q k s j₂ := by
  rw [cumDigit_def, cumDigit_def]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans (Fin.le_def.mp hle)) h2
  · exact Nat.zero_le _
  · exact le_rfl

/-- Successive difference of cumulative preimage digits recovers `gapMultiplicity`. -/
theorem cumDigit_succ {p q k n : ℕ} (s : Sym (Fin (q * k + 1)) n)
    (j : Fin (q * k)) (hj : j.1 + 1 < q * k) :
    cumDigit p q k s ⟨j.1 + 1, hj⟩ =
      cumDigit p q k s j + gapMultiplicity p q k s ⟨j.1 + 1, by omega⟩ := by
  rw [cumDigit_def, cumDigit_def]
  let g₁ : Fin (q * k + 1) := ⟨j.1 + 1, by omega⟩
  have hsplit : ∀ g : Fin (q * k + 1),
      (if g.1 ≤ j.1 + 1 then gapMultiplicity p q k s g else 0) =
        (if g.1 ≤ j.1 then gapMultiplicity p q k s g else 0) +
          (if g = g₁ then gapMultiplicity p q k s g else 0) := fun g ↦ by
    by_cases hle : g.1 ≤ j.1
    · have hne : g ≠ g₁ := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [g₁] at this; omega
      rw [ite_eq_left (by omega), ite_eq_left hle, ite_eq_right hne, add_zero]
    · by_cases heq : g = g₁
      · subst heq; rw [ite_eq_left (by simp [g₁]), ite_eq_right hle, ite_eq_left rfl, zero_add]
      · have hne' : g.1 ≠ j.1 + 1 := fun h ↦ heq (Fin.ext h)
        rw [ite_eq_right (by omega), ite_eq_right hle, ite_eq_right heq, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single g₁]
  · simp [g₁]
  · intro g _ hne; exact ite_eq_right hne
  · intro hnot; exact (hnot (Finset.mem_univ g₁)).elim

private lemma cumDigit_last_add_compl {d p q k : ℕ} (hd : 1 < d) (hq : 0 < q) (hk : 0 < k)
    (s : Sym (Fin (q * k + 1)) (d - 2)) :
    cumDigit p q k s ⟨q * k - 1, Nat.sub_lt (Nat.mul_pos hq hk) zero_lt_one⟩ +
        gapMultiplicity p q k s ⟨q * k, Nat.lt_succ_self _⟩ = d - 1 := by
  rw [← sum_gapMultiplicity hd (p := p) (q := q) (k := k) s, cumDigit_def]
  let g_last : Fin (q * k + 1) := ⟨q * k, Nat.lt_succ_self _⟩
  have h1 : ∀ g : Fin (q * k + 1),
      (if g.1 ≤ q * k - 1 then gapMultiplicity p q k s g else 0) +
        (if g = g_last then gapMultiplicity p q k s g else 0) = gapMultiplicity p q k s g := by
    intro g
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ g.isLt) with hlt | hlt
    · have hne : g = g_last := Fin.ext hlt
      rw [ite_eq_right (by have := Nat.mul_pos hq hk; omega), ite_eq_left hne, zero_add]
    · have hne : g ≠ g_last := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [g_last] at this; omega
      rw [ite_eq_left (by omega), ite_eq_right hne, add_zero]
  have h2 : gapMultiplicity p q k s g_last =
      ∑ g : Fin (q * k + 1), if g = g_last then gapMultiplicity p q k s g else 0 := by
    rw [Finset.sum_eq_single g_last]
    · simp
    · intro g _ hne; exact ite_eq_right hne
    · intro hnot; exact (hnot (Finset.mem_univ g_last)).elim
  rw [h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun g _ ↦ h1 g

private lemma cumDigit_le_pred_degree {d p q k : ℕ} (hd : 1 < d)
    (s : Sym (Fin (q * k + 1)) (d - 2)) (j : Fin (q * k)) :
    cumDigit p q k s j ≤ d - 1 := by
  rw [cumDigit_def, ← sum_gapMultiplicity hd (p := p) (q := q) (k := k) s]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  split_ifs <;> omega

private lemma cumDigit_lt_pred_degree_of_lt_principal {d p q k : ℕ} (hd : 1 < d)
    (s : Sym (Fin (q * k + 1)) (d - 2)) {j : Fin (q * k)}
    (hj : j.1 < principalGapIndex p q k) :
    cumDigit p q k s j ≤ d - 2 := by
  let g₀ : Fin (q * k + 1) := ⟨principalGapIndex p q k, principalGapIndex_lt p q k⟩
  have hsum := sum_gapMultiplicity hd (p := p) (q := q) (k := k) s
  have hge1 : 1 ≤ gapMultiplicity p q k s g₀ := by simp [gapMultiplicity_def, g₀]
  have hle : cumDigit p q k s j + gapMultiplicity p q k s g₀ ≤
      ∑ g : Fin (q * k + 1), gapMultiplicity p q k s g := by
    rw [cumDigit_def]
    have hsplit : ∑ g : Fin (q * k + 1), gapMultiplicity p q k s g =
        (∑ g ∈ Finset.univ.erase g₀, gapMultiplicity p q k s g) + gapMultiplicity p q k s g₀ :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ g₀)).symm.trans (add_comm _ _)
    rw [hsplit]
    refine Nat.add_le_add_right ?_ _
    have hzero : (if g₀.1 ≤ j.1 then gapMultiplicity p q k s g₀ else 0) = 0 :=
      ite_eq_right (by dsimp only [g₀]; omega)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ g₀), hzero, zero_add]
    refine Finset.sum_le_sum fun g _ ↦ ?_
    split_ifs <;> omega
  omega

private lemma shift_group_bijective {q p : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q) (i : ℕ) :
    Function.Bijective (fun t : Fin q ↦ (⟨(i + t.1 * p) % q, Nat.mod_lt _ hq⟩ : Fin q)) := by
  refine Finite.injective_iff_bijective.mp fun t₁ t₂ ht ↦ Fin.ext ?_
  have heq : (i + t₁.1 * p) % q = (i + t₂.1 * p) % q := congrArg Fin.val ht
  have hle_eq : ∀ {a b : Fin q}, a ≤ b → (i + a.1 * p) % q = (i + b.1 * p) % q → a.1 = b.1 :=
    fun {a b} hab h ↦ by
      have hmod : i + a.1 * p ≡ i + b.1 * p [MOD q] := h
      rw [Nat.modEq_iff_dvd' (Nat.add_le_add_left (Nat.mul_le_mul_right p hab) i),
        show i + b.1 * p - (i + a.1 * p) = (b.1 - a.1) * p by
          rw [Nat.sub_mul]; omega] at hmod
      have hdvd := hcop.symm.dvd_of_dvd_mul_right hmod
      have h0 := Nat.eq_zero_of_dvd_of_lt hdvd (lt_of_le_of_lt (Nat.sub_le _ _) b.isLt)
      omega
  exact (le_total t₁ t₂).elim (fun h ↦ hle_eq h heq) (fun h ↦ (hle_eq h heq.symm).symm)

private lemma exists_lt_principalGapIndex_iterate {p q k : ℕ} (hq : 0 < q) (hk : 0 < k)
    (hcop : Nat.Coprime p q) (j : Fin (q * k)) :
    ∃ t : ℕ, t < q ∧ (j.1 + t * (p * k)) % (q * k) < principalGapIndex p q k := by
  let i := j.1 / k
  let r := j.1 % k
  have hr : r < k := Nat.mod_lt _ hk
  obtain ⟨t, ht⟩ := (shift_group_bijective hq hcop i).2 ⟨0, hq⟩
  have ht_mod : (i + t.1 * p) % q = 0 := congrArg Fin.val ht
  refine ⟨t.1, t.isLt, ?_⟩
  have hdecomp : j.1 + t.1 * (p * k) = i * k + r + (t.1 * p) * k := by
    have hdiv := Nat.div_add_mod j.1 k
    have hcomm : j.1 = i * k + r := by dsimp only [i, r]; linarith [mul_comm k (j.1 / k)]
    rw [hcomm]; ring
  rw [hdecomp, add_mul_mod_mul hq hr, ht_mod, zero_mul, zero_add, principalGapIndex_def]
  have h1le : 1 ≤ q - p % q := Nat.sub_pos_of_lt (Nat.mod_lt p hq)
  exact lt_of_lt_of_le hr (Nat.le_mul_of_pos_left k h1le)

/-- Real-valued periodic point in `[0, 1)` reconstructed from a placement `s` at spatial index
`j : Fin (q * k)`. -/
noncomputable def placementPointReal (d p q k : ℕ)
    (s : Sym (Fin (q * k + 1)) (d - 2)) (j : Fin (q * k)) : ℝ :=
  (∑ t ∈ Finset.range q,
    (cumDigit p q k s ⟨(j.1 + t * (p * k)) % (q * k),
      Nat.mod_lt _ (Fin.pos j)⟩ : ℝ) * (d : ℝ) ^ (q - 1 - t)) / ((d : ℝ) ^ q - 1)

/-- Definitional unfolding of `placementPointReal`. -/
lemma placementPointReal_def (d p q k : ℕ)
    (s : Sym (Fin (q * k + 1)) (d - 2)) (j : Fin (q * k)) :
    placementPointReal d p q k s j =
      (∑ t ∈ Finset.range q,
        (cumDigit p q k s ⟨(j.1 + t * (p * k)) % (q * k),
          Nat.mod_lt _ (Fin.pos j)⟩ : ℝ) * (d : ℝ) ^ (q - 1 - t)) / ((d : ℝ) ^ q - 1) := by
  rfl

/-- Circle point `((placementPointReal ... : ℝ) : UnitAddCircle)` reconstructed from `s`. -/
noncomputable def placementPoint (d p q k : ℕ)
    (s : Sym (Fin (q * k + 1)) (d - 2)) (j : Fin (q * k)) : UnitAddCircle :=
  (placementPointReal d p q k s j : UnitAddCircle)

/-- Definitional unfolding of `placementPoint`. -/
lemma placementPoint_def (d p q k : ℕ)
    (s : Sym (Fin (q * k + 1)) (d - 2)) (j : Fin (q * k)) :
    placementPoint d p q k s j = (placementPointReal d p q k s j : UnitAddCircle) := by rfl

/-- Rotational set candidate `Finset.univ.image (placementPoint d p q k s)` reconstructed from
a valid preimage placement `s`. -/
noncomputable def placementToRotationalSet (d p q k : ℕ)
    (s : Sym (Fin (q * k + 1)) (d - 2)) : Finset UnitAddCircle :=
  Finset.univ.image (placementPoint d p q k s)

/-- Definitional unfolding of `placementToRotationalSet`. -/
lemma placementToRotationalSet_def (d p q k : ℕ)
    (s : Sym (Fin (q * k + 1)) (d - 2)) :
    placementToRotationalSet d p q k s = Finset.univ.image (placementPoint d p q k s) := by rfl

private lemma denom_pos {d q : ℕ} (hd : 1 < d) (hq : 0 < q) : (0 : ℝ) < (d : ℝ) ^ q - 1 := by
  have hd_gt : (1 : ℝ) < d := Nat.one_lt_cast.mpr hd
  exact sub_pos.mpr (one_lt_pow₀ hd_gt hq.ne')

private lemma sum_pred_mul_pow_eq {d : ℕ} (hd : 0 < d) (q : ℕ) :
    ∑ t ∈ Finset.range q, ((d - 1 : ℕ) : ℝ) * (d : ℝ) ^ (q - 1 - t) = (d : ℝ) ^ q - 1 := by
  have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simpa using Nat.cast_sub hd
  rw [← Finset.mul_sum, Finset.sum_range_reflect (fun t ↦ (d : ℝ) ^ t) q, mul_comm, hd_cast]
  exact geom_sum_mul (d : ℝ) q

private lemma placementPointReal_nonneg {d p q k : ℕ} (hd : 1 < d) (hq : 0 < q)
    (s : Sym (Fin (q * k + 1)) (d - 2)) (j : Fin (q * k)) :
    0 ≤ placementPointReal d p q k s j := by
  rw [placementPointReal_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (denom_pos hd hq).le

private lemma placementPointReal_lt_one {d p q k : ℕ} (hd : 1 < d) (hq : 0 < q) (hk : 0 < k)
    (hcop : Nat.Coprime p q) (s : Sym (Fin (q * k + 1)) (d - 2)) (j : Fin (q * k)) :
    placementPointReal d p q k s j < 1 := by
  rw [placementPointReal_def, div_lt_one (denom_pos hd hq),
    ← sum_pred_mul_pow_eq (zero_lt_one.trans hd) q]
  obtain ⟨t₀, ht₀, hlt⟩ := exists_lt_principalGapIndex_iterate hq hk hcop j
  refine Finset.sum_lt_sum (fun t _ ↦ ?_) ⟨t₀, Finset.mem_range.mpr ht₀, ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (cumDigit_le_pred_degree hd s _)) (by positivity)
  · have hle2 : cumDigit p q k s ⟨(j.1 + t₀ * (p * k)) % (q * k), Nat.mod_lt _ (Fin.pos j)⟩ ≤
        d - 2 := cumDigit_lt_pred_degree_of_lt_principal hd s hlt
    have hlt1 : cumDigit p q k s ⟨(j.1 + t₀ * (p * k)) % (q * k), Nat.mod_lt _ (Fin.pos j)⟩ <
        d - 1 := by omega
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt1) (pow_pos (by positivity) _)

/-- Fundamental-domain coordinate of `placementPoint d p q k s j`. -/
theorem coord_placementPoint {d p q k : ℕ} (hd : 1 < d) (hq : 0 < q) (hk : 0 < k)
    (hcop : Nat.Coprime p q) (s : Sym (Fin (q * k + 1)) (d - 2)) (j : Fin (q * k)) :
    UnitAddCircle.coord (placementPoint d p q k s j) = placementPointReal d p q k s j := by
  rw [placementPoint_def]
  exact UnitAddCircle.coord_coe_of_mem_Ico
    ⟨placementPointReal_nonneg hd hq s j, placementPointReal_lt_one hd hq hk hcop s j⟩

private lemma mul_placementPointReal {d p q k : ℕ} (hd : 1 < d) (hq : 0 < q)
    (s : Sym (Fin (q * k + 1)) (d - 2)) (j : Fin (q * k)) :
    (d : ℝ) * placementPointReal d p q k s j =
      (cumDigit p q k s j : ℝ) +
        placementPointReal d p q k s ⟨(j.1 + p * k) % (q * k), Nat.mod_lt _ (Fin.pos j)⟩ := by
  have hden : (d : ℝ) ^ q - 1 ≠ 0 := (denom_pos hd hq).ne'
  apply mul_right_cancel₀ hden
  rw [placementPointReal_def, placementPointReal_def, mul_div_assoc', div_mul_cancel₀ _ hden,
    add_mul, div_mul_cancel₀ _ hden]
  cases q with
  | zero => omega
  | succ q' =>
    have hshift : ∀ t : ℕ,
        ((j.1 + p * k) % (q'.succ * k) + t * (p * k)) % (q'.succ * k) =
          (j.1 + (t + 1) * (p * k)) % (q'.succ * k) := fun t ↦ by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; ring
    have hwrap : (j.1 + (q' + 1) * (p * k)) % (q'.succ * k) = j.1 := by
      rw [Nat.succ_eq_add_one,
        show (j.1 + (q' + 1) * (p * k)) = j.1 + ((q' + 1) * k) * p by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by simp)]
    rw [Finset.mul_sum, Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.zero_mul, Nat.add_zero,
      Nat.mod_eq_of_lt j.isLt]
    have hL : ∑ x ∈ Finset.range q',
        (d : ℝ) * ((cumDigit p q'.succ k s
          ⟨(j.1 + (x + 1) * (p * k)) % (q'.succ * k), Nat.mod_lt _ (Fin.pos j)⟩ : ℝ) *
          (d : ℝ) ^ (q' - (x + 1))) =
        ∑ x ∈ Finset.range q',
          (cumDigit p q'.succ k s
            ⟨((j.1 + p * k) % (q'.succ * k) + x * (p * k)) % (q'.succ * k),
              Nat.mod_lt _ (Fin.pos j)⟩ : ℝ) * (d : ℝ) ^ (q' - x) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht' := Finset.mem_range.mp ht
      have heq1 : (⟨(j.1 + (t + 1) * (p * k)) % (q'.succ * k), Nat.mod_lt _ (Fin.pos j)⟩ :
          Fin (q'.succ * k)) =
          ⟨((j.1 + p * k) % (q'.succ * k) + t * (p * k)) % (q'.succ * k),
            Nat.mod_lt _ (Fin.pos j)⟩ := Fin.ext (hshift t).symm
      rw [heq1, mul_left_comm, ← pow_succ']
      congr 2; omega
    have hR : ∑ t ∈ Finset.range (q' + 1),
        (cumDigit p q'.succ k s
          ⟨((j.1 + p * k) % (q'.succ * k) + t * (p * k)) % (q'.succ * k),
            Nat.mod_lt _ (Fin.pos j)⟩ : ℝ) * (d : ℝ) ^ (q' - t) =
        (∑ x ∈ Finset.range q',
          (cumDigit p q'.succ k s
            ⟨((j.1 + p * k) % (q'.succ * k) + x * (p * k)) % (q'.succ * k),
              Nat.mod_lt _ (Fin.pos j)⟩ : ℝ) * (d : ℝ) ^ (q' - x)) +
          (cumDigit p q'.succ k s j : ℝ) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
      congr 1; congr 1
      have heq2 : (⟨((j.1 + p * k) % (q'.succ * k) + q' * (p * k)) % (q'.succ * k),
          Nat.mod_lt _ (Fin.pos j)⟩ : Fin (q'.succ * k)) = j :=
        Fin.ext ((hshift q').trans hwrap)
      rw [heq2]
    have hpow_d : (d : ℝ) * ((cumDigit p q'.succ k s j : ℝ) * (d : ℝ) ^ q') =
        (cumDigit p q'.succ k s j : ℝ) * (d : ℝ) ^ (q' + 1) := by
      rw [pow_succ', mul_left_comm]
    rw [hL, hR, hpow_d]
    ring

/-- Action of `circleMulMap d` on `placementPoint`. -/
theorem circleMulMap_placementPoint {d p q k : ℕ} (hd : 1 < d) (hq : 0 < q)
    (s : Sym (Fin (q * k + 1)) (d - 2)) (j : Fin (q * k)) :
    circleMulMap d (placementPoint d p q k s j) =
      placementPoint d p q k s ⟨(j.1 + p * k) % (q * k), Nat.mod_lt _ (Fin.pos j)⟩ := by
  rw [placementPoint_def, placementPoint_def, circleMulMap_coe, mul_placementPointReal hd hq s j,
    AddCircle.coe_add]
  have h0 : ((cumDigit p q k s j : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨(cumDigit p q k s j : ℤ), by simp⟩
  rw [h0, zero_add]

/-- Base-$d$ digit of `placementPoint` equals `cumDigit`. -/
theorem baseDigit_placementPoint {d p q k : ℕ} (hd : 1 < d) (hq : 0 < q) (hk : 0 < k)
    (hcop : Nat.Coprime p q) (s : Sym (Fin (q * k + 1)) (d - 2)) (j : Fin (q * k)) :
    baseDigit d (placementPoint d p q k s j) = cumDigit p q k s j := by
  let j' : Fin (q * k) := ⟨(j.1 + p * k) % (q * k), Nat.mod_lt _ (Fin.pos j)⟩
  have hm := mul_placementPointReal (p := p) hd hq s j
  have hc := coord_placementPoint hd hq hk hcop s j
  have hc' := coord_placementPoint hd hq hk hcop s j'
  have hw0 := UnitAddCircle.coord_nonneg (placementPoint d p q k s j')
  have hw1 := UnitAddCircle.coord_lt_one (placementPoint d p q k s j')
  have hnn : 0 ≤ (cumDigit p q k s j : ℝ) + UnitAddCircle.coord (placementPoint d p q k s j') :=
    add_nonneg (Nat.cast_nonneg _) hw0
  rw [baseDigit_def, hc, hm]
  change Nat.floor ((cumDigit p q k s j : ℝ) + placementPointReal d p q k s j') = cumDigit p q k s j
  rw [← hc', Nat.floor_eq_iff hnn]
  exact ⟨by linarith, by linarith⟩

private lemma sum_geom_step_diff (d : ℝ) (f : ℕ → ℝ) :
    ∀ n : ℕ, ∑ t ∈ Finset.range n, d ^ (n - 1 - t) * (d * f t - f (t + 1)) = d ^ n * f 0 - f n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hL : ∑ t ∈ Finset.range n, d ^ (n - t) * (d * f t - f (t + 1)) =
        d * ∑ t ∈ Finset.range n, d ^ (n - 1 - t) * (d * f t - f (t + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht' := Finset.mem_range.mp ht
      rw [← mul_assoc, ← pow_succ', show n - 1 - t + 1 = n - t by omega]
    rw [hL, sum_geom_step_diff d f n, pow_succ']
    ring

private lemma shift_step_iter_val {p q k : ℕ} (hqk : 0 < q * k) (j : Fin (q * k)) (n : ℕ) :
    ((fun a : Fin (q * k) ↦
      (⟨(a.1 + p * k) % (q * k), Nat.mod_lt _ hqk⟩ : Fin (q * k)))^[n] j).1 =
      (j.1 + n * (p * k)) % (q * k) := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    dsimp only
    rw [ih, Nat.mod_add_mod]
    congr 1; ring

private def placementWrapTerm (q k : ℕ) (m : Fin (q * k)) : ℤ :=
  if m.1 + 1 < q * k then 0 else 1

private def placementStepCount (d p q k : ℕ) (s : Sym (Fin (q * k + 1)) (d - 2))
    (j : Fin (q * k)) : ℤ :=
  let hqk : 0 < q * k := Fin.pos j
  let σj : Fin (q * k) := ⟨(j.1 + p * k) % (q * k), Nat.mod_lt _ hqk⟩
  (if j.1 + 1 < q * k then (gapMultiplicity p q k s ⟨j.1 + 1, by omega⟩ : ℤ)
   else (d : ℤ) + (cumDigit p q k s ⟨0, hqk⟩ : ℤ) - (cumDigit p q k s j : ℤ)) -
    placementWrapTerm q k σj

private lemma placementWrapTerm_eq_one_iff {p q k : ℕ} (hqk : 0 < q * k) (j : Fin (q * k)) :
    placementWrapTerm q k ⟨(j.1 + p * k) % (q * k), Nat.mod_lt _ hqk⟩ = 1 ↔
      (j.1 + 1 + p * k) % (q * k) = 0 := by
  dsimp only [placementWrapTerm]
  have hmod : (j.1 + 1 + p * k) % (q * k) = ((j.1 + p * k) % (q * k) + 1) % (q * k) := by
    rw [show j.1 + 1 + p * k = (j.1 + p * k) + 1 by ring, Nat.mod_add_mod]
  rw [hmod]
  split_ifs with h
  · refine ⟨fun h0 ↦ by omega, fun hz ↦ ?_⟩
    rw [Nat.mod_eq_of_lt h] at hz; omega
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    have heq : (j.1 + p * k) % (q * k) + 1 = q * k := by
      have := Nat.mod_lt (j.1 + p * k) hqk; omega
    rw [heq, Nat.mod_self]

private lemma principalGapIndex_add_shift_mod {p q k : ℕ} (hq : 0 < q) :
    (principalGapIndex p q k + p * k) % (q * k) = 0 := by
  rw [principalGapIndex_def, ← Nat.add_mul]
  have hdiv := Nat.div_add_mod p q
  have hle : p % q ≤ q := (Nat.mod_lt p hq).le
  have hq_sub : q - p % q + p = (p / q + 1) * q := by
    calc q - p % q + p = q - p % q + (q * (p / q) + p % q) := by rw [hdiv]
      _ = q * (p / q) + q := by omega
      _ = (p / q + 1) * q := by ring
  rw [hq_sub, show (p / q + 1) * q * k = (q * k) * (p / q + 1) by ring, Nat.mul_mod_right]

private lemma placementStepCount_nonneg {d p q k : ℕ} (hd : 1 < d) (hq : 0 < q) (hk : 0 < k)
    (hcop : Nat.Coprime p q) (s : Sym (Fin (q * k + 1)) (d - 2)) (j : Fin (q * k)) :
    0 ≤ placementStepCount d p q k s j := by
  have hqk : 0 < q * k := Nat.mul_pos hq hk
  let σj : Fin (q * k) := ⟨(j.1 + p * k) % (q * k), Nat.mod_lt _ hqk⟩
  change 0 ≤ (if j.1 + 1 < q * k then (gapMultiplicity p q k s ⟨j.1 + 1, by omega⟩ : ℤ)
    else (d : ℤ) + (cumDigit p q k s ⟨0, hqk⟩ : ℤ) - (cumDigit p q k s j : ℤ)) -
      placementWrapTerm q k σj
  by_cases hj : j.1 + 1 < q * k
  · rw [ite_eq_left hj]
    by_cases hw : placementWrapTerm q k σj = 1
    · rw [hw]
      have hz := (placementWrapTerm_eq_one_iff hqk j).mp hw
      have hj1_prin : j.1 + 1 = principalGapIndex p q k := by
        have hq1 : 1 < q := by
          by_contra hqle
          have hq_eq : q = 1 := by omega
          have hj' : j.1 + 1 < k := by nlinarith
          have hdvd : k ∣ j.1 + 1 + p * k :=
            dvd_trans (dvd_mul_left k q) (Nat.dvd_of_mod_eq_zero hz)
          have hz' : (j.1 + 1 + p * k) % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
          rw [Nat.add_mod, Nat.mul_mod_left, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hj'] at hz'
          omega
        have hp_pos : 0 < p % q := Nat.pos_of_ne_zero fun h0 ↦ by
          have hq_eq := Nat.eq_one_of_dvd_one
            (hcop.symm ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mod_eq_zero h0))
          omega
        have hprin_lt : principalGapIndex p q k < q * k := by
          rw [principalGapIndex_def]
          exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hq hp_pos) hk
        have hfin : (fun a : Fin (q * k) ↦
            (⟨(a.1 + p * k) % (q * k), Nat.mod_lt _ hqk⟩ : Fin (q * k))) ⟨j.1 + 1, hj⟩ =
            (fun a : Fin (q * k) ↦
              (⟨(a.1 + p * k) % (q * k), Nat.mod_lt _ hqk⟩ : Fin (q * k)))
              ⟨principalGapIndex p q k, hprin_lt⟩ :=
          Fin.ext (hz.trans (principalGapIndex_add_shift_mod hq).symm)
        exact congrArg Fin.val ((shift_fin_bijective hqk (p * k)).1 hfin)
      have hge : 1 ≤ gapMultiplicity p q k s ⟨j.1 + 1, by omega⟩ := by
        simp [gapMultiplicity_def, hj1_prin]
      omega
    · have hw0 : placementWrapTerm q k σj = 0 := by
        dsimp only [placementWrapTerm] at hw ⊢; split_ifs at hw ⊢ <;> omega
      rw [hw0]; omega
  · rw [ite_eq_right hj]
    have hle := cumDigit_le_pred_degree (p := p) hd s j
    have hw1 : placementWrapTerm q k σj ≤ 1 := by
      dsimp only [placementWrapTerm]; split_ifs <;> omega
    omega

private lemma exists_placementStepCount_pos_boundary {d p q k : ℕ} (hd : 1 < d) (hq : 0 < q)
    (hk : 0 < k) (hcop : Nat.Coprime p q) (s : Sym (Fin (q * k + 1)) (d - 2)) (j : Fin (q * k))
    (hr : (j.1 + 1) % k = 0) :
    ∃ t : ℕ, t < q ∧ 1 ≤ placementStepCount d p q k s
      ((fun a : Fin (q * k) ↦
        (⟨(a.1 + p * k) % (q * k), Nat.mod_lt _ (Nat.mul_pos hq hk)⟩ : Fin (q * k)))^[t] j) := by
  have hqk : 0 < q * k := Nat.mul_pos hq hk
  let σ : Fin (q * k) → Fin (q * k) := fun a ↦ ⟨(a.1 + p * k) % (q * k), Nat.mod_lt _ hqk⟩
  have hj_mod : j.1 % k = k - 1 := by
    have hlt := Nat.mod_lt j.1 hk
    have h1 : (j.1 % k + 1) % k = 0 := by rw [Nat.mod_add_mod]; exact hr
    by_cases heq : j.1 % k + 1 = k
    · omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
  let i_j := j.1 / k
  have hj_eq : j.1 = i_j * k + (k - 1) := by
    have hdiv := Nat.div_add_mod j.1 k
    dsimp only [i_j]; rw [hj_mod] at hdiv; linarith [mul_comm k (j.1 / k)]
  let φ : Fin q → Fin q := fun t ↦ ⟨(i_j + t.1 * p) % q, Nat.mod_lt _ hq⟩
  have hφ_bij := shift_group_bijective hq hcop i_j
  have hσ_val : ∀ t : Fin q, (σ^[t.1] j).1 = (φ t).1 * k + (k - 1) := fun t ↦ by
    rw [shift_step_iter_val hqk j t.1, hj_eq,
      show i_j * k + (k - 1) + t.1 * (p * k) = i_j * k + (k - 1) + (t.1 * p) * k by ring,
      add_mul_mod_mul hq (Nat.sub_lt hk zero_lt_one)]
  have hwrap_count : ∑ t : Fin q, placementWrapTerm q k (σ (σ^[t.1] j)) ≤ 1 := by
    have hbij2 : Function.Bijective (fun t : Fin q ↦ φ ⟨(t.1 + 1) % q, Nat.mod_lt _ hq⟩) :=
      hφ_bij.comp (shift_fin_bijective hq 1)
    obtain ⟨t₀, ht₀⟩ := hbij2.2 ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩
    calc ∑ t : Fin q, placementWrapTerm q k (σ (σ^[t.1] j))
        ≤ ∑ t : Fin q, (if t = t₀ then (1 : ℤ) else 0) :=
          Finset.sum_le_sum fun t _ ↦ by
            by_cases htt : t = t₀
            · subst htt; rw [ite_eq_left rfl]; dsimp only [placementWrapTerm]; split_ifs <;> omega
            · rw [ite_eq_right htt]
              have hw0 : placementWrapTerm q k (σ (σ^[t.1] j)) = 0 := by
                dsimp only [placementWrapTerm]
                refine ite_eq_left ?_
                rw [← Function.iterate_succ_apply' σ t.1 j, shift_step_iter_val hqk j, hj_eq,
                  show i_j * k + (k - 1) + (t.1 + 1) * (p * k) =
                    i_j * k + (k - 1) + ((t.1 + 1) * p) * k by ring,
                  add_mul_mod_mul hq (Nat.sub_lt hk zero_lt_one)]
                have hmod_φ : (i_j + (t.1 + 1) * p) % q =
                    (φ ⟨(t.1 + 1) % q, Nat.mod_lt _ hq⟩).1 :=
                  Nat.ModEq.add_left i_j (Nat.ModEq.mul_right p (Nat.mod_modEq (t.1 + 1) q).symm)
                rw [hmod_φ]
                have hne : φ ⟨(t.1 + 1) % q, Nat.mod_lt _ hq⟩ ≠
                    ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ :=
                  fun heq ↦ htt (hbij2.1 (heq.trans ht₀.symm))
                have hlt_q1 : (φ ⟨(t.1 + 1) % q, Nat.mod_lt _ hq⟩).1 < q - 1 := by
                  have := (φ ⟨(t.1 + 1) % q, Nat.mod_lt _ hq⟩).isLt
                  have hval : (φ ⟨(t.1 + 1) % q, Nat.mod_lt _ hq⟩).1 ≠ q - 1 :=
                    fun h ↦ hne (Fin.ext h)
                  omega
                have hmul := Nat.mul_le_mul_right k (Nat.lt_iff_add_one_le.mp hlt_q1)
                rw [Nat.add_mul, one_mul, Nat.sub_mul, one_mul] at hmul
                omega
              rw [hw0]
      _ = 1 := by simp
  obtain ⟨t_last, ht_last⟩ := hφ_bij.2 ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩
  have ht_last' : (φ t_last).1 = q - 1 := congrArg Fin.val ht_last
  have hlast_val : (σ^[t_last.1] j).1 = q * k - 1 := by
    rw [hσ_val, ht_last', Nat.sub_mul, one_mul]; omega
  let numTerm : Fin q → ℤ := fun t ↦
    if (σ^[t.1] j).1 + 1 < q * k then
      (gapMultiplicity p q k s ⟨(σ^[t.1] j).1 + 1, by omega⟩ : ℤ)
    else (d : ℤ) + (cumDigit p q k s ⟨0, hqk⟩ : ℤ) - (cumDigit p q k s (σ^[t.1] j) : ℤ)
  have hnum_nn : ∀ t : Fin q, 0 ≤ numTerm t := fun t ↦ by
    dsimp only [numTerm]; split_ifs
    · exact Int.natCast_nonneg _
    · have := cumDigit_le_pred_degree (p := p) hd s (σ^[t.1] j); omega
  have hlast_eq : σ^[t_last.1] j = ⟨q * k - 1, Nat.sub_lt hqk zero_lt_one⟩ := Fin.ext hlast_val
  have hcomp := cumDigit_last_add_compl (p := p) hd hq hk s
  have hlast_ge : 1 ≤ numTerm t_last := by
    dsimp only [numTerm]; rw [ite_eq_right (by omega), hlast_eq, cumDigit_zero s hqk]; omega
  have hpos_sum : 2 ≤ ∑ t : Fin q, numTerm t := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hq) with hq1 | hq1
    · have hprin_val : principalGapIndex p q k = q * k := by
        rw [principalGapIndex_def, ← hq1, Nat.mod_one, Nat.sub_zero]
      have hprin1 : 1 ≤ gapMultiplicity p q k s ⟨q * k, Nat.lt_succ_self _⟩ := by
        simp [gapMultiplicity_def, hprin_val]
      have hlast_ge2 : 2 ≤ numTerm t_last := by
        dsimp only [numTerm]; rw [ite_eq_right (by omega), hlast_eq, cumDigit_zero s hqk]; omega
      calc (2 : ℤ) ≤ numTerm t_last := hlast_ge2
        _ = ∑ t ∈ ({t_last} : Finset (Fin q)), numTerm t := by simp
        _ ≤ ∑ t : Fin q, numTerm t :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ ↦ hnum_nn t
    · have hmod_lt := Nat.mod_lt p hq
      have hp_pos : 0 < p % q := Nat.pos_of_ne_zero fun h0 ↦ by
        have hq_eq := Nat.eq_one_of_dvd_one
          (hcop.symm ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mod_eq_zero h0))
        omega
      let i_p : Fin q := ⟨q - p % q - 1, by omega⟩
      obtain ⟨t_p, ht_p⟩ := hφ_bij.2 i_p
      have ht_p' : (φ t_p).1 = i_p.1 := congrArg Fin.val ht_p
      have htp_ne : t_p ≠ t_last := fun h ↦ by
        have := congrArg (fun t ↦ (φ t).1) h
        rw [ht_p', ht_last'] at this; dsimp only [i_p] at this; omega
      have htp_val : (σ^[t_p.1] j).1 + 1 = principalGapIndex p q k := by
        rw [hσ_val, ht_p']; dsimp only [i_p]
        rw [principalGapIndex_def, show (q - p % q - 1) * k + (k - 1) + 1 =
            (q - p % q - 1) * k + k by omega, ← Nat.add_one_mul]
        congr 1; omega
      have htp_lt : (σ^[t_p.1] j).1 + 1 < q * k := by
        rw [htp_val, principalGapIndex_def]
        exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hq hp_pos) hk
      have htp_ge : 1 ≤ numTerm t_p := by
        dsimp only [numTerm]; rw [ite_eq_left htp_lt]
        have hge1 : 1 ≤ gapMultiplicity p q k s ⟨(σ^[t_p.1] j).1 + 1, by omega⟩ := by
          simp [gapMultiplicity_def, htp_val]
        exact_mod_cast hge1
      calc (2 : ℤ) ≤ numTerm t_p + numTerm t_last := by omega
        _ = ∑ t ∈ ({t_p, t_last} : Finset (Fin q)), numTerm t := (Finset.sum_pair htp_ne).symm
        _ ≤ ∑ t : Fin q, numTerm t :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ ↦ hnum_nn t
  have hsum_step : 1 ≤ ∑ t : Fin q, placementStepCount d p q k s (σ^[t.1] j) := by
    have hsplit : ∑ t : Fin q, placementStepCount d p q k s (σ^[t.1] j) =
        ∑ t : Fin q, numTerm t - ∑ t : Fin q, placementWrapTerm q k (σ (σ^[t.1] j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ rfl
    linarith
  by_contra hnot; push Not at hnot
  have hle0 : ∑ t : Fin q, placementStepCount d p q k s (σ^[t.1] j) ≤ 0 :=
    Finset.sum_nonpos fun t _ ↦ by
      have ht := hnot t.1 t.isLt
      change placementStepCount d p q k s (σ^[t.1] j) < 1 at ht
      omega
  omega

private lemma exists_placementStepCount_pos {d p q k : ℕ} (hd : 1 < d) (hq : 0 < q) (hk : 0 < k)
    (hcop : Nat.Coprime p q) {s : Sym (Fin (q * k + 1)) (d - 2)} (hs : s ∈ validPlacements d q k)
    (j : Fin (q * k)) :
    ∃ t : ℕ, t < q ∧ 1 ≤ placementStepCount d p q k s
      ((fun a : Fin (q * k) ↦
        (⟨(a.1 + p * k) % (q * k), Nat.mod_lt _ (Nat.mul_pos hq hk)⟩ : Fin (q * k)))^[t] j) := by
  by_cases hr : (j.1 + 1) % k = 0
  · exact exists_placementStepCount_pos_boundary hd hq hk hcop s j hr
  · have hqk : 0 < q * k := Nat.mul_pos hq hk
    let σ : Fin (q * k) → Fin (q * k) := fun a ↦ ⟨(a.1 + p * k) % (q * k), Nat.mod_lt _ hqk⟩
    have hr_lt : (j.1 + 1) % k < k := Nat.mod_lt _ hk
    obtain ⟨g, hgs, hgr⟩ := (mem_validPlacements_iff s).mp hs ⟨(j.1 + 1) % k, hr_lt⟩ hr
    have hg_lt : g.1 < q * k := by
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ g.isLt) with hqkeq | hlt
      · have hgr' : g.1 % k = (j.1 + 1) % k := hgr
        rw [hqkeq, Nat.mul_mod_left] at hgr'; exact absurd hgr'.symm hr
      · exact hlt
    let i_j := j.1 / k; let i_g := g.1 / k
    have hj_mod_lt : j.1 % k + 1 < k := by
      have hlt := Nat.mod_lt j.1 hk
      have h1 : (j.1 % k + 1) % k ≠ 0 := by rw [Nat.mod_add_mod]; exact hr
      by_cases heq : j.1 % k + 1 = k
      · rw [heq, Nat.mod_self] at h1; exact absurd rfl h1
      · omega
    have hj_mod_succ : j.1 % k + 1 = (j.1 + 1) % k := by
      rw [← Nat.mod_add_mod j.1 k 1, Nat.mod_eq_of_lt hj_mod_lt]
    have hig_lt : i_g < q := Nat.div_lt_of_lt_mul (by linarith [mul_comm q k])
    obtain ⟨t, ht⟩ := (shift_group_bijective hq hcop i_j).2 ⟨i_g, hig_lt⟩
    have ht_mod : (i_j + t.1 * p) % q = i_g := congrArg Fin.val ht
    refine ⟨t.1, t.isLt, ?_⟩
    have hσ_eq : (σ^[t.1] j).1 + 1 = g.1 := by
      have hj_div : j.1 = i_j * k + j.1 % k := by
        have hdiv := Nat.div_add_mod j.1 k; dsimp only [i_j]; linarith [mul_comm k (j.1 / k)]
      have hg_div : g.1 = i_g * k + (j.1 + 1) % k := by
        have hdiv := Nat.div_add_mod g.1 k; dsimp only [i_g]; rw [hgr] at hdiv
        linarith [mul_comm k (g.1 / k)]
      rw [shift_step_iter_val hqk j t.1, hj_div,
        show i_j * k + j.1 % k + t.1 * (p * k) = i_j * k + j.1 % k + (t.1 * p) * k by ring,
        add_mul_mod_mul hq (Nat.mod_lt j.1 hk), ht_mod, hg_div, ← hj_mod_succ]
      ring
    have hw0 : placementWrapTerm q k (σ (σ^[t.1] j)) = 0 := by
      by_contra hne
      have hw1 : placementWrapTerm q k (σ (σ^[t.1] j)) = 1 := by
        dsimp only [placementWrapTerm] at hne ⊢; split_ifs at hne ⊢ <;> omega
      have hz := (placementWrapTerm_eq_one_iff hqk (σ^[t.1] j)).mp hw1
      have hdvd : k ∣ (σ^[t.1] j).1 + 1 + p * k :=
        dvd_trans ⟨q, mul_comm q k⟩ (Nat.dvd_of_mod_eq_zero hz)
      have hdvd1 : k ∣ (σ^[t.1] j).1 + 1 := (Nat.dvd_add_left ⟨p, mul_comm p k⟩).mp hdvd
      rw [hσ_eq] at hdvd1
      exact hr (hgr.symm.trans (Nat.mod_eq_zero_of_dvd hdvd1))
    have hlt_qk : (σ^[t.1] j).1 + 1 < q * k := hσ_eq ▸ hg_lt
    have hmult : 1 ≤ gapMultiplicity p q k s g := by
      rw [gapMultiplicity_def]; exact le_add_right (Multiset.count_pos.mpr hgs)
    change 1 ≤ (if (σ^[t.1] j).1 + 1 < q * k then
        (gapMultiplicity p q k s ⟨(σ^[t.1] j).1 + 1, by omega⟩ : ℤ)
      else (d : ℤ) + (cumDigit p q k s ⟨0, hqk⟩ : ℤ) - (cumDigit p q k s (σ^[t.1] j) : ℤ)) -
        placementWrapTerm q k (σ (σ^[t.1] j))
    rw [ite_eq_left hlt_qk, hw0, sub_zero]
    have hg_fin : (⟨(σ^[t.1] j).1 + 1, by omega⟩ : Fin (q * k + 1)) = g := Fin.ext hσ_eq
    rw [hg_fin]
    exact_mod_cast hmult

private lemma strictMono_placementPointReal {d p q k : ℕ} (hd : 1 < d) (hq : 0 < q) (hk : 0 < k)
    (hcop : Nat.Coprime p q) {s : Sym (Fin (q * k + 1)) (d - 2)} (hs : s ∈ validPlacements d q k) :
    StrictMono (placementPointReal d p q k s) := by
  have hqk : 0 < q * k := Nat.mul_pos hq hk
  let σ : Fin (q * k) → Fin (q * k) := fun j ↦ ⟨(j.1 + p * k) % (q * k), Nat.mod_lt _ hqk⟩
  let next : Fin (q * k) → Fin (q * k) := fun j ↦ ⟨(j.1 + 1) % (q * k), Nat.mod_lt _ hqk⟩
  let gapLen : Fin (q * k) → ℝ := fun j ↦
    placementPointReal d p q k s (next j) - placementPointReal d p q k s j +
      if j.1 + 1 < q * k then 0 else 1
  have hnext_σ : ∀ j : Fin (q * k), next (σ j) = σ (next j) := fun j ↦ Fin.ext (by
    dsimp only [next, σ]
    rw [Nat.mod_add_mod, show (j.1 + 1) % (q * k) + p * k = p * k + (j.1 + 1) % (q * k) by ring,
      Nat.add_mod_mod]
    congr 1; ring)
  have hrec : ∀ j : Fin (q * k),
      (d : ℝ) * gapLen j - gapLen (σ j) = (placementStepCount d p q k s j : ℝ) := fun j ↦ by
    dsimp only [gapLen, placementStepCount, placementWrapTerm]
    have h1 := mul_placementPointReal (p := p) hd hq s j
    have h2 := mul_placementPointReal (p := p) hd hq s (next j)
    change (d : ℝ) * placementPointReal d p q k s j =
      (cumDigit p q k s j : ℝ) + placementPointReal d p q k s (σ j) at h1
    change (d : ℝ) * placementPointReal d p q k s (next j) =
      (cumDigit p q k s (next j) : ℝ) + placementPointReal d p q k s (σ (next j)) at h2
    rw [hnext_σ j]
    by_cases hj : j.1 + 1 < q * k
    · have hnext_eq : next j = ⟨j.1 + 1, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
      have hsuc := cumDigit_succ (p := p) s j hj
      rw [hnext_eq] at h2
      rw [ite_eq_left hj, add_zero, hnext_eq, mul_sub, h2, h1, hsuc, ite_eq_left hj]
      split_ifs <;> push_cast <;> ring
    · have hnext_eq : next j = ⟨0, hqk⟩ := Fin.ext (by
        dsimp only [next]; rw [show j.1 + 1 = q * k by omega, Nat.mod_self])
      rw [hnext_eq] at h2
      rw [ite_eq_right hj, hnext_eq, mul_add, mul_sub, mul_one, h2, h1, ite_eq_right hj]
      split_ifs <;> push_cast <;> ring
  have hgap_pos : ∀ j : Fin (q * k), 0 < gapLen j := fun j ↦ by
    let f : ℕ → ℝ := fun n ↦ gapLen (σ^[n] j)
    have htele := sum_geom_step_diff (d : ℝ) f q
    have hfq : f q = f 0 := by
      dsimp only [f]; congr 1; rw [Function.iterate_zero_apply]; refine Fin.ext ?_
      rw [shift_step_iter_val hqk j q, show j.1 + q * (p * k) = j.1 + (q * k) * p by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    have hdiff : ((d : ℝ) ^ q - 1) * gapLen j = ∑ t ∈ Finset.range q,
        (d : ℝ) ^ (q - 1 - t) * (placementStepCount d p q k s (σ^[t] j) : ℝ) := by
      calc ((d : ℝ) ^ q - 1) * gapLen j
          = (d : ℝ) ^ q * f 0 - f q := by
            dsimp only [f] at hfq ⊢; rw [hfq, Function.iterate_zero_apply]; ring
        _ = ∑ t ∈ Finset.range q, (d : ℝ) ^ (q - 1 - t) * ((d : ℝ) * f t - f (t + 1)) :=
            htele.symm
        _ = ∑ t ∈ Finset.range q,
              (d : ℝ) ^ (q - 1 - t) * (placementStepCount d p q k s (σ^[t] j) : ℝ) :=
            Finset.sum_congr rfl fun t _ ↦ by
              dsimp only [f]; rw [Function.iterate_succ_apply', hrec]
    obtain ⟨t₀, ht₀, h1⟩ := exists_placementStepCount_pos hd hq hk hcop hs j
    have h1' : (0 : ℤ) < placementStepCount d p q k s (σ^[t₀] j) := by dsimp only [σ]; omega
    have hsum_pos : 0 < ∑ t ∈ Finset.range q,
        (d : ℝ) ^ (q - 1 - t) * (placementStepCount d p q k s (σ^[t] j) : ℝ) := by
      refine Finset.sum_pos' (fun t _ ↦ mul_nonneg (by positivity)
        (Int.cast_nonneg (placementStepCount_nonneg hd hq hk hcop s _)))
        ⟨t₀, Finset.mem_range.mpr ht₀, ?_⟩
      exact mul_pos (pow_pos (by positivity) _) (Int.cast_pos.mpr h1')
    rw [← hdiff] at hsum_pos
    exact (mul_pos_iff_of_pos_left (denom_pos hd hq)).mp hsum_pos
  have hstep_lt : ∀ j : Fin (q * k), ∀ hj : j.1 + 1 < q * k,
      placementPointReal d p q k s j < placementPointReal d p q k s ⟨j.1 + 1, hj⟩ := fun j hj ↦ by
    have hp := hgap_pos j
    have hnext_eq : next j = ⟨j.1 + 1, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
    dsimp only [gapLen] at hp
    rw [ite_eq_left hj, add_zero, hnext_eq, sub_pos] at hp
    exact hp
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  have hab' : a < b := hab
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hab'
  clear hab hab'
  induction m with
  | zero => exact hstep_lt ⟨a, ha⟩ hb
  | succ m ih => exact (ih (by omega)).trans (hstep_lt ⟨a + m + 1, by omega⟩ hb)

/-- Cardinality of `placementToRotationalSet` for valid placements is `q * k`. -/
theorem card_placementToRotationalSet {d p q k : ℕ} (hd : 1 < d) (hq : 0 < q) (hk : 0 < k)
    (hcop : Nat.Coprime p q) {s : Sym (Fin (q * k + 1)) (d - 2)}
    (hs : s ∈ validPlacements d q k) :
    (placementToRotationalSet d p q k s).card = q * k := by
  have hinj : Function.Injective (placementPoint d p q k s) := fun a b hab ↦
    (strictMono_placementPointReal hd hq hk hcop hs).injective
      (by simpa only [← coord_placementPoint hd hq hk hcop] using congrArg UnitAddCircle.coord hab)
  rw [placementToRotationalSet_def, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- `spatialPoint` of `placementToRotationalSet` recovers `placementPoint`. -/
theorem spatialPoint_placementToRotationalSet {d p q k : ℕ} (hd : 1 < d) (hq : 0 < q)
    (hk : 0 < k) (hcop : Nat.Coprime p q) {s : Sym (Fin (q * k + 1)) (d - 2)}
    (hs : s ∈ validPlacements d q k)
    (i : Fin (placementToRotationalSet d p q k s).card) :
    spatialPoint (placementToRotationalSet d p q k s) i =
      placementPoint d p q k s
        ⟨i.1, (card_placementToRotationalSet hd hq hk hcop hs) ▸ i.isLt⟩ := by
  have hmono_real := strictMono_placementPointReal hd hq hk hcop hs
  have hcard := card_placementToRotationalSet hd hq hk hcop hs
  let f : Fin (placementToRotationalSet d p q k s).card → UnitAddCircle :=
    fun a ↦ placementPoint d p q k s ⟨a.1, hcard ▸ a.isLt⟩
  have hf_mono : StrictMono (fun a ↦ UnitAddCircle.coord (f a)) := fun a b hab ↦ by
    dsimp only [f]
    rw [coord_placementPoint hd hq hk hcop, coord_placementPoint hd hq hk hcop]
    exact hmono_real hab
  have hf_range : Set.range f = (placementToRotationalSet d p q k s : Set UnitAddCircle) := by
    ext x
    conv_rhs => rw [Finset.mem_coe, placementToRotationalSet_def, Finset.mem_image]
    simp only [Set.mem_range, Finset.mem_univ, true_and, f]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨_, ha⟩, fun ⟨j, hj⟩ ↦ ⟨⟨j.1, hcard.symm ▸ j.isLt⟩, hj⟩⟩
  exact (congrFun (eq_spatialPoint_of_strictMono_range hf_mono hf_range) i).symm

/-- Every valid placement `s ∈ validPlacements d q k` maps into `rotationalSets d p q k`. -/
theorem placementToRotationalSet_mem_rotationalSets {d p q k : ℕ} (hd : 1 < d) (hq : 0 < q)
    (hk : 0 < k) (hcop : Nat.Coprime p q) {s : Sym (Fin (q * k + 1)) (d - 2)}
    (hs : s ∈ validPlacements d q k) :
    placementToRotationalSet d p q k s ∈ rotationalSets d p q k := by
  rw [mem_rotationalSets_iff, isRotationalSet_iff_shift]
  have hcard := card_placementToRotationalSet hd hq hk hcop hs
  refine ⟨hd, hq, hk, hcop, hcard, fun i ↦ ?_⟩
  rw [spatialPoint_placementToRotationalSet hd hq hk hcop hs i,
    spatialPoint_placementToRotationalSet hd hq hk hcop hs
      ⟨(i.1 + p * k) % (placementToRotationalSet d p q k s).card, Nat.mod_lt _ (Fin.pos i)⟩,
    circleMulMap_placementPoint hd hq s ⟨i.1, hcard ▸ i.isLt⟩]
  congr 1
  exact Fin.ext (by dsimp only; exact congrArg ((i.1 + p * k) % ·) hcard.symm)

end ForwardReconstruction

end Papers.arxiv_2309_11660
