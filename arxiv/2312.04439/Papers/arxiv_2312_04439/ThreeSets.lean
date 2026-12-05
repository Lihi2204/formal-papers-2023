module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Tringali, Weihao Yan, "On power
   monoids and their automorphisms", arXiv:2312.04439, https://arxiv.org/abs/2312.04439, DOI:
   https://doi.org/10.1016/j.jcta.2024.105961. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04439.GapSet

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Special Two-Interval Sumsets and Fixed-Point Three-Sets (`arXiv:2312.04439`)

This module formalizes Proposition `prop:sumset-of-special-2-intervals` and Lemma
`lem:fixing-the-3-sets` (`sect_2.tex:222–306`) of Salvatore Tringali and Weihao Yan,
*On Power Monoids and their Automorphisms* (`arXiv:2312.04439`), on `ReducedFinAddPowerMonoid ℕ`:

1. **Sumset of special `2`-intervals (`prop:sumset-of-special-2-intervals`,
   `sum_natTwoInterval_succ_eq`)**:
   `∑ i ∈ range n, ({0} ∪ ⟦a + i, a + i + 1⟧) = {0} ∪ ⟦a, n * a + n * (n + 1) / 2⟧` whenever
   `n ≥ a + 1`.
2. **Fixing the `3`-sets (`lem:fixing-the-3-sets`)**: when an automorphism `f` fixes `{0, 2, 3}`:
   - `(i)` `1 ∈ X → 1 ∈ f X` (`one_mem_aut_of_one_mem`)
   - `(ii)` `f ({0} ∪ ⟦a, a + 1⟧) = {0} ∪ ⟦a, a + 1⟧` for all `a : ℕ` (`aut_natTwoInterval_succ`)
   - `(iii)` `f ({0} ∪ ⟦a, n * a + n * (n + 1) / 2⟧) = {0} ∪ ⟦a, n * a + n * (n + 1) / 2⟧`
     for all `n ≥ a + 1` (`aut_natTwoInterval_sum_bound`).

## Main declarations

* `Papers.«arxiv-2312.04439».sum_natTwoInterval_succ_eq`
* `Papers.«arxiv-2312.04439».one_mem_aut_of_one_mem`,
  `Papers.«arxiv-2312.04439».aut_natTwoInterval_succ`,
  `Papers.«arxiv-2312.04439».aut_natTwoInterval_sum_bound`

## Source correspondence (`arXiv:2312.04439`)

* `sect_2.tex:222–264` (`\label{prop:sumset-of-special-2-intervals}`):
  `sum_natTwoInterval_succ_eq`.
* `sect_2.tex:266–306` (`\label{lem:fixing-the-3-sets}`): `one_mem_aut_of_one_mem`,
  `aut_natTwoInterval_succ`, `aut_natTwoInterval_sum_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2312_04439

open ReducedFinAddPowerMonoid
open scoped Pointwise

/-! ### 1. Sumsets of special `2`-intervals (`prop:sumset-of-special-2-intervals`) -/

section SpecialTwoIntervals

private lemma sum_range_natTwoInterval_upper (a m : ℕ) :
    ∀ z ∈ ∑ i ∈ Finset.range m, natTwoInterval (a + i) (a + i + 1),
      z = 0 ∨ a ≤ z ∧ z ≤ m * a + m * (m + 1) / 2 := by
  induction m with
  | zero =>
    intro z hz
    rw [Finset.sum_range_zero, mem_zero_iff] at hz
    exact Or.inl hz
  | succ m ih =>
    intro z hz
    rw [Finset.sum_range_succ, mem_add] at hz
    obtain ⟨u, hu, v, hv, rfl⟩ := hz
    rw [mem_natTwoInterval] at hv
    have hdiv : m * (m + 1) / 2 + (m + 1) = (m + 1) * (m + 1 + 1) / 2 := by
      have h2 : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      rw [h2, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    rcases ih u hu with rfl | ⟨hau, hum⟩ <;> rcases hv with rfl | ⟨ham, hvm⟩
    · exact Or.inl rfl
    · right
      have hle : a + m + 1 ≤ (m + 1) * a + (m + 1) * (m + 1 + 1) / 2 := by
        rw [Nat.add_one_mul, ← hdiv]
        omega
      omega
    · right
      have hle : m * a + m * (m + 1) / 2 ≤ (m + 1) * a + (m + 1) * (m + 1 + 1) / 2 := by
        rw [Nat.add_one_mul, ← hdiv]
        omega
      omega
    · right
      have hle : u + v ≤ (m + 1) * a + (m + 1) * (m + 1 + 1) / 2 := by
        rw [Nat.add_one_mul, ← hdiv]
        omega
      omega

private lemma sum_fun_mem_sum {ι : Type*} (t : Finset ι)
    (f : ι → ReducedFinAddPowerMonoid ℕ) (g : ι → ℕ) (hg : ∀ i ∈ t, g i ∈ f i) :
    ∑ i ∈ t, g i ∈ ∑ i ∈ t, f i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.sum_insert hxs]
    exact mem_add.mpr ⟨g x, hg x (Finset.mem_insert_self x s), ∑ i ∈ s, g i,
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi), rfl⟩

private lemma exists_sum_range_pair_succ (lo j : ℕ) (hj : 1 ≤ j) :
    ∀ w : ℕ, j * lo + j * (j - 1) / 2 ≤ w → w ≤ j * lo + j * (j - 1) / 2 + j →
      ∃ x : ℕ → ℕ, (∀ i < j, lo + i ≤ x i ∧ x i ≤ lo + i + 1) ∧
        ∑ i ∈ Finset.range j, x i = w := by
  induction j, hj using Nat.le_induction with
  | base =>
    intro w h1 h2
    simp only [one_mul, Nat.sub_self, Nat.zero_div, add_zero] at h1 h2
    refine ⟨fun _ ↦ w, fun i hi ↦ ?_, by simp⟩
    have hi0 : i = 0 := by omega
    subst hi0
    dsimp only
    omega
  | succ m hm ih =>
    intro w h1 h2
    have hdiv : m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
      have hm1 : 1 ≤ m := hm
      have hsub : m * (m - 1) + 2 * m = (m + 1) * m := by
        zify [hm1]
        ring
      rw [← hsub, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    set B := m * lo + m * (m - 1) / 2
    have hB_lo : (m + 1) * lo + (m + 1) * ((m + 1) - 1) / 2 = B + lo + m := by
      simp only [Nat.add_sub_cancel]
      rw [Nat.add_one_mul, ← hdiv]
      omega
    rw [hB_lo] at h1 h2
    by_cases hsplit : w ≤ B + lo + m + m
    · obtain ⟨x, hx, hsum⟩ := ih (w - (lo + m)) (by omega) (by omega)
      refine ⟨fun i ↦ if i = m then lo + m else x i, fun i hi ↦ ?_, ?_⟩
      · dsimp only
        split_ifs with him
        · subst him; omega
        · exact hx i (by omega)
      · rw [Finset.sum_range_succ]
        simp only [↓reduceIte]
        have hcongr : ∑ i ∈ Finset.range m, (if i = m then lo + m else x i) =
            ∑ i ∈ Finset.range m, x i := Finset.sum_congr rfl fun i hi ↦ by
          rw [Finset.mem_range] at hi
          split_ifs with him
          · omega
          · rfl
        rw [hcongr, hsum]
        omega
    · obtain ⟨x, hx, hsum⟩ := ih (w - (lo + m + 1)) (by omega) (by omega)
      refine ⟨fun i ↦ if i = m then lo + m + 1 else x i, fun i hi ↦ ?_, ?_⟩
      · dsimp only
        split_ifs with him
        · subst him; omega
        · exact hx i (by omega)
      · rw [Finset.sum_range_succ]
        simp only [↓reduceIte]
        have hcongr : ∑ i ∈ Finset.range m, (if i = m then lo + m + 1 else x i) =
            ∑ i ∈ Finset.range m, x i := Finset.sum_congr rfl fun i hi ↦ by
          rw [Finset.mem_range] at hi
          split_ifs with him
          · omega
          · rfl
        rw [hcongr, hsum]
        omega

private lemma block_mem_sum_range_natTwoInterval {a n j k z : ℕ} (hj : 1 ≤ j) (hkj : k + j ≤ n)
    (hlo : j * (a + k) + j * (j - 1) / 2 ≤ z)
    (hhi : z ≤ j * (a + k) + j * (j - 1) / 2 + j) :
    z ∈ ∑ i ∈ Finset.range n, natTwoInterval (a + i) (a + i + 1) := by
  classical
  obtain ⟨x, hx, hsum⟩ := exists_sum_range_pair_succ (a + k) j hj z hlo hhi
  let g : ℕ → ℕ := fun i ↦ if k ≤ i ∧ i < k + j then x (i - k) else 0
  have hg_mem : ∀ i ∈ Finset.range n, g i ∈ natTwoInterval (a + i) (a + i + 1) := by
    intro i _
    dsimp [g]
    split_ifs with h
    · refine mem_natTwoInterval.mpr (Or.inr ?_)
      have hi := hx (i - k) (by omega)
      omega
    · exact (natTwoInterval (a + i) (a + i + 1)).zero_mem
  have hsum_eq : ∑ i ∈ Finset.range n, g i = z := by
    have hsplit :
        Finset.range n = Finset.Ico k (k + j) ∪ (Finset.range n \ Finset.Ico k (k + j)) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_sdiff, Finset.mem_range]
      omega
    have hdisj : Disjoint (Finset.Ico k (k + j)) (Finset.range n \ Finset.Ico k (k + j)) :=
      disjoint_sdiff_self_right
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ i ∈ Finset.range n \ Finset.Ico k (k + j), g i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_Ico] at hi
      dsimp [g]
      split_ifs with h
      · exact absurd h hi.2
      · rfl
    rw [hzero, add_zero]
    have hIco : ∑ i ∈ Finset.Ico k (k + j), g i = ∑ i ∈ Finset.range j, x i := by
      have hcongr : ∑ i ∈ Finset.Ico k (k + j), g i = ∑ i ∈ Finset.Ico k (k + j), x (i - k) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Ico] at hi
        dsimp [g]
        split_ifs with h
        · rfl
        · exact absurd hi h
      rw [hcongr]
      refine Finset.sum_bij (fun i _ ↦ i - k) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
      · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Ico] at hi₁ hi₂; omega
      · intro t ht
        rw [Finset.mem_range] at ht
        exact ⟨k + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    exact hIco.trans hsum
  rw [← hsum_eq]
  exact sum_fun_mem_sum (Finset.range n) (fun i ↦ natTwoInterval (a + i) (a + i + 1)) g hg_mem

/-- **Proposition `prop:sumset-of-special-2-intervals`**: for all `a, n : ℕ` with `n ≥ a + 1`,
`∑ i ∈ range n, ({0} ∪ ⟦a + i, a + i + 1⟧) = {0} ∪ ⟦a, n * a + n * (n + 1) / 2⟧`
(`sect_2.tex:222–264`). -/
theorem sum_natTwoInterval_succ_eq {a n : ℕ} (han : a + 1 ≤ n) :
    (∑ i ∈ Finset.range n, natTwoInterval (a + i) (a + i + 1)) =
      natTwoInterval a (n * a + n * (n + 1) / 2) := by
  ext z
  rw [mem_natTwoInterval]
  constructor
  · exact sum_range_natTwoInterval_upper a n z
  · rintro (rfl | ⟨haz, hz_hi⟩)
    · exact (∑ i ∈ Finset.range n, natTwoInterval (a + i) (a + i + 1)).zero_mem
    · let m : ℕ → ℕ := fun j ↦ a * j + j * (j - 1) / 2
      let M : ℕ → ℕ := fun j ↦ m j + (n - j + 1) * j
      have hm1 : m 1 = a := by simp [m]
      have hMn : M n = n * a + n * (n + 1) / 2 := by
        dsimp [M, m]
        have hn1 : 1 ≤ n := by omega
        have hsub : n * (n - 1) + 2 * n = n * (n + 1) := by
          zify [hn1]
          ring
        have hdiv : n * (n - 1) / 2 + n = n * (n + 1) / 2 := by
          rw [← hsub, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
        rw [Nat.sub_self, zero_add, one_mul, mul_comm a n]
        omega
      have hoverlap : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ n → m (j + 1) ≤ M j := by
        intro j hj1 hjn
        dsimp [M, m]
        have hdiv : j * (j - 1) / 2 + j = (j + 1) * j / 2 := by
          have hsub : j * (j - 1) + 2 * j = (j + 1) * j := by
            zify [hj1]
            ring
          rw [← hsub, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
        have hquad : a ≤ (n - j) * j := by
          have hzn : (n : ℤ) - 1 ≤ ((n - j : ℕ) : ℤ) * (j : ℤ) := by
            have hjj : (j : ℤ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
            have hj1z : (1 : ℤ) ≤ j := by exact_mod_cast hj1
            have hn_j : ((n - j : ℕ) : ℤ) = n - j := Nat.cast_sub (by omega)
            rw [hn_j]
            nlinarith
          have ha_le : (a : ℤ) ≤ (n : ℤ) - 1 := by omega
          have := le_trans ha_le hzn
          exact_mod_cast this
        have hmul : (n - j + 1) * j = (n - j) * j + j := by ring
        rw [hmul, mul_add, mul_one, ← hdiv]
        omega
      have hcover : ∀ r : ℕ, 1 ≤ r → r ≤ n →
          ∀ w : ℕ, a ≤ w → w ≤ M r → ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧ m j ≤ w ∧ w ≤ M j := by
        intro r hr1 hrn
        induction r, hr1 using Nat.le_induction with
        | base =>
          intro w hw1 hw2
          exact ⟨1, le_rfl, le_rfl, hm1.symm ▸ hw1, hw2⟩
        | succ r hr ih =>
          intro w hw1 hw2
          by_cases hwr : w ≤ M r
          · obtain ⟨j, hj1, hjr, h1, h2⟩ := ih (by omega) w hw1 hwr
            exact ⟨j, hj1, Nat.le_succ_of_le hjr, h1, h2⟩
          · have hov := hoverlap r hr hrn
            exact ⟨r + 1, by omega, le_rfl, by omega, hw2⟩
      obtain ⟨j, hj1, hjn, hmj, hMj⟩ := hcover n (by omega) le_rfl z haz (hMn.symm ▸ hz_hi)
      set k := min (n - j) ((z - m j) / j)
      have hkj : k + j ≤ n := by
        have : k ≤ n - j := min_le_left _ _
        omega
      have hj_pos : 0 < j := by omega
      have hlo_block : j * (a + k) + j * (j - 1) / 2 ≤ z := by
        have hk_le : k ≤ (z - m j) / j := min_le_right _ _
        have hmul_le : j * k ≤ j * ((z - m j) / j) := Nat.mul_le_mul_left j hk_le
        have hdiv_le : j * ((z - m j) / j) ≤ z - m j := Nat.mul_div_le (z - m j) j
        have hEq : j * (a + k) + j * (j - 1) / 2 = m j + j * k := by
          dsimp [m]; ring
        rw [hEq]
        omega
      have hhi_block : z ≤ j * (a + k) + j * (j - 1) / 2 + j := by
        have hEq : j * (a + k) + j * (j - 1) / 2 + j = m j + j * k + j := by
          dsimp [m]; ring
        rw [hEq]
        rcases le_total (n - j) ((z - m j) / j) with hmin | hmin
        · have hk_eq : k = n - j := min_eq_left hmin
          rw [hk_eq]
          have hM_eq : M j = m j + j * (n - j) + j := by
            dsimp [M]; ring
          omega
        · have hk_eq : k = (z - m j) / j := min_eq_right hmin
          rw [hk_eq]
          have hlt := Nat.lt_mul_div_succ (z - m j) hj_pos
          have hmul : j * ((z - m j) / j + 1) = j * ((z - m j) / j) + j := by ring
          omega
      exact block_mem_sum_range_natTwoInterval hj1 hkj hlo_block hhi_block

end SpecialTwoIntervals

/-! ### 2. Fixing the `3`-sets (`lem:fixing-the-3-sets`) -/

section FixingThreeSets

private lemma nsmul_zeroTwoThree {k : ℕ} (hk : 1 ≤ k) :
    k • zeroTwoThree = natTwoInterval 2 (3 * k) := by
  induction k, hk using Nat.le_induction with
  | base =>
    ext x
    simp only [one_nsmul, mem_zeroTwoThree, mem_natTwoInterval]
    omega
  | succ m hm ih =>
    rw [succ_nsmul, ih]
    ext x
    simp only [mem_add, mem_natTwoInterval, mem_zeroTwoThree]
    constructor
    · rintro ⟨u, rfl | ⟨hu2, hu3⟩, v, rfl | rfl | rfl, rfl⟩ <;> omega
    · rintro (rfl | ⟨hx2, hx3⟩)
      · exact ⟨0, Or.inl rfl, 0, Or.inl rfl, rfl⟩
      · by_cases hxm : x ≤ 3 * m
        · exact ⟨x, Or.inr ⟨hx2, hxm⟩, 0, Or.inl rfl, add_zero x⟩
        · by_cases hxm2 : x ≤ 3 * m + 2
          · exact ⟨x - 2, Or.inr ⟨by omega, by omega⟩, 2, Or.inr (Or.inl rfl), by omega⟩
          · exact ⟨x - 3, Or.inr ⟨by omega, by omega⟩, 3, Or.inr (Or.inr rfl), by omega⟩

/-- **Lemma `lem:fixing-the-3-sets(i)`**: if an automorphism `f` of `𝒫_{fin,0}(ℕ)` fixes
`{0, 2, 3}` and `1 ∈ X`, then `1 ∈ f X` (`sect_2.tex:271`). -/
theorem one_mem_aut_of_one_mem {f : AddAut (ReducedFinAddPowerMonoid ℕ)}
    (hf : f zeroTwoThree = zeroTwoThree) {X : ReducedFinAddPowerMonoid ℕ} (h1 : 1 ∈ X) :
    1 ∈ f X := by
  set k := natMax X + 1
  have hk_ge : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hk023 : k • zeroTwoThree = natTwoInterval 2 (3 * k) := nsmul_zeroTwoThree hk_ge
  have hsum_eq : X + k • zeroTwoThree = natIcc (3 * k + natMax X) := by
    rw [hk023]
    ext z
    simp only [mem_add, mem_natTwoInterval, mem_natIcc]
    constructor
    · rintro ⟨x, hx, t, rfl | ⟨ht2, ht3⟩, rfl⟩
      · have := le_natMax hx; omega
      · have := le_natMax hx; omega
    · intro hz
      rcases eq_or_ne z 0 with rfl | hz0
      · exact ⟨0, X.zero_mem, 0, Or.inl rfl, rfl⟩
      · rcases eq_or_ne z 1 with rfl | hz1
        · exact ⟨1, h1, 0, Or.inl rfl, rfl⟩
        · by_cases hz3k : z ≤ 3 * k
          · exact ⟨0, X.zero_mem, z, Or.inr ⟨by omega, hz3k⟩, zero_add z⟩
          · refine ⟨natMax X, natMax_mem X, z - natMax X, Or.inr ⟨?_, ?_⟩, ?_⟩ <;> omega
  have hfixed : f (X + k • zeroTwoThree) = natIcc (3 * k + natMax X) := by
    rw [hsum_eq, aut_natIcc f]
  have hf023k : f (k • zeroTwoThree) = natTwoInterval 2 (3 * k) := by
    rw [map_nsmul, hf, hk023]
  have h1_in : 1 ∈ f X + natTwoInterval 2 (3 * k) := by
    rw [← hf023k, ← map_add, hfixed, mem_natIcc]
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := mem_add.mp h1_in
  rw [mem_natTwoInterval] at hv
  rcases hv with rfl | ⟨hv2, _⟩
  · have hu1 : u = 1 := by omega
    exact hu1 ▸ hu
  · omega

private lemma natMaxGap_natTwoInterval_succ {a : ℕ} (ha : 2 ≤ a) :
    natMaxGap (natTwoInterval a (a + 1)) = a := by
  have ha_in : a ∈ natTwoInterval a (a + 1) :=
    mem_natTwoInterval.mpr (Or.inr ⟨le_rfl, Nat.le_succ a⟩)
  have hmem_gap : a ∈ natGapSet (natTwoInterval a (a + 1)) := by
    refine mem_natGapSet_iff.mpr ⟨by omega, 0, (natTwoInterval a (a + 1)).zero_mem,
      mem_natTwoInterval.mpr (Or.inr ⟨by omega, by omega⟩), fun z hz hz0 hza ↦ ?_⟩
    rw [mem_natTwoInterval] at hz
    omega
  apply le_antisymm
  · refine (csSup_le_iff (bddAbove_natGapSet _) ⟨a, hmem_gap⟩).mpr fun d hd ↦ ?_
    obtain ⟨hd0, x, hx, hxd, hno⟩ := mem_natGapSet_iff.mp hd
    rw [mem_natTwoInterval] at hx hxd
    rcases hx with rfl | ⟨hx1, hx2⟩ <;> rcases hxd with h0 | ⟨hd1, hd2⟩
    · omega
    · by_contra hgt
      exact hno a ha_in (by omega) (by omega)
    · omega
    · omega
  · exact le_natMaxGap_of_mem hmem_gap

/-- **Lemma `lem:fixing-the-3-sets(ii)`**: if an automorphism `f` of `𝒫_{fin,0}(ℕ)` fixes
`{0, 2, 3}`, then `f ({0} ∪ ⟦a, a + 1⟧) = {0} ∪ ⟦a, a + 1⟧` for every `a : ℕ`
(`sect_2.tex:275`). -/
theorem aut_natTwoInterval_succ {f : AddAut (ReducedFinAddPowerMonoid ℕ)}
    (hf : f zeroTwoThree = zeroTwoThree) (a : ℕ) :
    f (natTwoInterval a (a + 1)) = natTwoInterval a (a + 1) := by
  rcases Nat.lt_trichotomy a 1 with ha0 | rfl | ha2
  · have ha_eq : a = 0 := by omega
    subst ha_eq
    have h01 : natTwoInterval 0 1 = pair 1 := by
      ext x; simp [mem_natTwoInterval, mem_pair_iff]; omega
    rw [h01, aut_pair f 1]
  · have h12 : natTwoInterval 1 2 = natIcc 2 := by
      ext x; simp [mem_natTwoInterval, mem_natIcc]; omega
    rw [h12, aut_natIcc f 2]
  · set X := natTwoInterval a (a + 1)
    set Y := f X
    have hX_max : natMax X = a + 1 := by
      apply le_antisymm
      · exact natMax_le_iff.mpr fun x hx ↦ by
          rw [mem_natTwoInterval] at hx; rcases hx with rfl | ⟨_, h2⟩ <;> omega
      · exact le_natMax (mem_natTwoInterval.mpr (Or.inr ⟨by omega, le_rfl⟩))
    have hY_max : natMax Y = a + 1 := (natMax_aut f X).trans hX_max
    have hX_gap : natMaxGap X = a := natMaxGap_natTwoInterval_succ ha2
    have hY_gap : natMaxGap Y = a := (natMaxGap_aut f X).trans hX_gap
    have hf_symm : f.symm zeroTwoThree = zeroTwoThree := by
      apply f.injective
      rw [f.apply_symm_apply, hf]
    have h1_not : (1 : ℕ) ∉ Y := by
      intro h1Y
      have h1X : (1 : ℕ) ∈ X := by
        simpa [X, Y] using one_mem_aut_of_one_mem hf_symm h1Y
      rw [mem_natTwoInterval] at h1X
      omega
    have hmid_not : ∀ y : ℕ, 2 ≤ y → y ≤ a - 1 → y ∉ Y := by
      intro y hy2 hya hyY
      obtain ⟨_, x, hx, hxd, hno⟩ :=
        mem_natGapSet_iff.mp (natMaxGap_mem_natGapSet (by omega : 0 < natMaxGap Y))
      rw [hY_gap] at hxd hno
      have hxd_le : x + a ≤ a + 1 := hY_max ▸ le_natMax hxd
      by_cases hyx : y ≤ x
      · omega
      · by_cases hxy : x + a ≤ y
        · omega
        · exact hno y hyY (by omega) (by omega)
    have hne_pair : Y ≠ pair (a + 1) := by
      intro hEq
      have hX_pair : X = pair (a + 1) := f.injective (hEq.trans (aut_pair f (a + 1)).symm)
      have ha_mem : a ∈ pair (a + 1) :=
        hX_pair ▸ mem_natTwoInterval.mpr (Or.inr ⟨le_rfl, by omega⟩)
      rw [mem_pair_iff] at ha_mem
      omega
    have ha_mem_Y : a ∈ Y := by
      by_contra haY
      apply hne_pair
      ext x
      rw [mem_pair_iff]
      constructor
      · intro hx
        have hx_le : x ≤ a + 1 := hY_max ▸ le_natMax hx
        rcases eq_or_ne x 0 with rfl | hx0
        · exact Or.inl rfl
        · rcases eq_or_ne x (a + 1) with rfl | hxa1
          · exact Or.inr rfl
          · exfalso
            rcases eq_or_ne x 1 with rfl | hx1
            · exact h1_not hx
            · rcases eq_or_ne x a with rfl | hxa
              · exact haY hx
              · exact hmid_not x (by omega) (by omega) hx
      · rintro (rfl | rfl)
        · exact Y.zero_mem
        · exact hY_max ▸ natMax_mem Y
    ext x
    rw [mem_natTwoInterval]
    constructor
    · intro hx
      have hx_le : x ≤ a + 1 := hY_max ▸ le_natMax hx
      rcases eq_or_ne x 0 with rfl | hx0
      · exact Or.inl rfl
      · rcases eq_or_ne x 1 with rfl | hx1
        · exact False.elim (h1_not hx)
        · by_cases hxa : a ≤ x
          · exact Or.inr ⟨hxa, hx_le⟩
          · exact False.elim (hmid_not x (by omega) (by omega) hx)
    · rintro (rfl | ⟨hxa, hx_le⟩)
      · exact Y.zero_mem
      · have hcases : x = a ∨ x = a + 1 := by omega
        rcases hcases with rfl | rfl
        · exact ha_mem_Y
        · exact hY_max ▸ natMax_mem Y

/-- **Lemma `lem:fixing-the-3-sets(iii)`**: if an automorphism `f` of `𝒫_{fin,0}(ℕ)` fixes
`{0, 2, 3}`, then `f ({0} ∪ ⟦a, n * a + n * (n + 1) / 2⟧) = {0} ∪ ⟦a, n * a + n * (n + 1) / 2⟧`
for all `a, n : ℕ` with `n ≥ a + 1` (`sect_2.tex:277`). -/
theorem aut_natTwoInterval_sum_bound {f : AddAut (ReducedFinAddPowerMonoid ℕ)}
    (hf : f zeroTwoThree = zeroTwoThree) {a n : ℕ} (han : a + 1 ≤ n) :
    f (natTwoInterval a (n * a + n * (n + 1) / 2)) =
      natTwoInterval a (n * a + n * (n + 1) / 2) := by
  rw [← sum_natTwoInterval_succ_eq han, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ aut_natTwoInterval_succ hf (a + i)

end FixingThreeSets

end Papers.arxiv_2312_04439
