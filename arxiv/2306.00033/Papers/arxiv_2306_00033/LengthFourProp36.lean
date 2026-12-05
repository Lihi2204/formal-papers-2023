module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, Pengfei Guo, "Sign-Balanced
   Pattern-Avoiding Permutation Classes", arXiv:2306.00033 (v1), https://arxiv.org/abs/2306.00033.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00033.LengthFour

/-!
# Proposition 3.6: Sign-Balance of `{1243, 2143}` and Its Symmetry Orbit

Formalization of Proposition 3.6 and the refined $\Omega_1$ and $\Omega^m$ fiber sign-balance
decomposition for $S_n(1243, 2143)$ and its dihedral orbit $\{3421, 3412\}$, $\{4312, 3412\}$, and
$\{2134, 2143\}$ from Junyao Pan and Pengfei Guo, *Sign-Balanced Pattern-Avoiding Permutation
Classes* (`arXiv:2306.00033v1`), formalized under standard Lean axioms.

## Main declarations

- `omegaOne1243`, `omegaM1243`: the $\Omega_1$ and $\Omega^m$ subsets inside intermediate
  maximum-position fibers $X^{(i)} \subseteq S_{k+1}(1243, 2143)$ (`1 < i < k`).
- `isSignBalanced_omegaOne1243`, `isSignBalanced_omegaM1243`: direct adjacent-position (`0 ↔ 1`)
  involution sign-balance proofs for every $\Omega_1$ and $\Omega^m$ (`1 < i`).
- `isSignBalanced_fiberMaxPos_perm1243_perm2143`: sign-balance of each intermediate fiber $X^{(i)}$
  for `1 < i < k`.
- `isSignBalanced_avoidsAllFinset_perm1243_perm2143`, dihedral transports (`perm3421_perm3412`,
  `perm4312_perm3412`, `perm2134_perm2143`), `prop36PatternPairs`,
  `isSignBalanced_of_mem_prop36PatternPairs`, and `isSignBalanced_avoidsPermFinset_prop36_orbit`.

## Source correspondence

Section 3 of `main.tex` (`arXiv:2306.00033v1`), `\label{pan3-17}`
(Proposition 3.6, lines 280–291).

## Formalization Notes

In `main.tex` line 290 (`arXiv:2306.00033v1`), exchanging the values $k - i + 2$ and $m$ (1-indexed)
need not preserve $\{1243, 2143\}$-avoidance between $\Omega^m$ and $\Omega_1$; see
`README.md#formalization-notes` and the counterexamples in
`Papers/arxiv_2306_00033/LengthFourPart2.lean`. Proposition 3.6 itself holds unconditionally as
stated, and each $\Omega_1$ and $\Omega^m$ is proved sign-balanced directly via the adjacent
position involution swapping indices `0` and `1`.
-/

@[expose] public section

namespace Papers.arxiv_2306_00033

open Finset

section Proposition36

private lemma mem_avoidsAllFinset_perm1243_perm2143_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω ∈ avoidsAllFinset n {PatternPerm.perm1243, PatternPerm.perm2143} ↔
      ∀ a b c d : Fin n, a < b → b < c → c < d → ¬ (ω a < ω d ∧ ω b < ω d ∧ ω d < ω c) := by
  rw [mem_avoidsAllFinset, ← avoidsPattern_perm1243_and_perm2143_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩,
    fun ⟨h1, h2⟩ σ hσ ↦ hσ.elim (· ▸ h1) (· ▸ h2)⟩

private lemma insertMax_mem_avoids_perm1243_perm2143_iff {k : ℕ}
    {i : Fin (k + 1)} (hi : i.val ≤ 1 ∨ i = Fin.last k) (π : Equiv.Perm (Fin k)) :
    Equiv.Perm.insertMax π i ∈
        avoidsAllFinset (k + 1) {PatternPerm.perm1243, PatternPerm.perm2143} ↔
      π ∈ avoidsAllFinset k {PatternPerm.perm1243, PatternPerm.perm2143} := by
  constructor
  · intro hμ
    rw [mem_avoidsAllFinset_perm1243_perm2143_iff] at hμ ⊢
    intro a b c d hab hbc hcd ⟨had, hbd, hdc⟩
    exact hμ (i.succAbove a) (i.succAbove b) (i.succAbove c) (i.succAbove d)
      (Fin.strictMono_succAbove i hab) (Fin.strictMono_succAbove i hbc)
      (Fin.strictMono_succAbove i hcd) (by simpa [Equiv.Perm.insertMax_apply_succAbove] using
        ⟨had, hbd, hdc⟩)
  · intro hπ
    rw [mem_avoidsAllFinset_perm1243_perm2143_iff] at hπ ⊢
    intro a b c d hab hbc hcd ⟨had, hbd, hdc⟩
    have hai : a ≠ i := fun ha ↦ by
      subst ha; rw [Equiv.Perm.insertMax_apply_self] at had
      exact not_lt_of_ge (Fin.le_last _) had
    have hbi : b ≠ i := fun hb ↦ by
      subst hb; rw [Equiv.Perm.insertMax_apply_self] at hbd
      exact not_lt_of_ge (Fin.le_last _) hbd
    have hdi : d ≠ i := fun hd ↦ by
      subst hd; rw [Equiv.Perm.insertMax_apply_self] at hdc
      exact not_lt_of_ge (Fin.le_last _) hdc
    have hci : c ≠ i := fun hc ↦ by
      subst hc
      rcases hi with hle1 | hl
      · have hab' : a.val < b.val := hab; have hbc' : b.val < c.val := hbc; omega
      · exact absurd hcd (not_lt_of_ge (hl ▸ Fin.le_last d))
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hai
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hbi
    obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hci
    obtain ⟨d', rfl⟩ := Fin.exists_succAbove_eq hdi
    simp only [Equiv.Perm.insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at had hbd hdc
    exact hπ a' b' c' d' (Fin.succAbove_lt_succAbove_iff.mp hab)
      (Fin.succAbove_lt_succAbove_iff.mp hbc) (Fin.succAbove_lt_succAbove_iff.mp hcd)
      ⟨had, hbd, hdc⟩

/-- In $X^{(i)} \subseteq S_{k+1}(1243, 2143)$ (`1 < i < k`), the subset $\Omega_1$ where the
left prefix values `{π(x) | x < i}` equal `{k - i, ..., k - 1}` (in 1-indexed notation:
`{k - i + 2, ..., k}`). -/
def omegaOne1243 (k : ℕ) (i : Fin (k + 1)) : Finset (Equiv.Perm (Fin (k + 1))) :=
  (fiberMaxPos (avoidsAllFinset (k + 1) {PatternPerm.perm1243, PatternPerm.perm2143}) i).filter
    fun π ↦ ∀ x : Fin (k + 1), x < i → k - i.val ≤ (π x).val

theorem omegaOne1243_def (k : ℕ) (i : Fin (k + 1)) :
    omegaOne1243 k i =
      (fiberMaxPos (avoidsAllFinset (k + 1) {PatternPerm.perm1243, PatternPerm.perm2143}) i).filter
        fun π ↦ ∀ x : Fin (k + 1), x < i → k - i.val ≤ (π x).val := rfl

@[simp, grind =] theorem mem_omegaOne1243 {k : ℕ} {i : Fin (k + 1)}
    {π : Equiv.Perm (Fin (k + 1))} :
    π ∈ omegaOne1243 k i ↔
      π ∈ avoidsAllFinset (k + 1) {PatternPerm.perm1243, PatternPerm.perm2143} ∧
        π i = Fin.last k ∧ ∀ x : Fin (k + 1), x < i → k - i.val ≤ (π x).val := by
  simp only [omegaOne1243_def, Finset.mem_filter, mem_fiberMaxPos, and_assoc]

/-- In $X^{(i)} \subseteq S_{k+1}(1243, 2143)$ (`1 < i < k`), the subset $\Omega^m$ (0-indexed
`m < k - i`, corresponding to 1-indexed `1 ≤ m' ≤ k - i + 1` with `m' = m + 1`) where
`{π(x) | x < i} = {m} ∪ {k - i + 1, ..., k - 1}`. -/
def omegaM1243 (k : ℕ) (i : Fin (k + 1)) (m : ℕ) : Finset (Equiv.Perm (Fin (k + 1))) :=
  (fiberMaxPos (avoidsAllFinset (k + 1) {PatternPerm.perm1243, PatternPerm.perm2143}) i).filter
    fun π ↦ ∃ x₀ : Fin (k + 1), x₀ < i ∧ (π x₀).val = m ∧
      ∀ x : Fin (k + 1), x < i → x ≠ x₀ → k - i.val + 1 ≤ (π x).val

theorem omegaM1243_def (k : ℕ) (i : Fin (k + 1)) (m : ℕ) :
    omegaM1243 k i m =
      (fiberMaxPos (avoidsAllFinset (k + 1) {PatternPerm.perm1243, PatternPerm.perm2143}) i).filter
        fun π ↦ ∃ x₀ : Fin (k + 1), x₀ < i ∧ (π x₀).val = m ∧
          ∀ x : Fin (k + 1), x < i → x ≠ x₀ → k - i.val + 1 ≤ (π x).val := rfl

@[simp, grind =] theorem mem_omegaM1243 {k : ℕ} {i : Fin (k + 1)} {m : ℕ}
    {π : Equiv.Perm (Fin (k + 1))} :
    π ∈ omegaM1243 k i m ↔
      π ∈ avoidsAllFinset (k + 1) {PatternPerm.perm1243, PatternPerm.perm2143} ∧
        π i = Fin.last k ∧
        ∃ x₀ : Fin (k + 1), x₀ < i ∧ (π x₀).val = m ∧
          ∀ x : Fin (k + 1), x < i → x ≠ x₀ → k - i.val + 1 ≤ (π x).val := by
  simp only [omegaM1243_def, Finset.mem_filter, mem_fiberMaxPos, and_assoc]

private lemma card_filter_lt_eq {k : ℕ} (i : Fin (k + 1)) :
    (Finset.univ.filter fun x : Fin (k + 1) ↦ x < i).card = i.val := by
  rw [← Finset.card_range i.val]
  refine Finset.card_bij (fun x _ ↦ x.val)
    (fun x hx ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hx).2))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun t ht ↦ ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_range.mp ht)⟩, rfl⟩)

private lemma card_filter_gt_eq {k : ℕ} (i : Fin (k + 1)) :
    (Finset.univ.filter fun x : Fin (k + 1) ↦ i < x).card = k - i.val := by
  rw [← Nat.card_Ioc i.val k]
  refine Finset.card_bij (fun r _ ↦ r.val)
    (fun r hr ↦ Finset.mem_Ioc.mpr ⟨Fin.lt_def.mp (Finset.mem_filter.mp hr).2,
      Nat.lt_succ_iff.mp r.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun t ht ↦ ⟨⟨t, by have := (Finset.mem_Ioc.mp ht).2; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_Ioc.mp ht).1⟩, rfl⟩)

private lemma fiberMaxPos_perm1243_perm2143_partition {k : ℕ} {i : Fin (k + 1)}
    (hi1 : 1 < i.val) (hik : i.val < k) :
    fiberMaxPos (avoidsAllFinset (k + 1) {PatternPerm.perm1243, PatternPerm.perm2143}) i =
      omegaOne1243 k i ∪
        (Finset.range (k - i.val)).biUnion (fun m ↦ omegaM1243 k i m) := by
  apply Finset.Subset.antisymm
  · intro π hπ
    obtain ⟨hπS, hπi⟩ := mem_fiberMaxPos.mp hπ
    have hav := (mem_avoidsAllFinset_perm1243_perm2143_iff π).mp hπS
    let L : Finset (Fin (k + 1)) := Finset.univ.filter fun x ↦ x < i
    let R : Finset (Fin (k + 1)) := Finset.univ.filter fun x ↦ i < x
    have hRne : R.Nonempty := ⟨Fin.last k, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.lt_def.mpr (by simp; omega)⟩⟩
    obtain ⟨r₀, hr₀, hr₀_max⟩ := R.exists_max_image (fun r ↦ (π r).val) hRne
    have hir₀ : i < r₀ := (Finset.mem_filter.mp hr₀).2
    let M : ℕ := (π r₀).val
    have hMlt : M < k := by
      have hne : π r₀ ≠ Fin.last k := fun h ↦ hir₀.ne' (π.injective (h.trans hπi.symm))
      have := (π r₀).isLt
      have hvalne : (π r₀).val ≠ k := fun h ↦ hne (Fin.ext h)
      omega
    have hR_le : ∀ r : Fin (k + 1), i < r → (π r).val ≤ M := fun r hr ↦
      hr₀_max r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
    let belowM : Finset (Fin (k + 1)) := L.filter fun x ↦ (π x).val < M
    have hbelow_le : belowM.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      have hai : a < i := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      have hbi : b < i := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
      have haM : π a < π r₀ := (Finset.mem_filter.mp ha).2
      have hbM : π b < π r₀ := (Finset.mem_filter.mp hb).2
      have hr₀i : π r₀ < π i := by
        rw [hπi]; exact lt_of_le_of_ne (Fin.le_last _)
          (fun h ↦ hir₀.ne' (π.injective (h.trans hπi.symm)))
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact absurd ⟨haM, hbM, hr₀i⟩ (hav a b i r₀ hab hbi hir₀)
      · rfl
      · exact absurd ⟨hbM, haM, hr₀i⟩ (hav b a i r₀ hba hai hir₀)
    have hLcard : L.card = i.val := card_filter_lt_eq i
    have hRcard : R.card = k - i.val := card_filter_gt_eq i
    have himgR_sub : R.image (fun r ↦ (π r).val) ⊆ Finset.range (M + 1) := by
      intro v hv; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hr₀_max r hr))
    have hR_le_M : k - i.val ≤ M + 1 := by
      have h1 := Finset.card_le_card himgR_sub
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ π.injective (Fin.ext h)), hRcard,
        Finset.card_range] at h1
      exact h1
    have haboveM_card : (L.filter fun x ↦ M < (π x).val).card ≤ k - 1 - M := by
      have himg_sub : (L.filter fun x ↦ M < (π x).val).image (fun x ↦ (π x).val) ⊆
          Finset.Ico (M + 1) k := by
        intro v hv; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        have hxi : x < i := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
        have hxlt : (π x).val < k := by
          have := (π x).isLt
          have hne : (π x).val ≠ k := fun h ↦ hxi.ne (π.injective ((Fin.ext h).trans hπi.symm))
          omega
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hx).2, hxlt⟩
      have h1 := Finset.card_le_card himg_sub
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ π.injective (Fin.ext h)),
        Nat.card_Ico] at h1
      omega
    have hsplitL : belowM.card + (L.filter fun x ↦ M < (π x).val).card = L.card := by
      have hdisj : Disjoint belowM (L.filter fun x ↦ M < (π x).val) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ Nat.lt_asymm h1 h2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext x; simp only [belowM, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1), fun hx ↦ ?_⟩
      have hxi : x < i := (Finset.mem_filter.mp hx).2
      have hne : (π x).val ≠ M := fun h ↦ (hxi.trans hir₀).ne (π.injective (Fin.ext h))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, hgt⟩
    have hsplit1 : belowM.card + (L.filter fun x ↦ M < (π x).val).card = i.val := by
      rw [hsplitL, hLcard]
    have hM_le1 : i.val ≤ 1 + (k - 1 - M) := by
      have h0 : belowM.card ≤ 1 := hbelow_le
      have h1 : (L.filter fun x ↦ M < (π x).val).card ≤ k - 1 - M := haboveM_card
      omega
    have hM_cases : M = k - i.val - 1 ∨ M = k - i.val := by
      have h0 : k - i.val ≤ M + 1 := hR_le_M
      have h1 : M < k := hMlt
      omega
    rcases hM_cases with hM0 | hM1
    · have himgR_eq : R.image (fun r ↦ (π r).val) = Finset.range (k - i.val) := by
        apply Finset.eq_of_subset_of_card_le
        · intro v hv; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
          have hle : (π r).val ≤ M := hr₀_max r hr
          exact Finset.mem_range.mpr (by omega)
        · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ π.injective (Fin.ext h)), hRcard,
            Finset.card_range]
      refine Finset.mem_union_left _ (mem_omegaOne1243.mpr ⟨hπS, hπi, fun x hxi ↦ ?_⟩)
      by_contra hlt
      have hx_mem : (π x).val ∈ Finset.range (k - i.val) := Finset.mem_range.mpr (not_le.mp hlt)
      rw [← himgR_eq, Finset.mem_image] at hx_mem
      obtain ⟨r, hr, heq⟩ := hx_mem
      have hir : i < r := (Finset.mem_filter.mp hr).2
      exact (hxi.trans hir).ne (π.injective (Fin.ext heq.symm))
    · have hbelow1 : belowM.card = 1 := by
        have h1 : (L.filter fun x ↦ M < (π x).val).card ≤ i.val - 1 := by
          have h2 := haboveM_card; omega
        omega
      obtain ⟨x₀, hx₀eq⟩ := Finset.card_eq_one.mp hbelow1
      have hx₀mem : x₀ ∈ belowM := hx₀eq ▸ Finset.mem_singleton_self x₀
      obtain ⟨hx₀L, hx₀lt⟩ := Finset.mem_filter.mp hx₀mem
      have hx₀i : x₀ < i := (Finset.mem_filter.mp hx₀L).2
      have hx₀ltM : (π x₀).val < M := hx₀lt
      have hval_lt_sub : (π x₀).val < k - i.val := by omega
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(π x₀).val, Finset.mem_range.mpr hval_lt_sub,
          mem_omegaM1243.mpr ⟨hπS, hπi, x₀, hx₀i, rfl, fun x hxi hxne ↦ ?_⟩⟩)
      have hxnot : x ∉ belowM := by rw [hx₀eq, Finset.mem_singleton]; exact hxne
      simp only [belowM, L, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hxnot
      have hge := hxnot hxi
      have hne : (π x).val ≠ M := fun h ↦ (hxi.trans hir₀).ne (π.injective (Fin.ext h))
      omega
  · intro π hπ
    rcases Finset.mem_union.mp hπ with h1 | h2
    · exact mem_fiberMaxPos.mpr ⟨(mem_omegaOne1243.mp h1).1, (mem_omegaOne1243.mp h1).2.1⟩
    · obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp h2
      exact mem_fiberMaxPos.mpr ⟨(mem_omegaM1243.mp hm).1, (mem_omegaM1243.mp hm).2.1⟩

private lemma swap_first_pair_preserves_avoids_perm1243_perm2143 {k : ℕ}
    {π : Equiv.Perm (Fin (k + 1))}
    (hπ : π ∈ avoidsAllFinset (k + 1) {PatternPerm.perm1243, PatternPerm.perm2143})
    (hk1 : 1 ≤ k) :
    let j0 : Fin (k + 1) := ⟨0, by omega⟩
    let j1 : Fin (k + 1) := ⟨1, by omega⟩
    π * Equiv.swap j0 j1 ∈
      avoidsAllFinset (k + 1) {PatternPerm.perm1243, PatternPerm.perm2143} := by
  let j0 : Fin (k + 1) := ⟨0, by omega⟩
  let j1 : Fin (k + 1) := ⟨1, by omega⟩
  let s : Equiv.Perm (Fin (k + 1)) := Equiv.swap j0 j1
  have hj01 : j0 < j1 := Fin.lt_def.mpr (by dsimp [j0, j1]; omega)
  have hslt : ∀ x y : Fin (k + 1), x < y → ¬ (x = j0 ∧ y = j1) → s x < s y := fun x y hxy hne ↦ by
    have hxy' : x.val < y.val := hxy
    by_cases hx0 : x = j0
    · have hy1 : y ≠ j1 := fun h ↦ hne ⟨hx0, h⟩
      have h1y : j1 < y := Fin.lt_def.mpr (by
        have hyne : y.val ≠ 1 := fun h ↦ hy1 (Fin.ext h)
        have h0y : 0 < y.val := by rw [hx0] at hxy'; exact hxy'
        dsimp [j1]; omega)
      rw [hx0, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hj01.trans h1y).ne' h1y.ne']
      exact h1y
    · by_cases hx1 : x = j1
      · have hy0 : y ≠ j0 := fun h ↦ by
          have h1' : x.val = 1 := congrArg Fin.val hx1
          have h0' : y.val = 0 := congrArg Fin.val h
          omega
        have hy1 : y ≠ j1 := hx1 ▸ hxy.ne'
        rw [hx1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hy0 hy1]
        exact hj01.trans (hx1 ▸ hxy)
      · have h0x : j0 < x := Fin.lt_def.mpr (by
          have hxne : x.val ≠ 0 := fun h ↦ hx0 (Fin.ext h)
          dsimp [j0]; omega)
        have h1x : j1 < x := Fin.lt_def.mpr (by
          have hxne : x.val ≠ 1 := fun h ↦ hx1 (Fin.ext h)
          have h0x' : 0 < x.val := h0x
          dsimp [j1]; omega)
        rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1,
          Equiv.swap_apply_of_ne_of_ne (h0x.trans hxy).ne' (h1x.trans hxy).ne']
        exact hxy
  rw [mem_avoidsAllFinset_perm1243_perm2143_iff] at hπ ⊢
  intro a b c d hab hbc hcd ⟨had, hbd, hdc⟩
  have hnot_ab : ¬ (a = j0 ∧ b = j1) := fun ⟨ha0, hb1⟩ ↦ by
    have h1c : j1 < c := hb1 ▸ hbc
    have h0c : j0 < c := hj01.trans h1c
    have h1 : π (s a) < π (s d) := had
    have h2 : π (s b) < π (s d) := hbd
    have h3 : π (s d) < π (s c) := hdc
    rw [ha0, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (h0c.trans hcd).ne' (h1c.trans hcd).ne'] at h1
    rw [hb1, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (h0c.trans hcd).ne' (h1c.trans hcd).ne'] at h2
    rw [Equiv.swap_apply_of_ne_of_ne (h0c.trans hcd).ne' (h1c.trans hcd).ne',
      Equiv.swap_apply_of_ne_of_ne h0c.ne' h1c.ne'] at h3
    exact hπ j0 j1 c d hj01 h1c hcd ⟨h2, h1, h3⟩
  have hnot_bc : ¬ (b = j0 ∧ c = j1) := fun ⟨hb0, _⟩ ↦ by
    have hab' : a.val < b.val := hab
    have hbv : b.val = 0 := congrArg Fin.val hb0
    omega
  have hnot_cd : ¬ (c = j0 ∧ d = j1) := fun ⟨hc0, _⟩ ↦ by
    have hab' : a.val < b.val := hab; have hbc' : b.val < c.val := hbc
    have hcv : c.val = 0 := congrArg Fin.val hc0
    omega
  exact hπ (s a) (s b) (s c) (s d)
    (hslt a b hab hnot_ab) (hslt b c hbc hnot_bc) (hslt c d hcd hnot_cd) ⟨had, hbd, hdc⟩

/-- Every $\Omega_1$ subset inside $X^{(i)} \subseteq S_{k+1}(1243, 2143)$ (`1 < i`) is
sign-balanced via the adjacent-position involution swapping indices `0` and `1`. -/
theorem isSignBalanced_omegaOne1243 {k : ℕ} {i : Fin (k + 1)} (hi1 : 1 < i.val) :
    IsSignBalanced (omegaOne1243 k i) := by
  let j0 : Fin (k + 1) := ⟨0, by omega⟩
  let j1 : Fin (k + 1) := ⟨1, by omega⟩
  have hj01 : j0 < j1 := Fin.lt_def.mpr (by dsimp [j0, j1]; omega)
  refine isSignBalanced_of_sign_reversing_involution (fun π ↦ π * Equiv.swap j0 j1)
    (fun π hπ ↦ ?_) (fun _ _ ↦ by rw [mul_assoc, Equiv.swap_mul_self, mul_one])
    (fun π _ ↦ sign_mul_swap π hj01.ne)
  obtain ⟨hπS, hπi, hpref⟩ := mem_omegaOne1243.mp hπ
  refine mem_omegaOne1243.mpr
    ⟨swap_first_pair_preserves_avoids_perm1243_perm2143 hπS (by omega), ?_, fun x hxi ↦ ?_⟩
  · change π (Equiv.swap j0 j1 i) = Fin.last k
    rw [Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ by have := congrArg Fin.val h; dsimp [j0] at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp [j1] at this; omega)]
    exact hπi
  · change k - i.val ≤ (π (Equiv.swap j0 j1 x)).val
    by_cases hx0 : x = j0
    · rw [hx0, Equiv.swap_apply_left]; exact hpref j1 (Fin.lt_def.mpr (by dsimp [j1]; omega))
    · by_cases hx1 : x = j1
      · rw [hx1, Equiv.swap_apply_right]; exact hpref j0 (Fin.lt_def.mpr (by dsimp [j0]; omega))
      · rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1]; exact hpref x hxi

/-- Every $\Omega^m$ subset inside $X^{(i)} \subseteq S_{k+1}(1243, 2143)$ (`1 < i`) is
sign-balanced via the adjacent-position involution swapping indices `0` and `1` (preserving
`{π(x) | x < i}`). -/
theorem isSignBalanced_omegaM1243 {k : ℕ} {i : Fin (k + 1)} (hi1 : 1 < i.val) (m : ℕ) :
    IsSignBalanced (omegaM1243 k i m) := by
  let j0 : Fin (k + 1) := ⟨0, by omega⟩
  let j1 : Fin (k + 1) := ⟨1, by omega⟩
  have hj01 : j0 < j1 := Fin.lt_def.mpr (by dsimp [j0, j1]; omega)
  refine isSignBalanced_of_sign_reversing_involution (fun π ↦ π * Equiv.swap j0 j1)
    (fun π hπ ↦ ?_) (fun _ _ ↦ by rw [mul_assoc, Equiv.swap_mul_self, mul_one])
    (fun π _ ↦ sign_mul_swap π hj01.ne)
  obtain ⟨hπS, hπi, x₀, hx₀i, hx₀m, hother⟩ := mem_omegaM1243.mp hπ
  refine mem_omegaM1243.mpr
    ⟨swap_first_pair_preserves_avoids_perm1243_perm2143 hπS (by omega), ?_,
      Equiv.swap j0 j1 x₀, ?_, ?_, fun x hxi hxne ↦ ?_⟩
  · change π (Equiv.swap j0 j1 i) = Fin.last k
    rw [Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ by have := congrArg Fin.val h; dsimp [j0] at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp [j1] at this; omega)]
    exact hπi
  · by_cases h0 : x₀ = j0
    · rw [h0, Equiv.swap_apply_left]; exact Fin.lt_def.mpr (by dsimp [j1]; omega)
    · by_cases h1 : x₀ = j1
      · rw [h1, Equiv.swap_apply_right]; exact Fin.lt_def.mpr (by dsimp [j0]; omega)
      · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]; exact hx₀i
  · change (π (Equiv.swap j0 j1 (Equiv.swap j0 j1 x₀))).val = m
    simp [hx₀m]
  · change k - i.val + 1 ≤ (π (Equiv.swap j0 j1 x)).val
    have hsne : Equiv.swap j0 j1 x ≠ x₀ := fun h ↦ hxne (by rw [← h, Equiv.swap_apply_self])
    have hsxi : Equiv.swap j0 j1 x < i := by
      by_cases hx0 : x = j0
      · rw [hx0, Equiv.swap_apply_left]; exact Fin.lt_def.mpr (by dsimp [j1]; omega)
      · by_cases hx1 : x = j1
        · rw [hx1, Equiv.swap_apply_right]; exact Fin.lt_def.mpr (by dsimp [j0]; omega)
        · rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1]; exact hxi
    exact hother (Equiv.swap j0 j1 x) hsxi hsne

/-- Every intermediate fiber $X^{(i)} \subseteq S_{k+1}(1243, 2143)$ (`1 < i < k`) is
sign-balanced, proved directly from `isSignBalanced_omegaOne1243` and `isSignBalanced_omegaM1243`.
-/
theorem isSignBalanced_fiberMaxPos_perm1243_perm2143 {k : ℕ} {i : Fin (k + 1)}
    (hi1 : 1 < i.val) (hik : i.val < k) :
    IsSignBalanced
      (fiberMaxPos (avoidsAllFinset (k + 1) {PatternPerm.perm1243, PatternPerm.perm2143}) i) := by
  rw [fiberMaxPos_perm1243_perm2143_partition hi1 hik]
  refine IsSignBalanced.union_of_disjoint ?_ (isSignBalanced_omegaOne1243 hi1)
    (isSignBalanced_biUnion ?_ fun m _ ↦ isSignBalanced_omegaM1243 hi1 m)
  · rw [Finset.disjoint_left]
    intro π h1 h2
    obtain ⟨_, _, hpref⟩ := mem_omegaOne1243.mp h1
    obtain ⟨m, hm, hmπ⟩ := Finset.mem_biUnion.mp h2
    obtain ⟨_, _, x₀, hx₀i, hx₀m, _⟩ := mem_omegaM1243.mp hmπ
    have hle := hpref x₀ hx₀i
    have hm_lt : m < k - i.val := Finset.mem_range.mp hm
    omega
  · intro m₁ hm₁ m₂ hm₂ hne
    change Disjoint (omegaM1243 k i m₁) (omegaM1243 k i m₂)
    rw [Finset.disjoint_left]
    intro π h1 h2
    obtain ⟨_, _, x₁, hx₁i, hx₁m, hoth₁⟩ := mem_omegaM1243.mp h1
    obtain ⟨_, _, x₂, hx₂i, hx₂m, _⟩ := mem_omegaM1243.mp h2
    have hm₂lt : m₂ < k - i.val := Finset.mem_range.mp hm₂
    have hne_x : x₁ ≠ x₂ := fun heq ↦ hne (hx₁m.symm.trans (heq ▸ hx₂m))
    have hle := hoth₁ x₂ hx₂i hne_x.symm
    omega

/-- For every integer `n > 1`, $S_n(1243, 2143)$ is sign-balanced. -/
theorem isSignBalanced_avoidsAllFinset_perm1243_perm2143 {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n {PatternPerm.perm1243, PatternPerm.perm2143}) := by
  refine Nat.le_induction ?_ (fun k hk ih ↦ ?_) n hn
  · rw [avoidsAllFinset_of_lt fun σ hσ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
      rcases hσ with rfl | rfl <;> decide]
    exact isSignBalanced_univ (by decide)
  · refine isSignBalanced_of_forall_fiberMaxPos fun i ↦ ?_
    by_cases hle1 : i.val ≤ 1
    · rw [fiberMaxPos_eq_image_insertMax
          (insertMax_mem_avoids_perm1243_perm2143_iff (Or.inl hle1)),
        isSignBalanced_image_insertMax_iff]
      exact ih
    · by_cases hil : i = Fin.last k
      · subst hil
        rw [fiberMaxPos_eq_image_insertMax
            (insertMax_mem_avoids_perm1243_perm2143_iff (Or.inr rfl)),
          isSignBalanced_image_insertMax_iff]
        exact ih
      · exact isSignBalanced_fiberMaxPos_perm1243_perm2143 (by omega) (Fin.val_lt_last hil)

/-- For every integer `n > 1`, $S_n(3421, 3412)$ is sign-balanced. -/
theorem isSignBalanced_avoidsAllFinset_perm3421_perm3412 {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n {PatternPerm.perm3421, PatternPerm.perm3412}) := by
  have hpat : ({PatternPerm.perm3421, PatternPerm.perm3412} : Finset PatternPerm) =
      patternFinsetReverse {PatternPerm.perm1243, PatternPerm.perm2143} := by decide
  rw [hpat]
  exact (isSignBalanced_avoidsAllFinset_perm1243_perm2143 hn).avoidsAllFinset_reverse

/-- For every integer `n > 1`, $S_n(4312, 3412)$ is sign-balanced. -/
theorem isSignBalanced_avoidsAllFinset_perm4312_perm3412 {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n {perm4312, PatternPerm.perm3412}) := by
  have hpat : ({perm4312, PatternPerm.perm3412} : Finset PatternPerm) =
      patternFinsetComplement {PatternPerm.perm1243, PatternPerm.perm2143} := by decide
  rw [hpat]
  exact (isSignBalanced_avoidsAllFinset_perm1243_perm2143 hn).avoidsAllFinset_complement

/-- For every integer `n > 1`, $S_n(2134, 2143)$ is sign-balanced. -/
theorem isSignBalanced_avoidsAllFinset_perm2134_perm2143 {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n {perm2134, PatternPerm.perm2143}) := by
  have hpat : ({perm2134, PatternPerm.perm2143} : Finset PatternPerm) =
      patternFinsetComplement {PatternPerm.perm3421, PatternPerm.perm3412} := by decide
  rw [hpat]
  exact (isSignBalanced_avoidsAllFinset_perm3421_perm3412 hn).avoidsAllFinset_complement

/-- The four length-4 pattern pairs in the `{1243, 2143}` symmetry orbit. -/
def prop36PatternPairs : Finset (Finset PatternPerm) :=
  {{PatternPerm.perm1243, PatternPerm.perm2143},
   {PatternPerm.perm3421, PatternPerm.perm3412},
   {perm4312, PatternPerm.perm3412},
   {perm2134, PatternPerm.perm2143}}

theorem prop36PatternPairs_def :
    prop36PatternPairs =
      {{PatternPerm.perm1243, PatternPerm.perm2143},
       {PatternPerm.perm3421, PatternPerm.perm3412},
       {perm4312, PatternPerm.perm3412},
       {perm2134, PatternPerm.perm2143}} := rfl

/-- For every `R ∈ prop36PatternPairs` and every integer `n > 1`, $S_n(R)$ is sign-balanced. -/
theorem isSignBalanced_of_mem_prop36PatternPairs {R : Finset PatternPerm}
    (hR : R ∈ prop36PatternPairs) {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n R) := by
  rw [prop36PatternPairs_def] at hR
  simp only [Finset.mem_insert, Finset.mem_singleton] at hR
  rcases hR with rfl | rfl | rfl | rfl
  · exact isSignBalanced_avoidsAllFinset_perm1243_perm2143 hn
  · exact isSignBalanced_avoidsAllFinset_perm3421_perm3412 hn
  · exact isSignBalanced_avoidsAllFinset_perm4312_perm3412 hn
  · exact isSignBalanced_avoidsAllFinset_perm2134_perm2143 hn

/-- `Equiv.Perm (Fin 4)` form of the `{1243, 2143}` orbit sign-balance results. -/
theorem isSignBalanced_avoidsPermFinset_prop36_orbit {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsPermFinset n {PatternPerm.perm1243.perm, PatternPerm.perm2143.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {PatternPerm.perm3421.perm, PatternPerm.perm3412.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {perm4312.perm, PatternPerm.perm3412.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {perm2134.perm, PatternPerm.perm2143.perm}) :=
  ⟨isSignBalanced_avoidsPermFinset_pair (by decide) _ _ (by decide) (by decide)
      (isSignBalanced_avoidsAllFinset_perm1243_perm2143 hn),
   isSignBalanced_avoidsPermFinset_pair (by decide) _ _ (by decide) (by decide)
      (isSignBalanced_avoidsAllFinset_perm3421_perm3412 hn),
   isSignBalanced_avoidsPermFinset_pair (by decide) _ _ (by decide) (by decide)
      (isSignBalanced_avoidsAllFinset_perm4312_perm3412 hn),
   isSignBalanced_avoidsPermFinset_pair (by decide) _ _ (by decide) (by decide)
      (isSignBalanced_avoidsAllFinset_perm2134_perm2143 hn)⟩

end Proposition36

end Papers.arxiv_2306_00033
