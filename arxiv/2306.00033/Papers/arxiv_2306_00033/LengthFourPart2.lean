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

public import Papers.arxiv_2306_00033.LengthFourProp36

/-!
# Proposition 3.7, Value-Swap Counterexamples, Theorem 1.3, and Example 3.8

Formalization of Proposition 3.7 (`{1423, 1432}` symmetry orbit), the refined $\Omega_1$ and
$\Omega^m$ fiber sign-balance decomposition, concrete counterexamples disproving the intermediate
value-swap bijection claims in Propositions 3.6 and 3.7, Theorem 1.3 (all 12 length-4 pattern
pairs), and Example 3.8 (`{1324, 2143}` and `{4231, 3412}` at $n = 5$) from Junyao Pan and Pengfei
Guo, *Sign-Balanced Pattern-Avoiding Permutation Classes* (`arXiv:2306.00033v1`), formalized under
standard Lean axioms.

## Main declarations

- **Proposition 3.7 (`{1423, 1432}` orbit)**: `omegaOne1423`, `omegaM1423`,
  `isSignBalanced_omegaOne1423`, `isSignBalanced_omegaM1423`,
  `isSignBalanced_fiberMaxPos_perm1423_perm1432`,
  `isSignBalanced_avoidsAllFinset_perm1423_perm1432`, dihedral transports (`perm3241_perm2341`,
  `perm4132_perm4123`, `perm2314_perm3214`), `prop37PatternPairs`,
  `isSignBalanced_of_mem_prop37PatternPairs`, and `isSignBalanced_avoidsPermFinset_prop37_orbit`.
- **Value-swap counterexamples**: `swapValues1243`, `not_mapsTo_swapValues1243_omegaOne_to_omegaM`,
  `not_mapsTo_swapValues1243_omegaM_to_omegaOne`, `not_bijOn_swapValues1243_omegaM_omegaOne`,
  `swapValues1423`, `not_mapsTo_swapValues1423_omegaOne_to_omegaM`,
  `not_mapsTo_swapValues1423_omegaM_to_omegaOne`, `not_bijOn_swapValues1423_omegaM_omegaOne`.
- **Theorem 1.3 and Example 3.8**: `theorem13PatternPairs`, `card_theorem13PatternPairs`,
  `isSignBalanced_theorem13PatternPairs`, `isSignBalanced_theorem13_classes`,
  `isSignBalanced_avoidsPermFinset_theorem13_classes`,
  `isSignBalanced_avoidsAllFinset_perm1324_perm2143_of_le_four`,
  `card_fiberMaxPos_five_perm1324_perm2143`,
  `not_isSignBalanced_avoidsAllFinset_five_perm1324_perm2143`,
  `exists_not_isSignBalanced_perm1324_perm2143_and_perm4231_perm3412`, and
  `lengthFour_nonvacuity_witnesses`.

## Source correspondence

Sections 1 and 3 of `main.tex` (`arXiv:2306.00033v1`):
- `\label{pan3-8}` (Proposition 3.7, lines 293–304): `omegaOne1423`, `omegaM1423`,
  `isSignBalanced_omegaOne1423`, `isSignBalanced_omegaM1423`,
  `isSignBalanced_fiberMaxPos_perm1423_perm1432`,
  `isSignBalanced_avoidsAllFinset_perm1423_perm1432`, `prop37PatternPairs`,
  `isSignBalanced_of_mem_prop37PatternPairs`, `isSignBalanced_avoidsPermFinset_prop37_orbit`.
- `\label{pan1-3}` (Theorem 1.3, lines 112–114, 307–308): `theorem13PatternPairs`,
  `isSignBalanced_theorem13PatternPairs`, `isSignBalanced_theorem13_classes`,
  `isSignBalanced_avoidsPermFinset_theorem13_classes`.
- `\label{pan3-9}` (Example 3.8, lines 315–322):
  `isSignBalanced_avoidsAllFinset_perm1324_perm2143_of_le_four`,
  `card_fiberMaxPos_five_perm1324_perm2143`,
  `not_isSignBalanced_avoidsAllFinset_five_perm1324_perm2143`,
  `exists_not_isSignBalanced_perm1324_perm2143_and_perm4231_perm3412`.

## Formalization Notes

- **Intermediate value-swap bijection claims in Propositions 3.6 and 3.7** (`main.tex` lines 290
  and 303, `arXiv:2306.00033v1`): Exchanging the values `k - i + 2` and `m` (1-indexed) inside
  $X^{(i)} \subseteq S_{k+1}(1243, 2143)$ fails to map $\Omega_1$ into $\Omega^m$ (e.g. `k = 5,
  i = 3, m = 1`, `456213 ↦ 156243`, proved in `not_mapsTo_swapValues1243_omegaOne_to_omegaM`) and
  fails to map $\Omega^m$ into $\Omega_1$ (e.g. `k = 6, i = 3, m = 3`, `3671245 ↦ 5671243`, proved
  in `not_mapsTo_swapValues1243_omegaM_to_omegaOne`). Similarly, exchanging `k - i + 1` and `m`
  inside $X^{(i)} \subseteq S_{k+1}(1423, 1432)$ fails from $\Omega_1$ to $\Omega^m$ (e.g. `k = 5,
  i = 4, m = 3`, `354612 ↦ 254613`) and from $\Omega^m$ to $\Omega_1$ (e.g. `k = 6, i = 5, m = 6`,
  `3245716 ↦ 3645712`). Propositions 3.6, 3.7, and Theorem 1.3 remain true and are proved by
  direct involutions on each $\Omega_1$, $\Omega^m$, and boundary fiber.
- **Innocuous typos in proofs**: `main.tex` line 284 writes $S_n(1234, 3214)$ instead of
  $S_n(1243, 2143)$; lines 286 and 299 write $\pi_2 \cdots \pi_k$ for $\pi_2 \cdots \pi_{k+1}$;
  line 297 writes $1 < n \le 4$ for $n > 1$; line 303 writes $S_{i-1}(1243, 2143)$,
  $S_{k-i+1}(1243, 2143)$, $S_{k+1}(1243, 2143)$, and $\bigcup_{m=1}^{k-i+1}$ where
  $\{1423, 1432\}$ and $\bigcup_{m=k-i+2}^k$ are meant; line 318 writes $S_5(2341, 2143)$ for
  $S_5(1324, 2143)$ and $X^{(5)}$ for $X^{(1)}$.
-/

@[expose] public section

namespace Papers.arxiv_2306_00033

open Finset

section Proposition37

private lemma mem_avoidsAllFinset_perm1423_perm1432_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω ∈ avoidsAllFinset n {PatternPerm.perm1423, PatternPerm.perm1432} ↔
      ∀ a b c d : Fin n, a < b → b < c → c < d →
        ¬ (ω a < ω c ∧ ω a < ω d ∧ ω c < ω b ∧ ω d < ω b) := by
  rw [mem_avoidsAllFinset, ← Equiv.Perm.avoidsPattern_perm1432_and_perm1423_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ ⟨h _ (Or.inr rfl), h _ (Or.inl rfl)⟩,
    fun ⟨h1, h2⟩ σ hσ ↦ hσ.elim (· ▸ h2) (· ▸ h1)⟩

private lemma insertMax_mem_avoids_perm1423_perm1432_iff {k : ℕ}
    {i : Fin (k + 1)} (hi : i = 0 ∨ i = ⟨k - 1, by omega⟩ ∨ i = Fin.last k)
    (π : Equiv.Perm (Fin k)) :
    Equiv.Perm.insertMax π i ∈
        avoidsAllFinset (k + 1) {PatternPerm.perm1423, PatternPerm.perm1432} ↔
      π ∈ avoidsAllFinset k {PatternPerm.perm1423, PatternPerm.perm1432} := by
  constructor
  · intro hμ
    rw [mem_avoidsAllFinset_perm1423_perm1432_iff] at hμ ⊢
    intro a b c d hab hbc hcd ⟨hac, had, hcb, hdb⟩
    exact hμ (i.succAbove a) (i.succAbove b) (i.succAbove c) (i.succAbove d)
      (Fin.strictMono_succAbove i hab) (Fin.strictMono_succAbove i hbc)
      (Fin.strictMono_succAbove i hcd) (by simpa [Equiv.Perm.insertMax_apply_succAbove] using
        ⟨hac, had, hcb, hdb⟩)
  · intro hπ
    rw [mem_avoidsAllFinset_perm1423_perm1432_iff] at hπ ⊢
    intro a b c d hab hbc hcd ⟨hac, had, hcb, hdb⟩
    have hai : a ≠ i := fun ha ↦ by
      subst ha; rw [Equiv.Perm.insertMax_apply_self] at hac
      exact not_lt_of_ge (Fin.le_last _) hac
    have hbi : b ≠ i := fun hb ↦ by
      subst hb
      rcases hi with rfl | hk1 | hl
      · exact absurd hab (not_lt_of_ge (Fin.zero_le a))
      · have hbc' : b.val < c.val := hbc; have hcd' : c.val < d.val := hcd
        have hbv : b.val = k - 1 := congrArg Fin.val hk1
        have hdlt : d.val < k + 1 := d.isLt
        omega
      · exact absurd (hbc.trans hcd) (not_lt_of_ge (hl ▸ Fin.le_last d))
    have hci : c ≠ i := fun hc ↦ by
      subst hc; rw [Equiv.Perm.insertMax_apply_self] at hcb
      exact not_lt_of_ge (Fin.le_last _) hcb
    have hdi : d ≠ i := fun hd ↦ by
      subst hd; rw [Equiv.Perm.insertMax_apply_self] at hdb
      exact not_lt_of_ge (Fin.le_last _) hdb
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hai
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hbi
    obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hci
    obtain ⟨d', rfl⟩ := Fin.exists_succAbove_eq hdi
    simp only [Equiv.Perm.insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff]
      at hac had hcb hdb
    exact hπ a' b' c' d' (Fin.succAbove_lt_succAbove_iff.mp hab)
      (Fin.succAbove_lt_succAbove_iff.mp hbc) (Fin.succAbove_lt_succAbove_iff.mp hcd)
      ⟨hac, had, hcb, hdb⟩

/-- In $X^{(i)} \subseteq S_{k+1}(1423, 1432)$ (`0 < i < k - 1`), the subset $\Omega_1$ where
the right suffix values `{π(x) | i < x}` equal `{0, ..., k - i - 1}` (in 1-indexed notation:
`{1, ..., k - i + 1}`). -/
def omegaOne1423 (k : ℕ) (i : Fin (k + 1)) : Finset (Equiv.Perm (Fin (k + 1))) :=
  (fiberMaxPos (avoidsAllFinset (k + 1) {PatternPerm.perm1423, PatternPerm.perm1432}) i).filter
    fun π ↦ ∀ x : Fin (k + 1), i < x → (π x).val < k - i.val

theorem omegaOne1423_def (k : ℕ) (i : Fin (k + 1)) :
    omegaOne1423 k i =
      (fiberMaxPos (avoidsAllFinset (k + 1) {PatternPerm.perm1423, PatternPerm.perm1432}) i).filter
        fun π ↦ ∀ x : Fin (k + 1), i < x → (π x).val < k - i.val := rfl

@[simp, grind =] theorem mem_omegaOne1423 {k : ℕ} {i : Fin (k + 1)}
    {π : Equiv.Perm (Fin (k + 1))} :
    π ∈ omegaOne1423 k i ↔
      π ∈ avoidsAllFinset (k + 1) {PatternPerm.perm1423, PatternPerm.perm1432} ∧
        π i = Fin.last k ∧ ∀ x : Fin (k + 1), i < x → (π x).val < k - i.val := by
  simp only [omegaOne1423_def, Finset.mem_filter, mem_fiberMaxPos, and_assoc]

/-- In $X^{(i)} \subseteq S_{k+1}(1423, 1432)$ (`0 < i < k - 1`), the subset $\Omega^m$ (0-indexed
`k - i ≤ m < k`, corresponding to 1-indexed `k - i + 2 ≤ m' ≤ k` with `m' = m + 1`) where
`{π(x) | i < x} = {0, ..., k - i - 2} ∪ {m}`. -/
def omegaM1423 (k : ℕ) (i : Fin (k + 1)) (m : ℕ) : Finset (Equiv.Perm (Fin (k + 1))) :=
  (fiberMaxPos (avoidsAllFinset (k + 1) {PatternPerm.perm1423, PatternPerm.perm1432}) i).filter
    fun π ↦ ∃ x₀ : Fin (k + 1), i < x₀ ∧ (π x₀).val = m ∧
      ∀ x : Fin (k + 1), i < x → x ≠ x₀ → (π x).val < k - i.val - 1

theorem omegaM1423_def (k : ℕ) (i : Fin (k + 1)) (m : ℕ) :
    omegaM1423 k i m =
      (fiberMaxPos (avoidsAllFinset (k + 1) {PatternPerm.perm1423, PatternPerm.perm1432}) i).filter
        fun π ↦ ∃ x₀ : Fin (k + 1), i < x₀ ∧ (π x₀).val = m ∧
          ∀ x : Fin (k + 1), i < x → x ≠ x₀ → (π x).val < k - i.val - 1 := rfl

@[simp, grind =] theorem mem_omegaM1423 {k : ℕ} {i : Fin (k + 1)} {m : ℕ}
    {π : Equiv.Perm (Fin (k + 1))} :
    π ∈ omegaM1423 k i m ↔
      π ∈ avoidsAllFinset (k + 1) {PatternPerm.perm1423, PatternPerm.perm1432} ∧
        π i = Fin.last k ∧
        ∃ x₀ : Fin (k + 1), i < x₀ ∧ (π x₀).val = m ∧
          ∀ x : Fin (k + 1), i < x → x ≠ x₀ → (π x).val < k - i.val - 1 := by
  simp only [omegaM1423_def, Finset.mem_filter, mem_fiberMaxPos, and_assoc]

private lemma card_filter_lt_eq' {k : ℕ} (i : Fin (k + 1)) :
    (Finset.univ.filter fun x : Fin (k + 1) ↦ x < i).card = i.val := by
  rw [← Finset.card_range i.val]
  refine Finset.card_bij (fun x _ ↦ x.val)
    (fun x hx ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hx).2))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun t ht ↦ ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_range.mp ht)⟩, rfl⟩)

private lemma card_filter_gt_eq' {k : ℕ} (i : Fin (k + 1)) :
    (Finset.univ.filter fun x : Fin (k + 1) ↦ i < x).card = k - i.val := by
  rw [← Nat.card_Ioc i.val k]
  refine Finset.card_bij (fun r _ ↦ r.val)
    (fun r hr ↦ Finset.mem_Ioc.mpr ⟨Fin.lt_def.mp (Finset.mem_filter.mp hr).2,
      Nat.lt_succ_iff.mp r.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun t ht ↦ ⟨⟨t, by have := (Finset.mem_Ioc.mp ht).2; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_Ioc.mp ht).1⟩, rfl⟩)

private lemma fiberMaxPos_perm1423_perm1432_partition {k : ℕ} {i : Fin (k + 1)}
    (hi0 : 0 < i.val) (hik1 : i.val + 1 < k) :
    fiberMaxPos (avoidsAllFinset (k + 1) {PatternPerm.perm1423, PatternPerm.perm1432}) i =
      omegaOne1423 k i ∪
        (Finset.Ico (k - i.val) k).biUnion (fun m ↦ omegaM1423 k i m) := by
  apply Finset.Subset.antisymm
  · intro π hπ
    obtain ⟨hπS, hπi⟩ := mem_fiberMaxPos.mp hπ
    have hav := (mem_avoidsAllFinset_perm1423_perm1432_iff π).mp hπS
    let L : Finset (Fin (k + 1)) := Finset.univ.filter fun x ↦ x < i
    let R : Finset (Fin (k + 1)) := Finset.univ.filter fun x ↦ i < x
    have hLne : L.Nonempty := ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.lt_def.mpr hi0⟩⟩
    obtain ⟨l₀, hl₀, hl₀_min⟩ := L.exists_min_image (fun l ↦ (π l).val) hLne
    have hl₀i : l₀ < i := (Finset.mem_filter.mp hl₀).2
    let m₀ : ℕ := (π l₀).val
    have hm₀_lt : m₀ < k := by
      have hne : π l₀ ≠ Fin.last k := fun h ↦ hl₀i.ne (π.injective (h.trans hπi.symm))
      have := (π l₀).isLt
      have hvalne : (π l₀).val ≠ k := fun h ↦ hne (Fin.ext h)
      omega
    have hL_ge : ∀ l : Fin (k + 1), l < i → m₀ ≤ (π l).val := fun l hl ↦
      hl₀_min l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
    let abovem₀ : Finset (Fin (k + 1)) := R.filter fun x ↦ m₀ < (π x).val
    have habove_le : abovem₀.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro c hc d hd
      have hic : i < c := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
      have hid : i < d := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
      have hm₀c : π l₀ < π c := (Finset.mem_filter.mp hc).2
      have hm₀d : π l₀ < π d := (Finset.mem_filter.mp hd).2
      have hci : π c < π i := by
        rw [hπi]; exact lt_of_le_of_ne (Fin.le_last _)
          (fun h ↦ hic.ne' (π.injective (h.trans hπi.symm)))
      have hdi : π d < π i := by
        rw [hπi]; exact lt_of_le_of_ne (Fin.le_last _)
          (fun h ↦ hid.ne' (π.injective (h.trans hπi.symm)))
      rcases lt_trichotomy c d with hcd | rfl | hdc
      · exact absurd ⟨hm₀c, hm₀d, hci, hdi⟩ (hav l₀ i c d hl₀i hic hcd)
      · rfl
      · exact absurd ⟨hm₀d, hm₀c, hdi, hci⟩ (hav l₀ i d c hl₀i hid hdc)
    have hLcard : L.card = i.val := card_filter_lt_eq' i
    have hRcard : R.card = k - i.val := card_filter_gt_eq' i
    have himgL_sub : L.image (fun l ↦ (π l).val) ⊆ Finset.Ico m₀ k := by
      intro v hv; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hv
      have hli : l < i := (Finset.mem_filter.mp hl).2
      have hlt : (π l).val < k := by
        have := (π l).isLt
        have hne : (π l).val ≠ k := fun h ↦ hli.ne (π.injective ((Fin.ext h).trans hπi.symm))
        omega
      exact Finset.mem_Ico.mpr ⟨hl₀_min l hl, hlt⟩
    have hL_le_m : i.val ≤ k - m₀ := by
      have h1 := Finset.card_le_card himgL_sub
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ π.injective (Fin.ext h)), hLcard,
        Nat.card_Ico] at h1
      exact h1
    have hbelowm_card : (R.filter fun x ↦ (π x).val < m₀).card ≤ m₀ := by
      have himg_sub : (R.filter fun x ↦ (π x).val < m₀).image (fun x ↦ (π x).val) ⊆
          Finset.range m₀ := by
        intro v hv; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      have h1 := Finset.card_le_card himg_sub
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ π.injective (Fin.ext h)),
        Finset.card_range] at h1
      exact h1
    have hsplitR : (R.filter fun x ↦ (π x).val < m₀).card + abovem₀.card = R.card := by
      have hdisj : Disjoint (R.filter fun x ↦ (π x).val < m₀) abovem₀ :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ Nat.lt_asymm h1 h2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext x; simp only [abovem₀, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1), fun hx ↦ ?_⟩
      have hix : i < x := (Finset.mem_filter.mp hx).2
      have hne : (π x).val ≠ m₀ := fun h ↦ (hl₀i.trans hix).ne' (π.injective (Fin.ext h))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, hgt⟩
    have hm₀_cases : m₀ = k - i.val ∨ m₀ = k - i.val - 1 := by
      have h1 : (R.filter fun x ↦ (π x).val < m₀).card + abovem₀.card = k - i.val := by
        rw [hsplitR, hRcard]
      have h2 : abovem₀.card ≤ 1 := habove_le
      have h3 : (R.filter fun x ↦ (π x).val < m₀).card ≤ m₀ := hbelowm_card
      have h4 : i.val ≤ k - m₀ := hL_le_m
      have h5 : m₀ < k := hm₀_lt
      omega
    rcases hm₀_cases with hm1 | hm0
    · have himgL_eq : L.image (fun l ↦ (π l).val) = Finset.Ico (k - i.val) k := by
        apply Finset.eq_of_subset_of_card_le
        · intro v hv; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hv
          have hli : l < i := (Finset.mem_filter.mp hl).2
          have hlt : (π l).val < k := by
            have := (π l).isLt
            have hne : (π l).val ≠ k := fun h ↦ hli.ne (π.injective ((Fin.ext h).trans hπi.symm))
            omega
          have hge : m₀ ≤ (π l).val := hl₀_min l hl
          exact Finset.mem_Ico.mpr ⟨by omega, hlt⟩
        · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ π.injective (Fin.ext h)), hLcard,
            Nat.card_Ico]
          omega
      refine Finset.mem_union_left _ (mem_omegaOne1423.mpr ⟨hπS, hπi, fun x hix ↦ ?_⟩)
      by_contra hge
      have hx_ne : (π x).val ≠ k := fun h ↦ hix.ne' (π.injective ((Fin.ext h).trans hπi.symm))
      have hx_lt : (π x).val < k := by have := (π x).isLt; omega
      have hx_mem : (π x).val ∈ Finset.Ico (k - i.val) k :=
        Finset.mem_Ico.mpr ⟨not_lt.mp hge, hx_lt⟩
      rw [← himgL_eq, Finset.mem_image] at hx_mem
      obtain ⟨l, hl, heq⟩ := hx_mem
      have hli : l < i := (Finset.mem_filter.mp hl).2
      exact (hli.trans hix).ne (π.injective (Fin.ext heq))
    · have habove1 : abovem₀.card = 1 := by
        have h1 : (R.filter fun x ↦ (π x).val < m₀).card + abovem₀.card = k - i.val := by
          rw [hsplitR, hRcard]
        have h2 : abovem₀.card ≤ 1 := habove_le
        have h3 : (R.filter fun x ↦ (π x).val < m₀).card ≤ m₀ := hbelowm_card
        omega
      obtain ⟨x₀, hx₀eq⟩ := Finset.card_eq_one.mp habove1
      have hx₀mem : x₀ ∈ abovem₀ := hx₀eq ▸ Finset.mem_singleton_self x₀
      obtain ⟨hx₀R, hx₀gt⟩ := Finset.mem_filter.mp hx₀mem
      have hx₀i : i < x₀ := (Finset.mem_filter.mp hx₀R).2
      have hx₀lt : (π x₀).val < k := by
        have := (π x₀).isLt
        have hne : (π x₀).val ≠ k := fun h ↦ hx₀i.ne' (π.injective ((Fin.ext h).trans hπi.symm))
        omega
      have hx₀gt_m : m₀ < (π x₀).val := hx₀gt
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(π x₀).val, Finset.mem_Ico.mpr ⟨by omega, hx₀lt⟩,
          mem_omegaM1423.mpr ⟨hπS, hπi, x₀, hx₀i, rfl, fun x hix hxne ↦ ?_⟩⟩)
      have hxnot : x ∉ abovem₀ := by rw [hx₀eq, Finset.mem_singleton]; exact hxne
      simp only [abovem₀, R, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hxnot
      have hle := hxnot hix
      have hne : (π x).val ≠ m₀ := fun h ↦ (hl₀i.trans hix).ne' (π.injective (Fin.ext h))
      omega
  · intro π hπ
    rcases Finset.mem_union.mp hπ with h1 | h2
    · exact mem_fiberMaxPos.mpr ⟨(mem_omegaOne1423.mp h1).1, (mem_omegaOne1423.mp h1).2.1⟩
    · obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp h2
      exact mem_fiberMaxPos.mpr ⟨(mem_omegaM1423.mp hm).1, (mem_omegaM1423.mp hm).2.1⟩

private lemma swap_last_pair_preserves_avoids_perm1423_perm1432 {k : ℕ}
    {π : Equiv.Perm (Fin (k + 1))}
    (hπ : π ∈ avoidsAllFinset (k + 1) {PatternPerm.perm1423, PatternPerm.perm1432})
    (hk2 : 2 ≤ k) :
    let u : Fin (k + 1) := ⟨k - 1, by omega⟩
    let v : Fin (k + 1) := Fin.last k
    π * Equiv.swap u v ∈
      avoidsAllFinset (k + 1) {PatternPerm.perm1423, PatternPerm.perm1432} := by
  let u : Fin (k + 1) := ⟨k - 1, by omega⟩
  let v : Fin (k + 1) := Fin.last k
  let s : Equiv.Perm (Fin (k + 1)) := Equiv.swap u v
  have huv : u < v := Fin.lt_def.mpr (by dsimp [u, v]; omega)
  have hslt : ∀ x y : Fin (k + 1), x < y → ¬ (x = u ∧ y = v) → s x < s y := fun x y hxy hne ↦ by
    have hxy' : x.val < y.val := hxy
    by_cases hxu : x = u
    · have hyv : y ≠ v := fun h ↦ hne ⟨hxu, h⟩
      have hvy : y.val = k := by
        have h1 : u.val < y.val := by rw [← hxu]; exact hxy'
        have h2 : y.val ≤ k := Nat.lt_succ_iff.mp y.isLt
        dsimp [u] at h1; omega
      exact absurd (Fin.ext hvy) hyv
    · by_cases hxv : x = v
      · exfalso
        have h1 : x.val = k := congrArg Fin.val hxv
        have h2 : y.val ≤ k := Nat.lt_succ_iff.mp y.isLt
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
        by_cases hyu : y = u
        · rw [hyu, Equiv.swap_apply_left]; exact (hyu ▸ hxy).trans huv
        · by_cases hyv : y = v
          · have hxu' : x < u := Fin.lt_def.mpr (by
              have h1 : x.val < y.val := hxy'
              have h2 : y.val = k := congrArg Fin.val hyv
              have hne : x.val ≠ k - 1 := fun h ↦ hxu (Fin.ext h)
              dsimp [u]; omega)
            rw [hyv, Equiv.swap_apply_right]; exact hxu'
          · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]; exact hxy
  rw [mem_avoidsAllFinset_perm1423_perm1432_iff] at hπ ⊢
  intro a b c d hab hbc hcd ⟨hac, had, hcb, hdb⟩
  have hnot_cd : ¬ (c = u ∧ d = v) := fun ⟨hcu, hdv⟩ ↦ by
    have hau : a < u := hcu ▸ hab.trans hbc
    have hbu : b < u := hcu ▸ hbc
    have h1 : π (s a) < π (s c) := hac
    have h2 : π (s a) < π (s d) := had
    have h3 : π (s c) < π (s b) := hcb
    have h4 : π (s d) < π (s b) := hdb
    have hsa : s a = a := Equiv.swap_apply_of_ne_of_ne hau.ne (hau.trans huv).ne
    have hsb : s b = b := Equiv.swap_apply_of_ne_of_ne hbu.ne (hbu.trans huv).ne
    rw [hsa, hcu, Equiv.swap_apply_left] at h1
    rw [hsa, hdv, Equiv.swap_apply_right] at h2
    rw [hsb, hcu, Equiv.swap_apply_left] at h3
    rw [hsb, hdv, Equiv.swap_apply_right] at h4
    exact hπ a b u v hab hbu huv ⟨h2, h1, h4, h3⟩
  have hnot_bc : ¬ (b = u ∧ c = v) := fun ⟨_, hcv⟩ ↦ by
    have h1 : c.val = k := congrArg Fin.val hcv
    have h2 : c.val < d.val := hcd
    have h3 : d.val ≤ k := Nat.lt_succ_iff.mp d.isLt
    omega
  have hnot_ab : ¬ (a = u ∧ b = v) := fun ⟨_, hbv⟩ ↦ by
    have h1 : b.val = k := congrArg Fin.val hbv
    have h2 : b.val < c.val := hbc
    have h3 : c.val ≤ k := Nat.lt_succ_iff.mp c.isLt
    omega
  exact hπ (s a) (s b) (s c) (s d)
    (hslt a b hab hnot_ab) (hslt b c hbc hnot_bc) (hslt c d hcd hnot_cd) ⟨hac, had, hcb, hdb⟩

/-- For `i.val + 1 < k`, every $\Omega_1$ subset inside $X^{(i)} \subseteq S_{k+1}(1423, 1432)$ is
sign-balanced via the adjacent-position involution swapping indices `k - 1` and `k`. -/
theorem isSignBalanced_omegaOne1423 {k : ℕ} {i : Fin (k + 1)}
    (hik1 : i.val + 1 < k) : IsSignBalanced (omegaOne1423 k i) := by
  let u : Fin (k + 1) := ⟨k - 1, by omega⟩
  let v : Fin (k + 1) := Fin.last k
  have huv : u < v := Fin.lt_def.mpr (by dsimp [u, v]; omega)
  refine isSignBalanced_of_sign_reversing_involution (fun π ↦ π * Equiv.swap u v)
    (fun π hπ ↦ ?_) (fun _ _ ↦ by rw [mul_assoc, Equiv.swap_mul_self, mul_one])
    (fun π _ ↦ sign_mul_swap π huv.ne)
  obtain ⟨hπS, hπi, hsuff⟩ := mem_omegaOne1423.mp hπ
  refine mem_omegaOne1423.mpr
    ⟨swap_last_pair_preserves_avoids_perm1423_perm1432 hπS (by omega), ?_, fun x hix ↦ ?_⟩
  · change π (Equiv.swap u v i) = Fin.last k
    rw [Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ by have := congrArg Fin.val h; dsimp [u] at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp [v] at this; omega)]
    exact hπi
  · change (π (Equiv.swap u v x)).val < k - i.val
    by_cases hxu : x = u
    · rw [hxu, Equiv.swap_apply_left]; exact hsuff v (Fin.lt_def.mpr (by dsimp [v]; omega))
    · by_cases hxv : x = v
      · rw [hxv, Equiv.swap_apply_right]; exact hsuff u (Fin.lt_def.mpr (by dsimp [u]; omega))
      · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]; exact hsuff x hix

/-- For `i.val + 1 < k`, every $\Omega^m$ subset inside $X^{(i)} \subseteq S_{k+1}(1423, 1432)$ is
sign-balanced via the adjacent-position involution swapping indices `k - 1` and `k`. -/
theorem isSignBalanced_omegaM1423 {k : ℕ} {i : Fin (k + 1)}
    (hik1 : i.val + 1 < k) (m : ℕ) : IsSignBalanced (omegaM1423 k i m) := by
  let u : Fin (k + 1) := ⟨k - 1, by omega⟩
  let v : Fin (k + 1) := Fin.last k
  have huv : u < v := Fin.lt_def.mpr (by dsimp [u, v]; omega)
  refine isSignBalanced_of_sign_reversing_involution (fun π ↦ π * Equiv.swap u v)
    (fun π hπ ↦ ?_) (fun _ _ ↦ by rw [mul_assoc, Equiv.swap_mul_self, mul_one])
    (fun π _ ↦ sign_mul_swap π huv.ne)
  obtain ⟨hπS, hπi, x₀, hx₀i, hx₀m, hsuff⟩ := mem_omegaM1423.mp hπ
  refine mem_omegaM1423.mpr
    ⟨swap_last_pair_preserves_avoids_perm1423_perm1432 hπS (by omega), ?_,
      Equiv.swap u v x₀, ?_, ?_, fun x hix hxne ↦ ?_⟩
  · change π (Equiv.swap u v i) = Fin.last k
    rw [Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ by have := congrArg Fin.val h; dsimp [u] at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp [v] at this; omega)]
    exact hπi
  · by_cases h0 : x₀ = u
    · rw [h0, Equiv.swap_apply_left]; exact Fin.lt_def.mpr (by dsimp [v]; omega)
    · by_cases h1 : x₀ = v
      · rw [h1, Equiv.swap_apply_right]; exact Fin.lt_def.mpr (by dsimp [u]; omega)
      · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]; exact hx₀i
  · change (π (Equiv.swap u v (Equiv.swap u v x₀))).val = m
    simp [hx₀m]
  · change (π (Equiv.swap u v x)).val < k - i.val - 1
    have hsne : Equiv.swap u v x ≠ x₀ := fun h ↦ hxne (by rw [← h, Equiv.swap_apply_self])
    have hsxi : i < Equiv.swap u v x := by
      by_cases hxu : x = u
      · rw [hxu, Equiv.swap_apply_left]; exact Fin.lt_def.mpr (by dsimp [v]; omega)
      · by_cases hxv : x = v
        · rw [hxv, Equiv.swap_apply_right]; exact Fin.lt_def.mpr (by dsimp [u]; omega)
        · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]; exact hix
    exact hsuff (Equiv.swap u v x) hsxi hsne

/-- Every intermediate fiber $X^{(i)} \subseteq S_{k+1}(1423, 1432)$ (`0 < i < k - 1`, corresponding
to 1-indexed `1 < i < k`) is sign-balanced, proved directly from `isSignBalanced_omegaOne1423` and
`isSignBalanced_omegaM1423`. -/
theorem isSignBalanced_fiberMaxPos_perm1423_perm1432 {k : ℕ} {i : Fin (k + 1)}
    (hi0 : 0 < i.val) (hik1 : i.val + 1 < k) :
    IsSignBalanced
      (fiberMaxPos (avoidsAllFinset (k + 1) {PatternPerm.perm1423, PatternPerm.perm1432}) i) := by
  rw [fiberMaxPos_perm1423_perm1432_partition hi0 hik1]
  refine IsSignBalanced.union_of_disjoint ?_ (isSignBalanced_omegaOne1423 hik1)
    (isSignBalanced_biUnion ?_ fun m _ ↦ isSignBalanced_omegaM1423 hik1 m)
  · rw [Finset.disjoint_left]
    intro π h1 h2
    obtain ⟨_, _, hsuff⟩ := mem_omegaOne1423.mp h1
    obtain ⟨m, hm, hmπ⟩ := Finset.mem_biUnion.mp h2
    obtain ⟨_, _, x₀, hx₀i, hx₀m, _⟩ := mem_omegaM1423.mp hmπ
    have hlt := hsuff x₀ hx₀i
    have hm_ge : k - i.val ≤ m := (Finset.mem_Ico.mp hm).1
    omega
  · intro m₁ hm₁ m₂ hm₂ hne
    change Disjoint (omegaM1423 k i m₁) (omegaM1423 k i m₂)
    rw [Finset.disjoint_left]
    intro π h1 h2
    obtain ⟨_, _, x₁, hx₁i, hx₁m, hoth₁⟩ := mem_omegaM1423.mp h1
    obtain ⟨_, _, x₂, hx₂i, hx₂m, _⟩ := mem_omegaM1423.mp h2
    have hm₂ge : k - i.val ≤ m₂ := (Finset.mem_Ico.mp hm₂).1
    have hne_x : x₁ ≠ x₂ := fun heq ↦ hne (hx₁m.symm.trans (heq ▸ hx₂m))
    have hlt := hoth₁ x₂ hx₂i hne_x.symm
    omega

/-- For every integer `n > 1`, $S_n(1423, 1432)$ is sign-balanced. -/
theorem isSignBalanced_avoidsAllFinset_perm1423_perm1432 {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n {PatternPerm.perm1423, PatternPerm.perm1432}) := by
  refine Nat.le_induction ?_ (fun k hk ih ↦ ?_) n hn
  · rw [avoidsAllFinset_of_lt fun σ hσ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
      rcases hσ with rfl | rfl <;> decide]
    exact isSignBalanced_univ (by decide)
  · refine isSignBalanced_of_forall_fiberMaxPos fun i ↦ ?_
    by_cases hi0 : i = 0
    · subst hi0
      rw [fiberMaxPos_eq_image_insertMax
          (insertMax_mem_avoids_perm1423_perm1432_iff (Or.inl rfl)),
        isSignBalanced_image_insertMax_iff]
      exact ih
    · by_cases hik1 : i = ⟨k - 1, by omega⟩
      · subst hik1
        rw [fiberMaxPos_eq_image_insertMax
            (insertMax_mem_avoids_perm1423_perm1432_iff (Or.inr (Or.inl rfl))),
          isSignBalanced_image_insertMax_iff]
        exact ih
      · by_cases hil : i = Fin.last k
        · subst hil
          rw [fiberMaxPos_eq_image_insertMax
              (insertMax_mem_avoids_perm1423_perm1432_iff (Or.inr (Or.inr rfl))),
            isSignBalanced_image_insertMax_iff]
          exact ih
        · have hi0_gt : 0 < i.val := Fin.pos_of_ne_zero hi0
          have hik1_lt : i.val + 1 < k := by
            have hlt : i.val < k := Fin.val_lt_last hil
            have hnek1 : i.val ≠ k - 1 := fun h ↦ hik1 (Fin.ext h)
            omega
          exact isSignBalanced_fiberMaxPos_perm1423_perm1432 hi0_gt hik1_lt

/-- For every integer `n > 1`, $S_n(3241, 2341)$ is sign-balanced. -/
theorem isSignBalanced_avoidsAllFinset_perm3241_perm2341 {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n {PatternPerm.perm3241, PatternPerm.perm2341}) := by
  have hpat : ({PatternPerm.perm3241, PatternPerm.perm2341} : Finset PatternPerm) =
      patternFinsetReverse {PatternPerm.perm1423, PatternPerm.perm1432} := by decide
  rw [hpat]
  exact (isSignBalanced_avoidsAllFinset_perm1423_perm1432 hn).avoidsAllFinset_reverse

/-- For every integer `n > 1`, $S_n(4132, 4123)$ is sign-balanced. -/
theorem isSignBalanced_avoidsAllFinset_perm4132_perm4123 {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n {PatternPerm.perm4132, PatternPerm.perm4123}) := by
  have hpat : ({PatternPerm.perm4132, PatternPerm.perm4123} : Finset PatternPerm) =
      patternFinsetComplement {PatternPerm.perm1423, PatternPerm.perm1432} := by decide
  rw [hpat]
  exact (isSignBalanced_avoidsAllFinset_perm1423_perm1432 hn).avoidsAllFinset_complement

/-- For every integer `n > 1`, $S_n(2314, 3214)$ is sign-balanced. -/
theorem isSignBalanced_avoidsAllFinset_perm2314_perm3214 {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n {PatternPerm.perm2314, perm3214}) := by
  have hpat : ({PatternPerm.perm2314, perm3214} : Finset PatternPerm) =
      patternFinsetComplement {PatternPerm.perm3241, PatternPerm.perm2341} := by decide
  rw [hpat]
  exact (isSignBalanced_avoidsAllFinset_perm3241_perm2341 hn).avoidsAllFinset_complement

/-- The four length-4 pattern pairs in the `{1423, 1432}` symmetry orbit. -/
def prop37PatternPairs : Finset (Finset PatternPerm) :=
  {{PatternPerm.perm1423, PatternPerm.perm1432},
   {PatternPerm.perm3241, PatternPerm.perm2341},
   {PatternPerm.perm4132, PatternPerm.perm4123},
   {PatternPerm.perm2314, perm3214}}

theorem prop37PatternPairs_def :
    prop37PatternPairs =
      {{PatternPerm.perm1423, PatternPerm.perm1432},
       {PatternPerm.perm3241, PatternPerm.perm2341},
       {PatternPerm.perm4132, PatternPerm.perm4123},
       {PatternPerm.perm2314, perm3214}} := rfl

/-- For every `R ∈ prop37PatternPairs` and every integer `n > 1`, $S_n(R)$ is sign-balanced. -/
theorem isSignBalanced_of_mem_prop37PatternPairs {R : Finset PatternPerm}
    (hR : R ∈ prop37PatternPairs) {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n R) := by
  rw [prop37PatternPairs_def] at hR
  simp only [Finset.mem_insert, Finset.mem_singleton] at hR
  rcases hR with rfl | rfl | rfl | rfl
  · exact isSignBalanced_avoidsAllFinset_perm1423_perm1432 hn
  · exact isSignBalanced_avoidsAllFinset_perm3241_perm2341 hn
  · exact isSignBalanced_avoidsAllFinset_perm4132_perm4123 hn
  · exact isSignBalanced_avoidsAllFinset_perm2314_perm3214 hn

/-- `Equiv.Perm (Fin 4)` form of the `{1423, 1432}` orbit sign-balance results. -/
theorem isSignBalanced_avoidsPermFinset_prop37_orbit {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsPermFinset n {PatternPerm.perm1423.perm, PatternPerm.perm1432.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {PatternPerm.perm3241.perm, PatternPerm.perm2341.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {PatternPerm.perm4132.perm, PatternPerm.perm4123.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {PatternPerm.perm2314.perm, perm3214.perm}) :=
  ⟨isSignBalanced_avoidsPermFinset_pair (by decide) _ _ (by decide) (by decide)
      (isSignBalanced_avoidsAllFinset_perm1423_perm1432 hn),
   isSignBalanced_avoidsPermFinset_pair (by decide) _ _ (by decide) (by decide)
      (isSignBalanced_avoidsAllFinset_perm3241_perm2341 hn),
   isSignBalanced_avoidsPermFinset_pair (by decide) _ _ (by decide) (by decide)
      (isSignBalanced_avoidsAllFinset_perm4132_perm4123 hn),
   isSignBalanced_avoidsPermFinset_pair (by decide) _ _ (by decide) (by decide)
      (isSignBalanced_avoidsAllFinset_perm2314_perm3214 hn)⟩

end Proposition37

section ValueSwapCounterexamples

private lemma mem_avoidsAllFinset_perm1243_perm2143_local {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω ∈ avoidsAllFinset n {PatternPerm.perm1243, PatternPerm.perm2143} ↔
      ∀ a b c d : Fin n, a < b → b < c → c < d → ¬ (ω a < ω d ∧ ω b < ω d ∧ ω d < ω c) := by
  rw [mem_avoidsAllFinset, ← avoidsPattern_perm1243_and_perm2143_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩,
    fun ⟨h1, h2⟩ σ hσ ↦ hσ.elim (· ▸ h1) (· ▸ h2)⟩

private def permFromVec {n : ℕ} (v : Fin n → Fin n) (hv : Function.Bijective v) :
    Equiv.Perm (Fin n) :=
  let hne : ∀ y : Fin n, (Finset.univ.filter fun x ↦ v x = y).Nonempty := fun y ↦ by
    obtain ⟨x, rfl⟩ := hv.2 y
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  { toFun := v
    invFun := fun y ↦ (Finset.univ.filter fun x ↦ v x = y).min' (hne y)
    left_inv := fun x ↦ by
      have hsub : (Finset.univ.filter fun z ↦ v z = v x) = {x} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ hv.1 h, fun h ↦ h ▸ rfl⟩
      simp [hsub]
    right_inv := fun y ↦ (Finset.mem_filter.mp (Finset.min'_mem _ (hne y))).2 }

@[simp] private lemma permFromVec_apply {n : ℕ} (v : Fin n → Fin n) (hv : Function.Bijective v)
    (x : Fin n) : permFromVec v hv x = v x := rfl

private def perm6_456213 : Equiv.Perm (Fin 6) :=
  permFromVec ![3, 4, 5, 1, 0, 2] (by decide)

private def perm7_3671245 : Equiv.Perm (Fin 7) :=
  permFromVec ![2, 5, 6, 0, 1, 3, 4] (by decide)

private def perm6_354612 : Equiv.Perm (Fin 6) :=
  permFromVec ![2, 4, 3, 5, 0, 1] (by decide)

private def perm7_3245716 : Equiv.Perm (Fin 7) :=
  permFromVec ![2, 1, 3, 4, 6, 0, 5] (by decide)

/-- Value-swap operation on `S_{k+1}` exchanging the 0-indexed values `k - i.val` (1-indexed
`k - i_1idx + 2`) and `m` (`0 ≤ m < k - i`, 1-indexed `1 ≤ m' ≤ k - i_1idx + 1`). -/
def swapValues1243 (k : ℕ) (i : Fin (k + 1)) (m : ℕ) (hm : m < k + 1)
    (π : Equiv.Perm (Fin (k + 1))) : Equiv.Perm (Fin (k + 1)) :=
  Equiv.swap ⟨k - i.val, by omega⟩ ⟨m, hm⟩ * π

theorem swapValues1243_def (k : ℕ) (i : Fin (k + 1)) (m : ℕ) (hm : m < k + 1)
    (π : Equiv.Perm (Fin (k + 1))) :
    swapValues1243 k i m hm π = Equiv.swap ⟨k - i.val, by omega⟩ ⟨m, hm⟩ * π := rfl

private lemma mem_omegaOne1243_520 :
    let k : ℕ := 5
    let i : Fin (k + 1) := ⟨2, by decide⟩
    perm6_456213 ∈ omegaOne1243 k i := by
  intro k i
  rw [mem_omegaOne1243]
  refine ⟨(mem_avoidsAllFinset_perm1243_perm2143_local _).mpr ?_,
    Fin.ext (by simp [perm6_456213]; rfl), ?_⟩
  · intro a b c d hab hbc hcd ⟨had, hbd, hdc⟩
    simp only [perm6_456213, permFromVec_apply] at had hbd hdc
    revert a b c d hab hbc hcd had hbd hdc; decide
  · intro x hx
    simp only [perm6_456213, permFromVec_apply]
    revert x hx; decide

private lemma not_mem_omegaM1243_swap_520 :
    let k : ℕ := 5
    let i : Fin (k + 1) := ⟨2, by decide⟩
    let m : ℕ := 0
    swapValues1243 k i m (by decide) perm6_456213 ∉ omegaM1243 k i m := by
  intro k i m hmem
  have hav := (mem_avoidsAllFinset_perm1243_perm2143_local _).mp (mem_omegaM1243.mp hmem).1
  have hbad := hav 0 3 4 5 (by decide) (by decide) (by decide)
  simp only [swapValues1243, Equiv.Perm.mul_apply, perm6_456213, permFromVec_apply] at hbad
  exact hbad (by decide)

/-- Counterexample (`k = 5, i = 2` i.e. 1-indexed `i = 3`, `m = 0` i.e. 1-indexed `m = 1`):
`π = 456213 ∈ Ω_1`, yet swapping values `4` and `1` produces `156243`, which contains `1243`
at positions `(0, 3, 4, 5)`. -/
theorem not_mapsTo_swapValues1243_omegaOne_to_omegaM :
    let k : ℕ := 5
    let i : Fin (k + 1) := ⟨2, by decide⟩
    let m : ℕ := 0
    ∃ π ∈ omegaOne1243 k i, swapValues1243 k i m (by decide) π ∉ omegaM1243 k i m :=
  ⟨perm6_456213, mem_omegaOne1243_520, not_mem_omegaM1243_swap_520⟩

private lemma mem_omegaM1243_622 :
    let k : ℕ := 6
    let i : Fin (k + 1) := ⟨2, by decide⟩
    let m : ℕ := 2
    perm7_3671245 ∈ omegaM1243 k i m := by
  intro k i m
  rw [mem_omegaM1243]
  refine ⟨(mem_avoidsAllFinset_perm1243_perm2143_local _).mpr ?_,
    Fin.ext (by simp [perm7_3671245]; rfl),
    ⟨0, by decide, by simp [perm7_3671245]; rfl, ?_⟩⟩
  · intro a b c d hab hbc hcd ⟨had, hbd, hdc⟩
    simp only [perm7_3671245, permFromVec_apply] at had hbd hdc
    revert a b c d hab hbc hcd had hbd hdc; decide
  · intro x hx hne
    simp only [perm7_3671245, permFromVec_apply]
    revert x hx hne; decide

private lemma not_mem_omegaOne1243_swap_622 :
    let k : ℕ := 6
    let i : Fin (k + 1) := ⟨2, by decide⟩
    let m : ℕ := 2
    swapValues1243 k i m (by decide) perm7_3671245 ∉ omegaOne1243 k i := by
  intro k i m hmem
  have hav := (mem_avoidsAllFinset_perm1243_perm2143_local _).mp (mem_omegaOne1243.mp hmem).1
  have hbad := hav 3 4 5 6 (by decide) (by decide) (by decide)
  simp only [swapValues1243, Equiv.Perm.mul_apply, perm7_3671245, permFromVec_apply] at hbad
  exact hbad (by decide)

/-- Reverse counterexample (`k = 6, i = 2` i.e. 1-indexed `i = 3`, `m = 2` i.e. 1-indexed `m = 3`):
`π = 3671245 ∈ Ω^3`, yet swapping values `5` and `3` gives `5671243`, which contains `1243`. -/
theorem not_mapsTo_swapValues1243_omegaM_to_omegaOne :
    let k : ℕ := 6; let i : Fin (k + 1) := ⟨2, by decide⟩; let m : ℕ := 2
    ∃ π ∈ omegaM1243 k i m, swapValues1243 k i m (by decide) π ∉ omegaOne1243 k i :=
  ⟨perm7_3671245, mem_omegaM1243_622, not_mem_omegaOne1243_swap_622⟩

/-- `swapValues1243` is not a bijection from `omegaM1243 6 2 2` to `omegaOne1243 6 2`. -/
theorem not_bijOn_swapValues1243_omegaM_omegaOne :
    let k : ℕ := 6; let i : Fin (k + 1) := ⟨2, by decide⟩; let m : ℕ := 2
    ¬ Set.BijOn (swapValues1243 k i m (by decide))
        (omegaM1243 k i m : Set (Equiv.Perm (Fin (k + 1))))
        (omegaOne1243 k i : Set (Equiv.Perm (Fin (k + 1)))) := by
  intro k i m hbij
  obtain ⟨π, hπ, hnot⟩ := not_mapsTo_swapValues1243_omegaM_to_omegaOne
  exact hnot (hbij.mapsTo hπ)

/-- Value-swap operation on `S_{k+1}` (`i.val < k`) exchanging the 0-indexed values
`k - i.val - 1` (1-indexed `k - i_1idx + 1`) and `m` (`k - i ≤ m < k`, 1-indexed
`k - i_1idx + 2 ≤ m' ≤ k`). -/
def swapValues1423 (k : ℕ) (i : Fin (k + 1)) (hi : i.val < k) (m : ℕ) (hm : m < k + 1)
    (π : Equiv.Perm (Fin (k + 1))) : Equiv.Perm (Fin (k + 1)) :=
  Equiv.swap ⟨k - i.val - 1, by omega⟩ ⟨m, hm⟩ * π

theorem swapValues1423_def (k : ℕ) (i : Fin (k + 1)) (hi : i.val < k) (m : ℕ) (hm : m < k + 1)
    (π : Equiv.Perm (Fin (k + 1))) :
    swapValues1423 k i hi m hm π = Equiv.swap ⟨k - i.val - 1, by omega⟩ ⟨m, hm⟩ * π := rfl

private lemma mem_omegaOne1423_532 :
    let k : ℕ := 5; let i : Fin (k + 1) := ⟨3, by decide⟩
    perm6_354612 ∈ omegaOne1423 k i := by
  intro k i
  rw [mem_omegaOne1423]
  refine ⟨(mem_avoidsAllFinset_perm1423_perm1432_iff _).mpr ?_,
    Fin.ext (by simp [perm6_354612]; rfl), ?_⟩
  · intro a b c d hab hbc hcd ⟨hac, had, hcb, hdb⟩
    simp only [perm6_354612, permFromVec_apply] at hac had hcb hdb
    revert a b c d hab hbc hcd hac had hcb hdb; decide
  · intro x hx; simp only [perm6_354612, permFromVec_apply]; revert x hx; decide

private lemma not_mem_omegaM1423_swap_532 :
    let k : ℕ := 5; let i : Fin (k + 1) := ⟨3, by decide⟩; let m : ℕ := 2
    swapValues1423 k i (by decide) m (by decide) perm6_354612 ∉ omegaM1423 k i m := by
  intro k i m hmem
  have hav := (mem_avoidsAllFinset_perm1423_perm1432_iff _).mp (mem_omegaM1423.mp hmem).1
  have hbad := hav 0 1 2 5 (by decide) (by decide) (by decide)
  simp only [swapValues1423, Equiv.Perm.mul_apply, perm6_354612, permFromVec_apply] at hbad
  exact hbad (by decide)

/-- Counterexample (`k = 5, i = 3` i.e. 1-indexed `i = 4`, `m = 2` i.e. 1-indexed `m = 3`):
`π = 354612 ∈ Ω_1`, yet swapping values `3` and `2` gives `254613`, which contains `1432`
at positions `(0, 1, 2, 5)`. -/
theorem not_mapsTo_swapValues1423_omegaOne_to_omegaM :
    let k : ℕ := 5; let i : Fin (k + 1) := ⟨3, by decide⟩; let m : ℕ := 2
    ∃ π ∈ omegaOne1423 k i, swapValues1423 k i (by decide) m (by decide) π ∉ omegaM1423 k i m :=
  ⟨perm6_354612, mem_omegaOne1423_532, not_mem_omegaM1423_swap_532⟩

private lemma mem_omegaM1423_645 :
    let k : ℕ := 6; let i : Fin (k + 1) := ⟨4, by decide⟩; let m : ℕ := 5
    perm7_3245716 ∈ omegaM1423 k i m := by
  intro k i m
  rw [mem_omegaM1423]
  refine ⟨(mem_avoidsAllFinset_perm1423_perm1432_iff _).mpr ?_,
    Fin.ext (by simp [perm7_3245716]; rfl),
    ⟨6, by decide, by simp [perm7_3245716]; rfl, ?_⟩⟩
  · intro a b c d hab hbc hcd ⟨hac, had, hcb, hdb⟩
    simp only [perm7_3245716, permFromVec_apply] at hac had hcb hdb
    revert a b c d hab hbc hcd hac had hcb hdb; decide
  · intro x hx hne; simp only [perm7_3245716, permFromVec_apply]; revert x hx hne; decide

private lemma not_mem_omegaOne1423_swap_645 :
    let k : ℕ := 6; let i : Fin (k + 1) := ⟨4, by decide⟩; let m : ℕ := 5
    swapValues1423 k i (by decide) m (by decide) perm7_3245716 ∉ omegaOne1423 k i := by
  intro k i m hmem
  have hav := (mem_avoidsAllFinset_perm1423_perm1432_iff _).mp (mem_omegaOne1423.mp hmem).1
  have hbad := hav 0 1 2 3 (by decide) (by decide) (by decide)
  simp only [swapValues1423, Equiv.Perm.mul_apply, perm7_3245716, permFromVec_apply] at hbad
  exact hbad (by decide)

/-- Reverse counterexample (`k = 6, i = 4` i.e. 1-indexed `i = 5`, `m = 5` i.e. 1-indexed `m = 6`):
`π = 3245716 ∈ Ω^6`, yet swapping values `2` and `6` gives `3645712`, which contains `1423`
at positions `(0, 1, 2, 3)`. -/
theorem not_mapsTo_swapValues1423_omegaM_to_omegaOne :
    let k : ℕ := 6; let i : Fin (k + 1) := ⟨4, by decide⟩; let m : ℕ := 5
    ∃ π ∈ omegaM1423 k i m, swapValues1423 k i (by decide) m (by decide) π ∉ omegaOne1423 k i :=
  ⟨perm7_3245716, mem_omegaM1423_645, not_mem_omegaOne1423_swap_645⟩

/-- `swapValues1423` is not a bijection from `omegaM1423 6 4 5` to `omegaOne1423 6 4`. -/
theorem not_bijOn_swapValues1423_omegaM_omegaOne :
    let k : ℕ := 6; let i : Fin (k + 1) := ⟨4, by decide⟩; let m : ℕ := 5
    ¬ Set.BijOn (swapValues1423 k i (by decide) m (by decide))
        (omegaM1423 k i m : Set (Equiv.Perm (Fin (k + 1))))
        (omegaOne1423 k i : Set (Equiv.Perm (Fin (k + 1)))) := by
  intro k i m hbij
  obtain ⟨π, hπ, hnot⟩ := not_mapsTo_swapValues1423_omegaM_to_omegaOne
  exact hnot (hbij.mapsTo hπ)

end ValueSwapCounterexamples

section Theorem13AndExample38

/-- Union of the three dihedral 4-orbits `{1234, 3214}`, `{1243, 2143}`, and `{1423, 1432}` of
sign-balanced length-4 pattern pairs. -/
def theorem13PatternPairs : Finset (Finset PatternPerm) :=
  prop35PatternPairs ∪ prop36PatternPairs ∪ prop37PatternPairs

theorem theorem13PatternPairs_def :
    theorem13PatternPairs = prop35PatternPairs ∪ prop36PatternPairs ∪ prop37PatternPairs := rfl

/-- `theorem13PatternPairs` consists of `12` distinct length-4 pattern pairs. -/
theorem card_theorem13PatternPairs : theorem13PatternPairs.card = 12 := by
  rw [theorem13PatternPairs_def, prop35PatternPairs_def, prop36PatternPairs_def,
    prop37PatternPairs_def]; decide

/-- For every length-4 pattern pair `R ∈ theorem13PatternPairs` and every integer `n > 1`,
$S_n(R)$ is sign-balanced. -/
theorem isSignBalanced_theorem13PatternPairs {R : Finset PatternPerm}
    (hR : R ∈ theorem13PatternPairs) {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n R) := by
  rw [theorem13PatternPairs_def] at hR
  simp only [Finset.mem_union] at hR
  rcases hR with (h35 | h36) | h37
  · exact isSignBalanced_of_mem_prop35PatternPairs h35 hn
  · exact isSignBalanced_of_mem_prop36PatternPairs h36 hn
  · exact isSignBalanced_of_mem_prop37PatternPairs h37 hn

/-- Explicit 12-class conjunction: all twelve length-4 pattern-avoiding classes in the `{1234,
3214}`, `{1243, 2143}`, and `{1423, 1432}` symmetry orbits are sign-balanced for every `n > 1`. -/
theorem isSignBalanced_theorem13_classes {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n {perm1234, perm3214}) ∧
    IsSignBalanced (avoidsAllFinset n {perm4321, PatternPerm.perm4123}) ∧
    IsSignBalanced (avoidsAllFinset n {perm4321, PatternPerm.perm2341}) ∧
    IsSignBalanced (avoidsAllFinset n {perm1234, PatternPerm.perm1432}) ∧
    IsSignBalanced (avoidsAllFinset n {PatternPerm.perm1243, PatternPerm.perm2143}) ∧
    IsSignBalanced (avoidsAllFinset n {PatternPerm.perm3421, PatternPerm.perm3412}) ∧
    IsSignBalanced (avoidsAllFinset n {perm4312, PatternPerm.perm3412}) ∧
    IsSignBalanced (avoidsAllFinset n {perm2134, PatternPerm.perm2143}) ∧
    IsSignBalanced (avoidsAllFinset n {PatternPerm.perm1423, PatternPerm.perm1432}) ∧
    IsSignBalanced (avoidsAllFinset n {PatternPerm.perm3241, PatternPerm.perm2341}) ∧
    IsSignBalanced (avoidsAllFinset n {PatternPerm.perm4132, PatternPerm.perm4123}) ∧
    IsSignBalanced (avoidsAllFinset n {PatternPerm.perm2314, perm3214}) :=
  ⟨isSignBalanced_avoidsAllFinset_perm1234_perm3214 hn,
   isSignBalanced_avoidsAllFinset_perm4321_perm4123 hn,
   isSignBalanced_avoidsAllFinset_perm4321_perm2341 hn,
   isSignBalanced_avoidsAllFinset_perm1234_perm1432 hn,
   isSignBalanced_avoidsAllFinset_perm1243_perm2143 hn,
   isSignBalanced_avoidsAllFinset_perm3421_perm3412 hn,
   isSignBalanced_avoidsAllFinset_perm4312_perm3412 hn,
   isSignBalanced_avoidsAllFinset_perm2134_perm2143 hn,
   isSignBalanced_avoidsAllFinset_perm1423_perm1432 hn,
   isSignBalanced_avoidsAllFinset_perm3241_perm2341 hn,
   isSignBalanced_avoidsAllFinset_perm4132_perm4123 hn,
   isSignBalanced_avoidsAllFinset_perm2314_perm3214 hn⟩

/-- `Equiv.Perm (Fin 4)` form of the 12-class length-4 sign-balance theorem for every `n > 1`. -/
theorem isSignBalanced_avoidsPermFinset_theorem13_classes {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsPermFinset n {perm1234.perm, perm3214.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {perm4321.perm, PatternPerm.perm4123.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {perm4321.perm, PatternPerm.perm2341.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {perm1234.perm, PatternPerm.perm1432.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {PatternPerm.perm1243.perm, PatternPerm.perm2143.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {PatternPerm.perm3421.perm, PatternPerm.perm3412.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {perm4312.perm, PatternPerm.perm3412.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {perm2134.perm, PatternPerm.perm2143.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {PatternPerm.perm1423.perm, PatternPerm.perm1432.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {PatternPerm.perm3241.perm, PatternPerm.perm2341.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {PatternPerm.perm4132.perm, PatternPerm.perm4123.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {PatternPerm.perm2314.perm, perm3214.perm}) :=
  ⟨(isSignBalanced_avoidsPermFinset_prop35_orbit hn).1,
   (isSignBalanced_avoidsPermFinset_prop35_orbit hn).2.1,
   (isSignBalanced_avoidsPermFinset_prop35_orbit hn).2.2.1,
   (isSignBalanced_avoidsPermFinset_prop35_orbit hn).2.2.2,
   (isSignBalanced_avoidsPermFinset_prop36_orbit hn).1,
   (isSignBalanced_avoidsPermFinset_prop36_orbit hn).2.1,
   (isSignBalanced_avoidsPermFinset_prop36_orbit hn).2.2.1,
   (isSignBalanced_avoidsPermFinset_prop36_orbit hn).2.2.2,
   (isSignBalanced_avoidsPermFinset_prop37_orbit hn).1,
   (isSignBalanced_avoidsPermFinset_prop37_orbit hn).2.1,
   (isSignBalanced_avoidsPermFinset_prop37_orbit hn).2.2.1,
   (isSignBalanced_avoidsPermFinset_prop37_orbit hn).2.2.2⟩

private def perm4_1324 : Equiv.Perm (Fin 4) := perm1324.perm
private def perm4_2143 : Equiv.Perm (Fin 4) := PatternPerm.perm2143.perm

private lemma avoidsAllFinset_four_perm1324_perm2143 :
    avoidsAllFinset 4 {perm1324, PatternPerm.perm2143} =
      Finset.univ \ {perm4_1324, perm4_2143} := by
  have hsz : ∀ σ ∈ ({perm1324, PatternPerm.perm2143} : Finset PatternPerm), σ.size = 4 := by
    intro σ hσ; simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl <;> rfl
  rw [avoidsAllFinset_eq_sdiff_of_forall_size_eq (by decide) hsz]
  congr 1

/-- For `1 < n ≤ 4`, $S_n(1324, 2143)$ is sign-balanced. -/
theorem isSignBalanced_avoidsAllFinset_perm1324_perm2143_of_le_four {n : ℕ} (hn1 : 1 < n)
    (hn4 : n ≤ 4) : IsSignBalanced (avoidsAllFinset n {perm1324, PatternPerm.perm2143}) := by
  have hcases : n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  · rw [avoidsAllFinset_of_lt fun σ hσ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
      rcases hσ with rfl | rfl <;> decide]
    exact isSignBalanced_univ (by decide)
  · rw [avoidsAllFinset_of_lt fun σ hσ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
      rcases hσ with rfl | rfl <;> decide]
    exact isSignBalanced_univ (by decide)
  · rw [avoidsAllFinset_four_perm1324_perm2143]
    refine (isSignBalanced_univ (by decide)).sdiff (Finset.subset_univ _) ?_
    rw [isSignBalanced_iff_sum_sign_eq_zero, Finset.sum_pair (by decide : perm4_1324 ≠ perm4_2143)]
    decide

private lemma mem_avoidsAllFinset_perm1324_perm2143_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω ∈ avoidsAllFinset n {perm1324, PatternPerm.perm2143} ↔
      (∀ a b c d : Fin n, a < b → b < c → c < d → ¬ (ω a < ω c ∧ ω c < ω b ∧ ω b < ω d)) ∧
      (∀ a b c d : Fin n, a < b → b < c → c < d → ¬ (ω b < ω a ∧ ω a < ω d ∧ ω d < ω c)) := by
  rw [mem_avoidsAllFinset]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [← avoidsPattern_perm1324_iff, ← Equiv.Perm.avoidsPattern_perm2143_iff]
  exact ⟨fun h ↦ ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩,
    fun ⟨h1, h2⟩ σ hσ ↦ hσ.elim (· ▸ h1) (· ▸ h2)⟩

private def avoids1324And2143_fn (f : Fin 5 → Fin 5) : Bool :=
  let l : List (Fin 5) := [0, 1, 2, 3, 4]
  l.all fun a ↦ l.all fun b ↦ l.all fun c ↦ l.all fun d ↦
    !(decide (a < b) && decide (b < c) && decide (c < d) &&
      ((decide (f a < f c) && decide (f c < f b) && decide (f b < f d)) ||
       (decide (f b < f a) && decide (f a < f d) && decide (f d < f c))))

private lemma avoids1324And2143_fn_eq_true (π : Equiv.Perm (Fin 5)) :
    avoids1324And2143_fn π = true ↔
      π ∈ avoidsAllFinset 5 {perm1324, PatternPerm.perm2143} := by
  rw [mem_avoidsAllFinset_perm1324_perm2143_iff]
  simp only [avoids1324And2143_fn, List.all_eq_true]
  have hmem : ∀ x : Fin 5, x ∈ ([0, 1, 2, 3, 4] : List (Fin 5)) := fun x ↦ by fin_cases x <;> simp
  constructor
  · intro h
    refine ⟨fun a b c d hab hbc hcd ⟨h1, h2, h3⟩ ↦ ?_,
      fun a b c d hab hbc hcd ⟨h1, h2, h3⟩ ↦ ?_⟩
    · have hbad := h a (hmem a) b (hmem b) c (hmem c) d (hmem d)
      simp [hab, hbc, hcd, h1, h2, h3] at hbad
    · have hbad := h a (hmem a) b (hmem b) c (hmem c) d (hmem d)
      simp [hab, hbc, hcd, h1, h2, h3] at hbad
  · rintro ⟨h1324, h2143⟩ a _ b _ c _ d _
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff,
      decide_eq_false_iff_not]
    by_cases habcd : a < b ∧ b < c ∧ c < d
    · refine Or.inr ⟨?_, ?_⟩
      · by_cases hac : π a < π c
        · by_cases hcb : π c < π b
          · right; exact fun hbd ↦ h1324 a b c d habcd.1 habcd.2.1 habcd.2.2 ⟨hac, hcb, hbd⟩
          · left; right; exact hcb
        · left; left; exact hac
      · by_cases hba : π b < π a
        · by_cases had : π a < π d
          · right; exact fun hdc ↦ h2143 a b c d habcd.1 habcd.2.1 habcd.2.2 ⟨hba, had, hdc⟩
          · left; right; exact had
        · left; left; exact hba
    · refine Or.inl ?_
      by_cases hab : a < b
      · by_cases hbc : b < c
        · right; exact fun hcd ↦ habcd ⟨hab, hbc, hcd⟩
        · left; right; exact hbc
      · left; left; exact hab

private def invCount5Bool (f : Fin 5 → Fin 5) : ℕ :=
  let l : List (Fin 5) := [0, 1, 2, 3, 4]
  (l.flatMap fun a ↦ (l.filter fun b ↦ decide (a < b && f b < f a))).length

private lemma inversionCount_five_eq (π : Equiv.Perm (Fin 5)) :
    inversionCount π = invCount5Bool π := by
  rw [inversionCount_eq_card_filter]
  have hmem : ∀ x : Fin 5, x ∈ ([0, 1, 2, 3, 4] : List (Fin 5)) := fun x ↦ by fin_cases x <;> simp
  let L : List (Fin 5 × Fin 5) :=
    ([0, 1, 2, 3, 4] : List (Fin 5)).flatMap fun a ↦
      (([0, 1, 2, 3, 4] : List (Fin 5)).filter fun b ↦ decide (a < b && π b < π a)).map (a, ·)
  have hnd : L.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun a _ ↦ ((List.Nodup.filter _ (by decide)).map
      (fun _ _ h ↦ (Prod.ext_iff.mp h).2)), ?_⟩
    refine (by decide : ([0, 1, 2, 3, 4] : List (Fin 5)).Nodup).pairwise_of_forall_ne
      fun a _ b _ hab ↦ List.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp1
    obtain ⟨y, _, hy⟩ := List.mem_map.mp hp2
    exact hab (Prod.ext_iff.mp hy).1.symm
  have hlen : L.length = invCount5Bool π := by simp [L, invCount5Bool, List.length_map]
  rw [← hlen, ← List.toFinset_card_of_nodup hnd]
  congr 1; ext ⟨a, b⟩
  simp only [L, List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_flatMap]
  constructor
  · intro ⟨hab, hba⟩
    exact ⟨a, hmem a, List.mem_map.mpr ⟨b, List.mem_filter.mpr
      ⟨hmem b, by simp [hab, hba]⟩, rfl⟩⟩
  · rintro ⟨a', _, hmap⟩
    obtain ⟨b', hb', hpair⟩ := List.mem_map.mp hmap
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpair
    simpa [Bool.and_eq_true, decide_eq_true_eq] using (List.mem_filter.mp hb').2

private def allPerms5 : List (List (Fin 5)) :=
  let r : List (Fin 5) := [0, 1, 2, 3, 4]
  r.flatMap fun a ↦ (r.filter (· ≠ a)).flatMap fun b ↦
    (r.filter fun x ↦ x ≠ a && x ≠ b).flatMap fun c ↦
      (r.filter fun x ↦ x ≠ a && x ≠ b && x ≠ c).flatMap fun d ↦
        (r.filter fun x ↦ x ≠ a && x ≠ b && x ≠ c && x ≠ d).map fun e ↦ [a, b, c, d, e]

private lemma mem_allPerms5_iff (l : List (Fin 5)) :
    l ∈ allPerms5 ↔ l.length = 5 ∧ l.Nodup := by
  have hmem : ∀ x : Fin 5, x ∈ ([0, 1, 2, 3, 4] : List (Fin 5)) := fun x ↦ by fin_cases x <;> simp
  have hnodup5 : ∀ a b c d e : Fin 5, [a, b, c, d, e].Nodup ↔
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e) ∧ (b ≠ c ∧ b ≠ d ∧ b ≠ e) ∧ (c ≠ d ∧ c ≠ e) ∧ d ≠ e := by
    intro a b c d e
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true, ne_eq]
  constructor
  · intro hl
    simp only [allPerms5, List.mem_flatMap, List.mem_map, List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq, ne_eq] at hl
    rcases hl with ⟨a, _, b, ⟨_, hba⟩, c, ⟨_, hca, hcb⟩, d, ⟨_, ⟨hda, hdb⟩, hdc⟩,
      e, ⟨_, ⟨⟨hea, heb⟩, hec⟩, hed⟩, rfl⟩
    exact ⟨rfl, (hnodup5 a b c d e).mpr ⟨⟨Ne.symm hba, Ne.symm hca, Ne.symm hda, Ne.symm hea⟩,
      ⟨Ne.symm hcb, Ne.symm hdb, Ne.symm heb⟩, ⟨Ne.symm hdc, Ne.symm hec⟩, Ne.symm hed⟩⟩
  · rintro ⟨hlen, hnd⟩
    match l, hlen with
    | [a, b, c, d, e], _ =>
      rcases (hnodup5 a b c d e).mp hnd with
        ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩
      simp only [allPerms5, List.mem_flatMap, List.mem_map, List.mem_filter,
        Bool.and_eq_true, decide_eq_true_eq, ne_eq]
      exact ⟨a, hmem a, b, ⟨hmem b, hab.symm⟩, c, ⟨hmem c, hac.symm, hbc.symm⟩,
        d, ⟨hmem d, ⟨had.symm, hbd.symm⟩, hcd.symm⟩,
        e, ⟨hmem e, ⟨⟨hae.symm, hbe.symm⟩, hce.symm⟩, hde.symm⟩, rfl⟩

private lemma nodup_allPerms5 : allPerms5.Nodup := by
  have hr : ([0, 1, 2, 3, 4] : List (Fin 5)).Nodup := by decide
  have h1 : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : Fin 5},
      [a₁, b₁, c₁, d₁, e₁] = [a₂, b₂, c₂, d₂, e₂] →
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ ∧ e₁ = e₂ := by simp
  rw [allPerms5, List.nodup_flatMap]
  refine ⟨fun a _ ↦ ?_, hr.pairwise_of_forall_ne fun a₁ _ a₂ _ ha ↦ List.disjoint_left.mpr ?_⟩
  · rw [List.nodup_flatMap]; refine ⟨fun b _ ↦ ?_, (hr.filter _).pairwise_of_forall_ne
      fun b₁ _ b₂ _ hb ↦ List.disjoint_left.mpr ?_⟩
    · rw [List.nodup_flatMap]; refine ⟨fun c _ ↦ ?_, (hr.filter _).pairwise_of_forall_ne
        fun c₁ _ c₂ _ hc ↦ List.disjoint_left.mpr ?_⟩
      · rw [List.nodup_flatMap]
        refine ⟨fun d _ ↦ (hr.filter _).map fun e₁ e₂ he ↦ (h1 he).2.2.2.2,
          (hr.filter _).pairwise_of_forall_ne fun d₁ _ d₂ _ hd ↦ List.disjoint_left.mpr ?_⟩
        intro l hl1 hl2; obtain ⟨e₁, _, rfl⟩ := List.mem_map.mp hl1
        obtain ⟨e₂, _, he⟩ := List.mem_map.mp hl2; exact hd (h1 he).2.2.2.1.symm
      · intro l hl1 hl2; obtain ⟨d₁, _, hl1⟩ := List.mem_flatMap.mp hl1
        obtain ⟨e₁, _, rfl⟩ := List.mem_map.mp hl1; obtain ⟨d₂, _, hl2⟩ := List.mem_flatMap.mp hl2
        obtain ⟨e₂, _, he⟩ := List.mem_map.mp hl2; exact hc (h1 he).2.2.1.symm
    · intro l hl1 hl2; obtain ⟨c₁, _, hl1⟩ := List.mem_flatMap.mp hl1
      obtain ⟨d₁, _, hl1⟩ := List.mem_flatMap.mp hl1; obtain ⟨e₁, _, rfl⟩ := List.mem_map.mp hl1
      obtain ⟨c₂, _, hl2⟩ := List.mem_flatMap.mp hl2; obtain ⟨d₂, _, hl2⟩ := List.mem_flatMap.mp hl2
      obtain ⟨e₂, _, he⟩ := List.mem_map.mp hl2; exact hb (h1 he).2.1.symm
  · intro l hl1 hl2; obtain ⟨b₁, _, hl1⟩ := List.mem_flatMap.mp hl1
    obtain ⟨c₁, _, hl1⟩ := List.mem_flatMap.mp hl1; obtain ⟨d₁, _, hl1⟩ := List.mem_flatMap.mp hl1
    obtain ⟨e₁, _, rfl⟩ := List.mem_map.mp hl1; obtain ⟨b₂, _, hl2⟩ := List.mem_flatMap.mp hl2
    obtain ⟨c₂, _, hl2⟩ := List.mem_flatMap.mp hl2; obtain ⟨d₂, _, hl2⟩ := List.mem_flatMap.mp hl2
    obtain ⟨e₂, _, he⟩ := List.mem_map.mp hl2; exact ha (h1 he).1.symm

private lemma card_fiber_parity_eq (S : Finset (Equiv.Perm (Fin 5))) (i : Fin 5)
    (b_ev : Bool) (P : (Fin 5 → Fin 5) → Bool)
    (hS : ∀ π : Equiv.Perm (Fin 5), π ∈ S ↔ P π = true) :
    #{π ∈ fiberMaxPos S i | (if b_ev then Even (inversionCount π) else Odd (inversionCount π))} =
      (allPerms5.countP fun l ↦
        let f : Fin 5 → Fin 5 := fun j ↦ l.getD j.val 0
        P f && decide (f i = Fin.last 4) &&
          decide (invCount5Bool f % 2 = if b_ev then 0 else 1)) := by
  let g : (Fin 5 → Fin 5) → Bool := fun f ↦
    P f && decide (f i = Fin.last 4) && decide (invCount5Bool f % 2 = if b_ev then 0 else 1)
  have heq_pred : ∀ π : Equiv.Perm (Fin 5),
      ((π ∈ S ∧ π i = Fin.last 4) ∧
        (if b_ev then Even (inversionCount π) else Odd (inversionCount π))) ↔ g π = true := by
    intro π; simp only [g, Bool.and_eq_true, decide_eq_true_eq, hS π, inversionCount_five_eq]
    cases b_ev <;> simp [Nat.even_iff, Nat.odd_iff]
  let U : Finset (Equiv.Perm (Fin 5)) := Finset.univ
  have heq_set : #{π ∈ fiberMaxPos S i |
      (if b_ev then Even (inversionCount π) else Odd (inversionCount π))} =
      (Finset.filter (fun π : Equiv.Perm (Fin 5) ↦ g (fun j ↦ π j) = true) U).card := by
    congr 1; ext π; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, mem_fiberMaxPos]
    exact heq_pred π
  rw [heq_set]
  let φ : Equiv.Perm (Fin 5) → List (Fin 5) := fun π ↦ [π 0, π 1, π 2, π 3, π 4]
  have hφ_inj : Function.Injective φ := fun π₁ π₂ h ↦ by
    ext j; fin_cases j <;> simp only [φ, List.cons.injEq] at h <;> tauto
  have hφ_get : ∀ π : Equiv.Perm (Fin 5), (fun j : Fin 5 ↦ (φ π).getD j.val 0) = π := fun π ↦ by
    ext j; fin_cases j <;> rfl
  let F : Finset (List (Fin 5)) :=
    (allPerms5.filter fun l ↦ g (fun j ↦ l.getD j.val 0) = true).toFinset
  have himg : (Finset.filter (fun π : Equiv.Perm (Fin 5) ↦ g (fun j ↦ π j) = true) U).image φ =
      F := by
    ext l
    simp only [U, F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_allPerms5_iff]
    constructor
    · rintro ⟨π, hπ, rfl⟩
      refine ⟨⟨rfl, by simp [φ, List.nodup_cons, π.injective.eq_iff]⟩, ?_⟩
      rw [hφ_get π]; exact hπ
    · rintro ⟨⟨hlen, hnd⟩, hg⟩
      let f : Fin 5 → Fin 5 := fun j ↦ l.getD j.val 0
      have hinj : Function.Injective f := fun j₁ j₂ heq ↦ by
        have h1 : l[j₁.val]'(by omega) = l[j₂.val]'(by omega) := by
          simpa [f, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : j₁.val < l.length),
            List.getElem?_eq_getElem (by omega : j₂.val < l.length)] using heq
        exact Fin.ext ((hnd.getElem_inj_iff (i := j₁.val) (j := j₂.val)).mp h1)
      let π : Equiv.Perm (Fin 5) := permFromVec f (Finite.injective_iff_bijective.mp hinj)
      have hφl : φ π = l := by
        change [l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0] = l
        match l, hlen with
        | [a, b, c, d, e], _ => rfl
      refine ⟨π, ?_, hφl⟩
      change g (fun j ↦ permFromVec f (Finite.injective_iff_bijective.mp hinj) j) = true
      simpa only [permFromVec_apply, f] using hg
  have hcard1 : (Finset.filter (fun π : Equiv.Perm (Fin 5) ↦ g (fun j ↦ π j) = true) U).card =
      F.card := by rw [← himg, Finset.card_image_of_injective _ hφ_inj]
  rw [hcard1, show F = (allPerms5.filter fun l ↦ g (fun j ↦ l.getD j.val 0) = true).toFinset
    from rfl, List.toFinset_card_of_nodup (nodup_allPerms5.filter _), List.countP_eq_length_filter]
  rfl

private lemma card_fiber_even_eq (S : Finset (Equiv.Perm (Fin 5))) (i : Fin 5)
    (P : (Fin 5 → Fin 5) → Bool) (hS : ∀ π : Equiv.Perm (Fin 5), π ∈ S ↔ P π = true) :
    #{π ∈ fiberMaxPos S i | Even (inversionCount π)} =
      (allPerms5.countP fun l ↦
        let f : Fin 5 → Fin 5 := fun j ↦ l.getD j.val 0
        P f && decide (f i = Fin.last 4) && decide (invCount5Bool f % 2 = 0)) := by
  simpa only [ite_true] using card_fiber_parity_eq S i true P hS

private lemma card_fiber_odd_eq (S : Finset (Equiv.Perm (Fin 5))) (i : Fin 5)
    (P : (Fin 5 → Fin 5) → Bool) (hS : ∀ π : Equiv.Perm (Fin 5), π ∈ S ↔ P π = true) :
    #{π ∈ fiberMaxPos S i | Odd (inversionCount π)} =
      (allPerms5.countP fun l ↦
        let f : Fin 5 → Fin 5 := fun j ↦ l.getD j.val 0
        P f && decide (f i = Fin.last 4) && decide (invCount5Bool f % 2 = 1)) := by
  simpa only [Bool.false_eq_true, ite_false] using card_fiber_parity_eq S i false P hS

private lemma parity_counts_S5_1324_2143 :
    let S := avoidsAllFinset 5 {perm1324, PatternPerm.perm2143}
    (#{π ∈ fiberMaxPos S 0 | Even (inversionCount π)} = 11 ∧
      #{π ∈ fiberMaxPos S 0 | Odd (inversionCount π)} = 11) ∧
    (#{π ∈ fiberMaxPos S 1 | Even (inversionCount π)} = 11 ∧
      #{π ∈ fiberMaxPos S 1 | Odd (inversionCount π)} = 11) ∧
    (#{π ∈ fiberMaxPos S 2 | Even (inversionCount π)} = 9 ∧
      #{π ∈ fiberMaxPos S 2 | Odd (inversionCount π)} = 8) ∧
    (#{π ∈ fiberMaxPos S 3 | Even (inversionCount π)} = 7 ∧
      #{π ∈ fiberMaxPos S 3 | Odd (inversionCount π)} = 6) ∧
    (#{π ∈ fiberMaxPos S 4 | Even (inversionCount π)} = 7 ∧
      #{π ∈ fiberMaxPos S 4 | Odd (inversionCount π)} = 7) := by
  intro S
  have hS : ∀ π : Equiv.Perm (Fin 5), π ∈ S ↔ avoids1324And2143_fn π = true :=
    fun π ↦ (avoids1324And2143_fn_eq_true π).symm
  simp only [card_fiber_even_eq S _ avoids1324And2143_fn hS,
    card_fiber_odd_eq S _ avoids1324And2143_fn hS]
  decide

/-- Exact even/odd counts on each maximum-position fiber $X^{(i)}$ ($0 \le i \le 4$) of
$S_5(1324, 2143)$: fibers `0, 1, 4` are sign-balanced (`11` vs `11`, `11` vs `11`, `7` vs `7`),
while fibers `2` (`9` vs `8`) and `3` (`7` vs `6`) each have one more even than odd permutation. -/
theorem card_fiberMaxPos_five_perm1324_perm2143 :
    let S := avoidsAllFinset 5 {perm1324, PatternPerm.perm2143}
    IsSignBalanced (fiberMaxPos S 0) ∧
    IsSignBalanced (fiberMaxPos S 1) ∧
    (#{π ∈ fiberMaxPos S 2 | Even (inversionCount π)} = 9 ∧
      #{π ∈ fiberMaxPos S 2 | Odd (inversionCount π)} = 8) ∧
    (#{π ∈ fiberMaxPos S 3 | Even (inversionCount π)} = 7 ∧
      #{π ∈ fiberMaxPos S 3 | Odd (inversionCount π)} = 6) ∧
    IsSignBalanced (fiberMaxPos S 4) := by
  obtain ⟨⟨h0e, h0o⟩, ⟨h1e, h1o⟩, h2, h3, ⟨h4e, h4o⟩⟩ := parity_counts_S5_1324_2143
  refine ⟨?_, ?_, h2, h3, ?_⟩ <;> · rw [isSignBalanced_def]; omega

/-- At `n = 5`, $S_5(1324, 2143)$ is not sign-balanced (`45` even vs `43` odd, signed sum `2`). -/
theorem not_isSignBalanced_avoidsAllFinset_five_perm1324_perm2143 :
    ¬ IsSignBalanced (avoidsAllFinset 5 {perm1324, PatternPerm.perm2143}) := by
  intro hbal
  let S := avoidsAllFinset 5 {perm1324, PatternPerm.perm2143}
  have hpart : S = (Finset.univ : Finset (Fin 5)).biUnion (fiberMaxPos S) := by
    ext π; simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_fiberMaxPos]
    exact ⟨fun h ↦ ⟨π.symm (Fin.last 4), h, π.apply_symm_apply _⟩, fun ⟨_, h, _⟩ ↦ h⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 5)) (fiberMaxPos S) :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun π h1 h2 ↦
      hij (π.injective ((mem_fiberMaxPos.mp h1).2.trans (mem_fiberMaxPos.mp h2).2.symm))
  have hsum : ∀ Q : Equiv.Perm (Fin 5) → Prop, [DecidablePred Q] →
      #{π ∈ S | Q π} = ∑ i : Fin 5, #{π ∈ fiberMaxPos S i | Q π} := fun Q _ ↦ by
    conv_lhs => rw [hpart]
    rw [Finset.filter_biUnion, Finset.card_biUnion fun i _ j _ hij ↦
      (hdisj (Finset.mem_univ i) (Finset.mem_univ j) hij).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)]
  rw [isSignBalanced_def, hsum _, hsum _, Fin.sum_univ_five, Fin.sum_univ_five] at hbal
  obtain ⟨⟨h0e, h0o⟩, ⟨h1e, h1o⟩, ⟨h2e, h2o⟩, ⟨h3e, h3o⟩, ⟨h4e, h4o⟩⟩ := parity_counts_S5_1324_2143
  have hdiff : #{π ∈ fiberMaxPos S 0 | Even (inversionCount π)} +
      #{π ∈ fiberMaxPos S 1 | Even (inversionCount π)} +
      #{π ∈ fiberMaxPos S 2 | Even (inversionCount π)} +
      #{π ∈ fiberMaxPos S 3 | Even (inversionCount π)} +
      #{π ∈ fiberMaxPos S 4 | Even (inversionCount π)} = 45 ∧
      #{π ∈ fiberMaxPos S 0 | Odd (inversionCount π)} +
      #{π ∈ fiberMaxPos S 1 | Odd (inversionCount π)} +
      #{π ∈ fiberMaxPos S 2 | Odd (inversionCount π)} +
      #{π ∈ fiberMaxPos S 3 | Odd (inversionCount π)} +
      #{π ∈ fiberMaxPos S 4 | Odd (inversionCount π)} = 43 :=
    ⟨by rw [h0e, h1e, h2e, h3e, h4e], by rw [h0o, h1o, h2o, h3o, h4o]⟩
  exact absurd (hdiff.1.symm.trans (hbal.trans hdiff.2)) (by decide)

/-- Neither $S_n(1324, 2143)$ nor $S_n(4231, 3412)$ is sign-balanced for all integers `n > 1`
(both fail at `n = 5`). -/
theorem exists_not_isSignBalanced_perm1324_perm2143_and_perm4231_perm3412 :
    (∃ n : ℕ, 1 < n ∧ ¬ IsSignBalanced (avoidsAllFinset n {perm1324, PatternPerm.perm2143})) ∧
    (∃ n : ℕ, 1 < n ∧ ¬ IsSignBalanced (avoidsAllFinset n {perm4231, PatternPerm.perm3412})) := by
  refine ⟨⟨5, by decide, not_isSignBalanced_avoidsAllFinset_five_perm1324_perm2143⟩,
    ⟨5, by decide, ?_⟩⟩
  have hpat : ({perm4231, PatternPerm.perm3412} : Finset PatternPerm) =
      patternFinsetReverse {perm1324, PatternPerm.perm2143} := by decide
  rw [hpat, isSignBalanced_avoidsAllFinset_reverse_iff]
  exact not_isSignBalanced_avoidsAllFinset_five_perm1324_perm2143

/-- Joint intended-domain non-vacuity check: `S_5` classes for Propositions 3.5–3.7 are nonempty,
and `omegaOne1243`, `omegaM1243`, `omegaOne1423`, and `omegaM1423` are nonempty on `n = 6` and
`n = 7`. -/
theorem lengthFour_nonvacuity_witnesses :
    (avoidsAllFinset 5 {perm1234, perm3214}).Nonempty ∧
    (avoidsAllFinset 5 {PatternPerm.perm1243, PatternPerm.perm2143}).Nonempty ∧
    (avoidsAllFinset 5 {PatternPerm.perm1423, PatternPerm.perm1432}).Nonempty ∧
    (omegaOne1243 5 ⟨2, by decide⟩).Nonempty ∧
    (omegaM1243 6 ⟨2, by decide⟩ 2).Nonempty ∧
    (omegaOne1423 5 ⟨3, by decide⟩).Nonempty ∧
    (omegaM1423 6 ⟨4, by decide⟩ 5).Nonempty := by
  refine ⟨⟨Fin.revPerm, ?_⟩,
    ⟨1, (mem_avoidsAllFinset_perm1243_perm2143_local 1).mpr
      (fun a b c d hab hbc hcd ⟨_, _, hdc⟩ ↦ absurd (hcd.trans hdc) (lt_irrefl _))⟩,
    ⟨1, (mem_avoidsAllFinset_perm1423_perm1432_iff 1).mpr
      (fun a b c d hab hbc hcd ⟨_, _, hcb, _⟩ ↦ absurd (hbc.trans hcb) (lt_irrefl _))⟩,
    ⟨_, mem_omegaOne1243_520⟩,
    ⟨_, mem_omegaM1243_622⟩,
    ⟨_, mem_omegaOne1423_532⟩,
    ⟨_, mem_omegaM1423_645⟩⟩
  rw [mem_avoidsAllFinset]; intro σ hσ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl
  · rw [avoidsPattern_perm1234_iff]
    intro a b c d hab hbc hcd ⟨h1, _, _⟩
    have hlt : Fin.revPerm b < Fin.revPerm a := by
      simpa only [Fin.revPerm_apply] using Fin.rev_lt_rev.mpr hab
    exact not_lt_of_gt hlt h1
  · rw [avoidsPattern_perm3214_iff]
    intro a b c d hab hbc hcd ⟨_, _, h3⟩
    have hlt : Fin.revPerm d < Fin.revPerm a := by
      simpa only [Fin.revPerm_apply] using Fin.rev_lt_rev.mpr (hab.trans (hbc.trans hcd))
    exact not_lt_of_gt hlt h3

end Theorem13AndExample38

end Papers.arxiv_2306_00033
