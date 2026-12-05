module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunter Waldron, "A combinatorial proof of a
   partition perimeter inequality", arXiv:2302.00645, https://arxiv.org/abs/2302.00645. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00645.CongruenceLemma
public import Papers.arxiv_2302_00645.Defs

import Papers.arxiv_2302_00645.ExampleProposition

/-!
# Six-Family Chain and Algorithmic Injection `φ` for Waldron (2023)

This module formalizes the Section 3 bijection chain and the injective algorithm `φ` from Hunter
Waldron's *A Combinatorial Proof of a Partition Perimeter Inequality* (`arXiv:2302.00645`):

- **Six-family chain (`draft.tex:540-557`)**: connects `perimRestrictedParts n m` (`h_m(n)`),
  `compMRegular n m` (property `(*)`), `compNotDvd n m` (parts `≢ 0 [MOD m]`),
  `compPartsLeLastLt n m` (parts `≤ m`, last `< m`), `perimMaxGapAndSmallestLt n m`, and
  `perimCountRestricted n m` (`g_m(n)`).
- **Algorithmic injection `φ` (`draft.tex:559-635`)**: defines `phiStep`, `phiAux`,
  `SuffixRegular`, `phi`, and the explicit right-to-left left inverse `phiInvStep`/`phiInvAux`,
  proving `phiInvAux_phiAux`, `phi_injective`, and the Figure 6 witness `phi_figure6_witness`.

## Main declarations

- `card_partitions_perimeter`: total count `2 ^ (k - 1)` of perimeter-`k` partitions.
- `compMRegular`, `compNotDvd`, `compPartsLeLastLt`: composition families `(2)`, `(3)`, `(4)`.
- `perimRestrictedPartsEquivMRegular`, `compNotDvdEquivPartsLeLastLt`,
  `compPartsLeLastLtEquivMaxGap`, `perimMaxGapEquivCountRestricted`,
  `compNotDvdEquivCountRestricted`: explicit bijections along `(1) ↔ (2)` and `(3) ↔ (6)`.
- `phiStep`, `phiAux`, `SuffixRegular`, `isMRegular_iff_suffixRegular`, `phi`, `phi_blocks`:
  algorithmic map `φ` and its `m`-regularity characterization.
- `phiInvStep`, `phiInvAux`, `phiAux_fst_pos`, `phiInvAux_phiAux`, `phi_injective`,
  `phi_figure6_witness`: left inverse, injectivity proof, and Figure 6 witness at `m = 3`.

## Source correspondence

- `draft.tex:64-65`: `card_partitions_perimeter`.
- `draft.tex:540-635` (Section 3, Figure 6): `compMRegular`,
  `compNotDvd`, `compPartsLeLastLt`, `perimRestrictedPartsEquivMRegular`,
  `compNotDvdEquivPartsLeLastLt`, `compPartsLeLastLtEquivMaxGap`,
  `perimMaxGapEquivCountRestricted`, `compNotDvdEquivCountRestricted`, `phiStep`, `phiAux`,
  `SuffixRegular`, `phi`, `phiInvStep`, `phiInvAux`, `phiInvAux_phiAux`, `phi_injective`,
  `phi_figure6_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00645

open scoped Finset

/-! ### Fixed-Perimeter Partition Count (`draft.tex:64-65`) -/

/-- For every `k : ℕ`, there are `2 ^ (k - 1)` partitions of perimeter `k` (`draft.tex:64-65`). -/
theorem card_partitions_perimeter (k : ℕ) : (Nat.Partition.perimeterFinset k).card = 2 ^ (k - 1) :=
  Nat.Partition.card_perimeterFinset k

/-! ### Families (2), (3), (4) and Bijections in Section 3 (`draft.tex:540-557`) -/

/-- Family (2) in Section 3: compositions of `n` satisfying property `(*)` (`IsMRegular m c`). -/
def compMRegular (n m : ℕ) : Finset (Composition n) :=
  Finset.univ.filter fun c ↦ IsMRegular m c

/-- Definitional unfolding of `compMRegular`. -/
theorem compMRegular_def (n m : ℕ) :
    compMRegular n m = Finset.univ.filter fun c ↦ IsMRegular m c := by rfl

@[simp]
theorem mem_compMRegular {n m : ℕ} {c : Composition n} :
    c ∈ compMRegular n m ↔ IsMRegular m c := by
  simp [compMRegular_def]

/-- Family (3) in Section 3: compositions of `n` with all parts not divisible by `m`. -/
def compNotDvd (n m : ℕ) : Finset (Composition n) :=
  Finset.univ.filter fun c ↦ ∀ x ∈ c.blocks, ¬ m ∣ x

/-- Definitional unfolding of `compNotDvd`. -/
theorem compNotDvd_def (n m : ℕ) :
    compNotDvd n m = Finset.univ.filter fun c ↦ ∀ x ∈ c.blocks, ¬ m ∣ x := by rfl

@[simp]
theorem mem_compNotDvd {n m : ℕ} {c : Composition n} :
    c ∈ compNotDvd n m ↔ ∀ x ∈ c.blocks, ¬ m ∣ x := by
  simp [compNotDvd_def]

/-- Family (4) in Section 3: compositions of `n` with all parts `≤ m` and last part `< m`. -/
def compPartsLeLastLt (n m : ℕ) : Finset (Composition n) :=
  Finset.univ.filter fun c ↦
    (∀ x ∈ c.blocks, x ≤ m) ∧ if h : c.blocks ≠ [] then c.blocks.getLast h < m else False

/-- Definitional unfolding of `compPartsLeLastLt`. -/
theorem compPartsLeLastLt_def (n m : ℕ) :
    compPartsLeLastLt n m =
      Finset.univ.filter fun c ↦
        (∀ x ∈ c.blocks, x ≤ m) ∧ if h : c.blocks ≠ [] then c.blocks.getLast h < m else False := by
  rfl

@[simp]
theorem mem_compPartsLeLastLt {n m : ℕ} {c : Composition n} :
    c ∈ compPartsLeLastLt n m ↔
      (∀ x ∈ c.blocks, x ≤ m) ∧ ∃ h : c.blocks ≠ [], c.blocks.getLast h < m := by
  rw [compPartsLeLastLt_def, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
  refine and_congr_right fun _ ↦ ?_; by_cases h : c.blocks ≠ [] <;> simp [h]

/-- Bijection (1) ↔ (2) (`draft.tex:541-548`): `perimRestrictedParts n m` corresponds via `π⁻¹`
to `compMRegular n m`. -/
def perimRestrictedPartsEquivMRegular (n m : ℕ) :
    perimRestrictedParts n m ≃ compMRegular n m where
  toFun p :=
    have hp := mem_perimRestrictedParts.mp p.2
    let c := (Composition.perimeterEquiv n).symm ⟨p.1, hp.1⟩
    ⟨c, mem_compMRegular.mpr (isMRegular_iff_toSigmaPartition_not_dvd.mpr
      ((perimeterEquiv_symm_toSigmaPartition ⟨p.1, hp.1⟩).symm ▸ hp.2))⟩
  invFun c :=
    ⟨c.1.toSigmaPartition, mem_perimRestrictedParts.mpr ⟨c.1.perimeter_toSigmaPartition,
      isMRegular_iff_toSigmaPartition_not_dvd.mp (mem_compMRegular.mp c.2)⟩⟩
  left_inv p := by
    ext1; exact perimeterEquiv_symm_toSigmaPartition ⟨p.1, (mem_perimRestrictedParts.mp p.2).1⟩
  right_inv c := by ext1; exact perimeterEquiv_symm_toSigma c.1

/-- For `1 ≤ m`, `compNotDvd n m` equals `compModSet n m (Finset.Icc 1 (m - 1))`. -/
theorem compNotDvd_eq_compModSet {n m : ℕ} (hm : 1 ≤ m) :
    compNotDvd n m = compModSet n m (Finset.Icc 1 (m - 1)) := by
  ext c; simp only [mem_compNotDvd, mem_compModSet, Finset.mem_Icc]
  refine forall₂_congr fun x _ ↦ ⟨fun hnd ↦ ?_, fun ⟨r, hr, hmod⟩ hd ↦ ?_⟩
  · have hpos : x % m ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp hnd
    have hlt : x % m < m := Nat.mod_lt x hm
    exact ⟨x % m, ⟨by omega, by omega⟩, by rw [Nat.ModEq, Nat.mod_mod]⟩
  · rw [Nat.ModEq, Nat.dvd_iff_mod_eq_zero.mp hd, Nat.mod_eq_of_lt (by omega)] at hmod; omega

/-- For `2 ≤ m`, `compPartsLeLastLt n m` equals `compPartsInLastIn n m (Finset.Icc 1 (m - 1))`. -/
theorem compPartsLeLastLt_eq_compPartsInLastIn {n m : ℕ} (hm : 2 ≤ m) :
    compPartsLeLastLt n m = compPartsInLastIn n m (Finset.Icc 1 (m - 1)) := by
  ext c; simp only [mem_compPartsLeLastLt, mem_compPartsInLastIn, Finset.mem_insert, Finset.mem_Icc]
  constructor
  · rintro ⟨hle, hne, hlast⟩
    refine ⟨fun x hx ↦ ?_, hne, ?_⟩
    · have hx1 := c.one_le_blocks hx; have := hle x hx
      by_cases hxm : x = m
      · exact Or.inl hxm
      · exact Or.inr ⟨hx1, by omega⟩
    · exact ⟨c.one_le_blocks (List.getLast_mem hne), by omega⟩
  · rintro ⟨hmem, hne, hlast⟩
    refine ⟨fun x hx ↦ (hmem x hx).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ by omega), hne, by omega⟩

/-- Bijection (3) ↔ (4) (`draft.tex:549-551`): specialization of `congruenceEquiv` to
`R = {1, ..., m - 1}`. -/
def compNotDvdEquivPartsLeLastLt (n m : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) :
    compNotDvd n m ≃ compPartsLeLastLt n m :=
  let e1 : compNotDvd n m ≃ compModSet n m (Finset.Icc 1 (m - 1)) :=
    Equiv.subtypeEquivRight fun _ ↦ by rw [compNotDvd_eq_compModSet (by omega)]
  let e2 := congruenceEquiv hm hn (Finset.Icc 1 (m - 1)) Finset.Subset.rfl
  let e3 : compPartsInLastIn n m (Finset.Icc 1 (m - 1)) ≃ compPartsLeLastLt n m :=
    Equiv.subtypeEquivRight fun _ ↦ by rw [compPartsLeLastLt_eq_compPartsInLastIn hm]
  e1.trans (e2.trans e3)

/-- Bijection (4) ↔ (5) (`draft.tex:551-553`): `compPartsLeLastLt n m` corresponds via `π`
to `perimMaxGapAndSmallestLt n m`. -/
def compPartsLeLastLtEquivMaxGap (n m : ℕ) (hn : 1 ≤ n) :
    compPartsLeLastLt n m ≃ perimMaxGapAndSmallestLt n m where
  toFun c :=
    ⟨c.1.toSigmaPartition, mem_perimMaxGapAndSmallestLt.mpr ⟨c.1.perimeter_toSigmaPartition,
      (hasMaxGapAndSmallestLt_toSigmaPartition_iff hn c.1).mpr (mem_compPartsLeLastLt.mp c.2)⟩⟩
  invFun p :=
    have hp := mem_perimMaxGapAndSmallestLt.mp p.2
    let c := (Composition.perimeterEquiv n).symm ⟨p.1, hp.1⟩
    ⟨c, mem_compPartsLeLastLt.mpr ((hasMaxGapAndSmallestLt_toSigmaPartition_iff hn c).mp
      ((perimeterEquiv_symm_toSigmaPartition ⟨p.1, hp.1⟩).symm ▸ hp.2))⟩
  left_inv c := by ext1; exact perimeterEquiv_symm_toSigma c.1
  right_inv p := by
    ext1; exact perimeterEquiv_symm_toSigmaPartition ⟨p.1, (mem_perimMaxGapAndSmallestLt.mp p.2).1⟩

/-- Bijection (5) ↔ (6) (`draft.tex:553-556`): conjugation sends `perimMaxGapAndSmallestLt n m`
to `perimCountRestricted n m`. -/
def perimMaxGapEquivCountRestricted (n m : ℕ) (hm : 1 ≤ m) :
    perimMaxGapAndSmallestLt n m ≃ perimCountRestricted n m where
  toFun p := ⟨⟨p.1.1, p.1.2.conjugate⟩, (mem_perimCountRestricted_conjugate_iff hm).mpr p.2⟩
  invFun q :=
    ⟨⟨q.1.1, q.1.2.conjugate⟩, (mem_perimCountRestricted_conjugate_iff hm).mp
      (by simp [Nat.Partition.conjugate_conjugate])⟩
  left_inv p := Subtype.ext (Sigma.ext rfl (heq_of_eq (Nat.Partition.conjugate_conjugate p.1.2)))
  right_inv q := Subtype.ext (Sigma.ext rfl (heq_of_eq (Nat.Partition.conjugate_conjugate q.1.2)))

/-- Combined bijection (3) ↔ (6) (`draft.tex:549-556`): `compNotDvd n m ≃ perimCountRestricted n m`.
-/
def compNotDvdEquivCountRestricted (n m : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) :
    compNotDvd n m ≃ perimCountRestricted n m :=
  (compNotDvdEquivPartsLeLastLt n m hm hn).trans
    ((compPartsLeLastLtEquivMaxGap n m hn).trans (perimMaxGapEquivCountRestricted n m (by omega)))

/-! ### Algorithmic Injection `φ` (`draft.tex:559-635`) -/

/-- Single step of Waldron's algorithm `φ` (`draft.tex:575-582`) processing a block `x` from right
to left with accumulated suffix-perimeter statistic `acc.1`. -/
def phiStep (m x : ℕ) (acc : ℕ × List ℕ) : ℕ × List ℕ :=
  let j := acc.1 + x - 1
  if ¬ m ∣ x then (j, x :: acc.2)
  else
    let r := j % m
    (j, (x - (m - r)) :: (m - r) :: acc.2)

/-- Definitional unfolding of `phiStep`. -/
theorem phiStep_def (m x : ℕ) (acc : ℕ × List ℕ) :
    phiStep m x acc =
      let j := acc.1 + x - 1
      if ¬ m ∣ x then (j, x :: acc.2)
      else (j, (x - (m - j % m)) :: (m - j % m) :: acc.2) := by rfl

/-- Recursive right-to-left evaluation of `φ` on a block list (`draft.tex:572-585`), returning
`(j, d)`. -/
def phiAux (m : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (1, [])
  | x :: xs => phiStep m x (phiAux m xs)

@[simp]
theorem phiAux_nil (m : ℕ) : phiAux m [] = (1, []) := by rfl

@[simp]
theorem phiAux_cons (m x : ℕ) (xs : List ℕ) :
    phiAux m (x :: xs) = phiStep m x (phiAux m xs) := by rfl

/-- List-level `m`-regularity condition asserting that every nonempty suffix `xs` has
`¬ m ∣ (phiAux m xs).1`. -/
def SuffixRegular (m : ℕ) : List ℕ → Prop
  | [] => True
  | x :: xs => ¬ m ∣ (phiAux m (x :: xs)).1 ∧ SuffixRegular m xs

@[simp]
theorem suffixRegular_nil (m : ℕ) : SuffixRegular m [] ↔ True := Iff.rfl

@[simp]
theorem suffixRegular_cons (m x : ℕ) (xs : List ℕ) :
    SuffixRegular m (x :: xs) ↔ ¬ m ∣ (phiAux m (x :: xs)).1 ∧ SuffixRegular m xs := Iff.rfl

instance instDecidableSuffixRegular (m : ℕ) : ∀ l : List ℕ, Decidable (SuffixRegular m l)
  | [] => decidable_of_iff True (suffixRegular_nil m).symm
  | x :: xs =>
    let _ := instDecidableSuffixRegular m xs
    decidable_of_iff (¬ m ∣ (phiAux m (x :: xs)).1 ∧ SuffixRegular m xs)
      (suffixRegular_cons m x xs).symm

/-- Positivity of the first coordinate `(phiAux m l).1` for any list of positive blocks. -/
theorem phiAux_fst_pos {m : ℕ} : ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → 1 ≤ (phiAux m l).1
  | [], _ => le_rfl
  | x :: xs, hl => by
    have ih := phiAux_fst_pos (m := m) fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
    have hx := hl x List.mem_cons_self
    simp only [phiAux_cons, phiStep_def]; split_ifs <;> omega

private lemma sum_Ico_shift_succ (f : ℕ → ℕ) (a b : ℕ) :
    ∑ j ∈ Finset.Ico (a + 1) (b + 1), f j = ∑ j ∈ Finset.Ico a b, f (j + 1) := by
  refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
  · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
  · intro j hj; rw [Finset.mem_Ico] at hj
    exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj; rw [Finset.mem_Ico] at hj; rw [Nat.sub_add_cancel (by omega)]

private lemma phiAux_drop_fst {m : ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → ∀ i, i ≤ l.length →
      (phiAux m (l.drop i)).1 = 1 + ∑ j ∈ Finset.Ico i l.length, (l.getD j 0 - 1)
  | [], _, i, hi => by
    cases i with
    | zero => simp
    | succ _ => simp at hi
  | x :: xs, hl, i, hi => by
    have hxs : ∀ y ∈ xs, 1 ≤ y := fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
    cases i with
    | zero =>
      have ih0 := phiAux_drop_fst (m := m) hxs 0 (Nat.zero_le _)
      simp only [List.drop_zero] at ih0 ⊢
      have hfst : (phiAux m (x :: xs)).1 = (phiAux m xs).1 + x - 1 := by
        simp only [phiAux_cons, phiStep_def]; split_ifs <;> rfl
      have hpos := phiAux_fst_pos (m := m) hxs
      have hx := hl x List.mem_cons_self
      have hsplit :
          ∑ j ∈ Finset.Ico 0 (x :: xs).length, ((x :: xs).getD j 0 - 1) =
            ((x :: xs).getD 0 0 - 1) +
              ∑ j ∈ Finset.Ico 1 (x :: xs).length, ((x :: xs).getD j 0 - 1) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by simp)]
      have hshift :
          ∑ j ∈ Finset.Ico 1 (x :: xs).length, ((x :: xs).getD j 0 - 1) =
            ∑ j ∈ Finset.Ico 0 xs.length, (xs.getD j 0 - 1) := by
        rw [List.length_cons, sum_Ico_shift_succ (fun j ↦ (x :: xs).getD j 0 - 1) 0 xs.length]
        refine Finset.sum_congr rfl fun j _ ↦ by simp
      rw [hfst, hsplit, hshift]; simp only [List.getD_cons_zero]; omega
    | succ i' =>
      have hi' : i' ≤ xs.length := by simpa using hi
      have ih := phiAux_drop_fst (m := m) hxs i' hi'
      have hshift :
          ∑ j ∈ Finset.Ico (i' + 1) (x :: xs).length, ((x :: xs).getD j 0 - 1) =
            ∑ j ∈ Finset.Ico i' xs.length, (xs.getD j 0 - 1) := by
        rw [List.length_cons, sum_Ico_shift_succ (fun j ↦ (x :: xs).getD j 0 - 1) i' xs.length]
        refine Finset.sum_congr rfl fun j _ ↦ by simp
      rw [List.drop_succ_cons, hshift]; exact ih

private lemma suffixRegular_drop_iff {m : ℕ} :
    ∀ {l : List ℕ} (i : ℕ), i ≤ l.length →
      (SuffixRegular m (l.drop i) ↔ ∀ k, i ≤ k → k < l.length → ¬ m ∣ (phiAux m (l.drop k)).1)
  | [], i, hi => by
    cases i with
    | zero => simp
    | succ _ => simp at hi
  | x :: xs, i, hi => by
    cases i with
    | zero =>
      have ih := suffixRegular_drop_iff (m := m) (l := xs) 0 (Nat.zero_le _)
      simp only [List.drop_zero, Nat.zero_le, true_implies] at ih ⊢
      rw [suffixRegular_cons, ih]
      constructor
      · rintro ⟨h0, htail⟩ k hk
        cases k with
        | zero => simpa using h0
        | succ k' => exact htail k' (by simpa using hk)
      · intro hall
        exact ⟨by simpa using hall 0 (by simp), fun k' hk' ↦ hall (k' + 1) (by simpa using hk')⟩
    | succ i' =>
      have hi' : i' ≤ xs.length := by simpa using hi
      have ih := suffixRegular_drop_iff (m := m) (l := xs) i' hi'
      rw [List.drop_succ_cons, ih]
      constructor
      · intro h k hik hk
        cases k with
        | zero => omega
        | succ k' => exact h k' (by omega) (by simpa using hk)
      · intro h k' hik' hk'
        exact h (k' + 1) (by omega) (by simpa using hk')

/-- Equivalence between `IsMRegular m c` and `SuffixRegular m c.blocks`. -/
theorem isMRegular_iff_suffixRegular {m n : ℕ} (c : Composition n) :
    IsMRegular m c ↔ SuffixRegular m c.blocks := by
  have hdrop := suffixRegular_drop_iff (m := m) (l := c.blocks) 0 (Nat.zero_le _)
  simp only [List.drop_zero, Nat.zero_le, true_implies, c.blocks_length] at hdrop
  rw [isMRegular_iff, hdrop]
  refine forall₂_congr fun i hi ↦ ?_
  rw [phiAux_drop_fst (fun _ hx ↦ c.one_le_blocks hx) i (by rw [c.blocks_length]; exact hi.le),
    c.blocks_length]

private lemma phiAux_snd_spec {m : ℕ} (hm : 2 ≤ m) :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → SuffixRegular m l →
      (∀ y ∈ (phiAux m l).2, 1 ≤ y ∧ ¬ m ∣ y) ∧ (phiAux m l).2.sum = l.sum
  | [], _, _ => ⟨fun _ h ↦ by simp at h, rfl⟩
  | x :: xs, hl, hreg => by
    have hxs : ∀ z ∈ xs, 1 ≤ z := fun z hz ↦ hl z (List.mem_cons_of_mem x hz)
    have ih := phiAux_snd_spec hm hxs hreg.2
    have hx := hl x List.mem_cons_self
    have hj_pos : 1 ≤ (phiAux m xs).1 := phiAux_fst_pos hxs
    have hfst : (phiAux m (x :: xs)).1 = (phiAux m xs).1 + x - 1 := by
      simp only [phiAux_cons, phiStep_def]; split_ifs <;> rfl
    have hj_nd : ¬ m ∣ (phiAux m xs).1 + x - 1 := hfst ▸ hreg.1
    rw [phiAux_cons, phiStep_def]
    split_ifs with hmx
    · have hle_mx : m ≤ x := Nat.le_of_dvd hx hmx
      set j := (phiAux m xs).1 + x - 1
      set r := j % m
      have hr_lt : r < m := Nat.mod_lt j (by omega)
      have hr_pos : 0 < r := Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp hj_nd)
      have hb_pos : 1 ≤ m - r := by omega
      have hb_lt : m - r < m := by omega
      have hb_nd : ¬ m ∣ m - r := Nat.not_dvd_of_pos_of_lt hb_pos hb_lt
      have ha_pos : 1 ≤ x - (m - r) := by omega
      have ha_nd : ¬ m ∣ x - (m - r) := by
        intro hda
        have hsum : (x - (m - r)) + (m - r) = x := Nat.sub_add_cancel (by omega)
        have hdb : m ∣ m - r := (Nat.dvd_add_right hda).mp (by rw [hsum]; exact hmx)
        exact hb_nd hdb
      refine ⟨fun y hy ↦ ?_, ?_⟩
      · simp only [List.mem_cons] at hy
        rcases hy with h1 | h2 | hy'
        · exact h1 ▸ ⟨ha_pos, ha_nd⟩
        · exact h2 ▸ ⟨hb_pos, hb_nd⟩
        · exact ih.1 y hy'
      · simp only [List.sum_cons, ih.2]; omega
    · refine ⟨fun y hy ↦ (List.mem_cons.mp hy).elim (fun h ↦ h ▸ ⟨hx, hmx⟩) (ih.1 y), ?_⟩
      simp [ih.2]

/-- Waldron's map `φ : compMRegular n m → compNotDvd n m` (`draft.tex:572-591`). -/
def phi {n m : ℕ} (hm : 2 ≤ m) (c : compMRegular n m) : compNotDvd n m :=
  have hreg : SuffixRegular m c.1.blocks :=
    (isMRegular_iff_suffixRegular c.1).mp (mem_compMRegular.mp c.2)
  have hspec := phiAux_snd_spec hm (fun _ hx ↦ c.1.one_le_blocks hx) hreg
  ⟨⟨(phiAux m c.1.blocks).2, fun hx ↦ (hspec.1 _ hx).1, by rw [hspec.2, c.1.blocks_sum]⟩,
    mem_compNotDvd.mpr fun y hy ↦ (hspec.1 y hy).2⟩

/-- Block list of `phi hm c`. -/
@[simp]
theorem phi_blocks {n m : ℕ} (hm : 2 ≤ m) (c : compMRegular n m) :
    (phi hm c).1.blocks = (phiAux m c.1.blocks).2 := by rfl

/-- Single right-to-left inverse step reconstructing `c` from `d` (`draft.tex:620-633`). -/
def phiInvStep (m y : ℕ) (acc : ℕ × Option ℕ × List ℕ) : ℕ × Option ℕ × List ℕ :=
  match acc.2.1 with
  | some b => (acc.1 + y, none, (y + b) :: acc.2.2)
  | none =>
    let j' := acc.1 + y - 1
    if ¬ m ∣ j' then (j', none, y :: acc.2.2)
    else (j', some y, acc.2.2)

/-- Definitional unfolding of `phiInvStep`. -/
theorem phiInvStep_def (m y : ℕ) (acc : ℕ × Option ℕ × List ℕ) :
    phiInvStep m y acc =
      match acc.2.1 with
      | some b => (acc.1 + y, none, (y + b) :: acc.2.2)
      | none =>
        let j' := acc.1 + y - 1
        if ¬ m ∣ j' then (j', none, y :: acc.2.2)
        else (j', some y, acc.2.2) := by rfl

@[simp]
theorem phiInvStep_some (m y a b : ℕ) (l : List ℕ) :
    phiInvStep m y (a, some b, l) = (a + y, none, (y + b) :: l) := by rfl

@[simp]
theorem phiInvStep_none (m y a : ℕ) (l : List ℕ) :
    phiInvStep m y (a, none, l) =
      if ¬ m ∣ a + y - 1 then (a + y - 1, none, y :: l)
      else (a + y - 1, some y, l) := by rfl

/-- Right-to-left inverse reconstruction `phiInvAux` (`draft.tex:620-633`). -/
def phiInvAux (m : ℕ) : List ℕ → ℕ × Option ℕ × List ℕ
  | [] => (1, none, [])
  | y :: ys => phiInvStep m y (phiInvAux m ys)

@[simp]
theorem phiInvAux_nil (m : ℕ) : phiInvAux m [] = (1, none, []) := by rfl

@[simp]
theorem phiInvAux_cons (m y : ℕ) (ys : List ℕ) :
    phiInvAux m (y :: ys) = phiInvStep m y (phiInvAux m ys) := by rfl

/-- Left-inverse property of `phiInvAux` on `(phiAux m l).2` for any positive `m`-regular list
`l`. -/
theorem phiInvAux_phiAux {m : ℕ} (hm : 2 ≤ m) :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → SuffixRegular m l →
      phiInvAux m (phiAux m l).2 = ((phiAux m l).1, none, l)
  | [], _, _ => rfl
  | x :: xs, hl, hreg => by
    have hxs : ∀ z ∈ xs, 1 ≤ z := fun z hz ↦ hl z (List.mem_cons_of_mem x hz)
    have ih := phiInvAux_phiAux hm hxs hreg.2
    have hx := hl x List.mem_cons_self
    have hj_pos : 1 ≤ (phiAux m xs).1 := phiAux_fst_pos hxs
    set j0 := (phiAux m xs).1
    have hfst : (phiAux m (x :: xs)).1 = j0 + x - 1 := by
      simp only [phiAux_cons, phiStep_def]; split_ifs <;> rfl
    have hj_nd : ¬ m ∣ j0 + x - 1 := hfst ▸ hreg.1
    rw [phiAux_cons, phiStep_def]
    split_ifs with hmx
    · dsimp only
      set j := j0 + x - 1
      set r := j % m
      have hr_lt : r < m := Nat.mod_lt j (by omega)
      have hr_pos : 0 < r := Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp hj_nd)
      have hmx_le : m ≤ x := Nat.le_of_dvd hx hmx
      set b := m - r
      set a := x - b
      have hjb_add : (j0 + b - 1) + x = j + (m - r) := by omega
      have hjm : m ∣ j + (m - r) := by
        have hdiv := Nat.div_add_mod j m
        refine ⟨j / m + 1, ?_⟩
        rw [mul_add, mul_one]; omega
      have hm_jb : m ∣ j0 + b - 1 := (Nat.dvd_add_left hmx).mp (hjb_add ▸ hjm)
      have hstep : phiInvStep m b (j0, none, xs) = (j0 + b - 1, some b, xs) := by
        dsimp only [phiInvStep]
        split_ifs
        rfl
      rw [phiInvAux_cons, phiInvAux_cons, ih, hstep]
      dsimp only [phiInvStep]
      refine Prod.ext (by omega) (Prod.ext rfl (congrArg (· :: xs) (by omega)))
    · dsimp only
      rw [phiInvAux_cons, ih]
      dsimp only [phiInvStep]
      split_ifs
      rfl

/-- Injectivity of `phi hm : compMRegular n m → compNotDvd n m` (`draft.tex:620-633`). -/
theorem phi_injective {n m : ℕ} (hm : 2 ≤ m) : Function.Injective (phi (n := n) hm) := by
  intro c₁ c₂ heq
  have hb : (phiAux m c₁.1.blocks).2 = (phiAux m c₂.1.blocks).2 := by
    simpa [phi_blocks] using congrArg (fun u : compNotDvd n m ↦ u.1.blocks) heq
  have h1 := phiInvAux_phiAux hm (fun _ hx ↦ c₁.1.one_le_blocks hx)
    ((isMRegular_iff_suffixRegular c₁.1).mp (mem_compMRegular.mp c₁.2))
  have h2 := phiInvAux_phiAux hm (fun _ hx ↦ c₂.1.one_le_blocks hx)
    ((isMRegular_iff_suffixRegular c₂.1).mp (mem_compMRegular.mp c₂.2))
  have hc : c₁.1.blocks = c₂.1.blocks := by
    have := h1.symm.trans ((congrArg (phiInvAux m) hb).trans h2)
    exact congrArg (fun p : ℕ × Option ℕ × List ℕ ↦ p.2.2) this
  exact Subtype.ext (Composition.ext hc)

/-- Figure 6 witness (`draft.tex:593-618`): at `m = 3`, `c = (6, 2, 4, 3, 2)` is `3`-regular and
`φ(c) = (4, 2, 2, 4, 1, 2, 2)`. -/
theorem phi_figure6_witness :
    let c₀ : Composition 17 := ⟨[6, 2, 4, 3, 2], by decide, by decide⟩
    ∃ hc : c₀ ∈ compMRegular 17 3,
      (phi (n := 17) (m := 3) (by omega) ⟨c₀, hc⟩).1.blocks = [4, 2, 2, 4, 1, 2, 2] := by
  let c₀ : Composition 17 := ⟨[6, 2, 4, 3, 2], by decide, by decide⟩
  have hreg : SuffixRegular 3 [6, 2, 4, 3, 2] := by decide
  have hc : c₀ ∈ compMRegular 17 3 :=
    mem_compMRegular.mpr ((isMRegular_iff_suffixRegular c₀).mpr hreg)
  refine ⟨hc, ?_⟩
  rw [phi_blocks]
  exact (by decide : (phiAux 3 [6, 2, 4, 3, 2]).2 = [4, 2, 2, 4, 1, 2, 2])

end Papers.arxiv_2302_00645
