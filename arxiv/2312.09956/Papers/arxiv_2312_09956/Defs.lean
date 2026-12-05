module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Millichap, Yeeka Yau, "An
   artificial neural network approach to finding the key length of the Vigenère cipher",
   arXiv:2312.09956, https://arxiv.org/abs/2312.09956. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vigenère Cipher, Coset Partitions, and Letter Frequencies (`arXiv:2312.09956`)

Core definitions and structural identities for texts over the 26-letter alphabet `ZMod 26`,
Vigenère encryption/decryption, monoalphabetic Caesar shifts, modular coset decompositions,
and letter frequency counts/relative frequencies from Sections 1–2 of Millichap and Yau,
*An artificial neural network approach to finding the key length of the Vigenère cipher*
(`arXiv:2312.09956`).

## Main definitions

* `Papers.arxiv_2312_09956.vigenereEncrypt` / `vigenereDecrypt`: polyalphabetic Vigenère
  encryption and decryption on `Fin N → ZMod 26` with a keyword of length `k > 0` (§1, L89).
* `Papers.arxiv_2312_09956.caesarShift`: monoalphabetic Caesar shift by `s : ZMod 26`.
* `Papers.arxiv_2312_09956.cosetLen` and `coset`: partition of a text of length `N` into `m`
  residue-class cosets (§1 L89, §2.2 L131, §2.3 L147).
* `Papers.arxiv_2312_09956.letterCount` and `relFreq`: letter counts `f_a` and relative
  frequencies `f_a / N` over `ZMod 26` (§2.2 L122, §2.3 L144).

## Main results

* `vigenereDecrypt_vigenereEncrypt` and `vigenereEncrypt_vigenereDecrypt`: exact invertibility.
* `coset_vigenereEncrypt_of_dvd`: for any conjectured key length `m` divisible by the true key
  length `k`, every ciphertext coset is a monoalphabetic Caesar shift of the plaintext coset.
* `letterCount_comp_equiv` and `relFreq_comp_equiv`: equivariance of frequencies under any
  monoalphabetic substitution `σ : Equiv.Perm (ZMod 26)`.
* `sum_letterCount_subcosets`: exact additivity of letter counts when refining `m`-cosets into
  `(lam * m)`-cosets.
-/

public section

namespace Papers.arxiv_2312_09956

/-- Vigenère encryption of a plaintext `M : Fin N → ZMod 26` using a keyword
`key : Fin k → ZMod 26` of positive length `k` (§1, `main.tex:89`). -/
def vigenereEncrypt {N k : ℕ} (hk : 0 < k) (M : Fin N → ZMod 26)
    (key : Fin k → ZMod 26) : Fin N → ZMod 26 :=
  fun i ↦ M i + key ⟨i.1 % k, Nat.mod_lt i.1 hk⟩

/-- Vigenère decryption of a ciphertext `C : Fin N → ZMod 26` using a keyword
`key : Fin k → ZMod 26` of positive length `k` (§1, `main.tex:89`). -/
def vigenereDecrypt {N k : ℕ} (hk : 0 < k) (C : Fin N → ZMod 26)
    (key : Fin k → ZMod 26) : Fin N → ZMod 26 :=
  fun i ↦ C i - key ⟨i.1 % k, Nat.mod_lt i.1 hk⟩

/-- Monoalphabetic Caesar shift of a text `M : Fin N → ZMod 26` by shift `s : ZMod 26`
(§1, `main.tex:89`; §2.2, `main.tex:131`). -/
def caesarShift {N : ℕ} (s : ZMod 26) (M : Fin N → ZMod 26) : Fin N → ZMod 26 :=
  fun i ↦ M i + s

/-- Pointwise evaluation of `vigenereEncrypt`. -/
theorem vigenereEncrypt_apply {N k : ℕ} (hk : 0 < k) (M : Fin N → ZMod 26)
    (key : Fin k → ZMod 26) (i : Fin N) :
    vigenereEncrypt hk M key i = M i + key ⟨i.1 % k, Nat.mod_lt i.1 hk⟩ := by
  rfl

/-- Pointwise evaluation of `vigenereDecrypt`. -/
theorem vigenereDecrypt_apply {N k : ℕ} (hk : 0 < k) (C : Fin N → ZMod 26)
    (key : Fin k → ZMod 26) (i : Fin N) :
    vigenereDecrypt hk C key i = C i - key ⟨i.1 % k, Nat.mod_lt i.1 hk⟩ := by
  rfl

/-- Pointwise evaluation of `caesarShift`. -/
theorem caesarShift_apply {N : ℕ} (s : ZMod 26) (M : Fin N → ZMod 26) (i : Fin N) :
    caesarShift s M i = M i + s := by
  rfl

/-- Vigenère decryption recovers the plaintext from Vigenère encryption. -/
theorem vigenereDecrypt_vigenereEncrypt {N k : ℕ} (hk : 0 < k) (M : Fin N → ZMod 26)
    (key : Fin k → ZMod 26) :
    vigenereDecrypt hk (vigenereEncrypt hk M key) key = M := by
  funext i
  simp [vigenereDecrypt, vigenereEncrypt]

/-- Vigenère encryption recovers the ciphertext from Vigenère decryption. -/
theorem vigenereEncrypt_vigenereDecrypt {N k : ℕ} (hk : 0 < k) (C : Fin N → ZMod 26)
    (key : Fin k → ZMod 26) :
    vigenereEncrypt hk (vigenereDecrypt hk C key) key = C := by
  funext i
  simp [vigenereDecrypt, vigenereEncrypt]

/-- A Caesar shift acts as composition with the permutation `Equiv.addRight s` on `ZMod 26`. -/
theorem caesarShift_eq_comp_addRight {N : ℕ} (s : ZMod 26) (M : Fin N → ZMod 26) :
    caesarShift s M = Equiv.addRight s ∘ M := by
  funext i
  rfl

/-- Number of positions in `Fin N` congruent to `j` modulo `m`, i.e., the length of the
`j`-th coset when partitioning a text of length `N` into `m` cosets (§1 `main.tex:89`,
§2.2 `main.tex:131`, §2.3 `main.tex:147`). -/
def cosetLen (N m : ℕ) (j : Fin m) : ℕ :=
  (N + m - 1 - j.1) / m

/-- Equivalence characterizing valid coset indices `t < cosetLen N m j` as `j + t * m < N`. -/
theorem lt_cosetLen_iff {N m : ℕ} {j : Fin m} {t : ℕ} :
    t < cosetLen N m j ↔ j.1 + t * m < N := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) j.2
  rw [cosetLen]
  by_cases hj : j.1 < N
  · have hsub : N + m - 1 - j.1 = (N - 1 - j.1) + m := by omega
    rw [hsub, Nat.add_div_right _ hm, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hm]
    omega
  · have hsmall : N + m - 1 - j.1 < m := by omega
    rw [Nat.div_eq_of_lt hsmall]
    constructor
    · intro ht
      omega
    · intro hlt
      omega

/-- Every index `t < cosetLen N m j` maps to a valid text position `j + t * m < N`. -/
theorem coset_index_lt {N m : ℕ} {j : Fin m} {t : ℕ} (ht : t < cosetLen N m j) :
    j.1 + t * m < N :=
  lt_cosetLen_iff.mp ht

/-- The `j`-th coset `ℳ_j` obtained by extracting every `m`-th letter starting at offset `j`
from a text `M` of length `N` (§2.2 `main.tex:131`, §2.3 `main.tex:147`). -/
def coset {N : ℕ} (M : Fin N → ZMod 26) (m : ℕ) (j : Fin m) :
    Fin (cosetLen N m j) → ZMod 26 :=
  fun t ↦ M ⟨j.1 + t.1 * m, coset_index_lt t.2⟩

/-- Pointwise evaluation of `coset`. -/
theorem coset_apply {N : ℕ} (M : Fin N → ZMod 26) (m : ℕ) (j : Fin m)
    (t : Fin (cosetLen N m j)) :
    coset M m j t = M ⟨j.1 + t.1 * m, coset_index_lt t.2⟩ := by
  rfl

/-- For `m ≤ N`, every `m`-coset of a length-`N` text is nonempty. -/
theorem cosetLen_pos_of_le {N m : ℕ} (hm : m ≤ N) (j : Fin m) :
    0 < cosetLen N m j := by
  rw [lt_cosetLen_iff]
  omega

/-- If `N ≤ L * m`, every `m`-coset has length at most `L`. -/
theorem cosetLen_le_of_le_mul {N m L : ℕ} (hN : N ≤ L * m) (j : Fin m) :
    cosetLen N m j ≤ L := by
  by_contra hlt
  have hgt : L < cosetLen N m j := Nat.lt_of_not_ge hlt
  have hidx := coset_index_lt hgt
  omega

/-- If `m ∣ N`, every `m`-coset has exact length `N / m`. -/
theorem cosetLen_eq_of_dvd {N m : ℕ} (hdvd : m ∣ N) (j : Fin m) :
    cosetLen N m j = N / m := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) j.2
  rcases hdvd with ⟨q, rfl⟩
  rw [Nat.mul_div_cancel_left q hm]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hlt : m * 0 + m - 1 - j.1 < m := by omega
    exact Nat.div_eq_of_lt hlt
  · apply le_antisymm
    · exact cosetLen_le_of_le_mul (by rw [mul_comm]) j
    · have hlt : q - 1 < cosetLen (m * q) m j := by
        rw [lt_cosetLen_iff]
        have h1 : (q - 1) * m + m = m * q := by
          have := Nat.sub_add_cancel (Nat.succ_le_of_lt hq)
          nlinarith
        omega
      omega

/-- When `m = 1`, the unique coset has full length `N`. -/
theorem cosetLen_one (N : ℕ) (j : Fin 1) : cosetLen N 1 j = N := by
  simp [cosetLen]

/-- Coset extraction commutes with any letter-by-letter map `f : ZMod 26 → ZMod 26`. -/
theorem coset_comp {N : ℕ} (f : ZMod 26 → ZMod 26) (M : Fin N → ZMod 26) (m : ℕ) (j : Fin m) :
    coset (f ∘ M) m j = f ∘ coset M m j := by
  funext t
  rfl

/-- Coset extraction commutes with a monoalphabetic Caesar shift. -/
theorem coset_caesarShift {N : ℕ} (s : ZMod 26) (M : Fin N → ZMod 26) (m : ℕ) (j : Fin m) :
    coset (caesarShift s M) m j = caesarShift s (coset M m j) := by
  funext t
  rfl

/-- Fundamental Vigenère coset theorem (§1 `main.tex:89`, §2.2 `main.tex:131`):
when the conjectured key length `m` is a multiple of the true key length `k`, every coset `ℳ_j`
of the Vigenère ciphertext is a monoalphabetic Caesar shift of the plaintext coset by the
`(j mod k)`-th key letter. -/
theorem coset_vigenereEncrypt_of_dvd {N k m : ℕ} (hk : 0 < k) (hkm : k ∣ m)
    (M : Fin N → ZMod 26) (key : Fin k → ZMod 26) (j : Fin m) :
    coset (vigenereEncrypt hk M key) m j =
      caesarShift (key ⟨j.1 % k, Nat.mod_lt j.1 hk⟩) (coset M m j) := by
  funext t
  rcases hkm with ⟨c, rfl⟩
  simp only [coset_apply, vigenereEncrypt_apply, caesarShift_apply]
  congr 2
  apply Fin.ext
  change (j.1 + t.1 * (k * c)) % k = j.1 % k
  have hmul : t.1 * (k * c) = k * (t.1 * c) := by ring
  rw [hmul, Nat.add_mul_mod_self_left]

/-- Letter frequency `f_a(ℳ)`: number of occurrences of `a : ZMod 26` in `M`
(§2.2 `main.tex:122`, §2.3 `main.tex:144`). -/
def letterCount {N : ℕ} (M : Fin N → ZMod 26) (a : ZMod 26) : ℕ :=
  (Finset.univ.filter (fun i : Fin N ↦ M i = a)).card

/-- Fiber-cardinality specification of `letterCount`. -/
theorem letterCount_eq_card {N : ℕ} (M : Fin N → ZMod 26) (a : ZMod 26) :
    letterCount M a = (Finset.univ.filter (fun i : Fin N ↦ M i = a)).card := by
  rfl

/-- Relative frequency `f_a(ℳ) / N` of letter `a : ZMod 26` in `M` (§2.3 `main.tex:144`). -/
noncomputable def relFreq {N : ℕ} (M : Fin N → ZMod 26) (a : ZMod 26) : ℝ :=
  (letterCount M a : ℝ) / (N : ℝ)

/-- Unfolding `relFreq` into a ratio of real casts. -/
theorem relFreq_eq_div {N : ℕ} (M : Fin N → ZMod 26) (a : ZMod 26) :
    relFreq M a = (letterCount M a : ℝ) / (N : ℝ) := by
  rfl

/-- Every relative frequency is nonnegative. -/
theorem relFreq_nonneg {N : ℕ} (M : Fin N → ZMod 26) (a : ZMod 26) :
    0 ≤ relFreq M a := by
  rw [relFreq]
  positivity

/-- The letter counts of a length-`N` text sum to `N`. -/
theorem sum_letterCount {N : ℕ} (M : Fin N → ZMod 26) :
    ∑ a : ZMod 26, letterCount M a = N := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset (ZMod 26)))
    (f := M) (fun _ _ ↦ Finset.mem_univ _)
  simpa [letterCount] using h.symm

/-- Every letter count is at most the text length `N`. -/
theorem letterCount_le {N : ℕ} (M : Fin N → ZMod 26) (a : ZMod 26) :
    letterCount M a ≤ N := by
  have h : letterCount M a ≤ ∑ b : ZMod 26, letterCount M b :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
  rwa [sum_letterCount] at h

/-- Every relative frequency is at most `1`. -/
theorem relFreq_le_one {N : ℕ} (M : Fin N → ZMod 26) (a : ZMod 26) :
    relFreq M a ≤ 1 := by
  rw [relFreq]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hN)]
    exact Nat.cast_le.mpr (letterCount_le M a)

/-- For a nonempty text, the relative frequencies across all 26 letters sum to `1`. -/
theorem sum_relFreq {N : ℕ} (hN : 0 < N) (M : Fin N → ZMod 26) :
    ∑ a : ZMod 26, relFreq M a = 1 := by
  simp only [relFreq, ← Finset.sum_div]
  have hsum : (∑ a : ZMod 26, (letterCount M a : ℝ)) = (N : ℝ) := by
    exact_mod_cast sum_letterCount M
  rw [hsum, div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))]

/-- Letter counts are equivariant under any monoalphabetic substitution `σ : Equiv.Perm (ZMod 26)`.
-/
theorem letterCount_comp_equiv {N : ℕ} (σ : Equiv.Perm (ZMod 26)) (M : Fin N → ZMod 26)
    (a : ZMod 26) :
    letterCount (σ ∘ M) (σ a) = letterCount M a := by
  simp only [letterCount, Function.comp_apply, σ.injective.eq_iff]

/-- Letter counts under a monoalphabetic substitution via the inverse permutation. -/
theorem letterCount_comp_equiv_apply {N : ℕ} (σ : Equiv.Perm (ZMod 26)) (M : Fin N → ZMod 26)
    (a : ZMod 26) :
    letterCount (σ ∘ M) a = letterCount M (σ.symm a) := by
  have h := letterCount_comp_equiv σ M (σ.symm a)
  simpa using h

/-- Relative frequencies under a monoalphabetic substitution permute by `σ.symm`. -/
theorem relFreq_comp_equiv_apply {N : ℕ} (σ : Equiv.Perm (ZMod 26)) (M : Fin N → ZMod 26)
    (a : ZMod 26) :
    relFreq (σ ∘ M) a = relFreq M (σ.symm a) := by
  simp [relFreq, letterCount_comp_equiv_apply]

/-- Letter counts are invariant under index re-indexing `e : Fin N' ≃ Fin N`. -/
theorem letterCount_comp_finEquiv {N N' : ℕ} (e : Fin N' ≃ Fin N) (M : Fin N → ZMod 26)
    (a : ZMod 26) :
    letterCount (M ∘ e) a = letterCount M a := by
  simp only [letterCount]
  refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact e.injective h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨e.symm i, ?_, by simp⟩
    simp [hi]

/-- For `m = 1`, the unique coset has the same letter counts as the full text. -/
theorem letterCount_coset_one {N : ℕ} (M : Fin N → ZMod 26) (j : Fin 1) (a : ZMod 26) :
    letterCount (coset M 1 j) a = letterCount M a := by
  have hlen : cosetLen N 1 j = N := cosetLen_one N j
  let e : Fin (cosetLen N 1 j) ≃ Fin N :=
    { toFun := fun t ↦ ⟨j.1 + t.1 * 1, coset_index_lt t.2⟩
      invFun := fun i ↦ ⟨i.1, by omega⟩
      left_inv := fun t ↦ by apply Fin.ext; simp
      right_inv := fun i ↦ by apply Fin.ext; simp }
  exact letterCount_comp_finEquiv e M a

/-- Exact sub-coset decomposition: splitting the `j`-th `m`-coset of `M` into its `lam`
sub-cosets modulo `lam * m` partitions all letter occurrences cleanly. -/
theorem sum_letterCount_subcosets {N m lam : ℕ} (hlam : 0 < lam) (M : Fin N → ZMod 26)
    (j : Fin m) (a : ZMod 26) :
    ∑ r : Fin lam,
        letterCount (coset M (lam * m) ⟨j.1 + r.1 * m, by nlinarith [j.2, r.2]⟩) a =
      letterCount (coset M m j) a := by
  simp only [letterCount]
  rw [← Finset.card_sigma]
  refine Finset.card_bij
    (fun p _ ↦
      ⟨p.1.1 + p.2.1 * lam, by
        have hp : j.1 + p.1.1 * m + p.2.1 * (lam * m) < N := coset_index_lt p.2.2
        rw [lt_cosetLen_iff]
        have heq : j.1 + (p.1.1 + p.2.1 * lam) * m =
            j.1 + p.1.1 * m + p.2.1 * (lam * m) := by ring
        rw [heq]
        exact hp⟩)
    ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
    simpa only [coset_apply, show j.1 + (p.1.1 + p.2.1 * lam) * m =
        (j.1 + p.1.1 * m) + p.2.1 * (lam * m) by ring] using hp
  · intro p₁ _ p₂ _ heq
    have hval : p₁.1.1 + p₁.2.1 * lam = p₂.1.1 + p₂.2.1 * lam := congrArg Fin.val heq
    have hr : p₁.1.1 = p₂.1.1 := by
      have h1 := congrArg (· % lam) hval
      simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p₁.1.2,
        Nat.mod_eq_of_lt p₂.1.2] at h1
      exact h1
    have ht : p₁.2.1 = p₂.2.1 := by
      have h2 : p₁.2.1 * lam = p₂.2.1 * lam := by omega
      exact Nat.eq_of_mul_eq_mul_right hlam h2
    cases p₁ with | mk r₁ t₁ =>
    cases p₂ with | mk r₂ t₂ =>
    have hr' : r₁ = r₂ := Fin.ext hr
    subst hr'
    congr
    exact Fin.ext ht
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    let r : Fin lam := ⟨t.1 % lam, Nat.mod_lt t.1 hlam⟩
    let q : ℕ := t.1 / lam
    have htr : r.1 + q * lam = t.1 := by
      change t.1 % lam + (t.1 / lam) * lam = t.1
      have hdiv := Nat.div_add_mod t.1 lam
      linarith
    have hq_lt : q < cosetLen N (lam * m) ⟨j.1 + r.1 * m, by nlinarith [j.2, r.2]⟩ := by
      rw [lt_cosetLen_iff]
      change j.1 + r.1 * m + q * (lam * m) < N
      have ht_lt : j.1 + t.1 * m < N := coset_index_lt t.2
      have heq : j.1 + r.1 * m + q * (lam * m) = j.1 + t.1 * m := by
        have h1 : r.1 * m + q * (lam * m) = (r.1 + q * lam) * m := by ring
        rw [add_assoc, h1, htr]
      rw [heq]
      exact ht_lt
    refine ⟨⟨r, ⟨q, hq_lt⟩⟩, ?_, Fin.ext htr⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
    have heq : (j.1 + r.1 * m) + q * (lam * m) = j.1 + t.1 * m := by
      have h1 : r.1 * m + q * (lam * m) = (r.1 + q * lam) * m := by ring
      rw [add_assoc, h1, htr]
    simpa only [coset_apply, heq] using ht

/-- When `(lam * m) ∣ N`, the relative frequency of each letter in the `j`-th `m`-coset equals the
exact arithmetic average of its relative frequencies across the `lam` sub-cosets modulo `lam * m`.
-/
theorem relFreq_coset_eq_avg_subcosets {N m lam : ℕ} (hN : 0 < N) (hm : 0 < m) (hlam : 0 < lam)
    (hdvd : lam * m ∣ N) (M : Fin N → ZMod 26) (j : Fin m) (a : ZMod 26) :
    relFreq (coset M m j) a =
      (1 / (lam : ℝ)) *
        ∑ r : Fin lam,
          relFreq (coset M (lam * m) ⟨j.1 + r.1 * m, by nlinarith [j.2, r.2]⟩) a := by
  have hm_dvd : m ∣ N := dvd_trans (dvd_mul_left m lam) hdvd
  have hlen_m : cosetLen N m j = N / m := cosetLen_eq_of_dvd hm_dvd j
  have hlen_sub : ∀ r : Fin lam,
      cosetLen N (lam * m) ⟨j.1 + r.1 * m, by nlinarith [j.2, r.2]⟩ = N / (lam * m) :=
    fun r ↦ cosetLen_eq_of_dvd hdvd _
  rcases hdvd with ⟨q, hq⟩
  have hq_pos : 0 < q := by
    by_contra hq0
    have : q = 0 := by omega
    subst this
    omega
  have hNm : N / m = lam * q := by
    rw [hq, show lam * m * q = m * (lam * q) by ring, Nat.mul_div_cancel_left _ hm]
  have hNlm : N / (lam * m) = q := by
    rw [hq, Nat.mul_div_cancel_left _ (Nat.mul_pos hlam hm)]
  simp only [relFreq, hlen_m, hlen_sub, hNm, hNlm]
  rw [← Finset.sum_div]
  have hsum :
      (∑ r : Fin lam,
          (letterCount (coset M (lam * m) ⟨j.1 + r.1 * m, by nlinarith [j.2, r.2]⟩) a : ℝ)) =
        (letterCount (coset M m j) a : ℝ) := by
    exact_mod_cast sum_letterCount_subcosets hlam M j a
  rw [hsum]
  have hlam_ne : (lam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hlam)
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq_pos)
  push_cast
  field_simp [hlam_ne, hq_ne]

end Papers.arxiv_2312_09956
