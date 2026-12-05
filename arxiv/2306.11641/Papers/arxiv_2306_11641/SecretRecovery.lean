module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cathy Yuanchen Li, Emily Wenger, Zeyuan
   Allen-Zhu, Francois Charton, Kristin Lauter, "SALSA VERDE: a machine learning attack on
   Learning With Errors with sparse small secrets", arXiv:2306.11641,
   https://arxiv.org/abs/2306.11641. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11641.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.ValMinAbs

/-!
# Secret Recovery Distinguishers and the NoMod Characterization

Formalization of SALSA VERDE's single-bit and two-bit secret-recovery distinguishers, the
exponential-to-two candidate reduction for ternary secrets, and the exact characterization of the
`NoMod` criterion (`arXiv:2306.11641`, §2 `main.tex:312,318`, §3 `main.tex:334–339`, §5
`main.tex:491–494`).

## Main definitions

* `Papers.arxiv_2306_11641.swapCoords`: exchange coordinates `i` and `j` of a vector `a`.
* `Papers.arxiv_2306_11641.shiftPair`: shift coordinate `i` by `+c` and coordinate `j` by `-c`.
* `Papers.arxiv_2306_11641.ternaryGuessFromClasses`: reconstruct a candidate ternary secret from
  a candidate support `S` and two-class partition.

## Main results

* `Papers.arxiv_2306_11641.dotProduct_add_basis_sub`,
  `Papers.arxiv_2306_11641.singleBitDistinguisher_eq_iff_zero_of_ternary`,
  `Papers.arxiv_2306_11641.singleBitDistinguisher_gap_of_range`: exact behavior and `0.3q`
  separation gap of the single-bit distinguisher (§2, `main.tex:312,318`).
* `Papers.arxiv_2306_11641.dotProduct_swapCoords_sub`,
  `Papers.arxiv_2306_11641.dotProduct_shiftPair_sub`,
  `Papers.arxiv_2306_11641.swapCoords_ne_of_ternary_ne`,
  `Papers.arxiv_2306_11641.shiftPair_ne_of_ternary_ne`: both two-bit distinguisher probes for
  ternary secrets (§3, `main.tex:339`).
* `Papers.arxiv_2306_11641.ternary_two_class_recovery`,
  `Papers.arxiv_2306_11641.ternaryWithSupportEquiv`: the two-bit distinguisher reduces `2^h`
  ternary candidates to `2` opposite guesses `±g` (§3, `main.tex:334–339`).
* `Papers.arxiv_2306_11641.exists_unique_wraparound_of_satisfies`,
  `Papers.arxiv_2306_11641.isNoMod_iff_no_wraparound`,
  `Papers.arxiv_2306_11641.isNoMod_iff_centered_sum_lt_half`: exact equivalence between
  `|a · s - b| < q / 2` and absence of modular wrap-around (§5, `main.tex:491–494`).
-/

public section

namespace Papers.arxiv_2306_11641

open scoped Matrix

/-! ### Single-bit distinguisher (§2, `main.tex:312,318`) -/

/-- Perturbing coordinate `i` of `a` by `K` shifts the inner product `a · s` by `K * s i`
(`main.tex:312`). -/
theorem dotProduct_add_basis_sub {R : Type*} [CommRing R] {n : ℕ}
    (a s : Fin n → R) (i : Fin n) (K : R) :
    (a + K • Pi.single i (1 : R)) ⬝ᵥ s - a ⬝ᵥ s = K * s i := by
  classical
  simp [dotProduct, Pi.single_apply, add_mul, Finset.sum_add_distrib]

/-- If `s i = 0`, perturbing coordinate `i` of `a` by any `K` leaves the modular inner product
unchanged (`main.tex:312`). -/
theorem singleBitDistinguisher_eq_of_zero {n q : ℕ} (a : Fin n → ZMod q)
    {s : Fin n → ℤ} {i : Fin n} (hi : s i = 0) (K : ZMod q) :
    (a + K • Pi.single i (1 : ZMod q)) ⬝ᵥ intVecToZMod q s =
      a ⬝ᵥ intVecToZMod q s := by
  have h := dotProduct_add_basis_sub a (intVecToZMod q s) i K
  simp only [intVecToZMod_apply, hi, Int.cast_zero, mul_zero] at h
  exact sub_eq_zero.mp h

/-- For a ternary (hence also binary) secret `s` and any nonzero `K : ZMod q`, the single-bit
distinguisher shift vanishes if and only if `s i = 0` (`main.tex:312`). -/
theorem singleBitDistinguisher_eq_iff_zero_of_ternary {n q : ℕ} (a : Fin n → ZMod q)
    {s : Fin n → ℤ} (hs : IsTernarySecret s) (i : Fin n) {K : ZMod q} (hK : K ≠ 0) :
    (a + K • Pi.single i (1 : ZMod q)) ⬝ᵥ intVecToZMod q s =
      a ⬝ᵥ intVecToZMod q s ↔ s i = 0 := by
  constructor
  · intro h
    have hsub := dotProduct_add_basis_sub a (intVecToZMod q s) i K
    rw [h, sub_self] at hsub
    rcases (isTernarySecret_iff.mp hs) i with hm | h0 | h1
    · exfalso
      simp only [intVecToZMod_apply, hm, Int.cast_neg, Int.cast_one, mul_neg, mul_one] at hsub
      exact hK (neg_eq_zero.mp hsub.symm)
    · exact h0
    · exfalso
      simp only [intVecToZMod_apply, h1, Int.cast_one, mul_one] at hsub
      exact hK hsub.symm
  · intro hi
    exact singleBitDistinguisher_eq_of_zero a hi K

/-- When `s` is ternary, `s i ≠ 0`, and `K ∈ (0.3q, 0.7q)` (`3q < 10K < 7q`, `main.tex:318`), the
centered modular shift induced by the single-bit distinguisher has magnitude strictly greater
than `0.3q`. -/
theorem singleBitDistinguisher_gap_of_range {n q : ℕ} [NeZero q] (a : Fin n → ZMod q)
    {s : Fin n → ℤ} (hs : IsTernarySecret s) {i : Fin n} (hi : s i ≠ 0)
    {K : ℤ} (hKlo : 3 * (q : ℤ) < 10 * K) (hKhi : 10 * K < 7 * (q : ℤ)) :
    3 * (q : ℤ) <
      10 * |(((a + (K : ZMod q) • Pi.single i (1 : ZMod q)) ⬝ᵥ intVecToZMod q s -
        a ⬝ᵥ intVecToZMod q s).valMinAbs)| := by
  rw [dotProduct_add_basis_sub, intVecToZMod_apply]
  have hKpos : 0 ≤ K := by
    have hq : (0 : ℤ) ≤ q := Int.natCast_nonneg q
    linarith
  have hKlt : K < (q : ℤ) := by
    have hq : (0 : ℤ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    linarith
  have hKabs : |((K : ZMod q).valMinAbs)| = min K ((q : ℤ) - K) := by
    have hKnat : (K.toNat : ℤ) = K := Int.toNat_of_nonneg hKpos
    have hKnat_lt : K.toNat < q := by omega
    have hcast : (K : ZMod q) = (K.toNat : ZMod q) := by
      conv_lhs => rw [← hKnat]
      exact Int.cast_natCast K.toNat
    have hval : (K : ZMod q).val = K.toNat := by
      rw [hcast, ZMod.val_natCast_of_lt hKnat_lt]
    have hnatAbs := ZMod.valMinAbs_natAbs_eq_min (K : ZMod q)
    rw [hval] at hnatAbs
    have habs_int : |((K : ZMod q).valMinAbs)| = ((K : ZMod q).valMinAbs.natAbs : ℤ) :=
      (Int.natCast_natAbs _).symm
    rw [habs_int, hnatAbs]
    omega
  have habs_eq : |(((K : ZMod q) * (s i : ZMod q)).valMinAbs)| = |((K : ZMod q).valMinAbs)| := by
    rcases (isTernarySecret_iff.mp hs) i with hm | h0 | h1
    · rw [hm]
      simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one]
      have h1' : |(-(K : ZMod q)).valMinAbs| = ((-(K : ZMod q)).valMinAbs.natAbs : ℤ) :=
        (Int.natCast_natAbs _).symm
      have h2' : |(K : ZMod q).valMinAbs| = ((K : ZMod q).valMinAbs.natAbs : ℤ) :=
        (Int.natCast_natAbs _).symm
      rw [h1', h2', ZMod.natAbs_valMinAbs_neg]
    · exact absurd h0 hi
    · rw [h1]; simp
  rw [habs_eq, hKabs]
  have hmin : 3 * (q : ℤ) < 10 * min K ((q : ℤ) - K) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℤ) ≤ 10)]
    exact lt_min hKlo (by linarith)
  exact hmin

/-! ### Two-bit distinguisher for ternary secrets (§3, `main.tex:334–339`) -/

/-- Exchange coordinates `i` and `j` of a vector `a` (`main.tex:339`). -/
@[expose]
def swapCoords {R : Type*} {n : ℕ} (a : Fin n → R) (i j : Fin n) : Fin n → R :=
  a ∘ Equiv.swap i j

/-- Exchanging coordinates `i` and `j` of `a` shifts the inner product `a · s` by
`(a j - a i) * (s i - s j)` (`main.tex:339`). -/
theorem dotProduct_swapCoords_sub {R : Type*} [CommRing R] {n : ℕ}
    (a s : Fin n → R) (i j : Fin n) :
    swapCoords a i j ⬝ᵥ s - a ⬝ᵥ s = (a j - a i) * (s i - s j) := by
  classical
  by_cases hij : i = j
  · subst hij
    simp [swapCoords]
  · simp only [dotProduct, swapCoords, Function.comp_apply, ← Finset.sum_sub_distrib]
    have hzero : ∀ k : Fin n, k ∉ ({i, j} : Finset (Fin n)) →
        a (Equiv.swap i j k) * s k - a k * s k = 0 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2, sub_self]
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n)))
      (fun k _ hk ↦ hzero k hk)]
    rw [Finset.sum_pair hij, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring

/-- If `s i = s j`, exchanging coordinates `a_i` and `a_j` preserves the modular inner product
identically (`main.tex:339`). -/
theorem swapCoords_invariance_of_eq {n q : ℕ} (a : Fin n → ZMod q)
    {s : Fin n → ℤ} {i j : Fin n} (hij : s i = s j) :
    swapCoords a i j ⬝ᵥ intVecToZMod q s = a ⬝ᵥ intVecToZMod q s := by
  have h := dotProduct_swapCoords_sub a (intVecToZMod q s) i j
  simp only [intVecToZMod_apply, hij, sub_self, mul_zero] at h
  exact sub_eq_zero.mp h

/-- If `s i, s j ∈ {-1, 1}` are distinct and `2 * (a j - a i) ≠ 0` in `ZMod q`, then exchanging
coordinates `i` and `j` strictly changes the modular inner product (`main.tex:339`). -/
theorem swapCoords_ne_of_ternary_ne {n q : ℕ} {a : Fin n → ZMod q}
    {s : Fin n → ℤ} (hs : IsTernarySecret s) {i j : Fin n}
    (hi : s i ≠ 0) (hj : s j ≠ 0) (hne : s i ≠ s j)
    (ha : (2 : ZMod q) * (a j - a i) ≠ 0) :
    swapCoords a i j ⬝ᵥ intVecToZMod q s ≠ a ⬝ᵥ intVecToZMod q s := by
  intro heq
  have hsub := dotProduct_swapCoords_sub a (intVecToZMod q s) i j
  rw [heq, sub_self] at hsub
  rcases (isTernarySecret_iff.mp hs) i with hmi | h0i | h1i
  · rcases (isTernarySecret_iff.mp hs) j with hmj | h0j | h1j
    · exact hne (by rw [hmi, hmj])
    · exact hj h0j
    · apply ha
      have hcast : intVecToZMod q s i - intVecToZMod q s j = -(2 : ZMod q) := by
        simp [hmi, h1j]; ring
      rw [hcast] at hsub
      have : -((2 : ZMod q) * (a j - a i)) = 0 := by
        calc -((2 : ZMod q) * (a j - a i))
            = (a j - a i) * -(2 : ZMod q) := by ring
          _ = 0 := hsub.symm
      exact neg_eq_zero.mp this
  · exact hi h0i
  · rcases (isTernarySecret_iff.mp hs) j with hmj | h0j | h1j
    · apply ha
      have hcast : intVecToZMod q s i - intVecToZMod q s j = (2 : ZMod q) := by
        simp [h1i, hmj]; ring
      rw [hcast] at hsub
      calc (2 : ZMod q) * (a j - a i)
          = (a j - a i) * (2 : ZMod q) := by ring
        _ = 0 := hsub.symm
    · exact hj h0j
    · exact hne (by rw [h1i, h1j])

/-- Shift coordinate `i` of `a` by `+c` and coordinate `j` by `-c` (`main.tex:339`). -/
@[expose]
def shiftPair {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R)
    (i j : Fin n) (c : R) : Fin n → R :=
  a + c • Pi.single i (1 : R) - c • Pi.single j (1 : R)

/-- Shifting `a_i ↦ a_i + c` and `a_j ↦ a_j - c` changes the inner product `a · s` by
`c * (s i - s j)` (`main.tex:339`). -/
theorem dotProduct_shiftPair_sub {R : Type*} [CommRing R] {n : ℕ}
    (a s : Fin n → R) (i j : Fin n) (c : R) :
    shiftPair a i j c ⬝ᵥ s - a ⬝ᵥ s = c * (s i - s j) := by
  classical
  simp only [shiftPair, dotProduct, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- If `s i = s j`, shifting `a_i ↦ a_i + c` and `a_j ↦ a_j - c` preserves the modular inner
product identically (`main.tex:339`). -/
theorem shiftPair_invariance_of_eq {n q : ℕ} (a : Fin n → ZMod q)
    {s : Fin n → ℤ} {i j : Fin n} (hij : s i = s j) (c : ZMod q) :
    shiftPair a i j c ⬝ᵥ intVecToZMod q s = a ⬝ᵥ intVecToZMod q s := by
  have h := dotProduct_shiftPair_sub a (intVecToZMod q s) i j c
  simp only [intVecToZMod_apply, hij, sub_self, mul_zero] at h
  exact sub_eq_zero.mp h

/-- If `s i, s j ∈ {-1, 1}` are distinct and `2 * c ≠ 0` in `ZMod q`, then the `±c` shift probe
strictly changes the modular inner product (`main.tex:339`). -/
theorem shiftPair_ne_of_ternary_ne {n q : ℕ} (a : Fin n → ZMod q)
    {s : Fin n → ℤ} (hs : IsTernarySecret s) {i j : Fin n}
    (hi : s i ≠ 0) (hj : s j ≠ 0) (hne : s i ≠ s j)
    {c : ZMod q} (hc : (2 : ZMod q) * c ≠ 0) :
    shiftPair a i j c ⬝ᵥ intVecToZMod q s ≠ a ⬝ᵥ intVecToZMod q s := by
  intro heq
  have hsub := dotProduct_shiftPair_sub a (intVecToZMod q s) i j c
  rw [heq, sub_self] at hsub
  rcases (isTernarySecret_iff.mp hs) i with hmi | h0i | h1i
  · rcases (isTernarySecret_iff.mp hs) j with hmj | h0j | h1j
    · exact hne (by rw [hmi, hmj])
    · exact hj h0j
    · apply hc
      have hcast : intVecToZMod q s i - intVecToZMod q s j = -(2 : ZMod q) := by
        simp [hmi, h1j]; ring
      rw [hcast] at hsub
      have : -((2 : ZMod q) * c) = 0 := by
        calc -((2 : ZMod q) * c)
            = c * -(2 : ZMod q) := by ring
          _ = 0 := hsub.symm
      exact neg_eq_zero.mp this
  · exact hi h0i
  · rcases (isTernarySecret_iff.mp hs) j with hmj | h0j | h1j
    · apply hc
      have hcast : intVecToZMod q s i - intVecToZMod q s j = (2 : ZMod q) := by
        simp [h1i, hmj]; ring
      rw [hcast] at hsub
      calc (2 : ZMod q) * c
          = c * (2 : ZMod q) := by ring
        _ = 0 := hsub.symm
    · exact hj h0j
    · exact hne (by rw [h1i, h1j])

/-! ### Two-class sign recovery vs. naive `2^h` guessing (§3, `main.tex:334–339`) -/

/-- Reconstruct a candidate ternary secret supported on `S` by assigning `+1` to indices with
`sameClass j = true` and `-1` to indices with `sameClass j = false` (`main.tex:339`). -/
def ternaryGuessFromClasses {n : ℕ} (S : Finset (Fin n)) (sameClass : Fin n → Bool) :
    Fin n → ℤ :=
  fun j ↦ if j ∈ S then (if sameClass j then 1 else -1) else 0

/-- Every candidate produced by `ternaryGuessFromClasses` is a ternary secret. -/
theorem isTernarySecret_ternaryGuessFromClasses {n : ℕ} (S : Finset (Fin n))
    (sameClass : Fin n → Bool) :
    IsTernarySecret (ternaryGuessFromClasses S sameClass) := by
  rw [isTernarySecret_iff]
  intro j
  unfold ternaryGuessFromClasses
  split_ifs <;> simp

/-- Exact two-class recovery theorem: once partial recovery identifies the support `S` of a
nonzero ternary secret `s` and the two-bit distinguisher partitions `S` by equality with a pivot
`i₀ ∈ S`, the true secret is one of at most two candidates `g` and `-g` (`main.tex:339`). -/
theorem ternary_two_class_recovery {n : ℕ} {s : Fin n → ℤ} (hs : IsTernarySecret s)
    {S : Finset (Fin n)} (hS : ∀ j, j ∈ S ↔ s j ≠ 0) {i₀ : Fin n} (hi₀ : i₀ ∈ S) :
    let g := ternaryGuessFromClasses S (fun j ↦ decide (s j = s i₀))
    IsTernarySecret g ∧ IsTernarySecret (-g) ∧ g ≠ -g ∧ (s = g ∨ s = -g) := by
  intro g
  have hg : IsTernarySecret g := isTernarySecret_ternaryGuessFromClasses S _
  refine ⟨hg, hg.neg, ?_, ?_⟩
  · intro heq
    have hval := congrFun heq i₀
    simp only [g, ternaryGuessFromClasses, hi₀, ↓reduceIte, decide_true, Pi.neg_apply] at hval
    norm_num at hval
  · have hi₀_ne : s i₀ ≠ 0 := (hS i₀).mp hi₀
    rcases (isTernarySecret_iff.mp hs) i₀ with hmi₀ | h0i₀ | h1i₀
    · right
      funext j
      by_cases hj : j ∈ S
      · have hjne : s j ≠ 0 := (hS j).mp hj
        rcases (isTernarySecret_iff.mp hs) j with hmj | h0j | h1j
        · simp [g, ternaryGuessFromClasses, hj, hmj, hmi₀]
        · exact absurd h0j hjne
        · simp [g, ternaryGuessFromClasses, hj, h1j, hmi₀]
      · have hj0 : s j = 0 := not_not.mp ((not_congr (hS j)).mp hj)
        simp [g, ternaryGuessFromClasses, hj, hj0]
    · exact absurd h0i₀ hi₀_ne
    · left
      funext j
      by_cases hj : j ∈ S
      · have hjne : s j ≠ 0 := (hS j).mp hj
        rcases (isTernarySecret_iff.mp hs) j with hmj | h0j | h1j
        · simp [g, ternaryGuessFromClasses, hj, hmj, h1i₀]
        · exact absurd h0j hjne
        · simp [g, ternaryGuessFromClasses, hj, h1j, h1i₀]
      · have hj0 : s j = 0 := not_not.mp ((not_congr (hS j)).mp hj)
        simp [g, ternaryGuessFromClasses, hj, hj0]

/-- Explicit bijection between ternary secrets with exact support `S` and sign assignments
`S → Bool`, formalizing why naive recovery without the two-bit distinguisher faces `2^h` guesses
(`main.tex:334`). -/
def ternaryWithSupportEquiv {n : ℕ} (S : Finset (Fin n)) :
    {s : Fin n → ℤ // IsTernarySecret s ∧ ∀ i, s i ≠ 0 ↔ i ∈ S} ≃ (S → Bool) where
  toFun s i := decide (s.1 i.1 = 1)
  invFun f :=
    ⟨fun i ↦ if hi : i ∈ S then (if f ⟨i, hi⟩ then 1 else -1) else 0, by
      refine ⟨?_, ?_⟩
      · rw [isTernarySecret_iff]
        intro i
        split_ifs <;> simp
      · intro i
        dsimp only
        split_ifs <;> simp_all⟩
  left_inv := by
    rintro ⟨s, hs, hsupp⟩
    ext i
    by_cases hi : i ∈ S
    · have hne : s i ≠ 0 := (hsupp i).mpr hi
      rcases (isTernarySecret_iff.mp hs) i with hm | h0 | h1
      · simp [hi, hm]
      · exact absurd h0 hne
      · simp [hi, h1]
    · have h0 : s i = 0 := not_not.mp ((not_congr (hsupp i)).mpr hi)
      simp [hi, h0]
  right_inv := by
    intro f
    funext ⟨i, hi⟩
    cases hf : f ⟨i, hi⟩ <;> simp [hi, hf]

/-- There are exactly `2 ^ S.card` ternary secrets with exact support `S` (`main.tex:334`). -/
theorem natCard_ternary_with_support {n : ℕ} (S : Finset (Fin n)) :
    Nat.card {s : Fin n → ℤ // IsTernarySecret s ∧ ∀ i, s i ≠ 0 ↔ i ∈ S} = 2 ^ S.card := by
  rw [Nat.card_congr (ternaryWithSupportEquiv S), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-! ### Exact characterization of the `NoMod` criterion (§5, `main.tex:491–494`) -/

/-- Any LWE sample `(a, b)` satisfying `b ≡ a · s + e (mod q)` (`q > 0`) determines a unique
integer wrap-around multiple `k` such that `a · s + e = b + k * q` in centered integer coordinates
and `x = a · s - b = k * q - e` (`main.tex:492–493`). -/
theorem exists_unique_wraparound_of_satisfies {n q : ℕ} (hq : 0 < q)
    {sample : LweSample n q} {s : Fin n → ℤ} {e : ℤ}
    (hsat : sample.Satisfies s e) :
    ∃! k : ℤ,
      centeredDot q sample.a s + e = sample.b.valMinAbs + k * (q : ℤ) ∧
      noModResidual q sample.a sample.b s = k * (q : ℤ) - e := by
  have hmod : ((centeredDot q sample.a s + e - sample.b.valMinAbs : ℤ) : ZMod q) = 0 := by
    rw [LweSample.satisfies_iff] at hsat
    rw [Int.cast_sub, Int.cast_add, intCast_centeredDot, ZMod.coe_valMinAbs, hsat]
    ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
  obtain ⟨k, hk⟩ := hmod
  refine ⟨k, ⟨?_, ?_⟩, ?_⟩
  · linarith
  · rw [noModResidual_eq_sub]
    linarith
  · rintro k' ⟨hk', _⟩
    have hq0 : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hq)
    have hdiff : (k' - k) * (q : ℤ) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h0 | hq'
    · linarith
    · exact absurd hq' hq0

/-- Exact `NoMod` characterization: whenever `|e| < q / 2` (`2 * |e| < q`), the `NoMod` test
`|a · s - b| < q / 2` holds if and only if zero modular wrap-around occurred, i.e.
`a · s + e = b` identically in centered integer coordinates (`main.tex:493`). -/
theorem isNoMod_iff_no_wraparound {n q : ℕ} {sample : LweSample n q}
    {s : Fin n → ℤ} {e : ℤ} (hsat : sample.Satisfies s e) (he : 2 * |e| < (q : ℤ)) :
    IsNoMod q sample.a sample.b s ↔
      centeredDot q sample.a s + e = sample.b.valMinAbs := by
  have hq : 0 < q := by
    have : (0 : ℤ) < (q : ℤ) := by linarith [abs_nonneg e]
    exact_mod_cast this
  obtain ⟨k, ⟨hwrap, hres⟩, _⟩ := exists_unique_wraparound_of_satisfies hq hsat
  rw [isNoMod_iff, hres]
  constructor
  · intro hlt
    have hkq : |k * (q : ℤ)| < (q : ℤ) := by
      have htri : |k * (q : ℤ)| ≤ |k * (q : ℤ) - e| + |e| := by
        simpa [sub_add_cancel] using abs_add_le (k * (q : ℤ) - e) e
      linarith
    rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr hq)] at hkq
    have hk_lt : |k| < 1 := by nlinarith
    have hk0 : k = 0 := by
      have : |k| = 0 := by linarith [abs_nonneg k]
      exact abs_eq_zero.mp this
    rw [hk0, zero_mul, add_zero] at hwrap
    exact hwrap
  · intro heq
    have hkq0 : k * (q : ℤ) = 0 := by linarith
    rw [hkq0, zero_sub, abs_neg]
    exact he

/-- When `|e| < q / 2` and `IsNoMod` holds, the non-modular residual equals `-e` and has magnitude
`|e|` (`main.tex:493`). -/
theorem noModResidual_eq_neg_error_of_isNoMod {n q : ℕ} {sample : LweSample n q}
    {s : Fin n → ℤ} {e : ℤ} (hsat : sample.Satisfies s e) (he : 2 * |e| < (q : ℤ))
    (hnm : IsNoMod q sample.a sample.b s) :
    noModResidual q sample.a sample.b s = -e ∧ |noModResidual q sample.a sample.b s| = |e| := by
  have hnow := (isNoMod_iff_no_wraparound hsat he).mp hnm
  have hres : noModResidual q sample.a sample.b s = -e := by
    rw [noModResidual_eq_sub]
    linarith
  exact ⟨hres, by rw [hres, abs_neg]⟩

/-- For odd modulus `q` and small error `2 * |e| < q`, `IsNoMod` holds if and only if the
unreduced integer sum `a · s + e` already lies inside the open centered interval `(-q/2, q/2)`
(`main.tex:492–493`). -/
theorem isNoMod_iff_centered_sum_lt_half {n q : ℕ} (hqodd : Odd q)
    {sample : LweSample n q} {s : Fin n → ℤ} {e : ℤ}
    (hsat : sample.Satisfies s e) (he : 2 * |e| < (q : ℤ)) :
    IsNoMod q sample.a sample.b s ↔
      2 * |centeredDot q sample.a s + e| < (q : ℤ) := by
  have : NeZero q := ⟨by rintro rfl; exact Nat.not_odd_zero hqodd⟩
  rw [isNoMod_iff_no_wraparound hsat he]
  constructor
  · intro hnow
    rw [hnow]
    have hmem := ZMod.valMinAbs_mem_Ioc sample.b
    have hne : sample.b.valMinAbs * 2 ≠ (q : ℤ) := by
      rcases hqodd with ⟨m, rfl⟩
      omega
    have hlt_hi : sample.b.valMinAbs * 2 < (q : ℤ) := lt_of_le_of_ne hmem.2 hne
    have hlt_lo : -(q : ℤ) < sample.b.valMinAbs * 2 := hmem.1
    have habs : 2 * |sample.b.valMinAbs| = |sample.b.valMinAbs * 2| := by
      rw [abs_mul, abs_two, mul_comm]
    rw [habs, abs_lt]
    exact ⟨hlt_lo, hlt_hi⟩
  · intro hsum
    have hcast : ((centeredDot q sample.a s + e : ℤ) : ZMod q) = sample.b := by
      rw [LweSample.satisfies_iff] at hsat
      push_cast
      rw [intCast_centeredDot, hsat]
    have hnatAbs : 2 * (centeredDot q sample.a s + e).natAbs < q := by
      have : (2 * (centeredDot q sample.a s + e).natAbs : ℤ) < (q : ℤ) := by
        simpa [Int.natCast_natAbs] using hsum
      exact_mod_cast this
    have hval := TauCeti.ZMod.valMinAbs_intCast_of_two_mul_natAbs_lt hnatAbs
    rw [hcast] at hval
    exact hval.symm

end Papers.arxiv_2306_11641
