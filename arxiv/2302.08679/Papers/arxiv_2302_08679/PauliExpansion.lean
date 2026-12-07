module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luogen Xu, James K. Freericks, "Efficient
   application of the factorized form of the unitary coupled-cluster ansatz for the variational
   quantum eigensolver algorithm by using linear combination of unitaries", arXiv:2302.08679,
   https://arxiv.org/abs/2302.08679, DOI: https://doi.org/10.3390/sym15071429. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08679.JordanWigner

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Rank-`n` Pauli Expansion and Verbatim Rank-2 Eq. (21) (Section 2.2)

This module proves the exact `2^(2n)`-term Jordan–Wigner Pauli expansion of arbitrary rank-`n`
factorized UCC operators and specializes it verbatim to Eq. (21) for rank-2
UCCD factors from Luogen Xu and James K. Freericks,
*Efficient application of the factorized form of the unitary coupled-cluster ansatz for the
variational quantum eigensolver algorithm by using linear combination of unitaries*
(`arXiv:2302.08679`, `main.tex`, lines 168–179, 238, 474–477).

## Main definitions

* `Papers.arxiv_2302_08679.boolWeight`: Hamming weight of a Boolean mask on `Fin m`.
* `Papers.arxiv_2302_08679.occOfActive`, `virOfActive`: occupied and virtual orbital tuples
  extracted from `2n` active orbitals.
* `Papers.arxiv_2302_08679.jwZStringMask`: intermediate Jordan–Wigner `Z`-string parity mask.
* `Papers.arxiv_2302_08679.rankNXYString`, `rankNIZString`, `rankNXYSign`, `rankNIZSign`:
  exact Pauli strings and signs of the `2^(2n-1)` `XY` terms and `2^(2n-1)` `IZ` terms.
* `Papers.arxiv_2302_08679.doubleFourSite`: explicit 4-active-orbital Pauli string constructor
  matching Eq. (21) (`main.tex:172–176`).

## Main results

* `Papers.arxiv_2302_08679.jwRankN_generator_eq_sum`: exact `2^(2n-1)`-term `XY` Pauli sum for
  `A - A†` at arbitrary rank `n ≥ 1`.
* `Papers.arxiv_2302_08679.jwRankN_projector_eq_sum`: exact `2^(2n-1)`-term `IZ` Pauli sum for
  the rank-`n` projector `P`.
* `Papers.arxiv_2302_08679.jwRankN_uccFactor_eq_sum`: exact `2^(2n)`-term Pauli expansion of
  `exp(θ (A - A†))` for arbitrary rank `n ≥ 1`.
* `Papers.arxiv_2302_08679.jwUCCD_eq_eq17`: verbatim 16-term rank-2 UCCD expansion
  (Eq. (21), `main.tex:169–177`).
-/

public section

namespace Papers.arxiv_2302_08679

open Matrix
open Cslib.Quantum (pauliY)
open PaperLib.QuantumInformation
  (piKronecker piKronecker_apply piKronecker_one piKronecker_mul)

/-- Hamming weight of a Boolean string on `Fin m`. -/
def boolWeight {m : ℕ} (b : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ b i = true).card

/-- Card formula for `boolWeight`. -/
theorem boolWeight_eq {m : ℕ} (b : Fin m → Bool) :
    boolWeight b = (Finset.univ.filter fun i : Fin m ↦ b i = true).card := by rfl

/-- Occupied orbital tuple `(active 0, …, active (n-1))` extracted from `2n` active orbitals. -/
def occOfActive {N n : ℕ} (active : Fin (2 * n) → Fin N) : Fin n → Fin N :=
  fun r ↦ active ⟨r.val, by omega⟩

/-- Virtual orbital tuple `(active (2n-1), …, active n)` in descending order, matching
`a_i† a_j† a_k a_l` for `l < k < j < i` (`main.tex:169`). -/
def virOfActive {N n : ℕ} (active : Fin (2 * n) → Fin N) : Fin n → Fin N :=
  fun r ↦ active ⟨2 * n - 1 - r.val, by omega⟩

/-- `occOfActive` is injective whenever `active` is strictly monotone. -/
theorem occOfActive_injective {N n : ℕ} {active : Fin (2 * n) → Fin N}
    (hact : StrictMono active) : Function.Injective (occOfActive active) := fun a b h =>
  Fin.ext (by have := hact.injective h; simpa [Fin.ext_iff] using this)

/-- `virOfActive` is injective whenever `active` is strictly monotone. -/
theorem virOfActive_injective {N n : ℕ} {active : Fin (2 * n) → Fin N}
    (hact : StrictMono active) : Function.Injective (virOfActive active) := fun a b h =>
  Fin.ext (by have := hact.injective h; simp [Fin.ext_iff] at this; omega)

/-- Occupied and virtual tuples extracted from strictly monotone `active` are disjoint. -/
theorem occOfActive_ne_virOfActive {N n : ℕ} {active : Fin (2 * n) → Fin N}
    (hact : StrictMono active) (p q : Fin n) :
    occOfActive active p ≠ virOfActive active q := fun h => by
  have := hact.injective h; simp [Fin.ext_iff] at this; omega

/-- Parity of the number of active orbitals strictly below site `m` (the Jordan–Wigner `Z`-string
mask on inactive orbitals). -/
def jwZStringMask {N n : ℕ} (active : Fin (2 * n) → Fin N) (m : Fin N) : Bool :=
  decide (Odd (Finset.univ.filter fun t : Fin (2 * n) ↦ active t < m).card)

/-- Evaluation of `jwZStringMask` as a parity decision. -/
theorem jwZStringMask_eq_decide {N n : ℕ} (active : Fin (2 * n) → Fin N) (m : Fin N) :
    jwZStringMask active m =
      decide (Odd (Finset.univ.filter fun t : Fin (2 * n) ↦ active t < m).card) := by rfl

/-- Multi-qubit `XY` Pauli string associated with active orbitals `active` and `Y`-mask `yBits`,
including the intermediate Jordan–Wigner `Z`-strings on inactive sites. -/
noncomputable def rankNXYString {N n : ℕ} (active : Fin (2 * n) → Fin N)
    (yBits : Fin (2 * n) → Bool) : Fin N → PauliLetter :=
  fun m ↦
    if h : ∃ t : Fin (2 * n), active t = m then
      if yBits h.choose then PauliLetter.Y else PauliLetter.X
    else if jwZStringMask active m then PauliLetter.Z else PauliLetter.I

/-- Multi-qubit `IZ` Pauli string associated with active orbitals `active` and `Z`-mask `zBits`. -/
noncomputable def rankNIZString {N n : ℕ} (active : Fin (2 * n) → Fin N)
    (zBits : Fin (2 * n) → Bool) : Fin N → PauliLetter :=
  fun m ↦
    if h : ∃ t : Fin (2 * n), active t = m then
      if zBits h.choose then PauliLetter.Z else PauliLetter.I
    else PauliLetter.I

/-- Exact sign `(-1)^(n(n-1)/2) * (-1)^((|y| - 1)/2 + |y_vir|)` of each `XY` Pauli string in
`A - A†`. -/
def rankNXYSign {n : ℕ} (yBits : Fin (2 * n) → Bool) : ℂ :=
  ((-1 : ℂ) ^ (n * (n - 1) / 2)) *
    ((-1 : ℂ) ^ ((boolWeight yBits - 1) / 2 +
      boolWeight (fun r : Fin n ↦ yBits ⟨n + r.val, by omega⟩)))

/-- Exact sign `(-1)^(|z_occ|)` of each `IZ` Pauli string in the rank-`n` projector `P`. -/
def rankNIZSign {n : ℕ} (zBits : Fin (2 * n) → Bool) : ℂ :=
  (-1 : ℂ) ^ boolWeight (fun r : Fin n ↦ zBits ⟨r.val, by omega⟩)

/-- Explicit 4-active-orbital Pauli string with optional Jordan–Wigner `Z`-strings on
`{m | l < m < k ∨ j < m < i}`, matching Eq. (21) (`main.tex:172–176`). -/
def doubleFourSite {N : ℕ} (l k j i : Fin N) (pl pk pj pi : PauliLetter)
    (withZ : Bool) : Fin N → PauliLetter :=
  fun m ↦
    if m = l then pl
    else if m = k then pk
    else if m = j then pj
    else if m = i then pi
    else if withZ && ((l < m && m < k) || (j < m && m < i)) then PauliLetter.Z
    else PauliLetter.I

/-- Evaluation of `rankNXYString` at an active orbital `active t`. -/
theorem rankNXYString_apply_active {N n : ℕ} {active : Fin (2 * n) → Fin N}
    (hact : StrictMono active) (yBits : Fin (2 * n) → Bool) (t : Fin (2 * n)) :
    rankNXYString active yBits (active t) = if yBits t then PauliLetter.Y else PauliLetter.X := by
  classical
  have hex : ∃ t' : Fin (2 * n), active t' = active t := ⟨t, rfl⟩
  have hch : hex.choose = t := hact.injective hex.choose_spec
  simp only [rankNXYString, dite_eq_left hex, hch]

/-- Evaluation of `rankNXYString` at an inactive orbital `m`. -/
theorem rankNXYString_apply_inactive {N n : ℕ} {active : Fin (2 * n) → Fin N}
    (yBits : Fin (2 * n) → Bool) {m : Fin N} (hm : ∀ t : Fin (2 * n), active t ≠ m) :
    rankNXYString active yBits m =
      if jwZStringMask active m then PauliLetter.Z else PauliLetter.I := by
  classical
  have hnot : ¬∃ t : Fin (2 * n), active t = m := by rintro ⟨t, ht⟩; exact hm t ht
  simp only [rankNXYString, dite_eq_right hnot]

/-- Evaluation of `rankNIZString` at an active orbital `active t`. -/
theorem rankNIZString_apply_active {N n : ℕ} {active : Fin (2 * n) → Fin N}
    (hact : StrictMono active) (zBits : Fin (2 * n) → Bool) (t : Fin (2 * n)) :
    rankNIZString active zBits (active t) = if zBits t then PauliLetter.Z else PauliLetter.I := by
  classical
  have hex : ∃ t' : Fin (2 * n), active t' = active t := ⟨t, rfl⟩
  have hch : hex.choose = t := hact.injective hex.choose_spec
  simp only [rankNIZString, dite_eq_left hex, hch]

/-- Evaluation of `rankNIZString` at an inactive orbital `m`. -/
theorem rankNIZString_apply_inactive {N n : ℕ} {active : Fin (2 * n) → Fin N}
    (zBits : Fin (2 * n) → Bool) {m : Fin N} (hm : ∀ t : Fin (2 * n), active t ≠ m) :
    rankNIZString active zBits m = PauliLetter.I := by
  classical
  have hnot : ¬∃ t : Fin (2 * n), active t = m := by rintro ⟨t, ht⟩; exact hm t ht
  simp only [rankNIZString, dite_eq_right hnot]

/-- Formula for `rankNXYSign` as a power of `-1`. -/
theorem rankNXYSign_eq_pow {n : ℕ} (yBits : Fin (2 * n) → Bool) :
    rankNXYSign yBits = ((-1 : ℂ) ^ (n * (n - 1) / 2)) *
      ((-1 : ℂ) ^ ((boolWeight yBits - 1) / 2 +
        boolWeight (fun r : Fin n ↦ yBits ⟨n + r.val, by omega⟩))) := by rfl

/-- `rankNXYSign` has unit modulus (`s * star s = 1`). -/
theorem rankNXYSign_mul_star {n : ℕ} (yBits : Fin (2 * n) → Bool) :
    rankNXYSign yBits * star (rankNXYSign yBits) = 1 := by
  have hsq : ∀ k : ℕ, ((-1 : ℂ) ^ k) * star ((-1 : ℂ) ^ k) = 1 := fun k => by
    rw [star_pow, star_neg, star_one, ← mul_pow]; simp
  rw [rankNXYSign_eq_pow, star_mul']
  calc _ = ((-1 : ℂ) ^ (n * (n - 1) / 2) * star ((-1 : ℂ) ^ (n * (n - 1) / 2))) *
        ((-1 : ℂ) ^ ((boolWeight yBits - 1) / 2 +
          boolWeight (fun r : Fin n ↦ yBits ⟨n + r.val, by omega⟩)) *
         star ((-1 : ℂ) ^ ((boolWeight yBits - 1) / 2 +
          boolWeight (fun r : Fin n ↦ yBits ⟨n + r.val, by omega⟩)))) := by ring
    _ = 1 * 1 := by rw [hsq, hsq]
    _ = 1 := one_mul 1

/-- Formula for `rankNIZSign` as a power of `-1`. -/
theorem rankNIZSign_eq_pow {n : ℕ} (zBits : Fin (2 * n) → Bool) :
    rankNIZSign zBits = (-1 : ℂ) ^ boolWeight (fun r : Fin n ↦ zBits ⟨r.val, by omega⟩) := by rfl

/-- `rankNIZSign` has unit modulus (`s * star s = 1`). -/
theorem rankNIZSign_mul_star {n : ℕ} (zBits : Fin (2 * n) → Bool) :
    rankNIZSign zBits * star (rankNIZSign zBits) = 1 := by
  rw [rankNIZSign_eq_pow, star_pow, star_neg, star_one, ← mul_pow]; simp

/-- `rankNIZSign` on the all-false mask equals `1`. -/
theorem rankNIZSign_zero {n : ℕ} :
    rankNIZSign (n := n) (fun _ ↦ false) = 1 := by
  simp [rankNIZSign_eq_pow, boolWeight_eq]

/-- Sitewise evaluation of `doubleFourSite`. -/
theorem doubleFourSite_apply {N : ℕ} (l k j i : Fin N) (pl pk pj pi : PauliLetter)
    (withZ : Bool) (m : Fin N) :
    doubleFourSite l k j i pl pk pj pi withZ m =
      if m = l then pl
      else if m = k then pk
      else if m = j then pj
      else if m = i then pi
      else if withZ && ((l < m && m < k) || (j < m && m < i)) then PauliLetter.Z
      else PauliLetter.I := by rfl

private theorem sum_range_lt_eq (n : ℕ) :
    (∑ r : Fin n, r.val) = n * (n - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k)]
  exact Finset.sum_range_id n

private theorem pauliZ_pow (k : ℕ) :
    Cslib.Quantum.pauliZ ^ k = if Odd k then Cslib.Quantum.pauliZ else 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    by_cases hk : Odd k
    · have hne : ¬Odd (k + 1) := by
        rw [Nat.odd_add_one]; exact not_not.mpr hk
      rw [ite_eq_left hk, ite_eq_right hne, Cslib.Quantum.pauliZ_mul_self]
    · have hodd : Odd (k + 1) := by rwa [Nat.odd_add_one]
      rw [ite_eq_right hk, ite_eq_left hodd, one_mul]

private theorem pauliLower_mul_pauliZ_pow (k : ℕ) :
    pauliLower * Cslib.Quantum.pauliZ ^ k = ((-1 : ℂ) ^ k) • pauliLower := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, pauliLower_mul_Z, smul_neg, pow_succ,
      mul_neg, mul_one, neg_smul]

private theorem pauliRaise_mul_pauliZ_pow (k : ℕ) :
    pauliRaise * Cslib.Quantum.pauliZ ^ k = pauliRaise := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, pauliRaise_mul_Z]

private theorem jwExcitation_eq_piKronecker {N n : ℕ} (active : Fin (2 * n) → Fin N)
    (hact : StrictMono active) :
    (jwCAR N).excitationOp (occOfActive active) (virOfActive active) =
      ((-1 : ℂ) ^ (n * (n - 1) / 2) * ((2 : ℂ) ^ (2 * n))⁻¹) •
        piKronecker (fun m ↦
          if h : ∃ t : Fin (2 * n), active t = m then
            if h.choose.val < n then
              Cslib.Quantum.pauliX + Complex.I • pauliY
            else Cslib.Quantum.pauliX - Complex.I • pauliY
          else if jwZStringMask active m then Cslib.Quantum.pauliZ else 1) := by
  classical
  let siteFactor (t : Fin (2 * n)) (m : Fin N) : Matrix Bool Bool ℂ :=
    if m = active t then (if t.val < n then pauliLower else pauliRaise)
    else if active t < m then Cslib.Quantum.pauliZ else 1
  let descList : List (Fin (2 * n)) :=
    List.ofFn (fun i : Fin (2 * n) ↦ (⟨2 * n - 1 - i.val, by omega⟩ : Fin (2 * n)))
  have hprod_eq : (jwCAR N).excitationOp (occOfActive active) (virOfActive active) =
      (descList.map fun t ↦ piKronecker (siteFactor t)).prod := by
    have hcr : (jwCAR N).createProd (List.ofFn (virOfActive active)) =
        ((List.ofFn (fun r : Fin n ↦ (⟨2 * n - 1 - r.val, by omega⟩ : Fin (2 * n)))).map
          fun t ↦ piKronecker (siteFactor t)).prod := by
      rw [(jwCAR N).createProd_eq_list_prod, List.map_ofFn, List.map_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi _
        simp only [List.getElem_ofFn, Function.comp_apply, jwCAR_create, jwCreate_eq_piKronecker]
        congr 1; funext m
        have hlti : i < n := by simp only [List.length_ofFn] at hi; exact hi
        have hnotlt : ¬(2 * n - 1 - i < n) := by omega
        simp only [siteFactor, virOfActive, hnotlt, ↓reduceIte]
        by_cases hm : m = active ⟨2 * n - 1 - i, by omega⟩
        · simp [hm]
        · by_cases hlt' : active ⟨2 * n - 1 - i, by omega⟩ < m <;> simp [hm, hlt']
    have hann : (jwCAR N).annihilateProd (List.ofFn (occOfActive active)) =
        ((List.ofFn (fun r : Fin n ↦ (⟨n - 1 - r.val, by omega⟩ : Fin (2 * n)))).map
          fun t ↦ piKronecker (siteFactor t)).prod := by
      rw [(jwCAR N).annihilateProd_eq_list_prod, List.map_reverse, List.map_ofFn, List.map_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi _
        rw [List.getElem_reverse]
        simp only [List.length_ofFn, List.getElem_ofFn, Function.comp_apply, jwCAR_annihilate,
          jwAnnihilate_eq_piKronecker]
        congr 1; funext m
        have hlti : i < n := by simp only [List.length_reverse, List.length_ofFn] at hi; exact hi
        have hlt : n - 1 - i < n := by omega
        simp only [siteFactor, occOfActive, hlt, ↓reduceIte]
        by_cases hm : m = active ⟨n - 1 - i, by omega⟩
        · simp [hm]
        · by_cases hlt' : active ⟨n - 1 - i, by omega⟩ < m <;> simp [hm, hlt']
    have hsplit : descList =
        List.ofFn (fun r : Fin n ↦ (⟨2 * n - 1 - r.val, by omega⟩ : Fin (2 * n))) ++
        List.ofFn (fun r : Fin n ↦ (⟨n - 1 - r.val, by omega⟩ : Fin (2 * n))) := by
      apply List.ext_getElem
      · simp [descList]; omega
      · intro i hi1 _
        by_cases hlt : i < n
        · rw [List.getElem_append_left (by simp [hlt])]
          simp [descList]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [descList, List.getElem_ofFn, List.length_ofFn, Fin.mk.injEq]
          omega
    rw [(jwCAR N).excitationOp_eq, hcr, hann, hsplit, List.map_append, List.prod_append]
  have hmap_comp : (descList.map fun t ↦ piKronecker (siteFactor t)) =
      (descList.map siteFactor).map piKronecker := by
    rw [List.map_map]; rfl
  rw [hprod_eq, hmap_comp, list_prod_piKronecker]
  have hsite_eval : ∀ (m : Fin N),
      ((descList.map siteFactor).map fun M ↦ M m).prod =
        if h : ∃ t : Fin (2 * n), active t = m then
          if h.choose.val < n then ((-1 : ℂ) ^ h.choose.val * (2 : ℂ)⁻¹) •
              (Cslib.Quantum.pauliX + Complex.I • pauliY)
          else (2 : ℂ)⁻¹ • (Cslib.Quantum.pauliX - Complex.I • pauliY)
        else if jwZStringMask active m then Cslib.Quantum.pauliZ else 1 := by
    intro m
    rw [List.map_map]
    have htail : ∀ (k : ℕ) (hk : k ≤ 2 * n),
        (∀ t : Fin (2 * n), t.val < k → active t ≠ m) →
        ((List.ofFn fun i : Fin k ↦ siteFactor ⟨k - 1 - i.val, by omega⟩ m).prod) =
          Cslib.Quantum.pauliZ ^ (Finset.univ.filter fun t : Fin (2 * n) ↦
            t.val < k ∧ active t < m).card := by
      intro k hk hne
      induction k with
      | zero => simp
      | succ k ih =>
        have hlist : List.ofFn (fun i : Fin (k + 1) ↦ siteFactor ⟨k + 1 - 1 - i.val, by omega⟩ m) =
            siteFactor ⟨k, by omega⟩ m ::
              List.ofFn (fun i : Fin k ↦ siteFactor ⟨k - 1 - i.val, by omega⟩ m) := by
          rw [List.ofFn_succ]
          congr 1; congr 1; funext i
          exact congrArg (fun idx => siteFactor idx m) (Fin.ext (by simp; omega))
        rw [hlist, List.prod_cons, ih (by omega) (fun t ht => hne t (by omega))]
        have hnek : active ⟨k, by omega⟩ ≠ m := hne ⟨k, by omega⟩ (by simp)
        have hcard : (Finset.univ.filter fun t : Fin (2 * n) ↦
            t.val < k + 1 ∧ active t < m).card =
            (if active ⟨k, by omega⟩ < m then 1 else 0) +
              (Finset.univ.filter fun t : Fin (2 * n) ↦ t.val < k ∧ active t < m).card := by
          let S₁ := Finset.univ.filter fun t : Fin (2 * n) ↦ t.val < k ∧ active t < m
          let S₂ := Finset.univ.filter fun t : Fin (2 * n) ↦ t.val < k + 1 ∧ active t < m
          by_cases hlt : active ⟨k, by omega⟩ < m
          · rw [ite_eq_left hlt]
            have heq : S₂ = insert ⟨k, by omega⟩ S₁ := by
              ext t; simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert]
              constructor
              · intro ⟨ht, hm⟩
                by_cases htk : t.val = k
                · left; exact Fin.ext htk
                · right; exact ⟨by omega, hm⟩
              · rintro (rfl | ⟨ht, hm⟩)
                · exact ⟨by simp, hlt⟩
                · exact ⟨by omega, hm⟩
            have hnotmem : (⟨k, by omega⟩ : Fin (2 * n)) ∉ S₁ := by simp [S₁]
            change S₂.card = 1 + S₁.card
            rw [heq, Finset.card_insert_of_notMem hnotmem]; omega
          · rw [ite_eq_right hlt, zero_add]
            congr 1; ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro ⟨ht, hm⟩
              refine ⟨?_, hm⟩
              by_contra hge
              have htk : t = ⟨k, by omega⟩ := Fin.ext (by simp; omega)
              rw [htk] at hm; exact hlt hm
            · intro ⟨ht, hm⟩; exact ⟨by omega, hm⟩
        rw [hcard]
        by_cases hlt : active ⟨k, by omega⟩ < m
        · simp [siteFactor, hnek.symm, hlt, pow_add]
        · simp [siteFactor, hnek.symm, hlt]
    by_cases hex : ∃ t : Fin (2 * n), active t = m
    · rw [dite_eq_left hex]
      set t₀ := hex.choose
      have ht₀ : active t₀ = m := hex.choose_spec
      let leftL : List (Fin (2 * n)) :=
        List.ofFn fun i : Fin (2 * n - 1 - t₀.val) ↦ ⟨2 * n - 1 - i.val, by omega⟩
      let rightL : List (Fin (2 * n)) :=
        List.ofFn fun i : Fin t₀.val ↦ ⟨t₀.val - 1 - i.val, by omega⟩
      have hdesc_split : descList = leftL ++ t₀ :: rightL := by
        apply List.ext_getElem
        · simp [descList, leftL, rightL]; omega
        · intro i hi1 _
          by_cases h1 : i < 2 * n - 1 - t₀.val
          · rw [List.getElem_append_left (by simp [leftL, h1])]
            simp [descList, leftL]
          · rw [List.getElem_append_right (by simp [leftL]; omega)]
            by_cases h2 : i = 2 * n - 1 - t₀.val
            · subst h2; simp [descList, leftL, Fin.ext_iff]; omega
            · rw [List.getElem_cons]
              simp only [rightL, descList, leftL, List.length_ofFn, List.getElem_ofFn]
              have hpos : ¬(i - (2 * n - 1 - t₀.val) = 0) := by omega
              rw [dite_eq_right hpos]
              exact Fin.ext (by simp; omega)
      rw [hdesc_split, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
      have hleft_one : (leftL.map ((fun M ↦ M m) ∘ siteFactor)).prod = 1 := by
        refine List.prod_eq_one fun x hx => ?_
        rw [List.mem_map] at hx
        obtain ⟨t, ht, rfl⟩ := hx
        rw [List.mem_ofFn] at ht
        obtain ⟨i, rfl⟩ := ht
        have hgt : t₀ < ⟨2 * n - 1 - i.val, by omega⟩ := by
          simp only [Fin.lt_def]; omega
        have hactgt : m < active ⟨2 * n - 1 - i.val, by omega⟩ :=
          calc m = active t₀ := ht₀.symm
            _ < active ⟨2 * n - 1 - i.val, by omega⟩ := hact hgt
        simp [Function.comp_apply, siteFactor, ne_of_lt hactgt, not_lt.mpr (le_of_lt hactgt)]
      have hright_pow :
          (rightL.map ((fun M ↦ M m) ∘ siteFactor)).prod = Cslib.Quantum.pauliZ ^ t₀.val := by
        have hrmap : rightL.map ((fun M ↦ M m) ∘ siteFactor) =
            List.ofFn (fun i : Fin t₀.val ↦ siteFactor ⟨t₀.val - 1 - i.val, by omega⟩ m) := by
          simp [rightL, List.map_ofFn, Function.comp_def]
        rw [hrmap, htail t₀.val (le_of_lt t₀.isLt) (fun t ht =>
          ne_of_lt (calc active t < active t₀ := hact (Fin.lt_def.mpr ht)
            _ = m := ht₀))]
        congr 1
        have hfilt : (Finset.univ.filter fun t : Fin (2 * n) ↦ t.val < t₀.val ∧ active t < m) =
            Finset.univ.filter fun t : Fin (2 * n) ↦ t.val < t₀.val := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
          intro ht
          exact calc active t < active t₀ := hact (Fin.lt_def.mpr ht)
            _ = m := ht₀
        rw [hfilt]
        have : (Finset.univ.filter fun t : Fin (2 * n) ↦ t.val < t₀.val) =
            Finset.univ.map ⟨fun i : Fin t₀.val ↦ ⟨i.val, by omega⟩,
              fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro ht; exact ⟨⟨t.val, ht⟩, Fin.ext rfl⟩
          · rintro ⟨i, rfl⟩; exact i.isLt
        rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      rw [hleft_one, one_mul, hright_pow]
      simp only [Function.comp_apply, siteFactor, ht₀, ↓reduceIte]
      by_cases hlt : t₀.val < n
      · rw [ite_eq_left hlt, ite_eq_left hlt, pauliLower_mul_pauliZ_pow, pauliLower_eq, smul_smul]
        congr 1; ring
      · rw [ite_eq_right hlt, ite_eq_right hlt, pauliRaise_mul_pauliZ_pow, pauliRaise_eq]
        congr 1; ring
    · rw [dite_eq_right hex]
      have hrmap : descList.map ((fun M ↦ M m) ∘ siteFactor) =
          List.ofFn (fun i : Fin (2 * n) ↦ siteFactor ⟨2 * n - 1 - i.val, by omega⟩ m) := by
        simp [descList, List.map_ofFn, Function.comp_def]
      rw [hrmap, htail (2 * n) le_rfl (fun t _ ht => hex ⟨t, ht⟩)]
      have hfilt : (Finset.univ.filter fun t : Fin (2 * n) ↦ t.val < 2 * n ∧ active t < m) =
          Finset.univ.filter fun t : Fin (2 * n) ↦ active t < m := by
        ext t; simp
      rw [hfilt, pauliZ_pow]
      simp [jwZStringMask]
  ext y x
  simp only [piKronecker_apply, Matrix.smul_apply, smul_eq_mul, hsite_eval]
  let S : Finset (Fin N) := Finset.univ.image active
  rw [← Finset.prod_mul_prod_compl S, ← Finset.prod_mul_prod_compl S, ← mul_assoc]
  congr 1
  · rw [Finset.prod_image (fun a _ b _ hab => hact.injective hab),
      Finset.prod_image (fun a _ b _ hab => hact.injective hab)]
    have hpoint : ∀ t : Fin (2 * n),
        (if h : ∃ t' : Fin (2 * n), active t' = active t then
          if h.choose.val < n then
            ((-1 : ℂ) ^ h.choose.val * (2 : ℂ)⁻¹) • (Cslib.Quantum.pauliX + Complex.I • pauliY)
          else (2 : ℂ)⁻¹ • (Cslib.Quantum.pauliX - Complex.I • pauliY)
        else if jwZStringMask active (active t) then Cslib.Quantum.pauliZ else 1)
          (y (active t)) (x (active t)) =
        ((if t.val < n then (-1 : ℂ) ^ t.val else 1) * (2 : ℂ)⁻¹) *
        ((if h : ∃ t' : Fin (2 * n), active t' = active t then
          if h.choose.val < n then Cslib.Quantum.pauliX + Complex.I • pauliY
          else Cslib.Quantum.pauliX - Complex.I • pauliY
        else if jwZStringMask active (active t) then Cslib.Quantum.pauliZ else 1)
          (y (active t)) (x (active t))) := by
      intro t
      have hex : ∃ t' : Fin (2 * n), active t' = active t := ⟨t, rfl⟩
      rw [dite_eq_left hex, dite_eq_left hex, hact.injective hex.choose_spec]
      by_cases hlt : t.val < n <;> simp [hlt]
    rw [Finset.prod_congr rfl fun t _ => hpoint t, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
    congr 1
    have hsign : (∏ t : Fin (2 * n), if t.val < n then (-1 : ℂ) ^ t.val else 1) =
        ∏ r : Fin n, (-1 : ℂ) ^ r.val := by
      rw [← Finset.prod_filter]
      refine Finset.prod_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_ ?_
      · intro t _; exact Finset.mem_univ _
      · intro t₁ _ t₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
      · intro r _
        exact ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩
      · intro t _; rfl
    rw [hsign, Finset.prod_pow_eq_pow_sum, sum_range_lt_eq]
  · refine Finset.prod_congr rfl fun m hm => ?_
    have hnot : ¬∃ t : Fin (2 * n), active t = m := by
      rintro ⟨t, rfl⟩
      exact Finset.mem_compl.mp hm (Finset.mem_image_of_mem active (Finset.mem_univ t))
    rw [dite_eq_right hnot, dite_eq_right hnot]

private theorem complex_I_pow_odd {k : ℕ} (hk : Odd k) :
    Complex.I ^ k = Complex.I * (-1 : ℂ) ^ ((k - 1) / 2) := by
  obtain ⟨m, rfl⟩ := hk
  have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hdiv, pow_succ, pow_mul, Complex.I_sq, mul_comm]

private theorem complex_I_pow_even {k : ℕ} (hk : Even k) :
    Complex.I ^ k = (-1 : ℂ) ^ (k / 2) := by
  obtain ⟨m, rfl⟩ := hk
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv, ← two_mul, pow_mul, Complex.I_sq]

/-- **Exact general rank-`n` Jordan–Wigner expansion of `A - A†`** (`main.tex:172–174, 238, 474`):
for any strictly increasing active orbitals `active : Fin (2 * n) → Fin N`,
`A - A† = (i / 2^(2n-1)) • ∑_{|y| odd} rankNXYSign y • pauliStringMat (rankNXYString active y)`. -/
theorem jwRankN_generator_eq_sum {N n : ℕ} (hn : 1 ≤ n) (active : Fin (2 * n) → Fin N)
    (hact : StrictMono active) :
    (jwCAR N).uccGenerator (occOfActive active) (virOfActive active) =
      (Complex.I * ((2 : ℂ) ^ (2 * n - 1))⁻¹) •
        ∑ yBits ∈ Finset.univ.filter (fun b : Fin (2 * n) → Bool ↦ Odd (boolWeight b)),
          rankNXYSign yBits • pauliStringMat (rankNXYString active yBits) := by
  classical
  have hE := jwExcitation_eq_piKronecker active hact
  have hexpand : piKronecker (fun m ↦
      if h : ∃ t : Fin (2 * n), active t = m then
        if h.choose.val < n then Cslib.Quantum.pauliX + Complex.I • pauliY
        else Cslib.Quantum.pauliX - Complex.I • pauliY
      else if jwZStringMask active m then Cslib.Quantum.pauliZ else 1) =
      ∑ yBits : Fin (2 * n) → Bool,
        (Complex.I ^ boolWeight yBits *
          (-1 : ℂ) ^ boolWeight (fun r : Fin n ↦ yBits ⟨n + r.val, by omega⟩)) •
        pauliStringMat (rankNXYString active yBits) := by
    let A : Fin (2 * n) → Matrix Bool Bool ℂ := fun _ ↦ Cslib.Quantum.pauliX
    let B : Fin (2 * n) → Matrix Bool Bool ℂ := fun t ↦
      (if t.val < n then Complex.I else -Complex.I) • pauliY
    let bg : Fin N → Matrix Bool Bool ℂ := fun m ↦
      if jwZStringMask active m then Cslib.Quantum.pauliZ else 1
    have hfn : (fun m ↦
        if h : ∃ t : Fin (2 * n), active t = m then
          if h.choose.val < n then Cslib.Quantum.pauliX + Complex.I • pauliY
          else Cslib.Quantum.pauliX - Complex.I • pauliY
        else if jwZStringMask active m then Cslib.Quantum.pauliZ else 1) =
        (fun m ↦
          if h : ∃ t : Fin (2 * n), active t = m then A h.choose + B h.choose else bg m) := by
      funext m
      by_cases hex : ∃ t : Fin (2 * n), active t = m
      · rw [dite_eq_left hex, dite_eq_left hex]
        by_cases hlt : hex.choose.val < n
        · simp [A, B, hlt]
        · simp [A, B, hlt, sub_eq_add_neg]
      · rw [dite_eq_right hex, dite_eq_right hex]
    rw [hfn, piKronecker_split_active active hact.injective A B bg]
    refine Finset.sum_congr rfl fun yBits _ => ?_
    ext y x
    simp only [piKronecker_apply, Matrix.smul_apply, smul_eq_mul, pauliStringMat_eq_piKronecker,
      rankNXYString]
    let S : Finset (Fin N) := Finset.univ.image active
    rw [← Finset.prod_mul_prod_compl S, ← Finset.prod_mul_prod_compl S, ← mul_assoc]
    congr 1
    · rw [Finset.prod_image (fun a _ b _ hab => hact.injective hab),
        Finset.prod_image (fun a _ b _ hab => hact.injective hab)]
      have hterm : ∀ t : Fin (2 * n),
          (if h : ∃ t' : Fin (2 * n), active t' = active t then
            if yBits h.choose then B h.choose else A h.choose
          else bg (active t)) (y (active t)) (x (active t)) =
          (if yBits t then (if t.val < n then Complex.I else -Complex.I) else 1) *
          pauliLetterMat (if h : ∃ t' : Fin (2 * n), active t' = active t then
            if yBits h.choose then PauliLetter.Y else PauliLetter.X
          else if jwZStringMask active (active t) then PauliLetter.Z else PauliLetter.I)
            (y (active t)) (x (active t)) := by
        intro t
        have hex : ∃ t' : Fin (2 * n), active t' = active t := ⟨t, rfl⟩
        rw [dite_eq_left hex, dite_eq_left hex, hact.injective hex.choose_spec]
        cases hy : yBits t
        · simp [A]
        · by_cases hlt : t.val < n <;> simp [B, hlt, -Cslib.Quantum.pauliY_apply]
      rw [Finset.prod_congr rfl fun t _ => hterm t, Finset.prod_mul_distrib]
      congr 1
      have hprodI : (∏ t : Fin (2 * n),
          if yBits t then (if t.val < n then Complex.I else -Complex.I) else 1) =
          (∏ t : Fin (2 * n), if yBits t then Complex.I else 1) *
          (∏ t : Fin (2 * n), if yBits t then (if t.val < n then (1 : ℂ) else -1) else 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ => ?_
        cases yBits t <;> by_cases hlt : t.val < n <;> simp [hlt]
      rw [hprodI]
      congr 1
      · rw [← Finset.prod_filter, Finset.prod_const]; rfl
      · have hvir : (∏ t : Fin (2 * n),
            if yBits t then (if t.val < n then (1 : ℂ) else -1) else 1) =
            ∏ r : Fin n, if yBits ⟨n + r.val, by omega⟩ then (-1 : ℂ) else 1 := by
          have hrew : (∏ t : Fin (2 * n),
              if yBits t then (if t.val < n then (1 : ℂ) else -1) else 1) =
              ∏ t : Fin (2 * n),
                if ¬t.val < n then (if yBits t then (-1 : ℂ) else 1) else 1 := by
            refine Finset.prod_congr rfl fun t _ => ?_
            cases yBits t <;> by_cases hlt : t.val < n <;> simp [hlt]
          rw [hrew, ← Finset.prod_filter]
          refine Finset.prod_bij (fun t _ => ⟨t.val - n, by omega⟩) ?_ ?_ ?_ ?_
          · intro t _; exact Finset.mem_univ _
          · intro t₁ ht₁ t₂ ht₂ h
            have h1 := (Finset.mem_filter.mp ht₁).2
            have h2 := (Finset.mem_filter.mp ht₂).2
            have hv : t₁.val - n = t₂.val - n := by simpa [Fin.ext_iff] using h
            exact Fin.ext (by omega)
          · intro r _
            exact ⟨⟨n + r.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Fin.ext (by simp)⟩
          · intro t ht
            have hge : ¬t.val < n := (Finset.mem_filter.mp ht).2
            have hidx : (⟨n + (t.val - n), by omega⟩ : Fin (2 * n)) = t :=
              Fin.ext (by simp; omega)
            rw [hidx]
        rw [hvir, ← Finset.prod_filter, Finset.prod_const]; rfl
    · refine Finset.prod_congr rfl fun m hm => ?_
      have hnot : ¬∃ t : Fin (2 * n), active t = m := by
        rintro ⟨t, rfl⟩
        exact Finset.mem_compl.mp hm (Finset.mem_image_of_mem active (Finset.mem_univ t))
      rw [dite_eq_right hnot, dite_eq_right hnot]
      by_cases hmask : jwZStringMask active m <;> simp [bg, hmask]
  rw [(jwCAR N).uccGenerator_eq, star_eq_conjTranspose, hE, hexpand,
    conjTranspose_smul, conjTranspose_sum]
  have hstar_term : ∀ yBits : Fin (2 * n) → Bool,
      ((Complex.I ^ boolWeight yBits *
        (-1 : ℂ) ^ boolWeight (fun r : Fin n ↦ yBits ⟨n + r.val, by omega⟩)) •
        pauliStringMat (rankNXYString active yBits))ᴴ =
      (star (Complex.I ^ boolWeight yBits) *
        (-1 : ℂ) ^ boolWeight (fun r : Fin n ↦ yBits ⟨n + r.val, by omega⟩)) •
        pauliStringMat (rankNXYString active yBits) := by
    intro yBits
    rw [conjTranspose_smul, (pauliStringMat_isHermitian _).eq, star_mul, star_pow, star_neg,
      star_one, mul_comm]
  rw [Finset.sum_congr rfl fun yBits _ => hstar_term yBits]
  have hstar_c : star ((-1 : ℂ) ^ (n * (n - 1) / 2) * ((2 : ℂ) ^ (2 * n))⁻¹) =
      (-1 : ℂ) ^ (n * (n - 1) / 2) * ((2 : ℂ) ^ (2 * n))⁻¹ := by
    simp [star_pow]
  rw [hstar_c, ← smul_sub, ← Finset.sum_sub_distrib,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun b : Fin (2 * n) → Bool ↦ Odd (boolWeight b))]
  have heven_zero : ∑ yBits ∈ Finset.univ.filter
      (fun b : Fin (2 * n) → Bool ↦ ¬Odd (boolWeight b)),
      ((Complex.I ^ boolWeight yBits *
          (-1 : ℂ) ^ boolWeight (fun r : Fin n ↦ yBits ⟨n + r.val, by omega⟩)) •
          pauliStringMat (rankNXYString active yBits) -
        (star (Complex.I ^ boolWeight yBits) *
          (-1 : ℂ) ^ boolWeight (fun r : Fin n ↦ yBits ⟨n + r.val, by omega⟩)) •
          pauliStringMat (rankNXYString active yBits)) = 0 := by
    refine Finset.sum_eq_zero fun yBits hy => ?_
    have hev : Even (boolWeight yBits) := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hy).2
    rw [complex_I_pow_even hev, star_pow, star_neg, star_one, sub_self]
  rw [heven_zero, add_zero, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun yBits hy => ?_
  have hodd : Odd (boolWeight yBits) := (Finset.mem_filter.mp hy).2
  rw [complex_I_pow_odd hodd, star_mul, star_pow, star_neg, star_one, Complex.star_def,
    Complex.conj_I, ← sub_smul, smul_smul, smul_smul, rankNXYSign]
  congr 1
  have hpow : (2 : ℂ) ^ (2 * n) = 2 * (2 : ℂ) ^ (2 * n - 1) := by
    have h2n : 2 * n = (2 * n - 1) + 1 := by omega
    conv_lhs => rw [h2n, pow_succ']
  rw [hpow, mul_inv, pow_add]
  ring

private theorem jwNumberProd_eq_piKronecker {N n : ℕ} (active : Fin (2 * n) → Fin N)
    (hact : StrictMono active) (flip : Bool) :
    (if flip then (jwCAR N).holeProd (List.ofFn (virOfActive active)) *
        (jwCAR N).numberProd (List.ofFn (occOfActive active))
     else (jwCAR N).numberProd (List.ofFn (virOfActive active)) *
        (jwCAR N).holeProd (List.ofFn (occOfActive active))) =
      (((2 : ℂ) ^ (2 * n))⁻¹) •
        piKronecker (fun m ↦
          if h : ∃ t : Fin (2 * n), active t = m then
            if (h.choose.val < n) ^^ flip then
              (1 : Matrix Bool Bool ℂ) + Cslib.Quantum.pauliZ
            else (1 : Matrix Bool Bool ℂ) - Cslib.Quantum.pauliZ
          else 1) := by
  classical
  have hnum_mat (k : Fin N) : (jwCAR N).numberOp k =
      ((2 : ℂ)⁻¹) • piKronecker (Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k
        ((1 : Matrix Bool Bool ℂ) - Cslib.Quantum.pauliZ)) := by
    rw [jwNumber_eq]
    have h12 : (1 / 2 : ℂ) = (2 : ℂ)⁻¹ := by ring
    rw [h12]; congr 1
    ext y x
    simp only [Matrix.sub_apply, pauliZOp_eq, qubitEmbedMat_eq_piKronecker, piKronecker_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [Function.update_self, Matrix.sub_apply]
    have h1 : (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
        (1 : Matrix Bool Bool ℂ) (y k) (x k) *
          ∏ m ∈ Finset.univ.erase k, (1 : Matrix Bool Bool ℂ) (y m) (x m) := by
      rw [Finset.mul_prod_erase Finset.univ (fun m => (1 : Matrix Bool Bool ℂ) (y m) (x m))
        (Finset.mem_univ k), ← piKronecker_apply, piKronecker_one]
    have h2 : (∏ m ∈ Finset.univ.erase k,
        Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k Cslib.Quantum.pauliZ m (y m) (x m)) =
        ∏ m ∈ Finset.univ.erase k, (1 : Matrix Bool Bool ℂ) (y m) (x m) :=
      Finset.prod_congr rfl fun m hm => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    have h3 : (∏ m ∈ Finset.univ.erase k,
        Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k
          ((1 : Matrix Bool Bool ℂ) - Cslib.Quantum.pauliZ) m (y m) (x m)) =
        ∏ m ∈ Finset.univ.erase k, (1 : Matrix Bool Bool ℂ) (y m) (x m) :=
      Finset.prod_congr rfl fun m hm => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    rw [h2, h3, h1, sub_mul]
  have hhole_mat (k : Fin N) : (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) - (jwCAR N).numberOp k =
      ((2 : ℂ)⁻¹) • piKronecker (Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k
        ((1 : Matrix Bool Bool ℂ) + Cslib.Quantum.pauliZ)) := by
    rw [jwNumber_eq]
    have hcomb : (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) -
        ((1 / 2 : ℂ)) • (1 - pauliZOp k) = ((2 : ℂ)⁻¹) • (1 + pauliZOp k) := by
      ext y x; simp; ring
    rw [hcomb]; congr 1
    ext y x
    simp only [Matrix.add_apply, pauliZOp_eq, qubitEmbedMat_eq_piKronecker, piKronecker_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [Function.update_self, Matrix.add_apply]
    have h1 : (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
        (1 : Matrix Bool Bool ℂ) (y k) (x k) *
          ∏ m ∈ Finset.univ.erase k, (1 : Matrix Bool Bool ℂ) (y m) (x m) := by
      rw [Finset.mul_prod_erase Finset.univ (fun m => (1 : Matrix Bool Bool ℂ) (y m) (x m))
        (Finset.mem_univ k), ← piKronecker_apply, piKronecker_one]
    have h2 : (∏ m ∈ Finset.univ.erase k,
        Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k Cslib.Quantum.pauliZ m (y m) (x m)) =
        ∏ m ∈ Finset.univ.erase k, (1 : Matrix Bool Bool ℂ) (y m) (x m) :=
      Finset.prod_congr rfl fun m hm => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    have h3 : (∏ m ∈ Finset.univ.erase k,
        Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k
          ((1 : Matrix Bool Bool ℂ) + Cslib.Quantum.pauliZ) m (y m) (x m)) =
        ∏ m ∈ Finset.univ.erase k, (1 : Matrix Bool Bool ℂ) (y m) (x m) :=
      Finset.prod_congr rfl fun m hm => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    rw [h2, h3, h1, add_mul]
  have hlist_site (l : List (Fin N)) (hl : l.Nodup) (f : Fin N → Matrix Bool Bool ℂ) :
      (l.map fun k ↦ ((2 : ℂ)⁻¹) • piKronecker (Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ))
          k (f k))).prod =
        (((2 : ℂ) ^ l.length)⁻¹) • piKronecker (fun m ↦ if m ∈ l then f m else 1) := by
    induction l with
    | nil => simp [piKronecker_one]
    | cons a as ih =>
      rw [List.nodup_cons] at hl
      simp only [List.map_cons, List.prod_cons, List.length_cons, ih hl.2, smul_mul_assoc,
        mul_smul_comm, smul_smul, piKronecker_mul]
      congr 1
      · rw [pow_succ', mul_inv, mul_comm]
      · congr 1; funext m
        by_cases hma : m = a
        · subst hma; simp [hl.1]
        · simp [hma]
  have hvir_nodup : (List.ofFn (virOfActive active)).Nodup :=
    List.nodup_ofFn.mpr fun a b h => Fin.ext (by
      have := hact.injective h; simp [Fin.ext_iff] at this; omega)
  have hocc_nodup : (List.ofFn (occOfActive active)).Nodup :=
    List.nodup_ofFn.mpr fun a b h => Fin.ext (by
      have := hact.injective h; simpa [Fin.ext_iff] using this)
  have hmem_vir (m : Fin N) : m ∈ List.ofFn (virOfActive active) ↔
      ∃ t : Fin (2 * n), active t = m ∧ ¬t.val < n := by
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨r, rfl⟩; exact ⟨⟨2 * n - 1 - r.val, by omega⟩, rfl, by have := r.isLt; simp; omega⟩
    · rintro ⟨t, rfl, ht⟩
      exact ⟨⟨2 * n - 1 - t.val, by omega⟩, by
        simp only [virOfActive]; congr 1; ext; have := t.isLt; simp; omega⟩
  have hmem_occ (m : Fin N) : m ∈ List.ofFn (occOfActive active) ↔
      ∃ t : Fin (2 * n), active t = m ∧ t.val < n := by
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨r, rfl⟩; exact ⟨⟨r.val, by omega⟩, rfl, r.isLt⟩
    · rintro ⟨t, rfl, ht⟩; exact ⟨⟨t.val, ht⟩, rfl⟩
  cases flip
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
    rw [(jwCAR N).numberProd_eq_list_prod, (jwCAR N).holeProd_eq_list_prod]
    have h1 : ((List.ofFn (virOfActive active)).map (jwCAR N).numberOp).prod =
        (((2 : ℂ) ^ n)⁻¹) • piKronecker (fun m ↦
          if m ∈ List.ofFn (virOfActive active) then
            (1 : Matrix Bool Bool ℂ) - Cslib.Quantum.pauliZ else 1) := by
      have hmap : (List.ofFn (virOfActive active)).map (jwCAR N).numberOp =
          (List.ofFn (virOfActive active)).map (fun k ↦ ((2 : ℂ)⁻¹) •
            piKronecker (Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k
              ((1 : Matrix Bool Bool ℂ) - Cslib.Quantum.pauliZ))) :=
        List.map_congr_left fun k _ => hnum_mat k
      rw [hmap, hlist_site _ hvir_nodup, List.length_ofFn]
    have h2 : ((List.ofFn (occOfActive active)).map fun k ↦ 1 - (jwCAR N).numberOp k).prod =
        (((2 : ℂ) ^ n)⁻¹) • piKronecker (fun m ↦
          if m ∈ List.ofFn (occOfActive active) then
            (1 : Matrix Bool Bool ℂ) + Cslib.Quantum.pauliZ else 1) := by
      have hmap : (List.ofFn (occOfActive active)).map (fun k ↦ 1 - (jwCAR N).numberOp k) =
          (List.ofFn (occOfActive active)).map (fun k ↦ ((2 : ℂ)⁻¹) •
            piKronecker (Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k
              ((1 : Matrix Bool Bool ℂ) + Cslib.Quantum.pauliZ))) :=
        List.map_congr_left fun k _ => hhole_mat k
      rw [hmap, hlist_site _ hocc_nodup, List.length_ofFn]
    rw [h1, h2, smul_mul_assoc, mul_smul_comm, smul_smul, piKronecker_mul]
    congr 1
    · rw [← mul_inv, ← pow_add, two_mul]
    · congr 1; funext m
      by_cases hex : ∃ t : Fin (2 * n), active t = m
      · rw [dite_eq_left hex]
        set t₀ := hex.choose
        have ht₀ : active t₀ = m := hex.choose_spec
        by_cases hlt : t₀.val < n
        · have hv : m ∉ List.ofFn (virOfActive active) := by
            rw [hmem_vir]; rintro ⟨t, ht, hge⟩
            exact hge (by rw [hact.injective (ht.trans ht₀.symm)]; exact hlt)
          have ho : m ∈ List.ofFn (occOfActive active) := (hmem_occ m).mpr ⟨t₀, ht₀, hlt⟩
          simp [hv, ho, hlt]
        · have hv : m ∈ List.ofFn (virOfActive active) := (hmem_vir m).mpr ⟨t₀, ht₀, hlt⟩
          have ho : m ∉ List.ofFn (occOfActive active) := by
            rw [hmem_occ]; rintro ⟨t, ht, hlt'⟩
            exact hlt (by rw [← hact.injective (ht.trans ht₀.symm)]; exact hlt')
          simp [hv, ho, hlt]
      · rw [dite_eq_right hex]
        have hv : m ∉ List.ofFn (virOfActive active) := by
          rw [hmem_vir]; rintro ⟨t, ht, _⟩; exact hex ⟨t, ht⟩
        have ho : m ∉ List.ofFn (occOfActive active) := by
          rw [hmem_occ]; rintro ⟨t, ht, _⟩; exact hex ⟨t, ht⟩
        simp [hv, ho]
  · simp only [↓reduceIte, Bool.xor_true]
    rw [(jwCAR N).numberProd_eq_list_prod, (jwCAR N).holeProd_eq_list_prod]
    have h1 : ((List.ofFn (virOfActive active)).map fun k ↦ 1 - (jwCAR N).numberOp k).prod =
        (((2 : ℂ) ^ n)⁻¹) • piKronecker (fun m ↦
          if m ∈ List.ofFn (virOfActive active) then
            (1 : Matrix Bool Bool ℂ) + Cslib.Quantum.pauliZ else 1) := by
      have hmap : (List.ofFn (virOfActive active)).map (fun k ↦ 1 - (jwCAR N).numberOp k) =
          (List.ofFn (virOfActive active)).map (fun k ↦ ((2 : ℂ)⁻¹) •
            piKronecker (Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k
              ((1 : Matrix Bool Bool ℂ) + Cslib.Quantum.pauliZ))) :=
        List.map_congr_left fun k _ => hhole_mat k
      rw [hmap, hlist_site _ hvir_nodup, List.length_ofFn]
    have h2 : ((List.ofFn (occOfActive active)).map (jwCAR N).numberOp).prod =
        (((2 : ℂ) ^ n)⁻¹) • piKronecker (fun m ↦
          if m ∈ List.ofFn (occOfActive active) then
            (1 : Matrix Bool Bool ℂ) - Cslib.Quantum.pauliZ else 1) := by
      have hmap : (List.ofFn (occOfActive active)).map (jwCAR N).numberOp =
          (List.ofFn (occOfActive active)).map (fun k ↦ ((2 : ℂ)⁻¹) •
            piKronecker (Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k
              ((1 : Matrix Bool Bool ℂ) - Cslib.Quantum.pauliZ))) :=
        List.map_congr_left fun k _ => hnum_mat k
      rw [hmap, hlist_site _ hocc_nodup, List.length_ofFn]
    rw [h1, h2, smul_mul_assoc, mul_smul_comm, smul_smul, piKronecker_mul]
    congr 1
    · rw [← mul_inv, ← pow_add, two_mul]
    · congr 1; funext m
      by_cases hex : ∃ t : Fin (2 * n), active t = m
      · rw [dite_eq_left hex]
        set t₀ := hex.choose
        have ht₀ : active t₀ = m := hex.choose_spec
        by_cases hlt : t₀.val < n
        · have hv : m ∉ List.ofFn (virOfActive active) := by
            rw [hmem_vir]; rintro ⟨t, ht, hge⟩
            exact hge (by rw [hact.injective (ht.trans ht₀.symm)]; exact hlt)
          have ho : m ∈ List.ofFn (occOfActive active) := (hmem_occ m).mpr ⟨t₀, ht₀, hlt⟩
          simp [hv, ho, hlt]
        · have hv : m ∈ List.ofFn (virOfActive active) := (hmem_vir m).mpr ⟨t₀, ht₀, hlt⟩
          have ho : m ∉ List.ofFn (occOfActive active) := by
            rw [hmem_occ]; rintro ⟨t, ht, hlt'⟩
            exact hlt (by rw [← hact.injective (ht.trans ht₀.symm)]; exact hlt')
          simp [hv, ho, hlt]
      · rw [dite_eq_right hex]
        have hv : m ∉ List.ofFn (virOfActive active) := by
          rw [hmem_vir]; rintro ⟨t, ht, _⟩; exact hex ⟨t, ht⟩
        have ho : m ∉ List.ofFn (occOfActive active) := by
          rw [hmem_occ]; rintro ⟨t, ht, _⟩; exact hex ⟨t, ht⟩
        simp [hv, ho]

private theorem boolWeight_split {n : ℕ} (b : Fin (2 * n) → Bool) :
    boolWeight b =
      boolWeight (fun r : Fin n ↦ b ⟨r.val, by omega⟩) +
      boolWeight (fun r : Fin n ↦ b ⟨n + r.val, by omega⟩) := by
  classical
  let e : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
    { toFun := fun t ↦ if h : t.val < n then Sum.inl ⟨t.val, h⟩ else Sum.inr ⟨t.val - n, by omega⟩
      invFun := fun s ↦ match s with
        | Sum.inl r => ⟨r.val, by omega⟩
        | Sum.inr r => ⟨n + r.val, by omega⟩
      left_inv := fun t => by
        by_cases h : t.val < n
        · simp [h]
        · simp only [h, ↓reduceDIte]; ext; simp; omega
      right_inv := fun s => by
        cases s with
        | inl r => simp [r.isLt]
        | inr r =>
          have h : ¬(n + r.val < n) := by omega
          simp [h] }
  have hcard : boolWeight b =
      (Finset.univ.filter fun s : Fin n ⊕ Fin n ↦ b (e.symm s) = true).card := by
    rw [boolWeight]
    refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨Finset.mem_univ _, by simpa using ht.2⟩
    · intro t₁ _ t₂ _ h; exact e.injective h
    · intro s hs
      rw [Finset.mem_filter] at hs
      exact ⟨e.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2⟩, e.apply_symm_apply s⟩
  rw [hcard]
  have hsum : (Finset.univ.filter fun s : Fin n ⊕ Fin n ↦ b (e.symm s) = true) =
      (Finset.univ.filter fun r : Fin n ↦ b ⟨r.val, by omega⟩ = true).map
        ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (Finset.univ.filter fun r : Fin n ↦ b ⟨n + r.val, by omega⟩ = true).map
        ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext s; cases s with | inl r => simp [e] | inr r => simp [e]
  rw [hsum, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  · rfl
  · rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hs1 hs2
    obtain ⟨_, _, rfl⟩ := hs1
    obtain ⟨_, _, h⟩ := hs2
    exact Sum.inr_ne_inl h

/-- **Exact general rank-`n` Jordan–Wigner expansion of the projector `P`**
(`main.tex:175–176, 238, 474`):
`P = (1 / 2^(2n-1)) • ∑_{|z| even} (-1)^(|z_occ|) • pauliStringMat (rankNIZString active z)`. -/
theorem jwRankN_projector_eq_sum {N n : ℕ} (hn : 1 ≤ n) (active : Fin (2 * n) → Fin N)
    (hact : StrictMono active) :
    (jwCAR N).uccProjector (occOfActive active) (virOfActive active) =
      (((2 : ℂ) ^ (2 * n - 1))⁻¹) •
        ∑ zBits ∈ Finset.univ.filter (fun b : Fin (2 * n) → Bool ↦ Even (boolWeight b)),
          rankNIZSign zBits • pauliStringMat (rankNIZString active zBits) := by
  classical
  have h0 := jwNumberProd_eq_piKronecker active hact false
  have h1 := jwNumberProd_eq_piKronecker active hact true
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false] at h0
  simp only [↓reduceIte, Bool.xor_true] at h1
  have hexp (flip : Bool) :
      piKronecker (fun m ↦
        if h : ∃ t : Fin (2 * n), active t = m then
          if (h.choose.val < n) ^^ flip then
            (1 : Matrix Bool Bool ℂ) + Cslib.Quantum.pauliZ
          else (1 : Matrix Bool Bool ℂ) - Cslib.Quantum.pauliZ
        else 1) =
      ∑ zBits : Fin (2 * n) → Bool,
        ((-1 : ℂ) ^ (if flip then boolWeight (fun r : Fin n ↦ zBits ⟨r.val, by omega⟩)
          else boolWeight (fun r : Fin n ↦ zBits ⟨n + r.val, by omega⟩))) •
        pauliStringMat (rankNIZString active zBits) := by
    let A : Fin (2 * n) → Matrix Bool Bool ℂ := fun _ ↦ 1
    let B : Fin (2 * n) → Matrix Bool Bool ℂ := fun t ↦
      (if (t.val < n) ^^ flip then (1 : ℂ) else -1) • Cslib.Quantum.pauliZ
    have hfn : (fun m ↦
        if h : ∃ t : Fin (2 * n), active t = m then
          if (h.choose.val < n) ^^ flip then
            (1 : Matrix Bool Bool ℂ) + Cslib.Quantum.pauliZ
          else (1 : Matrix Bool Bool ℂ) - Cslib.Quantum.pauliZ
        else 1) =
        (fun m ↦ if h : ∃ t : Fin (2 * n), active t = m then A h.choose + B h.choose else 1) := by
      funext m
      by_cases hex : ∃ t : Fin (2 * n), active t = m
      · rw [dite_eq_left hex, dite_eq_left hex]
        cases flip <;> by_cases hlt : hex.choose.val < n <;> simp [A, B, hlt, sub_eq_add_neg]
      · rw [dite_eq_right hex, dite_eq_right hex]
    rw [hfn, piKronecker_split_active active hact.injective A B (fun _ ↦ 1)]
    refine Finset.sum_congr rfl fun zBits _ => ?_
    ext y x
    simp only [piKronecker_apply, Matrix.smul_apply, smul_eq_mul, pauliStringMat_eq_piKronecker,
      rankNIZString]
    let S : Finset (Fin N) := Finset.univ.image active
    rw [← Finset.prod_mul_prod_compl S, ← Finset.prod_mul_prod_compl S, ← mul_assoc]
    congr 1
    · rw [Finset.prod_image (fun a _ b _ hab => hact.injective hab),
        Finset.prod_image (fun a _ b _ hab => hact.injective hab)]
      have hterm : ∀ t : Fin (2 * n),
          (if h : ∃ t' : Fin (2 * n), active t' = active t then
            if zBits h.choose then B h.choose else A h.choose
          else 1) (y (active t)) (x (active t)) =
          (if zBits t then (if (t.val < n) ^^ flip then (1 : ℂ) else -1) else 1) *
          pauliLetterMat (if h : ∃ t' : Fin (2 * n), active t' = active t then
            if zBits h.choose then PauliLetter.Z else PauliLetter.I
          else PauliLetter.I) (y (active t)) (x (active t)) := by
        intro t
        have hex : ∃ t' : Fin (2 * n), active t' = active t := ⟨t, rfl⟩
        rw [dite_eq_left hex, dite_eq_left hex, hact.injective hex.choose_spec]
        cases hz : zBits t
        · simp [A]
        · cases flip <;> by_cases hlt : t.val < n <;>
            simp only [B, hlt, Bool.xor_false, Bool.xor_true, decide_true, decide_false,
              Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, pauliLetterMat_Z,
              one_smul, neg_smul, one_mul, neg_mul, Matrix.neg_apply]
      rw [Finset.prod_congr rfl fun t _ => hterm t, Finset.prod_mul_distrib]
      congr 1
      cases flip
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
        have hvir : (∏ t : Fin (2 * n),
            if zBits t then (if decide (t.val < n) = true then (1 : ℂ) else -1) else 1) =
            ∏ r : Fin n, if zBits ⟨n + r.val, by omega⟩ then (-1 : ℂ) else 1 := by
          have hrew : (∏ t : Fin (2 * n),
              if zBits t then (if decide (t.val < n) = true then (1 : ℂ) else -1) else 1) =
              ∏ t : Fin (2 * n),
                if ¬t.val < n then (if zBits t then (-1 : ℂ) else 1) else 1 := by
            refine Finset.prod_congr rfl fun t _ => ?_
            cases zBits t <;> by_cases hlt : t.val < n <;> simp [hlt]
          rw [hrew, ← Finset.prod_filter]
          refine Finset.prod_bij (fun t _ => ⟨t.val - n, by omega⟩) ?_ ?_ ?_ ?_
          · intro t _; exact Finset.mem_univ _
          · intro t₁ ht₁ t₂ ht₂ h
            have h1 := (Finset.mem_filter.mp ht₁).2
            have h2 := (Finset.mem_filter.mp ht₂).2
            have hv : t₁.val - n = t₂.val - n := by simpa [Fin.ext_iff] using h
            exact Fin.ext (by omega)
          · intro r _
            exact ⟨⟨n + r.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Fin.ext (by simp)⟩
          · intro t ht
            have hge : ¬t.val < n := (Finset.mem_filter.mp ht).2
            have hidx : (⟨n + (t.val - n), by omega⟩ : Fin (2 * n)) = t :=
              Fin.ext (by simp; omega)
            rw [hidx]
        rw [hvir, ← Finset.prod_filter, Finset.prod_const]; rfl
      · simp only [↓reduceIte, Bool.xor_true]
        have hocc : (∏ t : Fin (2 * n),
            if zBits t then (if (!decide (t.val < n)) = true then (1 : ℂ) else -1) else 1) =
            ∏ r : Fin n, if zBits ⟨r.val, by omega⟩ then (-1 : ℂ) else 1 := by
          have hrew : (∏ t : Fin (2 * n),
              if zBits t then (if (!decide (t.val < n)) = true then (1 : ℂ) else -1) else 1) =
              ∏ t : Fin (2 * n),
                if t.val < n then (if zBits t then (-1 : ℂ) else 1) else 1 := by
            refine Finset.prod_congr rfl fun t _ => ?_
            cases zBits t <;> by_cases hlt : t.val < n <;> simp [hlt]
          rw [hrew, ← Finset.prod_filter]
          refine Finset.prod_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_ ?_
          · intro t _; exact Finset.mem_univ _
          · intro t₁ _ t₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
          · intro r _
            exact ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩,
              Fin.ext rfl⟩
          · intro t ht
            rfl
        rw [hocc, ← Finset.prod_filter, Finset.prod_const]; rfl
    · refine Finset.prod_congr rfl fun m hm => ?_
      have hnot : ¬∃ t : Fin (2 * n), active t = m := by
        rintro ⟨t, rfl⟩
        exact Finset.mem_compl.mp hm (Finset.mem_image_of_mem active (Finset.mem_univ t))
      rw [dite_eq_right hnot, dite_eq_right hnot, pauliLetterMat_I]
  rw [(jwCAR N).uccProjector_eq, h0, h1]
  have he0 := hexp false
  have he1 := hexp true
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false] at he0
  simp only [↓reduceIte, Bool.xor_true] at he1
  rw [he0, he1, ← smul_add, ← Finset.sum_add_distrib,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun b : Fin (2 * n) → Bool ↦ Even (boolWeight b))]
  have hodd_zero : ∑ zBits ∈ Finset.univ.filter
      (fun b : Fin (2 * n) → Bool ↦ ¬Even (boolWeight b)),
      (((-1 : ℂ) ^ boolWeight (fun r : Fin n ↦ zBits ⟨n + r.val, by omega⟩)) •
          pauliStringMat (rankNIZString active zBits) +
        ((-1 : ℂ) ^ boolWeight (fun r : Fin n ↦ zBits ⟨r.val, by omega⟩)) •
          pauliStringMat (rankNIZString active zBits)) = 0 := by
    refine Finset.sum_eq_zero fun zBits hz => ?_
    rw [← add_smul]
    have hodd : Odd (boolWeight zBits) := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hz).2
    rw [boolWeight_split zBits] at hodd
    set a := boolWeight (fun r : Fin n ↦ zBits ⟨r.val, by omega⟩)
    set b := boolWeight (fun r : Fin n ↦ zBits ⟨n + r.val, by omega⟩)
    have hsum0 : (-1 : ℂ) ^ b + (-1 : ℂ) ^ a = 0 := by
      rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
      · exact absurd (ha.add hb) (Nat.not_even_iff_odd.mpr hodd)
      · rw [ha.neg_one_pow, hb.neg_one_pow]; ring
      · rw [ha.neg_one_pow, hb.neg_one_pow]; ring
      · exact absurd (ha.add_odd hb) (Nat.not_even_iff_odd.mpr hodd)
    rw [hsum0, zero_smul]
  rw [hodd_zero, add_zero, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun zBits hz => ?_
  have hev : Even (boolWeight zBits) := (Finset.mem_filter.mp hz).2
  rw [boolWeight_split zBits] at hev
  set a := boolWeight (fun r : Fin n ↦ zBits ⟨r.val, by omega⟩)
  set b := boolWeight (fun r : Fin n ↦ zBits ⟨n + r.val, by omega⟩)
  have hsame : (-1 : ℂ) ^ b = (-1 : ℂ) ^ a := by
    rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
    · rw [ha.neg_one_pow, hb.neg_one_pow]
    · exact absurd hev (Nat.not_even_iff_odd.mpr (ha.add_odd hb))
    · exact absurd hev (Nat.not_even_iff_odd.mpr (ha.add_even hb))
    · rw [ha.neg_one_pow, hb.neg_one_pow]
  rw [← add_smul, hsame, smul_smul, smul_smul, rankNIZSign]
  congr 1
  have hpow : (2 : ℂ) ^ (2 * n) = 2 * (2 : ℂ) ^ (2 * n - 1) := by
    have h2n : 2 * n = (2 * n - 1) + 1 := by omega
    conv_lhs => rw [h2n, pow_succ']
  rw [hpow, mul_inv]
  ring

/-- **Exact general rank-`n` Jordan–Wigner expansion of `exp(θ (A - A†))`**
(`main.tex:153–177, 238, 474`): combines `SU2Identity.uccFactor_exp_eq` with the exact `XY` and
`IZ` Pauli sums. -/
theorem jwRankN_uccFactor_eq_sum {N n : ℕ} (hn : 1 ≤ n) (active : Fin (2 * n) → Fin N)
    (hact : StrictMono active) (θ : ℝ) :
    NormedSpace.exp ((θ : ℂ) • (jwCAR N).uccGenerator (occOfActive active) (virOfActive active)) =
      1 +
      ((Complex.I * Real.sin θ) * ((2 : ℂ) ^ (2 * n - 1))⁻¹) •
        ∑ yBits ∈ Finset.univ.filter (fun b : Fin (2 * n) → Bool ↦ Odd (boolWeight b)),
          rankNXYSign yBits • pauliStringMat (rankNXYString active yBits) +
      (((Real.cos θ - 1 : ℝ) : ℂ) * ((2 : ℂ) ^ (2 * n - 1))⁻¹) •
        ∑ zBits ∈ Finset.univ.filter (fun b : Fin (2 * n) → Bool ↦ Even (boolWeight b)),
          rankNIZSign zBits • pauliStringMat (rankNIZString active zBits) := by
  have hocc : Function.Injective (occOfActive active) := fun a b h => Fin.ext (by
    have := hact.injective h; simpa [Fin.ext_iff] using this)
  have hvir : Function.Injective (virOfActive active) := fun a b h => Fin.ext (by
    have := hact.injective h; simp [Fin.ext_iff] at this; omega)
  have hdisj : ∀ p q : Fin n, occOfActive active p ≠ virOfActive active q := fun p q h => by
    have := hact.injective h; simp [Fin.ext_iff] at this; omega
  rw [(jwCAR N).uccFactor_exp_eq hn hocc hvir hdisj θ,
    jwRankN_generator_eq_sum hn active hact, jwRankN_projector_eq_sum hn active hact,
    smul_smul, smul_smul]
  have hc : (Real.sin θ : ℂ) * (Complex.I * ((2 : ℂ) ^ (2 * n - 1))⁻¹) =
      Complex.I * (Real.sin θ : ℂ) * ((2 : ℂ) ^ (2 * n - 1))⁻¹ := by ring
  rw [hc]

private theorem boolWeight_four (a b c d : Bool) :
    boolWeight (![a, b, c, d] : Fin (2 * 2) → Bool) =
      (if a then 1 else 0) + (if b then 1 else 0) +
      (if c then 1 else 0) + (if d then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem boolWeight_four_hi (a b c d : Bool) :
    boolWeight (fun r : Fin 2 ↦ (![a, b, c, d] : Fin (2 * 2) → Bool) ⟨2 + r.val, by omega⟩) =
      (if c then 1 else 0) + (if d then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem boolWeight_four_lo (a b c d : Bool) :
    boolWeight (fun r : Fin 2 ↦ (![a, b, c, d] : Fin (2 * 2) → Bool) ⟨r.val, by omega⟩) =
      (if a then 1 else 0) + (if b then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- **Verbatim rank-2 UCCD Jordan–Wigner expansion** (Eq. (21), `main.tex:169–177`):
for any `N` and strictly ordered orbitals `l < k < j < i` in `Fin N`, the 16-term Pauli expansion
of `exp(θ (a_i† a_j† a_k a_l - a_l† a_k† a_j a_i))` matches Eq. (21) term for term, including
intermediate Jordan–Wigner `Z`-strings `⨂_{l < a < k} Z_a ⨂_{j < b < i} Z_b`. -/
theorem jwUCCD_eq_eq17 {N : ℕ} {l k j i : Fin N} (hlk : l < k) (hkj : k < j) (hji : j < i)
    (θ : ℝ) :
    let zMid : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
      piKronecker fun m ↦
        if (l < m ∧ m < k) ∨ (j < m ∧ m < i) then Cslib.Quantum.pauliZ else 1
    let pXY (pl pk pj pi : PauliLetter) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
      pauliStringMat (doubleFourSite l k j i pl pk pj pi true)
    let pIZ (pl pk pj pi : PauliLetter) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
      pauliStringMat (doubleFourSite l k j i pl pk pj pi false)
    NormedSpace.exp ((θ : ℂ) • (jwCAR N).uccGenerator ![l, k] ![i, j]) =
      1 +
      ((Complex.I * Real.sin θ) / 8) •
        (pXY .X .X .Y .X + pXY .Y .X .Y .Y + pXY .X .Y .Y .Y + pXY .X .X .X .Y -
         pXY .Y .X .X .X - pXY .X .Y .X .X - pXY .Y .Y .Y .X - pXY .Y .Y .X .Y) +
      (((Real.cos θ - 1 : ℝ) : ℂ) / 8) •
        (1 + pIZ .I .I .Z .Z + pIZ .Z .Z .I .I - pIZ .Z .I .Z .I - pIZ .I .Z .Z .I -
         pIZ .Z .I .I .Z - pIZ .I .Z .I .Z + pIZ .Z .Z .Z .Z) ∧
      ∀ pl pk pj pi, pXY pl pk pj pi = zMid * pIZ pl pk pj pi := by
  classical
  intro zMid pXY pIZ
  let active : Fin (2 * 2) → Fin N := ![l, k, j, i]
  have hact : StrictMono active := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [active] <;> omega
  have hocc_eq : occOfActive (n := 2) active = ![l, k] := by
    funext r; fin_cases r <;> rfl
  have hvir_eq : virOfActive (n := 2) active = ![i, j] := by
    funext r; fin_cases r <;> rfl
  have hmask : ∀ m : Fin N, m ≠ l → m ≠ k → m ≠ j → m ≠ i →
      jwZStringMask (n := 2) active m = decide ((l < m ∧ m < k) ∨ (j < m ∧ m < i)) := by
    intro m hml hmk hmj hmi
    rw [jwZStringMask]
    rcases lt_or_gt_of_ne hml.symm with h1 | h1 <;>
      rcases lt_or_gt_of_ne hmk.symm with h2' | h2' <;>
      rcases lt_or_gt_of_ne hmj.symm with h3' | h3' <;>
      rcases lt_or_gt_of_ne hmi.symm with h4' | h4' <;>
      try (exfalso; omega)
    · have hc : (Finset.univ.filter fun t : Fin (2 * 2) ↦ active t < m).card = 4 := by
        rw [Finset.card_filter, Fin.sum_univ_four]; simp [active, h1, h2', h3', h4']
      have h4 : ¬Odd 4 := by decide
      rw [hc]; simp [h4, lt_asymm h2', lt_asymm h4']
    · have hc : (Finset.univ.filter fun t : Fin (2 * 2) ↦ active t < m).card = 3 := by
        rw [Finset.card_filter, Fin.sum_univ_four]; simp [active, h1, h2', h3', lt_asymm h4']
      have h3 : Odd 3 := by decide
      rw [hc]; simp [h3, h3', h4']
    · have hc : (Finset.univ.filter fun t : Fin (2 * 2) ↦ active t < m).card = 2 := by
        rw [Finset.card_filter, Fin.sum_univ_four]
        simp [active, h1, h2', lt_asymm h3', lt_asymm h4']
      have h2 : ¬Odd 2 := by decide
      rw [hc]; simp [h2, lt_asymm h2', lt_asymm h3']
    · have hc : (Finset.univ.filter fun t : Fin (2 * 2) ↦ active t < m).card = 1 := by
        rw [Finset.card_filter, Fin.sum_univ_four]
        simp [active, h1, lt_asymm h2', lt_asymm h3', lt_asymm h4']
      have h1o : Odd 1 := by decide
      rw [hc]; simp [h1o, h1, h2']
    · have hc : (Finset.univ.filter fun t : Fin (2 * 2) ↦ active t < m).card = 0 := by
        rw [Finset.card_filter, Fin.sum_univ_four]
        simp [active, lt_asymm h1, lt_asymm h2', lt_asymm h3', lt_asymm h4']
      have h0 : ¬Odd 0 := by decide
      rw [hc]; simp [h0, lt_asymm h1, lt_asymm h3']
  have hXY_str : ∀ b : Fin (2 * 2) → Bool,
      rankNXYString (n := 2) active b = doubleFourSite l k j i
        (if b 0 then .Y else .X) (if b 1 then .Y else .X)
        (if b 2 then .Y else .X) (if b 3 then .Y else .X) true := by
    intro b; funext m
    rw [rankNXYString, doubleFourSite]
    by_cases hml : m = l
    · subst hml
      have hex : ∃ t : Fin (2 * 2), active t = m := ⟨0, rfl⟩
      have hch : hex.choose = 0 := hact.injective hex.choose_spec
      rw [dite_eq_left hex, hch]; simp
    · by_cases hmk : m = k
      · subst hmk
        have hex : ∃ t : Fin (2 * 2), active t = m := ⟨1, rfl⟩
        have hch : hex.choose = 1 := hact.injective hex.choose_spec
        rw [dite_eq_left hex, hch]; simp [hml]
      · by_cases hmj : m = j
        · subst hmj
          have hex : ∃ t : Fin (2 * 2), active t = m := ⟨2, rfl⟩
          have hch : hex.choose = 2 := hact.injective hex.choose_spec
          rw [dite_eq_left hex, hch]; simp [hml, hmk]
        · by_cases hmi : m = i
          · subst hmi
            have hex : ∃ t : Fin (2 * 2), active t = m := ⟨3, rfl⟩
            have hch : hex.choose = 3 := hact.injective hex.choose_spec
            rw [dite_eq_left hex, hch]; simp [hml, hmk, hmj]
          · have hnot : ¬∃ t : Fin (2 * 2), active t = m := by
              rintro ⟨t, ht⟩
              fin_cases t <;> simp [active] at ht
              · exact hml ht.symm
              · exact hmk ht.symm
              · exact hmj ht.symm
              · exact hmi ht.symm
            rw [dite_eq_right hnot, hmask m hml hmk hmj hmi]
            simp [hml, hmk, hmj, hmi]
  have hIZ_str : ∀ b : Fin (2 * 2) → Bool,
      rankNIZString (n := 2) active b = doubleFourSite l k j i
        (if b 0 then .Z else .I) (if b 1 then .Z else .I)
        (if b 2 then .Z else .I) (if b 3 then .Z else .I) false := by
    intro b; funext m
    rw [rankNIZString, doubleFourSite]
    by_cases hml : m = l
    · subst hml
      have hex : ∃ t : Fin (2 * 2), active t = m := ⟨0, rfl⟩
      have hch : hex.choose = 0 := hact.injective hex.choose_spec
      rw [dite_eq_left hex, hch]; simp
    · by_cases hmk : m = k
      · subst hmk
        have hex : ∃ t : Fin (2 * 2), active t = m := ⟨1, rfl⟩
        have hch : hex.choose = 1 := hact.injective hex.choose_spec
        rw [dite_eq_left hex, hch]; simp [hml]
      · by_cases hmj : m = j
        · subst hmj
          have hex : ∃ t : Fin (2 * 2), active t = m := ⟨2, rfl⟩
          have hch : hex.choose = 2 := hact.injective hex.choose_spec
          rw [dite_eq_left hex, hch]; simp [hml, hmk]
        · by_cases hmi : m = i
          · subst hmi
            have hex : ∃ t : Fin (2 * 2), active t = m := ⟨3, rfl⟩
            have hch : hex.choose = 3 := hact.injective hex.choose_spec
            rw [dite_eq_left hex, hch]; simp [hml, hmk, hmj]
          · have hnot : ¬∃ t : Fin (2 * 2), active t = m := by
              rintro ⟨t, ht⟩
              fin_cases t <;> simp [active] at ht
              · exact hml ht.symm
              · exact hmk ht.symm
              · exact hmj ht.symm
              · exact hmi ht.symm
            rw [dite_eq_right hnot]; simp [hml, hmk, hmj, hmi]
  constructor
  · have hmain := jwRankN_uccFactor_eq_sum (n := 2) (by omega) active hact θ
    rw [hocc_eq, hvir_eq] at hmain
    rw [hmain]
    have h8 : ((2 : ℂ) ^ (2 * 2 - 1))⁻¹ = (8 : ℂ)⁻¹ := by norm_num
    rw [h8]
    simp only [div_eq_mul_inv]
    have hOdd2 : ¬Odd 2 := by decide
    have hOdd3 : Odd 3 := by decide
    have hOdd4 : ¬Odd 4 := by decide
    have hEv3 : ¬Even 3 := by decide
    have hEv4 : Even 4 := by decide
    congr 1
    · congr 1
      congr 1
      let e4 : (Fin (2 * 2) → Bool) ≃ Bool × Bool × Bool × Bool :=
        { toFun := fun b ↦ (b 0, b 1, b 2, b 3)
          invFun := fun t ↦ ![t.1, t.2.1, t.2.2.1, t.2.2.2]
          left_inv := fun b => by funext r; fin_cases r <;> rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
      rw [Finset.sum_filter, ← Fintype.sum_equiv e4.symm _ _ fun _ => rfl]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, e4, Equiv.coe_fn_symm_mk]
      simp only [hXY_str, rankNXYSign, boolWeight_four, boolWeight_four_hi, pXY]
      norm_num
      simp only [hOdd2, hOdd3, hOdd4, ↓reduceIte]
      abel
    · congr 1
      let e4 : (Fin (2 * 2) → Bool) ≃ Bool × Bool × Bool × Bool :=
        { toFun := fun b ↦ (b 0, b 1, b 2, b 3)
          invFun := fun t ↦ ![t.1, t.2.1, t.2.2.1, t.2.2.2]
          left_inv := fun b => by funext r; fin_cases r <;> rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
      rw [Finset.sum_filter, ← Fintype.sum_equiv e4.symm _ _ fun _ => rfl]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, e4, Equiv.coe_fn_symm_mk]
      have hI : pauliStringMat (doubleFourSite l k j i .I .I .I .I false) = 1 := by
        rw [pauliStringMat_eq_piKronecker, ← piKronecker_one]
        congr 1; funext m; simp [doubleFourSite]
      simp only [hIZ_str, rankNIZSign, boolWeight_four, boolWeight_four_lo, pIZ]
      norm_num
      simp only [hEv3, hEv4, ↓reduceIte, hI]
      abel
  · intro pl pk pj pi
    simp only [pXY, pIZ, zMid, pauliStringMat_eq_piKronecker, piKronecker_mul]
    congr 1; funext m
    by_cases hml : m = l
    · subst hml; simp [doubleFourSite, lt_asymm (lt_trans hlk hkj)]
    · by_cases hmk : m = k
      · subst hmk; simp [doubleFourSite, hml, lt_asymm hkj]
      · by_cases hmj : m = j
        · subst hmj; simp [doubleFourSite, hml, hmk, lt_asymm hkj]
        · by_cases hmi : m = i
          · subst hmi; simp [doubleFourSite, hml, hmk, hmj, lt_asymm (lt_trans hkj hji)]
          · by_cases hm : (l < m ∧ m < k) ∨ (j < m ∧ m < i) <;>
              simp [doubleFourSite, hml, hmk, hmj, hmi, hm]

end Papers.arxiv_2302_08679
