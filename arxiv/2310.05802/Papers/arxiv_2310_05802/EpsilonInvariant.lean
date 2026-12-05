module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Korablev, "Homologically trivial
   part of the Turaev-Viro invariant order 7", arXiv:2310.05802,
   https://arxiv.org/abs/2310.05802v1, DOI: https://doi.org/10.33048/semi.2022.19.058. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LowDimTopology.QuantumInvariant.TuraevViro.RacahWigner
public import PaperLib.LowDimTopology.QuantumInvariant.TuraevViro.SixJSystem
public import Papers.arxiv_2310_05802.CubicPolynomial

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Order-3 $\varepsilon$-Invariant ($TH_3 = TV_{5,0}$)

This module formalizes Section 1's order-3 $\varepsilon$-invariant ($TH_3 = TV_{5,0}$) from
Philipp G. Korablev, *Homologically trivial part of the Turaev -- Viro invariant order 7*
(`arXiv:2310.05802v1`, `lines 58–68` and `line 79`), proving that `(epsilonWeight ε, epsilonSixJ ε
sε)` is a genuine Turaev--Viro type $6j$-system on `Fin 2` (and its homologically trivial
zero-extension on `Fin 4`) over any field `K` and any root `ε` of $x^2 - x - 1 = 0$ with
`sε ^ 2 = ε`, and identifying it with `evenRacahSixJAlg 5` and `racahSixJ 5 (turaevViroRoot 5)`.

## Main declarations

* `Papers.arxiv_2310_05802.epsilonWeight`, `Papers.arxiv_2310_05802.epsilonOrbitVal`,
  `Papers.arxiv_2310_05802.epsilonSixJ`, `Papers.arxiv_2310_05802.epsilonSixJC`: colour
  weights and 5-orbit $6j$-symbols of the $\varepsilon$-invariant $TH_3$.
* `Papers.arxiv_2310_05802.isTetrahedrallySymmetric_epsilonSixJ`,
  `Papers.arxiv_2310_05802.epsilonSixJ_eq_zero_of_not`,
  `Papers.arxiv_2310_05802.isTuraevViroSystem_epsilonSixJ`,
  `Papers.arxiv_2310_05802.isTuraevViroSystem_homologicallyTrivial_epsilonSixJ`,
  `Papers.arxiv_2310_05802.isTuraevViroSystem_epsilonSixJC_golden`: full `IsTuraevViroSystem`
  verification on `Fin 2` and `Fin 4` over arbitrary fields and at the golden ratio
  $\varepsilon = (1 + \sqrt{5})/2$.
* `Papers.arxiv_2310_05802.evenRacahSixJAlg_five_eq_epsilonSixJ`,
  `Papers.arxiv_2310_05802.racahSixJ_five_turaevViroRoot_eq_epsilonSixJ`,
  `Papers.arxiv_2310_05802.isTuraevViroSystem_evenSixJ_racahSixJ_five`: exact identification of
  $TH_3$ with the homologically trivial part $TV_{5,0}$.

## Source correspondence

* Section 1 (`lines 58–68`, `line 79`): `epsilonWeight`, `epsilonOrbitVal`, `epsilonSixJ`,
  `epsilonSixJC`, `isTuraevViroSystem_epsilonSixJ`, `evenRacahSixJAlg_five_eq_epsilonSixJ`,
  `racahSixJ_five_turaevViroRoot_eq_epsilonSixJ`, `isTuraevViroSystem_evenSixJ_racahSixJ_five`.

## Formalization Notes

See `README.md#formalization-notes` for Section 1's Biedenharn--Elliott index typo (`line 56`).
-/

public section

open scoped BigOperators
open PaperLib.TuraevViro Polynomial TauCeti

namespace Papers.arxiv_2310_05802

/-! ### 1. Orbit structure and 5-admissibility on `Fin 2` -/

section Fin2Orbits

private lemma sixTupleOf_fin2_eq_iff {a b c d e f a' b' c' d' e' f' : Fin 2} :
    sixTupleOf a b c d e f = sixTupleOf a' b' c' d' e' f' ↔
      a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' :=
  ⟨fun h ↦ ⟨by simpa using congrFun h 0, by simpa using congrFun h 1,
      by simpa using congrFun h 2, by simpa using congrFun h 3,
      by simpa using congrFun h 4, by simpa using congrFun h 5⟩,
    fun ⟨ha, hb, hc, hd, he, hf⟩ ↦ by subst ha hb hc hd he hf; rfl⟩

private def adm2Fin2 (a b c : Fin 2) : Bool := (a.1 + b.1 + c.1) != 1

private lemma adm2Fin2_eq_true_iff (a b c : Fin 2) :
    adm2Fin2 a b c = true ↔ IsAdmissibleTriple 5 (2 * a.1) (2 * b.1) (2 * c.1) := by
  rw [adm2Fin2, bne_iff_ne, isAdmissibleTriple_two_mul_iff]
  rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) a with rfl | rfl <;>
    rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) b with rfl | rfl <;>
    rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) c with rfl | rfl <;> decide

private lemma adm2_eq_iff (a b c d e f : Fin 2) :
    (adm2Fin2 a b c && adm2Fin2 c d e && adm2Fin2 e f a && adm2Fin2 b d f) = true ↔
      IsAdmissibleTetrahedron 5 (2 * a.1) (2 * b.1) (2 * c.1)
        (2 * d.1) (2 * e.1) (2 * f.1) := by
  simp only [Bool.and_eq_true, adm2Fin2_eq_true_iff, isAdmissibleTetrahedron_def]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩

private lemma isAdmissibleTetrahedron_five_two_mul_tetrahedralAct (σ : Equiv.Perm (Fin 4))
    (x : Fin 6 → Fin 2) :
    IsAdmissibleTetrahedron 5 (2 * (tetrahedralAct σ x 0).1) (2 * (tetrahedralAct σ x 1).1)
      (2 * (tetrahedralAct σ x 2).1) (2 * (tetrahedralAct σ x 3).1)
      (2 * (tetrahedralAct σ x 4).1) (2 * (tetrahedralAct σ x 5).1) ↔
    IsAdmissibleTetrahedron 5 (2 * (x 0).1) (2 * (x 1).1) (2 * (x 2).1)
      (2 * (x 3).1) (2 * (x 4).1) (2 * (x 5).1) := by
  let P : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Prop := fun a b c d e f ↦
    IsAdmissibleTetrahedron 5 (2 * a.1) (2 * b.1) (2 * c.1) (2 * d.1) (2 * e.1) (2 * f.1)
  have hSym : IsTetrahedrallySymmetric P := isTetrahedrallySymmetric_iff.mpr
    ⟨fun a b c d e f ↦ propext isAdmissibleTetrahedron_swap23_iff,
      fun a b c d e f ↦ propext isAdmissibleTetrahedron_swap13_iff,
      fun a b c d e f ↦ propext isAdmissibleTetrahedron_flip23_iff⟩
  have h := hSym.applySixTuple_tetrahedralAct σ x
  rw [applySixTuple_def, applySixTuple_def] at h
  exact h.to_iff

private lemma le_at_zero_of_toLex_le {u v : Fin 6 → Fin 2} (h : toLex u ≤ toLex v) : u 0 ≤ v 0 := by
  by_contra hlt
  have hgt : v 0 < u 0 := lt_of_not_ge hlt
  exact not_lt_of_ge h (show toLex v < toLex u from
    ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), hgt⟩)

private lemma le_at_one_of_toLex_le {u v : Fin 6 → Fin 2} (h : toLex u ≤ toLex v)
    (h0 : v 0 = u 0) : u 1 ≤ v 1 := by
  by_contra hlt
  have hgt : v 1 < u 1 := lt_of_not_ge hlt
  exact not_lt_of_ge h (show toLex v < toLex u from
    ⟨1, fun j hj ↦ by
      have hj0 : j = 0 := Fin.ext (by simp at hj; omega)
      subst hj0; exact h0, hgt⟩)

private lemma le_at_two_of_toLex_le {u v : Fin 6 → Fin 2} (h : toLex u ≤ toLex v)
    (h0 : v 0 = u 0) (h1 : v 1 = u 1) : u 2 ≤ v 2 := by
  by_contra hlt
  have hgt : v 2 < u 2 := lt_of_not_ge hlt
  exact not_lt_of_ge h (show toLex v < toLex u from
    ⟨2, fun j hj ↦ by
      have hfin : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide
      rcases hfin j with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      all_goals exact absurd hj (by decide), hgt⟩)

private lemma sum6_tetrahedralAct (σ : Equiv.Perm (Fin 4)) (x : Fin 6 → Fin 2) :
    ∑ i : Fin 6, (tetrahedralAct σ x i).1 = ∑ i : Fin 6, (x i).1 := by
  simp only [tetrahedralAct_apply]
  exact Equiv.sum_comp (tetrahedralEdgePerm σ⁻¹) (fun a ↦ (x a).1)

private lemma fin2_val_le_one (x : Fin 2) : x.1 ≤ 1 := by omega

private lemma isFiveEvenOrbitRep_of_adm {a b c d e f : Fin 2}
    (hadm : IsAdmissibleTetrahedron 5 (2 * a.1) (2 * b.1) (2 * c.1)
      (2 * d.1) (2 * e.1) (2 * f.1)) :
    let m := tetrahedralOrbitMin (sixTupleOf a b c d e f)
    m = sixTupleOf 0 0 0 0 0 0 ∨ m = sixTupleOf 0 0 0 1 1 1 ∨
      m = sixTupleOf 0 1 1 0 1 1 ∨ m = sixTupleOf 0 1 1 1 1 1 ∨
      m = sixTupleOf 1 1 1 1 1 1 := by
  set m := tetrahedralOrbitMin (sixTupleOf a b c d e f)
  obtain ⟨σ, hσ⟩ := exists_tetrahedralAct_eq_tetrahedralOrbitMin (sixTupleOf a b c d e f)
  have hm_adm : IsAdmissibleTetrahedron 5 (2 * (m 0).1) (2 * (m 1).1) (2 * (m 2).1)
      (2 * (m 3).1) (2 * (m 4).1) (2 * (m 5).1) := by
    have hact := isAdmissibleTetrahedron_five_two_mul_tetrahedralAct σ (sixTupleOf a b c d e f)
    rw [hσ] at hact
    exact hact.mpr (by simpa only [sixTupleOf_zero, sixTupleOf_one, sixTupleOf_two,
      sixTupleOf_three, sixTupleOf_four, sixTupleOf_five] using hadm)
  have hm_le : ∀ τ : Equiv.Perm (Fin 4), toLex m ≤ toLex (tetrahedralAct τ m) := fun τ ↦ by
    have hle := tetrahedralOrbitMin_le (τ * σ) (sixTupleOf a b c d e f)
    rwa [tetrahedralAct_mul, hσ] at hle
  have sw02 : Equiv.swap (0 : Fin 4) 2 = Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 1 2 := by
    ext i; fin_cases i <;> decide
  have sw13 : Equiv.swap (1 : Fin 4) 3 = Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 2 3 := by
    ext i; fin_cases i <;> decide
  have sw03 : Equiv.swap (0 : Fin 4) 3 = Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 0 1 := by
    ext i; fin_cases i <;> decide
  have h01 : m 0 ≤ m 1 := by
    have h := le_at_zero_of_toLex_le (hm_le (Equiv.swap 0 2))
    rw [sw02, ← sixTupleOf_eta m] at h
    simpa only [tetrahedralAct_mul, tetrahedralAct_swap_one_two,
      tetrahedralAct_swap_zero_one, sixTupleOf_zero] using h
  have h03 : m 0 ≤ m 3 := by
    have h := le_at_zero_of_toLex_le (hm_le (Equiv.swap 0 2 * Equiv.swap 1 3))
    rw [sw02, sw13, ← sixTupleOf_eta m] at h
    simpa only [tetrahedralAct_mul, tetrahedralAct_swap_two_three,
      tetrahedralAct_swap_one_two, tetrahedralAct_swap_zero_one, sixTupleOf_zero] using h
  have h04 : m 0 ≤ m 4 := by
    have h := le_at_zero_of_toLex_le (hm_le (Equiv.swap 1 3))
    rw [sw13, ← sixTupleOf_eta m] at h
    simpa only [tetrahedralAct_mul, tetrahedralAct_swap_two_three,
      tetrahedralAct_swap_one_two, sixTupleOf_zero] using h
  have h05 : m 0 ≤ m 5 := by
    have h := le_at_zero_of_toLex_le (hm_le (Equiv.swap 0 3))
    rw [sw03, sw13, ← sixTupleOf_eta m] at h
    simpa only [tetrahedralAct_mul, tetrahedralAct_swap_zero_one,
      tetrahedralAct_swap_two_three, tetrahedralAct_swap_one_two, sixTupleOf_zero] using h
  have h12 : m 1 ≤ m 2 := by
    have h := le_at_one_of_toLex_le (hm_le (Equiv.swap 0 1)) (by
      rw [← sixTupleOf_eta m, tetrahedralAct_swap_zero_one]; simp only [sixTupleOf_zero])
    rw [← sixTupleOf_eta m, tetrahedralAct_swap_zero_one] at h
    simpa only [sixTupleOf_one] using h
  have h15 : m 1 ≤ m 5 := by
    have h := le_at_one_of_toLex_le (hm_le (Equiv.swap 2 3)) (by
      rw [← sixTupleOf_eta m, tetrahedralAct_swap_two_three]; simp only [sixTupleOf_zero])
    rw [← sixTupleOf_eta m, tetrahedralAct_swap_two_three] at h
    simpa only [sixTupleOf_one] using h
  rw [isAdmissibleTetrahedron_def] at hm_adm
  simp only [isAdmissibleTriple_two_mul_iff] at hm_adm
  have hf2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hm_eq : ∀ p q r s' u v : Fin 2,
      m 0 = p → m 1 = q → m 2 = r → m 3 = s' → m 4 = u → m 5 = v →
      m = sixTupleOf p q r s' u v := by
    intro p q r s' u v hp hq hr hs' hu hv
    ext i
    have hfin6 : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
    rcases hfin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [*]
  rcases hf2 (m 0) with h0 | h0 <;> rcases hf2 (m 1) with h1 | h1 <;>
    rcases hf2 (m 2) with h2 | h2 <;> rcases hf2 (m 3) with h3 | h3 <;>
    rcases hf2 (m 4) with h4 | h4 <;> rcases hf2 (m 5) with h5 | h5
  all_goals
    simp only [h0, h1, h2, h3, h4, h5, Fin.val_zero, Fin.val_one] at h01 h03 h04 h05 h12 h15 hm_adm
    first
    | (exfalso; omega)
    | exact Or.inl (hm_eq 0 0 0 0 0 0 h0 h1 h2 h3 h4 h5)
    | exact Or.inr (Or.inl (hm_eq 0 0 0 1 1 1 h0 h1 h2 h3 h4 h5))
    | exact Or.inr (Or.inr (Or.inl (hm_eq 0 1 1 0 1 1 h0 h1 h2 h3 h4 h5)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (hm_eq 0 1 1 1 1 1 h0 h1 h2 h3 h4 h5))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (hm_eq 1 1 1 1 1 1 h0 h1 h2 h3 h4 h5))))

end Fin2Orbits

/-! ### 2. Colour weights, $6j$-symbol table, and `IsTuraevViroSystem` for $TH_3$ -/

section EpsilonDefinitions

/-- Colour weights `w_0 = 1`, `w_1 = ε` for the order-3 $\varepsilon$-invariant (`Section 1`). -/
def epsilonWeight {K : Type*} [Field K] (ε : K) : Fin 2 → K := ![1, ε]

/-- Unfolding identity for `epsilonWeight`. -/
theorem epsilonWeight_def {K : Type*} [Field K] (ε : K) : epsilonWeight ε = ![1, ε] := by rfl

@[simp, grind =] theorem epsilonWeight_zero {K : Type*} [Field K] (ε : K) :
    epsilonWeight ε 0 = 1 := by rfl
@[simp, grind =] theorem epsilonWeight_one {K : Type*} [Field K] (ε : K) :
    epsilonWeight ε 1 = ε := by rfl

/-- Explicit 5-orbit $6j$-symbol table lookup for the order-3 $\varepsilon$-invariant on `Fin 2`. -/
def epsilonOrbitVal {K : Type*} [Field K] (ε sε : K) (x : Fin 6 → Fin 2) : K :=
  if x = sixTupleOf 0 0 0 0 0 0 then 1
  else if x = sixTupleOf 0 0 0 1 1 1 then 1 / sε
  else if x = sixTupleOf 0 1 1 0 1 1 then 1 / ε
  else if x = sixTupleOf 0 1 1 1 1 1 then 1 / ε
  else if x = sixTupleOf 1 1 1 1 1 1 then -1 / ε ^ 2
  else 0

/-- Unfolding identity for `epsilonOrbitVal`. -/
theorem epsilonOrbitVal_def {K : Type*} [Field K] (ε sε : K) (x : Fin 6 → Fin 2) :
    epsilonOrbitVal ε sε x =
      (if x = sixTupleOf 0 0 0 0 0 0 then 1
      else if x = sixTupleOf 0 0 0 1 1 1 then 1 / sε
      else if x = sixTupleOf 0 1 1 0 1 1 then 1 / ε
      else if x = sixTupleOf 0 1 1 1 1 1 then 1 / ε
      else if x = sixTupleOf 1 1 1 1 1 1 then -1 / ε ^ 2
      else 0) := by rfl

/-- Tetrahedrally symmetric $6j$-symbols of the order-3 $\varepsilon$-invariant on `Fin 2`. -/
noncomputable def epsilonSixJ {K : Type*} [Field K] (ε sε : K) (a b c d e f : Fin 2) : K :=
  epsilonOrbitVal ε sε (tetrahedralOrbitMin (sixTupleOf a b c d e f))

/-- Unfolding identity for `epsilonSixJ`. -/
theorem epsilonSixJ_def {K : Type*} [Field K] (ε sε : K) (a b c d e f : Fin 2) :
    epsilonSixJ ε sε a b c d e f =
      epsilonOrbitVal ε sε (tetrahedralOrbitMin (sixTupleOf a b c d e f)) := by rfl

/-- `epsilonSixJ` is tetrahedrally symmetric under `Equiv.Perm (Fin 4)`. -/
theorem isTetrahedrallySymmetric_epsilonSixJ {K : Type*} [Field K] (ε sε : K) :
    IsTetrahedrallySymmetric (epsilonSixJ ε sε) :=
  isTetrahedrallySymmetric_of_orbitMin (epsilonOrbitVal ε sε)

/-- Outside 5-admissible even-colour tetrahedra, `epsilonSixJ` vanishes identically. -/
theorem epsilonSixJ_eq_zero_of_not {K : Type*} [Field K] (ε sε : K) {a b c d e f : Fin 2}
    (h : ¬ IsAdmissibleTetrahedron 5 (2 * a.1) (2 * b.1) (2 * c.1)
      (2 * d.1) (2 * e.1) (2 * f.1)) :
    epsilonSixJ ε sε a b c d e f = 0 := by
  obtain ⟨σ, hσ⟩ := exists_tetrahedralAct_eq_tetrahedralOrbitMin (sixTupleOf a b c d e f)
  have hm_not : ¬ IsAdmissibleTetrahedron 5
      (2 * (tetrahedralOrbitMin (sixTupleOf a b c d e f) 0).1)
      (2 * (tetrahedralOrbitMin (sixTupleOf a b c d e f) 1).1)
      (2 * (tetrahedralOrbitMin (sixTupleOf a b c d e f) 2).1)
      (2 * (tetrahedralOrbitMin (sixTupleOf a b c d e f) 3).1)
      (2 * (tetrahedralOrbitMin (sixTupleOf a b c d e f) 4).1)
      (2 * (tetrahedralOrbitMin (sixTupleOf a b c d e f) 5).1) := by
    have hact := isAdmissibleTetrahedron_five_two_mul_tetrahedralAct σ (sixTupleOf a b c d e f)
    rw [hσ] at hact
    exact fun hm ↦ h (by simpa only [sixTupleOf_zero, sixTupleOf_one, sixTupleOf_two,
      sixTupleOf_three, sixTupleOf_four, sixTupleOf_five] using hact.mp hm)
  have hadm_reps :
      IsAdmissibleTetrahedron 5 0 0 0 0 0 0 ∧
      IsAdmissibleTetrahedron 5 0 0 0 2 2 2 ∧
      IsAdmissibleTetrahedron 5 0 2 2 0 2 2 ∧
      IsAdmissibleTetrahedron 5 0 2 2 2 2 2 ∧
      IsAdmissibleTetrahedron 5 2 2 2 2 2 2 := by decide
  rw [epsilonSixJ_def, epsilonOrbitVal_def]
  have hne1 : tetrahedralOrbitMin (sixTupleOf a b c d e f) ≠ sixTupleOf 0 0 0 0 0 0 := fun heq ↦
    hm_not (by simp [heq, hadm_reps.1])
  have hne2 : tetrahedralOrbitMin (sixTupleOf a b c d e f) ≠ sixTupleOf 0 0 0 1 1 1 := fun heq ↦
    hm_not (by simp [heq, hadm_reps.2.1])
  have hne3 : tetrahedralOrbitMin (sixTupleOf a b c d e f) ≠ sixTupleOf 0 1 1 0 1 1 := fun heq ↦
    hm_not (by simp [heq, hadm_reps.2.2.1])
  have hne4 : tetrahedralOrbitMin (sixTupleOf a b c d e f) ≠ sixTupleOf 0 1 1 1 1 1 := fun heq ↦
    hm_not (by simp [heq, hadm_reps.2.2.2.1])
  have hne5 : tetrahedralOrbitMin (sixTupleOf a b c d e f) ≠ sixTupleOf 1 1 1 1 1 1 := fun heq ↦
    hm_not (by simp [heq, hadm_reps.2.2.2.2])
  simp [hne1, hne2, hne3, hne4, hne5]

private lemma orbitMin_fin2_000_000 :
    tetrahedralOrbitMin (sixTupleOf (0 : Fin 2) 0 0 0 0 0) = sixTupleOf 0 0 0 0 0 0 := by
  obtain ⟨σ, hσ⟩ := exists_tetrahedralAct_eq_tetrahedralOrbitMin (sixTupleOf (0 : Fin 2) 0 0 0 0 0)
  have hsum : ∑ i : Fin 6, (tetrahedralOrbitMin (sixTupleOf (0 : Fin 2) 0 0 0 0 0) i).1 = 0 := by
    rw [← hσ, sum6_tetrahedralAct]; simp [Fin.sum_univ_six]
  funext i
  have hi : (tetrahedralOrbitMin (sixTupleOf (0 : Fin 2) 0 0 0 0 0) i).1 = 0 :=
    Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
  have hfin6 : ∀ j : Fin 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
  rcases hfin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Fin.ext (by simp [hi])

private lemma orbitMin_fin2_111_111 :
    tetrahedralOrbitMin (sixTupleOf (1 : Fin 2) 1 1 1 1 1) = sixTupleOf 1 1 1 1 1 1 := by
  obtain ⟨σ, hσ⟩ := exists_tetrahedralAct_eq_tetrahedralOrbitMin (sixTupleOf (1 : Fin 2) 1 1 1 1 1)
  have hsum : ∑ i : Fin 6, (tetrahedralOrbitMin (sixTupleOf (1 : Fin 2) 1 1 1 1 1) i).1 = 6 := by
    rw [← hσ, sum6_tetrahedralAct]; simp [Fin.sum_univ_six]
  set m := tetrahedralOrbitMin (sixTupleOf (1 : Fin 2) 1 1 1 1 1)
  have b0 := fin2_val_le_one (m 0); have b1 := fin2_val_le_one (m 1)
  have b2 := fin2_val_le_one (m 2); have b3 := fin2_val_le_one (m 3)
  have b4 := fin2_val_le_one (m 4); have b5 := fin2_val_le_one (m 5)
  simp only [Fin.sum_univ_six] at hsum
  funext i
  have hfin6 : ∀ j : Fin 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
  rcases hfin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Fin.ext (by simp; omega)

private lemma orbitMin_fin2_000_111 :
    tetrahedralOrbitMin (sixTupleOf (0 : Fin 2) 0 0 1 1 1) = sixTupleOf 0 0 0 1 1 1 := by
  set x := sixTupleOf (0 : Fin 2) 0 0 1 1 1
  set m := tetrahedralOrbitMin x
  obtain ⟨σ, hσ⟩ := exists_tetrahedralAct_eq_tetrahedralOrbitMin x
  have hle := tetrahedralOrbitMin_le_self x
  have h0 : m 0 = 0 := Fin.ext (Nat.eq_zero_of_le_zero (by
    simpa [x, m] using Fin.le_def.mp (le_at_zero_of_toLex_le hle)))
  have h1 : m 1 = 0 := Fin.ext (Nat.eq_zero_of_le_zero (by
    simpa [x, m] using Fin.le_def.mp (le_at_one_of_toLex_le hle (by simp [x, m, h0]))))
  have h2 : m 2 = 0 := Fin.ext (Nat.eq_zero_of_le_zero (by
    simpa [x, m] using Fin.le_def.mp
      (le_at_two_of_toLex_le hle (by simp [x, m, h0]) (by simp [x, m, h1]))))
  have hsum : ∑ i : Fin 6, (m i).1 = 3 := by
    rw [show m = tetrahedralOrbitMin x by rfl, ← hσ, sum6_tetrahedralAct]
    simp [x, Fin.sum_univ_six]
  have b3 := fin2_val_le_one (m 3); have b4 := fin2_val_le_one (m 4)
  have b5 := fin2_val_le_one (m 5)
  simp only [Fin.sum_univ_six, h0, h1, h2, Fin.val_zero] at hsum
  funext i
  have hfin6 : ∀ j : Fin 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
  rcases hfin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [x] using h0
  · simpa [x] using h1
  · simpa [x] using h2
  · exact Fin.ext (by simp [x, sixTupleOf_def]; omega)
  · exact Fin.ext (by simp [x, sixTupleOf_def]; omega)
  · exact Fin.ext (by simp [x, sixTupleOf_def]; omega)

private lemma orbitMin_fin2_011_111 :
    tetrahedralOrbitMin (sixTupleOf (0 : Fin 2) 1 1 1 1 1) = sixTupleOf 0 1 1 1 1 1 := by
  set x := sixTupleOf (0 : Fin 2) 1 1 1 1 1
  set m := tetrahedralOrbitMin x
  obtain ⟨σ, hσ⟩ := exists_tetrahedralAct_eq_tetrahedralOrbitMin x
  have hle := tetrahedralOrbitMin_le_self x
  have h0 : m 0 = 0 := Fin.ext (Nat.eq_zero_of_le_zero (by
    simpa [x, m] using Fin.le_def.mp (le_at_zero_of_toLex_le hle)))
  have hsum : ∑ i : Fin 6, (m i).1 = 5 := by
    rw [show m = tetrahedralOrbitMin x by rfl, ← hσ, sum6_tetrahedralAct]
    simp [x, Fin.sum_univ_six]
  have b1 := fin2_val_le_one (m 1); have b2 := fin2_val_le_one (m 2)
  have b3 := fin2_val_le_one (m 3); have b4 := fin2_val_le_one (m 4)
  have b5 := fin2_val_le_one (m 5)
  simp only [Fin.sum_univ_six, h0, Fin.val_zero] at hsum
  funext i
  have hfin6 : ∀ j : Fin 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
  rcases hfin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [x] using h0
  · exact Fin.ext (by simp [x, sixTupleOf_def]; omega)
  · exact Fin.ext (by simp [x, sixTupleOf_def]; omega)
  · exact Fin.ext (by simp [x, sixTupleOf_def]; omega)
  · exact Fin.ext (by simp [x, sixTupleOf_def]; omega)
  · exact Fin.ext (by simp [x, sixTupleOf_def]; omega)

private lemma orbitMin_fin2_011_011 :
    tetrahedralOrbitMin (sixTupleOf (0 : Fin 2) 1 1 0 1 1) = sixTupleOf 0 1 1 0 1 1 := by
  have hadm : IsAdmissibleTetrahedron 5 (2 * (0 : Fin 2).1) (2 * (1 : Fin 2).1)
      (2 * (1 : Fin 2).1) (2 * (0 : Fin 2).1) (2 * (1 : Fin 2).1) (2 * (1 : Fin 2).1) := by decide
  have hm := isFiveEvenOrbitRep_of_adm hadm
  set m := tetrahedralOrbitMin (sixTupleOf (0 : Fin 2) 1 1 0 1 1)
  obtain ⟨σ, hσ⟩ := exists_tetrahedralAct_eq_tetrahedralOrbitMin (sixTupleOf (0 : Fin 2) 1 1 0 1 1)
  have hsum : ∑ i : Fin 6, (m i).1 = 4 := by
    rw [show m = tetrahedralOrbitMin (sixTupleOf (0 : Fin 2) 1 1 0 1 1) by rfl, ← hσ,
      sum6_tetrahedralAct]
    simp [Fin.sum_univ_six]
  rcases hm with h | h | h | h | h
  · exfalso; rw [h] at hsum; simp [Fin.sum_univ_six] at hsum
  · exfalso; rw [h] at hsum; simp [Fin.sum_univ_six] at hsum
  · exact h
  · exfalso; rw [h] at hsum; simp [Fin.sum_univ_six] at hsum
  · exfalso; rw [h] at hsum; simp [Fin.sum_univ_six] at hsum

private lemma epsilonSixJ_rep {K : Type*} [Field K] (ε sε : K) {a b c d e f : Fin 2}
    (h : tetrahedralOrbitMin (sixTupleOf a b c d e f) = sixTupleOf a b c d e f) :
    epsilonSixJ ε sε a b c d e f = epsilonOrbitVal ε sε (sixTupleOf a b c d e f) := by
  rw [epsilonSixJ_def, h]

@[simp, grind =] theorem epsilonSixJ_000_000 {K : Type*} [Field K] (ε sε : K) :
    epsilonSixJ ε sε 0 0 0 0 0 0 = 1 := by
  rw [epsilonSixJ_rep ε sε orbitMin_fin2_000_000, epsilonOrbitVal_def]; simp
@[simp, grind =] theorem epsilonSixJ_000_111 {K : Type*} [Field K] (ε sε : K) :
    epsilonSixJ ε sε 0 0 0 1 1 1 = 1 / sε := by
  rw [epsilonSixJ_rep ε sε orbitMin_fin2_000_111, epsilonOrbitVal_def]
  simp [sixTupleOf_fin2_eq_iff]
@[simp, grind =] theorem epsilonSixJ_011_011 {K : Type*} [Field K] (ε sε : K) :
    epsilonSixJ ε sε 0 1 1 0 1 1 = 1 / ε := by
  rw [epsilonSixJ_rep ε sε orbitMin_fin2_011_011, epsilonOrbitVal_def]
  simp [sixTupleOf_fin2_eq_iff]
@[simp, grind =] theorem epsilonSixJ_011_111 {K : Type*} [Field K] (ε sε : K) :
    epsilonSixJ ε sε 0 1 1 1 1 1 = 1 / ε := by
  rw [epsilonSixJ_rep ε sε orbitMin_fin2_011_111, epsilonOrbitVal_def]
  simp [sixTupleOf_fin2_eq_iff]
@[simp, grind =] theorem epsilonSixJ_111_111 {K : Type*} [Field K] (ε sε : K) :
    epsilonSixJ ε sε 1 1 1 1 1 1 = -1 / ε ^ 2 := by
  rw [epsilonSixJ_rep ε sε orbitMin_fin2_111_111, epsilonOrbitVal_def]
  simp [sixTupleOf_fin2_eq_iff]

end EpsilonDefinitions

/-! ### 3. Biedenharn--Elliott verification and $TH_3 = TV_{5,0}$ bridge -/

section EpsilonBiedenharnElliott

private structure EpsElem where
  p0 : ℕ
  n0 : ℕ
  p1 : ℕ
  n1 : ℕ
  q0 : ℕ
  m0 : ℕ
  q1 : ℕ
  m1 : ℕ

private def zeroEps : EpsElem := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

private def isZeroEps (x : EpsElem) : Bool :=
  x.p0 == x.n0 && x.p1 == x.n1 && x.q0 == x.m0 && x.q1 == x.m1

private def eqEps (x y : EpsElem) : Bool :=
  x.p0 + y.n0 == x.n0 + y.p0 && x.p1 + y.n1 == x.n1 + y.p1 &&
    x.q0 + y.m0 == x.m0 + y.q0 && x.q1 + y.m1 == x.m1 + y.q1

private def addEps (x y : EpsElem) : EpsElem :=
  ⟨x.p0 + y.p0, x.n0 + y.n0, x.p1 + y.p1, x.n1 + y.n1,
   x.q0 + y.q0, x.m0 + y.m0, x.q1 + y.q1, x.m1 + y.m1⟩

private def mulEps (x y : EpsElem) : EpsElem :=
  if isZeroEps x || isZeroEps y then zeroEps
  else
    let u0p := x.p0 * y.p0 + x.n0 * y.n0 + x.p1 * y.p1 + x.n1 * y.n1
    let u0n := x.p0 * y.n0 + x.n0 * y.p0 + x.p1 * y.n1 + x.n1 * y.p1
    let u1p := x.p0 * y.p1 + x.n0 * y.n1 + x.p1 * y.p0 + x.n1 * y.n0 +
      x.p1 * y.p1 + x.n1 * y.n1
    let u1n := x.p0 * y.n1 + x.n0 * y.p1 + x.p1 * y.n0 + x.n1 * y.p0 +
      x.p1 * y.n1 + x.n1 * y.p1
    let v0p := x.q0 * y.q1 + x.m0 * y.m1 + x.q1 * y.q0 + x.m1 * y.m0 +
      x.q1 * y.q1 + x.m1 * y.m1
    let v0n := x.q0 * y.m1 + x.m0 * y.q1 + x.q1 * y.m0 + x.m1 * y.q0 +
      x.q1 * y.m1 + x.m1 * y.q1
    let v1p := x.q0 * y.q0 + x.m0 * y.m0 + x.q0 * y.q1 + x.m0 * y.m1 +
      x.q1 * y.q0 + x.m1 * y.m0 + 2 * (x.q1 * y.q1 + x.m1 * y.m1)
    let v1n := x.q0 * y.m0 + x.m0 * y.q0 + x.q0 * y.m1 + x.m0 * y.q1 +
      x.q1 * y.m0 + x.m1 * y.q0 + 2 * (x.q1 * y.m1 + x.m1 * y.q1)
    let w0p := x.p0 * y.q0 + x.n0 * y.m0 + x.q0 * y.p0 + x.m0 * y.n0 +
      x.p1 * y.q1 + x.n1 * y.m1 + x.q1 * y.p1 + x.m1 * y.n1
    let w0n := x.p0 * y.m0 + x.n0 * y.q0 + x.q0 * y.n0 + x.m0 * y.p0 +
      x.p1 * y.m1 + x.n1 * y.q1 + x.q1 * y.n1 + x.m1 * y.p1
    let w1p := x.p0 * y.q1 + x.n0 * y.m1 + x.p1 * y.q0 + x.n1 * y.m0 +
      x.p1 * y.q1 + x.n1 * y.m1 + x.q0 * y.p1 + x.m0 * y.n1 +
      x.q1 * y.p0 + x.m1 * y.n0 + x.q1 * y.p1 + x.m1 * y.n1
    let w1n := x.p0 * y.m1 + x.n0 * y.q1 + x.p1 * y.m0 + x.n1 * y.q0 +
      x.p1 * y.m1 + x.n1 * y.q1 + x.q0 * y.n1 + x.m0 * y.p1 +
      x.q1 * y.n0 + x.m1 * y.p0 + x.q1 * y.n1 + x.m1 * y.p1
    ⟨u0p + v0p, u0n + v0n, u1p + v1p, u1n + v1n, w0p, w0n, w1p, w1n⟩

private def evalEps {K : Type*} [Field K] (ε sε : K) (x : EpsElem) : K :=
  ((x.p0 : K) - x.n0) + ((x.p1 : K) - x.n1) * ε +
    (((x.q0 : K) - x.m0) + ((x.q1 : K) - x.m1) * ε) * sε

private lemma evalEps_zero {K : Type*} [Field K] (ε sε : K) : evalEps ε sε zeroEps = 0 := by
  simp [evalEps, zeroEps]

private lemma evalEps_eq_zero_of_isZeroEps {K : Type*} [Field K] (ε sε : K) {x : EpsElem}
    (h : isZeroEps x = true) : evalEps ε sε x = 0 := by
  simp only [isZeroEps, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  simp [evalEps, h0, h1, h2, h3]

private lemma evalEps_eq_of_eqEps {K : Type*} [Field K] (ε sε : K) {x y : EpsElem}
    (h : eqEps x y = true) : evalEps ε sε x = evalEps ε sε y := by
  simp only [eqEps, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  have c0 : ((x.p0 + y.n0 : ℕ) : K) = ((x.n0 + y.p0 : ℕ) : K) := congrArg Nat.cast h0
  have c1 : ((x.p1 + y.n1 : ℕ) : K) = ((x.n1 + y.p1 : ℕ) : K) := congrArg Nat.cast h1
  have c2 : ((x.q0 + y.m0 : ℕ) : K) = ((x.m0 + y.q0 : ℕ) : K) := congrArg Nat.cast h2
  have c3 : ((x.q1 + y.m1 : ℕ) : K) = ((x.m1 + y.q1 : ℕ) : K) := congrArg Nat.cast h3
  simp only [Nat.cast_add] at c0 c1 c2 c3
  simp only [evalEps]
  linear_combination c0 + ε * c1 + sε * c2 + (ε * sε) * c3

private lemma evalEps_add {K : Type*} [Field K] (ε sε : K) (x y : EpsElem) :
    evalEps ε sε (addEps x y) = evalEps ε sε x + evalEps ε sε y := by
  simp only [evalEps, addEps, Nat.cast_add]; ring

private lemma evalEps_mul {K : Type*} [Field K] {ε sε : K}
    (hε : ε ^ 2 - ε - 1 = 0) (hsε : sε ^ 2 = ε) (x y : EpsElem) :
    evalEps ε sε (mulEps x y) = evalEps ε sε x * evalEps ε sε y := by
  by_cases hzx : isZeroEps x = true
  · simp only [mulEps, hzx, Bool.true_or, ↓reduceIte, evalEps_zero]
    rw [evalEps_eq_zero_of_isZeroEps ε sε hzx, zero_mul]
  · by_cases hzy : isZeroEps y = true
    · simp only [mulEps, hzx, hzy, Bool.or_true, ↓reduceIte, evalEps_zero]
      rw [evalEps_eq_zero_of_isZeroEps ε sε hzy, mul_zero]
    · rw [Bool.not_eq_true] at hzx hzy
      simp only [mulEps, hzx, hzy, Bool.or_self, Bool.false_eq_true, ↓reduceIte, evalEps,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring_nf; rw [hsε]; ring_nf
      rw [show ε ^ 2 = ε + 1 by linear_combination hε]; ring_nf
      rw [show ε ^ 3 = 2 * ε + 1 by linear_combination (ε + 1) * hε]; ring

private def tEpsFast (a b c d e f : Fin 2) : EpsElem :=
  if adm2Fin2 a b c && adm2Fin2 c d e && adm2Fin2 e f a && adm2Fin2 b d f then
    match a.1 + b.1 + c.1 + d.1 + e.1 + f.1 with
    | 0 => ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
    | 3 => ⟨0, 0, 0, 0, 0, 1, 1, 0⟩
    | 4 => ⟨0, 1, 1, 0, 0, 0, 0, 0⟩
    | 5 => ⟨0, 1, 1, 0, 0, 0, 0, 0⟩
    | _ => ⟨0, 2, 1, 0, 0, 0, 0, 0⟩
  else zeroEps

private lemma isTetrahedrallySymmetric_tEpsFast : IsTetrahedrallySymmetric tEpsFast := by
  refine isTetrahedrallySymmetric_iff.mpr ⟨fun a b c d e f ↦ ?_, fun a b c d e f ↦ ?_,
    fun a b c d e f ↦ ?_⟩
  · have hadm : (adm2Fin2 a c b && adm2Fin2 b d f && adm2Fin2 f e a && adm2Fin2 c d e) =
        (adm2Fin2 a b c && adm2Fin2 c d e && adm2Fin2 e f a && adm2Fin2 b d f) :=
      Bool.eq_iff_iff.mpr (by
        simp only [adm2_eq_iff]; exact isAdmissibleTetrahedron_swap23_iff)
    have hsum : a.1 + c.1 + b.1 + d.1 + f.1 + e.1 = a.1 + b.1 + c.1 + d.1 + e.1 + f.1 := by omega
    simp only [tEpsFast, hadm, hsum]
  · have hadm : (adm2Fin2 c b a && adm2Fin2 a f e && adm2Fin2 e d c && adm2Fin2 b f d) =
        (adm2Fin2 a b c && adm2Fin2 c d e && adm2Fin2 e f a && adm2Fin2 b d f) :=
      Bool.eq_iff_iff.mpr (by
        simp only [adm2_eq_iff]; exact isAdmissibleTetrahedron_swap13_iff)
    have hsum : c.1 + b.1 + a.1 + f.1 + e.1 + d.1 = a.1 + b.1 + c.1 + d.1 + e.1 + f.1 := by omega
    simp only [tEpsFast, hadm, hsum]
  · have hadm : (adm2Fin2 a f e && adm2Fin2 e d c && adm2Fin2 c b a && adm2Fin2 f d b) =
        (adm2Fin2 a b c && adm2Fin2 c d e && adm2Fin2 e f a && adm2Fin2 b d f) :=
      Bool.eq_iff_iff.mpr (by
        simp only [adm2_eq_iff]; exact isAdmissibleTetrahedron_flip23_iff)
    have hsum : a.1 + f.1 + e.1 + d.1 + c.1 + b.1 = a.1 + b.1 + c.1 + d.1 + e.1 + f.1 := by omega
    simp only [tEpsFast, hadm, hsum]

private lemma evalEps_tEpsFast {K : Type*} [Field K] {ε sε : K}
    (hε : ε ^ 2 - ε - 1 = 0) (hsε : sε ^ 2 = ε) (a b c d e f : Fin 2) :
    evalEps ε sε (tEpsFast a b c d e f) = epsilonSixJ ε sε a b c d e f := by
  have hε0 : ε ≠ 0 := fun h ↦ by rw [h] at hε; norm_num at hε
  have hsε0 : sε ≠ 0 := fun h ↦ hε0 (by rw [← hsε, h]; norm_num)
  have hinv1 : -1 + ε = 1 / ε := by rw [eq_div_iff hε0]; linear_combination hε
  have hinv2 : -2 + ε = -1 / ε ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hε0)]; linear_combination (ε - 1) * hε
  have hinvs : (-1 + ε) * sε = 1 / sε := by
    rw [eq_div_iff hsε0]; linear_combination hε + (-1 + ε) * hsε
  by_cases hadm : IsAdmissibleTetrahedron 5 (2 * a.1) (2 * b.1) (2 * c.1)
      (2 * d.1) (2 * e.1) (2 * f.1)
  · have h1 := isTetrahedrallySymmetric_tEpsFast.applySixTuple_tetrahedralOrbitMin
      (sixTupleOf a b c d e f)
    have h2 := (isTetrahedrallySymmetric_epsilonSixJ ε sε).applySixTuple_tetrahedralOrbitMin
      (sixTupleOf a b c d e f)
    simp only [applySixTuple_sixTupleOf] at h1 h2
    rw [← h1, ← h2]
    have hm_rep := isFiveEvenOrbitRep_of_adm hadm
    rw [applySixTuple_def, applySixTuple_def]
    generalize tetrahedralOrbitMin (sixTupleOf a b c d e f) = m at hm_rep ⊢
    rcases hm_rep with rfl | rfl | rfl | rfl | rfl
    · simp [tEpsFast, evalEps, adm2Fin2]
    · simp only [sixTupleOf_zero, sixTupleOf_one, sixTupleOf_two, sixTupleOf_three,
        sixTupleOf_four, sixTupleOf_five, epsilonSixJ_000_111]
      rw [tEpsFast, show (adm2Fin2 0 0 0 && adm2Fin2 0 1 1 &&
        adm2Fin2 1 1 0 && adm2Fin2 0 1 1) = true by decide]
      simp [evalEps, hinvs]
    · simp only [sixTupleOf_zero, sixTupleOf_one, sixTupleOf_two, sixTupleOf_three,
        sixTupleOf_four, sixTupleOf_five, epsilonSixJ_011_011]
      rw [tEpsFast, show (adm2Fin2 0 1 1 && adm2Fin2 1 0 1 &&
        adm2Fin2 1 1 0 && adm2Fin2 1 0 1) = true by decide]
      simp [evalEps, hinv1]
    · simp only [sixTupleOf_zero, sixTupleOf_one, sixTupleOf_two, sixTupleOf_three,
        sixTupleOf_four, sixTupleOf_five, epsilonSixJ_011_111]
      rw [tEpsFast, show (adm2Fin2 0 1 1 && adm2Fin2 1 1 1 &&
        adm2Fin2 1 1 0 && adm2Fin2 1 1 1) = true by decide]
      simp [evalEps, hinv1]
    · simp only [sixTupleOf_zero, sixTupleOf_one, sixTupleOf_two, sixTupleOf_three,
        sixTupleOf_four, sixTupleOf_five, epsilonSixJ_111_111]
      rw [tEpsFast, show (adm2Fin2 1 1 1 && adm2Fin2 1 1 1 &&
        adm2Fin2 1 1 1 && adm2Fin2 1 1 1) = true by decide]
      simp [evalEps, hinv2]
  · have hadm_f : (adm2Fin2 a b c && adm2Fin2 c d e && adm2Fin2 e f a && adm2Fin2 b d f) = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hadm ((adm2_eq_iff a b c d e f).mp ht)
    rw [tEpsFast]
    simp only [hadm_f, Bool.false_eq_true, ↓reduceIte, evalEps_zero]
    exact (epsilonSixJ_eq_zero_of_not ε sε hadm).symm

private def wEpsFast (z : Fin 2) : EpsElem :=
  if z == 0 then ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ else ⟨0, 0, 1, 0, 0, 0, 0, 0⟩

private def lhsBE_Eps (i j k l m n l' m' n' : Fin 2) : EpsElem :=
  mulEps (tEpsFast i j k l m n) (tEpsFast i j k l' m' n')

private def rhsBE_Eps (i j k l m n l' m' n' : Fin 2) : EpsElem :=
  let s (z : Fin 2) := mulEps (mulEps (mulEps (wEpsFast z) (tEpsFast i m n z n' m'))
    (tEpsFast j l n z n' l')) (tEpsFast k l m z m' l')
  addEps (s 0) (s 1)

private def goodApexFin2 (i j k : Fin 2) : List (Fin 2 × Fin 2 × Fin 2) :=
  (List.finRange 2).flatMap fun l ↦
    (List.finRange 2).flatMap fun m ↦
      (List.finRange 2).filterMap fun n ↦
        if adm2Fin2 k l m && adm2Fin2 m n i && adm2Fin2 j l n then some (l, m, n) else none

private def beCheckEpsIJK (i j k : Fin 2) : Bool :=
  let g := goodApexFin2 i j k
  g.all fun (l, m, n) ↦ g.all fun (l', m', n') ↦
    eqEps (lhsBE_Eps i j k l m n l' m' n') (rhsBE_Eps i j k l m n l' m' n')

private lemma goodApex2_all : ([(0,0,0), (0,0,1), (0,1,1), (1,1,1)] :
      List (Fin 2 × Fin 2 × Fin 2)).all
    (fun t ↦ (List.finRange 2).all fun l ↦ (List.finRange 2).all fun m ↦
      (List.finRange 2).all fun n ↦
        if adm2Fin2 t.2.2 l m && adm2Fin2 m n t.1 && adm2Fin2 t.2.1 l n then
          (l, m, n) ∈ goodApexFin2 t.1 t.2.1 t.2.2
        else true) = true := by decide

private lemma beCheckEps_000 : beCheckEpsIJK 0 0 0 = true := by decide
private lemma beCheckEps_001 : beCheckEpsIJK 0 0 1 = true := by decide
private lemma beCheckEps_011 : beCheckEpsIJK 0 1 1 = true := by decide
private lemma beCheckEps_111 : beCheckEpsIJK 1 1 1 = true := by decide

/-- **Section 1 ($\varepsilon$-invariant `TH_3`)**: over any field `K`, for any root `ε` of
`x ^ 2 - x - 1 = 0` and any `sε : K` with `sε ^ 2 = ε`, `(epsilonWeight ε, epsilonSixJ ε sε)` is
a Turaev--Viro type $6j$-system on `Fin 2`. -/
theorem isTuraevViroSystem_epsilonSixJ {K : Type*} [Field K] {ε sε : K}
    (hε : ε ^ 2 - ε - 1 = 0) (hsε : sε ^ 2 = ε) :
    IsTuraevViroSystem (epsilonWeight ε) (epsilonSixJ ε sε) := by
  refine (isTuraevViroSystem_def _ _).mpr ⟨isTetrahedrallySymmetric_epsilonSixJ ε sε, ?_⟩
  have hw_eval : ∀ z : Fin 2, evalEps ε sε (wEpsFast z) = epsilonWeight ε z := fun z ↦ by
    rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) z with rfl | rfl <;>
      simp [wEpsFast, evalEps]
  refine isBiedenharnElliott_of_reduced (isTetrahedrallySymmetric_epsilonSixJ ε sε)
    (Adm := fun a b c : Fin 2 ↦ IsAdmissibleTriple 5 (2 * a.1) (2 * b.1) (2 * c.1))
    (fun a b c h ↦ h.swap12) (fun a b c h ↦ h.swap23)
    (fun a b c d e f h ↦ epsilonSixJ_eq_zero_of_not ε sε fun hadm ↦
      h ((isAdmissibleTetrahedron_def 5 (2 * a.1) (2 * b.1) (2 * c.1)
        (2 * d.1) (2 * e.1) (2 * f.1)).mp hadm).1) ?_
  intro i j k l m n l' m' n' hij hjk _ h1 h2 h3 h4 h5 h6
  have h1b := (adm2Fin2_eq_true_iff k l m).mpr h1
  have h2b := (adm2Fin2_eq_true_iff m n i).mpr h2
  have h3b := (adm2Fin2_eq_true_iff j l n).mpr h3
  have h4b := (adm2Fin2_eq_true_iff k l' m').mpr h4
  have h5b := (adm2Fin2_eq_true_iff m' n' i).mpr h5
  have h6b := (adm2Fin2_eq_true_iff j l' n').mpr h6
  have hsorted : (i, j, k) ∈ ([(0,0,0), (0,0,1), (0,1,1), (1,1,1)] :
      List (Fin 2 × Fin 2 × Fin 2)) := by
    rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) i with rfl | rfl <;>
      rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) j with rfl | rfl <;>
      rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) k with rfl | rfl <;> simp at hij hjk ⊢
  have hgood := List.all_eq_true.mp goodApex2_all (i, j, k) hsorted
  have mem_of {x y z : Fin 2} (hx : adm2Fin2 k x y = true) (hy : adm2Fin2 y z i = true)
      (hz : adm2Fin2 j x z = true) : (x, y, z) ∈ goodApexFin2 i j k := by
    have s1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hgood
      x (List.mem_finRange x)) y (List.mem_finRange y)) z (List.mem_finRange z)
    simpa [hx, hy, hz] using s1
  have hbe : beCheckEpsIJK i j k = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsorted
    rcases hsorted with h | h | h | h
    · rw [Prod.ext_iff] at h; rcases h with ⟨rfl, h'⟩
      rw [Prod.ext_iff] at h'; rcases h' with ⟨rfl, rfl⟩; exact beCheckEps_000
    · rw [Prod.ext_iff] at h; rcases h with ⟨rfl, h'⟩
      rw [Prod.ext_iff] at h'; rcases h' with ⟨rfl, rfl⟩; exact beCheckEps_001
    · rw [Prod.ext_iff] at h; rcases h with ⟨rfl, h'⟩
      rw [Prod.ext_iff] at h'; rcases h' with ⟨rfl, rfl⟩; exact beCheckEps_011
    · rw [Prod.ext_iff] at h; rcases h with ⟨rfl, h'⟩
      rw [Prod.ext_iff] at h'; rcases h' with ⟨rfl, rfl⟩; exact beCheckEps_111
  have hgb := List.all_eq_true.mp (List.all_eq_true.mp hbe (l, m, n) (mem_of h1b h2b h3b))
    (l', m', n') (mem_of h4b h5b h6b)
  have hev := evalEps_eq_of_eqEps ε sε hgb
  simpa only [lhsBE_Eps, rhsBE_Eps, evalEps_add, evalEps_mul hε hsε, hw_eval,
    evalEps_tEpsFast hε hsε, biedenharnElliottLHS_def, biedenharnElliottRHS_def,
    Fin.sum_univ_two] using hev

/-- Canonical complex single-radical $\varepsilon$-invariant $6j$-symbols on `Fin 2`. -/
noncomputable def epsilonSixJC (ε : ℝ) (a b c d e f : Fin 2) : ℂ :=
  epsilonSixJ (ε : ℂ) (realComplexSqrt ε) a b c d e f

/-- Unfolding identity for `epsilonSixJC`. -/
theorem epsilonSixJC_def (ε : ℝ) (a b c d e f : Fin 2) :
    epsilonSixJC ε a b c d e f = epsilonSixJ (ε : ℂ) (realComplexSqrt ε) a b c d e f := by rfl

/-- Homologically trivial zero-extension of `(epsilonWeight ε, epsilonSixJ ε sε)` to `Fin 4`. -/
theorem isTuraevViroSystem_homologicallyTrivial_epsilonSixJ {K : Type*} [Field K] {ε sε : K}
    (hε : ε ^ 2 - ε - 1 = 0) (hsε : sε ^ 2 = ε) :
    IsTuraevViroSystem (homologicallyTrivialWeight (epsilonWeight ε))
      (homologicallyTrivialSixJ (epsilonSixJ ε sε)) :=
  isTuraevViroSystem_homologicallyTrivial_iff.mpr (isTuraevViroSystem_epsilonSixJ hε hsε)

/-- Complex intended-domain witness for the $\varepsilon$-invariant at the golden ratio
$\varepsilon = (1 + \sqrt{5}) / 2$. -/
theorem isTuraevViroSystem_epsilonSixJC_golden :
    let ε : ℝ := (1 + Real.sqrt 5) / 2
    IsTuraevViroSystem (epsilonWeight (ε : ℂ)) (epsilonSixJC ε) := by
  intro ε
  have hε : (ε : ℂ) ^ 2 - (ε : ℂ) - 1 = 0 := by
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hr : ε ^ 2 - ε - 1 = 0 := by dsimp [ε]; linear_combination hsq / 4
    exact_mod_cast hr
  exact isTuraevViroSystem_epsilonSixJ hε (sq_realComplexSqrt ε)

/-- Over any field `K` with `IsPrimitiveRoot (q ^ 2) 5`, `evenRacahSixJAlg 5 q s` coincides with
`epsilonSixJ ([3]_q) (-s 3)`. -/
theorem evenRacahSixJAlg_five_eq_epsilonSixJ {K : Type*} [Field K] {q : K} {s : ℕ → K}
    (hq : IsPrimitiveRoot (q ^ 2) 5) (hs1 : s 1 = 1)
    (hs : ∀ k, 0 < k → k < 5 → s k ^ 2 = quantumInteger q k) (a b c d e f : Fin 2) :
    evenRacahSixJAlg 5 q s a.1 b.1 c.1 d.1 e.1 f.1 =
      epsilonSixJ (quantumInteger q 3) (-s 3) a b c d e f := by
  by_cases hadm : IsAdmissibleTetrahedron 5 (2 * a.1) (2 * b.1) (2 * c.1)
      (2 * d.1) (2 * e.1) (2 * f.1)
  · have hd := sub_inv_ne_zero_of_isPrimitiveRoot_sq hq (by decide : 2 ≤ 5)
    have hq0 := ne_zero_of_isPrimitiveRoot_sq hq (by decide : 2 ≤ 5)
    have hne : ∀ k : ℕ, 0 < k → k < 5 → quantumInteger q k ≠ 0 := fun k hk0 hk5 ↦ by
      have hf := quantumFactorial_ne_zero_of_isPrimitiveRoot_sq hq hk5
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
      rw [quantumFactorial_succ] at hf; exact right_ne_zero_of_mul hf
    have h2 : quantumInteger q 2 ≠ 0 := hne 2 (by decide) (by decide)
    have h3 : quantumInteger q 3 ≠ 0 := hne 3 (by decide) (by decide)
    have h4 : quantumInteger q 4 ≠ 0 := hne 4 (by decide) (by decide)
    have sq2 : s 2 ^ 2 = quantumInteger q 2 := hs 2 (by decide) (by decide)
    have sq3 : s 3 ^ 2 = quantumInteger q 3 := hs 3 (by decide) (by decide)
    have sq4 : s 4 ^ 2 = quantumInteger q 4 := hs 4 (by decide) (by decide)
    have sq4_3 : s 3 ^ 4 = quantumInteger q 3 ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq3]
    have sq4_2 : s 2 ^ 4 = quantumInteger q 2 ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq2]
    have sq4_4 : s 4 ^ 4 = quantumInteger q 4 ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq4]
    have s2ne : s 2 ≠ 0 := fun h ↦ h2 (by rw [← sq2, h]; norm_num)
    have s3ne : s 3 ≠ 0 := fun h ↦ h3 (by rw [← sq3, h]; norm_num)
    have s4ne : s 4 ≠ 0 := fun h ↦ h4 (by rw [← sq4, h]; norm_num)
    have hrel32 : quantumInteger q 2 = -(q ^ 5) * quantumInteger q 3 := by
      rcases pow_eq_one_or_neg_one_of_isPrimitiveRoot_sq hq with hq5 | hq5
      · have h := quantumInteger_sub_of_pow_eq_one hq0 hq5 3
        rw [show ((5 : ℕ) : ℤ) - 3 = 2 by norm_num] at h
        rw [hq5, neg_one_mul, ← h]
      · have h := quantumInteger_sub_of_pow_eq_neg_one hq0 hq5 3
        rw [show ((5 : ℕ) : ℤ) - 3 = 2 by norm_num] at h
        rw [hq5, neg_neg, one_mul, ← h]
    have hrel4 : quantumInteger q 4 = -(q ^ 5) := by
      rcases pow_eq_one_or_neg_one_of_isPrimitiveRoot_sq hq with hq5 | hq5
      · have h := quantumInteger_sub_of_pow_eq_one hq0 hq5 1
        rw [show ((5 : ℕ) : ℤ) - 1 = 4 by norm_num, quantumInteger_one hd] at h
        rw [hq5, h]
      · have h := quantumInteger_sub_of_pow_eq_neg_one hq0 hq5 1
        rw [show ((5 : ℕ) : ℤ) - 1 = 4 by norm_num, quantumInteger_one hd] at h
        rw [hq5, neg_neg, h]
    have hε : (q ^ 5) ^ 2 = 1 := by
      rw [← pow_mul, show 5 * 2 = 2 * 5 by rfl, pow_mul]; exact hq.pow_eq_one
    have hf5 : quantumFactorial q 5 = 0 := by
      rw [quantumFactorial_succ, show ((4 : ℕ) : ℤ) + 1 = ((5 : ℕ) : ℤ) by norm_num,
        quantumInteger_self_of_isPrimitiveRoot_sq hq, mul_zero]
    have hf0 : quantumFactorial q 0 = 1 := quantumFactorial_zero q
    have hf1 : quantumFactorial q 1 = 1 := by rw [quantumFactorial_one, quantumInteger_one hd]
    have hf2 : quantumFactorial q 2 = quantumInteger q 2 := by
      rw [quantumFactorial_succ, hf1, one_mul]; rfl
    have hf3 : quantumFactorial q 3 = quantumInteger q 2 * quantumInteger q 3 := by
      rw [quantumFactorial_succ, hf2]; rfl
    have hf4 : quantumFactorial q 4 =
        quantumInteger q 2 * quantumInteger q 3 * quantumInteger q 4 := by
      rw [quantumFactorial_succ, hf3]; rfl
    have hs0 : quantumFactorialSqrt s 0 = 1 := quantumFactorialSqrt_zero s
    have hs1' : quantumFactorialSqrt s 1 = 1 := by rw [quantumFactorialSqrt_one, hs1]
    have hs2' : quantumFactorialSqrt s 2 = s 2 := by rw [quantumFactorialSqrt_succ, hs1', one_mul]
    have hs3' : quantumFactorialSqrt s 3 = s 2 * s 3 := by rw [quantumFactorialSqrt_succ, hs2']
    have hs4' : quantumFactorialSqrt s 4 = s 2 * s 3 * s 4 := by
      rw [quantumFactorialSqrt_succ, hs3']
    have hSym1 : IsTetrahedrallySymmetric
        (fun a b c d e f : Fin 2 ↦ evenRacahSixJAlg 5 q s a.1 b.1 c.1 d.1 e.1 f.1) :=
      isTetrahedrallySymmetric_iff.mpr
        ⟨fun _ _ _ _ _ _ ↦ evenRacahSixJAlg_swap23 _ _ _ _ _ _ _ _ _,
         fun _ _ _ _ _ _ ↦ evenRacahSixJAlg_swap13 _ _ _ _ _ _ _ _ _,
         fun _ _ _ _ _ _ ↦ evenRacahSixJAlg_flip23 _ _ _ _ _ _ _ _ _⟩
    have hSym2 := isTetrahedrallySymmetric_epsilonSixJ (quantumInteger q 3) (-s 3)
    have h1 := hSym1.applySixTuple_tetrahedralOrbitMin (sixTupleOf a b c d e f)
    have h2' := hSym2.applySixTuple_tetrahedralOrbitMin (sixTupleOf a b c d e f)
    simp only [applySixTuple_sixTupleOf] at h1 h2'
    rw [← h1, ← h2']
    have hm_rep := isFiveEvenOrbitRep_of_adm hadm
    rw [applySixTuple_def, applySixTuple_def, epsilonSixJ_def, sixTupleOf_eta,
      tetrahedralOrbitMin_idem]
    generalize tetrahedralOrbitMin (sixTupleOf a b c d e f) = m at hm_rep ⊢
    rcases hm_rep with rfl | rfl | rfl | rfl | rfl
    all_goals
      rw [evenRacahSixJAlg_def, epsilonOrbitVal_def]
      simp only [sixTupleOf_zero, sixTupleOf_one, sixTupleOf_two, sixTupleOf_three,
        sixTupleOf_four, sixTupleOf_five, Fin.val_zero, Fin.val_one, isAdmissibleTetrahedron_def,
        isAdmissibleTriple_two_mul_iff, racahAlpha_def, racahBeta_def, racahDeltaAlg_def,
        racahSumTerm_def, sixTupleOf_fin2_eq_iff, ↓reduceIte]
      norm_num [Finset.sum_Icc_succ_top, hf0, hf1, hf2, hf3, hf4, hf5,
        hs0, hs1', hs2', hs3', hs4']
    · field_simp [s3ne]; exact sq3.symm
    · field_simp [h3]; exact sq4_3.symm
    · field_simp [h3, s2ne, s3ne, s4ne]; rw [sq2, sq4, sq4_3]
    · field_simp [h2, h3, h4, s2ne, s3ne, s4ne]
      rw [sq4_4, sq4_3, sq4_2, hrel32, hrel4]
      have hq10 : q ^ 10 = 1 := by rw [show 10 = 5 * 2 by rfl, pow_mul, hε]
      have hq20 : q ^ 20 = 1 := by rw [show 20 = 10 * 2 by rfl, pow_mul, hq10, one_pow]
      ring_nf; rw [hq10, hq20]
  · rw [evenRacahSixJAlg_eq_zero_of_not q s hadm,
      epsilonSixJ_eq_zero_of_not (quantumInteger q 3) (-s 3) hadm]

/-- At `q = turaevViroRoot 5 = exp(π i / 5)`, `racahSixJ 5 (turaevViroRoot 5)` on even colours
agrees with `epsilonSixJ (quantumInteger (turaevViroRoot 5) 3) (-realComplexSqrt
(quantumInteger (turaevViroRoot 5) 3).re)`, where `[3]_{turaevViroRoot 5} = (1 + √5) / 2`. -/
theorem racahSixJ_five_turaevViroRoot_eq_epsilonSixJ (a b c d e f : Fin 2) :
    racahSixJ 5 (turaevViroRoot 5) (2 * a.1) (2 * b.1) (2 * c.1) (2 * d.1) (2 * e.1) (2 * f.1) =
      epsilonSixJ (quantumInteger (turaevViroRoot 5) 3)
        (-realComplexSqrt (quantumInteger (turaevViroRoot 5) 3).re) a b c d e f := by
  have hqNorm : ‖turaevViroRoot 5‖ = 1 := norm_turaevViroRoot 5
  have hqPrim : IsPrimitiveRoot (turaevViroRoot 5 ^ 2) 5 :=
    isPrimitiveRoot_turaevViroRoot_sq (by decide : 2 ≤ 5)
  have hpos : ∀ k : ℕ, 0 < k → k < 5 → 0 < (quantumInteger (turaevViroRoot 5) k).re :=
    @quantumInteger_turaevViroRoot_re_pos 5
  have hd := sub_inv_ne_zero_turaevViroRoot (by decide : 2 ≤ 5)
  have hs1 : realComplexSqrt (quantumInteger (turaevViroRoot 5) 1).re = 1 := by
    simp [quantumInteger_one hd]
  have hs : ∀ k : ℕ, 0 < k → k < 5 →
      realComplexSqrt (quantumInteger (turaevViroRoot 5) k).re ^ 2 =
        quantumInteger (turaevViroRoot 5) k := fun k _ _ ↦ by
    rw [sq_realComplexSqrt, ofReal_re_quantumInteger_of_norm_eq_one hqNorm]
  rw [racahSixJ_eq_racahSixJAlg_of_pos hqNorm hpos,
    racahSixJAlg_two_mul_eq_evenRacahSixJAlg 5 _ Complex.I_sq,
    evenRacahSixJAlg_five_eq_epsilonSixJ hqPrim hs1 hs]
  rfl

/-- `(evenWeight ..., evenSixJ (racahSixJ 5 (turaevViroRoot 5)))` is a genuine `IsTuraevViroSystem`
on `Fin 2`. -/
theorem isTuraevViroSystem_evenSixJ_racahSixJ_five :
    IsTuraevViroSystem
      (evenWeight (fun i : Fin (2 * 2) ↦ turaevViroWeight (turaevViroRoot 5) i.1))
      (evenSixJ (fun a b c d e f : Fin (2 * 2) ↦
        racahSixJ 5 (turaevViroRoot 5) a.1 b.1 c.1 d.1 e.1 f.1)) := by
  have hqNorm : ‖turaevViroRoot 5‖ = 1 := norm_turaevViroRoot 5
  have hqPrim : IsPrimitiveRoot (turaevViroRoot 5 ^ 2) 5 :=
    isPrimitiveRoot_turaevViroRoot_sq (by decide : 2 ≤ 5)
  have hd := sub_inv_ne_zero_turaevViroRoot (by decide : 2 ≤ 5)
  have h3_poly : aeval (quantumInteger (turaevViroRoot 5) 3) (homologicallyTrivialPoly 3) = 0 :=
    aeval_quantumInteger_three_homologicallyTrivialPoly (by decide : 2 ≤ 3)
      (by rw [show 2 * (2 * 3 - 1) = 10 by rfl, show 10 = 2 * 5 by rfl]
          exact turaevViroRoot_pow_two_mul (by decide))
      (fun h ↦ hqPrim.ne_one (by decide) (by simp [h]))
      (fun h ↦ hqPrim.ne_one (by decide) (by simp [h]))
  rw [homologicallyTrivialPoly_three, map_sub, map_sub, map_pow, aeval_X, map_one] at h3_poly
  have hw : evenWeight (fun i : Fin (2 * 2) ↦ turaevViroWeight (turaevViroRoot 5) i.1) =
      epsilonWeight (quantumInteger (turaevViroRoot 5) 3) := by
    ext a
    rw [evenWeight_apply, val_evenFinEmbed, turaevViroWeight_two_mul]
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) a with rfl | rfl
    · simp [quantumInteger_one hd]
    · simp
  have hT : evenSixJ (fun a b c d e f : Fin (2 * 2) ↦
        racahSixJ 5 (turaevViroRoot 5) a.1 b.1 c.1 d.1 e.1 f.1) =
      epsilonSixJ (quantumInteger (turaevViroRoot 5) 3)
        (-realComplexSqrt (quantumInteger (turaevViroRoot 5) 3).re) := by
    ext a b c d e f
    simp only [evenSixJ_apply, val_evenFinEmbed]
    exact racahSixJ_five_turaevViroRoot_eq_epsilonSixJ a b c d e f
  have hs3 : (-realComplexSqrt (quantumInteger (turaevViroRoot 5) 3).re) ^ 2 =
      quantumInteger (turaevViroRoot 5) 3 := by
    rw [neg_sq, sq_realComplexSqrt, ofReal_re_quantumInteger_of_norm_eq_one hqNorm]
  rw [hw, hT]
  exact isTuraevViroSystem_epsilonSixJ h3_poly hs3

end EpsilonBiedenharnElliott

end Papers.arxiv_2310_05802
