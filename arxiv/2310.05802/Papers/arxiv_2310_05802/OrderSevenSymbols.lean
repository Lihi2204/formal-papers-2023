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

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Order-7 Homologically Trivial Weights and Racah–Wigner $6j$-Symbol Table

This module formalizes Section 2 of Philipp G. Korablev, *Homologically trivial part of the
Turaev -- Viro invariant order 7* (`arXiv:2310.05802v1`), establishing the explicit colour weights
and 17 nonzero tetrahedral $6j$-symbol orbits for $TV_{7,0}$ in terms of quantum integers $[n]_7$
and verifying their exact coincidence with the Racah–Wigner quantum $6j$-symbols (both in full
factorwise-root generality over any field `K` with `IsPrimitiveRoot (q ^ 2) 7` and in the
single-radical complex positive chamber, in particular at `turaevViroRoot 7 = exp(π i / 7)`).

## Main declarations

* `Papers.arxiv_2310_05802.tv70Weight`, `Papers.arxiv_2310_05802.tv70Weight_zero`,
  `Papers.arxiv_2310_05802.tv70Weight_two`, `Papers.arxiv_2310_05802.tv70Weight_four`,
  `Papers.arxiv_2310_05802.tv70Weight_eq_zero_of_odd`: homologically trivial order-7 colour
  weights on `Fin 6` ($w_0 = 1$, $w_2 = [3]_7$, $w_4 = [5]_7$, odd weights zero).
* `Papers.arxiv_2310_05802.findOrbitMin`,
  `Papers.arxiv_2310_05802.tetrahedralOrbitMin_eq_findOrbitMin`: computable
  `Equiv.Perm (Fin 4)` lexicographic orbit minimum on `Fin 6 → Fin 3`.
* `Papers.arxiv_2310_05802.tv70OrbitValAlg`, `Papers.arxiv_2310_05802.tv70TableSixJAlg`:
  factorwise-root 17-orbit $6j$-symbol table on `Fin 3` over any field `K`, invariant under
  `Equiv.Perm (Fin 4)`.
* `Papers.arxiv_2310_05802.tv70OrbitVal`, `Papers.arxiv_2310_05802.tv70TableSixJ`: literal
  single-radical complex 17-orbit $6j$-symbol table from Section 2 (`realComplexSqrt`).
* `Papers.arxiv_2310_05802.IsSevenEvenOrbitRep`,
  `Papers.arxiv_2310_05802.tetrahedralOrbitMin_eq_self_of_isSevenEvenOrbitRep`,
  `Papers.arxiv_2310_05802.isAdmissibleTetrahedron_two_mul_fin3_iff`: complete orbit-minimum
  characterization of the 17 nonzero even-colour 7-admissible orbits.
* `Papers.arxiv_2310_05802.evenRacahSixJAlg_seven_eq_tv70TableSixJAlg`,
  `Papers.arxiv_2310_05802.racahSixJAlg_seven_two_mul_eq_tv70TableSixJAlg`: exact identification
  of the even-colour algebraic Racah–Wigner $6j$-symbols at order 7 with `tv70TableSixJAlg` over
  any field `K`.
* `Papers.arxiv_2310_05802.tv70TableSixJ_eq_tv70TableSixJAlg_of_pos`,
  `Papers.arxiv_2310_05802.racahSixJ_seven_eq_tv70TableSixJ_of_pos`,
  `Papers.arxiv_2310_05802.racahSixJ_seven_turaevViroRoot_eq_tv70TableSixJ`: positive-chamber
  agreement between single-radical `racahSixJ 7 q` and `tv70TableSixJ q` (and homologically
  trivial zero-extension on `Fin 6`).

## Source correspondence

* Section 2 (`lines 124–149`, ): `tv70Weight`, `tv70TableSixJAlg`,
  `tv70TableSixJ`, `evenRacahSixJAlg_seven_eq_tv70TableSixJAlg`,
  `racahSixJ_seven_eq_tv70TableSixJ_of_pos`, `racahSixJ_seven_turaevViroRoot_eq_tv70TableSixJ`.

## Formalization Notes

See `README.md#formalization-notes` for the square-root branch restriction when `[k]_q < 0`
or `q ^ 7 = 1` in the single-radical formulas of  and for the index
typo in the recalled formula for $\Delta(i, j, k)$.
-/

public section

open scoped BigOperators
open PaperLib.TuraevViro TauCeti

namespace Papers.arxiv_2310_05802

/-! ### 1. Homologically trivial order-7 colour weights -/

section OrderSevenWeights

variable {K : Type*} [Field K]

/-- Order-7 homologically trivial colour weights `w_i` on `C_7 = Fin 6`: `w_{2a} = [2a + 1]_q`
and `w_i = 0` for odd `i`. -/
noncomputable def tv70Weight (q : K) : Fin 6 → K :=
  homologicallyTrivialWeight (fun a : Fin 3 ↦ turaevViroWeight q (2 * a.1))

/-- Unfolding identity for `tv70Weight`. -/
theorem tv70Weight_def (q : K) (i : Fin 6) :
    tv70Weight q i =
      homologicallyTrivialWeight (fun a : Fin 3 ↦ turaevViroWeight q (2 * a.1)) i := by rfl

/-- Evaluation of `tv70Weight` on even-embedded colours `evenFinEmbed a`. -/
@[simp, grind =]
theorem tv70Weight_evenFinEmbed (q : K) (a : Fin 3) :
    tv70Weight q (evenFinEmbed a) = quantumInteger q (2 * (a.1 : ℤ) + 1) := by
  rw [tv70Weight_def, homologicallyTrivialWeight_evenFinEmbed, turaevViroWeight_two_mul]

/-- Colour weight `w_0 = 1` when `q - q⁻¹ ≠ 0`. -/
@[simp, grind =]
theorem tv70Weight_zero {q : K} (hq : q - q⁻¹ ≠ 0) : tv70Weight q 0 = 1 := by
  have h0 : (0 : Fin 6) = evenFinEmbed (0 : Fin 3) := Fin.ext (by simp [val_evenFinEmbed])
  rw [h0, tv70Weight_evenFinEmbed]; simpa using quantumInteger_one hq

/-- Colour weight `w_2 = [3]_q`. -/
@[simp, grind =]
theorem tv70Weight_two (q : K) : tv70Weight q 2 = quantumInteger q 3 := by
  have h2 : (2 : Fin 6) = evenFinEmbed (1 : Fin 3) := Fin.ext (by simp [val_evenFinEmbed])
  rw [h2, tv70Weight_evenFinEmbed]; norm_num

/-- Colour weight `w_4 = [5]_q`. -/
@[simp, grind =]
theorem tv70Weight_four (q : K) : tv70Weight q 4 = quantumInteger q 5 := by
  have h4 : (4 : Fin 6) = evenFinEmbed (2 : Fin 3) := Fin.ext (by simp [val_evenFinEmbed])
  rw [h4, tv70Weight_evenFinEmbed]; norm_num

/-- Odd-index weights `w_1, w_3, w_5` vanish in the homologically trivial part `TV_{7,0}`. -/
theorem tv70Weight_eq_zero_of_odd (q : K) {i : Fin 6} (hi : ¬ Even i.1) : tv70Weight q i = 0 :=
  homologicallyTrivialWeight_eq_zero_of_not_even _ hi

@[simp, grind =] theorem tv70Weight_one (q : K) : tv70Weight q 1 = 0 :=
  tv70Weight_eq_zero_of_odd q (by decide)

@[simp, grind =] theorem tv70Weight_three (q : K) : tv70Weight q 3 = 0 :=
  tv70Weight_eq_zero_of_odd q (by decide)

@[simp, grind =] theorem tv70Weight_five (q : K) : tv70Weight q 5 = 0 :=
  tv70Weight_eq_zero_of_odd q (by decide)

end OrderSevenWeights

/-! ### 2. Computable tetrahedral permutations and lexicographic order on `Fin 3` tuples -/

section ComputableTetrahedralAction

private def s4EdgePerms : List (Fin 6 → Fin 6) :=
  [ ![0, 1, 2, 3, 4, 5], ![0, 2, 1, 3, 5, 4], ![0, 4, 5, 3, 1, 2], ![0, 5, 4, 3, 2, 1],
    ![1, 0, 2, 4, 3, 5], ![1, 2, 0, 4, 5, 3], ![1, 3, 5, 4, 0, 2], ![1, 5, 3, 4, 2, 0],
    ![2, 0, 1, 5, 3, 4], ![2, 1, 0, 5, 4, 3], ![2, 3, 4, 5, 0, 1], ![2, 4, 3, 5, 1, 0],
    ![3, 1, 5, 0, 4, 2], ![3, 2, 4, 0, 5, 1], ![3, 4, 2, 0, 1, 5], ![3, 5, 1, 0, 2, 4],
    ![4, 0, 5, 1, 3, 2], ![4, 2, 3, 1, 5, 0], ![4, 3, 2, 1, 0, 5], ![4, 5, 0, 1, 2, 3],
    ![5, 0, 4, 2, 3, 1], ![5, 1, 3, 2, 4, 0], ![5, 3, 1, 2, 0, 4], ![5, 4, 0, 2, 1, 3] ]

private def s0Edge : Fin 6 → Fin 6 := ![0, 2, 1, 3, 5, 4]
private def s1Edge : Fin 6 → Fin 6 := ![2, 1, 0, 5, 4, 3]
private def s2Edge : Fin 6 → Fin 6 := ![0, 5, 4, 3, 2, 1]

private def eqFin6Map (p q : Fin 6 → Fin 6) : Bool :=
  p 0 == q 0 && p 1 == q 1 && p 2 == q 2 && p 3 == q 3 && p 4 == q 4 && p 5 == q 5

private lemma eqFin6Map_eq_true_iff {p q : Fin 6 → Fin 6} : eqFin6Map p q = true ↔ p = q := by
  simp only [eqFin6Map, Bool.and_eq_true, beq_iff_eq]
  refine ⟨fun ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ ↦ funext fun i ↦ by
    fin_cases i <;> assumption, fun h ↦ by subst h; exact ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩⟩

private def memS4EdgePerms (q : Fin 6 → Fin 6) : Bool :=
  s4EdgePerms.any (fun p ↦ eqFin6Map p q)

private lemma mem_s4EdgePerms_of_bool {q : Fin 6 → Fin 6} (h : memS4EdgePerms q = true) :
    q ∈ s4EdgePerms := by
  obtain ⟨p, hp, heq⟩ := List.any_eq_true.mp h
  rwa [← eqFin6Map_eq_true_iff.mp heq]

private lemma id_mem_s4EdgePerms : id ∈ s4EdgePerms :=
  mem_s4EdgePerms_of_bool (by decide)

private lemma comp_s0_mem_s4EdgePerms : ∀ p ∈ s4EdgePerms, (s0Edge ∘ p) ∈ s4EdgePerms := by
  have hall : s4EdgePerms.all (fun p ↦ memS4EdgePerms (s0Edge ∘ p)) = true := by decide
  intro p hp; exact mem_s4EdgePerms_of_bool (List.all_eq_true.mp hall p hp)

private lemma comp_s1_mem_s4EdgePerms : ∀ p ∈ s4EdgePerms, (s1Edge ∘ p) ∈ s4EdgePerms := by
  have hall : s4EdgePerms.all (fun p ↦ memS4EdgePerms (s1Edge ∘ p)) = true := by decide
  intro p hp; exact mem_s4EdgePerms_of_bool (List.all_eq_true.mp hall p hp)

private lemma comp_s2_mem_s4EdgePerms : ∀ p ∈ s4EdgePerms, (s2Edge ∘ p) ∈ s4EdgePerms := by
  have hall : s4EdgePerms.all (fun p ↦ memS4EdgePerms (s2Edge ∘ p)) = true := by decide
  intro p hp; exact mem_s4EdgePerms_of_bool (List.all_eq_true.mp hall p hp)

private lemma tetrahedralAct_s0 {C : Type*} (x : Fin 6 → C) :
    tetrahedralAct (Equiv.swap 0 1) x = fun i ↦ x (s0Edge i) := by
  rw [← sixTupleOf_eta x, tetrahedralAct_swap_zero_one]
  ext i; fin_cases i <;> simp [s0Edge]

private lemma tetrahedralAct_s1 {C : Type*} (x : Fin 6 → C) :
    tetrahedralAct (Equiv.swap 1 2) x = fun i ↦ x (s1Edge i) := by
  rw [← sixTupleOf_eta x, tetrahedralAct_swap_one_two]
  ext i; fin_cases i <;> simp [s1Edge]

private lemma tetrahedralAct_s2 {C : Type*} (x : Fin 6 → C) :
    tetrahedralAct (Equiv.swap 2 3) x = fun i ↦ x (s2Edge i) := by
  rw [← sixTupleOf_eta x, tetrahedralAct_swap_two_three]
  ext i; fin_cases i <;> simp [s2Edge]

private lemma exists_s4EdgePerms_tetrahedralAct {C : Type*} (σ : Equiv.Perm (Fin 4)) :
    ∃ p ∈ s4EdgePerms, ∀ x : Fin 6 → C, tetrahedralAct σ x = fun i ↦ x (p i) := by
  let P : Equiv.Perm (Fin 4) → Prop := fun α ↦
    ∃ p ∈ s4EdgePerms, ∀ x : Fin 6 → C, tetrahedralAct α x = fun i ↦ x (p i)
  let M : Submonoid (Equiv.Perm (Fin 4)) :=
    { carrier := {τ | ∀ α, P α → P (α * τ)}
      one_mem' := fun α hα ↦ by simpa using hα
      mul_mem' := fun {τ₁ τ₂} h₁ h₂ α hα ↦ by rw [← mul_assoc]; exact h₂ (α * τ₁) (h₁ α hα) }
  have step (sr : Equiv.Perm (Fin 4)) (e : Fin 6 → Fin 6)
      (hcomp : ∀ p ∈ s4EdgePerms, (e ∘ p) ∈ s4EdgePerms)
      (hact : ∀ x : Fin 6 → C, tetrahedralAct sr x = fun i ↦ x (e i)) :
      ∀ α, P α → P (α * sr) := by
    rintro α ⟨p, hp, hα⟩
    refine ⟨e ∘ p, hcomp p hp, fun x ↦ ?_⟩
    rw [tetrahedralAct_mul, hα, hact]; rfl
  have htop : (⊤ : Submonoid (Equiv.Perm (Fin 4))) ≤ M := by
    rw [← Equiv.Perm.mclosure_swap_castSucc_succ 3, Submonoid.closure_le]
    rintro τ ⟨r, rfl⟩
    fin_cases r
    · exact step (Equiv.swap 0 1) s0Edge comp_s0_mem_s4EdgePerms tetrahedralAct_s0
    · exact step (Equiv.swap 1 2) s1Edge comp_s1_mem_s4EdgePerms tetrahedralAct_s1
    · exact step (Equiv.swap 2 3) s2Edge comp_s2_mem_s4EdgePerms tetrahedralAct_s2
  have h1 : P 1 := ⟨id, id_mem_s4EdgePerms, fun x ↦ by simp⟩
  simpa using htop trivial 1 h1

private lemma s4EdgePerms_realized {p : Fin 6 → Fin 6} (hp : p ∈ s4EdgePerms) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ x : Fin 6 → Fin 3, (fun i ↦ x (p i)) = tetrahedralAct σ x := by
  let Q : (Fin 6 → Fin 6) → Prop := fun q ↦
    ∃ σ : Equiv.Perm (Fin 4), ∀ x : Fin 6 → Fin 3, (fun i ↦ x (q i)) = tetrahedralAct σ x
  have step (sr : Equiv.Perm (Fin 4)) (e : Fin 6 → Fin 6)
      (hact : ∀ x : Fin 6 → Fin 3, tetrahedralAct sr x = fun i ↦ x (e i))
      {q₁ q₂ : Fin 6 → Fin 6} (heq : eqFin6Map (e ∘ q₁) q₂ = true) (hq : Q q₁) : Q q₂ := by
    obtain ⟨σ, hσ⟩ := hq
    refine ⟨σ * sr, fun x ↦ ?_⟩
    rw [tetrahedralAct_mul, ← hσ (tetrahedralAct sr x)]
    ext i
    rw [← eqFin6Map_eq_true_iff.mp heq, Function.comp_apply, hact x]
  have h0 : Q ![0, 1, 2, 3, 4, 5] :=
    ⟨1, fun x ↦ by simp only [Fin.isValue, tetrahedralAct_one]; ext i; fin_cases i <;> rfl⟩
  have h1 := step _ _ tetrahedralAct_s0 (q₂ := ![0, 2, 1, 3, 5, 4]) (by decide) h0
  have h2 := step _ _ tetrahedralAct_s1 (q₂ := ![2, 1, 0, 5, 4, 3]) (by decide) h0
  have h3 := step _ _ tetrahedralAct_s2 (q₂ := ![0, 5, 4, 3, 2, 1]) (by decide) h0
  have h4 := step _ _ tetrahedralAct_s1 (q₂ := ![2, 0, 1, 5, 3, 4]) (by decide) h1
  have h5 := step _ _ tetrahedralAct_s2 (q₂ := ![0, 4, 5, 3, 1, 2]) (by decide) h1
  have h6 := step _ _ tetrahedralAct_s0 (q₂ := ![1, 2, 0, 4, 5, 3]) (by decide) h2
  have h7 := step _ _ tetrahedralAct_s2 (q₂ := ![4, 5, 0, 1, 2, 3]) (by decide) h2
  have h8 := step _ _ tetrahedralAct_s1 (q₂ := ![2, 3, 4, 5, 0, 1]) (by decide) h3
  have h9 := step _ _ tetrahedralAct_s0 (q₂ := ![1, 0, 2, 4, 3, 5]) (by decide) h4
  have h10 := step _ _ tetrahedralAct_s2 (q₂ := ![4, 0, 5, 1, 3, 2]) (by decide) h4
  have h11 := step _ _ tetrahedralAct_s1 (q₂ := ![2, 4, 3, 5, 1, 0]) (by decide) h5
  have h12 := step _ _ tetrahedralAct_s2 (q₂ := ![5, 4, 0, 2, 1, 3]) (by decide) h6
  have h13 := step _ _ tetrahedralAct_s1 (q₂ := ![4, 3, 2, 1, 0, 5]) (by decide) h7
  have h14 := step _ _ tetrahedralAct_s0 (q₂ := ![1, 3, 5, 4, 0, 2]) (by decide) h8
  have h15 := step _ _ tetrahedralAct_s2 (q₂ := ![5, 0, 4, 2, 3, 1]) (by decide) h9
  have h16 := step _ _ tetrahedralAct_s1 (q₂ := ![4, 2, 3, 1, 5, 0]) (by decide) h10
  have h17 := step _ _ tetrahedralAct_s0 (q₂ := ![1, 5, 3, 4, 2, 0]) (by decide) h11
  have h18 := step _ _ tetrahedralAct_s1 (q₂ := ![3, 4, 2, 0, 1, 5]) (by decide) h12
  have h19 := step _ _ tetrahedralAct_s0 (q₂ := ![5, 3, 1, 2, 0, 4]) (by decide) h13
  have h20 := step _ _ tetrahedralAct_s1 (q₂ := ![3, 2, 4, 0, 5, 1]) (by decide) h15
  have h21 := step _ _ tetrahedralAct_s0 (q₂ := ![5, 1, 3, 2, 4, 0]) (by decide) h16
  have h22 := step _ _ tetrahedralAct_s0 (q₂ := ![3, 5, 1, 0, 2, 4]) (by decide) h18
  have h23 := step _ _ tetrahedralAct_s0 (q₂ := ![3, 1, 5, 0, 4, 2]) (by decide) h20
  simp only [s4EdgePerms, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    [exact h0; exact h1; exact h5; exact h3; exact h9; exact h6; exact h14; exact h17;
     exact h4; exact h2; exact h8; exact h11; exact h23; exact h20; exact h18; exact h22;
     exact h10; exact h16; exact h13; exact h7; exact h15; exact h21; exact h19; exact h12]

private def lexLeFin6 (a b : Fin 6 → Fin 3) : Bool :=
  if a 0 != b 0 then decide (a 0 ≤ b 0)
  else if a 1 != b 1 then decide (a 1 ≤ b 1)
  else if a 2 != b 2 then decide (a 2 ≤ b 2)
  else if a 3 != b 3 then decide (a 3 ≤ b 3)
  else if a 4 != b 4 then decide (a 4 ≤ b 4)
  else decide (a 5 ≤ b 5)

private lemma toLex_lt_iff_fin6 {a b : Fin 6 → Fin 3} :
    toLex a < toLex b ↔ ∃ i : Fin 6, (∀ j : Fin 6, j < i → a j = b j) ∧ a i < b i :=
  Iff.rfl

private lemma lexLeFin6_eq_true_iff {a b : Fin 6 → Fin 3} :
    lexLeFin6 a b = true ↔ toLex a ≤ toLex b := by
  rw [← not_lt]
  change lexLeFin6 a b = true ↔ ¬ ∃ k : Fin 6, (∀ j : Fin 6, j < k → b j = a j) ∧ b k < a k
  have step (i : Fin 6) (hprev : ∀ j : Fin 6, j < i → a j = b j) (hne : a i ≠ b i) :
      (decide (a i ≤ b i) = true ↔
        ¬ ∃ k : Fin 6, (∀ j : Fin 6, j < k → b j = a j) ∧ b k < a k) := by
    rw [decide_eq_true_eq]
    refine ⟨fun h ⟨k, hk, hlt⟩ ↦ ?_,
      fun hno ↦ not_lt.mp fun hgt ↦ hno ⟨i, fun j hj ↦ (hprev j hj).symm, hgt⟩⟩
    rcases lt_trichotomy k i with hki | rfl | hik
    · exact absurd (hprev k hki).symm hlt.ne
    · exact not_le_of_gt hlt h
    · exact absurd (hk i hik).symm hne
  have hfin6 : ∀ j : Fin 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
  have bf {x y : Fin 3} (h : x = y) : (x != y) = false := by simp [h]
  have bt {x y : Fin 3} (h : x ≠ y) : (x != y) = true := bne_iff_ne.mpr h
  rw [lexLeFin6]
  rcases eq_or_ne (a 0) (b 0) with h0 | h0
  · rw [bf h0]; simp only [Bool.false_eq_true, ↓reduceIte]
    rcases eq_or_ne (a 1) (b 1) with h1 | h1
    · rw [bf h1]; simp only [Bool.false_eq_true, ↓reduceIte]
      rcases eq_or_ne (a 2) (b 2) with h2 | h2
      · rw [bf h2]; simp only [Bool.false_eq_true, ↓reduceIte]
        rcases eq_or_ne (a 3) (b 3) with h3 | h3
        · rw [bf h3]; simp only [Bool.false_eq_true, ↓reduceIte]
          rcases eq_or_ne (a 4) (b 4) with h4 | h4
          · rw [bf h4]; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
            refine ⟨fun h5 ⟨k, hk, hlt⟩ ↦ ?_,
              fun hno ↦ not_lt.mp fun hgt ↦ hno ⟨5, fun j hj ↦ ?_, hgt⟩⟩
            · rcases hfin6 k with rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd h0 hlt.ne'
              · exact absurd h1 hlt.ne'
              · exact absurd h2 hlt.ne'
              · exact absurd h3 hlt.ne'
              · exact absurd h4 hlt.ne'
              · exact not_le_of_gt hlt h5
            · rcases hfin6 j with rfl | rfl | rfl | rfl | rfl | rfl
              · exact h0.symm
              · exact h1.symm
              · exact h2.symm
              · exact h3.symm
              · exact h4.symm
              · exact absurd hj (by decide)
          · rw [bt h4]; simp only [↓reduceIte]
            refine step 4 (fun j hj ↦ ?_) h4
            rcases hfin6 j with rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | exact h0 | exact h1 | exact h2 | exact h3 | exact absurd hj (by decide)
        · rw [bt h3]; simp only [↓reduceIte]
          refine step 3 (fun j hj ↦ ?_) h3
          rcases hfin6 j with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact h0 | exact h1 | exact h2 | exact absurd hj (by decide)
      · rw [bt h2]; simp only [↓reduceIte]
        refine step 2 (fun j hj ↦ ?_) h2
        rcases hfin6 j with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact h0 | exact h1 | exact absurd hj (by decide)
    · rw [bt h1]; simp only [↓reduceIte]
      refine step 1 (fun j hj ↦ ?_) h1
      rcases hfin6 j with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact h0 | exact absurd hj (by decide)
  · rw [bt h0]; simp only [↓reduceIte]
    exact step 0 (fun j hj ↦ absurd hj (Fin.not_lt_zero j)) h0

private def isOrbitMinBoolFin3 (m : Fin 6 → Fin 3) : Bool :=
  s4EdgePerms.all (fun p ↦ lexLeFin6 m (fun i ↦ m (p i)))

private lemma forall_toLex_le_of_isOrbitMinBoolFin3 {m : Fin 6 → Fin 3}
    (h : isOrbitMinBoolFin3 m = true) :
    ∀ σ : Equiv.Perm (Fin 4), toLex m ≤ toLex (tetrahedralAct σ m) := by
  intro σ
  obtain ⟨p, hp, hσ⟩ := exists_s4EdgePerms_tetrahedralAct (C := Fin 3) σ
  rw [hσ, ← lexLeFin6_eq_true_iff]
  exact List.all_eq_true.mp h p hp

private lemma not_isOrbitMinBoolFin3_of_forall {m : Fin 6 → Fin 3}
    (hm : ∀ σ : Equiv.Perm (Fin 4), toLex m ≤ toLex (tetrahedralAct σ m))
    (hfalse : isOrbitMinBoolFin3 m = false) : False := by
  have hex : ∃ p ∈ s4EdgePerms, lexLeFin6 m (fun i ↦ m (p i)) = false := by
    by_contra hno
    push Not at hno
    have htrue : isOrbitMinBoolFin3 m = true :=
      List.all_eq_true.mpr fun p hp ↦ Bool.eq_true_of_not_eq_false (hno p hp)
    rw [htrue] at hfalse; exact Bool.noConfusion hfalse
  obtain ⟨p, hp, hpf⟩ := hex
  obtain ⟨σ, hσ⟩ := s4EdgePerms_realized hp
  have hle : toLex m ≤ toLex (fun i ↦ m (p i)) := hσ m ▸ hm σ
  rw [← lexLeFin6_eq_true_iff] at hle
  rw [hle] at hpf; exact Bool.noConfusion hpf

/-- Computable `Equiv.Perm (Fin 4)` lexicographic orbit minimum of `x : Fin 6 → Fin 3`. -/
@[expose] def findOrbitMin (x : Fin 6 → Fin 3) : Fin 6 → Fin 3 :=
  let perms : List (Fin 6 → Fin 6) :=
    [ ![0, 1, 2, 3, 4, 5], ![0, 2, 1, 3, 5, 4], ![0, 4, 5, 3, 1, 2], ![0, 5, 4, 3, 2, 1],
      ![1, 0, 2, 4, 3, 5], ![1, 2, 0, 4, 5, 3], ![1, 3, 5, 4, 0, 2], ![1, 5, 3, 4, 2, 0],
      ![2, 0, 1, 5, 3, 4], ![2, 1, 0, 5, 4, 3], ![2, 3, 4, 5, 0, 1], ![2, 4, 3, 5, 1, 0],
      ![3, 1, 5, 0, 4, 2], ![3, 2, 4, 0, 5, 1], ![3, 4, 2, 0, 1, 5], ![3, 5, 1, 0, 2, 4],
      ![4, 0, 5, 1, 3, 2], ![4, 2, 3, 1, 5, 0], ![4, 3, 2, 1, 0, 5], ![4, 5, 0, 1, 2, 3],
      ![5, 0, 4, 2, 3, 1], ![5, 1, 3, 2, 4, 0], ![5, 3, 1, 2, 0, 4], ![5, 4, 0, 2, 1, 3] ]
  let lexLe (a b : Fin 6 → Fin 3) : Bool :=
    if a 0 != b 0 then decide (a 0 ≤ b 0)
    else if a 1 != b 1 then decide (a 1 ≤ b 1)
    else if a 2 != b 2 then decide (a 2 ≤ b 2)
    else if a 3 != b 3 then decide (a 3 ≤ b 3)
    else if a 4 != b 4 then decide (a 4 ≤ b 4)
    else decide (a 5 ≤ b 5)
  perms.foldl (fun best p ↦
    let cand : Fin 6 → Fin 3 := fun i ↦ x (p i)
    if lexLe cand best then cand else best) x

private lemma findOrbitMin_eq_foldl (x : Fin 6 → Fin 3) :
    findOrbitMin x = s4EdgePerms.foldl (fun best p ↦
      let cand : Fin 6 → Fin 3 := fun i ↦ x (p i)
      if lexLeFin6 cand best then cand else best) x := rfl

private lemma foldl_findOrbitMin_props (x : Fin 6 → Fin 3) :
    ∀ (L : List (Fin 6 → Fin 6)) (init : Fin 6 → Fin 3),
      (∃ σ : Equiv.Perm (Fin 4), tetrahedralAct σ x = init) →
      (∀ p ∈ L, ∃ σ : Equiv.Perm (Fin 4), tetrahedralAct σ x = fun i ↦ x (p i)) →
      let res := L.foldl (fun best p ↦
        let cand : Fin 6 → Fin 3 := fun i ↦ x (p i)
        if lexLeFin6 cand best then cand else best) init
      (∃ σ : Equiv.Perm (Fin 4), tetrahedralAct σ x = res) ∧
        toLex res ≤ toLex init ∧ ∀ p ∈ L, toLex res ≤ toLex (fun i ↦ x (p i)) := by
  intro L
  induction L with
  | nil => intro init hinit _; exact ⟨hinit, le_rfl, fun _ h ↦ by simp at h⟩
  | cons p ps ih =>
    intro init hinit hmem
    let cand : Fin 6 → Fin 3 := fun i ↦ x (p i)
    let next : Fin 6 → Fin 3 := if lexLeFin6 cand init then cand else init
    have hnext_orb : ∃ σ : Equiv.Perm (Fin 4), tetrahedralAct σ x = next := by
      by_cases h : lexLeFin6 cand init = true
      · simpa [next, h] using hmem p (List.mem_cons_self)
      · simpa [next, h] using hinit
    have hnext_init : toLex next ≤ toLex init := by
      by_cases h : lexLeFin6 cand init = true
      · simpa [next, h] using lexLeFin6_eq_true_iff.mp h
      · simp [next, h]
    have hnext_cand : toLex next ≤ toLex cand := by
      by_cases h : lexLeFin6 cand init = true
      · simp [next, h]
      · have hnle : ¬ toLex cand ≤ toLex init := fun hle ↦ h (lexLeFin6_eq_true_iff.mpr hle)
        simpa [next, h] using le_of_not_ge hnle
    obtain ⟨horb, hle_next, hle_ps⟩ :=
      ih next hnext_orb (fun q hq ↦ hmem q (List.mem_cons_of_mem p hq))
    refine ⟨horb, hle_next.trans hnext_init, fun q hq ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hle_next.trans hnext_cand
    · exact hle_ps q hq'

/-- `tetrahedralOrbitMin x` coincides identically with the computable function `findOrbitMin x`
on `Fin 6 → Fin 3`. -/
theorem tetrahedralOrbitMin_eq_findOrbitMin (x : Fin 6 → Fin 3) :
    tetrahedralOrbitMin x = findOrbitMin x := by
  have h1 : ∃ σ : Equiv.Perm (Fin 4), tetrahedralAct σ x = x := ⟨1, tetrahedralAct_one x⟩
  have h2 : ∀ p ∈ s4EdgePerms, ∃ σ : Equiv.Perm (Fin 4), tetrahedralAct σ x = fun i ↦ x (p i) :=
    fun p hp ↦ by obtain ⟨σ, hσ⟩ := s4EdgePerms_realized hp; exact ⟨σ, (hσ x).symm⟩
  obtain ⟨⟨σ, hσ⟩, _, hle_all⟩ := foldl_findOrbitMin_props x s4EdgePerms x h1 h2
  refine toLex.injective (le_antisymm ?_ ?_)
  · rw [findOrbitMin_eq_foldl, ← hσ]; exact tetrahedralOrbitMin_le σ x
  · obtain ⟨τ, hτ⟩ := exists_tetrahedralAct_eq_tetrahedralOrbitMin x
    obtain ⟨p, hp, hτp⟩ := exists_s4EdgePerms_tetrahedralAct (C := Fin 3) τ
    rw [findOrbitMin_eq_foldl, ← hτ, hτp]; exact hle_all p hp

end ComputableTetrahedralAction

/-! ### 3. Explicit 17-orbit $6j$-symbol tables for $TV_{7,0}$ -/

section TableDefinitions

/-- Explicit lookup on canonical orbit minima `x : Fin 6 → Fin 3` producing the factorwise-root
order-7 $6j$-symbol values over any field `K`. -/
noncomputable def tv70OrbitValAlg {K : Type*} [Field K] (q : K) (s : ℕ → K)
    (x : Fin 6 → Fin 3) : K :=
  if x = sixTupleOf 0 0 0 0 0 0 then 1
  else if x = sixTupleOf 0 0 0 1 1 1 then -1 / s 3
  else if x = sixTupleOf 0 0 0 2 2 2 then 1 / s 5
  else if x = sixTupleOf 0 1 1 0 1 1 then 1 / quantumInteger q 3
  else if x = sixTupleOf 0 1 1 1 1 1 then 1 / quantumInteger q 3
  else if x = sixTupleOf 0 1 1 1 2 2 then -1 / (s 3 * s 5)
  else if x = sixTupleOf 0 1 1 2 1 1 then 1 / quantumInteger q 3
  else if x = sixTupleOf 0 1 1 2 2 2 then -1 / (s 3 * s 5)
  else if x = sixTupleOf 0 2 2 0 2 2 then 1 / quantumInteger q 5
  else if x = sixTupleOf 0 2 2 1 2 2 then 1 / quantumInteger q 5
  else if x = sixTupleOf 1 1 1 1 1 1 then
    (quantumInteger q 5 - 1) / (quantumInteger q 2 * quantumInteger q 3 * quantumInteger q 4)
  else if x = sixTupleOf 1 1 1 1 1 2 then
    -quantumInteger q 2 / (quantumInteger q 3 * quantumInteger q 4)
  else if x = sixTupleOf 1 1 1 1 2 2 then -(s 2 * s 6) / (quantumInteger q 4 * s 3 * s 5)
  else if x = sixTupleOf 1 1 1 2 2 2 then
    quantumInteger q 3 / (quantumInteger q 4 * s 2 * s 3 * s 5 * s 6)
  else if x = sixTupleOf 1 1 2 1 1 2 then
    quantumInteger q 2 / (quantumInteger q 3 * quantumInteger q 4 * quantumInteger q 5)
  else if x = sixTupleOf 1 1 2 1 2 2 then
    quantumInteger q 2 / (quantumInteger q 4 * quantumInteger q 5)
  else if x = sixTupleOf 1 2 2 1 2 2 then
    -1 / (quantumInteger q 4 * quantumInteger q 5 * quantumInteger q 6)
  else 0

/-- Unfolding identity for `tv70OrbitValAlg`. -/
theorem tv70OrbitValAlg_def {K : Type*} [Field K] (q : K) (s : ℕ → K)
    (x : Fin 6 → Fin 3) :
    tv70OrbitValAlg q s x =
      (if x = sixTupleOf 0 0 0 0 0 0 then 1
      else if x = sixTupleOf 0 0 0 1 1 1 then -1 / s 3
      else if x = sixTupleOf 0 0 0 2 2 2 then 1 / s 5
      else if x = sixTupleOf 0 1 1 0 1 1 then 1 / quantumInteger q 3
      else if x = sixTupleOf 0 1 1 1 1 1 then 1 / quantumInteger q 3
      else if x = sixTupleOf 0 1 1 1 2 2 then -1 / (s 3 * s 5)
      else if x = sixTupleOf 0 1 1 2 1 1 then 1 / quantumInteger q 3
      else if x = sixTupleOf 0 1 1 2 2 2 then -1 / (s 3 * s 5)
      else if x = sixTupleOf 0 2 2 0 2 2 then 1 / quantumInteger q 5
      else if x = sixTupleOf 0 2 2 1 2 2 then 1 / quantumInteger q 5
      else if x = sixTupleOf 1 1 1 1 1 1 then
        (quantumInteger q 5 - 1) / (quantumInteger q 2 * quantumInteger q 3 * quantumInteger q 4)
      else if x = sixTupleOf 1 1 1 1 1 2 then
        -quantumInteger q 2 / (quantumInteger q 3 * quantumInteger q 4)
      else if x = sixTupleOf 1 1 1 1 2 2 then -(s 2 * s 6) / (quantumInteger q 4 * s 3 * s 5)
      else if x = sixTupleOf 1 1 1 2 2 2 then
        quantumInteger q 3 / (quantumInteger q 4 * s 2 * s 3 * s 5 * s 6)
      else if x = sixTupleOf 1 1 2 1 1 2 then
        quantumInteger q 2 / (quantumInteger q 3 * quantumInteger q 4 * quantumInteger q 5)
      else if x = sixTupleOf 1 1 2 1 2 2 then
        quantumInteger q 2 / (quantumInteger q 4 * quantumInteger q 5)
      else if x = sixTupleOf 1 2 2 1 2 2 then
        -1 / (quantumInteger q 4 * quantumInteger q 5 * quantumInteger q 6)
      else 0) := by rfl

/-- Factorwise-root explicit table of order-7 even-colour $6j$-symbols on `Fin 3`, made
tetrahedrally symmetric via `tetrahedralOrbitMin`. -/
noncomputable def tv70TableSixJAlg {K : Type*} [Field K] (q : K) (s : ℕ → K)
    (a b c d e f : Fin 3) : K :=
  tv70OrbitValAlg q s (tetrahedralOrbitMin (sixTupleOf a b c d e f))

/-- Unfolding identity for `tv70TableSixJAlg`. -/
theorem tv70TableSixJAlg_def {K : Type*} [Field K] (q : K) (s : ℕ → K)
    (a b c d e f : Fin 3) :
    tv70TableSixJAlg q s a b c d e f =
      tv70OrbitValAlg q s (tetrahedralOrbitMin (sixTupleOf a b c d e f)) := by rfl

/-- `tv70TableSixJAlg` is tetrahedrally symmetric under `Equiv.Perm (Fin 4)`. -/
theorem isTetrahedrallySymmetric_tv70TableSixJAlg {K : Type*} [Field K] (q : K) (s : ℕ → K) :
    IsTetrahedrallySymmetric (tv70TableSixJAlg q s) :=
  isTetrahedrallySymmetric_of_orbitMin (tv70OrbitValAlg q s)

/-- Explicit lookup on canonical orbit minima `x : Fin 6 → Fin 3` producing the literal
single-radical complex order-7 $6j$-symbol values from Section 2 (`realComplexSqrt`). -/
noncomputable def tv70OrbitVal (q : ℂ) (x : Fin 6 → Fin 3) : ℂ :=
  if x = sixTupleOf 0 0 0 0 0 0 then 1
  else if x = sixTupleOf 0 0 0 1 1 1 then -1 / realComplexSqrt (quantumInteger q 3).re
  else if x = sixTupleOf 0 0 0 2 2 2 then 1 / realComplexSqrt (quantumInteger q 5).re
  else if x = sixTupleOf 0 1 1 0 1 1 then 1 / quantumInteger q 3
  else if x = sixTupleOf 0 1 1 1 1 1 then 1 / quantumInteger q 3
  else if x = sixTupleOf 0 1 1 1 2 2 then
    -1 / realComplexSqrt (quantumInteger q 3 * quantumInteger q 5).re
  else if x = sixTupleOf 0 1 1 2 1 1 then 1 / quantumInteger q 3
  else if x = sixTupleOf 0 1 1 2 2 2 then
    -1 / realComplexSqrt (quantumInteger q 3 * quantumInteger q 5).re
  else if x = sixTupleOf 0 2 2 0 2 2 then 1 / quantumInteger q 5
  else if x = sixTupleOf 0 2 2 1 2 2 then 1 / quantumInteger q 5
  else if x = sixTupleOf 1 1 1 1 1 1 then
    (quantumInteger q 5 - 1) / (quantumInteger q 2 * quantumInteger q 3 * quantumInteger q 4)
  else if x = sixTupleOf 1 1 1 1 1 2 then
    -quantumInteger q 2 / (quantumInteger q 3 * quantumInteger q 4)
  else if x = sixTupleOf 1 1 1 1 2 2 then
    -(1 / quantumInteger q 4) *
      realComplexSqrt ((quantumInteger q 2 * quantumInteger q 6 /
        (quantumInteger q 3 * quantumInteger q 5)).re)
  else if x = sixTupleOf 1 1 1 2 2 2 then
    quantumInteger q 3 /
      (quantumInteger q 4 *
        realComplexSqrt (quantumInteger q 2 * quantumInteger q 3 *
          quantumInteger q 5 * quantumInteger q 6).re)
  else if x = sixTupleOf 1 1 2 1 1 2 then
    quantumInteger q 2 / (quantumInteger q 3 * quantumInteger q 4 * quantumInteger q 5)
  else if x = sixTupleOf 1 1 2 1 2 2 then
    quantumInteger q 2 / (quantumInteger q 4 * quantumInteger q 5)
  else if x = sixTupleOf 1 2 2 1 2 2 then
    -1 / (quantumInteger q 4 * quantumInteger q 5 * quantumInteger q 6)
  else 0

/-- Unfolding identity for `tv70OrbitVal`. -/
theorem tv70OrbitVal_def (q : ℂ) (x : Fin 6 → Fin 3) :
    tv70OrbitVal q x =
      (if x = sixTupleOf 0 0 0 0 0 0 then 1
      else if x = sixTupleOf 0 0 0 1 1 1 then -1 / realComplexSqrt (quantumInteger q 3).re
      else if x = sixTupleOf 0 0 0 2 2 2 then 1 / realComplexSqrt (quantumInteger q 5).re
      else if x = sixTupleOf 0 1 1 0 1 1 then 1 / quantumInteger q 3
      else if x = sixTupleOf 0 1 1 1 1 1 then 1 / quantumInteger q 3
      else if x = sixTupleOf 0 1 1 1 2 2 then
        -1 / realComplexSqrt (quantumInteger q 3 * quantumInteger q 5).re
      else if x = sixTupleOf 0 1 1 2 1 1 then 1 / quantumInteger q 3
      else if x = sixTupleOf 0 1 1 2 2 2 then
        -1 / realComplexSqrt (quantumInteger q 3 * quantumInteger q 5).re
      else if x = sixTupleOf 0 2 2 0 2 2 then 1 / quantumInteger q 5
      else if x = sixTupleOf 0 2 2 1 2 2 then 1 / quantumInteger q 5
      else if x = sixTupleOf 1 1 1 1 1 1 then
        (quantumInteger q 5 - 1) / (quantumInteger q 2 * quantumInteger q 3 * quantumInteger q 4)
      else if x = sixTupleOf 1 1 1 1 1 2 then
        -quantumInteger q 2 / (quantumInteger q 3 * quantumInteger q 4)
      else if x = sixTupleOf 1 1 1 1 2 2 then
        -(1 / quantumInteger q 4) *
          realComplexSqrt ((quantumInteger q 2 * quantumInteger q 6 /
            (quantumInteger q 3 * quantumInteger q 5)).re)
      else if x = sixTupleOf 1 1 1 2 2 2 then
        quantumInteger q 3 /
          (quantumInteger q 4 *
            realComplexSqrt (quantumInteger q 2 * quantumInteger q 3 *
              quantumInteger q 5 * quantumInteger q 6).re)
      else if x = sixTupleOf 1 1 2 1 1 2 then
        quantumInteger q 2 / (quantumInteger q 3 * quantumInteger q 4 * quantumInteger q 5)
      else if x = sixTupleOf 1 1 2 1 2 2 then
        quantumInteger q 2 / (quantumInteger q 4 * quantumInteger q 5)
      else if x = sixTupleOf 1 2 2 1 2 2 then
        -1 / (quantumInteger q 4 * quantumInteger q 5 * quantumInteger q 6)
      else 0) := by rfl

/-- Literal single-radical complex $6j$-symbol table on `Fin 3` from Section 2, made
tetrahedrally symmetric via `tetrahedralOrbitMin`. -/
noncomputable def tv70TableSixJ (q : ℂ) (a b c d e f : Fin 3) : ℂ :=
  tv70OrbitVal q (tetrahedralOrbitMin (sixTupleOf a b c d e f))

/-- Unfolding identity for `tv70TableSixJ`. -/
theorem tv70TableSixJ_def (q : ℂ) (a b c d e f : Fin 3) :
    tv70TableSixJ q a b c d e f =
      tv70OrbitVal q (tetrahedralOrbitMin (sixTupleOf a b c d e f)) := by rfl

/-- `tv70TableSixJ` is tetrahedrally symmetric under `Equiv.Perm (Fin 4)`. -/
theorem isTetrahedrallySymmetric_tv70TableSixJ (q : ℂ) :
    IsTetrahedrallySymmetric (tv70TableSixJ q) :=
  isTetrahedrallySymmetric_of_orbitMin (tv70OrbitVal q)

/-- Predicate identifying the 17 canonical lexicographic orbit minima in `Fin 6 → Fin 3`. -/
def IsSevenEvenOrbitRep (m : Fin 6 → Fin 3) : Prop :=
  m = sixTupleOf 0 0 0 0 0 0 ∨ m = sixTupleOf 0 0 0 1 1 1 ∨ m = sixTupleOf 0 0 0 2 2 2 ∨
  m = sixTupleOf 0 1 1 0 1 1 ∨ m = sixTupleOf 0 1 1 1 1 1 ∨ m = sixTupleOf 0 1 1 1 2 2 ∨
  m = sixTupleOf 0 1 1 2 1 1 ∨ m = sixTupleOf 0 1 1 2 2 2 ∨ m = sixTupleOf 0 2 2 0 2 2 ∨
  m = sixTupleOf 0 2 2 1 2 2 ∨ m = sixTupleOf 1 1 1 1 1 1 ∨ m = sixTupleOf 1 1 1 1 1 2 ∨
  m = sixTupleOf 1 1 1 1 2 2 ∨ m = sixTupleOf 1 1 1 2 2 2 ∨ m = sixTupleOf 1 1 2 1 1 2 ∨
  m = sixTupleOf 1 1 2 1 2 2 ∨ m = sixTupleOf 1 2 2 1 2 2

/-- Unfolding identity for `IsSevenEvenOrbitRep`. -/
theorem isSevenEvenOrbitRep_def (m : Fin 6 → Fin 3) :
    IsSevenEvenOrbitRep m ↔
      m = sixTupleOf 0 0 0 0 0 0 ∨ m = sixTupleOf 0 0 0 1 1 1 ∨ m = sixTupleOf 0 0 0 2 2 2 ∨
      m = sixTupleOf 0 1 1 0 1 1 ∨ m = sixTupleOf 0 1 1 1 1 1 ∨ m = sixTupleOf 0 1 1 1 2 2 ∨
      m = sixTupleOf 0 1 1 2 1 1 ∨ m = sixTupleOf 0 1 1 2 2 2 ∨ m = sixTupleOf 0 2 2 0 2 2 ∨
      m = sixTupleOf 0 2 2 1 2 2 ∨ m = sixTupleOf 1 1 1 1 1 1 ∨ m = sixTupleOf 1 1 1 1 1 2 ∨
      m = sixTupleOf 1 1 1 1 2 2 ∨ m = sixTupleOf 1 1 1 2 2 2 ∨ m = sixTupleOf 1 1 2 1 1 2 ∨
      m = sixTupleOf 1 1 2 1 2 2 ∨ m = sixTupleOf 1 2 2 1 2 2 := by rfl

private lemma orbitMin_eq_self_of_forall {m : Fin 6 → Fin 3}
    (hm : ∀ σ : Equiv.Perm (Fin 4), toLex m ≤ toLex (tetrahedralAct σ m)) :
    tetrahedralOrbitMin m = m := by
  obtain ⟨σ, hσ⟩ := exists_tetrahedralAct_eq_tetrahedralOrbitMin m
  exact toLex.injective (le_antisymm (tetrahedralOrbitMin_le_self m) (hσ ▸ hm σ))

/-- Every one of the 17 canonical tuples in `IsSevenEvenOrbitRep` is fixed by
`tetrahedralOrbitMin`. -/
theorem tetrahedralOrbitMin_eq_self_of_isSevenEvenOrbitRep {m : Fin 6 → Fin 3}
    (hm : IsSevenEvenOrbitRep m) : tetrahedralOrbitMin m = m := by
  refine orbitMin_eq_self_of_forall (forall_toLex_le_of_isOrbitMinBoolFin3 ?_)
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [sixTupleOf_def]; decide

private lemma sixTupleOf_eq_iff {a b c d e f a' b' c' d' e' f' : Fin 3} :
    sixTupleOf a b c d e f = sixTupleOf a' b' c' d' e' f' ↔
      a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' :=
  ⟨fun h ↦ ⟨by simpa using congrFun h 0, by simpa using congrFun h 1,
      by simpa using congrFun h 2, by simpa using congrFun h 3,
      by simpa using congrFun h 4, by simpa using congrFun h 5⟩,
    fun ⟨ha, hb, hc, hd, he, hf⟩ ↦ by subst ha hb hc hd he hf; rfl⟩

section AlgEval

variable {K : Type*} [Field K] (q : K) (s : ℕ → K)

private lemma tv70TableSixJAlg_rep {a b c d e f : Fin 3}
    (h : IsSevenEvenOrbitRep (sixTupleOf a b c d e f)) :
    tv70TableSixJAlg q s a b c d e f = tv70OrbitValAlg q s (sixTupleOf a b c d e f) := by
  rw [tv70TableSixJAlg_def, tetrahedralOrbitMin_eq_self_of_isSevenEvenOrbitRep h]

@[simp, grind =] theorem tv70TableSixJAlg_000_000 : tv70TableSixJAlg q s 0 0 0 0 0 0 = 1 := by
  rw [tv70TableSixJAlg_rep q s (by simp [IsSevenEvenOrbitRep]), tv70OrbitValAlg_def]; simp
@[simp, grind =] theorem tv70TableSixJAlg_000_111 :
    tv70TableSixJAlg q s 0 0 0 1 1 1 = -1 / s 3 := by
  rw [tv70TableSixJAlg_rep q s (by simp [IsSevenEvenOrbitRep]), tv70OrbitValAlg_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJAlg_000_222 :
    tv70TableSixJAlg q s 0 0 0 2 2 2 = 1 / s 5 := by
  rw [tv70TableSixJAlg_rep q s (by simp [IsSevenEvenOrbitRep]), tv70OrbitValAlg_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJAlg_011_011 :
    tv70TableSixJAlg q s 0 1 1 0 1 1 = 1 / quantumInteger q 3 := by
  rw [tv70TableSixJAlg_rep q s (by simp [IsSevenEvenOrbitRep]), tv70OrbitValAlg_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJAlg_011_111 :
    tv70TableSixJAlg q s 0 1 1 1 1 1 = 1 / quantumInteger q 3 := by
  rw [tv70TableSixJAlg_rep q s (by simp [IsSevenEvenOrbitRep]), tv70OrbitValAlg_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJAlg_011_122 :
    tv70TableSixJAlg q s 0 1 1 1 2 2 = -1 / (s 3 * s 5) := by
  rw [tv70TableSixJAlg_rep q s (by simp [IsSevenEvenOrbitRep]), tv70OrbitValAlg_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJAlg_011_211 :
    tv70TableSixJAlg q s 0 1 1 2 1 1 = 1 / quantumInteger q 3 := by
  rw [tv70TableSixJAlg_rep q s (by simp [IsSevenEvenOrbitRep]), tv70OrbitValAlg_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJAlg_011_222 :
    tv70TableSixJAlg q s 0 1 1 2 2 2 = -1 / (s 3 * s 5) := by
  rw [tv70TableSixJAlg_rep q s (by simp [IsSevenEvenOrbitRep]), tv70OrbitValAlg_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJAlg_022_022 :
    tv70TableSixJAlg q s 0 2 2 0 2 2 = 1 / quantumInteger q 5 := by
  rw [tv70TableSixJAlg_rep q s (by simp [IsSevenEvenOrbitRep]), tv70OrbitValAlg_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJAlg_022_122 :
    tv70TableSixJAlg q s 0 2 2 1 2 2 = 1 / quantumInteger q 5 := by
  rw [tv70TableSixJAlg_rep q s (by simp [IsSevenEvenOrbitRep]), tv70OrbitValAlg_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJAlg_111_111 :
    tv70TableSixJAlg q s 1 1 1 1 1 1 = (quantumInteger q 5 - 1) /
      (quantumInteger q 2 * quantumInteger q 3 * quantumInteger q 4) := by
  rw [tv70TableSixJAlg_rep q s (by simp [IsSevenEvenOrbitRep]), tv70OrbitValAlg_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJAlg_111_112 :
    tv70TableSixJAlg q s 1 1 1 1 1 2 =
      -quantumInteger q 2 / (quantumInteger q 3 * quantumInteger q 4) := by
  rw [tv70TableSixJAlg_rep q s (by simp [IsSevenEvenOrbitRep]), tv70OrbitValAlg_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJAlg_111_122 :
    tv70TableSixJAlg q s 1 1 1 1 2 2 = -(s 2 * s 6) / (quantumInteger q 4 * s 3 * s 5) := by
  rw [tv70TableSixJAlg_rep q s (by simp [IsSevenEvenOrbitRep]), tv70OrbitValAlg_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJAlg_111_222 :
    tv70TableSixJAlg q s 1 1 1 2 2 2 =
      quantumInteger q 3 / (quantumInteger q 4 * s 2 * s 3 * s 5 * s 6) := by
  rw [tv70TableSixJAlg_rep q s (by simp [IsSevenEvenOrbitRep]), tv70OrbitValAlg_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJAlg_112_112 :
    tv70TableSixJAlg q s 1 1 2 1 1 2 =
      quantumInteger q 2 / (quantumInteger q 3 * quantumInteger q 4 * quantumInteger q 5) := by
  rw [tv70TableSixJAlg_rep q s (by simp [IsSevenEvenOrbitRep]), tv70OrbitValAlg_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJAlg_112_122 :
    tv70TableSixJAlg q s 1 1 2 1 2 2 =
      quantumInteger q 2 / (quantumInteger q 4 * quantumInteger q 5) := by
  rw [tv70TableSixJAlg_rep q s (by simp [IsSevenEvenOrbitRep]), tv70OrbitValAlg_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJAlg_122_122 :
    tv70TableSixJAlg q s 1 2 2 1 2 2 =
      -1 / (quantumInteger q 4 * quantumInteger q 5 * quantumInteger q 6) := by
  rw [tv70TableSixJAlg_rep q s (by simp [IsSevenEvenOrbitRep]), tv70OrbitValAlg_def]
  simp [sixTupleOf_eq_iff]

end AlgEval

section ComplexEval

variable (q : ℂ)

private lemma tv70TableSixJ_rep {a b c d e f : Fin 3}
    (h : IsSevenEvenOrbitRep (sixTupleOf a b c d e f)) :
    tv70TableSixJ q a b c d e f = tv70OrbitVal q (sixTupleOf a b c d e f) := by
  rw [tv70TableSixJ_def, tetrahedralOrbitMin_eq_self_of_isSevenEvenOrbitRep h]

@[simp, grind =] theorem tv70TableSixJ_000_000 : tv70TableSixJ q 0 0 0 0 0 0 = 1 := by
  rw [tv70TableSixJ_rep q (by simp [IsSevenEvenOrbitRep]), tv70OrbitVal_def]; simp
@[simp, grind =] theorem tv70TableSixJ_000_111 :
    tv70TableSixJ q 0 0 0 1 1 1 = -1 / realComplexSqrt (quantumInteger q 3).re := by
  rw [tv70TableSixJ_rep q (by simp [IsSevenEvenOrbitRep]), tv70OrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJ_000_222 :
    tv70TableSixJ q 0 0 0 2 2 2 = 1 / realComplexSqrt (quantumInteger q 5).re := by
  rw [tv70TableSixJ_rep q (by simp [IsSevenEvenOrbitRep]), tv70OrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJ_011_011 :
    tv70TableSixJ q 0 1 1 0 1 1 = 1 / quantumInteger q 3 := by
  rw [tv70TableSixJ_rep q (by simp [IsSevenEvenOrbitRep]), tv70OrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJ_011_111 :
    tv70TableSixJ q 0 1 1 1 1 1 = 1 / quantumInteger q 3 := by
  rw [tv70TableSixJ_rep q (by simp [IsSevenEvenOrbitRep]), tv70OrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJ_011_122 :
    tv70TableSixJ q 0 1 1 1 2 2 =
      -1 / realComplexSqrt (quantumInteger q 3 * quantumInteger q 5).re := by
  rw [tv70TableSixJ_rep q (by simp [IsSevenEvenOrbitRep]), tv70OrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJ_011_211 :
    tv70TableSixJ q 0 1 1 2 1 1 = 1 / quantumInteger q 3 := by
  rw [tv70TableSixJ_rep q (by simp [IsSevenEvenOrbitRep]), tv70OrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJ_011_222 :
    tv70TableSixJ q 0 1 1 2 2 2 =
      -1 / realComplexSqrt (quantumInteger q 3 * quantumInteger q 5).re := by
  rw [tv70TableSixJ_rep q (by simp [IsSevenEvenOrbitRep]), tv70OrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJ_022_022 :
    tv70TableSixJ q 0 2 2 0 2 2 = 1 / quantumInteger q 5 := by
  rw [tv70TableSixJ_rep q (by simp [IsSevenEvenOrbitRep]), tv70OrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJ_022_122 :
    tv70TableSixJ q 0 2 2 1 2 2 = 1 / quantumInteger q 5 := by
  rw [tv70TableSixJ_rep q (by simp [IsSevenEvenOrbitRep]), tv70OrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJ_111_111 :
    tv70TableSixJ q 1 1 1 1 1 1 = (quantumInteger q 5 - 1) /
      (quantumInteger q 2 * quantumInteger q 3 * quantumInteger q 4) := by
  rw [tv70TableSixJ_rep q (by simp [IsSevenEvenOrbitRep]), tv70OrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJ_111_112 :
    tv70TableSixJ q 1 1 1 1 1 2 =
      -quantumInteger q 2 / (quantumInteger q 3 * quantumInteger q 4) := by
  rw [tv70TableSixJ_rep q (by simp [IsSevenEvenOrbitRep]), tv70OrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJ_111_122 :
    tv70TableSixJ q 1 1 1 1 2 2 = -(1 / quantumInteger q 4) *
      realComplexSqrt ((quantumInteger q 2 * quantumInteger q 6 /
        (quantumInteger q 3 * quantumInteger q 5)).re) := by
  rw [tv70TableSixJ_rep q (by simp [IsSevenEvenOrbitRep]), tv70OrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJ_111_222 :
    tv70TableSixJ q 1 1 1 2 2 2 = quantumInteger q 3 / (quantumInteger q 4 *
      realComplexSqrt (quantumInteger q 2 * quantumInteger q 3 *
        quantumInteger q 5 * quantumInteger q 6).re) := by
  rw [tv70TableSixJ_rep q (by simp [IsSevenEvenOrbitRep]), tv70OrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJ_112_112 :
    tv70TableSixJ q 1 1 2 1 1 2 =
      quantumInteger q 2 / (quantumInteger q 3 * quantumInteger q 4 * quantumInteger q 5) := by
  rw [tv70TableSixJ_rep q (by simp [IsSevenEvenOrbitRep]), tv70OrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJ_112_122 :
    tv70TableSixJ q 1 1 2 1 2 2 =
      quantumInteger q 2 / (quantumInteger q 4 * quantumInteger q 5) := by
  rw [tv70TableSixJ_rep q (by simp [IsSevenEvenOrbitRep]), tv70OrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem tv70TableSixJ_122_122 :
    tv70TableSixJ q 1 2 2 1 2 2 =
      -1 / (quantumInteger q 4 * quantumInteger q 5 * quantumInteger q 6) := by
  rw [tv70TableSixJ_rep q (by simp [IsSevenEvenOrbitRep]), tv70OrbitVal_def]
  simp [sixTupleOf_eq_iff]

end ComplexEval

end TableDefinitions

/-! ### 4. Admissibility orbit classification and exact identification with $TV_{7,0}$ -/

section OrbitClassification

private lemma isSevenEvenOrbitRep_admissible {m : Fin 6 → Fin 3} (h : IsSevenEvenOrbitRep m) :
    IsAdmissibleTetrahedron 7 (2 * (m 0).1) (2 * (m 1).1) (2 * (m 2).1)
      (2 * (m 3).1) (2 * (m 4).1) (2 * (m 5).1) := by
  rw [isAdmissibleTetrahedron_def]
  simp only [isAdmissibleTriple_two_mul_iff]
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [sixTupleOf_zero, sixTupleOf_one, sixTupleOf_two, sixTupleOf_three,
        sixTupleOf_four, sixTupleOf_five, Fin.val_zero, Fin.val_one, Fin.val_two]
      omega

private lemma tv70OrbitValAlg_eq_zero_of_not {K : Type*} [Field K] (q : K) (s : ℕ → K)
    {m : Fin 6 → Fin 3} (hm : ¬ IsSevenEvenOrbitRep m) : tv70OrbitValAlg q s m = 0 := by
  rw [isSevenEvenOrbitRep_def] at hm; simp only [not_or] at hm
  rcases hm with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  simp [tv70OrbitValAlg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

private lemma tv70OrbitVal_eq_zero_of_not (q : ℂ) {m : Fin 6 → Fin 3}
    (hm : ¬ IsSevenEvenOrbitRep m) : tv70OrbitVal q m = 0 := by
  rw [isSevenEvenOrbitRep_def] at hm; simp only [not_or] at hm
  rcases hm with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  simp [tv70OrbitVal, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

private lemma le_zero_of_toLex_le {m x : Fin 6 → Fin 3} (h : toLex m ≤ toLex x) : m 0 ≤ x 0 := by
  by_contra hlt
  have hgt : x 0 < m 0 := lt_of_not_ge hlt
  have hxl : toLex x < toLex m :=
    toLex_lt_iff_fin6.mpr ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), hgt⟩
  exact not_lt_of_ge h hxl

private lemma le_one_of_toLex_le {m x : Fin 6 → Fin 3} (h : toLex m ≤ toLex x)
    (hx0 : x 0 = m 0) : m 1 ≤ x 1 := by
  by_contra hlt
  have hgt : x 1 < m 1 := lt_of_not_ge hlt
  have hxl : toLex x < toLex m :=
    toLex_lt_iff_fin6.mpr ⟨1, fun j hj ↦ by
      have hj0 : j = 0 := Fin.ext (by simp at hj; omega)
      subst hj0; exact hx0, hgt⟩
  exact not_lt_of_ge h hxl

private lemma orbitMin_ineq {m : Fin 6 → Fin 3}
    (hm : ∀ σ : Equiv.Perm (Fin 4), toLex m ≤ toLex (tetrahedralAct σ m)) :
    m 0 ≤ m 1 ∧ m 1 ≤ m 2 ∧ m 0 ≤ m 3 ∧ m 0 ≤ m 4 ∧ m 0 ≤ m 5 := by
  have sw02 : Equiv.swap (0 : Fin 4) 2 = Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 1 2 := by
    ext i; fin_cases i <;> decide
  have sw13 : Equiv.swap (1 : Fin 4) 3 = Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 2 3 := by
    ext i; fin_cases i <;> decide
  have sw03 : Equiv.swap (0 : Fin 4) 3 = Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 0 1 := by
    ext i; fin_cases i <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := le_zero_of_toLex_le (hm (Equiv.swap 0 2))
    rw [sw02, tetrahedralAct_mul, tetrahedralAct_mul, tetrahedralAct_s1, tetrahedralAct_s0,
      tetrahedralAct_s1] at h
    have idx : s1Edge (s0Edge (s1Edge 0)) = 1 := by decide
    simpa [idx] using h
  · have h := le_one_of_toLex_le (hm (Equiv.swap 0 1)) (by
      rw [tetrahedralAct_s0]; exact congrArg m (by decide : s0Edge 0 = 0))
    rw [tetrahedralAct_s0] at h
    exact (congrArg m (by decide : s0Edge 1 = 2)) ▸ h
  · have h := le_zero_of_toLex_le (hm (Equiv.swap 0 2 * Equiv.swap 1 3))
    rw [sw02, sw13] at h
    simp only [tetrahedralAct_mul, tetrahedralAct_s1, tetrahedralAct_s0, tetrahedralAct_s2] at h
    have idx : s2Edge (s1Edge (s2Edge (s1Edge (s0Edge (s1Edge 0))))) = 3 := by decide
    simpa [idx] using h
  · have h := le_zero_of_toLex_le (hm (Equiv.swap 1 3))
    rw [sw13] at h
    simp only [tetrahedralAct_mul, tetrahedralAct_s2, tetrahedralAct_s1] at h
    have idx : s2Edge (s1Edge (s2Edge 0)) = 4 := by decide
    simpa [idx] using h
  · have h := le_zero_of_toLex_le (hm (Equiv.swap 0 3))
    rw [sw03, sw13] at h
    simp only [tetrahedralAct_mul, tetrahedralAct_s0, tetrahedralAct_s2, tetrahedralAct_s1] at h
    have idx : s0Edge (s2Edge (s1Edge (s2Edge (s0Edge 0)))) = 5 := by decide
    simpa [idx] using h

private def adm3Bool (a b c : Fin 3) : Bool :=
  decide (c.1 ≤ a.1 + b.1 ∧ a.1 ≤ b.1 + c.1 ∧ b.1 ≤ c.1 + a.1 ∧ a.1 + b.1 + c.1 + 2 ≤ 7)

private def isRepBool (m : Fin 6 → Fin 3) : Bool :=
  [(0,0,0,0,0,0), (0,0,0,1,1,1), (0,0,0,2,2,2), (0,1,1,0,1,1), (0,1,1,1,1,1),
   (0,1,1,1,2,2), (0,1,1,2,1,1), (0,1,1,2,2,2), (0,2,2,0,2,2), (0,2,2,1,2,2),
   (1,1,1,1,1,1), (1,1,1,1,1,2), (1,1,1,1,2,2), (1,1,1,2,2,2), (1,1,2,1,1,2),
   (1,1,2,1,2,2), (1,2,2,1,2,2)].any fun (a,b,c,d,e,f) ↦
    m 0 == a && m 1 == b && m 2 == c && m 3 == d && m 4 == e && m 5 == f

private lemma isSevenEvenOrbitRep_of_isRepBool {m : Fin 6 → Fin 3} (h : isRepBool m = true) :
    IsSevenEvenOrbitRep m := by
  simp only [isRepBool, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨_, hmem, ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩⟩
  have hm : m = sixTupleOf (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) := (sixTupleOf_eta m).symm
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [hm, h0, h1, h2, h3, h4, h5]; simp [IsSevenEvenOrbitRep]

private lemma isSevenEvenOrbitRep_of_coords (x0 x1 x2 x3 x4 x5 : Fin 3)
    (hm : ∀ σ : Equiv.Perm (Fin 4),
      toLex (sixTupleOf x0 x1 x2 x3 x4 x5) ≤
        toLex (tetrahedralAct σ (sixTupleOf x0 x1 x2 x3 x4 x5)))
    (hadm : IsAdmissibleTetrahedron 7 (2 * x0.1) (2 * x1.1) (2 * x2.1)
      (2 * x3.1) (2 * x4.1) (2 * x5.1)) :
    IsSevenEvenOrbitRep (sixTupleOf x0 x1 x2 x3 x4 x5) := by
  have hminBool : isOrbitMinBoolFin3 (sixTupleOf x0 x1 x2 x3 x4 x5) = true := by
    by_contra hf; exact not_isOrbitMinBoolFin3_of_forall hm (Bool.eq_false_iff.mpr hf)
  obtain ⟨h01, h12, _, _, _⟩ := by
    simpa [sixTupleOf_zero, sixTupleOf_one, sixTupleOf_two, sixTupleOf_three, sixTupleOf_four,
      sixTupleOf_five] using orbitMin_ineq hm
  have hadmBool : adm3Bool x0 x1 x2 = true ∧ adm3Bool x2 x3 x4 = true ∧
      adm3Bool x4 x5 x0 = true ∧ adm3Bool x1 x3 x5 = true := by
    rw [isAdmissibleTetrahedron_def] at hadm
    simp only [isAdmissibleTriple_two_mul_iff] at hadm
    simp only [adm3Bool, decide_eq_true_eq]
    exact ⟨hadm.1, hadm.2.1, hadm.2.2.1, hadm.2.2.2⟩
  have hx02 : (x0, x1, x2) ∈ ([(0,0,0), (0,1,1), (0,2,2), (1,1,1), (1,1,2), (1,2,2)] :
      List (Fin 3 × Fin 3 × Fin 3)) := by
    have fin3_cases : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    have hface1 := hadmBool.1
    simp only [adm3Bool, decide_eq_true_eq] at hface1
    rcases fin3_cases x0 with rfl | rfl | rfl <;> rcases fin3_cases x1 with rfl | rfl | rfl <;>
      rcases fin3_cases x2 with rfl | rfl | rfl <;> simp at h01 h12 hface1 ⊢
  have hcheck : ([(0,0,0), (0,1,1), (0,2,2), (1,1,1), (1,1,2), (1,2,2)] :
      List (Fin 3 × Fin 3 × Fin 3)).all (fun t ↦
        (List.finRange 3).all fun d ↦ (List.finRange 3).all fun e ↦
          (List.finRange 3).all fun f ↦
            if adm3Bool t.1 t.2.1 t.2.2 && adm3Bool t.2.2 d e &&
                adm3Bool e f t.1 && adm3Bool t.2.1 d f &&
                isOrbitMinBoolFin3 (sixTupleOf t.1 t.2.1 t.2.2 d e f)
            then isRepBool (sixTupleOf t.1 t.2.1 t.2.2 d e f) else true) = true := by
    simp_rw [sixTupleOf_def]; decide
  have hc := List.all_eq_true.mp hcheck (x0, x1, x2) hx02
  have hc' := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc
    x3 (List.mem_finRange x3)) x4 (List.mem_finRange x4)) x5 (List.mem_finRange x5)
  simp only [hadmBool.1, hadmBool.2.1, hadmBool.2.2.1, hadmBool.2.2.2, Bool.true_and,
    hminBool, ↓reduceIte] at hc'
  exact isSevenEvenOrbitRep_of_isRepBool hc'

private lemma isSevenEvenOrbitRep_of_admissible_orbitMin {m : Fin 6 → Fin 3}
    (hm : ∀ σ : Equiv.Perm (Fin 4), toLex m ≤ toLex (tetrahedralAct σ m))
    (hadm : IsAdmissibleTetrahedron 7 (2 * (m 0).1) (2 * (m 1).1) (2 * (m 2).1)
      (2 * (m 3).1) (2 * (m 4).1) (2 * (m 5).1)) : IsSevenEvenOrbitRep m := by
  rw [← sixTupleOf_eta m] at hm ⊢
  exact isSevenEvenOrbitRep_of_coords (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) hm hadm

private lemma isAdmissibleTetrahedron_two_mul_tetrahedralAct (σ : Equiv.Perm (Fin 4))
    (x : Fin 6 → Fin 3) :
    IsAdmissibleTetrahedron 7 (2 * (tetrahedralAct σ x 0).1) (2 * (tetrahedralAct σ x 1).1)
      (2 * (tetrahedralAct σ x 2).1) (2 * (tetrahedralAct σ x 3).1)
      (2 * (tetrahedralAct σ x 4).1) (2 * (tetrahedralAct σ x 5).1) ↔
    IsAdmissibleTetrahedron 7 (2 * (x 0).1) (2 * (x 1).1) (2 * (x 2).1)
      (2 * (x 3).1) (2 * (x 4).1) (2 * (x 5).1) := by
  let P : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Prop := fun a b c d e f ↦
    IsAdmissibleTetrahedron 7 (2 * a.1) (2 * b.1) (2 * c.1) (2 * d.1) (2 * e.1) (2 * f.1)
  have hSym : IsTetrahedrallySymmetric P := isTetrahedrallySymmetric_iff.mpr
    ⟨fun a b c d e f ↦ propext isAdmissibleTetrahedron_swap23_iff,
      fun a b c d e f ↦ propext isAdmissibleTetrahedron_swap13_iff,
      fun a b c d e f ↦ propext isAdmissibleTetrahedron_flip23_iff⟩
  have h := hSym.applySixTuple_tetrahedralAct σ x
  rw [applySixTuple_def, applySixTuple_def] at h
  exact h.to_iff

/-- A `Fin 3`-valued $6$-tuple `(a, b, c, d, e, f)` yields a 7-admissible even-colour tetrahedron
`(2a, 2b, 2c, 2d, 2e, 2f)` if and only if its canonical `Equiv.Perm (Fin 4)` orbit minimum is one
of the 17 listed representatives. -/
theorem isAdmissibleTetrahedron_two_mul_fin3_iff (a b c d e f : Fin 3) :
    IsAdmissibleTetrahedron 7 (2 * a.1) (2 * b.1) (2 * c.1) (2 * d.1) (2 * e.1) (2 * f.1) ↔
      IsSevenEvenOrbitRep (tetrahedralOrbitMin (sixTupleOf a b c d e f)) := by
  set x := sixTupleOf a b c d e f
  set m := tetrahedralOrbitMin x
  obtain ⟨σ, hσ⟩ := exists_tetrahedralAct_eq_tetrahedralOrbitMin x
  have hadm_iff : IsAdmissibleTetrahedron 7 (2 * a.1) (2 * b.1) (2 * c.1) (2 * d.1) (2 * e.1)
      (2 * f.1) ↔ IsAdmissibleTetrahedron 7 (2 * (m 0).1) (2 * (m 1).1) (2 * (m 2).1)
        (2 * (m 3).1) (2 * (m 4).1) (2 * (m 5).1) := by
    have h0 := isAdmissibleTetrahedron_two_mul_tetrahedralAct σ x
    rw [hσ] at h0
    simpa only [x, sixTupleOf_zero, sixTupleOf_one, sixTupleOf_two, sixTupleOf_three,
      sixTupleOf_four, sixTupleOf_five] using h0.symm
  rw [hadm_iff]
  have hm_le : ∀ τ : Equiv.Perm (Fin 4), toLex m ≤ toLex (tetrahedralAct τ m) := fun τ ↦ by
    have hle := tetrahedralOrbitMin_le (τ * σ) x
    rwa [tetrahedralAct_mul, hσ] at hle
  exact ⟨fun hm_adm ↦ isSevenEvenOrbitRep_of_admissible_orbitMin hm_le hm_adm,
    isSevenEvenOrbitRep_admissible⟩

/-- Outside the 17 nonzero orbits, `tv70TableSixJAlg` vanishes identically. -/
theorem tv70TableSixJAlg_eq_zero_of_not {K : Type*} [Field K] (q : K) (s : ℕ → K)
    {a b c d e f : Fin 3}
    (h : ¬ IsAdmissibleTetrahedron 7 (2 * a.1) (2 * b.1) (2 * c.1)
      (2 * d.1) (2 * e.1) (2 * f.1)) :
    tv70TableSixJAlg q s a b c d e f = 0 := by
  rw [isAdmissibleTetrahedron_two_mul_fin3_iff] at h
  exact tv70OrbitValAlg_eq_zero_of_not q s h

/-- Outside the 17 nonzero orbits, `tv70TableSixJ` vanishes identically. -/
theorem tv70TableSixJ_eq_zero_of_not (q : ℂ) {a b c d e f : Fin 3}
    (h : ¬ IsAdmissibleTetrahedron 7 (2 * a.1) (2 * b.1) (2 * c.1)
      (2 * d.1) (2 * e.1) (2 * f.1)) :
    tv70TableSixJ q a b c d e f = 0 := by
  rw [isAdmissibleTetrahedron_two_mul_fin3_iff] at h
  exact tv70OrbitVal_eq_zero_of_not q h

end OrbitClassification

/-! ### 5. Algebraic identification of `evenRacahSixJAlg 7 q s` with `tv70TableSixJAlg q s` -/

section AlgebraicIdentification

section HelperLemmas

variable {K : Type*} [Field K] {q : K} {s : ℕ → K}

private lemma qInt_ne_zero_seven (hq : IsPrimitiveRoot (q ^ 2) 7) (k : ℕ) (hk0 : 0 < k)
    (hk7 : k < 7) : quantumInteger q k ≠ 0 := by
  have hfac := quantumFactorial_ne_zero_of_isPrimitiveRoot_sq hq hk7
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
  rw [quantumFactorial_succ] at hfac
  exact right_ne_zero_of_mul hfac

private lemma s_ne_zero_seven (hq : IsPrimitiveRoot (q ^ 2) 7)
    (hs : ∀ k, 0 < k → k < 7 → s k ^ 2 = quantumInteger q k) (k : ℕ) (hk0 : 0 < k)
    (hk7 : k < 7) : s k ≠ 0 := by
  intro h0
  have hsq := hs k hk0 hk7
  rw [h0, zero_pow (by decide : 2 ≠ 0)] at hsq
  exact qInt_ne_zero_seven hq k hk0 hk7 hsq.symm

private lemma qFac_small (hd : q - q⁻¹ ≠ 0) :
    quantumFactorial q 0 = 1 ∧ quantumFactorial q 1 = 1 ∧
    quantumFactorial q 2 = quantumInteger q 2 ∧
    quantumFactorial q 3 = quantumInteger q 2 * quantumInteger q 3 ∧
    quantumFactorial q 4 = quantumInteger q 2 * quantumInteger q 3 * quantumInteger q 4 ∧
    quantumFactorial q 5 =
      quantumInteger q 2 * quantumInteger q 3 * quantumInteger q 4 * quantumInteger q 5 ∧
    quantumFactorial q 6 =
      quantumInteger q 2 * quantumInteger q 3 * quantumInteger q 4 * quantumInteger q 5 *
        quantumInteger q 6 := by
  have h1 : quantumFactorial q 1 = 1 := by rw [quantumFactorial_one, quantumInteger_one hd]
  have h2 : quantumFactorial q 2 = quantumInteger q 2 := by
    rw [quantumFactorial_succ, h1, one_mul]; rfl
  have h3 : quantumFactorial q 3 = quantumInteger q 2 * quantumInteger q 3 := by
    rw [quantumFactorial_succ, h2]; rfl
  have h4 : quantumFactorial q 4 =
      quantumInteger q 2 * quantumInteger q 3 * quantumInteger q 4 := by
    rw [quantumFactorial_succ, h3]; rfl
  have h5 : quantumFactorial q 5 =
      quantumInteger q 2 * quantumInteger q 3 * quantumInteger q 4 * quantumInteger q 5 := by
    rw [quantumFactorial_succ, h4]; rfl
  have h6 : quantumFactorial q 6 =
      quantumInteger q 2 * quantumInteger q 3 * quantumInteger q 4 * quantumInteger q 5 *
        quantumInteger q 6 := by
    rw [quantumFactorial_succ, h5]; rfl
  exact ⟨quantumFactorial_zero q, h1, h2, h3, h4, h5, h6⟩

private lemma qFac_seven (hq : IsPrimitiveRoot (q ^ 2) 7) : quantumFactorial q 7 = 0 := by
  rw [quantumFactorial_succ, show ((6 : ℕ) : ℤ) + 1 = ((7 : ℕ) : ℤ) by norm_num,
    quantumInteger_self_of_isPrimitiveRoot_sq hq, mul_zero]

private lemma qFacSqrt_small (hs1 : s 1 = 1) :
    quantumFactorialSqrt s 0 = 1 ∧ quantumFactorialSqrt s 1 = 1 ∧
    quantumFactorialSqrt s 2 = s 2 ∧ quantumFactorialSqrt s 3 = s 2 * s 3 ∧
    quantumFactorialSqrt s 4 = s 2 * s 3 * s 4 ∧
    quantumFactorialSqrt s 5 = s 2 * s 3 * s 4 * s 5 ∧
    quantumFactorialSqrt s 6 = s 2 * s 3 * s 4 * s 5 * s 6 := by
  have h1 : quantumFactorialSqrt s 1 = 1 := by rw [quantumFactorialSqrt_one, hs1]
  have h2 : quantumFactorialSqrt s 2 = s 2 := by rw [quantumFactorialSqrt_succ, h1, one_mul]
  have h3 : quantumFactorialSqrt s 3 = s 2 * s 3 := by rw [quantumFactorialSqrt_succ, h2]
  have h4 : quantumFactorialSqrt s 4 = s 2 * s 3 * s 4 := by rw [quantumFactorialSqrt_succ, h3]
  have h5 : quantumFactorialSqrt s 5 = s 2 * s 3 * s 4 * s 5 := by
    rw [quantumFactorialSqrt_succ, h4]
  have h6 : quantumFactorialSqrt s 6 = s 2 * s 3 * s 4 * s 5 * s 6 := by
    rw [quantumFactorialSqrt_succ, h5]
  exact ⟨quantumFactorialSqrt_zero s, h1, h2, h3, h4, h5, h6⟩

private lemma racahDeltaAlg_vals (hs1 : s 1 = 1)
    (hs : ∀ k, 0 < k → k < 7 → s k ^ 2 = quantumInteger q k)
    (hq : IsPrimitiveRoot (q ^ 2) 7) :
    racahDeltaAlg s 0 0 0 = 1 ∧
    racahDeltaAlg s 0 2 2 = 1 / s 3 ∧
    racahDeltaAlg s 0 4 4 = 1 / s 5 ∧
    racahDeltaAlg s 2 2 2 = 1 / (s 2 * s 3 * s 4) ∧
    racahDeltaAlg s 2 2 4 = s 2 / (s 3 * s 4 * s 5) ∧
    racahDeltaAlg s 2 4 4 = 1 / (s 4 * s 5 * s 6) := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6⟩ := qFacSqrt_small hs1
  have s2 := s_ne_zero_seven hq hs 2 (by decide) (by decide)
  have s3 := s_ne_zero_seven hq hs 3 (by decide) (by decide)
  have s4 := s_ne_zero_seven hq hs 4 (by decide) (by decide)
  have s5 := s_ne_zero_seven hq hs 5 (by decide) (by decide)
  have s6 := s_ne_zero_seven hq hs 6 (by decide) (by decide)
  simp only [racahDeltaAlg_def]
  refine ⟨by norm_num [f0, f1], by norm_num [f0, f2, f3]; field_simp,
    by norm_num [f0, f4, f5]; field_simp, by norm_num [f1, f4],
    by norm_num [f0, f2, f5]; field_simp, by norm_num [f1, f3, f6]; field_simp⟩

end HelperLemmas

private lemma evenRacah_rep_eq {K : Type*} [Field K] {q : K} {s : ℕ → K}
    (hq : IsPrimitiveRoot (q ^ 2) 7) (hs1 : s 1 = 1)
    (hs : ∀ k, 0 < k → k < 7 → s k ^ 2 = quantumInteger q k)
    {m : Fin 6 → Fin 3} (hm : IsSevenEvenOrbitRep m) :
    evenRacahSixJAlg 7 q s (m 0).1 (m 1).1 (m 2).1 (m 3).1 (m 4).1 (m 5).1 =
      tv70OrbitValAlg q s m := by
  have hd : q - q⁻¹ ≠ 0 :=
    sub_inv_ne_zero_of_isPrimitiveRoot_sq hq (by decide : 2 ≤ 7)
  have h2 : quantumInteger q 2 ≠ 0 := qInt_ne_zero_seven hq 2 (by decide) (by decide)
  have h3 : quantumInteger q 3 ≠ 0 := qInt_ne_zero_seven hq 3 (by decide) (by decide)
  have h4 : quantumInteger q 4 ≠ 0 := qInt_ne_zero_seven hq 4 (by decide) (by decide)
  have h5 : quantumInteger q 5 ≠ 0 := qInt_ne_zero_seven hq 5 (by decide) (by decide)
  have h6 : quantumInteger q 6 ≠ 0 := qInt_ne_zero_seven hq 6 (by decide) (by decide)
  have s2 := s_ne_zero_seven hq hs 2 (by decide) (by decide)
  have s3 := s_ne_zero_seven hq hs 3 (by decide) (by decide)
  have s4 := s_ne_zero_seven hq hs 4 (by decide) (by decide)
  have s5 := s_ne_zero_seven hq hs 5 (by decide) (by decide)
  have s6 := s_ne_zero_seven hq hs 6 (by decide) (by decide)
  have sq2 : s 2 ^ 2 = quantumInteger q 2 := hs 2 (by decide) (by decide)
  have sq3 : s 3 ^ 2 = quantumInteger q 3 := hs 3 (by decide) (by decide)
  have sq4 : s 4 ^ 2 = quantumInteger q 4 := hs 4 (by decide) (by decide)
  have sq5 : s 5 ^ 2 = quantumInteger q 5 := hs 5 (by decide) (by decide)
  have sq6 : s 6 ^ 2 = quantumInteger q 6 := hs 6 (by decide) (by decide)
  have sq4_2 : s 2 ^ 4 = quantumInteger q 2 ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq2]
  have sq4_3 : s 3 ^ 4 = quantumInteger q 3 ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq3]
  have sq4_4 : s 4 ^ 4 = quantumInteger q 4 ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq4]
  have sq4_5 : s 5 ^ 4 = quantumInteger q 5 ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq5]
  have sq4_6 : s 6 ^ 4 = quantumInteger q 6 ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq6]
  obtain ⟨f0, f1, f2, f3, f4, f5, f6⟩ := qFac_small hd
  have f7 := qFac_seven hq
  obtain ⟨d000, d022, d044, d222, d224, d244⟩ := racahDeltaAlg_vals hs1 hs hq
  have d202 : racahDeltaAlg s 2 0 2 = 1 / s 3 := by rw [racahDeltaAlg_swap12, d022]
  have d220 : racahDeltaAlg s 2 2 0 = 1 / s 3 := by rw [racahDeltaAlg_rot, d022]
  have d404 : racahDeltaAlg s 4 0 4 = 1 / s 5 := by rw [racahDeltaAlg_swap12, d044]
  have d424 : racahDeltaAlg s 4 2 4 = 1 / (s 4 * s 5 * s 6) := by rw [racahDeltaAlg_swap12, d244]
  have d242 : racahDeltaAlg s 2 4 2 = s 2 / (s 3 * s 4 * s 5) := by rw [racahDeltaAlg_swap23, d224]
  have d422 : racahDeltaAlg s 4 2 2 = s 2 / (s 3 * s 4 * s 5) := by
    rw [racahDeltaAlg_swap13, racahDeltaAlg_swap12, d224]
  have hadm := isSevenEvenOrbitRep_admissible hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [sixTupleOf_zero, sixTupleOf_one, sixTupleOf_two, sixTupleOf_three,
      sixTupleOf_four, sixTupleOf_five, Fin.val_zero, Fin.val_one, Fin.val_two] at hadm
    rw [evenRacahSixJAlg_def]
    simp only [hadm, ↓reduceIte, sixTupleOf_zero, sixTupleOf_one, sixTupleOf_two, sixTupleOf_three,
      sixTupleOf_four, sixTupleOf_five, Fin.val_zero, Fin.val_one, Fin.val_two,
      racahAlpha_def, racahBeta_def, racahSumTerm_def, tv70OrbitValAlg, sixTupleOf_eq_iff]
    first
    | (norm_num [Finset.sum_Icc_succ_top, f0, f1, f2, f3, f4, f5, f6, f7,
        d000, d022, d044, d222, d224, d244, d202, d220, d404, d424, d242, d422]; done)
    | (norm_num [Finset.sum_Icc_succ_top, f0, f1, f2, f3, f4, f5, f6, f7,
        d000, d022, d044, d222, d224, d244, d202, d220, d404, d424, d242, d422]
       field_simp; done)
    | (norm_num [Finset.sum_Icc_succ_top, f0, f1, f2, f3, f4, f5, f6, f7,
        d000, d022, d044, d222, d224, d244, d202, d220, d404, d424, d242, d422]
       field_simp
       simp only [sq2, sq3, sq4, sq5, sq6, sq4_2, sq4_3, sq4_4, sq4_5, sq4_6]; done)
    | (norm_num [Finset.sum_Icc_succ_top, f0, f1, f2, f3, f4, f5, f6, f7,
        d000, d022, d044, d222, d224, d244, d202, d220, d404, d424, d242, d422]
       field_simp
       simp only [sq2, sq3, sq4, sq5, sq6, sq4_2, sq4_3, sq4_4, sq4_5, sq4_6]
       ring)

private lemma isTetrahedrallySymmetric_evenRacahSixJAlg {K : Type*} [Field K]
    (r : ℕ) (q : K) (s : ℕ → K) (n : ℕ) :
    IsTetrahedrallySymmetric
      (fun a b c d e f : Fin n ↦ evenRacahSixJAlg r q s a.1 b.1 c.1 d.1 e.1 f.1) :=
  isTetrahedrallySymmetric_iff.mpr
    ⟨fun a b c d e f ↦ evenRacahSixJAlg_swap23 r q s a.1 b.1 c.1 d.1 e.1 f.1,
      fun a b c d e f ↦ evenRacahSixJAlg_swap13 r q s a.1 b.1 c.1 d.1 e.1 f.1,
      fun a b c d e f ↦ evenRacahSixJAlg_flip23 r q s a.1 b.1 c.1 d.1 e.1 f.1⟩

/-- **Section 2 (`Theorem:Symbols`, factorwise-root form over any field)**: for any field `K`,
any `q : K` with `IsPrimitiveRoot (q ^ 2) 7`, and any factorwise square-root sequence `s` with
`s 1 = 1` and `s k ^ 2 = [k]_q` for `0 < k < 7`, `evenRacahSixJAlg 7 q s` coincides identically
with the 17-orbit explicit table `tv70TableSixJAlg q s`. -/
theorem evenRacahSixJAlg_seven_eq_tv70TableSixJAlg {K : Type*} [Field K] {q : K} {s : ℕ → K}
    (hq : IsPrimitiveRoot (q ^ 2) 7) (hs1 : s 1 = 1)
    (hs : ∀ k, 0 < k → k < 7 → s k ^ 2 = quantumInteger q k) (a b c d e f : Fin 3) :
    evenRacahSixJAlg 7 q s a.1 b.1 c.1 d.1 e.1 f.1 = tv70TableSixJAlg q s a b c d e f := by
  have hSym1 := isTetrahedrallySymmetric_evenRacahSixJAlg 7 q s 3
  have hSym2 := isTetrahedrallySymmetric_tv70TableSixJAlg q s
  have h1 := hSym1.applySixTuple_tetrahedralOrbitMin (sixTupleOf a b c d e f)
  have h2 := hSym2.applySixTuple_tetrahedralOrbitMin (sixTupleOf a b c d e f)
  simp only [applySixTuple_sixTupleOf] at h1 h2
  rw [← h1, ← h2]
  set x := sixTupleOf a b c d e f
  set m := tetrahedralOrbitMin x
  obtain ⟨σ, hσ⟩ := exists_tetrahedralAct_eq_tetrahedralOrbitMin x
  have hm_le : ∀ τ : Equiv.Perm (Fin 4), toLex m ≤ toLex (tetrahedralAct τ m) := fun τ ↦ by
    have hle := tetrahedralOrbitMin_le (τ * σ) x
    rwa [tetrahedralAct_mul, hσ] at hle
  by_cases hadm : IsAdmissibleTetrahedron 7 (2 * (m 0).1) (2 * (m 1).1) (2 * (m 2).1)
      (2 * (m 3).1) (2 * (m 4).1) (2 * (m 5).1)
  · have hm_rep := isSevenEvenOrbitRep_of_admissible_orbitMin hm_le hadm
    rw [applySixTuple_def, evenRacah_rep_eq hq hs1 hs hm_rep, applySixTuple_def,
      tv70TableSixJAlg_def, sixTupleOf_eta, tetrahedralOrbitMin_idem]
  · have hm_not : ¬ IsSevenEvenOrbitRep m := fun hrep ↦ hadm (isSevenEvenOrbitRep_admissible hrep)
    rw [applySixTuple_def, evenRacahSixJAlg_eq_zero_of_not q s hadm, applySixTuple_def,
      tv70TableSixJAlg_def, sixTupleOf_eta, tetrahedralOrbitMin_idem,
      tv70OrbitValAlg_eq_zero_of_not q s hm_not]

/-- Bridge from `racahSixJAlg 7 q iUnit s` on even colours `(2a, 2b, 2c, 2d, 2e, 2f)` to
`tv70TableSixJAlg q s a b c d e f` when `iUnit ^ 2 = -1`. -/
theorem racahSixJAlg_seven_two_mul_eq_tv70TableSixJAlg {K : Type*} [Field K] {q iUnit : K}
    {s : ℕ → K} (hq : IsPrimitiveRoot (q ^ 2) 7) (hi : iUnit ^ 2 = -1) (hs1 : s 1 = 1)
    (hs : ∀ k, 0 < k → k < 7 → s k ^ 2 = quantumInteger q k) (a b c d e f : Fin 3) :
    racahSixJAlg 7 q iUnit s (2 * a.1) (2 * b.1) (2 * c.1) (2 * d.1) (2 * e.1) (2 * f.1) =
      tv70TableSixJAlg q s a b c d e f := by
  rw [racahSixJAlg_two_mul_eq_evenRacahSixJAlg 7 q hi,
    evenRacahSixJAlg_seven_eq_tv70TableSixJAlg hq hs1 hs]

end AlgebraicIdentification

/-! ### 6. Complex positive-chamber identification (`Theorem:Symbols`) -/

section ComplexIdentification

private lemma ofReal_qInt_re {q : ℂ} (hq : ‖q‖ = 1) (k : ℤ) :
    ((quantumInteger q k).re : ℂ) = quantumInteger q k :=
  ofReal_re_quantumInteger_of_norm_eq_one hq k

/-- In the positive chamber (`‖q‖ = 1` and `(quantumInteger q k).re > 0` for `0 < k < 7`),
the single-radical table `tv70TableSixJ q` agrees identically with the factorwise-root table
`tv70TableSixJAlg q (fun k ↦ realComplexSqrt (quantumInteger q k).re)`. -/
theorem tv70TableSixJ_eq_tv70TableSixJAlg_of_pos {q : ℂ} (hq : ‖q‖ = 1)
    (hpos : ∀ k : ℕ, 0 < k → k < 7 → 0 < (quantumInteger q k).re) (a b c d e f : Fin 3) :
    tv70TableSixJ q a b c d e f =
      tv70TableSixJAlg q (fun k ↦ realComplexSqrt (quantumInteger q k).re) a b c d e f := by
  have p2 : 0 < (quantumInteger q 2).re := hpos 2 (by decide) (by decide)
  have p3 : 0 < (quantumInteger q 3).re := hpos 3 (by decide) (by decide)
  have p5 : 0 < (quantumInteger q 5).re := hpos 5 (by decide) (by decide)
  have p6 : 0 < (quantumInteger q 6).re := hpos 6 (by decide) (by decide)
  have q2r := ofReal_qInt_re hq 2; have q3r := ofReal_qInt_re hq 3
  have q5r := ofReal_qInt_re hq 5; have q6r := ofReal_qInt_re hq 6
  have e35 : realComplexSqrt (quantumInteger q 3 * quantumInteger q 5).re =
      realComplexSqrt (quantumInteger q 3).re * realComplexSqrt (quantumInteger q 5).re := by
    conv_lhs => rw [← q3r, ← q5r, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact realComplexSqrt_mul_of_nonneg p3.le p5.le
  have e2635 : realComplexSqrt ((quantumInteger q 2 * quantumInteger q 6 /
        (quantumInteger q 3 * quantumInteger q 5)).re) =
      (realComplexSqrt (quantumInteger q 2).re * realComplexSqrt (quantumInteger q 6).re) /
        (realComplexSqrt (quantumInteger q 3).re * realComplexSqrt (quantumInteger q 5).re) := by
    conv_lhs =>
      rw [← q2r, ← q6r, ← q3r, ← q5r, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_div, Complex.ofReal_re]
    rw [realComplexSqrt_div_of_nonneg (mul_pos p2 p6).le (mul_pos p3 p5).le,
      realComplexSqrt_mul_of_nonneg p2.le p6.le, realComplexSqrt_mul_of_nonneg p3.le p5.le]
  have e2356 : realComplexSqrt (quantumInteger q 2 * quantumInteger q 3 *
        quantumInteger q 5 * quantumInteger q 6).re =
      realComplexSqrt (quantumInteger q 2).re * realComplexSqrt (quantumInteger q 3).re *
        realComplexSqrt (quantumInteger q 5).re * realComplexSqrt (quantumInteger q 6).re := by
    conv_lhs =>
      rw [← q2r, ← q3r, ← q5r, ← q6r, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [realComplexSqrt_mul_of_nonneg (mul_pos (mul_pos p2 p3) p5).le p6.le,
      realComplexSqrt_mul_of_nonneg (mul_pos p2 p3).le p5.le,
      realComplexSqrt_mul_of_nonneg p2.le p3.le]
  rw [tv70TableSixJ_def, tv70TableSixJAlg_def]
  set m := tetrahedralOrbitMin (sixTupleOf a b c d e f)
  by_cases hrep : IsSevenEvenOrbitRep m
  · rcases hrep with hm | hm | hm | hm | hm | hm | hm | hm | hm |
        hm | hm | hm | hm | hm | hm | hm | hm <;>
      · rw [hm]
        simp only [tv70OrbitVal, tv70OrbitValAlg, sixTupleOf_eq_iff, e35, e2635, e2356]
        first | (simp; done) | (simp; ring)
  · rw [tv70OrbitVal_eq_zero_of_not q hrep, tv70OrbitValAlg_eq_zero_of_not q _ hrep]

/-- **Section 2 (`Theorem:Symbols`, positive-chamber complex form)**: whenever `‖q‖ = 1`,
`IsPrimitiveRoot (q ^ 2) 7`, and `(quantumInteger q k).re > 0` for `0 < k < 7`, the complex
Racah–Wigner $6j$-symbols `racahSixJ 7 q` on even colours `(2a, 2b, 2c, 2d, 2e, 2f)` agree
identically with `tv70TableSixJ q a b c d e f`. -/
theorem racahSixJ_seven_eq_tv70TableSixJ_of_pos {q : ℂ} (hqNorm : ‖q‖ = 1)
    (hqPrim : IsPrimitiveRoot (q ^ 2) 7)
    (hpos : ∀ k : ℕ, 0 < k → k < 7 → 0 < (quantumInteger q k).re) (a b c d e f : Fin 3) :
    racahSixJ 7 q (2 * a.1) (2 * b.1) (2 * c.1) (2 * d.1) (2 * e.1) (2 * f.1) =
      tv70TableSixJ q a b c d e f := by
  have hd : q - q⁻¹ ≠ 0 := sub_inv_ne_zero_of_isPrimitiveRoot_sq hqPrim (by decide : 2 ≤ 7)
  have hs1 : realComplexSqrt (quantumInteger q 1).re = 1 := by
    simp [quantumInteger_one hd]
  have hs : ∀ k : ℕ, 0 < k → k < 7 →
      realComplexSqrt (quantumInteger q k).re ^ 2 = quantumInteger q k := fun k _ _ ↦ by
    rw [sq_realComplexSqrt, ofReal_re_quantumInteger_of_norm_eq_one hqNorm]
  rw [racahSixJ_eq_racahSixJAlg_of_pos hqNorm hpos,
    racahSixJAlg_seven_two_mul_eq_tv70TableSixJAlg hqPrim Complex.I_sq hs1 hs,
    tv70TableSixJ_eq_tv70TableSixJAlg_of_pos hqNorm hpos]

/-- **Section 2 (`Theorem:Symbols`, canonical root `q = exp(π i / 7)`)**: at
`turaevViroRoot 7`, every even-colour Racah–Wigner $6j$-symbol equals `tv70TableSixJ`. -/
theorem racahSixJ_seven_turaevViroRoot_eq_tv70TableSixJ (a b c d e f : Fin 3) :
    racahSixJ 7 (turaevViroRoot 7)
        (2 * a.1) (2 * b.1) (2 * c.1) (2 * d.1) (2 * e.1) (2 * f.1) =
      tv70TableSixJ (turaevViroRoot 7) a b c d e f :=
  racahSixJ_seven_eq_tv70TableSixJ_of_pos (norm_turaevViroRoot 7)
    (isPrimitiveRoot_turaevViroRoot_sq (by decide : 2 ≤ 7))
    (@quantumInteger_turaevViroRoot_re_pos 7) a b c d e f

/-- On `C_7 = Fin 6`, the homologically trivial zero-extension `homologicallyTrivialSixJ` of
`tv70TableSixJ (turaevViroRoot 7)` agrees with `racahSixJ 7 (turaevViroRoot 7)` on all-even
tuples and vanishes whenever at least one colour is odd. -/
theorem homologicallyTrivialSixJ_tv70TableSixJ_spec (i j k l m n : Fin 6) :
    (Even i.1 ∧ Even j.1 ∧ Even k.1 ∧ Even l.1 ∧ Even m.1 ∧ Even n.1 →
      homologicallyTrivialSixJ (tv70TableSixJ (turaevViroRoot 7)) i j k l m n =
        racahSixJ 7 (turaevViroRoot 7) i.1 j.1 k.1 l.1 m.1 n.1) ∧
    (¬ (Even i.1 ∧ Even j.1 ∧ Even k.1 ∧ Even l.1 ∧ Even m.1 ∧ Even n.1) →
      homologicallyTrivialSixJ (tv70TableSixJ (turaevViroRoot 7)) i j k l m n = 0) := by
  constructor
  · rintro ⟨hi, hj, hk, hl, hm, hn⟩
    obtain ⟨a, ha⟩ := (exists_evenFinEmbed_iff (n := 3) i).mpr hi
    obtain ⟨b, hb⟩ := (exists_evenFinEmbed_iff (n := 3) j).mpr hj
    obtain ⟨c, hc⟩ := (exists_evenFinEmbed_iff (n := 3) k).mpr hk
    obtain ⟨d, hd⟩ := (exists_evenFinEmbed_iff (n := 3) l).mpr hl
    obtain ⟨e, he⟩ := (exists_evenFinEmbed_iff (n := 3) m).mpr hm
    obtain ⟨f, hf⟩ := (exists_evenFinEmbed_iff (n := 3) n).mpr hn
    subst ha hb hc hd he hf
    rw [homologicallyTrivialSixJ_evenFinEmbed]
    simp only [val_evenFinEmbed]
    exact (racahSixJ_seven_turaevViroRoot_eq_tv70TableSixJ a b c d e f).symm
  · intro hodd
    simp only [homologicallyTrivialSixJ_def, ite_eq_right_iff]
    intro ⟨hi, hj, hk, hl, hm, hn⟩
    exact absurd ⟨⟨i.1 / 2, by omega⟩, ⟨j.1 / 2, by omega⟩, ⟨k.1 / 2, by omega⟩,
      ⟨l.1 / 2, by omega⟩, ⟨m.1 / 2, by omega⟩, ⟨n.1 / 2, by omega⟩⟩ hodd

end ComplexIdentification

end Papers.arxiv_2310_05802
