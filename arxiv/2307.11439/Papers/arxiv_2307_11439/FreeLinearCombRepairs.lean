module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_11439.FreeLinearComb

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Erratum Refutation and Two-Sided Shift Repairs for `\label{lem:free-with-coeff-SN}`

Standard-Lean-axioms refutation of the scalar circularity claim in Lemma
`\label{lem:free-with-coeff-SN}` (`\eqref{ConditionLinearComb2}`) when the conjugate right-shift
vanishing condition is omitted, together with sharp two-sided shift repairs for both arbitrary
families and pairs of linear combinations.

## Main declarations

- `witness_k2_erratum_moments`: exact moments $\mathcal{E}(s^* s) = 2 + 2 u_{(0\,1)}$,
  $\phi(s^* s) = \phi(s s^*) = 2$, and $\phi((s^* s)^2) = 12$ for the $k = 2$ counterexample.
- `noncircular_of_moments_two_twelve`: fourth-moment obstruction showing that $\phi(s^* s) =
  \phi(s s^*) = 2$ and $\phi((s^* s)^2) = 12 \ne 8$ forbid scalar circularity.
- `not_lem_free_with_coeff_SN_without_right_shift`: standard-Lean-axioms disproof of
  `\label{lem:free-with-coeff-SN}` item 2 without right-shift vanishing.
- `isStarFreelyIndependent_linearComb_of_right_shift`,
  `isStarFreelyIndependent_pair_linearComb_of_right_shift`: sharp two-sided shift repairs yielding
  scalar semicircular systems, $*$-freeness, and convergence in $*$-distribution.

## Source correspondence

Formalizes the scalar circularity and $*$-freeness part of Lemma `\label{lem:free-with-coeff-SN}`
(`\eqref{ConditionLinearComb2}`) in `arXiv:2307.11439v1`.

## Formalization Notes

In `arXiv:2307.11439v1` (`tensor-hyper.tex:482-511`), Lemma `\label{lem:free-with-coeff-SN}`
requires only the left-shift vanishing condition `\eqref{ConditionLinearComb2}` for
$\mathcal{E}(s s^*)$, omitting the conjugate right-shift condition $\sum_{\mu_1, \mu_2}
a(\mu_1, \eta \mu_2) \overline{a(\mu_1, \mu_2)} = 0$ ($\eta \ne 1$) needed for $\mathcal{E}(s^* s)$
to be scalar.
-/

public section

open Filter Finset MeasureTheory TauCeti
open scoped ComplexConjugate Matrix Topology SkGroupAlgStar

namespace Papers.arxiv_2307_11439

local notation3 "SkAlg " k:arg => MonoidAlgebra ℂ (Equiv.Perm (Fin k))
local notation3 "NCFin " n:arg => NoncrossingPartition (univ : Finset (Fin n))

section LinearCombRepairs

private noncomputable def ncFourPair12 : NCFin 4 :=
  ⟨Finpartition.splitPartition univ ({0, 1} : Finset (Fin 4)) (by simp) (subset_univ _),
    Finpartition.isNoncrossing_splitPartition fun a ha c hc b _ hab hbc ↦ by
      fin_cases a <;> fin_cases c <;> fin_cases b <;> simp_all⟩

private noncomputable def ncFourPair03 : NCFin 4 :=
  ⟨Finpartition.splitPartition univ ({1, 2} : Finset (Fin 4)) (by simp) (subset_univ _),
    Finpartition.isNoncrossing_splitPartition fun a ha c hc b _ hab hbc ↦ by
      fin_cases a <;> fin_cases c <;> fin_cases b <;> simp_all⟩

private lemma ncFourPair12_parts :
    ncFourPair12.1.parts = ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) := by
  have hs : (univ \ ({0, 1} : Finset (Fin 4))) = {2, 3} := by decide
  have hne : (univ \ ({0, 1} : Finset (Fin 4))).Nonempty := ⟨2, by rw [hs]; simp⟩
  dsimp only [ncFourPair12]
  rw [Finpartition.parts_splitPartition hne, hs]

private lemma ncFourPair03_parts :
    ncFourPair03.1.parts = ({{1, 2}, {0, 3}} : Finset (Finset (Fin 4))) := by
  have hs : (univ \ ({1, 2} : Finset (Fin 4))) = {0, 3} := by decide
  have hne : (univ \ ({1, 2} : Finset (Fin 4))).Nonempty := ⟨0, by rw [hs]; simp⟩
  dsimp only [ncFourPair03]
  rw [Finpartition.parts_splitPartition hne, hs]

private lemma ncFourPair12_ne_ncFourPair03 : ncFourPair12 ≠ ncFourPair03 := by
  intro h
  have h1 : ({0, 1} : Finset (Fin 4)) ∈ ncFourPair12.1.parts ↔
      ({0, 1} : Finset (Fin 4)) ∈ ncFourPair03.1.parts := by rw [h]
  rw [ncFourPair12_parts, ncFourPair03_parts] at h1
  revert h1; decide

private lemma ncFour_filter_isPairing :
    (univ : Finset (NCFin 4)).filter (fun ξ ↦ ξ.1.IsPairing) = {ncFourPair12, ncFourPair03} := by
  ext ξ; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · intro hpair
    have hpart_eq : ∀ {x b : Fin 4}, b ∈ ξ.1.part x → b ≠ x → ξ.1.part x = {x, b} :=
      fun {x b} hb hne ↦ (Finset.eq_of_subset_of_card_le
        (fun z hz ↦ by
          rcases (by simpa using hz : z = x ∨ z = b) with hzx | hzb
          · rw [hzx]; exact ξ.1.mem_part_self.2 (mem_univ x)
          · rw [hzb]; exact hb)
        (by rw [Finpartition.isPairing_iff_part.1 hpair x (mem_univ x),
          card_pair hne.symm])).symm
    obtain ⟨b₀, ⟨hb₀m, hb₀n⟩, _⟩ :=
      Finpartition.IsPairing.existsUnique_mem_part_ne hpair (mem_univ (0 : Fin 4))
    have h0 := hpart_eq hb₀m hb₀n
    fin_cases b₀
    · exact absurd rfl hb₀n
    · obtain ⟨b₂, ⟨hb₂m, hb₂n⟩, _⟩ :=
        Finpartition.IsPairing.existsUnique_mem_part_ne hpair (mem_univ (2 : Fin 4))
      have hb₂_0 : b₂ ≠ 0 := fun h ↦ by
        have hp := (ξ.1.mem_part_iff_part_eq_part (mem_univ 0) (mem_univ 2)).1 (h ▸ hb₂m)
        have h2 : (2 : Fin 4) ∈ ξ.1.part 0 := by rw [hp]; exact ξ.1.mem_part_self.2 (mem_univ 2)
        rw [h0] at h2; revert h2; decide
      have hb₂_1 : b₂ ≠ 1 := fun h ↦ by
        have hp := (ξ.1.mem_part_iff_part_eq_part (mem_univ 1) (mem_univ 2)).1 (h ▸ hb₂m)
        have h10 : ξ.1.part 1 = ξ.1.part 0 :=
          (ξ.1.mem_part_iff_part_eq_part (mem_univ 1) (mem_univ 0)).1 (by rw [h0]; simp)
        have h2 : (2 : Fin 4) ∈ ξ.1.part 0 := by
          rw [← h10, hp]; exact ξ.1.mem_part_self.2 (mem_univ 2)
        rw [h0] at h2; revert h2; decide
      have hb₂_eq : b₂ = 3 := by
        have hlt := b₂.isLt
        have h0' : b₂.val ≠ 0 := Fin.val_ne_of_ne hb₂_0
        have h1' : b₂.val ≠ 1 := Fin.val_ne_of_ne hb₂_1
        have h2' : b₂.val ≠ 2 := Fin.val_ne_of_ne hb₂n
        exact Fin.ext (by omega)
      have h2 := hpart_eq (hb₂_eq ▸ hb₂m) (by decide)
      left; apply Subtype.ext; apply Finpartition.ext_of_part
      intro x _; fin_cases x
      · change ξ.1.part 0 = ncFourPair12.1.part 0
        rw [h0]; dsimp only [ncFourPair12]
        rw [Finpartition.part_splitPartition_of_mem (by simp)]; rfl
      · have h10 : ξ.1.part 1 = ξ.1.part 0 :=
          (ξ.1.mem_part_iff_part_eq_part (mem_univ 1) (mem_univ 0)).1 (by rw [h0]; simp)
        change ξ.1.part 1 = ncFourPair12.1.part 1
        rw [h10, h0]; dsimp only [ncFourPair12]
        rw [Finpartition.part_splitPartition_of_mem (by simp)]; rfl
      · change ξ.1.part 2 = ncFourPair12.1.part 2
        rw [h2]; dsimp only [ncFourPair12]
        rw [Finpartition.part_splitPartition_of_notMem (mem_univ _) (by decide)]; decide
      · have h32 : ξ.1.part 3 = ξ.1.part 2 :=
          (ξ.1.mem_part_iff_part_eq_part (mem_univ 3) (mem_univ 2)).1 (by rw [h2]; simp)
        change ξ.1.part 3 = ncFourPair12.1.part 3
        rw [h32, h2]; dsimp only [ncFourPair12]
        rw [Finpartition.part_splitPartition_of_notMem (mem_univ _) (by decide)]; decide
    · obtain ⟨b₃, ⟨hb₃m, hb₃n⟩, _⟩ :=
        Finpartition.IsPairing.existsUnique_mem_part_ne hpair (mem_univ (3 : Fin 4))
      have hb₃_0 : b₃ ≠ 0 := fun h ↦ by
        have hp := (ξ.1.mem_part_iff_part_eq_part (mem_univ 0) (mem_univ 3)).1 (h ▸ hb₃m)
        have h3 : (3 : Fin 4) ∈ ξ.1.part 0 := by rw [hp]; exact ξ.1.mem_part_self.2 (mem_univ 3)
        rw [h0] at h3; revert h3; decide
      have hb₃_2 : b₃ ≠ 2 := fun h ↦ by
        have hp := (ξ.1.mem_part_iff_part_eq_part (mem_univ 2) (mem_univ 3)).1 (h ▸ hb₃m)
        have h20 : ξ.1.part 2 = ξ.1.part 0 :=
          (ξ.1.mem_part_iff_part_eq_part (mem_univ 2) (mem_univ 0)).1 (by rw [h0]; simp)
        have h3 : (3 : Fin 4) ∈ ξ.1.part 0 := by
          rw [← h20, hp]; exact ξ.1.mem_part_self.2 (mem_univ 3)
        rw [h0] at h3; revert h3; decide
      have hb₃_eq : b₃ = 1 := by
        have hlt := b₃.isLt
        have h0' : b₃.val ≠ 0 := Fin.val_ne_of_ne hb₃_0
        have h2' : b₃.val ≠ 2 := Fin.val_ne_of_ne hb₃_2
        have h3' : b₃.val ≠ 3 := Fin.val_ne_of_ne hb₃n
        exact Fin.ext (by omega)
      have hp02 : ξ.1.part 0 = ξ.1.part 2 :=
        ((ξ.1.mem_part_iff_part_eq_part (mem_univ 2) (mem_univ 0)).1 (by rw [h0]; simp)).symm
      have hp13 : ξ.1.part 1 = ξ.1.part 3 :=
        (ξ.1.mem_part_iff_part_eq_part (mem_univ 1) (mem_univ 3)).1 (hb₃_eq ▸ hb₃m)
      have hp01 := ξ.2.part_eq_part (mem_univ 0) (mem_univ 1) hp02 hp13
        (by decide) (by decide) (by decide)
      have h1 : (1 : Fin 4) ∈ ξ.1.part 0 := by rw [hp01]; exact ξ.1.mem_part_self.2 (mem_univ 1)
      rw [h0] at h1; exact absurd h1 (by decide)
    · obtain ⟨b₁, ⟨hb₁m, hb₁n⟩, _⟩ :=
        Finpartition.IsPairing.existsUnique_mem_part_ne hpair (mem_univ (1 : Fin 4))
      have hb₁_0 : b₁ ≠ 0 := fun h ↦ by
        have hp := (ξ.1.mem_part_iff_part_eq_part (mem_univ 0) (mem_univ 1)).1 (h ▸ hb₁m)
        have h1 : (1 : Fin 4) ∈ ξ.1.part 0 := by rw [hp]; exact ξ.1.mem_part_self.2 (mem_univ 1)
        rw [h0] at h1; revert h1; decide
      have hb₁_3 : b₁ ≠ 3 := fun h ↦ by
        have hp := (ξ.1.mem_part_iff_part_eq_part (mem_univ 3) (mem_univ 1)).1 (h ▸ hb₁m)
        have h30 : ξ.1.part 3 = ξ.1.part 0 :=
          (ξ.1.mem_part_iff_part_eq_part (mem_univ 3) (mem_univ 0)).1 (by rw [h0]; simp)
        have h1 : (1 : Fin 4) ∈ ξ.1.part 0 := by
          rw [← h30, hp]; exact ξ.1.mem_part_self.2 (mem_univ 1)
        rw [h0] at h1; revert h1; decide
      have hb₁_eq : b₁ = 2 := by
        have hlt := b₁.isLt
        have h0' : b₁.val ≠ 0 := Fin.val_ne_of_ne hb₁_0
        have h1' : b₁.val ≠ 1 := Fin.val_ne_of_ne hb₁n
        have h3' : b₁.val ≠ 3 := Fin.val_ne_of_ne hb₁_3
        exact Fin.ext (by omega)
      have h1 := hpart_eq (hb₁_eq ▸ hb₁m) (by decide)
      right; apply Subtype.ext; apply Finpartition.ext_of_part
      intro x _; fin_cases x
      · change ξ.1.part 0 = ncFourPair03.1.part 0
        rw [h0]; dsimp only [ncFourPair03]
        rw [Finpartition.part_splitPartition_of_notMem (mem_univ _) (by decide)]; decide
      · change ξ.1.part 1 = ncFourPair03.1.part 1
        rw [h1]; dsimp only [ncFourPair03]
        rw [Finpartition.part_splitPartition_of_mem (by simp)]
      · have h21 : ξ.1.part 2 = ξ.1.part 1 :=
          (ξ.1.mem_part_iff_part_eq_part (mem_univ 2) (mem_univ 1)).1 (by rw [h1]; simp)
        change ξ.1.part 2 = ncFourPair03.1.part 2
        rw [h21, h1]; dsimp only [ncFourPair03]
        rw [Finpartition.part_splitPartition_of_mem (by simp)]
      · have h30 : ξ.1.part 3 = ξ.1.part 0 :=
          (ξ.1.mem_part_iff_part_eq_part (mem_univ 3) (mem_univ 0)).1 (by rw [h0]; simp)
        change ξ.1.part 3 = ncFourPair03.1.part 3
        rw [h30, h0]; dsimp only [ncFourPair03]
        rw [Finpartition.part_splitPartition_of_notMem (mem_univ _) (by decide)]; decide
  · rintro (rfl | rfl) <;> rw [Finpartition.isPairing_iff]
    · rw [ncFourPair12_parts]; intro B hB
      rcases (by simpa using hB : B = {0, 1} ∨ B = {2, 3}) with rfl | rfl <;> decide
    · rw [ncFourPair03_parts]; intro B hB
      rcases (by simpa using hB : B = {1, 2} ∨ B = {0, 3}) with rfl | rfl <;> decide

private lemma condExp_prod_four_of_isSkCircular {k : ℕ} {A J : Type*} [Ring A] [Algebra ℂ A]
    [StarRing A] [StarModule ℂ A] {S : SkProbSpace k A} {m : J → A}
    (hcent : IsSkCentered S m) (hcirc : IsSkCircular S m) (x : Fin 4 → J × Bool) :
    let w : Fin 4 → A := fun ℓ ↦ StarPolynomial.withStar m (x ℓ)
    S.condExp (w 0 * w 1 * w 2 * w 3) =
      S.condExp (w 0 * w 1) * S.condExp (w 2 * w 3) +
        S.condExp (w 0 * S.incl (S.condExp (w 1 * w 2)) * w 3) := by
  intro w
  have hmem := hcirc.condExp_prod_eq_sum_isPairing hcent (by decide : 0 < 4) x (fun _ ↦ 1)
  simp only [map_one, mul_one] at hmem
  have hprod : (List.ofFn w).prod = w 0 * w 1 * w 2 * w 3 := by
    simp [List.ofFn_succ, List.ofFn_zero, mul_assoc]
  rw [show (List.ofFn fun ℓ : Fin 4 ↦ StarPolynomial.withStar m (x ℓ)).prod =
      w 0 * w 1 * w 2 * w 3 from hprod,
    ncFour_filter_isPairing, Finset.sum_pair ncFourPair12_ne_ncFourPair03] at hmem
  have hw_cent : ∀ ℓ : Fin 4, S.condExp (w ℓ) = 0 := fun ℓ ↦ by
    simpa [w] using hcent.condExp_withStar_eq_zero (x ℓ) 1 1
  have hK2 : ∀ u v : A, S.condExp v = 0 → opValCumulant S 2 ![u, v] = S.condExp (u * v) :=
    fun u v hv ↦ by simp [opValCumulant_two, hv]
  have h12 : ncExtension S.incl (opValCumulant S) ncFourPair12 w =
      S.condExp (w 0 * w 1) * S.condExp (w 2 * w 3) := by
    have hpair12 : ncFourPair12.1.IsPairing :=
      ((Finset.mem_filter (p := fun ξ : NCFin 4 ↦ ξ.1.IsPairing) (s := univ)).1
        (by rw [ncFour_filter_isPairing]; simp)).2
    obtain ⟨i, hi, ξ', hB, hmin, hξ'p, _, hnc⟩ :=
      exists_min_adjacent_pair_and_ncExtension_isPairing S.incl (opValCumulant S) hpair12
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero <| hmin 0 (by decide)
      (by rw [ncFourPair12_parts]; simp)
    subst hi0
    have hξ'top : ξ' = ⊤ := Subtype.ext <|
      (Finpartition.card_parts_eq_one_iff univ_nonempty.ne_empty).1
        (by have := hξ'p.card_eq_two_mul; simp at this; omega)
    have hncw := hnc w
    dsimp only at hncw
    rw [hξ'top, ncExtension_top (by decide : 0 < 0 + 2), opValCumulant_two] at hncw
    simp only [lt_irrefl, ↓reduceIte] at hncw
    change ncExtension S.incl (opValCumulant S) ncFourPair12 w =
      S.condExp ((S.incl (opValCumulant S 2 ![w 0, w 1]) * w 2) * w 3) -
        S.condExp (S.incl (opValCumulant S 2 ![w 0, w 1]) * w 2) * S.condExp (w 3) at hncw
    rw [hncw]
    simp [hK2 (w 0) (w 1) (hw_cent 1), hw_cent 3, mul_assoc]
  have h03 : ncExtension S.incl (opValCumulant S) ncFourPair03 w =
      S.condExp (w 0 * S.incl (S.condExp (w 1 * w 2)) * w 3) := by
    have hpair03 : ncFourPair03.1.IsPairing :=
      ((Finset.mem_filter (p := fun ξ : NCFin 4 ↦ ξ.1.IsPairing) (s := univ)).1
        (by rw [ncFour_filter_isPairing]; simp)).2
    obtain ⟨i, hi, ξ', hB, _, hξ'p, _, hnc⟩ :=
      exists_min_adjacent_pair_and_ncExtension_isPairing S.incl (opValCumulant S) hpair03
    rw [ncFourPair03_parts] at hB
    have hi1 : i = 1 := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exfalso
        have h01 : ({⟨0, by decide⟩, ⟨0 + 1, hi⟩} : Finset (Fin (0 + 4))) = {0, 1} := rfl
        rw [h01] at hB; revert hB; decide
      · rfl
      · exfalso
        have h23 : ({⟨2, by decide⟩, ⟨2 + 1, hi⟩} : Finset (Fin (0 + 4))) = {2, 3} := rfl
        rw [h23] at hB; revert hB; decide
    subst hi1
    have hξ'top : ξ' = ⊤ := Subtype.ext <|
      (Finpartition.card_parts_eq_one_iff univ_nonempty.ne_empty).1
        (by have := hξ'p.card_eq_two_mul; simp at this; omega)
    have hncw := hnc w
    dsimp only at hncw
    rw [hξ'top, ncExtension_top (by decide : 0 < 0 + 2), opValCumulant_two] at hncw
    simp only [Nat.zero_lt_one, ↓reduceIte] at hncw
    change ncExtension S.incl (opValCumulant S) ncFourPair03 w =
      S.condExp ((w 0 * S.incl (opValCumulant S 2 ![w 1, w 2])) * w 3) -
        S.condExp (w 0 * S.incl (opValCumulant S 2 ![w 1, w 2])) * S.condExp (w 3) at hncw
    rw [hncw]
    simp [hK2 (w 1) (w 2) (hw_cent 2), hw_cent 3]
  rw [hmem, h12, h03]

private lemma isSemicircularSystem_apply_mul_four {A ι : Type*} [Ring A] [Algebra ℂ A]
    {φ : A →ₗ[ℂ] ℂ} {t : ι → A} {C : Matrix ι ι ℂ} (h : IsSemicircularSystem φ t C)
    (i : Fin 4 → ι) :
    φ (t (i 0) * t (i 1) * t (i 2) * t (i 3)) =
      C (i 0) (i 1) * C (i 2) (i 3) + C (i 0) (i 3) * C (i 1) (i 2) := by
  have hmom := apply_prod_ofFn_eq_sum_prod_freeCumulant φ (by decide : 4 ≠ 0) (t ∘ i)
  have hprod : (List.ofFn (t ∘ i)).prod = t (i 0) * t (i 1) * t (i 2) * t (i 3) := by
    simp [List.ofFn_succ, List.ofFn_zero, mul_assoc]
  rw [hprod] at hmom
  have hfilt : (∑ ξ : NCFin 4, ∏ B ∈ ξ.1.parts, freeCumulant φ (t ∘ i) B) =
      ∑ ξ ∈ (univ : Finset (NCFin 4)).filter (fun ξ ↦ ξ.1.IsPairing),
        ∏ B ∈ ξ.1.parts, freeCumulant φ (t ∘ i) B := by
    symm; refine Finset.sum_subset (filter_subset _ _) fun ξ _ hnot ↦ ?_
    have hnotP : ¬ ξ.1.IsPairing := fun hp ↦ hnot (mem_filter.2 ⟨mem_univ ξ, hp⟩)
    rw [Finpartition.isPairing_iff] at hnotP; push Not at hnotP
    obtain ⟨B, hB, hB2⟩ := hnotP
    refine Finset.prod_eq_zero hB ?_
    rw [freeCumulant_eq_freeCumulant_comp_orderEmbOfFin]
    exact h.freeCumulant_eq_zero (ξ.1.nonempty_of_mem_parts hB).card_pos.ne' hB2 _
  rw [hmom, hfilt, ncFour_filter_isPairing, Finset.sum_pair ncFourPair12_ne_ncFourPair03,
    ncFourPair12_parts, ncFourPair03_parts,
    Finset.prod_pair (by decide : ({0, 1} : Finset (Fin 4)) ≠ {2, 3}),
    Finset.prod_pair (by decide : ({1, 2} : Finset (Fin 4)) ≠ {0, 3}),
    freeCumulant_pair φ (t ∘ i) (by decide : (0 : Fin 4) < 1),
    freeCumulant_pair φ (t ∘ i) (by decide : (2 : Fin 4) < 3),
    freeCumulant_pair φ (t ∘ i) (by decide : (1 : Fin 4) < 2),
    freeCumulant_pair φ (t ∘ i) (by decide : (0 : Fin 4) < 3)]
  simp only [Function.comp_apply, h.apply_eq_zero, mul_zero, sub_zero]
  rw [← h.apply_mul (i 0) (i 1), ← h.apply_mul (i 2) (i 3),
    ← h.apply_mul (i 1) (i 2), ← h.apply_mul (i 0) (i 3)]
  ring

private lemma perm_fin2_eq_one_or_swap (η : Equiv.Perm (Fin 2)) :
    η = 1 ∨ η = Equiv.swap 0 1 := by
  by_cases h0 : η 0 = 0
  · have h1 : η 1 = 1 := by
      rcases Fin.exists_fin_two.1 ⟨η 1, rfl⟩ with h | h
      · exact absurd (η.injective (h.trans h0.symm)) (by decide)
      · exact h
    left; ext x; fin_cases x <;> simp [h0, h1]
  · have h0' : η 0 = 1 := by
      have := (η 0).isLt
      have hne : (η 0).val ≠ 0 := Fin.val_ne_of_ne h0
      exact Fin.ext (by omega)
    have h1 : η 1 = 0 := by
      rcases Fin.exists_fin_two.1 ⟨η 1, rfl⟩ with h | h
      · exact h
      · exact absurd (η.injective (h.trans h0'.symm)) (by decide)
    right; ext x; fin_cases x <;> simp [h0', h1]

private lemma sum_perm_fin2 {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 2) → M) :
    ∑ η : Equiv.Perm (Fin 2), f η = f 1 + f (Equiv.swap 0 1) := by
  have huniv : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext η; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact perm_fin2_eq_one_or_swap η
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h; have := congrArg (fun p : Equiv.Perm (Fin 2) ↦ p 0) h; simp at this
  rw [huniv, Finset.sum_pair hne]

/-- Exact $\mathfrak{S}_2$-conditional expectations and scalar fourth moment $\phi((s^* s)^2) = 12$
for the $k = 2$ linear combination $s = \sum_{\eta_2 \in \mathfrak{S}_2} m_{(1 \sqcup \eta_2)}$. -/
theorem witness_k2_erratum_moments
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → (Fin (2 * 2) → Fin N) → ℂ} (hM : IsRandomTensorModel μ 2 M 1 0) :
    let S := limitSkProbSpace (by decide : 1 ≤ 2) hM
    let a : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) → ℂ := fun p ↦ if p.1 = 1 then 1 else 0
    let s := limitLinearComb 2 1 a
    S.condExp (star s * s) = (2 : ℂ) • 1 + (2 : ℂ) • groupAlgBasis 2 (Equiv.swap 0 1) ∧
      S.condExp (s * star s) = (2 : ℂ) • 1 ∧
      S.canonicalState (star s * s) = 2 ∧
      S.canonicalState (s * star s) = 2 ∧
      S.canonicalState ((star s * s) ^ 2) = 12 := by
  intro S a s
  let τ₂ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hτne : (1 : Equiv.Perm (Fin 2)) ≠ τ₂ := fun h ↦ by
    have := congrArg (fun p : Equiv.Perm (Fin 2) ↦ p 0) h; simp [τ₂] at this
  have hss_star : S.condExp (star s * s) =
      (2 : ℂ) • 1 + (2 : ℂ) • groupAlgBasis 2 τ₂ := by
    have hs1 : star s * s = star s * S.incl (groupAlgBasis 2 1) * s := by
      rw [groupAlgBasis_one, map_one, mul_one]
    have hc := condExp_limitLinearComb_star_mul_incl_mul (by decide : 1 ≤ 2) hM 1 a a 1
    simp only [one_mul, Complex.ofReal_one] at hc
    dsimp only [S, s] at hs1 hc ⊢
    rw [hs1, hc, sum_perm_fin2]
    have hsum : ∀ η' : Equiv.Perm (Fin 2),
        (∑ μ₁ : Equiv.Perm (Fin 2), ∑ μ₂ : Equiv.Perm (Fin 2),
          star (a (μ₁, η' * μ₂)) * a (μ₁, μ₂)) = 2 := fun η' ↦ by
      simp_rw [sum_perm_fin2, a]; norm_num
    simp only [hsum, groupAlgBasis_one]; rfl
  have hstars : S.condExp (s * star s) = (2 : ℂ) • 1 := by
    have hs1 : s * star s = s * S.incl (groupAlgBasis 2 1) * star s := by
      rw [groupAlgBasis_one, map_one, mul_one]
    have hc := condExp_limitLinearComb_mul_incl_mul_star (by decide : 1 ≤ 2) hM 1 a a 1
    simp only [one_mul, Complex.ofReal_one] at hc
    dsimp only [S, s] at hs1 hc ⊢
    rw [hs1, hc, sum_perm_fin2]
    have h1 : (∑ μ₁ : Equiv.Perm (Fin 2), ∑ μ₂ : Equiv.Perm (Fin 2),
        a (1 * μ₁, μ₂) * star (a (μ₁, μ₂))) = 2 := by
      simp_rw [sum_perm_fin2, a]; norm_num
    have h2 : (∑ μ₁ : Equiv.Perm (Fin 2), ∑ μ₂ : Equiv.Perm (Fin 2),
        a (τ₂ * μ₁, μ₂) * star (a (μ₁, μ₂))) = 0 := by
      simp_rw [sum_perm_fin2, a, mul_one, hτne.symm]; simp [τ₂]
    rw [h1, h2, groupAlgBasis_one, zero_smul, add_zero]
  have hφss : S.canonicalState (star s * s) = 2 := by
    rw [SkProbSpace.canonicalState_def, hss_star, map_add, map_smul, map_smul, unitCoeff_one,
      unitCoeff_groupAlgBasis, ite_eq_right hτne.symm]; norm_num
  have hφst : S.canonicalState (s * star s) = 2 := by
    rw [SkProbSpace.canonicalState_def, hstars, map_smul, unitCoeff_one]; norm_num
  have hφ4 : S.canonicalState ((star s * s) ^ 2) = 12 := by
    have hpow : (star s * s) ^ 2 = star s * s * star s * s := by rw [sq]; simp only [mul_assoc]
    have h4 := condExp_prod_four_of_isSkCircular
      (isSkCentered_limitLinearComb (by decide : 1 ≤ 2) hM (fun _ : Unit ↦ 1) (fun _ ↦ a))
      (isSkCircular_limitLinearComb (by decide : 1 ≤ 2) hM (fun _ : Unit ↦ 1) (fun _ ↦ a))
      ![((), true), ((), false), ((), true), ((), false)]
    have hw0 : StarPolynomial.withStar (fun _ : Unit ↦ limitLinearComb 2 1 a)
        (![((), true), ((), false), ((), true), ((), false)] 0) = star s := by
      rw [Matrix.cons_val_zero, StarPolynomial.withStar_mk_true]
    have hw1 : StarPolynomial.withStar (fun _ : Unit ↦ limitLinearComb 2 1 a)
        (![((), true), ((), false), ((), true), ((), false)] 1) = s := by
      change StarPolynomial.withStar (fun _ : Unit ↦ limitLinearComb 2 1 a) ((), false) = s
      rw [StarPolynomial.withStar_mk_false]
    have hw2 : StarPolynomial.withStar (fun _ : Unit ↦ limitLinearComb 2 1 a)
        (![((), true), ((), false), ((), true), ((), false)] 2) = star s := by
      change StarPolynomial.withStar (fun _ : Unit ↦ limitLinearComb 2 1 a) ((), true) = star s
      rw [StarPolynomial.withStar_mk_true]
    have hw3 : StarPolynomial.withStar (fun _ : Unit ↦ limitLinearComb 2 1 a)
        (![((), true), ((), false), ((), true), ((), false)] 3) = s := by
      change StarPolynomial.withStar (fun _ : Unit ↦ limitLinearComb 2 1 a) ((), false) = s
      rw [StarPolynomial.withStar_mk_false]
    dsimp only at h4
    rw [hw0, hw1, hw2, hw3] at h4
    have hu2 : groupAlgBasis 2 τ₂ * groupAlgBasis 2 τ₂ = (1 : SkAlg 2) := by
      rw [groupAlgBasis_mul, show τ₂ * τ₂ = 1 from Equiv.swap_mul_self 0 1, groupAlgBasis_one]
    have hterm1 : S.condExp (star s * s) * S.condExp (star s * s) =
        (8 : ℂ) • 1 + (8 : ℂ) • groupAlgBasis 2 τ₂ := by
      rw [hss_star, add_mul, mul_add, mul_add]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hu2]
      module
    have hterm2 : S.condExp (star s * S.incl (S.condExp (s * star s)) * s) =
        (4 : ℂ) • 1 + (4 : ℂ) • groupAlgBasis 2 τ₂ := by
      rw [hstars, map_smul, map_one, mul_smul_comm, smul_mul_assoc, mul_one, map_smul, hss_star,
        smul_add, smul_smul, smul_smul]
      norm_num
    rw [SkProbSpace.canonicalState_def, hpow, h4, hterm1, hterm2, map_add, map_add, map_add,
      map_smul, map_smul, map_smul, map_smul, unitCoeff_one, unitCoeff_groupAlgBasis,
      ite_eq_right hτne.symm]
    norm_num
  exact ⟨hss_star, hstars, hφss, hφst, hφ4⟩

/-- Moment obstruction: if $\phi(s^* s) = \phi(s s^*) = 2$ and $\phi((s^* s)^2) = 12$, then `f`
cannot be part of a scalar semicircular system and no scalar multiple `q • f i₀` is circular. -/
theorem noncircular_of_moments_two_twelve {A ι : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] {φ : A →ₗ[ℂ] ℂ} {f : ι → A} (i₀ : ι)
    (h1 : φ (star (f i₀) * f i₀) = 2) (h2 : φ (f i₀ * star (f i₀)) = 2)
    (h4 : φ ((star (f i₀) * f i₀) ^ 2) = 12) :
    (¬ ∃ C : Matrix (ι × Bool) (ι × Bool) ℂ,
        IsSemicircularSystem φ (StarPolynomial.withStar f) C) ∧
      (¬ ∃ q : ℂ, IsCircular φ (q • f i₀)) := by
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · have hm4 := isSemicircularSystem_apply_mul_four hC
      ![(i₀, true), (i₀, false), (i₀, true), (i₀, false)]
    have hi0 : ![(i₀, true), (i₀, false), (i₀, true), (i₀, false)] 0 = (i₀, true) := rfl
    have hi1 : ![(i₀, true), (i₀, false), (i₀, true), (i₀, false)] 1 = (i₀, false) := rfl
    have hi2 : ![(i₀, true), (i₀, false), (i₀, true), (i₀, false)] 2 = (i₀, true) := rfl
    have hi3 : ![(i₀, true), (i₀, false), (i₀, true), (i₀, false)] 3 = (i₀, false) := rfl
    rw [hi0, hi1, hi2, hi3, StarPolynomial.withStar_mk_true, StarPolynomial.withStar_mk_false]
      at hm4
    have hc1 : C (i₀, true) (i₀, false) = 2 := by
      have ha := hC.apply_mul (i₀, true) (i₀, false)
      rw [StarPolynomial.withStar_mk_true, StarPolynomial.withStar_mk_false, h1] at ha
      exact ha.symm
    have hc2 : C (i₀, false) (i₀, true) = 2 := by
      have ha := hC.apply_mul (i₀, false) (i₀, true)
      rw [StarPolynomial.withStar_mk_false, StarPolynomial.withStar_mk_true, h2] at ha
      exact ha.symm
    rw [hc1, hc2] at hm4
    have hpow : star (f i₀) * f i₀ * star (f i₀) * f i₀ = (star (f i₀) * f i₀) ^ 2 := by
      rw [sq]; simp only [mul_assoc]
    rw [hpow, h4] at hm4; norm_num at hm4
  · have hq1 : star q * q * 2 = 1 := by
      have ha := hq.apply_star_mul
      rw [star_smul, smul_mul_smul_comm, map_smul, h1, smul_eq_mul] at ha
      exact ha
    have hm4 := isSemicircularSystem_apply_mul_four hq ![1, 0, 1, 0]
    have hv0 : (![1, 0, 1, 0] : Fin 4 → Fin 2) 0 = 1 := rfl
    have hv1 : (![1, 0, 1, 0] : Fin 4 → Fin 2) 1 = 0 := rfl
    have hv2 : (![1, 0, 1, 0] : Fin 4 → Fin 2) 2 = 1 := rfl
    have hv3 : (![1, 0, 1, 0] : Fin 4 → Fin 2) 3 = 0 := rfl
    rw [hv0, hv1, hv2, hv3] at hm4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hm4
    have hsq : star (q • f i₀) * (q • f i₀) * star (q • f i₀) * (q • f i₀) =
        ((star q * q) ^ 2) • ((star (f i₀) * f i₀) ^ 2) := by
      rw [star_smul, sq, sq]; simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      congr 1; ring
    rw [hsq, map_smul, h4, smul_eq_mul] at hm4
    have hx : star q * q = 2⁻¹ := by linear_combination (2⁻¹ : ℂ) * hq1
    rw [hx] at hm4
    norm_num at hm4

/-- Source erratum disproof for `\label{lem:free-with-coeff-SN}` (standard Lean axioms only):
when $k = 2$, $\sigma = 1$, $(c, c') = (1, 0)$, choosing $a(\eta_1, \eta_2) = \delta_{\eta_1, 1}$
and $a'(\eta_1, \eta_2) = \delta_{\eta_1, 1} (-1)^{\mathbf{1}_{\eta_2 \ne 1}}$ satisfies both
`\eqref{ConditionLinearComb}` and `\eqref{ConditionLinearComb2}` and gives
$\mathfrak{S}_2$-free limits `s, s'`, yet $\mathcal{E}(s^* s)$ is non-scalar,
$\phi((s^* s)^2) = 12 \ne 8 = 2\phi(s^* s)^2$, and neither `(s, s')` nor any scalar multiple
`q • s` is scalar circular. -/
theorem not_lem_free_with_coeff_SN_without_right_shift :
    ∃ (Ω : ℕ → Type) (_ : ∀ N, MeasurableSpace (Ω N)) (μ : ∀ N, Measure (Ω N))
      (M : ∀ N, Ω N → (Fin (2 * 2) → Fin N) → ℂ)
      (hM : IsRandomTensorModel μ 2 M 1 0)
      (a a' : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) → ℂ),
      let S := limitSkProbSpace (by decide : 1 ≤ 2) hM
      let s := limitLinearComb 2 1 a
      let s' := limitLinearComb 2 1 a'
      (∀ η₁ η₂ : Equiv.Perm (Fin 2),
        ∑ μ₁ : Equiv.Perm (Fin 2), ∑ μ₂ : Equiv.Perm (Fin 2),
          a (η₁ * μ₁, η₂ * μ₂) * star (a' (μ₁, μ₂)) = 0) ∧
      (∀ η : Equiv.Perm (Fin 2), η ≠ 1 →
        ∑ μ₁ : Equiv.Perm (Fin 2), ∑ μ₂ : Equiv.Perm (Fin 2),
          a (η * μ₁, μ₂) * star (a (μ₁, μ₂)) = 0) ∧
      (∀ η : Equiv.Perm (Fin 2), η ≠ 1 →
        ∑ μ₁ : Equiv.Perm (Fin 2), ∑ μ₂ : Equiv.Perm (Fin 2),
          a' (η * μ₁, μ₂) * star (a' (μ₁, μ₂)) = 0) ∧
      IsSkFree S ![{s}, {s'}] ∧
      S.condExp (star s * s) ≠ (S.canonicalState (star s * s)) • 1 ∧
      S.canonicalState ((star s * s) ^ 2) ≠ 2 * (S.canonicalState (star s * s)) ^ 2 ∧
      (¬ ∃ C : Matrix (Fin 2 × Bool) (Fin 2 × Bool) ℂ,
        IsSemicircularSystem S.canonicalState (StarPolynomial.withStar ![s, s']) C) ∧
      (¬ ∃ q : ℂ, IsCircular S.canonicalState (q • s)) := by
  obtain ⟨Ω, instM, μ, M, hM⟩ := exists_isRandomTensorModel_complex (k := 2) (by decide)
  let τ₂ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hτne : (1 : Equiv.Perm (Fin 2)) ≠ τ₂ := fun h ↦ by
    have := congrArg (fun p : Equiv.Perm (Fin 2) ↦ p 0) h; simp [τ₂] at this
  let a : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) → ℂ := fun p ↦ if p.1 = 1 then 1 else 0
  let a' : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) → ℂ :=
    fun p ↦ if p.1 = 1 then (if p.2 = 1 then 1 else -1) else 0
  refine ⟨Ω, instM, μ, M, hM, a, a', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro η₁ η₂
    rcases perm_fin2_eq_one_or_swap η₁ with rfl | rfl <;>
      rcases perm_fin2_eq_one_or_swap η₂ with rfl | rfl <;>
      simp [sum_perm_fin2, a, a', τ₂, hτne.symm]
  · intro η hη
    have hητ : η = τ₂ := (perm_fin2_eq_one_or_swap η).resolve_left hη
    subst hητ; simp [a, τ₂, hτne.symm]
  · intro η hη
    have hητ : η = τ₂ := (perm_fin2_eq_one_or_swap η).resolve_left hη
    subst hητ; simp [sum_perm_fin2, a', τ₂, hτne.symm]
  · rw [isSkFree_pair_linearComb_iff (by decide : 1 ≤ 2) hM rfl 1 a a']
    intro η₁ η₂
    rcases perm_fin2_eq_one_or_swap η₁ with rfl | rfl <;>
      rcases perm_fin2_eq_one_or_swap η₂ with rfl | rfl <;>
      simp [sum_perm_fin2, a, a', τ₂, hτne.symm]
  · obtain ⟨hss, _, hφss, _, _⟩ := witness_k2_erratum_moments hM
    intro heq
    have hcoeff := congrArg (fun b : SkAlg 2 ↦ b.coeff τ₂) heq
    rw [hss, hφss, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_smul,
      groupAlgBasis_def, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_single] at hcoeff
    dsimp only [τ₂] at hcoeff
    simp at hcoeff
  · obtain ⟨_, _, hφss, _, hφ4⟩ := witness_k2_erratum_moments hM
    rw [hφss, hφ4]; norm_num
  · obtain ⟨_, _, hφss, hφst, hφ4⟩ := witness_k2_erratum_moments hM
    exact noncircular_of_moments_two_twelve (f := ![limitLinearComb 2 1 a, limitLinearComb 2 1 a'])
      0 (by simpa using hφss) (by simpa using hφst) (by simpa using hφ4)

private lemma condExp_withStar_limitLinearComb_of_two_sided_shift
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (hc' : c' = 0)
    (σ : Equiv.Perm (Fin (2 * k))) {I : Type*} [DecidableEq I]
    (a : I → Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ)
    (hdiagL : ∀ i : I, ∀ η : Equiv.Perm (Fin k), η ≠ 1 →
      ∑ μ₁ : Equiv.Perm (Fin k), ∑ μ₂ : Equiv.Perm (Fin k),
        a i (η * μ₁, μ₂) * star (a i (μ₁, μ₂)) = 0)
    (hdiagR : ∀ i : I, ∀ η : Equiv.Perm (Fin k), η ≠ 1 →
      ∑ μ₁ : Equiv.Perm (Fin k), ∑ μ₂ : Equiv.Perm (Fin k),
        a i (μ₁, η * μ₂) * star (a i (μ₁, μ₂)) = 0)
    (hoff : ∀ ⦃i j : I⦄, i ≠ j → ∀ η₁ η₂ : Equiv.Perm (Fin k),
      ∑ μ₁ : Equiv.Perm (Fin k), ∑ μ₂ : Equiv.Perm (Fin k),
        a i (η₁ * μ₁, η₂ * μ₂) * star (a j (μ₁, μ₂)) = 0)
    (x y : I × Bool) :
    (limitSkProbSpace hk hM).condExp
        (StarPolynomial.withStar (fun i ↦ limitLinearComb k σ (a i)) x *
          StarPolynomial.withStar (fun i ↦ limitLinearComb k σ (a i)) y) =
      (if x.1 = y.1 ∧ x.2 ≠ y.2 then
        (c : ℂ) * ∑ μ₁ : Equiv.Perm (Fin k), ∑ μ₂ : Equiv.Perm (Fin k),
          a x.1 (μ₁, μ₂) * star (a x.1 (μ₁, μ₂)) else 0) • 1 := by
  rcases x with ⟨i, ε₁⟩; rcases y with ⟨j, ε₂⟩
  by_cases hij : i = j
  · subst hij
    cases ε₁ <;> cases ε₂
    · simp only [StarPolynomial.withStar_mk_false, ne_eq, not_true_eq_false, and_false,
        ↓reduceIte, zero_smul]
      simpa using condExp_limitLinearComb_same_bool_eq_zero hk hM hc' σ (a i) (a i) false 1
    · simp only [StarPolynomial.withStar_mk_false, StarPolynomial.withStar_mk_true, true_and,
        ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
      have h1 := condExp_limitLinearComb_mul_incl_mul_star hk hM σ (a i) (a i) 1
      rw [groupAlgBasis_one, map_one, mul_one] at h1
      rw [h1, Finset.sum_eq_single (1 : Equiv.Perm (Fin k))
        (fun η' _ hη ↦ by simp_rw [one_mul]; rw [hdiagL i η' hη, mul_zero, zero_smul])
        (by simp)]
      simp only [one_mul, groupAlgBasis_one]
    · simp only [StarPolynomial.withStar_mk_true, StarPolynomial.withStar_mk_false, true_and,
        ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte]
      have h1 := condExp_limitLinearComb_star_mul_incl_mul hk hM σ (a i) (a i) 1
      rw [groupAlgBasis_one, map_one, mul_one] at h1
      rw [h1, Finset.sum_eq_single (1 : Equiv.Perm (Fin k))
        (fun η' _ hη ↦ by
          have hs := congrArg star (hdiagR i η' hη)
          simp only [star_zero, star_sum, star_mul, star_star] at hs
          simp only [one_mul]
          simp_rw [mul_comm (star (a i (_, η' * _))) _]
          rw [hs, mul_zero, zero_smul])
        (by simp)]
      simp only [one_mul, groupAlgBasis_one]
      congr 2; exact Finset.sum_congr rfl fun μ₁ _ ↦ Finset.sum_congr rfl fun μ₂ _ ↦ mul_comm _ _
    · simp only [StarPolynomial.withStar_mk_true, ne_eq, not_true_eq_false, and_false,
        ↓reduceIte, zero_smul]
      simpa using condExp_limitLinearComb_same_bool_eq_zero hk hM hc' σ (a i) (a i) true 1
  · rw [show (if i = j ∧ ε₁ ≠ ε₂ then (c : ℂ) * ∑ μ₁, ∑ μ₂, a i (μ₁, μ₂) * star (a i (μ₁, μ₂))
        else 0) = 0 from ite_eq_right_iff.mpr fun h ↦ absurd h.1 hij, zero_smul]
    have hif (u : I) (ε : Bool) :
        StarPolynomial.withStar (fun idx ↦ limitLinearComb k σ (a idx)) (u, ε) =
          if ε then star (limitLinearComb k σ (a u)) else limitLinearComb k σ (a u) := by
      cases ε <;> simp
    rw [hif i ε₁, hif j ε₂]
    simpa using condExp_limitLinearComb_off_diag_eq_zero hk hM hc' σ
      (a i) (a j) (hoff hij) ε₁ ε₂ 1

/-- Sharp repair of `\label{lem:free-with-coeff-SN}` (general $I$-indexed family): adding both
left-shift and right-shift diagonal vanishing yields a scalar semicircular system, $*$-freeness, and
convergence in $*$-distribution. -/
theorem isStarFreelyIndependent_linearComb_of_right_shift
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (hc' : c' = 0)
    (σ : Equiv.Perm (Fin (2 * k))) {I : Type*} [DecidableEq I]
    (a : I → Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ)
    (hdiagL : ∀ i : I, ∀ η : Equiv.Perm (Fin k), η ≠ 1 →
      ∑ μ₁ : Equiv.Perm (Fin k), ∑ μ₂ : Equiv.Perm (Fin k),
        a i (η * μ₁, μ₂) * star (a i (μ₁, μ₂)) = 0)
    (hdiagR : ∀ i : I, ∀ η : Equiv.Perm (Fin k), η ≠ 1 →
      ∑ μ₁ : Equiv.Perm (Fin k), ∑ μ₂ : Equiv.Perm (Fin k),
        a i (μ₁, η * μ₂) * star (a i (μ₁, μ₂)) = 0)
    (hoff : ∀ ⦃i j : I⦄, i ≠ j → ∀ η₁ η₂ : Equiv.Perm (Fin k),
      ∑ μ₁ : Equiv.Perm (Fin k), ∑ μ₂ : Equiv.Perm (Fin k),
        a i (η₁ * μ₁, η₂ * μ₂) * star (a j (μ₁, μ₂)) = 0) :
    let m : I → LimitAlg k := fun i ↦ limitLinearComb k σ (a i)
    let v : I → ℂ := fun i ↦ (c : ℂ) * ∑ μ₁ : Equiv.Perm (Fin k), ∑ μ₂ : Equiv.Perm (Fin k),
      a i (μ₁, μ₂) * star (a i (μ₁, μ₂))
    IsSemicircularSystem (limitSkProbSpace hk hM).canonicalState (StarPolynomial.withStar m)
        (Matrix.of fun x y : I × Bool ↦ if x.1 = y.1 ∧ x.2 ≠ y.2 then v x.1 else 0) ∧
      IsStarFreelyIndependentElements (limitSkProbSpace hk hM).canonicalState m ∧
      ConvergesInStarDist μ (fun N ω i ↦ finiteLinearComb (M N ω) σ (a i))
        (limitSkProbSpace hk hM).canonicalState m := by
  intro m v
  have hcent := isSkCentered_limitLinearComb hk hM (fun _ : I ↦ σ) a
  have hcirc := isSkCircular_limitLinearComb hk hM (fun _ : I ↦ σ) a
  have hscal := condExp_withStar_limitLinearComb_of_two_sided_shift hk hM hc' σ a
    hdiagL hdiagR hoff
  refine ⟨?_, ?_, convergesInStarDist_finiteLinearComb hk hM (fun _ : I ↦ σ) a⟩
  · have hsemi := isSemicircularSystem_of_isSkCircular hcent hcirc (fun x y ↦ ⟨_, hscal x y⟩)
    convert hsemi using 2
    ext x y
    rw [SkProbSpace.canonicalState_def, hscal x y, map_smul, unitCoeff_one, smul_eq_mul, mul_one]
  · refine isStarFreelyIndependentElements_of_isSkCircular hcent hcirc
      (fun x y ↦ ⟨_, hscal x y⟩) ?_
    intro j₁ j₂ hj ε₁ ε₂
    rw [SkProbSpace.canonicalState_def, hscal (j₁, ε₁) (j₂, ε₂),
      show (if j₁ = j₂ ∧ ε₁ ≠ ε₂ then v j₁ else 0) = 0 from
        ite_eq_right_iff.mpr fun h ↦ absurd h.1 hj,
      zero_smul, map_zero]

/-- Sharp pair repair of `\label{lem:free-with-coeff-SN}`: adding the conjugate right-shift
vanishing condition on `a` and `a'` gives scalar semicircular covariance, $*$-freeness, and
convergence in $*$-distribution. -/
theorem isStarFreelyIndependent_pair_linearComb_of_right_shift
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (hc' : c' = 0)
    (σ : Equiv.Perm (Fin (2 * k))) (a a' : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ)
    (hcross : ∀ η₁ η₂ : Equiv.Perm (Fin k),
      ∑ μ₁ : Equiv.Perm (Fin k), ∑ μ₂ : Equiv.Perm (Fin k),
        a (η₁ * μ₁, η₂ * μ₂) * star (a' (μ₁, μ₂)) = 0)
    (hL : ∀ η : Equiv.Perm (Fin k), η ≠ 1 →
      ∑ μ₁ : Equiv.Perm (Fin k), ∑ μ₂ : Equiv.Perm (Fin k),
        a (η * μ₁, μ₂) * star (a (μ₁, μ₂)) = 0)
    (hL' : ∀ η : Equiv.Perm (Fin k), η ≠ 1 →
      ∑ μ₁ : Equiv.Perm (Fin k), ∑ μ₂ : Equiv.Perm (Fin k),
        a' (η * μ₁, μ₂) * star (a' (μ₁, μ₂)) = 0)
    (hR : ∀ η : Equiv.Perm (Fin k), η ≠ 1 →
      ∑ μ₁ : Equiv.Perm (Fin k), ∑ μ₂ : Equiv.Perm (Fin k),
        a (μ₁, η * μ₂) * star (a (μ₁, μ₂)) = 0)
    (hR' : ∀ η : Equiv.Perm (Fin k), η ≠ 1 →
      ∑ μ₁ : Equiv.Perm (Fin k), ∑ μ₂ : Equiv.Perm (Fin k),
        a' (μ₁, η * μ₂) * star (a' (μ₁, μ₂)) = 0) :
    let coef : Fin 2 → Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ := fun i ↦
      if i = 0 then a else a'
    let m : Fin 2 → LimitAlg k := fun i ↦ limitLinearComb k σ (coef i)
    let v : Fin 2 → ℂ := fun i ↦ (c : ℂ) * ∑ μ₁ : Equiv.Perm (Fin k), ∑ μ₂ : Equiv.Perm (Fin k),
      coef i (μ₁, μ₂) * star (coef i (μ₁, μ₂))
    IsSemicircularSystem (limitSkProbSpace hk hM).canonicalState (StarPolynomial.withStar m)
        (Matrix.of fun x y : Fin 2 × Bool ↦ if x.1 = y.1 ∧ x.2 ≠ y.2 then v x.1 else 0) ∧
      IsStarFreelyIndependentElements (limitSkProbSpace hk hM).canonicalState m ∧
      ConvergesInStarDist μ (fun N ω i ↦ finiteLinearComb (M N ω) σ (coef i))
        (limitSkProbSpace hk hM).canonicalState m := by
  refine isStarFreelyIndependent_linearComb_of_right_shift hk hM hc' σ _
    (fun i η hη ↦ by fin_cases i <;> [exact hL η hη; exact hL' η hη])
    (fun i η hη ↦ by fin_cases i <;> [exact hR η hη; exact hR' η hη])
    (fun i j hij η₁ η₂ ↦ by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hcross η₁ η₂
      · have hs := congrArg star (hcross η₁⁻¹ η₂⁻¹)
        simp only [star_zero, star_sum, star_mul, star_star] at hs
        calc ∑ μ₁, ∑ μ₂, a' (η₁ * μ₁, η₂ * μ₂) * star (a (μ₁, μ₂))
            = ∑ ν₁, ∑ ν₂, a' (ν₁, ν₂) * star (a (η₁⁻¹ * ν₁, η₂⁻¹ * ν₂)) :=
              (Fintype.sum_equiv (Equiv.mulLeft η₁) _ _ fun μ₁ ↦
                (Fintype.sum_equiv (Equiv.mulLeft η₂) _ _ fun μ₂ ↦ by simp))
          _ = 0 := hs
      · exact absurd rfl hij)

end LinearCombRepairs

end Papers.arxiv_2307_11439
