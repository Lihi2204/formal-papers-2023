module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Hakobyan, "Dunkl symplectic algebra
   in generalized Calogero models", arXiv:2306.17677 (v1), https://arxiv.org/abs/2306.17677,
   DOI: https://doi.org/10.1088/1751-8121/adaf85. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weyl-ordered noncommutative products

This module formalizes Appendix A of `arXiv:2306.17677v1` (`app:weyl`): the totally symmetrized
Weyl-ordered monomial `(a ^ l * b ^ k)_W` in an associative algebra over a characteristic-zero
field, its small explicit examples, the noncommutative binomial theorem `(a + v • b)^n`, and
the action of iterated inner derivations sending `a ↦ -b` and `b ↦ 0` on `a^n` (used for the
Calogero–Moser descendant integrals `I_{n,l}` in Section 4).

## Main declarations

- `Papers.arxiv_2306_17677.noncommWord`: noncommutative monomial indexed by `b`-positions in
  `Fin n`.
- `Papers.arxiv_2306_17677.weylProd`: Weyl-ordered product `(a ^ l * b ^ k)_W`.
- `Papers.arxiv_2306_17677.add_smul_pow_eq_sum_weylProd`: noncommutative binomial expansion.
- `Papers.arxiv_2306_17677.iterate_deriv_pow_eq_weylProd`: iterated derivation of `a ^ n`.

## Source correspondence

- `main.tex`, Appendix A (`app:weyl`, `\eqref{albk}`,
  `\eqref{weyl}`, L1616–1654), and Section 4.3 (`\eqref{IW}`, `\eqref{I1}`, L1392–1429).

## Formalization notes

- None in Appendix A itself; Section 4.3 consequences appear in `IntegralsWeyl.lean`.
-/

public section

namespace Papers.arxiv_2306_17677

section Definitions

variable {R A : Type*}

/-- Noncommutative word of length `n` formed from `a` and `b`, placing `b` at positions in `S`
and `a` at all remaining positions. -/
def noncommWord [Ring A] (a b : A) (n : ℕ) (S : Finset (Fin n)) : A :=
  ((List.finRange n).map fun t ↦ if t ∈ S then b else a).prod

theorem noncommWord_def [Ring A] (a b : A) (n : ℕ) (S : Finset (Fin n)) :
    noncommWord a b n S = ((List.finRange n).map fun t ↦ if t ∈ S then b else a).prod := by
  rfl

/-- Totally symmetrized Weyl-ordered product `(a ^ l * b ^ k)_W` over an associative `R`-algebra
`A`. -/
def weylProd [Field R] [Ring A] [Algebra R A] (a b : A) (l k : ℕ) : A :=
  ((Nat.choose (l + k) k : R)⁻¹) •
    ∑ S ∈ (Finset.univ : Finset (Fin (l + k))).powersetCard k, noncommWord a b (l + k) S

theorem weylProd_def [Field R] [Ring A] [Algebra R A] (a b : A) (l k : ℕ) :
    weylProd (R := R) a b l k =
      ((Nat.choose (l + k) k : R)⁻¹) •
        ∑ S ∈ (Finset.univ : Finset (Fin (l + k))).powersetCard k,
          noncommWord a b (l + k) S := by
  rfl

end Definitions

section NoncommWordLemmas

variable {A : Type*} [Ring A]

@[simp]
theorem noncommWord_zero (a b : A) (S : Finset (Fin 0)) : noncommWord a b 0 S = 1 := by
  rw [noncommWord_def]; simp

private lemma finRange_succ (n : ℕ) :
    List.finRange (n + 1) = 0 :: (List.finRange n).map Fin.succ :=
  List.finRange_succ

theorem noncommWord_succ (a b : A) (n : ℕ) (S : Finset (Fin (n + 1))) :
    noncommWord a b (n + 1) S =
      (if (0 : Fin (n + 1)) ∈ S then b else a) *
        noncommWord a b n (S.preimage Fin.succ (Fin.succ_injective n).injOn) := by
  simp only [noncommWord_def, finRange_succ, List.map_cons, List.prod_cons, List.map_map]
  congr 2
  refine List.map_congr_left fun t _ ↦ ?_
  simp [Finset.mem_preimage]

theorem noncommWord_empty (a b : A) (n : ℕ) : noncommWord a b n ∅ = a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [noncommWord_succ]
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.preimage_empty]
    rw [ih, pow_succ']

theorem noncommWord_univ (a b : A) (n : ℕ) : noncommWord a b n Finset.univ = b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [noncommWord_succ]
    simp only [Finset.mem_univ, ↓reduceIte, Finset.preimage_univ]
    rw [ih, pow_succ']

theorem noncommWord_compl (a b : A) (n : ℕ) (S : Finset (Fin n)) :
    noncommWord b a n (Finset.univ \ S) = noncommWord a b n S := by
  simp only [noncommWord_def]
  congr 1
  refine List.map_congr_left fun t _ ↦ ?_
  by_cases ht : t ∈ S <;> simp [ht]

private lemma list_prod_add_eq_sum_powerset {n : ℕ} (f g : Fin n → A) :
    ((List.finRange n).map fun t ↦ f t + g t).prod =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        ((List.finRange n).map fun t ↦ if t ∈ S then g t else f t).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    have ih' := ih (fun t ↦ f t.succ) (fun t ↦ g t.succ)
    change ((List.finRange n).map (fun t ↦ f t.succ + g t.succ)).prod = _ at ih'
    rw [show ((fun t ↦ f t + g t) ∘ Fin.succ) = (fun t ↦ f t.succ + g t.succ) from rfl]
    rw [ih', add_mul, Finset.mul_sum, Finset.mul_sum]
    have hpart : (Finset.univ : Finset (Fin (n + 1))).powerset =
        ((Finset.univ : Finset (Fin n)).powerset.image (Finset.map (Fin.succEmb n))) ∪
          ((Finset.univ : Finset (Fin n)).powerset.image
            (fun T ↦ insert 0 (T.map (Fin.succEmb n)))) := by
      ext S
      simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_union, Finset.mem_image,
        true_and]
      constructor
      · intro _
        let T := S.preimage Fin.succ (Fin.succ_injective n).injOn
        by_cases h0 : (0 : Fin (n + 1)) ∈ S
        · right
          refine ⟨T, ?_⟩
          ext x
          cases x using Fin.cases with
          | zero => simp [h0]
          | succ j => simp [T]
        · left
          refine ⟨T, ?_⟩
          ext x
          cases x using Fin.cases with
          | zero => simp [h0]
          | succ j => simp [T]
      · rintro (⟨T, rfl⟩ | ⟨T, rfl⟩) <;> trivial
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin n)).powerset.image (Finset.map (Fin.succEmb n)))
        ((Finset.univ : Finset (Fin n)).powerset.image
          (fun T ↦ insert 0 (T.map (Fin.succEmb n)))) := by
      rw [Finset.disjoint_left]
      rintro S hS1 hS2
      rcases Finset.mem_image.mp hS1 with ⟨T₁, _, rfl⟩
      rcases Finset.mem_image.mp hS2 with ⟨T₂, _, hEq⟩
      have hmem : (0 : Fin (n + 1)) ∈ T₁.map (Fin.succEmb n) := by
        rw [← hEq]; exact Finset.mem_insert_self _ _
      simp at hmem
    rw [hpart, Finset.sum_union hdisj,
      Finset.sum_image (by
        intro T₁ _ T₂ _ hEq
        exact Finset.map_injective (Fin.succEmb n) hEq),
      Finset.sum_image (by
        intro T₁ _ T₂ _ hEq
        dsimp only at hEq
        have h1 : (insert (0 : Fin (n + 1)) (T₁.map (Fin.succEmb n))).erase 0 =
            (insert (0 : Fin (n + 1)) (T₂.map (Fin.succEmb n))).erase 0 := by
          rw [hEq]
        simp only [Finset.erase_insert (by simp : (0 : Fin (n + 1)) ∉ T₁.map (Fin.succEmb n)),
          Finset.erase_insert (by simp : (0 : Fin (n + 1)) ∉ T₂.map (Fin.succEmb n))] at h1
        exact Finset.map_injective (Fin.succEmb n) h1)]
    congr 1 <;> refine Finset.sum_congr rfl fun T _ ↦ ?_
    · rw [List.map_cons, List.prod_cons, List.map_map]
      have h0 : (0 : Fin (n + 1)) ∉ T.map (Fin.succEmb n) := by simp
      simp only [h0, ↓reduceIte]
      congr 2
      refine List.map_congr_left fun t _ ↦ ?_
      simp
    · rw [List.map_cons, List.prod_cons, List.map_map]
      simp only [Finset.mem_insert, true_or, ↓reduceIte]
      congr 2
      refine List.map_congr_left fun t _ ↦ ?_
      simp

end NoncommWordLemmas

section WeylAlgebraIdentities

variable {R A : Type*} [Field R] [Ring A] [Algebra R A]

private lemma choose_ne_zero_cast [CharZero R] (m k : ℕ) (hk : k ≤ m) :
    (Nat.choose m k : R) ≠ 0 := by
  exact_mod_cast (Nat.choose_pos hk).ne'

/-- Symmetry of the Weyl-ordered product: `(a ^ l * b ^ k)_W = (b ^ k * a ^ l)_W`. -/
theorem weylProd_comm (a b : A) (l k : ℕ) :
    weylProd (R := R) a b l k = weylProd (R := R) b a k l := by
  rw [weylProd_def, weylProd_def, add_comm k l]
  have hch : Nat.choose (l + k) k = Nat.choose (l + k) l := by
    rw [← Nat.choose_symm (Nat.le_add_left k l), Nat.add_sub_cancel]
  rw [hch]
  congr 1
  refine Finset.sum_bij (fun S _ ↦ Finset.univ \ S) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS.2]
    omega
  · intro S₁ _ S₂ _ hEq
    have h1 : Finset.univ \ (Finset.univ \ S₁) = Finset.univ \ (Finset.univ \ S₂) := by rw [hEq]
    simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using h1
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    refine ⟨Finset.univ \ T, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hT.2]
      omega
    · simp [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
  · intro S _
    exact (noncommWord_compl a b (l + k) S).symm

@[simp]
theorem weylProd_zero_right (a b : A) (l : ℕ) :
    weylProd (R := R) a b l 0 = a ^ l := by
  simp [weylProd_def, noncommWord_empty]

@[simp]
theorem weylProd_zero_left (a b : A) (k : ℕ) :
    weylProd (R := R) a b 0 k = b ^ k := by
  rw [weylProd_comm, weylProd_zero_right]

/-- Small Weyl-ordered example: `(a * b)_W = (1 / 2) • (a * b + b * a)` (Appendix A). -/
theorem weylProd_one_one (a b : A) :
    weylProd (R := R) a b 1 1 = (2 : R)⁻¹ • (a * b + b * a) := by
  rw [weylProd_def]
  have h1 : (1 + 1 : ℕ) = 2 := rfl
  have hc : (Nat.choose 2 1 : R) = 2 := by norm_num
  have hpow : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
  rw [h1, hc, hpow, Finset.sum_pair (by decide)]
  congr 1
  have hw0 : noncommWord a b 2 ({0} : Finset (Fin 2)) = b * a := by
    simp [noncommWord_def, List.finRange_succ]
  have hw1 : noncommWord a b 2 ({1} : Finset (Fin 2)) = a * b := by
    simp [noncommWord_def, List.finRange_succ]
  rw [hw0, hw1, add_comm]

/-- Small Weyl-ordered example: `(a^2 * b)_W = (1 / 3) • (a^2 * b + a * b * a + b * a^2)`. -/
theorem weylProd_two_one (a b : A) :
    weylProd (R := R) a b 2 1 = (3 : R)⁻¹ • (a ^ 2 * b + a * b * a + b * a ^ 2) := by
  rw [weylProd_def]
  have h1 : (2 + 1 : ℕ) = 3 := rfl
  have hc : (Nat.choose 3 1 : R) = 3 := by norm_num
  have hpow : (Finset.univ : Finset (Fin 3)).powersetCard 1 = {{0}, {1}, {2}} := by decide
  rw [h1, hc, hpow]
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  congr 1
  have hw0 : noncommWord a b 3 ({0} : Finset (Fin 3)) = b * a ^ 2 := by
    simp [noncommWord_def, List.finRange_succ, pow_two]
  have hw1 : noncommWord a b 3 ({1} : Finset (Fin 3)) = a * b * a := by
    simp [noncommWord_def, List.finRange_succ, mul_assoc]
  have hw2 : noncommWord a b 3 ({2} : Finset (Fin 3)) = a ^ 2 * b := by
    simp [noncommWord_def, List.finRange_succ, pow_two, mul_assoc]
  rw [hw0, hw1, hw2]
  abel

/-- Small Weyl-ordered example:
`(a^2 * b^2)_W = (1 / 6) • (a^2*b^2 + a*b*a*b + b*a*b*a + a*b^2*a + b*a^2*b + b^2*a^2)`. -/
theorem weylProd_two_two (a b : A) :
    weylProd (R := R) a b 2 2 =
      (6 : R)⁻¹ • (a ^ 2 * b ^ 2 + a * b * a * b + b * a * b * a +
        a * b ^ 2 * a + b * a ^ 2 * b + b ^ 2 * a ^ 2) := by
  rw [weylProd_def]
  have h1 : (2 + 2 : ℕ) = 4 := rfl
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hc : (Nat.choose 4 2 : R) = 6 := by rw [hc42]; norm_num
  have hpow : (Finset.univ : Finset (Fin 4)).powersetCard 2 =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
  rw [h1, hc, hpow]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  congr 1
  have hw01 : noncommWord a b 4 ({0, 1} : Finset (Fin 4)) = b ^ 2 * a ^ 2 := by
    simp [noncommWord_def, List.finRange_succ, pow_two, mul_assoc]
  have hw02 : noncommWord a b 4 ({0, 2} : Finset (Fin 4)) = b * a * b * a := by
    simp [noncommWord_def, List.finRange_succ, mul_assoc]
  have hw03 : noncommWord a b 4 ({0, 3} : Finset (Fin 4)) = b * a ^ 2 * b := by
    simp [noncommWord_def, List.finRange_succ, pow_two, mul_assoc]
  have hw12 : noncommWord a b 4 ({1, 2} : Finset (Fin 4)) = a * b ^ 2 * a := by
    simp [noncommWord_def, List.finRange_succ, pow_two, mul_assoc]
  have hw13 : noncommWord a b 4 ({1, 3} : Finset (Fin 4)) = a * b * a * b := by
    simp [noncommWord_def, List.finRange_succ, mul_assoc]
  have hw23 : noncommWord a b 4 ({2, 3} : Finset (Fin 4)) = a ^ 2 * b ^ 2 := by
    simp [noncommWord_def, List.finRange_succ, pow_two, mul_assoc]
  rw [hw01, hw02, hw03, hw12, hw13, hw23]
  abel

/-- Noncommutative Newton binomial theorem:
`(a + v • b) ^ n = ∑ l ∈ Finset.range (n + 1), (n.choose l : R) • v ^ l • (a^(n-l) b^l)_W`. -/
theorem add_smul_pow_eq_sum_weylProd [CharZero R] (a b : A) (v : R) (n : ℕ) :
    (a + v • b) ^ n =
      ∑ l ∈ Finset.range (n + 1),
        (Nat.choose n l : R) • v ^ l • weylProd (R := R) a b (n - l) l := by
  have hpow : (a + v • b) ^ n = ((List.finRange n).map fun (_ : Fin n) ↦ a + v • b).prod := by
    simp
  rw [hpow, list_prod_add_eq_sum_powerset (fun _ ↦ a) (fun _ ↦ v • b)]
  have hterm : ∀ S : Finset (Fin n),
      ((List.finRange n).map fun t ↦ if t ∈ S then v • b else a).prod =
        v ^ S.card • noncommWord a b n S := by
    intro S
    clear hpow
    induction n with
    | zero =>
      simp only [Finset.eq_empty_of_isEmpty S, Finset.card_empty, pow_zero, one_smul,
        List.finRange_zero, List.map_nil, List.prod_nil, noncommWord_zero]
    | succ n ih =>
      rw [finRange_succ, List.map_cons, List.prod_cons, List.map_map, noncommWord_succ]
      let T := S.preimage Fin.succ (Fin.succ_injective n).injOn
      have hcard : S.card = (if (0 : Fin (n + 1)) ∈ S then 1 else 0) + T.card := by
        have hpart : S =
            (if (0 : Fin (n + 1)) ∈ S then {0} else ∅) ∪ T.map (Fin.succEmb n) := by
          ext x
          cases x using Fin.cases with
          | zero => by_cases h0 : (0 : Fin (n + 1)) ∈ S <;> simp [h0]
          | succ j => by_cases h0 : (0 : Fin (n + 1)) ∈ S <;> simp [T, h0, Fin.succ_ne_zero]
        have hdisj : Disjoint (if (0 : Fin (n + 1)) ∈ S then ({0} : Finset (Fin (n + 1))) else ∅)
            (T.map (Fin.succEmb n)) := by
          by_cases h0 : (0 : Fin (n + 1)) ∈ S <;> simp [h0]
        conv_lhs => rw [hpart]
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
        by_cases h0 : (0 : Fin (n + 1)) ∈ S <;> simp [h0]
      have hmap :
          ((List.finRange n).map ((fun t ↦ if t ∈ S then v • b else a) ∘ Fin.succ)) =
            ((List.finRange n).map fun t ↦ if t ∈ T then v • b else a) :=
        List.map_congr_left fun t _ ↦ by simp [T]
      rw [hmap, ih T, hcard]
      by_cases h0 : (0 : Fin (n + 1)) ∈ S <;>
        simp [T, h0, pow_add, mul_smul, smul_comm v (v ^ T.card)]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin n) ↦ S.card)
    (t := Finset.range (n + 1)) (fun S _ ↦ Finset.mem_range.mpr (by
      have hle : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
      omega))]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_range] at hl
  have hln : l ≤ n := Nat.lt_succ_iff.mp hl
  have hfil :
      ((Finset.univ : Finset (Fin n)).powerset.filter fun S ↦ S.card = l) =
        (Finset.univ : Finset (Fin n)).powersetCard l := by
    ext S; simp [Finset.mem_powersetCard]
  rw [hfil]
  have hsum : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard l,
      v ^ S.card • noncommWord a b n S = v ^ l • noncommWord a b n S := by
    intro S hS
    rw [(Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hsum, ← Finset.smul_sum, weylProd_def, Nat.sub_add_cancel hln]
  have hnz : (Nat.choose n l : R) ≠ 0 := choose_ne_zero_cast n l hln
  rw [smul_comm (v ^ l), ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hnz, one_smul]

end WeylAlgebraIdentities

section Derivations

variable {R A : Type*} [Field R] [Ring A] [Algebra R A]

private lemma iterate_deriv_mul_of_sq_zero (δ : A →ₗ[R] A)
    (hδ : ∀ x y : A, δ (x * y) = δ x * y + x * δ y)
    {a : A} (hδ2 : δ (δ a) = 0) (u : A) (l : ℕ) :
    (δ^[l]) (a * u) = a * (δ^[l]) u + (l : R) • (δ a * (δ^[l - 1]) u) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, map_add, map_smul, hδ a ((δ^[l]) u)]
    cases l with
    | zero =>
      simp only [Nat.cast_zero, zero_smul, add_zero, Function.iterate_zero, id_eq,
        Nat.add_sub_cancel]
      simp [add_comm]
    | succ l' =>
      rw [Nat.add_sub_cancel]
      have hkill : δ (δ a * (δ^[l']) u) = δ a * (δ^[l' + 1]) u := by
        rw [hδ, hδ2, zero_mul, zero_add, Function.iterate_succ_apply']
      rw [hkill, ← Function.iterate_succ_apply' δ (l' + 1) u, Nat.succ_eq_add_one]
      have hsub : l' + 1 + 1 - 1 = l' + 1 := rfl
      have hcast : ((l' + 1 + 1 : ℕ) : R) = ((l' + 1 : ℕ) : R) + 1 := by push_cast; ring
      rw [hsub, hcast, add_smul, one_smul]
      abel

private lemma sum_powersetCard_succ {n l : ℕ} (a b : A) :
    ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard (l + 1),
        noncommWord a b (n + 1) S =
      a * ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (l + 1), noncommWord a b n T +
        b * ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard l, noncommWord a b n T := by
  let S0 : Finset (Finset (Fin (n + 1))) :=
    ((Finset.univ : Finset (Fin n)).powersetCard (l + 1)).image (Finset.map (Fin.succEmb n))
  let S1 : Finset (Finset (Fin (n + 1))) :=
    ((Finset.univ : Finset (Fin n)).powersetCard l).image
      (fun T ↦ insert 0 (T.map (Fin.succEmb n)))
  have hpart : (Finset.univ : Finset (Fin (n + 1))).powersetCard (l + 1) = S0 ∪ S1 := by
    ext S
    simp only [Finset.mem_union, Finset.mem_image, S0, S1]
    constructor
    · intro hS
      have hcard := (Finset.mem_powersetCard.mp hS).2
      let T := S.preimage Fin.succ (Fin.succ_injective n).injOn
      by_cases h0 : (0 : Fin (n + 1)) ∈ S
      · right
        have hS' : S = insert 0 (T.map (Fin.succEmb n)) := by
          ext x
          cases x using Fin.cases with
          | zero => simp [h0]
          | succ j => simp [T]
        refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hS'.symm⟩
        have hcard' := congrArg Finset.card hS'
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_map] at hcard'
        omega
      · left
        have hS' : S = T.map (Fin.succEmb n) := by
          ext x
          cases x using Fin.cases with
          | zero => simp [h0]
          | succ j => simp [T]
        refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hS'.symm⟩
        have hcard' := congrArg Finset.card hS'
        rw [Finset.card_map] at hcard'
        omega
    · rintro (⟨T, hT, hEq⟩ | ⟨T, hT, hEq⟩)
      · rw [← hEq, Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_map]
        exact (Finset.mem_powersetCard.mp hT).2
      · rw [← hEq, Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_map,
          (Finset.mem_powersetCard.mp hT).2]
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    rintro S hS0 hS1
    rcases Finset.mem_image.mp hS0 with ⟨T₁, _, rfl⟩
    rcases Finset.mem_image.mp hS1 with ⟨T₂, _, hEq⟩
    have h0 : (0 : Fin (n + 1)) ∈ T₁.map (Fin.succEmb n) := by
      rw [← hEq]; exact Finset.mem_insert_self _ _
    simp at h0
  rw [hpart, Finset.sum_union hdisj]
  rw [Finset.sum_image (fun T₁ _ T₂ _ hEq ↦ Finset.map_injective (Fin.succEmb n) hEq),
    Finset.sum_image (fun T₁ _ T₂ _ hEq ↦ by
      have h1 : (insert (0 : Fin (n + 1)) (T₁.map (Fin.succEmb n))).erase 0 =
          (insert (0 : Fin (n + 1)) (T₂.map (Fin.succEmb n))).erase 0 := by rw [hEq]
      simp only [Finset.erase_insert (by simp : (0 : Fin (n + 1)) ∉ T₁.map (Fin.succEmb n)),
        Finset.erase_insert (by simp : (0 : Fin (n + 1)) ∉ T₂.map (Fin.succEmb n))] at h1
      exact Finset.map_injective (Fin.succEmb n) h1)]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun T _ ↦ ?_
  · rw [noncommWord_succ]
    have h0 : (0 : Fin (n + 1)) ∉ T.map (Fin.succEmb n) := by simp
    have hpre :
        (T.map (Fin.succEmb n)).preimage Fin.succ (Fin.succ_injective n).injOn = T := by
      ext x; simp
    simp [h0, hpre]
  · rw [noncommWord_succ]
    have h0 : (0 : Fin (n + 1)) ∈ insert 0 (T.map (Fin.succEmb n)) := Finset.mem_insert_self _ _
    have hpre :
        (insert (0 : Fin (n + 1)) (T.map (Fin.succEmb n))).preimage Fin.succ
          (Fin.succ_injective n).injOn = T := by
      ext x; simp
    simp [h0, hpre]

private lemma iterate_deriv_pow_aux (δ : A →ₗ[R] A)
    (hδ : ∀ x y : A, δ (x * y) = δ x * y + x * δ y)
    {a b : A} (hδa : δ a = -b) (hδb : δ b = 0) (n l : ℕ) :
    (δ^[l]) (a ^ n) =
      (-1 : R) ^ l • (Nat.factorial l : R) •
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard l, noncommWord a b n S := by
  have hδ2 : δ (δ a) = 0 := by rw [hδa, map_neg, hδb, neg_zero]
  induction n generalizing l with
  | zero =>
    cases l with
    | zero =>
      have hp0 : (Finset.univ : Finset (Fin 0)).powersetCard 0 = {∅} := by decide
      rw [hp0]
      simp only [Function.iterate_zero, id_eq, pow_zero, one_smul, Nat.factorial_zero,
        Nat.cast_one, Finset.sum_singleton, noncommWord_zero]
    | succ l =>
      have hp0 : (Finset.univ : Finset (Fin 0)).powersetCard (l + 1) = ∅ := by
        rw [Finset.powersetCard_eq_empty, Finset.card_univ, Fintype.card_fin]
        omega
      rw [pow_zero, hp0, Finset.sum_empty, smul_zero, smul_zero]
      clear hp0 hδa hδb hδ2
      induction l with
      | zero =>
        simp only [zero_add, Function.iterate_one]
        have h1 : δ (1 : A) = δ 1 + δ 1 := by
          have h := hδ 1 1
          simp only [one_mul, mul_one] at h
          exact h
        exact left_eq_add.mp h1
      | succ l ih =>
        rw [Function.iterate_succ_apply', ih, map_zero]
  | succ n ih =>
    cases l with
    | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, one_smul, Nat.factorial_zero,
        Nat.cast_one, Finset.powersetCard_zero, Finset.sum_singleton, noncommWord_empty]
    | succ l =>
      rw [pow_succ', iterate_deriv_mul_of_sq_zero δ hδ hδ2 (a ^ n) (l + 1),
        Nat.add_sub_cancel, ih (l + 1), ih l, hδa, neg_mul, sum_powersetCard_succ a b]
      have hfac : (Nat.factorial (l + 1) : R) = ((l + 1 : ℕ) : R) * (Nat.factorial l : R) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hpow : (-1 : R) ^ (l + 1) = -(-1 : R) ^ l := by rw [pow_succ, mul_neg_one]
      simp only [mul_smul_comm, smul_neg, smul_add, smul_smul]
      rw [hpow, hfac]
      have hcoef1 : -(-1 : R) ^ l * (((l + 1 : ℕ) : R) * (Nat.factorial l : R)) =
          -( ((l + 1 : ℕ) : R) * ((-1 : R) ^ l * (Nat.factorial l : R)) ) := by ring
      rw [hcoef1]
      simp only [neg_smul]

/-- Iterated action of a derivation `δ` with `δ a = -b` and `δ b = 0` on `a ^ n` for `l ≤ n`:
`(δ^[l]) (a ^ n) = (-1)^l * (n! / (n - l)!) • (b^l a^(n-l))_W`. -/
theorem iterate_deriv_pow_eq_weylProd [CharZero R] (δ : A →ₗ[R] A)
    (hδ : ∀ x y : A, δ (x * y) = δ x * y + x * δ y)
    {a b : A} (hδa : δ a = -b) (hδb : δ b = 0) {n l : ℕ} (hln : l ≤ n) :
    (δ^[l]) (a ^ n) =
      (-1 : R) ^ l • ((Nat.descFactorial n l : ℕ) : R) •
        weylProd (R := R) b a l (n - l) := by
  rw [iterate_deriv_pow_aux δ hδ hδa hδb n l, weylProd_comm, weylProd_def, Nat.sub_add_cancel hln]
  have hdesc : Nat.descFactorial n l = Nat.factorial l * Nat.choose n l := by
    simpa [Nat.mul_comm] using Nat.descFactorial_eq_factorial_mul_choose n l
  have hnz : (Nat.choose n l : R) ≠ 0 := choose_ne_zero_cast n l hln
  rw [hdesc, Nat.cast_mul]
  simp only [smul_smul]
  congr 1
  rw [mul_assoc (Nat.factorial l : R), mul_inv_cancel₀ hnz, mul_one]

/-- Vanishing of `(δ^[l]) (a ^ n)` when `n < l` for `δ a = -b`, `δ b = 0`. -/
theorem iterate_deriv_pow_eq_zero_of_lt (δ : A →ₗ[R] A)
    (hδ : ∀ x y : A, δ (x * y) = δ x * y + x * δ y)
    {a b : A} (hδa : δ a = -b) (hδb : δ b = 0) {n l : ℕ} (hnl : n < l) :
    (δ^[l]) (a ^ n) = 0 := by
  rw [iterate_deriv_pow_aux δ hδ hδa hδb n l]
  have hp : (Finset.univ : Finset (Fin n)).powersetCard l = ∅ := by
    rw [Finset.powersetCard_eq_empty]
    simpa [Finset.card_univ, Fintype.card_fin] using hnl
  rw [hp, Finset.sum_empty, smul_zero, smul_zero]

/-- Single derivation of `a ^ n` (`l = 1`):
`δ (a ^ n) = - ∑ k ∈ Finset.range n, a ^ k * b * a ^ (n - 1 - k)`. -/
theorem deriv_pow_eq_sum (δ : A →ₗ[R] A)
    (hδ : ∀ x y : A, δ (x * y) = δ x * y + x * δ y)
    {a b : A} (hδa : δ a = -b) (n : ℕ) :
    δ (a ^ n) = - ∑ k ∈ Finset.range n, a ^ k * b * a ^ (n - 1 - k) := by
  induction n with
  | zero =>
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty, neg_zero]
    have h1 : δ (1 : A) = δ 1 + δ 1 := by simpa using hδ 1 1
    exact left_eq_add.mp h1
  | succ n ih =>
    rw [pow_succ', hδ, ih, hδa, Finset.sum_range_succ', pow_zero, one_mul, Nat.add_sub_cancel,
      Nat.sub_zero, mul_neg, Finset.mul_sum]
    simp only [neg_mul, neg_add_rev, mul_assoc]
    rw [neg_add_eq_sub, sub_eq_add_neg, add_comm]
    congr 1
    rw [neg_eq_iff_add_eq_zero]
    have hcongr : ∑ x ∈ Finset.range n, a * (a ^ x * (b * a ^ (n - 1 - x))) =
        ∑ x ∈ Finset.range n, a ^ (x + 1) * (b * a ^ (n - (x + 1))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hsub : n - 1 - k + 1 = n - k := by omega
      rw [← mul_assoc, ← pow_succ']
      have hsub2 : n - (k + 1) = n - 1 - k := by omega
      rw [hsub2]
    rw [hcongr, add_neg_cancel]

/-- Top iterated derivation (`l = n`) gives `(-1)^n * n! • b ^ n`. -/
theorem iterate_deriv_pow_self [CharZero R] (δ : A →ₗ[R] A)
    (hδ : ∀ x y : A, δ (x * y) = δ x * y + x * δ y)
    {a b : A} (hδa : δ a = -b) (hδb : δ b = 0) (n : ℕ) :
    (δ^[n]) (a ^ n) = (-1 : R) ^ n • (Nat.factorial n : R) • b ^ n := by
  rw [iterate_deriv_pow_eq_weylProd δ hδ hδa hδb le_rfl, Nat.sub_self, weylProd_zero_right,
    Nat.descFactorial_self]

end Derivations

end Papers.arxiv_2306_17677
