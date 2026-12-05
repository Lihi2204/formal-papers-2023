module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod F. Lev, "Sum-free sets in
   $Z_5^n$", arXiv:2301.06750 (v2), https://arxiv.org/abs/2301.06750v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06750.Defs

import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Kneser's $k$-Fold Addition Theorem and Coset-Distribution Structure in `Z_5^n`

This module formalizes the additive-combinatorial core of Section 2 of Vsevolod F. Lev,
*Sum-free sets in $\Z_5^n$* (`arXiv:2301.06750v2`):

1. **`Theorem \ref{t:Kneser}` (`kneser_sum_finset`, `kneser_sum_finset_sub`)**: The $k$-fold
   version of Kneser's addition theorem for nonempty finite subsets $A_1, \dots, A_k$ of an
   abelian group $G$ with stabilizer $H := \pi(A_1 + \dots + A_k)$:
   $$|A_1 + \dots + A_k| \ge |A_1 + H| + \dots + |A_k + H| - (k - 1)|H|.$$
2. **`Lemma \ref{l:union}` (`subset_coset_union_neg_of_two_cosets`)**: Any sum-free subset
   $A \subseteq \Z_5^n$ ($n \ge 1$) of size $|A| > \frac{3}{2} \cdot 5^{n-1}$ contained in a union
   of two cosets of a proper subgroup $H < \Z_5^n$ is contained in $(e + H) \cup (-e + H)$ for
   some $e \notin H$.
3. **`Proposition \ref{p:1}` (`not_card_three_cosets_of_isSumFree`)**: Any sum-free subset
   $A \subseteq \Z_5^n$ ($n \ge 1$) of size $|A| > \frac{3}{2} \cdot 5^{n-1}$ cannot have
   nonempty intersections with exactly three cosets of a maximal proper subgroup $H < \Z_5^n$.
4. **`Proposition \ref{p:2}` (`card_nonempty_cosets_le_three_of_exists_gt_half`)**: If a sum-free
   subset $A \subseteq \Z_5^n$ ($n \ge 1$) contains more than half of some coset of a maximal
   proper subgroup $H < \Z_5^n$, then $A$ intersects at most three $H$-cosets nontrivially.

## Main declarations

- `kneser_sum_finset`, `kneser_sum_finset_sub`: $k$-fold Kneser addition theorem.
- `subset_coset_union_neg_of_two_cosets`: Lemma 1.
- `not_card_three_cosets_of_isSumFree`, `not_card_image_quotient_eq_three`:
  Proposition 1.
- `card_nonempty_cosets_le_three_of_exists_gt_half`,
  `card_image_quotient_le_three_of_exists_gt_half`: Proposition 2.

## Source correspondence

Compiled `main.tex` (`arXiv:2301.06750v2`):
- Theorem 4 (, lines 191–195): `kneser_sum_finset`, `kneser_sum_finset_sub`.
- Lemma 1 (, lines 202–219): `subset_coset_union_neg_of_two_cosets`.
- Proposition 1 (, lines 225–278): `not_card_three_cosets_of_isSumFree`,
  `not_card_image_quotient_eq_three`.
- Proposition 2 (, lines 280–294): `card_nonempty_cosets_le_three_of_exists_gt_half`,
  `card_image_quotient_le_three_of_exists_gt_half`.
-/

public section

namespace Papers.arxiv_2301_06750

open Finset
open scoped BigOperators Pointwise

/-! ### 1. Kneser's $k$-fold addition theorem (`Theorem \ref{t:Kneser}`) -/

section KneserFold

private lemma sum_finset_nonempty {G : Type*} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} (hk : 1 ≤ k) (A : Fin k → Finset G) (hne : ∀ i, (A i).Nonempty) :
    (∑ i : Fin k, A i).Nonempty := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Fin.sum_univ_one]
    exact hne 0
  | succ k hk ih =>
    rw [Fin.sum_univ_castSucc]
    exact (ih (fun i ↦ A i.castSucc) (fun i ↦ hne i.castSucc)).add (hne (Fin.last k))

private lemma image_sum_finset {G H : Type*} [AddCommGroup G] [DecidableEq G]
    [AddCommGroup H] [DecidableEq H] (f : G →+ H) {k : ℕ} (A : Fin k → Finset G) :
    (∑ i : Fin k, A i).image f = ∑ i : Fin k, (A i).image f := by
  induction k with
  | zero =>
    simp
    rfl
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.image_add, ih]

private lemma kneser_sum_finset_of_trivial_stabilizer {G : Type*} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} (hk : 1 ≤ k) (A : Fin k → Finset G) (hne : ∀ i, (A i).Nonempty)
    (htriv : (∑ i : Fin k, A i).addStabilizer = {0}) :
    ∑ i : Fin k, #(A i) ≤ #(∑ i : Fin k, A i) + (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Fin.sum_univ_one]
    simp
  | succ k hk ih =>
    let S : Finset G := ∑ i : Fin k, A i.castSucc
    let B : Finset G := A (Fin.last k)
    have hS : S.Nonempty := sum_finset_nonempty hk _ (fun i ↦ hne i.castSucc)
    have hB : B.Nonempty := hne (Fin.last k)
    have hSB_sum : ∑ i : Fin (k + 1), A i = S + B := Fin.sum_univ_castSucc A
    rw [hSB_sum] at htriv ⊢
    have hS_stab : S.addStabilizer = {0} := by
      apply Finset.Subset.antisymm
      · rw [← htriv]
        exact Finset.addStabilizer_subset_addStabilizer_add_right hS hB
      · exact Finset.singleton_subset_iff.mpr (Finset.zero_mem_addStabilizer hS)
    have hih := ih (fun i ↦ A i.castSucc) (fun i ↦ hne i.castSucc) hS_stab
    have hk2 := Finset.card_add_card_le_card_add_add_card_stabilizer hS hB
    rw [htriv, Finset.card_singleton] at hk2
    rw [Fin.sum_univ_castSucc]
    dsimp only [S, B] at hk2 ⊢
    have hk1 : k + 1 - 1 = k := by omega
    rw [hk1]
    omega

private lemma card_add_addStabilizer_eq_card_image_mul_card {G : Type*} [AddCommGroup G]
    [DecidableEq G] (S : Finset G) (hS : S.Nonempty) (X : Finset G) :
    #(X + S.addStabilizer) =
      #(X.image (QuotientAddGroup.mk' (AddAction.stabilizer G S))) * #S.addStabilizer := by
  classical
  let H : AddSubgroup G := AddAction.stabilizer G S
  let π : G →+ G ⧸ H := QuotientAddGroup.mk' H
  let F : Finset G := S.addStabilizer
  have hF_iff : ∀ g : G, g ∈ F ↔ g ∈ H := fun g ↦
    Finset.mem_addStabilizer_iff_mem_stabilizer hS
  have hfiber : ∀ q ∈ X.image π,
      #((X + F).filter fun y ↦ π y = q) = #F := by
    intro q hq
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hq
    have hset : ((X + F).filter fun y ↦ π y = π x₀) = F.image (fun f ↦ x₀ + f) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_add, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, f, hf, rfl⟩, hpi⟩
        have hpi_f : π f = 0 := (QuotientAddGroup.eq_zero_iff f).mpr ((hF_iff f).mp hf)
        have hpi_x : π x = π x₀ := by simpa [map_add, hpi_f] using hpi
        have hdiff : x - x₀ ∈ H := by
          have hneg : -x + x₀ ∈ H := QuotientAddGroup.eq.mp hpi_x
          have hsub : x - x₀ = -(-x + x₀) := by abel
          rw [hsub]
          exact H.neg_mem hneg
        have hxf : (x - x₀) + f ∈ F :=
          (hF_iff _).mpr (H.add_mem hdiff ((hF_iff f).mp hf))
        exact ⟨(x - x₀) + f, hxf, by abel⟩
      · rintro ⟨f, hf, rfl⟩
        refine ⟨⟨x₀, hx₀, f, hf, rfl⟩, ?_⟩
        have hpi_f : π f = 0 := (QuotientAddGroup.eq_zero_iff f).mpr ((hF_iff f).mp hf)
        simp [map_add, hpi_f]
    rw [hset, Finset.card_image_of_injective _ (add_right_injective x₀)]
  have hmaps : ∀ y ∈ X + F, π y ∈ X.image π := by
    intro y hy
    obtain ⟨x, hx, f, hf, rfl⟩ := Finset.mem_add.mp hy
    have hpi_f : π f = 0 := (QuotientAddGroup.eq_zero_iff f).mpr ((hF_iff f).mp hf)
    refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
    simp [map_add, hpi_f]
  calc #(X + S.addStabilizer)
      = #(X + F) := rfl
    _ = ∑ q ∈ X.image π, #((X + F).filter fun y ↦ π y = q) :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ = ∑ _ ∈ X.image π, #F := Finset.sum_congr rfl hfiber
    _ = #(X.image π) * #F := by rw [Finset.sum_const, smul_eq_mul]

/-- **Theorem 4 (, Kneser's $k$-fold addition theorem)** of `arXiv:2301.06750`:
for nonempty finite subsets `A 0, ..., A (k - 1)` (`1 ≤ k`) of an abelian group `G` with stabilizer
`H := (∑ i, A i).addStabilizer`,
`∑ i, #(A i + H) ≤ #(∑ i, A i) + (k - 1) * #H`. -/
theorem kneser_sum_finset {G : Type*} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} (hk : 1 ≤ k) (A : Fin k → Finset G) (hne : ∀ i, (A i).Nonempty) :
    ∑ i : Fin k, #(A i + (∑ j : Fin k, A j).addStabilizer) ≤
      #(∑ i : Fin k, A i) + (k - 1) * #(∑ i : Fin k, A i).addStabilizer := by
  classical
  let S : Finset G := ∑ i : Fin k, A i
  have hS : S.Nonempty := sum_finset_nonempty hk A hne
  let H : AddSubgroup G := AddAction.stabilizer G S
  let π : G →+ G ⧸ H := QuotientAddGroup.mk' H
  let Ā : Fin k → Finset (G ⧸ H) := fun i ↦ (A i).image π
  have hĀ_ne : ∀ i, (Ā i).Nonempty := fun i ↦ (hne i).image π
  have hĀ_sum : ∑ i : Fin k, Ā i = S.image π := (image_sum_finset π A).symm
  have hĀ_triv : (∑ i : Fin k, Ā i).addStabilizer = {0} := by
    rw [hĀ_sum]
    have hcard1 : #(S.image π).addStabilizer = 1 :=
      Finset.card_addStabilizer_image_quotient hS
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
    have h0 : (0 : G ⧸ H) ∈ (S.image π).addStabilizer :=
      Finset.zero_mem_addStabilizer (hS.image π)
    rw [hx, Finset.mem_singleton] at h0
    subst h0
    exact hx
  have hquot_ineq := kneser_sum_finset_of_trivial_stabilizer hk Ā hĀ_ne hĀ_triv
  rw [hĀ_sum] at hquot_ineq
  have hmul := Nat.mul_le_mul_right #S.addStabilizer hquot_ineq
  have hlhs : (∑ i : Fin k, #(Ā i)) * #S.addStabilizer =
      ∑ i : Fin k, #(A i + S.addStabilizer) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (card_add_addStabilizer_eq_card_image_mul_card S hS (A i)).symm
  have hrhs : (#(S.image π) + (k - 1)) * #S.addStabilizer =
      #S + (k - 1) * #S.addStabilizer := by
    rw [Nat.add_mul]
    congr 1
    calc #(S.image π) * #S.addStabilizer
        = #(S + S.addStabilizer) :=
          (card_add_addStabilizer_eq_card_image_mul_card S hS S).symm
      _ = #S := by rw [Finset.add_addStabilizer_eq_self hS]
  rwa [hlhs, hrhs] at hmul

/-- Subtraction form of **Theorem 4**:
`∑ i, #(A i + H) - (k - 1) * #H ≤ #(∑ i, A i)`. -/
theorem kneser_sum_finset_sub {G : Type*} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} (hk : 1 ≤ k) (A : Fin k → Finset G) (hne : ∀ i, (A i).Nonempty) :
    (∑ i : Fin k, #(A i + (∑ j : Fin k, A j).addStabilizer)) -
        (k - 1) * #(∑ i : Fin k, A i).addStabilizer ≤
      #(∑ i : Fin k, A i) :=
  Nat.sub_le_iff_le_add.mpr (kneser_sum_finset hk A hne)

end KneserFold

/-! ### 2. Two-coset containment lemma (`Lemma \ref{l:union}`) -/

section TwoCosets

/-- **Lemma 1** of `arXiv:2301.06750`:
Let `n ≥ 1` and suppose `A ⊆ Fin n → ZMod 5` is sum-free with `2 * #A > 3 * 5 ^ (n - 1)`. If `A`
is contained in a union of two cosets of a proper subgroup `H < Fin n → ZMod 5`, then there exists
`e ∉ H` such that `A ⊆ (e + H) ∪ (-e + H)`. -/
theorem subset_coset_union_neg_of_two_cosets {n : ℕ} (hn : 1 ≤ n)
    {A : Finset (Fin n → ZMod 5)} (hA : Set.IsSumFree (A : Set (Fin n → ZMod 5)))
    (hcard : 3 * 5 ^ (n - 1) < 2 * #A)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH_proper : H ≠ ⊤)
    {e₁ e₂ : Fin n → ZMod 5}
    (hsub : (A : Set (Fin n → ZMod 5)) ⊆
      (e₁ +ᵥ (H : Set (Fin n → ZMod 5))) ∪ (e₂ +ᵥ (H : Set (Fin n → ZMod 5)))) :
    ∃ e : Fin n → ZMod 5, e ∉ H ∧
      (A : Set (Fin n → ZMod 5)) ⊆
        (e +ᵥ (H : Set (Fin n → ZMod 5))) ∪ ((-e) +ᵥ (H : Set (Fin n → ZMod 5))) := by
  classical
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let Hfin : Finset (Fin n → ZMod 5) := Finset.univ.filter fun h ↦ h ∈ H
  let C₁ : Finset (Fin n → ZMod 5) := Hfin.image fun h ↦ e₁ + h
  let C₂ : Finset (Fin n → ZMod 5) := Hfin.image fun h ↦ e₂ + h
  have hC₁_mem : ∀ x, x ∈ C₁ ↔ x ∈ e₁ +ᵥ (H : Set (Fin n → ZMod 5)) := by
    intro x
    simp only [C₁, Hfin, mem_image, mem_filter, mem_univ, true_and,
      Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe]
    constructor
    · rintro ⟨h, hhH, rfl⟩
      simpa only [neg_add_cancel_left] using hhH
    · intro hxH
      exact ⟨-e₁ + x, hxH, add_neg_cancel_left e₁ x⟩
  have hC₂_mem : ∀ x, x ∈ C₂ ↔ x ∈ e₂ +ᵥ (H : Set (Fin n → ZMod 5)) := by
    intro x
    simp only [C₂, Hfin, mem_image, mem_filter, mem_univ, true_and,
      Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe]
    constructor
    · rintro ⟨h, hhH, rfl⟩
      simpa only [neg_add_cancel_left] using hhH
    · intro hxH
      exact ⟨-e₂ + x, hxH, add_neg_cancel_left e₂ x⟩
  have hC₁_card : #C₁ = Nat.card H := by
    rw [Finset.card_image_of_injective _ (add_right_injective e₁), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hC₂_card : #C₂ = Nat.card H := by
    rw [Finset.card_image_of_injective _ (add_right_injective e₂), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hsub_fin : A ⊆ C₁ ∪ C₂ := by
    intro x hxA
    rcases hsub hxA with h1 | h2
    · exact Finset.mem_union_left _ ((hC₁_mem x).mpr h1)
    · exact Finset.mem_union_right _ ((hC₂_mem x).mpr h2)
  have hcard_le_2H : #A ≤ 2 * Nat.card H := by
    calc #A ≤ #(C₁ ∪ C₂) := Finset.card_le_card hsub_fin
      _ ≤ #C₁ + #C₂ := Finset.card_union_le C₁ C₂
      _ = Nat.card H + Nat.card H := by rw [hC₁_card, hC₂_card]
      _ = 2 * Nat.card H := by omega
  obtain ⟨k, hkn, hcardH_pow⟩ := natCard_addSubgroup_eq_five_pow H
  have hkne : k ≠ n := by
    intro heq
    subst heq
    apply hH_proper
    let _ : Fintype H := Fintype.ofFinite H
    have hV_card : Nat.card (Fin k → ZMod 5) = 5 ^ k := by
      simp [Nat.card_eq_fintype_card, ZMod.card]
    have hcard_eq : Fintype.card H = Fintype.card (Fin k → ZMod 5) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardH_pow, hV_card]
    rw [eq_top_iff]
    intro x _
    have hsurj : Function.Surjective (Subtype.val : H → (Fin k → ZMod 5)) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, hcard_eq⟩ |>.2
    obtain ⟨y, rfl⟩ := hsurj x
    exact y.2
  have hk_eq : k = n - 1 := by
    by_contra hne
    have hkle2 : k ≤ n - 2 := by omega
    have hpow_le : 5 ^ k * 5 ≤ 5 ^ (n - 1) := by
      calc 5 ^ k * 5 = 5 ^ (k + 1) := (pow_succ 5 k).symm
        _ ≤ 5 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hcardH : Nat.card H = 5 ^ (n - 1) := hk_eq ▸ hcardH_pow
  have hH_coatom : IsCoatom H := (isCoatom_iff_natCard_eq_five_pow hn H).mpr hcardH
  have hdisj_C : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 : -e₁ + x ∈ H := by
      simpa only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe] using
        (hC₁_mem x).mp hx1
    have h2 : -e₂ + x ∈ H := by
      simpa only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe] using
        (hC₂_mem x).mp hx2
    have hcoset_eq : C₁ = C₂ := by
      ext y
      rw [hC₁_mem, hC₂_mem]
      simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe]
      constructor
      · intro hy1
        have hdiff : -e₂ + y = (-e₂ + x) - (-e₁ + x) + (-e₁ + y) := by abel
        rw [hdiff]
        exact H.add_mem (H.sub_mem h2 h1) hy1
      · intro hy2
        have hdiff : -e₁ + y = (-e₁ + x) - (-e₂ + x) + (-e₂ + y) := by abel
        rw [hdiff]
        exact H.add_mem (H.sub_mem h1 h2) hy2
    have hA_le_H : #A ≤ Nat.card H := by
      rw [hcoset_eq, Finset.union_idempotent] at hsub_fin
      calc #A ≤ #C₂ := Finset.card_le_card hsub_fin
        _ = Nat.card H := hC₂_card
    omega
  let A₁ : Finset (Fin n → ZMod 5) := (A.image fun x ↦ x - e₁).filter fun h ↦ h ∈ H
  let A₂ : Finset (Fin n → ZMod 5) := (A.image fun x ↦ x - e₂).filter fun h ↦ h ∈ H
  have hA₁_mem : ∀ h, h ∈ A₁ ↔ h ∈ H ∧ e₁ + h ∈ A := by
    intro h
    simp only [A₁, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨x, hxA, rfl⟩, hhH⟩
      exact ⟨hhH, by rwa [add_sub_cancel]⟩
    · rintro ⟨hhH, hmem⟩
      exact ⟨⟨e₁ + h, hmem, add_sub_cancel_left _ _⟩, hhH⟩
  have hA₂_mem : ∀ h, h ∈ A₂ ↔ h ∈ H ∧ e₂ + h ∈ A := by
    intro h
    simp only [A₂, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨x, hxA, rfl⟩, hhH⟩
      exact ⟨hhH, by rwa [add_sub_cancel]⟩
    · rintro ⟨hhH, hmem⟩
      exact ⟨⟨e₂ + h, hmem, add_sub_cancel_left _ _⟩, hhH⟩
  have hA_part : #A₁ + #A₂ = #A := by
    have h1 : A ∩ C₁ = A₁.image (fun h ↦ e₁ + h) := by
      ext x
      rw [mem_inter, hC₁_mem, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe,
        mem_image]
      simp only [hA₁_mem]
      constructor
      · rintro ⟨hxA, hxH⟩
        exact ⟨-e₁ + x, ⟨hxH, by rwa [add_neg_cancel_left]⟩, add_neg_cancel_left e₁ x⟩
      · rintro ⟨h, ⟨hhH, hmem⟩, rfl⟩
        exact ⟨hmem, by simpa only [neg_add_cancel_left] using hhH⟩
    have h2 : A ∩ C₂ = A₂.image (fun h ↦ e₂ + h) := by
      ext x
      rw [mem_inter, hC₂_mem, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe,
        mem_image]
      simp only [hA₂_mem]
      constructor
      · rintro ⟨hxA, hxH⟩
        exact ⟨-e₂ + x, ⟨hxH, by rwa [add_neg_cancel_left]⟩, add_neg_cancel_left e₂ x⟩
      · rintro ⟨h, ⟨hhH, hmem⟩, rfl⟩
        exact ⟨hmem, by simpa only [neg_add_cancel_left] using hhH⟩
    have hunion : (A ∩ C₁) ∪ (A ∩ C₂) = A := by
      rw [← Finset.inter_union_distrib_left]
      exact Finset.inter_eq_left.mpr hsub_fin
    have hdisj_AC : Disjoint (A ∩ C₁) (A ∩ C₂) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_C
    calc #A₁ + #A₂
        = #(A₁.image (fun h ↦ e₁ + h)) + #(A₂.image (fun h ↦ e₂ + h)) := by
          rw [Finset.card_image_of_injective _ (add_right_injective e₁),
            Finset.card_image_of_injective _ (add_right_injective e₂)]
      _ = #(A ∩ C₁) + #(A ∩ C₂) := by rw [← h1, ← h2]
      _ = #((A ∩ C₁) ∪ (A ∩ C₂)) := (Finset.card_union_of_disjoint hdisj_AC).symm
      _ = #A := by rw [hunion]
  have hHfin_card : #Hfin = 5 ^ (n - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcardH
    exact hcardH
  have hA₁_le : #A₁ ≤ 5 ^ (n - 1) := by
    rw [← hHfin_card]
    exact Finset.card_le_card fun h hh ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hA₁_mem h).mp hh |>.1⟩
  have hA₂_le : #A₂ ≤ 5 ^ (n - 1) := by
    rw [← hHfin_card]
    exact Finset.card_le_card fun h hh ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hA₂_mem h).mp hh |>.1⟩
  have hA₁_gt : 5 ^ (n - 1) < 2 * #A₁ := by omega
  have hA₂_gt : 5 ^ (n - 1) < 2 * #A₂ := by omega
  have hpigeon : ∀ {X Y : Finset (Fin n → ZMod 5)},
      (∀ x ∈ X, x ∈ H) → (∀ y ∈ Y, y ∈ H) → 5 ^ (n - 1) < #X + #Y → X + Y = Hfin := by
    intro X Y hXH hYH hXY
    let _ : Fintype H := Fintype.ofFinite H
    let X' : Finset H := X.subtype fun x ↦ x ∈ H
    let Y' : Finset H := Y.subtype fun y ↦ y ∈ H
    have hX'_card : #X' = #X := (Finset.card_subtype _ _).trans
      (by congr 1; exact Finset.filter_true_of_mem hXH)
    have hY'_card : #Y' = #Y := (Finset.card_subtype _ _).trans
      (by congr 1; exact Finset.filter_true_of_mem hYH)
    have huniv : X' + Y' = Finset.univ := by
      apply Finset.add_eq_univ_of_card_add_card_gt
      rw [hX'_card, hY'_card, ← Nat.card_eq_fintype_card, hcardH]
      exact hXY
    ext z
    simp only [Finset.mem_add, Hfin, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact H.add_mem (hXH x hx) (hYH y hy)
    · intro hzH
      have hmem : (⟨z, hzH⟩ : H) ∈ X' + Y' := huniv ▸ Finset.mem_univ _
      obtain ⟨⟨x, hxH⟩, hx', ⟨y, hyH⟩, hy', hxy⟩ := Finset.mem_add.mp hmem
      rw [Finset.mem_subtype] at hx' hy'
      exact ⟨x, hx', y, hy', congrArg Subtype.val hxy⟩
  have h2A₁ : A₁ + A₁ = Hfin :=
    hpigeon (fun h hh ↦ (hA₁_mem h).mp hh |>.1) (fun h hh ↦ (hA₁_mem h).mp hh |>.1) (by omega)
  have h2A₂ : A₂ + A₂ = Hfin :=
    hpigeon (fun h hh ↦ (hA₂_mem h).mp hh |>.1) (fun h hh ↦ (hA₂_mem h).mp hh |>.1) (by omega)
  have hA₁₂ : A₁ + A₂ = Hfin :=
    hpigeon (fun h hh ↦ (hA₁_mem h).mp hh |>.1) (fun h hh ↦ (hA₂_mem h).mp hh |>.1) (by omega)
  have hnot_mem_2e₁ : ∀ h ∈ H, e₁ + e₁ + h ∉ A := by
    intro h hhH hmem
    have hhfin : h ∈ A₁ + A₁ := h2A₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhH⟩
    obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := Finset.mem_add.mp hhfin
    have hsum : (e₁ + h₁) + (e₁ + h₂) = e₁ + e₁ + (h₁ + h₂) := by abel
    exact hA ((hA₁_mem h₁).mp hh₁).2 ((hA₁_mem h₂).mp hh₂).2 (hsum ▸ hmem)
  have hnot_mem_2e₂ : ∀ h ∈ H, e₂ + e₂ + h ∉ A := by
    intro h hhH hmem
    have hhfin : h ∈ A₂ + A₂ := h2A₂ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhH⟩
    obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := Finset.mem_add.mp hhfin
    have hsum : (e₂ + h₁) + (e₂ + h₂) = e₂ + e₂ + (h₁ + h₂) := by abel
    exact hA ((hA₂_mem h₁).mp hh₁).2 ((hA₂_mem h₂).mp hh₂).2 (hsum ▸ hmem)
  have hnot_mem_e₁₂ : ∀ h ∈ H, e₁ + e₂ + h ∉ A := by
    intro h hhH hmem
    have hhfin : h ∈ A₁ + A₂ := hA₁₂ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhH⟩
    obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := Finset.mem_add.mp hhfin
    have hsum : (e₁ + h₁) + (e₂ + h₂) = e₁ + e₂ + (h₁ + h₂) := by abel
    exact hA ((hA₁_mem h₁).mp hh₁).2 ((hA₂_mem h₂).mp hh₂).2 (hsum ▸ hmem)
  have hA₁_ne : A₁.Nonempty := Finset.card_pos.mp (by omega)
  have hA₂_ne : A₂.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨h₁₀, hh₁₀⟩ := hA₁_ne
  obtain ⟨h₂₀, hh₂₀⟩ := hA₂_ne
  have he₁_not_H : e₁ ∉ H := by
    intro he₁H
    have hk : e₁ + e₁ + (h₁₀ - e₁) ∈ A := by
      have : e₁ + e₁ + (h₁₀ - e₁) = e₁ + h₁₀ := by abel
      rw [this]
      exact ((hA₁_mem h₁₀).mp hh₁₀).2
    exact hnot_mem_2e₁ (h₁₀ - e₁) (H.sub_mem ((hA₁_mem h₁₀).mp hh₁₀).1 he₁H) hk
  obtain ⟨⟨j, h_diff⟩, ⟨hhH, hj_eq⟩, -⟩ := existsUnique_coset_decomp hn hH_coatom he₁_not_H e₂
  change h_diff ∈ H at hhH
  change j • e₁ + h_diff = e₂ at hj_eq
  have h2_smul : ∀ v : Fin n → ZMod 5, (2 : ZMod 5) • v = v + v := fun v ↦ by
    have h2 : (2 : ZMod 5) = 1 + 1 := rfl
    rw [h2, add_smul, one_smul]
  have hj_ne0 : j ≠ 0 := by
    intro hj0
    rw [hj0, zero_smul, zero_add] at hj_eq
    have hk : e₁ + e₂ + (h₁₀ - h_diff) ∈ A := by
      have : e₁ + e₂ + (h₁₀ - h_diff) = e₁ + h₁₀ := by rw [← hj_eq]; abel
      rw [this]
      exact ((hA₁_mem h₁₀).mp hh₁₀).2
    exact hnot_mem_e₁₂ (h₁₀ - h_diff) (H.sub_mem ((hA₁_mem h₁₀).mp hh₁₀).1 hhH) hk
  have hj_ne1 : j ≠ 1 := by
    intro hj1
    rw [hj1, one_smul] at hj_eq
    rw [Finset.disjoint_left] at hdisj_C
    apply hdisj_C (a := e₂ + h₂₀)
    · rw [hC₁_mem, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe]
      have : -e₁ + (e₂ + h₂₀) = h_diff + h₂₀ := by rw [← hj_eq]; abel
      rw [this]
      exact H.add_mem hhH ((hA₂_mem h₂₀).mp hh₂₀).1
    · rw [hC₂_mem, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_cancel_left,
        SetLike.mem_coe]
      exact ((hA₂_mem h₂₀).mp hh₂₀).1
  have hj_ne2 : j ≠ 2 := by
    intro hj2
    rw [hj2, h2_smul] at hj_eq
    have hk : e₁ + e₁ + (h_diff + h₂₀) ∈ A := by
      have : e₁ + e₁ + (h_diff + h₂₀) = e₂ + h₂₀ := by rw [← hj_eq]; abel
      rw [this]
      exact ((hA₂_mem h₂₀).mp hh₂₀).2
    exact hnot_mem_2e₁ (h_diff + h₂₀) (H.add_mem hhH ((hA₂_mem h₂₀).mp hh₂₀).1) hk
  have hj_ne3 : j ≠ 3 := by
    intro hj3
    rw [hj3] at hj_eq
    have h6e : e₂ + e₂ = e₁ + ((2 : ZMod 5) • h_diff) := by
      calc e₂ + e₂ = (2 : ZMod 5) • e₂ := (h2_smul e₂).symm
        _ = (2 : ZMod 5) • ((3 : ZMod 5) • e₁ + h_diff) := by rw [← hj_eq]
        _ = (2 : ZMod 5) • ((3 : ZMod 5) • e₁) + (2 : ZMod 5) • h_diff := smul_add _ _ _
        _ = ((2 : ZMod 5) * 3) • e₁ + (2 : ZMod 5) • h_diff := by rw [mul_smul]
        _ = (1 : ZMod 5) • e₁ + (2 : ZMod 5) • h_diff := by
          have h23 : (2 : ZMod 5) * 3 = 1 := by decide
          rw [h23]
        _ = e₁ + (2 : ZMod 5) • h_diff := by rw [one_smul]
    have h2hH : (2 : ZMod 5) • h_diff ∈ H := by
      rw [h2_smul]
      exact H.add_mem hhH hhH
    have hk : e₂ + e₂ + (h₁₀ - (2 : ZMod 5) • h_diff) ∈ A := by
      have : e₂ + e₂ + (h₁₀ - (2 : ZMod 5) • h_diff) = e₁ + h₁₀ := by rw [h6e]; abel
      rw [this]
      exact ((hA₁_mem h₁₀).mp hh₁₀).2
    exact hnot_mem_2e₂ (h₁₀ - (2 : ZMod 5) • h_diff)
      (H.sub_mem ((hA₁_mem h₁₀).mp hh₁₀).1 h2hH) hk
  have hj4 : j = -1 := by
    fin_cases j
    · exact absurd rfl hj_ne0
    · exact absurd rfl hj_ne1
    · exact absurd rfl hj_ne2
    · exact absurd rfl hj_ne3
    · rfl
  rw [hj4] at hj_eq
  change (-1 : ZMod 5) • e₁ + h_diff = e₂ at hj_eq
  rw [neg_one_smul] at hj_eq
  refine ⟨e₁, he₁_not_H, fun x hxA ↦ ?_⟩
  rcases hsub hxA with h1 | h2
  · exact Or.inl h1
  · right
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at h2 ⊢
    have hdiff : -(-e₁) + x = h_diff + (-e₂ + x) := by rw [← hj_eq]; abel
    rw [hdiff]
    exact H.add_mem hhH h2

end TwoCosets

/-! ### 3. Three-coset obstruction (`Proposition \ref{p:1}`) -/

section ThreeCosets

private lemma card_stabilizer_le_five_pow_sub_two {n : ℕ} (hn : 2 ≤ n)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : IsCoatom H)
    {S C : Finset (Fin n → ZMod 5)} (hS_ne : S.Nonempty) (hC_ne : C.Nonempty)
    (hSH : (S : Set (Fin n → ZMod 5)) ⊆ (H : Set (Fin n → ZMod 5)))
    (hCH : (C : Set (Fin n → ZMod 5)) ⊆ (H : Set (Fin n → ZMod 5)))
    (hdisj : Disjoint S C) :
    #S.addStabilizer ≤ 5 ^ (n - 2) := by
  classical
  let F : AddSubgroup (Fin n → ZMod 5) := AddAction.stabilizer (Fin n → ZMod 5) S
  have hF_card : #S.addStabilizer = Nat.card F := Finset.card_addStabilizer_eq_natCard hS_ne
  obtain ⟨k, hkn, hcardF⟩ := natCard_addSubgroup_eq_five_pow F
  have hF_le_H : F ≤ H := by
    intro f hf
    obtain ⟨s, hs⟩ := hS_ne
    have hfs : f + s ∈ S := by
      have := AddAction.mem_stabilizer_iff.mp hf
      rw [← this]
      exact Finset.vadd_mem_vadd_finset hs
    have : f = (f + s) - s := (add_sub_cancel_right f s).symm
    rw [this]
    exact H.sub_mem (hSH hfs) (hSH hs)
  have hF_ne_H : F ≠ H := by
    intro hFH
    obtain ⟨s, hs⟩ := hS_ne
    obtain ⟨c, hc⟩ := hC_ne
    have hcs : c - s ∈ F := by
      rw [hFH]
      exact H.sub_mem (hCH hc) (hSH hs)
    have hc_in_S : c ∈ S := by
      have hact : (c - s) +ᵥ S = S := AddAction.mem_stabilizer_iff.mp hcs
      have hmem : (c - s) +ᵥ s ∈ (c - s) +ᵥ S := Finset.vadd_mem_vadd_finset hs
      rw [hact, vadd_eq_add, sub_add_cancel] at hmem
      exact hmem
    exact Finset.disjoint_left.mp hdisj hc_in_S hc
  have hcardH : Nat.card H = 5 ^ (n - 1) := (isCoatom_iff_natCard_eq_five_pow (by omega) H).mp hH
  have hcard_lt : Nat.card F < Nat.card H := by
    let _ : Fintype F := Fintype.ofFinite F
    let _ : Fintype H := Fintype.ofFinite H
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr (lt_of_le_of_ne hF_le_H hF_ne_H))
  rw [hcardF, hcardH] at hcard_lt
  have hk_lt : k < n - 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 5)).mp hcard_lt
  rw [hF_card, hcardF]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma sum_card_cosetFiber_five {n : ℕ} (hn : 1 ≤ n)
    (A : Finset (Fin n → ZMod 5)) {H : AddSubgroup (Fin n → ZMod 5)} (hH : IsCoatom H)
    {e : Fin n → ZMod 5} (he : e ∉ H) :
    #(cosetFiber A H e 0) + #(cosetFiber A H e 1) + #(cosetFiber A H e 2) +
      #(cosetFiber A H e 3) + #(cosetFiber A H e 4) = #A := by
  have htot := sum_card_cosetFiber hn A hH he
  have h5 : ∑ i : ZMod 5, #(cosetFiber A H e i) =
      #(cosetFiber A H e 0) + #(cosetFiber A H e 1) + #(cosetFiber A H e 2) +
        #(cosetFiber A H e 3) + #(cosetFiber A H e 4) := by
    change ∑ i : Fin 5, #(cosetFiber A H e i) = _
    rw [Fin.sum_univ_five]
    rfl
  rwa [h5] at htot

private lemma not_three_cosets_case_i {n : ℕ} (hn : 2 ≤ n)
    {A : Finset (Fin n → ZMod 5)} (hA : Set.IsSumFree (A : Set (Fin n → ZMod 5)))
    (hcard : 3 * 5 ^ (n - 1) < 2 * #A)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : IsCoatom H)
    {e : Fin n → ZMod 5} (he : e ∉ H)
    (h2 : cosetFiber A H e 2 = ∅) (h3 : cosetFiber A H e 3 = ∅)
    (h0_ne : (cosetFiber A H e 0).Nonempty)
    (h1_ne : (cosetFiber A H e 1).Nonempty)
    (h4_ne : (cosetFiber A H e 4).Nonempty) : False := by
  let A₀ := cosetFiber A H e 0
  let A₁ := cosetFiber A H e 1
  let A₄ := cosetFiber A H e 4
  have hsumA : #A₀ + #A₁ + #A₄ = #A := by
    have htot := sum_card_cosetFiber_five (by omega) A hH he
    rw [h2, h3, Finset.card_empty] at htot
    change #A₀ + #A₁ + 0 + 0 + #A₄ = #A at htot
    omega
  have hdisj : Disjoint (A₁ + A₄) A₀ := by
    have h14 : (1 : ZMod 5) + 4 = 0 := by decide
    simpa only [h14] using disjoint_add_cosetFiber_of_isSumFree hA H e 1 4
  have hsubH : ((A₁ + A₄ : Finset (Fin n → ZMod 5)) : Set (Fin n → ZMod 5)) ⊆
      (H : Set (Fin n → ZMod 5)) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_add] at hx
    obtain ⟨h₁, hh₁, h₄, hh₄, rfl⟩ := hx
    exact H.add_mem (cosetFiber_subset_subgroup A H e 1 hh₁)
      (cosetFiber_subset_subgroup A H e 4 hh₄)
  have hle_H : #(A₁ + A₄) + #A₀ ≤ 5 ^ (n - 1) := by
    classical
    let Hfin : Finset (Fin n → ZMod 5) := Finset.univ.filter fun h ↦ h ∈ H
    have hunion : (A₁ + A₄) ∪ A₀ ⊆ Hfin := by
      intro x hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hx with hx14 | hx0
      · exact hsubH hx14
      · exact cosetFiber_subset_subgroup A H e 0 hx0
    have hcardH : #Hfin = 5 ^ (n - 1) := by
      calc #Hfin = Fintype.card H := (Fintype.card_subtype _).symm
        _ = Nat.card H := (Nat.card_eq_fintype_card (α := H)).symm
        _ = 5 ^ (n - 1) := (isCoatom_iff_natCard_eq_five_pow (by omega) H).mp hH
    calc #(A₁ + A₄) + #A₀ = #((A₁ + A₄) ∪ A₀) := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ #Hfin := Finset.card_le_card hunion
      _ = 5 ^ (n - 1) := hcardH
  have hkneser : #A₁ + #A₄ ≤ #(A₁ + A₄) + #(A₁ + A₄).addStabilizer :=
    Finset.card_add_card_le_card_add_add_card_stabilizer h1_ne h4_ne
  have hF_le : #(A₁ + A₄).addStabilizer ≤ 5 ^ (n - 2) :=
    card_stabilizer_le_five_pow_sub_two hn hH (h1_ne.add h4_ne) h0_ne hsubH
      (cosetFiber_subset_subgroup A H e 0) hdisj
  have hpow : 5 ^ (n - 1) = 5 * 5 ^ (n - 2) := by
    have : n - 1 = (n - 2) + 1 := by omega
    rw [this, pow_succ']
  omega

private lemma not_three_cosets_case_ii {n : ℕ} (hn : 2 ≤ n)
    {A : Finset (Fin n → ZMod 5)} (hA : Set.IsSumFree (A : Set (Fin n → ZMod 5)))
    (hcard : 3 * 5 ^ (n - 1) < 2 * #A)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : IsCoatom H)
    {e : Fin n → ZMod 5} (he : e ∉ H)
    (h0 : cosetFiber A H e 0 = ∅) (h4 : cosetFiber A H e 4 = ∅)
    (h1_ne : (cosetFiber A H e 1).Nonempty)
    (h2_ne : (cosetFiber A H e 2).Nonempty)
    (h3_ne : (cosetFiber A H e 3).Nonempty) : False := by
  let A₁ := cosetFiber A H e 1
  let A₂ := cosetFiber A H e 2
  let A₃ := cosetFiber A H e 3
  have hsumA : #A₁ + #A₂ + #A₃ = #A := by
    have htot := sum_card_cosetFiber_five (by omega) A hH he
    rw [h0, h4, Finset.card_empty] at htot
    change 0 + #A₁ + #A₂ + #A₃ + 0 = #A at htot
    omega
  have hdisj : Disjoint (A₁ + A₂) A₃ := by
    have h12 : (1 : ZMod 5) + 2 = 3 := by decide
    simpa only [h12] using disjoint_add_cosetFiber_of_isSumFree hA H e 1 2
  have hsubH : ((A₁ + A₂ : Finset (Fin n → ZMod 5)) : Set (Fin n → ZMod 5)) ⊆
      (H : Set (Fin n → ZMod 5)) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_add] at hx
    obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := hx
    exact H.add_mem (cosetFiber_subset_subgroup A H e 1 hh₁)
      (cosetFiber_subset_subgroup A H e 2 hh₂)
  have hle_H : #(A₁ + A₂) + #A₃ ≤ 5 ^ (n - 1) := by
    classical
    let Hfin : Finset (Fin n → ZMod 5) := Finset.univ.filter fun h ↦ h ∈ H
    have hunion : (A₁ + A₂) ∪ A₃ ⊆ Hfin := by
      intro x hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hx with hx12 | hx3
      · exact hsubH hx12
      · exact cosetFiber_subset_subgroup A H e 3 hx3
    have hcardH : #Hfin = 5 ^ (n - 1) := by
      calc #Hfin = Fintype.card H := (Fintype.card_subtype _).symm
        _ = Nat.card H := (Nat.card_eq_fintype_card (α := H)).symm
        _ = 5 ^ (n - 1) := (isCoatom_iff_natCard_eq_five_pow (by omega) H).mp hH
    calc #(A₁ + A₂) + #A₃ = #((A₁ + A₂) ∪ A₃) := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ #Hfin := Finset.card_le_card hunion
      _ = 5 ^ (n - 1) := hcardH
  have hkneser : #A₁ + #A₂ ≤ #(A₁ + A₂) + #(A₁ + A₂).addStabilizer :=
    Finset.card_add_card_le_card_add_add_card_stabilizer h1_ne h2_ne
  have hF_le : #(A₁ + A₂).addStabilizer ≤ 5 ^ (n - 2) :=
    card_stabilizer_le_five_pow_sub_two hn hH (h1_ne.add h2_ne) h3_ne hsubH
      (cosetFiber_subset_subgroup A H e 3) hdisj
  have hpow : 5 ^ (n - 1) = 5 * 5 ^ (n - 2) := by
    have : n - 1 = (n - 2) + 1 := by omega
    rw [this, pow_succ']
  omega

private lemma not_three_cosets_case_iii {n : ℕ} (hn : 2 ≤ n)
    {A : Finset (Fin n → ZMod 5)} (hA : Set.IsSumFree (A : Set (Fin n → ZMod 5)))
    (hcard : 3 * 5 ^ (n - 1) < 2 * #A)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : IsCoatom H)
    {e : Fin n → ZMod 5} (he : e ∉ H)
    (h3 : cosetFiber A H e 3 = ∅) (h4 : cosetFiber A H e 4 = ∅)
    (h0_ne : (cosetFiber A H e 0).Nonempty)
    (h1_ne : (cosetFiber A H e 1).Nonempty)
    (h2_ne : (cosetFiber A H e 2).Nonempty) : False := by
  let A₀ := cosetFiber A H e 0
  let A₁ := cosetFiber A H e 1
  let A₂ := cosetFiber A H e 2
  have hsumA : #A₀ + #A₁ + #A₂ = #A := by
    have htot := sum_card_cosetFiber_five (by omega) A hH he
    rw [h3, h4, Finset.card_empty] at htot
    change #A₀ + #A₁ + #A₂ + 0 + 0 = #A at htot
    omega
  have hdisj1 : Disjoint (A₀ + A₁) A₁ := by
    simpa only [zero_add] using disjoint_add_cosetFiber_of_isSumFree hA H e 0 1
  have hdisj2 : Disjoint (A₀ + A₂) A₂ := by
    simpa only [zero_add] using disjoint_add_cosetFiber_of_isSumFree hA H e 0 2
  have hsubH1 : ((A₀ + A₁ : Finset (Fin n → ZMod 5)) : Set (Fin n → ZMod 5)) ⊆
      (H : Set (Fin n → ZMod 5)) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_add] at hx
    obtain ⟨h₀, hh₀, h₁, hh₁, rfl⟩ := hx
    exact H.add_mem (cosetFiber_subset_subgroup A H e 0 hh₀)
      (cosetFiber_subset_subgroup A H e 1 hh₁)
  have hsubH2 : ((A₀ + A₂ : Finset (Fin n → ZMod 5)) : Set (Fin n → ZMod 5)) ⊆
      (H : Set (Fin n → ZMod 5)) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_add] at hx
    obtain ⟨h₀, hh₀, h₂, hh₂, rfl⟩ := hx
    exact H.add_mem (cosetFiber_subset_subgroup A H e 0 hh₀)
      (cosetFiber_subset_subgroup A H e 2 hh₂)
  have hcardH : Nat.card H = 5 ^ (n - 1) := (isCoatom_iff_natCard_eq_five_pow (by omega) H).mp hH
  have hle_H1 : #(A₀ + A₁) + #A₁ ≤ 5 ^ (n - 1) := by
    classical
    let Hfin : Finset (Fin n → ZMod 5) := Finset.univ.filter fun h ↦ h ∈ H
    have hunion : (A₀ + A₁) ∪ A₁ ⊆ Hfin := by
      intro x hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hx with hx01 | hx1
      · exact hsubH1 hx01
      · exact cosetFiber_subset_subgroup A H e 1 hx1
    have hHfin : #Hfin = 5 ^ (n - 1) := by
      calc #Hfin = Fintype.card H := (Fintype.card_subtype _).symm
        _ = Nat.card H := (Nat.card_eq_fintype_card (α := H)).symm
        _ = 5 ^ (n - 1) := hcardH
    calc #(A₀ + A₁) + #A₁ = #((A₀ + A₁) ∪ A₁) := (Finset.card_union_of_disjoint hdisj1).symm
      _ ≤ #Hfin := Finset.card_le_card hunion
      _ = 5 ^ (n - 1) := hHfin
  have hle_H2 : #(A₀ + A₂) + #A₂ ≤ 5 ^ (n - 1) := by
    classical
    let Hfin : Finset (Fin n → ZMod 5) := Finset.univ.filter fun h ↦ h ∈ H
    have hunion : (A₀ + A₂) ∪ A₂ ⊆ Hfin := by
      intro x hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hx with hx02 | hx2
      · exact hsubH2 hx02
      · exact cosetFiber_subset_subgroup A H e 2 hx2
    have hHfin : #Hfin = 5 ^ (n - 1) := by
      calc #Hfin = Fintype.card H := (Fintype.card_subtype _).symm
        _ = Nat.card H := (Nat.card_eq_fintype_card (α := H)).symm
        _ = 5 ^ (n - 1) := hcardH
    calc #(A₀ + A₂) + #A₂ = #((A₀ + A₂) ∪ A₂) := (Finset.card_union_of_disjoint hdisj2).symm
      _ ≤ #Hfin := Finset.card_le_card hunion
      _ = 5 ^ (n - 1) := hHfin
  have hk1 : #A₀ + #A₁ ≤ #(A₀ + A₁) + #(A₀ + A₁).addStabilizer :=
    Finset.card_add_card_le_card_add_add_card_stabilizer h0_ne h1_ne
  have hk2 : #A₀ + #A₂ ≤ #(A₀ + A₂) + #(A₀ + A₂).addStabilizer :=
    Finset.card_add_card_le_card_add_add_card_stabilizer h0_ne h2_ne
  have hF1_le : #(A₀ + A₁).addStabilizer ≤ 5 ^ (n - 2) :=
    card_stabilizer_le_five_pow_sub_two hn hH (h0_ne.add h1_ne) h1_ne hsubH1
      (cosetFiber_subset_subgroup A H e 1) hdisj1
  have hF2_le : #(A₀ + A₂).addStabilizer ≤ 5 ^ (n - 2) :=
    card_stabilizer_le_five_pow_sub_two hn hH (h0_ne.add h2_ne) h2_ne hsubH2
      (cosetFiber_subset_subgroup A H e 2) hdisj2
  have hpow : 5 ^ (n - 1) = 5 * 5 ^ (n - 2) := by
    have : n - 1 = (n - 2) + 1 := by omega
    rw [this, pow_succ']
  omega

/-- **Proposition 1** of `arXiv:2301.06750`:
Let `n ≥ 1` and suppose `A ⊆ Fin n → ZMod 5` is sum-free with `2 * #A > 3 * 5 ^ (n - 1)`. Then `A`
cannot have nonempty intersections with exactly three cosets of a maximal proper subgroup `H`. -/
theorem not_card_three_cosets_of_isSumFree {n : ℕ} (hn : 1 ≤ n)
    {A : Finset (Fin n → ZMod 5)} (hA : Set.IsSumFree (A : Set (Fin n → ZMod 5)))
    (hcard : 3 * 5 ^ (n - 1) < 2 * #A)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : IsCoatom H)
    {e : Fin n → ZMod 5} (he : e ∉ H) :
    #(Finset.univ.filter fun i : ZMod 5 ↦ (cosetFiber A H e i).Nonempty) ≠ 3 := by
  intro hthree
  by_cases hn1 : n = 1
  · subst hn1
    have hle5 : 2 * #A ≤ Fintype.card (Fin 1 → ZMod 5) :=
      Finset.two_mul_card_le_card_of_isSumFree hA
    have hV5 : Fintype.card (Fin 1 → ZMod 5) = 5 := by simp [ZMod.card]
    rw [hV5] at hle5
    have hA2 : #A = 2 := by simp at hcard; omega
    have htot := sum_card_cosetFiber (le_refl 1) A hH he
    rw [hA2] at htot
    let S := Finset.univ.filter fun i : ZMod 5 ↦ (cosetFiber A H e i).Nonempty
    change #S = 3 at hthree
    have hS_le : #S ≤ ∑ i : ZMod 5, #(cosetFiber A H e i) := by
      calc #S = ∑ _ ∈ S, 1 := by simp
        _ ≤ ∑ i ∈ S, #(cosetFiber A H e i) :=
          Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2.card_pos
        _ ≤ ∑ i : ZMod 5, #(cosetFiber A H e i) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    omega
  · have hn2 : 2 ≤ n := by omega
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hscale : ∀ (c : (ZMod 5)ˣ),
        c.1 • e ∉ H ∧
          #(Finset.univ.filter fun i : ZMod 5 ↦ (cosetFiber A H (c.1 • e) i).Nonempty) = 3 := by
      intro c
      refine ⟨?_, ?_⟩
      · intro hcH
        apply he
        have : e = c⁻¹.1 • (c.1 • e) := by
          rw [← mul_smul]
          have h1 : c⁻¹.1 * c.1 = 1 := c.inv_mul
          rw [h1, one_smul]
        rw [this]
        exact (AddSubgroup.toZModSubmodule 5 H).smul_mem c⁻¹.1 hcH
      · rw [← hthree]
        refine Finset.card_bij (fun i _ ↦ c.1 * i) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [← cosetFiber_smul_unit]
          exact hi.2
        · intro i₁ _ i₂ _ hmul
          exact mul_left_cancel₀ c.ne_zero hmul
        · intro j hj
          refine ⟨c⁻¹.1 * j, ?_, ?_⟩
          · rw [Finset.mem_filter] at hj ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [cosetFiber_smul_unit, ← mul_assoc, c.mul_inv, one_mul]
            exact hj.2
          · rw [← mul_assoc, c.mul_inv, one_mul]
    have hnorm : ∃ c : (ZMod 5)ˣ,
        let e' := c.1 • e
        ((cosetFiber A H e' 2 = ∅ ∧ cosetFiber A H e' 3 = ∅ ∧
            (cosetFiber A H e' 0).Nonempty ∧ (cosetFiber A H e' 1).Nonempty ∧
            (cosetFiber A H e' 4).Nonempty) ∨
         (cosetFiber A H e' 0 = ∅ ∧ cosetFiber A H e' 4 = ∅ ∧
            (cosetFiber A H e' 1).Nonempty ∧ (cosetFiber A H e' 2).Nonempty ∧
            (cosetFiber A H e' 3).Nonempty) ∨
         (cosetFiber A H e' 3 = ∅ ∧ cosetFiber A H e' 4 = ∅ ∧
            (cosetFiber A H e' 0).Nonempty ∧ (cosetFiber A H e' 1).Nonempty ∧
            (cosetFiber A H e' 2).Nonempty)) := by
      let b : ZMod 5 → Bool := fun i ↦ decide (cosetFiber A H e i).Nonempty
      have hcnt : (if b 0 then 1 else 0) + (if b 1 then 1 else 0) + (if b 2 then 1 else 0) +
          (if b 3 then 1 else 0) + (if b 4 then 1 else 0) = 3 := by
        have hsum5 : #(Finset.univ.filter fun i : ZMod 5 ↦ (cosetFiber A H e i).Nonempty) =
            ∑ i : ZMod 5, if b i then 1 else 0 := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [b]
        rw [hthree] at hsum5
        have huniv5 : ∑ i : ZMod 5, (if b i then 1 else 0) =
            (if b 0 then 1 else 0) + (if b 1 then 1 else 0) + (if b 2 then 1 else 0) +
              (if b 3 then 1 else 0) + (if b 4 then 1 else 0) := by
          change ∑ i : Fin 5, (if b i then 1 else 0) = _
          rw [Fin.sum_univ_five]
          rfl
        omega
      have hiff : ∀ i : ZMod 5, b i = true ↔ (cosetFiber A H e i).Nonempty :=
        fun i ↦ decide_eq_true_iff
      have hiff_false : ∀ i : ZMod 5, b i = false ↔ cosetFiber A H e i = ∅ :=
        fun i ↦ by simp [b, Finset.not_nonempty_iff_eq_empty]
      let u1 : (ZMod 5)ˣ := Units.mk0 1 (by decide)
      let u2 : (ZMod 5)ˣ := Units.mk0 2 (by decide)
      let u3 : (ZMod 5)ˣ := Units.mk0 3 (by decide)
      let u4 : (ZMod 5)ˣ := Units.mk0 4 (by decide)
      cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2 <;>
        cases hb3 : b 3 <;> cases hb4 : b 4 <;>
        simp only [hb0, hb1, hb2, hb3, hb4, Bool.false_eq_true, ↓reduceIte] at hcnt <;>
        try omega
      · -- 1. false, false, true, true, true -> {2, 3, 4} -> u4, Case (ii)
        refine ⟨u4, Or.inr (Or.inl ?_)⟩
        rw [cosetFiber_smul_unit, cosetFiber_smul_unit, cosetFiber_smul_unit,
          cosetFiber_smul_unit, cosetFiber_smul_unit]
        simp only [u4, Units.val_mk0]
        exact ⟨(hiff_false 0).mp hb0, (hiff_false 1).mp hb1,
          (hiff 4).mp hb4, (hiff 3).mp hb3, (hiff 2).mp hb2⟩
      · -- 2. false, true, false, true, true -> {1, 3, 4} -> u3, Case (ii)
        refine ⟨u3, Or.inr (Or.inl ?_)⟩
        rw [cosetFiber_smul_unit, cosetFiber_smul_unit, cosetFiber_smul_unit,
          cosetFiber_smul_unit, cosetFiber_smul_unit]
        simp only [u3, Units.val_mk0]
        exact ⟨(hiff_false 0).mp hb0, (hiff_false 2).mp hb2,
          (hiff 3).mp hb3, (hiff 1).mp hb1, (hiff 4).mp hb4⟩
      · -- 3. false, true, true, false, true -> {1, 2, 4} -> u2, Case (ii)
        refine ⟨u2, Or.inr (Or.inl ?_)⟩
        rw [cosetFiber_smul_unit, cosetFiber_smul_unit, cosetFiber_smul_unit,
          cosetFiber_smul_unit, cosetFiber_smul_unit]
        simp only [u2, Units.val_mk0]
        exact ⟨(hiff_false 0).mp hb0, (hiff_false 3).mp hb3,
          (hiff 2).mp hb2, (hiff 4).mp hb4, (hiff 1).mp hb1⟩
      · -- 4. false, true, true, true, false -> {1, 2, 3} -> u1, Case (ii)
        refine ⟨u1, Or.inr (Or.inl ?_)⟩
        simp only [u1, Units.val_mk0, one_smul]
        exact ⟨(hiff_false 0).mp hb0, (hiff_false 4).mp hb4,
          (hiff 1).mp hb1, (hiff 2).mp hb2, (hiff 3).mp hb3⟩
      · -- 5. true, false, false, true, true -> {0, 3, 4} -> u4, Case (iii)
        refine ⟨u4, Or.inr (Or.inr ?_)⟩
        rw [cosetFiber_smul_unit, cosetFiber_smul_unit, cosetFiber_smul_unit,
          cosetFiber_smul_unit, cosetFiber_smul_unit]
        simp only [u4, Units.val_mk0]
        exact ⟨(hiff_false 2).mp hb2, (hiff_false 1).mp hb1,
          (hiff 0).mp hb0, (hiff 4).mp hb4, (hiff 3).mp hb3⟩
      · -- 6. true, false, true, false, true -> {0, 2, 4} -> u2, Case (iii)
        refine ⟨u2, Or.inr (Or.inr ?_)⟩
        rw [cosetFiber_smul_unit, cosetFiber_smul_unit, cosetFiber_smul_unit,
          cosetFiber_smul_unit, cosetFiber_smul_unit]
        simp only [u2, Units.val_mk0]
        exact ⟨(hiff_false 1).mp hb1, (hiff_false 3).mp hb3,
          (hiff 0).mp hb0, (hiff 2).mp hb2, (hiff 4).mp hb4⟩
      · -- 7. true, false, true, true, false -> {0, 2, 3} -> u2, Case (i)
        refine ⟨u2, Or.inl ?_⟩
        rw [cosetFiber_smul_unit, cosetFiber_smul_unit, cosetFiber_smul_unit,
          cosetFiber_smul_unit, cosetFiber_smul_unit]
        simp only [u2, Units.val_mk0]
        exact ⟨(hiff_false 4).mp hb4, (hiff_false 1).mp hb1,
          (hiff 0).mp hb0, (hiff 2).mp hb2, (hiff 3).mp hb3⟩
      · -- 8. true, true, false, false, true -> {0, 1, 4} -> u1, Case (i)
        refine ⟨u1, Or.inl ?_⟩
        simp only [u1, Units.val_mk0, one_smul]
        exact ⟨(hiff_false 2).mp hb2, (hiff_false 3).mp hb3,
          (hiff 0).mp hb0, (hiff 1).mp hb1, (hiff 4).mp hb4⟩
      · -- 9. true, true, false, true, false -> {0, 1, 3} -> u3, Case (iii)
        refine ⟨u3, Or.inr (Or.inr ?_)⟩
        rw [cosetFiber_smul_unit, cosetFiber_smul_unit, cosetFiber_smul_unit,
          cosetFiber_smul_unit, cosetFiber_smul_unit]
        simp only [u3, Units.val_mk0]
        exact ⟨(hiff_false 4).mp hb4, (hiff_false 2).mp hb2,
          (hiff 0).mp hb0, (hiff 3).mp hb3, (hiff 1).mp hb1⟩
      · -- 10. true, true, true, false, false -> {0, 1, 2} -> u1, Case (iii)
        refine ⟨u1, Or.inr (Or.inr ?_)⟩
        simp only [u1, Units.val_mk0, one_smul]
        exact ⟨(hiff_false 3).mp hb3, (hiff_false 4).mp hb4,
          (hiff 0).mp hb0, (hiff 1).mp hb1, (hiff 2).mp hb2⟩
    obtain ⟨c, hcases⟩ := hnorm
    have he'_not_H : c.1 • e ∉ H := (hscale c).1
    rcases hcases with ⟨h2, h3, h0_ne, h1_ne, h4_ne⟩ |
        ⟨h0, h4, h1_ne, h2_ne, h3_ne⟩ | ⟨h3, h4, h0_ne, h1_ne, h2_ne⟩
    · exact not_three_cosets_case_i hn2 hA hcard hH he'_not_H h2 h3 h0_ne h1_ne h4_ne
    · exact not_three_cosets_case_ii hn2 hA hcard hH he'_not_H h0 h4 h1_ne h2_ne h3_ne
    · exact not_three_cosets_case_iii hn2 hA hcard hH he'_not_H h3 h4 h0_ne h1_ne h2_ne

private lemma exists_not_mem_of_isCoatom {n : ℕ} {H : AddSubgroup (Fin n → ZMod 5)}
    (hH : IsCoatom H) : ∃ e : Fin n → ZMod 5, e ∉ H := by
  by_contra hall
  push Not at hall
  exact hH.1 (eq_top_iff.mpr fun x _ ↦ hall x)

private lemma mk'_smul_injective {n : ℕ} (hn : 1 ≤ n) {H : AddSubgroup (Fin n → ZMod 5)}
    (hH : IsCoatom H) {e : Fin n → ZMod 5} (he : e ∉ H) :
    Function.Injective (fun i : ZMod 5 ↦ QuotientAddGroup.mk' H (i • e)) := by
  intro i j hij
  have hdiff : -(i • e) + j • e ∈ H := QuotientAddGroup.eq.mp hij
  have hu := (existsUnique_coset_decomp hn hH he (j • e)).unique
    ⟨hdiff, show (i, -(i • e) + j • e).1 • e + (i, -(i • e) + j • e).2 = j • e by
      dsimp only; abel⟩
    ⟨H.zero_mem, show (j, (0 : Fin n → ZMod 5)).1 • e + (j, 0).2 = j • e by simp⟩
  exact congrArg Prod.fst hu

private lemma card_filter_mk'_eq_card_cosetFiber {n : ℕ} (A : Finset (Fin n → ZMod 5))
    {H : AddSubgroup (Fin n → ZMod 5)} (e : Fin n → ZMod 5) (i : ZMod 5)
    [DecidableEq ((Fin n → ZMod 5) ⧸ H)] :
    #(A.filter fun a ↦ QuotientAddGroup.mk' H a = QuotientAddGroup.mk' H (i • e)) =
      #(cosetFiber A H e i) := by
  have hset : (A.filter fun a ↦ QuotientAddGroup.mk' H a = QuotientAddGroup.mk' H (i • e)) =
      (cosetFiber A H e i).image (fun h ↦ i • e + h) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_image, mem_cosetFiber_iff]
    constructor
    · rintro ⟨haA, hmk⟩
      have hdiff : -(i • e) + a ∈ H := QuotientAddGroup.eq.mp hmk.symm
      exact ⟨-(i • e) + a, ⟨hdiff, by rwa [add_neg_cancel_left]⟩, add_neg_cancel_left (i • e) a⟩
    · rintro ⟨h, ⟨hhH, hmem⟩, rfl⟩
      refine ⟨hmem, ?_⟩
      have h0 : QuotientAddGroup.mk' H h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr hhH
      rw [map_add, h0, add_zero]
  rw [hset, Finset.card_image_of_injective _ (add_right_injective (i • e))]

private lemma card_image_mk'_eq_card_nonempty_cosetFiber {n : ℕ} (hn : 1 ≤ n)
    (A : Finset (Fin n → ZMod 5)) {H : AddSubgroup (Fin n → ZMod 5)} (hH : IsCoatom H)
    {e : Fin n → ZMod 5} (he : e ∉ H) [DecidableEq ((Fin n → ZMod 5) ⧸ H)] :
    #(A.image (QuotientAddGroup.mk' H)) =
      #(Finset.univ.filter fun i : ZMod 5 ↦ (cosetFiber A H e i).Nonempty) := by
  symm
  refine Finset.card_bij (fun i _ ↦ QuotientAddGroup.mk' H (i • e)) ?_ ?_ ?_
  · intro i hi
    obtain ⟨h, hh⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨hhH, haA⟩ := mem_cosetFiber_iff.mp hh
    refine Finset.mem_image.mpr ⟨i • e + h, haA, ?_⟩
    have h0 : QuotientAddGroup.mk' H h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr hhH
    rw [map_add, h0, add_zero]
  · intro i _ j _ hij
    exact mk'_smul_injective hn hH he hij
  · intro q hq
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨⟨i, h⟩, ⟨hhH, rfl⟩, -⟩ := existsUnique_coset_decomp hn hH he a
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h, mem_cosetFiber_iff.mpr ⟨hhH, haA⟩⟩⟩,
      ?_⟩
    have h0 : QuotientAddGroup.mk' H h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr hhH
    rw [map_add, h0, add_zero]

/-- Coordinate-free quotient form of **Proposition 1** of `arXiv:2301.06750`:
Let `n ≥ 1` and suppose `A ⊆ Fin n → ZMod 5` is sum-free with `2 * #A > 3 * 5 ^ (n - 1)`. Then for
any maximal proper subgroup `H < Fin n → ZMod 5`, the image of `A` in `(Fin n → ZMod 5) ⧸ H` does
not have cardinality `3`. -/
theorem not_card_image_quotient_eq_three {n : ℕ} (hn : 1 ≤ n)
    {A : Finset (Fin n → ZMod 5)} (hA : Set.IsSumFree (A : Set (Fin n → ZMod 5)))
    (hcard : 3 * 5 ^ (n - 1) < 2 * #A)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : IsCoatom H)
    [DecidableEq ((Fin n → ZMod 5) ⧸ H)] :
    #(A.image (QuotientAddGroup.mk' H)) ≠ 3 := by
  obtain ⟨e, he⟩ := exists_not_mem_of_isCoatom hH
  rw [card_image_mk'_eq_card_nonempty_cosetFiber hn A hH he]
  exact not_card_three_cosets_of_isSumFree hn hA hcard hH he

end ThreeCosets

/-! ### 4. Heavy-coset bound (`Proposition \ref{p:2}`) -/

section HeavyCoset

/-- **Proposition 2** of `arXiv:2301.06750`:
Let `n ≥ 1` and suppose `A ⊆ Fin n → ZMod 5` is sum-free and `H < Fin n → ZMod 5` is a maximal
proper subgroup. If some `H`-coset contains more than half of its elements in `A`, then `A` has
nonempty intersections with at most three `H`-cosets. -/
theorem card_nonempty_cosets_le_three_of_exists_gt_half {n : ℕ} (hn : 1 ≤ n)
    {A : Finset (Fin n → ZMod 5)} (hA : Set.IsSumFree (A : Set (Fin n → ZMod 5)))
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : IsCoatom H)
    (e : Fin n → ZMod 5)
    (hheavy : ∃ i : ZMod 5, 5 ^ (n - 1) < 2 * #(cosetFiber A H e i)) :
    #(Finset.univ.filter fun i : ZMod 5 ↦ (cosetFiber A H e i).Nonempty) ≤ 3 := by
  classical
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcardH : Nat.card H = 5 ^ (n - 1) := (isCoatom_iff_natCard_eq_five_pow hn H).mp hH
  let Hfin : Finset (Fin n → ZMod 5) := Finset.univ.filter fun h ↦ h ∈ H
  have hHfin_card : #Hfin = 5 ^ (n - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcardH
    exact hcardH
  have hpigeon_self : ∀ {X : Finset (Fin n → ZMod 5)},
      (∀ x ∈ X, x ∈ H) → 5 ^ (n - 1) < 2 * #X → X + X = Hfin := by
    intro X hXH hXgt
    let _ : Fintype H := Fintype.ofFinite H
    let X' : Finset H := X.subtype fun x ↦ x ∈ H
    have hX'_card : #X' = #X := (Finset.card_subtype _ _).trans
      (by congr 1; exact Finset.filter_true_of_mem hXH)
    have huniv : X' + X' = Finset.univ := by
      apply Finset.add_eq_univ_of_card_add_card_gt
      rw [hX'_card, ← Nat.card_eq_fintype_card, hcardH]
      omega
    ext z
    simp only [Finset.mem_add, Hfin, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact H.add_mem (hXH x hx) (hXH y hy)
    · intro hzH
      have hmem : (⟨z, hzH⟩ : H) ∈ X' + X' := huniv ▸ Finset.mem_univ _
      obtain ⟨⟨x, hxH⟩, hx', ⟨y, hyH⟩, hy', hxy⟩ := Finset.mem_add.mp hmem
      rw [Finset.mem_subtype] at hx' hy'
      exact ⟨x, hx', y, hy', congrArg Subtype.val hxy⟩
  obtain ⟨i, hi_gt⟩ := hheavy
  have hi_ne0 : i ≠ 0 := by
    intro hi0
    subst hi0
    have h2A0 : cosetFiber A H e 0 + cosetFiber A H e 0 = Hfin :=
      hpigeon_self (fun h hh ↦ cosetFiber_subset_subgroup A H e 0 hh) hi_gt
    have hdisj := disjoint_add_cosetFiber_of_isSumFree hA H e 0 0
    rw [zero_add, h2A0] at hdisj
    obtain ⟨h₀, hh₀⟩ := Finset.card_pos.mp (by omega : 0 < #(cosetFiber A H e 0))
    have hh₀H : h₀ ∈ Hfin := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, cosetFiber_subset_subgroup A H e 0 hh₀⟩
    exact Finset.disjoint_left.mp hdisj hh₀H hh₀
  let c : (ZMod 5)ˣ := Units.mk0 i hi_ne0
  let e' : Fin n → ZMod 5 := c.1 • e
  have h1_eq : cosetFiber A H e' 1 = cosetFiber A H e i := by
    have hc : c.1 = i := rfl
    change cosetFiber A H (c.1 • e) 1 = cosetFiber A H e i
    rw [cosetFiber_smul_unit, mul_one, hc]
  have h2A₁ : cosetFiber A H e' 1 + cosetFiber A H e' 1 = Hfin :=
    hpigeon_self (fun h hh ↦ cosetFiber_subset_subgroup A H e' 1 hh) (h1_eq ▸ hi_gt)
  have hA₂_empty : cosetFiber A H e' 2 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro h₂ hh₂
    have hdisj := disjoint_add_cosetFiber_of_isSumFree hA H e' 1 1
    have h11 : (1 : ZMod 5) + 1 = 2 := by decide
    rw [h11, h2A₁] at hdisj
    have hh₂H : h₂ ∈ Hfin := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, cosetFiber_subset_subgroup A H e' 2 hh₂⟩
    exact Finset.disjoint_left.mp hdisj hh₂H hh₂
  have hA₀_empty : cosetFiber A H e' 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro h₀ hh₀
    have hdisj := disjoint_add_cosetFiber_of_isSumFree hA H e' 1 0
    rw [add_zero] at hdisj
    let A₁ := cosetFiber A H e' 1
    let T := A₁.image fun h ↦ h + h₀
    have hT_sub : T ⊆ Hfin := by
      intro x hx
      obtain ⟨h₁, hh₁, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        H.add_mem (cosetFiber_subset_subgroup A H e' 1 hh₁)
          (cosetFiber_subset_subgroup A H e' 0 hh₀)⟩
    have hA₁_sub : A₁ ⊆ Hfin := fun h hh ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, cosetFiber_subset_subgroup A H e' 1 hh⟩
    have hT_card : #T = #A₁ := Finset.card_image_of_injective _ (add_left_injective h₀)
    have hdisj_TA₁ : Disjoint T A₁ := by
      rw [Finset.disjoint_left]
      intro x hxT hxA₁
      obtain ⟨h₁, hh₁, rfl⟩ := Finset.mem_image.mp hxT
      exact Finset.disjoint_left.mp hdisj (Finset.add_mem_add hh₁ hh₀) hxA₁
    have hle := Finset.card_le_card (Finset.union_subset hT_sub hA₁_sub)
    rw [Finset.card_union_of_disjoint hdisj_TA₁, hT_card, hHfin_card] at hle
    have hA₁_gt : 5 ^ (n - 1) < 2 * #A₁ := by simpa only [A₁, h1_eq] using hi_gt
    omega
  have hcard_bij : #(Finset.univ.filter fun j : ZMod 5 ↦ (cosetFiber A H e j).Nonempty) =
      #(Finset.univ.filter fun j : ZMod 5 ↦ (cosetFiber A H e' j).Nonempty) := by
    refine Finset.card_bij (fun j _ ↦ c⁻¹.1 * j) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [e', cosetFiber_smul_unit, ← mul_assoc, c.mul_inv, one_mul]
      exact hj.2
    · intro j₁ _ j₂ _ hmul
      exact mul_left_cancel₀ c⁻¹.ne_zero hmul
    · intro j hj
      refine ⟨c.1 * j, ?_, ?_⟩
      · rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hmem := hj.2
        simp only [e', cosetFiber_smul_unit] at hmem
        exact hmem
      · rw [← mul_assoc, c.inv_mul, one_mul]
  rw [hcard_bij]
  have hsub3 : (Finset.univ.filter fun j : ZMod 5 ↦ (cosetFiber A H e' j).Nonempty) ⊆
      ({1, 3, 4} : Finset (ZMod 5)) := by
    intro j hj
    have hj_ne := (Finset.mem_filter.mp hj).2
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
      rcases j with ⟨_ | _ | _ | _ | _ | k, hk⟩
      · left; rfl
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; left; rfl
      · right; right; right; right; rfl
      · change k + 5 < 5 at hk; omega
    rcases hj_cases with rfl | rfl | rfl | rfl | rfl
    · rw [hA₀_empty] at hj_ne
      exact absurd hj_ne Finset.not_nonempty_empty
    · decide
    · rw [hA₂_empty] at hj_ne
      exact absurd hj_ne Finset.not_nonempty_empty
    · decide
    · decide
  have hcard3 : #({1, 3, 4} : Finset (ZMod 5)) = 3 := by decide
  calc #(Finset.univ.filter fun j : ZMod 5 ↦ (cosetFiber A H e' j).Nonempty)
      ≤ #({1, 3, 4} : Finset (ZMod 5)) := Finset.card_le_card hsub3
    _ = 3 := hcard3

/-- Coordinate-free quotient form of **Proposition 2** of `arXiv:2301.06750`:
Let `n ≥ 1` and suppose `A ⊆ Fin n → ZMod 5` is sum-free and `H < Fin n → ZMod 5` is a maximal
proper subgroup. If some coset in `(Fin n → ZMod 5) ⧸ H` contains more than half of its elements in
`A`, then the image of `A` in `(Fin n → ZMod 5) ⧸ H` has cardinality at most `3`. -/
theorem card_image_quotient_le_three_of_exists_gt_half {n : ℕ} (hn : 1 ≤ n)
    {A : Finset (Fin n → ZMod 5)} (hA : Set.IsSumFree (A : Set (Fin n → ZMod 5)))
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : IsCoatom H)
    [DecidableEq ((Fin n → ZMod 5) ⧸ H)]
    (hheavy : ∃ q : (Fin n → ZMod 5) ⧸ H,
      5 ^ (n - 1) < 2 * #(A.filter fun a ↦ QuotientAddGroup.mk' H a = q)) :
    #(A.image (QuotientAddGroup.mk' H)) ≤ 3 := by
  obtain ⟨e, he⟩ := exists_not_mem_of_isCoatom hH
  rw [card_image_mk'_eq_card_nonempty_cosetFiber hn A hH he]
  refine card_nonempty_cosets_le_three_of_exists_gt_half hn hA hH e ?_
  obtain ⟨q, hq⟩ := hheavy
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H q
  obtain ⟨⟨i, h⟩, ⟨hhH, rfl⟩, -⟩ := existsUnique_coset_decomp hn hH he x
  have hmk : QuotientAddGroup.mk' H (i • e + h) = QuotientAddGroup.mk' H (i • e) := by
    have h0 : QuotientAddGroup.mk' H h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr hhH
    rw [map_add, h0, add_zero]
  rw [hmk, card_filter_mk'_eq_card_cosetFiber A e i] at hq
  exact ⟨i, hq⟩

end HeavyCoset

end Papers.arxiv_2301_06750
