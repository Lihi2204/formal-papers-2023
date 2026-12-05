module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han, "A
   Gr\"{o}bner Basis Approach to Combinatorial Nullstellensatz", arXiv:2304.07701,
   https://arxiv.org/abs/2304.07701. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Papers.arxiv_2304_07701.PuncturedNullstellensatz

import PaperLib.Algebra.MvPolynomial.Taylor
import Mathlib.Algebra.MvPolynomial.Variables
import Papers.arxiv_2304_07701.ExponentCounting

/-!
# Sauermann–Wigderson Generalized Nullstellensatz (`arXiv:2304.07701`, Section 5.4)

This module formalizes the commutative-ring multiset generalization of the Sauermann–Wigderson
high-multiplicity punctured Nullstellensatz (`Theorem 5.4`, equations `(5.15)–(5.18)`), its ideal
decompositions, non-membership criterion, and sharp minimum-degree formula (`Corollary 5.2`), and
the `Remark 5.4` specializations (including `[33, Theorem 1.5]`'s `2(t - 1) + n` hypercube bound)
from Section 5.4 of Yang Xu, Haibin Kan, and Guangyue Han, *A Gröbner Basis Approach to
Combinatorial Nullstellensatz*, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_07701.sauermannWigdersonIndex`,
  `Papers.arxiv_2304_07701.finite_sauermannWigdersonIndex`,
  `Papers.arxiv_2304_07701.sauermannWigdersonBasis`,
  `Papers.arxiv_2304_07701.sauermannWigdersonIdeal`: core carriers (`(5.15)–(5.18)`).
* `Papers.arxiv_2304_07701.isDomMonic_sauermannWigdersonBasis`,
  `Papers.arxiv_2304_07701.domLeadingExp_sauermannWigdersonBasis_of_sum_eq`,
  `Papers.arxiv_2304_07701.domLeadingExp_sauermannWigdersonBasis_of_sum_eq_sub_one`,
  `Papers.arxiv_2304_07701.sauermannWigdersonBasis_mem_sauermannWigdersonIdeal`,
  `Papers.arxiv_2304_07701.range_sauermannWigdersonBasis_subset`: `Theorem 5.4 (1)`.
* `Papers.arxiv_2304_07701.isDomGrobnerBasis_sauermannWigdersonBasis`,
  `Papers.arxiv_2304_07701.exists_linearCombination_sauermannWigderson`,
  `Papers.arxiv_2304_07701.conditionD_of_isDomGrobnerBasis_sauermannWigderson`:
  `Theorem 5.4 (2)–(3)`.
* `Papers.arxiv_2304_07701.sauermannWigdersonIdeal_eq_inf`,
  `Papers.arxiv_2304_07701.sauermannWigdersonIdeal_eq_sup_mul`,
  `Papers.arxiv_2304_07701.sauermannWigdersonIdeal_eq_sup_mul_sdiff`,
  `Papers.arxiv_2304_07701.not_mem_powerProductIdeal_iff_exists_taylor_coeff_ne_zero`,
  `Papers.arxiv_2304_07701.sauermannWigdersonBasis_mem_sdiff`,
  `Papers.arxiv_2304_07701.orderDeg_sauermannWigderson_sdiff_ge`,
  `Papers.arxiv_2304_07701.isLeast_totalDegree_sauermannWigderson_sdiff`,
  `Papers.arxiv_2304_07701.sInf_totalDegree_sauermannWigderson_sdiff`: `Corollary 5.2 (1)–(4)`.
* `Papers.arxiv_2304_07701.sauermannWigdersonIdeal_eq_powerProductIdeal_of_empty`,
  `Papers.arxiv_2304_07701.isLeast_totalDegree_sauermannWigderson_hypercube`: `Remark 5.4`.

## Source correspondence

Corresponds to Section 5.4 (equations `(5.15)–(5.18)`, Theorem 5.4, Corollary 5.2, and Remark 5.4,
lines 796–894) of `main.tex` (`arXiv:2304.07701`).

## Formalization Notes

* Section 2 (`main.tex` line 141) does not explicitly assume `1_R ≠ 0_R`, allowing the zero
  commutative ring `ZMod 1` (`1_R = 0_R`). Over `ZMod 1`, `IsDomMonic` is uninhabited because
  every polynomial has empty support (`thm54_zmod_one_counterexample`), and
  `sauermannWigdersonIdeal S E ψ t = powerProductIdeal g t = ⊤` so `Q \ ℐ_t(g)` is empty
  (`cor52_part4_zmod_one_counterexample`). Accordingly, `isDomMonic_sauermannWigdersonBasis`,
  `domLeadingExp_sauermannWigdersonBasis_of_sum_eq`,
  `domLeadingExp_sauermannWigdersonBasis_of_sum_eq_sub_one`,
  `totalDegree_sauermannWigdersonBasis_of_sum_eq_sub_one`,
  `isDomGrobnerBasis_sauermannWigdersonBasis`, and the Corollary 5.2 (4) results
  (`sauermannWigdersonBasis_mem_sdiff`, `isLeast_totalDegree_sauermannWigderson_sdiff`,
  `sInf_totalDegree_sauermannWigderson_sdiff`) include `[Nontrivial R]` (see
  `README.md#formalization-notes`, items
  3–4).
* Condition `(ii)` of `sauermannWigdersonIdeal` states `(∑ i, β i / ψ i (a i) : ℤ) ≤ (t : ℤ) - 2`
  over `ℤ` so `t = 1` gives `(t : ℤ) - 2 = -1` vacuously rather than truncating `1 - 2` to `0`.
-/

public section

namespace Papers.arxiv_2304_07701

open MvPolynomial Set
open scoped Pointwise nonZeroDivisors

/-! ### Core definitions: index set `Λ`, generator family `φ`, and ideal `Q` (`(5.15)–(5.18)`) -/

section IndexSet

private lemma sum_finsupp_single {n : ℕ} (k : Fin n) (m : ℕ) :
    (∑ i : Fin n, (Finsupp.single k m : Fin n →₀ ℕ) i) = m := by
  rw [Finset.sum_eq_single k (fun i _ hik ↦ Finsupp.single_eq_of_ne hik)
    (fun h ↦ absurd (Finset.mem_univ k) h), Finsupp.single_eq_same]

/-- Two-layer weak-composition index set `{α : Fin n →₀ ℕ | ∑ i, α i = t - 1 ∨ ∑ i, α i = t}`. -/
def sauermannWigdersonIndex (n t : ℕ) : Set (Fin n →₀ ℕ) :=
  {α | (∑ i, α i) = t - 1 ∨ (∑ i, α i) = t}

/-- Definitional unfolding of `sauermannWigdersonIndex`. -/
theorem sauermannWigdersonIndex_def (n t : ℕ) :
    sauermannWigdersonIndex n t = {α | (∑ i, α i) = t - 1 ∨ (∑ i, α i) = t} := by
  rw [sauermannWigdersonIndex]

/-- Membership characterization for `sauermannWigdersonIndex`. -/
@[simp, grind =]
theorem mem_sauermannWigdersonIndex_iff {n t : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ sauermannWigdersonIndex n t ↔ (∑ i, α i) = t - 1 ∨ (∑ i, α i) = t := Iff.rfl

/-- Finiteness of `sauermannWigdersonIndex n t`. -/
theorem finite_sauermannWigdersonIndex (n t : ℕ) : (sauermannWigdersonIndex n t).Finite :=
  Set.Finite.union (finite_setOf_sum_eq n (t - 1)) (finite_setOf_sum_eq n t)

/-- Nonemptiness of `sauermannWigdersonIndex n t` when `n ≠ 0`. -/
theorem nonempty_sauermannWigdersonIndex (n t : ℕ) [NeZero n] :
    (sauermannWigdersonIndex n t).Nonempty :=
  ⟨Finsupp.single 0 t, mem_sauermannWigdersonIndex_iff.mpr (Or.inr (sum_finsupp_single 0 t))⟩

end IndexSet

section CoreDefs

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The Sauermann–Wigderson polynomial family `φ(α)` on `sauermannWigdersonIndex n t`, equal to
`∏ i, g i ^ α i` if `∑ i, α i = t` and `(∏ i, g i ^ α i) * ∏ i, monicQuot (g i) (h i)` otherwise,
where `g k = ∏ u ∈ S k, (X k - C u) ^ ψ k u` and `h k = ∏ u ∈ E k, (X k - C u) ^ ψ k u`. -/
noncomputable def sauermannWigdersonBasis (S E : Fin n → Finset R) (ψ : Fin n → R → ℕ) (t : ℕ)
    (α : ↥(sauermannWigdersonIndex n t)) : MvPolynomial (Fin n) R :=
  let g : Fin n → MvPolynomial (Fin n) R := fun k ↦ ∏ u ∈ S k, (X k - C u) ^ ψ k u
  let h : Fin n → MvPolynomial (Fin n) R := fun k ↦ ∏ u ∈ E k, (X k - C u) ^ ψ k u
  if (∑ i, α.1 i) = t then ∏ i, g i ^ α.1 i else (∏ i, g i ^ α.1 i) * ∏ i, monicQuot (g i) (h i)

/-- Unapplied definitional unfolding of `sauermannWigdersonBasis`. -/
theorem sauermannWigdersonBasis_def (S E : Fin n → Finset R) (ψ : Fin n → R → ℕ) (t : ℕ) :
    sauermannWigdersonBasis S E ψ t = fun α ↦
      let g : Fin n → MvPolynomial (Fin n) R := fun k ↦ ∏ u ∈ S k, (X k - C u) ^ ψ k u
      let h : Fin n → MvPolynomial (Fin n) R := fun k ↦ ∏ u ∈ E k, (X k - C u) ^ ψ k u
      if (∑ i, α.1 i) = t then ∏ i, g i ^ α.1 i
      else (∏ i, g i ^ α.1 i) * ∏ i, monicQuot (g i) (h i) := by
  ext α; rw [sauermannWigdersonBasis]

/-- Evaluation formula for `sauermannWigdersonBasis`. -/
theorem sauermannWigdersonBasis_apply (S E : Fin n → Finset R) (ψ : Fin n → R → ℕ) (t : ℕ)
    (α : ↥(sauermannWigdersonIndex n t)) :
    sauermannWigdersonBasis S E ψ t α =
      if (∑ i, α.1 i) = t then ∏ i, (∏ u ∈ S i, (X i - C u) ^ ψ i u) ^ α.1 i
      else (∏ i, (∏ u ∈ S i, (X i - C u) ^ ψ i u) ^ α.1 i) *
        ∏ i, monicQuot (∏ u ∈ S i, (X i - C u) ^ ψ i u) (∏ u ∈ E i, (X i - C u) ^ ψ i u) := by
  rw [sauermannWigdersonBasis]

/-- Value of `sauermannWigdersonBasis` on the top layer `∑ i, α i = t`. -/
theorem sauermannWigdersonBasis_of_sum_eq (S E : Fin n → Finset R) (ψ : Fin n → R → ℕ)
    {t : ℕ} {α : ↥(sauermannWigdersonIndex n t)} (hα : (∑ i, α.1 i) = t) :
    sauermannWigdersonBasis S E ψ t α = ∏ i, (∏ u ∈ S i, (X i - C u) ^ ψ i u) ^ α.1 i := by
  rw [sauermannWigdersonBasis_apply, ite_eq_left_iff.mpr fun h ↦ absurd hα h]

/-- Value of `sauermannWigdersonBasis` on the lower layer `∑ i, α i = t - 1` when `0 < t`. -/
theorem sauermannWigdersonBasis_of_sum_eq_sub_one (S E : Fin n → Finset R) (ψ : Fin n → R → ℕ)
    {t : ℕ} (ht : 0 < t) {α : ↥(sauermannWigdersonIndex n t)} (hα : (∑ i, α.1 i) = t - 1) :
    sauermannWigdersonBasis S E ψ t α =
      (∏ i, (∏ u ∈ S i, (X i - C u) ^ ψ i u) ^ α.1 i) *
        ∏ i, monicQuot (∏ u ∈ S i, (X i - C u) ^ ψ i u) (∏ u ∈ E i, (X i - C u) ^ ψ i u) := by
  rw [sauermannWigdersonBasis_apply, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Unconditional identity `∏ i, monicQuot (g i) (h i) = ∏ i, ∏ u ∈ S i \ E i, ...`. -/
theorem prod_monicQuot_multisetProd_eq [DecidableEq R] {S E : Fin n → Finset R}
    (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ) :
    (∏ i : Fin n, monicQuot (∏ u ∈ S i, (X i - C u : MvPolynomial (Fin n) R) ^ ψ i u)
        (∏ u ∈ E i, (X i - C u : MvPolynomial (Fin n) R) ^ ψ i u)) =
      ∏ i : Fin n, ∏ u ∈ S i \ E i, (X i - C u : MvPolynomial (Fin n) R) ^ ψ i u := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · exact Finset.prod_congr rfl fun i _ ↦ monicQuot_multisetProd (hES i) (ψ i) i

/-- Explicit set-difference formula for `sauermannWigdersonBasis` on `∑ i, α i = t - 1`. -/
theorem sauermannWigdersonBasis_of_sum_eq_sub_one_sdiff [DecidableEq R]
    {S E : Fin n → Finset R} (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ) {t : ℕ} (ht : 0 < t)
    {α : ↥(sauermannWigdersonIndex n t)} (hα : (∑ i, α.1 i) = t - 1) :
    sauermannWigdersonBasis S E ψ t α =
      (∏ i, (∏ u ∈ S i, (X i - C u) ^ ψ i u) ^ α.1 i) *
        ∏ i, ∏ u ∈ S i \ E i, (X i - C u) ^ ψ i u := by
  rw [sauermannWigdersonBasis_of_sum_eq_sub_one S E ψ ht hα, prod_monicQuot_multisetProd_eq hES ψ]

private lemma coeff_taylor_mul_eq_zero_of_div_sum_le {a : Fin n → R} {ω : Fin n → ℕ} {bound : ℤ}
    {c f : MvPolynomial (Fin n) R}
    (hf : ∀ γ : Fin n →₀ ℕ, (∑ i, γ i / ω i : ℤ) ≤ bound → (taylor a f).coeff γ = 0)
    {β : Fin n →₀ ℕ} (hβ : (∑ i, β i / ω i : ℤ) ≤ bound) :
    (taylor a (c * f)).coeff β = 0 := by
  rw [map_mul, coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  have hle : x.2 ≤ β := fun i ↦ by
    have hi := DFunLike.congr_fun hx i
    simp only [Finsupp.coe_add, Pi.add_apply] at hi; omega
  have hdiv : (∑ i, x.2 i / ω i : ℤ) ≤ bound :=
    (Finset.sum_le_sum fun i _ ↦ by exact_mod_cast Nat.div_le_div_right (hle i)).trans hβ
  rw [hf x.2 hdiv, mul_zero]

/-- The Sauermann–Wigderson ideal `Q ⊆ R[x_1, ..., x_n]` of polynomials whose weighted Taylor
coefficients vanish up to order `t - 1` on `(∏ i, S i) \ (∏ i, E i)` and up to order `t - 2`
on `∏ i, E i`. -/
def sauermannWigdersonIdeal (S E : Fin n → Finset R) (ψ : Fin n → R → ℕ) (t : ℕ) :
    Ideal (MvPolynomial (Fin n) R) where
  carrier := {f |
    (∀ a : Fin n → R, (∀ i, a i ∈ S i) → ¬ (∀ i, a i ∈ E i) → ∀ β : Fin n →₀ ℕ,
      (∑ i, β i / ψ i (a i) : ℤ) ≤ (t : ℤ) - 1 → (taylor a f).coeff β = 0) ∧
    (∀ a : Fin n → R, (∀ i, a i ∈ E i) → ∀ β : Fin n →₀ ℕ,
      (∑ i, β i / ψ i (a i) : ℤ) ≤ (t : ℤ) - 2 → (taylor a f).coeff β = 0)}
  zero_mem' := ⟨fun _ _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
  add_mem' hf hg :=
    ⟨fun a haS hnotE β hβ ↦ by simp [map_add, hf.1 a haS hnotE β hβ, hg.1 a haS hnotE β hβ],
     fun a haE β hβ ↦ by simp [map_add, hf.2 a haE β hβ, hg.2 a haE β hβ]⟩
  smul_mem' _ _ hf :=
    ⟨fun a haS hnotE _ hβ ↦ coeff_taylor_mul_eq_zero_of_div_sum_le (hf.1 a haS hnotE) hβ,
     fun a haE _ hβ ↦ coeff_taylor_mul_eq_zero_of_div_sum_le (hf.2 a haE) hβ⟩

/-- Membership characterization for `sauermannWigdersonIdeal`. -/
@[simp, grind =]
theorem mem_sauermannWigdersonIdeal_iff {S E : Fin n → Finset R} {ψ : Fin n → R → ℕ} {t : ℕ}
    {f : MvPolynomial (Fin n) R} :
    f ∈ sauermannWigdersonIdeal S E ψ t ↔
      (∀ a : Fin n → R, (∀ i, a i ∈ S i) → ¬ (∀ i, a i ∈ E i) → ∀ β : Fin n →₀ ℕ,
        (∑ i, β i / ψ i (a i) : ℤ) ≤ (t : ℤ) - 1 → (taylor a f).coeff β = 0) ∧
      (∀ a : Fin n → R, (∀ i, a i ∈ E i) → ∀ β : Fin n →₀ ℕ,
        (∑ i, β i / ψ i (a i) : ℤ) ≤ (t : ℤ) - 2 → (taylor a f).coeff β = 0) :=
  Iff.rfl

end CoreDefs

/-! ### Theorem 5.4: Gröbner basis and Condition `(D)` characterization -/

section CombinatorialAux

variable {n : ℕ} {R : Type*}

private lemma sum_single_apply (v : Fin n → ℕ) (j : Fin n) :
    (∑ i : Fin n, Finsupp.single i (v i)) j = v j := by
  rw [Finset.sum_apply']; simp [Finsupp.single_apply]

private noncomputable def multisetDegVec (S : Fin n → Finset R) (ψ : Fin n → R → ℕ) :
    Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ ∑ u ∈ S i, ψ i u

private noncomputable def swLocalAntichain (E : Fin n → Finset R) (ψ : Fin n → R → ℕ) (t : ℕ)
    (a : Fin n → R) : Set (Fin n →₀ ℕ) := by
  classical
  exact if ∀ i, a i ∈ E i then
    linearAntichain (Finsupp.equivFunOnFinite.symm fun i ↦ ψ i (a i)) (t - 1)
  else linearAntichain (Finsupp.equivFunOnFinite.symm fun i ↦ ψ i (a i)) t

private lemma finite_compl_upperClosure_swLocalAntichain (E : Fin n → Finset R)
    (ψ : Fin n → R → ℕ) (t : ℕ) (a : Fin n → R) :
    ((upperClosure (swLocalAntichain E ψ t a) : Set (Fin n →₀ ℕ))ᶜ).Finite := by
  classical
  rw [swLocalAntichain]; split_ifs <;> exact finite_compl_upperClosure_linearAntichain _ _

private lemma sum_piFinset_prod_multiset (T : Fin n → Finset R) (ψ : Fin n → R → ℕ) :
    ∑ a ∈ Fintype.piFinset T, (∏ i : Fin n, ψ i (a i)) = ∏ i : Fin n, ∑ u ∈ T i, ψ i u := by
  let e : (∀ i : Fin n, T i) ≃ ↥(Fintype.piFinset T) :=
    ⟨fun a ↦ ⟨fun i ↦ (a i).1, Fintype.mem_piFinset.mpr fun i ↦ (a i).2⟩,
     fun a i ↦ ⟨a.1 i, Fintype.mem_piFinset.mp a.2 i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h1 : (∏ i : Fin n, ∑ u ∈ T i, ψ i u) = ∏ i : Fin n, ∑ u : T i, ψ i u.1 :=
    Finset.prod_congr rfl fun i _ ↦ (Finset.sum_coe_sort (T i) (ψ i ·)).symm
  exact (h1.trans ((Fintype.prod_sum fun i (u : T i) ↦ ψ i u.1).trans
    ((e.sum_comp (fun a : ↥(Fintype.piFinset T) ↦ ∏ i, ψ i (a.1 i))).trans
      (Finset.sum_coe_sort (Fintype.piFinset T) fun a ↦ ∏ i, ψ i (a i))))).symm

private lemma choose_pascal_aux [NeZero n] {t : ℕ} (ht : 0 < t) :
    (n + (t - 1) - 1).choose n + (n + t - 2).choose (n - 1) = (n + t - 1).choose n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt ht) with rfl | ht2
  · simp [Nat.choose_self]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht2
    rw [show m + 1 + (2 + k - 1) - 1 = m + k + 1 by omega,
        show m + 1 + (2 + k) - 2 = m + k + 1 by omega, show m + 1 - 1 = m by omega,
        show m + 1 + (2 + k) - 1 = (m + k + 1) + 1 by omega, add_comm, ← Nat.choose_succ_succ]

private noncomputable def swExp (E : Fin n → Finset R) (ψ : Fin n → R → ℕ) (t : ℕ)
    (α : ↥(sauermannWigdersonIndex n t)) (i : Fin n) (u : R) (_ : Unit) : ℕ := by
  classical
  exact if (∑ j, α.1 j) = t then ψ i u * α.1 i else ψ i u * α.1 i + if u ∈ E i then 0 else ψ i u

end CombinatorialAux

section Theorem54

variable {n : ℕ} {R : Type*} [CommRing R]

private lemma sauermannWigdersonBasis_eq_mezeiPoly {S E : Fin n → Finset R}
    (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ) (t : ℕ) (α : ↥(sauermannWigdersonIndex n t)) :
    sauermannWigdersonBasis S E ψ t α = mezeiPoly S (swExp E ψ t α) () := by
  classical
  rw [sauermannWigdersonBasis_apply, mezeiPoly_apply]
  have hpow : ∀ i : Fin n, (∏ u ∈ S i, (X i - C u : MvPolynomial (Fin n) R) ^ ψ i u) ^ α.1 i =
      ∏ u ∈ S i, (X i - C u : MvPolynomial (Fin n) R) ^ (ψ i u * α.1 i) := fun i ↦ by
    rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun _ _ ↦ (pow_mul _ _ _).symm
  split_ifs with hsum
  · exact Finset.prod_congr rfl fun i _ ↦
      (hpow i).trans (Finset.prod_congr rfl fun _ _ ↦ by simp [swExp, hsum])
  · rw [prod_monicQuot_multisetProd_eq hES ψ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsdiff : (∏ u ∈ S i \ E i, (X i - C u : MvPolynomial (Fin n) R) ^ ψ i u) =
        ∏ u ∈ S i, (X i - C u : MvPolynomial (Fin n) R) ^ (if u ∈ E i then 0 else ψ i u) := by
      rw [← Finset.prod_sdiff (hES i),
        Finset.prod_eq_one (s := E i) fun u hu ↦ by simp [hu], mul_one]
      exact Finset.prod_congr rfl fun u hu ↦ by simp [(Finset.mem_sdiff.mp hu).2]
    rw [hpow i, hsdiff, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun u _ ↦ by simp [swExp, hsum, pow_add]

private lemma support_taylor_subset_compl_iff {a : Fin n → R} {m : Fin n →₀ ℕ}
    (hm : ∀ i, 0 < m i) (s : ℕ) (f : MvPolynomial (Fin n) R) :
    ((taylor a f).support : Set (Fin n →₀ ℕ)) ⊆
      (upperClosure (linearAntichain m s) : Set (Fin n →₀ ℕ)) ↔
      ∀ β : Fin n →₀ ℕ, (∑ i, β i / m i : ℤ) ≤ (s : ℤ) - 1 → (taylor a f).coeff β = 0 := by
  have hcompl := compl_upperClosure_linearAntichain_eq_int hm s
  refine ⟨fun hsub β hle ↦ by_contra fun hne ↦ ?_, fun hvan β hβ ↦ by_contra fun hnotU ↦ ?_⟩
  · have hβc : β ∈ (upperClosure (linearAntichain m s) : Set (Fin n →₀ ℕ))ᶜ := by
      rw [hcompl]; simpa [Nat.cast_sum] using hle
    exact hβc (hsub (Finset.mem_coe.mpr (mem_support_iff.mpr hne)))
  · have hβc : β ∈ (upperClosure (linearAntichain m s) : Set (Fin n →₀ ℕ))ᶜ := hnotU
    rw [hcompl] at hβc
    exact (mem_support_iff.mp (Finset.mem_coe.mp hβ)) (hvan β (by simpa [Nat.cast_sum] using hβc))

private lemma sauermannWigdersonIdeal_eq_taylorGridIdeal {S E : Fin n → Finset R}
    (hES : ∀ k, E k ⊆ S k) {ψ : Fin n → R → ℕ} (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    {t : ℕ} (ht : 0 < t) :
    sauermannWigdersonIdeal S E ψ t = taylorGridIdeal S (swLocalAntichain E ψ t) := by
  classical
  have hcast : ((t - 1 : ℕ) : ℤ) - 1 = (t : ℤ) - 2 := by omega
  ext f; rw [mem_sauermannWigdersonIdeal_iff, mem_taylorGridIdeal_iff]
  have hpoint : ∀ a : Fin n → R, (∀ i, a i ∈ S i) →
      (f ∈ taylorShiftIdeal a (swLocalAntichain E ψ t a) ↔
        if ∀ i, a i ∈ E i then
          ∀ β : Fin n →₀ ℕ, (∑ i, β i / ψ i (a i) : ℤ) ≤ (t : ℤ) - 2 → (taylor a f).coeff β = 0
        else ∀ β : Fin n →₀ ℕ, (∑ i, β i / ψ i (a i) : ℤ) ≤ (t : ℤ) - 1 →
          (taylor a f).coeff β = 0) := fun a haS ↦ by
    let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ ψ i (a i)
    have hm : ∀ i, 0 < m i := fun i ↦ isPosMultiset_iff.mp (hψ i) (a i) (haS i)
    rw [mem_taylorShiftIdeal_iff, swLocalAntichain]; split_ifs
    · rw [support_taylor_subset_compl_iff hm (t - 1) f]; simp [m, hcast]
    · rw [support_taylor_subset_compl_iff hm t f]; simp [m]
  refine ⟨fun ⟨hnotE, hE⟩ a haS ↦ ?_, fun hgrid ↦ ⟨fun a haS haE ↦ ?_, fun a haE ↦ ?_⟩⟩
  · rw [hpoint a haS]; split_ifs with haE; exacts [hE a haE, hnotE a haS haE]
  · have h := (hpoint a haS).mp (hgrid a haS)
    rwa [ite_eq_right_iff.mpr fun h' ↦ absurd h' haE] at h
  · have h := (hpoint a (fun i ↦ hES i (haE i))).mp (hgrid a fun i ↦ hES i (haE i))
    rwa [ite_eq_left_iff.mpr fun h' ↦ absurd haE h'] at h

private lemma domLeadingExp_multisetProd_pow [Nontrivial R] (S : Fin n → Finset R)
    (ψ : Fin n → R → ℕ) (θ : Fin n →₀ ℕ) :
    domLeadingExp (∏ i, (∏ u ∈ S i, (X i - C u : MvPolynomial (Fin n) R) ^ ψ i u) ^ θ i) =
      ∑ i, Finsupp.single i ((∑ u ∈ S i, ψ i u) * θ i) := by
  have hg := isDomMonic_multisetProd S ψ
  rw [domLeadingExp_prod Finset.univ _ fun i _ ↦ isDomMonic_pow (hg i) (θ i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [domLeadingExp_pow (hg i) (θ i), domLeadingExp_multisetProd S ψ i,
    Finsupp.smul_single, smul_eq_mul, mul_comm]

/-- Over a nontrivial commutative ring, every polynomial in `sauermannWigdersonBasis` is
dominant-monic when `E k ⊆ S k` for all `k`. -/
theorem isDomMonic_sauermannWigdersonBasis [Nontrivial R] (S E : Fin n → Finset R)
    (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ) (t : ℕ) (α : ↥(sauermannWigdersonIndex n t)) :
    IsDomMonic (sauermannWigdersonBasis S E ψ t α) := by
  rw [sauermannWigdersonBasis_eq_mezeiPoly hES]; exact isDomMonic_mezeiPoly S (swExp E ψ t α) ()

/-- Leading exponent of `sauermannWigdersonBasis` on the top layer `∑ i, α i = t`. -/
theorem domLeadingExp_sauermannWigdersonBasis_of_sum_eq [Nontrivial R]
    (S E : Fin n → Finset R) (ψ : Fin n → R → ℕ) {t : ℕ} {α : ↥(sauermannWigdersonIndex n t)}
    (hα : (∑ i, α.1 i) = t) :
    domLeadingExp (sauermannWigdersonBasis S E ψ t α) =
      ∑ i, Finsupp.single i ((∑ u ∈ S i, ψ i u) * α.1 i) := by
  rw [sauermannWigdersonBasis_of_sum_eq S E ψ hα, domLeadingExp_multisetProd_pow]

/-- Leading exponent of `sauermannWigdersonBasis` on `∑ i, α i = t - 1` when `0 < t`. -/
theorem domLeadingExp_sauermannWigdersonBasis_of_sum_eq_sub_one [Nontrivial R]
    {S E : Fin n → Finset R} (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ) {t : ℕ} (ht : 0 < t)
    {α : ↥(sauermannWigdersonIndex n t)} (hα : (∑ i, α.1 i) = t - 1) :
    domLeadingExp (sauermannWigdersonBasis S E ψ t α) =
      (∑ i, Finsupp.single i ((∑ u ∈ S i, ψ i u) * α.1 i)) +
        (Finsupp.equivFunOnFinite.symm (fun i ↦ ∑ u ∈ S i, ψ i u) -
          Finsupp.equivFunOnFinite.symm (fun i ↦ ∑ u ∈ E i, ψ i u)) := by
  classical
  have hpow : IsDomMonic
      (∏ i, (∏ u ∈ S i, (X i - C u : MvPolynomial (Fin n) R) ^ ψ i u) ^ α.1 i) :=
    isDomMonic_prod Finset.univ _ fun i _ ↦ isDomMonic_pow (isDomMonic_multisetProd S ψ i) (α.1 i)
  have hq := isDomMonic_multisetProd (fun k ↦ S k \ E k) ψ
  rw [sauermannWigdersonBasis_of_sum_eq_sub_one_sdiff hES ψ ht hα,
    domLeadingExp_mul hpow (isDomMonic_prod Finset.univ _ fun i _ ↦ hq i),
    domLeadingExp_multisetProd_pow, domLeadingExp_prod Finset.univ _ (fun i _ ↦ hq i)]
  congr 1; ext j
  have hs := Nat.eq_sub_of_add_eq (Finset.sum_sdiff (f := ψ j) (hES j))
  rw [Finset.sum_apply', Finsupp.tsub_apply, Finsupp.coe_equivFunOnFinite_symm,
    Finsupp.coe_equivFunOnFinite_symm, ← hs]
  simp_rw [domLeadingExp_multisetProd (fun k ↦ S k \ E k) ψ, Finsupp.single_apply]; simp

/-- Total degree of `sauermannWigdersonBasis` on `∑ i, α i = t - 1` when `0 < t`. -/
theorem totalDegree_sauermannWigdersonBasis_of_sum_eq_sub_one [Nontrivial R] [DecidableEq R]
    {S E : Fin n → Finset R} (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ) {t : ℕ} (ht : 0 < t)
    {α : ↥(sauermannWigdersonIndex n t)} (hα : (∑ i, α.1 i) = t - 1) :
    (sauermannWigdersonBasis S E ψ t α).totalDegree =
      (∑ i : Fin n, (∑ u ∈ S i, ψ i u) * α.1 i) + ∑ i : Fin n, ∑ u ∈ S i \ E i, ψ i u := by
  rw [(isDomMonic_sauermannWigdersonBasis S E hES ψ t α).totalDegree_eq,
    Finsupp.sum_of_support_subset _ (Finset.subset_univ _) (fun _ e ↦ e) (fun _ _ ↦ rfl),
    domLeadingExp_sauermannWigdersonBasis_of_sum_eq_sub_one hES ψ ht hα, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hs := Nat.eq_sub_of_add_eq (Finset.sum_sdiff (f := ψ j) (hES j))
  rw [Finsupp.add_apply, sum_single_apply, Finsupp.tsub_apply, Finsupp.coe_equivFunOnFinite_symm,
    Finsupp.coe_equivFunOnFinite_symm, ← hs]

/-- Every polynomial in `sauermannWigdersonBasis` lies in `sauermannWigdersonIdeal` when
`E k ⊆ S k`, each `(S k, ψ k)` is a positive multiset, and `0 < t`. -/
theorem sauermannWigdersonBasis_mem_sauermannWigdersonIdeal {S E : Fin n → Finset R}
    (hES : ∀ k, E k ⊆ S k) {ψ : Fin n → R → ℕ} (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    {t : ℕ} (ht : 0 < t) (α : ↥(sauermannWigdersonIndex n t)) :
    sauermannWigdersonBasis S E ψ t α ∈ sauermannWigdersonIdeal S E ψ t := by
  classical
  rw [sauermannWigdersonBasis_eq_mezeiPoly hES,
    sauermannWigdersonIdeal_eq_taylorGridIdeal hES hψ ht, mem_taylorGridIdeal_iff]
  intro a haS; rw [mem_taylorShiftIdeal_iff]
  refine (mem_mezeiIdeal_iff.mp (mezeiPoly_mem_mezeiIdeal S (swExp E ψ t α) ()) a haS).trans ?_
  rintro δ hδ
  obtain ⟨_, hβ, hleδ⟩ := mem_upperClosure.mp hδ
  obtain ⟨⟨⟩, rfl⟩ := mem_mezeiBa_iff.mp hβ
  refine mem_upperClosure.mpr ?_; rw [swLocalAntichain]
  by_cases hsum : (∑ i, α.1 i) = t
  · split_ifs with haE
    · have hex : ∃ k : Fin n, 1 ≤ α.1 k := by
        by_contra! h0; simp [fun i ↦ Nat.lt_one_iff.mp (h0 i)] at hsum; omega
      obtain ⟨k, _⟩ := hex
      let θ : Fin n →₀ ℕ := α.1 - Finsupp.single k 1
      have hθsum : (∑ i, θ i) = t - 1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)] at hsum ⊢
        have herase : ∑ i ∈ Finset.univ.erase k, θ i = ∑ i ∈ Finset.univ.erase k, α.1 i :=
          Finset.sum_congr rfl fun i hi ↦ by simp [θ, (Finset.mem_erase.mp hi).1]
        rw [show θ k = α.1 k - 1 by simp [θ], herase]; omega
      refine ⟨_, mem_linearAntichain_iff.mpr ⟨θ, hθsum, rfl⟩, fun j ↦ le_trans ?_ (hleδ j)⟩
      simp only [sum_single_apply, swExp, hsum, ↓reduceIte, Finsupp.coe_equivFunOnFinite_symm]
      exact Nat.mul_le_mul_left _ tsub_le_self
    · exact ⟨_, mem_linearAntichain_iff.mpr ⟨α.1, hsum, rfl⟩,
        fun j ↦ le_trans (by simp [sum_single_apply, swExp, hsum]) (hleδ j)⟩
  · have hsub := (mem_sauermannWigdersonIndex_iff.mp α.2).resolve_right hsum
    split_ifs with haE
    · exact ⟨_, mem_linearAntichain_iff.mpr ⟨α.1, hsub, rfl⟩,
        fun j ↦ le_trans (by simp [sum_single_apply, swExp, hsum, haE j]) (hleδ j)⟩
    · push Not at haE; obtain ⟨k, hkE⟩ := haE
      let θ : Fin n →₀ ℕ := α.1 + Finsupp.single k 1
      have hθsum : (∑ i, θ i) = t := by
        simp only [θ, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, hsub,
          sum_finsupp_single k 1]; omega
      refine ⟨_, mem_linearAntichain_iff.mpr ⟨θ, hθsum, rfl⟩, fun j ↦ le_trans ?_ (hleδ j)⟩
      rw [sum_single_apply, Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_equivFunOnFinite_symm]
      by_cases hjk : j = k
      · subst hjk; simp [θ, swExp, hsum, hkE, mul_add]
      · simp [θ, swExp, hsum, Finsupp.single_eq_of_ne hjk]

/-- Containment of the range of `sauermannWigdersonBasis` in `sauermannWigdersonIdeal`. -/
theorem range_sauermannWigdersonBasis_subset {S E : Fin n → Finset R}
    (hES : ∀ k, E k ⊆ S k) {ψ : Fin n → R → ℕ} (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    {t : ℕ} (ht : 0 < t) :
    Set.range (sauermannWigdersonBasis S E ψ t) ⊆
      (sauermannWigdersonIdeal S E ψ t : Set (MvPolynomial (Fin n) R)) := by
  rintro _ ⟨α, rfl⟩; exact sauermannWigdersonBasis_mem_sauermannWigdersonIdeal hES hψ ht α

private lemma range_domLeadingExp_sauermannWigdersonBasis [Nontrivial R]
    {S E : Fin n → Finset R} (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ) {t : ℕ} (ht : 0 < t) :
    (Set.range fun α : ↥(sauermannWigdersonIndex n t) ↦
        domLeadingExp (sauermannWigdersonBasis S E ψ t α)) =
      linearAntichain (multisetDegVec S ψ) t ∪
        linearShiftAntichain (multisetDegVec S ψ) (multisetDegVec E ψ) t := by
  ext β
  simp only [Set.mem_range, Set.mem_union, mem_linearAntichain_iff,
    mem_linearShiftAntichain_iff, multisetDegVec]
  refine ⟨?_, ?_⟩
  · rintro ⟨α, rfl⟩; by_cases hsum : (∑ i, α.1 i) = t
    · exact Or.inl ⟨α.1, hsum, by
        rw [domLeadingExp_sauermannWigdersonBasis_of_sum_eq S E ψ hsum]; simp⟩
    · have hsub := (mem_sauermannWigdersonIndex_iff.mp α.2).resolve_right hsum
      exact Or.inr ⟨α.1, hsub, by
        rw [domLeadingExp_sauermannWigdersonBasis_of_sum_eq_sub_one hES ψ ht hsub]; simp⟩
  · rintro (⟨θ, hθ, rfl⟩ | ⟨θ, hθ, rfl⟩)
    · exact ⟨⟨θ, mem_sauermannWigdersonIndex_iff.mpr (Or.inr hθ)⟩, by
        rw [domLeadingExp_sauermannWigdersonBasis_of_sum_eq S E ψ hθ]; simp⟩
    · exact ⟨⟨θ, mem_sauermannWigdersonIndex_iff.mpr (Or.inl hθ)⟩, by
        rw [domLeadingExp_sauermannWigdersonBasis_of_sum_eq_sub_one hES ψ ht hθ]; simp⟩

private lemma finite_compl_upperClosure_domLeadingExp_sauermannWigderson [Nontrivial R]
    {S E : Fin n → Finset R} (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ) {t : ℕ} (ht : 0 < t) :
    ((upperClosure (Set.range fun α : ↥(sauermannWigdersonIndex n t) ↦
      domLeadingExp (sauermannWigdersonBasis S E ψ t α)) : Set (Fin n →₀ ℕ))ᶜ).Finite := by
  rw [range_domLeadingExp_sauermannWigdersonBasis hES ψ ht]
  exact finite_compl_upperClosure_linearAntichain_union_shift _ _ t

section NeZeroVars

variable [NeZero n]

private lemma zeta1_eq_zeta2_sauermannWigderson [Nontrivial R] {S E : Fin n → Finset R}
    (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ) {t : ℕ} (ht : 0 < t) :
    zeta1 S (swLocalAntichain E ψ t) =
      zeta2 (Set.range fun α : ↥(sauermannWigdersonIndex n t) ↦
        domLeadingExp (sauermannWigdersonBasis S E ψ t α)) := by
  classical
  have hle_deg : multisetDegVec E ψ ≤ multisetDegVec S ψ := fun i ↦ by
    simp only [multisetDegVec, Finsupp.coe_equivFunOnFinite_symm]
    exact Finset.sum_le_sum_of_subset (hES i)
  rw [zeta2_def, range_domLeadingExp_sauermannWigdersonBasis hES ψ ht,
    ncard_compl_upperClosure_linearAntichain_union_shift hle_deg ht, zeta1_def]
  have hpi_sub : Fintype.piFinset E ⊆ Fintype.piFinset S := fun a ha ↦
    Fintype.mem_piFinset.mpr fun i ↦ hES i (Fintype.mem_piFinset.mp ha i)
  let term : (Fin n → R) → ℕ := fun a ↦
    if a ∈ Fintype.piFinset E then (∏ i, ψ i (a i)) * (n + (t - 1) - 1).choose n
    else (∏ i, ψ i (a i)) * (n + t - 1).choose n
  have hterm : ∀ a ∈ Fintype.piFinset S,
      ((upperClosure (swLocalAntichain E ψ t a) : Set (Fin n →₀ ℕ))ᶜ).ncard = term a := by
    intro a _; have ha' : (∀ i, a i ∈ E i) ↔ a ∈ Fintype.piFinset E := Fintype.mem_piFinset.symm
    by_cases ha : a ∈ Fintype.piFinset E <;>
      simp [swLocalAntichain, term, ha', ha, ncard_compl_upperClosure_linearAntichain]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_sdiff hpi_sub]
  have hsdiff_eq : ∑ a ∈ Fintype.piFinset S \ Fintype.piFinset E, term a =
      (∑ a ∈ Fintype.piFinset S \ Fintype.piFinset E, ∏ i, ψ i (a i)) * (n + t - 1).choose n := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a ha ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_sdiff.mp ha).2
  have hE_eq : ∑ a ∈ Fintype.piFinset E, term a =
      (∑ a ∈ Fintype.piFinset E, ∏ i, ψ i (a i)) * (n + (t - 1) - 1).choose n := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a ha ↦ ite_eq_left_iff.mpr fun h ↦ absurd ha h
  have hw_sdiff := Finset.sum_sdiff hpi_sub (f := fun a : Fin n → R ↦ ∏ i, ψ i (a i))
  have hS_prod : (∏ i, multisetDegVec S ψ i) = ∑ a ∈ Fintype.piFinset S, ∏ i, ψ i (a i) := by
    simpa [multisetDegVec] using (sum_piFinset_prod_multiset S ψ).symm
  have hE_prod : (∏ i, multisetDegVec E ψ i) = ∑ a ∈ Fintype.piFinset E, ∏ i, ψ i (a i) := by
    simpa [multisetDegVec] using (sum_piFinset_prod_multiset E ψ).symm
  rw [hsdiff_eq, hE_eq, hS_prod, hE_prod]
  refine Nat.eq_sub_of_add_eq ?_
  calc (∑ a ∈ Fintype.piFinset S \ Fintype.piFinset E, ∏ i, ψ i (a i)) * (n + t - 1).choose n +
        (∑ a ∈ Fintype.piFinset E, ∏ i, ψ i (a i)) * (n + (t - 1) - 1).choose n +
        (∑ a ∈ Fintype.piFinset E, ∏ i, ψ i (a i)) * (n + t - 2).choose (n - 1)
      = ((∑ a ∈ Fintype.piFinset S \ Fintype.piFinset E, ∏ i, ψ i (a i)) +
          ∑ a ∈ Fintype.piFinset E, ∏ i, ψ i (a i)) * (n + t - 1).choose n := by
        rw [← choose_pascal_aux ht]; ring
    _ = (∑ a ∈ Fintype.piFinset S, ∏ i, ψ i (a i)) * (n + t - 1).choose n := by rw [hw_sdiff]

/-- Over a nontrivial commutative ring, if every `S k` satisfies Condition `(D)` in `R`,
`E k ⊆ S k`, each `(S k, ψ k)` is a positive multiset, and `0 < t`, then
`sauermannWigdersonBasis S E ψ t` is a dominant-monic Gröbner basis of
`sauermannWigdersonIdeal S E ψ t`. -/
theorem isDomGrobnerBasis_sauermannWigdersonBasis [Nontrivial R] (S E : Fin n → Finset R)
    (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ) (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R)) {t : ℕ} (ht : 0 < t) :
    IsDomGrobnerBasis (sauermannWigdersonBasis S E ψ t) (sauermannWigdersonIdeal S E ψ t) := by
  have : Finite ↥(sauermannWigdersonIndex n t) := (finite_sauermannWigdersonIndex n t).to_subtype
  have hgQ : Set.range (sauermannWigdersonBasis S E ψ t) ⊆
      (taylorGridIdeal S (swLocalAntichain E ψ t) : Set (MvPolynomial (Fin n) R)) := by
    rw [← sauermannWigdersonIdeal_eq_taylorGridIdeal hES hψ ht]
    exact range_sauermannWigdersonBasis_subset hES hψ ht
  rw [sauermannWigdersonIdeal_eq_taylorGridIdeal hES hψ ht]
  exact (isDomGrobnerBasis_iff_zeta1_eq_zeta2_of_conditionD hSD
    (fun a _ ↦ finite_compl_upperClosure_swLocalAntichain E ψ t a)
    (isDomMonic_sauermannWigdersonBasis S E hES ψ t) hgQ
    (finite_compl_upperClosure_domLeadingExp_sauermannWigderson hES ψ ht)).mpr
    (zeta1_eq_zeta2_sauermannWigderson hES ψ ht)

/-- Support-bounded representation of any polynomial `f ∈ sauermannWigdersonIdeal S E ψ t` as a
linear combination of `sauermannWigdersonBasis S E ψ t` under Condition `(D)`. -/
theorem exists_linearCombination_sauermannWigderson (S E : Fin n → Finset R)
    (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ) (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R)) {t : ℕ} (ht : 0 < t)
    {f : MvPolynomial (Fin n) R} (hf : f ∈ sauermannWigdersonIdeal S E ψ t) :
    ∃ p : ↥(sauermannWigdersonIndex n t) → MvPolynomial (Fin n) R,
      f = (∑ᶠ α, p α * sauermannWigdersonBasis S E ψ t α) ∧
      ∀ α, ((p α).support : Set (Fin n →₀ ℕ)) +
        ((sauermannWigdersonBasis S E ψ t α).support : Set (Fin n →₀ ℕ)) ⊆
        (lowerClosure (f.support : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ)) := by
  classical
  let _ : Fintype ↥(sauermannWigdersonIndex n t) := (finite_sauermannWigdersonIndex n t).fintype
  rcases subsingleton_or_nontrivial R with _ | _
  · refine ⟨fun _ ↦ 0, by rw [finsum_eq_sum_of_fintype]; simp [Subsingleton.elim f 0],
      fun _ _ hx ↦ ?_⟩
    rcases hx with ⟨a, ha, _⟩; simp at ha
  · obtain ⟨p, hdecomp, hsupp⟩ := (isDomGrobnerBasis_iff_forall_mem_ideal_support_subset
      (isDomMonic_sauermannWigdersonBasis S E hES ψ t)
      (range_sauermannWigdersonBasis_subset hES hψ ht)).mp
      (isDomGrobnerBasis_sauermannWigdersonBasis S E hES ψ hψ hSD ht) f hf
    exact ⟨p, by rwa [finsum_eq_sum_of_fintype], hsupp⟩

/-- Converse necessity of Condition `(D)`: if `∏ i, S i` is nonempty, `2 ≤ t`, and
`sauermannWigdersonBasis S E ψ t` is a dominant-monic Gröbner basis of
`sauermannWigdersonIdeal S E ψ t`, then every `S k` satisfies Condition `(D)` in `R`. -/
theorem conditionD_of_isDomGrobnerBasis_sauermannWigderson (S E : Fin n → Finset R)
    (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ) (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    (hSne : ∃ a : Fin n → R, ∀ i, a i ∈ S i) {t : ℕ} (ht2 : 2 ≤ t)
    (hgb : IsDomGrobnerBasis (sauermannWigdersonBasis S E ψ t)
      (sauermannWigdersonIdeal S E ψ t)) :
    ∀ k : Fin n, SatisfiesConditionD (S k : Set R) := by
  obtain ⟨α₀, hα₀⟩ := nonempty_sauermannWigdersonIndex n t
  have : Nontrivial R := (hgb.isDomMonic ⟨α₀, hα₀⟩).nontrivial
  have ht : 0 < t := by omega
  have : Finite ↥(sauermannWigdersonIndex n t) := (finite_sauermannWigdersonIndex n t).to_subtype
  have hB0 : ∀ a : Fin n → R, (∀ i, a i ∈ S i) →
      (0 : Fin n →₀ ℕ) ∉ swLocalAntichain E ψ t a := fun a haS h0 ↦ by
    have hnot0 : ∀ {s : ℕ}, 0 < s → (0 : Fin n →₀ ℕ) ∉
        linearAntichain (Finsupp.equivFunOnFinite.symm fun i ↦ ψ i (a i)) s := by
      intro s hs hmem
      obtain ⟨θ, hθsum, h0eq⟩ := mem_linearAntichain_iff.mp hmem
      have hθ0 : ∀ i : Fin n, θ i = 0 := fun i ↦ by
        have hi := DFunLike.congr_fun h0eq.symm i
        rw [Finsupp.coe_zero, Pi.zero_apply, sum_single_apply,
          Finsupp.coe_equivFunOnFinite_symm] at hi
        exact (Nat.mul_eq_zero.mp hi).resolve_left (isPosMultiset_iff.mp (hψ i) (a i) (haS i)).ne'
      simp [hθ0] at hθsum; omega
    rw [swLocalAntichain] at h0; split_ifs at h0; exacts [hnot0 (by omega) h0, hnot0 ht h0]
  rw [sauermannWigdersonIdeal_eq_taylorGridIdeal hES hψ ht] at hgb
  exact (zeta1_eq_zeta2_and_conditionD_of_isDomGrobnerBasis hSne hB0
    (fun a _ ↦ finite_compl_upperClosure_swLocalAntichain E ψ t a)
    (finite_compl_upperClosure_domLeadingExp_sauermannWigderson hES ψ ht)
    (zeta1_eq_zeta2_sauermannWigderson hES ψ ht).le hgb).2

end NeZeroVars

end Theorem54

/-! ### Corollary 5.2: Ideal decompositions, non-membership test, and minimum degree -/

section Corollary52

variable {n : ℕ} [NeZero n] {R : Type*} [CommRing R]

/-- Intersection decomposition of `sauermannWigdersonIdeal` into punctured power-product ideals of
degree `t` and the power-product ideal on `E` of degree `t - 1`. -/
theorem sauermannWigdersonIdeal_eq_inf (S E : Fin n → Finset R) (hES : ∀ k, E k ⊆ S k)
    (ψ : Fin n → R → ℕ) (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R)) {t : ℕ} (ht : 0 < t) :
    sauermannWigdersonIdeal S E ψ t =
      (⨅ m : Fin n, powerProductIdeal
        (puncturedFamily (fun k ↦ ∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u)
          (fun k ↦ ∏ u ∈ E k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) m) t) ⊓
        powerProductIdeal (fun k ↦ ∏ u ∈ E k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u)
          (t - 1) := by
  have hψE : ∀ k, IsPosMultiset (E k : Set R) (ψ k) := fun k ↦ isPosMultiset_iff.mpr fun u hu ↦
    isPosMultiset_iff.mp (hψ k) u (Finset.coe_subset.mpr (hES k) hu)
  have hEDE : ∀ k, SatisfiesConditionD (E k : Set R) :=
    fun k ↦ (hSD k).subset (Finset.coe_subset.mpr (hES k))
  have hcast : ((t - 1 : ℕ) : ℤ) - 1 = (t : ℤ) - 2 := by omega
  ext f
  rw [mem_sauermannWigdersonIdeal_iff, Ideal.mem_inf,
    mem_iInf_punctured_multiset_iff S E hES ψ hψ hSD t f,
    mem_powerProductIdeal_multiset_iff E ψ hψE hEDE (t - 1) f, hcast]

/-- Sum-product decomposition of `sauermannWigdersonIdeal` into `powerProductIdeal g t` and
`powerProductIdeal g (t - 1) * Ideal.span {∏ i, monicQuot (g i) (h i)}`. -/
theorem sauermannWigdersonIdeal_eq_sup_mul (S E : Fin n → Finset R) (hES : ∀ k, E k ⊆ S k)
    (ψ : Fin n → R → ℕ) (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R)) {t : ℕ} (ht : 0 < t) :
    sauermannWigdersonIdeal S E ψ t =
      powerProductIdeal (fun k ↦ ∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) t ⊔
        powerProductIdeal
          (fun k ↦ ∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) (t - 1) *
          Ideal.span {(∏ i : Fin n, monicQuot
            (∏ u ∈ S i, (X i - C u : MvPolynomial (Fin n) R) ^ ψ i u)
            (∏ u ∈ E i, (X i - C u : MvPolynomial (Fin n) R) ^ ψ i u))} := by
  rcases subsingleton_or_nontrivial R with _ | _
  · ext f; simp [Subsingleton.elim f 0]
  let g : Fin n → MvPolynomial (Fin n) R := fun k ↦ ∏ u ∈ S k, (X k - C u) ^ ψ k u
  let q : MvPolynomial (Fin n) R := ∏ i : Fin n, monicQuot (g i) (∏ u ∈ E i, (X i - C u) ^ ψ i u)
  let _ : Fintype ↥(sauermannWigdersonIndex n t) := (finite_sauermannWigdersonIndex n t).fintype
  have hspan_eq : sauermannWigdersonIdeal S E ψ t =
      Ideal.span (Set.range (sauermannWigdersonBasis S E ψ t)) := by
    refine le_antisymm (fun f hf ↦ ?_)
      (Ideal.span_le.mpr (range_sauermannWigdersonBasis_subset hES hψ ht))
    obtain ⟨p, hdecomp, -⟩ := exists_linearCombination_sauermannWigderson S E hES ψ hψ hSD ht hf
    rw [hdecomp, finsum_eq_sum_of_fintype]
    exact Ideal.sum_mem _ fun α _ ↦ Ideal.mul_mem_left _ (p α) (Ideal.subset_span ⟨α, rfl⟩)
  have hrange : Set.range (sauermannWigdersonBasis S E ψ t) =
      {f | ∃ α : Fin n →₀ ℕ, (∑ i, α i) = t ∧ f = ∏ k, g k ^ α k} ∪
        ({f | ∃ α : Fin n →₀ ℕ, (∑ i, α i) = t - 1 ∧ f = ∏ k, g k ^ α k} * {q}) := by
    ext f; simp only [Set.mem_range, Set.mem_union, Set.mem_ofPred_eq, Set.mem_mul,
      Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨α, rfl⟩; by_cases hsum : (∑ i, α.1 i) = t
      · exact Or.inl ⟨α.1, hsum, sauermannWigdersonBasis_of_sum_eq S E ψ hsum⟩
      · have hsub := (mem_sauermannWigdersonIndex_iff.mp α.2).resolve_right hsum
        exact Or.inr ⟨∏ k, g k ^ α.1 k, ⟨α.1, hsub, rfl⟩, q, rfl,
          (sauermannWigdersonBasis_of_sum_eq_sub_one S E ψ ht hsub).symm⟩
    · rintro (⟨α, hα, rfl⟩ | ⟨_, ⟨α, hα, rfl⟩, _, rfl, rfl⟩)
      · exact ⟨⟨α, mem_sauermannWigdersonIndex_iff.mpr (Or.inr hα)⟩,
          sauermannWigdersonBasis_of_sum_eq S E ψ hα⟩
      · exact ⟨⟨α, mem_sauermannWigdersonIndex_iff.mpr (Or.inl hα)⟩,
          sauermannWigdersonBasis_of_sum_eq_sub_one S E ψ ht hα⟩
  rw [hspan_eq, hrange, Ideal.span_union, ← powerProductIdeal_def, ← Ideal.span_mul_span,
    ← powerProductIdeal_def]

/-- Explicit set-difference form of the sum-product decomposition of `sauermannWigdersonIdeal`. -/
theorem sauermannWigdersonIdeal_eq_sup_mul_sdiff [DecidableEq R] (S E : Fin n → Finset R)
    (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ) (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R)) {t : ℕ} (ht : 0 < t) :
    sauermannWigdersonIdeal S E ψ t =
      powerProductIdeal (fun k ↦ ∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) t ⊔
        powerProductIdeal
          (fun k ↦ ∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) (t - 1) *
          Ideal.span {(∏ i : Fin n,
            ∏ u ∈ S i \ E i, (X i - C u : MvPolynomial (Fin n) R) ^ ψ i u)} := by
  rw [sauermannWigdersonIdeal_eq_sup_mul S E hES ψ hψ hSD ht,
    prod_monicQuot_multisetProd_eq hES ψ]

/-- Criterion for `f ∈ sauermannWigdersonIdeal S E ψ t` to lie outside `powerProductIdeal g t`:
`f ∉ ℐ_t(g)` if and only if `(taylor v f).coeff γ ≠ 0` for some `v ∈ ∏ i, E i` and `γ` of
weighted order `∑ i, γ i / ψ i (v i) = t - 1`. -/
theorem not_mem_powerProductIdeal_iff_exists_taylor_coeff_ne_zero (S E : Fin n → Finset R)
    (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ) (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R)) {t : ℕ} (ht : 0 < t)
    {f : MvPolynomial (Fin n) R} (hf : f ∈ sauermannWigdersonIdeal S E ψ t) :
    f ∉ powerProductIdeal (fun k ↦ ∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) t ↔
      ∃ v : Fin n → R, (∀ i, v i ∈ E i) ∧
        ∃ γ : Fin n →₀ ℕ, (∑ i, γ i / ψ i (v i)) = t - 1 ∧ (taylor v f).coeff γ ≠ 0 := by
  rw [mem_powerProductIdeal_multiset_iff S ψ hψ hSD t f]; push Not
  obtain ⟨hf_sdiff, hf_E⟩ := mem_sauermannWigdersonIdeal_iff.mp hf
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hvS, γ, hle, hne⟩
    have hvE : ∀ i, v i ∈ E i := by by_contra hnotE; exact hne (hf_sdiff v hvS hnotE γ hle)
    have hle' : ((∑ i, γ i / ψ i (v i) : ℕ) : ℤ) ≤ (t : ℤ) - 1 := by
      simpa [Nat.cast_sum] using hle
    have hgt' : ¬ (((∑ i, γ i / ψ i (v i) : ℕ) : ℤ) ≤ (t : ℤ) - 2) := by
      simpa [Nat.cast_sum] using fun hle2 ↦ hne (hf_E v hvE γ hle2)
    exact ⟨v, hvE, γ, by omega, hne⟩
  · rintro ⟨v, hvE, γ, hsum_eq, hne⟩
    refine ⟨v, fun i ↦ hES i (hvE i), γ, ?_, hne⟩
    have hle' : ((∑ i, γ i / ψ i (v i) : ℕ) : ℤ) ≤ (t : ℤ) - 1 := by omega
    simpa [Nat.cast_sum] using hle'

/-- Over a nontrivial commutative ring, when `∏ i, E i` is nonempty and `0 < t`, every lower-layer
generator `sauermannWigdersonBasis S E ψ t ⟨γ, ...⟩` with `∑ i, γ i = t - 1` belongs to
`sauermannWigdersonIdeal S E ψ t` and not to `powerProductIdeal g t`. -/
theorem sauermannWigdersonBasis_mem_sdiff [Nontrivial R] (S E : Fin n → Finset R)
    (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ) (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    {t : ℕ} (ht : 0 < t) (hEne : ∃ v : Fin n → R, ∀ i, v i ∈ E i) {γ : Fin n →₀ ℕ}
    (hγ : (∑ i, γ i) = t - 1) :
    let γ' : ↥(sauermannWigdersonIndex n t) :=
      ⟨γ, mem_sauermannWigdersonIndex_iff.mpr (Or.inl hγ)⟩
    sauermannWigdersonBasis S E ψ t γ' ∈ sauermannWigdersonIdeal S E ψ t ∧
      sauermannWigdersonBasis S E ψ t γ' ∉
        powerProductIdeal
          (fun k ↦ ∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) t := by
  intro γ'
  refine ⟨sauermannWigdersonBasis_mem_sauermannWigdersonIdeal hES hψ ht γ', fun hmem ↦ ?_⟩
  obtain ⟨v, hvE⟩ := hEne
  let g : Fin n → MvPolynomial (Fin n) R := fun k ↦ ∏ u ∈ S k, (X k - C u) ^ ψ k u
  have hg : ∀ k, IsDomMonic (g k) := isDomMonic_multisetProd S ψ
  have hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k} := vars_multisetProd_subset S ψ
  have hgb := isDomGrobnerBasis_powerProductIdeal hg hgv t
  have : Finite {α : Fin n →₀ ℕ // (∑ i, α i) = t} := (finite_setOf_sum_eq n t).to_subtype
  have hdom := isDomMonic_sauermannWigdersonBasis S E hES ψ t γ'
  have hmax : Maximal
      (· ∈ ((sauermannWigdersonBasis S E ψ t γ').support : Set (Fin n →₀ ℕ)))
      (domLeadingExp (sauermannWigdersonBasis S E ψ t γ')) :=
    ⟨domLeadingExp_mem_support hdom,
      fun _ hδ hle ↦ (le_antisymm (le_domLeadingExp hdom hδ) hle).le⟩
  obtain ⟨α, hle⟩ := (isDomGrobnerBasis_iff_forall_maximal_support
    (isDomGrobnerBasis_iff.mp hgb).1 (isDomGrobnerBasis_iff.mp hgb).2.1).mp hgb _ hmem _ hmax
  have hcoord : ∀ k : Fin n, α.1 k ≤ γ k := fun k ↦ by
    have hk := hle k
    rw [domLeadingExp_prod_pow_apply_of_neZero hg hgv, totalDegree_multisetProd S ψ k,
      domLeadingExp_sauermannWigdersonBasis_of_sum_eq_sub_one hES ψ ht hγ, Finsupp.add_apply,
      sum_single_apply, Finsupp.tsub_apply, Finsupp.coe_equivFunOnFinite_symm,
      Finsupp.coe_equivFunOnFinite_symm] at hk
    change (∑ u ∈ S k, ψ k u) * α.1 k ≤
      (∑ u ∈ S k, ψ k u) * γ k + (∑ u ∈ S k, ψ k u - ∑ u ∈ E k, ψ k u) at hk
    have hψpos : 1 ≤ ψ k (v k) := isPosMultiset_iff.mp (hψ k) (v k) (hES k (hvE k))
    have hEle : ψ k (v k) ≤ ∑ u ∈ E k, ψ k u :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (hvE k)
    have hESle : ∑ u ∈ E k, ψ k u ≤ ∑ u ∈ S k, ψ k u := Finset.sum_le_sum_of_subset (hES k)
    have hlt : (∑ u ∈ S k, ψ k u) * α.1 k < (∑ u ∈ S k, ψ k u) * (γ k + 1) := by
      rw [mul_add, mul_one]; omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)
  have hsum_le : ∑ k : Fin n, α.1 k ≤ ∑ k : Fin n, γ k := Finset.sum_le_sum fun k _ ↦ hcoord k
  rw [α.2, hγ] at hsum_le; omega

/-- Lower bound on `orderDeg f` for any `f ∈ sauermannWigdersonIdeal S E ψ t` outside
`powerProductIdeal g t`. -/
theorem orderDeg_sauermannWigderson_sdiff_ge [DecidableEq R] (S E : Fin n → Finset R)
    (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ) (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R)) {t : ℕ} (ht : 0 < t)
    {f : MvPolynomial (Fin n) R} (hf : f ∈ sauermannWigdersonIdeal S E ψ t)
    (hf_not : f ∉ powerProductIdeal
      (fun k ↦ ∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) t) :
    let e : ℕ := Finset.univ.inf' Finset.univ_nonempty (fun k : Fin n ↦ ∑ u ∈ S k, ψ k u)
    (((t - 1) * e + ∑ i : Fin n, ∑ u ∈ S i \ E i, ψ i u : ℕ) : WithBot ℕ) ≤ orderDeg f := by
  intro e
  rcases subsingleton_or_nontrivial R with _ | _
  · exact (hf_not (by simp [Subsingleton.elim f 0])).elim
  have hf0 : f ≠ 0 := fun h0 ↦ hf_not (h0 ▸ Ideal.zero_mem _)
  let _ : Fintype ↥(sauermannWigdersonIndex n t) := (finite_sauermannWigdersonIndex n t).fintype
  obtain ⟨p, hdecomp, hsupp⟩ := exists_linearCombination_sauermannWigderson S E hES ψ hψ hSD ht hf
  rw [finsum_eq_sum_of_fintype] at hdecomp
  have hex : ∃ β : ↥(sauermannWigdersonIndex n t), (∑ i, β.1 i) = t - 1 ∧ p β ≠ 0 := by
    by_contra! hall
    refine hf_not (hdecomp ▸ Ideal.sum_mem _ fun α _ ↦ ?_)
    by_cases hsum : (∑ i, α.1 i) = t
    · rw [sauermannWigdersonBasis_of_sum_eq S E ψ hsum]
      exact Ideal.mul_mem_left _ (p α) (prod_pow_mem_powerProductIdeal _ hsum)
    · rw [hall α ((mem_sauermannWigdersonIndex_iff.mp α.2).resolve_right hsum), zero_mul]
      exact Ideal.zero_mem _
  obtain ⟨β, hβsum, hpβ⟩ := hex
  have hdom := isDomMonic_sauermannWigdersonBasis S E hES ψ t β
  have hord := orderDeg_add_le_of_support_add_subset hdom.ne_zero (hsupp β)
  rw [orderDeg_eq_coe hpβ, orderDeg_eq_coe hdom.ne_zero, orderDeg_eq_coe hf0,
    ← Nat.cast_add, Nat.cast_le] at hord
  rw [orderDeg_eq_coe hf0, Nat.cast_le]
  have hφdeg := totalDegree_sauermannWigdersonBasis_of_sum_eq_sub_one hES ψ ht hβsum
  have he_le : (t - 1) * e ≤ ∑ i : Fin n, (∑ u ∈ S i, ψ i u) * β.1 i := calc
    (t - 1) * e = ∑ i : Fin n, e * β.1 i := by
      rw [← hβsum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ ∑ i : Fin n, (∑ u ∈ S i, ψ i u) * β.1 i :=
      Finset.sum_le_sum fun i _ ↦
        Nat.mul_le_mul_right (β.1 i) (Finset.inf'_le _ (Finset.mem_univ i))
  omega

/-- Sharp minimum total degree `(t - 1) * e + ∑ i, ∑ u ∈ S i \ E i, ψ i u` among all polynomials
in `sauermannWigdersonIdeal S E ψ t \ powerProductIdeal g t` when `∏ i, E i` is nonempty. -/
theorem isLeast_totalDegree_sauermannWigderson_sdiff [Nontrivial R] [DecidableEq R]
    (S E : Fin n → Finset R) (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ)
    (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R)) {t : ℕ} (ht : 0 < t)
    (hEne : ∃ v : Fin n → R, ∀ i, v i ∈ E i) :
    let e : ℕ := Finset.univ.inf' Finset.univ_nonempty (fun k : Fin n ↦ ∑ u ∈ S k, ψ k u)
    IsLeast
      {d : ℕ | ∃ f ∈ sauermannWigdersonIdeal S E ψ t,
        f ∉ powerProductIdeal
          (fun k ↦ ∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) t ∧ f.totalDegree = d}
      ((t - 1) * e + ∑ i : Fin n, ∑ u ∈ S i \ E i, ψ i u) := by
  intro e; refine ⟨?_, ?_⟩
  · obtain ⟨l, -, hl⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k : Fin n ↦ ∑ u ∈ S k, ψ k u)
    have hγ := sum_finsupp_single l (t - 1)
    let γ' : ↥(sauermannWigdersonIndex n t) :=
      ⟨Finsupp.single l (t - 1), mem_sauermannWigdersonIndex_iff.mpr (Or.inl hγ)⟩
    obtain ⟨hmemQ, hnotI⟩ := sauermannWigdersonBasis_mem_sdiff S E hES ψ hψ ht hEne hγ
    refine ⟨sauermannWigdersonBasis S E ψ t γ', hmemQ, hnotI, ?_⟩
    rw [totalDegree_sauermannWigdersonBasis_of_sum_eq_sub_one hES ψ ht hγ,
      Finset.sum_eq_single l (fun i _ hil ↦ by rw [Finsupp.single_eq_of_ne hil, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ l) h), Finsupp.single_eq_same, ← hl, mul_comm]
  · rintro d ⟨f, hfQ, hf_not, rfl⟩
    have hf0 : f ≠ 0 := fun h0 ↦ hf_not (h0 ▸ Ideal.zero_mem _)
    have hord := orderDeg_sauermannWigderson_sdiff_ge S E hES ψ hψ hSD ht hfQ hf_not
    rwa [orderDeg_eq_coe hf0, Nat.cast_le] at hord

/-- `sInf` formulation of the minimum total degree over
`sauermannWigdersonIdeal S E ψ t \ powerProductIdeal g t`. -/
theorem sInf_totalDegree_sauermannWigderson_sdiff [Nontrivial R] [DecidableEq R]
    (S E : Fin n → Finset R) (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ)
    (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R)) {t : ℕ} (ht : 0 < t)
    (hEne : ∃ v : Fin n → R, ∀ i, v i ∈ E i) :
    let e : ℕ := Finset.univ.inf' Finset.univ_nonempty (fun k : Fin n ↦ ∑ u ∈ S k, ψ k u)
    sInf {d : ℕ | ∃ f ∈ sauermannWigdersonIdeal S E ψ t,
      f ∉ powerProductIdeal
        (fun k ↦ ∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) t ∧ f.totalDegree = d} =
      (t - 1) * e + ∑ i : Fin n, ∑ u ∈ S i \ E i, ψ i u :=
  (isLeast_totalDegree_sauermannWigderson_sdiff S E hES ψ hψ hSD ht hEne).csInf_eq

end Corollary52

/-! ### Remark 5.4: Empty-`E` reduction and Sauermann–Wigderson hypercube bound -/

section Remark54

variable {n : ℕ} [NeZero n]

/-- When `∏ i, E i` is empty and each `S k` satisfies Condition `(D)`, `sauermannWigdersonIdeal`
collapses to `powerProductIdeal g t`. -/
theorem sauermannWigdersonIdeal_eq_powerProductIdeal_of_empty {R : Type*} [CommRing R]
    (S E : Fin n → Finset R) (ψ : Fin n → R → ℕ) (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R)) (t : ℕ)
    (hEempty : ¬ ∃ a : Fin n → R, ∀ i, a i ∈ E i) :
    sauermannWigdersonIdeal S E ψ t =
      powerProductIdeal (fun k ↦ ∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) t := by
  ext f
  rw [mem_sauermannWigdersonIdeal_iff, mem_powerProductIdeal_multiset_iff S ψ hψ hSD t f]
  exact ⟨fun ⟨hsdiff, _⟩ a haS β hle ↦ hsdiff a haS (fun haE ↦ hEempty ⟨a, haE⟩) β hle,
    fun hS ↦ ⟨fun a haS _ β hle ↦ hS a haS β hle, fun a haE ↦ (hEempty ⟨a, haE⟩).elim⟩⟩

/-- Recovery of the Sauermann–Wigderson minimum-degree theorem on `{0, 1}ⁿ \ {0}` over any field:
the minimum total degree in `sauermannWigdersonIdeal S E ψ t \ powerProductIdeal g t` is
`2 * (t - 1) + n`. -/
theorem isLeast_totalDegree_sauermannWigderson_hypercube {F : Type*} [Field F] [DecidableEq F]
    {t : ℕ} (ht : 0 < t) :
    let S : Fin n → Finset F := fun _ ↦ {0, 1}
    let E : Fin n → Finset F := fun _ ↦ {0}
    let ψ : Fin n → F → ℕ := fun _ _ ↦ 1
    IsLeast {d : ℕ | ∃ f ∈ sauermannWigdersonIdeal S E ψ t,
      f ∉ powerProductIdeal
        (fun k ↦ ∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) F) ^ ψ k u) t ∧ f.totalDegree = d}
      (2 * (t - 1) + n) := by
  intro S E ψ
  have hES : ∀ k : Fin n, E k ⊆ S k := fun _ u hu ↦
    (Finset.mem_singleton.mp hu) ▸ Finset.mem_insert_self 0 {1}
  have hleast := isLeast_totalDegree_sauermannWigderson_sdiff S E hES ψ
    (fun _ ↦ isPosMultiset_iff.mpr fun _ _ ↦ Nat.zero_lt_one)
    (fun k ↦ (satisfiesConditionF_of_field (S k : Set F)).satisfiesConditionD) ht
    ⟨fun _ ↦ 0, fun _ ↦ Finset.mem_singleton_self 0⟩
  have he : Finset.univ.inf' Finset.univ_nonempty (fun k : Fin n ↦ ∑ u ∈ S k, ψ k u) = 2 := by
    have hcardS : ∀ k : Fin n, (∑ u ∈ S k, ψ k u) = 2 := fun _ ↦ by simp [S, ψ, zero_ne_one]
    simp [hcardS]
  have hsdiff : (∑ i : Fin n, ∑ u ∈ S i \ E i, ψ i u) = n := by
    have h1 : ∀ i : Fin n, S i \ E i = ({1} : Finset F) := fun _ ↦ by
      ext x; by_cases hx : x = 0 <;> simp [S, E, hx, zero_ne_one]
    simp [h1, ψ]
  simpa only [he, hsdiff, mul_comm (t - 1) 2] using hleast

end Remark54

end Papers.arxiv_2304_07701
