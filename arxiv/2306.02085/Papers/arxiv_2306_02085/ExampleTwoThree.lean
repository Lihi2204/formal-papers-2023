module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Conner, Mateusz Michalek, Michael
   Schindler, Balazs Szendroi, "Polynomial systems admitting a simultaneous solution",
   arXiv:2306.02085, https://arxiv.org/abs/2306.02085, DOI:
   https://doi.org/10.1016/j.jalgebra.2024.12.015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02085.GroebnerBasis
public import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.RingTheory.Ideal.Prime
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Example 17: Non-Diagonal `degrevlex` Initial Ideal for `d = 2, n = 3`

This module formalizes `Example 17` (`main.tex`, Section 4, lines 403–435) of Conner, Michałek,
Schindler, and Szendrői (`arXiv:2306.02085v3`). In the first non-trivial case $d = 2, n = 3$, the
degree reverse lexicographic (`degrevlex`) monomial order with variable order
$a_1 > a_2 > a_3 > b_1 > b_2 > b_3 > c_1 > c_2 > c_3$ yields a square-free initial ideal of
$I_{2,3}$ whose leading terms are **not** the diagonals of the cascading minors (for instance, the
leading term of $\det M_1$ is $-a_3 b_2 c_1 \neq a_1 b_2 c_3$).

## Main declarations

- `Papers.arxiv_2306_02085.example11VarEquiv`,
  `Papers.arxiv_2306_02085.example11DegRevLex`,
  `Papers.arxiv_2306_02085.example11DegRevLex_X_lt_iff`: exact `degrevlex` order on
  $K[a_1, a_2, a_3, b_1, b_2, b_3, c_1, c_2, c_3]$.
- `Papers.arxiv_2306_02085.example11LeadMonomials`,
  `Papers.arxiv_2306_02085.example11MinorSet`: the 7 `degrevlex` leading monomials from
  `Example 17` and the 7 corresponding maximal minors of $M_1$ and $M_2$.
- `Papers.arxiv_2306_02085.example11_det_M1_leadingTerm_ne_diag`: non-diagonal leading term of
  $\det M_1$.
- `Papers.arxiv_2306_02085.example11PrimeVars`,
  `Papers.arxiv_2306_02085.example11PrimeIdeal`,
  `Papers.arxiv_2306_02085.span_example11LeadMonomials_eq_iInf`,
  `Papers.arxiv_2306_02085.isRadical_span_example11LeadMonomials`: prime decomposition into 6
  codimension-2 coordinate subspaces and radicality.
- `Papers.arxiv_2306_02085.isGroebnerBasis_example11MinorSet`,
  `Papers.arxiv_2306_02085.initialIdeal_degRevLex_resultantIdeal_two_three`,
  `Papers.arxiv_2306_02085.initialIdeal_degRevLex_resultantIdeal_two_three_rat`: exact Gröbner
  basis and `degrevlex` initial ideal of $I_{2,3}$ over any field $K$ and over $\mathbb{Q}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.02085`, Section 4,
lines 403–435).

## Source notes

None.
-/

public section

namespace Papers.arxiv_2306_02085

open MvPolynomial Filter Topology
open scoped Matrix MonomialOrder

/-! ### 1. Variable ordering and `degrevlex` monomial order -/

section MonomialOrderSetup

/-- Bijection between the `9` coefficient variables `CoeffVar 3 2` and `Fin 9` matching the
Macaulay2 order `a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃`: `(i, j) ↦ 3 * j + i`. -/
@[expose]
def example11VarEquiv : CoeffVar 3 2 ≃ Fin 9 where
  toFun p := ⟨3 * p.2.1 + p.1.1, by omega⟩
  invFun k := (⟨k.1 % 3, by omega⟩, ⟨k.1 / 3, by omega⟩)
  left_inv := fun ⟨i, j⟩ ↦ by ext <;> dsimp only <;> omega
  right_inv := fun k ↦ by ext; dsimp only; omega

@[simp]
theorem example11VarEquiv_apply (i j : Fin 3) :
    (example11VarEquiv (i, j)).1 = 3 * j.1 + i.1 :=
  rfl

@[simp]
theorem example11VarEquiv_symm_apply (k : Fin 9) :
    example11VarEquiv.symm k = (⟨k.1 % 3, by omega⟩, ⟨k.1 / 3, by omega⟩) :=
  rfl

/-- The Macaulay2 `degrevlex` monomial order on `CoeffRing K 3 2` with
`a₁ > a₂ > a₃ > b₁ > b₂ > b₃ > c₁ > c₂ > c₃`. -/
noncomputable def example11DegRevLex : MonomialOrder (CoeffVar 3 2) :=
  (TauCeti.MonomialOrder.degRevLex (σ := Fin 9)).comapEquiv example11VarEquiv

theorem example11DegRevLex_def :
    example11DegRevLex =
      (TauCeti.MonomialOrder.degRevLex (σ := Fin 9)).comapEquiv example11VarEquiv := by
  unfold example11DegRevLex; rfl

theorem example11DegRevLex_lt_iff {a b : CoeffVar 3 2 →₀ ℕ} :
    a ≺[example11DegRevLex] b ↔
      a.mapDomain example11VarEquiv ≺[TauCeti.MonomialOrder.degRevLex]
        b.mapDomain example11VarEquiv :=
  MonomialOrder.comapEquiv_lt_iff _ _

theorem example11DegRevLex_le_iff {a b : CoeffVar 3 2 →₀ ℕ} :
    a ≼[example11DegRevLex] b ↔
      a.mapDomain example11VarEquiv ≼[TauCeti.MonomialOrder.degRevLex]
        b.mapDomain example11VarEquiv :=
  MonomialOrder.comapEquiv_le_iff _ _

/-- Single-variable comparison under `example11DegRevLex`: variables with smaller index under
`example11VarEquiv` are strictly larger (`a₁ > a₂ > a₃ > b₁ > b₂ > b₃ > c₁ > c₂ > c₃`). -/
theorem example11DegRevLex_X_lt_iff (u v : CoeffVar 3 2) :
    Finsupp.single u 1 ≺[example11DegRevLex] Finsupp.single v 1 ↔
      example11VarEquiv v < example11VarEquiv u := by
  rw [example11DegRevLex_lt_iff, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
    TauCeti.MonomialOrder.degRevLex_single_lt_iff]

end MonomialOrderSetup

/-! ### 2. The 7 leading monomials and 7 maximal minors of `Example 17` -/

section MinorsAndLeadingTerms

/-- The `7` square-free leading monomials of `I_{2,3}` under `degrevlex` (`Example 17`). -/
noncomputable def example11LeadMonomial (K : Type*) [CommRing K] : Fin 7 → CoeffRing K 3 2
  | 0 => MvPolynomial.X (2, 0) * MvPolynomial.X (1, 1) * MvPolynomial.X (0, 2)
  | 1 => MvPolynomial.X (2, 0) * MvPolynomial.X (1, 1) * MvPolynomial.X (2, 1) *
      MvPolynomial.X (1, 2)
  | 2 => MvPolynomial.X (2, 0) * MvPolynomial.X (0, 1) * MvPolynomial.X (2, 1) *
      MvPolynomial.X (1, 2)
  | 3 => MvPolynomial.X (1, 0) * MvPolynomial.X (0, 1) * MvPolynomial.X (2, 1) *
      MvPolynomial.X (1, 2)
  | 4 => MvPolynomial.X (2, 0) * MvPolynomial.X (0, 1) * MvPolynomial.X (2, 1) *
      MvPolynomial.X (0, 2)
  | 5 => MvPolynomial.X (1, 0) * MvPolynomial.X (0, 1) * MvPolynomial.X (2, 1) *
      MvPolynomial.X (0, 2)
  | 6 => MvPolynomial.X (1, 0) * MvPolynomial.X (0, 1) * MvPolynomial.X (1, 1) *
      MvPolynomial.X (0, 2)

/-- The set of `7` `degrevlex` leading monomials from `Example 17`:
`{a₃ b₂ c₁, a₃ b₂ b₃ c₂, a₃ b₁ b₃ c₂, a₂ b₁ b₃ c₂, a₃ b₁ b₃ c₁, a₂ b₁ b₃ c₁, a₂ b₁ b₂ c₁}`. -/
noncomputable def example11LeadMonomials (K : Type*) [CommRing K] : Set (CoeffRing K 3 2) :=
  Set.range (example11LeadMonomial K)

theorem example11LeadMonomials_def (K : Type*) [CommRing K] :
    example11LeadMonomials K = Set.range (example11LeadMonomial K) := by
  unfold example11LeadMonomials; rfl

theorem example11LeadMonomials_eq (K : Type*) [CommRing K] :
    example11LeadMonomials K =
      { MvPolynomial.X (2, 0) * MvPolynomial.X (1, 1) * MvPolynomial.X (0, 2),
        MvPolynomial.X (2, 0) * MvPolynomial.X (1, 1) * MvPolynomial.X (2, 1) *
          MvPolynomial.X (1, 2),
        MvPolynomial.X (2, 0) * MvPolynomial.X (0, 1) * MvPolynomial.X (2, 1) *
          MvPolynomial.X (1, 2),
        MvPolynomial.X (1, 0) * MvPolynomial.X (0, 1) * MvPolynomial.X (2, 1) *
          MvPolynomial.X (1, 2),
        MvPolynomial.X (2, 0) * MvPolynomial.X (0, 1) * MvPolynomial.X (2, 1) *
          MvPolynomial.X (0, 2),
        MvPolynomial.X (1, 0) * MvPolynomial.X (0, 1) * MvPolynomial.X (2, 1) *
          MvPolynomial.X (0, 2),
        MvPolynomial.X (1, 0) * MvPolynomial.X (0, 1) * MvPolynomial.X (1, 1) *
          MvPolynomial.X (0, 2) } := by
  ext f
  simp only [example11LeadMonomials_def, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [example11LeadMonomial]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩

/-- The `7` maximal minors of `M₁` and `M₂` forming the `degrevlex` Gröbner basis of `I_{2,3}`. -/
noncomputable def example11Minor (K : Type*) [CommRing K] : Fin 7 → CoeffRing K 3 2
  | 0 => maximalMinorPoly K 3 2 1 ![(0, 0), (0, 1), (0, 2)]
  | 1 => maximalMinorPoly K 3 2 2 ![(0, 1), (0, 2), (1, 1), (1, 2)]
  | 2 => maximalMinorPoly K 3 2 2 ![(0, 0), (0, 2), (1, 1), (1, 2)]
  | 3 => maximalMinorPoly K 3 2 2 ![(0, 0), (0, 1), (1, 1), (1, 2)]
  | 4 => maximalMinorPoly K 3 2 2 ![(0, 0), (0, 2), (1, 0), (1, 2)]
  | 5 => maximalMinorPoly K 3 2 2 ![(0, 0), (0, 1), (1, 0), (1, 2)]
  | 6 => maximalMinorPoly K 3 2 2 ![(0, 0), (0, 1), (1, 0), (1, 1)]

/-- The set of `7` maximal minors of `M₁` and `M₂` for `Example 17`. -/
noncomputable def example11MinorSet (K : Type*) [CommRing K] : Set (CoeffRing K 3 2) :=
  Set.range (example11Minor K)

theorem example11MinorSet_def (K : Type*) [CommRing K] :
    example11MinorSet K = Set.range (example11Minor K) := by
  unfold example11MinorSet; rfl

/-- Every minor in `example11MinorSet K` belongs to `maximalMinorSet K 3 2`. -/
theorem example11MinorSet_subset_maximalMinorSet (K : Type*) [CommRing K] :
    example11MinorSet K ⊆ maximalMinorSet K 3 2 := by
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ⟨1, by decide, by decide, ![(0, 0), (0, 1), (0, 2)], rfl⟩
  · exact ⟨2, by decide, by decide, ![(0, 1), (0, 2), (1, 1), (1, 2)], rfl⟩
  · exact ⟨2, by decide, by decide, ![(0, 0), (0, 2), (1, 1), (1, 2)], rfl⟩
  · exact ⟨2, by decide, by decide, ![(0, 0), (0, 1), (1, 1), (1, 2)], rfl⟩
  · exact ⟨2, by decide, by decide, ![(0, 0), (0, 2), (1, 0), (1, 2)], rfl⟩
  · exact ⟨2, by decide, by decide, ![(0, 0), (0, 1), (1, 0), (1, 2)], rfl⟩
  · exact ⟨2, by decide, by decide, ![(0, 0), (0, 1), (1, 0), (1, 1)], rfl⟩

/-- Every minor in `example11MinorSet K` belongs to `resultantIdeal K 3 2`. -/
theorem example11MinorSet_subset_resultantIdeal (K : Type*) [Field K] :
    example11MinorSet K ⊆ resultantIdeal K 3 2 :=
  fun _ hf ↦ maximalMinorIdeal_le_resultantIdeal K (by decide : 1 ≤ 3) (by decide : 1 ≤ 2)
    (Ideal.subset_span (example11MinorSet_subset_maximalMinorSet K hf))

private def entryVar {k : ℕ} (row : Fin (2 + k) → Fin k × Fin 3)
    (r c : Fin (2 + k)) : Option (CoeffVar 3 2) :=
  if h : (row r).1.1 ≤ c.1 ∧ c.1 - (row r).1.1 ≤ 2 then
    some ((row r).2, ⟨c.1 - (row r).1.1, Nat.lt_succ_of_le h.2⟩)
  else none

private def permCount {k : ℕ} (row : Fin (2 + k) → Fin k × Fin 3)
    (σ : Fin (2 + k) → Fin (2 + k)) (idx : Fin 9) : ℕ :=
  (Finset.univ.filter fun c : Fin (2 + k) ↦
    entryVar row (σ c) c = some (example11VarEquiv.symm idx)).card

private def fin9DegRevLexLt (a b : Fin 9 → ℕ) : Bool :=
  let da := ∑ i : Fin 9, a i
  let db := ∑ i : Fin 9, b i
  if da ≠ db then decide (da < db)
  else decide (∃ i : Fin 9, (∀ j : Fin 9, i < j → a j = b j) ∧ b i < a i)

private lemma degRevLex_lt_of_fin9DegRevLexLt {a b : CoeffVar 3 2 →₀ ℕ}
    (h : fin9DegRevLexLt (fun i ↦ a.mapDomain example11VarEquiv i)
      (fun i ↦ b.mapDomain example11VarEquiv i) = true) :
    a ≺[example11DegRevLex] b := by
  rw [example11DegRevLex_lt_iff, TauCeti.MonomialOrder.degRevLex_lt_iff,
    TauCeti.DegRevLex.lt_iff_exists]
  simp only [TauCeti.ofDegRevLex_toDegRevLex]
  set a' := a.mapDomain example11VarEquiv
  set b' := b.mapDomain example11VarEquiv
  have hda : a'.degree = ∑ i : Fin 9, a' i := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset (Finset.subset_univ _) (fun x _ hx ↦ Finsupp.notMem_support_iff.1 hx)
  have hdb : b'.degree = ∑ i : Fin 9, b' i := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset (Finset.subset_univ _) (fun x _ hx ↦ Finsupp.notMem_support_iff.1 hx)
  dsimp only [fin9DegRevLexLt] at h
  split_ifs at h with hne
  · left; rw [hda, hdb]; exact of_decide_eq_true h
  · right; rw [hda, hdb]; exact ⟨not_ne_iff.1 hne, of_decide_eq_true h⟩

private lemma genericCascadingMatrix_eq_entryVar (K : Type*) [CommRing K] {k : ℕ}
    (row : Fin (2 + k) → Fin k × Fin 3) (r c : Fin (2 + k)) :
    genericCascadingMatrix K k 3 2 (row r) c =
      match entryVar row r c with
      | none => 0
      | some v => MvPolynomial.X v := by
  rcases hrow : row r with ⟨blk, poly⟩
  simp only [entryVar, hrow, genericCascadingMatrix_apply]
  split_ifs <;> rfl

private lemma prod_entry_eq_zero_of_isNone (K : Type*) [CommRing K] {k : ℕ}
    (row : Fin (2 + k) → Fin k × Fin 3) (σ : Equiv.Perm (Fin (2 + k)))
    {c₀ : Fin (2 + k)} (hc₀ : (entryVar row (σ c₀) c₀).isNone = true) :
    (∏ c : Fin (2 + k), genericCascadingMatrix K k 3 2 (row (σ c)) c) = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ c₀) ?_
  rw [genericCascadingMatrix_eq_entryVar]
  cases h : entryVar row (σ c₀) c₀
  · rfl
  · simp [h] at hc₀

private lemma prod_monomial_one {ι σ K : Type*} [CommRing K] (s : Finset ι) (f : ι → σ →₀ ℕ) :
    (∏ i ∈ s, MvPolynomial.monomial (f i) (1 : K)) =
      MvPolynomial.monomial (∑ i ∈ s, f i) (1 : K) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
      MvPolynomial.monomial_mul_monomial, mul_one]

private lemma prod_entry_eq_monomial_of_isSome (K : Type*) [CommRing K] {k : ℕ}
    (row : Fin (2 + k) → Fin k × Fin 3) (σ : Equiv.Perm (Fin (2 + k)))
    (hvalid : ∀ c : Fin (2 + k), (entryVar row (σ c) c).isSome = true) :
    (∏ c : Fin (2 + k), genericCascadingMatrix K k 3 2 (row (σ c)) c) =
      MvPolynomial.monomial
        (∑ c : Fin (2 + k), Finsupp.single ((entryVar row (σ c) c).get (hvalid c)) 1) (1 : K) := by
  have hterm : ∀ c : Fin (2 + k),
      genericCascadingMatrix K k 3 2 (row (σ c)) c =
        MvPolynomial.monomial
          (Finsupp.single ((entryVar row (σ c) c).get (hvalid c)) 1) (1 : K) := by
    intro c
    rw [genericCascadingMatrix_eq_entryVar]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hvalid c)
    simp [hv, MvPolynomial.X]
  simp_rw [hterm]
  exact prod_monomial_one Finset.univ _

private lemma mapDomain_permExp_eq_permCount {k : ℕ} (row : Fin (2 + k) → Fin k × Fin 3)
    (σ : Equiv.Perm (Fin (2 + k)))
    (hvalid : ∀ c : Fin (2 + k), (entryVar row (σ c) c).isSome = true) (idx : Fin 9) :
    (∑ c : Fin (2 + k), Finsupp.single ((entryVar row (σ c) c).get (hvalid c)) 1).mapDomain
        example11VarEquiv idx =
      permCount row σ idx := by
  change (Finsupp.mapDomain.addMonoidHom example11VarEquiv
    (∑ c : Fin (2 + k), Finsupp.single ((entryVar row (σ c) c).get (hvalid c)) 1)) idx = _
  rw [map_sum, Finset.sum_apply']
  simp only [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
  rw [permCount, Finset.card_filter]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hvalid c)
  simp only [hv, Option.get_some, Option.some.injEq, Finsupp.single_apply]
  by_cases hc : example11VarEquiv v = idx
  · rw [ite_eq_left_iff.2 (fun h ↦ absurd hc h),
      ite_eq_left_iff.2 (fun h ↦ absurd (example11VarEquiv.eq_symm_apply.2 hc) h)]
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hc),
      ite_eq_right_iff.2 (fun h ↦ absurd (example11VarEquiv.eq_symm_apply.1 h) hc)]

private lemma leadingTerm_maximalMinorPoly_of_unique_max
    (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ}
    (row : Fin (2 + k) → Fin k × Fin 3) (σ₀ : Equiv.Perm (Fin (2 + k)))
    (hσ₀ : ∀ c : Fin (2 + k), (entryVar row (σ₀ c) c).isSome = true)
    (hstrict : ∀ σ : Equiv.Perm (Fin (2 + k)), σ ≠ σ₀ →
      (∃ c : Fin (2 + k), (entryVar row (σ c) c).isNone = true) ∨
        fin9DegRevLexLt (permCount row σ) (permCount row σ₀) = true) :
    example11DegRevLex.leadingTerm (maximalMinorPoly K 3 2 k row) =
      ((Equiv.Perm.sign σ₀ : ℤ) : K) •
        MvPolynomial.monomial
          (∑ c : Fin (2 + k), Finsupp.single ((entryVar row (σ₀ c) c).get (hσ₀ c)) 1) (1 : K) := by
  classical
  let e₀ : CoeffVar 3 2 →₀ ℕ :=
    ∑ c : Fin (2 + k), Finsupp.single ((entryVar row (σ₀ c) c).get (hσ₀ c)) 1
  let sgn : K := ((Equiv.Perm.sign σ₀ : ℤ) : K)
  have hsgn_ne : sgn ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h1 | h1 <;> simp [sgn, h1]
  have hzsmul_mon : ∀ (u : ℤˣ) (e : CoeffVar 3 2 →₀ ℕ),
      u • MvPolynomial.monomial e (1 : K) = MvPolynomial.monomial e ((u : ℤ) : K) := by
    intro u e
    change (u : ℤ) • MvPolynomial.monomial e (1 : K) = _
    rw [zsmul_eq_mul, ← map_intCast (MvPolynomial.C (R := K) (σ := CoeffVar 3 2)),
      MvPolynomial.C_mul_monomial, mul_one]
  have hdet : maximalMinorPoly K 3 2 k row =
      MvPolynomial.monomial e₀ sgn +
        ∑ σ ∈ Finset.univ.erase σ₀,
          Equiv.Perm.sign σ •
            ∏ c : Fin (2 + k), genericCascadingMatrix K k 3 2 (row (σ c)) c := by
    rw [maximalMinorPoly_def, Matrix.det_apply]
    simp only [Matrix.submatrix_apply, id_eq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ₀),
      prod_entry_eq_monomial_of_isSome K row σ₀ hσ₀, hzsmul_mon]
  set rest : CoeffRing K 3 2 :=
    ∑ σ ∈ Finset.univ.erase σ₀,
      Equiv.Perm.sign σ • ∏ c : Fin (2 + k), genericCascadingMatrix K k 3 2 (row (σ c)) c
  have hlt_supp : ∀ e ∈ rest.support, e ≺[example11DegRevLex] e₀ := by
    intro e he
    rcases Finset.mem_biUnion.1 (MvPolynomial.support_sum he) with ⟨σ, hσ_mem, heσ⟩
    have hσ_ne : σ ≠ σ₀ := (Finset.mem_erase.1 hσ_mem).1
    rcases hstrict σ hσ_ne with ⟨c₀, hc₀⟩ | hlt
    · rw [prod_entry_eq_zero_of_isNone K row σ hc₀, smul_zero, MvPolynomial.support_zero] at heσ
      exact absurd heσ (Finset.notMem_empty _)
    · by_cases hvalid : ∀ c : Fin (2 + k), (entryVar row (σ c) c).isSome = true
      · rw [prod_entry_eq_monomial_of_isSome K row σ hvalid, hzsmul_mon] at heσ
        set eσ : CoeffVar 3 2 →₀ ℕ :=
          ∑ c : Fin (2 + k), Finsupp.single ((entryVar row (σ c) c).get (hvalid c)) 1
        have he_eq : e = eσ := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset heσ)
        rw [he_eq]
        refine degRevLex_lt_of_fin9DegRevLexLt ?_
        have ha : (fun i ↦ eσ.mapDomain example11VarEquiv i) = permCount row σ :=
          funext fun i ↦ mapDomain_permExp_eq_permCount row σ hvalid i
        have hb : (fun i ↦ e₀.mapDomain example11VarEquiv i) = permCount row σ₀ :=
          funext fun i ↦ mapDomain_permExp_eq_permCount row σ₀ hσ₀ i
        rwa [ha, hb]
      · push Not at hvalid
        rcases hvalid with ⟨c₀, hc₀⟩
        have hnone : (entryVar row (σ c₀) c₀).isNone = true := by
          cases h : entryVar row (σ c₀) c₀ <;> simp_all
        rw [prod_entry_eq_zero_of_isNone K row σ hnone, smul_zero, MvPolynomial.support_zero] at heσ
        exact absurd heσ (Finset.notMem_empty _)
  have hlt_main : example11DegRevLex.leadingTerm (MvPolynomial.monomial e₀ sgn + rest) =
      MvPolynomial.monomial e₀ sgn := by
    by_cases hrest0 : rest = 0
    · rw [hrest0, add_zero, MonomialOrder.leadingTerm_monomial]
    · have hdeg_rest : example11DegRevLex.degree rest ≺[example11DegRevLex] e₀ :=
        hlt_supp _ (MvPolynomial.mem_support_iff.2
          (example11DegRevLex.leadingCoeff_ne_zero_iff.2 hrest0))
      have hdeg_mon : example11DegRevLex.degree (MvPolynomial.monomial e₀ sgn) = e₀ := by
        rw [example11DegRevLex.degree_monomial]
        simp [hsgn_ne]
      rw [MonomialOrder.leadingTerm_add_of_lt (hdeg_mon.symm ▸ hdeg_rest),
        MonomialOrder.leadingTerm_monomial]
  rw [hdet, hlt_main, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

private def perm3AntiDiag : Equiv.Perm (Fin 3) where
  toFun := ![2, 1, 0]
  invFun := ![2, 1, 0]
  left_inv := by decide
  right_inv := by decide

private def perm4PairSwap : Equiv.Perm (Fin 4) where
  toFun := ![1, 0, 3, 2]
  invFun := ![1, 0, 3, 2]
  left_inv := by decide
  right_inv := by decide

private lemma sign_perm3AntiDiag : Equiv.Perm.sign perm3AntiDiag = -1 := by
  have heq : perm3AntiDiag = Equiv.swap (0 : Fin 3) (2 : Fin 3) := by
    ext c; fin_cases c <;> decide
  rw [heq, Equiv.Perm.sign_swap (by decide)]

private lemma sign_perm4PairSwap : Equiv.Perm.sign perm4PairSwap = 1 := by
  have heq : perm4PairSwap =
      Equiv.swap (0 : Fin 4) (1 : Fin 4) * Equiv.swap (2 : Fin 4) (3 : Fin 4) := by
    ext c; fin_cases c <;> decide
  rw [heq, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
  decide

private def checkPerm3 (row : Fin 3 → Fin 1 × Fin 3) (a b c : Fin 3) : Bool :=
  if a == b || a == c || b == c || (a == 2 && b == 1 && c == 0) then true
  else
    let f : Fin 3 → Fin 3 := ![a, b, c]
    (([0, 1, 2] : List (Fin 3)).any fun col ↦ (entryVar (k := 1) row (f col) col).isNone) ||
      fin9DegRevLexLt (permCount (k := 1) row f) (permCount (k := 1) row ![2, 1, 0])

private def strictMax3Check (row : Fin 3 → Fin 1 × Fin 3) : Bool :=
  let l : List (Fin 3) := [0, 1, 2]
  l.all fun a ↦ l.all fun b ↦ l.all fun c ↦ checkPerm3 row a b c

private def checkPerm4 (row : Fin 4 → Fin 2 × Fin 3) (a b c d : Fin 4) : Bool :=
  if a == b || a == c || a == d || b == c || b == d || c == d ||
      (a == 1 && b == 0 && c == 3 && d == 2) then true
  else
    let f : Fin 4 → Fin 4 := ![a, b, c, d]
    (([0, 1, 2, 3] : List (Fin 4)).any fun col ↦ (entryVar (k := 2) row (f col) col).isNone) ||
      fin9DegRevLexLt (permCount (k := 2) row f) (permCount (k := 2) row ![1, 0, 3, 2])

private def strictMax4Check (row : Fin 4 → Fin 2 × Fin 3) : Bool :=
  let l : List (Fin 4) := [0, 1, 2, 3]
  l.all fun a ↦ l.all fun b ↦ l.all fun c ↦ l.all fun d ↦ checkPerm4 row a b c d

private lemma mem_list_fin3 (x : Fin 3) : x ∈ ([0, 1, 2] : List (Fin 3)) := by
  fin_cases x <;> decide

private lemma mem_list_fin4 (x : Fin 4) : x ∈ ([0, 1, 2, 3] : List (Fin 4)) := by
  fin_cases x <;> decide

private lemma strict_of_strictMax3Check {row : Fin 3 → Fin 1 × Fin 3}
    (h : strictMax3Check row = true) :
    ∀ σ : Equiv.Perm (Fin 3), σ ≠ perm3AntiDiag →
      (∃ c : Fin 3, (entryVar (k := 1) row (σ c) c).isNone = true) ∨
        fin9DegRevLexLt (permCount (k := 1) row σ) (permCount (k :=
          1) row perm3AntiDiag) = true := by
  intro σ hne
  have h1 : checkPerm3 row (σ 0) (σ 1) (σ 2) = true := by
    have ha := List.all_eq_true.1 h (σ 0) (mem_list_fin3 _)
    have hb := List.all_eq_true.1 ha (σ 1) (mem_list_fin3 _)
    exact List.all_eq_true.1 hb (σ 2) (mem_list_fin3 _)
  have hcond : (σ 0 == σ 1 || σ 0 == σ 2 || σ 1 == σ 2 ||
      (σ 0 == 2 && σ 1 == 1 && σ 2 == 0)) = false := by
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff]
    refine ⟨⟨⟨beq_eq_false_iff_ne.2 (σ.injective.ne (by decide)),
        beq_eq_false_iff_ne.2 (σ.injective.ne (by decide))⟩,
      beq_eq_false_iff_ne.2 (σ.injective.ne (by decide))⟩, ?_⟩
    rw [Bool.and_eq_false_iff, Bool.and_eq_false_iff]
    by_cases h0 : σ 0 = 2
    · by_cases h1' : σ 1 = 1
      · right; rw [beq_eq_false_iff_ne]; intro h2
        apply hne; ext c; fin_cases c
        · simpa [perm3AntiDiag] using congrArg Fin.val h0
        · simpa [perm3AntiDiag] using congrArg Fin.val h1'
        · simpa [perm3AntiDiag] using congrArg Fin.val h2
      · left; right; exact beq_eq_false_iff_ne.2 h1'
    · left; left; exact beq_eq_false_iff_ne.2 h0
  dsimp only [checkPerm3] at h1
  rw [hcond] at h1
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, List.any_eq_true] at h1
  have hfun : (![σ 0, σ 1, σ 2] : Fin 3 → Fin 3) = ⇑σ := by funext c; fin_cases c <;> rfl
  rcases h1 with ⟨col, _, hcol⟩ | hlt
  · left; exact ⟨col, by simpa [hfun] using hcol⟩
  · right; simpa [hfun, perm3AntiDiag] using hlt

private lemma strict_of_strictMax4Check {row : Fin 4 → Fin 2 × Fin 3}
    (h : strictMax4Check row = true) :
    ∀ σ : Equiv.Perm (Fin 4), σ ≠ perm4PairSwap →
      (∃ c : Fin 4, (entryVar (k := 2) row (σ c) c).isNone = true) ∨
        fin9DegRevLexLt (permCount (k := 2) row σ) (permCount (k :=
          2) row perm4PairSwap) = true := by
  intro σ hne
  have h1 : checkPerm4 row (σ 0) (σ 1) (σ 2) (σ 3) = true := by
    have ha := List.all_eq_true.1 h (σ 0) (mem_list_fin4 _)
    have hb := List.all_eq_true.1 ha (σ 1) (mem_list_fin4 _)
    have hc := List.all_eq_true.1 hb (σ 2) (mem_list_fin4 _)
    exact List.all_eq_true.1 hc (σ 3) (mem_list_fin4 _)
  have hcond : (σ 0 == σ 1 || σ 0 == σ 2 || σ 0 == σ 3 || σ 1 == σ 2 || σ 1 == σ 3 ||
      σ 2 == σ 3 || (σ 0 == 1 && σ 1 == 0 && σ 2 == 3 && σ 3 == 2)) = false := by
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff,
      Bool.or_eq_false_iff, Bool.or_eq_false_iff]
    refine ⟨⟨⟨⟨⟨⟨beq_eq_false_iff_ne.2 (σ.injective.ne (by decide)),
            beq_eq_false_iff_ne.2 (σ.injective.ne (by decide))⟩,
          beq_eq_false_iff_ne.2 (σ.injective.ne (by decide))⟩,
        beq_eq_false_iff_ne.2 (σ.injective.ne (by decide))⟩,
      beq_eq_false_iff_ne.2 (σ.injective.ne (by decide))⟩,
      beq_eq_false_iff_ne.2 (σ.injective.ne (by decide))⟩, ?_⟩
    rw [Bool.and_eq_false_iff, Bool.and_eq_false_iff, Bool.and_eq_false_iff]
    by_cases h0 : σ 0 = 1
    · by_cases h1' : σ 1 = 0
      · by_cases h2 : σ 2 = 3
        · right; rw [beq_eq_false_iff_ne]; intro h3
          apply hne; ext c; fin_cases c
          · simpa [perm4PairSwap] using congrArg Fin.val h0
          · simpa [perm4PairSwap] using congrArg Fin.val h1'
          · simpa [perm4PairSwap] using congrArg Fin.val h2
          · simpa [perm4PairSwap] using congrArg Fin.val h3
        · left; right; exact beq_eq_false_iff_ne.2 h2
      · left; left; right; exact beq_eq_false_iff_ne.2 h1'
    · left; left; left; exact beq_eq_false_iff_ne.2 h0
  dsimp only [checkPerm4] at h1
  rw [hcond] at h1
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, List.any_eq_true] at h1
  have hfun : (![σ 0, σ 1, σ 2, σ 3] : Fin 4 → Fin 4) = ⇑σ := by funext c; fin_cases c <;> rfl
  rcases h1 with ⟨col, _, hcol⟩ | hlt
  · left; exact ⟨col, by simpa [hfun] using hcol⟩
  · right; simpa [hfun, perm4PairSwap] using hlt

private lemma monomial_sum_fin3 (K : Type*) [CommRing K] (v₀ v₁ v₂ : CoeffVar 3 2) :
    MvPolynomial.monomial
        (Finsupp.single v₀ 1 + Finsupp.single v₁ 1 + Finsupp.single v₂ 1) (1 : K) =
      MvPolynomial.X v₀ * MvPolynomial.X v₁ * MvPolynomial.X v₂ := by
  simp [MvPolynomial.X]

private lemma monomial_sum_fin4 (K : Type*) [CommRing K] (v₀ v₁ v₂ v₃ : CoeffVar 3 2) :
    MvPolynomial.monomial
        (Finsupp.single v₀ 1 + Finsupp.single v₁ 1 + Finsupp.single v₂ 1 + Finsupp.single v₃ 1)
        (1 : K) =
      MvPolynomial.X v₀ * MvPolynomial.X v₁ * MvPolynomial.X v₂ * MvPolynomial.X v₃ := by
  simp [MvPolynomial.X]

private lemma leadingTerm_example11Minor4 (K : Type*) [CommRing K] [Nontrivial K]
    (row : Fin 4 → Fin 2 × Fin 3) (v₀ v₁ v₂ v₃ : CoeffVar 3 2)
    (hvalid : ∀ c : Fin 4, (entryVar (k := 2) row (perm4PairSwap c) c).isSome = true)
    (hcheck : strictMax4Check row = true)
    (hv0 : (entryVar (k := 2) row (perm4PairSwap 0) 0).get (hvalid 0) = v₀)
    (hv1 : (entryVar (k := 2) row (perm4PairSwap 1) 1).get (hvalid 1) = v₁)
    (hv2 : (entryVar (k := 2) row (perm4PairSwap 2) 2).get (hvalid 2) = v₂)
    (hv3 : (entryVar (k := 2) row (perm4PairSwap 3) 3).get (hvalid 3) = v₃) :
    example11DegRevLex.leadingTerm (maximalMinorPoly K 3 2 2 row) =
      MvPolynomial.X v₀ * MvPolynomial.X v₁ * MvPolynomial.X v₂ * MvPolynomial.X v₃ := by
  have h := leadingTerm_maximalMinorPoly_of_unique_max K (k := 2) row perm4PairSwap
    hvalid (strict_of_strictMax4Check hcheck)
  rw [sign_perm4PairSwap] at h
  rw [h]
  simp only [Units.val_one, Int.cast_one, one_smul]
  rw [Fin.sum_univ_four, hv0, hv1, hv2, hv3]
  exact monomial_sum_fin4 K v₀ v₁ v₂ v₃

/-- The `degrevlex` leading term of `det M₁` is `- a₃ b₂ c₁` (and not the diagonal product
`a₁ b₂ c₃`), illustrating the remark introducing `Example 17` (`main.tex` line 403). -/
theorem example11_det_M1_leadingTerm_ne_diag (K : Type*) [CommRing K] [Nontrivial K] :
    example11DegRevLex.leadingTerm (maximalMinorPoly K 3 2 1 ![(0, 0), (0, 1), (0, 2)]) =
        -(MvPolynomial.X (2, 0) * MvPolynomial.X (1, 1) * MvPolynomial.X (0, 2)) ∧
      example11DegRevLex.leadingTerm (maximalMinorPoly K 3 2 1 ![(0, 0), (0, 1), (0, 2)]) ≠
        MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) * MvPolynomial.X (2, 2) := by
  have hlt : example11DegRevLex.leadingTerm (maximalMinorPoly K 3 2 1 ![(0, 0), (0, 1), (0, 2)]) =
      -(MvPolynomial.X (2, 0) * MvPolynomial.X (1, 1) * MvPolynomial.X (0, 2)) := by
    have h := leadingTerm_maximalMinorPoly_of_unique_max K (k := 1) ![(0, 0), (0, 1), (0, 2)]
      perm3AntiDiag (by decide) (strict_of_strictMax3Check (by decide))
    rw [sign_perm3AntiDiag] at h
    rw [h]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul]
    congr 1
    rw [Fin.sum_univ_three]
    have hv0 : (entryVar (k := 1) ![(0, 0), (0, 1), (0, 2)] (perm3AntiDiag 0) 0).get
        (by decide) = (2, 0) := by decide
    have hv1 : (entryVar (k := 1) ![(0, 0), (0, 1), (0, 2)] (perm3AntiDiag 1) 1).get
        (by decide) = (1, 1) := by decide
    have hv2 : (entryVar (k := 1) ![(0, 0), (0, 1), (0, 2)] (perm3AntiDiag 2) 2).get
        (by decide) = (0, 2) := by decide
    rw [hv0, hv1, hv2]
    exact monomial_sum_fin3 K (2, 0) (1, 1) (0, 2)
  refine ⟨hlt, ?_⟩
  rw [hlt]
  intro heq
  have hcoeff := congrArg (fun p : CoeffRing K 3 2 ↦
    p.coeff (Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1 + Finsupp.single (2, 2) 1)) heq
  rw [← monomial_sum_fin3 K (2, 0) (1, 1) (0, 2), ← monomial_sum_fin3 K (0, 0) (1, 1) (2, 2)]
    at hcoeff
  have hne : Finsupp.single ((2 : Fin 3), (0 : Fin 3)) 1 +
      Finsupp.single ((1 : Fin 3), (1 : Fin 3)) 1 +
      Finsupp.single ((0 : Fin 3), (2 : Fin 3)) 1 ≠
      Finsupp.single ((0 : Fin 3), (0 : Fin 3)) 1 +
      Finsupp.single ((1 : Fin 3), (1 : Fin 3)) 1 +
      Finsupp.single ((2 : Fin 3), (2 : Fin 3)) 1 := by
    intro h
    have h0 := DFunLike.congr_fun h ((0 : Fin 3), (0 : Fin 3))
    simp at h0
  simp [MvPolynomial.coeff_monomial, hne] at hcoeff

private lemma leadingTerm_example11Minor_zero (K : Type*) [CommRing K] [Nontrivial K] :
    example11DegRevLex.leadingTerm (example11Minor K 0) = -(example11LeadMonomial K 0) :=
  (example11_det_M1_leadingTerm_ne_diag K).1

private lemma leadingTerm_example11Minor_one (K : Type*) [CommRing K] [Nontrivial K] :
    example11DegRevLex.leadingTerm (example11Minor K 1) = example11LeadMonomial K 1 :=
  leadingTerm_example11Minor4 K _ (2, 0) (1, 1) (2, 1) (1, 2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private lemma leadingTerm_example11Minor_two (K : Type*) [CommRing K] [Nontrivial K] :
    example11DegRevLex.leadingTerm (example11Minor K 2) = example11LeadMonomial K 2 :=
  leadingTerm_example11Minor4 K _ (2, 0) (0, 1) (2, 1) (1, 2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private lemma leadingTerm_example11Minor_three (K : Type*) [CommRing K] [Nontrivial K] :
    example11DegRevLex.leadingTerm (example11Minor K 3) = example11LeadMonomial K 3 :=
  leadingTerm_example11Minor4 K _ (1, 0) (0, 1) (2, 1) (1, 2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private lemma leadingTerm_example11Minor_four (K : Type*) [CommRing K] [Nontrivial K] :
    example11DegRevLex.leadingTerm (example11Minor K 4) = example11LeadMonomial K 4 :=
  leadingTerm_example11Minor4 K _ (2, 0) (0, 1) (2, 1) (0, 2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private lemma leadingTerm_example11Minor_five (K : Type*) [CommRing K] [Nontrivial K] :
    example11DegRevLex.leadingTerm (example11Minor K 5) = example11LeadMonomial K 5 :=
  leadingTerm_example11Minor4 K _ (1, 0) (0, 1) (2, 1) (0, 2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private lemma leadingTerm_example11Minor_six (K : Type*) [CommRing K] [Nontrivial K] :
    example11DegRevLex.leadingTerm (example11Minor K 6) = example11LeadMonomial K 6 :=
  leadingTerm_example11Minor4 K _ (1, 0) (0, 1) (1, 1) (0, 2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- The ideal generated by the `degrevlex` leading terms of the `7` minors in `example11MinorSet K`
equals `Ideal.span (example11LeadMonomials K)`. -/
theorem span_leadingTerm_example11MinorSet_eq (K : Type*) [CommRing K] [Nontrivial K] :
    Ideal.span (example11DegRevLex.leadingTerm '' example11MinorSet K) =
      Ideal.span (example11LeadMonomials K) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    fin_cases i
    · change example11DegRevLex.leadingTerm (example11Minor K 0) ∈ _
      rw [leadingTerm_example11Minor_zero]
      exact Submodule.neg_mem _ (Ideal.subset_span ⟨0, rfl⟩)
    · change example11DegRevLex.leadingTerm (example11Minor K 1) ∈ _
      rw [leadingTerm_example11Minor_one]; exact Ideal.subset_span ⟨1, rfl⟩
    · change example11DegRevLex.leadingTerm (example11Minor K 2) ∈ _
      rw [leadingTerm_example11Minor_two]; exact Ideal.subset_span ⟨2, rfl⟩
    · change example11DegRevLex.leadingTerm (example11Minor K 3) ∈ _
      rw [leadingTerm_example11Minor_three]; exact Ideal.subset_span ⟨3, rfl⟩
    · change example11DegRevLex.leadingTerm (example11Minor K 4) ∈ _
      rw [leadingTerm_example11Minor_four]; exact Ideal.subset_span ⟨4, rfl⟩
    · change example11DegRevLex.leadingTerm (example11Minor K 5) ∈ _
      rw [leadingTerm_example11Minor_five]; exact Ideal.subset_span ⟨5, rfl⟩
    · change example11DegRevLex.leadingTerm (example11Minor K 6) ∈ _
      rw [leadingTerm_example11Minor_six]; exact Ideal.subset_span ⟨6, rfl⟩
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change example11LeadMonomial K 0 ∈ _
      have hmem : -(example11LeadMonomial K 0) ∈
          Ideal.span (example11DegRevLex.leadingTerm '' example11MinorSet K) := by
        rw [← leadingTerm_example11Minor_zero K]
        exact Ideal.subset_span ⟨example11Minor K 0, ⟨0, rfl⟩, rfl⟩
      simpa using Submodule.neg_mem _ hmem
    · change example11LeadMonomial K 1 ∈ _
      rw [← leadingTerm_example11Minor_one K]
      exact Ideal.subset_span ⟨example11Minor K 1, ⟨1, rfl⟩, rfl⟩
    · change example11LeadMonomial K 2 ∈ _
      rw [← leadingTerm_example11Minor_two K]
      exact Ideal.subset_span ⟨example11Minor K 2, ⟨2, rfl⟩, rfl⟩
    · change example11LeadMonomial K 3 ∈ _
      rw [← leadingTerm_example11Minor_three K]
      exact Ideal.subset_span ⟨example11Minor K 3, ⟨3, rfl⟩, rfl⟩
    · change example11LeadMonomial K 4 ∈ _
      rw [← leadingTerm_example11Minor_four K]
      exact Ideal.subset_span ⟨example11Minor K 4, ⟨4, rfl⟩, rfl⟩
    · change example11LeadMonomial K 5 ∈ _
      rw [← leadingTerm_example11Minor_five K]
      exact Ideal.subset_span ⟨example11Minor K 5, ⟨5, rfl⟩, rfl⟩
    · change example11LeadMonomial K 6 ∈ _
      rw [← leadingTerm_example11Minor_six K]
      exact Ideal.subset_span ⟨example11Minor K 6, ⟨6, rfl⟩, rfl⟩

end MinorsAndLeadingTerms

/-! ### 3. Prime decomposition and radicality of the `degrevlex` initial ideal -/

section PrimeDecomposition

/-- The `6` codimension-`2` variable sets defining the minimal primes of
`Ideal.span (example11LeadMonomials K)`:
`{a₂, a₃}`, `{c₁, c₂}`, `{a₃, b₁}`, `{b₂, b₃}`, `{b₁, b₂}`, `{b₃, c₁}`. -/
@[expose]
def example11PrimeVars : Fin 6 → Finset (CoeffVar 3 2)
  | 0 => {(1, 0), (2, 0)}
  | 1 => {(0, 2), (1, 2)}
  | 2 => {(2, 0), (0, 1)}
  | 3 => {(1, 1), (2, 1)}
  | 4 => {(0, 1), (1, 1)}
  | 5 => {(2, 1), (0, 2)}

/-- Each minimal prime variable set in `example11PrimeVars` has cardinality `2`. -/
theorem card_example11PrimeVars (r : Fin 6) : (example11PrimeVars r).card = 2 := by
  fin_cases r <;> decide

/-- The `6` codimension-`2` coordinate-subspace prime ideals in the prime decomposition of the
`degrevlex` initial ideal of `I_{2,3}`. -/
noncomputable def example11PrimeIdeal (K : Type*) [CommRing K] (r : Fin 6) :
    Ideal (CoeffRing K 3 2) :=
  Ideal.span (MvPolynomial.X '' (example11PrimeVars r : Set (CoeffVar 3 2)))

theorem example11PrimeIdeal_def (K : Type*) [CommRing K] (r : Fin 6) :
    example11PrimeIdeal K r =
      Ideal.span (MvPolynomial.X '' (example11PrimeVars r : Set (CoeffVar 3 2))) := by
  unfold example11PrimeIdeal; rfl

private noncomputable def example11LeadExp : Fin 7 → CoeffVar 3 2 →₀ ℕ
  | 0 => Finsupp.single (2, 0) 1 + Finsupp.single (1, 1) 1 + Finsupp.single (0, 2) 1
  | 1 => Finsupp.single (2, 0) 1 + Finsupp.single (1, 1) 1 + Finsupp.single (2, 1) 1 +
      Finsupp.single (1, 2) 1
  | 2 => Finsupp.single (2, 0) 1 + Finsupp.single (0, 1) 1 + Finsupp.single (2, 1) 1 +
      Finsupp.single (1, 2) 1
  | 3 => Finsupp.single (1, 0) 1 + Finsupp.single (0, 1) 1 + Finsupp.single (2, 1) 1 +
      Finsupp.single (1, 2) 1
  | 4 => Finsupp.single (2, 0) 1 + Finsupp.single (0, 1) 1 + Finsupp.single (2, 1) 1 +
      Finsupp.single (0, 2) 1
  | 5 => Finsupp.single (1, 0) 1 + Finsupp.single (0, 1) 1 + Finsupp.single (2, 1) 1 +
      Finsupp.single (0, 2) 1
  | 6 => Finsupp.single (1, 0) 1 + Finsupp.single (0, 1) 1 + Finsupp.single (1, 1) 1 +
      Finsupp.single (0, 2) 1

private lemma example11LeadMonomial_eq_monomial (K : Type*) [CommRing K] (i : Fin 7) :
    example11LeadMonomial K i = MvPolynomial.monomial (example11LeadExp i) (1 : K) := by
  fin_cases i
  · exact (monomial_sum_fin3 K (2, 0) (1, 1) (0, 2)).symm
  · exact (monomial_sum_fin4 K (2, 0) (1, 1) (2, 1) (1, 2)).symm
  · exact (monomial_sum_fin4 K (2, 0) (0, 1) (2, 1) (1, 2)).symm
  · exact (monomial_sum_fin4 K (1, 0) (0, 1) (2, 1) (1, 2)).symm
  · exact (monomial_sum_fin4 K (2, 0) (0, 1) (2, 1) (0, 2)).symm
  · exact (monomial_sum_fin4 K (1, 0) (0, 1) (2, 1) (0, 2)).symm
  · exact (monomial_sum_fin4 K (1, 0) (0, 1) (1, 1) (0, 2)).symm

private lemma mem_example11PrimeIdeal_iff (K : Type*) [Field K] (r : Fin 6)
    (f : CoeffRing K 3 2) :
    f ∈ example11PrimeIdeal K r ↔
      ∀ e ∈ f.support, ∃ v ∈ example11PrimeVars r, 1 ≤ e v := by
  have hset : (MvPolynomial.X '' (example11PrimeVars r : Set (CoeffVar 3 2)) :
        Set (CoeffRing K 3 2)) =
      (fun m : CoeffVar 3 2 →₀ ℕ ↦ MvPolynomial.monomial m (1 : K)) ''
        ((fun p : CoeffVar 3 2 ↦ Finsupp.single p 1) ''
          (example11PrimeVars r : Set (CoeffVar 3 2))) := by
    ext g
    simp [MvPolynomial.X]
  rw [example11PrimeIdeal_def, hset, MvPolynomial.mem_ideal_span_monomial_image]
  simp only [Set.mem_image, SetLike.mem_coe, exists_exists_and_eq_and, Finsupp.single_le_iff]

private lemma mem_example11PrimeIdeal_monomial_iff (K : Type*) [Field K] (r : Fin 6)
    (e : CoeffVar 3 2 →₀ ℕ) :
    MvPolynomial.monomial e (1 : K) ∈ example11PrimeIdeal K r ↔
      ∃ v ∈ example11PrimeVars r, 1 ≤ e v := by
  classical
  rw [mem_example11PrimeIdeal_iff, MvPolynomial.support_monomial]
  simp

private lemma isPrime_example11PrimeIdeal (K : Type*) [Field K] (r : Fin 6) :
    (example11PrimeIdeal K r).IsPrime := by
  classical
  let φ : CoeffRing K 3 2 →+* CoeffRing K 3 2 :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun v ↦ if v ∈ example11PrimeVars r then 0 else MvPolynomial.X v)
  have hmon_zero : ∀ (d : CoeffVar 3 2 →₀ ℕ) (c : K),
      (∃ v ∈ example11PrimeVars r, 1 ≤ d v) → φ (MvPolynomial.monomial d c) = 0 := by
    rintro d c ⟨v, hvr, hdv⟩
    rw [MvPolynomial.eval₂Hom_monomial]
    have hprod0 : d.prod (fun w k ↦ (if w ∈ example11PrimeVars r then (0 : CoeffRing K 3 2)
        else MvPolynomial.X w) ^ k) = 0 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_zero (i := v) (Finsupp.mem_support_iff.2 (by omega)) ?_
      rw [ite_eq_left_iff.2 (fun h ↦ absurd hvr h), zero_pow (by omega : d v ≠ 0)]
    rw [hprod0, mul_zero]
  have hmon_self : ∀ (d : CoeffVar 3 2 →₀ ℕ) (c : K),
      (∀ v ∈ example11PrimeVars r, d v < 1) →
      φ (MvPolynomial.monomial d c) = MvPolynomial.monomial d c := by
    intro d c hnone
    rw [MvPolynomial.eval₂Hom_monomial, MvPolynomial.monomial_eq]
    congr 1
    refine Finsupp.prod_congr fun v hv ↦ ?_
    have hnot : v ∉ example11PrimeVars r := by
      intro hvr
      have hlt := hnone v hvr
      have hpos : 0 < d v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv)
      omega
    simp [hnot]
  have hker : RingHom.ker φ = example11PrimeIdeal K r := by
    ext f
    rw [RingHom.mem_ker, mem_example11PrimeIdeal_iff]
    constructor
    · intro hf e he
      by_contra hnone
      push Not at hnone
      have hcoef : (φ f).coeff e = f.coeff e := by
        conv_lhs => rw [MvPolynomial.as_sum f]
        rw [map_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single e]
        · rw [hmon_self e (f.coeff e) hnone, MvPolynomial.coeff_monomial]
          simp
        · intro d _ hde
          by_cases hd_hit : ∃ v ∈ example11PrimeVars r, 1 ≤ d v
          · rw [hmon_zero d (f.coeff d) hd_hit]; simp
          · push Not at hd_hit
            rw [hmon_self d (f.coeff d) hd_hit, MvPolynomial.coeff_monomial]
            simp [hde]
        · intro hnot; exact absurd he hnot
      rw [hf] at hcoef
      simp only [AddMonoidAlgebra.coeff_zero] at hcoef
      exact (MvPolynomial.mem_support_iff.1 he) hcoef.symm
    · intro hsupp
      rw [MvPolynomial.as_sum f, map_sum]
      exact Finset.sum_eq_zero fun e he ↦ hmon_zero e (f.coeff e) (hsupp e he)
  rw [← hker]
  exact RingHom.ker_isPrime φ

private lemma exists_leadExp_le_of_hits_primes (e : CoeffVar 3 2 →₀ ℕ)
    (h : ∀ r : Fin 6, ∃ v ∈ example11PrimeVars r, 1 ≤ e v) :
    ∃ i : Fin 7, example11LeadExp i ≤ e := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have h3 := h 3; have h4 := h 4; have h5 := h 5
  simp only [example11PrimeVars, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
    exists_eq_left] at h0 h1 h2 h3 h4 h5
  have hle3 : ∀ (u v w : CoeffVar 3 2), u ≠ v → u ≠ w → v ≠ w →
      1 ≤ e u → 1 ≤ e v → 1 ≤ e w →
      Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 ≤ e := by
    intro u v w huv huw hvw hu hv hw x
    by_cases hxu : x = u
    · subst hxu; simp [Ne.symm huv, Ne.symm huw, hu]
    · by_cases hxv : x = v
      · subst hxv; simp [huv, Ne.symm hvw, hv]
      · by_cases hxw : x = w
        · subst hxw; simp [huw, hvw, hw]
        · simp [hxu, hxv, hxw]
  have hle4 : ∀ (u v w z : CoeffVar 3 2),
      u ≠ v → u ≠ w → u ≠ z → v ≠ w → v ≠ z → w ≠ z →
      1 ≤ e u → 1 ≤ e v → 1 ≤ e w → 1 ≤ e z →
      Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 + Finsupp.single z 1 ≤ e := by
    intro u v w z huv huw huz hvw hvz hwz hu hv hw hz x
    by_cases hxu : x = u
    · subst hxu; simp [Ne.symm huv, Ne.symm huw, Ne.symm huz, hu]
    · by_cases hxv : x = v
      · subst hxv; simp [huv, Ne.symm hvw, Ne.symm hvz, hv]
      · by_cases hxw : x = w
        · subst hxw; simp [huw, hvw, Ne.symm hwz, hw]
        · by_cases hxz : x = z
          · subst hxz; simp [huz, hvz, hwz, hz]
          · simp [hxu, hxv, hxw, hxz]
  by_cases hb3 : 1 ≤ e (2, 1)
  · rcases h1 with hc1 | hc2
    · rcases h0 with ha2 | ha3
      · rcases h2 with ha3' | hb1
        · rcases h4 with hb1' | hb2
          · exact ⟨4, hle4 _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) ha3' hb1' hb3 hc1⟩
          · exact ⟨0, hle3 _ _ _ (by decide) (by decide) (by decide) ha3' hb2 hc1⟩
        · exact ⟨5, hle4 _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) ha2 hb1 hb3 hc1⟩
      · rcases h4 with hb1 | hb2
        · exact ⟨4, hle4 _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) ha3 hb1 hb3 hc1⟩
        · exact ⟨0, hle3 _ _ _ (by decide) (by decide) (by decide) ha3 hb2 hc1⟩
    · rcases h0 with ha2 | ha3
      · rcases h2 with ha3' | hb1
        · rcases h4 with hb1' | hb2
          · exact ⟨2, hle4 _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) ha3' hb1' hb3 hc2⟩
          · exact ⟨1, hle4 _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) ha3' hb2 hb3 hc2⟩
        · exact ⟨3, hle4 _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) ha2 hb1 hb3 hc2⟩
      · rcases h4 with hb1 | hb2
        · exact ⟨2, hle4 _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) ha3 hb1 hb3 hc2⟩
        · exact ⟨1, hle4 _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) ha3 hb2 hb3 hc2⟩
  · have hc1 : 1 ≤ e (0, 2) := h5.resolve_left hb3
    have hb2 : 1 ≤ e (1, 1) := h3.resolve_right hb3
    rcases h0 with ha2 | ha3
    · rcases h2 with ha3' | hb1
      · exact ⟨0, hle3 _ _ _ (by decide) (by decide) (by decide) ha3' hb2 hc1⟩
      · exact ⟨6, hle4 _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) ha2 hb1 hb2 hc1⟩
    · exact ⟨0, hle3 _ _ _ (by decide) (by decide) (by decide) ha3 hb2 hc1⟩

/-- Prime decomposition of `Ideal.span (example11LeadMonomials K)` as the intersection of `6`
codimension-`2` coordinate-subspace prime ideals. -/
theorem span_example11LeadMonomials_eq_iInf (K : Type*) [Field K] :
    Ideal.span (example11LeadMonomials K) = ⨅ r : Fin 6, example11PrimeIdeal K r := by
  have hset : example11LeadMonomials K =
      (fun e : CoeffVar 3 2 →₀ ℕ ↦ MvPolynomial.monomial e (1 : K)) ''
        Set.range example11LeadExp := by
    ext g
    simp only [example11LeadMonomials_def, Set.mem_range, Set.mem_image, exists_exists_eq_and]
    exact exists_congr fun i ↦ by rw [example11LeadMonomial_eq_monomial]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_iInf]
    intro r
    rw [example11LeadMonomial_eq_monomial, mem_example11PrimeIdeal_monomial_iff]
    fin_cases i <;> fin_cases r <;> dsimp only
    all_goals solve
      | (refine ⟨(2, 0), ?_, ?_⟩; decide; simp [example11LeadExp])
      | (refine ⟨(1, 0), ?_, ?_⟩; decide; simp [example11LeadExp])
      | (refine ⟨(0, 1), ?_, ?_⟩; decide; simp [example11LeadExp])
      | (refine ⟨(1, 1), ?_, ?_⟩; decide; simp [example11LeadExp])
      | (refine ⟨(2, 1), ?_, ?_⟩; decide; simp [example11LeadExp])
      | (refine ⟨(0, 2), ?_, ?_⟩; decide; simp [example11LeadExp])
      | (refine ⟨(1, 2), ?_, ?_⟩; decide; simp [example11LeadExp])
  · intro f hf
    rw [hset, MvPolynomial.mem_ideal_span_monomial_image]
    intro e he
    have hhits : ∀ r : Fin 6, ∃ v ∈ example11PrimeVars r, 1 ≤ e v := fun r ↦
      (mem_example11PrimeIdeal_iff K r f).1 (Ideal.mem_iInf.1 hf r) e he
    obtain ⟨i, hi⟩ := exists_leadExp_le_of_hits_primes e hhits
    exact ⟨example11LeadExp i, ⟨i, rfl⟩, hi⟩

/-- The `degrevlex` initial ideal `Ideal.span (example11LeadMonomials K)` is radical
(square-free). -/
theorem isRadical_span_example11LeadMonomials (K : Type*) [Field K] :
    (Ideal.span (example11LeadMonomials K)).IsRadical := by
  rw [span_example11LeadMonomials_eq_iInf]
  intro f ⟨n, hn⟩
  rw [Ideal.mem_iInf] at hn ⊢
  intro r
  exact (isPrime_example11PrimeIdeal K r).mem_of_pow_mem n (hn r)

end PrimeDecomposition

/-! ### 4. Gröbner basis and exact `degrevlex` initial ideal of `I_{2,3}` -/

section GroebnerBasisDegRevLex

private lemma leadingTerm_smul_monomial_mul_ord {σ K : Type*} [Field K]
    (ord : MonomialOrder σ) {g p : MvPolynomial σ K} {u : σ →₀ ℕ}
    (hp0 : p ≠ 0) (hu : ord.degree g = ord.degree p + u) :
    ord.leadingTerm ((ord.leadingCoeff g / ord.leadingCoeff p) •
      (MvPolynomial.monomial u 1 * p)) = ord.leadingTerm g := by
  have hcp0 : ord.leadingCoeff p ≠ 0 := ord.leadingCoeff_ne_zero_iff.2 hp0
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  simp only [MonomialOrder.leadingTerm_mul, MonomialOrder.leadingTerm_C,
    MonomialOrder.leadingTerm_monomial]
  unfold MonomialOrder.leadingTerm
  rw [← mul_assoc, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial,
    add_comm u (ord.degree p), ← hu, mul_one, div_mul_cancel₀ (ord.leadingCoeff g) hcp0]

private lemma degree_ne_zero_of_sub_leadingTerm_ne_zero {σ K : Type*} [CommRing K]
    (ord : MonomialOrder σ) {g : MvPolynomial σ K} (hg : g - ord.leadingTerm g ≠ 0) :
    ord.degree g ≠ 0 := by
  classical
  intro h0
  apply hg
  ext a
  by_cases ha0 : a = 0
  · subst ha0
    simp [MonomialOrder.leadingTerm, MonomialOrder.leadingCoeff, h0]
  · have ha_not : a ∉ g.support := by
      intro ha
      have hle : ord.toSyn a ≤ ord.toSyn 0 := by
        simpa [h0] using ord.le_degree ha
      exact ha0 (ord.toSyn.injective (le_antisymm hle (by simp)))
    rw [MvPolynomial.notMem_support_iff] at ha_not
    rw [MvPolynomial.coeff_sub, MonomialOrder.leadingTerm, h0, MvPolynomial.monomial_zero',
      ha_not, MvPolynomial.coeff_C, ite_eq_right_iff.2 (fun h ↦ absurd h.symm ha0), sub_self]
    simp

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma finrank_gradedQuotient_le_standard_monomials_ord
    (K : Type*) [Field K] (ord : MonomialOrder (CoeffVar 3 2))
    (I : Ideal (CoeffRing K 3 2))
    (hI_hom : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (CoeffVar 3 2) K))
    (m : ℕ)
    [DecidablePred (fun e : CoeffVar 3 2 →₀ ℕ ↦
      ∀ g ∈ (I : Set (CoeffRing K 3 2)), g ≠ 0 → ¬ ord.degree g ≤ e)] :
    MvPolynomial.hilbertFunction I m ≤
      (((Finset.univ : Finset (CoeffVar 3 2)).finsuppAntidiag m).filter
        (fun e ↦ ∀ g ∈ (I : Set (CoeffRing K 3 2)), g ≠ 0 → ¬ ord.degree g ≤ e)).card := by
  let B : Finset (CoeffVar 3 2 →₀ ℕ) :=
    ((Finset.univ : Finset (CoeffVar 3 2)).finsuppAntidiag m).filter
      (fun e ↦ ∀ g ∈ (I : Set (CoeffRing K 3 2)), g ≠ 0 → ¬ ord.degree g ≤ e)
  have hB_deg : ∀ e : B, e.1.degree = m := by
    intro e
    have hsum := (Finset.mem_finsuppAntidiag.1 (Finset.mem_filter.1 e.2).1).1
    rw [Finsupp.degree_apply,
      Finset.sum_subset (Finset.subset_univ _) (fun x _ hx ↦ Finsupp.notMem_support_iff.1 hx)]
    exact hsum
  let elemI : B → MvPolynomial.GradedQuotient I m := fun e ↦
    Submodule.Quotient.mk ⟨MvPolynomial.monomial e.1 1,
      MvPolynomial.isHomogeneous_monomial 1 (hB_deg e)⟩
  have hspan : Submodule.span K (Set.range elemI) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨⟨f, hf_hom⟩, rfl⟩ :=
      Submodule.Quotient.mk_surjective (p := MvPolynomial.idealHomogeneousSubmodule I m) x
    have hf_deg : f.IsHomogeneous m := (MvPolynomial.mem_homogeneousSubmodule m f).1 hf_hom
    have hwf : ∀ (s : WithBot ord.syn) (g : CoeffRing K 3 2)
        (hg_hom : g.IsHomogeneous m), ord.toWithBotSyn (ord.withBotDegree g) = s →
        Submodule.Quotient.mk (⟨g, (MvPolynomial.mem_homogeneousSubmodule m g).2 hg_hom⟩ :
          MvPolynomial.homogeneousSubmodule (CoeffVar 3 2) K m) ∈
          Submodule.span K (Set.range elemI) := by
      intro s g hg_hom hg_s
      induction s using WellFoundedLT.induction generalizing g with
      | ind s ih =>
        by_cases hg0 : g = 0
        · subst hg0
          exact Submodule.zero_mem _
        · let e := ord.degree g
          let c := ord.leadingCoeff g
          have hc0 : c ≠ 0 := MonomialOrder.leadingCoeff_ne_zero_iff.2 hg0
          have he_deg : e.degree = m := by
            rw [Finsupp.degree_eq_weight_one]
            exact hg_hom hc0
          by_cases hdiv : ∃ p ∈ (I : Set (CoeffRing K 3 2)), p ≠ 0 ∧ ord.degree p ≤ e
          · obtain ⟨p, hpI, hp0, hp_le⟩ := hdiv
            obtain ⟨u, hu⟩ := exists_add_of_le hp_le
            let h := (c / ord.leadingCoeff p) • (MvPolynomial.monomial u 1 * p)
            have hh_mem : h ∈ I :=
              (I.restrictScalars K).smul_mem _ (I.mul_mem_left _ hpI)
            let g' := MvPolynomial.homogeneousComponent m (g - h)
            have hg'_hom : g'.IsHomogeneous m := MvPolynomial.homogeneousComponent_isHomogeneous m _
            have hdiff_mem : g - g' ∈ I := by
              have hcomp_g : MvPolynomial.homogeneousComponent m g = g :=
                MvPolynomial.homogeneousComponent_eq_self hg_hom
              have heq : g - g' = MvPolynomial.homogeneousComponent m h := by
                simp only [g', map_sub, hcomp_g, sub_sub_cancel]
              have hmem :
                  ((DirectSum.Decomposition.decompose' h m :
                    MvPolynomial.homogeneousSubmodule (CoeffVar 3 2) K m) : CoeffRing K 3 2) ∈ I :=
                hI_hom m hh_mem
              rw [MvPolynomial.decomposition.decompose'_apply (σ := CoeffVar 3 2) (R := K)] at hmem
              rwa [heq]
            have hquot_eq : Submodule.Quotient.mk
                (p := MvPolynomial.idealHomogeneousSubmodule I m)
                (⟨g, (MvPolynomial.mem_homogeneousSubmodule m g).2 hg_hom⟩ :
                  MvPolynomial.homogeneousSubmodule (CoeffVar 3 2) K m) =
                Submodule.Quotient.mk
                  (p := MvPolynomial.idealHomogeneousSubmodule I m)
                  (⟨g', (MvPolynomial.mem_homogeneousSubmodule m g').2 hg'_hom⟩ :
                    MvPolynomial.homogeneousSubmodule (CoeffVar 3 2) K m) := by
              rw [Submodule.Quotient.eq]
              exact (MvPolynomial.mem_idealHomogeneousSubmodule_iff I m _).2 hdiff_mem
            rw [hquot_eq]
            refine ih (ord.toWithBotSyn (ord.withBotDegree g')) ?_ g' hg'_hom rfl
            rw [← hg_s]
            by_cases hg'0 : g' = 0
            · rw [hg'0, MonomialOrder.withBotDegree_zero, MonomialOrder.toWithBotSyn_apply_bot,
                (ord.withBotDegree_eq_coe_degree_iff g).2 hg0,
                MonomialOrder.toWithBotSyn_apply_coe]
              exact WithBot.bot_lt_coe _
            · rw [(ord.withBotDegree_eq_coe_degree_iff g').2 hg'0,
                (ord.withBotDegree_eq_coe_degree_iff g).2 hg0,
                MonomialOrder.toWithBotSyn_apply_coe, MonomialOrder.toWithBotSyn_apply_coe,
                WithBot.coe_lt_coe]
              have hdeg'_supp : ord.degree g' ∈ g'.support :=
                MvPolynomial.mem_support_iff.2 (ord.leadingCoeff_ne_zero_iff.2 hg'0)
              have hdeg'_gh : ord.degree g' ∈ (g - h).support := by
                rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent]
                  at hdeg'_supp
                split_ifs at hdeg'_supp
                · exact MvPolynomial.mem_support_iff.2 hdeg'_supp
                · exact absurd rfl hdeg'_supp
              have hlt_term : ord.leadingTerm h = ord.leadingTerm g :=
                leadingTerm_smul_monomial_mul_ord ord hp0 hu
              have hsub_eq : g - h = (g - ord.leadingTerm g) - (h - ord.leadingTerm h) := by
                rw [hlt_term]; abel
              have hgh_ne : g - h ≠ 0 := by
                intro h0
                rw [h0, MvPolynomial.support_zero] at hdeg'_gh
                exact Finset.notMem_empty _ hdeg'_gh
              have hdeg_e0 : ord.degree g ≠ 0 := by
                by_cases h1 : g - ord.leadingTerm g = 0
                · have h2 : h - ord.leadingTerm h ≠ 0 := by
                    intro h2; rw [h1, h2, sub_self] at hsub_eq; exact hgh_ne hsub_eq
                  have hh_deg := congrArg ord.degree hlt_term
                  simp only [MonomialOrder.degree_leadingTerm] at hh_deg
                  rw [← hh_deg]
                  exact degree_ne_zero_of_sub_leadingTerm_ne_zero ord h2
                · exact degree_ne_zero_of_sub_leadingTerm_ne_zero ord h1
              have hh_deg_eq : ord.degree h = ord.degree g := by
                have := congrArg ord.degree hlt_term
                simpa [MonomialOrder.degree_leadingTerm] using this
              have hlt1 : ord.degree (g - ord.leadingTerm g) ≺[ord] ord.degree g :=
                (ord.degree_sub_leadingTerm_lt_iff).2 hdeg_e0
              have hlt2 : ord.degree (h - ord.leadingTerm h) ≺[ord] ord.degree g := by
                rw [← hh_deg_eq]
                exact (ord.degree_sub_leadingTerm_lt_iff).2 (hh_deg_eq ▸ hdeg_e0)
              exact lt_of_le_of_lt (ord.le_degree hdeg'_gh)
                (hsub_eq ▸ lt_of_le_of_lt ord.degree_sub_le (max_lt hlt1 hlt2))
          · have heB : e ∈ B := by
              have he_sum : Finset.univ.sum e = m := by
                rw [← he_deg, Finsupp.degree_apply]
                exact (Finset.sum_subset (Finset.subset_univ _)
                  (fun x _ hx ↦ Finsupp.notMem_support_iff.1 hx)).symm
              exact Finset.mem_filter.2
                ⟨Finset.mem_finsuppAntidiag.2 ⟨he_sum, fun _ _ ↦ Finset.mem_univ _⟩,
                  by push Not at hdiv; exact hdiv⟩
            let g' := g - MvPolynomial.monomial e c
            have hg'_hom : g'.IsHomogeneous m :=
              hg_hom.sub (MvPolynomial.isHomogeneous_monomial c he_deg)
            have hquot_eq : Submodule.Quotient.mk
                (⟨g, (MvPolynomial.mem_homogeneousSubmodule m g).2 hg_hom⟩ :
                  MvPolynomial.homogeneousSubmodule (CoeffVar 3 2) K m) =
                c • elemI ⟨e, heB⟩ +
                  Submodule.Quotient.mk
                    (⟨g', (MvPolynomial.mem_homogeneousSubmodule m g').2 hg'_hom⟩ :
                      MvPolynomial.homogeneousSubmodule (CoeffVar 3 2) K m) := by
              rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
              congr 1; ext; simp [g', MvPolynomial.smul_monomial]
            rw [hquot_eq]
            refine Submodule.add_mem _
              (Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨e, heB⟩, rfl⟩))
              (ih (ord.toWithBotSyn (ord.withBotDegree g')) ?_ g' hg'_hom rfl)
            rw [← hg_s]
            by_cases hg'0 : g' = 0
            · rw [hg'0, MonomialOrder.withBotDegree_zero, MonomialOrder.toWithBotSyn_apply_bot,
                (ord.withBotDegree_eq_coe_degree_iff g).2 hg0,
                MonomialOrder.toWithBotSyn_apply_coe]
              exact WithBot.bot_lt_coe _
            · rw [(ord.withBotDegree_eq_coe_degree_iff g').2 hg'0,
                (ord.withBotDegree_eq_coe_degree_iff g).2 hg0,
                MonomialOrder.toWithBotSyn_apply_coe, MonomialOrder.toWithBotSyn_apply_coe,
                WithBot.coe_lt_coe]
              exact (ord.degree_sub_leadingTerm_lt_iff).2
                (degree_ne_zero_of_sub_leadingTerm_ne_zero ord hg'0)
    exact hwf (ord.toWithBotSyn (ord.withBotDegree f)) f hf_deg rfl
  rw [MvPolynomial.hilbertFunction_def]
  calc Module.finrank K (MvPolynomial.GradedQuotient I m)
      = Module.finrank K (⊤ : Submodule K (MvPolynomial.GradedQuotient I m)) :=
        (finrank_top K (MvPolynomial.GradedQuotient I m)).symm
    _ = Module.finrank K (Submodule.span K (Set.range elemI)) := by rw [hspan]
    _ ≤ Fintype.card B := finrank_range_le_card _
    _ = B.card := Fintype.card_coe B

private lemma degree_example11Minor (K : Type*) [Field K] (i : Fin 7) :
    example11DegRevLex.degree (example11Minor K i) = example11LeadExp i := by
  classical
  have hlt : example11DegRevLex.leadingTerm (example11Minor K i) =
      if i = 0 then -(MvPolynomial.monomial (example11LeadExp 0) (1 : K))
      else MvPolynomial.monomial (example11LeadExp i) (1 : K) := by
    fin_cases i
    · change example11DegRevLex.leadingTerm (example11Minor K 0) = _
      simpa [example11LeadMonomial_eq_monomial] using leadingTerm_example11Minor_zero K
    · change example11DegRevLex.leadingTerm (example11Minor K 1) = _
      simpa [example11LeadMonomial_eq_monomial] using leadingTerm_example11Minor_one K
    · change example11DegRevLex.leadingTerm (example11Minor K 2) = _
      simpa [example11LeadMonomial_eq_monomial] using leadingTerm_example11Minor_two K
    · change example11DegRevLex.leadingTerm (example11Minor K 3) = _
      simpa [example11LeadMonomial_eq_monomial] using leadingTerm_example11Minor_three K
    · change example11DegRevLex.leadingTerm (example11Minor K 4) = _
      simpa [example11LeadMonomial_eq_monomial] using leadingTerm_example11Minor_four K
    · change example11DegRevLex.leadingTerm (example11Minor K 5) = _
      simpa [example11LeadMonomial_eq_monomial] using leadingTerm_example11Minor_five K
    · change example11DegRevLex.leadingTerm (example11Minor K 6) = _
      simpa [example11LeadMonomial_eq_monomial] using leadingTerm_example11Minor_six K
  have hdeg := congrArg example11DegRevLex.degree hlt
  rw [MonomialOrder.degree_leadingTerm] at hdeg
  split_ifs at hdeg with hi
  · subst hi
    rw [MonomialOrder.degree_neg, example11DegRevLex.degree_monomial] at hdeg
    simpa using hdeg
  · rw [example11DegRevLex.degree_monomial] at hdeg
    simpa using hdeg

private lemma example11Minor_ne_zero (K : Type*) [Field K] (i : Fin 7) :
    example11Minor K i ≠ 0 := by
  intro h0
  have hlt0 : example11DegRevLex.leadingTerm (example11Minor K i) = 0 := by
    rw [h0, MonomialOrder.leadingTerm_zero]
  fin_cases i
  · change example11DegRevLex.leadingTerm (example11Minor K 0) = 0 at hlt0
    rw [leadingTerm_example11Minor_zero, example11LeadMonomial_eq_monomial, neg_eq_zero] at hlt0
    exact one_ne_zero (MvPolynomial.monomial_eq_zero.1 hlt0)
  · change example11DegRevLex.leadingTerm (example11Minor K 1) = 0 at hlt0
    rw [leadingTerm_example11Minor_one, example11LeadMonomial_eq_monomial] at hlt0
    exact one_ne_zero (MvPolynomial.monomial_eq_zero.1 hlt0)
  · change example11DegRevLex.leadingTerm (example11Minor K 2) = 0 at hlt0
    rw [leadingTerm_example11Minor_two, example11LeadMonomial_eq_monomial] at hlt0
    exact one_ne_zero (MvPolynomial.monomial_eq_zero.1 hlt0)
  · change example11DegRevLex.leadingTerm (example11Minor K 3) = 0 at hlt0
    rw [leadingTerm_example11Minor_three, example11LeadMonomial_eq_monomial] at hlt0
    exact one_ne_zero (MvPolynomial.monomial_eq_zero.1 hlt0)
  · change example11DegRevLex.leadingTerm (example11Minor K 4) = 0 at hlt0
    rw [leadingTerm_example11Minor_four, example11LeadMonomial_eq_monomial] at hlt0
    exact one_ne_zero (MvPolynomial.monomial_eq_zero.1 hlt0)
  · change example11DegRevLex.leadingTerm (example11Minor K 5) = 0 at hlt0
    rw [leadingTerm_example11Minor_five, example11LeadMonomial_eq_monomial] at hlt0
    exact one_ne_zero (MvPolynomial.monomial_eq_zero.1 hlt0)
  · change example11DegRevLex.leadingTerm (example11Minor K 6) = 0 at hlt0
    rw [leadingTerm_example11Minor_six, example11LeadMonomial_eq_monomial] at hlt0
    exact one_ne_zero (MvPolynomial.monomial_eq_zero.1 hlt0)

private lemma card_nondiv_example11_le (K : Type*) [Field K] (m : ℕ)
    [DecidablePred (fun e : CoeffVar 3 2 →₀ ℕ ↦
      ∀ g ∈ example11MinorSet K, g ≠ 0 → ¬ example11DegRevLex.degree g ≤ e)] :
    (((Finset.univ : Finset (CoeffVar 3 2)).finsuppAntidiag m).filter
      (fun e ↦ ∀ g ∈ example11MinorSet K, g ≠ 0 → ¬ example11DegRevLex.degree g ≤ e)).card ≤
      6 * Nat.choose (m + 6) 6 := by
  classical
  let B := ((Finset.univ : Finset (CoeffVar 3 2)).finsuppAntidiag m).filter
    (fun e ↦ ∀ g ∈ example11MinorSet K, g ≠ 0 → ¬ example11DegRevLex.degree g ≤ e)
  let compSet : Fin 6 → Finset (CoeffVar 3 2 →₀ ℕ) := fun r ↦
    (Finset.univ \ example11PrimeVars r).finsuppAntidiag m
  have hB_sub : B ⊆ Finset.univ.biUnion compSet := by
    intro e he
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at he
    have hnot : MvPolynomial.monomial e (1 : K) ∉ ⨅ r : Fin 6, example11PrimeIdeal K r := by
      rw [← span_example11LeadMonomials_eq_iInf]
      have hset : example11LeadMonomials K =
          (fun a : CoeffVar 3 2 →₀ ℕ ↦ MvPolynomial.monomial a (1 : K)) ''
            Set.range example11LeadExp := by
        ext g
        simp only [example11LeadMonomials_def, Set.mem_range, Set.mem_image, exists_exists_eq_and]
        exact exists_congr fun i ↦ by rw [example11LeadMonomial_eq_monomial]
      rw [hset, MvPolynomial.mem_ideal_span_monomial_image, MvPolynomial.support_monomial]
      simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton, forall_eq, Set.mem_range]
      rintro ⟨_, ⟨i, rfl⟩, hle⟩
      exact he.2 (example11Minor K i) ⟨i, rfl⟩ (example11Minor_ne_zero K i)
        (by rw [degree_example11Minor]; exact hle)
    rw [Ideal.mem_iInf] at hnot
    push Not at hnot
    obtain ⟨r, hr⟩ := hnot
    rw [mem_example11PrimeIdeal_monomial_iff] at hr
    push Not at hr
    refine Finset.mem_biUnion.2 ⟨r, Finset.mem_univ r, ?_⟩
    rw [Finset.mem_finsuppAntidiag]
    have hzero : ∀ v ∈ example11PrimeVars r, e v = 0 := fun v hv ↦ Nat.lt_one_iff.1 (hr v hv)
    refine ⟨?_, fun v hv ↦ Finset.mem_sdiff.2 ⟨Finset.mem_univ v, fun hvr ↦
      (Finsupp.mem_support_iff.1 hv) (hzero v hvr)⟩⟩
    have hpart := Finset.sum_sdiff (f := fun v ↦ e v) (Finset.subset_univ (example11PrimeVars r))
    have hsum0 : ∑ v ∈ example11PrimeVars r, e v = 0 := Finset.sum_eq_zero hzero
    rw [← he.1.1, ← hpart, hsum0, add_zero]
  have hcard : ∀ r : Fin 6, (compSet r).card = Nat.choose (m + 6) 6 := by
    intro r
    dsimp only [compSet]
    rw [Finset.card_finsuppAntidiag_nat_eq_multichoose,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, card_example11PrimeVars r, Nat.multichoose_eq]
    have h1 : 3 * 3 - 2 + m - 1 = m + 6 := by omega
    rw [h1, ← Nat.choose_symm (by omega : m ≤ m + 6)]
    congr 1; omega
  calc B.card ≤ (Finset.univ.biUnion compSet).card := Finset.card_le_card hB_sub
    _ ≤ ∑ r : Fin 6, (compSet r).card := Finset.card_biUnion_le
    _ = ∑ _r : Fin 6, Nat.choose (m + 6) 6 := by simp_rw [hcard]
    _ = 6 * Nat.choose (m + 6) 6 := by simp

private lemma card_nondiv_example11_strict_super_le (K : Type*) [Field K]
    {e₀ : CoeffVar 3 2 →₀ ℕ}
    (he₀_not : MvPolynomial.monomial e₀ (1 : K) ∉ ⨅ r : Fin 6, example11PrimeIdeal K r)
    {m : ℕ} (hm : e₀.degree ≤ m)
    [DecidablePred (fun e : CoeffVar 3 2 →₀ ℕ ↦
      (∀ g ∈ example11MinorSet K, g ≠ 0 → ¬ example11DegRevLex.degree g ≤ e) ∧ ¬ e₀ ≤ e)] :
    (((Finset.univ : Finset (CoeffVar 3 2)).finsuppAntidiag m).filter
      (fun e ↦ (∀ g ∈ example11MinorSet K, g ≠ 0 → ¬ example11DegRevLex.degree g ≤ e) ∧
        ¬ e₀ ≤ e)).card ≤
      6 * Nat.choose (m + 6) 6 - Nat.choose (m - e₀.degree + 6) 6 := by
  classical
  let B₀ := ((Finset.univ : Finset (CoeffVar 3 2)).finsuppAntidiag m).filter
    (fun e ↦ ∀ g ∈ example11MinorSet K, g ≠ 0 → ¬ example11DegRevLex.degree g ≤ e)
  let B₁ := ((Finset.univ : Finset (CoeffVar 3 2)).finsuppAntidiag m).filter
    (fun e ↦ (∀ g ∈ example11MinorSet K, g ≠ 0 → ¬ example11DegRevLex.degree g ≤ e) ∧ ¬ e₀ ≤ e)
  rw [Ideal.mem_iInf] at he₀_not
  push Not at he₀_not
  obtain ⟨r₀, hr₀⟩ := he₀_not
  rw [mem_example11PrimeIdeal_monomial_iff] at hr₀
  push Not at hr₀
  let U₀ : Finset (CoeffVar 3 2) := Finset.univ \ example11PrimeVars r₀
  let E_shift : Finset (CoeffVar 3 2 →₀ ℕ) :=
    (U₀.finsuppAntidiag (m - e₀.degree)).image (fun u ↦ e₀ + u)
  have hE_sub : E_shift ⊆ B₀ := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨u, hu, rfl⟩
    rw [Finset.mem_finsuppAntidiag] at hu
    have hsum_add : Finset.univ.sum (e₀ + u) = m := by
      have h1 : ∑ v : CoeffVar 3 2, e₀ v = e₀.degree := by
        rw [Finsupp.degree_apply]
        exact (Finset.sum_subset (Finset.subset_univ _)
          (fun v _ hv ↦ Finsupp.notMem_support_iff.1 hv)).symm
      have hu_deg : ∑ v : CoeffVar 3 2, u v = m - e₀.degree := by
        calc ∑ v : CoeffVar 3 2, u v
            = ∑ v ∈ u.support, u v :=
              (Finset.sum_subset (Finset.subset_univ _)
                (fun v _ hv ↦ Finsupp.notMem_support_iff.1 hv)).symm
          _ = ∑ v ∈ U₀, u v :=
              Finset.sum_subset hu.2 (fun v _ hv ↦ Finsupp.notMem_support_iff.1 hv)
          _ = m - e₀.degree := hu.1
      change ∑ v : CoeffVar 3 2, (e₀ + u) v = m
      simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, h1, hu_deg]
      omega
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
    refine ⟨⟨hsum_add, fun _ _ ↦ Finset.mem_univ _⟩, fun g hgG _ hle ↦ ?_⟩
    rcases hgG with ⟨i, rfl⟩
    rw [degree_example11Minor] at hle
    have hmem_prime : MvPolynomial.monomial (e₀ + u) (1 : K) ∈ example11PrimeIdeal K r₀ := by
      have hmem_iInf : MvPolynomial.monomial (e₀ + u) (1 : K) ∈
          ⨅ r : Fin 6, example11PrimeIdeal K r := by
        rw [← span_example11LeadMonomials_eq_iInf]
        obtain ⟨w, hw⟩ := exists_add_of_le hle
        have hmul : MvPolynomial.monomial (e₀ + u) (1 : K) =
            MvPolynomial.monomial w 1 * example11LeadMonomial K i := by
          rw [example11LeadMonomial_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
            add_comm w, ← hw]
        rw [hmul]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      exact Ideal.mem_iInf.1 hmem_iInf r₀
    obtain ⟨v, hvr, hv_pos⟩ := (mem_example11PrimeIdeal_monomial_iff K r₀ (e₀ + u)).1 hmem_prime
    have he₀_v : e₀ v = 0 := Nat.lt_one_iff.1 (hr₀ v hvr)
    have hu_v : u v = 0 := by
      by_contra huv0
      have hvU₀ := hu.2 (Finsupp.mem_support_iff.2 huv0)
      exact (Finset.mem_sdiff.1 hvU₀).2 hvr
    simp only [Finsupp.coe_add, Pi.add_apply, he₀_v, hu_v, add_zero] at hv_pos
    omega
  have hdisj : Disjoint B₁ E_shift := by
    rw [Finset.disjoint_left]
    intro e heB₁ heE
    rcases Finset.mem_image.1 heE with ⟨u, _, rfl⟩
    exact (Finset.mem_filter.1 heB₁).2.2 le_self_add
  have hB₁_sub : B₁ ⊆ B₀ \ E_shift := by
    intro e he
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_filter.2 ⟨(Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2.1⟩,
      fun heE ↦ Finset.disjoint_left.1 hdisj he heE⟩
  have hcard_E : E_shift.card = Nat.choose (m - e₀.degree + 6) 6 := by
    rw [Finset.card_image_of_injective _ (add_right_injective e₀),
      Finset.card_finsuppAntidiag_nat_eq_multichoose]
    have hU₀_card : U₀.card = 7 := by
      dsimp only [U₀]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, card_example11PrimeVars r₀]
    rw [hU₀_card, Nat.multichoose_eq]
    have h1 : 7 + (m - e₀.degree) - 1 = m - e₀.degree + 6 := by omega
    rw [h1, ← Nat.choose_symm (by omega : m - e₀.degree ≤ m - e₀.degree + 6)]
    congr 1; omega
  calc B₁.card ≤ (B₀ \ E_shift).card := Finset.card_le_card hB₁_sub
    _ = B₀.card - E_shift.card := Finset.card_sdiff_of_subset hE_sub
    _ ≤ 6 * Nat.choose (m + 6) 6 - Nat.choose (m - e₀.degree + 6) 6 := by
      rw [hcard_E]
      exact Nat.sub_le_sub_right (card_nondiv_example11_le K m) _

private lemma tendsto_choose6_sub (c : ℕ) :
    Tendsto (fun m : ℕ ↦
        (Nat.choose (m - c + 6) 6 : ℝ) * ((6 : ℕ).factorial : ℝ) / (m : ℝ) ^ 6)
      atTop (𝓝 1) := by
  have hprod_eq : ∀ᶠ m : ℕ in atTop,
      (Nat.choose (m - c + 6) 6 : ℝ) * ((6 : ℕ).factorial : ℝ) / (m : ℝ) ^ 6 =
        ∏ i ∈ Finset.range 6, ((m - c + 6 - i : ℝ) / (m : ℝ)) := by
    filter_upwards [eventually_ge_atTop (c + 1)] with m hm
    have hdesc : Nat.choose (m - c + 6) 6 * (6 : ℕ).factorial = (m - c + 6).descFactorial 6 := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have hcast : ((Nat.choose (m - c + 6) 6 * (6 : ℕ).factorial : ℕ) : ℝ) =
        ∏ i ∈ Finset.range 6, ((m - c + 6 - i : ℕ) : ℝ) := by
      rw [hdesc, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have hpow : (m : ℝ) ^ 6 = ∏ _i ∈ Finset.range 6, (m : ℝ) := by
      simp [Finset.prod_const, Finset.card_range]
    rw [← Nat.cast_mul, hcast, hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_lt : i < 6 := Finset.mem_range.1 hi
    rw [Nat.cast_sub (by omega : i ≤ m - c + 6), Nat.cast_add, Nat.cast_sub (by omega : c ≤ m),
      Nat.cast_ofNat]
  rw [tendsto_congr' hprod_eq]
  have hfin : ∀ S : Finset ℕ,
      Tendsto (fun m : ℕ ↦ ∏ i ∈ S, ((m - c + 6 - i : ℝ) / (m : ℝ)))
        atTop (𝓝 (∏ _i ∈ S, (1 : ℝ))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact tendsto_const_nhds
    | @insert a S ha ih =>
      simp only [Finset.prod_insert ha]
      have hterm : Tendsto (fun m : ℕ ↦ ((m - c + 6 - a : ℝ) / (m : ℝ))) atTop (𝓝 1) := by
        have hlim : Tendsto (fun m : ℕ ↦ 1 + ((6 : ℝ) - (c : ℝ) - (a : ℝ)) * ((m : ℝ))⁻¹)
            atTop (𝓝 (1 + ((6 : ℝ) - (c : ℝ) - (a : ℝ)) * 0)) :=
          tendsto_const_nhds.add
            (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
        rw [mul_zero, add_zero] at hlim
        refine hlim.congr' ?_
        filter_upwards [eventually_ge_atTop (c + 1)] with m hm
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        field_simp [hm0]; ring
      exact hterm.mul ih
  simpa using hfin (Finset.range 6)

/-- **Gröbner basis for `Example 17` (`degrevlex`)**: over any field `K`, the `7` maximal minors
in `example11MinorSet K` form a Gröbner basis of `resultantIdeal K 3 2` under
`example11DegRevLex`. -/
theorem isGroebnerBasis_example11MinorSet (K : Type*) [Field K] :
    example11DegRevLex.IsGroebnerBasis (example11MinorSet K) (resultantIdeal K 3 2) := by
  classical
  have hsub_ideal : example11MinorSet K ⊆ resultantIdeal K 3 2 :=
    example11MinorSet_subset_resultantIdeal K
  refine MonomialOrder.IsGroebnerBasis.mk hsub_ideal ?_
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨f, hfI, rfl⟩
    by_cases hf0 : f = 0
    · subst hf0; simp
    · by_contra hnot_mem
      let e₀ := example11DegRevLex.degree f
      have he₀_not : MvPolynomial.monomial e₀ (1 : K) ∉
          ⨅ r : Fin 6, example11PrimeIdeal K r := by
        rw [← span_example11LeadMonomials_eq_iInf, ← span_leadingTerm_example11MinorSet_eq]
        intro hmon
        apply hnot_mem
        have hlt_eq : example11DegRevLex.leadingTerm f =
            MvPolynomial.C (example11DegRevLex.leadingCoeff f) *
              MvPolynomial.monomial e₀ (1 : K) := by
          simp [MonomialOrder.leadingTerm, e₀, MvPolynomial.C_mul_monomial]
        rw [hlt_eq]
        exact Ideal.mul_mem_left _ _ hmon
      have hlim_eq :
          Tendsto (fun t ↦ (MvPolynomial.hilbertFunction (resultantIdeal K 3 2) t : ℝ) *
              ((6 : ℕ).factorial : ℝ) / (t : ℝ) ^ 6)
            atTop (𝓝 ((6 : ℕ) : ℝ)) := by
        have hhd := hasHilbertDimDeg_resultantIdeal K (by decide : 2 ≤ 3) (by decide : 1 ≤ 2)
        rw [MvPolynomial.hasHilbertDimDeg_def] at hhd
        exact hhd.2
      let U_strict : ℕ → ℝ := fun m ↦
        ((6 * Nat.choose (m + 6) 6 - Nat.choose (m - e₀.degree + 6) 6 : ℕ) : ℝ) *
          ((6 : ℕ).factorial : ℝ) / (m : ℝ) ^ 6
      have hU_tendsto : Tendsto U_strict atTop (𝓝 (((6 : ℕ) : ℝ) - 1)) := by
        have h1 := (tendsto_choose6_sub 0).const_mul ((6 : ℕ) : ℝ)
        have h2 := tendsto_choose6_sub e₀.degree
        have hsub := h1.sub h2
        rw [mul_one] at hsub
        refine hsub.congr' ?_
        filter_upwards [eventually_ge_atTop (e₀.degree + 1)] with m hm
        have hle_choose : Nat.choose (m - e₀.degree + 6) 6 ≤ 6 * Nat.choose (m + 6) 6 :=
          le_trans (Nat.choose_le_choose _ (by omega)) (Nat.le_mul_of_pos_left _ (by decide))
        dsimp only [U_strict]
        rw [Nat.cast_sub hle_choose]
        simp only [Nat.sub_zero]
        push_cast
        ring
      have hle_ev : ∀ᶠ m : ℕ in atTop,
          (MvPolynomial.hilbertFunction (resultantIdeal K 3 2) m : ℝ) *
            ((6 : ℕ).factorial : ℝ) / (m : ℝ) ^ 6 ≤ U_strict m := by
        filter_upwards [eventually_ge_atTop (e₀.degree + 1)] with m hm
        have hup1 := finrank_gradedQuotient_le_standard_monomials_ord K example11DegRevLex
          (resultantIdeal K 3 2) (isHomogeneous_resultantIdeal K 3 2) m
        have hsub : ((Finset.univ : Finset (CoeffVar 3 2)).finsuppAntidiag m).filter
              (fun e ↦ ∀ g ∈ (resultantIdeal K 3 2 : Set (CoeffRing K 3 2)), g ≠ 0 →
                ¬ example11DegRevLex.degree g ≤ e) ⊆
            ((Finset.univ : Finset (CoeffVar 3 2)).finsuppAntidiag m).filter
              (fun e ↦ (∀ g ∈ example11MinorSet K, g ≠ 0 →
                ¬ example11DegRevLex.degree g ≤ e) ∧ ¬ e₀ ≤ e) := by
          intro e he
          rw [Finset.mem_filter] at he ⊢
          exact ⟨he.1, ⟨fun g hgG hg0 ↦ he.2 g (hsub_ideal hgG) hg0, he.2 f hfI hf0⟩⟩
        have hup2 := le_trans hup1 (le_trans (Finset.card_le_card hsub)
          (card_nondiv_example11_strict_super_le K he₀_not (by omega)))
        have hcast : (MvPolynomial.hilbertFunction (resultantIdeal K 3 2) m : ℝ) ≤
            ((6 * Nat.choose (m + 6) 6 - Nat.choose (m - e₀.degree + 6) 6 : ℕ) : ℝ) :=
          Nat.cast_le.2 hup2
        have hfac_nonneg : 0 ≤ (((6 : ℕ).factorial : ℝ) / (m : ℝ) ^ 6) := by positivity
        dsimp only [U_strict]
        simpa [mul_div_assoc] using mul_le_mul_of_nonneg_right hcast hfac_nonneg
      have hlim_le : ((6 : ℕ) : ℝ) ≤ ((6 : ℕ) : ℝ) - 1 :=
        le_of_tendsto_of_tendsto hlim_eq hU_tendsto hle_ev
      linarith
  · exact Ideal.span_mono (Set.image_mono hsub_ideal)

/-- **Exact `degrevlex` initial ideal of `I_{2,3}` (`Example 17`)**: over any field `K`, the
`degrevlex` initial ideal of `resultantIdeal K 3 2` is generated by the `7` square-free monomials
`a₃ b₂ c₁, a₃ b₂ b₃ c₂, a₃ b₁ b₃ c₂, a₂ b₁ b₃ c₂, a₃ b₁ b₃ c₁, a₂ b₁ b₃ c₁, a₂ b₁ b₂ c₁`. -/
theorem initialIdeal_degRevLex_resultantIdeal_two_three (K : Type*) [Field K] :
    Ideal.span (example11DegRevLex.leadingTerm '' (resultantIdeal K 3 2 : Set (CoeffRing K 3 2))) =
      Ideal.span (example11LeadMonomials K) := by
  rw [(isGroebnerBasis_example11MinorSet K).span_leadingTerm_image,
    span_leadingTerm_example11MinorSet_eq K]

/-- Specialization of `Example 17` over `ℚ`, matching the Macaulay2 computation in
`R = QQ[a_1..a_3, b_1..b_3, c_1..c_3]`. -/
theorem initialIdeal_degRevLex_resultantIdeal_two_three_rat :
    Ideal.span (example11DegRevLex.leadingTerm '' (resultantIdeal ℚ 3 2 : Set (CoeffRing ℚ 3 2))) =
      Ideal.span (example11LeadMonomials ℚ) :=
  initialIdeal_degRevLex_resultantIdeal_two_three ℚ

end GroebnerBasisDegRevLex

end Papers.arxiv_2306_02085
