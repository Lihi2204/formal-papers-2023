module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Gregor Kemper, "Global
   Positioning: the Uniqueness Question and a New Solution Method", arXiv:2310.09261 (v1),
   https://arxiv.org/abs/2310.09261v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09261.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Transcendence-Degree Elimination and Polynomial Density Lemmas

This module proves the commutative-algebra elimination lemmas and real polynomial nonvanishing
density lemmas needed for Sections 5 and 6 of Mireille Boutin and Gregor Kemper, *Global
Positioning: the Uniqueness Question and a New Solution Method* (`arXiv:2310.09261v1`), entirely
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_09261.trdeg_adjoin_le_card`,
  `Papers.arxiv_2310_09261.trdeg_adjoin_le_card_sub_one_of_not_algebraicIndependent`,
  `Papers.arxiv_2310_09261.trdeg_adjoin_singleton_eq_of_isAlgebraic`: transcendence-degree bounds
  for finitely generated subalgebras of an integral domain.
* `Papers.arxiv_2310_09261.exists_nonzero_mvPolynomial_aeval_eq_zero_of_trdeg_lt`,
  `Papers.arxiv_2310_09261.exists_nonzero_mvPolynomial_vanishing_of_minimalPrimes_trdeg_lt`:
  algebraic dependence and minimal-prime elimination theorems over Noetherian polynomial rings.
* `Papers.arxiv_2310_09261.dense_mvPolynomial_eval_ne_zero`,
  `Papers.arxiv_2310_09261.exists_eval_ne_zero_of_ne_zero`: density of the nonvanishing locus
  of a nonzero real multivariate polynomial.
* `Papers.arxiv_2310_09261.unitSpherePoly`,
  `Papers.arxiv_2310_09261.unitSpherePoly_irreducible`,
  `Papers.arxiv_2310_09261.not_unitSpherePoly_dvd_quadForm`,
  `Papers.arxiv_2310_09261.trdeg_quotient_le_sub_two_of_unitSpherePoly`: irreducibility and
  quotient transcendence-degree bound for the unit-sphere polynomial.
-/

@[expose] public section

namespace Papers.arxiv_2310_09261

open scoped Cardinal Topology

noncomputable section

/-! ### Transcendence degree bounds for finitely generated subalgebras -/

private lemma faithfulSMul_subalgebra_left {K A : Type*} [Field K] [CommRing A] [Nontrivial A]
    [Algebra K A] (S : Subalgebra K A) : FaithfulSMul K S :=
  (faithfulSMul_iff_algebraMap_injective K S).mpr (RingHom.injective (algebraMap K S))

private lemma adjoin_bot_union_eq {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (s : Set A) :
    Algebra.adjoin K (((⊥ : Subalgebra K A) : Set A) ∪ s) = Algebra.adjoin K s := by
  refine le_antisymm ?_ (Algebra.adjoin_mono Set.subset_union_right)
  refine Algebra.adjoin_le (Set.union_subset ?_ Algebra.subset_adjoin)
  rintro _ ⟨k, rfl⟩
  exact Subalgebra.algebraMap_mem _ k

private lemma adjoin_range_inclusion_eq_top {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (S : Subalgebra K A) {ι : Type*} (y : ι → A)
    (hST : S ≤ Algebra.adjoin K ((S : Set A) ∪ Set.range y))
    [Algebra S (Algebra.adjoin K ((S : Set A) ∪ Set.range y))]
    (halg : algebraMap S (Algebra.adjoin K ((S : Set A) ∪ Set.range y)) =
      Subalgebra.inclusion hST) :
    Algebra.adjoin S
      (Set.range fun i : ι ↦
        (⟨y i, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩ :
          Algebra.adjoin K ((S : Set A) ∪ Set.range y))) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with hzS | ⟨i, rfl⟩
    · have hz_eq : ∀ hp,
          (⟨z, hp⟩ : Algebra.adjoin K ((S : Set A) ∪ Set.range y)) =
            algebraMap S _ (⟨z, hzS⟩ : S) := fun _ ↦ by
        rw [halg]
        rfl
      rw [hz_eq]
      exact Subalgebra.algebraMap_mem _ _
    · exact Algebra.subset_adjoin ⟨i, rfl⟩
  | algebraMap r =>
    have hr : ∀ hp,
        (⟨algebraMap K A r, hp⟩ : Algebra.adjoin K ((S : Set A) ∪ Set.range y)) =
          algebraMap S _ (algebraMap K S r) := fun _ ↦ by
      rw [halg]
      rfl
    rw [hr]
    exact Subalgebra.algebraMap_mem _ _
  | add _ _ _ _ ha hb =>
    exact Subalgebra.add_mem _ ha hb
  | mul _ _ _ _ ha hb =>
    exact Subalgebra.mul_mem _ ha hb

/-- Transcendence degree of `(⊥ : Subalgebra K A)` is `0`. -/
theorem trdeg_bot {K A : Type*} [Field K] [CommRing A] [Nontrivial A] [Algebra K A] :
    Algebra.trdeg K (⊥ : Subalgebra K A) = 0 := by
  have h := (Algebra.botEquiv K A).lift_trdeg_eq
  rw [trdeg_eq_zero (R := K) (A := K), Cardinal.lift_zero] at h
  exact Cardinal.lift_eq_zero.mp h

private lemma trdeg_top {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] :
    Algebra.trdeg K (⊤ : Subalgebra K A) = Algebra.trdeg K A :=
  Subalgebra.topEquiv.trdeg_eq

private lemma faithfulSMul_of_subalgebra_le {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] {S T : Subalgebra K A} (hST : S ≤ T) [Algebra S T]
    (halg : algebraMap S T = Subalgebra.inclusion hST) : FaithfulSMul S T := by
  rw [faithfulSMul_iff_algebraMap_injective, halg]
  exact Subalgebra.inclusion_injective hST

private lemma trdeg_add_subalgebra_eq {K A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] (S T : Subalgebra K A) (hST : S ≤ T) [Algebra S T]
    (halg : algebraMap S T = Subalgebra.inclusion hST) :
    Algebra.trdeg K S + Algebra.trdeg S T = Algebra.trdeg K T := by
  have htower : IsScalarTower K S T := .of_algebraMap_eq fun r ↦ by
    rw [halg]
    rfl
  have hFS_L : FaithfulSMul K S := faithfulSMul_subalgebra_left S
  have hFS_R : FaithfulSMul S T := faithfulSMul_of_subalgebra_le hST halg
  exact trdeg_add_eq K S (A := T)

private lemma isIntegral_adjoin_range_inclusion {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] (S : Subalgebra K A) {ι : Type*} (y : ι → A)
    (hST : S ≤ Algebra.adjoin K ((S : Set A) ∪ Set.range y))
    [Algebra S (Algebra.adjoin K ((S : Set A) ∪ Set.range y))]
    (halg : algebraMap S (Algebra.adjoin K ((S : Set A) ∪ Set.range y)) =
      Subalgebra.inclusion hST) :
    Algebra.IsIntegral
      (Algebra.adjoin S
        (Set.range fun i : ι ↦
          (⟨y i, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩ :
            Algebra.adjoin K ((S : Set A) ∪ Set.range y))))
      (Algebra.adjoin K ((S : Set A) ∪ Set.range y)) :=
  Algebra.isIntegral_of_surjective
    (R := Algebra.adjoin S
      (Set.range fun i : ι ↦
        (⟨y i, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩ :
          Algebra.adjoin K ((S : Set A) ∪ Set.range y))))
    (B := Algebra.adjoin K ((S : Set A) ∪ Set.range y))
    fun d ↦ ⟨⟨d, adjoin_range_inclusion_eq_top S y hST halg ▸ trivial⟩, rfl⟩

/-- Restricting scalars of a subalgebra over `S` to `K` preserves transcendence degree over `K`. -/
theorem trdeg_restrictScalars_eq {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (S : Subalgebra K A) (U : Subalgebra S A) :
    Algebra.trdeg K (U.restrictScalars K) = Algebra.trdeg K U := by
  let e : U.restrictScalars K ≃ₐ[K] U :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ Subtype.ext rfl }
  exact e.trdeg_eq

/-- Transcendence degree of `Algebra.adjoin K (S ∪ Set.range y)` is at most `trdeg K S + k`. -/
theorem trdeg_adjoin_union_range_le_card {K A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] (S : Subalgebra K A) {k : ℕ} (y : Fin k → A) :
    Algebra.trdeg K (Algebra.adjoin K ((S : Set A) ∪ Set.range y)) ≤
      Algebra.trdeg K S + (k : Cardinal) := by
  let T := Algebra.adjoin K ((S : Set A) ∪ Set.range y)
  have hST : S ≤ T := fun _ hx ↦ Algebra.subset_adjoin (Or.inl hx)
  let instST : Algebra S T := (Subalgebra.inclusion hST).toAlgebra
  have hFS_R : FaithfulSMul S T := faithfulSMul_of_subalgebra_le hST rfl
  let yT : Fin k → T := fun i ↦ ⟨y i, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
  have hint : Algebra.IsIntegral (Algebra.adjoin S (Set.range yT)) T :=
    isIntegral_adjoin_range_inclusion S y hST rfl
  have hle : Algebra.trdeg S T ≤ #(Set.range yT) :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk S (Set.range yT)
  have hcard : #(Set.range yT) ≤ (k : Cardinal) := by
    simpa [Cardinal.lift_uzero, Cardinal.lift_natCast] using
      (Cardinal.mk_range_le_lift (f := yT))
  rw [← trdeg_add_subalgebra_eq S T hST rfl]
  exact add_le_add_right (hle.trans hcard) _

/-- Transcendence degree of `Algebra.adjoin K (S ∪ Set.range y)` is at most `trdeg K S + k - 1`
when `y` is algebraically dependent over `S`. -/
theorem trdeg_adjoin_union_range_le_card_sub_one_of_not_algebraicIndependent {K A : Type*}
    [Field K] [CommRing A] [IsDomain A] [Algebra K A] (S : Subalgebra K A) {k : ℕ}
    (y : Fin k → A) (hdep : ¬ AlgebraicIndependent S y) :
    Algebra.trdeg K (Algebra.adjoin K ((S : Set A) ∪ Set.range y)) ≤
      Algebra.trdeg K S + ((k - 1 : ℕ) : Cardinal) := by
  classical
  let T := Algebra.adjoin K ((S : Set A) ∪ Set.range y)
  have hST : S ≤ T := fun _ hx ↦ Algebra.subset_adjoin (Or.inl hx)
  let instST : Algebra S T := (Subalgebra.inclusion hST).toAlgebra
  have hFS_R : FaithfulSMul S T := faithfulSMul_of_subalgebra_le hST rfl
  let yT : Fin k → T := fun i ↦ ⟨y i, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
  have hint : Algebra.IsIntegral (Algebra.adjoin S (Set.range yT)) T :=
    isIntegral_adjoin_range_inclusion S y hST rfl
  obtain ⟨t, ht_sub, ht⟩ := exists_isTranscendenceBasis_subset (R := S) (Set.range yT)
  have htrdeg : #t = Algebra.trdeg S T := ht.cardinalMk_eq_trdeg
  have hs_fin : (Set.range yT).Finite := Set.finite_range yT
  have ht_fin : t.Finite := hs_fin.subset ht_sub
  let F : Finset T := hs_fin.toFinset
  let U : Finset T := ht_fin.toFinset
  have hUF : U ⊆ F := fun x hx ↦ hs_fin.mem_toFinset.mpr (ht_sub (ht_fin.mem_toFinset.mp hx))
  have hF_eq : F = Finset.univ.image yT := by
    ext x
    simp [F]
  have hF_card : F.card ≤ k := by
    rw [hF_eq]
    exact (Finset.card_image_le).trans_eq (Finset.card_fin k)
  have hU_lt : U.card < k := by
    by_contra hle
    push Not at hle
    have hUF_eq : U.card = F.card :=
      le_antisymm (Finset.card_le_card hUF) (hF_card.trans hle)
    have hU_eq_F : U = F := Finset.eq_of_subset_of_card_le hUF hUF_eq.ge
    have ht_eq_s : t = Set.range yT := by
      ext x
      have hx := congrArg (x ∈ ·) hU_eq_F
      simpa [U, F] using hx
    have hF_eq_k : F.card = k := le_antisymm hF_card (hle.trans (Finset.card_le_card hUF))
    have hinj : Function.Injective yT := by
      rw [hF_eq] at hF_eq_k
      have hinjOn := Finset.card_image_iff.mp (hF_eq_k.trans (Finset.card_fin k).symm)
      exact fun i j hij ↦ hinjOn (Finset.mem_univ i) (Finset.mem_univ j) hij
    have hind_yT : AlgebraicIndependent S yT := by
      rw [← algebraicIndependent_subtype_range hinj, ← ht_eq_s]
      exact ht.1
    let fT : T →ₐ[S] A := { toRingHom := T.val, commutes' := fun _ ↦ rfl }
    have hind_y : AlgebraicIndependent S y := by
      have hy : y = fT ∘ yT := rfl
      rw [hy]
      exact hind_yT.map' Subtype.val_injective
    exact hdep hind_y
  have ht_card : #t ≤ ((k - 1 : ℕ) : Cardinal) := by
    have hU_set : (U : Set T) = t := ht_fin.coe_toFinset
    rw [← hU_set, Finset.coe_sort_coe, Cardinal.mk_coe_finset]
    exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt hU_lt)
  rw [← trdeg_add_subalgebra_eq S T hST rfl, ← htrdeg]
  exact add_le_add_right ht_card _

/-- Transcendence degree of `Algebra.adjoin K (S ∪ {v})` equals `trdeg K S` when `v` is
algebraic over `S`. -/
theorem trdeg_adjoin_union_singleton_eq_of_isAlgebraic {K A : Type*} [Field K] [CommRing A]
    [IsDomain A] [Algebra K A] (S : Subalgebra K A) {v : A} (hv : IsAlgebraic S v) :
    Algebra.trdeg K (Algebra.adjoin K ((S : Set A) ∪ ({v} : Set A))) = Algebra.trdeg K S := by
  let T := Algebra.adjoin K ((S : Set A) ∪ ({v} : Set A))
  have hST : S ≤ T := fun _ hx ↦ Algebra.subset_adjoin (Or.inl hx)
  let instST : Algebra S T := (Subalgebra.inclusion hST).toAlgebra
  let vT : T := ⟨v, Algebra.subset_adjoin (Or.inr rfl)⟩
  let fT : T →ₐ[S] A := { toRingHom := T.val, commutes' := fun _ ↦ rfl }
  have hvT : IsAlgebraic S vT :=
    (isAlgebraic_algHom_iff fT Subtype.val_injective).mp hv
  have htop : Algebra.adjoin S ({vT} : Set T) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    induction hx using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with hzS | rfl
      · have hz_eq : ∀ hp, (⟨z, hp⟩ : T) = algebraMap S T (⟨z, hzS⟩ : S) := fun _ ↦ rfl
        rw [hz_eq]
        exact Subalgebra.algebraMap_mem _ _
      · exact Algebra.subset_adjoin rfl
    | algebraMap r =>
      have hr : ∀ hp, (⟨algebraMap K A r, hp⟩ : T) = algebraMap S T (algebraMap K S r) :=
        fun _ ↦ rfl
      rw [hr]
      exact Subalgebra.algebraMap_mem _ _
    | add _ _ _ _ ha hb =>
      exact Subalgebra.add_mem _ ha hb
    | mul _ _ _ _ ha hb =>
      exact Subalgebra.mul_mem _ ha hb
  have hT_alg : Algebra.IsAlgebraic S T := by
    rw [Algebra.isAlgebraic_iff, ← htop]
    exact Algebra.isAlgebraic_adjoin_singleton_iff.mpr hvT
  have hST_tr : Algebra.trdeg S T = 0 := trdeg_eq_zero
  rw [← trdeg_add_subalgebra_eq S T hST rfl, hST_tr, add_zero]

/-- Adjoining `k` elements to a subalgebra `S` increases transcendence degree by at most `k`. -/
theorem trdeg_adjoin_le_card {K A : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    (S : Subalgebra K A) {k : ℕ} (y : Fin k → A) :
    Algebra.trdeg K (Algebra.adjoin S (Set.range y)) ≤ Algebra.trdeg K S + (k : Cardinal) := by
  rw [← trdeg_restrictScalars_eq S, Algebra.restrictScalars_adjoin]
  exact trdeg_adjoin_union_range_le_card S y

/-- Adjoining `k` algebraically dependent elements over `S` increases transcendence degree by at
most `k - 1`. -/
theorem trdeg_adjoin_le_card_sub_one_of_not_algebraicIndependent {K A : Type*} [Field K]
    [CommRing A] [IsDomain A] [Algebra K A] (S : Subalgebra K A) {k : ℕ} (y : Fin k → A)
    (hdep : ¬ AlgebraicIndependent S y) :
    Algebra.trdeg K (Algebra.adjoin S (Set.range y)) ≤
      Algebra.trdeg K S + ((k - 1 : ℕ) : Cardinal) := by
  rw [← trdeg_restrictScalars_eq S, Algebra.restrictScalars_adjoin]
  exact trdeg_adjoin_union_range_le_card_sub_one_of_not_algebraicIndependent S y hdep

/-- Adjoining a single `S`-algebraic element preserves transcendence degree over `K`. -/
theorem trdeg_adjoin_singleton_eq_of_isAlgebraic {K A : Type*} [Field K] [CommRing A]
    [IsDomain A] [Algebra K A] (S : Subalgebra K A) {v : A} (hv : IsAlgebraic S v) :
    Algebra.trdeg K (Algebra.adjoin S ({v} : Set A)) = Algebra.trdeg K S := by
  rw [← trdeg_restrictScalars_eq S, Algebra.restrictScalars_adjoin]
  exact trdeg_adjoin_union_singleton_eq_of_isAlgebraic S hv

/-- Helper criterion for algebraicity from a nonzero quadratic relation over `S`. -/
theorem isAlgebraic_of_quadratic {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (S : Subalgebra K A) {a₂ a₁ a₀ : S} (ha₂ : a₂ ≠ 0) {v : A}
    (hv : (a₂ : A) * v ^ 2 + (a₁ : A) * v + (a₀ : A) = 0) :
    IsAlgebraic S v := by
  refine ⟨Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀,
    ?_, ?_⟩
  · intro h0
    have h2 := congrArg (fun p : Polynomial S ↦ p.coeff 2) h0
    simp [ha₂] at h2
  · simpa [Algebra.smul_def] using hv

/-- Transcendence degree of `Algebra.adjoin K (Set.range y)` is at most `k`. -/
theorem trdeg_adjoin_range_le_card {K A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] {k : ℕ} (y : Fin k → A) :
    Algebra.trdeg K (Algebra.adjoin K (Set.range y)) ≤ (k : Cardinal) := by
  have h1 := trdeg_adjoin_union_range_le_card (⊥ : Subalgebra K A) y
  rwa [adjoin_bot_union_eq, trdeg_bot, zero_add] at h1

/-! ### Algebraic dependence and minimal-prime elimination -/

/-- Any `N` elements in a `K`-algebra of transcendence degree strictly less than `N` satisfy a
nonzero polynomial relation over `K`. -/
theorem exists_nonzero_mvPolynomial_aeval_eq_zero_of_trdeg_lt {K D : Type*} [Field K]
    [CommRing D] [Algebra K D] {N : ℕ} (htr : Algebra.trdeg K D < (N : Cardinal))
    (z : Fin N → D) :
    ∃ f : MvPolynomial (Fin N) K, f ≠ 0 ∧ MvPolynomial.aeval z f = 0 := by
  have hnot : ¬ AlgebraicIndependent K z := by
    intro hind
    have hle := hind.lift_cardinalMk_le_trdeg
    simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast,
      Cardinal.lift_uzero] at hle
    exact (lt_of_lt_of_le htr hle).false
  rw [algebraicIndependent_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨f, hfz, hf0⟩
  exact ⟨f, hf0, hfz⟩

/-- The quotient of `MvPolynomial σ K` by any ideal `P` is generated as a `K`-algebra by the
images of the indeterminates. -/
theorem adjoin_quotientMk_X_eq_top {σ K : Type*} [CommRing K] (P : Ideal (MvPolynomial σ K)) :
    Algebra.adjoin K (Set.range fun s : σ ↦ Ideal.Quotient.mk P (MvPolynomial.X s)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C a =>
    change Ideal.Quotient.mk P (algebraMap K (MvPolynomial σ K) a) ∈ _
    have : Ideal.Quotient.mk P (algebraMap K (MvPolynomial σ K) a) =
        algebraMap K (MvPolynomial σ K ⧸ P) a := rfl
    rw [this]
    exact Subalgebra.algebraMap_mem _ a
  | add p q hp hq =>
    rw [map_add]
    exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- Minimal-prime elimination theorem: if every minimal prime `P` over `I ⊆ K[σ]` has quotient
transcendence degree strictly less than `N`, then there exists a nonzero polynomial `f ∈ K[Fin N]`
vanishing at `w ↦ (eval w (Φ 0), ..., eval w (Φ (N - 1)))` for every zero `w` of `I`. -/
theorem exists_nonzero_mvPolynomial_vanishing_of_minimalPrimes_trdeg_lt {σ K : Type*}
    [Finite σ] [Field K] (I : Ideal (MvPolynomial σ K)) {N : ℕ}
    (Φ : Fin N → MvPolynomial σ K)
    (htrdeg : ∀ P ∈ I.minimalPrimes, Algebra.trdeg K (MvPolynomial σ K ⧸ P) < (N : Cardinal)) :
    ∃ f : MvPolynomial (Fin N) K, f ≠ 0 ∧
      ∀ w : σ → K, (∀ p ∈ I, MvPolynomial.eval w p = 0) →
        MvPolynomial.eval (fun j ↦ MvPolynomial.eval w (Φ j)) f = 0 := by
  classical
  have hfin : I.minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial σ K) I
  have hpick : ∀ P : Ideal (MvPolynomial σ K),
      ∃ fP : MvPolynomial (Fin N) K,
        fP ≠ 0 ∧ (P ∈ I.minimalPrimes → MvPolynomial.bind₁ Φ fP ∈ P) := by
    intro P
    by_cases hP : P ∈ I.minimalPrimes
    · have : P.IsPrime := hP.isPrime
      have hlt : Algebra.trdeg K (MvPolynomial σ K ⧸ P) < (N : Cardinal) := htrdeg P hP
      let z : Fin N → MvPolynomial σ K ⧸ P := fun j ↦ Ideal.Quotient.mk P (Φ j)
      obtain ⟨fP, hfP0, hfPz⟩ := exists_nonzero_mvPolynomial_aeval_eq_zero_of_trdeg_lt hlt z
      refine ⟨fP, hfP0, fun _ ↦ ?_⟩
      have hcomp :
          Ideal.Quotient.mk P (MvPolynomial.bind₁ Φ fP) = MvPolynomial.aeval z fP := by
        change (Ideal.Quotient.mkₐ K P) (MvPolynomial.aeval Φ fP) = _
        rw [← AlgHom.comp_apply]
        congr 1
        refine MvPolynomial.algHom_ext fun j ↦ ?_
        simp [z, Ideal.Quotient.mkₐ_eq_mk]
      rw [← Ideal.Quotient.eq_zero_iff_mem, hcomp, hfPz]
    · exact ⟨1, one_ne_zero, fun h ↦ (hP h).elim⟩
  choose fP hfP_ne hfP_mem using hpick
  refine ⟨∏ P ∈ hfin.toFinset, fP P, ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro P _
    exact hfP_ne P
  · intro w hw
    let J : Ideal (MvPolynomial σ K) := RingHom.ker (MvPolynomial.eval w)
    have : J.IsPrime := RingHom.ker_isPrime (MvPolynomial.eval w)
    have hIJ : I ≤ J := fun p hp ↦ hw p hp
    obtain ⟨P, hP_min, hPJ⟩ := Ideal.exists_minimalPrimes_le hIJ
    have hmem : P ∈ hfin.toFinset := hfin.mem_toFinset.mpr hP_min
    have hbind : MvPolynomial.bind₁ Φ (fP P) ∈ J := hPJ (hfP_mem P hP_min)
    have hevalP : MvPolynomial.eval (fun j ↦ MvPolynomial.eval w (Φ j)) (fP P) = 0 := by
      have heq :
          MvPolynomial.eval (fun j ↦ MvPolynomial.eval w (Φ j)) (fP P) =
            MvPolynomial.eval w (MvPolynomial.bind₁ Φ (fP P)) := by
        change MvPolynomial.aeval (fun j ↦ MvPolynomial.aeval w (Φ j)) (fP P) =
          (MvPolynomial.aeval w) (MvPolynomial.aeval Φ (fP P))
        rw [← AlgHom.comp_apply]
        congr 1
        refine MvPolynomial.algHom_ext fun j ↦ ?_
        simp
      rw [heq]
      exact hbind
    rw [map_prod]
    exact Finset.prod_eq_zero hmem hevalP

/-! ### Density of the nonvanishing locus of a nonzero real polynomial -/

private theorem dense_mvPolynomial_eval_ne_zero_fin :
    ∀ {n : ℕ} {f : MvPolynomial (Fin n) ℝ}, f ≠ 0 →
      Dense {w : Fin n → ℝ | MvPolynomial.eval w f ≠ 0}
  | 0, f, hf => by
    rw [dense_iff_inter_open]
    rintro U _ ⟨v, hv⟩
    refine ⟨v, hv, ?_⟩
    have hf_eq : f = MvPolynomial.C (f.coeff 0) :=
      Eq.symm (by
        simpa [MvPolynomial.isEmptyRingEquiv_eq_coeff_zero] using
          (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)).symm_apply_apply f)
    have hc : f.coeff 0 ≠ 0 := by
      intro h0
      apply hf
      rw [hf_eq, h0, map_zero]
    rw [Set.mem_ofPred_eq, hf_eq, MvPolynomial.eval_C]
    exact hc
  | n + 1, f, hf => by
    rw [dense_iff_inter_open]
    intro U hU ⟨v, hv⟩
    let p : ℝ × (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun q ↦ Fin.cons q.1 q.2
    have hp : Continuous p := by
      refine continuous_pi fun i ↦ ?_
      refine Fin.cases ?_ ?_ i
      · exact continuous_fst
      · intro j
        exact (continuous_apply j).comp continuous_snd
    have hpv : (v 0, Fin.tail v) ∈ p ⁻¹' U := by
      simpa [p, Fin.cons_self_tail] using hv
    obtain ⟨U₀, U₁, hU₀, hU₁, hv₀, hv₁, hsub⟩ :=
      isOpen_prod_iff.mp (hU.preimage hp) (v 0) (Fin.tail v) hpv
    let g : Polynomial (MvPolynomial (Fin n) ℝ) := MvPolynomial.finSuccEquiv ℝ n f
    have hg : g ≠ 0 := by
      intro hg0
      exact hf ((MvPolynomial.finSuccEquiv ℝ n).injective (by simpa [g] using hg0))
    have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
    have hdense_n : Dense {s : Fin n → ℝ | MvPolynomial.eval s g.leadingCoeff ≠ 0} :=
      dense_mvPolynomial_eval_ne_zero_fin hlc
    obtain ⟨s, hsU₁, hslc⟩ := dense_iff_inter_open.mp hdense_n U₁ hU₁ ⟨Fin.tail v, hv₁⟩
    let q : Polynomial ℝ := Polynomial.map (MvPolynomial.eval s) g
    have hq : q ≠ 0 := by
      intro hq0
      have hcoeff := congrArg (fun r : Polynomial ℝ ↦ r.coeff g.natDegree) hq0
      rw [Polynomial.coeff_zero, Polynomial.coeff_map, Polynomial.coeff_natDegree] at hcoeff
      exact hslc hcoeff
    have hcodis :=
      (Polynomial.eventually_eval_ne_zero_codiscrete hq).filter_mono (nhdsNE_le_codiscrete (v 0))
    have hU₀_mem : U₀ ∈ 𝓝[≠] (v 0) := nhdsWithin_le_nhds (hU₀.mem_nhds hv₀)
    obtain ⟨y, hyq, hyU₀⟩ := (hcodis.and hU₀_mem).exists
    refine ⟨Fin.cons y s, hsub (Set.mk_mem_prod hyU₀ hsU₁), ?_⟩
    rw [Set.mem_ofPred_eq, MvPolynomial.eval_eq_eval_mv_eval']
    exact hyq

/-- For any finite type `ι` and nonzero `f : MvPolynomial ι ℝ`, the nonvanishing locus
`{w : ι → ℝ | MvPolynomial.eval w f ≠ 0}` is dense in `ι → ℝ`. -/
theorem dense_mvPolynomial_eval_ne_zero {ι : Type*} [Finite ι] {f : MvPolynomial ι ℝ}
    (hf : f ≠ 0) : Dense {w : ι → ℝ | MvPolynomial.eval w f ≠ 0} := by
  cases nonempty_fintype ι
  let e := Fintype.equivFin ι
  let f' : MvPolynomial (Fin (Fintype.card ι)) ℝ := MvPolynomial.rename e f
  have hf' : f' ≠ 0 := by
    intro h0
    exact hf (MvPolynomial.rename_injective e e.injective (by simpa [f'] using h0))
  have hdense' := dense_mvPolynomial_eval_ne_zero_fin hf'
  rw [dense_iff_inter_open] at hdense' ⊢
  intro U hU ⟨v, hv⟩
  let φ : (Fin (Fintype.card ι) → ℝ) → (ι → ℝ) := fun w i ↦ w (e i)
  have hφ : Continuous φ := continuous_pi fun i ↦ continuous_apply (e i)
  have hv' : (fun j ↦ v (e.symm j)) ∈ φ ⁻¹' U := by
    simpa [φ] using hv
  obtain ⟨w', hw'U, hw'f⟩ := hdense' (φ ⁻¹' U) (hU.preimage hφ) ⟨_, hv'⟩
  refine ⟨φ w', hw'U, ?_⟩
  rw [Set.mem_ofPred_eq] at hw'f ⊢
  simpa [f', φ, MvPolynomial.eval_rename, Function.comp_def] using hw'f

/-- Any nonzero real multivariate polynomial in finitely many variables takes a nonzero value. -/
theorem exists_eval_ne_zero_of_ne_zero {ι : Type*} [Finite ι] {f : MvPolynomial ι ℝ}
    (hf : f ≠ 0) : ∃ w : ι → ℝ, MvPolynomial.eval w f ≠ 0 := by
  obtain ⟨w, -, hw⟩ :=
    dense_iff_inter_open.mp (dense_mvPolynomial_eval_ne_zero hf) Set.univ isOpen_univ
      ⟨fun _ ↦ 0, Set.mem_univ _⟩
  exact ⟨w, hw⟩

/-- Nonvanishing locus of a nonzero polynomial in `EuclideanSpace ℝ (Fin n)` is dense. -/
theorem dense_evalPoint_ne_zero {n : ℕ} {f : MvPolynomial (Fin n) ℝ} (hf : f ≠ 0) :
    Dense {x : EuclideanSpace ℝ (Fin n) | evalPoint x f ≠ 0} := by
  have hcont : Continuous (fun w : Fin n → ℝ ↦ (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))) :=
    PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hx⟩
  obtain ⟨w, hwU, hwf⟩ :=
    dense_iff_inter_open.mp (dense_mvPolynomial_eval_ne_zero hf) _ (hU.preimage hcont)
      ⟨fun j ↦ x j, by simpa [evalPoint_def] using hx⟩
  exact ⟨WithLp.toLp 2 w, hwU, by simpa [evalPoint_def] using hwf⟩

/-- Nonvanishing locus of a nonzero configuration polynomial in `Fin m → ℝ^n` is dense. -/
theorem dense_evalConfig_ne_zero {m n : ℕ} {f : MvPolynomial (Fin m × Fin n) ℝ} (hf : f ≠ 0) :
    Dense {a : Fin m → EuclideanSpace ℝ (Fin n) | evalConfig a f ≠ 0} := by
  have hcont : Continuous
      (fun w : Fin m × Fin n → ℝ ↦
        (fun i : Fin m ↦ (WithLp.toLp 2 (fun j : Fin n ↦ w (i, j)) :
          EuclideanSpace ℝ (Fin n)))) := by
    refine continuous_pi fun i ↦ ?_
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp ?_
    exact continuous_pi fun j ↦ continuous_apply (i, j)
  rw [dense_iff_inter_open]
  intro U hU ⟨a, ha⟩
  obtain ⟨w, hwU, hwf⟩ :=
    dense_iff_inter_open.mp (dense_mvPolynomial_eval_ne_zero hf) _ (hU.preimage hcont)
      ⟨fun p ↦ a p.1 p.2, by simpa [evalConfig_def] using ha⟩
  refine ⟨fun i ↦ WithLp.toLp 2 (fun j ↦ w (i, j)), hwU, ?_⟩
  simpa [evalConfig_def] using hwf

/-! ### Irreducibility and elimination for the unit-sphere polynomial -/

/-- The unit-sphere polynomial `(∑ j : Fin n, X j ^ 2) - 1` in `n` real variables. -/
def unitSpherePoly (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  (∑ j : Fin n, MvPolynomial.X j ^ 2) - 1

theorem unitSpherePoly_def (n : ℕ) :
    unitSpherePoly n = (∑ j : Fin n, MvPolynomial.X j ^ 2) - 1 := rfl

@[simp]
theorem eval_unitSpherePoly {n : ℕ} (v : Fin n → ℝ) :
    MvPolynomial.eval v (unitSpherePoly n) = (∑ j : Fin n, v j ^ 2) - 1 := by
  simp [unitSpherePoly]

private lemma finSuccEquiv_unitSpherePoly (m : ℕ) :
    MvPolynomial.finSuccEquiv ℝ (m + 1) (unitSpherePoly (m + 2)) =
      Polynomial.X ^ 2 -
        Polynomial.C (1 - ∑ j : Fin (m + 1), MvPolynomial.X j ^ 2) := by
  rw [unitSpherePoly, map_sub, map_sum, map_one, Fin.sum_univ_succ]
  simp only [map_pow, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
  have hC :
      Polynomial.C
          ((1 : MvPolynomial (Fin (m + 1)) ℝ) -
            ∑ j : Fin (m + 1), MvPolynomial.X j ^ 2) =
        1 - ∑ j : Fin (m + 1),
          Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) ℝ) ^ 2 := by
    simp only [map_sub, map_one, map_sum, map_pow]
  rw [hC]
  ring

private lemma eq_zero_of_sq_eq_sq_mul_one_sub_sum_sq {m : ℕ}
    {p₀ p₁ : MvPolynomial (Fin (m + 1)) ℝ}
    (h : p₀ ^ 2 = p₁ ^ 2 * (1 - ∑ j : Fin (m + 1), MvPolynomial.X j ^ 2)) :
    p₀ = 0 ∧ p₁ = 0 := by
  suffices hp₁ : p₁ = 0 by
    refine ⟨?_, hp₁⟩
    rw [hp₁, zero_pow two_ne_zero, zero_mul, sq_eq_zero_iff] at h
    exact h
  by_contra hp₁
  let e := MvPolynomial.finSuccEquiv ℝ m
  let B := MvPolynomial (Fin m) ℝ
  let c : MvPolynomial (Fin (m + 1)) ℝ := 1 - ∑ j : Fin (m + 1), MvPolynomial.X j ^ 2
  let d : B := 1 - ∑ j : Fin m, MvPolynomial.X j ^ 2
  have hec : e c = -Polynomial.X ^ 2 + Polynomial.C d := by
    rw [show c = 1 - ∑ j : Fin (m + 1), MvPolynomial.X j ^ 2 from rfl]
    rw [map_sub, map_one, map_sum, Fin.sum_univ_succ]
    simp only [e, map_pow, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
    have hd : Polynomial.C d =
        1 - ∑ j : Fin m, Polynomial.C (MvPolynomial.X j) ^ 2 := by
      simp only [d, map_sub, map_one, map_sum, map_pow]
    rw [hd]
    ring
  have hX2_eq : (-Polynomial.X ^ 2 : Polynomial B) = Polynomial.C (-1 : B) * Polynomial.X ^ 2 := by
    simp
  have hdeg_c : (e c).natDegree = 2 := by
    rw [hec, add_comm]
    have hdegX2 : (-Polynomial.X ^ 2 : Polynomial B).natDegree = 2 := by
      rw [hX2_eq, Polynomial.natDegree_C_mul_X_pow 2 (-1 : B) (neg_ne_zero.mpr one_ne_zero)]
    have hlt : (Polynomial.C d).natDegree < (-Polynomial.X ^ 2 : Polynomial B).natDegree := by
      rw [Polynomial.natDegree_C, hdegX2]
      omega
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, hdegX2]
  have hlc_c : (e c).leadingCoeff = (-1 : B) := by
    rw [Polynomial.leadingCoeff, hdeg_c, hec]
    simp
  have hq : e p₀ ^ 2 = e p₁ ^ 2 * e c := by
    have := congrArg e h
    simpa [map_pow, map_mul, c] using this
  have hq₁ : e p₁ ≠ 0 := by
    intro h0
    exact hp₁ (e.injective (by simpa using h0))
  have hlc_eq : (e p₀).leadingCoeff ^ 2 = (e p₁).leadingCoeff ^ 2 * (-1 : B) := by
    have := congrArg Polynomial.leadingCoeff hq
    rw [Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_pow, hlc_c] at this
    exact this
  have hsum : (e p₀).leadingCoeff ^ 2 + (e p₁).leadingCoeff ^ 2 = 0 := by
    rw [hlc_eq]
    ring
  have hlc₁ : (e p₁).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq₁
  obtain ⟨w, hw⟩ := exists_eval_ne_zero_of_ne_zero hlc₁
  have heval := congrArg (MvPolynomial.eval w) hsum
  simp only [map_add, map_pow, map_zero] at heval
  nlinarith [sq_nonneg (MvPolynomial.eval w (e p₀).leadingCoeff), sq_pos_of_ne_zero hw]

/-- For `n ≥ 2`, the unit-sphere polynomial `∑_j X_j^2 - 1` is irreducible in
`MvPolynomial (Fin n) ℝ`. -/
theorem unitSpherePoly_irreducible {n : ℕ} (hn : 2 ≤ n) : Irreducible (unitSpherePoly n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let e := MvPolynomial.finSuccEquiv ℝ m.succ
  set c : MvPolynomial (Fin (m + 1)) ℝ := 1 - ∑ j : Fin (m + 1), MvPolynomial.X j ^ 2
  set P : Polynomial (MvPolynomial (Fin (m + 1)) ℝ) := Polynomial.X ^ 2 - Polynomial.C c
  have hP_monic : P.Monic := by
    rw [show P = Polynomial.X ^ 2 + Polynomial.C (-c) by simp [P, sub_eq_add_neg]]
    exact Polynomial.monic_X_pow_add_C (-c) (by omega)
  have hP_natDeg : P.natDegree = 2 := by
    rw [show P = Polynomial.X ^ 2 + Polynomial.C (-c) by simp [P, sub_eq_add_neg]]
    exact Polynomial.natDegree_X_pow_add_C
  have hP_irred : Irreducible P := by
    refine ⟨?_, ?_⟩
    · intro hunit
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
      omega
    · intro f g hfg
      by_contra hnot
      rw [not_or] at hnot
      obtain ⟨hf_nu, hg_nu⟩ := hnot
      have hf0 : f ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hfg
        exact hP_monic.ne_zero hfg
      have hg0 : g ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hfg
        exact hP_monic.ne_zero hfg
      have hlc_fg : f.leadingCoeff * g.leadingCoeff = 1 := by
        have := congrArg Polynomial.leadingCoeff hfg
        rw [Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff] at this
        exact this.symm
      have hdeg_fg : f.natDegree + g.natDegree = 2 := by
        have := congrArg Polynomial.natDegree hfg
        rw [Polynomial.natDegree_mul hf0 hg0, hP_natDeg] at this
        exact this.symm
      have hf_pos : 0 < f.natDegree := by
        by_contra h0
        have hfd : f.natDegree = 0 := by omega
        have hfC : f = Polynomial.C f.leadingCoeff := by
          rw [Polynomial.leadingCoeff, hfd]
          exact Polynomial.eq_C_of_natDegree_eq_zero hfd
        have hfu : IsUnit f.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨g.leadingCoeff, hlc_fg⟩
        exact hf_nu (hfC ▸ hfu.map Polynomial.C)
      have hg_pos : 0 < g.natDegree := by
        by_contra h0
        have hgd : g.natDegree = 0 := by omega
        have hgC : g = Polynomial.C g.leadingCoeff := by
          rw [Polynomial.leadingCoeff, hgd]
          exact Polynomial.eq_C_of_natDegree_eq_zero hgd
        have hgu : IsUnit g.leadingCoeff :=
          isUnit_iff_exists_inv.mpr
            ⟨f.leadingCoeff, (mul_comm g.leadingCoeff f.leadingCoeff).trans hlc_fg⟩
        exact hg_nu (hgC ▸ hgu.map Polynomial.C)
      have hf_deg1 : f.natDegree = 1 := by omega
      have hg_deg1 : g.natDegree = 1 := by omega
      have hf_eq : f = Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) :=
        Polynomial.eq_X_add_C_of_natDegree_le_one hf_deg1.le
      have hg_eq : g = Polynomial.C (g.coeff 1) * Polynomial.X + Polynomial.C (g.coeff 0) :=
        Polynomial.eq_X_add_C_of_natDegree_le_one hg_deg1.le
      have hfg_exp :
          f * g =
            Polynomial.C (f.coeff 1 * g.coeff 1) * Polynomial.X ^ 2 +
              Polynomial.C (f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0) * Polynomial.X +
              Polynomial.C (f.coeff 0 * g.coeff 0) := by
        nth_rw 1 [hf_eq]
        nth_rw 1 [hg_eq]
        simp only [map_add, map_mul]
        ring
      have hfg_poly :
          Polynomial.X ^ 2 - Polynomial.C c =
            Polynomial.C (f.coeff 1 * g.coeff 1) * Polynomial.X ^ 2 +
              Polynomial.C (f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0) * Polynomial.X +
              Polynomial.C (f.coeff 0 * g.coeff 0) := by
        simpa [P, hfg_exp] using hfg
      have h0' : f.coeff 0 * g.coeff 0 = -c := by
        have hc0 := congrArg (fun p : Polynomial _ ↦ p.coeff 0) hfg_poly
        simp [-map_mul] at hc0
        exact hc0.symm
      have h1' : f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 = 0 := by
        have hc1 := congrArg (fun p : Polynomial _ ↦ p.coeff 1) hfg_poly
        simp [-map_mul] at hc1
        exact hc1.symm
      have h2' : f.coeff 1 * g.coeff 1 = 1 := by
        have hc2 := congrArg (fun p : Polynomial _ ↦ p.coeff 2) hfg_poly
        simp [-map_mul] at hc2
        exact hc2.symm
      have hsq : (f.coeff 0 * g.coeff 1) ^ 2 = (1 : MvPolynomial (Fin (m + 1)) ℝ) ^ 2 * c := by
        have hfg' : f.coeff 0 * g.coeff 1 = -(f.coeff 1 * g.coeff 0) := by
          linear_combination h1'
        calc
          (f.coeff 0 * g.coeff 1) ^ 2
              = (f.coeff 0 * g.coeff 1) * (f.coeff 0 * g.coeff 1) := sq _
          _ = (f.coeff 0 * g.coeff 1) * (-(f.coeff 1 * g.coeff 0)) := by rw [hfg']
          _ = -(f.coeff 0 * g.coeff 0) * (f.coeff 1 * g.coeff 1) := by ring
          _ = 1 ^ 2 * c := by rw [h0', h2']; ring
      have hzero := (eq_zero_of_sq_eq_sq_mul_one_sub_sum_sq hsq).2
      exact one_ne_zero hzero
  refine ⟨fun hu ↦ hP_irred.not_isUnit ?_, fun f g hfg ↦ ?_⟩
  · simpa [P, c, ← finSuccEquiv_unitSpherePoly] using hu.map e.toRingHom
  · have hfg' := congrArg e hfg
    rw [map_mul, finSuccEquiv_unitSpherePoly] at hfg'
    rcases hP_irred.isUnit_or_isUnit hfg' with hf | hg
    · exact Or.inl (by simpa [e] using hf.map e.symm.toRingHom)
    · exact Or.inr (by simpa [e] using hg.map e.symm.toRingHom)

/-- General criterion preventing `unitSpherePoly n` from dividing a quadratic polynomial. -/
theorem not_unitSpherePoly_dvd_of_totalDegree_le_two {n : ℕ} (hn : 2 ≤ n)
    {g : MvPolynomial (Fin n) ℝ} (hg0 : g ≠ 0) (hg_deg : g.totalDegree ≤ 2)
    (heval0 : MvPolynomial.eval 0 g = -∑ i : Fin n, g.coeff (Finsupp.single i 2)) :
    ¬ unitSpherePoly n ∣ g := by
  rintro ⟨q, hq⟩
  have hsph0 : unitSpherePoly n ≠ 0 := (unitSpherePoly_irreducible hn).ne_zero
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hq
    exact hg0 hq
  have hsph_deg : 2 ≤ (unitSpherePoly n).totalDegree := by
    let i0 : Fin n := ⟨0, by omega⟩
    have hcoeff : (unitSpherePoly n).coeff (Finsupp.single i0 2) = 1 := by
      simp only [unitSpherePoly, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_one]
      have hne0 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i0 2 := by
        intro h
        have := congrArg (fun d : Fin n →₀ ℕ ↦ d i0) h
        simp at this
      simp [hne0, Finsupp.single_left_inj (by decide : (2 : ℕ) ≠ 0)]
    have hmem : Finsupp.single i0 2 ∈ (unitSpherePoly n).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
    simpa using MvPolynomial.le_totalDegree hmem
  have hmul_deg := MvPolynomial.totalDegree_mul_of_isDomain hsph0 hq0
  rw [← hq] at hmul_deg
  have hq_deg0 : q.totalDegree = 0 := by omega
  obtain hqC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hq_deg0
  set c : ℝ := q.coeff 0
  have hc0 : c ≠ 0 := by
    intro h0
    apply hq0
    rw [hqC, h0, map_zero]
  rw [hqC] at hq
  have hcoeff_i : ∀ i : Fin n, g.coeff (Finsupp.single i 2) = c := by
    intro i
    have hne0 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 2 := by
      intro h
      have := congrArg (fun d : Fin n →₀ ℕ ↦ d i) h
      simp at this
    rw [hq, mul_comm]
    simp only [unitSpherePoly, mul_sub, mul_one, MvPolynomial.coeff_sub, Finset.mul_sum,
      MvPolynomial.coeff_sum, MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_C]
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne0 h).elim), sub_zero]
    have hterm : ∀ j : Fin n,
        (if Finsupp.single j 2 = Finsupp.single i 2 then c else 0) = if j = i then c else 0 := by
      intro j
      by_cases hji : j = i <;> simp [hji, Finsupp.single_left_inj (by decide : (2 : ℕ) ≠ 0)]
    simp_rw [hterm]
    simp
  have heval_rhs : MvPolynomial.eval 0 (unitSpherePoly n * MvPolynomial.C c) = -c := by
    simp [unitSpherePoly]
  nth_rw 1 [hq] at heval0
  rw [heval_rhs] at heval0
  simp_rw [hcoeff_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at heval0
  have hmul0 : ((n : ℝ) - 1) * c = 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact hc0 ((mul_eq_zero.mp hmul0).resolve_left hn1)

/-- For `n ≥ 2`, `unitSpherePoly n` does not divide any nonzero quadratic form of the shape
`∑ γ_ii (X_i^2 - 1) + ∑_{i<j} γ_ij X_i X_j`. -/
theorem not_unitSpherePoly_dvd_quadForm {n : ℕ} (hn : 2 ≤ n) (γdiag : Fin n → ℝ)
    (γoff : Fin n → Fin n → ℝ)
    (hg : (∑ i : Fin n, MvPolynomial.C (γdiag i) * (MvPolynomial.X i ^ 2 - 1)) +
      ∑ i : Fin n, ∑ j : Fin n,
        (if i < j then MvPolynomial.C (γoff i j) * MvPolynomial.X i * MvPolynomial.X j else 0) ≠
      0) :
    ¬ unitSpherePoly n ∣
      ((∑ i : Fin n, MvPolynomial.C (γdiag i) * (MvPolynomial.X i ^ 2 - 1)) +
        ∑ i : Fin n, ∑ j : Fin n,
          (if i < j then MvPolynomial.C (γoff i j) * MvPolynomial.X i * MvPolynomial.X j
            else 0)) := by
  let g : MvPolynomial (Fin n) ℝ :=
    (∑ i : Fin n, MvPolynomial.C (γdiag i) * (MvPolynomial.X i ^ 2 - 1)) +
      ∑ i : Fin n, ∑ j : Fin n,
        (if i < j then MvPolynomial.C (γoff i j) * MvPolynomial.X i * MvPolynomial.X j else 0)
  have hdeg : g.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · simp
      · simp
    · refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
        MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
      split_ifs
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 : (MvPolynomial.C (γoff i j) * MvPolynomial.X i).totalDegree ≤ 1 := by
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          exact (MvPolynomial.totalDegree_X _).le
        have h2 : (MvPolynomial.X j : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_X _).le
        exact add_le_add h1 h2
      · rw [MvPolynomial.totalDegree_zero]
        omega
  have hcoeff : ∀ k : Fin n, g.coeff (Finsupp.single k 2) = γdiag k := by
    intro k
    have hne0 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single k 2 := by
      intro h
      have := congrArg (fun d : Fin n →₀ ℕ ↦ d k) h
      simp at this
    have hoff : ∀ i j : Fin n, i < j →
        (MvPolynomial.C (γoff i j) * MvPolynomial.X i * MvPolynomial.X j :
          MvPolynomial (Fin n) ℝ).coeff (Finsupp.single k 2) = 0 := by
      intro i j hij
      rw [mul_assoc, MvPolynomial.C_mul', MvPolynomial.coeff_smul, smul_eq_mul]
      have hXij : (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin n) ℝ) =
          MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
        simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
      rw [hXij, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single i 1 + Finsupp.single j 1 ≠ Finsupp.single k 2 := by
        intro h
        have hi := congrArg (fun d : Fin n →₀ ℕ ↦ d i) h
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_apply] at hi
        rw [ite_eq_right_iff.mpr (fun hji ↦ (hij.ne' hji).elim)] at hi
        by_cases hik : k = i <;> simp [hik] at hi
      simp [hne]
    simp only [g, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum]
    have hsum1 : ∑ i : Fin n,
        (MvPolynomial.C (γdiag i) * (MvPolynomial.X i ^ 2 - 1)).coeff (Finsupp.single k 2) =
        γdiag k := by
      have hterm : ∀ i : Fin n,
          (MvPolynomial.C (γdiag i) * (MvPolynomial.X i ^ 2 - 1)).coeff (Finsupp.single k 2) =
            if i = k then γdiag i else 0 := by
        intro i
        rw [mul_sub, mul_one, MvPolynomial.coeff_sub, MvPolynomial.C_mul_X_pow_eq_monomial,
          MvPolynomial.coeff_monomial, MvPolynomial.coeff_C,
          ite_eq_right_iff.mpr (fun h ↦ (hne0 h).elim), sub_zero]
        by_cases hik : i = k <;> simp [hik, Finsupp.single_left_inj (by decide : (2 : ℕ) ≠ 0)]
      simp_rw [hterm]
      simp
    have hsum2 : ∑ i : Fin n, ∑ j : Fin n,
        (if i < j then MvPolynomial.C (γoff i j) * MvPolynomial.X i * MvPolynomial.X j
          else 0).coeff (Finsupp.single k 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hij
      · exact hoff i j hij
      · simp
    rw [hsum1, hsum2, add_zero]
  have heval0 : MvPolynomial.eval 0 g = -∑ i : Fin n, g.coeff (Finsupp.single i 2) := by
    simp_rw [hcoeff]
    dsimp only [g]
    rw [map_add, map_sum, map_sum]
    have h1 : ∑ i : Fin n,
        MvPolynomial.eval 0 (MvPolynomial.C (γdiag i) * (MvPolynomial.X i ^ 2 - 1)) =
        -∑ i : Fin n, γdiag i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    have h2 : ∑ i : Fin n, MvPolynomial.eval 0 (∑ j : Fin n,
        (if i < j then MvPolynomial.C (γoff i j) * MvPolynomial.X i * MvPolynomial.X j
          else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs <;> simp
    rw [h1, h2, add_zero]
  exact not_unitSpherePoly_dvd_of_totalDegree_le_two hn hg hdeg heval0

/-- If a prime ideal `Q ⊆ ℝ[Fin n]` (`n ≥ 2`) contains `unitSpherePoly n` and another polynomial `g`
not divisible by `unitSpherePoly n`, then `trdeg ℝ (ℝ[Fin n] ⧸ Q) ≤ n - 2`. -/
theorem trdeg_quotient_le_sub_two_of_unitSpherePoly {n : ℕ} (hn : 2 ≤ n)
    {Q : Ideal (MvPolynomial (Fin n) ℝ)} (hQ : Q.IsPrime)
    (hsph : unitSpherePoly n ∈ Q) {g : MvPolynomial (Fin n) ℝ}
    (hg : g ∈ Q) (hndvd : ¬ unitSpherePoly n ∣ g) :
    Algebra.trdeg ℝ (MvPolynomial (Fin n) ℝ ⧸ Q) ≤ ((n - 2 : ℕ) : Cardinal) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have : Q.IsPrime := hQ
  let e := MvPolynomial.finSuccEquiv ℝ (m + 1)
  let c : MvPolynomial (Fin (m + 1)) ℝ := 1 - ∑ j : Fin (m + 1), MvPolynomial.X j ^ 2
  let S₀ : Polynomial (MvPolynomial (Fin (m + 1)) ℝ) := Polynomial.X ^ 2 - Polynomial.C c
  have hS₀ : S₀ = e (unitSpherePoly (m + 2)) := (finSuccEquiv_unitSpherePoly m).symm
  have hS₀_monic : S₀.Monic := by
    rw [show S₀ = Polynomial.X ^ 2 + Polynomial.C (-c) by simp [S₀, sub_eq_add_neg]]
    exact Polynomial.monic_X_pow_add_C (-c) (by omega)
  have hS₀_deg : S₀.degree = 2 := by
    rw [show S₀ = Polynomial.X ^ 2 + Polynomial.C (-c) by simp [S₀, sub_eq_add_neg]]
    exact Polynomial.degree_X_pow_add_C (by omega) (-c)
  let q := e g /ₘ S₀
  let rem := e g %ₘ S₀
  have hdiv : rem + S₀ * q = e g := Polynomial.modByMonic_add_div (e g) S₀
  have hrem_ne : rem ≠ 0 := by
    intro h0
    rw [h0, zero_add] at hdiv
    apply hndvd
    refine ⟨e.symm q, ?_⟩
    apply e.injective
    rw [map_mul, e.apply_symm_apply, ← hS₀, hdiv]
  have hrem_deg : rem.natDegree ≤ 1 := by
    by_cases hrem0 : rem = 0
    · exact (hrem_ne hrem0).elim
    · have hlt : rem.degree < S₀.degree := Polynomial.degree_modByMonic_lt (e g) hS₀_monic
      rw [hS₀_deg, Polynomial.degree_eq_natDegree hrem0] at hlt
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
  let p₀ : MvPolynomial (Fin (m + 1)) ℝ := rem.coeff 0
  let p₁ : MvPolynomial (Fin (m + 1)) ℝ := rem.coeff 1
  have hrem_eq : rem = Polynomial.C p₁ * Polynomial.X + Polynomial.C p₀ :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hrem_deg
  have hp₀₁ : p₀ ≠ 0 ∨ p₁ ≠ 0 := by
    by_contra hboth
    rw [not_or, not_ne_iff, not_ne_iff] at hboth
    apply hrem_ne
    rw [hrem_eq, hboth.1, hboth.2, map_zero, zero_mul, zero_add]
  let r : MvPolynomial (Fin (m + 1)) ℝ := p₀ ^ 2 - p₁ ^ 2 * c
  have hr_ne : r ≠ 0 := by
    intro h0
    have hsq : p₀ ^ 2 = p₁ ^ 2 * c := sub_eq_zero.mp h0
    have ⟨hp0, hp1⟩ := eq_zero_of_sq_eq_sq_mul_one_sub_sum_sq hsq
    rcases hp₀₁ with h | h <;> exact h (by assumption)
  have hrem_mem : e.symm rem ∈ Q := by
    have hsymm := congrArg e.symm hdiv
    rw [map_add, map_mul, e.symm_apply_apply, hS₀, e.symm_apply_apply] at hsymm
    have hsub : e.symm rem = g - unitSpherePoly (m + 2) * e.symm q :=
      eq_sub_of_add_eq hsymm
    rw [hsub]
    exact Q.sub_mem hg (Q.mul_mem_right _ hsph)
  have hCr_eq :
      Polynomial.C r =
        rem * (Polynomial.C p₀ - Polynomial.C p₁ * Polynomial.X) +
          S₀ * Polynomial.C (p₁ ^ 2) := by
    rw [hrem_eq]
    simp only [r, S₀, map_sub, map_pow, map_mul]
    ring
  have heCr_mem : MvPolynomial.rename Fin.succ r ∈ Q := by
    have hrename : e (MvPolynomial.rename Fin.succ r) = Polynomial.C r := by
      clear hr_ne hrem_mem hrem_ne hdiv hCr_eq
      induction r using MvPolynomial.induction_on with
      | C a =>
        simp only [e, MvPolynomial.rename_C, MvPolynomial.finSuccEquiv_apply,
          MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
      | add a b ha hb => simp [ha, hb]
      | mul_X a j ha =>
        simp only [e, map_mul, MvPolynomial.rename_X, ha, MvPolynomial.finSuccEquiv_X_succ]
    have hmem2 : e.symm (Polynomial.C r) ∈ Q := by
      rw [hCr_eq, map_add, map_mul, map_mul, hS₀, e.symm_apply_apply]
      exact Q.add_mem (Q.mul_mem_right _ hrem_mem) (Q.mul_mem_right _ hsph)
    rwa [← hrename, e.symm_apply_apply] at hmem2
  let D := MvPolynomial (Fin (m + 2)) ℝ ⧸ Q
  let u : Fin (m + 1) → D := fun j ↦ Ideal.Quotient.mk Q (MvPolynomial.X j.succ)
  let v : D := Ideal.Quotient.mk Q (MvPolynomial.X 0)
  have hu_dep : ¬ AlgebraicIndependent ℝ u := by
    intro hind
    have haeval : MvPolynomial.aeval u r = 0 := by
      have hhom :
          (MvPolynomial.aeval u : MvPolynomial (Fin (m + 1)) ℝ →ₐ[ℝ] D) =
            (Ideal.Quotient.mkₐ ℝ Q).comp
              (MvPolynomial.rename Fin.succ :
                MvPolynomial (Fin (m + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin (m + 2)) ℝ) := by
        refine MvPolynomial.algHom_ext fun j ↦ ?_
        simp [u, Ideal.Quotient.mkₐ_eq_mk]
      have hcomp := congrArg (fun φ ↦ φ r) hhom
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at hcomp
      rw [hcomp, Ideal.Quotient.eq_zero_iff_mem]
      exact heCr_mem
    exact hr_ne (hind.eq_zero_of_aeval_eq_zero r haeval)
  let S : Subalgebra ℝ D := Algebra.adjoin ℝ (Set.range u)
  have hS_le : Algebra.trdeg ℝ S ≤ (m : Cardinal) := by
    have h1 :=
      trdeg_adjoin_union_range_le_card_sub_one_of_not_algebraicIndependent
        (⊥ : Subalgebra ℝ D) u ?_
    · rw [adjoin_bot_union_eq, trdeg_bot, zero_add] at h1
      simpa [S] using h1
    · intro hind
      apply hu_dep
      exact hind.restrictScalars (RingHom.injective (algebraMap ℝ (⊥ : Subalgebra ℝ D)))
  have hv_alg : IsAlgebraic S v := by
    let c0Val : D := (∑ j : Fin (m + 1), u j ^ 2) - 1
    have hc0_mem : c0Val ∈ S :=
      S.sub_mem (S.sum_mem fun j _ ↦ S.pow_mem (Algebra.subset_adjoin ⟨j, rfl⟩) 2) S.one_mem
    have hv_eq : ((1 : S) : D) * v ^ 2 + ((0 : S) : D) * v + ((⟨c0Val, hc0_mem⟩ : S) : D) = 0 := by
      have hsph0 : Ideal.Quotient.mk Q (unitSpherePoly (m + 2)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hsph
      have hsph1 : v ^ 2 + (∑ j : Fin (m + 1), u j ^ 2) - 1 = 0 := by
        simpa [unitSpherePoly, Fin.sum_univ_succ, u, v] using hsph0
      change 1 * v ^ 2 + 0 * v + ((∑ j : Fin (m + 1), u j ^ 2) - 1) = 0
      linear_combination hsph1
    exact isAlgebraic_of_quadratic S one_ne_zero hv_eq
  have hSv : Algebra.trdeg ℝ (Algebra.adjoin ℝ ((S : Set D) ∪ ({v} : Set D))) =
      Algebra.trdeg ℝ S :=
    trdeg_adjoin_union_singleton_eq_of_isAlgebraic S hv_alg
  have htop : Algebra.adjoin ℝ ((S : Set D) ∪ ({v} : Set D)) = ⊤ := by
    rw [eq_top_iff, ← adjoin_quotientMk_X_eq_top (K := ℝ) Q, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ ?_ i
    · exact Algebra.subset_adjoin (Or.inr rfl)
    · intro j
      exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin ⟨j, rfl⟩))
  have hD_eq : Algebra.trdeg ℝ D = Algebra.trdeg ℝ S := by
    rw [← trdeg_top (K := ℝ) (A := D), ← htop, hSv]
  simpa using hD_eq.le.trans hS_le

end

end Papers.arxiv_2310_09261
