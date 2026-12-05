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
public import Papers.arxiv_2304_07701.GroebnerChar

import PaperLib.Algebra.MvPolynomial.Taylor
import PaperLib.RingTheory.FittingIdeal.McCoy
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.MvPolynomial.RestrictSupport

/-!
# Taylor-Shift Nullstellensatz via Dominant-Monic Gröbner Bases (`arXiv:2304.07701`, Section 4)

This module formalizes the Taylor-shift vanishing ideal `taylorGridIdeal` and the Section 4
Gröbner-basis Nullstellensatz over arbitrary commutative rings from Yang Xu, Haibin Kan, and
Guangyue Han, *A Gröbner Basis Approach to Combinatorial Nullstellensatz*.

## Main declarations

* `Papers.arxiv_2304_07701.taylorShiftIdeal`, `Papers.arxiv_2304_07701.taylorGridIdeal`,
  `Papers.arxiv_2304_07701.taylorGridIdeal_eq_iInf`: Taylor-shift ideal `J_a` at a point and
  grid ideal `Q` over a finite grid `∏ i, S i`.
* `Papers.arxiv_2304_07701.zeta1`, `Papers.arxiv_2304_07701.zeta2`,
  `Papers.arxiv_2304_07701.taylorGridIndex`,
  `Papers.arxiv_2304_07701.ncard_taylorGridIndex_eq_zeta1`: remainder-dimension invariants
  `ζ₁`, `ζ₂` and the grid index set `G`.
* `Papers.arxiv_2304_07701.quotient_taylorShiftIdeal_linearEquiv`,
  `Papers.arxiv_2304_07701.quotient_taylorGridIdeal_linearEquiv`,
  `Papers.arxiv_2304_07701.minGenRank_quotient_taylorGridIdeal`: `Lemma 4.1`.
* `Papers.arxiv_2304_07701.zeta1_le_zeta2_of_conditionF`,
  `Papers.arxiv_2304_07701.isDomGrobnerBasis_of_conditionF_of_zeta1_eq_zeta2`,
  `Papers.arxiv_2304_07701.zeta2_le_zeta1_of_isDomGrobnerBasis`,
  `Papers.arxiv_2304_07701.eq_zero_of_sum_mul_taylorShiftKernel_eq_zero`: `Lemma 4.2 (1)–(2)`.
* `Papers.arxiv_2304_07701.zeta1_le_zeta2_of_conditionD`,
  `Papers.arxiv_2304_07701.isDomGrobnerBasis_iff_zeta1_eq_zeta2_of_conditionD`,
  `Papers.arxiv_2304_07701.zeta1_eq_zeta2_and_conditionD_of_isDomGrobnerBasis`:
  `Theorem 4.1 (1)–(2)`.
* `Papers.arxiv_2304_07701.exists_linearCombination_and_maximal_of_zeta1_eq_zeta2_of_conditionD`:
  `Theorem 4.2`.

## Source correspondence

Corresponds to Section 4 (lines 419–544), including Lemma 4.1 (lines 430–447), Lemma 4.2
(lines 460–478), Theorem 4.1 (lines 489–529), and Theorem 4.2 (lines 536–540) of
`main.tex` (`arXiv:2304.07701`).

## Formalization Notes

* Section 2 (`main.tex` line 141) does not explicitly assume `1_R ≠ 0_R`, allowing the zero
  commutative ring `ZMod 1` (`1_R = 0_R`) on which `minGenRank = 0` even when `ζ₁ = 1`
  (`lemma41_zmod_one_counterexample`). Accordingly, `minGenRank_quotient_taylorGridIdeal` includes
  `[Nontrivial R]` (see `README.md#formalization-notes`, item 1), while
  `quotient_taylorGridIdeal_linearEquiv`,
  `moduleFree_quotient_taylorGridIdeal`, and `moduleFinite_quotient_taylorGridIdeal` hold over any
  `[CommRing R]`.
* `zeta2_le_zeta1_of_isDomGrobnerBasis` and Theorems 4.1–4.2 include `[NeZero n]`, matching
  Section 2 (`n ∈ ℤ⁺`); `eq_zero_of_sum_mul_taylorShiftKernel_eq_zero` holds for arbitrary
  `n : ℕ`.
-/

public section

namespace Papers.arxiv_2304_07701

open MvPolynomial Set
open scoped Pointwise nonZeroDivisors

/-! ### Core definitions: Taylor-shift ideals, `ζ₁`, `ζ₂`, and grid index `G` -/

section CoreDefs

/-- The remainder-dimension invariant `ζ₂(D) = |ℕⁿ - ∇(D)|`. -/
noncomputable def zeta2 {n : ℕ} (D : Set (Fin n →₀ ℕ)) : ℕ :=
  ((upperClosure D : Set (Fin n →₀ ℕ))ᶜ).ncard

/-- Definitional unfolding of `zeta2`. -/
theorem zeta2_def {n : ℕ} (D : Set (Fin n →₀ ℕ)) :
    zeta2 D = ((upperClosure D : Set (Fin n →₀ ℕ))ᶜ).ncard := by
  rw [zeta2]

/-- The grid remainder-dimension invariant `ζ₁ = ∑_{a ∈ ∏ Sᵢ} |ℕⁿ - ∇(Bₐ)|`. -/
noncomputable def zeta1 {n : ℕ} {R : Type*} (S : Fin n → Finset R)
    (B : (Fin n → R) → Set (Fin n →₀ ℕ)) : ℕ :=
  ∑ a ∈ Fintype.piFinset S, ((upperClosure (B a) : Set (Fin n →₀ ℕ))ᶜ).ncard

/-- Definitional unfolding of `zeta1`. -/
theorem zeta1_def {n : ℕ} {R : Type*} (S : Fin n → Finset R)
    (B : (Fin n → R) → Set (Fin n →₀ ℕ)) :
    zeta1 S B =
      ∑ a ∈ Fintype.piFinset S, ((upperClosure (B a) : Set (Fin n →₀ ℕ))ᶜ).ncard := by
  rw [zeta1]

/-- The grid index set `G = ⋃_{a ∈ ∏ Sᵢ} {a} × (ℕⁿ - ∇(Bₐ))`. -/
def taylorGridIndex {n : ℕ} {R : Type*} (S : Fin n → Finset R)
    (B : (Fin n → R) → Set (Fin n →₀ ℕ)) : Set ((Fin n → R) × (Fin n →₀ ℕ)) :=
  {p | (∀ i, p.1 i ∈ S i) ∧ p.2 ∈ (upperClosure (B p.1) : Set (Fin n →₀ ℕ))ᶜ}

/-- Definitional unfolding of `taylorGridIndex`. -/
theorem taylorGridIndex_def {n : ℕ} {R : Type*} (S : Fin n → Finset R)
    (B : (Fin n → R) → Set (Fin n →₀ ℕ)) :
    taylorGridIndex S B =
      {p | (∀ i, p.1 i ∈ S i) ∧ p.2 ∈ (upperClosure (B p.1) : Set (Fin n →₀ ℕ))ᶜ} := by
  rw [taylorGridIndex]

@[simp, grind =]
theorem mem_taylorGridIndex_iff {n : ℕ} {R : Type*} {S : Fin n → Finset R}
    {B : (Fin n → R) → Set (Fin n →₀ ℕ)} {p : (Fin n → R) × (Fin n →₀ ℕ)} :
    p ∈ taylorGridIndex S B ↔
      (∀ i, p.1 i ∈ S i) ∧ p.2 ∈ (upperClosure (B p.1) : Set (Fin n →₀ ℕ))ᶜ := by
  rw [taylorGridIndex_def]
  rfl

/-- Finiteness of the grid index set `taylorGridIndex S B` when each `(upperClosure (B a))ᶜ`
is finite. -/
theorem finite_taylorGridIndex {n : ℕ} {R : Type*} {S : Fin n → Finset R}
    {B : (Fin n → R) → Set (Fin n →₀ ℕ)}
    (hBfin : ∀ a : Fin n → R, (∀ i, a i ∈ S i) →
      ((upperClosure (B a) : Set (Fin n →₀ ℕ))ᶜ).Finite) :
    (taylorGridIndex S B).Finite := by
  have hunion : taylorGridIndex S B =
      ⋃ a ∈ (Fintype.piFinset S : Set (Fin n → R)),
        Prod.mk a '' (upperClosure (B a) : Set (Fin n →₀ ℕ))ᶜ := by
    ext ⟨a, α⟩
    simp [and_comm]
  rw [hunion]
  exact (Fintype.piFinset S).finite_toSet.biUnion fun a ha ↦
    (hBfin a (Fintype.mem_piFinset.mp ha)).image (Prod.mk a)

/-- Cardinality identity `|G| = ζ₁`. -/
theorem ncard_taylorGridIndex_eq_zeta1 {n : ℕ} {R : Type*} {S : Fin n → Finset R}
    {B : (Fin n → R) → Set (Fin n →₀ ℕ)}
    (hBfin : ∀ a : Fin n → R, (∀ i, a i ∈ S i) →
      ((upperClosure (B a) : Set (Fin n →₀ ℕ))ᶜ).Finite) :
    (taylorGridIndex S B).ncard = zeta1 S B := by
  classical
  let _ := (finite_taylorGridIndex hBfin).fintype
  let _ (a : ↥(Fintype.piFinset S)) := (hBfin a.1 (Fintype.mem_piFinset.mp a.2)).fintype
  let e : ↥(taylorGridIndex S B) ≃
      Σ a : ↥(Fintype.piFinset S), ↥((upperClosure (B a.1) : Set (Fin n →₀ ℕ))ᶜ) :=
    { toFun p := ⟨⟨p.1.1, Fintype.mem_piFinset.mpr (mem_taylorGridIndex_iff.mp p.2).1⟩,
        ⟨p.1.2, (mem_taylorGridIndex_iff.mp p.2).2⟩⟩
      invFun q := ⟨(q.1.1, q.2.1), mem_taylorGridIndex_iff.mpr
        ⟨Fintype.mem_piFinset.mp q.1.2, q.2.2⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [Finset.sum_coe_sort (Fintype.piFinset S)
    (fun a ↦ ((upperClosure (B a) : Set (Fin n →₀ ℕ))ᶜ).ncard), zeta1_def]

end CoreDefs

section TaylorIdeals

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The local Taylor-shift vanishing ideal `Jₐ = {f | supp(f(x + a)) ⊆ ∇(C)}`. -/
noncomputable def taylorShiftIdeal (a : Fin n → R) (C : Set (Fin n →₀ ℕ)) :
    Ideal (MvPolynomial (Fin n) R) :=
  (restrictSupportIdeal R (upperClosure C : Set (Fin n →₀ ℕ))
    (upperClosure C).upper').comap (taylor a).toRingHom

/-- Definitional unfolding of `taylorShiftIdeal`. -/
theorem taylorShiftIdeal_def (a : Fin n → R) (C : Set (Fin n →₀ ℕ)) :
    taylorShiftIdeal a C =
      (restrictSupportIdeal R (upperClosure C : Set (Fin n →₀ ℕ))
        (upperClosure C).upper').comap (taylor a).toRingHom := by
  rw [taylorShiftIdeal]

@[simp, grind =]
theorem mem_taylorShiftIdeal_iff {a : Fin n → R} {C : Set (Fin n →₀ ℕ)}
    {f : MvPolynomial (Fin n) R} :
    f ∈ taylorShiftIdeal a C ↔
      ((taylor a f).support : Set (Fin n →₀ ℕ)) ⊆ (upperClosure C : Set (Fin n →₀ ℕ)) := by
  rw [taylorShiftIdeal_def, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rfl

/-- The grid Taylor-shift ideal `Q = {f | ∀ a ∈ ∏ Sᵢ, f ∈ Jₐ}`. -/
def taylorGridIdeal (S : Fin n → Finset R) (B : (Fin n → R) → Set (Fin n →₀ ℕ)) :
    Ideal (MvPolynomial (Fin n) R) where
  carrier := {f | ∀ a : Fin n → R, (∀ i, a i ∈ S i) → f ∈ taylorShiftIdeal a (B a)}
  add_mem' ha hb a haS := (taylorShiftIdeal a (B a)).add_mem (ha a haS) (hb a haS)
  zero_mem' a _ := (taylorShiftIdeal a (B a)).zero_mem
  smul_mem' _ _ hf a haS := (taylorShiftIdeal a (B a)).smul_mem _ (hf a haS)

@[simp, grind =]
theorem mem_taylorGridIdeal_iff {S : Fin n → Finset R}
    {B : (Fin n → R) → Set (Fin n →₀ ℕ)} {f : MvPolynomial (Fin n) R} :
    f ∈ taylorGridIdeal S B ↔
      ∀ a : Fin n → R, (∀ i, a i ∈ S i) → f ∈ taylorShiftIdeal a (B a) :=
  Iff.rfl

/-- Expressing `taylorGridIdeal S B` as the infimum of local Taylor-shift ideals over the grid. -/
theorem taylorGridIdeal_eq_iInf (S : Fin n → Finset R)
    (B : (Fin n → R) → Set (Fin n →₀ ℕ)) :
    taylorGridIdeal S B =
      ⨅ a : {a : Fin n → R // ∀ i, a i ∈ S i}, taylorShiftIdeal a.1 (B a.1) := by
  ext f
  simp only [mem_taylorGridIdeal_iff, Ideal.mem_iInf]
  exact ⟨fun h a ↦ h a.1 a.2, fun h a ha ↦ h ⟨a, ha⟩⟩

end TaylorIdeals

/-! ### Lemma 4.1: Free-module structure of `R[x₁,…,xₙ] / Q` under Condition (F) -/

section Lemma41

variable {n : ℕ} {R : Type*} [CommRing R]

private lemma quotient_taylorShiftIdeal_linearEquiv_subtype (a : Fin n → R)
    {C : Set (Fin n →₀ ℕ)} (hCfin : ((upperClosure C : Set (Fin n →₀ ℕ))ᶜ).Finite) :
    Nonempty ((MvPolynomial (Fin n) R ⧸ taylorShiftIdeal a C) ≃ₗ[R]
      (↥(upperClosure C : Set (Fin n →₀ ℕ))ᶜ → R)) := by
  classical
  let _ := hCfin.fintype
  let φ : MvPolynomial (Fin n) R →ₗ[R]
      (↥(upperClosure C : Set (Fin n →₀ ℕ))ᶜ → R) :=
    { toFun f α := (taylor a f).coeff α.1
      map_add' f g := by ext α; simp
      map_smul' r f := by ext α; simp }
  have hker : LinearMap.ker φ = (taylorShiftIdeal a C).restrictScalars R := by
    ext f
    simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_taylorShiftIdeal_iff,
      Set.subset_def, Finset.mem_coe, mem_support_iff, funext_iff, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.zero_apply, φ]
    constructor
    · intro h α hα
      by_contra hnot
      exact hα (h ⟨α, hnot⟩)
    · intro h α
      by_contra h0
      exact α.2 (h α.1 h0)
  have hsurj : Function.Surjective φ := by
    intro v
    refine ⟨taylor (-a) (∑ α : ↥(upperClosure C : Set (Fin n →₀ ℕ))ᶜ,
      monomial α.1 (v α)), ?_⟩
    ext β
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, taylor_taylor, add_neg_cancel, taylor_zero,
      coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single β (fun α _ hne ↦ by simp [Subtype.coe_ne_coe.mpr hne])
      (fun h ↦ absurd (Finset.mem_univ β) h)]
    simp
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)⟩

/-- Local quotient equivalence: `R[x₁,…,xₙ] / Jₐ` is free of rank `|ℕⁿ - ∇(C)|`. -/
theorem quotient_taylorShiftIdeal_linearEquiv (a : Fin n → R) {C : Set (Fin n →₀ ℕ)}
    (hCfin : ((upperClosure C : Set (Fin n →₀ ℕ))ᶜ).Finite) :
    Nonempty ((MvPolynomial (Fin n) R ⧸ taylorShiftIdeal a C) ≃ₗ[R]
      (Fin ((upperClosure C : Set (Fin n →₀ ℕ))ᶜ).ncard → R)) := by
  classical
  obtain ⟨e₁⟩ := quotient_taylorShiftIdeal_linearEquiv_subtype a hCfin
  let _ := hCfin.fintype
  have hcard : ((upperClosure C : Set (Fin n →₀ ℕ))ᶜ).ncard =
      Fintype.card ↥(upperClosure C : Set (Fin n →₀ ℕ))ᶜ := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  let e : Fin ((upperClosure C : Set (Fin n →₀ ℕ))ᶜ).ncard ≃
      ↥(upperClosure C : Set (Fin n →₀ ℕ))ᶜ :=
    (finCongr hcard).trans (Fintype.equivFin ↥(upperClosure C : Set (Fin n →₀ ℕ))ᶜ).symm
  exact ⟨e₁.trans (LinearEquiv.funCongrLeft R R e)⟩

private lemma X_sub_C_pow_mem_taylorShiftIdeal (a : Fin n → R) {C : Set (Fin n →₀ ℕ)}
    {m : Fin n} {β : Fin n →₀ ℕ} (hβC : β ∈ C) (hβsupp : ∀ l ≠ m, β l = 0) :
    (X m - MvPolynomial.C (a m) : MvPolynomial (Fin n) R) ^ (β m) ∈ taylorShiftIdeal a C := by
  rw [mem_taylorShiftIdeal_iff]
  have hshift : taylor a ((X m - MvPolynomial.C (a m) : MvPolynomial (Fin n) R) ^ (β m)) =
      monomial (Finsupp.single m (β m)) (1 : R) := by
    simp [map_pow, taylor_X, X_pow_eq_monomial]
  have hβeq : Finsupp.single m (β m) = β := by
    ext l
    by_cases hlm : l = m
    · subst hlm; simp
    · simp [Finsupp.single_eq_of_ne hlm, hβsupp l hlm]
  rw [hshift, hβeq]
  intro γ hγ
  have hγeq : γ = β := Finset.mem_singleton.mp (support_monomial_subset hγ)
  subst hγeq
  exact subset_upperClosure hβC

private lemma isCoprime_taylorShiftIdeal {S : Fin n → Finset R}
    {B : (Fin n → R) → Set (Fin n →₀ ℕ)} (hSF : ∀ i, SatisfiesConditionF (S i : Set R))
    (hBfin : ∀ a : Fin n → R, (∀ i, a i ∈ S i) →
      ((upperClosure (B a) : Set (Fin n →₀ ℕ))ᶜ).Finite) :
    Pairwise (Function.onFun IsCoprime fun a : {a : Fin n → R // ∀ i, a i ∈ S i} ↦
      taylorShiftIdeal a.1 (B a.1)) := by
  intro b d hbd
  change IsCoprime (taylorShiftIdeal b.1 (B b.1)) (taylorShiftIdeal d.1 (B d.1))
  obtain ⟨m, hbm⟩ := Function.ne_iff.mp (Subtype.coe_ne_coe.mpr hbd)
  obtain ⟨u, hu⟩ := (satisfiesConditionF_iff.mp (hSF m) (b.2 m) (d.2 m) hbm).exists_left_inv
  obtain ⟨β, hβ, hβsupp⟩ := (finite_compl_upperClosure_iff (B b.1)).mp (hBfin b.1 b.2) m
  obtain ⟨γ, hγ, hγsupp⟩ := (finite_compl_upperClosure_iff (B d.1)).mp (hBfin d.1 d.2) m
  have hcop : IsCoprime (X m - MvPolynomial.C (b.1 m) : MvPolynomial (Fin n) R)
      (X m - MvPolynomial.C (d.1 m)) := by
    refine ⟨MvPolynomial.C u, -MvPolynomial.C u, ?_⟩
    calc MvPolynomial.C u * (X m - MvPolynomial.C (b.1 m)) +
          (-MvPolynomial.C u) * (X m - MvPolynomial.C (d.1 m))
        = MvPolynomial.C (u * (d.1 m - b.1 m)) := by rw [map_mul, map_sub]; ring
      _ = 1 := by rw [hu, map_one]
  obtain ⟨s, t, hst⟩ := hcop.pow (m := β m) (n := γ m)
  refine Ideal.isCoprime_iff_exists.mpr ⟨_, Ideal.mul_mem_left _ s
    (X_sub_C_pow_mem_taylorShiftIdeal b.1 hβ hβsupp), _, Ideal.mul_mem_left _ t
    (X_sub_C_pow_mem_taylorShiftIdeal d.1 hγ hγsupp), hst⟩

/-- If each `S i` satisfies Condition `(F)` and every `(upperClosure (B a))ᶜ` is finite, then
`R[x₁,…,xₙ] / Q` is `R`-linearly isomorphic to `Fin (zeta1 S B) → R`. -/
theorem quotient_taylorGridIdeal_linearEquiv {S : Fin n → Finset R}
    {B : (Fin n → R) → Set (Fin n →₀ ℕ)} (hSF : ∀ i, SatisfiesConditionF (S i : Set R))
    (hBfin : ∀ a : Fin n → R, (∀ i, a i ∈ S i) →
      ((upperClosure (B a) : Set (Fin n →₀ ℕ))ᶜ).Finite) :
    Nonempty ((MvPolynomial (Fin n) R ⧸ taylorGridIdeal S B) ≃ₗ[R] (Fin (zeta1 S B) → R)) := by
  classical
  let ι := {a : Fin n → R // ∀ i, a i ∈ S i}
  have hιfin : Finite ι := (Set.Finite.pi' fun i ↦ (S i).finite_toSet).to_subtype
  let _ := Fintype.ofFinite ι
  have hcop := isCoprime_taylorShiftIdeal hSF hBfin
  let eAlg : (MvPolynomial (Fin n) R ⧸ taylorGridIdeal S B) ≃ₐ[R]
      (∀ a : ι, MvPolynomial (Fin n) R ⧸ taylorShiftIdeal a.1 (B a.1)) :=
    (Ideal.quotientEquivAlgOfEq R (taylorGridIdeal_eq_iInf S B)).trans
      (AlgEquiv.ofRingEquiv (f := Ideal.quotientInfRingEquivPiQuotient
        (fun a : ι ↦ taylorShiftIdeal a.1 (B a.1)) hcop) fun _ ↦ rfl)
  let fLoc (a : ι) : (MvPolynomial (Fin n) R ⧸ taylorShiftIdeal a.1 (B a.1)) ≃ₗ[R]
      (↥(upperClosure (B a.1) : Set (Fin n →₀ ℕ))ᶜ → R) :=
    (quotient_taylorShiftIdeal_linearEquiv_subtype a.1 (hBfin a.1 a.2)).some
  let eProd : (∀ a : ι, ↥(upperClosure (B a.1) : Set (Fin n →₀ ℕ))ᶜ → R) ≃ₗ[R]
      ((Σ a : ι, ↥(upperClosure (B a.1) : Set (Fin n →₀ ℕ))ᶜ) → R) :=
    { toFun φ p := φ p.1 p.2
      invFun ψ a x := ψ ⟨a, x⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
  let _ := (finite_taylorGridIndex hBfin).fintype
  let eIdx : (Σ a : ι, ↥(upperClosure (B a.1) : Set (Fin n →₀ ℕ))ᶜ) ≃ ↥(taylorGridIndex S B) :=
    { toFun p := ⟨(p.1.1, p.2.1), mem_taylorGridIndex_iff.mpr ⟨p.1.2, p.2.2⟩⟩
      invFun q := ⟨⟨q.1.1, (mem_taylorGridIndex_iff.mp q.2).1⟩,
        ⟨q.1.2, (mem_taylorGridIndex_iff.mp q.2).2⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have hcard : zeta1 S B = Fintype.card ↥(taylorGridIndex S B) := by
    rw [← ncard_taylorGridIndex_eq_zeta1 hBfin, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  let eFin : Fin (zeta1 S B) ≃ (Σ a : ι, ↥(upperClosure (B a.1) : Set (Fin n →₀ ℕ))ᶜ) :=
    ((finCongr hcard).trans (Fintype.equivFin ↥(taylorGridIndex S B)).symm).trans eIdx.symm
  exact ⟨(eAlg.toLinearEquiv.trans (LinearEquiv.piCongrRight fLoc)).trans
    (eProd.trans (LinearEquiv.funCongrLeft R R eFin))⟩

/-- Freeness of `R[x₁,…,xₙ] / Q` under Condition `(F)`. -/
theorem moduleFree_quotient_taylorGridIdeal {S : Fin n → Finset R}
    {B : (Fin n → R) → Set (Fin n →₀ ℕ)} (hSF : ∀ i, SatisfiesConditionF (S i : Set R))
    (hBfin : ∀ a : Fin n → R, (∀ i, a i ∈ S i) →
      ((upperClosure (B a) : Set (Fin n →₀ ℕ))ᶜ).Finite) :
    Module.Free R (MvPolynomial (Fin n) R ⧸ taylorGridIdeal S B) := by
  obtain ⟨e⟩ := quotient_taylorGridIdeal_linearEquiv hSF hBfin
  exact Module.Free.of_equiv e.symm

/-- Finite generation of `R[x₁,…,xₙ] / Q` under Condition `(F)`. -/
theorem moduleFinite_quotient_taylorGridIdeal {S : Fin n → Finset R}
    {B : (Fin n → R) → Set (Fin n →₀ ℕ)} (hSF : ∀ i, SatisfiesConditionF (S i : Set R))
    (hBfin : ∀ a : Fin n → R, (∀ i, a i ∈ S i) →
      ((upperClosure (B a) : Set (Fin n →₀ ℕ))ᶜ).Finite) :
    Module.Finite R (MvPolynomial (Fin n) R ⧸ taylorGridIdeal S B) := by
  obtain ⟨e⟩ := quotient_taylorGridIdeal_linearEquiv hSF hBfin
  exact Module.Finite.equiv e.symm

/-- Exact minimum generator rank `rank_R(R[x₁,…,xₙ] / Q) = ζ₁` over a nontrivial ring under
Condition `(F)`. -/
theorem minGenRank_quotient_taylorGridIdeal [Nontrivial R] {S : Fin n → Finset R}
    {B : (Fin n → R) → Set (Fin n →₀ ℕ)} (hSF : ∀ i, SatisfiesConditionF (S i : Set R))
    (hBfin : ∀ a : Fin n → R, (∀ i, a i ∈ S i) →
      ((upperClosure (B a) : Set (Fin n →₀ ℕ))ᶜ).Finite) :
    minGenRank R (MvPolynomial (Fin n) R ⧸ taylorGridIdeal S B) = zeta1 S B := by
  obtain ⟨e⟩ := quotient_taylorGridIdeal_linearEquiv hSF hBfin
  exact minGenRank_eq_card_of_linearEquiv e

end Lemma41

/-! ### Lemma 4.2: Inequality and kernel criteria -/

section Lemma42

variable {n : ℕ} {R : Type*} [CommRing R]

private lemma nonempty_and_nontrivial_of_finite_compl [NeZero n] {Λ : Type*}
    {g : Λ → MvPolynomial (Fin n) R} (hg : ∀ r, IsDomMonic (g r))
    (hDfin : ((upperClosure (Set.range fun r ↦ domLeadingExp (g r)) :
      Set (Fin n →₀ ℕ))ᶜ).Finite) :
    Nonempty Λ ∧ Nontrivial R := by
  obtain ⟨_, ⟨r, rfl⟩, -⟩ :=
    (finite_compl_upperClosure_iff _).mp hDfin ⟨0, NeZero.pos n⟩
  exact ⟨⟨r⟩, (hg r).nontrivial⟩

private noncomputable def restrictSupportToQuotient (S : Fin n → Finset R)
    (B : (Fin n → R) → Set (Fin n →₀ ℕ)) (D : Set (Fin n →₀ ℕ)) :
    restrictSupport R (upperClosure D : Set (Fin n →₀ ℕ))ᶜ →ₗ[R]
      (MvPolynomial (Fin n) R ⧸ taylorGridIdeal S B) :=
  (Ideal.Quotient.mkₐ R (taylorGridIdeal S B)).toLinearMap.comp (Submodule.subtype _)

private lemma restrictSupportToQuotient_surjective {Λ : Type*} [Finite Λ]
    {S : Fin n → Finset R} {B : (Fin n → R) → Set (Fin n →₀ ℕ)}
    {g : Λ → MvPolynomial (Fin n) R} (hg : ∀ r, IsDomMonic (g r))
    (hgQ : Set.range g ⊆ (taylorGridIdeal S B : Set (MvPolynomial (Fin n) R))) :
    Function.Surjective (restrictSupportToQuotient S B
      (Set.range fun r ↦ domLeadingExp (g r))) := by
  let _ := Fintype.ofFinite Λ
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨p, τ, hdecomp, -, hτrem, -⟩ := exists_linearCombination_remainder_of_isDomMonic hg f
  have hτmem : τ ∈ restrictSupport R
      (upperClosure (Set.range fun r ↦ domLeadingExp (g r)) : Set (Fin n →₀ ℕ))ᶜ := by
    rw [mem_restrictSupport_iff]
    intro α hα
    simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_upperClosure, Set.mem_range,
      exists_exists_eq_and, not_exists]
    exact fun r hle ↦ hτrem r α hα hle
  refine ⟨⟨τ, hτmem⟩, ?_⟩
  have hsumQ : ∑ r : Λ, p r * g r ∈ taylorGridIdeal S B :=
    Ideal.sum_mem _ fun r _ ↦ Ideal.mul_mem_left _ (p r) (hgQ ⟨r, rfl⟩)
  change Ideal.Quotient.mk (taylorGridIdeal S B) τ =
    Ideal.Quotient.mk (taylorGridIdeal S B) f
  rw [hdecomp, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hsumQ, zero_add]

private lemma finrank_restrictSupport_compl_upperClosure [Nontrivial R] {D : Set (Fin n →₀ ℕ)}
    (hDfin : ((upperClosure D : Set (Fin n →₀ ℕ))ᶜ).Finite) :
    Module.finrank R (restrictSupport R (upperClosure D : Set (Fin n →₀ ℕ))ᶜ) = zeta2 D := by
  let _ := hDfin.fintype
  rw [Module.finrank_eq_card_basis (basisRestrictSupport R _), ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, zeta2_def]

private lemma finrank_quotient_taylorGridIdeal [Nontrivial R] {S : Fin n → Finset R}
    {B : (Fin n → R) → Set (Fin n →₀ ℕ)} (hSF : ∀ i, SatisfiesConditionF (S i : Set R))
    (hBfin : ∀ a : Fin n → R, (∀ i, a i ∈ S i) →
      ((upperClosure (B a) : Set (Fin n →₀ ℕ))ᶜ).Finite) :
    Module.finrank R (MvPolynomial (Fin n) R ⧸ taylorGridIdeal S B) = zeta1 S B := by
  obtain ⟨e⟩ := quotient_taylorGridIdeal_linearEquiv hSF hBfin
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

private lemma free_and_finite_restrictSupport_compl {D : Set (Fin n →₀ ℕ)}
    (hDfin : ((upperClosure D : Set (Fin n →₀ ℕ))ᶜ).Finite) :
    let _ := hDfin.fintype
    Module.Free R (restrictSupport R (upperClosure D : Set (Fin n →₀ ℕ))ᶜ) ∧
      Module.Finite R (restrictSupport R (upperClosure D : Set (Fin n →₀ ℕ))ᶜ) := by
  let _ := hDfin.fintype
  exact ⟨Module.Free.of_basis (basisRestrictSupport R _),
    Module.Finite.of_basis (basisRestrictSupport R _)⟩

/-- Under Condition `(F)`, `ζ₁ ≤ ζ₂` for any finite family of dominant-monic generators in `Q`
with co-finite leading-exponent upper closure. -/
theorem zeta1_le_zeta2_of_conditionF {Λ : Type*} [Finite Λ] {S : Fin n → Finset R}
    {B : (Fin n → R) → Set (Fin n →₀ ℕ)} {g : Λ → MvPolynomial (Fin n) R}
    (hSF : ∀ i, SatisfiesConditionF (S i : Set R))
    (hBfin : ∀ a : Fin n → R, (∀ i, a i ∈ S i) →
      ((upperClosure (B a) : Set (Fin n →₀ ℕ))ᶜ).Finite)
    (hg : ∀ r, IsDomMonic (g r))
    (hgQ : Set.range g ⊆ (taylorGridIdeal S B : Set (MvPolynomial (Fin n) R)))
    (hDfin : ((upperClosure (Set.range fun r ↦ domLeadingExp (g r)) :
      Set (Fin n →₀ ℕ))ᶜ).Finite) :
    zeta1 S B ≤ zeta2 (Set.range fun r ↦ domLeadingExp (g r)) := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · have hemp : IsEmpty Λ := ⟨fun r ↦ absurd (hg r).nontrivial (not_nontrivial R)⟩
    have hD_empty : (Set.range fun r : Λ ↦ domLeadingExp (g r)) = ∅ := Set.range_eq_empty _
    have hUc_univ : (upperClosure (Set.range fun r ↦ domLeadingExp (g r)) :
        Set (Fin n →₀ ℕ))ᶜ = Set.univ := by
      simp [hD_empty]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have hcard_le : (Fintype.piFinset S).card ≤ 1 := by
        calc (Fintype.piFinset S).card ≤ Fintype.card (Fin 0 → R) := Finset.card_le_univ _
          _ = 1 := Fintype.card_unique
      rw [zeta1_def]
      calc ∑ a ∈ Fintype.piFinset S, ((upperClosure (B a) : Set (Fin 0 →₀ ℕ))ᶜ).ncard
          ≤ ∑ _ ∈ Fintype.piFinset S,
              zeta2 (Set.range fun r ↦ domLeadingExp (g r)) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [zeta2_def]
            exact Set.ncard_le_ncard (hUc_univ ▸ Set.subset_univ _) hDfin
        _ = (Fintype.piFinset S).card * zeta2 (Set.range fun r ↦ domLeadingExp (g r)) := by
            simp
        _ ≤ 1 * zeta2 (Set.range fun r ↦ domLeadingExp (g r)) :=
            Nat.mul_le_mul_right _ hcard_le
        _ = zeta2 (Set.range fun r ↦ domLeadingExp (g r)) := one_mul _
    · obtain ⟨_, ⟨r, rfl⟩, -⟩ :=
        (finite_compl_upperClosure_iff _).mp hDfin ⟨0, hpos⟩
      exact hemp.elim r
  · let D := Set.range fun r ↦ domLeadingExp (g r)
    let _ := hDfin.fintype
    obtain ⟨_, _⟩ := free_and_finite_restrictSupport_compl (R := R) hDfin
    have _ := moduleFree_quotient_taylorGridIdeal hSF hBfin
    have _ := moduleFinite_quotient_taylorGridIdeal hSF hBfin
    let π := restrictSupportToQuotient S B D
    have hsurj : π.range = ⊤ :=
      LinearMap.range_eq_top.mpr (restrictSupportToQuotient_surjective hg hgQ)
    obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective π hsurj
    have hσ_inj : Function.Injective σ := by
      have hri : Function.RightInverse σ π := fun y ↦ by
        have h := LinearMap.congr_fun hσ y
        simpa using h
      exact hri.injective
    have hle := LinearMap.finrank_le_of_injective_free hσ_inj
    rwa [finrank_quotient_taylorGridIdeal hSF hBfin,
      finrank_restrictSupport_compl_upperClosure hDfin] at hle

/-- Under Condition `(F)`, if `ζ₁ = ζ₂`, then `(g r | r ∈ Λ)` is a dominant-monic Gröbner basis
of `Q`. -/
theorem isDomGrobnerBasis_of_conditionF_of_zeta1_eq_zeta2 {Λ : Type*} [Finite Λ]
    {S : Fin n → Finset R} {B : (Fin n → R) → Set (Fin n →₀ ℕ)}
    {g : Λ → MvPolynomial (Fin n) R} (hSF : ∀ i, SatisfiesConditionF (S i : Set R))
    (hBfin : ∀ a : Fin n → R, (∀ i, a i ∈ S i) →
      ((upperClosure (B a) : Set (Fin n →₀ ℕ))ᶜ).Finite)
    (hg : ∀ r, IsDomMonic (g r))
    (hgQ : Set.range g ⊆ (taylorGridIdeal S B : Set (MvPolynomial (Fin n) R)))
    (hDfin : ((upperClosure (Set.range fun r ↦ domLeadingExp (g r)) :
      Set (Fin n →₀ ℕ))ᶜ).Finite)
    (heq : zeta1 S B = zeta2 (Set.range fun r ↦ domLeadingExp (g r))) :
    IsDomGrobnerBasis g (taylorGridIdeal S B) := by
  rw [isDomGrobnerBasis_iff_disjoint_restrictSupport hg hgQ]
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · ext f
    simp [Subsingleton.elim f 0]
  · let D := Set.range fun r ↦ domLeadingExp (g r)
    let _ := hDfin.fintype
    obtain ⟨_, _⟩ := free_and_finite_restrictSupport_compl (R := R) hDfin
    have _ := moduleFree_quotient_taylorGridIdeal hSF hBfin
    have _ := moduleFinite_quotient_taylorGridIdeal hSF hBfin
    let π := restrictSupportToQuotient S B D
    have hsurj := restrictSupportToQuotient_surjective hg hgQ
    have hfinle : Module.finrank R (restrictSupport R (upperClosure D : Set (Fin n →₀ ℕ))ᶜ) ≤
        Module.finrank R (MvPolynomial (Fin n) R ⧸ taylorGridIdeal S B) := by
      rw [finrank_restrictSupport_compl_upperClosure hDfin,
        finrank_quotient_taylorGridIdeal hSF hBfin, heq]
    have hinj : Function.Injective π :=
      (OrzechProperty.bijective_of_surjective_of_finrank_le π hsurj hfinle).1
    ext f
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hfQ, hfS⟩
      have hker : π ⟨f, hfS⟩ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hfQ
      have hf0 : (⟨f, hfS⟩ : restrictSupport R (upperClosure D : Set (Fin n →₀ ℕ))ᶜ) = 0 :=
        hinj (hker.trans (map_zero π).symm)
      exact congrArg Subtype.val hf0
    · rintro rfl
      exact ⟨(taylorGridIdeal S B).zero_mem, Submodule.zero_mem _⟩

private lemma mulVecLin_taylorShiftKernel_injective {Λ : Type*} [Finite Λ]
    {S : Fin n → Finset R} {B : (Fin n → R) → Set (Fin n →₀ ℕ)}
    {g : Λ → MvPolynomial (Fin n) R}
    (hDfin : ((upperClosure (Set.range fun r ↦ domLeadingExp (g r)) :
      Set (Fin n →₀ ℕ))ᶜ).Finite)
    (hgb : IsDomGrobnerBasis g (taylorGridIdeal S B)) :
    let _ := hDfin.fintype
    Function.Injective (Matrix.of (fun (p : ↥(taylorGridIndex S B))
      (γ : ↥(upperClosure (Set.range fun r ↦ domLeadingExp (g r)) : Set (Fin n →₀ ℕ))ᶜ) ↦
      taylorShiftKernel p.1.1 p.1.2 γ.1)).mulVecLin := by
  classical
  let D := Set.range fun r ↦ domLeadingExp (g r)
  let _ := hDfin.fintype
  let W : Matrix ↥(taylorGridIndex S B) ↥(upperClosure D : Set (Fin n →₀ ℕ))ᶜ R :=
    Matrix.of fun p γ ↦ taylorShiftKernel p.1.1 p.1.2 γ.1
  rw [injective_iff_map_eq_zero]
  intro ρ hρ
  let f : MvPolynomial (Fin n) R := ∑ γ : ↥(upperClosure D : Set (Fin n →₀ ℕ))ᶜ,
    monomial γ.1 (ρ γ)
  have hf_supp : f ∈ restrictSupport R (upperClosure D : Set (Fin n →₀ ℕ))ᶜ := by
    rw [mem_restrictSupport_iff]
    intro β hβ
    obtain ⟨γ, -, hβγ⟩ := Finset.mem_biUnion.mp (support_sum hβ)
    rw [Finset.mem_singleton.mp (support_monomial_subset hβγ)]
    exact γ.2
  have hf_coeff (γ : ↥(upperClosure D : Set (Fin n →₀ ℕ))ᶜ) : f.coeff γ.1 = ρ γ := by
    simp only [f, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single γ (fun δ _ hne ↦ by simp [Subtype.coe_ne_coe.mpr hne])
      (fun h ↦ absurd (Finset.mem_univ γ) h)]
    simp
  have hfQ : f ∈ taylorGridIdeal S B := by
    rw [mem_taylorGridIdeal_iff]
    intro v hv
    rw [mem_taylorShiftIdeal_iff, Set.subset_def]
    intro α hα
    by_contra hα_not
    have hcoeff0 : (taylor v f).coeff α = 0 := by
      rw [coeff_taylor_eq_sum_taylorShiftKernel v α f]
      have hsub : f.support ⊆ Finset.univ.image
          (fun γ : ↥(upperClosure D : Set (Fin n →₀ ℕ))ᶜ ↦ γ.1) := by
        intro β hβ
        have hβc := hf_supp hβ
        exact Finset.mem_image.mpr ⟨⟨β, hβc⟩, Finset.mem_univ _, rfl⟩
      rw [Finset.sum_subset hsub (fun β _ hnot ↦ by
        rw [notMem_support_iff.mp hnot, mul_zero])]
      rw [Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext hab)]
      have hW := congrFun hρ ⟨(v, α), mem_taylorGridIndex_iff.mpr ⟨hv, hα_not⟩⟩
      simpa [W, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hf_coeff] using hW
    exact (mem_support_iff.mp hα) hcoeff0
  have hgb' := isDomGrobnerBasis_iff.mp hgb
  have hdisj := (isDomGrobnerBasis_iff_disjoint_restrictSupport hgb'.1 hgb'.2.1).mp hgb
  have hf0 : f = 0 := by
    have hf_inter : f ∈ (taylorGridIdeal S B : Set (MvPolynomial (Fin n) R)) ∩
        (restrictSupport R (upperClosure D : Set (Fin n →₀ ℕ))ᶜ :
          Set (MvPolynomial (Fin n) R)) := ⟨hfQ, hf_supp⟩
    rw [hdisj, Set.mem_singleton_iff] at hf_inter
    exact hf_inter
  ext γ
  simp [← hf_coeff γ, hf0]

/-- For `n ≥ 1`, if `(g r | r ∈ Λ)` is a dominant-monic Gröbner basis of `Q`, then `ζ₂ ≤ ζ₁`. -/
theorem zeta2_le_zeta1_of_isDomGrobnerBasis [NeZero n] {Λ : Type*} [Finite Λ]
    {S : Fin n → Finset R} {B : (Fin n → R) → Set (Fin n →₀ ℕ)}
    {g : Λ → MvPolynomial (Fin n) R}
    (hBfin : ∀ a : Fin n → R, (∀ i, a i ∈ S i) →
      ((upperClosure (B a) : Set (Fin n →₀ ℕ))ᶜ).Finite)
    (hDfin : ((upperClosure (Set.range fun r ↦ domLeadingExp (g r)) :
      Set (Fin n →₀ ℕ))ᶜ).Finite)
    (hgb : IsDomGrobnerBasis g (taylorGridIdeal S B)) :
    zeta2 (Set.range fun r ↦ domLeadingExp (g r)) ≤ zeta1 S B := by
  have ⟨_, _⟩ := nonempty_and_nontrivial_of_finite_compl hgb.isDomMonic hDfin
  let _ := (finite_taylorGridIndex hBfin).fintype
  let _ := hDfin.fintype
  have hinj := mulVecLin_taylorShiftKernel_injective hDfin hgb
  have hle := LinearMap.finrank_le_of_injective_free hinj
  rw [Module.finrank_pi, Module.finrank_pi, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    ncard_taylorGridIndex_eq_zeta1 hBfin] at hle
  rwa [zeta2_def]

/-- If `(g r | r ∈ Λ)` is a dominant-monic Gröbner basis of `Q` and `ζ₁ = ζ₂`, then the rows of
the Taylor-shift kernel matrix `Φ((v, α), γ)` are `R`-linearly independent. -/
theorem eq_zero_of_sum_mul_taylorShiftKernel_eq_zero {Λ : Type*} [Finite Λ]
    {S : Fin n → Finset R} {B : (Fin n → R) → Set (Fin n →₀ ℕ)}
    {g : Λ → MvPolynomial (Fin n) R}
    (hBfin : ∀ a : Fin n → R, (∀ i, a i ∈ S i) →
      ((upperClosure (B a) : Set (Fin n →₀ ℕ))ᶜ).Finite)
    (hDfin : ((upperClosure (Set.range fun r ↦ domLeadingExp (g r)) :
      Set (Fin n →₀ ℕ))ᶜ).Finite)
    (hgb : IsDomGrobnerBasis g (taylorGridIdeal S B))
    (heq : zeta1 S B = zeta2 (Set.range fun r ↦ domLeadingExp (g r)))
    (σ : ↥(taylorGridIndex S B) → R)
    (hsum : ∀ γ ∈ (upperClosure (Set.range fun r ↦ domLeadingExp (g r)) :
        Set (Fin n →₀ ℕ))ᶜ,
      ∑ᶠ p : ↥(taylorGridIndex S B), σ p * taylorShiftKernel p.1.1 p.1.2 γ = 0) :
    σ = 0 := by
  classical
  let _ := (finite_taylorGridIndex hBfin).fintype
  let _ := hDfin.fintype
  let D := Set.range fun r ↦ domLeadingExp (g r)
  let U := ↥(upperClosure D : Set (Fin n →₀ ℕ))ᶜ
  have hcard : Fintype.card U = Fintype.card ↥(taylorGridIndex S B) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Nat.card_coe_set_eq, ncard_taylorGridIndex_eq_zeta1 hBfin, ← zeta2_def, heq]
  let e : U ≃ ↥(taylorGridIndex S B) := Fintype.equivOfCardEq hcard
  let W : Matrix ↥(taylorGridIndex S B) U R :=
    Matrix.of fun p γ ↦ taylorShiftKernel p.1.1 p.1.2 γ.1
  let A : Matrix U U R := W.submatrix e id
  have hWinj : Function.Injective W.mulVecLin := mulVecLin_taylorShiftKernel_injective hDfin hgb
  have hAinj : Function.Injective A.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro ρ hρ
    apply (injective_iff_map_eq_zero W.mulVecLin).mp hWinj
    ext p
    have hAp := congrFun hρ (e.symm p)
    simpa [A, W, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hAp
  have hdetA : A.det ∈ R⁰ := by
    have hd := (LinearMap.injective_iff_det_mem_nonZeroDivisors A.mulVecLin).mp hAinj
    rwa [← Matrix.toLin'_apply', LinearMap.det_toLin'] at hd
  have hdetAT : A.transpose.det ∈ R⁰ := by rwa [Matrix.det_transpose]
  have hATinj : Function.Injective A.transpose.mulVecLin := by
    refine (LinearMap.injective_iff_det_mem_nonZeroDivisors A.transpose.mulVecLin).mpr ?_
    rwa [← Matrix.toLin'_apply', LinearMap.det_toLin']
  have hATzero : A.transpose.mulVecLin (σ ∘ e) = 0 := by
    ext γ
    have hγ := hsum γ.1 γ.2
    rw [finsum_eq_sum_of_fintype, ← e.sum_comp] at hγ
    simpa [A, W, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hγ
  have hσe : σ ∘ e = 0 :=
    (injective_iff_map_eq_zero A.transpose.mulVecLin).mp hATinj _ hATzero
  ext p
  simpa using congrFun hσe (e.symm p)

end Lemma42

/-! ### Theorem 4.1: Localization reduction to Condition `(D)` and necessity -/

section Theorem41

variable {n : ℕ} {R : Type*} [CommRing R]

private lemma localization_transfer_aux [NeZero n] {Λ : Type*}
    {S : Fin n → Finset R} {B : (Fin n → R) → Set (Fin n →₀ ℕ)}
    {g : Λ → MvPolynomial (Fin n) R} (hSD : ∀ i, SatisfiesConditionD (S i : Set R))
    (hBfin : ∀ a : Fin n → R, (∀ i, a i ∈ S i) →
      ((upperClosure (B a) : Set (Fin n →₀ ℕ))ᶜ).Finite)
    (hg : ∀ r, IsDomMonic (g r))
    (hgQ : Set.range g ⊆ (taylorGridIdeal S B : Set (MvPolynomial (Fin n) R)))
    (hDfin : ((upperClosure (Set.range fun r ↦ domLeadingExp (g r)) :
      Set (Fin n →₀ ℕ))ᶜ).Finite) :
    let φ : R →+* Localization R⁰ := algebraMap R (Localization R⁰)
    let P : Fin n → Finset (Localization R⁰) := fun i ↦
      by classical exact (S i).image φ
    let L : (Fin n → Localization R⁰) → Set (Fin n →₀ ℕ) := fun e ↦
      by classical exact if h : ∃ a : Fin n → R, φ ∘ a = e then B h.choose else ⊥
    let gT : Λ → MvPolynomial (Fin n) (Localization R⁰) := fun r ↦ MvPolynomial.map φ (g r)
    Nontrivial (Localization R⁰) ∧
      Function.Injective φ ∧
      (∀ i, SatisfiesConditionF (P i : Set (Localization R⁰))) ∧
      (∀ a : Fin n → R, L (φ ∘ a) = B a) ∧
      (∀ e : Fin n → Localization R⁰, (∀ i, e i ∈ P i) →
        ((upperClosure (L e) : Set (Fin n →₀ ℕ))ᶜ).Finite) ∧
      zeta1 P L = zeta1 S B ∧
      (∀ r, IsDomMonic (gT r)) ∧
      (∀ r, domLeadingExp (gT r) = domLeadingExp (g r)) ∧
      (∀ f : MvPolynomial (Fin n) R,
        f ∈ taylorGridIdeal S B ↔ MvPolynomial.map φ f ∈ taylorGridIdeal P L) ∧
      Set.range gT ⊆ (taylorGridIdeal P L : Set (MvPolynomial (Fin n) (Localization R⁰))) := by
  classical
  let φ : R →+* Localization R⁰ := algebraMap R (Localization R⁰)
  let P : Fin n → Finset (Localization R⁰) := fun i ↦ (S i).image φ
  let L : (Fin n → Localization R⁰) → Set (Fin n →₀ ℕ) := fun e ↦
    if h : ∃ a : Fin n → R, φ ∘ a = e then B h.choose else ⊥
  let gT : Λ → MvPolynomial (Fin n) (Localization R⁰) := fun r ↦ MvPolynomial.map φ (g r)
  have ⟨_, _⟩ := nonempty_and_nontrivial_of_finite_compl hg hDfin
  have hφ_inj : Function.Injective φ := IsLocalization.injective (Localization R⁰) le_rfl
  have hNT : Nontrivial (Localization R⁰) := ⟨⟨φ 1, φ 0, fun h ↦ one_ne_zero (hφ_inj h)⟩⟩
  have hPF : ∀ i, SatisfiesConditionF (P i : Set (Localization R⁰)) := fun i ↦ by
    simpa [P, Finset.coe_image] using (hSD i).image_algebraMap_localization.1
  have hL_eq : ∀ a : Fin n → R, L (φ ∘ a) = B a := fun a ↦ by
    have hex : ∃ b : Fin n → R, φ ∘ b = φ ∘ a := ⟨a, rfl⟩
    have hch : hex.choose = a := funext fun i ↦ hφ_inj (congrFun hex.choose_spec i)
    simp [L, hex, hch]
  have hLfin : ∀ e : Fin n → Localization R⁰, (∀ i, e i ∈ P i) →
      ((upperClosure (L e) : Set (Fin n →₀ ℕ))ᶜ).Finite := by
    intro e he
    choose a haS haeq using fun i ↦ Finset.mem_image.mp (he i)
    have hcomp : φ ∘ a = e := funext haeq
    rw [← hcomp, hL_eq a]
    exact hBfin a haS
  have hzeta1 : zeta1 P L = zeta1 S B := by
    have himg : Fintype.piFinset P = (Fintype.piFinset S).image (fun a : Fin n → R ↦ φ ∘ a) := by
      ext e
      simp only [Fintype.mem_piFinset, Finset.mem_image, P]
      constructor
      · intro he
        choose a haS haeq using he
        exact ⟨a, haS, funext haeq⟩
      · rintro ⟨a, haS, rfl⟩ i
        exact ⟨a i, haS i, rfl⟩
    rw [zeta1_def, zeta1_def, himg, Finset.sum_image]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hL_eq a]
    · intro a _ b _ hab
      exact funext fun i ↦ hφ_inj (congrFun hab i)
  have hgT : ∀ r, IsDomMonic (gT r) := fun r ↦ (hg r).map φ
  have hdomT : ∀ r, domLeadingExp (gT r) = domLeadingExp (g r) :=
    fun r ↦ (hg r).domLeadingExp_map φ
  have hmemQ : ∀ f : MvPolynomial (Fin n) R,
      f ∈ taylorGridIdeal S B ↔ MvPolynomial.map φ f ∈ taylorGridIdeal P L := by
    intro f
    simp only [mem_taylorGridIdeal_iff, mem_taylorShiftIdeal_iff]
    constructor
    · intro hf e he
      choose a haS haeq using fun i ↦ Finset.mem_image.mp (he i)
      have hcomp : φ ∘ a = e := funext haeq
      have htay : taylor e (MvPolynomial.map φ f) = MvPolynomial.map φ (taylor a f) := by
        rw [← hcomp]
        exact (MvPolynomial.map_taylor f a φ).symm
      rw [htay, ← hcomp, hL_eq a, MvPolynomial.support_map_of_injective _ hφ_inj]
      exact hf a haS
    · intro hf a haS
      have he : ∀ i, (φ ∘ a) i ∈ P i := fun i ↦ Finset.mem_image_of_mem φ (haS i)
      have hsub := hf (φ ∘ a) he
      have htay : taylor (φ ∘ a) (MvPolynomial.map φ f) = MvPolynomial.map φ (taylor a f) :=
        (MvPolynomial.map_taylor f a φ).symm
      rwa [htay, hL_eq a, MvPolynomial.support_map_of_injective _ hφ_inj] at hsub
  have hgTQ : Set.range gT ⊆
      (taylorGridIdeal P L : Set (MvPolynomial (Fin n) (Localization R⁰))) := by
    rintro _ ⟨r, rfl⟩
    exact (hmemQ (g r)).mp (hgQ ⟨r, rfl⟩)
  exact ⟨hNT, hφ_inj, hPF, hL_eq, hLfin, hzeta1, hgT, hdomT, hmemQ, hgTQ⟩

/-- For `n ≥ 1`, if each `S i` satisfies Condition `(D)`, then `ζ₁ ≤ ζ₂`. -/
theorem zeta1_le_zeta2_of_conditionD [NeZero n] {Λ : Type*} [Finite Λ]
    {S : Fin n → Finset R} {B : (Fin n → R) → Set (Fin n →₀ ℕ)}
    {g : Λ → MvPolynomial (Fin n) R} (hSD : ∀ i, SatisfiesConditionD (S i : Set R))
    (hBfin : ∀ a : Fin n → R, (∀ i, a i ∈ S i) →
      ((upperClosure (B a) : Set (Fin n →₀ ℕ))ᶜ).Finite)
    (hg : ∀ r, IsDomMonic (g r))
    (hgQ : Set.range g ⊆ (taylorGridIdeal S B : Set (MvPolynomial (Fin n) R)))
    (hDfin : ((upperClosure (Set.range fun r ↦ domLeadingExp (g r)) :
      Set (Fin n →₀ ℕ))ᶜ).Finite) :
    zeta1 S B ≤ zeta2 (Set.range fun r ↦ domLeadingExp (g r)) := by
  obtain ⟨hNT, -, hPF, -, hLfin, hzeta1, hgT, hdomT, -, hgTQ⟩ :=
    localization_transfer_aux hSD hBfin hg hgQ hDfin
  have hDr : (Set.range fun r ↦ domLeadingExp (MvPolynomial.map (algebraMap R (Localization R⁰))
      (g r))) = Set.range fun r ↦ domLeadingExp (g r) := by
    ext α
    simp only [Set.mem_range]
    exact exists_congr fun r ↦ by rw [hdomT r]
  have hle := zeta1_le_zeta2_of_conditionF hPF hLfin hgT hgTQ (hDr ▸ hDfin)
  rwa [hzeta1, hDr] at hle

/-- For `n ≥ 1`, under Condition `(D)`, `(g r | r ∈ Λ)` is a dominant-monic Gröbner basis of `Q`
if and only if `ζ₁ = ζ₂`. -/
theorem isDomGrobnerBasis_iff_zeta1_eq_zeta2_of_conditionD [NeZero n] {Λ : Type*} [Finite Λ]
    {S : Fin n → Finset R} {B : (Fin n → R) → Set (Fin n →₀ ℕ)}
    {g : Λ → MvPolynomial (Fin n) R} (hSD : ∀ i, SatisfiesConditionD (S i : Set R))
    (hBfin : ∀ a : Fin n → R, (∀ i, a i ∈ S i) →
      ((upperClosure (B a) : Set (Fin n →₀ ℕ))ᶜ).Finite)
    (hg : ∀ r, IsDomMonic (g r))
    (hgQ : Set.range g ⊆ (taylorGridIdeal S B : Set (MvPolynomial (Fin n) R)))
    (hDfin : ((upperClosure (Set.range fun r ↦ domLeadingExp (g r)) :
      Set (Fin n →₀ ℕ))ᶜ).Finite) :
    IsDomGrobnerBasis g (taylorGridIdeal S B) ↔
      zeta1 S B = zeta2 (Set.range fun r ↦ domLeadingExp (g r)) := by
  constructor
  · intro hgb
    exact le_antisymm (zeta1_le_zeta2_of_conditionD hSD hBfin hg hgQ hDfin)
      (zeta2_le_zeta1_of_isDomGrobnerBasis hBfin hDfin hgb)
  · intro heq
    obtain ⟨hNT, hφ_inj, hPF, -, hLfin, hzeta1, hgT, hdomT, hmemQ, hgTQ⟩ :=
      localization_transfer_aux hSD hBfin hg hgQ hDfin
    let φ : R →+* Localization R⁰ := algebraMap R (Localization R⁰)
    have hDr : (Set.range fun r ↦ domLeadingExp (MvPolynomial.map φ (g r))) =
        Set.range fun r ↦ domLeadingExp (g r) := by
      ext α
      simp only [Set.mem_range]
      exact exists_congr fun r ↦ by rw [hdomT r]
    have hgbT := isDomGrobnerBasis_of_conditionF_of_zeta1_eq_zeta2 hPF hLfin hgT hgTQ
      (hDr ▸ hDfin) (by rw [hzeta1, hDr, heq])
    refine isDomGrobnerBasis_iff.mpr ⟨hg, hgQ, fun τ hτQ hτ0 ↦ ?_⟩
    have hτT_mem := (hmemQ τ).mp hτQ
    have hτT_ne : MvPolynomial.map φ τ ≠ 0 := by
      intro h0
      apply hτ0
      exact MvPolynomial.map_injective φ hφ_inj (by simpa using h0)
    obtain ⟨α, hα, r, hle⟩ := hgbT.exists_domLeadingExp_le hτT_mem hτT_ne
    rw [MvPolynomial.support_map_of_injective _ hφ_inj] at hα
    rw [hdomT r] at hle
    exact ⟨α, hα, r, hle⟩

/-- For `n ≥ 1`, suppose `∏ i, S i` is nonempty, `0 ∉ B a` for all `a ∈ ∏ i, S i`, `ζ₁ ≤ ζ₂`,
and `(g r | r ∈ Λ)` is a dominant-monic Gröbner basis of `Q`. Then `ζ₁ = ζ₂` and every `S k`
satisfies Condition `(D)` in `R`. -/
theorem zeta1_eq_zeta2_and_conditionD_of_isDomGrobnerBasis [NeZero n] {Λ : Type*} [Finite Λ]
    {S : Fin n → Finset R} {B : (Fin n → R) → Set (Fin n →₀ ℕ)}
    {g : Λ → MvPolynomial (Fin n) R} (hSne : ∃ a : Fin n → R, ∀ i, a i ∈ S i)
    (hB0 : ∀ a : Fin n → R, (∀ i, a i ∈ S i) → (0 : Fin n →₀ ℕ) ∉ B a)
    (hBfin : ∀ a : Fin n → R, (∀ i, a i ∈ S i) →
      ((upperClosure (B a) : Set (Fin n →₀ ℕ))ᶜ).Finite)
    (hDfin : ((upperClosure (Set.range fun r ↦ domLeadingExp (g r)) :
      Set (Fin n →₀ ℕ))ᶜ).Finite)
    (hle : zeta1 S B ≤ zeta2 (Set.range fun r ↦ domLeadingExp (g r)))
    (hgb : IsDomGrobnerBasis g (taylorGridIdeal S B)) :
    zeta1 S B = zeta2 (Set.range fun r ↦ domLeadingExp (g r)) ∧
      ∀ k : Fin n, SatisfiesConditionD (S k : Set R) := by
  classical
  have heq : zeta1 S B = zeta2 (Set.range fun r ↦ domLeadingExp (g r)) :=
    le_antisymm hle (zeta2_le_zeta1_of_isDomGrobnerBasis hBfin hDfin hgb)
  refine ⟨heq, fun k ↦ satisfiesConditionD_iff.mpr fun c d hc hd hcd ↦
    mem_nonZeroDivisors_iff_left.mpr fun b hb ↦ ?_⟩
  obtain ⟨a₀, ha₀⟩ := hSne
  let y : Fin n → R := Function.update a₀ k c
  let w : Fin n → R := Function.update a₀ k d
  have hyS : ∀ i, y i ∈ S i := fun i ↦ by
    by_cases hik : i = k
    · subst hik; simpa [y] using hc
    · simpa [y, hik] using ha₀ i
  have hwS : ∀ i, w i ∈ S i := fun i ↦ by
    by_cases hik : i = k
    · subst hik; simpa [w] using hd
    · simpa [w, hik] using ha₀ i
  have h0_mem : ∀ a : Fin n → R, (∀ i, a i ∈ S i) →
      (0 : Fin n →₀ ℕ) ∈ (upperClosure (B a) : Set (Fin n →₀ ℕ))ᶜ := by
    intro a haS
    simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_upperClosure, not_exists, not_and]
    intro β hβ hβ0
    rw [le_zero_iff] at hβ0
    subst hβ0
    exact hB0 a haS hβ
  let _ := (finite_taylorGridIndex hBfin).fintype
  let yG : ↥(taylorGridIndex S B) := ⟨(y, 0), mem_taylorGridIndex_iff.mpr ⟨hyS, h0_mem y hyS⟩⟩
  let wG : ↥(taylorGridIndex S B) := ⟨(w, 0), mem_taylorGridIndex_iff.mpr ⟨hwS, h0_mem w hwS⟩⟩
  have hyw : yG ≠ wG := by
    intro hEq
    have h1 := congrFun (congrArg (fun p : ↥(taylorGridIndex S B) ↦ p.1.1) hEq) k
    simp only [yG, wG, y, w, Function.update_self] at h1
    exact hcd h1
  let σ : ↥(taylorGridIndex S B) → R := fun p ↦ if p = wG then b else if p = yG then -b else 0
  have hsum : ∀ γ ∈ (upperClosure (Set.range fun r ↦ domLeadingExp (g r)) : Set (Fin n →₀ ℕ))ᶜ,
      ∑ p : ↥(taylorGridIndex S B), σ p * taylorShiftKernel p.1.1 p.1.2 γ = 0 := by
    intro γ _
    have hsplit : ∑ p : ↥(taylorGridIndex S B), σ p * taylorShiftKernel p.1.1 p.1.2 γ =
        b * taylorShiftKernel w 0 γ - b * taylorShiftKernel y 0 γ := by
      have hterm : ∀ p : ↥(taylorGridIndex S B), p ∉ ({wG, yG} : Finset _) →
          σ p * taylorShiftKernel p.1.1 p.1.2 γ = 0 := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        simp [σ, hp.1, hp.2]
      rw [← Finset.sum_subset (Finset.subset_univ {wG, yG}) (fun p _ hp ↦ hterm p hp)]
      rw [Finset.sum_pair hyw.symm]
      simp [σ, wG, yG, hyw, sub_eq_add_neg]
    rw [hsplit]
    have hk_prod (u : Fin n → R) : taylorShiftKernel u 0 γ =
        u k ^ γ k * ∏ i ∈ Finset.univ.erase k, u i ^ γ i := by
      rw [taylorShiftKernel_def]
      simp only [zero_le, ↓reduceIte, Finsupp.coe_zero, Pi.zero_apply, Nat.choose_zero_right,
        Finset.prod_const_one, Nat.cast_one, one_mul, tsub_zero]
      exact (Finset.mul_prod_erase Finset.univ (fun i ↦ u i ^ γ i) (Finset.mem_univ k)).symm
    have hrest : (∏ i ∈ Finset.univ.erase k, w i ^ γ i) =
        ∏ i ∈ Finset.univ.erase k, y i ^ γ i := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      simp [w, y, hik]
    rw [hk_prod w, hk_prod y, hrest]
    have hpow_zero : b * (w k ^ γ k - y k ^ γ k) = 0 := by
      obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (w k) (y k) (γ k)
      have hwk : w k = d := by simp [w]
      have hyk : y k = c := by simp [y]
      rw [hq, ← mul_assoc, hwk, hyk, mul_comm b (d - c), hb, zero_mul]
    calc b * (w k ^ γ k * ∏ i ∈ Finset.univ.erase k, y i ^ γ i) -
          b * (y k ^ γ k * ∏ i ∈ Finset.univ.erase k, y i ^ γ i)
        = b * (w k ^ γ k - y k ^ γ k) * ∏ i ∈ Finset.univ.erase k, y i ^ γ i := by ring
      _ = 0 := by rw [hpow_zero, zero_mul]
  have hσ0 := eq_zero_of_sum_mul_taylorShiftKernel_eq_zero hBfin hDfin hgb heq σ fun γ hγ ↦ by
    rw [finsum_eq_sum_of_fintype]
    exact hsum γ hγ
  have hw_eval := congrFun hσ0 wG
  simpa [σ] using hw_eval

end Theorem41

/-! ### Theorem 4.2: General Nullstellensatz over arbitrary commutative rings -/

section Theorem42

variable {n : ℕ} {R : Type*} [CommRing R]

/-- For `n ≥ 1`, suppose `ζ₁ = ζ₂` and each `S i` satisfies Condition `(D)` in `R`. Then every
`f ∈ Q` admits a support-bounded linear combination `f = ∑ r, p r * g r` with
`(p r).support + (g r).support ⊆ lowerClosure f.support`, and every maximal exponent `β` in
`f.support` is bounded below by `domLeadingExp (g r)` for some `r ∈ Λ`. -/
theorem exists_linearCombination_and_maximal_of_zeta1_eq_zeta2_of_conditionD [NeZero n]
    {Λ : Type*} [Fintype Λ] {S : Fin n → Finset R} {B : (Fin n → R) → Set (Fin n →₀ ℕ)}
    {g : Λ → MvPolynomial (Fin n) R} (hSD : ∀ i, SatisfiesConditionD (S i : Set R))
    (hBfin : ∀ a : Fin n → R, (∀ i, a i ∈ S i) →
      ((upperClosure (B a) : Set (Fin n →₀ ℕ))ᶜ).Finite)
    (hg : ∀ r, IsDomMonic (g r))
    (hgQ : Set.range g ⊆ (taylorGridIdeal S B : Set (MvPolynomial (Fin n) R)))
    (hDfin : ((upperClosure (Set.range fun r ↦ domLeadingExp (g r)) :
      Set (Fin n →₀ ℕ))ᶜ).Finite)
    (heq : zeta1 S B = zeta2 (Set.range fun r ↦ domLeadingExp (g r)))
    {f : MvPolynomial (Fin n) R} (hf : f ∈ taylorGridIdeal S B) :
    (∃ p : Λ → MvPolynomial (Fin n) R, f = ∑ r : Λ, p r * g r ∧
      ∀ r : Λ, ((p r).support : Set (Fin n →₀ ℕ)) + ((g r).support : Set (Fin n →₀ ℕ)) ⊆
        (lowerClosure (f.support : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ))) ∧
    (∀ β : Fin n →₀ ℕ, Maximal (· ∈ (f.support : Set (Fin n →₀ ℕ))) β →
      ∃ r : Λ, domLeadingExp (g r) ≤ β) := by
  have hgb : IsDomGrobnerBasis g (taylorGridIdeal S B) :=
    (isDomGrobnerBasis_iff_zeta1_eq_zeta2_of_conditionD hSD hBfin hg hgQ hDfin).mpr heq
  exact ⟨(isDomGrobnerBasis_iff_forall_mem_ideal_support_subset hg hgQ).mp hgb f hf,
    (isDomGrobnerBasis_iff_forall_maximal_support hg hgQ).mp hgb f hf⟩

end Theorem42

end Papers.arxiv_2304_07701
