module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Eterović, Adele Padgett, "Some
   equations involving the gamma function", arXiv:2310.01658, https://arxiv.org/abs/2310.01658,
   DOI: https://doi.org/10.1090/tran/9361. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2310_01658.DominantRabinowitsch

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Noetherian.Basic
import Papers.arxiv_2310_01658.HomogeneousNonvanishing
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Primitive-Element Specialization Parametrization of Dominant Irreducible Varieties

This module proves the algebraic hyperplane-section and primitive-element parametrization theorem
(`Papers.«arxiv-2310.01658».exists_specialized_primitive_parametrization`) for Section 4 of
Sebastian Eterović and Adele Padgett, *Some equations involving the gamma function*,
`arXiv:2310.01658` (`transAMS.tex`), under standard Lean axioms.

Given a prime ideal $P \subseteq \mathbb{C}[X_1, \dots, X_n, Y_1, \dots, Y_n]$ with dominant first
projection (`P.comap (inclX n).toRingHom = ⊥`) and no identically zero $Y$-coordinate
(`∀ i, X (Sum.inr i) ∉ P`), choosing a transcendence basis $Y_T$ of $\mathrm{Frac}(\mathbb{C}[X, Y]
/ P)$ over $\mathbb{C}(X_1, \dots, X_n)$ and specializing $Y_j \mapsto X_j + a_j$ at a
discriminant-nonvanishing point produces a separable univariate polynomial
$M \in \mathbb{C}[X_1, \dots, X_n][W]$ of degree $d \ge 1$ together with rational branch formulas
$N_i(X, W) / D_i(X)$ parametrizing points of `zeroLocus ℂ P`.

## Main declarations

- `Papers.«arxiv-2310.01658».exists_specialized_primitive_parametrization`

## Source correspondence

In `transAMS.tex`:
- Section 4, generic hyperplane-section reduction to $\dim V = n$ and algebraic branch system
  (lines 939–952): `Papers.«arxiv-2310.01658».exists_specialized_primitive_parametrization`.

## Formalization notes

- In `transAMS.tex`, "algebraic variety" denotes an irreducible algebraic set (prime vanishing
  ideal $P$), which ensures that $\mathbb{C}[X, Y] / P$ is an integral domain so its fraction field
  admits a transcendence basis over $\mathbb{C}(X_1, \dots, X_n)$.
-/

public section

namespace Papers.arxiv_2310_01658

open Complex MvPolynomial Polynomial Set

section AlgebraicParametrization

private lemma exists_primitive_over_transcendence_base {n : ℕ}
    {P : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℂ)} [P.IsPrime]
    (hdom : P.comap (inclX n).toRingHom = ⊥)
    (hY0 : ∀ i : Fin n, MvPolynomial.X (Sum.inr i) ∉ P) :
    ∃ (T : Finset (Fin n)) (G : Finset (MvPolynomial (Fin n ⊕ Fin n) ℂ))
      (MT : Polynomial (MvPolynomial (Fin n ⊕ T) ℂ))
      (NT QT : Fin n → Polynomial (MvPolynomial (Fin n ⊕ T) ℂ))
      (DT HT ST : Fin n → MvPolynomial (Fin n ⊕ T) ℂ)
      (WT : Fin n → Polynomial (MvPolynomial (Fin n ⊕ T) ℂ))
      (SG : G → MvPolynomial (Fin n ⊕ T) ℂ)
      (UG : G → Polynomial (MvPolynomial (Fin n ⊕ T) ℂ)),
      Ideal.span (G : Set (MvPolynomial (Fin n ⊕ Fin n) ℂ)) = P ∧
      1 ≤ MT.natDegree ∧
      MT.leadingCoeff ≠ 0 ∧
      MT.coeff 0 ≠ 0 ∧
      MT.discr ≠ 0 ∧
      (∀ i, DT i ≠ 0) ∧
      (∀ i, HT i ≠ 0) ∧
      (∀ i, ST i ≠ 0) ∧
      (∀ g : G, SG g ≠ 0) ∧
      (∀ i, Polynomial.C (ST i) * (NT i * QT i - Polynomial.C (DT i * HT i)) = MT * WT i) ∧
      (∀ g : G,
        let Dall : MvPolynomial (Fin n ⊕ T) ℂ := ∏ i : Fin n, DT i
        let kdeg : ℕ := g.1.totalDegree
        let gCleared : Polynomial (MvPolynomial (Fin n ⊕ T) ℂ) :=
          ∑ d ∈ g.1.support,
            Polynomial.C (MvPolynomial.C (g.1.coeff d) *
              Dall ^ (kdeg - ∑ i : Fin n, d (Sum.inr i)) *
              (∏ i : Fin n, MvPolynomial.X (Sum.inl i) ^ d (Sum.inl i)) *
              (∏ i : Fin n, (∏ j ∈ Finset.univ.erase i, DT j) ^ d (Sum.inr i))) *
            (∏ i : Fin n, (NT i) ^ d (Sum.inr i))
        Polynomial.C (SG g) * gCleared = MT * (Polynomial.C (Dall ^ kdeg) * UG g)) := by
  classical
  let R := MvPolynomial (Fin n ⊕ Fin n) ℂ ⧸ P
  let : IsDomain R := Ideal.Quotient.isDomain P
  let K := FractionRing R
  let toK : R →+* K := algebraMap R K
  have htoK_inj : Function.Injective toK := IsFractionRing.injective R K
  let baseRing := MvPolynomial (Fin n) ℂ
  let F := FractionRing baseRing
  let inclR : baseRing →+* R := (Ideal.Quotient.mk P).comp (inclX n).toRingHom
  have hinclR_inj : Function.Injective inclR := by
    intro u v huv
    have hsub : u - v ∈ P.comap (inclX n).toRingHom := by
      rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
        ← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      exact sub_eq_zero.mpr huv
    rw [hdom, Ideal.mem_bot] at hsub
    exact sub_eq_zero.mp hsub
  let inclK : baseRing →+* K := toK.comp inclR
  have hinclK_inj : Function.Injective inclK := htoK_inj.comp hinclR_inj
  have hinclK_C : ∀ c : ℂ, inclK (MvPolynomial.C c) = algebraMap ℂ K c := fun c ↦ by
    change toK (Ideal.Quotient.mk P (inclX n (algebraMap ℂ baseRing c))) = _
    rw [(inclX n).commutes c]; rfl
  let fToK : F →+* K := IsFractionRing.lift hinclK_inj
  let : Algebra F K := fToK.toAlgebra
  have hfToK_inj : Function.Injective (algebraMap F K) := fToK.injective
  have hlift_eq : ∀ u : baseRing, fToK (algebraMap baseRing F u) = inclK u :=
    fun u ↦ IsFractionRing.lift_algebraMap hinclK_inj u
  have : CharZero K := charZero_of_injective_algebraMap (R := ℂ) (A := K) <| by
    have hcomp : (algebraMap ℂ K : ℂ → K) = inclK ∘ MvPolynomial.C :=
      funext fun c ↦ (hinclK_C c).symm
    rw [hcomp]
    exact hinclK_inj.comp (MvPolynomial.C_injective (R := ℂ) (σ := Fin n))
  have : CharZero F := charZero_of_injective_algebraMap (R := ℂ) (A := F) <| by
    have hcomp : (algebraMap ℂ F : ℂ → F) = algebraMap baseRing F ∘ MvPolynomial.C :=
      funext fun _ ↦ rfl
    rw [hcomp]
    exact (IsFractionRing.injective baseRing F).comp
      (MvPolynomial.C_injective (R := ℂ) (σ := Fin n))
  let y : Fin n → K := fun i ↦ toK (Ideal.Quotient.mk P (MvPolynomial.X (Sum.inr i)))
  have hy_ne : ∀ i : Fin n, y i ≠ 0 := fun i h0 ↦
    hY0 i (Ideal.Quotient.eq_zero_iff_mem.mp
      (htoK_inj (by dsimp only [y] at h0; rw [h0, map_zero])))
  let IndSets : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun T : Finset (Fin n) ↦ AlgebraicIndependent F (fun j : T ↦ y j.1)
  have hEmpty_mem : (∅ : Finset (Fin n)) ∈ IndSets := by
    simp only [IndSets, Finset.mem_filter, Finset.mem_univ, true_and]
    exact algebraicIndependent_iff_injective_aeval.mpr fun p q hpq ↦ by
      have hp : p = MvPolynomial.C (MvPolynomial.constantCoeff p) :=
        MvPolynomial.eq_C_of_isEmpty p
      have hq : q = MvPolynomial.C (MvPolynomial.constantCoeff q) :=
        MvPolynomial.eq_C_of_isEmpty q
      rw [hp, hq, MvPolynomial.aeval_C, MvPolynomial.aeval_C] at hpq
      rw [hp, hq, hfToK_inj hpq]
  obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image IndSets Finset.card ⟨∅, hEmpty_mem⟩
  have hT_ind : AlgebraicIndependent F (fun j : T ↦ y j.1) := (Finset.mem_filter.mp hT_mem).2
  let baseT := MvPolynomial (Fin n ⊕ T) ℂ
  let valT : Fin n ⊕ T → K
    | Sum.inl i => inclK (MvPolynomial.X i)
    | Sum.inr j => y j.1
  let mapT : baseT →ₐ[ℂ] K := MvPolynomial.aeval valT
  have hmapT_X_inl : ∀ i : Fin n, mapT (MvPolynomial.X (Sum.inl i)) = inclK (MvPolynomial.X i) :=
    fun i ↦ MvPolynomial.aeval_X valT (Sum.inl i)
  have hmapT_X_inr : ∀ j : T, mapT (MvPolynomial.X (Sum.inr j)) = y j.1 :=
    fun j ↦ MvPolynomial.aeval_X valT (Sum.inr j)
  have hmapT_C : ∀ c : ℂ, mapT (MvPolynomial.C c) = algebraMap ℂ K c :=
    fun c ↦ MvPolynomial.aeval_C valT c
  have hmapT_ren : ∀ u : baseRing, mapT (MvPolynomial.rename Sum.inl u) = inclK u := by
    intro u
    induction u using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.rename_C, hmapT_C, hinclK_C]
    | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂]
    | mul_X u₁ i hu₁ => rw [map_mul, MvPolynomial.rename_X, map_mul, hu₁, hmapT_X_inl, map_mul]
  have hmapT_inj : Function.Injective mapT := by
    let eSwap : Fin n ⊕ T ≃ T ⊕ Fin n := Equiv.sumComm (Fin n) T
    let eSum := (MvPolynomial.renameEquiv ℂ eSwap).trans (MvPolynomial.sumAlgEquiv ℂ T (Fin n))
    let toF : MvPolynomial T baseRing →+* MvPolynomial T F :=
      MvPolynomial.map (algebraMap baseRing F)
    have htoF_inj : Function.Injective toF :=
      MvPolynomial.map_injective _ (IsFractionRing.injective baseRing F)
    have hcomp : ∀ p : baseT,
        mapT p = MvPolynomial.aeval (R := F) (fun j : T ↦ y j.1) (toF (eSum p)) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        rw [hmapT_C]
        have heC : eSum (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := by
          dsimp only [eSum]
          rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
            MvPolynomial.sumAlgEquiv_C_inl]
        rw [heC, MvPolynomial.map_C, MvPolynomial.aeval_C]
        change algebraMap ℂ K c = fToK (algebraMap baseRing F (MvPolynomial.C c))
        rw [hlift_eq, hinclK_C]
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | mul_X p₁ k hp₁ =>
        simp only [map_mul, hp₁]; congr 1
        rcases k with i | j
        · rw [hmapT_X_inl]
          have heX : eSum (MvPolynomial.X (Sum.inl i)) = MvPolynomial.C (MvPolynomial.X i) := by
            dsimp only [eSum, eSwap]
            rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
              Equiv.sumComm_apply, Sum.swap_inl, MvPolynomial.sumAlgEquiv_X_inr]
          rw [heX, MvPolynomial.map_C, MvPolynomial.aeval_C]
          exact (hlift_eq (MvPolynomial.X i)).symm
        · rw [hmapT_X_inr]
          have heX : eSum (MvPolynomial.X (Sum.inr j)) = MvPolynomial.X j := by
            dsimp only [eSum, eSwap]
            rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
              Equiv.sumComm_apply, Sum.swap_inr, MvPolynomial.sumAlgEquiv_X_inl]
          rw [heX, MvPolynomial.map_X, MvPolynomial.aeval_X]
    intro p₁ p₂ hp
    rw [hcomp p₁, hcomp p₂] at hp
    exact eSum.injective (htoF_inj (hT_ind hp))
  let L := IntermediateField.adjoin F (Set.range fun j : T ↦ y j.1)
  have hL_range : ∀ p : baseT, mapT p ∈ L := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hc : mapT (MvPolynomial.C c) =
          algebraMap F K (algebraMap baseRing F (MvPolynomial.C c)) := by
        rw [hmapT_C]
        change algebraMap ℂ K c = fToK (algebraMap baseRing F (MvPolynomial.C c))
        rw [hlift_eq, hinclK_C]
      rw [hc]; exact L.algebraMap_mem _
    | add p₁ p₂ hp₁ hp₂ => rw [map_add]; exact L.add_mem hp₁ hp₂
    | mul_X p₁ k hp₁ =>
      rw [map_mul]; refine L.mul_mem hp₁ ?_
      rcases k with i | j
      · have hi : mapT (MvPolynomial.X (Sum.inl i)) =
            algebraMap F K (algebraMap baseRing F (MvPolynomial.X i)) := by
          rw [hmapT_X_inl]; exact (hlift_eq (MvPolynomial.X i)).symm
        rw [hi]; exact L.algebraMap_mem _
      · rw [hmapT_X_inr]; exact IntermediateField.subset_adjoin F _ ⟨j, rfl⟩
  let mapTL : baseT →+* L :=
    { toFun := fun p ↦ ⟨mapT p, hL_range p⟩
      map_one' := Subtype.ext (map_one mapT)
      map_mul' := fun a b ↦ Subtype.ext (map_mul mapT a b)
      map_zero' := Subtype.ext (map_zero mapT)
      map_add' := fun a b ↦ Subtype.ext (map_add mapT a b) }
  have hmapTL_inj : Function.Injective mapTL := fun a b hab ↦
    hmapT_inj (congrArg Subtype.val hab)
  have hL_frac : ∀ α : L, ∃ p q : baseT, q ≠ 0 ∧ α = mapTL p / mapTL q := by
    let S_frac : IntermediateField F K :=
      { carrier := {x : K | ∃ p q : baseT, q ≠ 0 ∧ x = mapT p / mapT q}
        add_mem' := by
          rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
          refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
          have hm₁ : mapT q₁ ≠ 0 := (map_ne_zero_iff mapT hmapT_inj).mpr hq₁
          have hm₂ : mapT q₂ ≠ 0 := (map_ne_zero_iff mapT hmapT_inj).mpr hq₂
          rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hm₁ hm₂]; ring
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
          exact ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, by simp [div_mul_div_comm]⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        inv_mem' := by
          rintro _ ⟨p, q, hq, rfl⟩
          by_cases hp : p = 0
          · subst hp; exact ⟨0, 1, one_ne_zero, by simp⟩
          · exact ⟨q, p, hp, by simp [inv_div]⟩
        algebraMap_mem' := fun a ↦ by
          obtain ⟨⟨num, den⟩, hfrac⟩ := IsLocalization.surj (nonZeroDivisors baseRing) a
          have hden : (den : baseRing) ≠ 0 := nonZeroDivisors.ne_zero den.2
          refine ⟨MvPolynomial.rename Sum.inl num, MvPolynomial.rename Sum.inl (den : baseRing),
            fun h0 ↦ hden (MvPolynomial.rename_injective Sum.inl Sum.inl_injective
              (by rw [h0, map_zero])), ?_⟩
          rw [hmapT_ren, hmapT_ren]
          have hdenK : inclK (den : baseRing) ≠ 0 := (map_ne_zero_iff inclK hinclK_inj).mpr hden
          have hlift := congrArg fToK hfrac
          simp only [map_mul, hlift_eq] at hlift
          exact eq_div_of_mul_eq hdenK hlift }
    intro α
    have hle : L ≤ S_frac := IntermediateField.adjoin_le_iff.mpr <| by
      rintro _ ⟨j, rfl⟩
      exact ⟨MvPolynomial.X (Sum.inr j), 1, one_ne_zero, by rw [map_one, div_one, hmapT_X_inr]⟩
    obtain ⟨p, q, hq, hval⟩ := hle α.2
    exact ⟨p, q, hq, Subtype.ext hval⟩
  have hy_alg : ∀ i : Fin n, IsIntegral L (y i) := by
    intro i
    rw [isAlgebraic_iff_isIntegral.symm]
    by_cases hiT : i ∈ T
    · exact isAlgebraic_algebraMap
        (⟨y i, IntermediateField.subset_adjoin F _ ⟨⟨i, hiT⟩, rfl⟩⟩ : L)
    · let T' := insert i T
      have hnot : ¬ AlgebraicIndependent F (fun j : T' ↦ y j.1) := fun hind ↦ by
        have hle := hT_max T' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind⟩)
        rw [Finset.card_insert_of_notMem hiT] at hle; omega
      have htrans_not :
          ¬ Transcendental (Algebra.adjoin F (Set.range fun j : T ↦ y j.1)) (y i) := by
        intro htr
        apply hnot
        have hopt :
            AlgebraicIndependent F (fun o : Option T ↦ o.elim (y i) (fun j : T ↦ y j.1)) :=
          (hT_ind.option_iff_transcendental (y i)).mpr htr
        let e : T' ≃ Option T :=
          { toFun := fun j ↦ if h : j.1 = i then none else
              some ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left h⟩
            invFun := fun o ↦ o.elim ⟨i, Finset.mem_insert_self i T⟩
              (fun j ↦ ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
            left_inv := fun j ↦ by by_cases h : j.1 = i <;> (ext; simp [h])
            right_inv := fun o ↦ by
              cases o with
              | none => simp
              | some j => simp [show j.1 ≠ i from fun heq ↦ hiT (heq ▸ j.2)] }
        have hcomp : (fun j : T' ↦ y j.1) =
            (fun o : Option T ↦ o.elim (y i) (fun j : T ↦ y j.1)) ∘ e := by
          ext j; by_cases h : j.1 = i <;> simp [e, h]
        rw [hcomp]
        exact hopt.comp e e.injective
      have halg_adjoin : IsAlgebraic (Algebra.adjoin F (Set.range fun j : T ↦ y j.1)) (y i) := by
        simpa [Transcendental] using htrans_not
      let incAL : (Algebra.adjoin F (Set.range fun j : T ↦ y j.1)) →+* L :=
        (Subalgebra.inclusion (Algebra.adjoin_le_iff.mpr fun _ hx ↦
          IntermediateField.subset_adjoin F _ hx)).toRingHom
      obtain ⟨p, hp0, hpeval⟩ := halg_adjoin
      refine ⟨p.map incAL, fun h0 ↦ hp0 ?_, ?_⟩
      · have hinj : Function.Injective incAL := fun a b hab ↦
          Subtype.ext (congrArg (fun x : L ↦ (x : K)) hab)
        exact Polynomial.map_injective incAL hinj (by rw [h0, Polynomial.map_zero])
      · rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hpeval
  have hK_eq_adjoin : IntermediateField.adjoin L (Set.range y) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨⟨num, den⟩, hfrac⟩ := IsLocalization.surj (nonZeroDivisors R) z
    have hR_in : ∀ r : R, toK r ∈ IntermediateField.adjoin L (Set.range y) := by
      intro r
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
      induction p using MvPolynomial.induction_on with
      | C c =>
        have hc : toK (Ideal.Quotient.mk P (MvPolynomial.C c)) =
            algebraMap L K (algebraMap F L (algebraMap baseRing F (MvPolynomial.C c))) := by
          change toK (Ideal.Quotient.mk P (MvPolynomial.C c)) =
            fToK (algebraMap baseRing F (MvPolynomial.C c))
          rw [hlift_eq, hinclK_C]; rfl
        rw [hc]; exact IntermediateField.algebraMap_mem _ _
      | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add]; exact add_mem hp₁ hp₂
      | mul_X p₁ k hp₁ =>
        rw [map_mul, map_mul]; refine mul_mem hp₁ ?_
        rcases k with i | i
        · have hi : toK (Ideal.Quotient.mk P (MvPolynomial.X (Sum.inl i))) =
              algebraMap L K (algebraMap F L (algebraMap baseRing F (MvPolynomial.X i))) := by
            have h1 : toK (Ideal.Quotient.mk P (MvPolynomial.X (Sum.inl i))) =
                inclK (MvPolynomial.X i) := by
              change toK (Ideal.Quotient.mk P (MvPolynomial.X (Sum.inl i))) =
                toK (Ideal.Quotient.mk P (inclX n (MvPolynomial.X i)))
              rw [inclX_X]
            rw [h1]; exact (hlift_eq (MvPolynomial.X i)).symm
          rw [hi]; exact IntermediateField.algebraMap_mem _ _
        · exact IntermediateField.subset_adjoin L _ ⟨i, rfl⟩
    have hden0 : toK den ≠ 0 := (map_ne_zero_iff toK htoK_inj).mpr (nonZeroDivisors.ne_zero den.2)
    rw [eq_div_of_mul_eq hden0 hfrac]
    exact div_mem (hR_in num) (hR_in den)
  have hfinLK : FiniteDimensional L K := by
    have hfin := IntermediateField.finiteDimensional_adjoin (K := L) (S := Set.range y)
      (fun _ ⟨i, hi⟩ ↦ hi ▸ hy_alg i)
    rw [hK_eq_adjoin] at hfin
    exact Module.Finite.equiv (IntermediateField.topEquiv (F := L) (E := K)).toLinearEquiv
  have : CharZero L := charZero_of_injective_algebraMap (R := F) (A := L) (algebraMap F L).injective
  obtain ⟨G, hG_span⟩ := IsNoetherian.noetherian P
  have hval_all : ∀ g : MvPolynomial (Fin n ⊕ Fin n) ℂ,
      MvPolynomial.eval₂ ((algebraMap L K).comp (mapTL.comp (algebraMap ℂ baseT)))
        (Sum.elim (fun i ↦ algebraMap L K (mapTL (MvPolynomial.X (Sum.inl i)))) y) g =
        toK (Ideal.Quotient.mk P g) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.eval₂_C]
      change mapT (MvPolynomial.C c) = toK (Ideal.Quotient.mk P (MvPolynomial.C c))
      rw [hmapT_C]; rfl
    | add p₁ p₂ hp₁ hp₂ => rw [MvPolynomial.eval₂_add, hp₁, hp₂, map_add, map_add]
    | mul_X p₁ k hp₁ =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp₁, map_mul, map_mul]
      congr 1
      rcases k with i | i
      · change mapT (MvPolynomial.X (Sum.inl i)) =
          toK (Ideal.Quotient.mk P (MvPolynomial.X (Sum.inl i)))
        rw [hmapT_X_inl]
        change toK (Ideal.Quotient.mk P (inclX n (MvPolynomial.X i))) = _
        rw [inclX_X]
      · rfl
  have hG_zero : ∀ g ∈ G,
      MvPolynomial.eval₂ ((algebraMap L K).comp (mapTL.comp (algebraMap ℂ baseT)))
        (Sum.elim (fun i ↦ algebraMap L K (mapTL (MvPolynomial.X (Sum.inl i)))) y) g = 0 := by
    intro g hg
    rw [hval_all g]
    have hgP : g ∈ P := hG_span ▸ Ideal.subset_span hg
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hgP, map_zero]
  obtain ⟨MT, NT, QT, DT, HT, ST, WT, SG, UG,
    hMT_deg, hMT_lc, hMT_c0, hMT_discr, hDT, hHT, hST, hSG, hST_eq, hGen⟩ :=
    exists_primitive_clearing_abstract mapTL hmapTL_inj hL_frac
      (fun i ↦ MvPolynomial.X (Sum.inl i)) y hy_ne G hG_zero
  exact ⟨T, G, MT, NT, QT, DT, HT, ST, WT, SG, UG, hG_span,
    hMT_deg, hMT_lc, hMT_c0, hMT_discr, hDT, hHT, hST, hSG, hST_eq, hGen⟩

/-- Given a prime ideal $P \subseteq \mathbb{C}[X_1, \dots, X_n, Y_1, \dots, Y_n]$ with dominant
first projection (`P.comap (inclX n).toRingHom = ⊥`) and no identically zero $Y$-coordinates
(`∀ i, X (Sum.inr i) ∉ P`), choosing a transcendence basis of $\mathrm{Frac}(\mathbb{C}[X, Y] / P)$
over $\mathbb{C}(X_1, \dots, X_n)$ among $\{Y_j\}$ and specializing those free variables to
$X_j + a_j$ produces a univariate polynomial $M \in \mathbb{C}[X_1, \dots, X_n][W]$ of degree
$d \ge 1$ with nonzero leading coefficient, constant coefficient, and discriminant, together with
rational representations $A_i(X, W) = N_i(X, W) / D_i(X)$ ($D_i \ne 0$), reciprocal witnesses
$Q_i, H_i, S_i$ ($H_i, S_i \ne 0$), and a nonvanishing guard $G_{\mathrm{nz}} \ne 0$ such that at
any $(z, w) \in \mathbb{C}^n \times \mathbb{C}$ where $M(z, w) = 0$ and all guard polynomials are
nonzero, $(z, N_1(z, w) / D_1(z), \dots, N_n(z, w) / D_n(z)) \in \mathrm{zeroLocus}\;\mathbb{C}\;P$
and every $N_i(z, w) \ne 0$. -/
theorem exists_specialized_primitive_parametrization {n : ℕ}
    {P : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℂ)} [P.IsPrime]
    (hdom : P.comap (inclX n).toRingHom = ⊥)
    (hY0 : ∀ i : Fin n, MvPolynomial.X (Sum.inr i) ∉ P) :
    ∃ (M : Polynomial (MvPolynomial (Fin n) ℂ))
      (N Q : Fin n → Polynomial (MvPolynomial (Fin n) ℂ))
      (D H S : Fin n → MvPolynomial (Fin n) ℂ),
      1 ≤ M.natDegree ∧
      M.leadingCoeff ≠ 0 ∧
      M.coeff 0 ≠ 0 ∧
      M.discr ≠ 0 ∧
      (∀ i, D i ≠ 0) ∧
      (∀ i, H i ≠ 0) ∧
      (∀ i, S i ≠ 0) ∧
      (∀ i, ∀ (z : Fin n → ℂ) (w : ℂ),
        Polynomial.eval w (M.map (MvPolynomial.eval z)) = 0 →
        MvPolynomial.eval z (S i) ≠ 0 →
        Polynomial.eval w ((N i).map (MvPolynomial.eval z)) *
          Polynomial.eval w ((Q i).map (MvPolynomial.eval z)) =
          MvPolynomial.eval z (D i) * MvPolynomial.eval z (H i)) ∧
      (∃ G_nz : MvPolynomial (Fin n) ℂ, G_nz ≠ 0 ∧
        ∀ (z : Fin n → ℂ) (w : ℂ),
          Polynomial.eval w (M.map (MvPolynomial.eval z)) = 0 →
          MvPolynomial.eval z G_nz ≠ 0 →
          (∀ i, MvPolynomial.eval z (D i) ≠ 0) →
          Sum.elim z (fun i ↦ Polynomial.eval w ((N i).map (MvPolynomial.eval z)) /
            MvPolynomial.eval z (D i)) ∈ MvPolynomial.zeroLocus ℂ P) := by
  classical
  obtain ⟨T, G, MT, NT, QT, DT, HT, ST, WT, SG, UG,
    hG_span, hMT_deg_pos, hMT_lc, hMT_c0, hMT_discr, hDT, hHT, hST, hSG, hST_eq, hGenCleared⟩ :=
    exists_primitive_over_transcendence_base hdom hY0
  let baseRing := MvPolynomial (Fin n) ℂ
  let baseT := MvPolynomial (Fin n ⊕ T) ℂ
  let Φ_T : baseT :=
    MT.leadingCoeff * MT.coeff 0 * MT.discr *
      (∏ i : Fin n, DT i * HT i * ST i) *
      (∏ g : G, SG g)
  have hΦ_ne : Φ_T ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hMT_lc hMT_c0) hMT_discr) ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
        mul_ne_zero (mul_ne_zero (hDT i) (hHT i)) (hST i)
    · exact Finset.prod_ne_zero_iff.mpr fun g _ ↦ hSG g
  obtain ⟨ptR, -, hpt⟩ := exists_real_ge_one_eval_ne_zero hΦ_ne
  let pt : Fin n ⊕ T → ℂ := fun k ↦ (ptR k : ℂ)
  let aT : T → ℂ := fun j ↦ pt (Sum.inr j) - pt (Sum.inl j.1)
  let specVal : Fin n ⊕ T → baseRing :=
    Sum.elim MvPolynomial.X fun j : T ↦ MvPolynomial.X j.1 + MvPolynomial.C (aT j)
  let spec : baseT →ₐ[ℂ] baseRing := MvPolynomial.aeval specVal
  have hspec_C : ∀ c : ℂ, spec (MvPolynomial.C c) = MvPolynomial.C c := fun c ↦
    MvPolynomial.aeval_C specVal c
  have hspec_X_inl : ∀ i : Fin n, spec (MvPolynomial.X (Sum.inl i)) = MvPolynomial.X i := fun i ↦
    MvPolynomial.aeval_X specVal (Sum.inl i)
  have hspec_X_inr : ∀ j : T,
      spec (MvPolynomial.X (Sum.inr j)) = MvPolynomial.X j.1 + MvPolynomial.C (aT j) := fun j ↦
    MvPolynomial.aeval_X specVal (Sum.inr j)
  have hspec_eval : ∀ p : baseT,
      MvPolynomial.eval (fun i ↦ pt (Sum.inl i)) (spec p) = MvPolynomial.eval pt p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [hspec_C, MvPolynomial.eval_C, MvPolynomial.eval_C]
    | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
    | mul_X p₁ k hp₁ =>
      simp only [map_mul, hp₁]; congr 1
      rcases k with i | j
      · rw [hspec_X_inl, MvPolynomial.eval_X, MvPolynomial.eval_X]
      · rw [hspec_X_inr, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, MvPolynomial.eval_X]
        dsimp only [aT]; ring
  have hspec_ne_of_dvd : ∀ p : baseT, p ∣ Φ_T → spec p ≠ 0 := by
    rintro p ⟨q, hq⟩ h0
    apply hpt
    rw [← hspec_eval Φ_T, hq, map_mul, h0, zero_mul, map_zero]
  let M : Polynomial baseRing := MT.map spec.toRingHom
  let N : Fin n → Polynomial baseRing := fun i ↦ (NT i).map spec.toRingHom
  let Q : Fin n → Polynomial baseRing := fun i ↦ (QT i).map spec.toRingHom
  let D : Fin n → baseRing := fun i ↦ spec (DT i)
  let H : Fin n → baseRing := fun i ↦ spec (HT i)
  let S : Fin n → baseRing := fun i ↦ spec (ST i)
  have hM_lc_ne : spec MT.leadingCoeff ≠ 0 :=
    hspec_ne_of_dvd MT.leadingCoeff ⟨MT.coeff 0 * MT.discr *
      (∏ i : Fin n, DT i * HT i * ST i) * (∏ g : G, SG g), by dsimp only [Φ_T]; ring⟩
  have hM_deg : M.natDegree = MT.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero spec.toRingHom hM_lc_ne
  have hM_lc : M.leadingCoeff ≠ 0 := by
    rwa [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero spec.toRingHom hM_lc_ne]
  have hM_c0 : M.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_map]
    exact hspec_ne_of_dvd (MT.coeff 0) ⟨MT.leadingCoeff * MT.discr *
      (∏ i : Fin n, DT i * HT i * ST i) * (∏ g : G, SG g), by dsimp only [Φ_T]; ring⟩
  have hM_discr : M.discr ≠ 0 := by
    rw [Polynomial.discr_map_of_natDegree_eq spec.toRingHom hM_deg]
    exact hspec_ne_of_dvd MT.discr ⟨MT.leadingCoeff * MT.coeff 0 *
      (∏ i : Fin n, DT i * HT i * ST i) * (∏ g : G, SG g), by dsimp only [Φ_T]; ring⟩
  have hdvd_i : ∀ i : Fin n, DT i * HT i * ST i ∣ Φ_T := fun i ↦
    (Finset.dvd_prod_of_mem (fun j : Fin n ↦ DT j * HT j * ST j) (Finset.mem_univ i)).trans
      ⟨MT.leadingCoeff * MT.coeff 0 * MT.discr * (∏ g : G, SG g), by dsimp only [Φ_T]; ring⟩
  have hD_ne : ∀ i, D i ≠ 0 := fun i ↦
    hspec_ne_of_dvd (DT i) (dvd_trans ⟨HT i * ST i, by ring⟩ (hdvd_i i))
  have hH_ne : ∀ i, H i ≠ 0 := fun i ↦
    hspec_ne_of_dvd (HT i) (dvd_trans ⟨DT i * ST i, by ring⟩ (hdvd_i i))
  have hS_ne : ∀ i, S i ≠ 0 := fun i ↦
    hspec_ne_of_dvd (ST i) (dvd_trans ⟨DT i * HT i, by ring⟩ (hdvd_i i))
  have hSG_ne : ∀ g : G, spec (SG g) ≠ 0 := fun g ↦
    hspec_ne_of_dvd (SG g) ((Finset.dvd_prod_of_mem (fun g' : G ↦ SG g') (Finset.mem_univ g)).trans
      ⟨MT.leadingCoeff * MT.coeff 0 * MT.discr *
        (∏ i : Fin n, DT i * HT i * ST i), by dsimp only [Φ_T]; ring⟩)
  refine ⟨M, N, Q, D, H, S, by omega, hM_lc, hM_c0, hM_discr, hD_ne, hH_ne, hS_ne, ?_, ?_⟩
  · intro i z w hMw hSz
    let evT : baseT →+* ℂ := (MvPolynomial.eval z).comp spec.toRingHom
    have h1 := congrArg (fun p : Polynomial baseT ↦ Polynomial.eval w (p.map evT)) (hST_eq i)
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, map_mul] at h1
    have hMT_ev : Polynomial.eval w (MT.map evT) = 0 := by
      have : MT.map evT = M.map (MvPolynomial.eval z) := by simp [M, evT, Polynomial.map_map]
      rw [this]; exact hMw
    rw [hMT_ev, zero_mul] at h1
    have hSev : evT (ST i) ≠ 0 := hSz
    have hsub0 := (mul_eq_zero.mp h1).resolve_left hSev
    have hNeq : (NT i).map evT = (N i).map (MvPolynomial.eval z) := by
      simp [N, evT, Polynomial.map_map]
    have hQeq : (QT i).map evT = (Q i).map (MvPolynomial.eval z) := by
      simp [Q, evT, Polynomial.map_map]
    rw [hNeq, hQeq, sub_eq_zero] at hsub0
    exact hsub0
  · let G_nz : baseRing := ∏ g : G, spec (SG g)
    have hG_nz_ne : G_nz ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ ↦ hSG_ne g
    refine ⟨G_nz, hG_nz_ne, fun z w hMw hGnz hDz ↦ ?_⟩
    rw [← hG_span, MvPolynomial.zeroLocus_span]
    intro g hg
    let g' : G := ⟨g, hg⟩
    have hSGz : MvPolynomial.eval z (spec (SG g')) ≠ 0 := fun h0 ↦ hGnz <| by
      dsimp only [G_nz]; rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ g') h0
    let evT : baseT →+* ℂ := (MvPolynomial.eval z).comp spec.toRingHom
    have hD_ev : ∀ i : Fin n, evT (DT i) ≠ 0 := hDz
    let Dall : baseT := ∏ i : Fin n, DT i
    let kdeg : ℕ := g.totalDegree
    let gCleared : Polynomial baseT :=
      ∑ d ∈ g.support,
        Polynomial.C (MvPolynomial.C (g.coeff d) *
          Dall ^ (kdeg - ∑ i : Fin n, d (Sum.inr i)) *
          (∏ i : Fin n, MvPolynomial.X (Sum.inl i) ^ d (Sum.inl i)) *
          (∏ i : Fin n, (∏ j ∈ Finset.univ.erase i, DT j) ^ d (Sum.inr i))) *
        (∏ i : Fin n, (NT i) ^ d (Sum.inr i))
    have hdiv_baseT : Polynomial.C (SG g') * gCleared =
        MT * (Polynomial.C (Dall ^ kdeg) * UG g') := hGenCleared g'
    have hgCleared_ev0 : Polynomial.eval w (gCleared.map evT) = 0 := by
      have h1 := congrArg (fun p : Polynomial baseT ↦ Polynomial.eval w (p.map evT)) hdiv_baseT
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at h1
      have hMT_ev : Polynomial.eval w (MT.map evT) = 0 := by
        have : MT.map evT = M.map (MvPolynomial.eval z) := by simp [M, evT, Polynomial.map_map]
        rw [this]; exact hMw
      rw [hMT_ev, zero_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left hSGz
    let Avals : Fin n → ℂ := fun i ↦
      Polynomial.eval w ((N i).map (MvPolynomial.eval z)) / MvPolynomial.eval z (D i)
    have hDall_ev_ne : evT Dall ≠ 0 := by
      simp only [Dall, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hD_ev i
    have hgCleared_val : Polynomial.eval w (gCleared.map evT) =
        evT Dall ^ kdeg * MvPolynomial.aeval (Sum.elim z Avals) g := by
      rw [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_eq', Finset.mul_sum]
      change (Polynomial.evalRingHom w) (gCleared.map evT) = _
      simp only [gCleared, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_prod, Polynomial.map_pow, map_sum, map_mul, map_pow, map_prod,
        Polynomial.coe_evalRingHom, Polynomial.eval_C]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hle_tot : (d.sum fun _ e ↦ e) ≤ kdeg := MvPolynomial.le_totalDegree hd
      have hsum_d : (d.sum fun _ e ↦ e) =
          (∑ i : Fin n, d (Sum.inl i)) + (∑ i : Fin n, d (Sum.inr i)) := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
      have hle_inr : ∑ i : Fin n, d (Sum.inr i) ≤ kdeg := by omega
      rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have hev_C : evT (MvPolynomial.C (g.coeff d)) = g.coeff d := by
        change MvPolynomial.eval z (spec (MvPolynomial.C (g.coeff d))) = g.coeff d
        rw [hspec_C, MvPolynomial.eval_C]
      have hev_X : ∀ i : Fin n, evT (MvPolynomial.X (Sum.inl i)) = z i := fun i ↦ by
        change MvPolynomial.eval z (spec (MvPolynomial.X (Sum.inl i))) = z i
        rw [hspec_X_inl, MvPolynomial.eval_X]
      have hev_N : ∀ i : Fin n,
          Polynomial.eval w ((NT i).map evT) = Avals i * evT (DT i) := fun i ↦ by
        have hNeq : (NT i).map evT = (N i).map (MvPolynomial.eval z) := by
          simp [N, evT, Polynomial.map_map]
        rw [hNeq]
        dsimp only [Avals, D]
        have hDz_i : MvPolynomial.eval z (spec (DT i)) ≠ 0 := hDz i
        exact (div_mul_cancel₀ _ hDz_i).symm
      have hD_prod_i : ∀ i : Fin n,
          (∏ j ∈ Finset.univ.erase i, evT (DT j)) * evT (DT i) = evT Dall := fun i ↦ by
        simp only [Dall, map_prod, mul_comm _ (evT (DT i))]
        exact Finset.mul_prod_erase Finset.univ (fun j ↦ evT (DT j)) (Finset.mem_univ i)
      simp only [hev_C, hev_X, hev_N, mul_pow, Finset.prod_mul_distrib]
      have hD_rhs : (∏ i : Fin n, (∏ j ∈ Finset.univ.erase i, evT (DT j)) ^ d (Sum.inr i)) *
          (∏ i : Fin n, evT (DT i) ^ d (Sum.inr i)) =
          evT Dall ^ ∑ i : Fin n, d (Sum.inr i) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← mul_pow, hD_prod_i i]
      have hpow_add : evT Dall ^ (kdeg - ∑ i : Fin n, d (Sum.inr i)) *
          evT Dall ^ ∑ i : Fin n, d (Sum.inr i) = evT Dall ^ kdeg := by
        rw [← pow_add, Nat.sub_add_cancel hle_inr]
      linear_combination
        g.coeff d * (∏ i : Fin n, z i ^ d (Sum.inl i)) * (∏ i : Fin n, Avals i ^ d (Sum.inr i)) *
          (evT Dall ^ (kdeg - ∑ i : Fin n, d (Sum.inr i)) * hD_rhs + hpow_add)
    rw [hgCleared_val] at hgCleared_ev0
    exact (mul_eq_zero.mp hgCleared_ev0).resolve_left (pow_ne_zero kdeg hDall_ev_ne)

end AlgebraicParametrization

end Papers.arxiv_2310_01658
