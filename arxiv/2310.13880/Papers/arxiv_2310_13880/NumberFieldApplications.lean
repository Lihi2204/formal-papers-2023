module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M Krithika, P Vanchinathan, "An Elementary
   Problem in Galois Theory about the Roots of Irreducible Polynomials", arXiv:2310.13880v2,
   https://arxiv.org/abs/2310.13880v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.NumberTheory.NumberField.Basic
public import Papers.arxiv_2310_13880.Basic
public import TauCeti.FieldTheory.GaloisGroups.Symmetric.Basic

import PaperLib.FieldTheory.Galois.Compositum
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.Polynomial.GaussLemma
import Papers.arxiv_2310_13880.ClusterMagnification
import Papers.arxiv_2310_13880.DisjointCyclotomic
import Papers.arxiv_2310_13880.ExampleTwo
import Papers.arxiv_2310_13880.GroupNormalizers
import TauCeti.Algebra.Polynomial.ChineseRemainder
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.FieldTheory.Finite.FactorizationPattern
import TauCeti.FieldTheory.Finite.Irreducible
import TauCeti.FieldTheory.GaloisGroups.Reduction
import TauCeti.NumberTheory.NumberField.Index.Basic
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.Inertia
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.RingTheory.Polynomial.FactorDegrees

/-!
# Proposition 2 and Theorem 2 over Algebraic Number Fields

This module formalizes Proposition 2 (`\label{singleton}`) and Theorem 2 (`\label{application}`)
from M. Krithika and P. Vanchinathan, *An Elementary Problem in Galois Theory about the Roots of
Irreducible Polynomials* (`arXiv:2310.13880`):

1. **Proposition 2 (`\label{singleton}`, `lines 408–411`)**: proved under standard Lean axioms,
   for any algebraic number field `K` and integer `n ≥ 3`, there exists a monic irreducible
   polynomial `f : K[X]` of degree `n` with full symmetric Galois group `Sₙ` and singleton root
   clusters (`polyClusterSize K f = 1`).
2. **Theorem 2 (`\label{application}`, `lines 145–152`)**:
   - Part (a): for any number field `K`, `n ≥ 3`, and `d ≥ 1`, there exists an irreducible
     polynomial `f : K[X]` of degree `n * d` with `polyClusterSize K f = d`.
   - Part (b): for `K = ℚ` and any positive even `d`, there exists an irreducible polynomial
     `f : ℚ[X]` of degree `2 * d` with `polyClusterSize ℚ f = d`.

## Main declarations

- `Papers.«arxiv-2310.13880».exists_irred_hasFullSymmetricGaloisGroup_numberField`: existence of
  monic irreducible polynomials over any number field `K` with Galois group `Sₙ`.
- `Papers.«arxiv-2310.13880».exists_irred_polyClusterSize_eq_one`: **Proposition 2**, existence of
  degree-`n` (`n ≥ 3`) irreducible polynomials with `polyClusterSize K f = 1`.
- `Papers.«arxiv-2310.13880».exists_irred_polyClusterSize_eq_of_ge_three`: **Theorem 2(a)**.
- `Papers.«arxiv-2310.13880».exists_irred_rat_polyClusterSize_eq_of_even`: **Theorem 2(b)**.
- `Papers.«arxiv-2310.13880».theorem2_application`: **Theorem 2**, combined parts (a) and (b).

## Source correspondence

- `main.tex`:
  - Proposition 2 (`\label{singleton}`, `lines 408–411`).
  - Theorem 2 (`\label{application}`, `lines 145–152`, proofs `lines 435–465`).
-/

public section

open Module Polynomial IntermediateField

open scoped NumberField

namespace Papers.arxiv_2310_13880

noncomputable section

section PropositionTwo

private lemma ramifiedPrimes_eq_of_ringEquiv {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) :
    NumberField.ramifiedPrimes K = NumberField.ramifiedPrimes L :=
  ({ e with commutes' := fun q ↦ by simp } : K ≃ₐ[ℚ] L).ramifiedPrimes_eq

private lemma discr_eq_of_ringEquiv {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) :
    NumberField.discr K = NumberField.discr L :=
  NumberField.discr_eq_discr_of_algEquiv K ({ e with commutes' := fun q ↦ by simp } : K ≃ₐ[ℚ] L)

private lemma exists_monic_int_fullSym_coprime_discr (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ f₀ : ℤ[X], f₀.Monic ∧ f₀.natDegree = n ∧
      Irreducible (f₀.map (Int.castRingHom ℚ)) ∧
      (f₀.map (Int.castRingHom ℚ)).HasFullSymmetricGaloisGroup ∧
      ∀ p ∈ (NumberField.discr K).natAbs.primeFactors, ¬ (p : ℤ) ∣ f₀.discr := by
  classical
  let S₀ : Finset ℕ := (NumberField.discr K).natAbs.primeFactors
  let M₀ : ℕ := S₀.sup id
  obtain ⟨q₁, hq₁_le, hq₁_p⟩ := Nat.exists_infinite_primes (M₀ + 2)
  obtain ⟨q₂, hq₂_le, hq₂_p⟩ := Nat.exists_infinite_primes (q₁ + 1)
  obtain ⟨q₃, hq₃_le, hq₃_p⟩ := Nat.exists_infinite_primes (q₂ + 1)
  have hS₀_le : ∀ p ∈ S₀, p ≤ M₀ := fun p hp ↦ Finset.le_sup (f := id) hp
  have : Fact q₁.Prime := ⟨hq₁_p⟩
  have : Fact q₂.Prime := ⟨hq₂_p⟩
  have : Fact q₃.Prime := ⟨hq₃_p⟩
  obtain ⟨g₁, hg₁_m, hg₁_irr, hg₁_deg⟩ :=
    TauCeti.exists_monic_irreducible_natDegree_eq (ZMod q₁) n (by omega)
  obtain ⟨g₂, hg₂_m, hg₂_deg, hg₂_sq, hg₂_fac⟩ :=
    TauCeti.exists_monic_squarefree_map_natDegree_normalizedFactors_eq_pair_one_sub_one
      (ZMod q₂) n hn
  obtain ⟨g₃, hg₃_m, hg₃_deg, hg₃_sq, hg₃_cnt, hg₃_odd⟩ :=
    TauCeti.exists_monic_squarefree_count_two_map_natDegree_normalizedFactors_eq_one_and_odd
      (ZMod q₃) n hn
  have hex_inl : ∀ p : S₀,
      ∃ gp : (ZMod p.1)[X], gp.Monic ∧ Irreducible gp ∧ gp.natDegree = n := by
    intro p
    have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    exact TauCeti.exists_monic_irreducible_natDegree_eq (ZMod p.1) n (by omega)
  choose g_inl hg_inl_m hg_inl_irr hg_inl_deg using hex_inl
  let ι := ↥S₀ ⊕ Fin 3
  let m : ι → ℕ := fun i ↦ match i with
    | Sum.inl p => p.1
    | Sum.inr 0 => q₁
    | Sum.inr 1 => q₂
    | Sum.inr 2 => q₃
  have hm_prime : ∀ i, (m i).Prime := by
    intro i
    rcases i with p | k
    · exact Nat.prime_of_mem_primeFactors p.2
    · fin_cases k <;> assumption
  have hm_inj : Function.Injective m := by
    intro i j hij
    rcases i with p₁ | k₁ <;> rcases j with p₂ | k₂
    · exact congrArg Sum.inl (Subtype.ext hij)
    · exfalso
      have hp₁ : p₁.1 ≤ M₀ := hS₀_le p₁.1 p₁.2
      fin_cases k₂ <;> simp only [m] at hij <;> omega
    · exfalso
      have hp₂ : p₂.1 ≤ M₀ := hS₀_le p₂.1 p₂.2
      fin_cases k₁ <;> simp only [m] at hij <;> omega
    · congr 1
      fin_cases k₁ <;> fin_cases k₂ <;> simp only [m] at hij <;> first | rfl | omega
  have hcop : Pairwise fun i j ↦ (m i).Coprime (m j) := by
    intro i j hij
    exact (Nat.coprime_primes (hm_prime i) (hm_prime j)).mpr (fun h ↦ hij (hm_inj h))
  let g : (i : ι) → (ZMod (m i))[X] := fun i ↦ match i with
    | Sum.inl p => g_inl p
    | Sum.inr 0 => g₁
    | Sum.inr 1 => g₂
    | Sum.inr 2 => g₃
  have hg_monic : ∀ i, (g i).Monic := by
    intro i
    rcases i with p | k
    · exact hg_inl_m p
    · fin_cases k <;> assumption
  have hg_deg : ∀ i, (g i).natDegree = n := by
    intro i
    rcases i with p | k
    · exact hg_inl_deg p
    · fin_cases k <;> assumption
  obtain ⟨f₀, hf₀_m, hf₀_deg, hf₀_red⟩ :=
    TauCeti.exists_monic_int_polynomial_map_zmod_eq m hcop n g hg_monic hg_deg
  have hirr_q₁ : Irreducible (f₀.map (Int.castRingHom (ZMod q₁))) := by
    have hred := hf₀_red (Sum.inr 0)
    change f₀.map (Int.castRingHom (ZMod q₁)) = g₁ at hred
    rwa [hred]
  have hirrZ : Irreducible f₀ :=
    hf₀_m.irreducible_of_irreducible_map (Int.castRingHom (ZMod q₁)) f₀ hirr_q₁
  have hirrQ : Irreducible (f₀.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf₀_m.isPrimitive).mp hirrZ
  have hfac_q₂ : f₀.factorDegrees q₂ = {1, f₀.natDegree - 1} := by
    have hred := hf₀_red (Sum.inr 1)
    change f₀.map (Int.castRingHom (ZMod q₂)) = g₂ at hred
    rw [Polynomial.factorDegrees_def, hred, hf₀_deg]
    exact hg₂_fac
  have hsep_q₃ : (f₀.map (Int.castRingHom (ZMod q₃))).Separable := by
    have hred := hf₀_red (Sum.inr 2)
    change f₀.map (Int.castRingHom (ZMod q₃)) = g₃ at hred
    rw [hred]
    exact PerfectField.separable_iff_squarefree.mpr hg₃_sq
  have hdvd_q₃ : ¬ (q₃ : ℤ) ∣ f₀.discr :=
    (hf₀_m.separable_map_zmod_iff_not_dvd_discr q₃).mp hsep_q₃
  have hfac_q₃_cnt : (f₀.factorDegrees q₃).count 2 = 1 := by
    have hred := hf₀_red (Sum.inr 2)
    change f₀.map (Int.castRingHom (ZMod q₃)) = g₃ at hred
    rw [Polynomial.factorDegrees_def, hred]
    exact hg₃_cnt
  have hfac_q₃_odd : ∀ d ∈ f₀.factorDegrees q₃, d ≠ 2 → Odd d := by
    have hred := hf₀_red (Sum.inr 2)
    change f₀.map (Int.castRingHom (ZMod q₃)) = g₃ at hred
    rw [Polynomial.factorDegrees_def, hred]
    exact hg₃_odd
  have : Fact (((f₀.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)).Splits) :=
    ⟨IsAlgClosed.splits _⟩
  have hsurj : Function.Surjective (Polynomial.Gal.galActionHom (f₀.map (Int.castRingHom ℚ)) ℂ) :=
    TauCeti.surjective_galActionHom_of_factorDegrees hf₀_m hirrQ q₂ hfac_q₂ q₃ hdvd_q₃
      hfac_q₃_cnt hfac_q₃_odd
  have hgal : (f₀.map (Int.castRingHom ℚ)).HasFullSymmetricGaloisGroup :=
    (Polynomial.hasFullSymmetricGaloisGroup_iff_separable_and_surjective_galActionHom ℂ).mpr
      ⟨PerfectField.separable_of_irreducible hirrQ, hsurj⟩
  refine ⟨f₀, hf₀_m, hf₀_deg, hirrQ, hgal, fun p hp ↦ ?_⟩
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hred := hf₀_red (Sum.inl ⟨p, hp⟩)
  change f₀.map (Int.castRingHom (ZMod p)) = g_inl ⟨p, hp⟩ at hred
  have hirr_p : Irreducible (f₀.map (Int.castRingHom (ZMod p))) := by
    rw [hred]
    exact hg_inl_irr ⟨p, hp⟩
  exact (hf₀_m.separable_map_zmod_iff_not_dvd_discr p).mp
    (PerfectField.separable_of_irreducible hirr_p)

private lemma ramifiedPrimes_adjoin_rootSet_subset_dvd_discr {E : Type*} [Field E]
    [Algebra ℚ E] {f₀ : ℤ[X]} (hf₀_m : f₀.Monic)
    (hfQ_irr : Irreducible (f₀.map (Int.castRingHom ℚ)))
    (hspl : ((f₀.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)
    {p : ℕ} (hp : p ∈ NumberField.ramifiedPrimes
      ↥(IntermediateField.adjoin ℚ ((f₀.map (Int.castRingHom ℚ)).rootSet E))) :
    p.Prime ∧ (p : ℤ) ∣ f₀.discr := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  let fQ := f₀.map (Int.castRingHom ℚ)
  let S : IntermediateField ℚ E := IntermediateField.adjoin ℚ (fQ.rootSet E)
  have hspl_S : @IsSplittingField ℚ S _ _ S.algebra' fQ :=
    IntermediateField.adjoin_rootSet_isSplittingField hspl
  have hfd_S' : @Module.Finite ℚ S _ _ S.algebra'.toModule :=
    @Polynomial.IsSplittingField.finiteDimensional ℚ S _ _ S.algebra' fQ hspl_S
  have hS_nf : NumberField S := @NumberField.of_module_finite ℚ S _ _ _ S.algebra' hfd_S'
  let S₀ : Subfield E := S.toSubfield
  have : CharZero S₀ := ⟨fun _ _ h ↦ by simpa using congrArg S₀.subtype h⟩
  let eS_ring : S ≃+* S₀ :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hS₀_fd : FiniteDimensional ℚ S₀ := by
    let eS_lin : @LinearEquiv ℚ ℚ _ _ (RingHom.id ℚ) (RingHom.id ℚ) _ _ S S₀ _ _
        S.algebra'.toModule DivisionRing.toRatAlgebra.toModule :=
      { eS_ring.toAddEquiv with
        map_smul' := fun q x ↦ Subtype.ext (by
          change S.val (@HSMul.hSMul ℚ S S (@instHSMul ℚ S S.algebra'.toSMul) q x) =
            S₀.subtype (q • eS_ring x)
          rw [@Algebra.smul_def ℚ S _ _ S.algebra', Rat.smul_def, map_mul, map_mul]
          simp [eS_ring]) }
    exact @LinearEquiv.finiteDimensional ℚ S _ _ S.algebra'.toModule S₀ _ _ eS_lin hfd_S'
  have hS₀_nf : NumberField S₀ := NumberField.of_module_finite ℚ S₀
  have hp₀ : p ∈ NumberField.ramifiedPrimes S₀ := by rwa [← ramifiedPrimes_eq_of_ringEquiv eS_ring]
  let F_sub : fQ.rootSet E → IntermediateField ℚ S₀ := fun r ↦
    ℚ⟮(⟨r.1, subset_adjoin ℚ (fQ.rootSet E) r.2⟩ : S₀)⟯
  let S₀_hom : S₀ →ₐ[ℚ] E := { S₀.subtype with commutes' := fun q ↦ by simp }
  have hsup : (⨆ r : fQ.rootSet E, F_sub r) = ⊤ := by
    apply le_antisymm le_top
    let M : IntermediateField ℚ E := (⨆ r : fQ.rootSet E, F_sub r).map S₀_hom
    have hS_le : S ≤ M := IntermediateField.adjoin_le_iff.mpr fun x hx ↦
      ⟨_, (le_iSup F_sub ⟨x, hx⟩) (mem_adjoin_simple_self ℚ _), rfl⟩
    intro x _
    obtain ⟨y, hy, hyx⟩ := hS_le x.2
    exact (Subtype.ext hyx.symm : x = y) ▸ hy
  have hiSup := NumberField.ramifiedPrimes_iSup (K := S₀) F_sub
  rw [hsup, (IntermediateField.topEquiv (F := ℚ) (E := S₀)).ramifiedPrimes_eq] at hiSup
  have hp' : p ∈ ⋃ r : fQ.rootSet E, NumberField.ramifiedPrimes (F_sub r) := by
    rw [← hiSup]; exact hp₀
  obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hp'
  have : NumberField (F_sub r) := NumberField.of_intermediateField (F_sub r)
  have hp_prime : p.Prime := NumberField.prime_of_mem_ramifiedPrimes hr
  have hp_dvd : (p : ℤ) ∣ NumberField.discr (F_sub r) :=
    (NumberField.mem_ramifiedPrimes_iff_dvd_discr hp_prime).mp hr
  let r₀ : S₀ := ⟨r.1, subset_adjoin ℚ (fQ.rootSet E) r.2⟩
  let x₁ : F_sub r := AdjoinSimple.gen ℚ r₀
  have hx₁_aevQ : aeval x₁ fQ = 0 := by
    rw [Polynomial.aeval_def]
    apply (S₀.subtype.comp (F_sub r).val.toRingHom).injective
    rw [map_zero, Polynomial.hom_eval₂]
    have hcomp : (S₀.subtype.comp (F_sub r).val.toRingHom).comp (algebraMap ℚ (F_sub r)) =
        algebraMap ℚ E := by ext q; simp
    rw [hcomp]
    exact (mem_rootSet.mp r.2).2
  have hx₁_aevZ : aeval x₁ f₀ = 0 := by
    rw [Polynomial.aeval_def]
    have h1 := hx₁_aevQ
    dsimp only [fQ] at h1
    rw [Polynomial.aeval_def, Polynomial.eval₂_map] at h1
    have heq : (algebraMap ℚ (F_sub r)).comp (Int.castRingHom ℚ) = algebraMap ℤ (F_sub r) := by
      ext n; simp
    rwa [heq] at h1
  have hx₁_int : IsIntegral ℤ x₁ := ⟨f₀, hf₀_m, hx₁_aevZ⟩
  let θ_int : 𝓞 (F_sub r) := ⟨x₁, hx₁_int⟩
  have hθ_adj : Algebra.adjoin ℚ ({(θ_int : F_sub r)} : Set (F_sub r)) = ⊤ := by
    rw [← IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun z _ ↦ IsAlgebraic.of_finite ℚ z), eq_top_iff]
    intro y _
    have hy : (y : S₀) ∈ ℚ⟮r₀⟯ := y.2
    have hle : ℚ⟮r₀⟯ ≤ IntermediateField.map (F_sub r).val ℚ⟮x₁⟯ :=
      adjoin_simple_le_iff.mpr ⟨x₁, mem_adjoin_simple_self ℚ x₁, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hle hy
    exact (F_sub r).val.injective hzy ▸ hz
  let θ : TauCeti.NumberField.IntegralPrimitiveElement (F_sub r) := ⟨θ_int, hθ_adj⟩
  have hfQ_monic : fQ.Monic := hf₀_m.map _
  have hmin_Q : minpoly ℚ (θ.1 : F_sub r) = fQ :=
    (minpoly.eq_of_irreducible_of_monic hfQ_irr hx₁_aevQ hfQ_monic).symm
  have hmin_Z : minpoly ℤ θ.1 = f₀ := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    have hcoe := _root_.NumberField.RingOfIntegers.minpoly_rat_coe θ.1
    change minpoly ℚ (θ.1 : F_sub r) = (minpoly ℤ θ.1).map (Int.castRingHom ℚ) at hcoe
    rw [← hcoe, hmin_Q]
  have hdvd_f₀ : NumberField.discr (F_sub r) ∣ f₀.discr := by
    refine ⟨(θ.index : ℤ) ^ 2, ?_⟩
    rw [← hmin_Z, θ.discr_minpoly_eq_index_sq_mul_discr, mul_comm]
  exact ⟨hp_prime, dvd_trans hp_dvd hdvd_f₀⟩

/-- For any number field `K` and integer `n ≥ 2`, there exists a monic irreducible polynomial
`f : K[X]` of degree `n` with full symmetric Galois group `Sₙ`. -/
theorem exists_irred_hasFullSymmetricGaloisGroup_numberField
    (K : Type*) [Field K] [NumberField K] {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : K[X], f.Monic ∧ Irreducible f ∧ f.natDegree = n ∧
      f.HasFullSymmetricGaloisGroup ∧ Nonempty (f.Gal ≃* Equiv.Perm (Fin n)) := by
  classical
  obtain ⟨f₀, hf₀_m, hf₀_deg, hfQ_irr, hfQ_gal, hf₀_discr⟩ :=
    exists_monic_int_fullSym_coprime_discr K hn
  let fQ : ℚ[X] := f₀.map (Int.castRingHom ℚ)
  have hfQ_m : fQ.Monic := hf₀_m.map _
  have hfQ_deg : fQ.natDegree = n := by rw [hf₀_m.natDegree_map, hf₀_deg]
  let E := AlgebraicClosure K
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : IsScalarTower ℚ K E := IsScalarTower.of_algebraMap_eq fun q ↦ by simp [map_ratCast]
  have hspl_Q : (fQ.map (algebraMap ℚ E)).Splits := IsAlgClosed.splits _
  let S : IntermediateField ℚ E := IntermediateField.adjoin ℚ (fQ.rootSet E)
  let K_range : IntermediateField ℚ E := (IsScalarTower.toAlgHom ℚ K E).fieldRange
  have hspl_S : @IsSplittingField ℚ S _ _ S.algebra' fQ :=
    IntermediateField.adjoin_rootSet_isSplittingField hspl_Q
  have hS_normal : @Normal ℚ S _ _ S.algebra' :=
    @Normal.of_isSplittingField ℚ _ S _ S.algebra' fQ hspl_S
  have hS_fd' : @Module.Finite ℚ S _ _ S.algebra'.toModule :=
    @Polynomial.IsSplittingField.finiteDimensional ℚ S _ _ S.algebra' fQ hspl_S
  have hS_sep : @Algebra.IsSeparable ℚ S _ _ S.algebra' :=
    @Algebra.IsAlgebraic.isSeparable_of_perfectField ℚ S _ _ S.algebra' _ _
  have hS_gal : @IsGalois ℚ _ S _ S.algebra' :=
    @IsGalois.mk ℚ _ S _ S.algebra' hS_sep hS_normal
  have hS_nf : NumberField S := @NumberField.of_module_finite ℚ S _ _ _ S.algebra' hS_fd'
  let eK : K ≃ₐ[ℚ] K_range := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom ℚ K E)
  have hKr_fd' : @Module.Finite ℚ K_range _ _ K_range.algebra'.toModule :=
    @LinearEquiv.finiteDimensional ℚ K _ _ _ K_range _ K_range.algebra'.toModule
      eK.toLinearEquiv inferInstance
  have hKr_nf : NumberField K_range :=
    @NumberField.of_module_finite ℚ K_range _ _ _ K_range.algebra' hKr_fd'
  have hSK_fd' : @Module.Finite ℚ ↥(S ⊔ K_range) _ _ (S ⊔ K_range).algebra'.toModule :=
    @IntermediateField.finiteDimensional_sup ℚ E _ _ _ S K_range hS_fd' hKr_fd'
  have hSK_nf : NumberField ↥(S ⊔ K_range) :=
    @NumberField.of_module_finite ℚ ↥(S ⊔ K_range) _ _ _ (S ⊔ K_range).algebra' hSK_fd'
  let L : Subfield E := (S ⊔ K_range).toSubfield
  have : CharZero L := ⟨fun _ _ h ↦ by simpa using congrArg L.subtype h⟩
  let L_hom : L →ₐ[ℚ] E := { L.subtype with commutes' := fun q ↦ by simp }
  let eL_alg : ↥(S ⊔ K_range) ≃ₐ[ℚ] L :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun q ↦ Subtype.ext (by simp) }
  have hL_fd : FiniteDimensional ℚ L := eL_alg.toLinearEquiv.finiteDimensional
  have hL_nf : NumberField L := NumberField.of_module_finite ℚ L
  let S' : IntermediateField ℚ L := S.comap L_hom
  let K' : IntermediateField ℚ L := K_range.comap L_hom
  let eS' : S ≃+* S' :=
    { toFun := fun x ↦ ⟨⟨x.1, (le_sup_left : S ≤ S ⊔ K_range) x.2⟩, x.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let eK' : K_range ≃+* K' :=
    { toFun := fun x ↦ ⟨⟨x.1, (le_sup_right : K_range ≤ S ⊔ K_range) x.2⟩, x.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hS'_gal : IsGalois ℚ S' := by
    let eS'_alg : @AlgEquiv ℚ S S' _ _ _ S.algebra' S'.algebra' :=
      { eS' with commutes' := fun _ ↦ rfl }
    exact @IsGalois.of_algEquiv ℚ S _ _ S' _ S'.algebra' S.algebra' hS_gal eS'_alg
  have : NumberField S' := NumberField.of_intermediateField S'
  have : NumberField K' := NumberField.of_intermediateField K'
  have hcop_discr : IsCoprime (NumberField.discr S') (NumberField.discr K') := by
    rw [Int.isCoprime_iff_nat_coprime, Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨p, hp, hdvd_g⟩ := Nat.exists_prime_and_dvd hne1
    have hdvd_S' : p ∣ (NumberField.discr S').natAbs := dvd_trans hdvd_g (Nat.gcd_dvd_left _ _)
    have hdvd_K' : p ∣ (NumberField.discr K').natAbs := dvd_trans hdvd_g (Nat.gcd_dvd_right _ _)
    have hp_S : (p : ℤ) ∣ NumberField.discr S := by
      rw [discr_eq_of_ringEquiv eS']
      exact Int.natCast_dvd.mpr hdvd_S'
    have hp_K : (p : ℤ) ∣ NumberField.discr K := by
      rw [discr_eq_of_ringEquiv eK.toRingEquiv, discr_eq_of_ringEquiv eK']
      exact Int.natCast_dvd.mpr hdvd_K'
    have hp_ram : p ∈ NumberField.ramifiedPrimes S :=
      (NumberField.mem_ramifiedPrimes_iff_dvd_discr hp).mpr hp_S
    have hp_f0 : (p : ℤ) ∣ f₀.discr :=
      (ramifiedPrimes_adjoin_rootSet_subset_dvd_discr hf₀_m hfQ_irr hspl_Q hp_ram).2
    have hp_mem : p ∈ (NumberField.discr K).natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr
        ⟨hp, Int.natCast_dvd.mp hp_K, Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)⟩
    exact hf₀_discr p hp_mem hp_f0
  have hLD' : S'.LinearDisjoint K' :=
    @NumberField.linearDisjoint_of_isGalois_isCoprime_discr L _ hL_nf S' K' hS'_gal hcop_discr
  have hS'_map : S'.map L_hom = S := by
    ext x; simp only [IntermediateField.mem_map]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy,
      fun hx ↦ ⟨⟨x, (le_sup_left : S ≤ S ⊔ K_range) hx⟩, hx, rfl⟩⟩
  have hK'_map : K'.map L_hom = K_range := by
    ext x; simp only [IntermediateField.mem_map]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy,
      fun hx ↦ ⟨⟨x, (le_sup_right : K_range ≤ S ⊔ K_range) hx⟩, hx, rfl⟩⟩
  have hLD : S.LinearDisjoint K_range := by
    have hmap := hLD'.map L_hom
    rwa [hS'_map, hK'_map] at hmap
  let fK : K[X] := fQ.map (algebraMap ℚ K)
  have hfK_m : fK.Monic := hfQ_m.map _
  have hfK_deg : fK.natDegree = n := by rw [hfQ_m.natDegree_map, hfQ_deg]
  have hfK_sep : fK.Separable := (PerfectField.separable_of_irreducible hfQ_irr).map
  have hpos_Q : 0 < Fintype.card (fQ.rootSet E) := by
    rw [Polynomial.card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible hfQ_irr) hspl_Q,
      hfQ_deg]
    omega
  obtain ⟨⟨α, hα_root⟩⟩ := Fintype.card_pos_iff.mp hpos_Q
  have hα_aevQ : aeval α fQ = 0 := (mem_rootSet.mp hα_root).2
  have hα_aevK : aeval α fK = 0 := by dsimp only [fK]; rwa [aeval_map_algebraMap]
  have hLD_α : ℚ⟮α⟯.LinearDisjoint K_range :=
    hLD.of_le_left (adjoin_simple_le_iff.mpr (subset_adjoin ℚ (fQ.rootSet E) hα_root))
  have hα_intQ : IsIntegral ℚ α := ⟨fQ, hfQ_m, hα_aevQ⟩
  have hfin_αQ : Module.finrank ℚ ℚ⟮α⟯ = n := by
    rw [adjoin.finrank hα_intQ, ← minpoly.eq_of_irreducible_of_monic hfQ_irr hα_aevQ hfQ_m,
      hfQ_deg]
  have hadj_eq : IntermediateField.adjoin K (ℚ⟮α⟯ : Set E) = K⟮α⟯ := le_antisymm
    (IntermediateField.adjoin_le_iff.mpr (show (ℚ⟮α⟯ : Set E) ⊆ K⟮α⟯ from
      (adjoin_simple_le_iff.mpr (mem_adjoin_simple_self K α) : ℚ⟮α⟯ ≤ K⟮α⟯.restrictScalars ℚ)))
    (adjoin_simple_le_iff.mpr (IntermediateField.subset_adjoin K _ (mem_adjoin_simple_self ℚ α)))
  have hKα_res : (K⟮α⟯ : IntermediateField K E).restrictScalars ℚ = K_range ⊔ ℚ⟮α⟯ :=
    hadj_eq ▸ adjoin_rat_restrictScalars_eq_sup ℚ⟮α⟯
  have : FiniteDimensional ℚ ℚ⟮α⟯ := adjoin.finiteDimensional hα_intQ
  have : Algebra.IsAlgebraic ℚ ↥ℚ⟮α⟯ := Algebra.IsAlgebraic.of_finite ℚ ↥ℚ⟮α⟯
  have hfin_Kα : Module.finrank K K⟮α⟯ = n := by
    have hrel1 : IntermediateField.relfinrank K_range (ℚ⟮α⟯ ⊔ K_range) = n := by
      rw [IntermediateField.relfinrank_sup_right_eq_finrank_of_linearDisjoint ℚ⟮α⟯ K_range hLD_α,
        hfin_αQ]
    have hA : K_range.toSubfield = (⊥ : IntermediateField K E).toSubfield := by
      ext x
      change x ∈ K_range ↔ x ∈ (⊥ : IntermediateField K E)
      simp [K_range, IntermediateField.mem_bot]
    have hB : (ℚ⟮α⟯ ⊔ K_range).toSubfield = (K⟮α⟯ : IntermediateField K E).toSubfield := by
      rw [sup_comm, ← hKα_res, IntermediateField.restrictScalars_toSubfield]
    have hrel2 := IntermediateField.relfinrank_eq_relfinrank_of_toSubfield_eq hA hB
    rw [IntermediateField.relfinrank_bot_left] at hrel2
    exact hrel2.symm.trans hrel1
  have hα_intK : IsIntegral K α := ⟨fK, hfK_m, hα_aevK⟩
  have hmin_K : minpoly K α = fK := by
    refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hα_intK) hfK_m
      (minpoly.dvd K α hα_aevK) ?_).symm
    rw [← adjoin.finrank hα_intK, hfin_Kα, hfK_deg]
  have hfK_irr : Irreducible fK := by
    rw [← hmin_K]
    exact minpoly.irreducible hα_intK
  have hspl_K : (fK.map (algebraMap K E)).Splits := by
    dsimp only [fK]
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hroots_eq : fK.rootSet E = fQ.rootSet E := by
    dsimp only [fK]
    exact Polynomial.rootSet_map E K fQ
  let Kf : IntermediateField K E := IntermediateField.adjoin K (fK.rootSet E)
  have : IsSplittingField K Kf fK := IntermediateField.adjoin_rootSet_isSplittingField hspl_K
  let e_Kf : Kf ≃ₐ[K] fK.SplittingField := IsSplittingField.algEquiv Kf fK
  have hKf_eq_adj : Kf = IntermediateField.adjoin K (S : Set E) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff, hroots_eq]
      intro r hr
      exact IntermediateField.subset_adjoin K (S : Set E) (subset_adjoin ℚ (fQ.rootSet E) hr)
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      have hS_le : S ≤ Kf.restrictScalars ℚ := by
        rw [IntermediateField.adjoin_le_iff, ← hroots_eq]
        exact IntermediateField.subset_adjoin K (fK.rootSet E)
      exact hS_le hx
  let C_Kr : IntermediateField K_range E := IntermediateField.adjoin K_range (S : Set E)
  have hKf_mem : ∀ x : E, x ∈ Kf ↔ x ∈ C_Kr := by
    intro x
    change x ∈ Kf.restrictScalars ℚ ↔ x ∈ C_Kr.restrictScalars ℚ
    have h1 : Kf.restrictScalars ℚ = K_range ⊔ S := by
      rw [hKf_eq_adj]
      exact adjoin_rat_restrictScalars_eq_sup S
    have h2 : C_Kr.restrictScalars ℚ = K_range ⊔ S := by
      dsimp only [C_Kr]
      rw [← IntermediateField.extendScalars_sup_left_eq_adjoin K_range S,
        IntermediateField.extendScalars_restrictScalars]
    rw [h1, h2]
  let e_gal_Kr : Gal(Kf/K) ≃* Gal(C_Kr/K_range) :=
    { toFun := fun σ ↦
        { toFun := fun x ↦ ⟨(σ ⟨x.1, (hKf_mem x.1).mpr x.2⟩ : E),
            (hKf_mem _).mp (σ ⟨x.1, (hKf_mem x.1).mpr x.2⟩).2⟩
          invFun := fun x ↦ ⟨(σ.symm ⟨x.1, (hKf_mem x.1).mpr x.2⟩ : E),
            (hKf_mem _).mp (σ.symm ⟨x.1, (hKf_mem x.1).mpr x.2⟩).2⟩
          left_inv := fun x ↦ Subtype.ext (by
            dsimp only
            exact congrArg Subtype.val (σ.symm_apply_apply ⟨x.1, (hKf_mem x.1).mpr x.2⟩))
          right_inv := fun x ↦ Subtype.ext (by
            dsimp only
            exact congrArg Subtype.val (σ.apply_symm_apply ⟨x.1, (hKf_mem x.1).mpr x.2⟩))
          map_mul' := fun x y ↦ Subtype.ext (by
            change (σ (⟨x.1, (hKf_mem x.1).mpr x.2⟩ * ⟨y.1, (hKf_mem y.1).mpr y.2⟩) : E) =
              (σ ⟨x.1, (hKf_mem x.1).mpr x.2⟩ : E) * (σ ⟨y.1, (hKf_mem y.1).mpr y.2⟩ : E)
            rw [map_mul]; rfl)
          map_add' := fun x y ↦ Subtype.ext (by
            change (σ (⟨x.1, (hKf_mem x.1).mpr x.2⟩ + ⟨y.1, (hKf_mem y.1).mpr y.2⟩) : E) =
              (σ ⟨x.1, (hKf_mem x.1).mpr x.2⟩ : E) + (σ ⟨y.1, (hKf_mem y.1).mpr y.2⟩ : E)
            rw [map_add]; rfl)
          commutes' := fun ⟨c, hc⟩ ↦ by
            obtain ⟨k, rfl⟩ := hc
            apply Subtype.ext
            change (σ (algebraMap K Kf k) : E) = (algebraMap K Kf k : E)
            exact congrArg Subtype.val (σ.commutes k) }
      invFun := fun τ ↦
        { toFun := fun x ↦ ⟨(τ ⟨x.1, (hKf_mem x.1).mp x.2⟩ : E),
            (hKf_mem _).mpr (τ ⟨x.1, (hKf_mem x.1).mp x.2⟩).2⟩
          invFun := fun x ↦ ⟨(τ.symm ⟨x.1, (hKf_mem x.1).mp x.2⟩ : E),
            (hKf_mem _).mpr (τ.symm ⟨x.1, (hKf_mem x.1).mp x.2⟩).2⟩
          left_inv := fun x ↦ Subtype.ext (by
            dsimp only
            exact congrArg Subtype.val (τ.symm_apply_apply ⟨x.1, (hKf_mem x.1).mp x.2⟩))
          right_inv := fun x ↦ Subtype.ext (by
            dsimp only
            exact congrArg Subtype.val (τ.apply_symm_apply ⟨x.1, (hKf_mem x.1).mp x.2⟩))
          map_mul' := fun x y ↦ Subtype.ext (by
            change (τ (⟨x.1, (hKf_mem x.1).mp x.2⟩ * ⟨y.1, (hKf_mem y.1).mp y.2⟩) : E) =
              (τ ⟨x.1, (hKf_mem x.1).mp x.2⟩ : E) * (τ ⟨y.1, (hKf_mem y.1).mp y.2⟩ : E)
            rw [map_mul]; rfl)
          map_add' := fun x y ↦ Subtype.ext (by
            change (τ (⟨x.1, (hKf_mem x.1).mp x.2⟩ + ⟨y.1, (hKf_mem y.1).mp y.2⟩) : E) =
              (τ ⟨x.1, (hKf_mem x.1).mp x.2⟩ : E) + (τ ⟨y.1, (hKf_mem y.1).mp y.2⟩ : E)
            rw [map_add]; rfl)
          commutes' := fun k ↦ by
            apply Subtype.ext
            change (τ (algebraMap K_range C_Kr ⟨algebraMap K E k, ⟨k, rfl⟩⟩) : E) =
              (algebraMap K_range C_Kr ⟨algebraMap K E k, ⟨k, rfl⟩⟩ : E)
            exact congrArg Subtype.val (τ.commutes ⟨algebraMap K E k, ⟨k, rfl⟩⟩) }
      left_inv := fun σ ↦ AlgEquiv.ext fun x ↦ Subtype.ext rfl
      right_inv := fun τ ↦ AlgEquiv.ext fun x ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ AlgEquiv.ext fun x ↦ Subtype.ext rfl }
  have hS_inf_bot : S ⊓ K_range = ⊥ := hLD.inf_eq_bot
  let e_comp : Gal(C_Kr/K_range) ≃* Gal(S/ℚ) :=
    IntermediateField.compositumGalRestrictMulEquiv S K_range hS_inf_bot
  let e_S : S ≃ₐ[ℚ] fQ.SplittingField := @IsSplittingField.algEquiv ℚ S _ _ S.algebra' fQ hspl_S
  let e_base : fK.Gal ≃* fQ.Gal :=
    e_Kf.symm.autCongr.trans (e_gal_Kr.trans (e_comp.trans e_S.autCongr))
  obtain ⟨φ⟩ := hfQ_gal.nonempty_mulEquiv
  let e_total : fK.Gal ≃* Equiv.Perm (Fin n) :=
    (e_base.trans φ).trans (Equiv.permCongrHom (finCongr hfQ_deg))
  have hfK_full : fK.HasFullSymmetricGaloisGroup := by
    rw [Polynomial.hasFullSymmetricGaloisGroup_iff_natCard_gal_eq_factorial_natDegree hfK_sep,
      Nat.card_congr e_total.toEquiv, Nat.card_perm, Nat.card_fin, hfK_deg]
  exact ⟨fK, hfK_m, hfK_irr, hfK_deg, hfK_full, ⟨e_total⟩⟩

/-- For every algebraic number field `K` and integer `n ≥ 3`, there exists an irreducible
polynomial `f : K[X]` of degree `n` for which every root cluster is a singleton
(`polyClusterSize K f = 1`). -/
theorem exists_irred_polyClusterSize_eq_one (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ f : K[X], Irreducible f ∧ f.natDegree = n ∧ polyClusterSize K f = 1 := by
  obtain ⟨f, hf_m, hf_irr, hf_deg, _, hgal⟩ :=
    exists_irred_hasFullSymmetricGaloisGroup_numberField K (by omega : 2 ≤ n)
  have hsep : f.Separable := PerfectField.separable_of_irreducible hf_irr
  have hspl : (f.map (algebraMap K f.SplittingField)).Splits := SplittingField.splits f
  have hpos : 0 < Fintype.card (f.rootSet f.SplittingField) := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep hspl]
    exact hf_irr.natDegree_pos
  obtain ⟨⟨α, hα⟩⟩ := Fintype.card_pos_iff.mp hpos
  let s : Set f.SplittingField := {α}
  have hs_sub : s ⊆ f.rootSet f.SplittingField := Set.singleton_subset_iff.mpr hα
  have hs_card : s.ncard = 1 := Set.ncard_singleton α
  have hthm := theorem3_adjoin_k_roots hf_irr hf_deg hgal hs_sub hs_card
    (Or.inr (by omega : 1 + 2 ≤ n))
  let γ : IntermediateField.adjoin K s := AdjoinSimple.gen K α
  have hγ_top : K⟮γ⟯ = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    have hle : IntermediateField.adjoin K s ≤
        IntermediateField.map (IntermediateField.adjoin K s).val K⟮γ⟯ :=
      IntermediateField.adjoin_le_iff.mpr fun z hz ↦ by
        rcases Set.mem_singleton_iff.mp hz with rfl
        exact ⟨γ, mem_adjoin_simple_self K γ, rfl⟩
    obtain ⟨w, hw, hwy⟩ := hle y.2
    exact (IntermediateField.adjoin K s).val.injective hwy ▸ hw
  obtain ⟨_, hpcs_γ⟩ := hthm.2.2 hγ_top
  have hα_aev : aeval α f = 0 := (mem_rootSet.mp hα).2
  have hmin_α : minpoly K α = f := (minpoly.eq_of_irreducible_of_monic hf_irr hα_aev hf_m).symm
  have hmin_γ : minpoly K γ = f := by rw [minpoly_gen, hmin_α]
  rw [hmin_γ, Nat.factorial_one] at hpcs_γ
  exact ⟨f, hf_irr, hf_deg, hpcs_γ⟩

end PropositionTwo

section TheoremTwo

/-- For any algebraic number field `K` and integers `n ≥ 3`, `d ≥ 1`, there exists an irreducible
polynomial `f : K[X]` of degree `n * d` with `polyClusterSize K f = d`. -/
theorem exists_irred_polyClusterSize_eq_of_ge_three (K : Type*) [Field K] [NumberField K]
    {n d : ℕ} (hn : 3 ≤ n) (hd : 1 ≤ d) :
    ∃ f : K[X], Irreducible f ∧ f.natDegree = n * d ∧ polyClusterSize K f = d := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · obtain ⟨f, hf, hdeg, hpcs⟩ := exists_irred_polyClusterSize_eq_one K hn
    exact ⟨f, hf, by simpa using hdeg, hpcs⟩
  · obtain ⟨f₀, hf₀, hdeg₀, hpcs₀⟩ := exists_irred_polyClusterSize_eq_one K hn
    let Ω := AlgebraicClosure K
    let Kf : IntermediateField K Ω := IntermediateField.adjoin K (f₀.rootSet Ω)
    have : IsSplittingField K Kf f₀ :=
      IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
    have : FiniteDimensional K Kf := Polynomial.IsSplittingField.finiteDimensional Kf f₀
    obtain ⟨L, _, hL_fin, _, hL_disj⟩ := exists_isGalois_linearDisjoint K Ω Kf hd2
    have hKf_disj : Kf.LinearDisjoint L := IntermediateField.linearDisjoint_comm.mp hL_disj
    obtain ⟨g, hg_irr, hg_deg, hg_pcs⟩ := exists_irreducible_cluster_magnification hf₀ hKf_disj
    rw [hdeg₀, hL_fin] at hg_deg
    rw [hpcs₀, hL_fin, one_mul] at hg_pcs
    exact ⟨g, hg_irr, hg_deg, hg_pcs⟩

/-- For every positive even integer `d`, there exists an irreducible polynomial `f : ℚ[X]` of
degree `2 * d` with `polyClusterSize ℚ f = d`. -/
theorem exists_irred_rat_polyClusterSize_eq_of_even {d : ℕ} (hd_pos : 1 ≤ d) (hd_even : Even d) :
    ∃ f : ℚ[X], Irreducible f ∧ f.natDegree = 2 * d ∧ polyClusterSize ℚ f = d := by
  obtain ⟨k, rfl⟩ := hd_even
  have hk1 : 1 ≤ k := by omega
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · exact ⟨quarticD4Poly 4, irreducible_quarticD4Poly (le_refl 4), natDegree_quarticD4Poly 4,
      polyClusterSize_quarticD4Poly (le_refl 4)⟩
  · let f₀ : ℚ[X] := quarticD4Poly 4
    have hf₀ : Irreducible f₀ := irreducible_quarticD4Poly (le_refl 4)
    have hdeg₀ : f₀.natDegree = 4 := natDegree_quarticD4Poly 4
    have hpcs₀ : polyClusterSize ℚ f₀ = 2 := polyClusterSize_quarticD4Poly (le_refl 4)
    let Ω := AlgebraicClosure ℚ
    let Kf : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ (f₀.rootSet Ω)
    have : IsSplittingField ℚ Kf f₀ :=
      IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
    have : FiniteDimensional ℚ Kf := Polynomial.IsSplittingField.finiteDimensional Kf f₀
    obtain ⟨L, _, hL_fin, _, hL_disj⟩ := exists_isGalois_linearDisjoint ℚ Ω Kf hk2
    have hKf_disj : Kf.LinearDisjoint L := IntermediateField.linearDisjoint_comm.mp hL_disj
    obtain ⟨g, hg_irr, hg_deg, hg_pcs⟩ := exists_irreducible_cluster_magnification hf₀ hKf_disj
    rw [hdeg₀, hL_fin] at hg_deg
    rw [hpcs₀, hL_fin] at hg_pcs
    exact ⟨g, hg_irr, by omega, by omega⟩

/-- Existence of irreducible polynomials with prescribed root cluster size: over any algebraic
number field `K` (`3 ≤ n`, `1 ≤ d`) with degree `n * d` and cluster size `d`, and over `ℚ` (`1 ≤ d`,
`Even d`) with degree `2 * d` and cluster size `d`. -/
theorem theorem2_application (K : Type*) [Field K] [NumberField K] :
    (∀ {n d : ℕ}, 3 ≤ n → 1 ≤ d →
      ∃ f : K[X], Irreducible f ∧ f.natDegree = n * d ∧ polyClusterSize K f = d) ∧
    (∀ {d : ℕ}, 1 ≤ d → Even d →
      ∃ f : ℚ[X], Irreducible f ∧ f.natDegree = 2 * d ∧ polyClusterSize ℚ f = d) :=
  ⟨fun hn hd ↦ exists_irred_polyClusterSize_eq_of_ge_three K hn hd,
    fun hd_pos hd_even ↦ exists_irred_rat_polyClusterSize_eq_of_even hd_pos hd_even⟩

end TheoremTwo

end

end Papers.arxiv_2310_13880
