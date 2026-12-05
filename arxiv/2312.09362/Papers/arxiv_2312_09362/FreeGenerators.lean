module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehsan Shahoseini, Abbas Maarefparvar, "The
   $S$-relative P\'olya groups and $S$-Ostrowski quotients of number fields", arXiv:2312.09362v1,
   https://arxiv.org/abs/2312.09362. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09362.Defs
public import Papers.arxiv_2312_09362.SCarriers
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.RingTheory.DedekindDomain.SInteger.Spectrum
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.RamificationInertia.Ramification
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.DedekindDomain.SInteger.Factorization

/-!
# Free Generators for $(I(K)_S)^G$, $I(K)_S^G / I(F)_S$, and $S$-Ostrowski Quotients

This module formalizes Theorem 2.5, the cokernel isomorphism for $I(F)_S \to (I(K)_S)^G$ used in
Theorem 2.11 and Remark 2.12 (`S-BRZ`), and Remarks 1.6 and 2.8 of Ehsan Shahoseini and Abbas
Maarefparvar, *"The $S$-relative Pólya groups and $S$-Ostrowski quotients of number fields"*
(`arXiv:2312.09362v1`).

## Main declarations

* `Papers.«arxiv-2312.09362».extendedHom_unitOfPrime_eq_pow_relOstrowskiIdeal`,
  `Papers.«arxiv-2312.09362».sFractionalExtendedHom_prime_eq_pow`: prime decomposition
  $\mathfrak{p}\mathcal{O}_K = (\Pi_{\mathfrak{p}^{f_{\mathfrak{p}}}}(K/F))^{e_{\mathfrak{p}}}$
  and its $S$-integer counterpart.
* `Papers.«arxiv-2312.09362».sFractionalFixedBasisEquiv`,
  `Papers.«arxiv-2312.09362».fixedSubgroup_sFractionalIdealsAbove_eq_closure`,
  `Papers.«arxiv-2312.09362».linearIndependent_sRelOstrowskiIdeal`: Theorem 2.5, showing that
  $\{\Pi_{\mathfrak{p}^{f_{\mathfrak{p}}}}(K/F) : \mathfrak{p} \in \mathbb{P}_F \setminus S\}$
  is a free $\mathbb{Z}$-basis of $(I(K)_S)^G$.
* `Papers.«arxiv-2312.09362».cokerSFractionalExtendedHomEquiv`,
  `Papers.«arxiv-2312.09362».ramifiedOutsideQuotientArchimedeanEquiv`: identification of
  $(I(K)_S)^G / I(F)_S$ with $\bigoplus_{\mathfrak{p} \in R_{K/F} \setminus S}
  \mathbb{Z}/e_{\mathfrak{p}}\mathbb{Z}$.
* `Papers.«arxiv-2312.09362».capitulationMap_range_le_relPolyaGroup`,
  `Papers.«arxiv-2312.09362».sCapitulationHom_range_le_sRelPolyaGroup`,
  `Papers.«arxiv-2312.09362».sOstrowskiQuotientEquivCokerPrime`: Remarks 1.6 and 2.8, showing
  $\epsilon_{K/F,S}(\mathrm{Cl}(F)_S) \le \mathrm{Po}(K/F)_S$ and
  $\mathrm{Ost}(K/F)_S \simeq \mathrm{Coker}(\epsilon'_{K/F,S})$.

## Source correspondence

* `main.tex` (`arXiv:2312.09362v1`):
  - Remark 1.6 (`main.tex:206`)
  - Theorem 2.5 `\label{theorem, free generators for I(K)SG}` (`main.tex:344-374`)
  - Remark 2.8 (`main.tex:401-419`)
  - Cokernel of $I(F)_S \to (I(K)_S)^G$ for Theorem 2.11 and Remark 2.12 (`main.tex:464-487`)
-/

public section

namespace Papers.arxiv_2312_09362

open DirectSum IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  TauCeti.GlobalNumberFields
open scoped Papers.arxiv_2312_09362 nonZeroDivisors Pointwise

/-! ### Section 1: Prime Decomposition and Ostrowski Ideals in Galois Extensions -/

section PrimeDecomposition

variable (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

private theorem under_eq_of_relNorm_eq_pow (p : HeightOneSpectrum (𝓞 F))
    (P : HeightOneSpectrum (𝓞 K)) {f : ℕ}
    (h : Ideal.relNorm (𝓞 F) P.asIdeal = p.asIdeal ^ f) :
    P.under (𝓞 F) = p := by
  have hle : p.asIdeal ^ f ≤ (P.under (𝓞 F)).asIdeal := by
    rw [← h, HeightOneSpectrum.under_asIdeal]
    exact Ideal.relNorm_le_comap (𝓞 F) P.asIdeal
  have hle' : p.asIdeal ≤ (P.under (𝓞 F)).asIdeal := fun x hx ↦
    (P.under (𝓞 F)).isPrime.mem_of_pow_mem f (hle (Ideal.pow_mem_pow hx f))
  exact HeightOneSpectrum.ext (p.isMaximal.eq_of_le (P.under (𝓞 F)).isPrime.ne_top hle').symm

private theorem count_extendedHom_sIntegers {R L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L] (T : Set (HeightOneSpectrum R))
    (Q : HeightOneSpectrum (T.integer L)) (I : FractionalIdeal R⁰ L) :
    FractionalIdeal.count L Q (FractionalIdeal.extendedHom L (T.integer L) I) =
      FractionalIdeal.count L (IsDedekindDomain.integerPrimeUnder L T Q) I := by
  rcases eq_or_ne I 0 with rfl | hI
  · simp only [map_zero, FractionalIdeal.count_zero]
  obtain ⟨a, J, ha0, haJ⟩ := FractionalIdeal.exists_eq_spanSingleton_mul I
  have hP := IsDedekindDomain.integerPrimeUnder_notMem L T Q
  have hQ : Q = IsDedekindDomain.integerPrimeOverOfNotMem L T hP :=
    (IsDedekindDomain.integerPrimeOverOfNotMem_integerPrimeUnder L T Q).symm
  have hmap : ∀ x : L,
      IsFractionRing.map (FaithfulSMul.algebraMap_injective R (T.integer L)) x = x := by
    intro x
    obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    have hf := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective
      (algebraMap R (T.integer L)) (FaithfulSMul.algebraMap_injective R (T.integer L))
    change IsLocalization.map L (algebraMap R (T.integer L)) hf
        (algebraMap R L u / algebraMap R L v) =
      algebraMap R L u / algebraMap R L v
    rw [map_div₀, IsLocalization.map_eq hf u, IsLocalization.map_eq hf v]
    rfl
  have ha_ne : FractionalIdeal.spanSingleton R⁰ ((algebraMap R L) a)⁻¹ ≠ 0 := by
    rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff, inv_eq_zero]
    exact (map_ne_zero_iff (algebraMap R L) (IsFractionRing.injective R L)).mpr ha0
  have hJ_ne : (J : FractionalIdeal R⁰ L) ≠ 0 := by
    intro hJ0
    rw [hJ0, mul_zero] at haJ
    exact hI haJ
  have ha_ne' :
      FractionalIdeal.extendedHom L (T.integer L)
        (FractionalIdeal.spanSingleton R⁰ ((algebraMap R L) a)⁻¹) ≠ 0 := by
    rwa [ne_eq, FractionalIdeal.extendedHom_eq_zero_iff]
  have hJ_ne' : FractionalIdeal.extendedHom L (T.integer L) (J : FractionalIdeal R⁰ L) ≠ 0 := by
    rwa [ne_eq, FractionalIdeal.extendedHom_eq_zero_iff]
  conv_lhs =>
    rw [haJ, map_mul, FractionalIdeal.count_mul L Q ha_ne' hJ_ne',
      FractionalIdeal.extendedHom_spanSingleton, hmap, FractionalIdeal.extendedHom_coeIdeal_eq_map,
      hQ, IsDedekindDomain.integer_count_spanSingleton L T hP,
      IsDedekindDomain.integer_count_coeIdeal_map L T hP]
  conv_rhs =>
    rw [haJ, FractionalIdeal.count_mul L (IsDedekindDomain.integerPrimeUnder L T Q) ha_ne hJ_ne]

variable [IsGalois F K]

private theorem relNorm_eq_pow_inertiaDegIn (p : HeightOneSpectrum (𝓞 F))
    (P : HeightOneSpectrum (𝓞 K)) (hunder : P.under (𝓞 F) = p) :
    Ideal.relNorm (𝓞 F) P.asIdeal = p.asIdeal ^ p.asIdeal.inertiaDegIn (𝓞 K) := by
  have hP : P.asIdeal.LiesOver p.asIdeal :=
    (HeightOneSpectrum.under_eq_iff_liesOver).mp hunder
  obtain ⟨s, hs⟩ := Ideal.exists_relNorm_eq_pow_of_isPrime P.asIdeal p.asIdeal
  suffices s = p.asIdeal.inertiaDegIn (𝓞 K) by rwa [this] at hs
  have h0 : ∀ Q ∈ (p.asIdeal.primesOver (𝓞 K)).toFinset,
      Ideal.relNorm (𝓞 F) Q ^ Q.ramificationIdx (𝓞 F) =
        p.asIdeal ^ (p.asIdeal.ramificationIdxIn (𝓞 K) * s) := by
    intro Q hQ
    rw [Set.mem_toFinset] at hQ
    have hQprime : Q.IsPrime := hQ.1
    have hQover : Q.LiesOver p.asIdeal := hQ.2
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal Q (K ≃ₐ[F] K)]
    obtain ⟨σ, rfl⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p.asIdeal P.asIdeal Q (K ≃ₐ[F] K)
    rw [Ideal.relNorm_smul, hs, ← pow_mul, mul_comm]
  have h := (congr_arg (Ideal.relNorm (𝓞 F) ·) <|
    Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 K) p.ne_bot).symm.trans <|
    Ideal.relNorm_algebraMap (𝓞 K) p.asIdeal
  simp +contextual only [map_prod, map_pow, h0, Finset.prod_const, ← pow_mul] at h
  rw [← IsGaloisGroup.card_eq_finrank' (K ≃ₐ[F] K) (𝓞 F) (𝓞 K),
    ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p.asIdeal (𝓞 K) (K ≃ₐ[F] K),
    mul_comm, ← Set.ncard_eq_toFinset_card'] at h
  have hexp := (pow_inj_of_not_isUnit (Ideal.isUnit_iff.not.mpr p.isMaximal.ne_top)
    p.ne_bot (m := _) (n := _)).mp h
  exact Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero (Ideal.ramificationIdxIn_ne_zero (K ≃ₐ[F] K)))
    (Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_ne_zero (IsDedekindDomain.primesOver_ncard_ne_zero p.asIdeal (𝓞 K))) hexp)

private theorem count_map_prime_ringOfIntegers (p : HeightOneSpectrum (𝓞 F))
    (P : HeightOneSpectrum (𝓞 K)) [Decidable (P.under (𝓞 F) = p)] :
    FractionalIdeal.count K P
        ((p.asIdeal.map (algebraMap (𝓞 F) (𝓞 K)) : Ideal (𝓞 K)) :
          FractionalIdeal (𝓞 K)⁰ K) =
      if P.under (𝓞 F) = p then (p.asIdeal.ramificationIdxIn (𝓞 K) : ℤ) else 0 := by
  classical
  have hm_ne : p.asIdeal.map (algebraMap (𝓞 F) (𝓞 K)) ≠ 0 :=
    Ideal.map_ne_bot_of_ne_bot p.ne_bot
  have hpow : P.asIdeal ^ ((Associates.mk P.asIdeal).count
      (Associates.mk (p.asIdeal.map (algebraMap (𝓞 F) (𝓞 K)))).factors) =
      P.asIdeal ^ Multiset.count P.asIdeal
        (UniqueFactorizationMonoid.normalizedFactors (p.asIdeal.map (algebraMap (𝓞 F) (𝓞 K)))) :=
    P.maxPowDividing_eq_pow_multiset_count hm_ne
  have hcnt_eq : (Associates.mk P.asIdeal).count
      (Associates.mk (p.asIdeal.map (algebraMap (𝓞 F) (𝓞 K)))).factors =
      Multiset.count P.asIdeal
        (UniqueFactorizationMonoid.normalizedFactors (p.asIdeal.map (algebraMap (𝓞 F) (𝓞 K)))) :=
    (pow_inj_of_not_isUnit (Ideal.isUnit_iff.not.mpr P.isMaximal.ne_top)
      P.ne_bot (m := _) (n := _)).mp hpow
  rw [FractionalIdeal.count_coeIdeal K P hm_ne, hcnt_eq]
  split_ifs with hunder
  · have hPover : P.asIdeal.LiesOver p.asIdeal :=
      (HeightOneSpectrum.under_eq_iff_liesOver).mp hunder
    rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
        p.asIdeal P.asIdeal hm_ne,
      ← Ideal.ramificationIdxIn_eq_ramificationIdx (A := 𝓞 F) (B := 𝓞 K)
        (G := K ≃ₐ[F] K) p.asIdeal P.asIdeal]
  · rw [Nat.cast_eq_zero, Multiset.count_eq_zero]
    intro hmem
    have hdvd : P.asIdeal ∣ p.asIdeal.map (algebraMap (𝓞 F) (𝓞 K)) :=
      UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem
    have hlies : P.asIdeal.LiesOver p.asIdeal :=
      (Ideal.liesOver_iff_dvd_map P.isPrime.ne_top).mpr hdvd
    exact hunder ((HeightOneSpectrum.under_eq_iff_liesOver).mpr hlies)

/-- If $f \ne f_{\mathfrak{p}}(K/F)$, then $\Pi_{\mathfrak{p}^f}(K/F) = 1$. -/
theorem relOstrowskiIdeal_eq_one_of_ne_inertiaDegIn (p : HeightOneSpectrum (𝓞 F)) {f : ℕ}
    (hf : f ≠ p.asIdeal.inertiaDegIn (𝓞 K)) :
    relOstrowskiIdeal F K p f = 1 := by
  rcases Nat.eq_zero_or_pos f with rfl | _
  · exact relOstrowskiIdeal_zero F K p
  apply FractionalIdeal.units_ext_count
  intro P
  rw [count_relOstrowskiIdeal, Units.val_one, FractionalIdeal.count_one]
  split_ifs with h
  · exfalso
    have hunder : P.under (𝓞 F) = p := under_eq_of_relNorm_eq_pow F K p P h
    have hnorm : Ideal.relNorm (𝓞 F) P.asIdeal = p.asIdeal ^ p.asIdeal.inertiaDegIn (𝓞 K) :=
      relNorm_eq_pow_inertiaDegIn F K p P hunder
    rw [h] at hnorm
    exact hf ((pow_inj_of_not_isUnit (Ideal.isUnit_iff.not.mpr p.isMaximal.ne_top)
      p.ne_bot (m := _) (n := _)).mp hnorm)
  · rfl

/-- If $f \ne f_{\mathfrak{p}}(K/F)$, then the $S$-relative Ostrowski ideal
$\Pi_{\mathfrak{p}^f}(K/F)$ in $I(K)_S$ is trivial. -/
theorem sRelOstrowskiIdeal_eq_one_of_ne_inertiaDegIn (S : Finset (Place F))
    (p : HeightOneSpectrum (𝓞 F)) {f : ℕ} (hf : f ≠ p.asIdeal.inertiaDegIn (𝓞 K)) :
    sRelOstrowskiIdeal F K S p f = 1 := by
  rw [sRelOstrowskiIdeal_def, relOstrowskiIdeal_eq_one_of_ne_inertiaDegIn F K p hf, map_one]

/-- Valuation of $\Pi_{\mathfrak{p}^{f_{\mathfrak{p}}(K/F)}}(K/F)$ at a prime $\mathfrak{P}$ of
$\mathcal{O}_K$: $1$ if $\mathfrak{P} \mid \mathfrak{p}$, and $0$ otherwise. -/
theorem count_relOstrowskiIdeal_inertiaDegIn (p : HeightOneSpectrum (𝓞 F))
    (P : HeightOneSpectrum (𝓞 K)) [Decidable (P.under (𝓞 F) = p)] :
    FractionalIdeal.count K P
        (relOstrowskiIdeal F K p (p.asIdeal.inertiaDegIn (𝓞 K)) :
          FractionalIdeal (𝓞 K)⁰ K) =
      if P.under (𝓞 F) = p then 1 else 0 := by
  classical
  rw [count_relOstrowskiIdeal]
  split_ifs with hnorm hunder hunder
  · rfl
  · exact absurd (under_eq_of_relNorm_eq_pow F K p P hnorm) hunder
  · exact absurd (relNorm_eq_pow_inertiaDegIn F K p P hunder) hnorm
  · rfl

/-- Prime decomposition in a finite Galois extension:
$\mathfrak{p}\mathcal{O}_K =
  (\Pi_{\mathfrak{p}^{f_{\mathfrak{p}}(K/F)}}(K/F))^{e_{\mathfrak{p}}(K/F)}$. -/
theorem extendedHom_unitOfPrime_eq_pow_relOstrowskiIdeal (p : HeightOneSpectrum (𝓞 F)) :
    Units.map (FractionalIdeal.extendedHom K (𝓞 K) :
        FractionalIdeal (𝓞 F)⁰ F →+* FractionalIdeal (𝓞 K)⁰ K).toMonoidHom
      (p.unitOfPrime F) =
      relOstrowskiIdeal F K p (p.asIdeal.inertiaDegIn (𝓞 K)) ^
        p.asIdeal.ramificationIdxIn (𝓞 K) := by
  classical
  apply FractionalIdeal.units_ext_count
  intro P
  have hlhs : ((Units.map (FractionalIdeal.extendedHom K (𝓞 K) :
      FractionalIdeal (𝓞 F)⁰ F →+* FractionalIdeal (𝓞 K)⁰ K).toMonoidHom
      (p.unitOfPrime F) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      ((p.asIdeal.map (algebraMap (𝓞 F) (𝓞 K)) : Ideal (𝓞 K)) :
        FractionalIdeal (𝓞 K)⁰ K) := by
    change FractionalIdeal.extendedHom K (𝓞 K) (p.unitOfPrime F : FractionalIdeal (𝓞 F)⁰ F) = _
    rw [coe_unitOfPrime, FractionalIdeal.extendedHom_coeIdeal_eq_map]
  have hrhs : ((relOstrowskiIdeal F K p (p.asIdeal.inertiaDegIn (𝓞 K)) ^
      p.asIdeal.ramificationIdxIn (𝓞 K) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) =
      (relOstrowskiIdeal F K p (p.asIdeal.inertiaDegIn (𝓞 K)) :
        FractionalIdeal (𝓞 K)⁰ K) ^ p.asIdeal.ramificationIdxIn (𝓞 K) := by
    simp
  rw [hlhs, hrhs, FractionalIdeal.count_pow, count_relOstrowskiIdeal_inertiaDegIn,
    count_map_prime_ringOfIntegers]
  by_cases hunder : P.under (𝓞 F) = p <;> simp [hunder]

/-- $S$-integer prime decomposition in a finite Galois extension: for $\mathfrak{p} \notin S$,
the extension of $\mathfrak{p}\mathcal{O}_{F,S}$ to $I(K)_S$ equals
$(\Pi_{\mathfrak{p}^{f_{\mathfrak{p}}(K/F)}}(K/F))^{e_{\mathfrak{p}}(K/F)}$. -/
theorem sFractionalExtendedHom_prime_eq_pow (S : Finset (Place F))
    (p : HeightOneSpectrum (𝓞 F)) (hp : Sum.inl p ∉ S) :
    sFractionalExtendedHom F K S
      ((IsDedekindDomain.integerPrimeOverOfNotMem F
        (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F)))
        ((mem_finitePlaces_iff F).not.mpr hp)).unitOfPrime F) =
      sRelOstrowskiIdeal F K S p (p.asIdeal.inertiaDegIn (𝓞 K)) ^
        p.asIdeal.ramificationIdxIn (𝓞 K) := by
  classical
  apply FractionalIdeal.units_ext_count
  intro Q
  have hpS : p ∉ (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))) :=
    (mem_finitePlaces_iff F).not.mpr hp
  let q := IsDedekindDomain.integerPrimeOverOfNotMem F
    (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))) hpS
  have hcomp : (algebraMap ↥(sIntegers F S) ↥(sIntegersAbove F K S)).comp
      (algebraMap (𝓞 F) ↥(sIntegers F S)) =
      (algebraMap (𝓞 K) ↥(sIntegersAbove F K S)).comp (algebraMap (𝓞 F) (𝓞 K)) := by
    ext x
    simp only [RingHom.comp_apply, algebraMap_sIntegersAbove_apply]
    change algebraMap F K (algebraMap (𝓞 F) F x) =
      algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) x)
    rw [← IsScalarTower.algebraMap_apply (𝓞 F) F K x,
      ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K x]
  have hlhs : ((sFractionalExtendedHom F K S (q.unitOfPrime F) :
      sFractionalIdealsAbove F K S) : FractionalIdeal (sIntegersAbove F K S)⁰ K) =
      FractionalIdeal.extendedHom K ↥(sIntegersAbove F K S)
        ((p.asIdeal.map (algebraMap (𝓞 F) (𝓞 K)) : Ideal (𝓞 K)) :
          FractionalIdeal (𝓞 K)⁰ K) := by
    rw [sFractionalExtendedHom_def]
    change FractionalIdeal.extendedHom K ↥(sIntegersAbove F K S)
        (q.unitOfPrime F : FractionalIdeal (sIntegers F S)⁰ F) =
      FractionalIdeal.extendedHom K ↥(sIntegersAbove F K S)
        ((p.asIdeal.map (algebraMap (𝓞 F) (𝓞 K)) : Ideal (𝓞 K)) :
          FractionalIdeal (𝓞 K)⁰ K)
    rw [coe_unitOfPrime, FractionalIdeal.extendedHom_coeIdeal_eq_map,
      FractionalIdeal.extendedHom_coeIdeal_eq_map,
      IsDedekindDomain.integerPrimeOverOfNotMem_asIdeal, Ideal.map_map, Ideal.map_map, hcomp]
  have hrhs : ((sRelOstrowskiIdeal F K S p (p.asIdeal.inertiaDegIn (𝓞 K)) ^
      p.asIdeal.ramificationIdxIn (𝓞 K) : sFractionalIdealsAbove F K S) :
      FractionalIdeal (sIntegersAbove F K S)⁰ K) =
      FractionalIdeal.extendedHom K ↥(sIntegersAbove F K S)
        (relOstrowskiIdeal F K p (p.asIdeal.inertiaDegIn (𝓞 K)) :
          FractionalIdeal (𝓞 K)⁰ K) ^ p.asIdeal.ramificationIdxIn (𝓞 K) := by
    simp [sRelOstrowskiIdeal_def]
  rw [hlhs, hrhs, FractionalIdeal.count_pow, count_extendedHom_sIntegers,
    count_extendedHom_sIntegers, count_relOstrowskiIdeal_inertiaDegIn,
    count_map_prime_ringOfIntegers]
  split_ifs <;> ring

/-- Valuation of the $S$-relative Ostrowski ideal $\Pi_{\mathfrak{p}^{f_{\mathfrak{p}}(K/F)}}(K/F)$
at a height-one prime $\mathfrak{Q}$ of $\mathcal{O}_{K,S}$. -/
theorem count_sRelOstrowskiIdeal_inertiaDegIn (S : Finset (Place F))
    (p : HeightOneSpectrum (𝓞 F)) (Q : HeightOneSpectrum (sIntegersAbove F K S))
    [Decidable ((IsDedekindDomain.integerPrimeUnder K
      (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
        (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F)))) Q).under (𝓞 F) = p)] :
    FractionalIdeal.count K Q
        (sRelOstrowskiIdeal F K S p (p.asIdeal.inertiaDegIn (𝓞 K)) :
          FractionalIdeal (sIntegersAbove F K S)⁰ K) =
      if (IsDedekindDomain.integerPrimeUnder K _ Q).under (𝓞 F) = p then 1 else 0 := by
  classical
  rw [sRelOstrowskiIdeal_def]
  change FractionalIdeal.count K Q
      (FractionalIdeal.extendedHom K ↥(sIntegersAbove F K S)
        (relOstrowskiIdeal F K p (p.asIdeal.inertiaDegIn (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) = _
  rw [count_extendedHom_sIntegers, count_relOstrowskiIdeal_inertiaDegIn]

/-- For a $G$-invariant $S$-fractional ideal $I \in (I(K)_S)^G$, its valuation at any two primes
$\mathfrak{Q}_1, \mathfrak{Q}_2$ of $\mathcal{O}_{K,S}$ lying over the same prime
$\mathfrak{p}$ of $\mathcal{O}_F$ is the same. -/
theorem count_smul_sFractionalIdealsAbove_eq (S : Finset (Place F))
    {I : sFractionalIdealsAbove F K S}
    (hI : I ∈ fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S))
    {Q₁ Q₂ : HeightOneSpectrum (sIntegersAbove F K S)}
    (hQ : (IsDedekindDomain.integerPrimeUnder K _ Q₁).under (𝓞 F) =
      (IsDedekindDomain.integerPrimeUnder K _ Q₂).under (𝓞 F)) :
    FractionalIdeal.count K Q₁ (I : FractionalIdeal (sIntegersAbove F K S)⁰ K) =
      FractionalIdeal.count K Q₂ (I : FractionalIdeal (sIntegersAbove F K S)⁰ K) := by
  let T : Set (HeightOneSpectrum (𝓞 K)) :=
    HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K) (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F)))
  let P₁ := IsDedekindDomain.integerPrimeUnder K T Q₁
  let P₂ := IsDedekindDomain.integerPrimeUnder K T Q₂
  let p := P₁.under (𝓞 F)
  have hP₁ : P₁.asIdeal.LiesOver p.asIdeal := (HeightOneSpectrum.under_eq_iff_liesOver).mp rfl
  have hP₂ : P₂.asIdeal.LiesOver p.asIdeal := (HeightOneSpectrum.under_eq_iff_liesOver).mp hQ.symm
  obtain ⟨σ, hσ_ideal⟩ :=
    Ideal.exists_smul_eq_of_isGaloisGroup p.asIdeal P₁.asIdeal P₂.asIdeal (K ≃ₐ[F] K)
  let e : ↥(sIntegersAbove F K S) ≃+* ↥(sIntegersAbove F K S) := sIntegersAut F K S σ
  let eqQ : HeightOneSpectrum (sIntegersAbove F K S) ≃
      HeightOneSpectrum (sIntegersAbove F K S) := HeightOneSpectrum.equivOfRingEquiv e
  let Q' : HeightOneSpectrum (sIntegersAbove F K S) := eqQ Q₁
  have hQ'_eq : Q' = Q₂ := by
    rw [← IsDedekindDomain.integerPrimeOverOfNotMem_integerPrimeUnder K T Q',
      ← IsDedekindDomain.integerPrimeOverOfNotMem_integerPrimeUnder K T Q₂]
    congr 1
    apply HeightOneSpectrum.ext
    ext x
    rw [IsDedekindDomain.integerPrimeUnder_asIdeal, Ideal.mem_comap]
    change algebraMap (𝓞 K) ↥(sIntegersAbove F K S) x ∈
      (HeightOneSpectrum.equivOfRingEquiv e Q₁).asIdeal ↔ _
    rw [HeightOneSpectrum.asIdeal_equivOfRingEquiv,
      Ideal.mem_map_iff_of_surjective _ e.surjective]
    have hmap : ∀ y : 𝓞 K,
        e (algebraMap (𝓞 K) ↥(sIntegersAbove F K S) y) =
          algebraMap (𝓞 K) ↥(sIntegersAbove F K S) (NumberField.RingOfIntegers.mapAlgEquiv σ y) :=
      fun y ↦ Subtype.ext (coe_sIntegersAut_apply F K S σ _)
    let eSigma : 𝓞 K ≃+* 𝓞 K := (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv
    have hσ_eq : σ • P₁.asIdeal = Ideal.map (eSigma : 𝓞 K →+* 𝓞 K) P₁.asIdeal := rfl
    constructor
    · rintro ⟨z, hz, hzx⟩
      have hz' : z = algebraMap (𝓞 K) ↥(sIntegersAbove F K S)
          (NumberField.RingOfIntegers.mapAlgEquiv σ⁻¹ x) := by
        apply e.injective
        rw [hzx, hmap]
        congr 1
        exact ((NumberField.RingOfIntegers.mapAlgEquiv σ).apply_symm_apply x).symm
      rw [hz', ← Ideal.mem_comap, ← IsDedekindDomain.integerPrimeUnder_asIdeal] at hz
      change NumberField.RingOfIntegers.mapAlgEquiv σ⁻¹ x ∈ P₁.asIdeal at hz
      rw [← hσ_ideal, hσ_eq, Ideal.mem_map_iff_of_surjective (eSigma : 𝓞 K →+* 𝓞 K)
        eSigma.surjective]
      refine ⟨NumberField.RingOfIntegers.mapAlgEquiv σ⁻¹ x, hz, ?_⟩
      exact (NumberField.RingOfIntegers.mapAlgEquiv σ).apply_symm_apply x
    · intro hx
      rw [← hσ_ideal, hσ_eq, Ideal.mem_map_iff_of_surjective (eSigma : 𝓞 K →+* 𝓞 K)
        eSigma.surjective] at hx
      rcases hx with ⟨y, hy, rfl⟩
      refine ⟨algebraMap (𝓞 K) ↥(sIntegersAbove F K S) y, ?_, hmap y⟩
      rwa [← Ideal.mem_comap, ← IsDedekindDomain.integerPrimeUnder_asIdeal]
  have hcount : ∀ J : sFractionalIdealsAbove F K S,
      FractionalIdeal.count K Q' ((σ • J : sFractionalIdealsAbove F K S) :
        FractionalIdeal (sIntegersAbove F K S)⁰ K) =
      FractionalIdeal.count K Q₁ (J : FractionalIdeal (sIntegersAbove F K S)⁰ K) := by
    intro J
    let φ : sFractionalIdealsAbove F K S ≃* sFractionalIdealsAbove F K S :=
      Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K K e).toMulEquiv
    have hJ : J = ∏ᶠ w : HeightOneSpectrum (sIntegersAbove F K S),
        w.unitOfPrime K ^ FractionalIdeal.count K w
          (J : FractionalIdeal (sIntegersAbove F K S)⁰ K) :=
      FractionalIdeal.finprod_unitOfPrime_zpow_count J
    have hφJ : φ J = ∏ᶠ w : HeightOneSpectrum (sIntegersAbove F K S),
        (eqQ w).unitOfPrime K ^
          FractionalIdeal.count K w (J : FractionalIdeal (sIntegersAbove F K S)⁰ K) := by
      conv_lhs => rw [hJ]
      rw [MulEquiv.map_finprod]
      refine finprod_congr fun w ↦ ?_
      rw [map_zpow]
      congr 1
      ext1
      change FractionalIdeal.ringEquivOfRingEquiv K K e
          (w.unitOfPrime K : FractionalIdeal (sIntegersAbove F K S)⁰ K) =
        ((eqQ w).unitOfPrime K : FractionalIdeal (sIntegersAbove F K S)⁰ K)
      rw [coe_unitOfPrime, coe_unitOfPrime, FractionalIdeal.ringEquivOfRingEquiv_coeIdeal]
      congr 1
      exact (HeightOneSpectrum.asIdeal_equivOfRingEquiv e w).symm
    have hφJ' : φ J = ∏ᶠ w' : HeightOneSpectrum (sIntegersAbove F K S),
        w'.unitOfPrime K ^ FractionalIdeal.count K (eqQ.symm w')
          (J : FractionalIdeal (sIntegersAbove F K S)⁰ K) := by
      rw [hφJ]
      have h1 : (∏ᶠ w : HeightOneSpectrum (sIntegersAbove F K S),
          (eqQ w).unitOfPrime K ^ FractionalIdeal.count K w
            (J : FractionalIdeal (sIntegersAbove F K S)⁰ K)) =
          ∏ᶠ w : HeightOneSpectrum (sIntegersAbove F K S),
            (eqQ w).unitOfPrime K ^ FractionalIdeal.count K (eqQ.symm (eqQ w))
              (J : FractionalIdeal (sIntegersAbove F K S)⁰ K) :=
        finprod_congr fun w ↦ by rw [Equiv.symm_apply_apply]
      exact h1.trans (finprod_comp_equiv eqQ
        (f := fun w' : HeightOneSpectrum (sIntegersAbove F K S) ↦
          w'.unitOfPrime K ^ FractionalIdeal.count K (eqQ.symm w')
            (J : FractionalIdeal (sIntegersAbove F K S)⁰ K)))
    have hsm : ((σ • J : sFractionalIdealsAbove F K S) :
        FractionalIdeal (sIntegersAbove F K S)⁰ K) =
        (φ J : FractionalIdeal (sIntegersAbove F K S)⁰ K) := by
      rw [coe_smul_sFractionalIdealsAbove]
      rfl
    rw [hsm, hφJ']
    have hfin : (Function.mulSupport fun w' : HeightOneSpectrum (sIntegersAbove F K S) ↦
        w'.unitOfPrime K ^ FractionalIdeal.count K (eqQ.symm w')
          (J : FractionalIdeal (sIntegersAbove F K S)⁰ K)).Finite := by
      have hcnt_fin : {w' : HeightOneSpectrum (sIntegersAbove F K S) |
          FractionalIdeal.count K (eqQ.symm w')
            (J : FractionalIdeal (sIntegersAbove F K S)⁰ K) ≠ 0}.Finite := by
        have hJ_fin : {w : HeightOneSpectrum (sIntegersAbove F K S) |
            FractionalIdeal.count K w (J : FractionalIdeal (sIntegersAbove F K S)⁰ K) ≠
              0}.Finite := by
          simpa [Filter.eventually_cofinite] using
            FractionalIdeal.finite_factors (J : FractionalIdeal (sIntegersAbove F K S)⁰ K)
        exact hJ_fin.preimage eqQ.symm.injective.injOn
      refine hcnt_fin.subset fun w' hw' ↦ ?_
      rw [Function.mem_mulSupport] at hw'
      intro h0
      apply hw'
      rw [h0, zpow_zero]
    rw [← Units.coeHom_apply, map_finprod _ hfin]
    have h_eq : (fun w' : HeightOneSpectrum (sIntegersAbove F K S) ↦
        Units.coeHom (FractionalIdeal (sIntegersAbove F K S)⁰ K)
          (w'.unitOfPrime K ^ FractionalIdeal.count K (eqQ.symm w')
            (J : FractionalIdeal (sIntegersAbove F K S)⁰ K))) =
        fun w' : HeightOneSpectrum (sIntegersAbove F K S) ↦
          (w'.asIdeal : FractionalIdeal (sIntegersAbove F K S)⁰ K) ^
            FractionalIdeal.count K (eqQ.symm w')
              (J : FractionalIdeal (sIntegersAbove F K S)⁰ K) := by
      ext1 w'
      simp [coe_unitOfPrime]
    rw [h_eq, FractionalIdeal.count_finprod]
    · simp only [Q', Equiv.symm_apply_apply]
    · have hcof : ∀ᶠ w : HeightOneSpectrum (sIntegersAbove F K S) in Filter.cofinite,
          FractionalIdeal.count K w (J : FractionalIdeal (sIntegersAbove F K S)⁰ K) = 0 :=
        FractionalIdeal.finite_factors _
      exact eqQ.symm.injective.tendsto_cofinite.eventually hcof
  have hfix : σ • I = I := (mem_fixedSubgroup_iff).mp hI σ
  calc FractionalIdeal.count K Q₁ (I : FractionalIdeal (sIntegersAbove F K S)⁰ K)
      = FractionalIdeal.count K Q' ((σ • I : sFractionalIdealsAbove F K S) :
          FractionalIdeal (sIntegersAbove F K S)⁰ K) := (hcount I).symm
    _ = FractionalIdeal.count K Q₂ (I : FractionalIdeal (sIntegersAbove F K S)⁰ K) := by
          rw [hQ'_eq, hfix]

end PrimeDecomposition

/-! ### Section 2: Theorem 2.5 — Free Generators for $(I(K)_S)^G$ -/

section FreeGenerators

variable (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

private noncomputable def primeAboveS (S : Finset (Place F))
    (p : {p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S}) :
    HeightOneSpectrum (sIntegersAbove F K S) :=
  let T : Set (HeightOneSpectrum (𝓞 K)) :=
    HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K) (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F)))
  let P := Classical.choose (HeightOneSpectrum.under_surjective (R := 𝓞 F) (B := 𝓞 K) p.1)
  have hPT : P ∉ T := by
    rw [HeightOneSpectrum.mem_primesAbove_iff,
      Classical.choose_spec (HeightOneSpectrum.under_surjective (R := 𝓞 F) (B := 𝓞 K) p.1)]
    simpa using p.2
  IsDedekindDomain.integerPrimeOverOfNotMem K T hPT

omit [NumberField F] [IsGalois F K] in
private theorem under_integerPrimeUnder_primeAboveS (S : Finset (Place F))
    (p : {p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S}) :
    (IsDedekindDomain.integerPrimeUnder K _ (primeAboveS F K S p)).under (𝓞 F) = p.1 := by
  dsimp only [primeAboveS]
  rw [IsDedekindDomain.integerPrimeUnder_integerPrimeOverOfNotMem]
  exact Classical.choose_spec (HeightOneSpectrum.under_surjective (R := 𝓞 F) (B := 𝓞 K) p.1)

private noncomputable def sRelOstrowskiFixed (S : Finset (Place F))
    (p : {p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S}) :
    ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S)) :=
  ⟨sRelOstrowskiIdeal F K S p.1 (p.1.asIdeal.inertiaDegIn (𝓞 K)),
    (mem_fixedSubgroup_iff).mpr fun σ ↦ smul_sRelOstrowskiIdeal F K S σ p.1 _⟩

private noncomputable def sFractionalFixedToFinsupp (S : Finset (Place F)) :
    Additive ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S)) →+
      ({p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S} →₀ ℤ) where
  toFun x :=
    let I := Additive.toMul x
    let T_Q : Set (HeightOneSpectrum (sIntegersAbove F K S)) :=
      {Q | FractionalIdeal.count K Q (I.1 : FractionalIdeal (sIntegersAbove F K S)⁰ K) ≠ 0}
    have hT_Q : T_Q.Finite := by
      simpa [T_Q, Filter.eventually_cofinite] using
        FractionalIdeal.finite_factors (I.1 : FractionalIdeal (sIntegersAbove F K S)⁰ K)
    let T_p : Set {p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S} :=
      Subtype.val ⁻¹'
        ((fun Q : HeightOneSpectrum (sIntegersAbove F K S) ↦
          (IsDedekindDomain.integerPrimeUnder K _ Q).under (𝓞 F)) '' T_Q)
    have hT_p : T_p.Finite := (hT_Q.image _).preimage Subtype.coe_injective.injOn
    Finsupp.onFinset hT_p.toFinset
      (fun p ↦ FractionalIdeal.count K (primeAboveS F K S p)
        (I.1 : FractionalIdeal (sIntegersAbove F K S)⁰ K))
      (fun p hp ↦ by
        rw [Set.Finite.mem_toFinset]
        refine ⟨primeAboveS F K S p, hp, under_integerPrimeUnder_primeAboveS F K S p⟩)
  map_zero' := by
    ext p
    simp only [Finsupp.onFinset_apply, Finsupp.coe_zero, Pi.zero_apply]
    change FractionalIdeal.count K (primeAboveS F K S p)
      ((1 : sFractionalIdealsAbove F K S) : FractionalIdeal (sIntegersAbove F K S)⁰ K) = 0
    rw [Units.val_one, FractionalIdeal.count_one]
  map_add' x y := by
    ext p
    simp only [Finsupp.onFinset_apply, Finsupp.add_apply]
    have hx : ((Additive.toMul x).1 : FractionalIdeal (sIntegersAbove F K S)⁰ K) ≠ 0 :=
      Units.ne_zero _
    have hy : ((Additive.toMul y).1 : FractionalIdeal (sIntegersAbove F K S)⁰ K) ≠ 0 :=
      Units.ne_zero _
    change FractionalIdeal.count K (primeAboveS F K S p)
        (((Additive.toMul x).1 : FractionalIdeal (sIntegersAbove F K S)⁰ K) *
          ((Additive.toMul y).1 : FractionalIdeal (sIntegersAbove F K S)⁰ K)) = _
    exact FractionalIdeal.count_mul K (primeAboveS F K S p) hx hy

private noncomputable def finsuppToSFractionalFixed (S : Finset (Place F)) :
    ({p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S} →₀ ℤ) →+
      Additive ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S)) :=
  Finsupp.liftAddHom fun p : {p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S} ↦
    { toFun := fun n : ℤ ↦ n • Additive.ofMul (sRelOstrowskiFixed F K S p)
      map_zero' := zero_zsmul _
      map_add' := fun m n ↦ add_zsmul (Additive.ofMul (sRelOstrowskiFixed F K S p)) m n }

omit [IsGalois F K] in
private theorem finsuppToSFractionalFixed_single (S : Finset (Place F))
    (p : {p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S}) (n : ℤ) :
    finsuppToSFractionalFixed F K S (Finsupp.single p n) =
      n • Additive.ofMul (sRelOstrowskiFixed F K S p) :=
  Finsupp.liftAddHom_apply_single _ p n

omit [IsGalois F K] in
private theorem finsuppToSFractionalFixed_eq_prod (S : Finset (Place F))
    (f : {p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S} →₀ ℤ) :
    Additive.toMul (finsuppToSFractionalFixed F K S f) =
      f.prod fun p n ↦ sRelOstrowskiFixed F K S p ^ n := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add g h hg hh =>
    rw [map_add, toMul_add, hg, hh, Finsupp.prod_add_index' (fun _ ↦ zpow_zero _)
      (fun _ _ _ ↦ zpow_add _ _ _)]
  | single p n =>
    rw [finsuppToSFractionalFixed_single, toMul_zsmul, toMul_ofMul,
      Finsupp.prod_single_index (zpow_zero _)]

/-- Additive isomorphism between $\bigoplus_{\mathfrak{p} \in \mathbb{P}_F \setminus S} \mathbb{Z}$
and $\mathrm{Additive}((I(K)_S)^G)$ sending the $\mathfrak{p}$-th standard basis vector to
$\Pi_{\mathfrak{p}^{f_{\mathfrak{p}}(K/F)}}(K/F)$ (Theorem 2.5). -/
noncomputable def sFractionalFixedBasisAddEquiv (S : Finset (Place F)) :
    ({p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S} →₀ ℤ) ≃+
      Additive ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S)) :=
  { toFun := finsuppToSFractionalFixed F K S
    invFun := sFractionalFixedToFinsupp F K S
    left_inv := fun f ↦ by
      classical
      have hid : (sFractionalFixedToFinsupp F K S).comp (finsuppToSFractionalFixed F K S) =
          AddMonoidHom.id _ := by
        apply Finsupp.addHom_ext'
        intro p
        ext q
        simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, AddMonoidHom.id_apply,
          finsuppToSFractionalFixed_single, one_zsmul, sFractionalFixedToFinsupp,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.onFinset_apply, toMul_ofMul,
          sRelOstrowskiFixed, count_sRelOstrowskiIdeal_inertiaDegIn,
          under_integerPrimeUnder_primeAboveS]
        by_cases hpq : q = p
        · subst hpq
          simp
        · have hpq' : q.1 ≠ p.1 := fun h ↦ hpq (Subtype.ext h)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq', Finsupp.single_eq_of_ne hpq]
      exact DFunLike.congr_fun hid f
    right_inv := fun x ↦ by
      classical
      let I : ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S)) :=
        Additive.toMul x
      change finsuppToSFractionalFixed F K S (sFractionalFixedToFinsupp F K S (Additive.ofMul I)) =
        Additive.ofMul I
      rw [← Additive.toMul.injective.eq_iff, toMul_ofMul, finsuppToSFractionalFixed_eq_prod]
      ext1
      apply FractionalIdeal.units_ext_count
      intro Q
      let T : Set (HeightOneSpectrum (𝓞 K)) :=
        HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
          (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F)))
      let p₀ := (IsDedekindDomain.integerPrimeUnder K T Q).under (𝓞 F)
      have hp₀ : Sum.inl p₀ ∉ S := by
        have h1 := IsDedekindDomain.integerPrimeUnder_notMem K T Q
        rw [HeightOneSpectrum.mem_primesAbove_iff] at h1
        exact fun h ↦ h1 ((mem_finitePlaces_iff F).mpr h)
      let p : {q : HeightOneSpectrum (𝓞 F) // Sum.inl q ∉ S} := ⟨p₀, hp₀⟩
      let f := sFractionalFixedToFinsupp F K S (Additive.ofMul I)
      have hf_apply : ∀ q, f q = FractionalIdeal.count K (primeAboveS F K S q)
          (I.1 : FractionalIdeal (sIntegersAbove F K S)⁰ K) := fun q ↦ by
        simp [f, sFractionalFixedToFinsupp, Finsupp.onFinset_apply]
      let sub := (fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S)).subtype
      let coeFI := Units.coeHom (FractionalIdeal (sIntegersAbove F K S)⁰ K)
      have hprod : coeFI (sub (f.prod fun q n ↦ sRelOstrowskiFixed F K S q ^ n)) =
          ∏ q ∈ f.support, (sRelOstrowskiIdeal F K S q.1 (q.1.asIdeal.inertiaDegIn (𝓞 K)) :
            FractionalIdeal (sIntegersAbove F K S)⁰ K) ^ f q := by
        rw [Finsupp.prod, map_prod sub, map_prod coeFI]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [map_zpow sub, map_zpow coeFI]
        rfl
      change FractionalIdeal.count K Q
          (coeFI (sub (f.prod fun q n ↦ sRelOstrowskiFixed F K S q ^ n))) = _
      rw [hprod, FractionalIdeal.count_prod K Q f.support _
        (fun q _ ↦ zpow_ne_zero _ (Units.ne_zero _))]
      have hterm : ∀ q ∈ f.support,
          FractionalIdeal.count K Q
            ((sRelOstrowskiIdeal F K S q.1 (q.1.asIdeal.inertiaDegIn (𝓞 K)) :
              FractionalIdeal (sIntegersAbove F K S)⁰ K) ^ f q) =
            if q = p then f p else 0 := by
        intro q _
        rw [FractionalIdeal.count_zpow, count_sRelOstrowskiIdeal_inertiaDegIn]
        by_cases hqp : q = p
        · rw [hqp]
          have hp1 : (IsDedekindDomain.integerPrimeUnder K T Q).under (𝓞 F) = p.1 := rfl
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hp1 h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            mul_one]
        · have hp1 : (IsDedekindDomain.integerPrimeUnder K T Q).under (𝓞 F) ≠ q.1 :=
            fun h ↦ hqp (Subtype.ext h.symm)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp1,
            ite_eq_right_iff.mpr fun h ↦ absurd h hqp, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hp_supp : p ∈ f.support
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp_supp h, hf_apply]
        exact count_smul_sFractionalIdealsAbove_eq F K S I.2
          (under_integerPrimeUnder_primeAboveS F K S p)
      · have hf0 : f p = 0 := Finsupp.notMem_support_iff.mp hp_supp
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp_supp, ← hf0, hf_apply]
        exact count_smul_sFractionalIdealsAbove_eq F K S I.2
          (under_integerPrimeUnder_primeAboveS F K S p)
    map_add' := map_add (finsuppToSFractionalFixed F K S) }

@[simp]
theorem sFractionalFixedBasisAddEquiv_single (S : Finset (Place F))
    (p : {p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S}) (n : ℤ) :
    sFractionalFixedBasisAddEquiv F K S (Finsupp.single p n) =
      n • Additive.ofMul (⟨sRelOstrowskiIdeal F K S p.1 (p.1.asIdeal.inertiaDegIn (𝓞 K)),
        (mem_fixedSubgroup_iff).mpr fun σ ↦ smul_sRelOstrowskiIdeal F K S σ p.1 _⟩ :
        ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S))) :=
  finsuppToSFractionalFixed_single F K S p n

/-- Theorem 2.5 (`main.tex:344-350`): The family
$\{\Pi_{\mathfrak{p}^{f_{\mathfrak{p}}(K/F)}}(K/F) : \mathfrak{p} \in \mathbb{P}_F \setminus S\}$
is a free $\mathbb{Z}$-basis of the $G$-invariant $S$-fractional ideals $(I(K)_S)^G$, expressed
as a multiplicative group isomorphism from
$\mathrm{Multiplicative}((\mathbb{P}_F \setminus S) \to_0 \mathbb{Z})$ to $(I(K)_S)^G$. -/
noncomputable def sFractionalFixedBasisEquiv (S : Finset (Place F)) :
    Multiplicative ({p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S} →₀ ℤ) ≃*
      ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S)) :=
  AddEquiv.toMultiplicativeLeft (sFractionalFixedBasisAddEquiv F K S)

@[simp]
theorem sFractionalFixedBasisEquiv_single_one (S : Finset (Place F))
    (p : {p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S}) :
    sFractionalFixedBasisEquiv F K S (Multiplicative.ofAdd (Finsupp.single p (1 : ℤ))) =
      ⟨sRelOstrowskiIdeal F K S p.1 (p.1.asIdeal.inertiaDegIn (𝓞 K)),
        (mem_fixedSubgroup_iff).mpr fun σ ↦ smul_sRelOstrowskiIdeal F K S σ p.1 _⟩ := by
  ext1
  change ((Additive.toMul
      (sFractionalFixedBasisAddEquiv F K S (Finsupp.single p (1 : ℤ))) :
      ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S))) :
      sFractionalIdealsAbove F K S) = _
  rw [sFractionalFixedBasisAddEquiv_single, one_zsmul, toMul_ofMul]

theorem sFractionalFixedBasisEquiv_symm_apply (S : Finset (Place F))
    (I : ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S)))
    (p : {p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S})
    {Q : HeightOneSpectrum (sIntegersAbove F K S)}
    (hQ : (IsDedekindDomain.integerPrimeUnder K _ Q).under (𝓞 F) = p.1) :
    Multiplicative.toAdd ((sFractionalFixedBasisEquiv F K S).symm I) p =
      FractionalIdeal.count K Q (I.1 : FractionalIdeal (sIntegersAbove F K S)⁰ K) := by
  change FractionalIdeal.count K (primeAboveS F K S p)
      (I.1 : FractionalIdeal (sIntegersAbove F K S)⁰ K) =
    FractionalIdeal.count K Q (I.1 : FractionalIdeal (sIntegersAbove F K S)⁰ K)
  exact count_smul_sFractionalIdealsAbove_eq F K S I.2
    ((under_integerPrimeUnder_primeAboveS F K S p).trans hQ.symm)

/-- Theorem 2.5 (`main.tex:344-350`): The set
$\{\Pi_{\mathfrak{p}^f}(K/F) : \mathfrak{p} \in \mathbb{P}_F \setminus S,\, f \ge 1\}$ generates
the subgroup $(I(K)_S)^G \le I(K)_S$. -/
theorem fixedSubgroup_sFractionalIdealsAbove_eq_closure (S : Finset (Place F)) :
    fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S) =
      Subgroup.closure {I : sFractionalIdealsAbove F K S |
        ∃ (p : HeightOneSpectrum (𝓞 F)) (f : ℕ),
          Sum.inl p ∉ S ∧ 1 ≤ f ∧ I = sRelOstrowskiIdeal F K S p f} := by
  refine le_antisymm (fun I hI ↦ ?_) ((Subgroup.closure_le _).mpr ?_)
  · let f : {p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S} →₀ ℤ :=
      Multiplicative.toAdd ((sFractionalFixedBasisEquiv F K S).symm ⟨I, hI⟩)
    have hf : ∑ p ∈ f.support, f p • Finsupp.single p (1 : ℤ) = f := by
      simpa only [Finsupp.sum, Finsupp.smul_single, smul_eq_mul, mul_one] using
        Finsupp.sum_single f
    have h1 : (⟨I, hI⟩ : ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S))) =
        ∏ p ∈ f.support,
          sFractionalFixedBasisEquiv F K S (Multiplicative.ofAdd (Finsupp.single p (1 : ℤ))) ^
            f p := by
      apply (sFractionalFixedBasisEquiv F K S).symm.injective
      rw [map_prod]
      have h2 : (∏ p ∈ f.support, (sFractionalFixedBasisEquiv F K S).symm
          (sFractionalFixedBasisEquiv F K S
            (Multiplicative.ofAdd (Finsupp.single p (1 : ℤ))) ^ f p)) =
          Multiplicative.ofAdd f := by
        simp only [map_zpow, MulEquiv.symm_apply_apply, ← ofAdd_zsmul, ← ofAdd_sum, hf]
      exact h2.symm
    have hI_prod : I = ∏ p ∈ f.support,
        (sRelOstrowskiIdeal F K S p.1 (p.1.asIdeal.inertiaDegIn (𝓞 K))) ^ (f p) := by
      let sub := (fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S)).subtype
      have hval : I = sub ⟨I, hI⟩ := rfl
      rw [h1, map_prod sub] at hval
      refine hval.trans (Finset.prod_congr rfl fun p _ ↦ ?_)
      rw [map_zpow sub]
      congr 1
      exact congrArg Subtype.val (sFractionalFixedBasisEquiv_single_one F K S p)
    rw [hI_prod]
    refine Subgroup.prod_mem _ fun p _ ↦ Subgroup.zpow_mem _ (Subgroup.subset_closure ?_) _
    exact ⟨p.1, p.1.asIdeal.inertiaDegIn (𝓞 K), p.2,
      Nat.one_le_iff_ne_zero.mpr (Ideal.inertiaDegIn_ne_zero (K ≃ₐ[F] K) (p := p.1.asIdeal)), rfl⟩
  · rintro I ⟨p, f, _, _, rfl⟩
    exact (mem_fixedSubgroup_iff).mpr fun σ ↦ smul_sRelOstrowskiIdeal F K S σ p f

/-- The canonical $\mathbb{Z}$-basis of $\mathrm{Additive}((I(K)_S)^G)$ indexed by
$\mathbb{P}_F \setminus S$. -/
noncomputable def sFractionalFixedBasis (S : Finset (Place F)) :
    Module.Basis {p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S} ℤ
      (Additive ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S))) :=
  Finsupp.basisSingleOne.map (sFractionalFixedBasisAddEquiv F K S).toIntLinearEquiv

@[simp]
theorem sFractionalFixedBasis_apply (S : Finset (Place F))
    (p : {p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S}) :
    sFractionalFixedBasis F K S p =
      Additive.ofMul (⟨sRelOstrowskiIdeal F K S p.1 (p.1.asIdeal.inertiaDegIn (𝓞 K)),
        (mem_fixedSubgroup_iff).mpr fun σ ↦ smul_sRelOstrowskiIdeal F K S σ p.1 _⟩ :
        ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S))) := by
  simp only [sFractionalFixedBasis, Module.Basis.map_apply, Finsupp.coe_basisSingleOne,
    AddEquiv.coe_toIntLinearEquiv, sFractionalFixedBasisAddEquiv_single, one_zsmul]

/-- Theorem 2.5 (`main.tex:344-350`, $\mathbb{Z}$-linear independence): The generators
$\Pi_{\mathfrak{p}^{f_{\mathfrak{p}}(K/F)}}(K/F)$ for $\mathfrak{p} \in \mathbb{P}_F \setminus S$
are $\mathbb{Z}$-linearly independent in $\mathrm{Additive}((I(K)_S)^G)$. -/
theorem linearIndependent_sRelOstrowskiIdeal (S : Finset (Place F)) :
    LinearIndependent ℤ
      (fun p : {p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S} ↦
        Additive.ofMul (⟨sRelOstrowskiIdeal F K S p.1 (p.1.asIdeal.inertiaDegIn (𝓞 K)),
          (mem_fixedSubgroup_iff).mpr fun σ ↦ smul_sRelOstrowskiIdeal F K S σ p.1 _⟩ :
          ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S)))) := by
  have hli := (sFractionalFixedBasis F K S).linearIndependent
  have hfun : (⇑(sFractionalFixedBasis F K S)) =
      fun p : {p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S} ↦
        Additive.ofMul (⟨sRelOstrowskiIdeal F K S p.1 (p.1.asIdeal.inertiaDegIn (𝓞 K)),
          (mem_fixedSubgroup_iff).mpr fun σ ↦ smul_sRelOstrowskiIdeal F K S σ p.1 _⟩ :
          ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S))) := by
    ext1 p
    exact sFractionalFixedBasis_apply F K S p
  rwa [← hfun]

end FreeGenerators

/-! ### Section 3: Cokernel of $I(F)_S \to (I(K)_S)^G$ (`main.tex:455-457`) -/

section Cokernel

variable (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

/-- The direct sum $\bigoplus_{\mathfrak{p} \in R_{K/F} \setminus S}
\mathbb{Z}/e_{\mathfrak{p}}(K/F)\mathbb{Z}$ appearing in the $S$-BRZ exact sequence. -/
abbrev ramifiedOutsideQuotient (S : Finset (Place F)) :=
  ⨁ (p : {p : HeightOneSpectrum (𝓞 F) //
    p ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl p ∉ S}),
    ZMod (p.1.asIdeal.ramificationIdxIn (𝓞 K))

/-- The direct sum $\bigoplus_{\mathfrak{p} \in \mathbb{P}_F}
\mathbb{Z}/e_{\mathfrak{p}}(K/F)\mathbb{Z}$ appearing in the classical BRZ exact sequence
($S = S_\infty$). -/
abbrev allPrimesQuotient :=
  ⨁ (p : HeightOneSpectrum (𝓞 F)), ZMod (p.asIdeal.ramificationIdxIn (𝓞 K))

variable [IsGalois F K]

private theorem ramificationIdxIn_eq_one_of_notMem_ramifiedSupport
    {p : HeightOneSpectrum (𝓞 F)} (hp : p ∉ TauCeti.NumberField.ramifiedSupport F K) :
    p.asIdeal.ramificationIdxIn (𝓞 K) = 1 := by
  obtain ⟨P, hP⟩ := HeightOneSpectrum.under_surjective (R := 𝓞 F) (B := 𝓞 K) p
  have hLies : P.asIdeal.LiesOver p.asIdeal := (HeightOneSpectrum.under_eq_iff_liesOver).mp hP
  have hUnr : Algebra.IsUnramifiedAt (𝓞 F) P.asIdeal :=
    TauCeti.NumberField.isUnramifiedAway_ramifiedSupport p hp P.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx (A := 𝓞 F) (B := 𝓞 K)
    (G := K ≃ₐ[F] K) p.asIdeal P.asIdeal]
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt (R := 𝓞 F) (p := P.asIdeal)

private noncomputable def finsuppToRamifiedQuot (S : Finset (Place F)) :
    ({p : HeightOneSpectrum (𝓞 F) //
      p ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl p ∉ S} →₀ ℤ) →+
      ramifiedOutsideQuotient F K S :=
  Finsupp.liftAddHom fun p ↦
    (@DirectSum.of _ (fun q : {q : HeightOneSpectrum (𝓞 F) //
        q ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl q ∉ S} ↦
      ZMod (q.1.asIdeal.ramificationIdxIn (𝓞 K))) _ (Classical.decEq _) p).comp
      (Int.castAddHom (ZMod (p.1.asIdeal.ramificationIdxIn (𝓞 K))))

omit [IsGalois F K] in
private theorem finsuppToRamifiedQuot_apply (S : Finset (Place F))
    (h : {p : HeightOneSpectrum (𝓞 F) //
      p ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl p ∉ S} →₀ ℤ)
    (p : {p : HeightOneSpectrum (𝓞 F) //
      p ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl p ∉ S}) :
    finsuppToRamifiedQuot F K S h p =
      (h p : ZMod (p.1.asIdeal.ramificationIdxIn (𝓞 K))) := by
  classical
  induction h using Finsupp.induction_linear with
  | zero => simp
  | add g₁ g₂ hg₁ hg₂ =>
    rw [map_add, DirectSum.add_apply, hg₁, hg₂, Finsupp.add_apply, Int.cast_add]
  | single q n =>
    rw [finsuppToRamifiedQuot, Finsupp.liftAddHom_apply_single, AddMonoidHom.comp_apply]
    let β : {q : HeightOneSpectrum (𝓞 F) //
        q ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl q ∉ S} → Type _ :=
      fun q ↦ ZMod (q.1.asIdeal.ramificationIdxIn (𝓞 K))
    change @DirectSum.of _ β _ (Classical.decEq _) q (n : β q) p = _
    by_cases hqp : q = p
    · subst hqp
      simp [β]
    · rw [@DirectSum.of_eq_of_ne _ β _ (Classical.decEq _) q p (n : β q) (Ne.symm hqp),
        Finsupp.single_eq_of_ne (Ne.symm hqp), Int.cast_zero]

/-- The canonical surjective homomorphism $\mathrm{Additive}((I(K)_S)^G) \to^+
\bigoplus_{\mathfrak{p} \in R_{K/F} \setminus S} \mathbb{Z}/e_{\mathfrak{p}}(K/F)\mathbb{Z}$
reducing the $\mathfrak{p}$-adic valuation of $I \in (I(K)_S)^G$ modulo $e_{\mathfrak{p}}(K/F)$. -/
noncomputable def sFractionalFixedToRamifiedQuot (S : Finset (Place F)) :
    Additive ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S)) →+
      ramifiedOutsideQuotient F K S :=
  (finsuppToRamifiedQuot F K S).comp
    ((Finsupp.comapDomain.addMonoidHom (α := {p : HeightOneSpectrum (𝓞 F) //
        p ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl p ∉ S})
      (β := {p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S})
      (M := ℤ) (f := fun p ↦ ⟨p.1, p.2.2⟩)
      (fun _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1) h))).comp
      (sFractionalFixedBasisAddEquiv F K S).symm.toAddMonoidHom)

@[simp]
theorem sFractionalFixedToRamifiedQuot_apply (S : Finset (Place F))
    (I : ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S)))
    (p : {p : HeightOneSpectrum (𝓞 F) //
      p ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl p ∉ S}) :
    sFractionalFixedToRamifiedQuot F K S (Additive.ofMul I) p =
      (Multiplicative.toAdd ((sFractionalFixedBasisEquiv F K S).symm I) ⟨p.1, p.2.2⟩ :
        ZMod (p.1.asIdeal.ramificationIdxIn (𝓞 K))) := by
  rw [sFractionalFixedToRamifiedQuot, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    finsuppToRamifiedQuot_apply]
  rfl

theorem sFractionalFixedToRamifiedQuot_surjective (S : Finset (Place F)) :
    Function.Surjective (sFractionalFixedToRamifiedQuot F K S) := by
  classical
  intro y
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of p x =>
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    let I := sFractionalFixedBasisEquiv F K S (Multiplicative.ofAdd (Finsupp.single ⟨p.1, p.2.2⟩ n))
    refine ⟨Additive.ofMul I, ?_⟩
    ext q
    rw [sFractionalFixedToRamifiedQuot_apply]
    simp only [I, MulEquiv.symm_apply_apply, toAdd_ofAdd]
    let β : {q : HeightOneSpectrum (𝓞 F) //
        q ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl q ∉ S} → Type _ :=
      fun q ↦ ZMod (q.1.asIdeal.ramificationIdxIn (𝓞 K))
    change _ = DirectSum.of β p (n : β p) q
    by_cases hpq : p = q
    · subst hpq
      simp [β]
    · have hpq' : (⟨q.1, q.2.2⟩ : {r : HeightOneSpectrum (𝓞 F) // Sum.inl r ∉ S}) ≠ ⟨p.1, p.2.2⟩ :=
        fun h ↦ hpq (Subtype.ext (congrArg Subtype.val h).symm)
      rw [Finsupp.single_eq_of_ne hpq', Int.cast_zero,
        DirectSum.of_eq_of_ne p q (n : β p) (Ne.symm hpq)]
  | add y₁ y₂ hy₁ hy₂ =>
    rcases hy₁ with ⟨x₁, rfl⟩
    rcases hy₂ with ⟨x₂, rfl⟩
    exact ⟨x₁ + x₂, map_add _ x₁ x₂⟩

private theorem count_sFractionalExtendedHom_unitOfPrime (S : Finset (Place F))
    (q : HeightOneSpectrum (sIntegers F S))
    (p : {p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S})
    [Decidable (IsDedekindDomain.integerPrimeUnder F
      (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))) q = p.1)] :
    FractionalIdeal.count K (primeAboveS F K S p)
        ((sFractionalExtendedHom F K S (q.unitOfPrime F) : sFractionalIdealsAbove F K S) :
          FractionalIdeal (sIntegersAbove F K S)⁰ K) =
      if IsDedekindDomain.integerPrimeUnder F
          (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))) q = p.1
      then (p.1.asIdeal.ramificationIdxIn (𝓞 K) : ℤ) else 0 := by
  classical
  let T_F : Set (HeightOneSpectrum (𝓞 F)) := finitePlaces F S
  let r := IsDedekindDomain.integerPrimeUnder F T_F q
  have hr : Sum.inl r ∉ S := by
    have h1 := IsDedekindDomain.integerPrimeUnder_notMem F T_F q
    exact fun h ↦ h1 ((mem_finitePlaces_iff F).mpr h)
  have hq_eq : q = IsDedekindDomain.integerPrimeOverOfNotMem F T_F (by simpa [T_F] using hr) :=
    (IsDedekindDomain.integerPrimeOverOfNotMem_integerPrimeUnder F T_F q).symm
  have hunit : sFractionalExtendedHom F K S (q.unitOfPrime F) =
      sRelOstrowskiIdeal F K S r (r.asIdeal.inertiaDegIn (𝓞 K)) ^
        r.asIdeal.ramificationIdxIn (𝓞 K) := by
    conv_lhs => rw [hq_eq]
    exact sFractionalExtendedHom_prime_eq_pow F K S r hr
  let coeFK := Units.coeHom (FractionalIdeal (sIntegersAbove F K S)⁰ K)
  change FractionalIdeal.count K (primeAboveS F K S p)
      (coeFK (sFractionalExtendedHom F K S (q.unitOfPrime F))) = _
  rw [hunit, map_pow coeFK]
  dsimp only [coeFK]
  rw [Units.coeHom_apply, FractionalIdeal.count_pow, count_sRelOstrowskiIdeal_inertiaDegIn,
    under_integerPrimeUnder_primeAboveS]
  by_cases hpr : p.1 = r
  · split_ifs with hrp
    · rw [hpr, mul_one]
    · exact absurd hpr.symm hrp
  · split_ifs with hrp
    · exact absurd hrp.symm hpr
    · rw [mul_zero]

private theorem count_sFractionalExtendedHom_primeAboveS (S : Finset (Place F))
    (J : sFractionalIdeals F S) (p : {p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S})
    (hpS : p.1 ∉ (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F)))) :
    FractionalIdeal.count K (primeAboveS F K S p)
        ((sFractionalExtendedHom F K S J : sFractionalIdealsAbove F K S) :
          FractionalIdeal (sIntegersAbove F K S)⁰ K) =
      (p.1.asIdeal.ramificationIdxIn (𝓞 K) : ℤ) *
        FractionalIdeal.count F
          (IsDedekindDomain.integerPrimeOverOfNotMem F
            (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))) hpS)
          (J : FractionalIdeal (sIntegers F S)⁰ F) := by
  classical
  let T_F : Set (HeightOneSpectrum (𝓞 F)) := finitePlaces F S
  let q_p := IsDedekindDomain.integerPrimeOverOfNotMem F T_F hpS
  have hJ : J = ∏ᶠ q : HeightOneSpectrum (sIntegers F S),
      q.unitOfPrime F ^ FractionalIdeal.count F q (J : FractionalIdeal (sIntegers F S)⁰ F) :=
    FractionalIdeal.finprod_unitOfPrime_zpow_count J
  have hfin : (Function.mulSupport fun q : HeightOneSpectrum (sIntegers F S) ↦
      q.unitOfPrime F ^ FractionalIdeal.count F q
        (J : FractionalIdeal (sIntegers F S)⁰ F)).Finite :=
    FractionalIdeal.hasFiniteMulSupport_zpow_count
      (J : FractionalIdeal (sIntegers F S)⁰ F) (fun q ↦ q.unitOfPrime F)
  have hJ_prod : J = ∏ q ∈ hfin.toFinset,
      q.unitOfPrime F ^ FractionalIdeal.count F q (J : FractionalIdeal (sIntegers F S)⁰ F) := by
    conv_lhs => rw [hJ]
    exact finprod_eq_finsetProd_of_mulSupport_subset _ fun _ h ↦ hfin.mem_toFinset.mpr h
  let coeFK := Units.coeHom (FractionalIdeal (sIntegersAbove F K S)⁰ K)
  have hmap : coeFK (sFractionalExtendedHom F K S J) =
      ∏ q ∈ hfin.toFinset, coeFK (sFractionalExtendedHom F K S (q.unitOfPrime F)) ^
          FractionalIdeal.count F q (J : FractionalIdeal (sIntegers F S)⁰ F) := by
    conv_lhs => rw [hJ_prod, map_prod, map_prod coeFK]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [map_zpow, map_zpow coeFK]
  change FractionalIdeal.count K (primeAboveS F K S p)
      (coeFK (sFractionalExtendedHom F K S J)) = _
  rw [hmap, FractionalIdeal.count_prod K (primeAboveS F K S p) hfin.toFinset
    (fun q ↦ coeFK (sFractionalExtendedHom F K S (q.unitOfPrime F)) ^
      FractionalIdeal.count F q (J : FractionalIdeal (sIntegers F S)⁰ F))
    (fun q _ ↦ zpow_ne_zero _ (Units.ne_zero _))]
  have hterm : ∀ q ∈ hfin.toFinset,
      FractionalIdeal.count K (primeAboveS F K S p)
        (coeFK (sFractionalExtendedHom F K S (q.unitOfPrime F)) ^
          FractionalIdeal.count F q (J : FractionalIdeal (sIntegers F S)⁰ F)) =
        if q = q_p then (p.1.asIdeal.ramificationIdxIn (𝓞 K) : ℤ) *
          FractionalIdeal.count F q_p (J : FractionalIdeal (sIntegers F S)⁰ F) else 0 := by
    intro q _
    rw [FractionalIdeal.count_zpow]
    dsimp only [coeFK]
    rw [Units.coeHom_apply, count_sFractionalExtendedHom_unitOfPrime]
    by_cases hqq : q = q_p
    · subst hqq
      have hrp : IsDedekindDomain.integerPrimeUnder F T_F q_p = p.1 :=
        IsDedekindDomain.integerPrimeUnder_integerPrimeOverOfNotMem F T_F hpS
      simp [T_F, q_p, hrp, mul_comm]
    · have hrp : IsDedekindDomain.integerPrimeUnder F T_F q ≠ p.1 := by
        intro h
        apply hqq
        rw [← IsDedekindDomain.integerPrimeOverOfNotMem_integerPrimeUnder F T_F q]
        congr 1
      simp [T_F, q_p, hqq, hrp]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hqp_mem : q_p ∈ hfin.toFinset
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hqp_mem h]
  · have hcnt0 : FractionalIdeal.count F q_p (J : FractionalIdeal (sIntegers F S)⁰ F) = 0 := by
      by_contra hne
      apply hqp_mem
      rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
      intro h1
      have hcnt : FractionalIdeal.count F q_p
          ((q_p.unitOfPrime F ^ FractionalIdeal.count F q_p
            (J : FractionalIdeal (sIntegers F S)⁰ F) : (FractionalIdeal (sIntegers F S)⁰ F)ˣ) :
            FractionalIdeal (sIntegers F S)⁰ F) = 0 := by
        rw [h1, Units.val_one, FractionalIdeal.count_one]
      rw [← Units.coeHom_apply, map_zpow, Units.coeHom_apply, coe_unitOfPrime,
        FractionalIdeal.count_zpow_self] at hcnt
      exact hne hcnt
    split_ifs with h
    · exact absurd h hqp_mem
    · change 0 = (p.1.asIdeal.ramificationIdxIn (𝓞 K) : ℤ) *
        FractionalIdeal.count F q_p (J : FractionalIdeal (sIntegers F S)⁰ F)
      rw [hcnt0, mul_zero]

private theorem symm_sFractionalExtendedHomToFixed_apply (S : Finset (Place F))
    (J : sFractionalIdeals F S) (p : {p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S})
    (hpS : p.1 ∉ (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F)))) :
    Multiplicative.toAdd ((sFractionalFixedBasisEquiv F K S).symm
        (sFractionalExtendedHomToFixed F K S J)) p =
      (p.1.asIdeal.ramificationIdxIn (𝓞 K) : ℤ) *
        FractionalIdeal.count F
          (IsDedekindDomain.integerPrimeOverOfNotMem F
            (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))) hpS)
          (J : FractionalIdeal (sIntegers F S)⁰ F) := by
  rw [sFractionalFixedBasisEquiv_symm_apply F K S _ p
    (under_integerPrimeUnder_primeAboveS F K S p), coe_sFractionalExtendedHomToFixed_apply]
  exact count_sFractionalExtendedHom_primeAboveS F K S J p hpS

/-- The kernel of `sFractionalFixedToRamifiedQuot` is the image of
`sFractionalExtendedHomToFixed F K S` (in `Additive`). -/
theorem ker_sFractionalFixedToRamifiedQuot (S : Finset (Place F)) :
    (sFractionalFixedToRamifiedQuot F K S).ker =
      (sFractionalExtendedHomToFixed F K S).range.toAddSubgroup := by
  refine AddSubgroup.ext fun x ↦ ?_
  induction x using Additive.rec with
  | ofMul I =>
    rw [AddMonoidHom.mem_ker]
    change sFractionalFixedToRamifiedQuot F K S (Additive.ofMul I) = 0 ↔
      I ∈ (sFractionalExtendedHomToFixed F K S).range
    have hker_iff :
        sFractionalFixedToRamifiedQuot F K S (Additive.ofMul I) = 0 ↔
        ∀ p : {p : HeightOneSpectrum (𝓞 F) //
          p ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl p ∉ S},
          (p.1.asIdeal.ramificationIdxIn (𝓞 K) : ℤ) ∣
            Multiplicative.toAdd ((sFractionalFixedBasisEquiv F K S).symm I) ⟨p.1, p.2.2⟩ := by
      rw [DFunLike.ext_iff]
      refine forall_congr' fun p ↦ ?_
      rw [sFractionalFixedToRamifiedQuot_apply, DirectSum.zero_apply,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [MonoidHom.mem_range, hker_iff]
    constructor
    · intro hdvd
      let c := Multiplicative.toAdd ((sFractionalFixedBasisEquiv F K S).symm I)
      have hdvd_all : ∀ p : {p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S},
          (p.1.asIdeal.ramificationIdxIn (𝓞 K) : ℤ) ∣ c p := by
        intro p
        by_cases hram : p.1 ∈ TauCeti.NumberField.ramifiedSupport F K
        · exact hdvd ⟨p.1, hram, p.2⟩
        · rw [ramificationIdxIn_eq_one_of_notMem_ramifiedSupport F K hram, Nat.cast_one]
          exact one_dvd _
      let k : {p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S} →₀ ℤ :=
        Finsupp.onFinset c.support
          (fun p ↦ c p / (p.1.asIdeal.ramificationIdxIn (𝓞 K) : ℤ))
          (fun p hp ↦ by
            rw [Finsupp.mem_support_iff]
            intro h0
            apply hp
            rw [h0, Int.zero_ediv])
      have hk_mul : ∀ p, (p.1.asIdeal.ramificationIdxIn (𝓞 K) : ℤ) * k p = c p := fun p ↦ by
        rw [Finsupp.onFinset_apply]
        exact Int.mul_ediv_cancel' (hdvd_all p)
      let T_F : Set (HeightOneSpectrum (𝓞 F)) := finitePlaces F S
      have hpS : ∀ p : {p : HeightOneSpectrum (𝓞 F) // Sum.inl p ∉ S}, p.1 ∉ T_F := fun p ↦ by
        simpa [T_F] using p.2
      let J : sFractionalIdeals F S := ∏ p ∈ k.support,
        (IsDedekindDomain.integerPrimeOverOfNotMem F T_F (hpS p)).unitOfPrime F ^ k p
      refine ⟨J, ?_⟩
      apply (sFractionalFixedBasisEquiv F K S).symm.injective
      apply Multiplicative.toAdd.injective
      ext p
      rw [symm_sFractionalExtendedHomToFixed_apply F K S J p (hpS p)]
      let q_p := IsDedekindDomain.integerPrimeOverOfNotMem F T_F (hpS p)
      let coeFF := Units.coeHom (FractionalIdeal (sIntegers F S)⁰ F)
      have hJ_val : coeFF J =
          ∏ q ∈ k.support, ((IsDedekindDomain.integerPrimeOverOfNotMem F T_F
            (hpS q)).asIdeal : FractionalIdeal (sIntegers F S)⁰ F) ^ k q := by
        simp only [J, map_prod coeFF]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [map_zpow coeFF, Units.coeHom_apply, coe_unitOfPrime]
      have hcnt_J : FractionalIdeal.count F q_p (coeFF J) = k p := by
        classical
        rw [hJ_val, FractionalIdeal.count_prod F q_p k.support
          (fun q ↦ ((IsDedekindDomain.integerPrimeOverOfNotMem F T_F
            (hpS q)).asIdeal : FractionalIdeal (sIntegers F S)⁰ F) ^ k q)
          (fun q _ ↦ zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr
            (IsDedekindDomain.integerPrimeOverOfNotMem F T_F (hpS q)).ne_bot))]
        have hterm : ∀ q ∈ k.support,
            FractionalIdeal.count F q_p
              (((IsDedekindDomain.integerPrimeOverOfNotMem F T_F
                (hpS q)).asIdeal : FractionalIdeal (sIntegers F S)⁰ F) ^ k q) =
              if q = p then k p else 0 := by
          intro q _
          rw [FractionalIdeal.count_zpow]
          by_cases hqp : q = p
          · subst hqp
            rw [FractionalIdeal.count_self F q_p, mul_one,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          · have hne : IsDedekindDomain.integerPrimeOverOfNotMem F T_F (hpS q) ≠ q_p := by
              intro h
              apply hqp
              have h1 := congrArg (IsDedekindDomain.integerPrimeUnder F T_F) h
              simp only [q_p, IsDedekindDomain.integerPrimeUnder_integerPrimeOverOfNotMem] at h1
              exact Subtype.ext h1
            rw [FractionalIdeal.count_maximal_coprime F q_p hne, mul_zero,
              ite_eq_right_iff.mpr fun h ↦ absurd h hqp]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        by_cases hp_supp : p ∈ k.support
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp_supp h]
        · have hk0 : k p = 0 := Finsupp.notMem_support_iff.mp hp_supp
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp_supp, hk0]
      change (p.1.asIdeal.ramificationIdxIn (𝓞 K) : ℤ) *
          FractionalIdeal.count F q_p (coeFF J) = c p
      rw [hcnt_J, hk_mul p]
    · rintro ⟨J, rfl⟩ p
      have hpS : p.1 ∉ (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))) := by
        simpa using p.2.2
      rw [symm_sFractionalExtendedHomToFixed_apply F K S J ⟨p.1, p.2.2⟩ hpS]
      exact dvd_mul_right _ _

/-- Cokernel isomorphism for Theorem 2.11 and Remark 2.12 (`main.tex:464-487`):
$(I(K)_S)^G / I(F)_S \simeq^* \mathrm{Multiplicative}\left(\bigoplus_{\mathfrak{p} \in R_{K/F}
\setminus S} \mathbb{Z}/e_{\mathfrak{p}}(K/F)\mathbb{Z}\right)$. -/
noncomputable def cokerSFractionalExtendedHomEquiv (S : Finset (Place F)) :
    (↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S)) ⧸
      (sFractionalExtendedHomToFixed F K S).range) ≃*
      Multiplicative (ramifiedOutsideQuotient F K S) :=
  let φ : ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S)) →*
      Multiplicative (ramifiedOutsideQuotient F K S) :=
    (MonoidHom.toAdditiveLeft).symm (sFractionalFixedToRamifiedQuot F K S)
  have hsurj : Function.Surjective φ := fun y ↦ by
    obtain ⟨x, hx⟩ := sFractionalFixedToRamifiedQuot_surjective F K S (Multiplicative.toAdd y)
    exact ⟨Additive.toMul x, Multiplicative.toAdd.injective (by simpa [φ] using hx)⟩
  have hker : (sFractionalExtendedHomToFixed F K S).range = φ.ker := by
    ext I
    rw [MonoidHom.mem_ker]
    have hmem : I ∈ (sFractionalExtendedHomToFixed F K S).range ↔
        Additive.ofMul I ∈ (sFractionalExtendedHomToFixed F K S).range.toAddSubgroup := Iff.rfl
    rw [hmem, ← ker_sFractionalFixedToRamifiedQuot F K S, AddMonoidHom.mem_ker]
    change sFractionalFixedToRamifiedQuot F K S (Additive.ofMul I) = 0 ↔
      Multiplicative.ofAdd (sFractionalFixedToRamifiedQuot F K S (Additive.ofMul I)) = 1
    exact ⟨fun h ↦ by rw [h, ofAdd_zero], fun h ↦ Multiplicative.ofAdd.injective h⟩
  (QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)

/-- Additive form of `cokerSFractionalExtendedHomEquiv`:
$\mathrm{Additive}((I(K)_S)^G / I(F)_S) \simeq^+
\bigoplus_{\mathfrak{p} \in R_{K/F} \setminus S} \mathbb{Z}/e_{\mathfrak{p}}(K/F)\mathbb{Z}$. -/
noncomputable def cokerSFractionalExtendedHomAddEquiv (S : Finset (Place F)) :
    Additive (↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S)) ⧸
      (sFractionalExtendedHomToFixed F K S).range) ≃+
      ramifiedOutsideQuotient F K S :=
  MulEquiv.toAdditiveLeft (cokerSFractionalExtendedHomEquiv F K S)

@[simp]
theorem cokerSFractionalExtendedHomAddEquiv_mk (S : Finset (Place F))
    (I : ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S))) :
    cokerSFractionalExtendedHomAddEquiv F K S (Additive.ofMul (QuotientGroup.mk I)) =
      sFractionalFixedToRamifiedQuot F K S (Additive.ofMul I) := by
  change Multiplicative.toAdd (cokerSFractionalExtendedHomEquiv F K S (QuotientGroup.mk I)) = _
  rw [cokerSFractionalExtendedHomEquiv, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

/-- At $S = S_\infty$, $\bigoplus_{\mathfrak{p} \in R_{K/F} \setminus S_\infty}
\mathbb{Z}/e_{\mathfrak{p}}(K/F)\mathbb{Z} \simeq^+
\bigoplus_{\mathfrak{p} \in \mathbb{P}_F} \mathbb{Z}/e_{\mathfrak{p}}(K/F)\mathbb{Z}$
because every unramified prime $\mathfrak{p} \notin R_{K/F}$ has $e_{\mathfrak{p}}(K/F) = 1$,
so $\mathbb{Z}/1\mathbb{Z}$ is subsingleton. -/
noncomputable def ramifiedOutsideQuotientArchimedeanEquiv :
    ramifiedOutsideQuotient F K (archimedeanPlaces F) ≃+ allPrimesQuotient F K :=
  let _ := Classical.decEq (HeightOneSpectrum (𝓞 F))
  let _ : DecidableEq {p : HeightOneSpectrum (𝓞 F) //
      p ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl p ∉ archimedeanPlaces F} :=
    Classical.decEq _
  let toHom : ramifiedOutsideQuotient F K (archimedeanPlaces F) →+ allPrimesQuotient F K :=
    DirectSum.toAddMonoid fun p : {p : HeightOneSpectrum (𝓞 F) //
        p ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl p ∉ archimedeanPlaces F} ↦
      DirectSum.of (fun q : HeightOneSpectrum (𝓞 F) ↦
        ZMod (q.asIdeal.ramificationIdxIn (𝓞 K))) p.1
  let invHom : allPrimesQuotient F K →+ ramifiedOutsideQuotient F K (archimedeanPlaces F) :=
    DirectSum.toAddMonoid fun p : HeightOneSpectrum (𝓞 F) ↦
      if hp : p ∈ TauCeti.NumberField.ramifiedSupport F K then
        DirectSum.of (fun q : {q : HeightOneSpectrum (𝓞 F) //
            q ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl q ∉ archimedeanPlaces F} ↦
          ZMod (q.1.asIdeal.ramificationIdxIn (𝓞 K))) ⟨p, hp, mem_archimedeanPlaces_inl F p⟩
      else 0
  { toHom with
    invFun := invHom
    left_inv := fun x ↦ by
      classical
      change invHom (toHom x) = x
      induction x using DirectSum.induction_on with
      | zero => simp
      | of p v =>
        simp only [toHom, invHom, DirectSum.toAddMonoid_of]
        rw [dite_eq_left p.2.1]
      | add x₁ x₂ hx₁ hx₂ =>
        rw [map_add, map_add, hx₁, hx₂]
    right_inv := fun y ↦ by
      classical
      change toHom (invHom y) = y
      induction y using DirectSum.induction_on with
      | zero => simp
      | of p v =>
        simp only [invHom, DirectSum.toAddMonoid_of]
        by_cases hp : p ∈ TauCeti.NumberField.ramifiedSupport F K
        · rw [dite_eq_left hp]
          simp [toHom]
        · rw [dite_eq_right hp, AddMonoidHom.zero_apply, map_zero]
          have he1 : p.asIdeal.ramificationIdxIn (𝓞 K) = 1 :=
            ramificationIdxIn_eq_one_of_notMem_ramifiedSupport F K hp
          have hsub : Subsingleton (ZMod (p.asIdeal.ramificationIdxIn (𝓞 K))) := by
            rw [he1]
            infer_instance
          rw [Subsingleton.elim v 0, map_zero]
      | add y₁ y₂ hy₁ hy₂ =>
        rw [map_add, map_add, hy₁, hy₂] }

end Cokernel

/-! ### Section 4: Remarks 1.6 and 2.8 — Capitulation Range inside Relative Pólya Groups -/

section CapitulationInPolya

variable (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

/-- Remark 1.6 (`main.tex:206`): For a finite Galois extension $K/F$ of number fields,
$\epsilon_{K/F}(\mathrm{Cl}(F)) \le \mathrm{Po}(K/F)$. -/
theorem capitulationMap_range_le_relPolyaGroup :
    (capitulationMap F K).range ≤ relPolyaGroup F K := by
  rintro c ⟨c₀, rfl⟩
  refine ClassGroup.induction F (fun I ↦ ?_) c₀
  rw [capitulationMap_mk]
  have hI : I = ∏ᶠ p : HeightOneSpectrum (𝓞 F),
      p.unitOfPrime F ^ FractionalIdeal.count F p (I : FractionalIdeal (𝓞 F)⁰ F) :=
    FractionalIdeal.finprod_unitOfPrime_zpow_count I
  have hfin : (Function.mulSupport fun p : HeightOneSpectrum (𝓞 F) ↦
      p.unitOfPrime F ^ FractionalIdeal.count F p (I : FractionalIdeal (𝓞 F)⁰ F)).Finite :=
    FractionalIdeal.hasFiniteMulSupport_zpow_count
      (I : FractionalIdeal (𝓞 F)⁰ F) (fun p ↦ p.unitOfPrime F)
  have hI_prod : I = ∏ p ∈ hfin.toFinset,
      p.unitOfPrime F ^ FractionalIdeal.count F p (I : FractionalIdeal (𝓞 F)⁰ F) := by
    conv_lhs => rw [hI]
    exact finprod_eq_finsetProd_of_mulSupport_subset _ fun _ h ↦ hfin.mem_toFinset.mpr h
  rw [hI_prod, map_prod, map_prod]
  refine Subgroup.prod_mem _ fun p _ ↦ ?_
  rw [map_zpow, map_zpow, extendedHom_unitOfPrime_eq_pow_relOstrowskiIdeal, map_pow]
  refine Subgroup.zpow_mem _ (Subgroup.pow_mem _ ?_ _) _
  exact mk_relOstrowskiIdeal_mem_relPolyaGroup F K p
    (Nat.one_le_iff_ne_zero.mpr (Ideal.inertiaDegIn_ne_zero (K ≃ₐ[F] K) (p := p.asIdeal)))

/-- Remark 2.8 (`main.tex:402-405`): For a finite Galois extension $K/F$ of number fields and
any finite set of places $S$, $\epsilon_{K/F,S}(\mathrm{Cl}(F)_S) \le \mathrm{Po}(K/F)_S$. -/
theorem sCapitulationHom_range_le_sRelPolyaGroup (S : Finset (Place F)) :
    (sCapitulationHom F K S).range ≤ sRelPolyaGroup F K S := by
  rintro c ⟨c₀, rfl⟩
  obtain ⟨d₀, rfl⟩ := IsDedekindDomain.integer_extendedHom_surjective F
    (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))) c₀
  have hcomp := DFunLike.congr_fun (sCapitulationHom_comp_extendedHom F K S) d₀
  simp only [MonoidHom.comp_apply] at hcomp
  rw [hcomp]
  have hd : capitulationMap F K d₀ ∈ relPolyaGroup F K :=
    capitulationMap_range_le_relPolyaGroup F K ⟨d₀, rfl⟩
  have hle : relPolyaGroup F K ≤
      (sRelPolyaGroup F K S).comap (ClassGroup.extendedHom (𝓞 K) ↥(sIntegersAbove F K S)) := by
    rw [relPolyaGroup_le_iff]
    intro p f hf
    rw [Subgroup.mem_comap, ← classGroup_mk_sRelOstrowskiIdeal]
    by_cases hp : Sum.inl p ∉ S
    · exact mk_sRelOstrowskiIdeal_mem_sRelPolyaGroup F K S hp hf
    · have hp_in : Sum.inl p ∈ S := not_not.mp hp
      have hs1 : sRelOstrowskiIdeal F K S p f = 1 := by
        apply FractionalIdeal.units_ext_count
        intro Q
        rw [Units.val_one, FractionalIdeal.count_one, sRelOstrowskiIdeal_def]
        change FractionalIdeal.count K Q (FractionalIdeal.extendedHom K ↥(sIntegersAbove F K S)
          (relOstrowskiIdeal F K p f : FractionalIdeal (𝓞 K)⁰ K)) = 0
        rw [count_extendedHom_sIntegers, count_relOstrowskiIdeal]
        split_ifs with hnorm
        · exfalso
          have hunder : (IsDedekindDomain.integerPrimeUnder K _ Q).under (𝓞 F) = p :=
            under_eq_of_relNorm_eq_pow F K p _ hnorm
          have hnot : IsDedekindDomain.integerPrimeUnder K
              (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
                (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F)))) Q ∉
              HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
                (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))) :=
            IsDedekindDomain.integerPrimeUnder_notMem K _ Q
          rw [HeightOneSpectrum.mem_primesAbove_iff, hunder] at hnot
          exact hnot ((mem_finitePlaces_iff F).mpr hp_in)
        · rfl
      rw [hs1, map_one]
      exact Subgroup.one_mem _
  exact hle hd

/-- The restricted $S$-capitulation homomorphism
$\epsilon'_{K/F,S} : \mathrm{Cl}(F)_S \to^* \mathrm{Po}(K/F)_S$ (`main.tex:411-413`). -/
noncomputable def sCapitulationMapPrime (S : Finset (Place F)) :
    sClassGroup F S →* ↥(sRelPolyaGroup F K S) :=
  (sCapitulationHom F K S).codRestrict (sRelPolyaGroup F K S)
    fun c ↦ sCapitulationHom_range_le_sRelPolyaGroup F K S ⟨c, rfl⟩

@[simp]
theorem coe_sCapitulationMapPrime_apply (S : Finset (Place F)) (c : sClassGroup F S) :
    (sCapitulationMapPrime F K S c : sClassGroupAbove F K S) = sCapitulationHom F K S c := by
  simp only [sCapitulationMapPrime, MonoidHom.codRestrict_apply]

theorem ker_sCapitulationMapPrime (S : Finset (Place F)) :
    (sCapitulationMapPrime F K S).ker = (sCapitulationMap F K S).ker := by
  ext c
  simp only [MonoidHom.mem_ker, ← Subtype.coe_inj, coe_sCapitulationMapPrime_apply,
    coe_sCapitulationMap_apply, OneMemClass.coe_one]

/-- Remark 2.8 (`main.tex:415-417`):
$\mathrm{Ost}(K/F)_S \simeq^* \mathrm{Coker}(\epsilon'_{K/F,S})$. -/
noncomputable def sOstrowskiQuotientEquivCokerPrime (S : Finset (Place F)) :
    sOstrowskiQuotient F K S ≃*
      (↥(sRelPolyaGroup F K S) ⧸ (sCapitulationMapPrime F K S).range) :=
  QuotientGroup.quotientMulEquivOfEq <| by
    ext x
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_range, MonoidHom.mem_range]
    refine exists_congr fun c ↦ ?_
    rw [← Subtype.coe_inj, coe_sCapitulationMapPrime_apply, eq_comm]

/-- The restricted capitulation homomorphism
$\epsilon'_{K/F} : \mathrm{Cl}(F) \to^* \mathrm{Po}(K/F)$ at $S = S_\infty$. -/
noncomputable def capitulationMapPrime :
    ClassGroup (𝓞 F) →* ↥(relPolyaGroup F K) :=
  (capitulationMap F K).codRestrict (relPolyaGroup F K)
    fun c ↦ capitulationMap_range_le_relPolyaGroup F K ⟨c, rfl⟩

@[simp]
theorem coe_capitulationMapPrime_apply (c : ClassGroup (𝓞 F)) :
    (capitulationMapPrime F K c : ClassGroup (𝓞 K)) = capitulationMap F K c := by
  simp only [capitulationMapPrime, MonoidHom.codRestrict_apply]

theorem ker_capitulationMapPrime :
    (capitulationMapPrime F K).ker = (capitulationMap F K).ker := by
  ext c
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← Subtype.coe_inj, coe_capitulationMapPrime_apply,
    OneMemClass.coe_one]

/-- Canonical identification of $\mathrm{Ost}(K/F)$ with
$\mathrm{Po}(K/F) / (\mathrm{Po}(K/F) \cap \epsilon_{K/F}(\mathrm{Cl}(F)))$. -/
noncomputable def ostrowskiQuotientEquivRelPolyaQuot :
    ostrowskiQuotient F K ≃*
      (↥(relPolyaGroup F K) ⧸
        ((capitulationMap F K).range.subgroupOf (relPolyaGroup F K))) :=
  MulEquiv.refl _

/-- Identification of $\mathrm{Ost}(K/F)$ with $\mathrm{Coker}(\epsilon'_{K/F})$
at $S = S_\infty$. -/
noncomputable def ostrowskiQuotientEquivCokerPrime :
    ostrowskiQuotient F K ≃*
      (↥(relPolyaGroup F K) ⧸ (capitulationMapPrime F K).range) :=
  QuotientGroup.quotientMulEquivOfEq <| by
    ext x
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_range, MonoidHom.mem_range]
    refine exists_congr fun c ↦ ?_
    rw [← Subtype.coe_inj, coe_capitulationMapPrime_apply, eq_comm]

end CapitulationInPolya

end Papers.arxiv_2312_09362
