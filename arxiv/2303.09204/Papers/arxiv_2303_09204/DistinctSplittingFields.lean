module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Kenison, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "The Membership Problem for Hypergeometric Sequences with
   Quadratic Parameters", arXiv:2303.09204, https://arxiv.org/abs/2303.09204. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09204.Defs
public import Papers.arxiv_2303_09204.Computability
public import Papers.arxiv_2303_09204.StandardForm
public import Papers.arxiv_2303_09204.HenselMoll
public import Papers.arxiv_2303_09204.PAsymmetry
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.Galois.Basic
import TauCeti.NumberTheory.Chebotarev.Density.SplitsCompletely
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.Tactic

/-!
# Bauer's Theorem and Distinct Splitting Fields (Section 4)

This module formalizes Theorem 10 (`theo-split-prime`, Bauer's Theorem) and Theorem 11
(`theo-distinctsplit`) of Section 4 (`main.tex:656-683`) of
Kenison, Nosan, Shirmohammadi, and Worrell (`arXiv:2303.09204`), building on `PAsymmetry.lean`.

## Main definitions and results

- `Papers.arxiv_2303_09204.splittingPrimes`: set `Spl(K)` of rational primes totally splitting
  in a number field `K`.
- `Papers.arxiv_2303_09204.theo_split_prime`: Theorem 10 (`main.tex:663-667`, Bauer's Theorem).
- `Papers.arxiv_2303_09204.theo_distinctsplit`: Theorem 11 (`main.tex:670-674`).
-/

namespace Papers.arxiv_2303_09204

open Polynomial NumberField
open scoped symmDiff

public section

/-! ### Part 2: Bauer's Theorem (`theo-split-prime`, Theorem 10) -/

/-- The set `Spl(K)` of rational primes `p` that split completely in the ring of integers `𝓞 K`
of a finite extension `K` of `ℚ` inside `AlgebraicClosure ℚ` (`main.tex:656-660`). -/
def splittingPrimes (K : IntermediateField ℚ (AlgebraicClosure ℚ)) : Set ℕ :=
  {p : ℕ | p.Prime ∧ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = Module.finrank ℚ K}

private lemma primesOver_asIdeal_eq_span_absNorm {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal.primesOver (𝓞 K) =
      (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}).primesOver (𝓞 K) := by
  ext Q
  simp only [Ideal.primesOver, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hQp, hlo⟩
    exact ⟨hQp, Rat.HeightOneSpectrum.liesOver_span_absNorm v Q⟩
  · rintro ⟨hQp, hlo⟩
    refine ⟨hQp, ⟨?_⟩⟩
    rw [Ideal.under_ringOfIntegers_rat_eq_map, ← hlo.over,
      Ideal.map_span, Set.image_singleton, map_natCast,
      Rat.RingOfIntegers.ideal_span_absNorm_eq_self]

/-- **Theorem 10 (`theo-split-prime`, Bauer's Theorem, `main.tex:663-667`)**: let `K` and `L` be
Galois extensions of `ℚ` (as subfields of `AlgebraicClosure ℚ`) with `K ≠ L`. Then `Spl(K)` and
`Spl(L)` differ in infinitely many rational primes. -/
theorem theo_split_prime (K L : IntermediateField ℚ (AlgebraicClosure ℚ))
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ L]
    [IsGalois ℚ K] [IsGalois ℚ L] (hne : K ≠ L) :
    (splittingPrimes K ∆ splittingPrimes L).Infinite := by
  set M : IntermediateField ℚ (AlgebraicClosure ℚ) := K ⊔ L
  have : FiniteDimensional ℚ M := by
    change FiniteDimensional ℚ ↥(K ⊔ L)
    exact IntermediateField.finiteDimensional_sup K L
  have : IsGalois ℚ M := by
    have : Normal ℚ M := by
      change Normal ℚ ↥(K ⊔ L)
      infer_instance
    exact ⟨⟩
  have : NumberField K := NumberField.mk
  have : NumberField L := NumberField.mk
  have : NumberField M := NumberField.mk
  -- Realize `K` and `L` as intermediate fields of `M / ℚ`.
  let ιK : K →ₐ[ℚ] M := IntermediateField.inclusion (le_sup_left : K ≤ M)
  let ιL : L →ₐ[ℚ] M := IntermediateField.inclusion (le_sup_right : L ≤ M)
  set E₁ : IntermediateField ℚ M := ιK.fieldRange
  set E₂ : IntermediateField ℚ M := ιL.fieldRange
  have hE₁_equiv : K ≃ₐ[ℚ] E₁ := AlgEquiv.ofInjectiveField ιK
  have hE₂_equiv : L ≃ₐ[ℚ] E₂ := AlgEquiv.ofInjectiveField ιL
  have hsup_top : E₁ ⊔ E₂ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hle : K ⊔ L ≤ (E₁ ⊔ E₂).map M.val := sup_le
      (fun z hz ↦ ⟨⟨z, (le_sup_left : K ≤ K ⊔ L) hz⟩,
        (le_sup_left : E₁ ≤ E₁ ⊔ E₂) ⟨⟨z, hz⟩, rfl⟩, rfl⟩)
      (fun z hz ↦ ⟨⟨z, (le_sup_right : L ≤ K ⊔ L) hz⟩,
        (le_sup_right : E₂ ≤ E₁ ⊔ E₂) ⟨⟨z, hz⟩, rfl⟩, rfl⟩)
    rcases hle x.2 with ⟨y, hy, hyx⟩
    have hxy : y = x := Subtype.ext hyx
    rwa [← hxy]
  -- Normal closures of `E₁`, `E₂` in `M` equal `E₁`, `E₂` since `K, L` are Galois.
  have : Normal ℚ E₁ := Normal.of_algEquiv hE₁_equiv
  have : Normal ℚ E₂ := Normal.of_algEquiv hE₂_equiv
  have : Normal ℚ ↥(E₁ ⊔ E₂) := by
    rw [hsup_top]
    exact Normal.of_algEquiv (IntermediateField.topEquiv (F := ℚ) (E := M)).symm
  have hnc1 : IntermediateField.normalClosure ℚ E₁ M = E₁ :=
    IntermediateField.normalClosure_of_normal E₁
  have hnc2 : IntermediateField.normalClosure ℚ E₂ M = E₂ :=
    IntermediateField.normalClosure_of_normal E₂
  have hncM : IntermediateField.normalClosure ℚ ↥(E₁ ⊔ E₂) M = E₁ ⊔ E₂ :=
    IntermediateField.normalClosure_of_normal (E₁ ⊔ E₂)
  have hfr_nc1 : Module.finrank ℚ ↥(IntermediateField.normalClosure ℚ ↥E₁ ↥M) =
      Module.finrank ℚ ↥E₁ :=
    congrArg (fun F : IntermediateField ℚ M ↦ Module.finrank ℚ F) hnc1
  have hfr_nc2 : Module.finrank ℚ ↥(IntermediateField.normalClosure ℚ ↥E₂ ↥M) =
      Module.finrank ℚ ↥E₂ :=
    congrArg (fun F : IntermediateField ℚ M ↦ Module.finrank ℚ F) hnc2
  have hfr_ncM : Module.finrank ℚ ↥(IntermediateField.normalClosure ℚ ↥(E₁ ⊔ E₂) ↥M) =
      Module.finrank ℚ ↥(E₁ ⊔ E₂) :=
    congrArg (fun F : IntermediateField ℚ M ↦ Module.finrank ℚ F) hncM
  -- Dirichlet densities on `HeightOneSpectrum (𝓞 ℚ)`.
  set S₁ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :=
    {v | (v.asIdeal.primesOver (𝓞 E₁)).ncard = Module.finrank ℚ E₁}
  set S₂ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :=
    {v | (v.asIdeal.primesOver (𝓞 E₂)).ncard = Module.finrank ℚ E₂}
  set S₁₂ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :=
    {v | (v.asIdeal.primesOver (𝓞 ↥(E₁ ⊔ E₂))).ncard = Module.finrank ℚ ↥(E₁ ⊔ E₂)}
  have hd1 : S₁.HasDirichletDensity (1 / (Module.finrank ℚ E₁ : ℝ)) := by
    simpa [S₁, hfr_nc1, one_div] using
      NumberField.Chebotarev.hasDirichletDensity_setOf_ncard_primesOver_eq_finrank (K := ℚ) (M :=
        M) E₁
  have hd2 : S₂.HasDirichletDensity (1 / (Module.finrank ℚ E₂ : ℝ)) := by
    simpa [S₂, hfr_nc2, one_div] using
      NumberField.Chebotarev.hasDirichletDensity_setOf_ncard_primesOver_eq_finrank (K := ℚ) (M :=
        M) E₂
  have hd12 : S₁₂.HasDirichletDensity (1 / (Module.finrank ℚ ↥(E₁ ⊔ E₂) : ℝ)) := by
    simpa [S₁₂, hfr_ncM, one_div] using
      NumberField.Chebotarev.hasDirichletDensity_setOf_ncard_primesOver_eq_finrank (K := ℚ) (M := M)
        (E₁ ⊔ E₂)
  have hS12_eq : S₁₂ = S₁ ∩ S₂ := by
    ext v
    have : v.asIdeal.IsPrime := v.isPrime
    exact Ideal.ncard_primesOver_sup_eq_finrank_iff v.asIdeal E₁ E₂
  -- Compare `S₁, S₂` with `splittingPrimes K, splittingPrimes L` via `Ideal.absNorm`.
  have hS_equiv : ∀ (F : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ F]
      (E : IntermediateField ℚ M) (e : F ≃ₐ[ℚ] E)
      (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)),
      ((v.asIdeal.primesOver (𝓞 E)).ncard = Module.finrank ℚ E) ↔
        Ideal.absNorm v.asIdeal ∈ splittingPrimes F := by
    intro F _ E e v
    have : NumberField F := NumberField.mk
    have hp : (Ideal.absNorm v.asIdeal).Prime := by
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal]; exact Rat.HeightOneSpectrum.prime_natGenerator v
    have hfr : Module.finrank ℚ F = Module.finrank ℚ E := e.toLinearEquiv.finrank_eq
    have heq_ring : 𝓞 F ≃+* 𝓞 E := NumberField.RingOfIntegers.mapRingEquiv e
    have hcard : (v.asIdeal.primesOver (𝓞 E)).ncard =
        ((Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}).primesOver (𝓞 F)).ncard := by
      rw [primesOver_asIdeal_eq_span_absNorm]
      refine Set.ncard_congr (fun Q _ ↦ Q.comap heq_ring.toRingHom) ?_ ?_ ?_
      · intro Q ⟨hQp, hlo⟩
        refine ⟨hQp.comap _, ⟨?_⟩⟩
        rw [Ideal.under_def, Ideal.comap_comap]
        have hcomp : heq_ring.toRingHom.comp (algebraMap ℤ (𝓞 F)) = algebraMap ℤ (𝓞 E) :=
          RingHom.ext_int _ _
        rw [hcomp, ← Ideal.under_def, ← hlo.over]
      · intro Q₁ _ Q₂ _ heq
        exact Ideal.comap_injective_of_surjective heq_ring.toRingHom heq_ring.surjective heq
      · intro P ⟨hPp, hlo⟩
        refine ⟨P.comap heq_ring.symm.toRingHom, ⟨hPp.comap _, ⟨?_⟩⟩, ?_⟩
        · rw [Ideal.under_def, Ideal.comap_comap]
          have hcomp : heq_ring.symm.toRingHom.comp (algebraMap ℤ (𝓞 E)) = algebraMap ℤ (𝓞 F) :=
            RingHom.ext_int _ _
          rw [hcomp, ← Ideal.under_def, ← hlo.over]
        · ext x; simp
    simp only [splittingPrimes, Set.mem_ofPred_eq, hp, true_and, hcard, hfr]
  have hS1_iff : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
      v ∈ S₁ ↔ Ideal.absNorm v.asIdeal ∈ splittingPrimes K := fun v ↦
    hS_equiv K E₁ hE₁_equiv v
  have hS2_iff : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
      v ∈ S₂ ↔ Ideal.absNorm v.asIdeal ∈ splittingPrimes L := fun v ↦
    hS_equiv L E₂ hE₂_equiv v
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have hSdiff_fin : (S₁ ∆ S₂).Finite := by
    refine hfin.preimage (Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn) |>.subset ?_
    intro v hv
    simp only [Set.mem_preimage, Set.mem_symmDiff, ← hS1_iff, ← hS2_iff]
    exact hv
  have hS1_12 : (S₁ ∆ S₁₂).Finite := hSdiff_fin.subset (by
    rw [hS12_eq]; intro v hv; simp only [Set.mem_symmDiff, Set.mem_inter_iff] at hv ⊢; tauto)
  have hS2_12 : (S₂ ∆ S₁₂).Finite := hSdiff_fin.subset (by
    rw [hS12_eq]; intro v hv; simp only [Set.mem_symmDiff, Set.mem_inter_iff] at hv ⊢; tauto)
  have hd1' : S₁₂.HasDirichletDensity (1 / (Module.finrank ℚ E₁ : ℝ)) :=
    hd1.of_finite_symmDiff (by rwa [symmDiff_comm])
  have hd2' : S₁₂.HasDirichletDensity (1 / (Module.finrank ℚ E₂ : ℝ)) :=
    hd2.of_finite_symmDiff (by rwa [symmDiff_comm])
  have heq1 : (1 / (Module.finrank ℚ E₁ : ℝ)) = 1 / (Module.finrank ℚ ↥(E₁ ⊔ E₂) : ℝ) :=
    hd1'.unique hd12
  have heq2 : (1 / (Module.finrank ℚ E₂ : ℝ)) = 1 / (Module.finrank ℚ ↥(E₁ ⊔ E₂) : ℝ) :=
    hd2'.unique hd12
  have hfr1 : Module.finrank ℚ E₁ = Module.finrank ℚ ↥(E₁ ⊔ E₂) := by
    have h1 : (Module.finrank ℚ E₁ : ℝ) = (Module.finrank ℚ ↥(E₁ ⊔ E₂) : ℝ) := by
      simpa only [one_div, inv_inj] using heq1
    exact_mod_cast h1
  have hfr2 : Module.finrank ℚ E₂ = Module.finrank ℚ ↥(E₁ ⊔ E₂) := by
    have h2 : (Module.finrank ℚ E₂ : ℝ) = (Module.finrank ℚ ↥(E₁ ⊔ E₂) : ℝ) := by
      simpa only [one_div, inv_inj] using heq2
    exact_mod_cast h2
  have hE1_top : E₁ = ⊤ := by
    have hle : E₁ ≤ E₁ ⊔ E₂ := le_sup_left
    have heq_sub : E₁.toSubmodule = (E₁ ⊔ E₂).toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq hle hfr1
    have hE1_eq : E₁ = E₁ ⊔ E₂ :=
      IntermediateField.ext fun x ↦ SetLike.ext_iff.mp heq_sub x
    rw [hE1_eq, hsup_top]
  have hE2_top : E₂ = ⊤ := by
    have hle : E₂ ≤ E₁ ⊔ E₂ := le_sup_right
    have heq_sub : E₂.toSubmodule = (E₁ ⊔ E₂).toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq hle hfr2
    have hE2_eq : E₂ = E₁ ⊔ E₂ :=
      IntermediateField.ext fun x ↦ SetLike.ext_iff.mp heq_sub x
    rw [hE2_eq, hsup_top]
  apply hne
  apply le_antisymm
  · intro x hx
    have hxM : (⟨x, (le_sup_left : K ≤ K ⊔ L) hx⟩ : M) ∈ E₂ := by rw [hE2_top]; trivial
    rcases hxM with ⟨y, hy⟩
    have hxy : y.1 = x := congr_arg Subtype.val hy
    rw [← hxy]; exact y.2
  · intro x hx
    have hxM : (⟨x, (le_sup_right : L ≤ K ⊔ L) hx⟩ : M) ∈ E₁ := by rw [hE1_top]; trivial
    rcases hxM with ⟨y, hy⟩
    have hxy : y.1 = x := congr_arg Subtype.val hy
    rw [← hxy]; exact y.2

/-! ### Part 3: Splitting Field to `p`-Asymmetry Bridge & Theorem 11 (`theo-distinctsplit`) -/

private lemma polySplittingField_isSplittingField {f : ℤ[X]} (_hf : f ≠ 0) :
    (f.map (Int.castRingHom ℚ)).IsSplittingField ℚ (polySplittingField f) := by
  have hsplits : ((f.map (Int.castRingHom ℚ)).map
      (algebraMap ℚ (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
  have hroot : (f.map (Int.castRingHom ℚ)).rootSet (AlgebraicClosure ℚ) =
      (f.map (Int.castRingHom (AlgebraicClosure ℚ))).rootSet (AlgebraicClosure ℚ) := by
    have hmap : (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ (AlgebraicClosure ℚ)) =
        f.map (Int.castRingHom (AlgebraicClosure ℚ)) := by
      rw [Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ (AlgebraicClosure ℚ)).comp
        (Int.castRingHom ℚ)) (Int.castRingHom (AlgebraicClosure ℚ))]
    simp only [Polynomial.rootSet, Polynomial.aroots_def, hmap, Algebra.algebraMap_self,
      Polynomial.map_id]
  rw [polySplittingField_eq_adjoin, ← hroot]
  exact IntermediateField.adjoin_rootSet_isSplittingField hsplits

private lemma polySplittingField_finiteDimensional {f : ℤ[X]} (hf : f ≠ 0) :
    FiniteDimensional ℚ (polySplittingField f) := by
  have := polySplittingField_isSplittingField hf
  exact Polynomial.IsSplittingField.finiteDimensional (polySplittingField f)
    (f.map (Int.castRingHom ℚ))

private lemma polySplittingField_isGalois {f : ℤ[X]} (hf : f ≠ 0) :
    IsGalois ℚ (polySplittingField f) := by
  have := polySplittingField_isSplittingField hf
  have : Normal ℚ (polySplittingField f) :=
    Normal.of_isSplittingField (f.map (Int.castRingHom ℚ))
  exact ⟨⟩

private lemma isIntegral_leadingCoeff_mul_root {h : ℤ[X]} (hh : h ≠ 0)
    {K : Type*} [Field K] [CharZero K] {α : K}
    (hα : (h.map (Int.castRingHom K)).eval α = 0) :
    IsIntegral ℤ ((h.leadingCoeff : K) * α) := by
  by_cases hd0 : h.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hh hα
    simp only [Polynomial.map_C, Polynomial.eval_C, Int.coe_castRingHom] at hα
    have h0 : h.coeff 0 = 0 := Int.cast_eq_zero.mp hα
    exact absurd (by simp [h0]) hh
  · set d := h.natDegree
    set c := h.leadingCoeff
    set P : ℤ[X] := X ^ d + ∑ i ∈ Finset.range d, C (h.coeff i * c ^ (d - 1 - i)) * X ^ i
    have hP_monic : P.Monic := by
      have hdeg_sum : (∑ i ∈ Finset.range d, C (h.coeff i * c ^ (d - 1 - i)) * X ^ i).degree <
          (X ^ d : ℤ[X]).degree := by
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i hi ↦ ?_
        refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le i _) ?_
        exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)
      exact (Polynomial.monic_X_pow d).add_of_left hdeg_sum
    refine ⟨P, hP_monic, ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, ← Polynomial.coe_eval₂RingHom, map_sum]
    have hterm : ∀ i ∈ Finset.range d,
        Polynomial.eval₂RingHom (algebraMap ℤ K) ((c : K) * α)
          (C (h.coeff i * c ^ (d - 1 - i)) * X ^ i) =
        (c : K) ^ (d - 1) * ((h.coeff i : K) * α ^ i) := by
      intro i hi
      have hi_lt : i < d := Finset.mem_range.mp hi
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow]
      simp only [eq_intCast, Int.cast_mul, Int.cast_pow, mul_pow]
      have hexp : d - 1 - i + i = d - 1 := by omega
      calc (h.coeff i : K) * (c : K) ^ (d - 1 - i) * ((c : K) ^ i * α ^ i)
          = ((c : K) ^ (d - 1 - i) * (c : K) ^ i) * ((h.coeff i : K) * α ^ i) := by ring
        _ = (c : K) ^ (d - 1) * ((h.coeff i : K) * α ^ i) := by rw [← pow_add, hexp]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hlead_term : ((c : K) * α) ^ d = (c : K) ^ (d - 1) * ((h.coeff d : K) * α ^ d) := by
      rw [mul_pow]
      have hexp : d - 1 + 1 = d := by omega
      change (c : K) ^ d * α ^ d = (c : K) ^ (d - 1) * ((c : K) * α ^ d)
      calc (c : K) ^ d * α ^ d = (c : K) ^ (d - 1 + 1) * α ^ d := by rw [hexp]
        _ = (c : K) ^ (d - 1) * ((c : K) * α ^ d) := by rw [pow_succ]; ring
    rw [hlead_term, ← mul_add]
    have heval_sum : (h.map (Int.castRingHom K)).eval α =
        (h.coeff d : K) * α ^ d + ∑ i ∈ Finset.range d, (h.coeff i : K) * α ^ i := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm]
      simp [d]
    rw [← heval_sum, hα, mul_zero]

private lemma exists_denom_mem_adjoin_int_of_mem_adjoin_rat {K : Type*} [Field K] [CharZero K]
    {S : Set (𝓞 K)} (x : 𝓞 K) (hx : (x : K) ∈ Algebra.adjoin ℚ ((Subtype.val '' S) : Set K)) :
    ∃ D : ℕ, 0 < D ∧ (D : 𝓞 K) * x ∈ Algebra.adjoin ℤ S := by
  have h1 : ∀ y : K, y ∈ Algebra.adjoin ℚ ((Subtype.val '' S) : Set K) →
      ∃ D : ℕ, 0 < D ∧ ∃ z ∈ Algebra.adjoin ℤ S, (D : K) * y = (z : K) := by
    intro y hy
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨1, Nat.one_pos, s, Algebra.subset_adjoin hs, by rw [Nat.cast_one, one_mul]; rfl⟩
    · intro r
      refine ⟨r.den, r.pos, (r.num : 𝓞 K), Subalgebra.intCast_mem _ r.num, ?_⟩
      have hr : (r.den : ℚ) * r = (r.num : ℚ) := by
        have := Rat.mul_den_eq_num r; linarith
      have hrK : (r.den : K) * (algebraMap ℚ K r) = (r.num : K) := by
        rw [← map_natCast (algebraMap ℚ K), ← map_mul, hr, map_intCast]
      simpa using hrK
    · rintro y₁ y₂ _ _ ⟨D₁, hD₁, z₁, hz₁, heq₁⟩ ⟨D₂, hD₂, z₂, hz₂, heq₂⟩
      refine ⟨D₁ * D₂, Nat.mul_pos hD₁ hD₂, (D₂ : 𝓞 K) * z₁ + (D₁ : 𝓞 K) * z₂,
        Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ D₂) hz₁)
          (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ D₁) hz₂), ?_⟩
      push_cast
      calc (D₁ : K) * (D₂ : K) * (y₁ + y₂)
          = (D₂ : K) * ((D₁ : K) * y₁) + (D₁ : K) * ((D₂ : K) * y₂) := by ring
        _ = (D₂ : K) * (z₁ : K) + (D₁ : K) * (z₂ : K) := by rw [heq₁, heq₂]
    · rintro y₁ y₂ _ _ ⟨D₁, hD₁, z₁, hz₁, heq₁⟩ ⟨D₂, hD₂, z₂, hz₂, heq₂⟩
      refine ⟨D₁ * D₂, Nat.mul_pos hD₁ hD₂, z₁ * z₂, Subalgebra.mul_mem _ hz₁ hz₂, ?_⟩
      push_cast
      calc (D₁ : K) * (D₂ : K) * (y₁ * y₂)
          = ((D₁ : K) * y₁) * ((D₂ : K) * y₂) := by ring
        _ = (z₁ : K) * (z₂ : K) := by rw [heq₁, heq₂]
  obtain ⟨D, hD, z, hz, heq⟩ := h1 (x : K) hx
  refine ⟨D, hD, ?_⟩
  have hxz : (D : 𝓞 K) * x = z := Subtype.ext heq
  rwa [hxz]

private lemma finite_symmDiff_splittingPrimes_fullRoots {h : ℤ[X]} (hh : h ≠ 0) :
    (splittingPrimes (polySplittingField h) ∆
      {p : ℕ | p.Prime ∧ numRootsMod h p = h.natDegree}).Finite := by
  set K := polySplittingField h
  have : FiniteDimensional ℚ K := polySplittingField_finiteDimensional hh
  have : IsGalois ℚ K := polySplittingField_isGalois hh
  have : NumberField K := NumberField.mk
  have : (h.map (Int.castRingHom ℚ)).IsSplittingField ℚ K :=
    polySplittingField_isSplittingField hh
  set c : ℤ := h.leadingCoeff
  have hc_ne : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh
  have hc_K : (c : K) ≠ 0 := Int.cast_ne_zero.mpr hc_ne
  -- Roots of `h` in `K` and their integral multiples `c * α ∈ 𝓞 K`.
  have hsplitsK : (h.map (Int.castRingHom K)).Splits := by
    have hs := Polynomial.IsSplittingField.splits K (h.map (Int.castRingHom ℚ))
    rw [Polynomial.map_map] at hs
    have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K :=
      RingHom.ext_int _ _
    rwa [hcomp] at hs
  set R_mult : Multiset K := (h.map (Int.castRingHom K)).roots
  have hR_card : R_mult.card = h.natDegree := by
    have hdeg : (h.map (Int.castRingHom K)).natDegree = h.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
    rw [← hdeg]
    exact Polynomial.Splits.natDegree_eq_card_roots hsplitsK |>.symm
  have hprod_K : h.map (Int.castRingHom K) =
      C (c : K) * (R_mult.map (fun α ↦ X - C α)).prod := by
    have hlc : (h.map (Int.castRingHom K)).leadingCoeff = (c : K) := by
      rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]; rfl
    simpa [hlc, R_mult] using Polynomial.Splits.eq_prod_roots hsplitsK
  -- Build the finite set `S_roots ⊆ 𝓞 K` of scaled roots `c * α`.
  have hhK : h.map (Int.castRingHom K) ≠ 0 := fun h0 ↦
    hh (Polynomial.map_injective (Int.castRingHom K) Int.cast_injective (by simpa using h0))
  have hint_root : ∀ α ∈ R_mult, IsIntegral ℤ ((c : K) * α) := fun α hα ↦
    isIntegral_leadingCoeff_mul_root hh ((Polynomial.mem_roots hhK).mp hα)
  set S_roots : Set (𝓞 K) := {x : 𝓞 K | ∃ α ∈ R_mult, (x : K) = (c : K) * α}
  have hS_gen : Algebra.adjoin ℚ ((Subtype.val '' S_roots) : Set K) = ⊤ := by
    rw [eq_top_iff]
    have hK_gen := Polynomial.IsSplittingField.adjoin_rootSet (K := ℚ) (L := K)
      (f := h.map (Int.castRingHom ℚ))
    have hsub : (h.map (Int.castRingHom ℚ)).rootSet K ⊆
        (Algebra.adjoin ℚ ((Subtype.val '' S_roots) : Set K) : Set K) := by
      intro α hα
      have hα_mem : α ∈ R_mult := by
        rw [Polynomial.mem_rootSet] at hα
        rw [Polynomial.mem_roots hhK, Polynomial.IsRoot.def, Polynomial.eval_map]
        have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K :=
          RingHom.ext_int _ _
        have h2 := hα.2
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp] at h2
        exact h2
      let x : 𝓞 K := ⟨(c : K) * α, hint_root α hα_mem⟩
      have hx_mem : (x : K) ∈ Algebra.adjoin ℚ ((Subtype.val '' S_roots) : Set K) :=
        Algebra.subset_adjoin ⟨x, ⟨α, hα_mem, rfl⟩, rfl⟩
      have hc_inv : ((c : ℚ)⁻¹ : K) ∈ Algebra.adjoin ℚ ((Subtype.val '' S_roots) : Set K) := by
        simpa using Subalgebra.algebraMap_mem (Algebra.adjoin ℚ ((Subtype.val '' S_roots) : Set K))
          (c : ℚ)⁻¹
      have hmul := Subalgebra.mul_mem _ hc_inv hx_mem
      have heq : ((c : ℚ)⁻¹ : K) * (x : K) = α := by
        change ((c : K)⁻¹) * ((c : K) * α) = α
        field_simp [hc_K]
      rwa [heq] at hmul
    intro y _
    have hy : y ∈ Algebra.adjoin ℚ ((h.map (Int.castRingHom ℚ)).rootSet K) := by
      rw [hK_gen]; trivial
    exact Algebra.adjoin_le hsub hy
  -- Find a common denominator `D > 0` such that `D • 𝓞 K ⊆ ℤ[S_roots]`.
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := ℤ) (M := 𝓞 K)
  have hG_den : ∀ g ∈ G, ∃ D : ℕ, 0 < D ∧ (D : 𝓞 K) * g ∈ Algebra.adjoin ℤ S_roots := by
    intro g _
    exact exists_denom_mem_adjoin_int_of_mem_adjoin_rat g (by rw [hS_gen]; trivial)
  choose Dg hDg_pos hDg_mem using hG_den
  set D : ℕ := ∏ g ∈ G.attach, Dg g.1 g.2
  have hD_pos : 0 < D := Finset.prod_pos fun g _ ↦ hDg_pos g.1 g.2
  have hD_all : ∀ x : 𝓞 K, (D : 𝓞 K) * x ∈ Algebra.adjoin ℤ S_roots := by
    intro x
    have hx_span : x ∈ Submodule.span ℤ (G : Set (𝓞 K)) := by rw [hG]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx_span
    · intro g hg
      have hdvd : Dg g hg ∣ D :=
        Finset.dvd_prod_of_mem (fun u : {g // g ∈ G} ↦ Dg u.1 u.2)
          (Finset.mem_attach G ⟨g, hg⟩)
      rcases hdvd with ⟨q, hq⟩
      rw [hq, Nat.cast_mul, mul_comm (Dg g hg : 𝓞 K), mul_assoc]
      exact Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ q) (hDg_mem g hg)
    · rw [mul_zero]; exact Subalgebra.zero_mem _
    · intro a b _ _ ha hb
      rw [mul_add]; exact Subalgebra.add_mem _ ha hb
    · intro r a _ ha
      rw [mul_smul_comm]
      exact Subalgebra.smul_mem _ ha r
  -- Build the finite bad set of primes: ramified primes + divisors of `c.natAbs` + divisors of `D`.
  set Bad : Set ℕ := NumberField.ramifiedPrimes K ∪ {p | p ∣ c.natAbs} ∪ {p | p ∣ D}
  have hBad_fin : Bad.Finite := by
    refine ((NumberField.finite_ramifiedPrimes (K := K)).union ?_).union ?_
    · exact (Nat.divisors c.natAbs).finite_toSet.subset fun p hp ↦
        Nat.mem_divisors.mpr ⟨hp, Int.natAbs_ne_zero.mpr hc_ne⟩
    · exact (Nat.divisors D).finite_toSet.subset fun p hp ↦
        Nat.mem_divisors.mpr ⟨hp, hD_pos.ne'⟩
  refine hBad_fin.subset ?_
  intro p hp_diff
  by_contra hp_not_bad
  have hnot_ram : p ∉ NumberField.ramifiedPrimes K := fun h ↦ hp_not_bad (Or.inl (Or.inl h))
  have hndvd_c : ¬ p ∣ c.natAbs := fun h ↦ hp_not_bad (Or.inl (Or.inr h))
  have hndvd_D : ¬ p ∣ D := fun h ↦ hp_not_bad (Or.inr h)
  have hp_prime : p.Prime := by
    rcases hp_diff with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact h1.1
    · exact h2.1
  have : Fact p.Prime := ⟨hp_prime⟩
  have hc_mod_ne : (c : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hd; exact hndvd_c (Int.natCast_dvd.mp hd)
  have hD_mod_ne : (D : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact hndvd_D
  -- Pick a prime ideal `Q` of `𝓞 K` lying over `span {(p : ℤ)}`.
  have hspan_max : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have : (Ideal.span {(p : ℤ)}).IsMaximal := hspan_max
  have hspan_prime : (Ideal.span {(p : ℤ)}).IsPrime := hspan_max.isPrime
  obtain ⟨Q, hQp, hQunder⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 K)
    (Ideal.span {(p : ℤ)}) (by
      intro x hx
      rw [RingHom.mem_ker, eq_intCast] at hx
      simp [Int.cast_eq_zero.mp hx])
  have hQlo : Q.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hQunder.symm⟩
  have : Q.IsPrime := hQp
  have : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQlo
  have hQmax : Q.IsMaximal := hQp.isMaximal fun hbot ↦ by
    have hpQ : (p : 𝓞 K) ∈ Q := by
      have hp_span : (p : ℤ) ∈ Q.under ℤ := by rw [hQunder]; exact Ideal.subset_span rfl
      exact hp_span
    rw [hbot, Ideal.mem_bot] at hpQ
    exact hp_prime.ne_zero (Nat.cast_eq_zero.mp hpQ)
  have : Q.IsMaximal := hQmax
  let : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
  have hur_in : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) := by
    by_contra hnot
    exact hnot_ram ((NumberField.mem_ramifiedPrimes_iff (K := K)).mpr ⟨hp_prime, hnot⟩)
  have hur_Z : Algebra.IsUnramifiedAt ℤ Q :=
    TauCeti.RamificationInertia.isUnramifiedAt_of_isUnramifiedIn hur_in Q
  have hur_Q : Algebra.IsUnramifiedAt (𝓞 ℚ) Q := by
    have : Ring.HasFiniteQuotients ℤ := .of_module_finite ℤ _
    have : Ring.HasFiniteQuotients (𝓞 ℚ) := .of_module_finite ℤ _
    rw [← Ideal.ramificationIdx_eq_one_iff]
    rw [Ideal.ramificationIdx_ringOfIntegers_rat_eq_int]
    exact Ideal.ramificationIdx_eq_one_iff.mpr hur_Z
  -- Prove the equivalence `p ∈ splittingPrimes K ↔ numRootsMod h p = h.natDegree`!
  have hiff : p ∈ splittingPrimes K ↔ numRootsMod h p = h.natDegree := by
    simp only [splittingPrimes, Set.mem_ofPred_eq, hp_prime, true_and]
    by_cases hd0 : h.natDegree = 0
    · have hKbot : K = ⊥ := by
        rw [eq_bot_iff]
        change polySplittingField h ≤ ⊥
        rw [polySplittingField_eq_adjoin, IntermediateField.adjoin_le_iff]
        intro z hz
        rw [Polynomial.mem_rootSet] at hz
        have hC : h = C c := by simpa [c, Polynomial.leadingCoeff, hd0] using
          Polynomial.eq_C_of_natDegree_eq_zero hd0
        have hc0 : (c : AlgebraicClosure ℚ) = 0 := by
          have h2 := hz.2; rw [hC] at h2; simpa using h2
        exact absurd (Int.cast_eq_zero.mp hc0) hc_ne
      have hfr1 : Module.finrank ℚ K = 1 := by
        rw [hKbot]; exact IntermediateField.finrank_bot
      have hmul := Ideal.ncard_primesOver_mul_inertiaDeg_eq_finrank_of_isUnramifiedAt
        (K := K) (p := p) Q
      rw [hfr1] at hmul
      have hnc1 : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 1 :=
        (mul_eq_one.mp hmul).1
      have hnr0 : numRootsMod h p = 0 := by
        rw [numRootsMod_of_prime]
        have hC : h = C c := by simpa [c, Polynomial.leadingCoeff, hd0] using
          Polynomial.eq_C_of_natDegree_eq_zero hd0
        rw [hC, Polynomial.map_C, Polynomial.roots_C]; rfl
      simp [hnc1, hfr1, hnr0, hd0]
    -- Scaled polynomial identity in `(𝓞 K)[X]`:
    -- `C (c ^ (d - 1)) * h = ∏_{α ∈ R} (C c * X - C (c * α))`.
    let rα : {a // a ∈ R_mult} → 𝓞 K := fun α ↦ ⟨(c : K) * α.1, hint_root α.1 α.2⟩
    have hscaled : C ((c : 𝓞 K) ^ (h.natDegree - 1)) * h.map (algebraMap ℤ (𝓞 K)) =
        (R_mult.attach.map (fun α ↦ (C (c : 𝓞 K) * X - C (rα α) : (𝓞 K)[X]))).prod := by
      apply Polynomial.map_injective (algebraMap (𝓞 K) K) (Subtype.val_injective)
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map]
      have hcomp : (algebraMap (𝓞 K) K).comp (algebraMap ℤ (𝓞 K)) = Int.castRingHom K :=
        RingHom.ext_int _ _
      rw [hcomp, hprod_K, Polynomial.map_multiset_prod, Multiset.map_map]
      have hfactor : ∀ α : {a // a ∈ R_mult},
          (C (c : 𝓞 K) * X - C (rα α) : (𝓞 K)[X]).map (algebraMap (𝓞 K) K) =
            C (c : K) * (X - C α.1) := by
        intro α
        rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
          Polynomial.map_X, map_intCast, mul_sub, ← Polynomial.C_mul]
        rfl
      have hmap_eq : (R_mult.attach.map (Polynomial.map (algebraMap (𝓞 K) K) ∘
          fun α ↦ (C (c : 𝓞 K) * X - C (rα α) : (𝓞 K)[X]))) =
          R_mult.map (fun α ↦ C (c : K) * (X - C α)) := by
        calc _ = R_mult.attach.map (fun α ↦ C (c : K) * (X - C α.1)) :=
              Multiset.map_congr rfl fun α _ ↦ hfactor α
          _ = (R_mult.attach.map Subtype.val).map (fun α ↦ C (c : K) * (X - C α)) := by
              rw [Multiset.map_map]; rfl
          _ = R_mult.map (fun α ↦ C (c : K) * (X - C α)) := by rw [Multiset.attach_map_val]
      rw [hmap_eq, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hR_card,
        ← Polynomial.C_pow]
      have hexp : h.natDegree - 1 + 1 = h.natDegree := by omega
      rw [← mul_assoc, ← Polynomial.C_mul, map_pow, map_intCast, ← pow_succ, hexp]
    constructor
    · intro hsplit
      -- `ℤ / (p) ≃ 𝓞 K ⧸ Q`, giving a ring hom `ψ : 𝓞 K →+* ZMod p`.
      have hbij := Ideal.bijective_algebraMap_int_quotient_of_ncard_primesOver_eq_finrank Q hsplit
      let eQuot : (ℤ ⧸ Ideal.span {(p : ℤ)}) ≃+* (𝓞 K ⧸ Q) :=
        RingEquiv.ofBijective _ hbij
      let eZMod : ZMod p ≃+* (ℤ ⧸ Ideal.span {(p : ℤ)}) :=
        (Int.quotientSpanNatEquivZMod p).symm
      let ψ : 𝓞 K →+* ZMod p :=
        (eZMod.symm.toRingHom.comp eQuot.symm.toRingHom).comp (Ideal.Quotient.mk Q)
      have hψ_int : ψ.comp (algebraMap ℤ (𝓞 K)) = Int.castRingHom (ZMod p) :=
        RingHom.ext_int _ _
      have hmap := congr_arg (Polynomial.map ψ) hscaled
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, hψ_int,
        Polynomial.map_multiset_prod, Multiset.map_map] at hmap
      have hψc : ψ (c : 𝓞 K) = (c : ZMod p) := by simp
      have hdeg_mod : (h.map (Int.castRingHom (ZMod p))).natDegree = h.natDegree := by
        apply le_antisymm Polynomial.natDegree_map_le
        apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_map, Int.coe_castRingHom]
        exact hc_mod_ne
      have hlin_splits : ∀ α : {a // a ∈ R_mult},
          ((C (c : 𝓞 K) * X - C (rα α) : (𝓞 K)[X]).map ψ).Splits := by
        intro α
        simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, hψc]
        exact Polynomial.Splits.of_natDegree_le_one
          (by
            have h1 : (C (c : ZMod p) * X).natDegree ≤ 1 :=
              (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
            exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 (by simp)))
      have hprod_splits : (C (ψ ((c : 𝓞 K) ^ (h.natDegree - 1))) *
          h.map (Int.castRingHom (ZMod p))).Splits := by
        rw [hmap]
        have hms : ∀ S : Multiset (ZMod p)[X], (∀ P ∈ S, P.Splits) → S.prod.Splits := by
          intro S
          induction S using Multiset.induction_on with
          | empty => intro _; simp
          | cons P S ih =>
            intro hS
            rw [Multiset.prod_cons]
            exact (hS P (Multiset.mem_cons_self P S)).mul
              (ih fun Q hQ ↦ hS Q (Multiset.mem_cons_of_mem hQ))
        exact hms _ fun P hP ↦ by
          rcases Multiset.mem_map.mp hP with ⟨α, _, rfl⟩
          exact hlin_splits α
      have hc_pow_ne : ψ ((c : 𝓞 K) ^ (h.natDegree - 1)) ≠ 0 := by
        rw [map_pow, hψc]; exact pow_ne_zero _ hc_mod_ne
      have hh_splits : (h.map (Int.castRingHom (ZMod p))).Splits :=
        Polynomial.Splits.of_dvd hprod_splits
          (mul_ne_zero (Polynomial.C_ne_zero.mpr hc_pow_ne)
            (fun h0 ↦ hc_mod_ne (by
              have := congr_arg (fun P : (ZMod p)[X] ↦ P.coeff h.natDegree) h0
              simpa [Polynomial.coeff_map] using this)))
          (dvd_mul_left _ _)
      rw [numRootsMod_of_prime, ← hdeg_mod]
      exact (Polynomial.Splits.natDegree_eq_card_roots hh_splits).symm
    · intro hfull
      -- `h mod p` splits over `ZMod p`, so every `c * α mod Q` lies in `range (ZMod p → 𝓞 K ⧸ Q)`.
      let eZMod : ZMod p ≃+* (ℤ ⧸ Ideal.span {(p : ℤ)}) :=
        (Int.quotientSpanNatEquivZMod p).symm
      let ι : ZMod p →+* (𝓞 K ⧸ Q) :=
        (Ideal.Quotient.lift (Ideal.span {(p : ℤ)})
          ((Ideal.Quotient.mk Q).comp (algebraMap ℤ (𝓞 K)))
          (fun z hz ↦ by
            rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
            exact (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) z).mp hz)).comp eZMod.toRingHom
      have hι_int : ι.comp (Int.castRingHom (ZMod p)) =
          (Ideal.Quotient.mk Q).comp (algebraMap ℤ (𝓞 K)) := RingHom.ext_int _ _
      have hdeg_mod : (h.map (Int.castRingHom (ZMod p))).natDegree = h.natDegree := by
        apply le_antisymm Polynomial.natDegree_map_le
        apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_map, Int.coe_castRingHom]
        exact hc_mod_ne
      have hh_splits : (h.map (Int.castRingHom (ZMod p))).Splits := by
        rw [Polynomial.splits_iff_card_roots, hdeg_mod, ← numRootsMod_of_prime]
        exact hfull
      -- Every root of `h` in `𝓞 K ⧸ Q` lies in `Set.range ι`.
      have hroots_in_range : ∀ r : 𝓞 K ⧸ Q,
          ((h.map (Int.castRingHom (ZMod p))).map ι).eval r = 0 → r ∈ Set.range ι := by
        intro r hr
        have heq_prod := Polynomial.Splits.eq_prod_roots hh_splits
        have hlc_ne : (h.map (Int.castRingHom (ZMod p))).leadingCoeff ≠ 0 := by
          rw [Polynomial.leadingCoeff, hdeg_mod, Polynomial.coeff_map]; exact hc_mod_ne
        rw [heq_prod, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
          Multiset.map_map, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_multiset_prod] at hr
        have hι_lc_ne : ι (h.map (Int.castRingHom (ZMod p))).leadingCoeff ≠ 0 :=
          (map_ne_zero_iff ι (RingHom.injective ι)).mpr hlc_ne
        have hprod0 : ((h.map (Int.castRingHom (ZMod p))).roots.map
            (fun a ↦ ((X - C a).map ι).eval r)).prod = 0 := by
          rcases mul_eq_zero.mp hr with h1 | h2
          · exact absurd h1 hι_lc_ne
          · simpa [Multiset.map_map, Function.comp_def] using h2
        obtain ⟨x, _, hx0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
        simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hx0
        exact ⟨x, hx0.symm⟩
      -- Show every `x ∈ S_roots` maps into `Set.range ι`.
      have hS_range : ∀ x ∈ S_roots, Ideal.Quotient.mk Q x ∈ Set.range ι := by
        rintro x ⟨α, hα, hxK⟩
        -- Evaluate `hscaled` at `x * (c⁻¹ mod Q)`.
        have hcQ_ne : (Ideal.Quotient.mk Q (c : 𝓞 K)) ≠ 0 := by
          have : Ideal.Quotient.mk Q (c : 𝓞 K) = ι (c : ZMod p) := by simp
          rw [this]; exact (map_ne_zero_iff ι (RingHom.injective ι)).mpr hc_mod_ne
        set r : 𝓞 K ⧸ Q := (Ideal.Quotient.mk Q x) * (Ideal.Quotient.mk Q (c : 𝓞 K))⁻¹
        have hr_eval : ((h.map (Int.castRingHom (ZMod p))).map ι).eval r = 0 := by
          have h1 := congr_arg (Polynomial.map (Ideal.Quotient.mk Q)) hscaled
          rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, ← hι_int,
            ← Polynomial.map_map, Polynomial.map_multiset_prod, Multiset.map_map] at h1
          have h2 := congr_arg (Polynomial.eval r) h1
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at h2
          have hfactor0 : (0 : 𝓞 K ⧸ Q) ∈
              (R_mult.attach.map (fun β ↦
                ((C (c : 𝓞 K) * X - C (rα β) : (𝓞 K)[X]).map
                  (Ideal.Quotient.mk Q)).eval r)) := by
            refine Multiset.mem_map.mpr ⟨⟨α, hα⟩, Multiset.mem_attach _ _, ?_⟩
            have hx_eq : rα ⟨α, hα⟩ = x := Subtype.ext hxK.symm
            rw [hx_eq]
            simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
              Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r]
            field_simp [hcQ_ne]
            ring
          have hprod0 : (R_mult.attach.map (fun β ↦
              ((C (c : 𝓞 K) * X - C (rα β) : (𝓞 K)[X]).map
                (Ideal.Quotient.mk Q)).eval r)).prod = 0 :=
            Multiset.prod_eq_zero hfactor0
          rw [Multiset.map_map] at h2
          change Ideal.Quotient.mk Q ((c : 𝓞 K) ^ (h.natDegree - 1)) *
              ((h.map (Int.castRingHom (ZMod p))).map ι).eval r =
            (R_mult.attach.map (fun β ↦
              ((C (c : 𝓞 K) * X - C (rα β) : (𝓞 K)[X]).map
                (Ideal.Quotient.mk Q)).eval r)).prod at h2
          rw [hprod0] at h2
          have hcpow_ne : Ideal.Quotient.mk Q ((c : 𝓞 K) ^ (h.natDegree - 1)) ≠ 0 := by
            rw [map_pow]; exact pow_ne_zero _ hcQ_ne
          exact (mul_eq_zero.mp h2).resolve_left hcpow_ne
        obtain ⟨a, ha⟩ := hroots_in_range r hr_eval
        refine ⟨(c : ZMod p) * a, ?_⟩
        rw [map_mul, ha]
        have hιc : ι (c : ZMod p) = Ideal.Quotient.mk Q (c : 𝓞 K) := by simp
        rw [hιc]
        simp only [r]
        field_simp [hcQ_ne]
      -- Hence all of `Algebra.adjoin ℤ S_roots` maps into `Set.range ι`, and since `p ∤ D`, all of
      -- `𝓞 K` does!
      have hadj_range : ∀ z ∈ Algebra.adjoin ℤ S_roots, Ideal.Quotient.mk Q z ∈ Set.range ι := by
        intro z hz
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
        · exact hS_range
        · intro k
          exact ⟨(k : ZMod p), by simp⟩
        · rintro x y _ _ ⟨a, ha⟩ ⟨b, hb⟩
          exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
        · rintro x y _ _ ⟨a, ha⟩ ⟨b, hb⟩
          exact ⟨a * b, by rw [map_mul, ha, hb, map_mul]⟩
      have hsurj : Function.Surjective ι := by
        intro q
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        obtain ⟨a, ha⟩ := hadj_range ((D : 𝓞 K) * x) (hD_all x)
        have hιD : ι (D : ZMod p) = Ideal.Quotient.mk Q (D : 𝓞 K) := by simp
        refine ⟨(D : ZMod p)⁻¹ * a, ?_⟩
        rw [map_mul, ha, map_mul, ← hιD, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hD_mod_ne,
          map_one, one_mul]
      have hcard_eq : Nat.card (𝓞 K ⧸ Q) = p := by
        have hbij : Function.Bijective ι := ⟨RingHom.injective ι, hsurj⟩
        rw [← Nat.card_congr (Equiv.ofBijective ι hbij), Nat.card_eq_fintype_card, ZMod.card]
      have hinertia1 : Q.inertiaDeg ℤ = 1 := by
        have hpow := Ideal.cardQuot_pow_inertiaDeg (R := ℤ) (p := Ideal.span {(p : ℤ)}) (q := Q)
        have hbase : (Ideal.span {(p : ℤ)}).cardQuot = p := by
          change Nat.card (ℤ ⧸ Ideal.span {(p : ℤ)}) = p
          rw [Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv,
            Nat.card_eq_fintype_card, ZMod.card]
        have htop : Q.cardQuot = p := hcard_eq
        rw [hbase, htop] at hpow
        have : p ^ Q.inertiaDeg ℤ = p ^ 1 := by simpa using hpow
        exact Nat.pow_right_injective hp_prime.two_le this
      have hmul := Ideal.ncard_primesOver_mul_inertiaDeg_eq_finrank_of_isUnramifiedAt
        (K := K) (p := p) Q
      rw [hinertia1, mul_one] at hmul
      exact hmul
  rcases hp_diff with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 ⟨hp_prime, hiff.mp h1⟩
  · exact h2 (hiff.mpr h1.2)

private lemma finite_nonHenselPrimes {f : ℤ[X]} (hf : f ≠ 0) :
    {p : ℕ | p.Prime ∧ ¬ IsHenselPrime f p}.Finite := by
  set F : Multiset ℤ[X] := UniqueFactorizationMonoid.factors f
  have hdiscr_nz : ∀ q ∈ F, q.discr ≠ 0 := fun q hq ↦
    (UniqueFactorizationMonoid.irreducible_of_factor q hq).squarefree.discr_ne_zero
  -- Any prime not dividing `f.leadingCoeff` and not dividing any `q.discr` (`q ∈ F`) is Hensel for
  -- `f`.
  set Bad : Set ℕ := {p | p ∣ f.leadingCoeff.natAbs} ∪
      ⋃ q ∈ (F.toFinset : Set ℤ[X]), {p | p ∣ q.discr.natAbs}
  have hBad_fin : Bad.Finite := by
    refine ((Nat.divisors f.leadingCoeff.natAbs).finite_toSet.subset fun p hp ↦
      Nat.mem_divisors.mpr
        ⟨hp, Int.natAbs_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf)⟩).union ?_
    refine F.toFinset.finite_toSet.biUnion fun q hq ↦ ?_
    exact (Nat.divisors q.discr.natAbs).finite_toSet.subset fun p hp ↦
      Nat.mem_divisors.mpr ⟨hp, Int.natAbs_ne_zero.mpr (hdiscr_nz q (Multiset.mem_toFinset.mp hq))⟩
  refine hBad_fin.subset ?_
  rintro p ⟨hp, hnot⟩
  by_contra hp_good
  apply hnot
  have hndvd_lc : ¬ p ∣ f.leadingCoeff.natAbs := fun h ↦ hp_good (Or.inl h)
  have hndvd_q : ∀ q ∈ F, ¬ p ∣ q.discr.natAbs := fun q hq hd ↦
    hp_good (Or.inr (Set.mem_biUnion (Multiset.mem_toFinset.mpr hq) hd))
  rw [isHenselPrime_iff]
  refine ⟨hp, ?_, ?_⟩
  · intro h0
    have hcoeff := congr_arg (fun P : (ZMod p)[X] ↦ P.coeff f.natDegree) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, Int.coe_castRingHom] at hcoeff
    exact hndvd_lc (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcoeff))
  · intro q hq_irr hq_dvd hd_discr
    obtain ⟨q₀, hq₀_mem, hassoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_factors_of_dvd hf hq_irr hq_dvd
    rcases hassoc with ⟨u, hu⟩
    obtain ⟨c, hc_unit, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have hc_sq : c = 1 ∨ c = -1 := Int.isUnit_iff.mp hc_unit
    have hdiscr_eq : q.discr.natAbs = q₀.discr.natAbs := by
      rcases hc_sq with rfl | rfl
      · have hqq0 : q = q₀ := by simpa [← hcu] using hu
        rw [hqq0]
      · have hqq0 : q = C (-1 : ℤ) * q₀ := by
          have h1 : q * C (-1 : ℤ) = q₀ := by simpa [← hcu] using hu
          calc q = q * C (-1 : ℤ) * C (-1 : ℤ) := by simp
            _ = q₀ * C (-1 : ℤ) := by rw [h1]
            _ = C (-1 : ℤ) * q₀ := mul_comm _ _
        have hmap_q : (q.map (Int.castRingHom ℚ)).discr = (q.discr : ℚ) :=
          Polynomial.discr_map_of_natDegree_eq (Int.castRingHom ℚ)
            (Polynomial.natDegree_map_eq_of_injective Int.cast_injective _)
        have hmap_q0 : (q₀.map (Int.castRingHom ℚ)).discr = (q₀.discr : ℚ) :=
          Polynomial.discr_map_of_natDegree_eq (Int.castRingHom ℚ)
            (Polynomial.natDegree_map_eq_of_injective Int.cast_injective _)
        have hqQ : q.map (Int.castRingHom ℚ) = C (-1 : ℚ) * q₀.map (Int.castRingHom ℚ) := by
          rw [hqq0, Polynomial.map_mul, Polynomial.map_C]; simp
        have hdQ : (q.discr : ℚ) = (-1 : ℚ) ^ (2 * (q₀.map (Int.castRingHom ℚ)).natDegree - 2) *
            (q₀.discr : ℚ) := by
          rw [← hmap_q, hqQ, TauCeti.discr_C_mul (-1 : ℚ) (by norm_num), hmap_q0]
        rcases Nat.even_or_odd (2 * (q₀.map (Int.castRingHom ℚ)).natDegree - 2) with
          ⟨k, hk⟩ | ⟨k, hk⟩
        · have h1 : (-1 : ℚ) ^ (2 * (q₀.map (Int.castRingHom ℚ)).natDegree - 2) = 1 := by
            rw [hk, ← two_mul, pow_mul]; norm_num
          rw [h1, one_mul] at hdQ
          have hz : q.discr = q₀.discr := by exact_mod_cast hdQ
          rw [hz]
        · have h1 : (-1 : ℚ) ^ (2 * (q₀.map (Int.castRingHom ℚ)).natDegree - 2) = -1 := by
            rw [hk, pow_succ, pow_mul]; norm_num
          rw [h1, neg_one_mul] at hdQ
          have hz : q.discr = -q₀.discr := by exact_mod_cast hdQ
          rw [hz, Int.natAbs_neg]
    exact hndvd_q q₀ hq₀_mem (hdiscr_eq ▸ Int.natCast_dvd.mp hd_discr)

private lemma exists_pAsymmetric_of_distinctSplittingFields {f g : ℤ[X]}
    (hf : f ≠ 0) (hg : g ≠ 0) (hdeg : f.natDegree = g.natDegree)
    (hdist : HasDistinctSplittingFields f g) :
    ∃ p : ℕ, IsPAsymmetric f g p := by
  have : FiniteDimensional ℚ (polySplittingField f) := polySplittingField_finiteDimensional hf
  have : FiniteDimensional ℚ (polySplittingField g) := polySplittingField_finiteDimensional hg
  have : IsGalois ℚ (polySplittingField f) := polySplittingField_isGalois hf
  have : IsGalois ℚ (polySplittingField g) := polySplittingField_isGalois hg
  have hinf := theo_split_prime (polySplittingField f) (polySplittingField g)
    ((hasDistinctSplittingFields_iff f g).mp hdist)
  set Bad : Set ℕ :=
    (splittingPrimes (polySplittingField f) ∆ {p | p.Prime ∧ numRootsMod f p = f.natDegree}) ∪
    (splittingPrimes (polySplittingField g) ∆ {p | p.Prime ∧ numRootsMod g p = g.natDegree}) ∪
    {p | p.Prime ∧ ¬ IsHenselPrime (f * g) p}
  have hBad_fin : Bad.Finite :=
    ((finite_symmDiff_splittingPrimes_fullRoots hf).union
      (finite_symmDiff_splittingPrimes_fullRoots hg)).union
      (finite_nonHenselPrimes (mul_ne_zero hf hg))
  obtain ⟨p, hp_diff, hp_not_bad⟩ := (hinf.sdiff hBad_fin).nonempty
  have hp_prime : p.Prime := by
    rcases hp_diff with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact h1.1
    · exact h2.1
  have hp_hensel : IsHenselPrime (f * g) p := by
    by_contra hnot
    exact hp_not_bad (Or.inr ⟨hp_prime, hnot⟩)
  have hf_iff : p ∈ splittingPrimes (polySplittingField f) ↔ numRootsMod f p = f.natDegree := by
    have hnot : p ∉ splittingPrimes (polySplittingField f) ∆
        {q | q.Prime ∧ numRootsMod f q = f.natDegree} :=
      fun h ↦ hp_not_bad (Or.inl (Or.inl h))
    simp only [Set.mem_symmDiff, Set.mem_ofPred_eq, hp_prime, true_and] at hnot
    tauto
  have hg_iff : p ∈ splittingPrimes (polySplittingField g) ↔ numRootsMod g p = g.natDegree := by
    have hnot : p ∉ splittingPrimes (polySplittingField g) ∆
        {q | q.Prime ∧ numRootsMod g q = g.natDegree} :=
      fun h ↦ hp_not_bad (Or.inl (Or.inr h))
    simp only [Set.mem_symmDiff, Set.mem_ofPred_eq, hp_prime, true_and] at hnot
    tauto
  refine ⟨p, (isPAsymmetric_iff f g p).mpr ⟨hp_hensel, fun hnum_eq ↦ ?_⟩⟩
  rcases hp_diff with ⟨hf_sp, hg_nsp⟩ | ⟨hg_sp, hf_nsp⟩
  · exact hg_nsp (hg_iff.mpr (by rw [← hnum_eq, ← hdeg]; exact hf_iff.mp hf_sp))
  · exact hf_nsp (hf_iff.mpr (by rw [hnum_eq, hdeg]; exact hg_iff.mp hg_sp))

/-- **Theorem 11 (`theo-distinctsplit`, `main.tex:670-674`)**: there is a partial-recursive
procedure to decide the Membership Problem for valid hypergeometric recurrences whose polynomial
coefficients `f, g ∈ ℤ[X]` have distinct splitting fields over `ℚ`. -/
theorem theo_distinctsplit :
    IsDecidableOn
      (fun inst : HypergeometricInput ↦ inst.IsValid ∧ HasDistinctSplittingFields inst.f inst.g)
      HypergeometricInput.HasTarget := by
  let cert : HypergeometricInput → ℕ → Bool := fun inst c ↦ nonStdCert inst c || pAsymmCert inst c
  refine isDecidableOn_of_refutation_certificate cert
    (primrec₂_bool_or.comp primrec₂_nonStdCert primrec₂_pAsymmCert) ?_ ?_
  · intro inst c hv hc
    rcases Bool.or_eq_true_iff.mp hc with h1 | h2
    · exact nonStdCert_sound inst c hv h1
    · exact pAsymmCert_sound inst c hv h2
  · intro inst hv hdist hno
    by_cases hqs : inst.IsQuasiStandard
    · rcases (HypergeometricInput.isQuasiStandard_iff inst).mp hqs with
        ⟨_, _, hg_nz, hdeg_eq, _⟩
      have hf_ne : inst.f ≠ 0 := fun h0 ↦ hv.eval_ne_zero 0 (by simp [h0])
      have hg_ne : inst.g ≠ 0 := fun h0 ↦ hg_nz 1 Nat.one_pos (by simp [h0])
      obtain ⟨p, hasym⟩ :=
        exists_pAsymmetric_of_distinctSplittingFields hf_ne hg_ne hdeg_eq hdist
      obtain ⟨c, hc⟩ := pAsymmCert_complete hv hqs hasym hno
      exact ⟨c, by simp [cert, hc]⟩
    · obtain ⟨c, hc⟩ := nonStdCert_complete inst hv hno hqs
      exact ⟨c, by simp [cert, hc]⟩


end

end Papers.arxiv_2303_09204
