module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Widmer, "On the Northcott property
   for infinite extensions", arXiv:2310.11337, https://arxiv.org/abs/2310.11337, DOI:
   https://doi.org/10.2140/ent.2023.2.1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumberField.NormValuation
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Papers.arxiv_2310_11337.RamificationBasic

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.RamificationInertia.Ramification
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.NumberField
import TauCeti.RingTheory.Polynomial.Eisenstein.Basic

/-!
# Base Enlargement and Kummer–Abhyankar Setup for Bombieri–Zannier's Original Proof

This module formalizes the cyclotomic base-enlargement reduction and the radical Kummer / tame
Abhyankar ramification setup from Bombieri and Zannier's original 2001 proof of Theorem 1
(`\label{thm: 1}`), as presented in Section 3 of Martin Widmer's *"On the Northcott property for
infinite extensions"* (`arXiv:2310.11337v1`, `NforAb_rev.tex`, L729–756):

1. **Base enlargement to $K' = K(\zeta_{d!})$**: adjoining a primitive $d!$-th root of unity
   enlarges $K^{(d)}_{ab}$ via `boundedAbelianCompositum_subset_of_tower` and reduces general
   ambient extensions $\Omega / K$ to algebraically closed algebraic extensions over $\mathbb{Q}$
   (`exists_primitiveRoot_factorial_extension`, `hasPropertyN_of_isPrimitiveRoot_factorial`).
2. **Radical Kummer extension $L(\theta)$ and tame Abhyankar step**: for $\alpha \in K^{(d)}_{ab}$,
   $L = K(\alpha)$, an unramified prime $p > d$, a place $v \mid p$ of $K$, and
   $e = e_v(L/K) \mid d!$, choosing $\theta = p^{1/e}$ yields a $v$-Eisenstein polynomial
   $X^e - p$, a finite abelian compositum $M = L(\theta)/K$, and common inertia index $e(w/v) = e$
   at all places $w \mid v$ of $M$ (`isEisensteinAt_X_pow_sub_C_natCast_of_unramified`,
   `finrank_and_ramificationIdx_adjoin_root_prime`,
   `isAbelianGalois_adjoin_root_of_isPrimitiveRoot`, `isAbelianGalois_sup_adjoin_root`,
   `ramificationIdx_sup_adjoin_root_eq`).

The inertia fixed field $U$, radical trace identity, valuation/height estimates, and completion of
Bombieri and Zannier's proof are formalized in
`Papers.«arxiv-2310.11337».BombieriZannierOriginalProof`.

## Main declarations

* `Papers.«arxiv-2310.11337».exists_primitiveRoot_factorial_extension`,
  `Papers.«arxiv-2310.11337».hasPropertyN_of_isPrimitiveRoot_factorial`,
  `Papers.«arxiv-2310.11337».isEisensteinAt_X_pow_sub_C_natCast_of_unramified`,
  `Papers.«arxiv-2310.11337».finrank_and_ramificationIdx_adjoin_root_prime`,
  `Papers.«arxiv-2310.11337».isAbelianGalois_adjoin_root_of_isPrimitiveRoot`,
  `Papers.«arxiv-2310.11337».isAbelianGalois_sup_adjoin_root`,
  `Papers.«arxiv-2310.11337».ramificationIdx_sup_adjoin_root_eq`.

## Source correspondence

* `NforAb_rev.tex` (`arXiv:2310.11337v1`): Section 3, L729–756.
-/

public section

open IntermediateField IsDedekindDomain Module NumberField Polynomial
open scoped NumberField Pointwise Polynomial

namespace Papers.arxiv_2310_11337

/-! ### 1. Base-Field Enlargement to $K(\zeta_{d!})$ and Ambient Reduction -/

section BaseEnlargement

private lemma exists_isPrimitiveRoot_in_algClosed (Ω : Type*) [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] {n : ℕ} (hn : 0 < n) : ∃ ζ : Ω, IsPrimitiveRoot ζ n := by
  have hpos : 0 < (Polynomial.cyclotomic n Ω).natDegree := by
    rw [Polynomial.natDegree_cyclotomic]; exact Nat.totient_pos.mpr hn
  have hdeg : (Polynomial.cyclotomic n Ω).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.cyclotomic_ne_zero n Ω)]
    exact Nat.cast_ne_zero.mpr hpos.ne'
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n Ω) hdeg
  have : NeZero (n : Ω) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff (n := n) (R := Ω)).mp hζ⟩

/-- Over an algebraically closed extension `Ω` of a number field `K`, adjoining a primitive
`d!`-th root of unity `ζ ∈ Ω` produces a finite extension `K' = K⟮ζ⟯` containing a primitive
`d!`-th root of unity and satisfying `K^{(d)}_{ab} ⊆ K'^{(d)}_{ab}`. -/
theorem exists_primitiveRoot_factorial_extension
    (K Ω : Type*) [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    [IsAlgClosed Ω] (d : ℕ) :
    ∃ ζ : Ω, FiniteDimensional K K⟮ζ⟯ ∧
      IsPrimitiveRoot (⟨ζ, mem_adjoin_simple_self K ζ⟩ : K⟮ζ⟯) d.factorial ∧
      (boundedAbelianCompositum K Ω d : Set Ω) ⊆ (boundedAbelianCompositum K⟮ζ⟯ Ω d : Set Ω) := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_in_algClosed Ω (Nat.factorial_pos d)
  have hζ_int : IsIntegral K ζ :=
    ⟨X ^ d.factorial - 1, monic_X_pow_sub_C 1 (Nat.factorial_ne_zero d), by
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, hζ.pow_eq_one, sub_self]⟩
  exact ⟨ζ, adjoin.finiteDimensional hζ_int,
    IsPrimitiveRoot.of_map_of_injective hζ K⟮ζ⟯.val.injective,
    boundedAbelianCompositum_subset_of_tower (K := K) (K' := K⟮ζ⟯) d⟩

private lemma isAlgebraic_boundedAbelianCompositum
    {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (d : ℕ) :
    Algebra.IsAlgebraic K (boundedAbelianCompositum K Ω d) := by
  let algField : IntermediateField K Ω :=
    { carrier := {x : Ω | IsAlgebraic K x}, add_mem' := fun hx hy ↦ hx.add hy,
      zero_mem' := isAlgebraic_zero, mul_mem' := fun hx hy ↦ hx.mul hy, one_mem' := isAlgebraic_one,
      inv_mem' := fun {_} hx ↦ hx.inv, algebraMap_mem' := fun c ↦ isAlgebraic_algebraMap c }
  have hle : boundedAbelianCompositum K Ω d ≤ algField := by
    rw [boundedAbelianCompositum_def]
    refine sSup_le fun E ⟨_, hEfin, _⟩ x hx ↦ ?_
    have : FiniteDimensional K E := hEfin
    obtain ⟨P, hP0, hP⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) (⟨x, hx⟩ : E)
    exact ⟨P, hP0, by
      change (aeval (E.val ⟨x, hx⟩)) P = 0; rw [aeval_algHom_apply E.val, hP, map_zero]⟩
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨P, hP0, hPx⟩ := hle x.2
  refine ⟨P, hP0, (boundedAbelianCompositum K Ω d).val.injective ?_⟩
  rw [map_zero]; exact (aeval_algHom_apply (boundedAbelianCompositum K Ω d).val x P).symm.trans hPx

/-- Base-field enlargement and ambient reduction: to establish `Field.HasPropertyN` for
`boundedAbelianCompositum K Ω d` over arbitrary number fields `K` and characteristic-zero
extensions `Ω / K`, it suffices to prove it when `Ω` is algebraically closed and algebraic over
`ℚ` and `K` already contains a primitive `d!`-th root of unity. -/
theorem hasPropertyN_of_isPrimitiveRoot_factorial.{u, v}
    (d : ℕ)
    (h_prim : ∀ (K' Ω' : Type u) [Field K'] [NumberField K'] [Field Ω'] [CharZero Ω']
      [Algebra K' Ω'] [IsAlgClosed Ω'] [Algebra.IsAlgebraic ℚ Ω'] (ζ : K'),
        IsPrimitiveRoot ζ d.factorial →
        Field.HasPropertyN (boundedAbelianCompositum K' Ω' d : Set Ω'))
    (K : Type u) (Ω : Type v) [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω] :
    Field.HasPropertyN (boundedAbelianCompositum K Ω d : Set Ω) := by
  let A := boundedAbelianCompositum K Ω d
  have : Algebra.IsAlgebraic K A := isAlgebraic_boundedAbelianCompositum d
  let Ω₀ := AlgebraicClosure K
  have : CharZero Ω₀ := (RingHom.charZero_iff (algebraMap K Ω₀).injective).mp inferInstance
  have : Algebra.IsAlgebraic ℚ Ω₀ := Algebra.IsAlgebraic.trans ℚ K Ω₀
  let ι : A →ₐ[K] Ω₀ := IsAlgClosed.lift
  obtain ⟨ζ, hfin, hprim, hsub_tower⟩ := exists_primitiveRoot_factorial_extension K Ω₀ d
  have : FiniteDimensional K K⟮ζ⟯ := hfin
  have : NumberField K⟮ζ⟯ := NumberField.of_module_finite K K⟮ζ⟯
  have hN_Ω₀ : Field.HasPropertyN (boundedAbelianCompositum K Ω₀ d : Set Ω₀) :=
    (h_prim ↥K⟮ζ⟯ Ω₀ ⟨ζ, mem_adjoin_simple_self K ζ⟩ hprim).subset hsub_tower
  have himg_sub : (ι.toRingHom '' (Set.univ : Set A)) ⊆
      (boundedAbelianCompositum K Ω₀ d : Set Ω₀) := by
    let B : IntermediateField K A := (boundedAbelianCompositum K Ω₀ d).comap ι
    have hA_le : sSup {E : IntermediateField K Ω |
        IsAbelianGalois K E ∧ FiniteDimensional K E ∧ Module.finrank K E ≤ d} ≤ B.map A.val := by
      refine sSup_le fun E ⟨hEab, hEfin, hEdeg⟩ y hy ↦ ?_
      have : IsAbelianGalois K E := hEab
      have : FiniteDimensional K E := hEfin
      have hEA : E ≤ A := le_boundedAbelianCompositum E hEdeg
      let f : E →ₐ[K] Ω₀ := ι.comp (inclusion hEA)
      let eE : E ≃ₐ[K] f.fieldRange := AlgEquiv.ofInjectiveField f
      have : IsAbelianGalois K f.fieldRange := IsAbelianGalois.of_algHom eE.symm.toAlgHom
      have : FiniteDimensional K f.fieldRange := eE.toLinearEquiv.finiteDimensional
      have hrange : f.fieldRange ≤ boundedAbelianCompositum K Ω₀ d :=
        le_boundedAbelianCompositum f.fieldRange (eE.symm.toLinearEquiv.finrank_eq.trans_le hEdeg)
      exact ⟨⟨y, hEA hy⟩, hrange ⟨⟨y, hy⟩, rfl⟩, rfl⟩
    rintro _ ⟨x, -, rfl⟩
    have hx_mem : (x : Ω) ∈ boundedAbelianCompositum K Ω d := x.2
    obtain ⟨z, hz, hzx⟩ := hA_le (boundedAbelianCompositum_def K Ω d ▸ hx_mem)
    obtain rfl : z = x := Subtype.ext hzx
    exact hz
  have hN_A : Field.HasPropertyN (Set.univ : Set A) :=
    (Field.hasPropertyN_image_iff ι.toRingHom Set.univ).mp (hN_Ω₀.subset himg_sub)
  have hA_img : (A.val.toRingHom '' (Set.univ : Set A)) = (A : Set Ω) := by ext x; simp
  exact hA_img ▸ (Field.hasPropertyN_image_iff A.val.toRingHom Set.univ).mpr hN_A

end BaseEnlargement

/-! ### 2. Radical Kummer Extension $K(\theta)$, $v$-Eisenstein $X^e - p$, and Abhyankar's Lemma -/

section KummerRadicalAndAbhyankar

/-- Every prime ideal `v ∈ primesOverNat K p` above a rational prime `p ∤ discr K` has absolute
ramification index `1` over `ℤ`. -/
theorem ramificationIdx_int_eq_one_of_not_dvd_discr
    {K : Type*} [Field K] [NumberField K] {p : ℕ} (hp : p.Prime)
    (hp_dvd : ¬ (p : ℤ) ∣ NumberField.discr K) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∈ primesOverNat K p) : v.asIdeal.ramificationIdx ℤ = 1 :=
  Algebra.IsUnramifiedIn.ramificationIdx_eq_one
    ((NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
      (Nat.prime_iff_prime_int.mp hp)).mp hp_dvd)
    (mem_primesOverNat_iff.mp hv)

/-- For a rational prime `p` unramified in `K`, a prime ideal `v ∈ primesOverNat K p`, and any
`e > 0`, the polynomial `X ^ e - C (p : 𝓞 K)` is `v.asIdeal`-Eisenstein. -/
theorem isEisensteinAt_X_pow_sub_C_natCast_of_unramified
    {K : Type*} [Field K] [NumberField K] {p : ℕ} (hp : p.Prime)
    (hp_dvd : ¬ (p : ℤ) ∣ NumberField.discr K) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∈ primesOverNat K p) {e : ℕ} (he : 0 < e) :
    (X ^ e - C (p : 𝓞 K)).IsEisensteinAt v.asIdeal := by
  have : Fact p.Prime := ⟨hp⟩
  have hval_p : idealVal v (p : 𝓞 K) = 1 :=
    (idealVal_natCast_eq_ramificationIdxNat v p).trans
      ((ramificationIdxNat_of_mem hv).trans
        (ramificationIdx_int_eq_one_of_not_dvd_discr hp hp_dvd hv))
  have hp0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_mem : (p : 𝓞 K) ∈ v.asIdeal :=
    _root_.pow_one v.asIdeal ▸ (mem_pow_iff_le_idealVal v hp0 1).mpr hval_p.ge
  have hp_not_sq : (p : 𝓞 K) ∉ v.asIdeal ^ 2 :=
    (mem_pow_iff_le_idealVal v hp0 2).not.mpr (by omega)
  exact TauCeti.isEisensteinAt_X_pow_sub_C hp_mem hp_not_sq he

/-- If `u₀ ∈ primesOverNat F p` has absolute ramification index `1` over `ℤ`, `0 < e`, and `θ : E`
satisfies `θ ^ e = (p : E)`, then `[F⟮θ⟯ : F] = e` and `u₀` is totally ramified of index `e` in
`F⟮θ⟯`. -/
theorem finrank_and_ramificationIdx_of_unramified_at
    {F E : Type*} [Field F] [NumberField F] [Field E] [Algebra F E]
    {p : ℕ} (hp : p.Prime) {u₀ : HeightOneSpectrum (𝓞 F)}
    (hu₀_p : u₀ ∈ primesOverNat F p) (hu₀_unr : u₀.asIdeal.ramificationIdx ℤ = 1)
    {e : ℕ} (he : 0 < e) {θ : E} (hθ : θ ^ e = (p : E)) :
    ∃ hfin : FiniteDimensional F F⟮θ⟯,
      let _ : FiniteDimensional F F⟮θ⟯ := hfin
      let _ : NumberField F⟮θ⟯ := NumberField.of_module_finite F F⟮θ⟯
      Module.finrank F F⟮θ⟯ = e ∧
      ∀ w : HeightOneSpectrum (𝓞 F⟮θ⟯),
        w.asIdeal.LiesOver u₀.asIdeal → w.asIdeal.ramificationIdx (𝓞 F) = e := by
  have : Fact p.Prime := ⟨hp⟩
  have hroot : aeval θ (X ^ e - C (p : F)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, map_natCast, hθ, sub_self]
  have hθ_int : IsIntegral F θ := ⟨X ^ e - C (p : F), monic_X_pow_sub_C (p : F) he.ne', hroot⟩
  have hfin : FiniteDimensional F F⟮θ⟯ := adjoin.finiteDimensional hθ_int
  let _ : NumberField F⟮θ⟯ := NumberField.of_module_finite F F⟮θ⟯
  have hdeg_le : Module.finrank F F⟮θ⟯ ≤ e := by
    rw [adjoin.finrank hθ_int]
    exact (natDegree_le_of_dvd (minpoly.dvd F θ hroot)
      (X_pow_sub_C_ne_zero he (p : F))).trans (by rw [natDegree_X_pow_sub_C])
  have hram_ge : ∀ w : HeightOneSpectrum (𝓞 F⟮θ⟯), w.asIdeal.LiesOver u₀.asIdeal →
      e ≤ w.asIdeal.ramificationIdx (𝓞 F) ∧
        w.asIdeal.ramificationIdx (𝓞 F) ≤ Module.finrank F F⟮θ⟯ := fun w hw ↦ by
    have hu₀_lies : u₀.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := mem_primesOverNat_iff.mp hu₀_p
    have hw_p : w ∈ primesOverNat F⟮θ⟯ p := mem_primesOverNat_iff.mpr
      (Ideal.LiesOver.trans w.asIdeal u₀.asIdeal (Ideal.span {(p : ℤ)}))
    let θ₀ : F⟮θ⟯ := ⟨θ, mem_adjoin_simple_self F θ⟩
    have hθ₀_pow : θ₀ ^ e = (p : F⟮θ⟯) := Subtype.ext hθ
    let θ_O : 𝓞 F⟮θ⟯ := ⟨θ₀, X ^ e - C (p : ℤ), monic_X_pow_sub_C _ he.ne', by
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, eq_intCast, Int.cast_natCast, hθ₀_pow, sub_self]⟩
    have hval_eq : e * idealVal w θ_O = w.asIdeal.ramificationIdx (𝓞 F) := by
      calc e * idealVal w θ_O = idealVal w (θ_O ^ e) := (idealVal_pow w θ_O e).symm
        _ = idealVal w (p : 𝓞 F⟮θ⟯) := by
            rw [show θ_O ^ e = (p : 𝓞 F⟮θ⟯) from RingOfIntegers.ext hθ₀_pow]
        _ = w.asIdeal.ramificationIdx ℤ :=
            (idealVal_natCast_eq_ramificationIdxNat w p).trans (ramificationIdxNat_of_mem hw_p)
        _ = w.asIdeal.ramificationIdx (𝓞 F) := by
            rw [Ideal.ramificationIdx_tower u₀.asIdeal w.asIdeal, hu₀_unr, one_mul]
    have hram_pos := Ideal.ramificationIdx_pos (𝓞 F) w.asIdeal
    have hval_pos : 1 ≤ idealVal w θ_O := by
      by_contra h0; rw [show idealVal w θ_O = 0 by omega, mul_zero] at hval_eq; omega
    exact ⟨(Nat.le_mul_of_pos_right e hval_pos).trans hval_eq.le,
      Ideal.ramificationIdx_le_finrank_of_numberField w.asIdeal⟩
  obtain ⟨w₀, hw₀⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 F⟮θ⟯) u₀
  have hw₀_lies : w₀.asIdeal.LiesOver u₀.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw₀.symm⟩
  have hdeg_eq : Module.finrank F F⟮θ⟯ = e :=
    le_antisymm hdeg_le ((hram_ge w₀ hw₀_lies).1.trans (hram_ge w₀ hw₀_lies).2)
  exact ⟨hfin, hdeg_eq, fun w hw ↦ le_antisymm ((hram_ge w hw).2.trans hdeg_eq.le) (hram_ge w hw).1⟩

/-- If `p` is a rational prime unramified in `K`, `v ∈ primesOverNat K p`, `0 < e`, and `θ : Ω`
satisfies `θ ^ e = (p : Ω)`, then `[K⟮θ⟯ : K] = e` and `v` is totally ramified of index `e` in
`K⟮θ⟯`. -/
theorem finrank_and_ramificationIdx_adjoin_root_prime
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    {p : ℕ} (hp : p.Prime) (hp_dvd : ¬ (p : ℤ) ∣ NumberField.discr K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ primesOverNat K p)
    {e : ℕ} (he : 0 < e) {θ : Ω} (hθ : θ ^ e = (p : Ω)) :
    ∃ hfin : FiniteDimensional K K⟮θ⟯,
      let _ : FiniteDimensional K K⟮θ⟯ := hfin
      let _ : NumberField K⟮θ⟯ := NumberField.of_module_finite K K⟮θ⟯
      Module.finrank K K⟮θ⟯ = e ∧
      ∀ u : HeightOneSpectrum (𝓞 K⟮θ⟯),
        u.asIdeal.LiesOver v.asIdeal → u.asIdeal.ramificationIdx (𝓞 K) = e :=
  finrank_and_ramificationIdx_of_unramified_at hp hv
    (ramificationIdx_int_eq_one_of_not_dvd_discr hp hp_dvd hv) he hθ

/-- If `K` of characteristic zero contains a primitive `e`-th root of unity `ζ_e` (`0 < e`) and
`θ : Ω` satisfies `θ ^ e = algebraMap K Ω a` (`a ≠ 0`), then `K⟮θ⟯ / K` is a finite abelian Galois
extension. -/
theorem isAbelianGalois_adjoin_root_of_isPrimitiveRoot
    {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    {e : ℕ} (he : 0 < e) {ζ_e : K} (hζ : IsPrimitiveRoot ζ_e e)
    {a : K} (ha : a ≠ 0) {θ : Ω} (hθ : θ ^ e = algebraMap K Ω a) :
    FiniteDimensional K K⟮θ⟯ ∧ IsAbelianGalois K K⟮θ⟯ := by
  classical
  have : NeZero e := ⟨he.ne'⟩
  have hroot : aeval θ (X ^ e - C a) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hθ, sub_self]
  have hfin : FiniteDimensional K K⟮θ⟯ :=
    adjoin.finiteDimensional ⟨X ^ e - C a, monic_X_pow_sub_C a he.ne', hroot⟩
  let θ₀ : K⟮θ⟯ := ⟨θ, mem_adjoin_simple_self K θ⟩
  have hθ₀_pow : θ₀ ^ e = algebraMap K K⟮θ⟯ a := Subtype.ext hθ
  have hθ₀_ne : θ₀ ≠ 0 := fun h0 ↦ ha ((algebraMap K K⟮θ⟯).injective
    ((hθ₀_pow.symm.trans (by rw [h0, zero_pow he.ne'])).trans (map_zero _).symm))
  let ζ₀ : K⟮θ⟯ := algebraMap K K⟮θ⟯ ζ_e
  have hζ₀ : IsPrimitiveRoot ζ₀ e := hζ.map_of_injective (algebraMap K K⟮θ⟯).injective
  let Q : K⟮θ⟯[X] := (X ^ e - C a).map (algebraMap K K⟮θ⟯)
  have hQ_eq : Q = X ^ e - C (algebraMap K K⟮θ⟯ a) := by simp [Q]
  have hQ_ne : Q ≠ 0 := hQ_eq ▸ X_pow_sub_C_ne_zero he _
  let f : Fin e → K⟮θ⟯ := fun k ↦ ζ₀ ^ (k : ℕ) * θ₀
  have hf_inj : Function.Injective f := fun i j hij ↦
    Fin.ext (hζ₀.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr i.2))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr j.2)) (mul_right_cancel₀ hθ₀_ne hij))
  have hsub_roots : (Finset.univ.image f).val ≤ Q.roots := by
    rw [Finset.val_le_iff_val_subset]
    intro z hz
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hz)
    rw [mem_roots hQ_ne, IsRoot.def, hQ_eq, eval_sub, eval_pow, eval_X, eval_C, mul_pow,
      ← pow_mul, mul_comm (k : ℕ) e, pow_mul, hζ₀.pow_eq_one, one_pow, one_mul, hθ₀_pow, sub_self]
  have hQ_spl : Q.Splits := splits_iff_card_roots.mpr <| le_antisymm (card_roots' Q) <| by
    calc Q.natDegree = e := by rw [hQ_eq, natDegree_X_pow_sub_C]
      _ = (Finset.univ.image f).card := by
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
      _ ≤ Q.roots.card := Multiset.card_le_card hsub_roots
  have hmin_spl : ((minpoly K θ₀).map (algebraMap K K⟮θ⟯)).Splits :=
    hQ_spl.of_dvd hQ_ne (Polynomial.map_dvd (algebraMap K K⟮θ⟯)
      (minpoly.dvd K θ₀ (by rw [map_sub, map_pow, aeval_X, aeval_C, hθ₀_pow, sub_self])))
  have hsplit : (minpoly K θ₀).IsSplittingField K K⟮θ⟯ := by
    refine isSplittingField_iff_intermediateField.mpr ⟨hmin_spl, eq_top_iff.mpr fun x _ ↦ ?_⟩
    have htop : (K⟮θ₀⟯ : IntermediateField K K⟮θ⟯) = ⊤ :=
      (IntermediateField.map_injective K⟮θ⟯.val).eq_iff.mp
        (by rw [adjoin_map, Set.image_singleton]; ext z; simp [θ₀])
    exact IntermediateField.adjoin_simple_le_iff.mpr
      (subset_adjoin K _ (mem_rootSet.mpr
        ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral θ₀), minpoly.aeval K θ₀⟩))
      (htop ▸ trivial)
  have : Normal K K⟮θ⟯ := Normal.of_isSplittingField (minpoly K θ₀)
  have : IsGalois K K⟮θ⟯ := ⟨⟩
  have hσ_mul : ∀ σ : Gal(K⟮θ⟯/K), ∃ c : K, σ θ₀ = algebraMap K K⟮θ⟯ c * θ₀ := fun σ ↦ by
    have hpow1 : (σ θ₀ / θ₀) ^ e = 1 := by
      rw [div_pow, ← map_pow, hθ₀_pow, σ.commutes,
        div_self ((map_ne_zero (algebraMap K K⟮θ⟯)).mpr ha)]
    obtain ⟨k, -, hk⟩ := hζ₀.eq_pow_of_pow_eq_one hpow1
    exact ⟨ζ_e ^ k, by
      rw [map_pow, show algebraMap K K⟮θ⟯ ζ_e = ζ₀ from rfl, hk, div_mul_cancel₀ _ hθ₀_ne]⟩
  have : IsMulCommutative Gal(K⟮θ⟯/K) := .of_comm fun σ τ ↦ by
    obtain ⟨cσ, hcσ⟩ := hσ_mul σ
    obtain ⟨cτ, hcτ⟩ := hσ_mul τ
    have hθ_eq : σ (τ θ₀) = τ (σ θ₀) := by
      rw [hcτ, map_mul, σ.commutes, hcσ, map_mul, τ.commutes, hcτ]; ring
    have hhom : K⟮θ⟯.val.comp (σ * τ).toAlgHom = K⟮θ⟯.val.comp (τ * σ).toAlgHom :=
      IntermediateField.adjoin_algHom_ext K fun x hx ↦ by
        obtain rfl := Set.mem_singleton_iff.mp hx; exact congrArg Subtype.val hθ_eq
    exact AlgEquiv.ext fun x ↦ K⟮θ⟯.val.injective (AlgHom.congr_fun hhom x)
  exact ⟨hfin, {}⟩

/-- When `K` contains a primitive `d!`-th root of unity `ζ`, `L ≤ boundedAbelianCompositum K Ω d`
is finite over `K`, `e ∣ d!` (`0 < e`), and `θ ^ e = (p : Ω)` (`p ≠ 0`), the compositum
`L ⊔ K⟮θ⟯` is a finite abelian Galois extension of `K`. -/
theorem isAbelianGalois_sup_adjoin_root
    {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    {d : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ d.factorial)
    {L : IntermediateField K Ω} [FiniteDimensional K L]
    (hL : L ≤ boundedAbelianCompositum K Ω d)
    {p e : ℕ} (hp0 : p ≠ 0) (he : 0 < e) (hed : e ∣ d.factorial)
    {θ : Ω} (hθ : θ ^ e = (p : Ω)) :
    FiniteDimensional K ↥(L ⊔ K⟮θ⟯) ∧ IsAbelianGalois K ↥(L ⊔ K⟮θ⟯) := by
  have hζ_e : IsPrimitiveRoot (ζ ^ (d.factorial / e)) e :=
    hζ.pow (Nat.factorial_pos d) (Nat.div_mul_cancel hed).symm
  obtain ⟨hfinθ, habθ⟩ := isAbelianGalois_adjoin_root_of_isPrimitiveRoot he hζ_e
    (Nat.cast_ne_zero.mpr hp0) (show θ ^ e = algebraMap K Ω (p : K) by simpa using hθ)
  have : FiniteDimensional K K⟮θ⟯ := hfinθ
  have habL : IsAbelianGalois K L := isAbelianGalois_of_le_boundedAbelianCompositum hL
  refine ⟨inferInstance, ?_⟩
  rw [show L ⊔ K⟮θ⟯ = sSup ({L, K⟮θ⟯} : Set (IntermediateField K Ω)) from sSup_pair.symm]
  exact isAbelianGalois_sSup _ fun E hE ↦ by rcases hE with rfl | rfl <;> assumption

/-- In a field tower `K / E / M`, if a height-one prime `w` of `𝓞 M` lies over `v` of `𝓞 K`, then
`w.under (𝓞 E)` lies over `v`. -/
theorem under_liesOver_of_tower
    {K E M : Type*} [Field K] [Field E] [Field M] [Algebra K E] [Algebra E M] [Algebra K M]
    [IsScalarTower K E M] {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 M)}
    (hw : w.asIdeal.LiesOver v.asIdeal) : (w.under (𝓞 E)).asIdeal.LiesOver v.asIdeal := by
  have : IsScalarTower (𝓞 K) (𝓞 E) (𝓞 M) :=
    IsScalarTower.of_algebraMap_eq fun z ↦
      RingOfIntegers.ext (IsScalarTower.algebraMap_apply K E M (z : K))
  refine ⟨?_⟩
  have hcomp : (w.under (𝓞 E)).asIdeal.under (𝓞 K) = w.asIdeal.under (𝓞 K) := by
    simp only [Ideal.under_def, HeightOneSpectrum.under_asIdeal, Ideal.comap_comap,
      ← IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 E) (𝓞 M)]
  rw [hcomp, hw.over]

/-- In an abelian Galois extension `M / K` of number fields, any two height-one primes `w₁, w₂` of
`𝓞 M` lying over `v` of `𝓞 K` have equal inertia subgroups in `Gal(M/K)`. -/
theorem inertia_eq_of_isAbelianGalois
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    [IsAbelianGalois K M] {v : HeightOneSpectrum (𝓞 K)}
    {w₁ w₂ : HeightOneSpectrum (𝓞 M)} (hw₁ : w₁.asIdeal.LiesOver v.asIdeal)
    (hw₂ : w₂.asIdeal.LiesOver v.asIdeal) :
    w₁.asIdeal.inertia Gal(M/K) = w₂.asIdeal.inertia Gal(M/K) := by
  have : IsGaloisGroup Gal(M/K) (𝓞 K) (𝓞 M) := IsGaloisGroup.of_isFractionRing _ _ _ K M
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w₁.asIdeal w₂.asIdeal Gal(M/K)
  rw [← hτ]; ext g
  rw [Ideal.mem_inertia_pointwise_smul_iff, mul_comm' τ⁻¹ g, mul_assoc, inv_mul_cancel, mul_one]

private lemma pow_natCard_eq_one_of_finite {G : Type*} [Group G] [Finite G] (g : G) :
    g ^ Nat.card G = 1 := by
  let _ := Fintype.ofFinite G; rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one

private lemma restrictNormalHom_prod_injective
    {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (E₁ E₂ : IntermediateField K Ω) [Normal K E₁] [Normal K E₂] :
    Function.Injective
      ((inclusion (le_sup_left : E₁ ≤ E₁ ⊔ E₂)).restrictNormalHom.prod
        (inclusion (le_sup_right : E₂ ≤ E₁ ⊔ E₂)).restrictNormalHom) := fun σ₁ σ₂ hσ ↦ by
  let M := ↥(E₁ ⊔ E₂)
  let F_eq : IntermediateField K M := fixedField (Subgroup.zpowers (σ₁⁻¹ * σ₂))
  have hmem : ∀ z : M, σ₁ z = σ₂ z → z ∈ F_eq := fun z hz ↦ by
    rw [mem_fixedField_iff]
    refine (Subgroup.zpowers_le (G := Gal(M/K)) (H := MulAction.stabilizer Gal(M/K) z)).mpr ?_
    change σ₁.symm (σ₂ z) = z; rw [← hz, AlgEquiv.symm_apply_apply]
  have hle_sub : ∀ (E : IntermediateField K Ω) [Normal K E] (hle : E ≤ E₁ ⊔ E₂),
      (inclusion hle).restrictNormalHom σ₁ = (inclusion hle).restrictNormalHom σ₂ →
        E ≤ F_eq.map (E₁ ⊔ E₂).val := fun E _ hle heq y hy ↦ by
    have h := AlgEquiv.congr_fun heq ⟨y, hy⟩
    have c₁ := (inclusion hle).restrictNormalHom_commutes σ₁ ⟨y, hy⟩
    have c₂ := (inclusion hle).restrictNormalHom_commutes σ₂ ⟨y, hy⟩
    refine ⟨⟨y, hle hy⟩, hmem _ (Subtype.ext ?_), rfl⟩
    exact (congrArg Subtype.val c₁).symm.trans
      ((congrArg (fun z : E ↦ (z : Ω)) h).trans (congrArg Subtype.val c₂))
  refine AlgEquiv.ext fun x ↦ ?_
  obtain ⟨z, hz, hzx⟩ := sup_le (hle_sub E₁ le_sup_left (congrArg Prod.fst hσ))
    (hle_sub E₂ le_sup_right (congrArg Prod.snd hσ)) x.2
  have hzx' : z = x := Subtype.ext hzx
  rw [← hzx']
  have hfix : (σ₁⁻¹ * σ₂) z = z := (mem_fixedField_iff _ z).mp hz _ (Subgroup.mem_zpowers _)
  exact ((AlgEquiv.apply_symm_apply σ₁ (σ₂ z)).symm.trans (congrArg σ₁ hfix)).symm

/-- **Tame Abhyankar step for `L ⊔ K⟮θ⟯`**: for `L ≤ boundedAbelianCompositum K Ω d` finite over
`K`, a rational prime `p > d` unramified in `K`, a place `v ∈ primesOverNat K p`, ramification
index `e = v.asIdeal.ramificationIdxIn (𝓞 L)`, and `θ : Ω` with `θ ^ e = (p : Ω)` (where `K`
contains a primitive `d!`-th root of unity `ζ`), every prime `w` of `𝓞 ↥(L ⊔ K⟮θ⟯)` over `v` has
`w.asIdeal.ramificationIdx (𝓞 K) = e` and `Nat.card (w.asIdeal.inertia Gal(↥(L ⊔ K⟮θ⟯)/K)) = e`,
and all primes `w` over `v` share the same inertia subgroup. -/
theorem ramificationIdx_sup_adjoin_root_eq
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [Normal K Ω]
    {d : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ d.factorial)
    {L : IntermediateField K Ω} [FiniteDimensional K L]
    (hL : L ≤ boundedAbelianCompositum K Ω d)
    {p : ℕ} (hp : p.Prime) (hpd : d < p) (hp_dvd : ¬ (p : ℤ) ∣ NumberField.discr K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ primesOverNat K p) {θ : Ω}
    (hθ : θ ^ (let _ : NumberField L := NumberField.of_module_finite K L
      v.asIdeal.ramificationIdxIn (𝓞 L)) = (p : Ω)) :
    let _ : NumberField L := NumberField.of_module_finite K L
    let e := v.asIdeal.ramificationIdxIn (𝓞 L)
    0 < e ∧ e ∣ d.factorial ∧
    ∃ (hfinM : FiniteDimensional K ↥(L ⊔ K⟮θ⟯)) (habM : IsAbelianGalois K ↥(L ⊔ K⟮θ⟯)),
      let _ : FiniteDimensional K ↥(L ⊔ K⟮θ⟯) := hfinM
      let _ : IsGalois K ↥(L ⊔ K⟮θ⟯) := habM.toIsGalois
      let _ : NumberField ↥(L ⊔ K⟮θ⟯) := NumberField.of_module_finite K ↥(L ⊔ K⟮θ⟯)
      (∀ w : HeightOneSpectrum (𝓞 ↥(L ⊔ K⟮θ⟯)),
        w.asIdeal.LiesOver v.asIdeal →
          w.asIdeal.ramificationIdx (𝓞 K) = e ∧
            Nat.card (w.asIdeal.inertia Gal(↥(L ⊔ K⟮θ⟯)/K)) = e) ∧
      (∀ w₁ w₂ : HeightOneSpectrum (𝓞 ↥(L ⊔ K⟮θ⟯)),
        w₁.asIdeal.LiesOver v.asIdeal → w₂.asIdeal.LiesOver v.asIdeal →
          w₁.asIdeal.inertia Gal(↥(L ⊔ K⟮θ⟯)/K) = w₂.asIdeal.inertia Gal(↥(L ⊔ K⟮θ⟯)/K)) := by
  let _ : NumberField L := NumberField.of_module_finite K L
  have habL : IsAbelianGalois K L := isAbelianGalois_of_le_boundedAbelianCompositum hL
  let _ : IsGalois K L := habL.toIsGalois
  have : IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ K L
  let e : ℕ := v.asIdeal.ramificationIdxIn (𝓞 L)
  obtain ⟨wL₀, hwL₀⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v
  have hwL₀_lies : wL₀.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hwL₀.symm⟩
  have he_eq_wL₀ : e = wL₀.asIdeal.ramificationIdx (𝓞 K) :=
    Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal wL₀.asIdeal Gal(L/K)
  have he_pos : 0 < e := he_eq_wL₀ ▸ Ideal.ramificationIdx_pos (𝓞 K) wL₀.asIdeal
  have hv_p : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := mem_primesOverNat_iff.mp hv
  have hed : e ∣ d.factorial := he_eq_wL₀ ▸ lem_basic_part_two hL hp hpd wL₀
    (Ideal.LiesOver.trans wL₀.asIdeal v.asIdeal (Ideal.span {(p : ℤ)}))
  obtain ⟨hfinθ, hdegθ, hramθ⟩ :=
    finrank_and_ramificationIdx_adjoin_root_prime hp hp_dvd hv he_pos hθ
  let _ : FiniteDimensional K K⟮θ⟯ := hfinθ
  let _ : NumberField K⟮θ⟯ := NumberField.of_module_finite K K⟮θ⟯
  obtain ⟨_, habθ⟩ := isAbelianGalois_adjoin_root_of_isPrimitiveRoot he_pos
    (hζ.pow (Nat.factorial_pos d) (Nat.div_mul_cancel hed).symm)
    (Nat.cast_ne_zero.mpr hp.ne_zero) (show θ ^ e = algebraMap K Ω (p : K) by simpa using hθ)
  let _ : IsGalois K K⟮θ⟯ := habθ.toIsGalois
  obtain ⟨hfinM, habM⟩ := isAbelianGalois_sup_adjoin_root hζ hL hp.ne_zero he_pos hed hθ
  let M := ↥(L ⊔ K⟮θ⟯)
  let _ : FiniteDimensional K M := hfinM
  let _ : IsAbelianGalois K M := habM
  let _ : NumberField M := NumberField.of_module_finite K M
  have hΦ_inj := restrictNormalHom_prod_injective L K⟮θ⟯
  have hcard_θ : Nat.card Gal(K⟮θ⟯/K) = e := (IsGalois.card_aut_eq_finrank K K⟮θ⟯).trans hdegθ
  have hndvd_M : ¬ p ∣ Nat.card Gal(M/K) := fun hpM ↦ by
    have hdvd_prod : Nat.card Gal(M/K) ∣ Nat.card Gal(L/K) * Nat.card Gal(K⟮θ⟯/K) :=
      Nat.card_prod (α := Gal(L/K)) (β := Gal(K⟮θ⟯/K)) ▸ Subgroup.card_dvd_of_injective _ hΦ_inj
    have hp_fac : ∀ m : ℕ, p ∣ m.factorial → p ≤ m := fun m ↦ by
      induction m with
      | zero => exact fun h0 ↦ absurd h0 hp.not_dvd_one
      | succ m ih =>
        rw [Nat.factorial_succ, hp.dvd_mul]
        rintro (h1 | h2); · exact Nat.le_of_dvd (Nat.succ_pos m) h1
        · exact (ih h2).trans (Nat.le_succ m)
    rcases hp.dvd_mul.mp (hpM.trans hdvd_prod) with hpL | hpθ
    · exact not_prime_dvd_card_galoisGroup_of_le_boundedDegreeCompositum
        (hL.trans (boundedAbelianCompositum_le_boundedDegreeCompositum d)) hp hpd hpL
    · have := hp_fac d ((hcard_θ ▸ hpθ).trans hed); omega
  refine ⟨he_pos, hed, hfinM, habM, ⟨fun w hw ↦ ?_, fun _ _ hw₁ hw₂ ↦
    inertia_eq_of_isAbelianGalois hw₁ hw₂⟩⟩
  have hcyc : IsCyclic (w.asIdeal.inertia Gal(M/K)) := inertia_isCyclic_of_not_dvd_card hndvd_M w
    (Ideal.LiesOver.trans w.asIdeal v.asIdeal (Ideal.span {(p : ℤ)}))
  let _ : Algebra L M := (inclusion (le_sup_left : L ≤ L ⊔ K⟮θ⟯)).toRingHom.toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra K⟮θ⟯ M := (inclusion (le_sup_right : K⟮θ⟯ ≤ L ⊔ K⟮θ⟯)).toRingHom.toAlgebra
  have : IsScalarTower K K⟮θ⟯ M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let wL := w.under (𝓞 L)
  have hwL_v : wL.asIdeal.LiesOver v.asIdeal := under_liesOver_of_tower (E := L) hw
  have hwL_card : Nat.card (wL.asIdeal.inertia Gal(L/K)) = e :=
    (Ideal.card_inertia_eq_ramificationIdx (𝓞 K) Gal(L/K) wL.asIdeal).trans
      (Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal wL.asIdeal Gal(L/K)).symm
  have hpow_e : ∀ σ ∈ w.asIdeal.inertia Gal(M/K), σ ^ e = 1 := fun σ hσ ↦ hΦ_inj <| by
    rw [map_pow, map_one]
    let σL := (inclusion (le_sup_left : L ≤ L ⊔ K⟮θ⟯)).restrictNormalHom σ
    let σθ := (inclusion (le_sup_right : K⟮θ⟯ ≤ L ⊔ K⟮θ⟯)).restrictNormalHom σ
    have hσL_in : σL ∈ wL.asIdeal.inertia Gal(L/K) := by
      rw [Ideal.mem_inertia] at hσ ⊢
      intro y; change σL • y - y ∈ w.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M))
      rw [Ideal.mem_comap, map_sub]
      have hsmul : algebraMap (𝓞 L) (𝓞 M) (σL • y) = σ • algebraMap (𝓞 L) (𝓞 M) y := by
        apply RingOfIntegers.ext; apply Subtype.ext
        have h1 := NumberField.algebraMap_smul_eq_apply σ (algebraMap (𝓞 L) (𝓞 M) y)
        have h2 := NumberField.algebraMap_smul_eq_apply σL y
        change (algebraMap (𝓞 L) L (σL • y) : Ω) =
          ((algebraMap (𝓞 M) M (σ • algebraMap (𝓞 L) (𝓞 M) y)) : Ω)
        rw [h1, h2]
        exact congrArg Subtype.val
          ((inclusion (le_sup_left : L ≤ L ⊔ K⟮θ⟯)).restrictNormalHom_commutes σ
            (algebraMap (𝓞 L) L y))
      rw [hsmul]; exact hσ (algebraMap (𝓞 L) (𝓞 M) y)
    exact Prod.ext (congrArg Subtype.val
        (hwL_card ▸ pow_natCard_eq_one_of_finite (⟨σL, hσL_in⟩ : wL.asIdeal.inertia Gal(L/K))))
      (hcard_θ ▸ pow_natCard_eq_one_of_finite σθ)
  obtain ⟨⟨g, hg⟩, hgen⟩ := IsCyclic.exists_generator (α := w.asIdeal.inertia Gal(M/K))
  have hcard_dvd_e : Nat.card (w.asIdeal.inertia Gal(M/K)) ∣ e := by
    have hord_eq : orderOf (⟨g, hg⟩ : w.asIdeal.inertia Gal(M/K)) =
        Nat.card (w.asIdeal.inertia Gal(M/K)) := by
      rw [← Nat.card_zpowers (⟨g, hg⟩ : w.asIdeal.inertia Gal(M/K)),
        show Subgroup.zpowers (⟨g, hg⟩ : w.asIdeal.inertia Gal(M/K)) = ⊤ from
          eq_top_iff.mpr fun x _ ↦ hgen x, Subgroup.card_top]
    exact hord_eq ▸ orderOf_dvd_of_pow_eq_one (Subtype.ext (hpow_e g hg))
  have hcard_eq_ram := Ideal.card_inertia_eq_ramificationIdx (𝓞 K) Gal(M/K) w.asIdeal
  have huθ_v : (w.under (𝓞 K⟮θ⟯)).asIdeal.LiesOver v.asIdeal :=
    under_liesOver_of_tower (E := K⟮θ⟯) hw
  have he_dvd_ram : e ∣ w.asIdeal.ramificationIdx (𝓞 K) := by
    have htower := Ideal.ramificationIdx_tower (w.under (𝓞 K⟮θ⟯)).asIdeal w.asIdeal (R := 𝓞 K)
    rw [hramθ _ huθ_v] at htower; exact ⟨_, htower⟩
  have hram_eq := Nat.dvd_antisymm (hcard_eq_ram ▸ hcard_dvd_e) he_dvd_ram
  exact ⟨hram_eq, hcard_eq_ram.trans hram_eq⟩

end KummerRadicalAndAbhyankar

end Papers.arxiv_2310_11337
