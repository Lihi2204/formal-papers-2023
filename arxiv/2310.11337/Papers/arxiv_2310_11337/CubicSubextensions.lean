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

public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.FieldTheory.Galois.Abelian
public import Papers.arxiv_2310_11337.PrimeRootTower
public import Papers.arxiv_2310_11337.RamificationBasic

import PaperLib.NumberTheory.NumberField.NormValuation
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.Cyclotomic.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Hermite
import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Tower
import TauCeti.NumberTheory.NumberField.Discriminant.Relative

/-!
# Cubic Subextensions of $K^{(3)}$, Non-Abelian Witnesses, and Gal–Grizzard Compositum Structure

This module formalizes the cubic subextension results in Sections 1 and 3 of Martin Widmer's *"On
the Northcott property for infinite extensions"* (`arXiv:2310.11337v1`, *Ess. Number Th.* 2
(2023), 1–14) under standard Lean axioms:

1. **Concrete non-abelian infinite-degree witness in $\mathbb{Q}^{(3)}$ (Section 1, L473–474)**:
   $L = \mathbb{Q}(p_0^{1/3}, p_1^{1/3}, \dots) \subseteq \mathbb{Q}^{(3)}$ with
   $p_n = \mathrm{nth}\,\mathrm{Prime}\,(n + 2)$ satisfies `¬ FiniteDimensional ℚ L`,
   `¬ IsAbelianGalois ℚ L`, and `Field.HasPropertyN`
   (`exists_nonAbelian_infinite_cube_root_tower_hasPropertyN`).
2. **Gal and Grizzard's Galois cubic compositum theorem (Section 3, L800–801)**:
   every finite Galois subextension $M / K$ inside $K^{(3)}$ is a finite compositum of intermediate
   fields of degree at most $3$ over $K$
   (`exists_iSup_eq_finrank_le_three_of_isGalois_of_le_boundedDegreeCompositum`).
3. **Ramified-prime divergence on Galois subfields of $K^{(3)}$ and on $K^{(3)}_G$ (Section 3,
   L801–802)**: for $\alpha \in K^{(3)}_G$, $M = K(\alpha)$ is a finite Galois subfield of
   $K^{(3)}$ (`galoisCubicElements_adjoin_mem_galois_boundedDegreeCompositum`), and $p_M \to \infty$
   along `Filter.cofinite` (`tendsto_largestRamifiedPrime_galois_boundedDegreeCompositum_three`,
   `tendsto_largestRamifiedPrime_galoisCubicElements`).

## Main declarations

* Non-abelian witness (`namespace Papers.«arxiv-2310.11337»`): `shiftedPrimeSeq`,
  `shiftedPrimeSeq_def`, `adjoin_cube_roots_shiftedPrimeSeq_le_boundedDegreeCompositum`,
  `not_finiteDimensional_adjoin_cube_roots_shiftedPrimeSeq`,
  `not_isAbelianGalois_adjoin_cube_roots_shiftedPrimeSeq`,
  `hasPropertyN_adjoin_cube_roots_shiftedPrimeSeq`,
  `exists_nonAbelian_infinite_cube_root_tower_hasPropertyN`.
* Compositum and ramification theorems for $K^{(3)}$ and $K^{(3)}_G$:
  `exists_iSup_eq_finrank_le_three_of_isGalois_of_le_boundedDegreeCompositum`,
  `galoisCubicElements_adjoin_mem_galois_boundedDegreeCompositum`,
  `tendsto_largestRamifiedPrime_galois_boundedDegreeCompositum_three`,
  `tendsto_largestRamifiedPrime_galoisCubicElements`.

## Source correspondence

* `NforAb_rev.tex` (`arXiv:2310.11337v1`): Section 1 (L473–474) and
  Section 3 (L800–803).
-/

public section

open Filter IntermediateField IsDedekindDomain Module NumberField Polynomial
open scoped NumberField

namespace Papers.arxiv_2310_11337

/-! ### 1. Concrete Non-Abelian Infinite-Degree Witness (`L473–474`) -/

section NonAbelianWitness

private lemma finrank_field_mul (K F E : Type*) [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E] :
    Module.finrank K F * Module.finrank F E = Module.finrank K E := Module.finrank_mul_finrank K F E

/-- The shifted prime sequence $p_n = \mathrm{nth}\,\mathrm{Prime}\,(n + 2)$ ($5, 7, 11, \dots$). -/
noncomputable def shiftedPrimeSeq (n : ℕ) : ℕ := Nat.nth Nat.Prime (n + 2)

/-- Unfolding lemma for `shiftedPrimeSeq`. -/
theorem shiftedPrimeSeq_def (n : ℕ) : shiftedPrimeSeq n = Nat.nth Nat.Prime (n + 2) := by
  rw [shiftedPrimeSeq]

private lemma strictMono_shiftedPrimeSeq : StrictMono shiftedPrimeSeq :=
  fun _ _ h ↦ Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.add_lt_add_right h 2)

private lemma prime_shiftedPrimeSeq (n : ℕ) : (shiftedPrimeSeq n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n + 2)

private lemma shiftedPrimeSeq_zero : shiftedPrimeSeq 0 = 5 := Nat.nth_prime_two_eq_five

private lemma five_le_shiftedPrimeSeq (n : ℕ) : 5 ≤ shiftedPrimeSeq n := by
  rw [← shiftedPrimeSeq_zero]; exact strictMono_shiftedPrimeSeq.monotone (Nat.zero_le n)

/-- Every field $\mathbb{Q}(r_0, r_1, \dots)$ generated by cube roots $r_n^3 = p_n$ of
`shiftedPrimeSeq` lies inside $\mathbb{Q}^{(3)}$ (`boundedDegreeCompositum ℚ Ω 3`). -/
theorem adjoin_cube_roots_shiftedPrimeSeq_le_boundedDegreeCompositum
    {Ω : Type*} [Field Ω] [Algebra ℚ Ω] {r : ℕ → Ω}
    (hr : ∀ n, r n ^ 3 = (shiftedPrimeSeq n : Ω)) :
    IntermediateField.adjoin ℚ (Set.range r) ≤ IntermediateField.boundedDegreeCompositum ℚ Ω 3 := by
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨n, rfl⟩
  have hint : IsIntegral ℚ (r n) :=
    ⟨X ^ 3 - C (shiftedPrimeSeq n : ℚ), monic_X_pow_sub_C _ (by decide), by simp [hr n]⟩
  let _ : FiniteDimensional ℚ ↥ℚ⟮r n⟯ := IntermediateField.adjoin.finiteDimensional hint
  have hdeg : Module.finrank ℚ ↥ℚ⟮r n⟯ ≤ 3 := by
    rw [IntermediateField.adjoin.finrank hint]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ (r n) (by simp [hr n]))
      (monic_X_pow_sub_C (shiftedPrimeSeq n : ℚ) (by decide)).ne_zero).trans_eq
      (natDegree_X_pow_sub_C _)
  exact IsConcreteLE.le_iff.mp (IntermediateField.le_boundedDegreeCompositum ℚ⟮r n⟯ hdeg)
    (IntermediateField.mem_adjoin_simple_self ℚ (r n))

/-- The cube-root extension $\mathbb{Q}(p_0^{1/3}, p_1^{1/3}, \dots)$ has infinite degree over
$\mathbb{Q}$. -/
theorem not_finiteDimensional_adjoin_cube_roots_shiftedPrimeSeq
    {Ω : Type*} [Field Ω] [Algebra ℚ Ω] {r : ℕ → Ω}
    (hr : ∀ n, r n ^ 3 = (shiftedPrimeSeq n : Ω)) :
    ¬ FiniteDimensional ℚ ↥(IntermediateField.adjoin ℚ (Set.range r)) := by
  let d₃ : ℕ → ℕ := fun _ ↦ 3
  have h3 : ∀ m : ℕ, 1 ≤ d₃ m := fun _ ↦ by decide
  have : ∀ m, FiniteDimensional ℚ ↥(prefixField ℚ r m) :=
    finiteDimensional_prefixField ℚ (d := d₃) h3 hr
  have : ∀ m, NumberField ↥(prefixField ℚ r m) := fun m ↦
    @NumberField.of_module_finite ℚ ↥(prefixField ℚ r m) _ _ _ (prefixField ℚ r m).algebra _
  let e0 : ℚ ≃+* ↥(prefixField ℚ r 0) :=
    RingEquiv.ofBijective (algebraMap ℚ ↥(prefixField ℚ r 0))
      ⟨RingHom.injective _, fun ⟨x, hx⟩ ↦ by
        rw [prefixField_zero, IntermediateField.mem_bot] at hx
        obtain ⟨q, rfl⟩ := hx; exact ⟨q, Subtype.ext (by simp)⟩⟩
  have hd0 : (NumberField.discr ↥(prefixField ℚ r 0)).natAbs = 1 := by
    rw [← NumberField.discr_eq_discr_of_ringEquiv ℚ e0, NumberField.discr_rat]; rfl
  have hlt : ∀ n : ℕ, prefixField ℚ r n < prefixField ℚ r (n + 1) := fun n ↦ by
    have hunr : shiftedPrimeSeq n ∉ NumberField.ramifiedPrimes ↥(prefixField ℚ r n) :=
      prefixField_notMem_ramifiedPrimes strictMono_shiftedPrimeSeq prime_shiftedPrimeSeq h3 hr
        (N₀ := 0) (fun j _ ↦ by have := five_le_shiftedPrimeSeq j; dsimp [d₃]; omega)
        (Nat.zero_le n) (by rw [hd0]; have := five_le_shiftedPrimeSeq n; omega)
    exact prime_root_step_lt (prefixField_mono ℚ r (Nat.le_succ n))
      (prime_shiftedPrimeSeq n) (by decide) hunr (prefixField_succ ℚ r n) (hr n)
  rw [← iSup_prefixField_eq_adjoin_range]
  exact not_finiteDimensional_iSup_of_strictMono (strictMono_nat_of_lt_succ hlt)

/-- The cube-root extension $\mathbb{Q}(p_0^{1/3}, p_1^{1/3}, \dots)$ is not an abelian Galois
extension of $\mathbb{Q}$ (`¬ IsAbelianGalois ℚ L`). -/
theorem not_isAbelianGalois_adjoin_cube_roots_shiftedPrimeSeq
    {Ω : Type*} [Field Ω] [Algebra ℚ Ω] {r : ℕ → Ω}
    (hr : ∀ n, r n ^ 3 = (shiftedPrimeSeq n : Ω)) :
    ¬ IsAbelianGalois ℚ ↥(IntermediateField.adjoin ℚ (Set.range r)) := by
  intro hab
  let L := IntermediateField.adjoin ℚ (Set.range r)
  let x₀ : ↥L := ⟨r 0, IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩⟩
  have hx₀_pow : x₀ ^ 3 = (5 : ↥L) :=
    Subtype.ext (by change r 0 ^ 3 = ((5 : ℕ) : Ω); simpa [shiftedPrimeSeq_zero] using hr 0)
  let E₀ : IntermediateField ℚ ↥L := ℚ⟮x₀⟯
  have hx₀_int : IsIntegral ℚ x₀ :=
    ⟨X ^ 3 - C (5 : ℚ), monic_X_pow_sub_C _ (by decide), by simp [hx₀_pow]⟩
  let _ : FiniteDimensional ℚ ↥E₀ := IntermediateField.adjoin.finiteDimensional hx₀_int
  let _ : NumberField ↥E₀ := NumberField.of_module_finite ℚ ↥E₀
  have hnorm_E₀ : Normal ℚ ↥E₀ :=
    (inferInstance : IsAbelianGalois ℚ ↥E₀).toIsGalois.to_normal
  let g : ↥E₀ := IntermediateField.AdjoinSimple.gen ℚ x₀
  have hg_top : ℚ⟮g⟯ = (⊤ : IntermediateField ℚ ↥E₀) :=
    IntermediateField.adjoin_adjoinSimple_gen_eq_top x₀
  have hg_pow : g ^ 3 = (5 : ↥E₀) := Subtype.ext hx₀_pow
  have hg_ne : g ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide)] at hg_pow; exact (by norm_num : (5 : ↥E₀) ≠ 0) hg_pow.symm
  obtain ⟨hdeg3, hmin⟩ := finrank_of_unramified_prime_root (by decide : Nat.Prime 5) (by decide)
    (by simp : (5 : ℕ) ∉ NumberField.ramifiedPrimes ℚ) hg_top hg_pow
  have hcard : Fintype.card ((minpoly ℚ g).rootSet ↥E₀) = 3 := by
    rw [Polynomial.card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable ℚ g)
      (hnorm_E₀.splits g), hmin, natDegree_X_pow_sub_C]
  have hex_y : ∃ y : (minpoly ℚ g).rootSet ↥E₀, y.1 ≠ g := by
    by_contra huniq; push Not at huniq
    have hsub : Subsingleton ((minpoly ℚ g).rootSet ↥E₀) :=
      ⟨fun a b ↦ Subtype.ext ((huniq a).trans (huniq b).symm)⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr hsub; omega
  obtain ⟨⟨y, hy_mem⟩, hy_ne⟩ := hex_y
  have hy_pow : y ^ 3 = (5 : ↥E₀) := by
    have hy_aeval := (Polynomial.mem_rootSet.mp hy_mem).2
    rwa [hmin, map_sub, map_pow, aeval_X, aeval_C, map_natCast, sub_eq_zero] at hy_aeval
  let ζ : ↥E₀ := y / g
  have hζ_ne1 : ζ ≠ 1 := fun h1 ↦ hy_ne ((div_eq_one_iff_eq hg_ne).mp h1)
  have hζ_pow : ζ ^ 3 = 1 := by rw [div_pow, hy_pow, hg_pow, div_self (by norm_num)]
  have hζ_quad : ζ ^ 2 + ζ + 1 = 0 := by
    have hfac : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hζ_pow
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζ_ne1)
  have hcyc_eq : Polynomial.cyclotomic 3 ℚ = X ^ 2 + X + 1 := Polynomial.cyclotomic_three ℚ
  have hcyc_irr : Irreducible (X ^ 2 + X + 1 : ℚ[X]) :=
    hcyc_eq ▸ Polynomial.cyclotomic.irreducible_rat (n := 3) (by decide)
  have hcyc_mon : (X ^ 2 + X + 1 : ℚ[X]).Monic := hcyc_eq ▸ Polynomial.cyclotomic.monic 3 ℚ
  have hζ_int : IsIntegral ℚ ζ := ⟨X ^ 2 + X + 1, hcyc_mon, by simp [hζ_quad]⟩
  have hmin_ζ : minpoly ℚ ζ = X ^ 2 + X + 1 :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic hζ_int) hcyc_mon
      (Irreducible.associated_of_dvd (minpoly.irreducible hζ_int) hcyc_irr
        (minpoly.dvd ℚ ζ (by simp [hζ_quad])))
  have hdeg2 : Module.finrank ℚ ↥ℚ⟮ζ⟯ = 2 := by
    rw [IntermediateField.adjoin.finrank hζ_int, hmin_ζ, ← hcyc_eq,
      Polynomial.natDegree_cyclotomic]; decide
  have hmul := finrank_field_mul ℚ ↥ℚ⟮ζ⟯ ↥E₀
  rw [hdeg2, hdeg3] at hmul; omega

/-- The cube-root extension $\mathbb{Q}(p_0^{1/3}, p_1^{1/3}, \dots)$ satisfies Property (N). -/
theorem hasPropertyN_adjoin_cube_roots_shiftedPrimeSeq
    {Ω : Type*} [Field Ω] [CharZero Ω] {r : ℕ → Ω}
    (hr : ∀ n, r n ^ 3 = (shiftedPrimeSeq n : Ω)) :
    Field.HasPropertyN ((IntermediateField.adjoin ℚ (Set.range r)) : Set Ω) := by
  rw [hasPropertyN_adjoin_prime_roots_iff strictMono_shiftedPrimeSeq prime_shiftedPrimeSeq
    (fun _ ↦ by decide) hr]
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (shiftedPrimeSeq n : ℝ))
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ Nat.cast_le.mpr (strictMono_shiftedPrimeSeq.id_le n))
      tendsto_natCast_atTop_atTop
  simpa [div_eq_inv_mul] using
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3⁻¹)
      (Real.tendsto_log_atTop.comp hp_atTop)

/-- **Concrete non-abelian infinite-degree witness in $\overline{\mathbb{Q}}$**:
there exist cube roots $r_n \in \overline{\mathbb{Q}}$ of
$p_n = \mathrm{nth}\,\mathrm{Prime}\,(n + 2)$ such that
$L = \mathbb{Q}(r_0, r_1, \dots) \subseteq \mathbb{Q}^{(3)}$ has infinite degree over $\mathbb{Q}$,
is not abelian Galois over $\mathbb{Q}$, and satisfies Property (N). -/
theorem exists_nonAbelian_infinite_cube_root_tower_hasPropertyN :
    ∃ (r : ℕ → AlgebraicClosure ℚ),
      (∀ n, r n ^ 3 = (Nat.nth Nat.Prime (n + 2) : AlgebraicClosure ℚ)) ∧
      let L := IntermediateField.adjoin ℚ (Set.range r)
      L ≤ IntermediateField.boundedDegreeCompositum ℚ (AlgebraicClosure ℚ) 3 ∧
      ¬ FiniteDimensional ℚ ↥L ∧ ¬ IsAbelianGalois ℚ ↥L ∧
      Field.HasPropertyN (L : Set (AlgebraicClosure ℚ)) := by
  obtain ⟨r, hr⟩ := exists_prime_roots (AlgebraicClosure ℚ) shiftedPrimeSeq (fun _ ↦ 3)
    fun _ ↦ by decide
  exact ⟨r, hr, adjoin_cube_roots_shiftedPrimeSeq_le_boundedDegreeCompositum hr,
    not_finiteDimensional_adjoin_cube_roots_shiftedPrimeSeq hr,
    not_isAbelianGalois_adjoin_cube_roots_shiftedPrimeSeq hr,
    hasPropertyN_adjoin_cube_roots_shiftedPrimeSeq hr⟩

end NonAbelianWitness

/-! ### 2. Gal–Grizzard Cubic Compositum Theorem and Ramified Primes on $K^{(3)}_G$ (L800–803) -/

section GaloisCubicCompositum

private lemma alternatingGroup_comm_and_cube_eq_one {T : Type*} [Fintype T] [DecidableEq T]
    (hT : Nat.card T ≤ 3) :
    (∀ x y : alternatingGroup T, x * y = y * x) ∧ (∀ x : alternatingGroup T, x ^ 3 = 1) := by
  rcases subsingleton_or_nontrivial T with hsub | hnt
  · exact ⟨fun _ _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
  · have hgt1 : 1 < Nat.card T := Finite.one_lt_card
    have hcard_alt : Nat.card (alternatingGroup T) = (Nat.card T).factorial / 2 :=
      nat_card_alternatingGroup
    rcases (by omega : Nat.card T = 2 ∨ Nat.card T = 3) with hc2 | hc3
    · have : Subsingleton (alternatingGroup T) := Finite.card_le_one_iff_subsingleton.mp
        (by rw [hc2] at hcard_alt; exact hcard_alt.le.trans (by decide))
      exact ⟨fun _ _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
    · have hcard3 : Nat.card (alternatingGroup T) = 3 := by rw [hc3] at hcard_alt; exact hcard_alt
      let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
      obtain ⟨g, hg⟩ := (isCyclic_of_prime_card hcard3).exists_generator
      refine ⟨fun x y ↦ ?_, fun x ↦ orderOf_dvd_iff_pow_eq_one.mp (hcard3 ▸ orderOf_dvd_natCard x)⟩
      obtain ⟨m, rfl⟩ := hg x; obtain ⟨n, rfl⟩ := hg y; rw [← zpow_add, ← zpow_add, add_comm]

private lemma exists_normal_three_subgroup_of_perm_quotient
    {G₀ G : Type*} [Group G₀] [Group G] {n : ℕ} {S : Fin n → Type*}
    [∀ i, Finite (S i)] (hcard : ∀ i, Nat.card (S i) ≤ 3)
    {Φ : G₀ →* ∀ i, Equiv.Perm (S i)} (hΦ_inj : Function.Injective Φ)
    {π : G₀ →* G} (hπ_surj : Function.Surjective π) :
    ∃ (P : Subgroup G), P.Normal ∧ (∀ a ∈ P, ∀ b ∈ P, a * b = b * a) ∧
      (∀ a ∈ P, a ^ 3 = 1) ∧ (∀ g : G, g ^ 2 ∈ P) := by
  classical
  let _ : ∀ i, Fintype (S i) := fun i ↦ Fintype.ofFinite (S i)
  let signPi : (∀ i, Equiv.Perm (S i)) →* (Fin n → ℤˣ) :=
    { toFun := fun f i ↦ Equiv.Perm.sign (f i), map_one' := funext fun _ ↦ map_one _,
      map_mul' := fun _ _ ↦ funext fun _ ↦ map_mul _ _ _ }
  let P₀ : Subgroup G₀ := (signPi.comp Φ).ker
  have hmem_P₀ : ∀ σ : G₀, σ ∈ P₀ ↔ ∀ i, Φ σ i ∈ alternatingGroup (S i) := fun σ ↦ by
    rw [MonoidHom.mem_ker, funext_iff]
    exact forall_congr' fun i ↦ by rw [alternatingGroup_eq_sign_ker, MonoidHom.mem_ker]; rfl
  have hP₀_comm : ∀ a ∈ P₀, ∀ b ∈ P₀, a * b = b * a := fun a ha b hb ↦ hΦ_inj <| funext fun i ↦ by
    have h1 := (alternatingGroup_comm_and_cube_eq_one (hcard i)).1
      ⟨Φ a i, (hmem_P₀ a).mp ha i⟩ ⟨Φ b i, (hmem_P₀ b).mp hb i⟩
    simpa [map_mul] using congrArg Subtype.val h1
  have hP₀_cube : ∀ a ∈ P₀, a ^ 3 = 1 := fun a ha ↦ hΦ_inj <| funext fun i ↦ by
    have h2 := (alternatingGroup_comm_and_cube_eq_one (hcard i)).2 ⟨Φ a i, (hmem_P₀ a).mp ha i⟩
    simpa [map_pow] using congrArg Subtype.val h2
  have hP₀_sq : ∀ σ : G₀, σ ^ 2 ∈ P₀ := fun σ ↦ by
    rw [MonoidHom.mem_ker, map_pow]; exact funext fun i ↦ Int.units_sq (Equiv.Perm.sign (Φ σ i))
  let P : Subgroup G := P₀.map π
  have hP_norm : P.Normal :=
    { conj_mem := fun p hp g ↦ by
        obtain ⟨a, ha, rfl⟩ := hp; obtain ⟨σ, rfl⟩ := hπ_surj g
        exact ⟨σ * a * σ⁻¹, (inferInstance : P₀.Normal).conj_mem a ha σ, by simp⟩ }
  refine ⟨P, hP_norm, ?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; rw [← map_mul, ← map_mul, hP₀_comm a ha b hb]
  · rintro _ ⟨a, ha, rfl⟩; rw [← map_pow, hP₀_cube a ha, map_one]
  · intro g; obtain ⟨σ, rfl⟩ := hπ_surj g; exact ⟨σ ^ 2, hP₀_sq σ, map_pow π σ 2⟩

private lemma exists_simultaneous_eigenfunctional
    {V Q : Type*} [AddCommGroup V] [Module (ZMod 3) V] (ρ : Q → (V →ₗ[ZMod 3] V))
    (hinv : ∀ q : Q, (ρ q).comp (ρ q) = LinearMap.id)
    (hcomm : ∀ q₁ q₂ : Q, (ρ q₁).comp (ρ q₂) = (ρ q₂).comp (ρ q₁))
    {v₀ : V} {φ₀ : V →ₗ[ZMod 3] ZMod 3} (hφ₀ : φ₀ v₀ ≠ 0) (L : List Q) :
    ∃ φ : V →ₗ[ZMod 3] ZMod 3,
      φ v₀ ≠ 0 ∧ ∀ q ∈ L, φ.comp (ρ q) = φ ∨ φ.comp (ρ q) = -φ := by
  induction L with
  | nil => exact ⟨φ₀, hφ₀, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons q L' ih =>
    obtain ⟨φ, hφ_ne, hφ_eig⟩ := ih
    let φp : V →ₗ[ZMod 3] ZMod 3 := φ + φ.comp (ρ q)
    let φm : V →ₗ[ZMod 3] ZMod 3 := φ - φ.comp (ρ q)
    have hpm_ne : φp v₀ ≠ 0 ∨ φm v₀ ≠ 0 := by
      by_contra hboth; push Not at hboth
      have hsum : φp v₀ + φm v₀ = (2 : ZMod 3) * φ v₀ := by
        simp only [φp, φm, LinearMap.add_apply, LinearMap.sub_apply]; ring
      rw [hboth.1, hboth.2, add_zero] at hsum
      exact mul_ne_zero (by decide : (2 : ZMod 3) ≠ 0) hφ_ne hsum.symm
    have hφp_q : φp.comp (ρ q) = φp := by
      ext v; have hv := LinearMap.congr_fun (hinv q) v
      simp only [φp, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply] at hv ⊢
      rw [hv, add_comm]
    have hφm_q : φm.comp (ρ q) = -φm := by
      ext v; have hv := LinearMap.congr_fun (hinv q) v
      simp only [φm, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.id_apply] at hv ⊢
      rw [hv]; abel
    have hpres : ∀ q' ∈ L',
        (φp.comp (ρ q') = φp ∨ φp.comp (ρ q') = -φp) ∧
          (φm.comp (ρ q') = φm ∨ φm.comp (ρ q') = -φm) := fun q' hq' ↦ by
      have hswap : (φ.comp (ρ q)).comp (ρ q') = (φ.comp (ρ q')).comp (ρ q) := by
        rw [LinearMap.comp_assoc, hcomm q q', ← LinearMap.comp_assoc]
      rcases hφ_eig q' hq' with hpos | hneg
      · exact ⟨Or.inl (by rw [LinearMap.add_comp, hswap, hpos]),
          Or.inl (by rw [LinearMap.sub_comp, hswap, hpos])⟩
      · exact ⟨Or.inr (by rw [LinearMap.add_comp, hswap, hneg, LinearMap.neg_comp, ← neg_add]),
          Or.inr (by
            rw [LinearMap.sub_comp, hswap, hneg, LinearMap.neg_comp, neg_sub_neg, ← neg_sub])⟩
    rcases hpm_ne with hp | hm
    · refine ⟨φp, hp, fun q' hq' ↦ ?_⟩
      rcases List.mem_cons.mp hq' with rfl | hmem
      · exact Or.inl hφp_q
      · exact (hpres q' hmem).1
    · refine ⟨φm, hm, fun q' hq' ↦ ?_⟩
      rcases List.mem_cons.mp hq' with rfl | hmem
      · exact Or.inr hφm_q
      · exact (hpres q' hmem).2

private lemma eq_one_of_cube_eq_one_of_pow_two_pow_eq_one
    {M : Type*} [Group M] {z : M} (hz3 : z ^ 3 = 1) : ∀ k : ℕ, z ^ (2 ^ k) = 1 → z = 1
  | 0, h => by simpa using h
  | k + 1, h => by
      have hsq : (z ^ 2 ^ k) ^ 2 = 1 := by rwa [← pow_mul, ← pow_succ]
      have hcu : (z ^ 2 ^ k) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz3, one_pow]
      have hzk : z ^ 2 ^ k = 1 := by
        calc z ^ 2 ^ k = (z ^ 2 ^ k) ^ 3 * ((z ^ 2 ^ k) ^ 2)⁻¹ := by group
          _ = 1 := by rw [hcu, hsq, inv_one, mul_one]
      exact eq_one_of_cube_eq_one_of_pow_two_pow_eq_one hz3 k hzk

private lemma exists_subgroup_index_le_three_notMem_of_mem
    {G : Type*} [Group G] [Finite G] (P : Subgroup G) [P.Normal]
    (hP_comm : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a) (hP_cube : ∀ a ∈ P, a ^ 3 = 1)
    (hQ_sq : ∀ q : G ⧸ P, q ^ 2 = 1) (hQ_comm : ∀ q₁ q₂ : G ⧸ P, q₁ * q₂ = q₂ * q₁)
    {x : G} (hxP : x ∈ P) (hx_ne : x ≠ 1) : ∃ H : Subgroup G, H.index ≤ 3 ∧ x ∉ H := by
  classical
  let Q := G ⧸ P
  let _ : CommGroup P :=
    { (inferInstance : Group P) with mul_comm := fun a b ↦ Subtype.ext (hP_comm a.1 a.2 b.1 b.2) }
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩; let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h3smul : ∀ v : Additive P, 3 • v = 0 := fun v ↦ Additive.toMul.injective
    (by rw [toMul_nsmul, toMul_zero]; exact Subtype.ext (hP_cube _ (Additive.toMul v).2))
  let _ : Module (ZMod 3) (Additive P) := AddCommGroup.zmodModule h3smul
  let mkLin : (Additive P →+ Additive P) → (Additive P →ₗ[ZMod 3] Additive P) := fun f ↦
    { toFun := f, map_add' := f.map_add, map_smul' := fun c v ↦ by
        rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul (ZMod 3), map_nsmul,
          ← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_zmod_val, RingHom.id_apply] }
  let conjP : G → P → P := fun g p ↦ ⟨g * p.1 * g⁻¹, (inferInstance : P.Normal).conj_mem p.1 p.2 g⟩
  let conjAdd : G → (Additive P →+ Additive P) := fun g ↦
    { toFun := fun v ↦ Additive.ofMul (conjP g (Additive.toMul v))
      map_zero' := Additive.toMul.injective (Subtype.ext (by simp [conjP]))
      map_add' := fun v₁ v₂ ↦ Additive.toMul.injective (Subtype.ext (by
        change g * ((Additive.toMul v₁).1 * (Additive.toMul v₂).1) * g⁻¹ =
          (g * (Additive.toMul v₁).1 * g⁻¹) * (g * (Additive.toMul v₂).1 * g⁻¹); group)) }
  let ρ₀ : G →* Module.End (ZMod 3) (Additive P) :=
    { toFun := fun g ↦ mkLin (conjAdd g)
      map_one' := LinearMap.ext fun v ↦ Additive.toMul.injective (Subtype.ext (by
        change 1 * (Additive.toMul v).1 * 1⁻¹ = (Additive.toMul v).1; group))
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun v ↦ Additive.toMul.injective (Subtype.ext (by
        change (g₁ * g₂) * (Additive.toMul v).1 * (g₁ * g₂)⁻¹ =
          g₁ * (g₂ * (Additive.toMul v).1 * g₂⁻¹) * g₁⁻¹; group)) }
  have hP_le_ker : P ≤ ρ₀.ker := fun g hg ↦ MonoidHom.mem_ker.mpr <|
    LinearMap.ext fun v ↦ Additive.toMul.injective <| Subtype.ext <| by
      change g * (Additive.toMul v).1 * g⁻¹ = (Additive.toMul v).1
      rw [hP_comm g hg (Additive.toMul v).1 (Additive.toMul v).2, mul_inv_cancel_right]
  let ρ : Q →* Module.End (ZMod 3) (Additive P) := QuotientGroup.lift P ρ₀ hP_le_ker
  have hρ_inv : ∀ q : Q, (ρ q).comp (ρ q) = LinearMap.id := fun q ↦ by
    change ρ q * ρ q = 1; rw [← sq, ← map_pow, hQ_sq q, map_one]
  have hρ_comm : ∀ q₁ q₂ : Q, (ρ q₁).comp (ρ q₂) = (ρ q₂).comp (ρ q₁) := fun q₁ q₂ ↦ by
    change ρ q₁ * ρ q₂ = ρ q₂ * ρ q₁; rw [← map_mul, ← map_mul, hQ_comm q₁ q₂]
  let v₀ : Additive P := Additive.ofMul ⟨x, hxP⟩
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hx_ne (congrArg Subtype.val (Additive.ofMul.injective h0))
  have hex_φ₀ : ∃ φ₀ : Module.Dual (ZMod 3) (Additive P), φ₀ v₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv₀_ne ((Module.forall_dual_apply_eq_zero_iff (ZMod 3) v₀).mp hall)
  obtain ⟨φ₀, hφ₀⟩ := hex_φ₀
  let _ : Fintype Q := Fintype.ofFinite Q
  obtain ⟨φ, hφ_ne, hφ_eig⟩ := exists_simultaneous_eigenfunctional ρ hρ_inv hρ_comm hφ₀
    (Finset.univ : Finset Q).toList
  let ψ : P →* Multiplicative (ZMod 3) :=
    { toFun := fun p ↦ Multiplicative.ofAdd (φ (Additive.ofMul p)), map_one' := by simp,
      map_mul' := fun p₁ p₂ ↦ by simp [ofMul_mul, map_add, ofAdd_add] }
  have hψ_surj : Function.Surjective ψ := fun u ↦
    ⟨Additive.toMul ((Multiplicative.toAdd u * (φ v₀)⁻¹) • v₀), by
      change Multiplicative.ofAdd (φ (Additive.ofMul (Additive.toMul _))) = u
      rw [ofMul_toMul, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hφ_ne, mul_one,
        ofAdd_toAdd]⟩
  have hker_idx : ψ.ker.index = 3 := by
    rw [Subgroup.index,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let W : Subgroup G := ψ.ker.map P.subtype
  have hWP : W ≤ P := by rintro _ ⟨p, _, rfl⟩; exact p.2
  have hmem_W_iff : ∀ p : P, (p : G) ∈ W ↔ p ∈ ψ.ker := fun p ↦
    ⟨fun ⟨p', hp', heq⟩ ↦ Subtype.ext heq ▸ hp', fun hp ↦ ⟨p, hp, rfl⟩⟩
  have hx_not_W : x ∉ W := fun hxW ↦
    hφ_ne (Multiplicative.ofAdd.injective (MonoidHom.mem_ker.mp ((hmem_W_iff ⟨x, hxP⟩).mp hxW)))
  have hW_norm : W.Normal :=
    { conj_mem := fun w hw g ↦ by
        obtain ⟨p, hp_ker, rfl⟩ := hw
        have hφp : φ (Additive.ofMul p) = 0 :=
          Multiplicative.ofAdd.injective (MonoidHom.mem_ker.mp hp_ker)
        let qg : Q := QuotientGroup.mk' P g
        let p' : P := ⟨g * (p : G) * g⁻¹, (inferInstance : P.Normal).conj_mem _ p.2 g⟩
        have hφp' : φ (Additive.ofMul p') = 0 := by
          change φ (ρ qg (Additive.ofMul p)) = 0
          rcases hφ_eig qg (Finset.mem_toList.mpr (Finset.mem_univ qg)) with hpos | hneg
          · exact (LinearMap.congr_fun hpos (Additive.ofMul p)).trans hφp
          · exact (LinearMap.congr_fun hneg (Additive.ofMul p)).trans (by simp [hφp])
        exact ⟨p', MonoidHom.mem_ker.mpr (congrArg Multiplicative.ofAdd hφp'), rfl⟩ }
  have hrel_idx : W.relIndex P = 3 := by
    rw [Subgroup.relIndex, show W.subgroupOf P = ψ.ker from Subgroup.ext hmem_W_iff, hker_idx]
  have hW_idx : W.index = 3 * Nat.card Q := by
    rw [← Subgroup.relIndex_mul_index hWP, hrel_idx, Subgroup.index]
  obtain ⟨m, hmQ⟩ := IsPGroup.iff_card.mp
    (isPGroup_iff_pow_pow_eq_one.mpr fun q : Q ↦ ⟨1, by simpa using hQ_sq q⟩)
  let Gbar := G ⧸ W
  have hcard_Gbar : Nat.card Gbar = 3 * 2 ^ m := by change W.index = 3 * 2 ^ m; rw [hW_idx, hmQ]
  let S₂ : Sylow 2 Gbar := Classical.arbitrary (Sylow 2 Gbar)
  have hcard_S₂ : Nat.card S₂.1 = 2 ^ m := by
    have hmult := Sylow.card_eq_multiplicity S₂
    rw [hcard_Gbar, Nat.factorization_mul (by decide) (pow_ne_zero m (by decide)),
      Finsupp.coe_add, Pi.add_apply,
      show (3 : ℕ).factorization 2 = 0 from Nat.factorization_eq_zero_of_not_dvd (by decide),
      zero_add, Nat.Prime.factorization_pow (by decide : Nat.Prime 2),
      Finsupp.single_eq_same] at hmult
    exact hmult
  have hS₂_idx : S₂.1.index = 3 := by
    have hmul := Subgroup.index_mul_card (H := S₂.1); rw [hcard_S₂, hcard_Gbar] at hmul
    exact Nat.mul_right_cancel (pow_pos (by decide : 0 < 2) m) hmul
  let xbar : Gbar := QuotientGroup.mk' W x
  have hxbar_not_S₂ : xbar ∉ S₂.1 := fun hxS ↦ by
    obtain ⟨k, hk⟩ := isPGroup_iff_pow_pow_eq_one.mp S₂.isPGroup ⟨xbar, hxS⟩
    have hxbar_cube : xbar ^ 3 = 1 := by
      change (QuotientGroup.mk' W x) ^ 3 = 1; rw [← map_pow, hP_cube x hxP, map_one]
    exact hx_not_W ((QuotientGroup.eq_one_iff x).mp
      (eq_one_of_cube_eq_one_of_pow_two_pow_eq_one hxbar_cube k (congrArg Subtype.val hk)))
  refine ⟨S₂.1.comap (QuotientGroup.mk' W), ?_, hxbar_not_S₂⟩
  rw [S₂.1.index_comap_of_surjective (QuotientGroup.mk'_surjective W), hS₂_idx]

private lemma exists_subgroup_index_le_three_notMem
    {G : Type*} [Group G] [Finite G] (P : Subgroup G) [P.Normal]
    (hP_comm : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a)
    (hP_cube : ∀ a ∈ P, a ^ 3 = 1) (hG_sq : ∀ g : G, g ^ 2 ∈ P)
    {x : G} (hx_ne : x ≠ 1) :
    ∃ H : Subgroup G, H.index ≤ 3 ∧ x ∉ H := by
  let Q := G ⧸ P
  have hQ_sq : ∀ q : Q, q ^ 2 = 1 := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective P q
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hG_sq g
  have hQ_comm : ∀ q₁ q₂ : Q, q₁ * q₂ = q₂ * q₁ := fun q₁ q₂ ↦ by
    have h21 : (q₂ * q₁) * (q₂ * q₁) = 1 := by simpa [sq] using hQ_sq (q₂ * q₁)
    have h1 : q₁ * q₁ = 1 := by simpa [sq] using hQ_sq q₁
    have h2 : q₂ * q₂ = 1 := by simpa [sq] using hQ_sq q₂
    calc q₁ * q₂ = 1 * (q₁ * q₂) * 1 := by group
      _ = (q₂ * q₂) * (q₁ * q₂) * (q₁ * q₁) := by rw [h2, h1]
      _ = q₂ * ((q₂ * q₁) * (q₂ * q₁)) * q₁ := by group
      _ = q₂ * q₁ := by rw [h21, mul_one]
  by_cases hxP : x ∉ P
  · have : IsMulCommutative Q := .of_comm hQ_comm
    have hexpQ : Monoid.HasBoundedExponent Q 2 :=
      Monoid.hasBoundedExponent_of_forall_pow_eq_one (by decide) hQ_sq
    obtain ⟨ι, _, Hq, _, _, hHq_idx, hHq_inf⟩ :=
      Group.exists_cyclic_iInf_eq_bot_of_isMulCommutative_of_hasBoundedExponent hexpQ
    let qx : Q := QuotientGroup.mk' P x
    have hqx_not_inf : qx ∉ ⨅ i, Hq i := by
      rw [hHq_inf, Subgroup.mem_bot]
      exact fun h1 ↦ hxP ((QuotientGroup.eq_one_iff x).mp h1)
    rw [Subgroup.mem_iInf] at hqx_not_inf; push Not at hqx_not_inf
    obtain ⟨i, hi⟩ := hqx_not_inf
    refine ⟨(Hq i).comap (QuotientGroup.mk' P), ?_, hi⟩
    rw [(Hq i).index_comap_of_surjective (QuotientGroup.mk'_surjective P)]
    exact (hHq_idx i).trans (by decide)
  · push Not at hxP
    exact exists_subgroup_index_le_three_notMem_of_mem P hP_comm hP_cube hQ_sq hQ_comm hxP hx_ne

/-- **Gal and Grizzard's Galois cubic compositum theorem**:
every finite Galois subextension `M / K` inside `boundedDegreeCompositum K Ω 3` ($K^{(3)}$) over a
characteristic-zero field `K` (with `Ω / K` normal) is a finite compositum of intermediate fields
of degree at most `3` over `K`. -/
theorem exists_iSup_eq_finrank_le_three_of_isGalois_of_le_boundedDegreeCompositum
    {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [Normal K Ω]
    {M : IntermediateField K Ω} [FiniteDimensional K M] [IsGalois K M]
    (hM : M ≤ boundedDegreeCompositum K Ω 3) :
    ∃ (m : ℕ) (E : Fin m → IntermediateField K Ω),
      (∀ i, FiniteDimensional K (E i) ∧ Module.finrank K (E i) ≤ 3) ∧
        (⨆ i : Fin m, E i) = M := by
  classical
  obtain ⟨n, N, _, _, hMN, S, _, hcard, Φ, hΦ_inj⟩ :=
    exists_normal_perm_embedding_of_le_boundedDegreeCompositum hM
  obtain ⟨P, hP_norm, hP_comm, hP_cube, hG_sq⟩ :=
    exists_normal_three_subgroup_of_perm_quotient hcard hΦ_inj
      (IntermediateField.inclusion hMN).restrictNormalHom_surjective
  let Sub3 := {H : Subgroup Gal(M/K) // H.index ≤ 3}
  have hInf : (⨅ H : Sub3, H.1) = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [Subgroup.mem_iInf] at hx
    by_contra hx_ne
    obtain ⟨H, hH_idx, hx_not⟩ :=
      exists_subgroup_index_le_three_notMem P hP_comm hP_cube hG_sq hx_ne
    exact hx_not (hx ⟨H, hH_idx⟩)
  have hfix : (⨆ H : Sub3, fixedField H.1).fixingSubgroup = ⊥ := by
    rw [← le_bot_iff, ← hInf]
    exact le_iInf fun H ↦ by
      simpa [fixingSubgroup_fixedField] using
        fixingSubgroup_le (le_iSup (fun J : Sub3 ↦ fixedField J.1) H)
  have htop : (⨆ H : Sub3, fixedField H.1) = (⊤ : IntermediateField K M) := by
    rw [← IsGalois.fixedField_fixingSubgroup (⨆ H : Sub3, fixedField H.1), hfix, fixedField_bot]
  have : Nonempty Sub3 := ⟨⟨⊤, by simp⟩⟩
  let _ : Fintype Sub3 := Fintype.ofFinite Sub3
  let eqv := Fintype.equivFin Sub3
  let E : Fin (Fintype.card Sub3) → IntermediateField K Ω :=
    fun i ↦ (fixedField (eqv.symm i).1).map M.val
  refine ⟨Fintype.card Sub3, E, fun i ↦ ?_, ?_⟩
  · let H := eqv.symm i
    let eMap := (fixedField H.1).equivMap M.val
    refine ⟨eMap.toLinearEquiv.finiteDimensional, ?_⟩
    rw [← eMap.toLinearEquiv.finrank_eq, IntermediateField.finrank_eq_fixingSubgroup_index,
      fixingSubgroup_fixedField]
    exact H.2
  · refine le_antisymm (iSup_le fun _ ↦ by rintro _ ⟨w, -, rfl⟩; exact w.2) fun y hy ↦ ?_
    have hy_top : (⟨y, hy⟩ : M) ∈ ⨆ H : Sub3, fixedField H.1 := by rw [htop]; trivial
    have hmem_map : y ∈ (⨆ H : Sub3, fixedField H.1).map M.val := ⟨⟨y, hy⟩, hy_top, rfl⟩
    rw [IntermediateField.map_iSup] at hmem_map
    refine IsConcreteLE.le_iff.mp (iSup_le fun H ↦ ?_) hmem_map
    have heq : (eqv.symm (eqv H)).1 = H.1 := by simp
    simpa [E, heq] using le_iSup E (eqv H)

private lemma liesOver_prime_ramifiedPrimes_of_mem_ramifiedSupport_nf
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ TauCeti.NumberField.ramifiedSupport K M) :
    ∃ p : ℕ, p.Prime ∧ v ∈ primesOverNat K p ∧ p ∈ NumberField.ramifiedPrimes M := by
  have hne_bot : v.asIdeal.under ℤ ≠ ⊥ := by
    obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    exact Ideal.under_ne_bot_of_algebraic_mem ha_ne ha_mem
      (Algebra.IsIntegral.isIntegral a).isAlgebraic
  obtain ⟨z, hz⟩ := IsPrincipalIdealRing.principal (v.asIdeal.under ℤ)
  have hz' : v.asIdeal.under ℤ = Ideal.span {z} := hz
  have hz_ne : z ≠ 0 := fun h0 ↦ hne_bot (by rw [hz', h0, Ideal.span_singleton_zero])
  have hp : z.natAbs.Prime := Int.prime_iff_natAbs_prime.mp
    ((Ideal.span_singleton_prime hz_ne).mp (hz' ▸ v.isPrime.comap (algebraMap ℤ (𝓞 K))))
  have hplies : v.asIdeal.LiesOver (Ideal.span {(z.natAbs : ℤ)}) :=
    ⟨by change Ideal.span {(z.natAbs : ℤ)} = v.asIdeal.under ℤ
        rw [hz', Ideal.span_singleton_eq_span_singleton]; exact (Int.associated_natAbs z).symm⟩
  let _ : Fact z.natAbs.Prime := ⟨hp⟩
  refine ⟨z.natAbs, hp, mem_primesOverNat_iff.mpr hplies, ?_⟩
  rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr hp]
  rw [TauCeti.NumberField.mem_ramifiedSupport] at hv
  have hv_abs : z.natAbs ∣ Ideal.absNorm v.asIdeal := by
    rw [absNorm_eq_pow_inertiaDegNat (mem_primesOverNat_iff.mpr hplies)]
    exact dvd_pow_self z.natAbs (inertiaDegNat_pos (mem_primesOverNat_iff.mpr hplies)).ne'
  have hrel_abs : z.natAbs ∣ Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 M)) :=
    hv_abs.trans (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hv))
  have htower := TauCeti.relDiscr_tower (A := ℤ) (B := 𝓞 K) (C := 𝓞 M)
  rw [TauCeti.NumberField.relDiscr_int_ringOfIntegers M, Ideal.relNorm_int] at htower
  have hdvd : Ideal.span {(Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 M)) : ℤ)} ∣
      Ideal.span {NumberField.discr M} := htower ▸ dvd_mul_left _ _
  exact (Int.natCast_dvd_natCast.mpr hrel_abs).trans
    (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp hdvd)

/-- **Ramified-prime divergence across finite Galois subextensions of $K^{(3)}$**:
as `M` runs over finite Galois subextensions of `boundedDegreeCompositum K Ω 3` over a number
field `K`, `largestRamifiedPrime M` tends to `∞` along `Filter.cofinite`. -/
theorem tendsto_largestRamifiedPrime_galois_boundedDegreeCompositum_three
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [Normal K Ω] :
    Filter.Tendsto
      (fun M : {M : IntermediateField K Ω //
          FiniteDimensional K M ∧ IsGalois K M ∧ M ≤ boundedDegreeCompositum K Ω 3} ↦
        let _ : FiniteDimensional K M.1 := M.2.1
        let _ : NumberField M.1 := NumberField.of_module_finite K M.1
        largestRamifiedPrime M.1)
      Filter.cofinite Filter.atTop := by
  classical
  rw [tendsto_atTop]; intro B; rw [Filter.eventually_cofinite]
  let S_B : Finset (HeightOneSpectrum (𝓞 K)) :=
    ((Finset.range (B + 1)).filter Nat.Prime).biUnion (primesOverNat K)
  let FinExt : Set {F : IntermediateField K Ω // FiniteDimensional K F} :=
    {F : {F : IntermediateField K Ω // FiniteDimensional K F} |
      let _ : FiniteDimensional K F.1 := F.2
      let _ : NumberField F.1 := NumberField.of_module_finite K F.1
      Module.finrank K F.1 ≤ 3 ∧ TauCeti.NumberField.ramifiedSupport K F.1 ⊆ S_B}
  let _ : Fintype FinExt :=
    (TauCeti.NumberField.finite_of_finrank_le_of_ramifiedSupport_subset Ω 3 S_B).fintype
  let GalSub := {M : IntermediateField K Ω //
      FiniteDimensional K M ∧ IsGalois K M ∧ M ≤ boundedDegreeCompositum K Ω 3}
  let GoodSub : Set GalSub :=
    {M | ¬ B ≤ (let _ : FiniteDimensional K M.1 := M.2.1
      let _ : NumberField M.1 := NumberField.of_module_finite K M.1
      largestRamifiedPrime M.1)}
  let mkField : Finset FinExt → IntermediateField K Ω := fun T ↦ ⨆ F ∈ T, F.1.1
  have hsub : GoodSub ⊆ (fun M : GalSub ↦ M.1) ⁻¹' Set.range mkField := by
    intro M hM; rw [Set.mem_preimage, Set.mem_range]
    let _ : FiniteDimensional K M.1 := M.2.1
    let _ : IsGalois K M.1 := M.2.2.1
    let _ : NumberField M.1 := NumberField.of_module_finite K M.1
    obtain ⟨m, E, hE, hsup⟩ :=
      exists_iSup_eq_finrank_le_three_of_isGalois_of_le_boundedDegreeCompositum M.2.2.2
    have hE_in : ∀ i : Fin m, (⟨E i, (hE i).1⟩ :
        {F : IntermediateField K Ω // FiniteDimensional K F}) ∈ FinExt := fun i ↦ by
      let _ : FiniteDimensional K (E i) := (hE i).1
      let _ : NumberField (E i) := NumberField.of_module_finite K (E i)
      refine ⟨(hE i).2, fun v hv ↦ ?_⟩
      have hE_le : E i ≤ M.1 := hsup ▸ le_iSup E i
      let _ : Algebra (E i) M.1 := (IntermediateField.inclusion hE_le).toRingHom.toAlgebra
      have : IsScalarTower K (E i) M.1 :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
      have hmono : TauCeti.NumberField.ramifiedSupport K (E i) ⊆
          TauCeti.NumberField.ramifiedSupport K M.1 :=
        TauCeti.NumberField.ramifiedSupport_mono K
      obtain ⟨p, hp, hvp, hpM⟩ := liesOver_prime_ramifiedPrimes_of_mem_ramifiedSupport_nf (hmono hv)
      have hp_le : p ≤ largestRamifiedPrime M.1 := le_largestRamifiedPrime hpM
      have hp_lt : p < B + 1 := by change ¬ B ≤ largestRamifiedPrime M.1 at hM; omega
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, hp⟩, hvp⟩
    let fn : Fin m → FinExt := fun i ↦ ⟨⟨E i, (hE i).1⟩, hE_in i⟩
    let T : Finset FinExt := Finset.univ.image fn
    refine ⟨T, ?_⟩
    change (⨆ F ∈ T, F.1.1) = M.1; rw [← hsup]
    refine le_antisymm (iSup₂_le fun F hF ↦ ?_) (iSup_le fun i ↦ ?_)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hF; exact le_iSup E i
    · exact le_biSup (fun F : FinExt ↦ F.1.1)
        (show fn i ∈ T from Finset.mem_image_of_mem fn (Finset.mem_univ i))
  have hinj_sub : Function.Injective (fun M : GalSub ↦ M.1) := fun _ _ h ↦ Subtype.ext h
  exact ((Set.finite_range mkField).preimage hinj_sub.injOn).subset hsub

/-- Every simple extension `M = K⟮α⟯` generated by an element `α ∈ galoisCubicElements K Ω`
($K^{(3)}_G$) is finite-dimensional over `K`, Galois over `K`, and contained in
`boundedDegreeCompositum K Ω 3`. -/
theorem galoisCubicElements_adjoin_mem_galois_boundedDegreeCompositum
    {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {M : IntermediateField K Ω} (hM : ∃ α ∈ galoisCubicElements K Ω, M = K⟮α⟯) :
    FiniteDimensional K M ∧ IsGalois K M ∧ M ≤ boundedDegreeCompositum K Ω 3 := by
  classical
  obtain ⟨α, hα, rfl⟩ := hM
  rw [mem_galoisCubicElements_iff] at hα
  refine ⟨?_, hα.2, IntermediateField.adjoin_simple_le_iff.mpr hα.1⟩
  have hmem : α ∈ ⨆ E : {E : IntermediateField K Ω //
      FiniteDimensional K E ∧ Module.finrank K E ≤ 3}, E.1 := by
    have h1 := hα.1; rwa [boundedDegreeCompositum_def, sSup_eq_iSup'] at h1
  obtain ⟨s, hs⟩ := IntermediateField.exists_finset_of_mem_iSup hmem
  have hle_s : K⟮α⟯ ≤ ⨆ E : s, E.1.1 := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact IsConcreteLE.le_iff.mp (iSup₂_le fun E hE ↦ le_iSup (fun F : s ↦ F.1.1) ⟨E, hE⟩) hs
  let _ : ∀ F : s, FiniteDimensional K F.1.1 := fun F ↦ F.1.2.1
  let _ : FiniteDimensional K ↥(⨆ F : s, F.1.1) :=
    IntermediateField.finiteDimensional_iSup_of_finite
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle_s).toLinearMap
    (IntermediateField.inclusion_injective hle_s)

/-- **Ramified-prime divergence on $K^{(3)}_G$**:
as `M` runs over all simple extensions `K⟮α⟯` generated by elements `α ∈ galoisCubicElements K Ω`
over a number field `K`, `largestRamifiedPrime M` tends to `∞` along `Filter.cofinite`. -/
theorem tendsto_largestRamifiedPrime_galoisCubicElements
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [Normal K Ω] :
    Filter.Tendsto
      (fun M : {M : IntermediateField K Ω // ∃ α ∈ galoisCubicElements K Ω, M = K⟮α⟯} ↦
        let _ : FiniteDimensional K M.1 :=
          (galoisCubicElements_adjoin_mem_galois_boundedDegreeCompositum M.2).1
        let _ : NumberField M.1 := NumberField.of_module_finite K M.1
        largestRamifiedPrime M.1)
      Filter.cofinite Filter.atTop := by
  let emb : {M : IntermediateField K Ω // ∃ α ∈ galoisCubicElements K Ω, M = K⟮α⟯} →
      {M : IntermediateField K Ω //
        FiniteDimensional K M ∧ IsGalois K M ∧ M ≤ boundedDegreeCompositum K Ω 3} :=
    fun M ↦ ⟨M.1, galoisCubicElements_adjoin_mem_galois_boundedDegreeCompositum M.2⟩
  have hinj : Function.Injective emb := fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1) h)
  exact tendsto_largestRamifiedPrime_galois_boundedDegreeCompositum_three.comp hinj.tendsto_cofinite

end GaloisCubicCompositum

end Papers.arxiv_2310_11337
