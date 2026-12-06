module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Almost No Finite Subset of
   Integers Contains a $q^{th}$ Power Modulo Almost Every Prime", arXiv:2308.13167,
   https://arxiv.org/abs/2308.13167, DOI: https://doi.org/10.7169/facm/2122. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Chebotarev.Bauer.ConjugateUnion
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2308_13167.Defs
public import TauCeti.RingTheory.Polynomial.Factors

import PaperLib.FieldTheory.KummerExtension.Capelli
import PaperLib.NumberTheory.Chebotarev.Polynomial.FrobeniusDensity
import PaperLib.NumberTheory.Chebotarev.Polynomial.Kronecker
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.LinearAlgebra.LinearIndependent.MonoidHom
import Mathlib.Algebra.Field.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.FieldTheory.GaloisGroups.Orbits

/-!
# Local-Global Criteria, Hyperplane Coverings, and Small-Cardinality Bounds

Local-global characterizations for finite sets of integers containing a $q$-th power modulo almost
every prime, from Sections 1.2 and 2.1 of Bhawesh Mishra, *"Almost No Finite Subset of Integers
Contains a $q^{th}$ Power Modulo Almost Every Prime"* (`arXiv:2308.13167v1`), formalized under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_13167.containsQthPowerModAlmostAllPrimes_singleton_iff`,
  `Papers.arxiv_2308_13167.forall_prime_containsQthPowerMod_singleton_iff`: single-integer
  local-global equivalence via Capelli's criterion and Kronecker's theorem.
- `Papers.arxiv_2308_13167.containsQthPowerModAlmostAllPrimes_iff_forall_gal_exists_rootSet`,
  `Papers.arxiv_2308_13167.containsQthPowerModAlmostAllPrimes_iff_iUnion_conjUnion_stabilizer`,
  `Papers.arxiv_2308_13167.containsQthPowerModAlmostAllPrimes_iff_factors_conjUnion_stabilizer`:
  Galois-theoretic and exceptional-polynomial conjugate-union characterizations over $\mathbb{Q}$.
- `Papers.arxiv_2308_13167.containsQthPowerModAlmostAllPrimes_two_iff`,
  `Papers.arxiv_2308_13167.forall_prime_containsQthPowerMod_two_iff`: Fried--Filaseta--Richman
  equivalence for $q = 2$.

## Source correspondence (`arXiv:2308.13167v1`, `Mishra_Density.tex`)

- Section 1.2 (lines 126–139): singleton perfect-power criterion and exceptional-polynomial Galois
  characterization.
- Section 2.1, Proposition 2.1 (lines 160–168): $q = 2$ local-global equivalence.

## Formalization Notes

None within the scope of this module.
-/

public section

open scoped NumberField Polynomial
open Filter IsDedekindDomain

namespace Papers.arxiv_2308_13167

/-! ### 1. Single-integer local-global criterion and exceptional-polynomial Galois theory -/

private theorem nat_pow_eq_rat_pow_iff {q : ℕ} (hq : q ≠ 0) {n : ℕ} :
    (∃ m : ℕ, m ^ q = n) ↔ ∃ r : ℚ, r ^ q = (n : ℚ) := by
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨(m : ℚ), by exact_mod_cast hm⟩, fun ⟨r, hr⟩ ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨0, zero_pow hq⟩
  have hnum_pow : r.num ^ q = (n : ℤ) * (r.den : ℤ) ^ q := by
    have hr' : ((r.num : ℚ) / (r.den : ℚ)) ^ q = (n : ℚ) := by rwa [Rat.num_div_den]
    rw [div_pow, div_eq_iff (pow_ne_zero q (Nat.cast_ne_zero.mpr r.den_nz))] at hr'
    exact_mod_cast hr'
  have hcop : IsCoprime r.num (r.den : ℤ) := Int.isCoprime_iff_nat_coprime.mpr r.reduced
  have hdvd : (r.den : ℤ) ^ q ∣ r.num ^ q := ⟨(n : ℤ), by rw [hnum_pow, mul_comm]⟩
  have hden_unit : IsUnit ((r.den : ℤ) ^ q) :=
    (hcop.pow (m := q) (n := q)).symm.isUnit_of_dvd' dvd_rfl hdvd
  have hden_one : r.den = 1 := by
    have hpow1 : (r.den : ℤ) ^ q = 1 := by
      rcases Int.isUnit_iff.mp hden_unit with h1 | hm1
      · exact h1
      · linarith [pow_pos (Int.natCast_pos.mpr r.pos) q]
    exact (Nat.pow_eq_one.mp (by exact_mod_cast hpow1)).resolve_right hq
  rw [hden_one, Nat.cast_one, one_pow, mul_one] at hnum_pow
  refine ⟨r.num.natAbs, ?_⟩
  have hna := congrArg Int.natAbs hnum_pow
  rwa [Int.natAbs_pow, Int.natAbs_natCast] at hna

private theorem isPerfectPow_int_iff_exists_rat_pow_of_prime {q : ℕ} (hq : q.Prime) (a : ℤ) :
    IsPerfectPow q a ↔ ∃ r : ℚ, r ^ q = (a : ℚ) := by
  constructor
  · rintro h
    rw [isPerfectPow_iff] at h
    rcases h with ⟨z, hz⟩
    exact ⟨(z : ℚ), by exact_mod_cast hz⟩
  · rintro ⟨r, hr⟩
    rcases hq.eq_two_or_odd' with rfl | hodd
    · have ha_nn : 0 ≤ a := by
        have : (0 : ℚ) ≤ (a : ℚ) := hr ▸ sq_nonneg r
        exact_mod_cast this
      lift a to ℕ using ha_nn
      have hrat2 : ∃ r : ℚ, r ^ 2 = (a : ℚ) := ⟨r, by simpa using hr⟩
      obtain ⟨m, hm⟩ := (nat_pow_eq_rat_pow_iff (q := 2) two_ne_zero (n := a)).mpr hrat2
      exact isPerfectPow_iff.mpr ⟨(m : ℤ), by exact_mod_cast hm⟩
    · rcases le_or_gt 0 a with ha | ha
      · lift a to ℕ using ha
        have hratq : ∃ r : ℚ, r ^ q = (a : ℚ) := ⟨r, by simpa using hr⟩
        obtain ⟨m, hm⟩ := (nat_pow_eq_rat_pow_iff (q := q) hq.ne_zero (n := a)).mpr hratq
        exact isPerfectPow_iff.mpr ⟨(m : ℤ), by exact_mod_cast hm⟩
      · have hrneg : (-r) ^ q = (((-a).toNat : ℕ) : ℚ) := by
          rw [hodd.neg_pow, hr]
          have ha' : ((-a).toNat : ℤ) = -a := by omega
          exact_mod_cast ha'.symm
        obtain ⟨m, hm⟩ :=
          (nat_pow_eq_rat_pow_iff (q := q) hq.ne_zero (n := (-a).toNat)).mpr ⟨-r, hrneg⟩
        refine isPerfectPow_iff.mpr ⟨-(m : ℤ), ?_⟩
        rw [hodd.neg_pow]
        have hm' : ((m ^ q : ℕ) : ℤ) = ((-a).toNat : ℤ) := by exact_mod_cast hm
        have ha'' : ((-a).toNat : ℤ) = -a := by omega
        have hm'' : (m : ℤ) ^ q = -a := by exact_mod_cast hm'.trans ha''
        linarith

private theorem irreducible_X_pow_prime_sub_C_rat_iff {q : ℕ} (hq : q.Prime) (a : ℤ) :
    Irreducible ((Polynomial.X ^ q - Polynomial.C a).map (Int.castRingHom ℚ)) ↔
      ¬ IsPerfectPow q a := by
  have hmap : (Polynomial.X ^ q - Polynomial.C a).map (Int.castRingHom ℚ) =
      Polynomial.X ^ q - Polynomial.C (a : ℚ) := by simp
  rw [hmap, PaperLib.Polynomial.irreducible_X_pow_sub_C_iff_forall_dvd hq.ne_zero,
    isPerfectPow_int_iff_exists_rat_pow_of_prime hq a]
  constructor
  · rintro ⟨hdvd, _⟩ ⟨r, hr⟩
    exact hdvd q dvd_rfl hq.ne_one r hr
  · intro hnot
    refine ⟨fun d hdq hd1 b hbd ↦ ?_, fun h4 ↦ ?_⟩
    · rcases (Nat.dvd_prime hq).mp hdq with rfl | rfl
      · exact hd1 rfl
      · exact hnot ⟨b, hbd⟩
    · have h2q : 2 ∣ q := dvd_trans (by decide : 2 ∣ 4) h4
      have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q |>.symm
      subst hq2
      norm_num at h4

/-- **Single-integer local-global criterion (almost all primes).** For any prime `q` and integer
`a`, the singleton `{a}` contains a `q`-th power modulo almost every prime if and only if `a` is a
perfect `q`-th power in `ℤ`. -/
theorem containsQthPowerModAlmostAllPrimes_singleton_iff {q : ℕ} (hq : q.Prime) (a : ℤ) :
    ContainsQthPowerModAlmostAllPrimes q ({a} : Set ℤ) ↔ IsPerfectPow q a := by
  refine ⟨fun h ↦ ?_, fun h ↦ containsQthPowerModAlmostAllPrimes_of_exists_isPerfectPow
    ⟨a, Set.mem_singleton a, h⟩⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · exact isPerfectPow_zero hq.ne_zero
  let f : ℤ[X] := Polynomial.X ^ q - Polynomial.C a
  have hf_mon : f.Monic := Polynomial.monic_X_pow_sub_C a hq.ne_zero
  have hf_deg : f.natDegree = q := Polynomial.natDegree_X_pow_sub_C (n := q) (a := a)
  have hf_eq : f = qthPowerPoly q {a} := by simp [f, qthPowerPoly_def]
  have ha_notin : (0 : ℤ) ∉ ({a} : Finset ℤ) := by simpa using ha0.symm
  have hf_disc : f.discr ≠ 0 := hf_eq ▸ discr_qthPowerPoly_ne_zero hq.ne_zero ha_notin
  have hcoe : ({a} : Set ℤ) = (({a} : Finset ℤ) : Set ℤ) := by simp
  rw [hcoe, containsQthPowerModAlmostAllPrimes_coe_iff_hasNaturalDensity_modRootPrimeSet,
    ← hf_eq] at h
  by_contra hnot
  have hirr : Irreducible (f.map (Int.castRingHom ℚ)) :=
    (irreducible_X_pow_prime_sub_C_rat_iff hq a).mpr hnot
  have hdeg1 : f.natDegree = 1 :=
    (Polynomial.natDegree_eq_one_iff_hasNaturalDensity_modRootPrimeSet_one hf_mon hf_disc hirr).mpr
      h
  exact hq.ne_one (hf_deg ▸ hdeg1)

/-- **Single-integer local-global criterion (all primes).** For any prime `q` and integer `a`,
`a` is a `q`-th power modulo every prime if and only if `a` is a perfect `q`-th power in `ℤ`. -/
theorem forall_prime_containsQthPowerMod_singleton_iff {q : ℕ} (hq : q.Prime) (a : ℤ) :
    (∀ p : ℕ, p.Prime → ContainsQthPowerMod q p ({a} : Set ℤ)) ↔ IsPerfectPow q a :=
  ⟨fun h ↦ (containsQthPowerModAlmostAllPrimes_singleton_iff hq a).mp
      (containsQthPowerModAlmostAllPrimes_of_forall_prime h),
    fun ha _ _ ↦ containsQthPowerMod_of_exists_isPerfectPow ⟨a, Set.mem_singleton a, ha⟩⟩

private theorem natCard_subtype_eq_iff_forall {α : Type*} [Finite α] (P : α → Prop) :
    Nat.card {x : α // P x} = Nat.card α ↔ ∀ x : α, P x := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · have heq : Finset.univ.filter P = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [h, Finset.card_univ])
    exact (Finset.mem_filter.mp (heq ▸ Finset.mem_univ x)).2
  · rw [Finset.filter_true_of_mem (fun x _ ↦ h x), Finset.card_univ]

/-- **Exceptional-polynomial Galois root-fixing characterization.** For any prime `q` and finite
subset `B` of `ℤ`, `B` contains a `q`-th power modulo almost every prime if and only if every
automorphism `σ` in the Galois group of `(qthPowerPoly q B).map (Int.castRingHom ℚ)` fixes at least
one root in its splitting field over `ℚ`. -/
theorem containsQthPowerModAlmostAllPrimes_iff_forall_gal_exists_rootSet {q : ℕ} (hq : q.Prime)
    (B : Finset ℤ) :
    ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ) ↔
      ∀ σ : ((qthPowerPoly q B).map (Int.castRingHom ℚ)).Gal,
        ∃ α : ((qthPowerPoly q B).map (Int.castRingHom ℚ)).rootSet
          ((qthPowerPoly q B).map (Int.castRingHom ℚ)).SplittingField,
          σ (α : ((qthPowerPoly q B).map (Int.castRingHom ℚ)).SplittingField) = α := by
  classical
  set f := qthPowerPoly q B
  set g := f.map (Int.castRingHom ℚ)
  have hf_mon : f.Monic := monic_qthPowerPoly hq.ne_zero B
  by_cases h0B : (0 : ℤ) ∈ B
  · have hLHS : ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ) :=
      containsQthPowerModAlmostAllPrimes_of_exists_isPerfectPow
        ⟨0, Finset.mem_coe.mpr h0B, isPerfectPow_zero hq.ne_zero⟩
    have hg_ne : g ≠ 0 := (hf_mon.map (Int.castRingHom ℚ)).ne_zero
    have haeval0 : Polynomial.aeval (0 : g.SplittingField) g = 0 := by
      have hg_prod : g = ∏ b ∈ B, (Polynomial.X ^ q - Polynomial.C (b : ℚ)) := by
        simp [g, f, qthPowerPoly_def, Polynomial.map_prod]
      rw [hg_prod, map_prod]
      refine Finset.prod_eq_zero h0B ?_
      simp [zero_pow hq.ne_zero]
    have h0_root : (0 : g.SplittingField) ∈ g.rootSet g.SplittingField :=
      Polynomial.mem_rootSet.mpr ⟨hg_ne, haeval0⟩
    exact ⟨fun _ _ ↦ ⟨⟨0, h0_root⟩, map_zero _⟩, fun _ ↦ hLHS⟩
  · have hf_disc : f.discr ≠ 0 := discr_qthPowerPoly_ne_zero hq.ne_zero h0B
    have hdens := Polynomial.hasNaturalDensity_modRootPrimeSet_splittingField hf_mon hf_disc
    rw [containsQthPowerModAlmostAllPrimes_coe_iff_hasNaturalDensity_modRootPrimeSet]
    have hG_pos : (0 : ℝ) < (Nat.card g.Gal : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    constructor
    · intro h1
      have heq := hdens.unique h1
      rw [div_eq_one_iff_eq hG_pos.ne'] at heq
      exact (natCard_subtype_eq_iff_forall _).mp (by exact_mod_cast heq)
    · intro hall
      have hcard : Nat.card {σ : g.Gal // ∃ α : g.rootSet g.SplittingField, σ (α : _) = α} =
          Nat.card g.Gal := (natCard_subtype_eq_iff_forall _).mpr hall
      rwa [hcard, div_self hG_pos.ne'] at hdens

/-- **Conjugate-union stabilizer characterization over all splitting-field roots.** For any prime
`q` and `B : Finset ℤ`, `B` contains a `q`-th power modulo almost every prime if and only if the
Galois group of `(qthPowerPoly q B).map (Int.castRingHom ℚ)` equals the union of the conjugate
unions of the stabilizers of its roots in its splitting field. -/
theorem containsQthPowerModAlmostAllPrimes_iff_iUnion_conjUnion_stabilizer {q : ℕ} (hq : q.Prime)
    (B : Finset ℤ) :
    ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ) ↔
      (⋃ α : ((qthPowerPoly q B).map (Int.castRingHom ℚ)).rootSet
          ((qthPowerPoly q B).map (Int.castRingHom ℚ)).SplittingField,
        (MulAction.stabilizer ((qthPowerPoly q B).map (Int.castRingHom ℚ)).Gal α).conjUnion) =
        Set.univ := by
  rw [containsQthPowerModAlmostAllPrimes_iff_forall_gal_exists_rootSet hq B,
    Set.eq_univ_iff_forall]
  refine forall_congr' fun σ ↦ ?_
  simp only [Set.mem_iUnion, Subgroup.mem_conjUnion_iff, MulAction.mem_stabilizer_iff]
  constructor
  · rintro ⟨α, hα⟩
    exact ⟨α, 1, by simp [Subtype.ext_iff, hα]⟩
  · rintro ⟨α, τ, hτ⟩
    refine ⟨τ⁻¹ • α, ?_⟩
    have hsmul : σ • (τ⁻¹ • α) = τ⁻¹ • α := by
      calc σ • (τ⁻¹ • α) = (τ⁻¹ * (τ * σ * τ⁻¹)) • α := by rw [← mul_smul]; group
        _ = τ⁻¹ • ((τ * σ * τ⁻¹) • α) := mul_smul _ _ _
        _ = τ⁻¹ • α := by rw [hτ]
    exact congrArg Subtype.val hsmul

/-- **Exceptional-polynomial characterization via irreducible factors.** For any prime `q`, finite
`B : Finset ℤ`, and choice `r` of one root in the splitting field for each monic irreducible factor
`F` of `(qthPowerPoly q B).map (Int.castRingHom ℚ)`, `B` contains a `q`-th power modulo almost
every prime if and only if `Gal` equals the union over `F` of the conjugate unions of the root
stabilizers `MulAction.stabilizer _ (r F)`. -/
theorem containsQthPowerModAlmostAllPrimes_iff_factors_conjUnion_stabilizer {q : ℕ} (hq : q.Prime)
    (B : Finset ℤ)
    (r : ((qthPowerPoly q B).map (Int.castRingHom ℚ)).Factors →
      ((qthPowerPoly q B).map (Int.castRingHom ℚ)).rootSet
        ((qthPowerPoly q B).map (Int.castRingHom ℚ)).SplittingField)
    (hr : ∀ F : ((qthPowerPoly q B).map (Int.castRingHom ℚ)).Factors,
      minpoly ℚ ((r F : _) : ((qthPowerPoly q B).map (Int.castRingHom ℚ)).SplittingField) =
        (F : ℚ[X])) :
    ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ) ↔
      (⋃ F : ((qthPowerPoly q B).map (Int.castRingHom ℚ)).Factors,
        (MulAction.stabilizer ((qthPowerPoly q B).map (Int.castRingHom ℚ)).Gal (r F)).conjUnion) =
        Set.univ := by
  let g := (qthPowerPoly q B).map (Int.castRingHom ℚ)
  change ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ) ↔
    (⋃ F : g.Factors, (MulAction.stabilizer g.Gal (r F)).conjUnion) = Set.univ
  rw [containsQthPowerModAlmostAllPrimes_iff_iUnion_conjUnion_stabilizer hq B]
  have hEq : (⋃ F : g.Factors, (MulAction.stabilizer g.Gal (r F)).conjUnion) =
      ⋃ α : g.rootSet g.SplittingField, (MulAction.stabilizer g.Gal α).conjUnion := by
    ext σ
    simp only [Set.mem_iUnion, Subgroup.mem_conjUnion_iff, MulAction.mem_stabilizer_iff]
    refine ⟨fun ⟨F, τ, hτ⟩ ↦ ⟨r F, τ, hτ⟩, fun ⟨α, τ, hτ⟩ ↦ ?_⟩
    have hint : IsIntegral ℚ (α : g.SplittingField) :=
      Algebra.IsIntegral.isIntegral (α : g.SplittingField)
    let F₀ : g.Factors := ⟨minpoly ℚ (α : g.SplittingField), minpoly.irreducible hint,
      minpoly.monic hint, minpoly.dvd ℚ _ (Polynomial.aeval_eq_zero_of_mem_rootSet α.2)⟩
    have hmin : minpoly ℚ ((r F₀ : g.rootSet g.SplittingField) : g.SplittingField) =
        minpoly ℚ (α : g.SplittingField) := hr F₀
    have horb : r F₀ ∈ MulAction.orbit g.Gal α :=
      (TauCeti.mem_orbit_iff_minpoly_eq_splittingField (x := r F₀) (y := α)).mpr hmin
    rcases horb with ⟨γ, hγ⟩
    refine ⟨F₀, γ * τ, ?_⟩
    rw [← hγ]
    change ((γ * τ) * σ * (γ * τ)⁻¹) • (γ • α) = γ • α
    calc ((γ * τ) * σ * (γ * τ)⁻¹) • (γ • α)
        = (γ * (τ * σ * τ⁻¹)) • α := by rw [← mul_smul]; group
      _ = γ • ((τ * σ * τ⁻¹) • α) := mul_smul _ _ _
      _ = γ • α := by rw [hτ]
  change (⋃ α : g.rootSet g.SplittingField, (MulAction.stabilizer g.Gal α).conjUnion) =
      Set.univ ↔
      (⋃ F : g.Factors, (MulAction.stabilizer g.Gal (r F)).conjUnion) = Set.univ
  rw [hEq]

/-! ### 2. Shared Kummer, rational-valuation, and modular obstruction infrastructure -/

/-- The range of the `n`-th power map on an abelian group `G` has finite relative index in any
finitely generated subgroup. -/
theorem isFiniteRelIndex_closure_range {G : Type*} [CommGroup G] {n : ℕ} (hn : n ≠ 0)
    {ι : Type*} [Finite ι] (u : ι → G) :
    (powMonoidHom n : G →* G).range.IsFiniteRelIndex (Subgroup.closure (Set.range u)) := by
  classical
  cases nonempty_fintype ι
  set P := (powMonoidHom n : G →* G).range
  set Δ := Subgroup.closure (Set.range u)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let q : ι → Δ ⧸ P.subgroupOf Δ := fun i ↦
    QuotientGroup.mk ⟨u i, Subgroup.subset_closure ⟨i, rfl⟩⟩
  have hqn : ∀ i : ι, q i ^ n = 1 := fun i ↦ by
    dsimp only [q]
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact ⟨u i, rfl⟩
  have hq_mod : ∀ (i : ι) (m : ℕ), q i ^ (m % n) = q i ^ m := fun i m ↦ by
    conv_rhs => rw [← Nat.mod_add_div m n]
    rw [pow_add, pow_mul, hqn i, one_pow, mul_one]
  let Φ : (ι → Fin n) → Δ ⧸ P.subgroupOf Δ := fun c ↦ ∏ i : ι, q i ^ (c i : ℕ)
  let S : Subgroup (Δ ⧸ P.subgroupOf Δ) :=
    { carrier := Set.range Φ
      one_mem' := ⟨fun _ ↦ ⟨0, hn_pos⟩, by simp [Φ]⟩
      mul_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        refine ⟨fun i ↦ ⟨((c₁ i : ℕ) + (c₂ i : ℕ)) % n, Nat.mod_lt _ hn_pos⟩, ?_⟩
        simp only [Φ, hq_mod, pow_add, Finset.prod_mul_distrib]
      inv_mem' := by
        rintro _ ⟨c, rfl⟩
        refine ⟨fun i ↦ ⟨(n - (c i : ℕ)) % n, Nat.mod_lt _ hn_pos⟩, ?_⟩
        symm
        refine inv_eq_of_mul_eq_one_right ?_
        calc (∏ i : ι, q i ^ (c i : ℕ)) * (∏ i : ι, q i ^ ((n - (c i : ℕ)) % n))
            = ∏ i : ι, (q i ^ (c i : ℕ) * q i ^ (n - (c i : ℕ))) := by
                simp only [hq_mod, ← Finset.prod_mul_distrib]
          _ = ∏ i : ι, q i ^ n := Finset.prod_congr rfl fun i _ ↦ by
                rw [← pow_add, Nat.add_sub_of_le (c i).isLt.le]
          _ = 1 := Finset.prod_eq_one fun i _ ↦ hqn i }
  have hqi_S : ∀ i : ι, q i ∈ S := fun i ↦ by
    rcases eq_or_ne n 1 with rfl | hn1
    · rw [← pow_one (q i), hqn i]
      exact S.one_mem
    · have h1lt : 1 < n := by omega
      refine ⟨fun j ↦ if j = i then ⟨1, h1lt⟩ else ⟨0, hn_pos⟩, ?_⟩
      dsimp only [Φ]
      have hterm : ∀ j : ι,
          q j ^ (Fin.val (if j = i then (⟨1, h1lt⟩ : Fin n) else ⟨0, hn_pos⟩)) =
            if j = i then q i else 1 := fun j ↦ by
        split_ifs with hji
        · subst hji; simp
        · simp
      simp [hterm]
  let U : Subgroup G :=
    { carrier := {x : G | ∃ hx : x ∈ Δ, QuotientGroup.mk ⟨x, hx⟩ ∈ S}
      one_mem' := ⟨Δ.one_mem, S.one_mem⟩
      mul_mem' := fun ⟨hx, hSx⟩ ⟨hy, hSy⟩ ↦
        ⟨Δ.mul_mem hx hy, by
          change QuotientGroup.mk (⟨_, hx⟩ * ⟨_, hy⟩) ∈ S
          rw [QuotientGroup.mk_mul]
          exact S.mul_mem hSx hSy⟩
      inv_mem' := fun ⟨hx, hSx⟩ ↦
        ⟨Δ.inv_mem hx, by
          change QuotientGroup.mk (⟨_, hx⟩)⁻¹ ∈ S
          rw [QuotientGroup.mk_inv]
          exact S.inv_mem hSx⟩ }
  have hΔU : Δ ≤ U := (Subgroup.closure_le U).mpr fun x ⟨i, hi⟩ ↦ by
    subst hi
    exact ⟨Subgroup.subset_closure ⟨i, rfl⟩, hqi_S i⟩
  have hsurj : Function.Surjective Φ := fun d ↦ by
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective d
    obtain ⟨hx', hmem⟩ := hΔU hx
    exact hmem
  have : Finite (Δ ⧸ P.subgroupOf Δ) := Finite.of_surjective Φ hsurj
  exact ⟨Nat.card_pos.ne'⟩

private def ratFacInt (p : ℕ) : ℚˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd
    (((u : ℚ).num.natAbs.factorization p : ℤ) - ((u : ℚ).den.factorization p : ℤ))
  map_one' := by simp
  map_mul' u v := by
    rw [← ofAdd_add]
    congr 1
    set x : ℚ := (u : ℚ)
    set y : ℚ := (v : ℚ)
    set z : ℚ := ((u * v : ℚˣ) : ℚ)
    have hx0 : x ≠ 0 := u.ne_zero
    have hy0 : y ≠ 0 := v.ne_zero
    have hz0 : z ≠ 0 := (u * v).ne_zero
    have hxn : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx0)
    have hyn : y.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hy0)
    have hzn : z.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hz0)
    have heq_rat : (z.num : ℚ) / (z.den : ℚ) =
        ((x.num : ℚ) / (x.den : ℚ)) * ((y.num : ℚ) / (y.den : ℚ)) := by
      rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]; rfl
    rw [div_mul_div_comm,
      div_eq_div_iff (Nat.cast_ne_zero.mpr z.den_nz)
        (mul_ne_zero (Nat.cast_ne_zero.mpr x.den_nz) (Nat.cast_ne_zero.mpr y.den_nz))] at heq_rat
    have heq_int : z.num * ((x.den * y.den : ℕ) : ℤ) = (x.num * y.num) * (z.den : ℤ) := by
      exact_mod_cast heq_rat
    have heq_nat : z.num.natAbs * (x.den * y.den) = (x.num.natAbs * y.num.natAbs) * z.den := by
      have h := congrArg Int.natAbs heq_int
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
    have hfac := congrArg (fun n : ℕ ↦ (n.factorization p : ℤ)) heq_nat
    simp only [Nat.factorization_mul hzn (mul_ne_zero x.den_nz y.den_nz),
      Nat.factorization_mul x.den_nz y.den_nz,
      Nat.factorization_mul (mul_ne_zero hxn hyn) z.den_nz,
      Nat.factorization_mul hxn hyn, Finsupp.add_apply, Nat.cast_add] at hfac
    linarith

/-- The `p`-adic valuation homomorphism `ℚˣ →* Multiplicative (ZMod q)` reduced modulo `q`. -/
def ratValZMod (q p : ℕ) : ℚˣ →* Multiplicative (ZMod q) :=
  { toFun := fun u ↦ Multiplicative.ofAdd ((Multiplicative.toAdd (ratFacInt p u) : ℤ) : ZMod q)
    map_one' := by simp
    map_mul' := fun u v ↦ by simp [← ofAdd_add, map_mul] }

/-- Explicit formula for `ratValZMod q p u` on a nonzero rational `u : ℚˣ`. -/
theorem ratValZMod_apply (q p : ℕ) (u : ℚˣ) :
    ratValZMod q p u =
      Multiplicative.ofAdd
        ((((u : ℚ).num.natAbs.factorization p : ℤ) - ((u : ℚ).den.factorization p : ℤ)) :
          ZMod q) := by
  simp [ratValZMod, ratFacInt]

/-- Explicit evaluation of `Multiplicative.toAdd (ratValZMod q p u)` on a nonzero rational
`u : ℚˣ`. -/
theorem toAdd_ratValZMod (q p : ℕ) (u : ℚˣ) :
    Multiplicative.toAdd (ratValZMod q p u) =
      ((((u : ℚ).num.natAbs.factorization p : ℤ) - ((u : ℚ).den.factorization p : ℤ)) :
        ZMod q) := by
  simp [ratValZMod, ratFacInt]

/-- Evaluation of `ratValZMod q p` on a nonzero integer `b : ℤ` is `v_p(|b|) mod q`. -/
theorem toAdd_ratValZMod_int (q p : ℕ) {b : ℤ} (hb : b ≠ 0) :
    Multiplicative.toAdd (ratValZMod q p (Units.mk0 (b : ℚ) (Int.cast_ne_zero.mpr hb))) =
      (b.natAbs.factorization p : ZMod q) := by
  simp [ratValZMod, ratFacInt]

/-- Every `q`-th power in `ℚˣ` lies in the kernel of `ratValZMod q p`. -/
theorem toAdd_ratValZMod_pow (q p : ℕ) (u : ℚˣ) :
    Multiplicative.toAdd (ratValZMod q p (u ^ q)) = 0 := by
  rw [map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- The polynomial `(qthPowerPoly q B).map ℚ` splits in any extension `E / ℚ` containing a
primitive `q`-th root of unity and a `q`-th root of every `b ∈ B`. -/
theorem splits_qthPowerPoly_of_isPrimitiveRoot {q : ℕ} (B : Finset ℤ)
    {E : Type*} [Field E] [Algebra ℚ E] {ζ : E} (hζ : IsPrimitiveRoot ζ q)
    (hpow : ∀ b ∈ B, ∃ y : E, y ^ q = (b : E)) :
    (((qthPowerPoly q B).map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits := by
  have hmap : (((qthPowerPoly q B).map (Int.castRingHom ℚ)).map (algebraMap ℚ E)) =
      ∏ b ∈ B, (Polynomial.X ^ q - Polynomial.C (b : E)) := by
    simp [qthPowerPoly_def, Polynomial.map_prod]
  rw [hmap]
  refine Polynomial.Splits.prod fun b hb ↦ ?_
  obtain ⟨y, hy⟩ := hpow b hb
  exact X_pow_sub_C_splits_of_isPrimitiveRoot hζ hy

/-- Every root of `(qthPowerPoly q B).map ℚ` in `E` is a `q`-th root of some `b ∈ B`. -/
theorem exists_mem_pow_eq_of_mem_rootSet_qthPowerPoly {q : ℕ} {B : Finset ℤ}
    {E : Type*} [Field E] [Algebra ℚ E]
    (x : ((qthPowerPoly q B).map (Int.castRingHom ℚ)).rootSet E) :
    ∃ b ∈ B, (x : E) ^ q = (b : E) := by
  have haeval := Polynomial.aeval_eq_zero_of_mem_rootSet x.2
  have hg : (qthPowerPoly q B).map (Int.castRingHom ℚ) =
      ∏ b ∈ B, (Polynomial.X ^ q - Polynomial.C (b : ℚ)) := by
    simp [qthPowerPoly_def, Polynomial.map_prod]
  have hmap_eval : Polynomial.aeval (x : E)
      (∏ b ∈ B, (Polynomial.X ^ q - Polynomial.C (b : ℚ))) = 0 := by
    rwa [← hg]
  rw [map_prod, Finset.prod_eq_zero_iff] at hmap_eval
  rcases hmap_eval with ⟨b, hb, hbx⟩
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_intCast, sub_eq_zero] at hbx
  exact ⟨b, hb, hbx⟩

/-- If an extension `E / ℚ` splits `(qthPowerPoly q B).map ℚ` (`q ≠ 0`, `0 ∉ B`) and carries an
automorphism `ϕ : E ≃ₐ[ℚ] E` fixing no root of `qthPowerPoly q B` in `E`, then `B` does not
contain a `q`-th power modulo almost every prime. -/
theorem not_containsQthPowerModAlmostAllPrimes_of_exists_algEquiv {q : ℕ} (hq : q ≠ 0)
    {B : Finset ℤ} (h0B : (0 : ℤ) ∉ B) (E : Type*) [Field E] [Algebra ℚ E]
    (hsplit : (((qthPowerPoly q B).map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)
    (ϕ : E ≃ₐ[ℚ] E)
    (hfix : ∀ x : ((qthPowerPoly q B).map (Int.castRingHom ℚ)).rootSet E, ϕ (x : E) ≠ (x : E)) :
    ¬ ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ) := by
  classical
  set f := qthPowerPoly q B
  set g := f.map (Int.castRingHom ℚ)
  have : Fact ((g.map (algebraMap ℚ E)).Splits) := ⟨hsplit⟩
  have hf_mon : f.Monic := monic_qthPowerPoly hq B
  have hf_disc : f.discr ≠ 0 := discr_qthPowerPoly_ne_zero hq h0B
  have hdens := Polynomial.hasNaturalDensity_modRootPrimeSet_of_splits hf_mon hf_disc E
  rw [containsQthPowerModAlmostAllPrimes_coe_iff_hasNaturalDensity_modRootPrimeSet]
  intro h1
  have heq := hdens.unique h1
  have hG_pos : (0 : ℝ) < (Nat.card g.Gal : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [div_eq_one_iff_eq hG_pos.ne'] at heq
  have hall := (natCard_subtype_eq_iff_forall
    (fun σ : g.Gal ↦ ∃ α : g.rootSet E, Polynomial.Gal.galActionHom g E σ α = α)).mp
    (by exact_mod_cast heq)
  obtain ⟨α, hα⟩ := hall (Polynomial.Gal.restrict g E ϕ)
  have hϕα : ϕ (α : E) = (α : E) := by
    rw [← Polynomial.Gal.galActionHom_restrict g E ϕ α, hα]
  exact hfix α hϕα

/-! ### 3. Fried--Filaseta--Richman quadratic local-global equivalence (`q = 2`) -/

private theorem zmod_two_sq_eq_self (z : ZMod 2) : z = z ^ 2 := by
  fin_cases z
  · exact (zero_pow two_ne_zero).symm
  · exact (one_pow 2).symm

private theorem forall_prime_containsQthPowerMod_two_of_exists_odd_isSquare {A : Finset ℤ}
    (h : ∃ S ⊆ A, Odd S.card ∧ IsSquare (∏ a ∈ S, a)) (p : ℕ) (hp : p.Prime) :
    ContainsQthPowerMod 2 p (A : Set ℤ) := by
  classical
  rcases h with ⟨S, hSA, hodd, m, hm⟩
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hodd.pos
  have : Fact p.Prime := ⟨hp⟩
  rw [containsQthPowerMod_iff]
  rcases hp.eq_two_or_odd' with rfl | hp_odd
  · exact ⟨a₀, Finset.mem_coe.mpr (hSA ha₀), (a₀ : ZMod 2), zmod_two_sq_eq_self _⟩
  · by_cases hz : ∃ a ∈ S, (a : ZMod p) = 0
    · rcases hz with ⟨a, haS, ha0⟩
      exact ⟨a, Finset.mem_coe.mpr (hSA haS), 0, by simp [ha0]⟩
    · push Not at hz
      by_contra hnot
      have hp2 : p ≠ 2 := fun h2 ↦ absurd (h2 ▸ hp_odd) (by decide)
      have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
      have hcard : Fintype.card (ZMod p) = p := ZMod.card p
      have hodd_mod : p % 2 = 1 := Nat.odd_iff.mp hp_odd
      have hpow_neg_one : ∀ a ∈ S, (a : ZMod p) ^ (p / 2) = -1 := fun a haS ↦ by
        have hnsq : ¬ IsSquare (a : ZMod p) := by
          rintro ⟨x, hx⟩
          exact hnot ⟨a, Finset.mem_coe.mpr (hSA haS), x, by rw [sq, ← hx]⟩
        have hsq1 : ((a : ZMod p) ^ (p / 2)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, Nat.two_mul_odd_div_two hodd_mod]
          simpa [hcard] using FiniteField.pow_card_sub_one_eq_one (a : ZMod p) (hz a haS)
        have hne1 : (a : ZMod p) ^ (p / 2) ≠ 1 := by
          have hsq_iff := FiniteField.isSquare_iff (F := ZMod p) hchar (hz a haS)
          rw [hcard] at hsq_iff
          exact hsq_iff.not.mp hnsq
        exact (sq_eq_one_iff.mp hsq1).resolve_left hne1
      have hprod_nz : (∏ a ∈ S, (a : ZMod p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hz
      have hprod_sq : IsSquare (∏ a ∈ S, (a : ZMod p)) := by
        refine ⟨(m : ZMod p), ?_⟩
        have hcast := congrArg (Int.castRingHom (ZMod p)) hm
        simpa [map_prod, map_mul] using hcast
      have h1 : (∏ a ∈ S, (a : ZMod p)) ^ (p / 2) = 1 := by
        have hsq_iff := FiniteField.isSquare_iff (F := ZMod p) hchar hprod_nz
        rw [hcard] at hsq_iff
        exact hsq_iff.mp hprod_sq
      have hm1 : (∏ a ∈ S, (a : ZMod p)) ^ (p / 2) = -1 := by
        calc (∏ a ∈ S, (a : ZMod p)) ^ (p / 2)
            = ∏ a ∈ S, (a : ZMod p) ^ (p / 2) := (Finset.prod_pow S (p / 2) _).symm
          _ = ∏ _a ∈ S, (-1 : ZMod p) := Finset.prod_congr rfl hpow_neg_one
          _ = (-1 : ZMod p) ^ S.card := Finset.prod_const _
          _ = -1 := hodd.neg_one_pow
      have h20 : (2 : ZMod p) = 0 := by
        have h1m1 : (1 : ZMod p) = -1 := h1.symm.trans hm1
        calc (2 : ZMod p) = 1 + 1 := one_add_one_eq_two.symm
          _ = 1 + -1 := by nth_rw 2 [h1m1]
          _ = 0 := add_neg_cancel 1
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 p).mp h20))

private def ratSignZMod2 : ℚˣ →* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (if (u : ℚ) < 0 then 1 else 0)
  map_one' := by norm_num
  map_mul' u v := by
    rw [← ofAdd_add]
    congr 1
    rcases lt_trichotomy (u : ℚ) 0 with hu | hu | hu
    · rcases lt_trichotomy (v : ℚ) 0 with hv | hv | hv
      · have huv : ¬ ((u * v : ℚˣ) : ℚ) < 0 := not_lt.mpr (mul_pos_of_neg_of_neg hu hv).le
        simp only [hu, hv, huv, ↓reduceIte]
        decide
      · exact absurd hv v.ne_zero
      · have huv : ((u * v : ℚˣ) : ℚ) < 0 := mul_neg_of_neg_of_pos hu hv
        simp only [hu, not_lt.mpr hv.le, huv, ↓reduceIte, add_zero]
    · exact absurd hu u.ne_zero
    · rcases lt_trichotomy (v : ℚ) 0 with hv | hv | hv
      · have huv : ((u * v : ℚˣ) : ℚ) < 0 := mul_neg_of_pos_of_neg hu hv
        simp only [not_lt.mpr hu.le, hv, huv, ↓reduceIte, zero_add]
      · exact absurd hv v.ne_zero
      · have huv : ¬ ((u * v : ℚˣ) : ℚ) < 0 := not_lt.mpr (mul_pos hu hv).le
        simp only [not_lt.mpr hu.le, not_lt.mpr hv.le, huv, ↓reduceIte, add_zero]

private theorem toAdd_ratSignZMod2_sq (u : ℚˣ) :
    Multiplicative.toAdd (ratSignZMod2 (u ^ 2)) = 0 := by
  rw [map_pow, toAdd_pow, two_nsmul]
  generalize Multiplicative.toAdd (ratSignZMod2 u) = z
  fin_cases z <;> decide

private theorem zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have hlt : z.val < 2 := ZMod.val_lt z
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
  · left
    have hz0 : z.val = 0 := Nat.lt_one_iff.mp h0
    rw [← ZMod.natCast_zmod_val z, hz0, Nat.cast_zero]
  · right
    rw [← ZMod.natCast_zmod_val z, h1, Nat.cast_one]

private theorem zmod2_rootsOfUnity_mul (a b : ZMod 2) :
    (if a + b = 0 then (1 : ℚ) else -1) =
      (if a = 0 then (1 : ℚ) else -1) * (if b = 0 then (1 : ℚ) else -1) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl
  · simp
  · simp [h10]
  · simp [h10]
  · simp [h10, h11]

private def zmod2ToRootsOfUnity : Multiplicative (ZMod 2) →* rootsOfUnity 2 ℚ where
  toFun x := if Multiplicative.toAdd x = 0 then 1
    else rootsOfUnity.mkOfPowEq (-1 : ℚ) (by norm_num : (-1 : ℚ) ^ 2 = 1)
  map_one' := by simp
  map_mul' x y := by
    apply rootsOfUnity.coe_injective
    have hpow2 : (-1 : ℚ) ^ 2 = 1 := by norm_num
    have hcoe : ∀ z : ZMod 2,
        ((if z = 0 then (1 : rootsOfUnity 2 ℚ)
          else rootsOfUnity.mkOfPowEq (-1 : ℚ) hpow2 : rootsOfUnity 2 ℚ) : ℚˣ).val =
          if z = 0 then (1 : ℚ) else -1 := fun z ↦ by
      by_cases hz : z = 0
      · simp [hz]
      · simp [hz]
    have hmul : Multiplicative.toAdd (x * y) =
        Multiplicative.toAdd x + Multiplicative.toAdd y := rfl
    change (((if Multiplicative.toAdd (x * y) = 0 then (1 : rootsOfUnity 2 ℚ)
        else rootsOfUnity.mkOfPowEq (-1 : ℚ) hpow2 : rootsOfUnity 2 ℚ) : ℚˣ) : ℚ) =
      ((((if Multiplicative.toAdd x = 0 then (1 : rootsOfUnity 2 ℚ)
          else rootsOfUnity.mkOfPowEq (-1 : ℚ) hpow2) *
        (if Multiplicative.toAdd y = 0 then (1 : rootsOfUnity 2 ℚ)
          else rootsOfUnity.mkOfPowEq (-1 : ℚ) hpow2) : rootsOfUnity 2 ℚ) : ℚˣ) : ℚ)
    rw [hmul, Subgroup.coe_mul, Units.val_mul, hcoe, hcoe, hcoe]
    exact zmod2_rootsOfUnity_mul _ _

private theorem zmod2_eq_ite (z : ZMod 2) : z = if z = 1 then 1 else 0 := by
  rcases zmod_two_eq_zero_or_one z with rfl | rfl
  · simp
  · simp

/-- **Quadratic local-global characterization (`q = 2`, almost all primes).** For any finite set
`A` of nonzero integers, `A` contains a square modulo almost every prime if and only if some subset
`S ⊆ A` of odd cardinality has a perfect-square product in `ℤ`. -/
theorem containsQthPowerModAlmostAllPrimes_two_iff {A : Finset ℤ} (hA : ∀ a ∈ A, a ≠ 0) :
    ContainsQthPowerModAlmostAllPrimes 2 (A : Set ℤ) ↔
      ∃ S ⊆ A, Odd S.card ∧ IsSquare (∏ a ∈ S, a) := by
  classical
  refine ⟨?_, fun h ↦ containsQthPowerModAlmostAllPrimes_of_forall_prime
    (forall_prime_containsQthPowerMod_two_of_exists_odd_isSquare h)⟩
  contrapose
  intro hnot
  have h0A : (0 : ℤ) ∉ A := fun h0 ↦ hA 0 h0 rfl
  let P : Finset ℕ := A.biUnion fun a ↦ a.natAbs.primeFactors
  let uA : A → ℚˣ := fun a ↦ Units.mk0 (a.1 : ℚ) (Int.cast_ne_zero.mpr (hA a.1 a.2))
  let vec : ℚˣ →* (Option P → Multiplicative (ZMod 2)) :=
    MonoidHom.pi fun o ↦ match o with
      | none => ratSignZMod2
      | some p => ratValZMod 2 p.1
  let L_coord : Option P → (A → ZMod 2) →ₗ[ZMod 2] ZMod 2 := fun o ↦
    { toFun := fun c ↦ ∑ a : A, c a * Multiplicative.toAdd (vec (uA a) o)
      map_add' := fun c₁ c₂ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [smul_eq_mul, Finset.mul_sum, mul_assoc] }
  let K_sum : (A → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun c ↦ ∑ a : A, c a
      map_add' := fun c₁ c₂ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [smul_eq_mul, Finset.mul_sum] }
  have hker : (⨅ o : Option P, LinearMap.ker (L_coord o)) ≤ LinearMap.ker K_sum := by
    intro c hc
    rw [Submodule.mem_iInf] at hc
    rw [LinearMap.mem_ker]
    let S : Finset ℤ := (Finset.univ.filter fun a : A ↦ c a = 1).image Subtype.val
    have hSA : S ⊆ A := by
      rintro x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact a.2
    have hc_eq_ite : ∀ a : A, c a = if c a = 1 then 1 else 0 := fun a ↦ zmod2_eq_ite (c a)
    have hvec_prod : vec (∏ a ∈ Finset.univ.filter (fun a : A ↦ c a = 1), uA a) = 1 := by
      ext o
      rw [map_prod, Finset.prod_apply, Pi.one_apply]
      apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd (∏ a ∈ Finset.univ.filter (fun a : A ↦ c a = 1),
        vec (uA a) o) = 0
      have htoAdd : Multiplicative.toAdd (∏ a ∈ Finset.univ.filter (fun a : A ↦ c a = 1),
          vec (uA a) o) =
          ∑ a ∈ Finset.univ.filter (fun a : A ↦ c a = 1), Multiplicative.toAdd (vec (uA a) o) :=
        toAdd_prod (Finset.univ.filter (fun a : A ↦ c a = 1)) (fun a ↦ vec (uA a) o)
      rw [htoAdd]
      have ho := LinearMap.mem_ker.mp (hc o)
      change ∑ a : A, c a * Multiplicative.toAdd (vec (uA a) o) = 0 at ho
      rw [← ho, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      conv_rhs => rw [hc_eq_ite a]
      split_ifs <;> simp
    have hprod_val : ((∏ a ∈ Finset.univ.filter (fun a : A ↦ c a = 1), uA a : ℚˣ) : ℚ) =
        ((∏ x ∈ S, x : ℤ) : ℚ) := by
      rw [Finset.prod_image (fun _ _ _ _ h ↦ Subtype.ext h), Units.coe_prod]
      simp [uA]
    have hprod_nz : (∏ x ∈ S, x) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x hx ↦ hA x (hSA hx)
    have hsq : IsSquare (∏ x ∈ S, x) := by
      rw [Int.isSquare_iff_nonneg_even_factorization]
      refine ⟨?_, fun p hp ↦ ?_⟩
      · have hnone := congrArg (fun f ↦ Multiplicative.toAdd (f none)) hvec_prod
        change Multiplicative.toAdd
          (ratSignZMod2 (∏ a ∈ Finset.univ.filter (fun a : A ↦ c a = 1), uA a)) = 0 at hnone
        dsimp only [ratSignZMod2, MonoidHom.coe_mk, OneHom.coe_mk] at hnone
        rw [toAdd_ofAdd, hprod_val] at hnone
        by_contra hneg
        push Not at hneg
        have hneg' : ((∏ x ∈ S, x : ℤ) : ℚ) < 0 := by exact_mod_cast hneg
        have h10 : (if ((∏ x ∈ S, x : ℤ) : ℚ) < 0 then (1 : ZMod 2) else 0) = 1 :=
          ite_eq_left_iff.mpr fun h ↦ absurd hneg' h
        rw [h10] at hnone
        exact one_ne_zero hnone
      · by_cases hpP : p ∈ P
        · have hsome := congrArg (fun f ↦ Multiplicative.toAdd (f (some ⟨p, hpP⟩))) hvec_prod
          change Multiplicative.toAdd
            (ratValZMod 2 p (∏ a ∈ Finset.univ.filter (fun a : A ↦ c a = 1), uA a)) = 0 at hsome
          have hu_eq : ∏ a ∈ Finset.univ.filter (fun a : A ↦ c a = 1), uA a =
              Units.mk0 ((∏ x ∈ S, x : ℤ) : ℚ) (Int.cast_ne_zero.mpr hprod_nz) :=
            Units.ext hprod_val
          rw [hu_eq, toAdd_ratValZMod_int 2 p hprod_nz] at hsome
          exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp hsome)
        · have h0 : (∏ x ∈ S, x).natAbs.factorization p = 0 := by
            rw [Nat.factorization_eq_zero_iff]
            refine Or.inr (Or.inl fun hdvd ↦ hpP ?_)
            have hdvd_prod : p ∣ ∏ x ∈ S, x.natAbs := by
              have hna : (∏ x ∈ S, x).natAbs = ∏ x ∈ S, x.natAbs := Int.natAbs_prod _ _
              rwa [← hna]
            obtain ⟨x, hxS, hpx⟩ := hp.prime.exists_mem_finset_dvd hdvd_prod
            exact Finset.mem_biUnion.mpr ⟨x, hSA hxS,
              Nat.mem_primeFactors.mpr ⟨hp, hpx, Int.natAbs_ne_zero.mpr (hA x (hSA hxS))⟩⟩
          rw [h0]
          exact Even.zero
    have hnot_odd : ¬ Odd S.card := fun hodd ↦ hnot ⟨S, hSA, hodd, hsq⟩
    have heven : Even S.card := Nat.not_odd_iff_even.mp hnot_odd
    have hcard_S : S.card = (Finset.univ.filter fun a : A ↦ c a = 1).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    change ∑ a : A, c a = 0
    have hsum_card : (∑ a : A, c a) = (S.card : ZMod 2) := by
      rw [hcard_S, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ ↦ hc_eq_ite a
    rw [hsum_card]
    exact (ZMod.natCast_eq_zero_iff _ 2).mpr (even_iff_two_dvd.mp heven)
  have hmem := mem_span_of_iInf_ker_le_ker hker
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨w, hw⟩
  have hw_eval : ∀ a : A, (∑ o : Option P, w o * Multiplicative.toAdd (vec (uA a) o)) = 1 := by
    intro a
    have h1 := LinearMap.congr_fun hw (Pi.single a (1 : ZMod 2))
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h1
    have hL : ∀ o : Option P, L_coord o (Pi.single a (1 : ZMod 2)) =
        Multiplicative.toAdd (vec (uA a) o) := fun o ↦ by
      change ∑ x : A, (Pi.single a (1 : ZMod 2) : A → ZMod 2) x *
        Multiplicative.toAdd (vec (uA x) o) = _
      simp [Pi.single_apply]
    have hK : K_sum (Pi.single a (1 : ZMod 2)) = 1 := by
      change ∑ x : A, (Pi.single a (1 : ZMod 2) : A → ZMod 2) x = 1
      simp [Pi.single_apply]
    simp_rw [hL, hK] at h1
    exact h1
  let ψ_raw : ℚˣ →* rootsOfUnity 2 ℚ :=
    zmod2ToRootsOfUnity.comp
      { toFun := fun u ↦ Multiplicative.ofAdd
          (∑ o : Option P, w o * Multiplicative.toAdd (vec u o))
        map_one' := by simp
        map_mul' := fun u₁ u₂ ↦ by
          rw [← ofAdd_add]
          congr 1
          simp [map_mul, mul_add, Finset.sum_add_distrib] }
  have hψ_sq : ∀ u : ℚˣ, ψ_raw (u ^ 2) = 1 := fun u ↦ by
    have hvo : ∀ o : Option P, Multiplicative.toAdd (vec (u ^ 2) o) = 0 := fun o ↦ by
      cases o with
      | none => exact toAdd_ratSignZMod2_sq u
      | some p => exact toAdd_ratValZMod_pow 2 p.1 u
    have hsum0 : (∑ o : Option P, w o * Multiplicative.toAdd (vec (u ^ 2) o)) = 0 :=
      Finset.sum_eq_zero fun o _ ↦ by rw [hvo o, mul_zero]
    change zmod2ToRootsOfUnity (Multiplicative.ofAdd
      (∑ o : Option P, w o * Multiplicative.toAdd (vec (u ^ 2) o))) = 1
    rw [hsum0, ofAdd_zero, map_one]
  let Δ : Subgroup ℚˣ := Subgroup.closure (Set.range uA)
  let P₂ : Subgroup ℚˣ := (powMonoidHom 2 : ℚˣ →* ℚˣ).range
  have : P₂.IsFiniteRelIndex Δ := isFiniteRelIndex_closure_range two_ne_zero uA
  let χ : Δ ⧸ P₂.subgroupOf Δ →* rootsOfUnity 2 ℚ :=
    QuotientGroup.lift (P₂.subgroupOf Δ) (ψ_raw.comp Δ.subtype) fun x hx ↦ by
      obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp hx
      change ψ_raw (x : ℚˣ) = 1
      rw [← hc]
      exact hψ_sq c
  let E := AlgebraicClosure ℚ
  have hroots : ∀ u ∈ Δ, ∃ x : E, x ^ 2 = algebraMap ℚ E u :=
    fun u _ ↦ IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ E u) two_pos
  set M := TauCeti.kummerField E 2 Δ
  have hex : ∃ σ : M ≃ₐ[ℚ] M, ∀ (a : Δ) (y : M), y ^ 2 = algebraMap ℚ M (a : ℚˣ) →
      σ y = ((χ (QuotientGroup.mk a) : ℚˣ) : ℚ) • y := by
    have : HasEnoughRootsOfUnity ℚ 2 := PaperLib.HasEnoughRootsOfUnity.of_neZero_two
    have : (P₂.subgroupOf Δ).FiniteIndex := ⟨Subgroup.relIndex_ne_zero⟩
    have : FiniteDimensional ℚ M := TauCeti.finiteDimensional_kummerField
    have : IsAbelianGalois ℚ M := TauCeti.isAbelianGalois_kummerField
    have hinj : Function.Injective (algebraMap ℚ M) := (algebraMap ℚ M).injective
    choose r hr using fun a : Δ ↦ TauCeti.exists_pow_eq_kummerField hroots a a.2
    have hr0 : ∀ a : Δ, r a ≠ 0 := fun a h0 ↦ by
      have h := hr a
      rw [h0, zero_pow two_ne_zero] at h
      exact (map_ne_zero_iff (algebraMap ℚ M) hinj).mpr a.1.ne_zero h.symm
    have hunit : ∀ (σ : M ≃ₐ[ℚ] M) (a : Δ),
        ∃ z : rootsOfUnity 2 ℚ, algebraMap ℚ M ((z : ℚˣ) : ℚ) = σ (r a) / r a := by
      intro σ a
      obtain ⟨u, hu⟩ := σ.exists_apply_eq_algebraMap_mul_of_pow_eq (hr a)
      have hu_div : algebraMap ℚ M (u : ℚ) = σ (r a) / r a := by
        rw [hu, mul_div_cancel_right₀ _ (hr0 a)]
      have hu_pow : u ^ 2 = 1 := by
        apply Units.ext; apply hinj
        rw [Units.val_pow_eq_pow_val, map_pow, hu_div, div_pow, ← map_pow, hr a,
          AlgEquiv.commutes, div_self (by simp), Units.val_one, map_one]
      exact ⟨⟨u, (mem_rootsOfUnity 2 u).mpr hu_pow⟩, hu_div⟩
    choose pairUnit hpairUnit using hunit
    let Φ (σ : M ≃ₐ[ℚ] M) : Δ ⧸ P₂.subgroupOf Δ →* rootsOfUnity 2 ℚ :=
      QuotientGroup.lift (P₂.subgroupOf Δ)
        { toFun := pairUnit σ
          map_one' := by
            apply Subtype.ext; apply Units.ext; apply hinj
            rw [hpairUnit, OneMemClass.coe_one, Units.val_one, map_one]
            exact σ.apply_div_self_eq_one_of_pow_eq (n := 2) (c := 1) (by simp [hr])
          map_mul' := fun a b ↦ by
            apply Subtype.ext; apply Units.ext; apply hinj
            rw [Subgroup.coe_mul, Units.val_mul, map_mul, hpairUnit, hpairUnit, hpairUnit]
            exact σ.apply_div_self_eq_mul_of_pow_eq (n := 2) (by simp [mul_pow, hr]) }
        fun a ha ↦ by
          obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 ha
          apply Subtype.ext; apply Units.ext; apply hinj
          dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
          rw [hpairUnit, OneMemClass.coe_one, Units.val_one, map_one]
          exact σ.apply_div_self_eq_one_of_pow_eq (n := 2) (c := c) (by simp [hr, ← hc])
    have hΦ_inj : Function.Injective Φ := by
      intro σ τ h
      apply AlgEquiv.coe_toAlgHom_injective
      refine IntermediateField.algHom_ext_of_eq_adjoin ℚ TauCeti.kummerField_def
        fun x ⟨a, ha, hx⟩ ↦ ?_
      let y : M := ⟨x, TauCeti.mem_kummerField_of_pow_eq ha hx⟩
      have hy : y ^ 2 = algebraMap ℚ M a := Subtype.ext (by simpa using hx)
      have hy0 : y ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow two_ne_zero] at hy
        exact (map_ne_zero_iff (algebraMap ℚ M) hinj).mpr a.ne_zero hy.symm
      have hpair_eq : pairUnit σ ⟨a, ha⟩ = pairUnit τ ⟨a, ha⟩ :=
        DFunLike.congr_fun h (QuotientGroup.mk (⟨a, ha⟩ : Δ))
      have hdiv_r : σ (r ⟨a, ha⟩) / r ⟨a, ha⟩ = τ (r ⟨a, ha⟩) / r ⟨a, ha⟩ := by
        rw [← hpairUnit, ← hpairUnit, hpair_eq]
      have hpow : y ^ 2 = r ⟨a, ha⟩ ^ 2 := hy.trans (hr ⟨a, ha⟩).symm
      have hdiv_y : σ y / y = τ y / y := by
        rw [σ.apply_div_self_eq_of_pow_eq hpow, τ.apply_div_self_eq_of_pow_eq hpow, hdiv_r]
      exact (div_left_inj₀ hy0).mp hdiv_y
    let emb : (Δ ⧸ P₂.subgroupOf Δ →* rootsOfUnity 2 ℚ) → (Δ ⧸ P₂.subgroupOf Δ →* ℚ) :=
      fun ψ ↦ ((Units.coeHom ℚ).comp (rootsOfUnity 2 ℚ).subtype).comp ψ
    have hemb_inj : Function.Injective emb := fun ψ₁ ψ₂ h ↦ by
      apply MonoidHom.ext; intro d
      exact Subtype.ext (Units.ext (DFunLike.congr_fun h d))
    have : Finite (Δ ⧸ P₂.subgroupOf Δ →* rootsOfUnity 2 ℚ) :=
      Finite.of_injective emb hemb_inj
    have hcard_le :
        Nat.card (Δ ⧸ P₂.subgroupOf Δ →* rootsOfUnity 2 ℚ) ≤ Nat.card (M ≃ₐ[ℚ] M) := by
      calc Nat.card (Δ ⧸ P₂.subgroupOf Δ →* rootsOfUnity 2 ℚ)
          ≤ Nat.card (Δ ⧸ P₂.subgroupOf Δ →* ℚ) := Nat.card_le_card_of_injective emb hemb_inj
        _ ≤ Nat.card (Δ ⧸ P₂.subgroupOf Δ) := TauCeti.natCard_monoidHom_le _ _
        _ = P₂.relIndex Δ := rfl
        _ = Module.finrank ℚ M := (TauCeti.finrank_kummerField hroots).symm
        _ = Nat.card (M ≃ₐ[ℚ] M) := (IsGalois.card_aut_eq_finrank ℚ M).symm
    have hΦ_surj : Function.Surjective Φ := by
      have := Fintype.ofFinite (M ≃ₐ[ℚ] M)
      have := Fintype.ofFinite (Δ ⧸ P₂.subgroupOf Δ →* rootsOfUnity 2 ℚ)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_le
      exact ((Fintype.bijective_iff_injective_and_card Φ).mpr
        ⟨hΦ_inj, le_antisymm (Fintype.card_le_of_injective Φ hΦ_inj) hcard_le⟩).2
    obtain ⟨σ, hσ⟩ := hΦ_surj χ
    refine ⟨σ, fun a y hy ↦ ?_⟩
    have hy0 : y ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hy
      exact (map_ne_zero_iff (algebraMap ℚ M) hinj).mpr a.1.ne_zero hy.symm
    have hdiv : σ y / y = algebraMap ℚ M ((χ (QuotientGroup.mk a) : ℚˣ) : ℚ) := by
      rw [σ.apply_div_self_eq_of_pow_eq (hy.trans (hr a).symm), ← hpairUnit, ← hσ]
      rfl
    rw [Algebra.smul_def, ← hdiv, div_mul_cancel₀ _ hy0]
  obtain ⟨σ₀, hσ₀⟩ := hex
  have hsplit : (((qthPowerPoly 2 A).map (Int.castRingHom ℚ)).map (algebraMap ℚ M)).Splits := by
    refine splits_qthPowerPoly_of_isPrimitiveRoot A
      (IsPrimitiveRoot.neg_one 0 two_ne_zero.symm) fun a ha ↦ ?_
    have huΔ : uA ⟨a, ha⟩ ∈ Δ := Subgroup.subset_closure ⟨⟨a, ha⟩, rfl⟩
    obtain ⟨y, hy⟩ := TauCeti.exists_pow_eq_kummerField hroots (uA ⟨a, ha⟩) huΔ
    exact ⟨y, by simpa [uA] using hy⟩
  refine not_containsQthPowerModAlmostAllPrimes_of_exists_algEquiv two_ne_zero h0A M hsplit σ₀
    fun x hx_fix ↦ ?_
  obtain ⟨a, haA, hx_pow⟩ := exists_mem_pow_eq_of_mem_rootSet_qthPowerPoly x
  have huΔ : uA ⟨a, haA⟩ ∈ Δ := Subgroup.subset_closure ⟨⟨a, haA⟩, rfl⟩
  have hx_pow' : (x : M) ^ 2 = algebraMap ℚ M (uA ⟨a, haA⟩ : ℚˣ) := by simpa [uA] using hx_pow
  have hsmul := hσ₀ ⟨uA ⟨a, haA⟩, huΔ⟩ x hx_pow'
  have hpair_val : χ (QuotientGroup.mk ⟨uA ⟨a, haA⟩, huΔ⟩) =
      rootsOfUnity.mkOfPowEq (-1 : ℚ) (by norm_num) := by
    change zmod2ToRootsOfUnity (Multiplicative.ofAdd
      (∑ o : Option P, w o * Multiplicative.toAdd (vec (uA ⟨a, haA⟩) o))) = _
    rw [hw_eval ⟨a, haA⟩]
    rfl
  rw [hpair_val, rootsOfUnity.coe_mkOfPowEq, neg_one_smul] at hsmul
  have hx0 : (x : M) = 0 := CharZero.eq_neg_self_iff.mp (hx_fix.symm.trans hsmul)
  rw [hx0, zero_pow two_ne_zero] at hx_pow
  exact hA a haA (Int.cast_eq_zero.mp hx_pow.symm)

/-- **Quadratic local-global characterization (`q = 2`, all primes).** For any finite set `A` of
nonzero integers, `A` contains a square modulo every prime if and only if some subset `S ⊆ A` of
odd cardinality has a perfect-square product in `ℤ`. -/
theorem forall_prime_containsQthPowerMod_two_iff {A : Finset ℤ} (hA : ∀ a ∈ A, a ≠ 0) :
    (∀ p : ℕ, p.Prime → ContainsQthPowerMod 2 p (A : Set ℤ)) ↔
      ∃ S ⊆ A, Odd S.card ∧ IsSquare (∏ a ∈ S, a) :=
  ⟨fun h ↦ (containsQthPowerModAlmostAllPrimes_two_iff hA).mp
      (containsQthPowerModAlmostAllPrimes_of_forall_prime h),
    forall_prime_containsQthPowerMod_two_of_exists_odd_isSquare⟩

end Papers.arxiv_2308_13167
