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

public import Papers.arxiv_2310_11337.NestedTowerCriterion
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes

import PaperLib.NumberTheory.NumberField.NormValuation
import PaperLib.NumberTheory.NumberField.RootDiscriminant
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.RamificationInertia.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.NumberTheory.DedekindDomain.RelNorm
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.RingTheory.DedekindDomain.Different.Derivative
import TauCeti.RingTheory.Polynomial.Eisenstein.Basic

/-!
# Prime-Root Tower Extensions and Northcott Characterization

This module formalizes Widmer's prime-root characterization refining Bombieri and Zannier's
radical corollary (`(\ref{cor: BoZa})`, L462–469) under standard Lean axioms from Martin Widmer's
*"On the Northcott property for infinite extensions"* (`arXiv:2310.11337v1`, Section 1):

* For any number field $K$, strictly increasing primes $p_0 < p_1 < \dots$, positive integers
  $d_0, d_1, \dots$, and radicals $r_n \in \Omega$ satisfying $r_n^{d_n} = p_n$, the extension
  $K(r_0, r_1, \dots)$ satisfies the Northcott property if and only if $\log p_n / d_n \to \infty$
  (`hasPropertyN_adjoin_prime_roots_iff`).
* Reusable prefix-tower API (`prefixField`, `finrank_of_unramified_prime_root`,
  `prefixField_notMem_ramifiedPrimes`, `prime_root_step_lt`) for Eisenstein irreducibility,
  ramification control, and strict step growth.

## Main declarations

* `exists_prime_roots`, `absMulHeight₁_of_pow_eq_prime`, `prefixField`, `prefixField_def`,
  `prefixField_zero`, `prefixField_succ`, `prefixField_mono`, `iSup_prefixField_eq_adjoin_range`,
  `finiteDimensional_prefixField`, `finrank_of_unramified_prime_root`,
  `prefixField_notMem_ramifiedPrimes`, `prime_root_step_lt`, `hasPropertyN_adjoin_prime_roots_iff`
  (in `namespace Papers.«arxiv-2310.11337»`).

## Source correspondence

* `NforAb_rev.tex` (`arXiv:2310.11337v1`): Section 1 (L462–469).
-/

public section

open Filter IntermediateField IsDedekindDomain Module NumberField Polynomial
open scoped NumberField

namespace Papers.arxiv_2310_11337

/-! ### Prime-Root Refinement of `(\ref{cor: BoZa})` (L462–469) -/

section PrimeRootRefinement

private lemma finrank_field_pos (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] : 0 < Module.finrank F E := Module.finrank_pos

private lemma finrank_field_mul (K F E : Type*) [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E] :
    Module.finrank K F * Module.finrank F E = Module.finrank K E := Module.finrank_mul_finrank K F E

/-- In any algebraically closed field $\Omega$, every sequence of natural numbers $p_n$ and
positive exponents $d_n \ge 1$ admits $d_n$-th roots $r_n \in \Omega$ with $r_n^{d_n} = p_n$. -/
theorem exists_prime_roots (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    (p d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) : ∃ r : ℕ → Ω, ∀ n, r n ^ d n = (p n : Ω) := by
  have hex : ∀ n : ℕ, ∃ x : Ω, x ^ d n = (p n : Ω) := fun n ↦ by
    have hdeg : (X ^ d n - C (p n : Ω)).degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (monic_X_pow_sub_C _ (by have := hd n; omega)).ne_zero,
        natDegree_X_pow_sub_C]
      exact_mod_cast (by have := hd n; omega : d n ≠ 0)
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (X ^ d n - C (p n : Ω)) hdeg
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx; exact ⟨x, hx⟩
  exact ⟨fun n ↦ (hex n).choose, fun n ↦ (hex n).choose_spec⟩

/-- If $r^d = p$ in a characteristic-zero field $\Omega$ for a prime $p$ and $d \ge 1$, then
$H(r) = \exp(\log p / d)$. -/
theorem absMulHeight₁_of_pow_eq_prime {Ω : Type*} [Field Ω] [CharZero Ω]
    {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d) {r : Ω} (hr : r ^ d = (p : Ω)) :
    NumberField.absMulHeight₁ r = Real.exp (Real.log (p : ℝ) / (d : ℝ)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpow : NumberField.absMulHeight₁ r ^ d = (p : ℝ) := by
    rw [← NumberField.absMulHeight₁_pow, hr, NumberField.absMulHeight₁_natCast]
  have hH_pos : 0 < NumberField.absMulHeight₁ r :=
    zero_lt_one.trans_le (NumberField.one_le_absMulHeight₁ r)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog : Real.log (NumberField.absMulHeight₁ r) = Real.log (p : ℝ) / (d : ℝ) := by
    have h1 := congrArg Real.log hpow; rw [Real.log_pow] at h1
    exact eq_div_of_mul_eq hd_ne (by linarith)
  rw [← hlog, Real.exp_log hH_pos]

private lemma injective_of_pow_eq_strictMono_prime {Ω : Type*} [Field Ω] [CharZero Ω]
    {p d : ℕ → ℕ} (hp_mono : StrictMono p) (hp_prime : ∀ n, (p n).Prime)
    (hd_pos : ∀ n, 1 ≤ d n) {r : ℕ → Ω} (hr : ∀ n, r n ^ d n = (p n : Ω)) :
    Function.Injective r := by
  intro m n hmn
  have hcast : ((p m ^ d n : ℕ) : Ω) = ((p n ^ d m : ℕ) : Ω) := by
    push_cast; rw [← hr m, ← hr n, ← pow_mul, ← pow_mul, hmn, mul_comm]
  have hdvd : p m ∣ p n := (hp_prime m).dvd_of_dvd_pow
    ((Nat.cast_injective hcast) ▸ dvd_pow_self (p m) (by have := hd_pos n; omega))
  exact hp_mono.injective (((hp_prime n).dvd_iff_eq (hp_prime m).ne_one).mp hdvd).symm

/-- The `k`-th prefix subfield $K(r_0, \dots, r_{k-1})$ inside $\Omega$ generated over $K$ by the
first `k` terms of `r : ℕ → Ω`. -/
noncomputable def prefixField (K : Type*) {Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (r : ℕ → Ω) (k : ℕ) : IntermediateField K Ω :=
  IntermediateField.adjoin K (r '' ↑(Finset.range k))

/-- Unfolding lemma for `prefixField`. -/
theorem prefixField_def (K : Type*) {Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (r : ℕ → Ω) (k : ℕ) :
    prefixField K r k = IntermediateField.adjoin K (r '' ↑(Finset.range k)) := by rw [prefixField]

/-- At index `0`, `prefixField K r 0` is the base field `⊥`. -/
@[simp]
theorem prefixField_zero (K : Type*) {Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (r : ℕ → Ω) : prefixField K r 0 = ⊥ := by simp [prefixField_def]

/-- Successor recurrence `prefixField K r (k + 1) = prefixField K r k ⊔ K⟮r k⟯`. -/
theorem prefixField_succ (K : Type*) {Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (r : ℕ → Ω) (k : ℕ) : prefixField K r (k + 1) = prefixField K r k ⊔ K⟮r k⟯ := by
  rw [prefixField_def, prefixField_def, Finset.range_add_one, Finset.coe_insert,
    Set.image_insert_eq, Set.insert_eq, IntermediateField.adjoin_union, sup_comm]

/-- `prefixField K r` is monotone in the truncation index. -/
theorem prefixField_mono (K : Type*) {Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (r : ℕ → Ω) : Monotone (prefixField K r) := fun _ _ h ↦ by
  rw [prefixField_def, prefixField_def]
  exact IntermediateField.adjoin_le_iff.mpr fun _ hx ↦
    IntermediateField.subset_adjoin K _
      (Set.image_mono (Finset.coe_subset.mpr (Finset.range_mono h)) hx)

/-- The supremum of `prefixField K r k` over all `k : ℕ` equals `adjoin K (Set.range r)`. -/
theorem iSup_prefixField_eq_adjoin_range (K : Type*) {Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] (r : ℕ → Ω) :
    (⨆ k : ℕ, prefixField K r k) = IntermediateField.adjoin K (Set.range r) := by
  refine le_antisymm (iSup_le fun k ↦ ?_) (IntermediateField.adjoin_le_iff.mpr ?_)
  · rw [prefixField_def]
    exact IntermediateField.adjoin_le_iff.mpr fun _ hx ↦
      IntermediateField.subset_adjoin K _ (Set.image_subset_range r _ hx)
  · rintro _ ⟨k, rfl⟩
    refine IsConcreteLE.le_iff.mp (le_iSup (prefixField K r) (k + 1)) ?_
    rw [prefixField_def]
    exact IntermediateField.subset_adjoin K _
      ⟨k, Finset.mem_coe.mpr (Finset.mem_range_succ_iff.mpr le_rfl), rfl⟩

/-- When each `r n` satisfies `r n ^ d n = p n` with `1 ≤ d n`, every `prefixField K r k` is
finite-dimensional over `K`. -/
theorem finiteDimensional_prefixField (K : Type*) {Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] {p d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n) {r : ℕ → Ω}
    (hr : ∀ n, r n ^ d n = (p n : Ω)) : ∀ k : ℕ, FiniteDimensional K ↥(prefixField K r k)
  | 0 => by rw [prefixField_zero]; infer_instance
  | k + 1 => by
      rw [prefixField_succ]
      let _ := finiteDimensional_prefixField K hd hr k
      have hint : IsIntegral K (r k) :=
        ⟨X ^ d k - C (p k : K), monic_X_pow_sub_C _ (by have := hd k; omega), by simp [hr k]⟩
      let _ : FiniteDimensional K ↥K⟮r k⟯ := IntermediateField.adjoin.finiteDimensional hint
      exact IntermediateField.finiteDimensional_sup (prefixField K r k) K⟮r k⟯

private lemma prefixField_succ_eq_self_of_eq_one {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {p d : ℕ → ℕ} {r : ℕ → Ω} (hr : ∀ n, r n ^ d n = (p n : Ω)) {k : ℕ} (hd1 : d k = 1) :
    prefixField K r (k + 1) = prefixField K r k := by
  rw [prefixField_succ, sup_eq_left, IntermediateField.adjoin_simple_le_iff]
  exact (show r k = (p k : Ω) by simpa [hd1] using hr k) ▸ (prefixField K r k).natCast_mem (p k)

private lemma notMem_ramifiedPrimes_of_pow_eq {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {m d q : ℕ} (hm_pos : 0 < m) (hd_pos : 1 ≤ d)
    (hm_lt : m < q) (hd_lt : d < q) (hq : q.Prime) (hunr : q ∉ NumberField.ramifiedPrimes F)
    {x : E} (hx_top : F⟮x⟯ = ⊤) (hx_pow : x ^ d = (m : E)) :
    q ∉ NumberField.ramifiedPrimes E := by
  have hx_int : IsIntegral ℤ x :=
    ⟨X ^ d - C (m : ℤ), monic_X_pow_sub_C _ (by omega), by simp [hx_pow]⟩
  let α : 𝓞 E := ⟨x, hx_int⟩
  have hα_alg : Algebra.adjoin F {algebraMap (𝓞 E) E α} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := F) (algebraMap (𝓞 E) E α))]
    exact congrArg IntermediateField.toSubalgebra hx_top
  have hα_pow : α ^ d = algebraMap (𝓞 F) (𝓞 E) (m : 𝓞 F) :=
    Subtype.ext (by push_cast; exact hx_pow)
  have hmem_diff : ((d * m : ℕ) : 𝓞 E) ∈ differentIdeal (𝓞 F) (𝓞 E) := by
    simpa [Nat.cast_mul] using
      TauCeti.natCast_mul_mem_differentIdeal_of_pow_eq (K := F) (L := E) hα_alg hα_pow
  have hdvd_norm : Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E)) ∣
      (d * m) ^ Module.finrank ℚ E := by
    rw [TauCeti.relDiscr_def, Ideal.absNorm_relNorm]
    have hle : Ideal.span {((d * m : ℕ) : 𝓞 E)} ≤ differentIdeal (𝓞 F) (𝓞 E) :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem_diff)
    have hnorm_eq : Ideal.absNorm (Ideal.span {((d * m : ℕ) : 𝓞 E)}) =
        (d * m) ^ Module.finrank ℚ E := by
      rw [Ideal.absNorm_span_singleton,
        show ((d * m : ℕ) : 𝓞 E) = algebraMap ℤ (𝓞 E) ((d * m : ℕ) : ℤ) by simp,
        Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, Int.natAbs_pow,
        Int.natAbs_natCast]
    exact hnorm_eq ▸ Ideal.absNorm_dvd_absNorm_of_le hle
  intro hqE
  have hq_discrE : q ∣ (NumberField.discr E).natAbs :=
    Int.natCast_dvd.mp ((NumberField.mem_ramifiedPrimes_iff_dvd_discr hq).mp hqE)
  have hq_not_discrF : ¬ q ∣ (NumberField.discr F).natAbs := fun hdF ↦
    hunr ((NumberField.mem_ramifiedPrimes_iff_dvd_discr hq).mpr (Int.natCast_dvd.mpr hdF))
  rw [NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr F E] at hq_discrE
  rcases hq.dvd_mul.mp hq_discrE with hq_pow | hq_rel
  · exact hq_not_discrF (hq.dvd_of_dvd_pow hq_pow)
  · rcases hq.dvd_mul.mp (hq.dvd_of_dvd_pow (hq_rel.trans hdvd_norm)) with hqd | hqm
    · exact Nat.not_dvd_of_pos_of_lt (by omega) hd_lt hqd
    · exact Nat.not_dvd_of_pos_of_lt hm_pos hm_lt hqm

private lemma ramificationIdx_le_finrank_nf {A B : Type*} [Field A] [NumberField A]
    [Field B] [NumberField B] [Algebra A B] (q : HeightOneSpectrum (𝓞 A))
    (Q : HeightOneSpectrum (𝓞 B)) (hQ : Q.asIdeal.LiesOver q.asIdeal) :
    Q.asIdeal.ramificationIdx (𝓞 A) ≤ Module.finrank A B := by
  classical
  let _ : Fintype (q.asIdeal.primesOver (𝓞 B)) :=
    (Algebra.QuasiFinite.finite_primesOver q.asIdeal).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank q.asIdeal (𝓞 B)
  rw [← IsFractionRing.finrank_eq (𝓞 A) A (𝓞 B) B] at hsum
  let Qp : q.asIdeal.primesOver (𝓞 B) := ⟨Q.asIdeal, Q.isPrime, hQ⟩
  calc Q.asIdeal.ramificationIdx (𝓞 A)
      ≤ Qp.1.ramificationIdx (𝓞 A) * Qp.1.inertiaDeg (𝓞 A) :=
        Nat.le_mul_of_pos_right _ (Ideal.inertiaDeg_pos Q.asIdeal (𝓞 A))
    _ ≤ ∑ r : q.asIdeal.primesOver (𝓞 B), r.1.ramificationIdx (𝓞 A) * r.1.inertiaDeg (𝓞 A) :=
        Finset.single_le_sum (f := fun r : q.asIdeal.primesOver (𝓞 B) ↦
          r.1.ramificationIdx (𝓞 A) * r.1.inertiaDeg (𝓞 A))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ Qp)
    _ = Module.finrank A B := hsum

/-- If a rational prime `p` is unramified in a number field `F` and `E = F(x)` with `x ^ d = p`
(`1 ≤ d`), then `X ^ d - p` is Eisenstein over `F`, `[E : F] = d`, and `minpoly F x = X ^ d - p`. -/
theorem finrank_of_unramified_prime_root {F E : Type*} [Field F] [NumberField F]
    [Field E] [Algebra F E] {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (hunr : p ∉ NumberField.ramifiedPrimes F) {x : E} (hx_top : F⟮x⟯ = ⊤)
    (hx_pow : x ^ d = (p : E)) : Module.finrank F E = d ∧ minpoly F x = X ^ d - C (p : F) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hunr_in : Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(p : ℤ)}) := by
    by_contra hnot; exact hunr (NumberField.mem_ramifiedPrimes_iff.mpr ⟨hp, hnot⟩)
  obtain ⟨v₀, hv₀⟩ := NumberField.nonempty_primesOverNat (F := F) p
  have hp_ne_F : (p : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hval0 : NumberField.idealVal v₀ (p : 𝓞 F) = 1 := by
    rw [NumberField.idealVal_natCast_eq_ramificationIdxNat,
      NumberField.ramificationIdxNat_of_mem hv₀]
    exact hunr_in.ramificationIdx_eq_one ((NumberField.mem_primesOverNat_iff (F := F)).mp hv₀)
  have heis : (X ^ d - C (p : 𝓞 F)).IsEisensteinAt v₀.asIdeal :=
    TauCeti.isEisensteinAt_X_pow_sub_C
      (by simpa using (NumberField.mem_pow_iff_le_idealVal v₀ hp_ne_F 1).mpr (by omega))
      (by rw [NumberField.mem_pow_iff_le_idealVal v₀ hp_ne_F 2]; omega) (by omega)
  have hmon_int : (X ^ d - C (p : 𝓞 F)).Monic := monic_X_pow_sub_C _ (by omega)
  have hirr_F : Irreducible (X ^ d - C (p : F)) := by
    simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_natCast] using
      (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := F) hmon_int).mp
        (heis.irreducible v₀.isPrime hmon_int.isPrimitive
          (by rw [natDegree_X_pow_sub_C]; omega))
  have hx_int_F : IsIntegral F x :=
    ⟨X ^ d - C (p : F), monic_X_pow_sub_C _ (by omega), by simp [hx_pow]⟩
  have hmin : minpoly F x = X ^ d - C (p : F) :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic hx_int_F) (monic_X_pow_sub_C _ (by omega))
      (Irreducible.associated_of_dvd (minpoly.irreducible hx_int_F) hirr_F
        (minpoly.dvd F x (by simp [hx_pow])))
  have htop_fin : Module.finrank F ↥F⟮x⟯ = Module.finrank F E := by
    rw [hx_top]; exact IntermediateField.topEquiv.toLinearEquiv.finrank_eq
  refine ⟨?_, hmin⟩
  rw [← htop_fin, IntermediateField.adjoin.finrank hx_int_F, hmin, natDegree_X_pow_sub_C]

private lemma pow_le_absNorm_relDiscr_of_unramified_prime_root
    {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d) (hunr : p ∉ NumberField.ramifiedPrimes F)
    {x : E} (hx_top : F⟮x⟯ = ⊤) (hx_pow : x ^ d = (p : E))
    (M : IntermediateField F E) [NumberField ↥M] :
    p ^ ((Module.finrank F ↥M - 1) * Module.finrank ℚ F) ≤
      Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 ↥M)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Algebra ↥M E := M.val.toRingHom.toAlgebra
  have : IsScalarTower F ↥M E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hdeg_FE := (finrank_of_unramified_prime_root hp hd hunr hx_top hx_pow).1
  have hunr_in : Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(p : ℤ)}) := by
    by_contra hnot; exact hunr (NumberField.mem_ramifiedPrimes_iff.mpr ⟨hp, hnot⟩)
  have hv_ram_one : ∀ v ∈ NumberField.primesOverNat F p,
      v.asIdeal.ramificationIdx ℤ = 1 ∧ NumberField.ramificationIdxNat F p v = 1 := fun v hv ↦ by
    have h1 := hunr_in.ramificationIdx_eq_one ((NumberField.mem_primesOverNat_iff (F := F)).mp hv)
    exact ⟨h1, (NumberField.ramificationIdxNat_of_mem hv).trans h1⟩
  let m := Module.finrank F ↥M
  have hm_pos : 0 < m := finrank_field_pos F ↥M
  have hx_int_Z : IsIntegral ℤ x :=
    ⟨X ^ d - C (p : ℤ), monic_X_pow_sub_C _ (by omega), by simp [hx_pow]⟩
  let α : 𝓞 E := ⟨x, hx_int_Z⟩
  have hα_pow : α ^ d = (p : 𝓞 E) := Subtype.ext hx_pow
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    have hx0 : x = 0 := congrArg (algebraMap (𝓞 E) E) h0
    rw [hx0, zero_pow (by omega)] at hx_pow
    exact hp.ne_zero (Nat.cast_eq_zero.mp hx_pow.symm)
  let I := TauCeti.relDiscr (𝓞 F) (𝓞 ↥M)
  have hv_dvd : ∀ v ∈ NumberField.primesOverNat F p, v.asIdeal ^ (m - 1) ∣ I := fun v hv ↦ by
    obtain ⟨u, hu⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 ↥M) v
    have hu_lies : u.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hu.symm⟩
    obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 ↥M) (𝓞 E) u
    have hw_u : w.asIdeal.LiesOver u.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw.symm⟩
    have hw_v : w.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans w.asIdeal u.asIdeal v.asIdeal
    have hvZ := (NumberField.mem_primesOverNat_iff (F := F)).mp hv
    have hw_mem : w ∈ NumberField.primesOverNat E p :=
      (NumberField.mem_primesOverNat_iff (F := E)).mpr
        (Ideal.LiesOver.trans w.asIdeal v.asIdeal (Ideal.span {(p : ℤ)}))
    have hα_in_w : α ∈ w.asIdeal := by
      refine w.isPrime.mem_of_pow_mem d ?_
      rw [hα_pow, ← map_natCast (algebraMap (𝓞 F) (𝓞 E))]
      have hp_ne_F : (p : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hval : NumberField.idealVal v (p : 𝓞 F) = 1 := by
        rw [NumberField.idealVal_natCast_eq_ramificationIdxNat, (hv_ram_one v hv).2]
      exact (Ideal.mem_of_liesOver w.asIdeal v.asIdeal (p : 𝓞 F)).mp
        (by simpa using (NumberField.mem_pow_iff_le_idealVal v hp_ne_F 1).mpr (by omega))
    have hval_α : 1 ≤ NumberField.idealVal w α :=
      (NumberField.mem_pow_iff_le_idealVal w hα_ne 1).mp (by simpa using hα_in_w)
    have hd_le_w : d ≤ w.asIdeal.ramificationIdx (𝓞 F) := by
      have hval_pow := NumberField.idealVal_pow w α d
      rw [hα_pow, NumberField.idealVal_natCast_eq_ramificationIdxNat,
        NumberField.ramificationIdxNat_of_mem hw_mem,
        Ideal.ramificationIdx_tower v.asIdeal w.asIdeal, (hv_ram_one v hv).1, one_mul] at hval_pow
      nlinarith
    have hu_eq : u.asIdeal.ramificationIdx (𝓞 F) = m := by
      have htower_ram := Ideal.ramificationIdx_tower (R := 𝓞 F) u.asIdeal w.asIdeal
      have hu_le := ramificationIdx_le_finrank_nf v u hu_lies
      have hw_le := ramificationIdx_le_finrank_nf u w hw_u
      have hm_mul : m * Module.finrank ↥M E = d :=
        (finrank_field_mul F ↥M E).trans hdeg_FE
      have hk_pos : 0 < Module.finrank ↥M E := finrank_field_pos ↥M E
      by_contra hne
      have hmul_lt : u.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.ramificationIdx (𝓞 ↥M) < d :=
        calc u.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.ramificationIdx (𝓞 ↥M)
            ≤ u.asIdeal.ramificationIdx (𝓞 F) * Module.finrank ↥M E := Nat.mul_le_mul_left _ hw_le
          _ < (u.asIdeal.ramificationIdx (𝓞 F) + 1) * Module.finrank ↥M E := by nlinarith
          _ ≤ m * Module.finrank ↥M E := Nat.mul_le_mul_right _ (by omega)
          _ = d := hm_mul
      omega
    have := v.isMaximal
    have hdvd_map : u.asIdeal ^ m ∣ v.asIdeal.map (algebraMap (𝓞 F) (𝓞 ↥M)) := by
      rw [← hu_eq, ← Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal u.asIdeal v.ne_bot]
      exact Ideal.dvd_iff_le.mpr Ideal.le_pow_ramificationIdx'
    have hu_diff := pow_sub_one_dvd_differentIdeal_aux (𝓞 F) F ↥M u.asIdeal v.ne_bot
      hdvd_map
    have hv_relNorm : v.asIdeal ∣ Ideal.relNorm (𝓞 F) u.asIdeal :=
      (Ideal.dvd_relNorm_iff_exists_liesOver_dvd (A := 𝓞 F) (B := 𝓞 ↥M)).mpr
        ⟨⟨u.asIdeal, u.isPrime, hu_lies⟩, dvd_rfl⟩
    change v.asIdeal ^ (m - 1) ∣ TauCeti.relDiscr (𝓞 F) (𝓞 ↥M)
    rw [TauCeti.relDiscr_def]
    exact (pow_dvd_pow_of_dvd hv_relNorm (m - 1)).trans
      ((map_pow (Ideal.relNorm (𝓞 F)) u.asIdeal (m - 1)).symm ▸
        map_dvd (Ideal.relNorm (𝓞 F)) hu_diff)
  have hI_ne : I ≠ ⊥ := TauCeti.relDiscr_ne_bot (A := 𝓞 F) (B := 𝓞 ↥M)
  have hI_ne0 : I ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hI_pos : 0 < Ideal.absNorm I :=
    Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI_ne)
  have hval_le : (m - 1) * Module.finrank ℚ F ≤ padicValNat p (Ideal.absNorm I) := by
    rw [NumberField.padicValNat_absNorm_eq_sum_inertiaDegNat p hI_ne,
      ← NumberField.sum_ramificationIdxNat_mul_inertiaDegNat (F := F) p, Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    rw [(hv_ram_one v hv).2, one_mul]
    refine Nat.mul_le_mul_right _ ?_
    have hvirr : Irreducible v.asIdeal := (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
    have hdvd_v := hv_dvd v hv
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (pow_ne_zero (m - 1) v.ne_bot) hI_ne0,
      UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hvirr, normalize_eq,
      Multiset.nsmul_singleton, ← Multiset.le_count_iff_replicate_le] at hdvd_v
    exact hdvd_v
  rw [Nat.padicValNat_def] at hval_le
  exact Nat.le_of_dvd hI_pos ((pow_dvd_pow p hval_le).trans (pow_multiplicity_dvd p _))

/-- If `d j < p j` for all `j ≥ N₀` and `p n` exceeds `|discr(prefixField K r N₀)|`, then `p n`
is unramified in `prefixField K r n`. -/
theorem prefixField_notMem_ramifiedPrimes {K Ω : Type*} [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] {p d : ℕ → ℕ} (hp_mono : StrictMono p) (hp_prime : ∀ n, (p n).Prime)
    (hd_pos : ∀ n, 1 ≤ d n) {r : ℕ → Ω} (hr : ∀ n, r n ^ d n = (p n : Ω))
    [hfin_pref : ∀ m, FiniteDimensional K ↥(prefixField K r m)]
    [hnf_pref : ∀ m, NumberField ↥(prefixField K r m)] {N₀ : ℕ} (hN₀ : ∀ j, N₀ ≤ j → d j < p j)
    {n : ℕ} (hn₀ : N₀ ≤ n) (hD₀ : (NumberField.discr ↥(prefixField K r N₀)).natAbs < p n) :
    p n ∉ NumberField.ramifiedPrimes ↥(prefixField K r n) := by
  have hstep : ∀ m : ℕ, N₀ ≤ m → m ≤ n →
      p n ∉ NumberField.ramifiedPrimes ↥(prefixField K r m) := by
    intro m; induction m with
    | zero =>
      intro hm_ge _; rcases Nat.eq_zero_of_le_zero hm_ge with rfl; intro hram
      exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (NumberField.discr_ne_zero _)) hD₀
        (Int.natCast_dvd.mp ((NumberField.mem_ramifiedPrimes_iff_dvd_discr (hp_prime n)).mp hram))
    | succ j ih =>
      intro hm_ge hm_le; rcases eq_or_lt_of_le hm_ge with h_eq | h_lt
      · subst h_eq; intro hram
        exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (NumberField.discr_ne_zero _)) hD₀
          (Int.natCast_dvd.mp ((NumberField.mem_ramifiedPrimes_iff_dvd_discr (hp_prime n)).mp hram))
      · have hFE : prefixField K r j ≤ prefixField K r (j + 1) :=
          prefixField_mono K r (Nat.le_succ j)
        let _ : NumberField ↥(IntermediateField.extendScalars hFE) := numberField_extendScalars hFE
        have hrE : r j ∈ prefixField K r (j + 1) := by
          rw [prefixField_succ]
          exact IsConcreteLE.le_iff.mp (le_sup_right : K⟮r j⟯ ≤ prefixField K r j ⊔ K⟮r j⟯)
            (IntermediateField.mem_adjoin_simple_self K (r j))
        have hx_top := adjoin_simple_extendScalars_eq_top hFE (prefixField_succ K r j) hrE
        have hx_pow : (⟨r j, hrE⟩ : ↥(IntermediateField.extendScalars hFE)) ^ d j = (p j : _) :=
          Subtype.ext (by change r j ^ d j = (p j : Ω); exact hr j)
        have hunr_E' := notMem_ramifiedPrimes_of_pow_eq (hp_prime j).pos (hd_pos j)
          (hp_mono (by omega : j < n)) ((hN₀ j (by omega)).trans (hp_mono (by omega)))
          (hp_prime n) (ih (by omega) (by omega)) hx_top hx_pow
        let eQE : ↥(IntermediateField.extendScalars hFE) ≃ₐ[ℚ] ↥(prefixField K r (j + 1)) :=
          { toFun := fun z ↦ z, invFun := fun z ↦ z, left_inv := fun _ ↦ rfl,
            right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
            commutes' := fun _ ↦ rfl }
        rwa [← AlgEquiv.ramifiedPrimes_eq eQE]
  exact hstep n hn₀ le_rfl

private lemma prime_root_exp_le {d m k₀ f : ℕ} (hm_gt1 : 1 < m) (hm_le_d : m ≤ d)
    (hk₀ : 0 < k₀) (hf : 0 < f) :
    (1 : ℝ) / (2 * (d : ℝ)) ≤
      (((m - 1) * (k₀ * f) : ℕ) : ℝ) * ((1 : ℝ) / ((f * m : ℕ) * (m : ℝ))) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf_ne : (f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne'
  have hk₀_ge1 : (1 : ℝ) ≤ k₀ := Nat.one_le_cast.mpr hk₀
  have hstep1 : (1 : ℝ) / (2 * (d : ℝ)) ≤ (1 : ℝ) / (2 * (m : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 2 hm_le_d)
  have hstep2 : (1 : ℝ) / (2 * (m : ℝ)) ≤ ((m - 1 : ℕ) : ℝ) / ((m : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hm2_R : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) :=
      by exact_mod_cast (show m ≤ 2 * (m - 1) by omega)
    nlinarith
  refine hstep1.trans (hstep2.trans ?_)
  have hrhs_eq : (((m - 1) * (k₀ * f) : ℕ) : ℝ) * ((1 : ℝ) / ((f * m : ℕ) * (m : ℝ))) =
      ((m - 1 : ℕ) : ℝ) * (k₀ : ℝ) / ((m : ℝ) ^ 2) := by
    push_cast; field_simp [hm_ne, hf_ne]
  rw [hrhs_eq]
  exact div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hk₀_ge1) (sq_nonneg _)

private lemma exp_half_log_div_le_rpow {p d m k₀ f N : ℕ} (hp : 0 < p) (hm_gt1 : 1 < m)
    (hm_le_d : m ≤ d) (hk₀ : 0 < k₀) (hf : 0 < f) (hN : p ^ ((m - 1) * (k₀ * f)) ≤ N) :
    Real.exp ((1 / 2 : ℝ) * (Real.log (p : ℝ) / (d : ℝ))) ≤
      (N : ℝ) ^ ((1 : ℝ) / (((f * m : ℕ) : ℝ) * (m : ℝ))) := by
  have hexp := prime_root_exp_le hm_gt1 hm_le_d hk₀ hf
  have hexp_eq : Real.exp ((1 / 2 : ℝ) * (Real.log (p : ℝ) / (d : ℝ))) =
      (p : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) := by
    rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hp)]; congr 1; ring
  rw [hexp_eq]
  calc (p : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ)))
      ≤ (p : ℝ) ^ ((((m - 1) * (k₀ * f) : ℕ) : ℝ) *
          ((1 : ℝ) / (((f * m : ℕ) : ℝ) * (m : ℝ)))) :=
        Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp) hexp
    _ = (((p ^ ((m - 1) * (k₀ * f)) : ℕ) : ℝ)) ^
          ((1 : ℝ) / (((f * m : ℕ) : ℝ) * (m : ℝ))) := by
        rw [Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast, Nat.cast_pow]
    _ ≤ _ := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hN) (by positivity)

private lemma rel_bounds_of_algHom {F E E' : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Field E'] [NumberField E'] [Algebra F E']
    {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d) (hunr : p ∉ NumberField.ramifiedPrimes F)
    {x : E} (hx_top : F⟮x⟯ = ⊤) (hx_pow : x ^ d = (p : E)) (f : E' →ₐ[F] E) :
    Module.finrank F E' ≤ d ∧
      p ^ ((Module.finrank F E' - 1) * Module.finrank ℚ F) ≤
        Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E')) := by
  have hdeg_FE := (finrank_of_unramified_prime_root hp hd hunr hx_top hx_pow).1
  let e : E' ≃ₐ[F] ↥f.fieldRange := AlgEquiv.ofInjectiveField f
  let _ : NumberField ↥f.fieldRange := NumberField.of_module_finite F ↥f.fieldRange
  refine ⟨hdeg_FE ▸ LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) f.injective, ?_⟩
  rw [e.toLinearEquiv.finrank_eq, absNorm_relDiscr_eq_of_algEquiv e]
  exact pow_le_absNorm_relDiscr_of_unramified_prime_root hp hd hunr hx_top hx_pow f.fieldRange

private lemma finrank_eq_mul_extendScalars {K₀ Ω : Type*} [Field K₀] [Field Ω] [Algebra K₀ Ω]
    {F M : IntermediateField K₀ Ω} (hle : F ≤ M) :
    Module.finrank K₀ ↥M =
      Module.finrank K₀ ↥F * Module.finrank ↥F ↥(IntermediateField.extendScalars hle) := by
  let _ : Algebra ↥F ↥M := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower K₀ ↥F ↥M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eMF : ↥M ≃ₗ[↥F] ↥(IntermediateField.extendScalars hle) :=
    { toFun := fun z ↦ ⟨z.1, z.2⟩, invFun := fun z ↦ ⟨z.1, z.2⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← finrank_field_mul K₀ ↥F ↥M, eMF.finrank_eq]

private lemma one_lt_finrank_extendScalars {K₀ Ω : Type*} [Field K₀] [Field Ω] [Algebra K₀ Ω]
    {F M : IntermediateField K₀ Ω} [FiniteDimensional K₀ F] [FiniteDimensional K₀ M] (hlt : F < M) :
    1 < Module.finrank ↥F ↥(IntermediateField.extendScalars hlt.le) := by
  have hmul := finrank_eq_mul_extendScalars hlt.le
  have hM_pos : 0 < Module.finrank K₀ ↥M := finrank_field_pos K₀ ↥M
  by_contra hle1
  have h1 : Module.finrank ↥F ↥(IntermediateField.extendScalars hlt.le) = 1 := by
    rcases Nat.eq_zero_or_pos
        (Module.finrank ↥F ↥(IntermediateField.extendScalars hlt.le)) with h0 | _
    · rw [h0, mul_zero] at hmul; omega
    · omega
  rw [h1, mul_one] at hmul
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (IntermediateField.inclusion hlt.le).toLinearMap) hmul.symm).mp
      (IntermediateField.inclusion_injective hlt.le)
  refine (ne_of_lt hlt) (le_antisymm hlt.le fun z hz ↦ ?_)
  obtain ⟨w, hw⟩ := hsurj ⟨z, hz⟩
  have hzw : z = (w : Ω) := congrArg Subtype.val hw.symm; rw [hzw]; exact w.2

/-- Adjoining a `d`-th root `r₀` (`2 ≤ d`) of a prime `p` unramified in `F` strictly enlarges `F`
to `E = F ⊔ K₀⟮r₀⟯`. -/
theorem prime_root_step_lt {K₀ Ω : Type*} [Field K₀] [NumberField K₀] [Field Ω] [Algebra K₀ Ω]
    {F E : IntermediateField K₀ Ω} [FiniteDimensional K₀ E]
    (hFE : F ≤ E) [NumberField ↥F] {p d : ℕ} (hp : p.Prime) (hd : 2 ≤ d)
    (hunr : p ∉ NumberField.ramifiedPrimes ↥F) {r₀ : Ω} (hE_eq : E = F ⊔ K₀⟮r₀⟯)
    (hr_pow : r₀ ^ d = (p : Ω)) : F < E := by
  let _ : NumberField ↥(IntermediateField.extendScalars hFE) := numberField_extendScalars hFE
  have hrE : r₀ ∈ E := hE_eq ▸ IsConcreteLE.le_iff.mp (le_sup_right : K₀⟮r₀⟯ ≤ F ⊔ K₀⟮r₀⟯)
    (IntermediateField.mem_adjoin_simple_self K₀ r₀)
  have hx_top := adjoin_simple_extendScalars_eq_top hFE hE_eq hrE
  have hx_pow : (⟨r₀, hrE⟩ : ↥(IntermediateField.extendScalars hFE)) ^ d = (p : _) :=
    Subtype.ext (by change r₀ ^ d = (p : Ω); exact hr_pow)
  have hdeg_FE := (finrank_of_unramified_prime_root hp (by omega) hunr hx_top hx_pow).1
  refine lt_of_le_of_ne hFE fun heq ↦ ?_
  have hbot : IntermediateField.extendScalars hFE = ⊥ := by
    ext z; simp [IntermediateField.mem_bot, ← heq]
  have h1 : Module.finrank ↥F ↥(IntermediateField.extendScalars hFE) = 1 := by
    rw [hbot, IntermediateField.finrank_bot]
  omega

private lemma prime_root_step_term_bound {K₀ Ω : Type*} [Field K₀] [NumberField K₀]
    [Field Ω] [Algebra K₀ Ω] {F M E : IntermediateField K₀ Ω} [FiniteDimensional K₀ F]
    [FiniteDimensional K₀ M] [FiniteDimensional K₀ E] (hFE : F ≤ E) (hlt : F < M) (hle : M ≤ E)
    [NumberField ↥F] {p d : ℕ} (hp : p.Prime) (hd : 2 ≤ d)
    (hunr : p ∉ NumberField.ramifiedPrimes ↥F) {r₀ : Ω} (hE_eq : E = F ⊔ K₀⟮r₀⟯)
    (hr_pow : r₀ ^ d = (p : Ω)) :
    Real.exp ((1 / 2 : ℝ) * (Real.log (p : ℝ) / (d : ℝ))) ≤ towerRelDiscrTerm hlt.le := by
  let _ : NumberField ↥(IntermediateField.extendScalars hFE) := numberField_extendScalars hFE
  let _ : NumberField ↥(IntermediateField.extendScalars hlt.le) := numberField_extendScalars hlt.le
  have hrE : r₀ ∈ E := hE_eq ▸ IsConcreteLE.le_iff.mp (le_sup_right : K₀⟮r₀⟯ ≤ F ⊔ K₀⟮r₀⟯)
    (IntermediateField.mem_adjoin_simple_self K₀ r₀)
  have hx_top := adjoin_simple_extendScalars_eq_top hFE hE_eq hrE
  have hx_pow : (⟨r₀, hrE⟩ : ↥(IntermediateField.extendScalars hFE)) ^ d = (p : _) :=
    Subtype.ext (by change r₀ ^ d = (p : Ω); exact hr_pow)
  let f : ↥(IntermediateField.extendScalars hlt.le) →ₐ[↥F]
      ↥(IntermediateField.extendScalars hFE) :=
    { toFun := fun z ↦ ⟨z.1, IsConcreteLE.le_iff.mp hle z.2⟩, map_one' := rfl,
      map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      commutes' := fun _ ↦ rfl }
  obtain ⟨hm_le_d, hnorm_ge⟩ := rel_bounds_of_algHom hp (by omega) hunr hx_top hx_pow f
  rw [← finrank_field_mul ℚ K₀ ↥F] at hnorm_ge
  rw [towerRelDiscrTerm_eq, finrank_eq_mul_extendScalars hlt.le]
  exact exp_half_log_div_le_rpow hp.pos (one_lt_finrank_extendScalars hlt) hm_le_d
    (finrank_field_pos ℚ K₀) (finrank_field_pos K₀ ↥F) hnorm_ge

private lemma prime_root_step_discr_bound {K₀ Ω : Type*} [Field K₀] [NumberField K₀]
    [Field Ω] [Algebra K₀ Ω] {F E : IntermediateField K₀ Ω} [FiniteDimensional K₀ F]
    [FiniteDimensional K₀ E] (hFE : F ≤ E) [NumberField ↥F] {p d : ℕ} (hp : p.Prime) (hd : 2 ≤ d)
    (hunr : p ∉ NumberField.ramifiedPrimes ↥F) {r₀ : Ω} (hE_eq : E = F ⊔ K₀⟮r₀⟯)
    (hr_pow : r₀ ^ d = (p : Ω)) :
    F < E ∧ Real.exp ((1 / 2 : ℝ) * (Real.log (p : ℝ) / (d : ℝ))) ≤
      sInf {x : ℝ | ∃ (M : IntermediateField K₀ Ω) (h : F < M ∧ M ≤ E),
        let _ : FiniteDimensional K₀ ↥M :=
          FiniteDimensional.of_injective (IntermediateField.inclusion h.2).toLinearMap
            (IntermediateField.inclusion_injective h.2)
        x = towerRelDiscrTerm h.1.le} := by
  have hlt_FE := prime_root_step_lt hFE hp hd hunr hE_eq hr_pow
  refine ⟨hlt_FE, le_csInf ⟨_, E, ⟨hlt_FE, le_rfl⟩, rfl⟩ ?_⟩
  rintro _ ⟨M, hM, rfl⟩
  let _ : FiniteDimensional K₀ ↥M :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hM.2).toLinearMap
      (IntermediateField.inclusion_injective hM.2)
  exact prime_root_step_term_bound hFE hM.1 hM.2 hp hd hunr hE_eq hr_pow

private lemma extendScalars_eq_sup_adjoin_simple {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {K₀ A B : IntermediateField K Ω} [IsScalarTower K ↥K₀ Ω]
    (hA : K₀ ≤ A) (hB : K₀ ≤ B) {α : Ω} (hB_eq : B = A ⊔ K⟮α⟯) :
    IntermediateField.extendScalars hB = IntermediateField.extendScalars hA ⊔ (↥K₀)⟮α⟯ := by
  have hAB : A ≤ B := hB_eq ▸ le_sup_left
  have hαB : α ∈ B := hB_eq ▸ IsConcreteLE.le_iff.mp (le_sup_right : K⟮α⟯ ≤ A ⊔ K⟮α⟯)
    (IntermediateField.mem_adjoin_simple_self K α)
  refine le_antisymm ?_ (sup_le (fun _ hz ↦ IsConcreteLE.le_iff.mp hAB hz)
    (IntermediateField.adjoin_simple_le_iff.mpr hαB))
  rw [← IntermediateField.restrictScalars_le_iff K,
    IntermediateField.extendScalars_restrictScalars, hB_eq]
  exact sup_le
    (fun _ hw ↦ IsConcreteLE.le_iff.mp (le_sup_left : IntermediateField.extendScalars hA ≤ _) hw)
    (IntermediateField.adjoin_simple_le_iff.mpr
      (IsConcreteLE.le_iff.mp (le_sup_right : (↥K₀)⟮α⟯ ≤ _)
        (IntermediateField.mem_adjoin_simple_self ↥K₀ α)))

/-- **Prime-root characterization of the Northcott property**:
for any number field $K$, strictly increasing sequence of primes $p_0 < p_1 < \dots$, positive
integers $d_0, d_1, \dots$, and roots $r_n \in \Omega$ with $r_n^{d_n} = p_n$, the extension
$K(r_0, r_1, \dots)$ has the Northcott property if and only if $\log p_n / d_n \to \infty$. -/
theorem hasPropertyN_adjoin_prime_roots_iff
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    {p d : ℕ → ℕ} (hp_mono : StrictMono p) (hp_prime : ∀ n, (p n).Prime)
    (hd_pos : ∀ n, 1 ≤ d n) {r : ℕ → Ω} (hr : ∀ n, r n ^ d n = (p n : Ω)) :
    Field.HasPropertyN ((IntermediateField.adjoin K (Set.range r)) : Set Ω) ↔
      Filter.Tendsto (fun n : ℕ ↦ Real.log (p n : ℝ) / (d n : ℝ)) Filter.atTop Filter.atTop := by
  classical
  refine ⟨fun hN ↦ Filter.tendsto_atTop.mpr fun B ↦ ?_, fun htend ↦ ?_⟩
  · have hinj := injective_of_pow_eq_strictMono_prime hp_mono hp_prime hd_pos hr
    have hfin_idx : {n : ℕ | Real.log (p n : ℝ) / (d n : ℝ) ≤ B}.Finite := by
      have him : r '' {n : ℕ | Real.log (p n : ℝ) / (d n : ℝ) ≤ B} ⊆
          {α : Ω | α ∈ (IntermediateField.adjoin K (Set.range r) : Set Ω) ∧
            NumberField.absMulHeight₁ α ≤ Real.exp B} := by
        rintro _ ⟨n, hn, rfl⟩
        refine ⟨IntermediateField.subset_adjoin K _ ⟨n, rfl⟩, ?_⟩
        rw [absMulHeight₁_of_pow_eq_prime (hp_prime n) (hd_pos n) (hr n)]
        exact Real.exp_le_exp.mpr hn
      exact ((hN.finite_le (Real.exp B)).subset him).of_finite_image hinj.injOn
    obtain ⟨N, hN_bdd⟩ := hfin_idx.bddAbove
    refine Filter.eventually_atTop.mpr ⟨N + 1, fun n _ ↦ ?_⟩
    by_contra hlt; exact absurd (hN_bdd (le_of_not_ge hlt)) (by omega)
  · obtain ⟨N₀, hN₀_log⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop 1)
    have hN₀ : ∀ j, N₀ ≤ j → d j < p j := fun j hj ↦ by
      have hd_le_log : (d j : ℝ) ≤ Real.log (p j : ℝ) := by
        simpa only [one_mul] using (le_div_iff₀ (Nat.cast_pos.mpr (hd_pos j))).mp (hN₀_log j hj)
      have hexp := Real.add_one_le_exp (Real.log (p j : ℝ))
      rw [Real.exp_log (Nat.cast_pos.mpr (hp_prime j).pos)] at hexp
      exact_mod_cast hd_le_log.trans_lt (by linarith : Real.log (p j : ℝ) < p j)
    have : ∀ m, FiniteDimensional K ↥(prefixField K r m) :=
      finiteDimensional_prefixField K hd_pos hr
    have : ∀ m, NumberField ↥(prefixField K r m) := fun m ↦ NumberField.of_module_finite K _
    let D₀ : ℕ := (NumberField.discr ↥(prefixField K r N₀)).natAbs
    let N₁ := max N₀ (D₀ + 1)
    have hN₁_unr : ∀ n, N₁ ≤ n → p n ∉ NumberField.ramifiedPrimes ↥(prefixField K r n) :=
      fun n hn ↦ prefixField_notMem_ramifiedPrimes hp_mono hp_prime hd_pos hr hN₀
        ((le_max_left _ _).trans hn) ((lt_of_lt_of_le (Nat.lt_succ_self D₀)
          ((le_max_right N₀ (D₀ + 1)).trans hn)).trans_le (hp_mono.id_le n))
    let J : Set ℕ := {n : ℕ | N₁ ≤ n ∧ 2 ≤ d n}
    have hgap : ∀ a b : ℕ, N₁ ≤ a → a ≤ b → (∀ m, a ≤ m → m < b → m ∉ J) →
        prefixField K r b = prefixField K r a := fun a b ha hab hno ↦ by
      have haux : ∀ t : ℕ, (∀ m, a ≤ m → m < a + t → m ∉ J) →
          prefixField K r (a + t) = prefixField K r a := fun t ↦ by
        induction t with
        | zero => intro _; simp
        | succ t ih =>
          intro hno'
          have hnotJ : a + t ∉ J := hno' (a + t) (Nat.le_add_right a t) (by omega)
          have hd1 : d (a + t) = 1 := by
            have := hd_pos (a + t); by_contra hne1; exact hnotJ ⟨by omega, by omega⟩
          rw [← Nat.add_assoc, prefixField_succ_eq_self_of_eq_one hr hd1,
            ih fun m hm1 hm2 ↦ hno' m hm1 (by omega)]
      simpa [Nat.add_sub_of_le hab] using haux (b - a) fun m hm1 hm2 ↦ hno m hm1 (by omega)
    by_cases hJ : J.Finite
    · obtain ⟨N₂, hN₂_bdd⟩ := hJ.bddAbove
      let N₃ := max N₁ (N₂ + 1)
      have heq_sup : IntermediateField.adjoin K (Set.range r) = prefixField K r N₃ := by
        rw [← iSup_prefixField_eq_adjoin_range]
        refine le_antisymm (iSup_le fun m ↦ ?_) (le_iSup (prefixField K r) N₃)
        rcases le_or_gt m N₃ with hm | hm
        · exact prefixField_mono K r hm
        · rw [hgap N₃ m (le_max_left _ _) hm.le fun k _ _ hkJ ↦ absurd (hN₂_bdd hkJ) (by omega)]
      rw [heq_sup]; exact hasPropertyN_coe_intermediateField (prefixField K r N₃)
    · have hJ_inf : J.Infinite := hJ
      let idx : ℕ → ℕ := Nat.nth (· ∈ J)
      have hidx_mono : StrictMono idx := Nat.nth_strictMono hJ_inf
      have hidx_mem : ∀ k, idx k ∈ J := Nat.nth_mem_of_infinite hJ_inf
      have h0_eq : prefixField K r (idx 0) = prefixField K r N₁ :=
        hgap N₁ (idx 0) le_rfl (hidx_mem 0).1 fun m _ hm_lt hmJ ↦ absurd
          (hidx_mono.lt_iff_lt.mp (lt_of_le_of_lt (Nat.nth_count hmJ).le hm_lt)) (Nat.not_lt_zero _)
      have hsucc_eq : ∀ k : ℕ, prefixField K r (idx (k + 1)) = prefixField K r (idx k + 1) :=
        fun k ↦ hgap (idx k + 1) (idx (k + 1)) (by have := (hidx_mem k).1; omega)
          (hidx_mono (Nat.lt_succ_self k)) fun m hm_ge hm_lt hmJ ↦ by
            have hcnt : idx (Nat.count (· ∈ J) m) = m := Nat.nth_count hmJ
            have := hidx_mono.lt_iff_lt.mp (show idx k < idx (Nat.count (· ∈ J) m) by omega)
            have := hidx_mono.lt_iff_lt.mp (show idx (Nat.count (· ∈ J) m) < idx (k + 1) by omega)
            omega
      let K_base := prefixField K r N₁
      have : IsScalarTower K ↥K_base Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have hle_base : ∀ k : ℕ, K_base ≤ prefixField K r (idx k) := fun k ↦
        prefixField_mono K r (hidx_mem k).1
      let T : ℕ → IntermediateField ↥K_base Ω := fun k ↦
        IntermediateField.extendScalars (hle_base k)
      have : ∀ k, NumberField ↥(T k) := fun k ↦ numberField_extendScalars (hle_base k)
      have : ∀ k, FiniteDimensional ↥K_base ↥(T k) := fun k ↦ by
        let _ : IsScalarTower ℚ ↥K_base ↥(T k) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
        exact Module.Finite.of_restrictScalars_finite ℚ ↥K_base ↥(T k)
      have hT0 : T 0 = ⊥ := by
        ext x; simp only [T, IntermediateField.mem_extendScalars, h0_eq, IntermediateField.mem_bot]
        exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
      have hT_le_succ : ∀ k, T k ≤ T (k + 1) := fun k _ hx ↦
        IsConcreteLE.le_iff.mp (prefixField_mono K r (hidx_mono (Nat.lt_succ_self k)).le) hx
      have hT_step : ∀ k, T k < T (k + 1) ∧
          Real.exp ((1 / 2 : ℝ) * (Real.log (p (idx k) : ℝ) / (d (idx k) : ℝ))) ≤
            towerStepInf T k := fun k ↦ by
        let eTk : ↥(T k) ≃ₐ[ℚ] ↥(prefixField K r (idx k)) :=
          { toFun := fun z ↦ z, invFun := fun z ↦ z, left_inv := fun _ ↦ rfl,
            right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
            commutes' := fun _ ↦ rfl }
        have hunr_Tk : p (idx k) ∉ NumberField.ramifiedPrimes ↥(T k) := by
          rw [AlgEquiv.ramifiedPrimes_eq eTk]; exact hN₁_unr (idx k) (hidx_mem k).1
        have hTk_succ : T (k + 1) = T k ⊔ (↥K_base)⟮r (idx k)⟯ :=
          extendScalars_eq_sup_adjoin_simple (hle_base k) (hle_base (k + 1))
            ((hsucc_eq k).trans (prefixField_succ K r (idx k)))
        simpa [towerStepInf_def] using prime_root_step_discr_bound (hT_le_succ k)
          (hp_prime (idx k)) (hidx_mem k).2 hunr_Tk hTk_succ (hr (idx k))
      have hT_mono : StrictMono T := strictMono_nat_of_lt_succ fun k ↦ (hT_step k).1
      have htendT : Filter.Tendsto (towerStepInf T) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono (fun k ↦ (hT_step k).2)
          (Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop
            (by norm_num : (0 : ℝ) < 1 / 2) (htend.comp hidx_mono.tendsto_atTop)))
      have hset_eq : ((⨆ k, T k : IntermediateField ↥K_base Ω) : Set Ω) =
          (IntermediateField.adjoin K (Set.range r) : Set Ω) := by
        rw [← iSup_prefixField_eq_adjoin_range]; ext x
        rw [SetLike.mem_coe, SetLike.mem_coe, mem_iSup_of_monotone hT_mono.monotone,
          mem_iSup_of_monotone (prefixField_mono K r)]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨idx k, hk⟩,
          fun ⟨m, hm⟩ ↦ ⟨m, IsConcreteLE.le_iff.mp (prefixField_mono K r (hidx_mono.id_le m)) hm⟩⟩
      rw [← hset_eq]; exact hasPropertyN_of_tendsto_towerStepInf T hT0 hT_mono htendT

end PrimeRootRefinement

end Papers.arxiv_2310_11337
