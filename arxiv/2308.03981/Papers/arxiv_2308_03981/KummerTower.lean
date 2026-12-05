/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masao Okazaki, Kaoru Sano, "Northcott
   numbers for generalized weighted Weil heights", arXiv:2308.03981,
   https://arxiv.org/abs/2308.03981, DOI: https://doi.org/10.4064/aa230919-9-7. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2308.03981/README.md.
-/

public import PaperLib.NumberTheory.Height.RelativeSilverman
public import Papers.arxiv_2308_03981.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.RamificationInertia.Basic
import TauCeti.NumberTheory.NumberField.Discriminant.OfIntegralBasis
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.PrimeIdeal

/-!
# Kummer Radical Tower and Discriminant Divisibility (`arxiv-2308.03981`)

This module formalizes the Kummer radical tower and discriminant divisibility prerequisites used in
Section 4.3 (`\label{explicit}` and `[Oka3, Lemma 3.2]`) of Masao Okazaki and Kaoru Sano,
*Northcott numbers for generalized weighted Weil heights* (`arXiv:2308.03981`, DOI
`10.4064/aa230919-9-7`).

All sequence-indexed definitions and theorems use **0-indexed** indices `i : ℕ`, so `d 0`, `p 0`,
`q 0`, `α 0` correspond to `d_1`, `p_1`, `q_1`, `α_1` in the paper.

## Main declarations

* `kummerField`, `kummerLimit`: the finite-level Kummer subfields
  `K_0 = ℚ`, `K_{i+1} = K_i(α_i) ⊆ AlgebraicClosure ℚ` and their direct union
  `L = ℚ(α_0, α_1, …)`.
* `irreducible_X_pow_sub_prime_div`, `deg_kummer_root`: Eisenstein irreducibility of
  `X ^ m - C (p / q)` over `ℚ` for distinct primes `p ≠ q` and `m ≥ 1`, giving `deg(b) = m`.
* `finrank_kummerField_eq_prod`, `finrank_kummerField_succ`, `minpoly_kummerField_succ`,
  `kummerField_real_embedding`: exact degrees `[K_i : ℚ] = ∏_{j < i} d_j`, `[K_{i+1} : K_i] = d_i`,
  minimal polynomials over `K_i`, and real embeddings `K_i →+* ℝ`.
* `dvd_discr_of_eisenstein_prime`, `prime_pow_dvd_discr_of_root_div`,
  `prime_dvd_discr_kummerField_mem`: total-ramification discriminant divisibility
  `p ^ (m - 1) ∣ |Δ_E|` and prime support of `Δ_{K_i}`.

## Source correspondence

* `main.tex` (`arXiv:2308.03981`), Section 4.3:
  * Theorem (`\label{explicit}`, lines 1032–1060): `kummerField`, `kummerLimit`.
  * Proof of Theorem 4.5 (lines 1139–1196, `[Oka3, Lemma 3.2]`):
    `finrank_kummerField_eq_prod`, `finrank_kummerField_succ`, `minpoly_kummerField_succ`,
    `dvd_discr_of_eisenstein_prime`, `prime_dvd_discr_kummerField_mem`.
-/

public section

open Filter Height IntermediateField Module NumberField Polynomial
open scoped NumberField Topology

namespace Papers.arxiv_2308_03981

/-! ### Kummer radical tower `K_i` and direct limit `L` -/

/-- The `i`-th field `K_i ⊆ AlgebraicClosure ℚ` in the Kummer tower (`0`-indexed: `K_0 = ℚ`,
`K_{i+1} = K_i(α_i)`). -/
noncomputable def kummerField (α : ℕ → AlgebraicClosure ℚ) :
    ℕ → IntermediateField ℚ (AlgebraicClosure ℚ)
  | 0 => ⊥
  | i + 1 => ((kummerField α i)⟮α i⟯).restrictScalars ℚ

theorem kummerField_def (α : ℕ → AlgebraicClosure ℚ) :
    kummerField α = fun
      | 0 => ⊥
      | i + 1 => ((kummerField α i)⟮α i⟯).restrictScalars ℚ := by
  ext i
  cases i <;> rfl

@[simp]
theorem kummerField_zero (α : ℕ → AlgebraicClosure ℚ) : kummerField α 0 = ⊥ := by
  rfl

theorem kummerField_succ (α : ℕ → AlgebraicClosure ℚ) (i : ℕ) :
    kummerField α (i + 1) = ((kummerField α i)⟮α i⟯).restrictScalars ℚ := by
  rfl

theorem restrictScalars_adjoinSimple_eq_sup
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (x : AlgebraicClosure ℚ) :
    (K⟮x⟯).restrictScalars ℚ = K ⊔ ℚ⟮x⟯ := by
  apply le_antisymm
  · intro y hy
    refine IntermediateField.adjoin_induction (F := K) (motive := fun z _ ↦ z ∈ K ⊔ ℚ⟮x⟯)
      (fun z hz ↦ by
        rcases hz with rfl
        exact (le_sup_right : ℚ⟮z⟯ ≤ K ⊔ ℚ⟮z⟯) (IntermediateField.mem_adjoin_simple_self ℚ z))
      (fun k ↦ (le_sup_left : K ≤ K ⊔ ℚ⟮x⟯) k.2)
      (fun _ _ _ _ ha hb ↦ add_mem ha hb)
      (fun _ _ ha ↦ inv_mem ha)
      (fun _ _ _ _ ha hb ↦ mul_mem ha hb) hy
  · refine sup_le (fun y hy ↦ IntermediateField.algebraMap_mem (K⟮x⟯) ⟨y, hy⟩) ?_
    rw [IntermediateField.adjoin_le_iff]
    rintro z rfl; exact IntermediateField.mem_adjoin_simple_self K z

theorem kummerField_succ_eq_sup (α : ℕ → AlgebraicClosure ℚ) (i : ℕ) :
    kummerField α (i + 1) = kummerField α i ⊔ ℚ⟮α i⟯ :=
  restrictScalars_adjoinSimple_eq_sup (kummerField α i) (α i)

theorem kummerField_le_succ (α : ℕ → AlgebraicClosure ℚ) (i : ℕ) :
    kummerField α i ≤ kummerField α (i + 1) := by
  rw [kummerField_succ_eq_sup]; exact le_sup_left

theorem kummerField_mono (α : ℕ → AlgebraicClosure ℚ) : Monotone (kummerField α) :=
  monotone_nat_of_le_succ (kummerField_le_succ α)

theorem mem_kummerField_succ_self (α : ℕ → AlgebraicClosure ℚ) (i : ℕ) :
    α i ∈ kummerField α (i + 1) :=
  IntermediateField.mem_adjoin_simple_self (kummerField α i) (α i)

theorem mem_kummerField_of_lt (α : ℕ → AlgebraicClosure ℚ) {j i : ℕ} (hji : j < i) :
    α j ∈ kummerField α i :=
  kummerField_mono α hji (mem_kummerField_succ_self α j)

theorem kummerField_eq_adjoin_range (α : ℕ → AlgebraicClosure ℚ) (i : ℕ) :
    kummerField α i = IntermediateField.adjoin ℚ (Set.range fun j : Fin i ↦ α j) := by
  induction i with
  | zero => rw [kummerField_zero, Set.range_eq_empty, IntermediateField.adjoin_empty]
  | succ i ih =>
    have hrange : (Set.range fun j : Fin (i + 1) ↦ α j) =
        (Set.range fun j : Fin i ↦ α j) ∪ {α i} := by
      ext x
      simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨j, rfl⟩; exact Fin.lastCases (.inr rfl) (fun k ↦ .inl ⟨k, rfl⟩) j
      · rintro (⟨k, rfl⟩ | rfl)
        · exact ⟨k.castSucc, rfl⟩
        · exact ⟨Fin.last i, rfl⟩
    rw [kummerField_succ_eq_sup, ih, hrange, IntermediateField.adjoin_union]

instance instFiniteDimensionalKummerField (α : ℕ → AlgebraicClosure ℚ) (i : ℕ) :
    FiniteDimensional ℚ (kummerField α i) := by
  induction i with
  | zero =>
    rw [kummerField_zero]
    exact (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ)).symm.toLinearEquiv.finiteDimensional
  | succ i ih =>
    let K := kummerField α i
    let _ : FiniteDimensional ℚ K := ih
    let F : IntermediateField K (AlgebraicClosure ℚ) := K⟮α i⟯
    let _ : FiniteDimensional K F :=
      IntermediateField.adjoin.finiteDimensional (isIntegral_qbar (α i)).tower_top
    have hfin : FiniteDimensional ℚ F := Module.Finite.trans K F
    exact hfin

instance instNumberFieldKummerField (α : ℕ → AlgebraicClosure ℚ) (i : ℕ) :
    NumberField (kummerField α i) :=
  NumberField.of_module_finite ℚ (kummerField α i)

instance instFiniteDimensionalKummerAdjoin (α : ℕ → AlgebraicClosure ℚ) (i : ℕ)
    (x : AlgebraicClosure ℚ) : FiniteDimensional ℚ ((kummerField α i)⟮x⟯) := by
  let K := kummerField α i
  let F : IntermediateField K (AlgebraicClosure ℚ) := K⟮x⟯
  let _ : FiniteDimensional K F :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_qbar x).tower_top
  exact Module.Finite.trans K F

instance instNumberFieldKummerAdjoin (α : ℕ → AlgebraicClosure ℚ) (i : ℕ)
    (x : AlgebraicClosure ℚ) : NumberField ((kummerField α i)⟮x⟯) :=
  NumberField.of_module_finite ℚ ((kummerField α i)⟮x⟯)

theorem kummerField_finiteDimensional (α : ℕ → AlgebraicClosure ℚ) (i : ℕ) :
    FiniteDimensional ℚ (kummerField α i) :=
  inferInstance

theorem kummerField_numberField (α : ℕ → AlgebraicClosure ℚ) (i : ℕ) :
    NumberField (kummerField α i) :=
  inferInstance

/-- The direct-limit Kummer field `L = ℚ(α_0, α_1, …) ⊆ AlgebraicClosure ℚ`. -/
noncomputable def kummerLimit (α : ℕ → AlgebraicClosure ℚ) :
    IntermediateField ℚ (AlgebraicClosure ℚ) :=
  IntermediateField.adjoin ℚ (Set.range α)

theorem kummerLimit_def (α : ℕ → AlgebraicClosure ℚ) :
    kummerLimit α = IntermediateField.adjoin ℚ (Set.range α) := by
  rfl

theorem kummerField_le_kummerLimit (α : ℕ → AlgebraicClosure ℚ) (i : ℕ) :
    kummerField α i ≤ kummerLimit α := by
  rw [kummerField_eq_adjoin_range, kummerLimit_def, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩; exact IntermediateField.subset_adjoin ℚ (Set.range α) ⟨j, rfl⟩

theorem mem_kummerLimit_iff_exists_mem_kummerField (α : ℕ → AlgebraicClosure ℚ)
    {x : AlgebraicClosure ℚ} :
    x ∈ kummerLimit α ↔ ∃ i : ℕ, x ∈ kummerField α i := by
  refine ⟨fun hx ↦ ?_, fun ⟨i, hx⟩ ↦ kummerField_le_kummerLimit α i hx⟩
  rw [kummerLimit_def] at hx
  obtain ⟨T, hT_sub, hxT⟩ := IntermediateField.exists_finset_of_mem_adjoin hx
  classical
  have hex : ∀ y ∈ T, ∃ n : ℕ, α n = y := fun y hy ↦ hT_sub hy
  choose idx hidx using hex
  refine ⟨T.attach.sup fun y ↦ idx y.1 y.2 + 1,
    (IntermediateField.adjoin_le_iff.mpr fun y hy ↦ ?_) hxT⟩
  rw [← hidx y hy]
  exact mem_kummerField_of_lt α (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (Finset.le_sup (f := fun z : {z // z ∈ T} ↦ idx z.1 z.2 + 1)
      (Finset.mem_attach T ⟨y, hy⟩)))

/-! ### Eisenstein irreducibility, tower degrees, and real embeddings -/

/-- For distinct primes `p ≠ q` and any `m ≥ 1`, the polynomial `X ^ m - C (p / q)` is
irreducible over `ℚ`. -/
theorem irreducible_X_pow_sub_prime_div {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hm : 1 ≤ m) :
    Irreducible (Polynomial.X ^ m - Polynomial.C ((p : ℚ) / (q : ℚ))) := by
  let fZ : ℤ[X] := Polynomial.C (q : ℤ) * Polynomial.X ^ m - Polynomial.C (p : ℤ)
  have hm0 : m ≠ 0 := by omega
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hfZ_deg : fZ.natDegree = m := by
    have h1 : (Polynomial.C (q : ℤ) * Polynomial.X ^ m).natDegree = m := by
      rw [Polynomial.natDegree_C_mul hq0, Polynomial.natDegree_X_pow]
    have h2 : (Polynomial.C (p : ℤ)).natDegree <
        (Polynomial.C (q : ℤ) * Polynomial.X ^ m).natDegree := by
      rw [Polynomial.natDegree_C, h1]; exact hm
    dsimp only [fZ]; rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2, h1]
  have hfZ_ne0 : fZ ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hfZ_deg; exact hm0 hfZ_deg.symm
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hq_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hfZ_prim : fZ.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have hr0 : r ∣ fZ.coeff 0 := (Polynomial.C_dvd_iff_dvd_coeff r fZ).mp hr 0
    have hrm : r ∣ fZ.coeff m := (Polynomial.C_dvd_iff_dvd_coeff r fZ).mp hr m
    simp only [fZ, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C, hm0, ↓reduceIte, mul_one, mul_zero, zero_sub, dvd_neg, sub_zero,
      eq_comm (a := 0)] at hr0 hrm
    have hr0_nat : r.natAbs ∣ p := Int.natAbs_dvd_natAbs.mpr hr0
    have hrm_nat : r.natAbs ∣ q := Int.natAbs_dvd_natAbs.mpr hrm
    have h1 : r.natAbs = 1 :=
      Nat.eq_one_of_dvd_coprimes ((Nat.coprime_primes hp hq).mpr hpq) hr0_nat hrm_nat
    exact Int.isUnit_iff_natAbs_eq.mpr h1
  have hfZ_irr : Irreducible fZ := by
    refine Polynomial.irreducible_of_eisenstein_criterion (P := Ideal.span {(p : ℤ)}) ?_ ?_ ?_ ?_ ?_
      hfZ_prim
    · exact (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr hp_int
    · rw [Polynomial.leadingCoeff, hfZ_deg]
      simp only [fZ, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C, hm0, ↓reduceIte, mul_one, sub_zero, Ideal.mem_span_singleton]
      intro hdvd
      have h := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Int.ofNat_dvd.mp hdvd)
      exact hpq h
    · intro n hn
      have hnm : n < m := by
        rw [Polynomial.degree_eq_natDegree hfZ_ne0, hfZ_deg] at hn
        exact WithBot.coe_lt_coe.mp hn
      rw [Ideal.mem_span_singleton]
      by_cases hn0 : n = 0
      · subst hn0
        simp [fZ, Polynomial.coeff_X_pow, Ne.symm hm0]
      · simp [fZ, Polynomial.coeff_X_pow, hn0, hnm.ne]
    · rw [Polynomial.degree_eq_natDegree hfZ_ne0, hfZ_deg]; exact WithBot.coe_lt_coe.mpr hm
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp only [fZ, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C, hm0, ↓reduceIte, mul_zero, zero_sub, dvd_neg, eq_comm (a := 0)]
      intro hdvd
      have hle : (p : ℤ) ^ 2 ≤ (p : ℤ) := Int.le_of_dvd (by exact_mod_cast hp.pos) hdvd
      have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
      nlinarith
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have heq : Polynomial.X ^ m - Polynomial.C ((p : ℚ) / (q : ℚ)) =
      fZ.map (Int.castRingHom ℚ) * Polynomial.C ((q : ℚ)⁻¹) := by
    have hmap : fZ.map (Int.castRingHom ℚ) =
        Polynomial.C (q : ℚ) * Polynomial.X ^ m - Polynomial.C (p : ℚ) := by
      simp [fZ]
    rw [hmap, sub_mul, mul_right_comm, ← Polynomial.C_mul, mul_inv_cancel₀ hqQ,
      Polynomial.C_1, one_mul, ← Polynomial.C_mul, div_eq_mul_inv]
  rw [heq]
  have hirr_map : Irreducible (fZ.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hfZ_prim).mp hfZ_irr
  have hu : IsUnit (Polynomial.C ((q : ℚ)⁻¹)) :=
    Polynomial.isUnit_C.mpr (inv_ne_zero hqQ).isUnit
  exact (associated_mul_unit_right (fZ.map (Int.castRingHom ℚ)) _ hu).irreducible hirr_map

/-- Any root `b : AlgebraicClosure ℚ` of `b ^ m = p / q` (`p ≠ q` prime, `m ≥ 1`) has algebraic
degree `deg b = m` over `ℚ`. -/
theorem deg_kummer_root {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hm : 1 ≤ m)
    {b : AlgebraicClosure ℚ}
    (hb : b ^ m = (p : AlgebraicClosure ℚ) / (q : AlgebraicClosure ℚ)) :
    deg b = m := by
  have hmin : minpoly ℚ b = Polynomial.X ^ m - Polynomial.C ((p : ℚ) / (q : ℚ)) :=
    (minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_prime_div hp hq hpq hm)
      (by simp [map_sub, map_pow, hb]) (Polynomial.monic_X_pow_sub_C _ (by omega))).symm
  rw [deg_eq_minpoly_natDegree, hmin, Polynomial.natDegree_X_pow_sub_C]

theorem pow_mem_kummerField {d p q : ℕ → ℕ} {α : ℕ → AlgebraicClosure ℚ}
    (hα : ∀ i, (α i) ^ (d i) = (p i : AlgebraicClosure ℚ) / (q i : AlgebraicClosure ℚ))
    (i : ℕ) :
    (α i) ^ (d i) ∈ kummerField α i := by
  rw [hα i]
  exact div_mem (IntermediateField.natCast_mem _ (p i)) (IntermediateField.natCast_mem _ (q i))

section KummerSequence

variable {d p q : ℕ → ℕ} {α : ℕ → AlgebraicClosure ℚ}
  (hd_prime : ∀ i, (d i).Prime) (hd_strict : StrictMono d)
  (hp_prime : ∀ i, (p i).Prime) (hq_prime : ∀ i, (q i).Prime)
  (hα : ∀ i, (α i) ^ (d i) = (p i : AlgebraicClosure ℚ) / (q i : AlgebraicClosure ℚ))

include hd_prime hd_strict hp_prime hq_prime hα

private lemma finrank_kummerField_and_succ (hpq_ne : ∀ i, p i ≠ q i) :
    ∀ i : ℕ, Module.finrank ℚ (kummerField α i) = ∏ j : Fin i, d j ∧
      Module.finrank (kummerField α i) ((kummerField α i)⟮α i⟯) = d i := by
  intro i
  induction i with
  | zero =>
    have hbot : Module.finrank ℚ (kummerField α 0) = ∏ j : Fin 0, d j := by
      rw [kummerField_zero, IntermediateField.finrank_bot, Finset.univ_eq_empty, Finset.prod_empty]
    have h1 : Module.finrank ℚ (kummerField α 1) = d 0 := by
      have hα0 : IntermediateField.adjoin ℚ ({α 0} : Set (AlgebraicClosure ℚ)) =
          kummerField α 1 := by rw [kummerField_succ_eq_sup, kummerField_zero, bot_sup_eq]
      rw [← hα0, ← deg_def]
      exact deg_kummer_root (hp_prime 0) (hq_prime 0) (hpq_ne 0) (hd_prime 0).one_le (hα 0)
    have hmul := Module.finrank_mul_finrank ℚ (kummerField α 0) ((kummerField α 0)⟮α 0⟯)
    change Module.finrank ℚ (kummerField α 0) *
      Module.finrank (kummerField α 0) ((kummerField α 0)⟮α 0⟯) =
      Module.finrank ℚ (kummerField α 1) at hmul
    rw [hbot, Finset.univ_eq_empty, Finset.prod_empty, one_mul, h1] at hmul
    exact ⟨hbot, hmul⟩
  | succ i ih =>
    obtain ⟨ih_prod, ih_succ⟩ := ih
    have hK_succ : Module.finrank ℚ (kummerField α (i + 1)) = ∏ j : Fin (i + 1), d j := by
      have hmul := Module.finrank_mul_finrank ℚ (kummerField α i) ((kummerField α i)⟮α i⟯)
      change Module.finrank ℚ (kummerField α i) *
        Module.finrank (kummerField α i) ((kummerField α i)⟮α i⟯) =
        Module.finrank ℚ (kummerField α (i + 1)) at hmul
      rw [← hmul, ih_prod, ih_succ]
      exact (Fin.prod_univ_castSucc (fun j : Fin (i + 1) ↦ d j)).symm
    let K := kummerField α (i + 1)
    let E := IntermediateField.adjoin ℚ ({α (i + 1)} : Set (AlgebraicClosure ℚ))
    have hE_fin : Module.finrank ℚ E = d (i + 1) := by
      rw [← deg_def]
      exact deg_kummer_root (hp_prime (i + 1)) (hq_prime (i + 1)) (hpq_ne (i + 1))
        (hd_prime (i + 1)).one_le (hα (i + 1))
    have hcop : Nat.Coprime (Module.finrank ℚ K) (Module.finrank ℚ E) := by
      rw [hK_succ, hE_fin, Nat.coprime_fintype_prod_left_iff]
      exact fun j ↦ (Nat.coprime_primes (hd_prime j) (hd_prime (i + 1))).mpr (hd_strict j.isLt).ne
    have hfin_sup := (IntermediateField.LinearDisjoint.of_finrank_coprime hcop).finrank_sup
    rw [(kummerField_succ_eq_sup α (i + 1)).symm] at hfin_sup
    let _ : FiniteDimensional K (K⟮α (i + 1)⟯) :=
      IntermediateField.adjoin.finiteDimensional (isIntegral_qbar (α (i + 1))).tower_top
    have hmul2 := Module.finrank_mul_finrank ℚ K (K⟮α (i + 1)⟯)
    change Module.finrank ℚ K * Module.finrank K (K⟮α (i + 1)⟯) =
      Module.finrank ℚ (kummerField α (i + 2)) at hmul2
    rw [hfin_sup] at hmul2
    exact ⟨hK_succ, Nat.eq_of_mul_eq_mul_left Module.finrank_pos
      (hmul2.trans (congrArg (Module.finrank ℚ K * ·) hE_fin))⟩

/-- Exact degree `[K_i : ℚ] = ∏_{j < i} d_j` of the `i`-th Kummer field. -/
theorem finrank_kummerField_eq_prod (hpq_ne : ∀ i, p i ≠ q i) (i : ℕ) :
    Module.finrank ℚ (kummerField α i) = ∏ j : Fin i, d j :=
  (finrank_kummerField_and_succ hd_prime hd_strict hp_prime hq_prime hα hpq_ne i).1

/-- Exact step degree `[K_{i+1} : K_i] = d_i` in the Kummer tower. -/
theorem finrank_kummerField_succ (hpq_ne : ∀ i, p i ≠ q i) (i : ℕ) :
    Module.finrank (kummerField α i) ((kummerField α i)⟮α i⟯) = d i :=
  (finrank_kummerField_and_succ hd_prime hd_strict hp_prime hq_prime hα hpq_ne i).2

/-- Minimal polynomial of `α_i` over `K_i`: `minpoly K_i α_i = X ^ d_i - C (α_i ^ d_i)`. -/
theorem minpoly_kummerField_succ (hpq_ne : ∀ i, p i ≠ q i) (i : ℕ) :
    minpoly (kummerField α i) (α i) =
      Polynomial.X ^ (d i) - Polynomial.C (⟨(α i) ^ (d i), pow_mem_kummerField hα i⟩ :
        kummerField α i) := by
  let K := kummerField α i
  let P : K[X] :=
    Polynomial.X ^ (d i) - Polynomial.C (⟨(α i) ^ (d i), pow_mem_kummerField hα i⟩ : K)
  have hint : IsIntegral K (α i) := (isIntegral_qbar (α i)).tower_top
  have hdvd : minpoly K (α i) ∣ P := minpoly.dvd K (α i) <| by
    simp only [P, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self _
  have hdeg : P.natDegree ≤ (minpoly K (α i)).natDegree := by
    rw [Polynomial.natDegree_X_pow_sub_C, ← IntermediateField.adjoin.finrank hint,
      finrank_kummerField_succ hd_prime hd_strict hp_prime hq_prime hα hpq_ne i]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    (Polynomial.monic_X_pow_sub_C _ (hd_prime i).ne_zero) hdvd hdeg).symm

/-- Every finite-level Kummer field `K_i` admits a real embedding `K_i →+* ℝ`. -/
theorem kummerField_real_embedding (hpq_ne : ∀ i, p i ≠ q i) (i : ℕ) :
    Nonempty (kummerField α i →+* ℝ) := by
  induction i with
  | zero =>
    rw [kummerField_zero]
    exact ⟨(algebraMap ℚ ℝ).comp (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ)).toRingHom⟩
  | succ i ih =>
    obtain ⟨φ⟩ := ih
    let K := kummerField α i
    let r : ℝ := ((p i : ℝ) / (q i : ℝ)) ^ (1 / (d i : ℝ))
    have hr_pow : r ^ (d i) = (p i : ℝ) / (q i : ℝ) := by
      have hp_pos : (0 : ℝ) < p i := Nat.cast_pos.mpr (hp_prime i).pos
      have hq_pos : (0 : ℝ) < q i := Nat.cast_pos.mpr (hq_prime i).pos
      have hd_ne : (d i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd_prime i).ne_zero
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hd_ne,
        Real.rpow_one]
    let cK : K := ⟨(α i) ^ (d i), pow_mem_kummerField hα i⟩
    have hφc : φ cK = (p i : ℝ) / (q i : ℝ) := by
      have hc_eq : (q i : K) * cK = (p i : K) := by
        apply Subtype.ext
        change (q i : AlgebraicClosure ℚ) * (α i) ^ (d i) = (p i : AlgebraicClosure ℚ)
        rw [hα i, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hq_prime i).ne_zero)]
      have hφ_eq := congrArg φ hc_eq
      rw [map_mul, map_natCast, map_natCast] at hφ_eq
      exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (hq_prime i).ne_zero)
        (by linarith [mul_comm (φ cK) (q i : ℝ)])
    have hroot : Polynomial.eval₂ φ r (minpoly K (α i)) = 0 := by
      rw [minpoly_kummerField_succ hd_prime hd_strict hp_prime hq_prime hα hpq_ne i,
        Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hr_pow, hφc, sub_self]
    let e := (IntermediateField.adjoinRootEquivAdjoin K (isIntegral_qbar (α i)).tower_top).symm
    exact ⟨(AdjoinRoot.lift φ r hroot).comp e.toRingHom⟩

end KummerSequence

/-! ### Discriminant divisibility (`[Oka3, Lemma 3.2]`) -/

/-- If a number field `E` of degree `m ≥ 2` contains an element `β` with `β ^ m = p * c` for a
prime `p` and an integer `c` not divisible by `p`, then `p` is totally ramified in `E` and
`p ^ (m - 1) ∣ |Δ_E|`. -/
theorem dvd_discr_of_eisenstein_prime {E : Type*} [Field E] [NumberField E]
    {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hdeg : Module.finrank ℚ E = m)
    {β : E} {c : ℤ} (hβ : β ^ m = (p : E) * (c : E)) (hpc : ¬ (p : ℤ) ∣ c) :
    p ^ (m - 1) ∣ (NumberField.discr E).natAbs := by
  have hm0 : m ≠ 0 := by omega
  have hβ_int : IsIntegral ℤ β :=
    ⟨Polynomial.X ^ m - Polynomial.C ((p : ℤ) * c),
      Polynomial.monic_X_pow_sub_C _ hm0, by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_mul,
          map_natCast, eq_intCast, hβ, sub_self]⟩
  let β₀ : 𝓞 E := ⟨β, hβ_int⟩
  have hβ₀_pow : β₀ ^ m = (p : 𝓞 E) * (c : 𝓞 E) :=
    Subtype.ext (by change β ^ m = (p : E) * (c : E); exact hβ)
  let _ : Fact p.Prime := ⟨hp⟩
  let pℤ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpℤ_ne : pℤ ≠ ⊥ := by simpa [pℤ, Ideal.span_singleton_eq_bot] using hp.ne_zero
  obtain ⟨P, hP_prime, hP_over⟩ := (inferInstance : Nonempty (pℤ.primesOver (𝓞 E)))
  let _ := hP_prime; let _ := hP_over
  let w := TauCeti.NumberField.heightOneSpectrumOfLiesOver p P
  have hw_as : w.asIdeal = P := TauCeti.NumberField.heightOneSpectrumOfLiesOver_asIdeal p P
  have : w.asIdeal.LiesOver pℤ := hw_as ▸ hP_over
  have hw_c : w.intValuation (c : 𝓞 E) = 1 := by
    refine le_antisymm (w.intValuation_le_one _) (not_lt.mp ?_)
    rw [w.intValuation_lt_one_iff_mem, hw_as]
    intro hcP
    have hc_under : c ∈ Ideal.under ℤ P := hcP
    rw [← hP_over.over, Ideal.mem_span_singleton] at hc_under
    exact hpc hc_under
  have hval_pow : (w.intValuation β₀) ^ m = WithZero.exp (-(P.ramificationIdx ℤ : ℤ)) := by
    rw [← map_pow, hβ₀_pow, map_mul,
      IsDedekindDomain.HeightOneSpectrum.intValuation_natCast_eq_exp_neg_ramificationIdx w,
      hw_c, mul_one, hw_as]
  have hβ₀_ne : β₀ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, zero_pow hm0] at hval_pow; exact WithZero.exp_ne_zero hval_pow.symm
  rw [w.intValuation_if_neg hβ₀_ne, ← WithZero.exp_nsmul, Int.nsmul_eq_mul, WithZero.exp_inj,
    mul_neg, neg_inj, ← Nat.cast_mul, Nat.cast_inj] at hval_pow
  have hk_pos : 1 ≤ (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {β₀})).factors := by
    by_contra hk0
    rw [show (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {β₀})).factors = 0 by omega,
      mul_zero] at hval_pow
    exact (Ideal.ramificationIdx_pos ℤ P).ne' hval_pow.symm
  have hm_le_e : m ≤ P.ramificationIdx ℤ :=
    (mul_one m).symm.trans_le ((Nat.mul_le_mul_left m hk_pos).trans_eq hval_pow)
  have hsum := Ideal.sum_ramification_inertia_eq_finrank pℤ (𝓞 E)
  rw [_root_.NumberField.RingOfIntegers.rank E, hdeg] at hsum
  have hle_sum : P.ramificationIdx ℤ * P.inertiaDeg ℤ ≤ m :=
    hsum ▸ Finset.single_le_sum
      (f := fun q : pℤ.primesOver (𝓞 E) ↦ q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ)
      (fun q _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨P, hP_prime, hP_over⟩ : pℤ.primesOver (𝓞 E)))
  have hf_pos : 1 ≤ P.inertiaDeg ℤ := Ideal.inertiaDeg_pos P ℤ
  have he_le_m : P.ramificationIdx ℤ ≤ m :=
    le_trans (Nat.le_mul_of_pos_right _ hf_pos) hle_sum
  have he_eq : P.ramificationIdx ℤ = m := le_antisymm he_le_m hm_le_e
  have hf_eq : P.inertiaDeg ℤ = 1 := by rw [he_eq] at hle_sum; nlinarith
  have hdvd_map : P ^ (P.ramificationIdx ℤ) ∣ pℤ.map (algebraMap ℤ (𝓞 E)) := by
    rw [Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 E) hpℤ_ne]
    exact Finset.dvd_prod_of_mem (fun Q : Ideal (𝓞 E) ↦ Q ^ Q.ramificationIdx ℤ)
      (Set.mem_toFinset.mpr ⟨hP_prime, hP_over⟩)
  have hdvd_diff : P ^ (m - 1) ∣ differentIdeal ℤ (𝓞 E) :=
    he_eq ▸ pow_sub_one_dvd_differentIdeal ℤ P (P.ramificationIdx ℤ) hpℤ_ne hdvd_map
  have hdvd_norm := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdvd_diff)
  rwa [map_pow, ← Ideal.pow_inertiaDeg p P, hf_eq, pow_one,
    NumberField.absNorm_differentIdeal E (𝓞 E)] at hdvd_norm

/-- If a degree-`m` subfield `E ⊆ AlgebraicClosure ℚ` contains a root `γ` of `γ ^ m = u / v`
for distinct primes `u ≠ v` and prime `m`, then `u ^ (m - 1) ∣ |Δ_E|`. -/
theorem prime_pow_dvd_discr_of_root_div
    {E : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField E]
    {m u v : ℕ} (hm : m.Prime) (hu : u.Prime) (hv : v.Prime) (huv : u ≠ v)
    (hE_fin : Module.finrank ℚ E = m)
    {γ : AlgebraicClosure ℚ} (hγE : γ ∈ E)
    (hγ : γ ^ m = (u : AlgebraicClosure ℚ) / (v : AlgebraicClosure ℚ)) :
    u ^ (m - 1) ∣ (NumberField.discr E).natAbs := by
  refine dvd_discr_of_eisenstein_prime hu hm.two_le hE_fin
    (β := (v : E) * ⟨γ, hγE⟩) (c := (v : ℤ) ^ (m - 1)) ?_ ?_
  · apply Subtype.ext
    change ((v : AlgebraicClosure ℚ) * γ) ^ m =
      (u : AlgebraicClosure ℚ) * (((v : ℤ) ^ (m - 1) : ℤ) : AlgebraicClosure ℚ)
    push_cast
    rw [mul_pow, hγ, ← pow_sub_one_mul hm.ne_zero (v : AlgebraicClosure ℚ), mul_assoc,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hv.ne_zero), mul_comm]
  · intro hdvd
    have h := (Nat.prime_dvd_prime_iff_eq hu hv).mp
      (Int.ofNat_dvd.mp ((Nat.prime_iff_prime_int.mp hu).dvd_of_dvd_pow hdvd))
    exact huv (by exact_mod_cast h)

private lemma prime_dvd_discr_adjoin_kummer_root {m u v : ℕ}
    (hm : m.Prime) (hu : u.Prime) (hv : v.Prime) (huv : u ≠ v)
    {γ : AlgebraicClosure ℚ} (hγ : γ ^ m = (u : AlgebraicClosure ℚ) / (v : AlgebraicClosure ℚ))
    {r : ℕ} (hr : r.Prime) :
    let E := IntermediateField.adjoin ℚ ({γ} : Set (AlgebraicClosure ℚ))
    have : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional (isIntegral_qbar γ)
    have : NumberField E := NumberField.of_module_finite ℚ E
    r ∣ (NumberField.discr E).natAbs → r = m ∨ r = u ∨ r = v := by
  intro E _ _ hrd
  have hm0 : m ≠ 0 := hm.ne_zero
  have hfinE : Module.finrank ℚ E = m := by
    rw [← deg_def]; exact deg_kummer_root hu hv huv hm.one_le hγ
  let β : E := (v : E) * IntermediateField.AdjoinSimple.gen ℚ γ
  have hβ_pow : β ^ m = (u : E) * (v : E) ^ (m - 1) := by
    apply Subtype.ext
    change ((v : AlgebraicClosure ℚ) * γ) ^ m =
      (u : AlgebraicClosure ℚ) * (v : AlgebraicClosure ℚ) ^ (m - 1)
    rw [mul_pow, hγ, ← pow_sub_one_mul hm0 (v : AlgebraicClosure ℚ), mul_assoc,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hv.ne_zero), mul_comm]
  have hE_eq : IntermediateField.adjoin ℚ ({(β : AlgebraicClosure ℚ)} : Set (AlgebraicClosure ℚ)) =
      E := by
    have hβ_val : (β : AlgebraicClosure ℚ) = algebraMap ℚ (AlgebraicClosure ℚ) (v : ℚ) * γ := by
      simp [β]
    rw [hβ_val, mul_comm,
      IntermediateField.adjoin_simple_mul_algebraMap γ (v : ℚ) (Nat.cast_ne_zero.mpr hv.ne_zero)]
  have hmin_β_E : minpoly ℚ β =
      Polynomial.X ^ m - Polynomial.C ((u : ℚ) * (v : ℚ) ^ (m - 1)) := by
    rw [IntermediateField.minpoly_eq]
    have haeval : Polynomial.aeval (β : AlgebraicClosure ℚ)
        (Polynomial.X ^ m - Polynomial.C ((u : ℚ) * (v : ℚ) ^ (m - 1))) = 0 := by
      have hsub := congrArg Subtype.val hβ_pow; push_cast at hsub; simp [hsub]
    have hdeg_le : (Polynomial.X ^ m - Polynomial.C ((u : ℚ) * (v : ℚ) ^ (m - 1))).natDegree ≤
        (minpoly ℚ (β : AlgebraicClosure ℚ)).natDegree := by
      rw [Polynomial.natDegree_X_pow_sub_C, ← deg_eq_minpoly_natDegree, deg_def, hE_eq, hfinE]
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (isIntegral_qbar (β : AlgebraicClosure ℚ)))
      (Polynomial.monic_X_pow_sub_C _ hm0)
      (minpoly.dvd ℚ (β : AlgebraicClosure ℚ) haeval) hdeg_le).symm
  have hβ_int : IsIntegral ℤ β :=
    ⟨Polynomial.X ^ m - Polynomial.C ((u : ℤ) * (v : ℤ) ^ (m - 1)),
      Polynomial.monic_X_pow_sub_C _ hm0, by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_mul, map_pow,
          map_natCast, map_natCast, hβ_pow, sub_self]⟩
  let β₀ : 𝓞 E := ⟨β, hβ_int⟩
  have hE_top : IntermediateField.adjoin ℚ ({β} : Set E) = ⊤ := by
    refine IntermediateField.map_injective E.val ?_
    rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.coe_val, hE_eq]
    ext x
    simp only [IntermediateField.mem_map, IntermediateField.mem_top, true_and]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
  let pb : PowerBasis ℚ E :=
    PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral β) hE_top
  have hpb_gen : pb.gen = β := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  have hpb_dim : pb.dim = m := by
    rw [PowerBasis.ofAdjoinSimpleEqTop_dim, hmin_β_E, Polynomial.natDegree_X_pow_sub_C]
  let b_int : Fin pb.dim → 𝓞 E := fun k ↦ β₀ ^ (k : ℕ)
  have hb_coe : ∀ k : Fin pb.dim, algebraMap (𝓞 E) E (b_int k) = pb.basis k := fun k ↦ by
    rw [pb.basis_eq_pow, hpb_gen]; rfl
  have hli : LinearIndependent ℤ b_int := by
    refine LinearIndependent.of_comp (IsScalarTower.toAlgHom ℤ (𝓞 E) E).toLinearMap ?_
    have hcomp : ((IsScalarTower.toAlgHom ℤ (𝓞 E) E).toLinearMap ∘ b_int) =
        (pb.basis : Fin pb.dim → E) := funext hb_coe
    rw [hcomp]; exact pb.basis.linearIndependent.restrict_scalars' ℤ
  have hcard : Fintype.card (Fin pb.dim) = Module.finrank ℤ (𝓞 E) := by
    rw [Fintype.card_fin, hpb_dim, _root_.NumberField.RingOfIntegers.rank E, hfinE]
  have hdiscr_idx := Submodule.discr_eq_cardQuot_sq_mul_discr
    (Submodule.span ℤ (Set.range b_int)) (Module.Basis.span hli) hcard
  have hspan_coe : (fun i : Fin pb.dim ↦
      algebraMap (𝓞 E) E ((Module.Basis.span hli i : Submodule.span ℤ (Set.range b_int)) : 𝓞 E)) =
      (pb.basis : Fin pb.dim → E) :=
    funext fun k ↦ by rw [Module.Basis.span_apply]; exact hb_coe k
  rw [hspan_coe] at hdiscr_idx
  have hderiv : (minpoly ℚ pb.gen).derivative =
      Polynomial.C (m : ℚ) * Polynomial.X ^ (m - 1) := by
    rw [hpb_gen, hmin_β_E, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_C, sub_zero, Polynomial.C_eq_natCast]
  have hnorm_pow : (Algebra.discr ℚ pb.basis) ^ m =
      ((-1 : ℚ) ^ (Module.finrank ℚ E * (Module.finrank ℚ E - 1) / 2)) ^ m *
        ((m : ℚ) ^ (m * m) * ((u : ℚ) * (v : ℚ) ^ (m - 1)) ^ (m * (m - 1))) := by
    rw [Algebra.discr_powerBasis_eq_norm ℚ pb, hderiv, hpb_gen, mul_pow]
    congr 1
    simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Algebra.norm_algebraMap]
    rw [hfinE, mul_pow, ← pow_mul, ← map_pow, ← pow_right_comm, hβ_pow,
      map_pow, map_mul, map_pow, Algebra.norm_natCast, Algebra.norm_natCast, hfinE]
    congr 1
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul,
      show m * ((m - 1) * (m - 1)) = (m - 1) * (m * (m - 1)) by ring]
  rw [hdiscr_idx] at hnorm_pow
  let L_sub := Submodule.span ℤ (Set.range b_int)
  have hZ_eq : ((L_sub.cardQuot : ℤ) ^ 2 * NumberField.discr E) ^ m =
      ((-1 : ℤ) ^ (Module.finrank ℚ E * (Module.finrank ℚ E - 1) / 2)) ^ m *
        ((m : ℤ) ^ (m * m) * ((u : ℤ) * (v : ℤ) ^ (m - 1)) ^ (m * (m - 1))) := by
    apply Int.cast_injective (α := ℚ); push_cast; exact hnorm_pow
  have hdvd_pow : (NumberField.discr E).natAbs ^ m ∣
      m ^ (m * m) * (u * v ^ (m - 1)) ^ (m * (m - 1)) := by
    have habs := congrArg Int.natAbs hZ_eq
    simp only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_one, one_pow,
      one_mul, Int.natAbs_natCast] at habs
    rw [mul_pow, mul_comm] at habs
    exact ⟨(L_sub.cardQuot ^ 2) ^ m, habs.symm⟩
  have hr_dvd : r ∣ m ^ (m * m) * (u * v ^ (m - 1)) ^ (m * (m - 1)) :=
    dvd_trans (dvd_pow_self _ hm0) (dvd_trans (pow_dvd_pow_of_dvd hrd m) hdvd_pow)
  rcases hr.dvd_mul.mp hr_dvd with h1 | h2
  · exact .inl ((Nat.prime_dvd_prime_iff_eq hr hm).mp (hr.dvd_of_dvd_pow h1))
  · rcases hr.dvd_mul.mp (hr.dvd_of_dvd_pow h2) with h2u | h2v
    · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hr hu).mp h2u))
    · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hr hv).mp (hr.dvd_of_dvd_pow h2v)))

private lemma trace_mul_eq_of_linearDisjoint {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] {A' B' : IntermediateField F L}
    (hld' : A'.LinearDisjoint B') (hsup' : A' ⊔ B' = ⊤) (a' : A') (b' : B') :
    Algebra.trace F L (algebraMap A' L a' * algebraMap B' L b') =
      Algebra.trace F A' a' * Algebra.trace F B' b' := by
  have htr1 : Algebra.trace A' L (algebraMap B' L b') = algebraMap F A' (Algebra.trace F B' b') :=
    hld'.trace_algebraMap hsup' b'
  rw [← Algebra.trace_trace (R := F) (S := A') (T := L), ← Algebra.smul_def,
    LinearMap.map_smul, htr1, smul_eq_mul, mul_comm, ← Algebra.smul_def,
    LinearMap.map_smul, smul_eq_mul, mul_comm]

private lemma discr_sup_dvd_pow_mul_pow_of_linearDisjoint
    {A B : IntermediateField ℚ (AlgebraicClosure ℚ)}
    [NumberField A] [NumberField B] [NumberField ↥(A ⊔ B)] (hld : A.LinearDisjoint B) :
    (NumberField.discr ↥(A ⊔ B)).natAbs ∣
      (NumberField.discr A).natAbs ^ Module.finrank ℚ B *
        (NumberField.discr B).natAbs ^ Module.finrank ℚ A := by
  let C : IntermediateField ℚ (AlgebraicClosure ℚ) := A ⊔ B
  let bA := NumberField.RingOfIntegers.basis A
  let bB := NumberField.RingOfIntegers.basis B
  let v : Module.Free.ChooseBasisIndex ℤ (𝓞 A) × Module.Free.ChooseBasisIndex ℤ (𝓞 B) → 𝓞 C :=
    fun p ↦
      ⟨IntermediateField.inclusion le_sup_left (bA p.1 : A) *
          IntermediateField.inclusion le_sup_right (bB p.2 : B),
        IsIntegral.mul
          (IsIntegral.map (IntermediateField.inclusion le_sup_left) (bA p.1).2)
          (IsIntegral.map (IntermediateField.inclusion le_sup_right) (bB p.2).2)⟩
  have hli : LinearIndependent ℤ v := by
    let fC : 𝓞 C →ₗ[ℤ] AlgebraicClosure ℚ :=
      (IsScalarTower.toAlgHom ℤ (𝓞 C) (AlgebraicClosure ℚ)).toLinearMap
    refine LinearIndependent.of_comp fC ?_
    have hli_mul : LinearIndependent ℚ
        (fun p : Module.Free.ChooseBasisIndex ℤ (𝓞 A) × Module.Free.ChooseBasisIndex ℤ (𝓞 B) ↦
          ((NumberField.integralBasis A p.1 : A) : AlgebraicClosure ℚ) *
            ((NumberField.integralBasis B p.2 : B) : AlgebraicClosure ℚ)) :=
      hld.linearIndependent_mul
        (NumberField.integralBasis A).linearIndependent
        (NumberField.integralBasis B).linearIndependent
    have hcomp : (fC ∘ v) = fun p ↦
        ((NumberField.integralBasis A p.1 : A) : AlgebraicClosure ℚ) *
          ((NumberField.integralBasis B p.2 : B) : AlgebraicClosure ℚ) := by
      funext p
      simp only [fC, v, NumberField.integralBasis_apply]
      rfl
    rw [hcomp]
    exact hli_mul.restrict_scalars' ℤ
  have hcard : Fintype.card
      (Module.Free.ChooseBasisIndex ℤ (𝓞 A) × Module.Free.ChooseBasisIndex ℤ (𝓞 B)) =
      Module.finrank ℤ (𝓞 C) := by
    rw [Fintype.card_prod, ← Module.finrank_eq_card_basis bA, ← Module.finrank_eq_card_basis bB,
      _root_.NumberField.RingOfIntegers.rank A, _root_.NumberField.RingOfIntegers.rank B,
      _root_.NumberField.RingOfIntegers.rank C, hld.finrank_sup]
  let L_sub := Submodule.span ℤ (Set.range v)
  have hdiscr_idx := Submodule.discr_eq_cardQuot_sq_mul_discr L_sub (Module.Basis.span hli) hcard
  have hspan_coe : (fun p ↦
      algebraMap (𝓞 C) C ((Module.Basis.span hli p : L_sub) : 𝓞 C)) =
      (fun p ↦ (v p : C)) :=
    funext fun p ↦ by rw [Module.Basis.span_apply]
  rw [hspan_coe] at hdiscr_idx
  let A' : IntermediateField ℚ C := A.restrict le_sup_left
  let B' : IntermediateField ℚ C := B.restrict le_sup_right
  let eA : A' ≃ₐ[ℚ] A := (IntermediateField.restrictAlgEquiv le_sup_left).symm
  let eB : B' ≃ₐ[ℚ] B := (IntermediateField.restrictAlgEquiv le_sup_right).symm
  have : FiniteDimensional ℚ A' := eA.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ B' := eB.symm.toLinearEquiv.finiteDimensional
  have hsup' : A' ⊔ B' = ⊤ := by
    rw [← IntermediateField.lift_inj, IntermediateField.lift_top, IntermediateField.lift_sup,
      IntermediateField.lift_restrict, IntermediateField.lift_restrict]
  have hld' : A'.LinearDisjoint B' := by
    refine IntermediateField.LinearDisjoint.of_finrank_sup ?_
    rw [hsup', IntermediateField.topEquiv.toLinearEquiv.finrank_eq, eA.toLinearEquiv.finrank_eq,
      eB.toLinearEquiv.finrank_eq]
    exact hld.finrank_sup
  have hmat : Algebra.traceMatrix ℚ (fun p ↦ (v p : C)) =
      Matrix.kroneckerMap (· * ·) (Algebra.traceMatrix ℚ (fun i ↦ (bA i : A)))
        (Algebra.traceMatrix ℚ (fun j ↦ (bB j : B))) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.kroneckerMap_apply]
    let a₁ : A' := eA.symm (bA i₁ : A)
    let a₂ : A' := eA.symm (bA i₂ : A)
    let b₁ : B' := eB.symm (bB j₁ : B)
    let b₂ : B' := eB.symm (bB j₂ : B)
    have hv_prod : (v (i₁, j₁) : C) * (v (i₂, j₂) : C) =
        algebraMap A' C (a₁ * a₂) * algebraMap B' C (b₁ * b₂) := by
      apply Subtype.ext
      simp only [map_mul]
      change ((bA i₁ : A) : AlgebraicClosure ℚ) * ((bB j₁ : B) : AlgebraicClosure ℚ) *
        (((bA i₂ : A) : AlgebraicClosure ℚ) * ((bB j₂ : B) : AlgebraicClosure ℚ)) =
        (((bA i₁ : A) : AlgebraicClosure ℚ) * ((bA i₂ : A) : AlgebraicClosure ℚ)) *
          (((bB j₁ : B) : AlgebraicClosure ℚ) * ((bB j₂ : B) : AlgebraicClosure ℚ))
      ring
    rw [hv_prod, trace_mul_eq_of_linearDisjoint hld' hsup',
      ← Algebra.trace_eq_of_algEquiv eA, ← Algebra.trace_eq_of_algEquiv eB]
    have ha_eq : eA (a₁ * a₂) = (bA i₁ : A) * (bA i₂ : A) := by
      simp only [map_mul, a₁, a₂, AlgEquiv.apply_symm_apply]
    have hb_eq : eB (b₁ * b₂) = (bB j₁ : B) * (bB j₂ : B) := by
      simp only [map_mul, b₁, b₂, AlgEquiv.apply_symm_apply]
    rw [ha_eq, hb_eq]
  have hdet : Algebra.discr ℚ (fun p ↦ (v p : C)) =
      (NumberField.discr A : ℚ) ^ Module.finrank ℚ B *
        (NumberField.discr B : ℚ) ^ Module.finrank ℚ A := by
    rw [Algebra.discr_def, hmat, Matrix.det_kronecker, ← Algebra.discr_def, ← Algebra.discr_def,
      ← Module.finrank_eq_card_basis bA, ← Module.finrank_eq_card_basis bB,
      _root_.NumberField.RingOfIntegers.rank A, _root_.NumberField.RingOfIntegers.rank B,
      NumberField.discr_eq_of_integralBasis bA, NumberField.discr_eq_of_integralBasis bB]
  rw [hdet] at hdiscr_idx
  have hZ : (L_sub.cardQuot : ℤ) ^ 2 * NumberField.discr C =
      NumberField.discr A ^ Module.finrank ℚ B * NumberField.discr B ^ Module.finrank ℚ A := by
    apply Int.cast_injective (α := ℚ); push_cast; exact hdiscr_idx.symm
  have habs := congrArg Int.natAbs hZ
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at habs
  rw [mul_comm (L_sub.cardQuot ^ 2)] at habs
  exact ⟨L_sub.cardQuot ^ 2, habs.symm⟩

section KummerTowerSequence

variable {d p q : ℕ → ℕ} {α : ℕ → AlgebraicClosure ℚ}
  (hd_prime : ∀ i, (d i).Prime) (hd_strict : StrictMono d)
  (hp_prime : ∀ i, (p i).Prime) (hq_prime : ∀ i, (q i).Prime)
  (hα : ∀ i, (α i) ^ (d i) = (p i : AlgebraicClosure ℚ) / (q i : AlgebraicClosure ℚ))

include hd_prime hd_strict hp_prime hq_prime hα

/-- Every prime dividing `|Δ_{K_i}|` belongs to `{d_j, p_j, q_j : j < i}`. -/
theorem prime_dvd_discr_kummerField_mem (hpq_ne : ∀ i, p i ≠ q i)
    (i : ℕ) {r : ℕ} (hr : r.Prime)
    (hrd : r ∣ (NumberField.discr (kummerField α i)).natAbs) :
    ∃ j < i, r = d j ∨ r = p j ∨ r = q j := by
  induction i with
  | zero =>
    have hdiscr1 : NumberField.discr (kummerField α 0) = 1 :=
      NumberField.discr_eq_one_of_finrank_eq_one
        (IntermediateField.finrank_eq_one_iff.mpr (kummerField_zero α))
    rw [hdiscr1, Int.natAbs_one, Nat.dvd_one] at hrd
    exact absurd hrd hr.ne_one
  | succ i ih =>
    let K : IntermediateField ℚ (AlgebraicClosure ℚ) := kummerField α i
    let E : IntermediateField ℚ (AlgebraicClosure ℚ) :=
      IntermediateField.adjoin ℚ ({α i} : Set (AlgebraicClosure ℚ))
    have : FiniteDimensional ℚ E :=
      IntermediateField.adjoin.finiteDimensional (isIntegral_qbar (α i))
    have : NumberField E := NumberField.of_module_finite ℚ E
    have : FiniteDimensional ℚ ↥(K ⊔ E) := IntermediateField.finiteDimensional_sup K E
    have : NumberField ↥(K ⊔ E) := NumberField.of_module_finite ℚ ↥(K ⊔ E)
    have hK_fin := finrank_kummerField_eq_prod hd_prime hd_strict hp_prime hq_prime hα hpq_ne i
    have hE_fin : Module.finrank ℚ E = d i := by
      rw [← deg_def]
      exact deg_kummer_root (hp_prime i) (hq_prime i) (hpq_ne i) (hd_prime i).one_le (hα i)
    have hcop : Nat.Coprime (Module.finrank ℚ K) (Module.finrank ℚ E) := by
      rw [hK_fin, hE_fin, Nat.coprime_fintype_prod_left_iff]
      exact fun j ↦ (Nat.coprime_primes (hd_prime j) (hd_prime i)).mpr (hd_strict j.isLt).ne
    have hdvd_sup := discr_sup_dvd_pow_mul_pow_of_linearDisjoint
      (IntermediateField.LinearDisjoint.of_finrank_coprime hcop)
    have hdiscr_eq : NumberField.discr (kummerField α (i + 1)) = NumberField.discr ↥(K ⊔ E) :=
      NumberField.discr_eq_discr_of_algEquiv (kummerField α (i + 1))
        (IntermediateField.equivOfEq (kummerField_succ_eq_sup α i))
    rw [← hdiscr_eq] at hdvd_sup
    rcases hr.dvd_mul.mp (dvd_trans hrd hdvd_sup) with hK | hE
    · obtain ⟨j, hj, hmem⟩ := ih (hr.dvd_of_dvd_pow hK)
      exact ⟨j, Nat.lt_succ_of_lt hj, hmem⟩
    · exact ⟨i, Nat.lt_succ_self i,
        prime_dvd_discr_adjoin_kummer_root (hd_prime i) (hp_prime i) (hq_prime i) (hpq_ne i)
          (hα i) hr (hr.dvd_of_dvd_pow hE)⟩

end KummerTowerSequence

end Papers.arxiv_2308_03981
