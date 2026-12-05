module

/- Source paper attribution (adapted work):
   Adapted from: Alessandro Neri and Mima Stanojkovski, "A proof of the Etzion-Silberstein
   conjecture for monotone and MDS-constructible Ferrers diagrams", arXiv:2306.16407,
   https://arxiv.org/abs/2306.16407 (J. Combin. Theory Ser. A, 2024;
   https://doi.org/10.1016/j.jcta.2024.105937). Copyright © 2024 Alessandro Neri and Mima
   Stanojkovski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.InformationTheory.Coding.FerrersDiagram

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Modular Skew Algebras, Full Flags, and Ferrers Skew-Algebra Subspaces

This module develops the modular skew-algebra framework for a prime-power-degree cyclic Galois
extension $L / F$ of characteristic $p$, where $\sigma \in \mathrm{Gal}(L / F)$ generates the
Galois group and $\bar{\sigma} = \sigma - \mathrm{id} \in \mathrm{End}_F(L)$ is nilpotent of index
$n = p^m$.

## Main declarations

* `RankMetric.aut_pow_eq_one_of_finrank_eq`: Lagrange order identity $\sigma^n = 1$ for a finite
  Galois extension of degree $n$.
* `RankMetric.sigmaBar`, `RankMetric.sigmaBar_pow_prime_pow`, `RankMetric.sigmaBar_pow_eq_zero`,
  `RankMetric.sigmaBar_pow_eq_skewPolyEval`, `RankMetric.aut_pow_toLinearMap_eq_sum_sigmaBar_pow`,
  `RankMetric.finrank_ker_sigmaBar_pow_le`: the operator $\bar{\sigma} = \sigma - \mathrm{id}$,
  Freshman's Dream $\bar{\sigma}^{p^h} = \sigma^{p^h} - \mathrm{id}$, nilpotency
  $\bar{\sigma}^{p^m} = 0$, binomial conversions with $\sigma^i$, and kernel dimension bounds.
* `RankMetric.modularFlag`, `RankMetric.modularFlag_zero`, `RankMetric.modularFlag_one`,
  `RankMetric.modularFlag_eq_top`, `RankMetric.modularFlag_mono`,
  `RankMetric.linearIndependent_sigmaBar_pow`, `RankMetric.span_sigmaBar_pow_eq_top`,
  `RankMetric.sigmaBarBasis`, `RankMetric.finrank_modularFlag`,
  `RankMetric.map_sigmaBar_pow_modularFlag`: the flag $\mathcal{F}_i = \ker(\bar{\sigma}^i)$, the
  $L$-basis $\{\bar{\sigma}^i : 0 \le i < n\}$ of $\mathrm{End}_F(L)$, exact flag dimensions, and
  shift images $\bar{\sigma}^j(\mathcal{F}_i) = \mathcal{F}_{\max\{0, i - j\}}$.
* `RankMetric.IsFlagCompatibleBasis`, `RankMetric.exists_isFlagCompatibleBasis`,
  `RankMetric.toMatrix_mem_matrixSpace_iff_map_flag`: $\mathcal{F}$-compatible $F$-bases of $L$,
  unconditional existence for $n = p^m$, and the matrix-support criterion via flag containments.
* `RankMetric.mul_mem_modularFlag_of_mem`: multiplicative absorption
  $\mathcal{F}_{p^h a} \cdot \mathcal{F}_{p^h b} \subseteq \mathcal{F}_{p^h(a + b - 1)}$.
* `RankMetric.ferrersSkewMap`, `RankMetric.ferrersSkewSpace`, `RankMetric.finrank_ferrersSkewSpace`,
  `RankMetric.skewPolyEvalLinearMap`, `RankMetric.skewDegSubspace`,
  `RankMetric.ferrersSkewDegSpace`, `RankMetric.mem_ferrersSkewDegSpace_iff`,
  `RankMetric.finrank_ferrersSkewDegSpace`, `RankMetric.finrank_ferrersSkewDegSpace_sub`,
  `RankMetric.le_rank_toMatrix_of_mem_ferrersSkewDegSpace`: the Ferrers skew-algebra subspaces
  $L[\sigma; D]$ and $L[\sigma; D]_k = L[\sigma]_k \cap L[\sigma; D]$, exact dimensions, and rank
  lower bounds.

## Source correspondence

* `main.tex`:
  `\label{eq:bound_degree}`, `\label{eq:containments}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace RankMetric

/-! ### 1. Galois Order Helper, `sigmaBar`, Freshman's Dream, and Binomial Expansions -/

private lemma sum_fin_lt_eq_sum_filter {M : Type*} [AddCommMonoid M] {n m : ℕ} (hm : m ≤ n)
    (f : Fin n → M) :
    ∑ i : Fin m, f ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m), f j :=
  Finset.sum_bij
    (fun i _ ↦ (⟨i.val, lt_of_lt_of_le i.isLt hm⟩ : Fin n))
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_fin_le_eq_sum_filter {M : Type*} [AddCommMonoid M] {k : ℕ} (i : Fin (k + 1))
    (f : Fin (k + 1) → M) :
    ∑ j : Fin (i.val + 1), f ⟨j.val, lt_of_lt_of_le j.isLt i.isLt⟩ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j.val ≤ i.val), f j := by
  have hfilt : Finset.univ.filter (fun j : Fin (k + 1) ↦ j.val < i.val + 1) =
      Finset.univ.filter (fun j : Fin (k + 1) ↦ j.val ≤ i.val) := by
    ext j; simp
  rw [← hfilt]
  exact sum_fin_lt_eq_sum_filter i.isLt f

private lemma exists_max_ne_zero {R : Type*} [Zero R] {n : ℕ} {a : Fin n → R}
    (hne : ∃ i : Fin n, a i ≠ 0) :
    ∃ k : Fin n, a k ≠ 0 ∧ ∀ i : Fin n, k < i → a i = 0 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ a i ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  refine ⟨S.max' hS, (Finset.mem_filter.mp (Finset.max'_mem S hS)).2, fun i hi ↦ ?_⟩
  by_contra hai
  exact not_lt_of_ge
    (Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩)) hi

/-- In a finite Galois extension `L / F` of degree `n`, every `F`-automorphism `σ` satisfies
`σ ^ n = 1`. -/
theorem aut_pow_eq_one_of_finrank_eq {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] (σ : L ≃ₐ[F] L) {n : ℕ}
    (hdeg : Module.finrank F L = n) : σ ^ n = 1 := by
  rw [← hdeg, ← IsGalois.card_aut_eq_finrank F L]
  exact pow_card_eq_one'

/-- The `F`-linear endomorphism `σ̄ = σ - id` of `L` associated to an `F`-algebra automorphism
`σ : L ≃ₐ[F] L`. -/
def sigmaBar (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) : Module.End F L :=
  σ.toLinearMap - LinearMap.id

/-- Unfolding characterization of `RankMetric.sigmaBar`. -/
lemma sigmaBar_def (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) : sigmaBar F σ = σ.toLinearMap - LinearMap.id := rfl

@[simp, grind =] lemma sigmaBar_apply (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (x : L) : sigmaBar F σ x = σ x - x := rfl

private lemma aut_toLinearMap_pow {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (k : ℕ) : σ.toLinearMap ^ k = (σ ^ k).toLinearMap := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext x
    rw [pow_succ, mul_apply_eq_comp, ih, pow_succ]
    rfl

private lemma charP_end_of_charP {F L : Type*} [Field F] [Field L] [Algebra F L]
    {p : ℕ} [CharP F p] : CharP (Module.End F L) p :=
  charP_of_injective_ringHom (algebraMap F (Module.End F L)).injective p

/-- Freshman's Dream for `sigmaBar`: in prime characteristic `p`,
`(sigmaBar F σ) ^ (p ^ h) = (σ ^ (p ^ h)).toLinearMap - LinearMap.id` for every `h : ℕ`. -/
theorem sigmaBar_pow_prime_pow (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    {p : ℕ} [CharP F p] (hp : p.Prime) (σ : L ≃ₐ[F] L) (h : ℕ) :
    (sigmaBar F σ) ^ (p ^ h) = (σ ^ (p ^ h)).toLinearMap - LinearMap.id := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (Module.End F L) p := charP_end_of_charP (F := F) (L := L)
  rw [sigmaBar_def]
  change (σ.toLinearMap - (1 : Module.End F L)) ^ (p ^ h) = _
  rw [sub_pow_char_pow_of_commute p h (Commute.one_right _), aut_toLinearMap_pow, one_pow]
  rfl

/-- Evaluation form of Freshman's Dream: in prime characteristic `p`,
`((sigmaBar F σ) ^ (p ^ h)) x = (σ ^ (p ^ h)) x - x`. -/
lemma sigmaBar_pow_prime_pow_apply (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    {p : ℕ} [CharP F p] (hp : p.Prime) (σ : L ≃ₐ[F] L) (h : ℕ) (x : L) :
    ((sigmaBar F σ) ^ (p ^ h)) x = (σ ^ (p ^ h)) x - x := by
  rw [sigmaBar_pow_prime_pow F hp σ h]
  rfl

/-- Nilpotency of `sigmaBar`: if `F` has prime characteristic `p` and `σ ^ (p ^ m) = 1`, then
`(sigmaBar F σ) ^ (p ^ m) = 0`. -/
theorem sigmaBar_pow_eq_zero (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    {p m : ℕ} [CharP F p] (hp : p.Prime) (σ : L ≃ₐ[F] L) (hord : σ ^ (p ^ m) = 1) :
    (sigmaBar F σ) ^ (p ^ m) = 0 := by
  rw [sigmaBar_pow_prime_pow F hp σ m, hord]
  exact sub_self LinearMap.id

private lemma neg_one_pow_end_apply {F L : Type*} [Field F] [Field L] [Algebra F L]
    (r : ℕ) (x : L) : ((-1 : Module.End F L) ^ r) x = (-1 : L) ^ r * x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']
    simp only [LinearMap.neg_apply, one_apply_eq_self]
    ring

private lemma natCast_end_apply {F L : Type*} [Field F] [Field L] [Algebra F L]
    (c : ℕ) (x : L) : ((c : Module.End F L)) x = (c : L) * x := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.cast_succ, Nat.cast_succ, LinearMap.add_apply, ih, add_mul, one_mul]
    rfl

/-- Binomial expansion of `(sigmaBar F σ) ^ k` as a skew-polynomial evaluation operator in powers
of `σ`, with leading coefficient `1` on `σ ^ k`. -/
theorem sigmaBar_pow_eq_skewPolyEval (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (k : ℕ) :
    (sigmaBar F σ) ^ k =
      skewPolyEval F σ (fun i : Fin (k + 1) ↦
        ((Nat.choose k i.val : ℤ) * (-1 : ℤ) ^ (k - i.val) : L)) := by
  have hcomm : Commute σ.toLinearMap (-1 : Module.End F L) := by
    change σ.toLinearMap * (-1 : Module.End F L) = (-1 : Module.End F L) * σ.toLinearMap
    ext x
    simp
  have hpow : (sigmaBar F σ) ^ k =
      ∑ m ∈ Finset.range (k + 1),
        σ.toLinearMap ^ m * (-1 : Module.End F L) ^ (k - m) *
          (Nat.choose k m : Module.End F L) := by
    rw [sigmaBar_def, show σ.toLinearMap - LinearMap.id = σ.toLinearMap + (-1 : Module.End F L)
      from sub_eq_add_neg _ _]
    exact hcomm.add_pow k
  ext x
  rw [hpow, LinearMap.sum_apply, skewPolyEval_apply,
    Fin.sum_univ_eq_sum_range (fun m ↦ ((Nat.choose k m : ℤ) * (-1 : ℤ) ^ (k - m) : L) *
      (σ ^ m) x)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, natCast_end_apply, neg_one_pow_end_apply,
    aut_toLinearMap_pow, AlgEquiv.toLinearMap_apply, map_mul, map_mul, map_pow, map_neg, map_one,
    map_natCast]
  push_cast
  ring

/-- Binomial expansion of `(σ ^ k).toLinearMap` as an `L`-linear combination of
`(sigmaBar F σ) ^ i` for `i ≤ k`. -/
theorem aut_pow_toLinearMap_eq_sum_sigmaBar_pow (F : Type*) {L : Type*} [Field F] [Field L]
    [Algebra F L] (σ : L ≃ₐ[F] L) (k : ℕ) :
    (σ ^ k).toLinearMap =
      ∑ i : Fin (k + 1), (Nat.choose k i.val : L) • (sigmaBar F σ) ^ i.val := by
  have hσ : σ.toLinearMap = sigmaBar F σ + (1 : Module.End F L) := by
    rw [sigmaBar_def]; exact (sub_add_cancel σ.toLinearMap LinearMap.id).symm
  have hpow : (σ ^ k).toLinearMap =
      ∑ m ∈ Finset.range (k + 1),
        (sigmaBar F σ) ^ m * (1 : Module.End F L) ^ (k - m) *
          (Nat.choose k m : Module.End F L) := by
    rw [← aut_toLinearMap_pow, hσ]
    exact (Commute.one_right (sigmaBar F σ)).add_pow k
  ext x
  rw [hpow, LinearMap.sum_apply, LinearMap.sum_apply,
    Fin.sum_univ_eq_sum_range (fun m ↦ ((Nat.choose k m : L) • (sigmaBar F σ) ^ m) x)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [one_pow, mul_one, mul_apply_eq_comp, natCast_end_apply, LinearMap.smul_apply, smul_eq_mul]
  have hcast : (Nat.choose k m : L) * x = (Nat.choose k m : F) • x := by
    rw [Algebra.smul_def, map_natCast]
  rw [hcast, map_smul, Algebra.smul_def, map_natCast]

/-- Every `L`-linear combination `∑ i : Fin (k + 1), a i • (sigmaBar F σ) ^ i.val` equals
`skewPolyEval F σ b` for some `b : Fin (k + 1) → L` with the same top coefficient `b k = a k`. -/
theorem sum_smul_sigmaBar_pow_eq_skewPolyEval (F : Type*) {L : Type*} [Field F] [Field L]
    [Algebra F L] (σ : L ≃ₐ[F] L) {k : ℕ} (a : Fin (k + 1) → L) :
    ∃ b : Fin (k + 1) → L,
      b ⟨k, Nat.lt_succ_self k⟩ = a ⟨k, Nat.lt_succ_self k⟩ ∧
        ∑ i : Fin (k + 1), a i • (sigmaBar F σ) ^ i.val = skewPolyEval F σ b := by
  let coeff : ℕ → ℕ → L := fun r j ↦ ((Nat.choose r j : ℤ) * (-1 : ℤ) ^ (r - j) : L)
  let b : Fin (k + 1) → L := fun j ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ j.val ≤ i.val), a i * coeff i.val j.val
  refine ⟨b, ?_, ?_⟩
  · have hfilt : Finset.univ.filter (fun i : Fin (k + 1) ↦ k ≤ i.val) =
        {⟨k, Nat.lt_succ_self k⟩} := by
      ext ⟨r, hr⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.mk.injEq]
      omega
    dsimp only [b]
    rw [hfilt]
    simp [coeff]
  · ext x
    rw [LinearMap.sum_apply, skewPolyEval_apply]
    have hstep : ∀ i : Fin (k + 1),
        (a i • (sigmaBar F σ) ^ i.val) x =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j.val ≤ i.val),
            a i * coeff i.val j.val * (σ ^ j.val) x := by
      intro i
      rw [LinearMap.smul_apply, smul_eq_mul, sigmaBar_pow_eq_skewPolyEval, skewPolyEval_apply,
        Finset.mul_sum, ← sum_fin_le_eq_sum_filter i]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [coeff, mul_assoc]
    calc ∑ i : Fin (k + 1), (a i • (sigmaBar F σ) ^ i.val) x
        = ∑ i : Fin (k + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j.val ≤ i.val),
            a i * coeff i.val j.val * (σ ^ j.val) x :=
          Finset.sum_congr rfl fun i _ ↦ hstep i
      _ = ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
            if j.val ≤ i.val then a i * coeff i.val j.val * (σ ^ j.val) x else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _
      _ = ∑ j : Fin (k + 1), ∑ i : Fin (k + 1),
            if j.val ≤ i.val then a i * coeff i.val j.val * (σ ^ j.val) x else 0 :=
          Finset.sum_comm
      _ = ∑ j : Fin (k + 1), b j * (σ ^ j.val) x :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_filter, Finset.sum_mul]

/-- Every skew-polynomial evaluation operator `skewPolyEval F σ a` of degree at most `k` can be
written as an `L`-linear combination `∑ i : Fin (k + 1), c i • (sigmaBar F σ) ^ i.val`. -/
theorem skewPolyEval_eq_sum_smul_sigmaBar_pow (F : Type*) {L : Type*} [Field F] [Field L]
    [Algebra F L] (σ : L ≃ₐ[F] L) {k : ℕ} (a : Fin (k + 1) → L) :
    ∃ c : Fin (k + 1) → L,
      skewPolyEval F σ a = ∑ i : Fin (k + 1), c i • (sigmaBar F σ) ^ i.val := by
  let c : Fin (k + 1) → L := fun i ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i.val ≤ j.val),
      a j * (Nat.choose j.val i.val : L)
  refine ⟨c, ?_⟩
  ext x
  rw [skewPolyEval_apply, LinearMap.sum_apply]
  have hstep : ∀ j : Fin (k + 1),
      a j * (σ ^ j.val) x =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ i.val ≤ j.val),
          a j * (Nat.choose j.val i.val : L) * ((sigmaBar F σ) ^ i.val) x := by
    intro j
    have hpow := LinearMap.congr_fun (aut_pow_toLinearMap_eq_sum_sigmaBar_pow F σ j.val) x
    rw [AlgEquiv.toLinearMap_apply, LinearMap.sum_apply] at hpow
    rw [hpow, Finset.mul_sum, ← sum_fin_le_eq_sum_filter j]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_assoc]
  calc ∑ j : Fin (k + 1), a j * (σ ^ j.val) x
      = ∑ j : Fin (k + 1), ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ i.val ≤ j.val),
          a j * (Nat.choose j.val i.val : L) * ((sigmaBar F σ) ^ i.val) x :=
        Finset.sum_congr rfl fun j _ ↦ hstep j
    _ = ∑ j : Fin (k + 1), ∑ i : Fin (k + 1),
          if i.val ≤ j.val then
            a j * (Nat.choose j.val i.val : L) * ((sigmaBar F σ) ^ i.val) x
          else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _
    _ = ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
          if i.val ≤ j.val then
            a j * (Nat.choose j.val i.val : L) * ((sigmaBar F σ) ^ i.val) x
          else 0 :=
        Finset.sum_comm
    _ = ∑ i : Fin (k + 1), (c i • (sigmaBar F σ) ^ i.val) x :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_filter, LinearMap.smul_apply, smul_eq_mul, Finset.sum_mul]

/-- Kernel dimension bound for powers of `sigmaBar`: if `σ` fixes only `F`, then
`Module.finrank F (LinearMap.ker ((sigmaBar F σ) ^ k)) ≤ k`. -/
theorem finrank_ker_sigmaBar_pow_le {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] (σ : L ≃ₐ[F] L)
    (hfix : ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L)) (k : ℕ) :
    Module.finrank F (LinearMap.ker ((sigmaBar F σ) ^ k)) ≤ k := by
  rw [sigmaBar_pow_eq_skewPolyEval]
  refine finrank_ker_skewPolyEval_le_of_last_ne_zero σ hfix _ ?_
  simp

/-- Kernel dimension bound for nonzero `L`-linear combinations of powers of `sigmaBar` up to
degree `k`. -/
theorem finrank_ker_sum_smul_sigmaBar_pow_le {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] (σ : L ≃ₐ[F] L)
    (hfix : ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L))
    {k : ℕ} (a : Fin (k + 1) → L)
    (hne : ∑ i : Fin (k + 1), a i • (sigmaBar F σ) ^ i.val ≠ 0) :
    Module.finrank F (LinearMap.ker (∑ i : Fin (k + 1), a i • (sigmaBar F σ) ^ i.val)) ≤ k := by
  obtain ⟨b, -, hb⟩ := sum_smul_sigmaBar_pow_eq_skewPolyEval F σ a
  rw [hb] at hne ⊢
  exact finrank_ker_skewPolyEval_le σ hfix b hne

/-! ### 2. The Modular Flag `F_i = ker(σ̄^i)` and Properties of `σ̄` -/

/-- The `i`-th subspace `F_i = ker((sigmaBar F σ) ^ i)` of the modular flag in `L` over `F`. -/
def modularFlag (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (i : ℕ) : Submodule F L :=
  LinearMap.ker ((sigmaBar F σ) ^ i)

/-- Unfolding characterization of `RankMetric.modularFlag`. -/
lemma modularFlag_def (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (i : ℕ) :
    modularFlag F σ i = LinearMap.ker ((sigmaBar F σ) ^ i) := rfl

@[simp, grind =] lemma mem_modularFlag_iff (F : Type*) {L : Type*} [Field F] [Field L]
    [Algebra F L] (σ : L ≃ₐ[F] L) (i : ℕ) (x : L) :
    x ∈ modularFlag F σ i ↔ ((sigmaBar F σ) ^ i) x = 0 := Iff.rfl

@[simp] lemma modularFlag_zero (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) : modularFlag F σ 0 = ⊥ := by
  ext x; simp

/-- Membership in `modularFlag F σ 1` coincides with membership in `Set.range (algebraMap F L)`
whenever `σ` fixes only `F`. -/
theorem mem_modularFlag_one_iff {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (hfix : ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L)) (x : L) :
    x ∈ modularFlag F σ 1 ↔ x ∈ Set.range (algebraMap F L) := by
  rw [mem_modularFlag_iff, pow_one, sigmaBar_apply, sub_eq_zero]
  exact ⟨hfix x, fun ⟨c, hc⟩ ↦ hc ▸ σ.commutes c⟩

/-- When `σ` fixes only `F`, `modularFlag F σ 1` equals the image of `F` in `L`. -/
theorem modularFlag_one {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (hfix : ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L)) :
    modularFlag F σ 1 = LinearMap.range (Algebra.linearMap F L) := by
  ext x
  exact mem_modularFlag_one_iff σ hfix x

/-- For `i ≥ p ^ m`, `modularFlag F σ i = ⊤` whenever `F` has prime characteristic `p` and
`σ ^ (p ^ m) = 1`. -/
theorem modularFlag_eq_top (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    {p m i : ℕ} [CharP F p] (hp : p.Prime) (σ : L ≃ₐ[F] L)
    (hord : σ ^ (p ^ m) = 1) (hi : p ^ m ≤ i) :
    modularFlag F σ i = ⊤ := by
  ext x
  simp only [mem_modularFlag_iff, Submodule.mem_top, iff_true]
  rw [← Nat.sub_add_cancel hi, pow_add, mul_apply_eq_comp,
    sigmaBar_pow_eq_zero F hp σ hord, LinearMap.zero_apply, map_zero]

/-- The flag `i ↦ modularFlag F σ i` is monotonically nondecreasing. -/
theorem modularFlag_mono (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) : Monotone (modularFlag F σ) := by
  intro i j hij x hx
  rw [mem_modularFlag_iff] at hx ⊢
  rw [← Nat.sub_add_cancel hij, pow_add, mul_apply_eq_comp, hx, map_zero]

/-- If `L / F` has degree `n` and `σ` fixes only `F`, then the powers `(sigmaBar F σ) ^ i` for
`i : Fin n` are linearly independent over `L` in `Module.End F L`. -/
theorem linearIndependent_sigmaBar_pow {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] (σ : L ≃ₐ[F] L)
    (hfix : ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L))
    {n : ℕ} (hdeg : Module.finrank F L = n) :
    LinearIndependent L (fun i : Fin n ↦ (sigmaBar F σ) ^ i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  by_contra hne
  push Not at hne
  obtain ⟨k, hk_ne, hk_max⟩ := exists_max_ne_zero hne
  let a' : Fin (k.val + 1) → L := fun i ↦ a ⟨i.val, lt_of_lt_of_le i.isLt k.isLt⟩
  have hsum : ∑ i : Fin (k.val + 1), a' i • (sigmaBar F σ) ^ i.val = 0 := by
    rw [← ha]
    have hsplit : ∑ i : Fin n, a i • (sigmaBar F σ) ^ i.val =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k.val + 1),
          a i • (sigmaBar F σ) ^ i.val := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      have hgt : k < i := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        exact Fin.lt_def.mpr (by omega)
      simp [hk_max i hgt]
    rw [hsplit]
    exact sum_fin_lt_eq_sum_filter k.isLt (fun i : Fin n ↦ a i • (sigmaBar F σ) ^ i.val)
  obtain ⟨b, hb_top, hb_eq⟩ := sum_smul_sigmaBar_pow_eq_skewPolyEval F σ a'
  have hb_ne : b ⟨k.val, Nat.lt_succ_self k.val⟩ ≠ 0 := by
    rw [hb_top]
    simpa [a'] using hk_ne
  have hker_le : Module.finrank F (LinearMap.ker (skewPolyEval F σ b)) ≤ k.val :=
    finrank_ker_skewPolyEval_le_of_last_ne_zero σ hfix b hb_ne
  have hker_top : LinearMap.ker (skewPolyEval F σ b) = ⊤ := by
    rw [← hb_eq, hsum, LinearMap.ker_zero]
  rw [hker_top, finrank_top, hdeg] at hker_le
  omega

/-- The `L`-basis `{ (sigmaBar F σ) ^ i | i : Fin n }` of `Module.End F L`. -/
noncomputable def sigmaBarBasis (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] (σ : L ≃ₐ[F] L)
    (hfix : ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L))
    {n : ℕ} (hdeg : Module.finrank F L = n) :
    Module.Basis (Fin n) L (Module.End F L) :=
  have : FiniteDimensional L (Module.End F L) :=
    Module.Finite.of_restrictScalars_finite F L (Module.End F L)
  basisOfLinearIndependentOfCardEqFinrank'
    (fun i : Fin n ↦ (sigmaBar F σ) ^ i.val)
    (linearIndependent_sigmaBar_pow σ hfix hdeg)
    (by rw [Fintype.card_fin, Module.finrank_linearMap_self F L L, hdeg])

@[simp, grind =] lemma sigmaBarBasis_apply (F : Type*) {L : Type*} [Field F] [Field L]
    [Algebra F L] [FiniteDimensional F L] (σ : L ≃ₐ[F] L)
    (hfix : ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L))
    {n : ℕ} (hdeg : Module.finrank F L = n) (i : Fin n) :
    sigmaBarBasis F σ hfix hdeg i = (sigmaBar F σ) ^ i.val := by
  simp [sigmaBarBasis]

/-- The powers `(sigmaBar F σ) ^ i` for `i : Fin n` span `Module.End F L` over `L`. -/
theorem span_sigmaBar_pow_eq_top {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] (σ : L ≃ₐ[F] L)
    (hfix : ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L))
    {n : ℕ} (hdeg : Module.finrank F L = n) :
    Submodule.span L (Set.range fun i : Fin n ↦ (sigmaBar F σ) ^ i.val) = ⊤ := by
  have h := (sigmaBarBasis F σ hfix hdeg).span_eq
  have hrange : Set.range (sigmaBarBasis F σ hfix hdeg) =
      Set.range (fun i : Fin n ↦ (sigmaBar F σ) ^ i.val) := by
    ext f; simp [sigmaBarBasis_apply]
  rwa [hrange] at h

/-- Exact flag dimensions: for `i ≤ p ^ m`, `Module.finrank F (modularFlag F σ i) = i`. -/
theorem finrank_modularFlag {F L : Type*} [Field F] [Field L] [Algebra F L]
    {p m i : ℕ} [CharP F p] (hp : p.Prime) [FiniteDimensional F L]
    (σ : L ≃ₐ[F] L) (hdeg : Module.finrank F L = p ^ m)
    (hfix : ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L))
    (hord : σ ^ (p ^ m) = 1) (hi : i ≤ p ^ m) :
    Module.finrank F (modularFlag F σ i) = i := by
  have h1 : Module.finrank F (modularFlag F σ i) ≤ i :=
    finrank_ker_sigmaBar_pow_le σ hfix i
  have h2 : Module.finrank F (modularFlag F σ (p ^ m - i)) ≤ p ^ m - i :=
    finrank_ker_sigmaBar_pow_le σ hfix (p ^ m - i)
  have hrange : LinearMap.range ((sigmaBar F σ) ^ i) ≤ modularFlag F σ (p ^ m - i) := by
    rintro _ ⟨x, rfl⟩
    rw [mem_modularFlag_iff, ← mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel hi,
      sigmaBar_pow_eq_zero F hp σ hord, LinearMap.zero_apply]
  have h3 : Module.finrank F (LinearMap.range ((sigmaBar F σ) ^ i)) ≤ p ^ m - i :=
    (Submodule.finrank_mono hrange).trans h2
  have hrn : Module.finrank F (LinearMap.range ((sigmaBar F σ) ^ i)) +
      Module.finrank F (modularFlag F σ i) = p ^ m := by
    rw [modularFlag_def, LinearMap.finrank_range_add_finrank_ker, hdeg]
  omega

/-- Unconditional upper inclusion for the image of `modularFlag F σ i` under
`(sigmaBar F σ) ^ j`. -/
lemma map_sigmaBar_pow_modularFlag_le (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (i j : ℕ) :
    Submodule.map ((sigmaBar F σ) ^ j) (modularFlag F σ i) ≤ modularFlag F σ (i - j) := by
  rintro _ ⟨x, hx, rfl⟩
  have hx0 : ((sigmaBar F σ) ^ i) x = 0 := (mem_modularFlag_iff F σ i x).mp hx
  rw [mem_modularFlag_iff]
  by_cases hji : j ≤ i
  · rw [← mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel hji, hx0]
  · have hsub : i - j = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hji)
    rw [hsub, pow_zero, one_apply_eq_self, ← Nat.sub_add_cancel (le_of_not_ge hji),
      pow_add, mul_apply_eq_comp, hx0, map_zero]

/-- Exact shift formula for the modular flag: for `i ≤ p ^ m` and any `j : ℕ`,
`Submodule.map ((sigmaBar F σ) ^ j) (modularFlag F σ i) = modularFlag F σ (i - j)`. -/
theorem map_sigmaBar_pow_modularFlag {F L : Type*} [Field F] [Field L] [Algebra F L]
    {p m i : ℕ} [CharP F p] (hp : p.Prime) [FiniteDimensional F L]
    (σ : L ≃ₐ[F] L) (hdeg : Module.finrank F L = p ^ m)
    (hfix : ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L))
    (hord : σ ^ (p ^ m) = 1) (hi : i ≤ p ^ m) (j : ℕ) :
    Submodule.map ((sigmaBar F σ) ^ j) (modularFlag F σ i) = modularFlag F σ (i - j) := by
  have hle := map_sigmaBar_pow_modularFlag_le F σ i j
  by_cases hji : j ≤ i
  · let g : modularFlag F σ i →ₗ[F] L :=
      ((sigmaBar F σ) ^ j).comp (modularFlag F σ i).subtype
    have hrange : LinearMap.range g = Submodule.map ((sigmaBar F σ) ^ j) (modularFlag F σ i) := by
      ext y; simp [g, Submodule.mem_map]
    have hker : Module.finrank F (LinearMap.ker g) = j := by
      let e : modularFlag F σ j ≃ₗ[F] LinearMap.ker g :=
        { toFun := fun x ↦
            ⟨⟨x.1, modularFlag_mono F σ hji x.2⟩,
              LinearMap.mem_ker.mpr ((mem_modularFlag_iff F σ j x.1).mp x.2)⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun x ↦ ⟨x.1.1, LinearMap.mem_ker.mp x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← e.finrank_eq]
      exact finrank_modularFlag hp σ hdeg hfix hord (hji.trans hi)
    have hrn := LinearMap.finrank_range_add_finrank_ker g
    rw [hrange, hker, finrank_modularFlag hp σ hdeg hfix hord hi] at hrn
    have hdim_eq : Module.finrank F (Submodule.map ((sigmaBar F σ) ^ j) (modularFlag F σ i)) =
        Module.finrank F (modularFlag F σ (i - j)) := by
      rw [finrank_modularFlag hp σ hdeg hfix hord (Nat.sub_le i j |>.trans hi)]
      omega
    exact Submodule.eq_of_le_of_finrank_eq hle hdim_eq
  · have hsub : i - j = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hji)
    rw [hsub, modularFlag_zero] at hle ⊢
    exact le_antisymm hle bot_le

/-! ### 3. Flag-Compatible Bases and Matrix-Support Criterion -/

/-- An `F`-basis `B : Module.Basis (Fin n) F L` is *`F`-compatible* (with respect to the modular
flag of `σ`) if for every `k ≤ n`, the span of the first `k` basis vectors equals
`modularFlag F σ k`. -/
def IsFlagCompatibleBasis (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) {n : ℕ} (B : Module.Basis (Fin n) F L) : Prop :=
  ∀ k : ℕ, k ≤ n → Submodule.span F (B '' {j : Fin n | j.val < k}) = modularFlag F σ k

/-- Unfolding characterization of `RankMetric.IsFlagCompatibleBasis`. -/
lemma isFlagCompatibleBasis_def (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) {n : ℕ} (B : Module.Basis (Fin n) F L) :
    IsFlagCompatibleBasis F σ B =
      (∀ k : ℕ, k ≤ n → Submodule.span F (B '' {j : Fin n | j.val < k}) = modularFlag F σ k) :=
  rfl

@[simp, grind =] lemma isFlagCompatibleBasis_iff (F : Type*) {L : Type*} [Field F] [Field L]
    [Algebra F L] (σ : L ≃ₐ[F] L) {n : ℕ} (B : Module.Basis (Fin n) F L) :
    IsFlagCompatibleBasis F σ B ↔
      ∀ k : ℕ, k ≤ n → Submodule.span F (B '' {j : Fin n | j.val < k}) = modularFlag F σ k :=
  Iff.rfl

/-- Equivalent `Fin n`-indexed characterization of `IsFlagCompatibleBasis`: for every `i : Fin n`,
`Submodule.span F (B '' {j : Fin n | j ≤ i}) = modularFlag F σ (i.val + 1)`. -/
theorem isFlagCompatibleBasis_iff_fin (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) {n : ℕ} (B : Module.Basis (Fin n) F L) :
    IsFlagCompatibleBasis F σ B ↔
      ∀ i : Fin n, Submodule.span F (B '' {j : Fin n | j ≤ i}) = modularFlag F σ (i.val + 1) := by
  constructor
  · intro hB i
    have hset : {j : Fin n | j ≤ i} = {j : Fin n | j.val < i.val + 1} := by
      ext j
      exact Nat.lt_succ_iff.symm
    rw [hset]
    exact hB (i.val + 1) i.isLt
  · intro hB k hk
    cases k with
    | zero =>
      have hemp : {j : Fin n | j.val < 0} = ∅ := by ext j; simp
      rw [hemp, Set.image_empty, Submodule.span_empty, modularFlag_zero]
    | succ r =>
      let i : Fin n := ⟨r, hk⟩
      have hset : {j : Fin n | j.val < r + 1} = {j : Fin n | j ≤ i} := by
        ext j
        exact Nat.lt_succ_iff
      rw [hset]
      exact hB i

/-- Existence of a flag-compatible `F`-basis of `L` for any degree `p ^ m` modular setup. -/
theorem exists_isFlagCompatibleBasis {F L : Type*} [Field F] [Field L] [Algebra F L]
    {p m : ℕ} [CharP F p] (hp : p.Prime) [FiniteDimensional F L]
    (σ : L ≃ₐ[F] L) (hdeg : Module.finrank F L = p ^ m)
    (hfix : ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L))
    (hord : σ ^ (p ^ m) = 1) :
    ∃ B : Module.Basis (Fin (p ^ m)) F L, IsFlagCompatibleBasis F σ B := by
  classical
  set n := p ^ m
  have hn_pos : 0 < n := pow_pos hp.pos m
  have hne_top : modularFlag F σ (n - 1) ≠ ⊤ := by
    intro htop
    have hdim := finrank_modularFlag hp σ hdeg hfix hord (Nat.sub_le n 1)
    rw [htop, finrank_top, hdeg] at hdim
    omega
  have hex : ∃ v : L, v ∉ modularFlag F σ (n - 1) := by
    by_contra hall
    push Not at hall
    exact hne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨v, hv⟩ := hex
  let b : Fin n → L := fun j ↦ ((sigmaBar F σ) ^ (n - 1 - j.val)) v
  have hb_mem : ∀ j : Fin n, b j ∈ modularFlag F σ (j.val + 1) := fun j ↦ by
    rw [mem_modularFlag_iff]
    dsimp only [b]
    rw [← mul_apply_eq_comp, ← pow_add, show j.val + 1 + (n - 1 - j.val) = n by omega,
      sigmaBar_pow_eq_zero F hp σ hord, LinearMap.zero_apply]
  have hb_nmem : ∀ j : Fin n, ((sigmaBar F σ) ^ j.val) (b j) ≠ 0 := fun j ↦ by
    dsimp only [b]
    rw [← mul_apply_eq_comp, ← pow_add, show j.val + (n - 1 - j.val) = n - 1 by omega]
    exact fun h0 ↦ hv ((mem_modularFlag_iff F σ (n - 1) v).mpr h0)
  have hli : LinearIndependent F b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    obtain ⟨k, hk_ne, hk_max⟩ := exists_max_ne_zero hne
    have happ := congrArg ((sigmaBar F σ) ^ k.val) hc
    rw [map_zero, map_sum] at happ
    have hsingle : ∑ j : Fin n, ((sigmaBar F σ) ^ k.val) (c j • b j) =
        c k • ((sigmaBar F σ) ^ k.val) (b k) := by
      rw [Finset.sum_eq_single k]
      · rw [map_smul]
      · intro j _ hjk
        rw [map_smul]
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have hmem : b j ∈ modularFlag F σ k.val :=
            modularFlag_mono F σ (Nat.succ_le_of_lt hlt) (hb_mem j)
          rw [(mem_modularFlag_iff F σ k.val (b j)).mp hmem, smul_zero]
        · rw [hk_max j hgt, zero_smul]
      · intro hk'; exact absurd (Finset.mem_univ k) hk'
    rw [hsingle] at happ
    exact (smul_eq_zero.mp happ).elim hk_ne (hb_nmem k)
  let B : Module.Basis (Fin n) F L :=
    basisOfLinearIndependentOfCardEqFinrank' b hli (by rw [Fintype.card_fin, hdeg])
  refine ⟨B, fun k hk ↦ ?_⟩
  have hB_eq : ∀ j : Fin n, B j = b j := fun j ↦ by simp [B]
  have hle : Submodule.span F (B '' {j : Fin n | j.val < k}) ≤ modularFlag F σ k := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    rw [hB_eq j]
    exact modularFlag_mono F σ (Nat.succ_le_of_lt hj) (hb_mem j)
  let T : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.val < k)
  have hset_eq : B '' {j : Fin n | j.val < k} = Set.range (fun j : T ↦ B j.1) := by
    ext x; simp [T]
  have hli_T : LinearIndependent F (fun j : T ↦ B j.1) :=
    B.linearIndependent.comp Subtype.val Subtype.val_injective
  have hcard_T : Fintype.card T = k := by
    rw [Fintype.card_coe]
    refine (Finset.card_bij (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun r hr ↦ ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hk⟩, by simpa using hr, rfl⟩)).trans
      (Finset.card_range k)
  have hdim_span : Module.finrank F (Submodule.span F (B '' {j : Fin n | j.val < k})) = k := by
    rw [hset_eq, finrank_span_eq_card hli_T, hcard_T]
  exact Submodule.eq_of_le_of_finrank_eq hle
    (hdim_span.trans (finrank_modularFlag hp σ hdeg hfix hord hk).symm)

/-- Coordinate vanishing characterization of membership in `modularFlag F σ k` with respect to an
`F`-compatible basis `B`. -/
theorem mem_modularFlag_iff_repr_eq_zero_of_isFlagCompatibleBasis {F L : Type*} [Field F] [Field L]
    [Algebra F L] (σ : L ≃ₐ[F] L) {n k : ℕ} {B : Module.Basis (Fin n) F L}
    (hB : IsFlagCompatibleBasis F σ B) (hk : k ≤ n) (v : L) :
    v ∈ modularFlag F σ k ↔ ∀ r : Fin n, k ≤ r.val → B.repr v r = 0 := by
  rw [← hB k hk]
  constructor
  · intro hv r hr
    have hle : Submodule.span F (B '' {j : Fin n | j.val < k}) ≤ LinearMap.ker (B.coord r) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      have hjk : j.val < k := hj
      have hne : r ≠ j := fun h ↦ by subst h; omega
      simp [Module.Basis.coord_apply, Module.Basis.repr_self, hne]
    exact LinearMap.mem_ker.mp (hle hv)
  · intro hzero
    rw [← B.sum_repr v]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hjk : j.val < k
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hjk, rfl⟩)
    · rw [hzero j (le_of_not_gt hjk), zero_smul]
      exact Submodule.zero_mem _

/-- **Matrix-support criterion via flag containments**: with respect to an `F`-compatible basis `B`,
an operator `f : Module.End F L` has matrix in `D.matrixSpace F` if and only if
`f(modularFlag F σ (i + 1)) ⊆ modularFlag F σ (D.colHeight i)` for every column `i : Fin n`. -/
theorem toMatrix_mem_matrixSpace_iff_map_flag {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) {n : ℕ} {B : Module.Basis (Fin n) F L}
    (hB : IsFlagCompatibleBasis F σ B) (D : FerrersDiagram n) (f : Module.End F L) :
    LinearMap.toMatrix B B f ∈ D.matrixSpace F ↔
      ∀ i : Fin n, Submodule.map f (modularFlag F σ (i.val + 1)) ≤
        modularFlag F σ (D.colHeight i) := by
  rw [FerrersDiagram.mem_matrixSpace_iff_colHeight]
  have hcol : (∀ r c : Fin n, D.colHeight c ≤ r.val → LinearMap.toMatrix B B f r c = 0) ↔
      ∀ c : Fin n, f (B c) ∈ modularFlag F σ (D.colHeight c) := by
    constructor
    · intro h c
      rw [mem_modularFlag_iff_repr_eq_zero_of_isFlagCompatibleBasis σ hB (D.colHeight_le c)]
      intro r hr
      simpa [LinearMap.toMatrix_apply] using h r c hr
    · intro h r c hr
      have hmem := (mem_modularFlag_iff_repr_eq_zero_of_isFlagCompatibleBasis σ hB
        (D.colHeight_le c) (f (B c))).mp (h c) r hr
      simpa [LinearMap.toMatrix_apply] using hmem
  rw [hcol]
  have hBfin := (isFlagCompatibleBasis_iff_fin F σ B).mp hB
  constructor
  · intro hf i
    rw [← hBfin i, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact modularFlag_mono F σ (D.colHeight_mono hj) (hf j)
  · intro hmap c
    have hBc : B c ∈ modularFlag F σ (c.val + 1) := by
      rw [← hBfin c]
      exact Submodule.subset_span ⟨c, show c ≤ c from le_rfl, rfl⟩
    exact hmap c ⟨B c, hBc, rfl⟩

/-! ### 4. Multiplicative Absorption Property -/

/-- **Multiplicative absorption property of the modular flag**: in prime characteristic `p`, for
every `a, b, h : ℕ`, if `x ∈ modularFlag F σ (p ^ h * a)` and `y ∈ modularFlag F σ (p ^ h * b)`,
then `x * y ∈ modularFlag F σ (p ^ h * (a + b - 1))`. -/
theorem mul_mem_modularFlag_of_mem {F L : Type*} [Field F] [Field L] [Algebra F L]
    {p : ℕ} [CharP F p] (hp : p.Prime) (σ : L ≃ₐ[F] L) :
    ∀ (a b h : ℕ) {x y : L},
      x ∈ modularFlag F σ (p ^ h * a) →
      y ∈ modularFlag F σ (p ^ h * b) →
      x * y ∈ modularFlag F σ (p ^ h * (a + b - 1)) := by
  intro a b h x y hx hy
  suffices hmain : ∀ s a b : ℕ, a + b = s → ∀ {x y : L},
      x ∈ modularFlag F σ (p ^ h * a) →
      y ∈ modularFlag F σ (p ^ h * b) →
      x * y ∈ modularFlag F σ (p ^ h * (a + b - 1)) from
    hmain (a + b) a b rfl hx hy
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hab x y hx hy
    cases a with
    | zero =>
      rw [mul_zero, modularFlag_zero, Submodule.mem_bot] at hx
      rw [hx, zero_mul]
      exact Submodule.zero_mem _
    | succ a' =>
      cases b with
      | zero =>
        rw [mul_zero, modularFlag_zero, Submodule.mem_bot] at hy
        rw [hy, mul_zero]
        exact Submodule.zero_mem _
      | succ b' =>
        let u : L := ((sigmaBar F σ) ^ (p ^ h)) x
        let v : L := ((sigmaBar F σ) ^ (p ^ h)) y
        have hu_mem : u ∈ modularFlag F σ (p ^ h * a') := by
          rw [mem_modularFlag_iff] at hx ⊢
          dsimp only [u]
          rw [← mul_apply_eq_comp, ← pow_add,
            show p ^ h * a' + p ^ h = p ^ h * (a' + 1) by ring]
          exact hx
        have hv_mem : v ∈ modularFlag F σ (p ^ h * b') := by
          rw [mem_modularFlag_iff] at hy ⊢
          dsimp only [v]
          rw [← mul_apply_eq_comp, ← pow_add,
            show p ^ h * b' + p ^ h = p ^ h * (b' + 1) by ring]
          exact hy
        have hσx : (σ ^ (p ^ h)) x = x + u := by
          have hu : u = (σ ^ (p ^ h)) x - x := sigmaBar_pow_prime_pow_apply F hp σ h x
          linear_combination -hu
        have hσy : (σ ^ (p ^ h)) y = y + v := by
          have hv : v = (σ ^ (p ^ h)) y - y := sigmaBar_pow_prime_pow_apply F hp σ h y
          linear_combination -hv
        have hprod : ((sigmaBar F σ) ^ (p ^ h)) (x * y) = x * v + y * u + u * v := by
          rw [sigmaBar_pow_prime_pow_apply F hp σ h (x * y), map_mul, hσx, hσy]
          ring
        have h1 : x * v ∈ modularFlag F σ (p ^ h * (a' + b')) := by
          have h1' := ih (a' + 1 + b') (by omega) (a' + 1) b' rfl hx hv_mem
          rwa [show a' + 1 + b' - 1 = a' + b' by omega] at h1'
        have h2 : y * u ∈ modularFlag F σ (p ^ h * (a' + b')) := by
          have h2' := ih (b' + 1 + a') (by omega) (b' + 1) a' rfl hy hu_mem
          rwa [show b' + 1 + a' - 1 = a' + b' by omega] at h2'
        have h3 : u * v ∈ modularFlag F σ (p ^ h * (a' + b')) := by
          have h3' := ih (a' + b') (by omega) a' b' rfl hu_mem hv_mem
          exact modularFlag_mono F σ (Nat.mul_le_mul_left (p ^ h) (Nat.sub_le (a' + b') 1)) h3'
        have hsum : ((sigmaBar F σ) ^ (p ^ h)) (x * y) ∈ modularFlag F σ (p ^ h * (a' + b')) := by
          rw [hprod]
          exact Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3
        rw [mem_modularFlag_iff] at hsum ⊢
        rw [show a' + 1 + (b' + 1) - 1 = a' + b' + 1 by omega,
          show p ^ h * (a' + b' + 1) = p ^ h * (a' + b') + p ^ h by ring,
          pow_add, mul_apply_eq_comp]
        exact hsum

/-! ### 5. Ferrers Skew-Algebra Subspaces `L[σ; D]` and `L[σ; D]_k` -/

/-- The `F`-linear map sending a tuple `c : (i : Fin n) → modularFlag F σ (D.colHeight i)` to the
operator `∑ i : Fin n, (c i : L) • (sigmaBar F σ) ^ i.val` in `Module.End F L`. -/
def ferrersSkewMap (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) {n : ℕ} (D : FerrersDiagram n) :
    ((i : Fin n) → modularFlag F σ (D.colHeight i)) →ₗ[F] Module.End F L where
  toFun c := ∑ i : Fin n, (c i : L) • (sigmaBar F σ) ^ i.val
  map_add' c₁ c₂ := by ext x; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r c := by ext x; simp [Algebra.smul_def, Finset.mul_sum, mul_assoc]

/-- Unfolding characterization of `RankMetric.ferrersSkewMap`. -/
lemma ferrersSkewMap_def (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) {n : ℕ} (D : FerrersDiagram n)
    (c : (i : Fin n) → modularFlag F σ (D.colHeight i)) :
    ferrersSkewMap F σ D c = ∑ i : Fin n, (c i : L) • (sigmaBar F σ) ^ i.val := rfl

@[simp, grind =] lemma ferrersSkewMap_apply (F : Type*) {L : Type*} [Field F] [Field L]
    [Algebra F L] (σ : L ≃ₐ[F] L) {n : ℕ} (D : FerrersDiagram n)
    (c : (i : Fin n) → modularFlag F σ (D.colHeight i)) (x : L) :
    ferrersSkewMap F σ D c x = ∑ i : Fin n, (c i : L) * ((sigmaBar F σ) ^ i.val) x := by
  simp [ferrersSkewMap_def]

/-- `ferrersSkewMap F σ D` is injective whenever `L / F` has degree `n` and `σ` fixes only `F`. -/
theorem ferrersSkewMap_injective {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] (σ : L ≃ₐ[F] L)
    (hfix : ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L))
    {n : ℕ} (hdeg : Module.finrank F L = n) (D : FerrersDiagram n) :
    Function.Injective (ferrersSkewMap F σ D) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have h0 : ∀ i : Fin n, (c i : L) = 0 :=
    Fintype.linearIndependent_iff.mp (linearIndependent_sigmaBar_pow σ hfix hdeg)
      (fun i ↦ (c i : L)) hc
  ext i
  exact h0 i

/-- The Ferrers skew-algebra subspace `L[σ; D] ≤ Module.End F L` consisting of all operators
`∑ i : Fin n, c i • (sigmaBar F σ) ^ i.val` with `c i ∈ modularFlag F σ (D.colHeight i)`. -/
def ferrersSkewSpace (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) {n : ℕ} (D : FerrersDiagram n) : Submodule F (Module.End F L) :=
  LinearMap.range (ferrersSkewMap F σ D)

/-- Unfolding characterization of `RankMetric.ferrersSkewSpace`. -/
lemma ferrersSkewSpace_def (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) {n : ℕ} (D : FerrersDiagram n) :
    ferrersSkewSpace F σ D = LinearMap.range (ferrersSkewMap F σ D) := rfl

@[simp, grind =] lemma mem_ferrersSkewSpace_iff (F : Type*) {L : Type*} [Field F] [Field L]
    [Algebra F L] (σ : L ≃ₐ[F] L) {n : ℕ} (D : FerrersDiagram n) (f : Module.End F L) :
    f ∈ ferrersSkewSpace F σ D ↔
      ∃ c : Fin n → L, (∀ i : Fin n, c i ∈ modularFlag F σ (D.colHeight i)) ∧
        f = ∑ i : Fin n, c i • (sigmaBar F σ) ^ i.val := by
  rw [ferrersSkewSpace_def, LinearMap.mem_range]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨fun i ↦ (c i : L), fun i ↦ (c i).2, hc.symm⟩,
    fun ⟨c, hc, hf⟩ ↦ ⟨fun i ↦ ⟨c i, hc i⟩, hf.symm⟩⟩

/-- Any single monomial `a • (sigmaBar F σ) ^ j.val` with `a ∈ modularFlag F σ (D.colHeight j)`
belongs to `ferrersSkewSpace F σ D`. -/
lemma smul_sigmaBar_pow_mem_ferrersSkewSpace (F : Type*) {L : Type*} [Field F] [Field L]
    [Algebra F L] (σ : L ≃ₐ[F] L) {n : ℕ} (D : FerrersDiagram n) (j : Fin n) {a : L}
    (ha : a ∈ modularFlag F σ (D.colHeight j)) :
    a • (sigmaBar F σ) ^ j.val ∈ ferrersSkewSpace F σ D := by
  classical
  rw [mem_ferrersSkewSpace_iff]
  refine ⟨fun i ↦ if i = j then a else 0, fun i ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · subst h; exact ha
    · exact Submodule.zero_mem _
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Dimension of `ferrersSkewSpace F σ D`: for any Ferrers diagram `D` of order `p ^ m`,
`Module.finrank F (ferrersSkewSpace F σ D) = D.cells.card`. -/
theorem finrank_ferrersSkewSpace {F L : Type*} [Field F] [Field L] [Algebra F L]
    {p m : ℕ} [CharP F p] (hp : p.Prime) [FiniteDimensional F L]
    (σ : L ≃ₐ[F] L) (hdeg : Module.finrank F L = p ^ m)
    (hfix : ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L))
    (hord : σ ^ (p ^ m) = 1) (D : FerrersDiagram (p ^ m)) :
    Module.finrank F (ferrersSkewSpace F σ D) = D.cells.card := by
  rw [ferrersSkewSpace_def,
    LinearMap.finrank_range_of_inj (ferrersSkewMap_injective σ hfix hdeg D),
    Module.finrank_pi_fintype, D.card_eq_sum_colHeight]
  exact Finset.sum_congr rfl fun i _ ↦ finrank_modularFlag hp σ hdeg hfix hord (D.colHeight_le i)

/-- The `F`-linear map sending a coefficient vector `a : Fin (k + 1) → L` to the skew-polynomial
evaluation operator `skewPolyEval F σ a` in `Module.End F L`. -/
def skewPolyEvalLinearMap (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (k : ℕ) : (Fin (k + 1) → L) →ₗ[F] Module.End F L where
  toFun := skewPolyEval F σ
  map_add' a b := by ext x; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r a := by ext x; simp [Algebra.smul_def, mul_assoc]

/-- Unfolding characterization of `RankMetric.skewPolyEvalLinearMap`. -/
lemma skewPolyEvalLinearMap_def (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (k : ℕ) (a : Fin (k + 1) → L) :
    skewPolyEvalLinearMap F σ k a = skewPolyEval F σ a := rfl

@[simp, grind =] lemma skewPolyEvalLinearMap_apply (F : Type*) {L : Type*} [Field F] [Field L]
    [Algebra F L] (σ : L ≃ₐ[F] L) (k : ℕ) (a : Fin (k + 1) → L) (x : L) :
    skewPolyEvalLinearMap F σ k a x = ∑ i : Fin (k + 1), a i * (σ ^ i.val) x := by
  simp [skewPolyEvalLinearMap_def]

/-- The `F`-subspace `L[σ]_k ≤ Module.End F L` of skew-polynomial operators of `σ`-degree at most
`k`. -/
def skewDegSubspace (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (k : ℕ) : Submodule F (Module.End F L) :=
  LinearMap.range (skewPolyEvalLinearMap F σ k)

/-- Unfolding characterization of `RankMetric.skewDegSubspace`. -/
lemma skewDegSubspace_def (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (k : ℕ) :
    skewDegSubspace F σ k = LinearMap.range (skewPolyEvalLinearMap F σ k) := rfl

@[simp, grind =] lemma mem_skewDegSubspace_iff (F : Type*) {L : Type*} [Field F] [Field L]
    [Algebra F L] (σ : L ≃ₐ[F] L) (k : ℕ) (f : Module.End F L) :
    f ∈ skewDegSubspace F σ k ↔ ∃ a : Fin (k + 1) → L, skewPolyEval F σ a = f := Iff.rfl

/-- `sigmaBar`-basis characterization of `skewDegSubspace F σ k`: an operator lies in
`skewDegSubspace F σ k` if and only if it is an `L`-linear combination of `(sigmaBar F σ) ^ i`
for `i : Fin (k + 1)`. -/
theorem mem_skewDegSubspace_iff_sigmaBar (F : Type*) {L : Type*} [Field F] [Field L]
    [Algebra F L] (σ : L ≃ₐ[F] L) (k : ℕ) (f : Module.End F L) :
    f ∈ skewDegSubspace F σ k ↔
      ∃ c : Fin (k + 1) → L, ∑ i : Fin (k + 1), c i • (sigmaBar F σ) ^ i.val = f := by
  rw [mem_skewDegSubspace_iff]
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨c, hc⟩ := skewPolyEval_eq_sum_smul_sigmaBar_pow F σ a
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨b, -, hb⟩ := sum_smul_sigmaBar_pow_eq_skewPolyEval F σ c
    exact ⟨b, hb.symm⟩

/-- The degree-bounded Ferrers skew-algebra subspace `L[σ; D]_k = L[σ]_k ⊓ L[σ; D]` of operators
in `ferrersSkewSpace F σ D` having `σ`-degree at most `k`. -/
def ferrersSkewDegSpace (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) {n : ℕ} (D : FerrersDiagram n) (k : ℕ) : Submodule F (Module.End F L) :=
  skewDegSubspace F σ k ⊓ ferrersSkewSpace F σ D

/-- Unfolding characterization of `RankMetric.ferrersSkewDegSpace`. -/
lemma ferrersSkewDegSpace_def (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) {n : ℕ} (D : FerrersDiagram n) (k : ℕ) :
    ferrersSkewDegSpace F σ D k = skewDegSubspace F σ k ⊓ ferrersSkewSpace F σ D := rfl

/-- `ferrersSkewDegSpace F σ D k` is contained in `skewDegSubspace F σ k`. -/
lemma ferrersSkewDegSpace_le_skewDegSubspace (F : Type*) {L : Type*} [Field F] [Field L]
    [Algebra F L] (σ : L ≃ₐ[F] L) {n : ℕ} (D : FerrersDiagram n) (k : ℕ) :
    ferrersSkewDegSpace F σ D k ≤ skewDegSubspace F σ k := inf_le_left

/-- `ferrersSkewDegSpace F σ D k` is contained in `ferrersSkewSpace F σ D`. -/
lemma ferrersSkewDegSpace_le_ferrersSkewSpace (F : Type*) {L : Type*} [Field F] [Field L]
    [Algebra F L] (σ : L ≃ₐ[F] L) {n : ℕ} (D : FerrersDiagram n) (k : ℕ) :
    ferrersSkewDegSpace F σ D k ≤ ferrersSkewSpace F σ D := inf_le_right

/-- Exact direct-sum characterization of `ferrersSkewDegSpace F σ D k` for `k < n`: an operator
belongs to `L[σ]_k ∩ L[σ; D]` if and only if it is a sum `∑ i : Fin n, c i • (sigmaBar F σ) ^ i`
with `c i ∈ modularFlag F σ (D.colHeight i)` and `c i = 0` for all `i.val > k`. -/
theorem mem_ferrersSkewDegSpace_iff {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] (σ : L ≃ₐ[F] L)
    (hfix : ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L))
    {n : ℕ} (hdeg : Module.finrank F L = n) (D : FerrersDiagram n)
    {k : ℕ} (hk : k < n) (f : Module.End F L) :
    f ∈ ferrersSkewDegSpace F σ D k ↔
      ∃ c : Fin n → L,
        (∀ i : Fin n, c i ∈ modularFlag F σ (D.colHeight i)) ∧
        (∀ i : Fin n, k < i.val → c i = 0) ∧
        f = ∑ i : Fin n, c i • (sigmaBar F σ) ^ i.val := by
  classical
  rw [ferrersSkewDegSpace_def, Submodule.mem_inf, mem_skewDegSubspace_iff_sigmaBar,
    mem_ferrersSkewSpace_iff]
  constructor
  · rintro ⟨⟨d, hd⟩, ⟨c, hc, rfl⟩⟩
    let d' : Fin n → L := fun i ↦ if h : i.val < k + 1 then d ⟨i.val, h⟩ else 0
    have hd'_eq : ∑ i : Fin n, d' i • (sigmaBar F σ) ^ i.val =
        ∑ i : Fin (k + 1), d i • (sigmaBar F σ) ^ i.val := by
      have hsplit : ∑ i : Fin n, d' i • (sigmaBar F σ) ^ i.val =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k + 1),
            d' i • (sigmaBar F σ) ^ i.val := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        have hnot : ¬ i.val < k + 1 := by simpa using hi
        have hd0 : d' i = 0 := dite_eq_right_iff.mpr fun hlt ↦ (hnot hlt).elim
        rw [hd0, zero_smul]
      rw [hsplit, ← sum_fin_lt_eq_sum_filter hk (fun i : Fin n ↦ d' i • (sigmaBar F σ) ^ i.val)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdi : d' ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = d i := by
        dsimp only [d']
        exact dite_eq_left i.isLt
      rw [hdi]
    have hdiff : ∑ i : Fin n, (c i - d' i) • (sigmaBar F σ) ^ i.val = 0 := by
      have hterm : ∀ i : Fin n,
          (c i - d' i) • (sigmaBar F σ) ^ i.val =
            c i • (sigmaBar F σ) ^ i.val - d' i • (sigmaBar F σ) ^ i.val :=
        fun i ↦ sub_smul (c i) (d' i) ((sigmaBar F σ) ^ i.val)
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, hd'_eq, hd, sub_self]
    have hcd : ∀ i : Fin n, c i = d' i := fun i ↦ sub_eq_zero.mp <|
      Fintype.linearIndependent_iff.mp (linearIndependent_sigmaBar_pow σ hfix hdeg)
        (fun i ↦ c i - d' i) hdiff i
    refine ⟨c, hc, fun i hi ↦ ?_, rfl⟩
    rw [hcd i]
    exact dite_eq_right_iff.mpr fun hlt ↦ by omega
  · rintro ⟨c, hc, hzero, rfl⟩
    refine ⟨⟨fun i ↦ c ⟨i.val, lt_of_lt_of_le i.isLt hk⟩, ?_⟩, ⟨c, hc, rfl⟩⟩
    have hsplit : ∑ i : Fin n, c i • (sigmaBar F σ) ^ i.val =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k + 1),
          c i • (sigmaBar F σ) ^ i.val := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      have hgt : k < i.val := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        omega
      simp [hzero i hgt]
    rw [hsplit]
    exact sum_fin_lt_eq_sum_filter hk (fun i : Fin n ↦ c i • (sigmaBar F σ) ^ i.val)

private lemma sum_extend_eq_sum_coe {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset ι) (c : I → R) (v : ι → M) :
    ∑ i : ι, (if h : i ∈ I then c ⟨i, h⟩ else 0) • v i = ∑ i : I, c i • v i.1 := by
  rw [show ∑ i : ι, (if h : i ∈ I then c ⟨i, h⟩ else 0) • v i =
      ∑ i ∈ I, (if h : i ∈ I then c ⟨i, h⟩ else 0) • v i from
    (Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by simp [hi]).symm,
    ← Finset.sum_coe_sort I (fun i ↦ (if h : i ∈ I then c ⟨i, h⟩ else 0) • v i)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]

/-- Exact `F`-dimension of `ferrersSkewDegSpace F σ D k` for `k < p ^ m`:
`Module.finrank F (ferrersSkewDegSpace F σ D k) = ∑ i ∈ univ.filter (·.val ≤ k), D.colHeight i`. -/
theorem finrank_ferrersSkewDegSpace {F L : Type*} [Field F] [Field L] [Algebra F L]
    {p m : ℕ} [CharP F p] (hp : p.Prime) [FiniteDimensional F L]
    (σ : L ≃ₐ[F] L) (hdeg : Module.finrank F L = p ^ m)
    (hfix : ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L))
    (hord : σ ^ (p ^ m) = 1) (D : FerrersDiagram (p ^ m)) {k : ℕ} (hk : k < p ^ m) :
    Module.finrank F (ferrersSkewDegSpace F σ D k) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (p ^ m) ↦ i.val ≤ k), D.colHeight i := by
  classical
  let I : Finset (Fin (p ^ m)) := Finset.univ.filter (fun i : Fin (p ^ m) ↦ i.val ≤ k)
  let φ : ((i : I) → modularFlag F σ (D.colHeight i.1)) →ₗ[F] Module.End F L :=
    { toFun := fun c ↦ ∑ i : I, (c i : L) • (sigmaBar F σ) ^ i.1.val
      map_add' := fun _ _ ↦ by ext x; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext x; simp [Algebra.smul_def, Finset.mul_sum, mul_assoc] }
  have hrange : LinearMap.range φ = ferrersSkewDegSpace F σ D k := by
    ext f
    rw [LinearMap.mem_range, mem_ferrersSkewDegSpace_iff σ hfix hdeg D hk]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨fun i ↦ if h : i ∈ I then (c ⟨i, h⟩ : L) else 0, fun i ↦ ?_, fun i hi ↦ ?_, ?_⟩
      · by_cases h : i ∈ I <;> simp [h]
      · have hnot : i ∉ I := by simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        simp [hnot]
      · exact (sum_extend_eq_sum_coe I (fun i ↦ (c i : L)) (fun i ↦ (sigmaBar F σ) ^ i.val)).symm
    · rintro ⟨c, hc, hzero, rfl⟩
      refine ⟨fun i ↦ ⟨c i.1, hc i.1⟩, ?_⟩
      change ∑ i : I, c i.1 • (sigmaBar F σ) ^ i.1.val =
        ∑ i : Fin (p ^ m), c i • (sigmaBar F σ) ^ i.val
      rw [show ∑ i : Fin (p ^ m), c i • (sigmaBar F σ) ^ i.val =
          ∑ i ∈ I, c i • (sigmaBar F σ) ^ i.val from
        (Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by
          have hgt : k < i.val := by
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
            exact hi
          simp [hzero i hgt]).symm]
      exact Finset.sum_coe_sort I (fun i ↦ c i • (sigmaBar F σ) ^ i.val)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    let c' : Fin (p ^ m) → L := fun i ↦ if h : i ∈ I then (c ⟨i, h⟩ : L) else 0
    have hsum : ∑ i : Fin (p ^ m), c' i • (sigmaBar F σ) ^ i.val = 0 :=
      (sum_extend_eq_sum_coe I (fun i ↦ (c i : L)) (fun i ↦ (sigmaBar F σ) ^ i.val)).trans hc
    have h0 := Fintype.linearIndependent_iff.mp (linearIndependent_sigmaBar_pow σ hfix hdeg) c' hsum
    ext i
    simpa [c', i.2] using h0 i.1
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype,
    ← Finset.sum_coe_sort I D.colHeight]
  exact Finset.sum_congr rfl fun i _ ↦ finrank_modularFlag hp σ hdeg hfix hord (D.colHeight_le i.1)

/-- For `1 ≤ d ≤ p ^ m`, `Module.finrank F (ferrersSkewDegSpace F σ D (p ^ m - d))` equals the
column-deletion count `D.nuAt d (d - 1)`. -/
theorem finrank_ferrersSkewDegSpace_sub {F L : Type*} [Field F] [Field L] [Algebra F L]
    {p m d : ℕ} [CharP F p] (hp : p.Prime) [FiniteDimensional F L]
    (σ : L ≃ₐ[F] L) (hdeg : Module.finrank F L = p ^ m)
    (hfix : ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L))
    (hord : σ ^ (p ^ m) = 1) (D : FerrersDiagram (p ^ m))
    (hd : 1 ≤ d) (hdn : d ≤ p ^ m) :
    Module.finrank F (ferrersSkewDegSpace F σ D (p ^ m - d)) = D.nuAt d (d - 1) := by
  have hk : p ^ m - d < p ^ m := by have := pow_pos hp.pos m; omega
  rw [finrank_ferrersSkewDegSpace hp σ hdeg hfix hord D hk, FerrersDiagram.nuAt_def]
  have hfilt : Finset.univ.filter (fun i : Fin (p ^ m) ↦ i.val ≤ p ^ m - d) =
      Finset.univ.filter (fun i : Fin (p ^ m) ↦ i.val < p ^ m - (d - 1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hfilt]
  exact Finset.sum_congr rfl fun i _ ↦ by omega

/-- **Rank lower bound for degree-bounded Ferrers skew-algebra operators**: for `d ≤ n`, any
`Fin n`-basis `B` of `L` over `F`, and any nonzero `f ∈ ferrersSkewDegSpace F σ D (n - d)`, the
matrix `LinearMap.toMatrix B B f` has rank at least `d`. -/
theorem le_rank_toMatrix_of_mem_ferrersSkewDegSpace {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] (σ : L ≃ₐ[F] L)
    (hfix : ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L))
    {n d : ℕ} (hdn : d ≤ n) (D : FerrersDiagram n) (B : Module.Basis (Fin n) F L)
    {f : Module.End F L} (hf : f ∈ ferrersSkewDegSpace F σ D (n - d)) (hf0 : f ≠ 0) :
    d ≤ (LinearMap.toMatrix B B f).rank := by
  obtain ⟨a, ha⟩ := (mem_skewDegSubspace_iff F σ (n - d) f).mp hf.1
  have hker : Module.finrank F (LinearMap.ker f) ≤ n - d := by
    rw [← ha] at hf0 ⊢
    exact finrank_ker_skewPolyEval_le σ hfix a hf0
  exact le_rank_toMatrix_of_finrank_ker_le B f hdn hker

end RankMetric
