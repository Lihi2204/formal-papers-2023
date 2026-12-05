module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, "Prime Hasse principles via
   Diophantine second moments", arXiv:2304.08674, https://arxiv.org/abs/2304.08674, DOI:
   https://doi.org/10.56994/JAMR.003.001.001. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Squarefree
public import Papers.arxiv_2304_08674.MollifiedSeries

import PaperLib.Analysis.Fourier.CompactPoissonResidue
import PaperLib.NumberTheory.ArithmeticFunction.TotientRatioMoment
import PaperLib.NumberTheory.SmoothNumbers.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Truncated Singular Series Statistics and Moments of $T^\natural_a(n)$

Section 3.2 (first part, `main.tex`, lines 1581--1717) of Victor Y. Wang, *Prime Hasse
principles via Diophantine second moments* (`arXiv:2304.08674v1`), proved under standard Lean
axioms:

1. **Average moments of normalized exponential sums (`Lemma 3.7`)**:
   `Papers.arxiv_2304_08674.avg_abs_prod_normedLocalExpSum_le`.
2. **Restricted $2j$-th moments for general convolutions (`Lemma 3.8`)**:
   `Papers.arxiv_2304_08674.restricted_moment_general_convolution`.

## Main declarations

- `Papers.arxiv_2304_08674.avg_abs_prod_normedLocalExpSum_le`:
  complete residue-ring average bound on $\prod_i |T^\natural_b(m_i) T^\natural_b(n_i)|$ for
  square-full products $M = \prod_i m_i n_i$.
- `Papers.arxiv_2304_08674.restricted_moment_general_convolution`:
  restricted $2j$-th moment estimate for general bilinear convolutions in $T^\natural_a(m)
  T^\natural_a(n)$ over $[-A, A] \cap \mathcal{S}(D)$ when $A \ge (K_1 K_2)^{3j}$.

## Source correspondence

* `arXiv:2304.08674v1` (`main.tex`, lines 1581--1717):
  - `\label{LEM:technical-complete-T_b-moment-bound}` (`main.tex:1590`):
    `avg_abs_prod_normedLocalExpSum_le`.
  - `\label{LEM:restricted-2jth-moment-bound-for-general-convolution}` (`main.tex:1639`):
    `restricted_moment_general_convolution`.

## Formalization Notes

None.
-/

public section

open Complex Diophantine Filter Finset Function
open scoped Topology

namespace Papers.arxiv_2304_08674

/-! ### 1. Multiplicativity, CRT Splitting, Prime Cancellation, and Rankin Helpers -/

private lemma modAddExp_mul_left {c : ℤ} (hc : c ≠ 0) (m x : ℤ) :
    GaussSum.modAddExp (c * m) (c * x) = GaussSum.modAddExp m x := by
  rcases eq_or_ne m 0 with rfl | hm; · simp [GaussSum.modAddExp_zero_left]
  rw [GaussSum.modAddExp_def, GaussSum.modAddExp_def]
  have hc0 : (c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hm0 : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  congr 1; push_cast; field_simp

private lemma sum_range_modAddExp_mul (m : ℕ) [NeZero m] (b : ℤ) :
    ∑ x ∈ range m, GaussSum.modAddExp (m : ℤ) (b * (x : ℤ)) =
      if (m : ℤ) ∣ b then (m : ℂ) else 0 := by
  have hbij : ∑ x ∈ range m, GaussSum.modAddExp (m : ℤ) (b * (x : ℤ)) =
      ∑ x : ZMod m, GaussSum.modAddExp (m : ℤ) (b * (x.val : ℤ)) :=
    (Finset.sum_bij (fun (x : ZMod m) _ ↦ x.val) (fun x _ ↦ mem_range.mpr (ZMod.val_lt x))
      (fun _ _ _ _ h ↦ ZMod.val_injective m h)
      (fun k hk ↦ ⟨(k : ZMod m), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hk)⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hbij]
  have hterm : ∀ x : ZMod m, GaussSum.modAddExp (m : ℤ) (b * (x.val : ℤ)) =
      ZMod.stdAddChar (x * (b : ZMod m)) := fun x ↦ by
    rw [GaussSum.modAddExp_natCast_eq_stdAddChar]; congr 1; simp [mul_comm]
  simp_rw [hterm]
  rw [AddChar.sum_mulShift (b : ZMod m) (ZMod.isPrimitive_stdAddChar m), ZMod.card]
  by_cases h0 : (b : ZMod m) = 0
  · simp [h0, (ZMod.intCast_zmod_eq_zero_iff_dvd b m).mp h0]
  · simp [h0, mt (ZMod.intCast_zmod_eq_zero_iff_dvd b m).mpr h0]

private lemma stdAddChar_chineseRemainder_symm {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)]
    (hcop : Nat.Coprime m n) (x₁ : ZMod m) (x₂ : ZMod n) :
    ZMod.stdAddChar ((ZMod.chineseRemainder hcop).symm ((n : ZMod m) * x₁, (m : ZMod n) * x₂)) =
      ZMod.stdAddChar x₁ * ZMod.stdAddChar x₂ := by
  set e := ZMod.chineseRemainder hcop
  set k : ℤ := (n : ℤ) * (x₁.val : ℤ) + (m : ℤ) * (x₂.val : ℤ)
  have hk : (k : ZMod (m * n)) = e.symm ((n : ZMod m) * x₁, (m : ZMod n) * x₂) := by
    apply e.injective; rw [RingEquiv.apply_symm_apply]
    ext
    · rw [show (e (k : ZMod (m * n))).1 = (k : ZMod m) by simp [e]]; simp [k]
    · rw [show (e (k : ZMod (m * n))).2 = (k : ZMod n) by simp [e]]; simp [k]
  rw [← hk, ← GaussSum.modAddExp_natCast_eq_stdAddChar (m * n) k, Nat.cast_mul,
    GaussSum.modAddExp_add, show (m : ℤ) * (n : ℤ) = (n : ℤ) * (m : ℤ) by ring,
    modAddExp_mul_left (Int.natCast_ne_zero.mpr (NeZero.ne n)),
    show (n : ℤ) * (m : ℤ) = (m : ℤ) * (n : ℤ) by ring,
    modAddExp_mul_left (Int.natCast_ne_zero.mpr (NeZero.ne m)),
    GaussSum.modAddExp_natCast_eq_stdAddChar, GaussSum.modAddExp_natCast_eq_stdAddChar]
  simp

private lemma localExpSum_mul_of_coprime (a : ℤ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    localExpSum a (m * n) = localExpSum a m * localExpSum a n := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  rcases eq_or_ne n 0 with rfl | hn; · simp
  let _ : NeZero m := ⟨hm⟩; let _ : NeZero n := ⟨hn⟩; let _ : NeZero (m * n) := ⟨mul_ne_zero hm hn⟩
  apply Complex.ofReal_injective; push_cast
  rw [localExpSum_eq_sum_zmod, localExpSum_eq_sum_zmod, localExpSum_eq_sum_zmod]
  set e := ZMod.chineseRemainder hcop
  let eu : (ZMod m)ˣ × (ZMod n)ˣ ≃ (ZMod (m * n))ˣ :=
    (Equiv.prodCongr (Equiv.mulLeft (ZMod.unitOfCoprime n hcop.symm))
      (Equiv.mulLeft (ZMod.unitOfCoprime m hcop))).trans
      (MulEquiv.prodUnits.symm.trans (Units.mapEquiv e.symm.toMulEquiv)).toEquiv
  let ey : (Fin 3 → ZMod m) × (Fin 3 → ZMod n) ≃ (Fin 3 → ZMod (m * n)) :=
    { toFun := fun p i ↦ e.symm (p.1 i, p.2 i)
      invFun := fun y ↦ (fun i ↦ (e (y i)).1, fun i ↦ (e (y i)).2)
      left_inv := fun p ↦ by ext i <;> simp
      right_inv := fun y ↦ by ext i; exact e.symm_apply_apply (y i) }
  rw [← eu.sum_comp, Fintype.sum_prod_type]
  simp_rw [← ey.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (u₁ : (ZMod m)ˣ) (u₂ : (ZMod n)ˣ) (y₁ : Fin 3 → ZMod m) (y₂ : Fin 3 → ZMod n),
      ZMod.stdAddChar (((eu (u₁, u₂) : (ZMod (m * n))ˣ) : ZMod (m * n)) *
        shiftedCubicForm (a : ZMod (m * n)) (ey (y₁, y₂))) =
        ZMod.stdAddChar ((u₁ : ZMod m) * shiftedCubicForm (a : ZMod m) y₁) *
          ZMod.stdAddChar ((u₂ : ZMod n) * shiftedCubicForm (a : ZMod n) y₂) := by
    intro u₁ u₂ y₁ y₂
    have harg : ((eu (u₁, u₂) : (ZMod (m * n))ˣ) : ZMod (m * n)) *
        shiftedCubicForm (a : ZMod (m * n)) (ey (y₁, y₂)) =
        e.symm ((n : ZMod m) * ((u₁ : ZMod m) * shiftedCubicForm (a : ZMod m) y₁),
          (m : ZMod n) * ((u₂ : ZMod n) * shiftedCubicForm (a : ZMod n) y₂)) := by
      apply e.injective; rw [map_mul, RingEquiv.apply_symm_apply]
      have heu : e ((eu (u₁, u₂) : (ZMod (m * n))ˣ) : ZMod (m * n)) =
          ((n : ZMod m) * (u₁ : ZMod m), (m : ZMod n) * (u₂ : ZMod n)) := by
        simp [eu, MulEquiv.prodUnits]
      have hey : e (shiftedCubicForm (a : ZMod (m * n)) (ey (y₁, y₂))) =
          (shiftedCubicForm (a : ZMod m) y₁, shiftedCubicForm (a : ZMod n) y₂) := by
        rw [show (e : ZMod (m * n) → ZMod m × ZMod n) =
          (e : ZMod (m * n) →+* ZMod m × ZMod n) from rfl, map_shiftedCubicForm]
        ext <;> simp [ey, shiftedCubicForm_def, sumThreeCubes_def]
      rw [heu, hey]; ext <;> simp [mul_assoc]
    rw [harg, stdAddChar_chineseRemainder_symm]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma normedLocalExpSum_mul_of_coprime (a : ℤ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    normedLocalExpSum a (m * n) = normedLocalExpSum a m * normedLocalExpSum a n := by
  rw [normedLocalExpSum_def, normedLocalExpSum_def, normedLocalExpSum_def,
    localExpSum_mul_of_coprime a hcop]; push_cast; ring

private lemma sum_range_prime_normedLocalExpSum {p : ℕ} (hp : p.Prime) :
    ∑ b ∈ range p, normedLocalExpSum (b : ℤ) p = 0 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hloc : ∑ b ∈ range p, localExpSum (b : ℤ) p = 0 := by
    apply Complex.ofReal_injective; push_cast
    simp_rw [localExpSum_eq_sum_cubicExpSum]
    rw [sum_comm]
    refine sum_eq_zero fun u hu ↦ ?_
    rw [← sum_mul]
    have hcop := (mem_filter.mp hu).2
    have hndvd : ¬ ((p : ℤ) ∣ -(u : ℤ)) := fun hdiv ↦ by
      have hpu : p ∣ u := Int.natCast_dvd_natCast.mp (dvd_neg.mp hdiv)
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpu (dvd_refl p))
    have hinner := sum_range_modAddExp_mul p (-(u : ℤ))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hndvd] at hinner
    rw [hinner, zero_mul]
  simp_rw [normedLocalExpSum_def, ← mul_sum, hloc, mul_zero]

private lemma sum_range_mul_of_coprime {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcop : Nat.Coprime m n) {g h : ℤ → ℝ}
    (hg : ∀ a₁ a₂ : ℤ, a₁ ≡ a₂ [ZMOD m] → g a₁ = g a₂)
    (hh : ∀ a₁ a₂ : ℤ, a₁ ≡ a₂ [ZMOD n] → h a₁ = h a₂) :
    ∑ b ∈ range (m * n), g (b : ℤ) * h (b : ℤ) =
      (∑ b₁ ∈ range m, g (b₁ : ℤ)) * (∑ b₂ ∈ range n, h (b₂ : ℤ)) := by
  let _ : NeZero m := ⟨by omega⟩; let _ : NeZero n := ⟨by omega⟩
  let _ : NeZero (m * n) := ⟨by positivity⟩
  have hmod (k : ℕ) [NeZero k] (F : ℤ → ℝ) :
      ∑ b ∈ range k, F (b : ℤ) = ∑ x : ZMod k, F (x.val : ℤ) :=
    (Finset.sum_bij (fun (x : ZMod k) _ ↦ x.val) (fun x _ ↦ mem_range.mpr (ZMod.val_lt x))
      (fun _ _ _ _ heq ↦ ZMod.val_injective k heq)
      (fun b hb ↦ ⟨(b : ZMod k), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hb)⟩)
      fun _ _ ↦ rfl).symm
  let e := ZMod.chineseRemainder hcop
  rw [hmod (m * n) (fun x ↦ g x * h x), hmod m g, hmod n h]
  calc ∑ x : ZMod (m * n), g (x.val : ℤ) * h (x.val : ℤ)
      = ∑ x : ZMod (m * n), g ((e x).1.val : ℤ) * h ((e x).2.val : ℤ) :=
        sum_congr rfl fun x _ ↦ by
          have hm_eq : (x.val : ℤ) ≡ ((e x).1.val : ℤ) [ZMOD m] := by
            rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_natCast,
              ZMod.natCast_zmod_val]
            conv_rhs => rw [← ZMod.natCast_zmod_val x]
            exact (congrArg Prod.fst (map_natCast e x.val)).symm
          have hn_eq : (x.val : ℤ) ≡ ((e x).2.val : ℤ) [ZMOD n] := by
            rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_natCast,
              ZMod.natCast_zmod_val]
            conv_rhs => rw [← ZMod.natCast_zmod_val x]
            exact (congrArg Prod.snd (map_natCast e x.val)).symm
          rw [hg _ _ hm_eq, hh _ _ hn_eq]
    _ = ∑ p : ZMod m × ZMod n, g (p.1.val : ℤ) * h (p.2.val : ℤ) :=
        Fintype.sum_equiv e.toEquiv _ _ fun _ ↦ rfl
    _ = (∑ x₁ : ZMod m, g (x₁.val : ℤ)) * (∑ x₂ : ZMod n, h (x₂.val : ℤ)) := by
        rw [Fintype.sum_prod_type, sum_mul]; simp_rw [← mul_sum]

private lemma factorization_prod_mul {r : ℕ} {m n : Fin r → ℕ}
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ i, 1 ≤ n i) (p : ℕ) :
    (∏ i : Fin r, m i * n i).factorization p =
      ∑ i : Fin r, ((m i).factorization p + (n i).factorization p) := by
  rw [Nat.factorization_prod fun i _ ↦ mul_ne_zero (by have := hm i; omega)
    (by have := hn i; omega), Finsupp.finsetSum_apply]
  exact sum_congr rfl fun i _ ↦ by
    rw [Nat.factorization_mul (by have := hm i; omega) (by have := hn i; omega), Finsupp.add_apply]

private lemma prod_primeFactors_pow_factorization {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hsub : n.primeFactors ⊆ S) (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, p ^ n.factorization p = n := by
  conv_rhs =>
    rw [← Nat.prod_factorization_pow_eq_self hn, Nat.prod_factorization_eq_prod_primeFactors]
  refine (prod_subset hsub fun p hpS hp_not ↦ ?_).symm
  have hfac0 : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hdiv ↦
    hp_not (Nat.mem_primeFactors.mpr ⟨hS p hpS, hdiv, hn⟩)
  simp [hfac0]

private lemma sum_range_prod_normedLocalExpSum_eq_zero_of_not_squarefull {r : ℕ}
    {m n : Fin r → ℕ} (hm : ∀ i, 1 ≤ m i) (hn : ∀ i, 1 ≤ n i)
    (hnsq : ¬ ∀ p ∈ (∏ i : Fin r, m i * n i).primeFactors,
      2 ≤ (∏ i : Fin r, m i * n i).factorization p) :
    ∑ b ∈ range (∏ i : Fin r, m i * n i),
      (∏ i : Fin r, normedLocalExpSum (b : ℤ) (m i) * normedLocalExpSum (b : ℤ) (n i)) = 0 := by
  set M := ∏ i : Fin r, m i * n i
  have hM_pos : 1 ≤ M := Nat.succ_le_of_lt (Finset.prod_pos fun i _ ↦ mul_pos (hm i) (hn i))
  push Not at hnsq
  obtain ⟨p, hp_pf, hp_lt2⟩ := hnsq
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
  have hp_fac1 : M.factorization p = 1 := by
    have := hp.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp_pf)
    omega
  have hsum1 : ∑ i : Fin r, ((m i).factorization p + (n i).factorization p) = 1 :=
    (factorization_prod_mul hm hn p).symm.trans hp_fac1
  obtain ⟨i₀, _, hi₀⟩ := exists_ne_zero_of_sum_ne_zero (s := (univ : Finset (Fin r)))
    (f := fun i ↦ (m i).factorization p + (n i).factorization p) (by omega)
  have hj_zero : ∀ j ≠ i₀, (m j).factorization p = 0 ∧ (n j).factorization p = 0 := fun j hj ↦ by
    have hsplit := Finset.add_sum_erase univ
      (fun i ↦ (m i).factorization p + (n i).factorization p) (mem_univ i₀)
    have hj_le := single_le_sum
      (fun i _ ↦ Nat.zero_le ((m i).factorization p + (n i).factorization p))
      (mem_erase.mpr ⟨hj, mem_univ j⟩)
    omega
  let m' (i : Fin r) := ordCompl[p] (m i); let n' (i : Fin r) := ordCompl[p] (n i)
  have hM'_eq : p * (M / p) = M := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp_pf)
  have hcop_p_M : Nat.Coprime p (M / p) := hp.coprime_iff_not_dvd.mpr fun hdiv ↦ by
    have hp2 := (hp.pow_dvd_iff_le_factorization (by omega : M ≠ 0)).mp
      (by rw [← hM'_eq, sq]; exact mul_dvd_mul_left p hdiv)
    omega
  have hdvd_Mp (f : Fin r → ℕ) (hf : ∀ i, 1 ≤ f i) (hsub : ∀ i, f i ∣ M) (i : Fin r) :
      ordCompl[p] (f i) ∣ M / p :=
    (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_ordCompl hp (by have := hf i; omega))).symm.dvd_of_dvd_mul_left
      (hM'_eq.symm ▸ (Nat.ordCompl_dvd (f i) p).trans (hsub i))
  have hm'_dvd := hdvd_Mp m hm fun i ↦ (dvd_mul_right _ _).trans (dvd_prod_of_mem _ (mem_univ i))
  have hn'_dvd := hdvd_Mp n hn fun i ↦ (dvd_mul_left _ _).trans (dvd_prod_of_mem _ (mem_univ i))
  have hterm (b : ℤ) : (∏ i, normedLocalExpSum b (m i) * normedLocalExpSum b (n i)) =
      normedLocalExpSum b p * ∏ i, normedLocalExpSum b (m' i) * normedLocalExpSum b (n' i) := by
    have hcop_f (f : Fin r → ℕ) (hf : ∀ i, 1 ≤ f i) (i : Fin r) :
        Nat.Coprime (p ^ (f i).factorization p) (ordCompl[p] (f i)) :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by have := hf i; omega))).pow_left _
    have hsplit : (∏ i, normedLocalExpSum b (m i) * normedLocalExpSum b (n i)) =
        (∏ i, normedLocalExpSum b (p ^ (m i).factorization p) *
          normedLocalExpSum b (p ^ (n i).factorization p)) *
        (∏ i, normedLocalExpSum b (m' i) * normedLocalExpSum b (n' i)) := by
      rw [← prod_mul_distrib]; refine prod_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self (m i) p,
        ← Nat.ordProj_mul_ordCompl_eq_self (n i) p,
        normedLocalExpSum_mul_of_coprime b (hcop_f m hm i),
        normedLocalExpSum_mul_of_coprime b (hcop_f n hn i)]
      ring
    rw [hsplit, ← Finset.mul_prod_erase univ _ (mem_univ i₀)]
    have hrest1 : ∏ j ∈ univ.erase i₀, normedLocalExpSum b (p ^ (m j).factorization p) *
        normedLocalExpSum b (p ^ (n j).factorization p) = 1 := prod_eq_one fun j hj ↦ by
      obtain ⟨hm0, hn0⟩ := hj_zero j (ne_of_mem_erase hj); simp [hm0, hn0]
    rw [hrest1, mul_one]; congr 1
    have hi₀_le : (m i₀).factorization p + (n i₀).factorization p ≤ 1 := by
      have := single_le_sum (fun j _ ↦ Nat.zero_le ((m j).factorization p + (n j).factorization p))
        (mem_univ i₀)
      omega
    rcases (by omega : ((m i₀).factorization p = 1 ∧ (n i₀).factorization p = 0) ∨
        ((m i₀).factorization p = 0 ∧ (n i₀).factorization p = 1)) with ⟨hm1, hn0⟩ | ⟨hm0, hn1⟩
    · simp [hm1, hn0]
    · simp [hm0, hn1]
  have hM'_pos : 1 ≤ M / p :=
    Nat.div_pos (Nat.le_of_dvd hM_pos (Nat.dvd_of_mem_primeFactors hp_pf)) hp.pos
  calc ∑ b ∈ range M, ∏ i, normedLocalExpSum (b : ℤ) (m i) * normedLocalExpSum (b : ℤ) (n i)
      = ∑ b ∈ range (p * (M / p)), normedLocalExpSum (b : ℤ) p *
          ∏ i, normedLocalExpSum (b : ℤ) (m' i) * normedLocalExpSum (b : ℤ) (n' i) := by
        rw [hM'_eq]; exact sum_congr rfl fun b _ ↦ hterm (b : ℤ)
    _ = (∑ b₁ ∈ range p, normedLocalExpSum (b₁ : ℤ) p) * ∑ b₂ ∈ range (M / p),
          ∏ i, normedLocalExpSum (b₂ : ℤ) (m' i) * normedLocalExpSum (b₂ : ℤ) (n' i) :=
        sum_range_mul_of_coprime (g := fun b : ℤ ↦ normedLocalExpSum b p)
          (h := fun b : ℤ ↦ ∏ i : Fin r, normedLocalExpSum b (m' i) * normedLocalExpSum b (n' i))
          hp.one_lt.le hM'_pos hcop_p_M
          (fun _ _ ha ↦ normedLocalExpSum_congr ha)
          (fun _ _ ha ↦ prod_congr rfl fun i _ ↦ by
            rw [normedLocalExpSum_congr (ha.of_dvd (by exact_mod_cast hm'_dvd i)),
              normedLocalExpSum_congr (ha.of_dvd (by exact_mod_cast hn'_dvd i))])
    _ = 0 := by rw [sum_range_prime_normedLocalExpSum hp, zero_mul]

private lemma sum_range_abs_prod_normedLocalExpSum_eq_prod_primeFactors {r : ℕ}
    {m n : Fin r → ℕ} (hm : ∀ i, 1 ≤ m i) (hn : ∀ i, 1 ≤ n i) :
    let M := ∏ i : Fin r, m i * n i
    ∑ b ∈ range M,
        (∏ i : Fin r, |normedLocalExpSum (b : ℤ) (m i)| * |normedLocalExpSum (b : ℤ) (n i)|) =
      ∏ p ∈ M.primeFactors,
        ∑ b ∈ range (p ^ M.factorization p),
          (∏ i : Fin r,
            |normedLocalExpSum (b : ℤ) (p ^ (m i).factorization p)| *
              |normedLocalExpSum (b : ℤ) (p ^ (n i).factorization p)|) := by
  intro M
  have hM0 : M ≠ 0 := (Finset.prod_pos fun i _ ↦ mul_pos (hm i) (hn i)).ne'
  have hmain : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ (e₁ e₂ : Fin r → ℕ → ℕ),
      let P := ∏ i : Fin r, (∏ p ∈ S, p ^ e₁ i p) * (∏ p ∈ S, p ^ e₂ i p)
      ∑ b ∈ range P, (∏ i : Fin r, |normedLocalExpSum (b : ℤ) (∏ p ∈ S, p ^ e₁ i p)| *
          |normedLocalExpSum (b : ℤ) (∏ p ∈ S, p ^ e₂ i p)|) =
        ∏ p ∈ S, ∑ b ∈ range (p ^ (∑ i : Fin r, (e₁ i p + e₂ i p))),
          (∏ i : Fin r, |normedLocalExpSum (b : ℤ) (p ^ e₁ i p)| *
            |normedLocalExpSum (b : ℤ) (p ^ e₂ i p)|) := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty =>
      intro _ e₁ e₂ P
      have hP : P = 1 := by simp [P]
      simp [hP]
    | insert q T hqT ih =>
      intro hS e₁ e₂
      have hq : q.Prime := hS q (mem_insert_self q T)
      have hT : ∀ p ∈ T, p.Prime := fun p hp ↦ hS p (mem_insert_of_mem hp)
      set Q₁ : ℕ := q ^ (∑ i : Fin r, (e₁ i q + e₂ i q))
      set Q₂ : ℕ := ∏ i : Fin r, (∏ p ∈ T, p ^ e₁ i p) * (∏ p ∈ T, p ^ e₂ i p)
      have hQ₁_eq : Q₁ = ∏ i : Fin r, q ^ e₁ i q * q ^ e₂ i q := by
        simp only [Q₁, ← pow_add, ← prod_pow_eq_pow_sum]
      have hcop_q_T : ∀ (k : ℕ) (e : ℕ → ℕ), Nat.Coprime (q ^ k) (∏ p ∈ T, p ^ e p) := fun k e ↦
        Nat.Coprime.pow_left k (Nat.Coprime.prod_right fun p hp ↦
          ((Nat.coprime_primes hq (hT p hp)).mpr fun heq ↦ hqT (heq ▸ hp)).pow_right _)
      have hcop_Q : Nat.Coprime Q₁ Q₂ := by
        rw [hQ₁_eq]; refine Nat.Coprime.prod_left fun i _ ↦ Nat.Coprime.prod_right fun j _ ↦ ?_
        exact Nat.Coprime.mul_left (Nat.Coprime.mul_right (hcop_q_T _ _) (hcop_q_T _ _))
          (Nat.Coprime.mul_right (hcop_q_T _ _) (hcop_q_T _ _))
      have hP_eq : ∏ i : Fin r, (∏ p ∈ insert q T, p ^ e₁ i p) * (∏ p ∈ insert q T, p ^ e₂ i p) =
          Q₁ * Q₂ := by
        simp only [prod_insert hqT]; rw [hQ₁_eq]; dsimp only [Q₂]; rw [← prod_mul_distrib]
        exact prod_congr rfl fun i _ ↦ by ring
      have hterm : ∀ b : ℤ,
          (∏ i : Fin r, |normedLocalExpSum b (∏ p ∈ insert q T, p ^ e₁ i p)| *
            |normedLocalExpSum b (∏ p ∈ insert q T, p ^ e₂ i p)|) =
          (∏ i : Fin r, |normedLocalExpSum b (q ^ e₁ i q)| * |normedLocalExpSum b (q ^ e₂ i q)|) *
          (∏ i : Fin r, |normedLocalExpSum b (∏ p ∈ T, p ^ e₁ i p)| *
            |normedLocalExpSum b (∏ p ∈ T, p ^ e₂ i p)|) := fun b ↦ by
        rw [← prod_mul_distrib]; refine prod_congr rfl fun i _ ↦ ?_
        rw [prod_insert hqT, prod_insert hqT, normedLocalExpSum_mul_of_coprime b (hcop_q_T _ _),
          normedLocalExpSum_mul_of_coprime b (hcop_q_T _ _), abs_mul, abs_mul]; ring
      dsimp only; rw [hP_eq]; simp_rw [hterm]
      rw [sum_range_mul_of_coprime
        (g := fun b : ℤ ↦
          ∏ i : Fin r, |normedLocalExpSum b (q ^ e₁ i q)| * |normedLocalExpSum b (q ^ e₂ i q)|)
        (h := fun b : ℤ ↦
          ∏ i : Fin r, |normedLocalExpSum b (∏ p ∈ T, p ^ e₁ i p)| *
            |normedLocalExpSum b (∏ p ∈ T, p ^ e₂ i p)|)
        (pow_pos hq.pos _) (Finset.prod_pos fun i _ ↦ mul_pos
          (Finset.prod_pos fun p hp ↦ pow_pos (hT p hp).pos _)
          (Finset.prod_pos fun p hp ↦ pow_pos (hT p hp).pos _)) hcop_Q
        (fun _ _ ha ↦ prod_congr rfl fun i _ ↦ by
          have hd₁ : q ^ e₁ i q ∣ Q₁ :=
            hQ₁_eq ▸ (dvd_mul_right _ _).trans (dvd_prod_of_mem _ (mem_univ i))
          have hd₂ : q ^ e₂ i q ∣ Q₁ :=
            hQ₁_eq ▸ (dvd_mul_left _ _).trans (dvd_prod_of_mem _ (mem_univ i))
          rw [normedLocalExpSum_congr (ha.of_dvd (by exact_mod_cast hd₁)),
            normedLocalExpSum_congr (ha.of_dvd (by exact_mod_cast hd₂))])
        (fun _ _ ha ↦ prod_congr rfl fun i _ ↦ by
          have hd₁ : (∏ p ∈ T, p ^ e₁ i p) ∣ Q₂ :=
            (dvd_mul_right _ _).trans (dvd_prod_of_mem _ (mem_univ i))
          have hd₂ : (∏ p ∈ T, p ^ e₂ i p) ∣ Q₂ :=
            (dvd_mul_left _ _).trans (dvd_prod_of_mem _ (mem_univ i))
          rw [normedLocalExpSum_congr (ha.of_dvd (by exact_mod_cast hd₁)),
            normedLocalExpSum_congr (ha.of_dvd (by exact_mod_cast hd₂))]),
        prod_insert hqT, ih hT e₁ e₂]
  have hS_prime : ∀ p ∈ M.primeFactors, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hm_eq : ∀ i : Fin r, m i = ∏ p ∈ M.primeFactors, p ^ (m i).factorization p := fun i ↦
    (prod_primeFactors_pow_factorization (by have := hm i; omega)
      (Nat.primeFactors_mono
        ((dvd_mul_right (m i) (n i)).trans (dvd_prod_of_mem (fun j ↦ m j * n j) (mem_univ i)))
        hM0)
      hS_prime).symm
  have hn_eq : ∀ i : Fin r, n i = ∏ p ∈ M.primeFactors, p ^ (n i).factorization p := fun i ↦
    (prod_primeFactors_pow_factorization (by have := hn i; omega)
      (Nat.primeFactors_mono
        ((dvd_mul_left (n i) (m i)).trans (dvd_prod_of_mem (fun j ↦ m j * n j) (mem_univ i)))
        hM0)
      hS_prime).symm
  have hres := hmain M.primeFactors hS_prime (fun i p ↦ (m i).factorization p)
    (fun i p ↦ (n i).factorization p)
  simp only [← hm_eq, ← hn_eq, ← factorization_prod_mul hm hn] at hres
  exact hres

private lemma avg_prime_pow_abs_prod_normedLocalExpSum_le {r p : ℕ} (hp : p.Prime)
    (a b : Fin r → ℕ) (he : 2 ≤ ∑ i : Fin r, (a i + b i)) :
    ((p ^ (∑ i : Fin r, (a i + b i)) : ℕ) : ℝ)⁻¹ *
        ∑ x ∈ range (p ^ (∑ i : Fin r, (a i + b i))),
          (∏ i : Fin r,
            |normedLocalExpSum (x : ℤ) (p ^ a i)| * |normedLocalExpSum (x : ℤ) (p ^ b i)|) ≤
      (3 * 27 ^ (2 * r) + 8 ^ (2 * r)) *
        (∏ i : Fin r,
          ((cubefullPart (p ^ a i) * cubefullPart (p ^ b i) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
            ((p ^ a i * p ^ b i : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) / (p : ℝ) := by
  set e := ∑ i : Fin r, (a i + b i)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hpe_pos : (0 : ℝ) < (p ^ e : ℕ) := Nat.cast_pos.mpr (pow_pos hp.pos e)
  have he1 : 1 ≤ e := by omega
  have hpt_cub (x : ℤ) (k : ℕ) : |normedLocalExpSum x (p ^ k)| ≤
      27 * ((cubefullPart (p ^ k) * (p ^ k) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
    have h27 : (27 : ℝ) ^ (p ^ k).primeFactors.card ≤ 27 := by
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · rw [Nat.primeFactors_prime_pow hk hp, card_singleton, pow_one]
    exact (abs_normedLocalExpSum_le_mul_cubefullPart x (Nat.one_le_pow k p hp.pos)).trans
      (mul_le_mul_of_nonneg_right h27 (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  set ProdTerm : ℝ := ∏ i : Fin r,
    ((cubefullPart (p ^ a i) * cubefullPart (p ^ b i) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
      ((p ^ a i * p ^ b i : ℕ) : ℝ) ^ ((1 : ℝ) / 2)
  have hprod_cub (x : ℤ) :
      (∏ i : Fin r, |normedLocalExpSum x (p ^ a i)| * |normedLocalExpSum x (p ^ b i)|) ≤
        27 ^ (2 * r) * ProdTerm := calc
    ∏ i : Fin r, |normedLocalExpSum x (p ^ a i)| * |normedLocalExpSum x (p ^ b i)|
        ≤ ∏ i : Fin r, (27 * ((cubefullPart (p ^ a i) * (p ^ a i) : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) *
            (27 * ((cubefullPart (p ^ b i) * (p ^ b i) : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
            mul_le_mul (hpt_cub x (a i)) (hpt_cub x (b i)) (abs_nonneg _) (by positivity)
    _ = ∏ i : Fin r, ((27 : ℝ) ^ 2 *
          (((cubefullPart (p ^ a i) * cubefullPart (p ^ b i) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
            ((p ^ a i * p ^ b i : ℕ) : ℝ) ^ ((1 : ℝ) / 2))) := prod_congr rfl fun i _ ↦ by
          simp_rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; ring
    _ = 27 ^ (2 * r) * ProdTerm := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  let S₁ := (range (p ^ e)).filter (fun x : ℕ ↦ (p : ℤ) ∣ 3 * (x : ℤ))
  let S₂ := (range (p ^ e)).filter (fun x : ℕ ↦ ¬ ((p : ℤ) ∣ 3 * (x : ℤ)))
  have hpart := sum_filter_add_sum_filter_not (range (p ^ e)) (fun x : ℕ ↦ (p : ℤ) ∣ 3 * (x : ℤ))
    fun x ↦ ∏ i : Fin r,
      |normedLocalExpSum (x : ℤ) (p ^ a i)| * |normedLocalExpSum (x : ℤ) (p ^ b i)|
  have hpe_split : p ^ e = p * p ^ (e - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel he1, pow_succ']
  have hcard_dvd : S₁.card ≤ 3 * p ^ (e - 1) := by
    by_cases hp3 : p = 3
    · exact (card_filter_le _ _).trans_eq (by rw [card_range, hpe_split, hp3])
    · have hsub : S₁ ⊆ (range (p ^ e)).filter (p ∣ ·) := fun x hx ↦ by
        rw [mem_filter] at hx ⊢; refine ⟨hx.1, ?_⟩
        rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hx.2 with h3 | hpx
        · exact absurd (((Nat.dvd_prime Nat.prime_three).mp
            (by exact_mod_cast h3)).resolve_left hp.ne_one) hp3
        · exact Int.natCast_dvd_natCast.mp hpx
      have hcard_mult : ((range (p ^ e)).filter (p ∣ ·)).card = p ^ (e - 1) := by
        rw [hpe_split]
        exact (card_bij (fun v _ ↦ p * v)
          (fun v hv ↦ mem_filter.mpr
            ⟨mem_range.mpr ((Nat.mul_lt_mul_left hp.pos).mpr (mem_range.mp hv)), dvd_mul_right p v⟩)
          (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h) fun x hx ↦ by
            obtain ⟨hx_lt, k, rfl⟩ := mem_filter.mp hx
            exact ⟨k, mem_range.mpr ((Nat.mul_lt_mul_left hp.pos).mp (mem_range.mp hx_lt)), rfl⟩)
          |>.symm.trans (card_range _)
      exact (card_le_card hsub).trans (hcard_mult ▸ Nat.le_mul_of_pos_left _ (by decide))
  have hterm1 : ((p ^ e : ℕ) : ℝ)⁻¹ * ∑ x ∈ S₁, (∏ i : Fin r,
        |normedLocalExpSum (x : ℤ) (p ^ a i)| * |normedLocalExpSum (x : ℤ) (p ^ b i)|) ≤
      (3 * 27 ^ (2 * r)) * ProdTerm / (p : ℝ) := by
    have hsum_le : ∑ x ∈ S₁, (∏ i : Fin r,
          |normedLocalExpSum (x : ℤ) (p ^ a i)| * |normedLocalExpSum (x : ℤ) (p ^ b i)|) ≤
        ((3 * p ^ (e - 1) : ℕ) : ℝ) * (27 ^ (2 * r) * ProdTerm) := calc
      ∑ x ∈ S₁, _ ≤ ∑ _x ∈ S₁, (27 ^ (2 * r) * ProdTerm) :=
          sum_le_sum fun x _ ↦ hprod_cub (x : ℤ)
      _ = (S₁.card : ℝ) * (27 ^ (2 * r) * ProdTerm) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hcard_dvd) (by positivity)
    calc ((p ^ e : ℕ) : ℝ)⁻¹ * _
        ≤ ((p ^ e : ℕ) : ℝ)⁻¹ * (((3 * p ^ (e - 1) : ℕ) : ℝ) * (27 ^ (2 * r) * ProdTerm)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (3 * 27 ^ (2 * r)) * ProdTerm / (p : ℝ) := by
          have hpe1_ne : ((p ^ (e - 1) : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
          have hp0 : (p : ℝ) ≠ 0 := hp_pos.ne'
          rw [hpe_split]; push_cast; field_simp
  have hterm2_pt : ∀ x ∈ S₂, (∏ i : Fin r, |normedLocalExpSum (x : ℤ) (p ^ a i)| *
        |normedLocalExpSum (x : ℤ) (p ^ b i)|) ≤ (8 : ℝ) ^ (2 * r) := fun x hx ↦ by
    have hndvd := (mem_filter.mp hx).2
    by_cases hbig : ∃ i : Fin r, 2 ≤ a i ∨ 2 ≤ b i
    · obtain ⟨i₀, hi₀⟩ := hbig
      have h0 :
          |normedLocalExpSum (x : ℤ) (p ^ a i₀)| * |normedLocalExpSum (x : ℤ) (p ^ b i₀)| = 0 := by
        rcases hi₀ with ha2 | hb2
        · rw [normedLocalExpSum_prime_pow_eq_zero hp ha2 fun h ↦
            hndvd ((dvd_pow_self (p : ℤ) (by omega)).trans h), abs_zero, zero_mul]
        · rw [normedLocalExpSum_prime_pow_eq_zero hp hb2 fun h ↦
            hndvd ((dvd_pow_self (p : ℤ) (by omega)).trans h), abs_zero, mul_zero]
      rw [prod_eq_zero (mem_univ i₀) h0]; positivity
    · push Not at hbig
      have hsmall (k : ℕ) (hk : k < 2) : |normedLocalExpSum (x : ℤ) (p ^ k)| ≤ 8 := by
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · simp
        · rw [pow_one]
          linarith [abs_normedLocalExpSum_prime_le_of_not_dvd hp hndvd,
            Real.rpow_le_one_of_one_le_of_nonpos
              (by exact_mod_cast hp.pos : (1 : ℝ) ≤ p) (by norm_num : (-1 / 2 : ℝ) ≤ 0)]
      calc ∏ i : Fin r, _ ≤ ∏ _i : Fin r, ((8 : ℝ) * 8) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ mul_le_mul
              (hsmall (a i) (hbig i).1) (hsmall (b i) (hbig i).2) (abs_nonneg _) (by positivity)
        _ = (8 : ℝ) ^ (2 * r) := by rw [prod_const, card_univ, Fintype.card_fin, ← sq, ← pow_mul]
  have hprod_ge_p : (p : ℝ) ≤ ProdTerm := calc
    (p : ℝ) = ((p ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num
      _ ≤ ((p ^ e : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast Nat.pow_le_pow_right hp.pos he) (by norm_num)
      _ = ∏ i : Fin r, ((p ^ a i * p ^ b i : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [Real.finsetProd_rpow _ _ (fun _ _ ↦ Nat.cast_nonneg _), ← Nat.cast_prod]
          congr 2; simp_rw [← pow_add, prod_pow_eq_pow_sum]; rfl
      _ ≤ ProdTerm := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
          le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.one_le_rpow
            (by exact_mod_cast mul_pos (cubefullPart_pos _) (cubefullPart_pos _)) (by norm_num))
  have hterm2 : ((p ^ e : ℕ) : ℝ)⁻¹ * ∑ x ∈ S₂, (∏ i : Fin r,
        |normedLocalExpSum (x : ℤ) (p ^ a i)| * |normedLocalExpSum (x : ℤ) (p ^ b i)|) ≤
      (8 : ℝ) ^ (2 * r) * ProdTerm / (p : ℝ) := by
    have hsum_le : ∑ x ∈ S₂, _ ≤ ((p ^ e : ℕ) : ℝ) * (8 : ℝ) ^ (2 * r) :=
      (sum_le_sum hterm2_pt).trans (by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (card_filter_le _ _).trans_eq (card_range _)) (by positivity))
    calc ((p ^ e : ℕ) : ℝ)⁻¹ * _ ≤ ((p ^ e : ℕ) : ℝ)⁻¹ * (((p ^ e : ℕ) : ℝ) * (8 : ℝ) ^ (2 * r)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (8 : ℝ) ^ (2 * r) := by rw [← mul_assoc, inv_mul_cancel₀ hpe_pos.ne', one_mul]
      _ ≤ (8 : ℝ) ^ (2 * r) * ProdTerm / (p : ℝ) :=
          (le_div_iff₀ hp_pos).mpr (mul_le_mul_of_nonneg_left hprod_ge_p (by positivity))
  rw [← hpart, mul_add]
  calc ((p ^ e : ℕ) : ℝ)⁻¹ * _ + ((p ^ e : ℕ) : ℝ)⁻¹ * _
      ≤ (3 * 27 ^ (2 * r)) * ProdTerm / (p : ℝ) + (8 : ℝ) ^ (2 * r) * ProdTerm / (p : ℝ) :=
        add_le_add hterm1 hterm2
    _ = (3 * 27 ^ (2 * r) + 8 ^ (2 * r)) * ProdTerm / (p : ℝ) := by ring

private lemma exists_pos_const_pow_primeFactors_le {B η : ℝ} (hB : 0 < B) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → B ^ n.primeFactors.card ≤ C * (n : ℝ) ^ η := by
  obtain ⟨k, hk0⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  set m := k + 1
  have hm : B ≤ (2 : ℝ) ^ m :=
    hk0.le.trans (by
      rw [show m = k + 1 from rfl, pow_succ]
      linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k])
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    TauCeti.exists_pos_card_divisors_le_rpow (div_pos hη (Nat.cast_pos.mpr (Nat.succ_pos k)))
  refine ⟨C₀ ^ m, pow_pos hC₀_pos m, fun n hn ↦ ?_⟩
  have h2_div : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
    rw [Nat.card_divisors (by omega), ← prod_const 2]
    exact Finset.prod_le_prod fun p hp ↦ by
      have := Nat.one_le_iff_ne_zero.mpr
        (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
      omega
  calc B ^ n.primeFactors.card ≤ ((2 : ℝ) ^ m) ^ n.primeFactors.card := pow_le_pow_left₀ hB.le hm _
    _ = ((2 ^ n.primeFactors.card : ℕ) : ℝ) ^ m := by
        rw [← pow_mul, mul_comm, pow_mul]; push_cast; rfl
    _ ≤ (n.divisors.card : ℝ) ^ m := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2_div) m
    _ ≤ (C₀ * (n : ℝ) ^ (η / (m : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) (hC₀ n) m
    _ = C₀ ^ m * (n : ℝ) ^ η := by
        rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n), div_mul_cancel₀ _
          (Nat.cast_ne_zero.mpr (Nat.succ_pos k).ne')]

private lemma cubefullPart_eq_prod_primeFactors_subset {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hsub : n.primeFactors ⊆ S) (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, cubefullPart (p ^ n.factorization p) = cubefullPart n := by
  have hprod_eq : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
      ∏ p ∈ T, cubefullPart (p ^ n.factorization p) =
        cubefullPart (∏ p ∈ T, p ^ n.factorization p) := by
    intro T; classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert q U hqU ih =>
      intro hT
      have hq := hT q (mem_insert_self q U); have hU := fun p hp ↦ hT p (mem_insert_of_mem hp)
      have hcop : Nat.Coprime (q ^ n.factorization q) (∏ p ∈ U, p ^ n.factorization p) :=
        Nat.Coprime.pow_left (n.factorization q) (Nat.Coprime.prod_right fun p hp ↦
          ((Nat.coprime_primes hq (hU p hp)).mpr fun heq ↦ hqU (heq ▸ hp)).pow_right _)
      rw [prod_insert hqU, prod_insert hqU, ih hU, cubefullPart_mul hcop]
  rw [hprod_eq S hS, prod_primeFactors_pow_factorization (by omega) hsub hS]

/-- **Lemma 3.7**: complete residue-ring
average bound for $\prod_{i=1}^r |T^\natural_b(m_i) T^\natural_b(n_i)|$ when
$M = \prod_{i=1}^r m_i n_i$ is square-full. -/
theorem avg_abs_prod_normedLocalExpSum_le (r : ℕ) (_hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m n : Fin r → ℕ}, (∀ i, 1 ≤ m i) → (∀ i, 1 ≤ n i) →
      let M := ∏ i : Fin r, m i * n i
      (∀ p ∈ M.primeFactors, 2 ≤ M.factorization p) →
        (M : ℝ)⁻¹ * ∑ b ∈ Finset.range M,
          (∏ i : Fin r, |normedLocalExpSum (b : ℤ) (m i)| * |normedLocalExpSum (b : ℤ) (n i)|) ≤
          C * (∏ i : Fin r,
            ((cubefullPart (m i) * cubefullPart (n i) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
              ((m i * n i : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε)) /
            ((∏ p ∈ M.primeFactors, p : ℕ) : ℝ) := by
  set B : ℝ := 3 * 27 ^ (2 * r) + 8 ^ (2 * r)
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_const_pow_primeFactors_le (by positivity : 0 < B) hε
  refine ⟨C, hC_pos, fun {m n} hm hn hsq ↦ ?_⟩
  set M := ∏ i : Fin r, m i * n i
  have hM_pos : 1 ≤ M := Nat.succ_le_of_lt (Finset.prod_pos fun i _ ↦ mul_pos (hm i) (hn i))
  have hM0 : M ≠ 0 := by omega
  have hS_prime : ∀ p ∈ M.primeFactors, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hm_sub : ∀ i : Fin r, (m i).primeFactors ⊆ M.primeFactors := fun i ↦
    Nat.primeFactors_mono ((dvd_mul_right _ _).trans (dvd_prod_of_mem _ (mem_univ i))) hM0
  have hn_sub : ∀ i : Fin r, (n i).primeFactors ⊆ M.primeFactors := fun i ↦
    Nat.primeFactors_mono ((dvd_mul_left _ _).trans (dvd_prod_of_mem _ (mem_univ i))) hM0
  have hM_eq_prod : (M : ℝ) = ∏ p ∈ M.primeFactors, ((p ^ M.factorization p : ℕ) : ℝ) := by
    rw [← Nat.cast_prod, prod_primeFactors_pow_factorization hM0 Subset.rfl hS_prime]
  change (M : ℝ)⁻¹ * ∑ b ∈ range M, _ ≤ _
  rw [sum_range_abs_prod_normedLocalExpSum_eq_prod_primeFactors hm hn, hM_eq_prod,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  have hprod_le :
      (∏ p ∈ M.primeFactors, ((p ^ M.factorization p : ℕ) : ℝ)⁻¹ *
        ∑ b ∈ range (p ^ M.factorization p), (∏ i : Fin r,
          |normedLocalExpSum (b : ℤ) (p ^ (m i).factorization p)| *
            |normedLocalExpSum (b : ℤ) (p ^ (n i).factorization p)|)) ≤
      ∏ p ∈ M.primeFactors, B * (∏ i : Fin r,
        ((cubefullPart (p ^ (m i).factorization p) *
          cubefullPart (p ^ (n i).factorization p) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
          ((p ^ (m i).factorization p * p ^ (n i).factorization p : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) /
        (p : ℝ) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
    have hstep := avg_prime_pow_abs_prod_normedLocalExpSum_le (hS_prime p hp)
      (fun i ↦ (m i).factorization p) (fun i ↦ (n i).factorization p)
      (by rw [← factorization_prod_mul hm hn p]; exact hsq p hp)
    rwa [← factorization_prod_mul hm hn p] at hstep
  have hprod_rhs :
      (∏ p ∈ M.primeFactors, B * (∏ i : Fin r,
        ((cubefullPart (p ^ (m i).factorization p) *
          cubefullPart (p ^ (n i).factorization p) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
          ((p ^ (m i).factorization p * p ^ (n i).factorization p : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) /
        (p : ℝ)) =
      B ^ M.primeFactors.card * (∏ i : Fin r,
        ((cubefullPart (m i) * cubefullPart (n i) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
          ((m i * n i : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) / ((∏ p ∈ M.primeFactors, p : ℕ) : ℝ) := by
    simp_rw [div_eq_mul_inv, mul_assoc]
    rw [prod_mul_distrib, prod_const, prod_mul_distrib, Finset.prod_comm]
    congr 2
    · refine prod_congr rfl fun i _ ↦ ?_
      rw [prod_mul_distrib, Real.finsetProd_rpow _ _ (fun _ _ ↦ Nat.cast_nonneg _),
        Real.finsetProd_rpow _ _ (fun _ _ ↦ Nat.cast_nonneg _), ← Nat.cast_prod, ← Nat.cast_prod,
        prod_mul_distrib, prod_mul_distrib,
        cubefullPart_eq_prod_primeFactors_subset (hm i) (hm_sub i) hS_prime,
        cubefullPart_eq_prod_primeFactors_subset (hn i) (hn_sub i) hS_prime,
        prod_primeFactors_pow_factorization (by have := hm i; omega) (hm_sub i) hS_prime,
        prod_primeFactors_pow_factorization (by have := hn i; omega) (hn_sub i) hS_prime]
    · rw [Finset.prod_inv_distrib, Nat.cast_prod]
  have hrad_pos : (0 : ℝ) < ((∏ p ∈ M.primeFactors, p : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun p hp ↦ (hS_prime p hp).pos)
  have hB_le := hC M hM_pos
  rw [show (M : ℝ) ^ ε = ∏ i : Fin r, ((m i * n i : ℕ) : ℝ) ^ ε by
    dsimp only [M]
    rw [Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun _ _ ↦ Nat.cast_nonneg _)]] at hB_le
  refine hprod_le.trans (hprod_rhs ▸ (div_le_div_iff_of_pos_right hrad_pos).mpr ?_)
  calc B ^ M.primeFactors.card * (∏ i : Fin r,
        ((cubefullPart (m i) * cubefullPart (n i) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
          ((m i * n i : ℕ) : ℝ) ^ ((1 : ℝ) / 2))
      ≤ (C * ∏ i : Fin r, ((m i * n i : ℕ) : ℝ) ^ ε) * (∏ i : Fin r,
          ((cubefullPart (m i) * cubefullPart (n i) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
            ((m i * n i : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hB_le (by positivity)
    _ = C * ∏ i : Fin r, ((cubefullPart (m i) * cubefullPart (n i) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
          ((m i * n i : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
        rw [mul_assoc, ← prod_mul_distrib]; congr 1
        refine prod_congr rfl fun i _ ↦ ?_
        rw [Real.rpow_add (Nat.cast_pos.mpr (mul_pos (hm i) (hn i)))]; ring

private lemma exists_pos_card_radicalSmoothIcc_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R H : ℕ, 1 ≤ R → 1 ≤ H →
      ((Nat.radicalSmoothIcc R H).card : ℝ) ≤ C * (R : ℝ) ^ ε * (H : ℝ) ^ ε := by
  set P₀ : ℕ := max 2 ⌈(2 : ℝ) ^ ε⁻¹⌉₊
  have h2_pos : 0 < 1 - (2 : ℝ) ^ (-ε) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -ε < 0)]
  have hinv_ge1 : 1 ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ :=
    (one_le_inv₀ h2_pos).mpr (by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-ε)])
  refine ⟨((1 - (2 : ℝ) ^ (-ε))⁻¹) ^ P₀, pow_pos (by positivity) P₀, fun R H hR hH ↦ ?_⟩
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hcard_le : ((Nat.radicalSmoothIcc R H).card : ℝ) ≤
      (H : ℝ) ^ ε * ∑ e ∈ Nat.radicalSmoothIcc R H, (e : ℝ) ^ (-ε) := by
    rw [mul_sum]; calc ((Nat.radicalSmoothIcc R H).card : ℝ)
        = ∑ _e ∈ Nat.radicalSmoothIcc R H, (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun e he ↦ by
          obtain ⟨⟨he1, heH⟩, _⟩ := Nat.mem_radicalSmoothIcc.mp he
          calc (1 : ℝ) = (H : ℝ) ^ ε * (H : ℝ) ^ (-ε) := by
                rw [← Real.rpow_add hH_pos, add_neg_cancel, Real.rpow_zero]
            _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
                (Nat.cast_pos.mpr he1) (by exact_mod_cast heH) (by linarith))
                (Real.rpow_nonneg hH_pos.le _)
  have hinv_nn : ∀ p ∈ R.primeFactors, 0 ≤ (1 - (p : ℝ) ^ (-ε))⁻¹ := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have := Real.rpow_lt_one_of_one_lt_of_neg (by linarith : (1 : ℝ) < p) (by linarith : -ε < 0)
    exact inv_nonneg.mpr (by linarith)
  have hS₁_le : ∏ p ∈ R.primeFactors.filter (· ≤ P₀), (1 - (p : ℝ) ^ (-ε))⁻¹ ≤
      ((1 - (2 : ℝ) ^ (-ε))⁻¹) ^ P₀ := calc
    ∏ p ∈ R.primeFactors.filter (· ≤ P₀), (1 - (p : ℝ) ^ (-ε))⁻¹
        ≤ ∏ _p ∈ R.primeFactors.filter (· ≤ P₀), (1 - (2 : ℝ) ^ (-ε))⁻¹ :=
          Finset.prod_le_prod₀ (fun p hp ↦ hinv_nn p (mem_filter.mp hp).1) fun p hp ↦
            inv_anti₀ h2_pos (by
              have hp2 : (2 : ℝ) ≤ p := by
                exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
              linarith [Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith : -ε ≤ 0)])
    _ = ((1 - (2 : ℝ) ^ (-ε))⁻¹) ^ (R.primeFactors.filter (· ≤ P₀)).card := prod_const _
    _ ≤ ((1 - (2 : ℝ) ^ (-ε))⁻¹) ^ P₀ := pow_le_pow_right₀ hinv_ge1 <| (card_le_card fun p hp ↦
        mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos,
          (mem_filter.mp hp).2⟩).trans (by simp)
  have hS₂_le : ∏ p ∈ R.primeFactors.filter (fun p ↦ ¬ p ≤ P₀), (1 - (p : ℝ) ^ (-ε))⁻¹ ≤
      (R : ℝ) ^ ε := calc
    ∏ p ∈ R.primeFactors.filter (fun p ↦ ¬ p ≤ P₀), (1 - (p : ℝ) ^ (-ε))⁻¹
        ≤ ∏ p ∈ R.primeFactors.filter (fun p ↦ ¬ p ≤ P₀), (p : ℝ) ^ ε :=
          Finset.prod_le_prod₀ (fun p hp ↦ hinv_nn p (mem_filter.mp hp).1) fun p hp ↦ by
            have hp_gt : (2 : ℝ) ^ ε⁻¹ ≤ (p : ℝ) := (Nat.le_ceil _).trans
              ((Nat.cast_le (α := ℝ)).mpr ((le_max_right 2 ⌈(2 : ℝ) ^ ε⁻¹⌉₊).trans
                (Nat.le_of_not_le (mem_filter.mp hp).2)))
            have h2_le_p : 2 ≤ (p : ℝ) ^ ε := by
              calc (2 : ℝ) = ((2 : ℝ) ^ ε⁻¹) ^ ε := by
                    rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hε.ne', Real.rpow_one]
                _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hp_gt hε.le
            have hp_pos : (0 : ℝ) < p := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
            have hp_neg_le : (p : ℝ) ^ (-ε) ≤ 1 / 2 := by
              rw [Real.rpow_neg hp_pos.le, one_div]; exact inv_anti₀ (by norm_num) h2_le_p
            exact ((inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)).trans h2_le_p
    _ = ((∏ p ∈ R.primeFactors.filter (fun p ↦ ¬ p ≤ P₀), p : ℕ) : ℝ) ^ ε := by
        rw [Nat.cast_prod, Real.finsetProd_rpow _ _ (fun _ _ ↦ Nat.cast_nonneg _)]
    _ ≤ (R : ℝ) ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.cast_le (α := ℝ)).mpr
        (Nat.le_of_dvd hR ((Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
          (Nat.prod_primeFactors_dvd R)))) hε.le
  calc ((Nat.radicalSmoothIcc R H).card : ℝ)
      ≤ (H : ℝ) ^ ε * ∑ e ∈ Nat.radicalSmoothIcc R H, (e : ℝ) ^ (-ε) := hcard_le
    _ ≤ (H : ℝ) ^ ε * ∏ p ∈ R.primeFactors, (1 - (p : ℝ) ^ (-ε))⁻¹ :=
        mul_le_mul_of_nonneg_left (Nat.sum_radicalSmoothIcc_rpow_neg_le_prod_inv_one_sub hR H hε)
          (Real.rpow_nonneg hH_pos.le _)
    _ = (H : ℝ) ^ ε * ((∏ p ∈ R.primeFactors.filter (· ≤ P₀), (1 - (p : ℝ) ^ (-ε))⁻¹) *
          (∏ p ∈ R.primeFactors.filter (fun p ↦ ¬ p ≤ P₀), (1 - (p : ℝ) ^ (-ε))⁻¹)) := by
        rw [Finset.prod_filter_mul_prod_filter_not]
    _ ≤ (H : ℝ) ^ ε * (((1 - (2 : ℝ) ^ (-ε))⁻¹) ^ P₀ * (R : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hS₁_le hS₂_le
          (Finset.prod_nonneg fun p hp ↦ hinv_nn p (mem_filter.mp hp).1) (by positivity))
          (Real.rpow_nonneg hH_pos.le _)
    _ = ((1 - (2 : ℝ) ^ (-ε))⁻¹) ^ P₀ * (R : ℝ) ^ ε * (H : ℝ) ^ ε := by ring

private lemma sum_abs_sum_pow_le {ι α : Type*} (T : Finset ι) (S : Finset α)
    (f : ι → α → ℝ) {p : ℕ} (hp : 1 ≤ p) {B : ι → ℝ} (hB_nonneg : ∀ t ∈ T, 0 ≤ B t)
    (hB : ∀ t ∈ T, ∑ a ∈ S, |f t a| ^ p ≤ (B t) ^ p) :
    ∑ a ∈ S, |∑ t ∈ T, f t a| ^ p ≤ (∑ t ∈ T, B t) ^ p := by
  have hp_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hmink : ∀ (U : Finset ι), (∀ t ∈ U, 0 ≤ B t) → (∀ t ∈ U, ∑ a ∈ S, |f t a| ^ p ≤ (B t) ^ p) →
      (∑ a ∈ S, (∑ t ∈ U, |f t a|) ^ (p : ℝ)) ^ (1 / (p : ℝ)) ≤ ∑ t ∈ U, B t := by
    intro U; classical
    induction U using Finset.induction_on with
    | empty => intro _ _; simp [show p ≠ 0 by omega, hp_pos.ne']
    | insert t V htV ih =>
      intro hV_nn hV_bound; simp_rw [sum_insert htV]
      have hadd := Real.Lp_add_le_of_nonneg (s := S) (f := fun a ↦ |f t a|)
        (g := fun a ↦ ∑ u ∈ V, |f u a|) hp_real (fun _ _ ↦ abs_nonneg _)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
      have ht_rpow : (∑ a ∈ S, |f t a| ^ (p : ℝ)) ^ (1 / (p : ℝ)) ≤ B t := by
        have h1 : ∑ a ∈ S, |f t a| ^ (p : ℝ) ≤ (B t) ^ (p : ℝ) := by
          simpa only [Real.rpow_natCast] using hV_bound t (mem_insert_self t V)
        calc (∑ a ∈ S, |f t a| ^ (p : ℝ)) ^ (1 / (p : ℝ))
            ≤ ((B t) ^ (p : ℝ)) ^ (1 / (p : ℝ)) :=
              Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ by positivity) h1 (by positivity)
          _ = B t := by
              rw [← Real.rpow_mul (hV_nn t (mem_insert_self t V)),
                mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      exact hadd.trans (add_le_add ht_rpow (ih (fun u hu ↦ hV_nn u (mem_insert_of_mem hu))
        (fun u hu ↦ hV_bound u (mem_insert_of_mem hu))))
  have h2 : ∑ a ∈ S, (∑ t ∈ T, |f t a|) ^ (p : ℝ) ≤ (∑ t ∈ T, B t) ^ (p : ℝ) := calc
    ∑ a ∈ S, (∑ t ∈ T, |f t a|) ^ (p : ℝ)
        = ((∑ a ∈ S, (∑ t ∈ T, |f t a|) ^ (p : ℝ)) ^ (1 / (p : ℝ))) ^ (p : ℝ) := by
          rw [← Real.rpow_mul (sum_nonneg fun _ _ ↦ by positivity),
            one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ (∑ t ∈ T, B t) ^ (p : ℝ) := Real.rpow_le_rpow
          (Real.rpow_nonneg (sum_nonneg fun _ _ ↦ by positivity) _) (hmink T hB_nonneg hB) hp_pos.le
  simp_rw [Real.rpow_natCast] at h2
  exact (sum_le_sum fun a _ ↦ pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) p).trans h2

/-! ### 2. Restricted $2j$-th Moments for General Bilinear Convolutions (Lemma 3.8) -/

/-- **Lemma 3.8**:
restricted $2j$-th moment bound for general bilinear convolutions over $[-A, A] \cap \mathcal{S}(D)$
when $A \ge (K_1 K_2)^{3j}$. -/
theorem restricted_moment_general_convolution (j : ℕ) (hj : 1 ≤ j) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A K₁ K₂ D : ℕ}, 1 ≤ A → 1 ≤ K₁ → 1 ≤ K₂ → 1 ≤ D →
      (K₁ * K₂) ^ (3 * j) ≤ A → ∀ (β : ℕ → ℕ → ℝ) (B : ℝ),
        (∀ m n, (m ∉ Finset.Ico K₁ (2 * K₁) ∨ n ∉ Finset.Ico K₂ (2 * K₂)) → β m n = 0) →
        (∀ m n, |β m n| ≤ B) →
        (∑ a ∈ (Finset.Icc (-(A : ℤ)) A).filter (fun a ↦ a ≠ 0 ∧ squarefullPart a.natAbs ≤ D),
          |∑ m ∈ Finset.Ico K₁ (2 * K₁),
            ∑ n ∈ (Finset.Ico K₂ (2 * K₂)).filter Squarefree,
              β m n * normedLocalExpSum a m * normedLocalExpSum a n| ^ (2 * j)) ≤
          C * (A : ℝ) * (min (K₁ : ℝ) ((D : ℝ) ^ ((3 : ℝ) / 2))) ^ j *
            ((K₁ * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + ε) * B ^ (2 * j) := by
  classical
  set r : ℕ := 2 * j
  have hr : 1 ≤ r := by omega
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
  have hdenom_pos : (0 : ℝ) < 4 * (j : ℝ) + 8 * (j : ℝ) ^ 2 := by positivity
  set ε' : ℝ := ε / (4 * (j : ℝ) + 8 * (j : ℝ) ^ 2)
  have hε' : 0 < ε' := div_pos hε hdenom_pos
  obtain ⟨C_avg, hC_avg, havg⟩ := avg_abs_prod_normedLocalExpSum_le r hr hε'
  obtain ⟨C_rad, hC_rad, hrad⟩ := exists_pos_card_radicalSmoothIcc_le hε'
  obtain ⟨φ, hφc, _, htsupp, hφnn, _, hφ1, hint_ge, hint_le, hderiv⟩ :=
    Fourier.exists_smooth_unit_plateau
  obtain ⟨C_der, hC_der, hder⟩ := hderiv (8 * j)
  have hsumm : Summable fun R : ℕ ↦ (R : ℝ) ^ (-1 - 4 * (j : ℝ) * ε') :=
    Real.summable_nat_rpow.mpr (by linarith [mul_pos hj_pos hε'])
  set C_zeta : ℝ := ∑' R : ℕ, (R : ℝ) ^ (-1 - 4 * (j : ℝ) * ε')
  have hC_zeta : 0 ≤ C_zeta := tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  set C_pois : ℝ := 4 * 2 ^ (8 * j) * C_der * (2 * 2)
  set C_main : ℝ := 4 * C_avg * (27 : ℝ) ^ j * (4 : ℝ) ^ ((j : ℝ) + 2 * (j : ℝ) * ε') *
    C_rad ^ (4 * j) * (4 : ℝ) ^ (2 * (j : ℝ) * ε') * C_zeta * (4 : ℝ) ^ (8 * (j : ℝ) ^ 2 * ε')
  set C_err : ℝ := C_pois * (4 : ℝ) ^ (16 * j ^ 2 + 4 * j)
  refine ⟨C_main + C_err + 1, by positivity, fun {A K₁ K₂ D} hA hK₁ hK₂ hD hAK β B _ hB ↦ ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hA_pos : (0 : ℝ) < A := by exact_mod_cast hA
  set K : ℕ := K₁ * K₂
  have hK_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.mul_pos hK₁ hK₂
  have hK_rpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hmin_ge1 : 1 ≤ min (K₁ : ℝ) ((D : ℝ) ^ ((3 : ℝ) / 2)) :=
    le_min (by exact_mod_cast hK₁) (Real.one_le_rpow (by exact_mod_cast hD) (by norm_num))
  set I₁ : Finset ℕ := (Ico K₁ (2 * K₁)).filter
    fun m ↦ (cubefullPart m : ℝ) ≤ 27 * (D : ℝ) ^ ((3 : ℝ) / 2)
  set I₂ : Finset ℕ := (Ico K₂ (2 * K₂)).filter Squarefree
  set S_D : Finset ℤ := (Icc (-(A : ℤ)) A).filter fun a ↦ a ≠ 0 ∧ squarefullPart a.natAbs ≤ D
  have hPQ : ∀ a ∈ S_D,
      (∑ m ∈ Ico K₁ (2 * K₁),
        ∑ n ∈ I₂, β m n * normedLocalExpSum a m * normedLocalExpSum a n) =
      ∑ m ∈ I₁, ∑ n ∈ I₂, β m n * normedLocalExpSum a m * normedLocalExpSum a n := fun a ha ↦ by
    have ha_mem : a ∈ nearlySquarefreeSet (D : ℝ) :=
      mem_nearlySquarefreeSet_iff.mpr
        ⟨(mem_filter.mp ha).2.1, by exact_mod_cast (mem_filter.mp ha).2.2⟩
    refine (Finset.sum_subset (filter_subset _ _) fun m hm hm_not ↦ ?_).symm
    have hloc : localExpSum a m = 0 := by
      by_contra hne
      exact hm_not (mem_filter.mpr ⟨hm, (mem_nearlyCubefullSet_iff.mp
        (mem_nearlyCubefullSet_of_localExpSum_ne_zero
          hD (hK₁.trans (mem_Ico.mp hm).1) ha_mem hne)).2⟩)
    exact sum_eq_zero fun n _ ↦ by simp [normedLocalExpSum_def, hloc]
  set Q : ℤ → ℝ := fun a ↦
    ∑ m ∈ I₁, ∑ n ∈ I₂, β m n * normedLocalExpSum a m * normedLocalExpSum a n
  have hstep1 : (∑ a ∈ S_D, |∑ m ∈ Ico K₁ (2 * K₁),
        ∑ n ∈ I₂, β m n * normedLocalExpSum a m * normedLocalExpSum a n| ^ r) ≤
      ∑ a ∈ Icc (-(2 * A : ℤ)) (2 * A), φ ((a : ℝ) / A) * Q a ^ r := calc
    ∑ a ∈ S_D, _ = ∑ a ∈ S_D, Q a ^ r :=
        sum_congr rfl fun a ha ↦ by rw [hPQ a ha, (even_two.mul_right j).pow_abs]
    _ ≤ ∑ a ∈ Icc (-(A : ℤ)) A, Q a ^ r :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ ↦
          (even_two.mul_right j).pow_nonneg (Q a)
    _ = ∑ a ∈ Icc (-(A : ℤ)) A, φ ((a : ℝ) / A) * Q a ^ r := sum_congr rfl fun a ha ↦ by
        have ha1 : -(A : ℝ) ≤ (a : ℝ) := by exact_mod_cast (mem_Icc.mp ha).1
        have ha2 : (a : ℝ) ≤ (A : ℝ) := by exact_mod_cast (mem_Icc.mp ha).2
        rw [hφ1 _ ⟨(le_div_iff₀ hA_pos).mpr (by linarith), (div_le_iff₀ hA_pos).mpr (by linarith)⟩,
          one_mul]
    _ ≤ ∑ a ∈ Icc (-(2 * A : ℤ)) (2 * A), φ ((a : ℝ) / A) * Q a ^ r :=
        sum_le_sum_of_subset_of_nonneg (fun a ha ↦
          mem_Icc.mpr ⟨by have := (mem_Icc.mp ha).1; omega, by have := (mem_Icc.mp ha).2; omega⟩)
          fun a _ _ ↦ mul_nonneg (hφnn _) ((even_two.mul_right j).pow_nonneg (Q a))
  set P : Finset (Fin r → ℕ × ℕ) := Fintype.piFinset fun _ : Fin r ↦ I₁ ×ˢ I₂
  have hP_card : P.card ≤ K ^ r := by
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, card_product]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul
      ((card_filter_le _ _).trans (by simp [Nat.card_Ico]; omega))
      ((card_filter_le _ _).trans (by simp [Nat.card_Ico]; omega))) r
  have hQ_expand : ∀ a : ℤ, Q a ^ r = ∑ p ∈ P, (∏ i : Fin r, β (p i).1 (p i).2) *
      ∏ i : Fin r, normedLocalExpSum a (p i).1 * normedLocalExpSum a (p i).2 := fun a ↦ by
    dsimp only [Q]; simp_rw [← sum_product']; rw [Finset.sum_pow']
    exact sum_congr rfl fun p _ ↦ by simp_rw [mul_assoc, prod_mul_distrib]
  have hswap : (∑ a ∈ Icc (-(2 * A : ℤ)) (2 * A), φ ((a : ℝ) / A) * Q a ^ r) =
      ∑ p ∈ P, (∏ i : Fin r, β (p i).1 (p i).2) * ∑ a ∈ Icc (-(2 * A : ℤ)) (2 * A),
        φ ((a : ℝ) / A) *
          ∏ i : Fin r, normedLocalExpSum a (p i).1 * normedLocalExpSum a (p i).2 := by
    simp_rw [hQ_expand, mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun p _ ↦ ?_
    exact sum_congr rfl fun a _ ↦ by ring
  set Iφ : ℝ := ∫ y, φ y
  have hIφ_nn : 0 ≤ Iφ := by linarith
  have hp_bd : ∀ {p : Fin r → ℕ × ℕ}, p ∈ P → ∀ i : Fin r,
      (p i).1 ∈ Ico K₁ (2 * K₁) ∧ (p i).2 ∈ Ico K₂ (2 * K₂) ∧
        (cubefullPart (p i).1 : ℝ) ≤ 27 * (D : ℝ) ^ ((3 : ℝ) / 2) ∧ Squarefree (p i).2 := by
    intro p hp i
    obtain ⟨h1, h2⟩ := mem_product.mp (Fintype.mem_piFinset.mp hp i)
    exact ⟨(mem_filter.mp h1).1, (mem_filter.mp h2).1, (mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
  have hmain_bound : (∑ p ∈ P, (∏ i : Fin r, β (p i).1 (p i).2) *
        ∑ a ∈ Icc (-(2 * A : ℤ)) (2 * A), φ ((a : ℝ) / A) *
          ∏ i : Fin r, normedLocalExpSum a (p i).1 * normedLocalExpSum a (p i).2) ≤
      (∑ p ∈ P, B ^ r * ((A : ℝ) * Iφ) *
        |((∏ i : Fin r, (p i).1 * (p i).2 : ℕ) : ℝ)⁻¹ *
          ∑ b ∈ range (∏ i : Fin r, (p i).1 * (p i).2), ∏ i : Fin r,
            normedLocalExpSum (b : ℤ) (p i).1 * normedLocalExpSum (b : ℤ) (p i).2|) +
      ∑ p ∈ P, B ^ r * ((∏ i : Fin r, (p i).1 * (p i).2 : ℕ) : ℝ) ^ 3 *
        (C_pois * (((∏ i : Fin r, (p i).1 * (p i).2 : ℕ) : ℝ) / A) ^ (8 * j - 1)) := by
    rw [← sum_add_distrib]; refine sum_le_sum fun p hp ↦ ?_
    have hm1 (i : Fin r) : 1 ≤ (p i).1 := hK₁.trans (mem_Ico.mp (hp_bd hp i).1).1
    have hn1 (i : Fin r) : 1 ≤ (p i).2 := hK₂.trans (mem_Ico.mp (hp_bd hp i).2.1).1
    set M : ℕ := ∏ i : Fin r, (p i).1 * (p i).2
    have hM_pos : 1 ≤ M := Nat.succ_le_of_lt (Finset.prod_pos fun i _ ↦ mul_pos (hm1 i) (hn1 i))
    let g (a : ℤ) : ℕ := (a % (M : ℤ)).toNat
    have hg_maps : ∀ a ∈ Icc (-(2 * A : ℤ)) (2 * A), g a ∈ range M := fun a _ ↦
      mem_range.mpr (Int.ofNat_lt.mp (by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))]
        exact Int.emod_lt_of_pos a (by omega)))
    have hg_fiber : ∀ b ∈ range M, (Icc (-(2 * A : ℤ)) (2 * A)).filter (fun a ↦ g a = b) =
        (Icc (-(2 * A : ℤ)) (2 * A)).filter (· ≡ (b : ℤ) [ZMOD M]) := fun b hb ↦ by
      have hbm : (b : ℤ) % (M : ℤ) = b :=
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast mem_range.mp hb)
      ext a; rw [mem_filter, mem_filter]; dsimp only [g]; rw [Int.ModEq]
      refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [hbm, ← h, Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))]
      · rw [hbm] at h; rw [h, Int.toNat_natCast]
    set w : ℕ → ℝ := fun b ↦
      ∑ a ∈ (Icc (-(2 * A : ℤ)) (2 * A)).filter (· ≡ (b : ℤ) [ZMOD M]), φ ((a : ℝ) / A)
    let T (b : ℤ) : ℝ := ∏ i : Fin r, normedLocalExpSum b (p i).1 * normedLocalExpSum b (p i).2
    have hsplit_b : (∑ a ∈ Icc (-(2 * A : ℤ)) (2 * A), φ ((a : ℝ) / A) * T a) =
        ((A : ℝ) * Iφ * ((M : ℝ)⁻¹ * ∑ b ∈ range M, T (b : ℤ))) +
        ∑ b ∈ range M, (w b - ((A : ℝ) / M) * Iφ) * T (b : ℤ) := by
      rw [← sum_fiberwise_of_maps_to hg_maps]
      have hfb : ∑ b ∈ range M, ∑ a ∈ (Icc (-(2 * A : ℤ)) (2 * A)).filter (fun a ↦ g a = b),
            φ ((a : ℝ) / A) * T a = ∑ b ∈ range M, w b * T (b : ℤ) := by
        refine sum_congr rfl fun b hb ↦ ?_; rw [hg_fiber b hb, sum_mul]
        refine sum_congr rfl fun a ha ↦ ?_; congr 1; refine prod_congr rfl fun i _ ↦ ?_
        have hd₁ : ((p i).1 : ℤ) ∣ M :=
          Int.natCast_dvd_natCast.mpr ((dvd_mul_right _ _).trans (dvd_prod_of_mem _ (mem_univ i)))
        have hd₂ : ((p i).2 : ℤ) ∣ M :=
          Int.natCast_dvd_natCast.mpr ((dvd_mul_left _ _).trans (dvd_prod_of_mem _ (mem_univ i)))
        rw [normedLocalExpSum_congr ((mem_filter.mp ha).2.of_dvd hd₁),
          normedLocalExpSum_congr ((mem_filter.mp ha).2.of_dvd hd₂)]
      rw [hfb]; simp_rw [show ∀ b : ℕ, w b * T (b : ℤ) =
        ((A : ℝ) / M) * Iφ * T (b : ℤ) + (w b - ((A : ℝ) / M) * Iφ) * T (b : ℤ) from fun _ ↦ by
          ring, sum_add_distrib, ← mul_sum]; ring
    have hbeta : |∏ i : Fin r, β (p i).1 (p i).2| ≤ B ^ r := by
      rw [abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hB _ _).trans_eq
        (by rw [prod_const, card_univ, Fintype.card_fin])
    have hT_bd (b : ℤ) : |T b| ≤ (M : ℝ) ^ 2 := by
      dsimp only [T]; rw [abs_prod]; simp_rw [abs_mul]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
        mul_le_mul (abs_normedLocalExpSum_le _ _) (abs_normedLocalExpSum_le _ _)
          (abs_nonneg _) (by positivity)).trans_eq (by
        dsimp only [M]; rw [Nat.cast_prod, ← Finset.prod_pow]
        exact prod_congr rfl fun i _ ↦ by push_cast; ring)
    have hw_bd (b : ℕ) : |w b - ((A : ℝ) / M) * Iφ| ≤ C_pois * ((M : ℝ) / A) ^ (8 * j - 1) := by
      have h := Fourier.abs_sum_filter_modEq_sub_integral_le hφc two_pos htsupp
        (by omega : 2 ≤ 8 * j) hder hA_pos hM_pos (b : ℤ)
        (show (2 : ℝ) * (A : ℝ) ≤ ((2 * A : ℕ) : ℝ) by push_cast; rfl)
      rwa [show -((2 * A : ℕ) : ℤ) = -(2 * A : ℤ) by omega,
        show ((2 * A : ℕ) : ℤ) = (2 * A : ℤ) by omega] at h
    have herr_sum :
        |∑ b ∈ range M, (w b - ((A : ℝ) / M) * Iφ) * T (b : ℤ)| ≤
          (M : ℝ) ^ 3 * (C_pois * ((M : ℝ) / A) ^ (8 * j - 1)) := by
      calc |∑ b ∈ range M, (w b - ((A : ℝ) / M) * Iφ) * T (b : ℤ)|
          ≤ ∑ b ∈ range M, |(w b - ((A : ℝ) / M) * Iφ) * T (b : ℤ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b ∈ range M, (C_pois * ((M : ℝ) / A) ^ (8 * j - 1)) * (M : ℝ) ^ 2 :=
            sum_le_sum fun b _ ↦ by
              rw [abs_mul]; exact mul_le_mul (hw_bd b) (hT_bd _) (abs_nonneg _) (by positivity)
        _ = (M : ℝ) ^ 3 * (C_pois * ((M : ℝ) / A) ^ (8 * j - 1)) := by
            rw [sum_const, card_range, nsmul_eq_mul]; ring
    change (∏ i : Fin r, β (p i).1 (p i).2) *
        (∑ a ∈ Icc (-(2 * A : ℤ)) (2 * A), φ ((a : ℝ) / A) * T a) ≤
      B ^ r * ((A : ℝ) * Iφ) * |(M : ℝ)⁻¹ * ∑ b ∈ range M, T (b : ℤ)| +
        B ^ r * (M : ℝ) ^ 3 * (C_pois * ((M : ℝ) / A) ^ (8 * j - 1))
    rw [hsplit_b, mul_add]
    refine (le_abs_self _).trans ((abs_add_le _ _).trans (add_le_add ?_ ?_))
    · rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hA_pos.le hIφ_nn), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbeta (by positivity))
        (abs_nonneg _)
    · rw [abs_mul]
      exact (mul_le_mul hbeta herr_sum (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have herr_total : (∑ p ∈ P, B ^ r * ((∏ i : Fin r, (p i).1 * (p i).2 : ℕ) : ℝ) ^ 3 *
        (C_pois * (((∏ i : Fin r, (p i).1 * (p i).2 : ℕ) : ℝ) / A) ^ (8 * j - 1))) ≤
      C_err * (A : ℝ) * (min (K₁ : ℝ) ((D : ℝ) ^ ((3 : ℝ) / 2))) ^ j *
        (K : ℝ) ^ ((j : ℝ) + ε) * B ^ r := by
    have hpt : ∀ p ∈ P, B ^ r * ((∏ i : Fin r, (p i).1 * (p i).2 : ℕ) : ℝ) ^ 3 *
          (C_pois * (((∏ i : Fin r, (p i).1 * (p i).2 : ℕ) : ℝ) / A) ^ (8 * j - 1)) ≤
        C_pois * B ^ r * (A : ℝ) *
          ((4 * K : ℝ) ^ (r * (8 * j + 2)) / (A : ℝ) ^ (8 * j)) := fun p hp ↦ by
      set M_r : ℝ := ((∏ i : Fin r, (p i).1 * (p i).2 : ℕ) : ℝ)
      have hM_le : M_r ≤ (4 * K : ℝ) ^ r := by
        dsimp only [M_r]; rw [Nat.cast_prod]; simp_rw [Nat.cast_mul]
        calc ∏ i : Fin r, ((p i).1 : ℝ) * ((p i).2 : ℝ)
            ≤ ∏ _i : Fin r, ((2 * K₁ : ℝ) * (2 * K₂ : ℝ)) := Finset.prod_le_prod₀
                (fun _ _ ↦ by positivity) fun i _ ↦ mul_le_mul
                  (by exact_mod_cast (mem_Ico.mp (hp_bd hp i).1).2.le)
                  (by exact_mod_cast (mem_Ico.mp (hp_bd hp i).2.1).2.le)
                  (Nat.cast_nonneg _) (by positivity)
          _ = (4 * K : ℝ) ^ r := by
              rw [prod_const, card_univ, Fintype.card_fin]; push_cast [K]; ring
      have hpow_le : M_r ^ (8 * j + 2) ≤ (4 * K : ℝ) ^ (r * (8 * j + 2)) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le _).trans_eq (by rw [← pow_mul])
      calc B ^ r * M_r ^ 3 * (C_pois * (M_r / A) ^ (8 * j - 1))
          = C_pois * B ^ r * (A : ℝ) * (M_r ^ (8 * j + 2) / (A : ℝ) ^ (8 * j)) := by
            rw [div_pow, show 8 * j + 2 = 3 + (8 * j - 1) by omega,
              show 8 * j = (8 * j - 1) + 1 by omega, pow_add, pow_add, pow_one]
            field_simp
            rw [show 8 * j - 1 + 1 - 1 = 8 * j - 1 by omega]
        _ ≤ _ := by gcongr
    have hK_pow_le : (K : ℝ) ^ (r + r * (8 * j + 2)) ≤ (A : ℝ) ^ (8 * j) := calc
      (K : ℝ) ^ (r + r * (8 * j + 2)) ≤ (K : ℝ) ^ (3 * j * (8 * j)) := pow_le_pow_right₀ hK_real
        (by have : r + r * (8 * j + 2) = 16 * j ^ 2 + 6 * j := by dsimp [r]; ring
            nlinarith [hj])
      _ = ((K ^ (3 * j) : ℕ) : ℝ) ^ (8 * j) := by rw [pow_mul, ← Nat.cast_pow]
      _ ≤ (A : ℝ) ^ (8 * j) := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hAK) _
    have hKA : (K : ℝ) ^ r * ((4 * K : ℝ) ^ (r * (8 * j + 2)) / (A : ℝ) ^ (8 * j)) ≤
        (4 : ℝ) ^ (16 * j ^ 2 + 4 * j) := by
      rw [show (K : ℝ) ^ r * ((4 * K : ℝ) ^ (r * (8 * j + 2)) / (A : ℝ) ^ (8 * j)) =
          (4 : ℝ) ^ (r * (8 * j + 2)) * ((K : ℝ) ^ (r + r * (8 * j + 2)) / (A : ℝ) ^ (8 * j)) by
        rw [mul_pow, pow_add]; ring]
      exact (mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hK_pow_le)
        (by positivity)).trans_eq (by
          rw [mul_one, show r * (8 * j + 2) = 16 * j ^ 2 + 4 * j by dsimp [r]; ring])
    have hge1 : 1 ≤ (min (K₁ : ℝ) ((D : ℝ) ^ ((3 : ℝ) / 2))) ^ j * (K : ℝ) ^ ((j : ℝ) + ε) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hmin_ge1)
        (Real.one_le_rpow hK_real (by positivity))
    calc ∑ p ∈ P, _ ≤ (P.card : ℝ) * (C_pois * B ^ r * (A : ℝ) *
            ((4 * K : ℝ) ^ (r * (8 * j + 2)) / (A : ℝ) ^ (8 * j))) := by
          simpa [sum_const, nsmul_eq_mul] using sum_le_sum hpt
      _ ≤ (K : ℝ) ^ r * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hP_card) (by positivity)
      _ ≤ C_err * (A : ℝ) * B ^ r := by
          rw [show (K : ℝ) ^ r * (C_pois * B ^ r * (A : ℝ) *
              ((4 * K : ℝ) ^ (r * (8 * j + 2)) / (A : ℝ) ^ (8 * j))) = C_pois * B ^ r * (A : ℝ) *
              ((K : ℝ) ^ r * ((4 * K : ℝ) ^ (r * (8 * j + 2)) / (A : ℝ) ^ (8 * j))) by ring]
          exact (mul_le_mul_of_nonneg_left hKA (by positivity)).trans_eq (by dsimp [C_err]; ring)
      _ ≤ _ := (le_mul_of_one_le_right (by positivity : 0 ≤ C_err * (A : ℝ) * B ^ r) hge1).trans_eq
          (by ring)
  set P_sq : Finset (Fin r → ℕ × ℕ) := P.filter fun p ↦
    ∀ q ∈ (∏ i : Fin r, (p i).1 * (p i).2).primeFactors,
      2 ≤ (∏ i : Fin r, (p i).1 * (p i).2).factorization q
  set H : ℕ := (4 * K) ^ j
  set radM : (Fin r → ℕ × ℕ) → ℕ := fun p ↦ ∏ q ∈ (∏ i : Fin r, (p i).1 * (p i).2).primeFactors, q
  set term : (Fin r → ℕ × ℕ) → ℝ := fun p ↦ B ^ r * ((A : ℝ) * Iφ) *
    |((∏ i : Fin r, (p i).1 * (p i).2 : ℕ) : ℝ)⁻¹ *
      ∑ b ∈ range (∏ i : Fin r, (p i).1 * (p i).2),
        ∏ i : Fin r, normedLocalExpSum (b : ℤ) (p i).1 * normedLocalExpSum (b : ℤ) (p i).2|
  have hmain_total : (∑ p ∈ P, term p) ≤ C_main * (A : ℝ) *
      (min (K₁ : ℝ) ((D : ℝ) ^ ((3 : ℝ) / 2))) ^ j * (K : ℝ) ^ ((j : ℝ) + ε) * B ^ r := by
    have hkill : ∑ p ∈ P, term p = ∑ p ∈ P_sq, term p := by
      refine (Finset.sum_subset (filter_subset _ P) fun p hp hp_not ↦ ?_).symm
      dsimp only [term]
      rw [sum_range_prod_normedLocalExpSum_eq_zero_of_not_squarefull
        (fun i ↦ hK₁.trans (mem_Ico.mp (hp_bd hp i).1).1)
        (fun i ↦ hK₂.trans (mem_Ico.mp (hp_bd hp i).2.1).1)
        (fun hq ↦ hp_not (mem_filter.mpr ⟨hp, hq⟩)), mul_zero, abs_zero, mul_zero]
    have hrad_mem : ∀ p ∈ P_sq, radM p ∈ Icc 1 H := fun p hp ↦ by
      have hpP := (mem_filter.mp hp).1; set M := ∏ i : Fin r, (p i).1 * (p i).2
      have hM_pos : 1 ≤ M := Nat.succ_le_of_lt (Finset.prod_pos fun i _ ↦ mul_pos
        (hK₁.trans (mem_Ico.mp (hp_bd hpP i).1).1) (hK₂.trans (mem_Ico.mp (hp_bd hpP i).2.1).1))
      have hR2_dvd : radM p ^ 2 ∣ M := by
        dsimp only [radM]; rw [← Finset.prod_pow]
        conv_rhs => rw [← prod_primeFactors_pow_factorization (n := M) (by omega) Subset.rfl
          fun q hq ↦ Nat.prime_of_mem_primeFactors hq]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq ↦ pow_dvd_pow q ((mem_filter.mp hp).2 q hq)
      have hM_le : M ≤ H ^ 2 := by
        have hM1 : M ≤ ∏ _i : Fin r, ((2 * K₁) * (2 * K₂)) := Finset.prod_le_prod fun i _ ↦
          Nat.mul_le_mul (mem_Ico.mp (hp_bd hpP i).1).2.le (mem_Ico.mp (hp_bd hpP i).2.1).2.le
        calc M ≤ (2 * K₁ * (2 * K₂)) ^ r := by simpa [prod_const] using hM1
          _ = H ^ 2 := by dsimp [H, K, r]; rw [← pow_mul, mul_comm j 2]; ring_nf
      exact mem_Icc.mpr ⟨Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).pos,
        le_of_pow_le_pow_left₀ two_ne_zero (Nat.zero_le _)
          ((Nat.le_of_dvd hM_pos hR2_dvd).trans hM_le)⟩
    set Coeff : ℝ := 4 * C_avg * (27 : ℝ) ^ j * (4 : ℝ) ^ ((j : ℝ) + 2 * (j : ℝ) * ε') *
      (min (K₁ : ℝ) ((D : ℝ) ^ ((3 : ℝ) / 2))) ^ j * (K : ℝ) ^ ((j : ℝ) + 2 * (j : ℝ) * ε')
    have hterm_sq : ∀ p ∈ P_sq, term p ≤ B ^ r * (A : ℝ) * Coeff / (radM p : ℝ) := fun p hp ↦ by
      have hpP := (mem_filter.mp hp).1
      have hm1 (i : Fin r) : 1 ≤ (p i).1 := hK₁.trans (mem_Ico.mp (hp_bd hpP i).1).1
      have hn1 (i : Fin r) : 1 ≤ (p i).2 := hK₂.trans (mem_Ico.mp (hp_bd hpP i).2.1).1
      set M := ∏ i : Fin r, (p i).1 * (p i).2
      have habs_le : |(M : ℝ)⁻¹ * ∑ b ∈ range M,
            ∏ i : Fin r, normedLocalExpSum (b : ℤ) (p i).1 * normedLocalExpSum (b : ℤ) (p i).2| ≤
          (M : ℝ)⁻¹ * ∑ b ∈ range M, ∏ i : Fin r,
            |normedLocalExpSum (b : ℤ) (p i).1| * |normedLocalExpSum (b : ℤ) (p i).2| := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ ↦ ?_))
          (inv_nonneg.mpr (Nat.cast_nonneg _))
        rw [abs_prod]; exact le_of_eq (prod_congr rfl fun i _ ↦ abs_mul _ _)
      have hprod_item (i : Fin r) :
          ((cubefullPart (p i).1 * cubefullPart (p i).2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
            (((p i).1 * (p i).2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε') ≤
          (27 * min (K₁ : ℝ) ((D : ℝ) ^ ((3 : ℝ) / 2))) ^ ((1 : ℝ) / 2) *
            ((4 * K : ℝ)) ^ ((1 : ℝ) / 2 + ε') := by
        have hcub2 : cubefullPart (p i).2 = 1 := by
          rw [cubefullPart_def]; refine prod_eq_one fun q hq ↦ ?_
          have hqp := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
          have h3 := (mem_filter.mp hq).2
          exact absurd (Nat.isUnit_iff.mp ((hp_bd hpP i).2.2.2 q (by
            simpa [sq] using (pow_dvd_pow q (by omega : 2 ≤ (p i).2.factorization q)).trans
              (Nat.ordProj_dvd _ q)))) hqp.ne_one
        have hcub1_le1 : (cubefullPart (p i).1 : ℝ) ≤ 27 * (K₁ : ℝ) := by
          have : (cubefullPart (p i).1 : ℝ) ≤ 2 * (K₁ : ℝ) := by
            exact_mod_cast (Nat.le_of_dvd (hm1 i) (cubefullPart_dvd _)).trans
              (mem_Ico.mp (hp_bd hpP i).1).2.le
          linarith
        have hcub_min : ((cubefullPart (p i).1 * cubefullPart (p i).2 : ℕ) : ℝ) ≤
            27 * min (K₁ : ℝ) ((D : ℝ) ^ ((3 : ℝ) / 2)) := by
          rw [hcub2, mul_one, mul_min_of_nonneg _ _ (by norm_num)]
          exact le_min hcub1_le1 (hp_bd hpP i).2.2.1
        have hmn_le : (((p i).1 * (p i).2 : ℕ) : ℝ) ≤ 4 * (K : ℝ) := by
          rw [Nat.cast_mul]
          calc ((p i).1 : ℝ) * ((p i).2 : ℝ) ≤ (2 * K₁ : ℝ) * (2 * K₂ : ℝ) :=
                mul_le_mul (by exact_mod_cast (mem_Ico.mp (hp_bd hpP i).1).2.le)
                  (by exact_mod_cast (mem_Ico.mp (hp_bd hpP i).2.1).2.le)
                  (Nat.cast_nonneg _) (by positivity)
            _ = 4 * (K : ℝ) := by push_cast [K]; ring
        exact mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) hcub_min (by norm_num))
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hmn_le (by positivity))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      have hprod_all : (∏ i : Fin r,
            ((cubefullPart (p i).1 * cubefullPart (p i).2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
              (((p i).1 * (p i).2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε')) ≤
          (27 : ℝ) ^ j * (4 : ℝ) ^ ((j : ℝ) + 2 * (j : ℝ) * ε') *
            (min (K₁ : ℝ) ((D : ℝ) ^ ((3 : ℝ) / 2))) ^ j *
            (K : ℝ) ^ ((j : ℝ) + 2 * (j : ℝ) * ε') := by
        refine (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hprod_item i).trans_eq ?_
        rw [prod_const, card_univ, Fintype.card_fin, mul_pow,
          ← Real.rpow_natCast _ (2 * j), ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast _ (2 * j), ← Real.rpow_mul (by positivity),
          show ((1 : ℝ) / 2) * ((2 * j : ℕ) : ℝ) = (j : ℝ) by push_cast; ring,
          show ((1 : ℝ) / 2 + ε') * ((2 * j : ℕ) : ℝ) = (j : ℝ) + 2 * (j : ℝ) * ε' by
            push_cast; ring, Real.rpow_natCast, mul_pow, Real.mul_rpow (by norm_num) hK_rpos.le]
        ring
      have hrad_pos : (0 : ℝ) < (radM p : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (hrad_mem p hp)).1
      calc term p ≤ B ^ r * ((A : ℝ) * 4) * (C_avg * (∏ i : Fin r, _) / (radM p : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hint_le hA_pos.le) (by positivity))
              (habs_le.trans (havg hm1 hn1 (mem_filter.mp hp).2)) (abs_nonneg _) (by positivity)
        _ ≤ B ^ r * ((A : ℝ) * 4) * (C_avg * ((27 : ℝ) ^ j *
              (4 : ℝ) ^ ((j : ℝ) + 2 * (j : ℝ) * ε') *
              (min (K₁ : ℝ) ((D : ℝ) ^ ((3 : ℝ) / 2))) ^ j *
              (K : ℝ) ^ ((j : ℝ) + 2 * (j : ℝ) * ε')) / (radM p : ℝ)) := by gcongr
        _ = B ^ r * (A : ℝ) * Coeff / (radM p : ℝ) := by dsimp [Coeff]; ring
    have hfiber_card : ∀ R ∈ Icc 1 H, ((P_sq.filter (fun p ↦ radM p = R)).card : ℝ) ≤
        C_rad ^ (4 * j) * (4 : ℝ) ^ (2 * (j : ℝ) * ε') *
          (R : ℝ) ^ (4 * (j : ℝ) * ε') * (K : ℝ) ^ (2 * (j : ℝ) * ε') := fun R hR ↦ by
      have hR1 : 1 ≤ R := (mem_Icc.mp hR).1
      let P_rad := Fintype.piFinset fun _ : Fin r ↦
        (Nat.radicalSmoothIcc R (2 * K₁ - 1)) ×ˢ (Nat.radicalSmoothIcc R (2 * K₂ - 1))
      have hsub : P_sq.filter (fun p ↦ radM p = R) ⊆ P_rad := fun p hp ↦ by
        obtain ⟨hp_sq, hrad_eq⟩ := mem_filter.mp hp; have hpP := (mem_filter.mp hp_sq).1
        have hM0 : (∏ l : Fin r, (p l).1 * (p l).2) ≠ 0 := (Finset.prod_pos fun l _ ↦ mul_pos
          (hK₁.trans (mem_Ico.mp (hp_bd hpP l).1).1)
          (hK₂.trans (mem_Ico.mp (hp_bd hpP l).2.1).1)).ne'
        refine Fintype.mem_piFinset.mpr fun i ↦ mem_product.mpr ⟨?_, ?_⟩
        · exact Nat.mem_radicalSmoothIcc.mpr ⟨⟨hK₁.trans (mem_Ico.mp (hp_bd hpP i).1).1, by
            have := (mem_Ico.mp (hp_bd hpP i).1).2; omega⟩, fun q hq hqm ↦ hrad_eq ▸
            dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr
              ⟨hq, hqm.trans ((dvd_mul_right _ _).trans (dvd_prod_of_mem _ (mem_univ i))), hM0⟩)⟩
        · exact Nat.mem_radicalSmoothIcc.mpr ⟨⟨hK₂.trans (mem_Ico.mp (hp_bd hpP i).2.1).1, by
            have := (mem_Ico.mp (hp_bd hpP i).2.1).2; omega⟩, fun q hq hqn ↦ hrad_eq ▸
            dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr
              ⟨hq, hqn.trans ((dvd_mul_left _ _).trans (dvd_prod_of_mem _ (mem_univ i))), hM0⟩)⟩
      have hcard_nat : (P_sq.filter (fun p ↦ radM p = R)).card ≤
          ((Nat.radicalSmoothIcc R (2 * K₁ - 1)).card *
            (Nat.radicalSmoothIcc R (2 * K₂ - 1)).card) ^ r := (card_le_card hsub).trans (by
        rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, card_product])
      have hb (k : ℕ) (hk : 1 ≤ k) : ((Nat.radicalSmoothIcc R (2 * k - 1)).card : ℝ) ≤
          C_rad * (R : ℝ) ^ ε' * (2 * k : ℝ) ^ ε' := (hrad R (2 * k - 1) hR1 (by omega)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by simpa [Nat.cast_mul, Nat.cast_ofNat] using
            (Nat.cast_le (α := ℝ)).mpr (Nat.sub_le (2 * k) 1)) hε'.le) (by positivity))
      have hK_pow : ((2 * K₁ : ℝ) ^ ε') ^ r * ((2 * K₂ : ℝ) ^ ε') ^ r =
          (4 : ℝ) ^ (2 * (j : ℝ) * ε') * (K : ℝ) ^ (2 * (j : ℝ) * ε') := by
        rw [← mul_pow, ← Real.mul_rpow (by positivity) (by positivity),
          show (2 * K₁ : ℝ) * (2 * K₂ : ℝ) = (4 * K : ℝ) by push_cast [K]; ring,
          ← Real.rpow_natCast _ r, ← Real.rpow_mul (by positivity),
          Real.mul_rpow (by norm_num) hK_rpos.le,
          show ε' * (r : ℝ) = 2 * (j : ℝ) * ε' by dsimp [r]; push_cast; ring]
      calc ((P_sq.filter (fun p ↦ radM p = R)).card : ℝ)
          ≤ ((Nat.radicalSmoothIcc R (2 * K₁ - 1)).card : ℝ) ^ r *
              ((Nat.radicalSmoothIcc R (2 * K₂ - 1)).card : ℝ) ^ r := by
            rw [← mul_pow]; exact_mod_cast hcard_nat
        _ ≤ (C_rad * (R : ℝ) ^ ε' * (2 * K₁ : ℝ) ^ ε') ^ r *
              (C_rad * (R : ℝ) ^ ε' * (2 * K₂ : ℝ) ^ ε') ^ r :=
            mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (hb K₁ hK₁) r)
              (pow_le_pow_left₀ (Nat.cast_nonneg _) (hb K₂ hK₂) r) (by positivity) (by positivity)
        _ = (C_rad ^ r * C_rad ^ r) * (((R : ℝ) ^ ε') ^ r * ((R : ℝ) ^ ε') ^ r) *
              (((2 * K₁ : ℝ) ^ ε') ^ r * ((2 * K₂ : ℝ) ^ ε') ^ r) := by simp only [mul_pow]; ring
        _ = _ := by
            rw [show C_rad ^ r * C_rad ^ r = C_rad ^ (4 * j) by
                rw [← pow_add]; congr 1; dsimp [r]; ring,
              show ((R : ℝ) ^ ε') ^ r * ((R : ℝ) ^ ε') ^ r = (R : ℝ) ^ (4 * (j : ℝ) * ε') by
                rw [← Real.rpow_natCast _ r, ← Real.rpow_mul (Nat.cast_nonneg R),
                  ← Real.rpow_add (Nat.cast_pos.mpr hR1)]; congr 1; dsimp [r]; push_cast; ring,
              hK_pow]; ring
    have hR_sum : ∑ R ∈ Icc 1 H, (R : ℝ) ^ (4 * (j : ℝ) * ε') / (R : ℝ) ≤
        C_zeta * (4 : ℝ) ^ (8 * (j : ℝ) ^ 2 * ε') * (K : ℝ) ^ (8 * (j : ℝ) ^ 2 * ε') := by
      calc ∑ R ∈ Icc 1 H, (R : ℝ) ^ (4 * (j : ℝ) * ε') / (R : ℝ)
          ≤ ∑ R ∈ Icc 1 H, (H : ℝ) ^ (8 * (j : ℝ) * ε') * (R : ℝ) ^ (-1 - 4 * (j : ℝ) * ε') :=
            sum_le_sum fun R hR ↦ by
              have hRpos : (0 : ℝ) < R := by exact_mod_cast (mem_Icc.mp hR).1
              rw [show (R : ℝ) ^ (4 * (j : ℝ) * ε') / (R : ℝ) =
                (R : ℝ) ^ (8 * (j : ℝ) * ε') * (R : ℝ) ^ (-1 - 4 * (j : ℝ) * ε') by
                  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hRpos,
                    ← Real.rpow_add hRpos]; congr 1; ring]
              exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hRpos.le
                (by exact_mod_cast (mem_Icc.mp hR).2) (by positivity)) (Real.rpow_nonneg hRpos.le _)
        _ = (H : ℝ) ^ (8 * (j : ℝ) * ε') * ∑ R ∈ Icc 1 H, (R : ℝ) ^ (-1 - 4 * (j : ℝ) * ε') :=
            (mul_sum _ _ _).symm
        _ ≤ (H : ℝ) ^ (8 * (j : ℝ) * ε') * C_zeta := mul_le_mul_of_nonneg_left
            (hsumm.sum_le_tsum (Icc 1 H) fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (by positivity)
        _ = _ := by
            dsimp [H]; rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, ← Real.rpow_natCast _ j,
              ← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) hK_rpos.le]; ring_nf
    calc ∑ p ∈ P, term p = ∑ p ∈ P_sq, term p := hkill
      _ ≤ ∑ p ∈ P_sq, B ^ r * (A : ℝ) * Coeff / (radM p : ℝ) := sum_le_sum hterm_sq
      _ = B ^ r * (A : ℝ) * Coeff * ∑ R ∈ Icc 1 H,
            ((P_sq.filter (fun p ↦ radM p = R)).card : ℝ) / (R : ℝ) := by
          rw [← sum_fiberwise_of_maps_to hrad_mem, mul_sum]; refine sum_congr rfl fun R _ ↦ ?_
          rw [sum_congr rfl (fun p hp ↦ by rw [(mem_filter.mp hp).2]), sum_const, nsmul_eq_mul]
          ring
      _ ≤ B ^ r * (A : ℝ) * Coeff *
            (C_rad ^ (4 * j) * (4 : ℝ) ^ (2 * (j : ℝ) * ε') * (K : ℝ) ^ (2 * (j : ℝ) * ε')) *
            ∑ R ∈ Icc 1 H, (R : ℝ) ^ (4 * (j : ℝ) * ε') / (R : ℝ) := by
          rw [mul_assoc (B ^ r * (A : ℝ) * Coeff),
            mul_sum (Icc 1 H) (fun R : ℕ ↦ (R : ℝ) ^ (4 * (j : ℝ) * ε') / (R : ℝ))
              (C_rad ^ (4 * j) * (4 : ℝ) ^ (2 * (j : ℝ) * ε') * (K : ℝ) ^ (2 * (j : ℝ) * ε'))]
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun R hR ↦ ?_) (by positivity)
          calc ((P_sq.filter (fun p ↦ radM p = R)).card : ℝ) / (R : ℝ)
              ≤ (C_rad ^ (4 * j) * (4 : ℝ) ^ (2 * (j : ℝ) * ε') *
                  (R : ℝ) ^ (4 * (j : ℝ) * ε') * (K : ℝ) ^ (2 * (j : ℝ) * ε')) / (R : ℝ) :=
                div_le_div_of_nonneg_right (hfiber_card R hR) (Nat.cast_nonneg R)
            _ = C_rad ^ (4 * j) * (4 : ℝ) ^ (2 * (j : ℝ) * ε') * (K : ℝ) ^ (2 * (j : ℝ) * ε') *
                  ((R : ℝ) ^ (4 * (j : ℝ) * ε') / (R : ℝ)) := by ring
      _ ≤ B ^ r * (A : ℝ) * Coeff *
            (C_rad ^ (4 * j) * (4 : ℝ) ^ (2 * (j : ℝ) * ε') * (K : ℝ) ^ (2 * (j : ℝ) * ε')) *
            (C_zeta * (4 : ℝ) ^ (8 * (j : ℝ) ^ 2 * ε') * (K : ℝ) ^ (8 * (j : ℝ) ^ 2 * ε')) :=
          mul_le_mul_of_nonneg_left hR_sum (by positivity)
      _ = C_main * (A : ℝ) * (min (K₁ : ℝ) ((D : ℝ) ^ ((3 : ℝ) / 2))) ^ j *
            (K : ℝ) ^ ((j : ℝ) + ε) * B ^ r := by
          have hpowK : (K : ℝ) ^ ((j : ℝ) + 2 * (j : ℝ) * ε') * (K : ℝ) ^ (2 * (j : ℝ) * ε') *
              (K : ℝ) ^ (8 * (j : ℝ) ^ 2 * ε') = (K : ℝ) ^ ((j : ℝ) + ε) := by
            rw [← Real.rpow_add hK_rpos, ← Real.rpow_add hK_rpos,
              show (j : ℝ) + 2 * (j : ℝ) * ε' + 2 * (j : ℝ) * ε' + 8 * (j : ℝ) ^ 2 * ε' =
                (j : ℝ) + ε by have := mul_div_cancel₀ ε hdenom_pos.ne'; linarith]
          rw [show B ^ r * (A : ℝ) * Coeff * (C_rad ^ (4 * j) * (4 : ℝ) ^ (2 * (j : ℝ) * ε') *
              (K : ℝ) ^ (2 * (j : ℝ) * ε')) * (C_zeta * (4 : ℝ) ^ (8 * (j : ℝ) ^ 2 * ε') *
              (K : ℝ) ^ (8 * (j : ℝ) ^ 2 * ε')) = C_main * (A : ℝ) *
              (min (K₁ : ℝ) ((D : ℝ) ^ ((3 : ℝ) / 2))) ^ j *
              ((K : ℝ) ^ ((j : ℝ) + 2 * (j : ℝ) * ε') * (K : ℝ) ^ (2 * (j : ℝ) * ε') *
              (K : ℝ) ^ (8 * (j : ℝ) ^ 2 * ε')) * B ^ r by dsimp [C_main, Coeff]; ring, hpowK]
  calc ∑ a ∈ S_D, _ ≤ ∑ a ∈ Icc (-(2 * A : ℤ)) (2 * A), φ ((a : ℝ) / A) * Q a ^ r := hstep1
    _ = ∑ p ∈ P, _ := hswap
    _ ≤ (∑ p ∈ P, term p) + _ := hmain_bound
    _ ≤ C_main * (A : ℝ) * (min (K₁ : ℝ) ((D : ℝ) ^ ((3 : ℝ) / 2))) ^ j *
          (K : ℝ) ^ ((j : ℝ) + ε) * B ^ r + C_err * (A : ℝ) *
          (min (K₁ : ℝ) ((D : ℝ) ^ ((3 : ℝ) / 2))) ^ j * (K : ℝ) ^ ((j : ℝ) + ε) * B ^ r :=
        add_le_add hmain_total herr_total
    _ ≤ (C_main + C_err + 1) * (A : ℝ) * (min (K₁ : ℝ) ((D : ℝ) ^ ((3 : ℝ) / 2))) ^ j *
          (K : ℝ) ^ ((j : ℝ) + ε) * B ^ r := by
        have h1 : 0 ≤ (A : ℝ) * (min (K₁ : ℝ) ((D : ℝ) ^ ((3 : ℝ) / 2))) ^ j *
            (K : ℝ) ^ ((j : ℝ) + ε) * B ^ r := by positivity
        linarith

end Papers.arxiv_2304_08674
