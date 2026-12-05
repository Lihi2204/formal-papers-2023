module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Coates, Alexander M. Kasprzyk, Sara
   Veneziale, "Machine learning detects terminal singularities", arXiv:2310.20458 (v1),
   https://arxiv.org/abs/2310.20458. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2310_20458.KernelLattice
public import Papers.arxiv_2310_20458.QuantumPeriodRoot

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Int.GCD
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotics of the Regularized Quantum Period for Picard-Rank-Two Toric Fano Varieties

This module defines the toric period sequence `periodCoeff M d` (the constant-term multinomial sum
`[x^0] (∑_{j=1}^N x^{e_j})^d` giving the regularized quantum period of a Fano toric variety with
ray matrix `M`), establishes its exact one-dimensional lattice parametrization along multiples of
the Fano index `ℓ = gcd(a, b)`, and proves the complete asymptotic expansion of `log c_d` under
standard Lean axioms via Stirling's formula, entropy concavity, and an elementary Gaussian Riemann
sum sandwich.

## Main declarations

- `periodCoeff`, `periodCoeff_zero`, `periodCoeff_eq_zero_of_not_dvd`: the toric period sequence
  `c_d`, normalization `c_0 = 1`, and vanishing outside multiples of the Fano index `ℓ`.
- `eventually_periodCoeff_pos`: positivity `0 < c_{ℓ q}` for all sufficiently large `q`.
- `tendsto_log_periodCoeff_sub`: exact logarithmic asymptotic
  `log c_{ℓ q} - (A * (ℓ q) - ((N - 2) / 2) * log (ℓ q) + B) → 0` as `q → ∞`.
- `periodCoeff_isEquivalent`: equivalent multiplicative asymptotic in `Asymptotics.IsEquivalent`.

## Source correspondence

Formalizes Theorem 4 (citing Theorem 5.2 of `[CoatesKasprzykVeneziale2022]`) in Section 6
(`\label{sec:application}`, lines 349–374) of `main.tex`
(`arXiv:2310.20458v1`), with the strict interior root `growthProb` from `QuantumPeriodRoot.lean`.

## Formalization Notes

See `QuantumPeriodRoot.lean` for the strict-positivity refinement (`a_i μ + b_i ν > 0`) needed for
uniqueness of the root `[μ : ν] ∈ ℙ¹(ℝ)`.
-/

public section

namespace Papers.arxiv_2310_20458

open Matrix
open scoped Asymptotics

/-! ### 1. Toric period sequence and 1D lattice parametrization -/

section PeriodSequence

variable {N : ℕ}

/-- The degree-`d` coefficient `c_d` of the regularized quantum period of a Fano toric variety
with ray matrix `M : Matrix (Fin N) (Fin (N - 2)) ℤ`: the constant term
`[x^0] (∑_{j=1}^N x^{e_j})^d`, expressed as the sum of multinomial coefficients
`d! / ∏ j, (m j)!` over all `m : Fin N → ℕ` with `∑ j, m j = d` and `∑ j, (m j : ℤ) • M j = 0`. -/
def periodCoeff (M : Matrix (Fin N) (Fin (N - 2)) ℤ) (d : ℕ) : ℕ :=
  ∑ m ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin N)) d).filter
      (fun m ↦ ∑ j : Fin N, (m j : ℤ) • M j = 0),
    d.factorial / ∏ j : Fin N, (m j).factorial

theorem periodCoeff_def (M : Matrix (Fin N) (Fin (N - 2)) ℤ) (d : ℕ) :
    periodCoeff M d =
      ∑ m ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin N)) d).filter
          (fun m ↦ ∑ j : Fin N, (m j : ℤ) • M j = 0),
        d.factorial / ∏ j : Fin N, (m j).factorial := by rfl

/-- The constant term of the regularized quantum period is `c_0 = 1`. -/
theorem periodCoeff_zero (M : Matrix (Fin N) (Fin (N - 2)) ℤ) : periodCoeff M 0 = 1 := by
  rw [periodCoeff_def, show ((Finset.piAntidiag (Finset.univ : Finset (Fin N)) 0).filter
      fun m : Fin N → ℕ ↦ ∑ j : Fin N, (m j : ℤ) • M j = 0) = ({0} : Finset (Fin N → ℕ)) by
    ext m; simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ, imp_true_iff,
      and_true, Finset.mem_singleton]
    exact ⟨fun ⟨hs, _⟩ ↦ funext fun j ↦ Finset.sum_eq_zero_iff.mp hs j (Finset.mem_univ j),
      fun h ↦ by subst h; simp⟩, Finset.sum_singleton]
  simp

/-- The period coefficient `c_d` vanishes whenever the Fano index `ℓ = gcd(a, b)` does not divide
`d`. -/
theorem periodCoeff_eq_zero_of_not_dvd {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    {d : ℕ} (hd : ¬ fanoIndex W ∣ d) : periodCoeff M d = 0 := by
  rw [periodCoeff_def]; refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Finset.mem_filter, Finset.mem_piAntidiag] at hm
  obtain ⟨s, t, hst⟩ :=
    (hM.sum_smul_row_eq_zero_iff hW.isStandardWeight (fun j ↦ (m j : ℤ))).mp hm.2
  have hd_eq : (d : ℤ) = s * sumA W + t * sumB W := by
    rw [← (by exact_mod_cast hm.1.1 : (∑ j : Fin N, (m j : ℤ)) = (d : ℤ)), sumA_def, sumB_def,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hst j
  refine absurd (Int.natCast_dvd_natCast.mp ?_) hd
  rw [hd_eq, fanoIndex_def]
  exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)

private def redA (W : Matrix (Fin 2) (Fin N) ℤ) : ℤ := sumA W / (fanoIndex W : ℤ)
private def redB (W : Matrix (Fin 2) (Fin N) ℤ) : ℤ := sumB W / (fanoIndex W : ℤ)
private def bezU (W : Matrix (Fin 2) (Fin N) ℤ) : ℤ := Int.gcdA (redA W) (redB W)
private def bezV (W : Matrix (Fin 2) (Fin N) ℤ) : ℤ := Int.gcdB (redA W) (redB W)

private theorem redA_mul (W : Matrix (Fin 2) (Fin N) ℤ) :
    redA W * (fanoIndex W : ℤ) = sumA W := by
  rw [redA, fanoIndex_def]; exact Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)

private theorem redB_mul (W : Matrix (Fin 2) (Fin N) ℤ) :
    redB W * (fanoIndex W : ℤ) = sumB W := by
  rw [redB, fanoIndex_def]; exact Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)

private theorem bez_eq_one {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W) :
    bezU W * redA W + bezV W * redB W = 1 := by
  set g := Int.gcd (redA W) (redB W)
  have hdvdA : ((g * fanoIndex W : ℕ) : ℤ) ∣ sumA W := by
    rw [Nat.cast_mul, ← redA_mul W]; exact mul_dvd_mul_right (Int.gcd_dvd_left _ _) _
  have hdvdB : ((g * fanoIndex W : ℕ) : ℤ) ∣ sumB W := by
    rw [Nat.cast_mul, ← redB_mul W]; exact mul_dvd_mul_right (Int.gcd_dvd_right _ _) _
  have hnat : g * fanoIndex W ∣ fanoIndex W := by
    rw [fanoIndex_def] at hdvdA hdvdB ⊢
    exact Nat.dvd_gcd (Int.natCast_dvd.mp hdvdA) (Int.natCast_dvd.mp hdvdB)
  have hpos : 0 < g := Nat.pos_of_ne_zero fun hg0 ↦ by
    rw [hg0, zero_mul, zero_dvd_iff] at hnat; exact hW.fanoIndex_pos.ne' hnat
  have hg1 : g = 1 := by nlinarith [Nat.le_of_dvd hW.fanoIndex_pos hnat, hW.fanoIndex_pos]
  have h := Int.gcd_eq_gcd_ab (redA W) (redB W)
  rw [show Int.gcd (redA W) (redB W) = 1 from hg1] at h
  dsimp only [bezU, bezV]; linear_combination -h

private def paramCoeff (W : Matrix (Fin 2) (Fin N) ℤ) (q : ℕ) (n : ℤ) (i : Fin N) : ℤ :=
  ((q : ℤ) * bezU W + n * redB W) * W 0 i + ((q : ℤ) * bezV W - n * redA W) * W 1 i

private theorem sum_paramCoeff {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    (q : ℕ) (n : ℤ) : ∑ i : Fin N, paramCoeff W q n i = (fanoIndex W * q : ℕ) := by
  have h1 : ∑ i : Fin N, paramCoeff W q n i =
      ((q : ℤ) * bezU W + n * redB W) * sumA W + ((q : ℤ) * bezV W - n * redA W) * sumB W := by
    simp only [paramCoeff, sumA_def, sumB_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1, ← redA_mul W, ← redB_mul W]; push_cast
  linear_combination (q : ℤ) * (fanoIndex W : ℤ) * bez_eq_one hW

private theorem paramCoeff_injective {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    (q : ℕ) : Function.Injective (paramCoeff W q) := fun n₁ n₂ h ↦ by
  let i0 : Fin N := ⟨0, by have := hW.four_le; omega⟩
  have hi := congrFun h i0
  have hmul : (n₁ - n₂) * detColSum W i0 = 0 := by
    rw [detColSum_def, ← redA_mul W, ← redB_mul W]; dsimp only [paramCoeff] at hi
    linear_combination (fanoIndex W : ℤ) * hi
  have := (mul_eq_zero.mp hmul).resolve_right ((isSimplicialWeight_iff W).mp hW.simplicial i0)
  omega

private noncomputable def pLine {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    (t : ℝ) (i : Fin N) : ℝ := growthProb hW i + t * (detColSum W i : ℝ)

private noncomputable def tMin {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W) : ℝ :=
  (sPos W).sup'
    (Finset.card_pos.mp (by have := ((hasPicardRankTwo_iff W).mp hW.picardRankTwo).1; omega))
    fun i ↦ -growthProb hW i / (detColSum W i : ℝ)

private noncomputable def tMax {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W) : ℝ :=
  (sNeg W).inf'
    (Finset.card_pos.mp (by have := ((hasPicardRankTwo_iff W).mp hW.picardRankTwo).2; omega))
    fun i ↦ -growthProb hW i / (detColSum W i : ℝ)

private theorem tMin_neg {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W) :
    tMin hW < 0 :=
  (Finset.sup'_lt_iff _).mpr fun i hi ↦ div_neg_of_neg_of_pos
    (neg_lt_zero.mpr (growthProb_pos hW i)) (by exact_mod_cast (mem_sPos W i).mp hi)

private theorem tMax_pos {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W) :
    0 < tMax hW :=
  (Finset.lt_inf'_iff _).mpr fun i hi ↦ div_pos_of_neg_of_neg
    (neg_lt_zero.mpr (growthProb_pos hW i)) (by exact_mod_cast (mem_sNeg W i).mp hi)

private theorem pLine_pos_iff {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W) (t : ℝ) :
    (∀ i : Fin N, 0 < pLine hW t i) ↔ t ∈ Set.Ioo (tMin hW) (tMax hW) := by
  refine ⟨fun hp ↦ ⟨(Finset.sup'_lt_iff _).mpr fun i hi ↦ ?_,
      (Finset.lt_inf'_iff _).mpr fun i hi ↦ ?_⟩, fun ⟨hlo, hhi⟩ i ↦ ?_⟩
  · rw [div_lt_iff₀ (by exact_mod_cast (mem_sPos W i).mp hi)]; dsimp only [pLine] at hp
    linarith [hp i]
  · rw [lt_div_iff_of_neg (by exact_mod_cast (mem_sNeg W i).mp hi)]; dsimp only [pLine] at hp
    linarith [hp i]
  · rcases lt_or_gt_of_ne ((isSimplicialWeight_iff W).mp hW.simplicial i) with hneg | hpos
    · have hlt := lt_of_lt_of_le hhi (Finset.inf'_le (f := fun j ↦ -growthProb hW j /
        (detColSum W j : ℝ)) ((mem_sNeg W i).mpr hneg))
      rw [lt_div_iff_of_neg (by exact_mod_cast hneg)] at hlt; dsimp only [pLine]; linarith
    · have hlt := lt_of_le_of_lt (Finset.le_sup' (f := fun j ↦ -growthProb hW j /
        (detColSum W j : ℝ)) ((mem_sPos W i).mpr hpos)) hlo
      rw [div_lt_iff₀ (by exact_mod_cast hpos)] at hlt; dsimp only [pLine]; linarith

private theorem pLine_nonneg_iff {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    (t : ℝ) : (∀ i : Fin N, 0 ≤ pLine hW t i) ↔ t ∈ Set.Icc (tMin hW) (tMax hW) := by
  refine ⟨fun hp ↦ ⟨Finset.sup'_le _ _ fun i hi ↦ ?_,
      Finset.le_inf' _ _ fun i hi ↦ ?_⟩, fun ⟨hlo, hhi⟩ i ↦ ?_⟩
  · rw [div_le_iff₀ (by exact_mod_cast (mem_sPos W i).mp hi)]; dsimp only [pLine] at hp
    linarith [hp i]
  · rw [le_div_iff_of_neg (by exact_mod_cast (mem_sNeg W i).mp hi)]; dsimp only [pLine] at hp
    linarith [hp i]
  · rcases lt_or_gt_of_ne ((isSimplicialWeight_iff W).mp hW.simplicial i) with hneg | hpos
    · have hle := le_trans hhi (Finset.inf'_le (f := fun j ↦ -growthProb hW j /
        (detColSum W j : ℝ)) ((mem_sNeg W i).mpr hneg))
      rw [le_div_iff_of_neg (by exact_mod_cast hneg)] at hle; dsimp only [pLine]; linarith
    · have hle := le_trans (Finset.le_sup' (f := fun j ↦ -growthProb hW j /
        (detColSum W j : ℝ)) ((mem_sPos W i).mpr hpos)) hlo
      rw [div_le_iff₀ (by exact_mod_cast hpos)] at hle; dsimp only [pLine]; linarith

private theorem exists_baseOffset {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W) :
    ∃ t₀ : ℝ, ∀ (q : ℕ), 0 < q → ∀ (n : ℤ) (i : Fin N),
      (paramCoeff W q n i : ℝ) / (fanoIndex W * q : ℝ) =
        pLine hW (t₀ + (n : ℝ) / ((fanoIndex W : ℝ) * (fanoIndex W * q : ℝ))) i := by
  have hℓ : (0 : ℝ) < (fanoIndex W : ℝ) := Nat.cast_pos.mpr hW.fanoIndex_pos
  have hA : (sumA W : ℝ) = (redA W : ℝ) * (fanoIndex W : ℝ) := by exact_mod_cast (redA_mul W).symm
  have hB : (sumB W : ℝ) = (redB W : ℝ) * (fanoIndex W : ℝ) := by exact_mod_cast (redB_mul W).symm
  have hbez_norm : ((bezU W : ℝ) / (fanoIndex W : ℝ)) * (sumA W : ℝ) +
      ((bezV W : ℝ) / (fanoIndex W : ℝ)) * (sumB W : ℝ) = 1 := by
    have hbez : (bezU W : ℝ) * (redA W : ℝ) + (bezV W : ℝ) * (redB W : ℝ) = 1 := by
      exact_mod_cast bez_eq_one hW
    rw [hA, hB]; field_simp [hℓ.ne']; linarith
  obtain ⟨t₀, ht₀u, ht₀v⟩ :=
    exists_affine_param_of_sum_eq_one hW (normalizedRoot_sum_eq_one hW) hbez_norm
  refine ⟨t₀, fun q hq n i ↦ ?_⟩
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hdet : (detColSum W i : ℝ) = (W 0 i : ℝ) * ((redB W : ℝ) * (fanoIndex W : ℝ)) -
      (W 1 i : ℝ) * ((redA W : ℝ) * (fanoIndex W : ℝ)) := by
    rw [detColSum_def]; push_cast; rw [hA, hB]
  have hbez_eval : (bezU W : ℝ) / (fanoIndex W : ℝ) * (W 0 i : ℝ) +
      (bezV W : ℝ) / (fanoIndex W : ℝ) * (W 1 i : ℝ) =
      growthProb hW i + t₀ * (detColSum W i : ℝ) := by
    rw [ht₀u, ht₀v, growthProb_def, detColSum_def]; push_cast; ring
  dsimp only [pLine, paramCoeff]; push_cast
  conv_rhs => rw [add_mul, ← add_assoc, ← hbez_eval]
  rw [hdet]; field_simp [hℓ.ne', hqR.ne']; ring

private theorem periodCoeff_eq_sum_paramCoeff {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    {t₀ : ℝ} (ht₀ : ∀ (q : ℕ), 0 < q → ∀ (n : ℤ) (i : Fin N),
      (paramCoeff W q n i : ℝ) / (fanoIndex W * q : ℝ) =
        pLine hW (t₀ + (n : ℝ) / ((fanoIndex W : ℝ) * (fanoIndex W * q : ℝ))) i)
    {q : ℕ} (hq : 0 < q) :
    let d : ℕ := fanoIndex W * q
    let nMin : ℤ := ⌊(tMin hW - t₀) * ((fanoIndex W : ℝ) * (d : ℝ))⌋
    let nMax : ℤ := ⌈(tMax hW - t₀) * ((fanoIndex W : ℝ) * (d : ℝ))⌉
    periodCoeff M d =
      ∑ n ∈ (Finset.Icc nMin nMax).filter (fun n ↦ ∀ i : Fin N, 0 ≤ paramCoeff W q n i),
        d.factorial / ∏ i : Fin N, ((paramCoeff W q n i).toNat).factorial := by
  intro d nMin nMax
  have hℓ : (0 : ℝ) < (fanoIndex W : ℝ) := Nat.cast_pos.mpr hW.fanoIndex_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hW.fanoIndex_pos hq)
  have hdR : (d : ℝ) = (fanoIndex W : ℝ) * (q : ℝ) := by dsimp only [d]; push_cast; rfl
  rw [periodCoeff_def]; symm
  refine Finset.sum_bij (fun n _ i ↦ (paramCoeff W q n i).toNat) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro n hn
    rw [Finset.mem_filter] at hn; rw [Finset.mem_filter, Finset.mem_piAntidiag]
    have hcast : ∀ i : Fin N, ((paramCoeff W q n i).toNat : ℤ) = paramCoeff W q n i := fun i ↦
      Int.toNat_of_nonneg (hn.2 i)
    have hsumZ : (∑ i : Fin N, ((paramCoeff W q n i).toNat : ℤ)) = (d : ℤ) := by
      simp_rw [hcast]; exact sum_paramCoeff hW q n
    refine ⟨⟨by exact_mod_cast hsumZ, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
    simp_rw [hcast]
    exact (hM.sum_smul_row_eq_zero_iff hW.isStandardWeight (paramCoeff W q n)).mpr
      ⟨(q : ℤ) * bezU W + n * redB W, (q : ℤ) * bezV W - n * redA W, fun _ ↦ rfl⟩
  · intro n₁ hn₁ n₂ hn₂ hfun
    rw [Finset.mem_filter] at hn₁ hn₂
    refine paramCoeff_injective hW q (funext fun i ↦ ?_)
    have := Int.toNat_of_nonneg (hn₁.2 i); have := Int.toNat_of_nonneg (hn₂.2 i)
    have := congrFun hfun i; omega
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_piAntidiag] at hm
    obtain ⟨s, t, hst⟩ :=
      (hM.sum_smul_row_eq_zero_iff hW.isStandardWeight (fun j ↦ (m j : ℤ))).mp hm.2
    have hsumZ : (d : ℤ) = s * sumA W + t * sumB W := by
      have hmZ : (∑ j : Fin N, (m j : ℤ)) = (d : ℤ) := by exact_mod_cast hm.1.1
      rw [← hmZ, sumA_def, sumB_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hst j
    have hred : s * redA W + t * redB W = (q : ℤ) := by
      apply mul_right_cancel₀ (Int.natCast_ne_zero.mpr hW.fanoIndex_pos.ne')
      calc (s * redA W + t * redB W) * (fanoIndex W : ℤ)
          = s * (redA W * (fanoIndex W : ℤ)) + t * (redB W * (fanoIndex W : ℤ)) := by ring
        _ = (d : ℤ) := by rw [redA_mul, redB_mul, ← hsumZ]
        _ = (q : ℤ) * (fanoIndex W : ℤ) := by dsimp only [d]; push_cast; ring
    have hbez := bez_eq_one hW
    have hdiff : (s - (q : ℤ) * bezU W) * redA W + (t - (q : ℤ) * bezV W) * redB W = 0 := by
      linear_combination hred - (q : ℤ) * hbez
    let n : ℤ := (s - (q : ℤ) * bezU W) * bezV W - (t - (q : ℤ) * bezV W) * bezU W
    have hs_eq : s = (q : ℤ) * bezU W + n * redB W := by
      dsimp only [n]; linear_combination -(s - (q : ℤ) * bezU W) * hbez + bezU W * hdiff
    have ht_eq : t = (q : ℤ) * bezV W - n * redA W := by
      dsimp only [n]; linear_combination -(t - (q : ℤ) * bezV W) * hbez + bezV W * hdiff
    have hm_eq : ∀ i : Fin N, paramCoeff W q n i = (m i : ℤ) := fun i ↦ by
      rw [hst i, hs_eq, ht_eq]; rfl
    have hn_nn : ∀ i : Fin N, 0 ≤ paramCoeff W q n i := fun i ↦ by
      rw [hm_eq i]; exact Int.natCast_nonneg _
    have ht_icc : t₀ + (n : ℝ) / ((fanoIndex W : ℝ) * (d : ℝ)) ∈ Set.Icc (tMin hW) (tMax hW) :=
      (pLine_nonneg_iff hW _).mp fun i ↦ by
        rw [hdR, ← ht₀ q hq n i]; exact div_nonneg (by exact_mod_cast hn_nn i) (by positivity)
    have hstep : 0 < (fanoIndex W : ℝ) * (d : ℝ) := mul_pos hℓ hd_pos
    exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Int.floor_le_iff.mpr (by
          have h2 : tMin hW - t₀ ≤ (n : ℝ) / ((fanoIndex W : ℝ) * (d : ℝ)) := by linarith [ht_icc.1]
          rw [le_div_iff₀ hstep] at h2; linarith),
        Int.le_ceil_iff.mpr (by
          have h2 : (n : ℝ) / ((fanoIndex W : ℝ) * (d : ℝ)) ≤ tMax hW - t₀ := by linarith [ht_icc.2]
          rw [div_le_iff₀ hstep] at h2; linarith)⟩, hn_nn⟩,
      funext fun i ↦ by rw [hm_eq i, Int.toNat_natCast]⟩

end PeriodSequence

/-! ### 2. Entropy concavity, tail gap, and quadratic Taylor bounds -/

section EntropyAnalysis

variable {N : ℕ}

private noncomputable def entropy {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    (t : ℝ) : ℝ := -∑ i : Fin N, pLine hW t i * Real.log (pLine hW t i)

private noncomputable def entropyDeriv {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    (t : ℝ) : ℝ := -∑ i : Fin N, (detColSum W i : ℝ) * Real.log (pLine hW t i)

private noncomputable def entropyDeriv2 {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    (t : ℝ) : ℝ := -∑ i : Fin N, (detColSum W i : ℝ) ^ 2 / pLine hW t i

private noncomputable def hessianConst {W : Matrix (Fin 2) (Fin N) ℤ}
    (hW : IsAdmissibleWeight W) : ℝ := ∑ i : Fin N, (detColSum W i : ℝ) ^ 2 / growthProb hW i

private theorem hessianConst_pos {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W) :
    0 < hessianConst hW :=
  Finset.sum_pos (fun i _ ↦ div_pos
    (sq_pos_of_ne_zero (by exact_mod_cast (isSimplicialWeight_iff W).mp hW.simplicial i))
    (growthProb_pos hW i)) ⟨⟨0, by have := hW.four_le; omega⟩, Finset.mem_univ _⟩

private theorem hasDerivAt_pLine {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    (t : ℝ) (i : Fin N) : HasDerivAt (fun s ↦ pLine hW s i) (detColSum W i : ℝ) t := by
  simpa only [pLine, id_eq, one_mul] using
    ((hasDerivAt_id t).mul_const (detColSum W i : ℝ)).const_add (growthProb hW i)

private theorem hasDerivAt_entropy {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    {t : ℝ} (ht : t ∈ Set.Ioo (tMin hW) (tMax hW)) :
    HasDerivAt (entropy hW) (entropyDeriv hW t) t := by
  have hpos := (pLine_pos_iff hW t).mpr ht
  have hdet0 : (∑ i : Fin N, (detColSum W i : ℝ)) = 0 := by exact_mod_cast sum_detColSum W
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ show
      HasDerivAt (fun s ↦ pLine hW s i * Real.log (pLine hW s i))
        ((detColSum W i : ℝ) * (Real.log (pLine hW t i) + 1)) t by
    simpa only [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_mul_log (hpos i).ne').comp t (hasDerivAt_pLine hW t i)).fun_neg
  rwa [show -∑ i : Fin N, (detColSum W i : ℝ) * (Real.log (pLine hW t i) + 1) = entropyDeriv hW t by
    simp only [entropyDeriv, mul_add, mul_one, Finset.sum_add_distrib, hdet0, add_zero]] at hsum

private theorem hasDerivAt_entropyDeriv {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    {t : ℝ} (ht : t ∈ Set.Ioo (tMin hW) (tMax hW)) :
    HasDerivAt (entropyDeriv hW) (entropyDeriv2 hW t) t :=
  (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ by
    convert (((hasDerivAt_pLine hW t i).log (((pLine_pos_iff hW t).mpr ht i).ne')).const_mul
      (detColSum W i : ℝ)) using 1
    ring).fun_neg

private theorem entropy_tail_gap {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    {δ : ℝ} (hδ : 0 < δ) (hδ_lo : tMin hW < -δ) (hδ_hi : δ < tMax hW) :
    ∃ η : ℝ, 0 < η ∧ ∀ t ∈ Set.Icc (tMin hW) (tMax hW), δ ≤ |t| →
      entropy hW t ≤ growthCoeffA hW - η := by
  have hN : 4 ≤ N := hW.four_le
  have hcont : Continuous (entropy hW) :=
    Continuous.neg (continuous_finsetSum Finset.univ fun _ _ ↦
      Real.continuous_mul_log.comp (continuous_const.add (continuous_id.mul continuous_const)))
  have hderiv_anti : StrictAntiOn (entropyDeriv hW) (Set.Ioo (tMin hW) (tMax hW)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun t ht ↦ (hasDerivAt_entropyDeriv hW ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ioo] at ht; rw [(hasDerivAt_entropyDeriv hW ht).deriv, entropyDeriv2, neg_lt_zero]
    exact Finset.sum_pos (fun i _ ↦ div_pos (sq_pos_of_ne_zero
      (by exact_mod_cast (isSimplicialWeight_iff W).mp hW.simplicial i))
      ((pLine_pos_iff hW t).mpr ht i)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (tMin hW) (tMax hW) := ⟨tMin_neg hW, tMax_pos hW⟩
  have hd0 : entropyDeriv hW 0 = 0 := by
    simp [entropyDeriv, pLine, sum_detColSum_mul_log_growthProb hW]
  have he0 : entropy hW 0 = growthCoeffA hW := by simp [entropy, pLine, growthCoeffA_def]
  have hmono_L : StrictMonoOn (entropy hW) (Set.Icc (tMin hW) 0) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht
      have htm : t ∈ Set.Ioo (tMin hW) (tMax hW) := ⟨ht.1, lt_trans ht.2 (tMax_pos hW)⟩
      rw [(hasDerivAt_entropy hW htm).deriv, ← hd0]; exact hderiv_anti htm h0_mem ht.2
  have hanti_R : StrictAntiOn (entropy hW) (Set.Icc 0 (tMax hW)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht
      have htm : t ∈ Set.Ioo (tMin hW) (tMax hW) := ⟨lt_trans (tMin_neg hW) ht.1, ht.2⟩
      rw [(hasDerivAt_entropy hW htm).deriv, ← hd0]; exact hderiv_anti h0_mem htm ht.1
  have hlt_L : entropy hW (-δ) < growthCoeffA hW := by
    rw [← he0]; exact hmono_L ⟨hδ_lo.le, by linarith⟩ ⟨(tMin_neg hW).le, le_refl 0⟩ (by linarith)
  have hlt_R : entropy hW δ < growthCoeffA hW := by
    rw [← he0]; exact hanti_R ⟨le_refl 0, (tMax_pos hW).le⟩ ⟨hδ.le, hδ_hi.le⟩ hδ
  refine ⟨min (growthCoeffA hW - entropy hW (-δ)) (growthCoeffA hW - entropy hW δ),
    lt_min (by linarith) (by linarith), fun t ht habs ↦ ?_⟩
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [abs_of_nonpos ht0] at habs
    have := hmono_L.monotoneOn ⟨ht.1, ht0⟩ ⟨hδ_lo.le, by linarith⟩ (by linarith)
    linarith [min_le_left (growthCoeffA hW - entropy hW (-δ)) (growthCoeffA hW - entropy hW δ)]
  · rw [abs_of_pos ht0] at habs
    have := hanti_R.antitoneOn ⟨hδ.le, hδ_hi.le⟩ ⟨ht0.le, ht.2⟩ habs
    linarith [min_le_right (growthCoeffA hW - entropy hW (-δ)) (growthCoeffA hW - entropy hW δ)]

private theorem nonneg_of_second_deriv_nonneg {δ : ℝ} (hδ : 0 < δ) {f f' f'' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0)
    (hdf : ∀ t ∈ Set.Icc (-δ) δ, HasDerivAt f (f' t) t)
    (hdf' : ∀ t ∈ Set.Icc (-δ) δ, HasDerivAt f' (f'' t) t)
    (hf''_nn : ∀ t ∈ Set.Icc (-δ) δ, 0 ≤ f'' t) :
    ∀ t ∈ Set.Icc (-δ) δ, 0 ≤ f t := by
  have hf'_mono : MonotoneOn f' (Set.Icc (-δ) δ) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht ↦ (hdf' t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hdf' t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by rw [(hdf' t (interior_subset ht)).deriv]; exact hf''_nn t (interior_subset ht)
  have hsubR : Set.Icc 0 δ ⊆ Set.Icc (-δ) δ := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hsubL : Set.Icc (-δ) 0 ⊆ Set.Icc (-δ) δ := fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩
  have hf_R : MonotoneOn f (Set.Icc 0 δ) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht ↦ (hdf t (hsubR ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hdf t (hsubR (interior_subset ht))).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hdf t (hsubR (interior_subset ht))).deriv, ← hf'0]
        exact hf'_mono ⟨by linarith, hδ.le⟩ (hsubR (interior_subset ht)) (interior_subset ht).1
  have hf_L : AntitoneOn f (Set.Icc (-δ) 0) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht ↦ (hdf t (hsubL ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hdf t (hsubL (interior_subset ht))).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hdf t (hsubL (interior_subset ht))).deriv, ← hf'0]
        exact hf'_mono (hsubL (interior_subset ht)) ⟨by linarith, hδ.le⟩ (interior_subset ht).2
  intro t ht; rcases le_or_gt 0 t with ht0 | ht0
  · rw [← hf0]; exact hf_R ⟨le_refl 0, hδ.le⟩ ⟨ht0, ht.2⟩ ht0
  · rw [← hf0]; exact hf_L ⟨ht.1, ht0.le⟩ ⟨by linarith, le_refl 0⟩ ht0.le

private theorem exists_local_window {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ pMin : ℝ, 0 < δ ∧ 0 < pMin ∧ tMin hW < -δ ∧ δ < tMax hW ∧
      (∀ t ∈ Set.Icc (-δ) δ, ∀ i : Fin N, pMin ≤ pLine hW t i) ∧
      (∀ t ∈ Set.Icc (-δ) δ,
        (1 - θ) * (Real.sqrt (∏ i : Fin N, growthProb hW i))⁻¹ ≤
          (Real.sqrt (∏ i : Fin N, pLine hW t i))⁻¹ ∧
        (Real.sqrt (∏ i : Fin N, pLine hW t i))⁻¹ ≤
          (1 + θ) * (Real.sqrt (∏ i : Fin N, growthProb hW i))⁻¹) ∧
      (∀ t ∈ Set.Icc (-δ) δ,
        growthCoeffA hW - ((hessianConst hW + θ) / 2) * t ^ 2 ≤ entropy hW t ∧
        entropy hW t ≤ growthCoeffA hW - ((hessianConst hW - θ) / 2) * t ^ 2) := by
  have hP : 0 < ∏ i : Fin N, growthProb hW i := Finset.prod_pos fun i _ ↦ growthProb_pos hW i
  have hcont_H2 : ContinuousAt (entropyDeriv2 hW) 0 :=
    ContinuousAt.neg (tendsto_finsetSum Finset.univ fun i _ ↦
      continuousAt_const.div (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
        (by simpa [pLine] using (growthProb_pos hW i).ne'))
  have hcont_pref : ContinuousAt (fun t ↦ (Real.sqrt (∏ i : Fin N, pLine hW t i))⁻¹) 0 :=
    (Real.continuous_sqrt.continuousAt.comp (continuous_finsetProd Finset.univ fun _ _ ↦
      continuous_const.add (continuous_id.mul continuous_const)).continuousAt).inv₀
      (by simpa [pLine] using (Real.sqrt_pos.mpr hP).ne')
  obtain ⟨δ₁, hδ₁, hH2_ball⟩ := Metric.continuousAt_iff.mp hcont_H2 θ hθ
  obtain ⟨δ₂, hδ₂, hpref_ball⟩ := Metric.continuousAt_iff.mp hcont_pref
    (θ * (Real.sqrt (∏ i : Fin N, growthProb hW i))⁻¹)
    (mul_pos hθ (inv_pos.mpr (Real.sqrt_pos.mpr hP)))
  let δ : ℝ := min (min (-tMin hW / 2) (tMax hW / 2)) (min (δ₁ / 2) (δ₂ / 2))
  have hδ : 0 < δ := lt_min (lt_min (by linarith [tMin_neg hW]) (by linarith [tMax_pos hW]))
    (lt_min (by linarith) (by linarith))
  have hδ_lo : tMin hW < -δ := by
    linarith [show δ ≤ -tMin hW / 2 from (min_le_left _ _).trans (min_le_left _ _), tMin_neg hW]
  have hδ_hi : δ < tMax hW := by
    linarith [show δ ≤ tMax hW / 2 from (min_le_left _ _).trans (min_le_right _ _), tMax_pos hW]
  have hδ_lt1 : δ < δ₁ :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hδ_lt2 : δ < δ₂ :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  have hsub : Set.Icc (-δ) δ ⊆ Set.Ioo (tMin hW) (tMax hW) := fun t ⟨h1, h2⟩ ↦
    ⟨lt_of_lt_of_le hδ_lo h1, lt_of_le_of_lt h2 hδ_hi⟩
  let pMin : ℝ := Finset.univ.inf' ⟨⟨0, by have := hW.four_le; omega⟩, Finset.mem_univ _⟩
    fun i ↦ min (pLine hW (-δ) i) (pLine hW δ i)
  have hpMin : 0 < pMin := (Finset.lt_inf'_iff _).mpr fun i _ ↦
    lt_min ((pLine_pos_iff hW (-δ)).mpr (hsub ⟨le_refl _, by linarith⟩) i)
      ((pLine_pos_iff hW δ).mpr (hsub ⟨by linarith, le_refl _⟩) i)
  have hH2_b : ∀ t ∈ Set.Icc (-δ) δ, -(hessianConst hW + θ) ≤ entropyDeriv2 hW t ∧
      entropyDeriv2 hW t ≤ -(hessianConst hW - θ) := fun t ht ↦ by
    have hb := hH2_ball (by rw [Real.dist_eq, sub_zero]; exact (abs_le.mpr ht).trans_lt hδ_lt1)
    have h0 : entropyDeriv2 hW 0 = -hessianConst hW := by simp [entropyDeriv2, hessianConst, pLine]
    rw [Real.dist_eq, h0, abs_sub_lt_iff] at hb; constructor <;> linarith
  have hquad : ∀ (c k : ℝ), (∀ s ∈ Set.Icc (-δ) δ, 0 ≤ c * entropyDeriv2 hW s + k) →
      ∀ t ∈ Set.Icc (-δ) δ, 0 ≤ c * (entropy hW t - growthCoeffA hW) + (k / 2) * t ^ 2 :=
    fun c k hnn ↦ nonneg_of_second_deriv_nonneg hδ
      (f' := fun s ↦ c * entropyDeriv hW s + k * s) (f'' := fun s ↦ c * entropyDeriv2 hW s + k)
      (by simp [entropy, pLine, growthCoeffA_def])
      (by simp [entropyDeriv, pLine, sum_detColSum_mul_log_growthProb hW])
      (fun s hs ↦ by
        have h1 := ((hasDerivAt_entropy hW (hsub hs)).sub_const (growthCoeffA hW)).const_mul c
        convert h1.add ((hasDerivAt_pow 2 s).const_mul (k / 2)) using 1; ring)
      (fun s hs ↦ ((hasDerivAt_entropyDeriv hW (hsub hs)).const_mul c).add
        (by simpa using (hasDerivAt_id s).const_mul k)) hnn
  refine ⟨δ, pMin, hδ, hpMin, hδ_lo, hδ_hi, fun t ht i ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hle :=
      Finset.inf'_le (f := fun j ↦ min (pLine hW (-δ) j) (pLine hW δ j)) (Finset.mem_univ i)
    rcases le_or_gt (0 : ℝ) (detColSum W i : ℝ) with hd | hd
    · exact le_trans (le_trans hle (min_le_left _ _)) (by dsimp only [pLine]; nlinarith [ht.1])
    · exact le_trans (le_trans hle (min_le_right _ _)) (by dsimp only [pLine]; nlinarith [ht.2])
  · have hb := hpref_ball (by rw [Real.dist_eq, sub_zero]; exact (abs_le.mpr ht).trans_lt hδ_lt2)
    simp only [Real.dist_eq, pLine, zero_mul, add_zero] at hb
    rw [abs_sub_lt_iff] at hb; dsimp only [pLine]; constructor <;> linarith
  · have hlo := hquad 1 (hessianConst hW + θ) (fun s hs ↦ by linarith [(hH2_b s hs).1]) t ht
    have hhi := hquad (-1) (-(hessianConst hW - θ)) (fun s hs ↦ by linarith [(hH2_b s hs).2]) t ht
    constructor <;> linarith

end EntropyAnalysis

/-! ### 3. Multinomial entropy bound and Stirling formula -/

section MultinomialStirling

variable {N : ℕ}

private theorem multinomial_le_exp_entropy {d : ℕ} (hd : 0 < d) {m : Fin N → ℕ}
    (hm : ∑ j : Fin N, m j = d) :
    ((d.factorial / ∏ j : Fin N, (m j).factorial : ℕ) : ℝ) ≤
      Real.exp ((d : ℝ) * (-∑ j : Fin N, ((m j : ℝ) / (d : ℝ)) *
        Real.log ((m j : ℝ) / (d : ℝ)))) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let p : Fin N → ℝ := fun j ↦ (m j : ℝ) / (d : ℝ)
  have hp_sum : ∑ j : Fin N, p j = 1 := by
    simp only [p, ← Finset.sum_div]
    rw [show (∑ j : Fin N, (m j : ℝ)) = (d : ℝ) by exact_mod_cast hm, div_self hdR.ne']
  rw [show d.factorial / ∏ j : Fin N, (m j).factorial = Nat.multinomial Finset.univ m by
    rw [Nat.multinomial, hm]]
  have hpow := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin N)) p d
  rw [hp_sum, one_pow] at hpow
  have hsingle : (Nat.multinomial Finset.univ m : ℝ) * ∏ j : Fin N, (p j) ^ m j ≤ 1 := by
    rw [hpow]
    exact Finset.single_le_sum
      (f := fun k ↦ (Nat.multinomial Finset.univ k : ℝ) * ∏ j : Fin N, (p j) ^ k j)
      (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (Finset.prod_nonneg fun j _ ↦ pow_nonneg (div_nonneg (Nat.cast_nonneg _) hdR.le) _))
      (Finset.mem_piAntidiag.mpr ⟨hm, fun _ _ ↦ Finset.mem_univ _⟩)
  have hprod_eq : (∏ j : Fin N, (p j) ^ m j) =
      Real.exp (-((d : ℝ) * (-∑ j : Fin N, p j * Real.log (p j)))) := by
    have hterm : ∀ j : Fin N,
        (p j) ^ m j = Real.exp ((d : ℝ) * (p j * Real.log (p j))) := fun j ↦ by
      by_cases hmj : m j = 0
      · simp [p, hmj]
      · have hpj : 0 < p j := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmj)) hdR
        rw [← Real.exp_log (pow_pos hpj _), Real.log_pow]
        congr 1; dsimp only [p]; field_simp [hdR.ne']
    simp_rw [hterm, ← Real.exp_sum, ← Finset.mul_sum]; congr 1; ring
  rw [hprod_eq, Real.exp_neg] at hsingle
  have hexp_pos := Real.exp_pos ((d : ℝ) * (-∑ j : Fin N, p j * Real.log (p j)))
  have hmul := mul_le_mul_of_nonneg_right hsingle hexp_pos.le
  rwa [mul_assoc, inv_mul_cancel₀ hexp_pos.ne', mul_one, one_mul] at hmul

private noncomputable def stirlingRatio (n : ℕ) : ℝ := Stirling.stirlingSeq n / Real.sqrt Real.pi

private theorem factorial_eq_stirlingRatio {n : ℕ} (hn : 0 < n) :
    (n.factorial : ℝ) =
      stirlingRatio n * Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
  have hπ : 0 < Real.pi := Real.pi_pos; have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hseq : (n.factorial : ℝ) =
      Stirling.stirlingSeq n * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
    rw [Stirling.stirlingSeq, div_mul_cancel₀ _ (by positivity)]
  rw [stirlingRatio, show Real.sqrt (2 * Real.pi * (n : ℝ)) = Real.sqrt Real.pi *
    Real.sqrt (2 * (n : ℝ)) by
      rw [show 2 * Real.pi * (n : ℝ) = Real.pi * (2 * (n : ℝ)) by ring, Real.sqrt_mul hπ.le], hseq]
  field_simp [(Real.sqrt_pos.mpr hπ).ne']

private theorem multinomial_stirling_eq (hN : 1 ≤ N) {d : ℕ} (hd : 0 < d) {m : Fin N → ℕ}
    (hm : ∑ j : Fin N, m j = d) (hm_pos : ∀ j : Fin N, 0 < m j) :
    ((d.factorial / ∏ j : Fin N, (m j).factorial : ℕ) : ℝ) =
      (stirlingRatio d / ∏ j : Fin N, stirlingRatio (m j)) *
        ((Real.sqrt (2 * Real.pi * (d : ℝ)) ^ (N - 1) *
          Real.sqrt (∏ j : Fin N, (m j : ℝ) / (d : ℝ)))⁻¹ *
        Real.exp ((d : ℝ) * (-∑ j : Fin N,
          ((m j : ℝ) / (d : ℝ)) * Real.log ((m j : ℝ) / (d : ℝ))))) := by
  have hπ : 0 < Real.pi := Real.pi_pos; have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let p : Fin N → ℝ := fun j ↦ (m j : ℝ) / (d : ℝ)
  have hp_pos : ∀ j : Fin N, 0 < p j := fun j ↦ div_pos (Nat.cast_pos.mpr (hm_pos j)) hdR
  have hdvd : (∏ j : Fin N, (m j).factorial) ∣ d.factorial := by
    rw [← hm]; exact Nat.prod_factorial_dvd_factorial_sum Finset.univ m
  rw [Nat.cast_div hdvd (by positivity), Nat.cast_prod, factorial_eq_stirlingRatio hd]
  have hprod_fact : (∏ j : Fin N, ((m j).factorial : ℝ)) =
      (∏ j : Fin N, stirlingRatio (m j)) * (∏ j : Fin N, Real.sqrt (2 * Real.pi * (m j : ℝ))) *
        (∏ j : Fin N, ((m j : ℝ) / Real.exp 1) ^ m j) := by
    simp_rw [fun j ↦ factorial_eq_stirlingRatio (hm_pos j), Finset.prod_mul_distrib]
  have hsqrt_prod : (∏ j : Fin N, Real.sqrt (2 * Real.pi * (m j : ℝ))) =
      Real.sqrt (2 * Real.pi * (d : ℝ)) *
        (Real.sqrt (2 * Real.pi * (d : ℝ)) ^ (N - 1) * Real.sqrt (∏ j : Fin N, p j)) := by
    have hsplit : ∀ j : Fin N, Real.sqrt (2 * Real.pi * (m j : ℝ)) =
        Real.sqrt (2 * Real.pi * (d : ℝ)) * Real.sqrt (p j) := fun j ↦ by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; dsimp only [p]; field_simp [hdR.ne']
    simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow : Real.sqrt (2 * Real.pi * (d : ℝ)) ^ N =
        Real.sqrt (2 * Real.pi * (d : ℝ)) * Real.sqrt (2 * Real.pi * (d : ℝ)) ^ (N - 1) := by
      cases N with | zero => omega | succ k => simp [pow_succ']
    rw [hpow, Real.sqrt_prod Finset.univ fun j _ ↦ (hp_pos j).le, mul_assoc]
  have hpow_ratio : ((d : ℝ) / Real.exp 1) ^ d / (∏ j : Fin N, ((m j : ℝ) / Real.exp 1) ^ m j) =
      Real.exp ((d : ℝ) * (-∑ j : Fin N, p j * Real.log (p j))) := by
    rw [show ((d : ℝ) / Real.exp 1) ^ d = ∏ j : Fin N, ((d : ℝ) / Real.exp 1) ^ m j by
      rw [Finset.prod_pow_eq_pow_sum, hm], ← Finset.prod_div_distrib]
    have hterm : ∀ j : Fin N, ((d : ℝ) / Real.exp 1) ^ m j / ((m j : ℝ) / Real.exp 1) ^ m j =
        Real.exp ((d : ℝ) * -(p j * Real.log (p j))) := fun j ↦ by
      have hmR : (0 : ℝ) < (m j : ℝ) := Nat.cast_pos.mpr (hm_pos j)
      rw [← div_pow, show ((d : ℝ) / Real.exp 1) / ((m j : ℝ) / Real.exp 1) = (p j)⁻¹ by
        dsimp only [p]; field_simp [hmR.ne', hdR.ne', (Real.exp_pos 1).ne'],
        ← Real.exp_log (pow_pos (inv_pos.mpr (hp_pos j)) _), Real.log_pow, Real.log_inv]
      congr 1; dsimp only [p]; field_simp [hdR.ne']
    simp_rw [hterm, ← Real.exp_sum, ← Finset.mul_sum, Finset.sum_neg_distrib]
  have h1 : Real.sqrt (2 * Real.pi * (d : ℝ)) ≠ 0 := by positivity
  have h2 : Real.sqrt (2 * Real.pi * (d : ℝ)) ^ (N - 1) ≠ 0 := by positivity
  have h3 : Real.sqrt (∏ j : Fin N, p j) ≠ 0 :=
    (Real.sqrt_pos.mpr (Finset.prod_pos fun j _ ↦ hp_pos j)).ne'
  have h4 : (∏ j : Fin N, stirlingRatio (m j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
    div_ne_zero (lt_of_lt_of_le (Real.sqrt_pos.mpr hπ)
      (Stirling.sqrt_pi_le_stirlingSeq (hm_pos j).ne')).ne' (Real.sqrt_pos.mpr hπ).ne'
  have h5 : (∏ j : Fin N, ((m j : ℝ) / Real.exp 1) ^ m j) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    fun j _ ↦ by have : (0 : ℝ) < (m j : ℝ) := Nat.cast_pos.mpr (hm_pos j); positivity
  rw [hprod_fact, hsqrt_prod, ← hpow_ratio]; dsimp only [p] at h3 ⊢; field_simp [h1, h2, h3, h4, h5]

private theorem exists_stirlingRatio_bound {θ : ℝ} (hθ : 0 < θ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k → 1 ≤ stirlingRatio k ∧ stirlingRatio k ≤ 1 + θ := by
  have htend : Filter.Tendsto (fun n ↦ stirlingRatio n) Filter.atTop (nhds 1) := by
    simpa [stirlingRatio, div_self (Real.sqrt_pos.mpr Real.pi_pos).ne'] using
      Stirling.tendsto_stirlingSeq_sqrt_pi.div_const (Real.sqrt Real.pi)
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htend θ hθ
  refine ⟨max K₀ 1, le_max_right _ _, fun k hk ↦ ⟨?_, ?_⟩⟩
  · rw [stirlingRatio, one_le_div (Real.sqrt_pos.mpr Real.pi_pos)]
    exact Stirling.sqrt_pi_le_stirlingSeq (by have := le_trans (le_max_right K₀ 1) hk; omega)
  · have hdist := hK₀ k (le_trans (le_max_left K₀ 1) hk)
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist; linarith

end MultinomialStirling

/-! ### 4. Elementary Gaussian Riemann sum sandwich -/

section GaussianSum

private theorem sum_Ico_intervalIntegral {f : ℝ → ℝ} (hf : Continuous f) (x₀ h : ℝ)
    {a b : ℤ} (hab : a ≤ b) :
    (∑ n ∈ Finset.Ico a b, ∫ t in (x₀ + (n : ℝ) * h)..(x₀ + ((n + 1 : ℤ) : ℝ) * h), f t) =
      ∫ t in (x₀ + (a : ℝ) * h)..(x₀ + (b : ℝ) * h), f t := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + (k : ℤ) := ⟨(b - a).toNat, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hins : Finset.Ico a ((a + (k : ℤ)) + 1) =
        insert (a + (k : ℤ)) (Finset.Ico a (a + (k : ℤ))) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [show a + ((k + 1 : ℕ) : ℤ) = (a + (k : ℤ)) + 1 by push_cast; ring, hins,
      Finset.sum_insert (by simp), ih (by omega), add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

private theorem gauss_monotone {α : ℝ} (hα : 0 < α) :
    MonotoneOn (fun x : ℝ ↦ Real.exp (-α * x ^ 2)) (Set.Iic 0) := fun u hu v hv huv ↦ by
  rw [Real.exp_le_exp]
  have hsq : v ^ 2 ≤ u ^ 2 := by nlinarith [Set.mem_Iic.mp hu, Set.mem_Iic.mp hv]
  nlinarith

private theorem gauss_antitone {α : ℝ} (hα : 0 < α) :
    AntitoneOn (fun x : ℝ ↦ Real.exp (-α * x ^ 2)) (Set.Ici 0) := fun u hu v hv huv ↦ by
  rw [Real.exp_le_exp]
  have hsq : u ^ 2 ≤ v ^ 2 := by nlinarith [Set.mem_Ici.mp hu, Set.mem_Ici.mp hv]
  nlinarith

private theorem mul_le_intervalIntegral {f : ℝ → ℝ} (hf : Continuous f) {c u v : ℝ} (huv : u ≤ v)
    (h : ∀ t ∈ Set.Icc u v, c ≤ f t) : (v - u) * c ≤ ∫ t in u..v, f t := by
  rw [show (v - u) * c = ∫ _t in u..v, c by rw [intervalIntegral.integral_const, smul_eq_mul]]
  exact intervalIntegral.integral_mono_on huv (continuous_const.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _) h

private theorem intervalIntegral_le_mul {f : ℝ → ℝ} (hf : Continuous f) {c u v : ℝ} (huv : u ≤ v)
    (h : ∀ t ∈ Set.Icc u v, f t ≤ c) : (∫ t in u..v, f t) ≤ (v - u) * c := by
  rw [show (v - u) * c = ∫ _t in u..v, c by rw [intervalIntegral.integral_const, smul_eq_mul]]
  exact intervalIntegral.integral_mono_on huv (hf.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) h

private theorem floor_pivot_bounds (x₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    x₀ + ((⌊-x₀ / h⌋ : ℤ) : ℝ) * h ≤ 0 ∧ 0 < x₀ + ((⌊-x₀ / h⌋ + 1 : ℤ) : ℝ) * h := by
  have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (-x₀ / h)) hh.le
  have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (-x₀ / h)) hh
  rw [div_mul_cancel₀ _ hh.ne'] at h1 h2; exact ⟨by linarith, by push_cast; linarith⟩

private theorem gaussian_sum_le {α : ℝ} (hα : 0 < α) (x₀ : ℝ) {h : ℝ} (hh : 0 < h) (a b : ℤ) :
    h * (∑ n ∈ Finset.Icc a b, Real.exp (-α * (x₀ + (n : ℝ) * h) ^ 2)) ≤
      Real.sqrt (Real.pi / α) + 2 * h := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (-α * x ^ 2)
  have hf_cont : Continuous f := Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
  have hf_int : MeasureTheory.Integrable f := integrable_exp_neg_mul_sq hα
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦ (Real.exp_pos _).le
  let k₀ : ℤ := ⌊-x₀ / h⌋
  obtain ⟨hk₀_le, hk₀_gt⟩ := floor_pivot_bounds x₀ hh
  let L : Finset ℤ := Finset.Ico a (min (b + 1) k₀)
  let M : Finset ℤ := (Finset.Icc a b).filter fun n ↦ n = k₀ ∨ n = k₀ + 1
  let R : Finset ℤ := Finset.Icc (max a (k₀ + 2)) b
  have hpart : Finset.Icc a b = (L ∪ M) ∪ R := by
    ext n; simp only [Finset.mem_union, L, M, R, Finset.mem_Icc, Finset.mem_Ico, Finset.mem_filter]
    omega
  have hd1 : Disjoint L M := Finset.disjoint_left.mpr fun n h1 h2 ↦ by
    simp only [L, M, Finset.mem_Ico, Finset.mem_filter] at h1 h2; omega
  have hd2 : Disjoint (L ∪ M) R := Finset.disjoint_left.mpr fun n h1 h2 ↦ by
    simp only [Finset.mem_union, L, M, R, Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc]
      at h1 h2
    omega
  have hM_le : (∑ n ∈ M, h * f (x₀ + (n : ℝ) * h)) ≤ 2 * h := by
    have h1 : (∑ n ∈ M, h * f (x₀ + (n : ℝ) * h)) ≤ ∑ _n ∈ M, h := Finset.sum_le_sum fun n _ ↦ by
      have : f (x₀ + (n : ℝ) * h) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x₀ + (n : ℝ) * h)])
      nlinarith
    have hcard : (M.card : ℝ) ≤ 2 := by
      have hsub : M ⊆ ({k₀, k₀ + 1} : Finset ℤ) := fun n hn ↦ by
        simp only [M, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hn ⊢
        exact hn.2
      exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_le_two
    rw [Finset.sum_const, nsmul_eq_mul] at h1; nlinarith
  have hL_le : (∑ n ∈ L, h * f (x₀ + (n : ℝ) * h)) ≤ ∫ t in Set.Iic (0 : ℝ), f t := by
    rcases le_or_gt a (min (b + 1) k₀) with hle | hgt
    · calc (∑ n ∈ L, h * f (x₀ + (n : ℝ) * h))
          ≤ ∑ n ∈ L, ∫ t in (x₀ + (n : ℝ) * h)..(x₀ + ((n + 1 : ℤ) : ℝ) * h), f t :=
            Finset.sum_le_sum fun n hn ↦ by
              have hright : x₀ + ((n + 1 : ℤ) : ℝ) * h ≤ 0 := by
                have : ((n + 1 : ℤ) : ℝ) ≤ (k₀ : ℝ) := by
                  exact_mod_cast Int.add_one_le_iff.mpr
                    (lt_of_lt_of_le (Finset.mem_Ico.mp hn).2 (min_le_right _ _))
                nlinarith
              have hstep : x₀ + (n : ℝ) * h ≤ x₀ + ((n + 1 : ℤ) : ℝ) * h := by push_cast; linarith
              have hle' := mul_le_intervalIntegral hf_cont hstep fun t ht ↦
                gauss_monotone hα (le_trans hstep hright) (le_trans ht.2 hright) ht.1
              rwa [show x₀ + ((n + 1 : ℤ) : ℝ) * h - (x₀ + (n : ℝ) * h) = h by push_cast; ring]
                at hle'
        _ = ∫ t in Set.Ioc (x₀ + (a : ℝ) * h) (x₀ + ((min (b + 1) k₀ : ℤ) : ℝ) * h), f t := by
            rw [sum_Ico_intervalIntegral hf_cont x₀ h hle, intervalIntegral.integral_of_le]
            have : (a : ℝ) ≤ ((min (b + 1) k₀ : ℤ) : ℝ) := by exact_mod_cast hle
            nlinarith
        _ ≤ ∫ t in Set.Iic (0 : ℝ), f t :=
            MeasureTheory.setIntegral_mono_set hf_int.integrableOn
              (Filter.Eventually.of_forall hf_nn) (Filter.Eventually.of_forall fun t ht ↦ by
                have : ((min (b + 1) k₀ : ℤ) : ℝ) ≤ (k₀ : ℝ) := by
                  exact_mod_cast min_le_right (b + 1) k₀
                exact Set.mem_Iic.mpr (le_trans ht.2 (by nlinarith)))
    · rw [show L = ∅ from Finset.Ico_eq_empty_of_le hgt.le, Finset.sum_empty]
      exact MeasureTheory.setIntegral_nonneg measurableSet_Iic fun x _ ↦ hf_nn x
  have hR_le : (∑ n ∈ R, h * f (x₀ + (n : ℝ) * h)) ≤ ∫ t in Set.Ioi (0 : ℝ), f t := by
    let c : ℤ := max a (k₀ + 2)
    rcases le_or_gt c b with hle | hgt
    · have hshift : (∑ n ∈ R, ∫ t in (x₀ + ((n - 1 : ℤ) : ℝ) * h)..(x₀ + (n : ℝ) * h), f t) =
          ∑ m ∈ Finset.Ico (c - 1) b,
            ∫ t in (x₀ + (m : ℝ) * h)..(x₀ + ((m + 1 : ℤ) : ℝ) * h), f t :=
        Finset.sum_bij (fun n _ ↦ n - 1)
          (fun n hn ↦ by rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ico]; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun m hm ↦ by
            rw [Finset.mem_Ico] at hm; exact ⟨m + 1, Finset.mem_Icc.mpr (by omega), by omega⟩)
          (fun n _ ↦ by congr 2; push_cast; ring)
      calc (∑ n ∈ R, h * f (x₀ + (n : ℝ) * h))
          ≤ ∑ n ∈ R, ∫ t in (x₀ + ((n - 1 : ℤ) : ℝ) * h)..(x₀ + (n : ℝ) * h), f t :=
            Finset.sum_le_sum fun n hn ↦ by
              have hleft : 0 ≤ x₀ + ((n - 1 : ℤ) : ℝ) * h := by
                have := le_trans (le_max_right a (k₀ + 2)) (Finset.mem_Icc.mp hn).1
                have : ((k₀ + 1 : ℤ) : ℝ) ≤ ((n - 1 : ℤ) : ℝ) := by
                  exact_mod_cast (by omega : k₀ + 1 ≤ n - 1)
                nlinarith
              have hstep : x₀ + ((n - 1 : ℤ) : ℝ) * h ≤ x₀ + (n : ℝ) * h := by push_cast; linarith
              have hle' := mul_le_intervalIntegral hf_cont hstep fun t ht ↦
                gauss_antitone hα (le_trans hleft ht.1) (le_trans hleft hstep) ht.2
              rwa [show x₀ + (n : ℝ) * h - (x₀ + ((n - 1 : ℤ) : ℝ) * h) = h by push_cast; ring]
                at hle'
        _ = ∫ t in Set.Ioc (x₀ + ((c - 1 : ℤ) : ℝ) * h) (x₀ + (b : ℝ) * h), f t := by
            rw [hshift, sum_Ico_intervalIntegral hf_cont x₀ h (by omega),
              intervalIntegral.integral_of_le]
            have : ((c - 1 : ℤ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : c - 1 ≤ b)
            nlinarith
        _ ≤ ∫ t in Set.Ioi (0 : ℝ), f t :=
            MeasureTheory.setIntegral_mono_set hf_int.integrableOn
              (Filter.Eventually.of_forall hf_nn) (Filter.Eventually.of_forall fun t ht ↦ by
                have : ((k₀ + 1 : ℤ) : ℝ) ≤ ((c - 1 : ℤ) : ℝ) := by
                  exact_mod_cast (by dsimp only [c]; omega : k₀ + 1 ≤ c - 1)
                exact Set.mem_Ioi.mpr (by nlinarith [ht.1]))
    · rw [show R = ∅ from Finset.Icc_eq_empty_of_lt hgt, Finset.sum_empty]
      exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hf_nn x
  have hcompl := MeasureTheory.integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hf_int
  rw [Set.compl_Iic, integral_gaussian α] at hcompl
  rw [Finset.mul_sum, hpart, Finset.sum_union hd2, Finset.sum_union hd1]
  change (∑ n ∈ L, h * f (x₀ + (n : ℝ) * h)) + (∑ n ∈ M, h * f (x₀ + (n : ℝ) * h)) +
      (∑ n ∈ R, h * f (x₀ + (n : ℝ) * h)) ≤ Real.sqrt (Real.pi / α) + 2 * h
  linarith

private theorem gaussian_sum_ge {α : ℝ} (hα : 0 < α) (x₀ : ℝ) {h M : ℝ} (hh : 0 < h)
    (hM : h ≤ M) {a b : ℤ} (ha : x₀ + (a : ℝ) * h ≤ -M) (hb : M ≤ x₀ + (b : ℝ) * h) :
    (∫ t in (-M)..M, Real.exp (-α * t ^ 2)) - h ≤
      h * (∑ n ∈ Finset.Icc a b, Real.exp (-α * (x₀ + (n : ℝ) * h) ^ 2)) := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (-α * x ^ 2)
  have hf_cont : Continuous f := Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦ (Real.exp_pos _).le
  let k₀ : ℤ := ⌊-x₀ / h⌋
  obtain ⟨hk₀_le, hk₀_gt⟩ := floor_pivot_bounds x₀ hh
  have hk₀_up : x₀ + ((k₀ + 1 : ℤ) : ℝ) * h ≤ h := by push_cast; linarith
  have ha_le : a ≤ k₀ := by
    have : a < k₀ + 1 := by exact_mod_cast (by nlinarith : (a : ℝ) < ((k₀ + 1 : ℤ) : ℝ))
    omega
  have hb_ge : k₀ + 1 ≤ b := by exact_mod_cast (by nlinarith : ((k₀ + 1 : ℤ) : ℝ) ≤ (b : ℝ))
  have hM_le : (∫ t in (-M)..M, f t) ≤ ∫ t in (x₀ + (a : ℝ) * h)..(x₀ + (b : ℝ) * h), f t := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    exact MeasureTheory.setIntegral_mono_set (integrable_exp_neg_mul_sq hα).integrableOn
      (Filter.Eventually.of_forall hf_nn) (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc ha hb))
  have hsplit : (∫ t in (x₀ + (a : ℝ) * h)..(x₀ + (b : ℝ) * h), f t) =
      (∫ t in (x₀ + (a : ℝ) * h)..(x₀ + (k₀ : ℝ) * h), f t) +
      (∫ t in (x₀ + (k₀ : ℝ) * h)..(x₀ + ((k₀ + 1 : ℤ) : ℝ) * h), f t) +
      (∫ t in (x₀ + ((k₀ + 1 : ℤ) : ℝ) * h)..(x₀ + (b : ℝ) * h), f t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable _ _)
      (hf_cont.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)]
  have hL : (∫ t in (x₀ + (a : ℝ) * h)..(x₀ + (k₀ : ℝ) * h), f t) ≤
      ∑ m ∈ Finset.Icc a k₀, h * f (x₀ + (m : ℝ) * h) := by
    rw [← sum_Ico_intervalIntegral hf_cont x₀ h ha_le]
    calc _ ≤ ∑ n ∈ Finset.Ico a k₀, h * f (x₀ + ((n + 1 : ℤ) : ℝ) * h) :=
          Finset.sum_le_sum fun n hn ↦ by
            have hright : x₀ + ((n + 1 : ℤ) : ℝ) * h ≤ 0 := by
              have : ((n + 1 : ℤ) : ℝ) ≤ (k₀ : ℝ) := by
                exact_mod_cast Int.add_one_le_iff.mpr (Finset.mem_Ico.mp hn).2
              nlinarith
            have hle' := intervalIntegral_le_mul hf_cont
              (u := x₀ + (n : ℝ) * h) (v := x₀ + ((n + 1 : ℤ) : ℝ) * h) (by push_cast; linarith)
              fun t ht ↦ gauss_monotone hα (le_trans ht.2 hright) hright ht.2
            rwa [show x₀ + ((n + 1 : ℤ) : ℝ) * h - (x₀ + (n : ℝ) * h) = h by push_cast; ring]
              at hle'
      _ = ∑ m ∈ Finset.Ioc a k₀, h * f (x₀ + (m : ℝ) * h) :=
          Finset.sum_bij (fun n _ ↦ n + 1)
            (fun n hn ↦ by rw [Finset.mem_Ico] at hn; rw [Finset.mem_Ioc]; omega)
            (fun _ _ _ _ h ↦ by omega)
            (fun m hm ↦ by
              rw [Finset.mem_Ioc] at hm; exact ⟨m - 1, Finset.mem_Ico.mpr (by omega), by omega⟩)
            (fun _ _ ↦ rfl)
      _ ≤ ∑ m ∈ Finset.Icc a k₀, h * f (x₀ + (m : ℝ) * h) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun m hm ↦ by rw [Finset.mem_Ioc] at hm; rw [Finset.mem_Icc]; omega)
            fun _ _ _ ↦ mul_nonneg hh.le (hf_nn _)
  have hMid : (∫ t in (x₀ + (k₀ : ℝ) * h)..(x₀ + ((k₀ + 1 : ℤ) : ℝ) * h), f t) ≤ h := by
    have hle' := intervalIntegral_le_mul hf_cont (c := 1)
      (u := x₀ + (k₀ : ℝ) * h) (v := x₀ + ((k₀ + 1 : ℤ) : ℝ) * h) (by push_cast; linarith)
      fun t _ ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    rwa [show x₀ + ((k₀ + 1 : ℤ) : ℝ) * h - (x₀ + (k₀ : ℝ) * h) = h by push_cast; ring,
      mul_one] at hle'
  have hR : (∫ t in (x₀ + ((k₀ + 1 : ℤ) : ℝ) * h)..(x₀ + (b : ℝ) * h), f t) ≤
      ∑ m ∈ Finset.Icc (k₀ + 1) b, h * f (x₀ + (m : ℝ) * h) := by
    rw [← sum_Ico_intervalIntegral hf_cont x₀ h hb_ge]
    calc _ ≤ ∑ n ∈ Finset.Ico (k₀ + 1) b, h * f (x₀ + (n : ℝ) * h) :=
          Finset.sum_le_sum fun n hn ↦ by
            have hleft : 0 ≤ x₀ + (n : ℝ) * h := by
              have : ((k₀ + 1 : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
              nlinarith
            have hle' := intervalIntegral_le_mul hf_cont
              (u := x₀ + (n : ℝ) * h) (v := x₀ + ((n + 1 : ℤ) : ℝ) * h) (by push_cast; linarith)
              fun t ht ↦ gauss_antitone hα hleft (le_trans hleft ht.1) ht.1
            rwa [show x₀ + ((n + 1 : ℤ) : ℝ) * h - (x₀ + (n : ℝ) * h) = h by push_cast; ring]
              at hle'
      _ ≤ ∑ m ∈ Finset.Icc (k₀ + 1) b, h * f (x₀ + (m : ℝ) * h) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun m hm ↦ by rw [Finset.mem_Ico] at hm; rw [Finset.mem_Icc]; omega)
            fun _ _ _ ↦ mul_nonneg hh.le (hf_nn _)
  have htot : (∑ m ∈ Finset.Icc a k₀, h * f (x₀ + (m : ℝ) * h)) +
      (∑ m ∈ Finset.Icc (k₀ + 1) b, h * f (x₀ + (m : ℝ) * h)) =
      h * ∑ n ∈ Finset.Icc a b, f (x₀ + (n : ℝ) * h) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1 h2; omega),
      show Finset.Icc a k₀ ∪ Finset.Icc (k₀ + 1) b = Finset.Icc a b by
        ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega, Finset.mul_sum]
  change (∫ t in (-M)..M, f t) - h ≤ h * ∑ n ∈ Finset.Icc a b, f (x₀ + (n : ℝ) * h)
  linarith

end GaussianSum

/-! ### 5. Main asymptotic theorems for the period sequence -/

section MainAsymptotics

variable {N : ℕ}

private noncomputable def asympTarget {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    (q : ℕ) : ℝ :=
  Real.exp (growthCoeffB hW) * ((fanoIndex W * q : ℝ) ^ (-((N - 2 : ℝ) / 2))) *
    Real.exp (growthCoeffA hW * (fanoIndex W * q : ℝ))

private theorem asympTarget_pos {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    {q : ℕ} (hq : 0 < q) : 0 < asympTarget hW q := by
  have hd : 0 < (fanoIndex W * q : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hW.fanoIndex_pos) (Nat.cast_pos.mpr hq)
  exact mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hd _)) (Real.exp_pos _)

private theorem log_asympTarget {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    {q : ℕ} (hq : 0 < q) :
    Real.log (asympTarget hW q) =
      growthCoeffA hW * (fanoIndex W * q : ℝ) -
        ((N - 2 : ℝ) / 2) * Real.log (fanoIndex W * q : ℝ) + growthCoeffB hW := by
  have hd : 0 < (fanoIndex W * q : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hW.fanoIndex_pos) (Nat.cast_pos.mpr hq)
  dsimp only [asympTarget]
  rw [Real.log_mul (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hd _)).ne' (Real.exp_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hd _).ne',
    Real.log_exp, Real.log_exp, Real.log_rpow hd]
  ring

private theorem asympTarget_eq_sqrt_form {W : Matrix (Fin 2) (Fin N) ℤ}
    (hW : IsAdmissibleWeight W) {q : ℕ} (hq : 0 < q) :
    let d : ℝ := (fanoIndex W * q : ℝ)
    asympTarget hW q =
      ((Real.sqrt (2 * Real.pi * d) ^ (N - 1) *
        Real.sqrt (∏ i : Fin N, growthProb hW i))⁻¹ *
        ((fanoIndex W : ℝ) * Real.sqrt d * Real.sqrt (2 * Real.pi / hessianConst hW))) *
        Real.exp (growthCoeffA hW * d) := by
  intro d
  have hN : 4 ≤ N := hW.four_le
  have hℓ : (0 : ℝ) < (fanoIndex W : ℝ) := Nat.cast_pos.mpr hW.fanoIndex_pos
  have hd : 0 < d := mul_pos hℓ (Nat.cast_pos.mpr hq)
  have hP : 0 < ∏ i : Fin N, growthProb hW i := Finset.prod_pos fun i _ ↦ growthProb_pos hW i
  have hC : 0 < hessianConst hW := hessianConst_pos hW
  have hπ : 0 < Real.pi := Real.pi_pos
  refine Real.log_injOn_pos (Set.mem_Ioi.mpr (asympTarget_pos hW hq))
    (Set.mem_Ioi.mpr (by positivity)) ?_
  rw [log_asympTarget hW hq, growthCoeffB_def]
  have hsum_div :
      (∑ i : Fin N, (detColSum W i : ℝ) ^ 2 / ((fanoIndex W : ℝ) ^ 2 * growthProb hW i)) =
        hessianConst hW / (fanoIndex W : ℝ) ^ 2 := by
    rw [hessianConst, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [div_div, mul_comm]
  rw [hsum_div, Real.log_div hC.ne' (pow_ne_zero 2 hℓ.ne'), Real.log_pow,
    ← Real.log_prod fun i _ ↦ (growthProb_pos hW i).ne']
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  conv_rhs =>
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (by positivity), Real.log_inv,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_sqrt (by positivity),
      Real.log_mul (by positivity) hd.ne', Real.log_sqrt hP.le, hN1,
      Real.log_mul (mul_pos hℓ (Real.sqrt_pos.mpr hd)).ne' (by positivity),
      Real.log_mul hℓ.ne' (Real.sqrt_pos.mpr hd).ne',
      Real.log_sqrt hd.le, Real.log_sqrt (by positivity), Real.log_div (by positivity) hC.ne',
      Real.log_exp]
  dsimp only [d]; push_cast; ring

private theorem exists_small_param {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (N : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 / 2 ∧ θ < C / 2 ∧
      (1 + θ) ^ 2 * Real.sqrt (C / (C - θ)) + 2 * θ < 1 + ε ∧
      1 - ε < ((1 + θ) ^ N)⁻¹ * (1 - θ) * Real.sqrt (C / (C + θ)) - θ := by
  let hiFun : ℝ → ℝ := fun θ ↦ (1 + θ) ^ 2 * Real.sqrt (C / (C - θ)) + 2 * θ
  let loFun : ℝ → ℝ := fun θ ↦ ((1 + θ) ^ N)⁻¹ * (1 - θ) * Real.sqrt (C / (C + θ)) - θ
  have hhi_cont : ContinuousAt hiFun 0 := (((continuousAt_const.add continuousAt_id).pow 2).mul
    (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.div
      (continuousAt_const.sub continuousAt_id) (by simpa using hC.ne')))).add
    (continuousAt_const.mul continuousAt_id)
  have hlo_cont : ContinuousAt loFun 0 :=
    (((((continuousAt_const.add continuousAt_id).pow N).inv₀ (by simp)).mul
      (continuousAt_const.sub continuousAt_id)).mul (Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.div (continuousAt_const.add continuousAt_id)
        (by simpa using hC.ne')))).sub continuousAt_id
  obtain ⟨r₁, hr₁, hhi_b⟩ := Metric.continuousAt_iff.mp hhi_cont ε hε
  obtain ⟨r₂, hr₂, hlo_b⟩ := Metric.continuousAt_iff.mp hlo_cont ε hε
  let θ : ℝ := min (min (1 / 3) (C / 3)) (min (r₁ / 2) (r₂ / 2))
  have hθ_pos : 0 < θ :=
    lt_min (lt_min (by norm_num) (by linarith)) (lt_min (by linarith) (by linarith))
  have hb1 := hhi_b (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
    exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith))
  have hb2 := hlo_b (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
    exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith))
  rw [Real.dist_eq, show hiFun 0 = 1 by simp [hiFun, div_self hC.ne'], abs_sub_lt_iff] at hb1
  rw [Real.dist_eq, show loFun 0 = 1 by simp [loFun, div_self hC.ne'], abs_sub_lt_iff] at hb2
  exact ⟨θ, hθ_pos, lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by norm_num),
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith),
    by linarith, by linarith⟩

private theorem eventually_tail_div_lt {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    {t₀ : ℝ} (ht₀ : ∀ (q : ℕ), 0 < q → ∀ (n : ℤ) (i : Fin N),
      (paramCoeff W q n i : ℝ) / (fanoIndex W * q : ℝ) =
        pLine hW (t₀ + (n : ℝ) / ((fanoIndex W : ℝ) * (fanoIndex W * q : ℝ))) i)
    {δ θ : ℝ} (hδ : 0 < δ) (hδ_lo : tMin hW < -δ) (hδ_hi : δ < tMax hW) (hθ : 0 < θ) :
    ∀ᶠ q : ℕ in Filter.atTop,
      let d : ℕ := fanoIndex W * q
      let S : Finset ℤ := (Finset.Icc ⌊(tMin hW - t₀) * ((fanoIndex W : ℝ) * (d : ℝ))⌋
        ⌈(tMax hW - t₀) * ((fanoIndex W : ℝ) * (d : ℝ))⌉).filter
          fun n ↦ ∀ i : Fin N, 0 ≤ paramCoeff W q n i
      let tail : Finset ℤ := S.filter fun n ↦ δ < |t₀ + (n : ℝ) / ((fanoIndex W : ℝ) * (d : ℝ))|
      (∑ n ∈ tail,
        ((d.factorial / ∏ i : Fin N, ((paramCoeff W q n i).toNat).factorial : ℕ) : ℝ)) /
        asympTarget hW q < θ := by
  obtain ⟨η, hη, hgap⟩ := entropy_tail_gap hW hδ hδ_lo hδ_hi
  have hℓ : (0 : ℝ) < (fanoIndex W : ℝ) := Nat.cast_pos.mpr hW.fanoIndex_pos
  have hN : 4 ≤ N := hW.four_le
  let Kc : ℝ := Real.exp (-growthCoeffB hW) *
    ((tMax hW - tMin hW) * (fanoIndex W : ℝ) + 3) / η ^ (N + 1)
  have htend0 : Filter.Tendsto (fun q : ℕ ↦ Kc * ((η * (fanoIndex W * q : ℝ)) ^ (N + 1) *
      Real.exp (-(η * (fanoIndex W * q : ℝ))))) Filter.atTop (nhds 0) := by
    have hlin := Filter.Tendsto.const_mul_atTop hη
      (Filter.Tendsto.const_mul_atTop hℓ tendsto_natCast_atTop_atTop)
    simpa [mul_zero] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N + 1)).comp hlin).const_mul Kc
  filter_upwards [htend0.eventually (gt_mem_nhds hθ), Filter.eventually_ge_atTop 1] with q hlt hq1
  have hq : 0 < q := by omega
  let d : ℕ := fanoIndex W * q
  have hd_nat : 0 < d := Nat.mul_pos hW.fanoIndex_pos hq
  have hdR : (d : ℝ) = (fanoIndex W : ℝ) * (q : ℝ) := by dsimp only [d]; push_cast; rfl
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_nat
  let nMin : ℤ := ⌊(tMin hW - t₀) * ((fanoIndex W : ℝ) * (d : ℝ))⌋
  let nMax : ℤ := ⌈(tMax hW - t₀) * ((fanoIndex W : ℝ) * (d : ℝ))⌉
  let S : Finset ℤ := (Finset.Icc nMin nMax).filter fun n ↦ ∀ i : Fin N, 0 ≤ paramCoeff W q n i
  let tail : Finset ℤ := S.filter fun n ↦ δ < |t₀ + (n : ℝ) / ((fanoIndex W : ℝ) * (d : ℝ))|
  have hterm : ∀ n ∈ tail,
      ((d.factorial / ∏ i : Fin N, ((paramCoeff W q n i).toNat).factorial : ℕ) : ℝ) ≤
        Real.exp (growthCoeffA hW * (d : ℝ)) * Real.exp (-η * (d : ℝ)) := fun n hn ↦ by
    rw [Finset.mem_filter] at hn
    have hnn : ∀ i : Fin N, 0 ≤ paramCoeff W q n i := (Finset.mem_filter.mp hn.1).2
    have hsum_m : ∑ i : Fin N, (paramCoeff W q n i).toNat = d := by
      have hZ : (∑ i : Fin N, ((paramCoeff W q n i).toNat : ℤ)) = (d : ℤ) := by
        simp_rw [fun i ↦ Int.toNat_of_nonneg (hnn i)]; exact sum_paramCoeff hW q n
      exact_mod_cast hZ
    let tn : ℝ := t₀ + (n : ℝ) / ((fanoIndex W : ℝ) * (d : ℝ))
    have hp_eq : ∀ i : Fin N, ((paramCoeff W q n i).toNat : ℝ) / (d : ℝ) = pLine hW tn i :=
      fun i ↦ by
        dsimp only [tn]
        rw [show ((paramCoeff W q n i).toNat : ℝ) = (paramCoeff W q n i : ℝ) by
          exact_mod_cast Int.toNat_of_nonneg (hnn i), hdR]
        exact ht₀ q hq n i
    have hmult := multinomial_le_exp_entropy hd_nat hsum_m; simp_rw [hp_eq] at hmult
    have htn_mem : tn ∈ Set.Icc (tMin hW) (tMax hW) := (pLine_nonneg_iff hW tn).mp fun i ↦ by
      rw [← hp_eq i]; exact div_nonneg (Nat.cast_nonneg _) (by linarith)
    calc _ ≤ Real.exp ((d : ℝ) * entropy hW tn) := hmult
      _ ≤ Real.exp ((d : ℝ) * (growthCoeffA hW - η)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hgap tn htn_mem hn.2.le) (by linarith))
      _ = Real.exp (growthCoeffA hW * (d : ℝ)) * Real.exp (-η * (d : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
  have hcard : (tail.card : ℝ) ≤ ((tMax hW - tMin hW) * (fanoIndex W : ℝ) + 3) * (d : ℝ) := by
    have hle1 : (tail.card : ℝ) ≤ ((Finset.Icc nMin nMax).card : ℝ) := by
      exact_mod_cast Finset.card_le_card
        (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hnm_le : nMin ≤ nMax := by
      have : (nMin : ℝ) ≤ (nMax : ℝ) := by
        have := Int.floor_le ((tMin hW - t₀) * ((fanoIndex W : ℝ) * (d : ℝ)))
        have := Int.le_ceil ((tMax hW - t₀) * ((fanoIndex W : ℝ) * (d : ℝ)))
        nlinarith [tMin_neg hW, tMax_pos hW, mul_pos hℓ (show (0 : ℝ) < (d : ℝ) by linarith)]
      exact_mod_cast this
    have hle2 : ((Finset.Icc nMin nMax).card : ℝ) = (nMax : ℝ) + 1 - (nMin : ℝ) := by
      rw [Int.card_Icc]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ nMax + 1 - nMin)
    have := Int.sub_one_lt_floor ((tMin hW - t₀) * ((fanoIndex W : ℝ) * (d : ℝ)))
    have := Int.ceil_lt_add_one ((tMax hW - t₀) * ((fanoIndex W : ℝ) * (d : ℝ)))
    nlinarith [tMin_neg hW, tMax_pos hW]
  have hsum_le :
      (∑ n ∈ tail, ((d.factorial / ∏ i : Fin N, ((paramCoeff W q n i).toNat).factorial : ℕ) : ℝ)) ≤
        (((tMax hW - tMin hW) * (fanoIndex W : ℝ) + 3) * (d : ℝ)) *
          (Real.exp (growthCoeffA hW * (d : ℝ)) * Real.exp (-η * (d : ℝ))) :=
    le_trans (Finset.sum_le_sum hterm) (by
      rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (by positivity))
  refine lt_of_le_of_lt ?_ hlt
  rw [div_le_iff₀ (asympTarget_pos hW hq),
    show asympTarget hW q = Real.exp (growthCoeffB hW) * ((d : ℝ) ^ (-((N - 2 : ℝ) / 2))) *
      Real.exp (growthCoeffA hW * (d : ℝ)) by simp [asympTarget, hdR]]
  have hcancel : Kc * ((η * (fanoIndex W * q : ℝ)) ^ (N + 1) *
      Real.exp (-(η * (fanoIndex W * q : ℝ)))) *
      (Real.exp (growthCoeffB hW) * ((d : ℝ) ^ (-((N - 2 : ℝ) / 2))) *
        Real.exp (growthCoeffA hW * (d : ℝ))) =
      (((tMax hW - tMin hW) * (fanoIndex W : ℝ) + 3) * (d : ℝ)) *
        ((d : ℝ) ^ N * ((d : ℝ) ^ ((N - 2 : ℝ) / 2))⁻¹) *
        (Real.exp (growthCoeffA hW * (d : ℝ)) * Real.exp (-η * (d : ℝ))) := by
    dsimp only [Kc]
    rw [← hdR, mul_pow, Real.rpow_neg (by linarith), Real.exp_neg, pow_succ (d : ℝ) N,
      show -(η * (d : ℝ)) = -η * (d : ℝ) by ring]
    field_simp [hη.ne', (Real.exp_pos (growthCoeffB hW)).ne']
  rw [hcancel]
  have hge1 : (1 : ℝ) ≤ (d : ℝ) ^ N * ((d : ℝ) ^ ((N - 2 : ℝ) / 2))⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos (by linarith) _), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith)
  have hnn_pref : 0 ≤ ((tMax hW - tMin hW) * (fanoIndex W : ℝ) + 3) * (d : ℝ) := by
    have : 0 < tMax hW - tMin hW := by linarith [tMin_neg hW, tMax_pos hW]
    positivity
  exact le_trans hsum_le (mul_le_mul_of_nonneg_right
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hge1 hnn_pref) (by positivity))

private theorem main_term_bounds {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    {t₀ : ℝ} (ht₀ : ∀ (q : ℕ), 0 < q → ∀ (n : ℤ) (i : Fin N),
      (paramCoeff W q n i : ℝ) / (fanoIndex W * q : ℝ) =
        pLine hW (t₀ + (n : ℝ) / ((fanoIndex W : ℝ) * (fanoIndex W * q : ℝ))) i)
    {θ δ pMin : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1 / 2) (hpMin : 0 < pMin)
    (hp_lo : ∀ t ∈ Set.Icc (-δ) δ, ∀ i : Fin N, pMin ≤ pLine hW t i)
    (hpref_b : ∀ t ∈ Set.Icc (-δ) δ,
      (1 - θ) * (Real.sqrt (∏ i : Fin N, growthProb hW i))⁻¹ ≤
        (Real.sqrt (∏ i : Fin N, pLine hW t i))⁻¹ ∧
      (Real.sqrt (∏ i : Fin N, pLine hW t i))⁻¹ ≤
        (1 + θ) * (Real.sqrt (∏ i : Fin N, growthProb hW i))⁻¹)
    (hH_b : ∀ t ∈ Set.Icc (-δ) δ,
      growthCoeffA hW - ((hessianConst hW + θ) / 2) * t ^ 2 ≤ entropy hW t ∧
      entropy hW t ≤ growthCoeffA hW - ((hessianConst hW - θ) / 2) * t ^ 2)
    {K : ℕ} (hK1 : 1 ≤ K)
    (hstirl : ∀ k : ℕ, K ≤ k → 1 ≤ stirlingRatio k ∧ stirlingRatio k ≤ 1 + θ)
    {q : ℕ} (hq : 0 < q) (hKd : (K : ℝ) ≤ pMin * (fanoIndex W * q : ℝ))
    {n : ℤ} (htn : t₀ + (n : ℝ) / ((fanoIndex W : ℝ) * ((fanoIndex W * q : ℕ) : ℝ)) ∈
      Set.Icc (-δ) δ) :
    let d : ℕ := fanoIndex W * q
    let h : ℝ := ((fanoIndex W : ℝ) * Real.sqrt (d : ℝ))⁻¹
    let x₀ : ℝ := Real.sqrt (d : ℝ) * t₀
    let B0 : ℝ := (Real.sqrt (2 * Real.pi * (d : ℝ)) ^ (N - 1) *
      Real.sqrt (∏ i : Fin N, growthProb hW i))⁻¹ * Real.exp (growthCoeffA hW * (d : ℝ))
    (((1 + θ) ^ N)⁻¹ * (1 - θ)) * B0 *
        Real.exp (-((hessianConst hW + θ) / 2) * (x₀ + (n : ℝ) * h) ^ 2) ≤
      ((d.factorial / ∏ i : Fin N, ((paramCoeff W q n i).toNat).factorial : ℕ) : ℝ) ∧
    ((d.factorial / ∏ i : Fin N, ((paramCoeff W q n i).toNat).factorial : ℕ) : ℝ) ≤
      (1 + θ) ^ 2 * B0 *
        Real.exp (-((hessianConst hW - θ) / 2) * (x₀ + (n : ℝ) * h) ^ 2) := by
  intro d h x₀ B0
  have hN : 4 ≤ N := hW.four_le
  have hℓ : (0 : ℝ) < (fanoIndex W : ℝ) := Nat.cast_pos.mpr hW.fanoIndex_pos
  have hd_nat : 0 < d := Nat.mul_pos hW.fanoIndex_pos hq
  have hdR : (d : ℝ) = (fanoIndex W : ℝ) * (q : ℝ) := by dsimp only [d]; push_cast; rfl
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_nat
  let tn : ℝ := t₀ + (n : ℝ) / ((fanoIndex W : ℝ) * (d : ℝ))
  have hnn : ∀ i : Fin N, 0 ≤ paramCoeff W q n i := fun i ↦ by
    have hdiv : (paramCoeff W q n i : ℝ) / (d : ℝ) = pLine hW tn i := by
      dsimp only [tn]; rw [hdR]; exact ht₀ q hq n i
    have hpos := mul_pos (lt_of_lt_of_le hpMin (hp_lo tn htn i)) hd_pos
    rw [← hdiv, div_mul_cancel₀ _ hd_pos.ne'] at hpos; exact_mod_cast hpos.le
  let m : Fin N → ℕ := fun i ↦ (paramCoeff W q n i).toNat
  have hm_sum : ∑ i : Fin N, m i = d := by
    have hZ : (∑ i : Fin N, (m i : ℤ)) = (d : ℤ) := by
      simp_rw [m, fun i ↦ Int.toNat_of_nonneg (hnn i)]; exact sum_paramCoeff hW q n
    exact_mod_cast hZ
  have hm_div : ∀ i : Fin N, (m i : ℝ) / (d : ℝ) = pLine hW tn i := fun i ↦ by
    dsimp only [tn]
    rw [show (m i : ℝ) = (paramCoeff W q n i : ℝ) by exact_mod_cast Int.toNat_of_nonneg (hnn i),
      hdR]
    exact ht₀ q hq n i
  have hm_geK : ∀ i : Fin N, K ≤ m i := fun i ↦ by
    have hp := hp_lo tn htn i; rw [← hm_div i, le_div_iff₀ hd_pos] at hp
    rw [← hdR] at hKd; exact_mod_cast le_trans hKd hp
  have hd_geK : K ≤ d := by
    have := Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨0, by omega⟩)
    have := hm_geK ⟨0, by omega⟩; omega
  have hst := multinomial_stirling_eq (by omega) hd_nat hm_sum
    (fun i ↦ lt_of_lt_of_le (by omega) (hm_geK i))
  simp_rw [hm_div] at hst
  have hprod_ge1 : (1 : ℝ) ≤ ∏ i : Fin N, stirlingRatio (m i) :=
    Finset.one_le_prod₀ fun i _ ↦ (hstirl (m i) (hm_geK i)).1
  have hst_hi : stirlingRatio d / ∏ i : Fin N, stirlingRatio (m i) ≤ 1 + θ :=
    (div_le_iff₀ (by linarith)).mpr (le_trans (hstirl d hd_geK).2 (by nlinarith))
  have hst_lo : ((1 + θ) ^ N)⁻¹ ≤ stirlingRatio d / ∏ i : Fin N, stirlingRatio (m i) := by
    have hden_le : (∏ i : Fin N, stirlingRatio (m i)) ≤ (1 + θ) ^ N :=
      le_trans (Finset.prod_le_prod₀
        (fun i _ ↦ le_trans zero_le_one (hstirl (m i) (hm_geK i)).1)
        (fun i _ ↦ (hstirl (m i) (hm_geK i)).2))
        (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    rw [le_div_iff₀ (by linarith)]
    exact le_trans (mul_le_mul_of_nonneg_left hden_le (by positivity))
      (by rw [inv_mul_cancel₀ (by positivity)]; exact (hstirl d hd_geK).1)
  have hx_eq : (x₀ + (n : ℝ) * h) ^ 2 = (d : ℝ) * tn ^ 2 := by
    have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
    have hlin : x₀ + (n : ℝ) * h = Real.sqrt (d : ℝ) * tn := by
      dsimp only [x₀, h, tn]; field_simp [hℓ.ne', (Real.sqrt_pos.mpr hd_pos).ne']; rw [hsq]; ring
    rw [hlin, mul_pow, hsq]
  have hH_lo : Real.exp (growthCoeffA hW * (d : ℝ)) *
      Real.exp (-((hessianConst hW + θ) / 2) * (x₀ + (n : ℝ) * h) ^ 2) ≤
      Real.exp ((d : ℝ) * entropy hW tn) := by
    rw [← Real.exp_add, Real.exp_le_exp, hx_eq]; nlinarith [(hH_b tn htn).1]
  have hH_hi : Real.exp ((d : ℝ) * entropy hW tn) ≤ Real.exp (growthCoeffA hW * (d : ℝ)) *
      Real.exp (-((hessianConst hW - θ) / 2) * (x₀ + (n : ℝ) * h) ^ 2) := by
    rw [← Real.exp_add, Real.exp_le_exp, hx_eq]; nlinarith [(hH_b tn htn).2]
  have hsd : 0 ≤ (Real.sqrt (2 * Real.pi * (d : ℝ)) ^ (N - 1))⁻¹ := by positivity
  have hPn : 0 ≤ (Real.sqrt (∏ i : Fin N, pLine hW tn i))⁻¹ := by positivity
  have hP0 : 0 ≤ (Real.sqrt (∏ i : Fin N, growthProb hW i))⁻¹ := by positivity
  have hsr : 0 ≤ stirlingRatio d / ∏ i : Fin N, stirlingRatio (m i) :=
    le_trans (by positivity) hst_lo
  rw [hst]; change _ ≤ _ ∧ _ ≤ _
  rw [mul_inv (Real.sqrt (2 * Real.pi * (d : ℝ)) ^ (N - 1))]
  dsimp only [B0]; rw [mul_inv (Real.sqrt (2 * Real.pi * (d : ℝ)) ^ (N - 1))]
  constructor
  · have h1 := mul_le_mul hst_lo (hpref_b tn htn).1 (mul_nonneg (by linarith) hP0) hsr
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul h1 hH_lo (by positivity) (mul_nonneg hsr hPn)) hsd
    calc _ = (Real.sqrt (2 * Real.pi * (d : ℝ)) ^ (N - 1))⁻¹ *
            (((1 + θ) ^ N)⁻¹ * ((1 - θ) * (Real.sqrt (∏ i : Fin N, growthProb hW i))⁻¹) *
              (Real.exp (growthCoeffA hW * (d : ℝ)) *
                Real.exp (-((hessianConst hW + θ) / 2) * (x₀ + (n : ℝ) * h) ^ 2))) := by ring
      _ ≤ _ := h2
      _ = _ := by dsimp only [entropy]; ring
  · have h1 := mul_le_mul hst_hi (hpref_b tn htn).2 hPn (by positivity)
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul h1 hH_hi (Real.exp_pos _).le (by positivity)) hsd
    calc _ = (Real.sqrt (2 * Real.pi * (d : ℝ)) ^ (N - 1))⁻¹ *
            ((stirlingRatio d / ∏ i : Fin N, stirlingRatio (m i)) *
              (Real.sqrt (∏ i : Fin N, pLine hW tn i))⁻¹ *
              Real.exp ((d : ℝ) * entropy hW tn)) := by dsimp only [entropy]; ring
      _ ≤ _ := h2
      _ = _ := by ring

private theorem main_sum_bounds {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    {t₀ : ℝ} (ht₀ : ∀ (q : ℕ), 0 < q → ∀ (n : ℤ) (i : Fin N),
      (paramCoeff W q n i : ℝ) / (fanoIndex W * q : ℝ) =
        pLine hW (t₀ + (n : ℝ) / ((fanoIndex W : ℝ) * (fanoIndex W * q : ℝ))) i)
    {θ δ pMin : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1 / 2) (hθC : θ < hessianConst hW / 2)
    (hδ : 0 < δ) (hpMin : 0 < pMin) (hδ_lo : tMin hW < -δ) (hδ_hi : δ < tMax hW)
    (hp_lo : ∀ t ∈ Set.Icc (-δ) δ, ∀ i : Fin N, pMin ≤ pLine hW t i)
    (hpref_b : ∀ t ∈ Set.Icc (-δ) δ,
      (1 - θ) * (Real.sqrt (∏ i : Fin N, growthProb hW i))⁻¹ ≤
        (Real.sqrt (∏ i : Fin N, pLine hW t i))⁻¹ ∧
      (Real.sqrt (∏ i : Fin N, pLine hW t i))⁻¹ ≤
        (1 + θ) * (Real.sqrt (∏ i : Fin N, growthProb hW i))⁻¹)
    (hH_b : ∀ t ∈ Set.Icc (-δ) δ,
      growthCoeffA hW - ((hessianConst hW + θ) / 2) * t ^ 2 ≤ entropy hW t ∧
      entropy hW t ≤ growthCoeffA hW - ((hessianConst hW - θ) / 2) * t ^ 2)
    {K : ℕ} (hK1 : 1 ≤ K)
    (hstirl : ∀ k : ℕ, K ≤ k → 1 ≤ stirlingRatio k ∧ stirlingRatio k ≤ 1 + θ)
    {q : ℕ} (hq : 0 < q) (hKd : (K : ℝ) ≤ pMin * (fanoIndex W * q : ℝ))
    (hhMd : 2 / ((fanoIndex W : ℝ) * δ) ≤ (fanoIndex W * q : ℝ)) :
    let d : ℕ := fanoIndex W * q
    let h : ℝ := ((fanoIndex W : ℝ) * Real.sqrt (d : ℝ))⁻¹
    let S : Finset ℤ := (Finset.Icc ⌊(tMin hW - t₀) * ((fanoIndex W : ℝ) * (d : ℝ))⌋
      ⌈(tMax hW - t₀) * ((fanoIndex W : ℝ) * (d : ℝ))⌉).filter
        fun n ↦ ∀ i : Fin N, 0 ≤ paramCoeff W q n i
    let main : Finset ℤ := S.filter fun n ↦ |t₀ + (n : ℝ) / ((fanoIndex W : ℝ) * (d : ℝ))| ≤ δ
    (((1 + θ) ^ N)⁻¹ * (1 - θ)) *
        (((∫ t in (-(δ / 2 * Real.sqrt (d : ℝ)))..(δ / 2 * Real.sqrt (d : ℝ)),
            Real.exp (-((hessianConst hW + θ) / 2) * t ^ 2)) - h) /
          Real.sqrt (2 * Real.pi / hessianConst hW)) ≤
      (∑ n ∈ main, ((d.factorial / ∏ i : Fin N, ((paramCoeff W q n i).toNat).factorial : ℕ) : ℝ)) /
        asympTarget hW q ∧
    (∑ n ∈ main, ((d.factorial / ∏ i : Fin N, ((paramCoeff W q n i).toNat).factorial : ℕ) : ℝ)) /
        asympTarget hW q ≤
      (1 + θ) ^ 2 * (Real.sqrt (hessianConst hW / (hessianConst hW - θ)) +
        2 * h / Real.sqrt (2 * Real.pi / hessianConst hW)) := by
  intro d h S main
  have hℓ : (0 : ℝ) < (fanoIndex W : ℝ) := Nat.cast_pos.mpr hW.fanoIndex_pos
  have hC : 0 < hessianConst hW := hessianConst_pos hW
  have hπ : 0 < Real.pi := Real.pi_pos
  have hG : 0 < Real.sqrt (2 * Real.pi / hessianConst hW) := Real.sqrt_pos.mpr (by positivity)
  have hdR : (d : ℝ) = (fanoIndex W : ℝ) * (q : ℝ) := by dsimp only [d]; push_cast; rfl
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hW.fanoIndex_pos hq)
  have hh_pos : 0 < h := by positivity
  let x₀ : ℝ := Real.sqrt (d : ℝ) * t₀
  let nL : ℤ := ⌈(-δ - t₀) * ((fanoIndex W : ℝ) * (d : ℝ))⌉
  let nR : ℤ := ⌊(δ - t₀) * ((fanoIndex W : ℝ) * (d : ℝ))⌋
  have hstep : 0 < (fanoIndex W : ℝ) * (d : ℝ) := mul_pos hℓ hd_pos
  have hmain_eq : main = Finset.Icc nL nR := by
    ext n
    have habs_iff : |t₀ + (n : ℝ) / ((fanoIndex W : ℝ) * (d : ℝ))| ≤ δ ↔ nL ≤ n ∧ n ≤ nR := by
      rw [abs_le, Int.ceil_le, Int.le_floor]
      exact ⟨fun ⟨h1, h2⟩ ↦
        ⟨(le_div_iff₀ hstep).mp (by linarith), (div_le_iff₀ hstep).mp (by linarith)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by rw [← le_div_iff₀ hstep] at h1; linarith,
          by rw [← div_le_iff₀ hstep] at h2; linarith⟩⟩
    simp only [main, S, Finset.mem_filter, Finset.mem_Icc, habs_iff]
    refine ⟨And.right, fun hmn ↦ ⟨⟨⟨Int.floor_le_iff.mpr (by
      have := Int.ceil_le.mp hmn.1; nlinarith [hδ_lo]),
      Int.le_ceil_iff.mpr (by have := Int.le_floor.mp hmn.2; nlinarith [hδ_hi])⟩, fun i ↦ ?_⟩, hmn⟩⟩
    have hdiv : (paramCoeff W q n i : ℝ) / (d : ℝ) =
        pLine hW (t₀ + (n : ℝ) / ((fanoIndex W : ℝ) * (d : ℝ))) i := by rw [hdR]; exact ht₀ q hq n i
    have hpos : 0 < (paramCoeff W q n i : ℝ) := by
      have := mul_pos (lt_of_lt_of_le hpMin (hp_lo _ (abs_le.mp (habs_iff.mpr hmn)) i)) hd_pos
      rwa [← hdiv, div_mul_cancel₀ _ hd_pos.ne'] at this
    exact_mod_cast hpos.le
  let B0 : ℝ := (Real.sqrt (2 * Real.pi * (d : ℝ)) ^ (N - 1) *
    Real.sqrt (∏ i : Fin N, growthProb hW i))⁻¹ * Real.exp (growthCoeffA hW * (d : ℝ))
  have hP : 0 < ∏ i : Fin N, growthProb hW i := Finset.prod_pos fun i _ ↦ growthProb_pos hW i
  have hB0_pos : 0 < B0 := by positivity
  have hasymp_B0 : asympTarget hW q = B0 * h⁻¹ * Real.sqrt (2 * Real.pi / hessianConst hW) := by
    have hsq := asympTarget_eq_sqrt_form hW hq
    dsimp only [B0, h]; rw [← hdR] at hsq; rw [hsq, inv_inv]; ring
  have hinv_mul : ∀ c X : ℝ, c * B0 * X = c * (B0 * h⁻¹) * (h * X) := fun c X ↦ by
    calc c * B0 * X = c * B0 * (h⁻¹ * h) * X := by rw [inv_mul_cancel₀ hh_pos.ne', mul_one]
      _ = c * (B0 * h⁻¹) * (h * X) := by ring
  constructor
  · have hsum := Finset.sum_le_sum (s := main) fun n hn ↦
      (main_term_bounds hW ht₀ hθ hθ1 hpMin hp_lo hpref_b hH_b hK1 hstirl hq hKd
        (abs_le.mp (Finset.mem_filter.mp hn).2)).1
    rw [← Finset.mul_sum, hmain_eq, hinv_mul] at hsum
    have hs : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    have hdh : (fanoIndex W : ℝ) * (d : ℝ) * h = Real.sqrt (d : ℝ) := by
      dsimp only [h]; rw [mul_inv_eq_iff_eq_mul₀ (mul_ne_zero hℓ.ne' hs)]
      calc (fanoIndex W : ℝ) * (d : ℝ)
          = (fanoIndex W : ℝ) * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) := by
              rw [Real.mul_self_sqrt hd_pos.le]
        _ = Real.sqrt (d : ℝ) * ((fanoIndex W : ℝ) * Real.sqrt (d : ℝ)) := by ring
    have hh_le_M : h ≤ δ / 2 * Real.sqrt (d : ℝ) := by
      rw [← hdR, div_le_iff₀ (mul_pos hℓ hδ)] at hhMd
      dsimp only [h]; rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      calc (1 : ℝ) ≤ (d : ℝ) * ((fanoIndex W : ℝ) * δ) / 2 := by linarith
        _ = (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * ((fanoIndex W : ℝ) * δ) / 2 := by
            rw [Real.mul_self_sqrt hd_pos.le]
        _ = (δ / 2 * Real.sqrt (d : ℝ)) * ((fanoIndex W : ℝ) * Real.sqrt (d : ℝ)) := by ring
    have ha_le : x₀ + (nL : ℝ) * h ≤ -(δ / 2 * Real.sqrt (d : ℝ)) := by
      have hmul := mul_lt_mul_of_pos_right
        (Int.ceil_lt_add_one ((-δ - t₀) * ((fanoIndex W : ℝ) * (d : ℝ)))) hh_pos
      rw [add_mul, one_mul, mul_assoc, hdh] at hmul
      have : (-δ - t₀) * Real.sqrt (d : ℝ) = -(δ / 2 * Real.sqrt (d : ℝ)) -
          δ / 2 * Real.sqrt (d : ℝ) - x₀ := by dsimp only [x₀]; ring
      dsimp only [nL]; linarith
    have hb_ge : δ / 2 * Real.sqrt (d : ℝ) ≤ x₀ + (nR : ℝ) * h := by
      have hmul := mul_lt_mul_of_pos_right
        (Int.sub_one_lt_floor ((δ - t₀) * ((fanoIndex W : ℝ) * (d : ℝ)))) hh_pos
      rw [sub_mul, one_mul, mul_assoc, hdh] at hmul
      have : (δ - t₀) * Real.sqrt (d : ℝ) = δ / 2 * Real.sqrt (d : ℝ) +
          δ / 2 * Real.sqrt (d : ℝ) - x₀ := by dsimp only [x₀]; ring
      dsimp only [nR]; linarith
    have hG_lo := mul_le_mul_of_nonneg_left
      (gaussian_sum_ge (α := (hessianConst hW + θ) / 2) (by linarith) x₀ hh_pos hh_le_M ha_le hb_ge)
      (mul_nonneg (mul_nonneg (show 0 ≤ ((1 + θ) ^ N)⁻¹ by positivity) (show 0 ≤ 1 - θ by linarith))
        (mul_nonneg hB0_pos.le (inv_pos.mpr hh_pos).le))
    rw [le_div_iff₀ (asympTarget_pos hW hq), hasymp_B0, hmain_eq,
      show (((1 + θ) ^ N)⁻¹ * (1 - θ)) *
        (((∫ t in (-(δ / 2 * Real.sqrt (d : ℝ)))..(δ / 2 * Real.sqrt (d : ℝ)),
            Real.exp (-((hessianConst hW + θ) / 2) * t ^ 2)) - h) /
          Real.sqrt (2 * Real.pi / hessianConst hW)) *
        (B0 * h⁻¹ * Real.sqrt (2 * Real.pi / hessianConst hW)) =
        (((1 + θ) ^ N)⁻¹ * (1 - θ)) * (B0 * h⁻¹) *
          ((∫ t in (-(δ / 2 * Real.sqrt (d : ℝ)))..(δ / 2 * Real.sqrt (d : ℝ)),
            Real.exp (-((hessianConst hW + θ) / 2) * t ^ 2)) - h) by field_simp [hG.ne']]
    exact le_trans hG_lo hsum
  · have hsum := Finset.sum_le_sum (s := main) fun n hn ↦
      (main_term_bounds hW ht₀ hθ hθ1 hpMin hp_lo hpref_b hH_b hK1 hstirl hq hKd
        (abs_le.mp (Finset.mem_filter.mp hn).2)).2
    rw [← Finset.mul_sum, hmain_eq, hinv_mul] at hsum
    have hG_hi := mul_le_mul_of_nonneg_left
      (gaussian_sum_le (α := (hessianConst hW - θ) / 2) (by linarith) x₀ hh_pos nL nR)
      (mul_nonneg (sq_nonneg (1 + θ)) (mul_nonneg hB0_pos.le (inv_pos.mpr hh_pos).le))
    have hrat_hi : Real.sqrt (Real.pi / ((hessianConst hW - θ) / 2)) /
        Real.sqrt (2 * Real.pi / hessianConst hW) =
        Real.sqrt (hessianConst hW / (hessianConst hW - θ)) := by
      rw [← Real.sqrt_div (div_nonneg hπ.le (by linarith))]
      congr 1; field_simp [hπ.ne', hC.ne', (by linarith : hessianConst hW - θ ≠ 0)]
    rw [div_le_iff₀ (asympTarget_pos hW hq), hasymp_B0, hmain_eq,
      show (1 + θ) ^ 2 * (Real.sqrt (hessianConst hW / (hessianConst hW - θ)) +
        2 * h / Real.sqrt (2 * Real.pi / hessianConst hW)) *
        (B0 * h⁻¹ * Real.sqrt (2 * Real.pi / hessianConst hW)) =
        (1 + θ) ^ 2 * (B0 * h⁻¹) * (Real.sqrt (Real.pi / ((hessianConst hW - θ) / 2)) + 2 * h) by
          rw [← hrat_hi]; field_simp [hG.ne']]
    exact le_trans hsum hG_hi

private theorem tendsto_periodCoeff_div_asympTarget {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M) :
    Filter.Tendsto (fun q : ℕ ↦ (periodCoeff M (fanoIndex W * q) : ℝ) / asympTarget hW q)
      Filter.atTop (nhds 1) := by
  have hℓ : (0 : ℝ) < (fanoIndex W : ℝ) := Nat.cast_pos.mpr hW.fanoIndex_pos
  have hC : 0 < hessianConst hW := hessianConst_pos hW
  have hπ : 0 < Real.pi := Real.pi_pos
  obtain ⟨t₀, ht₀⟩ := exists_baseOffset hW
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨θ, hθ, hθ_half, hθC, hhi_lt, hlo_gt⟩ := exists_small_param hC hε N
  obtain ⟨δ, pMin, hδ, hpMin, hδ_lo, hδ_hi, hp_lo, hpref_b, hH_b⟩ := exists_local_window hW hθ
  obtain ⟨K, hK1, hstirl⟩ := exists_stirlingRatio_bound hθ
  have htend_d : Filter.Tendsto (fun q : ℕ ↦ (fanoIndex W * q : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hℓ tendsto_natCast_atTop_atTop
  have htend_sqrt : Filter.Tendsto (fun q : ℕ ↦ Real.sqrt (fanoIndex W * q : ℝ))
      Filter.atTop Filter.atTop := Real.tendsto_sqrt_atTop.comp htend_d
  have htend_h : Filter.Tendsto
      (fun q : ℕ ↦ ((fanoIndex W : ℝ) * Real.sqrt (fanoIndex W * q : ℝ))⁻¹)
      Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop hℓ htend_sqrt)
  have hev_h1 : ∀ᶠ q : ℕ in Filter.atTop,
      (1 + θ) ^ 2 * (2 * ((fanoIndex W : ℝ) * Real.sqrt (fanoIndex W * q : ℝ))⁻¹ /
        Real.sqrt (2 * Real.pi / hessianConst hW)) < θ := by
    have ht := ((htend_h.const_mul 2).div_const
      (Real.sqrt (2 * Real.pi / hessianConst hW))).const_mul ((1 + θ) ^ 2)
    rw [mul_zero, zero_div, mul_zero] at ht; exact ht.eventually (gt_mem_nhds hθ)
  have hev_lo_int : ∀ᶠ q : ℕ in Filter.atTop,
      ((1 + θ) ^ N)⁻¹ * (1 - θ) * Real.sqrt (hessianConst hW / (hessianConst hW + θ)) - θ <
      (((1 + θ) ^ N)⁻¹ * (1 - θ)) *
        (((∫ t in (-(δ / 2 * Real.sqrt (fanoIndex W * q : ℝ)))..
              (δ / 2 * Real.sqrt (fanoIndex W * q : ℝ)),
            Real.exp (-((hessianConst hW + θ) / 2) * t ^ 2)) -
          ((fanoIndex W : ℝ) * Real.sqrt (fanoIndex W * q : ℝ))⁻¹) /
          Real.sqrt (2 * Real.pi / hessianConst hW)) := by
    have hM_top : Filter.Tendsto (fun q : ℕ ↦ δ / 2 * Real.sqrt (fanoIndex W * q : ℝ))
        Filter.atTop Filter.atTop := Filter.Tendsto.const_mul_atTop (by linarith) htend_sqrt
    have hI : Filter.Tendsto (fun q : ℕ ↦
        ∫ t in (-(δ / 2 * Real.sqrt (fanoIndex W * q : ℝ)))..
            (δ / 2 * Real.sqrt (fanoIndex W * q : ℝ)),
          Real.exp (-((hessianConst hW + θ) / 2) * t ^ 2))
        Filter.atTop (nhds (Real.sqrt (Real.pi / ((hessianConst hW + θ) / 2)))) := by
      rw [← integral_gaussian ((hessianConst hW + θ) / 2)]
      exact MeasureTheory.intervalIntegral_tendsto_integral
        (integrable_exp_neg_mul_sq (by linarith))
        (Filter.tendsto_neg_atTop_atBot.comp hM_top) hM_top
    have hrat : Real.sqrt (Real.pi / ((hessianConst hW + θ) / 2)) /
        Real.sqrt (2 * Real.pi / hessianConst hW) =
        Real.sqrt (hessianConst hW / (hessianConst hW + θ)) := by
      rw [← Real.sqrt_div (by positivity)]
      congr 1; field_simp [hπ.ne', hC.ne', (by linarith : hessianConst hW + θ ≠ 0)]
    have ht := ((hI.sub htend_h).div_const
      (Real.sqrt (2 * Real.pi / hessianConst hW))).const_mul (((1 + θ) ^ N)⁻¹ * (1 - θ))
    rw [sub_zero, hrat] at ht; exact ht.eventually (lt_mem_nhds (by linarith))
  obtain ⟨Q, hQ⟩ := Filter.eventually_atTop.mp
    ((eventually_tail_div_lt hW ht₀ hδ hδ_lo hδ_hi hθ).and (hev_h1.and (hev_lo_int.and
      (((Filter.Tendsto.const_mul_atTop hpMin htend_d).eventually
          (Filter.eventually_ge_atTop (K : ℝ))).and
        ((htend_d.eventually (Filter.eventually_ge_atTop (2 / ((fanoIndex W : ℝ) * δ)))).and
          (Filter.eventually_ge_atTop 1))))))
  refine ⟨Q, fun q hqQ ↦ ?_⟩
  obtain ⟨htail_lt, hh1_lt, hlo_int_lt, hKd, hhMd, hq1⟩ := hQ q hqQ
  have hq : 0 < q := by omega
  let d : ℕ := fanoIndex W * q
  let S : Finset ℤ := (Finset.Icc ⌊(tMin hW - t₀) * ((fanoIndex W : ℝ) * (d : ℝ))⌋
    ⌈(tMax hW - t₀) * ((fanoIndex W : ℝ) * (d : ℝ))⌉).filter
      fun n ↦ ∀ i : Fin N, 0 ≤ paramCoeff W q n i
  let main : Finset ℤ := S.filter fun n ↦ |t₀ + (n : ℝ) / ((fanoIndex W : ℝ) * (d : ℝ))| ≤ δ
  let tail : Finset ℤ := S.filter fun n ↦ δ < |t₀ + (n : ℝ) / ((fanoIndex W : ℝ) * (d : ℝ))|
  obtain ⟨hmain_lo, hmain_hi⟩ := main_sum_bounds hW ht₀ hθ hθ_half hθC hδ hpMin hδ_lo hδ_hi
    hp_lo hpref_b hH_b hK1 hstirl hq hKd hhMd
  have hdiv_split : (periodCoeff M d : ℝ) / asympTarget hW q =
      (∑ n ∈ main, ((d.factorial / ∏ i : Fin N, ((paramCoeff W q n i).toNat).factorial : ℕ) : ℝ)) /
        asympTarget hW q +
      (∑ n ∈ tail, ((d.factorial / ∏ i : Fin N, ((paramCoeff W q n i).toNat).factorial : ℕ) : ℝ)) /
        asympTarget hW q := by
    rw [← add_div, periodCoeff_eq_sum_paramCoeff hW hM ht₀ hq, Nat.cast_sum]
    have hdisj : Disjoint main tail := Finset.disjoint_left.mpr fun n h1 h2 ↦ by
      simp only [main, tail, Finset.mem_filter] at h1 h2; linarith
    have hunion : main ∪ tail = S := by
      ext n; simp only [main, tail, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hn ↦
        (le_or_gt |t₀ + (n : ℝ) / ((fanoIndex W : ℝ) * (d : ℝ))| δ).imp (⟨hn, ·⟩) (⟨hn, ·⟩)⟩
    rw [← Finset.sum_union hdisj, hunion]
  have htail_nn : 0 ≤ (∑ n ∈ tail,
      ((d.factorial / ∏ i : Fin N, ((paramCoeff W q n i).toNat).factorial : ℕ) : ℝ)) /
      asympTarget hW q :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (asympTarget_pos hW hq).le
  rw [Real.dist_eq, abs_sub_lt_iff]
  have hsqrt_d : Real.sqrt ((fanoIndex W * q : ℕ) : ℝ) =
      Real.sqrt ((fanoIndex W : ℝ) * (q : ℝ)) := by push_cast; rfl
  dsimp only [d, main, tail, S] at hdiv_split htail_nn hmain_hi hmain_lo
  rw [hsqrt_d] at hmain_hi hmain_lo; rw [mul_add] at hmain_hi
  constructor <;> linarith

/-- The period sequence coefficients `c_{ℓ q}` along multiples of the Fano index `ℓ = gcd(a, b)`
are strictly positive for all sufficiently large `q`. -/
theorem eventually_periodCoeff_pos {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M) :
    ∀ᶠ q : ℕ in Filter.atTop, 0 < periodCoeff M (fanoIndex W * q) := by
  have hev := (tendsto_periodCoeff_div_asympTarget hW hM).eventually (lt_mem_nhds zero_lt_one)
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with q hpos hq1
  have hq : 0 < q := by omega
  have hR : (0 : ℝ) < (periodCoeff M (fanoIndex W * q) : ℝ) := by
    have := mul_pos hpos (asympTarget_pos hW hq)
    rwa [div_mul_cancel₀ _ (asympTarget_pos hW hq).ne'] at this
  exact_mod_cast hR

/-- Exact logarithmic asymptotic expansion for the period sequence `c_{ℓ q}` of a Picard-rank-two
toric Fano variety with admissible weight matrix `W` and kernel basis `M`:
`log c_{ℓ q} - (A * (ℓ q) - ((N - 2) / 2) * log (ℓ q) + B) → 0` as `q → ∞`. -/
theorem tendsto_log_periodCoeff_sub {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M) :
    Filter.Tendsto
      (fun q : ℕ ↦
        Real.log (periodCoeff M (fanoIndex W * q) : ℝ) -
          (growthCoeffA hW * (fanoIndex W * q : ℝ) -
            ((N - 2 : ℝ) / 2) * Real.log (fanoIndex W * q : ℝ) + growthCoeffB hW))
      Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto
      (fun q : ℕ ↦ Real.log ((periodCoeff M (fanoIndex W * q) : ℝ) / asympTarget hW q))
      Filter.atTop (nhds 0) := by
    simpa [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_periodCoeff_div_asympTarget hW hM)
  refine hlog.congr' ?_
  filter_upwards [eventually_periodCoeff_pos hW hM, Filter.eventually_ge_atTop 1] with q hpos hq1
  have hq : 0 < q := by omega
  have hc_ne : (periodCoeff M (fanoIndex W * q) : ℝ) ≠ 0 := (Nat.cast_pos.mpr hpos).ne'
  rw [Real.log_div hc_ne (asympTarget_pos hW hq).ne', log_asympTarget hW hq]

/-- Multiplicative asymptotic equivalence for the period sequence `c_{ℓ q}` of a Picard-rank-two
toric Fano variety with admissible weight matrix `W` and kernel basis `M`. -/
theorem periodCoeff_isEquivalent {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M) :
    (fun q : ℕ ↦ (periodCoeff M (fanoIndex W * q) : ℝ)) ~[Filter.atTop]
      (fun q : ℕ ↦ Real.exp (growthCoeffB hW) *
        ((fanoIndex W * q : ℝ) ^ (-((N - 2 : ℝ) / 2))) *
        Real.exp (growthCoeffA hW * (fanoIndex W * q : ℝ))) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_periodCoeff_div_asympTarget hW hM)

end MainAsymptotics

end Papers.arxiv_2310_20458
