module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horatio Boedihardjo, Lin He and Lisa Wang,
   "A representation for the Expected Signature of Brownian motion up to the first exit time of
   the planar unit disc", arXiv:2311.03279v1, https://arxiv.org/abs/2311.03279v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03279.EigenRecurrence
public import Papers.arxiv_2311_03279.LyonsNiPDE

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Boundary Neumann Operator and Explicit Series Representation

Formalizes the boundary Neumann operator $S$ solving the diagonal boundary coefficients
$b_{|k|}^k$ (Lemma 3.13) and the explicit rotated spectral series representation of the
expected signature $\Phi_{\mathbb{D}}(z)$ on the planar unit disc (Theorem 3.14), in both
exact finite-support and coordinatewise infinite `tsum` forms, together with counterexamples
(both at every $r \neq 0$ with $|r| \le 1$ and concretely at the interior point
$z = (1/2, 0)^T \in \mathbb{D}$) demonstrating the omitted $1 / 2^n$ factor in the un-scaled
formula printed in Theorem 3.14 of `arXiv:2311.03279v1` (Section 3).

## Main declarations

- `Papers.arxiv_2311_03279.boundaryOpWeight`, `Papers.arxiv_2311_03279.boundaryOpS`,
  `Papers.arxiv_2311_03279.summable_boundaryOpS_inner`,
  `Papers.arxiv_2311_03279.summable_boundaryOpS_middle`,
  `Papers.arxiv_2311_03279.summable_boundaryOpS_outer`,
  `Papers.arxiv_2311_03279.coeff_boundaryOpS_eq_tsum`,
  `Papers.arxiv_2311_03279.boundaryOpS_strictly_degree_raising`,
  `Papers.arxiv_2311_03279.summable_neumannAltSeries_boundaryOpS`,
  `Papers.arxiv_2311_03279.coeff_neumannAltSeries_boundaryOpS_eq_tsum`.
- `Papers.arxiv_2311_03279.diagSeriesB`, `Papers.arxiv_2311_03279.eigProj_diagSeriesB`,
  `Papers.arxiv_2311_03279.diagSeriesB_add_boundaryOpS_eq_one`,
  `Papers.arxiv_2311_03279.diagSeriesB_eq_neumannAltSeries`,
  `Papers.arxiv_2311_03279.diagCoeff_eq_eigProj_neumannAltSeries`,
  `Papers.arxiv_2311_03279.isFrobeniusCoeffSeq_radialCoeff`,
  `Papers.arxiv_2311_03279.radialDiagCoeff_eq_eigProj_neumannAltSeries`.
- `Papers.arxiv_2311_03279.expectedSigDisc_polarPoint_eq_series`,
  `Papers.arxiv_2311_03279.expectedSigDisc_eq_series`,
  `Papers.arxiv_2311_03279.summable_mainTheorem_inner`,
  `Papers.arxiv_2311_03279.summable_mainTheorem_outer`,
  `Papers.arxiv_2311_03279.expectedSigDisc_polarPoint_eq_tsum`,
  `Papers.arxiv_2311_03279.expectedSigDisc_eq_tsum`,
  `Papers.arxiv_2311_03279.unscaled_mainTheorem_formula_ne_expectedSigDisc_of_ne_zero`,
  `Papers.arxiv_2311_03279.unscaled_mainTheorem_formula_ne_expectedSigDisc`,
  `Papers.arxiv_2311_03279.unscaled_mainTheorem_tsum_ne_expectedSigDisc`.

## Source correspondence

- `main.tex` (`arXiv:2311.03279v1`, Section 3):
  - Lemma 3.13: `boundaryOpS`, `coeff_boundaryOpS_eq_tsum`, `diagSeriesB`,
    `diagSeriesB_add_boundaryOpS_eq_one`, `diagSeriesB_eq_neumannAltSeries`,
    `diagCoeff_eq_eigProj_neumannAltSeries`, `radialDiagCoeff_eq_eigProj_neumannAltSeries`.
  - Theorem 3.14: `expectedSigDisc_polarPoint_eq_series`,
    `expectedSigDisc_eq_series`, `expectedSigDisc_polarPoint_eq_tsum`, `expectedSigDisc_eq_tsum`,
    `unscaled_mainTheorem_formula_ne_expectedSigDisc_of_ne_zero`,
    `unscaled_mainTheorem_formula_ne_expectedSigDisc`,
    `unscaled_mainTheorem_tsum_ne_expectedSigDisc`.

## Formalization notes

- In `arXiv:2311.03279v1`, the displayed statement of Theorem 3.14 omits the $1 / 2^n$ factor
  from Lemma 3.9; see `expectedSigDisc_polarPoint_eq_series` and
  `expectedSigDisc_polarPoint_eq_tsum` (repaired),
  `unscaled_mainTheorem_formula_ne_expectedSigDisc_of_ne_zero` (disproof for all nonzero
  $|r| \le 1$), and `unscaled_mainTheorem_formula_ne_expectedSigDisc` /
  `unscaled_mainTheorem_tsum_ne_expectedSigDisc` (disproof at the interior open-disc point
  $z = (1/2, 0)^T \in \mathbb{D}$), as well as `README.md`.
-/

@[expose] public section
noncomputable section

open TauCeti

namespace Papers.arxiv_2311_03279

private lemma coeff_sum_finset {α : Type*} (s : Finset α)
    (f : α → ComplexTensorSeries) (w : FreeMonoid (Fin 2)) :
    WordSeries.coeff w (∑ x ∈ s, f x) = ∑ x ∈ s, WordSeries.coeff w (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, WordSeries.coeff_add, ih]

private lemma coeff_sum_finset_r {α : Type*} (s : Finset α)
    (f : α → RealTensorSeries) (w : FreeMonoid (Fin 2)) :
    WordSeries.coeff w (∑ x ∈ s, f x) = ∑ x ∈ s, WordSeries.coeff w (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, WordSeries.coeff_add, ih]

private lemma natAbs_le_of_mem_Icc {N : ℕ} {β : ℤ} (h : β ∈ Finset.Icc (-(N : ℤ)) N) :
    β.natAbs ≤ N := by
  have := abs_le.mpr (Finset.mem_Icc.mp h); rw [Int.abs_eq_natAbs] at this; omega

private lemma mem_Icc_of_natAbs_le {N : ℕ} {β : ℤ} (h : β.natAbs ≤ N) :
    β ∈ Finset.Icc (-(N : ℤ)) N :=
  Finset.mem_Icc.mpr (abs_le.mp (by rw [Int.abs_eq_natAbs]; omega))

private lemma lt_natAbs_of_not_mem_Icc {N : ℕ} {β : ℤ} (h : β ∉ Finset.Icc (-(N : ℤ)) N) :
    N < β.natAbs := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h1 | h2 <;> omega

private lemma even_natAbs_sub (β : ℤ) : Even ((β.natAbs : ℤ) - β) := by
  rcases le_or_gt 0 β with hβ | hβ
  · rw [Int.natAbs_of_nonneg hβ, sub_self]; exact ⟨0, rfl⟩
  · rw [Int.ofNat_natAbs_of_nonpos (le_of_lt hβ)]; exact ⟨-β, by ring⟩

private lemma coeff_v1_eq_zero_of_len_ne_one {w : FreeMonoid (Fin 2)} (hw : w.toList.length ≠ 1) :
    WordSeries.coeff w v1 = 0 := by
  classical
  have hne : ∀ j : Fin 2, w ≠ FreeMonoid.of j := fun j heq ↦ hw (by rw [heq]; rfl)
  simp [v1_def, e1C_def, e2C_def, hne 0, hne 1]

private lemma coeff_v2_eq_zero_of_len_ne_one {w : FreeMonoid (Fin 2)} (hw : w.toList.length ≠ 1) :
    WordSeries.coeff w v2 = 0 := by
  classical
  have hne : ∀ j : Fin 2, w ≠ FreeMonoid.of j := fun j heq ↦ hw (by rw [heq]; rfl)
  simp [v2_def, e1C_def, e2C_def, hne 0, hne 1]

private lemma coeff_mul_eq_zero_of_split {d : ℕ} {w : FreeMonoid (Fin 2)}
    {a b : ComplexTensorSeries}
    (ha : ∀ u, u.toList.length ≠ d → WordSeries.coeff u a = 0)
    (hb : ∀ u, u.toList.length = w.toList.length - d → WordSeries.coeff u b = 0) :
    WordSeries.coeff w (a * b) = 0 := by
  rw [WordSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hlen := congrArg (fun u : FreeMonoid (Fin 2) ↦ u.toList.length)
    (Finset.mem_mulAntidiagonal.mp hp)
  simp only [FreeMonoid.toList_mul, List.length_append] at hlen
  by_cases hp1 : p.1.toList.length = d
  · rw [hb p.2 (by omega), mul_zero]
  · rw [ha p.1 hp1, zero_mul]

private lemma coeff_qTensor_eq_zero_of_len_ne_two
    {w : FreeMonoid (Fin 2)} (hw : w.toList.length ≠ 2) :
    WordSeries.coeff w qTensor = 0 := by
  rw [qTensor_def, WordSeries.coeff_smul, WordSeries.coeff_add, smul_eq_mul,
    coeff_mul_eq_zero_of_split (d := 1) (fun _ hu ↦ coeff_v1_eq_zero_of_len_ne_one hu)
      (fun _ hu ↦ coeff_v2_eq_zero_of_len_ne_one (by omega)),
    coeff_mul_eq_zero_of_split (d := 1) (fun _ hu ↦ coeff_v2_eq_zero_of_len_ne_one hu)
      (fun _ hu ↦ coeff_v1_eq_zero_of_len_ne_one (by omega)), add_zero, mul_zero]

private lemma constantCoeff_stepFactor (k : ℤ) : WordSeries.constantCoeff (stepFactor k) = 0 := by
  rw [WordSeries.constantCoeff_apply, stepFactor_def, WordSeries.coeff_add, WordSeries.coeff_add,
    coeff_qTensor_eq_zero_of_len_ne_two (by simp), zero_add]
  split_ifs <;> simp [coeff_v1_eq_zero_of_len_ne_one, coeff_v2_eq_zero_of_len_ne_one]

private lemma levelEigProj_zero_zero_uKernelInv_mul_stepFactor (k : ℤ) :
    levelEigProj 0 0 (uKernelInv * stepFactor k) = 0 := by
  rw [levelEigProj_comm]
  have h0 : WordSeries.homogeneousProj ℂ (Fin 2) 0 (uKernelInv * stepFactor k) = 0 := by
    ext w; rw [WordSeries.coeff_homogeneousProj, WordSeries.coeff_zero]
    split_ifs with hw
    · have hw1 : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp hw)
      subst hw1
      rw [WordSeries.coeff_mul, Finset.sum_eq_single (1, 1)]
      · dsimp only
        have hs := constantCoeff_stepFactor k
        rw [WordSeries.constantCoeff_apply] at hs
        rw [hs, mul_zero]
      · intro p hp hne
        have hlen := congrArg (fun u : FreeMonoid (Fin 2) ↦ u.toList.length)
          (Finset.mem_mulAntidiagonal.mp hp)
        simp only [FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_one,
          List.length_nil] at hlen
        exact (hne (Prod.ext (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)))
          (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))))).elim
      · simp
    · rfl
  rw [h0, map_zero]

/-! ### 1. Boundary Neumann Operator $S$ and Diagonal Coefficient Representation -/

/-- Scalar weight $\frac{(-1)^{(n-|\beta|)/2} |\beta|! 2^{|\beta|}}{((n-\beta)/2)! ((n+\beta)/2)!
2^n}$ for the boundary operator $S$. -/
def boundaryOpWeight (n : ℕ) (β : ℤ) : ℂ :=
  (((-1 : ℂ) ^ (((n : ℤ) - (β.natAbs : ℤ)).toNat / 2) *
      ((β.natAbs.factorial : ℂ) * (2 : ℂ) ^ β.natAbs)) /
    ((((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
      ((((n : ℤ) + β).toNat / 2).factorial : ℂ)) * (2 : ℂ) ^ n))

theorem boundaryOpWeight_def (n : ℕ) (β : ℤ) :
    boundaryOpWeight n β =
      (((-1 : ℂ) ^ (((n : ℤ) - (β.natAbs : ℤ)).toNat / 2) *
          ((β.natAbs.factorial : ℂ) * (2 : ℂ) ^ β.natAbs)) /
        ((((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
          ((((n : ℤ) + β).toNat / 2).factorial : ℂ)) * (2 : ℂ) ^ n)) := rfl

private lemma boundaryOpWeight_mul_inv_scale {n : ℕ} {β : ℤ}
    (habs : |β| ≤ (n : ℤ)) (hev : Even ((n : ℤ) - β)) :
    boundaryOpWeight n β *
      (((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
          (((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
            ((((n : ℤ) + β).toNat / 2).factorial : ℂ))) *
        (1 / (2 : ℂ) ^ n))⁻¹ =
      ((-1 : ℂ) ^ (((β.natAbs : ℤ) - β).toNat / 2) *
        ((β.natAbs.factorial : ℂ) * (2 : ℂ) ^ β.natAbs)) := by
  have hβle : β.natAbs ≤ n := by rw [Int.abs_eq_natAbs] at habs; omega
  have hevβ := even_natAbs_sub β
  set p := ((n : ℤ) - β).toNat / 2
  set q := ((β.natAbs : ℤ) - β).toNat / 2
  set r := ((n : ℤ) + β).toNat / 2
  set s := ((n : ℤ) - (β.natAbs : ℤ)).toNat / 2
  have hpq : q + s = p := by
    rcases hev with ⟨k, hk⟩; rcases hevβ with ⟨m, hm⟩; dsimp only [p, q, s]; omega
  have hsign : (-1 : ℂ) ^ p = (-1 : ℂ) ^ s * (-1 : ℂ) ^ q := by rw [← hpq, pow_add, mul_comm]
  have hfac1 : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hfac2 : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hs0 : (-1 : ℂ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
  have hq_pm : (-1 : ℂ) ^ q = 1 ∨ (-1 : ℂ) ^ q = -1 := by
    induction q with
    | zero => left; rfl
    | succ m ih => rcases ih with h | h <;> simp [pow_succ, h]
  rw [boundaryOpWeight_def]
  change (((-1 : ℂ) ^ s * ((β.natAbs.factorial : ℂ) * (2 : ℂ) ^ β.natAbs)) /
      (((p.factorial : ℂ) * (r.factorial : ℂ)) * (2 : ℂ) ^ n)) *
    (((-1 : ℂ) ^ p / ((p.factorial : ℂ) * (r.factorial : ℂ))) * (1 / (2 : ℂ) ^ n))⁻¹ =
    ((-1 : ℂ) ^ q * ((β.natAbs.factorial : ℂ) * (2 : ℂ) ^ β.natAbs))
  rw [hsign]
  rcases hq_pm with hq1 | hq1 <;> rw [hq1] <;> field_simp [hfac1, hfac2, h2, hs0]

private lemma boundaryOpWeight_eq_mul_scale {n : ℕ} {β : ℤ}
    (habs : |β| ≤ (n : ℤ)) (hev : Even ((n : ℤ) - β)) :
    boundaryOpWeight n β =
      ((-1 : ℂ) ^ (((β.natAbs : ℤ) - β).toNat / 2) *
        ((β.natAbs.factorial : ℂ) * (2 : ℂ) ^ β.natAbs)) *
      (((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
          (((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
            ((((n : ℤ) + β).toNat / 2).factorial : ℂ))) *
        (1 / (2 : ℂ) ^ n)) := by
  have hc : (((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
      (((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
        ((((n : ℤ) + β).toNat / 2).factorial : ℂ))) * (1 / (2 : ℂ) ^ n)) ≠ 0 :=
    mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num))
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))
      (div_ne_zero one_ne_zero (pow_ne_zero n (by norm_num)))
  exact (mul_inv_eq_iff_eq_mul₀ hc).mp (boundaryOpWeight_mul_inv_scale habs hev)

/-- The boundary Neumann linear operator $S : T((\mathbb{C}^2)) \to T((\mathbb{C}^2))$ coupling
off-diagonal spectral recurrence terms on $\partial\mathbb{D}$. -/
def boundaryOpS : ComplexTensorSeries →ₗ[ℂ] ComplexTensorSeries where
  toFun a := WordSeries.mk fun w ↦
    let L := w.toList.length
    ∑ β ∈ Finset.Icc (-(L : ℤ)) L, ∑ k ∈ Finset.Icc (-(L : ℤ)) L,
      ∑ n ∈ Finset.Icc (max β.natAbs k.natAbs) L,
        boundaryOpWeight n β *
          WordSeries.coeff w
            (levelEigProj (n - k.natAbs) (β - k) (uKernelInv * stepFactor k) * eigProj k a)
  map_add' a b := by
    ext w
    simp only [WordSeries.coeff_mk, map_add, mul_add, WordSeries.coeff_add,
      Finset.sum_add_distrib]
  map_smul' c a := by
    ext w
    simp only [WordSeries.coeff_mk, RingHom.id_apply, WordSeries.coeff_smul, smul_eq_mul,
      map_smul, mul_smul_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem coeff_boundaryOpS (w : FreeMonoid (Fin 2)) (a : ComplexTensorSeries) :
    WordSeries.coeff w (boundaryOpS a) =
      ∑ β ∈ Finset.Icc (-(w.toList.length : ℤ)) w.toList.length,
        ∑ k ∈ Finset.Icc (-(w.toList.length : ℤ)) w.toList.length,
          ∑ n ∈ Finset.Icc (max β.natAbs k.natAbs) w.toList.length,
            boundaryOpWeight n β *
              WordSeries.coeff w
                (levelEigProj (n - k.natAbs) (β - k) (uKernelInv * stepFactor k) * eigProj k a) :=
  WordSeries.coeff_mk _ _

private lemma coeff_boundaryOpS_term_eq_zero_of_gt (w : FreeMonoid (Fin 2))
    (a : ComplexTensorSeries) {β k : ℤ} {n : ℕ} (hk : k.natAbs ≤ n)
    (hn : w.toList.length < n) :
    WordSeries.coeff w
      (levelEigProj (n - k.natAbs) (β - k) (uKernelInv * stepFactor k) * eigProj k a) = 0 := by
  rw [WordSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hlen := congrArg (fun u : FreeMonoid (Fin 2) ↦ u.toList.length)
    (Finset.mem_mulAntidiagonal.mp hp)
  simp only [FreeMonoid.toList_mul, List.length_append] at hlen
  by_cases hp1 : p.1.toList.length = n - k.natAbs
  · have hlt : (p.2.toList.length : ℤ) < |k| := by rw [Int.abs_eq_natAbs]; omega
    have h0 := congrArg (WordSeries.coeff p.2) (levelEigProj_eq_zero_of_lt_abs hlt a)
    rw [levelEigProj_def, WordSeries.coeff_homogeneousProj, ite_eq_left rfl,
      WordSeries.coeff_zero] at h0
    rw [h0, mul_zero]
  · rw [levelEigProj_def, WordSeries.coeff_homogeneousProj, ite_eq_right hp1, zero_mul]

private lemma tsum_boundaryOpS_inner_eq (w : FreeMonoid (Fin 2)) (a : ComplexTensorSeries)
    (β k : ℤ) :
    (∑' n : ℕ,
      if max β.natAbs k.natAbs ≤ n then
        boundaryOpWeight n β *
          WordSeries.coeff w
            (levelEigProj (n - k.natAbs) (β - k) (uKernelInv * stepFactor k) * eigProj k a)
      else 0) =
    ∑ n ∈ Finset.Icc (max β.natAbs k.natAbs) w.toList.length,
      boundaryOpWeight n β *
        WordSeries.coeff w
          (levelEigProj (n - k.natAbs) (β - k) (uKernelInv * stepFactor k) * eigProj k a) := by
  rw [tsum_eq_sum (s := Finset.Icc (max β.natAbs k.natAbs) w.toList.length) fun n hn ↦ by
    by_cases hle : max β.natAbs k.natAbs ≤ n
    · have hgt : w.toList.length < n := by rw [Finset.mem_Icc] at hn; omega
      rw [ite_eq_left hle,
        coeff_boundaryOpS_term_eq_zero_of_gt w a (le_trans (le_max_right _ _) hle) hgt, mul_zero]
    · exact ite_eq_right hle]
  exact Finset.sum_congr rfl fun n hn ↦ ite_eq_left (Finset.mem_Icc.mp hn).1

/-- For fixed $\beta, k \in \mathbb{Z}$, the inner $n$-series defining `boundaryOpS a` has finite
support on each word $w$ and is summable. -/
theorem summable_boundaryOpS_inner (w : FreeMonoid (Fin 2)) (a : ComplexTensorSeries) (β k : ℤ) :
    Summable fun n : ℕ ↦
      if max β.natAbs k.natAbs ≤ n then
        boundaryOpWeight n β *
          WordSeries.coeff w
            (levelEigProj (n - k.natAbs) (β - k) (uKernelInv * stepFactor k) * eigProj k a)
      else 0 :=
  summable_of_ne_finset_zero (s := Finset.Icc (max β.natAbs k.natAbs) w.toList.length)
    fun n hn ↦ by
      by_cases hle : max β.natAbs k.natAbs ≤ n
      · have hgt : w.toList.length < n := by rw [Finset.mem_Icc] at hn; omega
        rw [ite_eq_left hle,
          coeff_boundaryOpS_term_eq_zero_of_gt w a (le_trans (le_max_right _ _) hle) hgt,
          mul_zero]
      · exact ite_eq_right hle

/-- For fixed $\beta \in \mathbb{Z}$, the middle $k$-series defining `boundaryOpS a` has finite
support on each word $w$ and is summable. -/
theorem summable_boundaryOpS_middle (w : FreeMonoid (Fin 2)) (a : ComplexTensorSeries) (β : ℤ) :
    Summable fun k : ℤ ↦ ∑' n : ℕ,
      if max β.natAbs k.natAbs ≤ n then
        boundaryOpWeight n β *
          WordSeries.coeff w
            (levelEigProj (n - k.natAbs) (β - k) (uKernelInv * stepFactor k) * eigProj k a)
      else 0 :=
  summable_of_ne_finset_zero (s := Finset.Icc (-(w.toList.length : ℤ)) w.toList.length)
    fun k hk ↦ by
      have hgt := lt_natAbs_of_not_mem_Icc hk
      rw [tsum_boundaryOpS_inner_eq, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- The outer $\beta$-series defining `boundaryOpS a` has finite support on each word $w$ and is
summable. -/
theorem summable_boundaryOpS_outer (w : FreeMonoid (Fin 2)) (a : ComplexTensorSeries) :
    Summable fun β : ℤ ↦ ∑' k : ℤ, ∑' n : ℕ,
      if max β.natAbs k.natAbs ≤ n then
        boundaryOpWeight n β *
          WordSeries.coeff w
            (levelEigProj (n - k.natAbs) (β - k) (uKernelInv * stepFactor k) * eigProj k a)
      else 0 :=
  summable_of_ne_finset_zero (s := Finset.Icc (-(w.toList.length : ℤ)) w.toList.length)
    fun β hβ ↦ by
      have hgt := lt_natAbs_of_not_mem_Icc hβ
      have hk0 : ∀ k : ℤ, (∑' n : ℕ,
          if max β.natAbs k.natAbs ≤ n then
            boundaryOpWeight n β *
              WordSeries.coeff w
                (levelEigProj (n - k.natAbs) (β - k) (uKernelInv * stepFactor k) * eigProj k a)
          else 0) = 0 := fun k ↦ by
        rw [tsum_boundaryOpS_inner_eq, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      simp only [hk0, tsum_zero]

/-- Coordinatewise infinite-series representation of `boundaryOpS a` as a triple `tsum` over
$\beta \in \mathbb{Z}$, $k \in \mathbb{Z}$, and $n \ge \max(|\beta|, |k|)$. -/
theorem coeff_boundaryOpS_eq_tsum (w : FreeMonoid (Fin 2)) (a : ComplexTensorSeries) :
    WordSeries.coeff w (boundaryOpS a) =
      ∑' β : ℤ, ∑' k : ℤ, ∑' n : ℕ,
        if max β.natAbs k.natAbs ≤ n then
          boundaryOpWeight n β *
            WordSeries.coeff w
              (levelEigProj (n - k.natAbs) (β - k) (uKernelInv * stepFactor k) * eigProj k a)
        else 0 := by
  symm
  rw [tsum_eq_sum (s := Finset.Icc (-(w.toList.length : ℤ)) w.toList.length) fun β hβ ↦ by
    have hgt := lt_natAbs_of_not_mem_Icc hβ
    have hk0 : ∀ k : ℤ, (∑' n : ℕ,
        if max β.natAbs k.natAbs ≤ n then
          boundaryOpWeight n β *
            WordSeries.coeff w
              (levelEigProj (n - k.natAbs) (β - k) (uKernelInv * stepFactor k) * eigProj k a)
        else 0) = 0 := fun k ↦ by
      rw [tsum_boundaryOpS_inner_eq, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    simp only [hk0, tsum_zero], coeff_boundaryOpS]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [tsum_eq_sum (s := Finset.Icc (-(w.toList.length : ℤ)) w.toList.length) fun k hk ↦ by
    have hgt := lt_natAbs_of_not_mem_Icc hk
    rw [tsum_boundaryOpS_inner_eq, Finset.Icc_eq_empty (by omega), Finset.sum_empty]]
  exact Finset.sum_congr rfl fun k _ ↦ tsum_boundaryOpS_inner_eq w a β k

/-- The boundary operator $S$ is strictly degree-raising: if `a` vanishes on words of length
`< m`, then `boundaryOpS a` vanishes on words of length `< m + 1`. -/
theorem boundaryOpS_strictly_degree_raising (m : ℕ) (a : ComplexTensorSeries)
    (ha : ∀ w, w.toList.length < m → WordSeries.coeff w a = 0)
    (w : FreeMonoid (Fin 2)) (hw : w.toList.length < m + 1) :
    WordSeries.coeff w (boundaryOpS a) = 0 := by
  rw [coeff_boundaryOpS]
  refine Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun k _ ↦
    Finset.sum_eq_zero fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  have hkn : k.natAbs ≤ n := le_trans (le_max_right _ _) hn.1
  by_cases hnk : n = k.natAbs
  · subst hnk
    by_cases hβk : β = k
    · subst hβk; rw [Nat.sub_self, sub_self, levelEigProj_zero_zero_uKernelInv_mul_stepFactor,
        zero_mul, WordSeries.coeff_zero, mul_zero]
    · have hlt : (((k.natAbs - k.natAbs : ℕ) : ℤ)) < |β - k| := by
        rw [Nat.sub_self, Nat.cast_zero]; exact abs_pos.mpr (sub_ne_zero.mpr hβk)
      rw [levelEigProj_eq_zero_of_lt_abs hlt, zero_mul, WordSeries.coeff_zero, mul_zero]
  · have hpos : 0 < n - k.natAbs := by omega
    have hmul : WordSeries.coeff w
        (levelEigProj (n - k.natAbs) (β - k) (uKernelInv * stepFactor k) * eigProj k a) = 0 :=
      coeff_mul_eq_zero_of_split (d := n - k.natAbs)
        (fun u hu ↦ by rw [levelEigProj_def, WordSeries.coeff_homogeneousProj, ite_eq_right hu])
        (fun u hu ↦ by
          have hp2 : u.toList.length < m := by omega
          have h1 : WordSeries.coeff u (eigProj k a) =
              WordSeries.coeff u (levelEigProj u.toList.length k a) := by
            rw [levelEigProj_def, WordSeries.coeff_homogeneousProj, ite_eq_left rfl]
          rw [h1, levelEigProj_comm]
          have hproj : WordSeries.homogeneousProj ℂ (Fin 2) u.toList.length a = 0 := by
            ext v; rw [WordSeries.coeff_homogeneousProj, WordSeries.coeff_zero]
            split_ifs with hv; · exact ha v (hv ▸ hp2)
            · rfl
          rw [hproj, map_zero, WordSeries.coeff_zero])
    rw [hmul, mul_zero]

/-- Coordinatewise summability of the alternating Neumann series
$\sum_{l=0}^\infty (-1)^l S^l(a)$. -/
theorem summable_neumannAltSeries_boundaryOpS (w : FreeMonoid (Fin 2)) (a : ComplexTensorSeries) :
    Summable fun l : ℕ ↦ (-1 : ℂ) ^ l * WordSeries.coeff w ((boundaryOpS ^ l) a) :=
  summable_of_ne_finset_zero (s := Finset.range (w.toList.length + 1)) fun l hl ↦ by
    rw [Finset.mem_range, not_lt] at hl
    rw [coeff_pow_eq_zero_of_length_lt boundaryOpS_strictly_degree_raising a l w
      (Nat.lt_of_succ_le hl), mul_zero]

/-- Coordinatewise `tsum` identity for $\sum_{l=0}^\infty (-1)^l S^l(a)$. -/
theorem coeff_neumannAltSeries_boundaryOpS_eq_tsum (w : FreeMonoid (Fin 2))
    (a : ComplexTensorSeries) :
    WordSeries.coeff w (neumannAltSeries boundaryOpS a) =
      ∑' l : ℕ, (-1 : ℂ) ^ l * WordSeries.coeff w ((boundaryOpS ^ l) a) := by
  rw [coeff_neumannAltSeries]
  symm
  exact tsum_eq_sum fun l hl ↦ by
    rw [Finset.mem_range, not_lt] at hl
    rw [coeff_pow_eq_zero_of_length_lt boundaryOpS_strictly_degree_raising a l w
      (Nat.lt_of_succ_le hl), mul_zero]

/-- Formal diagonal series $\sum_{k \in \mathbb{Z}} b_{|k|}^k$ built from the diagonal scaled
coefficients of a sequence `A`. -/
def diagSeriesB (A : ℕ → ℤ → ComplexTensorSeries) : ComplexTensorSeries :=
  WordSeries.mk fun w ↦
    ∑ k ∈ Finset.Icc (-(w.toList.length : ℤ)) w.toList.length,
      WordSeries.coeff w (scaledCoeff A k.natAbs k)

theorem diagSeriesB_def (A : ℕ → ℤ → ComplexTensorSeries) :
    diagSeriesB A = WordSeries.mk fun w ↦
      ∑ k ∈ Finset.Icc (-(w.toList.length : ℤ)) w.toList.length,
        WordSeries.coeff w (scaledCoeff A k.natAbs k) := rfl

@[simp] theorem coeff_diagSeriesB (A : ℕ → ℤ → ComplexTensorSeries) (w : FreeMonoid (Fin 2)) :
    WordSeries.coeff w (diagSeriesB A) =
      ∑ k ∈ Finset.Icc (-(w.toList.length : ℤ)) w.toList.length,
        WordSeries.coeff w (scaledCoeff A k.natAbs k) :=
  WordSeries.coeff_mk _ _

/-- Projecting `diagSeriesB A` onto the $\beta$-eigenspace recovers $b_{|\beta|}^\beta$
whenever `A` has spectral localization `eigProj β (A n β) = A n β`. -/
theorem eigProj_diagSeriesB {A : ℕ → ℤ → ComplexTensorSeries}
    (heig : ∀ n β, eigProj β (A n β) = A n β) (β : ℤ) :
    eigProj β (diagSeriesB A) = scaledCoeff A β.natAbs β := by
  ext w; set L := w.toList.length
  have h1 : WordSeries.coeff w (eigProj β (diagSeriesB A)) =
      WordSeries.coeff w (levelEigProj L β (diagSeriesB A)) := by
    rw [levelEigProj_def, WordSeries.coeff_homogeneousProj, ite_eq_left rfl]
  rw [h1, levelEigProj_comm]
  have hfin : WordSeries.homogeneousProj ℂ (Fin 2) L (diagSeriesB A) =
      WordSeries.homogeneousProj ℂ (Fin 2) L
        (∑ k ∈ Finset.Icc (-(L : ℤ)) L, scaledCoeff A k.natAbs k) := by
    ext u; rw [WordSeries.coeff_homogeneousProj, WordSeries.coeff_homogeneousProj]
    by_cases hu : u.toList.length = L
    · rw [ite_eq_left hu, ite_eq_left hu, coeff_diagSeriesB, hu, coeff_sum_finset]
    · rw [ite_eq_right hu, ite_eq_right hu]
  rw [hfin, ← levelEigProj_comm, levelEigProj_def, WordSeries.coeff_homogeneousProj,
    ite_eq_left rfl, map_sum, coeff_sum_finset]
  by_cases hβ : β ∈ Finset.Icc (-(L : ℤ)) L
  · rw [Finset.sum_eq_single β]
    · rw [eigProj_scaledCoeff heig, ite_eq_left rfl]
    · intro k _ hk
      rw [eigProj_scaledCoeff heig, ite_eq_right (Ne.symm hk), WordSeries.coeff_zero]
    · exact fun hnot ↦ (hnot hβ).elim
  · have hlt : (L : ℤ) < |β| := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hβ; rw [lt_abs]
      rcases hβ with h1 | h2 <;> [right; left] <;> omega
    have hrhs0 : WordSeries.coeff w (scaledCoeff A β.natAbs β) = 0 := by
      have heigB : eigProj β (scaledCoeff A β.natAbs β) = scaledCoeff A β.natAbs β := by
        rw [eigProj_scaledCoeff heig, ite_eq_left rfl]
      have hlvl := congrArg (WordSeries.coeff w)
        (levelEigProj_eq_zero_of_lt_abs hlt (scaledCoeff A β.natAbs β))
      rwa [levelEigProj_def, WordSeries.coeff_homogeneousProj, ite_eq_left rfl, heigB,
        WordSeries.coeff_zero] at hlvl
    rw [hrhs0]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [eigProj_scaledCoeff heig, ite_eq_right (fun h : β = k ↦ hβ (h ▸ hk)),
      WordSeries.coeff_zero]

/-- Boundary linear equation `(I + S)(diagSeriesB (eigenCoeff a)) = 1` for any Frobenius
coefficient sequence whose boundary sum equals `1`. -/
theorem diagSeriesB_add_boundaryOpS_eq_one {a : ℕ → RealTensorSeries}
    (ha : IsFrobeniusCoeffSeq a)
    (hbdry : ∀ w : FreeMonoid (Fin 2),
      ∑ n ∈ Finset.range (w.toList.length + 1), WordSeries.coeff w (a n) =
        WordSeries.coeff w (1 : RealTensorSeries)) :
    diagSeriesB (eigenCoeff a) + boundaryOpS (diagSeriesB (eigenCoeff a)) = 1 := by
  ext w; set L := w.toList.length
  set A := eigenCoeff a; set B := scaledCoeff A
  have heig : ∀ n β, eigProj β (A n β) = A n β := fun n β ↦ by simp [A]
  rw [WordSeries.coeff_add, coeff_diagSeriesB, coeff_boundaryOpS]
  simp_rw [eigProj_diagSeriesB heig]
  have hrow : ∀ β ∈ Finset.Icc (-(L : ℤ)) L,
      WordSeries.coeff w (B β.natAbs β) +
        ∑ k ∈ Finset.Icc (-(L : ℤ)) L, ∑ n ∈ Finset.Icc (max β.natAbs k.natAbs) L,
          boundaryOpWeight n β *
            WordSeries.coeff w
              (levelEigProj (n - k.natAbs) (β - k) (uKernelInv * stepFactor k) * B k.natAbs k) =
      ((-1 : ℂ) ^ (((β.natAbs : ℤ) - β).toNat / 2) *
          ((β.natAbs.factorial : ℂ) * (2 : ℂ) ^ β.natAbs)) *
        ∑ n ∈ Finset.range (L + 1), WordSeries.coeff w (A n β) := fun β hβ ↦ by
    have hβL := natAbs_le_of_mem_Icc hβ
    have hdiag_sum : WordSeries.coeff w (B β.natAbs β) =
        ∑ n ∈ Finset.Icc β.natAbs L, (if n = β.natAbs then WordSeries.coeff w (B β.natAbs β)
          else 0) := by
      rw [Finset.sum_eq_single β.natAbs (fun _ _ hn ↦ ite_eq_right hn)
        (fun hnot ↦ (hnot (Finset.mem_Icc.mpr ⟨le_rfl, hβL⟩)).elim), ite_eq_left rfl]
    have hswap : ∑ k ∈ Finset.Icc (-(L : ℤ)) L, ∑ n ∈ Finset.Icc (max β.natAbs k.natAbs) L,
          boundaryOpWeight n β *
            WordSeries.coeff w
              (levelEigProj (n - k.natAbs) (β - k) (uKernelInv * stepFactor k) * B k.natAbs k) =
        ∑ n ∈ Finset.Icc β.natAbs L, boundaryOpWeight n β *
          ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
            WordSeries.coeff w
              (levelEigProj (n - k.natAbs) (β - k) (uKernelInv * stepFactor k) *
                B k.natAbs k) := by
      have h1 : ∀ k ∈ Finset.Icc (-(L : ℤ)) L,
          ∑ n ∈ Finset.Icc (max β.natAbs k.natAbs) L,
            boundaryOpWeight n β *
              WordSeries.coeff w
                (levelEigProj (n - k.natAbs) (β - k) (uKernelInv * stepFactor k) * B k.natAbs k) =
          ∑ n ∈ Finset.Icc β.natAbs L, if k.natAbs ≤ n then
            boundaryOpWeight n β *
              WordSeries.coeff w
                (levelEigProj (n - k.natAbs) (β - k) (uKernelInv * stepFactor k) * B k.natAbs k)
          else 0 := fun k _ ↦ by
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext n; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n hn ↦ ?_; rw [Finset.mem_Icc] at hn
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨_, hkn⟩ ↦ abs_le.mp (by rw [Int.abs_eq_natAbs]; omega),
        fun hk ↦ ⟨Finset.mem_Icc.mp (mem_Icc_of_natAbs_le (le_trans
          (natAbs_le_of_mem_Icc (Finset.mem_Icc.mpr hk)) hn.2)),
          natAbs_le_of_mem_Icc (Finset.mem_Icc.mpr hk)⟩⟩
    have hrhs_trunc : ∑ n ∈ Finset.range (L + 1), WordSeries.coeff w (A n β) =
        ∑ n ∈ Finset.Icc β.natAbs L, WordSeries.coeff w (A n β) := by
      refine (Finset.sum_subset (fun _ hn ↦ Finset.mem_range.mpr (by
        rw [Finset.mem_Icc] at hn; omega)) fun n hn hnot ↦ ?_).symm
      rw [Finset.mem_range] at hn; rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
      have hlt : (n : ℤ) < |β| := by
        rw [Int.abs_eq_natAbs]; rcases hnot with h1 | h2 <;> omega
      dsimp only [A]
      rw [eigenCoeff_eq_zero_of_lt_abs ha hlt, WordSeries.coeff_zero]
    rw [hdiag_sum, hswap, hrhs_trunc, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_; rw [Finset.mem_Icc] at hn
    by_cases hev : Even ((n : ℤ) - β)
    · have habs : |β| ≤ (n : ℤ) := by rw [Int.abs_eq_natAbs]; omega
      have heqB : WordSeries.coeff w (B n β) =
          (if n = β.natAbs then WordSeries.coeff w (B β.natAbs β) else 0) +
          ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
            WordSeries.coeff w
              (levelEigProj (n - k.natAbs) (β - k) (uKernelInv * stepFactor k) *
                B k.natAbs k) := by
        have h := congrArg (WordSeries.coeff w) (scaledCoeff_eigenCoeff_eq_sum_diag ha n β)
        rwa [WordSeries.coeff_add, coeff_sum_finset,
          show WordSeries.coeff w (if n = β.natAbs then B β.natAbs β else 0) =
            if n = β.natAbs then WordSeries.coeff w (B β.natAbs β) else 0 by
            split_ifs <;> simp] at h
      have hA_eq := congrArg (WordSeries.coeff w) (eigenCoeff_eq_scaledCoeff ha habs)
      rw [WordSeries.coeff_smul, smul_eq_mul] at hA_eq
      rw [boundaryOpWeight_eq_mul_scale habs hev, mul_assoc]
      by_cases hnb : n = β.natAbs
      · subst hnb
        rw [ite_eq_left rfl]
        have hsum0 : ∑ k ∈ Finset.Icc (-(β.natAbs : ℤ)) β.natAbs,
              WordSeries.coeff w (levelEigProj (β.natAbs - k.natAbs) (β - k)
                (uKernelInv * stepFactor k) * B k.natAbs k) = 0 := by
          rw [ite_eq_left rfl] at heqB
          linear_combination -heqB
        rw [hsum0, mul_zero, mul_zero, add_zero]
        have hprod : (((((β.natAbs : ℤ) - β).toNat / 2).factorial : ℂ) *
            ((((β.natAbs : ℤ) + β).toNat / 2).factorial : ℂ)) = (β.natAbs.factorial : ℂ) := by
          rcases le_or_gt 0 β with hβ0 | hβ0
          · have h1 : ((β.natAbs : ℤ) - β).toNat / 2 = 0 := by omega
            have h2 : ((β.natAbs : ℤ) + β).toNat / 2 = β.natAbs := by omega
            rw [h1, h2]; simp
          · have h1 : ((β.natAbs : ℤ) - β).toNat / 2 = β.natAbs := by omega
            have h2 : ((β.natAbs : ℤ) + β).toNat / 2 = 0 := by omega
            rw [h1, h2]; simp
        have hfac : (β.natAbs.factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2 : (2 : ℂ) ^ β.natAbs ≠ 0 := pow_ne_zero β.natAbs (by norm_num)
        have hq_pm : (-1 : ℂ) ^ (((β.natAbs : ℤ) - β).toNat / 2) = 1 ∨
            (-1 : ℂ) ^ (((β.natAbs : ℤ) - β).toNat / 2) = -1 := by
          induction (((β.natAbs : ℤ) - β).toNat / 2) with
          | zero => left; rfl
          | succ m ih => rcases ih with h | h <;> simp [pow_succ, h]
        dsimp only [A] at hA_eq ⊢
        rw [hA_eq, hprod]
        rcases hq_pm with hq1 | hq1 <;> rw [hq1] <;> field_simp [hfac, h2] <;> ring
      · rw [ite_eq_right hnb, zero_add] at heqB ⊢
        rw [← heqB, ← hA_eq]
    · have hA0 : WordSeries.coeff w (A n β) = 0 := by
        dsimp only [A]
        rw [eigenRecurrence_eq_zero_of_not_even (isEigenRecurrenceSeq_eigenCoeff ha) hev,
          WordSeries.coeff_zero]
      have hne_diag : n ≠ β.natAbs := by
        intro h; subst h; exact hev (even_natAbs_sub β)
      rw [ite_eq_right hne_diag, zero_add, hA0, mul_zero, mul_eq_zero]; right
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn := natAbs_le_of_mem_Icc hk
      have hodd : ¬ Even (((n - k.natAbs : ℕ) : ℤ) - (β - k)) := by
        have hevk := even_natAbs_sub k
        rcases hevk with ⟨m, hm⟩
        have hdiff : ((n - k.natAbs : ℕ) : ℤ) - (β - k) = ((n : ℤ) - β) - 2 * m := by omega
        rw [hdiff]; intro ⟨r, hr⟩; exact hev ⟨r + m, by omega⟩
      rw [levelEigProj_eq_zero_of_odd hodd, zero_mul, WordSeries.coeff_zero]
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hrow]
  have hproj_one : ∀ β : ℤ,
      ∑ n ∈ Finset.range (L + 1), WordSeries.coeff w (A n β) =
        if β = 0 then WordSeries.coeff w (1 : ComplexTensorSeries) else 0 := fun β ↦ by
    have hsum_proj : ∑ n ∈ Finset.range (L + 1), WordSeries.coeff w (A n β) =
        WordSeries.coeff w (eigProj β (ofRealSeries (∑ n ∈ Finset.range (L + 1), a n))) := by
      rw [map_sum, map_sum, coeff_sum_finset]; rfl
    rw [hsum_proj]
    have hL : WordSeries.coeff w (eigProj β (ofRealSeries (∑ n ∈ Finset.range (L + 1), a n))) =
        WordSeries.coeff w
          (levelEigProj L β (ofRealSeries (∑ n ∈ Finset.range (L + 1), a n))) := by
      rw [levelEigProj_def, WordSeries.coeff_homogeneousProj, ite_eq_left rfl]
    rw [hL, levelEigProj_comm]
    have h1 : WordSeries.homogeneousProj ℂ (Fin 2) L
        (ofRealSeries (∑ n ∈ Finset.range (L + 1), a n)) =
        WordSeries.homogeneousProj ℂ (Fin 2) L (1 : ComplexTensorSeries) := by
      ext u; rw [WordSeries.coeff_homogeneousProj, WordSeries.coeff_homogeneousProj]
      by_cases hu : u.toList.length = L
      · have hsum_r : WordSeries.coeff u (∑ n ∈ Finset.range (L + 1), a n) =
            ∑ n ∈ Finset.range (u.toList.length + 1), WordSeries.coeff u (a n) := by
          rw [hu, coeff_sum_finset_r]
        rw [ite_eq_left hu, ite_eq_left hu, coeff_ofRealSeries, hsum_r, hbdry u,
          WordSeries.coeff_one, WordSeries.coeff_one]
        split_ifs <;> simp
      · rw [ite_eq_right hu, ite_eq_right hu]
    rw [h1, ← levelEigProj_comm, levelEigProj_def, WordSeries.coeff_homogeneousProj,
      ite_eq_left rfl, eigProj_one]
    split_ifs <;> simp
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(L : ℤ)) L := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finset.sum_eq_single (0 : ℤ)]
  · rw [hproj_one 0, ite_eq_left rfl]; simp
  · intro β _ hβ0; rw [hproj_one β, ite_eq_right hβ0, mul_zero]
  · exact fun hnot ↦ (hnot h0_mem).elim

/-- Neumann series solution `diagSeriesB (eigenCoeff a) = ∑_{l=0}^∞ (-1)^l S^l(1)`. -/
theorem diagSeriesB_eq_neumannAltSeries {a : ℕ → RealTensorSeries}
    (ha : IsFrobeniusCoeffSeq a)
    (hbdry : ∀ w : FreeMonoid (Fin 2),
      ∑ n ∈ Finset.range (w.toList.length + 1), WordSeries.coeff w (a n) =
        WordSeries.coeff w (1 : RealTensorSeries)) :
    diagSeriesB (eigenCoeff a) = neumannAltSeries boundaryOpS 1 :=
  eq_neumannAltSeries_of_add_apply_eq boundaryOpS_strictly_degree_raising
    (diagSeriesB_add_boundaryOpS_eq_one ha hbdry)

/-- Explicit alternating Neumann series representation of every diagonal scaled coefficient
$b_{|k|}^k = \rho^k[\sum_{l=0}^{\infty} (-1)^l S^l(\mathbf{1})]$. -/
theorem diagCoeff_eq_eigProj_neumannAltSeries {a : ℕ → RealTensorSeries}
    (ha : IsFrobeniusCoeffSeq a)
    (hbdry : ∀ w : FreeMonoid (Fin 2),
      ∑ n ∈ Finset.range (w.toList.length + 1), WordSeries.coeff w (a n) =
        WordSeries.coeff w (1 : RealTensorSeries)) (k : ℤ) :
    scaledCoeff (eigenCoeff a) k.natAbs k = eigProj k (neumannAltSeries boundaryOpS 1) := by
  rw [← eigProj_diagSeriesB (fun n β ↦ by simp) k, diagSeriesB_eq_neumannAltSeries ha hbdry]

/-- The radial expected-signature coefficient sequence `radialCoeff` satisfies
`IsFrobeniusCoeffSeq`. -/
theorem isFrobeniusCoeffSeq_radialCoeff : IsFrobeniusCoeffSeq radialCoeff :=
  ⟨fun _ _ h ↦ homogeneousProj_radialCoeff_eq_zero_of_lt h,
    rotDeriv_sq_radialCoeff_zero,
    radialCoeff_one_add_rotDeriv_sq,
    fun _ hn ↦ radialCoeff_recurrence hn⟩

/-- Explicit alternating Neumann series representation of the diagonal scaled radial expected
signature coefficients `scaledCoeff (eigenCoeff radialCoeff) k.natAbs k`. -/
theorem radialDiagCoeff_eq_eigProj_neumannAltSeries (k : ℤ) :
    scaledCoeff (eigenCoeff radialCoeff) k.natAbs k =
      eigProj k (neumannAltSeries boundaryOpS 1) :=
  diagCoeff_eq_eigProj_neumannAltSeries isFrobeniusCoeffSeq_radialCoeff sum_radialCoeff_eq_one k

/-! ### 2. Rotated Spectral Series Representation and Un-Scaled Counterexample -/

private lemma sum_Icc_triangle_swap (L : ℕ) (F : ℕ → ℤ → ℂ) :
    ∑ β ∈ Finset.Icc (-(L : ℤ)) L, ∑ n ∈ Finset.Icc β.natAbs L, F n β =
      ∑ n ∈ Finset.Icc 0 L, ∑ β ∈ Finset.Icc (-(L : ℤ)) L,
        if β.natAbs ≤ n then F n β else 0 := by
  have h1 : ∀ β ∈ Finset.Icc (-(L : ℤ)) L, ∑ n ∈ Finset.Icc β.natAbs L, F n β =
      ∑ n ∈ Finset.Icc 0 L, if β.natAbs ≤ n then F n β else 0 := fun β _ ↦ by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]

private lemma coeff_scaledCoeff_radialCoeff_eq_zero_of_not_mem (u : FreeMonoid (Fin 2))
    {β : ℤ} {n : ℕ} (hn : n ∉ Finset.Icc β.natAbs u.toList.length) :
    WordSeries.coeff u (scaledCoeff (eigenCoeff radialCoeff) n β) = 0 := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
  rcases hn with hlt | hgt
  · rw [scaledCoeff_eq_zero_of_lt_abs _ (by rw [Int.abs_eq_natAbs]; omega), WordSeries.coeff_zero]
  · have hp := congrArg (WordSeries.coeff u)
      (homogeneousProj_scaledCoeff_eq_zero_of_lt
        (fun _ _ γ h ↦
          homogeneousProj_eigenCoeff_eq_zero_of_lt isFrobeniusCoeffSeq_radialCoeff h γ)
        hgt β)
    rwa [WordSeries.coeff_homogeneousProj, ite_eq_left rfl, WordSeries.coeff_zero] at hp

/-- Polar rotated spectral series representation of the expected signature
$\Phi_{\mathbb{D}}(r\cos\theta, r\sin\theta)$ in terms of the scaled spectral coefficients
$b_n^\beta = \mathrm{scaledCoeff}\,(\mathrm{eigenCoeff}\,\mathrm{radialCoeff})\, n\, \beta$,
including the $1 / 2^n$ scaling factor. -/
theorem expectedSigDisc_polarPoint_eq_series (r θ : ℝ) (w : FreeMonoid (Fin 2)) :
    WordSeries.coeff w (ofRealSeries (expectedSigDisc (polarPoint r θ))) =
      WordSeries.coeff w
        (rotSeriesC θ
          (WordSeries.mk fun u ↦
            ∑ β ∈ Finset.Icc (-(u.toList.length : ℤ)) u.toList.length,
              ∑ n ∈ Finset.Icc β.natAbs u.toList.length,
                ((((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
                    (((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
                      ((((n : ℤ) + β).toNat / 2).factorial : ℂ))) *
                  (1 / (2 : ℂ) ^ n)) * (r : ℂ) ^ n) *
                  WordSeries.coeff u (scaledCoeff (eigenCoeff radialCoeff) n β))) := by
  rw [expectedSigDisc_polarPoint, ← rotSeriesC_ofRealSeries]
  congr 2; ext u
  rw [WordSeries.coeff_mk, coeff_ofRealSeries, coeff_radialSig,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le
      ((natDegree_polyAtRadial_le _).trans (totalDegree_expectedSigDiscPoly_le u)))]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ← coeff_radialCoeff,
    ← coeff_ofRealSeries]
  have hrange : Finset.range (u.toList.length + 1) = Finset.Icc 0 u.toList.length := by
    ext x; simp
  rw [hrange, sum_Icc_triangle_swap u.toList.length]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have ha_sum : WordSeries.coeff u (ofRealSeries (radialCoeff n)) =
      ∑ β ∈ Finset.Icc (-(u.toList.length : ℤ)) u.toList.length,
        WordSeries.coeff u (eigenCoeff radialCoeff n β) := by
    have h1 := congrArg (WordSeries.coeff u) (sum_eigenCoeff_level radialCoeff u.toList.length n)
    rw [WordSeries.coeff_homogeneousProj, ite_eq_left rfl, coeff_sum_finset] at h1
    rw [← h1]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [WordSeries.coeff_homogeneousProj, ite_eq_left rfl]
  rw [ha_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  by_cases hβn : β.natAbs ≤ n
  · have habs : |β| ≤ (n : ℤ) := by rw [Int.abs_eq_natAbs]; omega
    have heq := congrArg (WordSeries.coeff u)
      (eigenCoeff_eq_scaledCoeff isFrobeniusCoeffSeq_radialCoeff habs)
    rw [WordSeries.coeff_smul, smul_eq_mul] at heq
    rw [ite_eq_left hβn, heq]; ring
  · have hlt : (n : ℤ) < |β| := by rw [Int.abs_eq_natAbs]; omega
    rw [ite_eq_right hβn, eigenCoeff_eq_zero_of_lt_abs isFrobeniusCoeffSeq_radialCoeff hlt,
      WordSeries.coeff_zero, zero_mul]

/-- Cartesian rotated spectral series representation of $\Phi_{\mathbb{D}}(z)$: every point
$z \in \mathbb{R}^2$ admits polar coordinates $z = (r \cos\theta, r \sin\theta)^T$ with $r \ge 0$
for which $\Phi_{\mathbb{D}}(z)$ is given by the rotated spectral series. -/
theorem expectedSigDisc_eq_series (z : EuclideanSpace ℝ (Fin 2)) :
    ∃ r ≥ 0, ∃ θ : ℝ, z = polarPoint r θ ∧ ∀ w : FreeMonoid (Fin 2),
      WordSeries.coeff w (ofRealSeries (expectedSigDisc z)) =
        WordSeries.coeff w
          (rotSeriesC θ
            (WordSeries.mk fun u ↦
              ∑ β ∈ Finset.Icc (-(u.toList.length : ℤ)) u.toList.length,
                ∑ n ∈ Finset.Icc β.natAbs u.toList.length,
                  ((((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
                      (((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
                        ((((n : ℤ) + β).toNat / 2).factorial : ℂ))) *
                    (1 / (2 : ℂ) ^ n)) * (r : ℂ) ^ n) *
                    WordSeries.coeff u (scaledCoeff (eigenCoeff radialCoeff) n β))) := by
  obtain ⟨r, hr, θ, rfl, _⟩ := exists_polarPoint z
  exact ⟨r, hr, θ, rfl, expectedSigDisc_polarPoint_eq_series r θ⟩

/-- Summability of the inner $n$-series in the rotated spectral representation of
$\Phi_{\mathbb{D}}$ for every fixed $\beta \in \mathbb{Z}$ and word $u$. -/
theorem summable_mainTheorem_inner (r : ℝ) (u : FreeMonoid (Fin 2)) (β : ℤ) :
    Summable fun n : ℕ ↦
      ((((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
          (((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
            ((((n : ℤ) + β).toNat / 2).factorial : ℂ))) *
        (1 / (2 : ℂ) ^ n)) * (r : ℂ) ^ n) *
        WordSeries.coeff u (scaledCoeff (eigenCoeff radialCoeff) n β) :=
  summable_of_ne_finset_zero (s := Finset.Icc β.natAbs u.toList.length) fun _ hn ↦ by
    rw [coeff_scaledCoeff_radialCoeff_eq_zero_of_not_mem u hn, mul_zero]

/-- Summability of the outer $\beta$-series in the rotated spectral representation of
$\Phi_{\mathbb{D}}$ for every word $u$. -/
theorem summable_mainTheorem_outer (r : ℝ) (u : FreeMonoid (Fin 2)) :
    Summable fun β : ℤ ↦ ∑' n : ℕ,
      ((((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
          (((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
            ((((n : ℤ) + β).toNat / 2).factorial : ℂ))) *
        (1 / (2 : ℂ) ^ n)) * (r : ℂ) ^ n) *
        WordSeries.coeff u (scaledCoeff (eigenCoeff radialCoeff) n β) :=
  summable_of_ne_finset_zero (s := Finset.Icc (-(u.toList.length : ℤ)) u.toList.length)
    fun β hβ ↦ by
      have hgt := lt_natAbs_of_not_mem_Icc hβ
      rw [tsum_eq_sum (s := Finset.Icc β.natAbs u.toList.length) fun _ hn ↦ by
        rw [coeff_scaledCoeff_radialCoeff_eq_zero_of_not_mem u hn, mul_zero]]
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Coordinatewise infinite `tsum` representation of $\Phi_{\mathbb{D}}(r\cos\theta, r\sin\theta)$
over $\beta \in \mathbb{Z}$ and $n \in \mathbb{N}$ (with $b_n^\beta = 0$ for $n < |\beta|$). -/
theorem expectedSigDisc_polarPoint_eq_tsum (r θ : ℝ) (w : FreeMonoid (Fin 2)) :
    WordSeries.coeff w (ofRealSeries (expectedSigDisc (polarPoint r θ))) =
      WordSeries.coeff w
        (rotSeriesC θ
          (WordSeries.mk fun u ↦
            ∑' β : ℤ, ∑' n : ℕ,
              ((((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
                  (((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
                    ((((n : ℤ) + β).toNat / 2).factorial : ℂ))) *
                (1 / (2 : ℂ) ^ n)) * (r : ℂ) ^ n) *
                WordSeries.coeff u (scaledCoeff (eigenCoeff radialCoeff) n β))) := by
  rw [expectedSigDisc_polarPoint_eq_series]
  congr 2; ext u
  rw [WordSeries.coeff_mk, WordSeries.coeff_mk]
  symm
  rw [tsum_eq_sum (s := Finset.Icc (-(u.toList.length : ℤ)) u.toList.length) fun β hβ ↦ by
    have hgt := lt_natAbs_of_not_mem_Icc hβ
    rw [tsum_eq_sum (s := Finset.Icc β.natAbs u.toList.length) fun _ hn ↦ by
      rw [coeff_scaledCoeff_radialCoeff_eq_zero_of_not_mem u hn, mul_zero]]
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]]
  exact Finset.sum_congr rfl fun β _ ↦
    tsum_eq_sum fun _ hn ↦ by
      rw [coeff_scaledCoeff_radialCoeff_eq_zero_of_not_mem u hn, mul_zero]

/-- Cartesian coordinatewise infinite `tsum` representation of $\Phi_{\mathbb{D}}(z)$ for any
$z \in \mathbb{R}^2$. -/
theorem expectedSigDisc_eq_tsum (z : EuclideanSpace ℝ (Fin 2)) :
    ∃ r ≥ 0, ∃ θ : ℝ, z = polarPoint r θ ∧ ∀ w : FreeMonoid (Fin 2),
      WordSeries.coeff w (ofRealSeries (expectedSigDisc z)) =
        WordSeries.coeff w
          (rotSeriesC θ
            (WordSeries.mk fun u ↦
              ∑' β : ℤ, ∑' n : ℕ,
                ((((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
                    (((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
                      ((((n : ℤ) + β).toNat / 2).factorial : ℂ))) *
                  (1 / (2 : ℂ) ^ n)) * (r : ℂ) ^ n) *
                  WordSeries.coeff u (scaledCoeff (eigenCoeff radialCoeff) n β))) := by
  obtain ⟨r, hr, θ, rfl, _⟩ := exists_polarPoint z
  exact ⟨r, hr, θ, rfl, expectedSigDisc_polarPoint_eq_tsum r θ⟩

/-- Evaluating the rotated spectral sum without the $1 / 2^n$ factor at `polarPoint r 0` on
$e_1 \otimes e_1$ yields $\frac{1}{4} - r^2 \neq \frac{1 - r^2}{4} =
\rho_{e_1 \otimes e_1}[\Phi_{\mathbb{D}}(r, 0)]$ for every $r \neq 0$ with $|r| \le 1$
(including both interior open-disc points $|r| < 1$ and the boundary $r = 1$). -/
theorem unscaled_mainTheorem_formula_ne_expectedSigDisc_of_ne_zero
    {r : ℝ} (hr0 : r ≠ 0) (hr1 : |r| ≤ 1) :
    let w : FreeMonoid (Fin 2) := FreeMonoid.of 0 * FreeMonoid.of 0
    WordSeries.coeff w
        (rotSeriesC 0
          (WordSeries.mk fun u ↦
            ∑ β ∈ Finset.Icc (-(u.toList.length : ℤ)) u.toList.length,
              ∑ n ∈ Finset.Icc β.natAbs u.toList.length,
                (((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
                    (((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
                      ((((n : ℤ) + β).toNat / 2).factorial : ℂ))) * (r : ℂ) ^ n) *
                  WordSeries.coeff u (scaledCoeff (eigenCoeff radialCoeff) n β))) ≠
      WordSeries.coeff w (ofRealSeries (expectedSigDisc (polarPoint r 0))) := by
  intro w
  have hwlen : w.toList.length = 2 := by simp [w]
  have hc_eval : ∀ s : ℝ, |s| ≤ 1 →
      Polynomial.eval s (polyAtRadial (expectedSigDiscPoly w)) = (1 - s ^ 2) * (1 / 4) := by
    have hpois : discFactor * MvPolynomial.C (1 / 4 : ℝ) = discPoissonPoly (-1) := by
      refine eq_discPoissonPoly_of_laplacian_eq ?_
      have hlap4 : MvPolynomial.laplacian discFactor = -4 := by
        rw [discFactor_eq, sq, sq, MvPolynomial.laplacian_apply, Fin.sum_univ_two]
        simp; ring
      rw [mul_comm, ← MvPolynomial.smul_eq_C_mul, LinearMap.map_smul, hlap4,
        show (-4 : MvPolynomial (Fin 2) ℝ) = (-4 : ℝ) • 1 by
          rw [MvPolynomial.smul_eq_C_mul, mul_one, map_neg, map_ofNat],
        smul_smul, show (1 / 4 : ℝ) * (-4 : ℝ) = -1 by norm_num, neg_one_smul]
    have he1_mul : ∀ b : RealTensorSeries,
        WordSeries.coeff w (e1R * b) = WordSeries.coeff (FreeMonoid.of 0) b := fun b ↦ by
      have hx : e1R = WordSeries.monomial (FreeMonoid.of 0) 1 := by
        rw [e1R_def]; simpa using WordSeries.list_prod_X (R := ℝ) [0]
      rw [hx]; exact (WordSeries.coeff_monomial_mul (FreeMonoid.of 0) (FreeMonoid.of 0) 1 b).trans
        (one_mul _)
    have he2_mul : ∀ b : RealTensorSeries, WordSeries.coeff w (e2R * b) = 0 := fun b ↦ by
      rw [e2R_def, WordSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [WordSeries.coeff_X, ite_eq_right (fun h ↦ by
        have := congrArg FreeMonoid.toList (Finset.mem_mulAntidiagonal.mp hp)
        simp [h, w] at this), zero_mul]
    have hc_of0 : ∀ x, WordSeries.coeff (FreeMonoid.of 0) (expectedSigDisc x) = 0 := fun _ ↦ by
      simp
    have hsol := isLyonsNiDiscSolution_expectedSigDisc
    have hunique := discPoissonPoly_unique_eval (-1) (hsol.1 w) (hsol.2.1 w)
      (fun z hz ↦ by
        have hpde := congrArg (WordSeries.coeff w) (hsol.2.2.1 z hz)
        have hd0 : partialZ 0 (fun x ↦ WordSeries.coeff (FreeMonoid.of 0) (expectedSigDisc x)) z =
            0 := by
          rw [show (fun x ↦ WordSeries.coeff (FreeMonoid.of 0) (expectedSigDisc x)) =
            Function.const _ (0 : ℝ) from funext hc_of0, partialZ_def, fderiv_const]
          rfl
        have hx0 : e1R = WordSeries.monomial (FreeMonoid.of 0) 1 := by
          rw [e1R_def]; simpa using WordSeries.list_prod_X (R := ℝ) [0]
        have hc1 := (expectedSigDisc_zero_level z).1
        rw [WordSeries.constantCoeff_apply] at hc1
        have hmon : WordSeries.coeff (FreeMonoid.of 0) (e1R * expectedSigDisc z) = 1 := by
          rw [hx0]
          simpa [hc1] using WordSeries.coeff_monomial_mul (FreeMonoid.of (0 : Fin 2)) 1 (1 : ℝ)
            (expectedSigDisc z)
        rw [coeff_laplacianSeries] at hpde
        rw [hpde, sub_eq_add_neg, neg_mul, WordSeries.coeff_add, WordSeries.coeff_neg,
          WordSeries.coeff_neg, WordSeries.coeff_smul, WordSeries.coeff_add, he1_mul, he2_mul,
          coeff_partialSeries, hd0, isoTensorR_def, add_mul, mul_assoc, mul_assoc,
          WordSeries.coeff_add, he1_mul, he2_mul, hmon]
        simp)
      (fun z hz ↦ by
        rw [hsol.2.2.2 z hz, WordSeries.coeff_one, ite_eq_right (by intro h; simp [w] at h)])
    intro s hs
    calc Polynomial.eval s (polyAtRadial (expectedSigDiscPoly w))
        = WordSeries.coeff w (expectedSigDisc (polarPoint s 0)) := by simp
      _ = MvPolynomial.eval (polarPoint s 0) (discPoissonPoly (-1)) :=
          hunique (polarPoint s 0) (polarPoint_mem_closedUnitDisc_iff.mpr hs)
      _ = (1 - s ^ 2) * (1 / 4) := by
          rw [← hpois, map_mul, eval_discFactor, norm_polarPoint, sq_abs, MvPolynomial.eval_C]
  let P := polyAtRadial (expectedSigDiscPoly w)
  have hP_eval : ∀ s : ℝ, P.eval s = P.coeff 0 + P.coeff 1 * s + P.coeff 2 * s ^ 2 := fun s ↦ by
    have hdeg : P.natDegree < 3 := Nat.lt_succ_of_le
      ((natDegree_polyAtRadial_le _).trans
        ((totalDegree_expectedSigDiscPoly_le w).trans_eq hwlen))
    rw [Polynomial.eval_eq_sum_range' hdeg, show Finset.range 3 = {0, 1, 2} by decide]
    simp only [Finset.mem_insert, zero_ne_one, OfNat.zero_ne_ofNat, Finset.mem_singleton,
      or_self, not_false_eq_true, Finset.sum_insert, OfNat.one_ne_ofNat, Finset.sum_singleton,
      pow_zero, mul_one, pow_one]
    ring
  have he0 := (hP_eval 0).symm.trans (hc_eval 0 (by norm_num))
  have he1 := (hP_eval 1).symm.trans (hc_eval 1 (by norm_num))
  have hem1 := (hP_eval (-1)).symm.trans (hc_eval (-1) (by norm_num))
  have hc0 : WordSeries.coeff w (ofRealSeries (radialCoeff 0)) = 1 / 4 := by
    rw [coeff_ofRealSeries, coeff_radialCoeff, show P.coeff 0 = 1 / 4 by linarith]; norm_num
  have hc1 : WordSeries.coeff w (ofRealSeries (radialCoeff 1)) = 0 := by
    rw [coeff_ofRealSeries, coeff_radialCoeff, show P.coeff 1 = 0 by linarith]; norm_num
  have hc2 : WordSeries.coeff w (ofRealSeries (radialCoeff 2)) = -(1 / 4) := by
    rw [coeff_ofRealSeries, coeff_radialCoeff, show P.coeff 2 = -(1 / 4) by linarith]; norm_num
  have hrot0 : rotSeriesC 0 = AlgHom.id ℂ _ := by
    have hmap1 : Matrix.map (1 : Matrix (Fin 2) (Fin 2) ℝ) Complex.ofReal = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    ext a v; rw [rotSeriesC_def, rotMatrix_zero, hmap1, tensorExtend_one_matrix]
  have hrhs : WordSeries.coeff w (ofRealSeries (expectedSigDisc (polarPoint r 0))) =
      (((1 - r ^ 2) * (1 / 4) : ℝ) : ℂ) := by
    rw [coeff_ofRealSeries, coeff_expectedSigDisc, ← eval_polyAtRadial, hc_eval r hr1]
  rw [hrhs, hrot0, AlgHom.id_apply, WordSeries.coeff_mk, hwlen]
  have hterm : ∀ n ∈ Finset.Icc (0 : ℕ) 2,
      (∑ β ∈ Finset.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ),
        if β.natAbs ≤ n then
          (((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
              (((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
                ((((n : ℤ) + β).toNat / 2).factorial : ℂ))) * (r : ℂ) ^ n) *
            WordSeries.coeff w (scaledCoeff (eigenCoeff radialCoeff) n β)
        else 0) = (2 : ℂ) ^ n * (r : ℂ) ^ n *
          WordSeries.coeff w (ofRealSeries (radialCoeff n)) := fun n hn ↦ by
    rw [Finset.mem_Icc] at hn
    have hsum : (∑ β ∈ Finset.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ),
          if β.natAbs ≤ n then
            (((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
                (((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
                  ((((n : ℤ) + β).toNat / 2).factorial : ℂ))) * (r : ℂ) ^ n) *
              WordSeries.coeff w (scaledCoeff (eigenCoeff radialCoeff) n β)
          else 0) =
        ((2 : ℂ) ^ n * (r : ℂ) ^ n) * ∑ β ∈ Finset.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ),
          WordSeries.coeff w (eigenCoeff radialCoeff n β) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
      by_cases hβn : β.natAbs ≤ n
      · have habs : |β| ≤ (n : ℤ) := by rw [Int.abs_eq_natAbs]; omega
        have heq := congrArg (WordSeries.coeff w)
          (eigenCoeff_eq_scaledCoeff isFrobeniusCoeffSeq_radialCoeff habs)
        rw [WordSeries.coeff_smul, smul_eq_mul] at heq
        have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
        rw [ite_eq_left hβn, heq]; field_simp [h2]
      · have hlt : (n : ℤ) < |β| := by rw [Int.abs_eq_natAbs]; omega
        rw [ite_eq_right hβn, eigenCoeff_eq_zero_of_lt_abs isFrobeniusCoeffSeq_radialCoeff hlt,
          WordSeries.coeff_zero, mul_zero]
    rw [hsum]; congr 1
    have h1 := congrArg (WordSeries.coeff w) (sum_eigenCoeff_level radialCoeff 2 n)
    rw [WordSeries.coeff_homogeneousProj, ite_eq_left hwlen, coeff_sum_finset] at h1
    rw [← h1]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [WordSeries.coeff_homogeneousProj, ite_eq_left hwlen]
  rw [sum_Icc_triangle_swap 2, Finset.sum_congr rfl hterm,
    show Finset.Icc (0 : ℕ) 2 = {0, 1, 2} by decide]
  simp only [Finset.mem_insert, zero_ne_one, OfNat.zero_ne_ofNat, Finset.mem_singleton,
    or_self, not_false_eq_true, Finset.sum_insert, OfNat.one_ne_ofNat, Finset.sum_singleton,
    pow_zero, one_mul, hc0, pow_one, hc1, mul_zero, hc2]
  intro heq
  push_cast at heq
  have hsq : (r : ℂ) * (r : ℂ) = 0 := by linear_combination -(4 / 3 : ℂ) * heq
  exact Complex.ofReal_ne_zero.mpr hr0 (mul_self_eq_zero.mp hsq)

/-- Evaluating the rotated spectral sum without the $1 / 2^n$ factor at the interior open-disc
point $z = (1 / 2, 0)^T \in \mathbb{D}$ ($r = 1 / 2$, $\theta = 0$) on the word $e_1 \otimes e_1$
yields $0 \neq 3 / 16 = \rho_{e_1 \otimes e_1}[\Phi_{\mathbb{D}}(1 / 2, 0)]$. -/
theorem unscaled_mainTheorem_formula_ne_expectedSigDisc :
    let w : FreeMonoid (Fin 2) := FreeMonoid.of 0 * FreeMonoid.of 0
    polarPoint (1 / 2) 0 ∈ unitDisc ∧
      WordSeries.coeff w
          (rotSeriesC 0
            (WordSeries.mk fun u ↦
              ∑ β ∈ Finset.Icc (-(u.toList.length : ℤ)) u.toList.length,
                ∑ n ∈ Finset.Icc β.natAbs u.toList.length,
                  (((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
                      (((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
                        ((((n : ℤ) + β).toNat / 2).factorial : ℂ))) * (1 / 2 : ℂ) ^ n) *
                    WordSeries.coeff u (scaledCoeff (eigenCoeff radialCoeff) n β))) ≠
        WordSeries.coeff w (ofRealSeries (expectedSigDisc (polarPoint (1 / 2) 0))) :=
  ⟨polarPoint_mem_unitDisc_iff.mpr (by norm_num), by
    simpa using unscaled_mainTheorem_formula_ne_expectedSigDisc_of_ne_zero
      (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)⟩

/-- Infinite-`tsum` counterpart of `unscaled_mainTheorem_formula_ne_expectedSigDisc`: omitting the
$1 / 2^n$ factor in the coordinatewise `tsum` spectral formula at the interior open-disc point
$z = (1 / 2, 0)^T \in \mathbb{D}$ also fails on the word $e_1 \otimes e_1$. -/
theorem unscaled_mainTheorem_tsum_ne_expectedSigDisc :
    let w : FreeMonoid (Fin 2) := FreeMonoid.of 0 * FreeMonoid.of 0
    polarPoint (1 / 2) 0 ∈ unitDisc ∧
      WordSeries.coeff w
          (rotSeriesC 0
            (WordSeries.mk fun u ↦
              ∑' β : ℤ, ∑' n : ℕ,
                (((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
                    (((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
                      ((((n : ℤ) + β).toNat / 2).factorial : ℂ))) * (1 / 2 : ℂ) ^ n) *
                  WordSeries.coeff u (scaledCoeff (eigenCoeff radialCoeff) n β))) ≠
        WordSeries.coeff w (ofRealSeries (expectedSigDisc (polarPoint (1 / 2) 0))) := by
  refine ⟨unscaled_mainTheorem_formula_ne_expectedSigDisc.1, ?_⟩
  have heq :
      (WordSeries.mk fun u ↦
        ∑' β : ℤ, ∑' n : ℕ,
          (((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
              (((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
                ((((n : ℤ) + β).toNat / 2).factorial : ℂ))) * (1 / 2 : ℂ) ^ n) *
            WordSeries.coeff u (scaledCoeff (eigenCoeff radialCoeff) n β)) =
      WordSeries.mk fun u ↦
        ∑ β ∈ Finset.Icc (-(u.toList.length : ℤ)) u.toList.length,
          ∑ n ∈ Finset.Icc β.natAbs u.toList.length,
            (((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
                (((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
                  ((((n : ℤ) + β).toNat / 2).factorial : ℂ))) * (1 / 2 : ℂ) ^ n) *
              WordSeries.coeff u (scaledCoeff (eigenCoeff radialCoeff) n β) := by
    ext u
    rw [WordSeries.coeff_mk, WordSeries.coeff_mk,
      tsum_eq_sum (s := Finset.Icc (-(u.toList.length : ℤ)) u.toList.length) fun β hβ ↦ by
        have hgt := lt_natAbs_of_not_mem_Icc hβ
        rw [tsum_eq_sum (s := Finset.Icc β.natAbs u.toList.length) fun _ hn ↦ by
          rw [coeff_scaledCoeff_radialCoeff_eq_zero_of_not_mem u hn, mul_zero]]
        rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]]
    exact Finset.sum_congr rfl fun β _ ↦
      tsum_eq_sum fun _ hn ↦ by
        rw [coeff_scaledCoeff_radialCoeff_eq_zero_of_not_mem u hn, mul_zero]
  intro hneq
  rw [heq] at hneq
  exact unscaled_mainTheorem_formula_ne_expectedSigDisc.2 hneq

end Papers.arxiv_2311_03279
