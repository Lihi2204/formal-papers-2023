module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Patra, Jyoti Rani, Sanjay Kumar
   Mahto, "Spectral properties of the Rhaly operator on weighted null sequence spaces and
   associated operator ideals", arXiv:2305.04624, https://arxiv.org/abs/2305.04624. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.MatrixClass

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Spectral Asymptotics for Rhaly Operators

Formalizes the asymptotic and disk-inversion lemmas for Section 4 of Patra, Rani, and Mahto
(`arXiv:2305.04624` / `arXiv:2305.04624v1`) under standard Lean axioms, together with
unconditional tail estimates and explicit counterexamples to the unguarded asymptotic claims in
the source manuscript.

## Main declarations

* **Asymptotic equivalence**: `SeqAsymp`, `seqAsymp_def`, `seqAsymp_iff_pos_bounds`,
  `seqAsymp_refl`, `seqAsymp_symm`, `seqAsymp_trans`, `seqAsymp_const_mul_pos`.
* **Disk-inversion geometry**: `norm_sub_half_lt_iff_re_inv_gt`,
  `norm_sub_half_eq_iff_re_inv_eq`, `norm_sub_half_gt_iff_re_inv_lt`.
* **Repaired product asymptotics**: `chi_pos_of_tendsto`, `tendsto_zero_of_mul_tendsto`,
  `lemmaeq1_repaired`, `eq1_repaired`, `prod_sub_ratio_asymp`.
* **Unconditional product bounds**: `prod_inv_le_rpow_of_re_inv_mul_lt`,
  `prod_ge_rpow_of_gt_chi`, `prod_le_prod_of_le`.
* **Counterexamples**: `logPerturbSeq`, `logPerturbSeq_pos`, `tendsto_mul_logPerturbSeq`,
  `logPerturbSeq_lt_two`, `not_seqAsymp_logPerturbSeq`, `not_seqAsymp_range_logPerturbSeq`.

## Source correspondence

* `Manuscript.tex:391-397`: `SeqAsymp`, `eq1_repaired`, and counterexample
  `not_seqAsymp_range_logPerturbSeq`.
* `Manuscript.tex:402-407`: `lemmaeq1_repaired` and counterexample
  `not_seqAsymp_logPerturbSeq`.
* `Manuscript.tex:560-567`: `norm_sub_half_lt_iff_re_inv_gt`,
  `norm_sub_half_eq_iff_re_inv_eq`, `norm_sub_half_gt_iff_re_inv_lt`.
* `Manuscript.tex:649-652`: `prod_sub_ratio_asymp` and unconditional upper bound
  `prod_inv_le_rpow_of_re_inv_mul_lt`.

## Formalization Notes

In `Manuscript.tex:391-424` (`\label{eq1}` and `\label{lemmaeq1}`), replacing
`∑_{k = m + 1}^n a_k` by `χ ∑_{k = m + 1}^n k⁻¹ + O(1)` requires boundedness of the partial sums
`∑_{k < n} (a_k - χ / (k + 1))`. Without that hypothesis, `logPerturbSeq` satisfies `a_n > 0`
and `(n + 1) a_n → 1` while `not_seqAsymp_logPerturbSeq` and `not_seqAsymp_range_logPerturbSeq`
disprove the claimed asymptotic equivalence.
-/

open Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2305_04624

public section

/-! ### Section 1: Asymptotic Equivalence `SeqAsymp` -/

/-- Two real sequences `u` and `v` are asymptotically equivalent (`u ≃ v`) when both ratio
sequences `u n / v n` and `v n / u n` belong to `ℓ_∞`. -/
def SeqAsymp (u v : ℕ → ℝ) : Prop :=
  SequenceSpace.MemLInftySeq (fun n ↦ u n / v n) ∧
    SequenceSpace.MemLInftySeq (fun n ↦ v n / u n)

/-- Definitional unfolding of `SeqAsymp`. -/
theorem seqAsymp_def (u v : ℕ → ℝ) :
    SeqAsymp u v ↔
      SequenceSpace.MemLInftySeq (fun n ↦ u n / v n) ∧
        SequenceSpace.MemLInftySeq (fun n ↦ v n / u n) :=
  Iff.rfl

/-- On strictly positive sequences, `SeqAsymp u v` is equivalent to two-sided positive constant
bounds `c₁ * v n ≤ u n ≤ c₂ * v n`. -/
theorem seqAsymp_iff_pos_bounds {u v : ℕ → ℝ} (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n) :
    SeqAsymp u v ↔
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n, c₁ * v n ≤ u n ∧ u n ≤ c₂ * v n := by
  rw [seqAsymp_def, SequenceSpace.memLInftySeq_def, SequenceSpace.memLInftySeq_def]
  constructor
  · rintro ⟨⟨M₂, hM₂⟩, ⟨M₁, hM₁⟩⟩
    have hM₂_pos : 0 < M₂ :=
      lt_of_lt_of_le (norm_pos_iff.mpr (div_pos (hu 0) (hv 0)).ne') (hM₂ ⟨0, rfl⟩)
    have hM₁_pos : 0 < M₁ :=
      lt_of_lt_of_le (norm_pos_iff.mpr (div_pos (hv 0) (hu 0)).ne') (hM₁ ⟨0, rfl⟩)
    refine ⟨M₁⁻¹, M₂, inv_pos.mpr hM₁_pos, hM₂_pos, fun n ↦ ⟨?_, ?_⟩⟩
    · exact (inv_mul_le_iff₀ hM₁_pos).mpr ((div_le_iff₀ (hu n)).mp <| by
        simpa only [Real.norm_eq_abs, abs_of_pos (div_pos (hv n) (hu n))] using hM₁ ⟨n, rfl⟩)
    · exact (div_le_iff₀ (hv n)).mp <| by
        simpa only [Real.norm_eq_abs, abs_of_pos (div_pos (hu n) (hv n))] using hM₂ ⟨n, rfl⟩
  · rintro ⟨c₁, c₂, hc₁, hc₂, h⟩
    refine ⟨⟨c₂, ?_⟩, ⟨c₁⁻¹, ?_⟩⟩ <;> rintro _ ⟨n, rfl⟩ <;> dsimp only <;> rw [Real.norm_eq_abs]
    · rw [abs_of_pos (div_pos (hu n) (hv n)), div_le_iff₀ (hv n)]; exact (h n).2
    · rw [abs_of_pos (div_pos (hv n) (hu n)), div_le_iff₀ (hu n)]
      exact (le_inv_mul_iff₀ hc₁).mpr (h n).1

/-- Reflexivity of asymptotic equivalence `SeqAsymp`. -/
theorem seqAsymp_refl (u : ℕ → ℝ) : SeqAsymp u u := by
  rw [seqAsymp_def, SequenceSpace.memLInftySeq_def]
  refine ⟨⟨1, ?_⟩, ⟨1, ?_⟩⟩ <;> rintro _ ⟨n, rfl⟩ <;> dsimp only <;> rw [Real.norm_eq_abs] <;>
    by_cases hn : u n = 0 <;> simp [hn]

/-- Symmetry of asymptotic equivalence `SeqAsymp`. -/
theorem seqAsymp_symm {u v : ℕ → ℝ} (h : SeqAsymp u v) : SeqAsymp v u :=
  ⟨h.2, h.1⟩

private theorem memLInftySeq_mul {x y : ℕ → ℝ} (hx : SequenceSpace.MemLInftySeq x)
    (hy : SequenceSpace.MemLInftySeq y) : SequenceSpace.MemLInftySeq (fun n ↦ x n * y n) := by
  rw [SequenceSpace.memLInftySeq_def] at hx hy ⊢
  rcases hx with ⟨M₁, hM₁⟩; rcases hy with ⟨M₂, hM₂⟩
  have hM₁_nn : 0 ≤ M₁ := le_trans (norm_nonneg (x 0)) (hM₁ ⟨0, rfl⟩)
  refine ⟨M₁ * M₂, ?_⟩; rintro _ ⟨n, rfl⟩
  exact (norm_mul (x n) (y n)).le.trans
    (mul_le_mul (hM₁ ⟨n, rfl⟩) (hM₂ ⟨n, rfl⟩) (norm_nonneg (y n)) hM₁_nn)

/-- Transitivity of `SeqAsymp` through a nowhere-vanishing intermediate sequence. -/
theorem seqAsymp_trans {u v w : ℕ → ℝ} (hv : ∀ n, v n ≠ 0) (huv : SeqAsymp u v)
    (hvw : SeqAsymp v w) : SeqAsymp u w := by
  rw [seqAsymp_def] at huv hvw ⊢
  refine ⟨?_, ?_⟩
  · rw [show (fun n ↦ u n / w n) = fun n ↦ (u n / v n) * (v n / w n) from
      funext fun n ↦ (div_mul_div_cancel₀ (hv n)).symm]
    exact memLInftySeq_mul huv.1 hvw.1
  · rw [show (fun n ↦ w n / u n) = fun n ↦ (w n / v n) * (v n / u n) from
      funext fun n ↦ (div_mul_div_cancel₀ (hv n)).symm]
    exact memLInftySeq_mul hvw.2 huv.2

/-- Scaling `u` by a positive constant preserves `SeqAsymp u v`. -/
theorem seqAsymp_const_mul_pos {u v : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (h : SeqAsymp u v) :
    SeqAsymp (fun n ↦ c * u n) v := by
  simp only [seqAsymp_def, SequenceSpace.memLInftySeq_def] at h ⊢
  rcases h with ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩
  refine ⟨⟨c * M₁, ?_⟩, ⟨c⁻¹ * M₂, ?_⟩⟩ <;> rintro _ ⟨n, rfl⟩ <;> dsimp only
  · rw [mul_div_assoc, norm_mul, Real.norm_eq_abs, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (hM₁ ⟨n, rfl⟩) hc.le
  · rw [div_mul_eq_div_div_swap, div_eq_inv_mul, norm_mul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hc)]
    exact mul_le_mul_of_nonneg_left (hM₂ ⟨n, rfl⟩) (inv_nonneg.mpr hc.le)

/-! ### Section 2: Disk-Inversion Geometry -/

private lemma norm_sq_sub_half_eq (lam : ℂ) (χ : ℝ) :
    ‖lam - (χ / 2 : ℂ)‖ ^ 2 = ‖lam‖ ^ 2 - χ * lam.re + (χ / 2) ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  have hre : (lam - (χ / 2 : ℂ)).re = lam.re - χ / 2 := by simp
  have him : (lam - (χ / 2 : ℂ)).im = lam.im := by simp
  rw [hre, him]; ring

/-- For nonzero `lam : ℂ` and `χ > 0`, `lam` lies inside the open disk `‖lam - χ / 2‖ < χ / 2`
if and only if `χ⁻¹ < (lam⁻¹).re`. -/
theorem norm_sub_half_lt_iff_re_inv_gt {lam : ℂ} {χ : ℝ} (hlam : lam ≠ 0) (hχ : 0 < χ) :
    ‖lam - (χ / 2 : ℂ)‖ < χ / 2 ↔ χ⁻¹ < (lam⁻¹).re := by
  have hnorm_pos : 0 < ‖lam‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hlam)
  rw [← sq_lt_sq₀ (norm_nonneg _) (half_pos hχ).le, norm_sq_sub_half_eq, Complex.inv_re,
    Complex.normSq_eq_norm_sq, inv_eq_one_div, div_lt_div_iff₀ hχ hnorm_pos]
  constructor <;> intro h <;> linarith

/-- For nonzero `lam : ℂ` and `χ > 0`, `lam` lies on the circle `‖lam - χ / 2‖ = χ / 2` if and
only if `(lam⁻¹).re = χ⁻¹`. -/
theorem norm_sub_half_eq_iff_re_inv_eq {lam : ℂ} {χ : ℝ} (hlam : lam ≠ 0) (hχ : 0 < χ) :
    ‖lam - (χ / 2 : ℂ)‖ = χ / 2 ↔ (lam⁻¹).re = χ⁻¹ := by
  have hnorm_pos : 0 < ‖lam‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hlam)
  rw [← sq_eq_sq₀ (norm_nonneg _) (half_pos hχ).le, norm_sq_sub_half_eq, Complex.inv_re,
    Complex.normSq_eq_norm_sq, inv_eq_one_div, div_eq_div_iff hnorm_pos.ne' hχ.ne']
  constructor <;> intro h <;> linarith

/-- For nonzero `lam : ℂ` and `χ > 0`, `lam` lies strictly outside the closed disk
`‖lam - χ / 2‖ ≤ χ / 2` if and only if `(lam⁻¹).re < χ⁻¹`. -/
theorem norm_sub_half_gt_iff_re_inv_lt {lam : ℂ} {χ : ℝ} (hlam : lam ≠ 0) (hχ : 0 < χ) :
    χ / 2 < ‖lam - (χ / 2 : ℂ)‖ ↔ (lam⁻¹).re < χ⁻¹ := by
  rw [← not_le, ← not_le, not_iff_not, le_iff_lt_or_eq, le_iff_lt_or_eq,
    norm_sub_half_lt_iff_re_inv_gt hlam hχ, norm_sub_half_eq_iff_re_inv_eq hlam hχ, eq_comm]

/-! ### Section 3: Standing Asymptotics, Telescoping Helpers, and Repaired Lemmas -/

/-- If `a n > 0` and `(n + 1) * a n → χ ≠ 0`, then `χ > 0`. -/
theorem chi_pos_of_tendsto {a : ℕ → ℝ} {χ : ℝ} (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ)) (hχ : χ ≠ 0) :
    0 < χ :=
  lt_of_le_of_ne (ge_of_tendsto ha_lim <| Eventually.of_forall fun n ↦
    mul_nonneg (by positivity) (ha_pos n).le) hχ.symm

/-- If `(n + 1) * a n → χ`, then `a n → 0`. -/
theorem tendsto_zero_of_mul_tendsto {a : ℕ → ℝ} {χ : ℝ}
    (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ)) :
    Tendsto a atTop (𝓝 0) := by
  have hinv := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hmul : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) * a n) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 (χ * 0)) :=
    ha_lim.mul hinv
  rw [mul_zero] at hmul
  exact hmul.congr fun n ↦ by field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]

private lemma log_one_add_le {u : ℝ} (hu : -1 < u) : Real.log (1 + u) ≤ u := by
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]

private lemma log_one_add_ge {u : ℝ} (hu : -1 / 2 ≤ u) : u - 2 * u ^ 2 ≤ Real.log (1 + u) := by
  have h1u : 0 < 1 + u := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at h
  have h1 : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [h1u.ne']; ring
  have h2 : u / (1 + u) - (u - 2 * u ^ 2) = u ^ 2 * (1 + 2 * u) / (1 + u) := by
    field_simp [h1u.ne']; ring
  have h3 : 0 ≤ u ^ 2 * (1 + 2 * u) / (1 + u) :=
    div_nonneg (mul_nonneg (sq_nonneg u) (by linarith)) h1u.le
  linarith

private lemma inv_add_one_ge_log_sub (k : ℕ) :
    Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) ≤ ((k : ℝ) + 1)⁻¹ := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [← Real.log_div (by positivity) hk1.ne',
    show ((k : ℝ) + 2) / ((k : ℝ) + 1) = 1 + ((k : ℝ) + 1)⁻¹ by field_simp [hk1.ne']; ring]
  exact log_one_add_le (by linarith [inv_pos.mpr hk1])

private lemma inv_add_one_le_log_sub {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + 1)⁻¹ ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hk0 hk1)
  rw [Real.log_div hk0.ne' hk1.ne'] at hlog
  have hid : (k : ℝ) / ((k : ℝ) + 1) - 1 = -((k : ℝ) + 1)⁻¹ := by field_simp [hk1.ne']; ring
  linarith

private lemma sum_Ico_sub_nat {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (f (j + 1) - f j) = f b - f a := by
  rw [Finset.sum_Ico_eq_sum_range]
  simpa [Nat.add_sub_of_le hab, add_assoc] using
    Finset.sum_range_sub (fun i ↦ f (a + i)) (b - a)

private lemma sum_Ico_inv_add_one_lower {k n : ℕ} (hkn : k ≤ n) :
    Real.log (((n : ℝ) + 1) / ((k : ℝ) + 1)) ≤ ∑ j ∈ Finset.Ico k (n + 1), ((j : ℝ) + 1)⁻¹ := by
  have htele : ∑ j ∈ Finset.Ico k (n + 1), (Real.log ((j : ℝ) + 2) - Real.log ((j : ℝ) + 1)) =
      Real.log ((n : ℝ) + 2) - Real.log ((k : ℝ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      sum_Ico_sub_nat (f := fun m ↦ Real.log ((m : ℝ) + 1)) (by omega : k ≤ n + 1)
  have hsum := Finset.sum_le_sum (s := Finset.Ico k (n + 1)) fun j _ ↦ inv_add_one_ge_log_sub j
  have hmono : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_div (by positivity) (by positivity)]; linarith

private lemma sum_Ico_inv_add_one_upper {k n : ℕ} (hkn : k ≤ n) :
    ∑ j ∈ Finset.Ico k (n + 1), ((j : ℝ) + 1)⁻¹ ≤
      Real.log (((n : ℝ) + 1) / ((k : ℝ) + 1)) + 1 := by
  have htail : ∀ a, 1 ≤ a → a ≤ n + 1 →
      ∑ j ∈ Finset.Ico a (n + 1), ((j : ℝ) + 1)⁻¹ ≤ Real.log ((n : ℝ) + 1) - Real.log (a : ℝ) :=
    fun a ha han ↦ by
      have htele : ∑ j ∈ Finset.Ico a (n + 1), (Real.log ((j : ℝ) + 1) - Real.log (j : ℝ)) =
          Real.log ((n : ℝ) + 1) - Real.log (a : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          sum_Ico_sub_nat (f := fun m ↦ Real.log (m : ℝ)) han
      rw [← htele]; exact Finset.sum_le_sum fun j hj ↦
        inv_add_one_le_log_sub (le_trans ha (Finset.mem_Ico.mp hj).1)
  rw [Real.log_div (by positivity) (by positivity)]
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hsplit : Finset.Ico 0 (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have ht := htail 1 le_rfl (by omega)
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, Real.log_one, sub_zero, inv_one] at ht ⊢
    linarith
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hgap : Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ≤ 1 := by
      rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      have h2 : ((k : ℝ) + 1) / (k : ℝ) - 1 = (k : ℝ)⁻¹ := by field_simp [hk_pos.ne']; ring
      linarith [inv_le_one_of_one_le₀ hk_ge1]
    linarith [htail k hk1 (by omega)]

private lemma norm_sq_one_sub_div (r : ℝ) (lam : ℂ) :
    ‖1 - (r : ℂ) / lam‖ ^ 2 = 1 + (-2 * (lam⁻¹).re * r + ‖lam‖⁻¹ ^ 2 * r ^ 2) := by
  rw [show (1 : ℂ) - (r : ℂ) / lam = 1 - (r : ℂ) * lam⁻¹ from by rw [div_eq_mul_inv],
    Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, norm_inv]
  have hre : ((1 : ℂ) * starRingEnd ℂ ((r : ℂ) * lam⁻¹)).re = r * (lam⁻¹).re := by simp
  rw [hre]; ring

private lemma summable_sq_of_mul_tendsto {a : ℕ → ℝ} {χ : ℝ}
    (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ)) :
    Summable (fun k ↦ (a k) ^ 2) := by
  have hmem := SequenceSpace.MemConvergentSeq.memLInftySeq
    ((SequenceSpace.memConvergentSeq_def _).mpr ⟨χ, ha_lim⟩)
  rw [SequenceSpace.memLInftySeq_def] at hmem
  rcases hmem with ⟨B, hB⟩
  have hsum_inv2 : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  refine Summable.of_nonneg_of_le (fun k ↦ sq_nonneg (a k)) (fun k ↦ ?_)
    (hsum_inv2.mul_left (B ^ 2))
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hp := abs_le.mp (by simpa only [Real.norm_eq_abs] using hB ⟨k, rfl⟩)
  calc (a k) ^ 2 = (((k : ℝ) + 1) * a k) ^ 2 / ((k : ℝ) + 1) ^ 2 := by field_simp [hk.ne']
    _ ≤ B ^ 2 / ((k : ℝ) + 1) ^ 2 :=
        div_le_div_of_nonneg_right (sq_le_sq' hp.1 hp.2) (by positivity)
    _ = B ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) := by ring

private lemma factor_norm_pos {r : ℝ} {lam : ℂ} (hlam : lam ≠ 0) (hne : (r : ℂ) ≠ lam) :
    0 < ‖1 - (r : ℂ) / lam‖ := by
  refine norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hne ?_)
  simpa [div_mul_cancel₀ _ hlam] using (congrArg (· * lam) heq).symm

private lemma summable_log_quad_err {a : ℕ → ℝ} {χ : ℝ} (lam : ℂ)
    (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ)) :
    Summable (fun k ↦ (-2 * (lam⁻¹).re * a k + ‖lam‖⁻¹ ^ 2 * (a k) ^ 2) ^ 2 +
      (1 / 2 : ℝ) * ‖lam‖⁻¹ ^ 2 * (a k) ^ 2) := by
  have ha2 := summable_sq_of_mul_tendsto ha_lim
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_zero_of_mul_tendsto ha_lim).eventually (Metric.ball_mem_nhds 0 one_pos))
  have hu2 : Summable (fun k ↦ (-2 * (lam⁻¹).re * a k + ‖lam‖⁻¹ ^ 2 * (a k) ^ 2) ^ 2) := by
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      ((summable_nat_add_iff N).mpr (ha2.mul_left (2 * ((2 * (lam⁻¹).re) ^ 2 + ‖lam‖⁻¹ ^ 4))))
    have ha_le1 : |a (k + N)| ≤ 1 := by
      simpa [Real.dist_eq, sub_zero] using (hN (k + N) (Nat.le_add_left N k)).le
    have ha4 : (a (k + N)) ^ 4 ≤ (a (k + N)) ^ 2 := by
      have hp := abs_le.mp ha_le1; have ha2_le1 : (a (k + N)) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (a (k + N))]
    calc (-2 * (lam⁻¹).re * a (k + N) + ‖lam‖⁻¹ ^ 2 * (a (k + N)) ^ 2) ^ 2
        ≤ 2 * ((-2 * (lam⁻¹).re * a (k + N)) ^ 2 + (‖lam‖⁻¹ ^ 2 * (a (k + N)) ^ 2) ^ 2) := by
          nlinarith [sq_nonneg ((-2 * (lam⁻¹).re * a (k + N)) - ‖lam‖⁻¹ ^ 2 * (a (k + N)) ^ 2)]
      _ = 2 * ((2 * (lam⁻¹).re) ^ 2 * (a (k + N)) ^ 2 + ‖lam‖⁻¹ ^ 4 * (a (k + N)) ^ 4) := by ring
      _ ≤ 2 * ((2 * (lam⁻¹).re) ^ 2 * (a (k + N)) ^ 2 + ‖lam‖⁻¹ ^ 4 * (a (k + N)) ^ 2) := by
          gcongr
      _ = 2 * ((2 * (lam⁻¹).re) ^ 2 + ‖lam‖⁻¹ ^ 4) * (a (k + N)) ^ 2 := by ring
  exact hu2.add (ha2.mul_left _)

private lemma log_factor_bounds {r : ℝ} {lam : ℂ}
    (hu : -1 / 2 ≤ -2 * (lam⁻¹).re * r + ‖lam‖⁻¹ ^ 2 * r ^ 2) :
    -(lam⁻¹).re * r - (-2 * (lam⁻¹).re * r + ‖lam‖⁻¹ ^ 2 * r ^ 2) ^ 2 ≤
      Real.log ‖1 - (r : ℂ) / lam‖ ∧
    Real.log ‖1 - (r : ℂ) / lam‖ ≤ -(lam⁻¹).re * r + (1 / 2 : ℝ) * ‖lam‖⁻¹ ^ 2 * r ^ 2 := by
  set u := -2 * (lam⁻¹).re * r + ‖lam‖⁻¹ ^ 2 * r ^ 2
  have hsq : ‖1 - (r : ℂ) / lam‖ ^ 2 = 1 + u := norm_sq_one_sub_div r lam
  have hlog : Real.log ‖1 - (r : ℂ) / lam‖ = (1 / 2 : ℝ) * Real.log (1 + u) := by
    rw [← hsq, Real.log_pow]; push_cast; ring
  rw [hlog]
  have hlow := log_one_add_ge hu
  have hhigh := log_one_add_le (by linarith : -1 < u)
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖lam‖⁻¹ ^ 2 * r ^ 2 := by positivity
  constructor <;> linarith

private lemma eventually_log_factor_err_le {a : ℕ → ℝ} {χ : ℝ} (lam : ℂ)
    (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ)) :
    ∃ J₀ : ℕ, ∀ k ≥ J₀,
      |Real.log ‖1 - (a k : ℂ) / lam‖ + (lam⁻¹).re * a k| ≤
        (-2 * (lam⁻¹).re * a k + ‖lam‖⁻¹ ^ 2 * (a k) ^ 2) ^ 2 +
          (1 / 2 : ℝ) * ‖lam‖⁻¹ ^ 2 * (a k) ^ 2 := by
  let α : ℝ := (lam⁻¹).re
  let u : ℕ → ℝ := fun k ↦ -2 * α * a k + ‖lam‖⁻¹ ^ 2 * (a k) ^ 2
  have ha0 : Tendsto a atTop (𝓝 0) := tendsto_zero_of_mul_tendsto ha_lim
  have h1 : Tendsto (fun k ↦ -2 * α * a k) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha0.const_mul (-2 * α)
  have h2 : Tendsto (fun k ↦ ‖lam‖⁻¹ ^ 2 * (a k) ^ 2) atTop (𝓝 0) := by
    have hp : Tendsto (fun k ↦ (a k) ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow (by norm_num : 2 ≠ 0)] using ha0.pow 2
    simpa only [mul_zero] using hp.const_mul (‖lam‖⁻¹ ^ 2)
  have hu0 : Tendsto u atTop (𝓝 0) := by simpa only [add_zero] using h1.add h2
  obtain ⟨J₀, hJ₀⟩ :=
    eventually_atTop.mp (hu0.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨J₀, fun k hk ↦ ?_⟩
  have hu_small : |u k| < 1 / 2 := by simpa [Real.dist_eq, sub_zero] using hJ₀ k hk
  have hfb := log_factor_bounds (r := a k) (lam := lam) (by linarith [(abs_lt.mp hu_small).1])
  exact abs_le.mpr
    ⟨by linarith [hfb.1, show 0 ≤ (1 / 2 : ℝ) * ‖lam‖⁻¹ ^ 2 * (a k) ^ 2 by positivity],
     by linarith [hfb.2, sq_nonneg (-2 * (lam⁻¹).re * a k + ‖lam‖⁻¹ ^ 2 * (a k) ^ 2)]⟩

private lemma sum_Ico_ge_neg_prefix_sub_tsum {h g : ℕ → ℝ} {m k n J : ℕ}
    (hmk : m ≤ k) (hg_sum : Summable g) (hg_nonneg : ∀ j, 0 ≤ g j)
    (hlo : ∀ j ≥ J, -g j ≤ h j) :
    -((∑ j ∈ Finset.Ico m J, |h j|) + ∑' j, g j) ≤ ∑ j ∈ Finset.Ico k (n + 1), h j := by
  have hsplit : Finset.Ico k (n + 1) =
      Finset.Ico k (min J (n + 1)) ∪ Finset.Ico (max k J) (n + 1) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico k (min J (n + 1))) (Finset.Ico (max k J) (n + 1)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Ico] at hj1 hj2; omega
  have h1 : -(∑ j ∈ Finset.Ico m J, |h j|) ≤ ∑ j ∈ Finset.Ico k (min J (n + 1)), h j :=
    (abs_le.mp ((Finset.abs_sum_le_sum_abs _ _).trans <|
      Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
        simp only [Finset.mem_Ico] at hj ⊢; omega) (fun _ _ _ ↦ abs_nonneg _))).1
  have h2 : -(∑' j, g j) ≤ ∑ j ∈ Finset.Ico (max k J) (n + 1), h j :=
    le_trans (by rw [Finset.sum_neg_distrib, neg_le_neg_iff]
                 exact hg_sum.sum_le_tsum _ fun j _ ↦ hg_nonneg j)
      (Finset.sum_le_sum (s := Finset.Ico (max k J) (n + 1)) fun j hj ↦
        hlo j (le_trans (le_max_right k J) (Finset.mem_Ico.mp hj).1))
  rw [hsplit, Finset.sum_union hdisj]; linarith

private lemma abs_sum_Ico_le_prefix_add_tsum {h g : ℕ → ℝ} {m k n J : ℕ}
    (hmk : m ≤ k) (hg_sum : Summable g) (hg_nonneg : ∀ j, 0 ≤ g j)
    (hle : ∀ j ≥ J, |h j| ≤ g j) :
    |∑ j ∈ Finset.Ico k (n + 1), h j| ≤ (∑ j ∈ Finset.Ico m J, |h j|) + ∑' j, g j := by
  refine abs_le.mpr
    ⟨sum_Ico_ge_neg_prefix_sub_tsum hmk hg_sum hg_nonneg fun j hj ↦ (abs_le.mp (hle j hj)).1, ?_⟩
  have hneg := sum_Ico_ge_neg_prefix_sub_tsum (h := fun j ↦ -h j) (g := g) (n := n)
    hmk hg_sum hg_nonneg fun j hj ↦ by have := (abs_le.mp (hle j hj)).2; linarith
  simp only [abs_neg, Finset.sum_neg_distrib] at hneg; linarith

private lemma prod_Ico_eq_exp_sum_log {f : ℕ → ℝ} {k n : ℕ}
    (hf : ∀ j ∈ Finset.Ico k (n + 1), 0 < f j) :
    ∏ j ∈ Finset.Ico k (n + 1), f j = Real.exp (∑ j ∈ Finset.Ico k (n + 1), Real.log (f j)) := by
  rw [Real.exp_sum]; exact Finset.prod_congr rfl fun j hj ↦ (Real.exp_log (hf j hj)).symm

/-- Repaired Lemma `lemmaeq1`: under bounded partial sums of `a k - χ / (k + 1)`, the tail
product `∏_{k=m}^n ‖1 - a_k / λ‖` is asymptotically equivalent to `(n + 1)^(-Re(1/λ) χ)`. -/
theorem lemmaeq1_repaired {a : ℕ → ℝ} {χ : ℝ} {lam : ℂ} {m : ℕ}
    (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ))
    (hpsum : SequenceSpace.MemLInftySeq
      (fun n ↦ ∑ k ∈ Finset.range n, (a k - χ / ((k : ℝ) + 1))))
    (hlam : lam ≠ 0)
    (havoid : ∀ k ≥ m, (a k : ℂ) ≠ lam) :
    SeqAsymp (fun n ↦ ∏ k ∈ Finset.Ico m (n + 1), ‖1 - (a k : ℂ) / lam‖)
      (fun n ↦ ((n : ℝ) + 1) ^ (-((lam⁻¹).re * χ))) := by
  let f : ℕ → ℝ := fun k ↦ ‖1 - (a k : ℂ) / lam‖
  have hf_pos : ∀ k ≥ m, 0 < f k := fun k hk ↦ factor_norm_pos hlam (havoid k hk)
  have hprod_pos : ∀ n : ℕ, 0 < ∏ k ∈ Finset.Ico m (n + 1), f k := fun n ↦
    Finset.prod_pos fun k hk ↦ hf_pos k (Finset.mem_Ico.mp hk).1
  have hrpow_pos : ∀ n : ℕ, 0 < ((n : ℝ) + 1) ^ (-((lam⁻¹).re * χ)) := fun n ↦
    Real.rpow_pos_of_pos (by positivity) _
  rw [seqAsymp_iff_pos_bounds hprod_pos hrpow_pos]
  let α : ℝ := (lam⁻¹).re
  let g : ℕ → ℝ := fun k ↦
    (-2 * α * a k + ‖lam‖⁻¹ ^ 2 * (a k) ^ 2) ^ 2 + (1 / 2 : ℝ) * ‖lam‖⁻¹ ^ 2 * (a k) ^ 2
  obtain ⟨J₀, hJ₀⟩ := eventually_log_factor_err_le lam ha_lim
  let J : ℕ := max m J₀
  have hg_sum : Summable g := summable_log_quad_err lam ha_lim
  let err : ℕ → ℝ := fun k ↦ Real.log (f k) + α * a k
  have herr_sum_bdd : ∀ n : ℕ, |∑ k ∈ Finset.Ico m (n + 1), err k| ≤
      (∑ k ∈ Finset.Ico m J, |err k|) + ∑' k, g k := fun n ↦
    abs_sum_Ico_le_prefix_add_tsum le_rfl hg_sum (fun _ ↦ by positivity) fun k hk ↦
      hJ₀ k (le_trans (le_max_right m J₀) hk)
  rw [SequenceSpace.memLInftySeq_def] at hpsum
  rcases hpsum with ⟨M_p, hM_p⟩
  have hM_p' : ∀ n : ℕ, |∑ k ∈ Finset.range n, (a k - χ / ((k : ℝ) + 1))| ≤ M_p := fun n ↦ by
    simpa only [Real.norm_eq_abs] using hM_p ⟨n, rfl⟩
  let C_err : ℝ := (∑ k ∈ Finset.Ico m J, |err k|) + ∑' k, g k
  let C_hm : ℝ := ∑ k ∈ Finset.range m, ((k : ℝ) + 1)⁻¹
  let C : ℝ := C_err + |α| * (|χ| * (1 + C_hm) + 2 * M_p)
  have hlog_bdd : ∀ n ≥ m,
      |∑ k ∈ Finset.Ico m (n + 1), Real.log (f k) - (-(α * χ) * Real.log ((n : ℝ) + 1))| ≤ C := by
    intro n hn
    have hIco_split : ∀ φ : ℕ → ℝ,
        ∑ k ∈ Finset.Ico m (n + 1), φ k =
          (∑ k ∈ Finset.range (n + 1), φ k) - ∑ k ∈ Finset.range m, φ k := fun φ ↦ by
      have hset : Finset.range (n + 1) = Finset.range m ∪ Finset.Ico m (n + 1) := by
        ext k; simp only [Finset.mem_range, Finset.mem_Ico, Finset.mem_union]; omega
      have hdis : Disjoint (Finset.range m) (Finset.Ico m (n + 1)) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
      rw [hset, Finset.sum_union hdis]; ring
    have h_harm : |∑ k ∈ Finset.Ico m (n + 1), ((k : ℝ) + 1)⁻¹ - Real.log ((n : ℝ) + 1)| ≤
        1 + C_hm := by
      have hlo := sum_Ico_inv_add_one_lower (Nat.zero_le n)
      have hhi := sum_Ico_inv_add_one_upper (Nat.zero_le n)
      simp only [Nat.cast_zero, zero_add, div_one, Nat.Ico_zero_eq_range] at hlo hhi
      have hC_hm_nn : 0 ≤ C_hm := Finset.sum_nonneg fun k _ ↦ by positivity
      rw [hIco_split]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hp_bdd : |∑ k ∈ Finset.Ico m (n + 1), (a k - χ / ((k : ℝ) + 1))| ≤ 2 * M_p := by
      rw [hIco_split, sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [hM_p' (n + 1), hM_p' m])
    have ha_diff : |∑ k ∈ Finset.Ico m (n + 1), a k - χ * Real.log ((n : ℝ) + 1)| ≤
        |χ| * (1 + C_hm) + 2 * M_p := by
      have hs : ∑ k ∈ Finset.Ico m (n + 1), a k =
          χ * ∑ k ∈ Finset.Ico m (n + 1), ((k : ℝ) + 1)⁻¹ +
            ∑ k ∈ Finset.Ico m (n + 1), (a k - χ / ((k : ℝ) + 1)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [show ∑ k ∈ Finset.Ico m (n + 1), a k - χ * Real.log ((n : ℝ) + 1) =
        χ * (∑ k ∈ Finset.Ico m (n + 1), ((k : ℝ) + 1)⁻¹ - Real.log ((n : ℝ) + 1)) +
          ∑ k ∈ Finset.Ico m (n + 1), (a k - χ / ((k : ℝ) + 1)) by rw [hs]; ring]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h_harm (abs_nonneg χ)) hp_bdd
    have hmain :
        ∑ k ∈ Finset.Ico m (n + 1), Real.log (f k) - (-(α * χ) * Real.log ((n : ℝ) + 1)) =
          (∑ k ∈ Finset.Ico m (n + 1), err k) -
            α * (∑ k ∈ Finset.Ico m (n + 1), a k - χ * Real.log ((n : ℝ) + 1)) := by
      have herr_sum : ∑ k ∈ Finset.Ico m (n + 1), err k =
          (∑ k ∈ Finset.Ico m (n + 1), Real.log (f k)) + α * ∑ k ∈ Finset.Ico m (n + 1), a k := by
        simp only [err, Finset.sum_add_distrib, Finset.mul_sum]
      linarith
    rw [hmain, sub_eq_add_neg]
    refine ((abs_add_le _ _).trans_eq (by rw [abs_neg])).trans ?_; rw [abs_mul]
    exact add_le_add (herr_sum_bdd n) (mul_le_mul_of_nonneg_left ha_diff (abs_nonneg α))
  have htail : ∀ n ≥ m,
      Real.exp (-C) * ((n : ℝ) + 1) ^ (-(α * χ)) ≤ ∏ k ∈ Finset.Ico m (n + 1), f k ∧
      ∏ k ∈ Finset.Ico m (n + 1), f k ≤ Real.exp C * ((n : ℝ) + 1) ^ (-(α * χ)) := fun n hn ↦ by
    have hprod_exp := prod_Ico_eq_exp_sum_log (k := m) (n := n) fun k hk ↦
      hf_pos k (Finset.mem_Ico.mp hk).1
    have hrpow_exp :
        ((n : ℝ) + 1) ^ (-(α * χ)) = Real.exp (-(α * χ) * Real.log ((n : ℝ) + 1)) := by
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), mul_comm]
    have hab := abs_le.mp (hlog_bdd n hn)
    rw [hprod_exp, hrpow_exp, ← Real.exp_add, ← Real.exp_add]
    exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩
  let r : ℕ → ℝ := fun n ↦ (∏ k ∈ Finset.Ico m (n + 1), f k) / ((n : ℝ) + 1) ^ (-(α * χ))
  let c₁ : ℝ := min (Real.exp (-C)) ((Finset.range (m + 1)).inf' (by simp) r)
  let c₂ : ℝ := max (Real.exp C) ((Finset.range (m + 1)).sup' (by simp) r)
  have hc₁_pos : 0 < c₁ := by
    refine lt_min (Real.exp_pos (-C)) ?_
    rw [Finset.lt_inf'_iff]; exact fun k _ ↦ div_pos (hprod_pos k) (hrpow_pos k)
  refine ⟨c₁, c₂, hc₁_pos, lt_of_lt_of_le (Real.exp_pos C) (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hn : m ≤ n
  · obtain ⟨hlo, hhi⟩ := htail n hn
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (hrpow_pos n).le) hlo,
      le_trans hhi (mul_le_mul_of_nonneg_right (le_max_left _ _) (hrpow_pos n).le)⟩
  · have hn_mem : n ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    exact ⟨(le_div_iff₀ (hrpow_pos n)).mp (le_trans (min_le_right _ _) (Finset.inf'_le r hn_mem)),
      (div_le_iff₀ (hrpow_pos n)).mp (le_trans (Finset.le_sup' r hn_mem) (le_max_right _ _))⟩

/-- Repaired Lemma `eq1`: `m = 0` specialization of `lemmaeq1_repaired`. -/
theorem eq1_repaired {a : ℕ → ℝ} {χ : ℝ} {lam : ℂ}
    (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ))
    (hpsum : SequenceSpace.MemLInftySeq
      (fun n ↦ ∑ k ∈ Finset.range n, (a k - χ / ((k : ℝ) + 1))))
    (hlam : lam ≠ 0) (havoid : ∀ k, (a k : ℂ) ≠ lam) :
    SeqAsymp (fun n ↦ ∏ k ∈ Finset.range (n + 1), ‖1 - (a k : ℂ) / lam‖)
      (fun n ↦ ((n : ℝ) + 1) ^ (-((lam⁻¹).re * χ))) := by
  simpa only [Nat.Ico_zero_eq_range] using
    lemmaeq1_repaired (m := 0) ha_lim hpsum hlam (fun k _ ↦ havoid k)

/-- Repaired ratio estimate (`eq11`, `Manuscript.tex:649-652`): two-sided positive constant
bounds for `(∏ j ∈ Finset.Icc k n, ‖1 - (a j : ℂ) / lam‖)⁻¹` in terms of
`((n + 1) / (k + 1)) ^ ((lam⁻¹).re * χ)` for all `k ≤ n`. -/
theorem prod_sub_ratio_asymp {a : ℕ → ℝ} {χ : ℝ} {lam : ℂ}
    (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ))
    (hpsum : SequenceSpace.MemLInftySeq
      (fun n ↦ ∑ k ∈ Finset.range n, (a k - χ / ((k : ℝ) + 1))))
    (hlam : lam ≠ 0) (havoid : ∀ k, (a k : ℂ) ≠ lam) :
    ∃ M₁ M₂ : ℝ, 0 < M₁ ∧ 0 < M₂ ∧ ∀ k n : ℕ, k ≤ n →
      M₁ * (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ ((lam⁻¹).re * χ) ≤
        (∏ j ∈ Finset.Icc k n, ‖1 - (a j : ℂ) / lam‖)⁻¹ ∧
      (∏ j ∈ Finset.Icc k n, ‖1 - (a j : ℂ) / lam‖)⁻¹ ≤
        M₂ * (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ ((lam⁻¹).re * χ) := by
  let f : ℕ → ℝ := fun j ↦ ‖1 - (a j : ℂ) / lam‖
  have hf_pos : ∀ j, 0 < f j := fun j ↦ factor_norm_pos hlam (havoid j)
  let P : ℕ → ℝ := fun n ↦ ∏ j ∈ Finset.range (n + 1), f j
  let Q : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range k, f j
  have hP_pos : ∀ n, 0 < P n := fun n ↦ Finset.prod_pos fun j _ ↦ hf_pos j
  have hQ_pos : ∀ k, 0 < Q k := fun k ↦ Finset.prod_pos fun j _ ↦ hf_pos j
  let p : ℝ := (lam⁻¹).re * χ
  have hrpow_pos : ∀ n : ℕ, 0 < ((n : ℝ) + 1) ^ (-p) := fun n ↦
    Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨D₁, D₂, hD₁, hD₂, hD⟩ := (seqAsymp_iff_pos_bounds hP_pos hrpow_pos).mp
    (eq1_repaired ha_lim hpsum hlam havoid)
  let E₁ : ℝ := min 1 (D₁ * min 1 ((2 : ℝ) ^ p))
  let E₂ : ℝ := max 1 (D₂ * max 1 ((2 : ℝ) ^ p))
  have hE₁_pos : 0 < E₁ :=
    lt_min one_pos (mul_pos hD₁ (lt_min one_pos (Real.rpow_pos_of_pos (by norm_num) _)))
  have hE₂_pos : 0 < E₂ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hQ_bounds : ∀ k : ℕ,
      E₁ * ((k : ℝ) + 1) ^ (-p) ≤ Q k ∧ Q k ≤ E₂ * ((k : ℝ) + 1) ^ (-p) := by
    rintro (_ | k')
    · simp only [Q, Finset.range_zero, Finset.prod_empty, Nat.cast_zero, zero_add, Real.one_rpow,
        mul_one]
      exact ⟨min_le_left _ _, le_max_left _ _⟩
    · have hk1 : (0 : ℝ) < (k' : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k' : ℝ) + 1 + 1 := by positivity
      let q : ℝ := ((k' : ℝ) + 1) / ((k' : ℝ) + 1 + 1)
      have hinv_le : (1 / 2 : ℝ) ≤ q := by rw [div_le_div_iff₀ (by norm_num) hk2]; linarith
      have hinv_le1 : q ≤ 1 := by rw [div_le_one hk2]; linarith
      have hr_pow : min 1 ((2 : ℝ) ^ p) ≤ q ^ (-p) ∧ q ^ (-p) ≤ max 1 ((2 : ℝ) ^ p) := by
        have hhalf : (1 / 2 : ℝ) ^ (-p) = (2 : ℝ) ^ p := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
        by_cases hp : 0 ≤ -p
        · have h1 := Real.rpow_le_rpow (by norm_num) hinv_le hp
          have h2 := Real.rpow_le_rpow (div_nonneg hk1.le hk2.le) hinv_le1 hp
          rw [hhalf] at h1; rw [Real.one_rpow] at h2
          exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_left _ _)⟩
        · have hp_neg : -p ≤ 0 := le_of_not_ge hp
          have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hk1 hk2) hinv_le1 hp_neg
          have h2 := Real.rpow_le_rpow_of_nonpos (by norm_num) hinv_le hp_neg
          rw [Real.one_rpow] at h1; rw [hhalf] at h2
          exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩
      have hrpow_id : ((k' : ℝ) + 1) ^ (-p) = q ^ (-p) * ((k' : ℝ) + 1 + 1) ^ (-p) := by
        rw [Real.div_rpow hk1.le hk2.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hk2 _).ne']
      change _ ≤ P k' ∧ P k' ≤ _
      rw [show ((k' + 1 : ℕ) : ℝ) + 1 = (k' : ℝ) + 1 + 1 from by push_cast; ring]
      have hpow2_nn : 0 ≤ ((k' : ℝ) + 1 + 1) ^ (-p) := (Real.rpow_pos_of_pos hk2 _).le
      refine ⟨?_, ?_⟩
      · calc E₁ * ((k' : ℝ) + 1 + 1) ^ (-p)
            ≤ (D₁ * min 1 ((2 : ℝ) ^ p)) * ((k' : ℝ) + 1 + 1) ^ (-p) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hpow2_nn
          _ ≤ (D₁ * q ^ (-p)) * ((k' : ℝ) + 1 + 1) ^ (-p) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_pow.1 hD₁.le) hpow2_nn
          _ ≤ P k' := by rw [mul_assoc, ← hrpow_id]; exact (hD k').1
      · calc P k' ≤ D₂ * ((k' : ℝ) + 1) ^ (-p) := (hD k').2
          _ = (D₂ * q ^ (-p)) * ((k' : ℝ) + 1 + 1) ^ (-p) := by rw [mul_assoc, ← hrpow_id]
          _ ≤ (D₂ * max 1 ((2 : ℝ) ^ p)) * ((k' : ℝ) + 1 + 1) ^ (-p) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_pow.2 hD₂.le) hpow2_nn
          _ ≤ E₂ * ((k' : ℝ) + 1 + 1) ^ (-p) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hpow2_nn
  refine ⟨E₁ / D₂, E₂ / D₁, div_pos hE₁_pos hD₂, div_pos hE₂_pos hD₁, fun k n hkn ↦ ?_⟩
  have hprod_split : P n = Q k * ∏ j ∈ Finset.Icc k n, f j := by
    have hset : Finset.range (n + 1) = Finset.range k ∪ Finset.Icc k n := by
      ext j; simp only [Finset.mem_range, Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.range k) (Finset.Icc k n) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Icc] at hj1 hj2; omega
    dsimp only [P, Q]; rw [hset, Finset.prod_union hdisj]
  have hinv_eq : (∏ j ∈ Finset.Icc k n, f j)⁻¹ = Q k / P n := by
    have hIcc_pos : 0 < ∏ j ∈ Finset.Icc k n, f j := Finset.prod_pos fun j _ ↦ hf_pos j
    rw [hprod_split, mul_comm (Q k)]; field_simp [(hQ_pos k).ne', hIcc_pos.ne']
  have hratio_id : (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ p =
      ((k : ℝ) + 1) ^ (-p) / ((n : ℝ) + 1) ^ (-p) := by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Real.div_rpow hn.le hk.le, Real.rpow_neg hk.le, Real.rpow_neg hn.le]
    field_simp [(Real.rpow_pos_of_pos hk p).ne', (Real.rpow_pos_of_pos hn p).ne']
  rw [hinv_eq, hratio_id]
  exact ⟨le_trans (le_of_eq (by ring))
      (div_le_div₀ (hQ_pos k).le (hQ_bounds k).1 (hP_pos n) (hD n).2),
    le_trans (div_le_div₀ (mul_nonneg hE₂_pos.le (hrpow_pos k).le) (hQ_bounds k).2
      (mul_pos hD₁ (hrpow_pos n)) (hD n).1) (le_of_eq (by ring))⟩

/-! ### Section 4: Unconditional Product Bounds (No `hpsum` Required) -/

private lemma prod_Ico_inv_le_rpow {a : ℕ → ℝ} {χ : ℝ} {lam : ℂ} {m : ℕ} {δ : ℝ}
    (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ))
    (hlam : lam ≠ 0)
    (havoid : ∀ k ≥ m, (a k : ℂ) ≠ lam)
    (hδ : (lam⁻¹).re * χ < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k n : ℕ, m ≤ k → k ≤ n →
      (∏ j ∈ Finset.Ico k (n + 1), ‖1 - (a j : ℂ) / lam‖)⁻¹ ≤
        C * (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ δ := by
  let α : ℝ := (lam⁻¹).re
  let f : ℕ → ℝ := fun j ↦ ‖1 - (a j : ℂ) / lam‖
  have hf_pos : ∀ j ≥ m, 0 < f j := fun j hj ↦ factor_norm_pos hlam (havoid j hj)
  let g : ℕ → ℝ := fun j ↦
    (-2 * α * a j + ‖lam‖⁻¹ ^ 2 * (a j) ^ 2) ^ 2 + (1 / 2 : ℝ) * ‖lam‖⁻¹ ^ 2 * (a j) ^ 2
  obtain ⟨J₁, hJ₁⟩ := eventually_log_factor_err_le lam ha_lim
  obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp ((ha_lim.const_mul α).eventually (Iic_mem_nhds hδ))
  let J : ℕ := max m (max J₁ J₂)
  have hg_sum : Summable g := summable_log_quad_err lam ha_lim
  let h : ℕ → ℝ := fun j ↦ Real.log (f j) + δ * ((j : ℝ) + 1)⁻¹
  let C₀ : ℝ := (∑ j ∈ Finset.Ico m J, |h j|) + ∑' j, g j
  have hlog_ge : ∀ k n : ℕ, m ≤ k → k ≤ n →
      -δ * Real.log (((n : ℝ) + 1) / ((k : ℝ) + 1)) - (C₀ + |δ|) ≤
        ∑ j ∈ Finset.Ico k (n + 1), Real.log (f j) := by
    intro k n hmk hkn
    have hcomb : -C₀ ≤ ∑ j ∈ Finset.Ico k (n + 1), h j := by
      refine sum_Ico_ge_neg_prefix_sub_tsum hmk hg_sum (fun _ ↦ by positivity) fun j hj ↦ ?_
      have hj1 := hJ₁ j (le_trans (le_trans (le_max_left J₁ J₂) (le_max_right m _)) hj)
      have hj2 := hJ₂ j (le_trans (le_trans (le_max_right J₁ J₂) (le_max_right m _)) hj)
      have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hα_le : α * a j ≤ δ * ((j : ℝ) + 1)⁻¹ := by
        rw [← mul_assoc] at hj2
        calc α * a j = (α * ((j : ℝ) + 1) * a j) * ((j : ℝ) + 1)⁻¹ := by field_simp [hj_pos.ne']
          _ ≤ δ * ((j : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_right hj2 (inv_nonneg.mpr hj_pos.le)
      dsimp only [h, f, g, α] at hj1 ⊢
      linarith [(abs_le.mp hj1).1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hcomb
    have hlo := sum_Ico_inv_add_one_lower hkn
    have hhi := sum_Ico_inv_add_one_upper hkn
    by_cases hδ0 : 0 ≤ δ
    · rw [abs_of_nonneg hδ0] at *; nlinarith
    · rw [abs_of_neg (lt_of_not_ge hδ0)] at *; nlinarith
  refine ⟨Real.exp (C₀ + |δ|), Real.exp_pos _, fun k n hmk hkn ↦ ?_⟩
  have hprod_exp := prod_Ico_eq_exp_sum_log (k := k) (n := n) fun j hj ↦
    hf_pos j (le_trans hmk (Finset.mem_Ico.mp hj).1)
  have hrpow_pos : (0 : ℝ) < (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ δ :=
    Real.rpow_pos_of_pos (by positivity) _
  have hlow : (Real.exp (C₀ + |δ|))⁻¹ * ((((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ δ)⁻¹ ≤
      ∏ j ∈ Finset.Ico k (n + 1), f j := by
    rw [← Real.exp_neg, ← Real.rpow_neg (by positivity), hprod_exp,
      Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hlog_ge k n hmk hkn])
  have hinv := inv_anti₀ (mul_pos (inv_pos.mpr (Real.exp_pos _)) (inv_pos.mpr hrpow_pos)) hlow
  rw [mul_inv, inv_inv, inv_inv] at hinv; exact hinv

/-- Unconditional upper tail bound for `Theorem resolvant` (no `hpsum` needed): when `lam ≠ 0`
avoids `{a_k}`, for every `δ > (lam⁻¹).re * χ` there is `C > 0` such that
`(∏ j ∈ Icc k n, ‖1 - a_j / lam‖)⁻¹ ≤ C * ((n + 1) / (k + 1)) ^ δ` for all `k ≤ n`. -/
theorem prod_inv_le_rpow_of_re_inv_mul_lt {a : ℕ → ℝ} {χ : ℝ} {lam : ℂ} {δ : ℝ}
    (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ))
    (hlam : lam ≠ 0) (havoid : ∀ k, (a k : ℂ) ≠ lam) (hδ : (lam⁻¹).re * χ < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k n : ℕ, k ≤ n →
      (∏ j ∈ Finset.Icc k n, ‖1 - (a j : ℂ) / lam‖)⁻¹ ≤
        C * (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ δ := by
  obtain ⟨C, hC, h⟩ := prod_Ico_inv_le_rpow (m := 0) ha_lim hlam (fun k _ ↦ havoid k) hδ
  refine ⟨C, hC, fun k n hkn ↦ ?_⟩
  rw [show Finset.Icc k n = Finset.Ico k (n + 1) by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
  exact h k n (Nat.zero_le k) hkn

/-- Unconditional lower tail bound for `Remark (i)` (no `hpsum` needed): when `χ < lam`
and `lam` avoids `{a_k : k ≥ m}`, for every `δ > χ / lam` there is `c > 0` such that
`c * (n + 1) ^ (-δ) ≤ ∏ k ∈ Ico m (n + 1), ‖1 - a_k / lam‖` for all `n`. -/
theorem prod_ge_rpow_of_gt_chi {a : ℕ → ℝ} {χ lam : ℝ} {m : ℕ} {δ : ℝ} (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ)) (hχ : χ ≠ 0)
    (hlam : χ < lam) (havoid : ∀ k ≥ m, a k ≠ lam) (hδ : χ / lam < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      c * ((n : ℝ) + 1) ^ (-δ) ≤
        ∏ k ∈ Finset.Ico m (n + 1), ‖1 - (a k : ℂ) / (lam : ℂ)‖ := by
  have hχ_pos : 0 < χ := chi_pos_of_tendsto ha_pos ha_lim hχ
  have hlam_pos : 0 < lam := lt_trans hχ_pos hlam
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
  have havoidC : ∀ k ≥ m, (a k : ℂ) ≠ (lam : ℂ) := fun k hk h ↦
    havoid k hk (Complex.ofReal_injective h)
  have hre : (((lam : ℂ)⁻¹).re) * χ < δ := by
    have hinv : ((lam : ℂ)⁻¹).re = lam⁻¹ := by rw [← Complex.ofReal_inv, Complex.ofReal_re]
    simpa only [hinv, inv_mul_eq_div, mul_comm χ lam⁻¹] using hδ
  obtain ⟨C, hC, hbound⟩ := prod_Ico_inv_le_rpow (m := m) ha_lim hlamC havoidC hre
  have hδ_pos : 0 < δ := lt_trans (div_pos hχ_pos hlam_pos) hδ
  refine ⟨min (C⁻¹ * ((m : ℝ) + 1) ^ δ) 1,
    lt_min (mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos (by positivity) _)) one_pos,
    fun n ↦ ?_⟩
  by_cases hmn : m ≤ n
  · have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hprod_pos : 0 < ∏ k ∈ Finset.Ico m (n + 1), ‖1 - (a k : ℂ) / (lam : ℂ)‖ :=
      Finset.prod_pos fun k hk ↦ factor_norm_pos hlamC (havoidC k (Finset.mem_Ico.mp hk).1)
    have hrpow_pos : 0 < ((n : ℝ) + 1) ^ (-δ) := Real.rpow_pos_of_pos hn_pos _
    have hinv := inv_anti₀ (inv_pos.mpr hprod_pos) (hbound m n le_rfl hmn)
    rw [inv_inv, mul_inv, Real.div_rpow hn_pos.le hm_pos.le, inv_div,
      show (((m : ℝ) + 1) ^ δ / ((n : ℝ) + 1) ^ δ) =
        ((m : ℝ) + 1) ^ δ * ((n : ℝ) + 1) ^ (-δ) by rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv],
      ← mul_assoc] at hinv
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hrpow_pos.le) hinv
  · rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty]
    have hpow_le : ((n : ℝ) + 1) ^ (-δ) ≤ 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀
        (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) hδ_pos.le)
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Real.rpow_pos_of_pos (by positivity) _).le).trans (by linarith)

/-- Unconditional monotonicity for `Remark (ii)` (no `hpsum` needed): for reals
`0 < lam₁ ≤ lam₂`, eventually `‖1 - a_j / lam₁‖ ≤ ‖1 - a_j / lam₂‖`. -/
theorem prod_le_prod_of_le {a : ℕ → ℝ} {χ lam₁ lam₂ : ℝ} (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ))
    (h1 : 0 < lam₁) (h12 : lam₁ ≤ lam₂) :
    ∀ᶠ j in atTop, ‖1 - (a j : ℂ) / (lam₁ : ℂ)‖ ≤ ‖1 - (a j : ℂ) / (lam₂ : ℂ)‖ := by
  filter_upwards [(tendsto_zero_of_mul_tendsto ha_lim).eventually (Iic_mem_nhds h1)] with j hj
  have h_le : 1 - a j / lam₁ ≤ 1 - a j / lam₂ := by
    linarith [div_le_div_of_nonneg_left (ha_pos j).le h1 h12]
  have h_nn₁ : 0 ≤ 1 - a j / lam₁ := sub_nonneg.mpr ((div_le_one h1).mpr hj)
  have hcast : ∀ r : ℝ, ‖1 - (a j : ℂ) / (r : ℂ)‖ = |1 - a j / r| := fun r ↦ by
    rw [show (1 : ℂ) - (a j : ℂ) / (r : ℂ) = ((1 - a j / r : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hcast lam₁, hcast lam₂, abs_of_nonneg h_nn₁, abs_of_nonneg (le_trans h_nn₁ h_le)]
  exact h_le

/-! ### Section 5: Counterexamples to Unguarded `eq1` and `lemmaeq1` -/

/-- Counterexample sequence `a_n = (n + 1)⁻¹ + ((n + 1) log (n + 3))⁻¹` showing that
`a_n > 0` and `(n + 1) a_n → 1` do not imply `eq1` or `lemmaeq1` without bounded partial sums of
`a_k - χ / (k + 1)`. -/
noncomputable def logPerturbSeq (n : ℕ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ + (((n : ℝ) + 1) * Real.log ((n : ℝ) + 3))⁻¹

theorem logPerturbSeq_def :
    logPerturbSeq =
      fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ + (((n : ℝ) + 1) * Real.log ((n : ℝ) + 3))⁻¹ := (rfl)

@[simp]
theorem logPerturbSeq_apply (n : ℕ) :
    logPerturbSeq n = ((n : ℝ) + 1)⁻¹ + (((n : ℝ) + 1) * Real.log ((n : ℝ) + 3))⁻¹ := (rfl)

theorem logPerturbSeq_pos (n : ℕ) : 0 < logPerturbSeq n := by
  have hlog : 0 < Real.log ((n : ℝ) + 3) :=
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [logPerturbSeq_apply]; positivity

theorem tendsto_mul_logPerturbSeq :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * logPerturbSeq n) atTop (𝓝 1) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 3)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hadd : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (Real.log ((n : ℝ) + 3))⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hlog_top)
  rw [add_zero] at hadd
  refine hadd.congr fun n ↦ ?_
  rw [logPerturbSeq_apply]; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]

theorem logPerturbSeq_lt_two (n : ℕ) : logPerturbSeq n < 2 := by
  have h1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hlog_gt1 : 1 < Real.log ((n : ℝ) + 3) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1)
      (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3))
        (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : (((n : ℝ) + 1) * Real.log ((n : ℝ) + 3))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  rw [logPerturbSeq_apply]; linarith

theorem logPerturbSeq_complex_ne_two (n : ℕ) : (logPerturbSeq n : ℂ) ≠ (2 : ℂ) := by
  intro h; have := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.re_ofNat] at this; linarith [logPerturbSeq_lt_two n]

theorem two_ne_logPerturbSeq_complex (n : ℕ) : (2 : ℂ) ≠ (logPerturbSeq n : ℂ) :=
  (logPerturbSeq_complex_ne_two n).symm

private lemma inv_mul_log_ge_log_log_sub (k : ℕ) :
    Real.log (Real.log ((k : ℝ) + 4)) - Real.log (Real.log ((k : ℝ) + 3)) ≤
      (((k : ℝ) + 1) * Real.log ((k : ℝ) + 3))⁻¹ := by
  have hlog3 : 1 < Real.log ((k : ℝ) + 3) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9
      (by norm_num : (2.7182818286 : ℝ) < 3)) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have hlog4 : Real.log ((k : ℝ) + 3) < Real.log ((k : ℝ) + 4) :=
    Real.log_lt_log (by positivity) (by linarith)
  have hlog_step : Real.log ((k : ℝ) + 4) - Real.log ((k : ℝ) + 3) ≤ ((k : ℝ) + 3)⁻¹ := by
    rw [← Real.log_div (by positivity) (by positivity),
      show ((k : ℝ) + 4) / ((k : ℝ) + 3) = 1 + ((k : ℝ) + 3)⁻¹ by
        field_simp [(by positivity : (k : ℝ) + 3 ≠ 0)]; ring]
    exact log_one_add_le (by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 3)])
  rw [← Real.log_div (by linarith) (by linarith),
    show Real.log ((k : ℝ) + 4) / Real.log ((k : ℝ) + 3) =
      1 + (Real.log ((k : ℝ) + 4) - Real.log ((k : ℝ) + 3)) / Real.log ((k : ℝ) + 3) by
      field_simp [(by linarith : Real.log ((k : ℝ) + 3) ≠ 0)]; ring]
  have hd : 0 ≤ (Real.log ((k : ℝ) + 4) - Real.log ((k : ℝ) + 3)) / Real.log ((k : ℝ) + 3) :=
    div_nonneg (sub_nonneg.mpr hlog4.le) (by linarith)
  have h1 := log_one_add_le (by linarith :
    -1 < (Real.log ((k : ℝ) + 4) - Real.log ((k : ℝ) + 3)) / Real.log ((k : ℝ) + 3))
  have h2 : (Real.log ((k : ℝ) + 4) - Real.log ((k : ℝ) + 3)) / Real.log ((k : ℝ) + 3) ≤
      ((k : ℝ) + 3)⁻¹ / Real.log ((k : ℝ) + 3) :=
    div_le_div_of_nonneg_right hlog_step (by linarith)
  have h3 : ((k : ℝ) + 3)⁻¹ / Real.log ((k : ℝ) + 3) ≤
      (((k : ℝ) + 1) * Real.log ((k : ℝ) + 3))⁻¹ := by
    rw [div_eq_mul_inv, ← mul_inv]
    exact inv_anti₀ (mul_pos (by positivity) (by linarith))
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  linarith

/-- Genuine counterexample falsifying unguarded `lemmaeq1`: `logPerturbSeq` satisfies all
hypotheses of `lemmaeq1` (`ha_pos`, `ha_lim`, `hχ ≠ 0`, `lam = 2 ∉ {a_k}`), yet for every
`m : ℕ` the tail product fails to be `SeqAsymp` to `(n + 1)^(-Re(1/2) * 1)`. -/
theorem not_seqAsymp_logPerturbSeq (m : ℕ) :
    ¬ SeqAsymp (fun n ↦ ∏ k ∈ Finset.Ico m (n + 1), ‖1 - (logPerturbSeq k : ℂ) / 2‖)
      (fun n ↦ ((n : ℝ) + 1) ^ (-(((2 : ℂ)⁻¹).re * 1))) := by
  let u : ℕ → ℝ := fun n ↦ ∏ k ∈ Finset.Ico m (n + 1), ‖1 - (logPerturbSeq k : ℂ) / 2‖
  let v : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-(((2 : ℂ)⁻¹).re * 1))
  have hu_pos : ∀ n, 0 < u n := fun n ↦ Finset.prod_pos fun k _ ↦
    factor_norm_pos (by norm_num) (logPerturbSeq_complex_ne_two k)
  have hv_pos : ∀ n, 0 < v n := fun n ↦ Real.rpow_pos_of_pos (by positivity) _
  intro hseq
  obtain ⟨c₁, _, hc₁, _, hc⟩ := (seqAsymp_iff_pos_bounds hu_pos hv_pos).mp hseq
  have hexp_re : -(((2 : ℂ)⁻¹).re * 1) = -(1 / 2 : ℝ) := by
    have : ((2 : ℂ)⁻¹).re = 1 / 2 := by rw [Complex.inv_re, Complex.normSq_ofNat]; norm_num
    rw [this]; ring
  have hu_le : ∀ n ≥ m,
      u n ≤ Real.exp (1 / 2 * (Real.log ((m : ℝ) + 1) + Real.log (Real.log ((m : ℝ) + 3)))) *
        v n * Real.exp (-(1 / 2) * Real.log (Real.log ((n : ℝ) + 4))) := by
    intro n hmn
    have hprod_le : u n ≤ ∏ k ∈ Finset.Ico m (n + 1), Real.exp (-(logPerturbSeq k / 2)) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
      rw [show (1 : ℂ) - (logPerturbSeq k : ℂ) / 2 = ((1 - logPerturbSeq k / 2 : ℝ) : ℂ) by
          push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [logPerturbSeq_lt_two k])]
      linarith [Real.add_one_le_exp (-(logPerturbSeq k / 2))]
    rw [← Real.exp_sum] at hprod_le
    have hsum1 : Real.log ((n : ℝ) + 1) - Real.log ((m : ℝ) + 1) ≤
        ∑ k ∈ Finset.Ico m (n + 1), ((k : ℝ) + 1)⁻¹ := by
      have h := sum_Ico_inv_add_one_lower hmn
      rwa [Real.log_div (by positivity) (by positivity)] at h
    have hsum2 : Real.log (Real.log ((n : ℝ) + 4)) - Real.log (Real.log ((m : ℝ) + 3)) ≤
        ∑ k ∈ Finset.Ico m (n + 1), (((k : ℝ) + 1) * Real.log ((k : ℝ) + 3))⁻¹ := by
      have h13 : ∀ x : ℝ, x + (1 + 3) = x + 4 := fun x ↦ by ring
      have htele : ∑ k ∈ Finset.Ico m (n + 1),
          (Real.log (Real.log ((k : ℝ) + 4)) - Real.log (Real.log ((k : ℝ) + 3))) =
          Real.log (Real.log ((n : ℝ) + 4)) - Real.log (Real.log ((m : ℝ) + 3)) := by
        simpa [Nat.cast_add, Nat.cast_one, add_assoc, h13] using
          sum_Ico_sub_nat (f := fun j ↦ Real.log (Real.log ((j : ℝ) + 3))) (by omega : m ≤ n + 1)
      rw [← htele]; exact Finset.sum_le_sum fun k _ ↦ inv_mul_log_ge_log_log_sub k
    have hsum_neg : ∑ k ∈ Finset.Ico m (n + 1), (-(logPerturbSeq k / 2)) ≤
        1 / 2 * (Real.log ((m : ℝ) + 1) + Real.log (Real.log ((m : ℝ) + 3))) +
          (-(1 / 2) * Real.log ((n : ℝ) + 1)) +
          (-(1 / 2) * Real.log (Real.log ((n : ℝ) + 4))) := by
      have hsplit : ∑ k ∈ Finset.Ico m (n + 1), (-(logPerturbSeq k / 2)) =
          -(1 / 2) * ∑ k ∈ Finset.Ico m (n + 1), ((k : ℝ) + 1)⁻¹ -
            1 / 2 * ∑ k ∈ Finset.Ico m (n + 1), (((k : ℝ) + 1) * Real.log ((k : ℝ) + 3))⁻¹ := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [logPerturbSeq_apply]; ring
      rw [hsplit]; linarith
    have hv_eq : v n = Real.exp (-(1 / 2) * Real.log ((n : ℝ) + 1)) := by
      dsimp only [v]; rw [hexp_re, Real.rpow_def_of_pos (by positivity), mul_comm]
    calc u n ≤ Real.exp (∑ k ∈ Finset.Ico m (n + 1), (-(logPerturbSeq k / 2))) := hprod_le
      _ ≤ Real.exp (1 / 2 * (Real.log ((m : ℝ) + 1) + Real.log (Real.log ((m : ℝ) + 3))) +
            (-(1 / 2) * Real.log ((n : ℝ) + 1)) +
            (-(1 / 2) * Real.log (Real.log ((n : ℝ) + 4)))) := Real.exp_le_exp.mpr hsum_neg
      _ = Real.exp (1 / 2 * (Real.log ((m : ℝ) + 1) + Real.log (Real.log ((m : ℝ) + 3)))) *
            v n * Real.exp (-(1 / 2) * Real.log (Real.log ((n : ℝ) + 4))) := by
          rw [hv_eq, Real.exp_add, Real.exp_add]
  have htend : Tendsto (fun n : ℕ ↦
      Real.exp (1 / 2 * (Real.log ((m : ℝ) + 1) + Real.log (Real.log ((m : ℝ) + 3)))) *
        Real.exp (-(1 / 2) * Real.log (Real.log ((n : ℝ) + 4)))) atTop (𝓝 0) := by
    have hlog2 : Tendsto (fun n : ℕ ↦ Real.log (Real.log ((n : ℝ) + 4))) atTop atTop :=
      Real.tendsto_log_atTop.comp
        (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hexp0 :
        Tendsto (fun n : ℕ ↦ Real.exp (-(1 / 2 : ℝ) * Real.log (Real.log ((n : ℝ) + 4))))
          atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) hlog2)
    simpa only [mul_zero] using hexp0.const_mul _
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds hc₁))
  let n := max m N
  have h1 := (hc n).1
  have h2 := hu_le n (le_max_left m N)
  rw [mul_right_comm] at h2
  linarith [mul_lt_mul_of_pos_right (hN n (le_max_right m N)) (hv_pos n)]

/-- Genuine counterexample falsifying unguarded `eq1`: `m = 0` specialization of
`not_seqAsymp_logPerturbSeq`. -/
theorem not_seqAsymp_range_logPerturbSeq :
    ¬ SeqAsymp (fun n ↦ ∏ k ∈ Finset.range (n + 1), ‖1 - (logPerturbSeq k : ℂ) / 2‖)
      (fun n ↦ ((n : ℝ) + 1) ^ (-(((2 : ℂ)⁻¹).re * 1))) := by
  simpa only [Nat.Ico_zero_eq_range] using not_seqAsymp_logPerturbSeq 0

end

end Papers.arxiv_2305_04624
