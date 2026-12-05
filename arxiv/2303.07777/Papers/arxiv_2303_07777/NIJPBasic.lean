module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valérie Berthé, Karma Dajani, Charlene
   Kalle, Ela Krawczyk, Hamide Suluyer (H. Kuru), Andrea Thevis, "Rational approximations,
   multidimensional continued fractions and lattice reduction", arXiv:2303.07777,
   https://arxiv.org/abs/2303.07777. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07777.Defs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Foundations for the Nearest Integer Jacobi–Perron (NIJP) Algorithm

Foundational results for Section 7.1 of Berthé–Dajani–Kalle–Krawczyk–Kuru–Thevis
(arXiv:2303.07777), proved under standard Lean axioms:
- API for nearest-integer rounding `nearestInt`.
- Invariance of `nijpCube` and `nijpSquare`, 2D compatibility, linear cocycle identity
  `nijpMatrix_mul_linearMap`, and unimodularity `det_nijpMatrix`.
- Digit/cylinder characterizations and the sign correction `nijpCylinder2_literal_ceil_false`.
- Geometry and Lebesgue null-set properties of the 20-atom Markov partition `markovAtomSet`.
- Local inverse `nijpInv`, null-set bridge `volume_symmDiff_nijpMap2_image_eq_zero`, and
  4-quadrant symmetry reduction `nijp_markov_of_Q1`.
-/

namespace Papers.arxiv_2303_07777

public section

open MeasureTheory Set Filter Function
open scoped Matrix

/-! ### 1. Nearest-integer rounding API -/

/-- `nearestInt x = k` if and only if `k - 1/2 ≤ x < k + 1/2`. -/
theorem nearestInt_eq_iff (x : ℝ) (k : ℤ) :
    nearestInt x = k ↔ (k : ℝ) - 1 / 2 ≤ x ∧ x < (k : ℝ) + 1 / 2 := by
  rw [nearestInt_def, Int.floor_eq_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

/-- The fractional residual `x - nearestInt x` lies in `[-1/2, 1/2)`. -/
theorem sub_nearestInt_mem_Ico (x : ℝ) :
    x - (nearestInt x : ℝ) ∈ Ico (-1 / 2 : ℝ) (1 / 2) := by
  have h := (nearestInt_eq_iff x (nearestInt x)).mp rfl
  exact ⟨by linarith, by linarith⟩

/-- The fractional residual `x - nearestInt x` lies in `[-1/2, 1/2]`. -/
theorem sub_nearestInt_mem_Icc (x : ℝ) :
    x - (nearestInt x : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
  Ico_subset_Icc_self (sub_nearestInt_mem_Ico x)

/-- Away from half-integers, `nearestInt` is odd. -/
theorem nearestInt_neg_of_not_halfInt {x : ℝ} (hx : ∀ k : ℤ, x ≠ (k : ℝ) + 1 / 2) :
    nearestInt (-x) = -nearestInt x := by
  rw [nearestInt_eq_iff]
  have h := (nearestInt_eq_iff x (nearestInt x)).mp rfl
  have hne : x ≠ ((nearestInt x - 1 : ℤ) : ℝ) + 1 / 2 := hx (nearestInt x - 1)
  push_cast at hne ⊢
  exact ⟨by linarith, by linarith [lt_of_le_of_ne h.1 fun heq => hne (by linarith)]⟩

/-- Translation invariance of `nearestInt` by integers. -/
theorem nearestInt_add_int (x : ℝ) (k : ℤ) : nearestInt (x + k) = nearestInt x + k := by
  rw [nearestInt_def, nearestInt_def,
    show x + (k : ℝ) + 1 / 2 = x + 1 / 2 + (k : ℝ) by ring, Int.floor_add_intCast]

/-! ### 2. NIJP map properties, 2D compatibility, and unimodular matrix identity -/

/-- The `d`-dimensional NIJP map sends every vector into `[-1/2, 1/2]^d`. -/
theorem nijpMap_mem_cube {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) : nijpMap hd x ∈ nijpCube d := by
  rw [mem_nijpCube, nijpMap_def]
  intro i; dsimp only; split_ifs <;> exact sub_nearestInt_mem_Icc _

/-- The 2D NIJP map sends every point into `[-1/2, 1/2]^2`. -/
theorem nijpMap2_mem_square (p : ℝ × ℝ) : nijpMap2 p ∈ nijpSquare := by
  rw [mem_nijpSquare, nijpMap2_fst, nijpMap2_snd]
  have h1 := sub_nearestInt_mem_Icc (p.2 / p.1); have h2 := sub_nearestInt_mem_Icc (1 / p.1)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- Compatibility between `nijpMap` for `d = 2` and `nijpMap2`. -/
theorem nijpMap_two_eq_nijpMap2 (p : ℝ × ℝ) :
    (nijpMap (by omega : 1 ≤ 2) ![p.1, p.2] 0, nijpMap (by omega : 1 ≤ 2) ![p.1, p.2] 1) =
      nijpMap2 p := by
  rw [nijpMap_def, nijpMap2_def]; ext <;> simp

/-- Exact linear-cocycle matrix identity relating `nijpMatrix` and `nijpLinearMap`. -/
theorem nijpMatrix_mul_linearMap {d : ℕ} (hd : 1 ≤ d) (y : Fin (d + 1) → ℝ) :
    (nijpMatrix d
      (nearestInt (y 0 / y ⟨1, by omega⟩))
      (fun j => nearestInt (y ⟨j.1 + 2, by omega⟩ / y ⟨1, by omega⟩))).map Int.cast *ᵥ
      nijpLinearMap hd y = y := by
  let a : ℤ := nearestInt (y 0 / y ⟨1, by omega⟩)
  let b : Fin (d - 1) → ℤ := fun j => nearestInt (y ⟨j.1 + 2, by omega⟩ / y ⟨1, by omega⟩)
  let M := nijpMatrix d a b; let v := nijpLinearMap hd y
  have hv0 : v ⟨0, by omega⟩ = y ⟨1, by omega⟩ := by simp [v, nijpLinearMap_def]
  have hvd : v ⟨d, by omega⟩ = y ⟨0, by omega⟩ - (a : ℝ) * y ⟨1, by omega⟩ := by
    simp [v, nijpLinearMap_def, show d ≠ 0 by omega, a, Fin.zero_eta]
  have hvmid : ∀ {k : ℕ} (hk0 : k ≠ 0) (hkd : k < d), v ⟨k, by omega⟩ = y ⟨k + 1, by omega⟩ -
      (nearestInt (y ⟨k + 1, by omega⟩ / y ⟨1, by omega⟩) : ℝ) * y ⟨1, by omega⟩ :=
    fun hk0 hkd => by simp [v, nijpLinearMap_def, hk0, hkd]
  ext i; change ∑ j : Fin (d + 1), (M i j : ℝ) * v j = y i
  by_cases hi0 : i = 0
  · subst hi0
    have h0ne : (⟨0, by omega⟩ : Fin (d + 1)) ≠ ⟨d, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [Finset.sum_eq_add (⟨0, by omega⟩ : Fin (d + 1)) ⟨d, by omega⟩ h0ne _ (by simp) (by simp)]
    · rw [show M 0 ⟨0, by omega⟩ = a by simp [M, nijpMatrix_def],
        show M 0 ⟨d, by omega⟩ = 1 by simp [M, nijpMatrix_def, show d ≠ 0 by omega], hv0, hvd]
      push_cast; change _ = y ⟨0, by omega⟩; ring
    · rintro j _ ⟨hj0, hjd⟩
      have hj0' : j ≠ 0 := fun h => hj0 (by rw [h]; rfl)
      have hjd' : j.1 ≠ d := fun h => hjd (Fin.ext h)
      simp [show M 0 j = 0 by simp [M, nijpMatrix_def, hj0', hjd']]
  · by_cases hi1 : i.1 = 1
    · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (d + 1)) _ (by simp)]
      · rw [show M i ⟨0, by omega⟩ = 1 by simp [M, nijpMatrix_def, hi0, hi1], hv0,
          show i = ⟨1, by omega⟩ from Fin.ext hi1]; simp
      · intro j _ hj0
        simp [show M i j = 0 by simp [M, nijpMatrix_def, hi0, hi1,
          show j ≠ 0 from fun h => hj0 (by rw [h]; rfl)]]
    · have hi0v : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
      have h0ne : (⟨0, by omega⟩ : Fin (d + 1)) ≠ ⟨i.1 - 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [Finset.sum_eq_add (⟨0, by omega⟩ : Fin (d + 1)) ⟨i.1 - 1, by omega⟩ h0ne _
        (by simp) (by simp)]
      · have hidx1 : (⟨i.1 - 2 + 2, by omega⟩ : Fin (d + 1)) = i := Fin.ext (by dsimp; omega)
        have hidx2 : (⟨i.1 - 1 + 1, by omega⟩ : Fin (d + 1)) = i := Fin.ext (by dsimp; omega)
        have h1 : (⟨i.1 - 1, by omega⟩ : Fin (d + 1)) ≠ 0 := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [show M i ⟨0, by omega⟩ = nearestInt (y i / y ⟨1, by omega⟩) by
              simp [M, nijpMatrix_def, hi0, hi1, show i.1 - 2 < d - 1 by omega, b, hidx1],
            show M i ⟨i.1 - 1, by omega⟩ = 1 by
              simp [M, nijpMatrix_def, hi0, hi1, h1, show i.1 - 1 + 1 = i.1 by omega],
            hv0, hvmid (by omega) (by omega), hidx2]; push_cast; ring
      · rintro j _ ⟨hj0, hj1⟩
        have hj0' : j ≠ 0 := fun h => hj0 (by rw [h]; rfl)
        have hj1' : j.1 + 1 ≠ i.1 := fun h => hj1 (Fin.ext (by dsimp; omega))
        simp [show M i j = 0 by simp [M, nijpMatrix_def, hi0, hi1, hj0', hj1']]

/-- Unimodularity of the NIJP transition matrix: `det A_0(a, b) = (-1)^d` for `d ≥ 1`. -/
theorem det_nijpMatrix {d : ℕ} (hd : 1 ≤ d) (a : ℤ) (b : Fin (d - 1) → ℤ) :
    (nijpMatrix d a b).det = (-1 : ℤ) ^ d := by
  let M := nijpMatrix d a b; have hd0 : d ≠ 0 := by omega
  have hcol : ∀ i : Fin (d + 1), M i (Fin.last d) = if i = 0 then 1 else 0 := fun i => by
    dsimp [M]; rw [nijpMatrix_def]; simp only [Matrix.of_apply, Fin.val_last]
    by_cases hi0 : i = 0
    · subst hi0; simp [hd0]
    · by_cases hi1 : i.1 = 1
      · simp [hi0, hi1, hd0]
      · simp [hi0, hi1, hd0, show d + 1 ≠ i.1 by omega]
  change M.det = (-1 : ℤ) ^ d
  rw [Matrix.det_succ_column M (Fin.last d), Finset.sum_eq_single (0 : Fin (d + 1)) _ (by simp)]
  · rw [hcol 0]; simp only [↓reduceIte, Fin.val_zero, Fin.val_last, zero_add, mul_one]
    let N : Matrix (Fin d) (Fin d) ℤ :=
      M.submatrix (0 : Fin (d + 1)).succAbove (Fin.last d).succAbove
    have hNtri : N.BlockTriangular OrderDual.toDual := fun i j hij => by
      have hij' : i.1 < j.1 := hij
      dsimp [N, M]; rw [nijpMatrix_def]
      simp only [Fin.succAbove_last, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc]
      by_cases hi1 : i.1 = 0 <;> simp [hi1, show j.1 ≠ 0 by omega, show j.1 ≠ i.1 by omega]
    have hNdiag : ∀ i : Fin d, N i i = 1 := fun i => by
      dsimp [N, M]; rw [nijpMatrix_def]
      simp only [Fin.succAbove_last, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc]
      by_cases hi1 : i.1 = 0 <;> simp [hi1]
    change (-1 : ℤ) ^ d * N.det = (-1 : ℤ) ^ d
    rw [Matrix.det_of_isLowerTriangular N hNtri]; simp [hNdiag]
  · intro i _ hi; rw [hcol i]; simp [hi]

/-! ### 3. Digit and cylinder characterizations -/

/-- Exact characterization of the first NIJP digit `a(x) = k` for nonzero `k`, holding uniformly
for both positive and negative `k`. -/
theorem nijpDigitA_eq_iff {d : ℕ} (hd : 1 ≤ d) {x : Fin d → ℝ} (hx0 : x ⟨0, hd⟩ ≠ 0)
    {k : ℤ} (hk : k ≠ 0) :
    nijpDigitA hd x = k ↔
      2 / (2 * (k : ℝ) + 1) < x ⟨0, hd⟩ ∧ x ⟨0, hd⟩ ≤ 2 / (2 * (k : ℝ) - 1) := by
  rw [nijpDigitA_def, nearestInt_eq_iff]; set t := x ⟨0, hd⟩
  rcases lt_or_gt_of_ne hk with hkneg | hkpos
  · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkneg
    have h2kp : 2 * (k : ℝ) + 1 < 0 := by linarith
    have h2km : 2 * (k : ℝ) - 1 < 0 := by linarith
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · have htneg : t < 0 := one_div_neg.mp (by linarith)
      have m2 := mul_lt_mul_of_neg_right h2 htneg; rw [one_div_mul_cancel hx0] at m2
      have m1 := mul_le_mul_of_nonpos_right h1 (le_of_lt htneg); rw [one_div_mul_cancel hx0] at m1
      exact ⟨by rw [div_lt_iff_of_neg h2kp]; linarith, by rw [le_div_iff_of_neg h2km]; linarith⟩
    · have htneg : t < 0 := lt_of_le_of_lt h2 (div_neg_of_pos_of_neg (by norm_num) h2km)
      rw [div_lt_iff_of_neg h2kp] at h1; rw [le_div_iff_of_neg h2km] at h2
      exact ⟨by rw [le_div_iff_of_neg htneg]; linarith, by rw [div_lt_iff_of_neg htneg]; linarith⟩
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hkpos
    have h2kp : 0 < 2 * (k : ℝ) + 1 := by linarith
    have h2km : 0 < 2 * (k : ℝ) - 1 := by linarith
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · have htpos : 0 < t := one_div_pos.mp (by linarith)
      have m2 := mul_lt_mul_of_pos_right h2 htpos; rw [one_div_mul_cancel hx0] at m2
      have m1 := mul_le_mul_of_nonneg_right h1 (le_of_lt htpos); rw [one_div_mul_cancel hx0] at m1
      exact ⟨by rw [div_lt_iff₀ h2kp]; linarith, by rw [le_div_iff₀ h2km]; linarith⟩
    · have htpos : 0 < t := lt_trans (div_pos (by norm_num) h2kp) h1
      rw [div_lt_iff₀ h2kp] at h1; rw [le_div_iff₀ h2km] at h2
      exact ⟨by rw [le_div_iff₀ htpos]; linarith, by rw [div_lt_iff₀ htpos]; linarith⟩

/-- Characterization of higher NIJP digits when `x_1 > 0`. -/
theorem nijpDigitB_eq_iff_pos {d : ℕ} (hd : 1 ≤ d) {x : Fin d → ℝ} (hx0 : 0 < x ⟨0, hd⟩)
    (j : Fin (d - 1)) (k : ℤ) :
    nijpDigitB hd x j = k ↔
      x ⟨0, hd⟩ * ((k : ℝ) - 1 / 2) ≤ x ⟨j.1 + 1, by omega⟩ ∧
        x ⟨j.1 + 1, by omega⟩ < x ⟨0, hd⟩ * ((k : ℝ) + 1 / 2) := by
  rw [nijpDigitB_def, nearestInt_eq_iff, le_div_iff₀ hx0, div_lt_iff₀ hx0]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

/-- Characterization of higher NIJP digits when `x_1 < 0`. -/
theorem nijpDigitB_eq_iff_neg {d : ℕ} (hd : 1 ≤ d) {x : Fin d → ℝ} (hx0 : x ⟨0, hd⟩ < 0)
    (j : Fin (d - 1)) (k : ℤ) :
    nijpDigitB hd x j = k ↔
      x ⟨0, hd⟩ * ((k : ℝ) + 1 / 2) < x ⟨j.1 + 1, by omega⟩ ∧
        x ⟨j.1 + 1, by omega⟩ ≤ x ⟨0, hd⟩ * ((k : ℝ) - 1 / 2) := by
  rw [nijpDigitB_def, nearestInt_eq_iff, le_div_iff_of_neg hx0, div_lt_iff_of_neg hx0]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

/-- Midpoint witness in `[-1/2, 1/2] ∩ (c, d)` whenever `c < d`, `c < 1/2`, and `-1/2 < d`. -/
private lemma midpoint_mem_Icc_Ioo (c d : ℝ) (hcd : c < d) (hc : c < 1 / 2) (hd : -1 / 2 < d) :
    let y := (max (-1 / 2 : ℝ) c + min (1 / 2 : ℝ) d) / 2
    y ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧ c < y ∧ y < d := by
  have hLR : max (-1 / 2 : ℝ) c < min (1 / 2 : ℝ) d := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]; exact ⟨⟨by norm_num, hd⟩, ⟨hc, hcd⟩⟩
  have h1 := le_max_left (-1 / 2 : ℝ) c; have h2 := le_max_right (-1 / 2 : ℝ) c
  have h3 := min_le_left (1 / 2 : ℝ) d; have h4 := min_le_right (1 / 2 : ℝ) d
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Construct a cylinder witness from `t` and coordinate witnesses `y`. -/
private lemma nijpCylinder_nonempty_of_witness {d : ℕ} (hd : 2 ≤ d) {a : ℤ} {b : Fin (d - 1) → ℤ}
    {t : ℝ} (htIcc : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)) (ht0 : t ≠ 0) (hta : nearestInt (1 / t) = a)
    (y : Fin (d - 1) → ℝ)
    (hy : ∀ j, y j ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧ nearestInt (y j / t) = b j) :
    (nijpCylinder (by omega : 1 ≤ d) a b).Nonempty := by
  let x : Fin d → ℝ := fun i => if hi : i.1 = 0 then t else y ⟨i.1 - 1, by omega⟩
  refine ⟨x, ?_⟩; rw [nijpCylinder_def]
  refine ⟨?_, by simp [x, ht0], by rw [nijpDigitA_def]; simp only [x, ↓reduceDIte]; exact hta, ?_⟩
  · rw [mem_nijpCube]; intro i
    by_cases hi : i.1 = 0 <;> simp only [x, hi, ↓reduceDIte]
    · exact htIcc
    · exact (hy ⟨i.1 - 1, by omega⟩).1
  · intro j; rw [nijpDigitB_def]
    simp only [x, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
    exact (hy j).2

/-- Exact repaired nonemptiness characterization of `d`-dimensional NIJP cylinders, with
`⌈|a| / 2⌉ = (|a| + 1) / 2`. -/
theorem nijpCylinder_nonempty_iff {d : ℕ} (hd : 2 ≤ d) (a : ℤ) (b : Fin (d - 1) → ℤ) :
    (nijpCylinder (by omega : 1 ≤ d) a b).Nonempty ↔
      2 ≤ |a| ∧ ∀ j, |b j| ≤ (|a| + 1) / 2 := by
  constructor
  · rintro ⟨x, hx⟩; rw [nijpCylinder_def] at hx; rcases hx with ⟨hcube, hx0, hda, hdb⟩
    rw [mem_nijpCube] at hcube; have htIcc := hcube ⟨0, by omega⟩
    rw [nijpDigitA_def, nearestInt_eq_iff] at hda
    have ha2 : 2 ≤ |a| := by
      rcases lt_or_gt_of_ne hx0 with htneg | htpos
      · have hinv : 1 / x ⟨0, by omega⟩ ≤ -2 := by rw [div_le_iff_of_neg htneg]; linarith [htIcc.1]
        have : a ≤ -2 := by
          by_contra h; push Not at h
          have : (-1 : ℝ) ≤ a := by exact_mod_cast (by omega : (-1 : ℤ) ≤ a)
          linarith [hda.1]
        rw [abs_of_neg (by omega : a < 0)]; omega
      · have hinv : 2 ≤ 1 / x ⟨0, by omega⟩ := by rw [le_div_iff₀ htpos]; linarith [htIcc.2]
        have : 2 ≤ a := by
          by_contra h; push Not at h
          have : (a : ℝ) ≤ 1 := by exact_mod_cast (by omega : a ≤ 1)
          linarith [hda.2]
        rw [abs_of_nonneg (by omega : 0 ≤ a)]; omega
    refine ⟨ha2, fun j => ?_⟩
    have hjIcc := hcube ⟨j.1 + 1, by omega⟩; have hjB := hdb j
    rw [nijpDigitB_def, nearestInt_eq_iff] at hjB
    have ha_le : (a : ℝ) ≤ (|a| : ℝ) := by exact_mod_cast le_abs_self a
    have ha_ge : -(|a| : ℝ) ≤ (a : ℝ) := by exact_mod_cast neg_abs_le a
    have hinv_abs : |1 / x ⟨0, by omega⟩| ≤ (|a| : ℝ) + 1 / 2 :=
      abs_le.mpr ⟨by linarith [hda.1], by linarith [hda.2]⟩
    have hratio : |x ⟨j.1 + 1, by omega⟩ / x ⟨0, by omega⟩| ≤ ((|a| : ℝ) + 1 / 2) / 2 := by
      have h1 : |x ⟨j.1 + 1, by omega⟩| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hjIcc.1], hjIcc.2⟩
      rw [div_eq_mul_one_div, abs_mul]
      nlinarith [abs_nonneg (x ⟨j.1 + 1, by omega⟩), abs_nonneg (1 / x ⟨0, by omega⟩)]
    have hrl := abs_le.mp hratio
    have hb_abs : |(b j : ℝ)| ≤ (|a| : ℝ) / 2 + 3 / 4 :=
      abs_le.mpr ⟨by linarith [hjB.1, hrl.1], by linarith [hjB.2, hrl.2]⟩
    rw [← Int.cast_abs, ← Int.cast_abs] at hb_abs
    have h4z : 4 * |b j| ≤ 2 * |a| + 3 := by
      exact_mod_cast (show (4 * |b j| : ℝ) ≤ (2 * |a| + 3 : ℝ) by
        have : 4 * ((|b j| : ℤ) : ℝ) ≤ 2 * ((|a| : ℤ) : ℝ) + 3 := by linarith
        exact_mod_cast this)
    omega
  · rintro ⟨ha2, hb⟩
    by_cases hapos : 0 ≤ a
    · have ha_abs : |a| = a := abs_of_nonneg hapos
      have ha_real : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 2 ≤ a)
      let t : ℝ := 4 / (4 * (a : ℝ) + 1)
      have hden : 0 < 4 * (a : ℝ) + 1 := by linarith
      have ht_pos : 0 < t := div_pos (by norm_num) hden
      have ht_le : t ≤ 1 / 2 := by rw [div_le_iff₀ hden]; linarith
      refine nijpCylinder_nonempty_of_witness hd ⟨by linarith, ht_le⟩ (ne_of_gt ht_pos)
        (by rw [nearestInt_eq_iff, show 1 / t = (a : ℝ) + 1 / 4 by dsimp [t]; field_simp]
            exact ⟨by linarith, by linarith⟩)
        (fun j => (max (-1 / 2 : ℝ) (t * ((b j : ℝ) - 1 / 2)) +
          min (1 / 2 : ℝ) (t * ((b j : ℝ) + 1 / 2))) / 2) fun j => ?_
      have hbj := hb j; rw [ha_abs] at hbj
      have h1 : (2 : ℝ) * (b j : ℝ) ≤ (a : ℝ) + 1 := by
        have := le_abs_self (b j); exact_mod_cast (by omega : 2 * b j ≤ a + 1)
      have h2 : -((a : ℝ) + 1) ≤ (2 : ℝ) * (b j : ℝ) := by
        have := neg_le_abs (b j); exact_mod_cast (by omega : -(a + 1) ≤ 2 * b j)
      have hm := midpoint_mem_Icc_Ioo (t * ((b j : ℝ) - 1 / 2)) (t * ((b j : ℝ) + 1 / 2))
        (by nlinarith) (by dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; linarith)
        (by dsimp [t]; rw [div_mul_eq_mul_div, lt_div_iff₀ hden]; linarith)
      refine ⟨hm.1, ?_⟩
      rw [nearestInt_eq_iff, le_div_iff₀ ht_pos, div_lt_iff₀ ht_pos]
      exact ⟨by linarith [hm.2.1], by linarith [hm.2.2]⟩
    · have ha_abs : |a| = -a := abs_of_neg (by omega)
      have ha_real : (a : ℝ) ≤ -2 := by exact_mod_cast (by omega : a ≤ -2)
      let t : ℝ := 4 / (4 * (a : ℝ) - 1)
      have hden : 4 * (a : ℝ) - 1 < 0 := by linarith
      have ht_neg : t < 0 := div_neg_of_pos_of_neg (by norm_num) hden
      have ht_ge : -1 / 2 ≤ t := by rw [le_div_iff_of_neg hden]; linarith
      refine nijpCylinder_nonempty_of_witness hd ⟨ht_ge, by linarith⟩ (ne_of_lt ht_neg)
        (by rw [nearestInt_eq_iff, show 1 / t = (a : ℝ) - 1 / 4 by dsimp [t]; field_simp]
            exact ⟨by linarith, by linarith⟩)
        (fun j => (max (-1 / 2 : ℝ) (t * ((b j : ℝ) + 1 / 2)) +
          min (1 / 2 : ℝ) (t * ((b j : ℝ) - 1 / 2))) / 2) fun j => ?_
      have hbj := hb j; rw [ha_abs] at hbj
      have h1 : (2 : ℝ) * (b j : ℝ) ≤ -(a : ℝ) + 1 := by
        have := le_abs_self (b j); exact_mod_cast (by omega : 2 * b j ≤ -a + 1)
      have h2 : -(-(a : ℝ) + 1) ≤ (2 : ℝ) * (b j : ℝ) := by
        have := neg_le_abs (b j); exact_mod_cast (by omega : -(-a + 1) ≤ 2 * b j)
      have hm := midpoint_mem_Icc_Ioo (t * ((b j : ℝ) + 1 / 2)) (t * ((b j : ℝ) - 1 / 2))
        (by nlinarith) (by dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff_of_neg hden]; linarith)
        (by dsimp [t]; rw [div_mul_eq_mul_div, lt_div_iff_of_neg hden]; linarith)
      refine ⟨hm.1, ?_⟩
      rw [nearestInt_eq_iff, le_div_iff_of_neg ht_neg, div_lt_iff_of_neg ht_neg]
      exact ⟨by linarith [hm.2.2], by linarith [hm.2.1]⟩

/-- Exact nonemptiness characterization of 2D NIJP cylinders `C_{a, b}`. -/
theorem nijpCylinder2_nonempty_iff (a b : ℤ) :
    (nijpCylinder2 a b).Nonempty ↔ 2 ≤ |a| ∧ |b| ≤ (|a| + 1) / 2 := by
  have hiff : (nijpCylinder2 a b).Nonempty ↔
      (nijpCylinder (by omega : 1 ≤ 2) a (fun _ => b)).Nonempty := by
    refine ⟨fun ⟨p, hp⟩ => ?_, fun ⟨x, hx⟩ => ?_⟩
    · rw [mem_nijpCylinder2, mem_nijpSquare] at hp; refine ⟨![p.1, p.2], ?_⟩; rw [nijpCylinder_def]
      refine ⟨?_, by simpa using hp.2.1, by rw [nijpDigitA_def]; simpa using hp.2.2.1,
        fun j => by fin_cases j; rw [nijpDigitB_def]; simpa using hp.2.2.2⟩
      rw [mem_nijpCube]; intro i; fin_cases i <;> exact ⟨by tauto, by tauto⟩
    · rw [nijpCylinder_def] at hx; rcases hx with ⟨hcube, hx0, hda, hdb⟩
      rw [mem_nijpCube] at hcube; have h0 := hcube 0; have h1 := hcube 1; have hdb0 := hdb 0
      rw [nijpDigitA_def] at hda; rw [nijpDigitB_def] at hdb0
      refine ⟨(x 0, x 1), ?_⟩; rw [mem_nijpCylinder2, mem_nijpSquare]
      exact ⟨⟨h0.1, h0.2, h1.1, h1.2⟩, hx0, hda, hdb0⟩
  rw [hiff, nijpCylinder_nonempty_iff (d := 2) (by omega)]; simp

/-- Counterexample to the literal inequality `|b| ≤ ⌈a / 2⌉` at `Wine.tex:2053` (missing absolute
value around `a`): it fails for `a = -2`, `b = 0`, witnessed by `(-1/2, 0) ∈ C_{-2, 0}`. -/
theorem nijpCylinder2_literal_ceil_false :
    ¬ (∀ a b : ℤ,
      (nijpCylinder2 a b).Nonempty ↔ 2 ≤ |a| ∧ (|b| : ℝ) ≤ (⌈(a : ℝ) / 2⌉ : ℝ)) := by
  intro h
  have hmem : ((-1 / 2 : ℝ), (0 : ℝ)) ∈ nijpCylinder2 (-2) 0 := by
    rw [mem_nijpCylinder2, mem_nijpSquare]
    exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num,
      by rw [nearestInt_eq_iff]; norm_num, by rw [nearestInt_eq_iff]; norm_num⟩
  have hceil : (⌈((-2 : ℤ) : ℝ) / 2⌉ : ℝ) = -1 := by
    rw [show ((-2 : ℤ) : ℝ) / 2 = ((-1 : ℤ) : ℝ) by norm_num, Int.ceil_intCast]; norm_num
  have hbad := ((h (-2) 0).mp ⟨(-1 / 2, 0), hmem⟩).2; rw [hceil] at hbad; norm_num at hbad

/-! ### 4. Geometry and Lebesgue measure-zero properties of the 20-atom Markov partition -/

/-- Every first-quadrant Markov atom lies strictly inside `(0, 1/2)^2`. -/
private lemma atomSetQ1_subset_Ioo (k : AtomKind) :
    atomSetQ1 k ⊆ Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2) := fun _ hp => by
  cases k <;> simp only [mem_atomSetQ1_E, mem_atomSetQ1_F, mem_atomSetQ1_G,
    mem_atomSetQ1_H, mem_atomSetQ1_J] at hp <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Every Markov atom is contained in `C = [-1/2, 1/2]^2`. -/
theorem markovAtomSet_subset_square (idx : AtomKind × Quadrant) :
    markovAtomSet idx ⊆ nijpSquare := fun _ hp => by
  rw [mem_markovAtomSet] at hp; have hIoo := atomSetQ1_subset_Ioo idx.1 hp; rw [mem_nijpSquare]
  cases hq : idx.2 <;> rw [hq] at hIoo <;> simp only [quadrantFold_Q1, quadrantFold_Q2,
    quadrantFold_Q3, quadrantFold_Q4, mem_prod, mem_Ioo] at hIoo <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The 20 Markov atoms are pairwise disjoint. -/
theorem markovAtomSet_pairwise_disjoint :
    Pairwise (fun i j : AtomKind × Quadrant => Disjoint (markovAtomSet i) (markovAtomSet j)) := by
  rintro ⟨k1, q1⟩ ⟨k2, q2⟩ hne; rw [Set.disjoint_left]; intro p hp1 hp2
  rw [mem_markovAtomSet] at hp1 hp2
  have h1 := atomSetQ1_subset_Ioo k1 hp1; have h2 := atomSetQ1_subset_Ioo k2 hp2
  have hq : q1 = q2 := by
    cases q1 <;> cases q2 <;> simp only [quadrantFold_Q1, quadrantFold_Q2, quadrantFold_Q3,
      quadrantFold_Q4, mem_prod, mem_Ioo] at h1 h2 <;> first | rfl | linarith
  subst hq
  have hk : k1 = k2 := by
    cases k1 <;> cases k2 <;> simp only [mem_atomSetQ1_E, mem_atomSetQ1_F, mem_atomSetQ1_G,
      mem_atomSetQ1_H, mem_atomSetQ1_J] at hp1 hp2 <;> first | rfl | linarith
  subst hk; exact hne rfl

/-- Every one of the 20 Markov atoms is nonempty. -/
theorem markovAtomSet_nonempty (idx : AtomKind × Quadrant) : (markovAtomSet idx).Nonempty := by
  have hQ1 : ∀ k : AtomKind, (atomSetQ1 k).Nonempty
    | .E => ⟨(1 / 10, 3 / 10), by rw [mem_atomSetQ1_E]; norm_num⟩
    | .F => ⟨(1 / 5, 3 / 10), by rw [mem_atomSetQ1_F]; norm_num⟩
    | .G => ⟨(1 / 3, 2 / 5), by rw [mem_atomSetQ1_G]; norm_num⟩
    | .H => ⟨(1 / 4, 1 / 8), by rw [mem_atomSetQ1_H]; norm_num⟩
    | .J => ⟨(2 / 5, 1 / 3), by rw [mem_atomSetQ1_J]; norm_num⟩
  rcases hQ1 idx.1 with ⟨u, hu⟩
  exact ⟨quadrantFold idx.2 u, by rw [mem_markovAtomSet, quadrantFold_involutive]; exact hu⟩

/-- Every Markov atom is Borel measurable. -/
theorem markovAtomSet_measurableSet (idx : AtomKind × Quadrant) :
    MeasurableSet (markovAtomSet idx) := by
  have hQ1 : IsOpen (atomSetQ1 idx.1) := by
    cases idx.1 <;> rw [atomSetQ1_def] <;> dsimp only <;> simp only [Set.ofPred_and] <;>
      (repeat' apply IsOpen.inter) <;> apply isOpen_lt <;> fun_prop
  have hcont : Continuous (quadrantFold idx.2) := by
    cases idx.2
    · rw [show quadrantFold .Q1 = fun p => (p.1, p.2) from funext quadrantFold_Q1]; fun_prop
    · rw [show quadrantFold .Q2 = fun p => (-p.1, p.2) from funext quadrantFold_Q2]; fun_prop
    · rw [show quadrantFold .Q3 = fun p => (-p.1, -p.2) from funext quadrantFold_Q3]; fun_prop
    · rw [show quadrantFold .Q4 = fun p => (p.1, -p.2) from funext quadrantFold_Q4]; fun_prop
  rw [markovAtomSet_def]; exact (hQ1.preimage hcont).measurableSet

/-- Any affine line `c₁ x + c₂ y = c₃` with `(c₁, c₂) ≠ (0, 0)` has 2D Lebesgue measure zero. -/
theorem volume_affine_line_eq_zero {c₁ c₂ c₃ : ℝ} (h : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    volume {p : ℝ × ℝ | c₁ * p.1 + c₂ * p.2 = c₃} = 0 := by
  have hmeas : ∀ a₁ a₂ a₃ : ℝ, MeasurableSet {p : ℝ × ℝ | a₁ * p.1 + a₂ * p.2 = a₃} := fun _ _ _ =>
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have haux : ∀ a₁ a₂ a₃ : ℝ, a₂ ≠ 0 → volume {p : ℝ × ℝ | a₁ * p.1 + a₂ * p.2 = a₃} = 0 := by
    intro a₁ a₂ a₃ ha₂
    rw [Measure.volume_eq_prod, Measure.prod_apply (hmeas a₁ a₂ a₃)]
    have hslice : ∀ x : ℝ, volume {y : ℝ | a₁ * x + a₂ * y = a₃} = 0 := fun x => by
      rw [show {y : ℝ | a₁ * x + a₂ * y = a₃} = {(a₃ - a₁ * x) / a₂} by
        ext y; simp only [mem_ofPred_eq, mem_singleton_iff]
        exact ⟨fun hy => by rw [eq_div_iff ha₂]; linarith,
          fun hy => by rw [hy, mul_div_cancel₀ _ ha₂]; ring⟩, Real.volume_singleton]
    simp [hslice]
  rcases h with hc₁ | hc₂
  · rw [show {p : ℝ × ℝ | c₁ * p.1 + c₂ * p.2 = c₃} =
      Prod.swap ⁻¹' {p : ℝ × ℝ | c₂ * p.1 + c₁ * p.2 = c₃} by ext ⟨_, _⟩; simp [add_comm],
      Measure.volume_eq_prod,
      Measure.measurePreserving_swap.measure_preimage (hmeas c₂ c₁ c₃).nullMeasurableSet,
      ← Measure.volume_eq_prod]
    exact haux c₂ c₁ c₃ hc₁
  · exact haux c₁ c₂ c₃ hc₂

/-- Helper: any locus equivalent to an affine line `c₁ p.1 + c₂ p.2 = c₃` has measure zero. -/
private lemma volume_line_eq_zero {P : ℝ × ℝ → Prop} (c₁ c₂ c₃ : ℝ) (h : c₁ ≠ 0 ∨ c₂ ≠ 0)
    (hP : ∀ p, P p ↔ c₁ * p.1 + c₂ * p.2 = c₃) : volume {p | P p} = 0 := by
  rw [show {p | P p} = {p | c₁ * p.1 + c₂ * p.2 = c₃} by ext p; exact hP p]
  exact volume_affine_line_eq_zero h

/-- The union of the ten boundary lines defining the Markov partition has measure zero. -/
theorem volume_markovTenLines_eq_zero : volume markovTenLines = 0 := by
  rw [markovTenLines_def]; simp only [Set.ofPred_or]
  have s : ∀ (c₁ c₃ : ℝ) {P : ℝ × ℝ → Prop},
      (∀ p, P p ↔ c₁ * p.1 + 1 * p.2 = c₃) → volume {p | P p} = 0 :=
    fun c₁ c₃ _ hP => volume_line_eq_zero c₁ 1 c₃ (.inr one_ne_zero) hP
  refine measure_union_null (volume_line_eq_zero 1 0 0 (.inl one_ne_zero) fun _ => by simp) <|
    measure_union_null (s 0 0 fun _ => by simp) <|
    measure_union_null (s (-1) 0 fun _ => by constructor <;> intro <;> linarith) <|
    measure_union_null (s 1 0 fun _ => by constructor <;> intro <;> linarith) <|
    measure_union_null (s (-2) 0 fun _ => by constructor <;> intro <;> linarith) <|
    measure_union_null (s 2 0 fun _ => by constructor <;> intro <;> linarith) <|
    measure_union_null (s (-2) 1 fun _ => by constructor <;> intro <;> linarith) <|
    measure_union_null (s 2 1 fun _ => by constructor <;> intro <;> linarith) <|
    measure_union_null (s (-2) (-1) fun _ => by constructor <;> intro <;> linarith)
      (s 2 (-1) fun _ => by constructor <;> intro <;> linarith)

/-- The boundary lines `x = ±1/2`, `y = ±1/2` of the square `C = [-1/2, 1/2]^2` have
2D Lebesgue measure zero. -/
theorem volume_squareBoundary_eq_zero :
    volume {p : ℝ × ℝ | p.1 = -1 / 2 ∨ p.1 = 1 / 2 ∨ p.2 = -1 / 2 ∨ p.2 = 1 / 2} = 0 := by
  simp only [Set.ofPred_or]
  exact measure_union_null (volume_line_eq_zero 1 0 (-1 / 2) (.inl one_ne_zero) fun _ => by simp) <|
    measure_union_null (volume_line_eq_zero 1 0 (1 / 2) (.inl one_ne_zero) fun _ => by simp) <|
    measure_union_null (volume_line_eq_zero 0 1 (-1 / 2) (.inr one_ne_zero) fun _ => by simp)
      (volume_line_eq_zero 0 1 (1 / 2) (.inr one_ne_zero) fun _ => by simp)

/-- A point in `nijpSquare` off the four boundary lines lies in the open square `(-1/2, 1/2)^2`. -/
private lemma mem_openSquare_of_not_bdry {p : ℝ × ℝ} (hp : p ∈ nijpSquare)
    (hnb : p ∉ {q : ℝ × ℝ | q.1 = -1 / 2 ∨ q.1 = 1 / 2 ∨ q.2 = -1 / 2 ∨ q.2 = 1 / 2}) :
    p ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2) := by
  rw [mem_nijpSquare] at hp; simp only [mem_ofPred_eq, not_or] at hnb
  exact ⟨⟨lt_of_le_of_ne hp.1 (Ne.symm hnb.1), lt_of_le_of_ne hp.2.1 hnb.2.1⟩,
    ⟨lt_of_le_of_ne hp.2.2.1 (Ne.symm hnb.2.2.1), lt_of_le_of_ne hp.2.2.2 hnb.2.2.2⟩⟩

/-- Every point in `(0, 1/2)^2` off `y = x`, `y = 2x`, `y = 1 - 2x` lies in `E, F, G, H`, or `J`. -/
private lemma mem_iUnion_atomSetQ1_of_Ioo {u : ℝ × ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2))
    (h1 : u.2 ≠ u.1) (h2 : u.2 ≠ 2 * u.1) (h3 : u.2 ≠ 1 - 2 * u.1) :
    ∃ k : AtomKind, u ∈ atomSetQ1 k := by
  rcases hu with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · rcases lt_or_gt_of_ne h3 with h3lt | h3gt
    · exact ⟨.H, by rw [mem_atomSetQ1_H]; exact ⟨hy0, hlt, h3lt⟩⟩
    · exact ⟨.J, by rw [mem_atomSetQ1_J]; exact ⟨hy0, hlt, hx1, h3gt⟩⟩
  · rcases lt_or_gt_of_ne h2 with h2lt | h2gt
    · rcases lt_or_gt_of_ne h3 with h3lt | h3gt
      · exact ⟨.F, by rw [mem_atomSetQ1_F]; exact ⟨hx0, hgt, h2lt, h3lt⟩⟩
      · exact ⟨.G, by rw [mem_atomSetQ1_G]; exact ⟨hx0, hgt, hy1, h3gt⟩⟩
    · exact ⟨.E, by rw [mem_atomSetQ1_E]; exact ⟨hx0, hy0, hy1, h2gt⟩⟩

/-- The 20 Markov atoms cover `C = [-1/2, 1/2]^2` up to a set of 2D Lebesgue measure zero. -/
theorem volume_symmDiff_iUnion_markovAtomSet_eq_zero :
    volume (symmDiff (⋃ idx : AtomKind × Quadrant, markovAtomSet idx) nijpSquare) = 0 := by
  let bdry : Set (ℝ × ℝ) := {p | p.1 = -1 / 2 ∨ p.1 = 1 / 2 ∨ p.2 = -1 / 2 ∨ p.2 = 1 / 2}
  have hsub : symmDiff (⋃ idx : AtomKind × Quadrant, markovAtomSet idx) nijpSquare ⊆
      bdry ∪ markovTenLines := by
    intro p hp; by_contra hnot
    simp only [mem_union, not_or] at hnot; rcases hnot with ⟨hnbdry, hnten⟩
    have hpSq : p ∈ nijpSquare := by
      rcases hp with ⟨hpU, _⟩ | ⟨hpS, _⟩
      · rcases mem_iUnion.mp hpU with ⟨idx, hidx⟩; exact markovAtomSet_subset_square idx hidx
      · exact hpS
    have hopen := mem_openSquare_of_not_bdry hpSq hnbdry
    rw [markovTenLines_def] at hnten; simp only [mem_ofPred_eq, not_or] at hnten
    rcases hnten with ⟨hx0, hy0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8⟩
    have hmemU : p ∈ ⋃ idx : AtomKind × Quadrant, markovAtomSet idx := by
      rcases lt_or_gt_of_ne hx0 with hxneg | hxpos <;> rcases lt_or_gt_of_ne hy0 with hyneg | hypos
      · obtain ⟨k, hk⟩ := mem_iUnion_atomSetQ1_of_Ioo (u := (-p.1, -p.2))
          ⟨⟨by linarith, by linarith [hopen.1.1]⟩, ⟨by linarith, by linarith [hopen.2.1]⟩⟩
          (fun h => hl1 (by linarith)) (fun h => hl3 (by linarith)) (fun h => hl8 (by linarith))
        exact mem_iUnion.mpr ⟨(k, .Q3), by rw [mem_markovAtomSet, quadrantFold_Q3]; exact hk⟩
      · obtain ⟨k, hk⟩ := mem_iUnion_atomSetQ1_of_Ioo (u := (-p.1, p.2))
          ⟨⟨by linarith, by linarith [hopen.1.1]⟩, ⟨hypos, hopen.2.2⟩⟩
          (fun h => hl2 (by linarith)) (fun h => hl4 (by linarith)) (fun h => hl5 (by linarith))
        exact mem_iUnion.mpr ⟨(k, .Q2), by rw [mem_markovAtomSet, quadrantFold_Q2]; exact hk⟩
      · obtain ⟨k, hk⟩ := mem_iUnion_atomSetQ1_of_Ioo (u := (p.1, -p.2))
          ⟨⟨hxpos, hopen.1.2⟩, ⟨by linarith, by linarith [hopen.2.1]⟩⟩
          (fun h => hl2 (by linarith)) (fun h => hl4 (by linarith)) (fun h => hl7 (by linarith))
        exact mem_iUnion.mpr ⟨(k, .Q4), by rw [mem_markovAtomSet, quadrantFold_Q4]; exact hk⟩
      · obtain ⟨k, hk⟩ := mem_iUnion_atomSetQ1_of_Ioo (u := (p.1, p.2))
          ⟨⟨hxpos, hopen.1.2⟩, ⟨hypos, hopen.2.2⟩⟩ hl1 hl3 hl6
        exact mem_iUnion.mpr ⟨(k, .Q1), by rw [mem_markovAtomSet, quadrantFold_Q1]; exact hk⟩
    exact hp.elim (fun h => h.2 hpSq) (fun h => h.2 hmemU)
  exact measure_mono_null hsub
    (measure_union_null volume_squareBoundary_eq_zero volume_markovTenLines_eq_zero)

/-! ### 5. Inverse coordinates, null-set bridge, and 4-quadrant symmetry transfer -/

/-- Inverse branch of the 2D NIJP map `T_0` on the cylinder `C_{a, b}`:
`nijpInv a b (u, v) = (1 / (a + v), (b + u) / (a + v))`. -/
noncomputable def nijpInv (a b : ℤ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (1 / ((a : ℝ) + q.2), ((b : ℝ) + q.1) / ((a : ℝ) + q.2))
lemma nijpInv_def (a b : ℤ) (q : ℝ × ℝ) :
    nijpInv a b q = (1 / ((a : ℝ) + q.2), ((b : ℝ) + q.1) / ((a : ℝ) + q.2)) := by rfl
@[simp] lemma nijpInv_fst (a b : ℤ) (q : ℝ × ℝ) : (nijpInv a b q).1 = 1 / ((a : ℝ) + q.2) := by rfl
@[simp] lemma nijpInv_snd (a b : ℤ) (q : ℝ × ℝ) :
    (nijpInv a b q).2 = ((b : ℝ) + q.1) / ((a : ℝ) + q.2) := by rfl

/-- `nijpInv a b` is a right inverse of `nijpMap2` on `[-1/2, 1/2)^2` whenever `a + q.2 ≠ 0`. -/
theorem nijpMap2_nijpInv {a b : ℤ} {q : ℝ × ℝ}
    (hu : -1 / 2 ≤ q.1 ∧ q.1 < 1 / 2) (hv : -1 / 2 ≤ q.2 ∧ q.2 < 1 / 2)
    (hden : (a : ℝ) + q.2 ≠ 0) : nijpMap2 (nijpInv a b q) = q := by
  ext
  · rw [nijpMap2_fst, nijpInv_fst, nijpInv_snd,
      show ((b : ℝ) + q.1) / ((a : ℝ) + q.2) / (1 / ((a : ℝ) + q.2)) = (b : ℝ) + q.1 by
        field_simp [hden], (nearestInt_eq_iff _ b).mpr ⟨by linarith, by linarith⟩]; ring
  · rw [nijpMap2_snd, nijpInv_fst, one_div_one_div,
      (nearestInt_eq_iff _ a).mpr ⟨by linarith, by linarith⟩]; ring

/-- `nijpInv a b` is a left inverse of `nijpMap2` on the cylinder `C_{a, b}`. -/
theorem nijpInv_nijpMap2 {a b : ℤ} {p : ℝ × ℝ} (hp : p ∈ nijpCylinder2 a b) :
    nijpInv a b (nijpMap2 p) = p := by
  rw [mem_nijpCylinder2] at hp; rcases hp with ⟨_, hp1, ha, hb⟩
  ext
  · rw [nijpInv_fst, nijpMap2_snd, ha,
      show (a : ℝ) + (1 / p.1 - (a : ℝ)) = 1 / p.1 by ring, one_div_one_div]
  · rw [nijpInv_snd, nijpMap2_fst, nijpMap2_snd, ha, hb,
      show (b : ℝ) + (p.2 / p.1 - (b : ℝ)) = p.2 / p.1 by ring,
      show (a : ℝ) + (1 / p.1 - (a : ℝ)) = 1 / p.1 by ring]; field_simp [hp1]

/-- On `(-1/2, 1/2)^2`, `nijpInv a b q ∈ markovAtomSet idx` implies `∈ nijpCylinder2 a b`. -/
private lemma mem_nijpCylinder2_nijpInv_of_open {idx : AtomKind × Quadrant} {a b : ℤ} {q : ℝ × ℝ}
    (hq : q ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2))
    (hden : (a : ℝ) + q.2 ≠ 0) (hA : nijpInv a b q ∈ markovAtomSet idx) :
    nijpInv a b q ∈ nijpCylinder2 a b := by
  rw [mem_nijpCylinder2]
  refine ⟨markovAtomSet_subset_square idx hA, by rw [nijpInv_fst]; exact one_div_ne_zero hden,
    ?_, ?_⟩
  · rw [nijpInv_fst, one_div_one_div, nearestInt_eq_iff]
    exact ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  · rw [nijpInv_fst, nijpInv_snd,
      show ((b : ℝ) + q.1) / ((a : ℝ) + q.2) / (1 / ((a : ℝ) + q.2)) = (b : ℝ) + q.1 by
        field_simp [hden], nearestInt_eq_iff]
    exact ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩

/-- On the open square `(-1/2, 1/2)^2`, membership in `T_0(P ∩ C_{a, b})` reduces to checking
`a + q.2 ≠ 0` and `nijpInv a b q ∈ P`. -/
theorem mem_nijpMap2_image_iff_of_mem_openSquare
    {idx : AtomKind × Quadrant} {a b : ℤ} {q : ℝ × ℝ}
    (hq : q ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    q ∈ nijpMap2 '' (markovAtomSet idx ∩ nijpCylinder2 a b) ↔
      (a : ℝ) + q.2 ≠ 0 ∧ nijpInv a b q ∈ markovAtomSet idx := by
  refine ⟨fun ⟨p, ⟨hpA, hpC⟩, hpeq⟩ => ?_, fun ⟨hden, hinvA⟩ => ?_⟩
  · subst hpeq; have hpC' := hpC; rw [mem_nijpCylinder2] at hpC'
    have hden : (a : ℝ) + (nijpMap2 p).2 ≠ 0 := by
      rw [nijpMap2_snd, hpC'.2.2.1, show (a : ℝ) + (1 / p.1 - (a : ℝ)) = 1 / p.1 by ring]
      exact one_div_ne_zero hpC'.2.1
    exact ⟨hden, by rw [nijpInv_nijpMap2 hpC]; exact hpA⟩
  · exact ⟨nijpInv a b q, ⟨hinvA, mem_nijpCylinder2_nijpInv_of_open hq hden hinvA⟩,
      nijpMap2_nijpInv ⟨le_of_lt hq.1.1, hq.1.2⟩ ⟨le_of_lt hq.2.1, hq.2.2⟩ hden⟩

/-- Simplified master null-set bridge lemma where `nijpCylinder2 a b` is discharged automatically
on `(-1/2, 1/2)^2 \ markovTenLines`. -/
theorem volume_symmDiff_nijpMap2_image_eq_zero_of_atom
    (idx : AtomKind × Quadrant) (a b : ℤ) (S : Finset (AtomKind × Quadrant))
    (h : ∀ q ∈ (Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) \ markovTenLines,
      q ∈ (⋃ j ∈ S, markovAtomSet j) ↔
        (a : ℝ) + q.2 ≠ 0 ∧ nijpInv a b q ∈ markovAtomSet idx) :
    volume (symmDiff (nijpMap2 '' (markovAtomSet idx ∩ nijpCylinder2 a b))
      (⋃ j ∈ S, markovAtomSet j)) = 0 := by
  let bdry : Set (ℝ × ℝ) := {p | p.1 = -1 / 2 ∨ p.1 = 1 / 2 ∨ p.2 = -1 / 2 ∨ p.2 = 1 / 2}
  have hsub : symmDiff (nijpMap2 '' (markovAtomSet idx ∩ nijpCylinder2 a b))
      (⋃ j ∈ S, markovAtomSet j) ⊆ bdry ∪ markovTenLines := by
    intro q hq; by_contra hnot
    simp only [mem_union, not_or] at hnot; rcases hnot with ⟨hnbdry, hnten⟩
    have hqSq : q ∈ nijpSquare := by
      rcases hq with ⟨⟨p, _, rfl⟩, _⟩ | ⟨hqU, _⟩
      · exact nijpMap2_mem_square p
      · simp only [mem_iUnion] at hqU; rcases hqU with ⟨j, _, hj⟩
        exact markovAtomSet_subset_square j hj
    have hopen := mem_openSquare_of_not_bdry hqSq hnbdry
    have hiff := (h q ⟨hopen, hnten⟩).trans (mem_nijpMap2_image_iff_of_mem_openSquare hopen).symm
    exact hq.elim (fun h1 => h1.2 (hiff.mpr h1.1)) (fun h1 => h1.2 (hiff.mp h1.1))
  exact measure_mono_null hsub
    (measure_union_null volume_squareBoundary_eq_zero volume_markovTenLines_eq_zero)

/-- Master null-set bridge lemma for Markov-partition images: checking the equivalence on
`(-1/2, 1/2)^2 \ markovTenLines` implies equality up to Lebesgue measure zero. -/
theorem volume_symmDiff_nijpMap2_image_eq_zero
    (idx : AtomKind × Quadrant) (a b : ℤ) (S : Finset (AtomKind × Quadrant))
    (h : ∀ q ∈ (Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) \ markovTenLines,
      q ∈ (⋃ j ∈ S, markovAtomSet j) ↔
        (a : ℝ) + q.2 ≠ 0 ∧ nijpInv a b q ∈ markovAtomSet idx ∩ nijpCylinder2 a b) :
    volume (symmDiff (nijpMap2 '' (markovAtomSet idx ∩ nijpCylinder2 a b))
      (⋃ j ∈ S, markovAtomSet j)) = 0 :=
  volume_symmDiff_nijpMap2_image_eq_zero_of_atom idx a b S fun q hq => by
    rw [h q hq]
    exact ⟨fun ⟨hd, hA, _⟩ => ⟨hd, hA⟩,
      fun ⟨hd, hA⟩ => ⟨hd, hA, mem_nijpCylinder2_nijpInv_of_open hq.1 hd hA⟩⟩

/-- Klein four-group multiplication on the four quadrants (`(±1, ±1)`). -/
def quadrantMul : Quadrant → Quadrant → Quadrant
  | .Q1, q => q | q, .Q1 => q | .Q2, .Q2 => .Q1 | .Q2, .Q3 => .Q4 | .Q2, .Q4 => .Q3
  | .Q3, .Q2 => .Q4 | .Q3, .Q3 => .Q1 | .Q3, .Q4 => .Q2
  | .Q4, .Q2 => .Q3 | .Q4, .Q3 => .Q2 | .Q4, .Q4 => .Q1

/-- Composition law for `quadrantFold`. -/
theorem quadrantFold_quadrantMul (q₁ q₂ : Quadrant) (p : ℝ × ℝ) :
    quadrantFold (quadrantMul q₁ q₂) p = quadrantFold q₁ (quadrantFold q₂ p) := by
  cases q₁ <;> cases q₂ <;> simp [quadrantMul]

/-- Preimage of a Markov atom under a quadrant sign reflection. -/
theorem quadrantFold_mem_markovAtomSet (q : Quadrant) (idx : AtomKind × Quadrant) (p : ℝ × ℝ) :
    quadrantFold q p ∈ markovAtomSet idx ↔ p ∈ markovAtomSet (idx.1, quadrantMul idx.2 q) := by
  rw [mem_markovAtomSet, mem_markovAtomSet, quadrantFold_quadrantMul]

/-- Induced codomain quadrant reflection for `nijpMap2` under a domain quadrant reflection `q`. -/
def quadrantCod : Quadrant → Quadrant | .Q1 => .Q1 | .Q2 => .Q3 | .Q3 => .Q4 | .Q4 => .Q2

/-- Induced sign flip on the cylinder digit `a` under a domain quadrant reflection `q`. -/
def quadrantFlipA : Quadrant → ℤ → ℤ | .Q1, a => a | .Q2, a => -a | .Q3, a => -a | .Q4, a => a

/-- Induced sign flip on the cylinder digit `b` under a domain quadrant reflection `q`. -/
def quadrantFlipB : Quadrant → ℤ → ℤ | .Q1, b => b | .Q2, b => -b | .Q3, b => b | .Q4, b => -b

/-- Exact equivariance of `nijpInv` under the four quadrant sign reflections. -/
theorem quadrantFold_nijpInv (q : Quadrant) (a b : ℤ) (u : ℝ × ℝ) :
    quadrantFold q (nijpInv a b u) =
      nijpInv (quadrantFlipA q a) (quadrantFlipB q b) (quadrantFold (quadrantCod q) u) := by
  cases q <;> simp only [quadrantFold_Q1, quadrantFold_Q2, quadrantFold_Q3, quadrantFold_Q4,
    quadrantCod, quadrantFlipA, quadrantFlipB, nijpInv_def, Int.cast_neg] <;> ext <;> dsimp only
  · rw [← div_neg]; congr 1; ring
  · rw [← neg_div_neg_eq]; congr 1 <;> ring
  · rw [← div_neg]; congr 1; ring
  · rw [← div_neg]; congr 1; ring
  · rw [← neg_div]; congr 1; ring

/-- Each `quadrantFold q` is a measure-preserving involution of `(ℝ × ℝ, volume)`. -/
private lemma measurePreserving_quadrantFold (q : Quadrant) :
    MeasurePreserving (quadrantFold q) volume volume := by
  rw [Measure.volume_eq_prod]
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  cases q with
  | Q1 => exact (show quadrantFold .Q1 = id from funext fun ⟨_, _⟩ => by simp) ▸ .id _
  | Q2 => exact (show quadrantFold .Q2 = Prod.map Neg.neg id from
      funext fun ⟨_, _⟩ => by simp) ▸ hneg.prod (.id _)
  | Q3 => exact (show quadrantFold .Q3 = Prod.map Neg.neg Neg.neg from
      funext fun ⟨_, _⟩ => by simp) ▸ hneg.prod hneg
  | Q4 => exact (show quadrantFold .Q4 = Prod.map id Neg.neg from
      funext fun ⟨_, _⟩ => by simp) ▸ (MeasurePreserving.id _).prod hneg

/-- In `Q1`, every nonempty `markovAtomSet (k, .Q1) ∩ C_{a, b}` has `a ≥ 2` and `b ≥ 0`. -/
theorem markovAtomSet_Q1_inter_nijpCylinder2_eq_empty {k : AtomKind} {a b : ℤ}
    (h : a < 2 ∨ b < 0) : markovAtomSet (k, .Q1) ∩ nijpCylinder2 a b = ∅ := by
  ext p; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hpA hpC; rw [mem_markovAtomSet, quadrantFold_Q1] at hpA
  have hIoo := atomSetQ1_subset_Ioo k hpA
  rw [mem_nijpCylinder2] at hpC; rcases hpC with ⟨_, _, ha, hb⟩; rw [nearestInt_eq_iff] at ha hb
  rcases h with ha_lt | hb_lt
  · have : 2 < 1 / p.1 := by rw [lt_div_iff₀ hIoo.1.1]; linarith [hIoo.1.2]
    have : (a : ℝ) ≤ 1 := by exact_mod_cast (by omega : a ≤ 1)
    linarith [ha.2]
  · have : 0 < p.2 / p.1 := div_pos hIoo.2.1 hIoo.1.1
    have : (b : ℝ) ≤ -1 := by exact_mod_cast (by omega : b ≤ -1)
    linarith [hb.2]

/-- Four-quadrant symmetry reduction for the 20-atom Markov partition: verifying the Markov
image condition in the first quadrant `Q1` yields `IsNIJPMarkovPartition markovAtomSet`. -/
theorem nijp_markov_of_Q1
    (hQ1 : ∀ (k : AtomKind) (a b : ℤ), ∃ S : Finset (AtomKind × Quadrant),
      volume (symmDiff (nijpMap2 '' (markovAtomSet (k, .Q1) ∩ nijpCylinder2 a b))
        (⋃ idx ∈ S, markovAtomSet idx)) = 0) :
    IsNIJPMarkovPartition markovAtomSet := by
  rw [isNIJPMarkovPartition_def]
  refine ⟨inferInstance, markovAtomSet_subset_square, markovAtomSet_pairwise_disjoint,
    volume_symmDiff_iUnion_markovAtomSet_eq_zero, ?_⟩
  rintro ⟨k, q⟩ a b
  obtain ⟨S, hS⟩ := hQ1 k (quadrantFlipA q a) (quadrantFlipB q b)
  let q' := quadrantCod q
  let S' : Finset (AtomKind × Quadrant) := S.image fun idx => (idx.1, quadrantMul idx.2 q')
  refine ⟨S', ?_⟩
  let A := nijpMap2 '' (markovAtomSet (k, q) ∩ nijpCylinder2 a b)
  let A' := nijpMap2 '' (markovAtomSet (k, .Q1) ∩
    nijpCylinder2 (quadrantFlipA q a) (quadrantFlipB q b))
  let B := ⋃ idx ∈ S, markovAtomSet idx; let B' := ⋃ idx ∈ S', markovAtomSet idx
  have hB' : B' = quadrantFold q' ⁻¹' B := by
    ext u; simp only [B', B, S', mem_iUnion, Finset.mem_image, mem_preimage]
    exact ⟨fun ⟨_, ⟨idx, hidxS, rfl⟩, hu⟩ =>
        ⟨idx, hidxS, (quadrantFold_mem_markovAtomSet q' idx u).mpr hu⟩,
      fun ⟨idx, hidxS, hu⟩ => ⟨(idx.1, quadrantMul idx.2 q'), ⟨idx, hidxS, rfl⟩,
        (quadrantFold_mem_markovAtomSet q' idx u).mp hu⟩⟩
  let bdry : Set (ℝ × ℝ) := {p | p.1 = -1 / 2 ∨ p.1 = 1 / 2 ∨ p.2 = -1 / 2 ∨ p.2 = 1 / 2}
  have hA_diff : symmDiff A (quadrantFold q' ⁻¹' A') ⊆ bdry := by
    intro u hu; by_contra hnbdry
    have huSq : u ∈ nijpSquare := by
      rcases hu with ⟨⟨p, _, rfl⟩, _⟩ | ⟨⟨p, _, hp⟩, _⟩
      · exact nijpMap2_mem_square p
      · have hsq := nijpMap2_mem_square p; rw [hp, mem_nijpSquare] at hsq; rw [mem_nijpSquare]
        cases hq' : q' <;> rw [hq'] at hsq <;> simp only [quadrantFold_Q1, quadrantFold_Q2,
          quadrantFold_Q3, quadrantFold_Q4] at hsq <;>
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hopen := mem_openSquare_of_not_bdry huSq hnbdry
    have hopen' : quadrantFold q' u ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2) := by
      cases hq' : q' <;> simp only [quadrantFold_Q1, quadrantFold_Q2, quadrantFold_Q3,
        quadrantFold_Q4, mem_prod, mem_Ioo] <;>
        exact ⟨⟨by linarith [hopen.1.1, hopen.1.2], by linarith [hopen.1.1, hopen.1.2]⟩,
          ⟨by linarith [hopen.2.1, hopen.2.2], by linarith [hopen.2.1, hopen.2.2]⟩⟩
    have hden_iff : (a : ℝ) + u.2 ≠ 0 ↔ (quadrantFlipA q a : ℝ) + (quadrantFold q' u).2 ≠ 0 := by
      cases q <;> simp only [q', quadrantCod, quadrantFlipA, quadrantFold_Q1, quadrantFold_Q2,
        quadrantFold_Q3, quadrantFold_Q4, Int.cast_neg] <;>
        constructor <;> intro h h0 <;> apply h <;> linarith
    have hiff : u ∈ A ↔ u ∈ quadrantFold q' ⁻¹' A' := by
      rw [mem_preimage, mem_nijpMap2_image_iff_of_mem_openSquare hopen,
        mem_nijpMap2_image_iff_of_mem_openSquare hopen', hden_iff,
        mem_markovAtomSet, mem_markovAtomSet, quadrantFold_Q1, quadrantFold_nijpInv q a b u]
    exact hu.elim (fun h1 => h1.2 (hiff.mp h1.1)) (fun h1 => h1.2 (hiff.mpr h1.1))
  have hpre : volume (quadrantFold q' ⁻¹' symmDiff A' B) = 0 := by
    rw [(measurePreserving_quadrantFold q').measure_preimage (NullMeasurableSet.of_null hS)]
    exact hS
  have htri : symmDiff A B' ⊆
      symmDiff A (quadrantFold q' ⁻¹' A') ∪ quadrantFold q' ⁻¹' symmDiff A' B := by
    rw [hB']; intro u hu
    by_cases hmid : u ∈ quadrantFold q' ⁻¹' A'
    · exact hu.elim (fun h1 => .inr (.inl ⟨hmid, h1.2⟩)) (fun h1 => .inl (.inr ⟨hmid, h1.2⟩))
    · exact hu.elim (fun h1 => .inl (.inl ⟨h1.1, hmid⟩)) (fun h1 => .inr (.inr ⟨h1.1, hmid⟩))
  exact measure_mono_null htri
    (measure_union_null (measure_mono_null hA_diff volume_squareBoundary_eq_zero) hpre)

/-- Four-quadrant symmetry reduction requiring the first-quadrant Markov image check only for
admissible first-quadrant cylinders `a ≥ 2`, `b ≥ 0`. -/
theorem nijp_markov_of_Q1_admissible
    (hQ1 : ∀ (k : AtomKind) (a b : ℤ), 2 ≤ a → 0 ≤ b → ∃ S : Finset (AtomKind × Quadrant),
      volume (symmDiff (nijpMap2 '' (markovAtomSet (k, .Q1) ∩ nijpCylinder2 a b))
        (⋃ idx ∈ S, markovAtomSet idx)) = 0) :
    IsNIJPMarkovPartition markovAtomSet := by
  refine nijp_markov_of_Q1 fun k a b => ?_
  by_cases h : 2 ≤ a ∧ 0 ≤ b
  · exact hQ1 k a b h.1 h.2
  · refine ⟨∅, ?_⟩
    have h' : a < 2 ∨ b < 0 := by omega
    simp [markovAtomSet_Q1_inter_nijpCylinder2_eq_empty h']

end

end Papers.arxiv_2303_07777
