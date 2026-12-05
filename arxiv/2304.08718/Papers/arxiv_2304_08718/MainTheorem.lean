module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yansong Feng, Abderrahmane Nitaj, Yanbin
   Pan, "Generalized Implicit Factorization Problem", arXiv:2304.08718,
   https://arxiv.org/abs/2304.08718, DOI: https://doi.org/10.1007/978-3-031-53368-6_18. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08718.GIFPLattice
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum.Prime

/-!
# Main GIFP Factorization Theorem and Witnesses (`arXiv:2304.08718`, Section 3.2)

Formalizes the main theorem and full algorithm of Section 3.2 of Feng, Nitaj, and Pan,
*Generalized Implicit Factorization Problem* (`arXiv:2304.08718`, `main.tex:284-486`):

- **Finite LLL + Howgrave-Graham vanishing** (`gifp_lll_vanishing_of_det_bound`): combines
  `lll_theorem`, `gifpBasisMatrix_det`, `lllGifpPoly_eval_mod`, and `howgrave_graham` to prove
  that the first `k` LLL-reduced 4-variable integer polynomials vanish identically over `ℤ` at
  `inst.rootVec` whenever the exact finite determinant inequality holds.
- **Asymptotic inequality** (`gifp_det_bound_asymptotic`): for any `α, γ ≥ 0` with `α + γ ≤ 1` and
  `γ > 4α(1 - √α)`, constructs fixed lattice parameters `(m, s, t)` and threshold `n₀` such that
  `GIFPDetBound` holds for every `n ≥ n₀`, uniformly over all shared-bit positions `(b₁, b₂)`.
- **Explicit LLL round complexity** (`gifp_lll_round_bound`): for fixed `(m, s, t)`, the lattice
  potential is bounded by `(4 / 3) ^ (C_swap * n + D_swap)` and `lllLoop (3 / 4)` terminates in at
  most `C_lll * n + D_lll = O(n)` rounds with a `3/4`-reduced basis spanning the same lattice.
- **Factor recovery & full GIFP algorithms** (`recoverFactors`, `solveGIFPKnown`, `solveGIFP`):
  recovers `(p₁, q₁, p₂, q₂)` from `(x₀, y₀, z₀)` (`main.tex:476-485`) and traverses all unknown
  offset pairs `(b₁, b₂)` in `(n + 1)(n + 2) = O(n²)` calls (`main.tex:301`), proving the main
  theorem of Section 3.2 (`gifp_main_theorem_known`, `gifp_main_theorem`) under Assumption
  `\ref{assu::solution}`.
- **Unconditional non-vacuity witnesses**: `gifpInstance_nonvacuity`, `gifp_params_nonvacuity`,
  and `gifp_finite_nonvacuity` (a concrete 24-bit odd-prime GIFP instance with `b₁ = 1 < 2 = b₂`
  satisfying the exact finite LLL + Howgrave-Graham inequality at `m = 2, s = 1, t = 1, k = 1`).
-/

public section

namespace Papers.arxiv_2304_08718

open Cslib.Algorithms.LatticeReduction

/-! ### Finite LLL + Howgrave-Graham Vanishing (`main.tex:432-445`) -/

/-- Exact finite LLL + Howgrave-Graham determinant condition for the first `k` vectors of the
dimension-`ω = gifpDim m` GIFP lattice (`main.tex:434-445`). -/
def GIFPDetBound {n a g b₁ b₂ : ℕ} (inst : GIFPInstance n a g b₁ b₂) (m s t k : ℕ) : Prop :=
  (2 : ℝ) ^ (((gifpDim m * (gifpDim m - 1) : ℕ) : ℝ) / 4) *
      (gifpDim m : ℝ) ^ (((gifpDim m + 1 - k : ℕ) : ℝ) / 2) *
      ((2 ^ b₂ : ℝ) ^ expX m * (2 ^ (n - a + 1 - b₁ - g) : ℝ) ^ expY m *
        (2 ^ a : ℝ) ^ expZ m s * (2 ^ (n - a + 1) : ℝ) ^ expW m s *
        (2 ^ (b₂ - b₁) : ℝ) ^ expM m * (inst.N₁ : ℝ) ^ expN m t) <
    ((2 ^ (b₂ - b₁) : ℝ) ^ m * (inst.p₁ : ℝ) ^ t) ^ (gifpDim m + 1 - k)

/-- Combining Theorem `\ref{LLL}` (`lll_theorem`), the exact lattice determinant
(`gifpBasisMatrix_det`), and Howgrave-Graham's Theorem (`howgrave_graham`): whenever
`GIFPDetBound inst m s t k` holds with `1 ≤ k ≤ gifpDim m`, every one of the first `k`
LLL-reduced integer polynomials `lllGifpPoly` vanishes identically over `ℤ` at `inst.rootVec`. -/
theorem gifp_lll_vanishing_of_det_bound {n a g b₁ b₂ : ℕ} (inst : GIFPInstance n a g b₁ b₂)
    (hb : b₁ ≤ b₂) {m s t k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ gifpDim m)
    (hdet : GIFPDetBound inst m s t k) (r : Fin k) :
    MvPolynomial.eval inst.rootVec
      (lllGifpPoly inst.N₁ inst.N₂ (2 ^ (b₂ + g)) (2 ^ (b₂ - b₁))
        (2 ^ b₂) (2 ^ (n - a + 1 - b₁ - g)) (2 ^ a) (2 ^ (n - a + 1)) m s t
        ⟨r.val, lt_of_lt_of_le r.isLt hk⟩) = 0 := by
  let X : ℕ := 2 ^ b₂
  let Y : ℕ := 2 ^ (n - a + 1 - b₁ - g)
  let Z : ℕ := 2 ^ a
  let W : ℕ := 2 ^ (n - a + 1)
  let M : ℕ := 2 ^ (b₂ - b₁)
  let C : ℕ := 2 ^ (b₂ + g)
  let ω : ℕ := gifpDim m
  let B := gifpBasisMatrix inst.N₁ inst.N₂ C M X Y Z W m s t
  have hN₁ : 0 < inst.N₁ := inst.N₁_pos
  have hM : 0 < M := pow_pos (by norm_num) _
  have hX : 0 < X := pow_pos (by norm_num) _
  have hY : 0 < Y := pow_pos (by norm_num) _
  have hZ : 0 < Z := pow_pos (by norm_num) _
  have hW : 0 < W := pow_pos (by norm_num) _
  have hli := gifpBasisMatrix_linearIndependent (N₂ := inst.N₂) (C := C) (m := m) (s := s) (t := t)
    hN₁ hM hX hY hZ hW
  have hlll := lll_theorem B hli
  have hBdet : latticeDet (realRows B) =
      (X : ℝ) ^ expX m * (Y : ℝ) ^ expY m * (Z : ℝ) ^ expZ m s * (W : ℝ) ^ expW m s *
        (M : ℝ) ^ expM m * (inst.N₁ : ℝ) ^ expN m t :=
    gifpBasisMatrix_det hN₁ hM hX hY hZ hW
  have hD_ge_one : 1 ≤ latticeDet (realRows B) := by
    rw [hBdet]
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    have hZ1 : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
    have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hN1 : (1 : ℝ) ≤ (inst.N₁ : ℝ) := by exact_mod_cast hN₁
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hX1) (one_le_pow₀ hY1))
            (one_le_pow₀ hZ1))
          (one_le_pow₀ hW1))
        (one_le_pow₀ hM1))
      (one_le_pow₀ hN1)
  let Q : ℕ := M ^ m * inst.p₁ ^ t
  have hQ_pos : 0 < Q := Nat.mul_pos (pow_pos hM _) (pow_pos inst.hp₁.pos _)
  have hQ_cast : (Q : ℝ) = (M : ℝ) ^ m * (inst.p₁ : ℝ) ^ t := by
    simp [Q, M]
  let r' : Fin ω := ⟨r.val, lt_of_lt_of_le r.isLt hk⟩
  let d₀ : ℕ := ω + 1 - k
  let d : ℕ := ω - r.val
  have hd₀_pos : 0 < d₀ := by omega
  have hd₀_le_d : d₀ ≤ d := by have := r.isLt; omega
  have hd₀R : (0 : ℝ) < d₀ := Nat.cast_pos.mpr hd₀_pos
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le hd₀_pos hd₀_le_d)
  have hω_pos : (0 : ℝ) < ω := Nat.cast_pos.mpr (lt_of_lt_of_le hk1 hk)
  have hinv_le : (1 : ℝ) / (d : ℝ) ≤ (1 : ℝ) / (d₀ : ℝ) :=
    one_div_le_one_div_of_le hd₀R (Nat.cast_le.mpr hd₀_le_d)
  have hnorm_lll := hlll.2.2.2.2 r'
  have hstep1 : (2 : ℝ) ^ (((ω * (ω - 1) : ℕ) : ℝ) / (4 * (d : ℝ))) ≤
      (2 : ℝ) ^ (((ω * (ω - 1) : ℕ) : ℝ) / (4 * (d₀ : ℝ))) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h4 : (0 : ℝ) < 4 * (d₀ : ℝ) := by positivity
    have h4le : 4 * (d₀ : ℝ) ≤ 4 * (d : ℝ) := by
      have : (d₀ : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd₀_le_d
      linarith
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h4 h4le
  have hstep2 : latticeDet (realRows B) ^ ((1 : ℝ) / (d : ℝ)) ≤
      latticeDet (realRows B) ^ ((1 : ℝ) / (d₀ : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hD_ge_one hinv_le
  have hdet' : (2 : ℝ) ^ (((ω * (ω - 1) : ℕ) : ℝ) / 4) *
      (ω : ℝ) ^ ((d₀ : ℝ) / 2) * latticeDet (realRows B) < (Q : ℝ) ^ d₀ := by
    rw [hBdet, hQ_cast]
    simpa only [GIFPDetBound, ω, d₀, X, Y, Z, W, M, Nat.cast_pow, Nat.cast_ofNat] using hdet
  have hlt_root : (2 : ℝ) ^ (((ω * (ω - 1) : ℕ) : ℝ) / (4 * (d₀ : ℝ))) *
      Real.sqrt (ω : ℝ) * latticeDet (realRows B) ^ ((1 : ℝ) / (d₀ : ℝ)) < (Q : ℝ) := by
    have hpos_lhs : 0 ≤ (2 : ℝ) ^ (((ω * (ω - 1) : ℕ) : ℝ) / 4) *
        (ω : ℝ) ^ ((d₀ : ℝ) / 2) * latticeDet (realRows B) := by
      have := latticeDet_nonneg (realRows B)
      positivity
    have hr := Real.rpow_lt_rpow hpos_lhs hdet' (one_div_pos.mpr hd₀R)
    have hrhs : ((Q : ℝ) ^ d₀) ^ ((1 : ℝ) / (d₀ : ℝ)) = (Q : ℝ) := by
      rw [← Real.rpow_natCast (Q : ℝ) d₀, ← Real.rpow_mul (Nat.cast_nonneg Q)]
      have : (d₀ : ℝ) * ((1 : ℝ) / (d₀ : ℝ)) = 1 := by field_simp
      rw [this, Real.rpow_one]
    have hlhs : ((2 : ℝ) ^ (((ω * (ω - 1) : ℕ) : ℝ) / 4) *
        (ω : ℝ) ^ ((d₀ : ℝ) / 2) * latticeDet (realRows B)) ^ ((1 : ℝ) / (d₀ : ℝ)) =
        (2 : ℝ) ^ (((ω * (ω - 1) : ℕ) : ℝ) / (4 * (d₀ : ℝ))) *
          Real.sqrt (ω : ℝ) * latticeDet (realRows B) ^ ((1 : ℝ) / (d₀ : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (latticeDet_nonneg _),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hω_pos.le, Real.sqrt_eq_rpow]
      congr 1
      · congr 1
        · congr 1; field_simp
        · congr 1; field_simp
    rwa [hlhs, hrhs] at hr
  have hnorm_lt : ‖realRows (lll B) r'‖ < (Q : ℝ) / Real.sqrt (ω : ℝ) := by
    have hsqrt_pos : 0 < Real.sqrt (ω : ℝ) := Real.sqrt_pos.mpr hω_pos
    rw [lt_div_iff₀ hsqrt_pos]
    calc
      ‖realRows (lll B) r'‖ * Real.sqrt (ω : ℝ)
          ≤ ((2 : ℝ) ^ (((ω * (ω - 1) : ℕ) : ℝ) / (4 * (d : ℝ))) *
              latticeDet (realRows B) ^ ((1 : ℝ) / (d : ℝ))) * Real.sqrt (ω : ℝ) :=
            mul_le_mul_of_nonneg_right hnorm_lll hsqrt_pos.le
      _ ≤ ((2 : ℝ) ^ (((ω * (ω - 1) : ℕ) : ℝ) / (4 * (d₀ : ℝ))) *
              latticeDet (realRows B) ^ ((1 : ℝ) / (d₀ : ℝ))) * Real.sqrt (ω : ℝ) := by
            gcongr
      _ = (2 : ℝ) ^ (((ω * (ω - 1) : ℕ) : ℝ) / (4 * (d₀ : ℝ))) *
            Real.sqrt (ω : ℝ) * latticeDet (realRows B) ^ ((1 : ℝ) / (d₀ : ℝ)) := by ring
      _ < (Q : ℝ) := hlt_root
  have hpoly_norm : mvPolyNorm (scaleMvPoly (GIFPInstance.bounds n a g b₁ b₂)
      (lllGifpPoly inst.N₁ inst.N₂ C M X Y Z W m s t r')) < (Q : ℝ) / Real.sqrt (ω : ℝ) := by
    rw [lllGifpPoly_norm_eq_bounds]
    exact hnorm_lt
  have hmod : (Q : ℤ) ∣ MvPolynomial.eval inst.rootVec
      (lllGifpPoly inst.N₁ inst.N₂ C M X Y Z W m s t r') := by
    simpa only [Q, M, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      lllGifpPoly_eval_mod inst hb m s t r'
  exact howgrave_graham (lllGifpPoly inst.N₁ inst.N₂ C M X Y Z W m s t r') hQ_pos
    (lllGifpPoly_support_card_le _ _ _ _ _ _ _ _ _ _ _ r') inst.rootVec
    (GIFPInstance.bounds n a g b₁ b₂) (GIFPInstance.bounds_pos n a g b₁ b₂)
    (inst.root_bounds hb) hmod hpoly_norm

/-! ### Asymptotic Verification of `GIFPDetBound` (`main.tex:446-475`) -/

private theorem nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
    omega

/-- Asymptotic theorem (`main.tex:446-475`): for any `α, γ ≥ 0` with `α + γ ≤ 1` and
`γ > 4α(1 - √α)` and any `k ≥ 1`, there exist fixed lattice parameters `(m, s, t)` (independent
of `n`) and a threshold `n₀` such that `GIFPDetBound inst m s t k` holds for EVERY `n ≥ n₀` and
EVERY `GIFPInstance n a g b₁ b₂` with `b₁ ≤ b₂`, `|a - α n| ≤ 1`, and `|g - γ n| ≤ 1`. -/
theorem gifp_det_bound_asymptotic {α γ : ℝ} (hα0 : 0 ≤ α) (hγ0 : 0 ≤ γ)
    (hαγ : α + γ ≤ 1) (hbound : 4 * α * (1 - Real.sqrt α) < γ) {k : ℕ} (hk1 : 1 ≤ k) :
    ∃ m s t n₀ : ℕ, 1 ≤ m ∧ s ≤ m ∧ t ≤ m ∧ k ≤ gifpDim m ∧
      ∀ {n a g b₁ b₂ : ℕ} (inst : GIFPInstance n a g b₁ b₂),
        n₀ ≤ n → b₁ ≤ b₂ →
        |(a : ℝ) - α * (n : ℝ)| ≤ 1 → |(g : ℝ) - γ * (n : ℝ)| ≤ 1 →
        GIFPDetBound inst m s t k := by
  obtain ⟨m, s, t, hm1, hs, ht, hk, hneg⟩ :=
    exists_gifp_asymptotic_params hα0 hγ0 hαγ hbound k
  let ω : ℕ := gifpDim m
  let d₀ : ℕ := ω + 1 - k
  let C_const : ℝ :=
    ((ω * (ω - 1) : ℕ) : ℝ) / 4 + ((ω * d₀ : ℕ) : ℝ) / 2 +
    3 * (expY m : ℝ) + (expZ m s : ℝ) + 2 * (expW m s : ℝ) +
    2 * (t : ℝ) * (d₀ : ℝ) + ((k - 1 : ℕ) : ℝ) * (m : ℝ)
  have hc_pos : 0 < -gifpMainCoeff α γ k m s t := neg_pos.mpr hneg
  let n₀ : ℕ := max 1 (⌊C_const / (-gifpMainCoeff α γ k m s t)⌋₊ + 1)
  refine ⟨m, s, t, n₀, hm1, hs, ht, hk, fun {n a g b₁ b₂} inst hn hb ha hg => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hC_lt : gifpMainCoeff α γ k m s t * (n : ℝ) + C_const < 0 := by
    have hfl : C_const / (-gifpMainCoeff α γ k m s t) < (n : ℝ) := by
      have h1 : (⌊C_const / (-gifpMainCoeff α γ k m s t)⌋₊ + 1 : ℕ) ≤ n :=
        le_trans (le_max_right _ _) hn
      have h2 : C_const / (-gifpMainCoeff α γ k m s t) <
          (⌊C_const / (-gifpMainCoeff α γ k m s t)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : ((⌊C_const / (-gifpMainCoeff α γ k m s t)⌋₊ : ℝ) + 1) ≤ (n : ℝ) := by
        exact_mod_cast h1
      linarith
    have hmul := mul_lt_mul_of_pos_right hfl hc_pos
    rw [div_mul_cancel₀ _ hc_pos.ne'] at hmul
    linarith
  -- Upper bound LHS by a single power of 2
  have hω_le : (ω : ℝ) ≤ (2 : ℝ) ^ (ω : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast nat_le_two_pow ω
  have hω_rpow : (ω : ℝ) ^ ((d₀ : ℝ) / 2) ≤ (2 : ℝ) ^ (((ω * d₀ : ℕ) : ℝ) / 2) := by
    calc
      (ω : ℝ) ^ ((d₀ : ℝ) / 2) ≤ ((2 : ℝ) ^ (ω : ℝ)) ^ ((d₀ : ℝ) / 2) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hω_le (by positivity)
      _ = (2 : ℝ) ^ (((ω * d₀ : ℕ) : ℝ) / 2) := by
        rw [← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
  have hN₁_lt : (inst.N₁ : ℝ) ^ expN m t ≤ (2 : ℝ) ^ ((n * expN m t : ℕ) : ℝ) := by
    have h1 : (inst.N₁ : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast inst.N₁_lt.le
    calc
      (inst.N₁ : ℝ) ^ expN m t ≤ ((2 : ℝ) ^ n) ^ expN m t :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _
      _ = (2 : ℝ) ^ ((n * expN m t : ℕ) : ℝ) := by rw [← pow_mul, Real.rpow_natCast]
  have hp₁_gt : (2 : ℝ) ^ ((((b₂ - b₁ : ℕ) : ℝ) * (m : ℝ) +
      ((n : ℝ) - (a : ℝ) - 1) * (t : ℝ)) * (d₀ : ℝ)) ≤
      ((2 ^ (b₂ - b₁) : ℝ) ^ m * (inst.p₁ : ℝ) ^ t) ^ d₀ := by
    have hp1 : (2 : ℝ) ^ ((n : ℝ) - (a : ℝ) - 1) ≤ (inst.p₁ : ℝ) :=
      (inst.two_rpow_lt_p₁ hn1).le
    have hpt : (2 : ℝ) ^ (((n : ℝ) - (a : ℝ) - 1) * (t : ℝ)) ≤ (inst.p₁ : ℝ) ^ t := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) hp1 t
    have hMm : (2 : ℝ) ^ (((b₂ - b₁ : ℕ) : ℝ) * (m : ℝ)) = (2 ^ (b₂ - b₁) : ℝ) ^ m := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
    have hbase : (2 : ℝ) ^ (((b₂ - b₁ : ℕ) : ℝ) * (m : ℝ) +
        ((n : ℝ) - (a : ℝ) - 1) * (t : ℝ)) ≤ (2 ^ (b₂ - b₁) : ℝ) ^ m * (inst.p₁ : ℝ) ^ t := by
      rw [Real.rpow_add (by norm_num), hMm]
      exact mul_le_mul_of_nonneg_left hpt (by positivity)
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hbase d₀
  let E_lhs : ℝ :=
    ((ω * (ω - 1) : ℕ) : ℝ) / 4 + ((ω * d₀ : ℕ) : ℝ) / 2 +
    (b₂ : ℝ) * (expX m : ℝ) + ((n - a + 1 - b₁ - g : ℕ) : ℝ) * (expY m : ℝ) +
    (a : ℝ) * (expZ m s : ℝ) + ((n - a + 1 : ℕ) : ℝ) * (expW m s : ℝ) +
    ((b₂ - b₁ : ℕ) : ℝ) * (expM m : ℝ) + (n : ℝ) * (expN m t : ℝ)
  let E_rhs : ℝ :=
    (((b₂ - b₁ : ℕ) : ℝ) * (m : ℝ) + ((n : ℝ) - (a : ℝ) - 1) * (t : ℝ)) * (d₀ : ℝ)
  have hLHS_le : (2 : ℝ) ^ (((ω * (ω - 1) : ℕ) : ℝ) / 4) * (ω : ℝ) ^ ((d₀ : ℝ) / 2) *
      ((2 ^ b₂ : ℝ) ^ expX m * (2 ^ (n - a + 1 - b₁ - g) : ℝ) ^ expY m *
        (2 ^ a : ℝ) ^ expZ m s * (2 ^ (n - a + 1) : ℝ) ^ expW m s *
        (2 ^ (b₂ - b₁) : ℝ) ^ expM m * (inst.N₁ : ℝ) ^ expN m t) ≤ (2 : ℝ) ^ E_lhs := by
    have h2pow : ∀ (u v : ℕ), (2 ^ u : ℝ) ^ v = (2 : ℝ) ^ ((u : ℝ) * (v : ℝ)) := fun u v => by
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
    calc
      (2 : ℝ) ^ (((ω * (ω - 1) : ℕ) : ℝ) / 4) * (ω : ℝ) ^ ((d₀ : ℝ) / 2) *
          ((2 ^ b₂ : ℝ) ^ expX m * (2 ^ (n - a + 1 - b₁ - g) : ℝ) ^ expY m *
            (2 ^ a : ℝ) ^ expZ m s * (2 ^ (n - a + 1) : ℝ) ^ expW m s *
            (2 ^ (b₂ - b₁) : ℝ) ^ expM m * (inst.N₁ : ℝ) ^ expN m t)
          ≤ (2 : ℝ) ^ (((ω * (ω - 1) : ℕ) : ℝ) / 4) * (2 : ℝ) ^ (((ω * d₀ : ℕ) : ℝ) / 2) *
              ((2 ^ b₂ : ℝ) ^ expX m * (2 ^ (n - a + 1 - b₁ - g) : ℝ) ^ expY m *
                (2 ^ a : ℝ) ^ expZ m s * (2 ^ (n - a + 1) : ℝ) ^ expW m s *
                (2 ^ (b₂ - b₁) : ℝ) ^ expM m * (2 : ℝ) ^ ((n * expN m t : ℕ) : ℝ)) := by
            gcongr
      _ = (2 : ℝ) ^ E_lhs := by
            simp only [E_lhs, h2pow, Nat.cast_mul]
            repeat rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
  have hE_lt : E_lhs < E_rhs := by
    have ha_abs := abs_le.mp ha
    have hg_abs := abs_le.mp hg
    have hcast_L : ((n - a + 1 : ℕ) : ℝ) = (n : ℝ) - (a : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub inst.ha_le, Nat.cast_one]
    have hcast_Y : ((n - a + 1 - b₁ - g : ℕ) : ℝ) = (n : ℝ) - (a : ℝ) + 1 - (b₁ : ℝ) - (g : ℝ) := by
      have h1 : b₁ + g ≤ n - a + 1 := inst.hb₁_le
      have h2 : b₁ ≤ n - a + 1 := by omega
      have h3 : g ≤ n - a + 1 - b₁ := by omega
      rw [Nat.cast_sub h3, Nat.cast_sub h2, hcast_L]
    have hcast_b : ((b₂ - b₁ : ℕ) : ℝ) = (b₂ : ℝ) - (b₁ : ℝ) := Nat.cast_sub hb
    have hcast_d0 : (d₀ : ℝ) = (ω : ℝ) + 1 - (k : ℝ) := by
      have h1 : k ≤ ω + 1 := by omega
      rw [show d₀ = ω + 1 - k from rfl, Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]
    have hcast_k1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    have hxy : (expY m : ℝ) = (expX m : ℝ) := congrArg Nat.cast (expY_eq_expX m)
    have hxm : (expX m : ℝ) + (expM m : ℝ) = (m : ℝ) * (ω : ℝ) := by
      exact_mod_cast expX_add_expM m
    have hbdiff_le : (b₂ : ℝ) - (b₁ : ℝ) ≤ (n : ℝ) + 1 := by
      have h1 : b₂ ≤ n + 1 := by
        have := inst.hb₂_le
        omega
      have h2 : (b₂ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast h1
      linarith [Nat.cast_nonneg (α := ℝ) b₁]
    have hdiff_le : E_lhs - E_rhs ≤ gifpMainCoeff α γ k m s t * (n : ℝ) + C_const := by
      have hcancel : (b₂ : ℝ) * (expX m : ℝ) - (b₁ : ℝ) * (expY m : ℝ) +
          ((b₂ : ℝ) - (b₁ : ℝ)) * (expM m : ℝ) -
          ((b₂ : ℝ) - (b₁ : ℝ)) * (m : ℝ) * ((ω : ℝ) + 1 - (k : ℝ)) =
          ((k - 1 : ℕ) : ℝ) * (m : ℝ) * ((b₂ : ℝ) - (b₁ : ℝ)) := by
        rw [hxy, hcast_k1]
        linear_combination ((b₂ : ℝ) - (b₁ : ℝ)) * hxm
      have hterm_b : ((k - 1 : ℕ) : ℝ) * (m : ℝ) * ((b₂ : ℝ) - (b₁ : ℝ)) ≤
          ((k - 1 : ℕ) : ℝ) * (m : ℝ) * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hbdiff_le (by positivity)
      have hterm_Y : ((n : ℝ) - (a : ℝ) + 1 - (g : ℝ)) * (expY m : ℝ) ≤
          ((1 - α - γ) * (n : ℝ) + 3) * (expY m : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        linarith [ha_abs.1, hg_abs.1]
      have hterm_Z : (a : ℝ) * (expZ m s : ℝ) ≤ (α * (n : ℝ) + 1) * (expZ m s : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        linarith [ha_abs.2]
      have hterm_W : ((n : ℝ) - (a : ℝ) + 1) * (expW m s : ℝ) ≤
          ((1 - α) * (n : ℝ) + 2) * (expW m s : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        linarith [ha_abs.1]
      have hterm_p1 : -(((n : ℝ) - (a : ℝ) - 1) * (t : ℝ) * (d₀ : ℝ)) ≤
          -(((1 - α) * (n : ℝ) - 2) * (t : ℝ) * (d₀ : ℝ)) := by
        have htd : 0 ≤ (t : ℝ) * (d₀ : ℝ) := by positivity
        have hlin : (1 - α) * (n : ℝ) - 2 ≤ (n : ℝ) - (a : ℝ) - 1 := by linarith [ha_abs.2]
        have hmul : ((1 - α) * (n : ℝ) - 2) * ((t : ℝ) * (d₀ : ℝ)) ≤
            ((n : ℝ) - (a : ℝ) - 1) * ((t : ℝ) * (d₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right hlin htd
        linarith only [hmul]
      rw [gifpMainCoeff_mul]
      simp only [E_lhs, E_rhs, C_const]
      rw [hcast_Y, hcast_L, hcast_b]
      have hrewrite :
          (((ω * (ω - 1) : ℕ) : ℝ) / 4 + ((ω * d₀ : ℕ) : ℝ) / 2 +
            (b₂ : ℝ) * (expX m : ℝ) +
            ((n : ℝ) - (a : ℝ) + 1 - (b₁ : ℝ) - (g : ℝ)) * (expY m : ℝ) +
            (a : ℝ) * (expZ m s : ℝ) + ((n : ℝ) - (a : ℝ) + 1) * (expW m s : ℝ) +
            ((b₂ : ℝ) - (b₁ : ℝ)) * (expM m : ℝ) + (n : ℝ) * (expN m t : ℝ)) -
          (((b₂ : ℝ) - (b₁ : ℝ)) * (m : ℝ) + ((n : ℝ) - (a : ℝ) - 1) * (t : ℝ)) * (d₀ : ℝ) =
          ((ω * (ω - 1) : ℕ) : ℝ) / 4 + ((ω * d₀ : ℕ) : ℝ) / 2 +
          ((b₂ : ℝ) * (expX m : ℝ) - (b₁ : ℝ) * (expY m : ℝ) +
            ((b₂ : ℝ) - (b₁ : ℝ)) * (expM m : ℝ) -
            ((b₂ : ℝ) - (b₁ : ℝ)) * (m : ℝ) * ((ω : ℝ) + 1 - (k : ℝ))) +
          ((n : ℝ) - (a : ℝ) + 1 - (g : ℝ)) * (expY m : ℝ) +
          (a : ℝ) * (expZ m s : ℝ) + ((n : ℝ) - (a : ℝ) + 1) * (expW m s : ℝ) +
          (n : ℝ) * (expN m t : ℝ) - ((n : ℝ) - (a : ℝ) - 1) * (t : ℝ) * (d₀ : ℝ) := by
        rw [← hcast_d0]; ring
      rw [hrewrite, hcancel]
      have hd0_eq : ((ω : ℝ) + 1 - (k : ℝ)) = (d₀ : ℝ) := hcast_d0.symm
      rw [show (gifpDim m : ℝ) + 1 - (k : ℝ) = (d₀ : ℝ) from hd0_eq]
      have hrhs_expand :
          ((1 - α - γ) * (n : ℝ) * (expY m : ℝ) + α * (n : ℝ) * (expZ m s : ℝ) +
            (1 - α) * (n : ℝ) * (expW m s : ℝ) + (n : ℝ) * (expN m t : ℝ) -
            (1 - α) * (n : ℝ) * (t : ℝ) * (d₀ : ℝ) +
            ((k - 1 : ℕ) : ℝ) * (m : ℝ) * (n : ℝ)) +
          (((ω * (ω - 1) : ℕ) : ℝ) / 4 + ((ω * d₀ : ℕ) : ℝ) / 2 +
            3 * (expY m : ℝ) + (expZ m s : ℝ) + 2 * (expW m s : ℝ) +
            2 * (t : ℝ) * (d₀ : ℝ) + ((k - 1 : ℕ) : ℝ) * (m : ℝ)) =
          ((ω * (ω - 1) : ℕ) : ℝ) / 4 + ((ω * d₀ : ℕ) : ℝ) / 2 +
          ((k - 1 : ℕ) : ℝ) * (m : ℝ) * ((n : ℝ) + 1) +
          ((1 - α - γ) * (n : ℝ) + 3) * (expY m : ℝ) +
          (α * (n : ℝ) + 1) * (expZ m s : ℝ) +
          ((1 - α) * (n : ℝ) + 2) * (expW m s : ℝ) +
          (n : ℝ) * (expN m t : ℝ) +
          -(((1 - α) * (n : ℝ) - 2) * (t : ℝ) * (d₀ : ℝ)) := by ring
      rw [hrhs_expand]
      linarith only [hterm_b, hterm_Y, hterm_Z, hterm_W, hterm_p1]
    linarith only [hdiff_le, hC_lt]
  rw [GIFPDetBound]
  calc
    (2 : ℝ) ^ (((gifpDim m * (gifpDim m - 1) : ℕ) : ℝ) / 4) *
        (gifpDim m : ℝ) ^ (((gifpDim m + 1 - k : ℕ) : ℝ) / 2) *
        ((2 ^ b₂ : ℝ) ^ expX m * (2 ^ (n - a + 1 - b₁ - g) : ℝ) ^ expY m *
          (2 ^ a : ℝ) ^ expZ m s * (2 ^ (n - a + 1) : ℝ) ^ expW m s *
          (2 ^ (b₂ - b₁) : ℝ) ^ expM m * (inst.N₁ : ℝ) ^ expN m t)
        ≤ (2 : ℝ) ^ E_lhs := hLHS_le
    _ < (2 : ℝ) ^ E_rhs := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hE_lt
    _ ≤ ((2 ^ (b₂ - b₁) : ℝ) ^ m * (inst.p₁ : ℝ) ^ t) ^ d₀ := hp₁_gt

/-! ### Explicit Linear-in-`n` LLL Round Bound for Fixed `(m, s, t)` -/

/-- Explicit linear-in-`n` LLL potential, swap-count, and round-complexity bound for fixed
`(m, s, t)` (`main.tex:218, 289, 301`): there exist constants `C_swap, D_swap, C_lll, D_lll`
depending only on `(m, s, t)` such that for every `GIFPInstance n a g b₁ b₂`, letting `B` be the
GIFP basis matrix:
1. `potential (realRows B) < ((3 / 4 : ℚ) : ℝ)⁻¹ ^ (C_swap * n + D_swap)`;
2. running `lllLoop (3 / 4)` for `C_lll * n + D_lll = O(n)` rounds yields a `3/4`-reduced,
   linearly independent basis spanning the exact same integer lattice as `B`. -/
theorem gifp_lll_round_bound (m s t : ℕ) (hs : s ≤ m) (ht : t ≤ m) :
    ∃ C_swap D_swap C_lll D_lll : ℕ,
      ∀ {n a g b₁ b₂ : ℕ} (inst : GIFPInstance n a g b₁ b₂),
        let B := gifpBasisMatrix inst.N₁ inst.N₂ (2 ^ (b₂ + g)) (2 ^ (b₂ - b₁))
          (2 ^ b₂) (2 ^ (n - a + 1 - b₁ - g)) (2 ^ a) (2 ^ (n - a + 1)) m s t
        let B_red := lllLoop (3 / 4) (C_lll * n + D_lll) B 0
        potential (realRows B) < ((3 / 4 : ℚ) : ℝ)⁻¹ ^ (C_swap * n + D_swap) ∧
        IsReduced (3 / 4 : ℝ) (realRows B_red) ∧
        LinearIndependent ℝ (realRows B_red) ∧
        Submodule.span ℤ (Set.range (rows B_red)) = Submodule.span ℤ (Set.range (rows B)) := by
  let ω := gifpDim m
  let K := ω * (ω - 1) / 2
  let C_swap := 3 * K * (16 * m)
  let D_swap := 3 * K * (18 * m + ω) + 1
  let C_lll := 2 * C_swap
  let D_lll := ω + 2 * D_swap
  refine ⟨C_swap, D_swap, C_lll, D_lll, fun {n a g b₁ b₂} inst => ?_⟩
  dsimp only
  let B := gifpBasisMatrix inst.N₁ inst.N₂ (2 ^ (b₂ + g)) (2 ^ (b₂ - b₁))
    (2 ^ b₂) (2 ^ (n - a + 1 - b₁ - g)) (2 ^ a) (2 ^ (n - a + 1)) m s t
  have hentry : ∀ r c : Fin ω, (rows B r c).natAbs ≤ 2 ^ (8 * m * n + 9 * m) :=
    fun r c => rows_gifpBasisMatrix_natAbs_le inst hs ht r c
  have hrow_sq : ∀ r : Fin ω,
      ‖realRows B r‖ ^ 2 ≤ (2 : ℝ) ^ (16 * m * n + 18 * m + ω) := by
    intro r
    rw [norm_sq_realRows, dotProduct]
    have hpt : ∀ c : Fin ω, rows B r c * rows B r c ≤
        (((2 ^ (8 * m * n + 9 * m)) ^ 2 : ℕ) : ℤ) := by
      intro c
      have h := hentry r c
      have hsq : rows B r c * rows B r c = ((rows B r c).natAbs : ℤ) ^ 2 := by
        rw [← sq, Int.natAbs_sq]
      rw [hsq]
      exact_mod_cast Nat.pow_le_pow_left h 2
    have hsum_int : (∑ c : Fin ω, rows B r c * rows B r c) ≤
        ((ω * (2 ^ (8 * m * n + 9 * m)) ^ 2 : ℕ) : ℤ) := by
      calc
        ∑ c : Fin ω, rows B r c * rows B r c
            ≤ ∑ _c : Fin ω, (((2 ^ (8 * m * n + 9 * m)) ^ 2 : ℕ) : ℤ) :=
              Finset.sum_le_sum fun c _ => hpt c
        _ = ((ω * (2 ^ (8 * m * n + 9 * m)) ^ 2 : ℕ) : ℤ) := by simp [ω]
    have hnat : ω * (2 ^ (8 * m * n + 9 * m)) ^ 2 ≤ 2 ^ (16 * m * n + 18 * m + ω) := by
      have hω := nat_le_two_pow ω
      calc
        ω * (2 ^ (8 * m * n + 9 * m)) ^ 2
            ≤ 2 ^ ω * 2 ^ (16 * m * n + 18 * m) := by
              rw [← pow_mul, show (8 * m * n + 9 * m) * 2 = 16 * m * n + 18 * m by ring]
              exact Nat.mul_le_mul_right _ hω
        _ = 2 ^ (16 * m * n + 18 * m + ω) := by rw [← pow_add]; congr 1; ring
    have hreal : ((∑ c : Fin ω, rows B r c * rows B r c : ℤ) : ℝ) ≤
        ((2 ^ (16 * m * n + 18 * m + ω) : ℕ) : ℝ) := by
      exact_mod_cast hsum_int.trans (Nat.cast_le.mpr hnat)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hreal
  have h2le : (2 : ℝ) ≤ (((3 / 4 : ℚ) : ℝ)⁻¹) ^ 3 := by norm_num
  have hgt : (1 : ℝ) < ((3 / 4 : ℚ) : ℝ)⁻¹ := by norm_num
  have hpot : potential (realRows B) < ((3 / 4 : ℚ) : ℝ)⁻¹ ^ (C_swap * n + D_swap) := by
    have hexp : 3 * ((16 * m * n + 18 * m + ω) * K) + 1 = C_swap * n + D_swap := by
      dsimp only [C_swap, D_swap]; ring
    calc
      potential (realRows B)
          ≤ ((2 : ℝ) ^ (16 * m * n + 18 * m + ω)) ^ K := potential_le hrow_sq
      _ = (2 : ℝ) ^ ((16 * m * n + 18 * m + ω) * K) := (pow_mul _ _ _).symm
      _ ≤ ((((3 / 4 : ℚ) : ℝ)⁻¹) ^ 3) ^ ((16 * m * n + 18 * m + ω) * K) :=
            pow_le_pow_left₀ (by norm_num) h2le _
      _ = (((3 / 4 : ℚ) : ℝ)⁻¹) ^ (3 * ((16 * m * n + 18 * m + ω) * K)) := (pow_mul _ _ _).symm
      _ < (((3 / 4 : ℚ) : ℝ)⁻¹) ^ (3 * ((16 * m * n + 18 * m + ω) * K) + 1) :=
            pow_lt_pow_right₀ hgt (Nat.lt_succ_self _)
      _ = (((3 / 4 : ℚ) : ℝ)⁻¹) ^ (C_swap * n + D_swap) := by rw [hexp]
  have hli : LinearIndependent ℝ (realRows B) :=
    gifpBasisMatrix_linearIndependent inst.N₁_pos (pow_pos (by norm_num) _)
      (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
      (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
  have hfuel : ω - 0 + 2 * (C_swap * n + D_swap) ≤ C_lll * n + D_lll := by
    dsimp only [C_lll, D_lll]
    rw [Nat.sub_zero, mul_add, ← mul_assoc]
    omega
  have hspec := lllLoop_spec (δ := 3 / 4) (by norm_num) (C_lll * n + D_lll) B 0
    (C_swap * n + D_swap) hli (PrefixReduced.zero _ _) hpot hfuel
  have hq : ((3 / 4 : ℚ) : ℝ) = (3 / 4 : ℝ) := by norm_num
  rw [hq] at hspec
  exact ⟨hpot, hspec.1, hspec.2, span_lllLoop _ _ _ _⟩

/-! ### Factor Recovery and Complete GIFP Algorithms (`main.tex:301, 476-486`) -/

/-- Exact arithmetic factor recovery from a root `(x₀, y₀, z₀, w₀)` (`main.tex:476-485`):
`q₂ = z₀`, `p₂ = N₂ / q₂`, `p₁ = (p₂ + x₀ + y₀ 2^{b₂ + g}) / 2^{b₂ - b₁}`, `q₁ = N₁ / p₁`. -/
def recoverFactors (N₁ N₂ b₁ b₂ g : ℕ) (r : Fin 4 → ℤ) : ℕ × ℕ × ℕ × ℕ :=
  let q₂ := (r 2).toNat
  let p₂ := N₂ / q₂
  let p₁ := ((p₂ : ℤ) + r 0 + r 1 * (2 : ℤ) ^ (b₂ + g)).toNat / 2 ^ (b₂ - b₁)
  let q₁ := N₁ / p₁
  (p₁, q₁, p₂, q₂)

/-- `recoverFactors` applied to `inst.rootVec` recovers the exact prime factors `(p₁, q₁, p₂, q₂)`
(`main.tex:476-485`). -/
theorem recoverFactors_correct {n a g b₁ b₂ : ℕ} (inst : GIFPInstance n a g b₁ b₂)
    (hb : b₁ ≤ b₂) :
    recoverFactors inst.N₁ inst.N₂ b₁ b₂ g inst.rootVec =
      (inst.p₁, inst.q₁, inst.p₂, inst.q₂) := by
  have hq2 : (inst.rootVec 2).toNat = inst.q₂ := by
    rw [inst.rootVec_two, Int.toNat_natCast]
  have hp2 : inst.N₂ / inst.q₂ = inst.p₂ := inst.N₂_div_q₂
  have hkey := inst.key_identity hb
  have hnum : ((inst.p₂ : ℤ) + inst.rootVec 0 + inst.rootVec 1 * (2 : ℤ) ^ (b₂ + g)).toNat =
      2 ^ (b₂ - b₁) * inst.p₁ := by
    rw [← hkey]
    have hcast : (2 : ℤ) ^ (b₂ - b₁) * (inst.p₁ : ℤ) = ((2 ^ (b₂ - b₁) * inst.p₁ : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hcast, Int.toNat_natCast]
  have hp1 : (2 ^ (b₂ - b₁) * inst.p₁) / 2 ^ (b₂ - b₁) = inst.p₁ :=
    Nat.mul_div_cancel_left inst.p₁ (pow_pos (by norm_num) _)
  have hq1 : inst.N₁ / inst.p₁ = inst.q₁ := inst.N₁_div_p₁
  simp only [recoverFactors, hq2, hp2, hnum, hp1, hq1]

/-- Boolean verification of a candidate factorization `(p₁', q₁', p₂', q₂')` of `(N₁, N₂)`. -/
def verifyFactorization (N₁ N₂ : ℕ) (f : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (1 < f.1 ∧ 1 < f.2.1 ∧ f.1 * f.2.1 = N₁ ∧
    1 < f.2.2.1 ∧ 1 < f.2.2.2 ∧ f.2.2.1 * f.2.2.2 = N₂)

/-- Equivalence between `verifyFactorization` and `IsFactorization`. -/
theorem verifyFactorization_eq_true_iff (N₁ N₂ : ℕ) (f : ℕ × ℕ × ℕ × ℕ) :
    verifyFactorization N₁ N₂ f = true ↔
      IsFactorization N₁ N₂ f.1 f.2.1 f.2.2.1 f.2.2.2 := by
  rw [verifyFactorization, decide_eq_true_eq, isFactorization_iff]

/-- The 4-polynomial reduced system extracted from the first `4` rows of `lll (gifpBasisMatrix ...)`
for known shared-bit offsets `b₁ ≤ b₂`. -/
noncomputable def gifpReducedSystem (N₁ N₂ n a g b₁ b₂ m s t : ℕ) (hm4 : 4 ≤ gifpDim m) :
    Fin 4 → MvPolynomial (Fin 4) ℤ :=
  fun r =>
    lllGifpPoly N₁ N₂ (2 ^ (b₂ + g)) (2 ^ (b₂ - b₁))
      (2 ^ b₂) (2 ^ (n - a + 1 - b₁ - g)) (2 ^ a) (2 ^ (n - a + 1)) m s t
      ⟨r.val, lt_of_lt_of_le r.isLt hm4⟩

/-- GIFP solver for known shared-bit positions `b₁ ≤ b₂` (`main.tex:303-485`), parameterized by a
root-enumeration procedure `findRoots` representing Gröbner basis / resultant extraction under
Assumption `\ref{assu::solution}`. -/
noncomputable def solveGIFPKnown
    (findRoots : (Fin 4 → MvPolynomial (Fin 4) ℤ) → List (Fin 4 → ℤ))
    (N₁ N₂ n a g b₁ b₂ m s t : ℕ) (hm4 : 4 ≤ gifpDim m) :
    Option (ℕ × ℕ × ℕ × ℕ) :=
  let sys := gifpReducedSystem N₁ N₂ n a g b₁ b₂ m s t hm4
  ((findRoots sys).map (recoverFactors N₁ N₂ b₁ b₂ g)).find? (verifyFactorization N₁ N₂)

/-- Every `some` output of `solveGIFPKnown` is a verified nontrivial factorization of `(N₁, N₂)`. -/
theorem solveGIFPKnown_sound
    (findRoots : (Fin 4 → MvPolynomial (Fin 4) ℤ) → List (Fin 4 → ℤ))
    {N₁ N₂ n a g b₁ b₂ m s t : ℕ} (hm4 : 4 ≤ gifpDim m) {f : ℕ × ℕ × ℕ × ℕ}
    (hres : solveGIFPKnown findRoots N₁ N₂ n a g b₁ b₂ m s t hm4 = some f) :
    IsFactorization N₁ N₂ f.1 f.2.1 f.2.2.1 f.2.2.2 := by
  rw [solveGIFPKnown] at hres
  exact (verifyFactorization_eq_true_iff N₁ N₂ f).mp (List.find?_some hres)

/-- All candidate offset pairs `(b₁, b₂)` with `0 ≤ b₁ ≤ b₂ ≤ n` (`main.tex:301`). -/
def candidateOffsets (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (n + 1)).flatMap fun b₁ =>
    (List.range (n + 1 - b₁)).map fun d => (b₁, b₁ + d)

private theorem list_sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    (List.map f (List.range n)).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

/-- Exact count of candidate offset pairs: `2 * (candidateOffsets n).length = (n + 1) * (n + 2)`
(`O(n²)` traversal, `main.tex:301`). -/
theorem two_mul_length_candidateOffsets (n : ℕ) :
    2 * (candidateOffsets n).length = (n + 1) * (n + 2) := by
  rw [candidateOffsets, List.length_flatMap]
  simp only [List.length_map, List.length_range]
  have hsum : (List.map (fun b₁ => n + 1 - b₁) (List.range (n + 1))).sum =
      ∑ i ∈ Finset.range (n + 1), (n - i + 1) := by
    rw [list_sum_map_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    omega
  rw [hsum]
  have hdim := sum_one_eq_gifpDim n
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hdim
  rw [hdim, two_mul_gifpDim]

/-- Completeness of `candidateOffsets`: every pair `(b₁, b₂)` with `b₁ ≤ b₂ ≤ n` appears in
`candidateOffsets n`. -/
theorem mem_candidateOffsets {n b₁ b₂ : ℕ} (h12 : b₁ ≤ b₂) (h2 : b₂ ≤ n) :
    (b₁, b₂) ∈ candidateOffsets n := by
  rw [candidateOffsets, List.mem_flatMap]
  refine ⟨b₁, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_map]
  exact ⟨b₂ - b₁, List.mem_range.mpr (by omega), by simp [Nat.add_sub_of_le h12]⟩

/-- Full GIFP solver for unknown shared-bit positions `(b₁, b₂)` (`main.tex:301, 288-300`),
traversing all `(n + 1)(n + 2) / 2` pairs `0 ≤ b₁ ≤ b₂ ≤ n` in both orderings `(N₁, N₂)` and
`(N₂, N₁)` (at most `(n + 1)(n + 2)` calls to `solveGIFPKnown`). -/
noncomputable def solveGIFP
    (findRoots : (Fin 4 → MvPolynomial (Fin 4) ℤ) → List (Fin 4 → ℤ))
    (N₁ N₂ n a g m s t : ℕ) (hm4 : 4 ≤ gifpDim m) :
    Option (ℕ × ℕ × ℕ × ℕ) :=
  (candidateOffsets n).findSome? fun p =>
    match solveGIFPKnown findRoots N₁ N₂ n a g p.1 p.2 m s t hm4 with
    | some f => some f
    | none =>
      match solveGIFPKnown findRoots N₂ N₁ n a g p.1 p.2 m s t hm4 with
      | some f => some (f.2.2.1, f.2.2.2, f.1, f.2.1)
      | none => none

/-- Canonical (noncomputable) root-enumeration procedure witnessing that the specification on
`findRoots` in `gifp_main_theorem_known` and `gifp_main_theorem` is non-vacuously inhabited
whenever `CoppersmithAssumption` holds. -/
noncomputable def canonicalRootFinder (sys : Fin 4 → MvPolynomial (Fin 4) ℤ) :
    List (Fin 4 → ℤ) := by
  classical
  exact if h : CoppersmithAssumption sys then h.2.toFinset.toList else []

/-- `canonicalRootFinder` enumerates every common integer root of any system satisfying
`CoppersmithAssumption`. -/
theorem canonicalRootFinder_complete (sys : Fin 4 → MvPolynomial (Fin 4) ℤ)
    (hca : CoppersmithAssumption sys) (r : Fin 4 → ℤ)
    (hr : ∀ i : Fin 4, MvPolynomial.eval r (sys i) = 0) :
    r ∈ canonicalRootFinder sys := by
  classical
  simp only [canonicalRootFinder, hca, ↓reduceDIte, Finset.mem_toList, Set.Finite.mem_toFinset]
  exact hr

private theorem list_findSome?_isSome_of_mem {α β : Type*} {l : List α} {f : α → Option β}
    {a : α} (ha : a ∈ l) (hfa : (f a).isSome) : (l.findSome? f).isSome := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.findSome?_cons]
    cases hx : f x with
    | some y => simp
    | none =>
      rcases List.mem_cons.mp ha with rfl | hxs
      · simp [hx] at hfa
      · exact ih hxs

private theorem list_mem_of_findSome?_eq_some {α β : Type*} {l : List α} {f : α → Option β}
    {b : β} (h : l.findSome? f = some b) : ∃ a ∈ l, f a = some b := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.findSome?_cons] at h
    cases hx : f x with
    | some y =>
      rw [hx] at h
      cases h
      exact ⟨x, List.mem_cons_self, hx⟩
    | none =>
      rw [hx] at h
      obtain ⟨a, ha, hfa⟩ := ih h
      exact ⟨a, List.mem_cons_of_mem x ha, hfa⟩

/-- Main Theorem of Section 3.2 — known positions (`main.tex:288-486`):
For any `α, γ ≥ 0` with `α + γ ≤ 1` and `γ > 4α(1 - √α)`, there exist fixed lattice parameters
`(m, s, t)` (with `4 ≤ gifpDim m`), threshold `n₀`, and LLL complexity constants
`C_swap, D_swap, C_lll, D_lll` such that for every `n ≥ n₀` and every `GIFPInstance n a g b₁ b₂`
with `b₁ ≤ b₂`, `|a - α n| ≤ 1`, and `|g - γ n| ≤ 1`:
1. All `4` LLL-reduced polynomials vanish unconditionally over `ℤ` at `inst.rootVec`;
2. `potential (realRows B) < (4 / 3) ^ (C_swap * n + D_swap)` and `lllLoop (3 / 4)` terminates in
   at most `C_lll * n + D_lll = O(n)` rounds with a `3/4`-reduced basis spanning the same lattice;
3. Whenever the reduced 4-polynomial system satisfies Assumption `\ref{assu::solution}` and
   `findRoots` enumerates the finite common integer root set of systems satisfying Assumption
   `\ref{assu::solution}`, `solveGIFPKnown` outputs a verified nontrivial factorization of
   `(N₁, N₂)`. -/
theorem gifp_main_theorem_known {α γ : ℝ} (hα0 : 0 ≤ α) (hγ0 : 0 ≤ γ)
    (hαγ : α + γ ≤ 1) (hbound : 4 * α * (1 - Real.sqrt α) < γ) :
    ∃ (m s t n₀ C_swap D_swap C_lll D_lll : ℕ) (hm4 : 4 ≤ gifpDim m),
      1 ≤ m ∧ s ≤ m ∧ t ≤ m ∧
      ∀ {n a g b₁ b₂ : ℕ} (inst : GIFPInstance n a g b₁ b₂),
        n₀ ≤ n → b₁ ≤ b₂ →
        |(a : ℝ) - α * (n : ℝ)| ≤ 1 → |(g : ℝ) - γ * (n : ℝ)| ≤ 1 →
        let sys := gifpReducedSystem inst.N₁ inst.N₂ n a g b₁ b₂ m s t hm4
        let B := gifpBasisMatrix inst.N₁ inst.N₂ (2 ^ (b₂ + g)) (2 ^ (b₂ - b₁))
          (2 ^ b₂) (2 ^ (n - a + 1 - b₁ - g)) (2 ^ a) (2 ^ (n - a + 1)) m s t
        let B_red := lllLoop (3 / 4) (C_lll * n + D_lll) B 0
        (∀ r : Fin 4, MvPolynomial.eval inst.rootVec (sys r) = 0) ∧
        (potential (realRows B) < ((3 / 4 : ℚ) : ℝ)⁻¹ ^ (C_swap * n + D_swap) ∧
          IsReduced (3 / 4 : ℝ) (realRows B_red) ∧
          LinearIndependent ℝ (realRows B_red) ∧
          Submodule.span ℤ (Set.range (rows B_red)) = Submodule.span ℤ (Set.range (rows B))) ∧
        ∀ (findRoots : (Fin 4 → MvPolynomial (Fin 4) ℤ) → List (Fin 4 → ℤ)),
          (CoppersmithAssumption sys →
            ∀ r : Fin 4 → ℤ, (∀ i : Fin 4, MvPolynomial.eval r (sys i) = 0) → r ∈ findRoots sys) →
          CoppersmithAssumption sys →
          ∃ f, solveGIFPKnown findRoots inst.N₁ inst.N₂ n a g b₁ b₂ m s t hm4 = some f ∧
            IsFactorization inst.N₁ inst.N₂ f.1 f.2.1 f.2.2.1 f.2.2.2 := by
  obtain ⟨m, s, t, n₀, hm1, hs, ht, hm4, hdet⟩ :=
    gifp_det_bound_asymptotic hα0 hγ0 hαγ hbound (k := 4) (by norm_num)
  obtain ⟨C_swap, D_swap, C_lll, D_lll, hlll_bound⟩ := gifp_lll_round_bound m s t hs ht
  refine ⟨m, s, t, n₀, C_swap, D_swap, C_lll, D_lll, hm4, hm1, hs, ht,
    fun {n a g b₁ b₂} inst hn hb ha hg => ?_⟩
  dsimp only
  have hvanish : ∀ r : Fin 4,
      MvPolynomial.eval inst.rootVec
        (gifpReducedSystem inst.N₁ inst.N₂ n a g b₁ b₂ m s t hm4 r) = 0 :=
    fun r => gifp_lll_vanishing_of_det_bound inst hb (by norm_num) hm4 (hdet inst hn hb ha hg) r
  refine ⟨hvanish, hlll_bound inst, fun findRoots hfind hassu => ?_⟩
  have hmem_root : inst.rootVec ∈
      findRoots (gifpReducedSystem inst.N₁ inst.N₂ n a g b₁ b₂ m s t hm4) :=
    hfind hassu inst.rootVec hvanish
  have hmem_fac : (inst.p₁, inst.q₁, inst.p₂, inst.q₂) ∈
      (findRoots (gifpReducedSystem inst.N₁ inst.N₂ n a g b₁ b₂ m s t hm4)).map
        (recoverFactors inst.N₁ inst.N₂ b₁ b₂ g) := by
    rw [List.mem_map]
    exact ⟨inst.rootVec, hmem_root, recoverFactors_correct inst hb⟩
  have hok : verifyFactorization inst.N₁ inst.N₂ (inst.p₁, inst.q₁, inst.p₂, inst.q₂) = true := by
    rw [verifyFactorization_eq_true_iff]
    exact inst.isFactorization_self
  have hsome : (solveGIFPKnown findRoots inst.N₁ inst.N₂ n a g b₁ b₂ m s t hm4).isSome := by
    rw [solveGIFPKnown, List.find?_isSome]
    exact ⟨(inst.p₁, inst.q₁, inst.p₂, inst.q₂), hmem_fac, hok⟩
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨f, hf, solveGIFPKnown_sound findRoots hm4 hf⟩

/-- Main Theorem of Section 3.2 — unknown shared-bit positions (`main.tex:288-301`):
Under Assumption `\ref{assu::solution}`, when `γ > 4α(1 - √α)` and `α + γ ≤ 1`, `solveGIFP`
factors any sufficiently large `GIFP(n, α, γ)` instance with arbitrary (possibly distinct and
unknown) shared-bit positions `(b₁, b₂)` by traversing at most `(n + 1)(n + 2)` known-position
subproblems (`O(n²)`), each running `lllLoop (3 / 4)` for at most `C_lll * n + D_lll` rounds
(`O(n)`). -/
theorem gifp_main_theorem {α γ : ℝ} (hα0 : 0 ≤ α) (hγ0 : 0 ≤ γ)
    (hαγ : α + γ ≤ 1) (hbound : 4 * α * (1 - Real.sqrt α) < γ) :
    ∃ (m s t n₀ C_swap D_swap C_lll D_lll : ℕ) (hm4 : 4 ≤ gifpDim m),
      1 ≤ m ∧ s ≤ m ∧ t ≤ m ∧
      ∀ {n a g b₁ b₂ : ℕ} (inst : GIFPInstance n a g b₁ b₂),
        n₀ ≤ n →
        |(a : ℝ) - α * (n : ℝ)| ≤ 1 → |(g : ℝ) - γ * (n : ℝ)| ≤ 1 →
        let B :=
          if b₁ ≤ b₂ then
            gifpBasisMatrix inst.N₁ inst.N₂ (2 ^ (b₂ + g)) (2 ^ (b₂ - b₁))
              (2 ^ b₂) (2 ^ (n - a + 1 - b₁ - g)) (2 ^ a) (2 ^ (n - a + 1)) m s t
          else
            gifpBasisMatrix inst.N₂ inst.N₁ (2 ^ (b₁ + g)) (2 ^ (b₁ - b₂))
              (2 ^ b₁) (2 ^ (n - a + 1 - b₂ - g)) (2 ^ a) (2 ^ (n - a + 1)) m s t
        let B_red := lllLoop (3 / 4) (C_lll * n + D_lll) B 0
        (2 * (candidateOffsets n).length = (n + 1) * (n + 2)) ∧
        (potential (realRows B) < ((3 / 4 : ℚ) : ℝ)⁻¹ ^ (C_swap * n + D_swap) ∧
          IsReduced (3 / 4 : ℝ) (realRows B_red) ∧
          LinearIndependent ℝ (realRows B_red) ∧
          Submodule.span ℤ (Set.range (rows B_red)) = Submodule.span ℤ (Set.range (rows B))) ∧
        ∀ (findRoots : (Fin 4 → MvPolynomial (Fin 4) ℤ) → List (Fin 4 → ℤ)),
          (∀ (sys : Fin 4 → MvPolynomial (Fin 4) ℤ), CoppersmithAssumption sys →
            ∀ r : Fin 4 → ℤ, (∀ i : Fin 4, MvPolynomial.eval r (sys i) = 0) → r ∈ findRoots sys) →
          (if b₁ ≤ b₂ then
            CoppersmithAssumption (gifpReducedSystem inst.N₁ inst.N₂ n a g b₁ b₂ m s t hm4)
          else
            CoppersmithAssumption (gifpReducedSystem inst.N₂ inst.N₁ n a g b₂ b₁ m s t hm4)) →
          ∃ f, solveGIFP findRoots inst.N₁ inst.N₂ n a g m s t hm4 = some f ∧
            IsFactorization inst.N₁ inst.N₂ f.1 f.2.1 f.2.2.1 f.2.2.2 := by
  obtain ⟨m, s, t, n₀, C_swap, D_swap, C_lll, D_lll, hm4, hm1, hs, ht, hknown⟩ :=
    gifp_main_theorem_known hα0 hγ0 hαγ hbound
  refine ⟨m, s, t, n₀, C_swap, D_swap, C_lll, D_lll, hm4, hm1, hs, ht,
    fun {n a g b₁ b₂} inst hn ha hg => ?_⟩
  dsimp only
  have hb1 : b₁ ≤ n := by have := inst.hb₁_le; have := inst.ha_pos; have := inst.ha_le; omega
  have hb2 : b₂ ≤ n := by have := inst.hb₂_le; have := inst.ha_pos; have := inst.ha_le; omega
  have hlll_ordered :
      let B :=
        if b₁ ≤ b₂ then
          gifpBasisMatrix inst.N₁ inst.N₂ (2 ^ (b₂ + g)) (2 ^ (b₂ - b₁))
            (2 ^ b₂) (2 ^ (n - a + 1 - b₁ - g)) (2 ^ a) (2 ^ (n - a + 1)) m s t
        else
          gifpBasisMatrix inst.N₂ inst.N₁ (2 ^ (b₁ + g)) (2 ^ (b₁ - b₂))
            (2 ^ b₁) (2 ^ (n - a + 1 - b₂ - g)) (2 ^ a) (2 ^ (n - a + 1)) m s t
      let B_red := lllLoop (3 / 4) (C_lll * n + D_lll) B 0
      potential (realRows B) < ((3 / 4 : ℚ) : ℝ)⁻¹ ^ (C_swap * n + D_swap) ∧
        IsReduced (3 / 4 : ℝ) (realRows B_red) ∧
        LinearIndependent ℝ (realRows B_red) ∧
        Submodule.span ℤ (Set.range (rows B_red)) = Submodule.span ℤ (Set.range (rows B)) := by
    by_cases hle : b₁ ≤ b₂
    · simp only [hle, ↓reduceIte]
      exact (hknown inst hn hle ha hg).2.1
    · simp only [hle, ↓reduceIte]
      simpa only [inst.swap_N₁, inst.swap_N₂] using
        (hknown inst.swap hn (Nat.le_of_not_le hle) ha hg).2.1
  refine ⟨two_mul_length_candidateOffsets n, hlll_ordered, fun findRoots hfind hassu => ?_⟩
  let tryPair : ℕ × ℕ → Option (ℕ × ℕ × ℕ × ℕ) := fun p =>
    match solveGIFPKnown findRoots inst.N₁ inst.N₂ n a g p.1 p.2 m s t hm4 with
    | some f => some f
    | none =>
      match solveGIFPKnown findRoots inst.N₂ inst.N₁ n a g p.1 p.2 m s t hm4 with
      | some f => some (f.2.2.1, f.2.2.2, f.1, f.2.1)
      | none => none
  have hsound : ∀ p f, tryPair p = some f →
      IsFactorization inst.N₁ inst.N₂ f.1 f.2.1 f.2.2.1 f.2.2.2 := by
    intro p f hp
    dsimp only [tryPair] at hp
    cases h1 : solveGIFPKnown findRoots inst.N₁ inst.N₂ n a g p.1 p.2 m s t hm4 with
    | some f1 =>
      rw [h1] at hp
      cases hp
      exact solveGIFPKnown_sound findRoots hm4 h1
    | none =>
      rw [h1] at hp
      cases h2 : solveGIFPKnown findRoots inst.N₂ inst.N₁ n a g p.1 p.2 m s t hm4 with
      | some f2 =>
        rw [h2] at hp
        cases hp
        exact (solveGIFPKnown_sound findRoots hm4 h2).symm
      | none => rw [h2] at hp; cases hp
  have hex : ∃ p ∈ candidateOffsets n, (tryPair p).isSome := by
    by_cases hle : b₁ ≤ b₂
    · simp only [hle, ↓reduceIte] at hassu
      obtain ⟨_, _, hsolve⟩ := hknown inst hn hle ha hg
      obtain ⟨f, hf, _⟩ := hsolve findRoots (hfind _) hassu
      refine ⟨(b₁, b₂), mem_candidateOffsets hle hb2, ?_⟩
      simp [tryPair, hf]
    · simp only [hle, ↓reduceIte] at hassu
      have hge : b₂ ≤ b₁ := Nat.le_of_not_le hle
      obtain ⟨_, _, hsolve⟩ := hknown inst.swap hn hge ha hg
      rw [inst.swap_N₁, inst.swap_N₂] at hsolve
      obtain ⟨f, hf, _⟩ := hsolve findRoots (hfind _) hassu
      refine ⟨(b₂, b₁), mem_candidateOffsets hge hb1, ?_⟩
      dsimp only [tryPair]
      cases h1 : solveGIFPKnown findRoots inst.N₁ inst.N₂ n a g b₂ b₁ m s t hm4 with
      | some f1 => simp
      | none =>
        have hf' : solveGIFPKnown findRoots inst.N₂ inst.N₁ n a g b₂ b₁ m s t hm4 = some f := hf
        simp [hf']
  have hsome : (solveGIFP findRoots inst.N₁ inst.N₂ n a g m s t hm4).isSome := by
    rw [solveGIFP]
    obtain ⟨p, hp_mem, hp_some⟩ := hex
    exact list_findSome?_isSome_of_mem hp_mem hp_some
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨f, hf, ?_⟩
  rw [solveGIFP] at hf
  obtain ⟨p, _, hp⟩ := list_mem_of_findSome?_eq_some hf
  exact hsound p f hp

/-! ### Unconditional Non-Vacuity Witnesses -/

/-- Non-vacuity witness for the parameter regime of `gifp_main_theorem`:
`α = 1 / 16`, `γ = 1 / 2` satisfies `0 ≤ α`, `0 ≤ γ`, `α + γ ≤ 1`, and `4α(1 - √α) < γ`. -/
theorem gifp_params_nonvacuity :
    ∃ α γ : ℝ, 0 ≤ α ∧ 0 ≤ γ ∧ α + γ ≤ 1 ∧ 4 * α * (1 - Real.sqrt α) < γ := by
  refine ⟨1 / 16, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  have hsqrt : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

/-- Non-vacuity witness for `GIFPInstance` with distinct odd RSA primes and strictly different
shared-bit positions (`b₁ = 1 < 2 = b₂`):
`N₁ = 443 * 5 = 2215`, `N₂ = 373 * 7 = 2611` (`n = 12, a = 3, g = 4, M₀ = 13`). -/
theorem gifpInstance_nonvacuity :
    ∃ inst : GIFPInstance 12 3 4 1 2,
      inst.p₁ = 443 ∧ inst.q₁ = 5 ∧ inst.p₂ = 373 ∧ inst.q₂ = 7 := by
  refine ⟨{
    p₁ := 443, q₁ := 5, p₂ := 373, q₂ := 7
    M₀ := 13, x₁ := 1, x₂ := 13, x₃ := 1, x₄ := 5
    hp₁ := by norm_num
    hq₁ := by norm_num
    hp₂ := by norm_num
    hq₂ := by norm_num
    hodd₁ := ⟨1107, by norm_num⟩
    hodd₂ := ⟨1305, by norm_num⟩
    hcoprime := by decide
    hN₁_lo := by norm_num
    hN₁_hi := by norm_num
    hN₂_lo := by norm_num
    hN₂_hi := by norm_num
    hq₁_lo := by norm_num
    hq₁_hi := by norm_num
    hq₂_lo := by norm_num
    hq₂_hi := by norm_num
    ha_le := by norm_num
    ha_pos := by norm_num
    hM₀ := by norm_num
    hx₁ := by norm_num
    hx₃ := by norm_num
    hb₁_le := by norm_num
    hb₂_le := by norm_num
    hp₁_eq := by norm_num
    hp₂_eq := by norm_num
  }, rfl, rfl, rfl, rfl⟩

/-- Concrete joint-hypothesis non-vacuity witness for `gifp_lll_vanishing_of_det_bound`:
the 24-bit odd-prime instance `N₁ = 3145781 * 5`, `N₂ = 2097257 * 7` with `a = 3, g = 20`,
`b₁ = 1 < 2 = b₂` simultaneously inhabits `GIFPInstance 24 3 20 1 2` and satisfies
`GIFPDetBound inst 2 1 1 1` (dimension `ω = 6`), so the first LLL-reduced polynomial vanishes
identically over `ℤ` at `inst.rootVec`. -/
theorem gifp_finite_nonvacuity :
    ∃ inst : GIFPInstance 24 3 20 1 2, GIFPDetBound inst 2 1 1 1 := by
  let inst : GIFPInstance 24 3 20 1 2 := {
    p₁ := 3145781, q₁ := 5, p₂ := 2097257, q₂ := 7
    M₀ := 524314, x₁ := 1, x₂ := 1, x₃ := 1, x₄ := 0
    hp₁ := by norm_num
    hq₁ := by norm_num
    hp₂ := by norm_num
    hq₂ := by norm_num
    hodd₁ := ⟨7864452, by norm_num⟩
    hodd₂ := ⟨7340399, by norm_num⟩
    hcoprime := by decide
    hN₁_lo := by norm_num
    hN₁_hi := by norm_num
    hN₂_lo := by norm_num
    hN₂_hi := by norm_num
    hq₁_lo := by norm_num
    hq₁_hi := by norm_num
    hq₂_lo := by norm_num
    hq₂_hi := by norm_num
    ha_le := by norm_num
    ha_pos := by norm_num
    hM₀ := by norm_num
    hx₁ := by norm_num
    hx₃ := by norm_num
    hb₁_le := by norm_num
    hb₂_le := by norm_num
    hp₁_eq := by norm_num
    hp₂_eq := by norm_num
  }
  refine ⟨inst, ?_⟩
  rw [GIFPDetBound]
  have hdim : gifpDim 2 = 6 := by decide
  have hx : expX 2 = 4 := by decide
  have hy : expY 2 = 4 := by decide
  have hz : expZ 2 1 = 3 := by decide
  have hw : expW 2 1 = 1 := by decide
  have hm : expM 2 = 8 := by decide
  have hn : expN 2 1 = 3 := by decide
  rw [hdim, hx, hy, hz, hw, hm, hn]
  have hN1 : (inst.N₁ : ℝ) = (15728905 : ℝ) := by
    rw [inst.N₁_cast]
    norm_num [inst]
  have hp1 : (inst.p₁ : ℝ) = (3145781 : ℝ) := by norm_num [inst]
  rw [hN1, hp1]
  have h2pow : (2 : ℝ) ^ (((6 * (6 - 1) : ℕ) : ℝ) / 4) ≤ (2 : ℝ) ^ (8 : ℕ) := by
    rw [← Real.rpow_natCast (2 : ℝ) 8]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h6pow : ((6 : ℕ) : ℝ) ^ (((6 + 1 - 1 : ℕ) : ℝ) / 2) = (6 : ℝ) ^ (3 : ℕ) := by
    rw [Nat.cast_ofNat, ← Real.rpow_natCast (6 : ℝ) 3]
    congr 1; norm_num
  rw [h6pow]
  have hbase : (2 : ℝ) ^ (8 : ℕ) * (6 : ℝ) ^ (3 : ℕ) *
      ((2 ^ 2 : ℝ) ^ 4 * (2 ^ (24 - 3 + 1 - 1 - 20) : ℝ) ^ 4 *
        (2 ^ 3 : ℝ) ^ 3 * (2 ^ (24 - 3 + 1) : ℝ) ^ 1 *
        (2 ^ (2 - 1) : ℝ) ^ 8 * (15728905 : ℝ) ^ 3) <
      ((2 ^ (2 - 1) : ℝ) ^ 2 * (3145781 : ℝ) ^ 1) ^ (6 + 1 - 1) := by
    norm_num
  exact lt_of_le_of_lt (by gcongr) hbase

end Papers.arxiv_2304_08718
