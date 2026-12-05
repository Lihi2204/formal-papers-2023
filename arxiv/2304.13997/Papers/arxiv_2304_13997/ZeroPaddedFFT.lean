module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Damaschke, Volker Kühn, Holger Nobach,
   "Bias-Free Estimation of the Auto- and Cross-Covariance and the Corresponding Power Spectral
   Densities from Gappy Data", arXiv:2304.13997 (v1), https://arxiv.org/abs/2304.13997. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13997.Basic
public import Mathlib.Analysis.Fourier.ZMod

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-Padded Discrete Fourier Transform Computation of Gappy Correlation Sums

This module formalizes the fast discrete Fourier transform (FFT / IFFT) identities used in
`arXiv:2304.13997v1` to evaluate the gappy autocovariance numerator `Z_k` and pair weight sum `W_k`,
the gappy cross-covariance numerator `Z_{xy,k}` and pair weight sum `W_{xy,k}`, and the
triple-weight correlation sums `G_{kj}, H_{kj}` and `G_{xy,kj}, H_{xy,kj}` via zero padding.

## Main declarations

- `Papers.arxiv_2304_13997.zeroPadReal`: zero-padded embedding of a real sequence of length `N`
  into `ZMod L → ℂ`.
- `Papers.arxiv_2304_13997.shiftedZeroPadWeights`: zero-padded weight sequence shifted by `s`
  time steps (`\underline{\mathbf{w}}_{\pm k}`).
- `Papers.arxiv_2304_13997.invDFT_star_dft_mul_dft`: circular cross-correlation identity for
  `ZMod.dft` and `ZMod.dft.symm` on `ZMod L`.
- `Papers.arxiv_2304_13997.invDFT_star_dft_mul_dft_zeroPad`: alias-free linear cross-correlation
  via zero padding to length `L ≥ N_1 + N_2`.
- `Papers.arxiv_2304_13997.autoCrossProductSum_eq_invDFT`,
  `Papers.arxiv_2304_13997.autoPairWeightSum_eq_invDFT`: FFT/IFFT formulas for `Z_k` and `W_k`
  on `ZMod (2 * N)` for `-N ≤ k ≤ N - 1` (Section 2.2, Eqs. (11)–(12)).
- `Papers.arxiv_2304_13997.crossProductSum_eq_invDFT`,
  `Papers.arxiv_2304_13997.crossPairWeightSum_eq_invDFT`: FFT/IFFT formulas for `Z_{xy,k}` and
  `W_{xy,k}` on `ZMod (N_x + N_y)` for `-(N_x - 1) ≤ k ≤ N_y - 1` (Section 2.3, Eqs. (19)–(20)).
- `Papers.arxiv_2304_13997.autoTripleWeightG_eq_invDFT`,
  `Papers.arxiv_2304_13997.autoTripleWeightH_eq_invDFT`,
  `Papers.arxiv_2304_13997.crossTripleWeightG_eq_invDFT`,
  `Papers.arxiv_2304_13997.crossTripleWeightH_eq_invDFT`: FFT/IFFT formulas for `G_{kj}, H_{kj}`
  and `G_{xy,kj}, H_{xy,kj}` (Section 3.2, Eqs. (35)–(36); Section 3.3, Eqs. (47)–(48)).

## Source correspondence

Corresponds to `Gappy_BiasFree_arXiv.tex` (`arXiv:2304.13997v1`):

- Section 2.2 (Eqs. (11)–(12), lines 362–372): `autoCrossProductSum_eq_invDFT`,
  `autoPairWeightSum_eq_invDFT`.
- Section 2.3 (Eqs. (19)–(20), lines 478–489): `crossProductSum_eq_invDFT`,
  `crossPairWeightSum_eq_invDFT`.
- Section 3.2 (Eqs. (35)–(36), lines 615–627): `autoTripleWeightG_eq_invDFT`,
  `autoTripleWeightH_eq_invDFT`.
- Section 3.3 (Eqs. (47)–(48), lines 706–714): `crossTripleWeightG_eq_invDFT`,
  `crossTripleWeightH_eq_invDFT`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2304_13997

/-! ### Zero-padded and shifted sequences on `ZMod L` -/

section ZeroPadding

/-- Zero-padded complex embedding of a real sequence `u : Fin N → ℝ` into `ZMod L → ℂ`, placing
`u i` at index `i < N` and `0` for `N ≤ i < L`. -/
noncomputable def zeroPadReal (N L : ℕ) (u : Fin N → ℝ) (m : ZMod L) : ℂ :=
  if h : m.val < N then (u ⟨m.val, h⟩ : ℂ) else 0

/-- Function-level definitional equality for `zeroPadReal`. -/
lemma zeroPadReal_def (N L : ℕ) (u : Fin N → ℝ) :
    zeroPadReal N L u = fun m : ZMod L ↦ if h : m.val < N then (u ⟨m.val, h⟩ : ℂ) else 0 := by
  unfold zeroPadReal; rfl

/-- Pointwise evaluation of `zeroPadReal` at `m : ZMod L`. -/
@[simp, grind =]
lemma zeroPadReal_apply (N L : ℕ) (u : Fin N → ℝ) (m : ZMod L) :
    zeroPadReal N L u m = if h : m.val < N then (u ⟨m.val, h⟩ : ℂ) else 0 := by
  unfold zeroPadReal; rfl

/-- Zero-padded weight sequence shifted by `s : ℤ` time steps (`\underline{\mathbf{w}}_{\pm k}`
in Eqs. (35)–(36) and (47)–(48)): at index `i = m.val`, it takes value `w (i + s)` when
`0 ≤ i + s < N` and `0` otherwise. -/
noncomputable def shiftedZeroPadWeights (N L : ℕ) (w : Fin N → ℝ) (s : ℤ) (m : ZMod L) : ℂ :=
  if h : 0 ≤ (m.val : ℤ) + s ∧ (m.val : ℤ) + s < N then
    (w ⟨((m.val : ℤ) + s).toNat, by omega⟩ : ℂ)
  else 0

/-- Function-level definitional equality for `shiftedZeroPadWeights`. -/
lemma shiftedZeroPadWeights_def (N L : ℕ) (w : Fin N → ℝ) (s : ℤ) :
    shiftedZeroPadWeights N L w s = fun m : ZMod L ↦
      if h : 0 ≤ (m.val : ℤ) + s ∧ (m.val : ℤ) + s < N then
        (w ⟨((m.val : ℤ) + s).toNat, by omega⟩ : ℂ)
      else 0 := by
  unfold shiftedZeroPadWeights; rfl

/-- Pointwise evaluation of `shiftedZeroPadWeights` at `m : ZMod L`. -/
@[simp, grind =]
lemma shiftedZeroPadWeights_apply (N L : ℕ) (w : Fin N → ℝ) (s : ℤ) (m : ZMod L) :
    shiftedZeroPadWeights N L w s m =
      if h : 0 ≤ (m.val : ℤ) + s ∧ (m.val : ℤ) + s < N then
        (w ⟨((m.val : ℤ) + s).toNat, by omega⟩ : ℂ)
      else 0 := by
  unfold shiftedZeroPadWeights; rfl

private lemma star_zeroPadReal {N L : ℕ} (u : Fin N → ℝ) (m : ZMod L) :
    star (zeroPadReal N L u m) = zeroPadReal N L u m := by
  simp only [zeroPadReal_apply]
  split_ifs
  · exact Complex.conj_ofReal _
  · exact star_zero _

private lemma zeroPadReal_mul_shiftedZeroPadWeights {N_x N_y L : ℕ}
    (w_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (k : ℤ) (m : ZMod L) :
    zeroPadReal N_x L w_x m * shiftedZeroPadWeights N_y L w_y k m =
      zeroPadReal N_x L (fun i : Fin N_x ↦
        if h : validCrossLag N_x N_y k i.1 then
          w_x i * w_y (shiftFin i.1 k h.nonneg h.lt)
        else 0) m := by
  simp only [zeroPadReal_apply, shiftedZeroPadWeights_apply]
  by_cases hm : m.val < N_x
  · rw [dite_eq_left hm, dite_eq_left hm]
    by_cases hk : 0 ≤ (m.val : ℤ) + k ∧ (m.val : ℤ) + k < N_y
    · have hvalid : validCrossLag N_x N_y k m.val := by
        rw [validCrossLag_def]; exact ⟨hm, hk.1, hk.2⟩
      rw [dite_eq_left hk, dite_eq_left hvalid]
      have hfin : (⟨((m.val : ℤ) + k).toNat, by omega⟩ : Fin N_y) =
          shiftFin m.val k hvalid.nonneg hvalid.lt := by
        ext; dsimp only
        have h1 := coe_shiftFin m.val k hvalid.nonneg hvalid.lt
        omega
      rw [hfin]
      push_cast
      rfl
    · have hnvalid : ¬ validCrossLag N_x N_y k m.val := by
        rw [validCrossLag_def]; tauto
      rw [dite_eq_right hk, dite_eq_right hnvalid]
      simp
  · rw [dite_eq_right hm, dite_eq_right hm, zero_mul]

private lemma star_mul_self_eq_normSq_cast (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · calc (star z * z).re = z.re * z.re + z.im * z.im := by simp
      _ = Complex.normSq z := (Complex.normSq_apply z).symm
      _ = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
  · rw [Complex.ofReal_im]; simp; ring

end ZeroPadding

/-! ### Circular and zero-padded linear cross-correlation via `ZMod.dft` -/

section CorrelationIdentities

private lemma star_stdAddChar {L : ℕ} [NeZero L] (x : ZMod L) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj, Complex.star_def]

/-- Circular cross-correlation identity on `ZMod L`: for any `f g : ZMod L → ℂ`,
`IFFT(conj(FFT f) * FFT g) k = ∑ i : ZMod L, star (f i) * g (i + k)`. -/
theorem invDFT_star_dft_mul_dft {L : ℕ} [NeZero L] (f g : ZMod L → ℂ) (k : ZMod L) :
    (ZMod.dft.symm (fun m ↦ star (ZMod.dft f m) * ZMod.dft g m)) k =
      ∑ i : ZMod L, star (f i) * g (i + k) := by
  let h : ZMod L → ℂ := fun r ↦ ∑ i : ZMod L, star (f i) * g (i + r)
  have hdft : ZMod.dft h = fun m ↦ star (ZMod.dft f m) * ZMod.dft g m := by
    ext m
    have hinner : ∀ i : ZMod L,
        (∑ r : ZMod L, ZMod.stdAddChar (-(r * m)) * (star (f i) * g (i + r))) =
        star (ZMod.stdAddChar (-(i * m)) * f i) * ZMod.dft g m := by
      intro i
      rw [ZMod.dft_apply, Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft i) _ _ fun r ↦ ?_
      dsimp only [Equiv.coe_addLeft]
      have hchar : ZMod.stdAddChar (-(r * m)) =
          star (ZMod.stdAddChar (-(i * m))) * ZMod.stdAddChar (-((i + r) * m)) := by
        rw [star_stdAddChar, neg_neg, ← AddChar.map_add_eq_mul]
        congr 1; ring
      rw [hchar, star_mul, smul_eq_mul]
      ring
    rw [ZMod.dft_apply]
    simp only [smul_eq_mul, h, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc (∑ i : ZMod L, ∑ r : ZMod L, ZMod.stdAddChar (-(r * m)) * (star (f i) * g (i + r)))
        = ∑ i : ZMod L, star (ZMod.stdAddChar (-(i * m)) * f i) * ZMod.dft g m :=
          Finset.sum_congr rfl fun i _ ↦ hinner i
      _ = star (ZMod.dft f m) * ZMod.dft g m := by
          rw [← Finset.sum_mul, ← star_sum]
          simp only [ZMod.dft_apply, smul_eq_mul]
  exact congr_fun (hdft ▸ ZMod.dft.symm_apply_apply h) k

private lemma sum_zmod_zeroPadReal_left {N₁ L : ℕ} [NeZero L] (hL : N₁ ≤ L)
    (u : Fin N₁ → ℝ) (φ : ZMod L → ℂ) :
    (∑ m : ZMod L, star (zeroPadReal N₁ L u m) * φ m) =
      ∑ i : Fin N₁, (u i : ℂ) * φ (i.1 : ZMod L) := by
  simp_rw [star_zeroPadReal, zeroPadReal_apply, dite_mul, zero_mul]
  rcases Nat.eq_zero_or_pos N₁ with rfl | hN₁
  · simp
  · rw [← Finset.sum_subset (Finset.filter_subset (fun m : ZMod L ↦ m.val < N₁) Finset.univ)
      (fun m _ hm ↦ dite_eq_right (by simpa using hm))]
    symm
    refine Finset.sum_nbij' (fun i : Fin N₁ ↦ (i.1 : ZMod L))
      (fun m : ZMod L ↦ if hm : m.val < N₁ then ⟨m.val, hm⟩ else ⟨0, hN₁⟩)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.2 hL)]; exact i.2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i _ ↦ ?_)
      (fun m hm ↦ ?_)
      (fun i _ ↦ ?_)
    · have hi : (i.1 : ZMod L).val = i.1 := ZMod.val_natCast_of_lt (lt_of_lt_of_le i.2 hL)
      rw [dite_eq_left (by rw [hi]; exact i.2)]
      exact Fin.ext hi
    · have hm' : m.val < N₁ := (Finset.mem_filter.mp hm).2
      rw [dite_eq_left hm']
      exact ZMod.natCast_zmod_val m
    · have hi : (i.1 : ZMod L).val = i.1 := ZMod.val_natCast_of_lt (lt_of_lt_of_le i.2 hL)
      rw [dite_eq_left (by rw [hi]; exact i.2)]
      have hfin : (⟨(i.1 : ZMod L).val, by rw [hi]; exact i.2⟩ : Fin N₁) = i := Fin.ext hi
      rw [hfin]

private lemma zeroPadReal_shift_eq_of_validRange {N₁ N₂ L : ℕ}
    (hL : N₁ + N₂ ≤ L) (v : Fin N₂ → ℝ) (i : Fin N₁) {k : ℤ}
    (hk1 : -(N₁ : ℤ) + 1 ≤ k) (hk2 : k ≤ (N₂ : ℤ) - 1) :
    zeroPadReal N₂ L v ((i.1 : ZMod L) + (k : ZMod L)) =
      if h : validCrossLag N₁ N₂ k i.1 then
        (v (shiftFin i.1 k h.nonneg h.lt) : ℂ)
      else 0 := by
  rw [zeroPadReal_apply]
  have hcast : (i.1 : ZMod L) + (k : ZMod L) = (((i.1 : ℤ) + k : ℤ) : ZMod L) := by
    push_cast; rfl
  rw [hcast]
  by_cases h0 : 0 ≤ (i.1 : ℤ) + k
  · set n := ((i.1 : ℤ) + k).toNat
    have hn_eq : (n : ℤ) = (i.1 : ℤ) + k := Int.toNat_of_nonneg h0
    have hn_lt_L : n < L := by have := i.2; omega
    have hval : (((i.1 : ℤ) + k : ℤ) : ZMod L).val = n := by
      rw [← hn_eq, Int.cast_natCast, ZMod.val_natCast_of_lt hn_lt_L]
    rw [hval]
    by_cases hn_lt : n < N₂
    · have hvalid : validCrossLag N₁ N₂ k i.1 := by
        rw [validCrossLag_def]; exact ⟨i.2, h0, by omega⟩
      rw [dite_eq_left hn_lt, dite_eq_left hvalid]
      have hfin : (⟨n, hn_lt⟩ : Fin N₂) = shiftFin i.1 k hvalid.nonneg hvalid.lt := by
        ext; dsimp only
        have h1 := coe_shiftFin i.1 k hvalid.nonneg hvalid.lt
        omega
      rw [hfin]
    · have hnvalid : ¬ validCrossLag N₁ N₂ k i.1 := by
        rw [validCrossLag_def]; omega
      rw [dite_eq_right hn_lt, dite_eq_right hnvalid]
  · set d := (-((i.1 : ℤ) + k)).toNat
    have hd_eq : (d : ℤ) = -((i.1 : ℤ) + k) := Int.toNat_of_nonneg (by omega)
    have hd_bounds : 1 ≤ d ∧ d ≤ N₁ - 1 := by omega
    have hLd_lt : L - d < L := by omega
    have hLd_ge : N₂ ≤ L - d := by omega
    have hcast_d : (((i.1 : ℤ) + k : ℤ) : ZMod L) = ((L - d : ℕ) : ZMod L) := by
      have hZ : (((L - d : ℕ) : ℤ) : ZMod L) =
          (((L : ℕ) + ((i.1 : ℤ) + k) : ℤ) : ZMod L) := by
        congr 1; omega
      rw [Int.cast_natCast, Int.cast_add, Int.cast_natCast, CharP.cast_eq_zero (ZMod L) L,
        zero_add] at hZ
      exact hZ.symm
    have hval : (((i.1 : ℤ) + k : ℤ) : ZMod L).val = L - d := by
      rw [hcast_d, ZMod.val_natCast_of_lt hLd_lt]
    have hnvalid : ¬ validCrossLag N₁ N₂ k i.1 := by
      rw [validCrossLag_def]; omega
    rw [dite_eq_right (by omega), dite_eq_right hnvalid]

/-- Alias-free linear cross-correlation of zero-padded real sequences `u : Fin N₁ → ℝ` and
`v : Fin N₂ → ℝ` on `ZMod L` for `L ≥ N₁ + N₂` and `-(N₁ - 1) ≤ k ≤ N₂ - 1`. -/
theorem invDFT_star_dft_mul_dft_zeroPad {N₁ N₂ L : ℕ} [NeZero L]
    (hL : N₁ + N₂ ≤ L) (u : Fin N₁ → ℝ) (v : Fin N₂ → ℝ) {k : ℤ}
    (hk1 : -(N₁ : ℤ) + 1 ≤ k) (hk2 : k ≤ (N₂ : ℤ) - 1) :
    ((ZMod.dft.symm (fun m ↦
      star (ZMod.dft (zeroPadReal N₁ L u) m) *
        ZMod.dft (zeroPadReal N₂ L v) m)) (k : ZMod L)).re =
    ∑ i : Fin N₁, if h : validCrossLag N₁ N₂ k i.1 then
      u i * v (shiftFin i.1 k h.nonneg h.lt) else 0 := by
  rw [invDFT_star_dft_mul_dft, sum_zmod_zeroPadReal_left (by omega)]
  have hsum :
      (∑ i : Fin N₁, (u i : ℂ) * zeroPadReal N₂ L v ((i.1 : ZMod L) + (k : ZMod L))) =
      ((∑ i : Fin N₁, if h : validCrossLag N₁ N₂ k i.1 then
        u i * v (shiftFin i.1 k h.nonneg h.lt) else 0 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [zeroPadReal_shift_eq_of_validRange hL v i hk1 hk2]
    split_ifs <;> simp
  rw [hsum, Complex.ofReal_re]

/-- At the boundary lag `k = -N` on `ZMod (2 * N)`, the zero-padded circular autocorrelation
vanishes (Section 2.2, line 371: `k = -N ... N - 1`). -/
theorem invDFT_star_dft_mul_dft_zeroPad_neg_self {N : ℕ} [NeZero (2 * N)]
    (u v : Fin N → ℝ) :
    ((ZMod.dft.symm (fun m ↦
      star (ZMod.dft (zeroPadReal N (2 * N) u) m) *
        ZMod.dft (zeroPadReal N (2 * N) v) m)) ((-(N : ℤ) : ℤ) : ZMod (2 * N))).re = 0 := by
  rw [invDFT_star_dft_mul_dft, sum_zmod_zeroPadReal_left (by omega)]
  have hzero : ∀ i : Fin N,
      zeroPadReal N (2 * N) v ((i.1 : ZMod (2 * N)) + ((-(N : ℤ) : ℤ) : ZMod (2 * N))) = 0 := by
    intro i
    rw [zeroPadReal_apply]
    have hcast : (i.1 : ZMod (2 * N)) + ((-(N : ℤ) : ℤ) : ZMod (2 * N)) =
        ((i.1 + N : ℕ) : ZMod (2 * N)) := by
      have hZ : (((i.1 + N : ℕ) : ℤ) : ZMod (2 * N)) =
          (((2 * N : ℕ) + ((i.1 : ℤ) + -(N : ℤ)) : ℤ) : ZMod (2 * N)) := by
        congr 1; omega
      rw [Int.cast_natCast, Int.cast_add, Int.cast_natCast,
        CharP.cast_eq_zero (ZMod (2 * N)) (2 * N), zero_add, Int.cast_add, Int.cast_natCast] at hZ
      exact hZ.symm
    have hval : ((i.1 : ZMod (2 * N)) + ((-(N : ℤ) : ℤ) : ZMod (2 * N))).val = i.1 + N := by
      rw [hcast, ZMod.val_natCast_of_lt (by have := i.2; omega)]
    exact dite_eq_right (by omega)
  simp only [hzero, mul_zero, Finset.sum_const_zero, Complex.zero_re]

end CorrelationIdentities

/-! ### FFT / IFFT identities for gappy auto- and cross-covariance sums -/

section EstimatorFFTs

/-- FFT / IFFT representation of the autocovariance numerator `Z_k` on `ZMod (2 * N)` for all
lags `-N ≤ k ≤ N - 1` (Section 2.2, Eq. (11), lines 364 & 371). -/
theorem autoCrossProductSum_eq_invDFT {N : ℕ} [NeZero (2 * N)]
    (w z : Fin N → ℝ) {k : ℤ} (hk1 : -(N : ℤ) ≤ k) (hk2 : k ≤ (N : ℤ) - 1) :
    autoCrossProductSum w z k =
      ((ZMod.dft.symm (fun m ↦
        ((‖ZMod.dft (zeroPadReal N (2 * N)
          (fun i ↦ w i * (z i - gappyMean w z))) m‖ ^ 2 : ℝ) : ℂ)))
        (k : ZMod (2 * N))).re := by
  let u : Fin N → ℝ := fun i ↦ w i * (z i - gappyMean w z)
  have hnorm : (fun m : ZMod (2 * N) ↦ ((‖ZMod.dft (zeroPadReal N (2 * N) u) m‖ ^ 2 : ℝ) : ℂ)) =
      fun m ↦ star (ZMod.dft (zeroPadReal N (2 * N) u) m) *
        ZMod.dft (zeroPadReal N (2 * N) u) m :=
    funext fun m ↦ (star_mul_self_eq_normSq_cast _).symm
  rw [hnorm]
  by_cases hkeq : k = -(N : ℤ)
  · subst hkeq
    rw [invDFT_star_dft_mul_dft_zeroPad_neg_self u u, autoCrossProductSum_def]
    refine Finset.sum_eq_zero fun i _ ↦ dite_eq_right fun h ↦ ?_
    have := i.2; have := h.nonneg; omega
  · rw [invDFT_star_dft_mul_dft_zeroPad (by omega) u u (by omega) hk2, autoCrossProductSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : validAutoLag N k i.1
    · have h' : validCrossLag N N k i.1 := by
        rw [validCrossLag_def]; rw [validAutoLag_def] at h; exact h
      rw [dite_eq_left h, dite_eq_left h']
      dsimp only [u]; ring
    · have h' : ¬ validCrossLag N N k i.1 := by
        rw [validCrossLag_def]; rw [validAutoLag_def] at h; exact h
      rw [dite_eq_right h, dite_eq_right h']

/-- FFT / IFFT representation of the autocovariance weight sum `W_k` on `ZMod (2 * N)` for all
lags `-N ≤ k ≤ N - 1` (Section 2.2, Eq. (12), lines 365 & 371). -/
theorem autoPairWeightSum_eq_invDFT {N : ℕ} [NeZero (2 * N)]
    (w : Fin N → ℝ) {k : ℤ} (hk1 : -(N : ℤ) ≤ k) (hk2 : k ≤ (N : ℤ) - 1) :
    autoPairWeightSum w k =
      ((ZMod.dft.symm (fun m ↦
        ((‖ZMod.dft (zeroPadReal N (2 * N) w) m‖ ^ 2 : ℝ) : ℂ)))
        (k : ZMod (2 * N))).re := by
  have hnorm : (fun m : ZMod (2 * N) ↦ ((‖ZMod.dft (zeroPadReal N (2 * N) w) m‖ ^ 2 : ℝ) : ℂ)) =
      fun m ↦ star (ZMod.dft (zeroPadReal N (2 * N) w) m) *
        ZMod.dft (zeroPadReal N (2 * N) w) m :=
    funext fun m ↦ (star_mul_self_eq_normSq_cast _).symm
  rw [hnorm]
  by_cases hkeq : k = -(N : ℤ)
  · subst hkeq
    rw [invDFT_star_dft_mul_dft_zeroPad_neg_self w w, autoPairWeightSum_def]
    refine Finset.sum_eq_zero fun i _ ↦ dite_eq_right fun h ↦ ?_
    have := i.2; have := h.nonneg; omega
  · rw [invDFT_star_dft_mul_dft_zeroPad (by omega) w w (by omega) hk2, autoPairWeightSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : validAutoLag N k i.1
    · have h' : validCrossLag N N k i.1 := by
        rw [validCrossLag_def]; rw [validAutoLag_def] at h; exact h
      rw [dite_eq_left h, dite_eq_left h']
    · have h' : ¬ validCrossLag N N k i.1 := by
        rw [validCrossLag_def]; rw [validAutoLag_def] at h; exact h
      rw [dite_eq_right h, dite_eq_right h']

/-- FFT / IFFT representation of the cross-covariance numerator `Z_{xy,k}` on `ZMod (N_x + N_y)`
for all lags `-(N_x - 1) ≤ k ≤ N_y - 1` (Section 2.3, Eq. (19)). -/
theorem crossProductSum_eq_invDFT {N_x N_y : ℕ} [NeZero (N_x + N_y)]
    (w_x z_x : Fin N_x → ℝ) (w_y z_y : Fin N_y → ℝ) {k : ℤ}
    (hk1 : -(N_x : ℤ) + 1 ≤ k) (hk2 : k ≤ (N_y : ℤ) - 1) :
    crossProductSum w_x z_x w_y z_y k =
      ((ZMod.dft.symm (fun m ↦
        star (ZMod.dft (zeroPadReal N_x (N_x + N_y)
          (fun i ↦ w_x i * (z_x i - gappyMean w_x z_x))) m) *
        ZMod.dft (zeroPadReal N_y (N_x + N_y)
          (fun j ↦ w_y j * (z_y j - gappyMean w_y z_y))) m))
        (k : ZMod (N_x + N_y))).re := by
  rw [invDFT_star_dft_mul_dft_zeroPad le_rfl _ _ hk1 hk2, crossProductSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · ring
  · rfl

/-- FFT / IFFT representation of the cross-covariance weight sum `W_{xy,k}` on `ZMod (N_x + N_y)`
for all lags `-(N_x - 1) ≤ k ≤ N_y - 1` (Section 2.3, Eq. (20)). -/
theorem crossPairWeightSum_eq_invDFT {N_x N_y : ℕ} [NeZero (N_x + N_y)]
    (w_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) {k : ℤ}
    (hk1 : -(N_x : ℤ) + 1 ≤ k) (hk2 : k ≤ (N_y : ℤ) - 1) :
    crossPairWeightSum w_x w_y k =
      ((ZMod.dft.symm (fun m ↦
        star (ZMod.dft (zeroPadReal N_x (N_x + N_y) w_x) m) *
        ZMod.dft (zeroPadReal N_y (N_x + N_y) w_y) m))
        (k : ZMod (N_x + N_y))).re := by
  rw [invDFT_star_dft_mul_dft_zeroPad le_rfl _ _ hk1 hk2, crossPairWeightSum_def]

/-- FFT / IFFT triple-product correlation formula for `G_{xy,kj}` on `ZMod (N_x + N_y)` for
`-(N_x - 1) ≤ j ≤ N_y - 1` (Section 3.3, Eq. (47)). -/
theorem crossTripleWeightG_eq_invDFT {N_x N_y : ℕ} [NeZero (N_x + N_y)]
    (w_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (k : ℤ) {j : ℤ}
    (hj1 : -(N_x : ℤ) + 1 ≤ j) (hj2 : j ≤ (N_y : ℤ) - 1) :
    (∑ i : Fin N_x, if h : validCrossLag N_x N_y j i.1 ∧ validCrossLag N_x N_y k i.1 then
      w_x i * w_y (shiftFin i.1 j h.1.nonneg h.1.lt) *
        w_y (shiftFin i.1 k h.2.nonneg h.2.lt) else 0) =
    ((ZMod.dft.symm (fun m ↦
      star (ZMod.dft (fun m' ↦
        zeroPadReal N_x (N_x + N_y) w_x m' *
          shiftedZeroPadWeights N_y (N_x + N_y) w_y k m') m) *
      ZMod.dft (zeroPadReal N_y (N_x + N_y) w_y) m))
      (j : ZMod (N_x + N_y))).re := by
  let u : Fin N_x → ℝ := fun i ↦
    if h : validCrossLag N_x N_y k i.1 then w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) else 0
  have hu : (fun m' ↦ zeroPadReal N_x (N_x + N_y) w_x m' *
      shiftedZeroPadWeights N_y (N_x + N_y) w_y k m') = zeroPadReal N_x (N_x + N_y) u :=
    funext fun m' ↦ zeroPadReal_mul_shiftedZeroPadWeights w_x w_y k m'
  rw [hu, invDFT_star_dft_mul_dft_zeroPad le_rfl u w_y hj1 hj2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hj : validCrossLag N_x N_y j i.1
  · by_cases hk : validCrossLag N_x N_y k i.1
    · rw [dite_eq_left ⟨hj, hk⟩, dite_eq_left hj]
      dsimp only [u]; rw [dite_eq_left hk]; ring
    · rw [dite_eq_right (fun h ↦ hk h.2), dite_eq_left hj]
      dsimp only [u]; rw [dite_eq_right hk]; simp
  · rw [dite_eq_right (fun h ↦ hj h.1), dite_eq_right hj]

/-- FFT / IFFT triple-product correlation formula for `H_{xy,kj}` on `ZMod (N_x + N_y)` for
`-(N_x - 1) ≤ j ≤ N_y - 1` (Section 3.3, Eq. (48)). -/
theorem crossTripleWeightH_eq_invDFT {N_x N_y : ℕ} [NeZero (N_x + N_y)]
    (w_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (k : ℤ) {j : ℤ}
    (hj1 : -(N_x : ℤ) + 1 ≤ j) (hj2 : j ≤ (N_y : ℤ) - 1) :
    (∑ i : Fin N_x, if h : validCrossLag N_x N_y j i.1 ∧ validCrossLag N_x N_x (j - k) i.1 then
      w_x i * w_y (shiftFin i.1 j h.1.nonneg h.1.lt) *
        w_x (shiftFin i.1 (j - k) h.2.nonneg h.2.lt) else 0) =
    ((ZMod.dft.symm (fun m ↦
      star (ZMod.dft (zeroPadReal N_x (N_x + N_y) w_x) m) *
      ZMod.dft (fun m' ↦
        zeroPadReal N_y (N_x + N_y) w_y m' *
          shiftedZeroPadWeights N_x (N_x + N_y) w_x (-k) m') m))
      (j : ZMod (N_x + N_y))).re := by
  let v : Fin N_y → ℝ := fun r ↦
    if h : validCrossLag N_y N_x (-k) r.1 then
      w_y r * w_x (shiftFin r.1 (-k) h.nonneg h.lt)
    else 0
  have hv : (fun m' ↦ zeroPadReal N_y (N_x + N_y) w_y m' *
      shiftedZeroPadWeights N_x (N_x + N_y) w_x (-k) m') = zeroPadReal N_y (N_x + N_y) v :=
    funext fun m' ↦ zeroPadReal_mul_shiftedZeroPadWeights w_y w_x (-k) m'
  rw [hv, invDFT_star_dft_mul_dft_zeroPad le_rfl w_x v hj1 hj2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hj : validCrossLag N_x N_y j i.1
  · set r := shiftFin i.1 j hj.nonneg hj.lt
    have hr_val : (r.1 : ℤ) = (i.1 : ℤ) + j := coe_shiftFin i.1 j hj.nonneg hj.lt
    by_cases hjk : validCrossLag N_x N_x (j - k) i.1
    · have hrk : validCrossLag N_y N_x (-k) r.1 := by
        rw [validCrossLag_def]; rw [validCrossLag_def] at hjk
        exact ⟨r.2, by omega, by omega⟩
      have hidx : shiftFin r.1 (-k) hrk.nonneg hrk.lt = shiftFin i.1 (j - k) hjk.nonneg hjk.lt := by
        ext
        have h1 := coe_shiftFin r.1 (-k) hrk.nonneg hrk.lt
        have h2 := coe_shiftFin i.1 (j - k) hjk.nonneg hjk.lt
        omega
      rw [dite_eq_left ⟨hj, hjk⟩, dite_eq_left hj]
      dsimp only [v]; rw [dite_eq_left hrk, hidx]; ring
    · have hnrk : ¬ validCrossLag N_y N_x (-k) r.1 := by
        rw [validCrossLag_def]; rw [validCrossLag_def] at hjk; omega
      rw [dite_eq_right (fun h ↦ hjk h.2), dite_eq_left hj]
      dsimp only [v]; rw [dite_eq_right hnrk]; simp
  · rw [dite_eq_right (fun h ↦ hj h.1), dite_eq_right hj]

private lemma autoTripleWeightG_eq_invDFT_aux {N L : ℕ} [NeZero L] (hL : N + N = L)
    (w : Fin N → ℝ) (k : ℤ) {j : ℤ}
    (hj1 : -(N : ℤ) + 1 ≤ j) (hj2 : j ≤ (N : ℤ) - 1) :
    (∑ i : Fin N, if h : validAutoLag N j i.1 ∧ validAutoLag N k i.1 then
      w i * w (shiftFin i.1 j h.1.nonneg h.1.lt) *
        w (shiftFin i.1 k h.2.nonneg h.2.lt) else 0) =
    ((ZMod.dft.symm (fun m ↦
      star (ZMod.dft (fun m' ↦
        zeroPadReal N L w m' *
          shiftedZeroPadWeights N L w k m') m) *
      ZMod.dft (zeroPadReal N L w) m))
      (j : ZMod L)).re := by
  subst hL
  have hG := crossTripleWeightG_eq_invDFT w w k hj1 hj2
  have hsum :
      (∑ i : Fin N, if h : validAutoLag N j i.1 ∧ validAutoLag N k i.1 then
        w i * w (shiftFin i.1 j h.1.nonneg h.1.lt) *
          w (shiftFin i.1 k h.2.nonneg h.2.lt) else 0) =
      ∑ i : Fin N, if h : validCrossLag N N j i.1 ∧ validCrossLag N N k i.1 then
        w i * w (shiftFin i.1 j h.1.nonneg h.1.lt) *
          w (shiftFin i.1 k h.2.nonneg h.2.lt) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : validAutoLag N j i.1 ∧ validAutoLag N k i.1
    · have h' : validCrossLag N N j i.1 ∧ validCrossLag N N k i.1 := by
        rw [validCrossLag_def, validCrossLag_def]; rw [validAutoLag_def, validAutoLag_def] at h
        exact h
      rw [dite_eq_left h, dite_eq_left h']
    · have h' : ¬ (validCrossLag N N j i.1 ∧ validCrossLag N N k i.1) := by
        rw [validCrossLag_def, validCrossLag_def]; rw [validAutoLag_def, validAutoLag_def] at h
        exact h
      rw [dite_eq_right h, dite_eq_right h']
  rw [hsum, hG]

/-- FFT / IFFT triple-product correlation formula for `G_{kj}` on `ZMod (2 * N)` for
`-(N - 1) ≤ j ≤ N - 1` (Section 3.2, Eq. (35)). -/
theorem autoTripleWeightG_eq_invDFT {N : ℕ} [NeZero (2 * N)]
    (w : Fin N → ℝ) (k : ℤ) {j : ℤ}
    (hj1 : -(N : ℤ) + 1 ≤ j) (hj2 : j ≤ (N : ℤ) - 1) :
    (∑ i : Fin N, if h : validAutoLag N j i.1 ∧ validAutoLag N k i.1 then
      w i * w (shiftFin i.1 j h.1.nonneg h.1.lt) *
        w (shiftFin i.1 k h.2.nonneg h.2.lt) else 0) =
    ((ZMod.dft.symm (fun m ↦
      star (ZMod.dft (fun m' ↦
        zeroPadReal N (2 * N) w m' *
          shiftedZeroPadWeights N (2 * N) w k m') m) *
      ZMod.dft (zeroPadReal N (2 * N) w) m))
      (j : ZMod (2 * N))).re :=
  autoTripleWeightG_eq_invDFT_aux (two_mul N).symm w k hj1 hj2

private lemma autoTripleWeightH_eq_invDFT_aux {N L : ℕ} [NeZero L] (hL : N + N = L)
    (w : Fin N → ℝ) (k : ℤ) {j : ℤ}
    (hj1 : -(N : ℤ) + 1 ≤ j) (hj2 : j ≤ (N : ℤ) - 1) :
    (∑ i : Fin N, if h : validAutoLag N j i.1 ∧ validAutoLag N (j - k) i.1 then
      w i * w (shiftFin i.1 j h.1.nonneg h.1.lt) *
        w (shiftFin i.1 (j - k) h.2.nonneg h.2.lt) else 0) =
    ((ZMod.dft.symm (fun m ↦
      star (ZMod.dft (zeroPadReal N L w) m) *
      ZMod.dft (fun m' ↦
        zeroPadReal N L w m' *
          shiftedZeroPadWeights N L w (-k) m') m))
      (j : ZMod L)).re := by
  subst hL
  have hH := crossTripleWeightH_eq_invDFT w w k hj1 hj2
  have hsum :
      (∑ i : Fin N, if h : validAutoLag N j i.1 ∧ validAutoLag N (j - k) i.1 then
        w i * w (shiftFin i.1 j h.1.nonneg h.1.lt) *
          w (shiftFin i.1 (j - k) h.2.nonneg h.2.lt) else 0) =
      ∑ i : Fin N, if h : validCrossLag N N j i.1 ∧ validCrossLag N N (j - k) i.1 then
        w i * w (shiftFin i.1 j h.1.nonneg h.1.lt) *
          w (shiftFin i.1 (j - k) h.2.nonneg h.2.lt) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : validAutoLag N j i.1 ∧ validAutoLag N (j - k) i.1
    · have h' : validCrossLag N N j i.1 ∧ validCrossLag N N (j - k) i.1 := by
        rw [validCrossLag_def, validCrossLag_def]; rw [validAutoLag_def, validAutoLag_def] at h
        exact h
      rw [dite_eq_left h, dite_eq_left h']
    · have h' : ¬ (validCrossLag N N j i.1 ∧ validCrossLag N N (j - k) i.1) := by
        rw [validCrossLag_def, validCrossLag_def]; rw [validAutoLag_def, validAutoLag_def] at h
        exact h
      rw [dite_eq_right h, dite_eq_right h']
  rw [hsum, hH]

/-- FFT / IFFT triple-product correlation formula for `H_{kj}` on `ZMod (2 * N)` for
`-(N - 1) ≤ j ≤ N - 1` (Section 3.2, Eq. (36)). -/
theorem autoTripleWeightH_eq_invDFT {N : ℕ} [NeZero (2 * N)]
    (w : Fin N → ℝ) (k : ℤ) {j : ℤ}
    (hj1 : -(N : ℤ) + 1 ≤ j) (hj2 : j ≤ (N : ℤ) - 1) :
    (∑ i : Fin N, if h : validAutoLag N j i.1 ∧ validAutoLag N (j - k) i.1 then
      w i * w (shiftFin i.1 j h.1.nonneg h.1.lt) *
        w (shiftFin i.1 (j - k) h.2.nonneg h.2.lt) else 0) =
    ((ZMod.dft.symm (fun m ↦
      star (ZMod.dft (zeroPadReal N (2 * N) w) m) *
      ZMod.dft (fun m' ↦
        zeroPadReal N (2 * N) w m' *
          shiftedZeroPadWeights N (2 * N) w (-k) m') m))
      (j : ZMod (2 * N))).re :=
  autoTripleWeightH_eq_invDFT_aux (two_mul N).symm w k hj1 hj2

end EstimatorFFTs

end Papers.arxiv_2304_13997
