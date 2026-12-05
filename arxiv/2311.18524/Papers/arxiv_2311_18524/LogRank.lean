module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benny Sudakov, István Tomon, "Matrix
   discrepancy and the log-rank conjecture", arXiv:2311.18524, https://arxiv.org/abs/2311.18524,
   DOI: https://doi.org/10.1007/s10107-024-02117-9. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18524.SparseSubmatrix
public import Papers.arxiv_2311_18524.SpectralBound

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Density Decrement and the Log-Rank Bound

Iterative density decrement for low-rank square binary matrices and the resulting monochromatic
submatrix lower bound for general rectangular binary matrices, following Sections 1 and 4 of Benny
Sudakov and István Tomon, *Matrix discrepancy and the log-rank conjecture* (`arXiv:2311.18524`).

1. **Iterative density decrement (`thm_density_decrement`)**: Repeatedly passing to balanced
   half-sized submatrices via `cor_main` decreases `Real.sqrt (density M)` by `Ω(1 / Real.sqrt r)`
   at each step until the density drops below `1 / (8 * r)`, where `lemma_toosparse` yields an
   all-zero square submatrix of order at least `(n : ℝ) / (2 : ℝ) ^ (c * Real.sqrt r)`.
2. **Rectangular monochromatic submatrix bound (`thm_logrank`)**: Complementing dense matrices to
   density at most `1 / 2` (increasing rank by at most `1`), applying `thm_density_decrement` to
   the square Kronecker blow-up `tensorBlowupFin`, and projecting back to row and column sets of `M`
   produces an all-`0` or all-`1` submatrix of dimensions at least
   `m / 2 ^ (c * Real.sqrt r)` by `n / 2 ^ (c * Real.sqrt r)`.
3. **Intended-domain non-vacuity witnesses**: Concrete `4 × 4` rank-`2` (`witnessMatrix4x4`) and
   `8 × 8` rank-`1` (`witnessSparse8x8`) binary matrices witnessing joint satisfiability of the
   hypotheses and strict positivity of the discrepancy and monochromatic-submatrix bounds.

## Main declarations

- `Papers.arxiv_2311_18524.thm_density_decrement`: every `n × n` binary matrix `M` of rank at
  most `r`
  and density at most `1 / 2` satisfies `(n : ℝ) / (2 : ℝ) ^ (c * Real.sqrt r) ≤ maxZeroSquare M`.
- `Papers.arxiv_2311_18524.thm_logrank`: every `m × n` binary matrix `M` of rank at most `r`
  contains a
  `0`-monochromatic or `1`-monochromatic submatrix `M[X × Y]` with
  `(m : ℝ) / (2 : ℝ) ^ (c * Real.sqrt r) ≤ X.card` and
  `(n : ℝ) / (2 : ℝ) ^ (c * Real.sqrt r) ≤ Y.card`.
- `Papers.arxiv_2311_18524.witnessMatrix4x4`,
  `Papers.arxiv_2311_18524.witnessMatrix4x4_nonvacuous`: concrete
  `4 × 4` rank-`2` binary matrix `diag(1, 1, 0, 0)` jointly satisfying all hypotheses of
  `lemma_main`, `thm_disc_main`, `cor_main`, `thm_density_decrement`, and `thm_logrank`.
- `Papers.arxiv_2311_18524.witnessSparse8x8`,
  `Papers.arxiv_2311_18524.witnessSparse8x8_nonvacuous`: concrete
  `8 × 8` rank-`1` sparse binary matrix witnessing non-vacuity of `lemma_toosparse`.

## Source correspondence

Corresponds to `main.tex` (Sections 1 and 4):
- Section 4, unlabelled density-decrement theorem (`main.tex` lines 320–333):
  `Papers.arxiv_2311_18524.thm_density_decrement`.
- Section 1 & Section 4 (`\label{thm:logrank}`, `main.tex` lines 115–119, 337–339):
  `Papers.arxiv_2311_18524.thm_logrank`.
- Intended-domain non-vacuity checks: `Papers.arxiv_2311_18524.witnessMatrix4x4`,
  `Papers.arxiv_2311_18524.witnessMatrix4x4_nonvacuous`,
  `Papers.arxiv_2311_18524.witnessSparse8x8`,
  `Papers.arxiv_2311_18524.witnessSparse8x8_nonvacuous`.

-/

public section

open scoped Matrix

namespace Papers.arxiv_2311_18524

/-! ### 1. Iterative Density Decrement for Square Binary Matrices -/

section DensityDecrement

private lemma eq_zero_of_rank_eq_zero {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : M.rank = 0) : M = 0 := by
  by_contra hne
  have hex : ∃ i j, M i j ≠ 0 := by
    by_contra! hall
    exact hne (Matrix.ext hall)
  obtain ⟨i, j, hij⟩ := hex
  let S : Matrix (Fin 1) (Fin 1) ℝ := M.submatrix (fun _ ↦ i) (fun _ ↦ j)
  have hdet : S.det ≠ 0 := by
    simpa [S, Matrix.det_fin_one] using hij
  have hrank1 : S.rank = 1 := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hle : S.rank ≤ M.rank := Matrix.rank_submatrix_le M (fun _ ↦ i) (fun _ ↦ j)
  omega

private lemma density_submatrix_cast {a b a' b' : ℕ} (ha : a' = a) (hb : b' = b)
    (A : Matrix (Fin a) (Fin b) ℝ) :
    density (A.submatrix (Fin.cast ha) (Fin.cast hb)) = density A := by
  subst ha
  subst hb
  have hid : A.submatrix (Fin.cast rfl) (Fin.cast rfl) = A := by
    ext i j
    rfl
  rw [hid]

private lemma maxZeroSquare_submatrix_finset_cast_le {n k : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {X Y : Finset (Fin n)}
    (hX : X.card = k) (hY : Y.card = k) :
    maxZeroSquare ((submatrixOfFinset M X Y).submatrix (Fin.cast hX.symm) (Fin.cast hY.symm)) ≤
      maxZeroSquare M := by
  set M₁ := (submatrixOfFinset M X Y).submatrix (Fin.cast hX.symm) (Fin.cast hY.symm)
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_eq_maxZeroSquare M₁
  let f : Fin k ↪ Fin X.card := (finCongr hX.symm).toEmbedding
  let g : Fin k ↪ Fin Y.card := (finCongr hY.symm).toEmbedding
  have hM₁_eq : M₁ = (submatrixOfFinset M X Y).submatrix f g := by rfl
  rw [hM₁_eq] at hUV
  have hlift₁ := hUV.of_submatrix_embedding f g
  obtain ⟨X', Y', -, -, hX'card, hY'card, hmono'⟩ :=
    exists_isMonochromaticSubmatrix_of_submatrixOfFinset hlift₁
  have hcard_eq : X'.card = Y'.card := by
    rw [hX'card, hY'card, Finset.card_map, Finset.card_map, hU, hV]
  have hle := le_maxZeroSquare hcard_eq hmono'
  rwa [hX'card, Finset.card_map, hU] at hle

private lemma two_le_of_density_bounds {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsBinaryMatrix M)
    (hlow : 1 / (8 * (r : ℝ)) ≤ density M) (hhigh : density M ≤ 1 / 2) :
    2 ≤ n := by
  by_contra hlt
  have hn1 : n = 1 := by omega
  subst hn1
  have hr_pos : (0 : ℝ) < 1 / (8 * (r : ℝ)) := by positivity
  rcases isBinaryMatrix_iff.mp hM 0 0 with h0 | h1
  · have hzero : density M = 0 := by simp [density_def, onesCount_def, h0]
    linarith
  · have hone : density M = 1 := by simp [density_def, onesCount_def, h1]
    linarith

private lemma sqrt_decrement_step {p p₁ c₀ : ℝ} {r : ℕ} (hr : 0 < r)
    (hc₀ : 0 < c₀) (hp : 0 < p) (hp₁ : 0 ≤ p₁)
    (hdec : p₁ ≤ p - c₀ * (Real.sqrt p / Real.sqrt r)) :
    Real.sqrt p₁ + c₀ / (2 * Real.sqrt r) ≤ Real.sqrt p := by
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
  have hsp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hp₁_le : p₁ ≤ p := by
    have hpos : 0 ≤ c₀ * (Real.sqrt p / Real.sqrt r) := by positivity
    linarith
  have hsp₁_le : Real.sqrt p₁ ≤ Real.sqrt p := Real.sqrt_le_sqrt hp₁_le
  have hsum_le : Real.sqrt p + Real.sqrt p₁ ≤ 2 * Real.sqrt p := by linarith
  have hdiff_eq :
      (Real.sqrt p - Real.sqrt p₁) * (Real.sqrt p + Real.sqrt p₁) = p - p₁ := by
    calc
      (Real.sqrt p - Real.sqrt p₁) * (Real.sqrt p + Real.sqrt p₁)
          = (Real.sqrt p) ^ 2 - (Real.sqrt p₁) ^ 2 := by ring
      _ = p - p₁ := by rw [Real.sq_sqrt hp.le, Real.sq_sqrt hp₁]
  have hmul_le :
      (c₀ / (2 * Real.sqrt r)) * (2 * Real.sqrt p) ≤
        (Real.sqrt p - Real.sqrt p₁) * (2 * Real.sqrt p) := by
    calc
      (c₀ / (2 * Real.sqrt r)) * (2 * Real.sqrt p)
          = c₀ * (Real.sqrt p / Real.sqrt r) := by
            have hsr_ne : Real.sqrt r ≠ 0 := hsr_pos.ne'
            field_simp
      _ ≤ p - p₁ := by linarith
      _ = (Real.sqrt p - Real.sqrt p₁) * (Real.sqrt p + Real.sqrt p₁) := hdiff_eq.symm
      _ ≤ (Real.sqrt p - Real.sqrt p₁) * (2 * Real.sqrt p) :=
            mul_le_mul_of_nonneg_left hsum_le (by linarith)
  have hstep : c₀ / (2 * Real.sqrt r) ≤ Real.sqrt p - Real.sqrt p₁ :=
    le_of_mul_le_mul_right hmul_le (by positivity)
  linarith

private lemma density_decrement_chain {r : ℕ} (hr : 0 < r) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcor : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ),
      IsBinaryMatrix M → M.rank ≤ r → 1 / (8 * (r : ℝ)) ≤ density M →
      density M ≤ 1 / 2 →
      ∃ (X Y : Finset (Fin n)),
        X.card = n / 2 ∧ Y.card = n / 2 ∧
        submatrixDensity M X Y ≤ density M - c₀ * (Real.sqrt (density M) / Real.sqrt r)) :
    ∀ (n' : ℕ), 0 < n' → ∀ (M' : Matrix (Fin n') (Fin n') ℝ),
      IsBinaryMatrix M' → M'.rank ≤ r → density M' ≤ 1 / 2 →
      ∃ (i n'' : ℕ) (M'' : Matrix (Fin n'') (Fin n'') ℝ),
        0 < n'' ∧
        IsBinaryMatrix M'' ∧
        M''.rank ≤ r ∧
        density M'' < 1 / (8 * (r : ℝ)) ∧
        maxZeroSquare M'' ≤ maxZeroSquare M' ∧
        (n' : ℝ) ≤ (3 : ℝ) ^ i * (n'' : ℝ) ∧
        Real.sqrt (density M'') + (i : ℝ) * (c₀ / (2 * Real.sqrt r)) ≤
          Real.sqrt (density M') := by
  intro n'
  induction n' using Nat.strong_induction_on with
  | ind n' ih =>
    intro hn' M' hM' hr' hp'
    by_cases hsparse : density M' < 1 / (8 * (r : ℝ))
    · exact ⟨0, n', M', hn', hM', hr', hsparse, le_rfl, by simp, by simp⟩
    · have hlow : 1 / (8 * (r : ℝ)) ≤ density M' := not_lt.mp hsparse
      have hn'2 : 2 ≤ n' := two_le_of_density_bounds hn' hr hM' hlow hp'
      obtain ⟨X, Y, hX, hY, hsub_dens⟩ := hcor M' hM' hr' hlow hp'
      let M₁ : Matrix (Fin (n' / 2)) (Fin (n' / 2)) ℝ :=
        (submatrixOfFinset M' X Y).submatrix (Fin.cast hX.symm) (Fin.cast hY.symm)
      have hM₁_bin : IsBinaryMatrix M₁ :=
        (isBinaryMatrix_submatrixOfFinset hM' X Y).submatrix
          (Fin.cast hX.symm) (Fin.cast hY.symm)
      have hM₁_rank : M₁.rank ≤ r :=
        (Matrix.rank_submatrix_le _ _ _).trans ((rank_submatrixOfFinset_le M' X Y).trans hr')
      have hM₁_dens_eq : density M₁ = submatrixDensity M' X Y :=
        (density_submatrix_cast hX.symm hY.symm (submatrixOfFinset M' X Y)).trans
          (density_submatrixOfFinset_eq M' X Y)
      have hp'_pos : 0 < density M' :=
        lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (8 * (r : ℝ))) hlow
      have hdec_M₁ : density M₁ ≤ density M' - c₀ * (Real.sqrt (density M') / Real.sqrt r) := by
        rwa [hM₁_dens_eq]
      have hM₁_le_half : density M₁ ≤ 1 / 2 := by
        have hnonneg : 0 ≤ c₀ * (Real.sqrt (density M') / Real.sqrt r) := by positivity
        linarith
      have hsqrt_step :
          Real.sqrt (density M₁) + c₀ / (2 * Real.sqrt r) ≤ Real.sqrt (density M') :=
        sqrt_decrement_step hr hc₀ hp'_pos (density_nonneg hM₁_bin) hdec_M₁
      have hM₁_z : maxZeroSquare M₁ ≤ maxZeroSquare M' :=
        maxZeroSquare_submatrix_finset_cast_le M' hX hY
      obtain ⟨i, n'', M'', hn'', hM''_bin, hM''_rank, hM''_sparse, hz_le, hn''_le, hsqrt_ih⟩ :=
        ih (n' / 2) (by omega) (by omega) M₁ hM₁_bin hM₁_rank hM₁_le_half
      have hn'_le_three : (n' : ℝ) ≤ 3 * ((n' / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n' ≤ 3 * (n' / 2))
      refine ⟨i + 1, n'', M'', hn'', hM''_bin, hM''_rank, hM''_sparse, hz_le.trans hM₁_z, ?_, ?_⟩
      · calc
          (n' : ℝ) ≤ 3 * ((n' / 2 : ℕ) : ℝ) := hn'_le_three
          _ ≤ 3 * ((3 : ℝ) ^ i * (n'' : ℝ)) :=
            mul_le_mul_of_nonneg_left hn''_le (by norm_num)
          _ = (3 : ℝ) ^ (i + 1) * (n'' : ℝ) := by ring
      · push_cast
        linarith

/-- Density-decrement zero-submatrix theorem: there exists a universal constant `c > 0` such that
every `n × n` binary matrix `M` with `M.rank ≤ r` and `density M ≤ 1 / 2` contains an all-zero
square submatrix of order at least `(n : ℝ) / (2 : ℝ) ^ (c * Real.sqrt r)`. -/
theorem thm_density_decrement :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ),
        IsBinaryMatrix M → M.rank ≤ r → density M ≤ 1 / 2 →
        (n : ℝ) / (2 : ℝ) ^ (c * Real.sqrt r) ≤ (maxZeroSquare M : ℝ) := by
  obtain ⟨c₀, hc₀, hcor⟩ := cor_main
  let c : ℝ := 4 / c₀ + 2
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun {n r} M hM hr hp ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hM0 : M = 0 := eq_zero_of_rank_eq_zero (Nat.eq_zero_of_le_zero hr)
    rw [hM0, maxZeroSquare_zero]
    simp
  · obtain ⟨i, n'', M'', -, hM''_bin, hM''_rank, hM''_sparse, hz_le, hn_le, hsqrt⟩ :=
      density_decrement_chain hr_pos hc₀ (fun M' ↦ hcor M') n hn M hM hr hp
    have hsqrt_r_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr_pos)
    have hsqrt_r_ge_one : 1 ≤ Real.sqrt r := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
      simpa using Real.sqrt_le_sqrt hr1
    have hsqrt_M_le_one : Real.sqrt (density M) ≤ 1 := by
      have hp1 : density M ≤ 1 := hp.trans (by norm_num)
      simpa using Real.sqrt_le_sqrt hp1
    have hi_mul_le : (i : ℝ) * (c₀ / (2 * Real.sqrt r)) ≤ 1 := by
      linarith [Real.sqrt_nonneg (density M''), hsqrt_M_le_one]
    have hi_le : (i : ℝ) ≤ (2 / c₀) * Real.sqrt r := by
      have hstep_pos : 0 < c₀ / (2 * Real.sqrt r) := by positivity
      have hdiv : (i : ℝ) ≤ 1 / (c₀ / (2 * Real.sqrt r)) := (le_div_iff₀ hstep_pos).mpr hi_mul_le
      have heq : 1 / (c₀ / (2 * Real.sqrt r)) = (2 / c₀) * Real.sqrt r := by
        have hc₀_ne : c₀ ≠ 0 := hc₀.ne'
        have hsr_ne : Real.sqrt r ≠ 0 := hsqrt_r_pos.ne'
        field_simp
      rwa [heq] at hdiv
    have hsparse_z : (n'' : ℝ) / 4 ≤ (maxZeroSquare M : ℝ) :=
      (lemma_toosparse M'' hM''_bin hM''_rank hM''_sparse.le).trans (Nat.cast_le.mpr hz_le)
    have hn''_le_z : (n'' : ℝ) ≤ 4 * (maxZeroSquare M : ℝ) := by linarith
    have hn_le_mul : (n : ℝ) ≤ (4 * (3 : ℝ) ^ i) * (maxZeroSquare M : ℝ) := by
      calc
        (n : ℝ) ≤ (3 : ℝ) ^ i * (n'' : ℝ) := hn_le
        _ ≤ (3 : ℝ) ^ i * (4 * (maxZeroSquare M : ℝ)) :=
          mul_le_mul_of_nonneg_left hn''_le_z (by positivity)
        _ = (4 * (3 : ℝ) ^ i) * (maxZeroSquare M : ℝ) := by ring
    have hpow_le : 4 * (3 : ℝ) ^ i ≤ (2 : ℝ) ^ (c * Real.sqrt r) := by
      have h3_le_4 : (3 : ℝ) ^ i ≤ ((2 : ℝ) ^ (2 : ℕ)) ^ i :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) i
      have hpow_nat : 4 * (3 : ℝ) ^ i ≤ (2 : ℝ) ^ (((2 * i + 2 : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast]
        calc
          4 * (3 : ℝ) ^ i ≤ 4 * ((2 : ℝ) ^ (2 : ℕ)) ^ i :=
            mul_le_mul_of_nonneg_left h3_le_4 (by norm_num)
          _ = (2 : ℝ) ^ (2 * i + 2) := by rw [← pow_mul]; ring
      have hexp_le : ((2 * i + 2 : ℕ) : ℝ) ≤ c * Real.sqrt r := by
        push_cast
        have h2i : 2 * (i : ℝ) ≤ (4 / c₀) * Real.sqrt r := by
          calc
            2 * (i : ℝ) ≤ 2 * ((2 / c₀) * Real.sqrt r) :=
              mul_le_mul_of_nonneg_left hi_le (by norm_num)
            _ = (4 / c₀) * Real.sqrt r := by ring
        have h2 : (2 : ℝ) ≤ 2 * Real.sqrt r := by linarith
        dsimp [c]
        linarith
      exact hpow_nat.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
    have hrpow_pos : 0 < (2 : ℝ) ^ (c * Real.sqrt r) :=
      Real.rpow_pos_of_pos (by norm_num) _
    rw [div_le_iff₀ hrpow_pos]
    calc
      (n : ℝ) ≤ (4 * (3 : ℝ) ^ i) * (maxZeroSquare M : ℝ) := hn_le_mul
      _ ≤ (2 : ℝ) ^ (c * Real.sqrt r) * (maxZeroSquare M : ℝ) :=
        mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)
      _ = (maxZeroSquare M : ℝ) * (2 : ℝ) ^ (c * Real.sqrt r) := mul_comm _ _

end DensityDecrement

/-! ### 2. Rectangular Monochromatic Submatrix Bound (Log-Rank Theorem) -/

section LogRankBound

private lemma rank_ones_sub_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ((Matrix.of fun _ _ ↦ (1 : ℝ)) - M).rank ≤ M.rank + 1 := by
  let L : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let R : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1
  have hJ : (Matrix.of fun (_ : Fin m) (_ : Fin n) ↦ (1 : ℝ)) = L * R := by
    ext i j
    simp [L, R, Matrix.mul_apply]
  have hJ_rank : (Matrix.of fun (_ : Fin m) (_ : Fin n) ↦ (1 : ℝ)).rank ≤ 1 := by
    rw [hJ]
    exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)
  have hsub : (Matrix.of fun (_ : Fin m) (_ : Fin n) ↦ (1 : ℝ)) - M =
      (Matrix.of fun _ _ ↦ 1) + (-M) := sub_eq_add_neg _ _
  rw [hsub]
  have hadd := Matrix.rank_add_le (Matrix.of fun (_ : Fin m) (_ : Fin n) ↦ (1 : ℝ)) (-M)
  rw [Matrix.rank_neg] at hadd
  omega

private lemma exists_zero_monochromatic_of_density_le_half {m n r : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hr_pos : 0 < r) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hdec : ∀ {k s : ℕ} (B : Matrix (Fin k) (Fin k) ℝ),
      IsBinaryMatrix B → B.rank ≤ s → density B ≤ 1 / 2 →
      (k : ℝ) / (2 : ℝ) ^ (c₁ * Real.sqrt s) ≤ (maxZeroSquare B : ℝ))
    {M₀ : Matrix (Fin m) (Fin n) ℝ} (hM₀ : IsBinaryMatrix M₀)
    (hr₀ : M₀.rank ≤ r + 1) (hp₀ : density M₀ ≤ 1 / 2) :
    ∃ (X : Finset (Fin m)) (Y : Finset (Fin n)),
      (m : ℝ) / (2 : ℝ) ^ ((2 * c₁) * Real.sqrt r) ≤ (X.card : ℝ) ∧
      (n : ℝ) / (2 : ℝ) ^ ((2 * c₁) * Real.sqrt r) ≤ (Y.card : ℝ) ∧
      IsMonochromaticSubmatrix M₀ 0 X Y := by
  let B := tensorBlowupFin M₀
  have hB_bin : IsBinaryMatrix B := isBinaryMatrix_tensorBlowup hM₀
  have hB_rank : B.rank ≤ r + 1 := (rank_tensorBlowupFin M₀).trans_le hr₀
  have hB_dens : density B ≤ 1 / 2 := (density_tensorBlowup M₀).trans_le hp₀
  have hB_z := hdec B hB_bin hB_rank hB_dens
  have hsqrt_le : Real.sqrt ((r + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt r := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
    push_cast
    linarith
  have hexp_le : c₁ * Real.sqrt ((r + 1 : ℕ) : ℝ) ≤ (2 * c₁) * Real.sqrt r := by
    calc
      c₁ * Real.sqrt ((r + 1 : ℕ) : ℝ) ≤ c₁ * (2 * Real.sqrt r) :=
        mul_le_mul_of_nonneg_left hsqrt_le hc₁.le
      _ = (2 * c₁) * Real.sqrt r := by ring
  have hrpow_le :
      (2 : ℝ) ^ (c₁ * Real.sqrt ((r + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ ((2 * c₁) * Real.sqrt r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  have hrpow1_pos : 0 < (2 : ℝ) ^ (c₁ * Real.sqrt ((r + 1 : ℕ) : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hB_z' : ((m * n : ℕ) : ℝ) / (2 : ℝ) ^ ((2 * c₁) * Real.sqrt r) ≤ (maxZeroSquare B : ℝ) :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hrpow1_pos hrpow_le).trans hB_z
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_eq_maxZeroSquare B
  let e₁ : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  let e₂ : Fin (m * n) ≃ Fin n × Fin m :=
    (finCongr (Nat.mul_comm m n)).trans finProdFinEquiv.symm
  let X' : Finset (Fin m × Fin n) := U.map e₁.toEmbedding
  let Y' : Finset (Fin n × Fin m) := V.map e₂.toEmbedding
  have hmono' : IsMonochromaticSubmatrix (tensorBlowup M₀) 0 X' Y' := by
    refine isMonochromaticSubmatrix_iff.mpr fun p' hp' q' hq' ↦ ?_
    obtain ⟨p, hpU, rfl⟩ := Finset.mem_map.mp hp'
    obtain ⟨q, hqV, rfl⟩ := Finset.mem_map.mp hq'
    have h0 := isMonochromaticSubmatrix_iff.mp hUV p hpU q hqV
    simpa [B, e₁, e₂, tensorBlowupFin_apply, tensorBlowup_apply] using h0
  obtain ⟨X, Y, hX_card, hY_card, hmono⟩ := exists_isMonochromaticSubmatrix_of_tensorBlowup hmono'
  have hX'_eq : (X'.card : ℝ) = (maxZeroSquare B : ℝ) := by
    simp [X', hU]
  have hY'_eq : (Y'.card : ℝ) = (maxZeroSquare B : ℝ) := by
    simp [Y', hV]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨X, Y, ?_, ?_, hmono⟩
  · have hmul : (n : ℝ) * ((m : ℝ) / (2 : ℝ) ^ ((2 * c₁) * Real.sqrt r)) ≤
        (n : ℝ) * (X.card : ℝ) := by
      calc
        (n : ℝ) * ((m : ℝ) / (2 : ℝ) ^ ((2 * c₁) * Real.sqrt r))
            = ((m * n : ℕ) : ℝ) / (2 : ℝ) ^ ((2 * c₁) * Real.sqrt r) := by push_cast; ring
        _ ≤ (maxZeroSquare B : ℝ) := hB_z'
        _ = (X'.card : ℝ) := hX'_eq.symm
        _ ≤ (n : ℝ) * (X.card : ℝ) := by exact_mod_cast hX_card
    exact le_of_mul_le_mul_left hmul hn_pos
  · have hmul : (m : ℝ) * ((n : ℝ) / (2 : ℝ) ^ ((2 * c₁) * Real.sqrt r)) ≤
        (m : ℝ) * (Y.card : ℝ) := by
      calc
        (m : ℝ) * ((n : ℝ) / (2 : ℝ) ^ ((2 * c₁) * Real.sqrt r))
            = ((m * n : ℕ) : ℝ) / (2 : ℝ) ^ ((2 * c₁) * Real.sqrt r) := by push_cast; ring
        _ ≤ (maxZeroSquare B : ℝ) := hB_z'
        _ = (Y'.card : ℝ) := hY'_eq.symm
        _ ≤ (m : ℝ) * (Y.card : ℝ) := by exact_mod_cast hY_card
    exact le_of_mul_le_mul_left hmul hm_pos

/-- Monochromatic submatrix bound for low-rank binary matrices: there exists a universal constant
`c > 0` such that every `m × n` binary matrix `M` of rank at most `r` contains row and column
subsets `X` and `Y` of cardinalities at least `(m : ℝ) / (2 : ℝ) ^ (c * Real.sqrt r)` and
`(n : ℝ) / (2 : ℝ) ^ (c * Real.sqrt r)` on which `M` is either all-`0` or all-`1`. -/
theorem thm_logrank :
    ∃ c : ℝ, 0 < c ∧
      ∀ {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ),
        IsBinaryMatrix M → M.rank ≤ r →
        ∃ (X : Finset (Fin m)) (Y : Finset (Fin n)),
          (m : ℝ) / (2 : ℝ) ^ (c * Real.sqrt r) ≤ (X.card : ℝ) ∧
          (n : ℝ) / (2 : ℝ) ^ (c * Real.sqrt r) ≤ (Y.card : ℝ) ∧
          (IsMonochromaticSubmatrix M 0 X Y ∨ IsMonochromaticSubmatrix M 1 X Y) := by
  obtain ⟨c₁, hc₁, hdec⟩ := thm_density_decrement
  refine ⟨2 * c₁, by positivity, fun {m n r} M hM hr ↦ ?_⟩
  have hrpow_ge_one : 1 ≤ (2 : ℝ) ^ ((2 * c₁) * Real.sqrt r) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨Finset.univ, Finset.univ, by simp, ?_,
      Or.inl (isMonochromaticSubmatrix_iff.mpr fun i ↦ Fin.elim0 i)⟩
    simpa using div_le_self (Nat.cast_nonneg n) hrpow_ge_one
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Finset.univ, Finset.univ, ?_, by simp,
      Or.inl (isMonochromaticSubmatrix_iff.mpr fun _ _ j ↦ Fin.elim0 j)⟩
    simpa using div_le_self (Nat.cast_nonneg m) hrpow_ge_one
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hM0 : M = 0 := eq_zero_of_rank_eq_zero (Nat.eq_zero_of_le_zero hr)
    refine ⟨Finset.univ, Finset.univ, by simp, by simp,
      Or.inl (isMonochromaticSubmatrix_iff.mpr fun i _ j _ ↦ by simp [hM0])⟩
  · by_cases hp : density M ≤ 1 / 2
    · obtain ⟨X, Y, hX, hY, hmono⟩ :=
        exists_zero_monochromatic_of_density_le_half hm hn hr_pos hc₁ (fun B ↦ hdec B)
          hM (Nat.le_succ_of_le hr) hp
      exact ⟨X, Y, hX, hY, Or.inl hmono⟩
    · let M₀ : Matrix (Fin m) (Fin n) ℝ := (Matrix.of fun _ _ ↦ 1) - M
      have hM₀_bin : IsBinaryMatrix M₀ := hM.complement
      have hM₀_rank : M₀.rank ≤ r + 1 := (rank_ones_sub_le M).trans (Nat.add_le_add_right hr 1)
      have hM₀_dens : density M₀ ≤ 1 / 2 := by
        dsimp [M₀]
        rw [density_complement hm hn M]
        linarith
      obtain ⟨X, Y, hX, hY, hmono₀⟩ :=
        exists_zero_monochromatic_of_density_le_half hm hn hr_pos hc₁ (fun B ↦ hdec B)
          hM₀_bin hM₀_rank hM₀_dens
      have hmono₁ : IsMonochromaticSubmatrix M 1 X Y := by
        simpa [M₀, sub_sub_cancel] using hmono₀.complement
      exact ⟨X, Y, hX, hY, Or.inr hmono₁⟩

end LogRankBound

/-! ### 3. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete `4 × 4` rank-`2` binary diagonal matrix `diag(1, 1, 0, 0)` witnessing joint
non-vacuity of the low-rank discrepancy, density-decrement, and log-rank theorems. -/
def witnessMatrix4x4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i = j ∧ i.val < 2 then 1 else 0

/-- Definitional formula for `witnessMatrix4x4`. -/
lemma witnessMatrix4x4_def :
    witnessMatrix4x4 = Matrix.of fun i j ↦ if i = j ∧ i.val < 2 then 1 else 0 := by rfl

/-- Entrywise evaluation of `witnessMatrix4x4`. -/
@[simp, grind =]
lemma witnessMatrix4x4_apply (i j : Fin 4) :
    witnessMatrix4x4 i j = if i = j ∧ i.val < 2 then 1 else 0 := by rfl

/-- `witnessMatrix4x4` is a binary matrix. -/
lemma isBinaryMatrix_witnessMatrix4x4 : IsBinaryMatrix witnessMatrix4x4 :=
  isBinaryMatrix_iff.mpr fun i j ↦ by
    rw [witnessMatrix4x4_apply]
    split_ifs <;> simp

/-- `witnessMatrix4x4` has exactly `2` ones. -/
@[simp]
lemma onesCount_witnessMatrix4x4 : onesCount witnessMatrix4x4 = 2 := by
  rw [onesCount_def]
  simp only [Fin.sum_univ_four, witnessMatrix4x4_apply]
  norm_num

/-- `witnessMatrix4x4` has entry density `1 / 8`. -/
@[simp]
lemma density_witnessMatrix4x4 : density witnessMatrix4x4 = 1 / 8 := by
  rw [density_def, onesCount_witnessMatrix4x4]
  norm_num

/-- `witnessMatrix4x4` has bipartite average degree `1 / 2`. -/
@[simp]
lemma avgDegree_witnessMatrix4x4 : avgDegree witnessMatrix4x4 = 1 / 2 := by
  rw [avgDegree_eq_density_mul witnessMatrix4x4 rfl, density_witnessMatrix4x4]
  norm_num

/-- `witnessMatrix4x4` has rank `2`. -/
@[simp]
lemma rank_witnessMatrix4x4 : witnessMatrix4x4.rank = 2 := by
  refine le_antisymm ?_ ?_
  · let A : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i k ↦ if i.val = k.val then 1 else 0
    let B : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun k j ↦ if k.val = j.val then 1 else 0
    have hfac : witnessMatrix4x4 = A * B := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hfac]
    exact (Matrix.rank_mul_le_left A B).trans (by simpa using A.rank_le_card_width)
  · let f : Fin 2 → Fin 4 := Fin.castLE (by norm_num)
    have hsub : witnessMatrix4x4.submatrix f f = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [f]
    have hle := Matrix.rank_submatrix_le witnessMatrix4x4 f f
    simpa [hsub] using hle

/-- `witnessMatrix4x4` has strictly positive combinatorial discrepancy (`3 / 2 ≤ disc`). -/
private lemma disc_witnessMatrix4x4_pos : 0 < disc witnessMatrix4x4 := by
  let X : Finset (Fin 4) := {0, 1}
  have hcard : X.card = 2 := by decide
  have hones : submatrixOnesCount witnessMatrix4x4 X X = 2 := by
    rw [submatrixOnesCount_def]
    simp only [X, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), witnessMatrix4x4_apply]
    norm_num
  have hsub : submatrixDisc witnessMatrix4x4 X X = 3 / 2 := by
    rw [submatrixDisc_def, hones, density_witnessMatrix4x4, hcard]
    norm_num
  have hle := abs_submatrixDisc_le_disc witnessMatrix4x4 X X
  rw [hsub] at hle
  norm_num at hle
  linarith

/-- `witnessMatrix4x4` has strictly positive semidefinite discrepancy `pdisc`. -/
lemma pdisc_witnessMatrix4x4_pos : 0 < pdisc witnessMatrix4x4 := by
  have hd := disc_witnessMatrix4x4_pos
  have hp := two_mul_disc_le_pdisc witnessMatrix4x4
  linarith

/-- Joint intended-domain non-vacuity check for `witnessMatrix4x4` at rank parameter `r = 2`,
simultaneously verifying every hypothesis of `lemma_main`, `thm_disc_main`, `cor_main`,
`thm_density_decrement`, and `thm_logrank`, together with `0 < disc witnessMatrix4x4` and
`0 < pdisc witnessMatrix4x4`. -/
theorem witnessMatrix4x4_nonvacuous :
    IsBinaryMatrix witnessMatrix4x4 ∧
    witnessMatrix4x4.rank = 2 ∧
    density witnessMatrix4x4 = 1 / 8 ∧
    avgDegree witnessMatrix4x4 ≤ (4 : ℝ) / 2 ∧
    1 / (8 * (2 : ℝ)) ≤ density witnessMatrix4x4 ∧
    density witnessMatrix4x4 ≤ 1 / 2 ∧
    0 < disc witnessMatrix4x4 ∧
    0 < pdisc witnessMatrix4x4 := by
  refine ⟨isBinaryMatrix_witnessMatrix4x4, rank_witnessMatrix4x4, density_witnessMatrix4x4,
    ?_, ?_, ?_, disc_witnessMatrix4x4_pos, pdisc_witnessMatrix4x4_pos⟩
  · rw [avgDegree_witnessMatrix4x4]; norm_num
  · rw [density_witnessMatrix4x4]; norm_num
  · rw [density_witnessMatrix4x4]; norm_num

/-- Concrete `8 × 8` rank-`1` sparse binary matrix (`1` at `(0, 0)` and `0` elsewhere)
witnessing intended-domain non-vacuity of `lemma_toosparse`. -/
def witnessSparse8x8 : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Definitional formula for `witnessSparse8x8`. -/
lemma witnessSparse8x8_def :
    witnessSparse8x8 = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0 := by rfl

/-- Entrywise evaluation of `witnessSparse8x8`. -/
@[simp, grind =]
lemma witnessSparse8x8_apply (i j : Fin 8) :
    witnessSparse8x8 i j = if i = 0 ∧ j = 0 then 1 else 0 := by rfl

/-- `witnessSparse8x8` is a binary matrix. -/
lemma isBinaryMatrix_witnessSparse8x8 : IsBinaryMatrix witnessSparse8x8 :=
  isBinaryMatrix_iff.mpr fun i j ↦ by
    rw [witnessSparse8x8_apply]
    split_ifs <;> simp

/-- `witnessSparse8x8` has exactly `1` one. -/
@[simp]
lemma onesCount_witnessSparse8x8 : onesCount witnessSparse8x8 = 1 := by
  rw [onesCount_def]
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · rw [Finset.sum_eq_single (0 : Fin 8)]
    · simp
    · intro j _ hj
      simp [hj]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `witnessSparse8x8` has entry density `1 / 64`. -/
@[simp]
lemma density_witnessSparse8x8 : density witnessSparse8x8 = 1 / 64 := by
  rw [density_def, onesCount_witnessSparse8x8]
  norm_num

/-- `witnessSparse8x8` has rank `1`. -/
@[simp]
lemma rank_witnessSparse8x8 : witnessSparse8x8.rank = 1 := by
  refine le_antisymm ?_ ?_
  · let A : Matrix (Fin 8) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let B : Matrix (Fin 1) (Fin 8) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    have hfac : witnessSparse8x8 = A * B := by
      ext i j
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [A, B, Matrix.mul_apply, hi, hj]
    rw [hfac]
    exact (Matrix.rank_mul_le_left A B).trans (by simpa using A.rank_le_card_width)
  · let f : Fin 1 → Fin 8 := fun _ ↦ 0
    have hsub : witnessSparse8x8.submatrix f f = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext a b
      fin_cases a
      fin_cases b
      simp [f]
    have hle := Matrix.rank_submatrix_le witnessSparse8x8 f f
    simpa [hsub] using hle

/-- The maximum all-zero square submatrix of `witnessSparse8x8` has order `7`. -/
@[simp]
lemma maxZeroSquare_witnessSparse8x8 : maxZeroSquare witnessSparse8x8 = 7 := by
  refine le_antisymm ?_ ?_
  · by_contra! hgt
    obtain ⟨X, Y, hX, hY, hXY⟩ := exists_eq_maxZeroSquare witnessSparse8x8
    have hX_le : X.card ≤ 8 := by simpa using Finset.card_le_univ X
    have hX8 : X.card = 8 := by omega
    have hY8 : Y.card = 8 := by omega
    have hXuniv : X = Finset.univ := Finset.eq_univ_of_card X (by simpa using hX8)
    have hYuniv : Y = Finset.univ := Finset.eq_univ_of_card Y (by simpa using hY8)
    have h00 := isMonochromaticSubmatrix_iff.mp hXY 0 (by simp [hXuniv]) 0 (by simp [hYuniv])
    norm_num at h00
  · let S : Finset (Fin 8) := Finset.univ.erase 0
    have hScard : S.card = 7 := by decide
    have hmono : IsMonochromaticSubmatrix witnessSparse8x8 0 S S :=
      isMonochromaticSubmatrix_iff.mpr fun i hi j _ ↦ by
        have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
        simp [hi0]
    have hle := le_maxZeroSquare rfl hmono
    rwa [hScard] at hle

/-- Intended-domain non-vacuity check for `witnessSparse8x8` at rank parameter `r = 1`,
witnessing every hypothesis of `lemma_toosparse` together with
`(8 : ℝ) / 4 ≤ 7 = maxZeroSquare witnessSparse8x8`. -/
theorem witnessSparse8x8_nonvacuous :
    IsBinaryMatrix witnessSparse8x8 ∧
    witnessSparse8x8.rank = 1 ∧
    density witnessSparse8x8 = 1 / 64 ∧
    density witnessSparse8x8 ≤ 1 / (8 * (1 : ℝ)) ∧
    7 ≤ maxZeroSquare witnessSparse8x8 ∧
    (8 : ℝ) / 4 ≤ (maxZeroSquare witnessSparse8x8 : ℝ) := by
  refine ⟨isBinaryMatrix_witnessSparse8x8, rank_witnessSparse8x8, density_witnessSparse8x8,
    ?_, ?_, ?_⟩
  · rw [density_witnessSparse8x8]; norm_num
  · rw [maxZeroSquare_witnessSparse8x8]
  · rw [maxZeroSquare_witnessSparse8x8]; norm_num

end NonVacuity

end Papers.arxiv_2311_18524
