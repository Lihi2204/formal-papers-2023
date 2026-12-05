/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Yan Li and Liping Zhang, "RIP-based Performance Guarantee for Low Rank Matrix Recovery via
L_{*-F} Minimization", arXiv:2308.03642v1 (2023-08-07), https://arxiv.org/abs/2308.03642v1.
Original paper copyright (c) 2023 the authors, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors or licensor is implied.
See README.md. -/

public import Papers.arxiv_2308_03642.Defs

/-!
# Constrained Exact and Noisy Recovery Theory for $L_{*-F}$ Minimization (`arXiv:2308.03642v1`)

Deterministic recovery guarantees for constrained low-rank matrix recovery via $L_{*-F}$
minimization from Yan Li and Liping Zhang, *RIP-based Performance Guarantee for Low Rank Matrix
Recovery via $L_{*-F}$ Minimization* (`arXiv:2308.03642v1`, Section 2.2), in
`namespace LowRankLStarF`:

1. **Fundamental $L_{*-F}$ singular-value gap bounds**: dimension- and rank-dependent bounds on
   $L_{*-F}(X) = \|X\|_* - \|X\|_F$, plus rank-one rigidity for nonzero matrices.
2. **Rank-RIP orthogonality polarization**: $|\langle A(X), A(X')\rangle| \le \delta_{r + r'}
   \|X\|_F \|X'\|_F$ for Frobenius-orthogonal low-rank matrices.
3. **Minimax block-rank split identity**: $\min_{m_1 + m_2 = n_1 + n_2 = r}
   \max(m_1 + n_1 + k, m_2 + n_2 + 2k) = \max(r + \lceil \frac{3}{2} k \rceil, 2k)$.
4. **Constrained $L_{*-F}$ recovery (noiseless, $\delta_{4r}$, and noisy)**: nuclear-norm tail
   bounds, scaled Frobenius-norm tail bounds, and unique exact recovery of rank-$\le r$ matrices.

## Main declarations

* `LowRankLStarF.lStarF_ge_min_sub_sqrt_mul`, `LowRankLStarF.lStarF_le_sqrt_min_sub_one_mul`,
  `LowRankLStarF.lStarF_ge_rank_sub_sqrt_mul`, `LowRankLStarF.lStarF_le_sqrt_rank_sub_one_mul`,
  `LowRankLStarF.lStarF_eq_zero_iff_rank_eq_one`, `LowRankLStarF.abs_inner_apply_le_of_rank_le`.
* `LowRankLStarF.mnOptimalBound`, `LowRankLStarF.ceil_three_halves_mul`,
  `LowRankLStarF.mnOptimalBound_eq_max_ceil`, `LowRankLStarF.le_max_mnSplit`,
  `LowRankLStarF.exists_mnSplit_eq`, `LowRankLStarF.isLeast_mnSplit`, `LowRankLStarF.sInf_mnSplit`.
* `LowRankLStarF.constrainedBeta`, `LowRankLStarF.constrainedAlpha`,
  `LowRankLStarF.constrainedNoiseAlpha`, `LowRankLStarF.cor4rAlpha`.
* `LowRankLStarF.frobNorm_sub_le_of_isNoisyLStarFSol_nuclear`,
  `LowRankLStarF.frobNorm_sub_le_of_isNoisyLStarFSol`,
  `LowRankLStarF.frobNorm_sub_le_of_isNoisyLStarFSol_of_rank_le`.
* `LowRankLStarF.frobNorm_sub_le_of_isExactLStarFSol_nuclear`,
  `LowRankLStarF.frobNorm_sub_le_of_isExactLStarFSol`,
  `LowRankLStarF.isUniqueExactLStarFSol_of_rank_le`,
  `LowRankLStarF.eq_of_isExactLStarFSol_of_rank_le`.
* `LowRankLStarF.frobNorm_sub_le_of_isExactLStarFSol_four_mul_nuclear`,
  `LowRankLStarF.frobNorm_sub_le_of_isExactLStarFSol_four_mul`,
  `LowRankLStarF.isUniqueExactLStarFSol_of_rank_le_four_mul`,
  `LowRankLStarF.eq_of_isExactLStarFSol_of_rank_le_four_mul`,
  `LowRankLStarF.isUniqueExactLStarFSol_traceZeroProjVec`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.03642v1`), Section 2.2
(Exact Recovery Theory):
- `\label{lema_ineq_1-2}`: `lStarF_ge_min_sub_sqrt_mul`–`lStarF_eq_zero_iff_rank_eq_one`.
- `\label{inner_0}`: `abs_inner_apply_le_of_rank_le`.
- `\label{mn_ineq}`: `mnOptimalBound`–`sInf_mnSplit`.
- `\label{rip_exact}`: `constrainedBeta`, `constrainedAlpha`,
  `frobNorm_sub_le_of_isExactLStarFSol`, `isUniqueExactLStarFSol_of_rank_le`.
- $\delta_{4r}$ corollary: `cor4rAlpha`, `frobNorm_sub_le_of_isExactLStarFSol_four_mul_nuclear`,
  `frobNorm_sub_le_of_isExactLStarFSol_four_mul`, `isUniqueExactLStarFSol_of_rank_le_four_mul`.
- Noisy constrained theorem: `constrainedNoiseAlpha`,
  `frobNorm_sub_le_of_isNoisyLStarFSol_nuclear`, `frobNorm_sub_le_of_isNoisyLStarFSol`,
  `frobNorm_sub_le_of_isNoisyLStarFSol_of_rank_le`.

## Formalization Notes

See `README.md#formalization-notes`. The Section 2.2 proofs establish recovery bounds in terms
of the nuclear norm $\|X^o - X^o_r\|_*$, yielding $\alpha \sqrt{\min(m, n) - r}\,\|X^o - X^o_r\|_F$
in Frobenius norm rather than the unscaled $\alpha \|X^o - X^o_r\|_F$ printed in the theorem
displays. Both residual forms are formalized here; rank-$\le r$ exact recovery is unaffected.
-/

@[expose] public section

namespace LowRankLStarF

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Fundamental $L_{*-F}$ Singular-Value Gap Inequalities -/

section GapInequalities

/-- Dimension-dependent lower bound on $L_{*-F}(X)$: for $t = \min(m, n) \ge 1$,
$(t - \sqrt{t})\,\sigma_{t - 1}(X) \le L_{*-F}(X)$. -/
theorem lStarF_ge_min_sub_sqrt_mul {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (ht : 1 ≤ min m n) :
    ((min m n : ℝ) - Real.sqrt (min m n : ℝ)) *
      singularValuesVec X ⟨min m n - 1, Nat.sub_lt ht one_pos⟩ ≤ lStarF X := by
  simpa only [Fintype.card_fin, Nat.cast_min, singularValuesVec_apply, lStarF_def] using
    Matrix.nuclearNorm_sub_frobenius_ge_min X (by simpa only [Fintype.card_fin] using ht)

/-- Dimension-dependent upper bound: $L_{*-F}(X) \le (\sqrt{\min(m, n)} - 1)\,\|X\|_F$. -/
theorem lStarF_le_sqrt_min_sub_one_mul {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    lStarF X ≤ (Real.sqrt (min m n : ℝ) - 1) * frobNorm X := by
  simpa only [Fintype.card_fin, Nat.cast_min, lStarF_def, frobNorm_def] using
    Matrix.nuclearNorm_sub_frobenius_le_min X

/-- Rank-dependent lower bound: when $\mathrm{rank}(X) > 0$,
$(\mathrm{rank}(X) - \sqrt{\mathrm{rank}(X)})\,\sigma_{\min > 0}(X) \le L_{*-F}(X)$. -/
theorem lStarF_ge_rank_sub_sqrt_mul {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} (hr : 0 < X.rank) :
    ((X.rank : ℝ) - Real.sqrt (X.rank : ℝ)) * minPosSingularValueVec X ≤ lStarF X := by
  rw [minPosSingularValueVec_def, dite_eq_left hr, singularValuesVec_apply, lStarF_def]
  exact Matrix.nuclearNorm_sub_frobenius_ge_of_rank_pos X hr

/-- Rank-dependent upper bound: $L_{*-F}(X) \le (\sqrt{\mathrm{rank}(X)} - 1)\,\|X\|_F$. -/
theorem lStarF_le_sqrt_rank_sub_one_mul {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    lStarF X ≤ (Real.sqrt (X.rank : ℝ) - 1) * frobNorm X := lStarF_le_of_rank_le X le_rfl

/-- Rank-one rigidity for nonzero matrices: if $X \ne 0$, then
$L_{*-F}(X) = 0 \iff \mathrm{rank}(X) = 1$. -/
theorem lStarF_eq_zero_iff_rank_eq_one {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} (hX : X ≠ 0) :
    lStarF X = 0 ↔ X.rank = 1 := by
  rw [lStarF_def]; exact Matrix.nuclearNorm_sub_frobenius_eq_zero_iff hX

end GapInequalities

section OrthogonalityPolarization

/-- Candès–Plan orthogonality bound: if $\langle X, X'\rangle = 0$, $\mathrm{rank}(X) \le r$, and
$\mathrm{rank}(X') \le r'$, then
$|\langle A(X), A(X')\rangle| \le \delta_{r + r'} \|X\|_F \|X'\|_F$. -/
theorem abs_inner_apply_le_of_rank_le {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)) {r r' : ℕ}
    {X X' : Matrix (Fin m) (Fin n) ℝ} (horth : ⟪X, X'⟫_ℝ = 0)
    (hr : X.rank ≤ r) (hr' : X'.rank ≤ r') :
    |⟪A X, A X'⟫_ℝ| ≤ Matrix.rankIsometryConstant A (r + r') * frobNorm X * frobNorm X' := by
  rw [frobNorm_def, frobNorm_def]
  exact Matrix.rankIsometryConstant_abs_inner_le A r r' hr hr' horth

end OrthogonalityPolarization

/-! ### 3. Minimax Block-Rank Split Identity -/

section MinimaxRankSplit

/-- Optimal minimax rank-split parameter $\max(r + \lfloor (3k + 1) / 2 \rfloor, 2k)$. -/
def mnOptimalBound (r k : ℕ) : ℕ := max (r + (3 * k + 1) / 2) (2 * k)

/-- Definitional unfolding of `LowRankLStarF.mnOptimalBound`. -/
theorem mnOptimalBound_def (r k : ℕ) : mnOptimalBound r k = max (r + (3 * k + 1) / 2) (2 * k) := rfl

/-- Exact natural-division evaluation of $\lceil \frac{3}{2} k \rceil$ over $\mathbb{R}$. -/
@[simp, grind =]
theorem ceil_three_halves_mul (k : ℕ) : ⌈(3 / 2 : ℝ) * (k : ℝ)⌉₊ = (3 * k + 1) / 2 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hpos : (3 * k + 1) / 2 ≠ 0 := by omega
    have hge1 : 1 ≤ (3 * k + 1) / 2 := by omega
    have hlo : (3 : ℝ) * k ≤ 2 * (((3 * k + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 3 * k ≤ 2 * ((3 * k + 1) / 2))
    have hhi : (2 : ℝ) * (((3 * k + 1) / 2 : ℕ) : ℝ) ≤ 3 * k + 1 := by
      exact_mod_cast (by omega : 2 * ((3 * k + 1) / 2) ≤ 3 * k + 1)
    rw [Nat.ceil_eq_iff hpos, Nat.cast_sub hge1, Nat.cast_one]; constructor <;> linarith

/-- Exact natural-division evaluation of $\lceil \frac{3k}{2} \rceil$ over $\mathbb{Q}$. -/
@[simp, grind =]
theorem ceil_three_halves_mul_rat (k : ℕ) : ⌈(3 * (k : ℚ)) / 2⌉₊ = (3 * k + 1) / 2 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hpos : (3 * k + 1) / 2 ≠ 0 := by omega
    have hge1 : 1 ≤ (3 * k + 1) / 2 := by omega
    have hlo : (3 : ℚ) * k ≤ 2 * (((3 * k + 1) / 2 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : 3 * k ≤ 2 * ((3 * k + 1) / 2))
    have hhi : (2 : ℚ) * (((3 * k + 1) / 2 : ℕ) : ℚ) ≤ 3 * k + 1 := by
      exact_mod_cast (by omega : 2 * ((3 * k + 1) / 2) ≤ 3 * k + 1)
    rw [Nat.ceil_eq_iff hpos, Nat.cast_sub hge1, Nat.cast_one]; constructor <;> linarith

/-- Equivalence between `mnOptimalBound r k` and $\max(r + \lceil \frac{3}{2} k \rceil, 2k)$. -/
theorem mnOptimalBound_eq_max_ceil (r k : ℕ) :
    mnOptimalBound r k = max (r + ⌈(3 / 2 : ℝ) * (k : ℝ)⌉₊) (2 * k) := by
  rw [ceil_three_halves_mul, mnOptimalBound_def]

/-- Lower bound for every rank split $m_1 + m_2 = r$, $n_1 + n_2 = r$. -/
theorem le_max_mnSplit {m₁ m₂ n₁ n₂ r k : ℕ} (hm : m₁ + m₂ = r) (hn : n₁ + n₂ = r) :
    max (r + (3 * k + 1) / 2) (2 * k) ≤ max (m₁ + n₁ + k) (m₂ + n₂ + 2 * k) := by omega

/-- Attainment of the minimax rank-split bound for all $r, k \in \mathbb{N}$. -/
theorem exists_mnSplit_eq (r k : ℕ) :
    ∃ m₁ m₂ n₁ n₂ : ℕ, m₁ + m₂ = r ∧ n₁ + n₂ = r ∧
      max (m₁ + n₁ + k) (m₂ + n₂ + 2 * k) = max (r + (3 * k + 1) / 2) (2 * k) :=
  ⟨r, 0, min r ((k + 1) / 2), r - min r ((k + 1) / 2), by omega⟩

/-- Least-element formulation of the minimax rank-split identity. -/
theorem isLeast_mnSplit (r k : ℕ) :
    IsLeast {M : ℕ | ∃ m₁ m₂ n₁ n₂ : ℕ, m₁ + m₂ = r ∧ n₁ + n₂ = r ∧
      M = max (m₁ + n₁ + k) (m₂ + n₂ + 2 * k)} (max (r + (3 * k + 1) / 2) (2 * k)) := by
  refine ⟨?_, fun M ⟨m₁, m₂, n₁, n₂, hm, hn, hM⟩ ↦ hM ▸ le_max_mnSplit hm hn⟩
  obtain ⟨m₁, m₂, n₁, n₂, hm, hn, heq⟩ := exists_mnSplit_eq r k
  exact ⟨m₁, m₂, n₁, n₂, hm, hn, heq.symm⟩

/-- Infimum formulation of the minimax rank-split identity. -/
theorem sInf_mnSplit (r k : ℕ) :
    sInf {M : ℕ | ∃ m₁ m₂ n₁ n₂ : ℕ, m₁ + m₂ = r ∧ n₁ + n₂ = r ∧
      M = max (m₁ + n₁ + k) (m₂ + n₂ + 2 * k)} = max (r + (3 * k + 1) / 2) (2 * k) :=
  (isLeast_mnSplit r k).csInf_eq

end MinimaxRankSplit

/-! ### 4. Constrained Recovery Constants -/

section RecoveryConstants

variable {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))

/-- Contraction ratio $\beta$ governing constrained $L_{*-F}$ recovery at rank $r$ and block $k$. -/
noncomputable def constrainedBeta (r k : ℕ) : ℝ :=
  Real.sqrt 2 * Matrix.rankIsometryConstant A (max (r + (3 * k + 1) / 2) (2 * k)) *
    (Real.sqrt (2 * r) + 1) / ((1 - Matrix.rankIsometryConstant A (2 * r + k)) * (Real.sqrt k - 1))

/-- Definitional unfolding of `LowRankLStarF.constrainedBeta`. -/
theorem constrainedBeta_def (r k : ℕ) :
    constrainedBeta A r k =
      Real.sqrt 2 * Matrix.rankIsometryConstant A (max (r + (3 * k + 1) / 2) (2 * k)) *
        (Real.sqrt (2 * r) + 1) /
        ((1 - Matrix.rankIsometryConstant A (2 * r + k)) * (Real.sqrt k - 1)) := rfl

/-- Ceiling-form expression for `constrainedBeta` matching $\lceil \frac{3}{2} k \rceil$. -/
theorem constrainedBeta_eq_ceil (r k : ℕ) :
    constrainedBeta A r k =
      Real.sqrt 2 * Matrix.rankIsometryConstant A (max (r + ⌈(3 / 2 : ℝ) * (k : ℝ)⌉₊) (2 * k)) *
        (Real.sqrt (2 * r) + 1) /
        ((1 - Matrix.rankIsometryConstant A (2 * r + k)) * (Real.sqrt k - 1)) := by
  rw [ceil_three_halves_mul, constrainedBeta_def]

/-- Approximation-error multiplier $\alpha$ for constrained $L_{*-F}$ recovery. -/
noncomputable def constrainedAlpha (r k : ℕ) : ℝ :=
  (2 * (Real.sqrt (2 * r) + 1) + 2 * constrainedBeta A r k * (Real.sqrt k - 1)) /
    ((Real.sqrt k - 1) * (1 - constrainedBeta A r k) * (Real.sqrt (2 * r) + 1))

/-- Definitional unfolding of `LowRankLStarF.constrainedAlpha`. -/
theorem constrainedAlpha_def (r k : ℕ) :
    constrainedAlpha A r k =
      (2 * (Real.sqrt (2 * r) + 1) + 2 * constrainedBeta A r k * (Real.sqrt k - 1)) /
        ((Real.sqrt k - 1) * (1 - constrainedBeta A r k) * (Real.sqrt (2 * r) + 1)) := rfl

/-- Noise-amplification multiplier $\bar{\alpha}$ for noisy constrained $L_{*-F}$ recovery. -/
noncomputable def constrainedNoiseAlpha (r k : ℕ) : ℝ :=
  2 * (Real.sqrt k + Real.sqrt (2 * r)) *
    Real.sqrt (1 + Matrix.rankIsometryConstant A (2 * r + k)) /
    ((Real.sqrt k - 1) * (1 - constrainedBeta A r k) *
      (1 - Matrix.rankIsometryConstant A (2 * r + k)))

/-- Definitional unfolding of `LowRankLStarF.constrainedNoiseAlpha`. -/
theorem constrainedNoiseAlpha_def (r k : ℕ) :
    constrainedNoiseAlpha A r k =
      2 * (Real.sqrt k + Real.sqrt (2 * r)) *
        Real.sqrt (1 + Matrix.rankIsometryConstant A (2 * r + k)) /
        ((Real.sqrt k - 1) * (1 - constrainedBeta A r k) *
          (1 - Matrix.rankIsometryConstant A (2 * r + k))) := rfl

/-- Specialized approximation-error multiplier $\hat{\alpha}$ at $k = 2r$ in terms of $\delta_{4r}$.
-/
noncomputable def cor4rAlpha (r : ℕ) : ℝ :=
  (2 + (2 * Real.sqrt 2 - 2) * Matrix.rankIsometryConstant A (4 * r)) /
    ((Real.sqrt (2 * r) - 1) -
      ((Real.sqrt (2 * r) - 1) + Real.sqrt 2 * (Real.sqrt (2 * r) + 1)) *
        Matrix.rankIsometryConstant A (4 * r))

/-- Definitional unfolding of `LowRankLStarF.cor4rAlpha`. -/
theorem cor4rAlpha_def (r : ℕ) :
    cor4rAlpha A r =
      (2 + (2 * Real.sqrt 2 - 2) * Matrix.rankIsometryConstant A (4 * r)) /
        ((Real.sqrt (2 * r) - 1) -
          ((Real.sqrt (2 * r) - 1) + Real.sqrt 2 * (Real.sqrt (2 * r) + 1)) *
            Matrix.rankIsometryConstant A (4 * r)) := rfl

private lemma sqrt_sub_one_pos_of_two_le {k : ℕ} (hk : 2 ≤ k) : 0 < Real.sqrt (k : ℝ) - 1 := by
  have hsq := Real.sqrt_lt_sqrt zero_le_one
    (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hk : (1 : ℝ) < k)
  rw [Real.sqrt_one] at hsq; linarith

/-- Nonnegativity of `constrainedBeta A r k` when $k \ge 2$ and $\delta_{2r + k} < 1$. -/
theorem constrainedBeta_nonneg {r k : ℕ}
    (hk : 2 ≤ k) (hδ : Matrix.rankIsometryConstant A (2 * r + k) < 1) :
    0 ≤ constrainedBeta A r k := by
  rw [constrainedBeta_def]
  have := Matrix.rankIsometryConstant_nonneg A (max (r + (3 * k + 1) / 2) (2 * k))
  have := sub_pos.mpr hδ; have := sqrt_sub_one_pos_of_two_le hk; positivity

/-- Positivity of `constrainedAlpha A r k` when $k \ge 2$, $\delta_{2r + k} < 1$, and $\beta < 1$.
-/
theorem constrainedAlpha_pos {r k : ℕ} (hk : 2 ≤ k)
    (hδ : Matrix.rankIsometryConstant A (2 * r + k) < 1) (hβ : constrainedBeta A r k < 1) :
    0 < constrainedAlpha A r k := by
  have hβ0 := constrainedBeta_nonneg A hk hδ
  have h1 := sqrt_sub_one_pos_of_two_le hk; have h2 := sub_pos.mpr hβ
  have h3 : 0 < Real.sqrt (2 * (r : ℝ)) + 1 := by positivity
  rw [constrainedAlpha_def]; exact div_pos (by nlinarith) (mul_pos (mul_pos h1 h2) h3)

/-- Positivity of `constrainedNoiseAlpha A r k` when $k \ge 2$, $\delta_{2r + k} < 1$, and
$\beta < 1$. -/
theorem constrainedNoiseAlpha_pos {r k : ℕ} (hk : 2 ≤ k)
    (hδ : Matrix.rankIsometryConstant A (2 * r + k) < 1) (hβ : constrainedBeta A r k < 1) :
    0 < constrainedNoiseAlpha A r k := by
  have h1 := sqrt_sub_one_pos_of_two_le hk; have h2 := sub_pos.mpr hβ; have h3 := sub_pos.mpr hδ
  have h4 : 0 < 1 + Matrix.rankIsometryConstant A (2 * r + k) :=
    by linarith [Matrix.rankIsometryConstant_nonneg A (2 * r + k)]
  have h5 : 0 < Real.sqrt (k : ℝ) + Real.sqrt (2 * (r : ℝ)) := by
    have : 0 < Real.sqrt (k : ℝ) := by linarith
    positivity
  rw [constrainedNoiseAlpha_def]
  exact div_pos (mul_pos (mul_pos (by norm_num) h5) (Real.sqrt_pos.mpr h4))
    (mul_pos (mul_pos h1 h2) h3)

private lemma cor4r_params_spec {r : ℕ} (hr : 1 ≤ r)
    (hδ : Matrix.rankIsometryConstant A (4 * r) <
      (Real.sqrt (2 * r) - 1) /
        ((Real.sqrt (2 * r) - 1) + Real.sqrt 2 * (Real.sqrt (2 * r) + 1))) :
    Matrix.rankIsometryConstant A (2 * r + 2 * r) < 1 ∧
      constrainedBeta A r (2 * r) < 1 ∧ constrainedAlpha A r (2 * r) = cor4rAlpha A r := by
  have hk2 : 2 ≤ 2 * r := by omega
  have h2r_eq : 2 * r + 2 * r = 4 * r := by omega
  have hmax_eq : max (r + (3 * (2 * r) + 1) / 2) (2 * (2 * r)) = 4 * r := by omega
  have hcast_2r : ((2 * r : ℕ) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
  let s_minus := Real.sqrt (2 * (r : ℝ)) - 1
  let s_plus := Real.sqrt (2 * (r : ℝ)) + 1
  let δ := Matrix.rankIsometryConstant A (4 * r)
  have hs_minus : 0 < s_minus := by simpa [s_minus, hcast_2r] using sqrt_sub_one_pos_of_two_le hk2
  have hs_plus : 0 < s_plus := by positivity
  have hden_sum : 0 < s_minus + Real.sqrt 2 * s_plus := by positivity
  have hmul_lt : δ * (s_minus + Real.sqrt 2 * s_plus) < s_minus := (lt_div_iff₀ hden_sum).mp hδ
  have hδ_lt_one : δ < 1 := hδ.trans ((div_lt_one hden_sum).mpr (by
    have hpos2 : 0 < Real.sqrt 2 * s_plus := by positivity
    dsimp only [s_minus]; linarith))
  have h1_sub_δ : 0 < 1 - δ := sub_pos.mpr hδ_lt_one
  have hβ_eq : constrainedBeta A r (2 * r) = Real.sqrt 2 * δ * s_plus / ((1 - δ) * s_minus) := by
    rw [constrainedBeta_def, hmax_eq, h2r_eq, hcast_2r]
  have hβ_lt_one : constrainedBeta A r (2 * r) < 1 := by
    rw [hβ_eq, div_lt_one (mul_pos h1_sub_δ hs_minus)]; nlinarith
  refine ⟨by rwa [h2r_eq], hβ_lt_one, ?_⟩
  have h1_sub_β : 0 < 1 - constrainedBeta A r (2 * r) := sub_pos.mpr hβ_lt_one
  have hcor_den : 0 < s_minus - (s_minus + Real.sqrt 2 * s_plus) * δ := by linarith
  have hβ_mul : (1 - δ) * s_minus * constrainedBeta A r (2 * r) = Real.sqrt 2 * δ * s_plus := by
    rw [hβ_eq]; field_simp [h1_sub_δ.ne', hs_minus.ne']
  rw [constrainedAlpha_def, cor4rAlpha_def, hcast_2r]
  change (2 * s_plus + 2 * constrainedBeta A r (2 * r) * s_minus) /
      (s_minus * (1 - constrainedBeta A r (2 * r)) * s_plus) =
    (2 + (2 * Real.sqrt 2 - 2) * δ) / (s_minus - (s_minus + Real.sqrt 2 * s_plus) * δ)
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hs_minus.ne' h1_sub_β.ne') hs_plus.ne') hcor_den.ne']
  apply mul_left_cancel₀ h1_sub_δ.ne'
  calc (1 - δ) * ((2 * s_plus + 2 * constrainedBeta A r (2 * r) * s_minus) *
          (s_minus - (s_minus + Real.sqrt 2 * s_plus) * δ))
      = (2 * (1 - δ) * s_plus + 2 * ((1 - δ) * s_minus * constrainedBeta A r (2 * r))) *
          (s_minus - (s_minus + Real.sqrt 2 * s_plus) * δ) := by ring
    _ = (2 + (2 * Real.sqrt 2 - 2) * δ) *
          ((1 - δ) * s_minus - (1 - δ) * s_minus * constrainedBeta A r (2 * r)) * s_plus := by
        rw [hβ_mul]; ring
    _ = (1 - δ) * ((2 + (2 * Real.sqrt 2 - 2) * δ) *
          (s_minus * (1 - constrainedBeta A r (2 * r)) * s_plus)) := by ring

/-- Positivity of `cor4rAlpha A r` when $r \ge 1$ and $\delta_{4r}$ obeys the $4r$-RIP bound. -/
theorem cor4rAlpha_pos {r : ℕ} (hr : 1 ≤ r)
    (hδ : Matrix.rankIsometryConstant A (4 * r) <
      (Real.sqrt (2 * r) - 1) /
        ((Real.sqrt (2 * r) - 1) + Real.sqrt 2 * (Real.sqrt (2 * r) + 1))) :
    0 < cor4rAlpha A r := by
  obtain ⟨hδ1, hβ, hα_eq⟩ := cor4r_params_spec A hr hδ
  rw [← hα_eq]; exact constrainedAlpha_pos A (by omega) hδ1 hβ

end RecoveryConstants

/-! ### 5. Block-SVD Decomposition, Singular-Value Chunking, and Main Recovery Theorems -/

section BlockSVDHelpers

private lemma rank_add_le_local {m n : Type*} [Fintype n] (A B : Matrix m n ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private lemma rank_le_of_row_or_col_support {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (R : Finset (Fin m)) (C : Finset (Fin n))
    (hsupp : ∀ i j, M i j ≠ 0 → i ∈ R ∨ j ∈ C) :
    M.rank ≤ R.card + C.card := by
  classical
  let A₁ : Matrix (Fin m) R ℝ := Matrix.of fun i u ↦ if i = u.1 then 1 else 0
  let B₁ : Matrix R (Fin n) ℝ := Matrix.of fun u j ↦ M u.1 j
  let A₂ : Matrix (Fin m) C ℝ := Matrix.of fun i v ↦ if i ∉ R then M i v.1 else 0
  let B₂ : Matrix C (Fin n) ℝ := Matrix.of fun v j ↦ if v.1 = j then 1 else 0
  have hM : M = A₁ * B₁ + A₂ * B₂ := by
    ext i j; rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    have h1 : (∑ u : R, A₁ i u * B₁ u j) = if i ∈ R then M i j else 0 := by
      by_cases hi : i ∈ R
      · rw [ite_eq_left hi, Finset.sum_eq_single ⟨i, hi⟩]
        · simp [A₁, B₁]
        · intro u _ hu; simp [A₁, show i ≠ u.1 from fun h ↦ hu (Subtype.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hi]
        exact Finset.sum_eq_zero fun u _ ↦ by simp [A₁, show i ≠ u.1 from fun h ↦ hi (h ▸ u.2)]
    have h2 : (∑ v : C, A₂ i v * B₂ v j) = if i ∉ R ∧ j ∈ C then M i j else 0 := by
      by_cases hj : j ∈ C
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · by_cases hi : i ∈ R <;> simp [A₂, B₂, hi, hj]
        · intro v _ hv; simp [B₂, show v.1 ≠ j from fun h ↦ hv (Subtype.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right (fun h : i ∉ R ∧ j ∈ C ↦ hj h.2)]
        exact Finset.sum_eq_zero fun v _ ↦ by simp [B₂, show v.1 ≠ j from fun h ↦ hj (h ▸ v.2)]
    rw [h1, h2]
    by_cases hi : i ∈ R
    · simp [hi]
    · by_cases hj : j ∈ C
      · simp [hi, hj]
      · simp only [ite_eq_right hi, hj, and_false, ite_false, add_zero]
        by_contra hne; exact (hsupp i j hne).elim hi hj
  have hr1 : (A₁ * B₁).rank ≤ R.card :=
    (Matrix.rank_mul_le_left A₁ B₁).trans
      (by simpa only [Fintype.card_coe] using A₁.rank_le_card_width)
  have hr2 : (A₂ * B₂).rank ≤ C.card :=
    (Matrix.rank_mul_le_left A₂ B₂).trans
      (by simpa only [Fintype.card_coe] using A₂.rank_le_card_width)
  rw [hM]; exact (rank_add_le_local _ _).trans (Nat.add_le_add hr1 hr2)

private lemma card_filter_interval_le {d a b : ℕ} :
    (Finset.univ.filter fun i : Fin d ↦ a ≤ i.1 ∧ i.1 < a + b).card ≤ b := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin d ↦ i.1 < a)
      (Finset.univ.filter fun i : Fin d ↦ a ≤ i.1 ∧ i.1 < a + b) := by
    rw [Finset.disjoint_filter]; intro _ _ _ _; omega
  have hunion : (Finset.univ.filter fun i : Fin d ↦ i.1 < a) ∪
      (Finset.univ.filter fun i : Fin d ↦ a ≤ i.1 ∧ i.1 < a + b) =
      Finset.univ.filter fun i : Fin d ↦ i.1 < a + b := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Fin.card_filter_val_lt, Fin.card_filter_val_lt] at hcard; omega

private lemma conjOrtho_inv {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (Z : Matrix (Fin m) (Fin n) ℝ) : U * (Uᵀ * Z * V) * Vᵀ = Z := by
  have hUr : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hU
  have hVr : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV
  calc U * (Uᵀ * Z * V) * Vᵀ = (U * Uᵀ) * Z * (V * Vᵀ) := by simp only [Matrix.mul_assoc]
    _ = Z := by rw [hUr, hVr, Matrix.one_mul, Matrix.mul_one]

private lemma frobenius_inner_isometry {m n p q : ℕ} {U : Matrix (Fin m) (Fin p) ℝ}
    {V : Matrix (Fin n) (Fin q) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (M₁ M₂ : Matrix (Fin p) (Fin q) ℝ) : ⟪U * M₁ * Vᵀ, U * M₂ * Vᵀ⟫_ℝ = ⟪M₁, M₂⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial]
  calc ((U * M₁ * Vᵀ)ᵀ * (U * M₂ * Vᵀ)).trace
      = (V * (M₁ᵀ * (Uᵀ * U) * M₂ * Vᵀ)).trace := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = ((M₁ᵀ * M₂) * (Vᵀ * V)).trace := by
        rw [hU, Matrix.mul_one, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = (M₁ᵀ * M₂).trace := by rw [hV, Matrix.mul_one]

private lemma frobenius_inner_eq_zero_of_disjoint_entries {m n : ℕ}
    {M₁ M₂ : Matrix (Fin m) (Fin n) ℝ} (h : ∀ i j, M₁ i j = 0 ∨ M₂ i j = 0) : ⟪M₁, M₂⟫_ℝ = 0 := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace]
  refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [Matrix.transpose_apply]
  rcases h i j with h0 | h0 <;> simp [h0]

private lemma frobNorm_sum_le {ι : Type*} {m n : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin m) (Fin n) ℝ) : frobNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, frobNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (frobNorm_add_le _ _).trans (by linarith)

private lemma lStarF_eq_sub_frobNorm {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    lStarF X = Matrix.nuclearNorm X - frobNorm X := by rw [lStarF_def, frobNorm_def]

private lemma frobNorm_add_sq_of_orth {m n : ℕ} {X Y : Matrix (Fin m) (Fin n) ℝ}
    (h : ⟪X, Y⟫_ℝ = 0) : frobNorm (X + Y) ^ 2 = frobNorm X ^ 2 + frobNorm Y ^ 2 := by
  rw [frobNorm_def, frobNorm_def, frobNorm_def, norm_add_sq_real, h, mul_zero, add_zero]

private lemma frobNorm_isometry {m n p q : ℕ} {U : Matrix (Fin m) (Fin p) ℝ}
    {V : Matrix (Fin n) (Fin q) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (N : Matrix (Fin p) (Fin q) ℝ) : frobNorm (U * N * Vᵀ) = frobNorm N := by
  rw [frobNorm_def, frobNorm_def, Matrix.frobenius_norm_mul_transpose_of_transpose_mul_self hV,
    Matrix.frobenius_norm_mul_left_of_transpose_mul_self hU]

private lemma rankIsometry_frobNorm_bounds {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)) {s : ℕ}
    {U₀ : Matrix (Fin m) (Fin n) ℝ} (hr : U₀.rank ≤ s) :
    ‖A U₀‖ ≤ Real.sqrt (1 + Matrix.rankIsometryConstant A s) * frobNorm U₀ ∧
      (1 - Matrix.rankIsometryConstant A s) * frobNorm U₀ ^ 2 ≤ ‖A U₀‖ ^ 2 := by
  have hrip := Matrix.hasRankRIP_rankIsometryConstant A s
  rw [frobNorm_def]; exact ⟨hrip.norm_le hr, hrip.le_norm_sq hr⟩

private def shiftIso (d r : ℕ) : Matrix (Fin d) (Fin (d - r)) ℝ :=
  Matrix.of fun i i' ↦ if i.1 = r + i'.1 then 1 else 0

private lemma shiftIso_gram {d r : ℕ} (hr : r ≤ d) : (shiftIso d r)ᵀ * shiftIso d r = 1 := by
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply,
    Finset.sum_eq_single ⟨r + a.1, by have := a.2; omega⟩]
  · simp only [Matrix.transpose_apply, shiftIso, Matrix.of_apply, ite_true, one_mul]
    by_cases hab : a = b
    · subst hab; simp
    · simp [Fin.val_ne_of_ne hab, hab]
  · intro i _ hi
    simp [Matrix.transpose_apply, shiftIso, show i.1 ≠ r + a.1 from fun h ↦ hi (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma shiftIso_conj_apply {m n r : ℕ} (hm : r ≤ m) (hn : r ≤ n)
    (N : Matrix (Fin (m - r)) (Fin (n - r)) ℝ) (i : Fin m) (j : Fin n) :
    (shiftIso m r * N * (shiftIso n r)ᵀ) i j =
      if hi : r ≤ i.1 then if hj : r ≤ j.1 then
        N ⟨i.1 - r, by have := i.2; omega⟩ ⟨j.1 - r, by have := j.2; omega⟩ else 0 else 0 := by
  have hleft : ∀ (a : Fin m) (j' : Fin (n - r)), (shiftIso m r * N) a j' =
      if ha : r ≤ a.1 then N ⟨a.1 - r, by have := a.2; omega⟩ j' else 0 := fun a j' ↦ by
    rw [Matrix.mul_apply]; by_cases ha : r ≤ a.1
    · rw [dite_eq_left ha, Finset.sum_eq_single ⟨a.1 - r, by have := a.2; omega⟩]
      · simp [shiftIso, Matrix.of_apply, ite_eq_left (show a.1 = r + (a.1 - r) by omega)]
      · intro i' _ hi'; simp [shiftIso, Matrix.of_apply,
          ite_eq_right (show a.1 ≠ r + i'.1 from fun h ↦ hi' (Fin.ext (by dsimp; omega)))]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dite_eq_right ha]; exact Finset.sum_eq_zero fun i' _ ↦ by
        simp [shiftIso, Matrix.of_apply, ite_eq_right (show a.1 ≠ r + i'.1 by omega)]
  rw [Matrix.mul_apply]; by_cases hi : r ≤ i.1
  · rw [dite_eq_left hi]; by_cases hj : r ≤ j.1
    · rw [dite_eq_left hj, Finset.sum_eq_single ⟨j.1 - r, by have := j.2; omega⟩]
      · rw [hleft i _, dite_eq_left hi]; simp [Matrix.transpose_apply, shiftIso, Matrix.of_apply,
          ite_eq_left (show j.1 = r + (j.1 - r) by omega)]
      · intro j' _ hj'; simp [Matrix.transpose_apply, shiftIso, Matrix.of_apply,
          ite_eq_right (show j.1 ≠ r + j'.1 from fun h ↦ hj' (Fin.ext (by dsimp; omega)))]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dite_eq_right hj]; exact Finset.sum_eq_zero fun j' _ ↦ by
        simp [Matrix.transpose_apply, shiftIso, Matrix.of_apply,
          ite_eq_right (show j.1 ≠ r + j'.1 by omega)]
  · rw [dite_eq_right hi]; exact Finset.sum_eq_zero fun j' _ ↦ by
      rw [hleft i j', dite_eq_right hi, zero_mul]

private def chunkSet (d k : ℕ) (i : Fin ((d - 1) / k + 1)) : Finset (Fin d) :=
  Finset.univ.filter fun p : Fin d ↦ i.1 * k ≤ p.1 ∧ p.1 < (i.1 + 1) * k

@[simp]
private lemma mem_chunkSet_iff {d k : ℕ} {i : Fin ((d - 1) / k + 1)} {p : Fin d} :
    p ∈ chunkSet d k i ↔ i.1 * k ≤ p.1 ∧ p.1 < (i.1 + 1) * k := by simp [chunkSet]

private lemma card_chunkSet_le (d k : ℕ) (i : Fin ((d - 1) / k + 1)) :
    (chunkSet d k i).card ≤ k := by
  simpa only [chunkSet, show (i.1 + 1) * k = i.1 * k + k by ring] using
    card_filter_interval_le (d := d) (a := i.1 * k) (b := k)

private lemma disjoint_chunkSet {d k : ℕ} {i₁ i₂ : Fin ((d - 1) / k + 1)} (hne : i₁ ≠ i₂) :
    Disjoint (chunkSet d k i₁) (chunkSet d k i₂) := by
  rw [Finset.disjoint_left]; intro p h1 h2; rw [mem_chunkSet_iff] at h1 h2
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · exact not_le_of_gt h1.2 ((Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)).trans h2.1)
  · exact not_le_of_gt h2.2 ((Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)).trans h1.1)

private lemma sum_chunkSet_indicator {d k : ℕ} (hk : 1 ≤ k) (s : Fin d → ℝ) (p : Fin d) :
    (∑ i : Fin ((d - 1) / k + 1), if p ∈ chunkSet d k i then s p else 0) = s p := by
  let i₀ : Fin ((d - 1) / k + 1) :=
    ⟨p.1 / k, Nat.lt_succ_of_le (Nat.div_le_div_right (by have := p.2; omega))⟩
  have hi₀ : p ∈ chunkSet d k i₀ := by
    rw [mem_chunkSet_iff]; refine ⟨Nat.div_mul_le_self p.1 k, ?_⟩
    have := Nat.div_add_mod p.1 k; have := Nat.mod_lt p.1 hk
    have : (p.1 / k + 1) * k = k * (p.1 / k) + k := by ring
    dsimp only [i₀]; omega
  rw [Finset.sum_eq_single i₀]
  · exact ite_eq_left hi₀
  · intro i _ hne
    exact ite_eq_right fun hmem ↦ Finset.disjoint_left.mp (disjoint_chunkSet hne) hmem hi₀
  · intro h; exact absurd (Finset.mem_univ _) h

private def svdChunkMat {m' n' : ℕ} (D : Matrix.FullSVD m' n') (k : ℕ)
    (i : Fin ((min m' n' - 1) / k + 1)) : Matrix (Fin m') (Fin n') ℝ :=
  D.U * rectDiag m' n' (fun p ↦ if p ∈ chunkSet (min m' n') k i then D.s p else 0) * D.Vᵀ

private lemma chunk_step_bound {m' n' k : ℕ} (hk2 : 2 ≤ k) {D : Matrix.FullSVD m' n'}
    (hU : D.U ∈ Matrix.orthogonalGroup (Fin m') ℝ) (hV : D.V ∈ Matrix.orthogonalGroup (Fin n') ℝ)
    (hs_nn : ∀ p, 0 ≤ D.s p) (hs_anti : Antitone D.s) (j : Fin ((min m' n' - 1) / k)) :
    (Real.sqrt k - 1) * frobNorm (svdChunkMat D k j.succ) ≤
      lStarF (svdChunkMat D k j.castSucc) := by
  have hsqrt_pos : 0 < Real.sqrt (k : ℝ) - 1 := sqrt_sub_one_pos_of_two_le hk2
  have hj_bound : (j.1 + 1) * k ≤ min m' n' := by
    have h1 : (j.1 + 1) * k ≤ ((min m' n' - 1) / k) * k :=
      Nat.mul_le_mul_right k (Nat.succ_le_of_lt j.2)
    have h2 := Nat.div_mul_le_self (min m' n' - 1) k
    have h3 : k ≤ (j.1 + 1) * k := Nat.le_mul_of_pos_left k (Nat.succ_pos j.1); omega
  let sj : Fin (min k k) → ℝ := fun u ↦ D.s ⟨j.1 * k + u.1, by
    have := u.2.trans_le (min_le_left k k); have : (j.1 + 1) * k = j.1 * k + k := by ring
    omega⟩
  have hsj_nn : ∀ u, 0 ≤ sj u := fun _ ↦ hs_nn _
  have hsj_anti : Antitone sj := fun _ _ hu ↦
    hs_anti (Fin.mk_le_mk.mpr (by have : _ ≤ _ := hu; omega))
  let Mj : Matrix (Fin k) (Fin k) ℝ := 1 * rectDiag k k sj * (1 : Matrix (Fin k) (Fin k) ℝ)ᵀ
  let Dj : Matrix.FullSVD k k := ⟨1, sj, 1⟩
  have hDj : Dj.IsFullSVD Mj := (Matrix.FullSVD.isFullSVD_def Dj Mj).mpr ⟨one_mem _, one_mem _,
    hsj_nn, hsj_anti, by rw [Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_eq_rectDiag]⟩
  let u_last : Fin (min k k) := ⟨k - 1, by omega⟩
  have hgap_Mj : ((k : ℝ) - Real.sqrt k) * sj u_last ≤ lStarF Mj := by
    have hg := lStarF_ge_min_sub_sqrt_mul Mj (by omega : 1 ≤ min k k)
    have hidx : (⟨min k k - 1, Nat.sub_lt (by omega : 1 ≤ min k k) one_pos⟩ : Fin (min k k)) =
        u_last := Fin.ext (by dsimp [u_last]; omega)
    rw [← fullSVD_s_eq_singularValuesVec hDj, hidx] at hg
    simpa only [Dj, min_self] using hg
  have hlStar_eq : lStarF (svdChunkMat D k j.castSucc) = lStarF Mj := by
    have hnn_i : ∀ p, 0 ≤ (if p ∈ chunkSet (min m' n') k j.castSucc then D.s p else 0) :=
      fun p ↦ by split_ifs <;> first | exact hs_nn p | exact le_rfl
    rw [svdChunkMat, lStarF_mul_rectDiag_mul_transpose hU hV hnn_i,
      lStarF_mul_rectDiag_mul_transpose (one_mem _) (one_mem _) hsj_nn]
    have hreindex : ∀ g : ℝ → ℝ, g 0 = 0 →
        (∑ p : Fin (min m' n'), g (if p ∈ chunkSet (min m' n') k j.castSucc then D.s p else 0)) =
          ∑ u : Fin (min k k), g (sj u) := fun g hg0 ↦ by
      let emb : Fin (min k k) → Fin (min m' n') := fun u ↦ ⟨j.1 * k + u.1, by
        have := u.2.trans_le (min_le_left k k); have : (j.1 + 1) * k = j.1 * k + k := by ring
        omega⟩
      have hemb : Function.Injective emb := fun a b hab ↦
        Fin.ext (by have hv := congrArg Fin.val hab; dsimp only [emb] at hv; omega)
      have himg : Finset.univ.image emb = chunkSet (min m' n') k j.castSucc := by
        ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_chunkSet_iff,
          Fin.val_castSucc]
        have : (j.1 + 1) * k = j.1 * k + k := by ring
        refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨_, _⟩ ↦
          ⟨⟨p.1 - j.1 * k, by omega⟩, Fin.ext (by dsimp only [emb]; omega)⟩⟩
        subst hu; have := u.2.trans_le (min_le_left k k); dsimp only [emb]; omega
      rw [← Finset.sum_subset (Finset.subset_univ (chunkSet (min m' n') k j.castSucc))]
      · conv_lhs => arg 1; rw [← himg]
        rw [Finset.sum_image fun _ _ _ _ hab ↦ hemb hab]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [ite_eq_left (himg ▸ Finset.mem_image_of_mem emb (Finset.mem_univ u))]
      · intro p _ hp; rw [ite_eq_right hp, hg0]
    rw [← hreindex (fun x ↦ x) rfl, ← hreindex (fun x ↦ x ^ 2) (by ring)]
  let cj : ℝ := sj u_last
  have hcj_nn : 0 ≤ cj := hsj_nn u_last
  have hfrob_le : frobNorm (svdChunkMat D k j.succ) ≤ Real.sqrt k * cj := by
    refine (sq_le_sq₀ (frobNorm_nonneg _) (by positivity)).mp ?_
    rw [svdChunkMat, frobNorm_sq_mul_rectDiag_mul_transpose hU hV]
    have hsq_sum : (∑ p : Fin (min m' n'),
        (if p ∈ chunkSet (min m' n') k j.succ then D.s p else 0) ^ 2) =
        ∑ p ∈ chunkSet (min m' n') k j.succ, D.s p ^ 2 := by
      rw [show (∑ p : Fin (min m' n'),
          (if p ∈ chunkSet (min m' n') k j.succ then D.s p else 0) ^ 2) =
          ∑ p, if p ∈ chunkSet (min m' n') k j.succ then D.s p ^ 2 else 0 from
        Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring,
        ← Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ite_eq_right hp]
      exact Finset.sum_congr rfl fun p hp ↦ ite_eq_left hp
    rw [hsq_sum]
    calc ∑ p ∈ chunkSet (min m' n') k j.succ, D.s p ^ 2
        ≤ ∑ _p ∈ chunkSet (min m' n') k j.succ, cj ^ 2 := Finset.sum_le_sum fun p hp ↦ by
            have : (j.1 + 1) * k ≤ p.1 := by simpa [Fin.val_succ] using (mem_chunkSet_iff.mp hp).1
            have : (j.1 + 1) * k = j.1 * k + k := by ring
            exact pow_le_pow_left₀ (hs_nn p) (hs_anti (Fin.mk_le_mk.mpr (by omega))) 2
      _ = ((chunkSet (min m' n') k j.succ).card : ℝ) * cj ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.sqrt k * cj) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_chunkSet_le _ k j.succ))
            (sq_nonneg cj)
  calc (Real.sqrt k - 1) * frobNorm (svdChunkMat D k j.succ)
      ≤ (Real.sqrt k - 1) * (Real.sqrt k * cj) := mul_le_mul_of_nonneg_left hfrob_le hsqrt_pos.le
    _ = ((k : ℝ) - Real.sqrt k) * cj := by
        rw [show (Real.sqrt k - 1) * (Real.sqrt k * cj) =
          (Real.sqrt k * Real.sqrt k - Real.sqrt k) * cj by ring,
          Real.mul_self_sqrt (Nat.cast_nonneg k)]
    _ ≤ lStarF (svdChunkMat D k j.castSucc) := hgap_Mj.trans_eq hlStar_eq.symm

private lemma svdChunkMat_sum {m' n' k : ℕ} {D : Matrix.FullSVD m' n'}
    {Y : Matrix (Fin m') (Fin n') ℝ} (hk1 : 1 ≤ k) (hY_eq : Y = D.U * rectDiag m' n' D.s * D.Vᵀ) :
    ∑ i, svdChunkMat D k i = Y := by
  unfold svdChunkMat
  have hrect : (∑ i : Fin ((min m' n' - 1) / k + 1),
      rectDiag m' n' (fun p ↦ if p ∈ chunkSet (min m' n') k i then D.s p else 0)) =
      rectDiag m' n' D.s := by
    ext a b; rw [Matrix.sum_apply, rectDiag_apply]
    by_cases hab : a.1 = b.1
    · simp only [rectDiag_apply, dite_eq_left hab]
      exact sum_chunkSet_indicator hk1 D.s ⟨a.1, Nat.lt_min.2 ⟨a.2, hab ▸ b.2⟩⟩
    · simp [rectDiag_apply, dite_eq_right hab]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hrect, ← hY_eq]

private lemma svdChunkMat_rank_le {m' n' k : ℕ} {D : Matrix.FullSVD m' n'}
    (hU : D.U ∈ Matrix.orthogonalGroup (Fin m') ℝ) (hV : D.V ∈ Matrix.orthogonalGroup (Fin n') ℝ)
    (i : Fin ((min m' n' - 1) / k + 1)) : (svdChunkMat D k i).rank ≤ k := by
  rw [svdChunkMat, rank_mul_rectDiag_mul_transpose hU hV]
  refine (Finset.card_le_card (t := chunkSet (min m' n') k i) ?_).trans (card_chunkSet_le _ k i)
  intro p hp; rw [Finset.mem_filter] at hp; by_contra hnot; exact hp.2 (ite_eq_right hnot)

private lemma svdChunkMat_orth {m' n' k : ℕ} {D : Matrix.FullSVD m' n'}
    (hU : D.U ∈ Matrix.orthogonalGroup (Fin m') ℝ) (hV : D.V ∈ Matrix.orthogonalGroup (Fin n') ℝ)
    {i₁ i₂ : Fin ((min m' n' - 1) / k + 1)} (hne : i₁ ≠ i₂) :
    ⟪svdChunkMat D k i₁, svdChunkMat D k i₂⟫_ℝ = 0 := by
  rw [svdChunkMat, svdChunkMat, frobenius_inner_mul_rectDiag_mul_transpose hU hV]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  by_cases hp1 : p ∈ chunkSet (min m' n') k i₁
  · rw [ite_eq_left hp1,
      ite_eq_right (Finset.disjoint_left.mp (disjoint_chunkSet hne) hp1), mul_zero]
  · rw [ite_eq_right hp1, zero_mul]

private lemma pure_real_chunk_tail_bound {n : ℕ} {a nnY fnY ly : ℝ} {nn fn gs : Fin (n + 1) → ℝ}
    (ha : 0 < a) (hgs : ∀ i, gs i = nn i - fn i) (hly : ly = nnY - fnY) (hnn : nnY = ∑ i, nn i)
    (hfn : fnY ≤ ∑ i, fn i) (hlast : 0 ≤ gs (Fin.last n))
    (hstep : ∀ j : Fin n, a * fn j.succ ≤ gs j.castSucc) :
    ∑ j : Fin n, fn j.succ ≤ (1 / a) * ly := by
  have hsum : ∑ i, gs i ≤ ly := by
    rw [Finset.sum_congr rfl fun i _ ↦ hgs i, Finset.sum_sub_distrib, ← hnn, hly]
    exact sub_le_sub le_rfl hfn
  rw [one_div, le_inv_mul_iff₀ ha, Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _ ↦ hstep j).trans (le_trans ?_ hsum)
  rw [Fin.sum_univ_castSucc]; exact le_add_of_nonneg_right hlast

private lemma sum_sq_le_sq_sum_nonneg_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ht := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hat, Finset.sum_insert hat, add_sq]
    nlinarith [hf a (Finset.mem_insert_self a t), Finset.sum_nonneg ht, ih ht]

private lemma svdChunkMat_nuclear_eq {m' n' k : ℕ} {D : Matrix.FullSVD m' n'}
    {Y : Matrix (Fin m') (Fin n') ℝ} (hk1 : 1 ≤ k)
    (hU : D.U ∈ Matrix.orthogonalGroup (Fin m') ℝ) (hV : D.V ∈ Matrix.orthogonalGroup (Fin n') ℝ)
    (hs_nn : ∀ p, 0 ≤ D.s p) (hY_eq : Y = D.U * rectDiag m' n' D.s * D.Vᵀ) :
    Matrix.nuclearNorm Y = ∑ i, Matrix.nuclearNorm (svdChunkMat D k i) := by
  conv_lhs => rw [hY_eq]
  rw [nuclearNorm_mul_rectDiag_mul_transpose hU hV hs_nn]
  have hnn_i : ∀ i, Matrix.nuclearNorm (svdChunkMat D k i) =
      ∑ p : Fin (min m' n'), if p ∈ chunkSet (min m' n') k i then D.s p else 0 := fun i ↦ by
    rw [svdChunkMat]; exact nuclearNorm_mul_rectDiag_mul_transpose hU hV fun p ↦ by
      split_ifs <;> first | exact hs_nn p | exact le_rfl
  rw [Finset.sum_congr rfl fun i _ ↦ hnn_i i, Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ (sum_chunkSet_indicator hk1 D.s p).symm

private lemma svdChunkMat_frob_le {m' n' k : ℕ} {D : Matrix.FullSVD m' n'}
    {Y : Matrix (Fin m') (Fin n') ℝ} (hk1 : 1 ≤ k)
    (hU : D.U ∈ Matrix.orthogonalGroup (Fin m') ℝ) (hV : D.V ∈ Matrix.orthogonalGroup (Fin n') ℝ)
    (hY_eq : Y = D.U * rectDiag m' n' D.s * D.Vᵀ) :
    frobNorm Y ≤ ∑ i, frobNorm (svdChunkMat D k i) := by
  refine (sq_le_sq₀ (frobNorm_nonneg Y) (Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _)).mp ?_
  have hY_sq : frobNorm Y ^ 2 = ∑ p : Fin (min m' n'), D.s p ^ 2 := by
    conv_lhs => rw [hY_eq]; exact frobNorm_sq_mul_rectDiag_mul_transpose hU hV D.s
  have hi_sq : ∀ i, frobNorm (svdChunkMat D k i) ^ 2 =
      ∑ p : Fin (min m' n'), if p ∈ chunkSet (min m' n') k i then D.s p ^ 2 else 0 := fun i ↦ by
    rw [svdChunkMat, frobNorm_sq_mul_rectDiag_mul_transpose hU hV]
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
  have hsum_sq : ∑ i, frobNorm (svdChunkMat D k i) ^ 2 = frobNorm Y ^ 2 := by
    rw [hY_sq, Finset.sum_congr rfl fun i _ ↦ hi_sq i, Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ sum_chunkSet_indicator hk1 (fun q ↦ D.s q ^ 2) p
  rw [← hsum_sq]; exact sum_sq_le_sq_sum_nonneg_real Finset.univ fun _ _ ↦ frobNorm_nonneg _

private lemma exists_svd_chunks {m' n' k : ℕ} (hk2 : 2 ≤ k) (Y : Matrix (Fin m') (Fin n') ℝ) :
    ∃ Mchunk : Fin ((min m' n' - 1) / k + 1) → Matrix (Fin m') (Fin n') ℝ,
      (∑ i, Mchunk i = Y) ∧ (∀ i, (Mchunk i).rank ≤ k) ∧
      (∀ {i₁ i₂}, i₁ ≠ i₂ → ⟪Mchunk i₁, Mchunk i₂⟫_ℝ = 0) ∧
      (∑ j : Fin ((min m' n' - 1) / k), frobNorm (Mchunk j.succ) ≤
        (1 / (Real.sqrt k - 1)) * lStarF Y) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD Y
  rcases (Matrix.FullSVD.isFullSVD_def D Y).mp hD with ⟨hU, hV, hs_nn, hs_anti, hY_eq⟩
  rw [Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_eq_rectDiag] at hY_eq
  exact ⟨svdChunkMat D k, svdChunkMat_sum hk1 hY_eq, svdChunkMat_rank_le hU hV,
    fun hne ↦ svdChunkMat_orth hU hV hne,
    pure_real_chunk_tail_bound (sqrt_sub_one_pos_of_two_le hk2)
      (fun i ↦ lStarF_eq_sub_frobNorm (svdChunkMat D k i)) (lStarF_eq_sub_frobNorm Y)
      (svdChunkMat_nuclear_eq hk1 hU hV hs_nn hY_eq) (svdChunkMat_frob_le hk1 hU hV hY_eq)
      (lStarF_nonneg _) (chunk_step_bound hk2 hU hV hs_nn hs_anti)⟩

private lemma svdRankTrunc_mul_bottomRight_eq_zero {m n r : ℕ} {D : Matrix.FullSVD m n}
    (hDU : D.U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hDV : D.V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {W₃ : Matrix (Fin m) (Fin n) ℝ} (hW₃ : ∀ i j, ¬ (r ≤ i.1 ∧ r ≤ j.1) → W₃ i j = 0) :
    (svdRankTrunc D r) * (D.U * W₃ * D.Vᵀ)ᵀ = 0 ∧ (svdRankTrunc D r)ᵀ * (D.U * W₃ * D.Vᵀ) = 0 := by
  have hUl : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hDU
  have hVl : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hDV
  let Rtrunc := rectDiag m n (fun i ↦ if (i : ℕ) < r then D.s i else 0)
  have hRW : Rtrunc * W₃ᵀ = 0 := by
    ext i₁ i₂; rw [Matrix.mul_apply, Matrix.zero_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [Rtrunc, rectDiag_apply, Matrix.transpose_apply]; by_cases h1 : i₁.1 = j.1
    · rw [dite_eq_left h1]; by_cases hj : j.1 < r
      · rw [hW₃ i₂ j (by omega), mul_zero]
      · simp [ite_eq_right (show ¬ (i₁.1 < r) by omega)]
    · simp [dite_eq_right h1]
  have hRtW : Rtruncᵀ * W₃ = 0 := by
    ext j₁ j₂; rw [Matrix.mul_apply, Matrix.zero_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [Rtrunc, Matrix.transpose_apply, rectDiag_apply]; by_cases h1 : i.1 = j₁.1
    · rw [dite_eq_left h1]; by_cases hi : i.1 < r
      · rw [hW₃ i j₂ (by omega), mul_zero]
      · simp [ite_eq_right hi]
    · simp [dite_eq_right h1]
  rw [svdRankTrunc_def]; refine ⟨?_, ?_⟩
  · calc (D.U * Rtrunc * D.Vᵀ) * (D.U * W₃ * D.Vᵀ)ᵀ
        = D.U * (Rtrunc * (D.Vᵀ * D.V) * W₃ᵀ) * D.Uᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 0 := by rw [hVl, Matrix.mul_one, hRW, Matrix.mul_zero, Matrix.zero_mul]
  · calc (D.U * Rtrunc * D.Vᵀ)ᵀ * (D.U * W₃ * D.Vᵀ)
        = D.V * (Rtruncᵀ * (D.Uᵀ * D.U) * W₃) * D.Vᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 0 := by rw [hUl, Matrix.mul_one, hRtW, Matrix.mul_zero, Matrix.zero_mul]

private lemma exists_block_svd_decomp {m n r k m₁ m₂ n₁ n₂ : ℕ}
    {D : Matrix.FullSVD m n} {X₀ : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD X₀)
    (Z : Matrix (Fin m) (Fin n) ℝ) (hm : m₁ + m₂ = r) (hn : n₁ + n₂ = r)
    (hrt : r ≤ min m n) (hk2 : 2 ≤ k) :
    ∃ (Z₁ Z₂ Z₃ : Matrix (Fin m) (Fin n) ℝ)
      (Zchunk : Fin ((min (m - r) (n - r) - 1) / k + 1) → Matrix (Fin m) (Fin n) ℝ),
      Z₁ + Z₂ + Z₃ = Z ∧ (∑ i, Zchunk i = Z₃) ∧
      Z₁.rank ≤ m₁ + n₁ ∧ Z₂.rank ≤ m₂ + n₂ ∧ (Z₁ + Z₂).rank ≤ 2 * r ∧
      (∀ i, (Zchunk i).rank ≤ k) ∧
      ⟪Z₁, Z₂⟫_ℝ = 0 ∧ (∀ i, ⟪Z₁, Zchunk i⟫_ℝ = 0) ∧ (∀ i, ⟪Z₂, Zchunk i⟫_ℝ = 0) ∧
      (∀ {i₁ i₂}, i₁ ≠ i₂ → ⟪Zchunk i₁, Zchunk i₂⟫_ℝ = 0) ∧
      ((svdRankTrunc D r) * Z₃ᵀ = 0 ∧ (svdRankTrunc D r)ᵀ * Z₃ = 0) ∧
      (∑ j : Fin ((min (m - r) (n - r) - 1) / k), frobNorm (Zchunk j.succ) ≤
        (1 / (Real.sqrt k - 1)) * lStarF Z₃) := by
  rcases (Matrix.FullSVD.isFullSVD_def D X₀).mp hD with ⟨hDU, hDV, _, _, _⟩
  have hUl : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hDU
  have hVl : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hDV
  have hmr : r ≤ m := hrt.trans (min_le_left m n)
  have hnr : r ≤ n := hrt.trans (min_le_right m n)
  let W := D.Uᵀ * Z * D.V
  let W₁ := Matrix.of fun (i : Fin m) (j : Fin n) ↦ if i.1 < m₁ ∨ j.1 < n₁ then W i j else 0
  let W₂ := Matrix.of fun (i : Fin m) (j : Fin n) ↦
    if ¬ (i.1 < m₁ ∨ j.1 < n₁) ∧ (i.1 < r ∨ j.1 < r) then W i j else 0
  let W₃ := Matrix.of fun (i : Fin m) (j : Fin n) ↦ if r ≤ i.1 ∧ r ≤ j.1 then W i j else 0
  let Z₁ := D.U * W₁ * D.Vᵀ; let Z₂ := D.U * W₂ * D.Vᵀ; let Z₃ := D.U * W₃ * D.Vᵀ
  have hW_sum : W₁ + W₂ + W₃ = W := by
    ext i j; simp only [Matrix.add_apply, W₁, W₂, W₃, Matrix.of_apply]
    by_cases h1 : i.1 < m₁ ∨ j.1 < n₁
    · simp [h1, show ¬ (r ≤ i.1 ∧ r ≤ j.1) by omega]
    · by_cases h2 : i.1 < r ∨ j.1 < r
      · simp [h1, h2, show ¬ (r ≤ i.1 ∧ r ≤ j.1) by omega]
      · simp [h1, h2, show r ≤ i.1 ∧ r ≤ j.1 by omega]
  have hZ_sum : Z₁ + Z₂ + Z₃ = Z := by
    dsimp only [Z₁, Z₂, Z₃]
    rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.add_mul, ← Matrix.mul_add, hW_sum]
    exact conjOrtho_inv hDU hDV Z
  have hr_conj : ∀ M : Matrix (Fin m) (Fin n) ℝ, (D.U * M * D.Vᵀ).rank = M.rank := fun M ↦ by
    rw [Matrix.rank_mul_transpose_of_transpose_mul_self hVl,
      Matrix.rank_mul_left_of_transpose_mul_self hUl]
  have hr_Z₁ : Z₁.rank ≤ m₁ + n₁ := by
    rw [hr_conj]
    refine (rank_le_of_row_or_col_support W₁ (Finset.univ.filter fun i : Fin m ↦ i.1 < m₁)
      (Finset.univ.filter fun j : Fin n ↦ j.1 < n₁) fun i j hne ↦ ?_).trans ?_
    · dsimp only [W₁, Matrix.of_apply] at hne; by_cases h : i.1 < m₁ ∨ j.1 < n₁
      · exact h.imp (fun hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
          (fun hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      · exact absurd (ite_eq_right h) hne
    · rw [Fin.card_filter_val_lt, Fin.card_filter_val_lt]
      exact Nat.add_le_add (min_le_right _ _) (min_le_right _ _)
  have hr_Z₂ : Z₂.rank ≤ m₂ + n₂ := by
    rw [hr_conj]
    refine (rank_le_of_row_or_col_support W₂
      (Finset.univ.filter fun i : Fin m ↦ m₁ ≤ i.1 ∧ i.1 < m₁ + m₂)
      (Finset.univ.filter fun j : Fin n ↦ n₁ ≤ j.1 ∧ j.1 < n₁ + n₂) fun i j hne ↦ ?_).trans
      (Nat.add_le_add card_filter_interval_le card_filter_interval_le)
    dsimp only [W₂, Matrix.of_apply] at hne
    by_cases h : ¬ (i.1 < m₁ ∨ j.1 < n₁) ∧ (i.1 < r ∨ j.1 < r)
    · rcases h.2 with hi | hj
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · exact absurd (ite_eq_right h) hne
  have hr_Z12 : (Z₁ + Z₂).rank ≤ 2 * r := by
    rw [show Z₁ + Z₂ = D.U * (W₁ + W₂) * D.Vᵀ by
      dsimp only [Z₁, Z₂]; rw [← Matrix.add_mul, ← Matrix.mul_add], hr_conj]
    refine (rank_le_of_row_or_col_support (W₁ + W₂) (Finset.univ.filter fun i : Fin m ↦ i.1 < r)
      (Finset.univ.filter fun j : Fin n ↦ j.1 < r) fun i j hne ↦ ?_).trans ?_
    · dsimp only [Matrix.add_apply, W₁, W₂, Matrix.of_apply] at hne; by_cases h : i.1 < r ∨ j.1 < r
      · exact h.imp (fun hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
          (fun hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      · rw [ite_eq_right (by omega), ite_eq_right (fun hc ↦ h hc.2), add_zero] at hne
        exact absurd rfl hne
    · rw [Fin.card_filter_val_lt, Fin.card_filter_val_lt]
      have := min_le_right m r; have := min_le_right n r; omega
  let Z₃₃ : Matrix (Fin (m - r)) (Fin (n - r)) ℝ :=
    Matrix.of fun i' j' ↦ W ⟨r + i'.1, by omega⟩ ⟨r + j'.1, by omega⟩
  let Uiso := D.U * shiftIso m r; let Viso := D.V * shiftIso n r
  have hUiso : Uisoᵀ * Uiso = 1 := by
    calc Uisoᵀ * Uiso = (shiftIso m r)ᵀ * (D.Uᵀ * D.U) * shiftIso m r := by
          dsimp only [Uiso]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hUl, Matrix.mul_one, shiftIso_gram hmr]
  have hViso : Visoᵀ * Viso = 1 := by
    calc Visoᵀ * Viso = (shiftIso n r)ᵀ * (D.Vᵀ * D.V) * shiftIso n r := by
          dsimp only [Viso]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hVl, Matrix.mul_one, shiftIso_gram hnr]
  have hZ₃_iso : Uiso * Z₃₃ * Visoᵀ = Z₃ := by
    have hW₃_iso : shiftIso m r * Z₃₃ * (shiftIso n r)ᵀ = W₃ := by
      ext i j; rw [shiftIso_conj_apply hmr hnr]; simp only [W₃, Z₃₃, Matrix.of_apply]
      by_cases hi : r ≤ i.1
      · rw [dite_eq_left hi]; by_cases hj : r ≤ j.1
        · rw [dite_eq_left hj, ite_eq_left ⟨hi, hj⟩]; congr 1 <;> exact Fin.ext (by dsimp; omega)
        · rw [dite_eq_right hj, ite_eq_right fun h ↦ hj h.2]
      · rw [dite_eq_right hi, ite_eq_right fun h ↦ hi h.1]
    dsimp only [Uiso, Viso, Z₃]
    calc (D.U * shiftIso m r) * Z₃₃ * (D.V * shiftIso n r)ᵀ
        = D.U * (shiftIso m r * Z₃₃ * (shiftIso n r)ᵀ) * D.Vᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = D.U * W₃ * D.Vᵀ := by rw [hW₃_iso]
  obtain ⟨Mchunk, hM_sum, hM_rank, hM_orth, hM_tail⟩ := exists_svd_chunks hk2 Z₃₃
  let Zchunk := fun i ↦ Uiso * Mchunk i * Visoᵀ
  have hfrob_iso : ∀ N, frobNorm (Uiso * N * Visoᵀ) = frobNorm N := frobNorm_isometry hUiso hViso
  have hlStar_Z₃_eq : lStarF Z₃ = lStarF Z₃₃ := by
    rw [← hZ₃_iso, lStarF_eq_sub_frobNorm, lStarF_eq_sub_frobNorm, hfrob_iso,
      Matrix.nuclearNorm_mul_transpose_of_transpose_mul_self hViso,
      Matrix.nuclearNorm_mul_left_of_transpose_mul_self hUiso]
  have horth_Z12 : ⟪Z₁, Z₂⟫_ℝ = 0 := by
    rw [frobenius_inner_isometry hUl hVl]
    refine frobenius_inner_eq_zero_of_disjoint_entries fun i j ↦ ?_
    dsimp only [W₁, W₂, Matrix.of_apply]; by_cases h1 : i.1 < m₁ ∨ j.1 < n₁
    · right; exact ite_eq_right fun hc ↦ hc.1 h1
    · left; exact ite_eq_right h1
  have horth_block_chunk : ∀ (M : Matrix (Fin m) (Fin n) ℝ),
      (∀ i j, r ≤ i.1 ∧ r ≤ j.1 → M i j = 0) → ∀ idx, ⟪D.U * M * D.Vᵀ, Zchunk idx⟫_ℝ = 0 := by
    intro M hM idx
    rw [show Zchunk idx = D.U * (shiftIso m r * Mchunk idx * (shiftIso n r)ᵀ) * D.Vᵀ by
      dsimp only [Zchunk, Uiso, Viso]; simp only [Matrix.transpose_mul, Matrix.mul_assoc],
      frobenius_inner_isometry hUl hVl]
    refine frobenius_inner_eq_zero_of_disjoint_entries fun i j ↦ ?_
    by_cases hij : r ≤ i.1 ∧ r ≤ j.1
    · left; exact hM i j hij
    · right; rw [shiftIso_conj_apply hmr hnr]; by_cases hi : r ≤ i.1
      · rw [dite_eq_left hi, dite_eq_right fun hj ↦ hij ⟨hi, hj⟩]
      · rw [dite_eq_right hi]
  refine ⟨Z₁, Z₂, Z₃, Zchunk, hZ_sum, ?_, hr_Z₁, hr_Z₂, hr_Z12, ?_, horth_Z12, ?_, ?_, ?_,
    svdRankTrunc_mul_bottomRight_eq_zero hDU hDV (fun i j h ↦ ite_eq_right h), ?_⟩
  · dsimp only [Zchunk]; rw [← Matrix.sum_mul, ← Matrix.mul_sum, hM_sum, hZ₃_iso]
  · intro i; dsimp only [Zchunk]
    rw [Matrix.rank_mul_transpose_of_transpose_mul_self hViso,
      Matrix.rank_mul_left_of_transpose_mul_self hUiso]; exact hM_rank i
  · exact horth_block_chunk W₁ fun i j hij ↦ ite_eq_right (by omega)
  · exact horth_block_chunk W₂ fun i j hij ↦ ite_eq_right (by omega)
  · intro i₁ i₂ hne; dsimp only [Zchunk]; rw [frobenius_inner_isometry hUiso hViso]
    exact hM_orth hne
  · rw [Finset.sum_congr rfl fun j _ ↦ hfrob_iso (Mchunk j.succ), hlStar_Z₃_eq]; exact hM_tail

private lemma recovery_scalar_solve {m n l r k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)) {u st z xrc ε : ℝ} (hk2 : 2 ≤ k)
    (hδ1 : Matrix.rankIsometryConstant A (2 * r + k) < 1) (hβ : constrainedBeta A r k < 1)
    (hst : st ≤ (Real.sqrt (2 * r) + 1) / (Real.sqrt k - 1) * u + 2 / (Real.sqrt k - 1) * xrc)
    (hu_lin : (1 - Matrix.rankIsometryConstant A (2 * r + k)) * u ≤
      Real.sqrt 2 * Matrix.rankIsometryConstant A (max (r + (3 * k + 1) / 2) (2 * k)) * st +
        2 * Real.sqrt (1 + Matrix.rankIsometryConstant A (2 * r + k)) * ε)
    (hz_tri : z ≤ u + st) :
    z ≤ constrainedAlpha A r k * xrc + constrainedNoiseAlpha A r k * ε := by
  have hsqrt_k : 0 < Real.sqrt (k : ℝ) - 1 := sqrt_sub_one_pos_of_two_le hk2
  have hsqrt_2r : 0 < Real.sqrt (2 * (r : ℝ)) + 1 := by positivity
  let δ2rk := Matrix.rankIsometryConstant A (2 * r + k)
  let δopt := Matrix.rankIsometryConstant A (max (r + (3 * k + 1) / 2) (2 * k))
  have h1_sub_δ : 0 < 1 - δ2rk := sub_pos.mpr hδ1
  have h1_sub_β : 0 < 1 - constrainedBeta A r k := sub_pos.mpr hβ
  have hδopt_nn : 0 ≤ δopt := Matrix.rankIsometryConstant_nonneg A _
  have hβ_rel : Real.sqrt 2 * δopt * ((Real.sqrt (2 * r) + 1) / (Real.sqrt k - 1)) =
      (1 - δ2rk) * constrainedBeta A r k := by
    rw [constrainedBeta_def]; dsimp only [δopt, δ2rk]; field_simp [h1_sub_δ.ne', hsqrt_k.ne']
  have hβ_rel2 : Real.sqrt 2 * δopt * (2 / (Real.sqrt k - 1)) =
      (1 - δ2rk) * (2 * constrainedBeta A r k / (Real.sqrt (2 * r) + 1)) := by
    rw [constrainedBeta_def]; dsimp only [δopt, δ2rk]
    field_simp [h1_sub_δ.ne', hsqrt_k.ne', hsqrt_2r.ne']
  have hu_bound : u ≤
      (2 * constrainedBeta A r k / ((Real.sqrt (2 * r) + 1) * (1 - constrainedBeta A r k))) * xrc +
        (2 * Real.sqrt (1 + δ2rk) / ((1 - δ2rk) * (1 - constrainedBeta A r k))) * ε := by
    have hstep : (1 - δ2rk) * (1 - constrainedBeta A r k) * u ≤
        (1 - δ2rk) * (2 * constrainedBeta A r k / (Real.sqrt (2 * r) + 1)) * xrc +
          2 * Real.sqrt (1 + δ2rk) * ε := by
      have hmul : Real.sqrt 2 * δopt * st ≤ (1 - δ2rk) * constrainedBeta A r k * u +
          (1 - δ2rk) * (2 * constrainedBeta A r k / (Real.sqrt (2 * r) + 1)) * xrc := by
        calc Real.sqrt 2 * δopt * st
            ≤ Real.sqrt 2 * δopt * ((Real.sqrt (2 * r) + 1) / (Real.sqrt k - 1) * u +
                2 / (Real.sqrt k - 1) * xrc) :=
              mul_le_mul_of_nonneg_left hst (mul_nonneg (Real.sqrt_nonneg 2) hδopt_nn)
          _ = (Real.sqrt 2 * δopt * ((Real.sqrt (2 * r) + 1) / (Real.sqrt k - 1))) * u +
                (Real.sqrt 2 * δopt * (2 / (Real.sqrt k - 1))) * xrc := by ring
          _ = _ := by rw [hβ_rel, hβ_rel2]
      linarith [hu_lin, hmul]
    rw [← le_div_iff₀' (mul_pos h1_sub_δ h1_sub_β)] at hstep
    exact hstep.trans_eq (by field_simp [h1_sub_δ.ne', h1_sub_β.ne', hsqrt_2r.ne'])
  have hz_u : z ≤ ((Real.sqrt k + Real.sqrt (2 * r)) / (Real.sqrt k - 1)) * u +
      (2 / (Real.sqrt k - 1)) * xrc := by
    have hcoef : 1 + (Real.sqrt (2 * r) + 1) / (Real.sqrt k - 1) =
        (Real.sqrt k + Real.sqrt (2 * r)) / (Real.sqrt k - 1) := by field_simp [hsqrt_k.ne']; ring
    linarith [hz_tri, hst, show u + (Real.sqrt (2 * r) + 1) / (Real.sqrt k - 1) * u =
      ((Real.sqrt k + Real.sqrt (2 * r)) / (Real.sqrt k - 1)) * u by rw [← hcoef]; ring]
  have hfactor_nn : 0 ≤ (Real.sqrt k + Real.sqrt (2 * r)) / (Real.sqrt k - 1) := by
    have : 0 < Real.sqrt (k : ℝ) := by linarith
    positivity
  have hα_id : ((Real.sqrt k + Real.sqrt (2 * r)) / (Real.sqrt k - 1)) *
      (2 * constrainedBeta A r k / ((Real.sqrt (2 * r) + 1) * (1 - constrainedBeta A r k))) +
      2 / (Real.sqrt k - 1) = constrainedAlpha A r k := by
    rw [constrainedAlpha_def]; field_simp [hsqrt_k.ne', h1_sub_β.ne', hsqrt_2r.ne']; ring
  have hαbar_id : ((Real.sqrt k + Real.sqrt (2 * r)) / (Real.sqrt k - 1)) *
      (2 * Real.sqrt (1 + δ2rk) / ((1 - δ2rk) * (1 - constrainedBeta A r k))) =
      constrainedNoiseAlpha A r k := by
    rw [constrainedNoiseAlpha_def]; dsimp only [δ2rk]
    field_simp [hsqrt_k.ne', h1_sub_β.ne', h1_sub_δ.ne']
  have hmul_u := mul_le_mul_of_nonneg_left hu_bound hfactor_nn
  linarith [hz_u, show ((Real.sqrt k + Real.sqrt (2 * r)) / (Real.sqrt k - 1)) *
      ((2 * constrainedBeta A r k / ((Real.sqrt (2 * r) + 1) * (1 - constrainedBeta A r k))) * xrc +
        (2 * Real.sqrt (1 + δ2rk) / ((1 - δ2rk) * (1 - constrainedBeta A r k))) * ε) +
      (2 / (Real.sqrt k - 1)) * xrc =
      constrainedAlpha A r k * xrc + constrainedNoiseAlpha A r k * ε by
    rw [← hα_id, ← hαbar_id]; ring]

private lemma lStarF_tail_le_of_objective_le {m n r : ℕ}
    {D : Matrix.FullSVD m n} {X₀ Xopt Z₁ Z₂ Z₃ : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsFullSVD X₀) (hZ_sum : Z₁ + Z₂ + Z₃ = Xopt - X₀) (hr_Z12 : (Z₁ + Z₂).rank ≤ 2 * r)
    (horth_trunc : (svdRankTrunc D r) * Z₃ᵀ = 0 ∧ (svdRankTrunc D r)ᵀ * Z₃ = 0)
    (hlStar_le : lStarF Xopt ≤ lStarF X₀) :
    lStarF Z₃ ≤ (Real.sqrt (2 * r) + 1) * frobNorm (Z₁ + Z₂) +
      2 * Matrix.nuclearNorm (X₀ - svdRankTrunc D r) := by
  rcases (Matrix.FullSVD.isFullSVD_def D X₀).mp hD with ⟨hDU, hDV, _, _, hDX₀⟩
  rw [Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_eq_rectDiag] at hDX₀
  let Xrc := X₀ - svdRankTrunc D r
  have hnn_X₀ : Matrix.nuclearNorm X₀ =
      Matrix.nuclearNorm (svdRankTrunc D r) + Matrix.nuclearNorm Xrc := by
    have hXrc_eq : Xrc = D.U * rectDiag m n (fun i ↦ if r ≤ i.1 then D.s i else 0) * D.Vᵀ := by
      dsimp only [Xrc]; conv_lhs => rw [hDX₀]
      rw [svdRankTrunc_def, ← Matrix.sub_mul, ← Matrix.mul_sub, ← map_sub]
      have hvec : (D.s - fun i : Fin (min m n) ↦ if (i : ℕ) < r then D.s i else 0) =
          fun i ↦ if r ≤ i.1 then D.s i else 0 := by
        ext i; by_cases hir : (i : ℕ) < r <;> simp [hir, Nat.not_le.mpr, Nat.le_of_not_lt]
      rw [hvec]
    have hdisj := mul_transpose_rectDiag_eq_zero_of_disjoint hDU hDV
      (σ := fun i ↦ if (i : ℕ) < r then D.s i else 0)
      (γ := fun i ↦ if r ≤ i.1 then D.s i else 0) fun i ↦ by
        by_cases hir : (i : ℕ) < r <;> simp [hir, Nat.not_le.mpr, Nat.le_of_not_lt]
    have hsum_X₀ : svdRankTrunc D r + Xrc = X₀ := add_sub_cancel _ _
    rw [← hsum_X₀, hXrc_eq, svdRankTrunc_def]
    exact Matrix.nuclearNorm_add_eq_of_mul_transpose_eq_zero hdisj.1 hdisj.2
  have hnn_orth := Matrix.nuclearNorm_add_eq_of_mul_transpose_eq_zero horth_trunc.1 horth_trunc.2
  have hdecomp : svdRankTrunc D r + Z₃ = Xopt + (-Xrc) + (-(Z₁ + Z₂)) := by
    dsimp only [Xrc]; rw [show Z₃ = (Xopt - X₀) - (Z₁ + Z₂) by rw [← hZ_sum]; abel]; abel
  have hnn_tri : Matrix.nuclearNorm (svdRankTrunc D r) + Matrix.nuclearNorm Z₃ ≤
      Matrix.nuclearNorm Xopt + Matrix.nuclearNorm Xrc + Matrix.nuclearNorm (Z₁ + Z₂) := by
    rw [← hnn_orth, hdecomp]
    have h1 := Matrix.nuclearNorm_add_le (Xopt + -Xrc) (-(Z₁ + Z₂))
    have h2 := Matrix.nuclearNorm_add_le Xopt (-Xrc)
    rw [Matrix.nuclearNorm_neg] at h1 h2; linarith
  have hfrob_tri : frobNorm Xopt ≤ frobNorm X₀ + frobNorm (Z₁ + Z₂) + frobNorm Z₃ := by
    rw [show Xopt = X₀ + (Z₁ + Z₂) + Z₃ by
      calc Xopt = X₀ + (Xopt - X₀) := (add_sub_cancel X₀ Xopt).symm
        _ = X₀ + (Z₁ + Z₂) + Z₃ := by rw [← hZ_sum]; abel]
    linarith [frobNorm_add_le (X₀ + (Z₁ + Z₂)) Z₃, frobNorm_add_le X₀ (Z₁ + Z₂)]
  have hnn_Z12 : Matrix.nuclearNorm (Z₁ + Z₂) ≤ Real.sqrt (2 * r) * frobNorm (Z₁ + Z₂) := by
    have h := lStarF_le_of_rank_le (Z₁ + Z₂) hr_Z12
    rw [lStarF_eq_sub_frobNorm, Nat.cast_mul, Nat.cast_ofNat] at h; linarith
  rw [lStarF_eq_sub_frobNorm, lStarF_eq_sub_frobNorm] at hlStar_le
  rw [lStarF_eq_sub_frobNorm]; linarith [hnn_X₀]

/-- Core deterministic recovery inequality for any candidate `Xopt` satisfying `‖A Xopt - b‖ ≤ ε`
and `lStarF Xopt ≤ lStarF X₀`, given `‖A X₀ - b‖ ≤ ε`. -/
private lemma frobNorm_sub_le_core_nuclear {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
    (b : EuclideanSpace ℝ (Fin l)) {X₀ Xr Xopt : Matrix (Fin m) (Fin n) ℝ} {r k : ℕ} {ε : ℝ}
    (hrt : r ≤ min m n) (hk2 : 2 ≤ k) (hδ1 : Matrix.rankIsometryConstant A (2 * r + k) < 1)
    (hβ : constrainedBeta A r k < 1) (hfeas0 : ‖A X₀ - b‖ ≤ ε) (hfeas_opt : ‖A Xopt - b‖ ≤ ε)
    (hlStar_le : lStarF Xopt ≤ lStarF X₀) (hXr : IsBestRankApprox X₀ Xr r) :
    frobNorm (X₀ - Xopt) ≤
      constrainedAlpha A r k * Matrix.nuclearNorm (X₀ - Xr) + constrainedNoiseAlpha A r k * ε := by
  obtain ⟨D, hD, rfl⟩ := (isBestRankApprox_def X₀ Xr r).mp hXr
  have hε_nn : 0 ≤ ε := (norm_nonneg _).trans hfeas0
  have hsqrt_k : 0 < Real.sqrt (k : ℝ) - 1 := sqrt_sub_one_pos_of_two_le hk2
  have hsqrt_2r : 0 < Real.sqrt (2 * (r : ℝ)) + 1 := by positivity
  obtain ⟨m₁, m₂, n₁, n₂, hm, hn, hsplit⟩ := exists_mnSplit_eq r k
  let Z := Xopt - X₀
  let Xrc := X₀ - svdRankTrunc D r
  obtain ⟨Z₁, Z₂, Z₃, Zchunk, hZ_sum, hZchunk_sum, hr_Z₁, hr_Z₂, hr_Z12, hr_Zchunk,
    horth_Z₁_Z₂, horth_Z₁_chunk, horth_Z₂_chunk, horth_chunks, horth_trunc_Z₃, htail_div⟩ :=
    exists_block_svd_decomp hD Z hm hn hrt hk2
  have hlStar_Z₃ := lStarF_tail_le_of_objective_le hD hZ_sum hr_Z12 horth_trunc_Z₃ hlStar_le
  let hIdx := (min (m - r) (n - r) - 1) / k
  let Stail : ℝ := ∑ j : Fin hIdx, frobNorm (Zchunk j.succ)
  let U₀ := Z₁ + Z₂ + Zchunk 0
  have hr_U₀ : U₀.rank ≤ 2 * r + k :=
    (rank_add_le_local (Z₁ + Z₂) (Zchunk 0)).trans (Nat.add_le_add hr_Z12 (hr_Zchunk 0))
  have hr_Z₂T₀ : (Z₂ + Zchunk 0).rank ≤ m₂ + n₂ + k :=
    (rank_add_le_local Z₂ (Zchunk 0)).trans (Nat.add_le_add hr_Z₂ (hr_Zchunk 0))
  have hfrob_Z12_le_U₀ : frobNorm (Z₁ + Z₂) ≤ frobNorm U₀ := by
    have hpyth := frobNorm_add_sq_of_orth (X := Z₁ + Z₂) (Y := Zchunk 0)
      (by rw [inner_add_left, horth_Z₁_chunk 0, horth_Z₂_chunk 0, add_zero])
    exact (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp
      (by dsimp only [U₀]; linarith [sq_nonneg (frobNorm (Zchunk 0))])
  have hsum_Z1_Z20 : frobNorm Z₁ + frobNorm (Z₂ + Zchunk 0) ≤ Real.sqrt 2 * frobNorm U₀ := by
    have hpyth : frobNorm U₀ ^ 2 = frobNorm Z₁ ^ 2 + frobNorm (Z₂ + Zchunk 0) ^ 2 := by
      rw [show U₀ = Z₁ + (Z₂ + Zchunk 0) from add_assoc _ _ _]
      exact frobNorm_add_sq_of_orth
        (by rw [inner_add_right, horth_Z₁_Z₂, horth_Z₁_chunk 0, add_zero])
    refine (sq_le_sq₀ (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (frobNorm_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hpyth]
    nlinarith [sq_nonneg (frobNorm Z₁ - frobNorm (Z₂ + Zchunk 0))]
  let δopt := Matrix.rankIsometryConstant A (max (r + (3 * k + 1) / 2) (2 * k))
  have hZ_sub_U₀ : Z - U₀ = ∑ j : Fin hIdx, Zchunk j.succ := by
    have hZ₃_sub : Z₃ - Zchunk 0 = ∑ j : Fin hIdx, Zchunk j.succ := by
      rw [← hZchunk_sum, Fin.sum_univ_succ]; abel
    rw [← hZ₃_sub]; dsimp only [U₀]; rw [← hZ_sum]; abel
  have hcross : |⟪A U₀, A (Z - U₀)⟫_ℝ| ≤ Real.sqrt 2 * δopt * frobNorm U₀ * Stail := by
    rw [hZ_sub_U₀, map_sum, show A U₀ = A Z₁ + A (Z₂ + Zchunk 0) by
      dsimp only [U₀]; rw [add_assoc, map_add], inner_add_left, inner_sum, inner_sum]
    have h1 : ∀ j : Fin hIdx, |⟪A Z₁, A (Zchunk j.succ)⟫_ℝ| ≤
        δopt * frobNorm Z₁ * frobNorm (Zchunk j.succ) := fun j ↦ by
      have hb := abs_inner_apply_le_of_rank_le A (horth_Z₁_chunk j.succ) hr_Z₁ (hr_Zchunk j.succ)
      have hm1 : Matrix.rankIsometryConstant A (m₁ + n₁ + k) ≤ δopt := by
        dsimp only [δopt]; rw [← hsplit]
        exact Matrix.monotone_rankIsometryConstant A (le_max_left _ _)
      exact hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hm1 (frobNorm_nonneg _)) (frobNorm_nonneg _))
    have h2 : ∀ j : Fin hIdx, |⟪A (Z₂ + Zchunk 0), A (Zchunk j.succ)⟫_ℝ| ≤
        δopt * frobNorm (Z₂ + Zchunk 0) * frobNorm (Zchunk j.succ) := fun j ↦ by
      have horth_j : ⟪Z₂ + Zchunk 0, Zchunk j.succ⟫_ℝ = 0 := by
        rw [inner_add_left, horth_Z₂_chunk j.succ,
          horth_chunks (Fin.succ_ne_zero j).symm, add_zero]
      have hb := abs_inner_apply_le_of_rank_le A horth_j hr_Z₂T₀ (hr_Zchunk j.succ)
      rw [show m₂ + n₂ + k + k = m₂ + n₂ + 2 * k by omega] at hb
      have hm2 : Matrix.rankIsometryConstant A (m₂ + n₂ + 2 * k) ≤ δopt := by
        dsimp only [δopt]; rw [← hsplit]
        exact Matrix.monotone_rankIsometryConstant A (le_max_right _ _)
      exact hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hm2 (frobNorm_nonneg _)) (frobNorm_nonneg _))
    have habs_add := abs_add_le (∑ j : Fin hIdx, ⟪A Z₁, A (Zchunk j.succ)⟫_ℝ)
      (∑ j : Fin hIdx, ⟪A (Z₂ + Zchunk 0), A (Zchunk j.succ)⟫_ℝ)
    have habs1 := Finset.abs_sum_le_sum_abs (fun j : Fin hIdx ↦ ⟪A Z₁, A (Zchunk j.succ)⟫_ℝ) .univ
    have habs2 := Finset.abs_sum_le_sum_abs
      (fun j : Fin hIdx ↦ ⟪A (Z₂ + Zchunk 0), A (Zchunk j.succ)⟫_ℝ) .univ
    have hsum1 := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ h1 j
    have hsum2 := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ h2 j
    have hlin_sum : (∑ j : Fin hIdx, δopt * frobNorm Z₁ * frobNorm (Zchunk j.succ)) +
        ∑ j : Fin hIdx, δopt * frobNorm (Z₂ + Zchunk 0) * frobNorm (Zchunk j.succ) =
        δopt * (frobNorm Z₁ + frobNorm (Z₂ + Zchunk 0)) * Stail := by
      dsimp only [Stail]; rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    have hStail_nn : 0 ≤ Stail := Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _
    have hδopt_nn : 0 ≤ δopt := Matrix.rankIsometryConstant_nonneg A _
    have hprod := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum_Z1_Z20 hδopt_nn) hStail_nn
    linarith
  let δ2rk := Matrix.rankIsometryConstant A (2 * r + k)
  obtain ⟨hAU₀_up, hAU₀_lo⟩ := rankIsometry_frobNorm_bounds A hr_U₀
  have hU₀_lin : (1 - δ2rk) * frobNorm U₀ ≤
      Real.sqrt 2 * δopt * Stail + 2 * Real.sqrt (1 + δ2rk) * ε := by
    rcases eq_or_lt_of_le (frobNorm_nonneg U₀) with h0 | hpos
    · have : 0 ≤ δopt := Matrix.rankIsometryConstant_nonneg A _
      have : 0 ≤ Stail := Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _
      rw [← h0, mul_zero]; positivity
    · have hAZ : ‖A Z‖ ≤ 2 * ε := by
        rw [show A Z = (A Xopt - b) - (A X₀ - b) by dsimp only [Z]; rw [map_sub]; abel]
        linarith [norm_sub_le (A Xopt - b) (A X₀ - b)]
      have hinner_AZ : ⟪A U₀, A Z⟫_ℝ ≤ 2 * ε * Real.sqrt (1 + δ2rk) * frobNorm U₀ := by
        calc ⟪A U₀, A Z⟫_ℝ ≤ ‖A U₀‖ * ‖A Z‖ := real_inner_le_norm _ _
          _ ≤ (Real.sqrt (1 + δ2rk) * frobNorm U₀) * (2 * ε) :=
              mul_le_mul hAU₀_up hAZ (norm_nonneg _) (by positivity)
          _ = 2 * ε * Real.sqrt (1 + δ2rk) * frobNorm U₀ := by ring
      have hsq_id : ‖A U₀‖ ^ 2 ≤ ⟪A U₀, A Z⟫_ℝ + |⟪A U₀, A (Z - U₀)⟫_ℝ| := by
        have hid : ⟪A U₀, A (Z - U₀)⟫_ℝ = ⟪A U₀, A Z⟫_ℝ - ‖A U₀‖ ^ 2 := by
          rw [map_sub, inner_sub_right, real_inner_self_eq_norm_sq]
        linarith [neg_abs_le ⟪A U₀, A (Z - U₀)⟫_ℝ]
      exact le_of_mul_le_mul_left (a := frobNorm U₀)
        (by nlinarith [hAU₀_lo, hsq_id, hinner_AZ, hcross]) hpos
  have hStail_U₀ : Stail ≤
      (Real.sqrt (2 * r) + 1) / (Real.sqrt k - 1) * frobNorm U₀ +
        2 / (Real.sqrt k - 1) * Matrix.nuclearNorm Xrc := by
    have h1 : Stail ≤ (Real.sqrt (2 * r) + 1) / (Real.sqrt k - 1) * frobNorm (Z₁ + Z₂) +
        2 / (Real.sqrt k - 1) * Matrix.nuclearNorm Xrc := by
      calc Stail ≤ (1 / (Real.sqrt k - 1)) * lStarF Z₃ := htail_div
        _ ≤ (1 / (Real.sqrt k - 1)) *
              ((Real.sqrt (2 * r) + 1) * frobNorm (Z₁ + Z₂) + 2 * Matrix.nuclearNorm Xrc) :=
            mul_le_mul_of_nonneg_left hlStar_Z₃ (by positivity)
        _ = (Real.sqrt (2 * r) + 1) / (Real.sqrt k - 1) * frobNorm (Z₁ + Z₂) +
              2 / (Real.sqrt k - 1) * Matrix.nuclearNorm Xrc := by ring
    linarith [mul_le_mul_of_nonneg_left hfrob_Z12_le_U₀ (div_nonneg hsqrt_2r.le hsqrt_k.le)]
  have hZ_tri : frobNorm Z ≤ frobNorm U₀ + Stail := by
    rw [show Z = U₀ + ∑ j : Fin hIdx, Zchunk j.succ by rw [← hZ_sub_U₀]; abel]
    linarith [frobNorm_add_le U₀ (∑ j : Fin hIdx, Zchunk j.succ),
      frobNorm_sum_le Finset.univ (fun j : Fin hIdx ↦ Zchunk j.succ)]
  rw [frobNorm_sub_comm]
  exact recovery_scalar_solve A hk2 hδ1 hβ hStail_U₀ hU₀_lin hZ_tri

end BlockSVDHelpers

section ZeroNoiseBridge

/-- Noisy residual-ball feasibility at $\varepsilon = 0$ coincides with $A(X) = b$. -/
@[grind =]
theorem mem_noisyFeasibleSet_zero_iff {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {X : Matrix (Fin m) (Fin n) ℝ} :
    X ∈ noisyFeasibleSet A b 0 ↔ X ∈ feasibleSet A b := by
  rw [mem_noisyFeasibleSet_iff, mem_feasibleSet_iff, norm_le_zero_iff, sub_eq_zero]

/-- Noisy constrained $L_{*-F}$ optimality at $\varepsilon = 0$ coincides with exact optimality. -/
@[grind =]
theorem isNoisyLStarFSol_zero_iff {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {X : Matrix (Fin m) (Fin n) ℝ} :
    IsNoisyLStarFSol A b 0 X ↔ IsExactLStarFSol A b X := by
  simp only [isNoisyLStarFSol_def, isExactLStarFSol_def, mem_noisyFeasibleSet_zero_iff]

end ZeroNoiseBridge

section MainRecoveryTheorems

variable {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
  (b : EuclideanSpace ℝ (Fin l))

/-- **Noisy constrained $L_{*-F}$ recovery (nuclear-norm tail form)**: if
$\|A(X^o) - b\|_2 \le \varepsilon$, $r \le \min(m, n)$, $k \ge 2$, $\delta_{2r + k} < 1$, and
$\beta < 1$, then every noisy optimal solution $X^{\mathrm{opt}}$ satisfies
$\|X^o - X^{\mathrm{opt}}\|_F \le \alpha \|X^o - X^o_r\|_* + \bar{\alpha}\varepsilon$ for any best
rank-$r$ SVD approximation $X^o_r$ of $X^o$. -/
theorem frobNorm_sub_le_of_isNoisyLStarFSol_nuclear {X₀ Xr Xopt : Matrix (Fin m) (Fin n) ℝ}
    {r k : ℕ} {ε : ℝ} (hrt : r ≤ min m n) (hk2 : 2 ≤ k)
    (hδ1 : Matrix.rankIsometryConstant A (2 * r + k) < 1) (hβ : constrainedBeta A r k < 1)
    (hfeas0 : ‖A X₀ - b‖ ≤ ε) (hXr : IsBestRankApprox X₀ Xr r)
    (hopt : IsNoisyLStarFSol A b ε Xopt) :
    frobNorm (X₀ - Xopt) ≤
      constrainedAlpha A r k * Matrix.nuclearNorm (X₀ - Xr) + constrainedNoiseAlpha A r k * ε := by
  rcases (isNoisyLStarFSol_def A b ε Xopt).mp hopt with ⟨hfeas_opt, hmin⟩
  exact frobNorm_sub_le_core_nuclear A b hrt hk2 hδ1 hβ hfeas0
    (mem_noisyFeasibleSet_iff.mp hfeas_opt) (hmin X₀ (mem_noisyFeasibleSet_iff.mpr hfeas0)) hXr

/-- **Noisy constrained $L_{*-F}$ recovery (Frobenius-norm tail form)**: under the noisy recovery
assumptions, $\|X^o - X^{\mathrm{opt}}\|_F \le \alpha \sqrt{\min(m, n) - r}\,\|X^o - X^o_r\|_F +
\bar{\alpha}\varepsilon$. -/
theorem frobNorm_sub_le_of_isNoisyLStarFSol {X₀ Xr Xopt : Matrix (Fin m) (Fin n) ℝ}
    {r k : ℕ} {ε : ℝ} (hrt : r ≤ min m n) (hk2 : 2 ≤ k)
    (hδ1 : Matrix.rankIsometryConstant A (2 * r + k) < 1) (hβ : constrainedBeta A r k < 1)
    (hfeas0 : ‖A X₀ - b‖ ≤ ε) (hXr : IsBestRankApprox X₀ Xr r)
    (hopt : IsNoisyLStarFSol A b ε Xopt) :
    frobNorm (X₀ - Xopt) ≤
      constrainedAlpha A r k * Real.sqrt ((min m n - r : ℕ) : ℝ) * frobNorm (X₀ - Xr) +
        constrainedNoiseAlpha A r k * ε := by
  have h1 := frobNorm_sub_le_of_isNoisyLStarFSol_nuclear A b hrt hk2 hδ1 hβ hfeas0 hXr hopt
  obtain ⟨D, hD, hXr_eq⟩ := (isBestRankApprox_def X₀ Xr r).mp hXr
  have h2 := hXr_eq ▸ nuclearNorm_sub_svdRankTrunc_le_sqrt_mul_frobNorm hD r
  linarith [mul_le_mul_of_nonneg_left h2 (constrainedAlpha_pos A hk2 hδ1 hβ).le]

/-- **Noisy constrained $L_{*-F}$ recovery for low-rank signals**: when $\mathrm{rank}(X^o) \le r$,
every noisy optimal solution satisfies $\|X^o - X^{\mathrm{opt}}\|_F \le \bar{\alpha}\varepsilon$.
-/
theorem frobNorm_sub_le_of_isNoisyLStarFSol_of_rank_le {X₀ Xopt : Matrix (Fin m) (Fin n) ℝ}
    {r k : ℕ} {ε : ℝ} (hrt : r ≤ min m n) (hk2 : 2 ≤ k)
    (hδ1 : Matrix.rankIsometryConstant A (2 * r + k) < 1) (hβ : constrainedBeta A r k < 1)
    (hfeas0 : ‖A X₀ - b‖ ≤ ε) (hrX : X₀.rank ≤ r) (hopt : IsNoisyLStarFSol A b ε Xopt) :
    frobNorm (X₀ - Xopt) ≤ constrainedNoiseAlpha A r k * ε := by
  have hb := frobNorm_sub_le_of_isNoisyLStarFSol_nuclear A b hrt hk2 hδ1 hβ hfeas0
    (isBestRankApprox_canonicalBestRankApprox X₀ r) hopt
  rwa [canonicalBestRankApprox_def,
    sub_svdRankTrunc_eq_zero_of_rank_le (Matrix.isFullSVD_canonicalFullSVD X₀) hrX,
    Matrix.nuclearNorm_zero, mul_zero, zero_add] at hb

/-- **Exact constrained $L_{*-F}$ recovery (nuclear-norm tail form)**: if $A(X^o) = b$,
$r \le \min(m, n)$, $k \ge 2$, $\delta_{2r + k} < 1$, and $\beta < 1$, then every optimal solution
$\hat{X}$ satisfies $\|X^o - \hat{X}\|_F \le \alpha \|X^o - X^o_r\|_*$ for any best rank-$r$ SVD
approximation $X^o_r$ of $X^o$. -/
theorem frobNorm_sub_le_of_isExactLStarFSol_nuclear {X₀ Xr Xhat : Matrix (Fin m) (Fin n) ℝ}
    {r k : ℕ} (hrt : r ≤ min m n) (hk2 : 2 ≤ k)
    (hδ1 : Matrix.rankIsometryConstant A (2 * r + k) < 1) (hβ : constrainedBeta A r k < 1)
    (hfeas0 : A X₀ = b) (hXr : IsBestRankApprox X₀ Xr r) (hopt : IsExactLStarFSol A b Xhat) :
    frobNorm (X₀ - Xhat) ≤ constrainedAlpha A r k * Matrix.nuclearNorm (X₀ - Xr) := by
  simpa only [mul_zero, add_zero] using frobNorm_sub_le_of_isNoisyLStarFSol_nuclear A b hrt hk2
    hδ1 hβ (by simp [hfeas0]) hXr (isNoisyLStarFSol_zero_iff.mpr hopt)

/-- **Exact constrained $L_{*-F}$ recovery (Frobenius-norm tail form)**: under the noiseless
recovery assumptions, $\|X^o - \hat{X}\|_F \le \alpha \sqrt{\min(m, n) - r}\,\|X^o - X^o_r\|_F$. -/
theorem frobNorm_sub_le_of_isExactLStarFSol {X₀ Xr Xhat : Matrix (Fin m) (Fin n) ℝ}
    {r k : ℕ} (hrt : r ≤ min m n) (hk2 : 2 ≤ k)
    (hδ1 : Matrix.rankIsometryConstant A (2 * r + k) < 1) (hβ : constrainedBeta A r k < 1)
    (hfeas0 : A X₀ = b) (hXr : IsBestRankApprox X₀ Xr r) (hopt : IsExactLStarFSol A b Xhat) :
    frobNorm (X₀ - Xhat) ≤
      constrainedAlpha A r k * Real.sqrt ((min m n - r : ℕ) : ℝ) * frobNorm (X₀ - Xr) := by
  simpa only [mul_zero, add_zero] using frobNorm_sub_le_of_isNoisyLStarFSol A b hrt hk2
    hδ1 hβ (by simp [hfeas0]) hXr (isNoisyLStarFSol_zero_iff.mpr hopt)

/-- **Unique exact low-rank recovery via constrained $L_{*-F}$ minimization**: when $A(X^o) = b$,
$\mathrm{rank}(X^o) \le r$, $r \le \min(m, n)$, $k \ge 2$, $\delta_{2r + k} < 1$, and $\beta < 1$,
$X^o$ is the strict unique global minimizer of $L_{*-F}$ over $\{X \mid A(X) = b\}$. -/
theorem isUniqueExactLStarFSol_of_rank_le {X₀ : Matrix (Fin m) (Fin n) ℝ}
    {r k : ℕ} (hrt : r ≤ min m n) (hk2 : 2 ≤ k)
    (hδ1 : Matrix.rankIsometryConstant A (2 * r + k) < 1) (hβ : constrainedBeta A r k < 1)
    (hfeas0 : A X₀ = b) (hrX : X₀.rank ≤ r) : IsUniqueExactLStarFSol A b X₀ := by
  rw [isUniqueExactLStarFSol_def, mem_feasibleSet_iff]
  refine ⟨hfeas0, fun Y hY hne ↦ lt_of_not_ge fun hle ↦ hne ?_⟩
  have hb := frobNorm_sub_le_core_nuclear A b (ε := 0) hrt hk2 hδ1 hβ (by simp [hfeas0])
    (by simp [mem_feasibleSet_iff.mp hY]) hle (isBestRankApprox_canonicalBestRankApprox X₀ r)
  rw [canonicalBestRankApprox_def,
    sub_svdRankTrunc_eq_zero_of_rank_le (Matrix.isFullSVD_canonicalFullSVD X₀) hrX,
    Matrix.nuclearNorm_zero, mul_zero, mul_zero, add_zero] at hb
  exact (sub_eq_zero.mp (frobNorm_eq_zero_iff.mp (le_antisymm hb (frobNorm_nonneg _)))).symm

/-- Every global minimizer $\hat{X}$ of the noiseless constrained $L_{*-F}$ problem equals $X^o$
when $\mathrm{rank}(X^o) \le r$. -/
theorem eq_of_isExactLStarFSol_of_rank_le {X₀ Xhat : Matrix (Fin m) (Fin n) ℝ}
    {r k : ℕ} (hrt : r ≤ min m n) (hk2 : 2 ≤ k)
    (hδ1 : Matrix.rankIsometryConstant A (2 * r + k) < 1) (hβ : constrainedBeta A r k < 1)
    (hfeas0 : A X₀ = b) (hrX : X₀.rank ≤ r) (hopt : IsExactLStarFSol A b Xhat) : Xhat = X₀ := by
  rcases (isUniqueExactLStarFSol_def A b X₀).mp
    (isUniqueExactLStarFSol_of_rank_le A b hrt hk2 hδ1 hβ hfeas0 hrX) with ⟨hX0_mem, hstrict⟩
  rcases (isExactLStarFSol_def A b Xhat).mp hopt with ⟨hXhat_mem, hle⟩
  by_contra hne; exact (lt_irrefl _) ((hstrict Xhat hXhat_mem hne).trans_le (hle X₀ hX0_mem))

/-- **$\delta_{4r}$ recovery guarantee (nuclear-norm tail form)**: if $1 \le r \le \min(m, n)$,
$A(X^o) = b$, and $\delta_{4r} < \frac{\sqrt{2r} - 1}{\sqrt{2r} - 1 + \sqrt{2}(\sqrt{2r} + 1)}$,
then every noiseless optimal solution $\hat{X}$ satisfies
$\|X^o - \hat{X}\|_F \le \hat{\alpha}\,\|X^o - X^o_r\|_*$. -/
theorem frobNorm_sub_le_of_isExactLStarFSol_four_mul_nuclear {X₀ Xr Xhat : Matrix (Fin m) (Fin n) ℝ}
    {r : ℕ} (hr : 1 ≤ r) (hrt : r ≤ min m n)
    (hδ : Matrix.rankIsometryConstant A (4 * r) <
      (Real.sqrt (2 * r) - 1) / ((Real.sqrt (2 * r) - 1) + Real.sqrt 2 * (Real.sqrt (2 * r) + 1)))
    (hfeas0 : A X₀ = b) (hXr : IsBestRankApprox X₀ Xr r) (hopt : IsExactLStarFSol A b Xhat) :
    frobNorm (X₀ - Xhat) ≤ cor4rAlpha A r * Matrix.nuclearNorm (X₀ - Xr) := by
  obtain ⟨hδ1, hβ, hα_eq⟩ := cor4r_params_spec A hr hδ
  rw [← hα_eq]
  exact frobNorm_sub_le_of_isExactLStarFSol_nuclear A b hrt (by omega) hδ1 hβ hfeas0 hXr hopt

/-- **$\delta_{4r}$ recovery guarantee (Frobenius-norm tail form)**: under the $\delta_{4r}$
condition, $\|X^o - \hat{X}\|_F \le \hat{\alpha}\sqrt{\min(m, n) - r}\,\|X^o - X^o_r\|_F$. -/
theorem frobNorm_sub_le_of_isExactLStarFSol_four_mul {X₀ Xr Xhat : Matrix (Fin m) (Fin n) ℝ}
    {r : ℕ} (hr : 1 ≤ r) (hrt : r ≤ min m n)
    (hδ : Matrix.rankIsometryConstant A (4 * r) <
      (Real.sqrt (2 * r) - 1) / ((Real.sqrt (2 * r) - 1) + Real.sqrt 2 * (Real.sqrt (2 * r) + 1)))
    (hfeas0 : A X₀ = b) (hXr : IsBestRankApprox X₀ Xr r) (hopt : IsExactLStarFSol A b Xhat) :
    frobNorm (X₀ - Xhat) ≤
      cor4rAlpha A r * Real.sqrt ((min m n - r : ℕ) : ℝ) * frobNorm (X₀ - Xr) := by
  obtain ⟨hδ1, hβ, hα_eq⟩ := cor4r_params_spec A hr hδ
  rw [← hα_eq]; exact frobNorm_sub_le_of_isExactLStarFSol A b hrt (by omega) hδ1 hβ hfeas0 hXr hopt

/-- **Unique exact low-rank recovery under the $\delta_{4r}$ condition**: if
$1 \le r \le \min(m, n)$, $A(X^o) = b$, $\mathrm{rank}(X^o) \le r$, and
$\delta_{4r} < \frac{\sqrt{2r} - 1}{\sqrt{2r} - 1 + \sqrt{2}(\sqrt{2r} + 1)}$, then $X^o$ is the
strict unique global minimizer of $L_{*-F}$ over $\{X \mid A(X) = b\}$. -/
theorem isUniqueExactLStarFSol_of_rank_le_four_mul {X₀ : Matrix (Fin m) (Fin n) ℝ}
    {r : ℕ} (hr : 1 ≤ r) (hrt : r ≤ min m n)
    (hδ : Matrix.rankIsometryConstant A (4 * r) <
      (Real.sqrt (2 * r) - 1) / ((Real.sqrt (2 * r) - 1) + Real.sqrt 2 * (Real.sqrt (2 * r) + 1)))
    (hfeas0 : A X₀ = b) (hrX : X₀.rank ≤ r) : IsUniqueExactLStarFSol A b X₀ := by
  obtain ⟨hδ1, hβ, _⟩ := cor4r_params_spec A hr hδ
  exact isUniqueExactLStarFSol_of_rank_le A b hrt (by omega) hδ1 hβ hfeas0 hrX

/-- Every global minimizer $\hat{X}$ of the noiseless constrained $L_{*-F}$ problem equals $X^o$
under the $\delta_{4r}$ threshold when $\mathrm{rank}(X^o) \le r$. -/
theorem eq_of_isExactLStarFSol_of_rank_le_four_mul {X₀ Xhat : Matrix (Fin m) (Fin n) ℝ}
    {r : ℕ} (hr : 1 ≤ r) (hrt : r ≤ min m n)
    (hδ : Matrix.rankIsometryConstant A (4 * r) <
      (Real.sqrt (2 * r) - 1) / ((Real.sqrt (2 * r) - 1) + Real.sqrt 2 * (Real.sqrt (2 * r) + 1)))
    (hfeas0 : A X₀ = b) (hrX : X₀.rank ≤ r) (hopt : IsExactLStarFSol A b Xhat) : Xhat = X₀ := by
  obtain ⟨hδ1, hβ, _⟩ := cor4r_params_spec A hr hδ
  exact eq_of_isExactLStarFSol_of_rank_le A b hrt (by omega) hδ1 hβ hfeas0 hrX hopt

end MainRecoveryTheorems

/-- Intended-domain non-vacuity witness on the underdetermined trace-centered projection
`Matrix.traceZeroProjVec 60`: the identity matrix `1 ≠ 0` lies in $\ker(\mathrm{traceZeroProjVec})$,
yet at $r = 2$ we have $\delta_8 = 8 / 60 < 1 / (1 + 3\sqrt{2})$ and every matrix $X_0$ of rank at
most $2$ is the strict unique global minimizer of $L_{*-F}$ over its measurement fiber. -/
theorem isUniqueExactLStarFSol_traceZeroProjVec :
    Matrix.traceZeroProjVec 60 1 = 0 ∧ (1 : Matrix (Fin 60) (Fin 60) ℝ) ≠ 0 ∧
      ∀ X₀ : Matrix (Fin 60) (Fin 60) ℝ, X₀.rank ≤ 2 →
        IsUniqueExactLStarFSol (Matrix.traceZeroProjVec 60)
          (Matrix.traceZeroProjVec 60 X₀) X₀ := by
  refine ⟨?_, ?_, fun X₀ hrX ↦ ?_⟩
  · rw [← norm_eq_zero, Matrix.norm_traceZeroProjVec, norm_eq_zero, Matrix.traceZeroProj_apply,
      Matrix.trace_one, Fintype.card_fin]
    norm_num
  · intro h10
    have h00 := congrFun (congrFun h10 ⟨0, by omega⟩) ⟨0, by omega⟩
    norm_num at h00
  · refine isUniqueExactLStarFSol_of_rank_le_four_mul (Matrix.traceZeroProjVec 60)
      (Matrix.traceZeroProjVec 60 X₀) (by omega) (by omega) ?_ rfl hrX
    rw [Matrix.rankIsometryConstant_traceZeroProjVec,
      Matrix.rankIsometryConstant_traceZeroProj_of_le (by omega) (by omega)]
    have hsqrt4 : Real.sqrt (2 * (2 : ℕ)) = 2 := by
      rw [show (2 * (2 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt2_lt : Real.sqrt 2 < 2 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hden_pos : 0 < (Real.sqrt (2 * (2 : ℕ)) - 1) +
        Real.sqrt 2 * (Real.sqrt (2 * (2 : ℕ)) + 1) := by rw [hsqrt4]; positivity
    rw [lt_div_iff₀ hden_pos, hsqrt4]
    nlinarith

end LowRankLStarF
