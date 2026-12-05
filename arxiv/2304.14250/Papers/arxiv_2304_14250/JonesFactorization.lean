module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. H. Saker, A. I. Saied, R. P. Agarwal,
   "Discrete Rubio de Francia extrapolation theorem via factorization of weights and iterated
   algorithms", arXiv:2304.14250 (v1), https://arxiv.org/abs/2304.14250. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2304_14250.MaximalBounds
public import Papers.arxiv_2304_14250.WeightStructure

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Discrete Peter Jones Factorization of Prefix Muckenhoupt Weights

This file proves the discrete Peter Jones factorization theorem for prefix Muckenhoupt weights on
`ℕ+` ($\mathbb{Z}_+ = \{1, 2, 3, \dots\}$) under standard Lean axioms:

1. **Combined sublinear operator ($2 \le p < \infty$)**: for $w \in \mathcal{A}_p$ with $p \ge 2$,
   we construct $S = S_1 + S_2$ on unweighted $\ell_p$, where
   $S_1 g(k) = w(k)^{-1/(p(p-1))} (\mathcal{M}(|g|^{p-1} w^{1/p})(k))^{1/(p-1)}$ and
   $S_2 g(k) = w(k)^{1/p} \mathcal{M}(|g| w^{-1/p})(k)$, and establish unweighted $\ell_p$
   boundedness (using $\mathcal{A}_p$ and dual $\mathcal{A}_{p'}$ maximal bounds), positive scalar
   homogeneity, and countable series subadditivity (via countable Minkowski on exponent
   $r = p - 1 \ge 1$).
2. **Rubio de Francia eigenbound majorant and conjugate-duality reduction ($1 < p < \infty$)**:
   iterating $S$ on a strictly positive unit-norm sequence produces a positive majorant $\eta$ with
   $S\eta \le 2 B \eta$, yielding $\mathcal{A}_1$ weights $w_1 = \eta^{p-1} w^{1/p}$ and
   $w_2 = \eta w^{-1/p}$ with $w = w_1 w_2^{1-p}$ for $p \ge 2$; conjugate $\mathcal{A}_p$ duality
   then extends the factorization to $1 < p < 2$, completing the equivalence
   $w \in \mathcal{A}_p \iff \exists w_1, w_2 \in \mathcal{A}_1,\; w = w_1 w_2^{1-p}$.
3. **Non-vacuity benchmarks**: explicit verification on `powerWeight (1 / 2)` at $p = 2$ and
   `powerWeight (1 / 4)` at $p = 3 / 2$, both lying strictly outside `IsPrefixA1`.

## Main declarations

- `Papers.«arxiv-2304.14250».IsPrefixAp.exists_isPrefixA1_mul_rpow_of_two_le`
- `Papers.«arxiv-2304.14250».IsPrefixAp.exists_isPrefixA1_mul_rpow`
- `Papers.«arxiv-2304.14250».isPrefixAp_iff_exists_isPrefixA1_mul_rpow`
- `Papers.«arxiv-2304.14250».exists_isPrefixA1_mul_rpow_powerWeight_half`
- `Papers.«arxiv-2304.14250».exists_isPrefixA1_mul_rpow_powerWeight_quarter`

## Source correspondence

- Section 1 (`main.tex`, lines 578–583): Lemma 1.2 part `1)`, the
  discrete Jones factorization equivalence $w \in \mathcal{A}_p \iff \exists w_1, w_2 \in
  \mathcal{A}_1,\; w = w_1 w_2^{1-p}$ for $1 < p < \infty$.

## Statement notes

- None beyond the prefix-interval and weight-positivity normalizations documented in `Defs` and
  `Weights`. Rather than invoking the external citation in the source, the full discrete Peter
  Jones factorization theorem is proved directly under standard Lean axioms.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2304_14250

/-! ### Section 1: Auxiliary sublinear operator `S = S₁ + S₂` in unweighted `ℓ_p` -/

private noncomputable def jonesInputOne (p : ℝ) (w g : ℕ+ → ℝ) (j : ℕ+) : ℝ :=
  |g j| ^ (p - 1) * (w j) ^ (1 / p)

private noncomputable def jonesInputTwo (p : ℝ) (w g : ℕ+ → ℝ) (j : ℕ+) : ℝ :=
  |g j| * (w j) ^ (-(1 / p))

private noncomputable def jonesOpOne (p : ℝ) (w g : ℕ+ → ℝ) (k : ℕ+) : ℝ :=
  (w k) ^ (-(1 / (p * (p - 1)))) * (prefixMaximal (jonesInputOne p w g) k) ^ (1 / (p - 1))

private noncomputable def jonesOpTwo (p : ℝ) (w g : ℕ+ → ℝ) (k : ℕ+) : ℝ :=
  (w k) ^ (1 / p) * prefixMaximal (jonesInputTwo p w g) k

private noncomputable def jonesOp (p : ℝ) (w g : ℕ+ → ℝ) (k : ℕ+) : ℝ :=
  jonesOpOne p w g k + jonesOpTwo p w g k

private noncomputable def jonesOpConst (p : ℝ) (w : ℕ+ → ℝ) : ℝ :=
  (prefixMaximalOpNorm (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1)))) ^ (1 / (p - 1)) +
    prefixMaximalOpNorm p w

private theorem jonesInputOne_nonneg (p : ℝ) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) (g : ℕ+ → ℝ)
    (j : ℕ+) : 0 ≤ jonesInputOne p w g j :=
  mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hw.nonneg j) _)

private theorem jonesInputTwo_nonneg (p : ℝ) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) (g : ℕ+ → ℝ)
    (j : ℕ+) : 0 ≤ jonesInputTwo p w g j :=
  mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hw.nonneg j) _)

private theorem jonesOpOne_nonneg (p : ℝ) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) (g : ℕ+ → ℝ)
    (k : ℕ+) : 0 ≤ jonesOpOne p w g k :=
  mul_nonneg (Real.rpow_nonneg (hw.nonneg k) _)
    (Real.rpow_nonneg (prefixMaximal_nonneg _ k) _)

private theorem jonesOpTwo_nonneg (p : ℝ) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) (g : ℕ+ → ℝ)
    (k : ℕ+) : 0 ≤ jonesOpTwo p w g k :=
  mul_nonneg (Real.rpow_nonneg (hw.nonneg k) _) (prefixMaximal_nonneg _ k)

private theorem jonesOp_nonneg (p : ℝ) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) (g : ℕ+ → ℝ)
    (k : ℕ+) : 0 ≤ jonesOp p w g k :=
  add_nonneg (jonesOpOne_nonneg p hw g k) (jonesOpTwo_nonneg p hw g k)

private theorem jonesOp_iterate_nonneg (p : ℝ) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    {g : ℕ+ → ℝ} (hg : ∀ k : ℕ+, 0 ≤ g k) :
    ∀ (s : ℕ) (k : ℕ+), 0 ≤ (jonesOp p w)^[s] g k
  | 0, k => hg k
  | s + 1, k => by
    rw [Function.iterate_succ_apply']
    exact jonesOp_nonneg p hw _ k

private theorem jonesOpOne_smul_of_nonneg {p : ℝ} (hp : 1 < p) {c : ℝ} (hc : 0 ≤ c)
    (w g : ℕ+ → ℝ) (k : ℕ+) :
    jonesOpOne p w (c • g) k = c * jonesOpOne p w g k := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hin : jonesInputOne p w (c • g) = (c ^ (p - 1)) • jonesInputOne p w g := by
    ext j
    dsimp [jonesInputOne]
    rw [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg (g j)), mul_assoc]
  dsimp [jonesOpOne]
  rw [hin, prefixMaximal_smul, abs_of_nonneg (Real.rpow_nonneg hc _),
    Real.mul_rpow (Real.rpow_nonneg hc _) (prefixMaximal_nonneg _ k),
    ← Real.rpow_mul hc, mul_one_div_cancel hp1.ne', Real.rpow_one]
  ring

private theorem jonesOpTwo_smul_of_nonneg (p : ℝ) {c : ℝ} (hc : 0 ≤ c) (w g : ℕ+ → ℝ)
    (k : ℕ+) : jonesOpTwo p w (c • g) k = c * jonesOpTwo p w g k := by
  have hin : jonesInputTwo p w (c • g) = c • jonesInputTwo p w g := by
    ext j
    dsimp [jonesInputTwo]
    rw [abs_mul, abs_of_nonneg hc, mul_assoc]
  dsimp [jonesOpTwo]
  rw [hin, prefixMaximal_smul, abs_of_nonneg hc]
  ring

private theorem jonesOp_smul_of_nonneg {p : ℝ} (hp : 1 < p) {c : ℝ} (hc : 0 ≤ c)
    (w g : ℕ+ → ℝ) (k : ℕ+) :
    jonesOp p w (c • g) k = c * jonesOp p w g k := by
  dsimp [jonesOp]
  rw [jonesOpOne_smul_of_nonneg hp hc, jonesOpTwo_smul_of_nonneg p hc, mul_add]

private theorem weightedPowerSum_dual_jonesInputOne {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) (g : ℕ+ → ℝ) :
    weightedPowerSum (p / (p - 1)) (fun j ↦ (w j) ^ (1 - p / (p - 1))) (jonesInputOne p w g) =
      weightedPowerSum p (fun _ ↦ 1) g := by
  let p' : ℝ := p / (p - 1)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine weightedPowerSum_congr fun j ↦ ?_
  rw [abs_of_nonneg (jonesInputOne_nonneg p hw g j)]
  dsimp [jonesInputOne]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg (g j)) _) (Real.rpow_nonneg (hw.nonneg j) _),
    ← Real.rpow_mul (abs_nonneg (g j)), ← Real.rpow_mul (hw.nonneg j)]
  have hexp_g : (p - 1) * p' = p := mul_div_cancel₀ p hp1.ne'
  have hexp_w : (1 - p') + (1 / p) * p' = 0 := by
    dsimp [p']
    field_simp [hp0.ne', hp1.ne']
    ring
  rw [hexp_g]
  calc
    (w j) ^ (1 - p') * (|g j| ^ p * (w j) ^ (1 / p * p')) =
        ((w j) ^ (1 - p') * (w j) ^ (1 / p * p')) * |g j| ^ p := by ring
    _ = 1 * |g j| ^ p := by rw [← Real.rpow_add (hw.pos j), hexp_w, Real.rpow_zero]

private theorem weightedPowerSum_jonesOpOne {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) (g : ℕ+ → ℝ) :
    weightedPowerSum p (fun _ ↦ 1) (jonesOpOne p w g) =
      weightedPowerSum (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1)))
        (prefixMaximal (jonesInputOne p w g)) := by
  let p' : ℝ := p / (p - 1)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine weightedPowerSum_congr fun k ↦ ?_
  rw [one_mul, abs_of_nonneg (jonesOpOne_nonneg p hw g k),
    abs_of_nonneg (prefixMaximal_nonneg _ k)]
  dsimp [jonesOpOne]
  rw [Real.mul_rpow (Real.rpow_nonneg (hw.nonneg k) _)
      (Real.rpow_nonneg (prefixMaximal_nonneg _ k) _),
    ← Real.rpow_mul (hw.nonneg k), ← Real.rpow_mul (prefixMaximal_nonneg _ k)]
  have hexp_w : -(1 / (p * (p - 1))) * p = 1 - p' := by
    dsimp [p']
    field_simp [hp0.ne', hp1.ne']
    ring
  have hexp_m : 1 / (p - 1) * p = p' := one_div_mul_eq_div (p - 1) p
  rw [hexp_w, hexp_m]

private theorem weightedLpENorm_jonesOpOne_le {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) (g : ℕ+ → ℝ) :
    weightedLpENorm p (fun _ ↦ 1) (jonesOpOne p w g) ≤
      (prefixMaximalOpENorm (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1)))) ^ (1 / (p - 1)) *
        weightedLpENorm p (fun _ ↦ 1) g := by
  let p' : ℝ := p / (p - 1)
  let σ : ℕ+ → ℝ := fun k ↦ (w k) ^ (1 - p')
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp'0 : 0 < p' := div_pos hp0 hp1
  have hσ_pos : IsPositiveWeight σ := hw.rpow (1 - p')
  have hexp : 1 / p' * (1 / (p - 1)) = 1 / p := by
    dsimp [p']
    field_simp [hp0.ne', hp1.ne']
  have hlhs : weightedLpENorm p (fun _ ↦ 1) (jonesOpOne p w g) =
      (weightedLpENorm p' σ (prefixMaximal (jonesInputOne p w g))) ^ (1 / (p - 1)) := by
    rw [weightedLpENorm_def, weightedLpENorm_def, weightedPowerSum_jonesOpOne hp hw g,
      ← ENNReal.rpow_mul, hexp]
  have hrhs : (weightedLpENorm p' σ (jonesInputOne p w g)) ^ (1 / (p - 1)) =
      weightedLpENorm p (fun _ ↦ 1) g := by
    rw [weightedLpENorm_def, weightedLpENorm_def, weightedPowerSum_dual_jonesInputOne hp hw g,
      ← ENNReal.rpow_mul, hexp]
  rw [hlhs, ← hrhs, ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp1).le]
  exact ENNReal.rpow_le_rpow (weightedLpENorm_prefixMaximal_le hp'0 hσ_pos _)
    (one_div_pos.mpr hp1).le

private theorem weightedLpENorm_jonesInputTwo {p : ℝ} (hp : 0 < p) {w : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) (g : ℕ+ → ℝ) :
    weightedLpENorm p w (jonesInputTwo p w g) = weightedLpENorm p (fun _ ↦ 1) g := by
  refine weightedLpENorm_congr fun j ↦ ?_
  rw [abs_of_nonneg (jonesInputTwo_nonneg p hw g j)]
  dsimp [jonesInputTwo]
  rw [Real.mul_rpow (abs_nonneg (g j)) (Real.rpow_nonneg (hw.nonneg j) _),
    ← Real.rpow_mul (hw.nonneg j), neg_mul, one_div_mul_cancel hp.ne', Real.rpow_neg_one]
  calc
    w j * (|g j| ^ p * (w j)⁻¹) = (w j * (w j)⁻¹) * |g j| ^ p := by ring
    _ = 1 * |g j| ^ p := by rw [mul_inv_cancel₀ (hw.ne_zero j)]

private theorem weightedLpENorm_jonesOpTwo_le {p : ℝ} (hp : 0 < p) {w : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) (g : ℕ+ → ℝ) :
    weightedLpENorm p (fun _ ↦ 1) (jonesOpTwo p w g) ≤
      prefixMaximalOpENorm p w * weightedLpENorm p (fun _ ↦ 1) g := by
  have hlhs : weightedLpENorm p (fun _ ↦ 1) (jonesOpTwo p w g) =
      weightedLpENorm p w (prefixMaximal (jonesInputTwo p w g)) := by
    refine weightedLpENorm_congr fun k ↦ ?_
    rw [one_mul, abs_of_nonneg (jonesOpTwo_nonneg p hw g k),
      abs_of_nonneg (prefixMaximal_nonneg _ k)]
    dsimp [jonesOpTwo]
    rw [Real.mul_rpow (Real.rpow_nonneg (hw.nonneg k) _) (prefixMaximal_nonneg _ k),
      ← Real.rpow_mul (hw.nonneg k), one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [hlhs, ← weightedLpENorm_jonesInputTwo hp hw g]
  exact weightedLpENorm_prefixMaximal_le hp hw _

private theorem one_le_jonesOpConst {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) :
    1 ≤ jonesOpConst p w := by
  have h1 : 1 ≤ prefixMaximalOpNorm p w :=
    one_le_prefixMaximalOpNorm (zero_lt_one.trans hp) hw.isPositiveWeight
      (hw.prefixMaximalOpENorm_lt_top hp)
  have hnn : 0 ≤ (prefixMaximalOpNorm (p / (p - 1))
      (fun k ↦ (w k) ^ (1 - p / (p - 1)))) ^ (1 / (p - 1)) :=
    Real.rpow_nonneg (prefixMaximalOpNorm_nonneg _ _) _
  dsimp [jonesOpConst]
  linarith

private theorem weightedLpENorm_jonesOp_le {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (g : ℕ+ → ℝ) :
    weightedLpENorm p (fun _ ↦ 1) (jonesOp p w g) ≤
      ENNReal.ofReal (jonesOpConst p w) * weightedLpENorm p (fun _ ↦ 1) g := by
  let p' : ℝ := p / (p - 1)
  let σ : ℕ+ → ℝ := fun k ↦ (w k) ^ (1 - p')
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp' : 1 < p' := (one_lt_div hp1).mpr (by linarith)
  have hσ : IsPrefixAp p' σ := (isPrefixAp_dual_iff hp hw.isPositiveWeight).mp hw
  have hfin_w : prefixMaximalOpENorm p w < ⊤ := hw.prefixMaximalOpENorm_lt_top hp
  have hfin_σ : prefixMaximalOpENorm p' σ < ⊤ := hσ.prefixMaximalOpENorm_lt_top hp'
  have hop_σ : (prefixMaximalOpENorm p' σ) ^ (1 / (p - 1)) =
      ENNReal.ofReal ((prefixMaximalOpNorm p' σ) ^ (1 / (p - 1))) := by
    rw [← ofReal_prefixMaximalOpNorm hfin_σ,
      ENNReal.ofReal_rpow_of_nonneg (prefixMaximalOpNorm_nonneg _ _) (one_div_pos.mpr hp1).le]
  have hsum_fn : jonesOp p w g = jonesOpOne p w g + jonesOpTwo p w g := rfl
  rw [hsum_fn]
  calc
    weightedLpENorm p (fun _ ↦ 1) (jonesOpOne p w g + jonesOpTwo p w g) ≤
        weightedLpENorm p (fun _ ↦ 1) (jonesOpOne p w g) +
          weightedLpENorm p (fun _ ↦ 1) (jonesOpTwo p w g) :=
      weightedLpENorm_add_le hp.le (isPositiveWeight_const one_pos) _ _
    _ ≤ ENNReal.ofReal ((prefixMaximalOpNorm p' σ) ^ (1 / (p - 1))) *
          weightedLpENorm p (fun _ ↦ 1) g +
        ENNReal.ofReal (prefixMaximalOpNorm p w) * weightedLpENorm p (fun _ ↦ 1) g := by
      refine add_le_add ?_ ?_
      · rw [← hop_σ]
        exact weightedLpENorm_jonesOpOne_le hp hw.isPositiveWeight g
      · rw [ofReal_prefixMaximalOpNorm hfin_w]
        exact weightedLpENorm_jonesOpTwo_le hp0 hw.isPositiveWeight g
    _ = ENNReal.ofReal (jonesOpConst p w) * weightedLpENorm p (fun _ ↦ 1) g := by
      rw [← add_mul, ← ENNReal.ofReal_add
        (Real.rpow_nonneg (prefixMaximalOpNorm_nonneg _ _) _)
        (prefixMaximalOpNorm_nonneg _ _)]
      rfl

private theorem memWeightedLp_jonesOp {p : ℝ} (hp : 1 < p) {w g : ℕ+ → ℝ} (hw : IsPrefixAp p w)
    (hg : MemWeightedLp p (fun _ ↦ 1) g) :
    MemWeightedLp p (fun _ ↦ 1) (jonesOp p w g) := by
  rw [memWeightedLp_def] at hg ⊢
  exact lt_of_le_of_lt (weightedLpENorm_jonesOp_le hp hw g)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg)

private theorem weightedLpNorm_jonesOp_le {p : ℝ} (hp : 1 < p) {w g : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hg : MemWeightedLp p (fun _ ↦ 1) g) :
    weightedLpNorm p (fun _ ↦ 1) (jonesOp p w g) ≤
      jonesOpConst p w * weightedLpNorm p (fun _ ↦ 1) g := by
  have hfin : ENNReal.ofReal (jonesOpConst p w) * weightedLpENorm p (fun _ ↦ 1) g < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memWeightedLp_def p (fun _ ↦ 1) g |>.mp hg)
  have htr := ENNReal.toReal_mono hfin.ne (weightedLpENorm_jonesOp_le hp hw g)
  have hB_nn : 0 ≤ jonesOpConst p w := zero_le_one.trans (one_le_jonesOpConst hp hw)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB_nn, ← weightedLpNorm_def,
    ← weightedLpNorm_def] at htr

private theorem memWeightedLp_jonesOp_iterate {p : ℝ} (hp : 1 < p) {w g : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hg : MemWeightedLp p (fun _ ↦ 1) g) :
    ∀ s : ℕ, MemWeightedLp p (fun _ ↦ 1) ((jonesOp p w)^[s] g)
  | 0 => hg
  | s + 1 => by
    rw [Function.iterate_succ_apply']
    exact memWeightedLp_jonesOp hp hw (memWeightedLp_jonesOp_iterate hp hw hg s)

private theorem weightedLpNorm_jonesOp_iterate_le {p : ℝ} (hp : 1 < p) {w g : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hg : MemWeightedLp p (fun _ ↦ 1) g) :
    ∀ s : ℕ, weightedLpNorm p (fun _ ↦ 1) ((jonesOp p w)^[s] g) ≤
      (jonesOpConst p w) ^ s * weightedLpNorm p (fun _ ↦ 1) g
  | 0 => by simp
  | s + 1 => by
    have hB_nn : 0 ≤ jonesOpConst p w := zero_le_one.trans (one_le_jonesOpConst hp hw)
    rw [Function.iterate_succ_apply', pow_succ']
    have hstep := weightedLpNorm_jonesOp_le hp hw (memWeightedLp_jonesOp_iterate hp hw hg s)
    have hmul := mul_le_mul_of_nonneg_left (weightedLpNorm_jonesOp_iterate_le hp hw hg s) hB_nn
    exact hstep.trans (hmul.trans_eq (by ring))

/-! ### Section 2: Countable series subadditivity of `S = S₁ + S₂` for `2 ≤ p` -/

private theorem prefixMaximalENorm_jonesInputOne_lt_top {p : ℝ} (hp : 1 < p) {w g : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hg : MemWeightedLp p (fun _ ↦ 1) g) (k : ℕ+) :
    prefixMaximalENorm (jonesInputOne p w g) k < ⊤ := by
  let p' : ℝ := p / (p - 1)
  let σ : ℕ+ → ℝ := fun k ↦ (w k) ^ (1 - p')
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp'0 : 0 < p' := div_pos hp0 hp1
  have hσ : IsPrefixAp p' σ := (isPrefixAp_dual_iff hp hw.isPositiveWeight).mp hw
  have hmem_F₁ : MemWeightedLp p' σ (jonesInputOne p w g) := by
    rw [memWeightedLp_iff_weightedPowerSum_lt_top hp'0,
      weightedPowerSum_dual_jonesInputOne hp hw.isPositiveWeight g]
    exact (memWeightedLp_iff_weightedPowerSum_lt_top hp0).mp hg
  exact hσ.prefixMaximalENorm_lt_top hmem_F₁ k

private theorem prefixMaximalENorm_jonesInputTwo_lt_top {p : ℝ} (hp : 1 < p) {w g : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hg : MemWeightedLp p (fun _ ↦ 1) g) (k : ℕ+) :
    prefixMaximalENorm (jonesInputTwo p w g) k < ⊤ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hmem_F₂ : MemWeightedLp p w (jonesInputTwo p w g) := by
    rw [memWeightedLp_def, weightedLpENorm_jonesInputTwo hp0 hw.isPositiveWeight g]
    exact (memWeightedLp_def p (fun _ ↦ 1) g).mp hg
  exact hw.prefixMaximalENorm_lt_top hmem_F₂ k

private theorem prefixMaximal_jonesInputOne_tsum_rpow_le {p : ℝ} (hp2 : 2 ≤ p) {w : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) {G : ℕ → ℕ+ → ℝ} (hG_nn : ∀ s j, 0 ≤ G s j)
    (hG_mem : ∀ s, MemWeightedLp p (fun _ ↦ 1) (G s))
    (hG_pt : ∀ j : ℕ+, Summable (fun s ↦ G s j))
    (hη_mem : MemWeightedLp p (fun _ ↦ 1) (fun j ↦ ∑' s : ℕ, G s j)) {k : ℕ+}
    (hsum : Summable (fun s ↦ (prefixMaximal (jonesInputOne p w (G s)) k) ^ (1 / (p - 1)))) :
    (prefixMaximal (jonesInputOne p w (fun j ↦ ∑' s : ℕ, G s j)) k) ^ (1 / (p - 1)) ≤
      ∑' s : ℕ, (prefixMaximal (jonesInputOne p w (G s)) k) ^ (1 / (p - 1)) := by
  have hp : 1 < p := by linarith
  let r : ℝ := p - 1
  have hr1 : 1 ≤ r := by dsimp [r]; linarith
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have h1r : 0 < 1 / r := one_div_pos.mpr hr0
  let η : ℕ+ → ℝ := fun j ↦ ∑' s : ℕ, G s j
  let M : ℝ≥0∞ := ∑' s : ℕ, (prefixMaximalENorm (jonesInputOne p w (G s)) k) ^ (1 / r)
  have hfin_η : prefixMaximalENorm (jonesInputOne p w η) k < ⊤ :=
    prefixMaximalENorm_jonesInputOne_lt_top hp hw hη_mem k
  have hfin_Gs : ∀ s : ℕ, prefixMaximalENorm (jonesInputOne p w (G s)) k < ⊤ :=
    fun s ↦ prefixMaximalENorm_jonesInputOne_lt_top hp hw (hG_mem s) k
  have hmax_le : prefixMaximalENorm (jonesInputOne p w η) k ≤ M ^ r := by
    rw [prefixMaximalENorm_def]
    refine iSup₂_le fun n hkn ↦ ?_
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
    let v : ℕ+ → ℝ := fun j ↦ (w j) ^ (1 / p) / (n : ℝ)
    have hv_pos : IsPositiveWeight v :=
      (hw.isPositiveWeight.rpow (1 / p)).div (isPositiveWeight_const hn_pos)
    let u : ℕ → ℕ+ → ℝ := fun s j ↦ if j ∈ prefixInterval n then G s j else 0
    have hu_nn : ∀ s j, 0 ≤ u s j := fun s j ↦ by
      dsimp [u]
      split_ifs
      · exact hG_nn s j
      · exact le_rfl
    have hmink := weightedLpENorm_tsum_le hr1 hv_pos u hu_nn
    have hlhs_eq :
        (∑' j : ℕ+, (∑' s : ℕ, ENNReal.ofReal (u s j)) ^ r * ENNReal.ofReal (v j)) ^ (1 / r) =
          (ENNReal.ofReal ((∑ j ∈ prefixInterval n, |jonesInputOne p w η j|) / (n : ℝ))) ^
            (1 / r) := by
      congr 1
      rw [tsum_eq_sum (s := prefixInterval n) fun j hj ↦ by
        simp only [u, hj, ↓reduceIte, ENNReal.ofReal_zero, tsum_zero,
          ENNReal.zero_rpow_of_pos hr0, zero_mul]]
      rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun j _ ↦
        div_nonneg (abs_nonneg _) hn_pos.le]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hη_nn : 0 ≤ η j := tsum_nonneg fun s ↦ hG_nn s j
      have hu_eq : (fun s : ℕ ↦ ENNReal.ofReal (u s j)) =
          fun s : ℕ ↦ ENNReal.ofReal (G s j) := by
        ext s; simp only [u, hj, ↓reduceIte]
      rw [hu_eq, ← ENNReal.ofReal_tsum_of_nonneg (hG_nn · j) (hG_pt j),
        ENNReal.ofReal_rpow_of_nonneg hη_nn hr0.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hη_nn r),
        abs_of_nonneg (jonesInputOne_nonneg p hw.isPositiveWeight η j)]
      congr 1
      dsimp [jonesInputOne, v, η, r]
      rw [abs_of_nonneg hη_nn, mul_div_assoc]
    have hrhs_le : ∑' s : ℕ, weightedLpENorm r v (u s) ≤ M := by
      refine CompleteLattice.summable.tsum_le_tsum (fun s ↦ ?_) CompleteLattice.summable
      have hsupp : ∀ j : ℕ+, j ∉ prefixInterval n → u s j = 0 := fun j hj ↦ by
        simp only [u, hj, ↓reduceIte]
      rw [weightedLpENorm_def,
        weightedPowerSum_eq_sum_of_support_subset hr0.ne' (fun j _ ↦ hv_pos.nonneg j) hsupp]
      have hsum_eq : ∑ j ∈ prefixInterval n, v j * |u s j| ^ r =
          (∑ j ∈ prefixInterval n, |jonesInputOne p w (G s) j|) / (n : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hu_j : u s j = G s j := by simp only [u, hj, ↓reduceIte]
        rw [hu_j, abs_of_nonneg (jonesInputOne_nonneg p hw.isPositiveWeight (G s) j)]
        dsimp [jonesInputOne, v, r]
        ring
      rw [hsum_eq]
      exact ENNReal.rpow_le_rpow (ofReal_avg_le_prefixMaximalENorm _ hkn) h1r.le
    have hstep :
        (ENNReal.ofReal ((∑ j ∈ prefixInterval n, |jonesInputOne p w η j|) / (n : ℝ))) ^ (1 / r) ≤
          M := hlhs_eq ▸ hmink.trans hrhs_le
    have hrpow := ENNReal.rpow_le_rpow hstep hr0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one] at hrpow
  have hen_le : (prefixMaximalENorm (jonesInputOne p w η) k) ^ (1 / r) ≤ M := by
    have hrpow := ENNReal.rpow_le_rpow hmax_le h1r.le
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one] at hrpow
  have hlhs_ofReal :
      ENNReal.ofReal ((prefixMaximal (jonesInputOne p w η) k) ^ (1 / r)) =
        (prefixMaximalENorm (jonesInputOne p w η) k) ^ (1 / r) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (prefixMaximal_nonneg _ k) h1r.le,
      ofReal_prefixMaximal hfin_η]
  have hrhs_ofReal :
      ENNReal.ofReal (∑' s : ℕ, (prefixMaximal (jonesInputOne p w (G s)) k) ^ (1 / r)) = M := by
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun s ↦ Real.rpow_nonneg (prefixMaximal_nonneg _ k) _) hsum]
    refine tsum_congr fun s ↦ ?_
    dsimp [r]
    rw [← ENNReal.ofReal_rpow_of_nonneg (prefixMaximal_nonneg _ k) h1r.le,
      ofReal_prefixMaximal (hfin_Gs s)]
  rw [← hlhs_ofReal, ← hrhs_ofReal] at hen_le
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hen_le
  rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg (prefixMaximal_nonneg _ k) _),
    ENNReal.toReal_ofReal (tsum_nonneg fun s ↦ Real.rpow_nonneg (prefixMaximal_nonneg _ k) _)]
    at htr

private theorem jonesOp_tsum_le {p : ℝ} (hp2 : 2 ≤ p) {w : ℕ+ → ℝ} (hw : IsPrefixAp p w)
    {G : ℕ → ℕ+ → ℝ} (hG_nn : ∀ s j, 0 ≤ G s j)
    (hG_mem : ∀ s, MemWeightedLp p (fun _ ↦ 1) (G s))
    (hG_sum : Summable (fun s ↦ weightedLpNorm p (fun _ ↦ 1) (G s))) (k : ℕ+) :
    jonesOp p w (fun j ↦ ∑' s : ℕ, G s j) k ≤ ∑' s : ℕ, jonesOp p w (G s) k := by
  have hp : 1 < p := by linarith
  have hG_pt : ∀ j : ℕ+, Summable (fun s ↦ G s j) :=
    summable_of_summable_weightedLpNorm hp.le (isPositiveWeight_const one_pos)
      hG_nn hG_mem hG_sum
  have hη_mem : MemWeightedLp p (fun _ ↦ 1) (fun j ↦ ∑' s : ℕ, G s j) :=
    memWeightedLp_tsum hp.le (isPositiveWeight_const one_pos) hG_nn hG_mem hG_sum
  have hsum_op : Summable (fun s ↦ jonesOp p w (G s) k) :=
    summable_of_summable_weightedLpNorm hp.le (isPositiveWeight_const one_pos)
      (fun s j ↦ jonesOp_nonneg p hw.isPositiveWeight (G s) j)
      (fun s ↦ memWeightedLp_jonesOp hp hw (hG_mem s))
      (Summable.of_nonneg_of_le (fun _ ↦ weightedLpNorm_nonneg _ _ _)
        (fun s ↦ weightedLpNorm_jonesOp_le hp hw (hG_mem s))
        (hG_sum.mul_left (jonesOpConst p w))) k
  have hsum₁ : Summable (fun s ↦ jonesOpOne p w (G s) k) :=
    Summable.of_nonneg_of_le (fun s ↦ jonesOpOne_nonneg p hw.isPositiveWeight (G s) k)
      (fun s ↦ le_add_of_nonneg_right (jonesOpTwo_nonneg p hw.isPositiveWeight (G s) k)) hsum_op
  have hsum₂ : Summable (fun s ↦ jonesOpTwo p w (G s) k) :=
    Summable.of_nonneg_of_le (fun s ↦ jonesOpTwo_nonneg p hw.isPositiveWeight (G s) k)
      (fun s ↦ le_add_of_nonneg_left (jonesOpOne_nonneg p hw.isPositiveWeight (G s) k)) hsum_op
  have hS₁_le : jonesOpOne p w (fun j ↦ ∑' s : ℕ, G s j) k ≤
      ∑' s : ℕ, jonesOpOne p w (G s) k := by
    let c₁ : ℝ := (w k) ^ (-(1 / (p * (p - 1))))
    have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos (hw.isPositiveWeight.pos k) _
    have hsum_inner :
        Summable (fun s ↦ (prefixMaximal (jonesInputOne p w (G s)) k) ^ (1 / (p - 1))) := by
      refine (hsum₁.mul_left c₁⁻¹).congr fun s ↦ ?_
      dsimp [jonesOpOne, c₁]
      rw [← mul_assoc, inv_mul_cancel₀ hc₁_pos.ne', one_mul]
    have hle := mul_le_mul_of_nonneg_left
      (prefixMaximal_jonesInputOne_tsum_rpow_le hp2 hw hG_nn hG_mem hG_pt hη_mem hsum_inner)
      hc₁_pos.le
    simpa [jonesOpOne, c₁, tsum_mul_left] using hle
  have hS₂_le : jonesOpTwo p w (fun j ↦ ∑' s : ℕ, G s j) k ≤
      ∑' s : ℕ, jonesOpTwo p w (G s) k := by
    let c₂ : ℝ := (w k) ^ (1 / p)
    have hc₂_pos : 0 < c₂ := Real.rpow_pos_of_pos (hw.isPositiveWeight.pos k) _
    let u₂ : ℕ → ℕ+ → ℝ := fun s j ↦ G s j * (w j) ^ (-(1 / p))
    have hu₂_nn : ∀ s j, 0 ≤ u₂ s j := fun s j ↦
      mul_nonneg (hG_nn s j) (Real.rpow_nonneg (hw.isPositiveWeight.nonneg j) _)
    have hu₂_pt : ∀ j : ℕ+, Summable (fun s ↦ u₂ s j) := fun j ↦ (hG_pt j).mul_right _
    have hin_η : jonesInputTwo p w (fun j ↦ ∑' s : ℕ, G s j) = fun j ↦ ∑' s : ℕ, u₂ s j := by
      ext j
      dsimp [jonesInputTwo, u₂]
      rw [abs_of_nonneg (tsum_nonneg fun s ↦ hG_nn s j), tsum_mul_right]
    have hin_Gs : ∀ s : ℕ, jonesInputTwo p w (G s) = u₂ s := fun s ↦ by
      ext j
      dsimp [jonesInputTwo, u₂]
      rw [abs_of_nonneg (hG_nn s j)]
    have hfin₂ : prefixMaximalENorm (fun j ↦ ∑' s : ℕ, u₂ s j) k < ⊤ :=
      hin_η ▸ prefixMaximalENorm_jonesInputTwo_lt_top hp hw hη_mem k
    have hsum_inner : Summable (fun s ↦ prefixMaximal (u₂ s) k) := by
      refine (hsum₂.mul_left c₂⁻¹).congr fun s ↦ ?_
      dsimp [jonesOpTwo, c₂]
      rw [hin_Gs s, ← mul_assoc, inv_mul_cancel₀ hc₂_pos.ne', one_mul]
    have hle := mul_le_mul_of_nonneg_left
      (prefixMaximal_tsum_le hu₂_nn hu₂_pt hfin₂ hsum_inner) hc₂_pos.le
    rw [← tsum_mul_left] at hle
    refine (?_ : jonesOpTwo p w (fun j ↦ ∑' s : ℕ, G s j) k =
      c₂ * prefixMaximal (fun j ↦ ∑' s : ℕ, u₂ s j) k).trans_le (hle.trans_eq ?_)
    · dsimp [jonesOpTwo, c₂]; rw [hin_η]
    · refine tsum_congr fun s ↦ ?_
      dsimp [jonesOpTwo, c₂]; rw [hin_Gs s]
  dsimp [jonesOp]
  exact (add_le_add hS₁_le hS₂_le).trans_eq (hsum₁.tsum_add hsum₂).symm

/-! ### Section 3: Discrete Peter Jones factorization on `ℕ+` (`1 < p < ∞`) -/

/-- Quantitative Peter Jones factorization for discrete prefix Muckenhoupt weights when `2 ≤ p`,
bounding both $\mathcal{A}_1$ norms in terms of $\ell_p(w)$ and dual $\ell_{p'}(w^{1-p'})$
maximal operator norms. -/
theorem IsPrefixAp.exists_isPrefixA1_mul_rpow_of_two_le {p : ℝ} (hp2 : 2 ≤ p) {w : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) :
    ∃ w₁ w₂ : ℕ+ → ℝ, IsPrefixA1 w₁ ∧ IsPrefixA1 w₂ ∧
      prefixA1Norm w₁ ≤
        (2 * ((prefixMaximalOpNorm (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1)))) ^
          (1 / (p - 1)) + prefixMaximalOpNorm p w)) ^ (p - 1) ∧
      prefixA1Norm w₂ ≤
        2 * ((prefixMaximalOpNorm (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1)))) ^
          (1 / (p - 1)) + prefixMaximalOpNorm p w) ∧
      w = fun k ↦ w₁ k * (w₂ k) ^ (1 - p) := by
  have hp : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let B : ℝ := jonesOpConst p w
  have hB1 : 1 ≤ B := one_le_jonesOpConst hp hw
  have h2B_pos : 0 < 2 * B := by linarith
  obtain ⟨ψ, hψ_pos, hψ_mem, hψ_norm⟩ :=
    exists_isPositiveWeight_weightedLpNorm_eq_one hp0 (isPositiveWeight_const one_pos)
  let G : ℕ → ℕ+ → ℝ := fun s k ↦ ((2 * B) ^ s)⁻¹ * ((jonesOp p w)^[s] ψ k)
  have hG_smul : ∀ s : ℕ, G s = ((2 * B) ^ s)⁻¹ • ((jonesOp p w)^[s] ψ) := fun _ ↦ rfl
  have hG_nn : ∀ s k, 0 ≤ G s k := fun s k ↦
    mul_nonneg (inv_nonneg.mpr (pow_nonneg h2B_pos.le s))
      (jonesOp_iterate_nonneg p hw.isPositiveWeight hψ_pos.nonneg s k)
  have hG_mem : ∀ s : ℕ, MemWeightedLp p (fun _ ↦ 1) (G s) := fun s ↦ by
    rw [hG_smul s]
    exact (memWeightedLp_jonesOp_iterate hp hw hψ_mem s).smul hp0 _
  have hG_sum : Summable (fun s ↦ weightedLpNorm p (fun _ ↦ 1) (G s)) := by
    refine Summable.of_nonneg_of_le (fun s ↦ weightedLpNorm_nonneg _ _ _) (fun s ↦ ?_)
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    rw [hG_smul s, weightedLpNorm_smul hp0,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg h2B_pos.le s))]
    have hiter := weightedLpNorm_jonesOp_iterate_le hp hw hψ_mem s
    rw [hψ_norm, mul_one] at hiter
    refine (mul_le_mul_of_nonneg_left hiter
      (inv_nonneg.mpr (pow_nonneg h2B_pos.le s))).trans_eq ?_
    have hBs_ne : B ^ s ≠ 0 := pow_ne_zero s (by linarith)
    rw [mul_pow, mul_inv, mul_assoc, inv_mul_cancel₀ hBs_ne, mul_one, ← inv_pow, ← one_div]
  have hG_pt : ∀ k : ℕ+, Summable (fun s ↦ G s k) :=
    summable_of_summable_weightedLpNorm hp.le (isPositiveWeight_const one_pos)
      hG_nn hG_mem hG_sum
  let η : ℕ+ → ℝ := fun k ↦ ∑' s : ℕ, G s k
  have hη_mem : MemWeightedLp p (fun _ ↦ 1) η :=
    memWeightedLp_tsum hp.le (isPositiveWeight_const one_pos) hG_nn hG_mem hG_sum
  have hη_pos : IsPositiveWeight η := isPositiveWeight_iff.mpr fun k ↦ by
    have h0 : G 0 k = ψ k := by simp [G]
    exact (hψ_pos.pos k).trans_le (h0 ▸ (hG_pt k).le_tsum 0 fun m _ ↦ hG_nn m k)
  have hη_eigen : ∀ k : ℕ+, jonesOp p w η k ≤ 2 * B * η k := fun k ↦ by
    have hsub := jonesOp_tsum_le hp2 hw hG_nn hG_mem hG_sum k
    have hstep_eq : ∀ s : ℕ, jonesOp p w (G s) k = 2 * B * G (s + 1) k := fun s ↦ by
      rw [hG_smul s, jonesOp_smul_of_nonneg hp (inv_nonneg.mpr (pow_nonneg h2B_pos.le s)),
        ← Function.iterate_succ_apply' (jonesOp p w) s ψ]
      dsimp [G]
      rw [pow_succ', mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h2B_pos.ne', one_mul]
    have htail_sum : Summable (fun s ↦ G (s + 1) k) := (summable_nat_add_iff 1).mpr (hG_pt k)
    have htail_le : ∑' s : ℕ, G (s + 1) k ≤ η k := by
      have hsplit : η k = G 0 k + ∑' s : ℕ, G (s + 1) k := (hG_pt k).tsum_eq_zero_add
      linarith [hG_nn 0 k]
    calc
      jonesOp p w η k ≤ ∑' s : ℕ, jonesOp p w (G s) k := hsub
      _ = ∑' s : ℕ, 2 * B * G (s + 1) k := tsum_congr hstep_eq
      _ = 2 * B * ∑' s : ℕ, G (s + 1) k := htail_sum.tsum_mul_left (2 * B)
      _ ≤ 2 * B * η k := mul_le_mul_of_nonneg_left htail_le h2B_pos.le
  let w₁ : ℕ+ → ℝ := fun k ↦ (η k) ^ (p - 1) * (w k) ^ (1 / p)
  let w₂ : ℕ+ → ℝ := fun k ↦ η k * (w k) ^ (-(1 / p))
  have hw₁_pos : IsPositiveWeight w₁ :=
    (hη_pos.rpow (p - 1)).mul (hw.isPositiveWeight.rpow (1 / p))
  have hw₂_pos : IsPositiveWeight w₂ :=
    hη_pos.mul (hw.isPositiveWeight.rpow (-(1 / p)))
  have hw₁_eq_in : jonesInputOne p w η = w₁ := by
    ext j; dsimp [jonesInputOne, w₁]; rw [abs_of_nonneg (hη_pos.nonneg j)]
  have hw₂_eq_in : jonesInputTwo p w η = w₂ := by
    ext j; dsimp [jonesInputTwo, w₂]; rw [abs_of_nonneg (hη_pos.nonneg j)]
  have hw₁_a1 : IsPrefixA1 w₁ ∧ prefixA1Norm w₁ ≤ (2 * B) ^ (p - 1) := by
    refine prefixA1Norm_le_of_forall_le hw₁_pos (Real.rpow_nonneg h2B_pos.le _) fun k ↦ ?_
    have hfin₁ : prefixMaximalENorm w₁ k < ⊤ :=
      hw₁_eq_in ▸ prefixMaximalENorm_jonesInputOne_lt_top hp hw hη_mem k
    have hS₁ : jonesOpOne p w η k ≤ 2 * B * η k :=
      (le_add_of_nonneg_right (jonesOpTwo_nonneg p hw.isPositiveWeight η k)).trans (hη_eigen k)
    dsimp [jonesOpOne] at hS₁
    rw [hw₁_eq_in] at hS₁
    let α : ℝ := 1 / (p * (p - 1))
    have hwk_pos : 0 < (w k) ^ α := Real.rpow_pos_of_pos (hw.isPositiveWeight.pos k) α
    have hmul_wk := mul_le_mul_of_nonneg_left hS₁ hwk_pos.le
    have hcancel_wk : (w k) ^ α * ((w k) ^ (-α) * (prefixMaximal w₁ k) ^ (1 / (p - 1))) =
        (prefixMaximal w₁ k) ^ (1 / (p - 1)) := by
      rw [← mul_assoc, ← Real.rpow_add (hw.isPositiveWeight.pos k), add_neg_cancel,
        Real.rpow_zero, one_mul]
    rw [hcancel_wk] at hmul_wk
    have hrpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (prefixMaximal_nonneg w₁ k) _) hmul_wk hp1.le
    rw [← Real.rpow_mul (prefixMaximal_nonneg w₁ k), one_div_mul_cancel hp1.ne', Real.rpow_one,
      Real.mul_rpow hwk_pos.le (mul_nonneg h2B_pos.le (hη_pos.nonneg k)),
      Real.mul_rpow h2B_pos.le (hη_pos.nonneg k), ← Real.rpow_mul (hw.isPositiveWeight.nonneg k)]
      at hrpow
    have hα_exp : α * (p - 1) = 1 / p := by
      dsimp [α]
      field_simp [hp0.ne', hp1.ne']
    rw [hα_exp] at hrpow
    have hpt : prefixMaximal w₁ k ≤ (2 * B) ^ (p - 1) * w₁ k :=
      hrpow.trans_eq (by dsimp [w₁]; ring)
    rw [← ofReal_prefixMaximal hfin₁, ← ENNReal.ofReal_mul (Real.rpow_nonneg h2B_pos.le _)]
    exact ENNReal.ofReal_le_ofReal hpt
  have hw₂_a1 : IsPrefixA1 w₂ ∧ prefixA1Norm w₂ ≤ 2 * B := by
    refine prefixA1Norm_le_of_forall_le hw₂_pos h2B_pos.le fun k ↦ ?_
    have hfin₂ : prefixMaximalENorm w₂ k < ⊤ :=
      hw₂_eq_in ▸ prefixMaximalENorm_jonesInputTwo_lt_top hp hw hη_mem k
    have hS₂ : jonesOpTwo p w η k ≤ 2 * B * η k :=
      (le_add_of_nonneg_left (jonesOpOne_nonneg p hw.isPositiveWeight η k)).trans (hη_eigen k)
    dsimp [jonesOpTwo] at hS₂
    rw [hw₂_eq_in] at hS₂
    have hmul_wk := mul_le_mul_of_nonneg_right hS₂
      (Real.rpow_nonneg (hw.isPositiveWeight.nonneg k) (-(1 / p)))
    have hcancel_wk : (w k) ^ (1 / p) * prefixMaximal w₂ k * (w k) ^ (-(1 / p)) =
        prefixMaximal w₂ k := by
      calc
        (w k) ^ (1 / p) * prefixMaximal w₂ k * (w k) ^ (-(1 / p)) =
            ((w k) ^ (1 / p) * (w k) ^ (-(1 / p))) * prefixMaximal w₂ k := by ring
        _ = prefixMaximal w₂ k := by
          rw [← Real.rpow_add (hw.isPositiveWeight.pos k), add_neg_cancel, Real.rpow_zero, one_mul]
    rw [hcancel_wk, mul_assoc] at hmul_wk
    rw [← ofReal_prefixMaximal hfin₂, ← ENNReal.ofReal_mul h2B_pos.le]
    exact ENNReal.ofReal_le_ofReal hmul_wk
  have hfact : w = fun k ↦ w₁ k * (w₂ k) ^ (1 - p) := by
    ext k
    dsimp [w₁, w₂]
    rw [Real.mul_rpow (hη_pos.nonneg k)
      (Real.rpow_nonneg (hw.isPositiveWeight.nonneg k) _),
      ← Real.rpow_mul (hw.isPositiveWeight.nonneg k)]
    have hη_cancel : (η k) ^ (p - 1) * (η k) ^ (1 - p) = 1 := by
      rw [← Real.rpow_add (hη_pos.pos k),
        (by ring : (p - 1) + (1 - p) = (0 : ℝ)), Real.rpow_zero]
    have hw_exp : 1 / p + -(1 / p) * (1 - p) = 1 := by
      field_simp [hp0.ne']
      ring
    calc
      w k = 1 * (w k) ^ (1 : ℝ) := by rw [one_mul, Real.rpow_one]
      _ = ((η k) ^ (p - 1) * (η k) ^ (1 - p)) *
            ((w k) ^ (1 / p) * (w k) ^ (-(1 / p) * (1 - p))) := by
        rw [hη_cancel, ← Real.rpow_add (hw.isPositiveWeight.pos k), hw_exp]
      _ = ((η k) ^ (p - 1) * (w k) ^ (1 / p)) *
            ((η k) ^ (1 - p) * (w k) ^ (-(1 / p) * (1 - p))) := by ring
  exact ⟨w₁, w₂, hw₁_a1.1, hw₂_a1.1, hw₁_a1.2, hw₂_a1.2, hfact⟩

/-- Discrete Peter Jones factorization: every weight `w` in `IsPrefixAp p` (`1 < p`) factors as
`w = fun k ↦ w₁ k * (w₂ k) ^ (1 - p)` with `IsPrefixA1 w₁` and `IsPrefixA1 w₂`. -/
theorem IsPrefixAp.exists_isPrefixA1_mul_rpow {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) :
    ∃ w₁ w₂ : ℕ+ → ℝ, IsPrefixA1 w₁ ∧ IsPrefixA1 w₂ ∧
      w = fun k ↦ w₁ k * (w₂ k) ^ (1 - p) := by
  rcases le_or_gt 2 p with hp2 | hp2
  · obtain ⟨w₁, w₂, hw₁, hw₂, _, _, hfact⟩ := hw.exists_isPrefixA1_mul_rpow_of_two_le hp2
    exact ⟨w₁, w₂, hw₁, hw₂, hfact⟩
  · let q : ℝ := p / (p - 1)
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hq2 : 2 ≤ q := (le_div_iff₀ hp1).mpr (by linarith)
    let σ : ℕ+ → ℝ := fun k ↦ (w k) ^ (1 - q)
    have hσ : IsPrefixAp q σ := (isPrefixAp_dual_iff hp hw.isPositiveWeight).mp hw
    obtain ⟨u₁, u₂, hu₁, hu₂, _, _, hσ_eq⟩ := hσ.exists_isPrefixA1_mul_rpow_of_two_le hq2
    refine ⟨u₂, u₁, hu₂, hu₁, ?_⟩
    ext k
    have hσ_k : (w k) ^ (1 - q) = u₁ k * (u₂ k) ^ (1 - q) := congrFun hσ_eq k
    have hexp : (1 - q) * (1 - p) = 1 := by
      dsimp [q]
      field_simp [hp1.ne']
      ring
    have hrpow := congrArg (fun x : ℝ ↦ x ^ (1 - p)) hσ_k
    rw [← Real.rpow_mul (hw.isPositiveWeight.nonneg k), hexp, Real.rpow_one,
      Real.mul_rpow (hu₁.isPositiveWeight.nonneg k)
        (Real.rpow_nonneg (hu₂.isPositiveWeight.nonneg k) _),
      ← Real.rpow_mul (hu₂.isPositiveWeight.nonneg k), hexp, Real.rpow_one, mul_comm] at hrpow
    exact hrpow

/-- Equivalence between membership in `IsPrefixAp p` (`1 < p`) and Peter Jones factorization
`w = w₁ * w₂ ^ (1 - p)` with `w₁, w₂` in `IsPrefixA1`. -/
theorem isPrefixAp_iff_exists_isPrefixA1_mul_rpow {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ} :
    IsPrefixAp p w ↔
      ∃ w₁ w₂ : ℕ+ → ℝ, IsPrefixA1 w₁ ∧ IsPrefixA1 w₂ ∧
        w = fun k ↦ w₁ k * (w₂ k) ^ (1 - p) :=
  ⟨fun hw ↦ hw.exists_isPrefixA1_mul_rpow hp,
    fun ⟨_, _, hw₁, hw₂, hw_eq⟩ ↦ hw_eq ▸ hw₁.isPrefixAp_mul_rpow hp hw₂⟩

/-! ### Section 4: Non-vacuity benchmarks on power weights outside `IsPrefixA1` -/

/-- Non-vacuity benchmark at $p = 2$: the discrete power weight $k \mapsto k^{1/2}$ does not
belong to $\mathcal{A}_1$, yet admits a genuine $\mathcal{A}_1$ factorization
$k^{1/2} = w_1(k) w_2(k)^{1 - 2}$. -/
theorem exists_isPrefixA1_mul_rpow_powerWeight_half :
    ¬ IsPrefixA1 (powerWeight (1 / 2)) ∧
      ∃ w₁ w₂ : ℕ+ → ℝ, IsPrefixA1 w₁ ∧ IsPrefixA1 w₂ ∧
        powerWeight (1 / 2) = fun k ↦ w₁ k * (w₂ k) ^ (1 - (2 : ℝ)) := by
  have hnot_a1 : ¬ IsPrefixA1 (powerWeight (1 / 2)) := by
    rw [isPrefixA1_powerWeight_iff]
    norm_num
  have hap : IsPrefixAp 2 (powerWeight (1 / 2)) := by
    rw [isPrefixAp_powerWeight_iff (by norm_num : (1 : ℝ) < 2)]
    norm_num
  exact ⟨hnot_a1, hap.exists_isPrefixA1_mul_rpow (by norm_num : (1 : ℝ) < 2)⟩

/-- Non-vacuity benchmark in the sub-quadratic range $p = 3 / 2 < 2$: the discrete power weight
$k \mapsto k^{1/4}$ does not belong to $\mathcal{A}_1$, yet admits a genuine $\mathcal{A}_1$
factorization $k^{1/4} = w_1(k) w_2(k)^{1 - 3/2}$. -/
theorem exists_isPrefixA1_mul_rpow_powerWeight_quarter :
    ¬ IsPrefixA1 (powerWeight (1 / 4)) ∧
      ∃ w₁ w₂ : ℕ+ → ℝ, IsPrefixA1 w₁ ∧ IsPrefixA1 w₂ ∧
        powerWeight (1 / 4) = fun k ↦ w₁ k * (w₂ k) ^ (1 - (3 / 2 : ℝ)) := by
  have hnot_a1 : ¬ IsPrefixA1 (powerWeight (1 / 4)) := by
    rw [isPrefixA1_powerWeight_iff]
    norm_num
  have hap : IsPrefixAp (3 / 2) (powerWeight (1 / 4)) := by
    rw [isPrefixAp_powerWeight_iff (by norm_num : (1 : ℝ) < 3 / 2)]
    norm_num
  exact ⟨hnot_a1, hap.exists_isPrefixA1_mul_rpow (by norm_num : (1 : ℝ) < 3 / 2)⟩

end Papers.arxiv_2304_14250
