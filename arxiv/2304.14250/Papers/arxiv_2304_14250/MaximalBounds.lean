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

public import Papers.arxiv_2304_14250.Weights

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# $\ell_p(w)$-Boundedness of the Discrete Prefix Hardy–Littlewood Maximal Operator

This file establishes the operator norm API and the quantitative Muckenhoupt $\mathcal{A}_p$
characterization for $\ell_p(w)$-boundedness of the discrete prefix Hardy–Littlewood maximal
operator `prefixMaximal` on `ℕ+` under standard Lean axioms:

1. **Operator norm API**: extended and real-valued operator norms (`prefixMaximalOpENorm`,
   `prefixMaximalOpNorm`), lower bound `1 ≤ prefixMaximalOpENorm p w` via `kroneckerSeq 1`,
   `MemWeightedLp.prefixMaximal`, iterate bounds for `prefixMaximal^[s]`, and endpoint
   unboundedness at $p = 1$ on constant weight $1$ (`prefixMaximalOpENorm_one_const_one`).
2. **Necessity ($1 < p$)**: boundedness of `prefixMaximal` on $\ell_p(w)$ implies `IsPrefixAp p w`
   with $[w]_{\mathcal{A}_p} \le \|\mathcal{M}\|_{\ell_p(w)}^p$
   (`isPrefixAp_of_prefixMaximalOpENorm_lt_top`).
3. **Quantitative sufficiency ($1 < p$)**: explicit decay and bound functions
   (`prefixMaximalDecay`, `prefixMaximalBound`) and an elementary finite-sum dyadic-shell proof
   that every `IsPrefixAp p w` weight yields `prefixMaximalOpENorm p w < ⊤` bounded by
   `prefixMaximalBound p (prefixApNorm p w)`.
4. **Full characterization ($1 < p$)**: `prefixMaximal_bounded_iff_isPrefixAp` and
   `prefixMaximalOpENorm_lt_top_iff_isPrefixAp`.

## Main declarations

- `Papers.«arxiv-2304.14250».prefixMaximalOpENorm`,
  `Papers.«arxiv-2304.14250».prefixMaximalOpNorm`
- `Papers.«arxiv-2304.14250».MemWeightedLp.prefixMaximal`,
  `Papers.«arxiv-2304.14250».MemWeightedLp.prefixMaximal_iterate`,
  `Papers.«arxiv-2304.14250».weightedLpNorm_prefixMaximal_iterate_le`
- `Papers.«arxiv-2304.14250».prefixMaximalOpENorm_one_const_one`
- `Papers.«arxiv-2304.14250».isPrefixAp_of_prefixMaximalOpENorm_lt_top`,
  `Papers.«arxiv-2304.14250».prefixApNorm_le_prefixMaximalOpNorm_rpow`
- `Papers.«arxiv-2304.14250».prefixMaximalDecay`, `Papers.«arxiv-2304.14250».prefixMaximalBound`,
  `Papers.«arxiv-2304.14250».prefixMaximalOpENorm_le_prefixMaximalBound`,
  `Papers.«arxiv-2304.14250».IsPrefixAp.prefixMaximalOpENorm_lt_top`,
  `Papers.«arxiv-2304.14250».IsPrefixAp.prefixMaximalOpNorm_le`
- `Papers.«arxiv-2304.14250».prefixMaximal_bounded_iff_isPrefixAp`,
  `Papers.«arxiv-2304.14250».prefixMaximalOpENorm_lt_top_iff_isPrefixAp`

## Source correspondence

- Section 1 (`main.tex`, lines 431–444, 538–544, 626–627) and
  Section 2 (`main.tex`, lines 640–642): $\ell_p(w)$-boundedness characterization of $\mathcal{M}$
  by $\mathcal{A}_p$ ($1 < p < \infty$), positivity/sublinearity/iterates $\mathcal{M}^s$ used in
  the Rubio de Francia algorithm, and nonvanishing of $\|\mathcal{M}\|_{\ell_p(w)}$.

## Statement notes

- None beyond the prefix-interval and weight-positivity normalizations documented in `Defs` and
  `Weights`. Rather than invoking the external citation in the source, the full quantitative
  $\mathcal{A}_p$ characterization is proved directly under standard Lean axioms.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2304_14250

/-! ### Section 1: Operator norm of `prefixMaximal` on `ℓ^p(w)` -/

/-- Extended operator norm of `prefixMaximal` on $\ell_p(w)$ in `ℝ≥0∞`. -/
noncomputable def prefixMaximalOpENorm (p : ℝ) (w : ℕ+ → ℝ) : ℝ≥0∞ :=
  ⨆ (f : ℕ+ → ℝ) (_ : MemWeightedLp p w f) (_ : weightedLpENorm p w f ≠ 0),
    weightedLpENorm p w (prefixMaximal f) / weightedLpENorm p w f

/-- Real-valued operator norm of `prefixMaximal` on $\ell_p(w)$. -/
noncomputable def prefixMaximalOpNorm (p : ℝ) (w : ℕ+ → ℝ) : ℝ :=
  (prefixMaximalOpENorm p w).toReal

/-- Definitional unfolding of `prefixMaximalOpENorm`. -/
theorem prefixMaximalOpENorm_def (p : ℝ) (w : ℕ+ → ℝ) :
    prefixMaximalOpENorm p w =
      ⨆ (f : ℕ+ → ℝ) (_ : MemWeightedLp p w f) (_ : weightedLpENorm p w f ≠ 0),
        weightedLpENorm p w (prefixMaximal f) / weightedLpENorm p w f := rfl

/-- Definitional unfolding of `prefixMaximalOpNorm`. -/
theorem prefixMaximalOpNorm_def (p : ℝ) (w : ℕ+ → ℝ) :
    prefixMaximalOpNorm p w = (prefixMaximalOpENorm p w).toReal := rfl

/-- Nonnegativity of `prefixMaximalOpNorm`. -/
theorem prefixMaximalOpNorm_nonneg (p : ℝ) (w : ℕ+ → ℝ) : 0 ≤ prefixMaximalOpNorm p w :=
  ENNReal.toReal_nonneg

/-- Characterization of `prefixMaximalOpENorm p w ≤ C` via $\ell_p(w)$ norm bounds. -/
theorem prefixMaximalOpENorm_le_iff {p : ℝ} (hp : 0 < p) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    {C : ℝ≥0∞} :
    prefixMaximalOpENorm p w ≤ C ↔
      ∀ f : ℕ+ → ℝ, MemWeightedLp p w f →
        weightedLpENorm p w (prefixMaximal f) ≤ C * weightedLpENorm p w f := by
  refine ⟨fun h f hf ↦ ?_, fun h ↦ iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hne ↦ ?_⟩
  · by_cases h0 : weightedLpENorm p w f = 0
    · have hf0 : f = 0 := (weightedLpENorm_eq_zero_iff hp hw).mp h0
      have hmax0 : prefixMaximal f = 0 := funext fun k ↦ by simp [hf0]
      rw [hmax0, weightedLpENorm_zero hp]
      exact zero_le
    · have hdiv : weightedLpENorm p w (prefixMaximal f) / weightedLpENorm p w f ≤ C :=
        iSup_le_iff.mp (iSup_le_iff.mp (iSup_le_iff.mp h f) hf) h0
      exact (ENNReal.div_le_iff h0 hf.ne).mp hdiv
  · exact (ENNReal.div_le_iff hne hf.ne).mpr (h f hf)

/-- Lower bound `1 ≤ prefixMaximalOpENorm p w` for any `0 < p` and positive weight `w`. -/
theorem one_le_prefixMaximalOpENorm {p : ℝ} (hp : 0 < p) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) :
    1 ≤ prefixMaximalOpENorm p w := by
  have hmem : MemWeightedLp p w (kroneckerSeq 1) := memWeightedLp_kroneckerSeq hp w 1
  have henorm : weightedLpENorm p w (kroneckerSeq 1) = ENNReal.ofReal (w 1) ^ (1 / p) :=
    weightedLpENorm_kroneckerSeq hp w 1
  have hpos : 0 < weightedLpENorm p w (kroneckerSeq 1) := by
    rw [henorm]
    exact ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (hw.pos 1)) ENNReal.ofReal_ne_top
  have hmono : weightedLpENorm p w (kroneckerSeq 1) ≤
      weightedLpENorm p w (prefixMaximal (kroneckerSeq 1)) := by
    refine weightedLpENorm_mono hp (fun k ↦ hw.nonneg k) fun k ↦ ?_
    by_cases hk : k = 1
    · subst hk
      rw [kroneckerSeq_self, prefixMaximal_kroneckerSeq_one]
      simp
    · rw [kroneckerSeq_of_ne hk, abs_zero]
      exact abs_nonneg _
  have hdiv : 1 ≤ weightedLpENorm p w (prefixMaximal (kroneckerSeq 1)) /
      weightedLpENorm p w (kroneckerSeq 1) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hpos.ne') (Or.inl hmem.ne), one_mul]
    exact hmono
  refine hdiv.trans ?_
  rw [prefixMaximalOpENorm]
  exact le_trans (le_iSup (fun _ : weightedLpENorm p w (kroneckerSeq 1) ≠ 0 ↦
    weightedLpENorm p w (prefixMaximal (kroneckerSeq 1)) /
      weightedLpENorm p w (kroneckerSeq 1)) hpos.ne')
    (le_trans (le_iSup (fun h' : MemWeightedLp p w (kroneckerSeq 1) ↦
      ⨆ _ : weightedLpENorm p w (kroneckerSeq 1) ≠ 0,
        weightedLpENorm p w (prefixMaximal (kroneckerSeq 1)) /
          weightedLpENorm p w (kroneckerSeq 1)) hmem)
      (le_iSup (fun f : ℕ+ → ℝ ↦
        ⨆ (_ : MemWeightedLp p w f) (_ : weightedLpENorm p w f ≠ 0),
          weightedLpENorm p w (prefixMaximal f) / weightedLpENorm p w f) (kroneckerSeq 1)))

/-- Lower bound `1 ≤ prefixMaximalOpNorm p w` when `prefixMaximal` is $\ell_p(w)$-bounded. -/
theorem one_le_prefixMaximalOpNorm {p : ℝ} (hp : 0 < p) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    (hfin : prefixMaximalOpENorm p w < ⊤) : 1 ≤ prefixMaximalOpNorm p w := by
  simpa [prefixMaximalOpNorm] using ENNReal.toReal_mono hfin.ne (one_le_prefixMaximalOpENorm hp hw)

/-- Strict positivity of `prefixMaximalOpNorm p w` when bounded. -/
theorem prefixMaximalOpNorm_pos {p : ℝ} (hp : 0 < p) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    (hfin : prefixMaximalOpENorm p w < ⊤) : 0 < prefixMaximalOpNorm p w :=
  lt_of_lt_of_le zero_lt_one (one_le_prefixMaximalOpNorm hp hw hfin)

/-- Nonvanishing of `prefixMaximalOpNorm p w` when bounded. -/
theorem prefixMaximalOpNorm_ne_zero {p : ℝ} (hp : 0 < p) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    (hfin : prefixMaximalOpENorm p w < ⊤) : prefixMaximalOpNorm p w ≠ 0 :=
  (prefixMaximalOpNorm_pos hp hw hfin).ne'

/-- Coercion of `prefixMaximalOpNorm p w` back to `ℝ≥0∞` when finite. -/
theorem ofReal_prefixMaximalOpNorm {p : ℝ} {w : ℕ+ → ℝ} (hfin : prefixMaximalOpENorm p w < ⊤) :
    ENNReal.ofReal (prefixMaximalOpNorm p w) = prefixMaximalOpENorm p w :=
  ENNReal.ofReal_toReal hfin.ne

/-- Extended $\ell_p(w)$ norm inequality for `prefixMaximal` on arbitrary sequences. -/
theorem weightedLpENorm_prefixMaximal_le {p : ℝ} (hp : 0 < p) {w : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) (f : ℕ+ → ℝ) :
    weightedLpENorm p w (prefixMaximal f) ≤ prefixMaximalOpENorm p w * weightedLpENorm p w f := by
  by_cases hf : MemWeightedLp p w f
  · exact (prefixMaximalOpENorm_le_iff hp hw).mp le_rfl f hf
  · have htop : weightedLpENorm p w f = ⊤ := by
      rw [memWeightedLp_def, not_lt_top_iff] at hf
      exact hf
    have hne : prefixMaximalOpENorm p w ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one (one_le_prefixMaximalOpENorm hp hw)).ne'
    rw [htop, ENNReal.mul_top hne]
    exact le_top

/-- Closure of `MemWeightedLp p w` under `prefixMaximal` when `prefixMaximalOpENorm p w < ⊤`. -/
theorem MemWeightedLp.prefixMaximal {p : ℝ} (hp : 0 < p) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    (hfin : prefixMaximalOpENorm p w < ⊤) {f : ℕ+ → ℝ} (hf : MemWeightedLp p w f) :
    MemWeightedLp p w (prefixMaximal f) :=
  lt_of_le_of_lt (weightedLpENorm_prefixMaximal_le hp hw f) (ENNReal.mul_lt_top hfin hf)

/-- Real-valued $\ell_p(w)$ norm bound for `prefixMaximal` on `MemWeightedLp p w`. -/
theorem weightedLpNorm_prefixMaximal_le {p : ℝ} (hp : 0 < p) {w : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) (hfin : prefixMaximalOpENorm p w < ⊤) {f : ℕ+ → ℝ}
    (hf : MemWeightedLp p w f) :
    weightedLpNorm p w (prefixMaximal f) ≤ prefixMaximalOpNorm p w * weightedLpNorm p w f := by
  have h := ENNReal.toReal_mono (ENNReal.mul_lt_top hfin hf).ne
    (weightedLpENorm_prefixMaximal_le hp hw f)
  rwa [ENNReal.toReal_mul, ← weightedLpNorm_def, ← weightedLpNorm_def,
    ← prefixMaximalOpNorm_def] at h

/-- Nonnegativity of all iterates `prefixMaximal^[s] f` for nonnegative `f`. -/
theorem prefixMaximal_iterate_nonneg {f : ℕ+ → ℝ} (hf : ∀ k : ℕ+, 0 ≤ f k) :
    ∀ (s : ℕ) (k : ℕ+), 0 ≤ prefixMaximal^[s] f k
  | 0, k => hf k
  | s + 1, k => by
    rw [Function.iterate_succ_apply']
    exact prefixMaximal_nonneg _ k

/-- Closure of `MemWeightedLp p w` under all iterates `prefixMaximal^[s]`. -/
theorem MemWeightedLp.prefixMaximal_iterate {p : ℝ} (hp : 0 < p) {w : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) (hfin : prefixMaximalOpENorm p w < ⊤) {f : ℕ+ → ℝ}
    (hf : MemWeightedLp p w f) :
    ∀ s : ℕ, MemWeightedLp p w ((Papers.arxiv_2304_14250.prefixMaximal)^[s] f)
  | 0 => hf
  | s + 1 => by
    rw [Function.iterate_succ_apply']
    exact (hf.prefixMaximal_iterate hp hw hfin s).prefixMaximal hp hw hfin

/-- Iterated $\ell_p(w)$ norm bound for `prefixMaximal^[s]` on `MemWeightedLp p w`. -/
theorem weightedLpNorm_prefixMaximal_iterate_le {p : ℝ} (hp : 0 < p) {w : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) (hfin : prefixMaximalOpENorm p w < ⊤) {f : ℕ+ → ℝ}
    (hf : MemWeightedLp p w f) :
    ∀ s : ℕ, weightedLpNorm p w (prefixMaximal^[s] f) ≤
      (prefixMaximalOpNorm p w) ^ s * weightedLpNorm p w f
  | 0 => by simp
  | s + 1 => by
    rw [Function.iterate_succ_apply', pow_succ']
    have hstep := weightedLpNorm_prefixMaximal_le hp hw hfin
      (MemWeightedLp.prefixMaximal_iterate hp hw hfin hf s)
    have hmul := mul_le_mul_of_nonneg_left (weightedLpNorm_prefixMaximal_iterate_le hp hw hfin hf s)
      (prefixMaximalOpNorm_nonneg p w)
    exact hstep.trans (hmul.trans_eq (by ring))

/-- Endpoint unboundedness: `prefixMaximal` is unbounded on unweighted $\ell_1$. -/
theorem prefixMaximalOpENorm_one_const_one : prefixMaximalOpENorm 1 (fun _ ↦ 1) = ⊤ := by
  by_contra hne
  have hfin : prefixMaximalOpENorm 1 (fun _ ↦ 1) < ⊤ := lt_top_iff_ne_top.mpr hne
  have hmem : MemWeightedLp 1 (fun _ ↦ 1) (kroneckerSeq 1) :=
    memWeightedLp_kroneckerSeq one_pos _ 1
  have hmem_max : MemWeightedLp 1 (fun _ ↦ 1) (prefixMaximal (kroneckerSeq 1)) :=
    hmem.prefixMaximal one_pos (isPositiveWeight_const one_pos) hfin
  have hpow_lt : weightedPowerSum 1 (fun _ ↦ 1) (prefixMaximal (kroneckerSeq 1)) < ⊤ :=
    (memWeightedLp_iff_weightedPowerSum_lt_top one_pos).mp hmem_max
  rw [weightedPowerSum_one_prefixMaximal_kroneckerSeq_one] at hpow_lt
  exact lt_irrefl ⊤ hpow_lt

/-! ### Section 2: Necessity of `IsPrefixAp` for `1 < p` -/

private theorem isPrefixAp_and_norm_le_of_prefixMaximalOpENorm_lt_top {p : ℝ} (hp : 1 < p)
    {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) (hfin : prefixMaximalOpENorm p w < ⊤) :
    IsPrefixAp p w ∧ prefixApNorm p w ≤ (prefixMaximalOpNorm p w) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  refine prefixApNorm_le_of_forall_le hp hw
    (Real.rpow_nonneg (prefixMaximalOpNorm_nonneg p w) p) fun n ↦ ?_
  let σ : ℕ+ → ℝ := fun k ↦ (w k) ^ (-(1 / (p - 1)))
  let f : ℕ+ → ℝ := fun k ↦ if k ≤ n then σ k else 0
  let S : ℝ := ∑ k ∈ prefixInterval n, σ k
  have hσ_pos : ∀ k : ℕ+, 0 < σ k := fun k ↦ hw.rpow (-(1 / (p - 1))) k
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun k _ ↦ hσ_pos k) (prefixInterval_nonempty n)
  have hf_nn : ∀ k : ℕ+, 0 ≤ f k := fun k ↦ by
    dsimp [f]
    split_ifs
    · exact (hσ_pos k).le
    · exact le_rfl
  have hf_supp : ∀ k : ℕ+, k ∉ prefixInterval n → f k = 0 := fun k hk ↦ by
    dsimp [f]
    rw [mem_prefixInterval] at hk
    simp [hk]
  have hf_mem : MemWeightedLp p w f :=
    memWeightedLp_of_support_subset hp0 (fun k _ ↦ hw.nonneg k) hf_supp
  have hf_sum_abs : ∑ j ∈ prefixInterval n, |f j| = S := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n := mem_prefixInterval.mp hj
    have hj_eq : f j = σ j := by simp [f, hj_le]
    rw [hj_eq, abs_of_pos (hσ_pos j)]
  have hfin_max : ∀ k : ℕ+, prefixMaximalENorm f k < ⊤ := fun k ↦ by
    have hbd : prefixMaximalENorm f k ≤ ENNReal.ofReal S := by
      rw [prefixMaximalENorm_def]
      refine iSup₂_le fun m _ ↦ ENNReal.ofReal_le_ofReal ?_
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast m.pos
      have hsub : ∑ j ∈ prefixInterval m, |f j| ≤ S := by
        have h1 : ∑ j ∈ prefixInterval m, |f j| ≤ ∑ j ∈ prefixInterval (max m n), |f j| :=
          Finset.sum_le_sum_of_subset_of_nonneg (prefixInterval_mono (le_max_left m n))
            fun _ _ _ ↦ abs_nonneg _
        have h2 : ∑ j ∈ prefixInterval (max m n), |f j| = ∑ j ∈ prefixInterval n, |f j| := by
          symm
          refine Finset.sum_subset (prefixInterval_mono (le_max_right m n)) fun j _ hj_n ↦ ?_
          rw [hf_supp j hj_n, abs_zero]
        exact (h1.trans_eq h2).trans_eq hf_sum_abs
      exact (div_le_div_of_nonneg_right hsub (Nat.cast_nonneg _)).trans
        (div_le_self hS_pos.le hm1)
    exact lt_of_le_of_lt hbd ENNReal.ofReal_lt_top
  have hpow_term : ∀ k ∈ prefixInterval n, w k * |f k| ^ p = σ k := fun k hk ↦ by
    have hk_le : k ≤ n := mem_prefixInterval.mp hk
    have hk_eq : f k = σ k := by simp [f, hk_le]
    rw [hk_eq, abs_of_pos (hσ_pos k)]
    dsimp [σ]
    rw [← Real.rpow_mul (hw.nonneg k)]
    have hexp : 1 + -(1 / (p - 1)) * p = -(1 / (p - 1)) := by
      field_simp [hp1_pos.ne']; ring
    rw [← Real.rpow_one_add' (hw.nonneg k) (by rw [hexp]; exact neg_ne_zero.mpr (by positivity)),
      hexp]
  have hnorm_f : (weightedLpNorm p w f) ^ p = S := by
    rw [weightedLpNorm_eq_of_support_subset hp0 (fun k _ ↦ hw.nonneg k) hf_supp,
      ← Real.rpow_mul (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (hw.nonneg k) (Real.rpow_nonneg (abs_nonneg _) _)),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
    exact Finset.sum_congr rfl hpow_term
  have hmax_ge : ∀ k ∈ prefixInterval n, S / (n : ℝ) ≤ prefixMaximal f k := fun k hk ↦ by
    rw [← hf_sum_abs]
    exact avg_le_prefixMaximal (hfin_max k) (mem_prefixInterval.mp hk)
  have hLHS : (∑ k ∈ prefixInterval n, w k) * (S / (n : ℝ)) ^ p ≤
      ∑ k ∈ prefixInterval n, w k * |prefixMaximal f k| ^ p := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (hw.nonneg k)
    rw [abs_of_nonneg (prefixMaximal_nonneg f k)]
    exact Real.rpow_le_rpow (div_nonneg hS_pos.le (Nat.cast_nonneg _)) (hmax_ge k hk) hp0.le
  have hRHS_part : ∑ k ∈ prefixInterval n, w k * |prefixMaximal f k| ^ p ≤
      (weightedLpNorm p w (prefixMaximal f)) ^ p := by
    have hmax_mem : MemWeightedLp p w (prefixMaximal f) := hf_mem.prefixMaximal hp0 hw hfin
    rw [← hmax_mem.tsum_weighted_rpow hp0 hw]
    exact (hmax_mem.summable_weighted_rpow hp0 hw).sum_le_tsum (prefixInterval n)
      fun k _ ↦ mul_nonneg (hw.nonneg k) (Real.rpow_nonneg (abs_nonneg _) _)
  have hRHS_op : (weightedLpNorm p w (prefixMaximal f)) ^ p ≤
      (prefixMaximalOpNorm p w) ^ p * S := by
    rw [← hnorm_f, ← Real.mul_rpow (prefixMaximalOpNorm_nonneg p w) (weightedLpNorm_nonneg p w f)]
    exact Real.rpow_le_rpow (weightedLpNorm_nonneg p w _)
      (weightedLpNorm_prefixMaximal_le hp0 hw hfin hf_mem) hp0.le
  have hcombined : (∑ k ∈ prefixInterval n, w k) * (S / (n : ℝ)) ^ p ≤
      (prefixMaximalOpNorm p w) ^ p * S := hLHS.trans (hRHS_part.trans hRHS_op)
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hrewrite : ((∑ k ∈ prefixInterval n, w k) / (n : ℝ)) * ((S / (n : ℝ)) ^ (p - 1)) * S =
      (∑ k ∈ prefixInterval n, w k) * (S / (n : ℝ)) ^ p := by
    rw [Real.div_rpow hS_pos.le hn_pos.le, Real.div_rpow hS_pos.le hn_pos.le]
    have hSp : S ^ (p - 1) * S = S ^ p := by
      have h1 := Real.rpow_add_one hS_pos.ne' (p - 1)
      simpa [show p - 1 + 1 = p by ring] using h1.symm
    have hnp : (n : ℝ) * (n : ℝ) ^ (p - 1) = (n : ℝ) ^ p := by
      have h1 := Real.rpow_one_add' hn_pos.le (by linarith : 1 + (p - 1) ≠ 0)
      simpa [show 1 + (p - 1) = p by ring] using h1.symm
    calc
      ((∑ k ∈ prefixInterval n, w k) / (n : ℝ)) * (S ^ (p - 1) / (n : ℝ) ^ (p - 1)) * S =
          (∑ k ∈ prefixInterval n, w k) * ((S ^ (p - 1) * S) / ((n : ℝ) * (n : ℝ) ^ (p - 1))) := by
        ring
      _ = (∑ k ∈ prefixInterval n, w k) * (S ^ p / (n : ℝ) ^ p) := by rw [hSp, hnp]
  rw [← hrewrite] at hcombined
  exact le_of_mul_le_mul_right hcombined hS_pos

/-- Boundedness of `prefixMaximal` on $\ell_p(w)$ for $1 < p$ implies `IsPrefixAp p w`. -/
theorem isPrefixAp_of_prefixMaximalOpENorm_lt_top {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) (hfin : prefixMaximalOpENorm p w < ⊤) : IsPrefixAp p w :=
  (isPrefixAp_and_norm_le_of_prefixMaximalOpENorm_lt_top hp hw hfin).1

/-- Quantitative necessity bound $[w]_{\mathcal{A}_p} \le \|\mathcal{M}\|_{\ell_p(w)}^p$. -/
theorem prefixApNorm_le_prefixMaximalOpNorm_rpow {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) (hfin : prefixMaximalOpENorm p w < ⊤) :
    prefixApNorm p w ≤ (prefixMaximalOpNorm p w) ^ p :=
  (isPrefixAp_and_norm_le_of_prefixMaximalOpENorm_lt_top hp hw hfin).2

/-! ### Section 3: Explicit quantitative decay and operator-norm bound functions -/

/-- Dyadic decay parameter $\theta(p, A) = 1 - (2^p \max(A, 1))^{-1/(p-1)} \in (0, 1)$. -/
noncomputable def prefixMaximalDecay (p A : ℝ) : ℝ :=
  1 - ((2 : ℝ) ^ p * max A 1) ^ (-(1 / (p - 1)))

/-- Explicit quantitative $\ell_p(w)$ maximal bound depending only on `p` and `A`. -/
noncomputable def prefixMaximalBound (p A : ℝ) : ℝ :=
  (p / (p - 1)) ^ ((p - 1) / p) *
    ((2 : ℝ) ^ p * max A 1 / (1 - (prefixMaximalDecay p A) ^ ((p - 1) / p))) ^ (1 / p)

/-- Definitional unfolding of `prefixMaximalDecay`. -/
theorem prefixMaximalDecay_def (p A : ℝ) :
    prefixMaximalDecay p A = 1 - ((2 : ℝ) ^ p * max A 1) ^ (-(1 / (p - 1))) := rfl

/-- Definitional unfolding of `prefixMaximalBound`. -/
theorem prefixMaximalBound_def (p A : ℝ) :
    prefixMaximalBound p A =
      (p / (p - 1)) ^ ((p - 1) / p) *
        ((2 : ℝ) ^ p * max A 1 / (1 - (prefixMaximalDecay p A) ^ ((p - 1) / p))) ^ (1 / p) := rfl

/-- Positivity of `prefixMaximalDecay p A` for `1 < p`. -/
theorem prefixMaximalDecay_pos {p : ℝ} (hp : 1 < p) (A : ℝ) : 0 < prefixMaximalDecay p A := by
  have hbase_gt : 1 < (2 : ℝ) ^ p * max A 1 := by
    have h2p : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow one_lt_two (zero_lt_one.trans hp)
    exact one_lt_mul_of_lt_of_le h2p (le_max_right A 1)
  have hpow_gt : 1 < ((2 : ℝ) ^ p * max A 1) ^ (1 / (p - 1)) :=
    Real.one_lt_rpow hbase_gt (one_div_pos.mpr (sub_pos.mpr hp))
  have hneg_lt : ((2 : ℝ) ^ p * max A 1) ^ (-(1 / (p - 1))) < 1 := by
    rw [Real.rpow_neg (zero_le_one.trans hbase_gt.le)]
    exact inv_lt_one_of_one_lt₀ hpow_gt
  rw [prefixMaximalDecay]
  linarith

/-- Strict upper bound `prefixMaximalDecay p A < 1`. -/
theorem prefixMaximalDecay_lt_one (p A : ℝ) : prefixMaximalDecay p A < 1 := by
  have hbase_pos : 0 < (2 : ℝ) ^ p * max A 1 :=
    mul_pos (Real.rpow_pos_of_pos two_pos p) (lt_of_lt_of_le zero_lt_one (le_max_right A 1))
  have hneg_pos : 0 < ((2 : ℝ) ^ p * max A 1) ^ (-(1 / (p - 1))) :=
    Real.rpow_pos_of_pos hbase_pos _
  rw [prefixMaximalDecay]
  linarith

/-- Monotonicity of `prefixMaximalDecay p` in `A` for fixed `1 < p`. -/
theorem prefixMaximalDecay_mono_right {p : ℝ} (hp : 1 < p) {A₁ A₂ : ℝ} (hA : A₁ ≤ A₂) :
    prefixMaximalDecay p A₁ ≤ prefixMaximalDecay p A₂ := by
  have h2p_pos : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos p
  have hbase₁_pos : 0 < (2 : ℝ) ^ p * max A₁ 1 :=
    mul_pos h2p_pos (lt_of_lt_of_le zero_lt_one (le_max_right A₁ 1))
  have hbase_le : (2 : ℝ) ^ p * max A₁ 1 ≤ (2 : ℝ) ^ p * max A₂ 1 :=
    mul_le_mul_of_nonneg_left (max_le_max_right 1 hA) h2p_pos.le
  have hexp_pos : 0 < 1 / (p - 1) := one_div_pos.mpr (sub_pos.mpr hp)
  have hpow_le : ((2 : ℝ) ^ p * max A₁ 1) ^ (1 / (p - 1)) ≤
      ((2 : ℝ) ^ p * max A₂ 1) ^ (1 / (p - 1)) :=
    Real.rpow_le_rpow hbase₁_pos.le hbase_le hexp_pos.le
  have hpow₁_pos : 0 < ((2 : ℝ) ^ p * max A₁ 1) ^ (1 / (p - 1)) :=
    Real.rpow_pos_of_pos hbase₁_pos _
  have hneg_le : ((2 : ℝ) ^ p * max A₂ 1) ^ (-(1 / (p - 1))) ≤
      ((2 : ℝ) ^ p * max A₁ 1) ^ (-(1 / (p - 1))) := by
    rw [Real.rpow_neg hbase₁_pos.le, Real.rpow_neg (hbase₁_pos.trans_le hbase_le).le]
    exact inv_anti₀ hpow₁_pos hpow_le
  rw [prefixMaximalDecay, prefixMaximalDecay]
  linarith

/-- Strict positivity of `prefixMaximalBound p A` for `1 < p`. -/
theorem prefixMaximalBound_pos {p : ℝ} (hp : 1 < p) (A : ℝ) : 0 < prefixMaximalBound p A := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hα_pos : 0 < (p - 1) / p := div_pos hp1_pos hp0
  have hθ_pos : 0 < prefixMaximalDecay p A := prefixMaximalDecay_pos hp A
  have hθ_lt : prefixMaximalDecay p A < 1 := prefixMaximalDecay_lt_one p A
  have hρ_lt : (prefixMaximalDecay p A) ^ ((p - 1) / p) < 1 :=
    Real.rpow_lt_one hθ_pos.le hθ_lt hα_pos
  have hbase_pos : 0 < (2 : ℝ) ^ p * max A 1 :=
    mul_pos (Real.rpow_pos_of_pos two_pos p) (lt_of_lt_of_le zero_lt_one (le_max_right A 1))
  rw [prefixMaximalBound]
  exact mul_pos (Real.rpow_pos_of_pos (div_pos hp0 hp1_pos) _)
    (Real.rpow_pos_of_pos (div_pos hbase_pos (sub_pos.mpr hρ_lt)) _)

/-- Monotonicity of `prefixMaximalBound p` on `[1, ∞)` for fixed `1 < p`. -/
theorem prefixMaximalBound_mono_right {p : ℝ} (hp : 1 < p) :
    MonotoneOn (prefixMaximalBound p) (Set.Ici 1) := by
  intro A₁ _ A₂ _ hA
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hα_pos : 0 < (p - 1) / p := div_pos hp1_pos hp0
  have h2p_pos : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos p
  have hnum_pos : 0 < (2 : ℝ) ^ p * max A₁ 1 :=
    mul_pos h2p_pos (lt_of_lt_of_le zero_lt_one (le_max_right A₁ 1))
  have hnum_le : (2 : ℝ) ^ p * max A₁ 1 ≤ (2 : ℝ) ^ p * max A₂ 1 :=
    mul_le_mul_of_nonneg_left (max_le_max_right 1 hA) h2p_pos.le
  have hθ₁_pos : 0 < prefixMaximalDecay p A₁ := prefixMaximalDecay_pos hp A₁
  have hθ₂_lt : prefixMaximalDecay p A₂ < 1 := prefixMaximalDecay_lt_one p A₂
  have hθ_le : prefixMaximalDecay p A₁ ≤ prefixMaximalDecay p A₂ :=
    prefixMaximalDecay_mono_right hp hA
  have hρ_le : (prefixMaximalDecay p A₁) ^ ((p - 1) / p) ≤
      (prefixMaximalDecay p A₂) ^ ((p - 1) / p) :=
    Real.rpow_le_rpow hθ₁_pos.le hθ_le hα_pos.le
  have hρ₂_lt : (prefixMaximalDecay p A₂) ^ ((p - 1) / p) < 1 :=
    Real.rpow_lt_one (hθ₁_pos.trans_le hθ_le).le hθ₂_lt hα_pos
  have hden₂_pos : 0 < 1 - (prefixMaximalDecay p A₂) ^ ((p - 1) / p) := sub_pos.mpr hρ₂_lt
  have hden_le : 1 - (prefixMaximalDecay p A₂) ^ ((p - 1) / p) ≤
      1 - (prefixMaximalDecay p A₁) ^ ((p - 1) / p) := by linarith
  have hquot_le : (2 : ℝ) ^ p * max A₁ 1 / (1 - (prefixMaximalDecay p A₁) ^ ((p - 1) / p)) ≤
      (2 : ℝ) ^ p * max A₂ 1 / (1 - (prefixMaximalDecay p A₂) ^ ((p - 1) / p)) :=
    div_le_div₀ (hnum_pos.le.trans hnum_le) hnum_le hden₂_pos hden_le
  have hquot₁_nn : 0 ≤ (2 : ℝ) ^ p * max A₁ 1 / (1 - (prefixMaximalDecay p A₁) ^ ((p - 1) / p)) :=
    div_nonneg hnum_pos.le (hden₂_pos.trans_le hden_le).le
  rw [prefixMaximalBound, prefixMaximalBound]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hquot₁_nn hquot_le (one_div_pos.mpr hp0).le)
    (Real.rpow_nonneg (div_nonneg hp0.le hp1_pos.le) _)

/-! ### Section 4: Quantitative sufficiency (`IsPrefixAp p w` implies boundedness) -/

private def powTwoPNat (t : ℕ) : ℕ+ := ⟨2 ^ t, pow_pos (by norm_num) t⟩

private theorem powTwoPNat_coe (t : ℕ) : ((powTwoPNat t : ℕ+) : ℕ) = 2 ^ t := rfl

private theorem prefixInterval_two_mul_disjoint_Ioc (n : ℕ+) :
    Disjoint (prefixInterval n) (Finset.Ioc n (2 * n)) := by
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  rw [mem_prefixInterval] at hk₁
  rw [Finset.mem_Ioc] at hk₂
  exact absurd hk₂.1 (not_lt_of_ge hk₁)

private theorem prefixInterval_two_mul_eq_union (n : ℕ+) :
    prefixInterval (2 * n) = prefixInterval n ∪ Finset.Ioc n (2 * n) := by
  ext k
  simp only [mem_prefixInterval, Finset.mem_union, Finset.mem_Ioc]
  exact ⟨fun hk ↦ (le_or_gt k n).imp id fun hlt ↦ ⟨hlt, hk⟩,
    fun h ↦ h.elim (fun hle ↦ hle.trans (by
      change (n : ℕ) ≤ 2 * (n : ℕ); omega)) fun hlt ↦ hlt.2⟩

private theorem prefixSum_dual_dyadic_step {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (n : ℕ+) :
    ∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (p - 1))) ≤
      prefixMaximalDecay p (prefixApNorm p w) *
        ∑ k ∈ prefixInterval (2 * n), (w k) ^ (-(1 / (p - 1))) := by
  let σ : ℕ+ → ℝ := fun k ↦ (w k) ^ (-(1 / (p - 1)))
  let W : ℕ+ → ℝ := fun m ↦ ∑ k ∈ prefixInterval m, w k
  let S : ℕ+ → ℝ := fun m ↦ ∑ k ∈ prefixInterval m, σ k
  let T : Finset ℕ+ := Finset.Ioc n (2 * n)
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := .conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hS_split : S (2 * n) = S n + ∑ k ∈ T, σ k := by
    dsimp [S]
    rw [prefixInterval_two_mul_eq_union n,
      Finset.sum_union (prefixInterval_two_mul_disjoint_Ioc n)]
  have hW_split : W (2 * n) = W n + ∑ k ∈ T, w k := by
    dsimp [W]
    rw [prefixInterval_two_mul_eq_union n,
      Finset.sum_union (prefixInterval_two_mul_disjoint_Ioc n)]
  have hW_le : ∑ k ∈ T, w k ≤ W (2 * n) := by
    linarith [hw.1.sum_prefixInterval_nonneg n]
  have hT_card : (T.card : ℝ) = (n : ℝ) := by
    dsimp [T]
    rw [PNat.card_Ioc]
    have hsub : ((2 * n : ℕ+) : ℕ) - (n : ℕ) = (n : ℕ) := by
      change 2 * (n : ℕ) - (n : ℕ) = (n : ℕ); omega
    rw [hsub]
  have hhold := unweighted_holder_finset T hpq
    (f := fun k ↦ (w k) ^ (1 / p)) (g := fun k ↦ (w k) ^ (-(1 / p)))
    (fun k _ ↦ Real.rpow_nonneg (hw.1.nonneg k) _)
    (fun k _ ↦ Real.rpow_nonneg (hw.1.nonneg k) _)
  have hlhs : ∑ k ∈ T, (w k) ^ (1 / p) * (w k) ^ (-(1 / p)) = (n : ℝ) := by
    have h1 : ∀ k ∈ T, (w k) ^ (1 / p) * (w k) ^ (-(1 / p)) = 1 := fun k _ ↦ by
      rw [← Real.rpow_add (hw.1 k), add_neg_cancel, Real.rpow_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hT_card]
  have hfp : ∑ k ∈ T, ((w k) ^ (1 / p)) ^ p = ∑ k ∈ T, w k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← Real.rpow_mul (hw.1.nonneg k), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hgq : ∑ k ∈ T, ((w k) ^ (-(1 / p))) ^ q = S (2 * n) - S n := by
    have hsum : ∑ k ∈ T, ((w k) ^ (-(1 / p))) ^ q = ∑ k ∈ T, σ k :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp [σ]
        rw [← Real.rpow_mul (hw.1.nonneg k)]
        congr 1; dsimp [q]; field_simp [hp0.ne', hp1_pos.ne']
    rw [hsum]; linarith [hS_split]
  rw [hlhs, hfp, hgq] at hhold
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hS_pos : 0 < S (2 * n) := (hw.1.rpow _).sum_prefixInterval_pos (2 * n)
  have hdiff_nn : 0 ≤ S (2 * n) - S n := by
    rw [show S (2 * n) - S n = ∑ k ∈ T, σ k by linarith [hS_split]]
    exact Finset.sum_nonneg fun k _ ↦ (hw.1.rpow _).nonneg k
  have hW2_nn : 0 ≤ W (2 * n) := hw.1.sum_prefixInterval_nonneg (2 * n)
  have hstep1 : (n : ℝ) ≤ W (2 * n) ^ (1 / p) * (S (2 * n) - S n) ^ (1 / q) :=
    hhold.trans (mul_le_mul (Real.rpow_le_rpow
      (Finset.sum_nonneg fun k _ ↦ hw.1.nonneg k) hW_le (one_div_pos.mpr hp0).le)
      le_rfl (Real.rpow_nonneg hdiff_nn _) (Real.rpow_nonneg hW2_nn _))
  have hstep2 : (n : ℝ) ^ p ≤ W (2 * n) * (S (2 * n) - S n) ^ (p - 1) := by
    have hr := Real.rpow_le_rpow hn_pos.le hstep1 hp0.le
    have hqp : (1 / q) * p = p - 1 := by dsimp [q]; field_simp [hp0.ne', hp1_pos.ne']
    rwa [Real.mul_rpow (Real.rpow_nonneg hW2_nn _) (Real.rpow_nonneg hdiff_nn _),
      ← Real.rpow_mul hW2_nn, one_div_mul_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_mul hdiff_nn, hqp] at hr
  have hAp := hw.pairing_le_norm hp (2 * n)
  have h2n_coe : ((2 * n : ℕ+) : ℝ) = 2 * (n : ℝ) := by
    change ((2 * (n : ℕ) : ℕ) : ℝ) = 2 * (n : ℝ); push_cast; rfl
  have hW_Ap : W (2 * n) ≤
      prefixApNorm p w * (2 * (n : ℝ)) ^ p * (S (2 * n)) ^ (-(p - 1)) := by
    change (W (2 * n) / ((2 * n : ℕ+) : ℝ)) *
        ((S (2 * n) / ((2 * n : ℕ+) : ℝ)) ^ (p - 1)) ≤ prefixApNorm p w at hAp
    rw [h2n_coe, Real.div_rpow hS_pos.le (by positivity)] at hAp
    have h2np_pos : 0 < (2 * (n : ℝ)) ^ p := Real.rpow_pos_of_pos (by positivity) p
    have h2n_split : (2 * (n : ℝ)) * (2 * (n : ℝ)) ^ (p - 1) = (2 * (n : ℝ)) ^ p := by
      have h1 := Real.rpow_one_add' (by positivity : 0 ≤ 2 * (n : ℝ))
        (by linarith : 1 + (p - 1) ≠ 0)
      simpa [show 1 + (p - 1) = p by ring] using h1.symm
    have hmul : W (2 * n) * (S (2 * n)) ^ (p - 1) / (2 * (n : ℝ)) ^ p ≤ prefixApNorm p w := by
      refine le_of_eq_of_le ?_ hAp
      rw [← h2n_split]; ring
    have hW_bd : W (2 * n) * (S (2 * n)) ^ (p - 1) ≤ prefixApNorm p w * (2 * (n : ℝ)) ^ p :=
      (div_le_iff₀ h2np_pos).mp hmul
    rw [Real.rpow_neg hS_pos.le]
    exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hS_pos _)).mpr hW_bd
  have hstep3 : (n : ℝ) ^ p ≤ prefixApNorm p w * (2 * (n : ℝ)) ^ p *
      ((S (2 * n) - S n) / S (2 * n)) ^ (p - 1) := by
    have hdiv_eq : ((S (2 * n) - S n) / S (2 * n)) ^ (p - 1) =
        (S (2 * n)) ^ (-(p - 1)) * (S (2 * n) - S n) ^ (p - 1) := by
      rw [Real.div_rpow hdiff_nn hS_pos.le, Real.rpow_neg hS_pos.le]; ring
    refine hstep2.trans ?_
    rw [hdiv_eq]
    calc
      W (2 * n) * (S (2 * n) - S n) ^ (p - 1) ≤
          (prefixApNorm p w * (2 * (n : ℝ)) ^ p * (S (2 * n)) ^ (-(p - 1))) *
            (S (2 * n) - S n) ^ (p - 1) :=
        mul_le_mul_of_nonneg_right hW_Ap (Real.rpow_nonneg hdiff_nn _)
      _ = prefixApNorm p w * (2 * (n : ℝ)) ^ p *
            ((S (2 * n)) ^ (-(p - 1)) * (S (2 * n) - S n) ^ (p - 1)) := by ring
  have hnp_pos : 0 < (n : ℝ) ^ p := Real.rpow_pos_of_pos hn_pos p
  have hstep4 : 1 ≤ ((2 : ℝ) ^ p * prefixApNorm p w) *
      ((S (2 * n) - S n) / S (2 * n)) ^ (p - 1) := by
    rw [Real.mul_rpow two_pos.le hn_pos.le] at hstep3
    have hstep3' : 1 * (n : ℝ) ^ p ≤
        ((2 : ℝ) ^ p * prefixApNorm p w * ((S (2 * n) - S n) / S (2 * n)) ^ (p - 1)) *
          (n : ℝ) ^ p := by
      rw [one_mul]
      exact hstep3.trans_eq (by ring)
    exact le_of_mul_le_mul_right hstep3' hnp_pos
  have hA1 : 1 ≤ prefixApNorm p w := hw.one_le_norm
  have hmaxA : max (prefixApNorm p w) 1 = prefixApNorm p w := max_eq_left hA1
  have hB_pos : 0 < (2 : ℝ) ^ p * prefixApNorm p w :=
    mul_pos (Real.rpow_pos_of_pos two_pos p) (lt_of_lt_of_le zero_lt_one hA1)
  have hinv_le : ((2 : ℝ) ^ p * prefixApNorm p w)⁻¹ ≤
      ((S (2 * n) - S n) / S (2 * n)) ^ (p - 1) :=
    (inv_le_iff_one_le_mul₀' hB_pos).mpr hstep4
  have hrpow := Real.rpow_le_rpow (inv_nonneg.mpr hB_pos.le) hinv_le (one_div_pos.mpr hp1_pos).le
  rw [← Real.rpow_mul (div_nonneg hdiff_nn hS_pos.le), mul_one_div_cancel hp1_pos.ne',
    Real.rpow_one, Real.inv_rpow hB_pos.le, ← Real.rpow_neg hB_pos.le] at hrpow
  have hdecay_eq : prefixMaximalDecay p (prefixApNorm p w) =
      1 - ((2 : ℝ) ^ p * prefixApNorm p w) ^ (-(1 / (p - 1))) := by
    rw [prefixMaximalDecay, hmaxA]
  have hfrac : S n / S (2 * n) ≤ prefixMaximalDecay p (prefixApNorm p w) := by
    rw [hdecay_eq]
    have hsub : (S (2 * n) - S n) / S (2 * n) = 1 - S n / S (2 * n) := by
      rw [sub_div, div_self hS_pos.ne']
    linarith [hsub]
  exact (div_le_iff₀ hS_pos).mp hfrac

private theorem prefixSum_dual_dyadic_iter {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (r : ℕ+) :
    ∀ t : ℕ,
      (∑ k ∈ prefixInterval (powTwoPNat t * r), (w k) ^ (-(1 / (p - 1)))) ^ (-((p - 1) / p)) ≤
        (prefixMaximalDecay p (prefixApNorm p w) ^ ((p - 1) / p)) ^ t *
          (∑ k ∈ prefixInterval r, (w k) ^ (-(1 / (p - 1)))) ^ (-((p - 1) / p)) := by
  let σ : ℕ+ → ℝ := fun k ↦ (w k) ^ (-(1 / (p - 1)))
  let S : ℕ+ → ℝ := fun m ↦ ∑ k ∈ prefixInterval m, σ k
  let θ : ℝ := prefixMaximalDecay p (prefixApNorm p w)
  have hθ_pos : 0 < θ := prefixMaximalDecay_pos hp _
  have hS_iter : ∀ t : ℕ, S r ≤ θ ^ t * S (powTwoPNat t * r) := by
    intro t
    induction t with
    | zero =>
      have h1 : powTwoPNat 0 * r = r := PNat.coe_injective (by simp [powTwoPNat])
      simp [h1]
    | @succ t ih =>
      have hmul : powTwoPNat (t + 1) * r = 2 * (powTwoPNat t * r) :=
        PNat.coe_injective (by change 2 ^ (t + 1) * (r : ℕ) = 2 * (2 ^ t * (r : ℕ)); ring)
      have hstep := prefixSum_dual_dyadic_step hp hw (powTwoPNat t * r)
      have hstep' : S (powTwoPNat t * r) ≤ θ * S (powTwoPNat (t + 1) * r) := by
        simpa [S, σ, θ, hmul] using hstep
      calc
        S r ≤ θ ^ t * S (powTwoPNat t * r) := ih
        _ ≤ θ ^ t * (θ * S (powTwoPNat (t + 1) * r)) :=
          mul_le_mul_of_nonneg_left hstep' (pow_nonneg hθ_pos.le t)
        _ = θ ^ (t + 1) * S (powTwoPNat (t + 1) * r) := by rw [pow_succ']; ring
  intro t
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα_pos : 0 < (p - 1) / p := div_pos (sub_pos.mpr hp) hp0
  have hSr_pos : 0 < S r := (hw.1.rpow _).sum_prefixInterval_pos r
  have hStr_pos : 0 < S (powTwoPNat t * r) :=
    (hw.1.rpow _).sum_prefixInterval_pos (powTwoPNat t * r)
  have hrpow := Real.rpow_le_rpow hSr_pos.le (hS_iter t) hα_pos.le
  rw [Real.mul_rpow (pow_nonneg hθ_pos.le t) hStr_pos.le] at hrpow
  have hθ_comm : (θ ^ t) ^ ((p - 1) / p) = (θ ^ ((p - 1) / p)) ^ t := by
    rw [← Real.rpow_natCast θ t, ← Real.rpow_mul hθ_pos.le, mul_comm (t : ℝ),
      Real.rpow_mul hθ_pos.le, Real.rpow_natCast]
  rw [hθ_comm] at hrpow
  change S (powTwoPNat t * r) ^ (-((p - 1) / p)) ≤
    (θ ^ ((p - 1) / p)) ^ t * S r ^ (-((p - 1) / p))
  rw [Real.rpow_neg hStr_pos.le, Real.rpow_neg hSr_pos.le]
  have ha : 0 < S (powTwoPNat t * r) ^ ((p - 1) / p) := Real.rpow_pos_of_pos hStr_pos _
  have hb : 0 < S r ^ ((p - 1) / p) := Real.rpow_pos_of_pos hSr_pos _
  have h1 : 1 ≤ (θ ^ ((p - 1) / p)) ^ t * S (powTwoPNat t * r) ^ ((p - 1) / p) *
      (S r ^ ((p - 1) / p))⁻¹ :=
    (le_mul_inv_iff₀ hb).mpr (by simpa [one_mul] using hrpow)
  exact (inv_le_iff_one_le_mul₀' ha).mpr (h1.trans_eq (by ring))

private theorem rpow_diff_le_concave {p x y : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 < y) :
    (y - x) * y ^ (-(1 / p)) ≤ (p / (p - 1)) * (y ^ ((p - 1) / p) - x ^ ((p - 1) / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  let α : ℝ := (p - 1) / p
  have hα_pos : 0 < α := div_pos hp1_pos hp0
  have h1α : 1 - α = 1 / p := by dsimp [α]; field_simp [hp0.ne']; ring
  have h1α_pos : 0 < 1 - α := by rw [h1α]; exact one_div_pos.mpr hp0
  have ham := Real.geom_mean_le_arith_mean2_weighted hα_pos.le h1α_pos.le
    (div_nonneg hx hy.le) zero_le_one (by ring)
  simp only [Real.one_rpow, mul_one] at ham
  have hstep : α * (1 - x / y) ≤ 1 - (x / y) ^ α := by linarith
  have hyα_pos : 0 < y ^ α := Real.rpow_pos_of_pos hy α
  have hmul := mul_le_mul_of_nonneg_left hstep hyα_pos.le
  have hlhs : y ^ α * (α * (1 - x / y)) = α * ((y - x) * y ^ (-(1 / p))) := by
    have h1x : 1 - x / y = (y - x) / y := by field_simp [hy.ne']
    have hy_div : y ^ α / y = y ^ (-(1 / p)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one y, ← Real.rpow_add hy]
      congr 1; dsimp [α]; field_simp [hp0.ne']; ring
    rw [h1x]
    calc
      y ^ α * (α * ((y - x) / y)) = α * ((y - x) * (y ^ α / y)) := by ring
      _ = α * ((y - x) * y ^ (-(1 / p))) := by rw [hy_div]
  have hrhs : y ^ α * (1 - (x / y) ^ α) = y ^ α - x ^ α := by
    rw [Real.div_rpow hx hy.le, mul_sub, mul_one, mul_div_cancel₀ _ hyα_pos.ne']
  rw [hlhs, hrhs] at hmul
  exact ((le_div_iff₀' hα_pos).mpr hmul).trans_eq
    (by dsimp [α]; field_simp [hp0.ne', hp1_pos.ne'])

private theorem sum_dual_prefix_telescope {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) (n : ℕ+) :
    ∑ j ∈ prefixInterval n, (w j) ^ (-(1 / (p - 1))) *
        (∑ k ∈ prefixInterval j, (w k) ^ (-(1 / (p - 1)))) ^ (-(1 / p)) ≤
      (p / (p - 1)) * (∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (p - 1)))) ^ ((p - 1) / p) := by
  let σ : ℕ+ → ℝ := fun k ↦ (w k) ^ (-(1 / (p - 1)))
  let S : ℕ+ → ℝ := fun m ↦ ∑ k ∈ prefixInterval m, σ k
  let S₀ : ℕ → ℝ := fun m ↦ if hm : 0 < m then S ⟨m, hm⟩ else 0
  have hS₀_coe : ∀ j : ℕ+, S₀ (j : ℕ) = S j := fun j ↦ by
    dsimp [S₀]; split_ifs with hj <;> [rfl; exact absurd j.pos hj]
  have hS₀_diff : ∀ j : ℕ+, S j - S₀ ((j : ℕ) - 1) = σ j := fun j ↦ by
    by_cases hj : (j : ℕ) = 1
    · have hj1 : j = 1 := PNat.coe_injective hj
      subst hj1
      simp [S₀, S]
    · have hj_gt : 1 < (j : ℕ) := lt_of_le_of_ne j.pos (Ne.symm hj)
      have hj'_pos : 0 < (j : ℕ) - 1 := Nat.sub_pos_of_lt hj_gt
      let j' : ℕ+ := ⟨(j : ℕ) - 1, hj'_pos⟩
      have hS₀' : S₀ ((j : ℕ) - 1) = S j' := by simp [S₀, hj'_pos, j']
      have hsplit : prefixInterval j = insert j (prefixInterval j') := by
        ext k
        simp only [mem_prefixInterval, Finset.mem_insert]
        constructor
        · intro hkj
          have h1 : (k : ℕ) ≤ (j : ℕ) := hkj
          rcases h1.eq_or_lt with hkeq | hklt
          · exact Or.inl (PNat.coe_injective hkeq)
          · exact Or.inr (Nat.le_sub_one_of_lt hklt)
        · rintro (rfl | hkj')
          · exact le_rfl
          · exact hkj'.trans (by change (j : ℕ) - 1 ≤ (j : ℕ); omega)
      have hnotin : j ∉ prefixInterval j' := by
        rw [mem_prefixInterval]
        change ¬ ((j : ℕ) ≤ (j : ℕ) - 1)
        omega
      rw [hS₀']
      dsimp [S]
      rw [hsplit, Finset.sum_insert hnotin]
      ring
  have hS₀_nn : ∀ m : ℕ, 0 ≤ S₀ m := fun m ↦ by
    dsimp [S₀]
    split_ifs with hm
    · exact ((hw.rpow _).sum_prefixInterval_nonneg ⟨m, hm⟩)
    · exact le_rfl
  have hterm_le : ∀ j ∈ prefixInterval n, σ j * (S j) ^ (-(1 / p)) ≤
      (p / (p - 1)) * (S₀ (j : ℕ) ^ ((p - 1) / p) - S₀ ((j : ℕ) - 1) ^ ((p - 1) / p)) :=
      fun j _ ↦ by
    have hSj_pos : 0 < S j := (hw.rpow _).sum_prefixInterval_pos j
    calc
      σ j * (S j) ^ (-(1 / p)) = (S j - S₀ ((j : ℕ) - 1)) * (S j) ^ (-(1 / p)) := by
        rw [hS₀_diff j]
      _ ≤ (p / (p - 1)) * ((S j) ^ ((p - 1) / p) - S₀ ((j : ℕ) - 1) ^ ((p - 1) / p)) :=
        rpow_diff_le_concave hp (hS₀_nn _) hSj_pos
      _ = (p / (p - 1)) * (S₀ (j : ℕ) ^ ((p - 1) / p) - S₀ ((j : ℕ) - 1) ^ ((p - 1) / p)) := by
        rw [hS₀_coe j]
  refine (Finset.sum_le_sum hterm_le).trans ?_
  rw [← Finset.mul_sum]
  let F : ℕ → ℝ := fun m ↦ S₀ m ^ ((p - 1) / p)
  have hsum_eq : ∑ j ∈ prefixInterval n, (F (j : ℕ) - F ((j : ℕ) - 1)) =
      ∑ i ∈ Finset.range (n : ℕ), (F (i + 1) - F i) := by
    refine Finset.sum_bij (fun j _ ↦ (j : ℕ) - 1)
      (fun j hj ↦ Finset.mem_range.mpr (by
        have hj_le : (j : ℕ) ≤ (n : ℕ) := mem_prefixInterval.mp hj
        have hj_pos : 0 < (j : ℕ) := j.pos
        omega))
      (fun j₁ _ j₂ _ h ↦ PNat.coe_injective (by
        have h1 : 0 < (j₁ : ℕ) := j₁.pos
        have h2 : 0 < (j₂ : ℕ) := j₂.pos
        omega))
      (fun i hi ↦ ⟨⟨i + 1, Nat.succ_pos i⟩,
        mem_prefixInterval.mpr (Finset.mem_range.mp hi), by simp⟩)
      (fun j _ ↦ by
        have hj_pos : 0 < (j : ℕ) := j.pos
        have hj1 : (j : ℕ) - 1 + 1 = (j : ℕ) := Nat.sub_add_cancel hj_pos
        rw [hj1])
  rw [show ∑ j ∈ prefixInterval n, (S₀ (j : ℕ) ^ ((p - 1) / p) - S₀ ((j : ℕ) - 1) ^ ((p - 1) / p)) =
      ∑ j ∈ prefixInterval n, (F (j : ℕ) - F ((j : ℕ) - 1)) from rfl, hsum_eq,
    Finset.sum_range_sub F (n : ℕ)]
  have hF0 : F 0 = 0 := by
    dsimp [F, S₀]
    exact Real.zero_rpow (div_pos (sub_pos.mpr hp) (zero_lt_one.trans hp)).ne'
  rw [hF0, sub_zero]
  exact mul_le_mul_of_nonneg_left (le_of_eq (by dsimp [F]; rw [hS₀_coe n]))
    (div_nonneg (zero_lt_one.trans hp).le (sub_pos.mpr hp).le)

private theorem sum_rpow_le_halmos_schur {p : ℝ} (hp : 1 < p) {w g : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) (hg : ∀ j : ℕ+, 0 ≤ g j) (n : ℕ+) :
    (∑ j ∈ prefixInterval n, g j) ^ p ≤
      (p / (p - 1)) ^ (p - 1) *
        (∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (p - 1)))) ^ ((p - 1) ^ 2 / p) *
        ∑ j ∈ prefixInterval n, w j * (g j) ^ p *
          (∑ k ∈ prefixInterval j, (w k) ^ (-(1 / (p - 1)))) ^ ((p - 1) / p) := by
  let σ : ℕ+ → ℝ := fun k ↦ (w k) ^ (-(1 / (p - 1)))
  let S : ℕ+ → ℝ := fun m ↦ ∑ k ∈ prefixInterval m, σ k
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := .conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  let u : ℕ+ → ℝ := fun j ↦ g j * (w j) ^ (1 / p) * (S j) ^ ((p - 1) / p ^ 2)
  let v : ℕ+ → ℝ := fun j ↦ (σ j) ^ ((p - 1) / p) * (S j) ^ (-((p - 1) / p ^ 2))
  have hu_nn : ∀ j ∈ prefixInterval n, 0 ≤ u j := fun j _ ↦
    mul_nonneg (mul_nonneg (hg j) (Real.rpow_nonneg (hw.nonneg j) _))
      (Real.rpow_nonneg ((hw.rpow _).sum_prefixInterval_nonneg j) _)
  have hv_nn : ∀ j ∈ prefixInterval n, 0 ≤ v j := fun j _ ↦
    mul_nonneg (Real.rpow_nonneg ((hw.rpow _).nonneg j) _)
      (Real.rpow_nonneg ((hw.rpow _).sum_prefixInterval_nonneg j) _)
  have huv : ∀ j ∈ prefixInterval n, u j * v j = g j := fun j _ ↦ by
    have hSj_pos : 0 < S j := (hw.rpow _).sum_prefixInterval_pos j
    have hw_prod : (w j) ^ (1 / p) * (σ j) ^ ((p - 1) / p) = 1 := by
      dsimp [σ]
      rw [← Real.rpow_mul (hw.nonneg j), ← Real.rpow_add (hw.pos j)]
      have hexp : 1 / p + -(1 / (p - 1)) * ((p - 1) / p) = 0 := by
        field_simp [hp0.ne', hp1_pos.ne']; ring
      rw [hexp, Real.rpow_zero]
    have hS_prod : (S j) ^ ((p - 1) / p ^ 2) * (S j) ^ (-((p - 1) / p ^ 2)) = 1 := by
      rw [← Real.rpow_add hSj_pos, add_neg_cancel, Real.rpow_zero]
    calc
      u j * v j = g j * ((w j) ^ (1 / p) * (σ j) ^ ((p - 1) / p)) *
          ((S j) ^ ((p - 1) / p ^ 2) * (S j) ^ (-((p - 1) / p ^ 2))) := by
        dsimp [u, v]; ring
      _ = g j := by rw [hw_prod, hS_prod, mul_one, mul_one]
  have hup : ∀ j ∈ prefixInterval n, (u j) ^ p = w j * (g j) ^ p * (S j) ^ ((p - 1) / p) :=
      fun j _ ↦ by
    have hSj_nn : 0 ≤ S j := (hw.rpow _).sum_prefixInterval_nonneg j
    dsimp [u]
    rw [Real.mul_rpow (mul_nonneg (hg j) (Real.rpow_nonneg (hw.nonneg j) _))
        (Real.rpow_nonneg hSj_nn _),
      Real.mul_rpow (hg j) (Real.rpow_nonneg (hw.nonneg j) _),
      ← Real.rpow_mul (hw.nonneg j), one_div_mul_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_mul hSj_nn]
    have hexp : (p - 1) / p ^ 2 * p = (p - 1) / p := by field_simp [hp0.ne']
    rw [hexp]; ring
  have hvq : ∀ j ∈ prefixInterval n, (v j) ^ q = σ j * (S j) ^ (-(1 / p)) := fun j _ ↦ by
    have hSj_nn : 0 ≤ S j := (hw.rpow _).sum_prefixInterval_nonneg j
    have hσ_nn : 0 ≤ σ j := (hw.rpow _).nonneg j
    dsimp [v]
    rw [Real.mul_rpow (Real.rpow_nonneg hσ_nn _) (Real.rpow_nonneg hSj_nn _),
      ← Real.rpow_mul hσ_nn, ← Real.rpow_mul hSj_nn]
    have he1 : ((p - 1) / p) * q = 1 := by dsimp [q]; field_simp [hp0.ne', hp1_pos.ne']
    have he2 : (-((p - 1) / p ^ 2)) * q = -(1 / p) := by
      dsimp [q]; field_simp [hp0.ne', hp1_pos.ne']
    rw [he1, Real.rpow_one, he2]
  have hhold := unweighted_holder_finset (prefixInterval n) hpq hu_nn hv_nn
  rw [Finset.sum_congr rfl huv, Finset.sum_congr rfl hup, Finset.sum_congr rfl hvq] at hhold
  have hsum_nn : 0 ≤ ∑ j ∈ prefixInterval n, g j := Finset.sum_nonneg fun j _ ↦ hg j
  have hU_nn : 0 ≤ ∑ j ∈ prefixInterval n, w j * (g j) ^ p * (S j) ^ ((p - 1) / p) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hw.nonneg j) (Real.rpow_nonneg (hg j) _))
      (Real.rpow_nonneg ((hw.rpow _).sum_prefixInterval_nonneg j) _)
  have hV_nn : 0 ≤ ∑ j ∈ prefixInterval n, σ j * (S j) ^ (-(1 / p)) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg ((hw.rpow _).nonneg j)
      (Real.rpow_nonneg ((hw.rpow _).sum_prefixInterval_nonneg j) _)
  have hr := Real.rpow_le_rpow hsum_nn hhold hp0.le
  have hqp : (1 / q) * p = p - 1 := by dsimp [q]; field_simp [hp0.ne', hp1_pos.ne']
  rw [Real.mul_rpow (Real.rpow_nonneg hU_nn _) (Real.rpow_nonneg hV_nn _),
    ← Real.rpow_mul hU_nn, one_div_mul_cancel hp0.ne', Real.rpow_one,
    ← Real.rpow_mul hV_nn, hqp] at hr
  have hV_bd : (∑ j ∈ prefixInterval n, σ j * (S j) ^ (-(1 / p))) ^ (p - 1) ≤
      (p / (p - 1)) ^ (p - 1) * (S n) ^ ((p - 1) ^ 2 / p) := by
    have htele := sum_dual_prefix_telescope hp hw n
    have hSn_nn : 0 ≤ S n := (hw.rpow _).sum_prefixInterval_nonneg n
    have hpow := Real.rpow_le_rpow hV_nn htele hp1_pos.le
    rw [Real.mul_rpow (div_nonneg hp0.le hp1_pos.le) (Real.rpow_nonneg hSn_nn _),
      ← Real.rpow_mul hSn_nn] at hpow
    have hexp : ((p - 1) / p) * (p - 1) = (p - 1) ^ 2 / p := by ring
    rwa [hexp] at hpow
  refine hr.trans ?_
  calc
    (∑ j ∈ prefixInterval n, w j * (g j) ^ p * (S j) ^ ((p - 1) / p)) *
        (∑ j ∈ prefixInterval n, σ j * (S j) ^ (-(1 / p))) ^ (p - 1) ≤
        (∑ j ∈ prefixInterval n, w j * (g j) ^ p * (S j) ^ ((p - 1) / p)) *
          ((p / (p - 1)) ^ (p - 1) * (S n) ^ ((p - 1) ^ 2 / p)) :=
      mul_le_mul_of_nonneg_left hV_bd hU_nn
    _ = (p / (p - 1)) ^ (p - 1) * (S n) ^ ((p - 1) ^ 2 / p) *
          ∑ j ∈ prefixInterval n, w j * (g j) ^ p * (S j) ^ ((p - 1) / p) := by ring

private def truncSeq (M : ℕ+) (f : ℕ+ → ℝ) (j : ℕ+) : ℝ := if j ≤ M then |f j| else 0

private theorem truncSeq_nonneg (M : ℕ+) (f : ℕ+ → ℝ) (j : ℕ+) : 0 ≤ truncSeq M f j := by
  dsimp [truncSeq]; split_ifs <;> positivity

private theorem truncSeq_le_abs (M : ℕ+) (f : ℕ+ → ℝ) (j : ℕ+) : truncSeq M f j ≤ |f j| := by
  dsimp [truncSeq]; split_ifs <;> simp

private theorem truncSeq_eq_zero_of_lt {M j : ℕ+} (h : M < j) (f : ℕ+ → ℝ) :
    truncSeq M f j = 0 := by
  dsimp [truncSeq]; simp [not_le.mpr h]

private theorem truncSeq_mono {M₁ M₂ : ℕ+} (hM : M₁ ≤ M₂) (f : ℕ+ → ℝ) (j : ℕ+) :
    truncSeq M₁ f j ≤ truncSeq M₂ f j := by
  dsimp [truncSeq]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans hM) h2
  · exact abs_nonneg _
  · exact le_rfl

private theorem prefixMaximalENorm_truncSeq_lt_top (M : ℕ+) (f : ℕ+ → ℝ) (k : ℕ+) :
    prefixMaximalENorm (truncSeq M f) k < ⊤ := by
  let S : ℝ := ∑ j ∈ prefixInterval M, |truncSeq M f j|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hbd : prefixMaximalENorm (truncSeq M f) k ≤ ENNReal.ofReal S := by
    rw [prefixMaximalENorm_def]
    refine iSup₂_le fun n _ ↦ ENNReal.ofReal_le_ofReal ?_
    have hm1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
    have hsub : ∑ j ∈ prefixInterval n, |truncSeq M f j| ≤ S := by
      have h1 : ∑ j ∈ prefixInterval n, |truncSeq M f j| ≤
          ∑ j ∈ prefixInterval (max n M), |truncSeq M f j| :=
        Finset.sum_le_sum_of_subset_of_nonneg (prefixInterval_mono (le_max_left n M))
          fun _ _ _ ↦ abs_nonneg _
      have h2 : ∑ j ∈ prefixInterval (max n M), |truncSeq M f j| = S := by
        symm
        refine Finset.sum_subset (prefixInterval_mono (le_max_right n M)) fun j _ hj_M ↦ ?_
        rw [mem_prefixInterval] at hj_M
        rw [truncSeq_eq_zero_of_lt (lt_of_not_ge hj_M), abs_zero]
      exact h1.trans_eq h2
    exact (div_le_div_of_nonneg_right hsub (Nat.cast_nonneg _)).trans (div_le_self hS_nn hm1)
  exact lt_of_le_of_lt hbd ENNReal.ofReal_lt_top

private theorem exists_prefixMaximal_attainer_trunc {M N : ℕ+} (hMN : M ≤ N) (f : ℕ+ → ℝ)
    {k : ℕ+} (hk : k ≤ N) :
    ∃ m ∈ Finset.Icc k N,
      prefixMaximal (truncSeq M f) k =
        (∑ j ∈ prefixInterval m, truncSeq M f j) / (m : ℝ) := by
  let avg : ℕ+ → ℝ := fun n ↦ (∑ j ∈ prefixInterval n, truncSeq M f j) / (n : ℝ)
  have hne : (Finset.Icc k N).Nonempty := ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (Finset.Icc k N) avg hne
  have havg_eq : ∀ n : ℕ+, avg n = (∑ j ∈ prefixInterval n, |truncSeq M f j|) / (n : ℝ) :=
    fun n ↦ by
      dsimp [avg]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ (abs_of_nonneg (truncSeq_nonneg M f j)).symm
  have hbd : ∀ n : ℕ+, k ≤ n → avg n ≤ avg m := fun n hkn ↦ by
    by_cases hnN : n ≤ N
    · exact hm_max n (Finset.mem_Icc.mpr ⟨hkn, hnN⟩)
    · have hN_lt : N < n := lt_of_not_ge hnN
      have hsum_eq : ∑ j ∈ prefixInterval n, truncSeq M f j =
          ∑ j ∈ prefixInterval N, truncSeq M f j := by
        symm
        refine Finset.sum_subset (prefixInterval_mono hN_lt.le) fun j _ hjN ↦ ?_
        rw [mem_prefixInterval] at hjN
        exact truncSeq_eq_zero_of_lt (hMN.trans_lt (lt_of_not_ge hjN)) f
      have havg_N : avg n ≤ avg N := by
        dsimp [avg]
        rw [hsum_eq]
        exact div_le_div_of_nonneg_left
          (Finset.sum_nonneg fun j _ ↦ truncSeq_nonneg M f j)
          (Nat.cast_pos.mpr N.pos) (by exact_mod_cast hN_lt.le)
      exact havg_N.trans (hm_max N (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩))
  have hm_kn : k ≤ m := (Finset.mem_Icc.mp hm_mem).1
  have heq : prefixMaximalENorm (truncSeq M f) k = ENNReal.ofReal (avg m) := by
    refine le_antisymm ?_ ?_
    · rw [prefixMaximalENorm_def]
      exact iSup₂_le fun n hkn ↦ ENNReal.ofReal_le_ofReal ((havg_eq n).symm ▸ hbd n hkn)
    · rw [havg_eq m]
      exact ofReal_avg_le_prefixMaximalENorm (truncSeq M f) hm_kn
  refine ⟨m, hm_mem, ?_⟩
  rw [prefixMaximal_def, heq, ENNReal.toReal_ofReal
    (div_nonneg (Finset.sum_nonneg fun j _ ↦ truncSeq_nonneg M f j) (Nat.cast_nonneg _))]

private theorem dyadic_shell_omega_bound {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ} (hw : IsPrefixAp p w)
    (N : ℕ+) (ω : ℕ+ → ℝ) (hω_nn : ∀ n, 0 ≤ ω n)
    (hω_bd : ∀ b : ℕ+, ∑ n ∈ (prefixInterval N).filter (fun n ↦ n ≤ b), ω n ≤
      ∑ k ∈ prefixInterval b, w k)
    (j : ℕ+) :
    ∑ n ∈ (prefixInterval N).filter (fun n ↦ j ≤ n),
      ω n * ((n : ℝ) ^ p)⁻¹ *
        (∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (p - 1)))) ^ ((p - 1) ^ 2 / p) ≤
      ((2 : ℝ) ^ p * prefixApNorm p w /
        (1 - (prefixMaximalDecay p (prefixApNorm p w)) ^ ((p - 1) / p))) *
        (∑ k ∈ prefixInterval j, (w k) ^ (-(1 / (p - 1)))) ^ (-((p - 1) / p)) := by
  let A : ℝ := prefixApNorm p w
  let θ : ℝ := prefixMaximalDecay p A
  let ρ : ℝ := θ ^ ((p - 1) / p)
  let σ : ℕ+ → ℝ := fun k ↦ (w k) ^ (-(1 / (p - 1)))
  let W : ℕ+ → ℝ := fun m ↦ ∑ k ∈ prefixInterval m, w k
  let S : ℕ+ → ℝ := fun m ↦ ∑ k ∈ prefixInterval m, σ k
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hα_pos : 0 < (p - 1) / p := div_pos hp1_pos hp0
  have hθ_pos : 0 < θ := prefixMaximalDecay_pos hp A
  have hθ_lt : θ < 1 := prefixMaximalDecay_lt_one p A
  have hρ_nn : 0 ≤ ρ := Real.rpow_nonneg hθ_pos.le _
  have hρ_lt : ρ < 1 := Real.rpow_lt_one hθ_pos.le hθ_lt hα_pos
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hw.one_le_norm
  let T : ℕ := Nat.log 2 (N : ℕ) + 1
  let s : Finset ℕ+ := (prefixInterval N).filter (fun n ↦ j ≤ n)
  let shellOf : ℕ+ → ℕ := fun n ↦ Nat.log 2 ((n : ℕ) / (j : ℕ))
  have hmaps : (s : Set ℕ+).MapsTo shellOf (Finset.range T) := by
    intro n hn
    simp only [s, Finset.mem_coe, Finset.mem_filter, mem_prefixInterval] at hn
    have hdiv_le : (n : ℕ) / (j : ℕ) ≤ (N : ℕ) := (Nat.div_le_self _ _).trans hn.1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hdiv_le))
  change ∑ n ∈ s, _ ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hshell_bd : ∀ t ∈ Finset.range T,
      ∑ n ∈ s.filter (fun n ↦ shellOf n = t),
        ω n * ((n : ℝ) ^ p)⁻¹ * (S n) ^ ((p - 1) ^ 2 / p) ≤
        (2 : ℝ) ^ p * A * (S j) ^ (-((p - 1) / p)) * ρ ^ t := by
    intro t _
    let st : Finset ℕ+ := s.filter (fun n ↦ shellOf n = t)
    by_cases hne : st.Nonempty
    · let bt : ℕ+ := st.max' hne
      have hbt_mem : bt ∈ st := Finset.max'_mem st hne
      have hbt_s : bt ∈ s := (Finset.mem_filter.mp hbt_mem).1
      have hbt_shell : shellOf bt = t := (Finset.mem_filter.mp hbt_mem).2
      have hbt_j : j ≤ bt := (Finset.mem_filter.mp hbt_s).2
      have hbt_div_ne : (bt : ℕ) / (j : ℕ) ≠ 0 := (Nat.div_pos hbt_j j.pos).ne'
      have hpow_le_bt_div : 2 ^ t ≤ (bt : ℕ) / (j : ℕ) := by
        rw [← hbt_shell]; exact Nat.pow_log_le_self 2 hbt_div_ne
      have hbt_div_lt : (bt : ℕ) / (j : ℕ) < 2 ^ (t + 1) := by
        rw [← hbt_shell]; exact Nat.lt_pow_succ_log_self one_lt_two _
      let rt : ℕ+ := powTwoPNat t * j
      have hrt_coe : (rt : ℕ) = 2 ^ t * (j : ℕ) := rfl
      have hrt_le_bt : rt ≤ bt :=
        (Nat.le_div_iff_mul_le j.pos).mp hpow_le_bt_div
      have hbt_lt_two_rt : (bt : ℕ) < 2 * (rt : ℕ) := by
        rw [hrt_coe]
        have h1 : (bt : ℕ) < 2 ^ (t + 1) * (j : ℕ) :=
          (Nat.div_lt_iff_lt_mul j.pos).mp hbt_div_lt
        have h2 : 2 ^ (t + 1) * (j : ℕ) = 2 * (2 ^ t * (j : ℕ)) := by rw [pow_succ']; ring
        omega
      have hterm_le : ∀ n ∈ st,
          ω n * ((n : ℝ) ^ p)⁻¹ * (S n) ^ ((p - 1) ^ 2 / p) ≤
            ω n * ((rt : ℝ) ^ p)⁻¹ * (S bt) ^ ((p - 1) ^ 2 / p) := fun n hn ↦ by
        have hn_s : n ∈ s := (Finset.mem_filter.mp hn).1
        have hn_shell : shellOf n = t := (Finset.mem_filter.mp hn).2
        have hn_j : j ≤ n := (Finset.mem_filter.mp hn_s).2
        have hn_bt : n ≤ bt := Finset.le_max' st n hn
        have hrt_le_n : rt ≤ n := by
          change 2 ^ t * (j : ℕ) ≤ (n : ℕ)
          have hdiv_ne : (n : ℕ) / (j : ℕ) ≠ 0 := (Nat.div_pos hn_j j.pos).ne'
          exact (Nat.le_div_iff_mul_le j.pos).mp (hn_shell ▸ Nat.pow_log_le_self 2 hdiv_ne)
        have hr_inv_le : ((n : ℝ) ^ p)⁻¹ ≤ ((rt : ℝ) ^ p)⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr rt.pos) p)
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrt_le_n) hp0.le)
        have hSn_le : S n ≤ S bt := Finset.sum_le_sum_of_subset_of_nonneg
          (prefixInterval_mono hn_bt) fun _ _ _ ↦ (hw.1.rpow _).nonneg _
        have hS_pow_le : (S n) ^ ((p - 1) ^ 2 / p) ≤ (S bt) ^ ((p - 1) ^ 2 / p) :=
          Real.rpow_le_rpow ((hw.1.rpow _).sum_prefixInterval_nonneg n) hSn_le
            (div_nonneg (sq_nonneg _) hp0.le)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hr_inv_le (hω_nn n)) hS_pow_le
          (Real.rpow_nonneg ((hw.1.rpow _).sum_prefixInterval_nonneg n) _)
          (mul_nonneg (hω_nn n) (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
      have hsum_ω_le : ∑ n ∈ st, ω n ≤ W bt := by
        have hsub : st ⊆ (prefixInterval N).filter (fun n ↦ n ≤ bt) := fun n hn ↦
          Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1, Finset.le_max' st n hn⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ hω_nn n).trans (hω_bd bt)
      have hWbt_Ap : W bt ≤ A * (bt : ℝ) ^ p * (S bt) ^ (-(p - 1)) := by
        have hAp := hw.pairing_le_norm hp bt
        change (W bt / (bt : ℝ)) * ((S bt / (bt : ℝ)) ^ (p - 1)) ≤ A at hAp
        have hbt_pos : 0 < (bt : ℝ) := Nat.cast_pos.mpr bt.pos
        have hSbt_pos : 0 < S bt := (hw.1.rpow _).sum_prefixInterval_pos bt
        have hbtp_pos : 0 < (bt : ℝ) ^ p := Real.rpow_pos_of_pos hbt_pos p
        have hbt_split : (bt : ℝ) * (bt : ℝ) ^ (p - 1) = (bt : ℝ) ^ p := by
          have h1 := Real.rpow_one_add' hbt_pos.le (by linarith : 1 + (p - 1) ≠ 0)
          simpa [show 1 + (p - 1) = p by ring] using h1.symm
        rw [Real.div_rpow hSbt_pos.le hbt_pos.le] at hAp
        have hmul : W bt * (S bt) ^ (p - 1) / (bt : ℝ) ^ p ≤ A := by
          refine le_of_eq_of_le ?_ hAp; rw [← hbt_split]; ring
        rw [Real.rpow_neg hSbt_pos.le]
        exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hSbt_pos _)).mpr
          ((div_le_iff₀ hbtp_pos).mp hmul)
      have hbt_pow_le : (bt : ℝ) ^ p ≤ (2 : ℝ) ^ p * (rt : ℝ) ^ p := by
        rw [← Real.mul_rpow two_pos.le (Nat.cast_nonneg _)]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hbt_lt_two_rt.le) hp0.le
      have hSbt_pos : 0 < S bt := (hw.1.rpow _).sum_prefixInterval_pos bt
      have hSrt_pos : 0 < S rt := (hw.1.rpow _).sum_prefixInterval_pos rt
      have hS_exp : (S bt) ^ ((p - 1) ^ 2 / p) * (S bt) ^ (-(p - 1)) =
          (S bt) ^ (-((p - 1) / p)) := by
        rw [← Real.rpow_add hSbt_pos]; congr 1; field_simp [hp0.ne']; ring
      have hSbt_le_Srt : (S bt) ^ (-((p - 1) / p)) ≤ (S rt) ^ (-((p - 1) / p)) := by
        have hS_le : S rt ≤ S bt := Finset.sum_le_sum_of_subset_of_nonneg
          (prefixInterval_mono hrt_le_bt) fun _ _ _ ↦ (hw.1.rpow _).nonneg _
        exact Real.rpow_le_rpow_of_nonpos hSrt_pos hS_le (neg_nonpos.mpr hα_pos.le)
      have hiter : (S rt) ^ (-((p - 1) / p)) ≤ ρ ^ t * (S j) ^ (-((p - 1) / p)) :=
        prefixSum_dual_dyadic_iter hp hw j t
      have hrt_pos : 0 < (rt : ℝ) ^ p := Real.rpow_pos_of_pos (Nat.cast_pos.mpr rt.pos) p
      have hrt_inv_nn : 0 ≤ ((rt : ℝ) ^ p)⁻¹ * (S bt) ^ ((p - 1) ^ 2 / p) :=
        mul_nonneg (inv_nonneg.mpr hrt_pos.le) (Real.rpow_nonneg hSbt_pos.le _)
      have h2A_nn : 0 ≤ (2 : ℝ) ^ p * A := mul_nonneg (Real.rpow_nonneg two_pos.le p) hA_pos.le
      calc
        ∑ n ∈ st, ω n * ((n : ℝ) ^ p)⁻¹ * (S n) ^ ((p - 1) ^ 2 / p) ≤
            ∑ n ∈ st, ω n * ((rt : ℝ) ^ p)⁻¹ * (S bt) ^ ((p - 1) ^ 2 / p) :=
          Finset.sum_le_sum hterm_le
        _ = (∑ n ∈ st, ω n) * (((rt : ℝ) ^ p)⁻¹ * (S bt) ^ ((p - 1) ^ 2 / p)) := by
          simp_rw [mul_assoc]; rw [← Finset.sum_mul]
        _ ≤ W bt * (((rt : ℝ) ^ p)⁻¹ * (S bt) ^ ((p - 1) ^ 2 / p)) :=
          mul_le_mul_of_nonneg_right hsum_ω_le hrt_inv_nn
        _ ≤ (A * ((2 : ℝ) ^ p * (rt : ℝ) ^ p) * (S bt) ^ (-(p - 1))) *
              (((rt : ℝ) ^ p)⁻¹ * (S bt) ^ ((p - 1) ^ 2 / p)) :=
          mul_le_mul_of_nonneg_right (hWbt_Ap.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hbt_pow_le hA_pos.le) (Real.rpow_nonneg hSbt_pos.le _)))
            hrt_inv_nn
        _ = (2 : ℝ) ^ p * A * ((S bt) ^ ((p - 1) ^ 2 / p) * (S bt) ^ (-(p - 1))) := by
          have hcancel : (rt : ℝ) ^ p * ((rt : ℝ) ^ p)⁻¹ = 1 := mul_inv_cancel₀ hrt_pos.ne'
          calc
            A * ((2 : ℝ) ^ p * (rt : ℝ) ^ p) * (S bt) ^ (-(p - 1)) *
                (((rt : ℝ) ^ p)⁻¹ * (S bt) ^ ((p - 1) ^ 2 / p)) =
                (2 : ℝ) ^ p * A * ((rt : ℝ) ^ p * ((rt : ℝ) ^ p)⁻¹) *
                  ((S bt) ^ ((p - 1) ^ 2 / p) * (S bt) ^ (-(p - 1))) := by ring
            _ = (2 : ℝ) ^ p * A * ((S bt) ^ ((p - 1) ^ 2 / p) * (S bt) ^ (-(p - 1))) := by
              rw [hcancel, mul_one]
        _ = (2 : ℝ) ^ p * A * (S bt) ^ (-((p - 1) / p)) := by rw [hS_exp]
        _ ≤ (2 : ℝ) ^ p * A * (S rt) ^ (-((p - 1) / p)) :=
          mul_le_mul_of_nonneg_left hSbt_le_Srt h2A_nn
        _ ≤ (2 : ℝ) ^ p * A * (ρ ^ t * (S j) ^ (-((p - 1) / p))) :=
          mul_le_mul_of_nonneg_left hiter h2A_nn
        _ = (2 : ℝ) ^ p * A * (S j) ^ (-((p - 1) / p)) * ρ ^ t := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      change ∑ n ∈ st, _ ≤ _
      rw [hne, Finset.sum_empty]
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg two_pos.le p) hA_pos.le)
        (Real.rpow_nonneg ((hw.1.rpow _).sum_prefixInterval_nonneg j) _)) (pow_nonneg hρ_nn t)
  refine (Finset.sum_le_sum hshell_bd).trans ?_
  rw [← Finset.mul_sum]
  have hgeom_le : ∑ t ∈ Finset.range T, ρ ^ t ≤ (1 - ρ)⁻¹ := by
    rw [geom_sum_eq hρ_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact (div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hρ_nn T))
      (sub_pos.mpr hρ_lt).le).trans_eq (one_div (1 - ρ))
  have hpref_nn : 0 ≤ (2 : ℝ) ^ p * A * (S j) ^ (-((p - 1) / p)) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg two_pos.le p) hA_pos.le)
      (Real.rpow_nonneg ((hw.1.rpow _).sum_prefixInterval_nonneg j) _)
  exact (mul_le_mul_of_nonneg_left hgeom_le hpref_nn).trans_eq
    (by dsimp [A, ρ, S, θ, σ]; rw [div_eq_mul_inv]; ring)

private theorem sum_prefixInterval_prefixMaximal_trunc_le {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) {M N : ℕ+} (hMN : M ≤ N) (f : ℕ+ → ℝ) :
    ∑ k ∈ prefixInterval N, w k * (prefixMaximal (truncSeq M f) k) ^ p ≤
      (prefixMaximalBound p (prefixApNorm p w)) ^ p *
        ∑ j ∈ prefixInterval N, w j * (truncSeq M f j) ^ p := by
  let g : ℕ+ → ℝ := truncSeq M f
  let A : ℝ := prefixApNorm p w
  let σ : ℕ+ → ℝ := fun k ↦ (w k) ^ (-(1 / (p - 1)))
  let S : ℕ+ → ℝ := fun m ↦ ∑ k ∈ prefixInterval m, σ k
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hm_exists : ∀ k ∈ prefixInterval N,
      ∃ m ∈ Finset.Icc k N,
        prefixMaximal g k = (∑ j ∈ prefixInterval m, g j) / (m : ℝ) :=
    fun k hk ↦ exists_prefixMaximal_attainer_trunc hMN f (mem_prefixInterval.mp hk)
  classical
  let m : ℕ+ → ℕ+ := fun k ↦
    if hk : k ∈ prefixInterval N then Classical.choose (hm_exists k hk) else k
  have hm_mem : ∀ k ∈ prefixInterval N, m k ∈ Finset.Icc k N := fun k hk ↦ by
    dsimp [m]; split_ifs
    exact (Classical.choose_spec (hm_exists k hk)).1
  have hm_eq : ∀ k ∈ prefixInterval N,
      prefixMaximal g k = (∑ j ∈ prefixInterval (m k), g j) / (m k : ℝ) := fun k hk ↦ by
    dsimp [m]; split_ifs
    exact (Classical.choose_spec (hm_exists k hk)).2
  have hm_maps : ((prefixInterval N : Finset ℕ+) : Set ℕ+).MapsTo m (prefixInterval N) :=
    fun k hk ↦ mem_prefixInterval.mpr (Finset.mem_Icc.mp (hm_mem k hk)).2
  let ω : ℕ+ → ℝ := fun n ↦ ∑ k ∈ (prefixInterval N).filter (fun k ↦ m k = n), w k
  have hω_nn : ∀ n : ℕ+, 0 ≤ ω n := fun n ↦ Finset.sum_nonneg fun k _ ↦ hw.1.nonneg k
  have hω_bd : ∀ b : ℕ+,
      ∑ n ∈ (prefixInterval N).filter (fun n ↦ n ≤ b), ω n ≤ ∑ k ∈ prefixInterval b, w k := by
    intro b
    let sfilt : Finset ℕ+ := (prefixInterval N).filter (fun k ↦ m k ≤ b)
    let tfilt : Finset ℕ+ := (prefixInterval N).filter (fun n ↦ n ≤ b)
    have hs_maps : (sfilt : Set ℕ+).MapsTo m tfilt := fun k hk ↦
      Finset.mem_filter.mpr ⟨hm_maps (Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2⟩
    have hfib : ∑ n ∈ tfilt, ω n = ∑ k ∈ sfilt, w k := by
      rw [← Finset.sum_fiberwise_of_maps_to hs_maps]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      dsimp [ω]; congr 1; ext k
      simp only [sfilt, tfilt, Finset.mem_filter] at hn ⊢
      exact ⟨fun ⟨hN, hmk⟩ ↦ ⟨⟨hN, hmk.symm ▸ hn.2⟩, hmk⟩, fun ⟨⟨hN, _⟩, hmk⟩ ↦ ⟨hN, hmk⟩⟩
    rw [hfib]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k _ _ ↦ hw.1.nonneg k
    have hkN : k ∈ prefixInterval N := (Finset.mem_filter.mp hk).1
    exact mem_prefixInterval.mpr ((Finset.mem_Icc.mp (hm_mem k hkN)).1.trans
      (Finset.mem_filter.mp hk).2)
  have hgroup : ∑ k ∈ prefixInterval N, w k * (prefixMaximal g k) ^ p =
      ∑ n ∈ prefixInterval N, ω n * ((∑ j ∈ prefixInterval n, g j) / (n : ℝ)) ^ p := by
    have hcongr : ∑ k ∈ prefixInterval N, w k * (prefixMaximal g k) ^ p =
        ∑ k ∈ prefixInterval N, w k * ((∑ j ∈ prefixInterval (m k), g j) / (m k : ℝ)) ^ p :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hm_eq k hk]
    rw [hcongr, ← Finset.sum_fiberwise_of_maps_to hm_maps]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2], ← Finset.sum_mul]
  have hHalmos : ∀ n ∈ prefixInterval N,
      ω n * ((∑ j ∈ prefixInterval n, g j) / (n : ℝ)) ^ p ≤
        (p / (p - 1)) ^ (p - 1) *
          (ω n * ((n : ℝ) ^ p)⁻¹ * (S n) ^ ((p - 1) ^ 2 / p) *
            ∑ j ∈ prefixInterval n, w j * (g j) ^ p * (S j) ^ ((p - 1) / p)) := fun n _ ↦ by
    have hsum_nn : 0 ≤ ∑ j ∈ prefixInterval n, g j :=
      Finset.sum_nonneg fun j _ ↦ truncSeq_nonneg M f j
    rw [Real.div_rpow hsum_nn (Nat.cast_nonneg _), div_eq_mul_inv]
    have heq1 : ω n * ((∑ j ∈ prefixInterval n, g j) ^ p * ((n : ℝ) ^ p)⁻¹) =
        (ω n * ((n : ℝ) ^ p)⁻¹) * (∑ j ∈ prefixInterval n, g j) ^ p := by ring
    rw [heq1]
    have hHS := sum_rpow_le_halmos_schur hp hw.1 (truncSeq_nonneg M f) n
    have hmul := mul_le_mul_of_nonneg_left hHS
      (mul_nonneg (hω_nn n) (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg (n : ℕ)) p)))
    exact hmul.trans_eq (by dsimp [g, S, σ]; ring)
  have hswap : ∑ n ∈ prefixInterval N,
      (ω n * ((n : ℝ) ^ p)⁻¹ * (S n) ^ ((p - 1) ^ 2 / p) *
        ∑ j ∈ prefixInterval n, w j * (g j) ^ p * (S j) ^ ((p - 1) / p)) =
      ∑ j ∈ prefixInterval N, (w j * (g j) ^ p * (S j) ^ ((p - 1) / p)) *
        ∑ n ∈ (prefixInterval N).filter (fun n ↦ j ≤ n),
          ω n * ((n : ℝ) ^ p)⁻¹ * (S n) ^ ((p - 1) ^ 2 / p) := by
    let a : ℕ+ → ℝ := fun n ↦ ω n * ((n : ℝ) ^ p)⁻¹ * (S n) ^ ((p - 1) ^ 2 / p)
    let b : ℕ+ → ℝ := fun j ↦ w j * (g j) ^ p * (S j) ^ ((p - 1) / p)
    have hinner : ∀ n ∈ prefixInterval N,
        a n * ∑ j ∈ prefixInterval n, b j =
          ∑ j ∈ prefixInterval N, if j ≤ n then a n * b j else 0 := fun n hn ↦ by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ ↦ j)
        (fun j hj ↦ Finset.mem_filter.mpr
          ⟨prefixInterval_mono (mem_prefixInterval.mp hn) hj, mem_prefixInterval.mp hj⟩)
        (fun _ _ _ _ h ↦ h)
        (fun j hj ↦ ⟨j, mem_prefixInterval.mpr (Finset.mem_filter.mp hj).2, rfl⟩)
        (fun _ _ ↦ rfl)
    calc
      ∑ n ∈ prefixInterval N, a n * ∑ j ∈ prefixInterval n, b j =
          ∑ n ∈ prefixInterval N, ∑ j ∈ prefixInterval N, if j ≤ n then a n * b j else 0 :=
        Finset.sum_congr rfl hinner
      _ = ∑ j ∈ prefixInterval N, ∑ n ∈ prefixInterval N, if j ≤ n then a n * b j else 0 :=
        Finset.sum_comm
      _ = ∑ j ∈ prefixInterval N, b j * ∑ n ∈ (prefixInterval N).filter (fun n ↦ j ≤ n), a n :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [← Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
  have hshell : ∑ j ∈ prefixInterval N, (w j * (g j) ^ p * (S j) ^ ((p - 1) / p)) *
        ∑ n ∈ (prefixInterval N).filter (fun n ↦ j ≤ n),
          ω n * ((n : ℝ) ^ p)⁻¹ * (S n) ^ ((p - 1) ^ 2 / p) ≤
      ∑ j ∈ prefixInterval N, (w j * (g j) ^ p * (S j) ^ ((p - 1) / p)) *
        (((2 : ℝ) ^ p * A / (1 - (prefixMaximalDecay p A) ^ ((p - 1) / p))) *
          (S j) ^ (-((p - 1) / p))) := by
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (dyadic_shell_omega_bound hp hw N ω hω_nn hω_bd j) ?_
    exact mul_nonneg (mul_nonneg (hw.1.nonneg j) (Real.rpow_nonneg (truncSeq_nonneg M f j) _))
      (Real.rpow_nonneg ((hw.1.rpow _).sum_prefixInterval_nonneg j) _)
  have hcancel : ∑ j ∈ prefixInterval N, (w j * (g j) ^ p * (S j) ^ ((p - 1) / p)) *
        (((2 : ℝ) ^ p * A / (1 - (prefixMaximalDecay p A) ^ ((p - 1) / p))) *
          (S j) ^ (-((p - 1) / p))) =
      ((2 : ℝ) ^ p * A / (1 - (prefixMaximalDecay p A) ^ ((p - 1) / p))) *
        ∑ j ∈ prefixInterval N, w j * (g j) ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hSj_pos : 0 < S j := (hw.1.rpow _).sum_prefixInterval_pos j
    have hS1 : (S j) ^ ((p - 1) / p) * (S j) ^ (-((p - 1) / p)) = 1 := by
      rw [← Real.rpow_add hSj_pos, add_neg_cancel, Real.rpow_zero]
    calc
      w j * g j ^ p * S j ^ ((p - 1) / p) *
          ((2 : ℝ) ^ p * A / (1 - prefixMaximalDecay p A ^ ((p - 1) / p)) *
            S j ^ (-((p - 1) / p))) =
          (2 : ℝ) ^ p * A / (1 - prefixMaximalDecay p A ^ ((p - 1) / p)) * (w j * g j ^ p) *
            (S j ^ ((p - 1) / p) * S j ^ (-((p - 1) / p))) := by ring
      _ = (2 : ℝ) ^ p * A / (1 - prefixMaximalDecay p A ^ ((p - 1) / p)) * (w j * g j ^ p) := by
        rw [hS1, mul_one]
  have hbound_pow : (prefixMaximalBound p A) ^ p =
      (p / (p - 1)) ^ (p - 1) *
        ((2 : ℝ) ^ p * A / (1 - (prefixMaximalDecay p A) ^ ((p - 1) / p))) := by
    have hmaxA : max A 1 = A := max_eq_left hw.one_le_norm
    have hθ_pos : 0 < prefixMaximalDecay p A := prefixMaximalDecay_pos hp A
    have hρ_lt : (prefixMaximalDecay p A) ^ ((p - 1) / p) < 1 :=
      Real.rpow_lt_one hθ_pos.le (prefixMaximalDecay_lt_one p A) (div_pos hp1_pos hp0)
    have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hw.one_le_norm
    have hquot_nn : 0 ≤ (2 : ℝ) ^ p * A / (1 - (prefixMaximalDecay p A) ^ ((p - 1) / p)) :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg two_pos.le p) hA_pos.le) (sub_pos.mpr hρ_lt).le
    rw [prefixMaximalBound, hmaxA,
      Real.mul_rpow (Real.rpow_nonneg (div_nonneg hp0.le hp1_pos.le) _)
        (Real.rpow_nonneg hquot_nn _),
      ← Real.rpow_mul (div_nonneg hp0.le hp1_pos.le),
      ← Real.rpow_mul hquot_nn, div_mul_cancel₀ _ hp0.ne', one_div_mul_cancel hp0.ne',
      Real.rpow_one]
  calc
    ∑ k ∈ prefixInterval N, w k * (prefixMaximal g k) ^ p =
        ∑ n ∈ prefixInterval N, ω n * ((∑ j ∈ prefixInterval n, g j) / (n : ℝ)) ^ p := hgroup
    _ ≤ ∑ n ∈ prefixInterval N, (p / (p - 1)) ^ (p - 1) *
          (ω n * ((n : ℝ) ^ p)⁻¹ * (S n) ^ ((p - 1) ^ 2 / p) *
            ∑ j ∈ prefixInterval n, w j * (g j) ^ p * (S j) ^ ((p - 1) / p)) :=
      Finset.sum_le_sum hHalmos
    _ = (p / (p - 1)) ^ (p - 1) * ∑ j ∈ prefixInterval N,
          (w j * (g j) ^ p * (S j) ^ ((p - 1) / p)) *
            ∑ n ∈ (prefixInterval N).filter (fun n ↦ j ≤ n),
              ω n * ((n : ℝ) ^ p)⁻¹ * (S n) ^ ((p - 1) ^ 2 / p) := by
      rw [← Finset.mul_sum, hswap]
    _ ≤ (p / (p - 1)) ^ (p - 1) *
          (((2 : ℝ) ^ p * A / (1 - (prefixMaximalDecay p A) ^ ((p - 1) / p))) *
            ∑ j ∈ prefixInterval N, w j * (g j) ^ p) :=
      mul_le_mul_of_nonneg_left (hshell.trans_eq hcancel)
        (Real.rpow_nonneg (div_nonneg hp0.le hp1_pos.le) _)
    _ = (prefixMaximalBound p A) ^ p * ∑ j ∈ prefixInterval N, w j * (g j) ^ p := by
      rw [hbound_pow]; ring

private theorem prefixMaximalENorm_eq_iSup_trunc (f : ℕ+ → ℝ) (k : ℕ+) :
    prefixMaximalENorm f k = ⨆ M : ℕ+, prefixMaximalENorm (truncSeq M f) k := by
  refine le_antisymm ?_ (iSup_le fun M ↦ prefixMaximalENorm_mono (fun j ↦ by
    rw [abs_of_nonneg (truncSeq_nonneg M f j)]; exact truncSeq_le_abs M f j) k)
  rw [prefixMaximalENorm_def]
  refine iSup₂_le fun n hkn ↦ ?_
  have havg : (∑ j ∈ prefixInterval n, |f j|) / (n : ℝ) =
      (∑ j ∈ prefixInterval n, |truncSeq n f j|) / (n : ℝ) := by
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n := mem_prefixInterval.mp hj
    have hteq : truncSeq n f j = |f j| := by simp [truncSeq, hj_le]
    rw [hteq, abs_abs]
  rw [havg]
  exact (ofReal_avg_le_prefixMaximalENorm (truncSeq n f) hkn).trans
    (le_iSup (fun M : ℕ+ ↦ prefixMaximalENorm (truncSeq M f) k) n)

private theorem tendsto_finset_sum_ennreal {ι : Type*} (K : Finset ι)
    {g : ι → ℕ+ → ℝ≥0∞} {L : ι → ℝ≥0∞}
    (hg : ∀ k ∈ K, Filter.Tendsto (g k) Filter.atTop (nhds (L k))) :
    Filter.Tendsto (fun M ↦ ∑ k ∈ K, g k M) Filter.atTop (nhds (∑ k ∈ K, L k)) := by
  classical
  induction K using Finset.induction with
  | empty => simp
  | @insert a K ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a K)).add
      (ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))

private theorem weightedLpENorm_prefixMaximal_le_bound {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) {f : ℕ+ → ℝ} (hf : MemWeightedLp p w f) :
    weightedLpENorm p w (prefixMaximal f) ≤
      ENNReal.ofReal (prefixMaximalBound p (prefixApNorm p w)) * weightedLpENorm p w f := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1p : 0 < 1 / p := one_div_pos.mpr hp0
  let C : ℝ := prefixMaximalBound p (prefixApNorm p w)
  have hC_pos : 0 < C := prefixMaximalBound_pos hp _
  have hpow_le : weightedPowerSum p w (prefixMaximal f) ≤
      ENNReal.ofReal (C ^ p) * weightedPowerSum p w f := by
    rw [weightedPowerSum_def, tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    let Φ : ℕ+ → ℕ+ → ℝ≥0∞ := fun k M ↦
      ENNReal.ofReal (w k * |prefixMaximal (truncSeq M f) k| ^ p)
    have hΦ_mono : ∀ k : ℕ+, Monotone (Φ k) := fun k M₁ M₂ hM ↦ by
      dsimp [Φ]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le) (hw.1.nonneg k))
      rw [abs_of_nonneg (prefixMaximal_nonneg _ k), abs_of_nonneg (prefixMaximal_nonneg _ k)]
      refine prefixMaximal_mono (fun j ↦ ?_) (prefixMaximalENorm_truncSeq_lt_top M₂ f k)
      rw [abs_of_nonneg (truncSeq_nonneg M₁ f j), abs_of_nonneg (truncSeq_nonneg M₂ f j)]
      exact truncSeq_mono hM f j
    have hΦ_lim : ∀ k : ℕ+, Filter.Tendsto (Φ k) Filter.atTop
        (nhds (ENNReal.ofReal (w k * |prefixMaximal f k| ^ p))) := fun k ↦ by
      have ht := tendsto_atTop_iSup (hΦ_mono k)
      have hsup : (⨆ M : ℕ+, Φ k M) = ENNReal.ofReal (w k * |prefixMaximal f k| ^ p) := by
        have hterm : ∀ M : ℕ+,
            Φ k M = ENNReal.ofReal (w k) * (prefixMaximalENorm (truncSeq M f) k) ^ p :=
          fun M ↦ by
          dsimp [Φ]
          rw [abs_of_nonneg (prefixMaximal_nonneg _ k), ENNReal.ofReal_mul (hw.1.nonneg k),
            ← ENNReal.ofReal_rpow_of_nonneg (prefixMaximal_nonneg _ k) hp0.le,
            ofReal_prefixMaximal (prefixMaximalENorm_truncSeq_lt_top M f k)]
        simp_rw [hterm]
        rw [← ENNReal.mul_iSup, ← ENNReal.iSup_rpow_of_pos hp0,
          ← prefixMaximalENorm_eq_iSup_trunc f k,
          ← ofReal_prefixMaximal (hw.prefixMaximalENorm_lt_top hf k),
          ENNReal.ofReal_rpow_of_nonneg (prefixMaximal_nonneg f k) hp0.le,
          ← ENNReal.ofReal_mul (hw.1.nonneg k), abs_of_nonneg (prefixMaximal_nonneg f k)]
      rwa [hsup] at ht
    have hsum_lim : Filter.Tendsto (fun M ↦ ∑ k ∈ s, Φ k M) Filter.atTop
        (nhds (∑ k ∈ s, ENNReal.ofReal (w k * |prefixMaximal f k| ^ p))) :=
      tendsto_finset_sum_ennreal s fun k _ ↦ hΦ_lim k
    refine le_of_tendsto' hsum_lim fun M ↦ ?_
    let N : ℕ+ := if hs : s.Nonempty then max M (s.sup' hs id) else M
    have hMN : M ≤ N := by
      dsimp [N]
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    have hsN : s ⊆ prefixInterval N := fun k hk ↦ by
      have hs : s.Nonempty := ⟨k, hk⟩
      have hle : k ≤ s.sup' hs id := Finset.le_sup' id hk
      have hNeq : N = max M (s.sup' hs id) := by dsimp [N]; split_ifs; rfl
      rw [mem_prefixInterval, hNeq]
      exact hle.trans (le_max_right _ _)
    have hM_bd := sum_prefixInterval_prefixMaximal_trunc_le hp hw hMN f
    have hle1 : ∑ k ∈ s, Φ k M ≤
        ∑ k ∈ prefixInterval N, ENNReal.ofReal (w k * (prefixMaximal (truncSeq M f) k) ^ p) := by
      refine (Finset.sum_le_sum_of_subset hsN).trans_eq ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [Φ]; rw [abs_of_nonneg (prefixMaximal_nonneg _ k)]
    have hle2 : ∑ k ∈ prefixInterval N,
          ENNReal.ofReal (w k * (prefixMaximal (truncSeq M f) k) ^ p) =
        ENNReal.ofReal (∑ k ∈ prefixInterval N, w k * (prefixMaximal (truncSeq M f) k) ^ p) :=
      (ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        mul_nonneg (hw.1.nonneg k) (Real.rpow_nonneg (prefixMaximal_nonneg _ k) _)).symm
    have hle3 :
        ENNReal.ofReal (∑ k ∈ prefixInterval N, w k * (prefixMaximal (truncSeq M f) k) ^ p) ≤
          ENNReal.ofReal (C ^ p) * ∑ j ∈ prefixInterval N, ENNReal.ofReal (w j * |f j| ^ p) := by
      refine (ENNReal.ofReal_le_ofReal hM_bd).trans ?_
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hC_pos.le p),
        ENNReal.ofReal_sum_of_nonneg fun j _ ↦
          mul_nonneg (hw.1.nonneg j) (Real.rpow_nonneg (truncSeq_nonneg M f j) _)]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) zero_le
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (truncSeq_nonneg M f j) (truncSeq_le_abs M f j) hp0.le)
        (hw.1.nonneg j))
    refine hle1.trans (hle2.trans_le (hle3.trans (mul_le_mul_of_nonneg_left ?_ zero_le)))
    rw [weightedPowerSum_def]
    exact sum_le_tsum (prefixInterval N)
  have hr := ENNReal.rpow_le_rpow hpow_le h1p.le
  rw [← weightedLpENorm_def, ENNReal.mul_rpow_of_nonneg _ _ h1p.le,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC_pos.le p) h1p.le,
    ← Real.rpow_mul hC_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one,
    ← weightedLpENorm_def] at hr
  exact hr

/-- Quantitative $\ell_p(w)$ operator norm bound for `prefixMaximal` when `IsPrefixAp p w`. -/
theorem prefixMaximalOpENorm_le_prefixMaximalBound {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) :
    prefixMaximalOpENorm p w ≤ ENNReal.ofReal (prefixMaximalBound p (prefixApNorm p w)) :=
  (prefixMaximalOpENorm_le_iff (zero_lt_one.trans hp) hw.1).mpr
    fun _ hf ↦ weightedLpENorm_prefixMaximal_le_bound hp hw hf

/-- Finiteness of `prefixMaximalOpENorm p w` when `IsPrefixAp p w` (`1 < p`). -/
theorem IsPrefixAp.prefixMaximalOpENorm_lt_top {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) : prefixMaximalOpENorm p w < ⊤ :=
  lt_of_le_of_lt (prefixMaximalOpENorm_le_prefixMaximalBound hp hw) ENNReal.ofReal_lt_top

/-- Quantitative real operator norm bound for `prefixMaximal` when `IsPrefixAp p w` (`1 < p`). -/
theorem IsPrefixAp.prefixMaximalOpNorm_le {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) :
    prefixMaximalOpNorm p w ≤ prefixMaximalBound p (prefixApNorm p w) := by
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (prefixMaximalOpENorm_le_prefixMaximalBound hp hw)
  rwa [ENNReal.toReal_ofReal (prefixMaximalBound_pos hp _).le,
    ← prefixMaximalOpNorm_def] at htr

/-- Every `IsPrefixAp p w` weight (`1 < p`) preserves `MemWeightedLp p w` under `prefixMaximal`. -/
theorem IsPrefixAp.memWeightedLp_prefixMaximal {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) {f : ℕ+ → ℝ} (hf : MemWeightedLp p w f) :
    MemWeightedLp p w (prefixMaximal f) :=
  hf.prefixMaximal (zero_lt_one.trans hp) hw.1 (hw.prefixMaximalOpENorm_lt_top hp)

/-- Real $\ell_p(w)$ maximal inequality for `IsPrefixAp p w` weights (`1 < p`). -/
theorem IsPrefixAp.weightedLpNorm_prefixMaximal_le {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) {f : ℕ+ → ℝ} (hf : MemWeightedLp p w f) :
    weightedLpNorm p w (prefixMaximal f) ≤ prefixMaximalOpNorm p w * weightedLpNorm p w f :=
  Papers.arxiv_2304_14250.weightedLpNorm_prefixMaximal_le (zero_lt_one.trans hp) hw.1
    (hw.prefixMaximalOpENorm_lt_top hp) hf

/-! ### Section 5: Full Muckenhoupt characterization of `prefixMaximal` boundedness -/

/-- Full $\mathcal{A}_p$ characterization ($1 < p$) of $\ell_p(w)$-boundedness of `prefixMaximal`.
-/
theorem prefixMaximal_bounded_iff_isPrefixAp {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) :
    (∃ C : ℝ, 0 < C ∧ ∀ f : ℕ+ → ℝ,
        weightedLpENorm p w (prefixMaximal f) ≤ ENNReal.ofReal C * weightedLpENorm p w f) ↔
      IsPrefixAp p w := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨?_, ?_⟩
  · rintro ⟨C, _, hC⟩
    have hop_le : prefixMaximalOpENorm p w ≤ ENNReal.ofReal C :=
      (prefixMaximalOpENorm_le_iff hp0 hw).mpr fun f _ ↦ hC f
    exact isPrefixAp_of_prefixMaximalOpENorm_lt_top hp hw
      (lt_of_le_of_lt hop_le ENNReal.ofReal_lt_top)
  · intro hw_ap
    refine ⟨prefixMaximalBound p (prefixApNorm p w), prefixMaximalBound_pos hp _, fun f ↦ ?_⟩
    exact (weightedLpENorm_prefixMaximal_le hp0 hw f).trans
      (mul_le_mul_of_nonneg_right (prefixMaximalOpENorm_le_prefixMaximalBound hp hw_ap) zero_le)

/-- Characterization of finiteness of `prefixMaximalOpENorm p w` for $1 < p$ via
`IsPrefixAp p w`. -/
theorem prefixMaximalOpENorm_lt_top_iff_isPrefixAp {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) :
    prefixMaximalOpENorm p w < ⊤ ↔ IsPrefixAp p w :=
  ⟨isPrefixAp_of_prefixMaximalOpENorm_lt_top hp hw,
    fun hw_ap ↦ hw_ap.prefixMaximalOpENorm_lt_top hp⟩

end Papers.arxiv_2304_14250
