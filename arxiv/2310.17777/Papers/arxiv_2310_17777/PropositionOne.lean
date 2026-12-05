module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onyekachi Emenike, Fred J. Hickernell,
   Peter Kritzer, "A unified treatment of tractability for approximation problems defined on
   Hilbert spaces", arXiv:2310.17777, https://arxiv.org/abs/2310.17777v1, DOI:
   https://doi.org/10.1016/j.jco.2024.101856. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.PSeries

/-!
# Equivalence of Exponential Tractability Singular-Value Summability Conditions

This module formalizes the equivalence between two pairs of singular-value summability
characterizations for exponential polynomial tractability and exponential strong polynomial
tractability on a sequence of positive, non-increasing singular values `Λ : ℕ+ → ℕ+ → ℝ`.

* `Papers.arxiv_2310_17777.ExpPolySumCond`: the generalized tractability summability condition
  `\eqref{eq:exp_pt}` for exponential polynomial tractability.
* `Papers.arxiv_2310_17777.KWExpPolySumCond`: the Kritzer–Woźniakowski summability condition
  `\eqref{eq:KW_exp_pt}` for exponential polynomial tractability.
* `Papers.arxiv_2310_17777.ExpStrongPolySumCond`: the generalized tractability summability
  condition `\eqref{eq:exp_spt}` for exponential strong polynomial tractability.
* `Papers.arxiv_2310_17777.KWExpStrongPolySumCond`: the Kritzer–Woźniakowski summability
  condition `\eqref{eq:KW_exp_spt}` for exponential strong polynomial tractability.

## Main declarations

* `Papers.arxiv_2310_17777.ExpPolySumCond`, `Papers.arxiv_2310_17777.expPolySumCond_def`:
  exponential polynomial tractability summability condition and its definitional equivalence.
* `Papers.arxiv_2310_17777.KWExpPolySumCond`, `Papers.arxiv_2310_17777.kwExpPolySumCond_def`:
  Kritzer–Woźniakowski exponential polynomial summability condition and its definitional
  equivalence.
* `Papers.arxiv_2310_17777.ExpStrongPolySumCond`,
  `Papers.arxiv_2310_17777.expStrongPolySumCond_def`: exponential strong polynomial tractability
  summability condition and its definitional equivalence.
* `Papers.arxiv_2310_17777.KWExpStrongPolySumCond`,
  `Papers.arxiv_2310_17777.kwExpStrongPolySumCond_def`: Kritzer–Woźniakowski exponential strong
  polynomial summability condition and its definitional equivalence.
* `Papers.arxiv_2310_17777.expPolySumCond_iff_kwExpPolySumCond`: equivalence of `ExpPolySumCond`
  and `KWExpPolySumCond` for positive antitone singular-value sequences.
* `Papers.arxiv_2310_17777.expStrongPolySumCond_iff_kwExpStrongPolySumCond`: equivalence of
  `ExpStrongPolySumCond` and `KWExpStrongPolySumCond` for positive antitone singular-value
  sequences.

## Source correspondence

* `Submission_231023_arxiv.tex` (`arXiv:2310.17777v1`):
  - Exponential polynomial tractability condition `\eqref{eq:exp_pt}` (lines 606–608):
    `Papers.arxiv_2310_17777.ExpPolySumCond`, `Papers.arxiv_2310_17777.expPolySumCond_def`.
  - Exponential strong polynomial tractability condition `\eqref{eq:exp_spt}` (lines 617–619):
    `Papers.arxiv_2310_17777.ExpStrongPolySumCond`,
    `Papers.arxiv_2310_17777.expStrongPolySumCond_def`.
  - Kritzer–Woźniakowski conditions `\eqref{eq:KW_exp_spt}` and `\eqref{eq:KW_exp_pt}` (lines
    627–633): `Papers.arxiv_2310_17777.KWExpStrongPolySumCond`,
    `Papers.arxiv_2310_17777.kwExpStrongPolySumCond_def`,
    `Papers.arxiv_2310_17777.KWExpPolySumCond`,
    `Papers.arxiv_2310_17777.kwExpPolySumCond_def`.
  - Equivalence proposition `\label{prop:equiv_conditions}` (lines 645–647) and Appendix 2 (lines
    1434–1509): `Papers.arxiv_2310_17777.expPolySumCond_iff_kwExpPolySumCond`,
    `Papers.arxiv_2310_17777.expStrongPolySumCond_iff_kwExpStrongPolySumCond`.

## Formalization Notes

* In `\eqref{eq:exp_pt}` and `\eqref{eq:exp_spt}`, the parameter `p` is quantified over `p ≥ 0`,
  whereas the converse argument in Appendix 2 begins with `p > 0`; strict positivity `p > 0`
  follows automatically from summability since `p = 0` makes every tail term equal to `1`.
* In Appendix 2, the converse step states the final sum over `i ≥ ⌈L_{(p,q)} d^q⌉` using the
  original threshold constant `L_{(p,q)}`, whereas the asymptotic lower bound on `\log(1 +
  \lambda_{i,d}^{-1})` uses `i` sufficiently large relative to both `L_{(p,q)} d^q` and `M d^q`
  (which holds upon raising the threshold constant to `C = \max(2 L_{(p,q)} + 2, 2 M 4^p)` in
  `\eqref{eq:KW_exp_pt}`).
-/

public section

namespace Papers.arxiv_2310_17777

/-! ### Summability Conditions -/

/-- The singular-value summability condition for exponential polynomial tractability: there exist
`p ≥ 0`, `q ≥ 0`, and `L > 0` such that the tail sums of
`(max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹` starting at `⌈L * d ^ q⌉` converge for every `d`
and are bounded uniformly in `d` after multiplying by `d ^ (-q)`. -/
def ExpPolySumCond (Λ : ℕ+ → ℕ+ → ℝ) : Prop :=
  ∃ p ≥ (0 : ℝ), ∃ q ≥ (0 : ℝ), ∃ L > (0 : ℝ),
    (∀ d : ℕ+, Summable fun i : ℕ+ ↦
      if Nat.ceil (L * (d : ℝ) ^ q) ≤ (i : ℕ) then
        (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹
      else 0) ∧
    BddAbove (Set.range fun d : ℕ+ ↦
      (d : ℝ) ^ (-q) * ∑' i : ℕ+,
        if Nat.ceil (L * (d : ℝ) ^ q) ≤ (i : ℕ) then
          (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹
        else 0)

/-- Definitional characterization of `ExpPolySumCond`. -/
theorem expPolySumCond_def (Λ : ℕ+ → ℕ+ → ℝ) :
    ExpPolySumCond Λ ↔
      ∃ p ≥ (0 : ℝ), ∃ q ≥ (0 : ℝ), ∃ L > (0 : ℝ),
        (∀ d : ℕ+, Summable fun i : ℕ+ ↦
          if Nat.ceil (L * (d : ℝ) ^ q) ≤ (i : ℕ) then
            (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹
          else 0) ∧
        BddAbove (Set.range fun d : ℕ+ ↦
          (d : ℝ) ^ (-q) * ∑' i : ℕ+,
            if Nat.ceil (L * (d : ℝ) ^ q) ≤ (i : ℕ) then
              (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹
            else 0) :=
  Iff.rfl

/-- The Kritzer–Woźniakowski singular-value summability condition for exponential polynomial
tractability: there exist `τ₁ ≥ 0`, `τ₃ ≥ 0`, `τ₂ > 0`, and `C > 0` such that the tail sums
of `(Λ d i) ^ ((i : ℝ) ^ (-τ₂))` starting at `⌈C * d ^ τ₃⌉` converge for every `d` and are
bounded uniformly in `d` after multiplying by `d ^ (-τ₁)`. -/
def KWExpPolySumCond (Λ : ℕ+ → ℕ+ → ℝ) : Prop :=
  ∃ τ₁ ≥ (0 : ℝ), ∃ τ₃ ≥ (0 : ℝ), ∃ τ₂ > (0 : ℝ), ∃ C > (0 : ℝ),
    (∀ d : ℕ+, Summable fun i : ℕ+ ↦
      if Nat.ceil (C * (d : ℝ) ^ τ₃) ≤ (i : ℕ) then
        (Λ d i) ^ ((i : ℝ) ^ (-τ₂))
      else 0) ∧
    BddAbove (Set.range fun d : ℕ+ ↦
      (d : ℝ) ^ (-τ₁) * ∑' i : ℕ+,
        if Nat.ceil (C * (d : ℝ) ^ τ₃) ≤ (i : ℕ) then
          (Λ d i) ^ ((i : ℝ) ^ (-τ₂))
        else 0)

/-- Definitional characterization of `KWExpPolySumCond`. -/
theorem kwExpPolySumCond_def (Λ : ℕ+ → ℕ+ → ℝ) :
    KWExpPolySumCond Λ ↔
      ∃ τ₁ ≥ (0 : ℝ), ∃ τ₃ ≥ (0 : ℝ), ∃ τ₂ > (0 : ℝ), ∃ C > (0 : ℝ),
        (∀ d : ℕ+, Summable fun i : ℕ+ ↦
          if Nat.ceil (C * (d : ℝ) ^ τ₃) ≤ (i : ℕ) then
            (Λ d i) ^ ((i : ℝ) ^ (-τ₂))
          else 0) ∧
        BddAbove (Set.range fun d : ℕ+ ↦
          (d : ℝ) ^ (-τ₁) * ∑' i : ℕ+,
            if Nat.ceil (C * (d : ℝ) ^ τ₃) ≤ (i : ℕ) then
              (Λ d i) ^ ((i : ℝ) ^ (-τ₂))
            else 0) :=
  Iff.rfl

/-- The singular-value summability condition for exponential strong polynomial tractability:
there exist `p ≥ 0` and `L : ℕ+` such that the tail sums of
`(max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹` starting at `L` converge for every `d` and are
bounded uniformly in `d`. -/
def ExpStrongPolySumCond (Λ : ℕ+ → ℕ+ → ℝ) : Prop :=
  ∃ p ≥ (0 : ℝ), ∃ L : ℕ+,
    (∀ d : ℕ+, Summable fun i : ℕ+ ↦
      if L ≤ i then (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ else 0) ∧
    BddAbove (Set.range fun d : ℕ+ ↦
      ∑' i : ℕ+, if L ≤ i then (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ else 0)

/-- Definitional characterization of `ExpStrongPolySumCond`. -/
theorem expStrongPolySumCond_def (Λ : ℕ+ → ℕ+ → ℝ) :
    ExpStrongPolySumCond Λ ↔
      ∃ p ≥ (0 : ℝ), ∃ L : ℕ+,
        (∀ d : ℕ+, Summable fun i : ℕ+ ↦
          if L ≤ i then (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ else 0) ∧
        BddAbove (Set.range fun d : ℕ+ ↦
          ∑' i : ℕ+, if L ≤ i then (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ else 0) :=
  Iff.rfl

/-- The Kritzer–Woźniakowski singular-value summability condition for exponential strong
polynomial tractability: there exist `τ > 0` and `C : ℕ+` such that the tail sums of
`(Λ d i) ^ ((i : ℝ) ^ (-τ))` starting at `C` converge for every `d` and are bounded uniformly
in `d`. -/
def KWExpStrongPolySumCond (Λ : ℕ+ → ℕ+ → ℝ) : Prop :=
  ∃ τ > (0 : ℝ), ∃ C : ℕ+,
    (∀ d : ℕ+, Summable fun i : ℕ+ ↦
      if C ≤ i then (Λ d i) ^ ((i : ℝ) ^ (-τ)) else 0) ∧
    BddAbove (Set.range fun d : ℕ+ ↦
      ∑' i : ℕ+, if C ≤ i then (Λ d i) ^ ((i : ℝ) ^ (-τ)) else 0)

/-- Definitional characterization of `KWExpStrongPolySumCond`. -/
theorem kwExpStrongPolySumCond_def (Λ : ℕ+ → ℕ+ → ℝ) :
    KWExpStrongPolySumCond Λ ↔
      ∃ τ > (0 : ℝ), ∃ C : ℕ+,
        (∀ d : ℕ+, Summable fun i : ℕ+ ↦
          if C ≤ i then (Λ d i) ^ ((i : ℝ) ^ (-τ)) else 0) ∧
        BddAbove (Set.range fun d : ℕ+ ↦
          ∑' i : ℕ+, if C ≤ i then (Λ d i) ^ ((i : ℝ) ^ (-τ)) else 0) :=
  Iff.rfl

/-! ### Auxiliary Analytic Bounds -/

private lemma summable_rpow_inv_pnat {r : ℝ} (hr : 1 < r) :
    Summable fun i : ℕ+ ↦ ((i : ℝ) ^ r)⁻¹ := by
  have hnat : Summable fun n : ℕ ↦ ((n : ℝ) ^ r)⁻¹ :=
    Real.summable_nat_rpow_inv.mpr hr
  exact hnat.comp_injective PNat.coe_injective

private lemma summable_exp_neg_mul_rpow {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Summable fun k : ℕ ↦ Real.exp (-c * (k : ℝ) ^ α) := by
  let m : ℕ := Nat.ceil (2 / α)
  have hm_ge : 2 ≤ α * (m : ℝ) := by
    have hle : 2 / α ≤ (m : ℝ) := Nat.le_ceil _
    exact ((div_le_iff₀ hα).mp hle).trans_eq (mul_comm _ _)
  have hdom : Summable fun k : ℕ ↦
      ((m.factorial : ℝ) / c ^ m) * (((k + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ := by
    have hnat : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    exact (hnat.comp_injective Nat.succ_injective).mul_left ((m.factorial : ℝ) / c ^ m)
  have hshift : Summable fun k : ℕ ↦ Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ α) := by
    refine Summable.of_nonneg_of_le (fun k ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hdom
    set n : ℝ := ((k + 1 : ℕ) : ℝ)
    have hn1 : 1 ≤ n := by
      dsimp [n]
      exact_mod_cast Nat.succ_pos k
    have hn_pos : 0 < n := by positivity
    have hx_pos : 0 < c * n ^ α := by positivity
    have hpow_exp : (c * n ^ α) ^ m / (m.factorial : ℝ) ≤ Real.exp (c * n ^ α) :=
      Real.pow_div_factorial_le_exp (c * n ^ α) hx_pos.le m
    have hrpow_ge : n ^ (2 : ℝ) ≤ n ^ (α * (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 hm_ge
    have hpow_eq : (c * n ^ α) ^ m = c ^ m * n ^ (α * (m : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (n ^ α) m, ← Real.rpow_mul hn_pos.le]
    have hlow : c ^ m * n ^ (2 : ℝ) / (m.factorial : ℝ) ≤ Real.exp (c * n ^ α) := by
      refine le_trans ?_ hpow_exp
      rw [hpow_eq]
      have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
      gcongr
    have hlow_pos : 0 < c ^ m * n ^ (2 : ℝ) / (m.factorial : ℝ) := by positivity
    have hinv : (Real.exp (c * n ^ α))⁻¹ ≤
        (c ^ m * n ^ (2 : ℝ) / (m.factorial : ℝ))⁻¹ :=
      (inv_le_inv₀ (Real.exp_pos _) hlow_pos).mpr hlow
    rw [← Real.exp_neg, ← neg_mul] at hinv
    refine hinv.trans_eq ?_
    field_simp
  exact (summable_nat_add_iff 1).mp hshift

private lemma summable_exp_neg_mul_rpow_pnat {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Summable fun i : ℕ+ ↦ Real.exp (-c * (i : ℝ) ^ α) :=
  (summable_exp_neg_mul_rpow hc hα).comp_injective PNat.coe_injective

private lemma expTerm_pos (x p : ℝ) :
    0 < (max 1 (Real.log (1 + x⁻¹)) ^ p)⁻¹ := by
  have hmax : 1 ≤ max 1 (Real.log (1 + x⁻¹)) := le_max_left _ _
  have hrpow : 0 < max 1 (Real.log (1 + x⁻¹)) ^ p :=
    Real.rpow_pos_of_pos (zero_lt_one.trans_le hmax) p
  exact inv_pos.mpr hrpow

private lemma expTerm_le_one (x : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    (max 1 (Real.log (1 + x⁻¹)) ^ p)⁻¹ ≤ 1 := by
  have hmax : 1 ≤ max 1 (Real.log (1 + x⁻¹)) := le_max_left _ _
  have hrpow : 1 ≤ max 1 (Real.log (1 + x⁻¹)) ^ p := Real.one_le_rpow hmax hp
  exact inv_le_one_of_one_le₀ hrpow

private lemma expTerm_antitone {Λ : ℕ+ → ℕ+ → ℝ} (hpos : ∀ d i, 0 < Λ d i)
    (hanti : ∀ d, Antitone (Λ d)) {p : ℝ} (hp : 0 ≤ p) (d : ℕ+) :
    Antitone fun i : ℕ+ ↦ (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ := by
  intro i j hij
  have hΛ : Λ d j ≤ Λ d i := hanti d hij
  have hinv : (Λ d i)⁻¹ ≤ (Λ d j)⁻¹ :=
    (inv_le_inv₀ (hpos d i) (hpos d j)).mpr hΛ
  have h1 : 0 < 1 + (Λ d i)⁻¹ := by
    have : 0 < (Λ d i)⁻¹ := inv_pos.mpr (hpos d i)
    linarith
  have hlog : Real.log (1 + (Λ d i)⁻¹) ≤ Real.log (1 + (Λ d j)⁻¹) :=
    Real.log_le_log h1 (by linarith)
  have hmax : max 1 (Real.log (1 + (Λ d i)⁻¹)) ≤ max 1 (Real.log (1 + (Λ d j)⁻¹)) :=
    max_le_max le_rfl hlog
  have hmax_pos : 0 < max 1 (Real.log (1 + (Λ d i)⁻¹)) :=
    zero_lt_one.trans_le (le_max_left _ _)
  have hrpow : max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p ≤
      max 1 (Real.log (1 + (Λ d j)⁻¹)) ^ p :=
    Real.rpow_le_rpow hmax_pos.le hmax hp
  have hrpow_pos : 0 < max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p :=
    Real.rpow_pos_of_pos hmax_pos p
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) p)
    hrpow_pos).mpr hrpow

private lemma pos_of_summable_expTerm_tail {Λ : ℕ+ → ℕ+ → ℝ} {p : ℝ} (hp : 0 ≤ p) {N : ℕ}
    (hs : Summable fun i : ℕ+ ↦
      if N ≤ (i : ℕ) then (max 1 (Real.log (1 + (Λ 1 i)⁻¹)) ^ p)⁻¹ else 0) :
    0 < p := by
  by_contra hnp
  have hp0 : p = 0 := le_antisymm (not_lt.mp hnp) hp
  subst hp0
  let φ : ℕ → ℕ+ := fun k ↦ ⟨N + k + 1, Nat.succ_pos _⟩
  have hφ : Function.Injective φ := by
    intro k₁ k₂ h
    have hval : (φ k₁ : ℕ) = (φ k₂ : ℕ) := congrArg PNat.val h
    change N + k₁ + 1 = N + k₂ + 1 at hval
    omega
  have hs1 : Summable fun _k : ℕ ↦ (1 : ℝ) := by
    have hcomp := hs.comp_injective hφ
    refine hcomp.congr fun k ↦ ?_
    have hk : N ≤ (φ k : ℕ) := by
      change N ≤ N + k + 1
      omega
    simp [hk]
  have htend : Filter.Tendsto (fun _k : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) :=
    hs1.tendsto_atTop_zero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)

private lemma expSum_le_of_kwSum {Λ : ℕ+ → ℕ+ → ℝ} (hpos : ∀ d i, 0 < Λ d i)
    {τ₂ U : ℝ} (hτ₂ : 0 < τ₂) {d : ℕ+} {N₀ N₁ : ℕ} (hN : N₀ ≤ N₁)
    (hs : Summable fun i : ℕ+ ↦
      if N₀ ≤ (i : ℕ) then (Λ d i) ^ ((i : ℝ) ^ (-τ₂)) else 0)
    (htsum : (∑' i : ℕ+,
      if N₀ ≤ (i : ℕ) then (Λ d i) ^ ((i : ℝ) ^ (-τ₂)) else 0) ≤ U) :
    Summable (fun i : ℕ+ ↦
      if N₁ ≤ (i : ℕ) then (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ (2 / τ₂))⁻¹ else 0) ∧
    (∑' i : ℕ+,
      if N₁ ≤ (i : ℕ) then (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ (2 / τ₂))⁻¹ else 0) ≤
      Real.exp 1 * U + ∑' i : ℕ+, ((i : ℝ) ^ (2 : ℝ))⁻¹ := by
  let f : ℕ+ → ℝ := fun i ↦ if N₀ ≤ (i : ℕ) then (Λ d i) ^ ((i : ℝ) ^ (-τ₂)) else 0
  let g : ℕ+ → ℝ := fun i ↦
    if N₁ ≤ (i : ℕ) then (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ (2 / τ₂))⁻¹ else 0
  have hf_nonneg : ∀ i, 0 ≤ f i := by
    intro i
    dsimp [f]
    split_ifs
    · exact (Real.rpow_pos_of_pos (hpos d i) _).le
    · exact le_rfl
  have hg_nonneg : ∀ i, 0 ≤ g i := by
    intro i
    dsimp [g]
    split_ifs
    · exact (expTerm_pos (Λ d i) (2 / τ₂)).le
    · exact le_rfl
  have hfin : Set.Finite {i : ℕ+ | Real.exp (-1) < f i} := by
    have hev : ∀ᶠ i in Filter.cofinite, f i < Real.exp (-1) :=
      hs.tendsto_cofinite_zero.eventually (eventually_lt_nhds (Real.exp_pos (-1)))
    have hnot : {i : ℕ+ | ¬f i < Real.exp (-1)}.Finite :=
      Filter.mem_cofinite.mp hev
    exact hnot.subset fun i hi ↦ not_lt.mpr (le_of_lt hi)
  let Bd : Finset ℕ+ := hfin.toFinset
  have hBd_card : (Bd.card : ℝ) ≤ Real.exp 1 * U := by
    have hsum_Bd : (Bd.card : ℝ) * Real.exp (-1) ≤ ∑ i ∈ Bd, f i := by
      have hconst : (Bd.card : ℝ) * Real.exp (-1) = ∑ _i ∈ Bd, Real.exp (-1) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hiS : Real.exp (-1) < f i := (hfin.mem_toFinset).mp hi
      exact hiS.le
    have hle_U : (Bd.card : ℝ) * Real.exp (-1) ≤ U :=
      hsum_Bd.trans ((hs.sum_le_tsum Bd fun i _ ↦ hf_nonneg i).trans htsum)
    have hexp : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    rw [hexp] at hle_U
    have hle_mul := mul_le_mul_of_nonneg_left hle_U (Real.exp_pos 1).le
    calc
      (Bd.card : ℝ) = Real.exp 1 * ((Bd.card : ℝ) * (Real.exp 1)⁻¹) := by
        field_simp
      _ ≤ Real.exp 1 * U := hle_mul
  have hp_nonneg : 0 ≤ 2 / τ₂ := by positivity
  have hg_le : ∀ i : ℕ+,
      g i ≤ (if i ∈ Bd then (1 : ℝ) else 0) + ((i : ℝ) ^ (2 : ℝ))⁻¹ := by
    intro i
    by_cases hi1 : N₁ ≤ (i : ℕ)
    · have hg_eq : g i = (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ (2 / τ₂))⁻¹ := by
        simp [g, hi1]
      rw [hg_eq]
      by_cases hiBd : i ∈ Bd
      · have hg1 : (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ (2 / τ₂))⁻¹ ≤ 1 :=
          expTerm_le_one (Λ d i) hp_nonneg
        have hir_pos : 0 ≤ ((i : ℝ) ^ (2 : ℝ))⁻¹ := by positivity
        simpa [hiBd] using add_le_add hg1 hir_pos
      · have hi0 : N₀ ≤ (i : ℕ) := hN.trans hi1
        have hnotS : f i ≤ Real.exp (-1) := by
          by_contra hlt
          exact hiBd ((hfin.mem_toFinset).mpr (not_le.mp hlt))
        have hf_eq : f i = (Λ d i) ^ ((i : ℝ) ^ (-τ₂)) := by simp [f, hi0]
        rw [hf_eq] at hnotS
        have hrpow_pos : 0 < (Λ d i) ^ ((i : ℝ) ^ (-τ₂)) :=
          Real.rpow_pos_of_pos (hpos d i) _
        have hlog1 : Real.log ((Λ d i) ^ ((i : ℝ) ^ (-τ₂))) ≤ Real.log (Real.exp (-1)) :=
          Real.log_le_log hrpow_pos hnotS
        rw [Real.log_rpow (hpos d i), Real.log_exp] at hlog1
        have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast i.pos
        have hit_pos : 0 < (i : ℝ) ^ τ₂ := Real.rpow_pos_of_pos hi_pos τ₂
        have hmul := mul_le_mul_of_nonneg_left hlog1 hit_pos.le
        have hcancel : (i : ℝ) ^ τ₂ * ((i : ℝ) ^ (-τ₂) * Real.log (Λ d i)) =
            Real.log (Λ d i) := by
          rw [← mul_assoc, ← Real.rpow_add hi_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        rw [hcancel, mul_neg_one] at hmul
        have hlog_inv : (i : ℝ) ^ τ₂ ≤ Real.log ((Λ d i)⁻¹) := by
          rw [Real.log_inv]
          linarith
        have hlog_one_add : Real.log ((Λ d i)⁻¹) ≤ Real.log (1 + (Λ d i)⁻¹) :=
          Real.log_le_log (inv_pos.mpr (hpos d i)) (by linarith)
        have hmax_ge : (i : ℝ) ^ τ₂ ≤ max 1 (Real.log (1 + (Λ d i)⁻¹)) :=
          (hlog_inv.trans hlog_one_add).trans (le_max_right _ _)
        have hrpow2 : ((i : ℝ) ^ τ₂) ^ (2 / τ₂) ≤
            max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ (2 / τ₂) :=
          Real.rpow_le_rpow hit_pos.le hmax_ge hp_nonneg
        have hpow_eq : ((i : ℝ) ^ τ₂) ^ (2 / τ₂) = (i : ℝ) ^ (2 : ℝ) := by
          rw [← Real.rpow_mul hi_pos.le, mul_div_cancel₀ _ hτ₂.ne']
        rw [hpow_eq] at hrpow2
        have hg_bound : (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ (2 / τ₂))⁻¹ ≤
            ((i : ℝ) ^ (2 : ℝ))⁻¹ :=
          (inv_le_inv₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _)
            (Real.rpow_pos_of_pos hi_pos _)).mpr hrpow2
        have hnonneg_ite : 0 ≤ if i ∈ Bd then (1 : ℝ) else 0 := by simp [hiBd]
        exact hg_bound.trans (le_add_of_nonneg_left hnonneg_ite)
    · have hg_eq : g i = 0 := by simp [g, hi1]
      rw [hg_eq]
      have hnonneg_ite : 0 ≤ if i ∈ Bd then (1 : ℝ) else 0 := by
        split_ifs <;> norm_num
      exact add_nonneg hnonneg_ite (by positivity)
  have hBd_sum : Summable fun i : ℕ+ ↦ if i ∈ Bd then (1 : ℝ) else 0 := by
    refine summable_of_ne_finset_zero (s := Bd) fun i hi ↦ ?_
    simp [hi]
  have hinv2_sum : Summable fun i : ℕ+ ↦ ((i : ℝ) ^ (2 : ℝ))⁻¹ :=
    summable_rpow_inv_pnat (by norm_num)
  have hdom : Summable fun i : ℕ+ ↦
      (if i ∈ Bd then (1 : ℝ) else 0) + ((i : ℝ) ^ (2 : ℝ))⁻¹ :=
    hBd_sum.add hinv2_sum
  have hg_sum : Summable g := Summable.of_nonneg_of_le hg_nonneg hg_le hdom
  refine ⟨hg_sum, ?_⟩
  have htsum_Bd : (∑' i : ℕ+, if i ∈ Bd then (1 : ℝ) else 0) = (Bd.card : ℝ) := by
    rw [tsum_eq_sum (s := Bd) (fun i hi ↦ by simp [hi])]
    simp [Finset.sum_ite_mem]
  calc
    (∑' i : ℕ+, g i) ≤ ∑' i : ℕ+,
        ((if i ∈ Bd then (1 : ℝ) else 0) + ((i : ℝ) ^ (2 : ℝ))⁻¹) :=
      hg_sum.tsum_le_tsum hg_le hdom
    _ = (∑' i : ℕ+, if i ∈ Bd then (1 : ℝ) else 0) + ∑' i : ℕ+, ((i : ℝ) ^ (2 : ℝ))⁻¹ :=
      hBd_sum.tsum_add hinv2_sum
    _ = (Bd.card : ℝ) + ∑' i : ℕ+, ((i : ℝ) ^ (2 : ℝ))⁻¹ := by rw [htsum_Bd]
    _ ≤ Real.exp 1 * U + ∑' i : ℕ+, ((i : ℝ) ^ (2 : ℝ))⁻¹ := by linarith

private lemma log_inv_ge_of_expSum_bound {Λ : ℕ+ → ℕ+ → ℝ} (hpos : ∀ d i, 0 < Λ d i)
    (hanti : ∀ d, Antitone (Λ d)) {p U L_real : ℝ} (hp : 0 < p) (hU : 0 < U)
    (hL : 0 ≤ L_real) {d : ℕ+} {N₀ : ℕ} (hN₀_pos : 0 < N₀)
    (hN₀_lt : (N₀ : ℝ) < L_real + 1)
    (htsum : (∑' i : ℕ+,
      if N₀ ≤ (i : ℕ) then (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ else 0) ≤ U)
    (hs : Summable fun i : ℕ+ ↦
      if N₀ ≤ (i : ℕ) then (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ else 0)
    {i : ℕ+} (hi_L : 2 * L_real + 2 ≤ (i : ℝ))
    (hi_U : 2 * U * (4 : ℝ) ^ p ≤ (i : ℝ)) :
    (1 / 2 : ℝ) * ((i : ℝ) / (2 * U)) ^ (1 / p) ≤ Real.log ((Λ d i)⁻¹) := by
  have hi_N₀_real : (N₀ : ℝ) ≤ (i : ℝ) := by linarith
  have hi_N₀ : N₀ ≤ (i : ℕ) := by exact_mod_cast hi_N₀_real
  let φ : ℕ → ℕ+ := fun k ↦ ⟨max 1 k, Nat.zero_lt_one.trans_le (le_max_left 1 k)⟩
  let s : Finset ℕ+ := (Finset.Icc N₀ (i : ℕ)).image φ
  have hs_le : ∀ j ∈ s, (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ ≤
      if N₀ ≤ (j : ℕ) then (max 1 (Real.log (1 + (Λ d j)⁻¹)) ^ p)⁻¹ else 0 := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
    have hk_mem := Finset.mem_Icc.mp hk
    have hkN : N₀ ≤ k := hk_mem.1
    have hk1 : 1 ≤ k := hN₀_pos.trans_le hkN
    have hval : (φ k : ℕ) = k := Nat.max_eq_right hk1
    have hN_le : N₀ ≤ (φ k : ℕ) := by
      rw [hval]
      exact hkN
    have hle_i : φ k ≤ i := by
      change (φ k : ℕ) ≤ (i : ℕ)
      rw [hval]
      exact hk_mem.2
    simp only [hN_le, ↓reduceIte]
    exact expTerm_antitone hpos hanti hp.le d hle_i
  have hs_card : s.card = (i : ℕ) - N₀ + 1 := by
    have hinj : Set.InjOn φ (Finset.Icc N₀ (i : ℕ) : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h1 : 1 ≤ k₁ := hN₀_pos.trans_le (Finset.mem_Icc.mp hk₁).1
      have h2 : 1 ≤ k₂ := hN₀_pos.trans_le (Finset.mem_Icc.mp hk₂).1
      have hval := congrArg PNat.val heq
      change max 1 k₁ = max 1 k₂ at hval
      rwa [Nat.max_eq_right h1, Nat.max_eq_right h2] at hval
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  have hsum_term : (s.card : ℝ) * (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ ≤ U := by
    have h1 : (s.card : ℝ) * (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ =
        ∑ _j ∈ s, (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ _j ∈ s, (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ ≤
        ∑ j ∈ s, if N₀ ≤ (j : ℕ) then
          (max 1 (Real.log (1 + (Λ d j)⁻¹)) ^ p)⁻¹ else 0 :=
      Finset.sum_le_sum hs_le
    have h3 : (∑ j ∈ s, if N₀ ≤ (j : ℕ) then
        (max 1 (Real.log (1 + (Λ d j)⁻¹)) ^ p)⁻¹ else 0) ≤
        ∑' j : ℕ+, if N₀ ≤ (j : ℕ) then
          (max 1 (Real.log (1 + (Λ d j)⁻¹)) ^ p)⁻¹ else 0 := by
      refine hs.sum_le_tsum s fun j _ ↦ ?_
      split_ifs
      · exact (expTerm_pos (Λ d j) p).le
      · exact le_rfl
    exact h1.le.trans (h2.trans (h3.trans htsum))
  have hcard_ge : (i : ℝ) / 2 ≤ (s.card : ℝ) := by
    rw [hs_card]
    have hcast : (((i : ℕ) - N₀ + 1 : ℕ) : ℝ) = (i : ℝ) - (N₀ : ℝ) + 1 := by
      have : N₀ ≤ (i : ℕ) := hi_N₀
      simp only [Nat.cast_add, Nat.cast_one]
      rw [Nat.cast_sub this]
    rw [hcast]
    linarith
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast i.pos
  have hhalf_le : ((i : ℝ) / 2) * (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ ≤ U :=
    (mul_le_mul_of_nonneg_right hcard_ge (expTerm_pos (Λ d i) p).le).trans hsum_term
  have hmax_ge : (i : ℝ) / (2 * U) ≤ max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p := by
    have hdiv : (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ ≤ 2 * U / (i : ℝ) := by
      have := div_le_div_of_nonneg_right hhalf_le (by positivity : (0 : ℝ) ≤ (i : ℝ) / 2)
      refine le_trans (le_of_eq ?_) (this.trans_eq ?_)
      · field_simp
      · field_simp
    have hrec := (inv_le_inv₀ (by positivity : 0 < 2 * U / (i : ℝ))
      (expTerm_pos (Λ d i) p)).mpr hdiv
    rw [inv_inv] at hrec
    refine le_trans (le_of_eq ?_) hrec
    field_simp
  have h4p_le : (4 : ℝ) ^ p ≤ (i : ℝ) / (2 * U) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hmax_pos : 0 < max 1 (Real.log (1 + (Λ d i)⁻¹)) :=
    zero_lt_one.trans_le (le_max_left _ _)
  have h4_le_max : 4 ≤ max 1 (Real.log (1 + (Λ d i)⁻¹)) := by
    have h1 := Real.rpow_le_rpow (by positivity) (h4p_le.trans hmax_ge) (by positivity : 0 ≤ 1 / p)
    rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hp.ne', Real.rpow_one,
      ← Real.rpow_mul hmax_pos.le, mul_one_div_cancel hp.ne', Real.rpow_one] at h1
    exact h1
  have h4_le_log : 4 ≤ Real.log (1 + (Λ d i)⁻¹) := by
    rcases le_total 1 (Real.log (1 + (Λ d i)⁻¹)) with hge | hle
    · rwa [max_eq_right hge] at h4_le_max
    · rw [max_eq_left hle] at h4_le_max
      linarith
  have hmax_eq : max 1 (Real.log (1 + (Λ d i)⁻¹)) = Real.log (1 + (Λ d i)⁻¹) :=
    max_eq_right (by linarith)
  have h1_add_pos : 0 < 1 + (Λ d i)⁻¹ := by
    have : 0 < (Λ d i)⁻¹ := inv_pos.mpr (hpos d i)
    linarith
  have h4_exp : Real.exp 4 ≤ 1 + (Λ d i)⁻¹ := by
    calc
      Real.exp 4 ≤ Real.exp (Real.log (1 + (Λ d i)⁻¹)) := Real.exp_le_exp.mpr h4_le_log
      _ = 1 + (Λ d i)⁻¹ := Real.exp_log h1_add_pos
  have hinv_ge_4 : 4 ≤ (Λ d i)⁻¹ := by
    have h5 : (5 : ℝ) ≤ Real.exp 4 := by
      have := Real.add_one_le_exp (4 : ℝ)
      linarith
    linarith
  have hsq : 1 + (Λ d i)⁻¹ ≤ ((Λ d i)⁻¹) ^ 2 := by nlinarith
  have hlog_sq : Real.log (1 + (Λ d i)⁻¹) ≤ 2 * Real.log ((Λ d i)⁻¹) := by
    have hlog_le : Real.log (1 + (Λ d i)⁻¹) ≤ Real.log (((Λ d i)⁻¹) ^ 2) :=
      Real.log_le_log h1_add_pos hsq
    have hpow : Real.log (((Λ d i)⁻¹) ^ 2) = 2 * Real.log ((Λ d i)⁻¹) := by
      rw [Real.log_pow]
      norm_num
    linarith
  have hrpow_log : ((i : ℝ) / (2 * U)) ^ (1 / p) ≤ Real.log (1 + (Λ d i)⁻¹) := by
    have h1 := Real.rpow_le_rpow (by positivity) hmax_ge (by positivity : 0 ≤ 1 / p)
    rw [hmax_eq, ← Real.rpow_mul (by linarith), mul_one_div_cancel hp.ne', Real.rpow_one] at h1
    exact h1
  linarith

private lemma kwTerm_le_exp_of_log_inv_ge {Λ : ℕ+ → ℕ+ → ℝ} (hpos : ∀ d i, 0 < Λ d i)
    {p c₀ D : ℝ} (hp : 0 < p) (hD : 0 < D) {d i : ℕ+}
    (hlog : c₀ * ((i : ℝ) / D) ^ (1 / p) ≤ Real.log ((Λ d i)⁻¹)) :
    (Λ d i) ^ ((i : ℝ) ^ (-(1 / (2 * p)))) ≤
      Real.exp (-c₀ * (i : ℝ) ^ (1 / (2 * p)) / D ^ (1 / p)) := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast i.pos
  have hit_pos : 0 < (i : ℝ) ^ (-(1 / (2 * p))) := Real.rpow_pos_of_pos hi_pos _
  have hmul : c₀ * ((i : ℝ) / D) ^ (1 / p) * (i : ℝ) ^ (-(1 / (2 * p))) ≤
      Real.log ((Λ d i)⁻¹) * (i : ℝ) ^ (-(1 / (2 * p))) :=
    mul_le_mul_of_nonneg_right hlog hit_pos.le
  have hdiv_rpow : ((i : ℝ) / D) ^ (1 / p) = (i : ℝ) ^ (1 / p) / D ^ (1 / p) :=
    Real.div_rpow hi_pos.le hD.le (1 / p)
  have hpow_comb : (i : ℝ) ^ (1 / p) * (i : ℝ) ^ (-(1 / (2 * p))) =
      (i : ℝ) ^ (1 / (2 * p)) := by
    rw [← Real.rpow_add hi_pos]
    congr 1
    field_simp [hp.ne']
    ring
  have hlhs : c₀ * ((i : ℝ) / D) ^ (1 / p) * (i : ℝ) ^ (-(1 / (2 * p))) =
      c₀ * (i : ℝ) ^ (1 / (2 * p)) / D ^ (1 / p) := by
    rw [hdiv_rpow]
    calc
      c₀ * ((i : ℝ) ^ (1 / p) / D ^ (1 / p)) * (i : ℝ) ^ (-(1 / (2 * p)))
          = c₀ * ((i : ℝ) ^ (1 / p) * (i : ℝ) ^ (-(1 / (2 * p)))) / D ^ (1 / p) := by ring
      _ = c₀ * (i : ℝ) ^ (1 / (2 * p)) / D ^ (1 / p) := by rw [hpow_comb]
  rw [hlhs] at hmul
  rw [Real.rpow_def_of_pos (hpos d i), Real.exp_le_exp]
  have hlog_eq : Real.log (Λ d i) = -Real.log ((Λ d i)⁻¹) := by
    rw [Real.log_inv, neg_neg]
  rw [hlog_eq]
  calc
    -Real.log ((Λ d i)⁻¹) * (i : ℝ) ^ (-(1 / (2 * p)))
        = -(Real.log ((Λ d i)⁻¹) * (i : ℝ) ^ (-(1 / (2 * p)))) := by ring
    _ ≤ -(c₀ * (i : ℝ) ^ (1 / (2 * p)) / D ^ (1 / p)) := neg_le_neg hmul
    _ = -c₀ * (i : ℝ) ^ (1 / (2 * p)) / D ^ (1 / p) := by ring

private lemma blocking_sum_bound {c α τ₁ : ℝ} (hc : 0 < c) (hα : 0 < α) (hτ₁ : 0 ≤ τ₁)
    (d : ℕ+) {g : ℕ+ → ℝ} (hg_nonneg : ∀ i, 0 ≤ g i)
    (hg_le : ∀ i, g i ≤ Real.exp (-c * (i : ℝ) ^ α / ((d : ℝ) ^ τ₁) ^ α)) :
    Summable g ∧
      (d : ℝ) ^ (-τ₁) * ∑' i : ℕ+, g i ≤
        2 * ∑' k : ℕ, Real.exp (-c * (k : ℝ) ^ α) := by
  let h : ℕ → ℝ := fun k ↦ Real.exp (-c * (k : ℝ) ^ α)
  have hh_sum : Summable h := summable_exp_neg_mul_rpow hc hα
  have hh_nonneg : ∀ k, 0 ≤ h k := fun k ↦ (Real.exp_pos _).le
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt d.pos
  have hdτ_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ τ₁ := Real.one_le_rpow hd1 hτ₁
  let B : ℕ := Nat.ceil ((d : ℝ) ^ τ₁)
  have hB_pos : 0 < B := Nat.ceil_pos.mpr (zero_lt_one.trans_le hdτ_ge1)
  have hB_ge : (d : ℝ) ^ τ₁ ≤ (B : ℝ) := Nat.le_ceil _
  have hB_lt : (B : ℝ) < (d : ℝ) ^ τ₁ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hB_le2 : (B : ℝ) ≤ 2 * (d : ℝ) ^ τ₁ := by linarith
  let e : ℕ+ → ℕ × Fin B := fun i ↦
    ((i : ℕ) / B, ⟨(i : ℕ) % B, Nat.mod_lt (i : ℕ) hB_pos⟩)
  have he_inj : Function.Injective e := by
    intro i j hij
    have h1 : (i : ℕ) / B = (j : ℕ) / B := congrArg Prod.fst hij
    have h2 : (i : ℕ) % B = (j : ℕ) % B := congrArg Fin.val (congrArg Prod.snd hij)
    have hval : (i : ℕ) = (j : ℕ) := by
      rw [← Nat.div_add_mod (i : ℕ) B, ← Nat.div_add_mod (j : ℕ) B, h1, h2]
    exact PNat.coe_injective hval
  have hg_block : ∀ i : ℕ+, g i ≤ h ((i : ℕ) / B) := by
    intro i
    refine (hg_le i).trans ?_
    rw [Real.exp_le_exp]
    have hk_le_div : ((i : ℕ) / B : ℕ) ≤ (i : ℝ) / (B : ℝ) := by
      have hB_real : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
      refine (le_div_iff₀ hB_real).mpr ?_
      have hnat : ((i : ℕ) / B) * B ≤ (i : ℕ) := Nat.div_mul_le_self (i : ℕ) B
      exact_mod_cast hnat
    have hk_rpow : (((i : ℕ) / B : ℕ) : ℝ) ^ α ≤ ((i : ℝ) / (B : ℝ)) ^ α :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hk_le_div hα.le
    have hdiv_eq : ((i : ℝ) / (B : ℝ)) ^ α = (i : ℝ) ^ α / (B : ℝ) ^ α :=
      Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) α
    have hB_rpow : ((d : ℝ) ^ τ₁) ^ α ≤ (B : ℝ) ^ α :=
      Real.rpow_le_rpow (by positivity) hB_ge hα.le
    have hdenom_pos : 0 < ((d : ℝ) ^ τ₁) ^ α := Real.rpow_pos_of_pos (by positivity) α
    have hfrac : (i : ℝ) ^ α / (B : ℝ) ^ α ≤ (i : ℝ) ^ α / ((d : ℝ) ^ τ₁) ^ α :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg _) α) hdenom_pos hB_rpow
    have hchain : (((i : ℕ) / B : ℕ) : ℝ) ^ α ≤ (i : ℝ) ^ α / ((d : ℝ) ^ τ₁) ^ α :=
      hk_rpow.trans (hdiv_eq ▸ hfrac)
    have hmul := mul_le_mul_of_nonneg_left hchain hc.le
    calc
      -c * (i : ℝ) ^ α / ((d : ℝ) ^ τ₁) ^ α
          = -(c * ((i : ℝ) ^ α / ((d : ℝ) ^ τ₁) ^ α)) := by ring
      _ ≤ -(c * (((i : ℕ) / B : ℕ) : ℝ) ^ α) := neg_le_neg hmul
      _ = -c * (((i : ℕ) / B : ℕ) : ℝ) ^ α := by ring
  have hfin_bound : ∀ s : Finset ℕ+, ∑ i ∈ s, g i ≤ (B : ℝ) * ∑' k : ℕ, h k := by
    intro s
    let K : ℕ := s.sup (fun i ↦ (i : ℕ) / B) + 1
    have hsub : s.image e ⊆ Finset.range K ×ˢ (Finset.univ : Finset (Fin B)) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
      rw [Finset.mem_product]
      refine ⟨Finset.mem_range.mpr ?_, Finset.mem_univ _⟩
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun j : ℕ+ ↦ (j : ℕ) / B) hi)
    calc
      ∑ i ∈ s, g i ≤ ∑ i ∈ s, h ((i : ℕ) / B) := Finset.sum_le_sum fun i _ ↦ hg_block i
      _ = ∑ p ∈ s.image e, h p.1 := by
        rw [Finset.sum_image (fun i _ j _ hij ↦ he_inj hij)]
      _ ≤ ∑ p ∈ Finset.range K ×ˢ (Finset.univ : Finset (Fin B)), h p.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hh_nonneg p.1
      _ = ∑ k ∈ Finset.range K, ∑ _r : Fin B, h k := by
        rw [Finset.sum_product]
      _ = (B : ℝ) * ∑ k ∈ Finset.range K, h k := by
        simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      _ ≤ (B : ℝ) * ∑' k : ℕ, h k := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg B)
        exact hh_sum.sum_le_tsum (Finset.range K) fun k _ ↦ hh_nonneg k
  have hg_sum : Summable g :=
    summable_of_sum_le (fun i ↦ hg_nonneg i) hfin_bound
  refine ⟨hg_sum, ?_⟩
  have htsum_le : ∑' i : ℕ+, g i ≤ (B : ℝ) * ∑' k : ℕ, h k :=
    hg_sum.tsum_le_of_sum_le hfin_bound
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast d.pos
  have hmul := mul_le_mul_of_nonneg_left htsum_le (Real.rpow_pos_of_pos hd_pos (-τ₁)).le
  have hcancel : (d : ℝ) ^ (-τ₁) * (B : ℝ) ≤ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hB_le2 (Real.rpow_pos_of_pos hd_pos (-τ₁)).le
    have h2 : (d : ℝ) ^ (-τ₁) * (2 * (d : ℝ) ^ τ₁) = 2 := by
      rw [← mul_assoc, mul_comm ((d : ℝ) ^ (-τ₁)) 2, mul_assoc, ← Real.rpow_add hd_pos,
        neg_add_cancel, Real.rpow_zero, mul_one]
    linarith
  have htsum_h_nonneg : 0 ≤ ∑' k : ℕ, h k := tsum_nonneg hh_nonneg
  calc
    (d : ℝ) ^ (-τ₁) * ∑' i : ℕ+, g i ≤ (d : ℝ) ^ (-τ₁) * ((B : ℝ) * ∑' k : ℕ, h k) := hmul
    _ = ((d : ℝ) ^ (-τ₁) * (B : ℝ)) * ∑' k : ℕ, h k := by ring
    _ ≤ 2 * ∑' k : ℕ, h k := mul_le_mul_of_nonneg_right hcancel htsum_h_nonneg

private lemma kwExpPolySumCond_of_expPolySumCond {Λ : ℕ+ → ℕ+ → ℝ}
    (hpos : ∀ d i, 0 < Λ d i) (hanti : ∀ d, Antitone (Λ d))
    (hexp : ExpPolySumCond Λ) : KWExpPolySumCond Λ := by
  rcases hexp with ⟨p, hp0, q, hq0, L, hL0, hs, M', hM'⟩
  have hp : 0 < p := pos_of_summable_expTerm_tail hp0 (hs 1)
  let M : ℝ := max M' 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  let τ₁ : ℝ := 2 * q
  let τ₃ : ℝ := q
  let τ₂ : ℝ := 1 / (2 * p)
  let C : ℝ := max (2 * L + 2) (2 * M * (4 : ℝ) ^ p)
  have hτ₁ : 0 ≤ τ₁ := by positivity
  have hτ₃ : 0 ≤ τ₃ := hq0
  have hτ₂ : 0 < τ₂ := by positivity
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let c₀ : ℝ := (1 / 2 : ℝ) * (2 * M) ^ (-(1 / p))
  have hc₀ : 0 < c₀ := by positivity
  have hα : 0 < 1 / (2 * p) := by positivity
  have hbound : ∀ d : ℕ+,
      Summable (fun i : ℕ+ ↦
        if Nat.ceil (C * (d : ℝ) ^ τ₃) ≤ (i : ℕ) then (Λ d i) ^ ((i : ℝ) ^ (-τ₂)) else 0) ∧
      (d : ℝ) ^ (-τ₁) * ∑' i : ℕ+,
        (if Nat.ceil (C * (d : ℝ) ^ τ₃) ≤ (i : ℕ) then
          (Λ d i) ^ ((i : ℝ) ^ (-τ₂)) else 0) ≤
        2 * ∑' k : ℕ, Real.exp (-c₀ * (k : ℝ) ^ (1 / (2 * p))) := by
    intro d
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast d.pos
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt d.pos
    have hdq_pos : 0 < (d : ℝ) ^ q := Real.rpow_pos_of_pos hd_pos q
    let N₀ : ℕ := Nat.ceil (L * (d : ℝ) ^ q)
    have hN₀_pos : 0 < N₀ := Nat.ceil_pos.mpr (mul_pos hL0 hdq_pos)
    have hN₀_lt : (N₀ : ℝ) < L * (d : ℝ) ^ q + 1 := Nat.ceil_lt_add_one (by positivity)
    have htsum_d : (∑' i : ℕ+,
        if N₀ ≤ (i : ℕ) then (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ else 0) ≤
        M * (d : ℝ) ^ q := by
      have hM_d : (d : ℝ) ^ (-q) * ∑' i : ℕ+,
          (if N₀ ≤ (i : ℕ) then (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ else 0) ≤ M :=
        (hM' ⟨d, rfl⟩).trans (le_max_left _ _)
      have hmul := mul_le_mul_of_nonneg_left hM_d hdq_pos.le
      have hcancel : (d : ℝ) ^ q * ((d : ℝ) ^ (-q) * ∑' i : ℕ+,
          if N₀ ≤ (i : ℕ) then (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ else 0) =
          ∑' i : ℕ+,
            if N₀ ≤ (i : ℕ) then (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ else 0 := by
        rw [← mul_assoc, ← Real.rpow_add hd_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      rw [hcancel, mul_comm ((d : ℝ) ^ q) M] at hmul
      exact hmul
    let g : ℕ+ → ℝ := fun i ↦
      if Nat.ceil (C * (d : ℝ) ^ τ₃) ≤ (i : ℕ) then (Λ d i) ^ ((i : ℝ) ^ (-τ₂)) else 0
    have hg_nonneg : ∀ i, 0 ≤ g i := by
      intro i
      dsimp [g]
      split_ifs
      · exact (Real.rpow_pos_of_pos (hpos d i) _).le
      · exact le_rfl
    have hg_le : ∀ i : ℕ+,
        g i ≤ Real.exp (-c₀ * (i : ℝ) ^ (1 / (2 * p)) / ((d : ℝ) ^ τ₁) ^ (1 / (2 * p))) := by
      intro i
      dsimp [g]
      split_ifs with hi
      · have hi_C : C * (d : ℝ) ^ q ≤ (i : ℝ) := Nat.ceil_le.mp hi
        have hdq_ge1 : 1 ≤ (d : ℝ) ^ q := Real.one_le_rpow hd1 hq0
        have hi_L : 2 * (L * (d : ℝ) ^ q) + 2 ≤ (i : ℝ) := by
          have h1 : (2 * L + 2) * (d : ℝ) ^ q ≤ C * (d : ℝ) ^ q :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hdq_pos.le
          nlinarith
        have hi_U : 2 * (M * (d : ℝ) ^ q) * (4 : ℝ) ^ p ≤ (i : ℝ) := by
          have h1 : (2 * M * (4 : ℝ) ^ p) * (d : ℝ) ^ q ≤ C * (d : ℝ) ^ q :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hdq_pos.le
          linarith
        have hlog : (1 / 2 : ℝ) * ((i : ℝ) / (2 * (M * (d : ℝ) ^ q))) ^ (1 / p) ≤
            Real.log ((Λ d i)⁻¹) :=
          log_inv_ge_of_expSum_bound hpos hanti hp (mul_pos hM_pos hdq_pos)
            (by positivity) hN₀_pos hN₀_lt htsum_d (hs d) hi_L hi_U
        have hdiv_eq : (i : ℝ) / (2 * (M * (d : ℝ) ^ q)) =
            ((i : ℝ) / (d : ℝ) ^ q) / (2 * M) := by ring
        have hrpow_div : ((i : ℝ) / (2 * (M * (d : ℝ) ^ q))) ^ (1 / p) =
            (2 * M) ^ (-(1 / p)) * ((i : ℝ) / (d : ℝ) ^ q) ^ (1 / p) := by
          rw [hdiv_eq, Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
            ← Real.rpow_neg (by positivity), mul_comm]
        have hlog_c₀ : c₀ * ((i : ℝ) / (d : ℝ) ^ q) ^ (1 / p) ≤ Real.log ((Λ d i)⁻¹) := by
          dsimp [c₀]
          linarith [hrpow_div ▸ hlog]
        have hkw := kwTerm_le_exp_of_log_inv_ge hpos hp hdq_pos hlog_c₀
        have hdτ_eq : ((d : ℝ) ^ τ₁) ^ (1 / (2 * p)) = ((d : ℝ) ^ q) ^ (1 / p) := by
          rw [← Real.rpow_mul hd_pos.le, ← Real.rpow_mul hd_pos.le]
          congr 1
          dsimp [τ₁]
          field_simp [hp.ne']
        rw [hdτ_eq]
        exact hkw
      · exact (Real.exp_pos _).le
    exact blocking_sum_bound hc₀ hα hτ₁ d hg_nonneg hg_le
  refine ⟨τ₁, hτ₁, τ₃, hτ₃, τ₂, hτ₂, C, hC, fun d ↦ (hbound d).1, ?_⟩
  refine ⟨2 * ∑' k : ℕ, Real.exp (-c₀ * (k : ℝ) ^ (1 / (2 * p))), ?_⟩
  rintro _ ⟨d, rfl⟩
  exact (hbound d).2

private lemma expPolySumCond_of_kwExpPolySumCond {Λ : ℕ+ → ℕ+ → ℝ}
    (hpos : ∀ d i, 0 < Λ d i) (hkw : KWExpPolySumCond Λ) : ExpPolySumCond Λ := by
  rcases hkw with ⟨τ₁, hτ₁, τ₃, hτ₃, τ₂, hτ₂, C, hC, hs, M', hM'⟩
  let M : ℝ := max M' 0
  have hM0 : 0 ≤ M := le_max_right _ _
  let p : ℝ := 2 / τ₂
  let q : ℝ := max τ₁ τ₃
  have hp0 : 0 ≤ p := by positivity
  have hq0 : 0 ≤ q := le_trans hτ₁ (le_max_left _ _)
  have hbound : ∀ d : ℕ+,
      Summable (fun i : ℕ+ ↦
        if Nat.ceil (C * (d : ℝ) ^ q) ≤ (i : ℕ) then
          (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ else 0) ∧
      (d : ℝ) ^ (-q) * ∑' i : ℕ+,
        (if Nat.ceil (C * (d : ℝ) ^ q) ≤ (i : ℕ) then
          (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ else 0) ≤
        Real.exp 1 * M + ∑' i : ℕ+, ((i : ℝ) ^ (2 : ℝ))⁻¹ := by
    intro d
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast d.pos
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt d.pos
    have hN_le : Nat.ceil (C * (d : ℝ) ^ τ₃) ≤ Nat.ceil (C * (d : ℝ) ^ q) := by
      refine Nat.ceil_mono ?_
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 (le_max_right _ _))
        hC.le
    have hdτ₁_pos : 0 < (d : ℝ) ^ τ₁ := Real.rpow_pos_of_pos hd_pos τ₁
    have htsum_d : (∑' i : ℕ+,
        if Nat.ceil (C * (d : ℝ) ^ τ₃) ≤ (i : ℕ) then (Λ d i) ^ ((i : ℝ) ^ (-τ₂)) else 0) ≤
        M * (d : ℝ) ^ τ₁ := by
      have hM_d : (d : ℝ) ^ (-τ₁) * ∑' i : ℕ+,
          (if Nat.ceil (C * (d : ℝ) ^ τ₃) ≤ (i : ℕ) then
            (Λ d i) ^ ((i : ℝ) ^ (-τ₂)) else 0) ≤ M :=
        (hM' ⟨d, rfl⟩).trans (le_max_left _ _)
      have hmul := mul_le_mul_of_nonneg_left hM_d hdτ₁_pos.le
      have hcancel : (d : ℝ) ^ τ₁ * ((d : ℝ) ^ (-τ₁) * ∑' i : ℕ+,
          if Nat.ceil (C * (d : ℝ) ^ τ₃) ≤ (i : ℕ) then
            (Λ d i) ^ ((i : ℝ) ^ (-τ₂)) else 0) =
          ∑' i : ℕ+,
            if Nat.ceil (C * (d : ℝ) ^ τ₃) ≤ (i : ℕ) then
              (Λ d i) ^ ((i : ℝ) ^ (-τ₂)) else 0 := by
        rw [← mul_assoc, ← Real.rpow_add hd_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      rw [hcancel, mul_comm ((d : ℝ) ^ τ₁) M] at hmul
      exact hmul
    obtain ⟨hsum, htsum⟩ := expSum_le_of_kwSum hpos hτ₂ hN_le (hs d) htsum_d
    refine ⟨hsum, ?_⟩
    have hdq_pos : 0 < (d : ℝ) ^ (-q) := Real.rpow_pos_of_pos hd_pos (-q)
    have hdq_le1 : (d : ℝ) ^ (-q) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hd1 (neg_nonpos.mpr hq0)
    have hdq_τ₁ : (d : ℝ) ^ (-q) * (d : ℝ) ^ τ₁ ≤ 1 := by
      rw [← Real.rpow_add hd_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hd1 (by linarith [le_max_left τ₁ τ₃])
    have hZ_nonneg : 0 ≤ ∑' i : ℕ+, ((i : ℝ) ^ (2 : ℝ))⁻¹ :=
      tsum_nonneg fun i ↦ by positivity
    calc
      (d : ℝ) ^ (-q) * ∑' i : ℕ+, (if Nat.ceil (C * (d : ℝ) ^ q) ≤ (i : ℕ) then
          (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ else 0)
          ≤ (d : ℝ) ^ (-q) * (Real.exp 1 * (M * (d : ℝ) ^ τ₁) +
            ∑' i : ℕ+, ((i : ℝ) ^ (2 : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left htsum hdq_pos.le
      _ = Real.exp 1 * M * ((d : ℝ) ^ (-q) * (d : ℝ) ^ τ₁) +
            (d : ℝ) ^ (-q) * ∑' i : ℕ+, ((i : ℝ) ^ (2 : ℝ))⁻¹ := by ring
      _ ≤ Real.exp 1 * M * 1 + 1 * ∑' i : ℕ+, ((i : ℝ) ^ (2 : ℝ))⁻¹ := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left hdq_τ₁ (mul_nonneg (Real.exp_pos 1).le hM0)
        · exact mul_le_mul_of_nonneg_right hdq_le1 hZ_nonneg
      _ = Real.exp 1 * M + ∑' i : ℕ+, ((i : ℝ) ^ (2 : ℝ))⁻¹ := by ring
  refine ⟨p, hp0, q, hq0, C, hC, fun d ↦ (hbound d).1, ?_⟩
  refine ⟨Real.exp 1 * M + ∑' i : ℕ+, ((i : ℝ) ^ (2 : ℝ))⁻¹, ?_⟩
  rintro _ ⟨d, rfl⟩
  exact (hbound d).2

private lemma kwExpStrongPolySumCond_of_expStrongPolySumCond {Λ : ℕ+ → ℕ+ → ℝ}
    (hpos : ∀ d i, 0 < Λ d i) (hanti : ∀ d, Antitone (Λ d))
    (hexp : ExpStrongPolySumCond Λ) : KWExpStrongPolySumCond Λ := by
  rcases hexp with ⟨p, hp0, L, hs, M', hM'⟩
  have hs1 : Summable fun i : ℕ+ ↦
      if (L : ℕ) ≤ (i : ℕ) then (max 1 (Real.log (1 + (Λ 1 i)⁻¹)) ^ p)⁻¹ else 0 := by
    simpa [PNat.coe_le_coe] using hs 1
  have hp : 0 < p := pos_of_summable_expTerm_tail hp0 hs1
  let M : ℝ := max M' 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  let τ : ℝ := 1 / (2 * p)
  have hτ : 0 < τ := by positivity
  let C_nat : ℕ := Nat.ceil (max (2 * (L : ℝ) + 2) (2 * M * (4 : ℝ) ^ p))
  have hC_pos : 0 < C_nat :=
    Nat.ceil_pos.mpr (lt_of_lt_of_le (by positivity) (le_max_left _ _))
  let C : ℕ+ := ⟨C_nat, hC_pos⟩
  let c₀ : ℝ := (1 / 2 : ℝ) * (2 * M) ^ (-(1 / p))
  have hc₀ : 0 < c₀ := by positivity
  have hdom : Summable fun i : ℕ+ ↦ Real.exp (-c₀ * (i : ℝ) ^ τ) :=
    summable_exp_neg_mul_rpow_pnat hc₀ hτ
  have hbound : ∀ d : ℕ+,
      Summable (fun i : ℕ+ ↦ if C ≤ i then (Λ d i) ^ ((i : ℝ) ^ (-τ)) else 0) ∧
      (∑' i : ℕ+, if C ≤ i then (Λ d i) ^ ((i : ℝ) ^ (-τ)) else 0) ≤
        ∑' i : ℕ+, Real.exp (-c₀ * (i : ℝ) ^ τ) := by
    intro d
    let g : ℕ+ → ℝ := fun i ↦ if C ≤ i then (Λ d i) ^ ((i : ℝ) ^ (-τ)) else 0
    have hg_nonneg : ∀ i, 0 ≤ g i := by
      intro i
      dsimp [g]
      split_ifs
      · exact (Real.rpow_pos_of_pos (hpos d i) _).le
      · exact le_rfl
    have htsum_d : (∑' i : ℕ+,
        if (L : ℕ) ≤ (i : ℕ) then (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ else 0) ≤ M := by
      have hM_d : (∑' i : ℕ+,
          if L ≤ i then (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ else 0) ≤ M :=
        (hM' ⟨d, rfl⟩).trans (le_max_left _ _)
      simpa [PNat.coe_le_coe] using hM_d
    have hsd : Summable fun i : ℕ+ ↦
        if (L : ℕ) ≤ (i : ℕ) then (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ else 0 := by
      simpa [PNat.coe_le_coe] using hs d
    have hg_le : ∀ i : ℕ+, g i ≤ Real.exp (-c₀ * (i : ℝ) ^ τ) := by
      intro i
      dsimp [g]
      split_ifs with hi
      · have hi_nat : C_nat ≤ (i : ℕ) := hi
        have hi_C : (C_nat : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi_nat
        have hi_real : max (2 * (L : ℝ) + 2) (2 * M * (4 : ℝ) ^ p) ≤ (i : ℝ) :=
          (Nat.le_ceil _).trans hi_C
        have hi_L : 2 * (L : ℝ) + 2 ≤ (i : ℝ) := (le_max_left _ _).trans hi_real
        have hi_U : 2 * M * (4 : ℝ) ^ p ≤ (i : ℝ) := (le_max_right _ _).trans hi_real
        have hlog : (1 / 2 : ℝ) * ((i : ℝ) / (2 * M)) ^ (1 / p) ≤ Real.log ((Λ d i)⁻¹) :=
          log_inv_ge_of_expSum_bound hpos hanti hp hM_pos (Nat.cast_nonneg _) L.pos
            (by linarith) htsum_d hsd hi_L hi_U
        have hrpow_div : ((i : ℝ) / (2 * M)) ^ (1 / p) =
            (2 * M) ^ (-(1 / p)) * (i : ℝ) ^ (1 / p) := by
          rw [Real.div_rpow (Nat.cast_nonneg _) (by positivity), div_eq_mul_inv,
            ← Real.rpow_neg (by positivity), mul_comm]
        have hlog_c₀ : c₀ * ((i : ℝ) / 1) ^ (1 / p) ≤ Real.log ((Λ d i)⁻¹) := by
          rw [div_one]
          dsimp [c₀]
          linarith [hrpow_div ▸ hlog]
        have hkw := kwTerm_le_exp_of_log_inv_ge hpos hp zero_lt_one hlog_c₀
        rw [Real.one_rpow, div_one] at hkw
        exact hkw
      · exact (Real.exp_pos _).le
    have hsum_g : Summable g := Summable.of_nonneg_of_le hg_nonneg hg_le hdom
    exact ⟨hsum_g, hsum_g.tsum_le_tsum hg_le hdom⟩
  refine ⟨τ, hτ, C, fun d ↦ (hbound d).1, ?_⟩
  refine ⟨∑' i : ℕ+, Real.exp (-c₀ * (i : ℝ) ^ τ), ?_⟩
  rintro _ ⟨d, rfl⟩
  exact (hbound d).2

private lemma expStrongPolySumCond_of_kwExpStrongPolySumCond {Λ : ℕ+ → ℕ+ → ℝ}
    (hpos : ∀ d i, 0 < Λ d i) (hkw : KWExpStrongPolySumCond Λ) : ExpStrongPolySumCond Λ := by
  rcases hkw with ⟨τ, hτ, C, hs, M', hM'⟩
  let M : ℝ := max M' 0
  let p : ℝ := 2 / τ
  have hp0 : 0 ≤ p := by positivity
  have hbound : ∀ d : ℕ+,
      Summable (fun i : ℕ+ ↦
        if C ≤ i then (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ else 0) ∧
      (∑' i : ℕ+, if C ≤ i then (max 1 (Real.log (1 + (Λ d i)⁻¹)) ^ p)⁻¹ else 0) ≤
        Real.exp 1 * M + ∑' i : ℕ+, ((i : ℝ) ^ (2 : ℝ))⁻¹ := by
    intro d
    have hsd : Summable fun i : ℕ+ ↦
        if (C : ℕ) ≤ (i : ℕ) then (Λ d i) ^ ((i : ℝ) ^ (-τ)) else 0 := by
      simpa [PNat.coe_le_coe] using hs d
    have htsum_d : (∑' i : ℕ+,
        if (C : ℕ) ≤ (i : ℕ) then (Λ d i) ^ ((i : ℝ) ^ (-τ)) else 0) ≤ M := by
      have hM_d : (∑' i : ℕ+, if C ≤ i then (Λ d i) ^ ((i : ℝ) ^ (-τ)) else 0) ≤ M :=
        (hM' ⟨d, rfl⟩).trans (le_max_left _ _)
      simpa [PNat.coe_le_coe] using hM_d
    obtain ⟨hsum, htsum⟩ := expSum_le_of_kwSum hpos hτ le_rfl hsd htsum_d
    refine ⟨?_, ?_⟩
    · simpa [PNat.coe_le_coe] using hsum
    · simpa [PNat.coe_le_coe] using htsum
  refine ⟨p, hp0, C, fun d ↦ (hbound d).1, ?_⟩
  refine ⟨Real.exp 1 * M + ∑' i : ℕ+, ((i : ℝ) ^ (2 : ℝ))⁻¹, ?_⟩
  rintro _ ⟨d, rfl⟩
  exact (hbound d).2

/-! ### Main Equivalence Theorems -/

/-- Equivalence between the generalized exponential polynomial tractability summability condition
`ExpPolySumCond` and the Kritzer–Woźniakowski condition `KWExpPolySumCond` for positive antitone
singular-value sequences. -/
theorem expPolySumCond_iff_kwExpPolySumCond {Λ : ℕ+ → ℕ+ → ℝ}
    (hpos : ∀ d i, 0 < Λ d i) (hanti : ∀ d, Antitone (Λ d)) :
    ExpPolySumCond Λ ↔ KWExpPolySumCond Λ :=
  ⟨kwExpPolySumCond_of_expPolySumCond hpos hanti, expPolySumCond_of_kwExpPolySumCond hpos⟩

/-- Equivalence between the generalized exponential strong polynomial tractability summability
condition `ExpStrongPolySumCond` and the Kritzer–Woźniakowski condition `KWExpStrongPolySumCond`
for positive antitone singular-value sequences. -/
theorem expStrongPolySumCond_iff_kwExpStrongPolySumCond {Λ : ℕ+ → ℕ+ → ℝ}
    (hpos : ∀ d i, 0 < Λ d i) (hanti : ∀ d, Antitone (Λ d)) :
    ExpStrongPolySumCond Λ ↔ KWExpStrongPolySumCond Λ :=
  ⟨kwExpStrongPolySumCond_of_expStrongPolySumCond hpos hanti,
    expStrongPolySumCond_of_kwExpStrongPolySumCond hpos⟩

end Papers.arxiv_2310_17777
