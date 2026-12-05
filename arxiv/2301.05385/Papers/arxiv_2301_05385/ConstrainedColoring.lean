module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Weighted Domination
   and Colouring in Random Graphs", arXiv:2301.05385, https://arxiv.org/abs/2301.05385. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2301_05385.CombinatorialLemmas
public import Papers.arxiv_2301_05385.ProbabilisticTools

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Averaged Edge Probabilities and Chromatic Number of Inhomogeneous Random Graphs

This module formalizes the averaged edge-probability functionals, the good weighted-colouring event
`weightedColoringGoodEvent`, and Theorem 2 (`\label{thm_col}`) from Section 3
(`\section{Constrained Colouring}`, `\label{sec_col}`) of Ghurumuruhan Ganesan,
*Weighted Domination and Colouring in Random Graphs* (`arXiv:2301.05385v1`), under standard Lean
axioms:

1. **Averaged edge-probability functionals and good weighted-colouring events**:
   - `subsetAvgEdgeProb` ($p_{\mathrm{av}}(\mathcal{V}) = \binom{|\mathcal{V}|}{2}^{-1}
     \sum_{u \neq v \in \mathcal{V}} p(u, v)$, `\label{p_av_v}`),
   - `vertexAvgEdgeProb` ($p_{\mathrm{av}}(u) = (n - 1)^{-1} \sum_{v \neq u} p(u, v)$),
   - `graphAvgEdgeProb` ($p_{\mathrm{av}} = \binom{n}{2}^{-1} \sum_h p(h)$),
   - `weightedColoringGoodEvent` ($E_{\mathrm{good}}(C, \varepsilon_1, \varepsilon_2)$) with
     `_def`, `@[simp, grind =]` membership characterizations, and monotonicity in $C$.
2. **Chromatic number of inhomogeneous random graphs (`\label{thm_col}`, Theorem 2)**:
   - `inhomogeneous_chromaticNumber_bounds`: when every vertex subset $U$ of size at least
     $n^\alpha (\log n)^3$ satisfies $C_1 n^{-\beta_{\mathrm{low}}} \le p_{\mathrm{av}}(U) \le
     C_2 n^{-\beta_{\mathrm{up}}}$ ($0 \le \beta_{\mathrm{up}} \le \beta_{\mathrm{low}} \le
     \alpha < 1$, $0 < \alpha$), the chromatic number $\chi(G)$ under
     `SimpleGraph.inhomogeneousRandomMeasure (Fin n) p` satisfies
     $$n^{1 - \alpha} (\log n)^{-3} \le \chi(G) \le D_3 n^{\max(\alpha, 1 - \beta_{\mathrm{up}})}
       (\log n)^4$$
     with stretched-exponential high probability for all sufficiently large $n$, proved via
     independent-set union bounds (`\label{chi_h_bounds_low}`) and maximum-average-degree
     threshold splitting (`\label{chi_h_bounds}`).

## Main declarations

- `subsetAvgEdgeProb`, `subsetAvgEdgeProb_def`, `sum_inducedPairs_eq_choose_mul_subsetAvgEdgeProb`
- `vertexAvgEdgeProb`, `vertexAvgEdgeProb_def`,
  `sum_incidentPairs_eq_sub_one_mul_vertexAvgEdgeProb`
- `graphAvgEdgeProb`, `graphAvgEdgeProb_def`,
  `sum_nonDiagSym2Finset_eq_choose_mul_graphAvgEdgeProb`
- `weightedColoringGoodEvent`, `weightedColoringGoodEvent_def`, `mem_weightedColoringGoodEvent_iff`,
  `weightedColoringGoodEvent_mono_const`
- `inhomogeneous_chromaticNumber_bounds`

## Source correspondence

Corresponds to Section 3 (`\label{sec_col}`, lines 346–497 and 526–533) of
`main.tex`:
- `\label{p_av_v}` (line 421): `subsetAvgEdgeProb`.
- `\label{thm_col}`, `\label{p_cond}`, `\label{chi_h_bounds_low}`, `\label{chi_h_bounds}`
  (lines 364–497): `inhomogeneous_chromaticNumber_bounds`.
- `E_{good}(C, \varepsilon_1, \varepsilon_2)` and `p_{av}(u)` (line 527):
  `weightedColoringGoodEvent`, `vertexAvgEdgeProb`.
- `p_{av}` (line 533): `graphAvgEdgeProb`.
-/

public section

namespace Papers.arxiv_2301_05385

open MeasureTheory _root_.ProbabilityTheory
open scoped ENNReal Finset _root_.ProbabilityTheory unitInterval

/-! ### 1. Averaged Edge Probabilities and Good Weighted-Colouring Events -/

section Definitions

attribute [local instance] Classical.propDecidable in
/-- Averaged edge probability `p_{av}(U) = (|U| choose 2)⁻¹ ∑_{e ∈ inducedPairs U} p(e)` over all
unordered pairs of distinct vertices inside `U`. -/
@[expose] noncomputable def subsetAvgEdgeProb {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (U : Finset V) : ℝ :=
  (∑ e ∈ SimpleGraph.inducedPairs U, (p e : ℝ)) / (U.card.choose 2 : ℝ)

/-- Definitional expansion of `subsetAvgEdgeProb`. -/
theorem subsetAvgEdgeProb_def {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (U : Finset V) :
    subsetAvgEdgeProb p U =
      (∑ e ∈ SimpleGraph.inducedPairs U, (p e : ℝ)) / (U.card.choose 2 : ℝ) := rfl

/-- Sum of `p(e)` over `inducedPairs U` equals `(|U| choose 2) * subsetAvgEdgeProb p U` when
`2 ≤ U.card`. -/
theorem sum_inducedPairs_eq_choose_mul_subsetAvgEdgeProb {V : Type*} [Fintype V]
    [DecidableEq V] (p : Sym2 V → unitInterval) {U : Finset V} (hU : 2 ≤ U.card) :
    ∑ e ∈ SimpleGraph.inducedPairs U, (p e : ℝ) =
      (U.card.choose 2 : ℝ) * subsetAvgEdgeProb p U := by
  have hpos : (0 : ℝ) < (U.card.choose 2 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hU)
  rw [subsetAvgEdgeProb_def, mul_div_cancel₀ _ hpos.ne']

/-- Vertex-averaged edge probability `p_{av}(u) = (|V| - 1)⁻¹ ∑_{e ∈ incidentPairs u} p(e)` over
all non-diagonal pairs incident to `u`. -/
@[expose] noncomputable def vertexAvgEdgeProb {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (u : V) : ℝ :=
  (∑ e ∈ SimpleGraph.incidentPairs u, (p e : ℝ)) / ((Fintype.card V - 1 : ℕ) : ℝ)

/-- Definitional expansion of `vertexAvgEdgeProb`. -/
theorem vertexAvgEdgeProb_def {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (u : V) :
    vertexAvgEdgeProb p u =
      (∑ e ∈ SimpleGraph.incidentPairs u, (p e : ℝ)) / ((Fintype.card V - 1 : ℕ) : ℝ) := rfl

/-- Sum of `p(e)` over `incidentPairs u` equals `(card V - 1) * vertexAvgEdgeProb p u` when
`2 ≤ Fintype.card V`. -/
theorem sum_incidentPairs_eq_sub_one_mul_vertexAvgEdgeProb {V : Type*} [Fintype V]
    [DecidableEq V] (p : Sym2 V → unitInterval) (u : V) (hV : 2 ≤ Fintype.card V) :
    ∑ e ∈ SimpleGraph.incidentPairs u, (p e : ℝ) =
      ((Fintype.card V - 1 : ℕ) : ℝ) * vertexAvgEdgeProb p u := by
  have hpos : (0 : ℝ) < ((Fintype.card V - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card V - 1 by omega)
  rw [vertexAvgEdgeProb_def, mul_div_cancel₀ _ hpos.ne']

/-- Global averaged edge probability `p_{av} = (|V| choose 2)⁻¹ ∑_{e ∈ nonDiagSym2Finset V} p(e)`
over all unordered pairs of distinct vertices in `V`. -/
@[expose] noncomputable def graphAvgEdgeProb {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) : ℝ :=
  (∑ e ∈ SimpleGraph.nonDiagSym2Finset V, (p e : ℝ)) / ((Fintype.card V).choose 2 : ℝ)

/-- Definitional expansion of `graphAvgEdgeProb`. -/
theorem graphAvgEdgeProb_def {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) :
    graphAvgEdgeProb p =
      (∑ e ∈ SimpleGraph.nonDiagSym2Finset V, (p e : ℝ)) / ((Fintype.card V).choose 2 : ℝ) := rfl

/-- Sum of `p(e)` over `nonDiagSym2Finset V` equals `(card V choose 2) * graphAvgEdgeProb p` when
`2 ≤ Fintype.card V`. -/
theorem sum_nonDiagSym2Finset_eq_choose_mul_graphAvgEdgeProb {V : Type*} [Fintype V]
    [DecidableEq V] (p : Sym2 V → unitInterval) (hV : 2 ≤ Fintype.card V) :
    ∑ e ∈ SimpleGraph.nonDiagSym2Finset V, (p e : ℝ) =
      ((Fintype.card V).choose 2 : ℝ) * graphAvgEdgeProb p := by
  have hpos : (0 : ℝ) < ((Fintype.card V).choose 2 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hV)
  rw [graphAvgEdgeProb_def, mul_div_cancel₀ _ hpos.ne']

/-- The good random-graph event `E_{good}(C, ε₁, ε₂)` on which the conditional probability under
`Pw` that `G.weightedColoringNumber (fun e ↦ W e ωw) ≤ C * n ^ ε₁` is at least
`1 - C / n ^ ε₂`. -/
@[expose] noncomputable def weightedColoringGoodEvent {n : ℕ} {Ωw : Type*} [MeasurableSpace Ωw]
    (Pw : Measure Ωw) (W : Sym2 (Fin n) → Ωw → ℝ) (C ε₁ ε₂ : ℝ) :
    Set (SimpleGraph (Fin n)) :=
  {G : SimpleGraph (Fin n) |
    1 - C / (n : ℝ) ^ ε₂ ≤
      Pw.real {ωw |
        (@SimpleGraph.weightedColoringNumber (Fin n) _ G (Classical.decRel G.Adj)
          (fun e ↦ W e ωw) : ℝ) ≤ C * (n : ℝ) ^ ε₁}}

/-- Definitional expansion of `weightedColoringGoodEvent`. -/
theorem weightedColoringGoodEvent_def {n : ℕ} {Ωw : Type*} [MeasurableSpace Ωw]
    (Pw : Measure Ωw) (W : Sym2 (Fin n) → Ωw → ℝ) (C ε₁ ε₂ : ℝ) :
    weightedColoringGoodEvent Pw W C ε₁ ε₂ =
      {G : SimpleGraph (Fin n) |
        1 - C / (n : ℝ) ^ ε₂ ≤
          Pw.real {ωw |
            (@SimpleGraph.weightedColoringNumber (Fin n) _ G (Classical.decRel G.Adj)
              (fun e ↦ W e ωw) : ℝ) ≤ C * (n : ℝ) ^ ε₁}} :=
  rfl

/-- Membership characterization for `weightedColoringGoodEvent`. -/
@[simp, grind =]
theorem mem_weightedColoringGoodEvent_iff {n : ℕ} {Ωw : Type*} [MeasurableSpace Ωw]
    {Pw : Measure Ωw} {W : Sym2 (Fin n) → Ωw → ℝ} {C ε₁ ε₂ : ℝ} {G : SimpleGraph (Fin n)} :
    G ∈ weightedColoringGoodEvent Pw W C ε₁ ε₂ ↔
      1 - C / (n : ℝ) ^ ε₂ ≤
        Pw.real {ωw |
          (@SimpleGraph.weightedColoringNumber (Fin n) _ G (Classical.decRel G.Adj)
            (fun e ↦ W e ωw) : ℝ) ≤ C * (n : ℝ) ^ ε₁} :=
  Iff.rfl

/-- Independence of `SimpleGraph.weightedColoringNumber` from the decidability instance on
`G.Adj`. -/
theorem weightedColoringNumber_eq_classical {V : Type*} [Fintype V] (G : SimpleGraph V)
    [d : DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    @SimpleGraph.weightedColoringNumber V _ G (Classical.decRel G.Adj) w =
      SimpleGraph.weightedColoringNumber G w := by
  have hd : Classical.decRel G.Adj = d := Subsingleton.elim _ _
  subst hd
  rfl

/-- Monotonicity of `weightedColoringGoodEvent` in the constant `C`. -/
theorem weightedColoringGoodEvent_mono_const {n : ℕ} {Ωw : Type*} [MeasurableSpace Ωw]
    (Pw : Measure Ωw) [IsFiniteMeasure Pw] (W : Sym2 (Fin n) → Ωw → ℝ)
    {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) (ε₁ ε₂ : ℝ) :
    weightedColoringGoodEvent Pw W C₁ ε₁ ε₂ ⊆ weightedColoringGoodEvent Pw W C₂ ε₁ ε₂ := by
  intro G hG
  rw [mem_weightedColoringGoodEvent_iff] at hG ⊢
  have hsub :
      {ωw | (@SimpleGraph.weightedColoringNumber (Fin n) _ G (Classical.decRel G.Adj)
        (fun e ↦ W e ωw) : ℝ) ≤ C₁ * (n : ℝ) ^ ε₁} ⊆
      {ωw | (@SimpleGraph.weightedColoringNumber (Fin n) _ G (Classical.decRel G.Adj)
        (fun e ↦ W e ωw) : ℝ) ≤ C₂ * (n : ℝ) ^ ε₁} := by
    intro ωw hω
    exact hω.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (Nat.cast_nonneg n) ε₁))
  have hdiv : 1 - C₂ / (n : ℝ) ^ ε₂ ≤ 1 - C₁ / (n : ℝ) ^ ε₂ :=
    sub_le_sub_left (div_le_div_of_nonneg_right hC (Real.rpow_nonneg (Nat.cast_nonneg n) ε₂)) 1
  exact hdiv.trans (hG.trans (measureReal_mono hsub))

end Definitions

/-! ### 2. Asymptotic Helpers and Combinatorial Inequalities -/

section Helpers

/-- For any `a > 0` and `b : ℝ`, `(n : ℝ) ^ a * (Real.log n) ^ b ≥ 1` eventually in `n`. -/
theorem eventually_rpow_mul_log_pow_ge_one {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ (n : ℝ) ^ a * (Real.log n) ^ b := by
  have hlo := (isLittleO_log_rpow_rpow_atTop (-b) ha).def zero_lt_one
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      ‖Real.log x ^ (-b)‖ ≤ 1 * ‖x ^ a‖ ∧ 3 ≤ x :=
    hlo.and (Filter.eventually_ge_atTop 3)
  refine (tendsto_natCast_atTop_atTop.eventually hev).mono fun n ⟨hbnd, hn3⟩ ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1)
      (lt_of_lt_of_le Real.exp_one_lt_three (by exact_mod_cast hn3))
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog_gt1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _), one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
    Real.rpow_neg hlog_pos.le] at hbnd
  have hmul := mul_le_mul_of_nonneg_right hbnd (Real.rpow_nonneg hlog_pos.le b)
  calc (1 : ℝ) = (Real.log (n : ℝ) ^ b)⁻¹ * Real.log (n : ℝ) ^ b :=
        (inv_mul_cancel₀ (Real.rpow_pos_of_pos hlog_pos b).ne').symm
    _ ≤ (n : ℝ) ^ a * Real.log (n : ℝ) ^ b := hmul

/-- For `a < c` and any `b : ℝ`, `(n : ℝ) ^ a * (Real.log n) ^ b ≤ (n : ℝ) ^ c` eventually in
`n`. -/
theorem eventually_rpow_mul_log_pow_le_rpow {a c : ℝ} (hac : a < c) (b : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ a * (Real.log n) ^ b ≤ (n : ℝ) ^ c := by
  have hge := eventually_rpow_mul_log_pow_ge_one (sub_pos.mpr hac) (-b)
  refine (hge.and (Filter.eventually_ge_atTop 3)).mono fun n ⟨h1, hn3⟩ ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.rpow_nonneg hn_pos.le a)
    (Real.rpow_nonneg hlog_pos.le b))
  have hcollapse :
      ((n : ℝ) ^ a * (Real.log n) ^ b) * ((n : ℝ) ^ (c - a) * (Real.log n) ^ (-b)) =
        (n : ℝ) ^ c := by
    calc ((n : ℝ) ^ a * (Real.log n) ^ b) * ((n : ℝ) ^ (c - a) * (Real.log n) ^ (-b))
        = ((n : ℝ) ^ a * (n : ℝ) ^ (c - a)) * ((Real.log n) ^ b * (Real.log n) ^ (-b)) := by ring
      _ = (n : ℝ) ^ (a + (c - a)) * (Real.log n) ^ (b + -b) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hlog_pos]
      _ = (n : ℝ) ^ c := by simp
  linarith

/-- For `δ > 0`, `a > 0`, and `b, c : ℝ`, `δ * (Real.log n) ^ b ≤ (n : ℝ) ^ a * (Real.log n) ^ c`
eventually in `n`. -/
theorem eventually_const_mul_log_pow_le_rpow_mul_log_pow {δ a : ℝ} (_hδ : 0 < δ) (ha : 0 < a)
    (b c : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, δ * (Real.log n) ^ b ≤ (n : ℝ) ^ a * (Real.log n) ^ c := by
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, δ ≤ (n : ℝ) ^ (a / 2) := by
    have ht := (tendsto_rpow_atTop (half_pos ha)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (Filter.eventually_ge_atTop δ)
  have h2 := eventually_rpow_mul_log_pow_le_rpow (a := 0) (c := a / 2) (half_pos ha) (b - c)
  refine (h1.and (h2.and (Filter.eventually_ge_atTop 3))).mono fun n ⟨hδn, hlogn, hn3⟩ ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [Real.rpow_zero, one_mul] at hlogn
  have hmul : δ * (Real.log n) ^ (b - c) ≤ (n : ℝ) ^ (a / 2) * (n : ℝ) ^ (a / 2) :=
    mul_le_mul hδn hlogn (Real.rpow_nonneg hlog_pos.le _) (Real.rpow_nonneg hn_pos.le _)
  have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hlog_pos.le c)
  have hL : δ * (Real.log n) ^ (b - c) * (Real.log n) ^ c = δ * (Real.log n) ^ b := by
    rw [mul_assoc, ← Real.rpow_add hlog_pos, sub_add_cancel]
  have hR : (n : ℝ) ^ (a / 2) * (n : ℝ) ^ (a / 2) * (Real.log n) ^ c =
      (n : ℝ) ^ a * (Real.log n) ^ c := by
    rw [← Real.rpow_add hn_pos, add_halves]
  linarith

/-- Lower quadratic bound `n ^ 2 / 4 ≤ n.choose 2` for `2 ≤ n`. -/
theorem card_choose_two_ge_quarter_sq {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 / 4 ≤ ((n.choose 2 : ℕ) : ℝ) := by
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have h2r : (2 : ℝ) * ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hn1 : 1 ≤ n := by omega
    have hcast : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one] at hcast
    exact hcast
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-- Upper quadratic bound `n.choose 2 ≤ n ^ 2`. -/
theorem card_choose_two_le_sq (n : ℕ) :
    ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
  exact_mod_cast Nat.choose_le_pow n 2

private lemma exists_isIndepSet_card_eq_of_le_indepNum {V : Type*}
    {G : SimpleGraph V} {t : ℕ} (ht : t ≤ G.indepNum) :
    ∃ U : Finset V, U.card = t ∧ G.IsIndepSet (U : Set V) := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨U, hUs, hUc⟩ := Finset.exists_subset_card_eq (hs.2 ▸ ht)
  exact ⟨U, hUc, hs.1.mono hUs⟩

private lemma rpow_one_sub_eq_mul_inv {x β : ℝ} (hx : 0 < x) :
    x ^ (1 - β) = x * (x ^ β)⁻¹ := by
  rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one, Real.rpow_neg hx.le]

end Helpers

/-! ### 3. Chromatic Number of Inhomogeneous Random Graphs (Theorem 2) -/

section TheoremTwo

private lemma inhomogeneous_chromaticNumber_lower_bound
    {α β_up β_low C₁ C₂ : ℝ}
    (hβup0 : 0 ≤ β_up) (hβ : β_up ≤ β_low) (hβlow : β_low ≤ α)
    (hC₁ : 0 < C₁) :
    let D₁ : ℝ := C₁ / 4
    let D₂ : ℝ := C₁ / 8
    0 < D₁ ∧ 0 < D₂ ∧
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (p : Sym2 (Fin n) → unitInterval),
        (∀ U : Finset (Fin n),
          (n : ℝ) ^ α * (Real.log n) ^ 3 ≤ U.card →
          C₁ / (n : ℝ) ^ β_low ≤ subsetAvgEdgeProb p U ∧
            subsetAvgEdgeProb p U ≤ C₂ / (n : ℝ) ^ β_up) →
        1 - Real.exp (-D₂ * (n : ℝ) ^ (2 * α - β_low) * (Real.log n) ^ 6) ≤
          (SimpleGraph.inhomogeneousRandomMeasure (Fin n) p).real
            {G : SimpleGraph (Fin n) |
              (n : ℝ) ^ (1 - α) / (Real.log n) ^ 3 ≤ (G.chromaticNumber.toNat : ℝ)} := by
  intro D₁ D₂
  have hα0 : 0 ≤ α := hβup0.trans (hβ.trans hβlow)
  have hD₁ : 0 < D₁ := by dsimp [D₁]; positivity
  have hD₂ : 0 < D₂ := by dsimp [D₂]; positivity
  refine ⟨hD₁, hD₂, ?_⟩
  have hev_x : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ (n : ℝ) ^ α * (Real.log n) ^ 3 := by
    have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    refine ((ht.eventually (Filter.eventually_ge_atTop 2)).and
      (Filter.eventually_ge_atTop 3)).mono fun n ⟨hlog2, hn3⟩ ↦ ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hpow1 : 1 ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1 hα0
    have hlog3 : 2 ≤ (Real.log (n : ℝ)) ^ 3 := by
      change 2 ≤ Real.log (n : ℝ) at hlog2
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hlog2 3)
    calc (2 : ℝ) = 1 * 2 := (one_mul 2).symm
      _ ≤ (n : ℝ) ^ α * (Real.log n) ^ 3 :=
          mul_le_mul hpow1 hlog3 (by norm_num) (by positivity)
  have hev_log : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ D₁ * (Real.log n) ^ 2 := by
    have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine (ht.eventually (Filter.eventually_ge_atTop (2 / D₁))).mono fun n hn ↦ ?_
    change 2 / D₁ ≤ (Real.log (n : ℝ)) ^ (2 : ℝ) at hn
    rw [Real.rpow_two, div_le_iff₀ hD₁] at hn
    linarith
  refine (hev_x.and (hev_log.and (Filter.eventually_ge_atTop 3))).mono
    fun n ⟨hx2, hlog2, hn3⟩ p hp ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1)
      (lt_of_lt_of_le Real.exp_one_lt_three (by exact_mod_cast hn3))
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog_gt1
  set x : ℝ := (n : ℝ) ^ α * (Real.log n) ^ 3
  set t : ℕ := Nat.ceil x
  have hx_le_t : x ≤ (t : ℝ) := Nat.le_ceil x
  have ht2 : 2 ≤ t := by exact_mod_cast (show (2 : ℝ) ≤ (t : ℝ) by linarith)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  let μ := SimpleGraph.inhomogeneousRandomMeasure (Fin n) p
  let Ftot : Set (SimpleGraph (Fin n)) := {G : SimpleGraph (Fin n) | t ≤ G.indepNum}
  have hsub_compl : Ftotᶜ ⊆
      {G : SimpleGraph (Fin n) |
        (n : ℝ) ^ (1 - α) / (Real.log n) ^ 3 ≤ (G.chromaticNumber.toNat : ℝ)} := by
    intro G hG
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Ftot] at hG ⊢
    have hα_pos : 0 < G.indepNum := by
      have h1' : G.IsIndepSet (({⟨0, by omega⟩} : Finset (Fin n)) : Set (Fin n)) := by
        intro u hu v hv hne
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
        exact absurd (hu.trans hv.symm) hne
      have hcard : ({⟨0, by omega⟩} : Finset (Fin n)).card ≤ G.indepNum :=
        h1'.card_le_indepNum
      simp only [Finset.card_singleton] at hcard
      omega
    have hα_lt_x : (G.indepNum : ℝ) < x := Nat.lt_ceil.mp hG
    have hdiv_le : (n : ℝ) / x ≤ (n : ℝ) / (G.indepNum : ℝ) :=
      div_le_div_of_nonneg_left hn_pos.le (Nat.cast_pos.mpr hα_pos) hα_lt_x.le
    have hdiv_eq : (n : ℝ) / x = (n : ℝ) ^ (1 - α) / (Real.log n) ^ 3 := by
      dsimp only [x]
      have hsplit : (n : ℝ) = (n : ℝ) ^ (1 - α) * (n : ℝ) ^ α := by
        rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
      conv_lhs => arg 1; rw [hsplit]
      rw [mul_comm ((n : ℝ) ^ (1 - α)) ((n : ℝ) ^ α), mul_div_mul_left _ _
        (Real.rpow_pos_of_pos hn_pos α).ne']
    have hcard_le := SimpleGraph.card_div_indepNum_le_chromaticNumber G hα_pos
    simp only [Fintype.card_fin] at hcard_le
    exact hdiv_eq ▸ hdiv_le.trans hcard_le
  have hFtot_sub : Ftot ⊆
      ⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
        {G : SimpleGraph (Fin n) | G.IsIndepSet (U : Set (Fin n))} := by
    intro G hG
    obtain ⟨U, hUc, hUind⟩ := exists_isIndepSet_card_eq_of_le_indepNum hG
    exact Set.mem_iUnion₂.mpr
      ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, hUc⟩, hUind⟩
  have hsingle : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
      μ.real {G : SimpleGraph (Fin n) | G.IsIndepSet (U : Set (Fin n))} ≤
        Real.exp (-D₁ * (t : ℝ) ^ 2 * (n : ℝ) ^ (-β_low)) := by
    intro U hU
    have hUc : U.card = t := (Finset.mem_powersetCard.mp hU).2
    have hU_ge : x ≤ (U.card : ℝ) := hUc ▸ hx_le_t
    have hpU := (hp U hU_ge).1
    have hsum_ge : D₁ * (t : ℝ) ^ 2 * (n : ℝ) ^ (-β_low) ≤
        ∑ e ∈ SimpleGraph.inducedPairs U, (p e : ℝ) := by
      rw [sum_inducedPairs_eq_choose_mul_subsetAvgEdgeProb p (hUc ▸ ht2), hUc]
      have hch : (t : ℝ) ^ 2 / 4 ≤ ((t.choose 2 : ℕ) : ℝ) := card_choose_two_ge_quarter_sq ht2
      have hmul := mul_le_mul hch hpU (by positivity) (Nat.cast_nonneg _)
      calc D₁ * (t : ℝ) ^ 2 * (n : ℝ) ^ (-β_low)
          = ((t : ℝ) ^ 2 / 4) * (C₁ / (n : ℝ) ^ β_low) := by
            dsimp [D₁]; rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv]; ring
        _ ≤ ((t.choose 2 : ℕ) : ℝ) * subsetAvgEdgeProb p U := hmul
    refine (SimpleGraph.inhomogeneousRandomMeasure_real_isIndepSet_le p U).trans
      (Real.exp_le_exp.mpr ?_)
    linarith
  have hFtot_le : μ.real Ftot ≤
      Real.exp (-D₂ * (n : ℝ) ^ (2 * α - β_low) * (Real.log n) ^ 6) := by
    have hunion : μ.real Ftot ≤
        ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
          μ.real {G : SimpleGraph (Fin n) | G.IsIndepSet (U : Set (Fin n))} :=
      (measureReal_mono hFtot_sub (measure_ne_top μ _)).trans
        (measureReal_biUnion_finset_le ((Finset.univ : Finset (Fin n)).powersetCard t)
          (fun U ↦ {G : SimpleGraph (Fin n) | G.IsIndepSet (U : Set (Fin n))}))
    have hsum_le :
        (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
          μ.real {G : SimpleGraph (Fin n) | G.IsIndepSet (U : Set (Fin n))}) ≤
        (n : ℝ) ^ t * Real.exp (-D₁ * (t : ℝ) ^ 2 * (n : ℝ) ^ (-β_low)) := by
      calc (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
              μ.real {G : SimpleGraph (Fin n) | G.IsIndepSet (U : Set (Fin n))})
          ≤ ∑ _U ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
              Real.exp (-D₁ * (t : ℝ) ^ 2 * (n : ℝ) ^ (-β_low)) :=
            Finset.sum_le_sum hsingle
        _ = ((n.choose t : ℕ) : ℝ) *
              Real.exp (-D₁ * (t : ℝ) ^ 2 * (n : ℝ) ^ (-β_low)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ t * Real.exp (-D₁ * (t : ℝ) ^ 2 * (n : ℝ) ^ (-β_low)) := by
            gcongr
            exact_mod_cast Nat.choose_le_pow n t
    have hnt_eq : (n : ℝ) ^ t * Real.exp (-D₁ * (t : ℝ) ^ 2 * (n : ℝ) ^ (-β_low)) =
        Real.exp ((t : ℝ) * Real.log n - D₁ * (t : ℝ) ^ 2 * (n : ℝ) ^ (-β_low)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, ← Real.exp_add]
      ring_nf
    have hpow_ge1 : 1 ≤ (n : ℝ) ^ (α - β_low) :=
      Real.one_le_rpow hn1 (sub_nonneg.mpr hβlow)
    have hD1t : 2 * Real.log n ≤ D₁ * (t : ℝ) * (n : ℝ) ^ (-β_low) := by
      have hx_prod : x * (n : ℝ) ^ (-β_low) = (n : ℝ) ^ (α - β_low) * (Real.log n) ^ 3 := by
        dsimp only [x]
        calc (n : ℝ) ^ α * (Real.log n) ^ 3 * (n : ℝ) ^ (-β_low)
            = ((n : ℝ) ^ α * (n : ℝ) ^ (-β_low)) * (Real.log n) ^ 3 := by ring
          _ = (n : ℝ) ^ (α - β_low) * (Real.log n) ^ 3 := by
              rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
      have hlog3 : (Real.log n) ^ 3 = (Real.log n) ^ 2 * Real.log n := by ring
      calc 2 * Real.log n
          ≤ (D₁ * (Real.log n) ^ 2) * Real.log n :=
            mul_le_mul_of_nonneg_right hlog2 hlog_pos.le
        _ = D₁ * (Real.log n) ^ 3 := by rw [hlog3]; ring
        _ ≤ D₁ * ((n : ℝ) ^ (α - β_low) * (Real.log n) ^ 3) :=
            mul_le_mul_of_nonneg_left
              (le_mul_of_one_le_left (pow_nonneg hlog_pos.le 3) hpow_ge1) hD₁.le
        _ = D₁ * (x * (n : ℝ) ^ (-β_low)) := by rw [hx_prod]
        _ ≤ D₁ * ((t : ℝ) * (n : ℝ) ^ (-β_low)) := by gcongr
        _ = D₁ * (t : ℝ) * (n : ℝ) ^ (-β_low) := by ring
    have hexp_bound :
        (t : ℝ) * Real.log n - D₁ * (t : ℝ) ^ 2 * (n : ℝ) ^ (-β_low) ≤
          -D₂ * (n : ℝ) ^ (2 * α - β_low) * (Real.log n) ^ 6 := by
      have ht_half : (t : ℝ) * Real.log n ≤ (D₁ / 2) * (t : ℝ) ^ 2 * (n : ℝ) ^ (-β_low) := by
        nlinarith
      have hx_sq : x ^ 2 * (n : ℝ) ^ (-β_low) =
          (n : ℝ) ^ (2 * α - β_low) * (Real.log n) ^ 6 := by
        dsimp only [x]
        have h2a : ((n : ℝ) ^ α) ^ 2 = (n : ℝ) ^ (2 * α) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          ring_nf
        calc ((n : ℝ) ^ α * (Real.log n) ^ 3) ^ 2 * (n : ℝ) ^ (-β_low)
            = (((n : ℝ) ^ α) ^ 2 * (n : ℝ) ^ (-β_low)) * (Real.log n) ^ 6 := by ring
          _ = (n : ℝ) ^ (2 * α - β_low) * (Real.log n) ^ 6 := by
              rw [h2a, ← Real.rpow_add hn_pos, sub_eq_add_neg]
      have ht_sq_mul : x ^ 2 * (n : ℝ) ^ (-β_low) ≤ (t : ℝ) ^ 2 * (n : ℝ) ^ (-β_low) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg hn_pos.le _)
      have hD2_mul :
          D₂ * (n : ℝ) ^ (2 * α - β_low) * (Real.log n) ^ 6 ≤
            D₂ * (t : ℝ) ^ 2 * (n : ℝ) ^ (-β_low) := by
        calc D₂ * (n : ℝ) ^ (2 * α - β_low) * (Real.log n) ^ 6
            = D₂ * (x ^ 2 * (n : ℝ) ^ (-β_low)) := by
                rw [mul_assoc D₂, ← hx_sq]
          _ ≤ D₂ * ((t : ℝ) ^ 2 * (n : ℝ) ^ (-β_low)) :=
              mul_le_mul_of_nonneg_left ht_sq_mul hD₂.le
          _ = D₂ * (t : ℝ) ^ 2 * (n : ℝ) ^ (-β_low) := by ring
      have hD2_eq : D₂ = D₁ / 2 := by dsimp [D₁, D₂]; ring
      rw [hD2_eq] at hD2_mul
      have hsub : (t : ℝ) * Real.log n - D₁ * (t : ℝ) ^ 2 * (n : ℝ) ^ (-β_low) ≤
          -(D₁ / 2) * (t : ℝ) ^ 2 * (n : ℝ) ^ (-β_low) := by linarith
      calc (t : ℝ) * Real.log n - D₁ * (t : ℝ) ^ 2 * (n : ℝ) ^ (-β_low)
          ≤ -(D₁ / 2) * (t : ℝ) ^ 2 * (n : ℝ) ^ (-β_low) := hsub
        _ ≤ -(D₁ / 2) * (n : ℝ) ^ (2 * α - β_low) * (Real.log n) ^ 6 := by linarith
        _ = -D₂ * (n : ℝ) ^ (2 * α - β_low) * (Real.log n) ^ 6 := by rw [hD2_eq]
    exact hunion.trans (hsum_le.trans (hnt_eq ▸ Real.exp_le_exp.mpr hexp_bound))
  have hcompl : μ.real Ftotᶜ = 1 - μ.real Ftot := by
    have h1 := measureReal_add_measureReal_compl (μ := μ) (Set.toFinite Ftot).measurableSet
    rw [probReal_univ] at h1
    linarith
  have hmono := measureReal_mono (μ := μ) hsub_compl
  linarith

private lemma inhomogeneous_upper_single_subset_bound
    {α β_low C₁ : ℝ} (hα0 : 0 ≤ α) (hβlow : β_low ≤ α) (hC₁ : 0 < C₁)
    {n : ℕ} (hn3 : 3 ≤ n) (hlog4 : 4 ≤ Real.log (n : ℝ))
    (hlogC : 1 ≤ (C₁ / 32) * Real.log (n : ℝ))
    [∀ G : SimpleGraph (Fin n), Fintype G.edgeSet]
    (p : Sym2 (Fin n) → unitInterval)
    {U : Finset (Fin n)} (hU_ge_x : (n : ℝ) ^ α * (Real.log n) ^ 3 ≤ (U.card : ℝ))
    (hp_lo : C₁ / (n : ℝ) ^ β_low ≤ subsetAvgEdgeProb p U) :
    let ε : ℝ := 1 / Real.sqrt (Real.log n)
    let R : ℝ := (C₁ / 32) * (n : ℝ) ^ (2 * α - β_low) * (Real.log n) ^ 5
    (SimpleGraph.inhomogeneousRandomMeasure (Fin n) p).real
        {G : SimpleGraph (Fin n) |
          ((U.card.choose 2 : ℕ) : ℝ) * subsetAvgEdgeProb p U * (1 + ε) ≤
            ((G.edgeFinset ∩ SimpleGraph.inducedPairs U).card : ℝ)} ≤
      Real.exp (-((U.card : ℝ) * Real.log n + R)) := by
  intro ε R
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hsqrt_ge2 : 2 ≤ Real.sqrt (Real.log n) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
    exact Real.sqrt_le_sqrt hlog4
  have hε0 : 0 ≤ ε := by positivity
  have hε_half : ε ≤ 1 / 2 := by
    dsimp [ε]
    exact one_div_le_one_div_of_le (by norm_num) hsqrt_ge2
  have hε_sq : ε ^ 2 = (Real.log n)⁻¹ := by
    dsimp [ε]
    rw [one_div, inv_pow, Real.sq_sqrt hlog_pos.le]
  have hU2 : 2 ≤ U.card := by
    have : 2 ≤ (U.card : ℝ) := by
      have : 2 ≤ (n : ℝ) ^ α * (Real.log n) ^ 3 := by
        have h1 : 1 ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1 hα0
        have h2 : 2 ≤ (Real.log n) ^ 3 :=
          le_trans (by norm_num)
            (pow_le_pow_left₀ (by norm_num) (by linarith : 2 ≤ Real.log n) 3)
        calc (2 : ℝ) = 1 * 2 := (one_mul 2).symm
          _ ≤ (n : ℝ) ^ α * (Real.log n) ^ 3 :=
              mul_le_mul h1 h2 (by norm_num) (Real.rpow_nonneg hn_pos.le _)
      linarith
    exact_mod_cast this
  set μU : ℝ := ∑ e ∈ SimpleGraph.inducedPairs U, (p e : ℝ)
  have hμU_eq : μU = ((U.card.choose 2 : ℕ) : ℝ) * subsetAvgEdgeProb p U :=
    sum_inducedPairs_eq_choose_mul_subsetAvgEdgeProb p hU2
  have hchern := SimpleGraph.inhomogeneousRandomMeasure_real_card_inter_ge_le p
    (S := SimpleGraph.inducedPairs U)
    (fun _ he ↦ (SimpleGraph.mem_inducedPairs_iff.mp he).1) hε0 hε_half
  have hμU_lo : (C₁ / 4) * (U.card : ℝ) ^ 2 * (n : ℝ) ^ (-β_low) ≤ μU := by
    rw [hμU_eq]
    have hch := card_choose_two_ge_quarter_sq hU2
    have hmul := mul_le_mul hch hp_lo (by positivity) (Nat.cast_nonneg _)
    calc (C₁ / 4) * (U.card : ℝ) ^ 2 * (n : ℝ) ^ (-β_low)
        = ((U.card : ℝ) ^ 2 / 4) * (C₁ / (n : ℝ) ^ β_low) := by
          rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv]; ring
      _ ≤ ((U.card.choose 2 : ℕ) : ℝ) * subsetAvgEdgeProb p U := hmul
  have hrate : (U.card : ℝ) * Real.log n + R ≤ (ε ^ 2 / 4) * μU := by
    have h1 : (C₁ / 16) * (U.card : ℝ) ^ 2 * (n : ℝ) ^ (-β_low) * (Real.log n)⁻¹ ≤
        (ε ^ 2 / 4) * μU := by
      rw [hε_sq]
      have := mul_le_mul_of_nonneg_left hμU_lo (by positivity : 0 ≤ (Real.log n)⁻¹ / 4)
      linarith
    have hUx : ((n : ℝ) ^ α * (Real.log n) ^ 3) * (n : ℝ) ^ (-β_low) * (Real.log n)⁻¹ =
        (n : ℝ) ^ (α - β_low) * (Real.log n) ^ 2 := by
      have hpow_a : (n : ℝ) ^ α * (n : ℝ) ^ (-β_low) = (n : ℝ) ^ (α - β_low) := by
        rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
      have hpow_l : (Real.log n) ^ 3 * (Real.log n)⁻¹ = (Real.log n) ^ 2 := by
        rw [show (Real.log n) ^ 3 = (Real.log n) ^ 2 * Real.log n by ring,
          mul_assoc, mul_inv_cancel₀ hlog_pos.ne', mul_one]
      calc (n : ℝ) ^ α * (Real.log n) ^ 3 * (n : ℝ) ^ (-β_low) * (Real.log n)⁻¹
          = ((n : ℝ) ^ α * (n : ℝ) ^ (-β_low)) * ((Real.log n) ^ 3 * (Real.log n)⁻¹) := by ring
        _ = (n : ℝ) ^ (α - β_low) * (Real.log n) ^ 2 := by rw [hpow_a, hpow_l]
    have hpow_ge1 : 1 ≤ (n : ℝ) ^ (α - β_low) := Real.one_le_rpow hn1 (sub_nonneg.mpr hβlow)
    have hlog_step :
        Real.log n ≤ (C₁ / 32) * (U.card : ℝ) * (n : ℝ) ^ (-β_low) * (Real.log n)⁻¹ := by
      have hbase : (Real.log n) ^ 2 ≤
          ((n : ℝ) ^ α * (Real.log n) ^ 3) * (n : ℝ) ^ (-β_low) * (Real.log n)⁻¹ := by
        rw [hUx]
        exact le_mul_of_one_le_left (sq_nonneg _) hpow_ge1
      have hbaseU : (Real.log n) ^ 2 ≤
          (U.card : ℝ) * (n : ℝ) ^ (-β_low) * (Real.log n)⁻¹ :=
        hbase.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hU_ge_x (Real.rpow_nonneg hn_pos.le _)) (by positivity))
      calc Real.log n
          = 1 * Real.log n := (one_mul _).symm
        _ ≤ ((C₁ / 32) * Real.log n) * Real.log n :=
            mul_le_mul_of_nonneg_right hlogC hlog_pos.le
        _ = (C₁ / 32) * (Real.log n) ^ 2 := by ring
        _ ≤ (C₁ / 32) * ((U.card : ℝ) * (n : ℝ) ^ (-β_low) * (Real.log n)⁻¹) :=
            mul_le_mul_of_nonneg_left hbaseU (by positivity)
        _ = (C₁ / 32) * (U.card : ℝ) * (n : ℝ) ^ (-β_low) * (Real.log n)⁻¹ := by ring
    have hR_step :
        R ≤ (C₁ / 32) * (U.card : ℝ) ^ 2 * (n : ℝ) ^ (-β_low) * (Real.log n)⁻¹ := by
      have hx2_eq : ((n : ℝ) ^ α * (Real.log n) ^ 3) ^ 2 * (n : ℝ) ^ (-β_low) * (Real.log n)⁻¹ =
          (n : ℝ) ^ (2 * α - β_low) * (Real.log n) ^ 5 := by
        have h2a : ((n : ℝ) ^ α) ^ 2 * (n : ℝ) ^ (-β_low) = (n : ℝ) ^ (2 * α - β_low) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
          ring_nf
        have h6l : ((Real.log n) ^ 3) ^ 2 * (Real.log n)⁻¹ = (Real.log n) ^ 5 := by
          rw [show ((Real.log n) ^ 3) ^ 2 = (Real.log n) ^ 5 * Real.log n by ring,
            mul_assoc, mul_inv_cancel₀ hlog_pos.ne', mul_one]
        calc ((n : ℝ) ^ α * (Real.log n) ^ 3) ^ 2 * (n : ℝ) ^ (-β_low) * (Real.log n)⁻¹
            = (((n : ℝ) ^ α) ^ 2 * (n : ℝ) ^ (-β_low)) *
                (((Real.log n) ^ 3) ^ 2 * (Real.log n)⁻¹) := by ring
          _ = (n : ℝ) ^ (2 * α - β_low) * (Real.log n) ^ 5 := by rw [h2a, h6l]
      have hx2_le : ((n : ℝ) ^ α * (Real.log n) ^ 3) ^ 2 ≤ (U.card : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hU_ge_x 2
      have hmul_le : ((n : ℝ) ^ α * (Real.log n) ^ 3) ^ 2 * (n : ℝ) ^ (-β_low) * (Real.log n)⁻¹ ≤
          (U.card : ℝ) ^ 2 * (n : ℝ) ^ (-β_low) * (Real.log n)⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hx2_le (Real.rpow_nonneg hn_pos.le _)) (by positivity)
      rw [hx2_eq] at hmul_le
      calc R = (C₁ / 32) * ((n : ℝ) ^ (2 * α - β_low) * (Real.log n) ^ 5) := by
            dsimp [R]; ring
        _ ≤ (C₁ / 32) * ((U.card : ℝ) ^ 2 * (n : ℝ) ^ (-β_low) * (Real.log n)⁻¹) :=
            mul_le_mul_of_nonneg_left hmul_le (by positivity)
        _ = (C₁ / 32) * (U.card : ℝ) ^ 2 * (n : ℝ) ^ (-β_low) * (Real.log n)⁻¹ := by ring
    have hU_mul : (U.card : ℝ) * Real.log n ≤
        (C₁ / 32) * (U.card : ℝ) ^ 2 * (n : ℝ) ^ (-β_low) * (Real.log n)⁻¹ := by
      have := mul_le_mul_of_nonneg_left hlog_step (Nat.cast_nonneg U.card)
      linarith
    linarith
  have hchern' : (SimpleGraph.inhomogeneousRandomMeasure (Fin n) p).real
      {G : SimpleGraph (Fin n) | (1 + ε) * μU ≤
        ((G.edgeFinset ∩ SimpleGraph.inducedPairs U).card : ℝ)} ≤
      Real.exp (-(ε ^ 2 / 4) * μU) := by
    simpa [μU] using hchern
  have hev_eq :
      {G : SimpleGraph (Fin n) |
        ((U.card.choose 2 : ℕ) : ℝ) * subsetAvgEdgeProb p U * (1 + ε) ≤
          ((G.edgeFinset ∩ SimpleGraph.inducedPairs U).card : ℝ)} =
      {G : SimpleGraph (Fin n) | (1 + ε) * μU ≤
        ((G.edgeFinset ∩ SimpleGraph.inducedPairs U).card : ℝ)} := by
    ext G
    simp only [Set.mem_ofPred_eq, hμU_eq, mul_comm]
  rw [hev_eq]
  exact hchern'.trans (Real.exp_le_exp.mpr (by linarith))

private lemma inhomogeneous_chromaticNumber_upper_bound
    {α β_up β_low C₁ C₂ : ℝ}
    (hβup0 : 0 ≤ β_up) (hβ : β_up ≤ β_low) (hβlow : β_low ≤ α)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    let D₃ : ℝ := 4 * (1 + 2 * C₂)
    let D₄ : ℝ := C₁ / 64
    0 < D₃ ∧ 0 < D₄ ∧
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (p : Sym2 (Fin n) → unitInterval),
        (∀ U : Finset (Fin n),
          (n : ℝ) ^ α * (Real.log n) ^ 3 ≤ U.card →
          C₁ / (n : ℝ) ^ β_low ≤ subsetAvgEdgeProb p U ∧
            subsetAvgEdgeProb p U ≤ C₂ / (n : ℝ) ^ β_up) →
        1 - Real.exp (-D₄ * (n : ℝ) ^ (2 * α - β_low) * (Real.log n) ^ 5) ≤
          (SimpleGraph.inhomogeneousRandomMeasure (Fin n) p).real
            {G : SimpleGraph (Fin n) |
              (G.chromaticNumber.toNat : ℝ) ≤
                D₃ * (n : ℝ) ^ max α (1 - β_up) * (Real.log n) ^ 4} := by
  intro D₃ D₄
  have hα0 : 0 ≤ α := hβup0.trans (hβ.trans hβlow)
  have hD₃ : 0 < D₃ := by dsimp [D₃]; positivity
  have hD₄ : 0 < D₄ := by dsimp [D₄]; positivity
  refine ⟨hD₃, hD₄, ?_⟩
  have hev_x : ∀ᶠ n : ℕ in Filter.atTop, 3 ≤ (n : ℝ) ^ α * (Real.log n) ^ 3 := by
    have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    refine ((ht.eventually (Filter.eventually_ge_atTop 2)).and
      (Filter.eventually_ge_atTop 3)).mono fun n ⟨hlog2, hn3⟩ ↦ ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hpow1 : 1 ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1 hα0
    have hlog3 : 3 ≤ (Real.log (n : ℝ)) ^ 3 := by
      change 2 ≤ Real.log (n : ℝ) at hlog2
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hlog2 3)
    calc (3 : ℝ) = 1 * 3 := (one_mul 3).symm
      _ ≤ (n : ℝ) ^ α * (Real.log n) ^ 3 :=
          mul_le_mul hpow1 hlog3 (by norm_num) (by positivity)
  have hev_log1 : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ Real.log (n : ℝ) := by
    have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact ht.eventually (Filter.eventually_ge_atTop 4)
  have hev_log2 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ (C₁ / 32) * Real.log (n : ℝ) := by
    have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    refine (ht.eventually (Filter.eventually_ge_atTop (32 / C₁))).mono fun n hn ↦ ?_
    change 32 / C₁ ≤ Real.log (n : ℝ) at hn
    rw [div_le_iff₀ hC₁] at hn
    linarith
  refine (hev_x.and (hev_log1.and (hev_log2.and (Filter.eventually_ge_atTop 3)))).mono
    fun n ⟨_, hlog4, hlogC, hn3⟩ p hp ↦ ?_
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  set x : ℝ := (n : ℝ) ^ α * (Real.log n) ^ 3
  set T : ℕ := Nat.floor x
  have hT_le_x : (T : ℝ) ≤ x := Nat.floor_le (by positivity)
  set ε : ℝ := 1 / Real.sqrt (Real.log n)
  have hsqrt_ge2 : 2 ≤ Real.sqrt (Real.log n) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
    exact Real.sqrt_le_sqrt hlog4
  have hε0 : 0 ≤ ε := by positivity
  have hε_half : ε ≤ 1 / 2 := by
    dsimp [ε]
    exact one_div_le_one_div_of_le (by norm_num) hsqrt_ge2
  let μ := SimpleGraph.inhomogeneousRandomMeasure (Fin n) p
  let thresh : Finset (Fin n) → ℝ := fun U ↦
    ((U.card.choose 2 : ℕ) : ℝ) * (C₂ / (n : ℝ) ^ β_up) * (1 + ε)
  let badSet : Finset (Fin n) → Set (SimpleGraph (Fin n)) := fun U ↦
    {G : SimpleGraph (Fin n) |
      thresh U ≤ ((G.edgeFinset ∩ SimpleGraph.inducedPairs U).card : ℝ)}
  let Ebad : Set (SimpleGraph (Fin n)) :=
    ⋃ U ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun U ↦ T < U.card), badSet U
  have hEbad_compl : Ebadᶜ ⊆
      {G : SimpleGraph (Fin n) |
        (G.chromaticNumber.toNat : ℝ) ≤
          D₃ * (n : ℝ) ^ max α (1 - β_up) * (Real.log n) ^ 4} := by
    intro G hG
    simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and,
      Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and, Ebad] at hG
    have hmad_ind : ∀ U : Finset (Fin n), T < U.card →
        G.inducedAverageDegree U ≤ 2 * C₂ * (n : ℝ) ^ (1 - β_up) := by
      intro U hTU
      have hnot : ¬ thresh U ≤ ((G.edgeFinset ∩ SimpleGraph.inducedPairs U).card : ℝ) :=
        hG U hTU
      have hlt := not_le.mp hnot
      have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [SimpleGraph.inducedAverageDegree_eq_two_mul_card_inter_inducedPairs_div,
        div_le_iff₀ hU_pos]
      have h2ch : 2 * ((U.card.choose 2 : ℕ) : ℝ) ≤ (U.card : ℝ) * (n : ℝ) := by
        have hch2 : 2 * U.card.choose 2 = U.card * (U.card - 1) := by
          rw [Nat.choose_two_right]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self U.card).two_dvd
        have hch2r : 2 * ((U.card.choose 2 : ℕ) : ℝ) ≤ (U.card : ℝ) ^ 2 := by
          have : 2 * U.card.choose 2 ≤ U.card ^ 2 := by nlinarith [Nat.sub_le U.card 1]
          exact_mod_cast this
        have hUn : (U.card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show U.card ≤ n by simpa using Finset.card_le_univ U)
        nlinarith
      calc 2 * ((G.edgeFinset ∩ SimpleGraph.inducedPairs U).card : ℝ)
          ≤ 2 * thresh U := by linarith
        _ = (2 * ((U.card.choose 2 : ℕ) : ℝ)) * (C₂ / (n : ℝ) ^ β_up) * (1 + ε) := by
            dsimp [thresh]; ring
        _ ≤ ((U.card : ℝ) * (n : ℝ)) * (C₂ / (n : ℝ) ^ β_up) * 2 := by
            have h1e : 1 + ε ≤ 2 := by linarith
            exact mul_le_mul (mul_le_mul_of_nonneg_right h2ch (by positivity)) h1e
              (by positivity) (by positivity)
        _ = 2 * C₂ * ((n : ℝ) * ((n : ℝ) ^ β_up)⁻¹) * (U.card : ℝ) := by
            rw [div_eq_mul_inv]; ring
        _ = 2 * C₂ * (n : ℝ) ^ (1 - β_up) * (U.card : ℝ) := by
            rw [rpow_one_sub_eq_mul_inv hn_pos]
    have hmad_le : G.maxAverageDegree ≤
        (1 + 2 * C₂) * (n : ℝ) ^ max α (1 - β_up) * (Real.log n) ^ 3 := by
      have h1 := SimpleGraph.maxAverageDegree_le_max_of_inducedAverageDegree_le G T
        (2 * C₂ * (n : ℝ) ^ (1 - β_up)) hmad_ind
      have hlog1 : 1 ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith)
      have hpow1 : 1 ≤ (n : ℝ) ^ max α (1 - β_up) :=
        Real.one_le_rpow hn1 (le_max_of_le_left hα0)
      have hprod1 : 1 ≤ (n : ℝ) ^ max α (1 - β_up) * (Real.log n) ^ 3 :=
        mul_le_mul hpow1 hlog1 zero_le_one (Real.rpow_nonneg hn_pos.le _) |>.trans_eq' (one_mul 1)
      have hpart1 : (T : ℝ) ≤ (1 + 2 * C₂) * (n : ℝ) ^ max α (1 - β_up) * (Real.log n) ^ 3 := by
        calc (T : ℝ) ≤ (n : ℝ) ^ α * (Real.log n) ^ 3 := hT_le_x
          _ ≤ (n : ℝ) ^ max α (1 - β_up) * (Real.log n) ^ 3 :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left _ _))
                (pow_nonneg hlog_pos.le 3)
          _ ≤ (1 + 2 * C₂) * (n : ℝ) ^ max α (1 - β_up) * (Real.log n) ^ 3 := by
              nlinarith
      have hpart2 : 2 * C₂ * (n : ℝ) ^ (1 - β_up) ≤
          (1 + 2 * C₂) * (n : ℝ) ^ max α (1 - β_up) * (Real.log n) ^ 3 := by
        calc 2 * C₂ * (n : ℝ) ^ (1 - β_up)
            ≤ (1 + 2 * C₂) * (n : ℝ) ^ max α (1 - β_up) * 1 := by
              have hrp : (n : ℝ) ^ (1 - β_up) ≤ (n : ℝ) ^ max α (1 - β_up) :=
                Real.rpow_le_rpow_of_exponent_le hn1 (le_max_right _ _)
              nlinarith [Real.rpow_nonneg hn_pos.le (1 - β_up)]
          _ ≤ (1 + 2 * C₂) * (n : ℝ) ^ max α (1 - β_up) * (Real.log n) ^ 3 := by gcongr
      exact h1.trans (max_le hpart1 hpart2)
    set M : ℝ := max 1 G.maxAverageDegree
    have hM1 : 1 ≤ M := le_max_left 1 G.maxAverageDegree
    have hM_pos : 0 < M := by positivity
    have hM_le_n : M ≤ (n : ℝ) := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have htop : G.maxAverageDegree ≤ (n : ℝ) - 1 := by
        have h := (SimpleGraph.maxAverageDegree_mono (le_top : G ≤ ⊤)).trans
          (SimpleGraph.maxAverageDegree_top (V := Fin n)).le
        simpa [Fintype.card_fin] using h
      exact max_le hn1 (by linarith)
    have hM_le : M ≤ (1 + 2 * C₂) * (n : ℝ) ^ max α (1 - β_up) * (Real.log n) ^ 3 := by
      refine max_le ?_ hmad_le
      have hpow1 : 1 ≤ (n : ℝ) ^ max α (1 - β_up) :=
        Real.one_le_rpow hn1 (le_max_of_le_left hα0)
      have hlog1 : 1 ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith)
      have hprod1 : 1 ≤ (n : ℝ) ^ max α (1 - β_up) * (Real.log n) ^ 3 :=
        mul_le_mul hpow1 hlog1 zero_le_one (Real.rpow_nonneg hn_pos.le _) |>.trans_eq' (one_mul 1)
      nlinarith
    have hlog_div : Real.log ((n : ℝ) * Real.exp 1 / M) ≤ 2 * Real.log n := by
      have hdiv_le : (n : ℝ) * Real.exp 1 / M ≤ (n : ℝ) * Real.exp 1 :=
        div_le_self (by positivity) hM1
      calc Real.log ((n : ℝ) * Real.exp 1 / M)
          ≤ Real.log ((n : ℝ) * Real.exp 1) := Real.log_le_log (by positivity) hdiv_le
        _ = Real.log n + 1 := by rw [Real.log_mul hn_pos.ne' (Real.exp_ne_zero 1), Real.log_exp]
        _ ≤ 2 * Real.log n := by linarith
    have hlog_div_nn : 0 ≤ Real.log ((n : ℝ) * Real.exp 1 / M) := by
      refine Real.log_nonneg ?_
      rw [one_le_div hM_pos]
      nlinarith [Real.one_le_exp zero_le_one]
    have hchi := SimpleGraph.chromaticNumber_le_two_mul_maxAverageDegree_mul_log G
    simp only [Fintype.card_fin] at hchi
    calc (G.chromaticNumber.toNat : ℝ)
        ≤ 2 * M * Real.log ((n : ℝ) * Real.exp 1 / M) := hchi
      _ ≤ 2 * ((1 + 2 * C₂) * (n : ℝ) ^ max α (1 - β_up) * (Real.log n) ^ 3) *
            (2 * Real.log n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM_le (by norm_num)) hlog_div hlog_div_nn
            (by positivity)
      _ = D₃ * (n : ℝ) ^ max α (1 - β_up) * (Real.log n) ^ 4 := by dsimp [D₃]; ring
  let R : ℝ := (C₁ / 32) * (n : ℝ) ^ (2 * α - β_low) * (Real.log n) ^ 5
  have hsingle : ∀ U : Finset (Fin n), T < U.card →
      μ.real (badSet U) ≤ Real.exp (-((U.card : ℝ) * Real.log n + R)) := by
    intro U hTU
    have hU_ge_x : x ≤ (U.card : ℝ) := by
      have hT1 : (T : ℝ) + 1 ≤ (U.card : ℝ) := by exact_mod_cast hTU
      linarith [Nat.lt_floor_add_one x]
    obtain ⟨hp_lo, hp_hi⟩ := hp U hU_ge_x
    have hsub_ev : badSet U ⊆
        {G : SimpleGraph (Fin n) |
          ((U.card.choose 2 : ℕ) : ℝ) * subsetAvgEdgeProb p U * (1 + ε) ≤
            ((G.edgeFinset ∩ SimpleGraph.inducedPairs U).card : ℝ)} := by
      intro G hG
      simp only [Set.mem_ofPred_eq, badSet, thresh] at hG ⊢
      have hmul : ((U.card.choose 2 : ℕ) : ℝ) * subsetAvgEdgeProb p U * (1 + ε) ≤ thresh U := by
        dsimp [thresh]
        have := mul_le_mul_of_nonneg_left hp_hi (Nat.cast_nonneg (U.card.choose 2))
        nlinarith
      exact hmul.trans hG
    have haux := @inhomogeneous_upper_single_subset_bound α β_low C₁ hα0 hβlow hC₁ n hn3 hlog4
      hlogC (fun G ↦ inferInstance) p U hU_ge_x hp_lo
    exact (measureReal_mono hsub_ev).trans haux
  have hEbad_le : μ.real Ebad ≤
      Real.exp (-D₄ * (n : ℝ) ^ (2 * α - β_low) * (Real.log n) ^ 5) := by
    have hsplit : Ebad =
        ⋃ l ∈ Finset.Icc (T + 1) n,
          ⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard l, badSet U := by
      ext G
      simp only [Ebad, Set.mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_powerset,
        Finset.subset_univ, true_and, Finset.mem_Icc, Finset.mem_powersetCard]
      constructor
      · rintro ⟨U, hTU, hGU⟩
        have hUn : U.card ≤ n := by
          have : U.card ≤ Fintype.card (Fin n) := Finset.card_le_univ U
          simpa using this
        exact ⟨U.card, ⟨by omega, hUn⟩, U, rfl, hGU⟩
      · rintro ⟨l, ⟨hl1, _⟩, U, rfl, hGU⟩
        exact ⟨U, by omega, hGU⟩
    rw [hsplit]
    have h1 := measureReal_biUnion_finset_le (μ := μ) (Finset.Icc (T + 1) n)
      (fun l ↦ ⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard l, badSet U)
    have hlevel : ∀ l ∈ Finset.Icc (T + 1) n,
        μ.real (⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard l, badSet U) ≤
          Real.exp (-R) := by
      intro l hl
      have hTl : T < l := by have := (Finset.mem_Icc.mp hl).1; omega
      calc μ.real (⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard l, badSet U)
          ≤ ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard l, μ.real (badSet U) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _U ∈ (Finset.univ : Finset (Fin n)).powersetCard l,
              Real.exp (-((l : ℝ) * Real.log n + R)) := by
            refine Finset.sum_le_sum fun U hU ↦ ?_
            have hUl : U.card = l := (Finset.mem_powersetCard.mp hU).2
            simpa [hUl] using hsingle U (hUl.symm ▸ hTl)
        _ = ((n.choose l : ℕ) : ℝ) * Real.exp (-((l : ℝ) * Real.log n + R)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ l * Real.exp (-((l : ℝ) * Real.log n + R)) := by
            gcongr
            exact_mod_cast Nat.choose_le_pow n l
        _ = Real.exp (-R) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, ← Real.exp_add]
            congr 1; ring
    have hcard_Icc : ((Finset.Icc (T + 1) n).card : ℝ) ≤ (n : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (show n + 1 - (T + 1) ≤ n by omega)
    calc μ.real (⋃ l ∈ Finset.Icc (T + 1) n,
            ⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard l, badSet U)
        ≤ ∑ l ∈ Finset.Icc (T + 1) n,
            μ.real (⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard l, badSet U) := h1
      _ ≤ ∑ _l ∈ Finset.Icc (T + 1) n, Real.exp (-R) := Finset.sum_le_sum hlevel
      _ = ((Finset.Icc (T + 1) n).card : ℝ) * Real.exp (-R) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * Real.exp (-R) :=
          mul_le_mul_of_nonneg_right hcard_Icc (Real.exp_nonneg _)
      _ = Real.exp (Real.log n - R) := by
          conv_lhs => arg 1; rw [← Real.exp_log hn_pos]
          rw [← Real.exp_add]
          ring_nf
      _ ≤ Real.exp (-D₄ * (n : ℝ) ^ (2 * α - β_low) * (Real.log n) ^ 5) := by
          refine Real.exp_le_exp.mpr ?_
          have hR_eq : R = 2 * (D₄ * (n : ℝ) ^ (2 * α - β_low) * (Real.log n) ^ 5) := by
            dsimp [R, D₄]; ring
          have hlog_le_D4 : Real.log n ≤ D₄ * (n : ℝ) ^ (2 * α - β_low) * (Real.log n) ^ 5 := by
            have hpow_ge1 : 1 ≤ (n : ℝ) ^ (2 * α - β_low) :=
              Real.one_le_rpow hn1 (by linarith)
            have hstep : Real.log n ≤ (C₁ / 32) * (Real.log n) ^ 2 := by
              have h1 := mul_le_mul_of_nonneg_right hlogC hlog_pos.le
              linarith
            have h2 : (C₁ / 32) * (Real.log n) ^ 2 ≤
                D₄ * (n : ℝ) ^ (2 * α - β_low) * (Real.log n) ^ 5 := by
              have hle : (Real.log n) ^ 2 ≤ (Real.log n) ^ 5 := by
                exact pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 5)
              have h4 : 2 * (Real.log n) ^ 2 ≤ (Real.log n) ^ 5 := by
                have h3 : 4 ≤ Real.log n := hlog4
                have hsq_pos : 0 ≤ (Real.log n) ^ 2 := sq_nonneg _
                nlinarith [show (Real.log n) ^ 5 = (Real.log n) ^ 2 * (Real.log n) ^ 3 by ring,
                  show 4 ≤ (Real.log n) ^ 3 by
                    exact le_trans (by norm_num)
                      (pow_le_pow_left₀ (by norm_num) h3 3)]
              calc (C₁ / 32) * (Real.log n) ^ 2
                  = D₄ * (2 * (Real.log n) ^ 2) := by dsimp [D₄]; ring
                _ ≤ D₄ * (Real.log n) ^ 5 := mul_le_mul_of_nonneg_left h4 hD₄.le
                _ ≤ D₄ * ((n : ℝ) ^ (2 * α - β_low) * (Real.log n) ^ 5) :=
                    mul_le_mul_of_nonneg_left
                      (le_mul_of_one_le_left (pow_nonneg hlog_pos.le 5) hpow_ge1) hD₄.le
                _ = D₄ * (n : ℝ) ^ (2 * α - β_low) * (Real.log n) ^ 5 := by ring
            exact hstep.trans h2
          linarith
  have hcompl : μ.real Ebadᶜ = 1 - μ.real Ebad := by
    have h1 := measureReal_add_measureReal_compl (μ := μ) (Set.toFinite Ebad).measurableSet
    rw [probReal_univ] at h1
    linarith
  have hmono := measureReal_mono (μ := μ) hEbad_compl
  linarith

/-- **Theorem 2** (`\label{thm_col}`): chromatic number bounds for inhomogeneous random graphs
in terms of subset-averaged edge probabilities. -/
theorem inhomogeneous_chromaticNumber_bounds
    {α β_up β_low C₁ C₂ : ℝ}
    (hβup0 : 0 ≤ β_up) (hβ : β_up ≤ β_low) (hβlow : β_low ≤ α)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ D₂ > (0 : ℝ), ∃ D₃ > (0 : ℝ), ∃ D₄ > (0 : ℝ),
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ (p : Sym2 (Fin n) → unitInterval),
          (∀ U : Finset (Fin n),
            (n : ℝ) ^ α * (Real.log n) ^ 3 ≤ U.card →
            C₁ / (n : ℝ) ^ β_low ≤ subsetAvgEdgeProb p U ∧
              subsetAvgEdgeProb p U ≤ C₂ / (n : ℝ) ^ β_up) →
          (1 - Real.exp (-D₂ * (n : ℝ) ^ (2 * α - β_low) * (Real.log n) ^ 6) ≤
            (SimpleGraph.inhomogeneousRandomMeasure (Fin n) p).real
              {G : SimpleGraph (Fin n) |
                (n : ℝ) ^ (1 - α) / (Real.log n) ^ 3 ≤ (G.chromaticNumber.toNat : ℝ)}) ∧
          (1 - Real.exp (-D₄ * (n : ℝ) ^ (2 * α - β_low) * (Real.log n) ^ 5) ≤
            (SimpleGraph.inhomogeneousRandomMeasure (Fin n) p).real
              {G : SimpleGraph (Fin n) |
                (G.chromaticNumber.toNat : ℝ) ≤
                  D₃ * (n : ℝ) ^ max α (1 - β_up) * (Real.log n) ^ 4}) := by
  obtain ⟨_, hD₂, hlow⟩ :=
    inhomogeneous_chromaticNumber_lower_bound hβup0 hβ hβlow hC₁
  obtain ⟨hD₃, hD₄, hup⟩ :=
    inhomogeneous_chromaticNumber_upper_bound hβup0 hβ hβlow hC₁ hC₂
  refine ⟨C₁ / 8, hD₂, 4 * (1 + 2 * C₂), hD₃, C₁ / 64, hD₄,
    (hlow.and hup).mono fun n ⟨hl, hu⟩ p hp ↦ ⟨hl p hp, hu p hp⟩⟩

end TheoremTwo

end Papers.arxiv_2301_05385

