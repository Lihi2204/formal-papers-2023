module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenglin Fan, Ping Li, Hanyu Peng, "Faster
   Algorithms for Generalized Mean Densest Subgraph Problem", arXiv:2310.11377,
   https://arxiv.org/abs/2310.11377. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11377.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Properties of Optimal Generalized Mean Densest Subgraphs

This module formalizes Section 3 (`main.tex:318-423`) of Chenglin Fan, Ping Li, and Hanyu Peng,
*"Faster Algorithms for Generalized Mean Densest Subgraph Problem"* (`arXiv:2310.11377`), together
with the convexity and monotonicity properties of `lossValue` for `p ≥ 1` used in Section 4.2
(`main.tex:565, 583`).

## Main results

- `lemma_p_eq_one` (Lemma 3.1, `main.tex:323-335`): for an optimal `p = 1`
  densest subgraph `T`, `d_u(T) ≥ f(T) / 2` for all `u ∈ T`.
- `lemma_p_pos` (Lemma 3.3, `main.tex:347-360`, with the repaired hypothesis
  `T = argmax f_p`): for `p > 0` and an optimal `f_p`-maximizer `T`, `Δ_v(T) ≥ f_p(T)` for all
  `v ∈ T`.
- `counterexample_lemma_p_pos_literal`: explicit 6-vertex counterexample at `p = 4` showing that
  the literal wording `T = argmax f(S)` in `main.tex:348` (omitting the subscript `p`) fails.
- `fact_property` (Fact 3.4, `main.tex:366-370`): for `0 < p ≤ 1`,
  `f_p(S) ≤ f(S)`.
- `lemma_delta` (Lemma 3.5, `main.tex:373-395`): for `0 < p ≤ 1` and a
  minimum-degree vertex `v` of `S`, `Δ_v(S) ≤ 2 * d_v(S)^p` (generalizing beyond optimal `T`).
- `lemma_bound` (Lemma 3.6, `main.tex:399-420`): for `0 < p ≤ 1` and an
  optimal `f_p`-maximizer `T`, `d_v(T)^p ≥ f_p(T) / 2` for all `v ∈ T`.
- `rpow_sub_pred_rpow_bounds`, `lossValue_mono_subset`, `sum_lossValue_le`: convexity, subset
  monotonicity, and aggregate loss bounds for `p ≥ 1` (`main.tex:565, 583`).
-/

public section

namespace Papers.arxiv_2310_11377

variable {V : Type*}

section Section3Lemmas

variable {G : SimpleGraph V} {p : ℝ} {S T : Finset V}

/-- Lemma 3.3 (`\label{lem:p>0}`, `main.tex:347-360`, repaired to `T = argmax f_p`):
for `p > 0` and an optimal `p`-th-power densest subgraph `T`, every vertex `v ∈ T` satisfies
`Δ_v(T) ≥ f_p(T)`. -/
theorem lemma_p_pos {p : ℝ} (hp : 0 < p) (hT : IsOptimalPPowerSubgraph G p T)
    {v : V} (hv : v ∈ T) :
    pPowerDensity G p T ≤ lossValue G p T v := by
  classical
  by_cases hcard : 1 < T.card
  · have hopt : pPowerDensity G p (T.erase v) ≤ pPowerDensity G p T := hT.le (T.erase v)
    rw [pPowerDensity_erase hv hcard] at hopt
    have hpos : (0 : ℝ) < (T.card : ℝ) - 1 := by
      have h1 : (1 : ℝ) < (T.card : ℝ) := by exact_mod_cast hcard
      linarith
    have hmul := (div_le_iff₀ hpos).mp hopt
    linarith
  · have hle : T.card ≤ 1 := Nat.le_of_not_lt hcard
    have hge : 1 ≤ T.card := Finset.one_le_card.mpr ⟨v, hv⟩
    have heq : T.card = 1 := le_antisymm hle hge
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp heq
    rw [hw]
    rw [pPowerDensity_singleton G hp w]
    exact lossValue_nonneg hp G {w} v

/-- Lemma 3.1 (`\label{lem:p=1}`, `main.tex:323-335`):
for a standard (`p = 1`) densest subgraph `T`, every vertex `u ∈ T` satisfies
`d_u(T) ≥ f(T) / 2`. -/
theorem lemma_p_eq_one (hT : IsOptimalPPowerSubgraph G 1 T) {u : V} (hu : u ∈ T) :
    pPowerDensity G 1 T / 2 ≤ (inducedDegree G T u : ℝ) := by
  have h := lemma_p_pos zero_lt_one hT hu
  rw [lossValue_one] at h
  linarith

/-- Fact 3.4 (`\label{lem:property}`, `main.tex:366-370`), general form:
for `0 < p ≤ 1` and any finite vertex subset `S`, `f_p(S) ≤ f_1(S)`. -/
theorem pPowerDensity_le_density {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (G : SimpleGraph V) (S : Finset V) :
    pPowerDensity G p S ≤ pPowerDensity G 1 S := by
  rw [pPowerDensity_eq_sum_div, pPowerDensity_eq_sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun v _ ↦ ?_
  by_cases hd : inducedDegree G S v = 0
  · simp [hd, Real.zero_rpow (ne_of_gt hp0)]
  · have h1 : (1 : ℝ) ≤ (inducedDegree G S v : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hd
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 hp1

/-- Fact 3.4 (`\label{lem:property}`, `main.tex:366-370`):
for `0 < p ≤ 1` and `f_p(S) = Z^p`, we have `Z^p = f_p(S) ≤ f(S)` (generalizing the paper's
hypotheses `|S| ≥ 1` and `Z > 0`). -/
theorem fact_property {p Z : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hZ : pPowerDensity G p S = Z ^ p) :
    Z ^ p ≤ pPowerDensity G 1 S := by
  rw [← hZ]
  exact pPowerDensity_le_density hp0 hp1 G S

/-- Elementary concavity inequality for `0 < p ≤ 1` and `x ≥ 1`:
`x^p - (x - 1)^p ≤ x^(p - 1)`. -/
theorem rpow_sub_pred_rpow_le_of_le_one {x p : ℝ} (hx : 1 ≤ x) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    x ^ p - (x - 1) ^ p ≤ x ^ (p - 1) := by
  rcases eq_or_lt_of_le hx with rfl | hx1
  · simp [Real.zero_rpow (ne_of_gt hp0)]
  · have hxpos : 0 < x := by linarith
    have ht0 : 0 < (x - 1) / x := div_pos (by linarith) hxpos
    have ht1 : (x - 1) / x ≤ 1 := (div_le_one hxpos).mpr (by linarith)
    have hpow : ((x - 1) / x) ^ (1 : ℝ) ≤ ((x - 1) / x) ^ p :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hp1
    rw [Real.rpow_one] at hpow
    have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hxpos p
    have hmul : x ^ p * ((x - 1) / x) ≤ x ^ p * ((x - 1) / x) ^ p :=
      mul_le_mul_of_nonneg_left hpow (le_of_lt hxp)
    have hrhs : x ^ p * ((x - 1) / x) ^ p = (x - 1) ^ p := by
      rw [← Real.mul_rpow (le_of_lt hxpos) (le_of_lt ht0),
        mul_div_cancel₀ _ (ne_of_gt hxpos)]
    have hlhs : x ^ p * ((x - 1) / x) = x ^ p - x ^ (p - 1) := by
      rw [Real.rpow_sub_one (ne_of_gt hxpos) p]
      field_simp [ne_of_gt hxpos]
    linarith

/-- Lemma 3.5 (`\label{lem:delta}`, `main.tex:373-395`), generalizing to arbitrary finite subsets
`S` (optimality of `S` is not needed): if `0 < p ≤ 1` and `v` has minimum induced degree among
all vertices in `S`, then `Δ_v(S) ≤ 2 * d_v(S)^p`. -/
theorem lemma_delta {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {v : V} (hmin : ∀ u ∈ S, inducedDegree G S v ≤ inducedDegree G S u) :
    lossValue G p S v ≤ 2 * (inducedDegree G S v : ℝ) ^ p := by
  rw [lossValue_eq_add_sum]
  by_cases hdv : inducedDegree G S v = 0
  · have hemp : inducedNeighbors G S v = ∅ :=
      Finset.card_eq_zero.mp (by rwa [← inducedDegree_eq_card_inducedNeighbors])
    simp [hdv, hemp, Real.zero_rpow (ne_of_gt hp0)]
  · have hdv_pos : 0 < inducedDegree G S v := Nat.pos_of_ne_zero hdv
    have hdv_real : (0 : ℝ) < (inducedDegree G S v : ℝ) := by exact_mod_cast hdv_pos
    have hsum :
        ∑ u ∈ inducedNeighbors G S v,
            ((inducedDegree G S u : ℝ) ^ p - ((inducedDegree G S u : ℝ) - 1) ^ p) ≤
          ∑ _u ∈ inducedNeighbors G S v, (inducedDegree G S v : ℝ) ^ (p - 1) := by
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have huS : u ∈ S := inducedNeighbors_subset hu
      have hdu_ge_one : (1 : ℝ) ≤ (inducedDegree G S u : ℝ) := by
        exact_mod_cast inducedDegree_pos_of_mem_inducedNeighbors hu
      have hdv_le_du : (inducedDegree G S v : ℝ) ≤ (inducedDegree G S u : ℝ) := by
        exact_mod_cast hmin u huS
      calc
        (inducedDegree G S u : ℝ) ^ p - ((inducedDegree G S u : ℝ) - 1) ^ p
            ≤ (inducedDegree G S u : ℝ) ^ (p - 1) :=
          rpow_sub_pred_rpow_le_of_le_one hdu_ge_one hp0 hp1
        _ ≤ (inducedDegree G S v : ℝ) ^ (p - 1) :=
          Real.rpow_le_rpow_of_nonpos hdv_real hdv_le_du (by linarith)
    have hconst :
        ∑ _u ∈ inducedNeighbors G S v, (inducedDegree G S v : ℝ) ^ (p - 1) =
          (inducedDegree G S v : ℝ) ^ p := by
      rw [Finset.sum_const, nsmul_eq_mul, ← inducedDegree_eq_card_inducedNeighbors,
        Real.rpow_sub_one (ne_of_gt hdv_real) p,
        mul_div_cancel₀ _ (ne_of_gt hdv_real)]
    linarith

/-- Lemma 3.6 (`\label{lem:bound}`, `main.tex:399-420`):
for `0 < p ≤ 1` and an optimal `p`-th-power densest subgraph `T`, every vertex `v ∈ T` satisfies
`d_v(T)^p ≥ f_p(T) / 2`. -/
theorem lemma_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hT : IsOptimalPPowerSubgraph G p T) {v : V} (hv : v ∈ T) :
    pPowerDensity G p T / 2 ≤ (inducedDegree G T v : ℝ) ^ p := by
  obtain ⟨u, huT, hmin⟩ := Finset.exists_min_image T (inducedDegree G T) ⟨v, hv⟩
  have h1 : pPowerDensity G p T ≤ lossValue G p T u := lemma_p_pos hp0 hT huT
  have h2 : lossValue G p T u ≤ 2 * (inducedDegree G T u : ℝ) ^ p :=
    lemma_delta hp0 hp1 hmin
  have h3 : (inducedDegree G T u : ℝ) ^ p ≤ (inducedDegree G T v : ℝ) ^ p :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmin v hv) (le_of_lt hp0)
  linarith

end Section3Lemmas

section CounterexampleLemma33

/-- Six-vertex unicyclic graph `C_4` (`0-1-2-3-0`) with two pendant leaves (`4-0` and `5-0`),
used to witness that the literal `f_1`-maximizer wording of Lemma 3.3 (`main.tex:348`) fails
for `p = 4`. -/
def lemmaPPosCounterexampleGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 4 ∨ v = 5)) ∨
    (u = 1 ∧ (v = 0 ∨ v = 2)) ∨
    (u = 2 ∧ (v = 1 ∨ v = 3)) ∨
    (u = 3 ∧ (v = 2 ∨ v = 0)) ∨
    (u = 4 ∧ v = 0) ∨
    (u = 5 ∧ v = 0)
  symm := ⟨fun u v ↦ by fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

private local instance instDecidableRelCounterexampleAdj :
    DecidableRel lemmaPPosCounterexampleGraph.Adj := fun u v ↦ by
  unfold lemmaPPosCounterexampleGraph
  dsimp only
  infer_instance

private lemma counterexample_sum_deg_le :
    ∀ S : Finset (Fin 6),
      ∑ v ∈ S, (S.filter (lemmaPPosCounterexampleGraph.Adj v)).card ≤ 2 * S.card := by
  decide

private lemma counterexample_deg_univ :
    ∀ v : Fin 6, inducedDegree lemmaPPosCounterexampleGraph Finset.univ v =
      match v with
      | ⟨0, _⟩ => 4
      | ⟨1, _⟩ => 2
      | ⟨2, _⟩ => 2
      | ⟨3, _⟩ => 2
      | ⟨4, _⟩ => 1
      | ⟨5, _⟩ => 1 := by
  intro v
  rw [inducedDegree_eq_card_filter (Finset.mem_univ v)]
  fin_cases v <;> decide

/-- Disproof of the literal `f_1`-maximizer wording of Lemma 3.3 (`main.tex:348`):
on the 6-vertex unicyclic graph `lemmaPPosCounterexampleGraph` with `p = 4`, `T = Finset.univ`
maximizes `f_1` (`f_1(T) = 2`), yet vertex `2 ∈ T` satisfies
`Δ_2(T) = 46 < 51 = f_4(T)`. -/
theorem counterexample_lemma_p_pos_literal :
    ∃ (G : SimpleGraph (Fin 6)) (p : ℝ) (T : Finset (Fin 6)) (v : Fin 6),
      0 < p ∧ IsOptimalPPowerSubgraph G 1 T ∧ v ∈ T ∧
        lossValue G p T v < pPowerDensity G p T := by
  refine ⟨lemmaPPosCounterexampleGraph, 4, Finset.univ, 2, by norm_num, ?_,
    Finset.mem_univ 2, ?_⟩
  · rw [isOptimalPPowerSubgraph_iff]
    intro S
    have hT : pPowerDensity lemmaPPosCounterexampleGraph 1 Finset.univ = 2 := by
      rw [pPowerDensity_eq_sum_div]
      have hsum :
          ∑ v ∈ (Finset.univ : Finset (Fin 6)),
            (inducedDegree lemmaPPosCounterexampleGraph Finset.univ v : ℝ) ^ (1 : ℝ) = 12 := by
        simp only [Real.rpow_one, Fin.sum_univ_six, counterexample_deg_univ]
        norm_num
      rw [hsum]
      norm_num
    rw [hT, pPowerDensity_eq_sum_div]
    by_cases hS : S.card = 0
    · simp [hS]
    · have hcard : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS
      rw [div_le_iff₀ hcard]
      have hbound :
          (∑ v ∈ S, ((S.filter (lemmaPPosCounterexampleGraph.Adj v)).card : ℝ)) ≤
            2 * (S.card : ℝ) := by
        exact_mod_cast counterexample_sum_deg_le S
      have hcongr :
          ∑ v ∈ S, (inducedDegree lemmaPPosCounterexampleGraph S v : ℝ) ^ (1 : ℝ) =
            ∑ v ∈ S, ((S.filter (lemmaPPosCounterexampleGraph.Adj v)).card : ℝ) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [Real.rpow_one, inducedDegree_eq_card_filter hv]
      linarith
  · have hfp : pPowerDensity lemmaPPosCounterexampleGraph 4 Finset.univ = 51 := by
      rw [pPowerDensity_eq_sum_div]
      have hsum :
          ∑ v ∈ (Finset.univ : Finset (Fin 6)),
            (inducedDegree lemmaPPosCounterexampleGraph Finset.univ v : ℝ) ^ (4 : ℝ) = 306 := by
        simp only [Fin.sum_univ_six, counterexample_deg_univ]
        norm_num
      rw [hsum]
      norm_num
    have hneigh : inducedNeighbors lemmaPPosCounterexampleGraph Finset.univ 2 = {1, 3} := by
      rw [inducedNeighbors_eq_filter (Finset.mem_univ 2)]
      decide
    have hloss : lossValue lemmaPPosCounterexampleGraph 4 Finset.univ 2 = 46 := by
      rw [lossValue_eq_add_sum, hneigh, Finset.sum_pair (by decide : (1 : Fin 6) ≠ 3)]
      simp only [counterexample_deg_univ]
      norm_num
    linarith

end CounterexampleLemma33

section ConvexityAndMonotonicity

variable {G : SimpleGraph V} {S T : Finset V}

/-- Convexity / mean-value bounds for `p ≥ 1` and `x ≥ 1` (`main.tex:583`, Veldt et al. 2021):
`p * (x - 1)^(p - 1) ≤ x^p - (x - 1)^p ≤ p * x^(p - 1)`. -/
theorem rpow_sub_pred_rpow_bounds {x p : ℝ} (hx : 1 ≤ x) (hp : 1 ≤ p) :
    p * (x - 1) ^ (p - 1) ≤ x ^ p - (x - 1) ^ p ∧
      x ^ p - (x - 1) ^ p ≤ p * x ^ (p - 1) := by
  have hp0 : 0 ≤ p := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Icc (x - 1) x) :=
    (Real.continuous_rpow_const hp0).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo (x - 1) x,
      HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t := fun t ht ↦ by
    have htpos : 0 < t := by linarith [ht.1]
    exact Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt htpos))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
    (fun t ↦ p * t ^ (p - 1)) (by linarith : x - 1 < x) hcont hderiv
  have hdiff : x ^ p - (x - 1) ^ p = p * c ^ (p - 1) := by
    have hdenom : x - (x - 1) = 1 := by ring
    rw [hdenom, div_one] at hslope
    exact hslope.symm
  rw [hdiff]
  have hp1 : 0 ≤ p - 1 := by linarith
  have h1 : (x - 1) ^ (p - 1) ≤ c ^ (p - 1) :=
    Real.rpow_le_rpow (by linarith) (le_of_lt hc.1) hp1
  have h2 : c ^ (p - 1) ≤ x ^ (p - 1) :=
    Real.rpow_le_rpow (by linarith [hc.1]) (le_of_lt hc.2) hp1
  exact ⟨mul_le_mul_of_nonneg_left h1 hp0, mul_le_mul_of_nonneg_left h2 hp0⟩

/-- For `p ≥ 1`, the marginal increment `x ↦ x^p - (x - 1)^p` is monotone nondecreasing on
`[1, ∞)`. -/
theorem rpow_sub_pred_rpow_mono {x y p : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hp : 1 ≤ p) :
    x ^ p - (x - 1) ^ p ≤ y ^ p - (y - 1) ^ p := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hp0 : 0 ≤ p := by linarith
    let g : ℝ → ℝ := fun t ↦ t ^ p - (t - 1) ^ p
    let g' : ℝ → ℝ := fun t ↦ p * t ^ (p - 1) - p * (t - 1) ^ (p - 1)
    have hcont : ContinuousOn g (Set.Icc x y) := by
      have h1 : Continuous (fun t : ℝ ↦ t ^ p) := Real.continuous_rpow_const hp0
      have h2 : Continuous (fun t : ℝ ↦ (t - 1) ^ p) :=
        (Real.continuous_rpow_const hp0).comp (continuous_id.sub continuous_const)
      exact (h1.sub h2).continuousOn
    have hderiv : ∀ t ∈ Set.Ioo x y, HasDerivAt g (g' t) t := fun t ht ↦ by
      have ht1 : 1 < t := lt_of_le_of_lt hx ht.1
      have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl (by linarith))
      have hd_sub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := by
        simpa using (hasDerivAt_id t).sub_const 1
      have hd2 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ p) (p * (t - 1) ^ (p - 1)) t := by
        simpa [mul_one] using hd_sub.rpow_const (p := p) (Or.inl (by linarith))
      exact hd1.sub hd2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont hderiv
    have hgp : 0 ≤ g' c := by
      dsimp only [g']
      have hc1 : 0 ≤ c - 1 := by linarith [hc.1]
      have hpow : (c - 1) ^ (p - 1) ≤ c ^ (p - 1) :=
        Real.rpow_le_rpow hc1 (by linarith) (by linarith)
      nlinarith
    have hdiv : 0 ≤ (g y - g x) / (y - x) := by rwa [← hslope]
    have hmul : 0 ≤ g y - g x := by
      have hyx : 0 < y - x := by linarith
      exact (div_nonneg_iff.mp hdiv).elim (fun h ↦ h.1) (fun h ↦ by linarith)
    dsimp only [g] at hmul
    linarith

/-- Monotonicity of `Δ_j` under vertex-set inclusion for `p ≥ 1` (`main.tex:565`):
if `T ⊆ S`, then `Δ_j(T) ≤ Δ_j(S)` for every vertex `j`. -/
theorem lossValue_mono_subset {p : ℝ} (hp : 1 ≤ p) (hTS : T ⊆ S) (j : V) :
    lossValue G p T j ≤ lossValue G p S j := by
  rw [lossValue_eq_add_sum, lossValue_eq_add_sum]
  have hp0 : 0 ≤ p := by linarith
  have hdeg : (inducedDegree G T j : ℝ) ^ p ≤ (inducedDegree G S j : ℝ) ^ p :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast inducedDegree_mono hTS) hp0
  have hsum :
      ∑ u ∈ inducedNeighbors G T j,
          ((inducedDegree G T u : ℝ) ^ p - ((inducedDegree G T u : ℝ) - 1) ^ p) ≤
        ∑ u ∈ inducedNeighbors G S j,
          ((inducedDegree G S u : ℝ) ^ p - ((inducedDegree G S u : ℝ) - 1) ^ p) := by
    calc
      ∑ u ∈ inducedNeighbors G T j,
          ((inducedDegree G T u : ℝ) ^ p - ((inducedDegree G T u : ℝ) - 1) ^ p)
          ≤ ∑ u ∈ inducedNeighbors G T j,
              ((inducedDegree G S u : ℝ) ^ p - ((inducedDegree G S u : ℝ) - 1) ^ p) := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        have h1 : (1 : ℝ) ≤ (inducedDegree G T u : ℝ) := by
          exact_mod_cast inducedDegree_pos_of_mem_inducedNeighbors hu
        have hle : (inducedDegree G T u : ℝ) ≤ (inducedDegree G S u : ℝ) := by
          exact_mod_cast inducedDegree_mono hTS
        exact rpow_sub_pred_rpow_mono h1 hle hp
      _ ≤ ∑ u ∈ inducedNeighbors G S j,
              ((inducedDegree G S u : ℝ) ^ p - ((inducedDegree G S u : ℝ) - 1) ^ p) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (inducedNeighbors_mono hTS) ?_
        intro u hu _
        have h1 : (1 : ℝ) ≤ (inducedDegree G S u : ℝ) := by
          exact_mod_cast inducedDegree_pos_of_mem_inducedNeighbors hu
        have hsub : ((inducedDegree G S u : ℝ) - 1) ^ p ≤ (inducedDegree G S u : ℝ) ^ p :=
          Real.rpow_le_rpow (by linarith) (by linarith) hp0
        linarith
  linarith

/-- Aggregate loss bound for `p ≥ 1` (`main.tex:577-583`, Veldt et al. 2021):
`∑ v ∈ S, Δ_v(S) ≤ (p + 1) * ∑ v ∈ S, d_v(S)^p`. -/
theorem sum_lossValue_le {p : ℝ} (hp : 1 ≤ p) (G : SimpleGraph V) (S : Finset V) :
    ∑ v ∈ S, lossValue G p S v ≤ (p + 1) * ∑ v ∈ S, (inducedDegree G S v : ℝ) ^ p := by
  classical
  have hp0 : 0 < p := by linarith
  have hexpand :
      ∑ v ∈ S, lossValue G p S v =
        (∑ v ∈ S, (inducedDegree G S v : ℝ) ^ p) +
          ∑ v ∈ S, ∑ u ∈ inducedNeighbors G S v,
            ((inducedDegree G S u : ℝ) ^ p - ((inducedDegree G S u : ℝ) - 1) ^ p) := by
    simp only [lossValue_eq_add_sum, Finset.sum_add_distrib]
  rw [hexpand]
  let g : V → ℝ := fun u ↦ (inducedDegree G S u : ℝ) ^ p - ((inducedDegree G S u : ℝ) - 1) ^ p
  have hswap :
      ∑ v ∈ S, ∑ u ∈ inducedNeighbors G S v, g u =
        ∑ u ∈ S, (inducedDegree G S u : ℝ) * g u := by
    have h1 :
        ∑ v ∈ S, ∑ u ∈ inducedNeighbors G S v, g u =
          ∑ v ∈ S, ∑ u ∈ S, if u ∈ inducedNeighbors G S v then g u else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.sum_filter]
      have hfilt : S.filter (fun u ↦ u ∈ inducedNeighbors G S v) = inducedNeighbors G S v := by
        ext u
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hu ↦ inducedNeighbors_subset hu
      rw [hfilt]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hfilt : S.filter (fun v ↦ u ∈ inducedNeighbors G S v) = inducedNeighbors G S u := by
      ext v
      simp only [Finset.mem_filter, mem_inducedNeighbors_comm]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨inducedNeighbors_subset h, h⟩⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul,
      ← inducedDegree_eq_card_inducedNeighbors]
  have hsecond :
      ∑ v ∈ S, ∑ u ∈ inducedNeighbors G S v, g u ≤
        p * ∑ u ∈ S, (inducedDegree G S u : ℝ) ^ p := by
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    by_cases hdu : inducedDegree G S u = 0
    · simp [hdu, Real.zero_rpow (ne_of_gt hp0)]
    · have h1 : (1 : ℝ) ≤ (inducedDegree G S u : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hdu
      have hpos : (0 : ℝ) < (inducedDegree G S u : ℝ) := by linarith
      have hbound : g u ≤ p * (inducedDegree G S u : ℝ) ^ (p - 1) :=
        (rpow_sub_pred_rpow_bounds h1 hp).2
      calc
        (inducedDegree G S u : ℝ) * g u
            ≤ (inducedDegree G S u : ℝ) * (p * (inducedDegree G S u : ℝ) ^ (p - 1)) :=
          mul_le_mul_of_nonneg_left hbound (le_of_lt hpos)
        _ = p * ((inducedDegree G S u : ℝ) * (inducedDegree G S u : ℝ) ^ (p - 1)) := by ring
        _ = p * (inducedDegree G S u : ℝ) ^ p := by
          rw [Real.rpow_sub_one (ne_of_gt hpos) p, mul_div_cancel₀ _ (ne_of_gt hpos)]
  have hsum :
      ∑ v ∈ S, ∑ u ∈ inducedNeighbors G S v,
          ((inducedDegree G S u : ℝ) ^ p - ((inducedDegree G S u : ℝ) - 1) ^ p) ≤
        p * ∑ u ∈ S, (inducedDegree G S u : ℝ) ^ p := hsecond
  linarith

end ConvexityAndMonotonicity

end Papers.arxiv_2310_11377
