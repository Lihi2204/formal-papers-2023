module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Coloured and Dependent Planar Matchings of Random Bipartite Graphs",
arXiv:2301.04798 (v1), https://arxiv.org/abs/2301.04798. Original paper copyright (c) 2023
Ghurumuruhan Ganesan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2301_04798.PlanarMatching
public import Papers.arxiv_2301_04798.SamplingBounds
public import Papers.arxiv_2301_04798.SegmentedPlanarMatching

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Asymptotic Concentration and Expectation Bounds for Dependent Planar Matchings

Asymptotic expectation and deviation bounds for the maximum planar matching size $T_n = T_n(k)$ in a
uniformly random bottom $1$-regular subgraph $G \in \mathcal{G}_{k,n}$ of $K_{k,n}$ (equivalently,
the longest increasing subsequence length of a uniform random injection
$\pi : \mathrm{Fin}\,n \hookrightarrow \mathrm{Fin}\,k$ for $k \ge n$), corresponding to
Theorem 3.1(a) (`\label{thm_dep}`, `\eqref{mean_bounds}`, and `\eqref{dev_bounds}`) in Section 3 of
Ghurumuruhan Ganesan, *Coloured and Dependent Planar Matchings of Random Bipartite Graphs*
(`arXiv:2301.04798v1`).

## Main declarations

* `dependentPlanarMatchingRV`: real-valued random variable
  $T_n(\pi) = \mathrm{maxPlanarMatchingSize}(\mathrm{subgraphOfEmbedding}\,\pi)$ on
  `Fin n ↪ Fin k`.
* `uniformInjectionMeasure_real_le_dependentPlanarMatchingRV` and
  `integral_dependentPlanarMatchingRV_le_upper`: union bound over size-$l$ planar matchings
  $\mathbb{P}(T_n \ge l) \le \binom{n}{l} / l! \le (n e^2 / l^2)^l$, exponential upper tail
  $\mathbb{P}(T_n \le (e + \varepsilon)\sqrt{n} + 1) \ge 1 - e^{-C_1 \sqrt{n}}$, and expectation
  upper bound $\mathbb{E} T_n \le (e + \varepsilon)\sqrt{n} + 1$.
* `integral_dependentPlanarMatchingRV_ge_lower_exact_square` and
  `integral_segmentedHitCountRV_nine_eighths_ge`: expectation lower bound
  $\mathbb{E} T_n \ge (1 - e^{-1})\sqrt{n} - 17 / \sqrt{n} =: \mu_{\mathrm{low}}$ and lower
  deviation bound $\mathbb{P}(T_n \ge (1 - \varepsilon)\mu_{\mathrm{low}}) \ge 1 - \min(D_0,
  C_2 / \sqrt{n} + C_2 n / k)$ via exact square segmentation $t = \sqrt{n}$, general floor
  segmentation $t = \lfloor \frac{9}{8}\sqrt{n} \rfloor$, Paley--Zygmund, and Chebyshev
  inequalities.

## Source correspondence

* `icrtam_234_fin.tex`, Section 3:
  - $T_n = T_n(k)$ (line 256): `dependentPlanarMatchingRV`.
  - Theorem 3.1(a), expectation and deviation bounds (`\eqref{mean_bounds}`, `\eqref{dev_bounds}`,
    lines 262--268, 373--404): `integral_dependentPlanarMatchingRV_le_upper`,
    `integral_dependentPlanarMatchingRV_ge_lower_exact_square`,
    `integral_segmentedHitCountRV_nine_eighths_ge`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_04798

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Dependent planar matching size random variable `T_n` -/

section DependentPlanarMatchingRV

/-- Real-valued random variable `T_n(π) = maxPlanarMatchingSize (subgraphOfEmbedding π)` on
`Fin n ↪ Fin k`, representing the maximum size of a planar matching in the bottom `1`-regular
subgraph corresponding to `π`. -/
noncomputable def dependentPlanarMatchingRV (k n : ℕ) (π : Fin n ↪ Fin k) : ℝ :=
  (maxPlanarMatchingSize (subgraphOfEmbedding π) : ℝ)

theorem dependentPlanarMatchingRV_def (k n : ℕ) (π : Fin n ↪ Fin k) :
    dependentPlanarMatchingRV k n π = (maxPlanarMatchingSize (subgraphOfEmbedding π) : ℝ) := rfl

@[simp, grind =]
theorem dependentPlanarMatchingRV_apply (k n : ℕ) (π : Fin n ↪ Fin k) :
    dependentPlanarMatchingRV k n π = (maxPlanarMatchingSize (subgraphOfEmbedding π) : ℝ) := rfl

theorem dependentPlanarMatchingRV_nonneg {k n : ℕ} (π : Fin n ↪ Fin k) :
    0 ≤ dependentPlanarMatchingRV k n π :=
  Nat.cast_nonneg _

theorem dependentPlanarMatchingRV_le_left {k n : ℕ} (π : Fin n ↪ Fin k) :
    dependentPlanarMatchingRV k n π ≤ (n : ℝ) := by
  rw [dependentPlanarMatchingRV_apply]
  exact_mod_cast maxPlanarMatchingSize_le_left (subgraphOfEmbedding π)

theorem dependentPlanarMatchingRV_le_right {k n : ℕ} (π : Fin n ↪ Fin k) :
    dependentPlanarMatchingRV k n π ≤ (k : ℝ) := by
  rw [dependentPlanarMatchingRV_apply]
  exact_mod_cast maxPlanarMatchingSize_le_right (subgraphOfEmbedding π)

theorem segmentedHitCountRV_le_dependentPlanarMatchingRV {k n t s : ℕ} (π : Fin n ↪ Fin k) :
    segmentedHitCountRV k n t s π ≤ dependentPlanarMatchingRV k n π := by
  rw [segmentedHitCountRV_apply, dependentPlanarMatchingRV_apply]
  exact_mod_cast segmentedHitCount_le_maxPlanarMatchingSize (subgraphOfEmbedding π) t s

theorem measurable_dependentPlanarMatchingRV (k n : ℕ) :
    Measurable (dependentPlanarMatchingRV k n) :=
  Measurable.of_discrete

theorem memLp_dependentPlanarMatchingRV (k n : ℕ) (p : ℝ≥0∞) :
    MemLp (dependentPlanarMatchingRV k n) p (uniformInjectionMeasure k n) := by
  let _ : IsFiniteMeasure (uniformInjectionMeasure k n) := by
    let _ : Finite (Fin n ↪ Fin k) := Finite.of_fintype _
    rw [uniformInjectionMeasure_def]
    infer_instance
  refine memLp_of_bounded (a := 0) (b := (n : ℝ))
    (Filter.Eventually.of_forall fun π ↦ ⟨dependentPlanarMatchingRV_nonneg π,
      dependentPlanarMatchingRV_le_left π⟩)
    (measurable_dependentPlanarMatchingRV k n).aestronglyMeasurable p

theorem integrable_dependentPlanarMatchingRV (k n : ℕ) :
    Integrable (dependentPlanarMatchingRV k n) (uniformInjectionMeasure k n) := by
  let _ : IsFiniteMeasure (uniformInjectionMeasure k n) := by
    let _ : Finite (Fin n ↪ Fin k) := Finite.of_fintype _
    rw [uniformInjectionMeasure_def]
    infer_instance
  exact (memLp_dependentPlanarMatchingRV k n 1).integrable le_rfl

end DependentPlanarMatchingRV

/-! ### Upper tail and upper expectation bound in Theorem 3.1(a) -/

section UpperBounds

/-- Elementary bound `l ^ l ≤ l! * exp l` extracted from the `l`-th term of the exponential power
series. -/
theorem pow_le_factorial_mul_exp (l : ℕ) :
    ((l : ℝ) ^ l) ≤ (l.factorial : ℝ) * Real.exp (l : ℝ) := by
  have hsum : ((l : ℝ) ^ l) / (l.factorial : ℝ) ≤ Real.exp (l : ℝ) := by
    have h0 := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg l) (l + 1)
    have hterm : ((l : ℝ) ^ l) / (l.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (l + 1), ((l : ℝ) ^ i) / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i ↦ ((l : ℝ) ^ i) / (i.factorial : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self l))
    exact hterm.trans h0
  have hfac_pos : (0 : ℝ) < (l.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
  exact ((div_le_iff₀ hfac_pos).mp hsum).trans_eq (mul_comm _ _)

/-- Elementary combinatorial bound `binom(n, l) / l! ≤ (n * exp 2 / l^2)^l` for `1 ≤ l`. -/
theorem nat_choose_div_factorial_le_pow (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    (n.choose l : ℝ) / (l.factorial : ℝ) ≤
      (((n : ℝ) * Real.exp 2) / ((l : ℝ) ^ 2)) ^ l := by
  have hfac_pos : (0 : ℝ) < (l.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hchoose_mul : (n.choose l : ℝ) * (l.factorial : ℝ) = (n.descFactorial l : ℝ) := by
    exact_mod_cast ((Nat.descFactorial_eq_factorial_mul_choose n l).trans (mul_comm _ _)).symm
  have hdesc_le : (n.descFactorial l : ℝ) ≤ (n : ℝ) ^ l := by
    exact_mod_cast Nat.descFactorial_le_pow n l
  have hchoose_le : (n.choose l : ℝ) ≤ ((n : ℝ) ^ l) / (l.factorial : ℝ) :=
    (le_div_iff₀ hfac_pos).mpr (hchoose_mul ▸ hdesc_le)
  have hexp_sq : Real.exp (2 * (l : ℝ)) = (Real.exp 2) ^ l := by
    rw [mul_comm, Real.exp_nat_mul]
  have hll_le : ((l : ℝ) ^ 2) ^ l ≤ ((l.factorial : ℝ) ^ 2) * (Real.exp 2) ^ l := by
    have h1 := pow_le_factorial_mul_exp l
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    have h2 : (((l.factorial : ℝ) * Real.exp (l : ℝ)) ^ 2) =
        ((l.factorial : ℝ) ^ 2) * (Real.exp 2) ^ l := by
      rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, hexp_sq]
    have h3 : (((l : ℝ) ^ l) ^ 2) = ((l : ℝ) ^ 2) ^ l := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    linarith
  have hrhs : (((n : ℝ) * Real.exp 2) / ((l : ℝ) ^ 2)) ^ l =
      (((n : ℝ) ^ l) * (Real.exp 2) ^ l) / (((l : ℝ) ^ 2) ^ l) := by
    rw [div_pow, mul_pow]
  rw [hrhs]
  calc
    (n.choose l : ℝ) / (l.factorial : ℝ)
      ≤ (((n : ℝ) ^ l) / (l.factorial : ℝ)) / (l.factorial : ℝ) :=
        div_le_div_of_nonneg_right hchoose_le hfac_pos.le
    _ = ((n : ℝ) ^ l) / ((l.factorial : ℝ) ^ 2) := by rw [div_div, sq]
    _ ≤ (((n : ℝ) ^ l) * (Real.exp 2) ^ l) / (((l : ℝ) ^ 2) ^ l) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hfac_pos) (pow_pos (sq_pos_of_pos hl_pos) l)]
        calc
          ((n : ℝ) ^ l) * (((l : ℝ) ^ 2) ^ l)
            ≤ ((n : ℝ) ^ l) * (((l.factorial : ℝ) ^ 2) * (Real.exp 2) ^ l) :=
              mul_le_mul_of_nonneg_left hll_le (by positivity)
          _ = (((n : ℝ) ^ l) * (Real.exp 2) ^ l) * ((l.factorial : ℝ) ^ 2) := by ring

/-- Union bound over all size-`l` planar matchings in `K_{k,n}`: for `l ≤ n ≤ k`,
`P(T_n ≥ l) ≤ binom(n, l) / l!`. -/
theorem uniformInjectionMeasure_real_le_dependentPlanarMatchingRV {k n l : ℕ}
    (hln : l ≤ n) (hnk : n ≤ k) :
    (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k |
      (l : ℝ) ≤ dependentPlanarMatchingRV k n π} ≤
      (n.choose l : ℝ) / (l.factorial : ℝ) := by
  classical
  let _ : IsProbabilityMeasure (uniformInjectionMeasure k n) :=
    isProbabilityMeasure_uniformInjectionMeasure hnk
  let Pairs := {s : Finset (Fin n) // s.card = l} × {t : Finset (Fin k) // t.card = l}
  let E : Pairs → Set (Fin n ↪ Fin k) := fun st ↦
    {π : Fin n ↪ Fin k |
      ∀ u : Fin l, π (st.1.1.orderEmbOfFin st.1.2 u) = st.2.1.orderEmbOfFin st.2.2 u}
  have hsub : {π : Fin n ↪ Fin k | (l : ℝ) ≤ dependentPlanarMatchingRV k n π} ⊆
      ⋃ st : Pairs, E st := by
    intro π hπ
    rw [Set.mem_ofPred_eq, dependentPlanarMatchingRV_apply] at hπ
    have hl_le : l ≤ maxPlanarMatchingSize (subgraphOfEmbedding π) := by exact_mod_cast hπ
    obtain ⟨W, hle, hWp, hsize⟩ :=
      (le_maxPlanarMatchingSize_iff_exists_eq (subgraphOfEmbedding π) l).mp hl_le
    let st : Pairs := planarBipartiteMatchingEquivFinsetPair l ⟨W, hWp, hsize⟩
    refine Set.mem_iUnion.mpr ⟨st, fun u ↦ ?_⟩
    have hW_eq : (planarBipartiteMatchingEquivFinsetPair l).symm st = ⟨W, hWp, hsize⟩ :=
      (planarBipartiteMatchingEquivFinsetPair l).symm_apply_apply _
    have hadj_W : W.Adj (Sum.inl (st.1.1.orderEmbOfFin st.1.2 u))
        (Sum.inr (st.2.1.orderEmbOfFin st.2.2 u)) := by
      have hadj_symm : ((planarBipartiteMatchingEquivFinsetPair l).symm st :
          (completeBipartiteGraph (Fin n) (Fin k)).Subgraph).Adj
          (Sum.inl (st.1.1.orderEmbOfFin st.1.2 u))
          (Sum.inr (st.2.1.orderEmbOfFin st.2.2 u)) :=
        (planarMatchingOfOrderEmb_adj_inl_inr _ _ _ _).mpr ⟨u, rfl, rfl⟩
      rwa [congrArg Subtype.val hW_eq] at hadj_symm
    exact (subgraphOfEmbedding_adj_inl_inr π _ _).mp (hle.2 hadj_W)
  have hterm : ∀ st : Pairs, (uniformInjectionMeasure k n).real (E st) =
      1 / (k.descFactorial l : ℝ) := by
    intro st
    let S : Finset (Fin n) := st.1.1
    let iso : Fin l ≃o S := S.orderIsoOfFin st.1.2
    let g : Fin l ↪o Fin k := st.2.1.orderEmbOfFin st.2.2
    have hset : E st = {π : Fin n ↪ Fin k | ∀ x : S, π x.1 = g (iso.symm x)} := by
      ext π
      simp only [E, Set.mem_ofPred_eq]
      refine ⟨fun h x ↦ ?_, fun h u ↦ ?_⟩
      · have hu := h (iso.symm x)
        have hx : (st.1.1.orderEmbOfFin st.1.2 (iso.symm x)) = x.1 :=
          congrArg Subtype.val (iso.apply_symm_apply x)
        rwa [hx] at hu
      · have hu := h (iso u)
        have hsymm : iso.symm (iso u) = u := iso.symm_apply_apply u
        rw [hsymm] at hu
        exact hu
    rw [hset, uniformInjectionMeasure_real_eqOn_finset hnk S (fun x ↦ g (iso.symm x))
      (g.injective.comp iso.symm.injective)]
    simp [S, st.1.2]
  have hcard_pairs : (Fintype.card Pairs : ℝ) = (n.choose l : ℝ) * (k.choose l : ℝ) := by
    have hc : Nat.card Pairs = n.choose l * k.choose l := by
      rw [← natCard_planarBipartiteMatching_fin n k l,
        Nat.card_congr (planarBipartiteMatchingEquivFinsetPair l)]
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast hc
  have hdesc_k : (k.descFactorial l : ℝ) = (k.choose l : ℝ) * (l.factorial : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose k l).trans (mul_comm _ _)
  have hk_choose_pos : (0 : ℝ) < (k.choose l : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (hln.trans hnk))
  have hl_fac_pos : (0 : ℝ) < (l.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
  calc
    (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k |
        (l : ℝ) ≤ dependentPlanarMatchingRV k n π}
      ≤ (uniformInjectionMeasure k n).real (⋃ st : Pairs, E st) :=
        measureReal_mono hsub
    _ ≤ ∑ st : Pairs, (uniformInjectionMeasure k n).real (E st) :=
        measureReal_iUnion_fintype_le E
    _ = (Fintype.card Pairs : ℝ) * (1 / (k.descFactorial l : ℝ)) := by
        simp [hterm]
    _ = ((n.choose l : ℝ) * (k.choose l : ℝ)) *
          (1 / ((k.choose l : ℝ) * (l.factorial : ℝ))) := by
        rw [hcard_pairs, hdesc_k]
    _ = (n.choose l : ℝ) / (l.factorial : ℝ) := by
        field_simp [hk_choose_pos.ne', hl_fac_pos.ne']

/-- Exponential upper-tail bound (`\eqref{e_up_est}`): for every `a > exp 1` and `1 ≤ n ≤ k`,
`P(T_n > a * √n + 1) ≤ exp (-(2 * a * log (a / exp 1)) * √n)`. -/
theorem uniformInjectionMeasure_real_gt_upper_le {a : ℝ} (ha : Real.exp 1 < a)
    {k n : ℕ} (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k |
      a * Real.sqrt n + 1 < dependentPlanarMatchingRV k n π} ≤
      Real.exp (-(2 * a * Real.log (a / Real.exp 1)) * Real.sqrt n) := by
  let _ : IsProbabilityMeasure (uniformInjectionMeasure k n) :=
    isProbabilityMeasure_uniformInjectionMeasure hnk
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have ha_pos : 0 < a := he_pos.trans ha
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  set l : ℕ := ⌈a * Real.sqrt n⌉₊
  have hl_ge : a * Real.sqrt n ≤ (l : ℝ) := Nat.le_ceil _
  have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr fun hl0 ↦ by
    have : (l : ℝ) = 0 := by simp [hl0]
    linarith [mul_pos ha_pos hsqrt_pos]
  have hsub : {π : Fin n ↪ Fin k | a * Real.sqrt n + 1 < dependentPlanarMatchingRV k n π} ⊆
      {π : Fin n ↪ Fin k | (l : ℝ) ≤ dependentPlanarMatchingRV k n π} := by
    intro π hπ
    rw [Set.mem_ofPred_eq] at hπ ⊢
    have hceil_le : (l : ℝ) ≤ a * Real.sqrt n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    linarith
  by_cases hln : l ≤ n
  · have hδ_pos : 0 < Real.log (a / Real.exp 1) :=
      Real.log_pos ((one_lt_div he_pos).mpr ha)
    have hbase : ((n : ℝ) * Real.exp 2) / ((l : ℝ) ^ 2) ≤ (Real.exp 1 / a) ^ 2 := by
      have hlsq : (a * Real.sqrt n) ^ 2 ≤ (l : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hl_ge 2
      have hlsq_eq : (a * Real.sqrt n) ^ 2 = a ^ 2 * (n : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]
      have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hl1)) (sq_pos_of_pos ha_pos),
        hexp2]
      nlinarith [sq_nonneg (Real.exp 1)]
    have hpow_le : (((n : ℝ) * Real.exp 2) / ((l : ℝ) ^ 2)) ^ l ≤
        ((Real.exp 1 / a) ^ 2) ^ l :=
      pow_le_pow_left₀ (by positivity) hbase l
    have hexp_eq : ((Real.exp 1 / a) ^ 2) ^ l =
        Real.exp (-(2 * (l : ℝ) * Real.log (a / Real.exp 1))) := by
      have hinv : Real.exp 1 / a = (a / Real.exp 1)⁻¹ := (inv_div a (Real.exp 1)).symm
      have hpos_div : 0 < a / Real.exp 1 := div_pos ha_pos he_pos
      rw [hinv, ← pow_mul, mul_comm 2 l, pow_mul, inv_pow, ← Real.exp_log hpos_div,
        Real.log_exp, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hexp_mono : Real.exp (-(2 * (l : ℝ) * Real.log (a / Real.exp 1))) ≤
        Real.exp (-(2 * a * Real.log (a / Real.exp 1)) * Real.sqrt n) := by
      refine Real.exp_le_exp.mpr ?_
      have : 2 * (a * Real.sqrt n) * Real.log (a / Real.exp 1) ≤
          2 * (l : ℝ) * Real.log (a / Real.exp 1) := by
        nlinarith
      linarith
    calc
      (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k |
          a * Real.sqrt n + 1 < dependentPlanarMatchingRV k n π}
        ≤ (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k |
            (l : ℝ) ≤ dependentPlanarMatchingRV k n π} := measureReal_mono hsub
      _ ≤ (n.choose l : ℝ) / (l.factorial : ℝ) :=
          uniformInjectionMeasure_real_le_dependentPlanarMatchingRV hln hnk
      _ ≤ (((n : ℝ) * Real.exp 2) / ((l : ℝ) ^ 2)) ^ l :=
          nat_choose_div_factorial_le_pow n hl1
      _ ≤ ((Real.exp 1 / a) ^ 2) ^ l := hpow_le
      _ = Real.exp (-(2 * (l : ℝ) * Real.log (a / Real.exp 1))) := hexp_eq
      _ ≤ Real.exp (-(2 * a * Real.log (a / Real.exp 1)) * Real.sqrt n) := hexp_mono
  · have hempty : {π : Fin n ↪ Fin k | (l : ℝ) ≤ dependentPlanarMatchingRV k n π} = ∅ := by
      ext π
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hnl : (n : ℝ) < (l : ℝ) := Nat.cast_lt.mpr (not_le.mp hln)
      exact (dependentPlanarMatchingRV_le_left π).trans_lt hnl
    have hzero : (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k |
        a * Real.sqrt n + 1 < dependentPlanarMatchingRV k n π} = 0 :=
      le_antisymm ((measureReal_mono hsub).trans (by rw [hempty, measureReal_empty]))
        measureReal_nonneg
    rw [hzero]
    exact (Real.exp_pos _).le

/-- Upper deviation and expectation bounds in Theorem 3.1(a): for every `ε > 0`, there exist
`C₁ > 0` and `N₁ ≥ 1` such that for all `n ≥ N₁` and `k ≥ n`,
`P(T_n ≤ (e + ε) * √n + 1) ≥ 1 - exp (-C₁ * √n)` and `E[T_n] ≤ (e + ε) * √n + 1`. -/
theorem integral_dependentPlanarMatchingRV_le_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ (C₁ : ℝ) (N₁ : ℕ), 0 < C₁ ∧ 1 ≤ N₁ ∧ ∀ n ≥ N₁, ∀ k ≥ n,
      1 - Real.exp (-C₁ * Real.sqrt n) ≤ (uniformInjectionMeasure k n).real
        {π : Fin n ↪ Fin k | dependentPlanarMatchingRV k n π ≤
          (Real.exp 1 + ε) * Real.sqrt n + 1} ∧
      ∫ π, dependentPlanarMatchingRV k n π ∂(uniformInjectionMeasure k n) ≤
        (Real.exp 1 + ε) * Real.sqrt n + 1 := by
  set a : ℝ := Real.exp 1 + ε / 2
  have ha : Real.exp 1 < a := by dsimp only [a]; linarith
  have ha_pos : 0 < a := (Real.exp_pos 1).trans ha
  set C₁ : ℝ := 2 * a * Real.log (a / Real.exp 1)
  have hC₁ : 0 < C₁ := by
    have : 0 < Real.log (a / Real.exp 1) :=
      Real.log_pos ((one_lt_div (Real.exp_pos 1)).mpr ha)
    dsimp only [C₁]
    positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (6 / C₁ ^ 3)
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 / ε) ^ 2)
  refine ⟨C₁, max 1 (max (M ^ 2) K), hC₁, le_max_left _ _, fun n hn k hnk ↦ ?_⟩
  let _ : IsProbabilityMeasure (uniformInjectionMeasure k n) :=
    isProbabilityMeasure_uniformInjectionMeasure hnk
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have htail := uniformInjectionMeasure_real_gt_upper_le ha hn1 hnk
  let B : Set (Fin n ↪ Fin k) :=
    {π | a * Real.sqrt n + 1 < dependentPlanarMatchingRV k n π}
  have hB_meas : MeasurableSet B := (Set.toFinite _).measurableSet
  have hcompl_sub : Bᶜ ⊆ {π : Fin n ↪ Fin k |
      dependentPlanarMatchingRV k n π ≤ (Real.exp 1 + ε) * Real.sqrt n + 1} := by
    intro π hπ
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hπ
    rw [Set.mem_ofPred_eq]
    dsimp only [a] at hπ
    nlinarith
  have hprob : 1 - Real.exp (-C₁ * Real.sqrt n) ≤
      (uniformInjectionMeasure k n).real
        {π : Fin n ↪ Fin k |
          dependentPlanarMatchingRV k n π ≤ (Real.exp 1 + ε) * Real.sqrt n + 1} := by
    have hprob_B : 1 - Real.exp (-C₁ * Real.sqrt n) ≤ (uniformInjectionMeasure k n).real Bᶜ := by
      rw [probReal_compl_eq_one_sub hB_meas]
      linarith [show (uniformInjectionMeasure k n).real B ≤ Real.exp (-C₁ * Real.sqrt n) from htail]
    exact hprob_B.trans (measureReal_mono hcompl_sub)
  have hM_le_sqrt : (M : ℝ) ≤ Real.sqrt n := by
    have hMsq : (M : ℝ) ^ 2 ≤ (n : ℝ) := by
      exact_mod_cast ((le_max_left (M ^ 2) K).trans (le_max_right 1 _)).trans hn
    calc
      (M : ℝ) = Real.sqrt ((M : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg M)).symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hMsq
  have heps_sqrt : 1 ≤ (ε / 2) * Real.sqrt n := by
    have hK_le : ((2 / ε) ^ 2 : ℝ) ≤ (n : ℝ) := by
      have hKn : (K : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr (((le_max_right (M ^ 2) K).trans (le_max_right 1 _)).trans hn)
      linarith
    have h2e : 2 / ε ≤ Real.sqrt n := by
      calc
        2 / ε = Real.sqrt ((2 / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hK_le
    rw [div_le_iff₀ hε] at h2e
    linarith
  have hne_le1 : (n : ℝ) * Real.exp (-C₁ * Real.sqrt n) ≤ 1 := by
    set x : ℝ := C₁ * Real.sqrt n
    have hx_pos : 0 < x := mul_pos hC₁ hsqrt_pos
    have hx_cube : 6 < x ^ 3 := by
      have hM_gt : 6 / C₁ ^ 3 < (M : ℝ) := hM
      have h6 : 6 < C₁ ^ 3 * (M : ℝ) := by
        linarith [(div_lt_iff₀ (pow_pos hC₁ 3)).mp hM_gt]
      have hM3 : (M : ℝ) ≤ (M : ℝ) ^ 3 := by
        have hM1 : 1 ≤ (M : ℝ) := by
          have : (0 : ℝ) < 6 / C₁ ^ 3 := by positivity
          have hdisj : (1 : ℝ) ≤ (M : ℝ) ∨ (M : ℝ) = 0 := by
            rcases eq_or_ne M 0 with rfl | hne
            · right; simp
            · left; exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hne)
          rcases hdisj with h1 | h0
          · exact h1
          · linarith
        nlinarith [sq_nonneg (M : ℝ)]
      have h1 : 6 < C₁ ^ 3 * (M : ℝ) ^ 3 := by nlinarith [pow_pos hC₁ 3]
      have h2 : C₁ ^ 3 * (M : ℝ) ^ 3 ≤ x ^ 3 := by
        have : (C₁ * (M : ℝ)) ^ 3 ≤ x ^ 3 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hM_le_sqrt hC₁.le) 3
        linarith [show (C₁ * (M : ℝ)) ^ 3 = C₁ ^ 3 * (M : ℝ) ^ 3 by ring]
      linarith
    have hexp_ge : x ^ 3 / 6 ≤ Real.exp x := by
      have hsum := Real.sum_le_exp_of_nonneg hx_pos.le 4
      have hterm : x ^ 3 / ((3 : ℕ).factorial : ℝ) ≤
          ∑ i ∈ Finset.range 4, x ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i ↦ x ^ i / (i.factorial : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by decide))
      have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
      rw [hfac3] at hterm
      exact hterm.trans hsum
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have hmul_le : (n : ℝ) ≤ Real.exp x := by
      have hn_eq : (n : ℝ) = x ^ 2 / C₁ ^ 2 := by
        dsimp only [x]
        rw [mul_pow, Real.sq_sqrt hn_pos.le]
        field_simp [hC₁.ne']
      have h1 : x ^ 2 ≤ C₁ ^ 2 * (x ^ 3 / 6) := by
        have h6C : 6 ≤ C₁ ^ 2 * x := by
          have : (6 / C₁ ^ 3) < (M : ℝ) := hM
          have : 6 < C₁ ^ 3 * (M : ℝ) := by
            linarith [(div_lt_iff₀ (pow_pos hC₁ 3)).mp this]
          have : C₁ ^ 3 * (M : ℝ) ≤ C₁ ^ 2 * x := by
            dsimp only [x]
            have : C₁ ^ 3 * (M : ℝ) = C₁ ^ 2 * (C₁ * (M : ℝ)) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_le_sqrt hC₁.le)
              (sq_nonneg C₁)
          linarith
        nlinarith [sq_nonneg x]
      rw [hn_eq, div_le_iff₀ (sq_pos_of_pos hC₁)]
      exact h1.trans ((mul_le_mul_of_nonneg_left hexp_ge (sq_nonneg C₁)).trans_eq (mul_comm _ _))
    rw [show -C₁ * Real.sqrt n = -x by dsimp only [x]; ring,
      Real.exp_neg, ← div_eq_mul_inv, div_le_one hexp_pos]
    exact hmul_le
  have hint_le : ∫ π, dependentPlanarMatchingRV k n π ∂(uniformInjectionMeasure k n) ≤
      (Real.exp 1 + ε) * Real.sqrt n + 1 := by
    have hpt : ∀ π : Fin n ↪ Fin k, dependentPlanarMatchingRV k n π ≤
        (a * Real.sqrt n + 1) + B.indicator (fun _ ↦ (n : ℝ)) π := by
      intro π
      by_cases hπ : π ∈ B
      · rw [Set.indicator_of_mem hπ]
        have : 0 ≤ a * Real.sqrt n + 1 := by positivity
        linarith [dependentPlanarMatchingRV_le_left π]
      · rw [Set.indicator_of_notMem hπ, add_zero]
        exact not_lt.mp hπ
    calc
      ∫ π, dependentPlanarMatchingRV k n π ∂(uniformInjectionMeasure k n)
        ≤ ∫ π, ((a * Real.sqrt n + 1) + B.indicator (fun _ ↦ (n : ℝ)) π)
            ∂(uniformInjectionMeasure k n) :=
          integral_mono (integrable_dependentPlanarMatchingRV k n)
            ((integrable_const _).add ((integrable_const _).indicator hB_meas)) hpt
      _ = (∫ _π, (a * Real.sqrt n + 1) ∂(uniformInjectionMeasure k n)) +
            ∫ π, B.indicator (fun _ ↦ (n : ℝ)) π ∂(uniformInjectionMeasure k n) :=
          integral_add (integrable_const _) ((integrable_const _).indicator hB_meas)
      _ = (a * Real.sqrt n + 1) + (uniformInjectionMeasure k n).real B * (n : ℝ) := by
          rw [integral_const, probReal_univ, one_smul, integral_indicator_const _ hB_meas,
            smul_eq_mul]
      _ ≤ (a * Real.sqrt n + 1) + Real.exp (-C₁ * Real.sqrt n) * (n : ℝ) := by
          gcongr
      _ ≤ (Real.exp 1 + ε) * Real.sqrt n + 1 := by
          dsimp only [a]
          linarith [show Real.exp (-C₁ * Real.sqrt n) * (n : ℝ) =
            (n : ℝ) * Real.exp (-C₁ * Real.sqrt n) by ring]
  exact ⟨hprob, hint_le⟩

end UpperBounds

/-! ### Lower expectation and deviation bounds in Theorem 3.1(a) -/

section LowerBounds

/-- Exact square-segmentation expectation lower bound (`t = √n` when `n = t^2`):
`(1 - exp (-1)) * √n - 17 / √n ≤ E[T_n]`. -/
theorem integral_dependentPlanarMatchingRV_ge_lower_exact_square {k n t s : ℕ}
    (ht1 : 1 ≤ t) (hn_sq : n = t ^ 2) (hnk : n ≤ k)
    (hs1 : 1 ≤ s) (hsn : s * n = k * t) :
    (1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n ≤
      ∫ π, dependentPlanarMatchingRV k n π ∂(uniformInjectionMeasure k n) := by
  let _ : IsProbabilityMeasure (uniformInjectionMeasure k n) :=
    isProbabilityMeasure_uniformInjectionMeasure hnk
  have hn1 : 1 ≤ n := hn_sq ▸ Nat.one_le_pow 2 t ht1
  have ht_dvd : t ∣ n := ⟨t, by rw [hn_sq, sq]⟩
  have hsqrt : Real.sqrt n = (t : ℝ) := by
    rw [hn_sq, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg t)]
  have hnt : ((n / t : ℕ) : ℝ) = (t : ℝ) := by
    have : n / t = t := by rw [hn_sq, sq, Nat.mul_div_cancel_left t ht1]
    exact_mod_cast this
  have htsq : -(t : ℝ) ^ 2 / (n : ℝ) = -1 := by
    have hn_real : (n : ℝ) = (t : ℝ) ^ 2 := by exact_mod_cast hn_sq
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
    rw [hn_real]
    field_simp [ht_pos.ne']
  have hseg := (segmentedHitCountRV_mean_bounds_exact ht1 ht_dvd hn1 hnk hs1 hsn).1
  rw [hnt, htsq] at hseg
  have hexp_le1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  have hseg_le : ∫ π, segmentedHitCountRV k n t s π ∂(uniformInjectionMeasure k n) ≤
      ∫ π, dependentPlanarMatchingRV k n π ∂(uniformInjectionMeasure k n) :=
    integral_mono (integrable_segmentedHitCountRV k n t s)
      (integrable_dependentPlanarMatchingRV k n) segmentedHitCountRV_le_dependentPlanarMatchingRV
  rw [hsqrt]
  have hrem : (17 / (t : ℝ)) * Real.exp (-1) ≤ 17 / (t : ℝ) := by
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 17) ht_pos.le]
  linarith [show (t : ℝ) * (1 - Real.exp (-1)) = (1 - Real.exp (-1)) * (t : ℝ) by ring]

private lemma one_sub_exp_neg_one_bounds :
    (63 / 100 : ℝ) < 1 - Real.exp (-1) ∧ 1 - Real.exp (-1) < 633 / 1000 := by
  have he1_lt : Real.exp 1 < 272 / 100 := by
    have h := Real.exp_one_lt_d9
    linarith
  have he1_gt : (271 / 100 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith
  have hexp_neg1_gt : (1 : ℝ) / (272 / 100 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos 1) he1_lt
  have hexp_neg1_lt : Real.exp (-1) < (1 : ℝ) / (271 / 100 : ℝ) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) he1_gt
  exact ⟨by linarith, by linarith⟩

private lemma nine_eighths_rem_ub {n k t s : ℕ} (hn_pos : (0 : ℝ) < n) (hk_pos : (0 : ℝ) < k)
    (hsqrt_pos : 0 < Real.sqrt n) (hnsq : Real.sqrt n * Real.sqrt n = (n : ℝ))
    (ht_le : (t : ℝ) ≤ (9 / 8 : ℝ) * Real.sqrt n)
    (hst_sum : (s + t : ℝ) * (n : ℝ) ≤ 2 * (k : ℝ) * (t : ℝ)) :
    4 * ((s + t : ℝ) ^ 2 * (t : ℝ)) / (k : ℝ) ^ 2 ≤ 24 / Real.sqrt n := by
  rw [div_le_div_iff₀ (sq_pos_of_pos hk_pos) hsqrt_pos]
  have h1 : ((s + t : ℝ) * (n : ℝ)) ^ 2 ≤ (2 * (k : ℝ) * (t : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hst_sum 2
  have h2 : (t : ℝ) ^ 3 ≤ (9 / 8 : ℝ) ^ 3 * (n : ℝ) * Real.sqrt n := by
    have : (t : ℝ) ^ 3 ≤ ((9 / 8 : ℝ) * Real.sqrt n) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le 3
    nlinarith
  have hst_t3 : (s + t : ℝ) ^ 2 * (t : ℝ) * (n : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 * (t : ℝ) ^ 3 := by
    have hmul_sq : ((s + t : ℝ) * (n : ℝ)) ^ 2 = (s + t : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
    have hmul_rhs : (2 * (k : ℝ) * (t : ℝ)) ^ 2 = 4 * (k : ℝ) ^ 2 * (t : ℝ) ^ 2 := by ring
    have h1' : (s + t : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 * (t : ℝ) ^ 2 := by linarith
    have := mul_le_mul_of_nonneg_right h1' (Nat.cast_nonneg (α := ℝ) t)
    linarith [show (s + t : ℝ) ^ 2 * (n : ℝ) ^ 2 * (t : ℝ) =
      (s + t : ℝ) ^ 2 * (t : ℝ) * (n : ℝ) ^ 2 by ring,
      show 4 * (k : ℝ) ^ 2 * (t : ℝ) ^ 2 * (t : ℝ) = 4 * (k : ℝ) ^ 2 * (t : ℝ) ^ 3 by ring]
  have ht3_k2 : 4 * (k : ℝ) ^ 2 * (t : ℝ) ^ 3 ≤
      4 * (k : ℝ) ^ 2 * ((9 / 8 : ℝ) ^ 3 * (n : ℝ) * Real.sqrt n) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have hnum_le : 4 * ((s + t : ℝ) ^ 2 * (t : ℝ)) * Real.sqrt n * (n : ℝ) ^ 2 ≤
      (16 * (9 / 8 : ℝ) ^ 3) * (k : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
    have hstep1 := mul_le_mul_of_nonneg_right (hst_t3.trans ht3_k2)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hsqrt_pos.le)
    have h_alg_lhs : (s + t : ℝ) ^ 2 * (t : ℝ) * (n : ℝ) ^ 2 * (4 * Real.sqrt n) =
        4 * ((s + t : ℝ) ^ 2 * (t : ℝ)) * Real.sqrt n * (n : ℝ) ^ 2 := by ring
    have h_alg_rhs :
        4 * (k : ℝ) ^ 2 * ((9 / 8 : ℝ) ^ 3 * (n : ℝ) * Real.sqrt n) * (4 * Real.sqrt n) =
        (16 * (9 / 8 : ℝ) ^ 3) * (k : ℝ) ^ 2 * (n : ℝ) ^ 2 *
          (Real.sqrt n * Real.sqrt n) / (n : ℝ) := by
      field_simp [hn_pos.ne']
      ring
    rw [hnsq, mul_div_cancel_right₀ _ hn_pos.ne'] at h_alg_rhs
    linarith
  have hconst : (16 * (9 / 8 : ℝ) ^ 3) * (k : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤
      24 * (k : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg (k : ℝ))) (sq_nonneg (n : ℝ))
  exact le_of_mul_le_mul_right (hnum_le.trans hconst) (sq_pos_of_pos hn_pos)

private lemma nine_eighths_exp_ub {n k t s : ℕ} (hsqrt_ge : (10000 : ℝ) ≤ Real.sqrt n)
    (hsqrt_pos : 0 < Real.sqrt n)
    (hst_lb : 81 / 64 - 4 / Real.sqrt n ≤ ((s : ℝ) * (t : ℝ)) / (k : ℝ))
    (hrem_ub : 4 * ((s + t : ℝ) ^ 2 * (t : ℝ)) / (k : ℝ) ^ 2 ≤ 24 / Real.sqrt n) :
    Real.exp (-((s : ℝ) * (t : ℝ)) / (k : ℝ) +
      4 * ((s + t : ℝ) ^ 2 * (t : ℝ)) / (k : ℝ) ^ 2) ≤
      Real.exp (-(81 / 64 : ℝ)) * (1 + 56 / Real.sqrt n) := by
  have hneg_div : -((s : ℝ) * (t : ℝ)) / (k : ℝ) = -(((s : ℝ) * (t : ℝ)) / (k : ℝ)) := by ring
  have herr_sum : (4 : ℝ) / Real.sqrt n + 24 / Real.sqrt n = 28 / Real.sqrt n := by
    rw [← add_div]
    norm_num
  have hexp_arg : -((s : ℝ) * (t : ℝ)) / (k : ℝ) +
      4 * ((s + t : ℝ) ^ 2 * (t : ℝ)) / (k : ℝ) ^ 2 ≤
      -(81 / 64 : ℝ) + 28 / Real.sqrt n := by
    linarith
  have h28_le : 28 / Real.sqrt n ≤ 1 / 2 := by
    rw [div_le_iff₀ hsqrt_pos]
    linarith
  have hlin : Real.exp (28 / Real.sqrt n) ≤ 1 + 56 / Real.sqrt n := by
    have h1 : 1 - 28 / Real.sqrt n ≤ Real.exp (-(28 / Real.sqrt n)) := by
      have := Real.add_one_le_exp (-(28 / Real.sqrt n))
      linarith
    rw [Real.exp_neg, ← one_div] at h1
    have hmul_le1 : (1 - 28 / Real.sqrt n) * Real.exp (28 / Real.sqrt n) ≤ 1 :=
      (le_div_iff₀ (Real.exp_pos (28 / Real.sqrt n))).mp h1
    have hinv : Real.exp (28 / Real.sqrt n) ≤ 1 / (1 - 28 / Real.sqrt n) := by
      rw [le_div_iff₀ (by linarith)]
      linarith [show Real.exp (28 / Real.sqrt n) * (1 - 28 / Real.sqrt n) =
        (1 - 28 / Real.sqrt n) * Real.exp (28 / Real.sqrt n) by ring]
    have hfrac : 1 / (1 - 28 / Real.sqrt n) ≤ 1 + 56 / Real.sqrt n := by
      rw [div_le_iff₀ (by linarith)]
      have hrem_nn : 0 ≤ 28 / Real.sqrt n * (1 - 2 * (28 / Real.sqrt n)) :=
        mul_nonneg (by positivity) (by linarith)
      have hid : (1 + 56 / Real.sqrt n) * (1 - 28 / Real.sqrt n) =
          1 + 28 / Real.sqrt n * (1 - 2 * (28 / Real.sqrt n)) := by ring
      rw [hid]
      exact le_add_of_nonneg_right hrem_nn
    exact hinv.trans hfrac
  calc
    Real.exp (-((s : ℝ) * (t : ℝ)) / (k : ℝ) +
        4 * ((s + t : ℝ) ^ 2 * (t : ℝ)) / (k : ℝ) ^ 2)
      ≤ Real.exp (-(81 / 64 : ℝ) + 28 / Real.sqrt n) := Real.exp_le_exp.mpr hexp_arg
    _ = Real.exp (-(81 / 64 : ℝ)) * Real.exp (28 / Real.sqrt n) := Real.exp_add _ _
    _ ≤ Real.exp (-(81 / 64 : ℝ)) * (1 + 56 / Real.sqrt n) :=
        mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le

private lemma nine_eighths_mean_xt_bound {n k t s : ℕ}
    (hsqrt_ge : (10000 : ℝ) ≤ Real.sqrt n)
    (hnt_lb : (8 / 9 : ℝ) * Real.sqrt n - 1 ≤ ((n / t : ℕ) : ℝ))
    (hexp_ub : Real.exp (-((s : ℝ) * (t : ℝ)) / (k : ℝ) +
      4 * ((s + t : ℝ) ^ 2 * (t : ℝ)) / (k : ℝ) ^ 2) ≤
      Real.exp (-(81 / 64 : ℝ)) * (1 + 56 / Real.sqrt n))
    (hfloor : ((n / t : ℕ) : ℝ) * (1 - Real.exp (-((s : ℝ) * (t : ℝ)) / (k : ℝ) +
      4 * ((s + t : ℝ) ^ 2 * (t : ℝ)) / (k : ℝ) ^ 2)) ≤
      ∫ π, segmentedHitCountRV k n t s π ∂(uniformInjectionMeasure k n)) :
    (633 / 1000 : ℝ) * Real.sqrt n ≤
      ∫ π, segmentedHitCountRV k n t s π ∂(uniformInjectionMeasure k n) := by
  have hsum5 : (35 / 10 : ℝ) < Real.exp (81 / 64 : ℝ) := by
    have h0 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 81 / 64) 5
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h0
    norm_num [Nat.factorial] at h0
    linarith
  have hexp_neg81_lt : Real.exp (-(81 / 64 : ℝ)) < (1 : ℝ) / (35 / 10 : ℝ) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hsum5
  have h56 : 56 / Real.sqrt n ≤ 56 / 10000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt_ge
  have hfac_lb : (1 - (1 : ℝ) / (35 / 10 : ℝ) * (1 + 56 / 10000)) ≤
      1 - Real.exp (-(81 / 64 : ℝ)) * (1 + 56 / Real.sqrt n) := by
    have hprod_le : Real.exp (-(81 / 64 : ℝ)) * (1 + 56 / Real.sqrt n) ≤
        (1 : ℝ) / (35 / 10 : ℝ) * (1 + 56 / 10000) :=
      mul_le_mul hexp_neg81_lt.le (by linarith) (by positivity) (by norm_num)
    linarith
  have hsqrt_lb1 : (633 / 1000 : ℝ) * Real.sqrt n ≤
      ((8 / 9 : ℝ) * Real.sqrt n - 1) * (1 - (1 : ℝ) / (35 / 10 : ℝ) * (1 + 56 / 10000)) := by
    have h0 : (633 / 1000 : ℝ) * (10000 : ℝ) ≤
        ((8 / 9 : ℝ) * (10000 : ℝ) - 1) * (1 - (1 : ℝ) / (35 / 10 : ℝ) * (1 + 56 / 10000)) := by
      norm_num
    have hslope : (633 / 1000 : ℝ) * (Real.sqrt n - 10000) ≤
        ((8 / 9 : ℝ) * (Real.sqrt n - 10000)) *
          (1 - (1 : ℝ) / (35 / 10 : ℝ) * (1 + 56 / 10000)) := by
      have h1 := mul_le_mul_of_nonneg_right
        (by norm_num : (633 / 1000 : ℝ) ≤
          (8 / 9 : ℝ) * (1 - (1 : ℝ) / (35 / 10 : ℝ) * (1 + 56 / 10000)))
        (show (0 : ℝ) ≤ Real.sqrt n - 10000 by linarith)
      linarith [show ((8 / 9 : ℝ) * (1 - (1 : ℝ) / (35 / 10 : ℝ) * (1 + 56 / 10000))) *
          (Real.sqrt n - 10000) =
        ((8 / 9 : ℝ) * (Real.sqrt n - 10000)) *
          (1 - (1 : ℝ) / (35 / 10 : ℝ) * (1 + 56 / 10000)) by ring]
    linarith
  have hprod_lb : (633 / 1000 : ℝ) * Real.sqrt n ≤
      ((8 / 9 : ℝ) * Real.sqrt n - 1) *
        (1 - Real.exp (-(81 / 64 : ℝ)) * (1 + 56 / Real.sqrt n)) :=
    hsqrt_lb1.trans (mul_le_mul_of_nonneg_left hfac_lb (by linarith))
  have hmono_prod : ((8 / 9 : ℝ) * Real.sqrt n - 1) *
        (1 - Real.exp (-(81 / 64 : ℝ)) * (1 + 56 / Real.sqrt n)) ≤
      ((n / t : ℕ) : ℝ) * (1 - Real.exp (-((s : ℝ) * (t : ℝ)) / (k : ℝ) +
        4 * ((s + t : ℝ) ^ 2 * (t : ℝ)) / (k : ℝ) ^ 2)) :=
    mul_le_mul hnt_lb (by linarith) (by linarith) (Nat.cast_nonneg _)
  exact (hprod_lb.trans hmono_prod).trans hfloor

private lemma nine_eighths_st_lb {n k t s : ℕ} (hn_pos : (0 : ℝ) < n) (hk_pos : (0 : ℝ) < k)
    (hsqrt_ge : (10000 : ℝ) ≤ Real.sqrt n)
    (hsqrt_pos : 0 < Real.sqrt n) (hnsq : Real.sqrt n * Real.sqrt n = (n : ℝ))
    (hnk_real : (n : ℝ) ≤ (k : ℝ))
    (ht_le : (t : ℝ) ≤ (9 / 8 : ℝ) * Real.sqrt n)
    (ht_gt : (9 / 8 : ℝ) * Real.sqrt n - 1 < (t : ℝ))
    (hsn_gt : (k : ℝ) * (t : ℝ) - (n : ℝ) < (s : ℝ) * (n : ℝ)) :
    81 / 64 - 4 / Real.sqrt n ≤ ((s : ℝ) * (t : ℝ)) / (k : ℝ) := by
  have hs_gt : (k : ℝ) * (t : ℝ) / (n : ℝ) - 1 < (s : ℝ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hn_pos]
    linarith
  have hmul_gt : ((k : ℝ) * (t : ℝ) / (n : ℝ) - 1) * (t : ℝ) ≤ (s : ℝ) * (t : ℝ) :=
    mul_le_mul_of_nonneg_right hs_gt.le (Nat.cast_nonneg t)
  have hdiv_gt : (t : ℝ) ^ 2 / (n : ℝ) - (t : ℝ) / (k : ℝ) ≤ ((s : ℝ) * (t : ℝ)) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    have h1 : ((t : ℝ) ^ 2 / (n : ℝ) - (t : ℝ) / (k : ℝ)) * (k : ℝ) =
        ((k : ℝ) * (t : ℝ) / (n : ℝ) - 1) * (t : ℝ) := by
      field_simp [hn_pos.ne', hk_pos.ne']
    linarith
  have htsq_lb : (81 / 64 : ℝ) * (n : ℝ) - (9 / 4 : ℝ) * Real.sqrt n ≤ (t : ℝ) ^ 2 := by
    have : ((9 / 8 : ℝ) * Real.sqrt n - 1) ^ 2 ≤ (t : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) ht_gt.le 2
    have hsq : ((9 / 8 : ℝ) * Real.sqrt n - 1) ^ 2 =
        (81 / 64 : ℝ) * (n : ℝ) - (9 / 4 : ℝ) * Real.sqrt n + 1 := by
      nlinarith
    linarith
  have h1 : 81 / 64 - (9 / 4 : ℝ) / Real.sqrt n ≤ (t : ℝ) ^ 2 / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    have : (81 / 64 - (9 / 4 : ℝ) / Real.sqrt n) * (n : ℝ) =
        (81 / 64 : ℝ) * (n : ℝ) - (9 / 4 : ℝ) * Real.sqrt n := by
      field_simp [hsqrt_pos.ne']
      nlinarith [hnsq]
    linarith
  have h2 : (t : ℝ) / (k : ℝ) ≤ (9 / 8 : ℝ) / Real.sqrt n := by
    rw [div_le_div_iff₀ hk_pos hsqrt_pos]
    have htn_le : (t : ℝ) * Real.sqrt n ≤ (9 / 8 : ℝ) * (n : ℝ) := by nlinarith
    have hnk_le : (9 / 8 : ℝ) * (n : ℝ) ≤ (9 / 8 : ℝ) * (k : ℝ) := by linarith
    exact htn_le.trans hnk_le
  have hsum_err : (9 / 4 : ℝ) / Real.sqrt n + (9 / 8 : ℝ) / Real.sqrt n ≤ 4 / Real.sqrt n := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hsqrt_pos.le
  linarith

private lemma integral_segmentedHitCountRV_nine_eighths_mean_ge
    {n k t s : ℕ} (hn : 100000000 ≤ n) (hnk : n ≤ k)
    (ht_def : t = ⌊(9 / 8 : ℝ) * Real.sqrt n⌋₊) (hs_def : s = (k * t) / n) :
    1 ≤ t ∧ t ≤ n ∧ 1 ≤ s ∧ s ≤ k ∧
    ((s + t : ℝ) / (k : ℝ)) ≤ 1 / 8 ∧
    (t : ℝ) ≤ (9 / 8 : ℝ) * Real.sqrt n ∧
    Real.sqrt n ≤ (t : ℝ) ∧
    (633 / 1000 : ℝ) * Real.sqrt n ≤
      ∫ π, segmentedHitCountRV k n t s π ∂(uniformInjectionMeasure k n) := by
  have hn_real : (100000000 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsqrt_ge : (10000 : ℝ) ≤ Real.sqrt n := by
    calc
      (10000 : ℝ) = Real.sqrt ((10000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt n := by linarith
  have hnk_real : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hnk
  have hk_pos : (0 : ℝ) < k := hn_pos.trans_le hnk_real
  have ht_le : (t : ℝ) ≤ (9 / 8 : ℝ) * Real.sqrt n := by
    rw [ht_def]
    exact Nat.floor_le (by positivity)
  have ht_gt : (9 / 8 : ℝ) * Real.sqrt n - 1 < (t : ℝ) := by
    rw [ht_def]
    linarith [Nat.lt_floor_add_one ((9 / 8 : ℝ) * Real.sqrt n)]
  have ht_ge_sqrt : Real.sqrt n ≤ (t : ℝ) := by linarith
  have ht1 : 1 ≤ t := by
    have : (1 : ℝ) ≤ (t : ℝ) := by linarith
    exact Nat.one_le_cast.mp this
  have htn : t ≤ n := by
    have : (t : ℝ) ≤ (n : ℝ) := by
      calc
        (t : ℝ) ≤ (9 / 8 : ℝ) * Real.sqrt n := ht_le
        _ ≤ Real.sqrt n * Real.sqrt n := by nlinarith
        _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    exact Nat.cast_le.mp this
  have hsn_le : (s : ℝ) * (n : ℝ) ≤ (k : ℝ) * (t : ℝ) := by
    rw [hs_def]
    exact_mod_cast Nat.div_mul_le_self (k * t) n
  have hsn_gt : (k : ℝ) * (t : ℝ) - (n : ℝ) < (s : ℝ) * (n : ℝ) := by
    have hlt : k * t < (s + 1) * n := by
      rw [hs_def]
      exact (Nat.lt_mul_div_succ (k * t) hn1).trans_eq (mul_comm _ _)
    have hlt_real : (k : ℝ) * (t : ℝ) < ((s : ℝ) + 1) * (n : ℝ) := by exact_mod_cast hlt
    linarith
  have hs1 : 1 ≤ s := by
    have : t ≤ s := by
      rw [hs_def]
      exact (Nat.le_div_iff_mul_le hn1).mpr ((Nat.mul_le_mul_left t hnk).trans_eq (mul_comm _ _))
    exact ht1.trans this
  have hsk : s ≤ k := by
    have hmul : s * n ≤ k * n := by
      rw [hs_def]
      exact (Nat.div_mul_le_self (k * t) n).trans (Nat.mul_le_mul_left k htn)
    exact Nat.le_of_mul_le_mul_right hmul hn1
  have hstk : ((s + t : ℝ) / (k : ℝ)) ≤ 1 / 8 := by
    have hs_le : (s : ℝ) ≤ (k : ℝ) * (t : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hsn_le
    have hst_le : (s : ℝ) + (t : ℝ) ≤ 2 * (k : ℝ) * (t : ℝ) / (n : ℝ) := by
      have ht_le_kt : (t : ℝ) ≤ (k : ℝ) * (t : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        nlinarith [Nat.cast_nonneg (α := ℝ) t]
      calc
        (s : ℝ) + (t : ℝ) ≤ (k : ℝ) * (t : ℝ) / (n : ℝ) + (k : ℝ) * (t : ℝ) / (n : ℝ) :=
          add_le_add hs_le ht_le_kt
        _ = 2 * (k : ℝ) * (t : ℝ) / (n : ℝ) := by ring
    rw [div_le_iff₀ hk_pos]
    have h1 : 2 * (k : ℝ) * (t : ℝ) / (n : ℝ) ≤ (1 / 8 : ℝ) * (k : ℝ) := by
      rw [div_le_iff₀ hn_pos]
      have hnsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have h2t_le : 2 * (t : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) := by nlinarith
      nlinarith [hk_pos.le]
    linarith
  have hfloor : ((n / t : ℕ) : ℝ) * (1 - Real.exp (-((s : ℝ) * (t : ℝ)) / (k : ℝ) +
      4 * ((s + t : ℝ) ^ 2 * (t : ℝ)) / (k : ℝ) ^ 2)) ≤
      ∫ π, segmentedHitCountRV k n t s π ∂(uniformInjectionMeasure k n) := by
    have h := segmentedHitCountRV_mean_lower_bound_floor ht1 htn hnk
    simpa only [← hs_def] using h
  have hst_lb := nine_eighths_st_lb hn_pos hk_pos hsqrt_ge hsqrt_pos
    (Real.mul_self_sqrt hn_pos.le) hnk_real ht_le ht_gt hsn_gt
  have hrem_ub : 4 * ((s + t : ℝ) ^ 2 * (t : ℝ)) / (k : ℝ) ^ 2 ≤ 24 / Real.sqrt n := by
    have hst_sum : (s + t : ℝ) * (n : ℝ) ≤ 2 * (k : ℝ) * (t : ℝ) := by
      have h2 : (n : ℝ) * (t : ℝ) ≤ (k : ℝ) * (t : ℝ) :=
        mul_le_mul_of_nonneg_right hnk_real (Nat.cast_nonneg t)
      linarith [mul_comm (t : ℝ) (n : ℝ)]
    exact nine_eighths_rem_ub hn_pos hk_pos hsqrt_pos (Real.mul_self_sqrt hn_pos.le) ht_le hst_sum
  have hexp_ub := nine_eighths_exp_ub hsqrt_ge hsqrt_pos hst_lb hrem_ub
  have hnt_lb : (8 / 9 : ℝ) * Real.sqrt n - 1 ≤ ((n / t : ℕ) : ℝ) := by
    have hlt : n < (n / t + 1) * t :=
      (Nat.lt_mul_div_succ n ht1).trans_eq (mul_comm _ _)
    have hlt_real : (n : ℝ) < (((n / t : ℕ) : ℝ) + 1) * (t : ℝ) := by exact_mod_cast hlt
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
    have h1 : (n : ℝ) / (t : ℝ) < ((n / t : ℕ) : ℝ) + 1 := (div_lt_iff₀ ht_pos).mpr hlt_real
    have h2 : (8 / 9 : ℝ) * Real.sqrt n ≤ (n : ℝ) / (t : ℝ) := by
      rw [le_div_iff₀ ht_pos]
      have hnsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      nlinarith
    linarith
  have hmean_xt := nine_eighths_mean_xt_bound hsqrt_ge hnt_lb hexp_ub hfloor
  exact ⟨ht1, htn, hs1, hsk, hstk, ht_le, ht_ge_sqrt, hmean_xt⟩

private lemma nine_eighths_pz_tail {n k t s : ℕ} {D ε ε₀ p_pz D₀ μ_low mX : ℝ}
    (hnk : n ≤ k) (hn_pos : (0 : ℝ) < n) (hk_pos : (0 : ℝ) < k)
    (hsqrt_ge : (10000 : ℝ) ≤ Real.sqrt n)
    (hD_pos : 0 < D) (hε₀_pos : 0 < ε₀) (hε₀_le_half : ε₀ ≤ 1 / 2) (hε₀_le_ε : ε₀ ≤ ε)
    (hp_pz_def : p_pz = (ε₀ * (633 / 1000 : ℝ)) ^ 2 / (2 * D + 1))
    (hD₀_def : D₀ = 1 - p_pz) (hμ_pos : 0 < μ_low) (hμ_le_mX : μ_low ≤ mX)
    (hmX_def : mX = ∫ π, segmentedHitCountRV k n t s π ∂(uniformInjectionMeasure k n))
    (hmX_ge : (633 / 1000 : ℝ) * Real.sqrt n ≤ mX) (hmX_le : mX ≤ Real.sqrt n)
    (hvar_le : variance (segmentedHitCountRV k n t s) (uniformInjectionMeasure k n) ≤
      D * (Real.sqrt n + (n : ℝ) ^ 2 / (k : ℝ))) :
    1 - D₀ ≤ (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k |
      (1 - ε) * μ_low ≤ dependentPlanarMatchingRV k n π} := by
  let _ : IsProbabilityMeasure (uniformInjectionMeasure k n) :=
    isProbabilityMeasure_uniformInjectionMeasure hnk
  have hnk_real : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hnk
  have hmX_pos : 0 < mX := lt_of_lt_of_le hμ_pos hμ_le_mX
  have hsq_eq : ∫ π, segmentedHitCountRV k n t s π ^ 2 ∂(uniformInjectionMeasure k n) =
      variance (segmentedHitCountRV k n t s) (uniformInjectionMeasure k n) + mX ^ 2 := by
    rw [hmX_def, variance_eq_sub (memLp_segmentedHitCountRV k n t s)]
    dsimp only [Pi.pow_apply]
    ring
  have hvar_le_2Dn : variance (segmentedHitCountRV k n t s) (uniformInjectionMeasure k n) ≤
      2 * D * (n : ℝ) := by
    have hnsq_k : (n : ℝ) ^ 2 / (k : ℝ) ≤ (n : ℝ) := by
      rw [div_le_iff₀ hk_pos]
      nlinarith
    have hsqrt_n : Real.sqrt n ≤ (n : ℝ) := by
      have hnsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      nlinarith
    nlinarith
  have hsq_le : ∫ π, segmentedHitCountRV k n t s π ^ 2 ∂(uniformInjectionMeasure k n) ≤
      (2 * D + 1) * (n : ℝ) := by
    have hmsq : mX ^ 2 ≤ (n : ℝ) := by
      have : mX ^ 2 ≤ (Real.sqrt n) ^ 2 := pow_le_pow_left₀ hmX_pos.le hmX_le 2
      rwa [Real.sq_sqrt hn_pos.le] at this
    linarith
  have hsq_pos : 0 < ∫ π, segmentedHitCountRV k n t s π ^ 2 ∂(uniformInjectionMeasure k n) := by
    have hvar_nn : 0 ≤ variance (segmentedHitCountRV k n t s) (uniformInjectionMeasure k n) :=
      variance_nonneg _ _
    have hmX_sq_pos : 0 < mX ^ 2 := sq_pos_of_pos hmX_pos
    linarith
  have hpz := paley_zygmund_one_sub_measureReal
    (fun π ↦ segmentedHitCountRV_nonneg (k := k) (n := n) (t := t) (s := s) π)
    (memLp_segmentedHitCountRV k n t s) (hmX_def ▸ hmX_pos) hε₀_pos
    (hε₀_le_half.trans (by norm_num))
  rw [← hmX_def] at hpz
  have hsub : {π : Fin n ↪ Fin k | (1 - ε₀) * mX ≤ segmentedHitCountRV k n t s π} ⊆
      {π : Fin n ↪ Fin k | (1 - ε) * μ_low ≤ dependentPlanarMatchingRV k n π} := by
    intro π hπ
    rw [Set.mem_ofPred_eq] at hπ ⊢
    have h1 : (1 - ε) * μ_low ≤ (1 - ε₀) * mX :=
      mul_le_mul (by linarith) hμ_le_mX hμ_pos.le (by linarith)
    exact h1.trans (hπ.trans (segmentedHitCountRV_le_dependentPlanarMatchingRV π))
  have hlb : p_pz ≤ (ε₀ * mX) ^ 2 /
      (∫ π, segmentedHitCountRV k n t s π ^ 2 ∂(uniformInjectionMeasure k n)) := by
    rw [hp_pz_def, div_le_div_iff₀ (by positivity) hsq_pos]
    have hm2 : (ε₀ * ((633 / 1000 : ℝ) * Real.sqrt n)) ^ 2 ≤ (ε₀ * mX) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hmX_ge hε₀_pos.le) 2
    have hmul : (ε₀ * ((633 / 1000 : ℝ) * Real.sqrt n)) ^ 2 =
        (ε₀ * (633 / 1000 : ℝ)) ^ 2 * (n : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]
      ring
    have hstep1 : (ε₀ * (633 / 1000 : ℝ)) ^ 2 *
        (∫ π, segmentedHitCountRV k n t s π ^ 2 ∂(uniformInjectionMeasure k n)) ≤
        (ε₀ * (633 / 1000 : ℝ)) ^ 2 * ((2 * D + 1) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
    have hstep2 : (ε₀ * (633 / 1000 : ℝ)) ^ 2 * ((2 * D + 1) * (n : ℝ)) =
        (ε₀ * ((633 / 1000 : ℝ) * Real.sqrt n)) ^ 2 * (2 * D + 1) := by
      rw [hmul]
      ring
    have hstep3 : (ε₀ * ((633 / 1000 : ℝ) * Real.sqrt n)) ^ 2 * (2 * D + 1) ≤
        (ε₀ * mX) ^ 2 * (2 * D + 1) :=
      mul_le_mul_of_nonneg_right hm2 (by positivity)
    exact (hstep1.trans_eq hstep2).trans hstep3
  have h1D₀ : 1 - D₀ = p_pz := by rw [hD₀_def]; ring
  rw [h1D₀]
  exact hlb.trans (hpz.trans (measureReal_mono hsub))

private lemma nine_eighths_cheb_tail {n k t s : ℕ} {D C₂ ε ε₀ μ_low mX : ℝ}
    (hnk : n ≤ k) (hn_pos : (0 : ℝ) < n) (hk_pos : (0 : ℝ) < k)
    (hsqrt_ge : (10000 : ℝ) ≤ Real.sqrt n) (hsqrt_pos : 0 < Real.sqrt n)
    (hε₀_pos : 0 < ε₀) (hε₀_le_half : ε₀ ≤ 1 / 2) (hε₀_le_ε : ε₀ ≤ ε)
    (hC₂_def : C₂ = D / (ε₀ * (632 / 1000 : ℝ)) ^ 2)
    (hμ_def : μ_low = (1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n)
    (he_lb : (63 / 100 : ℝ) < 1 - Real.exp (-1)) (he_ub : 1 - Real.exp (-1) < 633 / 1000)
    (hmX_def : mX = ∫ π, segmentedHitCountRV k n t s π ∂(uniformInjectionMeasure k n))
    (hmX_ge : (633 / 1000 : ℝ) * Real.sqrt n ≤ mX)
    (hvar_le : variance (segmentedHitCountRV k n t s) (uniformInjectionMeasure k n) ≤
      D * (Real.sqrt n + (n : ℝ) ^ 2 / (k : ℝ))) :
    1 - (C₂ / Real.sqrt n + C₂ * (n : ℝ) / (k : ℝ)) ≤
      (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k |
        (1 - ε) * μ_low ≤ dependentPlanarMatchingRV k n π} := by
  let _ : IsProbabilityMeasure (uniformInjectionMeasure k n) :=
    isProbabilityMeasure_uniformInjectionMeasure hnk
  have hcheb := chebyshev_lower_tail_measureReal (memLp_segmentedHitCountRV k n t s)
    (c := ε₀ * ((632 / 1000 : ℝ) * Real.sqrt n)) (by positivity)
  rw [← hmX_def] at hcheb
  have hsub : {π : Fin n ↪ Fin k | mX - ε₀ * ((632 / 1000 : ℝ) * Real.sqrt n) ≤
      segmentedHitCountRV k n t s π} ⊆
      {π : Fin n ↪ Fin k | (1 - ε) * μ_low ≤ dependentPlanarMatchingRV k n π} := by
    intro π hπ
    rw [Set.mem_ofPred_eq] at hπ ⊢
    have hgap_c : (1 - ε) * μ_low ≤ mX - ε₀ * ((632 / 1000 : ℝ) * Real.sqrt n) := by
      have h17 : 17 / Real.sqrt n ≤ 17 / 10000 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt_ge
      have hμ_pos : 0 < μ_low := by rw [hμ_def]; nlinarith
      have hsub_lb : (633 / 1000 - ε₀ * (632 / 1000)) * Real.sqrt n ≤
          mX - ε₀ * ((632 / 1000 : ℝ) * Real.sqrt n) := by nlinarith
      by_cases hε1 : 1 ≤ ε
      · have h1 : (1 - ε) * μ_low ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hμ_pos.le
        have h2 : 0 ≤ (633 / 1000 - ε₀ * (632 / 1000)) * Real.sqrt n := by nlinarith
        linarith
      · have hμ_le_633 : μ_low ≤ (633 / 1000 : ℝ) * Real.sqrt n := by
          have h1 := mul_le_mul_of_nonneg_right he_ub.le hsqrt_pos.le
          have h2 : 0 ≤ 17 / Real.sqrt n := by positivity
          rw [hμ_def]
          linarith
        have h1 : (1 - ε) * μ_low ≤ (1 - ε) * ((633 / 1000 : ℝ) * Real.sqrt n) :=
          mul_le_mul_of_nonneg_left hμ_le_633 (by linarith)
        have h2 : (1 - ε) * (633 / 1000 : ℝ) ≤ 633 / 1000 - ε₀ * (632 / 1000) := by nlinarith
        have h3 : (1 - ε) * ((633 / 1000 : ℝ) * Real.sqrt n) ≤
            (633 / 1000 - ε₀ * (632 / 1000)) * Real.sqrt n := by
          linarith [mul_le_mul_of_nonneg_right h2 hsqrt_pos.le]
        linarith
    exact hgap_c.trans (hπ.trans (segmentedHitCountRV_le_dependentPlanarMatchingRV π))
  have hvar_div : variance (segmentedHitCountRV k n t s) (uniformInjectionMeasure k n) /
      (ε₀ * ((632 / 1000 : ℝ) * Real.sqrt n)) ^ 2 ≤
      C₂ / Real.sqrt n + C₂ * (n : ℝ) / (k : ℝ) := by
    have hcsq : (ε₀ * ((632 / 1000 : ℝ) * Real.sqrt n)) ^ 2 =
        (ε₀ * (632 / 1000 : ℝ)) ^ 2 * (n : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]
      ring
    rw [hcsq]
    calc
      variance (segmentedHitCountRV k n t s) (uniformInjectionMeasure k n) /
          ((ε₀ * (632 / 1000 : ℝ)) ^ 2 * (n : ℝ))
        ≤ (D * (Real.sqrt n + (n : ℝ) ^ 2 / (k : ℝ))) /
            ((ε₀ * (632 / 1000 : ℝ)) ^ 2 * (n : ℝ)) :=
          div_le_div_of_nonneg_right hvar_le (by positivity)
      _ = C₂ * (Real.sqrt n / (n : ℝ)) + C₂ * ((n : ℝ) ^ 2 / (k : ℝ) / (n : ℝ)) := by
          rw [hC₂_def]
          ring
      _ = C₂ / Real.sqrt n + C₂ * (n : ℝ) / (k : ℝ) := by
          have hnsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          congr 1
          · rw [← mul_div_assoc, div_eq_div_iff hn_pos.ne' hsqrt_pos.ne']
            have hmul : C₂ * Real.sqrt n * Real.sqrt n = C₂ * (Real.sqrt n * Real.sqrt n) := by
              ring
            linarith [congrArg (C₂ * ·) hnsq]
          · field_simp [hn_pos.ne', hk_pos.ne']
  linarith [hcheb.trans (measureReal_mono hsub)]

/-- General floor-segmentation expectation lower bound for `X_t` at `t = ⌊(9 / 8) * √n⌋₊`:
for all sufficiently large `n ≥ N₂` and all `k ≥ n`, `E[X_t] ≥ (633 / 1000) * √n > μ_low`. -/
theorem integral_segmentedHitCountRV_nine_eighths_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ (C₂ D₀ : ℝ) (N₂ : ℕ), 0 < C₂ ∧ 0 < D₀ ∧ D₀ < 1 ∧ 1 ≤ N₂ ∧
      ∀ n ≥ N₂, ∀ k ≥ n,
        let t : ℕ := ⌊(9 / 8 : ℝ) * Real.sqrt n⌋₊
        let s : ℕ := (k * t) / n
        (633 / 1000 : ℝ) * Real.sqrt n ≤
          ∫ π, segmentedHitCountRV k n t s π ∂(uniformInjectionMeasure k n) ∧
        (1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n ≤
          ∫ π, dependentPlanarMatchingRV k n π ∂(uniformInjectionMeasure k n) ∧
        1 - min D₀ (C₂ / Real.sqrt n + C₂ * (n : ℝ) / (k : ℝ)) ≤
          (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k |
            (1 - ε) * ((1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n) ≤
              dependentPlanarMatchingRV k n π} := by
  obtain ⟨he_lb, he_ub⟩ := one_sub_exp_neg_one_bounds
  set D : ℝ :=
    max (max (1 / (1 : ℝ)) (5 * Real.exp (5 * (9 / 8 : ℝ) ^ 2))) (16 * (9 / 8 : ℝ) / (1 : ℝ) ^ 2)
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set ε₀ : ℝ := min (1 / 2) ε
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) hε
  have hε₀_le_half : ε₀ ≤ 1 / 2 := min_le_left _ _
  have hε₀_le_ε : ε₀ ≤ ε := min_le_right _ _
  set p_pz : ℝ := (ε₀ * (633 / 1000 : ℝ)) ^ 2 / (2 * D + 1)
  have hp_pz_pos : 0 < p_pz := by dsimp only [p_pz]; positivity
  have hp_pz_lt1 : p_pz < 1 := by
    have hnum : (ε₀ * (633 / 1000 : ℝ)) ^ 2 < 1 := by nlinarith
    have hden : 1 < 2 * D + 1 := by linarith
    dsimp only [p_pz]
    rw [div_lt_one (by positivity)]
    linarith
  set D₀ : ℝ := 1 - p_pz
  have hD₀_pos : 0 < D₀ := by dsimp only [D₀]; linarith
  have hD₀_lt1 : D₀ < 1 := by dsimp only [D₀]; linarith
  set C₂ : ℝ := D / (ε₀ * (632 / 1000 : ℝ)) ^ 2
  have hC₂_pos : 0 < C₂ := by dsimp only [C₂]; positivity
  refine ⟨C₂, D₀, 100000000, hC₂_pos, hD₀_pos, hD₀_lt1, by decide, fun n hn k hnk ↦ ?_⟩
  dsimp only
  generalize ht_def : ⌊(9 / 8 : ℝ) * Real.sqrt n⌋₊ = t
  generalize hs_def : (k * t) / n = s
  let _ : IsProbabilityMeasure (uniformInjectionMeasure k n) :=
    isProbabilityMeasure_uniformInjectionMeasure hnk
  have hn_real : (100000000 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsqrt_ge : (10000 : ℝ) ≤ Real.sqrt n := by
    calc
      (10000 : ℝ) = Real.sqrt ((10000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt n := by linarith
  have hnk_real : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hnk
  have hk_pos : (0 : ℝ) < k := hn_pos.trans_le hnk_real
  obtain ⟨ht1, htn, hs1, _, _, ht_le, ht_ge_sqrt, hmean_xt⟩ :=
    integral_segmentedHitCountRV_nine_eighths_mean_ge hn hnk ht_def.symm hs_def.symm
  have hmean_tn : (1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n ≤
      ∫ π, dependentPlanarMatchingRV k n π ∂(uniformInjectionMeasure k n) := by
    have hseg_le : ∫ π, segmentedHitCountRV k n t s π ∂(uniformInjectionMeasure k n) ≤
        ∫ π, dependentPlanarMatchingRV k n π ∂(uniformInjectionMeasure k n) :=
      integral_mono (integrable_segmentedHitCountRV k n t s)
        (integrable_dependentPlanarMatchingRV k n) segmentedHitCountRV_le_dependentPlanarMatchingRV
    have h17 : 0 ≤ 17 / Real.sqrt n := by positivity
    nlinarith
  set μ_low : ℝ := (1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n
  have hμ_pos : 0 < μ_low := by
    have h17 : 17 / Real.sqrt n ≤ 17 / 10000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt_ge
    dsimp only [μ_low]
    nlinarith
  have hμ_le_xt : μ_low ≤ ∫ π, segmentedHitCountRV k n t s π ∂(uniformInjectionMeasure k n) := by
    have h17 : 0 ≤ 17 / Real.sqrt n := by positivity
    dsimp only [μ_low]
    nlinarith
  have hsn_le : s * n ≤ k * t := hs_def ▸ Nat.div_mul_le_self (k * t) n
  have hvar_le : variance (segmentedHitCountRV k n t s) (uniformInjectionMeasure k n) ≤
      D * (Real.sqrt n + (n : ℝ) ^ 2 / (k : ℝ)) :=
    variance_segmentedHitCountRV_le zero_lt_one ht1 htn hnk hs1 hsn_le
      (by linarith : (1 : ℝ) * Real.sqrt n ≤ (t : ℝ)) ht_le
  set mX : ℝ := ∫ π, segmentedHitCountRV k n t s π ∂(uniformInjectionMeasure k n)
  have hmX_ge : (633 / 1000 : ℝ) * Real.sqrt n ≤ mX := hmean_xt
  have hmX_le : mX ≤ Real.sqrt n := by
    have hpt : ∀ π, segmentedHitCountRV k n t s π ≤ Real.sqrt n := fun π ↦ by
      have h1 := segmentedHitCountRV_le_min (k := k) (n := n) (t := t) (s := s) π
      have h2 : ((min (n / t) (k / s) : ℕ) : ℝ) ≤ (n / t : ℕ) :=
        Nat.cast_le.mpr (min_le_left _ _)
      have h3 : ((n / t : ℕ) : ℝ) ≤ (n : ℝ) / (t : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr ht1)]
        exact_mod_cast Nat.div_mul_le_self n t
      have h4 : (n : ℝ) / (t : ℝ) ≤ Real.sqrt n := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr ht1)]
        have hnsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        nlinarith
      linarith
    calc
      mX ≤ ∫ _π, Real.sqrt n ∂(uniformInjectionMeasure k n) :=
          integral_mono (integrable_segmentedHitCountRV k n t s) (integrable_const _) hpt
      _ = Real.sqrt n := by simp
  have hpz_tail := nine_eighths_pz_tail hnk hn_pos hk_pos hsqrt_ge hD_pos hε₀_pos hε₀_le_half
    hε₀_le_ε rfl rfl hμ_pos hμ_le_xt rfl hmX_ge hmX_le hvar_le
  have hcheb_tail := nine_eighths_cheb_tail hnk hn_pos hk_pos hsqrt_ge hsqrt_pos hε₀_pos
    hε₀_le_half hε₀_le_ε rfl rfl he_lb he_ub rfl hmX_ge hvar_le
  have hmin_ge : 1 - min D₀ (C₂ / Real.sqrt n + C₂ * (n : ℝ) / (k : ℝ)) ≤
      (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k |
        (1 - ε) * μ_low ≤ dependentPlanarMatchingRV k n π} := by
    by_cases hle : D₀ ≤ C₂ / Real.sqrt n + C₂ * (n : ℝ) / (k : ℝ)
    · rwa [min_eq_left hle]
    · rw [min_eq_right (not_le.mp hle).le]
      exact hcheb_tail
  exact ⟨hmean_xt, hmean_tn, hmin_ge⟩

end LowerBounds

end Papers.arxiv_2301_04798
