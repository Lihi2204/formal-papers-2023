module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Tobias Friedrich,
   Maximilian Katzmann, Janosch Ruff, Ziena Zeif, "On the Giant Component of Geometric
   Inhomogeneous Random Graphs", arXiv:2306.09506, https://arxiv.org/abs/2306.09506. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09506.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2306_09506.PoissonThinning

/-!
# Layer Paths in Threshold GIRGs (Lemma 1, `arXiv:2306.09506`)

This module formalizes Section 3.1 (`sec:layer-paths`, lines 403–530) of Bläsius, Friedrich,
Katzmann, Ruff, and Zeif, *On the Giant Component of Geometric Inhomogeneous Random Graphs*
(`arXiv:2306.09506`), including **Lemma 1**.

## Main definitions

* `Papers.arxiv_2306_09506.layerInterval`: the $\ell$-th weight layer interval
  $[e^{\ell / 2}, e^{(\ell + 1) / 2})$.
* `Papers.arxiv_2306_09506.weightLayer`: the layer index $\lfloor 2 \log w \rfloor$ of a weight
  $w \ge 1$.
* `Papers.arxiv_2306_09506.layerRadius`: the guaranteed step radius
  $\Delta_\ell = (\lambda e^\ell / n)^{1 / d}$.
* `Papers.arxiv_2306_09506.coreThreshold`, `Papers.arxiv_2306_09506.coreTargetLayer`: the
  core weight threshold $\sqrt{n / \lambda}$ and target layer $\lceil \log(n / \lambda) \rceil$.
* `Papers.arxiv_2306_09506.HasLayerPathTo`: existence of a layer path in $G \cup \{v_0\}$ from
  $v_0$ to target layer $L$.
* `Papers.arxiv_2306_09506.HasTightLayerPath`: existence of a $\Delta_\ell$-bounded layer path
  starting at position $x_0$ at layer $\ell_0$ and ending in layer $L$ (used both to prove
  Lemma 1 and to control geometric deviation in Lemma 3).

## Main results

* `Papers.arxiv_2306_09506.prob_hasTightLayerPath_ge`: uniform non-vanishing lower bound
  $p_{\mathrm{layer}}(\tau, \lambda) > 0$ on the probability of a $\Delta_\ell$-bounded layer
  path from any $(x_0, \ell_0)$ to any target layer $L \le \lceil \log(n / \lambda) \rceil$.
* `Papers.arxiv_2306_09506.lemma_layer_path`: **Lemma 1** (`lem:layer-path`) — any non-core
  vertex $v$ in a threshold GIRG has a layer path to layer $\lceil \log(n / \lambda) \rceil$ with
  non-vanishing probability bounded below by a positive constant independent of $n$ and $v$.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_09506

/-! ### Weight layers, core threshold, and layer paths -/

/-- The $\ell$-th weight layer interval $[e^{\ell / 2}, e^{(\ell + 1) / 2})$. -/
noncomputable def layerInterval (ℓ : ℕ) : Set ℝ :=
  Set.Ico (Real.exp ((ℓ : ℝ) / 2)) (Real.exp (((ℓ : ℝ) + 1) / 2))

/-- Interval formula for `layerInterval`. -/
theorem layerInterval_eq (ℓ : ℕ) :
    layerInterval ℓ = Set.Ico (Real.exp ((ℓ : ℝ) / 2)) (Real.exp (((ℓ : ℝ) + 1) / 2)) := by
  rfl

/-- Membership characterization for `layerInterval`. -/
theorem mem_layerInterval_iff {ℓ : ℕ} {w : ℝ} :
    w ∈ layerInterval ℓ ↔ Real.exp ((ℓ : ℝ) / 2) ≤ w ∧ w < Real.exp (((ℓ : ℝ) + 1) / 2) := by
  rfl

/-- `layerInterval ℓ` is measurable. -/
@[measurability]
theorem measurableSet_layerInterval (ℓ : ℕ) : MeasurableSet (layerInterval ℓ) :=
  measurableSet_Ico

/-- The layer index $\lfloor 2 \log w \rfloor$ of a vertex with weight $w$. -/
noncomputable def weightLayer (w : ℝ) : ℕ :=
  Nat.floor (2 * Real.log w)

/-- Every weight `w ≥ 1` belongs to `layerInterval (weightLayer w)`. -/
theorem mem_layerInterval_weightLayer {w : ℝ} (hw : 1 ≤ w) :
    w ∈ layerInterval (weightLayer w) := by
  have hwpos : 0 < w := lt_of_lt_of_le zero_lt_one hw
  have hlog : 0 ≤ 2 * Real.log w := mul_nonneg zero_le_two (Real.log_nonneg hw)
  have hlo : (weightLayer w : ℝ) ≤ 2 * Real.log w := Nat.floor_le hlog
  have hhi : 2 * Real.log w < (weightLayer w : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · calc Real.exp ((weightLayer w : ℝ) / 2)
        ≤ Real.exp (Real.log w) := Real.exp_le_exp.mpr (by linarith)
      _ = w := Real.exp_log hwpos
  · calc w = Real.exp (Real.log w) := (Real.exp_log hwpos).symm
      _ < Real.exp (((weightLayer w : ℝ) + 1) / 2) := Real.exp_lt_exp.mpr (by linarith)

/-- Membership in `layerInterval ℓ` uniquely determines `weightLayer w = ℓ`. -/
theorem weightLayer_eq_of_mem {w : ℝ} {ℓ : ℕ} (h : w ∈ layerInterval ℓ) :
    weightLayer w = ℓ := by
  have hwpos : 0 < w := lt_of_lt_of_le (Real.exp_pos _) h.1
  have h1 : (ℓ : ℝ) / 2 ≤ Real.log w := by
    rw [Real.le_log_iff_exp_le hwpos]
    exact h.1
  have h2 : Real.log w < ((ℓ : ℝ) + 1) / 2 := by
    rw [Real.log_lt_iff_lt_exp hwpos]
    exact h.2
  have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
  exact (Nat.floor_eq_iff (by linarith)).mpr ⟨by linarith, by linarith⟩

/-- Distinct layers are pairwise disjoint. -/
theorem pairwise_disjoint_layerInterval : Pairwise fun ℓ₁ ℓ₂ : ℕ ↦
    Disjoint (layerInterval ℓ₁) (layerInterval ℓ₂) := by
  intro ℓ₁ ℓ₂ hne
  rw [Set.disjoint_left]
  intro w h1 h2
  exact hne ((weightLayer_eq_of_mem h1).symm.trans (weightLayer_eq_of_mem h2))

/-- The guaranteed connection radius $\Delta_\ell = (\lambda e^\ell / n)^{1 / d}$ from layer
$\ell$ to layer $\ell + 1$. -/
noncomputable def layerRadius (n : ℝ) (d : ℕ) (lam : ℝ) (ℓ : ℕ) : ℝ :=
  (lam * Real.exp (ℓ : ℝ) / n) ^ (1 / (d : ℝ))

/-- Formula for `layerRadius`. -/
theorem layerRadius_eq (n : ℝ) (d : ℕ) (lam : ℝ) (ℓ : ℕ) :
    layerRadius n d lam ℓ = (lam * Real.exp (ℓ : ℝ) / n) ^ (1 / (d : ℝ)) := by
  rfl

/-- `layerRadius` is strictly positive for `n > 0`, `lam > 0`. -/
theorem layerRadius_pos {n lam : ℝ} (hn : 0 < n) (hlam : 0 < lam) (d ℓ : ℕ) :
    0 < layerRadius n d lam ℓ := by
  unfold layerRadius
  exact Real.rpow_pos_of_pos (div_pos (mul_pos hlam (Real.exp_pos _)) hn) _

/-- Two vertices `u ∈ layerInterval ℓ` and `v ∈ layerInterval (ℓ + 1)` with distance at most
`layerRadius n d lam ℓ` satisfy the threshold GIRG adjacency condition. -/
theorem layerRadius_le_thresholdRadius {n lam : ℝ} {d ℓ : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hlam : 0 < lam) {w₁ w₂ : ℝ} (h1 : Real.exp ((ℓ : ℝ) / 2) ≤ w₁)
    (h2 : Real.exp ((ℓ : ℝ) / 2) ≤ w₂) :
    layerRadius n d lam ℓ ≤ thresholdRadius n d lam w₁ w₂ := by
  rw [layerRadius, thresholdRadius_eq]
  have hd_nonneg : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  refine Real.rpow_le_rpow (by positivity) ?_ hd_nonneg
  refine div_le_div_of_nonneg_right ?_ hn.le
  have hexp : Real.exp (ℓ : ℝ) = Real.exp ((ℓ : ℝ) / 2) * Real.exp ((ℓ : ℝ) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul h1 h2 (Real.exp_pos _).le (le_trans (Real.exp_pos _).le h1)) hlam.le

/-- The core weight threshold $\sqrt{n / \lambda}$. -/
noncomputable def coreThreshold (n lam : ℝ) : ℝ :=
  Real.sqrt (n / lam)

/-- Formula for `coreThreshold`. -/
theorem coreThreshold_eq (n lam : ℝ) : coreThreshold n lam = Real.sqrt (n / lam) := by
  rfl

/-- The core target layer $\lceil \log(n / \lambda) \rceil$. -/
noncomputable def coreTargetLayer (n lam : ℝ) : ℕ :=
  Nat.ceil (Real.log (n / lam))

/-- Formula for `coreTargetLayer`. -/
theorem coreTargetLayer_eq (n lam : ℝ) :
    coreTargetLayer n lam = Nat.ceil (Real.log (n / lam)) := by
  rfl

/-- Every vertex in `layerInterval (coreTargetLayer n lam)` belongs to the core (weight at least
$\sqrt{n / \lambda}$). -/
theorem coreThreshold_le_of_mem_coreTargetLayer {n lam w : ℝ} (hn : 0 < n) (hlam : 0 < lam)
    (hw : w ∈ layerInterval (coreTargetLayer n lam)) :
    coreThreshold n lam ≤ w := by
  have hdiv : 0 < n / lam := div_pos hn hlam
  have hceil : Real.log (n / lam) ≤ (coreTargetLayer n lam : ℝ) := Nat.le_ceil _
  calc coreThreshold n lam
      = Real.sqrt (n / lam) := rfl
    _ = Real.exp (Real.log (n / lam) / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hdiv, mul_one_div]
    _ ≤ Real.exp ((coreTargetLayer n lam : ℝ) / 2) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ w := hw.1

/-- Any non-core vertex (`1 ≤ w < coreThreshold n lam`) has layer strictly below
`coreTargetLayer n lam`. -/
theorem weightLayer_lt_coreTargetLayer {n lam w : ℝ} (hn : 0 < n) (hlam : 0 < lam)
    (hw1 : 1 ≤ w) (hwc : w < coreThreshold n lam) :
    weightLayer w < coreTargetLayer n lam := by
  have hdiv : 0 < n / lam := div_pos hn hlam
  have hwpos : 0 < w := lt_of_lt_of_le zero_lt_one hw1
  have hmem := mem_layerInterval_weightLayer hw1
  have hlt : Real.exp ((weightLayer w : ℝ) / 2) < Real.exp (Real.log (n / lam) / 2) := by
    have hsq : coreThreshold n lam = Real.exp (Real.log (n / lam) / 2) := by
      rw [coreThreshold, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hdiv, mul_one_div]
    exact lt_of_le_of_lt hmem.1 (hsq ▸ hwc)
  have hlog : (weightLayer w : ℝ) < Real.log (n / lam) := by
    have := Real.exp_lt_exp.mp hlt
    linarith
  have hceil : (weightLayer w : ℝ) < (coreTargetLayer n lam : ℝ) :=
    lt_of_lt_of_le hlog (Nat.le_ceil _)
  exact_mod_cast hceil

/-- For any layer `ℓ < coreTargetLayer n lam`, the step radius `layerRadius n d lam ℓ` is strictly
less than `1`. -/
theorem layerRadius_lt_one {n lam : ℝ} {d ℓ : ℕ} (hd : 0 < d) (hn : 0 < n) (hlam : 0 < lam)
    (hℓ : ℓ < coreTargetLayer n lam) :
    layerRadius n d lam ℓ < 1 := by
  have hlog : (ℓ : ℝ) < Real.log (n / lam) := by
    by_contra hle
    push Not at hle
    have hce : coreTargetLayer n lam ≤ ℓ := Nat.ceil_le.mpr hle
    omega
  have hexp : Real.exp (ℓ : ℝ) < n / lam := (Real.lt_log_iff_exp_lt (div_pos hn hlam)).mp hlog
  have hfrac : lam * Real.exp (ℓ : ℝ) / n < 1 := by
    rw [div_lt_one hn]
    have := (lt_div_iff₀ hlam).mp hexp
    linarith
  unfold layerRadius
  have hd_pos : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  calc (lam * Real.exp (ℓ : ℝ) / n) ^ (1 / (d : ℝ))
      < 1 ^ (1 / (d : ℝ)) := Real.rpow_lt_rpow (by positivity) hfrac hd_pos
    _ = 1 := Real.one_rpow _

/-- Existence of a layer path in $G \cup \{v_0\}$ from vertex $v_0 = (x_0, w_0)$ (starting at
layer $\ell_0 = \mathrm{weightLayer}\, w_0$) to target layer $L \ge \ell_0$: a sequence of
vertices $v_1 \in V_{\ell_0 + 1}, \dots, v_{L - \ell_0} \in V_L$ from `pts` with each consecutive
pair adjacent in the threshold GIRG. -/
def HasLayerPathTo (n : ℝ) (d : ℕ) (lam : ℝ) (v₀ : VertexState d) (L : ℕ)
    (pts : PointList (VertexState d)) : Prop :=
  ∃ idx : Fin (L - weightLayer v₀.2) → Fin pts.1,
    (∀ t : Fin (L - weightLayer v₀.2),
      (pts.2 (idx t)).2 ∈ layerInterval (weightLayer v₀.2 + t.1 + 1)) ∧
    (∀ h : 0 < L - weightLayer v₀.2,
      dist v₀.1 (pts.2 (idx ⟨0, h⟩)).1 ≤ thresholdRadius n d lam v₀.2 (pts.2 (idx ⟨0, h⟩)).2) ∧
    (∀ t : ℕ, ∀ ht : t + 1 < L - weightLayer v₀.2,
      dist (pts.2 (idx ⟨t, Nat.lt_of_succ_lt ht⟩)).1 (pts.2 (idx ⟨t + 1, ht⟩)).1 ≤
        thresholdRadius n d lam (pts.2 (idx ⟨t, Nat.lt_of_succ_lt ht⟩)).2
          (pts.2 (idx ⟨t + 1, ht⟩)).2)

/-- Characterization of `HasLayerPathTo`. -/
theorem hasLayerPathTo_iff (n : ℝ) (d : ℕ) (lam : ℝ) (v₀ : VertexState d) (L : ℕ)
    (pts : PointList (VertexState d)) :
    HasLayerPathTo n d lam v₀ L pts ↔
      ∃ idx : Fin (L - weightLayer v₀.2) → Fin pts.1,
        (∀ t : Fin (L - weightLayer v₀.2),
          (pts.2 (idx t)).2 ∈ layerInterval (weightLayer v₀.2 + t.1 + 1)) ∧
        (∀ h : 0 < L - weightLayer v₀.2,
          dist v₀.1 (pts.2 (idx ⟨0, h⟩)).1 ≤
            thresholdRadius n d lam v₀.2 (pts.2 (idx ⟨0, h⟩)).2) ∧
        (∀ t : ℕ, ∀ ht : t + 1 < L - weightLayer v₀.2,
          dist (pts.2 (idx ⟨t, Nat.lt_of_succ_lt ht⟩)).1 (pts.2 (idx ⟨t + 1, ht⟩)).1 ≤
            thresholdRadius n d lam (pts.2 (idx ⟨t, Nat.lt_of_succ_lt ht⟩)).2
              (pts.2 (idx ⟨t + 1, ht⟩)).2) := by
  rfl

/-- Existence of a $\Delta_\ell$-bounded (tight) layer path of length `k` starting from position
`x₀` at layer `ℓ₀` to layer `ℓ₀ + k`, where every step `t` moves by at most
`layerRadius n d lam (ℓ₀ + t)`. -/
def HasTightLayerPath (n : ℝ) (d : ℕ) (lam : ℝ) (x₀ : Fin d → ℝ) (ℓ₀ k : ℕ)
    (pts : PointList (VertexState d)) : Prop :=
  ∃ idx : Fin k → Fin pts.1,
    (∀ t : Fin k, (pts.2 (idx t)).2 ∈ layerInterval (ℓ₀ + t.1 + 1)) ∧
    (∀ h : 0 < k, dist x₀ (pts.2 (idx ⟨0, h⟩)).1 ≤ layerRadius n d lam ℓ₀) ∧
    (∀ t : ℕ, ∀ ht : t + 1 < k,
      dist (pts.2 (idx ⟨t, Nat.lt_of_succ_lt ht⟩)).1 (pts.2 (idx ⟨t + 1, ht⟩)).1 ≤
        layerRadius n d lam (ℓ₀ + t + 1))

/-- Characterization of `HasTightLayerPath`. -/
theorem hasTightLayerPath_iff (n : ℝ) (d : ℕ) (lam : ℝ) (x₀ : Fin d → ℝ) (ℓ₀ k : ℕ)
    (pts : PointList (VertexState d)) :
    HasTightLayerPath n d lam x₀ ℓ₀ k pts ↔
      ∃ idx : Fin k → Fin pts.1,
        (∀ t : Fin k, (pts.2 (idx t)).2 ∈ layerInterval (ℓ₀ + t.1 + 1)) ∧
        (∀ h : 0 < k, dist x₀ (pts.2 (idx ⟨0, h⟩)).1 ≤ layerRadius n d lam ℓ₀) ∧
        (∀ t : ℕ, ∀ ht : t + 1 < k,
          dist (pts.2 (idx ⟨t, Nat.lt_of_succ_lt ht⟩)).1 (pts.2 (idx ⟨t + 1, ht⟩)).1 ≤
            layerRadius n d lam (ℓ₀ + t + 1)) := by
  rfl

/-- A tight layer path from `v₀.1` at layer `weightLayer v₀.2` of length `L - weightLayer v₀.2`
yields a valid threshold-GIRG layer path `HasLayerPathTo n d lam v₀ L pts`. -/
theorem HasTightLayerPath.to_hasLayerPathTo {n lam : ℝ} {d L : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hlam : 0 < lam) {v₀ : VertexState d} (hw₀ : 1 ≤ v₀.2)
    {pts : PointList (VertexState d)}
    (h : HasTightLayerPath n d lam v₀.1 (weightLayer v₀.2) (L - weightLayer v₀.2) pts) :
    HasLayerPathTo n d lam v₀ L pts := by
  rcases h with ⟨idx, hlayer, hstep0, hstep⟩
  refine ⟨idx, hlayer, ?_, ?_⟩
  · intro hpos
    have hv0 := (mem_layerInterval_weightLayer hw₀).1
    have hv1 : Real.exp ((weightLayer v₀.2 : ℝ) / 2) ≤ (pts.2 (idx ⟨0, hpos⟩)).2 := by
      have hmem := (hlayer ⟨0, hpos⟩).1
      refine le_trans (Real.exp_le_exp.mpr ?_) hmem
      push_cast
      linarith
    exact (hstep0 hpos).trans (layerRadius_le_thresholdRadius hd hn hlam hv0 hv1)
  · intro t ht
    have ht0 := (hlayer ⟨t, Nat.lt_of_succ_lt ht⟩).1
    have ht1 : Real.exp (((weightLayer v₀.2 + t + 1 : ℕ) : ℝ) / 2) ≤
        (pts.2 (idx ⟨t + 1, ht⟩)).2 := by
      have hmem := (hlayer ⟨t + 1, ht⟩).1
      refine le_trans (Real.exp_le_exp.mpr ?_) hmem
      push_cast
      linarith
    exact (hstep t ht).trans (layerRadius_le_thresholdRadius hd hn hlam ht0 ht1)

/-- Measurability of the event `HasTightLayerPath n d lam x₀ ℓ₀ k` on
`PointList (VertexState d)`. -/
@[measurability]
theorem measurableSet_hasTightLayerPath (n : ℝ) (d : ℕ) (lam : ℝ)
    (x₀ : Fin d → ℝ) (ℓ₀ k : ℕ) :
    MeasurableSet {pts : PointList (VertexState d) | HasTightLayerPath n d lam x₀ ℓ₀ k pts} := by
  rw [measurableSet_pointList_iff]
  intro m
  change MeasurableSet {x : Fin m → VertexState d | HasTightLayerPath n d lam x₀ ℓ₀ k ⟨m, x⟩}
  have heq : {x : Fin m → VertexState d | HasTightLayerPath n d lam x₀ ℓ₀ k ⟨m, x⟩} =
      ⋃ idx : Fin k → Fin m,
        (⋂ t : Fin k, (fun x : Fin m → VertexState d ↦ (x (idx t)).2) ⁻¹'
            layerInterval (ℓ₀ + t.1 + 1)) ∩
        ((⋂ h : 0 < k, {x : Fin m → VertexState d |
            dist x₀ (x (idx ⟨0, h⟩)).1 ≤ layerRadius n d lam ℓ₀}) ∩
          ⋂ t : ℕ, ⋂ ht : t + 1 < k,
            {x : Fin m → VertexState d |
              dist (x (idx ⟨t, Nat.lt_of_succ_lt ht⟩)).1 (x (idx ⟨t + 1, ht⟩)).1 ≤
                layerRadius n d lam (ℓ₀ + t + 1)}) := by
    ext x
    simp only [Set.mem_ofPred_eq, HasTightLayerPath, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage]
  rw [heq]
  refine MeasurableSet.iUnion fun idx ↦ MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · refine MeasurableSet.iInter fun t ↦ ?_
    exact (measurable_snd.comp (measurable_pi_apply (idx t))) (measurableSet_layerInterval _)
  · refine MeasurableSet.iInter fun h ↦ ?_
    exact measurableSet_le
      (continuous_dist.measurable.comp
        (measurable_const.prodMk (measurable_fst.comp (measurable_pi_apply (idx ⟨0, h⟩)))))
      measurable_const
  · refine MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun ht ↦ ?_
    exact measurableSet_le
      (continuous_dist.measurable.comp
        ((measurable_fst.comp (measurable_pi_apply (idx ⟨t, Nat.lt_of_succ_lt ht⟩))).prodMk
          (measurable_fst.comp (measurable_pi_apply (idx ⟨t + 1, ht⟩)))))
      measurable_const

/-- Measurability of `HasLayerPathTo n d lam v₀ L` on `PointList (VertexState d)`. -/
@[measurability]
theorem measurableSet_hasLayerPathTo (n : ℝ) (d : ℕ) (lam : ℝ)
    (v₀ : VertexState d) (L : ℕ) :
    MeasurableSet {pts : PointList (VertexState d) | HasLayerPathTo n d lam v₀ L pts} := by
  rw [measurableSet_pointList_iff]
  intro m
  let k := L - weightLayer v₀.2
  change MeasurableSet {x : Fin m → VertexState d | HasLayerPathTo n d lam v₀ L ⟨m, x⟩}
  have heq : {x : Fin m → VertexState d | HasLayerPathTo n d lam v₀ L ⟨m, x⟩} =
      ⋃ idx : Fin k → Fin m,
        (⋂ t : Fin k, (fun x : Fin m → VertexState d ↦ (x (idx t)).2) ⁻¹'
            layerInterval (weightLayer v₀.2 + t.1 + 1)) ∩
        ((⋂ h : 0 < k, {x : Fin m → VertexState d |
            dist v₀.1 (x (idx ⟨0, h⟩)).1 ≤ thresholdRadius n d lam v₀.2 (x (idx ⟨0, h⟩)).2}) ∩
          ⋂ t : ℕ, ⋂ ht : t + 1 < k,
            {x : Fin m → VertexState d |
              dist (x (idx ⟨t, Nat.lt_of_succ_lt ht⟩)).1 (x (idx ⟨t + 1, ht⟩)).1 ≤
                thresholdRadius n d lam (x (idx ⟨t, Nat.lt_of_succ_lt ht⟩)).2
                  (x (idx ⟨t + 1, ht⟩)).2}) := by
    ext x
    simp only [Set.mem_ofPred_eq, HasLayerPathTo, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage, k]
  rw [heq]
  refine MeasurableSet.iUnion fun idx ↦ MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · refine MeasurableSet.iInter fun t ↦ ?_
    exact (measurable_snd.comp (measurable_pi_apply (idx t))) (measurableSet_layerInterval _)
  · refine MeasurableSet.iInter fun h ↦ ?_
    have h1 : Measurable fun x : Fin m → VertexState d ↦ dist v₀.1 (x (idx ⟨0, h⟩)).1 :=
      continuous_dist.measurable.comp
        (measurable_const.prodMk (measurable_fst.comp (measurable_pi_apply (idx ⟨0, h⟩))))
    have h2 : Measurable fun x : Fin m → VertexState d ↦
        thresholdRadius n d lam v₀.2 (x (idx ⟨0, h⟩)).2 := by
      simp_rw [thresholdRadius_eq]
      exact (((measurable_const.mul
        (measurable_snd.comp (measurable_pi_apply (idx ⟨0, h⟩)))).div_const n).pow_const _)
    exact measurableSet_le h1 h2
  · refine MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun ht ↦ ?_
    have h1 : Measurable fun x : Fin m → VertexState d ↦
        dist (x (idx ⟨t, Nat.lt_of_succ_lt ht⟩)).1 (x (idx ⟨t + 1, ht⟩)).1 :=
      continuous_dist.measurable.comp
        ((measurable_fst.comp (measurable_pi_apply (idx ⟨t, Nat.lt_of_succ_lt ht⟩))).prodMk
          (measurable_fst.comp (measurable_pi_apply (idx ⟨t + 1, ht⟩))))
    have h2 : Measurable fun x : Fin m → VertexState d ↦
        thresholdRadius n d lam (x (idx ⟨t, Nat.lt_of_succ_lt ht⟩)).2
          (x (idx ⟨t + 1, ht⟩)).2 := by
      simp_rw [thresholdRadius_eq]
      exact (((measurable_const.mul
        (measurable_snd.comp (measurable_pi_apply (idx ⟨t, Nat.lt_of_succ_lt ht⟩)))).mul
        (measurable_snd.comp (measurable_pi_apply (idx ⟨t + 1, ht⟩)))).div_const n).pow_const _
    exact measurableSet_le h1 h2

/-! ### Analytic product bound (Steps 1–3 of Lemma 1) -/

/-- Positive layer-rate constant
$c_1(\tau, \lambda) = \lambda (e^{-(\tau - 1)/2} - e^{-(\tau - 1)})$. -/
noncomputable def layerRateConst (τ lam : ℝ) : ℝ :=
  lam * (Real.exp (-((τ - 1) / 2)) - Real.exp (-(τ - 1)))

/-- `layerRateConst τ lam > 0` whenever `1 < τ` and `0 < lam`. -/
theorem layerRateConst_pos {τ lam : ℝ} (hτ : 1 < τ) (hlam : 0 < lam) :
    0 < layerRateConst τ lam := by
  unfold layerRateConst
  have hlt : Real.exp (-(τ - 1)) < Real.exp (-((τ - 1) / 2)) :=
    Real.exp_lt_exp.mpr (by linarith)
  exact mul_pos hlam (sub_pos.mpr hlt)

/-- Elementary Weierstrass product lower bound: for `a i ∈ [0, 1]`,
`1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i)`. -/
private theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    have hax0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hax1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have ih' := ih (fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi))
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hxs, Finset.prod_insert hxs]
    nlinarith

/-- Product of numbers in `[0, 1]` is at most `1`. -/
private theorem prod_le_one_of_mem_Icc {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.prod_insert hxs]
    have hx0 := h0 x (Finset.mem_insert_self x s)
    have hx1 := h1 x (Finset.mem_insert_self x s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- The series $\sum_{\ell = 0}^\infty \exp(-c_1 e^{\ell(3-\tau)/2})$ converges for `c_1 > 0` and
`τ < 3`. -/
private theorem summable_exp_neg_exp_layer {c₁ τ : ℝ} (hc₁ : 0 < c₁) (hτ3 : τ < 3) :
    Summable fun ℓ : ℕ ↦ Real.exp (-c₁ * Real.exp ((ℓ : ℝ) * (3 - τ) / 2)) := by
  set α : ℝ := (3 - τ) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  have hpos : 0 < c₁ * α ^ 2 / 4 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (c₁ * α ^ 2 / 4))
  have hgeom : Summable fun ℓ : ℕ ↦ (Real.exp (-1)) ^ (ℓ + N) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (by rw [Real.exp_lt_one_iff]; norm_num)).comp_injective (add_left_injective N)
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hgeom
  have hk_cast : ((k + N : ℕ) : ℝ) * (3 - τ) / 2 = ((k + N : ℕ) : ℝ) * α := by
    dsimp [α]; ring
  rw [hk_cast]
  have hy_nonneg : 0 ≤ ((k + N : ℕ) : ℝ) * α / 2 := by positivity
  have hexp_sq : (((k + N : ℕ) : ℝ) * α / 2) ^ 2 ≤ Real.exp (((k + N : ℕ) : ℝ) * α) := by
    have h1 : ((k + N : ℕ) : ℝ) * α / 2 ≤ Real.exp (((k + N : ℕ) : ℝ) * α / 2) := by
      linarith [Real.add_one_le_exp (((k + N : ℕ) : ℝ) * α / 2)]
    have h2 : Real.exp (((k + N : ℕ) : ℝ) * α) =
        Real.exp (((k + N : ℕ) : ℝ) * α / 2) * Real.exp (((k + N : ℕ) : ℝ) * α / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2, sq]
    exact mul_le_mul h1 h1 hy_nonneg (Real.exp_pos _).le
  have hNge : 1 ≤ (c₁ * α ^ 2 / 4) * ((k + N : ℕ) : ℝ) := by
    have h1 : 1 / (c₁ * α ^ 2 / 4) ≤ ((k + N : ℕ) : ℝ) := by
      have : (N : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N k
      linarith
    have h2 := (div_le_iff₀ hpos).mp h1
    linarith
  have hmain : ((k + N : ℕ) : ℝ) ≤ c₁ * Real.exp (((k + N : ℕ) : ℝ) * α) := by
    have hmul : (c₁ * α ^ 2 / 4) * ((k + N : ℕ) : ℝ) ^ 2 ≤
        c₁ * Real.exp (((k + N : ℕ) : ℝ) * α) := by
      calc (c₁ * α ^ 2 / 4) * ((k + N : ℕ) : ℝ) ^ 2
          = c₁ * (((k + N : ℕ) : ℝ) * α / 2) ^ 2 := by ring
        _ ≤ c₁ * Real.exp (((k + N : ℕ) : ℝ) * α) :=
            mul_le_mul_of_nonneg_left hexp_sq hc₁.le
    calc ((k + N : ℕ) : ℝ)
        = 1 * ((k + N : ℕ) : ℝ) := (one_mul _).symm
      _ ≤ ((c₁ * α ^ 2 / 4) * ((k + N : ℕ) : ℝ)) * ((k + N : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hNge (Nat.cast_nonneg _)
      _ = (c₁ * α ^ 2 / 4) * ((k + N : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ c₁ * Real.exp (((k + N : ℕ) : ℝ) * α) := hmul
  have hpow : (Real.exp (-1)) ^ (k + N) = Real.exp (-((k + N : ℕ) : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hpow]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Existence of a uniform positive lower bound on all finite products of the layer-step
probabilities $1 - \exp(-c_1 e^{\ell(3-\tau)/2})$. -/
private theorem exists_layerPathProbLower_aux {τ lam : ℝ} (hτ : 1 < τ) (hτ3 : τ < 3)
    (hlam : 0 < lam) :
    ∃ p > 0, ∀ ℓ₀ k : ℕ,
      p ≤ ∏ t ∈ Finset.range k,
        (1 - Real.exp (-layerRateConst τ lam * Real.exp (((ℓ₀ + t : ℕ) : ℝ) * (3 - τ) / 2))) := by
  set a : ℕ → ℝ := fun ℓ ↦
    Real.exp (-layerRateConst τ lam * Real.exp ((ℓ : ℝ) * (3 - τ) / 2))
  have hc₁ : 0 < layerRateConst τ lam := layerRateConst_pos hτ hlam
  have ha_pos : ∀ ℓ, 0 < a ℓ := fun _ ↦ Real.exp_pos _
  have ha_lt_one : ∀ ℓ, a ℓ < 1 := fun ℓ ↦ by
    dsimp [a]
    rw [Real.exp_lt_one_iff]
    have : 0 < layerRateConst τ lam * Real.exp ((ℓ : ℝ) * (3 - τ) / 2) :=
      mul_pos hc₁ (Real.exp_pos _)
    linarith
  have hsum : Summable a := summable_exp_neg_exp_layer hc₁ hτ3
  have htend := hsum.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨c, hc⟩ := htend (1 / 2) (by norm_num)
  have htail : (∑' ℓ, a ℓ) - ∑ ℓ ∈ Finset.range c, a ℓ ≤ 1 / 2 := by
    have hdist := hc c le_rfl
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  refine ⟨(∏ ℓ ∈ Finset.range c, (1 - a ℓ)) * (1 / 2), ?_, fun ℓ₀ k ↦ ?_⟩
  · refine mul_pos (Finset.prod_pos fun ℓ _ ↦ sub_pos.mpr (ha_lt_one ℓ)) (by norm_num)
  · set I : Finset ℕ := (Finset.range k).image (fun t ↦ ℓ₀ + t)
    have hprod_eq : (∏ t ∈ Finset.range k, (1 - a (ℓ₀ + t))) = ∏ ℓ ∈ I, (1 - a ℓ) := by
      rw [Finset.prod_image]
      intro x _ y _ hxy
      dsimp only at hxy
      omega
    rw [hprod_eq]
    set I₁ : Finset ℕ := I.filter (· < c)
    set I₂ : Finset ℕ := I.filter (fun ℓ ↦ ¬(ℓ < c))
    have hsplit : (∏ ℓ ∈ I, (1 - a ℓ)) = (∏ ℓ ∈ I₁, (1 - a ℓ)) * (∏ ℓ ∈ I₂, (1 - a ℓ)) :=
      (Finset.prod_filter_mul_prod_filter_not I (· < c) (fun ℓ ↦ 1 - a ℓ)).symm
    rw [hsplit]
    have h1 : (∏ ℓ ∈ Finset.range c, (1 - a ℓ)) ≤ ∏ ℓ ∈ I₁, (1 - a ℓ) := by
      have hsub : I₁ ⊆ Finset.range c := fun ℓ hℓ ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hℓ).2
      rw [← Finset.prod_sdiff hsub]
      have hfac_le : (∏ ℓ ∈ Finset.range c \ I₁, (1 - a ℓ)) ≤ 1 :=
        prod_le_one_of_mem_Icc _ _ (fun ℓ _ ↦ (sub_pos.mpr (ha_lt_one ℓ)).le)
          (fun ℓ _ ↦ by linarith [ha_pos ℓ])
      have hI1_nonneg : 0 ≤ ∏ ℓ ∈ I₁, (1 - a ℓ) :=
        Finset.prod_nonneg fun ℓ _ ↦ (sub_pos.mpr (ha_lt_one ℓ)).le
      nlinarith
    have h2 : (1 / 2 : ℝ) ≤ ∏ ℓ ∈ I₂, (1 - a ℓ) := by
      have hdisj : Disjoint (Finset.range c) I₂ := by
        rw [Finset.disjoint_left]
        intro ℓ hℓ1 hℓ2
        exact (Finset.mem_filter.mp hℓ2).2 (Finset.mem_range.mp hℓ1)
      have hsum_le : ∑ ℓ ∈ Finset.range c, a ℓ + ∑ ℓ ∈ I₂, a ℓ ≤ ∑' ℓ, a ℓ := by
        rw [← Finset.sum_union hdisj]
        exact hsum.sum_le_tsum (Finset.range c ∪ I₂) (fun ℓ _ ↦ (ha_pos ℓ).le)
      have hI2_le : ∑ ℓ ∈ I₂, a ℓ ≤ 1 / 2 := by linarith
      have hweier := one_sub_sum_le_prod_one_sub I₂ a (fun ℓ _ ↦ (ha_pos ℓ).le)
        (fun ℓ _ ↦ (ha_lt_one ℓ).le)
      linarith
    exact mul_le_mul h1 h2 (by norm_num)
      (Finset.prod_nonneg fun ℓ _ ↦ (sub_pos.mpr (ha_lt_one ℓ)).le)

/-- Uniform positive lower bound $p_{\mathrm{layer}}(\tau, \lambda) > 0$ on the probability of a
tight layer path of any length from any starting layer up to the core. -/
noncomputable def layerPathProbLower (τ lam : ℝ) : ℝ :=
  if h : 1 < τ ∧ τ < 3 ∧ 0 < lam then
    Classical.choose (exists_layerPathProbLower_aux h.1 h.2.1 h.2.2)
  else 0

/-- `layerPathProbLower τ lam` is strictly positive for `1 < τ < 3` and `0 < lam`. -/
theorem layerPathProbLower_pos {τ lam : ℝ} (hτ : 1 < τ) (hτ3 : τ < 3) (hlam : 0 < lam) :
    0 < layerPathProbLower τ lam := by
  have h : 1 < τ ∧ τ < 3 ∧ 0 < lam := ⟨hτ, hτ3, hlam⟩
  simp only [layerPathProbLower, h]
  exact (Classical.choose_spec (exists_layerPathProbLower_aux hτ hτ3 hlam)).1

/-- `layerPathProbLower τ lam` is at most every finite product of layer-step bounds. -/
theorem layerPathProbLower_le_prod {τ lam : ℝ} (hτ : 1 < τ) (hτ3 : τ < 3) (hlam : 0 < lam)
    (ℓ₀ k : ℕ) :
    layerPathProbLower τ lam ≤ ∏ t ∈ Finset.range k,
      (1 - Real.exp (-layerRateConst τ lam * Real.exp (((ℓ₀ + t : ℕ) : ℝ) * (3 - τ) / 2))) := by
  have h : 1 < τ ∧ τ < 3 ∧ 0 < lam := ⟨hτ, hτ3, hlam⟩
  simp only [layerPathProbLower, h]
  exact (Classical.choose_spec (exists_layerPathProbLower_aux hτ hτ3 hlam)).2 ℓ₀ k

/-! ### Structural properties and joint measurability of `HasTightLayerPath` -/

/-- Any point `pts.2 i` satisfying `P` appears in `filterPointList P pts`. -/
private theorem exists_filterPointList_eq {X : Type*} (P : X → Prop) (pts : PointList X)
    {i : Fin pts.1} (hi : P (pts.2 i)) :
    ∃ j : Fin (filterPointList P pts).1, (filterPointList P pts).2 j = pts.2 i := by
  classical
  let s : Finset (Fin pts.1) := Finset.univ.filter fun k ↦ P (pts.2 k)
  let j : Fin (filterPointList P pts).1 :=
    (s.orderIsoOfFin rfl).symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  refine ⟨j, ?_⟩
  change pts.2 ((s.orderIsoOfFin rfl) j).1 = pts.2 i
  simp [j]

/-- Filtering a point list to any predicate `P` that holds on all target layers
`ℓ₀ + 1, ..., ℓ₀ + k` preserves `HasTightLayerPath`. -/
theorem hasTightLayerPath_filter_iff {n lam : ℝ} {d ℓ₀ k : ℕ} {x₀ : Fin d → ℝ}
    {P : VertexState d → Prop}
    (hP : ∀ v : VertexState d, (∃ t : Fin k, v.2 ∈ layerInterval (ℓ₀ + t.1 + 1)) → P v)
    (pts : PointList (VertexState d)) :
    HasTightLayerPath n d lam x₀ ℓ₀ k (filterPointList P pts) ↔
      HasTightLayerPath n d lam x₀ ℓ₀ k pts := by
  constructor
  · rintro ⟨idx, hlayer, h0, hstep⟩
    let emb := filterIndexEmb P pts
    refine ⟨fun t ↦ emb (idx t), ?_, ?_, ?_⟩
    · intro t
      rw [← filterPointList_apply P pts (idx t)]
      exact hlayer t
    · intro hpos
      rw [← filterPointList_apply P pts (idx ⟨0, hpos⟩)]
      exact h0 hpos
    · intro t ht
      rw [← filterPointList_apply P pts (idx ⟨t, Nat.lt_of_succ_lt ht⟩),
        ← filterPointList_apply P pts (idx ⟨t + 1, ht⟩)]
      exact hstep t ht
  · rintro ⟨idx, hlayer, h0, hstep⟩
    choose idx' hval using fun t : Fin k ↦ exists_filterPointList_eq P pts (hP _ ⟨t, hlayer t⟩)
    refine ⟨idx', fun t ↦ ?_, fun hpos ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hval t]; exact hlayer t
    · rw [hval ⟨0, hpos⟩]; exact h0 hpos
    · rw [hval ⟨t, Nat.lt_of_succ_lt ht⟩, hval ⟨t + 1, ht⟩]; exact hstep t ht

/-- Every tight layer path of length `k` stays within distance
`∑ j ∈ Finset.range k, layerRadius n d lam (ℓ₀ + j)` of its starting position `x₀`. -/
theorem HasTightLayerPath.exists_bounded {n lam : ℝ} {d ℓ₀ k : ℕ}
    (hn : 0 < n) (hlam : 0 < lam) {x₀ : Fin d → ℝ} {pts : PointList (VertexState d)}
    (h : HasTightLayerPath n d lam x₀ ℓ₀ k pts) :
    ∃ idx : Fin k → Fin pts.1,
      (∀ t : Fin k, (pts.2 (idx t)).2 ∈ layerInterval (ℓ₀ + t.1 + 1)) ∧
      (∀ hpos : 0 < k, dist x₀ (pts.2 (idx ⟨0, hpos⟩)).1 ≤ layerRadius n d lam ℓ₀) ∧
      (∀ t : ℕ, ∀ ht : t + 1 < k,
        dist (pts.2 (idx ⟨t, Nat.lt_of_succ_lt ht⟩)).1 (pts.2 (idx ⟨t + 1, ht⟩)).1 ≤
          layerRadius n d lam (ℓ₀ + t + 1)) ∧
      (∀ t : Fin k,
        dist x₀ (pts.2 (idx t)).1 ≤ ∑ j ∈ Finset.range k, layerRadius n d lam (ℓ₀ + j)) := by
  rcases h with ⟨idx, hlayer, h0, hstep⟩
  refine ⟨idx, hlayer, h0, hstep, ?_⟩
  have hprefix : ∀ (m : ℕ) (hm : m < k),
      dist x₀ (pts.2 (idx ⟨m, hm⟩)).1 ≤
        ∑ j ∈ Finset.range (m + 1), layerRadius n d lam (ℓ₀ + j) := by
    intro m
    induction m with
    | zero =>
      intro hm
      simpa using h0 hm
    | succ m ih =>
      intro hm
      have hm' : m < k := Nat.lt_of_succ_lt hm
      rw [Finset.sum_range_succ]
      calc dist x₀ (pts.2 (idx ⟨m + 1, hm⟩)).1
          ≤ dist x₀ (pts.2 (idx ⟨m, hm'⟩)).1 +
              dist (pts.2 (idx ⟨m, hm'⟩)).1 (pts.2 (idx ⟨m + 1, hm⟩)).1 := dist_triangle _ _ _
        _ ≤ (∑ j ∈ Finset.range (m + 1), layerRadius n d lam (ℓ₀ + j)) +
              layerRadius n d lam (ℓ₀ + m + 1) := add_le_add (ih hm') (hstep m hm)
        _ = (∑ j ∈ Finset.range (m + 1), layerRadius n d lam (ℓ₀ + j)) +
              layerRadius n d lam (ℓ₀ + (m + 1)) := by ring_nf
  intro t
  refine (hprefix t.1 t.2).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono t.2) fun j _ _ ↦
    (layerRadius_pos hn hlam d (ℓ₀ + j)).le

/-- Safe `i`-th point extractor on `PointList (VertexState d)` (returning `(0, 0)` out of bounds),
used to prove joint measurability on `PointList`. -/
private def nthVertex {d : ℕ} (i : ℕ) (pts : PointList (VertexState d)) : VertexState d :=
  if h : i < pts.1 then pts.2 ⟨i, h⟩ else (0, 0)

/-- `nthVertex i` is measurable. -/
private theorem measurable_nthVertex {d : ℕ} (i : ℕ) :
    Measurable (nthVertex (d := d) i) := by
  refine measurable_from_pointList fun m ↦ ?_
  by_cases h : i < m
  · have heq : (fun x : Fin m → VertexState d ↦ nthVertex i ⟨m, x⟩) = fun x ↦ x ⟨i, h⟩ := by
      funext x; simp [nthVertex, h]
    rw [heq]
    exact measurable_pi_apply (⟨i, h⟩ : Fin m)
  · have heq : (fun x : Fin m → VertexState d ↦ nthVertex i ⟨m, x⟩) = fun _ ↦ (0, 0) := by
      funext x; simp [nthVertex, h]
    rw [heq]
    exact measurable_const

/-- The cardinality projection `pts ↦ pts.1` on `PointList X` is measurable. -/
private theorem measurable_pointList_len {X : Type*} [MeasurableSpace X] :
    Measurable (fun pts : PointList X ↦ pts.1) :=
  measurable_from_pointList fun _ ↦ measurable_const

/-- Joint measurability of `HasTightLayerPath` in `(x₀, pts)` (needed for Tonelli in Lemma 3). -/
@[measurability]
theorem measurableSet_hasTightLayerPath_uncurry (n : ℝ) (d : ℕ) (lam : ℝ) (ℓ₀ k : ℕ) :
    MeasurableSet
      {p : (Fin d → ℝ) × PointList (VertexState d) | HasTightLayerPath n d lam p.1 ℓ₀ k p.2} := by
  have heq :
      {p : (Fin d → ℝ) × PointList (VertexState d) | HasTightLayerPath n d lam p.1 ℓ₀ k p.2} =
        ⋃ idx : Fin k → ℕ,
          (⋂ t : Fin k, ({p : (Fin d → ℝ) × PointList (VertexState d) | idx t < p.2.1} ∩
              {p | (nthVertex (idx t) p.2).2 ∈ layerInterval (ℓ₀ + t.1 + 1)})) ∩
          ((⋂ h : 0 < k, {p : (Fin d → ℝ) × PointList (VertexState d) |
              dist p.1 (nthVertex (idx ⟨0, h⟩) p.2).1 ≤ layerRadius n d lam ℓ₀}) ∩
            ⋂ t : ℕ, ⋂ ht : t + 1 < k,
              {p : (Fin d → ℝ) × PointList (VertexState d) |
                dist (nthVertex (idx ⟨t, Nat.lt_of_succ_lt ht⟩) p.2).1
                    (nthVertex (idx ⟨t + 1, ht⟩) p.2).1 ≤
                  layerRadius n d lam (ℓ₀ + t + 1)}) := by
    ext ⟨x₀, pts⟩
    simp only [Set.mem_ofPred_eq, HasTightLayerPath, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter]
    constructor
    · rintro ⟨idx, hlayer, h0, hstep⟩
      refine ⟨fun t ↦ (idx t).1, fun t ↦ ⟨(idx t).2, ?_⟩, fun hpos ↦ ?_, fun t ht ↦ ?_⟩
      · simpa [nthVertex, (idx t).2] using hlayer t
      · simpa [nthVertex, (idx ⟨0, hpos⟩).2] using h0 hpos
      · simpa [nthVertex, (idx ⟨t, Nat.lt_of_succ_lt ht⟩).2, (idx ⟨t + 1, ht⟩).2] using hstep t ht
    · rintro ⟨idx, hlayer, h0, hstep⟩
      refine ⟨fun t ↦ ⟨idx t, (hlayer t).1⟩, fun t ↦ ?_, fun hpos ↦ ?_, fun t ht ↦ ?_⟩
      · simpa [nthVertex, (hlayer t).1] using (hlayer t).2
      · simpa [nthVertex, (hlayer ⟨0, hpos⟩).1] using h0 hpos
      · simpa [nthVertex, (hlayer ⟨t, Nat.lt_of_succ_lt ht⟩).1, (hlayer ⟨t + 1, ht⟩).1] using
          hstep t ht
  rw [heq]
  refine MeasurableSet.iUnion fun idx ↦ MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · refine MeasurableSet.iInter fun t ↦ MeasurableSet.inter ?_ ?_
    · exact measurableSet_lt measurable_const (measurable_pointList_len.comp measurable_snd)
    · exact (measurable_snd.comp ((measurable_nthVertex (idx t)).comp measurable_snd))
        (measurableSet_layerInterval _)
  · refine MeasurableSet.iInter fun h ↦ ?_
    exact measurableSet_le
      (continuous_dist.measurable.comp
        (measurable_fst.prodMk
          (measurable_fst.comp ((measurable_nthVertex (idx ⟨0, h⟩)).comp measurable_snd))))
      measurable_const
  · refine MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun ht ↦ ?_
    exact measurableSet_le
      (continuous_dist.measurable.comp
        ((measurable_fst.comp
            ((measurable_nthVertex (idx ⟨t, Nat.lt_of_succ_lt ht⟩)).comp measurable_snd)).prodMk
          (measurable_fst.comp
            ((measurable_nthVertex (idx ⟨t + 1, ht⟩)).comp measurable_snd))))
      measurable_const

/-! ### Layer-by-layer Poisson induction for `prob_hasTightLayerPath_ge` -/

/-- Recursive tight layer chain on a `k`-tuple of independent layer point lists. -/
private def HasLayerChain (n : ℝ) (d : ℕ) (lam : ℝ) :
    ∀ (_ℓ₀ k : ℕ), (Fin d → ℝ) → (Fin k → PointList (VertexState d)) → Prop
  | _, 0, _, _ => True
  | ℓ₀, k + 1, x, L =>
      ∃ i : Fin (L 0).1,
        ((L 0).2 i).1 ∈ unitBox d ∧
        dist x ((L 0).2 i).1 ≤ layerRadius n d lam ℓ₀ ∧
        HasLayerChain n d lam (ℓ₀ + 1) k ((L 0).2 i).1 (fun j ↦ L j.succ)

/-- Joint measurability of `HasLayerChain` in `(x, L)`. -/
private theorem measurableSet_hasLayerChain (n : ℝ) (d : ℕ) (lam : ℝ) :
    ∀ (k ℓ₀ : ℕ),
      MeasurableSet
        {p : (Fin d → ℝ) × (Fin k → PointList (VertexState d)) |
          HasLayerChain n d lam ℓ₀ k p.1 p.2}
  | 0, _ => by
    simp [HasLayerChain]
  | k + 1, ℓ₀ => by
    have ih := measurableSet_hasLayerChain n d lam k (ℓ₀ + 1)
    have heq :
        {p : (Fin d → ℝ) × (Fin (k + 1) → PointList (VertexState d)) |
            HasLayerChain n d lam ℓ₀ (k + 1) p.1 p.2} =
          ⋃ i : ℕ,
            {p | i < (p.2 0).1} ∩
            {p | (nthVertex i (p.2 0)).1 ∈ unitBox d} ∩
            {p | dist p.1 (nthVertex i (p.2 0)).1 ≤ layerRadius n d lam ℓ₀} ∩
            ((fun p : (Fin d → ℝ) × (Fin (k + 1) → PointList (VertexState d)) ↦
                ((nthVertex i (p.2 0)).1, fun j : Fin k ↦ p.2 j.succ)) ⁻¹'
              {q : (Fin d → ℝ) × (Fin k → PointList (VertexState d)) |
                HasLayerChain n d lam (ℓ₀ + 1) k q.1 q.2}) := by
      ext ⟨x, L⟩
      simp only [Set.mem_ofPred_eq, HasLayerChain, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_preimage]
      constructor
      · rintro ⟨i, hbox, hdist, hrest⟩
        exact ⟨i.1, ⟨⟨⟨i.2, by simpa [nthVertex, i.2] using hbox⟩,
          by simpa [nthVertex, i.2] using hdist⟩, by simpa [nthVertex, i.2] using hrest⟩⟩
      · rintro ⟨i, ⟨⟨⟨hi, hbox⟩, hdist⟩, hrest⟩⟩
        exact ⟨⟨i, hi⟩, by simpa [nthVertex, hi] using hbox,
          by simpa [nthVertex, hi] using hdist, by simpa [nthVertex, hi] using hrest⟩
    rw [heq]
    refine MeasurableSet.iUnion fun i ↦
      MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_) ?_
    · exact measurableSet_lt measurable_const
        (measurable_pointList_len.comp ((measurable_pi_apply 0).comp measurable_snd))
    · exact (measurable_fst.comp
        ((measurable_nthVertex i).comp ((measurable_pi_apply 0).comp measurable_snd)))
        (measurableSet_unitBox d)
    · exact measurableSet_le
        (continuous_dist.measurable.comp
          (measurable_fst.prodMk
            (measurable_fst.comp
              ((measurable_nthVertex i).comp ((measurable_pi_apply 0).comp measurable_snd)))))
        measurable_const
    · have hmap : Measurable
          (fun p : (Fin d → ℝ) × (Fin (k + 1) → PointList (VertexState d)) ↦
            ((nthVertex i (p.2 0)).1, fun j : Fin k ↦ p.2 j.succ)) :=
        (measurable_fst.comp
          ((measurable_nthVertex i).comp ((measurable_pi_apply 0).comp measurable_snd))).prodMk
          (Measurable.of_eval fun j ↦ (measurable_pi_apply j.succ).comp measurable_snd)
      exact hmap ih

/-- Weight-layer band `{v | v.2 ∈ layerInterval (ℓ + 1)}`. -/
private def layerBand (d ℓ : ℕ) : Set (VertexState d) :=
  {v : VertexState d | v.2 ∈ layerInterval (ℓ + 1)}

/-- The Poisson point-list law for layer `ℓ + 1`. -/
private noncomputable def layerPointMeasure (n : ℝ) (d : ℕ) (τ : ℝ) (ℓ : ℕ) :
    Measure (PointList (VertexState d)) :=
  poissonListLaw (n.toNNReal * (vertexLaw d τ (layerBand d ℓ)).toNNReal)
    (condProbOr (vertexLaw d τ) (layerBand d ℓ))

/-- Single-step lower bound for finding a vertex in `layerBand d ℓ` within `layerRadius n d lam ℓ`
of `x ∈ unitBox d`. -/
private theorem single_layer_step_bound {n τ lam : ℝ} {d ℓ : ℕ}
    (hd : 0 < d) (hτ : 1 < τ) (hlam : 0 < lam) (hn : 0 < n)
    {x : Fin d → ℝ} (hx : x ∈ unitBox d) (hℓ : ℓ < coreTargetLayer n lam) :
    ENNReal.ofReal
        (1 - Real.exp (-layerRateConst τ lam * Real.exp ((ℓ : ℝ) * (3 - τ) / 2))) ≤
      layerPointMeasure n d τ ℓ
        {p₀ : PointList (VertexState d) |
          ∃ i : Fin p₀.1, (p₀.2 i).1 ∈ unitBox d ∧ dist x (p₀.2 i).1 ≤ layerRadius n d lam ℓ} := by
  classical
  let _ := isProbabilityMeasure_weightMeasure hτ
  let _ := isProbabilityMeasure_vertexLaw d hτ
  let A : Set (VertexState d) :=
    {v : VertexState d | v.1 ∈ unitBox d ∧ dist x v.1 ≤ layerRadius n d lam ℓ}
  have hA : MeasurableSet A :=
    (measurable_fst (measurableSet_unitBox d)).inter
      (measurableSet_le
        (continuous_dist.measurable.comp (measurable_const.prodMk measurable_fst))
        measurable_const)
  let r₀ : ℝ≥0 := n.toNNReal * (vertexLaw d τ (layerBand d ℓ)).toNNReal
  let Q₀ : Measure (VertexState d) := condProbOr (vertexLaw d τ) (layerBand d ℓ)
  let _ : IsProbabilityMeasure Q₀ := inferInstance
  have hev : {p₀ : PointList (VertexState d) |
        ∃ i : Fin p₀.1, (p₀.2 i).1 ∈ unitBox d ∧ dist x (p₀.2 i).1 ≤ layerRadius n d lam ℓ} =
      (fun p₀ ↦ (filterPointList (fun v ↦ v ∈ A) p₀).1) ⁻¹' {m : ℕ | 0 < m} := by
    ext p₀
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, filterPointList_len_pos_iff, A]
  have hmap_len :
      (layerPointMeasure n d τ ℓ).map (fun p₀ ↦ (filterPointList (fun v ↦ v ∈ A) p₀).1) =
        Po(r₀ * (Q₀ A).toNNReal) := by
    have hfilt := map_filterPointList_poissonListLaw r₀ Q₀ hA
    have hm1 : Measurable (filterPointList (fun v : VertexState d ↦ v ∈ A)) :=
      measurable_filterPointList hA
    change (poissonListLaw r₀ Q₀).map
        ((fun p : PointList (VertexState d) ↦ p.1) ∘ filterPointList (fun v ↦ v ∈ A)) = _
    rw [← Measure.map_map measurable_pointList_len hm1, hfilt, map_fst_poissonListLaw]
  have hmeas_eq :
      layerPointMeasure n d τ ℓ
          {p₀ | ∃ i : Fin p₀.1,
            (p₀.2 i).1 ∈ unitBox d ∧ dist x (p₀.2 i).1 ≤ layerRadius n d lam ℓ} =
        Po(r₀ * (Q₀ A).toNNReal) {m : ℕ | 0 < m} := by
    have hm_comp : Measurable (fun p₀ : PointList (VertexState d) ↦
        (filterPointList (fun v ↦ v ∈ A) p₀).1) :=
      measurable_pointList_len.comp (measurable_filterPointList hA)
    rw [hev, ← Measure.map_apply hm_comp .of_discrete, hmap_len]
  rw [hmeas_eq]
  have hrate_ge :
      layerRateConst τ lam * Real.exp ((ℓ : ℝ) * (3 - τ) / 2) ≤
        ((r₀ * (Q₀ A).toNNReal : ℝ≥0) : ℝ) := by
    have hprod_eq : (vertexLaw d τ (layerBand d ℓ)).toNNReal * (Q₀ A).toNNReal =
        (vertexLaw d τ (A ∩ layerBand d ℓ)).toNNReal := by
      have hsmul := congrArg (fun μ : Measure (VertexState d) ↦ μ A)
        (smul_condProbOr_eq_restrict (vertexLaw d τ) (layerBand d ℓ))
      simp only [smul_apply, smul_eq_mul, Measure.restrict_apply hA] at hsmul
      rw [← ENNReal.toNNReal_mul, hsmul]
    have hnn_eq : ((r₀ * (Q₀ A).toNNReal : ℝ≥0) : ℝ) =
        n * (vertexLaw d τ (A ∩ layerBand d ℓ)).toReal := by
      have hassoc : r₀ * (Q₀ A).toNNReal =
          n.toNNReal * ((vertexLaw d τ (layerBand d ℓ)).toNNReal * (Q₀ A).toNNReal) :=
        mul_assoc _ _ _
      rw [hassoc, hprod_eq, NNReal.coe_mul, Real.coe_toNNReal _ hn.le,
        ENNReal.coe_toNNReal_eq_toReal]
    rw [hnn_eq]
    have hinter : A ∩ layerBand d ℓ =
        {y : Fin d → ℝ | y ∈ unitBox d ∧ dist x y ≤ layerRadius n d lam ℓ} ×ˢ
          layerInterval (ℓ + 1) := by
      ext ⟨y, w⟩; simp [A, layerBand]
    rw [hinter, vertexLaw_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
    have hball_eq :
        boxUniform d {y : Fin d → ℝ | y ∈ unitBox d ∧ dist x y ≤ layerRadius n d lam ℓ} =
          boxUniform d {y : Fin d → ℝ | dist x y ≤ layerRadius n d lam ℓ} := by
      refine le_antisymm (measure_mono fun y hy ↦ hy.2) ?_
      have hsub : {y : Fin d → ℝ | dist x y ≤ layerRadius n d lam ℓ} ⊆
          {y : Fin d → ℝ | y ∈ unitBox d ∧ dist x y ≤ layerRadius n d lam ℓ} ∪ (unitBox d)ᶜ := by
        intro y hy
        by_cases hmem : y ∈ unitBox d
        · exact Or.inl ⟨hmem, hy⟩
        · exact Or.inr hmem
      have hnull : boxUniform d (unitBox d)ᶜ = 0 := by
        have h1 := boxUniform_ae_mem_unitBox d
        rw [ae_iff] at h1
        exact h1
      calc boxUniform d {y : Fin d → ℝ | dist x y ≤ layerRadius n d lam ℓ}
          ≤ boxUniform d ({y | y ∈ unitBox d ∧ dist x y ≤ layerRadius n d lam ℓ} ∪ (unitBox d)ᶜ) :=
            measure_mono hsub
        _ ≤ boxUniform d {y | y ∈ unitBox d ∧ dist x y ≤ layerRadius n d lam ℓ} +
              boxUniform d (unitBox d)ᶜ := measure_union_le _ _
        _ = boxUniform d {y | y ∈ unitBox d ∧ dist x y ≤ layerRadius n d lam ℓ} := by
            rw [hnull, add_zero]
    have hball_ge :
        lam * Real.exp (ℓ : ℝ) / n ≤
          (boxUniform d
            {y : Fin d → ℝ | y ∈ unitBox d ∧ dist x y ≤ layerRadius n d lam ℓ}).toReal := by
      rw [hball_eq]
      have hpow : (layerRadius n d lam ℓ) ^ d = lam * Real.exp (ℓ : ℝ) / n := by
        rw [layerRadius, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        have hdne : (d : ℝ) ≠ 0 := by positivity
        rw [one_div_mul_cancel hdne, Real.rpow_one]
      have hge := boxUniform_ball_ge hx (layerRadius_pos hn hlam d ℓ).le
        (layerRadius_lt_one hd hn hlam hℓ).le
      rw [hpow] at hge
      have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hge
      rwa [ENNReal.toReal_ofReal (by positivity)] at hreal
    have hweight_eq :
        (weightMeasure τ (layerInterval (ℓ + 1))).toReal =
          Real.exp (-((ℓ : ℝ) * (τ - 1) / 2)) *
            (Real.exp (-((τ - 1) / 2)) - Real.exp (-(τ - 1))) := by
      have hw1 : (1 : ℝ) ≤ Real.exp (((ℓ + 1 : ℕ) : ℝ) / 2) :=
        Real.one_le_exp (by positivity)
      have hwle : Real.exp (((ℓ + 1 : ℕ) : ℝ) / 2) ≤ Real.exp ((((ℓ + 1 : ℕ) : ℝ) + 1) / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have hIco := weightMeasure_real_Ico hτ hw1 hwle
      rw [measureReal_def] at hIco
      change (weightMeasure τ (Set.Ico (Real.exp (((ℓ + 1 : ℕ) : ℝ) / 2))
          (Real.exp ((((ℓ + 1 : ℕ) : ℝ) + 1) / 2)))).toReal = _
      rw [hIco, ← Real.exp_mul, ← Real.exp_mul, mul_sub, ← Real.exp_add, ← Real.exp_add]
      congr 1 <;> congr 1 <;> push_cast <;> ring
    rw [hweight_eq]
    have hfactor_nonneg :
        0 ≤ Real.exp (-((ℓ : ℝ) * (τ - 1) / 2)) *
          (Real.exp (-((τ - 1) / 2)) - Real.exp (-(τ - 1))) := by
      refine mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
    calc layerRateConst τ lam * Real.exp ((ℓ : ℝ) * (3 - τ) / 2)
        = n * ((lam * Real.exp (ℓ : ℝ) / n) *
            (Real.exp (-((ℓ : ℝ) * (τ - 1) / 2)) *
              (Real.exp (-((τ - 1) / 2)) - Real.exp (-(τ - 1))))) := by
          rw [layerRateConst]
          have hexp : Real.exp ((ℓ : ℝ) * (3 - τ) / 2) =
              Real.exp (ℓ : ℝ) * Real.exp (-((ℓ : ℝ) * (τ - 1) / 2)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]
          field_simp [hn.ne']
      _ ≤ n * ((boxUniform d {y | y ∈ unitBox d ∧ dist x y ≤ layerRadius n d lam ℓ}).toReal *
            (Real.exp (-((ℓ : ℝ) * (τ - 1) / 2)) *
              (Real.exp (-((τ - 1) / 2)) - Real.exp (-(τ - 1))))) := by
          refine mul_le_mul_of_nonneg_left ?_ hn.le
          exact mul_le_mul_of_nonneg_right hball_ge hfactor_nonneg
  have hpo := poissonMeasure_real_pos (r₀ * (Q₀ A).toNNReal)
  rw [measureReal_def] at hpo
  have hreal_le :
      1 - Real.exp (-layerRateConst τ lam * Real.exp ((ℓ : ℝ) * (3 - τ) / 2)) ≤
        (Po(r₀ * (Q₀ A).toNNReal) {m : ℕ | 0 < m}).toReal := by
    rw [hpo]
    have hexp_le : Real.exp (-((r₀ * (Q₀ A).toNNReal : ℝ≥0) : ℝ)) ≤
        Real.exp (-layerRateConst τ lam * Real.exp ((ℓ : ℝ) * (3 - τ) / 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top (Po(r₀ * (Q₀ A).toNNReal)) {m : ℕ | 0 < m})]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- Inductive lower bound for `HasLayerChain` under the product of independent layer measures. -/
private theorem prob_hasLayerChain_ge {n τ lam : ℝ} {d : ℕ}
    (hd : 0 < d) (hτ : 1 < τ) (hlam : 0 < lam) (hn : 0 < n) :
    ∀ (k ℓ₀ : ℕ) (x : Fin d → ℝ), x ∈ unitBox d → ℓ₀ + k ≤ coreTargetLayer n lam →
      ENNReal.ofReal (∏ t ∈ Finset.range k,
        (1 - Real.exp (-layerRateConst τ lam * Real.exp (((ℓ₀ + t : ℕ) : ℝ) * (3 - τ) / 2)))) ≤
      (Measure.pi fun j : Fin k ↦ layerPointMeasure n d τ (ℓ₀ + j.1))
        {L | HasLayerChain n d lam ℓ₀ k x L}
  | 0, ℓ₀, x, _, _ => by
    let _ := isProbabilityMeasure_weightMeasure hτ
    let _ := isProbabilityMeasure_vertexLaw d hτ
    have hprob : ∀ j : Fin 0, IsProbabilityMeasure (layerPointMeasure n d τ (ℓ₀ + j.1)) :=
      fun j ↦ Fin.elim0 j
    simp [HasLayerChain]
  | k + 1, ℓ₀, x, hx, hL => by
    classical
    let _ := isProbabilityMeasure_weightMeasure hτ
    let _ := isProbabilityMeasure_vertexLaw d hτ
    have hprob_layer (ℓ : ℕ) : IsProbabilityMeasure (layerPointMeasure n d τ ℓ) := by
      unfold layerPointMeasure
      infer_instance
    let μ₀ : Measure (PointList (VertexState d)) := layerPointMeasure n d τ ℓ₀
    let μ_tail : Measure (Fin k → PointList (VertexState d)) :=
      Measure.pi fun j : Fin k ↦ layerPointMeasure n d τ (ℓ₀ + 1 + j.1)
    let _ : IsProbabilityMeasure μ₀ := hprob_layer ℓ₀
    let _ : IsProbabilityMeasure μ_tail := inferInstance
    let e : (Fin (k + 1) → PointList (VertexState d)) ≃
        PointList (VertexState d) × (Fin k → PointList (VertexState d)) :=
      (Fin.consEquiv (fun _ : Fin (k + 1) ↦ PointList (VertexState d))).symm
    have hmp : MeasurePreserving
        (fun L : Fin (k + 1) → PointList (VertexState d) ↦ (L 0, fun j : Fin k ↦ L j.succ))
        (Measure.pi fun j : Fin (k + 1) ↦ layerPointMeasure n d τ (ℓ₀ + j.1))
        (μ₀.prod μ_tail) := by
      have h1 := measurePreserving_piFinSuccAbove
        (fun j : Fin (k + 1) ↦ layerPointMeasure n d τ (ℓ₀ + j.1)) (0 : Fin (k + 1))
      have hsucc :
          (fun j : Fin k ↦ layerPointMeasure n d τ (ℓ₀ + ((0 : Fin (k + 1)).succAbove j).1)) =
            (fun j : Fin k ↦ layerPointMeasure n d τ (ℓ₀ + 1 + j.1)) := by
        funext j
        congr 1
        simp
        omega
      have hfun : ⇑(MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (k + 1) ↦ PointList (VertexState d)) (0 : Fin (k + 1))) =
          fun L : Fin (k + 1) → PointList (VertexState d) ↦ (L 0, fun j : Fin k ↦ L j.succ) := by
        funext L
        rfl
      rw [hfun] at h1
      simpa only [Fin.val_zero, add_zero, hsucc] using h1
    let E_prod : Set (PointList (VertexState d) × (Fin k → PointList (VertexState d))) :=
      {p | ∃ i : Fin p.1.1,
        (p.1.2 i).1 ∈ unitBox d ∧
        dist x (p.1.2 i).1 ≤ layerRadius n d lam ℓ₀ ∧
        HasLayerChain n d lam (ℓ₀ + 1) k (p.1.2 i).1 p.2}
    have hE_meas : MeasurableSet E_prod := by
      let consFn : PointList (VertexState d) × (Fin k → PointList (VertexState d)) →
          Fin (k + 1) → PointList (VertexState d) :=
        fun p ↦ @Fin.cons k (fun _ ↦ PointList (VertexState d)) p.1 p.2
      have hpre : E_prod = (fun p ↦ (x, consFn p)) ⁻¹'
          {q : (Fin d → ℝ) × (Fin (k + 1) → PointList (VertexState d)) |
            HasLayerChain n d lam ℓ₀ (k + 1) q.1 q.2} := by
        ext ⟨p₀, L'⟩
        rfl
      rw [hpre]
      have hcons : Measurable consFn := by
        refine Measurable.of_eval fun j ↦ ?_
        refine Fin.cases ?_ ?_ j
        · exact measurable_fst
        · intro i
          exact (measurable_pi_apply i).comp measurable_snd
      exact (measurable_const.prodMk hcons) (measurableSet_hasLayerChain n d lam (k + 1) ℓ₀)
    have hpre_eq :
        {L : Fin (k + 1) → PointList (VertexState d) | HasLayerChain n d lam ℓ₀ (k + 1) x L} =
          (fun L ↦ (L 0, fun j : Fin k ↦ L j.succ)) ⁻¹' E_prod := by
      ext L
      simp [E_prod, HasLayerChain]
    rw [hpre_eq, hmp.measure_preimage hE_meas.nullMeasurableSet, Measure.prod_apply hE_meas]
    let Good : Set (PointList (VertexState d)) :=
      {p₀ | ∃ i : Fin p₀.1, (p₀.2 i).1 ∈ unitBox d ∧ dist x (p₀.2 i).1 ≤ layerRadius n d lam ℓ₀}
    have hGood_meas : MeasurableSet Good := by
      have heq : Good = ⋃ i : ℕ, {p₀ : PointList (VertexState d) | i < p₀.1} ∩
          {p₀ | (nthVertex i p₀).1 ∈ unitBox d} ∩
          {p₀ | dist x (nthVertex i p₀).1 ≤ layerRadius n d lam ℓ₀} := by
        ext p₀
        simp only [Good, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
        constructor
        · rintro ⟨i, hbox, hdist⟩
          exact ⟨i.1, ⟨i.2, by simpa [nthVertex, i.2] using hbox⟩,
            by simpa [nthVertex, i.2] using hdist⟩
        · rintro ⟨i, ⟨hi, hbox⟩, hdist⟩
          exact ⟨⟨i, hi⟩, by simpa [nthVertex, hi] using hbox,
            by simpa [nthVertex, hi] using hdist⟩
      rw [heq]
      refine MeasurableSet.iUnion fun i ↦ MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_
      · exact measurableSet_lt measurable_const measurable_pointList_len
      · exact (measurable_fst.comp (measurable_nthVertex i)) (measurableSet_unitBox d)
      · exact measurableSet_le
          (continuous_dist.measurable.comp
            (measurable_const.prodMk (measurable_fst.comp (measurable_nthVertex i))))
          measurable_const
    let P_tail : ℝ := ∏ t ∈ Finset.range k,
      (1 - Real.exp (-layerRateConst τ lam * Real.exp (((ℓ₀ + 1 + t : ℕ) : ℝ) * (3 - τ) / 2)))
    have hP_tail_nonneg : 0 ≤ P_tail := by
      refine Finset.prod_nonneg fun t _ ↦ sub_nonneg.mpr ?_
      rw [Real.exp_le_one_iff]
      have := mul_pos (layerRateConst_pos hτ hlam)
        (Real.exp_pos (((ℓ₀ + 1 + t : ℕ) : ℝ) * (3 - τ) / 2))
      linarith
    have hpointwise : ∀ p₀ : PointList (VertexState d),
        Good.indicator (fun _ ↦ ENNReal.ofReal P_tail) p₀ ≤
          μ_tail (Prod.mk p₀ ⁻¹' E_prod) := by
      intro p₀
      by_cases hp : p₀ ∈ Good
      · rw [Set.indicator_of_mem hp]
        rcases hp with ⟨i₀, hbox, hdist⟩
        have hsub : {L' | HasLayerChain n d lam (ℓ₀ + 1) k (p₀.2 i₀).1 L'} ⊆
            Prod.mk p₀ ⁻¹' E_prod := fun L' hL' ↦ ⟨i₀, hbox, hdist, hL'⟩
        have hih := prob_hasLayerChain_ge hd hτ hlam hn k (ℓ₀ + 1) (p₀.2 i₀).1 hbox (by omega)
        exact hih.trans (measure_mono hsub)
      · rw [Set.indicator_of_notMem hp]
        exact bot_le
    have hint_ge :
        ENNReal.ofReal P_tail * μ₀ Good ≤ ∫⁻ p₀, μ_tail (Prod.mk p₀ ⁻¹' E_prod) ∂μ₀ := by
      calc ENNReal.ofReal P_tail * μ₀ Good
          = ∫⁻ p₀, Good.indicator (fun _ ↦ ENNReal.ofReal P_tail) p₀ ∂μ₀ := by
            rw [lintegral_indicator_const hGood_meas]
        _ ≤ ∫⁻ p₀, μ_tail (Prod.mk p₀ ⁻¹' E_prod) ∂μ₀ := lintegral_mono hpointwise
    have hprod_split :
        (∏ t ∈ Finset.range (k + 1),
            (1 - Real.exp (-layerRateConst τ lam * Real.exp (((ℓ₀ + t : ℕ) : ℝ) * (3 - τ) / 2)))) =
          P_tail * (1 - Real.exp (-layerRateConst τ lam * Real.exp ((ℓ₀ : ℝ) * (3 - τ) / 2))) := by
      rw [Finset.prod_range_succ']
      congr 1
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have hnat : ℓ₀ + (t + 1) = ℓ₀ + 1 + t := by omega
      rw [hnat]
    rw [hprod_split, ENNReal.ofReal_mul hP_tail_nonneg]
    exact (mul_le_mul' le_rfl
      (single_layer_step_bound hd hτ hlam hn hx (by omega))).trans hint_ge

/-- Extracting a `HasTightLayerPath` from a `HasLayerChain` on the split layer lists. -/
private theorem hasLayerChain_imp_hasTightLayerPath {n lam : ℝ} {d : ℕ} :
    ∀ (m : ℕ) (ℓ₁ : ℕ) (x : Fin d → ℝ) (pts : PointList (VertexState d))
      (L : Fin m → PointList (VertexState d))
      (_hL_eq : ∀ j : Fin m,
        L j = filterPointList (fun v ↦ v.2 ∈ layerInterval (ℓ₁ + j.1 + 1)) pts),
      HasLayerChain n d lam ℓ₁ m x L → HasTightLayerPath n d lam x ℓ₁ m pts := by
  intro m
  induction m with
  | zero =>
    intro _ _ _ _ _ _
    exact ⟨Fin.elim0, fun t ↦ Fin.elim0 t, fun h ↦ absurd h (Nat.lt_irrefl 0),
      fun _ ht ↦ absurd ht (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro ℓ₁ x pts L hL_eq hchain
    rcases hchain with ⟨i₀, _, hdist0, hrest⟩
    have htail_eq : ∀ j : Fin m,
        L j.succ = filterPointList (fun v ↦ v.2 ∈ layerInterval ((ℓ₁ + 1) + j.1 + 1)) pts := by
      intro j
      simpa [Nat.add_assoc, Nat.add_comm 1 j.1] using hL_eq j.succ
    obtain ⟨idx_tail, hlayer_tail, h0_tail, hstep_tail⟩ :=
      ih (ℓ₁ + 1) ((L 0).2 i₀).1 pts (fun j ↦ L j.succ) htail_eq hrest
    let P₀ : VertexState d → Prop := fun v ↦ v.2 ∈ layerInterval (ℓ₁ + (0 : Fin (m + 1)).1 + 1)
    let emb₀ := filterIndexEmb P₀ pts
    have h0eq : L 0 = filterPointList P₀ pts := hL_eq 0
    let i₀' : Fin (filterPointList P₀ pts).1 := cast (by rw [h0eq]) i₀
    have hpt0 : pts.2 (emb₀ i₀') = (L 0).2 i₀ := by
      have hgen : ∀ (q : PointList (VertexState d)) (hq : q = filterPointList P₀ pts)
          (i : Fin q.1), pts.2 (emb₀ (cast (by rw [hq]) i)) = q.2 i := by
        rintro _ rfl i
        exact (filterPointList_apply P₀ pts i).symm
      exact hgen (L 0) h0eq i₀
    have hlayer0 : (pts.2 (emb₀ i₀')).2 ∈ layerInterval (ℓ₁ + 0 + 1) := by
      rw [← filterPointList_apply P₀ pts i₀']
      exact filterPointList_mem P₀ pts i₀'
    let idx : Fin (m + 1) → Fin pts.1 := @Fin.cons m (fun _ ↦ Fin pts.1) (emb₀ i₀') idx_tail
    refine ⟨idx, ?_, ?_, ?_⟩
    · intro t
      refine Fin.cases ?_ ?_ t
      · simpa [idx] using hlayer0
      · intro j
        have heq : ℓ₁ + j.succ.1 + 1 = (ℓ₁ + 1) + j.1 + 1 := by simp; omega
        rw [heq]
        simpa [idx] using hlayer_tail j
    · intro _
      have hidx0 : idx ⟨0, Nat.succ_pos m⟩ = emb₀ i₀' := Fin.cons_zero _ _
      rw [hidx0, hpt0]
      exact hdist0
    · intro t ht
      cases t with
      | zero =>
        have hpos : 0 < m := by omega
        have hidx0 : idx ⟨0, Nat.lt_of_succ_lt ht⟩ = emb₀ i₀' := Fin.cons_zero _ _
        have hidx1 : idx ⟨1, ht⟩ = idx_tail ⟨0, hpos⟩ := by
          change @Fin.cons m (fun _ ↦ Fin pts.1) (emb₀ i₀') idx_tail (⟨0, hpos⟩ : Fin m).succ =
            idx_tail ⟨0, hpos⟩
          exact Fin.cons_succ _ _ _
        rw [hidx0, hidx1, hpt0]
        exact h0_tail hpos
      | succ t' =>
        have ht' : t' + 1 < m := by omega
        have hidxa : idx ⟨t' + 1, Nat.lt_of_succ_lt ht⟩ =
            idx_tail ⟨t', Nat.lt_of_succ_lt ht'⟩ := by
          change @Fin.cons m (fun _ ↦ Fin pts.1) (emb₀ i₀') idx_tail
              (⟨t', Nat.lt_of_succ_lt ht'⟩ : Fin m).succ = _
          exact Fin.cons_succ _ _ _
        have hidxb : idx ⟨t' + 1 + 1, ht⟩ = idx_tail ⟨t' + 1, ht'⟩ := by
          change @Fin.cons m (fun _ ↦ Fin pts.1) (emb₀ i₀') idx_tail
              (⟨t' + 1, ht'⟩ : Fin m).succ = _
          exact Fin.cons_succ _ _ _
        have heq : ℓ₁ + (t' + 1) + 1 = (ℓ₁ + 1) + t' + 1 := by omega
        rw [hidxa, hidxb, heq]
        exact hstep_tail t' ht'

/-- Projecting a product measure on `Fin (k + 1)` onto the first `k` coordinates (`Fin.castSucc`)
gives the product measure on `Fin k`. -/
private theorem map_castSucc_pi {α : Type*} [MeasurableSpace α] {k : ℕ}
    (μ : Fin (k + 1) → Measure α) [∀ o, IsProbabilityMeasure (μ o)] :
    (Measure.pi μ).map (fun f (j : Fin k) ↦ f j.castSucc) =
      Measure.pi (fun j : Fin k ↦ μ j.castSucc) := by
  refine (Measure.pi_eq fun E hE ↦ ?_).symm
  have hmeas_proj : Measurable (fun f : Fin (k + 1) → α ↦ fun j : Fin k ↦ f j.castSucc) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc
  rw [Measure.map_apply hmeas_proj (MeasurableSet.univ_pi hE)]
  let E' : Fin (k + 1) → Set α := Fin.lastCases Set.univ E
  have hpre : (fun f : Fin (k + 1) → α ↦ fun j : Fin k ↦ f j.castSucc) ⁻¹' Set.univ.pi E =
      Set.univ.pi E' := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi, E']
    constructor
    · intro hf o
      refine Fin.lastCases ?_ ?_ o
      · simp
      · intro j
        simpa using hf j
    · intro hf j
      simpa using hf j.castSucc
  rw [hpre, Measure.pi_pi, Fin.prod_univ_castSucc]
  simp [E']

/-- **Uniform tight layer-path lower bound**: for any starting point `x₀ ∈ unitBox d`, starting
layer `ℓ₀`, and target layer `ℓ₀ + k ≤ coreTargetLayer n lam`, a $\Delta_\ell$-bounded layer path
exists with probability at least `layerPathProbLower τ lam > 0`. -/
theorem prob_hasTightLayerPath_ge {n τ lam : ℝ} {d ℓ₀ k : ℕ}
    (hd : 0 < d) (hτ : 1 < τ) (hτ3 : τ < 3) (hlam : 0 < lam) (hn : 0 < n)
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ unitBox d) (hL : ℓ₀ + k ≤ coreTargetLayer n lam) :
    layerPathProbLower τ lam ≤
      (poissonListLaw n.toNNReal (vertexLaw d τ)).real
        {pts | HasTightLayerPath n d lam x₀ ℓ₀ k pts} := by
  classical
  let _ := isProbabilityMeasure_weightMeasure hτ
  let _ := isProbabilityMeasure_vertexLaw d hτ
  let cls : VertexState d → Fin (k + 1) := fun v ↦
    if h : ∃ t : Fin k, v.2 ∈ layerInterval (ℓ₀ + t.1 + 1) then
      (Classical.choose h).castSucc
    else Fin.last k
  have hpre_cast (t : Fin k) : cls ⁻¹' {t.castSucc} = layerBand d (ℓ₀ + t.1) := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, cls, layerBand]
    constructor
    · intro hv
      split_ifs at hv with h
      · have heq : Classical.choose h = t := Fin.castSucc_injective k hv
        rw [← heq]
        exact Classical.choose_spec h
      · exact absurd hv (Fin.castSucc_ne_last t).symm
    · intro hv
      have hex : ∃ s : Fin k, v.2 ∈ layerInterval (ℓ₀ + s.1 + 1) := ⟨t, hv⟩
      simp only [hex, ↓reduceDIte]
      congr 1
      have hspec := Classical.choose_spec hex
      have hweq : ℓ₀ + (Classical.choose hex).1 + 1 = ℓ₀ + t.1 + 1 :=
        (weightLayer_eq_of_mem hspec).symm.trans (weightLayer_eq_of_mem hv)
      exact Fin.ext (by omega)
  have hcls_meas : Measurable cls := by
    refine measurable_to_countable' fun o ↦ ?_
    refine Fin.lastCases ?_ ?_ o
    · have hpre_last : cls ⁻¹' {Fin.last k} = (⋃ t : Fin k, layerBand d (ℓ₀ + t.1))ᶜ := by
        ext v
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
          cls, layerBand]
        split_ifs with h
        · simp [h, Fin.castSucc_ne_last]
        · simp [h]
      rw [hpre_last]
      exact (MeasurableSet.iUnion fun t ↦ measurable_snd (measurableSet_layerInterval _)).compl
    · intro t
      rw [hpre_cast t]
      exact measurable_snd (measurableSet_layerInterval _)
  let proj : PointList (VertexState d) → (Fin k → PointList (VertexState d)) :=
    fun pts j ↦ splitPointList cls pts j.castSucc
  have hproj_meas : Measurable proj :=
    (Measurable.of_eval fun j : Fin k ↦ measurable_pi_apply j.castSucc).comp
      (measurable_splitPointList hcls_meas)
  have hproj_law :
      (poissonListLaw n.toNNReal (vertexLaw d τ)).map proj =
        Measure.pi fun j : Fin k ↦ layerPointMeasure n d τ (ℓ₀ + j.1) := by
    change (poissonListLaw n.toNNReal (vertexLaw d τ)).map
        ((fun f : Fin (k + 1) → PointList (VertexState d) ↦ fun j : Fin k ↦ f j.castSucc) ∘
          splitPointList cls) = _
    rw [← Measure.map_map (Measurable.of_eval fun j : Fin k ↦ measurable_pi_apply j.castSucc)
        (measurable_splitPointList hcls_meas),
      map_splitPointList_poissonListLaw n.toNNReal (vertexLaw d τ) hcls_meas,
      map_castSucc_pi]
    congr 1
    funext j
    simp only [layerPointMeasure, hpre_cast j]
  have hsub : proj ⁻¹' {L | HasLayerChain n d lam ℓ₀ k x₀ L} ⊆
      {pts | HasTightLayerPath n d lam x₀ ℓ₀ k pts} := by
    intro pts hpts
    refine hasLayerChain_imp_hasTightLayerPath k ℓ₀ x₀ pts (proj pts) (fun j ↦ ?_) hpts
    rw [show proj pts j = filterPointList (fun v ↦ cls v = j.castSucc) pts from
      splitPointList_apply cls pts j.castSucc]
    refine filterPointList_congr fun i ↦ ?_
    have hmem : pts.2 i ∈ cls ⁻¹' {j.castSucc} ↔ pts.2 i ∈ layerBand d (ℓ₀ + j.1) := by
      rw [hpre_cast j]
    exact hmem
  have hchain_meas : MeasurableSet {L : Fin k → PointList (VertexState d) |
      HasLayerChain n d lam ℓ₀ k x₀ L} :=
    (measurable_const.prodMk measurable_id) (measurableSet_hasLayerChain n d lam k ℓ₀)
  have henn :
      ENNReal.ofReal (layerPathProbLower τ lam) ≤
        poissonListLaw n.toNNReal (vertexLaw d τ)
          {pts | HasTightLayerPath n d lam x₀ ℓ₀ k pts} := by
    calc ENNReal.ofReal (layerPathProbLower τ lam)
        ≤ ENNReal.ofReal (∏ t ∈ Finset.range k,
            (1 - Real.exp (-layerRateConst τ lam * Real.exp (((ℓ₀ + t : ℕ) : ℝ) * (3 - τ) / 2)))) :=
          ENNReal.ofReal_le_ofReal (layerPathProbLower_le_prod hτ hτ3 hlam ℓ₀ k)
      _ ≤ (Measure.pi fun j : Fin k ↦ layerPointMeasure n d τ (ℓ₀ + j.1))
            {L | HasLayerChain n d lam ℓ₀ k x₀ L} :=
          prob_hasLayerChain_ge hd hτ hlam hn k ℓ₀ x₀ hx₀ hL
      _ = ((poissonListLaw n.toNNReal (vertexLaw d τ)).map proj)
            {L | HasLayerChain n d lam ℓ₀ k x₀ L} := by rw [hproj_law]
      _ = poissonListLaw n.toNNReal (vertexLaw d τ)
            (proj ⁻¹' {L | HasLayerChain n d lam ℓ₀ k x₀ L}) :=
          Measure.map_apply hproj_meas hchain_meas
      _ ≤ poissonListLaw n.toNNReal (vertexLaw d τ)
            {pts | HasTightLayerPath n d lam x₀ ℓ₀ k pts} := measure_mono hsub
  rw [measureReal_def]
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) henn
  rwa [ENNReal.toReal_ofReal (layerPathProbLower_pos hτ hτ3 hlam).le] at hreal

/-- **Lemma 1** (, `main.tex:422-428`):
For a threshold GIRG $G \sim \mathcal{G}(n, \mathbb{B}^d, \tau, \lambda)$ with $\tau \in (2, 3)$
and $\lambda > 0$, any non-core vertex $v = (x_0, w_0)$ ($x_0 \in \mathbb{B}^d$,
$1 \le w_0 < \sqrt{n / \lambda}$) has a layer path in $G \cup \{v\}$ (the Slivnyak–Mecke Palm
distribution at $v$) to layer $\lceil \log(n / \lambda) \rceil$ with non-vanishing probability
bounded below by a positive constant independent of $n$, $d$, and $v$. -/
theorem lemma_layer_path {τ lam : ℝ} (hτ : 2 < τ) (hτ3 : τ < 3) (hlam : 0 < lam) :
    ∃ p > 0, ∀ {n : ℝ} {d : ℕ} {v : VertexState d},
      0 < d → 0 < n → v.1 ∈ unitBox d → 1 ≤ v.2 → v.2 < coreThreshold n lam →
        p ≤ (poissonListLaw n.toNNReal (vertexLaw d τ)).real
          {pts | HasLayerPathTo n d lam v (coreTargetLayer n lam) pts} := by
  have hτ1 : 1 < τ := by linarith
  refine ⟨layerPathProbLower τ lam, layerPathProbLower_pos hτ1 hτ3 hlam, ?_⟩
  intro n d v hd hn hbox hw1 hwc
  let _ := isProbabilityMeasure_weightMeasure hτ1
  let _ := isProbabilityMeasure_vertexLaw d hτ1
  have hlt : weightLayer v.2 < coreTargetLayer n lam :=
    weightLayer_lt_coreTargetLayer hn hlam hw1 hwc
  have htight := prob_hasTightLayerPath_ge hd hτ1 hτ3 hlam hn hbox
    (ℓ₀ := weightLayer v.2) (k := coreTargetLayer n lam - weightLayer v.2) (by omega)
  refine htight.trans ?_
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun pts hpts ↦ hpts.to_hasLayerPathTo hd hn hlam hw1)

end Papers.arxiv_2306_09506
