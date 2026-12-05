module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ragesh Jaiswal, Amit Kumar, "Universal Weak
   Coreset", arXiv:2305.16890, https://arxiv.org/abs/2305.16890. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16890.KMeansPP
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map

/-!
# Metric Center-List Construction (`gjk20`, Theorem 2)

This module proves Theorem 2 (`thm:gjk`, `main.tex:378-385`) and its improved $X \subseteq F$
variant (`main.tex:397, 453, 459`) unconditionally under standard Lean axioms. Given a weighted
metric clustering instance $(X, F, w, k)$, $z \in \{1, 2\}$, and $\varepsilon \in (0, 1]$, we
construct a `MetricProg` outputting $M \subseteq F$ of size $\mathrm{poly}(k / \varepsilon)$ in
$O(n |M|)$ oracle queries and sampling scans such that for every valid fractional assignment
$\sigma$, with probability at least $1 - \delta$ (in particular $\ge 0.99$), $M$ contains a
$(3^z + \varepsilon)$-approximate center $k$-tuple (improving to $(2^z + \varepsilon)$ when
$X \subseteq F$).

## Main definitions

* `Papers.arxiv_2305_16890.gjkSampleCount`, `gjkSizeBound`: explicit
  $\mathrm{poly}(k / \varepsilon) \cdot (\log(1/\delta) + 1)$ sample and size bounds.
* `Papers.arxiv_2305_16890.gjkCenterListProg`: `MetricProg` constructing $M \subseteq F$ via
  boosted $k$-means++, one-shot $D^z$-sampling, and nearest-facility snapping.

## Main results

* `Papers.arxiv_2305_16890.gjk_center_list_general`: Theorem 2 (`thm:gjk`, `main.tex:378-385`)
  achieving $(3^z + \varepsilon)$ in general metric spaces in $O(n |M|)$ time.
* `Papers.arxiv_2305_16890.gjk_center_list_subset`: $(2^z + \varepsilon)$ improvement when
  $X \subseteq F$ (`main.tex:397`).
-/

public section

namespace Papers.arxiv_2305_16890

open scoped BigOperators NNReal ENNReal

universe u

/-- Snap a single point `x` to its nearest facility in a nonempty finite set `F`, costing
exactly `F.card` distance queries. -/
noncomputable def snapToFacilityProg {𝒳 : Type u} (x : 𝒳) (F : Finset 𝒳) (hF : F.Nonempty) :
    MetricProg 𝒳 𝒳 :=
  match hL : F.toList with
  | [] => absurd (Finset.toList_eq_nil.mp hL) hF.ne_empty
  | f₀ :: rest => (MetricProg.nearestInList x f₀ rest).map Prod.fst

theorem snapToFacilityProg_cost {𝒳 : Type u} [MetricSpace 𝒳] (x : 𝒳) (F : Finset 𝒳)
    (hF : F.Nonempty) :
    (snapToFacilityProg x F hF).cost = F.card := by
  unfold snapToFacilityProg
  split
  · rename_i hL
    exact absurd (Finset.toList_eq_nil.mp hL) hF.ne_empty
  · rename_i f₀ rest hL
    rw [MetricProg.cost_map_eq, MetricProg.nearestInList_cost]
    have hlen : (f₀ :: rest).length = F.card := by
      rw [← hL, Finset.length_toList]
    simpa [List.length_cons] using hlen

theorem snapToFacilityProg_eval {𝒳 : Type u} [MetricSpace 𝒳] (x : 𝒳) (F : Finset 𝒳)
    (hF : F.Nonempty) :
    ∃ f : 𝒳, (snapToFacilityProg x F hF).eval = PMF.pure f ∧
      f ∈ F ∧ ∀ y ∈ F, dist x f ≤ dist x y := by
  unfold snapToFacilityProg
  split
  · rename_i hL
    exact absurd (Finset.toList_eq_nil.mp hL) hF.ne_empty
  · rename_i f₀ rest hL
    obtain ⟨p, heval, hmem, hdist, hmin⟩ := MetricProg.nearestInList_eval x f₀ rest
    refine ⟨p.1, ?_, ?_, ?_⟩
    · rw [MetricProg.eval_map, heval, PMF.pure_map]
    · rw [← Finset.mem_toList, hL]
      exact hmem
    · intro y hy
      rw [← hdist]
      exact hmin y (by rw [← hL]; exact Finset.mem_toList.mpr hy)

/-- Snap every point in a list `L` to its nearest facility in `F` and collect into a `Finset`,
costing at most `L.length * F.card` distance queries. -/
noncomputable def snapListProg {𝒳 : Type u} [DecidableEq 𝒳] (F : Finset 𝒳) (hF : F.Nonempty) :
    List 𝒳 → MetricProg 𝒳 (Finset 𝒳)
  | [] => .ret ∅
  | x :: xs =>
      (snapToFacilityProg x F hF).bind fun f ↦
        (snapListProg F hF xs).map fun M ↦ insert f M

theorem snapListProg_cost {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (F : Finset 𝒳) (hF : F.Nonempty) (L : List 𝒳) :
    (snapListProg F hF L).cost ≤ L.length * F.card := by
  induction L with
  | nil => simp [snapListProg]
  | cons x xs ih =>
    simp only [snapListProg, List.length_cons]
    have hbind := MetricProg.cost_bind_le (B := xs.length * F.card) (snapToFacilityProg x F hF)
      (fun f ↦ (snapListProg F hF xs).map fun M ↦ insert f M)
      (fun _ ↦ by rw [MetricProg.cost_map_eq]; exact ih)
    rw [snapToFacilityProg_cost] at hbind
    calc
      ((snapToFacilityProg x F hF).bind fun f ↦
          (snapListProg F hF xs).map fun M ↦ insert f M).cost
          ≤ F.card + xs.length * F.card := hbind
      _ = (xs.length + 1) * F.card := by ring

theorem snapListProg_eval {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (F : Finset 𝒳) (hF : F.Nonempty) (L : List 𝒳) :
    ∃ M : Finset 𝒳, (snapListProg F hF L).eval = PMF.pure M ∧
      M ⊆ F ∧ M.card ≤ L.length ∧
      ∀ x ∈ L, ∃ f ∈ M, ∀ y ∈ F, dist x f ≤ dist x y := by
  induction L with
  | nil =>
    exact ⟨∅, by simp [snapListProg], Finset.empty_subset F, by simp, fun _ h ↦ nomatch h⟩
  | cons x xs ih =>
    obtain ⟨f, hf_eval, hfF, hfmin⟩ := snapToFacilityProg_eval x F hF
    obtain ⟨M, hM_eval, hMF, hMcard, hMnear⟩ := ih
    refine ⟨insert f M, ?_, Finset.insert_subset_iff.mpr ⟨hfF, hMF⟩, ?_, ?_⟩
    · simp only [snapListProg, MetricProg.eval_bind, MetricProg.eval_map, hf_eval, PMF.pure_bind,
        hM_eval, PMF.pure_map]
    · have := Finset.card_insert_le f M
      simp only [List.length_cons]
      omega
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hys
      · exact ⟨f, Finset.mem_insert_self f M, hfmin⟩
      · obtain ⟨f', hf'M, hf'min⟩ := hMnear y hys
        exact ⟨f', Finset.mem_insert_of_mem hf'M, hf'min⟩

/-- Probability that `m` IID draws from `p` all miss an event `G` of probability `≥ pmin` is at
most `(1 - pmin)^m ≤ exp(-pmin * m)`. -/
theorem iid_miss_prob_le {α : Type*} (p : PMF α) (G : Set α) {pmin : ℝ}
    (hpmin : pmin ≤ (p.toOuterMeasure G).toReal) (m : ℕ) :
    ((Cslib.Probability.PMF.iid p m).toOuterMeasure { v : Fin m → α | ∀ j, v j ∉ G }).toReal ≤
      Real.exp (-pmin * (m : ℝ)) := by
  classical
  have hpmin_le1 : pmin ≤ 1 := by
    have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl p G
    linarith [ENNReal.toReal_nonneg (a := p.toOuterMeasure Gᶜ)]
  have h1 : ((Cslib.Probability.PMF.iid p m).toOuterMeasure
      { v : Fin m → α | ∀ j, v j ∉ G }).toReal ≤ (1 - pmin) ^ m := by
    induction m with
    | zero =>
      simp only [pow_zero]
      have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (Cslib.Probability.PMF.iid p 0) { v : Fin 0 → α | ∀ j, v j ∉ G }
      linarith [ENNReal.toReal_nonneg (a := (Cslib.Probability.PMF.iid p 0).toOuterMeasure
        { v : Fin 0 → α | ∀ j, v j ∉ G }ᶜ)]
    | succ m ih =>
      have hcompl : (p.toOuterMeasure Gᶜ).toReal ≤ 1 - pmin := by
        have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl p G
        linarith
      have hstep : ((Cslib.Probability.PMF.iid p (m + 1)).toOuterMeasure
          { v : Fin (m + 1) → α | ∀ j, v j ∉ G }).toReal =
          (p.toOuterMeasure Gᶜ).toReal *
            ((Cslib.Probability.PMF.iid p m).toOuterMeasure
              { v : Fin m → α | ∀ j, v j ∉ G }).toReal := by
        have henn : (Cslib.Probability.PMF.iid p (m + 1)).toOuterMeasure
            { v : Fin (m + 1) → α | ∀ j, v j ∉ G } =
            p.toOuterMeasure Gᶜ *
              (Cslib.Probability.PMF.iid p m).toOuterMeasure
                { v : Fin m → α | ∀ j, v j ∉ G } := by
          change (p.bind fun x ↦ (Cslib.Probability.PMF.iid p m).map fun v ↦
            Fin.cons x v).toOuterMeasure { v | ∀ j, v j ∉ G } = _
          rw [PMF.toOuterMeasure_bind_apply]
          have hpt : ∀ x : α, ((Cslib.Probability.PMF.iid p m).map fun v ↦
              Fin.cons x v).toOuterMeasure { v | ∀ j, v j ∉ G } =
              if x ∈ Gᶜ then (Cslib.Probability.PMF.iid p m).toOuterMeasure
                { v : Fin m → α | ∀ j, v j ∉ G } else 0 := by
            intro x
            rw [PMF.toOuterMeasure_map_apply]
            by_cases hx : x ∈ Gᶜ
            · simp only [hx, ↓reduceIte]
              congr 1
              ext v
              simp only [Set.mem_preimage, Set.mem_ofPred_eq]
              constructor
              · intro h j; exact h j.succ
              · intro h j
                refine Fin.cases ?_ (fun i ↦ h i) j
                exact hx
            · simp only [hx, ↓reduceIte]
              have hemp : (fun v : Fin m → α ↦ Fin.cons x v) ⁻¹'
                  { v : Fin (m + 1) → α | ∀ j, v j ∉ G } = ∅ := by
                ext v
                simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                intro h
                exact hx (h 0)
              simp [hemp]
          simp_rw [hpt]
          have hrew : ∑' x : α, p x * (if x ∈ Gᶜ then
              (Cslib.Probability.PMF.iid p m).toOuterMeasure
                { v : Fin m → α | ∀ j, v j ∉ G } else 0) =
              (∑' x : α, Gᶜ.indicator p x) *
                (Cslib.Probability.PMF.iid p m).toOuterMeasure
                  { v : Fin m → α | ∀ j, v j ∉ G } := by
            rw [← ENNReal.tsum_mul_right]
            congr 1
            funext x
            by_cases hx : x ∈ Gᶜ <;> simp [Set.indicator, hx]
          rw [hrew, ← PMF.toOuterMeasure_apply]
        rw [henn, ENNReal.toReal_mul]
      rw [hstep, pow_succ']
      exact mul_le_mul hcompl ih ENNReal.toReal_nonneg (by linarith)
  have hexp : 1 - pmin ≤ Real.exp (-pmin) := by
    have := Real.add_one_le_exp (-pmin)
    linarith
  calc
    _ ≤ (1 - pmin) ^ m := h1
    _ ≤ Real.exp (-pmin) ^ m := pow_le_pow_left₀ (by linarith) hexp m
    _ = Real.exp (-pmin * (m : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf

/-- Cluster cost upper bound when replacing `cstar` by `y` at distance `≤ d` from `cstar`. -/
theorem cluster_cost_le_of_dist {𝒳 : Type*} [MetricSpace 𝒳] {z : ℕ} (hz : z = 1 ∨ z = 2)
    (X : Finset 𝒳) (σ : 𝒳 → ℝ≥0) (cstar y : 𝒳) {d : ℝ} (hd : dist cstar y ≤ d) :
    let W : ℝ := ∑ x ∈ X, (σ x : ℝ)
    let OPT : ℝ := ∑ x ∈ X, (σ x : ℝ) * dist x cstar ^ z
    ∑ x ∈ X, (σ x : ℝ) * dist x y ^ z ≤
      if z = 1 then OPT + W * d else (Real.sqrt OPT + Real.sqrt W * d) ^ 2 := by
  intro W OPT
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
  have hOPT_nn : 0 ≤ OPT := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hd_nn : 0 ≤ d := dist_nonneg.trans hd
  rcases hz with rfl | rfl
  · simp only [↓reduceIte, pow_one]
    calc
      ∑ x ∈ X, (σ x : ℝ) * dist x y
          ≤ ∑ x ∈ X, (σ x : ℝ) * (dist x cstar + d) :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
          ((dist_triangle x cstar y).trans (by linarith)) (NNReal.coe_nonneg _)
      _ = OPT + W * d := by
        dsimp only [OPT, W]
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
  · simp only [OfNat.ofNat_ne_one, ↓reduceIte]
    have hcs : ∑ x ∈ X, (σ x : ℝ) * dist x cstar ≤ Real.sqrt OPT * Real.sqrt W := by
      have hsq := weighted_sq_sum_le X (fun x ↦ (σ x : ℝ)) (fun _ _ ↦ NNReal.coe_nonneg _)
        (fun x ↦ dist x cstar)
      have hprod : (∑ x ∈ X, (σ x : ℝ) * dist x cstar) ^ 2 ≤ (Real.sqrt OPT * Real.sqrt W) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hOPT_nn, Real.sq_sqrt hW_nn, mul_comm]
        exact hsq
      have hsum_nn : 0 ≤ ∑ x ∈ X, (σ x : ℝ) * dist x cstar :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg _) dist_nonneg
      nlinarith [mul_nonneg (Real.sqrt_nonneg OPT) (Real.sqrt_nonneg W)]
    have htri : ∑ x ∈ X, (σ x : ℝ) * dist x y ^ 2 ≤
        OPT + 2 * d * (∑ x ∈ X, (σ x : ℝ) * dist x cstar) + W * d ^ 2 := by
      have hpt : ∀ x ∈ X, (σ x : ℝ) * dist x y ^ 2 ≤
          (σ x : ℝ) * (dist x cstar ^ 2 + 2 * d * dist x cstar + d ^ 2) := by
        intro x _
        have h1 : dist x y ≤ dist x cstar + d := (dist_triangle x cstar y).trans (by linarith)
        have h2 : dist x y ^ 2 ≤ (dist x cstar + d) ^ 2 := by
          nlinarith [dist_nonneg (x := x) (y := y)]
        have h3 : (dist x cstar + d) ^ 2 = dist x cstar ^ 2 + 2 * d * dist x cstar + d ^ 2 := by
          ring
        rw [← h3]
        exact mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg _)
      calc
        ∑ x ∈ X, (σ x : ℝ) * dist x y ^ 2
            ≤ ∑ x ∈ X, (σ x : ℝ) * (dist x cstar ^ 2 + 2 * d * dist x cstar + d ^ 2) :=
          Finset.sum_le_sum hpt
        _ = OPT + 2 * d * (∑ x ∈ X, (σ x : ℝ) * dist x cstar) + W * d ^ 2 := by
          dsimp only [OPT, W]
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
    have hexp : (Real.sqrt OPT + Real.sqrt W * d) ^ 2 =
        OPT + 2 * d * (Real.sqrt OPT * Real.sqrt W) + W * d ^ 2 := by
      have h1 : Real.sqrt OPT ^ 2 = OPT := Real.sq_sqrt hOPT_nn
      have h2 : Real.sqrt W ^ 2 = W := Real.sq_sqrt hW_nn
      nlinarith
    rw [hexp]
    have hmul := mul_le_mul_of_nonneg_left hcs (show (0 : ℝ) ≤ 2 * d by positivity)
    linarith

/-- Explicit single-sample hit probability lower bound `p_min(z, k, ε) = Ω(ε^(z+3) / k^2)` in the
`gjk20` center-list construction. -/
noncomputable def gjkHitProbMin (z k : ℕ) (ε : ℝ) : ℝ :=
  let δ := ε / 64
  let γ := δ / 2
  let η := δ ^ 2 / 64
  (γ / (1 + γ)) * (δ / 4) ^ z * (η / (k : ℝ)) / (32 * ((k : ℝ) + 1))

theorem gjkHitProbMin_pos {z k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    0 < gjkHitProbMin z k ε := by
  unfold gjkHitProbMin
  dsimp only
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  positivity

/-- Number of boosted `k`-means++ repetitions ensuring failure probability `≤ δ / 2`. -/
noncomputable def gjkKMeansReps (δ : ℝ) : ℕ :=
  Nat.ceil (Real.log (2 / δ) / Real.log 2) + 1

/-- Number of one-shot IID `D^z`-samples ensuring all `k` clusters are covered with probability
at least `1 - δ / 2`. -/
noncomputable def gjkSampleCount (z k : ℕ) (ε δ : ℝ) : ℕ :=
  Nat.ceil ((1 / gjkHitProbMin z k ε) * Real.log (2 * (k : ℝ) / δ)) + 1

/-- Explicit polynomial size bound `|M| ≤ k + gjkSampleCount z k ε δ`. -/
noncomputable def gjkSizeBound (z k : ℕ) (ε δ : ℝ) : ℕ :=
  k + gjkSampleCount z k ε δ

theorem half_pow_gjkKMeansReps_le {δ : ℝ} (hδ0 : 0 < δ) :
    (1 / 2 : ℝ) ^ (gjkKMeansReps δ + 1) ≤ δ / 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2d : 0 < 2 / δ := by positivity
  have hceil : Real.log (2 / δ) / Real.log 2 ≤ (gjkKMeansReps δ : ℝ) := by
    unfold gjkKMeansReps
    have h1 := Nat.le_ceil (Real.log (2 / δ) / Real.log 2)
    push_cast
    linarith
  have hmul : Real.log (2 / δ) ≤ (gjkKMeansReps δ : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2).mp hceil
  have h2pow : 2 / δ ≤ (2 : ℝ) ^ gjkKMeansReps δ := by
    calc
      2 / δ = Real.exp (Real.log (2 / δ)) := (Real.exp_log h2d).symm
      _ ≤ Real.exp ((gjkKMeansReps δ : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hmul
      _ = (Real.exp (Real.log 2)) ^ gjkKMeansReps δ := by rw [Real.exp_nat_mul]
      _ = (2 : ℝ) ^ gjkKMeansReps δ := by rw [Real.exp_log (by norm_num)]
  have hinv : (1 / 2 : ℝ) ^ gjkKMeansReps δ ≤ δ / 2 := by
    rw [one_div, inv_pow, inv_le_comm₀ (by positivity) (by positivity)]
    simpa [inv_div] using h2pow
  calc
    (1 / 2 : ℝ) ^ (gjkKMeansReps δ + 1) = (1 / 2 : ℝ) ^ gjkKMeansReps δ * (1 / 2 : ℝ) := by
      rw [pow_succ]
    _ ≤ (1 / 2 : ℝ) ^ gjkKMeansReps δ := by
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (gjkKMeansReps δ)]
    _ ≤ δ / 2 := hinv

theorem exp_neg_gjkHitProbMin_mul_le {z k : ℕ} (hk : 0 < k) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) :
    Real.exp (-gjkHitProbMin z k ε * (gjkSampleCount z k ε δ : ℝ)) ≤ δ / (2 * (k : ℝ)) := by
  have hp : 0 < gjkHitProbMin z k ε := gjkHitProbMin_pos hk hε
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hceil : (1 / gjkHitProbMin z k ε) * Real.log (2 * (k : ℝ) / δ) ≤
      (gjkSampleCount z k ε δ : ℝ) := by
    unfold gjkSampleCount
    have h1 := Nat.le_ceil ((1 / gjkHitProbMin z k ε) * Real.log (2 * (k : ℝ) / δ))
    push_cast
    linarith
  have hprod : Real.log (2 * (k : ℝ) / δ) ≤
      gjkHitProbMin z k ε * (gjkSampleCount z k ε δ : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hceil hp.le
    have hcancel : gjkHitProbMin z k ε * ((1 / gjkHitProbMin z k ε) *
        Real.log (2 * (k : ℝ) / δ)) = Real.log (2 * (k : ℝ) / δ) := by
      field_simp [hp.ne']
    linarith
  calc
    Real.exp (-gjkHitProbMin z k ε * (gjkSampleCount z k ε δ : ℝ))
        = Real.exp (-(gjkHitProbMin z k ε * (gjkSampleCount z k ε δ : ℝ))) := by ring_nf
    _ ≤ Real.exp (-Real.log (2 * (k : ℝ) / δ)) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (Real.log (2 * (k : ℝ) / δ)))⁻¹ := Real.exp_neg _
    _ = (2 * (k : ℝ) / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
    _ = δ / (2 * (k : ℝ)) := by field_simp [hδ0.ne', hkpos.ne']

/-- Core `MetricProg` for Theorem 2 (`thm:gjk`) and its `X ⊆ F` variant:
1. Run boosted `k`-means++ (`gjkKMeansReps δ + 1` trials) to obtain `(B, cur)`.
2. Draw `m = gjkSampleCount z k ε δ` IID `D^z`-samples from `X` using `cur`.
3. If `useClientsDirectly = true` (when `X ⊆ F`), return `B ∪ image(samples)`; otherwise snap
   every point in `B ∪ image(samples)` to its nearest facility in `F`. -/
noncomputable def gjkCenterListProg {𝒳 : Type u} [DecidableEq 𝒳]
    (X F : Finset 𝒳) (hF : F.Nonempty) (w : 𝒳 → ℝ≥0) (z k : ℕ) (ε δ : ℝ)
    (useClientsDirectly : Bool) : MetricProg 𝒳 (Finset 𝒳) :=
  if hw : 0 < ∑ x ∈ X, w x then
    let r := gjkKMeansReps δ
    let m := gjkSampleCount z k ε δ
    (boostedKMeansPPProg X w hw z k r).bind fun p ↦
      (MetricProg.sampleIID X (dzSamplePMFOfTable X w hw fun x ↦ p.2 x ^ z)
        (fun _ hx ↦ mem_of_mem_support_dzSamplePMFOfTable hx) m).bind fun v ↦
          let raw : Finset 𝒳 := p.1 ∪ Finset.univ.image v
          if useClientsDirectly then .ret raw
          else snapListProg F hF (raw.toList.take (k + m))
  else
    .ret {hF.choose}

/-- Exact worst-case oracle-query and scan complexity `O((|X| + |F|) * |M|)` of
`gjkCenterListProg`. -/
theorem gjkCenterListProg_cost_le {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X F : Finset 𝒳) (hF : F.Nonempty) (w : 𝒳 → ℝ≥0) (z k : ℕ) (hk : 0 < k)
    (ε δ : ℝ) (useClientsDirectly : Bool) :
    (gjkCenterListProg X F hF w z k ε δ useClientsDirectly).cost ≤
      (2 * (gjkKMeansReps δ + 1) + 1) * (X.card + F.card) * gjkSizeBound z k ε δ := by
  unfold gjkCenterListProg gjkSizeBound
  by_cases hw : 0 < ∑ x ∈ X, w x
  · simp only [hw, ↓reduceDIte]
    set r := gjkKMeansReps δ
    set m := gjkSampleCount z k ε δ
    have hstep2 : ∀ (p : Finset 𝒳 × (𝒳 → ℝ)),
        ((MetricProg.sampleIID X (dzSamplePMFOfTable X w hw fun x ↦ p.2 x ^ z)
          (fun _ hx ↦ mem_of_mem_support_dzSamplePMFOfTable hx) m).bind fun v ↦
            let raw : Finset 𝒳 := p.1 ∪ Finset.univ.image v
            if useClientsDirectly then .ret raw
            else snapListProg F hF (raw.toList.take (k + m))).cost ≤
        m * X.card + (k + m) * F.card := by
      intro p
      have hbind := MetricProg.cost_bind_le
        (MetricProg.sampleIID X (dzSamplePMFOfTable X w hw fun x ↦ p.2 x ^ z)
          (fun _ hx ↦ mem_of_mem_support_dzSamplePMFOfTable hx) m)
        (fun v ↦ let raw : Finset 𝒳 := p.1 ∪ Finset.univ.image v
          if useClientsDirectly then .ret raw else snapListProg F hF (raw.toList.take (k + m)))
        (B := (k + m) * F.card) ?_
      · exact hbind.trans (Nat.add_le_add_right (MetricProg.sampleIID_cost ..) _)
      · intro v
        dsimp only
        cases useClientsDirectly
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine (snapListProg_cost F hF _).trans ?_
          exact Nat.mul_le_mul_right F.card (List.length_take_le (k + m) _)
        · simp only [↓reduceIte, MetricProg.cost_ret]
          exact Nat.zero_le _
    have hbind1 := MetricProg.cost_bind_le (B := m * X.card + (k + m) * F.card)
      (boostedKMeansPPProg X w hw z k r) _ hstep2
    have hkm := boostedKMeansPPProg_cost_le X w hw z k hk r
    have hcomb : 2 * (r + 1) * k * X.card + (m * X.card + (k + m) * F.card) ≤
        (2 * (r + 1) + 1) * (X.card + F.card) * (k + m) := by
      have h1 : 2 * (r + 1) * k * X.card + m * X.card ≤
          (2 * (r + 1) + 1) * X.card * (k + m) := by
        have hkm1 : 2 * (r + 1) * k * X.card ≤ 2 * (r + 1) * (k + m) * X.card :=
          Nat.mul_le_mul_right X.card (Nat.mul_le_mul_left (2 * (r + 1)) (Nat.le_add_right k m))
        have hm1 : m * X.card ≤ (k + m) * X.card :=
          Nat.mul_le_mul_right X.card (Nat.le_add_left m k)
        calc
          2 * (r + 1) * k * X.card + m * X.card
              ≤ 2 * (r + 1) * (k + m) * X.card + (k + m) * X.card := Nat.add_le_add hkm1 hm1
          _ = (2 * (r + 1) + 1) * X.card * (k + m) := by ring
      have h2 : (k + m) * F.card ≤ (2 * (r + 1) + 1) * F.card * (k + m) := by
        have h1le : 1 ≤ 2 * (r + 1) + 1 := by omega
        calc
          (k + m) * F.card = 1 * F.card * (k + m) := by ring
          _ ≤ (2 * (r + 1) + 1) * F.card * (k + m) :=
            Nat.mul_le_mul_right (k + m) (Nat.mul_le_mul_right F.card h1le)
      calc
        2 * (r + 1) * k * X.card + (m * X.card + (k + m) * F.card)
            = (2 * (r + 1) * k * X.card + m * X.card) + (k + m) * F.card := by ring
        _ ≤ (2 * (r + 1) + 1) * X.card * (k + m) + (2 * (r + 1) + 1) * F.card * (k + m) :=
          Nat.add_le_add h1 h2
        _ = (2 * (r + 1) + 1) * (X.card + F.card) * (k + m) := by ring
    exact (hbind1.trans (Nat.add_le_add_right hkm _)).trans hcomb
  · simp only [hw, ↓reduceDIte, MetricProg.cost_ret]
    exact Nat.zero_le _

/-- Support invariants of `gjkCenterListProg`: `M ⊆ F`, `M.Nonempty`, and
`M.card ≤ gjkSizeBound z k ε δ`. -/
theorem gjkCenterListProg_support {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X F : Finset 𝒳) (hF : F.Nonempty) (w : 𝒳 → ℝ≥0) (z k : ℕ) (hk : 0 < k)
    (ε δ : ℝ) (useClientsDirectly : Bool) (hXF : useClientsDirectly = true → X ⊆ F)
    {M : Finset 𝒳} (hM : M ∈ (gjkCenterListProg X F hF w z k ε δ useClientsDirectly).eval.support) :
    M ⊆ F ∧ M.Nonempty ∧ M.card ≤ gjkSizeBound z k ε δ := by
  unfold gjkCenterListProg at hM
  unfold gjkSizeBound
  by_cases hw : 0 < ∑ x ∈ X, w x
  · simp only [hw, ↓reduceDIte, MetricProg.eval_bind, PMF.mem_support_bind_iff] at hM
    obtain ⟨p, hp, v, hv, hM'⟩ := hM
    have hp_supp := boostedKMeansPPProg_support X w hw z k hk (gjkKMeansReps δ) hp
    have hv_X : ∀ j : Fin (gjkSampleCount z k ε δ), v j ∈ X := by
      rw [MetricProg.sampleIID_eval, Cslib.Probability.PMF.mem_support_iid_iff] at hv
      exact fun j ↦ mem_of_mem_support_dzSamplePMFOfTable (hv j)
    let raw : Finset 𝒳 := p.1 ∪ Finset.univ.image v
    have hraw_X : raw ⊆ X := by
      refine Finset.union_subset hp_supp.1 ?_
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact hv_X j
    have hraw_ne : raw.Nonempty := hp_supp.2.1.mono Finset.subset_union_left
    have hraw_card : raw.card ≤ k + gjkSampleCount z k ε δ := by
      have himg : (Finset.univ.image v).card ≤ gjkSampleCount z k ε δ := by
        simpa [Fintype.card_fin] using Finset.card_image_le (s := Finset.univ) (f := v)
      calc
        raw.card ≤ p.1.card + (Finset.univ.image v).card := Finset.card_union_le ..
        _ ≤ k + gjkSampleCount z k ε δ := Nat.add_le_add hp_supp.2.2.1 himg
    cases hdir : useClientsDirectly
    · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hM'
      have htake : raw.toList.take (k + gjkSampleCount z k ε δ) = raw.toList :=
        List.take_of_length_le (by rw [Finset.length_toList]; exact hraw_card)
      obtain ⟨M₀, hM₀_eval, hM₀F, hM₀card, hM₀near⟩ := snapListProg_eval F hF
        (raw.toList.take (k + gjkSampleCount z k ε δ))
      rw [hM₀_eval, PMF.mem_support_pure_iff] at hM'
      subst hM'
      obtain ⟨x₀, hx₀⟩ := hraw_ne
      obtain ⟨f₀, hf₀M, _⟩ := hM₀near x₀ (by rw [htake]; exact Finset.mem_toList.mpr hx₀)
      refine ⟨hM₀F, ⟨f₀, hf₀M⟩, hM₀card.trans (List.length_take_le _ _)⟩
    · simp only [hdir, ↓reduceIte, MetricProg.eval_ret, PMF.mem_support_pure_iff] at hM'
      subst hM'
      exact ⟨hraw_X.trans (hXF hdir), hraw_ne, hraw_card⟩
  · simp only [hw, ↓reduceDIte, MetricProg.eval_ret, PMF.mem_support_pure_iff] at hM
    subst hM
    refine ⟨Finset.singleton_subset_iff.mpr hF.choose_spec, Finset.singleton_nonempty _, ?_⟩
    simp only [Finset.card_singleton]
    omega

/-- Algebraic bound for a single cluster `i` when a center `y` lies within distance
`c_fac * ((1 + δ) * r_i + r_add)` of `cstar` (`c_fac ∈ {1, 2}`, `δ = ε / 64`, `η = δ^2 / 64`). -/
private theorem single_cluster_approx_bound {𝒳 : Type*} [MetricSpace 𝒳] {z k : ℕ}
    (hz : z = 1 ∨ z = 2) (hk : 0 < k) {ε c_fac : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hcfac : c_fac = 1 ∨ c_fac = 2) (X : Finset 𝒳) (σi : 𝒳 → ℝ≥0) (cstar y : 𝒳)
    {OPT_total : ℝ} (hOPT_nn : 0 ≤ OPT_total)
    (hWpos : 0 < ∑ x ∈ X, (σi x : ℝ))
    (hd : let W := ∑ x ∈ X, (σi x : ℝ)
      let OPTi := ∑ x ∈ X, (σi x : ℝ) * dist x cstar ^ z
      let δ := ε / 64
      let η := δ ^ 2 / 64
      let r_i := if z = 1 then OPTi / W else Real.sqrt (OPTi / W)
      let r_add := if z = 1 then (η / (k : ℝ)) * (OPT_total / W)
        else Real.sqrt ((η / (k : ℝ)) * (OPT_total / W))
      dist cstar y ≤ c_fac * ((1 + δ) * r_i + r_add)) :
    ∑ x ∈ X, (σi x : ℝ) * dist x y ^ z ≤
      ((1 + c_fac) ^ z + ε / 2) * (∑ x ∈ X, (σi x : ℝ) * dist x cstar ^ z) +
        (ε / (2 * (k : ℝ))) * OPT_total := by
  set W : ℝ := ∑ x ∈ X, (σi x : ℝ)
  set OPTi : ℝ := ∑ x ∈ X, (σi x : ℝ) * dist x cstar ^ z
  set δ : ℝ := ε / 64
  set η : ℝ := δ ^ 2 / 64
  have hOPTi_nn : 0 ≤ OPTi := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hδpos : 0 < δ := by positivity
  have hδle : δ ≤ 1 / 64 := by dsimp only [δ]; linarith
  have hcl := cluster_cost_le_of_dist hz X σi cstar y hd
  rcases hz with rfl | rfl
  · simp only [↓reduceIte, pow_one] at hcl hd ⊢
    have hmul : W * (c_fac * ((1 + δ) * (OPTi / W) + η / (k : ℝ) * (OPT_total / W))) =
        c_fac * (1 + δ) * OPTi + c_fac * (η / (k : ℝ)) * OPT_total := by
      field_simp [hWpos.ne']
    rw [hmul] at hcl
    have h1 : 1 + c_fac * (1 + δ) ≤ (1 + c_fac) + ε / 2 := by
      rcases hcfac with rfl | rfl <;> dsimp only [δ] <;> linarith
    have h2 : c_fac * (η / (k : ℝ)) ≤ ε / (2 * (k : ℝ)) := by
      have hnum : c_fac * η ≤ ε / 2 := by
        rcases hcfac with rfl | rfl <;> dsimp only [η, δ] <;> nlinarith
      calc
        c_fac * (η / (k : ℝ)) = (c_fac * η) / (k : ℝ) := by ring
        _ ≤ (ε / 2) / (k : ℝ) := div_le_div_of_nonneg_right hnum hkpos.le
        _ = ε / (2 * (k : ℝ)) := by ring
    have h1' := mul_le_mul_of_nonneg_right h1 hOPTi_nn
    have h2' := mul_le_mul_of_nonneg_right h2 hOPT_nn
    have hOPTi_eq : ∑ x ∈ X, (σi x : ℝ) * dist x cstar = OPTi := by simp [OPTi]
    have hdist : OPTi + (c_fac * (1 + δ) * OPTi + c_fac * (η / (k : ℝ)) * OPT_total) =
        (1 + c_fac * (1 + δ)) * OPTi + c_fac * (η / (k : ℝ)) * OPT_total := by ring
    rw [hOPTi_eq, hdist] at hcl
    exact hcl.trans (add_le_add h1' h2')
  · simp only [OfNat.ofNat_ne_one, ↓reduceIte] at hcl hd ⊢
    have hW_sqrt : Real.sqrt W * Real.sqrt (OPTi / W) = Real.sqrt OPTi := by
      rw [← Real.sqrt_mul hWpos.le, mul_div_cancel₀ _ hWpos.ne']
    have hW_sqrt2 : Real.sqrt W * Real.sqrt (η / (k : ℝ) * (OPT_total / W)) =
        Real.sqrt (η / (k : ℝ) * OPT_total) := by
      rw [← Real.sqrt_mul hWpos.le]
      congr 1
      field_simp [hWpos.ne']
    have hlin : Real.sqrt OPTi + Real.sqrt W *
        (c_fac * ((1 + δ) * Real.sqrt (OPTi / W) +
          Real.sqrt (η / (k : ℝ) * (OPT_total / W)))) =
        (1 + c_fac * (1 + δ)) * Real.sqrt OPTi +
          c_fac * Real.sqrt (η / (k : ℝ) * OPT_total) := by
      have h1 : Real.sqrt W * (c_fac * ((1 + δ) * Real.sqrt (OPTi / W) +
          Real.sqrt (η / (k : ℝ) * (OPT_total / W)))) =
          c_fac * (1 + δ) * (Real.sqrt W * Real.sqrt (OPTi / W)) +
          c_fac * (Real.sqrt W * Real.sqrt (η / (k : ℝ) * (OPT_total / W))) := by ring
      rw [h1, hW_sqrt, hW_sqrt2]
      ring
    rw [hlin] at hcl
    -- Apply `(A + B)^2 ≤ (1 + δ) * A^2 + (1 + 1 / δ) * B^2`
    set A : ℝ := (1 + c_fac * (1 + δ)) * Real.sqrt OPTi
    set B : ℝ := c_fac * Real.sqrt (η / (k : ℝ) * OPT_total)
    have hAB : (A + B) ^ 2 ≤ (1 + δ) * A ^ 2 + (1 + 1 / δ) * B ^ 2 := by
      have hsq : 0 ≤ (δ * A - B) ^ 2 / δ := div_nonneg (sq_nonneg _) hδpos.le
      have hexp : (1 + δ) * A ^ 2 + (1 + 1 / δ) * B ^ 2 - (A + B) ^ 2 = (δ * A - B) ^ 2 / δ := by
        field_simp [hδpos.ne']
        ring
      linarith
    have hA2 : A ^ 2 = (1 + c_fac * (1 + δ)) ^ 2 * OPTi := by
      dsimp only [A]
      rw [mul_pow, Real.sq_sqrt hOPTi_nn]
    have hB2 : B ^ 2 = c_fac ^ 2 * (η / (k : ℝ) * OPT_total) := by
      dsimp only [B]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hc1 : (1 + δ) * (1 + c_fac * (1 + δ)) ^ 2 ≤ (1 + c_fac) ^ 2 + ε / 2 := by
      have hδ2 : δ ^ 2 ≤ δ / 64 := by nlinarith
      have hδ3 : δ ^ 3 ≤ δ / 64 := by
        have : δ ^ 3 = δ * δ ^ 2 := by ring
        nlinarith [sq_nonneg δ]
      have hε_eq : ε / 2 = 32 * δ := by dsimp only [δ]; ring
      rw [hε_eq]
      rcases hcfac with rfl | rfl
      · have hexp : (1 + δ) * (1 + 1 * (1 + δ)) ^ 2 = 4 + 8 * δ + 5 * δ ^ 2 + δ ^ 3 := by ring
        linarith
      · have hexp : (1 + δ) * (1 + 2 * (1 + δ)) ^ 2 = 9 + 21 * δ + 16 * δ ^ 2 + 4 * δ ^ 3 := by
          ring
        linarith
    have hc2 : (1 + 1 / δ) * c_fac ^ 2 * (η / (k : ℝ)) ≤ ε / (2 * (k : ℝ)) := by
      have hnum : (1 + 1 / δ) * c_fac ^ 2 * η ≤ ε / 2 := by
        have h1d : (1 + 1 / δ) * η = (δ + 1) * δ / 64 := by
          dsimp only [η]
          field_simp [hδpos.ne']
        have hrew : (1 + 1 / δ) * c_fac ^ 2 * η = c_fac ^ 2 * ((1 + 1 / δ) * η) := by ring
        rw [hrew, h1d]
        rcases hcfac with rfl | rfl <;> dsimp only [δ] <;> nlinarith
      calc
        (1 + 1 / δ) * c_fac ^ 2 * (η / (k : ℝ)) = ((1 + 1 / δ) * c_fac ^ 2 * η) / (k : ℝ) := by
          ring
        _ ≤ (ε / 2) / (k : ℝ) := div_le_div_of_nonneg_right hnum hkpos.le
        _ = ε / (2 * (k : ℝ)) := by ring
    calc
      ∑ x ∈ X, (σi x : ℝ) * dist x y ^ 2 ≤ (A + B) ^ 2 := hcl
      _ ≤ (1 + δ) * A ^ 2 + (1 + 1 / δ) * B ^ 2 := hAB
      _ = (1 + δ) * (1 + c_fac * (1 + δ)) ^ 2 * OPTi +
            ((1 + 1 / δ) * c_fac ^ 2 * (η / (k : ℝ))) * OPT_total := by
        rw [hA2, hB2]; ring
      _ ≤ ((1 + c_fac) ^ 2 + ε / 2) * OPTi + (ε / (2 * (k : ℝ))) * OPT_total :=
        add_le_add (mul_le_mul_of_nonneg_right hc1 hOPTi_nn)
          (mul_le_mul_of_nonneg_right hc2 hOPT_nn)

/-- Core hit-probability lower bound for a Case-B (far-from-`B`) cluster `i`. -/
private theorem hard_cluster_hit_prob_ge {𝒳 : Type*} [MetricSpace 𝒳] {z k : ℕ}
    (hz : z = 1 ∨ z = 2) (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {X B : Finset 𝒳} (hBne : B.Nonempty) {w : 𝒳 → ℝ≥0} (hw : 0 < ∑ x ∈ X, w x)
    {σi : 𝒳 → ℝ≥0} (hσw : ∀ x ∈ X, σi x ≤ w x) (cstar : 𝒳)
    {OPT_total : ℝ} (hOPT_nn : 0 ≤ OPT_total)
    (hΦ_pos : 0 < unconstrainedCostSet X w z B)
    (hΦ_le : unconstrainedCostSet X w z B ≤ 32 * ((k : ℝ) + 1) * OPT_total)
    (hWpos : 0 < ∑ x ∈ X, (σi x : ℝ))
    (hfar : let W := ∑ x ∈ X, (σi x : ℝ)
      let OPTi := ∑ x ∈ X, (σi x : ℝ) * dist x cstar ^ z
      let δ := ε / 64
      let η := δ ^ 2 / 64
      let r_i := if z = 1 then OPTi / W else Real.sqrt (OPTi / W)
      let r_add := if z = 1 then (η / (k : ℝ)) * (OPT_total / W)
        else Real.sqrt ((η / (k : ℝ)) * (OPT_total / W))
      ∀ b ∈ B, (1 + δ) * r_i + r_add < dist cstar b) :
    let W := ∑ x ∈ X, (σi x : ℝ)
    let OPTi := ∑ x ∈ X, (σi x : ℝ) * dist x cstar ^ z
    let γ := (ε / 64) / 2
    gjkHitProbMin z k ε ≤
      ((dzSamplePMF X w hw z B).toOuterMeasure
        { x | x ∈ X ∧ dist x cstar ^ z ≤ (1 + γ) * (OPTi / W) }).toReal := by
  intro W OPTi γ
  set δ : ℝ := ε / 64
  set η : ℝ := δ ^ 2 / 64
  set r_i : ℝ := if z = 1 then OPTi / W else Real.sqrt (OPTi / W)
  set r_add : ℝ := if z = 1 then (η / (k : ℝ)) * (OPT_total / W)
    else Real.sqrt ((η / (k : ℝ)) * (OPT_total / W))
  have hOPTi_nn : 0 ≤ OPTi := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hδpos : 0 < δ := by positivity
  have hδle : δ ≤ 1 / 64 := by dsimp only [δ]; linarith
  have hγpos : 0 < γ := by positivity
  have hri_nn : 0 ≤ r_i := by dsimp only [r_i]; split_ifs <;> positivity
  have hradd_nn : 0 ≤ r_add := by dsimp only [r_add]; split_ifs <;> positivity
  classical
  let G : Set 𝒳 := { x | x ∈ X ∧ dist x cstar ^ z ≤ (1 + γ) * (OPTi / W) }
  let Gfin : Finset 𝒳 := X.filter (· ∈ G)
  -- Step 1: Markov lower bound on `∑ x ∈ Gfin, σi x ≥ (γ / (1 + γ)) * W`
  have hGweight : (γ / (1 + γ)) * W ≤ ∑ x ∈ Gfin, (σi x : ℝ) := by
    have hbad : (1 + γ) * (OPTi / W) * (∑ x ∈ X \ Gfin, (σi x : ℝ)) ≤ OPTi := by
      rw [Finset.mul_sum]
      calc
        ∑ x ∈ X \ Gfin, (1 + γ) * (OPTi / W) * (σi x : ℝ)
            ≤ ∑ x ∈ X \ Gfin, (σi x : ℝ) * dist x cstar ^ z := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hxX : x ∈ X := (Finset.mem_sdiff.mp hx).1
          have hxnotG : x ∉ Gfin := (Finset.mem_sdiff.mp hx).2
          have hgt : (1 + γ) * (OPTi / W) < dist x cstar ^ z := by
            by_contra hle
            push Not at hle
            exact hxnotG (Finset.mem_filter.mpr ⟨hxX, ⟨hxX, hle⟩⟩)
          have hmul := mul_le_mul_of_nonneg_left hgt.le (NNReal.coe_nonneg (σi x))
          linarith
        _ ≤ OPTi := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ by
          positivity
    have hsplitW : ∑ x ∈ Gfin, (σi x : ℝ) + ∑ x ∈ X \ Gfin, (σi x : ℝ) = W := by
      rw [add_comm]
      simpa [W] using Finset.sum_sdiff (s₁ := Gfin) (s₂ := X) (Finset.filter_subset _ _)
        (f := fun x ↦ (σi x : ℝ))
    have h1γ : 0 < 1 + γ := by positivity
    by_cases hOPTi0 : OPTi = 0
    · have hXdiff0 : ∑ x ∈ X \ Gfin, (σi x : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hxX : x ∈ X := (Finset.mem_sdiff.mp hx).1
        have hxnotG : x ∉ Gfin := (Finset.mem_sdiff.mp hx).2
        have hterm0 : (σi x : ℝ) * dist x cstar ^ z = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ by positivity).mp hOPTi0 x hxX
        rcases mul_eq_zero.mp hterm0 with hσ0 | hd0
        · exact hσ0
        · exfalso
          apply hxnotG
          refine Finset.mem_filter.mpr ⟨hxX, ⟨hxX, ?_⟩⟩
          rw [hd0, hOPTi0, zero_div, mul_zero]
      have hGeW : ∑ x ∈ Gfin, (σi x : ℝ) = W := by linarith
      rw [hGeW]
      have hfrac : γ / (1 + γ) ≤ 1 := by rw [div_le_one h1γ]; linarith
      nlinarith
    · have hOPTi_pos : 0 < OPTi := lt_of_le_of_ne hOPTi_nn (Ne.symm hOPTi0)
      have hbad_le : ∑ x ∈ X \ Gfin, (σi x : ℝ) ≤ W / (1 + γ) := by
        have hpos : 0 < (1 + γ) * (OPTi / W) := by positivity
        have hle := (le_div_iff₀' hpos).mpr hbad
        have heq : OPTi / ((1 + γ) * (OPTi / W)) = W / (1 + γ) := by
          field_simp [hOPTi_pos.ne', hWpos.ne', h1γ.ne']
        linarith
      have heq : W - W / (1 + γ) = (γ / (1 + γ)) * W := by
        field_simp [h1γ.ne']
        ring
      linarith
  -- Step 2: Every `x ∈ Gfin` has `pointDistPow z x B ≥ (δ / 4)^z * (η / k) * (OPT_total / W)`
  have hGdist : ∀ x ∈ Gfin,
      (δ / 4) ^ z * ((η / (k : ℝ)) * (OPT_total / W)) ≤ pointDistPow z x B := by
    intro x hx
    have hxG : dist x cstar ^ z ≤ (1 + γ) * (OPTi / W) := (Finset.mem_filter.mp hx).2.2
    obtain ⟨b, hbB, hbeq⟩ := exists_mem_pointDistPow_eq z x hBne
    have hdb : (1 + δ) * r_i + r_add < dist cstar b := hfar b hbB
    have hxc : dist x cstar ≤ (1 + δ / 2) * r_i := by
      rcases hz with rfl | rfl
      · simp only [pow_one] at hxG ⊢
        dsimp only [r_i]
        simp only [↓reduceIte]
        exact hxG
      · dsimp only [r_i]
        simp only [OfNat.ofNat_ne_one, ↓reduceIte]
        have hsq : dist x cstar ^ 2 ≤ ((1 + δ / 2) * Real.sqrt (OPTi / W)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (div_nonneg hOPTi_nn hWpos.le)]
          have hc : 1 + γ ≤ (1 + δ / 2) ^ 2 := by
            have : (1 + δ / 2) ^ 2 = 1 + δ + δ ^ 2 / 4 := by ring
            have hγeq : γ = δ / 2 := rfl
            nlinarith [sq_nonneg δ]
          exact hxG.trans (mul_le_mul_of_nonneg_right hc (div_nonneg hOPTi_nn hWpos.le))
        nlinarith [dist_nonneg (x := x) (y := cstar),
          mul_nonneg (show (0 : ℝ) ≤ 1 + δ / 2 by linarith) (Real.sqrt_nonneg (OPTi / W))]
    have htri : dist cstar b ≤ dist x cstar + dist x b := by
      have h1 := dist_triangle cstar x b
      rw [dist_comm cstar x] at h1
      exact h1
    have hdxb : (δ / 4) * r_add ≤ dist x b := by
      have h1 : (1 + δ) * r_i ≤ dist cstar b := by linarith
      have h2 : dist x cstar ≤ ((1 + δ / 2) / (1 + δ)) * dist cstar b := by
        have h1δ : 0 < 1 + δ := by linarith
        have hri_le : r_i ≤ dist cstar b / (1 + δ) := (le_div_iff₀' h1δ).mpr h1
        calc
          dist x cstar ≤ (1 + δ / 2) * r_i := hxc
          _ ≤ (1 + δ / 2) * (dist cstar b / (1 + δ)) :=
            mul_le_mul_of_nonneg_left hri_le (by linarith)
          _ = ((1 + δ / 2) / (1 + δ)) * dist cstar b := by ring
      have h3 : (δ / (2 * (1 + δ))) * dist cstar b ≤ dist x b := by
        have h1δ : 0 < 1 + δ := by linarith
        have hsub : (1 - (1 + δ / 2) / (1 + δ)) * dist cstar b =
            (δ / (2 * (1 + δ))) * dist cstar b := by
          field_simp [h1δ.ne']
          ring
        linarith
      have h4 : δ / 4 ≤ δ / (2 * (1 + δ)) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        nlinarith
      have h5 : r_add ≤ dist cstar b := by
        have : 0 ≤ (1 + δ) * r_i := by positivity
        linarith
      calc
        (δ / 4) * r_add ≤ (δ / 4) * dist cstar b := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ ≤ (δ / (2 * (1 + δ))) * dist cstar b := mul_le_mul_of_nonneg_right h4 dist_nonneg
        _ ≤ dist x b := h3
    rw [← hbeq]
    have hpow : ((δ / 4) * r_add) ^ z ≤ dist x b ^ z :=
      pow_le_pow_left₀ (mul_nonneg (by positivity) hradd_nn) hdxb z
    have hradd_pow : r_add ^ z = (η / (k : ℝ)) * (OPT_total / W) := by
      rcases hz with rfl | rfl
      · simp [r_add]
      · dsimp only [r_add]
        simp only [OfNat.ofNat_ne_one, ↓reduceIte]
        exact Real.sq_sqrt (by positivity)
    rw [mul_pow, hradd_pow] at hpow
    exact hpow
  -- Step 3: Sum over `Gfin` and divide by `Φ_z(X, w, B) ≤ 32 * (k + 1) * OPT_total`
  have hsupp : ∀ x ∈ (dzSamplePMF X w hw z B).support, x ∈ X := fun _ hx ↦
    mem_of_mem_support_dzSamplePMF hx
  rw [toOuterMeasure_toReal_eq_sum_filter hsupp]
  refine le_of_le_of_eq ?_ (Finset.sum_congr (s₁ := Gfin) (by ext x; simp [Gfin, G])
    fun _ _ ↦ rfl)
  have hsum_eq : ∑ x ∈ Gfin, ((dzSamplePMF X w hw z B) x).toReal =
      (∑ x ∈ Gfin, (w x : ℝ) * pointDistPow z x B) / unconstrainedCostSet X w z B := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    exact dzSamplePMF_apply_toReal hΦ_pos (Finset.mem_filter.mp hx).1
  rw [hsum_eq]
  have hnum : (γ / (1 + γ)) * (δ / 4) ^ z * (η / (k : ℝ)) * OPT_total ≤
      ∑ x ∈ Gfin, (w x : ℝ) * pointDistPow z x B := by
    have hWne : W ≠ 0 := hWpos.ne'
    calc
      (γ / (1 + γ)) * (δ / 4) ^ z * (η / (k : ℝ)) * OPT_total
          = ((γ / (1 + γ)) * W) * ((δ / 4) ^ z * ((η / (k : ℝ)) * (OPT_total / W))) := by
        field_simp [hWne]
      _ ≤ (∑ x ∈ Gfin, (σi x : ℝ)) * ((δ / 4) ^ z * ((η / (k : ℝ)) * (OPT_total / W))) :=
        mul_le_mul_of_nonneg_right hGweight (by positivity)
      _ = ∑ x ∈ Gfin, (σi x : ℝ) * ((δ / 4) ^ z * ((η / (k : ℝ)) * (OPT_total / W))) := by
        rw [Finset.sum_mul]
      _ ≤ ∑ x ∈ Gfin, (w x : ℝ) * pointDistPow z x B := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hwx : (σi x : ℝ) ≤ (w x : ℝ) := NNReal.coe_le_coe.mpr
          (hσw x (Finset.mem_filter.mp hx).1)
        exact mul_le_mul hwx (hGdist x hx) (by positivity) (NNReal.coe_nonneg _)
  have hOPT_pos : 0 < OPT_total := by
    by_contra hle
    push Not at hle
    have h0 : OPT_total = 0 := le_antisymm hle hOPT_nn
    rw [h0, mul_zero] at hΦ_le
    linarith
  calc
    gjkHitProbMin z k ε
        = ((γ / (1 + γ)) * (δ / 4) ^ z * (η / (k : ℝ)) * OPT_total) /
            (32 * ((k : ℝ) + 1) * OPT_total) := by
      rw [mul_div_mul_right _ _ hOPT_pos.ne']
      rfl
    _ ≤ (∑ x ∈ Gfin, (w x : ℝ) * pointDistPow z x B) / (32 * ((k : ℝ) + 1) * OPT_total) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (∑ x ∈ Gfin, (w x : ℝ) * pointDistPow z x B) / unconstrainedCostSet X w z B :=
      div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (NNReal.coe_nonneg _) (pointDistPow_nonneg ..)) hΦ_pos hΦ_le

/-- Unified core correctness theorem for `gjkCenterListProg`: achieves approximation factor
`(1 + c_fac)^z + ε` (`3^z + ε` in general metric spaces; `2^z + ε` when `X ⊆ F`) with probability
at least `1 - δ`. -/
theorem gjkCenterListProg_prob_success {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X F : Finset 𝒳) (hF : F.Nonempty) (w : 𝒳 → ℝ≥0) {z k : ℕ}
    (hz : z = 1 ∨ z = 2) (hk : 0 < k) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (useClientsDirectly : Bool) (hXF : useClientsDirectly = true → X ⊆ F)
    {σ : 𝒳 → Fin k → ℝ≥0} (hσ : IsAssignment X w σ) :
    let inst : ClusteringInstance 𝒳 := ⟨X, ↑F, w, k⟩
    let α : ℝ := (if useClientsDirectly then (2 : ℝ) else 3) ^ z
    1 - δ ≤ ((gjkCenterListProg X F hF w z k ε δ useClientsDirectly).eval.toOuterMeasure
      { M | SatisfiesCenterApprox inst z α ε σ M }).toReal := by
  intro inst α
  set c_fac : ℝ := if useClientsDirectly then 1 else 2
  have hcfac : c_fac = 1 ∨ c_fac = 2 := by
    dsimp only [c_fac]; cases useClientsDirectly <;> simp
  have hcfac_nn : 0 ≤ c_fac := by rcases hcfac with h | h <;> linarith
  have hα_eq : α = (1 + c_fac) ^ z := by
    dsimp only [α, c_fac]
    cases useClientsDirectly <;> norm_num
  -- Handle `∑ x ∈ X, w x = 0` immediately
  by_cases hw : 0 < ∑ x ∈ X, w x
  · -- Pick optimal `cstar : Fin k → 𝒳` in `F` minimizing `assignCost X z · σ`
    have hex_opt : ∃ cstar : Fin k → 𝒳, (∀ i, cstar i ∈ F) ∧
        ∀ S : Fin k → 𝒳, (∀ i, S i ∈ F) → assignCost X z cstar σ ≤ assignCost X z S σ := by
      let g : (Fin k → { f : 𝒳 // f ∈ F }) → ℝ := fun C ↦ assignCost X z (fun i ↦ (C i).1) σ
      have hne : (Finset.univ : Finset (Fin k → { f : 𝒳 // f ∈ F })).Nonempty :=
        ⟨fun _ ↦ ⟨hF.choose, hF.choose_spec⟩, Finset.mem_univ _⟩
      obtain ⟨C₀, _, hC₀⟩ := Finset.exists_min_image Finset.univ g hne
      refine ⟨fun i ↦ (C₀ i).1, fun i ↦ (C₀ i).2, fun S hS ↦ ?_⟩
      exact hC₀ (fun i ↦ ⟨S i, hS i⟩) (Finset.mem_univ _)
    obtain ⟨cstar, hcstarF, hcstar_min⟩ := hex_opt
    set OPT : ℝ := assignCost X z cstar σ
    have hOPT_nn : 0 ≤ OPT := assignCost_nonneg X z cstar σ
    have hopt_le_OPT : unconstrainedOpt inst z ≤ OPT :=
      unconstrainedOpt_le_assignCost inst hk z hcstarF hσ
    -- Convert success bound `≥ 1 - δ` to failure bound `≤ δ`
    suffices hfail : ((gjkCenterListProg X F hF w z k ε δ useClientsDirectly).eval.toOuterMeasure
        { M | SatisfiesCenterApprox inst z α ε σ M }ᶜ).toReal ≤ δ by
      have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (gjkCenterListProg X F hF w z k ε δ useClientsDirectly).eval
        { M | SatisfiesCenterApprox inst z α ε σ M }
      linarith
    unfold gjkCenterListProg
    simp only [hw, ↓reduceDIte, MetricProg.eval_bind]
    set r := gjkKMeansReps δ
    set m := gjkSampleCount z k ε δ
    let GoodB : Set (Finset 𝒳 × (𝒳 → ℝ)) :=
      { p | unconstrainedCostSet X w z p.1 ≤ kmeansPPFactor z k * unconstrainedOpt inst z }
    have hpre_fail : ((boostedKMeansPPProg X w hw z k r).eval.toOuterMeasure GoodBᶜ).toReal ≤
        δ / 2 := by
      have hcompl : GoodBᶜ = { p | kmeansPPFactor z k * unconstrainedOpt inst z <
          unconstrainedCostSet X w z p.1 } := by
        ext p; simp [GoodB]
      rw [hcompl]
      exact (boostedKMeansPPProg_prob_bad_le inst hz hk ⟨hF.choose, hF.choose_spec⟩ hw r).trans
        (half_pow_gjkKMeansReps_le hδ0)
    -- Apply `toOuterMeasure_bind_failure_toReal_le`
    refine (Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (boostedKMeansPPProg X w hw z k r).eval _ GoodB _ (error := δ / 2)
      (by positivity) ?_).trans (by linarith)
    intro p hp_supp hp_good
    have hp_inv := boostedKMeansPPProg_support X w hw z k hk r hp_supp
    have hdz_eq : dzSamplePMFOfTable X w hw (fun x ↦ p.2 x ^ z) = dzSamplePMF X w hw z p.1 :=
      dzSamplePMFOfTable_eq_dzSamplePMF fun x hx ↦ (hp_inv.2.2.2 x hx).2
    have hΦ_le_OPT : unconstrainedCostSet X w z p.1 ≤ 32 * ((k : ℝ) + 1) * OPT := by
      calc
        unconstrainedCostSet X w z p.1 ≤ kmeansPPFactor z k * unconstrainedOpt inst z := hp_good
        _ ≤ (32 * ((k : ℝ) + 1)) * OPT :=
          mul_le_mul (kmeansPPFactor_le z k hz) hopt_le_OPT (unconstrainedOpt_nonneg inst z)
            (by positivity)
    -- Helper: given any `v : Fin m → 𝒳`, snapping/returning produces a deterministic `M`
    -- covering every point of `raw = p.1 ∪ image v` within factor `c_fac` of `dist x cstar`
    have hpost_spec : ∀ v : Fin m → 𝒳, (∀ j, v j ∈ X) →
        ∃ M : Finset 𝒳,
          ((let raw : Finset 𝒳 := p.1 ∪ Finset.univ.image v
            if useClientsDirectly then MetricProg.ret raw
            else snapListProg F hF (raw.toList.take (k + m))).eval = PMF.pure M) ∧
          M.Nonempty ∧
          ∀ x ∈ p.1 ∪ Finset.univ.image v, ∀ c ∈ F, ∃ f ∈ M, dist c f ≤ c_fac * dist x c := by
      intro v hvX
      let raw : Finset 𝒳 := p.1 ∪ Finset.univ.image v
      have hraw_card : raw.card ≤ k + m := by
        have himg : (Finset.univ.image v).card ≤ m := by
          simpa [Fintype.card_fin] using Finset.card_image_le (s := Finset.univ) (f := v)
        calc
          raw.card ≤ p.1.card + (Finset.univ.image v).card := Finset.card_union_le ..
          _ ≤ k + m := Nat.add_le_add hp_inv.2.2.1 himg
      have hraw_ne : raw.Nonempty := hp_inv.2.1.mono Finset.subset_union_left
      cases hdir : useClientsDirectly
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have htake : raw.toList.take (k + m) = raw.toList :=
          List.take_of_length_le (by rw [Finset.length_toList]; exact hraw_card)
        obtain ⟨M, hMeval, _, _, hMnear⟩ := snapListProg_eval F hF (raw.toList.take (k + m))
        obtain ⟨x₀, hx₀⟩ := hraw_ne
        obtain ⟨f₀, hf₀M, _⟩ := hMnear x₀ (by rw [htake]; exact Finset.mem_toList.mpr hx₀)
        refine ⟨M, hMeval, ⟨f₀, hf₀M⟩, fun x hx c hcF ↦ ?_⟩
        obtain ⟨f, hfM, hfmin⟩ := hMnear x (by rw [htake]; exact Finset.mem_toList.mpr hx)
        refine ⟨f, hfM, ?_⟩
        have h1 : dist x f ≤ dist x c := hfmin c hcF
        have h2 : dist c f ≤ dist c x + dist x f := dist_triangle c x f
        rw [dist_comm c x] at h2
        have hcf2 : c_fac = 2 := by simp [c_fac, hdir]
        rw [hcf2]
        linarith
      · simp only [↓reduceIte, MetricProg.eval_ret]
        refine ⟨raw, rfl, hraw_ne, fun x hx c _ ↦ ⟨x, hx, ?_⟩⟩
        have hcf1 : c_fac = 1 := by simp [c_fac, hdir]
        rw [hcf1, one_mul, dist_comm]
    -- Subcase 1: `unconstrainedCostSet X w z p.1 = 0` (every positive-weight `x ∈ X` is in `p.1`!)
    by_cases hΦ0 : unconstrainedCostSet X w z p.1 = 0
    · have hzero_fail : ∀ v ∈ (MetricProg.sampleIID X (dzSamplePMFOfTable X w hw fun x ↦ p.2 x ^ z)
          (fun _ hx ↦ mem_of_mem_support_dzSamplePMFOfTable hx) m).eval.support,
          ((let raw : Finset 𝒳 := p.1 ∪ Finset.univ.image v
            if useClientsDirectly then MetricProg.ret raw
            else snapListProg F hF (raw.toList.take (k + m))).eval.toOuterMeasure
              { M | SatisfiesCenterApprox inst z α ε σ M }ᶜ).toReal = 0 := by
        intro v hv
        have hvX : ∀ j, v j ∈ X := by
          rw [MetricProg.sampleIID_eval, Cslib.Probability.PMF.mem_support_iid_iff] at hv
          exact fun j ↦ mem_of_mem_support_dzSamplePMFOfTable (hv j)
        obtain ⟨M, hMeval, hMne, hMcover⟩ := hpost_spec v hvX
        rw [hMeval]
        have hsat : SatisfiesCenterApprox inst z α ε σ M := by
          have hex_c : ∀ i : Fin k, ∃ y ∈ M,
              ∑ x ∈ X, (σ x i : ℝ) * dist x y ^ z ≤
                ((1 + c_fac) ^ z + ε / 2) * (∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z) +
                  (ε / (2 * (k : ℝ))) * OPT := by
            intro i
            by_cases hWi : 0 < ∑ x ∈ X, (σ x i : ℝ)
            · let supp_i : Finset 𝒳 := X.filter fun x ↦ 0 < σ x i
              have hsupp_ne : supp_i.Nonempty := by
                by_contra hemp
                rw [Finset.not_nonempty_iff_eq_empty] at hemp
                have hsum0 : ∑ x ∈ X, (σ x i : ℝ) = 0 := by
                  refine Finset.sum_eq_zero fun x hx ↦ ?_
                  have hnot : x ∉ supp_i := by simp [hemp]
                  simp only [supp_i, Finset.mem_filter, hx, true_and, not_lt,
                    nonpos_iff_eq_zero] at hnot
                  simp [hnot]
                linarith
              obtain ⟨x₀, hx₀s, hx₀min⟩ := Finset.exists_min_image supp_i
                (fun x ↦ dist x (cstar i) ^ z) hsupp_ne
              have hx₀X : x₀ ∈ X := (Finset.mem_filter.mp hx₀s).1
              have hx₀pos : 0 < σ x₀ i := (Finset.mem_filter.mp hx₀s).2
              have hwx₀_pos : (0 : ℝ) < (w x₀ : ℝ) := by
                have h1 : σ x₀ i ≤ w x₀ := by
                  rw [← isAssignment_iff.mp hσ x₀ hx₀X]
                  exact Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ i)
                exact NNReal.coe_pos.mpr (lt_of_lt_of_le hx₀pos h1)
              have hx₀B : x₀ ∈ p.1 := by
                have hterm0 : (w x₀ : ℝ) * pointDistPow z x₀ p.1 = 0 := by
                  rw [unconstrainedCostSet_eq_sum] at hΦ0
                  exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
                    mul_nonneg (NNReal.coe_nonneg _) (pointDistPow_nonneg ..)).mp hΦ0 x₀ hx₀X
                have hdp0 : pointDistPow z x₀ p.1 = 0 :=
                  (mul_eq_zero.mp hterm0).resolve_left hwx₀_pos.ne'
                obtain ⟨b, hbB, hbeq⟩ := exists_mem_pointDistPow_eq z x₀ hp_inv.2.1
                rw [hdp0] at hbeq
                have hd0 : dist x₀ b = 0 := by
                  rcases hz with rfl | rfl
                  · simpa using hbeq
                  · exact sq_eq_zero_iff.mp hbeq
                exact (dist_eq_zero.mp hd0) ▸ hbB
              obtain ⟨y, hyM, hydist⟩ := hMcover x₀ (Finset.mem_union_left _ hx₀B)
                (cstar i) (hcstarF i)
              have hx₀_avg : dist x₀ (cstar i) ^ z ≤
                  (∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z) / ∑ x ∈ X, (σ x i : ℝ) := by
                rw [le_div_iff₀ hWi, Finset.mul_sum]
                refine Finset.sum_le_sum fun x hx ↦ ?_
                by_cases hσ0 : σ x i = 0
                · simp [hσ0]
                · have hxs : x ∈ supp_i := Finset.mem_filter.mpr ⟨hx, pos_iff_ne_zero.mpr hσ0⟩
                  have hle := hx₀min x hxs
                  have hmul := mul_le_mul_of_nonneg_left hle (NNReal.coe_nonneg (σ x i))
                  linarith
              refine ⟨y, hyM, single_cluster_approx_bound hz hk hε0 hε1 hcfac X (fun x ↦ σ x i)
                (cstar i) y hOPT_nn hWi ?_⟩
              dsimp only
              refine hydist.trans (mul_le_mul_of_nonneg_left ?_ hcfac_nn)
              have hle_ri : dist x₀ (cstar i) ≤
                  if z = 1 then (∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z) / ∑ x ∈ X, (σ x i : ℝ)
                  else Real.sqrt ((∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z) /
                    ∑ x ∈ X, (σ x i : ℝ)) := by
                rcases hz with rfl | rfl
                · simpa using hx₀_avg
                · simp only [OfNat.ofNat_ne_one, ↓reduceIte]
                  exact Real.le_sqrt_of_sq_le hx₀_avg
              have hnn1 : 0 ≤ (ε / 64) * (if z = 1 then
                  (∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z) / ∑ x ∈ X, (σ x i : ℝ)
                  else Real.sqrt ((∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z) /
                    ∑ x ∈ X, (σ x i : ℝ))) := by
                apply mul_nonneg (by positivity)
                split_ifs
                · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) hWi.le
                · exact Real.sqrt_nonneg _
              have hnn2 : 0 ≤ if z = 1 then
                  (ε / 64) ^ 2 / 64 / (k : ℝ) * (OPT / ∑ x ∈ X, (σ x i : ℝ))
                  else Real.sqrt ((ε / 64) ^ 2 / 64 / (k : ℝ) * (OPT / ∑ x ∈ X, (σ x i : ℝ))) := by
                split_ifs <;> positivity
              linarith
            · push Not at hWi
              have hW0 : ∑ x ∈ X, (σ x i : ℝ) = 0 :=
                le_antisymm hWi (Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _)
              have hσ0 : ∀ x ∈ X, (σ x i : ℝ) = 0 :=
                (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ NNReal.coe_nonneg _).mp hW0
              obtain ⟨y₀, hy₀M⟩ := hMne
              refine ⟨y₀, hy₀M, ?_⟩
              have hlhs0 : ∑ x ∈ X, (σ x i : ℝ) * dist x y₀ ^ z = 0 :=
                Finset.sum_eq_zero fun x hx ↦ by simp [hσ0 x hx]
              rw [hlhs0]
              have h1 : 0 ≤ ((1 + c_fac) ^ z + ε / 2) *
                  ∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z :=
                mul_nonneg (by positivity)
                  (Finset.sum_nonneg fun _ _ ↦ by positivity)
              have h2 : 0 ≤ ε / (2 * (k : ℝ)) * OPT := by positivity
              linarith
          choose C hCM hCcost using hex_c
          rw [satisfiesCenterApprox_iff]
          refine ⟨C, hCM, fun S hSF ↦ ?_⟩
          have hS_le : OPT ≤ assignCost X z S σ := hcstar_min S fun i ↦ hSF i
          have hsum_cost : assignCost X z C σ ≤ ((1 + c_fac) ^ z + ε) * OPT := by
            rw [assignCost_eq_sum]
            calc
              ∑ i : Fin k, ∑ x ∈ X, (σ x i : ℝ) * dist x (C i) ^ z
                  ≤ ∑ i : Fin k, (((1 + c_fac) ^ z + ε / 2) *
                      (∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z) +
                      (ε / (2 * (k : ℝ))) * OPT) := Finset.sum_le_sum fun i _ ↦ hCcost i
              _ = ((1 + c_fac) ^ z + ε / 2) * OPT +
                    (k : ℝ) * ((ε / (2 * (k : ℝ))) * OPT) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, ← assignCost_eq_sum]
              _ = ((1 + c_fac) ^ z + ε) * OPT := by
                have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
                field_simp [hk_ne]
                ring
          rw [hα_eq]
          exact hsum_cost.trans (mul_le_mul_of_nonneg_left hS_le (by positivity))
        have hnotmem : M ∉ { M' | SatisfiesCenterApprox inst z α ε σ M' }ᶜ := by
          simpa using hsat
        simp [PMF.toOuterMeasure_pure_apply, hnotmem]
      have hfail0 : (((MetricProg.sampleIID X (dzSamplePMFOfTable X w hw fun x ↦ p.2 x ^ z)
          (fun _ hx ↦ mem_of_mem_support_dzSamplePMFOfTable hx) m).eval.bind fun v ↦
            (let raw : Finset 𝒳 := p.1 ∪ Finset.univ.image v
             if useClientsDirectly then MetricProg.ret raw
             else snapListProg F hF (raw.toList.take (k + m))).eval).toOuterMeasure
            { M | SatisfiesCenterApprox inst z α ε σ M }ᶜ).toReal ≤ 0 := by
        have hle := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
          (MetricProg.sampleIID X (dzSamplePMFOfTable X w hw fun x ↦ p.2 x ^ z)
            (fun _ hx ↦ mem_of_mem_support_dzSamplePMFOfTable hx) m).eval
          _ Set.univ _ (error := 0) le_rfl (fun v hv _ ↦ (hzero_fail v hv).le)
        simpa using hle
      linarith
    -- Subcase 2: `0 < unconstrainedCostSet X w z p.1`
    have hΦ_pos : 0 < unconstrainedCostSet X w z p.1 :=
      lt_of_le_of_ne (unconstrainedCostSet_nonneg ..) (Ne.symm hΦ0)
    set δ' : ℝ := ε / 64
    set γ : ℝ := δ' / 2
    set η : ℝ := δ' ^ 2 / 64
    -- Classify each cluster `i : Fin k` as hard (Case B) vs easy (Case A or `W_i = 0`)
    let IsHard : Fin k → Prop := fun i ↦
      let W := ∑ x ∈ X, (σ x i : ℝ)
      let OPTi := ∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z
      let r_i := if z = 1 then OPTi / W else Real.sqrt (OPTi / W)
      let r_add := if z = 1 then (η / (k : ℝ)) * (OPT / W)
        else Real.sqrt ((η / (k : ℝ)) * (OPT / W))
      0 < W ∧ ∀ b ∈ p.1, (1 + δ') * r_i + r_add < dist (cstar i) b
    let Gi : Fin k → Set 𝒳 := fun i ↦
      let W := ∑ x ∈ X, (σ x i : ℝ)
      let OPTi := ∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z
      { x | x ∈ X ∧ dist x (cstar i) ^ z ≤ (1 + γ) * (OPTi / W) }
    let BadSample : Set (Fin m → 𝒳) :=
      ⋃ i : Fin k, { v : Fin m → 𝒳 | IsHard i ∧ ∀ j : Fin m, v j ∉ Gi i }
    -- Bound probability of `BadSample` under `iid (dzSamplePMF X w hw z p.1) m` by `δ / 2`
    have hBadSample_prob :
        ((Cslib.Probability.PMF.iid (dzSamplePMF X w hw z p.1) m).toOuterMeasure
          BadSample).toReal ≤ δ / 2 := by
      have hunion_le : (Cslib.Probability.PMF.iid (dzSamplePMF X w hw z p.1) m).toOuterMeasure
          BadSample ≤
          ∑ i : Fin k, (Cslib.Probability.PMF.iid (dzSamplePMF X w hw z p.1) m).toOuterMeasure
            { v : Fin m → 𝒳 | IsHard i ∧ ∀ j : Fin m, v j ∉ Gi i } := by
        calc
          _ ≤ ∑' i : Fin k,
                (Cslib.Probability.PMF.iid (dzSamplePMF X w hw z p.1) m).toOuterMeasure
                  { v : Fin m → 𝒳 | IsHard i ∧ ∀ j : Fin m, v j ∉ Gi i } :=
            MeasureTheory.measure_iUnion_le _
          _ = _ := tsum_fintype _
      have hterm_le : ∀ i : Fin k,
          ((Cslib.Probability.PMF.iid (dzSamplePMF X w hw z p.1) m).toOuterMeasure
            { v : Fin m → 𝒳 | IsHard i ∧ ∀ j : Fin m, v j ∉ Gi i }).toReal ≤
          δ / (2 * (k : ℝ)) := by
        intro i
        by_cases hhi : IsHard i
        · have hσw : ∀ x ∈ X, σ x i ≤ w x := fun x hx ↦ by
            rw [← isAssignment_iff.mp hσ x hx]
            exact Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ i)
          have hhit := hard_cluster_hit_prob_ge hz hk hε0 hε1 hp_inv.2.1 hw hσw (cstar i)
            hOPT_nn hΦ_pos hΦ_le_OPT hhi.1 hhi.2
          have hsub : { v : Fin m → 𝒳 | IsHard i ∧ ∀ j : Fin m, v j ∉ Gi i } ⊆
              { v : Fin m → 𝒳 | ∀ j : Fin m, v j ∉ Gi i } := fun _ h ↦ h.2
          have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            ((Cslib.Probability.PMF.iid (dzSamplePMF X w hw z p.1) m).toOuterMeasure.mono hsub)
          exact hmono.trans ((iid_miss_prob_le (dzSamplePMF X w hw z p.1) (Gi i)
            hhit m).trans (exp_neg_gjkHitProbMin_mul_le hk hε0 hδ0))
        · have hemp : { v : Fin m → 𝒳 | IsHard i ∧ ∀ j : Fin m, v j ∉ Gi i } = ∅ := by
            ext v; simp [hhi]
          rw [hemp, PMF.toOuterMeasure_apply]
          simp only [Set.indicator_empty, tsum_zero, ENNReal.toReal_zero]
          positivity
      have htoReal : ((Cslib.Probability.PMF.iid (dzSamplePMF X w hw z p.1) m).toOuterMeasure
          BadSample).toReal ≤
          ∑ i : Fin k, ((Cslib.Probability.PMF.iid (dzSamplePMF X w hw z p.1) m).toOuterMeasure
            { v : Fin m → 𝒳 | IsHard i ∧ ∀ j : Fin m, v j ∉ Gi i }).toReal := by
        calc
          _ ≤ (∑ i : Fin k, (Cslib.Probability.PMF.iid (dzSamplePMF X w hw z p.1) m).toOuterMeasure
                { v : Fin m → 𝒳 | IsHard i ∧ ∀ j : Fin m, v j ∉ Gi i }).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦
              Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hunion_le
          _ = _ := ENNReal.toReal_sum fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
      calc
        _ ≤ ∑ _i : Fin k, δ / (2 * (k : ℝ)) :=
          htoReal.trans (Finset.sum_le_sum fun i _ ↦ hterm_le i)
        _ = (k : ℝ) * (δ / (2 * (k : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = δ / 2 := by
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
          field_simp [hk_ne]
    -- Show that whenever `v ∉ BadSample` (and `v ∈ support`), the output `M` succeeds with prob 1
    have hgood_v : ∀ v ∈ (MetricProg.sampleIID X (dzSamplePMFOfTable X w hw fun x ↦ p.2 x ^ z)
        (fun _ hx ↦ mem_of_mem_support_dzSamplePMFOfTable hx) m).eval.support,
        v ∈ BadSampleᶜ →
        ((let raw : Finset 𝒳 := p.1 ∪ Finset.univ.image v
          if useClientsDirectly then MetricProg.ret raw
          else snapListProg F hF (raw.toList.take (k + m))).eval.toOuterMeasure
            { M | SatisfiesCenterApprox inst z α ε σ M }ᶜ).toReal ≤ 0 := by
      intro v hv hvgood
      have hvX : ∀ j, v j ∈ X := by
        rw [MetricProg.sampleIID_eval, Cslib.Probability.PMF.mem_support_iid_iff] at hv
        exact fun j ↦ mem_of_mem_support_dzSamplePMFOfTable (hv j)
      obtain ⟨M, hMeval, hMne, hMcover⟩ := hpost_spec v hvX
      rw [hMeval]
      have hsat : SatisfiesCenterApprox inst z α ε σ M := by
        have hex_c : ∀ i : Fin k, ∃ y ∈ M,
            ∑ x ∈ X, (σ x i : ℝ) * dist x y ^ z ≤
              ((1 + c_fac) ^ z + ε / 2) * (∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z) +
                (ε / (2 * (k : ℝ))) * OPT := by
          intro i
          by_cases hWi : 0 < ∑ x ∈ X, (σ x i : ℝ)
          · by_cases hhi : IsHard i
            · -- Case B: since `v ∉ BadSample`, some sample `v j` lies in `Gi i`!
              have hex_j : ∃ j : Fin m, v j ∈ Gi i := by
                by_contra hnone
                push Not at hnone
                exact hvgood (Set.mem_iUnion.mpr ⟨i, ⟨hhi, hnone⟩⟩)
              obtain ⟨j, hjG⟩ := hex_j
              obtain ⟨y, hyM, hydist⟩ := hMcover (v j)
                (Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ j)))
                (cstar i) (hcstarF i)
              refine ⟨y, hyM, single_cluster_approx_bound hz hk hε0 hε1 hcfac X (fun x ↦ σ x i)
                (cstar i) y hOPT_nn hWi ?_⟩
              dsimp only
              refine hydist.trans (mul_le_mul_of_nonneg_left ?_ hcfac_nn)
              have hle_ri : dist (v j) (cstar i) ≤ (1 + δ') *
                  (if z = 1 then
                      (∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z) / ∑ x ∈ X, (σ x i : ℝ)
                   else Real.sqrt ((∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z) /
                     ∑ x ∈ X, (σ x i : ℝ))) := by
                have hjG' : dist (v j) (cstar i) ^ z ≤
                    (1 + γ) * ((∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z) /
                      ∑ x ∈ X, (σ x i : ℝ)) := hjG.2
                rcases hz with rfl | rfl
                · simp only [pow_one, ↓reduceIte] at hjG' ⊢
                  have hγle : 1 + γ ≤ 1 + δ' := by dsimp only [γ, δ']; linarith
                  have hnn : 0 ≤ (∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i)) /
                      ∑ x ∈ X, (σ x i : ℝ) :=
                    div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) hWi.le
                  exact hjG'.trans (mul_le_mul_of_nonneg_right hγle hnn)
                · simp only [OfNat.ofNat_ne_one, ↓reduceIte] at hjG' ⊢
                  have hnn : 0 ≤ (∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ 2) /
                      ∑ x ∈ X, (σ x i : ℝ) :=
                    div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) hWi.le
                  have hsq : dist (v j) (cstar i) ^ 2 ≤ ((1 + δ') *
                      Real.sqrt ((∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ 2) /
                        ∑ x ∈ X, (σ x i : ℝ))) ^ 2 := by
                    rw [mul_pow, Real.sq_sqrt hnn]
                    have hc : 1 + γ ≤ (1 + δ') ^ 2 := by dsimp only [γ, δ']; nlinarith
                    exact hjG'.trans (mul_le_mul_of_nonneg_right hc hnn)
                  have hrt_nn : 0 ≤ (1 + δ') *
                      Real.sqrt ((∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ 2) /
                        ∑ x ∈ X, (σ x i : ℝ)) := by positivity
                  nlinarith [dist_nonneg (x := v j) (y := cstar i)]
              have hradd_nn : 0 ≤ if z = 1 then
                  (ε / 64) ^ 2 / 64 / (k : ℝ) * (OPT / ∑ x ∈ X, (σ x i : ℝ))
                  else Real.sqrt ((ε / 64) ^ 2 / 64 / (k : ℝ) * (OPT / ∑ x ∈ X, (σ x i : ℝ))) := by
                split_ifs <;> positivity
              dsimp only [δ'] at hle_ri
              linarith
            · -- Case A: some `b ∈ p.1` is already within `(1 + δ') * r_i + r_add` of `cstar i`!
              have hex_b : ∃ b ∈ p.1,
                  dist (cstar i) b ≤ (1 + δ') *
                    (if z = 1 then (∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z) /
                        ∑ x ∈ X, (σ x i : ℝ)
                     else Real.sqrt ((∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z) /
                        ∑ x ∈ X, (σ x i : ℝ))) +
                    (if z = 1 then (η / (k : ℝ)) * (OPT / ∑ x ∈ X, (σ x i : ℝ))
                     else Real.sqrt ((η / (k : ℝ)) * (OPT / ∑ x ∈ X, (σ x i : ℝ)))) := by
                by_contra hnone
                push Not at hnone
                exact hhi ⟨hWi, hnone⟩
              obtain ⟨b, hbB, hdb⟩ := hex_b
              obtain ⟨y, hyM, hydist⟩ := hMcover b (Finset.mem_union_left _ hbB)
                (cstar i) (hcstarF i)
              rw [dist_comm b (cstar i)] at hydist
              refine ⟨y, hyM, single_cluster_approx_bound hz hk hε0 hε1 hcfac X (fun x ↦ σ x i)
                (cstar i) y hOPT_nn hWi ?_⟩
              exact hydist.trans (mul_le_mul_of_nonneg_left hdb hcfac_nn)
          · push Not at hWi
            have hW0 : ∑ x ∈ X, (σ x i : ℝ) = 0 :=
              le_antisymm hWi (Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _)
            have hσ0 : ∀ x ∈ X, (σ x i : ℝ) = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ NNReal.coe_nonneg _).mp hW0
            obtain ⟨y₀, hy₀M⟩ := hMne
            refine ⟨y₀, hy₀M, ?_⟩
            have hlhs0 : ∑ x ∈ X, (σ x i : ℝ) * dist x y₀ ^ z = 0 :=
              Finset.sum_eq_zero fun x hx ↦ by simp [hσ0 x hx]
            rw [hlhs0]
            have h1 : 0 ≤ ((1 + c_fac) ^ z + ε / 2) *
                ∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z :=
              mul_nonneg (by positivity)
                (Finset.sum_nonneg fun _ _ ↦ by positivity)
            have h2 : 0 ≤ ε / (2 * (k : ℝ)) * OPT := by positivity
            linarith
        choose C hCM hCcost using hex_c
        rw [satisfiesCenterApprox_iff]
        refine ⟨C, hCM, fun S hSF ↦ ?_⟩
        have hS_le : OPT ≤ assignCost X z S σ := hcstar_min S fun i ↦ hSF i
        have hsum_cost : assignCost X z C σ ≤ ((1 + c_fac) ^ z + ε) * OPT := by
          rw [assignCost_eq_sum]
          calc
            ∑ i : Fin k, ∑ x ∈ X, (σ x i : ℝ) * dist x (C i) ^ z
                ≤ ∑ i : Fin k, (((1 + c_fac) ^ z + ε / 2) *
                    (∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z) +
                    (ε / (2 * (k : ℝ))) * OPT) := Finset.sum_le_sum fun i _ ↦ hCcost i
            _ = ((1 + c_fac) ^ z + ε / 2) * OPT +
                  (k : ℝ) * ((ε / (2 * (k : ℝ))) * OPT) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, ← assignCost_eq_sum]
            _ = ((1 + c_fac) ^ z + ε) * OPT := by
              have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
              field_simp [hk_ne]
              ring
        rw [hα_eq]
        exact hsum_cost.trans (mul_le_mul_of_nonneg_left hS_le (by positivity))
      have hnotmem : M ∉ { M' | SatisfiesCenterApprox inst z α ε σ M' }ᶜ := by
        simpa using hsat
      simp [PMF.toOuterMeasure_pure_apply, hnotmem]
    have hbind2 := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (MetricProg.sampleIID X (dzSamplePMFOfTable X w hw fun x ↦ p.2 x ^ z)
        (fun _ hx ↦ mem_of_mem_support_dzSamplePMFOfTable hx) m).eval
      _ BadSampleᶜ _ (error := 0) le_rfl hgood_v
    rw [compl_compl, add_zero] at hbind2
    have hbad_eq : ((MetricProg.sampleIID X (dzSamplePMFOfTable X w hw fun x ↦ p.2 x ^ z)
        (fun _ hx ↦ mem_of_mem_support_dzSamplePMFOfTable hx) m).eval.toOuterMeasure
        BadSample).toReal =
        ((Cslib.Probability.PMF.iid (dzSamplePMF X w hw z p.1) m).toOuterMeasure
          BadSample).toReal := by
      rw [MetricProg.sampleIID_eval, hdz_eq]
    rw [hbad_eq] at hbind2
    exact hbind2.trans hBadSample_prob
  · -- Zero-weight case: every assignment has zero cost, `{hF.choose}` succeeds with prob 1
    push Not at hw
    have hw0 : ∑ x ∈ X, w x = 0 := le_antisymm hw bot_le
    have hall : ∀ x ∈ X, w x = 0 := Finset.sum_eq_zero_iff.mp hw0
    have hsat : SatisfiesCenterApprox inst z α ε σ {hF.choose} := by
      rw [satisfiesCenterApprox_iff]
      refine ⟨fun _ ↦ hF.choose, fun _ ↦ Finset.mem_singleton_self _, fun S _ ↦ ?_⟩
      have hσ0 : ∀ x ∈ X, ∀ i : Fin k, σ x i = 0 := by
        intro x hx i
        have hsum := isAssignment_iff.mp hσ x hx
        rw [hall x hx] at hsum
        exact Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
      have hcost0 : assignCost X z (fun _ ↦ hF.choose) σ = 0 := by
        rw [assignCost_eq_sum]
        exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun x hx ↦ by simp [hσ0 x hx i]
      rw [hcost0]
      exact mul_nonneg (by dsimp only [α]; split_ifs <;> positivity) (assignCost_nonneg ..)
    unfold gjkCenterListProg
    have hnot : ¬ 0 < ∑ x ∈ X, w x := by rw [hw0]; exact lt_irrefl 0
    have hmem : {hF.choose} ∈ { M | SatisfiesCenterApprox inst z α ε σ M } := hsat
    simp only [hnot, ↓reduceDIte, MetricProg.eval_ret, PMF.toOuterMeasure_pure_apply, hmem,
      ↓reduceIte, ENNReal.toReal_one]
    linarith

/-- **Theorem 2 (`thm:gjk`, `main.tex:378-385`, citing `[gjk20]`)**: For any clustering instance
`(X, F, w, k)` in a general metric space, `z ∈ {1, 2}`, and `0 < ε ≤ 1`, there is a randomized
metric-oracle algorithm `prog` outputting `M ⊆ F` of size `|M| ≤ gjkSizeBound z k ε (1/100)`
(`poly(k / ε)`) in time `O((|X| + |F|) * |M|)` such that for every valid fractional assignment `σ`,
with high probability (`≥ 99/100`), `M` contains a `(3^z + ε)`-approximate center `k`-tuple. -/
theorem gjk_center_list_general {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X F : Finset 𝒳) (hF : F.Nonempty) (w : 𝒳 → ℝ≥0) {z k : ℕ}
    (hz : z = 1 ∨ z = 2) (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let inst : ClusteringInstance 𝒳 := ⟨X, ↑F, w, k⟩
    let prog := gjkCenterListProg X F hF w z k ε (1 / 100) false
    (∀ M ∈ prog.eval.support, M ⊆ F ∧ M.Nonempty ∧ M.card ≤ gjkSizeBound z k ε (1 / 100)) ∧
    prog.cost ≤ (2 * (gjkKMeansReps (1 / 100) + 1) + 1) * (X.card + F.card) *
      gjkSizeBound z k ε (1 / 100) ∧
    ∀ σ : 𝒳 → Fin k → ℝ≥0, IsAssignment X w σ →
      (99 / 100 : ℝ) ≤ (prog.eval.toOuterMeasure
        { M | SatisfiesCenterApprox inst z ((3 : ℝ) ^ z) ε σ M }).toReal := by
  refine ⟨fun M hM ↦ gjkCenterListProg_support X F hF w z k hk ε (1 / 100) false
      (fun h ↦ Bool.noConfusion h) hM,
    gjkCenterListProg_cost_le X F hF w z k hk ε (1 / 100) false, ?_⟩
  intro σ hσ
  have h := gjkCenterListProg_prob_success X F hF w hz hk hε0 hε1 (by norm_num : (0 : ℝ) < 1 / 100)
    false (fun h ↦ Bool.noConfusion h) hσ
  dsimp only at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  linarith

/-- **Improved `X ⊆ F` center-list theorem (`main.tex:397, 453, 459`)**: When every client is a
valid facility location (`X ⊆ F`), the approximation guarantee of Theorem 2 improves from
`3^z + ε` to `2^z + ε` (`2 + ε` for `k`-median and `4 + ε` for `k`-means). -/
theorem gjk_center_list_subset {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X F : Finset 𝒳) (hF : F.Nonempty) (hXF : X ⊆ F) (w : 𝒳 → ℝ≥0) {z k : ℕ}
    (hz : z = 1 ∨ z = 2) (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let inst : ClusteringInstance 𝒳 := ⟨X, ↑F, w, k⟩
    let prog := gjkCenterListProg X F hF w z k ε (1 / 100) true
    (∀ M ∈ prog.eval.support, M ⊆ F ∧ M.Nonempty ∧ M.card ≤ gjkSizeBound z k ε (1 / 100)) ∧
    prog.cost ≤ (2 * (gjkKMeansReps (1 / 100) + 1) + 1) * (X.card + F.card) *
      gjkSizeBound z k ε (1 / 100) ∧
    ∀ σ : 𝒳 → Fin k → ℝ≥0, IsAssignment X w σ →
      (99 / 100 : ℝ) ≤ (prog.eval.toOuterMeasure
        { M | SatisfiesCenterApprox inst z ((2 : ℝ) ^ z) ε σ M }).toReal := by
  refine ⟨fun M hM ↦ gjkCenterListProg_support X F hF w z k hk ε (1 / 100) true
      (fun _ ↦ hXF) hM,
    gjkCenterListProg_cost_le X F hF w z k hk ε (1 / 100) true, ?_⟩
  intro σ hσ
  have h := gjkCenterListProg_prob_success X F hF w hz hk hε0 hε1 (by norm_num : (0 : ℝ) < 1 / 100)
    true (fun _ ↦ hXF) hσ
  dsimp only at h
  simp only [↓reduceIte] at h
  linarith

end Papers.arxiv_2305_16890
