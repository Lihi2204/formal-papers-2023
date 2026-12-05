module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gecia Bravo-Hermsdorff, Róbert Busa-Fekete,
   Mohammad Ghavamzadeh, Andres Muñoz Medina, Umar Syed, "Private and Communication-Efficient
   Algorithms for Entropy Estimation", arXiv:2305.07751 (v1), https://arxiv.org/abs/2305.07751.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07751.EntropyAndPrivacy

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Two-Point Bernoulli Separation and Planted Bipartite-Matching Trees

Foundational distribution families, Kullback–Leibler and Shannon entropy computations, marginal
formulas, and rooted tree decompositions supporting the pair-observation sample complexity lower
bounds in Section 5.4 and Appendices E and F of Bravo-Hermsdorff, Busa-Fekete, Ghavamzadeh,
Muñoz Medina, and Syed (*Private and Communication-Efficient Algorithms for Entropy Estimation*,
`arXiv:2305.07751v1`).

## Main declarations

- **Two-point Bernoulli entropy & KL separation**: `biasedBernoulli`, `biasedBernoulli_def`,
  `biasedBernoulli_apply`, `isProbDist_biasedBernoulli_Icc`, `isProbDist_biasedBernoulli`,
  `finiteShannonEntropy_biasedBernoulli_zero`, `finiteShannonEntropy_biasedBernoulli_half`,
  `entropy_half_sub_biasedBernoulli_ge`, `klDiv_biasedBernoulli_le`,
  `toReal_klDiv_biasedBernoulli_le`.
- **Rooted parent-tree infrastructure**: `parentTree`, `isTree_parentTree`,
  `treeParent_parentTree`, `combParent`, `combDepth`, `combTree`, `isTree_combTree`.
- **Planted bipartite-matching tree distributions**: `toothWeight`, `bipartiteMatchDist`,
  `isProbDist_bipartiteMatchDist`, `bipartiteMatchDist_pos`, `bipartiteMatchDist_zero`,
  `finiteShannonEntropy_bipartiteMatchDist`, `nodeMarginal_bipartiteMatchDist`,
  `pairMarginal_bipartiteMatchDist_edge`, `pairMarginal_bipartiteMatchDist_of_unobserved`,
  `pairMarginalPMF`, `pairMarginalPMF_apply`, `matchingRoot`, `matchingTree`,
  `isTree_matchingTree`, `isTreeStructured_bipartiteMatchDist`.

## Source correspondence

- Appendix F: `biasedBernoulli`, `entropy_half_sub_biasedBernoulli_ge`,
  `klDiv_biasedBernoulli_le`, `toReal_klDiv_biasedBernoulli_le`.
- Section 5.4: `toothWeight`,
  `bipartiteMatchDist`, `finiteShannonEntropy_bipartiteMatchDist`, `matchingTree`,
  `isTreeStructured_bipartiteMatchDist`, `combTree`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory Real SimpleGraph

namespace Papers.arxiv_2305_07751

/-! ### 1. Two-Point Bernoulli Entropy Separation and KL Upper Bound -/

section TwoPointBernoulli

/-- Biased Bernoulli distribution on `Bool` with parameter $1 / 2 - \eta$, assigning probability
$1 / 2 - \eta$ to `true` and $1 / 2 + \eta$ to `false`. -/
def biasedBernoulli (η : ℝ) (b : Bool) : ℝ := if b then 1 / 2 - η else 1 / 2 + η

/-- Definitional unfolding of `biasedBernoulli`. -/
lemma biasedBernoulli_def (η : ℝ) (b : Bool) :
    biasedBernoulli η b = if b then 1 / 2 - η else 1 / 2 + η := rfl

/-- Pointwise evaluation of `biasedBernoulli`. -/
@[simp, grind =]
lemma biasedBernoulli_apply (η : ℝ) (b : Bool) :
    biasedBernoulli η b = if b then 1 / 2 - η else 1 / 2 + η := rfl

/-- For $\eta \in [-1/2, 1/2]$, `biasedBernoulli η` is a valid probability distribution on `Bool`.
-/
theorem isProbDist_biasedBernoulli_Icc {η : ℝ} (hη : η ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    IsProbDist (biasedBernoulli η) := by
  rw [isProbDist_iff, Fintype.sum_bool]
  refine ⟨fun b ↦ ?_, ?_⟩
  · cases b <;> simp only [biasedBernoulli_apply, ↓reduceIte, Bool.false_eq_true] <;>
      linarith [hη.1, hη.2]
  · simp only [biasedBernoulli_apply, ↓reduceIte, Bool.false_eq_true]; ring

/-- For $\eta \in [0, 1/2)$, `biasedBernoulli η` is a valid probability distribution on `Bool`. -/
theorem isProbDist_biasedBernoulli {η : ℝ} (hη : η ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    IsProbDist (biasedBernoulli η) :=
  isProbDist_biasedBernoulli_Icc ⟨by linarith [hη.1], hη.2.le⟩

/-- Shannon entropy of the uniform Bernoulli distribution `biasedBernoulli 0`. -/
lemma finiteShannonEntropy_biasedBernoulli_zero :
    finiteShannonEntropy (biasedBernoulli 0) = Real.log 2 := by
  rw [finiteShannonEntropy_eq_sum_negMulLog, Fintype.sum_bool]
  simp [biasedBernoulli_apply, Real.negMulLog, one_div, Real.log_inv]
  ring

/-- Shannon entropy of the degenerate Bernoulli distribution `biasedBernoulli (1 / 2)`. -/
lemma finiteShannonEntropy_biasedBernoulli_half :
    finiteShannonEntropy (biasedBernoulli (1 / 2)) = 0 := by
  rw [finiteShannonEntropy_eq_sum_negMulLog, Fintype.sum_bool]
  simp only [biasedBernoulli_apply, ↓reduceIte, Bool.false_eq_true]
  norm_num

private lemma entropy_half_sub_biasedBernoulli_eq {η : ℝ} (hη : η ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    finiteShannonEntropy (biasedBernoulli 0) - finiteShannonEntropy (biasedBernoulli η) =
      (1 / 2 + η) * Real.log (1 + 2 * η) + (1 / 2 - η) * Real.log (1 - 2 * η) := by
  have hm_pos : 0 < 1 - 2 * η := by linarith [hη.2]
  have hp_pos : 0 < 1 + 2 * η := by linarith [hη.1]
  rw [finiteShannonEntropy_biasedBernoulli_zero, finiteShannonEntropy_eq_sum_negMulLog,
    Fintype.sum_bool]
  simp only [biasedBernoulli_apply, ↓reduceIte, Bool.false_eq_true, Real.negMulLog]
  have hlog_m : Real.log (1 / 2 - η) = Real.log (1 - 2 * η) - Real.log 2 := by
    rw [show (1 / 2 : ℝ) - η = (1 - 2 * η) / 2 by ring, Real.log_div hm_pos.ne' two_ne_zero]
  have hlog_p : Real.log (1 / 2 + η) = Real.log (1 + 2 * η) - Real.log 2 := by
    rw [show (1 / 2 : ℝ) + η = (1 + 2 * η) / 2 by ring, Real.log_div hp_pos.ne' two_ne_zero]
  rw [hlog_m, hlog_p]
  ring

/-- **Two-point Bernoulli entropy separation**: for all $\eta \in [0, 1/2)$,
$2 \eta^2 \le H(\mathrm{biasedBernoulli}\, 0) - H(\mathrm{biasedBernoulli}\, \eta)$. -/
theorem entropy_half_sub_biasedBernoulli_ge {η : ℝ} (hη : η ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    2 * η ^ 2 ≤
      finiteShannonEntropy (biasedBernoulli 0) - finiteShannonEntropy (biasedBernoulli η) := by
  rw [entropy_half_sub_biasedBernoulli_eq hη]
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + 2 * t) - Real.log (1 - 2 * t) - 4 * t
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt g (16 * t ^ 2 / (1 - 4 * t ^ 2)) t := fun t ht ↦ by
    have hp_pos : 0 < 1 + 2 * t := by linarith [ht.1]
    have hm_pos : 0 < 1 - 2 * t := by linarith [ht.2]
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2 |>.const_add 1
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2) t := by
      simpa [Pi.sub_def] using (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)
    have h3 : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 t := by
      simpa using (hasDerivAt_id t).const_mul 4
    have hraw := ((h1.log hp_pos.ne').sub (h2.log hm_pos.ne')).sub h3
    have hval : 16 * t ^ 2 / (1 - 4 * t ^ 2) = 2 / (1 + 2 * t) - -2 / (1 - 2 * t) - 4 := by
      have h1' : (1 + 2 * t) * (2 / (1 + 2 * t)) = 2 := mul_div_cancel₀ 2 hp_pos.ne'
      have h2' : (1 - 2 * t) * (-2 / (1 - 2 * t)) = -2 := mul_div_cancel₀ (-2) hm_pos.ne'
      have hden : (1 : ℝ) - 4 * t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      rw [div_eq_iff hden, show (1 : ℝ) - 4 * t ^ 2 = (1 + 2 * t) * (1 - 2 * t) by ring]
      linear_combination -(1 - 2 * t) * h1' + (1 + 2 * t) * h2'
    exact hval ▸ hraw
  have hg_cont : ContinuousOn g (Set.Ico 0 (1 / 2)) := by
    refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_)
      (continuous_const.mul continuous_id).continuousOn
    · exact ContinuousOn.log (by fun_prop) fun t ht ↦ by linarith [ht.1]
    · exact ContinuousOn.log (by fun_prop) fun t ht ↦ by linarith [ht.2]
  have hg_mono : MonotoneOn g (Set.Ico 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 (1 / 2)) hg_cont
    · rw [interior_Ico]
      exact fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro t ht
      rw [(hg_deriv t ht).deriv]
      have hden : 0 < 1 - 4 * t ^ 2 := by nlinarith [ht.1, ht.2]
      positivity
  have hg_nonneg : ∀ t ∈ Set.Ico (0 : ℝ) (1 / 2), 0 ≤ g t := fun t ht ↦ by
    have hg0 : g 0 = 0 := by simp [g]
    exact hg0 ▸ hg_mono (by norm_num) ht ht.1
  let f : ℝ → ℝ := fun t ↦ (1 / 2 + t) * Real.log (1 + 2 * t) +
    (1 / 2 - t) * Real.log (1 - 2 * t) - 2 * t ^ 2
  have hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt f (g t) t := fun t ht ↦ by
    have hp_pos : 0 < 1 + 2 * t := by linarith [ht.1]
    have hm_pos : 0 < 1 - 2 * t := by linarith [ht.2]
    have ha : HasDerivAt (fun x : ℝ ↦ 1 / 2 + x) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 / 2 : ℝ)
    have hb : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2 |>.const_add 1
    have hc : HasDerivAt (fun x : ℝ ↦ 1 / 2 - x) (-1) t := by
      simpa [Pi.sub_def] using (hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)
    have hd : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2) t := by
      simpa [Pi.sub_def] using (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)
    have he : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (4 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul 2 using 1; ring
    have hraw := ((ha.mul (hb.log hp_pos.ne')).add (hc.mul (hd.log hm_pos.ne'))).sub he
    convert hraw using 1
    dsimp [g]
    field_simp [hp_pos.ne', hm_pos.ne']
    ring
  have hf_cont : ContinuousOn f (Set.Ico 0 (1 / 2)) := by
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) (by fun_prop)
    · exact (continuous_const.add continuous_id).continuousOn.mul
        (ContinuousOn.log (by fun_prop) fun t ht ↦ by linarith [ht.1])
    · exact (continuous_const.sub continuous_id).continuousOn.mul
        (ContinuousOn.log (by fun_prop) fun t ht ↦ by linarith [ht.2])
  have hf_mono : MonotoneOn f (Set.Ico 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 (1 / 2)) hf_cont
    · rw [interior_Ico]
      exact fun t ht ↦ (hf_deriv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro t ht
      rw [(hf_deriv t ht).deriv]
      exact hg_nonneg t (Set.Ioo_subset_Ico_self ht)
  have hf0 : f 0 = 0 := by simp [f]
  have hle := hf_mono (by norm_num) hη hη.1
  rw [hf0] at hle
  dsimp [f] at hle
  linarith

/-- Extended Kullback–Leibler upper bound
$\mathrm{klDiv}(\mathrm{biasedBernoulli}\, \eta \,\Vert\, \mathrm{biasedBernoulli}\, 0) \le
\mathrm{ofReal}(4 \eta^2)$ for $\eta \in [0, 1/2)$. -/
theorem klDiv_biasedBernoulli_le {η : ℝ} (hη : η ∈ Set.Ico (0 : ℝ) (1 / 2))
    (hpη : IsProbDist (biasedBernoulli η) := isProbDist_biasedBernoulli hη)
    (hp₀ : IsProbDist (biasedBernoulli 0) := isProbDist_biasedBernoulli (by norm_num)) :
    klDiv hpη.toPMF.toMeasure hp₀.toPMF.toMeasure ≤ ENNReal.ofReal (4 * η ^ 2) := by
  have hν_ne : ∀ b : Bool, hp₀.toPMF.toMeasure {b} ≠ 0 := fun b ↦ by
    rw [hp₀.toMeasure_toPMF_singleton]
    cases b <;> simp [biasedBernoulli_apply]
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_ne, probReal_univ, probReal_univ]
  simp only [add_sub_cancel_right]
  refine ENNReal.ofReal_le_ofReal ?_
  simp_rw [hpη.measureReal_toMeasure_toPMF_singleton, hp₀.measureReal_toMeasure_toPMF_singleton]
  rw [Fintype.sum_bool]
  simp only [biasedBernoulli_apply, ↓reduceIte, Bool.false_eq_true, sub_zero, add_zero]
  have hm_pos : 0 < 1 - 2 * η := by linarith [hη.2]
  have hp_pos : 0 < 1 + 2 * η := by linarith [hη.1]
  have hm_nn : 0 ≤ 1 / 2 - η := by linarith [hη.2]
  have hp_nn : 0 ≤ 1 / 2 + η := by linarith [hη.1]
  have hdiv_m : (1 / 2 - η) / (1 / 2 : ℝ) = 1 - 2 * η := by ring
  have hdiv_p : (1 / 2 + η) / (1 / 2 : ℝ) = 1 + 2 * η := by ring
  rw [hdiv_m, hdiv_p]
  have hlog_m : Real.log (1 - 2 * η) ≤ -2 * η := by
    linarith [Real.log_le_sub_one_of_pos hm_pos]
  have hlog_p : Real.log (1 + 2 * η) ≤ 2 * η := by
    linarith [Real.log_le_sub_one_of_pos hp_pos]
  have h1 := mul_le_mul_of_nonneg_left hlog_m hm_nn
  have h2 := mul_le_mul_of_nonneg_left hlog_p hp_nn
  linarith

/-- Real-valued Kullback–Leibler upper bound
$\mathrm{klDiv}(\mathrm{biasedBernoulli}\, \eta \,\Vert\,
\mathrm{biasedBernoulli}\, 0).\mathrm{toReal} \le 4 \eta^2$ for all $\eta \in [0, 1/2)$. -/
theorem toReal_klDiv_biasedBernoulli_le {η : ℝ} (hη : η ∈ Set.Ico (0 : ℝ) (1 / 2))
    (hpη : IsProbDist (biasedBernoulli η) := isProbDist_biasedBernoulli hη)
    (hp₀ : IsProbDist (biasedBernoulli 0) := isProbDist_biasedBernoulli (by norm_num)) :
    (klDiv hpη.toPMF.toMeasure hp₀.toPMF.toMeasure).toReal ≤ 4 * η ^ 2 := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (klDiv_biasedBernoulli_le hη hpη hp₀)
  rwa [ENNReal.toReal_ofReal (by positivity)] at h

end TwoPointBernoulli

/-! ### 2. Rooted Parent-Tree Helper and Planted Bipartite-Matching Distributions -/

section RootedParentAndMatchingTrees

/-- Graph induced by a rooted parent map `parent : V → V` with strictly decreasing depth toward
`root : V`. -/
def parentTree {V : Type*} (root : V) (parent : V → V) (depth : V → ℕ)
    (hstep : ∀ v, v ≠ root → depth (parent v) + 1 = depth v) : SimpleGraph V where
  Adj u v := (u ≠ root ∧ parent u = v) ∨ (v ≠ root ∧ parent v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hur, hu⟩ | ⟨hur, hu⟩ <;>
      have hs := hstep u hur <;> rw [hu] at hs <;> omega⟩

private def parentTreeWalkToRoot {V : Type*} (root : V) (parent : V → V) (depth : V → ℕ)
    (h0 : ∀ v, depth v = 0 ↔ v = root)
    (hstep : ∀ v, v ≠ root → depth (parent v) + 1 = depth v) :
    ∀ (k : ℕ) (v : V), depth v = k →
      {w : (parentTree root parent depth hstep).Walk v root // w.length = k}
  | 0, v, hk => by
    obtain rfl := (h0 v).mp hk
    exact ⟨.nil, rfl⟩
  | m + 1, v, hk =>
    have hvr : v ≠ root := fun h ↦ by subst h; have := (h0 v).mpr rfl; omega
    have hadj : (parentTree root parent depth hstep).Adj v (parent v) := Or.inl ⟨hvr, rfl⟩
    let ih := parentTreeWalkToRoot root parent depth h0 hstep m (parent v)
      (by have := hstep v hvr; omega)
    ⟨.cons hadj ih.1, by simp [ih.2]⟩

private lemma parentTree_exists_parent_in_walk {V : Type*} (root : V) (parent : V → V)
    (depth : V → ℕ) (h0 : ∀ v, depth v = 0 ↔ v = root)
    (hstep : ∀ v, v ≠ root → depth (parent v) + 1 = depth v) :
    ∀ {w v : V} (q : (parentTree root parent depth hstep).Walk w v),
      q.IsPath → depth v < depth w → w ≠ root ∧ parent w ∈ q.support
  | w, _, .nil, _, hdwv => by omega
  | w, v, @Walk.cons _ _ _ z _ hadj q', hq, hdwv => by
    have hwr : w ≠ root := fun h ↦ by subst h; have := (h0 w).mpr rfl; omega
    rcases hadj with ⟨_, rfl⟩ | ⟨hzr, hzw⟩
    · exact ⟨hwr, List.mem_cons_of_mem _ q'.start_mem_support⟩
    · have hs := hstep z hzr
      rw [hzw] at hs
      have hdz : depth v < depth z := by omega
      have hw_mem := (parentTree_exists_parent_in_walk root parent depth h0 hstep q'
        hq.of_cons hdz).2
      rw [hzw] at hw_mem
      exact absurd hw_mem (List.nodup_cons.mp hq.support_nodup).1

private lemma parentTree_walk_snd_eq {V : Type*} (root : V) (parent : V → V) (depth : V → ℕ)
    (h0 : ∀ v, depth v = 0 ↔ v = root)
    (hstep : ∀ v, v ≠ root → depth (parent v) + 1 = depth v)
    {u v : V} (p : (parentTree root parent depth hstep).Walk u v)
    (hp : p.IsPath) (hne : u ≠ v) (hduv : depth v ≤ depth u) :
    ∃ (hadj : (parentTree root parent depth hstep).Adj u (parent u))
      (p' : (parentTree root parent depth hstep).Walk (parent u) v),
      p = .cons hadj p' := by
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ z _ hadj p' =>
    rcases hadj with ⟨hur, rfl⟩ | ⟨hzr, hzu⟩
    · exact ⟨Or.inl ⟨hur, rfl⟩, p', rfl⟩
    · have hs := hstep z hzr
      rw [hzu] at hs
      have hdz : depth v < depth z := by omega
      have hu_mem := (parentTree_exists_parent_in_walk root parent depth h0 hstep p'
        hp.of_cons hdz).2
      rw [hzu] at hu_mem
      exact absurd hu_mem (List.nodup_cons.mp hp.support_nodup).1

private lemma parentTree_path_eq {V : Type*} (root : V) (parent : V → V) (depth : V → ℕ)
    (h0 : ∀ v, depth v = 0 ↔ v = root)
    (hstep : ∀ v, v ≠ root → depth (parent v) + 1 = depth v) :
    ∀ (m : ℕ) {u v : V} (p q : (parentTree root parent depth hstep).Walk u v),
      p.length + q.length ≤ m → p.IsPath → q.IsPath → p = q
  | m, u, v, p, q, hlen, hp, hq => by
    rcases eq_or_ne u v with rfl | huv
    · cases p with
      | nil =>
        cases q with
        | nil => rfl
        | cons _ q' => exact absurd q'.end_mem_support (List.nodup_cons.mp hq.support_nodup).1
      | cons _ p' => exact absurd p'.end_mem_support (List.nodup_cons.mp hp.support_nodup).1
    · rcases le_total (depth v) (depth u) with hduv | hdvu
      · obtain ⟨_, p', rfl⟩ := parentTree_walk_snd_eq root parent depth h0 hstep p hp huv hduv
        obtain ⟨_, q', rfl⟩ := parentTree_walk_snd_eq root parent depth h0 hstep q hq huv hduv
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp at hlen; omega⟩
        congr 1
        exact parentTree_path_eq root parent depth h0 hstep k p' q'
          (by simp at hlen; omega) hp.of_cons hq.of_cons
      · obtain ⟨_, p', hp_eq⟩ := parentTree_walk_snd_eq root parent depth h0 hstep
          p.reverse hp.reverse huv.symm hdvu
        obtain ⟨_, q', hq_eq⟩ := parentTree_walk_snd_eq root parent depth h0 hstep
          q.reverse hq.reverse huv.symm hdvu
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by
          have := congrArg Walk.length hp_eq; have := congrArg Walk.length hq_eq; simp at *; omega⟩
        have hrev : p.reverse = q.reverse := by
          rw [hp_eq, hq_eq]; congr 1
          exact parentTree_path_eq root parent depth h0 hstep k p' q' (by
            have hlp := congrArg Walk.length hp_eq; have hlq := congrArg Walk.length hq_eq
            simp at hlp hlq hlen; omega)
            (hp_eq ▸ hp.reverse).of_cons (hq_eq ▸ hq.reverse).of_cons
        exact Walk.reverse_injective hrev

/-- Every `parentTree` is connected and acyclic (`SimpleGraph.IsTree`). -/
lemma isTree_parentTree {V : Type*} (root : V) (parent : V → V) (depth : V → ℕ)
    (h0 : ∀ v, depth v = 0 ↔ v = root)
    (hstep : ∀ v, v ≠ root → depth (parent v) + 1 = depth v) :
    (parentTree root parent depth hstep).IsTree := by
  rw [SimpleGraph.isTree_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨root, fun v ↦
      ⟨(parentTreeWalkToRoot root parent depth h0 hstep (depth v) v rfl).1.reverse⟩⟩
  · rw [SimpleGraph.isAcyclic_iff_subsingleton_path]
    intro u v
    exact ⟨fun p q ↦ Subtype.ext (parentTree_path_eq root parent depth h0 hstep
      (p.1.length + q.1.length) p.1 q.1 le_rfl p.2 q.2)⟩

private lemma depth_le_add_length_parentTree {V : Type*} (root : V) (parent : V → V) (depth : V → ℕ)
    (hstep : ∀ v, v ≠ root → depth (parent v) + 1 = depth v) :
    ∀ {u v : V} (w : (parentTree root parent depth hstep).Walk u v),
      depth v ≤ depth u + w.length
  | _, _, .nil => le_rfl
  | u, _, .cons (v := z) hadj w' => by
    have ih := depth_le_add_length_parentTree root parent depth hstep w'
    rw [Walk.length_cons]
    rcases hadj with ⟨hur, rfl⟩ | ⟨hzr, hzu⟩
    · have := hstep u hur; omega
    · have := hstep z hzr; rw [hzu] at this; omega

/-- In any `parentTree`, `IsTree.treeParent root v` coincides with `parent v` for all `v ≠ root`. -/
lemma treeParent_parentTree {V : Type*} (root : V) (parent : V → V) (depth : V → ℕ)
    (h0 : ∀ v, depth v = 0 ↔ v = root)
    (hstep : ∀ v, v ≠ root → depth (parent v) + 1 = depth v)
    (hT : (parentTree root parent depth hstep).IsTree) {v : V} (hv : v ≠ root) :
    hT.treeParent root v = parent v := by
  refine hT.isAncestor_treeParent_of_isChild
    (hT.isChild_iff_adj_and_dist_eq.mpr ⟨Or.inr ⟨hv, rfl⟩, ?_⟩)
  have hdist_eq : ∀ x : V, (parentTree root parent depth hstep).dist root x = depth x := fun x ↦ by
    apply le_antisymm
    · let hw := (parentTreeWalkToRoot root parent depth h0 hstep (depth x) x rfl).1.reverse
      have hlen : hw.length = depth x := by
        rw [Walk.length_reverse]
        exact (parentTreeWalkToRoot root parent depth h0 hstep (depth x) x rfl).2
      exact hlen ▸ SimpleGraph.dist_le hw
    · obtain ⟨w, _, hlen⟩ := hT.connected.exists_path_of_dist root x
      have hle := depth_le_add_length_parentTree root parent depth hstep w
      have hr0 : depth root = 0 := (h0 root).mpr rfl
      omega
  rw [hdist_eq v, hdist_eq (parent v), hstep v hv]

/-- Rooted comb tree on `Fin d` (`d ≥ 1`) with root `0`, where vertex `v + 1` has parent `v` and
depth `v + 1`. -/
def combParent (d : ℕ) (v : Fin d) : Fin d := ⟨v.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) v.2⟩

/-- Depth of vertex `v` in the comb tree on `Fin d`. -/
def combDepth (d : ℕ) (v : Fin d) : ℕ := v.1

lemma combDepth_zero_iff (d : ℕ) (hd : 1 ≤ d) (v : Fin d) :
    combDepth d v = 0 ↔ v = ⟨0, hd⟩ := by
  rw [combDepth, Fin.ext_iff]

lemma combDepth_step (d : ℕ) (hd : 1 ≤ d) (v : Fin d) (hv : v ≠ ⟨0, hd⟩) :
    combDepth d (combParent d v) + 1 = combDepth d v := by
  have hvpos : 0 < v.1 := Nat.pos_of_ne_zero fun h0 ↦ hv (Fin.ext h0)
  simp only [combDepth, combParent]
  omega

/-- Rooted comb tree on `Fin d` (`d ≥ 1`). -/
def combTree (d : ℕ) (hd : 1 ≤ d) : SimpleGraph (Fin d) :=
  parentTree ⟨0, hd⟩ (combParent d) (combDepth d) (combDepth_step d hd)

/-- `combTree d hd` is a tree on `Fin d`. -/
theorem isTree_combTree (d : ℕ) (hd : 1 ≤ d) : (combTree d hd).IsTree :=
  isTree_parentTree _ _ _ (combDepth_zero_iff d hd) (combDepth_step d hd)

/-- Symmetric correlated pair factor assigning $1/4 + \eta/2$ when $u = v$ and $1/4 - \eta/2$
when $u \ne v$. -/
def toothWeight (η : ℝ) (u v : Bool) : ℝ :=
  if u = v then 1 / 4 + η / 2 else 1 / 4 - η / 2

/-- Pointwise evaluation of `toothWeight`. -/
@[simp, grind =]
lemma toothWeight_apply (η : ℝ) (u v : Bool) :
    toothWeight η u v = if u = v then 1 / 4 + η / 2 else 1 / 4 - η / 2 := rfl

/-- Nonnegativity of `toothWeight η u v` for $\eta \in [-1/2, 1/2]$. -/
lemma toothWeight_nonneg {η : ℝ} (hη : η ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (u v : Bool) :
    0 ≤ toothWeight η u v := by
  dsimp [toothWeight]; split_ifs <;> linarith [hη.1, hη.2]

/-- Strict positivity of `toothWeight η u v` for $\eta \in (-1/2, 1/2)$. -/
lemma toothWeight_pos {η : ℝ} (hη : η ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) (u v : Bool) :
    0 < toothWeight η u v := by
  dsimp [toothWeight]; split_ifs <;> linarith [hη.1, hη.2]

private lemma toothWeight_comm (η : ℝ) (u v : Bool) :
    toothWeight η u v = toothWeight η v u := by
  dsimp [toothWeight]; simp only [eq_comm]

private lemma sum_toothWeight_right (η : ℝ) (u : Bool) :
    (∑ v : Bool, toothWeight η u v) = 1 / 2 := by
  cases u <;> rw [Fintype.sum_bool] <;> simp [toothWeight] <;> ring

private lemma sum_toothWeight_left (η : ℝ) (v : Bool) :
    (∑ u : Bool, toothWeight η u v) = 1 / 2 := by
  simp_rw [toothWeight_comm η, sum_toothWeight_right]

/-- Total mass of `toothWeight η` over `Bool × Bool` equals `1`. -/
lemma sum_toothWeight_prod (η : ℝ) :
    (∑ z : Bool × Bool, toothWeight η z.1 z.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_toothWeight_right, Fintype.sum_bool]
  norm_num

/-- `toothWeight η` is a valid probability distribution on `Bool × Bool` for
$\eta \in [-1/2, 1/2]$. -/
lemma isProbDist_toothWeight {η : ℝ} (hη : η ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    IsProbDist (fun z : Bool × Bool ↦ toothWeight η z.1 z.2) :=
  isProbDist_iff.mpr ⟨fun z ↦ toothWeight_nonneg hη z.1 z.2, sum_toothWeight_prod η⟩

private lemma finiteShannonEntropy_toothWeight {η : ℝ} (_hη : η ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    finiteShannonEntropy (fun z : Bool × Bool ↦ toothWeight η z.1 z.2) =
      Real.log 2 + finiteShannonEntropy (biasedBernoulli η) := by
  rw [finiteShannonEntropy_eq_sum_negMulLog, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool, finiteShannonEntropy_eq_sum_negMulLog, Fintype.sum_bool]
  simp only [toothWeight, biasedBernoulli_apply, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
  have h1 : Real.negMulLog (1 / 4 + η / 2) =
      (1 / 2) * Real.negMulLog (1 / 2 + η) + (1 / 2 + η) * Real.negMulLog (1 / 2) := by
    rw [show (1 / 4 : ℝ) + η / 2 = (1 / 2) * (1 / 2 + η) by ring]
    exact (Real.negMulLog_mul (1 / 2) (1 / 2 + η)).trans (add_comm _ _)
  have h2 : Real.negMulLog (1 / 4 - η / 2) =
      (1 / 2) * Real.negMulLog (1 / 2 - η) + (1 / 2 - η) * Real.negMulLog (1 / 2) := by
    rw [show (1 / 4 : ℝ) - η / 2 = (1 / 2) * (1 / 2 - η) by ring]
    exact (Real.negMulLog_mul (1 / 2) (1 / 2 - η)).trans (add_comm _ _)
  rw [h1, h2]
  have hhalf : Real.negMulLog (1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
    rw [Real.negMulLog, one_div, Real.log_inv]; ring
  rw [hhalf]
  ring

/-- Planted bipartite-matching distribution on `Fin d → Bool` with $k$ vertex-disjoint correlated
pairs `(a r, b r)` of bias $\eta$ and $d - 2k$ independent uniform coordinates. -/
def bipartiteMatchDist (d k : ℕ) (η : ℝ) (a b : Fin k → Fin d) (x : Fin d → Bool) : ℝ :=
  (∏ r : Fin k, toothWeight η (x (a r)) (x (b r))) * (1 / 2 : ℝ) ^ (d - 2 * k)

private noncomputable def bipartiteMatchRestEquiv {d k : ℕ} (hk : 2 * k ≤ d)
    (a b : Fin k → Fin d) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ r₁ r₂, a r₁ ≠ b r₂) :
    Fin (d - 2 * k) ≃ {v : Fin d // v ∉ Finset.univ.image a ∪ Finset.univ.image b} := by
  classical
  let R : Finset (Fin d) := Finset.univ \ (Finset.univ.image a ∪ Finset.univ.image b)
  have hdisj : Disjoint (Finset.univ.image a) (Finset.univ.image b) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨r₁, rfl⟩ ⟨r₂, hr₂⟩
    exact hab r₁ r₂ hr₂.symm
  have hcardR : #R = d - 2 * k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ ha,
      Finset.card_image_of_injective _ hb, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin]
    omega
  exact (R.orderIsoOfFin hcardR).toEquiv.trans
    { toFun := fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
      invFun := fun x ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private noncomputable def bipartiteMatchEquiv {d k : ℕ} (hk : 2 * k ≤ d)
    (a b : Fin k → Fin d) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ r₁ r₂, a r₁ ≠ b r₂) :
    (Fin d → Bool) ≃ (Fin k → Bool × Bool) × (Fin (d - 2 * k) → Bool) := by
  classical
  let restEquiv := bipartiteMatchRestEquiv hk a b ha hb hab
  have hA_uniq : ∀ v (r₁ r₂ : Fin k), a r₁ = v → a r₂ = v → r₁ = r₂ :=
    fun v r₁ r₂ h1 h2 ↦ ha (h1.trans h2.symm)
  have hB_uniq : ∀ v (r₁ r₂ : Fin k), b r₁ = v → b r₂ = v → r₁ = r₂ :=
    fun v r₁ r₂ h1 h2 ↦ hb (h1.trans h2.symm)
  exact
    { toFun := fun x ↦ (fun r ↦ (x (a r), x (b r)), fun q ↦ x (restEquiv q).1)
      invFun := fun yz v ↦
        if hvA : ∃ r : Fin k, a r = v then (yz.1 (Classical.choose hvA)).1
        else if hvB : ∃ r : Fin k, b r = v then (yz.1 (Classical.choose hvB)).2
        else yz.2 (restEquiv.symm ⟨v, by
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
          exact ⟨hvA, hvB⟩⟩)
      left_inv := fun x ↦ by
        funext v
        by_cases hvA : ∃ r : Fin k, a r = v
        · simp only [hvA, ↓reduceDIte, Classical.choose_spec hvA]
        · by_cases hvB : ∃ r : Fin k, b r = v
          · simp only [hvA, hvB, ↓reduceDIte, Classical.choose_spec hvB]
          · simp only [hvA, hvB, ↓reduceDIte]
            exact congrArg (fun u : {w : Fin d // w ∉ Finset.univ.image a ∪ Finset.univ.image b} ↦
              x u.1) (restEquiv.apply_symm_apply _)
      right_inv := fun ⟨y, z⟩ ↦ by
        refine Prod.ext (funext fun r ↦ Prod.ext ?_ ?_) (funext fun q ↦ ?_)
        · have hex : ∃ r' : Fin k, a r' = a r := ⟨r, rfl⟩
          simp only [hex, ↓reduceDIte, hA_uniq _ _ _ (Classical.choose_spec hex) rfl]
        · have hnotA : ¬ ∃ r' : Fin k, a r' = b r := fun ⟨r', hr'⟩ ↦ hab r' r hr'
          have hex : ∃ r' : Fin k, b r' = b r := ⟨r, rfl⟩
          simp only [hnotA, hex, ↓reduceDIte, hB_uniq _ _ _ (Classical.choose_spec hex) rfl]
        · have hnotA : ¬ ∃ r' : Fin k, a r' = (restEquiv q).1 := fun ⟨r', hr'⟩ ↦
            (restEquiv q).2 (Finset.mem_union_left _
              (hr' ▸ Finset.mem_image_of_mem a (Finset.mem_univ r')))
          have hnotB : ¬ ∃ r' : Fin k, b r' = (restEquiv q).1 := fun ⟨r', hr'⟩ ↦
            (restEquiv q).2 (Finset.mem_union_right _
              (hr' ▸ Finset.mem_image_of_mem b (Finset.mem_univ r')))
          simp only [hnotA, hnotB, ↓reduceDIte]
          exact congrArg z (restEquiv.symm_apply_apply q) }

private lemma bipartiteMatchEquiv_symm_a {d k : ℕ} (hk : 2 * k ≤ d)
    (a b : Fin k → Fin d) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ r₁ r₂, a r₁ ≠ b r₂) (y : Fin k → Bool × Bool) (z : Fin (d - 2 * k) → Bool)
    (r : Fin k) :
    ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z)) (a r) = (y r).1 := by
  have hex : ∃ r' : Fin k, a r' = a r := ⟨r, rfl⟩
  dsimp [bipartiteMatchEquiv]
  rw [dite_eq_left hex, ha (Classical.choose_spec hex)]

private lemma bipartiteMatchEquiv_symm_b {d k : ℕ} (hk : 2 * k ≤ d)
    (a b : Fin k → Fin d) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ r₁ r₂, a r₁ ≠ b r₂) (y : Fin k → Bool × Bool) (z : Fin (d - 2 * k) → Bool)
    (r : Fin k) :
    ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z)) (b r) = (y r).2 := by
  have hnotA : ¬ ∃ r' : Fin k, a r' = b r := fun ⟨r', hr'⟩ ↦ hab r' r hr'
  have hex : ∃ r' : Fin k, b r' = b r := ⟨r, rfl⟩
  dsimp [bipartiteMatchEquiv]
  rw [dite_eq_right hnotA, dite_eq_left hex, hb (Classical.choose_spec hex)]

private lemma bipartiteMatchEquiv_symm_rest {d k : ℕ} (hk : 2 * k ≤ d)
    (a b : Fin k → Fin d) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ r₁ r₂, a r₁ ≠ b r₂) {w : Fin d}
    (hwA : ¬ ∃ r : Fin k, a r = w) (hwB : ¬ ∃ r : Fin k, b r = w) :
    ∃ q : Fin (d - 2 * k),
      ∀ (y : Fin k → Bool × Bool) (z : Fin (d - 2 * k) → Bool),
        ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z)) w = z q := by
  classical
  have hwR : w ∉ Finset.univ.image a ∪ Finset.univ.image b := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    exact ⟨hwA, hwB⟩
  refine ⟨(bipartiteMatchRestEquiv hk a b ha hb hab).symm ⟨w, hwR⟩, fun y z ↦ ?_⟩
  dsimp [bipartiteMatchEquiv]
  rw [dite_eq_right hwA, dite_eq_right hwB]

private lemma bipartiteMatchDist_comp_equiv {d k : ℕ} (hk : 2 * k ≤ d) (η : ℝ)
    (a b : Fin k → Fin d) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ r₁ r₂, a r₁ ≠ b r₂) (y : Fin k → Bool × Bool) (z : Fin (d - 2 * k) → Bool) :
    bipartiteMatchDist d k η a b ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z)) =
      (∏ r : Fin k, toothWeight η (y r).1 (y r).2) * (1 / 2 : ℝ) ^ (d - 2 * k) := by
  dsimp [bipartiteMatchDist]
  rw [Finset.prod_congr rfl fun r _ ↦ by
    rw [bipartiteMatchEquiv_symm_a hk a b ha hb hab,
      bipartiteMatchEquiv_symm_b hk a b ha hb hab]]

private lemma sum_prod_half (m : ℕ) :
    (∑ _ : Fin m → Bool, (1 / 2 : ℝ) ^ m) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
  norm_num

private lemma sum_prod_toothWeight {k : ℕ} (η : ℝ) :
    (∑ y : Fin k → Bool × Bool, ∏ r : Fin k, toothWeight η (y r).1 (y r).2) = 1 :=
  (Fintype.prod_sum fun (_ : Fin k) (z : Bool × Bool) ↦ toothWeight η z.1 z.2).symm.trans
    (Finset.prod_eq_one fun _ _ ↦ sum_toothWeight_prod η)

/-- `bipartiteMatchDist d k η a b` is a valid probability distribution on `Fin d → Bool`. -/
lemma isProbDist_bipartiteMatchDist {d k : ℕ} (hk : 2 * k ≤ d) {η : ℝ}
    (hη : η ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (a b : Fin k → Fin d)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ r₁ r₂, a r₁ ≠ b r₂) :
    IsProbDist (bipartiteMatchDist d k η a b) := by
  refine isProbDist_iff.mpr ⟨fun x ↦ mul_nonneg
    (Finset.prod_nonneg fun r _ ↦ toothWeight_nonneg hη _ _) (by positivity), ?_⟩
  rw [← (bipartiteMatchEquiv hk a b ha hb hab).symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [bipartiteMatchDist_comp_equiv hk η a b ha hb hab, ← Finset.mul_sum, sum_prod_half,
    mul_one, sum_prod_toothWeight]

/-- When $\eta = 0$, `bipartiteMatchDist d k 0 a b` is the uniform distribution $2^{-d}$ on
`Fin d → Bool`. -/
lemma bipartiteMatchDist_zero {d k : ℕ} (hk : 2 * k ≤ d) (a b : Fin k → Fin d)
    (x : Fin d → Bool) :
    bipartiteMatchDist d k 0 a b x = (1 / 2 : ℝ) ^ d := by
  dsimp [bipartiteMatchDist, toothWeight]
  have hite : ∀ r : Fin k, (if x (a r) = x (b r) then (1 / 4 : ℝ) + 0 / 2 else 1 / 4 - 0 / 2) =
      1 / 4 := fun r ↦ by split_ifs <;> norm_num
  simp_rw [hite, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, ← pow_add,
    Nat.add_sub_cancel' hk]

lemma finiteShannonEntropy_prod {A B : Type*} [Fintype A] [Fintype B]
    {p : A → ℝ} {q : B → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    finiteShannonEntropy (fun z : A × B ↦ p z.1 * q z.2) =
      finiteShannonEntropy p + finiteShannonEntropy q := by
  rw [finiteShannonEntropy_eq_sum_negMulLog, Fintype.sum_prod_type,
    finiteShannonEntropy_eq_sum_negMulLog, finiteShannonEntropy_eq_sum_negMulLog]
  have hterm : ∀ (a : A) (b : B),
      Real.negMulLog (p a * q b) = p a * Real.negMulLog (q b) + q b * Real.negMulLog (p a) :=
    fun a b ↦ (Real.negMulLog_mul (p a) (q b)).trans (add_comm _ _)
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun a b ↦ q b * Real.negMulLog (p a))]
  simp only [← Finset.mul_sum]
  simp_rw [← Finset.sum_mul, hp.sum_eq_one, hq.sum_eq_one, one_mul, add_comm]

private lemma finiteShannonEntropy_pi_const {m : ℕ} {A : Type*} [Fintype A] {p : A → ℝ}
    (hp : IsProbDist p) :
    finiteShannonEntropy (fun y : Fin m → A ↦ ∏ i : Fin m, p (y i)) =
      (m : ℝ) * finiteShannonEntropy p := by
  induction m with
  | zero =>
    rw [finiteShannonEntropy_eq_sum_negMulLog]
    simp
  | succ m ih =>
    let e : (Fin (m + 1) → A) ≃ A × (Fin m → A) :=
      { toFun := fun y ↦ (y 0, fun i ↦ y i.succ)
        invFun := fun z ↦ Fin.cons z.1 z.2
        left_inv := fun y ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hcomp : finiteShannonEntropy (fun y : Fin (m + 1) → A ↦ ∏ i : Fin (m + 1), p (y i)) =
        finiteShannonEntropy (fun z : A × (Fin m → A) ↦ p z.1 * ∏ i : Fin m, p (z.2 i)) := by
      rw [finiteShannonEntropy_eq_sum_negMulLog, finiteShannonEntropy_eq_sum_negMulLog,
        ← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp [e, Fin.prod_univ_succ]
    have hprod_dist : IsProbDist (fun y : Fin m → A ↦ ∏ i : Fin m, p (y i)) :=
      isProbDist_iff.mpr ⟨fun y ↦ Finset.prod_nonneg fun i _ ↦ hp.nonneg (y i),
        by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun i _ ↦ hp.sum_eq_one⟩
    rw [hcomp, finiteShannonEntropy_prod hp hprod_dist, ih]
    push_cast; ring

/-- Exact Shannon entropy of `bipartiteMatchDist d k η a b`:
$H(P_{\eta}) = (d - k) \log 2 + k \, H(\mathrm{biasedBernoulli}\, \eta)$. -/
lemma finiteShannonEntropy_bipartiteMatchDist {d k : ℕ} (hk : 2 * k ≤ d) {η : ℝ}
    (hη : η ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (a b : Fin k → Fin d)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ r₁ r₂, a r₁ ≠ b r₂) :
    finiteShannonEntropy (bipartiteMatchDist d k η a b) =
      ((d - k : ℕ) : ℝ) * Real.log 2 + (k : ℝ) * finiteShannonEntropy (biasedBernoulli η) := by
  let Q : (Bool × Bool) → ℝ := fun z ↦ toothWeight η z.1 z.2
  have hQ : IsProbDist Q := isProbDist_toothWeight hη
  let R : Bool → ℝ := fun _ ↦ 1 / 2
  have hR : IsProbDist R := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [R]⟩
  have hcomp : finiteShannonEntropy (bipartiteMatchDist d k η a b) =
      finiteShannonEntropy (fun yz : (Fin k → Bool × Bool) × (Fin (d - 2 * k) → Bool) ↦
        (∏ r : Fin k, Q (yz.1 r)) * (∏ v : Fin (d - 2 * k), R (yz.2 v))) := by
    rw [finiteShannonEntropy_eq_sum_negMulLog, finiteShannonEntropy_eq_sum_negMulLog,
      ← (bipartiteMatchEquiv hk a b ha hb hab).symm.sum_comp]
    refine Finset.sum_congr rfl fun ⟨y, z⟩ _ ↦ ?_
    rw [bipartiteMatchDist_comp_equiv hk η a b ha hb hab y z]
    dsimp [Q, R]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hP1 : IsProbDist (fun y : Fin k → Bool × Bool ↦ ∏ r : Fin k, Q (y r)) :=
    isProbDist_iff.mpr ⟨fun y ↦ Finset.prod_nonneg fun r _ ↦ hQ.nonneg (y r),
      sum_prod_toothWeight η⟩
  have hP2 : IsProbDist (fun z : Fin (d - 2 * k) → Bool ↦
      ∏ v : Fin (d - 2 * k), R (z v)) :=
    isProbDist_iff.mpr ⟨fun z ↦ Finset.prod_nonneg fun v _ ↦ hR.nonneg (z v),
      by simp [R]⟩
  rw [hcomp, finiteShannonEntropy_prod hP1 hP2, finiteShannonEntropy_pi_const hQ,
    finiteShannonEntropy_pi_const hR]
  have hR_eq : R = biasedBernoulli 0 := funext fun b₀ ↦ by cases b₀ <;> simp [R]
  rw [hR_eq, finiteShannonEntropy_biasedBernoulli_zero, finiteShannonEntropy_toothWeight hη]
  have hcast : ((d - 2 * k : ℕ) : ℝ) + (k : ℝ) = ((d - k : ℕ) : ℝ) := by
    have h2 : k ≤ d := by omega
    zify [hk, h2]
    ring
  rw [← hcast]
  ring

private def finPiSplitAt {m : ℕ} {A : Type*} (i₀ : Fin (m + 1)) :
    (Fin (m + 1) → A) ≃ A × (Fin m → A) where
  toFun y := (y i₀, Fin.removeNth i₀ y)
  invFun z := Fin.insertNth i₀ z.1 z.2
  left_inv y := @Fin.insertNth_self_removeNth m (fun _ ↦ A) i₀ y
  right_inv z := Prod.ext (@Fin.insertNth_apply_same m (fun _ ↦ A) i₀ z.1 z.2)
    (funext fun j ↦ @Fin.insertNth_apply_succAbove m (fun _ ↦ A) i₀ z.1 z.2 j)

private lemma sum_pi_prod_mul_single {n : ℕ} {A : Type*} [Fintype A]
    (Q : A → ℝ) (hQ : ∑ a : A, Q a = 1) (i₀ : Fin n) (F : A → ℝ) :
    (∑ y : Fin n → A, F (y i₀) * ∏ i : Fin n, Q (y i)) = ∑ a : A, F a * Q a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i₀).ne'
  rw [← (finPiSplitAt i₀).symm.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : A) (y' : Fin m → A),
      F ((finPiSplitAt i₀).symm (a, y') i₀) *
        (∏ i : Fin (m + 1), Q ((finPiSplitAt i₀).symm (a, y') i)) =
        (F a * Q a) * (∏ j : Fin m, Q (y' j)) := fun a y' ↦ by
    dsimp [finPiSplitAt]
    rw [Fin.insertNth_apply_same, Fin.prod_univ_succAbove _ i₀, Fin.insertNth_apply_same]
    simp_rw [Fin.insertNth_apply_succAbove]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Fintype.prod_sum, hQ, Finset.prod_const_one, mul_one]

private lemma sum_pi_prod_mul_pair {n : ℕ} {A : Type*} [Fintype A]
    (Q : A → ℝ) (hQ : ∑ a : A, Q a = 1) {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁)
    (F₁ F₂ : A → ℝ) :
    (∑ y : Fin n → A, F₁ (y i₀) * F₂ (y i₁) * ∏ i : Fin n, Q (y i)) =
      (∑ a₁ : A, F₁ a₁ * Q a₁) * (∑ a₂ : A, F₂ a₂ * Q a₂) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i₀).ne'
  cases m with
  | zero => exact (hne (Subsingleton.elim i₀ i₁)).elim
  | succ m' =>
    obtain ⟨j₁, rfl⟩ := Fin.exists_succAbove_eq hne.symm
    rw [← (finPiSplitAt i₀).symm.sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ (a₁ : A) (y' : Fin (m' + 1) → A),
        F₁ ((finPiSplitAt i₀).symm (a₁, y') i₀) *
          F₂ ((finPiSplitAt i₀).symm (a₁, y') (i₀.succAbove j₁)) *
          (∏ i : Fin (m' + 2), Q ((finPiSplitAt i₀).symm (a₁, y') i)) =
          (F₁ a₁ * Q a₁) * (F₂ (y' j₁) * ∏ j : Fin (m' + 1), Q (y' j)) := fun a₁ y' ↦ by
      dsimp [finPiSplitAt]
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
        Fin.prod_univ_succAbove _ i₀, Fin.insertNth_apply_same]
      simp_rw [Fin.insertNth_apply_succAbove]
      ring
    simp_rw [hterm, ← Finset.mul_sum, sum_pi_prod_mul_single Q hQ j₁ F₂, ← Finset.sum_mul]

private lemma ite_mul_left (P : Prop) [Decidable P] (A B : ℝ) :
    (if P then A * B else 0) = ((if P then (1 : ℝ) else 0) * A) * B := by
  by_cases hP : P
  · rw [ite_eq_left hP, ite_eq_left hP, one_mul]
  · rw [ite_eq_right hP, ite_eq_right hP, zero_mul, zero_mul]

private lemma ite_mul_right (P : Prop) [Decidable P] (A B : ℝ) :
    (if P then A * B else 0) = A * ((if P then (1 : ℝ) else 0) * B) := by
  by_cases hP : P
  · rw [ite_eq_left hP, ite_eq_left hP, one_mul]
  · rw [ite_eq_right hP, ite_eq_right hP, zero_mul, mul_zero]

private lemma ite_and_boole (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P ∧ Q then (1 : ℝ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma sum_prod_bool_fst (Q : Bool × Bool → ℝ) (c : Bool)
    (hQ : ∀ a, ∑ b : Bool, Q (a, b) = 1 / 2) :
    (∑ p : Bool × Bool, (if p.1 = c then (1 : ℝ) else 0) * Q p) = 1 / 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases c
  · simp only [Bool.true_eq_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add, one_mul]
    exact hQ false
  · simp only [↓reduceIte, one_mul, Bool.false_eq_true, zero_mul, Finset.sum_const_zero, add_zero]
    exact hQ true

private lemma sum_prod_bool_snd (Q : Bool × Bool → ℝ) (c : Bool)
    (hQ : ∀ b, ∑ a : Bool, Q (a, b) = 1 / 2) :
    (∑ p : Bool × Bool, (if p.2 = c then (1 : ℝ) else 0) * Q p) = 1 / 2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_bool]
  cases c
  · simp only [Bool.true_eq_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add, one_mul]
    exact hQ false
  · simp only [↓reduceIte, one_mul, Bool.false_eq_true, zero_mul, Finset.sum_const_zero, add_zero]
    exact hQ true

private lemma sum_bool_ite_half (c : Bool) :
    (∑ b₀ : Bool, (if b₀ = c then (1 : ℝ) else 0) * (1 / 2 : ℝ)) = 1 / 2 := by
  rw [Fintype.sum_bool]
  cases c <;> norm_num

private lemma sum_prod_bool_eq (Q : Bool × Bool → ℝ) (c₁ c₂ : Bool) :
    (∑ p : Bool × Bool, (if p.1 = c₁ ∧ p.2 = c₂ then (1 : ℝ) else 0) * Q p) = Q (c₁, c₂) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  cases c₁ <;> cases c₂ <;> norm_num

/-- Every single-coordinate marginal of `bipartiteMatchDist d k η a b` is uniform (`1 / 2`). -/
lemma nodeMarginal_bipartiteMatchDist {d k : ℕ} (hk : 2 * k ≤ d) (η : ℝ)
    (a b : Fin k → Fin d) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ r₁ r₂, a r₁ ≠ b r₂) (v : Fin d) (c : Bool) :
    nodeMarginal (bipartiteMatchDist d k η a b) v c = 1 / 2 := by
  classical
  rw [nodeMarginal_apply, ← (bipartiteMatchEquiv hk a b ha hb hab).symm.sum_comp,
    Fintype.sum_prod_type]
  by_cases hvA : ∃ r₀ : Fin k, a r₀ = v
  · obtain ⟨r₀, rfl⟩ := hvA
    have hterm : ∀ (y : Fin k → Bool × Bool) (z : Fin (d - 2 * k) → Bool),
        (if ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z)) (a r₀) = c then
          bipartiteMatchDist d k η a b ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z))
        else 0) =
          ((if (y r₀).1 = c then (1 : ℝ) else 0) * ∏ r : Fin k, toothWeight η (y r).1 (y r).2) *
            (1 / 2 : ℝ) ^ (d - 2 * k) := fun y z ↦ by
      rw [bipartiteMatchEquiv_symm_a, bipartiteMatchDist_comp_equiv hk η a b ha hb hab y z]
      exact ite_mul_left _ _ _
    rw [Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ hterm y z,
      ← Fintype.sum_mul_sum, sum_prod_half, mul_one]
    rw [sum_pi_prod_mul_single (fun p : Bool × Bool ↦ toothWeight η p.1 p.2)
      (sum_toothWeight_prod η) r₀ (fun p ↦ if p.1 = c then (1 : ℝ) else 0)]
    exact sum_prod_bool_fst _ c (sum_toothWeight_right η)
  · by_cases hvB : ∃ r₀ : Fin k, b r₀ = v
    · obtain ⟨r₀, rfl⟩ := hvB
      have hterm : ∀ (y : Fin k → Bool × Bool) (z : Fin (d - 2 * k) → Bool),
          (if ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z)) (b r₀) = c then
            bipartiteMatchDist d k η a b ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z))
          else 0) =
            ((if (y r₀).2 = c then (1 : ℝ) else 0) *
              ∏ r : Fin k, toothWeight η (y r).1 (y r).2) * (1 / 2 : ℝ) ^ (d - 2 * k) :=
        fun y z ↦ by
          rw [bipartiteMatchEquiv_symm_b, bipartiteMatchDist_comp_equiv hk η a b ha hb hab y z]
          exact ite_mul_left _ _ _
      rw [Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ hterm y z,
        ← Fintype.sum_mul_sum, sum_prod_half, mul_one]
      rw [sum_pi_prod_mul_single (fun p : Bool × Bool ↦ toothWeight η p.1 p.2)
        (sum_toothWeight_prod η) r₀ (fun p ↦ if p.2 = c then (1 : ℝ) else 0)]
      exact sum_prod_bool_snd _ c (sum_toothWeight_left η)
    · obtain ⟨q₀, hv_eq⟩ := bipartiteMatchEquiv_symm_rest hk a b ha hb hab hvA hvB
      have hterm : ∀ (y : Fin k → Bool × Bool) (z : Fin (d - 2 * k) → Bool),
          (if ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z)) v = c then
            bipartiteMatchDist d k η a b ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z))
          else 0) =
            (∏ r : Fin k, toothWeight η (y r).1 (y r).2) *
              ((if z q₀ = c then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ (d - 2 * k)) :=
        fun y z ↦ by
          rw [hv_eq y z, bipartiteMatchDist_comp_equiv hk η a b ha hb hab y z]
          exact ite_mul_right _ _ _
      have hhalf_eq : (1 / 2 : ℝ) ^ (d - 2 * k) = ∏ _ : Fin (d - 2 * k), (1 / 2 : ℝ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦
        (hterm y z).trans (by rw [hhalf_eq]), ← Fintype.sum_mul_sum, sum_prod_toothWeight, one_mul]
      rw [sum_pi_prod_mul_single (fun _ : Bool ↦ (1 / 2 : ℝ)) (by simp) q₀
        (fun b₀ ↦ if b₀ = c then (1 : ℝ) else 0)]
      exact sum_bool_ite_half c

/-- Pairwise marginal of `bipartiteMatchDist d k η a b` along a planted matching edge `(a r₀, b r₀)`
equals `toothWeight η`. -/
lemma pairMarginal_bipartiteMatchDist_edge {d k : ℕ} (hk : 2 * k ≤ d) (η : ℝ)
    (a b : Fin k → Fin d) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ r₁ r₂, a r₁ ≠ b r₂) (r₀ : Fin k) (c₁ c₂ : Bool) :
    pairMarginal (bipartiteMatchDist d k η a b) (a r₀) (b r₀) c₁ c₂ = toothWeight η c₁ c₂ := by
  classical
  rw [pairMarginal_apply, ← (bipartiteMatchEquiv hk a b ha hb hab).symm.sum_comp,
    Fintype.sum_prod_type]
  have hterm : ∀ (y : Fin k → Bool × Bool) (z : Fin (d - 2 * k) → Bool),
      (if ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z)) (a r₀) = c₁ ∧
          ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z)) (b r₀) = c₂ then
        bipartiteMatchDist d k η a b ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z))
      else 0) =
        ((if (y r₀).1 = c₁ ∧ (y r₀).2 = c₂ then (1 : ℝ) else 0) *
          ∏ r : Fin k, toothWeight η (y r).1 (y r).2) * (1 / 2 : ℝ) ^ (d - 2 * k) :=
    fun y z ↦ by
      rw [bipartiteMatchEquiv_symm_a, bipartiteMatchEquiv_symm_b,
        bipartiteMatchDist_comp_equiv hk η a b ha hb hab y z]
      exact ite_mul_left _ _ _
  rw [Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ hterm y z,
    ← Fintype.sum_mul_sum, sum_prod_half, mul_one]
  rw [sum_pi_prod_mul_single (fun p : Bool × Bool ↦ toothWeight η p.1 p.2)
    (sum_toothWeight_prod η) r₀ (fun p ↦ if p.1 = c₁ ∧ p.2 = c₂ then (1 : ℝ) else 0)]
  exact sum_prod_bool_eq _ c₁ c₂

private lemma pairMarginal_bipartiteMatchDist_mixed {d k : ℕ} (hk : 2 * k ≤ d) (η : ℝ)
    (a b : Fin k → Fin d) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ r₁ r₂, a r₁ ≠ b r₂) {u v : Fin d}
    (ru : Fin k) (Fu : Bool → (Bool × Bool) → ℝ)
    (hFu : ∀ y z,
      (if ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z)) u = true then (1 : ℝ) else 0) =
        Fu true (y ru) ∧
      (if ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z)) u = false then (1 : ℝ) else 0) =
        Fu false (y ru))
    (hFu_sum : ∀ c, ∑ p : Bool × Bool, Fu c p * toothWeight η p.1 p.2 = 1 / 2)
    (qv : Fin (d - 2 * k))
    (hqv : ∀ y z, ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z)) v = z qv)
    (c₁ c₂ : Bool) :
    pairMarginal (bipartiteMatchDist d k η a b) u v c₁ c₂ = 1 / 4 := by
  classical
  rw [pairMarginal_apply, ← (bipartiteMatchEquiv hk a b ha hb hab).symm.sum_comp,
    Fintype.sum_prod_type]
  have hterm : ∀ (y : Fin k → Bool × Bool) (z : Fin (d - 2 * k) → Bool),
      (if ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z)) u = c₁ ∧
          ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z)) v = c₂ then
        bipartiteMatchDist d k η a b ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z))
      else 0) =
        (Fu c₁ (y ru) * ∏ r : Fin k, toothWeight η (y r).1 (y r).2) *
          ((if z qv = c₂ then (1 : ℝ) else 0) * ∏ _ : Fin (d - 2 * k), (1 / 2 : ℝ)) :=
    fun y z ↦ by
      have hu_ind : (if ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z)) u = c₁ then
          (1 : ℝ) else 0) = Fu c₁ (y ru) := by
        cases c₁ <;> [exact (hFu y z).2; exact (hFu y z).1]
      have hsplit : (if ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z)) u = c₁ ∧
            ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z)) v = c₂ then
          bipartiteMatchDist d k η a b ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z))
        else 0) =
          (if ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z)) u = c₁ ∧
            ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z)) v = c₂ then (1 : ℝ) else 0) *
            bipartiteMatchDist d k η a b ((bipartiteMatchEquiv hk a b ha hb hab).symm (y, z)) := by
        split_ifs <;> simp
      rw [hsplit, ite_and_boole, hu_ind, hqv, bipartiteMatchDist_comp_equiv hk η a b ha hb hab y z]
      simp [mul_assoc]
  have hsum_prod : (∑ y : Fin k → Bool × Bool, ∑ z : Fin (d - 2 * k) → Bool,
      (Fu c₁ (y ru) * ∏ r : Fin k, toothWeight η (y r).1 (y r).2) *
        ((if z qv = c₂ then (1 : ℝ) else 0) * ∏ _ : Fin (d - 2 * k), (1 / 2 : ℝ))) =
      (∑ y : Fin k → Bool × Bool, Fu c₁ (y ru) * ∏ r : Fin k, toothWeight η (y r).1 (y r).2) *
        (∑ z : Fin (d - 2 * k) → Bool,
          (if z qv = c₂ then (1 : ℝ) else 0) * ∏ _ : Fin (d - 2 * k), (1 / 2 : ℝ)) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ hterm y z]
  rw [hsum_prod, sum_pi_prod_mul_single (fun p : Bool × Bool ↦ toothWeight η p.1 p.2)
      (sum_toothWeight_prod η) ru (Fu c₁), hFu_sum c₁,
    sum_pi_prod_mul_single (fun _ : Bool ↦ (1 / 2 : ℝ)) (by simp) qv
      (fun b₀ ↦ if b₀ = c₂ then (1 : ℝ) else 0),
    sum_bool_ite_half c₂]
  norm_num

/-- Pairwise marginal of `bipartiteMatchDist d k η a b` on any non-matching pair `{u, v}` is
independent of $\eta$. -/
lemma pairMarginal_bipartiteMatchDist_of_unobserved {d k : ℕ} (hk : 2 * k ≤ d) (η : ℝ)
    (a b : Fin k → Fin d) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ r₁ r₂, a r₁ ≠ b r₂)
    {u v : Fin d} (hunobs : ∀ r : Fin k, ({u, v} : Finset (Fin d)) ≠ {a r, b r})
    (c₁ c₂ : Bool) :
    pairMarginal (bipartiteMatchDist d k η a b) u v c₁ c₂ =
      if u = v then (if c₁ = c₂ then 1 / 2 else 0) else 1 / 4 := by
  classical
  rcases eq_or_ne u v with rfl | huv
  · simp only [↓reduceIte]
    rw [pairMarginal_apply]
    rcases eq_or_ne c₁ c₂ with rfl | hc
    · simp_rw [and_self, ← nodeMarginal_apply]
      rw [nodeMarginal_bipartiteMatchDist hk η a b ha hb hab u c₁, ite_true]
    · rw [ite_eq_right hc]
      exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ hc (h1.symm.trans h2)
  · simp only [huv, ↓reduceIte]
    let e := bipartiteMatchEquiv hk a b ha hb hab
    have hvert_eval : ∀ w : Fin d,
        (∃ (r : Fin k) (F : Bool → (Bool × Bool) → ℝ),
          (a r = w ∨ b r = w) ∧
          (∀ y z, (if (e.symm (y, z)) w = true then (1 : ℝ) else 0) = F true (y r) ∧
            (if (e.symm (y, z)) w = false then (1 : ℝ) else 0) = F false (y r)) ∧
          (∀ c, ∑ p : Bool × Bool, F c p * toothWeight η p.1 p.2 = 1 / 2)) ∨
        (∃ q : Fin (d - 2 * k), ∀ y z, (e.symm (y, z)) w = z q) := fun w ↦ by
      by_cases hwA : ∃ r : Fin k, a r = w
      · obtain ⟨r, rfl⟩ := hwA
        refine Or.inl ⟨r, fun c p ↦ if p.1 = c then 1 else 0, Or.inl rfl, fun y z ↦ ?_, fun c ↦ ?_⟩
        · rw [bipartiteMatchEquiv_symm_a]; exact ⟨rfl, rfl⟩
        · exact sum_prod_bool_fst _ c (sum_toothWeight_right η)
      · by_cases hwB : ∃ r : Fin k, b r = w
        · obtain ⟨r, rfl⟩ := hwB
          refine Or.inl ⟨r, fun c p ↦ if p.2 = c then 1 else 0, Or.inr rfl,
            fun y z ↦ ?_, fun c ↦ ?_⟩
          · rw [bipartiteMatchEquiv_symm_b]; exact ⟨rfl, rfl⟩
          · exact sum_prod_bool_snd _ c (sum_toothWeight_left η)
        · exact Or.inr (bipartiteMatchEquiv_symm_rest hk a b ha hb hab hwA hwB)
    rcases hvert_eval u with ⟨ru, Fu, hur, hFu, hFu_sum⟩ | ⟨qu, hqu⟩ <;>
      rcases hvert_eval v with ⟨rv, Fv, hvr, hFv, hFv_sum⟩ | ⟨qv, hqv⟩
    · have hru_ne : ru ≠ rv := by
        rintro rfl
        rcases hur with rfl | rfl <;> rcases hvr with hvr | hvr
        · exact huv hvr
        · exact hunobs ru (by rw [hvr])
        · exact hunobs ru (by rw [hvr, Finset.pair_comm])
        · exact huv hvr
      rw [pairMarginal_apply, ← e.symm.sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ (y : Fin k → Bool × Bool) (z : Fin (d - 2 * k) → Bool),
          (if (e.symm (y, z)) u = c₁ ∧ (e.symm (y, z)) v = c₂ then
            bipartiteMatchDist d k η a b (e.symm (y, z)) else 0) =
            (Fu c₁ (y ru) * Fv c₂ (y rv) * ∏ r : Fin k, toothWeight η (y r).1 (y r).2) *
              (1 / 2 : ℝ) ^ (d - 2 * k) := fun y z ↦ by
        have hu_ind : (if (e.symm (y, z)) u = c₁ then (1 : ℝ) else 0) = Fu c₁ (y ru) := by
          cases c₁ <;> [exact (hFu y z).2; exact (hFu y z).1]
        have hv_ind : (if (e.symm (y, z)) v = c₂ then (1 : ℝ) else 0) = Fv c₂ (y rv) := by
          cases c₂ <;> [exact (hFv y z).2; exact (hFv y z).1]
        have hsplit : (if (e.symm (y, z)) u = c₁ ∧ (e.symm (y, z)) v = c₂ then
            bipartiteMatchDist d k η a b (e.symm (y, z)) else 0) =
            (if (e.symm (y, z)) u = c₁ ∧ (e.symm (y, z)) v = c₂ then (1 : ℝ) else 0) *
              bipartiteMatchDist d k η a b (e.symm (y, z)) := by
          split_ifs <;> simp
        rw [hsplit, ite_and_boole, hu_ind, hv_ind,
          bipartiteMatchDist_comp_equiv hk η a b ha hb hab y z]
        ring
      rw [Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ hterm y z,
        ← Fintype.sum_mul_sum, sum_prod_half, mul_one]
      rw [sum_pi_prod_mul_pair (fun p : Bool × Bool ↦ toothWeight η p.1 p.2)
        (sum_toothWeight_prod η) hru_ne (Fu c₁) (Fv c₂), hFu_sum c₁, hFv_sum c₂]
      norm_num
    · exact pairMarginal_bipartiteMatchDist_mixed hk η a b ha hb hab ru Fu hFu hFu_sum qv hqv c₁ c₂
    · rw [pairMarginal_comm]
      exact pairMarginal_bipartiteMatchDist_mixed hk η a b ha hb hab rv Fv hFv hFv_sum qu hqu c₂ c₁
    · have hqu_ne : qu ≠ qv := by
        rintro rfl
        let yz := e (fun w ↦ decide (w = u))
        have hu_val : e.symm yz u = true := by
          have h := congrFun (e.symm_apply_apply (fun w ↦ decide (w = u))) u
          change e.symm yz u = decide (u = u) at h
          simpa using h
        have hv_val : e.symm yz v = false := by
          have h := congrFun (e.symm_apply_apply (fun w ↦ decide (w = u))) v
          change e.symm yz v = decide (v = u) at h
          simpa [huv.symm] using h
        rw [hqu yz.1 yz.2] at hu_val
        rw [hqv yz.1 yz.2] at hv_val
        exact absurd (hu_val.symm.trans hv_val) (by decide)
      rw [pairMarginal_apply, ← e.symm.sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ (y : Fin k → Bool × Bool) (z : Fin (d - 2 * k) → Bool),
          (if (e.symm (y, z)) u = c₁ ∧ (e.symm (y, z)) v = c₂ then
            bipartiteMatchDist d k η a b (e.symm (y, z)) else 0) =
            (∏ r : Fin k, toothWeight η (y r).1 (y r).2) *
              (((if z qu = c₁ then (1 : ℝ) else 0) * (if z qv = c₂ then (1 : ℝ) else 0)) *
                (1 / 2 : ℝ) ^ (d - 2 * k)) := fun y z ↦ by
        rw [bipartiteMatchDist_comp_equiv hk η a b ha hb hab y z, hqu, hqv, ← ite_and_boole]
        exact ite_mul_right _ _ _
      have hhalf_eq : (1 / 2 : ℝ) ^ (d - 2 * k) = ∏ _ : Fin (d - 2 * k), (1 / 2 : ℝ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦
        (hterm y z).trans (by rw [hhalf_eq]), ← Fintype.sum_mul_sum, sum_prod_toothWeight, one_mul]
      rw [sum_pi_prod_mul_pair (fun _ : Bool ↦ (1 / 2 : ℝ)) (by simp) hqu_ne
          (fun b₀ ↦ if b₀ = c₁ then (1 : ℝ) else 0) (fun b₀ ↦ if b₀ = c₂ then (1 : ℝ) else 0),
        sum_bool_ite_half c₁, sum_bool_ite_half c₂]
      norm_num

lemma isProbDist_pairMarginal {d : ℕ} {p : (Fin d → Bool) → ℝ} (hp : IsProbDist p)
    (u v : Fin d) : IsProbDist (fun z : Bool × Bool ↦ pairMarginal p u v z.1 z.2) := by
  refine isProbDist_iff.mpr ⟨fun z ↦ ?_, ?_⟩
  · rw [pairMarginal_apply]
    refine Finset.sum_nonneg fun x _ ↦ ?_
    by_cases h : x u = z.1 ∧ x v = z.2 <;> simp [h, hp.nonneg x]
  · rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Bool,
        (∑ b : Bool, pairMarginal p u v a b) = nodeMarginal p u a :=
      sum_pairMarginal_right p u v
    simp_rw [hinner]
    exact (sum_nodeMarginal p u).trans hp.sum_eq_one

/-- Pairwise marginal probability mass function of `(X_u, X_v)` under `p : (Fin d → Bool) → ℝ`. -/
def pairMarginalPMF {d : ℕ} {p : (Fin d → Bool) → ℝ} (hp : IsProbDist p)
    (u v : Fin d) : PMF (Bool × Bool) :=
  (isProbDist_pairMarginal hp u v).toPMF

/-- Pointwise evaluation of `pairMarginalPMF`. -/
@[simp, grind =]
lemma pairMarginalPMF_apply {d : ℕ} {p : (Fin d → Bool) → ℝ} (hp : IsProbDist p)
    (u v : Fin d) (z : Bool × Bool) :
    (pairMarginalPMF hp u v z).toReal = pairMarginal p u v z.1 z.2 := by
  rw [pairMarginalPMF, IsProbDist.toPMF_apply]
  refine ENNReal.toReal_ofReal ?_
  rw [pairMarginal_apply]
  exact Finset.sum_nonneg fun x _ ↦ by by_cases h : x u = z.1 ∧ x v = z.2 <;> simp [h, hp.nonneg x]

/-- Designated root vertex of `matchingTree d k hd a b`. -/
def matchingRoot (d k : ℕ) (hd : 1 ≤ d) (a : Fin k → Fin d) : Fin d :=
  match k, a with
  | 0, _ => ⟨0, hd⟩
  | _ + 1, a => a ⟨0, Nat.zero_lt_succ _⟩

private lemma matchingRoot_ne_b {d k : ℕ} (hd : 1 ≤ d) (a b : Fin k → Fin d)
    (hab : ∀ r₁ r₂, a r₁ ≠ b r₂) (r : Fin k) : b r ≠ matchingRoot d k hd a := by
  cases k with
  | zero => exact r.elim0
  | succ _ => exact (hab ⟨0, Nat.zero_lt_succ _⟩ r).symm

/-- Parent map of `matchingTree d k hd a b`. -/
def matchingParent (d k : ℕ) (hd : 1 ≤ d) (a b : Fin k → Fin d) (v : Fin d) : Fin d :=
  if hvB : ∃ r : Fin k, b r = v then a (Classical.choose hvB) else matchingRoot d k hd a

/-- Depth function of `matchingTree d k hd a b`. -/
def matchingDepth (d k : ℕ) (hd : 1 ≤ d) (a b : Fin k → Fin d) (v : Fin d) : ℕ :=
  if v = matchingRoot d k hd a then 0
  else if ∃ r : Fin k, a r = v then 1
  else if hvB : ∃ r : Fin k, b r = v then
    if a (Classical.choose hvB) = matchingRoot d k hd a then 1 else 2
  else 1

lemma matchingDepth_zero_iff (d k : ℕ) (hd : 1 ≤ d) (a b : Fin k → Fin d) (v : Fin d) :
    matchingDepth d k hd a b v = 0 ↔ v = matchingRoot d k hd a := by
  constructor
  · intro h
    by_contra hne
    dsimp [matchingDepth] at h
    rw [ite_eq_right hne] at h
    split_ifs at h
  · rintro rfl
    simp [matchingDepth]

lemma matchingDepth_step (d k : ℕ) (hd : 1 ≤ d) (a b : Fin k → Fin d)
    (_hb : Function.Injective b) (hab : ∀ r₁ r₂, a r₁ ≠ b r₂)
    (v : Fin d) (hv : v ≠ matchingRoot d k hd a) :
    matchingDepth d k hd a b (matchingParent d k hd a b v) + 1 =
      matchingDepth d k hd a b v := by
  dsimp [matchingParent]
  split_ifs with hvB
  · set r₀ := Classical.choose hvB
    have hv_eq : b r₀ = v := Classical.choose_spec hvB
    have hv_not_a : ¬ ∃ r : Fin k, a r = v := fun ⟨r, hr⟩ ↦ hab r r₀ (hr.trans hv_eq.symm)
    by_cases har : a r₀ = matchingRoot d k hd a
    · have hdp : matchingDepth d k hd a b (a r₀) = 0 :=
        (matchingDepth_zero_iff d k hd a b _).mpr har
      have hdv : matchingDepth d k hd a b v = 1 := by
        dsimp [matchingDepth]
        rw [ite_eq_right hv, ite_eq_right hv_not_a, dite_eq_left hvB, ite_eq_left har]
      omega
    · have hdp : matchingDepth d k hd a b (a r₀) = 1 := by
        dsimp [matchingDepth]
        rw [ite_eq_right har, ite_eq_left ⟨r₀, rfl⟩]
      have hdv : matchingDepth d k hd a b v = 2 := by
        dsimp [matchingDepth]
        rw [ite_eq_right hv, ite_eq_right hv_not_a, dite_eq_left hvB, ite_eq_right har]
      omega
  · have hdr : matchingDepth d k hd a b (matchingRoot d k hd a) = 0 :=
      (matchingDepth_zero_iff d k hd a b _).mpr rfl
    have hdv : matchingDepth d k hd a b v = 1 := by
      dsimp [matchingDepth]
      rw [ite_eq_right hv]
      split_ifs
      · rfl
      · rfl
    omega

/-- Rooted tree on `Fin d` spanning a disjoint matching `(a r, b r)` (`r : Fin k`): every `b r`
is a child of `a r`, and every remaining non-root vertex attaches directly to the root. -/
def matchingTree (d k : ℕ) (hd : 1 ≤ d) (a b : Fin k → Fin d)
    (hb : Function.Injective b) (hab : ∀ r₁ r₂, a r₁ ≠ b r₂) : SimpleGraph (Fin d) :=
  parentTree (matchingRoot d k hd a) (matchingParent d k hd a b)
    (matchingDepth d k hd a b) (matchingDepth_step d k hd a b hb hab)

/-- `matchingTree d k hd a b hb hab` is a tree on `Fin d`. -/
theorem isTree_matchingTree (d k : ℕ) (hd : 1 ≤ d) (a b : Fin k → Fin d)
    (hb : Function.Injective b) (hab : ∀ r₁ r₂, a r₁ ≠ b r₂) :
    (matchingTree d k hd a b hb hab).IsTree :=
  isTree_parentTree _ _ _ (matchingDepth_zero_iff d k hd a b)
    (matchingDepth_step d k hd a b hb hab)

/-- The planted bipartite-matching distribution `bipartiteMatchDist d k η a b` is tree-structured
on `matchingTree d k hd a b hb hab` for all $d \ge 1$, $2k \le d$, and $\eta \in [-1/2, 1/2]$. -/
theorem isTreeStructured_bipartiteMatchDist {d k : ℕ} (hd : 1 ≤ d) (hk : 2 * k ≤ d)
    {η : ℝ} (hη : η ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (a b : Fin k → Fin d)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ r₁ r₂, a r₁ ≠ b r₂) :
    IsTreeStructured (bipartiteMatchDist d k η a b)
      (matchingTree d k hd a b hb hab) (isTree_matchingTree d k hd a b hb hab)
      (matchingRoot d k hd a) := by
  classical
  let root := matchingRoot d k hd a
  let T := matchingTree d k hd a b hb hab
  have hT : T.IsTree := isTree_matchingTree d k hd a b hb hab
  let p := bipartiteMatchDist d k η a b
  have hp : IsProbDist p := isProbDist_bipartiteMatchDist hk hη a b ha hb hab
  refine ⟨hp, fun x ↦ ?_⟩
  have hmarg : ∀ u : Fin d, nodeMarginal p u (x u) = 1 / 2 :=
    fun u ↦ nodeMarginal_bipartiteMatchDist hk η a b ha hb hab u (x u)
  rw [hmarg root]
  let f : Fin d → ℝ := fun v ↦
    if nodeMarginal p (hT.treeParent root v) (x (hT.treeParent root v)) = 0 then 0
    else pairMarginal p v (hT.treeParent root v) (x v) (x (hT.treeParent root v)) /
      nodeMarginal p (hT.treeParent root v) (x (hT.treeParent root v))
  have hf_val : ∀ v ∈ Finset.univ.erase root,
      f v = 2 * pairMarginal p v (matchingParent d k hd a b v)
        (x v) (x (matchingParent d k hd a b v)) := fun v hv ↦ by
    have hvr : v ≠ root := (Finset.mem_erase.mp hv).1
    have hpar : hT.treeParent root v = matchingParent d k hd a b v :=
      treeParent_parentTree _ _ _ (matchingDepth_zero_iff d k hd a b)
        (matchingDepth_step d k hd a b hb hab) hT hvr
    dsimp [f]
    rw [hpar, hmarg (matchingParent d k hd a b v), ite_eq_right (by norm_num)]
    ring
  let B : Finset (Fin d) := Finset.univ.image b
  have hB_sub : B ⊆ Finset.univ.erase root := fun v hv ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_erase.mpr ⟨matchingRoot_ne_b hd a b hab r, Finset.mem_univ _⟩
  have hprod_split : (∏ v ∈ Finset.univ.erase root, f v) =
      (∏ v ∈ (Finset.univ.erase root) \ B, f v) * (∏ v ∈ B, f v) :=
    (Finset.prod_sdiff hB_sub).symm
  have hB_prod : (∏ v ∈ B, f v) =
      (2 : ℝ) ^ k * ∏ r : Fin k, toothWeight η (x (a r)) (x (b r)) := by
    rw [Finset.prod_image (fun r₁ _ r₂ _ h ↦ hb h)]
    have hterm : ∀ r : Fin k, f (b r) = 2 * toothWeight η (x (a r)) (x (b r)) := fun r ↦ by
      rw [hf_val (b r) (hB_sub (Finset.mem_image_of_mem b (Finset.mem_univ r)))]
      have hpar_b : matchingParent d k hd a b (b r) = a r := by
        have hex : ∃ r' : Fin k, b r' = b r := ⟨r, rfl⟩
        dsimp [matchingParent]
        rw [dite_eq_left hex, hb (Classical.choose_spec hex)]
      rw [hpar_b, pairMarginal_comm, pairMarginal_bipartiteMatchDist_edge hk η a b ha hb hab r]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hU_prod : (∏ v ∈ (Finset.univ.erase root) \ B, f v) = (1 / 2 : ℝ) ^ (d - 1 - k) := by
    have hU_term : ∀ v ∈ (Finset.univ.erase root) \ B, f v = 1 / 2 := fun v hv ↦ by
      have hv1 := Finset.mem_sdiff.mp hv
      have hvr : v ≠ root := (Finset.mem_erase.mp hv1.1).1
      have hv_not_B : ¬ ∃ r : Fin k, b r = v := fun ⟨r, hr⟩ ↦
        hv1.2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
      have hpar_u : matchingParent d k hd a b v = root := by
        dsimp [matchingParent]
        rw [dite_eq_right hv_not_B]
      have hunobs : ∀ r : Fin k, ({v, root} : Finset (Fin d)) ≠ {a r, b r} := fun r hset ↦ by
        have hmem : b r ∈ ({v, root} : Finset (Fin d)) := by
          rw [hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rcases Finset.mem_insert.mp hmem with hbv | hbr
        · exact hv_not_B ⟨r, hbv⟩
        · exact matchingRoot_ne_b hd a b hab r (Finset.mem_singleton.mp hbr)
      rw [hf_val v hv1.1, hpar_u,
        pairMarginal_bipartiteMatchDist_of_unobserved hk η a b ha hb hab hunobs, ite_eq_right hvr]
      norm_num
    rw [Finset.prod_congr rfl hU_term, Finset.prod_const,
      Finset.card_sdiff_of_subset hB_sub, Finset.card_erase_of_mem (Finset.mem_univ root),
      Finset.card_image_of_injective _ hb, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
  change bipartiteMatchDist d k η a b x = (1 / 2 : ℝ) * ∏ v ∈ Finset.univ.erase root, f v
  rw [hprod_split, hB_prod, hU_prod]
  dsimp [bipartiteMatchDist]
  have hp1 : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (d - 1 - k) = (1 / 2 : ℝ) ^ (d - k) := by
    rw [← pow_succ']
    congr 1
    omega
  have hp2 : (1 / 2 : ℝ) ^ (d - k) * (2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (d - 2 * k) := by
    have hsplit : d - k = (d - 2 * k) + k := by omega
    rw [hsplit, pow_add, mul_assoc, ← mul_pow]
    norm_num
  calc (∏ r : Fin k, toothWeight η (x (a r)) (x (b r))) * (1 / 2 : ℝ) ^ (d - 2 * k)
      = (∏ r : Fin k, toothWeight η (x (a r)) (x (b r))) *
          ((1 / 2 : ℝ) ^ (d - k) * (2 : ℝ) ^ k) := by rw [hp2]
    _ = ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (d - 1 - k)) *
          ((2 : ℝ) ^ k * ∏ r : Fin k, toothWeight η (x (a r)) (x (b r))) := by rw [hp1]; ring
    _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (d - 1 - k) *
          ((2 : ℝ) ^ k * ∏ r : Fin k, toothWeight η (x (a r)) (x (b r)))) := by ring

end RootedParentAndMatchingTrees

end Papers.arxiv_2305_07751
end
