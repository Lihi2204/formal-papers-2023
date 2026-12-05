module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Emek, Yuval Gil, Maciej Pacut, Stefan
   Schmid, "Online Algorithms with Randomly Infused Advice", arXiv:2302.05366,
   https://arxiv.org/abs/2302.05366. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05366.SetCoverDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 1): Supermartingale Feasibility & Monte Carlo `RandSC` + `O_{boost}`

This module proves the probabilistic feasibility and Monte Carlo expected-size guarantees for
`RandSC` and `RandSC + O_{boost}` from Section 5 (`sec:set-cover`, `main.tex:780-812`) of
`arXiv:2302.05366`:

- **Supermartingale feasibility (`randSC_infeasible_prob_le`, `card_mul_exp_neg_log_eq_rpow`)**:
  for any `c ≥ 0` and any `0 ≤ α ≤ 1`, `RandSC` with `O_{boost}` fails to produce a feasible cover
  with probability at most `n * exp(-(c * log n))` (`= n^(1 - c)` for `n ≥ 1`).
- **One-step expectation & `A*`-drop lemmas** (`one_step_mix_elemPhi_le`,
  `one_step_mix_card_sdiff_le`, `one_step_mix_card_sdiff_le_two`, `one_step_mix_opt_sdiff_drop`),
  reused by the Las Vegas completion analysis in `Papers.arxiv_2302_05366.SetCover`.
- **Monte Carlo guarantees (`randSC_monteCarlo_guarantees` for `lemma:rand-sc`, and
  `randSC_ria_monteCarlo_guarantees` for `theorem:randsc`)**.
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2302_05366

/-! ### `PMF`, `ENNReal`, and set-cover helper lemmas -/

section SetCoverHelpers

/-- `PMF.pure` expectation identity. -/
theorem tsum_pure_mul_sc {α : Type} (a : α) (f : α → ℝ≥0∞) :
    (∑' x, PMF.pure a x * f x) = f a := by
  rw [tsum_eq_single a (fun b hb => by simp [PMF.pure_apply, hb])]
  simp [PMF.pure_apply]

/-- `PMF.bind` expectation tower identity. -/
theorem tsum_bind_mul_sc {α β : Type} (μ : PMF α) (k : α → PMF β) (f : β → ℝ≥0∞) :
    (∑' b, (μ.bind k) b * f b) = ∑' a, μ a * ∑' b, k a b * f b := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [tsum_comm]
  simp only [ENNReal.tsum_mul_left]

/-- `PMF.map` expectation identity. -/
theorem tsum_map_mul_sc {α β : Type} (μ : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    (∑' b, (μ.map g) b * f b) = ∑' a, μ a * f (g a) := by
  rw [PMF.map, tsum_bind_mul_sc]
  refine tsum_congr fun a => ?_
  dsimp only [Function.comp_apply]
  rw [tsum_pure_mul_sc]

/-- `mixPMF` commutes with `PMF.map`. -/
theorem mixPMF_map_sc {α β : Type} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ ν : PMF α) (g : α → β) :
    mixPMF p hp0 hp1 (μ.map g) (ν.map g) = (mixPMF p hp0 hp1 μ ν).map g := by
  ext b
  simp only [mixPMF_apply, PMF.map_apply, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_congr fun a => ?_
  split_ifs <;> ring

private theorem tsum_pmf_mul_const_sc {α : Type} (μ : PMF α) (c : ℝ≥0∞) :
    (∑' a, μ a * c) = c := by
  rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

/-- Support-restricted expectation monotonicity under any `PMF`. -/
theorem tsum_pmf_le_of_le {α : Type} (μ : PMF α) {f g : α → ℝ≥0∞}
    (h : ∀ a ∈ μ.support, f a ≤ g a) :
    (∑' a, μ a * f a) ≤ ∑' a, μ a * g a := by
  refine tsum_le_tsum fun a => ?_
  by_cases ha : μ a = 0
  · simp [ha]
  · exact mul_le_mul_right (h a ((PMF.mem_support_iff μ a).mpr ha)) (μ a)

/-- Interchange of `tsum` and finite `Finset.sum` in `ℝ≥0∞`. -/
theorem tsum_finset_sum_ennreal {α ι : Type} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑' a, ∑ i ∈ s, f i a) = ∑ i ∈ s, ∑' a, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    rw [tsum_add, ih]

private theorem prod_le_one_ennreal {ι : Type} (s : Finset ι) (f : ι → ℝ≥0∞)
    (h : ∀ i ∈ s, f i ≤ 1) : (∏ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    calc f x * ∏ i ∈ s, f i ≤ 1 * 1 :=
          mul_le_mul' (h x (Finset.mem_insert_self x s))
            (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
      _ = 1 := one_mul 1

/-- `Real.log (n : ℝ)` is non-negative for every natural number `n`. -/
theorem log_natCast_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  cases n with
  | zero => simp
  | succ m => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos m)

/-- Coverage is monotone under taking supersets of the selected cover. -/
theorem isCovered_mono {U I : Type} {inst : SetCoverInstance U I}
    {C₁ C₂ : Finset I} (hsub : C₁ ⊆ C₂) {e : U} (h : inst.IsCovered C₁ e) :
    inst.IsCovered C₂ e := by
  obtain ⟨i, hiC, hie⟩ := h
  exact ⟨i, hsub hiC, hie⟩

private theorem not_isCovered_union_iff_disjoint {U I : Type} [Fintype I] [DecidableEq U]
    [DecidableEq I] (inst : SetCoverInstance U I) {C A : Finset I} {e' : U}
    (hncov : ¬ inst.IsCovered C e') :
    ¬ inst.IsCovered (C ∪ A) e' ↔ Disjoint A (inst.coveringSets e') := by
  constructor
  · intro h
    rw [Finset.disjoint_left]
    intro i hiA hiF
    exact h ⟨i, Finset.mem_union_right C hiA, (Finset.mem_filter.mp hiF).2⟩
  · intro hd ⟨i, hiCA, hie'⟩
    rcases Finset.mem_union.mp hiCA with hiC | hiA
    · exact hncov ⟨i, hiC, hie'⟩
    · exact Finset.disjoint_left.mp hd hiA (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hie'⟩)

/-- Subadditivity of `|(· \ Astar)|` under union. -/
theorem card_sdiff_union_le {I : Type} [DecidableEq I] {C A Astar : Finset I} :
    ((C ∪ A) \ Astar).card ≤ (C \ Astar).card + (A \ Astar).card := by
  have hsub : (C ∪ A) \ Astar ⊆ (C \ Astar) ∪ (A \ Astar) := by
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨hCA, hA⟩
    rcases Finset.mem_union.mp hCA with hC | hA'
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hC, hA⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hA', hA⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Splitting `|C|` into `|Astar|` plus `|C \ Astar|`. -/
theorem card_boughtCover_le_opt_add_sdiff {I : Type} [DecidableEq I]
    (C Astar : Finset I) :
    (C.card : ℝ≥0∞) ≤ (Astar.card : ℝ≥0∞) + ((C \ Astar).card : ℝ≥0∞) := by
  have hsub : C ⊆ Astar ∪ (C \ Astar) := fun i hi => by
    by_cases h : i ∈ Astar
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, h⟩)
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private theorem replayFracGo_mono_and_covered {U I : Type} [Fintype I] [DecidableEq U]
    [DecidableEq I] (inst : SetCoverInstance U I) :
    ∀ (l₁ : List U) (l₂ : List (Finset I)) (C : Finset I) (x : I → ℝ),
      l₂.length = l₁.length → (∀ i, 0 ≤ x i) →
      (∀ i, 0 ≤ replayFracGo inst C x l₁ l₂ i) ∧
      (∀ i, x i ≤ replayFracGo inst C x l₁ l₂ i) ∧
      (∀ e' ∈ l₁, inst.IsCovered (C ∪ boughtCover l₂) e' ∨
        1 ≤ ∑ i ∈ inst.coveringSets e', replayFracGo inst C x l₁ l₂ i) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ C x hlen hx
    cases l₂ with
    | nil => exact ⟨hx, fun _ => le_rfl, fun _ h => by simp at h⟩
    | cons _ _ => simp at hlen
  | cons e es ih =>
    intro l₂ C x hlen hx
    cases l₂ with
    | nil => simp at hlen
    | cons A as =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [replayFracGo_cons]
      set x' : I → ℝ := if inst.IsCovered C e then x else fracStep inst x e
      have hx'nn : ∀ i, 0 ≤ x' i := fun i => by
        dsimp only [x']; split_ifs
        · exact hx i
        · exact (fracStep_nonneg_and_le inst hx e i).1
      have hxx' : ∀ i, x i ≤ x' i := fun i => by
        dsimp only [x']; split_ifs
        · exact le_rfl
        · exact (fracStep_nonneg_and_le inst hx e i).2
      obtain ⟨hnn, hmono, hcov⟩ := ih as (C ∪ A) x' hlen hx'nn
      have hun : (C ∪ A) ∪ boughtCover as = C ∪ boughtCover (A :: as) := by
        change (C ∪ A) ∪ boughtCover as = C ∪ (A ∪ boughtCover as)
        exact Finset.union_assoc C A _
      refine ⟨hnn, fun i => (hxx' i).trans (hmono i), fun e' he' => ?_⟩
      rcases List.mem_cons.mp he' with rfl | hes
      · by_cases hc : inst.IsCovered C e'
        · exact Or.inl (isCovered_mono Finset.subset_union_left hc)
        · right
          have hx'eq : x' = fracStep inst x e' := by simp [x', hc]
          have h1 : 1 ≤ ∑ i ∈ inst.coveringSets e', x' i := by
            rw [hx'eq]; exact one_le_sum_fracStep inst hx e'
          exact h1.trans (Finset.sum_le_sum fun i _ => hmono i)
      · rw [← hun]; exact hcov e' hes

/-- Every arrived element in `σ` is either covered integrally or fractionally covered by
`replayFrac`. -/
theorem replayFrac_covered_or_frac_ge_one {U I : Type} [Fintype I] [DecidableEq U]
    [DecidableEq I] (inst : SetCoverInstance U I) (σ : List U) (ans : List (Finset I))
    (hlen : ans.length = σ.length) {e' : U} (he' : e' ∈ σ) :
    inst.IsCovered (boughtCover ans) e' ∨
      1 ≤ ∑ i ∈ inst.coveringSets e', replayFrac inst σ ans i := by
  rw [replayFrac_eq_replayFracGo]
  simpa using
    (replayFracGo_mono_and_covered inst σ ans ∅ (fun _ => 0) hlen (fun _ => le_rfl)).2.2 e' he'

/-- `replayFrac` is always coordinate-wise non-negative. -/
theorem replayFrac_nonneg {U I : Type} [Fintype I] [DecidableEq U] [DecidableEq I]
    (inst : SetCoverInstance U I) (pastReqs : List U) (pastAns : List (Finset I))
    (hlen : pastAns.length = pastReqs.length) (i : I) :
    0 ≤ replayFrac inst pastReqs pastAns i :=
  (replayFracGo_mono_and_covered inst pastReqs pastAns ∅ (fun _ => 0) hlen (fun _ => le_rfl)).1 i

/-- Combines a `log d` bound (valid for all `0 ≤ α ≤ 1`) and a `1 / α` bound (valid for `0 < α`)
into a `min` bound safely across `α = 0` and `s = 0`. -/
theorem min_scale_alpha_bound {X K₁ S A B : ℝ≥0∞} {α s : ℝ}
    (hs : 0 ≤ s) (hα0 : 0 ≤ α) (hS : S = ENNReal.ofReal s)
    (hK1_zero : s = 0 → K₁ = 0)
    (hlog : X ≤ K₁ * A + B)
    (halpha : 0 < α → X ≤ (S / ENNReal.ofReal α) * A + B) :
    X ≤ min K₁ (S / ENNReal.ofReal α) * A + B := by
  rcases eq_or_lt_of_le hα0 with rfl | hαpos
  · by_cases hs0 : s = 0
    · have hK0 := hK1_zero hs0
      rw [hK0, min_eq_left zero_le]
      rwa [hK0] at hlog
    · have hS0 : S ≠ 0 := by
        rw [hS]
        have hpos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        simp [ENNReal.ofReal_eq_zero, not_le.mpr hpos]
      have hdiv : S / ENNReal.ofReal 0 = ⊤ := by simp [ENNReal.div_zero hS0]
      rw [hdiv, min_eq_left le_top]
      exact hlog
  · rcases le_total K₁ (S / ENNReal.ofReal α) with hle | hle
    · rw [min_eq_left hle]; exact hlog
    · rw [min_eq_right hle]; exact halpha hαpos

end SetCoverHelpers

/-! ### Supermartingale potential & probabilistic feasibility -/

section MonteCarloAnalysis

variable {U I : Type} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]

/-- Per-element exponential supermartingale potential
`Φ_{e'}(C, x) = 0` if `e'` is covered by `C`, else `exp(c * log |U| * ∑_{i ∈ F(e')} x_i)`. -/
@[expose]
noncomputable def elemPhi (inst : SetCoverInstance U I) (c : ℝ)
    (C : Finset I) (x : I → ℝ) (e' : U) : ℝ≥0∞ :=
  if inst.IsCovered C e' then 0
  else ENNReal.ofReal (Real.exp (c * Real.log (Fintype.card U) *
    ∑ i ∈ inst.coveringSets e', x i))

omit [DecidableEq I] in
/-- `elemPhi` vanishes on already-covered elements. -/
theorem elemPhi_of_covered (inst : SetCoverInstance U I) (c : ℝ)
    {C : Finset I} {x : I → ℝ} {e' : U} (hcov : inst.IsCovered C e') :
    elemPhi inst c C x e' = 0 := by
  simp [elemPhi, hcov]

omit [DecidableEq I] in
/-- On uncovered elements, `elemPhi` evaluates to `exp(c * log |U| * ∑_{i ∈ F(e')} x_i)`. -/
theorem elemPhi_of_not_covered (inst : SetCoverInstance U I) (c : ℝ)
    {C : Finset I} {x : I → ℝ} {e' : U} (hncov : ¬ inst.IsCovered C e') :
    elemPhi inst c C x e' =
      ENNReal.ofReal (Real.exp (c * Real.log (Fintype.card U) *
        ∑ i ∈ inst.coveringSets e', x i)) := by
  simp [elemPhi, hncov]

omit [DecidableEq I] in
/-- Initially (`C = ∅`, `x = 0`), `elemPhi` equals `1`. -/
theorem elemPhi_empty_zero (inst : SetCoverInstance U I) (c : ℝ) (e' : U) :
    elemPhi inst c ∅ (fun _ => 0) e' = 1 := by
  rw [elemPhi_of_not_covered inst c (inst.not_isCovered_empty e')]
  simp

omit [DecidableEq I] in
/-- `elemPhi` is anti-monotone in the integral cover `C`. -/
theorem elemPhi_mono_cover (inst : SetCoverInstance U I) (c : ℝ)
    {C₁ C₂ : Finset I} (hsub : C₁ ⊆ C₂) (x : I → ℝ) (e' : U) :
    elemPhi inst c C₂ x e' ≤ elemPhi inst c C₁ x e' := by
  classical
  unfold elemPhi
  by_cases h1 : inst.IsCovered C₁ e'
  · simp [h1, isCovered_mono hsub h1]
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact zero_le
    · exact le_rfl

private theorem one_step_indepSelect_elemPhi_le (inst : SetCoverInstance U I)
    {c : ℝ} (hc : 0 ≤ c) (C : Finset I) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    (e e' : U) (hlt : (∑ i ∈ inst.coveringSets e, x i) < 1)
    (p : I → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hp_ge : ∀ i ∈ inst.coveringSets e, randSCProb inst c x e i ≤ p i) :
    (∑' A, indepSelectPMF (inst.coveringSets e) p hp0 hp1 A *
      elemPhi inst c (C ∪ A) (fracStep inst x e) e') ≤ elemPhi inst c C x e' := by
  classical
  by_cases hcov' : inst.IsCovered C e'
  · have hzero : ∀ A, elemPhi inst c (C ∪ A) (fracStep inst x e) e' = 0 := fun A => by
      simp [elemPhi, isCovered_mono Finset.subset_union_left hcov']
    simp [hzero]
  · set scale : ℝ := c * Real.log (Fintype.card U)
    have hscale : 0 ≤ scale := mul_nonneg hc (log_natCast_nonneg (Fintype.card U))
    set x' : I → ℝ := fracStep inst x e
    set Δ : I → ℝ := fun i => x i + 1 / ((inst.coveringSets e).card : ℝ)
    have hΔ_nn : ∀ i, 0 ≤ Δ i := fun i => add_nonneg (hx i) (by positivity)
    have hsum_x' : (∑ i ∈ inst.coveringSets e', x' i) =
        (∑ i ∈ inst.coveringSets e', x i) +
          ∑ i ∈ inst.coveringSets e ∩ inst.coveringSets e', Δ i := by
      have hx'_diff : ∀ i, x' i = x i + if i ∈ inst.coveringSets e then Δ i else 0 := fun i => by
        have hsub := fracStep_sub_of_lt_one inst hlt i
        dsimp only [x', Δ]
        linarith
      calc (∑ i ∈ inst.coveringSets e', x' i)
          = ∑ i ∈ inst.coveringSets e', (x i + if i ∈ inst.coveringSets e then Δ i else 0) :=
            Finset.sum_congr rfl fun i _ => hx'_diff i
        _ = (∑ i ∈ inst.coveringSets e', x i) +
              ∑ i ∈ inst.coveringSets e', if i ∈ inst.coveringSets e then Δ i else 0 :=
            Finset.sum_add_distrib
        _ = (∑ i ∈ inst.coveringSets e', x i) +
              ∑ i ∈ inst.coveringSets e ∩ inst.coveringSets e', Δ i := by
            congr 1; rw [Finset.sum_ite_mem, Finset.inter_comm]
    have hexp_split : ENNReal.ofReal (Real.exp (scale * ∑ i ∈ inst.coveringSets e', x' i)) =
        ENNReal.ofReal (Real.exp (scale * ∑ i ∈ inst.coveringSets e', x i)) *
          ∏ i ∈ inst.coveringSets e ∩ inst.coveringSets e',
            ENNReal.ofReal (Real.exp (scale * Δ i)) := by
      rw [hsum_x', mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
    have hphi_eq : ∀ A, elemPhi inst c (C ∪ A) x' e' =
        (if Disjoint A (inst.coveringSets e') then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (Real.exp (scale * ∑ i ∈ inst.coveringSets e', x' i)) := by
      intro A
      unfold elemPhi
      have hiff := not_isCovered_union_iff_disjoint inst hcov' (A := A)
      by_cases hd : Disjoint A (inst.coveringSets e')
      · simp [hiff.mpr hd, hd, scale]
      · have hc' : inst.IsCovered (C ∪ A) e' := by by_contra hnc; exact hd (hiff.mp hnc)
        simp [hc', hd]
    calc (∑' A, indepSelectPMF (inst.coveringSets e) p hp0 hp1 A *
            elemPhi inst c (C ∪ A) x' e')
        = ∑' A, (indepSelectPMF (inst.coveringSets e) p hp0 hp1 A *
            if Disjoint A (inst.coveringSets e') then (1 : ℝ≥0∞) else 0) *
            ENNReal.ofReal (Real.exp (scale * ∑ i ∈ inst.coveringSets e', x' i)) :=
          tsum_congr fun A => by rw [hphi_eq A, ← mul_assoc]
      _ = (∑' A, indepSelectPMF (inst.coveringSets e) p hp0 hp1 A *
            if Disjoint A (inst.coveringSets e') then (1 : ℝ≥0∞) else 0) *
            ENNReal.ofReal (Real.exp (scale * ∑ i ∈ inst.coveringSets e', x' i)) :=
          ENNReal.tsum_mul_right
      _ = (∏ i ∈ inst.coveringSets e ∩ inst.coveringSets e', ENNReal.ofReal (1 - p i)) *
            (ENNReal.ofReal (Real.exp (scale * ∑ i ∈ inst.coveringSets e', x i)) *
              ∏ i ∈ inst.coveringSets e ∩ inst.coveringSets e',
                ENNReal.ofReal (Real.exp (scale * Δ i))) := by
          rw [tsum_indepSelectPMF_disjoint, hexp_split]
      _ = ENNReal.ofReal (Real.exp (scale * ∑ i ∈ inst.coveringSets e', x i)) *
            ∏ i ∈ inst.coveringSets e ∩ inst.coveringSets e',
              (ENNReal.ofReal (1 - p i) * ENNReal.ofReal (Real.exp (scale * Δ i))) := by
          rw [mul_left_comm, ← Finset.prod_mul_distrib]
      _ ≤ ENNReal.ofReal (Real.exp (scale * ∑ i ∈ inst.coveringSets e', x i)) * 1 := by
          refine mul_le_mul_right (prod_le_one_ennreal _ _ fun i hi => ?_) _
          have hp_le := hp_ge i (Finset.mem_inter.mp hi).1
          have hterm : (1 - p i) * Real.exp (scale * Δ i) ≤ 1 := by
            have hsd_nn : 0 ≤ scale * Δ i := mul_nonneg hscale (hΔ_nn i)
            by_cases h1 : 1 ≤ scale * Δ i
            · have hr1 : randSCProb inst c x e i = 1 := by
                change min 1 (max 0 (scale * Δ i)) = 1
                rw [max_eq_right hsd_nn, min_eq_left h1]
              have hpi1 : p i = 1 := le_antisymm (hp1 i) (hr1 ▸ hp_le)
              simp [hpi1]
            · push Not at h1
              have hreq : randSCProb inst c x e i = scale * Δ i := by
                change min 1 (max 0 (scale * Δ i)) = scale * Δ i
                rw [max_eq_right hsd_nn, min_eq_right h1.le]
              have h1mp : 1 - p i ≤ Real.exp (-(scale * Δ i)) := by
                have hexp := Real.add_one_le_exp (-(scale * Δ i))
                linarith [hreq ▸ hp_le]
              calc (1 - p i) * Real.exp (scale * Δ i)
                  ≤ Real.exp (-(scale * Δ i)) * Real.exp (scale * Δ i) :=
                    mul_le_mul_of_nonneg_right h1mp (Real.exp_pos _).le
                _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          rw [← ENNReal.ofReal_mul (sub_nonneg.mpr (hp1 i))]
          exact (ENNReal.ofReal_le_ofReal hterm).trans (by simp)
      _ = elemPhi inst c C x e' := by rw [mul_one]; simp [elemPhi, hcov', scale]

/-- One-step supermartingale inequality for `elemPhi` under the `α`-mixture of `O_{boost}` and
`RandSC`. -/
theorem one_step_mix_elemPhi_le (inst : SetCoverInstance U I)
    {c : ℝ} (hc : 0 ≤ c) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (pastReqs : List U) (e : U) (futReqs : List U) (pastAns : List (Finset I))
    (hlen : pastAns.length = pastReqs.length) (e' : U) :
    (∑' A, mixPMF α hα0 hα1
        ((oracleBoost inst c).oracleStep pastReqs e futReqs pastAns)
        ((randSCAlg inst c).randStep pastReqs e pastAns) A *
      elemPhi inst c (boughtCover pastAns ∪ A)
        (replayFrac inst (pastReqs ++ [e]) (pastAns ++ [A])) e') ≤
      elemPhi inst c (boughtCover pastAns) (replayFrac inst pastReqs pastAns) e' := by
  classical
  set C := boughtCover pastAns
  set x := replayFrac inst pastReqs pastAns
  have hx : ∀ i, 0 ≤ x i := replayFrac_nonneg inst pastReqs pastAns hlen
  have hrep : ∀ A, replayFrac inst (pastReqs ++ [e]) (pastAns ++ [A]) =
      if inst.IsCovered C e then x else fracStep inst x e := fun A =>
    replayFrac_append_singleton inst pastReqs pastAns hlen e A
  by_cases hskip : inst.IsCovered C e ∨ 1 ≤ ∑ i ∈ inst.coveringSets e, x i
  · have hxeq : ∀ A, replayFrac inst (pastReqs ++ [e]) (pastAns ++ [A]) = x := fun A => by
      rw [hrep A]
      rcases hskip with hcov | hge
      · simp [hcov]
      · split_ifs
        · rfl
        · exact fracStep_of_ge_one inst hge
    have hrand : (randSCAlg inst c).randStep pastReqs e pastAns = PMF.pure ∅ :=
      randSCAlg_step_skip inst c hskip
    have horc : (oracleBoost inst c).oracleStep pastReqs e futReqs pastAns = PMF.pure ∅ :=
      oracleBoost_step_skip inst c hskip
    rw [tsum_mixPMF_mul, horc, hrand, tsum_pure_mul_sc, hxeq ∅, Finset.union_empty]
    refine le_of_eq ?_
    calc ENNReal.ofReal α * elemPhi inst c C x e' +
            ENNReal.ofReal (1 - α) * elemPhi inst c C x e'
        = (ENNReal.ofReal α + ENNReal.ofReal (1 - α)) * elemPhi inst c C x e' := by ring
      _ = elemPhi inst c C x e' := by
          rw [← ENNReal.ofReal_add hα0 (sub_nonneg.mpr hα1)]; simp
  · push Not at hskip
    obtain ⟨hncov, hlt⟩ := hskip
    have hxeq : ∀ A, replayFrac inst (pastReqs ++ [e]) (pastAns ++ [A]) = fracStep inst x e :=
      fun A => by rw [hrep A]; simp [hncov]
    have hrand : (randSCAlg inst c).randStep pastReqs e pastAns =
        indepSelectPMF (inst.coveringSets e) (randSCProb inst c x e)
          (fun i => (randSCProb_mem_Icc inst c x e i).1)
          (fun i => (randSCProb_mem_Icc inst c x e i).2) :=
      randSCAlg_step_active inst c hncov hlt
    set Astar := inst.optCover (pastReqs ++ [e] ++ futReqs)
    have horc : (oracleBoost inst c).oracleStep pastReqs e futReqs pastAns =
        indepSelectPMF (inst.coveringSets e) (boostProb inst c x e Astar)
          (fun i => (boostProb_mem_Icc inst c x e Astar i).1)
          (fun i => (boostProb_mem_Icc inst c x e Astar i).2) :=
      oracleBoost_step_active inst c hncov hlt
    simp_rw [hxeq]
    rw [tsum_mixPMF_mul, horc, hrand]
    have h1 := one_step_indepSelect_elemPhi_le inst hc C hx e e' hlt
      (boostProb inst c x e Astar)
      (fun i => (boostProb_mem_Icc inst c x e Astar i).1)
      (fun i => (boostProb_mem_Icc inst c x e Astar i).2)
      (fun i _ => randSCProb_le_boostProb inst c x e Astar i)
    have h2 := one_step_indepSelect_elemPhi_le inst hc C hx e e' hlt
      (randSCProb inst c x e)
      (fun i => (randSCProb_mem_Icc inst c x e i).1)
      (fun i => (randSCProb_mem_Icc inst c x e i).2)
      (fun _ _ => le_rfl)
    calc ENNReal.ofReal α * _ + ENNReal.ofReal (1 - α) * _
        ≤ ENNReal.ofReal α * elemPhi inst c C x e' +
            ENNReal.ofReal (1 - α) * elemPhi inst c C x e' :=
          add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)
      _ = (ENNReal.ofReal α + ENNReal.ofReal (1 - α)) * elemPhi inst c C x e' := by ring
      _ = elemPhi inst c C x e' := by
          rw [← ENNReal.ofReal_add hα0 (sub_nonneg.mpr hα1)]; simp

private theorem runFrom_elemPhi_le (inst : SetCoverInstance U I)
    {c : ℝ} (hc : 0 ≤ c) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (e' : U) :
    ∀ (remReqs pastReqs : List U) (pastAns : List (Finset I)),
      pastAns.length = pastReqs.length →
      (∑' ans, runFrom (randSCAlg inst c) (oracleBoost inst c) α hα0 hα1
          pastReqs remReqs pastAns ans *
        elemPhi inst c (boughtCover ans) (replayFrac inst (pastReqs ++ remReqs) ans) e') ≤
        elemPhi inst c (boughtCover pastAns) (replayFrac inst pastReqs pastAns) e' := by
  intro remReqs
  induction remReqs with
  | nil =>
    intro pastReqs pastAns _
    simp only [runFrom_nil, List.append_nil, tsum_pure_mul_sc, le_rfl]
  | cons e rest ih =>
    intro pastReqs pastAns hlen
    rw [runFrom_cons, tsum_bind_mul_sc]
    calc (∑' A, mixPMF α hα0 hα1
            ((oracleBoost inst c).oracleStep pastReqs e rest pastAns)
            ((randSCAlg inst c).randStep pastReqs e pastAns) A *
          ∑' ans, runFrom (randSCAlg inst c) (oracleBoost inst c) α hα0 hα1
              (pastReqs ++ [e]) rest (pastAns ++ [A]) ans *
            elemPhi inst c (boughtCover ans)
              (replayFrac inst (pastReqs ++ e :: rest) ans) e')
        ≤ ∑' A, mixPMF α hα0 hα1
            ((oracleBoost inst c).oracleStep pastReqs e rest pastAns)
            ((randSCAlg inst c).randStep pastReqs e pastAns) A *
          elemPhi inst c (boughtCover (pastAns ++ [A]))
            (replayFrac inst (pastReqs ++ [e]) (pastAns ++ [A])) e' := by
          refine tsum_le_tsum fun A => mul_le_mul_right ?_ _
          have happ : pastReqs ++ e :: rest = (pastReqs ++ [e]) ++ rest := by simp
          rw [happ]
          exact ih (pastReqs ++ [e]) (pastAns ++ [A]) (by simp [hlen])
      _ = ∑' A, mixPMF α hα0 hα1
            ((oracleBoost inst c).oracleStep pastReqs e rest pastAns)
            ((randSCAlg inst c).randStep pastReqs e pastAns) A *
          elemPhi inst c (boughtCover pastAns ∪ A)
            (replayFrac inst (pastReqs ++ [e]) (pastAns ++ [A])) e' :=
          tsum_congr fun A => by rw [boughtCover_append, boughtCover_singleton]
      _ ≤ elemPhi inst c (boughtCover pastAns) (replayFrac inst pastReqs pastAns) e' :=
          one_step_mix_elemPhi_le inst hc hα0 hα1 pastReqs e rest pastAns hlen e'

/-- **High-probability feasibility of `RandSC` and `RandSC + O_{boost}` (`lemma:rand-sc`,
`main.tex:787-796`, and `main.tex:799`)**:
For any parameter `c ≥ 0` and any infusion probability `0 ≤ α ≤ 1`, the probability that
`RandSC` with `O_{boost}` fails to cover all elements of `σ` is at most
`n * exp(-(c * log n))` (which equals `n^(1 - c)` whenever `n = |U| ≥ 1`). -/
theorem randSC_infeasible_prob_le (inst : SetCoverInstance U I)
    {c : ℝ} (hc : 0 ≤ c) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (σ : List U) :
    (∑' ans, runDist (randSCAlg inst c) (oracleBoost inst c) α hα0 hα1 σ ans *
      (if inst.IsFeasibleCover σ (boughtCover ans) then 0 else 1)) ≤
      (Fintype.card U : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-(c * Real.log (Fintype.card U)))) := by
  set scale : ℝ := c * Real.log (Fintype.card U)
  have hscale : 0 ≤ scale := mul_nonneg hc (log_natCast_nonneg (Fintype.card U))
  have hper_elem : ∀ e' : U,
      (∑' ans, runDist (randSCAlg inst c) (oracleBoost inst c) α hα0 hα1 σ ans *
        if e' ∈ σ ∧ ¬ inst.IsCovered (boughtCover ans) e' then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (Real.exp (-scale)) := by
    intro e'
    have hphi := runFrom_elemPhi_le inst hc hα0 hα1 e' σ [] [] rfl
    have hinit : elemPhi inst c (boughtCover ([] : List (Finset I)))
        (replayFrac inst [] []) e' = 1 := by
      rw [boughtCover_nil, replayFrac_nil, elemPhi_empty_zero]
    rw [List.nil_append, hinit] at hphi
    have hmul_le : ENNReal.ofReal (Real.exp scale) *
        (∑' ans, runDist (randSCAlg inst c) (oracleBoost inst c) α hα0 hα1 σ ans *
          if e' ∈ σ ∧ ¬ inst.IsCovered (boughtCover ans) e' then (1 : ℝ≥0∞) else 0) ≤ 1 := by
      rw [← ENNReal.tsum_mul_left]
      refine le_trans ?_ hphi
      rw [runDist_eq_runFrom]
      refine tsum_le_tsum fun ans => ?_
      by_cases hsup : runFrom (randSCAlg inst c) (oracleBoost inst c) α hα0 hα1 [] σ [] ans = 0
      · simp [hsup]
      · rw [mul_left_comm]
        refine mul_le_mul_right ?_ _
        by_cases hbad : e' ∈ σ ∧ ¬ inst.IsCovered (boughtCover ans) e'
        · rw [← runDist_eq_runFrom] at hsup
          have hlen := length_mem_support_runDist (randSCAlg inst c) (oracleBoost inst c)
            α hα0 hα1 σ ((PMF.mem_support_iff _ _).mpr hsup)
          have hge1 : 1 ≤ ∑ i ∈ inst.coveringSets e', replayFrac inst σ ans i :=
            (replayFrac_covered_or_frac_ge_one inst σ ans hlen hbad.1).resolve_left hbad.2
          have hite : (if e' ∈ σ ∧ ¬ inst.IsCovered (boughtCover ans) e' then (1 : ℝ≥0∞) else 0) =
              1 := by simp [hbad]
          rw [hite, mul_one]
          simp only [elemPhi, hbad.2, ↓reduceIte]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (by dsimp only [scale]; nlinarith [hscale, hge1]))
        · simp [hbad]
    calc (∑' ans, runDist (randSCAlg inst c) (oracleBoost inst c) α hα0 hα1 σ ans *
            if e' ∈ σ ∧ ¬ inst.IsCovered (boughtCover ans) e' then (1 : ℝ≥0∞) else 0)
        = ENNReal.ofReal (Real.exp (-scale)) * (ENNReal.ofReal (Real.exp scale) *
            ∑' ans, runDist (randSCAlg inst c) (oracleBoost inst c) α hα0 hα1 σ ans *
              if e' ∈ σ ∧ ¬ inst.IsCovered (boughtCover ans) e' then (1 : ℝ≥0∞) else 0) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-scale)) * 1 := mul_le_mul_right hmul_le _
      _ = ENNReal.ofReal (Real.exp (-scale)) := mul_one _
  have hunion : ∀ ans,
      (if inst.IsFeasibleCover σ (boughtCover ans) then (0 : ℝ≥0∞) else 1) ≤
        ∑ e' : U, if e' ∈ σ ∧ ¬ inst.IsCovered (boughtCover ans) e' then (1 : ℝ≥0∞) else 0 := by
    intro ans
    by_cases hfeas : inst.IsFeasibleCover σ (boughtCover ans)
    · simp [hfeas]
    · simp only [hfeas, ↓reduceIte]
      have hex : ∃ e' ∈ σ, ¬ inst.IsCovered (boughtCover ans) e' := by
        rw [inst.isFeasibleCover_iff] at hfeas
        push Not at hfeas
        exact hfeas
      obtain ⟨e', he'σ, hnc⟩ := hex
      calc (1 : ℝ≥0∞)
          = if e' ∈ σ ∧ ¬ inst.IsCovered (boughtCover ans) e' then 1 else 0 := by simp [he'σ, hnc]
        _ ≤ ∑ x : U, if x ∈ σ ∧ ¬ inst.IsCovered (boughtCover ans) x then 1 else 0 :=
            Finset.single_le_sum
              (f := fun x : U =>
                if x ∈ σ ∧ ¬ inst.IsCovered (boughtCover ans) x then (1 : ℝ≥0∞) else 0)
              (fun _ _ => zero_le) (Finset.mem_univ e')
  calc (∑' ans, runDist (randSCAlg inst c) (oracleBoost inst c) α hα0 hα1 σ ans *
          if inst.IsFeasibleCover σ (boughtCover ans) then 0 else 1)
      ≤ ∑' ans, runDist (randSCAlg inst c) (oracleBoost inst c) α hα0 hα1 σ ans *
          ∑ e' : U, if e' ∈ σ ∧ ¬ inst.IsCovered (boughtCover ans) e' then 1 else 0 :=
        tsum_le_tsum fun ans => mul_le_mul_right (hunion ans) _
    _ = ∑' ans, ∑ e' : U, runDist (randSCAlg inst c) (oracleBoost inst c) α hα0 hα1 σ ans *
          if e' ∈ σ ∧ ¬ inst.IsCovered (boughtCover ans) e' then 1 else 0 :=
        tsum_congr fun ans => Finset.mul_sum _ _ _
    _ = ∑ e' : U, ∑' ans, runDist (randSCAlg inst c) (oracleBoost inst c) α hα0 hα1 σ ans *
          if e' ∈ σ ∧ ¬ inst.IsCovered (boughtCover ans) e' then 1 else 0 :=
        tsum_finset_sum_ennreal Finset.univ _
    _ ≤ ∑ _e' : U, ENNReal.ofReal (Real.exp (-scale)) :=
        Finset.sum_le_sum fun e' _ => hper_elem e'
    _ = (Fintype.card U : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-scale)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Closed-form power identity `n * exp(-(c * log n)) = n^(1 - c)` for nonempty universes
(`main.tex:795`). -/
theorem card_mul_exp_neg_log_eq_rpow (n : ℕ) (hn : 1 ≤ n) (c : ℝ) :
    (n : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(c * Real.log (n : ℝ)))) =
      ENNReal.ofReal ((n : ℝ) ^ (1 - c)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hnpos.le]
  congr 1
  rw [Real.rpow_def_of_pos hnpos, mul_sub, mul_one, Real.exp_sub,
    Real.exp_log hnpos, div_eq_mul_inv, ← Real.exp_neg, mul_comm (Real.log (n : ℝ)) c]

/-! ### Shared one-step non-`A*` cost and `A*`-drop bounds -/

/-- One-step expected non-`A*` selection count bounded by `c * log |U|` times the fractional
increase `∑ x' - ∑ x`. -/
theorem one_step_mix_card_sdiff_le (inst : SetCoverInstance U I)
    {c : ℝ} (hc : 0 ≤ c) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (pastReqs : List U) (e : U) (futReqs : List U) (pastAns : List (Finset I))
    (hlen : pastAns.length = pastReqs.length) :
    (∑' A, mixPMF α hα0 hα1
        ((oracleBoost inst c).oracleStep pastReqs e futReqs pastAns)
        ((randSCAlg inst c).randStep pastReqs e pastAns) A *
      ((A \ inst.optCover (pastReqs ++ [e] ++ futReqs)).card : ℝ≥0∞)) ≤
      ENNReal.ofReal (c * Real.log (Fintype.card U) *
        ((∑ i : I, (if inst.IsCovered (boughtCover pastAns) e then replayFrac inst pastReqs pastAns
            else fracStep inst (replayFrac inst pastReqs pastAns) e) i) -
          ∑ i : I, replayFrac inst pastReqs pastAns i)) := by
  set Astar := inst.optCover (pastReqs ++ [e] ++ futReqs)
  set C := boughtCover pastAns
  set x := replayFrac inst pastReqs pastAns
  set x' := if inst.IsCovered C e then x else fracStep inst x e
  set scale : ℝ := c * Real.log (Fintype.card U)
  have hscale : 0 ≤ scale := mul_nonneg hc (log_natCast_nonneg (Fintype.card U))
  have hx : ∀ i, 0 ≤ x i := replayFrac_nonneg inst pastReqs pastAns hlen
  by_cases hskip : inst.IsCovered C e ∨ 1 ≤ ∑ i ∈ inst.coveringSets e, x i
  · have hrand : (randSCAlg inst c).randStep pastReqs e pastAns = PMF.pure ∅ :=
      randSCAlg_step_skip inst c hskip
    have horc : (oracleBoost inst c).oracleStep pastReqs e futReqs pastAns = PMF.pure ∅ :=
      oracleBoost_step_skip inst c hskip
    rw [tsum_mixPMF_mul, horc, hrand, tsum_pure_mul_sc]
    simp
  · push Not at hskip
    obtain ⟨hncov, hlt⟩ := hskip
    have hrand : (randSCAlg inst c).randStep pastReqs e pastAns =
        indepSelectPMF (inst.coveringSets e) (randSCProb inst c x e)
          (fun i => (randSCProb_mem_Icc inst c x e i).1)
          (fun i => (randSCProb_mem_Icc inst c x e i).2) :=
      randSCAlg_step_active inst c hncov hlt
    have horc : (oracleBoost inst c).oracleStep pastReqs e futReqs pastAns =
        indepSelectPMF (inst.coveringSets e) (boostProb inst c x e Astar)
          (fun i => (boostProb_mem_Icc inst c x e Astar i).1)
          (fun i => (boostProb_mem_Icc inst c x e Astar i).2) :=
      oracleBoost_step_active inst c hncov hlt
    have hdiff_sum : (∑ i : I, x' i) - (∑ i : I, x i) =
        ∑ i ∈ inst.coveringSets e, (x i + 1 / ((inst.coveringSets e).card : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i : I, x' i - x i =
          if i ∈ inst.coveringSets e then x i + 1 / ((inst.coveringSets e).card : ℝ) else 0 := by
        intro i
        dsimp only [x']; simp only [hncov, ↓reduceIte]
        exact fracStep_sub_of_lt_one inst hlt i
      calc (∑ i : I, (x' i - x i))
          = ∑ i : I, if i ∈ inst.coveringSets e then
              x i + 1 / ((inst.coveringSets e).card : ℝ) else 0 :=
            Finset.sum_congr rfl fun i _ => hterm i
        _ = ∑ i ∈ inst.coveringSets e, (x i + 1 / ((inst.coveringSets e).card : ℝ)) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hsum_le : (∑ i ∈ inst.coveringSets e \ Astar,
          ENNReal.ofReal (randSCProb inst c x e i)) ≤
        ENNReal.ofReal (scale * ((∑ i : I, x' i) - ∑ i : I, x i)) := by
      calc (∑ i ∈ inst.coveringSets e \ Astar, ENNReal.ofReal (randSCProb inst c x e i))
          ≤ ∑ i ∈ inst.coveringSets e, ENNReal.ofReal (randSCProb inst c x e i) :=
            Finset.sum_le_sum_of_subset Finset.sdiff_subset
        _ ≤ ∑ i ∈ inst.coveringSets e,
              ENNReal.ofReal (scale * (x i + 1 / ((inst.coveringSets e).card : ℝ))) := by
            refine Finset.sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal ?_
            exact randSCProb_le_of_nonneg inst
              (mul_nonneg hscale (add_nonneg (hx i) (by positivity)))
        _ = ENNReal.ofReal (∑ i ∈ inst.coveringSets e,
              scale * (x i + 1 / ((inst.coveringSets e).card : ℝ))) :=
            (ENNReal.ofReal_sum_of_nonneg fun i _ =>
              mul_nonneg hscale (add_nonneg (hx i) (by positivity))).symm
        _ = ENNReal.ofReal (scale * ((∑ i : I, x' i) - ∑ i : I, x i)) := by
            rw [← Finset.mul_sum, hdiff_sum]
    have hboost_eq : (∑ i ∈ inst.coveringSets e \ Astar,
          ENNReal.ofReal (boostProb inst c x e Astar i)) =
        ∑ i ∈ inst.coveringSets e \ Astar, ENNReal.ofReal (randSCProb inst c x e i) :=
      Finset.sum_congr rfl fun i hi => by
        rw [boostProb_of_notMem inst c x e (Finset.mem_sdiff.mp hi).2]
    rw [tsum_mixPMF_mul, horc, hrand, tsum_indepSelectPMF_card_sdiff,
      tsum_indepSelectPMF_card_sdiff, hboost_eq]
    calc ENNReal.ofReal α * (∑ i ∈ inst.coveringSets e \ Astar,
            ENNReal.ofReal (randSCProb inst c x e i)) +
          ENNReal.ofReal (1 - α) * (∑ i ∈ inst.coveringSets e \ Astar,
            ENNReal.ofReal (randSCProb inst c x e i))
        = (ENNReal.ofReal α + ENNReal.ofReal (1 - α)) *
            ∑ i ∈ inst.coveringSets e \ Astar, ENNReal.ofReal (randSCProb inst c x e i) := by ring
      _ = ∑ i ∈ inst.coveringSets e \ Astar, ENNReal.ofReal (randSCProb inst c x e i) := by
          rw [← ENNReal.ofReal_add hα0 (sub_nonneg.mpr hα1)]; simp
      _ ≤ ENNReal.ofReal (scale * ((∑ i : I, x' i) - ∑ i : I, x i)) := hsum_le

/-- Uniform one-step bound `2 * c * log |U|` on expected non-`A*` sets bought per active round
(`main.tex:811`). -/
theorem one_step_mix_card_sdiff_le_two (inst : SetCoverInstance U I)
    {c : ℝ} (hc : 0 ≤ c) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (pastReqs : List U) (e : U) (futReqs : List U) (pastAns : List (Finset I))
    (hlen : pastAns.length = pastReqs.length) :
    (∑' A, mixPMF α hα0 hα1
        ((oracleBoost inst c).oracleStep pastReqs e futReqs pastAns)
        ((randSCAlg inst c).randStep pastReqs e pastAns) A *
      ((A \ inst.optCover (pastReqs ++ [e] ++ futReqs)).card : ℝ≥0∞)) ≤
      ENNReal.ofReal (2 * (c * Real.log (Fintype.card U))) := by
  classical
  refine (one_step_mix_card_sdiff_le inst hc hα0 hα1 pastReqs e futReqs pastAns hlen).trans
    (ENNReal.ofReal_le_ofReal ?_)
  set C := boughtCover pastAns
  set x := replayFrac inst pastReqs pastAns
  set scale : ℝ := c * Real.log (Fintype.card U)
  have hscale : 0 ≤ scale := mul_nonneg hc (log_natCast_nonneg (Fintype.card U))
  by_cases hskip : inst.IsCovered C e ∨ 1 ≤ ∑ i ∈ inst.coveringSets e, x i
  · have hxeq : (if inst.IsCovered C e then x else fracStep inst x e) = x := by
      rcases hskip with hc' | hge
      · simp [hc']
      · split_ifs
        · rfl
        · exact fracStep_of_ge_one inst hge
    rw [hxeq, sub_self, mul_zero]; linarith
  · push Not at hskip
    obtain ⟨hncov, hlt⟩ := hskip
    have hcard_pos : (0 : ℝ) < ((inst.coveringSets e).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (inst.coveringSets_nonempty e))
    have hdiff : (∑ i : I, (if inst.IsCovered C e then x else fracStep inst x e) i) -
        (∑ i : I, x i) = (∑ i ∈ inst.coveringSets e, x i) + 1 := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i : I, (if inst.IsCovered C e then x else fracStep inst x e) i - x i =
          if i ∈ inst.coveringSets e then x i + 1 / ((inst.coveringSets e).card : ℝ) else 0 :=
        fun i => by simp only [hncov, ↓reduceIte]; exact fracStep_sub_of_lt_one inst hlt i
      calc (∑ i : I, ((if inst.IsCovered C e then x else fracStep inst x e) i - x i))
          = ∑ i : I, if i ∈ inst.coveringSets e then
              x i + 1 / ((inst.coveringSets e).card : ℝ) else 0 :=
            Finset.sum_congr rfl fun i _ => hterm i
        _ = ∑ i ∈ inst.coveringSets e, (x i + 1 / ((inst.coveringSets e).card : ℝ)) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = (∑ i ∈ inst.coveringSets e, x i) +
              ((inst.coveringSets e).card : ℝ) * (1 / ((inst.coveringSets e).card : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ = (∑ i ∈ inst.coveringSets e, x i) + 1 := by
            rw [mul_one_div_cancel (ne_of_gt hcard_pos)]
    rw [hdiff]; nlinarith [hscale, hlt]

/-- On every active selection round, `O_{boost}` selects at least one uncovered set from `A*` with
probability `1`, decreasing `|A* \ C|` in expectation by at least `α` under any superset completion
`post` (`main.tex:809`). -/
theorem one_step_mix_opt_sdiff_drop (inst : SetCoverInstance U I) (c : ℝ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (σ pastReqs : List U) (e : U) (rest : List U)
    (pastAns : List (Finset I)) (hσ : pastReqs ++ e :: rest = σ)
    (hncov : ¬ inst.IsCovered (boughtCover pastAns) e)
    (hlt : (∑ i ∈ inst.coveringSets e, replayFrac inst pastReqs pastAns i) < 1)
    (post : Finset I → Finset I) (hpost : ∀ A, A ⊆ post A) :
    (∑' A, mixPMF α hα0 hα1
        ((oracleBoost inst c).oracleStep pastReqs e rest pastAns)
        ((randSCAlg inst c).randStep pastReqs e pastAns) A *
      (((inst.optCover σ) \ (boughtCover pastAns ∪ post A)).card : ℝ≥0∞)) +
      ENNReal.ofReal α ≤ (((inst.optCover σ) \ boughtCover pastAns).card : ℝ≥0∞) := by
  classical
  set Astar := inst.optCover σ
  set C := boughtCover pastAns
  set x := replayFrac inst pastReqs pastAns
  have hAstar_eq : inst.optCover (pastReqs ++ [e] ++ rest) = Astar := by
    have : pastReqs ++ [e] ++ rest = σ := by simpa [List.append_assoc] using hσ
    rw [this]
  have heσ : e ∈ σ := hσ ▸ List.mem_append_right pastReqs List.mem_cons_self
  obtain ⟨iStar, hiStarA, hiStarE⟩ := (inst.optCover_spec σ).1 e heσ
  have hiStarA' : iStar ∈ Astar := hiStarA
  have hiStarF : iStar ∈ inst.coveringSets e :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ iStar, hiStarE⟩
  have hiStarDiff : iStar ∈ Astar \ C :=
    Finset.mem_sdiff.mpr ⟨hiStarA', fun hiC => hncov ⟨iStar, hiC, hiStarE⟩⟩
  have horc : (oracleBoost inst c).oracleStep pastReqs e rest pastAns =
      indepSelectPMF (inst.coveringSets e) (boostProb inst c x e Astar)
        (fun i => (boostProb_mem_Icc inst c x e Astar i).1)
        (fun i => (boostProb_mem_Icc inst c x e Astar i).2) := by
    rw [oracleBoost_step_active inst c hncov hlt]
    congr 1
    rw [hAstar_eq]
  have hdrop_orc : ∀ A ∈ ((oracleBoost inst c).oracleStep pastReqs e rest pastAns).support,
      ((Astar \ (C ∪ post A)).card : ℝ≥0∞) + 1 ≤ ((Astar \ C).card : ℝ≥0∞) := by
    intro A hAsup
    rw [horc] at hAsup
    have hbp1 : boostProb inst c x e Astar iStar = 1 := boostProb_of_mem inst c x e hiStarA'
    have hiStarInP : iStar ∈ post A :=
      hpost A (mem_of_prob_one_indepSelectPMF hiStarF hbp1 hAsup)
    have hsub : Astar \ (C ∪ post A) ⊆ (Astar \ C).erase iStar := by
      intro j hj
      rcases Finset.mem_sdiff.mp hj with ⟨hjA, hjCA⟩
      have hjne : j ≠ iStar := fun h => hjCA (Finset.mem_union_right C (h ▸ hiStarInP))
      exact Finset.mem_erase.mpr ⟨hjne,
        Finset.mem_sdiff.mpr ⟨hjA, fun hjC => hjCA (Finset.mem_union_left _ hjC)⟩⟩
    have hnat : (Astar \ (C ∪ post A)).card + 1 ≤ (Astar \ C).card := by
      have h1 := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hiStarDiff)
      have hpos := Finset.card_pos.mpr ⟨iStar, hiStarDiff⟩
      omega
    exact_mod_cast hnat
  have hdrop_any : ∀ A, ((Astar \ (C ∪ post A)).card : ℝ≥0∞) ≤ ((Astar \ C).card : ℝ≥0∞) :=
    fun A => Nat.cast_le.mpr (Finset.card_le_card
      (Finset.sdiff_subset_sdiff le_rfl Finset.subset_union_left))
  rw [tsum_mixPMF_mul]
  have h1 : (∑' A, (oracleBoost inst c).oracleStep pastReqs e rest pastAns A *
      ((Astar \ (C ∪ post A)).card : ℝ≥0∞)) + 1 ≤ ((Astar \ C).card : ℝ≥0∞) := by
    calc (∑' A, (oracleBoost inst c).oracleStep pastReqs e rest pastAns A *
            ((Astar \ (C ∪ post A)).card : ℝ≥0∞)) + 1
        = ∑' A, (oracleBoost inst c).oracleStep pastReqs e rest pastAns A *
            (((Astar \ (C ∪ post A)).card : ℝ≥0∞) + 1) := by
          simp_rw [mul_add, mul_one, tsum_add, PMF.tsum_coe]
      _ ≤ ∑' A, (oracleBoost inst c).oracleStep pastReqs e rest pastAns A *
            ((Astar \ C).card : ℝ≥0∞) := tsum_pmf_le_of_le _ hdrop_orc
      _ = ((Astar \ C).card : ℝ≥0∞) := tsum_pmf_mul_const_sc _ _
  have h2 : (∑' A, (randSCAlg inst c).randStep pastReqs e pastAns A *
      ((Astar \ (C ∪ post A)).card : ℝ≥0∞)) ≤ ((Astar \ C).card : ℝ≥0∞) := by
    calc (∑' A, (randSCAlg inst c).randStep pastReqs e pastAns A *
            ((Astar \ (C ∪ post A)).card : ℝ≥0∞))
        ≤ ∑' A, (randSCAlg inst c).randStep pastReqs e pastAns A *
            ((Astar \ C).card : ℝ≥0∞) :=
          tsum_le_tsum fun A => mul_le_mul_right (hdrop_any A) _
      _ = ((Astar \ C).card : ℝ≥0∞) := tsum_pmf_mul_const_sc _ _
  calc ENNReal.ofReal α * _ + ENNReal.ofReal (1 - α) * _ + ENNReal.ofReal α
      = ENNReal.ofReal α * ((∑' A, (oracleBoost inst c).oracleStep pastReqs e rest pastAns A *
            ((Astar \ (C ∪ post A)).card : ℝ≥0∞)) + 1) +
          ENNReal.ofReal (1 - α) *
            ∑' A, (randSCAlg inst c).randStep pastReqs e pastAns A *
              ((Astar \ (C ∪ post A)).card : ℝ≥0∞) := by ring
    _ ≤ ENNReal.ofReal α * ((Astar \ C).card : ℝ≥0∞) +
          ENNReal.ofReal (1 - α) * ((Astar \ C).card : ℝ≥0∞) :=
        add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)
    _ = (ENNReal.ofReal α + ENNReal.ofReal (1 - α)) * ((Astar \ C).card : ℝ≥0∞) := by ring
    _ = ((Astar \ C).card : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_add hα0 (sub_nonneg.mpr hα1)]; simp

/-! ### Monte Carlo expected size bounds (`lemma:rand-sc`, `theorem:randsc`) -/

private theorem runFrom_randSC_card_sdiff_le_log (inst : SetCoverInstance U I)
    {c : ℝ} (hc : 0 ≤ c) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (σ : List U) {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ e ∈ σ, (inst.coveringSets e).card ≤ d) :
    let Astar := inst.optCover σ
    let B : ℝ := 2 * ((Nat.log 2 d + 1 : ℕ) : ℝ) * (Astar.card : ℝ)
    ∀ (remReqs pastReqs : List U) (pastAns : List (Finset I)),
      pastReqs ++ remReqs = σ → pastAns.length = pastReqs.length →
      (∑' ans, runFrom (randSCAlg inst c) (oracleBoost inst c) α hα0 hα1
          pastReqs remReqs pastAns ans *
        (((boughtCover ans) \ Astar).card : ℝ≥0∞)) ≤
      (((boughtCover pastAns) \ Astar).card : ℝ≥0∞) +
        ENNReal.ofReal (c * Real.log (Fintype.card U) *
          (B - ∑ i : I, replayFrac inst pastReqs pastAns i)) := by
  intro Astar B remReqs
  induction remReqs with
  | nil =>
    intro pastReqs pastAns _ _
    simp only [runFrom_nil, tsum_pure_mul_sc, le_self_add]
  | cons e rest ih =>
    intro pastReqs pastAns hσ hlen
    classical
    set C := boughtCover pastAns
    set x := replayFrac inst pastReqs pastAns
    set x' := if inst.IsCovered C e then x else fracStep inst x e
    set scale : ℝ := c * Real.log (Fintype.card U)
    have hscale : 0 ≤ scale := mul_nonneg hc (log_natCast_nonneg (Fintype.card U))
    have hσ' : (pastReqs ++ [e]) ++ rest = σ := by simpa [List.append_assoc] using hσ
    have hAstar_eq : inst.optCover (pastReqs ++ [e] ++ rest) = Astar := by rw [hσ']
    have hrep : ∀ A, replayFrac inst (pastReqs ++ [e]) (pastAns ++ [A]) = x' := fun A =>
      replayFrac_append_singleton inst pastReqs pastAns hlen e A
    have hx'_le_B : (∑ i : I, x' i) ≤ B := by
      have hfeas_pref : inst.IsFeasibleCover (pastReqs ++ [e]) Astar := fun r hr =>
        (inst.optCover_spec σ).1 r (hσ' ▸ List.mem_append_left rest hr)
      have hdeg_pref : ∀ r ∈ pastReqs ++ [e], (inst.coveringSets r).card ≤ d := fun r hr =>
        hdeg r (hσ' ▸ List.mem_append_left rest hr)
      have hle := (replayFrac_sum_le inst (pastReqs ++ [e]) (pastAns ++ [∅])
        hfeas_pref hd hdeg_pref).2
      rwa [hrep ∅] at hle
    have hx_le_x' : (∑ i : I, x i) ≤ ∑ i : I, x' i := by
      have hxnn := replayFrac_nonneg inst pastReqs pastAns hlen
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp only [x']; split_ifs
      · exact le_rfl
      · exact (fracStep_nonneg_and_le inst hxnn e i).2
    have hstep := one_step_mix_card_sdiff_le inst hc hα0 hα1 pastReqs e rest pastAns hlen
    rw [hAstar_eq] at hstep
    set μ := mixPMF α hα0 hα1 ((oracleBoost inst c).oracleStep pastReqs e rest pastAns)
      ((randSCAlg inst c).randStep pastReqs e pastAns)
    rw [runFrom_cons, tsum_bind_mul_sc]
    calc (∑' A, μ A * ∑' ans, runFrom (randSCAlg inst c) (oracleBoost inst c) α hα0 hα1
            (pastReqs ++ [e]) rest (pastAns ++ [A]) ans * (((boughtCover ans) \ Astar).card : ℝ≥0∞))
        ≤ ∑' A, μ A * ((((C ∪ A) \ Astar).card : ℝ≥0∞) +
            ENNReal.ofReal (scale * (B - ∑ i : I, x' i))) := by
          refine tsum_le_tsum fun A => mul_le_mul_right ?_ _
          have hrec := ih (pastReqs ++ [e]) (pastAns ++ [A]) hσ' (by simp [hlen])
          rwa [boughtCover_append, boughtCover_singleton, hrep A] at hrec
      _ ≤ ∑' A, μ A * (((C \ Astar).card : ℝ≥0∞) + ((A \ Astar).card : ℝ≥0∞) +
            ENNReal.ofReal (scale * (B - ∑ i : I, x' i))) := by
          refine tsum_le_tsum fun A => mul_le_mul_right (add_le_add_left ?_ _) _
          exact_mod_cast card_sdiff_union_le (C := C) (A := A) (Astar := Astar)
      _ = ((C \ Astar).card : ℝ≥0∞) + (∑' A, μ A * ((A \ Astar).card : ℝ≥0∞)) +
            ENNReal.ofReal (scale * (B - ∑ i : I, x' i)) := by
          simp_rw [mul_add, tsum_add, tsum_pmf_mul_const_sc]
      _ ≤ ((C \ Astar).card : ℝ≥0∞) +
            ENNReal.ofReal (scale * ((∑ i : I, x' i) - ∑ i : I, x i)) +
            ENNReal.ofReal (scale * (B - ∑ i : I, x' i)) :=
          add_le_add_left (add_le_add_right hstep _) _
      _ = ((C \ Astar).card : ℝ≥0∞) + ENNReal.ofReal (scale * (B - ∑ i : I, x i)) := by
          rw [add_assoc, ← ENNReal.ofReal_add
            (mul_nonneg hscale (sub_nonneg.mpr hx_le_x'))
            (mul_nonneg hscale (sub_nonneg.mpr hx'_le_B))]
          congr 2; ring

private theorem runFrom_randSC_card_sdiff_le_inv_alpha (inst : SetCoverInstance U I)
    {c : ℝ} (hc : 0 ≤ c) {α : ℝ} (hαpos : 0 < α) (hα1 : α ≤ 1) (σ : List U) :
    let Astar := inst.optCover σ
    let K : ℝ≥0∞ := ENNReal.ofReal (2 * (c * Real.log (Fintype.card U)) / α)
    ∀ (remReqs pastReqs : List U) (pastAns : List (Finset I)),
      pastReqs ++ remReqs = σ → pastAns.length = pastReqs.length →
      (∑' ans, runFrom (randSCAlg inst c) (oracleBoost inst c) α hαpos.le hα1
          pastReqs remReqs pastAns ans *
        (((boughtCover ans) \ Astar).card : ℝ≥0∞)) ≤
      (((boughtCover pastAns) \ Astar).card : ℝ≥0∞) +
        K * ((Astar \ boughtCover pastAns).card : ℝ≥0∞) := by
  intro Astar K remReqs
  induction remReqs with
  | nil =>
    intro pastReqs pastAns _ _
    simp only [runFrom_nil, tsum_pure_mul_sc, le_self_add]
  | cons e rest ih =>
    intro pastReqs pastAns hσ hlen
    classical
    set C := boughtCover pastAns
    set x := replayFrac inst pastReqs pastAns
    set scale : ℝ := c * Real.log (Fintype.card U)
    have hscale : 0 ≤ scale := mul_nonneg hc (log_natCast_nonneg (Fintype.card U))
    have hσ' : (pastReqs ++ [e]) ++ rest = σ := by simpa [List.append_assoc] using hσ
    have hAstar_eq : inst.optCover (pastReqs ++ [e] ++ rest) = Astar := by rw [hσ']
    set μ := mixPMF α hαpos.le hα1 ((oracleBoost inst c).oracleStep pastReqs e rest pastAns)
      ((randSCAlg inst c).randStep pastReqs e pastAns)
    rw [runFrom_cons, tsum_bind_mul_sc]
    by_cases hskip : inst.IsCovered C e ∨ 1 ≤ ∑ i ∈ inst.coveringSets e, x i
    · have hrand : (randSCAlg inst c).randStep pastReqs e pastAns = PMF.pure ∅ :=
        randSCAlg_step_skip inst c hskip
      have horc : (oracleBoost inst c).oracleStep pastReqs e rest pastAns = PMF.pure ∅ :=
        oracleBoost_step_skip inst c hskip
      have hμ : μ = PMF.pure ∅ := by
        ext A; simp only [μ, mixPMF_apply, horc, hrand]
        rw [← add_mul, ← ENNReal.ofReal_add hαpos.le (sub_nonneg.mpr hα1)]; simp
      change (∑' A, μ A * _) ≤ _
      rw [hμ, tsum_pure_mul_sc]
      have hrec := ih (pastReqs ++ [e]) (pastAns ++ [∅]) hσ' (by simp [hlen])
      simpa [boughtCover_append, boughtCover_singleton, C] using hrec
    · push Not at hskip
      obtain ⟨hncov, hlt⟩ := hskip
      have hE_diff := one_step_mix_opt_sdiff_drop inst c hαpos.le hα1 σ pastReqs e rest pastAns
        hσ hncov hlt id (fun _ => Finset.Subset.refl _)
      have hK_mul_alpha : K * ENNReal.ofReal α = ENNReal.ofReal (2 * scale) := by
        dsimp only [K, scale]
        rw [← ENNReal.ofReal_mul (div_nonneg (by positivity) hαpos.le),
          div_mul_cancel₀ _ (ne_of_gt hαpos)]
      have hstep := one_step_mix_card_sdiff_le_two inst hc hαpos.le hα1 pastReqs e rest pastAns hlen
      rw [hAstar_eq] at hstep
      calc (∑' A, μ A * ∑' ans, runFrom (randSCAlg inst c) (oracleBoost inst c) α hαpos.le hα1
              (pastReqs ++ [e]) rest (pastAns ++ [A]) ans *
            (((boughtCover ans) \ Astar).card : ℝ≥0∞))
          ≤ ∑' A, μ A * ((((C ∪ A) \ Astar).card : ℝ≥0∞) +
              K * ((Astar \ (C ∪ A)).card : ℝ≥0∞)) := by
            refine tsum_le_tsum fun A => mul_le_mul_right ?_ _
            have hrec := ih (pastReqs ++ [e]) (pastAns ++ [A]) hσ' (by simp [hlen])
            rwa [boughtCover_append, boughtCover_singleton] at hrec
        _ ≤ ∑' A, μ A * (((C \ Astar).card : ℝ≥0∞) + ((A \ Astar).card : ℝ≥0∞) +
              K * ((Astar \ (C ∪ A)).card : ℝ≥0∞)) := by
            refine tsum_le_tsum fun A => mul_le_mul_right (add_le_add_left ?_ _) _
            exact_mod_cast card_sdiff_union_le (C := C) (A := A) (Astar := Astar)
        _ = ((C \ Astar).card : ℝ≥0∞) + (∑' A, μ A * ((A \ Astar).card : ℝ≥0∞)) +
              K * (∑' A, μ A * ((Astar \ (C ∪ A)).card : ℝ≥0∞)) := by
            simp_rw [mul_add, tsum_add, tsum_pmf_mul_const_sc]
            congr 1; rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun A => by ring
        _ ≤ ((C \ Astar).card : ℝ≥0∞) + ENNReal.ofReal (2 * scale) +
              K * (∑' A, μ A * ((Astar \ (C ∪ A)).card : ℝ≥0∞)) :=
            add_le_add_left (add_le_add_right hstep _) _
        _ = ((C \ Astar).card : ℝ≥0∞) +
              K * ((∑' A, μ A * ((Astar \ (C ∪ A)).card : ℝ≥0∞)) + ENNReal.ofReal α) := by
            rw [mul_add, hK_mul_alpha, add_assoc, add_comm (K * _)]
        _ ≤ ((C \ Astar).card : ℝ≥0∞) + K * ((Astar \ C).card : ℝ≥0∞) :=
            add_le_add_right (mul_le_mul_right hE_diff K) _

/-- **Theorem `theorem:randsc` (`main.tex:803-805`) — Monte Carlo RIA bound**:
For any `c ≥ 0`, any `0 ≤ α ≤ 1`, and `d ≥ 1` upper-bounding degrees along `σ`, `RandSC` with
`O_{boost}` achieves expected cover size at most
`(1 + min (2 c log n (Nat.log 2 d + 1)) (2 c log n / α)) * OPT(σ)` and fails to be feasible with
probability at most `n * exp(-(c * log n))`. -/
theorem randSC_ria_monteCarlo_guarantees (inst : SetCoverInstance U I)
    {c : ℝ} (hc : 0 ≤ c) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (σ : List U)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ e ∈ σ, (inst.coveringSets e).card ≤ d) :
    (∑' ans, runDist (randSCAlg inst c) (oracleBoost inst c) α hα0 hα1 σ ans *
        ((boughtCover ans).card : ℝ≥0∞)) ≤
      (1 + min
          (ENNReal.ofReal (2 * c * Real.log (Fintype.card U) * ((Nat.log 2 d + 1 : ℕ) : ℝ)))
          (ENNReal.ofReal (2 * c * Real.log (Fintype.card U)) / ENNReal.ofReal α)) *
        (setCoverGame inst).optCost σ ∧
    (∑' ans, runDist (randSCAlg inst c) (oracleBoost inst c) α hα0 hα1 σ ans *
        (if inst.IsFeasibleCover σ (boughtCover ans) then 0 else 1)) ≤
      (Fintype.card U : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-(c * Real.log (Fintype.card U)))) := by
  refine ⟨?_, randSC_infeasible_prob_le inst hc hα0 hα1 σ⟩
  rw [setCoverGame_optCost_eq]
  set Astar := inst.optCover σ
  have hlog_bound : (∑' ans, runDist (randSCAlg inst c) (oracleBoost inst c) α hα0 hα1 σ ans *
        (((boughtCover ans) \ Astar).card : ℝ≥0∞)) ≤
      ENNReal.ofReal (2 * c * Real.log (Fintype.card U) * ((Nat.log 2 d + 1 : ℕ) : ℝ)) *
        (Astar.card : ℝ≥0∞) + 0 := by
    have hs := runFrom_randSC_card_sdiff_le_log inst hc hα0 hα1 σ hd hdeg σ [] [] rfl rfl
    rw [boughtCover_nil, Finset.empty_sdiff, Finset.card_empty, Nat.cast_zero, zero_add,
      replayFrac_nil] at hs
    simp only [Finset.sum_const_zero, sub_zero] at hs
    rw [runDist_eq_runFrom, add_zero]
    refine hs.trans_eq ?_
    rw [show c * Real.log (Fintype.card U) * (2 * ((Nat.log 2 d + 1 : ℕ) : ℝ) * (Astar.card : ℝ)) =
        (2 * c * Real.log (Fintype.card U) * ((Nat.log 2 d + 1 : ℕ) : ℝ)) * (Astar.card : ℝ)
        by ring,
      ENNReal.ofReal_mul (by have := log_natCast_nonneg (Fintype.card U); positivity),
      ENNReal.ofReal_natCast]
  have hmin_bound := min_scale_alpha_bound
    (s := 2 * c * Real.log (Fintype.card U))
    (by have := log_natCast_nonneg (Fintype.card U); positivity) hα0 rfl
    (fun hs0 => by rw [hs0, zero_mul, ENNReal.ofReal_zero]) hlog_bound fun hαpos => by
      have hs := runFrom_randSC_card_sdiff_le_inv_alpha inst hc hαpos hα1 σ σ [] [] rfl rfl
      rw [boughtCover_nil, Finset.empty_sdiff, Finset.card_empty, Nat.cast_zero, zero_add,
        Finset.sdiff_empty] at hs
      rw [runDist_eq_runFrom, add_zero]
      refine hs.trans_eq ?_
      congr 1
      rw [show 2 * (c * Real.log (Fintype.card U)) / α =
          (2 * c * Real.log (Fintype.card U)) / α by ring,
        ENNReal.ofReal_div_of_pos hαpos]
  rw [add_zero] at hmin_bound
  calc (∑' ans, runDist (randSCAlg inst c) (oracleBoost inst c) α hα0 hα1 σ ans *
          ((boughtCover ans).card : ℝ≥0∞))
      ≤ ∑' ans, runDist (randSCAlg inst c) (oracleBoost inst c) α hα0 hα1 σ ans *
          ((Astar.card : ℝ≥0∞) + (((boughtCover ans) \ Astar).card : ℝ≥0∞)) :=
        tsum_le_tsum fun ans => mul_le_mul_right (card_boughtCover_le_opt_add_sdiff _ _) _
    _ = (Astar.card : ℝ≥0∞) +
          ∑' ans, runDist (randSCAlg inst c) (oracleBoost inst c) α hα0 hα1 σ ans *
            (((boughtCover ans) \ Astar).card : ℝ≥0∞) := by
        simp_rw [mul_add, tsum_add, tsum_pmf_mul_const_sc]
    _ ≤ (Astar.card : ℝ≥0∞) + _ := add_le_add_right hmin_bound _
    _ = _ := by ring

/-- **Lemma `lemma:rand-sc` (`main.tex:787-789`) — Monte Carlo `RandSC` (no advice, `α = 0`)**:
For any `c ≥ 0` and `d ≥ 1` upper-bounding element degrees along `σ`, `RandSC` achieves expected
cover size at most `(1 + 2 * c * log n * (Nat.log 2 d + 1)) * OPT(σ)` and fails to be feasible with
probability at most `n * exp(-(c * log n))`. -/
theorem randSC_monteCarlo_guarantees (inst : SetCoverInstance U I)
    {c : ℝ} (hc : 0 ≤ c) (σ : List U) {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ e ∈ σ, (inst.coveringSets e).card ≤ d) :
    (∑' ans, runDist (randSCAlg inst c) (oracleBoost inst c) 0 le_rfl zero_le_one σ ans *
        ((boughtCover ans).card : ℝ≥0∞)) ≤
      (1 + ENNReal.ofReal (2 * c * Real.log (Fintype.card U) * ((Nat.log 2 d + 1 : ℕ) : ℝ))) *
        (setCoverGame inst).optCost σ ∧
    (∑' ans, runDist (randSCAlg inst c) (oracleBoost inst c) 0 le_rfl zero_le_one σ ans *
        (if inst.IsFeasibleCover σ (boughtCover ans) then 0 else 1)) ≤
      (Fintype.card U : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-(c * Real.log (Fintype.card U)))) := by
  obtain ⟨hcost, hfeas⟩ :=
    randSC_ria_monteCarlo_guarantees inst hc le_rfl zero_le_one σ hd hdeg
  refine ⟨hcost.trans (mul_le_mul_left (add_le_add_right (min_le_left _ _) 1) _), hfeas⟩

end MonteCarloAnalysis

end Papers.arxiv_2302_05366
