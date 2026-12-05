module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Arpino, Daniil Dmitriev, Nicolo
   Grometto, "Greedy Heuristics and Linear Relaxations for the Random Hitting Set Problem",
   arXiv:2305.05565 (v1), https://arxiv.org/abs/2305.05565v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05565.GreedyDefs

import Papers.arxiv_2305_05565.ProgramBounds
import PaperLib.Probability.Concentration.Hypergeometric.Median
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# BlockGreedy Core Machinery: Median Bounds, Bucket Descent, and Tail Engine

Core deterministic and probabilistic tools for the Section 5 and Appendix C analysis of
`BlockGreedy` on Bernoulli random hitting set matrices under standard Lean axioms:

- **Binomial median and dense-schedule counterexamples**: a counterexample to the appendix claim
  `ℙ(Bin(m, p) ≥ ⌈m p⌉₊) ≥ 1 / 3` (`exists_binom_ge_ceil_mul_lt_third`), the Kaas--Buhrman floor
  median lower bound `1 / 2 ≤ Bin(m, p).real (Set.Ici ⌊m p⌋₊)`
  (`one_half_le_binomial_real_Ici_floor`), and a ceiling-overshoot counterexample to literal
  Case (iii) of `\label{lemma:find_one_col_lb}` (`exists_dense_ceil_schedule_overshoot`).
- **Deterministic bucket descent**: the geometric bucket-step inequality
  `\label{lemma:one_step_beta}` (`one_step_beta_descent`).
- **Universal deficit monotonicity and `BlockGreedy` tail engine**: coupling monotonicity
  `Bin(R, p).real (Set.Ici (R - R')) ≤ Bin(u, p).real (Set.Ici (u - R'))` for `R' ≤ u ≤ R`
  (`binomial_real_Ici_sub_mono_left`), finite-sample column-block conditioning and union bound
  over all permutations (`measureReal_valBGr_gt_two_mul_le`), and the asymptotic high-probability
  wrapper under `IsBernoulliHSRegime` (`measureReal_valBGr_gt_two_mul_le_exp_of_targets`).

## Main declarations

- `Papers.arxiv_2305_05565.exists_binom_ge_ceil_mul_lt_third`,
  `Papers.arxiv_2305_05565.one_half_le_binomial_real_Ici_floor`,
  `Papers.arxiv_2305_05565.exists_dense_ceil_schedule_overshoot`
- `Papers.arxiv_2305_05565.one_step_beta_descent`,
  `Papers.arxiv_2305_05565.binomial_real_Ici_sub_mono_left`
- `Papers.arxiv_2305_05565.measureReal_valBGr_gt_two_mul_le`,
  `Papers.arxiv_2305_05565.measureReal_valBGr_gt_two_mul_le_exp_of_targets`

## Source correspondence

- `arXiv:2305.05565v1`, Section 5
  and Appendix C (`\label{lemma:one_step_beta}`, `appendix.tex:596`).

## Formalization Notes

- In `arXiv:2305.05565v1`, Appendix C (`appendix.tex:596`), the claim
  `ℙ(Bin(m̃, p) ≥ ⌈m̃ p⌉₊) ≥ 1 / 3` fails for `m̃ = 1`, `p = 1 / 10`
  (`exists_binom_ge_ceil_mul_lt_third`); replacing `⌈m̃ p⌉₊` with `⌊m̃ p⌋₊` restores the bound
  with sharp constant `1 / 2` via the Kaas--Buhrman theorem
  (`one_half_le_binomial_real_Ici_floor`).
- In `arXiv:2305.05565v1`, Section 5 (`\label{lemma:find_one_col_lb}`, `main.tex:621`), taking
  literal ceiling targets `f_t = ⌈m p (1 - p)^(t - 1)⌉₊` can overshoot `m` in two steps
  (`exists_dense_ceil_schedule_overshoot`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory unitInterval NNReal ENNReal

namespace Papers.arxiv_2305_05565

/-! ### Section 1: Binomial Median Bounds and Rounding Counterexamples -/

section MedianAndCounterexamples

/-- Counterexample (`m = 1`, `p = 1 / 10`) refuting `ℙ(Bin(m, p) ≥ ⌈m p⌉₊) ≥ 1 / 3`:
here `⌈1 / 10⌉₊ = 1` and `Bin(1, 1 / 10).real (Set.Ici 1) = 1 / 10 < 1 / 3`. -/
theorem exists_binom_ge_ceil_mul_lt_third :
    ∃ (m : ℕ) (p : unitInterval), 1 ≤ m ∧ 0 < (p : ℝ) ∧
      Bin(m, p).real (Set.Ici ⌈(m : ℝ) * (p : ℝ)⌉₊) < 1 / 3 := by
  let p : unitInterval := ⟨1 / 10, by constructor <;> norm_num⟩
  refine ⟨1, p, le_rfl, by norm_num [p], ?_⟩
  have hceil : ⌈((1 : ℕ) : ℝ) * (p : ℝ)⌉₊ = 1 :=
    (Nat.ceil_eq_iff (by norm_num : 1 ≠ 0)).mpr ⟨by norm_num [p], by norm_num [p]⟩
  have hcompl : (Set.Ici 1 : Set ℕ) = ({0} : Set ℕ)ᶜ := by
    ext k; simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_singleton_iff]; omega
  rw [hceil, hcompl, probReal_compl_eq_one_sub (measurableSet_singleton 0), binomial_real_zero]
  norm_num [p]

/-- Kaas--Buhrman binomial median lower bound with floor rounding:
for all `m : ℕ` and `p : unitInterval`, `1 / 2 ≤ Bin(m, p).real (Set.Ici ⌊m p⌋₊)`. -/
theorem one_half_le_binomial_real_Ici_floor (m : ℕ) (p : unitInterval) :
    (1 / 2 : ℝ) ≤ Bin(m, p).real (Set.Ici ⌊(m : ℝ) * (p : ℝ)⌋₊) :=
  TauCeti.Probability.one_half_le_binomial_real_Ici
    (Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (unitInterval.nonneg p)))

/-- Counterexample (`m = 1`, `p = 1 / 10`) to literal ceiling targets
`f_t = ⌈m p (1 - p)^t⌉₊` (`t ≥ 0`) in Case (iii) of `\label{lemma:find_one_col_lb}`:
`f 0 = 1`, `f 1 = 1`, `m < ∑_{t < 2} f t`, `m - f 0 < f 1`, and
`Bin(m - f 0, p).real (Set.Ici (f 1)) = 0`. -/
theorem exists_dense_ceil_schedule_overshoot :
    ∃ (m : ℕ) (p : unitInterval), 1 ≤ m ∧ 0 < (p : ℝ) ∧ (p : ℝ) ≤ 1 / 2 ∧
      let f : ℕ → ℕ := fun t ↦ ⌈(m : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ t⌉₊
      m < ∑ t ∈ Finset.range 2, f t ∧ m - f 0 < f 1 ∧
        Bin(m - f 0, p).real (Set.Ici (f 1)) = 0 := by
  let p : unitInterval := ⟨1 / 10, by constructor <;> norm_num⟩
  refine ⟨1, p, le_rfl, by norm_num [p], by norm_num [p], ?_⟩
  dsimp only
  have hf0 : ⌈((1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ 0⌉₊ = 1 :=
    (Nat.ceil_eq_iff (by norm_num : 1 ≠ 0)).mpr ⟨by norm_num [p], by norm_num [p]⟩
  have hf1 : ⌈((1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ 1⌉₊ = 1 :=
    (Nat.ceil_eq_iff (by norm_num : 1 ≠ 0)).mpr ⟨by norm_num [p], by norm_num [p]⟩
  rw [Finset.sum_range_succ, Finset.sum_range_one, hf0, hf1]
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [Nat.sub_self, binomial_zero, measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
  simp

end MedianAndCounterexamples

/-! ### Section 2: Deterministic Bucket Descent -/

section BucketDescent

private lemma monotone_of_succ_eq_add {F f : ℕ → ℕ} (hF : ∀ s, F (s + 1) = F s + f s) :
    Monotone F := by
  refine monotone_nat_of_le_succ fun s ↦ ?_
  rw [hF s]; exact Nat.le_add_right _ _

private lemma sub_eq_sum_Ico_of_succ_eq_add {F f : ℕ → ℕ} (hF : ∀ s, F (s + 1) = F s + f s)
    (t d : ℕ) :
    (F (t + d) : ℝ) - (F t : ℝ) = ∑ s ∈ Finset.Ico t (t + d), (f s : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [← Nat.add_assoc, hF (t + d), Nat.cast_add,
        Finset.sum_Ico_succ_top (Nat.le_add_right t d)]
      linarith

/-- Geometric bucket-step descent: if `F (s + 1) = F s + f s` and
every `s` with `m - F s ∈ (β^{-(k+1)} m, β^{-k} m]` satisfies `(α / β)^k τ E ≤ f s`, then
`t_k := ⌈((β - 1) / (β * τ)) * (m / E) * α^{-k}⌉₊` steps reduce `m - F t ≤ β^{-k} m` to
`m - F (t + t_k) ≤ β^{-(k+1)} m`. -/
theorem one_step_beta_descent {F f : ℕ → ℕ} {m k t : ℕ} {α β τ E : ℝ}
    (hF : ∀ s, F (s + 1) = F s + f s) (_hm : 0 < m) (hα : 1 < α) (hαβ : α < β)
    (hτ : 0 < τ) (hE : 0 < E)
    (hbuck : ∀ s, β ^ (-(k + 1 : ℤ)) * (m : ℝ) < (m - F s : ℝ) →
      (m - F s : ℝ) ≤ β ^ (-(k : ℤ)) * (m : ℝ) → (α / β) ^ k * τ * E ≤ (f s : ℝ))
    (ht : (m - F t : ℝ) ≤ β ^ (-(k : ℤ)) * (m : ℝ)) :
    (m - F (t + ⌈((β - 1) / (β * τ)) * ((m : ℝ) / E) * α ^ (-(k : ℤ))⌉₊) : ℝ) ≤
      β ^ (-(k + 1 : ℤ)) * (m : ℝ) := by
  let t_k : ℕ := ⌈((β - 1) / (β * τ)) * ((m : ℝ) / E) * α ^ (-(k : ℤ))⌉₊
  change (m - F (t + t_k) : ℝ) ≤ β ^ (-(k + 1 : ℤ)) * (m : ℝ)
  by_contra hcontra
  push Not at hcontra
  have hmono : Monotone F := monotone_of_succ_eq_add hF
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  have hβ_pos : 0 < β := lt_trans hα_pos hαβ
  have hstep_lb : ∀ s ∈ Finset.Ico t (t + t_k), (α / β) ^ k * τ * E ≤ (f s : ℝ) := by
    intro s hs
    rw [Finset.mem_Ico] at hs
    have h1 : (F s : ℝ) ≤ (F (t + t_k) : ℝ) := Nat.cast_le.mpr (hmono hs.2.le)
    have h2 : (F t : ℝ) ≤ (F s : ℝ) := Nat.cast_le.mpr (hmono hs.1)
    exact hbuck s (by linarith) (by linarith)
  have hsum_lb : (t_k : ℝ) * ((α / β) ^ k * τ * E) ≤ (F (t + t_k) : ℝ) - (F t : ℝ) := by
    calc
      (t_k : ℝ) * ((α / β) ^ k * τ * E)
        = ∑ _s ∈ Finset.Ico t (t + t_k), ((α / β) ^ k * τ * E) := by simp [Nat.card_Ico]
      _ ≤ ∑ s ∈ Finset.Ico t (t + t_k), (f s : ℝ) := Finset.sum_le_sum hstep_lb
      _ = (F (t + t_k) : ℝ) - (F t : ℝ) := (sub_eq_sum_Ico_of_succ_eq_add hF t t_k).symm
  have hceil : ((β - 1) / (β * τ)) * ((m : ℝ) / E) * α ^ (-(k : ℤ)) ≤ (t_k : ℝ) :=
    Nat.le_ceil _
  have hdrop : (β ^ (-(k : ℤ)) - β ^ (-(k + 1 : ℤ))) * (m : ℝ) ≤
      (F (t + t_k) : ℝ) - (F t : ℝ) := by
    have hcoef_nn : 0 ≤ (α / β) ^ k * τ * E := by positivity
    have hprod : ((β - 1) / (β * τ)) * ((m : ℝ) / E) * α ^ (-(k : ℤ)) *
        ((α / β) ^ k * τ * E) = (β ^ (-(k : ℤ)) - β ^ (-(k + 1 : ℤ))) * (m : ℝ) := by
      rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, zpow_neg,
        show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        div_pow, pow_succ β k]
      field_simp [hα_pos.ne', hβ_pos.ne', hτ.ne', hE.ne']
    exact (hprod ▸ mul_le_mul_of_nonneg_right hceil hcoef_nn).trans hsum_lb
  linarith

end BucketDescent

/-! ### Section 3: Universal Deficit Monotonicity and `BlockGreedy` Tail Engine -/

section BlockGreedyTailEngine

/-- Binomial upper-tail monotonicity under decreasing trial counts with fixed target deficit `R'`:
for `R' ≤ u ≤ R` and `p : unitInterval`,
`Bin(R, p).real (Set.Ici (R - R')) ≤ Bin(u, p).real (Set.Ici (u - R'))`. -/
theorem binomial_real_Ici_sub_mono_left {R' u R : ℕ} (hR'u : R' ≤ u) (huR : u ≤ R)
    (p : unitInterval) :
    Bin(R, p).real (Set.Ici (R - R')) ≤ Bin(u, p).real (Set.Ici (u - R')) := by
  let U₁ : Finset (Fin R) := Finset.map ⟨Fin.castLE huR, Fin.castLE_injective huR⟩ Finset.univ
  have hcard₁ : U₁.card = u := by simp [U₁]
  have hcard_compl : U₁ᶜ.card = R - u := by
    rw [Finset.card_compl, Fintype.card_fin, hcard₁]
  have hlawR := hasLaw_card_filter_colMeasure R p Finset.univ
  have hlawU := hasLaw_card_filter_colMeasure R p U₁
  rw [Finset.card_fin R] at hlawR
  rw [hcard₁] at hlawU
  change Bin(R, p).real {x | R - R' ≤ x} ≤ Bin(u, p).real {x | u - R' ≤ x}
  rw [← hlawR.measureReal_eq measurableSet_Ici, ← hlawU.measureReal_eq measurableSet_Ici]
  refine measureReal_mono fun c hc ↦ ?_
  let S : Finset (Fin R) := Finset.univ.filter fun i : Fin R ↦ i ∈ Finset.univ ∧ c i = 1
  let S₁ : Finset (Fin R) := Finset.univ.filter fun i : Fin R ↦ i ∈ U₁ ∧ c i = 1
  let S₂ : Finset (Fin R) := Finset.univ.filter fun i : Fin R ↦ i ∉ U₁ ∧ c i = 1
  have hS_eq : S = S₁ ∪ S₂ := by
    ext i; simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
    (Finset.mem_filter.mp hi₂).2.1 (Finset.mem_filter.mp hi₁).2.1
  have hS_card : S.card = S₁.card + S₂.card := by rw [hS_eq, Finset.card_union_of_disjoint hdisj]
  have hS₂_le : S₂.card ≤ R - u := hcard_compl ▸ Finset.card_le_card fun i hi ↦
    Finset.mem_compl.mpr (Finset.mem_filter.mp hi).2.1
  change R - R' ≤ S.card at hc
  change u - R' ≤ S₁.card
  omega

private lemma blockGreedy_fail_fiber_bound {m n K t : ℕ} {p : unitInterval} {f : ℕ → ℕ}
    {q_step : ℝ} (hdiv : 0 < n / K) (ht : t < K)
    (hf_prob : q_step ≤ Bin(m - ∑ s ∈ Finset.range t, f s, p).real (Set.Ici (f t)))
    (π : Equiv.Perm (Fin n))
    (g : ((Finset.range t).biUnion (blockOfPerm n K π)) → Fin m → Fin 2) :
    let P := bernoulliMatrixMeasure m n p
    let R_target : ℕ → ℕ := fun r ↦ m - ∑ s ∈ Finset.range r, f s
    let PrevCols : Finset (Fin n) := (Finset.range t).biUnion (blockOfPerm n K π)
    let FailAt : Set (Matrix (Fin m) (Fin n) (Fin 2)) :=
      {A | (blockGreedyUncoveredAt A K π t).card ≤ R_target t ∧
        R_target (t + 1) < (blockGreedyUncoveredAt A K π (t + 1)).card}
    let Fiber : Set (Matrix (Fin m) (Fin n) (Fin 2)) :=
      {A | (fun (j : PrevCols) (i : Fin m) ↦ A i j.1) = g}
    P.real (FailAt ∩ Fiber) ≤ P.real Fiber * Real.exp (-((n / K : ℕ) : ℝ) * q_step) := by
  intro P R_target PrevCols FailAt Fiber
  let NewBlock : Finset (Fin n) := blockOfPerm n K π t
  have hNewCard : NewBlock.card = n / K := card_blockOfPerm π ht
  have hdisj : Disjoint PrevCols NewBlock := by
    rw [Finset.disjoint_biUnion_left]
    exact fun s hs ↦ disjoint_blockOfPerm π (ne_of_lt (Finset.mem_range.mp hs))
  let repA : Matrix (Fin m) (Fin n) (Fin 2) :=
    Matrix.of fun i j ↦ if hj : j ∈ PrevCols then g ⟨j, hj⟩ i else 0
  let U_g : Finset (Fin m) := blockGreedyUncoveredAt repA K π t
  have hU_eq : ∀ A ∈ Fiber, blockGreedyUncoveredAt A K π t = U_g := by
    intro A hA
    refine blockGreedyUncoveredAt_congr_of_agree K π t fun j hj i ↦ ?_
    have hA' : (fun (j' : PrevCols) (i' : Fin m) ↦ A i' j'.1) = g := hA
    change j ∈ PrevCols at hj
    have hgj : A i j = g ⟨j, hj⟩ i := congrFun (congrFun hA' ⟨j, hj⟩) i
    simp only [repA, Matrix.of_apply, hj, ↓reduceDIte, hgj]
  by_cases hrange : R_target (t + 1) < U_g.card ∧ U_g.card ≤ R_target t
  · have hsub : FailAt ∩ Fiber ⊆ Fiber ∩ ⋂ j ∈ NewBlock,
        {A | (inclusionSet A j ∩ U_g).card < U_g.card - R_target (t + 1)} := by
      intro A ⟨⟨_, hfail⟩, hmem⟩
      refine ⟨hmem, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
      have hsucc := card_blockGreedyUncoveredAt_succ_le A π hdiv ht hj
      rw [hU_eq A hmem] at hsucc
      change (inclusionSet A j ∩ U_g).card < U_g.card - R_target (t + 1)
      omega
    let colMap (j : Fin n) (A : Matrix (Fin m) (Fin n) (Fin 2)) (i : Fin m) : Fin 2 := A i j
    let sets : Fin n → Set (Fin m → Fin 2) := fun j ↦
      if hj : j ∈ PrevCols then {g ⟨j, hj⟩}
      else {c : Fin m → Fin 2 |
        (Finset.univ.filter (fun i ↦ c i = 1) ∩ U_g).card < U_g.card - R_target (t + 1)}
    have heq_inter : Fiber ∩ ⋂ j ∈ NewBlock,
          {A | (inclusionSet A j ∩ U_g).card < U_g.card - R_target (t + 1)} =
        ⋂ j ∈ PrevCols ∪ NewBlock, colMap j ⁻¹' sets j := by
      ext A
      simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union, Set.mem_preimage, Fiber,
        Set.mem_ofPred_eq, colMap]
      constructor
      · rintro ⟨hmem, hnew⟩ j (hj | hj)
        · simp only [sets, hj, ↓reduceDIte, Set.mem_singleton_iff]
          funext i
          exact congrFun (congrFun hmem ⟨j, hj⟩) i
        · have hnot : j ∉ PrevCols := Finset.disjoint_right.mp hdisj hj
          simp only [sets, hnot, ↓reduceDIte, Set.mem_ofPred_eq]
          have hinc : Finset.univ.filter (fun i ↦ A i j = 1) ∩ U_g =
              inclusionSet A j ∩ U_g := by
            ext i; simp [mem_inclusionSet_iff]
          rw [hinc]
          exact hnew j hj
      · intro h
        refine ⟨?_, fun j hj ↦ ?_⟩
        · funext ⟨j, hj⟩ i
          have hj' := h j (Or.inl hj)
          simp only [sets, hj, ↓reduceDIte, Set.mem_singleton_iff] at hj'
          exact congrFun hj' i
        · have hj' := h j (Or.inr hj)
          have hnot : j ∉ PrevCols := Finset.disjoint_right.mp hdisj hj
          simp only [sets, hnot, ↓reduceDIte, Set.mem_ofPred_eq] at hj'
          have hinc : inclusionSet A j ∩ U_g = Finset.univ.filter (fun i ↦ A i j = 1) ∩ U_g := by
            ext i; simp [mem_inclusionSet_iff]
          rw [hinc]
          exact hj'
    have hfiber_eq : Fiber = ⋂ j ∈ PrevCols, colMap j ⁻¹' sets j := by
      ext A
      simp only [Fiber, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, colMap]
      constructor
      · intro h j hj
        simp only [sets, hj, ↓reduceDIte, Set.mem_singleton_iff]
        funext i; exact congrFun (congrFun h ⟨j, hj⟩) i
      · intro h; funext ⟨j, hj⟩ i
        have hj' := h j hj
        simp only [sets, hj, ↓reduceDIte, Set.mem_singleton_iff] at hj'
        exact congrFun hj' i
    have hind_all := (iIndepFun_col m n p).measure_inter_preimage_eq_mul (PrevCols ∪ NewBlock)
      (sets := sets) (fun _ _ ↦ MeasurableSet.of_discrete)
    have hind_prev := (iIndepFun_col m n p).measure_inter_preimage_eq_mul PrevCols
      (sets := sets) (fun _ _ ↦ MeasurableSet.of_discrete)
    have hmeas_prod : P (Fiber ∩ ⋂ j ∈ NewBlock,
          {A | (inclusionSet A j ∩ U_g).card < U_g.card - R_target (t + 1)}) =
        P Fiber * ∏ j ∈ NewBlock,
          P {A | (inclusionSet A j ∩ U_g).card < U_g.card - R_target (t + 1)} := by
      rw [heq_inter, hind_all, Finset.prod_union hdisj, ← hind_prev, ← hfiber_eq]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hnot : j ∉ PrevCols := Finset.disjoint_right.mp hdisj hj
      congr 1; ext A
      have hinc : inclusionSet A j ∩ U_g = Finset.univ.filter (fun i ↦ A i j = 1) ∩ U_g := by
        ext i; simp [mem_inclusionSet_iff]
      simp [sets, hnot, hinc]
    have hreal_prod : P.real (Fiber ∩ ⋂ j ∈ NewBlock,
          {A | (inclusionSet A j ∩ U_g).card < U_g.card - R_target (t + 1)}) =
        P.real Fiber * ∏ j ∈ NewBlock,
          P.real {A | (inclusionSet A j ∩ U_g).card < U_g.card - R_target (t + 1)} := by
      simp only [measureReal_def, hmeas_prod, ENNReal.toReal_mul, ENNReal.toReal_prod]
    have hR_step : R_target (t + 1) = R_target t - f t := by
      simp only [R_target, Finset.sum_range_succ, Nat.sub_add_eq]
    have hdef_le : R_target t - R_target (t + 1) ≤ f t := by
      rw [hR_step]; omega
    have htail_j : ∀ j ∈ NewBlock,
        P.real {A | (inclusionSet A j ∩ U_g).card < U_g.card - R_target (t + 1)} ≤
          Real.exp (-q_step) := by
      intro j _
      have hlaw := (hasLaw_card_inclusionSet_inter m n p j U_g).measureReal_eq
        (p := fun k ↦ k < U_g.card - R_target (t + 1)) measurableSet_Iio
      have hcompl : (Set.Iio (U_g.card - R_target (t + 1))) =
          (Set.Ici (U_g.card - R_target (t + 1)))ᶜ := by
        ext x; simp only [Set.mem_Iio, Set.mem_compl_iff, Set.mem_Ici, not_le]
      have hbin_mono := binomial_real_Ici_sub_mono_left hrange.1.le hrange.2 p
      have hbin_ft : Bin(R_target t, p).real (Set.Ici (f t)) ≤
          Bin(R_target t, p).real (Set.Ici (R_target t - R_target (t + 1))) :=
        measureReal_mono (Set.Ici_subset_Ici.mpr hdef_le)
      have hq_le : q_step ≤ Bin(U_g.card, p).real (Set.Ici (U_g.card - R_target (t + 1))) :=
        hf_prob.trans (hbin_ft.trans hbin_mono)
      change P.real {A | (inclusionSet A j ∩ U_g).card < U_g.card - R_target (t + 1)} ≤
        Real.exp (-q_step)
      dsimp only [P]
      rw [hlaw]
      change Bin(U_g.card, p).real (Set.Iio (U_g.card - R_target (t + 1))) ≤ Real.exp (-q_step)
      rw [hcompl, probReal_compl_eq_one_sub measurableSet_Ici]
      linarith [Real.add_one_le_exp (-q_step)]
    calc
      P.real (FailAt ∩ Fiber)
        ≤ P.real (Fiber ∩ ⋂ j ∈ NewBlock,
            {A | (inclusionSet A j ∩ U_g).card < U_g.card - R_target (t + 1)}) :=
          measureReal_mono hsub (measure_ne_top P _)
      _ = P.real Fiber * ∏ j ∈ NewBlock,
            P.real {A | (inclusionSet A j ∩ U_g).card < U_g.card - R_target (t + 1)} := hreal_prod
      _ ≤ P.real Fiber * ∏ _j ∈ NewBlock, Real.exp (-q_step) := by
          refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          exact Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) htail_j
      _ = P.real Fiber * Real.exp (-((n / K : ℕ) : ℝ) * q_step) := by
          rw [Finset.prod_const, hNewCard, ← Real.exp_nat_mul]
          congr 2; ring
  · have hemp : FailAt ∩ Fiber = ∅ := by
      ext A; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro ⟨hle, hgt⟩ hmem
      obtain ⟨j₀, hj₀⟩ : NewBlock.Nonempty := Finset.card_pos.mp (hNewCard.symm ▸ hdiv)
      have hsucc := card_blockGreedyUncoveredAt_succ_le A π hdiv ht hj₀
      rw [hU_eq A hmem] at hle hsucc
      exact hrange ⟨lt_of_lt_of_le hgt (hsucc.trans (Nat.sub_le _ _)), hle⟩
    rw [hemp, measureReal_empty]
    exact mul_nonneg measureReal_nonneg (Real.exp_nonneg _)

/-- Abstract `BlockGreedy` upper-tail inequality across every permutation `π`: if `1 ≤ K`,
`4 * K ≤ n`, `m - ∑_{t < K} f t ≤ K`, and
`q_step ≤ Bin(m - ∑_{s < t} f s, p).real (Set.Ici (f t))` for each `t < K` with `0 ≤ q_step`,
then `ℙ(IsIPFeasible A ∧ 2 * K < valBGr A K π) ≤ K * exp (-⌊n / K⌋ * q_step)`. -/
theorem measureReal_valBGr_gt_two_mul_le {m n K : ℕ} {p : unitInterval} {f : ℕ → ℕ}
    {q_step : ℝ} (hK : 1 ≤ K) (hdiv : 4 * K ≤ n)
    (hf_end : m - ∑ t ∈ Finset.range K, f t ≤ K)
    (hf_prob : ∀ t < K,
      q_step ≤ Bin(m - ∑ s ∈ Finset.range t, f s, p).real (Set.Ici (f t)))
    (_hq_nn : 0 ≤ q_step) (π : Equiv.Perm (Fin n)) :
    (bernoulliMatrixMeasure m n p).real
        {A | IsIPFeasible A ∧ (2 * K : ℝ≥0∞) < valBGr A K π} ≤
      (K : ℝ) * Real.exp (-((n / K : ℕ) : ℝ) * q_step) := by
  let P := bernoulliMatrixMeasure m n p
  let R_target : ℕ → ℕ := fun r ↦ m - ∑ s ∈ Finset.range r, f s
  let FailAt : ℕ → Set (Matrix (Fin m) (Fin n) (Fin 2)) := fun t ↦
    {A | (blockGreedyUncoveredAt A K π t).card ≤ R_target t ∧
      R_target (t + 1) < (blockGreedyUncoveredAt A K π (t + 1)).card}
  have hdiv_pos : 0 < n / K := Nat.div_pos (by omega) hK
  have hsub : {A | IsIPFeasible A ∧ (2 * K : ℝ≥0∞) < valBGr A K π} ⊆
      ⋃ t ∈ Finset.range K, FailAt t := by
    intro A ⟨hfeas, hgt⟩
    by_contra hno
    rw [Set.mem_iUnion₂] at hno
    push Not at hno
    have htrack : ∀ t ≤ K, (blockGreedyUncoveredAt A K π t).card ≤ R_target t := by
      intro t ht
      induction t with
      | zero => simp [R_target]
      | succ t ih =>
          have ht_K : t < K := Nat.lt_of_succ_le ht
          have ih' := ih ht_K.le
          have hnot := hno t (Finset.mem_range.mpr ht_K)
          change ¬ ((blockGreedyUncoveredAt A K π t).card ≤ R_target t ∧
            R_target (t + 1) < (blockGreedyUncoveredAt A K π (t + 1)).card) at hnot
          push Not at hnot
          exact hnot ih'
    have hK_le := (htrack K le_rfl).trans hf_end
    have hsteps : blockGreedySteps A K π ≤ 2 * K :=
      (blockGreedySteps_le_add_card_uncovered A K π).trans (by omega)
    have hval : valBGr A K π ≤ (2 * K : ℝ≥0∞) := by
      rw [valBGr_of_isIPFeasible K π hfeas]
      exact_mod_cast hsteps
    exact not_lt_of_ge hval hgt
  have hstep_bound : ∀ t < K, P.real (FailAt t) ≤ Real.exp (-((n / K : ℕ) : ℝ) * q_step) := by
    intro t ht
    let PrevCols : Finset (Fin n) := (Finset.range t).biUnion (blockOfPerm n K π)
    let prevFun (A : Matrix (Fin m) (Fin n) (Fin 2)) : PrevCols → Fin m → Fin 2 :=
      fun j i ↦ A i j.1
    let Fiber (g : PrevCols → Fin m → Fin 2) : Set (Matrix (Fin m) (Fin n) (Fin 2)) :=
      {A | prevFun A = g}
    have hfail_eq : FailAt t =
        ⋃ g ∈ (Finset.univ : Finset (PrevCols → Fin m → Fin 2)), FailAt t ∩ Fiber g := by
      ext A; simp [Fiber]
    have hdisj_fail : Set.PairwiseDisjoint
        ((Finset.univ : Finset (PrevCols → Fin m → Fin 2)) : Set (PrevCols → Fin m → Fin 2))
        (fun g ↦ FailAt t ∩ Fiber g) := by
      intro g₁ _ g₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro A ⟨_, h₁⟩ ⟨_, h₂⟩
      exact hne (h₁.symm.trans h₂)
    have hpre_eq : prevFun ⁻¹' ((Finset.univ : Finset (PrevCols → Fin m → Fin 2)) :
          Set (PrevCols → Fin m → Fin 2)) = Set.univ := by
      ext A; simp
    have hsum_fibers : ∑ g : PrevCols → Fin m → Fin 2, P.real (Fiber g) = 1 := by
      have h := sum_measureReal_preimage_singleton (μ := P) (f := prevFun)
        Finset.univ (fun _ _ ↦ MeasurableSet.of_discrete) (fun _ _ ↦ measure_ne_top P _)
      rw [hpre_eq, probReal_univ] at h
      simpa [Fiber, Set.preimage] using h
    calc
      P.real (FailAt t)
        = ∑ g ∈ (Finset.univ : Finset (PrevCols → Fin m → Fin 2)),
            P.real (FailAt t ∩ Fiber g) := by
          conv_lhs => rw [hfail_eq]
          exact measureReal_biUnion_finset hdisj_fail (fun _ _ ↦ MeasurableSet.of_discrete)
            (fun _ _ ↦ measure_ne_top P _)
      _ ≤ ∑ g ∈ (Finset.univ : Finset (PrevCols → Fin m → Fin 2)),
            P.real (Fiber g) * Real.exp (-((n / K : ℕ) : ℝ) * q_step) :=
          Finset.sum_le_sum fun g _ ↦
            blockGreedy_fail_fiber_bound hdiv_pos ht (hf_prob t ht) π g
      _ = (∑ g : PrevCols → Fin m → Fin 2, P.real (Fiber g)) *
            Real.exp (-((n / K : ℕ) : ℝ) * q_step) := (Finset.sum_mul _ _ _).symm
      _ = Real.exp (-((n / K : ℕ) : ℝ) * q_step) := by rw [hsum_fibers, one_mul]
  calc
    P.real {A | IsIPFeasible A ∧ (2 * K : ℝ≥0∞) < valBGr A K π}
      ≤ P.real (⋃ t ∈ Finset.range K, FailAt t) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ t ∈ Finset.range K, P.real (FailAt t) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _t ∈ Finset.range K, Real.exp (-((n / K : ℕ) : ℝ) * q_step) :=
        Finset.sum_le_sum fun t ht ↦ hstep_bound t (Finset.mem_range.mp ht)
    _ = (K : ℝ) * Real.exp (-((n / K : ℕ) : ℝ) * q_step) := by
        simp [Finset.sum_const, nsmul_eq_mul]

private lemma eventually_const_mul_log_le_rpow {A η : ℝ} (hA : 0 < A) (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop, A * Real.log (n : ℝ) ≤ (n : ℝ) ^ η := by
  let θ : ℝ := η / 2
  have hθ : 0 < θ := half_pos hη
  have hrpow_top : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ θ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 1, hrpow_top.eventually_ge_atTop (A / θ)]
    with n hn1 hu
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ θ / θ := by
    have h1 : Real.log ((n : ℝ) ^ θ) ≤ (n : ℝ) ^ θ - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos θ)
    rw [Real.log_rpow hn_pos] at h1
    rw [le_div_iff₀ hθ, mul_comm]
    linarith
  have hmul : A * Real.log (n : ℝ) ≤ (A / θ) * (n : ℝ) ^ θ := by
    calc
      A * Real.log (n : ℝ) ≤ A * ((n : ℝ) ^ θ / θ) := mul_le_mul_of_nonneg_left hlog hA.le
      _ = (A / θ) * (n : ℝ) ^ θ := by ring
  have hsq : (n : ℝ) ^ θ * (n : ℝ) ^ θ = (n : ℝ) ^ η := by
    rw [← Real.rpow_add hn_pos]
    congr 1; dsimp [θ]; ring
  exact hmul.trans ((mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq hsq)

/-- Asymptotic high-probability wrapper for `BlockGreedy`: under `IsBernoulliHSRegime m p δ`
with `0 < ε' < (1 - δ) / 2`, if eventually `1 ≤ K n ≤ C n^δ log n`,
`m n - ∑_{t < K n} f n t ≤ K n`, and
`n^{-ε'} ≤ Bin(m n - ∑_{s < t} f n s, p n).real (Set.Ici (f n t))` for all `t < K n`, then
eventually for every permutation `π : Equiv.Perm (Fin n)`,
`1 - exp (-n^{1 - δ - 3 ε'}) ≤ ℙ(valBGr A (K n) π ≤ 2 K n)`. -/
theorem measureReal_valBGr_gt_two_mul_le_exp_of_targets
    {m K : ℕ → ℕ} {p : ℕ → unitInterval} {f : ℕ → ℕ → ℕ} {δ ε' C : ℝ}
    (hreg : IsBernoulliHSRegime m p δ) (hε'0 : 0 < ε') (hε'1 : ε' < (1 - δ) / 2)
    (hK_ge : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ K n)
    (hK_le : ∀ᶠ n : ℕ in Filter.atTop, (K n : ℝ) ≤ C * (n : ℝ) ^ δ * Real.log (n : ℝ))
    (hf_end : ∀ᶠ n : ℕ in Filter.atTop, m n - ∑ t ∈ Finset.range (K n), f n t ≤ K n)
    (hf_prob : ∀ᶠ n : ℕ in Filter.atTop, ∀ t < K n,
      (n : ℝ) ^ (-ε') ≤ Bin(m n - ∑ s ∈ Finset.range t, f n s, p n).real (Set.Ici (f n t))) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ π : Equiv.Perm (Fin n),
      1 - Real.exp (-((n : ℝ) ^ (1 - δ - 3 * ε'))) ≤
        (bernoulliMatrixMeasure (m n) n (p n)).real
          {A | valBGr A (K n) π ≤ ENNReal.ofReal (2 * (K n : ℝ))} := by
  have hC_pos : 0 < C := by
    obtain ⟨N₀, hN₀_ge, hK0_ge, hK0_le⟩ :=
      ((Filter.eventually_ge_atTop 2).and (hK_ge.and hK_le)).exists
    have hlog_pos : 0 < Real.log (N₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₀))
    have hden_pos : 0 < (N₀ : ℝ) ^ δ * Real.log (N₀ : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos (by positivity) δ) hlog_pos
    have hK0_pos : (0 : ℝ) < (K N₀ : ℝ) := by exact_mod_cast hK0_ge
    nlinarith
  obtain ⟨c, hc_pos, hfeas_ev⟩ := exists_pos_measureReal_isIPFeasible hreg
  have hδ_pos : 0 < δ := hreg.δ_pos
  have h1δ_pos : 0 < 1 - δ - 2 * ε' := by linarith
  have h1δ_full : 0 < 1 - δ := sub_pos.mpr hreg.δ_lt_one
  have hrpow1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - δ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop h1δ_full).comp tendsto_natCast_atTop_atTop
  have hrpow2 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 * ε')) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have hrpow3 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ε') Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hε'0).comp tendsto_natCast_atTop_atTop
  have hrpow4 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - δ - 2 * ε'))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop h1δ_pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 2, hK_ge, hK_le, hf_end, hf_prob, hfeas_ev,
    eventually_const_mul_log_le_rpow (by positivity : 0 < 4 * C) h1δ_full,
    eventually_const_mul_log_le_rpow (by positivity : 0 < 2 * C) hε'0,
    eventually_const_mul_log_le_rpow (by positivity : 0 < 4 * (δ + 1)) h1δ_pos,
    hrpow1.eventually_ge_atTop (2 * Real.log 2 / c),
    hrpow2.eventually_ge_atTop (2 / c),
    hrpow3.eventually_ge_atTop 2,
    hrpow4.eventually_ge_atTop (4 * |Real.log (2 * C)|)]
    with n hn2 hKn_ge hKn_le hfn_end hfn_prob hfeas_n hlog_div hlog_eps hlog_abs
      hr1 hr2 hr3 hr4
  intro π
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hK_pos_real : (0 : ℝ) < (K n : ℝ) := by exact_mod_cast hKn_ge
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h4K : 4 * K n ≤ n := by
    have hmul_eq : (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ δ = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
    have h4K_real : (4 * K n : ℝ) ≤ (n : ℝ) := by
      calc
        (4 * K n : ℝ) ≤ 4 * (C * (n : ℝ) ^ δ * Real.log (n : ℝ)) := by linarith
        _ = (4 * C * Real.log (n : ℝ)) * (n : ℝ) ^ δ := by ring
        _ ≤ (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ δ :=
            mul_le_mul_of_nonneg_right hlog_div (by positivity)
        _ = (n : ℝ) := hmul_eq
    exact_mod_cast h4K_real
  have hq_nn : 0 ≤ (n : ℝ) ^ (-ε') := by positivity
  have hBGr_tail := measureReal_valBGr_gt_two_mul_le hKn_ge h4K hfn_end hfn_prob hq_nn π
  have hP_feas : (bernoulliMatrixMeasure (m n) n (p n)).real {A | IsIPFeasible A}ᶜ ≤
      Real.exp (-c * (n : ℝ) ^ (1 - δ)) := by
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]; linarith
  have hsub_compl :
      {A : Matrix (Fin (m n)) (Fin n) (Fin 2) |
          valBGr A (K n) π ≤ ENNReal.ofReal (2 * (K n : ℝ))}ᶜ ⊆
      {A | IsIPFeasible A}ᶜ ∪
        {A | IsIPFeasible A ∧ (2 * K n : ℝ≥0∞) < valBGr A (K n) π} := by
    intro A hA
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hA
    have hofReal : ENNReal.ofReal (2 * (K n : ℝ)) = (2 * K n : ℝ≥0∞) := by
      rw [← Nat.cast_two, ← Nat.cast_mul, ENNReal.ofReal_natCast]; norm_cast
    rw [hofReal] at hA
    by_cases hfeas : IsIPFeasible A
    · exact Or.inr ⟨hfeas, hA⟩
    · exact Or.inl hfeas
  have hdiv_ge : (n : ℝ) / (2 * (K n : ℝ)) ≤ ((n / K n : ℕ) : ℝ) := by
    have hlt_nat : n < K n * (n / K n + 1) := Nat.lt_mul_div_succ n (by omega : 0 < K n)
    have hlt_real : (n : ℝ) < (K n : ℝ) * (((n / K n : ℕ) : ℝ) + 1) := by exact_mod_cast hlt_nat
    have h1 : (n : ℝ) / (K n : ℝ) - 1 < ((n / K n : ℕ) : ℝ) := by
      have hlt' : (n : ℝ) < (((n / K n : ℕ) : ℝ) + 1) * (K n : ℝ) := by linarith
      have := (div_lt_iff₀ hK_pos_real).mpr hlt'
      linarith
    have h2 : (n : ℝ) / (2 * (K n : ℝ)) ≤ (n : ℝ) / (K n : ℝ) - 1 := by
      have h2K : 2 * (K n : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * K n ≤ n)
      rw [div_sub_one hK_pos_real.ne', le_div_iff₀ (by positivity)]
      have hfrac : (n : ℝ) / (2 * (K n : ℝ)) * (K n : ℝ) = (n : ℝ) / 2 := by
        field_simp [hK_pos_real.ne']
      nlinarith
    exact h2.trans h1.le
  have hexp_arg : (n : ℝ) ^ (1 - δ - 2 * ε') ≤ ((n / K n : ℕ) : ℝ) * (n : ℝ) ^ (-ε') := by
    have hmul_rpow : (n : ℝ) ^ (1 - δ - 2 * ε') * (2 * C * Real.log (n : ℝ)) * (n : ℝ) ^ δ =
        (n : ℝ) ^ (1 - 2 * ε') * (2 * C * Real.log (n : ℝ)) := by
      calc
        (n : ℝ) ^ (1 - δ - 2 * ε') * (2 * C * Real.log (n : ℝ)) * (n : ℝ) ^ δ
          = ((n : ℝ) ^ (1 - δ - 2 * ε') * (n : ℝ) ^ δ) * (2 * C * Real.log (n : ℝ)) := by ring
        _ = (n : ℝ) ^ (1 - 2 * ε') * (2 * C * Real.log (n : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; congr 2; ring
    have h12 : (n : ℝ) ^ (1 - δ - 2 * ε') ≤
        (n : ℝ) / (2 * C * (n : ℝ) ^ δ * Real.log (n : ℝ)) * (n : ℝ) ^ (-ε') := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc
        (n : ℝ) ^ (1 - δ - 2 * ε') * (2 * C * (n : ℝ) ^ δ * Real.log (n : ℝ))
          = (n : ℝ) ^ (1 - 2 * ε') * (2 * C * Real.log (n : ℝ)) := by
              rw [← hmul_rpow]; ring
        _ ≤ (n : ℝ) ^ (1 - 2 * ε') * (n : ℝ) ^ ε' :=
            mul_le_mul_of_nonneg_left hlog_eps (by positivity)
        _ = (n : ℝ) ^ (1 - ε') := by rw [← Real.rpow_add hn_pos]; congr 1; ring
        _ = (n : ℝ) * (n : ℝ) ^ (-ε') := by
            rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one]
    have hdiv_K : (n : ℝ) / (2 * C * (n : ℝ) ^ δ * Real.log (n : ℝ)) ≤
        (n : ℝ) / (2 * (K n : ℝ)) :=
      div_le_div_of_nonneg_left hn_pos.le (by positivity) (by linarith)
    exact h12.trans (mul_le_mul_of_nonneg_right (hdiv_K.trans hdiv_ge) hq_nn)
  have hterm1 : Real.exp (-c * (n : ℝ) ^ (1 - δ)) ≤
      (1 / 2 : ℝ) * Real.exp (-((n : ℝ) ^ (1 - δ - 3 * ε'))) := by
    have hlog2_le : Real.log 2 ≤ (c / 2) * (n : ℝ) ^ (1 - δ) := by
      have := mul_le_mul_of_nonneg_left hr1 (half_pos hc_pos).le
      nlinarith [show (c / 2) * (2 * Real.log 2 / c) = Real.log 2 by field_simp [hc_pos.ne']]
    have hrpow_le : (n : ℝ) ^ (1 - δ - 3 * ε') ≤ (c / 2) * (n : ℝ) ^ (1 - δ) := by
      have hmul : (n : ℝ) ^ (1 - δ - 3 * ε') * (2 / c) ≤
          (n : ℝ) ^ (1 - δ - 3 * ε') * (n : ℝ) ^ (3 * ε') :=
        mul_le_mul_of_nonneg_left hr2 (by positivity)
      rw [← Real.rpow_add hn_pos, show 1 - δ - 3 * ε' + 3 * ε' = 1 - δ by ring] at hmul
      nlinarith [mul_le_mul_of_nonneg_left hmul (half_pos hc_pos).le,
        show (c / 2) * ((n : ℝ) ^ (1 - δ - 3 * ε') * (2 / c)) =
          (n : ℝ) ^ (1 - δ - 3 * ε') by field_simp [hc_pos.ne']]
    calc
      Real.exp (-c * (n : ℝ) ^ (1 - δ))
        ≤ Real.exp (-Real.log 2 - (n : ℝ) ^ (1 - δ - 3 * ε')) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-Real.log 2) * Real.exp (-((n : ℝ) ^ (1 - δ - 3 * ε'))) := by
          rw [sub_eq_add_neg, Real.exp_add]
      _ = (1 / 2 : ℝ) * Real.exp (-((n : ℝ) ^ (1 - δ - 3 * ε'))) := by
          rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  have hterm2 : (K n : ℝ) * Real.exp (-((n / K n : ℕ) : ℝ) * (n : ℝ) ^ (-ε')) ≤
      (1 / 2 : ℝ) * Real.exp (-((n : ℝ) ^ (1 - δ - 3 * ε'))) := by
    have hlog_n_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
      (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    have hpre_le : 2 * C * (n : ℝ) ^ δ * Real.log (n : ℝ) ≤ 2 * C * (n : ℝ) ^ (δ + 1) := by
      have hmul : (n : ℝ) ^ δ * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_n_le (by positivity)
      rw [show (n : ℝ) ^ (δ + 1) = (n : ℝ) ^ δ * (n : ℝ) by
        rw [Real.rpow_add hn_pos, Real.rpow_one]]
      nlinarith
    have hlog_pre : Real.log (2 * C * (n : ℝ) ^ δ * Real.log (n : ℝ)) ≤
        (1 / 2 : ℝ) * (n : ℝ) ^ (1 - δ - 2 * ε') := by
      have hpos1 : 0 < 2 * C * (n : ℝ) ^ δ * Real.log (n : ℝ) := by positivity
      calc
        Real.log (2 * C * (n : ℝ) ^ δ * Real.log (n : ℝ))
          ≤ Real.log (2 * C * (n : ℝ) ^ (δ + 1)) := Real.log_le_log hpos1 hpre_le
        _ = Real.log (2 * C) + (δ + 1) * Real.log (n : ℝ) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hn_pos]
        _ ≤ |Real.log (2 * C)| + (1 / 4 : ℝ) * (n : ℝ) ^ (1 - δ - 2 * ε') := by
            linarith [le_abs_self (Real.log (2 * C)), hlog_abs]
        _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 - δ - 2 * ε') := by linarith
    have hrpow_sub : (n : ℝ) ^ (1 - δ - 3 * ε') ≤
        (1 / 2 : ℝ) * (n : ℝ) ^ (1 - δ - 2 * ε') := by
      have hmul := mul_le_mul_of_nonneg_left hr3 (by positivity : 0 ≤ (n : ℝ) ^ (1 - δ - 3 * ε'))
      rw [← Real.rpow_add hn_pos, show 1 - δ - 3 * ε' + ε' = 1 - δ - 2 * ε' by ring] at hmul
      linarith
    have hprod_le : (2 * C * (n : ℝ) ^ δ * Real.log (n : ℝ)) *
        Real.exp (-((n : ℝ) ^ (1 - δ - 2 * ε'))) ≤ Real.exp (-((n : ℝ) ^ (1 - δ - 3 * ε'))) := by
      have hpos1 : 0 < 2 * C * (n : ℝ) ^ δ * Real.log (n : ℝ) := by positivity
      calc
        (2 * C * (n : ℝ) ^ δ * Real.log (n : ℝ)) * Real.exp (-((n : ℝ) ^ (1 - δ - 2 * ε')))
          = Real.exp (Real.log (2 * C * (n : ℝ) ^ δ * Real.log (n : ℝ))) *
              Real.exp (-((n : ℝ) ^ (1 - δ - 2 * ε'))) := by rw [Real.exp_log hpos1]
        _ = Real.exp (Real.log (2 * C * (n : ℝ) ^ δ * Real.log (n : ℝ)) -
              (n : ℝ) ^ (1 - δ - 2 * ε')) := by rw [← Real.exp_add, ← sub_eq_add_neg]
        _ ≤ Real.exp (-((n : ℝ) ^ (1 - δ - 3 * ε'))) := Real.exp_le_exp.mpr (by linarith)
    calc
      (K n : ℝ) * Real.exp (-((n / K n : ℕ) : ℝ) * (n : ℝ) ^ (-ε'))
        ≤ (C * (n : ℝ) ^ δ * Real.log (n : ℝ)) *
            Real.exp (-((n : ℝ) ^ (1 - δ - 2 * ε'))) :=
          mul_le_mul hKn_le (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _)
            (by positivity)
      _ ≤ (1 / 2 : ℝ) * Real.exp (-((n : ℝ) ^ (1 - δ - 3 * ε'))) := by linarith
  have hcompl_eq : (bernoulliMatrixMeasure (m n) n (p n)).real
        {A | valBGr A (K n) π ≤ ENNReal.ofReal (2 * (K n : ℝ))}ᶜ =
      1 - (bernoulliMatrixMeasure (m n) n (p n)).real
        {A | valBGr A (K n) π ≤ ENNReal.ofReal (2 * (K n : ℝ))} :=
    probReal_compl_eq_one_sub MeasurableSet.of_discrete
  have hcompl_le : (bernoulliMatrixMeasure (m n) n (p n)).real
        {A | valBGr A (K n) π ≤ ENNReal.ofReal (2 * (K n : ℝ))}ᶜ ≤
      Real.exp (-((n : ℝ) ^ (1 - δ - 3 * ε'))) :=
    calc
      (bernoulliMatrixMeasure (m n) n (p n)).real
          {A | valBGr A (K n) π ≤ ENNReal.ofReal (2 * (K n : ℝ))}ᶜ
        ≤ (bernoulliMatrixMeasure (m n) n (p n)).real ({A | IsIPFeasible A}ᶜ ∪
            {A | IsIPFeasible A ∧ (2 * K n : ℝ≥0∞) < valBGr A (K n) π}) :=
          measureReal_mono hsub_compl
      _ ≤ (bernoulliMatrixMeasure (m n) n (p n)).real {A | IsIPFeasible A}ᶜ +
            (bernoulliMatrixMeasure (m n) n (p n)).real
              {A | IsIPFeasible A ∧ (2 * K n : ℝ≥0∞) < valBGr A (K n) π} :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-c * (n : ℝ) ^ (1 - δ)) +
            (K n : ℝ) * Real.exp (-((n / K n : ℕ) : ℝ) * (n : ℝ) ^ (-ε')) :=
          add_le_add hP_feas hBGr_tail
      _ ≤ Real.exp (-((n : ℝ) ^ (1 - δ - 3 * ε'))) := by linarith
  linarith

end BlockGreedyTailEngine

end Papers.arxiv_2305_05565
