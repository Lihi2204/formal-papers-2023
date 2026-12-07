module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Pablo Burgard, Maria Eduarda Pinheiro,
   Martin Schmidt, "Mixed-Integer Quadratic Optimization and Iterative Clustering Techniques for
   Semi-Supervised Support Vector Machines", arXiv:2303.12532, https://arxiv.org/abs/2303.12532.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import Papers.arxiv_2303_12532.ReClustering

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Improved Re-Clustering Method (IRCM) and Adaptive Big-$M$ Updates

Formalizes Section 4 (`further-improvements.tex`) of Burgard, Pinheiro, and Schmidt,
*Mixed-Integer Quadratic Optimization and Iterative Clustering Techniques for Semi-Supervised
Support Vector Machines* (`arXiv:2303.12532`), using standard Lean axioms:

1. **Empirical $a$-quantile**: `empiricalQuantile` and `finsetQuantile`.
2. **Adaptive big-$M$**: `ircmZ`, `ircmEta`,
   and `theorem5_updated_bigM_upper_bound`.
3. **Algorithm 2 (`IRCM`) and termination**:
   `IRCMTrace`, `ircm_G_subset_P`, and `theorem6_ircm_finite_termination`.
4. **Terminating upper bound**: `theorem7_ircm_feasible_upper_bound`,
   `ircm_mergedCluster_not_cut`, and `theorem7_of_ircmTrace`.

## Main declarations

- `Papers.arxiv_2303_12532.empiricalQuantile`, `Papers.arxiv_2303_12532.finsetQuantile`,
  `Papers.arxiv_2303_12532.empiricalQuantile_one`,
  `Papers.arxiv_2303_12532.finsetQuantile_one`,
  `Papers.arxiv_2303_12532.ircmZ`, `Papers.arxiv_2303_12532.ircmEta`,
  `Papers.arxiv_2303_12532.theorem5_updated_bigM_upper_bound`,
  `Papers.arxiv_2303_12532.IRCMTrace`, `Papers.arxiv_2303_12532.ircm_G_subset_P`,
  `Papers.arxiv_2303_12532.theorem6_ircm_finite_termination`,
  `Papers.arxiv_2303_12532.theorem7_ircm_feasible_upper_bound`,
  `Papers.arxiv_2303_12532.ircm_mergedCluster_not_cut`,
  `Papers.arxiv_2303_12532.theorem7_of_ircmTrace`.

## Source correspondence

- `further-improvements.tex:55-79`: `empiricalQuantile`, `finsetQuantile`.
- `further-improvements.tex:103-162`: `IRCMTrace`.
- `further-improvements.tex:179-253`:
  `ircmZ`, `ircmEta`, `theorem5_updated_bigM_upper_bound`.
- `further-improvements.tex:261-290`:
  `ircm_G_subset_P`, `theorem6_ircm_finite_termination`.
- `further-improvements.tex:303-325`:
  `theorem7_ircm_feasible_upper_bound`, `theorem7_of_ircmTrace`.

## Formalization Notes

- In Algorithm 2 (`further-improvements.tex:121-136`), `IRCMTrace` follows the paper's prose
  explanation (`further-improvements.tex:47-53`, `83-84`): discarded clusters are uncut clusters
  beyond `Δ^t` (`added_subset`), sign flips compare consecutive iterates `t` and `t + 1`
  (`J_succ`), and distance reactivation checks points `x^ℓ ∈ 𝒞_j` (`reactivatedDist_eq`).
- The paper's proof of Theorem 7 (`further-improvements.tex:324`) refers to Theorem 5; in Lean,
  `theorem7_ircm_feasible_upper_bound` proves Theorem 7 directly from Theorem 4
  (`theorem4_rcm_feasible_upper_bound`).
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2303_12532

section EmpiricalQuantile

/-- Hyndman–Fan empirical `a`-quantile of a nonempty tuple `s : Fin d → ℝ` via
`TauCeti.orderStatistic`: `s 0` when `d = 1`, and linear interpolation between `q₀` and `r₀`
when `d ≥ 2`. -/
noncomputable def empiricalQuantile {d : ℕ} (hd : 0 < d) (s : Fin d → ℝ) (a : ℝ) : ℝ :=
  if _hd1 : d = 1 then s ⟨0, hd⟩ else
    let D : ℝ := ((d - 1 : ℕ) : ℝ)
    let qSet := Finset.univ.filter fun k : Fin d ↦ (k : ℝ) / D ≤ a
    let rSet := Finset.univ.filter fun k : Fin d ↦ a ≤ (k : ℝ) / D
    let q₀ : Fin d := if hq : qSet.Nonempty then qSet.sup' hq id else ⟨0, hd⟩
    let r₀ : Fin d :=
      if hr : rSet.Nonempty then rSet.inf' hr id else ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
    TauCeti.orderStatistic q₀ s +
      ((TauCeti.orderStatistic q₀ s - TauCeti.orderStatistic r₀ s) /
        ((q₀ : ℝ) - (r₀ : ℝ))) * (D * a - (q₀ : ℝ))

/-- Unfolding lemma for `empiricalQuantile`. -/
lemma empiricalQuantile_def {d : ℕ} (hd : 0 < d) (s : Fin d → ℝ) (a : ℝ) :
    empiricalQuantile hd s a = if _hd1 : d = 1 then s ⟨0, hd⟩ else
        let D : ℝ := ((d - 1 : ℕ) : ℝ)
        let qSet := Finset.univ.filter fun k : Fin d ↦ (k : ℝ) / D ≤ a
        let rSet := Finset.univ.filter fun k : Fin d ↦ a ≤ (k : ℝ) / D
        let q₀ : Fin d := if hq : qSet.Nonempty then qSet.sup' hq id else ⟨0, hd⟩
        let r₀ : Fin d :=
          if hr : rSet.Nonempty then rSet.inf' hr id else ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
        TauCeti.orderStatistic q₀ s +
          ((TauCeti.orderStatistic q₀ s - TauCeti.orderStatistic r₀ s) /
            ((q₀ : ℝ) - (r₀ : ℝ))) * (D * a - (q₀ : ℝ)) := by
  unfold empiricalQuantile; rfl

/-- When `d = 1`, `empiricalQuantile` evaluates to `s 0`. -/
lemma empiricalQuantile_one_dim {d : ℕ} (hd : 0 < d) (hd1 : d = 1) (s : Fin d → ℝ) (a : ℝ) :
    empiricalQuantile hd s a = s ⟨0, hd⟩ := by
  rw [empiricalQuantile_def, dite_eq_left hd1]

/-- `empiricalQuantile` is invariant under permutations of `Fin d`. -/
theorem empiricalQuantile_comp_perm {d : ℕ} (hd : 0 < d) (s : Fin d → ℝ) (a : ℝ)
    (σ : Equiv.Perm (Fin d)) :
    empiricalQuantile hd (s ∘ σ) a = empiricalQuantile hd s a := by
  rw [empiricalQuantile_def, empiricalQuantile_def]
  by_cases hd1 : d = 1
  · simp only [hd1, ↓reduceDIte, Function.comp_apply]
    congr 1; ext; have := (σ ⟨0, hd⟩).isLt; omega
  · simp only [hd1, ↓reduceDIte, TauCeti.orderStatistic_comp_perm]

private lemma empiricalQuantile_between_orderStatistics {d : ℕ} (hd : 0 < d) (hd1 : d ≠ 1)
    (s : Fin d → ℝ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∃ q₀ r₀ : Fin d,
      TauCeti.orderStatistic q₀ s ≤ empiricalQuantile hd s a ∧
      empiricalQuantile hd s a ≤ TauCeti.orderStatistic r₀ s := by
  let D : ℝ := ((d - 1 : ℕ) : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (by omega)
  let qSet := Finset.univ.filter fun k : Fin d ↦ (k : ℝ) / D ≤ a
  let rSet := Finset.univ.filter fun k : Fin d ↦ a ≤ (k : ℝ) / D
  have hq_ne : qSet.Nonempty :=
    ⟨⟨0, hd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ha0⟩⟩
  have hr_ne : rSet.Nonempty := ⟨⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [show ((d - 1 : ℕ) : ℝ) / D = 1 from div_self hD_pos.ne'] using ha1⟩⟩
  let q₀ := qSet.sup' hq_ne id
  let r₀ := rSet.inf' hr_ne id
  have hq_le_Da : (q₀ : ℝ) ≤ D * a := by
    obtain ⟨m, hm, hm'⟩ := Finset.exists_mem_eq_sup' hq_ne id
    rw [show q₀ = m from hm']; linarith [(div_le_iff₀ hD_pos).mp (Finset.mem_filter.mp hm).2]
  have hDa_le_r : D * a ≤ (r₀ : ℝ) := by
    obtain ⟨m, hm, hm'⟩ := Finset.exists_mem_eq_inf' hr_ne id
    rw [show r₀ = m from hm']; linarith [(le_div_iff₀ hD_pos).mp (Finset.mem_filter.mp hm).2]
  have hqr_nat : (q₀ : ℕ) ≤ (r₀ : ℕ) := by exact_mod_cast (hq_le_Da.trans hDa_le_r)
  have hmono : TauCeti.orderStatistic q₀ s ≤ TauCeti.orderStatistic r₀ s := by
    rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
    exact Tuple.monotone_sort s (Fin.le_def.mpr hqr_nat)
  have hform : empiricalQuantile hd s a = TauCeti.orderStatistic q₀ s +
      ((TauCeti.orderStatistic q₀ s - TauCeti.orderStatistic r₀ s) /
        ((q₀ : ℝ) - (r₀ : ℝ))) * (D * a - (q₀ : ℝ)) := by
    rw [empiricalQuantile_def, dite_eq_right hd1]
    simp only [q₀, r₀, D, qSet, rSet, dite_eq_left hq_ne, dite_eq_left hr_ne]
  refine ⟨q₀, r₀, ?_⟩
  by_cases hqr_eq : q₀ = r₀
  · have hDa_eq : D * a = (q₀ : ℝ) := by linarith [show (r₀ : ℝ) = q₀ from by rw [hqr_eq]]
    rw [hform, hDa_eq, sub_self, mul_zero, add_zero]; exact ⟨le_rfl, hmono⟩
  · have hq_lt_r : (q₀ : ℕ) < (r₀ : ℕ) := lt_of_le_of_ne hqr_nat fun h ↦ hqr_eq (Fin.ext h)
    let k : Fin d := ⟨(q₀ : ℕ) + 1, by omega⟩
    have hr_le_k : (r₀ : ℕ) ≤ (k : ℕ) := Fin.le_def.mp <| Finset.inf'_le (s := rSet) id <|
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, (not_le.mp fun hk_le ↦ by
        have hk_q : (k : ℕ) ≤ (q₀ : ℕ) := Fin.le_def.mp
          (Finset.le_sup' (s := qSet) id (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_le⟩))
        dsimp [k] at hk_q; omega).le⟩
    have hr_real : (r₀ : ℝ) = (q₀ : ℝ) + 1 := by
      exact_mod_cast (by dsimp [k] at hr_le_k; omega : (r₀ : ℕ) = (q₀ : ℕ) + 1)
    rw [hform, show (q₀ : ℝ) - (r₀ : ℝ) = -1 by linarith]
    constructor <;> nlinarith [sub_nonneg.mpr hq_le_Da, show D * a - (q₀ : ℝ) ≤ 1 by linarith]

/-- For `a ∈ [0, 1]`, `empiricalQuantile` is bounded below by the minimum entry of `s`. -/
theorem empiricalQuantile_ge_inf' {d : ℕ} (hd : 0 < d) (s : Fin d → ℝ) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ s ≤ empiricalQuantile hd s a := by
  by_cases hd1 : d = 1
  · rw [empiricalQuantile_one_dim hd hd1]; exact Finset.inf'_le s (Finset.mem_univ _)
  · obtain ⟨q₀, _, hle, _⟩ := empiricalQuantile_between_orderStatistics hd hd1 s ha0 ha1
    exact (TauCeti.orderStatistic_def q₀ s ▸ Finset.inf'_le s (Finset.mem_univ _)).trans hle

/-- For `a ∈ [0, 1]`, `empiricalQuantile` is bounded above by the maximum entry of `s`. -/
theorem empiricalQuantile_le_sup' {d : ℕ} (hd : 0 < d) (s : Fin d → ℝ) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    empiricalQuantile hd s a ≤ Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ s := by
  by_cases hd1 : d = 1
  · rw [empiricalQuantile_one_dim hd hd1]; exact Finset.le_sup' s (Finset.mem_univ _)
  · obtain ⟨_, r₀, _, hle⟩ := empiricalQuantile_between_orderStatistics hd hd1 s ha0 ha1
    exact hle.trans (TauCeti.orderStatistic_def r₀ s ▸ Finset.le_sup' s (Finset.mem_univ _))

/-- At `a = 1`, `empiricalQuantile` equals the maximum entry of `s`. -/
theorem empiricalQuantile_one {d : ℕ} (hd : 0 < d) (s : Fin d → ℝ) :
    empiricalQuantile hd s 1 = Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ s := by
  by_cases hd1 : d = 1
  · subst hd1; rw [empiricalQuantile_one_dim hd rfl]
    exact le_antisymm (Finset.le_sup' s (Finset.mem_univ _))
      (Finset.sup'_le _ s fun k _ ↦ by rw [show k = ⟨0, hd⟩ from Fin.ext (by omega)])
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    let D : ℝ := (m : ℝ); have hD_pos : 0 < D := Nat.cast_pos.mpr (by omega)
    let qSet := Finset.univ.filter fun k : Fin (m + 1) ↦ (k : ℝ) / D ≤ 1
    have hlast : Fin.last m ∈ qSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by change D / D ≤ 1; rw [div_self hD_pos.ne']⟩
    let q₀ : Fin (m + 1) := if hq : qSet.Nonempty then qSet.sup' hq id else ⟨0, hd⟩
    have hq_val : q₀ = Fin.last m := by
      rw [show q₀ = if hq : qSet.Nonempty then qSet.sup' hq id else ⟨0, hd⟩ from rfl,
        dite_eq_left ⟨Fin.last m, hlast⟩]
      exact le_antisymm (Finset.sup'_le _ id fun _ _ ↦ Fin.le_last _) (Finset.le_sup' id hlast)
    rw [empiricalQuantile_def, dite_eq_right hd1]
    change TauCeti.orderStatistic q₀ s + (_ / _) * (D * 1 - (q₀ : ℝ)) =
      Finset.univ.sup' Finset.univ_nonempty s
    rw [hq_val, show D * 1 - ((Fin.last m : Fin (m + 1)) : ℝ) = 0 by simp [D], mul_zero,
      add_zero, TauCeti.orderStatistic_last]

/-- If `a ∈ [0, 1]` and every entry of `s` is nonnegative, then `empiricalQuantile hd s a ≥ 0`. -/
theorem empiricalQuantile_nonneg_of_nonneg {d : ℕ} (hd : 0 < d) (s : Fin d → ℝ) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hs : ∀ k, 0 ≤ s k) : 0 ≤ empiricalQuantile hd s a :=
  ((Finset.le_inf'_iff ⟨⟨0, hd⟩, Finset.mem_univ _⟩ s).mpr fun k _ ↦ hs k).trans
    (empiricalQuantile_ge_inf' hd s ha0 ha1)

/-- Permutation-independent Hyndman–Fan empirical `a`-quantile of `f` over a nonempty finite set
`P : Finset α`, lifted via `P.equivFin.symm`. -/
noncomputable def finsetQuantile {α : Type*} (P : Finset α) (hP : P.Nonempty) (f : α → ℝ)
    (a : ℝ) : ℝ :=
  empiricalQuantile hP.card_pos (fun k : Fin P.card ↦ f (P.equivFin.symm k : α)) a

/-- Unfolding lemma for `finsetQuantile`. -/
lemma finsetQuantile_def {α : Type*} (P : Finset α) (hP : P.Nonempty) (f : α → ℝ) (a : ℝ) :
    finsetQuantile P hP f a =
      empiricalQuantile hP.card_pos (fun k : Fin P.card ↦ f (P.equivFin.symm k : α)) a := by
  unfold finsetQuantile; rfl

/-- `finsetQuantile` is independent of the choice of enumeration `↥P ≃ Fin P.card`. -/
theorem finsetQuantile_eq_of_equiv {α : Type*} (P : Finset α) (hP : P.Nonempty) (f : α → ℝ)
    (a : ℝ) (e : ↥P ≃ Fin P.card) :
    finsetQuantile P hP f a =
      empiricalQuantile hP.card_pos (fun k : Fin P.card ↦ f (e.symm k : α)) a := by
  rw [finsetQuantile_def, show (fun k : Fin P.card ↦ f (e.symm k : α)) =
      (fun k : Fin P.card ↦ f (P.equivFin.symm k : α)) ∘ (e.symm.trans P.equivFin) by
    ext k; simp, empiricalQuantile_comp_perm]

private lemma finset_inf'_eq_univ_inf' {α : Type*} (P : Finset α) (hP : P.Nonempty) (f : α → ℝ) :
    Finset.univ.inf' ⟨⟨0, hP.card_pos⟩, Finset.mem_univ _⟩
        (fun k : Fin P.card ↦ f (P.equivFin.symm k : α)) = P.inf' hP f :=
  le_antisymm (Finset.le_inf' hP f fun x hx ↦ by
    have hk : (P.equivFin.symm (P.equivFin ⟨x, hx⟩) : α) = x := by simp
    exact hk ▸ Finset.inf'_le (fun r : Fin P.card ↦ f (P.equivFin.symm r : α))
      (Finset.mem_univ (P.equivFin ⟨x, hx⟩)))
    (Finset.le_inf' _ _ fun k _ ↦ Finset.inf'_le f (P.equivFin.symm k).2)

private lemma finset_sup'_eq_univ_sup' {α : Type*} (P : Finset α) (hP : P.Nonempty) (f : α → ℝ) :
    Finset.univ.sup' ⟨⟨0, hP.card_pos⟩, Finset.mem_univ _⟩
        (fun k : Fin P.card ↦ f (P.equivFin.symm k : α)) = P.sup' hP f :=
  le_antisymm (Finset.sup'_le _ _ fun k _ ↦ Finset.le_sup' f (P.equivFin.symm k).2)
    (Finset.sup'_le hP f fun x hx ↦ by
      have hk : (P.equivFin.symm (P.equivFin ⟨x, hx⟩) : α) = x := by simp
      exact hk ▸ Finset.le_sup' (fun r : Fin P.card ↦ f (P.equivFin.symm r : α))
        (Finset.mem_univ (P.equivFin ⟨x, hx⟩)))

/-- For `a ∈ [0, 1]`, `finsetQuantile` is at least the minimum of `f` on `P`. -/
theorem finsetQuantile_ge_inf' {α : Type*} (P : Finset α) (hP : P.Nonempty) (f : α → ℝ)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : P.inf' hP f ≤ finsetQuantile P hP f a :=
  (finsetQuantile_def P hP f a).symm ▸ (finset_inf'_eq_univ_inf' P hP f).symm ▸
    empiricalQuantile_ge_inf' hP.card_pos _ ha0 ha1

/-- For `a ∈ [0, 1]`, `finsetQuantile` is at most the maximum of `f` on `P`. -/
theorem finsetQuantile_le_sup' {α : Type*} (P : Finset α) (hP : P.Nonempty) (f : α → ℝ)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : finsetQuantile P hP f a ≤ P.sup' hP f :=
  (finsetQuantile_def P hP f a).symm ▸ (finset_sup'_eq_univ_sup' P hP f).symm ▸
    empiricalQuantile_le_sup' hP.card_pos _ ha0 ha1

/-- At `a = 1`, `finsetQuantile P hP f 1` equals the maximum `P.sup' hP f`. -/
theorem finsetQuantile_one {α : Type*} (P : Finset α) (hP : P.Nonempty) (f : α → ℝ) :
    finsetQuantile P hP f 1 = P.sup' hP f := by
  rw [finsetQuantile_def, empiricalQuantile_one, finset_sup'_eq_univ_sup']

/-- If `a ∈ [0, 1]` and `f` is nonnegative on `P`, then `finsetQuantile P hP f a ≥ 0`. -/
theorem finsetQuantile_nonneg {α : Type*} (P : Finset α) (hP : P.Nonempty) (f : α → ℝ)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hf : ∀ x ∈ P, 0 ≤ f x) :
    0 ≤ finsetQuantile P hP f a :=
  (finsetQuantile_def P hP f a).symm ▸ empiricalQuantile_nonneg_of_nonneg hP.card_pos _ ha0 ha1
    fun k ↦ hf _ (P.equivFin.symm k).2

end EmpiricalQuantile

section UpdatedBigM

variable {ιL ιU H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Induced binary variable `z̃_j` on an updated cluster `s` from hyperplane `(w, b)` and
representative map `c : Finset ιU → H`: `1` if `svmScore w b (c s) ≥ 0`, and `0` otherwise. -/
noncomputable def ircmZ (w : H) (b : ℝ) (c : Finset ιU → H) (s : Finset ιU) : ℝ :=
  if 0 ≤ Optimization.svmScore w b (c s) then 1 else 0

/-- Unfolding lemma for `ircmZ`. -/
lemma ircmZ_def (w : H) (b : ℝ) (c : Finset ιU → H) (s : Finset ιU) :
    ircmZ w b c s = if 0 ≤ Optimization.svmScore w b (c s) then 1 else 0 := by unfold ircmZ; rfl

@[simp, grind =]
lemma ircmZ_apply (w : H) (b : ℝ) (c : Finset ιU → H) (s : Finset ιU) :
    ircmZ w b c s = if 0 ≤ ⟪w, c s⟫_ℝ + b then 1 else 0 := by
  rw [ircmZ_def, Optimization.svmScore_apply]

lemma ircmZ_of_nonneg {w : H} {b : ℝ} {c : Finset ιU → H} {s : Finset ιU}
    (h : 0 ≤ Optimization.svmScore w b (c s)) : ircmZ w b c s = 1 :=
  (ircmZ_def w b c s).trans (ite_eq_left_iff.mpr fun h' ↦ absurd h h')

lemma ircmZ_of_neg {w : H} {b : ℝ} {c : Finset ιU → H} {s : Finset ιU}
    (h : Optimization.svmScore w b (c s) < 0) : ircmZ w b c s = 0 :=
  (ircmZ_def w b c s).trans (ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_le_of_gt h))

lemma ircmZ_isBinary (w : H) (b : ℝ) (c : Finset ιU → H) (s : Finset ιU) :
    Optimization.IsBinary (ircmZ w b c s) := by
  rw [ircmZ_def]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- Induced cardinality slack pair `(η̃₁, η̃₂)` on an updated cluster family `P'` for target
positive count `τ` and binary assignments `z'`. -/
noncomputable def ircmEta (τ : ℕ) (P' : Finset (Finset ιU)) (z' : Finset ιU → ℝ) : ℝ × ℝ :=
  (max 0 ((τ : ℝ) - ∑ s ∈ P', (s.card : ℝ) * z' s),
   max 0 (∑ s ∈ P', (s.card : ℝ) * z' s - (τ : ℝ)))

/-- Unfolding lemma for `ircmEta`. -/
lemma ircmEta_def (τ : ℕ) (P' : Finset (Finset ιU)) (z' : Finset ιU → ℝ) :
    ircmEta τ P' z' = (max 0 ((τ : ℝ) - ∑ s ∈ P', (s.card : ℝ) * z' s),
      max 0 (∑ s ∈ P', (s.card : ℝ) * z' s - (τ : ℝ))) := by unfold ircmEta; rfl

@[simp, grind =]
lemma ircmEta_apply (τ : ℕ) (P' : Finset (Finset ιU)) (z' : Finset ιU → ℝ) :
    ircmEta τ P' z' = (max 0 ((τ : ℝ) - ∑ s ∈ P', (s.card : ℝ) * z' s),
      max 0 (∑ s ∈ P', (s.card : ℝ) * z' s - (τ : ℝ))) := ircmEta_def τ P' z'

lemma ircmEta_nonneg (τ : ℕ) (P' : Finset (Finset ιU)) (z' : Finset ιU → ℝ) :
    0 ≤ (ircmEta τ P' z').1 ∧ 0 ≤ (ircmEta τ P' z').2 :=
  (ircmEta_def τ P' z').symm ▸ ⟨le_max_left _ _, le_max_left _ _⟩

lemma ircmEta_cardinality_bounds (τ : ℕ) (P' : Finset (Finset ιU)) (z' : Finset ιU → ℝ) :
    (τ : ℝ) - (ircmEta τ P' z').1 ≤ ∑ s ∈ P', (s.card : ℝ) * z' s ∧
    ∑ s ∈ P', (s.card : ℝ) * z' s ≤ (τ : ℝ) + (ircmEta τ P' z').2 := by
  rw [ircmEta_def]
  exact ⟨by linarith [le_max_right (0 : ℝ) ((τ : ℝ) - ∑ s ∈ P', (s.card : ℝ) * z' s)],
    by linarith [le_max_right (0 : ℝ) (∑ s ∈ P', (s.card : ℝ) * z' s - (τ : ℝ))]⟩

/-- Given an optimal solution `(w, b, ξ, η, z)` of `(P4)` on a family `P` of nonempty clusters and
any updated family `P'` of nonempty clusters, `(w, b, ξ, ircmEta τ P' z', z')` (with
`z' s = ircmZ w b (fun t ↦ t.centroid ℝ xU) s`) is feasible for `(P4)` on `P'` with big-$M$
constant `M = bigMBound xL xU fTilde`, so `fTilde` is an upper bound for `(P4)` over `P'` at `M`
and at every `M' ≥ M`. -/
theorem theorem5_updated_bigM_upper_bound [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hy : ∀ i, yL i = 1 ∨ yL i = -1) (hpos : ∃ i, yL i = 1) (hneg : ∃ i, yL i = -1) {τ : ℕ}
    {P P' : Finset (Finset ιU)} (hne : ∀ s ∈ P, s.Nonempty) (hne' : ∀ s ∈ P', s.Nonempty)
    {M_P4 : ℝ} {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : Finset ιU → ℝ}
    (hopt : IsClusteredCS3VMOptimal xL yL P (fun s ↦ s.centroid ℝ xU) (fun s ↦ (s.card : ℝ))
      C₁ C₂ τ M_P4 w b ξ η z) :
    let z' : Finset ιU → ℝ := ircmZ w b (fun s ↦ s.centroid ℝ xU)
    let eta' : ℝ × ℝ := ircmEta τ P' z'
    let fTilde : ℝ := cs3vmObj C₁ C₂ w ξ eta'
    let M : ℝ := bigMBound xL xU fTilde
    IsClusteredCS3VMFeasible xL yL P' (fun s ↦ s.centroid ℝ xU) (fun s ↦ (s.card : ℝ))
      τ M w b ξ eta' z' ∧
    (∀ w' b' ξ' η' z'', IsClusteredCS3VMOptimal xL yL P' (fun s ↦ s.centroid ℝ xU)
      (fun s ↦ (s.card : ℝ)) C₁ C₂ τ M w' b' ξ' η' z'' → cs3vmObj C₁ C₂ w' ξ' η' ≤ fTilde) ∧
    (∀ {M' : ℝ}, M ≤ M' → ∀ w' b' ξ' η' z'', IsClusteredCS3VMOptimal xL yL P'
      (fun s ↦ s.centroid ℝ xU) (fun s ↦ (s.card : ℝ)) C₁ C₂ τ M' w' b' ξ' η' z'' →
      cs3vmObj C₁ C₂ w' ξ' η' ≤ fTilde) := by
  intro z' eta' fTilde M
  have hfeasP := isClusteredCS3VMFeasible_iff.mp (isClusteredCS3VMOptimal_iff.mp hopt).1
  have hw := norm_le_sqrt_of_cs3vmObj_le hC₁.le hC₂.le (fun i ↦ (hfeasP.1 i).1)
    (ircmEta_nonneg τ P' z') (le_refl fTilde)
  have hb := abs_bias_le_of_clustered_optimal (xU := xU)
    (fun s hs ↦ norm_centroid_le_dataMaxNorm xL xU (hne s hs)) hC₁ hy hpos hneg hopt
  have hscore_abs : ∀ s ∈ P', |Optimization.svmScore w b (s.centroid ℝ xU)| ≤ M := fun s hs ↦ by
    rw [Optimization.svmScore_apply]; change _ ≤ bigMBound xL xU fTilde; rw [bigMBound_def]
    linarith [abs_add_le ⟪w, s.centroid ℝ xU⟫_ℝ b, abs_real_inner_le_norm w (s.centroid ℝ xU),
      mul_le_mul_of_nonneg_left (norm_centroid_le_dataMaxNorm xL xU (hne' s hs)) (norm_nonneg w),
      mul_le_mul_of_nonneg_right hw (dataMaxNorm_nonneg xL xU)]
  have hfeas' : IsClusteredCS3VMFeasible xL yL P' (fun s ↦ s.centroid ℝ xU)
      (fun s ↦ (s.card : ℝ)) τ M w b ξ eta' z' := by
    rw [isClusteredCS3VMFeasible_iff]
    refine ⟨hfeasP.1, fun s hs ↦ ?_, fun s hs ↦ ?_, ircmEta_cardinality_bounds τ P' z',
      ircmEta_nonneg τ P' z', fun s _ ↦ ircmZ_isBinary w b (fun t ↦ t.centroid ℝ xU) s⟩
    all_goals dsimp only [z']; rcases le_or_gt 0 (Optimization.svmScore w b (s.centroid ℝ xU))
      with hnn | hneg'
    · rw [ircmZ_of_nonneg hnn, one_mul]; exact (abs_le.mp (hscore_abs s hs)).2
    · rw [ircmZ_of_neg hneg', zero_mul]; exact hneg'.le
    · rw [ircmZ_of_nonneg hnn, sub_self, neg_zero, zero_mul]; exact hnn
    · rw [ircmZ_of_neg hneg', sub_zero, neg_one_mul]; exact (abs_le.mp (hscore_abs s hs)).1
  exact ⟨hfeas',
    fun w' b' ξ' η' z'' h ↦ (isClusteredCS3VMOptimal_iff.mp h).2 w b ξ eta' z' hfeas',
    fun hM w' b' ξ' η' z'' h ↦ (isClusteredCS3VMOptimal_iff.mp h).2 w b ξ eta' z'
      (hfeas'.mono_bigM hM)⟩

end UpdatedBigM

section IRCMAlgorithm

variable {ιL ιU H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma splitCutClusters_eq_self [DecidableEq ιU] (xU : ιU → H) (w : H) (b : ℝ)
    {P : Finset (Finset ιU)} (huncut : ∀ s ∈ P, ¬ HyperplaneCutsCluster xU w b s) :
    splitCutClusters xU w b P = P := by
  ext t; rw [mem_splitCutClusters_iff]
  exact ⟨fun ⟨s, hs, hts⟩ ↦ ((mem_splitSingleCluster_iff xU w b).mp hts).elim
    (fun ⟨hc, _⟩ ↦ absurd hc (huncut s hs)) (fun ⟨_, h⟩ ↦ h ▸ hs),
    fun ht ↦ ⟨t, ht, (mem_splitSingleCluster_iff xU w b).mpr (.inr ⟨huncut t ht, rfl⟩)⟩⟩

private lemma card_le_card_splitCutClusters [Fintype ιU] [DecidableEq ιU]
    (xU : ιU → H) (w : H) (b : ℝ) {P : Finset (Finset ιU)}
    (hpart : ProbabilityTheory.IsClusterPartition Finset.univ P id)
    (hne : ∀ s ∈ P, s.Nonempty) : P.card ≤ (splitCutClusters xU w b P).card := by
  by_cases hcut : ∃ s ∈ P, HyperplaneCutsCluster xU w b s
  · exact Nat.le_of_succ_le (card_lt_card_splitCutClusters xU w b hpart hne hcut)
  · push Not at hcut; rw [splitCutClusters_eq_self xU w b hcut]

/-- Finite `T`-step trace of the Improved Re-Clustering Method (`IRCM`), tracking cluster
partitions `P`, separating hyperplanes `(w, b)`, discarded cluster sets `G`, newly discarded
clusters `added`, distance-reactivated clusters `reactivatedDist`, sign-flip clusters `J`,
quantile probabilities `deltaHat`, and distance thresholds `delta`. -/
structure IRCMTrace [Fintype ιU] [DecidableEq ιU] (xU : ιU → H) (T : ℕ) where
  /-- Maximum cluster threshold `k⁺` before discarding far clusters. -/
  kPlus : ℕ
  /-- Quantile probability increment `Δ̃ ∈ (0, 1)`. -/
  deltaTilde : ℝ
  /-- Positivity of `deltaTilde`. -/
  deltaTilde_pos : 0 < deltaTilde
  /-- Upper bound `deltaTilde < 1`. -/
  deltaTilde_lt_one : deltaTilde < 1
  /-- Sequence of unlabeled cluster partitions `P t`. -/
  P : ℕ → Finset (Finset ιU)
  /-- Sequence of hyperplane normal vectors `w t`. -/
  w : ℕ → H
  /-- Sequence of hyperplane bias scalars `b t`. -/
  b : ℕ → ℝ
  /-- Sequence of discarded cluster sets `G t`. -/
  G : ℕ → Finset (Finset ιU)
  /-- Clusters discarded at step `t` when `(P t).card > kPlus`. -/
  added : ℕ → Finset (Finset ιU)
  /-- Clusters reactivated at step `t` because a point lies within distance `delta t`. -/
  reactivatedDist : ℕ → Finset (Finset ιU)
  /-- Discarded clusters in `G t` containing a point whose hyperplane sign changed. -/
  J : ℕ → Finset (Finset ιU)
  /-- Sequence of quantile parameters `deltaHat t ∈ (0, 1]`. -/
  deltaHat : ℕ → ℝ
  /-- Sequence of distance thresholds `delta t`. -/
  delta : ℕ → ℝ
  /-- Every `P t` (`t ≤ T`) is a cluster partition of `Finset.univ`. -/
  part : ∀ t ≤ T, ProbabilityTheory.IsClusterPartition Finset.univ (P t) id
  /-- Every cluster in `P t` (`t ≤ T`) is nonempty. -/
  nonempty_clusters : ∀ t ≤ T, ∀ s ∈ P t, s.Nonempty
  /-- Initial partition has at least one cluster (`1 ≤ k¹`). -/
  card_init : 1 ≤ (P 0).card
  /-- Partition update splits all clusters cut by `(w t, b t)`. -/
  next_partition : ∀ t < T, P (t + 1) = splitCutClusters xU (w t) (b t) (P t)
  /-- Initially no clusters are discarded (`G 0 = ∅`). -/
  G_zero : G 0 = ∅
  /-- Newly discarded clusters at step `t` are uncut clusters of `P t` beyond `delta t`. -/
  added_subset : ∀ t ≤ T, ∀ s ∈ added t,
    s ∈ P t ∧ ¬ HyperplaneCutsCluster xU (w t) (b t) s ∧
      ∀ i ∈ s, delta t < |Optimization.svmScore (w t) (b t) (xU i)|
  /-- No clusters are discarded when `(P t).card ≤ kPlus`. -/
  added_eq_empty_of_le : ∀ t ≤ T, (P t).card ≤ kPlus → added t = ∅
  /-- Initially no discarded cluster has changed sides (`J 0 = ∅`). -/
  J_zero : J 0 = ∅
  /-- For `t + 1 ≤ T`, `J (t + 1)` collects clusters in `G (t + 1)` with a sign flip. -/
  J_succ : ∀ t < T, J (t + 1) = (G (t + 1)).filter fun s ↦
    ∃ i ∈ s, SignType.sign (Optimization.svmScore (w t) (b t) (xU i)) ≠
      SignType.sign (Optimization.svmScore (w (t + 1)) (b (t + 1)) (xU i))
  /-- Distance reactivation collects clusters in `G t` with a point within distance `delta t`. -/
  reactivatedDist_eq : ∀ t ≤ T, reactivatedDist t = (G t).filter fun s ↦
    ∃ i ∈ s, |Optimization.svmScore (w t) (b t) (xU i)| ≤ delta t
  /-- Update law `G (t + 1) = (G t ∪ added t) \ (reactivatedDist t ∪ J t)`. -/
  G_succ : ∀ t < T, G (t + 1) = (G t ∪ added t) \ (reactivatedDist t ∪ J t)
  /-- Initial quantile parameter is strictly positive (`0 < Δ̂¹`). -/
  deltaHat_zero_pos : 0 < deltaHat 0
  /-- Initial quantile parameter is strictly less than `1` (`Δ̂¹ < 1`). -/
  deltaHat_zero_lt_one : deltaHat 0 < 1
  /-- Quantile parameter increases by `deltaTilde` (capped at `1`) whenever `(J t).Nonempty`. -/
  deltaHat_succ : ∀ t < T,
    deltaHat (t + 1) = if (J t).Nonempty then min (deltaHat t + deltaTilde) 1 else deltaHat t
  /-- Distance threshold `delta t` is the `deltaHat t`-quantile of centroid distances. -/
  delta_eq : ∀ t ≤ T, ∀ hPt : (P t).Nonempty,
    delta t = finsetQuantile (P t) hPt
      (fun s ↦ |Optimization.svmScore (w t) (b t) (s.centroid ℝ xU)|) (deltaHat t)
  /-- Continuation condition for each non-terminal iteration `t < T`. -/
  continue_step : ∀ t < T, (J t).Nonempty ∨ ∃ s ∈ P t, HyperplaneCutsCluster xU (w t) (b t) s

/-- Every partition `tr.P t` (`t ≤ T`) in an `IRCMTrace` is nonempty. -/
lemma IRCMTrace.P_nonempty [Fintype ιU] [DecidableEq ιU] {xU : ιU → H} {T : ℕ}
    (tr : IRCMTrace xU T) {t : ℕ} (ht : t ≤ T) : (tr.P t).Nonempty := by
  induction t with
  | zero => exact Finset.card_pos.mp (by have := tr.card_init; omega)
  | succ k ih =>
    have hk : k < T := ht; rw [← Finset.card_pos, tr.next_partition k hk]
    exact (Finset.card_pos.mpr (ih hk.le)).trans_le (card_le_card_splitCutClusters xU
      (tr.w k) (tr.b k) (tr.part k hk.le) (tr.nonempty_clusters k hk.le))

/-- Throughout an `IRCMTrace`, `0 < tr.deltaHat t ≤ 1`. -/
lemma IRCMTrace.deltaHat_pos_le_one [Fintype ιU] [DecidableEq ιU] {xU : ιU → H} {T : ℕ}
    (tr : IRCMTrace xU T) {t : ℕ} (ht : t ≤ T) : 0 < tr.deltaHat t ∧ tr.deltaHat t ≤ 1 := by
  induction t with
  | zero => exact ⟨tr.deltaHat_zero_pos, tr.deltaHat_zero_lt_one.le⟩
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih (Nat.le_of_lt ht); rw [tr.deltaHat_succ k ht]; split_ifs
    exacts [⟨lt_min (add_pos h0 tr.deltaTilde_pos) zero_lt_one, min_le_right _ _⟩, ⟨h0, h1⟩]

/-- `tr.deltaHat` is monotone nondecreasing on `[0, T]`. -/
lemma IRCMTrace.deltaHat_mono [Fintype ιU] [DecidableEq ιU] {xU : ιU → H} {T : ℕ}
    (tr : IRCMTrace xU T) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) :
    tr.deltaHat t₁ ≤ tr.deltaHat t₂ := by
  induction t₂ with
  | zero => simp [Nat.le_zero.mp h12]
  | succ k ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt; · rfl
    refine (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_lt ht₂)).trans ?_
    rw [tr.deltaHat_succ k ht₂]; split_ifs
    exacts [le_min (le_add_of_nonneg_right tr.deltaTilde_pos.le)
      (tr.deltaHat_pos_le_one (Nat.le_of_lt ht₂)).2, le_rfl]

/-- Every threshold `tr.delta t` (`t ≤ T`) is nonnegative. -/
lemma IRCMTrace.delta_nonneg [Fintype ιU] [DecidableEq ιU] {xU : ιU → H} {T : ℕ}
    (tr : IRCMTrace xU T) {t : ℕ} (ht : t ≤ T) : 0 ≤ tr.delta t := by
  rw [tr.delta_eq t ht (tr.P_nonempty ht)]
  exact finsetQuantile_nonneg _ _ _ (tr.deltaHat_pos_le_one ht).1.le
    (tr.deltaHat_pos_le_one ht).2 fun _ _ ↦ abs_nonneg _

private lemma ircm_J_subset_G [Fintype ιU] [DecidableEq ιU] {xU : ιU → H} {T : ℕ}
    (tr : IRCMTrace xU T) {t : ℕ} (ht : t ≤ T) : tr.J t ⊆ tr.G t := by
  cases t with
  | zero => rw [tr.J_zero]; exact Finset.empty_subset _
  | succ k => rw [tr.J_succ k ht]; exact Finset.filter_subset _ _

/-- Inductive invariant for `IRCMTrace`: at every step `t ≤ T`, every discarded cluster
`s ∈ tr.G t` belongs to `tr.P t`, and for `0 < t`, all points in `s` share a strict nonzero sign
with respect to `(tr.w (t - 1), tr.b (t - 1))`. -/
theorem ircm_G_subset_P_and_sign [Fintype ιU] [DecidableEq ιU] {xU : ιU → H} {T : ℕ}
    (tr : IRCMTrace xU T) {t : ℕ} (ht : t ≤ T) :
    tr.G t ⊆ tr.P t ∧
      (0 < t → ∀ s ∈ tr.G t,
        (∀ i ∈ s, 0 < Optimization.svmScore (tr.w (t - 1)) (tr.b (t - 1)) (xU i)) ∨
        (∀ i ∈ s, Optimization.svmScore (tr.w (t - 1)) (tr.b (t - 1)) (xU i) < 0)) := by
  induction t with
  | zero => rw [tr.G_zero]; exact ⟨Finset.empty_subset _, fun h0 ↦ absurd h0 (lt_irrefl 0)⟩
  | succ k ih =>
    have hk : k < T := ht; obtain ⟨ihG, ihSign⟩ := ih hk.le
    have hstep : ∀ s ∈ tr.G (k + 1), s ∈ tr.P k ∧
        ((∀ i ∈ s, 0 < Optimization.svmScore (tr.w k) (tr.b k) (xU i)) ∨
          (∀ i ∈ s, Optimization.svmScore (tr.w k) (tr.b k) (xU i) < 0)) := fun s hs ↦ by
      rw [tr.G_succ k hk, Finset.mem_sdiff, Finset.mem_union] at hs
      rcases hs.1 with hsG | hsAdd
      · cases k with
        | zero => simp [tr.G_zero] at hsG
        | succ k' =>
          have hsame : ∀ i ∈ s, SignType.sign (Optimization.svmScore (tr.w k') (tr.b k') (xU i)) =
              SignType.sign (Optimization.svmScore (tr.w (k' + 1)) (tr.b (k' + 1)) (xU i)) :=
            fun i hi ↦ by_contra fun hneq ↦ hs.2 <| Finset.mem_union_right _ <|
              (tr.J_succ k' (by omega)).symm ▸ Finset.mem_filter.mpr ⟨hsG, i, hi, hneq⟩
          exact ⟨ihG hsG, (ihSign (Nat.succ_pos k') s hsG).imp
            (fun hp i hi ↦ sign_eq_one_iff.mp (hsame i hi ▸ sign_eq_one_iff.mpr (hp i hi)))
            (fun hn i hi ↦ sign_eq_neg_one_iff.mp
              (hsame i hi ▸ sign_eq_neg_one_iff.mpr (hn i hi)))⟩
      · obtain ⟨hsP, huncut, hdist⟩ := tr.added_subset k hk.le s hsAdd
        have hnz : ∀ i ∈ s, Optimization.svmScore (tr.w k) (tr.b k) (xU i) ≠ 0 :=
          fun i hi h0 ↦ by linarith [hdist i hi, h0 ▸ abs_zero, tr.delta_nonneg hk.le]
        rw [not_hyperplaneCutsCluster_iff, clusterOnSameSide_iff] at huncut
        exact ⟨hsP, huncut.imp (fun hnn i hi ↦ lt_of_le_of_ne (hnn i hi) (hnz i hi).symm)
          (fun hnp i hi ↦ lt_of_le_of_ne (hnp i hi) (hnz i hi))⟩
    refine ⟨fun s hs ↦ ?_, fun _ s hs ↦ (hstep s hs).2⟩
    obtain ⟨hsP, hsSign⟩ := hstep s hs
    rw [tr.next_partition k hk, mem_splitCutClusters_iff]
    exact ⟨s, hsP, (mem_splitSingleCluster_iff xU (tr.w k) (tr.b k)).mpr (.inr
      ⟨(not_hyperplaneCutsCluster_iff _ _ _ _).mpr (clusterOnSameSide_iff.mpr
        (hsSign.imp (fun h i hi ↦ (h i hi).le) (fun h i hi ↦ (h i hi).le))), rfl⟩)⟩

/-- At every step `t ≤ T` of `IRCM`, every discarded cluster belongs to `tr.P t` (`G t ⊆ P t`). -/
theorem ircm_G_subset_P [Fintype ιU] [DecidableEq ιU] {xU : ιU → H} {T : ℕ}
    (tr : IRCMTrace xU T) {t : ℕ} (ht : t ≤ T) : tr.G t ⊆ tr.P t :=
  (ircm_G_subset_P_and_sign tr ht).1

private lemma filter_lt_succ_eq (S : Finset ℕ) (k : ℕ) :
    S.filter (· < k + 1) =
      if k ∈ S then insert k (S.filter (· < k)) else S.filter (· < k) := by
  ext x; split_ifs with hkS <;> by_cases hxk : x = k <;> by_cases hxS : x ∈ S <;>
    simp_all <;> omega

private lemma ircm_cutSteps_le [Fintype ιU] [DecidableEq ιU] {xU : ιU → H} {T : ℕ}
    (tr : IRCMTrace xU T)
    [DecidablePred fun t ↦ ∃ s ∈ tr.P t, HyperplaneCutsCluster xU (tr.w t) (tr.b t) s] :
    (tr.P 0).card + ((Finset.range T).filter fun t ↦
      ∃ s ∈ tr.P t, HyperplaneCutsCluster xU (tr.w t) (tr.b t) s).card ≤ Fintype.card ιU := by
  have hbound : ∀ n ≤ T, (tr.P 0).card + ((Finset.range n).filter fun t ↦
      ∃ s ∈ tr.P t, HyperplaneCutsCluster xU (tr.w t) (tr.b t) s).card ≤ (tr.P n).card := by
    intro n hn; induction n with
    | zero => simp
    | succ k ih =>
      have hk : k < T := hn; rw [Finset.range_add_one, Finset.filter_insert]; split_ifs with hcut
      · have := ih hk.le; have := tr.next_partition k hk ▸ card_lt_card_splitCutClusters xU
          (tr.w k) (tr.b k) (tr.part k hk.le) (tr.nonempty_clusters k hk.le) hcut
        rw [Finset.card_insert_of_notMem (by simp)]; omega
      · push Not at hcut; rw [tr.next_partition k hk, splitCutClusters_eq_self _ _ _ hcut]
        exact ih hk.le
  exact (hbound T le_rfl).trans
    (card_partition_le (tr.part T le_rfl) (tr.nonempty_clusters T le_rfl))

private lemma ircm_preOne_signSteps_lt [Fintype ιU] [DecidableEq ιU] {xU : ιU → H} {T : ℕ}
    (tr : IRCMTrace xU T) {B₁ : Finset ℕ}
    (hB1_sub : ∀ t ∈ B₁, t < T ∧ (tr.J t).Nonempty ∧ tr.deltaHat t < 1) :
    (B₁.card : ℝ) < 1 + (1 - tr.deltaHat 0) / tr.deltaTilde := by
  have hstep : ∀ n ≤ T, tr.deltaHat n < 1 →
      tr.deltaHat 0 + ((B₁.filter (· < n)).card : ℝ) * tr.deltaTilde ≤ tr.deltaHat n := by
    intro n hn hlt; induction n with
    | zero => simp
    | succ k ih =>
      have hk : k < T := hn; have hk_le1 := tr.deltaHat_mono (Nat.le_succ k) hn
      have ih' := ih hk.le (lt_of_le_of_lt hk_le1 hlt)
      rw [filter_lt_succ_eq B₁ k]; split_ifs with hkB
      · rw [Finset.card_insert_of_notMem (by simp), Nat.cast_add, Nat.cast_one]
        have hk_J := (hB1_sub k hkB).2.1; have hsucc := tr.deltaHat_succ k hk; split_ifs at hsucc
        rw [hsucc] at hlt ⊢
        rcases min_cases (tr.deltaHat k + tr.deltaTilde) 1 with h | h <;> linarith
      · exact ih'.trans hk_le1
  rcases B₁.eq_empty_or_nonempty with rfl | hB1
  · simp; linarith [div_pos (sub_pos.mpr tr.deltaHat_zero_lt_one) tr.deltaTilde_pos]
  · let tMax := B₁.max' hB1; have htMax := Finset.max'_mem B₁ hB1
    have hstepMax := hstep tMax (hB1_sub tMax htMax).1.le (hB1_sub tMax htMax).2.2
    have herase : B₁.filter (· < tMax) = B₁.erase tMax := Finset.ext fun t ↦ by
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h ↦ ⟨h.2.ne, h.1⟩, fun h ↦ ⟨h.2, lt_of_le_of_ne (Finset.le_max' B₁ t h.2) h.1⟩⟩
    rw [herase, Finset.card_erase_of_mem htMax, Nat.cast_sub hB1.card_pos, Nat.cast_one]
      at hstepMax
    linarith [(lt_div_iff₀ tr.deltaTilde_pos).mpr
      (by linarith [(hB1_sub tMax htMax).2.2] :
        ((B₁.card : ℝ) - 1) * tr.deltaTilde < 1 - tr.deltaHat 0)]

private lemma ircm_postOne_signSteps_le [Fintype ιU] [DecidableEq ιU] {xU : ιU → H} {T : ℕ}
    (tr : IRCMTrace xU T) {B₂ : Finset ℕ}
    (hB2_sub : ∀ t ∈ B₂, t < T ∧ (tr.J t).Nonempty ∧ tr.deltaHat t = 1) (hB2_ne : B₂.Nonempty) :
    B₂.card ≤ Fintype.card ιU - 1 := by
  classical
  obtain ⟨t₀, ht₀⟩ := hB2_ne; obtain ⟨ht₀_lt, _, ht₀_eq⟩ := hB2_sub t₀ ht₀
  have hex_one : ∃ t, tr.deltaHat t = 1 ∧ t ≤ T := ⟨t₀, ht₀_eq, ht₀_lt.le⟩
  let tStar := Nat.find hex_one; have htStar_spec := Nat.find_spec hex_one
  have htStar_lt_T : tStar < T := (Nat.find_min' hex_one ⟨ht₀_eq, ht₀_lt.le⟩).trans_lt ht₀_lt
  have htStar_pos : 0 < tStar := Nat.pos_of_ne_zero fun h0 ↦ by
    linarith [show tr.deltaHat 0 = 1 from h0 ▸ htStar_spec.1, tr.deltaHat_zero_lt_one]
  have hprev_J : (tr.J (tStar - 1)).Nonempty := by_contra fun hJ_empty ↦ by
    have hsucc := tr.deltaHat_succ (tStar - 1) (by omega); split_ifs at hsucc
    rw [Nat.sub_add_cancel htStar_pos] at hsucc
    exact Nat.find_min hex_one (by omega : tStar - 1 < tStar) ⟨hsucc ▸ htStar_spec.1, by omega⟩
  have hG_tStar_le : (tr.G tStar).card ≤ Fintype.card ιU - 1 := by
    obtain ⟨s₀, hs₀J⟩ := hprev_J
    have hs₀P := ircm_G_subset_P tr (by omega) (ircm_J_subset_G tr (by omega) hs₀J)
    obtain ⟨i₀, hi₀⟩ := tr.nonempty_clusters (tStar - 1) (by omega) s₀ hs₀P
    obtain ⟨u, hu_sp, hi_u⟩ := Finset.mem_biUnion.mp ((splitSingleCluster_biUnion xU
      (tr.w (tStar - 1)) (tr.b (tStar - 1)) s₀).symm ▸ hi₀)
    have huP : u ∈ tr.P tStar := by
      rw [← Nat.sub_add_cancel htStar_pos, tr.next_partition (tStar - 1) (by omega),
        mem_splitCutClusters_iff]; exact ⟨s₀, hs₀P, hu_sp⟩
    have hu_notG : u ∉ tr.G tStar := fun huG ↦ by
      rw [← Nat.sub_add_cancel htStar_pos, tr.G_succ (tStar - 1) (by omega), Finset.mem_sdiff,
        Finset.mem_union] at huG
      have huP_prev := huG.1.elim (fun h' ↦ ircm_G_subset_P tr (by omega) h')
        fun h' ↦ (tr.added_subset (tStar - 1) (by omega) u h').1
      exact huG.2 (Finset.mem_union_right _ ((by_contra fun hne ↦ Finset.disjoint_left.mp
        ((tr.part (tStar - 1) (by omega)).disjoint huP_prev hs₀P hne) hi_u hi₀ : u = s₀) ▸ hs₀J))
    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨ircm_G_subset_P tr htStar_lt_T.le, fun e ↦ hu_notG (e ▸ huP)⟩)
    have := card_partition_le (tr.part tStar htStar_lt_T.le)
      (tr.nonempty_clusters tStar htStar_lt_T.le); omega
  have hadded_empty : ∀ t, tStar ≤ t → t ≤ T → tr.added t = ∅ := fun t hst htT ↦
    Finset.eq_empty_iff_forall_notMem.mpr fun s hsAdd ↦ by
      obtain ⟨hsP, huncut, hdist⟩ := tr.added_subset t htT s hsAdd
      obtain ⟨i, his, hi_le⟩ := exists_abs_svmScore_le_centroid_of_uncut
        (tr.nonempty_clusters t htT s hsP) (tr.w t) (tr.b t) huncut
      have hcent := Finset.le_sup'
        (fun u ↦ |Optimization.svmScore (tr.w t) (tr.b t) (u.centroid ℝ xU)|) hsP
      rw [← finsetQuantile_one _ (tr.P_nonempty htT), ← le_antisymm (tr.deltaHat_pos_le_one htT).2
        (htStar_spec.1 ▸ tr.deltaHat_mono hst htT), ← tr.delta_eq t htT] at hcent
      linarith [hdist i his]
  have hB2_dec : ∀ n, tStar ≤ n → n ≤ T →
      (B₂.filter (· < n)).card + (tr.G n).card ≤ (tr.G tStar).card := by
    intro n hsn hnT; induction n, hsn using Nat.le_induction with
    | base => rw [Finset.filter_eq_empty_iff.mpr fun t ht hlt ↦
        Nat.find_min hex_one hlt ⟨(hB2_sub t ht).2.2, (hB2_sub t ht).1.le⟩,
        Finset.card_empty, zero_add]
    | succ k hsk ih =>
      have hkT : k < T := hnT; have ih' := ih hkT.le
      have hG_sub : tr.G (k + 1) ⊆ tr.G k \ tr.J k := fun s hs ↦ by
        rw [tr.G_succ k hkT, hadded_empty k hsk hkT.le, Finset.union_empty,
          Finset.mem_sdiff] at hs
        exact Finset.mem_sdiff.mpr ⟨hs.1, fun hJ ↦ hs.2 (Finset.mem_union_right _ hJ)⟩
      rw [filter_lt_succ_eq B₂ k]; split_ifs with hkB
      · obtain ⟨s, hsJ⟩ := (hB2_sub k hkB).2.1
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hG_sub.trans Finset.sdiff_subset, fun e ↦ (Finset.mem_sdiff.mp
            (hG_sub (e ▸ ircm_J_subset_G tr hkT.le hsJ))).2 hsJ⟩)
        rw [Finset.card_insert_of_notMem (by simp)]; omega
      · have := Finset.card_le_card (hG_sub.trans Finset.sdiff_subset); omega
  have := hB2_dec T htStar_lt_T.le le_rfl
  rw [Finset.filter_true_of_mem fun t ht ↦ (hB2_sub t ht).1] at this; omega

/-- Strict form of Theorem 6: any `T`-step `IRCMTrace` satisfies
`T < 2 m - k¹ + (1 - Δ̂¹) / Δ̃`. -/
theorem theorem6_ircm_finite_termination_lt [Fintype ιU] [DecidableEq ιU] {xU : ιU → H} {T : ℕ}
    (tr : IRCMTrace xU T) :
    (T : ℝ) < 2 * (Fintype.card ιU : ℝ) - ((tr.P 0).card : ℝ) +
      (1 - tr.deltaHat 0) / tr.deltaTilde := by
  classical
  let cutSteps := (Finset.range T).filter fun t ↦
    ∃ s ∈ tr.P t, HyperplaneCutsCluster xU (tr.w t) (tr.b t) s
  let signSteps := (Finset.range T) \ cutSteps
  let B₁ := signSteps.filter fun t ↦ tr.deltaHat t < 1
  let B₂ := signSteps.filter fun t ↦ tr.deltaHat t = 1
  have hT_split : T = cutSteps.card + B₁.card + B₂.card := by
    have h := Finset.card_filter_add_card_filter_not (s := signSteps) fun t ↦ tr.deltaHat t < 1
    have h2 := Finset.card_sdiff_add_card_inter (Finset.range T) cutSteps
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.card_range] at h2
    have hB2 : signSteps.filter (fun t ↦ ¬ tr.deltaHat t < 1) = B₂ := Finset.filter_congr
      fun t ht ↦ ⟨fun hlt ↦ le_antisymm (tr.deltaHat_pos_le_one
        (Finset.mem_range.mp (Finset.sdiff_subset ht)).le).2 (not_lt.mp hlt),
        fun e ↦ not_lt.mpr e.ge⟩
    rw [hB2] at h; change B₁.card + B₂.card = signSteps.card at h
    change signSteps.card + cutSteps.card = T at h2; omega
  have hsign_J : ∀ t ∈ signSteps, (tr.J t).Nonempty := fun t ht ↦
    (tr.continue_step t (Finset.mem_range.mp (Finset.sdiff_subset ht))).resolve_right fun h ↦
      (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨Finset.sdiff_subset ht, h⟩)
  have hcut_nat : (tr.P 0).card + cutSteps.card ≤ Fintype.card ιU := by
    simpa [cutSteps] using ircm_cutSteps_le tr
  have hm_ge_1 : 1 ≤ Fintype.card ιU := by have := tr.card_init; omega
  have hB1_lt := ircm_preOne_signSteps_lt tr (B₁ := B₁) fun t ht ↦
    let ⟨hs, hp⟩ := Finset.mem_filter.mp ht
    ⟨Finset.mem_range.mp (Finset.sdiff_subset hs), hsign_J t hs, hp⟩
  have hB2_le : (B₂.card : ℝ) ≤ (Fintype.card ιU : ℝ) - 1 := by
    by_cases hB2 : B₂.Nonempty
    · have h1 : (B₂.card : ℝ) ≤ ((Fintype.card ιU - 1 : ℕ) : ℝ) := Nat.cast_le.mpr <|
        ircm_postOne_signSteps_le tr (B₂ := B₂) (fun t ht ↦
          let ⟨hs, hp⟩ := Finset.mem_filter.mp ht
          ⟨Finset.mem_range.mp (Finset.sdiff_subset hs), hsign_J t hs, hp⟩) hB2
      rwa [Nat.cast_sub hm_ge_1, Nat.cast_one] at h1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB2, Finset.card_empty, Nat.cast_zero]
      linarith [show (1 : ℝ) ≤ (Fintype.card ιU : ℝ) by exact_mod_cast hm_ge_1]
  linarith [show ((tr.P 0).card : ℝ) + (cutSteps.card : ℝ) ≤ (Fintype.card ιU : ℝ) by
      exact_mod_cast hcut_nat,
    show (T : ℝ) = (cutSteps.card : ℝ) + (B₁.card : ℝ) + (B₂.card : ℝ) by
      exact_mod_cast hT_split]

/-- Algorithm 2 (`IRCM`) terminates after at most `2 m - k¹ + (1 - Δ̂¹) / Δ̃` iterations. -/
theorem theorem6_ircm_finite_termination [Fintype ιU] [DecidableEq ιU] {xU : ιU → H} {T : ℕ}
    (tr : IRCMTrace xU T) :
    (T : ℝ) ≤ 2 * (Fintype.card ιU : ℝ) - ((tr.P 0).card : ℝ) +
      (1 - tr.deltaHat 0) / tr.deltaTilde :=
  (theorem6_ircm_finite_termination_lt tr).le

end IRCMAlgorithm

section IRCMUpperBound

variable {ιL ιU H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Terminating reduced-partition upper bound for `(P3)`: given any nonempty cluster partition
`Q` of `Finset.univ` where `(w, b, ξ, η, z)` solves `(P4)` on `Q` and no cluster in `Q` is cut
by `(w, b)`, setting `z̃_i := z_q` for `i ∈ q` produces a `(P3)`-feasible point for
`M = bigMBound xL xU fBar`, so `fBar` upper-bounds `(P3)` at `M` (and at every `M' ≥ validBigM`
when `τ ≤ m`). -/
theorem theorem7_ircm_feasible_upper_bound [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    [DecidableEq ιU] {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hy : ∀ i, yL i = 1 ∨ yL i = -1) (hpos : ∃ i, yL i = 1) (hneg : ∃ i, yL i = -1) {τ : ℕ}
    {Q : Finset (Finset ιU)} (hpartQ : ProbabilityTheory.IsClusterPartition Finset.univ Q id)
    (hneQ : ∀ q ∈ Q, q.Nonempty) {M_P4 : ℝ}
    {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : Finset ιU → ℝ}
    (hopt : IsClusteredCS3VMOptimal xL yL Q (fun q ↦ q.centroid ℝ xU) (fun q ↦ (q.card : ℝ))
      C₁ C₂ τ M_P4 w b ξ η z)
    (hnocutQ : ∀ q ∈ Q, ¬ HyperplaneCutsCluster xU w b q) :
    let fBar := cs3vmObj C₁ C₂ w ξ η
    let M := bigMBound xL xU fBar
    let zTilde : ιU → ℝ := fun i ↦ z (clusterOf Q hpartQ i)
    IsCS3VMFeasible xL yL xU τ M w b ξ η zTilde ∧
    (∀ w' b' ξ' η' z', IsCS3VMOptimal xL yL xU C₁ C₂ τ M w' b' ξ' η' z' →
      cs3vmObj C₁ C₂ w' ξ' η' ≤ fBar) ∧
    (τ ≤ Fintype.card ιU → ∀ {M' : ℝ}, validBigM xL yL xU C₁ C₂ τ ≤ M' →
      ∀ w' b' ξ' η' z', IsCS3VMOptimal xL yL xU C₁ C₂ τ M' w' b' ξ' η' z' →
        cs3vmObj C₁ C₂ w' ξ' η' ≤ fBar) :=
  theorem4_rcm_feasible_upper_bound hC₁ hC₂ hy hpos hneg hpartQ hneQ hopt hnocutQ

/-- At a terminating step `T` of `IRCM` (`tr.J T = ∅` and no cluster in `tr.P T` is cut), any
block `B ⊆ tr.P T` that is either a singleton or merges discarded clusters in `tr.G T` with
residual clusters on the same side of `(tr.w T, tr.b T)` forms an uncut merged cluster
`B.biUnion id`. -/
theorem ircm_mergedCluster_not_cut [Fintype ιU] [DecidableEq ιU] {xU : ιU → H} {T : ℕ}
    (tr : IRCMTrace xU T) (hJ : tr.J T = ∅)
    (huncutP : ∀ s ∈ tr.P T, ¬ HyperplaneCutsCluster xU (tr.w T) (tr.b T) s)
    {B : Finset (Finset ιU)} (hBP : B ⊆ tr.P T)
    (hside : B.card = 1 ∨
      ((∀ s ∈ B, s ∈ tr.G T → ∀ i ∈ s,
          0 < Optimization.svmScore (tr.w (T - 1)) (tr.b (T - 1)) (xU i)) ∧
        (∀ s ∈ B, s ∉ tr.G T → ∀ i ∈ s, 0 ≤ Optimization.svmScore (tr.w T) (tr.b T) (xU i))) ∨
      ((∀ s ∈ B, s ∈ tr.G T → ∀ i ∈ s,
          Optimization.svmScore (tr.w (T - 1)) (tr.b (T - 1)) (xU i) < 0) ∧
        (∀ s ∈ B, s ∉ tr.G T → ∀ i ∈ s, Optimization.svmScore (tr.w T) (tr.b T) (xU i) ≤ 0))) :
    ¬ HyperplaneCutsCluster xU (tr.w T) (tr.b T) (B.biUnion id) := by
  have hdisc_sign : ∀ s ∈ tr.G T, ∀ i ∈ s,
      SignType.sign (Optimization.svmScore (tr.w (T - 1)) (tr.b (T - 1)) (xU i)) =
        SignType.sign (Optimization.svmScore (tr.w T) (tr.b T) (xU i)) := by
    intro s hsG i hi; cases T with
    | zero => simp [tr.G_zero] at hsG
    | succ k =>
      simp only [Nat.add_sub_cancel]
      exact Classical.byContradiction fun hneq ↦ Finset.notMem_empty s <| hJ ▸ by
        rw [tr.J_succ k (Nat.lt_succ_self k), Finset.mem_filter]; exact ⟨hsG, i, hi, hneq⟩
  rcases hside with hcard1 | ⟨hposG, hposR⟩ | ⟨hnegG, hnegR⟩
  · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hcard1
    rw [Finset.singleton_biUnion, id_eq]; exact huncutP s (hBP (Finset.mem_singleton_self s))
  all_goals rw [not_hyperplaneCutsCluster_iff, clusterOnSameSide_iff]
  · refine Or.inl fun i hi ↦ let ⟨s, hsB, his⟩ := Finset.mem_biUnion.mp hi; dite (s ∈ tr.G T)
      (fun h ↦ (sign_eq_one_iff.mp (hdisc_sign s h i his ▸
        sign_eq_one_iff.mpr (hposG s hsB h i his))).le) (hposR s hsB · i his)
  · refine Or.inr fun i hi ↦ let ⟨s, hsB, his⟩ := Finset.mem_biUnion.mp hi; dite (s ∈ tr.G T)
      (fun h ↦ (sign_eq_neg_one_iff.mp (hdisc_sign s h i his ▸
        sign_eq_neg_one_iff.mpr (hnegG s hsB h i his))).le) (hnegR s hsB · i his)

/-- Given a partition `blocks` of `tr.P T` into nonempty blocks, the merged family
`Q := blocks.image (fun B ↦ B.biUnion id)` is a cluster partition of `Finset.univ` into
nonempty clusters. -/
lemma ircm_reducedPartition_isClusterPartition [Fintype ιU] [DecidableEq ιU] {xU : ιU → H}
    {T : ℕ} (tr : IRCMTrace xU T) {blocks : Finset (Finset (Finset ιU))}
    (hpartB : ProbabilityTheory.IsClusterPartition (tr.P T) blocks id)
    (hneB : ∀ B ∈ blocks, B.Nonempty) :
    let Q : Finset (Finset ιU) := blocks.image fun B ↦ B.biUnion id
    ProbabilityTheory.IsClusterPartition Finset.univ Q id ∧ (∀ q ∈ Q, q.Nonempty) := by
  intro Q
  refine ⟨⟨Finset.ext fun i ↦ by
    simp only [Q, Finset.mem_biUnion, id_eq, Finset.mem_image, Finset.mem_univ, iff_true]
    obtain ⟨s, hsP, his⟩ := (tr.part T le_rfl).exists_mem_of_mem (Finset.mem_univ i)
    obtain ⟨B, hBb, hsB⟩ := hpartB.exists_mem_of_mem hsP
    exact ⟨B.biUnion id, ⟨B, hBb, rfl⟩, Finset.mem_biUnion.mpr ⟨s, hsB, his⟩⟩,
    fun q₁ hq₁ q₂ hq₂ hne_q ↦ by
      obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hq₁
      obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hq₂
      have hdisjB := Finset.disjoint_left.mp (hpartB.disjoint hB₁ hB₂ fun e ↦ hne_q (e ▸ rfl))
      refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
      obtain ⟨s₁, hs₁, his₁⟩ := Finset.mem_biUnion.mp hi₁
      obtain ⟨s₂, hs₂, his₂⟩ := Finset.mem_biUnion.mp hi₂
      exact Finset.disjoint_left.mp ((tr.part T le_rfl).disjoint (hpartB.subset hB₁ hs₁)
        (hpartB.subset hB₂ hs₂) fun e ↦ hdisjB hs₁ (e ▸ hs₂)) his₁ his₂⟩, fun q hq ↦ ?_⟩
  obtain ⟨B, hBb, rfl⟩ := Finset.mem_image.mp hq; obtain ⟨s, hsB⟩ := hneB B hBb
  obtain ⟨i, his⟩ := tr.nonempty_clusters T le_rfl s (hpartB.subset hBb hsB)
  exact ⟨i, Finset.mem_biUnion.mpr ⟨s, hsB, his⟩⟩

/-- Terminating `(P4)` solution on the reduced cluster partition induced by a same-side block
partition of `tr.P T` at termination of `IRCM` (`tr.J T = ∅`, no cut clusters in `tr.P T`) yields
a feasible point and upper bound for Problem `(P3)`. -/
theorem theorem7_of_ircmTrace [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)] [DecidableEq ιU]
    {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hy : ∀ i, yL i = 1 ∨ yL i = -1) (hpos : ∃ i, yL i = 1) (hneg : ∃ i, yL i = -1)
    {τ : ℕ} {T : ℕ} (tr : IRCMTrace xU T) (hJ : tr.J T = ∅)
    (huncutP : ∀ s ∈ tr.P T, ¬ HyperplaneCutsCluster xU (tr.w T) (tr.b T) s)
    {blocks : Finset (Finset (Finset ιU))}
    (hpartB : ProbabilityTheory.IsClusterPartition (tr.P T) blocks id)
    (hneB : ∀ B ∈ blocks, B.Nonempty)
    (hsideB : ∀ B ∈ blocks, B.card = 1 ∨
      ((∀ s ∈ B, s ∈ tr.G T → ∀ i ∈ s,
          0 < Optimization.svmScore (tr.w (T - 1)) (tr.b (T - 1)) (xU i)) ∧
        (∀ s ∈ B, s ∉ tr.G T → ∀ i ∈ s, 0 ≤ Optimization.svmScore (tr.w T) (tr.b T) (xU i))) ∨
      ((∀ s ∈ B, s ∈ tr.G T → ∀ i ∈ s,
          Optimization.svmScore (tr.w (T - 1)) (tr.b (T - 1)) (xU i) < 0) ∧
        (∀ s ∈ B, s ∉ tr.G T → ∀ i ∈ s, Optimization.svmScore (tr.w T) (tr.b T) (xU i) ≤ 0)))
    {M_P4 : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : Finset ιU → ℝ}
    (hopt : IsClusteredCS3VMOptimal xL yL (blocks.image fun B ↦ B.biUnion id)
      (fun q ↦ q.centroid ℝ xU) (fun q ↦ (q.card : ℝ)) C₁ C₂ τ M_P4 (tr.w T) (tr.b T) ξ η z) :
    let Q := blocks.image fun B ↦ B.biUnion id
    let hpartQ := (ircm_reducedPartition_isClusterPartition tr hpartB hneB).1
    let fBar := cs3vmObj C₁ C₂ (tr.w T) ξ η
    let M := bigMBound xL xU fBar
    let zTilde : ιU → ℝ := fun i ↦ z (clusterOf Q hpartQ i)
    IsCS3VMFeasible xL yL xU τ M (tr.w T) (tr.b T) ξ η zTilde ∧
    (∀ w' b' ξ' η' z', IsCS3VMOptimal xL yL xU C₁ C₂ τ M w' b' ξ' η' z' →
      cs3vmObj C₁ C₂ w' ξ' η' ≤ fBar) ∧
    (τ ≤ Fintype.card ιU → ∀ {M' : ℝ}, validBigM xL yL xU C₁ C₂ τ ≤ M' →
      ∀ w' b' ξ' η' z', IsCS3VMOptimal xL yL xU C₁ C₂ τ M' w' b' ξ' η' z' →
        cs3vmObj C₁ C₂ w' ξ' η' ≤ fBar) := by
  obtain ⟨hpartQ, hneQ⟩ := ircm_reducedPartition_isClusterPartition tr hpartB hneB
  refine theorem7_ircm_feasible_upper_bound hC₁ hC₂ hy hpos hneg hpartQ hneQ hopt fun q hq ↦ ?_
  obtain ⟨B, hBb, rfl⟩ := Finset.mem_image.mp hq
  exact ircm_mergedCluster_not_cut tr hJ huncutP (hpartB.subset hBb) (hsideB B hBb)

end IRCMUpperBound

end Papers.arxiv_2303_12532
