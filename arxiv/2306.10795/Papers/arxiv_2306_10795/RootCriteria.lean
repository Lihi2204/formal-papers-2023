module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhajit Ghosh, "On the number of
   components of random polynomial lemniscates", arXiv:2306.10795,
   https://arxiv.org/abs/2306.10795, DOI: https://doi.org/10.1214/24-ejp1147. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10795.Defs

import TauCeti.Topology.ConnectedComponents

/-!
# Isolated Roots, Good Roots, Taylor Criteria, and Root-Partition Identities

Deterministic component lower/upper criteria (`\eqref{isolated}`,
`\eqref{sufficient condition for component}`, `\eqref{Good root}`,
`\eqref{suff cond for ball outside the lemniscate}`), root-partition identities
(`\eqref{e1}`–`\eqref{e8}`), and `[Nontrivial]` positive/negative witnesses for
Subhajit Ghosh, *On the Number of components of random polynomial lemniscates*
(`main.tex`, Sections 2–4).


## Main declarations

- **Isolated roots & Taylor lower-bound criteria** (`\eqref{isolated}`,
  `\eqref{sufficient condition for component}`):
  `Papers.arxiv_2306_10795.IsIsolatedRootComponent`,
  `Papers.arxiv_2306_10795.isIsolatedRootComponent_def`,
  `Papers.arxiv_2306_10795.card_filter_isIsolatedRootComponent_le`,
  `Papers.arxiv_2306_10795.IsIsolatedRootAt`, `Papers.arxiv_2306_10795.isIsolatedRootAt_def`,
  `Papers.arxiv_2306_10795.isIsolatedRootAt_imp_isIsolatedRootComponent`,
  `Papers.arxiv_2306_10795.card_filter_isIsolatedRootAt_le`,
  `Papers.arxiv_2306_10795.norm_eval_ge_one_on_sphere_of_taylor_sum`,
  `Papers.arxiv_2306_10795.isIsolatedRootAt_zero_of_taylor_sum`,
  `Papers.arxiv_2306_10795.norm_eval_ge_one_on_sphere_of_taylor_div_sq`,
  `Papers.arxiv_2306_10795.isIsolatedRootAt_zero_of_taylor_div_sq`,
  `Papers.arxiv_2306_10795.norm_eval_ge_one_on_sphere_of_taylor_inv_sq_pow`,
  `Papers.arxiv_2306_10795.isIsolatedRootAt_zero_of_taylor_inv_sq_pow`.
- **Good roots & Taylor upper-bound criterion** (`\eqref{Good root}`,
  `\eqref{suff cond for ball outside the lemniscate}`):
  `Papers.arxiv_2306_10795.IsGoodRootAt`, `Papers.arxiv_2306_10795.isGoodRootAt_def`,
  `Papers.arxiv_2306_10795.ball_subset_lemniscate_one_of_taylor_lt_one`,
  `Papers.arxiv_2306_10795.natCard_lemniscate_one_le_natDegree_sub_card_of_isGoodRootAt`,
  `Papers.arxiv_2306_10795.natCard_lemniscate_one_monicFromRoots_le_sub_card_image`,
  `Papers.arxiv_2306_10795.natCard_lemniscate_one_monicFromRoots_le_sub_card`,
  `Papers.arxiv_2306_10795.natCard_lemniscate_one_monicFromRoots_le_sub_card_of_sep`.
- **Deterministic root-partition identities** (`\eqref{e1}`–`\eqref{e8}`):
  `Papers.arxiv_2306_10795.compCountWithRoots`,
  `Papers.arxiv_2306_10795.compCountWithRoots_def`,
  `Papers.arxiv_2306_10795.sum_compCountWithRoots`,
  `Papers.arxiv_2306_10795.sum_mul_compCountWithRoots`,
  `Papers.arxiv_2306_10795.natCard_lemniscate_le_sub_largeRootCount_add_sum_ge`,
  `Papers.arxiv_2306_10795.mul_sum_compCountWithRoots_filter_ge_le`,
  `Papers.arxiv_2306_10795.sum_compCountWithRoots_filter_ge_le_div`,
  `Papers.arxiv_2306_10795.sum_compCountWithRoots_filter_ge_cast_le_div`,
  `Papers.arxiv_2306_10795.measurable_compCountWithRoots`,
  `Papers.arxiv_2306_10795.integrable_sum_compCountWithRoots_filter_ge_randomRootPoly`.
- **`[Nontrivial]` witnesses & errata counterexample**:
  `Papers.arxiv_2306_10795.exists_isIsolatedRootComponent_witness`,
  `Papers.arxiv_2306_10795.exists_not_isIsolatedRootComponent_witness`,
  `Papers.arxiv_2306_10795.exists_isGoodRootAt_witness`,
  `Papers.arxiv_2306_10795.exists_not_isGoodRootAt_witness`,
  `Papers.arxiv_2306_10795.exists_isGoodRootAt_repeated_root_counterexample`.

## Source correspondence

- `\eqref{isolated}` (`main.tex`, lines 468–473) —
  `Papers.arxiv_2306_10795.IsIsolatedRootComponent`,
  `Papers.arxiv_2306_10795.IsIsolatedRootAt`,
  `Papers.arxiv_2306_10795.card_filter_isIsolatedRootComponent_le`,
  `Papers.arxiv_2306_10795.card_filter_isIsolatedRootAt_le`.
- `\eqref{sufficient condition for component}` (`main.tex`, lines 475–490) —
  `Papers.arxiv_2306_10795.norm_eval_ge_one_on_sphere_of_taylor_sum`,
  `Papers.arxiv_2306_10795.isIsolatedRootAt_zero_of_taylor_sum`,
  `Papers.arxiv_2306_10795.norm_eval_ge_one_on_sphere_of_taylor_div_sq`,
  `Papers.arxiv_2306_10795.isIsolatedRootAt_zero_of_taylor_div_sq`,
  `Papers.arxiv_2306_10795.norm_eval_ge_one_on_sphere_of_taylor_inv_sq_pow`,
  `Papers.arxiv_2306_10795.isIsolatedRootAt_zero_of_taylor_inv_sq_pow`.
- `\eqref{Good root}` and `\eqref{suff cond for ball outside the lemniscate}`
  (`main.tex`, lines 549–571) — `Papers.arxiv_2306_10795.IsGoodRootAt`,
  `Papers.arxiv_2306_10795.ball_subset_lemniscate_one_of_taylor_lt_one`,
  `Papers.arxiv_2306_10795.natCard_lemniscate_one_monicFromRoots_le_sub_card_of_sep`.
- `\eqref{e1}`–`\eqref{e8}` (`main.tex`, lines 780–807) —
  `Papers.arxiv_2306_10795.compCountWithRoots`,
  `Papers.arxiv_2306_10795.sum_compCountWithRoots`,
  `Papers.arxiv_2306_10795.sum_mul_compCountWithRoots`,
  `Papers.arxiv_2306_10795.natCard_lemniscate_le_sub_largeRootCount_add_sum_ge`,
  `Papers.arxiv_2306_10795.sum_compCountWithRoots_filter_ge_le_div`.

## Formalization Notes

- In `main.tex`, lines 549–555 (`\eqref{Good root}`), the source condition
  `\min_{j \ne i} |z_i - z_j| > 3 r` enforces distinctness of indexed roots. When abstracted
  to the polynomial-level predicate `Papers.arxiv_2306_10795.IsGoodRootAt Q w r`, passing from
  an index subset `S \subseteq \mathrm{range}\, n` to `n - S.\mathrm{card}` requires
  `Set.InjOn z S` (or index separation), as witnessed by
  `Papers.arxiv_2306_10795.exists_isGoodRootAt_repeated_root_counterexample` at `n = 2`,
  `z \equiv 0`, `S = \{0, 1\}`, `r = 1 / 2`.
- In `main.tex`, line 770, the per-term bound `\le 1 / (2 n ^ 2)` for `2 \le k \le n` fails at
  `k = 2` for every `n \ge 2` since `(n - 1) / n ^ 3 \ge 1 / (2 n ^ 2)`.
  `Papers.arxiv_2306_10795.norm_eval_ge_one_on_sphere_of_taylor_inv_sq_pow` replaces it by the
  sharp geometric bound `((n : ℝ) ^ 2)⁻¹ ^ (k - 1)` whose sum over `2 \le k \le n` is at most
  `1 / (n ^ 2 - 1) \le 1 / 3 < 1 / 2`.
- In `main.tex`, line 806 (`\eqref{e8}`), dividing by the root-count threshold `M` requires `0 < M`.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Polynomial ProbabilityTheory Set Topology

namespace Papers.arxiv_2306_10795

noncomputable section

/-! ### 1. Isolated roots and Taylor lower-bound criteria -/

/-- A point `w : ℂ` forms an isolated root component of `Q` (`\eqref{isolated}`) if there is a
disk containing `w` and no other root of `Q` whose boundary stays outside `Q.lemniscate 1`. -/
def IsIsolatedRootComponent (Q : ℂ[X]) (w : ℂ) : Prop :=
  ∃ c : ℂ, ∃ r > 0, w ∈ Metric.ball c r ∧ Q.IsRoot w ∧
    (∀ α, Q.IsRoot α → α ∈ Metric.ball c r → α = w) ∧
    ∀ ζ ∈ Metric.sphere c r, 1 ≤ ‖Q.eval ζ‖

/-- Definitional unfolding of `IsIsolatedRootComponent`. -/
theorem isIsolatedRootComponent_def (Q : ℂ[X]) (w : ℂ) :
    IsIsolatedRootComponent Q w ↔
      ∃ c : ℂ, ∃ r > 0, w ∈ Metric.ball c r ∧ Q.IsRoot w ∧
        (∀ α, Q.IsRoot α → α ∈ Metric.ball c r → α = w) ∧
        ∀ ζ ∈ Metric.sphere c r, 1 ≤ ‖Q.eval ζ‖ :=
  Iff.rfl

private lemma connectedComponentIn_lemniscate_subset_ball_of_sphere_ge {Q : ℂ[X]}
    {c w : ℂ} {r : ℝ} (hw : w ∈ Q.lemniscate 1) (hw_ball : w ∈ Metric.ball c r)
    (hsph : ∀ ζ ∈ Metric.sphere c r, 1 ≤ ‖Q.eval ζ‖) :
    connectedComponentIn (Q.lemniscate 1) w ⊆ Metric.ball c r := by
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
    Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl
    (disjoint_left.mpr fun z hz1 hz2 ↦ hz2 (Metric.ball_subset_closedBall hz1))
    (fun z hz ↦ ?_) ⟨w, mem_connectedComponentIn hw, hw_ball⟩
  have hzL : z ∈ Q.lemniscate 1 := connectedComponentIn_subset _ _ hz
  by_cases hzb : z ∈ Metric.ball c r
  · exact Or.inl hzb
  · refine Or.inr fun hzc ↦ ?_
    have hzs : z ∈ Metric.sphere c r := by
      rw [← Metric.closedBall_sdiff_ball]
      exact ⟨hzc, hzb⟩
    exact not_le_of_gt (Polynomial.mem_lemniscate.mp hzL) (hsph z hzs)

/-- Distinct roots satisfying `IsIsolatedRootComponent Q` lie in distinct connected components of
`Q.lemniscate 1`. -/
theorem card_filter_isIsolatedRootComponent_le (Q : ℂ[X]) (S : Finset ℂ) :
    (@Finset.filter _ (IsIsolatedRootComponent Q) (Classical.decPred _) S).card ≤
      Nat.card (ConnectedComponents ↥(Q.lemniscate 1)) := by
  classical
  have : Finite (ConnectedComponents ↥(Q.lemniscate 1)) :=
    Q.finite_connectedComponents_lemniscate 1
  have hmem : ∀ w : ↥(S.filter (IsIsolatedRootComponent Q)), w.1 ∈ Q.lemniscate 1 := fun w ↦ by
    obtain ⟨_, _, _, _, hw_root, _, _⟩ := (Finset.mem_filter.mp w.2).2
    rw [Polynomial.mem_lemniscate, hw_root.eq_zero, norm_zero]
    exact one_pos
  let f : ↥(S.filter (IsIsolatedRootComponent Q)) → ConnectedComponents ↥(Q.lemniscate 1) :=
    fun w ↦ ConnectedComponents.mk ⟨w.1, hmem w⟩
  have hinj : Function.Injective f := fun w₁ w₂ heq ↦ by
    have hcomp : connectedComponentIn (Q.lemniscate 1) w₁.1 =
        connectedComponentIn (Q.lemniscate 1) w₂.1 :=
      (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (hmem w₁) (hmem w₂)).mp heq
    obtain ⟨c, r, _, hw₁_ball, _, huniq, hsph⟩ := (Finset.mem_filter.mp w₁.2).2
    obtain ⟨_, _, _, _, hw₂_root, _, _⟩ := (Finset.mem_filter.mp w₂.2).2
    have hw₂_comp : w₂.1 ∈ connectedComponentIn (Q.lemniscate 1) w₁.1 :=
      hcomp ▸ mem_connectedComponentIn (hmem w₂)
    exact Subtype.ext (huniq w₂.1 hw₂_root
      (connectedComponentIn_lemniscate_subset_ball_of_sphere_ge
        (hmem w₁) hw₁_ball hsph hw₂_comp)).symm
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
    Nat.card_le_card_of_injective f hinj

/-- Index-level isolated root predicate (`\eqref{isolated}`) for `monicFromRoots n z`. -/
def IsIsolatedRootAt (n : ℕ) (z : ℕ → ℂ) (i : ℕ) : Prop :=
  ∃ c : ℂ, ∃ r > 0, z i ∈ Metric.ball c r ∧
    (∀ j ∈ Finset.range n, j ≠ i → z j ∉ Metric.ball c r) ∧
    ∀ ζ ∈ Metric.sphere c r, 1 ≤ ‖(monicFromRoots n z).eval ζ‖

/-- Definitional unfolding of `IsIsolatedRootAt`. -/
theorem isIsolatedRootAt_def (n : ℕ) (z : ℕ → ℂ) (i : ℕ) :
    IsIsolatedRootAt n z i ↔
      ∃ c : ℂ, ∃ r > 0, z i ∈ Metric.ball c r ∧
        (∀ j ∈ Finset.range n, j ≠ i → z j ∉ Metric.ball c r) ∧
        ∀ ζ ∈ Metric.sphere c r, 1 ≤ ‖(monicFromRoots n z).eval ζ‖ :=
  Iff.rfl

/-- Any index `i ∈ Finset.range n` satisfying `IsIsolatedRootAt n z i` gives an isolated root
component `IsIsolatedRootComponent (monicFromRoots n z) (z i)`. -/
theorem isIsolatedRootAt_imp_isIsolatedRootComponent {n : ℕ} {z : ℕ → ℂ} {i : ℕ}
    (hi : i ∈ Finset.range n) (hiso : IsIsolatedRootAt n z i) :
    IsIsolatedRootComponent (monicFromRoots n z) (z i) := by
  obtain ⟨c, r, hr, hzi, hsep, hsph⟩ := hiso
  refine ⟨c, r, hr, hzi, (isRoot_monicFromRoots_iff n z (z i)).mpr ⟨i, hi, rfl⟩, ?_, hsph⟩
  intro α hα hα_ball
  obtain ⟨j, hj, rfl⟩ := (isRoot_monicFromRoots_iff n z α).mp hα
  by_contra hne
  exact hsep j hj (fun hji ↦ hne (congrArg z hji)) hα_ball

/-- The number of isolated root indices in `Finset.range n` is at most the number of connected
components of `(monicFromRoots n z).lemniscate 1`. -/
theorem card_filter_isIsolatedRootAt_le (n : ℕ) (z : ℕ → ℂ) :
    (@Finset.filter _ (IsIsolatedRootAt n z) (Classical.decPred _) (Finset.range n)).card ≤
      Nat.card (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) := by
  classical
  let S := (Finset.range n).filter (IsIsolatedRootAt n z)
  have hinj : Set.InjOn z S := fun i hi j hj heq ↦ by
    obtain ⟨_, c, r, _, hzi, hsep, _⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj_range, _⟩ := Finset.mem_filter.mp hj
    by_contra hne
    exact hsep j hj_range (Ne.symm hne) (heq ▸ hzi)
  have hsub : S.image z ⊆ (S.image z).filter (IsIsolatedRootComponent (monicFromRoots n z)) := by
    intro w hw
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hi_range, hiso⟩ := Finset.mem_filter.mp hiS
    exact Finset.mem_filter.mpr ⟨hw, isIsolatedRootAt_imp_isIsolatedRootComponent hi_range hiso⟩
  calc S.card
      = (S.image z).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((S.image z).filter (IsIsolatedRootComponent (monicFromRoots n z))).card :=
        Finset.card_le_card hsub
    _ ≤ Nat.card (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) :=
        card_filter_isIsolatedRootComponent_le (monicFromRoots n z) (S.image z)

private lemma eval_sub_root_eq_deriv_add_sum_Icc {Q : ℂ[X]} {w : ℂ} (hw : Q.IsRoot w)
    (hQ : 1 ≤ Q.natDegree) (ζ : ℂ) :
    Q.eval ζ = Q.derivative.eval w * (ζ - w) +
      ∑ k ∈ Finset.Icc 2 Q.natDegree, (Polynomial.hasseDeriv k Q).eval w * (ζ - w) ^ k := by
  rw [eval_eq_sum_hasseDeriv_sub Q w ζ, Finset.range_eq_Ico,
    ← Finset.insert_Ico_succ_left_eq_Ico (by omega : 0 < Q.natDegree + 1),
    Finset.sum_insert (by simp)]
  simp only [Polynomial.hasseDeriv_zero', pow_zero, mul_one, hw.eq_zero, zero_add]
  rw [show Order.succ 0 = 1 from rfl,
    ← Finset.insert_Ico_succ_left_eq_Ico (by omega : 1 < Q.natDegree + 1),
    Finset.sum_insert (by simp)]
  simp only [Polynomial.hasseDeriv_one', pow_one, Order.succ_eq_add_one]
  rw [show Finset.Ico (1 + 1) (Q.natDegree + 1) = Finset.Icc 2 Q.natDegree from by
    ext; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]

/-- General Taylor lower-bound criterion (`\eqref{sufficient condition for component}`): if `w`
is a root of `Q` satisfying `2 ≤ ‖Q'.eval w‖ * r` and the higher-order Taylor tail sum over
`k ∈ Icc 2 Q.natDegree` is at most `(1 / 2) * ‖Q'.eval w‖`, then `1 ≤ ‖Q.eval ζ‖` on
`Metric.sphere w r`. -/
theorem norm_eval_ge_one_on_sphere_of_taylor_sum {Q : ℂ[X]} {w : ℂ} (hw : Q.IsRoot w)
    {r : ℝ} (hr : 0 < r) (hderiv : 2 ≤ ‖Q.derivative.eval w‖ * r)
    (htail : ∑ k ∈ Finset.Icc 2 Q.natDegree,
      ‖(Polynomial.hasseDeriv k Q).eval w‖ * r ^ (k - 1) ≤ (1 / 2) * ‖Q.derivative.eval w‖)
    {ζ : ℂ} (hζ : ζ ∈ Metric.sphere w r) :
    1 ≤ ‖Q.eval ζ‖ := by
  have hQ : 1 ≤ Q.natDegree := by
    by_contra! h0
    have hdeg0 : Q.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C,
      Polynomial.eval_zero, norm_zero, zero_mul] at hderiv
    linarith
  have hζr : ‖ζ - w‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hζ
  rw [eval_sub_root_eq_deriv_add_sum_Icc hw hQ ζ]
  have htail_norm :
      ‖∑ k ∈ Finset.Icc 2 Q.natDegree, (Polynomial.hasseDeriv k Q).eval w * (ζ - w) ^ k‖ ≤
        r * ((1 / 2) * ‖Q.derivative.eval w‖) := by
    calc ‖∑ k ∈ Finset.Icc 2 Q.natDegree, (Polynomial.hasseDeriv k Q).eval w * (ζ - w) ^ k‖
        ≤ ∑ k ∈ Finset.Icc 2 Q.natDegree,
            ‖(Polynomial.hasseDeriv k Q).eval w * (ζ - w) ^ k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.Icc 2 Q.natDegree,
            r * (‖(Polynomial.hasseDeriv k Q).eval w‖ * r ^ (k - 1)) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
          rw [norm_mul, norm_pow, hζr]
          conv_lhs => rhs; rw [show k = (k - 1) + 1 by omega, pow_succ]
          ring
      _ = r * ∑ k ∈ Finset.Icc 2 Q.natDegree,
            ‖(Polynomial.hasseDeriv k Q).eval w‖ * r ^ (k - 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ r * ((1 / 2) * ‖Q.derivative.eval w‖) := mul_le_mul_of_nonneg_left htail hr.le
  have hrev : ‖Q.derivative.eval w * (ζ - w)‖ -
      ‖∑ k ∈ Finset.Icc 2 Q.natDegree, (Polynomial.hasseDeriv k Q).eval w * (ζ - w) ^ k‖ ≤
      ‖Q.derivative.eval w * (ζ - w) +
        ∑ k ∈ Finset.Icc 2 Q.natDegree, (Polynomial.hasseDeriv k Q).eval w * (ζ - w) ^ k‖ := by
    have h' := norm_sub_le (Q.derivative.eval w * (ζ - w) +
      ∑ k ∈ Finset.Icc 2 Q.natDegree, (Polynomial.hasseDeriv k Q).eval w * (ζ - w) ^ k)
      (∑ k ∈ Finset.Icc 2 Q.natDegree, (Polynomial.hasseDeriv k Q).eval w * (ζ - w) ^ k)
    simpa only [add_sub_cancel_right] using sub_le_iff_le_add.mpr h'
  have hlead : ‖Q.derivative.eval w * (ζ - w)‖ = ‖Q.derivative.eval w‖ * r := by
    rw [norm_mul, hζr]
  linarith

private lemma isIsolatedRootAt_zero_of_sphere {n : ℕ} {z : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hsep : ∀ j ∈ Finset.Ico 1 n, r < ‖z 0 - z j‖)
    (hsph : ∀ ζ ∈ Metric.sphere (z 0) r, 1 ≤ ‖(monicFromRoots n z).eval ζ‖) :
    IsIsolatedRootAt n z 0 := by
  refine ⟨z 0, r, hr, Metric.mem_ball_self hr, ?_, hsph⟩
  intro j hj hj0
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, not_lt]
  exact (hsep j (Finset.mem_Ico.mpr ⟨by omega, Finset.mem_range.mp hj⟩)).le

/-- General sum-form Taylor sufficient condition for `IsIsolatedRootAt n z 0`. -/
theorem isIsolatedRootAt_zero_of_taylor_sum {n : ℕ} {z : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hderiv : 2 ≤ ‖(monicFromRoots n z).derivative.eval (z 0)‖ * r)
    (htail : ∑ k ∈ Finset.Icc 2 n,
      ‖(Polynomial.hasseDeriv k (monicFromRoots n z)).eval (z 0)‖ * r ^ (k - 1) ≤
        (1 / 2) * ‖(monicFromRoots n z).derivative.eval (z 0)‖)
    (hsep : ∀ j ∈ Finset.Ico 1 n, r < ‖z 0 - z j‖) :
    IsIsolatedRootAt n z 0 := by
  have hn : 1 ≤ n := by
    by_contra! h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp only [monicFromRoots_zero, Polynomial.derivative_one, Polynomial.eval_zero, norm_zero,
      zero_mul] at hderiv
    linarith
  refine isIsolatedRootAt_zero_of_sphere hr hsep fun ζ hζ ↦ ?_
  have hroot : (monicFromRoots n z).IsRoot (z 0) :=
    (isRoot_monicFromRoots_iff n z (z 0)).mpr ⟨0, Finset.mem_range.mpr hn, rfl⟩
  exact norm_eval_ge_one_on_sphere_of_taylor_sum hroot hr hderiv
    (by rwa [natDegree_monicFromRoots]) hζ

/-- Specialization of the Taylor lower-bound criterion using the uniform per-term bound
`1 / (2 * n ^ 2)` (`DiskComponents`). -/
theorem norm_eval_ge_one_on_sphere_of_taylor_div_sq {Q : ℂ[X]} {w : ℂ} (hw : Q.IsRoot w)
    {n : ℕ} (hdeg : Q.natDegree ≤ n) {r : ℝ} (hr : 0 < r)
    (hderiv : 2 ≤ ‖Q.derivative.eval w‖ * r)
    (hk : ∀ k ∈ Finset.Icc 2 Q.natDegree,
      ‖(Polynomial.hasseDeriv k Q).eval w‖ * r ^ (k - 1) ≤
        (1 / (2 * (n : ℝ) ^ 2)) * ‖Q.derivative.eval w‖)
    {ζ : ℂ} (hζ : ζ ∈ Metric.sphere w r) :
    1 ≤ ‖Q.eval ζ‖ := by
  refine norm_eval_ge_one_on_sphere_of_taylor_sum hw hr hderiv ?_ hζ
  calc ∑ k ∈ Finset.Icc 2 Q.natDegree, ‖(Polynomial.hasseDeriv k Q).eval w‖ * r ^ (k - 1)
      ≤ ∑ _k ∈ Finset.Icc 2 Q.natDegree, (1 / (2 * (n : ℝ) ^ 2)) * ‖Q.derivative.eval w‖ :=
        Finset.sum_le_sum hk
    _ = ((Finset.Icc 2 Q.natDegree).card : ℝ) *
          ((1 / (2 * (n : ℝ) ^ 2)) * ‖Q.derivative.eval w‖) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 / 2) * ‖Q.derivative.eval w‖ := by
        by_cases hcard : (Finset.Icc 2 Q.natDegree).card = 0
        · simp only [hcard, Nat.cast_zero, zero_mul]
          positivity
        · have hn_pos : 1 ≤ n := by
            have h2 : 2 ≤ Q.natDegree := by
              by_contra! hlt
              simp [Finset.Icc_eq_empty_of_lt hlt] at hcard
            omega
          have hcard_le : ((Finset.Icc 2 Q.natDegree).card : ℝ) ≤ (n : ℝ) ^ 2 := by
            have hle_nat : (Finset.Icc 2 Q.natDegree).card ≤ n * n := by
              rw [Nat.card_Icc]
              exact (show Q.natDegree + 1 - 2 ≤ n by omega).trans (Nat.le_mul_self n)
            exact_mod_cast hle_nat.trans_eq (sq n).symm
          have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
          calc ((Finset.Icc 2 Q.natDegree).card : ℝ) *
                ((1 / (2 * (n : ℝ) ^ 2)) * ‖Q.derivative.eval w‖)
              ≤ (n : ℝ) ^ 2 * ((1 / (2 * (n : ℝ) ^ 2)) * ‖Q.derivative.eval w‖) := by gcongr
            _ = (1 / 2) * ‖Q.derivative.eval w‖ := by field_simp [hn2_pos.ne']

/-- Isolated-root criterion at index `0` using the `1 / (2 * n ^ 2)` per-term Taylor bound. -/
theorem isIsolatedRootAt_zero_of_taylor_div_sq {n : ℕ} {z : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hderiv : 2 ≤ ‖(monicFromRoots n z).derivative.eval (z 0)‖ * r)
    (hk : ∀ k ∈ Finset.Icc 2 n,
      ‖(Polynomial.hasseDeriv k (monicFromRoots n z)).eval (z 0)‖ * r ^ (k - 1) ≤
        (1 / (2 * (n : ℝ) ^ 2)) * ‖(monicFromRoots n z).derivative.eval (z 0)‖)
    (hsep : ∀ j ∈ Finset.Ico 1 n, r < ‖z 0 - z j‖) :
    IsIsolatedRootAt n z 0 := by
  have hn : 1 ≤ n := by
    by_contra! h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp only [monicFromRoots_zero, Polynomial.derivative_one, Polynomial.eval_zero, norm_zero,
      zero_mul] at hderiv
    linarith
  refine isIsolatedRootAt_zero_of_sphere hr hsep fun ζ hζ ↦ ?_
  have hroot : (monicFromRoots n z).IsRoot (z 0) :=
    (isRoot_monicFromRoots_iff n z (z 0)).mpr ⟨0, Finset.mem_range.mpr hn, rfl⟩
  exact norm_eval_ge_one_on_sphere_of_taylor_div_sq hroot
    (natDegree_monicFromRoots n z).le hr hderiv (by rwa [natDegree_monicFromRoots]) hζ

private lemma sum_Icc_inv_sq_pow_le_half {d n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 2 d, ((n : ℝ) ^ 2)⁻¹ ^ (k - 1) ≤ 1 / 2 := by
  by_cases hd : d < 2
  · rw [Finset.Icc_eq_empty_of_lt hd, Finset.sum_empty]
    norm_num
  · let x : ℝ := ((n : ℝ) ^ 2)⁻¹
    have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hx_pos : 0 < x := by positivity
    have hx_le : x ≤ 1 / 4 := by
      dsimp [x]; rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith
    have hx_lt1 : x < 1 := by linarith
    have hsum_eq : ∑ k ∈ Finset.Icc 2 d, x ^ (k - 1) = ∑ j ∈ Finset.Ico 1 d, x ^ j := by
      have himg : Finset.Icc 2 d = (Finset.Ico 1 d).image (fun j ↦ j + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
        refine ⟨fun ⟨hk2, hkd⟩ ↦ ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩, ?_⟩
        rintro ⟨j, ⟨hj1, hjd⟩, rfl⟩
        exact ⟨by omega, by omega⟩
      rw [himg, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      simp
    have hsplit : ∑ j ∈ Finset.Ico 1 d, x ^ j = (∑ j ∈ Finset.range d, x ^ j) - 1 := by
      have h0 : (0 : ℕ) ∈ Finset.range d := Finset.mem_range.mpr (by omega)
      have hico : Finset.Ico 1 d = (Finset.range d).erase 0 := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_erase, Finset.mem_range]; omega
      rw [hico, Finset.sum_erase_eq_sub h0, pow_zero]
    have hgeom : ∑ j ∈ Finset.range d, x ^ j = (x ^ d - 1) / (x - 1) :=
      geom_sum_eq hx_lt1.ne d
    have h1x : 0 < 1 - x := sub_pos.mpr hx_lt1
    have hpow : 0 ≤ x ^ d := pow_nonneg hx_pos.le d
    have hbound : (x ^ d - 1) / (x - 1) - 1 ≤ x / (1 - x) := by
      have heq : (x ^ d - 1) / (x - 1) - 1 = (x - x ^ d) / (1 - x) := by
        field_simp [h1x.ne', (sub_ne_zero.mpr hx_lt1.ne)]
        ring
      rw [heq, div_le_div_iff_of_pos_right h1x]
      linarith
    have hfrac : x / (1 - x) ≤ 1 / 2 := by rw [div_le_iff₀ h1x]; linarith
    exact (hsum_eq.trans hsplit).le.trans ((hgeom ▸ hbound).trans hfrac)

/-- Specialization of the Taylor lower-bound criterion using the geometric per-term bound
`((n : ℝ) ^ 2)⁻¹ ^ (k - 1)` for `2 ≤ n` (`CircleComponents`), avoiding the false `k = 2` bound of
`main.tex` line 770. -/
theorem norm_eval_ge_one_on_sphere_of_taylor_inv_sq_pow {Q : ℂ[X]} {w : ℂ} (hw : Q.IsRoot w)
    {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) (hderiv : 2 ≤ ‖Q.derivative.eval w‖ * r)
    (hk : ∀ k ∈ Finset.Icc 2 Q.natDegree,
      ‖(Polynomial.hasseDeriv k Q).eval w‖ * r ^ (k - 1) ≤
        ((n : ℝ) ^ 2)⁻¹ ^ (k - 1) * ‖Q.derivative.eval w‖)
    {ζ : ℂ} (hζ : ζ ∈ Metric.sphere w r) :
    1 ≤ ‖Q.eval ζ‖ := by
  refine norm_eval_ge_one_on_sphere_of_taylor_sum hw hr hderiv ?_ hζ
  calc ∑ k ∈ Finset.Icc 2 Q.natDegree, ‖(Polynomial.hasseDeriv k Q).eval w‖ * r ^ (k - 1)
      ≤ ∑ k ∈ Finset.Icc 2 Q.natDegree,
          ((n : ℝ) ^ 2)⁻¹ ^ (k - 1) * ‖Q.derivative.eval w‖ := Finset.sum_le_sum hk
    _ = (∑ k ∈ Finset.Icc 2 Q.natDegree, ((n : ℝ) ^ 2)⁻¹ ^ (k - 1)) * ‖Q.derivative.eval w‖ :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (1 / 2) * ‖Q.derivative.eval w‖ :=
        mul_le_mul_of_nonneg_right (sum_Icc_inv_sq_pow_le_half hn) (norm_nonneg _)

/-- Isolated-root criterion at index `0` for `2 ≤ n` using the geometric per-term Taylor bound
`((n : ℝ) ^ 2)⁻¹ ^ (k - 1)`. -/
theorem isIsolatedRootAt_zero_of_taylor_inv_sq_pow {n : ℕ} (hn : 2 ≤ n) {z : ℕ → ℂ} {r : ℝ}
    (hr : 0 < r) (hderiv : 2 ≤ ‖(monicFromRoots n z).derivative.eval (z 0)‖ * r)
    (hk : ∀ k ∈ Finset.Icc 2 n,
      ‖(Polynomial.hasseDeriv k (monicFromRoots n z)).eval (z 0)‖ * r ^ (k - 1) ≤
        ((n : ℝ) ^ 2)⁻¹ ^ (k - 1) * ‖(monicFromRoots n z).derivative.eval (z 0)‖)
    (hsep : ∀ j ∈ Finset.Ico 1 n, r < ‖z 0 - z j‖) :
    IsIsolatedRootAt n z 0 := by
  refine isIsolatedRootAt_zero_of_sphere hr hsep fun ζ hζ ↦ ?_
  have hroot : (monicFromRoots n z).IsRoot (z 0) :=
    (isRoot_monicFromRoots_iff n z (z 0)).mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  exact norm_eval_ge_one_on_sphere_of_taylor_inv_sq_pow hroot hn hr hderiv
    (by rwa [natDegree_monicFromRoots]) hζ

/-! ### 2. Good roots and Taylor upper-bound criterion -/

/-- Good root predicate (`\eqref{Good root}`): `w` is a root of `Q`, `0 < r`, `Metric.ball w r`
lies inside `Q.lemniscate 1`, no other root of `Q` lies in `Metric.ball w (3 * r)`, and
`Q.derivative` has a unique root in `Metric.ball w r`. -/
def IsGoodRootAt (Q : ℂ[X]) (w : ℂ) (r : ℝ) : Prop :=
  Q.IsRoot w ∧ 0 < r ∧ Metric.ball w r ⊆ Q.lemniscate 1 ∧
    (∀ α, Q.IsRoot α → α ∈ Metric.ball w (3 * r) → α = w) ∧
    ∃! ξ ∈ Metric.ball w r, Q.derivative.IsRoot ξ

/-- Definitional unfolding of `IsGoodRootAt`. -/
theorem isGoodRootAt_def (Q : ℂ[X]) (w : ℂ) (r : ℝ) :
    IsGoodRootAt Q w r ↔
      Q.IsRoot w ∧ 0 < r ∧ Metric.ball w r ⊆ Q.lemniscate 1 ∧
        (∀ α, Q.IsRoot α → α ∈ Metric.ball w (3 * r) → α = w) ∧
        ∃! ξ ∈ Metric.ball w r, Q.derivative.IsRoot ξ :=
  Iff.rfl

/-- Taylor upper-bound criterion (`\eqref{suff cond for ball outside the lemniscate}`): if `w` is
a root of `Q`, `0 < r`, `0 < ‖Q'.eval w‖`, and the normalized Taylor upper bound on `ball w r` is
strictly less than `1`, then `Metric.ball w r ⊆ Q.lemniscate 1`. -/
theorem ball_subset_lemniscate_one_of_taylor_lt_one {Q : ℂ[X]} {w : ℂ} (hw : Q.IsRoot w)
    {r : ℝ} (hr : 0 < r) (hderiv_pos : 0 < ‖Q.derivative.eval w‖)
    (htaylor : ‖Q.derivative.eval w‖ * r *
      (1 + ∑ k ∈ Finset.Icc 2 Q.natDegree,
        ‖(Polynomial.hasseDeriv k Q).eval w‖ * r ^ (k - 1) / ‖Q.derivative.eval w‖) < 1) :
    Metric.ball w r ⊆ Q.lemniscate 1 := by
  have hQ : 1 ≤ Q.natDegree := by
    by_contra! h0
    have hdeg0 : Q.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C,
      Polynomial.eval_zero, norm_zero] at hderiv_pos
    exact lt_irrefl 0 hderiv_pos
  intro ζ hζ
  rw [Polynomial.mem_lemniscate, eval_sub_root_eq_deriv_add_sum_Icc hw hQ ζ]
  have hζw : ‖ζ - w‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
  have h1 : ‖Q.derivative.eval w * (ζ - w)‖ < ‖Q.derivative.eval w‖ * r := by
    rw [norm_mul]
    exact mul_lt_mul_of_pos_left hζw hderiv_pos
  have h2 : ‖∑ k ∈ Finset.Icc 2 Q.natDegree, (Polynomial.hasseDeriv k Q).eval w * (ζ - w) ^ k‖ ≤
      ∑ k ∈ Finset.Icc 2 Q.natDegree, ‖(Polynomial.hasseDeriv k Q).eval w‖ * r ^ k :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hζw.le k) (norm_nonneg _))
  have hsum_eq :
      ‖Q.derivative.eval w‖ * r +
        ∑ k ∈ Finset.Icc 2 Q.natDegree, ‖(Polynomial.hasseDeriv k Q).eval w‖ * r ^ k =
        ‖Q.derivative.eval w‖ * r *
          (1 + ∑ k ∈ Finset.Icc 2 Q.natDegree,
            ‖(Polynomial.hasseDeriv k Q).eval w‖ * r ^ (k - 1) / ‖Q.derivative.eval w‖) := by
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    conv_lhs => rhs; rw [show k = (k - 1) + 1 by omega, pow_succ]
    field_simp [hderiv_pos.ne']
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Good-root upper bound on distinct good roots `T : Finset ℂ`: every good root pairs injectively
with a critical point inside `Q.lemniscate 1`, reducing the component count to at most
`Q.natDegree - T.card`. -/
theorem natCard_lemniscate_one_le_natDegree_sub_card_of_isGoodRootAt {Q : ℂ[X]}
    (hQ : 1 ≤ Q.natDegree) {T : Finset ℂ} {r : ℝ} (hT : ∀ w ∈ T, IsGoodRootAt Q w r) :
    Nat.card (ConnectedComponents ↥(Q.lemniscate 1)) ≤ Q.natDegree - T.card := by
  classical
  have hQ'0 : Q.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have hchoose : ∀ w ∈ T, ∃ ξ ∈ Q.criticalPointsFinset.filter (fun β ↦ ‖Q.eval β‖ < 1),
      ξ ∈ Metric.ball w r := fun w hw ↦ by
    obtain ⟨_, _, hball_lem, _, ξ, ⟨hξ_ball, hξ_crit⟩, _⟩ := hT w hw
    exact ⟨ξ, Finset.mem_filter.mpr ⟨(Polynomial.mem_criticalPointsFinset hQ'0).mpr hξ_crit,
      Polynomial.mem_lemniscate.mp (hball_lem hξ_ball)⟩, hξ_ball⟩
  choose! crit hcrit_mem hcrit_ball using hchoose
  have hinj : Set.InjOn crit T := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    obtain ⟨_, hr, _, huniq, _⟩ := hT w₁ hw₁
    obtain ⟨hw₂_root, _, _, _, _⟩ := hT w₂ hw₂
    have h1 : crit w₁ ∈ Metric.ball w₁ r := hcrit_ball w₁ hw₁
    have h2 : crit w₁ ∈ Metric.ball w₂ r := heq ▸ hcrit_ball w₂ hw₂
    have hdist : dist w₂ w₁ < 3 * r := by
      rw [Metric.mem_ball] at h1 h2
      have htri : dist w₂ w₁ ≤ dist w₂ (crit w₁) + dist (crit w₁) w₁ :=
        dist_triangle w₂ (crit w₁) w₁
      rw [dist_comm w₂ (crit w₁)] at htri
      linarith
    exact (huniq w₂ hw₂_root hdist).symm
  have hcard : T.card ≤ (Q.criticalPointsFinset.filter (fun β ↦ ‖Q.eval β‖ < 1)).card := by
    simpa [Finset.card_image_of_injOn hinj] using
      Finset.card_le_card (Finset.image_subset_iff.mpr hcrit_mem)
  exact (lemniscate_one_natCard_le_natDegree_sub_card_filter hQ).trans (Nat.sub_le_sub_left hcard _)

/-- Unconditional good-root upper bound for `monicFromRoots n z`: on any index subset `S`,
the component count is at most `n - (S.image z).card`. -/
theorem natCard_lemniscate_one_monicFromRoots_le_sub_card_image {n : ℕ} (hn : 1 ≤ n)
    {z : ℕ → ℂ} {S : Finset ℕ} {r : ℝ}
    (hgood : ∀ i ∈ S, IsGoodRootAt (monicFromRoots n z) (z i) r) :
    Nat.card (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) ≤ n - (S.image z).card := by
  classical
  have hdeg : 1 ≤ (monicFromRoots n z).natDegree := by rw [natDegree_monicFromRoots]; exact hn
  have hT : ∀ w ∈ S.image z, IsGoodRootAt (monicFromRoots n z) w r := fun w hw ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    exact hgood i hi
  simpa [natDegree_monicFromRoots] using
    natCard_lemniscate_one_le_natDegree_sub_card_of_isGoodRootAt hdeg hT

/-- Good-root upper bound for `monicFromRoots n z` when `z` is injective on `S`. -/
theorem natCard_lemniscate_one_monicFromRoots_le_sub_card {n : ℕ} (hn : 1 ≤ n)
    {z : ℕ → ℂ} {S : Finset ℕ} (hinj : Set.InjOn z S) {r : ℝ}
    (hgood : ∀ i ∈ S, IsGoodRootAt (monicFromRoots n z) (z i) r) :
    Nat.card (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) ≤ n - S.card := by
  have hle := natCard_lemniscate_one_monicFromRoots_le_sub_card_image hn hgood
  rwa [Finset.card_image_of_injOn hinj] at hle

/-- Good-root upper bound for `monicFromRoots n z` under the index-separation condition of
`\eqref{Good root}` (`3 * r < ‖z i - z j‖` for `j ≠ i`). -/
theorem natCard_lemniscate_one_monicFromRoots_le_sub_card_of_sep {n : ℕ} (hn : 1 ≤ n)
    {z : ℕ → ℂ} {S : Finset ℕ} (hS : S ⊆ Finset.range n) {r : ℝ}
    (hgood : ∀ i ∈ S, IsGoodRootAt (monicFromRoots n z) (z i) r)
    (hsep : ∀ i ∈ S, ∀ j ∈ Finset.range n, j ≠ i → 3 * r < ‖z i - z j‖) :
    Nat.card (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) ≤ n - S.card := by
  refine natCard_lemniscate_one_monicFromRoots_le_sub_card hn ?_ hgood
  intro i hi j hj heq
  by_contra hne
  have hlt := hsep i hi j (hS hj) (Ne.symm hne)
  have hpos : 0 < r := (hgood i hi).2.1
  rw [heq, sub_self, norm_zero] at hlt
  linarith

/-! ### 3. Deterministic root-partition identities (\eqref{e1}–\eqref{e8}) -/

private lemma mem_lemniscate_one_monicFromRoots {n : ℕ} (z : ℕ → ℂ) {i : ℕ}
    (hi : i ∈ Finset.range n) : z i ∈ (monicFromRoots n z).lemniscate 1 := by
  rw [Polynomial.mem_lemniscate,
    ((isRoot_monicFromRoots_iff n z (z i)).mpr ⟨i, hi, rfl⟩).eq_zero, norm_zero]
  exact one_pos

private noncomputable def rootCountInComp (n : ℕ) (z : ℕ → ℂ)
    (c : ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) : ℕ :=
  (@Finset.filter _ (fun i ↦ ∃ hi : z i ∈ (monicFromRoots n z).lemniscate 1,
    ConnectedComponents.mk (⟨z i, hi⟩ : ↥((monicFromRoots n z).lemniscate 1)) = c)
    (Classical.decPred _) (Finset.range n)).card

/-- Number of connected components of `(monicFromRoots n z).lemniscate 1` containing exactly `k`
root indices from `Finset.range n` (`C_k(\Lambda_n)`). -/
def compCountWithRoots (n : ℕ) (z : ℕ → ℂ) (k : ℕ) : ℕ :=
  Nat.card {c : ConnectedComponents ↥((monicFromRoots n z).lemniscate 1) //
    (@Finset.filter _ (fun i ↦ ∃ hi : z i ∈ (monicFromRoots n z).lemniscate 1,
      ConnectedComponents.mk (⟨z i, hi⟩ : ↥((monicFromRoots n z).lemniscate 1)) = c)
      (Classical.decPred _) (Finset.range n)).card = k}

/-- Definitional unfolding of `compCountWithRoots`. -/
theorem compCountWithRoots_def (n : ℕ) (z : ℕ → ℂ) (k : ℕ) :
    compCountWithRoots n z k =
      Nat.card {c : ConnectedComponents ↥((monicFromRoots n z).lemniscate 1) //
        (@Finset.filter _ (fun i ↦ ∃ hi : z i ∈ (monicFromRoots n z).lemniscate 1,
          ConnectedComponents.mk (⟨z i, hi⟩ : ↥((monicFromRoots n z).lemniscate 1)) = c)
          (Classical.decPred _) (Finset.range n)).card = k} :=
  rfl

private noncomputable def compOfIndex {n : ℕ} (hn : 1 ≤ n) (z : ℕ → ℂ) (i : ℕ) :
    ConnectedComponents ↥((monicFromRoots n z).lemniscate 1) :=
  if hi : i ∈ Finset.range n then
    ConnectedComponents.mk ⟨z i, mem_lemniscate_one_monicFromRoots z hi⟩
  else ConnectedComponents.mk
    ⟨z 0, mem_lemniscate_one_monicFromRoots z (Finset.mem_range.mpr hn)⟩

private lemma filter_compOfIndex_eq {n : ℕ} (hn : 1 ≤ n) (z : ℕ → ℂ)
    (c : ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) :
    (@Finset.filter _ (fun i ↦ compOfIndex hn z i = c)
        (Classical.decPred _) (Finset.range n)).card =
      rootCountInComp n z c := by
  classical
  rw [rootCountInComp]
  congr 1
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi, hci⟩
    simp only [compOfIndex, hi, ↓reduceDIte] at hci
    exact ⟨hi, mem_lemniscate_one_monicFromRoots z hi, hci⟩
  · rintro ⟨hi, _, hci⟩
    refine ⟨hi, ?_⟩
    simp only [compOfIndex, hi, ↓reduceDIte]
    exact hci

private lemma rootCountInComp_mem_Icc {n : ℕ} (hn : 1 ≤ n) (z : ℕ → ℂ)
    (c : ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) :
    rootCountInComp n z c ∈ Finset.Icc 1 n := by
  classical
  have hdeg : 1 ≤ (monicFromRoots n z).natDegree := by rw [natDegree_monicFromRoots]; exact hn
  obtain ⟨α, hαU, hαr⟩ := Polynomial.exists_root_mem_connectedComponentIn_lemniscate hdeg one_pos
    (Quotient.out c).2
  obtain ⟨i, hi, rfl⟩ := (isRoot_monicFromRoots_iff n z α).mp hαr
  have hcomp : connectedComponentIn ((monicFromRoots n z).lemniscate 1) (z i) =
      connectedComponentIn ((monicFromRoots n z).lemniscate 1) (Quotient.out c).1 :=
    (connectedComponentIn_eq hαU).symm
  have hci : compOfIndex hn z i = c := by
    simp only [compOfIndex, hi, ↓reduceDIte]
    exact ((ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
      (mem_lemniscate_one_monicFromRoots z hi) (Quotient.out c).2).mpr hcomp).trans
      (Quotient.out_eq' c)
  rw [← filter_compOfIndex_eq hn z c]
  exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩,
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)⟩

private lemma compCountWithRoots_eq_card_filter (n : ℕ) (z : ℕ → ℂ) (k : ℕ) :
    let _ : Finite (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) :=
      (monicFromRoots n z).finite_connectedComponents_lemniscate 1
    let _ : Fintype (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) :=
      Fintype.ofFinite _
    compCountWithRoots n z k =
      ((Finset.univ : Finset (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1))).filter
        (fun c ↦ rootCountInComp n z c = k)).card := by
  classical
  have : Finite (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) :=
    (monicFromRoots n z).finite_connectedComponents_lemniscate 1
  let _ : Fintype (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) := Fintype.ofFinite _
  rw [compCountWithRoots_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

private lemma sum_k_mul_compCountWithRoots_filter (n : ℕ) (z : ℕ → ℂ) (P : ℕ → Prop)
    [DecidablePred P] (hn1 : 1 ≤ n) :
    let _ : Finite (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) :=
      (monicFromRoots n z).finite_connectedComponents_lemniscate 1
    let _ : Fintype (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) :=
      Fintype.ofFinite _
    ∑ k ∈ (Finset.Icc 1 n).filter P, k * compCountWithRoots n z k =
      ∑ c ∈ (Finset.univ :
        Finset (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1))).filter
          (fun c ↦ P (rootCountInComp n z c)), rootCountInComp n z c := by
  classical
  have : Finite (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) :=
    (monicFromRoots n z).finite_connectedComponents_lemniscate 1
  let _ : Fintype (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) := Fintype.ofFinite _
  let U := (Finset.univ : Finset (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1))).filter
    (fun c ↦ P (rootCountInComp n z c))
  have hfib :
      ∑ c ∈ U, rootCountInComp n z c =
        ∑ k ∈ (Finset.Icc 1 n).filter P,
          ∑ c ∈ U.filter (fun c ↦ rootCountInComp n z c = k), rootCountInComp n z c := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun c hc ↦
      Finset.mem_filter.mpr ⟨rootCountInComp_mem_Icc hn1 z c, (Finset.mem_filter.mp hc).2⟩) _
  change ∑ k ∈ (Finset.Icc 1 n).filter P, k * compCountWithRoots n z k =
    ∑ c ∈ U, rootCountInComp n z c
  rw [hfib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkP : P k := (Finset.mem_filter.mp hk).2
  have hfeq : U.filter (fun c ↦ rootCountInComp n z c = k) =
      (Finset.univ : Finset (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1))).filter
        (fun c ↦ rootCountInComp n z c = k) := by
    ext c; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hkP, h⟩⟩
  rw [hfeq]
  have hcongr : ∑ c ∈ (Finset.univ :
        Finset (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1))).filter
          (fun c ↦ rootCountInComp n z c = k), rootCountInComp n z c =
      ∑ _c ∈ (Finset.univ :
        Finset (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1))).filter
          (fun c ↦ rootCountInComp n z c = k), k :=
    Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2
  rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm, compCountWithRoots_eq_card_filter]

/-- Identity `\eqref{e1}`: summing `compCountWithRoots n z k` over `k ∈ Finset.Icc 1 n` equals the
total number of connected components of `(monicFromRoots n z).lemniscate 1`. -/
theorem sum_compCountWithRoots (n : ℕ) (z : ℕ → ℂ) :
    ∑ k ∈ Finset.Icc 1 n, compCountWithRoots n z k =
      Nat.card (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) := by
  classical
  have : Finite (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) :=
    (monicFromRoots n z).finite_connectedComponents_lemniscate 1
  let _ : Fintype (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) := Fintype.ofFinite _
  by_cases hn : n = 0
  · subst hn
    have hle := natCard_connectedComponents_lemniscate_one_monicFromRoots_le 0 z
    rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]
    omega
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    simp_rw [compCountWithRoots_eq_card_filter n z]
    rw [← Finset.card_eq_sum_card_fiberwise (f := rootCountInComp n z) (t := Finset.Icc 1 n)
      (fun c _ ↦ rootCountInComp_mem_Icc hn1 z c), Finset.card_univ, Nat.card_eq_fintype_card]

/-- Identity `\eqref{e2}`: summing `k * compCountWithRoots n z k` over `k ∈ Finset.Icc 1 n`
equals `n`. -/
theorem sum_mul_compCountWithRoots (n : ℕ) (z : ℕ → ℂ) :
    ∑ k ∈ Finset.Icc 1 n, k * compCountWithRoots n z k = n := by
  classical
  have : Finite (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) :=
    (monicFromRoots n z).finite_connectedComponents_lemniscate 1
  let _ : Fintype (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) := Fintype.ofFinite _
  by_cases hn : n = 0
  · subst hn
    rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have h := sum_k_mul_compCountWithRoots_filter n z (fun _ ↦ True) hn1
    simp only [Finset.filter_true] at h
    rw [h]
    simp_rw [← filter_compOfIndex_eq hn1 z]
    rw [← Finset.card_eq_sum_card_fiberwise (f := compOfIndex hn1 z) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Finset.card_range]

/-- Root-partition inequality `\eqref{e3}`–`\eqref{e7}`: for any threshold `M : ℕ`, letting `D` be
the indices `i ∈ Finset.range n` whose component contains at least `M` root indices, we have
`C(\Lambda_n) ≤ (n - D.card) + ∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·), compCountWithRoots n z k`. -/
theorem natCard_lemniscate_le_sub_largeRootCount_add_sum_ge (n : ℕ) (z : ℕ → ℂ) (M : ℕ) :
    Nat.card (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) ≤
      n - (@Finset.filter _ (fun i ↦
        M ≤ (@Finset.filter _ (fun j ↦
          z j ∈ connectedComponentIn ((monicFromRoots n z).lemniscate 1) (z i))
          (Classical.decPred _) (Finset.range n)).card) (Classical.decPred _)
        (Finset.range n)).card +
      ∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·), compCountWithRoots n z k := by
  classical
  have : Finite (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) :=
    (monicFromRoots n z).finite_connectedComponents_lemniscate 1
  let _ : Fintype (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) := Fintype.ofFinite _
  by_cases hn : n = 0
  · subst hn
    have hle := natCard_connectedComponents_lemniscate_one_monicFromRoots_le 0 z
    omega
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hsame : ∀ i ∈ Finset.range n,
        ((Finset.range n).filter (fun j ↦
          z j ∈ connectedComponentIn ((monicFromRoots n z).lemniscate 1) (z i))).card =
          rootCountInComp n z (compOfIndex hn1 z i) := fun i hi ↦ by
      rw [← filter_compOfIndex_eq hn1 z (compOfIndex hn1 z i)]
      congr 1
      ext j
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hj, hj_comp⟩
        refine ⟨hj, ?_⟩
        simp only [compOfIndex, hj, hi, ↓reduceDIte]
        exact (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
          (mem_lemniscate_one_monicFromRoots z hj) (mem_lemniscate_one_monicFromRoots z hi)).mpr
          (connectedComponentIn_eq hj_comp).symm
      · rintro ⟨hj, hceq⟩
        simp only [compOfIndex, hj, hi, ↓reduceDIte] at hceq
        have hcomp : connectedComponentIn ((monicFromRoots n z).lemniscate 1) (z j) =
            connectedComponentIn ((monicFromRoots n z).lemniscate 1) (z i) :=
          (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
            (mem_lemniscate_one_monicFromRoots z hj) (mem_lemniscate_one_monicFromRoots z hi)).mp
            hceq
        exact ⟨hj, hcomp ▸ mem_connectedComponentIn (mem_lemniscate_one_monicFromRoots z hj)⟩
    have hD_eq :
        ((Finset.range n).filter (fun i ↦ M ≤ ((Finset.range n).filter (fun j ↦
          z j ∈ connectedComponentIn ((monicFromRoots n z).lemniscate 1) (z i))).card)).card =
          ∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·), k * compCountWithRoots n z k := by
      have hset : (Finset.range n).filter (fun i ↦ M ≤ ((Finset.range n).filter (fun j ↦
            z j ∈ connectedComponentIn ((monicFromRoots n z).lemniscate 1) (z i))).card) =
          (Finset.range n).filter (fun i ↦ M ≤ rootCountInComp n z (compOfIndex hn1 z i)) := by
        ext i; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hi, hM⟩ ↦ ⟨hi, hsame i hi ▸ hM⟩, fun ⟨hi, hM⟩ ↦ ⟨hi, hsame i hi ▸ hM⟩⟩
      rw [hset, Finset.card_eq_sum_card_fiberwise (f := compOfIndex hn1 z)
        (t := Finset.univ.filter (fun c ↦ M ≤ rootCountInComp n z c))
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)]
      rw [sum_k_mul_compCountWithRoots_filter n z (M ≤ ·) hn1]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hcM : M ≤ rootCountInComp n z c := (Finset.mem_filter.mp hc).2
      rw [← filter_compOfIndex_eq hn1 z c]
      congr 1
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hi, _⟩, hci⟩ ↦ ⟨hi, hci⟩, fun ⟨hi, hci⟩ ↦ ⟨⟨hi, hci ▸ hcM⟩, hci⟩⟩
    have hsplit1 :
        (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ ¬ M ≤ k), compCountWithRoots n z k) +
          (∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·), compCountWithRoots n z k) =
          Nat.card (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) := by
      rw [add_comm, Finset.sum_filter_add_sum_filter_not, sum_compCountWithRoots]
    have hsplit2 :
        (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ ¬ M ≤ k), k * compCountWithRoots n z k) +
          (∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·), k * compCountWithRoots n z k) = n := by
      rw [add_comm, Finset.sum_filter_add_sum_filter_not, sum_mul_compCountWithRoots]
    have hlt_le :
        ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ ¬ M ≤ k), compCountWithRoots n z k ≤
          ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ ¬ M ≤ k), k * compCountWithRoots n z k :=
      Finset.sum_le_sum fun k hk ↦ Nat.le_mul_of_pos_left _
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hD_eq' : (@Finset.filter _ (fun i ↦ M ≤ (@Finset.filter _ (fun j ↦
          z j ∈ connectedComponentIn ((monicFromRoots n z).lemniscate 1) (z i))
          (Classical.decPred _) (Finset.range n)).card) (Classical.decPred _)
        (Finset.range n)).card =
        ∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·), k * compCountWithRoots n z k := by
      convert hD_eq
    rw [hD_eq']
    omega

/-- Division-free bound for `\eqref{e8}`: `M * ∑_{k ≥ M} compCountWithRoots n z k ≤ n`. -/
theorem mul_sum_compCountWithRoots_filter_ge_le (n : ℕ) (z : ℕ → ℂ) (M : ℕ) :
    M * ∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·), compCountWithRoots n z k ≤ n := by
  calc M * ∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·), compCountWithRoots n z k
      = ∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·), M * compCountWithRoots n z k := Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·), k * compCountWithRoots n z k :=
        Finset.sum_le_sum fun k hk ↦ Nat.mul_le_mul_right _ (Finset.mem_filter.mp hk).2
    _ ≤ ∑ k ∈ Finset.Icc 1 n, k * compCountWithRoots n z k :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = n := sum_mul_compCountWithRoots n z

/-- Guarded natural-number division bound `\eqref{e8}`: for `0 < M`, the number of components
containing at least `M` roots is at most `n / M`. -/
theorem sum_compCountWithRoots_filter_ge_le_div (n : ℕ) (z : ℕ → ℂ) {M : ℕ} (hM : 0 < M) :
    ∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·), compCountWithRoots n z k ≤ n / M :=
  (Nat.le_div_iff_mul_le hM).mpr
    (by rw [mul_comm]; exact mul_sum_compCountWithRoots_filter_ge_le n z M)

/-- Real-valued guarded division bound `\eqref{e8}` for any positive threshold `t : ℝ`. -/
theorem sum_compCountWithRoots_filter_ge_cast_le_div (n : ℕ) (z : ℕ → ℂ) {M : ℕ} {t : ℝ}
    (ht : 0 < t) (hMt : t ≤ M) :
    (∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·), compCountWithRoots n z k : ℝ) ≤ (n : ℝ) / t := by
  have hmul : t * (∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·),
      (compCountWithRoots n z k : ℝ)) ≤ n := by
    calc t * (∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·), (compCountWithRoots n z k : ℝ))
        ≤ (M : ℝ) * (∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·),
            (compCountWithRoots n z k : ℝ)) :=
          mul_le_mul_of_nonneg_right hMt (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      _ ≤ (n : ℝ) := by exact_mod_cast mul_sum_compCountWithRoots_filter_ge_le n z M
  simpa only [Nat.cast_sum] using (le_div_iff₀ ht).mpr (by linarith)

private lemma compCountWithRoots_eq_of_lt {n k : ℕ} {z₁ z₂ : ℕ → ℂ} (h : ∀ i < n, z₁ i = z₂ i) :
    compCountWithRoots n z₁ k = compCountWithRoots n z₂ k := by
  let F : Set ℂ → (ℕ → ℂ) → ℕ := fun S f ↦
    Nat.card {c : ConnectedComponents ↥S //
      (@Finset.filter _ (fun i ↦ ∃ hi : f i ∈ S,
        ConnectedComponents.mk (⟨f i, hi⟩ : ↥S) = c)
        (Classical.decPred _) (Finset.range n)).card = k}
  have hfilter : ∀ (S : Set ℂ) (c : ConnectedComponents ↥S),
      @Finset.filter _ (fun i ↦ ∃ hi : z₁ i ∈ S,
          ConnectedComponents.mk (⟨z₁ i, hi⟩ : ↥S) = c)
          (Classical.decPred _) (Finset.range n) =
        @Finset.filter _ (fun i ↦ ∃ hi : z₂ i ∈ S,
          ConnectedComponents.mk (⟨z₂ i, hi⟩ : ↥S) = c)
          (Classical.decPred _) (Finset.range n) := fun S c ↦ by
    ext i; simp only [Finset.mem_filter]
    exact and_congr_right fun hi ↦ by rw [h i (Finset.mem_range.mp hi)]
  have hpoly : (monicFromRoots n z₁).lemniscate 1 = (monicFromRoots n z₂).lemniscate 1 := by
    rw [monicFromRoots_eq_monicFromRoots_of_lt h]
  change F ((monicFromRoots n z₁).lemniscate 1) z₁ = F ((monicFromRoots n z₂).lemniscate 1) z₂
  rw [hpoly]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun c ↦ by rw [hfilter _ c])

/-- `compCountWithRoots n · k` is Borel measurable on `Fin n → ℂ`. -/
theorem measurable_compCountWithRoots (n k : ℕ) :
    Measurable fun z : Fin n → ℂ ↦
      compCountWithRoots n (fun i ↦ if h : i < n then z ⟨i, h⟩ else 0) k := by
  classical
  by_cases hn : n = 0
  · subst hn
    have heq : (fun z : Fin 0 → ℂ ↦
        compCountWithRoots 0 (fun i ↦ if h : i < 0 then z ⟨i, h⟩ else 0) k) =
        fun _ ↦ compCountWithRoots 0 (fun _ ↦ 0) k := by
      ext z
      exact compCountWithRoots_eq_of_lt fun i hi ↦ absurd hi (Nat.not_lt_zero i)
    rw [heq]
    exact measurable_const
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    by_cases hk : k = 0
    · subst hk
      have hzero : ∀ z : Fin n → ℂ,
          compCountWithRoots n (fun i ↦ if h : i < n then z ⟨i, h⟩ else 0) 0 = 0 := fun z ↦ by
        let _ : IsEmpty {c : ConnectedComponents ↥((monicFromRoots n
            (fun i ↦ if h : i < n then z ⟨i, h⟩ else 0)).lemniscate 1) //
            (@Finset.filter _ (fun i ↦ ∃ hi : (if h : i < n then z ⟨i, h⟩ else 0) ∈
                (monicFromRoots n (fun i ↦ if h : i < n then z ⟨i, h⟩ else 0)).lemniscate 1,
              ConnectedComponents.mk ⟨if h : i < n then z ⟨i, h⟩ else 0, hi⟩ = c)
              (Classical.decPred _) (Finset.range n)).card = 0} := ⟨fun ⟨c, hc⟩ ↦ by
          have hmem := rootCountInComp_mem_Icc hn1
            (fun i ↦ if h : i < n then z ⟨i, h⟩ else 0) c
          rw [Finset.mem_Icc] at hmem
          change rootCountInComp n (fun i ↦ if h : i < n then z ⟨i, h⟩ else 0) c = 0 at hc
          omega⟩
        rw [compCountWithRoots_def, Nat.card_of_isEmpty]
      simp_rw [hzero]
      exact measurable_const
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      let poly : (Fin n → ℂ) → ℂ[X] :=
        fun z ↦ monicFromRoots n (fun i ↦ if h : i < n then z ⟨i, h⟩ else 0)
      let fiber : (Fin n → ℂ) → Fin n → Finset (Fin n) := fun z i ↦
        Finset.univ.filter (fun j ↦
          connectedComponentIn ((poly z).lemniscate 1) (z j) =
            connectedComponentIn ((poly z).lemniscate 1) (z i))
      have hcard_eq : ∀ z : Fin n → ℂ,
          compCountWithRoots n (fun i ↦ if h : i < n then z ⟨i, h⟩ else 0) k =
            ((Finset.univ.image (fiber z)).filter (fun s ↦ s.card = k)).card := by
        intro z
        let z' : ℕ → ℂ := fun i ↦ if h : i < n then z ⟨i, h⟩ else 0
        have : Finite (ConnectedComponents ↥((poly z).lemniscate 1)) :=
          (poly z).finite_connectedComponents_lemniscate 1
        let _ : Fintype (ConnectedComponents ↥((poly z).lemniscate 1)) := Fintype.ofFinite _
        have hfib_eq : ∀ i j : Fin n,
            compOfIndex hn1 z' j.1 = compOfIndex hn1 z' i.1 ↔ j ∈ fiber z i := by
          intro i j
          simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, compOfIndex,
            Finset.mem_range.mpr j.2, Finset.mem_range.mpr i.2, ↓reduceDIte]
          have hzj : z' j.1 = z j := by simp [z', j.2]
          have hzi : z' i.1 = z i := by simp [z', i.2]
          have hmemj : z' j.1 ∈ (poly z).lemniscate 1 :=
            mem_lemniscate_one_monicFromRoots z' (Finset.mem_range.mpr j.2)
          have hmemi : z' i.1 ∈ (poly z).lemniscate 1 :=
            mem_lemniscate_one_monicFromRoots z' (Finset.mem_range.mpr i.2)
          rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hmemj hmemi]
          simp only [poly, hzj, hzi]
        have hcomp_card : ∀ i : Fin n,
            rootCountInComp n z' (compOfIndex hn1 z' i.1) = (fiber z i).card := by
          intro i
          rw [← filter_compOfIndex_eq hn1 z' (compOfIndex hn1 z' i.1)]
          refine Finset.card_bij (fun m hm ↦ ⟨m, Finset.mem_range.mp (Finset.mem_filter.mp hm).1⟩)
            (fun m hm ↦ (hfib_eq i _).mp (Finset.mem_filter.mp hm).2)
            (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun j hj ↦ ?_)
          exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, (hfib_eq i j).mpr hj⟩, rfl⟩
        rw [compCountWithRoots_def, Nat.card_eq_fintype_card, ← Fintype.card_coe]
        refine Fintype.card_of_bijective (f := fun c ↦
            (⟨Finset.univ.filter (fun j : Fin n ↦ compOfIndex hn1 z' j.1 = c.1), ?_⟩ :
              ↥((Finset.univ.image (fiber z)).filter (fun s ↦ s.card = k)))) ⟨?_, ?_⟩
        · have hc_k : rootCountInComp n z' c.1 = k := c.2
          have hnon : 0 < rootCountInComp n z' c.1 := by rw [hc_k]; exact hk1
          rw [← filter_compOfIndex_eq hn1 z' c.1, Finset.card_pos] at hnon
          obtain ⟨i₀, hi₀⟩ := hnon
          obtain ⟨hi₀_r, hi₀_c⟩ := Finset.mem_filter.mp hi₀
          let i : Fin n := ⟨i₀, Finset.mem_range.mp hi₀_r⟩
          have hset : Finset.univ.filter (fun j : Fin n ↦ compOfIndex hn1 z' j.1 = c.1) =
              fiber z i := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← hi₀_c, hfib_eq i j]
          rw [hset, Finset.mem_filter, Finset.mem_image]
          exact ⟨⟨i, Finset.mem_univ _, rfl⟩, by rw [← hcomp_card i, hi₀_c]; exact hc_k⟩
        · intro c₁ c₂ heq
          have h1 :
              (Finset.univ.filter (fun j : Fin n ↦ compOfIndex hn1 z' j.1 = c₁.1)).Nonempty := by
            have hc₁_k : rootCountInComp n z' c₁.1 = k := c₁.2
            have hnon : 0 < rootCountInComp n z' c₁.1 := by rw [hc₁_k]; exact hk1
            rw [← filter_compOfIndex_eq hn1 z' c₁.1, Finset.card_pos] at hnon
            obtain ⟨i₀, hi₀⟩ := hnon
            obtain ⟨hi₀_r, hi₀_c⟩ := Finset.mem_filter.mp hi₀
            exact ⟨⟨i₀, Finset.mem_range.mp hi₀_r⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_c⟩⟩
          obtain ⟨j, hj₁⟩ := h1
          have hj₂ : j ∈ Finset.univ.filter (fun j : Fin n ↦ compOfIndex hn1 z' j.1 = c₂.1) := by
            have hset_eq : Finset.univ.filter (fun j : Fin n ↦ compOfIndex hn1 z' j.1 = c₁.1) =
                Finset.univ.filter (fun j : Fin n ↦ compOfIndex hn1 z' j.1 = c₂.1) :=
              congrArg Subtype.val heq
            rwa [hset_eq] at hj₁
          exact Subtype.ext
            ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
        · rintro ⟨s, hs⟩
          obtain ⟨hs_img, hs_card⟩ := Finset.mem_filter.mp hs
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs_img
          refine ⟨⟨compOfIndex hn1 z' i.1, ?_⟩, ?_⟩
          · change rootCountInComp n z' (compOfIndex hn1 z' i.1) = k
            rw [hcomp_card i]; exact hs_card
          · ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hfib_eq i j
      have hset_meas : ∀ s : Finset (Fin n),
          MeasurableSet {z : Fin n → ℂ | s ∈ Finset.univ.image (fiber z)} := fun s ↦ by
        have heq : {z : Fin n → ℂ | s ∈ Finset.univ.image (fiber z)} =
            ⋃ i : Fin n, ⋂ j : Fin n,
              if j ∈ s then
                {z : Fin n → ℂ |
                  connectedComponentIn ((poly z).lemniscate 1) (z j) =
                    connectedComponentIn ((poly z).lemniscate 1) (z i)}
              else
                {z : Fin n → ℂ |
                  connectedComponentIn ((poly z).lemniscate 1) (z j) =
                    connectedComponentIn ((poly z).lemniscate 1) (z i)}ᶜ := by
          ext z
          simp only [Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and,
            Set.mem_iUnion, Set.mem_iInter]
          refine exists_congr fun i ↦ ?_
          rw [Finset.ext_iff]
          refine forall_congr' fun j ↦ ?_
          by_cases hj : j ∈ s
          · simp [fiber, hj, eq_comm]
          · simp [fiber, hj, eq_comm]
        rw [heq]
        exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iInter fun j ↦ by
          by_cases hj : j ∈ s
          · simp only [hj, ↓reduceIte]
            exact measurableSet_connectedComponentIn_eq_monicFromRoots n j i
          · simp only [hj, ↓reduceIte]
            exact (measurableSet_connectedComponentIn_eq_monicFromRoots n j i).compl
      have hsum_eq : (fun z : Fin n → ℂ ↦
          compCountWithRoots n (fun i ↦ if h : i < n then z ⟨i, h⟩ else 0) k) =
          fun z : Fin n → ℂ ↦
            ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s ↦ s.card = k),
              if s ∈ Finset.univ.image (fiber z) then 1 else 0 := by
        ext z
        have hfeq : (Finset.univ.image (fiber z)).filter (fun s ↦ s.card = k) =
            ((Finset.univ : Finset (Finset (Fin n))).filter (fun s ↦ s.card = k)).filter
              (fun s ↦ s ∈ Finset.univ.image (fiber z)) := by
          ext s; simp [and_comm]
        rw [hcard_eq z, hfeq, Finset.card_filter]
      rw [hsum_eq]
      refine Finset.measurable_sum _ fun s _ ↦ ?_
      exact measurable_const.ite (hset_meas s) measurable_const

/-- On a probability space, the real-valued count of components of `randomRootPoly X n` with at
least `M` roots is `Integrable` whenever `∀ j < n, AEMeasurable (X j) P`. -/
theorem integrable_sum_compCountWithRoots_filter_ge_randomRootPoly
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℂ} {n : ℕ} (hX : ∀ j < n, AEMeasurable (X j) P) (M : ℕ) :
    Integrable (fun ω : Ω ↦
      (∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·),
        compCountWithRoots n (fun i ↦ X i ω) k : ℝ)) P := by
  let Y : Ω → Fin n → ℂ := fun ω i ↦ X i.1 ω
  have hY : AEMeasurable Y P := aemeasurable_pi_iff.mpr fun i ↦ hX i.1 i.2
  have hcomp_eq : ∀ (ω : Ω) (k : ℕ),
      compCountWithRoots n (fun i ↦ X i ω) k =
        compCountWithRoots n (fun i ↦ if h : i < n then Y ω ⟨i, h⟩ else 0) k := fun ω k ↦
    compCountWithRoots_eq_of_lt fun i hi ↦ by simp [Y, hi]
  have hmeas_sum : Measurable fun z : Fin n → ℂ ↦
      (∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·),
        (compCountWithRoots n (fun i ↦ if h : i < n then z ⟨i, h⟩ else 0) k : ℝ)) :=
    Finset.measurable_sum _ fun k _ ↦ measurable_from_top.comp (measurable_compCountWithRoots n k)
  have hae : AEMeasurable (fun ω : Ω ↦
      (∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·),
        compCountWithRoots n (fun i ↦ X i ω) k : ℝ)) P := by
    have hfun : (fun ω : Ω ↦ (∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·),
          (compCountWithRoots n (fun i ↦ X i ω) k : ℝ))) =
        (fun z : Fin n → ℂ ↦ ∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·),
          (compCountWithRoots n (fun i ↦ if h : i < n then z ⟨i, h⟩ else 0) k : ℝ)) ∘ Y := by
      ext ω; simp [hcomp_eq]
    simpa only [Nat.cast_sum] using (hfun ▸ hmeas_sum.comp_aemeasurable hY)
  refine Integrable.of_bound hae.aestronglyMeasurable (n : ℝ) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
  have hle : ∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·),
      compCountWithRoots n (fun i ↦ X i ω) k ≤ n := by
    calc ∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·), compCountWithRoots n (fun i ↦ X i ω) k
        ≤ ∑ k ∈ Finset.Icc 1 n, compCountWithRoots n (fun i ↦ X i ω) k :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = Nat.card (ConnectedComponents ↥((monicFromRoots n (fun i ↦ X i ω)).lemniscate 1)) :=
          sum_compCountWithRoots n _
      _ ≤ n := natCard_connectedComponents_lemniscate_one_monicFromRoots_le n _
  exact_mod_cast hle

/-! ### 4. `[Nontrivial]` witnesses and errata counterexample -/

/-- Active `[Nontrivial]` positive witness on `ℂ` for `IsIsolatedRootComponent`:
`w = 1` of `X ^ 2 - 1` forms an isolated root component. -/
theorem exists_isIsolatedRootComponent_witness :
    Nontrivial ℂ ∧ ∃ (Q : ℂ[X]) (w : ℂ), 1 ≤ Q.natDegree ∧ IsIsolatedRootComponent Q w := by
  let Q : ℂ[X] := Polynomial.X ^ 2 - 1
  have hdeg : 1 ≤ Q.natDegree := by
    have : Q.natDegree = 2 := by
      simpa [Q] using Polynomial.natDegree_X_pow_sub_C (n := 2) (a := (1 : ℂ))
    omega
  refine ⟨inferInstance, Q, 1, hdeg, 1, 1, one_pos, Metric.mem_ball_self one_pos, by simp [Q],
    fun α hα hball ↦ ?_, fun ζ hζ ↦ ?_⟩
  · have hα_sq : α ^ 2 = 1 := by simpa [Q, Polynomial.IsRoot.def, sub_eq_zero] using hα
    rcases sq_eq_one_iff.mp hα_sq with rfl | rfl
    · rfl
    · exfalso; rw [Metric.mem_ball, dist_eq_norm] at hball; norm_num at hball
  · rw [Metric.mem_sphere, dist_eq_norm] at hζ
    have hfac : Q.eval ζ = (ζ - 1) * (ζ + 1) := by simp [Q]; ring
    have h2 : 1 ≤ ‖ζ + 1‖ := by
      have htri : ‖(2 : ℂ)‖ - ‖ζ - 1‖ ≤ ‖(2 : ℂ) + (ζ - 1)‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le ((2 : ℂ) + (ζ - 1)) (ζ - 1)
      have hsum : (2 : ℂ) + (ζ - 1) = ζ + 1 := by ring
      rw [hsum, hζ] at htri; norm_num at htri; exact htri
    rw [hfac, norm_mul, hζ, one_mul]; exact h2

/-- Active `[Nontrivial]` negative witnesses on `ℂ` for `IsIsolatedRootComponent` and
`IsIsolatedRootAt`: `1 / 2` is a simple root of `X ^ 2 - C (1 / 4)` that is not isolated, and `0`
is a collided root of `monicFromRoots 2 (fun _ ↦ 0) = X ^ 2` failing `IsIsolatedRootAt 2 _ 0`. -/
theorem exists_not_isIsolatedRootComponent_witness :
    Nontrivial ℂ ∧
      (∃ (Q : ℂ[X]) (w : ℂ), 1 ≤ Q.natDegree ∧ Q.IsRoot w ∧ ¬ IsIsolatedRootComponent Q w) ∧
      (∃ (z : ℕ → ℂ), monicFromRoots 2 z = Polynomial.X ^ 2 ∧ ¬ IsIsolatedRootAt 2 z 0) := by
  let Q : ℂ[X] := Polynomial.X ^ 2 - Polynomial.C (1 / 4 : ℂ)
  have hdeg : 1 ≤ Q.natDegree := by
    have : Q.natDegree = 2 := by simp [Q]
    omega
  have hnot_iso : ¬ IsIsolatedRootComponent Q (1 / 2) := by
    rintro ⟨c, r, hr, hpos_ball, _, huniq, hsph⟩
    let seg : ℝ → ℂ := fun t ↦ (t : ℂ)
    have hsub : seg '' Set.Icc (-1 / 2 : ℝ) (1 / 2) ⊆ Q.lemniscate 1 := by
      rintro _ ⟨t, ht, rfl⟩
      rw [Polynomial.mem_lemniscate]
      have heval : Q.eval (t : ℂ) = (((t ^ 2 - 1 / 4 : ℝ) : ℂ)) := by
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C]
        push_cast; ring
      rw [heval, Complex.norm_real, Real.norm_eq_abs, abs_sub_lt_iff]
      have hsq_nonneg : 0 ≤ t ^ 2 := sq_nonneg t
      have hsq_le : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
      constructor <;> linarith
    have hconn : IsPreconnected (seg '' Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
      isPreconnected_Icc.image seg Complex.continuous_ofReal.continuousOn
    have hp_mem : (1 / 2 : ℂ) ∈ Q.lemniscate 1 :=
      hsub ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp [seg]⟩
    have hneg_in_comp : (-1 / 2 : ℂ) ∈ connectedComponentIn (Q.lemniscate 1) (1 / 2) :=
      hconn.subset_connectedComponentIn ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp [seg]⟩ hsub
        ⟨-1 / 2, ⟨by norm_num, by norm_num⟩, by simp [seg]⟩
    have hneg_ball : (-1 / 2 : ℂ) ∈ Metric.ball c r :=
      connectedComponentIn_lemniscate_subset_ball_of_sphere_ge hp_mem hpos_ball hsph hneg_in_comp
    have hneg_root : Q.IsRoot (-1 / 2 : ℂ) := by
      simp only [Q, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]; norm_num
    have hcontra := huniq (-1 / 2) hneg_root hneg_ball
    norm_num at hcontra
  refine ⟨inferInstance, ⟨Q, 1 / 2, hdeg, ?_, hnot_iso⟩, ?_⟩
  · simp only [Q, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]; norm_num
  · refine ⟨fun _ ↦ 0, ?_, ?_⟩
    · simp [monicFromRoots_def, pow_two]
    · rintro ⟨c, r, _, hz0, hsep, _⟩; exact hsep 1 (by simp) (by decide) hz0

/-- Active `[Nontrivial]` positive witness on `ℂ` for `IsGoodRootAt`: `w = 0` is a good root of
`X * (X - C (1 / 2)) ^ 4` at radius `r = 3 / 20`, with `Q'.eval 0 ≠ 0`. -/
theorem exists_isGoodRootAt_witness :
    Nontrivial ℂ ∧
      ∃ (Q : ℂ[X]) (w : ℂ) (r : ℝ),
        1 ≤ Q.natDegree ∧ Q.derivative.eval w ≠ 0 ∧ IsGoodRootAt Q w r := by
  let Q : ℂ[X] := Polynomial.X * (Polynomial.X - Polynomial.C (1 / 2 : ℂ)) ^ 4
  have hQ_eq : Q = Polynomial.X * (Polynomial.X - Polynomial.C (1 / 2 : ℂ)) ^ 4 := rfl
  have hdeg : 1 ≤ Q.natDegree := by
    rw [hQ_eq, Polynomial.natDegree_mul Polynomial.X_ne_zero
      (pow_ne_zero 4 (Polynomial.X_sub_C_ne_zero _)), Polynomial.natDegree_X]
    omega
  have hderiv_eq : Q.derivative =
      (Polynomial.X - Polynomial.C (1 / 2 : ℂ)) ^ 3 *
        (Polynomial.C (5 : ℂ) * Polynomial.X - Polynomial.C (1 / 2 : ℂ)) := by
    rw [hQ_eq, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, mul_one]
    simp only [Nat.cast_ofNat, map_ofNat]
    ring
  have hderiv0 : Q.derivative.eval 0 ≠ 0 := by
    rw [hderiv_eq]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, mul_zero, zero_sub]
    norm_num
  refine ⟨inferInstance, Q, 0, 3 / 20, hdeg, hderiv0, by simp [Q], by norm_num, ?_, ?_, ?_⟩
  · intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Polynomial.mem_lemniscate, hQ_eq, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, norm_mul, norm_pow]
    have h1 : ‖z - (1 / 2 : ℂ)‖ ≤ ‖z‖ + (1 / 2 : ℝ) := by
      calc ‖z - (1 / 2 : ℂ)‖ ≤ ‖z‖ + ‖(1 / 2 : ℂ)‖ := norm_sub_le _ _
        _ = ‖z‖ + 1 / 2 := by norm_num
    have h2 : ‖z - (1 / 2 : ℂ)‖ ^ 4 ≤ (13 / 20 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) (by linarith) 4
    have h3 : ‖z‖ * ‖z - (1 / 2 : ℂ)‖ ^ 4 ≤ (3 / 20 : ℝ) * (13 / 20 : ℝ) ^ 4 :=
      mul_le_mul hz.le h2 (by positivity) (by norm_num)
    linarith
  · intro α hα hα_ball
    rw [Metric.mem_ball, dist_zero_right] at hα_ball
    simp only [Q, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff,
      Ne, OfNat.ofNat_ne_zero, not_false_eq_true, sub_eq_zero] at hα
    rcases hα with rfl | rfl
    · rfl
    · norm_num at hα_ball
  · refine ⟨1 / 10, ⟨by rw [Metric.mem_ball, dist_zero_right]; norm_num, ?_⟩,
        fun ξ ⟨hξ_ball, hξ_crit⟩ ↦ ?_⟩
    · rw [Polynomial.IsRoot.def, hderiv_eq]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]; norm_num
    · rw [Polynomial.IsRoot.def, hderiv_eq, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero,
        pow_eq_zero_iff (by decide : 3 ≠ 0), sub_eq_zero] at hξ_crit
      rw [Metric.mem_ball, dist_zero_right] at hξ_ball
      rcases hξ_crit with rfl | h5
      · norm_num at hξ_ball
      · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X] at h5
        linear_combination h5 / 5

/-- Active `[Nontrivial]` negative witnesses on `ℂ` for `IsGoodRootAt`: `X ^ 2` fails at
`r = 2`, and `X * (X - 10)` fails at all radii `r`. -/
theorem exists_not_isGoodRootAt_witness :
    Nontrivial ℂ ∧
      ¬ IsGoodRootAt (Polynomial.X ^ 2) 0 2 ∧
      ∀ r : ℝ, ¬ IsGoodRootAt (Polynomial.X * (Polynomial.X - Polynomial.C 10)) 0 r := by
  refine ⟨inferInstance, ?_, fun r hr ↦ ?_⟩
  · intro h
    have h1 : (1 : ℂ) ∈ (Polynomial.X ^ 2 : ℂ[X]).lemniscate 1 :=
      h.2.2.1 (by rw [Metric.mem_ball, dist_zero_right]; norm_num)
    simp [Polynomial.mem_lemniscate] at h1
  · obtain ⟨_, hr_pos, _, huniq, ξ, ⟨hξ_ball, hξ_crit⟩, _⟩ := hr
    have hderiv : (Polynomial.X * (Polynomial.X - Polynomial.C (10 : ℂ))).derivative =
        Polynomial.C 2 * Polynomial.X - Polynomial.C 10 := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
      simp only [map_ofNat]
      ring
    rw [Polynomial.IsRoot.def, hderiv, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, sub_eq_zero] at hξ_crit
    have hξ5 : ξ = 5 := by
      simp only [Polynomial.eval_C] at hξ_crit
      linear_combination hξ_crit / 2
    subst hξ5
    rw [Metric.mem_ball, dist_zero_right] at hξ_ball
    have h5lt : (5 : ℝ) < r := by simpa using hξ_ball
    have h10_ball : (10 : ℂ) ∈ Metric.ball (0 : ℂ) (3 * r) := by
      rw [Metric.mem_ball, dist_zero_right]; norm_num; linarith
    have h10_root : (Polynomial.X * (Polynomial.X - Polynomial.C (10 : ℂ))).IsRoot 10 := by
      simp [Polynomial.IsRoot.def]
    have hcontra := huniq 10 h10_root h10_ball
    norm_num at hcontra

/-- Counterexample showing why `Set.InjOn z S` cannot be dropped from
`natCard_lemniscate_one_monicFromRoots_le_sub_card` for the polynomial-level `IsGoodRootAt`:
at `n = 2`, `z ≡ 0`, `S = {0, 1}`, `r = 1 / 2`, every `i ∈ S` satisfies `IsGoodRootAt`, yet
`Nat.card (ConnectedComponents ↥((monicFromRoots 2 z).lemniscate 1)) = 1 > 0 = 2 - S.card`. -/
theorem exists_isGoodRootAt_repeated_root_counterexample :
    Nontrivial ℂ ∧
      ∃ (n : ℕ) (z : ℕ → ℂ) (S : Finset ℕ) (r : ℝ),
        1 ≤ n ∧ S ⊆ Finset.range n ∧
          (∀ i ∈ S, IsGoodRootAt (monicFromRoots n z) (z i) r) ∧
          n - S.card < Nat.card (ConnectedComponents ↥((monicFromRoots n z).lemniscate 1)) := by
  let z : ℕ → ℂ := fun _ ↦ 0
  have hpoly : monicFromRoots 2 z = Polynomial.X ^ 2 := by
    simp [monicFromRoots_def, z, pow_two]
  have hgood : IsGoodRootAt (Polynomial.X ^ 2 : ℂ[X]) 0 (1 / 2) := by
    refine ⟨by simp, by norm_num, fun w hw ↦ ?_, fun α hα _ ↦ ?_, 0, ⟨by simp, ?_⟩,
        fun ξ ⟨_, hξ⟩ ↦ ?_⟩
    · rw [Metric.mem_ball, dist_zero_right] at hw
      rw [Polynomial.mem_lemniscate, Polynomial.eval_pow, Polynomial.eval_X, norm_pow]
      nlinarith [norm_nonneg w]
    · simpa [Polynomial.IsRoot.def] using hα
    · simp [Polynomial.IsRoot.def, Polynomial.derivative_pow]
    · have hderiv : (Polynomial.X ^ 2 : ℂ[X]).derivative = Polynomial.C 2 * Polynomial.X := by
        simp [Polynomial.derivative_pow]
      rw [Polynomial.IsRoot.def, hderiv, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, mul_eq_zero] at hξ
      exact hξ.resolve_left (by norm_num)
  have hpos : 1 ≤ Nat.card (ConnectedComponents ↥((Polynomial.X ^ 2 : ℂ[X]).lemniscate 1)) :=
    Polynomial.one_le_natCard_connectedComponents_lemniscate (by simp) one_pos
  refine ⟨inferInstance, 2, z, {0, 1}, 1 / 2, by norm_num, ?_, ?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp
  · intro i _
    rw [hpoly]
    exact hgood
  · rw [hpoly]
    have hcard : ({0, 1} : Finset ℕ).card = 2 := by decide
    omega

end

end Papers.arxiv_2306_10795
