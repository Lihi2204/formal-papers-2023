module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Mazaheri, Siddharth Jain, Matthew
   Cook, Jehoshua Bruck, "Omitted Labels Induce Nontransitive Paradoxes in Causality",
   arXiv:2311.06840 (v4), https://arxiv.org/abs/2311.06840. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Combinatorics.Enumerative.PlackettLuce
public import PaperLib.Geometry.Convex.PolytopePerturbation
public import Papers.arxiv_2311_06840.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equivalence of Expert Graphs and the Interior of the Linear Ordering Polytope

Formalizes Sections 4.2–4.4, Appendix A, and Figures 2–3 of `arXiv:2311.06840v4`.

## Main declarations

- **Section 4.3 (Probabilities can Emulate Preferences) & Appendix A**:
  - `almost_tournament_of_ranking`: approximates any ranking
    graph $H_r$ arbitrarily closely in both sup-norm and squared $\ell_2$-distance by a
    situational expert graph $G_u^{\vec{p}}$ (`arxiv.tex:349-368`).
  - `upperRankingGraph_affineSpan_eq_top`, `mem_openLinearOrderingPolytope_iff_pos_weights`,
    `openLinearOrderingPolytope_subset_expertGraphSet`,
    `openLinearOrderingPolytope_subset_closure_expertGraphSet`: proves Lemma 8
    ($\mathrm{Co}(\mathcal{A}) \subseteq \mathrm{Co}(\mathcal{B}) \subseteq
    \overline{\mathrm{Co}}(\mathcal{B})$, `arxiv.tex:338-341`).
  - `lemma9_convexHull_approx_subset_closure`: literal Lemma 9 (`arxiv.tex:343-346`) in
    `EuclideanSpace ℝ (Fin m)`.
  - `lemma11_halfspace_perturbed_interior_mem`, `lemma13_halfspace_perturbed_boundary_bound`,
    `openLinearOrderingPolytope_perturbation_stability`, `offAffine_perturbation_counterexample`:
    Appendix A perturbation Lemmas 11 and 13 (`arxiv.tex:449-477`), skew-symmetric ambient
    perturbation stability, and off-affine counterexample in $\mathbb{R}^{n(n-1)}$.
- **Section 4.4 (Preferences can Emulate Probabilities)**:
  - `prefixExpertGraph`, `situationalExpertGraph_eq_sum_prefix`: decomposes any situational
    expert graph into root-pinned prefix expert graphs weighted by $\vec{p}_u$
    (Equation (3), `arxiv.tex:390`).
  - `deleteVertexSimplex`, `situationalOpinion_deleteVertexSimplex`: renormalized conditional
    probability table on vertex deletion (`arxiv.tex:395`).
  - `situationalExpertGraph_eq_plackettLuce_LOG`,
    `expertGraphSet_subset_openLinearOrderingPolytope`:
    decomposes any situational or aggregate expert graph as a strictly positive convex combination
    of ranking graphs, proving Lemma 10 (`arxiv.tex:373-376`).
- **Section 4.2 Main Equivalence (Theorem 7, `arxiv.tex:330-332`)**:
  - `expertGraphSet_eq_openLinearOrderingPolytope`,
    `closure_expertGraphSet_eq_linearOrderingPolytope`,
    `isExpertGraph_iff_mem_openUpperLinearOrderingPolytope`: sharp repairs of Theorem 7,
    paired with `openLinearOrderingPolytope_ne_closure_expertGraphSet` (closure discrepancy),
    `expertGraphSet_zero_ne_openLinearOrderingPolytope_zero` ($n = 0$ guard), and
    `closedSoftRanking_zero_div_zero_counterexample`, `closedSoftRanking_boundary_notMem_openLOP`,
    `closedSoftRankingGraph_mem_linearOrderingPolytope` (closed-simplex Definition 4 analysis).
- **Concrete Decomposition Witnesses (Figures 2–3)**:
  - `fig1ProbTable`, `fig1_situational_EG_decomp_witness`,
    `fig2_situational_LOG_decomp_witness` (Figure 2, `arxiv.tex:269`),
    `fig3_eg_to_lop_decomp_witness` (Figure 3, `arxiv.tex:385`).

## Source correspondence

Formalizes Theorem 7 (`arxiv.tex:330-332`), Lemma 8 (`arxiv.tex:338-341`), Lemma 9
(`arxiv.tex:343-346`), Lemma 10 (`arxiv.tex:373-376`), Lemma 11 (`arxiv.tex:449-457`),
Definition 12 (`arxiv.tex:461-471`), Lemma 13 (`arxiv.tex:473-477`), Equations (3)–(5),
Figure 2 (`figures/situational_LOG_decomp.tex`), and Figure 3 (`figures/EG_to_LOP_decomp.tex`)
of `arXiv:2311.06840v4`; see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2311_06840

public section

/-! ### Section 4.3: Probabilities can Emulate Preferences -/

private noncomputable def rankDecaySimplex {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (t : ℝ)
    (ht : 1 < t) : PosSimplex n := by
  have ht_pos : 0 < t := by linarith
  let α : Fin n → ℝ := fun i => t ^ (-(σ.symm i).val : ℤ)
  have hα_pos : ∀ i : Fin n, 0 < α i := fun i => zpow_pos ht_pos _
  let Z : ℝ := ∑ i : Fin n, α i
  have hZ_pos : 0 < Z := Finset.sum_pos (fun i _ => hα_pos i) Finset.univ_nonempty
  refine ⟨mkStdSimplex (fun i => α i / Z)
    (fun i => div_nonneg (le_of_lt (hα_pos i)) (le_of_lt hZ_pos)) ?_, ?_⟩
  · rw [← Finset.sum_div, div_self (ne_of_gt hZ_pos)]
  · intro i
    simp only [mkStdSimplex_weights_apply]
    exact div_pos (hα_pos i) hZ_pos

private lemma rankDecaySimplex_ratio {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) {t : ℝ}
    (ht : 1 < t) {a b : Fin n} (hab : σ.symm a < σ.symm b) :
    (rankDecaySimplex σ t ht).1.weights b /
      (rankDecaySimplex σ t ht).1.weights a ≤ 1 / t := by
  have ht_pos : 0 < t := by linarith
  let α : Fin n → ℝ := fun i => t ^ (-(σ.symm i).val : ℤ)
  let Z : ℝ := ∑ i : Fin n, α i
  have hZ_ne : Z ≠ 0 :=
    ne_of_gt (Finset.sum_pos (fun i _ => zpow_pos ht_pos _) Finset.univ_nonempty)
  have hdiv :
      (rankDecaySimplex σ t ht).1.weights b / (rankDecaySimplex σ t ht).1.weights a =
        α b / α a := by
    simp only [rankDecaySimplex, mkStdSimplex_weights_apply]
    exact div_div_div_cancel_right₀ hZ_ne _ _
  rw [hdiv]
  have hsub : α b / α a = t ^ ((-(σ.symm b).val : ℤ) - (-(σ.symm a).val : ℤ)) :=
    (zpow_sub₀ (ne_of_gt ht_pos) _ _).symm
  rw [hsub, one_div, ← zpow_neg_one]
  refine zpow_le_zpow_right₀ (le_of_lt ht) ?_
  omega

/-- Approximation step in the proof of Lemma 8 (Section 4.3, `arxiv.tex:349-368`): for every
ranking `σ : Equiv.Perm (Fin n)` and every `ε > 0`, there exists a positive categorical
distribution `p : PosSimplex n` whose situational expert graph approximates `rankingGraph σ`
within `< ε` in both sup-norm and squared Euclidean distance. -/
theorem almost_tournament_of_ranking {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ p : PosSimplex n,
      ‖situationalExpertGraph p - rankingGraph σ‖ < ε ∧
      ‖upperSituationalExpertGraph p - upperRankingGraph σ‖ < ε ∧
      ∑ e : OrderedPair n, (rankingGraph σ e - situationalExpertGraph p e) ^ 2 < ε := by
  by_cases hn : n = 0
  · exact absurd hn (NeZero.ne n)
  · have : NeZero n := inferInstance
    let M : ℝ := max 1 (Fintype.card (OrderedPair n) : ℝ)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hM_ge : (Fintype.card (OrderedPair n) : ℝ) ≤ M := le_max_right 1 _
    let t : ℝ := max 2 (M / ε + 1)
    have ht_gt_one : 1 < t := by
      have : (2 : ℝ) ≤ t := le_max_left 2 _
      linarith
    have ht_pos : 0 < t := by linarith
    have ht_inv_lt : 1 / t < ε / M := by
      rw [div_lt_div_iff₀ ht_pos hM_pos, one_mul]
      have hge : M / ε + 1 ≤ t := le_max_right 2 _
      have h1 : M < (M / ε + 1) * ε := by
        have hmul : (M / ε + 1) * ε = M + ε := by field_simp [ne_of_gt hε]
        linarith
      nlinarith
    have ht_inv_lt_eps : 1 / t < ε := by
      calc 1 / t < ε / M := ht_inv_lt
        _ ≤ ε / 1 := div_le_div_of_nonneg_left (le_of_lt hε) zero_lt_one (le_max_left 1 _)
        _ = ε := div_one ε
    let p : PosSimplex n := rankDecaySimplex σ t ht_gt_one
    have hedge : ∀ e : OrderedPair n,
        |situationalExpertGraph p e - rankingGraph σ e| ≤ 1 / t := by
      intro e
      have hne : σ.symm e.1.1 ≠ σ.symm e.1.2 := σ.symm.injective.ne e.2
      have ha_pos : 0 < p.1.weights e.1.1 := p.2 e.1.1
      have hb_pos : 0 < p.1.weights e.1.2 := p.2 e.1.2
      rcases lt_trichotomy (σ.symm e.1.1) (σ.symm e.1.2) with hlt | heq | hgt
      · have hrat : p.1.weights e.1.2 / p.1.weights e.1.1 ≤ 1 / t :=
          rankDecaySimplex_ratio σ ht_gt_one hlt
        have h1 : 1 - situationalExpertGraph p e ≤ 1 / t := by
          simp only [situationalExpertGraph_apply, situationalOpinion_def]
          have hden : 0 < p.1.weights e.1.1 + p.1.weights e.1.2 := by linarith
          have hsub_eq :
              1 - p.1.weights e.1.1 / (p.1.weights e.1.1 + p.1.weights e.1.2) =
                p.1.weights e.1.2 / (p.1.weights e.1.1 + p.1.weights e.1.2) := by
            field_simp [ne_of_gt hden]; ring
          rw [hsub_eq]
          calc p.1.weights e.1.2 / (p.1.weights e.1.1 + p.1.weights e.1.2)
              ≤ p.1.weights e.1.2 / p.1.weights e.1.1 :=
                div_le_div_of_nonneg_left (le_of_lt hb_pos) ha_pos (by linarith)
            _ ≤ 1 / t := hrat
        have h2 : situationalExpertGraph p e < 1 := by
          rw [situationalExpertGraph_apply]
          exact (situationalOpinion_mem_Ioo p e.1.1 e.1.2).2
        simp only [rankingGraph_apply, hlt, ↓reduceIte]
        rw [abs_of_nonpos (by linarith)]
        linarith
      · exact absurd heq hne
      · have hrat : p.1.weights e.1.1 / p.1.weights e.1.2 ≤ 1 / t :=
          rankDecaySimplex_ratio σ ht_gt_one hgt
        have hnot : ¬ σ.symm e.1.1 < σ.symm e.1.2 := not_lt.mpr (le_of_lt hgt)
        have h1 : 0 < situationalExpertGraph p e := by
          rw [situationalExpertGraph_apply]
          exact (situationalOpinion_mem_Ioo p e.1.1 e.1.2).1
        have h2 : situationalExpertGraph p e ≤ 1 / t := by
          simp only [situationalExpertGraph_apply, situationalOpinion_def]
          have hden : 0 < p.1.weights e.1.1 + p.1.weights e.1.2 := by linarith
          calc p.1.weights e.1.1 / (p.1.weights e.1.1 + p.1.weights e.1.2)
              ≤ p.1.weights e.1.1 / p.1.weights e.1.2 :=
                div_le_div_of_nonneg_left (le_of_lt ha_pos) hb_pos (by linarith)
            _ ≤ 1 / t := hrat
        simp only [rankingGraph_apply, hnot, ↓reduceIte, sub_zero]
        rw [abs_of_pos h1]
        exact h2
    refine ⟨p, ?_, ?_, ?_⟩
    · rw [pi_norm_lt_iff hε]
      intro e
      exact lt_of_le_of_lt (hedge e) ht_inv_lt_eps
    · rw [pi_norm_lt_iff hε]
      intro e
      have h := hedge (upperToOrdered e)
      simpa only [Pi.sub_apply, Real.norm_eq_abs, upperSituationalExpertGraph_apply,
        upperRankingGraph_apply, situationalExpertGraph_apply, rankingGraph_apply,
        upperToOrdered_val] using lt_of_le_of_lt h ht_inv_lt_eps
    · have hsq : ∀ e : OrderedPair n,
          (rankingGraph σ e - situationalExpertGraph p e) ^ 2 ≤ (1 / t) ^ 2 := by
        intro e
        have habs : |rankingGraph σ e - situationalExpertGraph p e| ≤ 1 / t := by
          rw [abs_sub_comm]; exact hedge e
        nlinarith [abs_nonneg (rankingGraph σ e - situationalExpertGraph p e),
          sq_abs (rankingGraph σ e - situationalExpertGraph p e)]
      have ht_inv_pos : 0 < 1 / t := div_pos zero_lt_one ht_pos
      have ht_inv_lt_one : 1 / t < 1 := (div_lt_one ht_pos).mpr ht_gt_one
      have hsq_lt : (1 / t) ^ 2 < 1 / t := by nlinarith
      calc ∑ e : OrderedPair n, (rankingGraph σ e - situationalExpertGraph p e) ^ 2
          ≤ ∑ _e : OrderedPair n, (1 / t) ^ 2 := Finset.sum_le_sum (fun e _ => hsq e)
        _ = (Fintype.card (OrderedPair n) : ℝ) * (1 / t) ^ 2 := by simp
        _ ≤ M * (1 / t) ^ 2 := mul_le_mul_of_nonneg_right hM_ge (sq_nonneg _)
        _ < M * (ε / M) := mul_lt_mul_of_pos_left (lt_trans hsq_lt ht_inv_lt) hM_pos
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hM_pos)

/-- Canonical affine extension from upper-triangular edge weights `UpperPair n → ℝ` to
skew-symmetric ordered-pair weights `OrderedPair n → ℝ` satisfying `f(i, j) + f(j, i) = 1`. -/
@[nolint defsWithUnderscore]
noncomputable def extendUpperToOrdered {n : ℕ} (u : UpperPair n → ℝ) : OrderedPair n → ℝ :=
  fun e =>
    if h : e.1.1 < e.1.2 then u ⟨e.1, h⟩
    else 1 - u ⟨(e.1.2, e.1.1), lt_of_le_of_ne (not_lt.mp h) e.2.symm⟩

theorem extendUpperToOrdered_apply {n : ℕ} (u : UpperPair n → ℝ) (e : OrderedPair n) :
    extendUpperToOrdered u e =
      if h : e.1.1 < e.1.2 then u ⟨e.1, h⟩
      else 1 - u ⟨(e.1.2, e.1.1), lt_of_le_of_ne (not_lt.mp h) e.2.symm⟩ := by
  unfold extendUpperToOrdered; rfl

@[simp]
theorem extendUpperToOrdered_upperToOrdered {n : ℕ} (u : UpperPair n → ℝ) (e : UpperPair n) :
    extendUpperToOrdered u (upperToOrdered e) = u e := by
  unfold extendUpperToOrdered
  simp [e.2]

theorem extendUpperToOrdered_rankingGraph {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    extendUpperToOrdered (upperRankingGraph σ) = rankingGraph σ := by
  ext e
  unfold extendUpperToOrdered
  split_ifs with h
  · simp only [upperRankingGraph_apply, rankingGraph_apply]
  · have hflip := rankingGraph_flip σ e
    simp only [upperRankingGraph_apply, rankingGraph_apply, swapOrderedPair_val] at hflip ⊢
    linarith

theorem extendUpperToOrdered_situationalExpertGraph {n : ℕ} (p : PosSimplex n) :
    extendUpperToOrdered (upperSituationalExpertGraph p) = situationalExpertGraph p := by
  ext e
  unfold extendUpperToOrdered
  split_ifs with h
  · simp only [upperSituationalExpertGraph_apply, situationalExpertGraph_apply]
  · have hflip := situationalOpinion_flip p e.1.1 e.1.2
    simp only [upperSituationalExpertGraph_apply, situationalExpertGraph_apply] at hflip ⊢
    linarith

private noncomputable def pairTopPerm {n : ℕ} (e : UpperPair n) : Equiv.Perm (Fin n) := by
  have hn : 2 ≤ n := by
    have h1 : e.1.1.val < e.1.2.val := e.2
    have h2 : e.1.2.val < n := e.1.2.isLt
    omega
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap i₀ e.1.1
  let τ₂ : Equiv.Perm (Fin n) := Equiv.swap i₁ (τ₁ e.1.2)
  exact τ₁ * τ₂

private lemma pairTopPerm_zero {n : ℕ} (e : UpperPair n) (h0 : 0 < n) :
    pairTopPerm e ⟨0, h0⟩ = e.1.1 := by
  have hn : 2 ≤ n := by
    have h1 : e.1.1.val < e.1.2.val := e.2
    have h2 : e.1.2.val < n := e.1.2.isLt
    omega
  have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  let i₀ : Fin n := ⟨0, h0⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap i₀ e.1.1
  change τ₁ (Equiv.swap i₁ (τ₁ e.1.2) i₀) = e.1.1
  have h01 : i₀ ≠ i₁ := by
    intro h
    have hv := congrArg Fin.val h
    simp [i₀, i₁] at hv
  have h0b : i₀ ≠ τ₁ e.1.2 := by
    intro h
    have h1 : τ₁ i₀ = τ₁ (τ₁ e.1.2) := congrArg τ₁ h
    rw [Equiv.swap_apply_left, Equiv.swap_apply_self] at h1
    exact hne h1
  rw [Equiv.swap_apply_of_ne_of_ne h01 h0b]
  exact Equiv.swap_apply_left i₀ e.1.1

private lemma pairTopPerm_one {n : ℕ} (e : UpperPair n) (h1 : 1 < n) :
    pairTopPerm e ⟨1, h1⟩ = e.1.2 := by
  have h0 : 0 < n := by omega
  let i₀ : Fin n := ⟨0, h0⟩
  let i₁ : Fin n := ⟨1, h1⟩
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap i₀ e.1.1
  change τ₁ (Equiv.swap i₁ (τ₁ e.1.2) i₁) = e.1.2
  rw [Equiv.swap_apply_left, Equiv.swap_apply_self]

private lemma swap_zero_one_lt_iff {n : ℕ} (h1 : 1 < n) (u v : Fin n)
    (h01 : ¬ (u = ⟨0, by omega⟩ ∧ v = ⟨1, h1⟩))
    (h10 : ¬ (u = ⟨1, h1⟩ ∧ v = ⟨0, by omega⟩)) :
    (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, h1⟩ u <
      Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, h1⟩ v) ↔ u < v := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs with hu0 hu1 hv0 hv1 <;>
    simp only [Fin.lt_def, Fin.ext_iff] at * <;>
    omega

/-- Full-dimensionality of the linear ordering polytope in $\mathbb{R}^{\binom{n}{2}}$:
the upper-triangular ranking graphs affinely span all of `UpperPair n → ℝ`. -/
theorem upperRankingGraph_affineSpan_eq_top (n : ℕ) :
    affineSpan ℝ (Set.range (upperRankingGraph (n := n))) = ⊤ := by
  by_cases hn : n = 0
  · subst hn
    have : Subsingleton (UpperPair 0 → ℝ) := ⟨fun f g => by ext e; exact Fin.elim0 e.1.1⟩
    rw [eq_top_iff]
    intro x _
    have hx : x = upperRankingGraph 1 := Subsingleton.elim _ _
    rw [hx]
    exact subset_affineSpan ℝ _ ⟨1, rfl⟩
  · have : NeZero n := ⟨hn⟩
    rw [eq_top_iff]
    intro x _
    have hbase : upperRankingGraph (1 : Equiv.Perm (Fin n)) ∈
        affineSpan ℝ (Set.range (upperRankingGraph (n := n))) :=
      subset_affineSpan ℝ _ ⟨1, rfl⟩
    have hdir : x - upperRankingGraph (1 : Equiv.Perm (Fin n)) ∈
        (affineSpan ℝ (Set.range (upperRankingGraph (n := n)))).direction := by
      rw [direction_affineSpan]
      have hdecomp : x - upperRankingGraph (1 : Equiv.Perm (Fin n)) =
          ∑ e : UpperPair n,
            (x e - upperRankingGraph (1 : Equiv.Perm (Fin n)) e) • Pi.single e (1 : ℝ) := by
        ext e'
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp]
      refine Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_
      have hn2 : 2 ≤ n := by
        have h1 : e.1.1.val < e.1.2.val := e.2
        have h2 : e.1.2.val < n := e.1.2.isLt
        omega
      have h0 : 0 < n := by omega
      have h1 : 1 < n := by omega
      let sw := Equiv.swap (⟨0, h0⟩ : Fin n) ⟨1, h1⟩
      have hdiff : Pi.single e (1 : ℝ) =
          upperRankingGraph (pairTopPerm e) - upperRankingGraph (pairTopPerm e * sw) := by
        ext e'
        have hp0 : (pairTopPerm e).symm e.1.1 = ⟨0, h0⟩ :=
          (pairTopPerm e).injective (by rw [Equiv.apply_symm_apply, pairTopPerm_zero e h0])
        have hp1 : (pairTopPerm e).symm e.1.2 = ⟨1, h1⟩ :=
          (pairTopPerm e).injective (by rw [Equiv.apply_symm_apply, pairTopPerm_one e h1])
        by_cases he : e' = e
        · subst he
          have hs0 : (pairTopPerm e' * sw).symm e'.1.1 = ⟨1, h1⟩ := by
            rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, hp0]
            exact Equiv.swap_apply_left _ _
          have hs1 : (pairTopPerm e' * sw).symm e'.1.2 = ⟨0, h0⟩ := by
            rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, hp1]
            exact Equiv.swap_apply_right _ _
          simp [upperRankingGraph_apply, hp0, hp1, hs0, hs1]
        · have hne_pair : e'.1 ≠ e.1 := fun h => he (Subtype.ext h)
          have hnot_swap : ¬ (e'.1.1 = e.1.2 ∧ e'.1.2 = e.1.1) := by
            rintro ⟨ha, hb⟩
            have : e'.1.1 < e'.1.2 := e'.2
            have : e.1.1 < e.1.2 := e.2
            omega
          have h01 : ¬ ((pairTopPerm e).symm e'.1.1 = ⟨0, h0⟩ ∧
              (pairTopPerm e).symm e'.1.2 = ⟨1, h1⟩) := by
            rintro ⟨ha, hb⟩
            have ha' : e'.1.1 = e.1.1 :=
              (pairTopPerm e).symm.injective (ha.trans hp0.symm)
            have hb' : e'.1.2 = e.1.2 :=
              (pairTopPerm e).symm.injective (hb.trans hp1.symm)
            exact hne_pair (Prod.ext ha' hb')
          have h10 : ¬ ((pairTopPerm e).symm e'.1.1 = ⟨1, h1⟩ ∧
              (pairTopPerm e).symm e'.1.2 = ⟨0, h0⟩) := by
            rintro ⟨ha, hb⟩
            have ha' : e'.1.1 = e.1.2 :=
              (pairTopPerm e).symm.injective (ha.trans hp1.symm)
            have hb' : e'.1.2 = e.1.1 :=
              (pairTopPerm e).symm.injective (hb.trans hp0.symm)
            exact hnot_swap ⟨ha', hb'⟩
          have hiff : ((pairTopPerm e).symm e'.1.1 < (pairTopPerm e).symm e'.1.2) ↔
              ((pairTopPerm e * sw).symm e'.1.1 < (pairTopPerm e * sw).symm e'.1.2) := by
            rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_trans_apply]
            exact (swap_zero_one_lt_iff h1 _ _ h01 h10).symm
          simp only [Pi.single_apply, he, ↓reduceIte, Pi.sub_apply, upperRankingGraph_apply]
          by_cases hp : (pairTopPerm e).symm e'.1.1 < (pairTopPerm e).symm e'.1.2
          · have hp' := hiff.mp hp
            simp [hp, hp']
          · have hp' : ¬ (pairTopPerm e * sw).symm e'.1.1 <
                (pairTopPerm e * sw).symm e'.1.2 := fun h => hp (hiff.mpr h)
            simp [hp, hp']
      rw [hdiff]
      exact Submodule.subset_span ⟨upperRankingGraph (pairTopPerm e), ⟨pairTopPerm e, rfl⟩,
        upperRankingGraph (pairTopPerm e * sw), ⟨pairTopPerm e * sw, rfl⟩, rfl⟩
    simpa using AffineSubspace.vadd_mem_of_mem_direction hdir hbase

/-- Characterization of the open linear ordering polytope $\mathrm{Co}(\mathcal{H}_{\mathcal{R}})$
as strictly positive convex combinations of ranking graphs. -/
theorem mem_openLinearOrderingPolytope_iff_pos_weights {n : ℕ}
    {f : OrderedPair n → ℝ} :
    f ∈ openLinearOrderingPolytope n ↔
      ∃ w : Equiv.Perm (Fin n) → ℝ,
        (∀ σ, 0 < w σ) ∧ ∑ σ, w σ = 1 ∧ linearOrderingGraph w = f := by
  rw [mem_openLinearOrderingPolytope_iff, linearOrderingPolytope_def,
    Convex.mem_intrinsicInterior_convexHull_range_iff (v := rankingGraph (n := n)) (x := f)]
  simp_rw [← linearOrderingGraph_def]

/-- Lemma 8 (Section 4.3, `arxiv.tex:338-341`): every linear ordering graph in the open
linear ordering polytope $\mathrm{Co}(\mathcal{A})$ is already an expert graph in $\mathcal{G}$
($\mathrm{Co}(\mathcal{A}) \subseteq \mathrm{Co}(\mathcal{B}_{\mathrm{pos}})$), without
taking topological closure. -/
theorem openLinearOrderingPolytope_subset_expertGraphSet {n : ℕ} [NeZero n] :
    openLinearOrderingPolytope n ⊆ expertGraphSet n := by
  intro f hf
  rw [mem_openLinearOrderingPolytope_iff_pos_weights] at hf
  rcases hf with ⟨w, hw_pos, hw_sum, rfl⟩
  let u : UpperPair n → ℝ := fun e => linearOrderingGraph w (upperToOrdered e)
  have hu_mem : u ∈ openUpperLinearOrderingPolytope n := by
    rw [mem_openUpperLinearOrderingPolytope_iff, upperLinearOrderingPolytope_def,
      Convex.mem_interior_convexHull_range_iff (upperRankingGraph_affineSpan_eq_top n)]
    refine ⟨w, hw_pos, hw_sum, ?_⟩
    ext e
    simp [u, linearOrderingGraph_apply, upperRankingGraph_apply]
  rw [mem_openUpperLinearOrderingPolytope_iff, upperLinearOrderingPolytope_def] at hu_mem
  obtain ⟨ε, hε, hpert⟩ := Convex.exists_forall_norm_sub_lt_mem_interior_convexHull hu_mem
  choose P hP using fun σ : Equiv.Perm (Fin n) => almost_tournament_of_ranking σ hε
  have hu_pert : u ∈ convexHull ℝ (Set.range (fun σ => upperSituationalExpertGraph (P σ))) :=
    Set.mem_of_mem_of_subset
      (hpert (fun σ => upperSituationalExpertGraph (P σ)) (fun σ => (hP σ).2.1))
      interior_subset
  rw [mem_convexHull_iff_exists_fintype] at hu_pert
  rcases hu_pert with ⟨ι, _, c, z, hc0, hc1, hz, hcomb⟩
  choose σ_of hσ_of using hz
  have hf_eq : linearOrderingGraph w = ∑ i : ι, c i • situationalExpertGraph (P (σ_of i)) := by
    have h1 : extendUpperToOrdered u = linearOrderingGraph w := by
      ext e
      unfold extendUpperToOrdered u
      split_ifs with h
      · rw [upperToOrdered_mk]
      · simp only [linearOrderingGraph_apply]
        have hflip : ∀ σ : Equiv.Perm (Fin n),
            rankingGraph σ e = 1 - rankingGraph σ ⟨(e.1.2, e.1.1), e.2.symm⟩ := by
          intro σ
          have := rankingGraph_flip σ e
          rwa [swapOrderedPair_eq] at this
        simp_rw [hflip, mul_sub, mul_one, Finset.sum_sub_distrib, hw_sum]
        have hord : ∀ σ : Equiv.Perm (Fin n),
            rankingGraph σ (upperToOrdered ⟨(e.1.2, e.1.1),
              lt_of_le_of_ne (not_lt.mp h) e.2.symm⟩) =
              rankingGraph σ ⟨(e.1.2, e.1.1), e.2.symm⟩ := fun σ => by
          rw [upperToOrdered_mk ⟨(e.1.2, e.1.1), e.2.symm⟩]
        simp_rw [hord]
    have h2 : extendUpperToOrdered (∑ i : ι, c i • z i) =
        ∑ i : ι, c i • situationalExpertGraph (P (σ_of i)) := by
      ext e
      unfold extendUpperToOrdered
      split_ifs with h
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hσ_of i]
        simp only [upperSituationalExpertGraph_apply, situationalExpertGraph_apply]
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hgt : e.1.2 < e.1.1 := lt_of_le_of_ne (not_lt.mp h) e.2.symm
        have hsum1 : (1 : ℝ) - ∑ i : ι, c i * z i ⟨(e.1.2, e.1.1), hgt⟩ =
            ∑ i : ι, c i * (1 - z i ⟨(e.1.2, e.1.1), hgt⟩) := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hc1]
        rw [hsum1]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hσ_of i]
        have hflip := situationalOpinion_flip (P (σ_of i)) e.1.1 e.1.2
        simp only [upperSituationalExpertGraph_apply, situationalExpertGraph_apply] at hflip ⊢
        rw [hflip]
    rw [← h1, ← hcomb, h2]
  rw [mem_expertGraphSet_iff, isExpertGraph_iff_mem_convexHull, hf_eq]
  exact mem_convexHull_of_exists_fintype c (fun i => situationalExpertGraph (P (σ_of i)))
    hc0 hc1 (fun i => Set.mem_range_self _) rfl

/-- Literal Lemma 8 inclusion (`arxiv.tex:340`): $\mathrm{Co}(\mathcal{A}) \subseteq
\overline{\mathrm{Co}}(\mathcal{B}_{\mathrm{pos}})$. -/
theorem openLinearOrderingPolytope_subset_closure_expertGraphSet {n : ℕ} [NeZero n] :
    openLinearOrderingPolytope n ⊆ closure (expertGraphSet n) :=
  openLinearOrderingPolytope_subset_expertGraphSet.trans subset_closure

/-- Lemma 9 (Section 4.3, `arxiv.tex:343-346`): for any finite family `V` in $\mathbb{R}^m$
and any set `Vt` containing points within Euclidean distance `< ε` of every `V i` for all
`ε > 0`, the relative interior `intrinsicInterior ℝ (convexHull ℝ (Set.range V))` lies in
`closure (convexHull ℝ Vt)`. -/
theorem lemma9_convexHull_approx_subset_closure {m t : ℕ}
    (V : Fin t → EuclideanSpace ℝ (Fin m)) (Vt : Set (EuclideanSpace ℝ (Fin m)))
    (happrox : ∀ ε > 0, ∀ i : Fin t, ∃ vt ∈ Vt, ‖vt - V i‖ < ε) :
    intrinsicInterior ℝ (convexHull ℝ (Set.range V)) ⊆ closure (convexHull ℝ Vt) := by
  refine intrinsicInterior_subset.trans (convexHull_min ?_ (convex_convexHull ℝ Vt).closure)
  rintro _ ⟨i, rfl⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨vt, hvt, hdist⟩ := happrox ε hε i
  refine ⟨vt, subset_convexHull ℝ Vt hvt, ?_⟩
  rwa [dist_eq_norm, norm_sub_rev]

/-- Appendix A, Lemma 13 (`arxiv.tex:473-477`): under an `ε`-perturbation of vertices inside
a perturbed half-space polytope with unit normals `a'`, every point on a face of the original
polytope satisfies `⟪a' g, m⟫ < b' g + ε`. -/
theorem lemma13_halfspace_perturbed_boundary_bound
    {h : ℕ} {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a' : Fin h → E} (ha' : ∀ g, ‖a' g‖ = 1) {b' : Fin h → ℝ}
    {v v' : ι → E} {ε : ℝ} (hv : ∀ i, ‖v' i - v i‖ < ε)
    (hpoly' : convexHull ℝ (Set.range v') ⊆ {y : E | ∀ g, inner ℝ (a' g) y ≤ b' g})
    {W : Finset ι} {m : E} (hm : m ∈ convexHull ℝ (v '' (W : Set ι))) (g : Fin h) :
    inner ℝ (a' g) m < b' g + ε :=
  Convex.halfspace_perturbed_boundary_bound ha' hv hpoly' hm g

/-- Appendix A, Lemma 11 (`arxiv.tex:449-457`): under joint `ε`-perturbation of vertices and
unit-normal half-space constraints of a compact polytope whose faces are spanned by active
vertices, deep interior points (`⟪a f, x⟫ < b f - ε`) remain in the perturbed polytope. -/
theorem lemma11_halfspace_perturbed_interior_mem
    {h : ℕ} {ι E : Type*} [Finite ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a a' : Fin h → E} (ha : ∀ f, ‖a f‖ = 1) (ha' : ∀ g, ‖a' g‖ = 1)
    {b b' : Fin h → ℝ} {v v' : ι → E} {ε : ℝ} (hε : 0 < ε) (hv : ∀ i, ‖v' i - v i‖ < ε)
    (hpoly : {y : E | ∀ f, inner ℝ (a f) y ≤ b f} = convexHull ℝ (Set.range v))
    (hpoly' : convexHull ℝ (Set.range v') ⊆ {y : E | ∀ g, inner ℝ (a' g) y ≤ b' g})
    (hface : ∀ f : Fin h, ∀ m ∈ convexHull ℝ (Set.range v), inner ℝ (a f) m = b f →
      m ∈ convexHull ℝ (v '' ({i : ι | inner ℝ (a f) (v i) = b f} : Set ι)))
    {x : E} (hx : ∀ f, inner ℝ (a f) x < b f - ε) (g : Fin h) :
    inner ℝ (a' g) x < b' g :=
  Convex.halfspace_perturbed_interior_mem ha ha' hε hv hpoly hpoly' hface hx g

/-- Skew-symmetric ambient perturbation stability in `OrderedPair n → ℝ` (Appendix A on the
$\binom{n}{2}$-dimensional skew-symmetric affine subspace): any point `x` in
`openLinearOrderingPolytope n` remains in the relative interior of `convexHull ℝ (Set.range v')`
under sufficiently small perturbations `v'` satisfying `v' σ e + v' σ (swapOrderedPair e) = 1`. -/
theorem openLinearOrderingPolytope_perturbation_stability {n : ℕ}
    {x : OrderedPair n → ℝ} (hx : x ∈ openLinearOrderingPolytope n) :
    ∃ ε > 0, ∀ v' : Equiv.Perm (Fin n) → (OrderedPair n → ℝ),
      (∀ σ e, v' σ e + v' σ (swapOrderedPair e) = 1) →
      (∀ σ, ‖v' σ - rankingGraph σ‖ < ε) →
      x ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range v')) := by
  rw [mem_openLinearOrderingPolytope_iff_pos_weights] at hx
  rcases hx with ⟨w, hw_pos, hw_sum, rfl⟩
  let u : UpperPair n → ℝ := fun e => linearOrderingGraph w (upperToOrdered e)
  have hu_mem : u ∈ interior (upperLinearOrderingPolytope n) := by
    rw [upperLinearOrderingPolytope_def,
      Convex.mem_interior_convexHull_range_iff (upperRankingGraph_affineSpan_eq_top n)]
    refine ⟨w, hw_pos, hw_sum, ?_⟩
    ext e
    simp [u, linearOrderingGraph_apply, upperRankingGraph_apply]
  rw [upperLinearOrderingPolytope_def] at hu_mem
  obtain ⟨ε, hε, hpert⟩ := Convex.exists_forall_norm_sub_lt_mem_interior_convexHull hu_mem
  refine ⟨ε, hε, fun v' hv'_skew hv'_near => ?_⟩
  let u' : Equiv.Perm (Fin n) → UpperPair n → ℝ := fun σ e => v' σ (upperToOrdered e)
  have hu'_near : ∀ σ, ‖u' σ - upperRankingGraph σ‖ < ε := by
    intro σ
    rw [pi_norm_lt_iff hε]
    intro e
    have hle : ‖(u' σ - upperRankingGraph σ) e‖ ≤ ‖v' σ - rankingGraph σ‖ := by
      simpa [u', upperRankingGraph_apply, rankingGraph_apply] using
        norm_le_pi_norm (v' σ - rankingGraph σ) (upperToOrdered e)
    exact lt_of_le_of_lt hle (hv'_near σ)
  have hu'_int : u ∈ interior (convexHull ℝ (Set.range u')) := hpert u' hu'_near
  have hspan : affineSpan ℝ (Set.range u') = ⊤ := by
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hu'_int)
    rw [eq_top_iff]
    intro y _
    by_cases hyu : y = u
    · subst hyu
      exact (affineSpan_convexHull (Set.range u')).le
        (subset_affineSpan ℝ (convexHull ℝ (Set.range u'))
          (interior_subset (s := convexHull ℝ (Set.range u')) hu'_int))
    · have hnorm_pos : 0 < ‖y - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyu)
      let t : ℝ := (r / 2) / ‖y - u‖
      have ht_pos : 0 < t := div_pos (half_pos hr_pos) hnorm_pos
      let z : UpperPair n → ℝ := u + t • (y - u)
      have hz_ball : z ∈ Metric.ball u r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : z - u = t • (y - u) := by simp [z]
        rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have hmul : (r / 2) / ‖y - u‖ * ‖y - u‖ = r / 2 :=
          div_mul_cancel₀ (r / 2) (ne_of_gt hnorm_pos)
        change t * ‖y - u‖ < r
        rw [show t * ‖y - u‖ = r / 2 from hmul]
        linarith
      have hz_span : z ∈ affineSpan ℝ (Set.range u') :=
        (affineSpan_convexHull (Set.range u')).le
          (subset_affineSpan ℝ (convexHull ℝ (Set.range u'))
            (interior_subset (s := convexHull ℝ (Set.range u')) (hr_ball hz_ball)))
      have hu_span : u ∈ affineSpan ℝ (Set.range u') :=
        (affineSpan_convexHull (Set.range u')).le
          (subset_affineSpan ℝ (convexHull ℝ (Set.range u'))
            (interior_subset (s := convexHull ℝ (Set.range u')) hu'_int))
      have hdir : t • (y - u) ∈ (affineSpan ℝ (Set.range u')).direction := by
        have h := AffineSubspace.vsub_mem_direction hz_span hu_span
        simpa [z, vsub_eq_sub] using h
      have hdir_y : y - u ∈ (affineSpan ℝ (Set.range u')).direction := by
        have hsmul := (affineSpan ℝ (Set.range u')).direction.smul_mem t⁻¹ hdir
        rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt ht_pos), one_smul] at hsmul
      simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hdir_y hu_span
  rw [Convex.mem_interior_convexHull_range_iff hspan] at hu'_int
  rcases hu'_int with ⟨c, hc_pos, hc_sum, hc_eq⟩
  rw [Convex.mem_intrinsicInterior_convexHull_range_iff]
  refine ⟨c, hc_pos, hc_sum, ?_⟩
  ext e
  by_cases hlt : e.1.1 < e.1.2
  · have h1 := congrFun hc_eq ⟨e.1, hlt⟩
    simpa [u', u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, upperToOrdered_mk] using h1
  · have hgt : e.1.2 < e.1.1 := lt_of_le_of_ne (not_lt.mp hlt) e.2.symm
    have h1 := congrFun hc_eq ⟨(e.1.2, e.1.1), hgt⟩
    have hskew_x : linearOrderingGraph w e + linearOrderingGraph w (swapOrderedPair e) = 1 := by
      simp only [linearOrderingGraph_apply]
      have hflip : ∀ σ : Equiv.Perm (Fin n),
          rankingGraph σ (swapOrderedPair e) = 1 - rankingGraph σ e := by
        intro σ
        have := rankingGraph_flip σ e
        linarith
      simp_rw [hflip, mul_sub, mul_one, Finset.sum_sub_distrib, hw_sum]
      ring
    have hskew_c : (∑ σ, c σ • v' σ) e + (∑ σ, c σ • v' σ) (swapOrderedPair e) = 1 := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
      have hterm : ∀ σ, c σ * v' σ e + c σ * v' σ (swapOrderedPair e) = c σ := fun σ => by
        rw [← mul_add, hv'_skew σ e, mul_one]
      simp_rw [hterm, hc_sum]
    have hup : upperToOrdered ⟨(e.1.2, e.1.1), hgt⟩ = swapOrderedPair e := by
      ext <;> simp [upperToOrdered_val]
    have hswap_eq : (∑ σ, c σ • v' σ) (swapOrderedPair e) =
        linearOrderingGraph w (swapOrderedPair e) := by
      have h1' := h1
      simp only [u', u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1'
      rw [hup] at h1'
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1'
    linarith

/-- Counterexample for off-affine perturbations in $\mathbb{R}^{n(n-1)}$ (`n ≥ 2`):
arbitrary `ε`-perturbations `v'` in `OrderedPair n → ℝ` can shift the affine hull off the
polytope, so `x ∈ openLinearOrderingPolytope n` need not remain in
`closure (convexHull ℝ (Set.range v'))` for a fixed `ε > 0`. -/
theorem offAffine_perturbation_counterexample {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (x : OrderedPair n → ℝ) (v' : Equiv.Perm (Fin n) → (OrderedPair n → ℝ)),
      x ∈ openLinearOrderingPolytope n ∧
      (∀ σ, ‖v' σ - rankingGraph σ‖ < ε) ∧
      x ∉ closure (convexHull ℝ (Set.range v')) := by
  have : NeZero n := ⟨by omega⟩
  let N : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let w : Equiv.Perm (Fin n) → ℝ := fun _ => 1 / N
  have hw_pos : ∀ σ, 0 < w σ := fun _ => div_pos zero_lt_one hN_pos
  have hw_sum : ∑ σ : Equiv.Perm (Fin n), w σ = 1 := by
    simp [w, N]
  let x : OrderedPair n → ℝ := linearOrderingGraph w
  let v' : Equiv.Perm (Fin n) → (OrderedPair n → ℝ) := fun σ e => rankingGraph σ e + ε / 2
  refine ⟨x, v', ?_, ?_, ?_⟩
  · rw [mem_openLinearOrderingPolytope_iff_pos_weights]
    exact ⟨w, hw_pos, hw_sum, rfl⟩
  · intro σ
    rw [pi_norm_lt_iff hε]
    intro e
    have hsub : (v' σ - rankingGraph σ) e = ε / 2 := by simp [v']
    rw [hsub, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith
  · let e₀ : OrderedPair n :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by intro h; have := congrArg Fin.val h; simp at this⟩
    let H : Set (OrderedPair n → ℝ) := {f | f e₀ + f (swapOrderedPair e₀) = 1 + ε}
    have hH_closed : IsClosed H :=
      isClosed_eq ((continuous_apply e₀).add (continuous_apply (swapOrderedPair e₀)))
        continuous_const
    have hH_conv : Convex ℝ H := by
      intro f₁ hf₁ f₂ hf₂ a b _ _ hab
      change (a • f₁ + b • f₂) e₀ + (a • f₁ + b • f₂) (swapOrderedPair e₀) = 1 + ε
      have hf1' : f₁ e₀ + f₁ (swapOrderedPair e₀) = 1 + ε := hf₁
      have hf2' : f₂ e₀ + f₂ (swapOrderedPair e₀) = 1 + ε := hf₂
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * f₁ e₀ + b * f₂ e₀ + (a * f₁ (swapOrderedPair e₀) + b * f₂ (swapOrderedPair e₀))
          = a * (f₁ e₀ + f₁ (swapOrderedPair e₀)) + b * (f₂ e₀ + f₂ (swapOrderedPair e₀)) := by ring
        _ = a * (1 + ε) + b * (1 + ε) := by rw [hf1', hf2']
        _ = (a + b) * (1 + ε) := by ring
        _ = 1 + ε := by rw [hab, one_mul]
    have hv'_H : Set.range v' ⊆ H := by
      rintro _ ⟨σ, rfl⟩
      change v' σ e₀ + v' σ (swapOrderedPair e₀) = 1 + ε
      simp only [v']
      have hflip := rankingGraph_flip σ e₀
      linarith
    have hcl_H : closure (convexHull ℝ (Set.range v')) ⊆ H :=
      closure_minimal (convexHull_min hv'_H hH_conv) hH_closed
    intro hx_cl
    have hx_H : x e₀ + x (swapOrderedPair e₀) = 1 + ε := hcl_H hx_cl
    have hx_skew : x e₀ + x (swapOrderedPair e₀) = 1 := by
      simp only [x, linearOrderingGraph_apply]
      have hflip : ∀ σ : Equiv.Perm (Fin n),
          rankingGraph σ (swapOrderedPair e₀) = 1 - rankingGraph σ e₀ := by
        intro σ
        have := rankingGraph_flip σ e₀
        linarith
      simp_rw [hflip, mul_sub, mul_one, Finset.sum_sub_distrib, hw_sum]
      ring
    linarith

/-- For `n ≥ 2`, `linearOrderingPolytope n` has empty topological interior in the
$n(n-1)$-dimensional ambient space `OrderedPair n → ℝ` (it lies in the proper affine subspace
`f e + f (swapOrderedPair e) = 1`), explaining why Appendix A's interior half-space formulation
passes to the full-dimensional upper-triangular chart `UpperPair n → ℝ`. -/
theorem interior_linearOrderingPolytope_eq_empty {n : ℕ} (hn : 2 ≤ n) :
    interior (linearOrderingPolytope n) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro f hf
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hf)
  let e₀ : OrderedPair n :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by intro h; have := congrArg Fin.val h; simp at this⟩
  let g : OrderedPair n → ℝ := fun e => if e = e₀ then f e + r / 2 else f e
  have hg_ball : g ∈ Metric.ball f r := by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr_pos]
    intro e
    by_cases he : e = e₀
    · subst he
      change |(g - f) e₀| < r
      have hsub : (g - f) e₀ = r / 2 := by simp [g]
      rw [hsub, abs_of_pos (half_pos hr_pos)]
      exact half_lt_self hr_pos
    · simp [g, he, hr_pos]
  have hg_mem : g ∈ linearOrderingPolytope n := interior_subset (hr_ball hg_ball)
  have hf_mem : f ∈ linearOrderingPolytope n := interior_subset hf
  have hskew : ∀ y ∈ linearOrderingPolytope n, y e₀ + y (swapOrderedPair e₀) = 1 := by
    intro y hy
    rw [mem_linearOrderingPolytope_iff, mem_convexHull_iff_exists_fintype] at hy
    rcases hy with ⟨ι, _, c, z, _, hc1, hz, rfl⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
    have hterm : ∀ i : ι, c i * z i e₀ + c i * z i (swapOrderedPair e₀) = c i := by
      intro i
      rcases hz i with ⟨σ, hσ⟩
      rw [← hσ]
      have hflip := rankingGraph_flip σ e₀
      have h1 : rankingGraph σ e₀ + rankingGraph σ (swapOrderedPair e₀) = 1 := by linarith
      rw [← mul_add, h1, mul_one]
    simp_rw [hterm, hc1]
  have hne : swapOrderedPair e₀ ≠ e₀ := by
    intro h
    have h1 := congrArg (fun e : OrderedPair n => e.1.1) h
    simp [e₀] at h1
  have h1 := hskew f hf_mem
  have h2 := hskew g hg_mem
  have hg0 : g e₀ = f e₀ + r / 2 := by simp [g]
  have hg1 : g (swapOrderedPair e₀) = f (swapOrderedPair e₀) := by
    dsimp [g]
    split_ifs with h
    · exact absurd h hne
    · rfl
  rw [hg0, hg1] at h2
  linarith

/-! ### Section 4.4: Preferences can Emulate Probabilities -/

/-- Prefix expert graph $G_d^{\vec{P}}[a_1]$ obtained from `f` by fixing vertex `a₁` as the root
(`f[a₁](a₁, b) = 1`, `f[a₁](b, a₁) = 0`) while keeping `f` on all other pairs (Section 4.4,
`arxiv.tex:380-406`). -/
@[nolint defsWithUnderscore]
def prefixExpertGraph {n : ℕ} (f : OrderedPair n → ℝ) (a₁ : Fin n) : OrderedPair n → ℝ :=
  fun e => if e.1.1 = a₁ then 1 else if e.1.2 = a₁ then 0 else f e

@[simp]
theorem prefixExpertGraph_apply {n : ℕ} (f : OrderedPair n → ℝ) (a₁ : Fin n) (e : OrderedPair n) :
    prefixExpertGraph f a₁ e = if e.1.1 = a₁ then 1 else if e.1.2 = a₁ then 0 else f e := by
  unfold prefixExpertGraph; rfl

/-- Prefix convex decomposition (Equation (3), `arxiv.tex:390`): any situational expert graph
$G_u^{\vec{p}}$ decomposes as the $\vec{p}_u$-weighted convex combination of its prefix expert
graphs $G_u^{\vec{p}} = \sum_{a_1} p_u^{(a_1)} G_u^{\vec{p}}[a_1]$. -/
theorem situationalExpertGraph_eq_sum_prefix {n : ℕ} (p : PosSimplex n) :
    situationalExpertGraph p =
      ∑ a₁ : Fin n, p.1.weights a₁ • prefixExpertGraph (situationalExpertGraph p) a₁ := by
  ext e
  have hi : e.1.1 ≠ e.1.2 := e.2
  have hpi : 0 < p.1.weights e.1.1 := p.2 e.1.1
  have hpj : 0 < p.1.weights e.1.2 := p.2 e.1.2
  have hden : p.1.weights e.1.1 + p.1.weights e.1.2 ≠ 0 := by linarith
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, prefixExpertGraph_apply]
  have hsplit :
      (∑ a₁ : Fin n, p.1.weights a₁ *
        (if e.1.1 = a₁ then 1 else if e.1.2 = a₁ then 0 else situationalExpertGraph p e)) =
      p.1.weights e.1.1 * 1 + p.1.weights e.1.2 * 0 +
        ∑ a₁ ∈ (Finset.univ.erase e.1.1).erase e.1.2,
          p.1.weights a₁ * situationalExpertGraph p e := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e.1.1)]
    have hmem2 : e.1.2 ∈ Finset.univ.erase e.1.1 :=
      Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase e.1.1) _ hmem2]
    simp only [↓reduceIte, hi]
    have hrest :
        ∑ a₁ ∈ (Finset.univ.erase e.1.1).erase e.1.2,
          p.1.weights a₁ *
            (if e.1.1 = a₁ then 1 else if e.1.2 = a₁ then 0 else situationalExpertGraph p e) =
        ∑ a₁ ∈ (Finset.univ.erase e.1.1).erase e.1.2,
          p.1.weights a₁ * situationalExpertGraph p e := by
      refine Finset.sum_congr rfl fun a₁ ha₁ => ?_
      have ha1 : e.1.1 ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha₁).2).1.symm
      have ha2 : e.1.2 ≠ a₁ := (Finset.mem_erase.mp ha₁).1.symm
      simp [ha1, ha2]
    rw [hrest]
    ring
  rw [hsplit]
  have hsum_rest :
      ∑ a₁ ∈ (Finset.univ.erase e.1.1).erase e.1.2, p.1.weights a₁ =
        1 - p.1.weights e.1.1 - p.1.weights e.1.2 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun a₁ => p.1.weights a₁) (Finset.mem_univ e.1.1)
    have hmem2 : e.1.2 ∈ Finset.univ.erase e.1.1 :=
      Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ _⟩
    have h2 := Finset.add_sum_erase (Finset.univ.erase e.1.1) (fun a₁ => p.1.weights a₁) hmem2
    have htot : ∑ a₁ : Fin n, p.1.weights a₁ = 1 := posSimplex_sum_eq_one p
    linarith
  rw [← Finset.sum_mul, hsum_rest]
  simp only [situationalExpertGraph_apply, situationalOpinion_def]
  field_simp [hden]
  ring

/-- Renormalized conditional probability table $p^{[a]}_i = p_i / (1 - p_a)$ obtained by
deleting vertex `a` (`arxiv.tex:395`). -/
@[nolint defsWithUnderscore]
noncomputable def deleteVertexSimplex {m : ℕ} [NeZero m] (p : PosSimplex (m + 1))
    (a : Fin (m + 1)) : PosSimplex m :=
  ⟨mkStdSimplex (Combinatorics.deleteProb p.1.weights a)
    (fun k => le_of_lt (Combinatorics.deleteProb_pos p.2 (posSimplex_sum_eq_one p) a k))
    (Combinatorics.sum_deleteProb_eq_one p.2 (posSimplex_sum_eq_one p) a),
    by
      intro k
      simp only [mkStdSimplex_weights_apply]
      exact Combinatorics.deleteProb_pos p.2 (posSimplex_sum_eq_one p) a k⟩

theorem deleteVertexSimplex_weights_apply {m : ℕ} [NeZero m] (p : PosSimplex (m + 1))
    (a : Fin (m + 1)) (k : Fin m) :
    (deleteVertexSimplex p a).1.weights k = p.1.weights (a.succAbove k) / (1 - p.1.weights a) := by
  unfold deleteVertexSimplex
  simp only [mkStdSimplex_weights_apply, Combinatorics.deleteProb_def]

/-- The vertex-deleted situational expert graph on `Fin m` agrees with `situationalOpinion p`
off `a` (`arxiv.tex:396`). -/
theorem situationalOpinion_deleteVertexSimplex {m : ℕ} [NeZero m] (p : PosSimplex (m + 1))
    (a : Fin (m + 1)) (i j : Fin m) :
    situationalOpinion (deleteVertexSimplex p a) i j =
      situationalOpinion p (a.succAbove i) (a.succAbove j) := by
  have ha : 0 < p.1.weights a := p.2 a
  have hsum_rest : 0 < ∑ k : Fin m, p.1.weights (a.succAbove k) :=
    Finset.sum_pos (fun k _ => p.2 (a.succAbove k)) Finset.univ_nonempty
  have htot := posSimplex_sum_eq_one p
  rw [Fin.sum_univ_succAbove _ a] at htot
  have hden_ne : 1 - p.1.weights a ≠ 0 := by linarith
  have hcancel : ∀ x y : ℝ,
      (x / (1 - p.1.weights a)) / (y / (1 - p.1.weights a)) = x / y :=
    fun x y => div_div_div_cancel_right₀ hden_ne x y
  simp only [situationalOpinion_def, deleteVertexSimplex, mkStdSimplex_weights_apply,
    Combinatorics.deleteProb_def]
  rw [← add_div, hcancel]

/-- Plackett–Luce representation of a situational expert graph (Section 4.4,
`arxiv.tex:386-416`): every situational expert graph $G_u^{\vec{p}}$ equals the linear ordering
graph $H_w$ generated by the strictly positive Plackett–Luce ranking distribution
`w = plackettLuceWeight p.weights`. (`NeZero n` follows automatically from `p : PosSimplex n`.) -/
theorem situationalExpertGraph_eq_plackettLuce_LOG {n : ℕ} (p : PosSimplex n) :
    let w := Combinatorics.plackettLuceWeight p.1.weights
    (∀ σ, 0 < w σ) ∧
      ∑ σ, w σ = 1 ∧
      (∀ σ, w σ = (∏ i : Fin n, p.1.weights i) /
        ∏ i : Fin n, (1 - ∑ j ∈ Finset.Iio i, p.1.weights (σ j))) ∧
      linearOrderingGraph w = situationalExpertGraph p := by
  have : NeZero n := ⟨fun h => by
    subst h
    have htot := posSimplex_sum_eq_one p
    simp at htot⟩
  refine ⟨fun σ => Combinatorics.plackettLuceWeight_pos p.2 (posSimplex_sum_eq_one p) σ,
    Combinatorics.sum_plackettLuceWeight_eq_one p.2 (posSimplex_sum_eq_one p),
    fun σ => Combinatorics.plackettLuceWeight_eq_prod_div_sum p.1.weights σ, ?_⟩
  ext e
  simp only [linearOrderingGraph_apply, rankingGraph_apply, mul_ite, mul_one, mul_zero,
    situationalExpertGraph_apply, situationalOpinion_def]
  exact Combinatorics.sum_plackettLuceWeight_rank_lt_eq p.2 (posSimplex_sum_eq_one p) e.2

/-- Supplementary concrete witness comparing the exact Plackett–Luce weight at `n = 2`,
`p = (1/3, 2/3)`, `σ = 1` (`1/3`) against an unsummed-complement power denominator (`3/2`). -/
theorem eq_rankingweights_index_shift_counterexample :
    let p : Fin 2 → ℝ := fun i => if i.val = 0 then 1 / 3 else 2 / 3
    Combinatorics.plackettLuceWeight p 1 = 1 / 3 ∧
      (∏ i : Fin 2, p i) / (∏ i : Fin 2, (1 - p i) ^ (2 - i.val)) = 3 / 2 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · simp only [Combinatorics.plackettLuceWeight_def, Fin.prod_univ_two, Equiv.Perm.coe_one, id_eq]
    have h0 : Finset.Iio (0 : Fin 2) = ∅ := rfl
    have h1 : Finset.Iio (1 : Fin 2) = {0} := by decide
    simp only [h0, h1, Finset.sum_empty, Finset.sum_singleton]
    norm_num
  · simp only [Fin.prod_univ_two]
    norm_num

/-- Lemma 10 (Section 4.4, `arxiv.tex:373-376`): every aggregate expert graph of strictly
positive distributions lies in the open linear ordering polytope $\mathrm{Co}(\mathcal{A})$. -/
theorem expertGraphSet_subset_openLinearOrderingPolytope {n : ℕ} [NeZero n] :
    expertGraphSet n ⊆ openLinearOrderingPolytope n := by
  intro f hf
  rw [mem_expertGraphSet_iff, isExpertGraph_iff] at hf
  rcases hf with ⟨k, d, P, rfl⟩
  have hk_ne : k ≠ 0 := by
    rintro rfl
    have htot := Convexity.StdSimplex.total_of_fintype d
    simp at htot
  have : NeZero k := ⟨hk_ne⟩
  let w : Equiv.Perm (Fin n) → ℝ :=
    fun σ => ∑ u : Fin k, d.weights u * Combinatorics.plackettLuceWeight (P u).1.weights σ
  rw [mem_openLinearOrderingPolytope_iff_pos_weights]
  refine ⟨w, ?_, ?_, ?_⟩
  · intro σ
    obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Fin k, 0 < d.weights u₀ := by
      by_contra hcon
      push Not at hcon
      have hsum0 : ∑ u : Fin k, d.weights u ≤ 0 := Finset.sum_nonpos (fun u _ => hcon u)
      have htot := Convexity.StdSimplex.total_of_fintype d
      linarith
    refine Finset.sum_pos' (fun u _ => mul_nonneg (Convexity.StdSimplex.weights_nonneg u)
      (Combinatorics.plackettLuceWeight_nonneg (P u).2 (posSimplex_sum_eq_one (P u)) σ))
      ⟨u₀, Finset.mem_univ u₀, mul_pos hu₀
        (Combinatorics.plackettLuceWeight_pos (P u₀).2 (posSimplex_sum_eq_one (P u₀)) σ)⟩
  · simp only [w]
    rw [Finset.sum_comm]
    have hinner : ∀ u : Fin k,
        (∑ σ : Equiv.Perm (Fin n),
          d.weights u * Combinatorics.plackettLuceWeight (P u).1.weights σ) =
        d.weights u := by
      intro u
      rw [← Finset.mul_sum,
        Combinatorics.sum_plackettLuceWeight_eq_one (P u).2 (posSimplex_sum_eq_one (P u)), mul_one]
    simp_rw [hinner, Convexity.StdSimplex.total_of_fintype]
  · ext e
    simp only [linearOrderingGraph_apply, w, Finset.sum_mul, expertGraph_apply,
      aggregateOpinion_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hpl := (situationalExpertGraph_eq_plackettLuce_LOG (P u)).2.2.2
    have hple := congrFun hpl e
    simp only [linearOrderingGraph_apply, situationalExpertGraph_apply] at hple
    simp_rw [mul_assoc, ← Finset.mul_sum, hple]

/-! ### Main Equivalence Theorem (Section 4.2, Theorem 7) -/

/-- Theorem 7 (Section 4.2, `arxiv.tex:330-332`, interior formulation): for `n ≥ 1` (`[NeZero n]`),
the set $\mathcal{G}$ of all aggregate expert graphs of strictly positive distributions coincides
with the open linear ordering polytope $\mathrm{Co}(\mathcal{A})$. -/
theorem expertGraphSet_eq_openLinearOrderingPolytope (n : ℕ) [NeZero n] :
    expertGraphSet n = openLinearOrderingPolytope n :=
  Set.Subset.antisymm expertGraphSet_subset_openLinearOrderingPolytope
    openLinearOrderingPolytope_subset_expertGraphSet

/-- Theorem 7 (Section 4.2, `arxiv.tex:330-332`, closed-hull formulation): for `n ≥ 1`,
the topological closure $\overline{\mathrm{Co}}(\mathcal{B}_{\mathrm{pos}})$ of the expert graph
set coincides with the closed linear ordering polytope $\overline{\mathrm{Co}}(\mathcal{A})$. -/
theorem closure_expertGraphSet_eq_linearOrderingPolytope (n : ℕ) [NeZero n] :
    closure (expertGraphSet n) = linearOrderingPolytope n := by
  apply Set.Subset.antisymm
  · have hclosed : IsClosed (linearOrderingPolytope n) := by
      rw [linearOrderingPolytope_def]
      exact ((Set.finite_range (rankingGraph (n := n))).isCompact_convexHull ℝ).isClosed
    refine closure_minimal ?_ hclosed
    rw [expertGraphSet_eq_openLinearOrderingPolytope]
    intro f hf
    rw [mem_openLinearOrderingPolytope_iff] at hf
    exact intrinsicInterior_subset hf
  · rw [linearOrderingPolytope_def]
    refine convexHull_min ?_ ?_
    · rintro _ ⟨σ, rfl⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨p, hp, _⟩ := almost_tournament_of_ranking σ hε
      refine ⟨situationalExpertGraph p, ?_, ?_⟩
      · rw [mem_expertGraphSet_iff, isExpertGraph_iff_mem_convexHull]
        exact subset_convexHull ℝ _ (Set.mem_range_self p)
      · rwa [dist_eq_norm, norm_sub_rev]
    · have hexp_eq :
          expertGraphSet n = convexHull ℝ (Set.range (situationalExpertGraph (n := n))) := by
        ext f; rw [mem_expertGraphSet_iff, isExpertGraph_iff_mem_convexHull]
      rw [hexp_eq]; exact (convex_convexHull ℝ _).closure

/-- Counterexample to the literal statement $\mathrm{Co}(\mathcal{A}) =
\overline{\mathrm{Co}}(\mathcal{B})$ in Theorem 7 (`arxiv.tex:331`): for every `n ≥ 2`,
the open polytope `openLinearOrderingPolytope n` is strictly smaller than
`closure (expertGraphSet n)`, witnessed by `rankingGraph 1`. -/
theorem openLinearOrderingPolytope_ne_closure_expertGraphSet {n : ℕ} (hn : 2 ≤ n) :
    openLinearOrderingPolytope n ≠ closure (expertGraphSet n) := by
  have : NeZero n := ⟨by omega⟩
  intro heq
  have hmem : rankingGraph (1 : Equiv.Perm (Fin n)) ∈ closure (expertGraphSet n) := by
    rw [closure_expertGraphSet_eq_linearOrderingPolytope, mem_linearOrderingPolytope_iff]
    exact subset_convexHull ℝ _ (Set.mem_range_self 1)
  rw [← heq, mem_openLinearOrderingPolytope_iff_pos_weights] at hmem
  rcases hmem with ⟨w, hw_pos, hw_sum, hweq⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let e₀ : OrderedPair n :=
    ⟨(i₀, i₁), by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this⟩
  have hr1 : rankingGraph (1 : Equiv.Perm (Fin n)) e₀ = 1 := by
    have hlt : (1 : Equiv.Perm (Fin n)).symm i₀ < (1 : Equiv.Perm (Fin n)).symm i₁ := by
      change (0 : ℕ) < 1; omega
    simp [rankingGraph_apply, e₀, hlt]
  let τ : Equiv.Perm (Fin n) := Equiv.swap i₀ i₁
  have hrτ : rankingGraph τ e₀ = 0 := by
    have hlt : ¬ τ.symm i₀ < τ.symm i₁ := by
      rw [Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact not_lt.mpr (le_of_lt (show i₀ < i₁ by simp [Fin.lt_def, i₀, i₁]))
    simp [rankingGraph_apply, e₀, hlt]
  have heval := congrFun hweq e₀
  rw [linearOrderingGraph_apply, hr1] at heval
  have hle : ∑ σ : Equiv.Perm (Fin n), w σ * rankingGraph σ e₀ ≤
      (∑ σ : Equiv.Perm (Fin n), w σ) - w τ := by
    have hsplit1 := Finset.add_sum_erase Finset.univ
      (fun σ : Equiv.Perm (Fin n) => w σ * rankingGraph σ e₀) (Finset.mem_univ τ)
    have hsplit2 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ τ)
    have hrest : ∑ σ ∈ Finset.univ.erase τ, w σ * rankingGraph σ e₀ ≤
        ∑ σ ∈ Finset.univ.erase τ, w σ := by
      refine Finset.sum_le_sum fun σ _ => ?_
      have hrg : rankingGraph σ e₀ ≤ 1 := by
        simp only [rankingGraph_apply]; split_ifs <;> norm_num
      exact mul_le_of_le_one_right (le_of_lt (hw_pos σ)) hrg
    rw [hrτ, mul_zero, zero_add] at hsplit1
    linarith
  have hpos_τ : 0 < w τ := hw_pos τ
  linarith

/-- At `n = 0`, `PosSimplex 0` is empty, so `expertGraphSet 0 = ∅`. -/
theorem expertGraphSet_zero_eq_empty : expertGraphSet 0 = ∅ := by
  ext f
  simp only [Set.mem_empty_iff_false, iff_false, mem_expertGraphSet_iff, isExpertGraph_iff]
  rintro ⟨k, d, P, _⟩
  have hk_ne : k ≠ 0 := by
    rintro rfl
    have htot := Convexity.StdSimplex.total_of_fintype d
    simp at htot
  have hp := P ⟨0, Nat.pos_of_ne_zero hk_ne⟩
  have htot := posSimplex_sum_eq_one hp
  simp at htot

/-- At `n = 0`, `Equiv.Perm (Fin 0)` is nonempty and `OrderedPair 0 → ℝ` is a subsingleton,
so `openLinearOrderingPolytope 0 = Set.univ`. -/
theorem openLinearOrderingPolytope_zero_eq_univ : openLinearOrderingPolytope 0 = Set.univ := by
  ext f
  simp only [Set.mem_univ, iff_true, mem_openLinearOrderingPolytope_iff_pos_weights]
  refine ⟨fun _ => 1, fun _ => zero_lt_one, by simp, ?_⟩
  ext e; exact Fin.elim0 e.1.1

/-- Necessity of `[NeZero n]` (`n ≥ 1`) in Lemma 8 and Theorem 7 (`arxiv.tex:330-332`, whereas
Lemma 10 holds vacuously at `n = 0` since `∅ ⊆ Set.univ`):
at `n = 0`, `expertGraphSet 0 = ∅ ≠ Set.univ = openLinearOrderingPolytope 0`. -/
theorem expertGraphSet_zero_ne_openLinearOrderingPolytope_zero :
    expertGraphSet 0 ≠ openLinearOrderingPolytope 0 := by
  rw [expertGraphSet_zero_eq_empty, openLinearOrderingPolytope_zero_eq_univ]
  intro h; exact (Set.eq_empty_iff_forall_notMem.mp h.symm 0) (Set.mem_univ 0)

/-- Counterexample for Definition 4 (`arxiv.tex:305-310`) on the closed simplex
$\triangle^n$: for `p = (1, 0, 0) ∈ \triangle^3`, `p 1 + p 2 = 0` (indeterminate `0/0`) and
under Lean's totalized division `closedSoftRankingGraph p` violates skew-symmetry and lies
outside `linearOrderingPolytope 3`. -/
theorem closedSoftRanking_zero_div_zero_counterexample :
    let p : Convexity.StdSimplex ℝ (Fin 3) :=
      mkStdSimplex (fun i : Fin 3 => if i = 0 then (1 : ℝ) else 0)
        (fun i => by fin_cases i <;> norm_num) (by simp)
    p.weights 1 + p.weights 2 = 0 ∧
      closedSoftRankingGraph p ⟨(1, 2), by decide⟩ +
        closedSoftRankingGraph p ⟨(2, 1), by decide⟩ = 0 ∧
      closedSoftRankingGraph p ∉ linearOrderingPolytope 3 := by
  dsimp only
  let p : Convexity.StdSimplex ℝ (Fin 3) :=
    mkStdSimplex (fun i : Fin 3 => if i = 0 then (1 : ℝ) else 0)
      (fun i => by fin_cases i <;> norm_num) (by simp)
  refine ⟨by simp, ?_, ?_⟩
  · simp [closedSoftRankingGraph_apply, closedSoftRanking_def]
  · intro hmem
    rw [mem_linearOrderingPolytope_iff, mem_convexHull_iff_exists_fintype] at hmem
    rcases hmem with ⟨ι, _, c, z, _, hc1, hz, hcomb⟩
    let e12 : OrderedPair 3 := ⟨(1, 2), by decide⟩
    let e21 : OrderedPair 3 := ⟨(2, 1), by decide⟩
    have hsum1 : (∑ i : ι, c i • z i) e12 + (∑ i : ι, c i • z i) e21 = 1 := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
      have hterm : ∀ i : ι, c i * z i e12 + c i * z i e21 = c i := fun i => by
        rcases hz i with ⟨σ, hσ⟩; rw [← hσ]
        have hflip := rankingGraph_flip σ e12
        have hswap : swapOrderedPair e12 = e21 := by ext <;> simp [e12, e21]
        rw [hswap] at hflip
        have h1 : rankingGraph σ e12 + rankingGraph σ e21 = 1 := by linarith
        rw [← mul_add, h1, mul_one]
      simp_rw [hterm, hc1]
    have hcomb1 := congrFun hcomb e12; have hcomb2 := congrFun hcomb e21
    have hzero : closedSoftRankingGraph p e12 + closedSoftRankingGraph p e21 = 0 := by
      simp [p, e12, e21, closedSoftRankingGraph_apply, closedSoftRanking_def]
    linarith

/-- Counterexample for closed-simplex boundary distributions avoiding `0/0`: for every
`n ≥ 2`, the distribution `p = (0, 1/(n-1), ..., 1/(n-1))` satisfies `p i + p j ≠ 0` for all
distinct `i ≠ j`, yet `closedSoftRankingGraph p ∉ openLinearOrderingPolytope n`, refuting
Lemma 10 ($\mathrm{Co}(\mathcal{B}) \subseteq \mathrm{Co}(\mathcal{A})$) on the closed
simplex. -/
theorem closedSoftRanking_boundary_notMem_openLOP {n : ℕ} (hn : 2 ≤ n) :
    ∃ p : Convexity.StdSimplex ℝ (Fin n),
      (∀ e : OrderedPair n, p.weights e.1.1 + p.weights e.1.2 ≠ 0) ∧
      closedSoftRankingGraph p ∉ openLinearOrderingPolytope n := by
  have hm_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let w : Fin n → ℝ := fun i => if i.val = 0 then 0 else 1 / ((n : ℝ) - 1)
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    dsimp [w]; split_ifs <;> [exact le_rfl; exact div_nonneg zero_le_one hm_pos.le]
  have hw1 : ∑ i : Fin n, w i = 1 := by
    let i₀ : Fin n := ⟨0, by omega⟩
    have hsplit := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀)
    have hi0 : w i₀ = 0 := by simp [w, i₀]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, w i =
        ∑ _i ∈ Finset.univ.erase i₀, (1 / ((n : ℝ) - 1)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i.val ≠ 0 := fun hv => (Finset.mem_erase.mp hi).1 (Fin.ext hv)
      simp [w, hne]
    rw [hi0, zero_add, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one] at hsplit
    rw [← hsplit, mul_one_div, div_self (ne_of_gt hm_pos)]
  let p : Convexity.StdSimplex ℝ (Fin n) := mkStdSimplex w hw0 hw1
  refine ⟨p, ?_, ?_⟩
  · intro e
    have hne : e.1.1 ≠ e.1.2 := e.2
    have hpos_of_ne0 : ∀ i : Fin n, i.val ≠ 0 → 0 < p.weights i := fun i hi => by
      simp only [p, mkStdSimplex_weights_apply, w, hi, ↓reduceIte]; exact div_pos zero_lt_one hm_pos
    by_cases h1 : e.1.1.val = 0
    · have h2 : e.1.2.val ≠ 0 := fun hv => hne (Fin.ext (h1.trans hv.symm))
      have hp1 : 0 ≤ p.weights e.1.1 := Convexity.StdSimplex.weights_nonneg _
      have hp2 : 0 < p.weights e.1.2 := hpos_of_ne0 _ h2
      linarith
    · have hp1 : 0 < p.weights e.1.1 := hpos_of_ne0 _ h1
      have hp2 : 0 ≤ p.weights e.1.2 := Convexity.StdSimplex.weights_nonneg _
      linarith
  · intro hmem
    rw [mem_openLinearOrderingPolytope_iff_pos_weights] at hmem
    rcases hmem with ⟨c, hc_pos, _, hceq⟩
    let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
    let e₀ : OrderedPair n :=
      ⟨(i₀, i₁), by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this⟩
    have heval := congrFun hceq e₀
    have h0 : closedSoftRankingGraph p e₀ = 0 := by
      simp [p, e₀, i₀, w, closedSoftRankingGraph_apply, closedSoftRanking_def]
    have hpos_sum : 0 < linearOrderingGraph c e₀ := by
      rw [linearOrderingGraph_apply]
      have hterm_nonneg : ∀ σ : Equiv.Perm (Fin n), 0 ≤ c σ * rankingGraph σ e₀ := fun σ =>
        mul_nonneg (le_of_lt (hc_pos σ)) (by simp only [rankingGraph_apply]; split_ifs <;> norm_num)
      have hr1 : rankingGraph (1 : Equiv.Perm (Fin n)) e₀ = 1 := by
        have hlt : (1 : Equiv.Perm (Fin n)).symm i₀ < (1 : Equiv.Perm (Fin n)).symm i₁ := by
          change (0 : ℕ) < 1; omega
        simp [rankingGraph_apply, e₀, hlt]
      exact Finset.sum_pos' (fun σ _ => hterm_nonneg σ)
        ⟨1, Finset.mem_univ 1, by rw [hr1, mul_one]; exact hc_pos 1⟩
    linarith

/-- Sharp closed-simplex inclusion: every categorical distribution `p : Convexity.StdSimplex ℝ
(Fin n)` without `0/0` pairs (`∀ e, p.weights e.1.1 + p.weights e.1.2 ≠ 0`) generates a graph in
the closed linear ordering polytope `linearOrderingPolytope n`. -/
theorem closedSoftRankingGraph_mem_linearOrderingPolytope {n : ℕ}
    (p : Convexity.StdSimplex ℝ (Fin n))
    (hp : ∀ e : OrderedPair n, p.weights e.1.1 + p.weights e.1.2 ≠ 0) :
    closedSoftRankingGraph p ∈ linearOrderingPolytope n := by
  by_cases hn0 : n = 0
  · subst hn0
    have htot := Convexity.StdSimplex.total_of_fintype p
    simp at htot
  · have : NeZero n := ⟨hn0⟩
    by_cases hpos : ∀ i : Fin n, 0 < p.weights i
    · let p' : PosSimplex n := ⟨p, hpos⟩
      have heq : closedSoftRankingGraph p = situationalExpertGraph p' :=
        closedSoftRankingGraph_posSimplex p'
      rw [heq]
      have hmem : situationalExpertGraph p' ∈ expertGraphSet n := by
        rw [mem_expertGraphSet_iff, isExpertGraph_iff_mem_convexHull]
        exact subset_convexHull ℝ _ (Set.mem_range_self p')
      have hmem_open := expertGraphSet_subset_openLinearOrderingPolytope hmem
      rw [mem_openLinearOrderingPolytope_iff] at hmem_open
      exact intrinsicInterior_subset hmem_open
    · push Not at hpos
      rcases hpos with ⟨i₀, hi₀_le⟩
      have hi₀ : p.weights i₀ = 0 := le_antisymm hi₀_le (Convexity.StdSimplex.weights_nonneg i₀)
      have hpos_ne : ∀ j : Fin n, j ≠ i₀ → 0 < p.weights j := by
        intro j hji
        have hne := hp ⟨(i₀, j), hji.symm⟩
        have hj0 : 0 ≤ p.weights j := Convexity.StdSimplex.weights_nonneg j
        rw [hi₀, zero_add] at hne
        exact lt_of_le_of_ne hj0 (Ne.symm hne)
      by_cases hn1 : n = 1
      · subst hn1
        have heq : closedSoftRankingGraph p = rankingGraph (1 : Equiv.Perm (Fin 1)) := by
          ext e
          exact absurd (Subsingleton.elim e.1.1 e.1.2) e.2
        rw [heq, mem_linearOrderingPolytope_iff]
        exact subset_convexHull ℝ _ (Set.mem_range_self 1)
      · have hn2 : 2 ≤ n := by omega
        have hclosed : IsClosed (linearOrderingPolytope n) := by
          rw [linearOrderingPolytope_def]
          exact ((Set.finite_range (rankingGraph (n := n))).isCompact_convexHull ℝ).isClosed
        rw [← hclosed.closure_eq, Metric.mem_closure_iff]
        intro δ hδ
        let S_other := Finset.univ.erase i₀
        have hS_ne : S_other.Nonempty := by
          by_cases h0 : i₀.val = 0
          · have hne : (⟨1, by omega⟩ : Fin n) ≠ i₀ := fun h => by
              have hv := congrArg Fin.val h
              change (1 : ℕ) = i₀.val at hv
              omega
            exact ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩
          · have hne : (⟨0, by omega⟩ : Fin n) ≠ i₀ := fun h => by
              have hv := congrArg Fin.val h
              change (0 : ℕ) = i₀.val at hv
              omega
            exact ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩
        let m : ℝ := S_other.inf' hS_ne p.weights
        have hm_pos : 0 < m :=
          (Finset.lt_inf'_iff hS_ne).mpr fun j hj => hpos_ne j (Finset.mem_erase.mp hj).1
        let ε : ℝ := min (1 / 2) (δ * m / 2)
        have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
        have hε_lt : ε < δ * m :=
          lt_of_le_of_lt (min_le_right _ _) (by linarith [mul_pos hδ hm_pos])
        let q_w : Fin n → ℝ := fun i => if i = i₀ then ε / (1 + ε) else p.weights i / (1 + ε)
        have h1ε_pos : 0 < 1 + ε := by linarith
        have hq0 : ∀ i, 0 ≤ q_w i := fun i => by
          dsimp [q_w]
          split_ifs
          · exact div_nonneg hε_pos.le h1ε_pos.le
          · exact div_nonneg (Convexity.StdSimplex.weights_nonneg i) h1ε_pos.le
        have hq1 : ∑ i : Fin n, q_w i = 1 := by
          have hsplit_q := Finset.add_sum_erase Finset.univ q_w (Finset.mem_univ i₀)
          have htot_p : ∑ i : Fin n, p.weights i = 1 := Convexity.StdSimplex.total_of_fintype p
          have hrest_p : ∑ i ∈ S_other, p.weights i = 1 := by
            have hsplit_p := Finset.add_sum_erase Finset.univ p.weights (Finset.mem_univ i₀)
            dsimp [S_other]
            linarith [hi₀, htot_p, hsplit_p]
          have hrest_q : ∑ i ∈ S_other, q_w i = (∑ i ∈ S_other, p.weights i) / (1 + ε) := by
            rw [div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            simp [q_w, hne, div_eq_mul_inv]
          rw [← hsplit_q]
          change q_w i₀ + ∑ i ∈ S_other, q_w i = 1
          rw [hrest_q, hrest_p]
          have hqi0 : q_w i₀ = ε / (1 + ε) := by simp [q_w]
          rw [hqi0]
          field_simp [ne_of_gt h1ε_pos]
          ring
        have hq_pos : ∀ i : Fin n, 0 < (mkStdSimplex q_w hq0 hq1).weights i := fun i => by
          rw [mkStdSimplex_weights_apply]
          dsimp [q_w]
          split_ifs with hi
          · exact div_pos hε_pos h1ε_pos
          · exact div_pos (hpos_ne i hi) h1ε_pos
        let q : PosSimplex n := ⟨mkStdSimplex q_w hq0 hq1, hq_pos⟩
        refine ⟨situationalExpertGraph q, ?_, ?_⟩
        · have hmem : situationalExpertGraph q ∈ expertGraphSet n := by
            rw [mem_expertGraphSet_iff, isExpertGraph_iff_mem_convexHull]
            exact subset_convexHull ℝ _ (Set.mem_range_self q)
          have hmem_open := expertGraphSet_subset_openLinearOrderingPolytope hmem
          rw [mem_openLinearOrderingPolytope_iff] at hmem_open
          exact intrinsicInterior_subset hmem_open
        · rw [dist_eq_norm, pi_norm_lt_iff hδ]
          intro e
          have hne_e : e.1.1 ≠ e.1.2 := e.2
          simp only [Pi.sub_apply, Real.norm_eq_abs, situationalExpertGraph_apply,
            situationalOpinion_def, closedSoftRankingGraph_apply, closedSoftRanking_def]
          have hqw : ∀ i : Fin n, q.1.weights i = q_w i := fun i => by
            simp only [q, mkStdSimplex_weights_apply]
          rw [hqw, hqw]
          by_cases ha : e.1.1 = i₀
          · have hb : e.1.2 ≠ i₀ := by rw [← ha]; exact hne_e.symm
            have hpb : 0 < p.weights e.1.2 := hpos_ne e.1.2 hb
            have hmb : m ≤ p.weights e.1.2 :=
              Finset.inf'_le p.weights (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩)
            have hleft : q_w e.1.1 / (q_w e.1.1 + q_w e.1.2) = ε / (ε + p.weights e.1.2) := by
              simp only [q_w, ha, ↓reduceIte, hb]
              rw [← add_div, div_div_div_cancel_right₀ (ne_of_gt h1ε_pos)]
            have hright : p.weights e.1.1 / (p.weights e.1.1 + p.weights e.1.2) = 0 := by
              rw [ha, hi₀, zero_div]
            rw [hleft, hright, zero_sub, abs_neg, abs_of_pos (div_pos hε_pos (by linarith))]
            calc ε / (ε + p.weights e.1.2)
                ≤ ε / p.weights e.1.2 :=
                  div_le_div_of_nonneg_left hε_pos.le hpb (by linarith)
              _ ≤ ε / m := div_le_div_of_nonneg_left hε_pos.le hm_pos hmb
              _ < δ := (div_lt_iff₀ hm_pos).mpr hε_lt
          · by_cases hb : e.1.2 = i₀
            · have hpa : 0 < p.weights e.1.1 := hpos_ne e.1.1 ha
              have hma : m ≤ p.weights e.1.1 :=
                Finset.inf'_le p.weights (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩)
              have hleft : q_w e.1.1 / (q_w e.1.1 + q_w e.1.2) =
                  p.weights e.1.1 / (p.weights e.1.1 + ε) := by
                simp only [q_w, ha, ↓reduceIte, hb]
                rw [← add_div, div_div_div_cancel_right₀ (ne_of_gt h1ε_pos)]
              have hright : p.weights e.1.1 / (p.weights e.1.1 + p.weights e.1.2) = 1 := by
                rw [hb, hi₀, add_zero, div_self (ne_of_gt hpa)]
              have hsub_eq : 1 - p.weights e.1.1 / (p.weights e.1.1 + ε) =
                  ε / (p.weights e.1.1 + ε) := by
                have hden : p.weights e.1.1 + ε ≠ 0 := by linarith
                field_simp [hden]
                ring
              rw [hleft, hright, hsub_eq, abs_of_pos (div_pos hε_pos (by linarith))]
              calc ε / (p.weights e.1.1 + ε)
                  ≤ ε / p.weights e.1.1 :=
                    div_le_div_of_nonneg_left hε_pos.le hpa (by linarith)
                _ ≤ ε / m := div_le_div_of_nonneg_left hε_pos.le hm_pos hma
                _ < δ := (div_lt_iff₀ hm_pos).mpr hε_lt
            · have heq_val : q_w e.1.1 / (q_w e.1.1 + q_w e.1.2) =
                  p.weights e.1.1 / (p.weights e.1.1 + p.weights e.1.2) := by
                simp only [q_w, ha, ↓reduceIte, hb]
                rw [← add_div, div_div_div_cancel_right₀ (ne_of_gt h1ε_pos)]
              rw [heq_val, sub_self, abs_zero]
              exact hδ

/-- Coordinate-chart version of Theorem 7 (Section 4.2, `arxiv.tex:330-332`): an edge-weight
vector `f : OrderedPair n → ℝ` is an expert graph if and only if it is skew-symmetric
(`f(i, j) + f(j, i) = 1`) and its upper-triangular restriction lies in the topological interior
of the linear ordering polytope. -/
theorem isExpertGraph_iff_mem_openUpperLinearOrderingPolytope {n : ℕ} [NeZero n]
    {f : OrderedPair n → ℝ} :
    IsExpertGraph n f ↔
      (∀ e : OrderedPair n, f e + f (swapOrderedPair e) = 1) ∧
        (fun e : UpperPair n => f (upperToOrdered e)) ∈ openUpperLinearOrderingPolytope n := by
  constructor
  · intro hf
    rw [← mem_expertGraphSet_iff, expertGraphSet_eq_openLinearOrderingPolytope,
      mem_openLinearOrderingPolytope_iff_pos_weights] at hf
    rcases hf with ⟨w, hw_pos, hw_sum, rfl⟩
    refine ⟨fun e => ?_, ?_⟩
    · simp only [linearOrderingGraph_apply]
      have hflip : ∀ σ : Equiv.Perm (Fin n),
          rankingGraph σ (swapOrderedPair e) = 1 - rankingGraph σ e := by
        intro σ
        have := rankingGraph_flip σ e
        linarith
      simp_rw [hflip, mul_sub, mul_one, Finset.sum_sub_distrib, hw_sum]
      ring
    · rw [mem_openUpperLinearOrderingPolytope_iff, upperLinearOrderingPolytope_def,
        Convex.mem_interior_convexHull_range_iff (upperRankingGraph_affineSpan_eq_top n)]
      refine ⟨w, hw_pos, hw_sum, ?_⟩
      ext e
      simp [linearOrderingGraph_apply, upperRankingGraph_apply]
  · rintro ⟨hskew, hupper⟩
    rw [mem_openUpperLinearOrderingPolytope_iff, upperLinearOrderingPolytope_def,
        Convex.mem_interior_convexHull_range_iff (upperRankingGraph_affineSpan_eq_top n)] at hupper
    rcases hupper with ⟨w, hw_pos, hw_sum, hweq⟩
    have hf_eq : linearOrderingGraph w = f := by
      ext e
      by_cases h : e.1.1 < e.1.2
      · have h1 := congrFun hweq ⟨e.1, h⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, upperRankingGraph_apply,
          upperToOrdered_mk, linearOrderingGraph_apply, rankingGraph_apply] at h1 ⊢
        exact h1
      · have hgt : e.1.2 < e.1.1 := lt_of_le_of_ne (not_lt.mp h) e.2.symm
        have h1 := congrFun hweq ⟨(e.1.2, e.1.1), hgt⟩
        have h2 := hskew e
        rw [swapOrderedPair_eq] at h2
        have hflip : ∀ σ : Equiv.Perm (Fin n),
            rankingGraph σ e = 1 - rankingGraph σ ⟨(e.1.2, e.1.1), e.2.symm⟩ := by
          intro σ
          have := rankingGraph_flip σ e
          rwa [swapOrderedPair_eq] at this
        simp only [linearOrderingGraph_apply] at h1 ⊢
        simp_rw [hflip, mul_sub, mul_one, Finset.sum_sub_distrib, hw_sum]
        rw [upperToOrdered_mk ⟨(e.1.2, e.1.1), e.2.symm⟩] at h1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, upperRankingGraph_apply,
          rankingGraph_apply] at h1 ⊢
        linarith
    rw [← mem_expertGraphSet_iff, expertGraphSet_eq_openLinearOrderingPolytope,
      mem_openLinearOrderingPolytope_iff_pos_weights]
    exact ⟨w, hw_pos, hw_sum, hf_eq⟩

/-! ### Concrete Decomposition Witnesses (Figures 2–3) -/

/-- A $3 \times 3$ cyclic probability table `(0.90, 0.09, 0.01)` illustrating a nontransitive
expert graph. -/
@[nolint defsWithUnderscore]
noncomputable def fig1ProbTable : Fin 3 → PosSimplex 3
  | 0 => ⟨mkStdSimplex
      (fun i : Fin 3 => match i.val with | 0 => 9 / 10 | 1 => 9 / 100 | _ => 1 / 100)
      (by intro i; fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num),
      by intro i; fin_cases i <;> simp⟩
  | 1 => ⟨mkStdSimplex
      (fun i : Fin 3 => match i.val with | 0 => 1 / 100 | 1 => 9 / 10 | _ => 9 / 100)
      (by intro i; fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num),
      by intro i; fin_cases i <;> simp⟩
  | 2 => ⟨mkStdSimplex
      (fun i : Fin 3 => match i.val with | 0 => 9 / 100 | 1 => 1 / 100 | _ => 9 / 10)
      (by intro i; fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num),
      by intro i; fin_cases i <;> simp⟩

theorem fig1ProbTable_weights_apply (u y : Fin 3) :
    (fig1ProbTable u).1.weights y =
      match u.val, y.val with
      | 0, 0 | 1, 1 | 2, 2 => 9 / 10
      | 0, 1 | 1, 2 | 2, 0 => 9 / 100
      | _, _ => 1 / 100 := by
  fin_cases u <;> fin_cases y <;> simp [fig1ProbTable, mkStdSimplex_weights_apply]

/-- Concrete cyclic witness: the `(0.90, 0.09, 0.01)` probability table under uniform state
distribution `(1/3, 1/3, 1/3)` yields an expert graph with exact 3-cycle edge weights
`6073 / 10010 > 1 / 2`. -/
theorem fig1_situational_EG_decomp_witness :
    let d := mkStdSimplex (fun _ : Fin 3 => (1 : ℝ) / 3)
      (fun _ => by norm_num) (by simp)
    let G := expertGraph d fig1ProbTable
    IsExpertGraph 3 G ∧
      G ⟨(0, 1), by decide⟩ = 6073 / 10010 ∧
      G ⟨(1, 2), by decide⟩ = 6073 / 10010 ∧
      G ⟨(2, 0), by decide⟩ = 6073 / 10010 := by
  dsimp only
  let d := mkStdSimplex (fun _ : Fin 3 => (1 : ℝ) / 3) (fun _ => by norm_num) (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isExpertGraph_iff]; exact ⟨3, d, fig1ProbTable, rfl⟩
  all_goals
    simp only [expertGraph_apply, aggregateOpinion_def, situationalOpinion_def,
      Fin.sum_univ_three, mkStdSimplex_weights_apply, fig1ProbTable]
    norm_num

/-- Figure 2 concrete witness: the uniform mixture
`(1/3, 1/3, 1/3)` over the three cyclic rankings `(0, 1, 2)`, `(1, 2, 0)`, and `(2, 0, 1)`
generates the `(2/3, 2/3, 2/3)` Condorcet cycle in `linearOrderingPolytope 3`. -/
theorem fig2_situational_LOG_decomp_witness :
    let r₁ : Equiv.Perm (Fin 3) := 1
    let r₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let r₃ : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
    let H := (1 / 3 : ℝ) • rankingGraph r₁ +
      (1 / 3 : ℝ) • rankingGraph r₂ + (1 / 3 : ℝ) • rankingGraph r₃
    H ∈ linearOrderingPolytope 3 ∧
      H ⟨(0, 1), by decide⟩ = 2 / 3 ∧
      H ⟨(1, 2), by decide⟩ = 2 / 3 ∧
      H ⟨(2, 0), by decide⟩ = 2 / 3 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_linearOrderingPolytope_iff]
    have hmem : ∀ r : Equiv.Perm (Fin 3),
        rankingGraph r ∈ convexHull ℝ (Set.range (rankingGraph (n := 3))) :=
      fun r => subset_convexHull ℝ _ (Set.mem_range_self r)
    have hc1 := convex_convexHull ℝ (Set.range (rankingGraph (n := 3)))
      (hmem 1) (hmem (Equiv.swap 0 1 * Equiv.swap 1 2))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have hc2 := convex_convexHull ℝ (Set.range (rankingGraph (n := 3)))
      hc1 (hmem (Equiv.swap 1 2 * Equiv.swap 0 1))
      (show (0 : ℝ) ≤ 2 / 3 by norm_num) (show (0 : ℝ) ≤ 1 / 3 by norm_num) (by norm_num)
    convert hc2 using 1
    ext e; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  all_goals
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rankingGraph_apply]
    split_ifs <;> first | contradiction | norm_num

/-- Figure 3 concrete witness: for `p = (0.5, 0.3, 0.2)`,
`situationalExpertGraph p` decomposes into `0.5 • G[0] + 0.3 • G[1] + 0.2 • G[2]` with edge
weights `(5/8, 3/5, 2/7)` and vertex-deleted sub-tables `(6/10, 4/10)`, `(5/7, 2/7)`, and
`(5/8, 3/8)`. -/
theorem fig3_eg_to_lop_decomp_witness :
    let p : PosSimplex 3 := ⟨mkStdSimplex
      (fun i : Fin 3 => match i.val with | 0 => 5 / 10 | 1 => 3 / 10 | _ => 2 / 10)
      (by intro i; fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num),
      by intro i; fin_cases i <;> simp⟩
    situationalExpertGraph p =
      (5 / 10 : ℝ) • prefixExpertGraph (situationalExpertGraph p) 0 +
      (3 / 10 : ℝ) • prefixExpertGraph (situationalExpertGraph p) 1 +
      (2 / 10 : ℝ) • prefixExpertGraph (situationalExpertGraph p) 2 ∧
    situationalExpertGraph p ⟨(0, 1), by decide⟩ = 5 / 8 ∧
    situationalExpertGraph p ⟨(1, 2), by decide⟩ = 3 / 5 ∧
    situationalExpertGraph p ⟨(2, 0), by decide⟩ = 2 / 7 ∧
    (deleteVertexSimplex p 0).1.weights 0 = 6 / 10 ∧
    (deleteVertexSimplex p 1).1.weights 0 = 5 / 7 ∧
    (deleteVertexSimplex p 2).1.weights 0 = 5 / 8 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [situationalExpertGraph_eq_sum_prefix]
    simp [Fin.sum_univ_three, add_assoc]
  · simp [situationalExpertGraph_apply, situationalOpinion_def]; norm_num
  · simp [situationalExpertGraph_apply, situationalOpinion_def]; norm_num
  · simp [situationalExpertGraph_apply, situationalOpinion_def]; norm_num
  · simp [deleteVertexSimplex, Combinatorics.deleteProb_def, Fin.succAbove]; norm_num
  · simp [deleteVertexSimplex, Combinatorics.deleteProb_def, Fin.succAbove]; norm_num
  · simp [deleteVertexSimplex, Combinatorics.deleteProb_def, Fin.succAbove]; norm_num

end

end Papers.arxiv_2311_06840
