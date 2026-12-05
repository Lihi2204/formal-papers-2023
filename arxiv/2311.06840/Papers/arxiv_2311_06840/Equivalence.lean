module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Mazaheri, Siddharth Jain, Matthew
   Cook, Jehoshua Bruck, "Omitted Labels Induce Nontransitive Paradoxes in Causality",
   arXiv:2311.06840 (v1), https://arxiv.org/abs/2311.06840. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PlackettLuce
public import PaperLib.Geometry.Convex.PolytopePerturbation
public import Papers.arxiv_2311_06840.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equivalence of Expert Graphs and the Interior of the Linear Ordering Polytope

Formalizes Section 5, Appendix A, and Figures 1–3 of `arXiv:2311.06840v1`.

## Main declarations

- **Subsection 5.1**:
  - `almost_tournament_of_ranking`: approximates any ranking
    graph $H_r$ arbitrarily closely in both sup-norm and squared $\ell_2$-distance by a
    situational expert graph $G_u^{\vec{p}}$.
  - `upperRankingGraph_affineSpan_eq_top`, `mem_openLinearOrderingPolytope_iff_pos_weights`,
    `openLinearOrderingPolytope_subset_expertGraphSet`: proves
    $\mathrm{Co}(\mathcal{H}_{\mathcal{R}}) \subseteq \mathcal{G}$ via vertex-perturbation
    stability (`Convex.exists_forall_norm_sub_lt_mem_interior_convexHull`).
- **Subsection 5.2**:
  - `prefixExpertGraph`, `situationalExpertGraph_eq_sum_prefix`: decomposes any situational
    expert graph into
    root-pinned prefix expert graphs weighted by $\vec{p}_u$.
  - `deleteVertexSimplex`, `situationalOpinion_deleteVertexSimplex`: renormalized conditional
    probability table on vertex
    deletion.
  - `situationalExpertGraph_eq_plackettLuce_LOG` (`\label{lem:situational_EG_to_ranking}`,
    Eq. `\label{eq:rankingweights}`), `expertGraphSet_subset_openLinearOrderingPolytope`:
    decomposes any situational or aggregate expert graph as a strictly
    positive convex combination of ranking graphs, proving
    $\mathcal{G} \subseteq \mathrm{Co}(\mathcal{H}_{\mathcal{R}})$.
- **Main Equivalence**:
  - `expertGraphSet_eq_openLinearOrderingPolytope`,
    `isExpertGraph_iff_mem_openUpperLinearOrderingPolytope`: proves
    $\mathcal{G} = \mathrm{Co}(\mathcal{H}_{\mathcal{R}})$.
- **Figures 1–3 Witnesses**:
  - `fig1ProbTable`, `fig1_situational_EG_decomp_witness`,
    `fig2_situational_LOG_decomp_witness`, `fig3_eg_to_lop_decomp_witness`.

## Source correspondence

Formalizes Theorem `\label{thm:LOGs_eq_EGs}`, Lemmas `\label{lem:almosttournaments}`, Definition
`\label{definition:arbitrary_face}`, Observation
`\label{observation:newprobtable}`, and Figures `\label{fig:situational_decomp}`, and
`\label{fig:eg_to_lop_decomp}` of `arXiv:2311.06840v1`.

## Formalization Notes

Documents and resolves the index-shift and unsummed-complement discrepancy in the second equality
of Eq. `\label{eq:rankingweights}` (`eq_rankingweights_index_shift_counterexample`) and proves
both the sup-norm and squared-distance bounds in `almost_tournament_of_ranking`; see
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2311_06840

public section

/-! ### Subsection 5.1: Reduction from LOGs to Expert Graphs -/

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

/-- Lemma 1: for every ranking `σ : Equiv.Perm (Fin n)` and
every `ε > 0`, there exists a positive categorical distribution `p : PosSimplex n` whose
situational expert graph approximates `rankingGraph σ` within `< ε` in both sup-norm and squared
Euclidean distance. -/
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
noncomputable def extendUpperToOrdered {n : ℕ} (u : UpperPair n → ℝ) : OrderedPair n → ℝ :=
  fun e =>
    if h : e.1.1 < e.1.2 then u ⟨e.1, h⟩
    else 1 - u ⟨(e.1.2, e.1.1), lt_of_le_of_ne (not_lt.mp h) e.2.symm⟩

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

/-- Lemma 3: every linear ordering graph in the open linear ordering
polytope $\mathrm{Co}(\mathcal{H}_{\mathcal{R}})$ is an expert graph
($\mathrm{Co}(\mathcal{H}_{\mathcal{R}}) \subseteq \mathcal{G}$). -/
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

/-! ### Subsection 5.2: Reduction from Expert Graphs to LOGs -/

/-- Definition 7 (line 362): the prefix expert graph $G_d^{\vec{P}}[a_1]$ obtained from `f` by
fixing vertex `a₁` as the root (`f[a₁](a₁, b) = 1`, `f[a₁](b, a₁) = 0`) while keeping `f` on all
other pairs. -/
def prefixExpertGraph {n : ℕ} (f : OrderedPair n → ℝ) (a₁ : Fin n) : OrderedPair n → ℝ :=
  fun e => if e.1.1 = a₁ then 1 else if e.1.2 = a₁ then 0 else f e

@[simp]
theorem prefixExpertGraph_apply {n : ℕ} (f : OrderedPair n → ℝ) (a₁ : Fin n) (e : OrderedPair n) :
    prefixExpertGraph f a₁ e = if e.1.1 = a₁ then 1 else if e.1.2 = a₁ then 0 else f e := by
  unfold prefixExpertGraph; rfl

/-- Lemma 4: any situational expert graph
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

/-- Definition 8 & Observation 3: deleting vertex `a` yields
the renormalized probability table $p[-a]_u^{(j)} = p_u^{(j)} / (1 - p_u^{(a)})$ on `Fin m`. -/
noncomputable def deleteVertexSimplex {m : ℕ} [NeZero m] (p : PosSimplex (m + 1))
    (a : Fin (m + 1)) : PosSimplex m :=
  ⟨mkStdSimplex (Combinatorics.deleteProb p.1.weights a)
    (fun k => le_of_lt (Combinatorics.deleteProb_pos p.2 (posSimplex_sum_eq_one p) a k))
    (Combinatorics.sum_deleteProb_eq_one p.2 (posSimplex_sum_eq_one p) a),
    by
      intro k
      simp only [mkStdSimplex_weights_apply]
      exact Combinatorics.deleteProb_pos p.2 (posSimplex_sum_eq_one p) a k⟩

/-- Observation 3: the vertex-deleted situational expert graph
on `Fin m` is generated by `deleteVertexSimplex p a`. -/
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

/-- Lemma 5 (`\label{lem:situational_EG_to_ranking}` and Eq. `\label{eq:rankingweights}`):
every situational expert graph $G_u^{\vec{p}}$ equals the linear ordering graph $H_w$ generated
by the strictly positive Plackett–Luce ranking distribution `w = plackettLuceWeight p.weights`. -/
theorem situationalExpertGraph_eq_plackettLuce_LOG {n : ℕ} [NeZero n] (p : PosSimplex n) :
    let w := Combinatorics.plackettLuceWeight p.1.weights
    (∀ σ, 0 < w σ) ∧
      ∑ σ, w σ = 1 ∧
      (∀ σ, w σ = (∏ i : Fin n, p.1.weights i) /
        ∏ i : Fin n, (1 - ∑ j ∈ Finset.Iio i, p.1.weights (σ j))) ∧
      linearOrderingGraph w = situationalExpertGraph p := by
  refine ⟨fun σ => Combinatorics.plackettLuceWeight_pos p.2 (posSimplex_sum_eq_one p) σ,
    Combinatorics.sum_plackettLuceWeight_eq_one p.2 (posSimplex_sum_eq_one p),
    fun σ => Combinatorics.plackettLuceWeight_eq_prod_div_sum p.1.weights σ, ?_⟩
  ext e
  simp only [linearOrderingGraph_apply, rankingGraph_apply, mul_ite, mul_one, mul_zero,
    situationalExpertGraph_apply, situationalOpinion_def]
  exact Combinatorics.sum_plackettLuceWeight_rank_lt_eq p.2 (posSimplex_sum_eq_one p) e.2

/-- Counterexample for the index-shift typo in the second equality of Eq.
`\label{eq:rankingweights}`: at `n = 2`, `p = (1/3, 2/3)`, and `σ = 1`, the true Plackett–Luce
weight is `1/3`, whereas the 0-indexed denominator $\prod_{i=0}^{n-1} (1 - p(r_i))^{n-i}$
evaluates to `3/2 ≠ 1/3`. -/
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

/-- Lemma 6: every expert graph $G_d^{\vec{P}} \in \mathcal{G}$ lies in
the open linear ordering polytope $\mathrm{Co}(\mathcal{H}_{\mathcal{R}})$. -/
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

/-! ### Main Theorem -/

/-- Theorem 1: the set $\mathcal{G}$ of all expert graphs coincides
with the open linear ordering polytope $\mathrm{Co}(\mathcal{H}_{\mathcal{R}})$. -/
theorem expertGraphSet_eq_openLinearOrderingPolytope (n : ℕ) [NeZero n] :
    expertGraphSet n = openLinearOrderingPolytope n :=
  Set.Subset.antisymm
    expertGraphSet_subset_openLinearOrderingPolytope
    openLinearOrderingPolytope_subset_expertGraphSet

/-- Coordinate-chart version of Theorem 1: an edge-weight vector `f : OrderedPair n → ℝ` is an
expert graph if and only if it is skew-symmetric (`f(i, j) + f(j, i) = 1`) and its
upper-triangular restriction lies in the topological interior of the linear ordering polytope. -/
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

/-! ### Figures 1–3 Concrete Decomposition Witnesses -/

/-- The $3 \times 3$ cyclic probability table `(0.90, 0.09, 0.01)` from Figure 1. -/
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

/-- Figure 1 concrete witness: the cyclic `(0.90, 0.09, 0.01)`
probability table under uniform state distribution `(1/3, 1/3, 1/3)` yields an expert graph
with exact 3-cycle edge weights `6073 / 10010 > 1 / 2`. -/
theorem fig1_situational_EG_decomp_witness :
    let d := mkStdSimplex (fun _ : Fin 3 => (1 : ℝ) / 3)
      (fun _ => by norm_num) (by simp)
    let G := expertGraph d fig1ProbTable
    IsExpertGraph 3 G ∧
      G ⟨(0, 1), by decide⟩ = 6073 / 10010 ∧
      G ⟨(1, 2), by decide⟩ = 6073 / 10010 ∧
      G ⟨(2, 0), by decide⟩ = 6073 / 10010 := by
  dsimp only
  let d := mkStdSimplex (fun _ : Fin 3 => (1 : ℝ) / 3)
    (fun _ => by norm_num) (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isExpertGraph_iff]
    exact ⟨3, d, fig1ProbTable, rfl⟩
  · simp only [expertGraph_apply, aggregateOpinion_def, situationalOpinion_def,
      Fin.sum_univ_three, mkStdSimplex_weights_apply, fig1ProbTable]
    norm_num
  · simp only [expertGraph_apply, aggregateOpinion_def, situationalOpinion_def,
      Fin.sum_univ_three, mkStdSimplex_weights_apply, fig1ProbTable]
    norm_num
  · simp only [expertGraph_apply, aggregateOpinion_def, situationalOpinion_def,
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
    ext e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rankingGraph_apply]
    split_ifs <;> first | contradiction | norm_num
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rankingGraph_apply]
    split_ifs <;> first | contradiction | norm_num
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rankingGraph_apply]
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
  · simp [situationalExpertGraph_apply, situationalOpinion_def]
    norm_num
  · simp [situationalExpertGraph_apply, situationalOpinion_def]
    norm_num
  · simp [situationalExpertGraph_apply, situationalOpinion_def]
    norm_num
  · simp [deleteVertexSimplex, Combinatorics.deleteProb_def, Fin.succAbove]
    norm_num
  · simp [deleteVertexSimplex, Combinatorics.deleteProb_def, Fin.succAbove]
    norm_num
  · simp [deleteVertexSimplex, Combinatorics.deleteProb_def, Fin.succAbove]
    norm_num

end

end Papers.arxiv_2311_06840
