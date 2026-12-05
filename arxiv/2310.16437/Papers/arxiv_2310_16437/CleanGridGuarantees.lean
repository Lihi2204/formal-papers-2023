module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent P. Grande, Michael T. Schaub,
   "Non-isotropic Persistent Homology: Leveraging the Metric Dependency of PH",
   arXiv:2310.16437v1, https://arxiv.org/abs/2310.16437v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16437.AnalyticExpectedShift
public import Papers.arxiv_2310_16437.GridGeometry

/-!
# Theoretical Guarantees for Clean Orthogonal Grids (Theorem 3.7)

This module formalizes Theorem 3.7 from Section 3.4 and Appendix A of
*Non-isotropic Persistent Homology: Leveraging the Metric Dependency of PH* (`arXiv:2310.16437v1`),
together with its aligned/orthogonal probing corollaries, end-to-end zero-loss consistency with
the least-squares objective of Section 3.2 (Algorithm 1), and compiling counterexamples
documenting the source discrepancies in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2310_16437.cleanGrid_dominantPeak`: unconditional Theorem 3.7 dominant-peak
  guarantee—for every probing direction $\psi$, $1 \le s \le d_2/d_1$, and every optimal quadratic
  transport plan $T$, all $(n_1 - 1)n_2$ intra-row classes have multiplicative shift $s_1$ and
  `IsUnweightedPeak ms s_1`.
- `Papers.arxiv_2310_16437.cleanGrid_twoPeaks`: sharp Theorem 3.7 two-peak guarantee under the
  exact necessary-and-sufficient no-diagonal-shortcut bound
  $2(s^2 - 1) d_2 |\cos(\psi - \varphi)\sin(\psi - \varphi)| \le s_1^2 d_1$.
- `Papers.arxiv_2310_16437.cleanGrid_aligned_peaks`,
  `Papers.arxiv_2310_16437.cleanGrid_ortho_peaks`: aligned ($\psi = \varphi$, max at $s$) and
  orthogonal ($\psi = \varphi + \pi/2$, max at $1$) corollaries of Theorem 3.7.
- `Papers.arxiv_2310_16437.cleanGrid_niphLeastSquaresObjective_eq_zero`: end-to-end consistency
  showing the NIPH least-squares objective of Algorithm 1 vanishes at the true grid parameters.
- `Papers.arxiv_2310_16437.cleanGrid_secondPeak_counterexample`,
  `Papers.arxiv_2310_16437.cleanGrid_smallScale_counterexample`: counterexamples showing why
  `NoDiagonalShortcut` and $s \ge 1$ are required in Theorem 3.7.

## Source correspondence

- Section 3.4 & Appendix A: `cleanGrid_dominantPeak`,
  `cleanGrid_twoPeaks`, `cleanGrid_aligned_peaks`, `cleanGrid_ortho_peaks`.
- Section 3.2 & Appendix D.1: `cleanGrid_niphLeastSquaresObjective_eq_zero`.

## Formalization Notes

See `README.md#formalization-notes`: in Theorem 3.7, the dominant
peak at $s_1$ with weight $(n_1 - 1)n_2$ and the aligned/orthogonal corollaries hold under
$1 \le s \le d_2/d_1$, whereas the second peak at $s_2$ with weight $n_2 - 1$ fails at oblique
angles whenever $2(s^2 - 1) d_2 |\cos(\psi - \varphi)\sin(\psi - \varphi)| > s_1^2 d_1$ due to
shorter diagonal inter-row edges (`cleanGrid_secondPeak_counterexample`), and the proof's implicit
lower bound $s \ge 1$ is also required (`cleanGrid_smallScale_counterexample`).
-/

public section

namespace Papers.arxiv_2310_16437

open scoped InnerProductSpace RealInnerProductSpace
open SimpleGraph

/-! ### Theorem 3.7: Multiplicative Shift Peaks on Clean Orthogonal Grids -/

section CleanGridTheorems

private lemma card_filter_lt_eq {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter fun i : Fin m ↦ i.1 < k).card = k := by
  have hbij : (Finset.univ.filter fun i : Fin m ↦ i.1 < k).card =
      (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij
      (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := k)) h))
      (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
  simpa using hbij

private lemma card_filter_ge_eq {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter fun i : Fin m ↦ k ≤ i.1).card = m - k := by
  have hpart := Finset.card_filter_add_card_filter_not
    (p := fun i : Fin m ↦ i.1 < k) (s := Finset.univ)
  have hnot : (Finset.univ.filter fun i : Fin m ↦ ¬ i.1 < k) =
      (Finset.univ.filter fun i : Fin m ↦ k ≤ i.1) := by
    ext i; simp [not_lt]
  rw [hnot, card_filter_lt_eq hk, Finset.card_univ, Fintype.card_fin] at hpart
  omega

/-- **Unconditional dominant peak on clean orthogonal grids**: for every $n_1 \times n_2$
orthogonal grid ($n_1, n_2 \ge 2$, $0 < d_1 < d_2$), every orientation $\varphi$, every probing
direction $\psi$, every scaling factor $1 \le s \le d_2 / d_1$, and every optimal quadratic
bistochastic transport plan $T$ between the unique unscaled and scaled $0$-dimensional VR death
spectra $\delta, \delta'$, all $(n_1 - 1)n_2$ intra-row classes experience multiplicative shift
$s_1 = \sqrt{(s^2 - 1)\cos^2(\psi - \varphi) + 1}$, and $s_1$ is a global maximum peak
(`IsUnweightedPeak`) with mass at least $(n_1 - 1)n_2$. -/
theorem cleanGrid_dominantPeak {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (φ ψ : ℝ) {d₁ d₂ s : ℝ} (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂)
    (hs1 : 1 ≤ s) (hs : s ≤ d₂ / d₁)
    {δ δ' : Fin (Fintype.card (Fin n₁ × Fin n₂) - 1) → ℝ}
    (hδ : IsZeroDeathSpectrum (gridDist n₁ n₂ φ d₁ d₂) δ)
    (hδ' : IsZeroDeathSpectrum (scaledGridDist n₁ n₂ φ d₁ d₂ ψ s) δ')
    {T : Fin (Fintype.card (Fin n₁ × Fin n₂) - 1) →
      Fin (Fintype.card (Fin n₁ × Fin n₂) - 1) → ℝ}
    (hT : IsOptimalBistochasticPlan δ δ' T) :
    let ms := multDeathShift T δ δ'
    (∀ i, i.1 < (n₁ - 1) * n₂ → ms i = gridShift1 s ψ φ) ∧
      (n₁ - 1) * n₂ ≤ unweightedShiftMass ms (gridShift1 s ψ φ) ∧
      IsUnweightedPeak ms (gridShift1 s ψ φ) := by
  classical
  have hs0 : 0 < s := by linarith
  have hd₂ : 0 < d₂ := hd₁.trans hd₁₂
  let m := Fintype.card (Fin n₁ × Fin n₂) - 1
  have hcard_prod : Fintype.card (Fin n₁ × Fin n₂) = n₁ * n₂ := by simp
  have hcard_pos : 1 ≤ Fintype.card (Fin n₁ × Fin n₂) := by rw [hcard_prod]; nlinarith
  have hm_succ : m + 1 = Fintype.card (Fin n₁ × Fin n₂) := by omega
  let k₁ := (n₁ - 1) * n₂
  have hsplit : k₁ + (n₂ - 1) = m := grid_index_split hn₁ hn₂
  have hk1_pos : 0 < k₁ := Nat.mul_pos (by omega) (by omega)
  have hk1_lt : k₁ < m := by omega
  have hδ_eq : δ = twoStepSpectrum n₁ n₂ d₁ d₂ :=
    hδ.eq (isZeroDeathSpectrum_gridDist hn₁ hn₂ φ hd₁ hd₁₂)
  have hs1d1_pos : 0 < gridShift1 s ψ φ * d₁ := mul_pos (gridShift1_pos hs0 ψ φ) hd₁
  have hδ'_ge : ∀ i : Fin m, gridShift1 s ψ φ * d₁ ≤ δ' i := by
    intro i
    by_contra hlt
    push Not at hlt
    have hr_ge : 0 ≤ δ' i :=
      ((hδ'.pos fun _ _ hne ↦ lt_of_lt_of_le hs1d1_pos
        (scaledGridDist_distinct_ge hd₁ hd₁₂ hs1 hs hne)) i).le
    have hbot : vrThresholdGraph (scaledGridDist n₁ n₂ φ d₁ d₂ ψ s) (δ' i) = ⊥ := by
      ext p q
      simp only [vrThresholdGraph_adj_iff, bot_adj, iff_false, not_and]
      intro hne hle _
      linarith [scaledGridDist_distinct_ge (n₁ := n₁) (n₂ := n₂) (φ := φ) (ψ := ψ)
        hd₁ hd₁₂ hs1 hs hne]
    have hbetti : vrBettiZero (scaledGridDist n₁ n₂ φ d₁ d₂ ψ s) (δ' i) =
        Fintype.card (Fin n₁ × Fin n₂) := by
      rw [vrBettiZero_def, hbot, ← Nat.card_eq_fintype_card]
      let f : (Fin n₁ × Fin n₂) → (⊥ : SimpleGraph (Fin n₁ × Fin n₂)).ConnectedComponent :=
        fun x ↦ (⊥ : SimpleGraph (Fin n₁ × Fin n₂)).connectedComponentMk x
      have hbij : Function.Bijective f :=
        ⟨fun _ _ h ↦ reachable_bot.mp (ConnectedComponent.eq.mp h), fun c ↦ c.exists_rep⟩
      exact Nat.card_congr (Equiv.ofBijective f hbij).symm
    have hspec : vrBettiZero (scaledGridDist n₁ n₂ φ d₁ d₂ ψ s) (δ' i) =
        1 + (Finset.univ.filter fun j : Fin m ↦ δ' i < δ' j).card := hδ'.2.2 (δ' i) hr_ge
    rw [hbetti] at hspec
    have hsub : (Finset.univ.filter fun j : Fin m ↦ δ' i < δ' j) ⊆ Finset.univ.erase i := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_erase]
      exact ⟨fun h ↦ by subst h; exact lt_irrefl _ hj.2, Finset.mem_univ j⟩
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin] at hcard_le
    have hi_lt : i.1 < m := i.2
    omega
  have hδ'_le_head : ∀ i : Fin m, i.1 < k₁ → δ' i ≤ gridShift1 s ψ φ * d₁ := by
    intro i hi
    by_contra hgt
    push Not at hgt
    have hbetti_le :
        vrBettiZero (scaledGridDist n₁ n₂ φ d₁ d₂ ψ s) (gridShift1 s ψ φ * d₁) ≤ n₂ := by
      rw [vrBettiZero_def]
      let g : Fin n₂ →
          (vrThresholdGraph (scaledGridDist n₁ n₂ φ d₁ d₂ ψ s)
            (gridShift1 s ψ φ * d₁)).ConnectedComponent :=
        fun j ↦ (vrThresholdGraph _ _).connectedComponentMk (⟨0, by omega⟩, j)
      have hsurj : Function.Surjective g := by
        intro c
        obtain ⟨p, rfl⟩ := c.exists_rep
        refine ⟨p.2, ConnectedComponent.eq.mpr ?_⟩
        exact vrThresholdGraph_sameRow_reachable (scaledGridDist_symm n₁ n₂ φ d₁ d₂ ψ s)
          (fun i' hi' j' ↦ (scaledGridDist_horiz_eq hd₁ hs0 i' hi' j').le) rfl
      have hle := Nat.card_le_card_of_surjective g hsurj
      simpa using hle
    have hspec : vrBettiZero (scaledGridDist n₁ n₂ φ d₁ d₂ ψ s) (gridShift1 s ψ φ * d₁) =
        1 + (Finset.univ.filter fun j : Fin m ↦ gridShift1 s ψ φ * d₁ < δ' j).card :=
      hδ'.2.2 (gridShift1 s ψ φ * d₁) hs1d1_pos.le
    have hsub : Finset.Ici i ⊆
        Finset.univ.filter (fun j : Fin m ↦ gridShift1 s ψ φ * d₁ < δ' j) := by
      intro j hj
      rw [Finset.mem_Ici] at hj
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ j, lt_of_lt_of_le hgt (hδ'.2.1 hj)⟩
    have hcard_ge : m - i.1 ≤
        (Finset.univ.filter fun j : Fin m ↦ gridShift1 s ψ φ * d₁ < δ' j).card := by
      calc m - i.1 = (Finset.Ici i).card := by rw [Fin.card_Ici]
        _ ≤ _ := Finset.card_le_card hsub
    omega
  have hδ'_head : ∀ i : Fin m, i.1 < k₁ → δ' i = gridShift1 s ψ φ * d₁ := fun i hi ↦
    le_antisymm (hδ'_le_head i hi) (hδ'_ge i)
  have hms_head : ∀ i : Fin m, i.1 < k₁ → multDeathShift T δ δ' i = gridShift1 s ψ φ := by
    intro i hi
    have hdi : δ i = d₁ := by rw [hδ_eq, twoStepSpectrum_def]; simp [k₁, hi]
    by_cases hgap : gridShift1 s ψ φ * d₁ < δ' ⟨k₁, hk1_lt⟩
    · have ha_gap : δ ⟨k₁ - 1, by omega⟩ < δ ⟨k₁, hk1_lt⟩ := by
        rw [hδ_eq, twoStepSpectrum_def, twoStepSpectrum_def]
        have h1 : k₁ - 1 < (n₁ - 1) * n₂ := by dsimp only [k₁]; omega
        have h2 : ¬ k₁ < (n₁ - 1) * n₂ := by dsimp only [k₁]; omega
        simp [h1, h2, hd₁₂]
      have hb_gap : δ' ⟨k₁ - 1, by omega⟩ < δ' ⟨k₁, hk1_lt⟩ := by
        rw [hδ'_head ⟨k₁ - 1, by omega⟩ (by dsimp only; omega)]
        exact hgap
      have hblk := (isOptimalBistochasticPlan_block_zero hk1_pos hk1_lt hδ.2.1 hδ'.2.1
        ha_gap hb_gap hT).1
      rw [multDeathShift_def]
      have hsum : ∑ j : Fin m, T i j * Real.log (δ' j / δ i) =
          Real.log (gridShift1 s ψ φ) := by
        have hterm : ∀ j : Fin m,
            T i j * Real.log (δ' j / δ i) = T i j * Real.log (gridShift1 s ψ φ) := fun j ↦ by
          by_cases hj : j.1 < k₁
          · rw [hdi, hδ'_head j hj, mul_div_cancel_right₀ _ hd₁.ne']
          · push Not at hj
            rw [hblk i j hi hj, zero_mul, zero_mul]
        calc ∑ j : Fin m, T i j * Real.log (δ' j / δ i)
            = ∑ j : Fin m, T i j * Real.log (gridShift1 s ψ φ) :=
              Finset.sum_congr rfl fun j _ ↦ hterm j
          _ = (∑ j : Fin m, T i j) * Real.log (gridShift1 s ψ φ) := (Finset.sum_mul ..).symm
          _ = Real.log (gridShift1 s ψ φ) := by rw [hT.1.2.1 i, one_mul]
      rw [hsum, Real.exp_log (gridShift1_pos hs0 ψ φ)]
    · push Not at hgap
      have hδ'_k1 : δ' ⟨k₁, hk1_lt⟩ = gridShift1 s ψ φ * d₁ :=
        le_antisymm hgap (hδ'_ge ⟨k₁, hk1_lt⟩)
      have hconst_all : ∀ j : Fin m, δ' j = gridShift1 s ψ φ * d₁ := by
        have hbetti_lt :
            vrBettiZero (scaledGridDist n₁ n₂ φ d₁ d₂ ψ s) (gridShift1 s ψ φ * d₁) < n₂ := by
          have hspec : vrBettiZero (scaledGridDist n₁ n₂ φ d₁ d₂ ψ s) (gridShift1 s ψ φ * d₁) =
              1 + (Finset.univ.filter fun j : Fin m ↦ gridShift1 s ψ φ * d₁ < δ' j).card :=
            hδ'.2.2 (gridShift1 s ψ φ * d₁) hs1d1_pos.le
          have hsub : (Finset.univ.filter fun j : Fin m ↦ gridShift1 s ψ φ * d₁ < δ' j) ⊆
              Finset.Ioi ⟨k₁, hk1_lt⟩ := by
            intro j hj
            rw [Finset.mem_filter] at hj
            rw [Finset.mem_Ioi]
            by_contra hle
            push Not at hle
            have := hδ'.2.1 hle
            linarith [hδ'_k1, hj.2]
          have hle_card :
              (Finset.univ.filter fun j : Fin m ↦ gridShift1 s ψ φ * d₁ < δ' j).card ≤
                m - 1 - k₁ := by
            calc _ ≤ (Finset.Ioi (⟨k₁, hk1_lt⟩ : Fin m)).card := Finset.card_le_card hsub
              _ = m - 1 - k₁ := Fin.card_Ioi ⟨k₁, hk1_lt⟩
          omega
        have hex_inter : ∃ p q : Fin n₁ × Fin n₂, p.2 ≠ q.2 ∧
            scaledGridDist n₁ n₂ φ d₁ d₂ ψ s p q ≤ gridShift1 s ψ φ * d₁ := by
          by_contra hall
          push Not at hall
          have heq := vrBettiZero_eq_rows (by omega) (scaledGridDist_symm n₁ n₂ φ d₁ d₂ ψ s)
            (fun i' hi' j' ↦ (scaledGridDist_horiz_eq hd₁ hs0 i' hi' j').le) hall
          omega
        obtain ⟨p, q, hrow, hpq_le⟩ := hex_inter
        have hstep_row : |((p.2.1 : ℤ) - (q.2.1 : ℤ))| = 1 := by
          have hne : p.2.1 ≠ q.2.1 := fun h ↦ hrow (Fin.ext h)
          have hne_z : (p.2.1 : ℤ) - (q.2.1 : ℤ) ≠ 0 := by omega
          have habs_nn : 0 ≤ |(p.2.1 : ℤ) - (q.2.1 : ℤ)| := abs_nonneg _
          have habs_ne : |(p.2.1 : ℤ) - (q.2.1 : ℤ)| ≠ 0 := abs_ne_zero.mpr hne_z
          by_contra hne1
          have hm2 : (2 : ℝ) ≤ |(p.2.1 : ℝ) - (q.2.1 : ℝ)| := by
            have h2 : 2 ≤ |(p.2.1 : ℤ) - (q.2.1 : ℤ)| := by omega
            have h2' : (2 : ℝ) ≤ (|(p.2.1 : ℤ) - (q.2.1 : ℤ)| : ℝ) := by exact_mod_cast h2
            simpa using h2'
          have hdet_lb : 2 * d₂ ≤ scaledGridDist n₁ n₂ φ d₁ d₂ ψ s p q := by
            have hcs := abs_real_inner_le_norm
              (dirScale (unitDir ψ) s
                (rotatedGrid n₁ n₂ φ d₁ d₂ p - rotatedGrid n₁ n₂ φ d₁ d₂ q))
              (dirScale (unitDir ψ) s⁻¹ (gridAxis2 φ))
            have hinner_eq :
                ⟪dirScale (unitDir ψ) s
                    (rotatedGrid n₁ n₂ φ d₁ d₂ p - rotatedGrid n₁ n₂ φ d₁ d₂ q),
                  dirScale (unitDir ψ) s⁻¹ (gridAxis2 φ)⟫_ℝ =
                  ((p.2.1 : ℝ) - (q.2.1 : ℝ)) * d₂ := by
              rw [real_inner_dirScale_left, dirScale_comp_dirScale (norm_unitDir ψ),
                mul_inv_cancel₀ hs0.ne']
              simp only [dirScale_apply, sub_self, zero_mul, zero_smul, add_zero]
              rw [rotatedGrid_sub, inner_add_left, inner_smul_left, inner_smul_left,
                inner_gridAxis1_gridAxis2, real_inner_self_eq_norm_sq, norm_gridAxis2]
              simp
            rw [hinner_eq, norm_dirScale_inv_gridAxis2 ψ φ hs0, abs_mul, abs_of_pos hd₂,
              ← dirDist_eq_norm_sub] at hcs
            have h1 := (gridShift1_bounds hs1 ψ φ).2
            have hle1 : gridShift1 s ψ φ / s ≤ 1 := (div_le_one hs0).mpr h1
            have hnn : 0 ≤ scaledGridDist n₁ n₂ φ d₁ d₂ ψ s p q := dist_nonneg
            have h2d : 2 * d₂ ≤ |(p.2.1 : ℝ) - (q.2.1 : ℝ)| * d₂ := by nlinarith
            have h3 : scaledGridDist n₁ n₂ φ d₁ d₂ ψ s p q * (gridShift1 s ψ φ / s) ≤
                scaledGridDist n₁ n₂ φ d₁ d₂ ψ s p q := by nlinarith
            exact h2d.trans (hcs.trans h3)
          have hsd : gridShift1 s ψ φ * d₁ ≤ d₂ := by
            have := (le_div_iff₀ hd₁).mp hs
            nlinarith [(gridShift1_bounds hs1 ψ φ).2]
          linarith
        have hbetti1 :
            vrBettiZero (scaledGridDist n₁ n₂ φ d₁ d₂ ψ s) (gridShift1 s ψ φ * d₁) = 1 := by
          refine vrBettiZero_eq_one_of_grid_adj (by omega) (by omega)
            (scaledGridDist_symm n₁ n₂ φ d₁ d₂ ψ s)
            (fun i' hi' j' ↦ (scaledGridDist_horiz_eq hd₁ hs0 i' hi' j').le)
            fun j hj ↦ ?_
          have hstep_cases : p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1 := by
            rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hstep_row with hpos | hneg
            · right; omega
            · left; omega
          rcases hstep_cases with hup | hdn
          · refine ⟨p.1, q.1, ?_⟩
            have hsq1 := scaledGridDist_sq n₁ n₂ φ d₁ d₂ ψ hs0 (p.1, j) (q.1, ⟨j.1 + 1, hj⟩)
            have hsq2 := scaledGridDist_sq n₁ n₂ φ d₁ d₂ ψ hs0 p q
            have hcast1 : ((j.1 : ℝ) - ((j.1 + 1 : ℕ) : ℝ)) = -1 := by push_cast; ring
            have hcast2 : ((p.2.1 : ℝ) - (q.2.1 : ℝ)) = -1 := by
              have : (q.2.1 : ℝ) = (p.2.1 : ℝ) + 1 := by exact_mod_cast hup.symm
              linarith
            have heq_sq : scaledGridDist n₁ n₂ φ d₁ d₂ ψ s (p.1, j) (q.1, ⟨j.1 + 1, hj⟩) ^ 2 =
                scaledGridDist n₁ n₂ φ d₁ d₂ ψ s p q ^ 2 := by
              rw [hsq1, hsq2]; dsimp only; rw [hcast1, hcast2]
            have hnn1 : 0 ≤ scaledGridDist n₁ n₂ φ d₁ d₂ ψ s (p.1, j) (q.1, ⟨j.1 + 1, hj⟩) :=
              dist_nonneg
            have hnn2 : 0 ≤ scaledGridDist n₁ n₂ φ d₁ d₂ ψ s p q := dist_nonneg
            nlinarith
          · refine ⟨q.1, p.1, ?_⟩
            have hsq1 := scaledGridDist_sq n₁ n₂ φ d₁ d₂ ψ hs0 (q.1, j) (p.1, ⟨j.1 + 1, hj⟩)
            have hsq2 := scaledGridDist_sq n₁ n₂ φ d₁ d₂ ψ hs0 q p
            have hcast1 : ((j.1 : ℝ) - ((j.1 + 1 : ℕ) : ℝ)) = -1 := by push_cast; ring
            have hcast2 : ((q.2.1 : ℝ) - (p.2.1 : ℝ)) = -1 := by
              have : (p.2.1 : ℝ) = (q.2.1 : ℝ) + 1 := by exact_mod_cast hdn.symm
              linarith
            have heq_sq : scaledGridDist n₁ n₂ φ d₁ d₂ ψ s (q.1, j) (p.1, ⟨j.1 + 1, hj⟩) ^ 2 =
                scaledGridDist n₁ n₂ φ d₁ d₂ ψ s p q ^ 2 := by
              rw [scaledGridDist_symm n₁ n₂ φ d₁ d₂ ψ s p q, hsq1, hsq2]
              dsimp only; rw [hcast1, hcast2]
            have hnn1 : 0 ≤ scaledGridDist n₁ n₂ φ d₁ d₂ ψ s (q.1, j) (p.1, ⟨j.1 + 1, hj⟩) :=
              dist_nonneg
            have hnn2 : 0 ≤ scaledGridDist n₁ n₂ φ d₁ d₂ ψ s p q := dist_nonneg
            nlinarith
        have hspec : vrBettiZero (scaledGridDist n₁ n₂ φ d₁ d₂ ψ s) (gridShift1 s ψ φ * d₁) =
            1 + (Finset.univ.filter fun j : Fin m ↦ gridShift1 s ψ φ * d₁ < δ' j).card :=
          hδ'.2.2 (gridShift1 s ψ φ * d₁) hs1d1_pos.le
        rw [hbetti1] at hspec
        have hcard0 :
            (Finset.univ.filter fun j : Fin m ↦ gridShift1 s ψ φ * d₁ < δ' j).card = 0 := by
          omega
        have hempty := Finset.card_eq_zero.mp hcard0
        intro j
        have hnot : ¬ gridShift1 s ψ φ * d₁ < δ' j := by
          intro hlt
          have hmem : j ∈ Finset.univ.filter (fun j : Fin m ↦ gridShift1 s ψ φ * d₁ < δ' j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty j hmem
        exact le_antisymm (not_lt.mp hnot) (hδ'_ge j)
      rw [multDeathShift_def]
      have hsum : ∑ j : Fin m, T i j * Real.log (δ' j / δ i) =
          Real.log (gridShift1 s ψ φ) := by
        have hterm : ∀ j : Fin m,
            T i j * Real.log (δ' j / δ i) = T i j * Real.log (gridShift1 s ψ φ) := fun j ↦ by
          rw [hdi, hconst_all j, mul_div_cancel_right₀ _ hd₁.ne']
        calc ∑ j : Fin m, T i j * Real.log (δ' j / δ i)
            = ∑ j : Fin m, T i j * Real.log (gridShift1 s ψ φ) :=
              Finset.sum_congr rfl fun j _ ↦ hterm j
          _ = (∑ j : Fin m, T i j) * Real.log (gridShift1 s ψ φ) := (Finset.sum_mul ..).symm
          _ = Real.log (gridShift1 s ψ φ) := by rw [hT.1.2.1 i, one_mul]
      rw [hsum, Real.exp_log (gridShift1_pos hs0 ψ φ)]
  have hmass_ge : k₁ ≤ unweightedShiftMass (multDeathShift T δ δ') (gridShift1 s ψ φ) := by
    rw [unweightedShiftMass_def]
    have hsub : (Finset.univ.filter fun i : Fin m ↦ i.1 < k₁) ⊆
        (Finset.univ.filter fun i : Fin m ↦ multDeathShift T δ δ' i = gridShift1 s ψ φ) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ i, hms_head i hi.2⟩
    exact card_filter_lt_eq hk1_lt.le ▸ Finset.card_le_card hsub
  refine ⟨hms_head, hmass_ge, fun y ↦ ?_⟩
  by_cases hy : y = gridShift1 s ψ φ
  · rw [hy]
  · have hle_tail : unweightedShiftMass (multDeathShift T δ δ') y ≤ n₂ - 1 := by
      rw [unweightedShiftMass_def]
      have hsub : (Finset.univ.filter fun i : Fin m ↦ multDeathShift T δ δ' i = y) ⊆
          (Finset.univ.filter fun i : Fin m ↦ k₁ ≤ i.1) := by
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ i, ?_⟩
        by_contra hlt
        push Not at hlt
        exact hy (hi.2.symm.trans (hms_head i hlt))
      have hcard_tail := card_filter_ge_eq hk1_lt.le
      have hsub_le := Finset.card_le_card hsub
      dsimp only [m, k₁] at hsplit hcard_tail hsub_le
      omega
    have hdom : n₂ - 1 < k₁ := by
      have : 1 * n₂ ≤ (n₁ - 1) * n₂ := Nat.mul_le_mul_right n₂ (by omega)
      dsimp only [k₁]
      omega
    omega

/-- **Sharp two-peak theorem on clean orthogonal grids**: under the necessary-and-sufficient
no-diagonal-shortcut condition `NoDiagonalShortcut d₁ d₂ φ ψ s` (with $n_1, n_2 \ge 2$,
$0 < d_1 < d_2$, $1 \le s \le d_2 / d_1$), for every optimal quadratic bistochastic transport
plan $T$ between the unique unscaled and scaled $0$-dimensional VR death spectra $\delta, \delta'$,
the first $(n_1 - 1)n_2$ multiplicative death shifts equal $s_1$ and the remaining $n_2 - 1$ shifts
equal $s_2$. When $s_1 \ne s_2$, the diagram has exact unweighted masses $(n_1 - 1)n_2$ at $s_1$ and
$n_2 - 1$ at $s_2$, with global maximum peak at $s_1$. -/
theorem cleanGrid_twoPeaks {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (φ ψ : ℝ) {d₁ d₂ s : ℝ} (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂)
    (hs1 : 1 ≤ s) (hs : s ≤ d₂ / d₁) (hnd : NoDiagonalShortcut d₁ d₂ φ ψ s)
    {δ δ' : Fin (Fintype.card (Fin n₁ × Fin n₂) - 1) → ℝ}
    (hδ : IsZeroDeathSpectrum (gridDist n₁ n₂ φ d₁ d₂) δ)
    (hδ' : IsZeroDeathSpectrum (scaledGridDist n₁ n₂ φ d₁ d₂ ψ s) δ')
    {T : Fin (Fintype.card (Fin n₁ × Fin n₂) - 1) →
      Fin (Fintype.card (Fin n₁ × Fin n₂) - 1) → ℝ}
    (hT : IsOptimalBistochasticPlan δ δ' T) :
    let ms := multDeathShift T δ δ'
    (∀ i, ms i = if i.1 < (n₁ - 1) * n₂ then gridShift1 s ψ φ else gridShift2 s ψ φ) ∧
      (gridShift1 s ψ φ ≠ gridShift2 s ψ φ →
        unweightedShiftMass ms (gridShift1 s ψ φ) = (n₁ - 1) * n₂ ∧
        unweightedShiftMass ms (gridShift2 s ψ φ) = n₂ - 1) ∧
      IsUnweightedPeak ms (gridShift1 s ψ φ) := by
  classical
  have hs0 : 0 < s := by linarith
  have hd₂ : 0 < d₂ := hd₁.trans hd₁₂
  let m := Fintype.card (Fin n₁ × Fin n₂) - 1
  let k₁ := (n₁ - 1) * n₂
  have hsplit : k₁ + (n₂ - 1) = m := grid_index_split hn₁ hn₂
  have hk1_pos : 0 < k₁ := Nat.mul_pos (by omega) (by omega)
  have hk1_lt : k₁ < m := by omega
  have hδ_eq : δ = twoStepSpectrum n₁ n₂ d₁ d₂ :=
    hδ.eq (isZeroDeathSpectrum_gridDist hn₁ hn₂ φ hd₁ hd₁₂)
  have hδ'_eq : δ' = twoStepSpectrum n₁ n₂ (gridShift1 s ψ φ * d₁) (gridShift2 s ψ φ * d₂) :=
    hδ'.eq (isZeroDeathSpectrum_scaledGridDist hn₁ hn₂ φ ψ hd₁ hd₁₂ hs1 hs hnd)
  have hms_all : ∀ i : Fin m,
      multDeathShift T δ δ' i =
        if i.1 < k₁ then gridShift1 s ψ φ else gridShift2 s ψ φ := by
    intro i
    have hle_ab : gridShift1 s ψ φ * d₁ ≤ gridShift2 s ψ φ * d₂ := by
      have hsd : s * d₁ ≤ d₂ := (le_div_iff₀ hd₁).mp hs
      calc gridShift1 s ψ φ * d₁ ≤ s * d₁ :=
            mul_le_mul_of_nonneg_right (gridShift1_bounds hs1 ψ φ).2 hd₁.le
        _ ≤ d₂ := hsd
        _ = 1 * d₂ := (one_mul d₂).symm
        _ ≤ gridShift2 s ψ φ * d₂ :=
            mul_le_mul_of_nonneg_right (gridShift2_bounds hs1 ψ φ).1 hd₂.le
    rcases eq_or_lt_of_le hle_ab with heq_ab | hlt_ab
    · rw [multDeathShift_def]
      have hδ'_const : ∀ j : Fin m, δ' j = gridShift1 s ψ φ * d₁ := fun j ↦ by
        rw [hδ'_eq, twoStepSpectrum_def]; split_ifs <;> linarith
      split_ifs with hi
      · have hdi : δ i = d₁ := by rw [hδ_eq, twoStepSpectrum_def]; simp [k₁, hi]
        have hsum : ∑ j : Fin m, T i j * Real.log (δ' j / δ i) = Real.log (gridShift1 s ψ φ) := by
          have hterm : ∀ j : Fin m, T i j * Real.log (δ' j / δ i) =
              T i j * Real.log (gridShift1 s ψ φ) := fun j ↦ by
            rw [hdi, hδ'_const j, mul_div_cancel_right₀ _ hd₁.ne']
          calc _ = ∑ j : Fin m, T i j * Real.log (gridShift1 s ψ φ) :=
                Finset.sum_congr rfl fun j _ ↦ hterm j
            _ = (∑ j : Fin m, T i j) * Real.log (gridShift1 s ψ φ) := (Finset.sum_mul ..).symm
            _ = Real.log (gridShift1 s ψ φ) := by rw [hT.1.2.1 i, one_mul]
        rw [hsum, Real.exp_log (gridShift1_pos hs0 ψ φ)]
      · have hdi : δ i = d₂ := by rw [hδ_eq, twoStepSpectrum_def]; simp [k₁, hi]
        have hsum : ∑ j : Fin m, T i j * Real.log (δ' j / δ i) = Real.log (gridShift2 s ψ φ) := by
          have hterm : ∀ j : Fin m, T i j * Real.log (δ' j / δ i) =
              T i j * Real.log (gridShift2 s ψ φ) := fun j ↦ by
            rw [hdi, hδ'_const j, heq_ab, mul_div_cancel_right₀ _ hd₂.ne']
          calc _ = ∑ j : Fin m, T i j * Real.log (gridShift2 s ψ φ) :=
                Finset.sum_congr rfl fun j _ ↦ hterm j
            _ = (∑ j : Fin m, T i j) * Real.log (gridShift2 s ψ φ) := (Finset.sum_mul ..).symm
            _ = Real.log (gridShift2 s ψ φ) := by rw [hT.1.2.1 i, one_mul]
        rw [hsum, Real.exp_log (gridShift2_pos hs0 ψ φ)]
    · have ha_gap : δ ⟨k₁ - 1, by omega⟩ < δ ⟨k₁, hk1_lt⟩ := by
        rw [hδ_eq, twoStepSpectrum_def, twoStepSpectrum_def]
        have h1 : k₁ - 1 < (n₁ - 1) * n₂ := by dsimp only [k₁]; omega
        have h2 : ¬ k₁ < (n₁ - 1) * n₂ := by dsimp only [k₁]; omega
        simp [h1, h2, hd₁₂]
      have hb_gap : δ' ⟨k₁ - 1, by omega⟩ < δ' ⟨k₁, hk1_lt⟩ := by
        rw [hδ'_eq, twoStepSpectrum_def, twoStepSpectrum_def]
        have h1 : k₁ - 1 < (n₁ - 1) * n₂ := by dsimp only [k₁]; omega
        have h2 : ¬ k₁ < (n₁ - 1) * n₂ := by dsimp only [k₁]; omega
        simp [h1, h2, hlt_ab]
      obtain ⟨hblk1, hblk2⟩ := isOptimalBistochasticPlan_block_zero hk1_pos hk1_lt
        hδ.2.1 hδ'.2.1 ha_gap hb_gap hT
      rw [multDeathShift_def]
      split_ifs with hi
      · have hdi : δ i = d₁ := by rw [hδ_eq, twoStepSpectrum_def]; simp [k₁, hi]
        have hsum : ∑ j : Fin m, T i j * Real.log (δ' j / δ i) = Real.log (gridShift1 s ψ φ) := by
          have hterm : ∀ j : Fin m, T i j * Real.log (δ' j / δ i) =
              T i j * Real.log (gridShift1 s ψ φ) := fun j ↦ by
            by_cases hj : j.1 < k₁
            · have hdj : δ' j = gridShift1 s ψ φ * d₁ := by
                rw [hδ'_eq, twoStepSpectrum_def]; simp [k₁, hj]
              rw [hdi, hdj, mul_div_cancel_right₀ _ hd₁.ne']
            · push Not at hj
              rw [hblk1 i j hi hj, zero_mul, zero_mul]
          calc _ = ∑ j : Fin m, T i j * Real.log (gridShift1 s ψ φ) :=
                Finset.sum_congr rfl fun j _ ↦ hterm j
            _ = (∑ j : Fin m, T i j) * Real.log (gridShift1 s ψ φ) := (Finset.sum_mul ..).symm
            _ = Real.log (gridShift1 s ψ φ) := by rw [hT.1.2.1 i, one_mul]
        rw [hsum, Real.exp_log (gridShift1_pos hs0 ψ φ)]
      · push Not at hi
        have hdi : δ i = d₂ := by
          rw [hδ_eq, twoStepSpectrum_def]
          have hnot : ¬ i.1 < (n₁ - 1) * n₂ := by dsimp only [k₁] at hi; omega
          simp [hnot]
        have hsum : ∑ j : Fin m, T i j * Real.log (δ' j / δ i) = Real.log (gridShift2 s ψ φ) := by
          have hterm : ∀ j : Fin m, T i j * Real.log (δ' j / δ i) =
              T i j * Real.log (gridShift2 s ψ φ) := fun j ↦ by
            by_cases hj : j.1 < k₁
            · rw [hblk2 i j hi hj, zero_mul, zero_mul]
            · push Not at hj
              have hdj : δ' j = gridShift2 s ψ φ * d₂ := by
                rw [hδ'_eq, twoStepSpectrum_def]
                have hnot : ¬ j.1 < (n₁ - 1) * n₂ := by dsimp only [k₁] at hj; omega
                simp [hnot]
              rw [hdi, hdj, mul_div_cancel_right₀ _ hd₂.ne']
          calc _ = ∑ j : Fin m, T i j * Real.log (gridShift2 s ψ φ) :=
                Finset.sum_congr rfl fun j _ ↦ hterm j
            _ = (∑ j : Fin m, T i j) * Real.log (gridShift2 s ψ φ) := (Finset.sum_mul ..).symm
            _ = Real.log (gridShift2 s ψ φ) := by rw [hT.1.2.1 i, one_mul]
        rw [hsum, Real.exp_log (gridShift2_pos hs0 ψ φ)]
  have hpeak := (cleanGrid_dominantPeak hn₁ hn₂ φ ψ hd₁ hd₁₂ hs1 hs hδ hδ' hT).2.2
  refine ⟨hms_all, fun hne ↦ ?_, hpeak⟩
  have hcard_lt := card_filter_lt_eq hk1_lt.le
  have hcard_ge := card_filter_ge_eq hk1_lt.le
  constructor
  · rw [unweightedShiftMass_def]
    have hfilt : (Finset.univ.filter fun i : Fin m ↦ multDeathShift T δ δ' i = gridShift1 s ψ φ) =
        (Finset.univ.filter fun i : Fin m ↦ i.1 < k₁) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hms_all i]
      split_ifs with hi
      · simp [hi]
      · simp [hi, hne.symm]
    rw [hfilt, hcard_lt]
  · rw [unweightedShiftMass_def]
    have hfilt : (Finset.univ.filter fun i : Fin m ↦ multDeathShift T δ δ' i = gridShift2 s ψ φ) =
        (Finset.univ.filter fun i : Fin m ↦ k₁ ≤ i.1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hms_all i]
      split_ifs with hi
      · simp [hne, not_le.mpr hi]
      · simp [not_lt.mp hi]
    rw [hfilt, hcard_ge]
    omega

/-- **Aligned probing specialization ($\psi = \varphi$)**: when scaling in direction
$\varphi$ with $1 \le s \le d_2 / d_1$, the first $(n_1 - 1)n_2$ shifts equal $s$, the remaining
$n_2 - 1$ shifts equal $1$, and the global maximum peak occurs at $s$. -/
theorem cleanGrid_aligned_peaks {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (φ : ℝ) {d₁ d₂ s : ℝ} (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂)
    (hs1 : 1 ≤ s) (hs : s ≤ d₂ / d₁)
    {δ δ' : Fin (Fintype.card (Fin n₁ × Fin n₂) - 1) → ℝ}
    (hδ : IsZeroDeathSpectrum (gridDist n₁ n₂ φ d₁ d₂) δ)
    (hδ' : IsZeroDeathSpectrum (scaledGridDist n₁ n₂ φ d₁ d₂ φ s) δ')
    {T : Fin (Fintype.card (Fin n₁ × Fin n₂) - 1) →
      Fin (Fintype.card (Fin n₁ × Fin n₂) - 1) → ℝ}
    (hT : IsOptimalBistochasticPlan δ δ' T) :
    let ms := multDeathShift T δ δ'
    (∀ i, ms i = if i.1 < (n₁ - 1) * n₂ then s else 1) ∧ IsUnweightedPeak ms s := by
  have hs0 : 0 < s := by linarith
  have hnd := noDiagonalShortcut_aligned hd₁ d₂ φ s
  have htwo := cleanGrid_twoPeaks hn₁ hn₂ φ φ hd₁ hd₁₂ hs1 hs hnd hδ hδ' hT
  obtain ⟨h1, h2⟩ := gridShift_aligned hs0.le φ
  exact ⟨fun i ↦ by simpa only [h1, h2] using htwo.1 i, by simpa only [h1] using htwo.2.2⟩

/-- **Orthogonal probing specialization ($\psi = \varphi + \pi/2$)**: when scaling
orthogonally to $\varphi$ with $1 \le s \le d_2 / d_1$, the first $(n_1 - 1)n_2$ shifts equal $1$,
the remaining $n_2 - 1$ shifts equal $s$, and the global maximum peak occurs at $1$. -/
theorem cleanGrid_ortho_peaks {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (φ : ℝ) {d₁ d₂ s : ℝ} (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂)
    (hs1 : 1 ≤ s) (hs : s ≤ d₂ / d₁)
    {δ δ' : Fin (Fintype.card (Fin n₁ × Fin n₂) - 1) → ℝ}
    (hδ : IsZeroDeathSpectrum (gridDist n₁ n₂ φ d₁ d₂) δ)
    (hδ' : IsZeroDeathSpectrum (scaledGridDist n₁ n₂ φ d₁ d₂ (φ + Real.pi / 2) s) δ')
    {T : Fin (Fintype.card (Fin n₁ × Fin n₂) - 1) →
      Fin (Fintype.card (Fin n₁ × Fin n₂) - 1) → ℝ}
    (hT : IsOptimalBistochasticPlan δ δ' T) :
    let ms := multDeathShift T δ δ'
    (∀ i, ms i = if i.1 < (n₁ - 1) * n₂ then 1 else s) ∧ IsUnweightedPeak ms 1 := by
  have hs0 : 0 < s := by linarith
  have hnd := noDiagonalShortcut_ortho hd₁ d₂ φ s
  have htwo := cleanGrid_twoPeaks hn₁ hn₂ φ (φ + Real.pi / 2) hd₁ hd₁₂ hs1 hs hnd hδ hδ' hT
  obtain ⟨h1, h2⟩ := gridShift_ortho hs0.le φ
  exact ⟨fun i ↦ by simpa only [h1, h2] using htwo.1 i, by simpa only [h1] using htwo.2.2⟩

/-- **End-to-end least-squares consistency on clean orthogonal grids**: for any finite set of
probing parameters $D \subset \mathbb{R} \times \mathbb{R}$ with $1 \le S \le d_2 / d_1$, the
dominant $0$-dimensional multiplicative shift peak `gridShift1 S ψ φ` equals
`expectedPeak0DZeroVar ψ S φ (d₂ / d₁)`, so the NIPH least-squares objective attains its exact
global minimum value $0$ at the true grid parameters $(\varphi, 0, d_2 / d_1)$. -/
theorem cleanGrid_niphLeastSquaresObjective_eq_zero {d₁ d₂ : ℝ}
    (φ : ℝ) (D : Finset (ℝ × ℝ)) (hD : ∀ d ∈ D, 1 ≤ d.2 ∧ d.2 ≤ d₂ / d₁) :
    niphLeastSquaresObjective D
      (fun d φ' _ s' ↦ expectedPeak0DZeroVar d.1 d.2 φ' s')
      (fun d ↦ gridShift1 d.2 d.1 φ) φ 0 (d₂ / d₁) = 0 := by
  refine niphLeastSquaresObjective_eq_zero_of_exact D _ _ fun d hd ↦ ?_
  obtain ⟨h1, hle⟩ := hD d hd
  rw [expectedPeak0DZeroVar_eq_sub, gridShift1_def]
  have hcos : Real.cos (φ - d.1) ^ 2 = Real.cos (d.1 - φ) ^ 2 := by
    rw [← neg_sub d.1 φ, Real.cos_neg]
  rw [hcos]
  have hle_s : gridShift1 d.2 d.1 φ ≤ d₂ / d₁ := (gridShift1_bounds h1 d.1 φ).2.trans hle
  rw [gridShift1_def] at hle_s
  exact (min_eq_left hle_s).symm

end CleanGridTheorems

/-! ### Compiling Counterexamples for Theorem 3.7 Errata -/

section CleanGridCounterexamples

/-- **Counterexample to the unguarded second peak on clean orthogonal grids**: on a clean
$2 \times 2$ orthogonal grid with $d_1 = 1 < 2 = d_2$, $\varphi = 0$, probing direction
$\psi = \pi/3$, and scaling factor $s = 2 \le d_2 / d_1$, the diagonal edge $((1, 0), (0, 1))$
has scaled length $\sqrt{59/4 - 3\sqrt{3}} < \sqrt{13} = s_2 d_2$. Consequently, the unique
$0$-dimensional VR death spectrum of the scaled grid is
$(\sqrt{7}/2, \sqrt{7}/2, \sqrt{59/4 - 3\sqrt{3}})$, and under the optimal $1:1$ transport plan
the shift $s_2 = \sqrt{13}/2$ receives mass $0 \ne n_2 - 1 = 1$. -/
theorem cleanGrid_secondPeak_counterexample :
    ∃ (δ δ' : Fin (Fintype.card (Fin 2 × Fin 2) - 1) → ℝ),
      IsZeroDeathSpectrum (gridDist 2 2 0 1 2) δ ∧
      IsZeroDeathSpectrum (scaledGridDist 2 2 0 1 2 (Real.pi / 3) 2) δ' ∧
      IsOptimalBistochasticPlan δ δ' (permTransportPlan 1) ∧
      unweightedShiftMass (multDeathShift (permTransportPlan 1) δ δ')
        (gridShift2 2 (Real.pi / 3) 0) = 0 := by
  classical
  have hcos : Real.cos (Real.pi / 3 - 0) = 1 / 2 := by simp [Real.cos_pi_div_three]
  have hsin : Real.sin (Real.pi / 3 - 0) = Real.sqrt 3 / 2 := by simp [Real.sin_pi_div_three]
  have hs1_sq : gridShift1 2 (Real.pi / 3) 0 ^ 2 = 7 / 4 := by
    rw [gridShift1_sq (by norm_num), hcos]; norm_num
  have hs2_sq : gridShift2 2 (Real.pi / 3) 0 ^ 2 = 13 / 4 := by
    rw [gridShift2_sq (by norm_num), hsin, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsqrt3_gt : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt3_lt : Real.sqrt 3 < 2 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let a := gridShift1 2 (Real.pi / 3) 0 * 1
  let b := Real.sqrt (59 / 4 - 3 * Real.sqrt 3)
  have ha_pos : 0 < a := mul_pos (gridShift1_pos (by norm_num) _ _) one_pos
  have hb_rad_pos : 0 < 59 / 4 - 3 * Real.sqrt 3 := by linarith
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hb_rad_pos
  have hab : a < b := by
    have hsq : a ^ 2 < b ^ 2 := by
      dsimp only [a, b]
      rw [mul_one, hs1_sq, Real.sq_sqrt hb_rad_pos.le]
      linarith
    nlinarith
  have hδ : IsZeroDeathSpectrum (gridDist 2 2 0 1 2) (twoStepSpectrum 2 2 1 2) :=
    isZeroDeathSpectrum_gridDist (by omega) (by omega) 0 one_pos (by norm_num)
  have hδ' : IsZeroDeathSpectrum (scaledGridDist 2 2 0 1 2 (Real.pi / 3) 2)
      (twoStepSpectrum 2 2 a b) := by
    refine isZeroDeathSpectrum_twoStep (by omega) (by omega)
      (scaledGridDist_symm 2 2 0 1 2 (Real.pi / 3) 2) ha_pos.le hab.le ?_ ?_ ?_ ?_
    · intro p q hne
      exact scaledGridDist_distinct_ge one_pos (by norm_num) (by norm_num) (by norm_num) hne
    · intro i hi j
      exact (scaledGridDist_horiz_eq one_pos (by norm_num) i hi j).le
    · intro p q hrow
      have hsq := scaledGridDist_sq 2 2 0 1 2 (Real.pi / 3) (s := 2) (by norm_num) p q
      have hnn : 0 ≤ scaledGridDist 2 2 0 1 2 (Real.pi / 3) 2 p q := dist_nonneg
      have hge : b ^ 2 ≤ scaledGridDist 2 2 0 1 2 (Real.pi / 3) 2 p q ^ 2 := by
        rw [hsq, mul_one, mul_pow, hs1_sq, hs2_sq, hcos, hsin]
        dsimp only [b]; rw [Real.sq_sqrt hb_rad_pos.le]
        rcases p with ⟨i1, j1⟩; rcases q with ⟨i2, j2⟩
        fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2
        all_goals
          first
          | exact absurd rfl hrow
          | (norm_num; linarith)
      nlinarith
    · intro j hj
      refine ⟨1, 0, ?_⟩
      have hsq := scaledGridDist_sq 2 2 0 1 2 (Real.pi / 3) (s := 2) (by norm_num)
        (1, j) (0, ⟨j.1 + 1, hj⟩)
      have hcast : ((j.1 : ℝ) - ((j.1 + 1 : ℕ) : ℝ)) = -1 := by push_cast; ring
      have heq : scaledGridDist 2 2 0 1 2 (Real.pi / 3) 2 (1, j) (0, ⟨j.1 + 1, hj⟩) ^ 2 =
          b ^ 2 := by
        rw [hsq, mul_one, mul_pow, hs1_sq, hs2_sq, hcos, hsin]
        dsimp only [b]; rw [Real.sq_sqrt hb_rad_pos.le]
        rw [hcast]; norm_num; ring
      have hnn : 0 ≤ scaledGridDist 2 2 0 1 2 (Real.pi / 3) 2 (1, j) (0, ⟨j.1 + 1, hj⟩) :=
        dist_nonneg
      nlinarith
  refine ⟨twoStepSpectrum 2 2 1 2, twoStepSpectrum 2 2 a b, hδ, hδ',
    isOptimalBistochasticPlan_id_of_monotone hδ.2.1 hδ'.2.1, ?_⟩
  rw [unweightedShiftMass_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  have hdi : 0 < twoStepSpectrum 2 2 1 2 i := by
    rw [twoStepSpectrum_def]; split_ifs <;> norm_num
  have hdi' : 0 < twoStepSpectrum 2 2 a b i := by
    rw [twoStepSpectrum_def]; split_ifs <;> linarith
  rw [multDeathShift_permTransportPlan 1 hdi hdi']
  simp only [Equiv.Perm.coe_one, id_eq, twoStepSpectrum_def]
  split_ifs with hi
  · intro heq
    have hsq_eq : (a / 1) ^ 2 = gridShift2 2 (Real.pi / 3) 0 ^ 2 := by rw [heq]
    dsimp only [a] at hsq_eq
    rw [div_one, mul_one, hs1_sq, hs2_sq] at hsq_eq
    norm_num at hsq_eq
  · intro heq
    have hsq_eq : (b / 2) ^ 2 = gridShift2 2 (Real.pi / 3) 0 ^ 2 := by rw [heq]
    dsimp only [b] at hsq_eq
    rw [div_pow, Real.sq_sqrt hb_rad_pos.le, hs2_sq] at hsq_eq
    linarith

/-- **Counterexample showing $s \ge 1$ is required on clean orthogonal grids**: on a clean
$2 \times 2$ orthogonal grid with $d_1 = 1 < 2 = d_2$, $\varphi = 0$, $\psi = \pi/2$, and
$s = 1/4$ (satisfying $0 < s \le d_2 / d_1 = 2$), all three scaled MST edges have lengths
$(1/2, 1/2, 1)$, so every multiplicative death shift equals $1/2$ and the shift $s_1 = 1$ receives
mass $0 \ne (n_1 - 1)n_2 = 2$. -/
theorem cleanGrid_smallScale_counterexample :
    ∃ (δ δ' : Fin (Fintype.card (Fin 2 × Fin 2) - 1) → ℝ),
      IsZeroDeathSpectrum (gridDist 2 2 0 1 2) δ ∧
      IsZeroDeathSpectrum (scaledGridDist 2 2 0 1 2 (Real.pi / 2) (1 / 4)) δ' ∧
      IsOptimalBistochasticPlan δ δ' (permTransportPlan 1) ∧
      unweightedShiftMass (multDeathShift (permTransportPlan 1) δ δ')
        (gridShift1 (1 / 4) (Real.pi / 2) 0) = 0 := by
  classical
  have hcos : Real.cos (Real.pi / 2 - 0) = 0 := by simp [Real.cos_pi_div_two]
  have hsin : Real.sin (Real.pi / 2 - 0) = 1 := by simp [Real.sin_pi_div_two]
  have hs1 : gridShift1 (1 / 4) (Real.pi / 2) 0 = 1 := by
    rw [gridShift1_def, hcos]; norm_num
  have hs2 : gridShift2 (1 / 4) (Real.pi / 2) 0 = 1 / 4 := by
    rw [gridShift2_def, hsin]
    rw [show ((1 / 4 : ℝ) ^ 2 - 1) * 1 ^ 2 + 1 = (1 / 4) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  have hδ : IsZeroDeathSpectrum (gridDist 2 2 0 1 2) (twoStepSpectrum 2 2 1 2) :=
    isZeroDeathSpectrum_gridDist (by omega) (by omega) 0 one_pos (by norm_num)
  let δ' : Fin (Fintype.card (Fin 2 × Fin 2) - 1) → ℝ :=
    twoStepSpectrum 2 2 (1 / 2) 1
  have hδ' : IsZeroDeathSpectrum (scaledGridDist 2 2 0 1 2 (Real.pi / 2) (1 / 4)) δ' := by
    have hdist_eq : ∀ p q : Fin 2 × Fin 2,
        scaledGridDist 2 2 0 1 2 (Real.pi / 2) (1 / 4) p q =
          gridDist 2 2 0 (1 / 2) 1 (p.2, p.1) (q.2, q.1) := by
      intro p q
      have h1 := scaledGridDist_sq 2 2 0 1 2 (Real.pi / 2) (by norm_num : (0 : ℝ) < 1 / 4) p q
      have h2 := gridDist_sq 2 2 0 (1 / 2) 1 (p.2, p.1) (q.2, q.1)
      have heq : scaledGridDist 2 2 0 1 2 (Real.pi / 2) (1 / 4) p q ^ 2 =
          gridDist 2 2 0 (1 / 2) 1 (p.2, p.1) (q.2, q.1) ^ 2 := by
        rw [h1, h2, hs1, hs2, hcos, hsin]; dsimp only; ring
      have hnn1 : 0 ≤ scaledGridDist 2 2 0 1 2 (Real.pi / 2) (1 / 4) p q := dist_nonneg
      have hnn2 : 0 ≤ gridDist 2 2 0 (1 / 2) 1 (p.2, p.1) (q.2, q.1) := dist_nonneg
      nlinarith
    have hswap := isZeroDeathSpectrum_gridDist (n₁ := 2) (n₂ := 2) (by omega) (by omega)
      0 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨hswap.1, hswap.2.1, fun r hr ↦ ?_⟩
    rw [← hswap.2.2 r hr, vrBettiZero_def, vrBettiZero_def]
    let e : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) := Equiv.prodComm (Fin 2) (Fin 2)
    have hiso : (vrThresholdGraph (scaledGridDist 2 2 0 1 2 (Real.pi / 2) (1 / 4)) r) ≃g
        (vrThresholdGraph (gridDist 2 2 0 (1 / 2) 1) r) :=
      { toEquiv := e
        map_rel_iff' := by
          intro p q
          simp only [vrThresholdGraph_adj_iff, e, Equiv.prodComm_apply, Prod.swap,
            hdist_eq p q, hdist_eq q p, ne_eq, Prod.ext_iff]
          tauto }
    exact Nat.card_congr hiso.connectedComponentEquiv
  refine ⟨twoStepSpectrum 2 2 1 2, δ', hδ, hδ',
    isOptimalBistochasticPlan_id_of_monotone hδ.2.1 hδ'.2.1, ?_⟩
  rw [unweightedShiftMass_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  have hdi : 0 < twoStepSpectrum 2 2 1 2 i := by
    rw [twoStepSpectrum_def]; split_ifs <;> norm_num
  have hdi' : 0 < δ' i := by
    dsimp only [δ']; rw [twoStepSpectrum_def]; split_ifs <;> norm_num
  rw [multDeathShift_permTransportPlan 1 hdi hdi', hs1]
  simp only [Equiv.Perm.coe_one, id_eq, δ', twoStepSpectrum_def]
  split_ifs <;> norm_num

end CleanGridCounterexamples

end Papers.arxiv_2310_16437
