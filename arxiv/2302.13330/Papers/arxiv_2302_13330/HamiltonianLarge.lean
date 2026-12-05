module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13330.PathAbsorption

/-!
# Large-Parameter Hamiltonian Cycle Thresholds (Section 5.2)

Finiteness of $\tau_{\mathtt{HAM}}(k)$ for all $k \ge 1$ and large-$k$ asymptotic bounds
$1 \le \tau_{\mathtt{HAM}}(k) \le 1 + O(\sqrt{\log k / k})$ under standard Lean axioms for
*Power of $k$ Choices in the Semi-Random Graph Process* by Paweł Prałat and Harjas Singh
(`arXiv:2302.13330`).

## Main declarations

* `semiRandomTau_hamiltonianProp_ne_top`, `evenSemiRandomTau_hamiltonianProp_ne_top`:
  finiteness of the Hamiltonian cycle threshold for all $k \ge 1$.
* `semiRandomTau_hamiltonianProp_large_choices_bounds`,
  `evenSemiRandomTau_hamiltonianProp_large_choices_bounds`,
  `isBigO_semiRandomTau_hamiltonianProp_large_choices`,
  `isBigO_evenSemiRandomTau_hamiltonianProp_large_choices`,
  `tendsto_semiRandomTau_hamiltonianProp_large_choices`,
  `tendsto_evenSemiRandomTau_hamiltonianProp_large_choices`: Theorem 5.2 two-sided bounds with
  explicit constant $114$ for $k \ge 1024$, $O(\sqrt{\log k / k})$ rate, and limit $1$.

## Source correspondence

Source file: `main.tex`:
* Section 5.2 (`\label{sec:ham_large}`, lines 660--676):
  `semiRandomTau_hamiltonianProp_large_choices_bounds`,
  `isBigO_semiRandomTau_hamiltonianProp_large_choices`,
  `tendsto_semiRandomTau_hamiltonianProp_large_choices`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13330

open Asymptotics Filter Graph MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph NNReal Sym2 Topology

/-! ### Section 5.2: Large-$k$ Hamiltonian Cycle Threshold -/

section LargeChoicesHamiltonian

private noncomputable def greedyPathChoice (n k : ℕ) [NeZero n] [NeZero k] (t : ℕ)
    (hist : Fin t → Fin n × Fin n) (sq : Fin k → Fin n) : Fin k × Fin n :=
  let L := longestPathList (semiRandomGraphOfHist hist)
  match (List.finRange k).find? fun i ↦ decide (sq i ∉ L) with
  | some i₀ => (i₀, L[0]?.getD 0)
  | none => (⟨0, NeZero.pos k⟩, 0)

private noncomputable def greedyPathStrategy (n k : ℕ) [NeZero n] [NeZero k] :
    SemiRandomStrategy n k := SemiRandomStrategy.ofDet (greedyPathChoice n k)

private lemma greedyPath_step_extend {n k s : ℕ} [NeZero n] [NeZero k]
    (hist : Fin s → Fin n × Fin n) (sq : Fin k → Fin n)
    (hhit : ∃ j : Fin k, sq j ∉ longestPathList (semiRandomGraphOfHist hist)) :
    let ch := greedyPathChoice n k s hist sq
    maxPathLen (semiRandomGraphOfHist hist) + 1 ≤
      maxPathLen (semiRandomGraphOfHist
        (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (sq ch.1, ch.2))) := by
  dsimp only
  let G := semiRandomGraphOfHist hist
  let L := longestPathList G
  have hL : IsPathList G L := isPathList_longestPathList G
  have hlenL : L.length = maxPathLen G := length_longestPathList G
  obtain ⟨j, hj⟩ := hhit
  let p₁ : Fin k → Bool := fun i ↦ decide (sq i ∉ L)
  obtain ⟨i₀, hi₀⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (p := p₁)).mpr ⟨j, List.mem_finRange j, by simpa [p₁] using hj⟩)
  have hi₀_not : sq i₀ ∉ L := by simpa [p₁] using List.find?_some hi₀
  have hch : greedyPathChoice n k s hist sq = (i₀, L[0]?.getD 0) := by
    dsimp only [greedyPathChoice]
    have hi₀' : (List.finRange k).find? (fun i ↦ decide (sq i ∉ L)) = some i₀ := hi₀
    rw [hi₀']
  rw [hch]
  let headL : Fin n := L.head hL.ne_nil
  have hhead_eq : L[0]?.getD 0 = headL := by
    cases hL_eq : L with
    | nil => exact (hL.ne_nil hL_eq).elim
    | cons a rest => simp [headL, hL_eq]
  rw [hhead_eq]
  let hist' := Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (sq i₀, headL)
  have hlink : (semiRandomGraphOfHist hist').IsLink s (sq i₀) headL := by
    rw [isLink_semiRandomGraphOfHist hist']
    refine ⟨by omega, ?_⟩
    have hlast : (⟨s, by omega⟩ : Fin (s + 1)) = Fin.last s := rfl
    dsimp only [hist']; rw [hlast, Fin.snoc_last]
  have hL' : IsPathList (semiRandomGraphOfHist hist') (sq i₀ :: L) :=
    hL.cons (semiRandomGraphOfHist_isSpanningSubgraph_snoc hist (sq i₀, headL)).le hi₀_not hlink
  have hmem : hasPathOrderGe (L.length + 1) (semiRandomGraphOfHist hist') :=
    (hasPathOrderGe_iff_exists_isPathList _ _).mpr ⟨sq i₀ :: L, hL', by simp⟩
  rw [← hlenL]
  exact (hasPathOrderGe_iff_le_maxPathLen _).mp hmem

private lemma card_squares_hit_ge {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (U : Finset (Fin n))
    (hU : (n : ℝ) * Real.log (k : ℝ) / (k : ℝ) ≤ (U.card : ℝ)) :
    (1 - 1 / (k : ℝ)) * ((n : ℝ) ^ k) ≤
      ((Finset.univ.filter fun sq : Fin k → Fin n ↦ ∃ j : Fin k, sq j ∈ U).card : ℝ) := by
  let Miss : Finset (Fin k → Fin n) := Fintype.piFinset fun _ : Fin k ↦ Uᶜ
  have hcompl : (Finset.univ.filter fun sq : Fin k → Fin n ↦ ∃ j : Fin k, sq j ∈ U) = Missᶜ := by
    ext sq; simp [Miss, Fintype.mem_piFinset]
  have hMiss_card : Miss.card = (n - U.card) ^ k := by
    rw [Fintype.card_piFinset_const, Finset.card_compl, Fintype.card_fin]
  have hle_n : U.card ≤ n := U.card_le_univ.trans_eq (Fintype.card_fin n)
  have hMiss_le : Miss.card ≤ n ^ k := hMiss_card ▸ Nat.pow_le_pow_left (Nat.sub_le n U.card) k
  rw [hcompl, Finset.card_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_sub hMiss_le, hMiss_card, Nat.cast_pow, Nat.cast_pow]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hratio_nn : 0 ≤ 1 - (U.card : ℝ) / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast hle_n
  have hsub_eq : ((n - U.card : ℕ) : ℝ) = (n : ℝ) * (1 - (U.card : ℝ) / (n : ℝ)) := by
    rw [Nat.cast_sub hle_n]; field_simp [hn_pos.ne']
  have hexp_step : (1 - (U.card : ℝ) / (n : ℝ)) ^ k ≤ (k : ℝ)⁻¹ := by
    have h1 : 1 - (U.card : ℝ) / (n : ℝ) ≤ Real.exp (-((U.card : ℝ) / (n : ℝ))) := by
      linarith [Real.add_one_le_exp (-((U.card : ℝ) / (n : ℝ)))]
    calc
      (1 - (U.card : ℝ) / (n : ℝ)) ^ k
        ≤ Real.exp (-((U.card : ℝ) / (n : ℝ))) ^ k := pow_le_pow_left₀ hratio_nn h1 k
      _ = Real.exp (-((k : ℝ) * (U.card : ℝ) / (n : ℝ))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (Real.log ((k : ℝ)⁻¹)) := by
          rw [Real.log_inv]; refine Real.exp_le_exp.mpr ?_
          have hmul : (n : ℝ) * Real.log (k : ℝ) ≤ (k : ℝ) * (U.card : ℝ) := by
            linarith [(div_le_iff₀ hk_pos).mp hU]
          rw [neg_le_neg_iff, le_div_iff₀ hn_pos]; linarith
      _ = (k : ℝ)⁻¹ := Real.exp_log (inv_pos.mpr hk_pos)
  have hpow_le : ((n - U.card : ℕ) : ℝ) ^ k ≤ (1 / (k : ℝ)) * (n : ℝ) ^ k := by
    rw [hsub_eq, mul_pow, mul_comm ((n : ℝ) ^ k), one_div]
    exact mul_le_mul_of_nonneg_right hexp_step (pow_nonneg hn_pos.le k)
  linarith

private lemma greedyPath_oneChoice_prob_ge {n : ℕ} [NeZero n] (hn : 40 ≤ n) :
    1 - Real.exp (-((40 * n : ℕ) : ℝ) * (1 / 40 : ℝ) ^ 2 / (2 * (1 / 20 : ℝ))) ≤
      (greedyPathStrategy n 1).probGraph
        (hasPathOrderGe (n - ⌊(1 / 20 : ℝ) * (n : ℝ)⌋₊)) (40 * n) := by
  classical
  let M : ℕ := n - ⌊(1 / 20 : ℝ) * (n : ℝ)⌋₊
  have hwin := prob_window_lt_le_exp (greedyPathStrategy n 1) 0 (40 * n)
    (fun s _ hist sq ↦ greedyPathChoice n 1 (0 + s) hist sq)
    (fun _ _ _ _ ↦ SemiRandomStrategy.ofDet_choose _ _ _ _)
    (fun _ ↦ True) (fun hist ↦ hasPathOrderGe M (semiRandomGraphOfHist hist))
    (fun _ _ hist ↦ maxPathLen (semiRandomGraphOfHist hist)) M
    (p := 1 / 20) (ε := 1 / 40) (by norm_num) (by norm_num) (by norm_num)
    (fun hM1 ↦ by
      have : M - 1 ≤ n := by dsimp only [M]; omega
      have hr : ((M - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      rw [Nat.cast_mul]; push_cast; linarith)
    (fun _ _ hist _ _ ↦ maxPathLen_mono (semiRandomGraphOfHist_isSpanningSubgraph_snoc hist _).le)
    (fun s _ hist _ hlt ↦ ?_)
    (fun hist _ hge ↦ (hasPathOrderGe_iff_le_maxPathLen _).mpr hge)
  · have hprob_eq : ∀ {a b : ℕ} (h : a = b),
        ((greedyPathStrategy n 1).historyPMF a).toMeasure.real
          {hist | hasPathOrderGe M (semiRandomGraphOfHist hist)} =
        ((greedyPathStrategy n 1).historyPMF b).toMeasure.real
          {hist | hasPathOrderGe M (semiRandomGraphOfHist hist)} :=
      fun h ↦ by subst h; rfl
    rw [SemiRandomStrategy.probGraph_def, ← hprob_eq (Nat.zero_add _)]
    have h0 : ((greedyPathStrategy n 1).historyPMF 0).toMeasure.real {hist₀ | True} = 1 := by simp
    rw [h0] at hwin; dsimp only [M] at hwin; exact hwin
  · let G := semiRandomGraphOfHist hist
    let L := longestPathList G
    let U := (outList n L).toFinset
    have hndL : L.Nodup := nodup_longestPathList G
    have hlenL : L.length = maxPathLen G := length_longestPathList G
    have hU_len : U.card = n - maxPathLen G := by
      rw [List.toFinset_card_of_nodup (nodup_outList n L), length_outList hndL, hlenL]
    have hU_ge : (n : ℝ) / 20 ≤ (U.card : ℝ) := by
      have hfl : (1 / 20 : ℝ) * (n : ℝ) - 1 < (⌊(1 / 20 : ℝ) * (n : ℝ)⌋₊ : ℝ) :=
        sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
      have hle_n : maxPathLen G ≤ n := maxPathLen_le G
      have hdef : ⌊(1 / 20 : ℝ) * (n : ℝ)⌋₊ + 1 ≤ n - maxPathLen G := by
        dsimp only [M] at hlt; change maxPathLen G < _ at hlt; omega
      have hUr : (⌊(1 / 20 : ℝ) * (n : ℝ)⌋₊ : ℝ) + 1 ≤ (U.card : ℝ) := by
        rw [hU_len]; exact_mod_cast hdef
      linarith
    let Hit : Finset (Fin 1 → Fin n) := Finset.univ.filter fun sq ↦ sq 0 ∈ U
    have hHit_card : Hit.card = U.card :=
      Finset.card_bij (fun sq _ ↦ sq 0) (fun sq hsq ↦ (Finset.mem_filter.mp hsq).2)
        (fun sq₁ _ sq₂ _ h ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h)
        (fun u hu ↦ ⟨fun _ ↦ u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)
    have hsub : Hit ⊆ Finset.univ.filter fun sq : Fin 1 → Fin n ↦
        maxPathLen G + 1 ≤ maxPathLen (semiRandomGraphOfHist
          (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
            (sq (greedyPathChoice n 1 (0 + s) hist sq).1,
              (greedyPathChoice n 1 (0 + s) hist sq).2))) := fun sq hsq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsq ⊢
      exact greedyPath_step_extend hist sq ⟨0, by simpa [U] using (Finset.mem_filter.mp hsq).2⟩
    have hcast : (U.card : ℝ) ≤ ((Finset.univ.filter fun sq : Fin 1 → Fin n ↦
        maxPathLen G + 1 ≤ maxPathLen (semiRandomGraphOfHist
          (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
            (sq (greedyPathChoice n 1 (0 + s) hist sq).1,
              (greedyPathChoice n 1 (0 + s) hist sq).2)))).card : ℝ) := by
      rw [← hHit_card]; exact_mod_cast Finset.card_le_card hsub
    rw [pow_one]; linarith

/-- For every `k ≥ 1`, `semiRandomTau hamiltonianProp k` is finite. -/
theorem semiRandomTau_hamiltonianProp_ne_top {k : ℕ} (hk : 1 ≤ k) :
    semiRandomTau hamiltonianProp k ≠ ⊤ := by
  have h1 : semiRandomTau hamiltonianProp 1 ≤
      ENNReal.ofReal (40 + 80 * Real.sqrt (1 / 20 : ℝ)) := by
    refine semiRandomTau_hamiltonianProp_le_of_hasPathOrderGe le_rfl (c := 40)
      (ε := 1 / 20) (by norm_num) (by norm_num) le_rfl (t₁ := fun n ↦ 40 * n) ?_ ?_
    · refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn_ne : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      rw [ENNReal.div_le_iff_le_mul (Or.inl hn_ne) (Or.inl (ENNReal.natCast_ne_top n)),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast n,
        ← ENNReal.ofReal_mul' (Nat.cast_nonneg n)]
      refine ENNReal.ofReal_le_ofReal ?_
      exact_mod_cast (le_refl (40 * n))
    · intro q hq
      have hrate : (0 : ℝ) < (1 / 40 : ℝ) ^ 2 / (2 * (1 / 20 : ℝ)) := by positivity
      have hdom : Tendsto (fun n : ℕ ↦
          Real.exp (-((40 * n : ℕ) : ℝ) * (1 / 40 : ℝ) ^ 2 / (2 * (1 / 20 : ℝ))))
          Filter.atTop (nhds 0) := by
        have hlin : Tendsto (fun n : ℕ ↦
            ((40 * n : ℕ) : ℝ) * ((1 / 40 : ℝ) ^ 2 / (2 * (1 / 20 : ℝ))))
            Filter.atTop Filter.atTop := by
          refine Tendsto.atTop_mul_const hrate ?_
          exact (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 40)).congr
            fun n ↦ by simp
        have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
        refine hcomp.congr fun n ↦ by dsimp only [Function.comp_apply]; congr 1; ring
      filter_upwards [eventually_ge_atTop 40,
        hdom.eventually (Iio_mem_nhds (show 0 < 1 - q by linarith [hq.2]))] with n hn hexp _
      exact ⟨greedyPathStrategy n 1, by linarith [greedyPath_oneChoice_prob_ge (n := n) hn]⟩
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((semiRandomTau_anti_choices hamiltonianProp hk).trans h1)

/-- For every `k ≥ 1`, `evenSemiRandomTau hamiltonianProp k` is finite. -/
theorem evenSemiRandomTau_hamiltonianProp_ne_top {k : ℕ} (hk : 1 ≤ k) :
    evenSemiRandomTau hamiltonianProp k ≠ ⊤ :=
  ne_top_of_le_ne_top (semiRandomTau_hamiltonianProp_ne_top hk)
    (evenSemiRandomTau_le_semiRandomTau hamiltonianProp k)

private lemma greedyPath_phase1_prob_ge {n k : ℕ} [NeZero n] (hk : 1024 ≤ k) :
    let _ : NeZero k := ⟨by omega⟩
    let ε : ℝ := 2 * Real.log (k : ℝ) / (k : ℝ)
    let p : ℝ := 1 - 1 / (k : ℝ)
    let ε_ch : ℝ := 1 / (2 * (k : ℝ))
    1 - Real.exp (-(n : ℝ) * ε_ch ^ 2 / (2 * p)) ≤
      (greedyPathStrategy n k).probGraph
        (hasPathOrderGe (n - ⌊ε * (n : ℝ)⌋₊)) n := by
  classical
  let _ : NeZero k := ⟨by omega⟩; dsimp only
  let ε : ℝ := 2 * Real.log (k : ℝ) / (k : ℝ); let M : ℕ := n - ⌊ε * (n : ℝ)⌋₊
  let p : ℝ := 1 - 1 / (k : ℝ); let ε_ch : ℝ := 1 / (2 * (k : ℝ))
  have hk_real : (1024 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (k : ℝ) := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have h16 : (2 : ℝ) ≤ Real.log 16 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]; push_cast; linarith
    exact h16.trans (Real.log_le_log (by norm_num) (by linarith))
  have hp0 : 0 < p := by
    dsimp only [p]; linarith [one_div_le_one_div_of_le (show (0 : ℝ) < 1024 by norm_num) hk_real]
  have hp1 : p ≤ 1 := by dsimp only [p]; linarith [one_div_nonneg.mpr hk_pos.le]
  have hM_bound : 1 ≤ M → ((M - 1 : ℕ) : ℝ) ≤ (p - ε_ch) * (n : ℝ) := fun hM1 ↦ by
    have hfl_gt : ε * (n : ℝ) - 1 < (⌊ε * (n : ℝ)⌋₊ : ℝ) :=
      sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
    have hsub_le : ((M - 1 : ℕ) : ℝ) ≤ (n : ℝ) - (⌊ε * (n : ℝ)⌋₊ : ℝ) - 1 := by
      have hle_fl : ⌊ε * (n : ℝ)⌋₊ ≤ n := by dsimp only [M] at hM1; omega
      rw [Nat.cast_sub hM1, Nat.cast_sub hle_fl, Nat.cast_one]
    have hpe : 1 - ε ≤ p - ε_ch := by
      dsimp only [p, ε_ch, ε]
      have : 3 / (2 * (k : ℝ)) ≤ 2 * Real.log (k : ℝ) / (k : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hk_pos]; nlinarith
      have hsub : 1 - 1 / (k : ℝ) - 1 / (2 * (k : ℝ)) = 1 - 3 / (2 * (k : ℝ)) := by
        field_simp [hk_pos.ne']; ring
      linarith
    linarith [mul_le_mul_of_nonneg_right hpe (Nat.cast_nonneg n)]
  have hwin := prob_window_lt_le_exp (greedyPathStrategy n k) 0 n
    (fun s _ hist sq ↦ greedyPathChoice n k (0 + s) hist sq)
    (fun _ _ _ _ ↦ SemiRandomStrategy.ofDet_choose _ _ _ _)
    (fun _ ↦ True) (fun hist ↦ hasPathOrderGe M (semiRandomGraphOfHist hist))
    (fun _ _ hist ↦ maxPathLen (semiRandomGraphOfHist hist)) M hp0 hp1 (by positivity) hM_bound
    (fun _ _ hist _ _ ↦ maxPathLen_mono (semiRandomGraphOfHist_isSpanningSubgraph_snoc hist _).le)
    (fun s _ hist _ hlt ↦ ?_)
    (fun hist _ hge ↦ (hasPathOrderGe_iff_le_maxPathLen _).mpr hge)
  · have hprob_eq : ∀ {a b : ℕ} (h : a = b),
        ((greedyPathStrategy n k).historyPMF a).toMeasure.real
          {hist | hasPathOrderGe M (semiRandomGraphOfHist hist)} =
        ((greedyPathStrategy n k).historyPMF b).toMeasure.real
          {hist | hasPathOrderGe M (semiRandomGraphOfHist hist)} :=
      fun h ↦ by subst h; rfl
    rw [SemiRandomStrategy.probGraph_def, ← hprob_eq (Nat.zero_add _)]
    have h0 : ((greedyPathStrategy n k).historyPMF 0).toMeasure.real {hist₀ | True} = 1 := by simp
    rw [h0] at hwin; dsimp only [M, ε, p, ε_ch] at hwin ⊢; exact hwin
  · let G := semiRandomGraphOfHist hist
    let L := longestPathList G
    let U := (outList n L).toFinset
    have hndL : L.Nodup := nodup_longestPathList G
    have hlenL : L.length = maxPathLen G := length_longestPathList G
    have hU_len : U.card = n - maxPathLen G := by
      rw [List.toFinset_card_of_nodup (nodup_outList n L), length_outList hndL, hlenL]
    have hU_ge : (n : ℝ) * Real.log (k : ℝ) / (k : ℝ) ≤ (U.card : ℝ) := by
      have hfl_ge : ε * (n : ℝ) - 1 < (⌊ε * (n : ℝ)⌋₊ : ℝ) :=
        sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
      have hle_n : maxPathLen G ≤ n := maxPathLen_le G
      have hdef_gt : ⌊ε * (n : ℝ)⌋₊ + 1 ≤ n - maxPathLen G := by
        dsimp only [M] at hlt; change maxPathLen G < _ at hlt; omega
      have hUr : (⌊ε * (n : ℝ)⌋₊ : ℝ) + 1 ≤ (U.card : ℝ) := by rw [hU_len]; exact_mod_cast hdef_gt
      have h21 : (n : ℝ) * Real.log (k : ℝ) / (k : ℝ) ≤ ε * (n : ℝ) := by
        dsimp only [ε]
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hpos : 0 ≤ (n : ℝ) * Real.log (k : ℝ) / (k : ℝ) :=
          div_nonneg (mul_nonneg hn_nn (by linarith)) hk_pos.le
        have heq : ε * (n : ℝ) = 2 * ((n : ℝ) * Real.log (k : ℝ) / (k : ℝ)) := by
          dsimp only [ε]; ring
        linarith
      linarith
    have hsub : (Finset.univ.filter fun sq : Fin k → Fin n ↦ ∃ j : Fin k, sq j ∈ U) ⊆
        Finset.univ.filter fun sq : Fin k → Fin n ↦
          maxPathLen G + 1 ≤ maxPathLen (semiRandomGraphOfHist
            (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
              (sq (greedyPathChoice n k (0 + s) hist sq).1,
                (greedyPathChoice n k (0 + s) hist sq).2))) := fun sq hsq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsq ⊢
      obtain ⟨j, hj⟩ := hsq
      exact greedyPath_step_extend hist sq ⟨j, by simpa [U] using hj⟩
    exact (card_squares_hit_ge (by omega) U hU_ge).trans
      (Nat.cast_le.mpr (Finset.card_le_card hsub))

private lemma two_log_div_le_one_twentieth {k : ℕ} (hk : 1024 ≤ k) :
    2 * Real.log (k : ℝ) / (k : ℝ) ≤ 1 / 20 := by
  have hk_r : (1024 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hx_pos : 0 < xFourth k := by
    rw [xFourth_def]; positivity
  have hlog : Real.log (k : ℝ) ≤ 4 * xFourth k := by
    have hpow4 : (k : ℝ) = xFourth k ^ 4 := (xFourth_pow_four k).symm
    have hlog4 : Real.log (k : ℝ) = 4 * Real.log (xFourth k) := by
      conv_lhs => rw [hpow4, Real.log_pow]
      push_cast; rfl
    rw [hlog4]; linarith [Real.log_le_sub_one_of_pos hx_pos]
  have h160 : 160 * xFourth k ≤ (k : ℝ) := by
    have h4 : (160 * xFourth k) ^ 4 ≤ (k : ℝ) ^ 4 := by
      rw [mul_pow, xFourth_pow_four]
      have hk3 : (160 : ℝ) ^ 4 ≤ (k : ℝ) ^ 3 := by
        have h1024 : (160 : ℝ) ^ 4 ≤ (1024 : ℝ) ^ 3 := by norm_num
        exact h1024.trans (pow_le_pow_left₀ (by norm_num) hk_r 3)
      calc (160 : ℝ) ^ 4 * (k : ℝ) ≤ (k : ℝ) ^ 3 * (k : ℝ) :=
            mul_le_mul_of_nonneg_right hk3 hk_pos.le
        _ = (k : ℝ) ^ 4 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) hk_pos.le h4
  rw [div_le_iff₀ hk_pos]; linarith

/-- Quantitative two-sided bounds on the Hamiltonian cycle threshold for large `k`
(`1024 ≤ k`, Section 5.2 Theorem 5.2):
`1 ≤ semiRandomTau hamiltonianProp k ≤ 1 + 114 * √(log k / k)`. -/
theorem semiRandomTau_hamiltonianProp_large_choices_bounds {k : ℕ} (hk : 1024 ≤ k) :
    (1 : ℝ≥0∞) ≤ semiRandomTau hamiltonianProp k ∧
      semiRandomTau hamiltonianProp k ≤
        ENNReal.ofReal (1 + 114 * Real.sqrt (Real.log k / k)) := by
  refine ⟨one_le_semiRandomTau_hamiltonianProp k, ?_⟩
  let _ : NeZero k := ⟨by omega⟩
  let ε : ℝ := 2 * Real.log (k : ℝ) / (k : ℝ)
  have hk_r : (1024 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  have hε_le : ε ≤ 1 / 20 := two_log_div_le_one_twentieth hk
  have hclean : semiRandomTau hamiltonianProp k ≤
      ENNReal.ofReal (1 + 80 * Real.sqrt ε) := by
    refine semiRandomTau_hamiltonianProp_le_of_hasPathOrderGe (by omega)
      (c := 1) (ε := ε) zero_le_one hε0 hε_le (t₁ := fun n ↦ n) ?_ ?_
    · refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn_ne : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      rw [ENNReal.div_self hn_ne (ENNReal.natCast_ne_top n), ENNReal.ofReal_one]
    · intro q hq
      let p : ℝ := 1 - 1 / (k : ℝ); let ε_ch : ℝ := 1 / (2 * (k : ℝ))
      have hp0 : 0 < p := by
        dsimp only [p]; linarith [one_div_le_one_div_of_le (show (0 : ℝ) < 1024 by norm_num) hk_r]
      have hrate : 0 < ε_ch ^ 2 / (2 * p) := by positivity
      have hdom : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * ε_ch ^ 2 / (2 * p)))
          Filter.atTop (nhds 0) := by
        have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε_ch ^ 2 / (2 * p)))
            Filter.atTop Filter.atTop :=
          Tendsto.atTop_mul_const hrate tendsto_natCast_atTop_atTop
        have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
        refine hcomp.congr fun n ↦ by dsimp only [Function.comp_apply]; congr 1; ring
      filter_upwards [eventually_gt_atTop 0,
        hdom.eventually (Iio_mem_nhds (show 0 < 1 - q by linarith [hq.2]))] with n _ hexp _
      exact ⟨greedyPathStrategy n k, by linarith [greedyPath_phase1_prob_ge (n := n) hk]⟩
  refine hclean.trans (ENNReal.ofReal_le_ofReal ?_)
  have hsqrt : Real.sqrt ε = Real.sqrt 2 * Real.sqrt (Real.log (k : ℝ) / (k : ℝ)) := by
    dsimp only [ε]; rw [mul_div_assoc, Real.sqrt_mul (by norm_num)]
  have h80 : 80 * Real.sqrt 2 ≤ 114 := by
    have hsq : (80 * Real.sqrt 2) ^ 2 ≤ 114 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  rw [hsqrt]; nlinarith [Real.sqrt_nonneg (Real.log (k : ℝ) / (k : ℝ))]

/-- Quantitative two-sided bounds on the even-order Hamiltonian cycle threshold for large `k`
(`1024 ≤ k`):
`1 ≤ evenSemiRandomTau hamiltonianProp k ≤ 1 + 114 * √(log k / k)`. -/
theorem evenSemiRandomTau_hamiltonianProp_large_choices_bounds {k : ℕ} (hk : 1024 ≤ k) :
    (1 : ℝ≥0∞) ≤ evenSemiRandomTau hamiltonianProp k ∧
      evenSemiRandomTau hamiltonianProp k ≤
        ENNReal.ofReal (1 + 114 * Real.sqrt (Real.log k / k)) :=
  ⟨one_le_evenSemiRandomTau_hamiltonianProp k,
    (evenSemiRandomTau_le_semiRandomTau hamiltonianProp k).trans
      (semiRandomTau_hamiltonianProp_large_choices_bounds hk).2⟩

private lemma toReal_hamiltonianProp_large_bounds {k : ℕ} (hk : 1024 ≤ k) :
    (1 : ℝ) ≤ (semiRandomTau hamiltonianProp k).toReal ∧
      (semiRandomTau hamiltonianProp k).toReal ≤
        1 + 114 * Real.sqrt (Real.log k / k) := by
  obtain ⟨hlow, hhigh⟩ := semiRandomTau_hamiltonianProp_large_choices_bounds hk
  refine ⟨?_, ?_⟩
  · have h := ENNReal.toReal_mono (semiRandomTau_hamiltonianProp_ne_top (by omega)) hlow
    rwa [ENNReal.toReal_one] at h
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhigh
    rwa [ENNReal.toReal_ofReal (by positivity)] at h

private lemma toReal_evenHamiltonianProp_large_bounds {k : ℕ} (hk : 1024 ≤ k) :
    (1 : ℝ) ≤ (evenSemiRandomTau hamiltonianProp k).toReal ∧
      (evenSemiRandomTau hamiltonianProp k).toReal ≤
        1 + 114 * Real.sqrt (Real.log k / k) := by
  obtain ⟨hlow, hhigh⟩ := evenSemiRandomTau_hamiltonianProp_large_choices_bounds hk
  refine ⟨?_, ?_⟩
  · have h := ENNReal.toReal_mono (evenSemiRandomTau_hamiltonianProp_ne_top (by omega)) hlow
    rwa [ENNReal.toReal_one] at h
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhigh
    rwa [ENNReal.toReal_ofReal (by positivity)] at h

/-- Big-$O$ error bound as `k → ∞` (Section 5.2 Theorem 5.2):
`(semiRandomTau hamiltonianProp k).toReal - 1 =O[atTop] √(log k / k)`. -/
theorem isBigO_semiRandomTau_hamiltonianProp_large_choices :
    (fun k : ℕ ↦ (semiRandomTau hamiltonianProp k).toReal - 1) =O[Filter.atTop]
      (fun k : ℕ ↦ Real.sqrt (Real.log k / k)) := by
  refine IsBigO.of_bound 114 ?_
  filter_upwards [eventually_ge_atTop 1024] with k hk
  obtain ⟨hlow, hhigh⟩ := toReal_hamiltonianProp_large_bounds hk
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  linarith

/-- Big-$O$ error bound as `k → ∞` along even orders:
`(evenSemiRandomTau hamiltonianProp k).toReal - 1 =O[atTop] √(log k / k)`. -/
theorem isBigO_evenSemiRandomTau_hamiltonianProp_large_choices :
    (fun k : ℕ ↦ (evenSemiRandomTau hamiltonianProp k).toReal - 1) =O[Filter.atTop]
      (fun k : ℕ ↦ Real.sqrt (Real.log k / k)) := by
  refine IsBigO.of_bound 114 ?_
  filter_upwards [eventually_ge_atTop 1024] with k hk
  obtain ⟨hlow, hhigh⟩ := toReal_evenHamiltonianProp_large_bounds hk
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  linarith

private lemma tendsto_sqrt_log_div_atTop_ham :
    Tendsto (fun k : ℕ ↦ Real.sqrt (Real.log (k : ℝ) / (k : ℝ))) Filter.atTop (nhds 0) := by
  have hlog : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
    (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
      Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0)).comp
      tendsto_natCast_atTop_atTop
  have hres := Real.continuous_sqrt.continuousAt.tendsto.comp hlog
  dsimp only [Function.comp_def] at hres
  rwa [Real.sqrt_zero] at hres

/-- Limit `(semiRandomTau hamiltonianProp k).toReal → 1` as `k → ∞`. -/
theorem tendsto_semiRandomTau_hamiltonianProp_large_choices :
    Tendsto (fun k : ℕ ↦ (semiRandomTau hamiltonianProp k).toReal)
      Filter.atTop (nhds 1) := by
  have hupper : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 114 * Real.sqrt (Real.log k / k))
      Filter.atTop (nhds 1) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_sqrt_log_div_atTop_ham.const_mul 114)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1024] with k hk
    exact (toReal_hamiltonianProp_large_bounds hk).1
  · filter_upwards [eventually_ge_atTop 1024] with k hk
    exact (toReal_hamiltonianProp_large_bounds hk).2

/-- Limit `(evenSemiRandomTau hamiltonianProp k).toReal → 1` as `k → ∞`. -/
theorem tendsto_evenSemiRandomTau_hamiltonianProp_large_choices :
    Tendsto (fun k : ℕ ↦ (evenSemiRandomTau hamiltonianProp k).toReal)
      Filter.atTop (nhds 1) := by
  have hupper : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 114 * Real.sqrt (Real.log k / k))
      Filter.atTop (nhds 1) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_sqrt_log_div_atTop_ham.const_mul 114)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1024] with k hk
    exact (toReal_evenHamiltonianProp_large_bounds hk).1
  · filter_upwards [eventually_ge_atTop 1024] with k hk
    exact (toReal_evenHamiltonianProp_large_bounds hk).2

end LargeChoicesHamiltonian

end Papers.arxiv_2302_13330
