module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dogan Kutay Pekcan, Ender Ayanoglu,
   "Achieving Optimum Received Power with Elementwise Updates in the Least Number of Steps for
   Discrete-Phase RISs", arXiv:2311.07686 (v1), https://arxiv.org/abs/2311.07686, DOI:
   https://doi.org/10.1109/OJCOMS.2024.3386559. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2311_07686.OptimalityConditions
public import «Papers».arxiv_2311_07686.Periodicity
public import «Papers».arxiv_2311_07686.SystemModel

import Mathlib.Tactic.FinCases

/-!
# Source Discrepancy Counterexamples and Repairs

Formalization of four local source discrepancies in `arXiv:2311.07686v1`, together with their
sharp repairs and a joint non-vacuity witness for the standing assumptions:

1. `problem.tex:69-74` (`\label{eqn:lemma2}`): sufficiency failure of the self-referential cosine
   maximization condition (`errata_lemma_sufficiency_counterexample`), and its sharp repair via
   fixing $\mu^*$ at an optimal configuration (`errata_lemma_sufficiency_repair`).
2. `algorithm.tex:17-18`, `Nsteps.tex:7-10`, `fewerthanNsteps.tex:75-79`: boundary tie-breaking
   failure in Algorithms 1, 2, and 3 when the initial phase $\angle\mu$ hits a boundary $s_{nk}$,
   with explicit counterexamples (`errata_alg2_alg3_tiebreak_counterexample`,
   `errata_alg1_tiebreak_counterexample`) and recovery via left-limit initialization
   `leftPhaseIdx`.
3. `SystemModel.tex:25-27`: unconjugated `(P2)` formulation and extraction failure
   (`errata_p2_unconjugated_counterexample`) and its repair via conjugation (`errata_p2_repair`).
4. `fewerthanNsteps.tex:17-24, 43` (`\label{eqn:Rm}`): raw channel-phase minimum
   $\gamma_m = \min\{\alpha_{n_m, j}\}$ need not lie in $[0, 2\pi/K)$
   (`errata_gamma_range_counterexample`), repaired by modulo-$\omega$ reduction `reducedPhase`
   (`errata_gamma_range_repair`).
-/

public section
noncomputable section

namespace Papers.arxiv_2311_07686

open Complex Real
open scoped Matrix

/-! ### Private Polar and Evaluation Helpers -/

private lemma unitPhasor_re (θ : ℝ) : (unitPhasor θ).re = Real.cos θ := by
  rw [unitPhasor_def, Complex.exp_ofReal_mul_I_re]

private lemma unitPhasor_im (θ : ℝ) : (unitPhasor θ).im = Real.sin θ := by
  rw [unitPhasor_def, Complex.exp_ofReal_mul_I_im]

private lemma unitPhasor_ne_zero (θ : ℝ) : unitPhasor θ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_unitPhasor]; exact one_ne_zero)

private lemma arg_unitPhasor_of_mem_Ioc {θ : ℝ} (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi) :
    Complex.arg (unitPhasor θ) = θ := by
  rw [unitPhasor_def, Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨h1, h2⟩

private lemma realMod_two_pi_unitPhasor {θ : ℝ} (h0 : 0 ≤ θ) (h2 : θ ≤ Real.pi) :
    realMod (2 * Real.pi) (Complex.arg (unitPhasor θ)) = θ := by
  rw [arg_unitPhasor_of_mem_Ioc (by linarith [Real.pi_pos]) h2]
  exact realMod_eq_self h0 (by linarith [Real.pi_pos])

private lemma receivedPower_eq_re_sq_add_im_sq {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ)
    (θ : Fin N → ℝ) :
    receivedPower h₀ h θ =
      (receivedGain h₀ h θ).re ^ 2 + (receivedGain h₀ h θ).im ^ 2 := by
  rw [receivedPower_def, Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]

private lemma pairwise_lt_list_eq {L₁ L₂ : List ℝ} (h1 : L₁.Pairwise (· < ·))
    (h2 : L₂.Pairwise (· < ·)) (hset : L₁.toFinset = L₂.toFinset) : L₁ = L₂ := by
  have hn1 := (h1.imp ne_of_lt).nodup
  have hn2 := (h2.imp ne_of_lt).nodup
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ a b ↦ le_antisymm a b) (h1.imp le_of_lt)
    (h2.imp le_of_lt) (List.perm_of_nodup_nodup_toFinset_eq hn1 hn2 hset)

/-! ### Standing Hypotheses Non-Vacuity Witness -/

/-- Non-vacuity witness showing that all standing assumptions of the paper—$N \ge 2$, $K \ge 3$,
$h_0 \ne 0$, $h_n \ne 0$, distinct reduced phases (equivalently active-set cardinalities at most
$1$), and an optimal configuration with nonzero received gain—are jointly satisfiable. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (N K : ℕ) (h₀ : ℂ) (h : Fin N → ℂ) (k_opt : Fin N → Fin K),
      2 ≤ N ∧ 3 ≤ K ∧ h₀ ≠ 0 ∧ (∀ n, h n ≠ 0) ∧
      (∀ n₁ n₂, n₁ ≠ n₂ →
        reducedPhase K (chanPhase h n₁) ≠ reducedPhase K (chanPhase h n₂)) ∧
      (∀ z : Circle, (activeElements K (chanPhase h) z).card ≤ 1) ∧
      IsOptimalPhaseConfig K h₀ h k_opt ∧
      receivedGain h₀ h (configPhases K k_opt) ≠ 0 := by
  let h₀ : ℂ := 1
  let h : Fin 2 → ℂ := ![1, unitPhasor (Real.pi / 3)]
  have hh0 : h₀ ≠ 0 := one_ne_zero
  have hhnz : ∀ n : Fin 2, h n ≠ 0 := by
    intro n
    fin_cases n
    · exact one_ne_zero
    · exact unitPhasor_ne_zero _
  have hα0 : chanPhase h 0 = 0 := by
    rw [chanPhase_def]
    simp [h, realMod_eq_self (le_refl 0) Real.two_pi_pos]
  have hα1 : chanPhase h 1 = Real.pi / 3 := by
    rw [chanPhase_def]
    exact realMod_two_pi_unitPhasor (by positivity) (by linarith [Real.pi_pos])
  have hω : phaseStep 3 = 2 * Real.pi / 3 := phaseStep_def 3
  have hdist : ∀ n₁ n₂ : Fin 2, n₁ ≠ n₂ →
      reducedPhase 3 (chanPhase h n₁) ≠ reducedPhase 3 (chanPhase h n₂) := by
    intro n₁ n₂ hne
    fin_cases n₁ <;> fin_cases n₂ <;> dsimp at hne ⊢
    · exact absurd rfl hne
    · rw [hα0, hα1, reducedPhase_def, reducedPhase_def, hω]
      rw [realMod_eq_self (le_refl 0) (by positivity)]
      rw [realMod_eq_self (by positivity) (by linarith [Real.pi_pos])]
      linarith [Real.pi_pos]
    · rw [hα0, hα1, reducedPhase_def, reducedPhase_def, hω]
      rw [realMod_eq_self (le_refl 0) (by positivity)]
      rw [realMod_eq_self (by positivity) (by linarith [Real.pi_pos])]
      linarith [Real.pi_pos]
    · exact absurd rfl hne
  have hcard : ∀ z : Circle, (activeElements 3 (chanPhase h) z).card ≤ 1 :=
    (activeElements_card_le_one_iff (by decide) (chanPhase h)).mpr hdist
  obtain ⟨k_opt, hk_opt⟩ := exists_isOptimalPhaseConfig (by decide : 0 < 3) h₀ h
  let k0 : Fin 2 → Fin 3 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
  have hre : (receivedGain h₀ h (configPhases 3 k0)).re = 5 / 2 := by
    rw [receivedGain_def, cascadedGain_def, Fin.sum_univ_two]
    simp only [h₀, h, k0, configPhases_apply, discretePhase_def, Nat.cast_zero, zero_mul,
      unitPhasor_zero, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re,
      Complex.one_re, unitPhasor_re, Real.cos_pi_div_three]
    norm_num
  have hpow0 : 0 < receivedPower h₀ h (configPhases 3 k0) := by
    rw [receivedPower_eq_re_sq_add_im_sq, hre]
    positivity
  have hpow_opt : 0 < receivedPower h₀ h (configPhases 3 k_opt) := by
    rw [isOptimalPhaseConfig_def] at hk_opt
    exact lt_of_lt_of_le hpow0 (hk_opt k0)
  have hg_opt : receivedGain h₀ h (configPhases 3 k_opt) ≠ 0 := by
    intro hg0
    rw [receivedPower_def, hg0, norm_zero, zero_pow (by decide)] at hpow_opt
    exact lt_irrefl 0 hpow_opt
  exact ⟨2, 3, h₀, h, k_opt, le_rfl, le_rfl, hh0, hhnz, hdist, hcard, hk_opt, hg_opt⟩

/-! ### Algorithm Update Loop Model -/

/-- Single-step discrete phase advance $(\theta_n + \omega) \bmod \Phi_K$ on a subset `S`
of RIS elements (`algorithm.tex:21`, `Nsteps.tex:13`, `fewerthanNsteps.tex:83`). -/
def advanceSubset {N K : ℕ} (hK : 0 < K) (S : Finset (Fin N))
    (k : Fin N → Fin K) : Fin N → Fin K :=
  fun n ↦ if n ∈ S then ⟨((k n : ℕ) + 1) % K, Nat.mod_lt _ hK⟩ else k n

theorem advanceSubset_def {N K : ℕ} (hK : 0 < K) (S : Finset (Fin N))
    (k : Fin N → Fin K) :
    advanceSubset hK S k =
      fun n ↦ if n ∈ S then ⟨((k n : ℕ) + 1) % K, Nat.mod_lt _ hK⟩ else k n := by
  unfold advanceSubset; rfl

@[simp]
theorem advanceSubset_apply {N K : ℕ} (hK : 0 < K) (S : Finset (Fin N))
    (k : Fin N → Fin K) (n : Fin N) :
    advanceSubset hK S k n =
      if n ∈ S then ⟨((k n : ℕ) + 1) % K, Nat.mod_lt _ hK⟩ else k n := by
  unfold advanceSubset; rfl

/-- The incremental gain update formula in Algorithms 1, 2, and 3 matches `receivedGain` at
the updated discrete phase configuration. -/
theorem receivedGain_advanceSubset {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ)
    (S : Finset (Fin N)) (k : Fin N → Fin K) :
    receivedGain h₀ h (configPhases K (advanceSubset hK S k)) =
      receivedGain h₀ h (configPhases K k) +
        ∑ n ∈ S, h n * (unitPhasor (discretePhase K (advanceSubset hK S k n)) -
          unitPhasor (discretePhase K (k n))) := by
  rw [receivedGain_def, receivedGain_def, cascadedGain_def, cascadedGain_def]
  have hsplit : ∀ f : Fin N → ℂ,
      (∑ n : Fin N, f n) = (∑ n ∈ S, f n) + ∑ n ∈ Finset.univ \ S, f n := by
    intro f
    rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  rw [hsplit (fun n ↦ h n * unitPhasor (configPhases K (advanceSubset hK S k) n)),
    hsplit (fun n ↦ h n * unitPhasor (configPhases K k n))]
  have hrest :
      (∑ n ∈ Finset.univ \ S, h n * unitPhasor (configPhases K (advanceSubset hK S k) n)) =
        ∑ n ∈ Finset.univ \ S, h n * unitPhasor (configPhases K k n) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnot : n ∉ S := (Finset.mem_sdiff.mp hn).2
    rw [configPhases_apply, configPhases_apply, advanceSubset_apply,
      ite_eq_right_iff.mpr (fun hmem ↦ absurd hmem hnot)]
  rw [hrest]
  have hdiff :
      (∑ n ∈ S, h n * unitPhasor (configPhases K (advanceSubset hK S k) n)) =
        (∑ n ∈ S, h n * unitPhasor (configPhases K k n)) +
          ∑ n ∈ S, h n * (unitPhasor (discretePhase K (advanceSubset hK S k n)) -
            unitPhasor (discretePhase K (k n))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [configPhases_apply, configPhases_apply]
    ring
  rw [hdiff]
  ring

/-- Literal `if |g_l| > absgmax` configuration selection along a sequence of active batches
starting from `k₀`. -/
def algUpdateFold {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ)
    (batches : List (Finset (Fin N))) (k₀ : Fin N → Fin K) : Fin N → Fin K :=
  (batches.foldl
    (fun (st : (Fin N → Fin K) × (Fin N → Fin K) × ℝ) (S : Finset (Fin N)) ↦
      let k' := advanceSubset hK S st.1
      let n' := ‖receivedGain h₀ h (configPhases K k')‖
      if st.2.2 < n' then (k', k', n') else (k', st.2.1, st.2.2))
    (k₀, k₀, ‖receivedGain h₀ h (configPhases K k₀)‖)).2.1

theorem algUpdateFold_def {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ)
    (batches : List (Finset (Fin N))) (k₀ : Fin N → Fin K) :
    algUpdateFold hK h₀ h batches k₀ =
      (batches.foldl
        (fun (st : (Fin N → Fin K) × (Fin N → Fin K) × ℝ) (S : Finset (Fin N)) ↦
          let k' := advanceSubset hK S st.1
          let n' := ‖receivedGain h₀ h (configPhases K k')‖
          if st.2.2 < n' then (k', k', n') else (k', st.2.1, st.2.2))
        (k₀, k₀, ‖receivedGain h₀ h (configPhases K k₀)‖)).2.1 := by
  unfold algUpdateFold; rfl

private lemma mem_scanl_head {α β : Type*} (f : α → β → α) (l : List β) (a : α) :
    a ∈ l.scanl f a := by
  cases l with
  | nil => simp [List.scanl_nil]
  | cons b bs => simp [List.scanl_cons]

private lemma foldl_algFoldStep_inv {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ)
    (batches : List (Finset (Fin N))) (k_cur best₀ : Fin N → Fin K)
    (hbn : ‖receivedGain h₀ h (configPhases K k_cur)‖ ≤
      ‖receivedGain h₀ h (configPhases K best₀)‖) :
    let step : (Fin N → Fin K) × (Fin N → Fin K) × ℝ → Finset (Fin N) →
        (Fin N → Fin K) × (Fin N → Fin K) × ℝ :=
      fun st S ↦
        let k' := advanceSubset hK S st.1
        let n' := ‖receivedGain h₀ h (configPhases K k')‖
        if st.2.2 < n' then (k', k', n') else (k', st.2.1, st.2.2)
    let res := batches.foldl step
      (k_cur, best₀, ‖receivedGain h₀ h (configPhases K best₀)‖)
    ‖receivedGain h₀ h (configPhases K best₀)‖ ≤ res.2.2 ∧
      res.2.2 = ‖receivedGain h₀ h (configPhases K res.2.1)‖ ∧
      (res.2.1 = best₀ ∨ res.2.1 ∈ batches.scanl (fun k S ↦ advanceSubset hK S k) k_cur) ∧
      ∀ k' ∈ batches.scanl (fun k S ↦ advanceSubset hK S k) k_cur,
        receivedPower h₀ h (configPhases K k') ≤
          receivedPower h₀ h (configPhases K res.2.1) := by
  induction batches generalizing k_cur best₀ with
  | nil =>
    dsimp only
    rw [List.foldl_nil, List.scanl_nil]
    refine ⟨le_rfl, rfl, Or.inl rfl, fun k' hk' ↦ ?_⟩
    rw [List.mem_singleton] at hk'
    subst hk'
    rw [receivedPower_def, receivedPower_def]
    exact sq_le_sq' (by linarith [norm_nonneg (receivedGain h₀ h (configPhases K k'))]) hbn
  | cons S rest ih =>
    dsimp only
    rw [List.foldl_cons, List.scanl_cons]
    set k₁ := advanceSubset hK S k_cur
    set n₁ := ‖receivedGain h₀ h (configPhases K k₁)‖
    set n₀ := ‖receivedGain h₀ h (configPhases K best₀)‖
    by_cases hlt : n₀ < n₁
    · simp only [hlt, ↓reduceIte]
      obtain ⟨h0, h1, h2, h3⟩ := ih k₁ k₁ le_rfl
      refine ⟨le_trans hlt.le h0, h1, ?_, fun k' hk' ↦ ?_⟩
      · rcases h2 with heq | hmem
        · exact Or.inr (List.mem_cons_of_mem _ (by rw [heq]; exact mem_scanl_head _ rest k₁))
        · exact Or.inr (List.mem_cons_of_mem _ hmem)
      · rcases List.mem_cons.mp hk' with rfl | hmem
        · have hpow1 := h3 k₁ (mem_scanl_head _ rest k₁)
          have hpow0 : receivedPower h₀ h (configPhases K k') ≤
              receivedPower h₀ h (configPhases K k₁) := by
            rw [receivedPower_def, receivedPower_def]
            exact sq_le_sq' (by linarith [norm_nonneg (receivedGain h₀ h (configPhases K k'))])
              (le_trans hbn hlt.le)
          exact le_trans hpow0 hpow1
        · exact h3 k' hmem
    · simp only [hlt, ↓reduceIte]
      have hle : n₁ ≤ n₀ := not_lt.mp hlt
      obtain ⟨h0, h1, h2, h3⟩ := ih k₁ best₀ hle
      refine ⟨h0, h1, ?_, fun k' hk' ↦ ?_⟩
      · rcases h2 with heq | hmem
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem _ hmem)
      · rcases List.mem_cons.mp hk' with rfl | hmem
        · rw [receivedPower_def, receivedPower_def]
          exact sq_le_sq' (by linarith [norm_nonneg (receivedGain h₀ h (configPhases K k'))])
            (by rw [← h1]; exact le_trans hbn h0)
        · exact h3 k' hmem

/-- The configuration returned by `algUpdateFold` belongs to the `scanl` list of visited
configurations and maximizes `receivedPower` among all visited configurations. -/
theorem algUpdateFold_mem_and_max {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ)
    (batches : List (Finset (Fin N))) (k₀ : Fin N → Fin K) :
    algUpdateFold hK h₀ h batches k₀ ∈
        batches.scanl (fun k S ↦ advanceSubset hK S k) k₀ ∧
      ∀ k' ∈ batches.scanl (fun k S ↦ advanceSubset hK S k) k₀,
        receivedPower h₀ h (configPhases K k') ≤
          receivedPower h₀ h (configPhases K (algUpdateFold hK h₀ h batches k₀)) := by
  have hinv := foldl_algFoldStep_inv hK h₀ h batches k₀ k₀ le_rfl
  rw [algUpdateFold_def]
  refine ⟨?_, hinv.2.2.2⟩
  rcases hinv.2.2.1 with heq | hmem
  · rw [heq]
    exact mem_scanl_head _ batches k₀
  · exact hmem

/-! ### Erratum 1: Lemma (`problem.tex:69-74`, `eqn:lemma2`) Sufficiency Failure -/

/-- **Erratum 1 (`problem.tex:69-74`, `eqn:lemma2`)**: Satisfaction of the self-referential
cosine maximization condition $\theta_n = \arg\max_{\theta_n' \in \Phi_K}
\cos(\theta_n' + \alpha_n - \angle\mu)$ (where $\mu = g/|g|$ depends on $\boldsymbol{\theta}$)
is necessary for optimal configurations with $g \ne 0$, but **not** sufficient.
Witnessed by $N = 1, K = 2, h_0 = 1, \mathbf{h} = [2], k = [1]$ ($\theta_1 = \pi$), where all
standing assumptions hold ($h_0 \ne 0$, $h_n \ne 0$, $g = -1 \ne 0$) and $k$ strictly maximizes
the cosine against $\angle\mu = \pi$, yet $f_{\mathrm{rx}}([1]) = 1 < 9 = f_{\mathrm{rx}}([0])$. -/
theorem errata_lemma_sufficiency_counterexample :
    let h₀ : ℂ := 1
    let h : Fin 1 → ℂ := ![2]
    let k : Fin 1 → Fin 2 := ![⟨1, by decide⟩]
    let k_opt : Fin 1 → Fin 2 := ![⟨0, by decide⟩]
    h₀ ≠ 0 ∧ (∀ n, h n ≠ 0) ∧
      receivedGain h₀ h (configPhases 2 k) = -1 ∧
      receivedGain h₀ h (configPhases 2 k) ≠ 0 ∧
      (∀ n : Fin 1, ∀ k' : Fin 2, k' ≠ k n →
        Real.cos (discretePhase 2 k' + chanPhase h n -
            optUnitPhase (receivedGain h₀ h (configPhases 2 k))) <
          Real.cos (discretePhase 2 (k n) + chanPhase h n -
            optUnitPhase (receivedGain h₀ h (configPhases 2 k)))) ∧
      receivedPower h₀ h (configPhases 2 k) = 1 ∧
      receivedPower h₀ h (configPhases 2 k_opt) = 9 ∧
      ¬ IsOptimalPhaseConfig 2 h₀ h k := by
  intro h₀ h k k_opt
  have hh0 : h₀ ≠ 0 := one_ne_zero
  have hhnz : ∀ n : Fin 1, h n ≠ 0 := by
    intro n
    fin_cases n
    norm_num [h]
  have hω : phaseStep 2 = Real.pi := by
    rw [phaseStep_def]
    norm_num
  have hθk : discretePhase 2 (k 0) = Real.pi := by
    rw [discretePhase_def, hω]
    simp [k]
  have hg : receivedGain h₀ h (configPhases 2 k) = -1 := by
    rw [receivedGain_def, cascadedGain_def, Fin.sum_univ_one]
    simp only [h₀, h, Matrix.cons_val_zero, configPhases_apply, hθk, unitPhasor_def,
      Complex.exp_pi_mul_I]
    norm_num
  have hgne : receivedGain h₀ h (configPhases 2 k) ≠ 0 := by
    rw [hg]
    exact neg_ne_zero.mpr one_ne_zero
  have hα0 : chanPhase h 0 = 0 := by
    rw [chanPhase_def]
    have h2 : Complex.arg (h 0) = 0 := by
      have hreal : h 0 = ((2 : ℝ) : ℂ) := by simp [h]
      rw [hreal, Complex.arg_ofReal_of_nonneg (by norm_num)]
    rw [h2]
    exact realMod_eq_self (le_refl 0) Real.two_pi_pos
  have hψ : optUnitPhase (receivedGain h₀ h (configPhases 2 k)) = Real.pi := by
    rw [optUnitPhase_def, hg, Complex.arg_neg_one]
    exact realMod_eq_self Real.pi_pos.le (by linarith [Real.pi_pos])
  have hcos : ∀ n : Fin 1, ∀ k' : Fin 2, k' ≠ k n →
      Real.cos (discretePhase 2 k' + chanPhase h n -
          optUnitPhase (receivedGain h₀ h (configPhases 2 k))) <
        Real.cos (discretePhase 2 (k n) + chanPhase h n -
          optUnitPhase (receivedGain h₀ h (configPhases 2 k))) := by
    intro n k' hk'
    fin_cases n; fin_cases k' <;> dsimp at hk' ⊢
    · rw [hα0, hψ, hθk, discretePhase_def, hω]
      simp [Real.cos_neg, Real.cos_pi]
    · exact absurd rfl hk'
  have hpow_k : receivedPower h₀ h (configPhases 2 k) = 1 := by
    rw [receivedPower_def, hg, norm_neg, norm_one, one_pow]
  have hpow_opt : receivedPower h₀ h (configPhases 2 k_opt) = 9 := by
    rw [receivedPower_def, receivedGain_def, cascadedGain_def, Fin.sum_univ_one]
    have hθ0 : discretePhase 2 (k_opt 0) = 0 := by
      rw [discretePhase_def]
      simp [k_opt]
    simp only [h₀, h, configPhases_apply, hθ0, unitPhasor_zero, Matrix.cons_val_zero, mul_one]
    norm_num
  have hnot : ¬ IsOptimalPhaseConfig 2 h₀ h k := by
    intro hopt
    rw [isOptimalPhaseConfig_def] at hopt
    have hle := hopt k_opt
    linarith
  exact ⟨hh0, hhnz, hg, hgne, hcos, hpow_k, hpow_opt, hnot⟩

/-- Sharp repair of the `problem.tex` Lemma (`eqn:lemma2`): necessity (`lemma_necessity`)
holds for every optimal configuration with $g \ne 0$ and $h_n \ne 0$, and once $\mu^*$ is fixed
from an optimal configuration `k_opt` with nonzero gain, any `k` maximizing
$\cos(\theta_n + \alpha_n - \angle\mu^*)$ coincides with `k_opt` and `leftPhaseIdx`. -/
theorem errata_lemma_sufficiency_repair {N K : ℕ} (hK : 2 ≤ K) {h₀ : ℂ} {h : Fin N → ℂ}
    {k_opt k : Fin N → Fin K} (hopt : IsOptimalPhaseConfig K h₀ h k_opt)
    (hg : receivedGain h₀ h (configPhases K k_opt) ≠ 0) (hnz : ∀ n, h n ≠ 0)
    (hcos : ∀ n k',
      Real.cos (discretePhase K k' + chanPhase h n -
          optUnitPhase (receivedGain h₀ h (configPhases K k_opt))) ≤
        Real.cos (discretePhase K (k n) + chanPhase h n -
          optUnitPhase (receivedGain h₀ h (configPhases K k_opt)))) :
    k = k_opt ∧ IsOptimalPhaseConfig K h₀ h k ∧
      ∀ n, k n = leftPhaseIdx K (by omega) (chanPhase h n)
        (optUnitPhase (receivedGain h₀ h (configPhases K k_opt))) := by
  set g := receivedGain h₀ h (configPhases K k_opt)
  have hkn : ∀ n, k n = k_opt n := by
    intro n
    rcases circle_mem_openArc_or_eq_boundary hK (optUnitDirCircle g hg) (chanPhase h n) with
      ⟨m, hm, _⟩ | ⟨m, hm⟩
    · have hkopt_m : k_opt n = ⟨(m : ℤ).natMod K, Int.natMod_lt (by omega)⟩ :=
        optimal_eq_of_mem_openArc hK hopt hg (hnz n) hm
      rw [optUnitDirCircle_eq_unitCirclePhasor g hg] at hm
      obtain ⟨hstrict, _⟩ := prop1_unique_cos_max hK hm
      by_contra hne
      have hne' : k n ≠ ⟨(m : ℤ).natMod K, Int.natMod_lt (by omega)⟩ := by
        rwa [← hkopt_m]
      have hlt := hstrict (k n) hne'
      have hle := hcos n ⟨(m : ℤ).natMod K, Int.natMod_lt (by omega)⟩
      linarith
    · exact absurd hm (optimal_mu_ne_boundary hK hopt hg (hnz n) (m : ℤ))
  have hkeq : k = k_opt := funext hkn
  refine ⟨hkeq, hkeq ▸ hopt, fun n ↦ ?_⟩
  rw [hkn n]
  exact optimal_eq_leftPhaseIdx hK hopt hg (hnz n)

/-! ### Erratum 2: Algorithm 1, 2, 3 Step 4 / Step 5 Boundary Tie-Breaking -/

private lemma activeAtLambda_eq_singleton {N K : ℕ} {α : Fin N → ℝ}
    (hcard : ∀ z : Circle, (activeElements K α z).card ≤ 1) {lam : ℝ} {n₀ : Fin N}
    (hmem : n₀ ∈ activeAtLambda K α lam) :
    activeAtLambda K α lam = {n₀} := by
  rw [activeAtLambda_def] at hmem ⊢
  ext n
  simp only [Finset.mem_singleton]
  exact ⟨fun hn ↦ Finset.card_le_one.mp (hcard (Circle.exp lam)) n hn n₀ hmem,
    fun heq ↦ heq ▸ hmem⟩

/-- **Erratum 2a (`Nsteps.tex:7-10`, `fewerthanNsteps.tex:75-79`)**: In Algorithms 2 and 3,
initializing $\theta_n = \arg\max_{\theta_n' \in \Phi_K} \cos(\theta_n' + \alpha_n - \angle\mu)$ at
$\angle\mu = \alpha_0 - \pi/K$ hits the boundary $s_{n,0}$ whenever $\alpha_n - \alpha_0$ is a
multiple of $2\pi/K$, creating an exact two-way tie (`boundary_two_cos_maximizers`). Breaking
the tie against the left-limit rule causes Algorithms 2 and 3 to miss the optimum.
Witnessed by $N = 2, K = 2, h_0 = 1, \mathbf{h} = [1, e^{j\pi/3}]$ (distinct reduced phases),
where `k_bad = ![0, 1]` satisfies the Step 4/5 $\arg\max$ criterion at $\phi_0 = -\pi/2$ yet
every visited configuration in the 2-step loop has power $\le 3 < 7 = f_{\mathrm{rx}}([0, 0])$.
Replacing Step 4/5 with `leftPhaseIdx` recovers the global optimum $[0, 0]$. -/
theorem errata_alg2_alg3_tiebreak_counterexample :
    let h₀ : ℂ := 1
    let h : Fin 2 → ℂ := ![1, unitPhasor (Real.pi / 3)]
    let ϕ₀ : ℝ := realMod (2 * Real.pi) (Complex.arg h₀) - Real.pi / 2
    let batches : List (Finset (Fin 2)) := [{0}, {1}]
    let k_bad : Fin 2 → Fin 2 := ![⟨0, by decide⟩, ⟨1, by decide⟩]
    let k_opt : Fin 2 → Fin 2 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
    let k_left : Fin 2 → Fin 2 :=
      fun n ↦ leftPhaseIdx 2 (by decide) (chanPhase h n) ϕ₀
    h₀ ≠ 0 ∧ (∀ n, h n ≠ 0) ∧
      (∀ n₁ n₂, n₁ ≠ n₂ →
        reducedPhase 2 (chanPhase h n₁) ≠ reducedPhase 2 (chanPhase h n₂)) ∧
      (∀ z : Circle, (activeElements 2 (chanPhase h) z).card ≤ 1) ∧
      ϕ₀ = -Real.pi / 2 ∧
      sortedUpdateOffsets 2 (chanPhase h) ϕ₀ = [0, Real.pi / 3] ∧
      updateOffset 2 ϕ₀ (chanPhase h 0) = 0 ∧
      updateOffset 2 ϕ₀ (chanPhase h 1) = Real.pi / 3 ∧
      sortedGammas 2 (chanPhase h) = [0, Real.pi / 3] ∧
      equivClassR 2 (chanPhase h) 0 = {0} ∧
      equivClassR 2 (chanPhase h) (Real.pi / 3) = {1} ∧
      unitCirclePhasor ϕ₀ = boundaryCircle 2 (chanPhase h 0) 0 ∧
      (∀ n : Fin 2, ∀ k' : Fin 2,
        Real.cos (discretePhase 2 k' + chanPhase h n - ϕ₀) ≤
          Real.cos (discretePhase 2 (k_bad n) + chanPhase h n - ϕ₀)) ∧
      (∀ k' ∈ batches.scanl (fun k S ↦ advanceSubset (by decide) S k) k_bad,
        receivedPower h₀ h (configPhases 2 k') ≤ 3) ∧
      receivedPower h₀ h (configPhases 2 k_opt) = 7 ∧
      IsOptimalPhaseConfig 2 h₀ h k_opt ∧
      ¬ IsOptimalPhaseConfig 2 h₀ h (algUpdateFold (by decide) h₀ h batches k_bad) ∧
      k_left = ![⟨1, by decide⟩, ⟨1, by decide⟩] ∧
      algUpdateFold (by decide) h₀ h batches k_left = k_opt ∧
      IsOptimalPhaseConfig 2 h₀ h (algUpdateFold (by decide) h₀ h batches k_left) := by
  intro h₀ h ϕ₀ batches k_bad k_opt k_left
  have hh0 : h₀ ≠ 0 := one_ne_zero
  have hhnz : ∀ n : Fin 2, h n ≠ 0 := by
    intro n
    fin_cases n <;> dsimp
    · exact one_ne_zero
    · exact unitPhasor_ne_zero _
  have hα0 : chanPhase h 0 = 0 := by
    rw [chanPhase_def]
    simp [h, realMod_eq_self (le_refl 0) Real.two_pi_pos]
  have hα1 : chanPhase h 1 = Real.pi / 3 := by
    rw [chanPhase_def]
    exact realMod_two_pi_unitPhasor (by positivity) (by linarith [Real.pi_pos])
  have hω : phaseStep 2 = Real.pi := by
    rw [phaseStep_def]
    norm_num
  have hr0 : reducedPhase 2 (chanPhase h 0) = 0 := by
    rw [hα0, reducedPhase_def, hω]
    exact realMod_eq_self (le_refl 0) Real.pi_pos
  have hr1 : reducedPhase 2 (chanPhase h 1) = Real.pi / 3 := by
    rw [hα1, reducedPhase_def, hω]
    exact realMod_eq_self (by positivity) (by linarith [Real.pi_pos])
  have hdist : ∀ n₁ n₂ : Fin 2, n₁ ≠ n₂ →
      reducedPhase 2 (chanPhase h n₁) ≠ reducedPhase 2 (chanPhase h n₂) := by
    intro n₁ n₂ hne
    fin_cases n₁ <;> fin_cases n₂ <;> dsimp at hne ⊢
    · exact absurd rfl hne
    · rw [hr0, hr1]; linarith [Real.pi_pos]
    · rw [hr0, hr1]; linarith [Real.pi_pos]
    · exact absurd rfl hne
  have hcard : ∀ z : Circle, (activeElements 2 (chanPhase h) z).card ≤ 1 :=
    (activeElements_card_le_one_iff (by decide) (chanPhase h)).mpr hdist
  have hϕ0 : ϕ₀ = -Real.pi / 2 := by
    dsimp only [ϕ₀, h₀]
    rw [Complex.arg_one, realMod_eq_self (le_refl 0) Real.two_pi_pos]
    ring
  have hu0 : updateOffset 2 ϕ₀ (chanPhase h 0) = 0 := by
    rw [updateOffset_def, hϕ0, hα0, hω]
    have hadd : (0 : ℝ) - -Real.pi / 2 + Real.pi / ((2 : ℕ) : ℝ) =
        0 + (1 : ℤ) * Real.pi := by norm_num; ring
    rw [hadd, realMod_add_int_mul Real.pi_pos, realMod_eq_self (le_refl 0) Real.pi_pos]
  have hu1 : updateOffset 2 ϕ₀ (chanPhase h 1) = Real.pi / 3 := by
    rw [updateOffset_def, hϕ0, hα1, hω]
    have hadd : Real.pi / 3 - -Real.pi / 2 + Real.pi / ((2 : ℕ) : ℝ) =
        Real.pi / 3 + (1 : ℤ) * Real.pi := by norm_num; ring
    rw [hadd, realMod_add_int_mul Real.pi_pos,
      realMod_eq_self (by positivity) (by linarith [Real.pi_pos])]
  have hsuo : sortedUpdateOffsets 2 (chanPhase h) ϕ₀ = [0, Real.pi / 3] := by
    refine pairwise_lt_list_eq ?_ ?_ ?_
    · rw [sortedUpdateOffsets_def]
      exact (Finset.sortedLT_sort _).pairwise
    · simp [Real.pi_pos]
    · rw [sortedUpdateOffsets_def, Finset.sort_toFinset,
        sortedUpdateOffsets_eq_image_univ (by decide : 0 < 2)]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
        Finset.mem_singleton, hu0, hu1]
      tauto
  have hsg : sortedGammas 2 (chanPhase h) = [0, Real.pi / 3] := by
    refine pairwise_lt_list_eq ?_ ?_ ?_
    · rw [sortedGammas_def]
      exact (Finset.sortedLT_sort _).pairwise
    · simp [Real.pi_pos]
    · rw [sortedGammas_def, Finset.sort_toFinset, reducedClasses_def]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
        Finset.mem_singleton, hr0, hr1]
      tauto
  have heq0 : equivClassR 2 (chanPhase h) 0 = {0} := by
    ext n
    rw [mem_equivClassR, Finset.mem_singleton]
    fin_cases n <;> dsimp <;> constructor <;> intro hn
    · rfl
    · exact hr0
    · rw [hr1] at hn; linarith [Real.pi_pos]
    · cases hn
  have heq1 : equivClassR 2 (chanPhase h) (Real.pi / 3) = {1} := by
    ext n
    rw [mem_equivClassR, Finset.mem_singleton]
    fin_cases n <;> dsimp <;> constructor <;> intro hn
    · rw [hr0] at hn; linarith [Real.pi_pos]
    · cases hn
    · rfl
    · exact hr1
  have hbd : unitCirclePhasor ϕ₀ = boundaryCircle 2 (chanPhase h 0) 0 := by
    rw [unitCirclePhasor_def, boundaryCircle_def, boundaryAngle_def, hϕ0, hα0, hω]
    congr 1
    push_cast
    ring
  have hcos : ∀ n : Fin 2, ∀ k' : Fin 2,
      Real.cos (discretePhase 2 k' + chanPhase h n - ϕ₀) ≤
        Real.cos (discretePhase 2 (k_bad n) + chanPhase h n - ϕ₀) := by
    intro n k'
    fin_cases n <;> fin_cases k'
    · exact le_rfl
    · change Real.cos (discretePhase 2 ⟨1, by decide⟩ + chanPhase h 0 - ϕ₀) ≤
        Real.cos (discretePhase 2 (k_bad 0) + chanPhase h 0 - ϕ₀)
      rw [hα0, hϕ0, discretePhase_def, discretePhase_def, hω]
      rw [show ((⟨1, by decide⟩ : Fin 2) : ℕ) = 1 from rfl,
        show (k_bad 0 : ℕ) = 0 from rfl]
      push_cast
      rw [show (1 : ℝ) * Real.pi + 0 - -Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
        show (0 : ℝ) * Real.pi + 0 - -Real.pi / 2 = Real.pi / 2 by ring,
        Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    · change Real.cos (discretePhase 2 ⟨0, by decide⟩ + chanPhase h 1 - ϕ₀) ≤
        Real.cos (discretePhase 2 (k_bad 1) + chanPhase h 1 - ϕ₀)
      rw [hα1, hϕ0, discretePhase_def, discretePhase_def, hω]
      rw [show ((⟨0, by decide⟩ : Fin 2) : ℕ) = 0 from rfl,
        show (k_bad 1 : ℕ) = 1 from rfl]
      push_cast
      rw [show (0 : ℝ) * Real.pi + Real.pi / 3 - -Real.pi / 2 = Real.pi - Real.pi / 6 by ring,
        show (1 : ℝ) * Real.pi + Real.pi / 3 - -Real.pi / 2 = 2 * Real.pi - Real.pi / 6 by ring,
        Real.cos_pi_sub, Real.cos_two_pi_sub, Real.cos_pi_div_six]
      linarith [Real.sqrt_nonneg 3]
    · exact le_rfl
  have hpow_eval : ∀ k' : Fin 2 → Fin 2,
      (k' = ![⟨0, by decide⟩, ⟨0, by decide⟩] →
        receivedPower h₀ h (configPhases 2 k') = 7) ∧
      (k' = ![⟨0, by decide⟩, ⟨1, by decide⟩] →
        receivedPower h₀ h (configPhases 2 k') = 3) ∧
      (k' = ![⟨1, by decide⟩, ⟨0, by decide⟩] →
        receivedPower h₀ h (configPhases 2 k') = 1) ∧
      (k' = ![⟨1, by decide⟩, ⟨1, by decide⟩] →
        receivedPower h₀ h (configPhases 2 k') = 1) := by
    intro k'
    refine ⟨fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_⟩ <;>
    · rw [hk, receivedPower_eq_re_sq_add_im_sq, receivedGain_def, cascadedGain_def,
        Fin.sum_univ_two]
      simp only [h₀, h, configPhases_apply, discretePhase_def, hω, Matrix.cons_val_zero,
        Matrix.cons_val_one, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, unitPhasor_def,
        Complex.exp_pi_mul_I, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, mul_one, mul_neg,
        zero_add, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.cos_zero, Real.sin_zero, Real.cos_pi_div_three, Real.sin_pi_div_three]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hpow_opt : receivedPower h₀ h (configPhases 2 k_opt) = 7 := (hpow_eval k_opt).1 rfl
  have hk_all : ∀ k' : Fin 2 → Fin 2,
      (k' = ![⟨0, by decide⟩, ⟨0, by decide⟩] ∨ k' = ![⟨0, by decide⟩, ⟨1, by decide⟩] ∨
        k' = ![⟨1, by decide⟩, ⟨0, by decide⟩] ∨ k' = ![⟨1, by decide⟩, ⟨1, by decide⟩]) := by
    intro k'
    have h0 : k' 0 = ⟨0, by decide⟩ ∨ k' 0 = ⟨1, by decide⟩ := by
      obtain ⟨v, hv⟩ := k' 0
      match v with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
    have h1 : k' 1 = ⟨0, by decide⟩ ∨ k' 1 = ⟨1, by decide⟩ := by
      obtain ⟨v, hv⟩ := k' 1
      match v with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · left; ext n; fin_cases n <;> simp [h0, h1]
    · right; left; ext n; fin_cases n <;> simp [h0, h1]
    · right; right; left; ext n; fin_cases n <;> simp [h0, h1]
    · right; right; right; ext n; fin_cases n <;> simp [h0, h1]
  have hopt : IsOptimalPhaseConfig 2 h₀ h k_opt := by
    rw [isOptimalPhaseConfig_def, hpow_opt]
    intro k'
    rcases hk_all k' with h' | h' | h' | h'
    · rw [(hpow_eval k').1 h']
    · rw [(hpow_eval k').2.1 h']; norm_num
    · rw [(hpow_eval k').2.2.1 h']; norm_num
    · rw [(hpow_eval k').2.2.2 h']; norm_num
  have hscan_bad :
      batches.scanl (fun k S ↦ advanceSubset (by decide) S k) k_bad =
        [k_bad, ![⟨1, by decide⟩, ⟨1, by decide⟩], ![⟨1, by decide⟩, ⟨0, by decide⟩]] := by
    dsimp only [batches]
    simp only [List.scanl_cons, List.scanl_nil, List.cons.injEq, and_true, true_and]
    constructor <;> · ext n; fin_cases n <;> simp [advanceSubset_apply, k_bad]
  have hbad_le : ∀ k' ∈ batches.scanl (fun k S ↦ advanceSubset (by decide) S k) k_bad,
      receivedPower h₀ h (configPhases 2 k') ≤ 3 := by
    intro k' hk'
    rw [hscan_bad] at hk'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
    rcases hk' with rfl | rfl | rfl
    · rw [(hpow_eval k_bad).2.1 rfl]
    · rw [(hpow_eval _).2.2.2 rfl]; norm_num
    · rw [(hpow_eval _).2.2.1 rfl]; norm_num
  have hbad_not_opt :
      ¬ IsOptimalPhaseConfig 2 h₀ h (algUpdateFold (by decide) h₀ h batches k_bad) := by
    intro hopt_bad
    have hmem := (algUpdateFold_mem_and_max (by decide : 0 < 2) h₀ h batches k_bad).1
    have hle3 := hbad_le _ hmem
    rw [isOptimalPhaseConfig_def] at hopt_bad
    have hle7 := hopt_bad k_opt
    linarith
  have hkleft : k_left = ![⟨1, by decide⟩, ⟨1, by decide⟩] := by
    funext n
    fin_cases n
    · change leftPhaseIdx 2 (by decide) (chanPhase h 0) ϕ₀ = ⟨1, by decide⟩
      rw [leftPhaseIdx_def, leftStepIdx_def, hα0, hϕ0, hω]
      have hceil : ⌈(-Real.pi / 2 - 0) / Real.pi - 1 / 2⌉ = (-1 : ℤ) := by
        rw [Int.ceil_eq_iff]
        have hval : (-Real.pi / 2 - 0) / Real.pi - 1 / 2 = -1 := by
          field_simp [Real.pi_ne_zero]; ring
        rw [hval]
        norm_num
      rw [hceil]
      decide
    · change leftPhaseIdx 2 (by decide) (chanPhase h 1) ϕ₀ = ⟨1, by decide⟩
      rw [leftPhaseIdx_def, leftStepIdx_def, hα1, hϕ0, hω]
      have hceil : ⌈(-Real.pi / 2 - Real.pi / 3) / Real.pi - 1 / 2⌉ = (-1 : ℤ) := by
        rw [Int.ceil_eq_iff]
        have hval : (-Real.pi / 2 - Real.pi / 3) / Real.pi - 1 / 2 = -4 / 3 := by
          field_simp [Real.pi_ne_zero]; ring
        rw [hval]
        norm_num
      rw [hceil]
      decide
  have hscan_left :
      batches.scanl (fun k S ↦ advanceSubset (by decide) S k) k_left =
        [k_left, ![⟨0, by decide⟩, ⟨1, by decide⟩], k_opt] := by
    rw [hkleft]
    dsimp only [batches]
    simp only [List.scanl_cons, List.scanl_nil, List.cons.injEq, and_true, true_and]
    constructor <;> · ext n; fin_cases n <;> simp [advanceSubset_apply, k_opt]
  have hopt_in_left :
      k_opt ∈ batches.scanl (fun k S ↦ advanceSubset (by decide) S k) k_left := by
    rw [hscan_left]
    simp
  have hleft_out_eq : algUpdateFold (by decide) h₀ h batches k_left = k_opt := by
    have hmax := (algUpdateFold_mem_and_max (by decide : 0 < 2) h₀ h batches k_left).2 k_opt
      hopt_in_left
    rw [hpow_opt] at hmax
    rcases hk_all (algUpdateFold (by decide) h₀ h batches k_left) with h' | h' | h' | h'
    · exact h'
    · rw [(hpow_eval _).2.1 h'] at hmax; norm_num at hmax
    · rw [(hpow_eval _).2.2.1 h'] at hmax; norm_num at hmax
    · rw [(hpow_eval _).2.2.2 h'] at hmax; norm_num at hmax
  refine ⟨hh0, hhnz, hdist, hcard, hϕ0, hsuo, hu0, hu1, hsg, heq0, heq1, hbd, hcos, hbad_le,
    hpow_opt, hopt, hbad_not_opt, hkleft, hleft_out_eq, hleft_out_eq ▸ hopt⟩

/-- **Erratum 2b (`algorithm.tex:17-18`)**: In Algorithm 1, initializing $\theta_n =
\arg\max_{\theta_n' \in \Phi_K} \cos(\theta_n' + \alpha_n - 0)$ at $\angle\mu = 0$ hits the
boundary $s_{n,k}$ whenever $0 \in \{\lambda_1, \dots, \lambda_L\}$. With a non-left-limit
tie break, the $L - 1$ boundary-crossing steps miss the optimal arc $(\lambda_L : \lambda_1]$.
Witnessed by $N = 2, K = 3, h_0 = 10 e^{-j\pi/6}, \mathbf{h} = [e^{j\pi/3}, 1]$ (distinct reduced
phases), where `sortedLambdas` has $L = 6$ elements beginning at $\lambda_0 = 0$, `k_bad = ![0, 0]`
satisfies Step 4 at $\angle\mu = 0$, yet all $6$ visited configurations have power strictly below
$(10 + \sqrt{3})^2 = f_{\mathrm{rx}}([2, 0])$. Meanwhile `leftPhaseIdx` starts directly at the
optimal configuration $[2, 0]$. -/
theorem errata_alg1_tiebreak_counterexample :
    let h₀ : ℂ := (10 : ℂ) * unitPhasor (-Real.pi / 6)
    let h : Fin 2 → ℂ := ![unitPhasor (Real.pi / 3), 1]
    let lambdas := sortedLambdas 3 (chanPhase h)
    let batches := lambdas.dropLast.map (activeAtLambda 3 (chanPhase h))
    let k_bad : Fin 2 → Fin 3 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
    let k_opt : Fin 2 → Fin 3 := ![⟨2, by decide⟩, ⟨0, by decide⟩]
    let k_left : Fin 2 → Fin 3 :=
      fun n ↦ leftPhaseIdx 3 (by decide) (chanPhase h n) 0
    h₀ ≠ 0 ∧ (∀ n, h n ≠ 0) ∧
      (∀ n₁ n₂, n₁ ≠ n₂ →
        reducedPhase 3 (chanPhase h n₁) ≠ reducedPhase 3 (chanPhase h n₂)) ∧
      (∀ z : Circle, (activeElements 3 (chanPhase h) z).card ≤ 1) ∧
      lambdas =
        [0, Real.pi / 3, 2 * Real.pi / 3, Real.pi, 4 * Real.pi / 3, 5 * Real.pi / 3] ∧
      batches = [{0}, {1}, {0}, {1}, {0}] ∧
      unitCirclePhasor 0 = boundaryCircle 3 (chanPhase h 0) 0 ∧
      (∀ n : Fin 2, ∀ k' : Fin 3,
        Real.cos (discretePhase 3 k' + chanPhase h n - 0) ≤
          Real.cos (discretePhase 3 (k_bad n) + chanPhase h n - 0)) ∧
      receivedPower h₀ h (configPhases 3 k_opt) = (10 + Real.sqrt 3) ^ 2 ∧
      IsOptimalPhaseConfig 3 h₀ h k_opt ∧
      (∀ k' ∈ batches.scanl (fun k S ↦ advanceSubset (by decide) S k) k_bad,
        receivedPower h₀ h (configPhases 3 k') < (10 + Real.sqrt 3) ^ 2) ∧
      ¬ IsOptimalPhaseConfig 3 h₀ h (algUpdateFold (by decide) h₀ h batches k_bad) ∧
      k_left = k_opt ∧
      algUpdateFold (by decide) h₀ h batches k_left = k_opt ∧
      IsOptimalPhaseConfig 3 h₀ h (algUpdateFold (by decide) h₀ h batches k_left) := by
  intro h₀ h lambdas batches k_bad k_opt k_left
  have hh0 : h₀ ≠ 0 := mul_ne_zero (by norm_num) (unitPhasor_ne_zero _)
  have hhnz : ∀ n : Fin 2, h n ≠ 0 := by
    intro n
    fin_cases n <;> dsimp
    · exact unitPhasor_ne_zero _
    · exact one_ne_zero
  have hα0 : chanPhase h 0 = Real.pi / 3 := by
    rw [chanPhase_def]
    exact realMod_two_pi_unitPhasor (by positivity) (by linarith [Real.pi_pos])
  have hα1 : chanPhase h 1 = 0 := by
    rw [chanPhase_def]
    simp [h, realMod_eq_self (le_refl 0) Real.two_pi_pos]
  have hω : phaseStep 3 = 2 * Real.pi / 3 := phaseStep_def 3
  have hr0 : reducedPhase 3 (chanPhase h 0) = Real.pi / 3 := by
    rw [hα0, reducedPhase_def, hω]
    exact realMod_eq_self (by positivity) (by linarith [Real.pi_pos])
  have hr1 : reducedPhase 3 (chanPhase h 1) = 0 := by
    rw [hα1, reducedPhase_def, hω]
    exact realMod_eq_self (le_refl 0) (by positivity)
  have hdist : ∀ n₁ n₂ : Fin 2, n₁ ≠ n₂ →
      reducedPhase 3 (chanPhase h n₁) ≠ reducedPhase 3 (chanPhase h n₂) := by
    intro n₁ n₂ hne
    fin_cases n₁ <;> fin_cases n₂ <;> dsimp at hne ⊢
    · exact absurd rfl hne
    · rw [hr0, hr1]; linarith [Real.pi_pos]
    · rw [hr0, hr1]; linarith [Real.pi_pos]
    · exact absurd rfl hne
  have hcard : ∀ z : Circle, (activeElements 3 (chanPhase h) z).card ≤ 1 :=
    (activeElements_card_le_one_iff (by decide) (chanPhase h)).mpr hdist
  let tgt : List ℝ :=
    [0, Real.pi / 3, 2 * Real.pi / 3, Real.pi, 4 * Real.pi / 3, 5 * Real.pi / 3]
  have hlambdas : lambdas = tgt := by
    refine pairwise_lt_list_eq ?_ ?_ ?_
    · rw [show lambdas = sortedLambdas 3 (chanPhase h) from rfl, sortedLambdas_def]
      exact (Finset.sortedLT_sort _).pairwise
    · simp only [tgt, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
        or_false, false_implies, forall_const, forall_eq_or_imp, forall_eq, List.Pairwise.nil,
        and_true]
      repeat' first | constructor | linarith [Real.pi_pos]
    · rw [show lambdas = sortedLambdas 3 (chanPhase h) from rfl, sortedLambdas_def,
        Finset.sort_toFinset, boundaryAnglesSet_def]
      have r00 :
          realMod (2 * Real.pi) (boundaryAngle 3 (chanPhase h 0) ((0 : Fin 3) : ℤ)) = 0 := by
        rw [boundaryAngle_def, hα0, hω]
        push_cast
        rw [show ((0 : Fin 3) : ℕ) = 0 from rfl]
        push_cast
        rw [show Real.pi / 3 + ((0 : ℝ) - 1 / 2) * (2 * Real.pi / 3) = 0 by ring]
        exact realMod_eq_self (le_refl 0) Real.two_pi_pos
      have r01 :
          realMod (2 * Real.pi) (boundaryAngle 3 (chanPhase h 0) ((1 : Fin 3) : ℤ)) =
            2 * Real.pi / 3 := by
        rw [boundaryAngle_def, hα0, hω]
        push_cast
        rw [show ((1 : Fin 3) : ℕ) = 1 from rfl]
        push_cast
        rw [show Real.pi / 3 + ((1 : ℝ) - 1 / 2) * (2 * Real.pi / 3) = 2 * Real.pi / 3 by ring]
        exact realMod_eq_self (by positivity) (by linarith [Real.pi_pos])
      have r02 :
          realMod (2 * Real.pi) (boundaryAngle 3 (chanPhase h 0) ((2 : Fin 3) : ℤ)) =
            4 * Real.pi / 3 := by
        rw [boundaryAngle_def, hα0, hω]
        push_cast
        rw [show ((2 : Fin 3) : ℕ) = 2 from rfl]
        push_cast
        rw [show Real.pi / 3 + ((2 : ℝ) - 1 / 2) * (2 * Real.pi / 3) = 4 * Real.pi / 3 by ring]
        exact realMod_eq_self (by positivity) (by linarith [Real.pi_pos])
      have r10 :
          realMod (2 * Real.pi) (boundaryAngle 3 (chanPhase h 1) ((0 : Fin 3) : ℤ)) =
            5 * Real.pi / 3 := by
        rw [boundaryAngle_def, hα1, hω]
        push_cast
        rw [show ((0 : Fin 3) : ℕ) = 0 from rfl]
        push_cast
        rw [show (0 : ℝ) + ((0 : ℝ) - 1 / 2) * (2 * Real.pi / 3) =
            5 * Real.pi / 3 + (-1 : ℤ) * (2 * Real.pi) by push_cast; ring,
          realMod_add_int_mul Real.two_pi_pos]
        exact realMod_eq_self (by positivity) (by linarith [Real.pi_pos])
      have r11 :
          realMod (2 * Real.pi) (boundaryAngle 3 (chanPhase h 1) ((1 : Fin 3) : ℤ)) =
            Real.pi / 3 := by
        rw [boundaryAngle_def, hα1, hω]
        push_cast
        rw [show ((1 : Fin 3) : ℕ) = 1 from rfl]
        push_cast
        rw [show (0 : ℝ) + ((1 : ℝ) - 1 / 2) * (2 * Real.pi / 3) = Real.pi / 3 by ring]
        exact realMod_eq_self (by positivity) (by linarith [Real.pi_pos])
      have r12 :
          realMod (2 * Real.pi) (boundaryAngle 3 (chanPhase h 1) ((2 : Fin 3) : ℤ)) =
            Real.pi := by
        rw [boundaryAngle_def, hα1, hω]
        push_cast
        rw [show ((2 : Fin 3) : ℕ) = 2 from rfl]
        push_cast
        rw [show (0 : ℝ) + ((2 : ℝ) - 1 / 2) * (2 * Real.pi / 3) = Real.pi by ring]
        exact realMod_eq_self Real.pi_pos.le (by linarith [Real.pi_pos])
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, tgt,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨n, k, rfl⟩
        fin_cases n <;> fin_cases k
        · left; exact r00
        · right; right; left; exact r01
        · right; right; right; right; left; exact r02
        · right; right; right; right; right; exact r10
        · right; left; exact r11
        · right; right; right; left; exact r12
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨0, 0, r00⟩
        · exact ⟨1, 1, r11⟩
        · exact ⟨0, 1, r01⟩
        · exact ⟨1, 2, r12⟩
        · exact ⟨0, 2, r02⟩
        · exact ⟨1, 0, r10⟩
  have hact0 : activeAtLambda 3 (chanPhase h) 0 = {0} := by
    refine activeAtLambda_eq_singleton hcard ((mem_activeAtLambda ..).mpr ⟨⟨0, by decide⟩, ?_⟩)
    rw [boundaryCircle_def, boundaryAngle_def, hα0, hω]
    congr 1; push_cast; ring
  have hact1 : activeAtLambda 3 (chanPhase h) (Real.pi / 3) = {1} := by
    refine activeAtLambda_eq_singleton hcard ((mem_activeAtLambda ..).mpr ⟨⟨1, by decide⟩, ?_⟩)
    rw [boundaryCircle_def, boundaryAngle_def, hα1, hω]
    congr 1; push_cast; ring
  have hact2 : activeAtLambda 3 (chanPhase h) (2 * Real.pi / 3) = {0} := by
    refine activeAtLambda_eq_singleton hcard ((mem_activeAtLambda ..).mpr ⟨⟨1, by decide⟩, ?_⟩)
    rw [boundaryCircle_def, boundaryAngle_def, hα0, hω]
    congr 1; push_cast; ring
  have hact3 : activeAtLambda 3 (chanPhase h) Real.pi = {1} := by
    refine activeAtLambda_eq_singleton hcard ((mem_activeAtLambda ..).mpr ⟨⟨2, by decide⟩, ?_⟩)
    rw [boundaryCircle_def, boundaryAngle_def, hα1, hω]
    congr 1; push_cast; ring
  have hact4 : activeAtLambda 3 (chanPhase h) (4 * Real.pi / 3) = {0} := by
    refine activeAtLambda_eq_singleton hcard ((mem_activeAtLambda ..).mpr ⟨⟨2, by decide⟩, ?_⟩)
    rw [boundaryCircle_def, boundaryAngle_def, hα0, hω]
    congr 1; push_cast; ring
  have hbatches : batches = [{0}, {1}, {0}, {1}, {0}] := by
    dsimp only [batches]
    rw [hlambdas]
    simp [tgt, List.dropLast, hact0, hact1, hact2, hact3, hact4]
  have hbd : unitCirclePhasor 0 = boundaryCircle 3 (chanPhase h 0) 0 := by
    rw [unitCirclePhasor_def, boundaryCircle_def, boundaryAngle_def, hα0, hω]
    congr 1; push_cast; ring
  have hcos : ∀ n : Fin 2, ∀ k' : Fin 3,
      Real.cos (discretePhase 3 k' + chanPhase h n - 0) ≤
        Real.cos (discretePhase 3 (k_bad n) + chanPhase h n - 0) := by
    intro n k'
    fin_cases n <;> fin_cases k'
    · exact le_rfl
    · change Real.cos (discretePhase 3 ⟨1, by decide⟩ + chanPhase h 0 - 0) ≤
        Real.cos (discretePhase 3 (k_bad 0) + chanPhase h 0 - 0)
      rw [hα0, discretePhase_def, discretePhase_def, hω]
      rw [show ((⟨1, by decide⟩ : Fin 3) : ℕ) = 1 from rfl,
        show (k_bad 0 : ℕ) = 0 from rfl]
      push_cast
      rw [show (1 : ℝ) * (2 * Real.pi / 3) + Real.pi / 3 - 0 = Real.pi by ring,
        show (0 : ℝ) * (2 * Real.pi / 3) + Real.pi / 3 - 0 = Real.pi / 3 by ring,
        Real.cos_pi, Real.cos_pi_div_three]
      norm_num
    · change Real.cos (discretePhase 3 ⟨2, by decide⟩ + chanPhase h 0 - 0) ≤
        Real.cos (discretePhase 3 (k_bad 0) + chanPhase h 0 - 0)
      rw [hα0, discretePhase_def, discretePhase_def, hω]
      rw [show ((⟨2, by decide⟩ : Fin 3) : ℕ) = 2 from rfl,
        show (k_bad 0 : ℕ) = 0 from rfl]
      push_cast
      rw [show (2 : ℝ) * (2 * Real.pi / 3) + Real.pi / 3 - 0 = 2 * Real.pi - Real.pi / 3 by ring,
        show (0 : ℝ) * (2 * Real.pi / 3) + Real.pi / 3 - 0 = Real.pi / 3 by ring,
        Real.cos_two_pi_sub]
    · exact le_rfl
    · change Real.cos (discretePhase 3 ⟨1, by decide⟩ + chanPhase h 1 - 0) ≤
        Real.cos (discretePhase 3 (k_bad 1) + chanPhase h 1 - 0)
      rw [hα1, discretePhase_def, discretePhase_def, hω]
      rw [show ((⟨1, by decide⟩ : Fin 3) : ℕ) = 1 from rfl,
        show (k_bad 1 : ℕ) = 0 from rfl]
      push_cast
      rw [show (1 : ℝ) * (2 * Real.pi / 3) + 0 - 0 = Real.pi - Real.pi / 3 by ring,
        show (0 : ℝ) * (2 * Real.pi / 3) + 0 - 0 = 0 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three, Real.cos_zero]
      norm_num
    · change Real.cos (discretePhase 3 ⟨2, by decide⟩ + chanPhase h 1 - 0) ≤
        Real.cos (discretePhase 3 (k_bad 1) + chanPhase h 1 - 0)
      rw [hα1, discretePhase_def, discretePhase_def, hω]
      rw [show ((⟨2, by decide⟩ : Fin 3) : ℕ) = 2 from rfl,
        show (k_bad 1 : ℕ) = 0 from rfl]
      push_cast
      rw [show (2 : ℝ) * (2 * Real.pi / 3) + 0 - 0 = Real.pi / 3 + Real.pi by ring,
        show (0 : ℝ) * (2 * Real.pi / 3) + 0 - 0 = 0 by ring,
        Real.cos_add_pi, Real.cos_pi_div_three, Real.cos_zero]
      norm_num
  have hrot : ∀ k' : Fin 2 → Fin 3,
      receivedGain h₀ h (configPhases 3 k') * unitPhasor (Real.pi / 6) =
        10 + unitPhasor (discretePhase 3 (k' 0) + Real.pi / 2) +
          unitPhasor (discretePhase 3 (k' 1) + Real.pi / 6) := by
    intro k'
    rw [receivedGain_def, cascadedGain_def, Fin.sum_univ_two]
    simp only [h₀, h, configPhases_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_mul, mul_assoc, ← unitPhasor_add]
    have h0' : -Real.pi / 6 + Real.pi / 6 = 0 := by ring
    have ha : Real.pi / 3 + discretePhase 3 (k' 0) + Real.pi / 6 =
        discretePhase 3 (k' 0) + Real.pi / 2 := by ring
    rw [h0', unitPhasor_zero, mul_one, ha]
    ring
  have hpow_rot : ∀ k' : Fin 2 → Fin 3,
      receivedPower h₀ h (configPhases 3 k') =
        (10 + Real.cos (discretePhase 3 (k' 0) + Real.pi / 2) +
          Real.cos (discretePhase 3 (k' 1) + Real.pi / 6)) ^ 2 +
        (Real.sin (discretePhase 3 (k' 0) + Real.pi / 2) +
          Real.sin (discretePhase 3 (k' 1) + Real.pi / 6)) ^ 2 := by
    intro k'
    rw [receivedPower_def, ← mul_one ‖receivedGain h₀ h (configPhases 3 k')‖,
      ← norm_unitPhasor (Real.pi / 6), ← norm_mul, hrot k', Complex.sq_norm, Complex.normSq_apply,
      ← sq, ← sq]
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat,
      unitPhasor_re, unitPhasor_im, zero_add]
  have ha_vals : ∀ i : Fin 3,
      (i = ⟨0, by decide⟩ →
        Real.cos (discretePhase 3 i + Real.pi / 2) = 0 ∧
        Real.sin (discretePhase 3 i + Real.pi / 2) = 1) ∧
      (i = ⟨1, by decide⟩ →
        Real.cos (discretePhase 3 i + Real.pi / 2) = -Real.sqrt 3 / 2 ∧
        Real.sin (discretePhase 3 i + Real.pi / 2) = -1 / 2) ∧
      (i = ⟨2, by decide⟩ →
        Real.cos (discretePhase 3 i + Real.pi / 2) = Real.sqrt 3 / 2 ∧
        Real.sin (discretePhase 3 i + Real.pi / 2) = -1 / 2) := by
    intro i
    refine ⟨fun hi ↦ ?_, fun hi ↦ ?_, fun hi ↦ ?_⟩ <;> subst hi <;> rw [discretePhase_def, hω]
    · simp only [Nat.cast_zero, zero_mul, zero_add]
      exact ⟨Real.cos_pi_div_two, Real.sin_pi_div_two⟩
    · simp only [Nat.cast_one, one_mul]
      rw [show 2 * Real.pi / 3 + Real.pi / 2 = Real.pi / 6 + Real.pi by ring,
        Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_six, Real.sin_pi_div_six]
      exact ⟨by ring, by ring⟩
    · simp only [Nat.cast_ofNat]
      rw [show 2 * (2 * Real.pi / 3) + Real.pi / 2 = 2 * Real.pi - Real.pi / 6 by ring,
        Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
      exact ⟨rfl, by ring⟩
  have hb_vals : ∀ j : Fin 3,
      (j = ⟨0, by decide⟩ →
        Real.cos (discretePhase 3 j + Real.pi / 6) = Real.sqrt 3 / 2 ∧
        Real.sin (discretePhase 3 j + Real.pi / 6) = 1 / 2) ∧
      (j = ⟨1, by decide⟩ →
        Real.cos (discretePhase 3 j + Real.pi / 6) = -Real.sqrt 3 / 2 ∧
        Real.sin (discretePhase 3 j + Real.pi / 6) = 1 / 2) ∧
      (j = ⟨2, by decide⟩ →
        Real.cos (discretePhase 3 j + Real.pi / 6) = 0 ∧
        Real.sin (discretePhase 3 j + Real.pi / 6) = -1) := by
    intro j
    refine ⟨fun hj ↦ ?_, fun hj ↦ ?_, fun hj ↦ ?_⟩ <;> subst hj <;> rw [discretePhase_def, hω]
    · simp only [Nat.cast_zero, zero_mul, zero_add]
      exact ⟨Real.cos_pi_div_six, Real.sin_pi_div_six⟩
    · simp only [Nat.cast_one, one_mul]
      rw [show 2 * Real.pi / 3 + Real.pi / 6 = Real.pi - Real.pi / 6 by ring,
        Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
      exact ⟨by ring, rfl⟩
    · simp only [Nat.cast_ofNat]
      rw [show 2 * (2 * Real.pi / 3) + Real.pi / 6 = Real.pi / 2 + Real.pi by ring,
        Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
      exact ⟨by ring, by ring⟩
  have hpow_opt : receivedPower h₀ h (configPhases 3 k_opt) = (10 + Real.sqrt 3) ^ 2 := by
    rw [hpow_rot k_opt]
    have ha2 := (ha_vals (k_opt 0)).2.2 rfl
    have hb0 := (hb_vals (k_opt 1)).1 rfl
    rw [ha2.1, ha2.2, hb0.1, hb0.2]
    ring
  have hstrict_other : ∀ k' : Fin 2 → Fin 3, k' ≠ k_opt →
      receivedPower h₀ h (configPhases 3 k') < (10 + Real.sqrt 3) ^ 2 := by
    intro k' hne
    rw [hpow_rot k']
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt_lt2 : Real.sqrt 3 < 2 := by nlinarith
    have ha_bounds_all : ∀ i : Fin 3,
        Real.cos (discretePhase 3 i + Real.pi / 2) ≤ Real.sqrt 3 / 2 ∧
        -Real.sqrt 3 / 2 ≤ Real.cos (discretePhase 3 i + Real.pi / 2) := by
      intro i
      fin_cases i
      · rw [((ha_vals _).1 rfl).1]; constructor <;> linarith
      · rw [((ha_vals _).2.1 rfl).1]; constructor <;> linarith
      · rw [((ha_vals _).2.2 rfl).1]; constructor <;> linarith
    have hb_bounds_all : ∀ j : Fin 3,
        Real.cos (discretePhase 3 j + Real.pi / 6) ≤ Real.sqrt 3 / 2 ∧
        -Real.sqrt 3 / 2 ≤ Real.cos (discretePhase 3 j + Real.pi / 6) := by
      intro j
      fin_cases j
      · rw [((hb_vals _).1 rfl).1]; constructor <;> linarith
      · rw [((hb_vals _).2.1 rfl).1]; constructor <;> linarith
      · rw [((hb_vals _).2.2 rfl).1]; constructor <;> linarith
    have ha_bounds := ha_bounds_all (k' 0)
    have hb_bounds := hb_bounds_all (k' 1)
    have hre_le :
        10 + Real.cos (discretePhase 3 (k' 0) + Real.pi / 2) +
          Real.cos (discretePhase 3 (k' 1) + Real.pi / 6) ≤ 10 + Real.sqrt 3 / 2 := by
      by_cases h0 : k' 0 = ⟨2, by decide⟩
      · have h1 : k' 1 ≠ ⟨0, by decide⟩ := by
          intro h1
          apply hne
          ext n
          fin_cases n <;> simp [h0, h1, k_opt]
        have hb_le0_all : ∀ j : Fin 3, j ≠ ⟨0, by decide⟩ →
            Real.cos (discretePhase 3 j + Real.pi / 6) ≤ 0 := by
          intro j hj
          fin_cases j
          · exact absurd rfl hj
          · rw [((hb_vals _).2.1 rfl).1]; linarith
          · rw [((hb_vals _).2.2 rfl).1]
        linarith [ha_bounds.1, hb_le0_all (k' 1) h1]
      · have ha_le0_all : ∀ i : Fin 3, i ≠ ⟨2, by decide⟩ →
            Real.cos (discretePhase 3 i + Real.pi / 2) ≤ 0 := by
          intro i hi
          fin_cases i
          · rw [((ha_vals _).1 rfl).1]
          · rw [((ha_vals _).2.1 rfl).1]; linarith
          · exact absurd rfl hi
        linarith [ha_le0_all (k' 0) h0, hb_bounds.1]
    have hre_nonneg :
        0 ≤ 10 + Real.cos (discretePhase 3 (k' 0) + Real.pi / 2) +
          Real.cos (discretePhase 3 (k' 1) + Real.pi / 6) := by
      linarith [ha_bounds.2, hb_bounds.2]
    have him_sq :
        (Real.sin (discretePhase 3 (k' 0) + Real.pi / 2) +
          Real.sin (discretePhase 3 (k' 1) + Real.pi / 6)) ^ 2 ≤ 4 := by
      have hs1 := Real.abs_sin_le_one (discretePhase 3 (k' 0) + Real.pi / 2)
      have hs2 := Real.abs_sin_le_one (discretePhase 3 (k' 1) + Real.pi / 6)
      rw [abs_le] at hs1 hs2
      nlinarith
    have hre_sq :
        (10 + Real.cos (discretePhase 3 (k' 0) + Real.pi / 2) +
          Real.cos (discretePhase 3 (k' 1) + Real.pi / 6)) ^ 2 ≤ (10 + Real.sqrt 3 / 2) ^ 2 := by
      nlinarith
    nlinarith
  have hopt : IsOptimalPhaseConfig 3 h₀ h k_opt := by
    rw [isOptimalPhaseConfig_def, hpow_opt]
    intro k'
    by_cases heq : k' = k_opt
    · rw [heq, hpow_opt]
    · exact (hstrict_other k' heq).le
  have hscan_bad :
      batches.scanl (fun k S ↦ advanceSubset (by decide) S k) k_bad =
        [k_bad, ![⟨1, by decide⟩, ⟨0, by decide⟩], ![⟨1, by decide⟩, ⟨1, by decide⟩],
          ![⟨2, by decide⟩, ⟨1, by decide⟩], ![⟨2, by decide⟩, ⟨2, by decide⟩],
          ![⟨0, by decide⟩, ⟨2, by decide⟩]] := by
    rw [hbatches]
    simp only [List.scanl_cons, List.scanl_nil, List.cons.injEq, and_true, true_and]
    repeat' constructor
    all_goals (ext n; fin_cases n <;> simp [advanceSubset_apply, k_bad])
  have hbad_lt : ∀ k' ∈ batches.scanl (fun k S ↦ advanceSubset (by decide) S k) k_bad,
      receivedPower h₀ h (configPhases 3 k') < (10 + Real.sqrt 3) ^ 2 := by
    intro k' hk'
    rw [hscan_bad] at hk'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
    refine hstrict_other k' ?_
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl <;> intro heq
    · have := congrFun heq 0; simp [k_bad, k_opt] at this
    · have := congrFun heq 0; simp [k_opt] at this
    · have := congrFun heq 0; simp [k_opt] at this
    · have := congrFun heq 1; simp [k_opt] at this
    · have := congrFun heq 1; simp [k_opt] at this
    · have := congrFun heq 0; simp [k_opt] at this
  have hbad_not_opt :
      ¬ IsOptimalPhaseConfig 3 h₀ h (algUpdateFold (by decide) h₀ h batches k_bad) := by
    intro hopt_bad
    have hmem := (algUpdateFold_mem_and_max (by decide : 0 < 3) h₀ h batches k_bad).1
    have hlt := hbad_lt _ hmem
    rw [isOptimalPhaseConfig_def] at hopt_bad
    have hle := hopt_bad k_opt
    linarith
  have hkleft : k_left = k_opt := by
    funext n
    fin_cases n
    · change leftPhaseIdx 3 (by decide) (chanPhase h 0) 0 = k_opt 0
      rw [leftPhaseIdx_def, leftStepIdx_def, hα0, hω]
      have hceil : ⌈(0 - Real.pi / 3) / (2 * Real.pi / 3) - 1 / 2⌉ = (-1 : ℤ) := by
        rw [Int.ceil_eq_iff]
        have hval : (0 - Real.pi / 3) / (2 * Real.pi / 3) - 1 / 2 = -1 := by
          field_simp [Real.pi_ne_zero]; ring
        rw [hval]
        norm_num
      rw [hceil]
      decide
    · change leftPhaseIdx 3 (by decide) (chanPhase h 1) 0 = k_opt 1
      rw [leftPhaseIdx_def, leftStepIdx_def, hα1, hω]
      have hceil : ⌈(0 - 0) / (2 * Real.pi / 3) - 1 / 2⌉ = (0 : ℤ) := by
        rw [Int.ceil_eq_iff]
        norm_num
      rw [hceil]
      decide
  have hleft_out_eq : algUpdateFold (by decide) h₀ h batches k_left = k_opt := by
    have hhead : k_left ∈ batches.scanl (fun k S ↦ advanceSubset (by decide) S k) k_left :=
      mem_scanl_head _ batches k_left
    have hmax := (algUpdateFold_mem_and_max (by decide : 0 < 3) h₀ h batches k_left).2 k_left
      hhead
    rw [hkleft, hpow_opt] at hmax
    by_contra hne
    rw [hkleft] at hne
    have hlt := hstrict_other _ hne
    linarith
  refine ⟨hh0, hhnz, hdist, hcard, hlambdas, hbatches, hbd, hcos, hpow_opt, hopt, hbad_lt,
    hbad_not_opt, hkleft, hleft_out_eq, hleft_out_eq ▸ hopt⟩

/-! ### Erratum 3: `(P2)` Formulation / Extraction Without Conjugation (`SystemModel.tex:25-27`) -/

/-- **Erratum 3 (`SystemModel.tex:25-27`)**: Taking $\tilde{\mathbf{g}} = [\mathbf{h}, h_0]^T$
as the eigenvector of $\tilde{\mathbf{Q}} = [\mathbf{h}, h_0][\mathbf{h}, h_0]^H$ in `(P2)`
($\max |\tilde{\mathbf{g}}^H \bar{\mathbf{w}}|^2$) and extracting
$\hat{\mathbf{w}} = \bar{\mathbf{w}}(1:N)/\bar{\mathbf{w}}(N+1)$ without conjugation produces
a non-optimal (even zero-gain) `(P1)` solution. Witnessed by $N = 1, K = 4, h_0 = 1,
\mathbf{h} = [j]$ and $\bar{\mathbf{w}} = [j, 1]^T$ (`k_p2 = ![1, 0]`), which globally maximizes
`p2Objective 4 (p2Vec h h₀)` (value $4$), whereas the unconjugated extraction `k_extract = ![1]`
yields $f_{\mathrm{rx}}([1]) = 0 < 4 = f_{\mathrm{rx}}([3])$. -/
theorem errata_p2_unconjugated_counterexample :
    let h₀ : ℂ := 1
    let h : Fin 1 → ℂ := ![Complex.I]
    let v := p2Vec h h₀
    let k_p2 : Fin 2 → Fin 4 := ![⟨1, by decide⟩, ⟨0, by decide⟩]
    let k_extract : Fin 1 → Fin 4 := fun n ↦
      ⟨((k_p2 n.castSucc : ℕ) + 4 - (k_p2 (Fin.last 1) : ℕ)) % 4, Nat.mod_lt _ (by decide)⟩
    let k_opt : Fin 1 → Fin 4 := ![⟨3, by decide⟩]
    h₀ ≠ 0 ∧ (∀ n, h n ≠ 0) ∧ v ≠ 0 ∧
      rankOneMatrix v *ᵥ v = (2 : ℂ) • v ∧
      p2Objective 4 v k_p2 = 4 ∧
      (∀ k' : Fin 2 → Fin 4, p2Objective 4 v k' ≤ p2Objective 4 v k_p2) ∧
      k_extract = ![⟨1, by decide⟩] ∧
      receivedPower h₀ h (configPhases 4 k_extract) = 0 ∧
      receivedPower h₀ h (configPhases 4 k_opt) = 4 ∧
      ¬ IsOptimalPhaseConfig 4 h₀ h k_extract := by
  intro h₀ h v k_p2 k_extract k_opt
  have hh0 : h₀ ≠ 0 := one_ne_zero
  have hhnz : ∀ n : Fin 1, h n ≠ 0 := by
    intro n
    fin_cases n
    exact Complex.I_ne_zero
  have hv0 : v (Fin.castSucc 0) = Complex.I := by
    dsimp only [v]
    rw [p2Vec_castSucc]
    rfl
  have hv1 : v (Fin.last 1) = 1 := by
    dsimp only [v]
    rw [p2Vec_last]
  have hvne : v ≠ 0 := by
    intro hvz
    have : v (Fin.last 1) = 0 := by rw [hvz]; rfl
    rw [hv1] at this
    exact one_ne_zero this
  have heig : rankOneMatrix v *ᵥ v = (2 : ℂ) • v := by
    rw [rankOneMatrix_mulVec]
    congr 1
    rw [Fin.sum_univ_two]
    change (‖v (Fin.castSucc 0)‖ ^ 2 : ℂ) + (‖v (Fin.last 1)‖ ^ 2 : ℂ) = 2
    rw [hv0, hv1, Complex.norm_I, norm_one]
    norm_num
  have hω4 : phaseStep 4 = Real.pi / 2 := by
    rw [phaseStep_def]
    ring
  have hp2_val : p2Objective 4 v k_p2 = 4 := by
    rw [p2Objective_def, Fin.sum_univ_two]
    change ‖star (v (Fin.castSucc 0)) * unitPhasor (discretePhase 4 (k_p2 0)) +
      star (v (Fin.last 1)) * unitPhasor (discretePhase 4 (k_p2 1))‖ ^ 2 = 4
    rw [hv0, hv1]
    have hd0 : discretePhase 4 (k_p2 0) = Real.pi / 2 := by
      rw [discretePhase_def, hω4]; simp [k_p2]
    have hd1 : discretePhase 4 (k_p2 1) = 0 := by
      rw [discretePhase_def]; simp [k_p2]
    have hu_pi2 : unitPhasor (Real.pi / 2) = Complex.I := by
      rw [unitPhasor_def, Complex.exp_mul_I]
      simp
    rw [hd0, hd1, hu_pi2, unitPhasor_zero, star_one, Complex.star_def, Complex.conj_I]
    norm_num
  have hp2_max : ∀ k' : Fin 2 → Fin 4, p2Objective 4 v k' ≤ p2Objective 4 v k_p2 := by
    intro k'
    rw [hp2_val, p2Objective_def, Fin.sum_univ_two]
    change ‖star (v (Fin.castSucc 0)) * unitPhasor (discretePhase 4 (k' 0)) +
      star (v (Fin.last 1)) * unitPhasor (discretePhase 4 (k' 1))‖ ^ 2 ≤ 4
    have hle : ‖star (v (Fin.castSucc 0)) * unitPhasor (discretePhase 4 (k' 0)) +
        star (v (Fin.last 1)) * unitPhasor (discretePhase 4 (k' 1))‖ ≤ 2 := by
      calc
        ‖star (v (Fin.castSucc 0)) * unitPhasor (discretePhase 4 (k' 0)) +
            star (v (Fin.last 1)) * unitPhasor (discretePhase 4 (k' 1))‖
          ≤ ‖star (v (Fin.castSucc 0)) * unitPhasor (discretePhase 4 (k' 0))‖ +
            ‖star (v (Fin.last 1)) * unitPhasor (discretePhase 4 (k' 1))‖ := norm_add_le _ _
        _ = ‖v (Fin.castSucc 0)‖ * ‖unitPhasor (discretePhase 4 (k' 0))‖ +
            ‖v (Fin.last 1)‖ * ‖unitPhasor (discretePhase 4 (k' 1))‖ := by
              rw [norm_mul, norm_mul, norm_star, norm_star]
        _ = 2 := by
              rw [hv0, hv1, norm_unitPhasor, norm_unitPhasor, Complex.norm_I, norm_one]
              norm_num
    nlinarith [norm_nonneg (star (v (Fin.castSucc 0)) * unitPhasor (discretePhase 4 (k' 0)) +
      star (v (Fin.last 1)) * unitPhasor (discretePhase 4 (k' 1)))]
  have hextract_eq : k_extract = ![⟨1, by decide⟩] := by
    ext n; fin_cases n; decide
  have hpow_ext : receivedPower h₀ h (configPhases 4 k_extract) = 0 := by
    rw [hextract_eq, receivedPower_def, receivedGain_def, cascadedGain_def, Fin.sum_univ_one]
    have hd : discretePhase 4 ⟨1, by decide⟩ = Real.pi / 2 := by
      rw [discretePhase_def, hω4]; norm_num
    have hu_pi2 : unitPhasor (Real.pi / 2) = Complex.I := by
      rw [unitPhasor_def, Complex.exp_mul_I]
      simp
    simp only [h₀, h, configPhases_apply, Matrix.cons_val_zero, hd, hu_pi2, Complex.I_mul_I]
    norm_num
  have hpow_opt : receivedPower h₀ h (configPhases 4 k_opt) = 4 := by
    rw [receivedPower_def, receivedGain_def, cascadedGain_def, Fin.sum_univ_one]
    have hd : discretePhase 4 (k_opt 0) = 3 * Real.pi / 2 := by
      rw [discretePhase_def, hω4]; simp [k_opt]; ring
    have hu_3pi2 : unitPhasor (3 * Real.pi / 2) = -Complex.I := by
      rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, unitPhasor_add]
      have hu_pi : unitPhasor Real.pi = -1 := by
        rw [unitPhasor_def, Complex.exp_pi_mul_I]
      have hu_pi2 : unitPhasor (Real.pi / 2) = Complex.I := by
        rw [unitPhasor_def, Complex.exp_mul_I]
        simp
      rw [hu_pi, hu_pi2]
      ring
    simp only [h₀, h, configPhases_apply, Matrix.cons_val_zero, hd, hu_3pi2]
    have hsum : (1 : ℂ) + Complex.I * -Complex.I = 2 := by
      calc (1 : ℂ) + Complex.I * -Complex.I = 1 - Complex.I * Complex.I := by ring
        _ = 1 - (-1) := by rw [Complex.I_mul_I]
        _ = 2 := by norm_num
    rw [hsum]
    norm_num
  have hnot_opt : ¬ IsOptimalPhaseConfig 4 h₀ h k_extract := by
    intro hopt
    rw [isOptimalPhaseConfig_def] at hopt
    have hle := hopt k_opt
    linarith
  exact ⟨hh0, hhnz, hvne, heig, hp2_val, hp2_max, hextract_eq, hpow_ext, hpow_opt, hnot_opt⟩

/-- Sharp repair of the `(P2)` equivalence (`SystemModel.tex:25-27`): either conjugate the
eigenvector to `star (p2Vec h h₀)` (`p2Objective_conj_eq_receivedPower` and `p2_max_eq_p1_max`),
or conjugate the extracted discrete phase ratio relative to `k (Fin.last N)`. -/
theorem errata_p2_repair {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ) :
    (∀ k : Fin (N + 1) → Fin K,
        ∃ k₁ : Fin N → Fin K, p2Objective K (star (p2Vec h h₀)) k =
          receivedPower h₀ h (configPhases K k₁)) ∧
      (∀ k₁ : Fin N → Fin K,
        ∃ k : Fin (N + 1) → Fin K, p2Objective K (star (p2Vec h h₀)) k =
          receivedPower h₀ h (configPhases K k₁)) ∧
      (∀ k : Fin (N + 1) → Fin K,
        p2Objective K (p2Vec h h₀) k =
          receivedPower h₀ h (fun n ↦
            discretePhase K ⟨(K - ((k n.castSucc : ℕ) + K - (k (Fin.last N) : ℕ)) % K) % K,
              Nat.mod_lt _ hK⟩)) := by
  refine ⟨(p2_max_eq_p1_max hK h₀ h).1, (p2_max_eq_p1_max hK h₀ h).2, fun k ↦ ?_⟩
  let k_neg : Fin (N + 1) → Fin K := fun i ↦ ⟨(K - (k i : ℕ)) % K, Nat.mod_lt _ hK⟩
  have hconj : p2Objective K (p2Vec h h₀) k = p2Objective K (star (p2Vec h h₀)) k_neg := by
    rw [p2Objective_def, p2Objective_def, ← norm_star, star_sum]
    refine congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [star_mul', star_star, Pi.star_apply, star_star]
    congr 1
    rw [← unitPhasor_neg, discretePhase_def, discretePhase_def]
    have hneg : -(↑(k i : ℕ) * phaseStep K) =
        ((K - (k i : ℕ) : ℕ) : ℝ) * phaseStep K + (-1 : ℤ) * (2 * Real.pi) := by
      have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
      rw [Nat.cast_sub (k i).isLt.le, phaseStep_def]
      push_cast
      field_simp
      ring
    rw [hneg, unitPhasor_add_int_mul_two_pi, ← discretePhase_def,
      unitPhasor_mul_phaseStep_nat K _ hK]
  rw [hconj, p2Objective_conj_eq_receivedPower hK h₀ h k_neg]
  congr 1
  ext n
  congr 1
  apply Fin.ext
  change (((K - (k n.castSucc : ℕ)) % K + K - (K - (k (Fin.last N) : ℕ)) % K) % K) =
    (K - ((k n.castSucc : ℕ) + K - (k (Fin.last N) : ℕ)) % K) % K
  set a : ℕ := (k n.castSucc : ℕ)
  set b : ℕ := (k (Fin.last N) : ℕ)
  have ha : a < K := (k n.castSucc).isLt
  have hb : b < K := (k (Fin.last N)).isLt
  rcases Nat.eq_zero_or_pos a with ha0 | ha0 <;> rcases Nat.eq_zero_or_pos b with hb0 | hb0
  · simp [ha0, hb0]
  · have hKb : (K - b) % K = K - b := Nat.mod_eq_of_lt (by omega)
    rw [ha0, Nat.sub_zero, Nat.mod_self, zero_add, hKb, show K - (K - b) = b by omega,
      Nat.mod_eq_of_lt hb]
  · have hKa : (K - a) % K = K - a := Nat.mod_eq_of_lt (by omega)
    rw [hb0, Nat.sub_zero, Nat.mod_self, hKa, Nat.sub_zero,
      show K - a + K = (K - a) + 1 * K by omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega), Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt (by omega)]
  · have hKa : (K - a) % K = K - a := Nat.mod_eq_of_lt (by omega)
    have hKb : (K - b) % K = K - b := Nat.mod_eq_of_lt (by omega)
    rw [hKa, hKb]
    rcases lt_or_ge a b with hab | hab
    · have h1 : (K - a) + K - (K - b) = (b - a) + 1 * K := by omega
      have h2 : (a + K - b) % K = a + K - b := Nat.mod_eq_of_lt (by omega)
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), h2,
        show K - (a + K - b) = b - a by omega, Nat.mod_eq_of_lt (by omega)]
    · rcases eq_or_lt_of_le hab with heq | hlt
      · rw [heq, show (K - a) + K - (K - a) = 1 * K by omega, Nat.mul_mod_left,
          show a + K - a = 1 * K by omega, Nat.mul_mod_left, Nat.sub_zero, Nat.mod_self]
      · have h1 : (K - a) + K - (K - b) = K - (a - b) := by omega
        have h2 : a + K - b = (a - b) + 1 * K := by omega
        rw [h1, h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : a - b < K),
          Nat.mod_eq_of_lt (by omega : K - (a - b) < K)]

/-! ### Erratum 4: Raw Minimum $\gamma_m \notin [0, 2\pi/K)$ (`fewerthanNsteps.tex:17-24, 43`) -/

/-- **Erratum 4 (`fewerthanNsteps.tex:17-24, 43`, `eqn:Rm`)**: Defining equivalence-class
representatives by the raw minimum $\gamma_m = \min\{\alpha_{n_m,1}, \dots, \alpha_{n_m,G_m}\}$
does not guarantee $\gamma_m \in [0, 2\pi/K)$. Witnessed by $N = 2, K = 2, h_0 = 1,
\mathbf{h} = [-1, -1]$, where all standing hypotheses hold and both elements share identical
boundary points (forming a single equivalence class of size $2 > 1$), yet
$\alpha_0 = \alpha_1 = \pi$ so $\min(\alpha_0, \alpha_1) = \pi \ge 2\pi/2 = \omega$. -/
theorem errata_gamma_range_counterexample :
    let h₀ : ℂ := 1
    let h : Fin 2 → ℂ := ![-1, -1]
    h₀ ≠ 0 ∧ (∀ n, h n ≠ 0) ∧
      (∀ k : Fin 2, boundaryCircle 2 (chanPhase h 0) k = boundaryCircle 2 (chanPhase h 1) k) ∧
      (∃ z : Circle, 1 < (activeElements 2 (chanPhase h) z).card) ∧
      chanPhase h 0 = Real.pi ∧
      chanPhase h 1 = Real.pi ∧
      min (chanPhase h 0) (chanPhase h 1) = Real.pi ∧
      phaseStep 2 ≤ min (chanPhase h 0) (chanPhase h 1) ∧
      ¬ (min (chanPhase h 0) (chanPhase h 1) < phaseStep 2) := by
  intro h₀ h
  have hh0 : h₀ ≠ 0 := one_ne_zero
  have hhnz : ∀ n : Fin 2, h n ≠ 0 := by
    intro n
    fin_cases n <;> simp [h]
  have hα0 : chanPhase h 0 = Real.pi := by
    rw [chanPhase_def]
    have hn1 : h 0 = -1 := by simp [h]
    rw [hn1, Complex.arg_neg_one]
    exact realMod_eq_self Real.pi_pos.le (by linarith [Real.pi_pos])
  have hα1 : chanPhase h 1 = Real.pi := by
    rw [chanPhase_def]
    have hn1 : h 1 = -1 := by simp [h]
    rw [hn1, Complex.arg_neg_one]
    exact realMod_eq_self Real.pi_pos.le (by linarith [Real.pi_pos])
  have hbc : ∀ k : Fin 2,
      boundaryCircle 2 (chanPhase h 0) k = boundaryCircle 2 (chanPhase h 1) k := by
    intro k
    rw [hα0, hα1]
  have hact : ∃ z : Circle, 1 < (activeElements 2 (chanPhase h) z).card := by
    refine ⟨boundaryCircle 2 Real.pi (0 : ℤ), ?_⟩
    have huniv :
        Finset.univ ⊆ activeElements 2 (chanPhase h) (boundaryCircle 2 Real.pi (0 : ℤ)) := by
      intro n _
      rw [mem_activeElements]
      refine ⟨⟨0, by decide⟩, ?_⟩
      fin_cases n <;> dsimp
      · rw [hα0]
      · rw [hα1]
    have hc := Finset.card_le_card huniv
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    omega
  have hmin : min (chanPhase h 0) (chanPhase h 1) = Real.pi := by
    rw [hα0, hα1, min_self]
  have hω : phaseStep 2 = Real.pi := by
    rw [phaseStep_def]; norm_num
  refine ⟨hh0, hhnz, hbc, hact, hα0, hα1, hmin, by rw [hmin, hω], ?_⟩
  rw [hmin, hω]
  exact lt_irrefl _

/-- Sharp repair of `fewerthanNsteps.tex:17-24, 43`: reducing channel phases modulo $\omega$ via
`reducedPhase` places every representative in $[0, 2\pi/K)$ (`reducedPhase_mem_Ico`) while
preserving the boundary-point set (`boundaryCircle_reducedPhase_eq`), giving $\gamma_0 = 0 < \pi$
on `h = ![-1, -1]`. -/
theorem errata_gamma_range_repair :
    (∀ {N K : ℕ}, 0 < K → ∀ (h : Fin N → ℂ) (n : Fin N),
      reducedPhase K (chanPhase h n) ∈ Set.Ico 0 (phaseStep K) ∧
      Set.range (fun k : Fin K ↦ boundaryCircle K (chanPhase h n) (k : ℤ)) =
        Set.range
          (fun k : Fin K ↦ boundaryCircle K (reducedPhase K (chanPhase h n)) (k : ℤ))) ∧
    (let h : Fin 2 → ℂ := ![-1, -1];
      reducedPhase 2 (chanPhase h 0) = 0 ∧
      reducedPhase 2 (chanPhase h 1) = 0 ∧
      reducedPhase 2 (chanPhase h 0) < phaseStep 2 ∧
      (equivClassR 2 (chanPhase h) 0).card = 2) := by
  refine ⟨fun hK h n ↦ ⟨reducedPhase_mem_Ico hK _, boundaryCircle_reducedPhase_eq hK _⟩, ?_⟩
  intro h
  have hω : phaseStep 2 = Real.pi := by rw [phaseStep_def]; norm_num
  have hα0 : chanPhase h 0 = Real.pi := by
    rw [chanPhase_def]
    have hn1 : h 0 = -1 := by simp [h]
    rw [hn1, Complex.arg_neg_one]
    exact realMod_eq_self Real.pi_pos.le (by linarith [Real.pi_pos])
  have hα1 : chanPhase h 1 = Real.pi := by
    rw [chanPhase_def]
    have hn1 : h 1 = -1 := by simp [h]
    rw [hn1, Complex.arg_neg_one]
    exact realMod_eq_self Real.pi_pos.le (by linarith [Real.pi_pos])
  have hpi : realMod Real.pi Real.pi = 0 := by
    have h1 := realMod_add_int_mul Real.pi_pos 0 1
    rw [Int.cast_one, one_mul, zero_add, realMod_eq_self (le_refl 0) Real.pi_pos] at h1
    exact h1
  have hr0 : reducedPhase 2 (chanPhase h 0) = 0 := by
    rw [hα0, reducedPhase_def, hω]
    exact hpi
  have hr1 : reducedPhase 2 (chanPhase h 1) = 0 := by
    rw [hα1, reducedPhase_def, hω]
    exact hpi
  have hcard : (equivClassR 2 (chanPhase h) 0).card = 2 := by
    have heq : equivClassR 2 (chanPhase h) 0 = Finset.univ := by
      ext n
      rw [mem_equivClassR]
      simp only [Finset.mem_univ, iff_true]
      fin_cases n <;> dsimp
      · exact hr0
      · exact hr1
    rw [heq, Finset.card_univ, Fintype.card_fin]
  exact ⟨hr0, hr1, by rw [hr0, hω]; exact Real.pi_pos, hcard⟩

end Papers.arxiv_2311_07686
