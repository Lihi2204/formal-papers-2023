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

public import Papers.arxiv_2305_07751.BipartiteMatchingTrees
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import PaperLib.Statistics.Nonparametric.MinimaxLowerBound

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Sample Complexity Lower Bounds for Tree-Structured Entropy Estimation

Formalization of Section 5.4 and Appendices E and F of Bravo-Hermsdorff, Busa-Fekete, Ghavamzadeh,
Muñoz Medina, and Syed (*Private and Communication-Efficient Algorithms for Entropy Estimation*,
`arXiv:2305.07751v1`).

## Main declarations

- **Two-point Bernoulli minimax lower bound (Corollary F.2)**:
  `bernoulli_entropy_minimax_lower_bound`.
- **Combinatorial pair-observation & Turán analysis (Appendix E)**:
  `exists_disjoint_unobserved_pairs`, `exists_unobserved_clique_of_turan`,
  `appendixE_turan_linear_clique_counterexample`.
- **Non-interactive pair-observation lower bound**:
  `NonInteractivePairProtocol`, `NonInteractivePairProtocol.toNonInteractiveProtocol`,
  `NonInteractivePairProtocol.observedEdgeSet`,
  `NonInteractivePairProtocol.card_observedEdgeSet_le`, `NonInteractivePairProtocol.measure`,
  `nonInteractive_pairObs_lower_bound`.
- **Sequentially interactive pair-observation lower bound**:
  `SeqInteractivePairProtocol`, `SeqInteractivePairProtocol.toSeqInteractive`,
  `SeqInteractivePairProtocol.stepPMF`, `adaptivePMF`, `adaptivePMF_apply`,
  `SeqInteractivePairProtocol.transcriptPMF`, `SeqInteractivePairProtocol.measure`,
  `toReal_klDiv_seqInteractive_le`, `seqInteractive_pairObs_lower_bound`.

## Source correspondence

- Corollary F.2: `bernoulli_entropy_minimax_lower_bound`.
- Appendix E: `exists_unobserved_clique_of_turan`, `appendixE_turan_linear_clique_counterexample`.
- Theorem 5.4: `nonInteractive_pairObs_lower_bound`.
- Theorem 5.4: `seqInteractive_pairObs_lower_bound`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory Real SimpleGraph

namespace Papers.arxiv_2305_07751

/-! ### 1. Two-Point Bernoulli Minimax Lower Bound (Corollary F.2) -/

section TwoPointMinimax

/-- **Corollary F.2 (`corr:lower_bern`)**: for all $\varepsilon \in (0, 1/4)$, any $n \le
\frac{1}{4 \varepsilon}$, and any estimator $\hat{H} : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to
\mathbb{R}$, there exists $p \in \{\mathrm{biasedBernoulli}\, 0, \mathrm{biasedBernoulli}\,
\sqrt{\varepsilon}\}$ such that
$\frac{1}{12} \le \Pr_{x \sim p^{\otimes n}}[\varepsilon \le |\hat{H}(x) - H(p)|]$ and
$\frac{1}{12} \varepsilon \le \mathbb{E}_{x \sim p^{\otimes n}}[|\hat{H}(x) - H(p)|]$. -/
theorem bernoulli_entropy_minimax_lower_bound {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4)
    {n : ℕ} (hn : (n : ℝ) ≤ 1 / (4 * ε)) (Hhat : (Fin n → Bool) → ℝ) :
    ∃ (p : Bool → ℝ) (hp : IsProbDist p),
      1 / 12 ≤ (sampleMeasure hp.toPMF.toMeasure n).real
        {x | ε ≤ |Hhat x - finiteShannonEntropy p|} ∧
      (1 / 12 : ℝ) * ε ≤
        ∫ x, |Hhat x - finiteShannonEntropy p| ∂(sampleMeasure hp.toPMF.toMeasure n) := by
  let η : ℝ := Real.sqrt ε
  have hη_nn : 0 ≤ η := Real.sqrt_nonneg ε
  have hη_lt : η < 1 / 2 := by
    have hsqrt_le : Real.sqrt ε < Real.sqrt (1 / 4) := Real.sqrt_lt_sqrt hε₀.le hε₁
    have h4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hη_mem : η ∈ Set.Ico (0 : ℝ) (1 / 2) := ⟨hη_nn, hη_lt⟩
  have hη_sq : η ^ 2 = ε := Real.sq_sqrt hε₀.le
  have hp₀ : IsProbDist (biasedBernoulli 0) := isProbDist_biasedBernoulli (by norm_num)
  have hp₁ : IsProbDist (biasedBernoulli η) := isProbDist_biasedBernoulli hη_mem
  let P₀ : Measure Bool := hp₀.toPMF.toMeasure
  let P₁ : Measure Bool := hp₁.toPMF.toMeasure
  have hkl_single : (klDiv P₁ P₀).toReal ≤ 4 * ε := by
    simpa only [hη_sq] using toReal_klDiv_biasedBernoulli_le hη_mem
  have hkl_fin : klDiv P₁ P₀ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_biasedBernoulli_le hη_mem hp₁ hp₀)
  have hkl_n_fin : klDiv (sampleMeasure P₁ n) (sampleMeasure P₀ n) ≠ ∞ := by
    rw [sampleMeasure_def, sampleMeasure_def]
    exact klDiv_pi_const_ne_top hkl_fin
  have hkl_n : (klDiv (sampleMeasure P₁ n) (sampleMeasure P₀ n)).toReal ≤ 1 := by
    rw [sampleMeasure_def, sampleMeasure_def]
    calc (klDiv (Measure.pi fun _ : Fin n ↦ P₁) (Measure.pi fun _ : Fin n ↦ P₀)).toReal
        = (n : ℝ) * (klDiv P₁ P₀).toReal := toReal_klDiv_pi_fin_const P₁ P₀ n
      _ ≤ (1 / (4 * ε)) * (4 * ε) := by gcongr
      _ = 1 := one_div_mul_cancel (by positivity)
  have hH_sep : 2 * ε ≤ dist (finiteShannonEntropy (biasedBernoulli 0))
      (finiteShannonEntropy (biasedBernoulli η)) := by
    have hge : 2 * ε ≤
        finiteShannonEntropy (biasedBernoulli 0) - finiteShannonEntropy (biasedBernoulli η) := by
      simpa only [hη_sq] using entropy_half_sub_biasedBernoulli_ge hη_mem
    rw [Real.dist_eq]
    exact hge.trans (le_abs_self _)
  have hpin := two_hypotheses_pinsker_lower_bound
    (sampleMeasure P₀ n) (sampleMeasure P₁ n) hH_sep hkl_n_fin Hhat MeasurableSet.of_discrete
  simp_rw [Real.dist_eq] at hpin
  have hnum1 : (1 / 12 : ℝ) ≤ 1 / 2 - Real.sqrt (1 / 2) / 2 := by
    have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hhalf : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
      rw [one_div, Real.sqrt_inv, inv_eq_one_div, div_eq_iff (Real.sqrt_ne_zero'.2 (by norm_num))]
      linarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith
  have hsqrt_kl : Real.sqrt ((klDiv (sampleMeasure P₁ n) (sampleMeasure P₀ n)).toReal / 2) ≤
      Real.sqrt (1 / 2) := Real.sqrt_le_sqrt (by linarith)
  have hmax : (1 / 12 : ℝ) ≤ max
      ((sampleMeasure P₀ n).real {x | ε ≤ |Hhat x - finiteShannonEntropy (biasedBernoulli 0)|})
      ((sampleMeasure P₁ n).real
        {x | ε ≤ |Hhat x - finiteShannonEntropy (biasedBernoulli η)|}) := by
    linarith
  have hmarkov : ∀ (Q : Measure (Fin n → Bool)) [IsProbabilityMeasure Q] (θ : ℝ),
      1 / 12 ≤ Q.real {x | ε ≤ |Hhat x - θ|} →
      (1 / 12 : ℝ) * ε ≤ ∫ x, |Hhat x - θ| ∂Q := fun Q _ θ hprob ↦ by
    let A : Set (Fin n → Bool) := {x | ε ≤ |Hhat x - θ|}
    have hle : ∀ x, A.indicator (fun _ ↦ ε) x ≤ |Hhat x - θ| := fun x ↦ by
      by_cases hx : x ∈ A
      · simp only [Set.indicator_of_mem hx, Set.mem_ofPred_eq, A] at hx ⊢
        exact hx
      · simp only [Set.indicator_of_notMem hx]
        exact abs_nonneg _
    calc (1 / 12 : ℝ) * ε
        ≤ Q.real A * ε := mul_le_mul_of_nonneg_right hprob hε₀.le
      _ = ∫ x, A.indicator (fun _ ↦ ε) x ∂Q := by
          rw [integral_indicator_const ε MeasurableSet.of_discrete, smul_eq_mul]
      _ ≤ ∫ x, |Hhat x - θ| ∂Q :=
          integral_mono Integrable.of_finite Integrable.of_finite hle
  rcases le_max_iff.mp hmax with h0 | h1
  · exact ⟨biasedBernoulli 0, hp₀, h0, hmarkov (sampleMeasure P₀ n) _ h0⟩
  · exact ⟨biasedBernoulli η, hp₁, h1, hmarkov (sampleMeasure P₁ n) _ h1⟩

end TwoPointMinimax

/-! ### 2. Non-Interactive Pair-Observation Lower Bound and Turán Analysis -/

section NonInteractiveLowerBound

private lemma exists_unobserved_pair_outside (d : ℕ) (E : Finset (Sym2 (Fin d)))
    (U : Finset (Fin d)) (hE : 2 * #E < (d - #U) * (d - #U - 1)) :
    ∃ u v : Fin d, u ∉ U ∧ v ∉ U ∧ u ≠ v ∧ s(u, v) ∉ E := by
  let S : Finset (Fin d) := Finset.univ \ U
  have hcardS : #S = d - #U := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
  let Bad : Finset (Fin d × Fin d) := S.offDiag.filter fun p ↦ s(p.1, p.2) ∈ E
  have hBad_sub : Bad ⊆ E.biUnion fun e ↦ Bad.filter fun p ↦ s(p.1, p.2) = e := fun p hp ↦
    Finset.mem_biUnion.mpr ⟨s(p.1, p.2), (Finset.mem_filter.mp hp).2,
      Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  have hfiber_le : ∀ e ∈ E, #(Bad.filter fun p : Fin d × Fin d ↦ s(p.1, p.2) = e) ≤ 2 :=
    fun e _ ↦ by
      induction e using Sym2.ind with
      | _ x y =>
        have hsub : (Bad.filter fun p : Fin d × Fin d ↦ s(p.1, p.2) = s(x, y)) ⊆
            {(x, y), (y, x)} := fun p hp ↦ by
          have heq := (Finset.mem_filter.mp hp).2
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hBad_le : #Bad ≤ 2 * #E := by
    calc #Bad ≤ #(E.biUnion fun e ↦ Bad.filter fun p ↦ s(p.1, p.2) = e) :=
          Finset.card_le_card hBad_sub
      _ ≤ ∑ e ∈ E, #(Bad.filter fun p ↦ s(p.1, p.2) = e) := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ E, 2 := Finset.sum_le_sum hfiber_le
      _ = 2 * #E := by simp [Finset.sum_const, mul_comm]
  have hlt : #Bad < #S.offDiag := by
    rw [Finset.offDiag_card, hcardS]
    rw [Nat.mul_sub_left_distrib, mul_one] at hE
    exact hBad_le.trans_lt hE
  obtain ⟨p, hpS, hpBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hp1, hp2, hpne⟩ := Finset.mem_offDiag.mp hpS
  refine ⟨p.1, p.2, (Finset.mem_sdiff.mp hp1).2, (Finset.mem_sdiff.mp hp2).2, hpne, fun hmem ↦
    hpBad (Finset.mem_filter.mpr ⟨hpS, hmem⟩)⟩

private lemma exists_disjoint_unobserved_pairs_aux (d : ℕ) (E : Finset (Sym2 (Fin d))) :
    ∀ (m k : ℕ), m ≤ k → 4 * k ≤ d → 2 * #E < (d - 2 * k) * (d - 2 * k - 1) →
      ∃ (a b : Fin m → Fin d),
        Function.Injective a ∧ Function.Injective b ∧
        (∀ r₁ r₂, a r₁ ≠ b r₂) ∧ (∀ r, s(a r, b r) ∉ E)
  | 0, _, _, _, _ => ⟨Fin.elim0, Fin.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0,
      fun r ↦ r.elim0, fun r ↦ r.elim0⟩
  | m + 1, k, hmk, hk, hE => by
    obtain ⟨a, b, ha, hb, hab, hunobs⟩ :=
      exists_disjoint_unobserved_pairs_aux d E m k (by omega) hk hE
    let U : Finset (Fin d) := Finset.univ.image a ∪ Finset.univ.image b
    have hU_le : #U ≤ 2 * m := by
      calc #U ≤ #(Finset.univ.image a) + #(Finset.univ.image b) := Finset.card_union_le _ _
        _ ≤ m + m := add_le_add (Finset.card_image_le.trans (by simp))
            (Finset.card_image_le.trans (by simp))
        _ = 2 * m := by ring
    have hU_lt : 2 * #E < (d - #U) * (d - #U - 1) := by
      have h1 : d - 2 * k ≤ d - #U := by omega
      have h2 : d - 2 * k - 1 ≤ d - #U - 1 := by omega
      exact hE.trans_le (Nat.mul_le_mul h1 h2)
    obtain ⟨u, v, huU, hvU, huv, hmem⟩ := exists_unobserved_pair_outside d E U hU_lt
    have hu_not_a : ∀ r : Fin m, a r ≠ u := fun r h ↦
      huU (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, h⟩))
    have hu_not_b : ∀ r : Fin m, b r ≠ u := fun r h ↦
      huU (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, h⟩))
    have hv_not_a : ∀ r : Fin m, a r ≠ v := fun r h ↦
      hvU (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, h⟩))
    have hv_not_b : ∀ r : Fin m, b r ≠ v := fun r h ↦
      hvU (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, h⟩))
    refine ⟨Fin.snoc a u, Fin.snoc b v, ?_, ?_, ?_, ?_⟩
    · intro r₁ r₂ h
      induction r₁ using Fin.lastCases <;> induction r₂ using Fin.lastCases
      · rfl
      · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact (hu_not_a _ h.symm).elim
      · simp only [Fin.snoc_castSucc, Fin.snoc_last] at h; exact (hu_not_a _ h).elim
      · simp only [Fin.snoc_castSucc] at h; exact congrArg Fin.castSucc (ha h)
    · intro r₁ r₂ h
      induction r₁ using Fin.lastCases <;> induction r₂ using Fin.lastCases
      · rfl
      · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact (hv_not_b _ h.symm).elim
      · simp only [Fin.snoc_castSucc, Fin.snoc_last] at h; exact (hv_not_b _ h).elim
      · simp only [Fin.snoc_castSucc] at h; exact congrArg Fin.castSucc (hb h)
    · intro r₁ r₂ h
      induction r₁ using Fin.lastCases <;> induction r₂ using Fin.lastCases
      · simp only [Fin.snoc_last] at h; exact huv h
      · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact (hu_not_b _ h.symm).elim
      · simp only [Fin.snoc_castSucc, Fin.snoc_last] at h; exact (hv_not_a _ h).elim
      · simp only [Fin.snoc_castSucc] at h; exact hab _ _ h
    · intro r
      induction r using Fin.lastCases
      · simpa only [Fin.snoc_last] using hmem
      · simpa only [Fin.snoc_castSucc] using hunobs _

/-- **Vertex-disjoint unobserved matching extraction**: for any set `E` of observed pairs on
`Fin d` with $4k \le d$ and $2 |E| < (d - 2k)(d - 2k - 1)$, there exist $k$ vertex-disjoint
pairs $(a_r, b_r)$ ($r \in \mathrm{Fin}\,k$) with $\{a_r, b_r\} \notin E$. -/
theorem exists_disjoint_unobserved_pairs (d k : ℕ) (E : Finset (Sym2 (Fin d)))
    (hk : 4 * k ≤ d) (hE : 2 * #E < (d - 2 * k) * (d - 2 * k - 1)) :
    ∃ (a b : Fin k → Fin d),
      Function.Injective a ∧ Function.Injective b ∧
      (∀ r₁ r₂, a r₁ ≠ b r₂) ∧ (∀ r, s(a r, b r) ∉ E) :=
  exists_disjoint_unobserved_pairs_aux d E k k le_rfl hk hE

/-- **Turán unobserved-clique theorem**: if an observed graph `Gobs` on `Fin d` satisfies
$|E(G_{\mathrm{obs}})| + \mathrm{turanNumber}(d, \ell) < \binom{d}{2}$, then the unobserved
complement graph `Gobsᶜ` contains an $(\ell + 1)$-clique. -/
theorem exists_unobserved_clique_of_turan (d l : ℕ) (Gobs : SimpleGraph (Fin d))
    [DecidableRel Gobs.Adj]
    (hE : #Gobs.edgeFinset + turanNumber d l < d.choose 2) :
    ∃ S : Finset (Fin d), (Gobsᶜ).IsNClique (l + 1) S := by
  classical
  by_contra hcf
  push Not at hcf
  have hfree : (Gobsᶜ).CliqueFree (l + 1) := fun S hS ↦ hcf S hS
  have hle := hfree.card_edgeFinset_le
  rw [Fintype.card_fin] at hle
  have hdisj : Disjoint Gobs.edgeFinset (Gobsᶜ).edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with | _ u v => simp_all
  have hunion : Gobs.edgeFinset ∪ (Gobsᶜ).edgeFinset =
      (⊤ : SimpleGraph (Fin d)).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v => by_cases h : Gobs.Adj u v <;> simp [h, Gobs.ne_of_adj]
  have hsum : #Gobs.edgeFinset + #(Gobsᶜ).edgeFinset = d.choose 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  omega

/-- **Appendix E Turán linear-clique counterexample**: for every $m \ge 2$, taking $d = m^2$ and
the observed graph $G_{\mathrm{obs}} = T(m^2, m)^c$ (disjoint union of $m$ cliques of size $m$),
the number of observed edges satisfies $2 |E(G_{\mathrm{obs}})| \le m^2 (m - 1) < d^{3/2}$, yet
the unobserved complement graph $G_{\mathrm{obs}}^c$ is $(m + 1)$-clique-free. -/
theorem appendixE_turan_linear_clique_counterexample (m : ℕ) (hm : 2 ≤ m) :
    ∃ (Gobs : SimpleGraph (Fin (m * m))) (_ : DecidableRel Gobs.Adj),
      2 * #Gobs.edgeFinset ≤ m * m * (m - 1) ∧ (Gobsᶜ).CliqueFree (m + 1) := by
  classical
  let Gobs : SimpleGraph (Fin (m * m)) := (turanGraph (m * m) m)ᶜ
  refine ⟨Gobs, inferInstance, ?_, ?_⟩
  · have hdeg : ∀ v : Fin (m * m), Gobs.degree v ≤ m - 1 := fun v ↦ by
      let Img : Finset (Fin (m * m)) := (Finset.range m).attach.image fun q ↦
        ⟨q.1 * m + v.1 % m, by
          have hq : q.1 ≤ m - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp q.2)
          have hr : v.1 % m ≤ m - 1 := Nat.le_pred_of_lt (Nat.mod_lt v.1 (by omega))
          have h1 : q.1 * m ≤ (m - 1) * m := Nat.mul_le_mul_right m hq
          have hm1 : 1 ≤ m := by omega
          have h2 : (m - 1) * m + (m - 1) + 1 = m * m := by zify [hm1]; ring
          omega⟩
      have hv_mem : v ∈ Img := Finset.mem_image.mpr
        ⟨⟨v.1 / m, Finset.mem_range.mpr (Nat.div_lt_of_lt_mul v.2)⟩, Finset.mem_attach _ _,
          Fin.ext (Nat.div_add_mod' v.1 m)⟩
      have hsub : Gobs.neighborFinset v ⊆ Img.erase v := fun w hw ↦ by
        rw [mem_neighborFinset, SimpleGraph.compl_adj, turanGraph_adj, not_not] at hw
        refine Finset.mem_erase.mpr ⟨hw.1.symm, Finset.mem_image.mpr
          ⟨⟨w.1 / m, Finset.mem_range.mpr (Nat.div_lt_of_lt_mul w.2)⟩, Finset.mem_attach _ _,
            Fin.ext ?_⟩⟩
        have hwmod : v.1 % m = w.1 % m := hw.2
        dsimp
        rw [hwmod, Nat.div_add_mod']
      calc Gobs.degree v = #(Gobs.neighborFinset v) := rfl
        _ ≤ #(Img.erase v) := Finset.card_le_card hsub
        _ = #Img - 1 := Finset.card_erase_of_mem hv_mem
        _ ≤ m - 1 := Nat.sub_le_sub_right (Finset.card_image_le.trans (by simp)) 1
    calc 2 * #Gobs.edgeFinset
        = ∑ v : Fin (m * m), Gobs.degree v := Gobs.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ _ : Fin (m * m), (m - 1) := Finset.sum_le_sum fun v _ ↦ hdeg v
      _ = m * m * (m - 1) := by simp [Finset.sum_const]
  · change ((turanGraph (m * m) m)ᶜᶜ).CliqueFree (m + 1)
    rw [compl_compl]
    exact turanGraph_cliqueFree (n := m * m) (by omega : 0 < m)

/-- A non-interactive pair-observation protocol over `d` coordinates and `n` users: user `i`
observes the coordinate pair `pair i = (u_i, v_i)` of an independent draw $x \sim p$, applies
local channel `protocol.channel i : Bool × Bool → PMF (O i)`, and the server runs
`protocol.estimator`. -/
structure NonInteractivePairProtocol (d n : ℕ) (O : Fin n → Type*) where
  /-- Fixed coordinate pair queried by user `i : Fin n`. -/
  pair : Fin n → Fin d × Fin d
  /-- Underlying non-interactive local protocol acting on observed pairs `Bool × Bool`. -/
  protocol : NonInteractiveProtocol (Bool × Bool) O

/-- Canonical embedding of a `NonInteractivePairProtocol` into `NonInteractiveProtocol` over
$n$ independent users each holding a full configuration $x \in \mathrm{Fin}\,d \to \mathrm{Bool}$.
-/
def NonInteractivePairProtocol.toNonInteractiveProtocol {d n : ℕ} {O : Fin n → Type*}
    (P : NonInteractivePairProtocol d n O) :
    NonInteractiveProtocol (Fin d → Bool) O where
  channel i x := P.protocol.channel i (x (P.pair i).1, x (P.pair i).2)
  estimator := P.protocol.estimator

/-- Unordered coordinate pairs queried by a `NonInteractivePairProtocol`. -/
def NonInteractivePairProtocol.observedEdgeSet {d n : ℕ} {O : Fin n → Type*}
    (P : NonInteractivePairProtocol d n O) : Finset (Sym2 (Fin d)) :=
  Finset.univ.image fun i ↦ s((P.pair i).1, (P.pair i).2)

/-- Number of distinct pairs queried by `P` is at most the user count `n`. -/
lemma NonInteractivePairProtocol.card_observedEdgeSet_le {d n : ℕ} {O : Fin n → Type*}
    (P : NonInteractivePairProtocol d n O) : #P.observedEdgeSet ≤ n :=
  Finset.card_image_le.trans (by simp)

/-- Output transcript distribution induced by a `NonInteractivePairProtocol` on a distribution
`p : (Fin d → Bool) → ℝ`. -/
def NonInteractivePairProtocol.measure {d n : ℕ} {O : Fin n → Type*}
    [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]
    (P : NonInteractivePairProtocol d n O) {p : (Fin d → Bool) → ℝ} (hp : IsProbDist p) :
    Measure (∀ i : Fin n, O i) :=
  (prodPMF fun i : Fin n ↦
    (pairMarginalPMF hp (P.pair i).1 (P.pair i).2).bind (P.protocol.channel i)).toMeasure

/-- Transcript output measure of a `NonInteractivePairProtocol` is a probability measure. -/
instance NonInteractivePairProtocol.isProbabilityMeasure {d n : ℕ} {O : Fin n → Type*}
    [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]
    (P : NonInteractivePairProtocol d n O) {p : (Fin d → Bool) → ℝ} (hp : IsProbDist p) :
    IsProbabilityMeasure (P.measure hp) := by
  dsimp [NonInteractivePairProtocol.measure]
  infer_instance

private lemma two_point_event_split {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {gap thr : ℝ} (hgap : 2 * thr ≤ gap) (est : Ω → ℝ)
    (H₀ H₁ : ℝ) (hdiff : H₀ - H₁ = gap) :
    1 / 2 ≤ μ.real {o | thr ≤ |est o - H₀|} ∨
      1 / 2 ≤ μ.real {o | thr ≤ |est o - H₁|} := by
  let A₀ : Set Ω := {o | thr ≤ |est o - H₀|}
  let A₁ : Set Ω := {o | thr ≤ |est o - H₁|}
  have huniv : A₀ ∪ A₁ = Set.univ := by
    ext o
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, A₀, A₁]
    by_contra hnot
    push Not at hnot
    have habs := abs_sub_le H₀ (est o) H₁
    rw [abs_sub_comm H₀ (est o)] at habs
    have hle := le_abs_self (H₀ - H₁)
    linarith
  have hsum : 1 ≤ μ.real A₀ + μ.real A₁ := by
    calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ = μ.real (A₀ ∪ A₁) := by rw [huniv]
      _ ≤ μ.real A₀ + μ.real A₁ := measureReal_union_le A₀ A₁
  rcases le_or_gt (1 / 2 : ℝ) (μ.real A₀) with h0 | h0
  · exact Or.inl h0
  · exact Or.inr (by linarith)

/-- **Theorem 5.4 (`thm:det_lower`, Non-Interactive Pair-Observation Lower Bound)**:
for all $d \ge 16$, any sample count $n$ satisfying $2n < (d - 2(d/8))(d - 2(d/8) - 1)$
(in particular every $n \le d^2 / 8$), any finite per-user message alphabets `O`, and any
non-interactive pair-observation protocol `P : NonInteractivePairProtocol d n O`, there exists a
tree-structured distribution `p` on `(T, root)` over `Fin d → Bool` such that
$$\Pr_{o \sim P(p)}\!\left[\frac{d}{64} \le \left|\hat{H}(o) - H(p)\right|\right] \ge \frac{1}{2}.$$
-/
theorem nonInteractive_pairObs_lower_bound {d n : ℕ} (hd : 16 ≤ d)
    (hn : 2 * n < (d - 2 * (d / 8)) * (d - 2 * (d / 8) - 1))
    {O : Fin n → Type*} [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]
    (P : NonInteractivePairProtocol d n O) :
    ∃ (p : (Fin d → Bool) → ℝ) (T : SimpleGraph (Fin d)) (hT : T.IsTree) (root : Fin d)
      (hTS : IsTreeStructured p T hT root),
      1 / 2 ≤ (P.measure hTS.1).real
        {o | (d : ℝ) / 64 ≤ |P.protocol.estimator o - finiteShannonEntropy p|} := by
  classical
  set k : ℕ := d / 8
  have hk4 : 4 * k ≤ d := by omega
  have hk2 : 2 * k ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have hE : 2 * #P.observedEdgeSet < (d - 2 * k) * (d - 2 * k - 1) :=
    (Nat.mul_le_mul_left 2 P.card_observedEdgeSet_le).trans_lt hn
  obtain ⟨a, b, ha, hb, hab, hunobs⟩ :=
    exists_disjoint_unobserved_pairs d k P.observedEdgeSet hk4 hE
  set p₀ := bipartiteMatchDist d k 0 a b
  set p₁ := bipartiteMatchDist d k (1 / 2) a b
  have hIcc₀ : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hIcc₁ : (1 / 2 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hTS₀ := isTreeStructured_bipartiteMatchDist hd1 hk2 hIcc₀ a b ha hb hab
  have hTS₁ := isTreeStructured_bipartiteMatchDist hd1 hk2 hIcc₁ a b ha hb hab
  have hpair_eq : ∀ i : Fin n,
      pairMarginal p₁ (P.pair i).1 (P.pair i).2 = pairMarginal p₀ (P.pair i).1 (P.pair i).2 :=
    fun i ↦ by
      ext c₁ c₂
      have hunobs_i : ∀ r : Fin k,
          ({(P.pair i).1, (P.pair i).2} : Finset (Fin d)) ≠ {a r, b r} := fun r hset ↦ by
        have ha_mem : a r = (P.pair i).1 ∨ a r = (P.pair i).2 := by
          have hm : a r ∈ ({(P.pair i).1, (P.pair i).2} : Finset (Fin d)) := by
            rw [hset]; simp
          simpa using hm
        have hb_mem : b r = (P.pair i).1 ∨ b r = (P.pair i).2 := by
          have hm : b r ∈ ({(P.pair i).1, (P.pair i).2} : Finset (Fin d)) := by
            rw [hset]; simp
          simpa using hm
        rcases ha_mem with ha1 | ha2 <;> rcases hb_mem with hb1 | hb2
        · exact hab r r (ha1.trans hb1.symm)
        · exact hunobs r (ha1 ▸ hb2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
        · exact hunobs r
            (Sym2.eq_swap ▸ ha2 ▸ hb1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
        · exact hab r r (ha2.trans hb2.symm)
      rw [pairMarginal_bipartiteMatchDist_of_unobserved hk2 (1 / 2) a b ha hb hab hunobs_i,
        pairMarginal_bipartiteMatchDist_of_unobserved hk2 0 a b ha hb hab hunobs_i]
  have hmeas_eq : P.measure hTS₁.1 = P.measure hTS₀.1 := by
    dsimp [NonInteractivePairProtocol.measure]
    refine congrArg PMF.toMeasure (congrArg prodPMF (funext fun i ↦
      congrArg (fun q : PMF (Bool × Bool) ↦ q.bind (P.protocol.channel i)) ?_))
    ext ⟨c₁, c₂⟩
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      pairMarginalPMF_apply, pairMarginalPMF_apply, hpair_eq i]
  have hH₀ : finiteShannonEntropy p₀ = (d : ℝ) * Real.log 2 := by
    rw [finiteShannonEntropy_bipartiteMatchDist hk2 hIcc₀ a b ha hb hab,
      finiteShannonEntropy_biasedBernoulli_zero, Nat.cast_sub (by omega : k ≤ d)]
    ring
  have hH₁ : finiteShannonEntropy p₁ = ((d - k : ℕ) : ℝ) * Real.log 2 := by
    rw [finiteShannonEntropy_bipartiteMatchDist hk2 hIcc₁ a b ha hb hab,
      finiteShannonEntropy_biasedBernoulli_half, mul_zero, add_zero]
  have hdiff : finiteShannonEntropy p₀ - finiteShannonEntropy p₁ = (k : ℝ) * Real.log 2 := by
    rw [hH₀, hH₁, Nat.cast_sub (by omega : k ≤ d)]
    ring
  have hgap : (d : ℝ) / 32 ≤ (k : ℝ) * Real.log 2 := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hk_ge : (d : ℝ) / 16 ≤ (k : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by omega : d ≤ k * 16)
    nlinarith
  rcases two_point_event_split (P.measure hTS₀.1) (gap := (k : ℝ) * Real.log 2)
      (thr := (d : ℝ) / 64) (by linarith) P.protocol.estimator
      (finiteShannonEntropy p₀) (finiteShannonEntropy p₁) hdiff with h0 | h1
  · exact ⟨p₀, _, _, _, hTS₀, h0⟩
  · refine ⟨p₁, _, _, _, hTS₁, ?_⟩
    rw [hmeas_eq]
    exact h1

end NonInteractiveLowerBound

/-! ### 3. Sequentially Interactive Pair-Observation Lower Bound (Theorem 5.4) -/

section SeqInteractiveLowerBound

/-- A sequentially interactive pair-observation protocol over `d` coordinates and `n` adaptive
rounds: at step `t : Fin n`, given past transcript `h : Fin t → O`, the server queries coordinate
pair `queryPair t h : Fin d × Fin d` of an independent sample $x \sim p$ and passes $(x_u, x_v)$
through adaptive channel `channel t h : Bool × Bool → PMF O`, outputting `estimator` on the full
transcript `Fin n → O`. -/
structure SeqInteractivePairProtocol (d n : ℕ) (O : Type*) where
  /-- Adaptive coordinate pair queried at step `t` given transcript prefix `Fin t → O`. -/
  queryPair : ∀ t : Fin n, (Fin t → O) → Fin d × Fin d
  /-- Adaptive local channel applied to the queried coordinate pair at step `t`. -/
  channel : ∀ t : Fin n, (Fin t → O) → (Bool × Bool) → PMF O
  /-- Server estimator mapping the full transcript `Fin n → O` to a real estimate. -/
  estimator : (Fin n → O) → ℝ

/-- Canonical embedding of a `SeqInteractivePairProtocol` into `SeqInteractiveProtocol` over $n$
independent users each holding a full configuration
$x \in \mathrm{Fin}\,d \to \mathrm{Bool}$. -/
def SeqInteractivePairProtocol.toSeqInteractive {d n : ℕ} {O : Type*}
    (P : SeqInteractivePairProtocol d n O) :
    SeqInteractiveProtocol (Fin d → Bool) O n where
  queryUser t _ := t
  distinct_users _ := Function.injective_id
  channel t h x := P.channel t h (x (P.queryPair t h).1, x (P.queryPair t h).2)
  estimator := P.estimator

/-- Conditional output distribution at step `t` given transcript prefix `h : Fin t → O`. -/
def SeqInteractivePairProtocol.stepPMF {d n : ℕ} {O : Type*}
    (P : SeqInteractivePairProtocol d n O) {p : (Fin d → Bool) → ℝ} (hp : IsProbDist p)
    (t : Fin n) (h : Fin t → O) : PMF O :=
  (pairMarginalPMF hp (P.queryPair t h).1 (P.queryPair t h).2).bind (P.channel t h)

/-- Product probability mass function over `Fin m → O` induced by an adaptive family of
conditional transition kernels `K : ∀ t : Fin m, (Fin t → O) → PMF O`. -/
def adaptivePMF (m : ℕ) {O : Type*} [Fintype O]
    (K : ∀ t : Fin m, (Fin t → O) → PMF O) : PMF (Fin m → O) :=
  PMF.ofFintype (fun o ↦ ∏ t : Fin m, K t (transcriptPrefix o t) (o t))
    (sum_prod_adaptivePMF m K)

/-- Pointwise evaluation of `adaptivePMF`. -/
@[simp, grind =]
lemma adaptivePMF_apply (m : ℕ) {O : Type*} [Fintype O]
    (K : ∀ t : Fin m, (Fin t → O) → PMF O) (o : Fin m → O) :
    adaptivePMF m K o = ∏ t : Fin m, K t (transcriptPrefix o t) (o t) := rfl

/-- Full transcript probability mass function induced by `P` on `p : (Fin d → Bool) → ℝ`. -/
def SeqInteractivePairProtocol.transcriptPMF {d n : ℕ} {O : Type*} [Fintype O]
    (P : SeqInteractivePairProtocol d n O) {p : (Fin d → Bool) → ℝ} (hp : IsProbDist p) :
    PMF (Fin n → O) :=
  adaptivePMF n fun t h ↦ P.stepPMF hp t h

/-- Pointwise evaluation of `SeqInteractivePairProtocol.transcriptPMF`. -/
@[simp, grind =]
lemma SeqInteractivePairProtocol.transcriptPMF_apply {d n : ℕ} {O : Type*} [Fintype O]
    (P : SeqInteractivePairProtocol d n O) {p : (Fin d → Bool) → ℝ} (hp : IsProbDist p)
    (o : Fin n → O) :
    P.transcriptPMF hp o = ∏ t : Fin n, P.stepPMF hp t (transcriptPrefix o t) (o t) := by
  rw [SeqInteractivePairProtocol.transcriptPMF, adaptivePMF_apply]

/-- Output transcript measure induced by a `SeqInteractivePairProtocol` on `p`. -/
def SeqInteractivePairProtocol.measure {d n : ℕ} {O : Type*} [Fintype O] [MeasurableSpace O]
    (P : SeqInteractivePairProtocol d n O) {p : (Fin d → Bool) → ℝ} (hp : IsProbDist p) :
    Measure (Fin n → O) :=
  (P.transcriptPMF hp).toMeasure

/-- Transcript output measure of a `SeqInteractivePairProtocol` is a probability measure. -/
instance SeqInteractivePairProtocol.isProbabilityMeasure {d n : ℕ} {O : Type*}
    [Fintype O] [MeasurableSpace O]
    (P : SeqInteractivePairProtocol d n O) {p : (Fin d → Bool) → ℝ} (hp : IsProbDist p) :
    IsProbabilityMeasure (P.measure hp) := by
  dsimp [SeqInteractivePairProtocol.measure]
  infer_instance

private noncomputable def pmfKernel {A B : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace B] (K : A → PMF B) : Kernel A B :=
  Kernel.ofFunOfCountable fun a ↦ (K a).toMeasure

private instance pmfKernel_isMarkovKernel {A B : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace B] (K : A → PMF B) :
    IsMarkovKernel (pmfKernel K) :=
  ⟨fun a ↦ PMF.toMeasure.isProbabilityMeasure (K a)⟩

private lemma klDiv_bind_le_klDiv {A B : Type*} [Finite A] [Finite B]
    [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (q₀ q₁ : PMF A) (C : A → PMF B) :
    klDiv (q₀.bind C).toMeasure (q₁.bind C).toMeasure ≤ klDiv q₀.toMeasure q₁.toMeasure := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  have hmap : ∀ q : PMF A, (q.bind C).toMeasure = (q.toMeasure ⊗ₘ pmfKernel C).map Prod.snd :=
    fun q ↦ by
      refine Measure.ext_of_singleton fun b ↦ ?_
      rw [Measure.map_apply measurable_snd (measurableSet_singleton b),
        Measure.compProd_apply (measurable_snd (measurableSet_singleton b)),
        PMF.toMeasure_apply_singleton _ b (measurableSet_singleton b), PMF.bind_apply,
        lintegral_fintype, tsum_fintype]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a), mul_comm]
      congr 1
      exact (PMF.toMeasure_apply_singleton (C a) b (measurableSet_singleton b)).symm
  rw [hmap q₀, hmap q₁]
  refine (klDiv_map_le _ _ measurable_snd).trans ?_
  rw [TauCeti.klDiv_compProd_eq_add_lintegral]
  simp only [klDiv_self, lintegral_zero, add_zero, le_rfl]

private def finSnocEquiv (m : ℕ) (O : Type*) : (Fin m → O) × O ≃ (Fin (m + 1) → O) where
  toFun p := Fin.snoc p.1 p.2
  invFun o := (fun t : Fin m ↦ o t.castSucc, o (Fin.last m))
  left_inv p := Prod.ext
    (funext fun t ↦ Fin.snoc_castSucc (α := fun _ ↦ O) p.2 p.1 t)
    (Fin.snoc_last (α := fun _ ↦ O) p.2 p.1)
  right_inv o := by
    ext i
    induction i using Fin.lastCases
    · exact Fin.snoc_last _ _
    · exact Fin.snoc_castSucc _ _ _

private lemma transcriptPrefix_snoc_castSucc {m : ℕ} {O : Type*} (h : Fin m → O) (y : O)
    (t : Fin m) :
    transcriptPrefix (Fin.snoc h y) t.castSucc = transcriptPrefix h t := by
  ext s
  rw [transcriptPrefix_apply, transcriptPrefix_apply]
  exact Fin.snoc_castSucc (α := fun _ ↦ O) y h ⟨s.1, Nat.lt_trans s.2 t.2⟩

private lemma transcriptPrefix_snoc_last {m : ℕ} {O : Type*} (h : Fin m → O) (y : O) :
    transcriptPrefix (Fin.snoc h y) (Fin.last m) = h := by
  ext s
  rw [transcriptPrefix_apply]
  exact Fin.snoc_castSucc (α := fun _ ↦ O) y h s

private lemma klDiv_adaptivePMF_le_sum :
    ∀ (m : ℕ) {O : Type*} [Fintype O] [MeasurableSpace O] [MeasurableSingletonClass O]
      (K₀ K₁ : ∀ t : Fin m, (Fin t → O) → PMF O),
      klDiv (adaptivePMF m K₀).toMeasure (adaptivePMF m K₁).toMeasure ≤
        ∑ o : Fin m → O,
          adaptivePMF m K₀ o * ∑ t : Fin m,
            klDiv (K₀ t (transcriptPrefix o t)).toMeasure (K₁ t (transcriptPrefix o t)).toMeasure
  | 0, O, _, _, _, K₀, K₁ => by
    have heq : adaptivePMF 0 K₀ = adaptivePMF 0 K₁ := by
      ext o
      simp [adaptivePMF_apply]
    rw [heq, klDiv_self]
    positivity
  | m + 1, O, _, _, _, K₀, K₁ => by
    let K₀_init : ∀ t : Fin m, (Fin t → O) → PMF O := fun t h ↦ K₀ t.castSucc h
    let K₁_init : ∀ t : Fin m, (Fin t → O) → PMF O := fun t h ↦ K₁ t.castSucc h
    let e := finSnocEquiv m O
    have he_snoc : ∀ p : (Fin m → O) × O, e p = Fin.snoc p.1 p.2 := fun _ ↦ rfl
    have hfactor : ∀ (K : ∀ t : Fin (m + 1), (Fin t → O) → PMF O) (h : Fin m → O) (y : O),
        adaptivePMF (m + 1) K (Fin.snoc h y) =
          adaptivePMF m (fun t h' ↦ K t.castSucc h') h * K (Fin.last m) h y := fun K h y ↦ by
      rw [adaptivePMF_apply, adaptivePMF_apply, Fin.prod_univ_castSucc, Fin.snoc_last]
      congr 1
      · refine Finset.prod_congr rfl fun t _ ↦ ?_
        rw [transcriptPrefix_snoc_castSucc h y t, Fin.snoc_castSucc]
      · rw [transcriptPrefix_snoc_last h y]
    have hmap : ∀ (K : ∀ t : Fin (m + 1), (Fin t → O) → PMF O),
        (adaptivePMF (m + 1) K).toMeasure =
          ((adaptivePMF m (fun t h' ↦ K t.castSucc h')).toMeasure ⊗ₘ
            pmfKernel (K (Fin.last m))).map e := fun K ↦ by
      refine Measure.ext_of_singleton fun o ↦ ?_
      obtain ⟨⟨h, y⟩, rfl⟩ := e.surjective o
      rw [PMF.toMeasure_apply_singleton _ (e (h, y)) (measurableSet_singleton _),
        Measure.map_apply (measurable_of_countable e) (measurableSet_singleton _)]
      have hpre : e ⁻¹' {e (h, y)} = {(h, y)} := by
        ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff, e.apply_eq_iff_eq]
      rw [hpre, Measure.compProd_apply (measurableSet_singleton _), lintegral_fintype]
      rw [Finset.sum_eq_single h
        (fun a _ ha ↦ by
          have hset : Prod.mk a ⁻¹' ({(h, y)} : Set ((Fin m → O) × O)) = ∅ := by
            ext b; simp [ha]
          simp [hset])
        (fun hm ↦ (hm (Finset.mem_univ h)).elim)]
      have hset : Prod.mk h ⁻¹' ({(h, y)} : Set ((Fin m → O) × O)) = {y} := by
        ext b; simp
      have hk_app : (pmfKernel (K (Fin.last m))) h (Prod.mk h ⁻¹' {(h, y)}) =
          (K (Fin.last m) h).toMeasure {y} := by
        rw [hset]
        rfl
      rw [hk_app, PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y),
        PMF.toMeasure_apply_singleton _ h (measurableSet_singleton h), mul_comm, he_snoc]
      dsimp only
      exact hfactor K h y
    have hchain : klDiv (adaptivePMF (m + 1) K₀).toMeasure (adaptivePMF (m + 1) K₁).toMeasure ≤
        klDiv (adaptivePMF m K₀_init).toMeasure (adaptivePMF m K₁_init).toMeasure +
          ∑ h : Fin m → O, adaptivePMF m K₀_init h *
            klDiv (K₀ (Fin.last m) h).toMeasure (K₁ (Fin.last m) h).toMeasure := by
      rw [hmap K₀, hmap K₁]
      refine (klDiv_map_le _ _ (measurable_of_countable e)).trans ?_
      rw [TauCeti.klDiv_compProd_eq_add_lintegral]
      refine add_le_add le_rfl ?_
      rw [lintegral_fintype]
      refine Finset.sum_le_sum fun h _ ↦ ?_
      rw [PMF.toMeasure_apply_singleton _ h (measurableSet_singleton h), mul_comm]
      rfl
    have ih := klDiv_adaptivePMF_le_sum m K₀_init K₁_init
    have hrhs : (∑ o : Fin (m + 1) → O,
        adaptivePMF (m + 1) K₀ o * ∑ t : Fin (m + 1),
          klDiv (K₀ t (transcriptPrefix o t)).toMeasure
            (K₁ t (transcriptPrefix o t)).toMeasure) =
        (∑ h : Fin m → O, adaptivePMF m K₀_init h *
          ∑ t : Fin m, klDiv (K₀_init t (transcriptPrefix h t)).toMeasure
            (K₁_init t (transcriptPrefix h t)).toMeasure) +
          ∑ h : Fin m → O, adaptivePMF m K₀_init h *
            klDiv (K₀ (Fin.last m) h).toMeasure (K₁ (Fin.last m) h).toMeasure := by
      rw [← e.sum_comp, Fintype.sum_prod_type]
      simp_rw [he_snoc, hfactor K₀]
      have hsplit_sum : ∀ h : Fin m → O,
          (∑ y : O, (adaptivePMF m K₀_init h * K₀ (Fin.last m) h y) *
            ∑ t : Fin (m + 1), klDiv (K₀ t (transcriptPrefix (Fin.snoc h y) t)).toMeasure
              (K₁ t (transcriptPrefix (Fin.snoc h y) t)).toMeasure) =
            adaptivePMF m K₀_init h *
              (∑ t : Fin m, klDiv (K₀_init t (transcriptPrefix h t)).toMeasure
                (K₁_init t (transcriptPrefix h t)).toMeasure) +
              adaptivePMF m K₀_init h *
                klDiv (K₀ (Fin.last m) h).toMeasure (K₁ (Fin.last m) h).toMeasure := fun h ↦ by
        have hinner : ∀ y : O,
            (∑ t : Fin (m + 1), klDiv (K₀ t (transcriptPrefix (Fin.snoc h y) t)).toMeasure
              (K₁ t (transcriptPrefix (Fin.snoc h y) t)).toMeasure) =
              (∑ t : Fin m, klDiv (K₀_init t (transcriptPrefix h t)).toMeasure
                (K₁_init t (transcriptPrefix h t)).toMeasure) +
                klDiv (K₀ (Fin.last m) h).toMeasure (K₁ (Fin.last m) h).toMeasure := fun y ↦ by
          rw [Fin.sum_univ_castSucc]
          congr 1
          · refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [transcriptPrefix_snoc_castSucc h y t]
          · rw [transcriptPrefix_snoc_last h y]
        simp_rw [hinner, mul_add, Finset.sum_add_distrib]
        have hsumK : (∑ y : O, K₀ (Fin.last m) h y) = 1 :=
          (tsum_fintype _).symm.trans (K₀ (Fin.last m) h).tsum_coe
        have hterm1 : (∑ x : O, adaptivePMF m K₀_init h * K₀ (Fin.last m) h x *
            ∑ t : Fin m, klDiv (K₀_init t (transcriptPrefix h t)).toMeasure
              (K₁_init t (transcriptPrefix h t)).toMeasure) =
            adaptivePMF m K₀_init h *
              ∑ t : Fin m, klDiv (K₀_init t (transcriptPrefix h t)).toMeasure
                (K₁_init t (transcriptPrefix h t)).toMeasure := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
          rw [← Finset.sum_mul, hsumK, one_mul]
        have hterm2 : (∑ x : O, adaptivePMF m K₀_init h * K₀ (Fin.last m) h x *
            klDiv (K₀ (Fin.last m) h).toMeasure (K₁ (Fin.last m) h).toMeasure) =
            adaptivePMF m K₀_init h *
              klDiv (K₀ (Fin.last m) h).toMeasure (K₁ (Fin.last m) h).toMeasure := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
          rw [← Finset.sum_mul, hsumK, one_mul]
        rw [hterm1, hterm2]
      rw [Finset.sum_congr rfl fun h _ ↦ hsplit_sum h, Finset.sum_add_distrib]
    rw [hrhs]
    exact hchain.trans (add_le_add ih le_rfl)

private lemma mem_Icc_of_four_mul_sq_le {η : ℝ} (hη : 4 * η ^ 2 ≤ 1 / 2) :
    η ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  rw [Set.mem_Icc]
  constructor <;> nlinarith [sq_nonneg (2 * η - 1), sq_nonneg (2 * η + 1)]

private lemma klDiv_toothWeight_le {η : ℝ} (hη : 4 * η ^ 2 ≤ 1 / 2) :
    klDiv
      (isProbDist_toothWeight
        (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2))).toPMF.toMeasure
      (isProbDist_toothWeight (mem_Icc_of_four_mul_sq_le hη)).toPMF.toMeasure ≤
      ENNReal.ofReal (4 * η ^ 2) := by
  let h0_icc : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
  have hη_icc : η ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := mem_Icc_of_four_mul_sq_le hη
  have hp_pos : 0 < 1 + 2 * η := by nlinarith [sq_nonneg (2 * η + 1)]
  have hm_pos : 0 < 1 - 2 * η := by nlinarith [sq_nonneg (2 * η - 1)]
  have hden_pos : 0 < 1 - 4 * η ^ 2 := by linarith
  let μ₀ := (isProbDist_toothWeight h0_icc).toPMF.toMeasure
  let μη := (isProbDist_toothWeight hη_icc).toPMF.toMeasure
  have hμη_ne : ∀ z : Bool × Bool, μη {z} ≠ 0 := fun z h0 ↦ by
    have hr := (measureReal_eq_zero_iff (measure_ne_top μη {z})).2 h0
    rw [(isProbDist_toothWeight hη_icc).measureReal_toMeasure_toPMF_singleton z] at hr
    rcases z with ⟨_ | _, _ | _⟩ <;> simp [toothWeight_apply] at hr <;> linarith
  change klDiv μ₀ μη ≤ ENNReal.ofReal (4 * η ^ 2)
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hμη_ne, probReal_univ, probReal_univ]
  simp only [add_sub_cancel_right]
  refine ENNReal.ofReal_le_ofReal ?_
  have hμ₀ : ∀ z : Bool × Bool, μ₀.real {z} = toothWeight 0 z.1 z.2 :=
    (isProbDist_toothWeight h0_icc).measureReal_toMeasure_toPMF_singleton
  have hμη : ∀ z : Bool × Bool, μη.real {z} = toothWeight η z.1 z.2 :=
    (isProbDist_toothWeight hη_icc).measureReal_toMeasure_toPMF_singleton
  simp_rw [hμ₀, hμη]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [toothWeight_apply, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
    zero_div, sub_zero, add_zero]
  have hdiv_p : (1 / 4 : ℝ) / (1 / 4 + η / 2) = (1 + 2 * η)⁻¹ := by
    rw [div_eq_mul_inv, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, ← mul_inv]
    congr 1
    ring
  have hdiv_m : (1 / 4 : ℝ) / (1 / 4 - η / 2) = (1 - 2 * η)⁻¹ := by
    rw [div_eq_mul_inv, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, ← mul_inv]
    congr 1
    ring
  rw [hdiv_p, hdiv_m, Real.log_inv, Real.log_inv]
  have hsum_eq :
      (1 / 4 : ℝ) * -Real.log (1 + 2 * η) + (1 / 4 : ℝ) * -Real.log (1 - 2 * η) +
        ((1 / 4 : ℝ) * -Real.log (1 - 2 * η) + (1 / 4 : ℝ) * -Real.log (1 + 2 * η)) =
        (1 / 2 : ℝ) * Real.log ((1 - 4 * η ^ 2)⁻¹) := by
    have hmul : Real.log (1 + 2 * η) + Real.log (1 - 2 * η) = Real.log (1 - 4 * η ^ 2) := by
      rw [← Real.log_mul hp_pos.ne' hm_pos.ne',
        show (1 + 2 * η) * (1 - 2 * η) = 1 - 4 * η ^ 2 by ring]
    rw [Real.log_inv]
    linear_combination -(1 / 2 : ℝ) * hmul
  rw [hsum_eq]
  have hlog_le : Real.log ((1 - 4 * η ^ 2)⁻¹) ≤ 8 * η ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hden_pos)
    have h2 : (1 - 4 * η ^ 2)⁻¹ - 1 = (4 * η ^ 2) / (1 - 4 * η ^ 2) := by
      rw [eq_div_iff hden_pos.ne', sub_mul, inv_mul_cancel₀ hden_pos.ne']
      ring
    have h3 : (4 * η ^ 2) / (1 - 4 * η ^ 2) ≤ (4 * η ^ 2) / (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    linarith
  linarith

private lemma pair_eq_iff_mem_mem {α : Type*} [DecidableEq α] {u v x y : α}
    (hxy : x ≠ y) (h : ({u, v} : Finset α) = {x, y}) :
    (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  have hu : u = x ∨ u = y := by
    have hmem : u ∈ ({x, y} : Finset α) := h ▸ Finset.mem_insert_self u {v}
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hv : v = x ∨ v = y := by
    have hmem : v ∈ ({x, y} : Finset α) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  rcases hu with rfl | rfl <;> rcases hv with hv | hv
  · have hmem : y ∈ ({u} : Finset α) := by
      have hy_mem : y ∈ ({u, v} : Finset α) :=
        h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      simpa [hv] using hy_mem
    exact (hxy (Finset.mem_singleton.mp hmem).symm).elim
  · exact Or.inl ⟨rfl, hv⟩
  · exact Or.inr ⟨rfl, hv⟩
  · have hmem : x ∈ ({u} : Finset α) := by
      have : x ∈ ({u, v} : Finset α) := h.symm ▸ Finset.mem_insert_self x {u}
      simpa [hv] using this
    exact (hxy (Finset.mem_singleton.mp hmem)).elim

private lemma klDiv_pairMarginal_edge_le {d k : ℕ} (hk : 2 * k ≤ d)
    {η : ℝ} (hη : 4 * η ^ 2 ≤ 1 / 2) (a b : Fin k → Fin d)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ r₁ r₂, a r₁ ≠ b r₂)
    {p₀ p₁ : (Fin d → Bool) → ℝ} (hp₀ : IsProbDist p₀) (hp₁ : IsProbDist p₁)
    (hp₀_eq : p₀ = bipartiteMatchDist d k 0 a b)
    (hp₁_eq : p₁ = bipartiteMatchDist d k η a b) (r : Fin k) :
    klDiv (pairMarginalPMF hp₀ (a r) (b r)).toMeasure
      (pairMarginalPMF hp₁ (a r) (b r)).toMeasure ≤ ENNReal.ofReal (4 * η ^ 2) := by
  let h0_icc : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
  have hη_icc : η ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := mem_Icc_of_four_mul_sq_le hη
  have hpmf₀ : pairMarginalPMF hp₀ (a r) (b r) = (isProbDist_toothWeight h0_icc).toPMF := by
    ext ⟨c₁, c₂⟩
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      pairMarginalPMF_apply, IsProbDist.toPMF_apply,
      ENNReal.toReal_ofReal (toothWeight_nonneg h0_icc c₁ c₂)]
    subst hp₀_eq
    exact pairMarginal_bipartiteMatchDist_edge hk 0 a b ha hb hab r c₁ c₂
  have hpmf₁ : pairMarginalPMF hp₁ (a r) (b r) = (isProbDist_toothWeight hη_icc).toPMF := by
    ext ⟨c₁, c₂⟩
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      pairMarginalPMF_apply, IsProbDist.toPMF_apply,
      ENNReal.toReal_ofReal (toothWeight_nonneg hη_icc c₁ c₂)]
    subst hp₁_eq
    exact pairMarginal_bipartiteMatchDist_edge hk η a b ha hb hab r c₁ c₂
  rw [hpmf₀, hpmf₁]
  exact klDiv_toothWeight_le hη

/-- **Adaptive KL step-counting bound**: for any two distributions `p₀, p₁ : (Fin d → Bool) → ℝ`
(`hp₀`, `hp₁`) and any `P : SeqInteractivePairProtocol d n O`, the transcript KL divergence
$\mathrm{klDiv}(P(p_0) \,\Vert\, P(p_1))$ is at most the expected sum of per-step queried pair
marginal KL divergences. -/
theorem toReal_klDiv_seqInteractive_le {d n : ℕ} {O : Type*} [Fintype O] [MeasurableSpace O]
    [MeasurableSingletonClass O] (P : SeqInteractivePairProtocol d n O)
    {p₀ p₁ : (Fin d → Bool) → ℝ} (hp₀ : IsProbDist p₀) (hp₁ : IsProbDist p₁) :
    klDiv (P.measure hp₀) (P.measure hp₁) ≤
      ∑ o : Fin n → O, P.transcriptPMF hp₀ o * ∑ t : Fin n,
        klDiv
          (pairMarginalPMF hp₀ (P.queryPair t (transcriptPrefix o t)).1
            (P.queryPair t (transcriptPrefix o t)).2).toMeasure
          (pairMarginalPMF hp₁ (P.queryPair t (transcriptPrefix o t)).1
            (P.queryPair t (transcriptPrefix o t)).2).toMeasure := by
  dsimp [SeqInteractivePairProtocol.measure, SeqInteractivePairProtocol.transcriptPMF]
  refine (klDiv_adaptivePMF_le_sum n (fun t h ↦ P.stepPMF hp₀ t h)
    (fun t h ↦ P.stepPMF hp₁ t h)).trans ?_
  refine Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun t _ ↦ ?_
  exact klDiv_bind_le_klDiv
    (pairMarginalPMF hp₀ (P.queryPair t (transcriptPrefix o t)).1
      (P.queryPair t (transcriptPrefix o t)).2)
    (pairMarginalPMF hp₁ (P.queryPair t (transcriptPrefix o t)).1
      (P.queryPair t (transcriptPrefix o t)).2)
    (P.channel t (transcriptPrefix o t))

/-- **Theorem 5.4 (`thm:adaptive_joint`, Sequentially Interactive Pair-Observation Lower Bound)**:
for all $d \ge 4$, any accuracy parameter $\varepsilon \in (0, 1/4)$, any step count $n \le
\frac{d}{64 \varepsilon}$, any finite per-step alphabet `O`, and any sequentially interactive
pair-observation protocol `P : SeqInteractivePairProtocol d n O`, there exists a tree-structured
distribution `p` on `(T, root)` over `Fin d → Bool` such that
$$\frac{1}{8} \le \Pr_{o \sim P(p)}\!\left[\frac{\varepsilon \cdot d}{16} \le
\left|\hat{H}(o) - H(p)\right|\right].$$
-/
theorem seqInteractive_pairObs_lower_bound {d n : ℕ} (hd : 4 ≤ d)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4) (hn : (n : ℝ) ≤ (d : ℝ) / (64 * ε))
    {O : Type*} [Fintype O] [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : SeqInteractivePairProtocol d n O) :
    ∃ (p : (Fin d → Bool) → ℝ) (T : SimpleGraph (Fin d)) (hT : T.IsTree) (root : Fin d)
      (hTS : IsTreeStructured p T hT root),
      1 / 8 ≤ (P.measure hTS.1).real
        {o | ε * (d : ℝ) / 16 ≤ |P.estimator o - finiteShannonEntropy p|} := by
  classical
  set k : ℕ := d / 4
  have hk_pos : 1 ≤ k := by omega
  have hk4 : 4 * k ≤ d := by omega
  have hk2 : 2 * k ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  let a : Fin (2 * k) → Fin k → Fin d := fun _ r ↦ ⟨2 * r.1, by omega⟩
  let b : Fin (2 * k) → Fin k → Fin d := fun j r ↦
    ⟨2 * k + (j.1 + r.1) % (2 * k), by
      have hmod := Nat.mod_lt (j.1 + r.1) (by omega : 0 < 2 * k)
      omega⟩
  have ha : ∀ j, Function.Injective (a j) := fun j r₁ r₂ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [a] at this; omega)
  have hb : ∀ j, Function.Injective (b j) := fun j r₁ r₂ h ↦ by
    have hval := congrArg Fin.val h
    dsimp [b] at hval
    have hmod : (j.1 + r₁.1) % (2 * k) = (j.1 + r₂.1) % (2 * k) := by omega
    rcases lt_or_ge (j.1 + r₁.1) (2 * k) with h1 | h1 <;>
      rcases lt_or_ge (j.1 + r₂.1) (2 * k) with h2 | h2
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
      exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod h2,
        Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt h2] at hmod
      omega
    · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_sub_mod h2,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      exact Fin.ext (by omega)
  have hab : ∀ j r₁ r₂, a j r₁ ≠ b j r₂ := fun j r₁ r₂ h ↦ by
    have hval := congrArg Fin.val h
    dsimp [a, b] at hval
    omega
  have hedge_disj : ∀ (u v : Fin d) (j₁ j₂ : Fin (2 * k)) (r₁ r₂ : Fin k),
      ({u, v} : Finset (Fin d)) = {a j₁ r₁, b j₁ r₁} →
      ({u, v} : Finset (Fin d)) = {a j₂ r₂, b j₂ r₂} → j₁ = j₂ := by
    intro u v j₁ j₂ r₁ r₂ h1 h2
    have hset : ({a j₁ r₁, b j₁ r₁} : Finset (Fin d)) = {a j₂ r₂, b j₂ r₂} := h1.symm.trans h2
    have ha1_mem : a j₁ r₁ ∈ ({a j₂ r₂, b j₂ r₂} : Finset (Fin d)) :=
      hset ▸ Finset.mem_insert_self _ _
    have hr_eq : r₁ = r₂ := by
      rcases Finset.mem_insert.mp ha1_mem with ha_eq | hb_eq
      · have hval := congrArg Fin.val ha_eq
        dsimp [a] at hval
        exact Fin.ext (by omega)
      · have hval := congrArg Fin.val (Finset.mem_singleton.mp hb_eq)
        dsimp [a, b] at hval
        omega
    subst hr_eq
    have hb1_mem : b j₁ r₁ ∈ ({a j₂ r₁, b j₂ r₁} : Finset (Fin d)) :=
      hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hb1_mem with ha_eq | hb_eq
    · have hval := congrArg Fin.val ha_eq
      dsimp [a, b] at hval
      omega
    · have hval := congrArg Fin.val (Finset.mem_singleton.mp hb_eq)
      dsimp [b] at hval
      have hmod : (j₁.1 + r₁.1) % (2 * k) = (j₂.1 + r₁.1) % (2 * k) := by omega
      rcases lt_or_ge (j₁.1 + r₁.1) (2 * k) with hlt1 | hge1 <;>
        rcases lt_or_ge (j₂.1 + r₁.1) (2 * k) with hlt2 | hge2
      · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod; exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_sub_mod hge2,
          Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt hlt2] at hmod; omega
      · rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_sub_mod hge2,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        exact Fin.ext (by omega)
  let j₀ : Fin (2 * k) := ⟨0, by omega⟩
  set p₀ := bipartiteMatchDist d k 0 (a j₀) (b j₀)
  have hIcc₀ : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hTS₀ := isTreeStructured_bipartiteMatchDist hd1 hk2 hIcc₀ (a j₀) (b j₀)
    (ha j₀) (hb j₀) (hab j₀)
  let η : ℝ := Real.sqrt (ε / 2)
  have hη_nn : 0 ≤ η := Real.sqrt_nonneg (ε / 2)
  have hη_sq : η ^ 2 = ε / 2 := Real.sq_sqrt (by positivity)
  have h4η : 4 * η ^ 2 ≤ 1 / 2 := by linarith
  have hη_lt : η < 1 / 2 := by nlinarith [sq_nonneg (2 * η - 1)]
  have hη_mem : η ∈ Set.Ico (0 : ℝ) (1 / 2) := ⟨hη_nn, hη_lt⟩
  have hη_Icc : η ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith, hη_lt.le⟩
  let pj : Fin (2 * k) → (Fin d → Bool) → ℝ := fun j ↦ bipartiteMatchDist d k η (a j) (b j)
  have hTSj : ∀ j : Fin (2 * k),
      IsTreeStructured (pj j) (matchingTree d k hd1 (a j) (b j) (hb j) (hab j))
        (isTree_matchingTree d k hd1 (a j) (b j) (hb j) (hab j)) (matchingRoot d k hd1 (a j)) :=
    fun j ↦ isTreeStructured_bipartiteMatchDist hd1 hk2 hη_Icc (a j) (b j) (ha j) (hb j) (hab j)
  have hp₀_eq : ∀ j : Fin (2 * k), p₀ = bipartiteMatchDist d k 0 (a j) (b j) := fun j ↦ by
    ext x
    dsimp [p₀]
    rw [bipartiteMatchDist_zero hk2 (a j₀) (b j₀) x, bipartiteMatchDist_zero hk2 (a j) (b j) x]
  have hkl_pair_le : ∀ (j : Fin (2 * k)) (u v : Fin d),
      klDiv (pairMarginalPMF hTS₀.1 u v).toMeasure (pairMarginalPMF (hTSj j).1 u v).toMeasure ≤
        if ∃ r : Fin k, ({u, v} : Finset (Fin d)) = {a j r, b j r} then
          ENNReal.ofReal (4 * ε)
        else 0 := fun j u v ↦ by
    split_ifs with hex
    · obtain ⟨r, hr⟩ := hex
      have hle24 : ENNReal.ofReal (4 * η ^ 2) ≤ ENNReal.ofReal (4 * ε) :=
        ENNReal.ofReal_le_ofReal (by linarith)
      rcases pair_eq_iff_mem_mem (hab j r r) hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (klDiv_pairMarginal_edge_le hk2 h4η (a j) (b j)
          (ha j) (hb j) (hab j) hTS₀.1 (hTSj j).1 (hp₀_eq j) rfl r).trans hle24
      · let sw : Bool × Bool ≃ Bool × Bool := Equiv.prodComm Bool Bool
        have hsw : ∀ (q : (Fin d → Bool) → ℝ) (hq : IsProbDist q),
            (pairMarginalPMF hq (b j r) (a j r)).toMeasure =
              ((pairMarginalPMF hq (a j r) (b j r)).toMeasure).map sw := fun q hq ↦ by
          refine Measure.ext_of_singleton fun ⟨c₁, c₂⟩ ↦ ?_
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
            Measure.map_apply (measurable_of_countable sw) (measurableSet_singleton _)]
          have hpre : sw ⁻¹' {(c₁, c₂)} = {(c₂, c₁)} := by
            ext ⟨x₁, x₂⟩; simp [sw, Prod.ext_iff, and_comm]
          rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
            ← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
            pairMarginalPMF_apply, pairMarginalPMF_apply, pairMarginal_comm]
        rw [hsw p₀ hTS₀.1, hsw (pj j) (hTSj j).1]
        refine (klDiv_map_le _ _ (measurable_of_countable sw)).trans ?_
        exact (klDiv_pairMarginal_edge_le hk2 h4η (a j) (b j)
          (ha j) (hb j) (hab j) hTS₀.1 (hTSj j).1 (hp₀_eq j) rfl r).trans hle24
    · push Not at hex
      have heq : pairMarginalPMF hTS₀.1 u v = pairMarginalPMF (hTSj j).1 u v := by
        ext ⟨c₁, c₂⟩
        rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
          pairMarginalPMF_apply, pairMarginalPMF_apply]
        have hp₀' : p₀ = bipartiteMatchDist d k 0 (a j) (b j) := hp₀_eq j
        have hu1 : pairMarginal p₀ u v c₁ c₂ =
            if u = v then (if c₁ = c₂ then 1 / 2 else 0) else 1 / 4 := by
          rw [hp₀']
          exact pairMarginal_bipartiteMatchDist_of_unobserved hk2 0 (a j) (b j)
            (ha j) (hb j) (hab j) hex c₁ c₂
        have hu2 : pairMarginal (pj j) u v c₁ c₂ =
            if u = v then (if c₁ = c₂ then 1 / 2 else 0) else 1 / 4 :=
          pairMarginal_bipartiteMatchDist_of_unobserved hk2 η (a j) (b j)
            (ha j) (hb j) (hab j) hex c₁ c₂
        rw [hu1, hu2]
      rw [heq, klDiv_self]
  have hsum_j_le :
      (∑ j : Fin (2 * k), klDiv (P.measure hTS₀.1) (P.measure (hTSj j).1)) ≤
        ENNReal.ofReal ((n : ℝ) * (4 * ε)) := by
    have h1 : (∑ j : Fin (2 * k), klDiv (P.measure hTS₀.1) (P.measure (hTSj j).1)) ≤
        ∑ j : Fin (2 * k), ∑ o : Fin n → O, P.transcriptPMF hTS₀.1 o * ∑ t : Fin n,
          (if ∃ r : Fin k,
              ({(P.queryPair t (transcriptPrefix o t)).1,
                (P.queryPair t (transcriptPrefix o t)).2} : Finset (Fin d)) =
              {a j r, b j r} then ENNReal.ofReal (4 * ε) else 0) :=
      Finset.sum_le_sum fun j _ ↦ (toReal_klDiv_seqInteractive_le P hTS₀.1 (hTSj j).1).trans
        (Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun t _ ↦ hkl_pair_le j _ _) (by positivity))
    have hinner_t : ∀ (o : Fin n → O) (t : Fin n),
        (∑ j : Fin (2 * k),
          if ∃ r : Fin k,
              ({(P.queryPair t (transcriptPrefix o t)).1,
                (P.queryPair t (transcriptPrefix o t)).2} : Finset (Fin d)) =
              {a j r, b j r} then ENNReal.ofReal (4 * ε) else 0) ≤
          ENNReal.ofReal (4 * ε) := fun o t ↦ by
      by_cases hex : ∃ (j₀ : Fin (2 * k)) (r₀ : Fin k),
          ({(P.queryPair t (transcriptPrefix o t)).1,
            (P.queryPair t (transcriptPrefix o t)).2} : Finset (Fin d)) = {a j₀ r₀, b j₀ r₀}
      · obtain ⟨j₁, r₁, hj₁⟩ := hex
        rw [Finset.sum_eq_single j₁]
        · exact (ite_eq_left ⟨r₁, hj₁⟩).le
        · intro j _ hj_ne
          rw [ite_eq_right fun ⟨r, hr⟩ ↦ hj_ne (hedge_disj _ _ j j₁ r r₁ hr hj₁)]
        · intro hmem; exact (hmem (Finset.mem_univ j₁)).elim
      · push Not at hex
        have hzero : (∑ j : Fin (2 * k),
            if ∃ r : Fin k,
                ({(P.queryPair t (transcriptPrefix o t)).1,
                  (P.queryPair t (transcriptPrefix o t)).2} : Finset (Fin d)) =
                {a j r, b j r} then ENNReal.ofReal (4 * ε) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun ⟨r, hr⟩ ↦ hex j r hr
        rw [hzero]
        exact by positivity
    have hswap : (∑ j : Fin (2 * k), ∑ o : Fin n → O, P.transcriptPMF hTS₀.1 o * ∑ t : Fin n,
        if ∃ r : Fin k,
            ({(P.queryPair t (transcriptPrefix o t)).1,
              (P.queryPair t (transcriptPrefix o t)).2} : Finset (Fin d)) =
            {a j r, b j r} then ENNReal.ofReal (4 * ε) else 0) ≤
        ENNReal.ofReal ((n : ℝ) * (4 * ε)) := by
      rw [Finset.sum_comm]
      have hterm_o : ∀ o : Fin n → O,
          (∑ j : Fin (2 * k), P.transcriptPMF hTS₀.1 o * ∑ t : Fin n,
            if ∃ r : Fin k,
                ({(P.queryPair t (transcriptPrefix o t)).1,
                  (P.queryPair t (transcriptPrefix o t)).2} : Finset (Fin d)) =
                {a j r, b j r} then ENNReal.ofReal (4 * ε) else 0) ≤
            P.transcriptPMF hTS₀.1 o * ((n : ℝ≥0∞) * ENNReal.ofReal (4 * ε)) := fun o ↦ by
        simp_rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.sum_comm]
        calc (∑ t : Fin n, ∑ j : Fin (2 * k),
              if ∃ r : Fin k,
                  ({(P.queryPair t (transcriptPrefix o t)).1,
                    (P.queryPair t (transcriptPrefix o t)).2} : Finset (Fin d)) =
                  {a j r, b j r} then ENNReal.ofReal (4 * ε) else 0)
            ≤ ∑ _ : Fin n, ENNReal.ofReal (4 * ε) := Finset.sum_le_sum fun t _ ↦ hinner_t o t
          _ = (n : ℝ≥0∞) * ENNReal.ofReal (4 * ε) := by simp [Finset.sum_const]
      calc (∑ o : Fin n → O, ∑ j : Fin (2 * k), P.transcriptPMF hTS₀.1 o * ∑ t : Fin n,
            if ∃ r : Fin k,
                ({(P.queryPair t (transcriptPrefix o t)).1,
                  (P.queryPair t (transcriptPrefix o t)).2} : Finset (Fin d)) =
                {a j r, b j r} then ENNReal.ofReal (4 * ε) else 0)
          ≤ ∑ o : Fin n → O, P.transcriptPMF hTS₀.1 o * ((n : ℝ≥0∞) * ENNReal.ofReal (4 * ε)) :=
            Finset.sum_le_sum fun o _ ↦ hterm_o o
        _ = (∑ o : Fin n → O, P.transcriptPMF hTS₀.1 o) *
              ((n : ℝ≥0∞) * ENNReal.ofReal (4 * ε)) := (Finset.sum_mul _ _ _).symm
        _ = ENNReal.ofReal ((n : ℝ) * (4 * ε)) := by
            have hsum1 : (∑ o : Fin n → O, P.transcriptPMF hTS₀.1 o) = 1 :=
              (tsum_fintype _).symm.trans (P.transcriptPMF hTS₀.1).tsum_coe
            rw [hsum1, one_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    exact h1.trans hswap
  have havg_kl : ∃ j : Fin (2 * k),
      klDiv (P.measure hTS₀.1) (P.measure (hTSj j).1) ≤ ENNReal.ofReal (7 / 32) := by
    have hne : (Finset.univ : Finset (Fin (2 * k))).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
    have hj_ne_top : ∀ j : Fin (2 * k),
        klDiv (P.measure hTS₀.1) (P.measure (hTSj j).1) ≠ ⊤ := fun j ↦
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_univ j)).trans hsum_j_le)
    have hmul_le : (n : ℝ) * (4 * ε) ≤ (2 * (k : ℝ)) * (7 / 32 : ℝ) := by
      have hk7 : (d : ℝ) ≤ 7 * (k : ℝ) := by exact_mod_cast (by omega : d ≤ 7 * k)
      have hn1 : (n : ℝ) * (4 * ε) ≤ ((d : ℝ) / (64 * ε)) * (4 * ε) :=
        mul_le_mul_of_nonneg_right hn (by positivity)
      have hdiv : ((d : ℝ) / (64 * ε)) * (4 * ε) = (d : ℝ) / 16 := by
        field_simp [hε₀.ne']
        ring
      nlinarith
    have hsum_real : (∑ j : Fin (2 * k),
        (klDiv (P.measure hTS₀.1) (P.measure (hTSj j).1)).toReal) ≤
        ∑ _ : Fin (2 * k), (7 / 32 : ℝ) := by
      rw [← ENNReal.toReal_sum (fun j _ ↦ hj_ne_top j)]
      calc (∑ j : Fin (2 * k), klDiv (P.measure hTS₀.1) (P.measure (hTSj j).1)).toReal
          ≤ (ENNReal.ofReal ((n : ℝ) * (4 * ε))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_j_le
        _ = (n : ℝ) * (4 * ε) := ENNReal.toReal_ofReal (by positivity)
        _ ≤ (2 * (k : ℝ)) * (7 / 32 : ℝ) := hmul_le
        _ = ∑ _ : Fin (2 * k), (7 / 32 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_mul, Nat.cast_ofNat]
    obtain ⟨j, _, hj_real⟩ := Finset.exists_le_of_sum_le hne hsum_real
    refine ⟨j, ?_⟩
    rw [← ENNReal.ofReal_toReal (hj_ne_top j)]
    exact ENNReal.ofReal_le_ofReal hj_real
  obtain ⟨j₁, hj₁_kl⟩ := havg_kl
  have hH₀ : finiteShannonEntropy p₀ = (d : ℝ) * Real.log 2 := by
    rw [finiteShannonEntropy_bipartiteMatchDist hk2 hIcc₀ (a j₀) (b j₀) (ha j₀) (hb j₀) (hab j₀),
      finiteShannonEntropy_biasedBernoulli_zero, Nat.cast_sub (by omega : k ≤ d)]
    ring
  have hH₁ : finiteShannonEntropy (pj j₁) =
      ((d - k : ℕ) : ℝ) * Real.log 2 + (k : ℝ) * finiteShannonEntropy (biasedBernoulli η) :=
    finiteShannonEntropy_bipartiteMatchDist hk2 hη_Icc (a j₁) (b j₁) (ha j₁) (hb j₁) (hab j₁)
  have hdiff : finiteShannonEntropy p₀ - finiteShannonEntropy (pj j₁) =
      (k : ℝ) * (finiteShannonEntropy (biasedBernoulli 0) -
        finiteShannonEntropy (biasedBernoulli η)) := by
    rw [hH₀, hH₁, finiteShannonEntropy_biasedBernoulli_zero, Nat.cast_sub (by omega : k ≤ d)]
    ring
  have hgap : ε * (d : ℝ) / 8 ≤ finiteShannonEntropy p₀ - finiteShannonEntropy (pj j₁) := by
    have hbern : ε ≤ finiteShannonEntropy (biasedBernoulli 0) -
        finiteShannonEntropy (biasedBernoulli η) := by
      have h2 := entropy_half_sub_biasedBernoulli_ge hη_mem
      linarith
    have hk7 : (d : ℝ) ≤ 7 * (k : ℝ) := by exact_mod_cast (by omega : d ≤ 7 * k)
    have hmul : (k : ℝ) * ε ≤ finiteShannonEntropy p₀ - finiteShannonEntropy (pj j₁) := by
      rw [hdiff]
      exact mul_le_mul_of_nonneg_left hbern (Nat.cast_nonneg k)
    have hd_le : (d : ℝ) * ε ≤ 7 * ((k : ℝ) * ε) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hk7 hε₀.le
    have hkε_nn : 0 ≤ (k : ℝ) * ε := by positivity
    linarith
  rcases two_point_event_split (P.measure hTS₀.1)
      (gap := finiteShannonEntropy p₀ - finiteShannonEntropy (pj j₁))
      (thr := ε * (d : ℝ) / 16) (by linarith) P.estimator
      (finiteShannonEntropy p₀) (finiteShannonEntropy (pj j₁)) rfl with h0 | h1
  · exact ⟨p₀, _, _, _, hTS₀, by linarith⟩
  · refine ⟨pj j₁, _, _, _, hTSj j₁, ?_⟩
    set A₁ : Set (Fin n → O) :=
      {o | ε * (d : ℝ) / 16 ≤ |P.estimator o - finiteShannonEntropy (pj j₁)|}
    have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv
      (μ := P.measure hTS₀.1) (ν := P.measure (hTSj j₁).1) (MeasurableSet.of_discrete (s := A₁))
    have hsq_le : 2 * ((P.measure hTS₀.1).real A₁ - (P.measure (hTSj j₁).1).real A₁) ^ 2 ≤
        7 / 32 := by
      rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num)]
      exact hpinsker.trans hj₁_kl
    have hsub_le : (P.measure hTS₀.1).real A₁ - (P.measure (hTSj j₁).1).real A₁ ≤ 3 / 8 := by
      nlinarith [sq_nonneg
        ((P.measure hTS₀.1).real A₁ - (P.measure (hTSj j₁).1).real A₁ - 3 / 8)]
    change 1 / 8 ≤ (P.measure (hTSj j₁).1).real A₁
    linarith

end SeqInteractiveLowerBound

end Papers.arxiv_2305_07751
end
