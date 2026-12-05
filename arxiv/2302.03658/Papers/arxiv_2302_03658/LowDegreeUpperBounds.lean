module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Rotenberg, Wasim Huleihel, Ofer
   Shayevitz, "Planted Bipartite Graph Detection", arXiv:2302.03658,
   https://arxiv.org/abs/2302.03658, DOI: https://doi.org/10.1109/tit.2024.3382228. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03658.LowDegreeParseval

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Low-Degree Likelihood Ratio Upper Bounds for Planted Bipartite Detection

Low-degree likelihood ratio upper bounds (`SimpleGraph.IsLowDegreeHard`) for planted bipartite
subgraph detection $\mathsf{PDBS}(n, k_{\mathrm{R}}, k_{\mathrm{L}}, p, q)$ (`arXiv:2302.03658`,
`namespace Papers.arxiv_2302_03658`) under standard Lean axioms (`main.tex`):
- **Dense regime** (Theorem 3 Part 1, line 503; Section 6.3.1, lines 1198–1256):
  `bipartiteCoverProb_sq_le_dense`, `probNormSq_lowDegreeLikelihoodRatio_plantedBipartite_le_dense`,
  `lowDegreeHard_plantedBipartite_dense_of_chiSq_isBigO`, `theorem_gap_dense_upper_polylog`
  ($D(n) \le C (\log n)^{1 + \varepsilon}$, $\varepsilon \in (0, 1)$), `theorem_gap_dense_upper`.
- **Sparse & log-density regimes** (Theorem 3 Part 2, line 504; Remark 1, lines 517–519;
  Section 6.3.2, lines 1257–1341):
  `probNormSq_lowDegreeLikelihoodRatio_plantedBipartite_le_sparse`,
  `lowDegreeHard_plantedBipartite_of_chiSq_polyLess`, `bernoulliChiSq_isBigO_of_isTheta`,
  `remark_log_density_upper` ($0 < \alpha \le \beta < 2\alpha$), `theorem_gap_sparse_upper`.
- **Source discrepancies**: (1) At $\beta = 2\alpha$ (`lines 517–519`), $\chi^2(p \| q) =
  \Theta(1)$ no
  longer decays polynomially, so `remark_log_density_upper` imposes $\beta < 2\alpha$.
  (2) Conjecture 1 requires $D(n) \ge (\log n)^{1 + \varepsilon}$ (`lines 496, 503, 511`);
  `theorem_gap_dense_upper_polylog` extends the dense upper bound to $\varepsilon \in (0, 1)$.
-/

public section

namespace Papers.arxiv_2302_03658

open scoped Finset BigOperators
open SimpleGraph MeasureTheory ProbabilityTheory Asymptotics

/-! ### 1. Dense-Regime Low-Degree Upper Bounds -/

private lemma exp_mul_div_sub_le_two_mul_exp_div {kR kL n : ℕ} (h2k : 2 * kR ≤ n) :
    Real.exp 1 * (kL : ℝ) / ((n - kR : ℕ) : ℝ) ≤ 2 * Real.exp 1 * (kL : ℝ) / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < n - kR)) (by exact_mod_cast hn)]
    have hSub : (n : ℝ) ≤ 2 * ((n - kR : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - kR))
    have hMul := mul_le_mul_of_nonneg_left hSub
      (mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg kL))
    linarith

private lemma bipartite_choose_div_sq_le {kR kL n a b : ℕ} (hsum : kR + kL ≤ n)
    (h2kR : 2 * kR ≤ n) :
    ((kR.choose a * kL.choose b : ℝ) / (n.choose a * (n - kR).choose b)) ^ 2 ≤
      ((Real.exp 1) ^ 2 * (kR : ℝ) ^ 2 / (n : ℝ) ^ 2) ^ a *
        (4 * (Real.exp 1) ^ 2 * (kL : ℝ) ^ 2 / (n : ℝ) ^ 2) ^ b := by
  have hf1 := choose_div_choose_le_exp_pow (a := a) (by omega : kR ≤ n)
  have hf2 := (choose_div_choose_le_exp_pow (a := b) (by omega : kL ≤ n - kR)).trans
    (pow_le_pow_left₀ (by positivity) (exp_mul_div_sub_le_two_mul_exp_div h2kR) b)
  have hProd : (kR.choose a * kL.choose b : ℝ) / (n.choose a * (n - kR).choose b) ≤
      (Real.exp 1 * (kR : ℝ) / (n : ℝ)) ^ a * (2 * Real.exp 1 * (kL : ℝ) / (n : ℝ)) ^ b := by
    rw [mul_div_mul_comm]; exact mul_le_mul hf1 hf2 (by positivity) (by positivity)
  refine (pow_le_pow_left₀ (by positivity) hProd 2).trans_eq ?_
  rw [mul_pow, pow_right_comm _ a 2, pow_right_comm _ b 2]; congr 1 <;> (congr 1; ring)

private lemma bipartiteCoverProb_sq_le_dense_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {kR kL : ℕ} (hk : kL ≤ kR) (h2k : 2 * kR ≤ Fintype.card V) (S : Finset (NonDiagPair V)) :
    (bipartiteCoverProb V kR kL S) ^ 2 ≤ (4 : ℝ) ^ S.card *
      (4 * (Real.exp 1) ^ 2 * (kR : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2) ^ (edgeSupport S).card := by
  set n := Fintype.card V; set g := 4 * (Real.exp 1) ^ 2 * (kR : ℝ) ^ 2 / (n : ℝ) ^ 2
  have hTerm : ∀ bp ∈ compatibleBipartitions S,
      ((kR.choose bp.1.card * kL.choose bp.2.card : ℝ) /
        (n.choose bp.1.card * (n - kR).choose bp.2.card)) ^ 2 ≤ g ^ (edgeSupport S).card := by
    intro bp hbp; rcases mem_compatibleBipartitions_iff.mp hbp with ⟨hDisj, hUnion, _⟩
    have h1 : (Real.exp 1) ^ 2 * (kR : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ g := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      linarith [show (0 : ℝ) ≤ (Real.exp 1) ^ 2 * (kR : ℝ) ^ 2 by positivity]
    have h2 : 4 * (Real.exp 1) ^ 2 * (kL : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ g :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hk) 2) (by positivity)) (sq_nonneg _)
    refine (bipartite_choose_div_sq_le (by omega) h2k).trans ?_
    rw [← hUnion, Finset.card_union_of_disjoint hDisj, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _)
      (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) (by positivity)
  have hCard : (#(compatibleBipartitions S) : ℝ) ≤ (2 : ℝ) ^ S.card := by
    exact_mod_cast card_compatibleBipartitions_le_two_pow S
  refine ((bipartiteCoverProb_sq_le (V := V) (by omega) S).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hTerm) (by positivity))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCard (by positivity))
    (by positivity)).trans_eq ?_
  rw [← mul_pow]; norm_num

/-- Squared cover-probability upper bound in terms of `#(edgeSupport S)` whenever
`2 * max kR kL ≤ Fintype.card V`. -/
theorem bipartiteCoverProb_sq_le_dense {V : Type*} [Fintype V] [DecidableEq V]
    {kR kL : ℕ} (h2k : 2 * max kR kL ≤ Fintype.card V) (S : Finset (NonDiagPair V)) :
    (bipartiteCoverProb V kR kL S) ^ 2 ≤ (4 : ℝ) ^ S.card *
      (4 * (Real.exp 1) ^ 2 * max ((kR : ℝ) ^ 2) ((kL : ℝ) ^ 2) /
        (Fintype.card V : ℝ) ^ 2) ^ (edgeSupport S).card := by
  rcases le_total kL kR with hk | hk
  · rw [max_eq_left (pow_le_pow_left₀ (Nat.cast_nonneg kL) (Nat.cast_le.mpr hk) 2)]
    exact bipartiteCoverProb_sq_le_dense_of_le hk (by omega) S
  · rw [bipartiteCoverProb_comm,
      max_eq_right (pow_le_pow_left₀ (Nat.cast_nonneg kR) (Nat.cast_le.mpr hk) 2)]
    exact bipartiteCoverProb_sq_le_dense_of_le hk (by omega) S

/-- Finite-graph Parseval upper bound grouped by non-isolated support size
`t ∈ Finset.Icc 2 (2 * D)` whenever `2 * max kR kL ≤ Fintype.card V` and `q ∈ (0, 1)`. -/
theorem probNormSq_lowDegreeLikelihoodRatio_plantedBipartite_le_dense
    {V : Type*} [Fintype V] [DecidableEq V] {kR kL : ℕ}
    (h2k : 2 * max kR kL ≤ Fintype.card V) (p : unitInterval) {q : unitInterval}
    (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (D : ℕ) :
    probNormSq (binomialRandomMeasure V q)
        (lowDegreeLikelihoodRatio q (plantedBipartiteMeasure V kR kL p q) D) ≤
      1 + ∑ t ∈ Finset.Icc 2 (2 * D),
        (t : ℝ) ^ 2 * (4 * (Real.exp 1) ^ 2 * max ((kR : ℝ) ^ 2) ((kL : ℝ) ^ 2) /
          (Fintype.card V : ℝ)) ^ t *
        ((t : ℝ) ^ 2 * max 1 (4 * bernoulliChiSq (p : ℝ) (q : ℝ))) ^ (min D (t ^ 2)) := by
  classical
  set n := Fintype.card V
  rw [probNormSq_lowDegreeLikelihoodRatio_plantedBipartiteMeasure (by omega) p hq D]
  refine add_le_add le_rfl ?_
  set chi2 := bernoulliChiSq (p : ℝ) (q : ℝ); set Λ := max (1 : ℝ) (4 * chi2)
  have hchi0 : 0 ≤ chi2 := bernoulliChiSq_nonneg (p : ℝ) hq
  set g := 4 * (Real.exp 1) ^ 2 * max ((kR : ℝ) ^ 2) ((kL : ℝ) ^ 2) / (n : ℝ) ^ 2
  have hg0 : 0 ≤ g := by positivity
  let 𝒜 := (Finset.univ : Finset (Finset (NonDiagPair V))).filter
    (fun S ↦ 1 ≤ S.card ∧ S.card ≤ D)
  let 𝒱 := (Finset.univ : Finset (Finset V)).filter (fun V₀ ↦ 2 ≤ V₀.card ∧ V₀.card ≤ 2 * D)
  have hMapV : ∀ S ∈ 𝒜, edgeSupport S ∈ 𝒱 := fun S hS ↦ by
    rcases (Finset.mem_filter.mp hS).2 with ⟨h1, hD⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      two_le_card_edgeSupport (Finset.card_pos.mp h1),
      (card_edgeSupport_le_two_mul_card S).trans (Nat.mul_le_mul_left 2 hD)⟩
  have hStep1 : ∑ S ∈ 𝒜, chi2 ^ S.card * (bipartiteCoverProb V kR kL S) ^ 2 ≤
      ∑ V₀ ∈ 𝒱, ∑ S ∈ 𝒜.filter (fun S ↦ edgeSupport S = V₀), (4 * chi2) ^ S.card * g ^ V₀.card := by
    rw [← Finset.sum_fiberwise_of_maps_to hMapV]
    refine Finset.sum_le_sum fun V₀ _ ↦ Finset.sum_le_sum fun S hS ↦ ?_
    refine (mul_le_mul_of_nonneg_left (bipartiteCoverProb_sq_le_dense h2k S)
      (pow_nonneg hchi0 S.card)).trans_eq ?_
    rw [(Finset.mem_filter.mp hS).2, ← mul_assoc, ← mul_pow, mul_comm chi2 4]
  have hInner : ∀ V₀ ∈ 𝒱,
      ∑ S ∈ 𝒜.filter (fun S ↦ edgeSupport S = V₀), (4 * chi2) ^ S.card * g ^ V₀.card ≤
        g ^ V₀.card * ((V₀.card : ℝ) ^ 2 *
          ((V₀.card : ℝ) ^ 2 * Λ) ^ (min D (V₀.card ^ 2))) := fun V₀ hV₀ ↦ by
    set t := V₀.card; let M := min D (t ^ 2); let ℱ := 𝒜.filter (fun S ↦ edgeSupport S = V₀)
    have hPWle := (card_pairsWithin_le V₀).trans (Nat.choose_le_pow t 2)
    have hSub : ℱ ⊆ (Finset.Icc 1 M).biUnion (pairsWithin V₀).powersetCard := fun S hS ↦ by
      rcases Finset.mem_filter.mp hS with ⟨hSA, hSuppEq⟩
      rcases (Finset.mem_filter.mp hSA).2 with ⟨h1, hSD⟩
      have hSubPW := subset_pairsWithin_of_edgeSupport_subset hSuppEq.le
      exact Finset.mem_biUnion.mpr ⟨S.card,
        Finset.mem_Icc.mpr ⟨h1, le_min hSD ((Finset.card_le_card hSubPW).trans hPWle)⟩,
        Finset.mem_powersetCard.mpr ⟨hSubPW, rfl⟩⟩
    have htSq1 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by
      have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hV₀).2.1
      nlinarith
    have hTermF : ∀ S ∈ ℱ, (4 * chi2) ^ S.card * g ^ t ≤ Λ ^ M * g ^ t := fun S hS ↦ by
      rcases Finset.mem_biUnion.mp (hSub hS) with ⟨m, hm, hmPow⟩
      rw [(Finset.mem_powersetCard.mp hmPow).2]
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity)
        (le_max_right 1 (4 * chi2)) m).trans
        (pow_le_pow_right₀ (le_max_left 1 (4 * chi2)) (Finset.mem_Icc.mp hm).2)) (pow_nonneg hg0 t)
    have hCardNat : #ℱ ≤ ∑ m ∈ Finset.Icc 1 M, (pairsWithin V₀).card.choose m := by
      simpa only [Finset.card_powersetCard] using
        (Finset.card_le_card hSub).trans Finset.card_biUnion_le
    have hCardF : (#ℱ : ℝ) ≤ (t : ℝ) ^ 2 * ((t : ℝ) ^ 2) ^ M := by
      have hSumM : ∑ m ∈ Finset.Icc 1 M, (((pairsWithin V₀).card.choose m : ℕ) : ℝ) ≤
          ∑ _m ∈ Finset.Icc 1 M, ((t : ℝ) ^ 2) ^ M := Finset.sum_le_sum fun m hm ↦
        ((Nat.cast_le.mpr (Nat.choose_le_choose m hPWle)).trans
          ((choose_le_pow_real (t ^ 2) m).trans_eq (by push_cast; rfl))).trans
          (pow_le_pow_right₀ htSq1 (Finset.mem_Icc.mp hm).2)
      have hIccNat : #(Finset.Icc 1 M) ≤ t ^ 2 := by
        rw [Nat.card_Icc]; have := Nat.min_le_right D (t ^ 2); omega
      refine ((by exact_mod_cast hCardNat : (#ℱ : ℝ) ≤ _).trans hSumM).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hIccNat) (by positivity)
    refine (Finset.sum_le_sum hTermF).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hCardF (by positivity)).trans_eq (by rw [mul_pow]; ring)
  have hMapT : ∀ V₀ ∈ 𝒱, V₀.card ∈ Finset.Icc 2 (2 * D) := fun V₀ hV₀ ↦
    Finset.mem_Icc.mpr (Finset.mem_filter.mp hV₀).2
  refine (hStep1.trans (Finset.sum_le_sum hInner)).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to hMapT]; refine Finset.sum_le_sum fun t ht ↦ ?_
  have hFiltEq : 𝒱.filter (fun V₀ ↦ V₀.card = t) = (Finset.univ : Finset V).powersetCard t := by
    ext V₀; simp only [𝒱, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Finset.mem_Icc.mp ht, h⟩⟩
  rw [Finset.sum_congr rfl fun V₀ hV₀ ↦ by rw [(Finset.mem_filter.mp hV₀).2],
    hFiltEq, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ]
  have hng : (n : ℝ) * g =
      4 * (Real.exp 1) ^ 2 * max ((kR : ℝ) ^ 2) ((kL : ℝ) ^ 2) / (n : ℝ) := by
    simp only [g]; by_cases hn0 : (n : ℝ) = 0 <;> [simp [hn0]; field_simp [hn0]]
  refine (mul_le_mul_of_nonneg_right (choose_le_pow_real n t) (by positivity)).trans_eq ?_
  rw [← hng, mul_pow]; ring

private lemma min_le_mul_sqrt (D t : ℕ) :
    ((min D (t ^ 2) : ℕ) : ℝ) ≤ (t : ℝ) * Real.sqrt (D : ℝ) := by
  have ha0 : (0 : ℝ) ≤ ((min D (t ^ 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  refine (sq_le_sq₀ ha0 (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg D), sq ((min D (t ^ 2) : ℕ) : ℝ)]
  exact mul_le_mul (by exact_mod_cast Nat.min_le_right D (t ^ 2))
    (by exact_mod_cast Nat.min_le_left D (t ^ 2)) ha0 (sq_nonneg _)

private lemma log_le_rpow_div {x θ : ℝ} (hx : 0 < x) (hθ : 0 < θ) :
    Real.log x ≤ x ^ θ / θ := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx θ)
  rw [Real.log_rpow hx] at h1; rw [le_div_iff₀ hθ, mul_comm]; linarith

private lemma eventually_two_mul_max_le_of_isPolyLess {kR kL : ℕ → ℕ}
    (hk : IsPolyLess (fun n ↦ max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2)) (fun n ↦ (n : ℝ))) :
    ∀ᶠ n in Filter.atTop, 2 * max (kR n) (kL n) ≤ n := by
  rcases isPolyLess_iff.mp hk with ⟨δ, hδ, hO⟩
  rcases isBigO_iff'.mp hO with ⟨C₀, hC₀, hBound⟩
  filter_upwards [hBound, Filter.eventually_ge_atTop (Nat.ceil (4 * C₀) + 1)] with n hn hnLarge
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnR0 : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hn
  have hNorm : max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2) ≤ C₀ * (n : ℝ) :=
    hn.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hnR0.le
      (Real.rpow_le_one_of_one_le_of_nonpos hnR1 (by linarith))) hC₀.le)
  have h4C₀ : 4 * C₀ ≤ (n : ℝ) := (Nat.le_ceil (4 * C₀)).trans
    (by exact_mod_cast (by omega : Nat.ceil (4 * C₀) ≤ n))
  have hMaxSq : ((max (kR n) (kL n) : ℕ) : ℝ) ^ 2 ≤ C₀ * (n : ℝ) := by
    rcases le_total (kR n) (kL n) with hle | hle <;>
      [rw [max_eq_right hle]; rw [max_eq_left hle]] <;>
      [exact (le_max_right _ _).trans hNorm; exact (le_max_left _ _).trans hNorm]
  have hSqLe : ((2 * max (kR n) (kL n) : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow]; nlinarith
  exact_mod_cast (sq_le_sq₀ (Nat.cast_nonneg _) hnR0.le).mp hSqLe

/-- General dense-regime low-degree hardness for degree schedules
`D(n) ≤ C * (log n) ^ (1 + ε)` with `ε < 1` and bounded single-edge `bernoulliChiSq`. -/
theorem lowDegreeHard_plantedBipartite_dense_of_chiSq_isBigO
    {p q : ℕ → unitInterval} {kR kL D : ℕ → ℕ}
    (hq : ∀ᶠ n in Filter.atTop, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hChi : (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ)) =O[Filter.atTop] (fun _ ↦ (1 : ℝ)))
    (hk : IsPolyLess (fun n ↦ max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2)) (fun n ↦ (n : ℝ)))
    {ε C : ℝ} (hε : ε < 1) (hC : 0 < C)
    (hD : ∀ᶠ n in Filter.atTop, (D n : ℝ) ≤ C * (Real.log (n : ℝ)) ^ (1 + ε)) :
    IsLowDegreeHard q (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D := by
  have h2kEv := eventually_two_mul_max_le_of_isPolyLess hk
  rcases isPolyLess_iff.mp hk with ⟨δ₀, hδ₀, hkO⟩
  rcases isBigO_iff'.mp hkO with ⟨C₀, _, hkBound⟩
  rcases isBigO_iff'.mp hChi with ⟨Cχ, _, hChiBound⟩
  set Λ₀ : ℝ := max 1 (4 * Cχ); have hΛ₀1 : 1 ≤ Λ₀ := le_max_left 1 (4 * Cχ)
  set K₁ : ℝ := 4 * (Real.exp 1) ^ 2 * C₀; set C₁ : ℝ := max 1 C
  set θ : ℝ := (1 - ε) / 16; have hθpos : 0 < θ := by positivity
  set K₂ : ℝ := Real.sqrt C * ((4 * Λ₀ * C₁ ^ 2) ^ θ / θ)
  have hLogAtTop : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [isLowDegreeHard_iff]; refine ⟨2, ?_⟩
  filter_upwards [hq, h2kEv, hkBound, hChiBound, hD, hLogAtTop.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (by positivity : 0 < (1 - ε) / 4)).comp
      hLogAtTop).eventually_ge_atTop (4 * K₂ / δ₀),
    ((tendsto_rpow_atTop (by positivity : 0 < δ₀ / 4)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop K₁,
    Filter.eventually_ge_atTop 3] with n hqn h2kn hkn hchin hDn hlog1 hlogPow hnK₁ hn3
  dsimp only [Function.comp_def] at hlogPow hnK₁
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hParseval := probNormSq_lowDegreeLikelihoodRatio_plantedBipartite_le_dense
    (V := Fin n) (by simpa using h2kn) (p n) hqn (D n)
  rw [Fintype.card_fin] at hParseval
  suffices hTail : ∑ t ∈ Finset.Icc 2 (2 * D n),
      (t : ℝ) ^ 2 * (4 * (Real.exp 1) ^ 2 * max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2) / (n : ℝ)) ^ t *
        ((t : ℝ) ^ 2 * max 1 (4 * bernoulliChiSq (p n : ℝ) (q n : ℝ))) ^ (min (D n) (t ^ 2)) ≤ 1 by
    rw [probNorm_def]; exact Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩
  rcases Nat.eq_zero_or_pos (D n) with hD0 | hDpos
  · simp [hD0]
  · set u : ℝ := Real.log (n : ℝ); have huPos : 0 < u := lt_of_lt_of_le zero_lt_one hlog1
    have hΛle : max 1 (4 * bernoulliChiSq (p n : ℝ) (q n : ℝ)) ≤ Λ₀ := by
      rw [Real.norm_of_nonneg (bernoulliChiSq_nonneg (p n : ℝ) hqn), norm_one, mul_one] at hchin
      exact max_le_max le_rfl (by linarith)
    have hBaseK : 4 * (Real.exp 1) ^ 2 * max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2) / (n : ℝ) ≤
        K₁ * (n : ℝ) ^ (-δ₀) := by
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hkn
      rw [div_le_iff₀ hn0]
      exact (mul_le_mul_of_nonneg_left hkn (by positivity)).trans_eq (by simp only [K₁]; ring)
    have hDu2 : (D n : ℝ) ≤ C₁ * u ^ 2 := by
      have hpow2 := Real.rpow_le_rpow_of_exponent_le hlog1 (show 1 + ε ≤ (2 : ℝ) by linarith)
      rw [Real.rpow_two] at hpow2
      exact hDn.trans (mul_le_mul (le_max_right 1 C) hpow2 (by positivity)
        (zero_le_one.trans (le_max_left 1 C)))
    set A : ℝ := 4 * Λ₀ * (D n : ℝ) ^ 2
    have hD1 : (1 : ℝ) ≤ (D n : ℝ) := by exact_mod_cast hDpos
    have hA4 : 4 ≤ A := by simp only [A]; nlinarith
    have hApos : 0 < A := by positivity
    have hExpBound : Real.sqrt (D n : ℝ) * Real.log A ≤ (δ₀ / 4) * u := by
      have hSqrtD : Real.sqrt (D n : ℝ) ≤ Real.sqrt C * u ^ ((1 + ε) / 2) :=
        (Real.sqrt_le_sqrt hDn).trans_eq <| by
          rw [Real.sqrt_mul hC.le, Real.sqrt_eq_rpow (u ^ (1 + ε)), ← Real.rpow_mul huPos.le]
          congr 2; ring
      have hAle : A ≤ (4 * Λ₀ * C₁ ^ 2) * u ^ 4 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hDu2 2)
          (by positivity)).trans_eq (by ring)
      have hLogA : Real.log A ≤ ((4 * Λ₀ * C₁ ^ 2) ^ θ / θ) * u ^ ((1 - ε) / 4) := by
        refine (log_le_rpow_div hApos hθpos).trans ((div_le_div_of_nonneg_right
          (Real.rpow_le_rpow hApos.le hAle hθpos.le) hθpos.le).trans_eq ?_)
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast u 4,
          ← Real.rpow_mul huPos.le,
          show ((4 : ℕ) : ℝ) * θ = (1 - ε) / 4 by push_cast; simp only [θ]; ring]
        ring
      have hK₂le : K₂ ≤ (δ₀ / 4) * u ^ ((1 - ε) / 4) := by
        have hMul := mul_le_mul_of_nonneg_left hlogPow hδ₀.le
        rw [mul_div_cancel₀ _ hδ₀.ne'] at hMul; linarith
      refine (mul_le_mul hSqrtD hLogA (Real.log_nonneg (by linarith)) (by positivity)).trans ?_
      rw [show Real.sqrt C * u ^ ((1 + ε) / 2) * ((4 * Λ₀ * C₁ ^ 2) ^ θ / θ * u ^ ((1 - ε) / 4)) =
        K₂ * u ^ ((1 + ε) / 2 + (1 - ε) / 4) by simp only [K₂]; rw [Real.rpow_add huPos]; ring]
      refine (mul_le_mul_of_nonneg_right hK₂le (by positivity)).trans_eq ?_
      rw [mul_assoc, ← Real.rpow_add huPos,
        show (1 - ε) / 4 + ((1 + ε) / 2 + (1 - ε) / 4) = 1 by ring, Real.rpow_one]
    set r : ℝ := K₁ * (n : ℝ) ^ (-δ₀) * Real.exp (Real.sqrt (D n : ℝ) * Real.log A)
    have hrLe : r ≤ (n : ℝ) ^ (-δ₀ / 2) := by
      have hExpLe : Real.exp (Real.sqrt (D n : ℝ) * Real.log A) ≤ (n : ℝ) ^ (δ₀ / 4) := by
        rw [Real.rpow_def_of_pos hn0, mul_comm (Real.log (n : ℝ))]
        exact Real.exp_le_exp.mpr hExpBound
      refine (mul_le_mul (mul_le_mul_of_nonneg_right hnK₁ (by positivity)) hExpLe
        (by positivity) (by positivity)).trans_eq ?_
      rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; congr 1; ring
    have hrLe1 : (n : ℝ) ^ (-δ₀ / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have hTerm : ∀ t ∈ Finset.Icc 2 (2 * D n),
        (t : ℝ) ^ 2 *
          (4 * (Real.exp 1) ^ 2 * max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2) / (n : ℝ)) ^ t *
          ((t : ℝ) ^ 2 * max 1 (4 * bernoulliChiSq (p n : ℝ) (q n : ℝ))) ^
            (min (D n) (t ^ 2)) ≤ 4 * (D n : ℝ) ^ 2 * (n : ℝ) ^ (-δ₀) := fun t ht ↦ by
      rcases Finset.mem_Icc.mp ht with ⟨ht2, ht2D⟩
      have htSqLe : (t : ℝ) ^ 2 ≤ 4 * (D n : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg t)
          (by exact_mod_cast ht2D : (t : ℝ) ≤ 2 * (D n : ℝ)) 2
        linarith
      have hFactor2 :
          ((t : ℝ) ^ 2 * max 1 (4 * bernoulliChiSq (p n : ℝ) (q n : ℝ))) ^ (min (D n) (t ^ 2)) ≤
          (Real.exp (Real.sqrt (D n : ℝ) * Real.log A)) ^ t := by
        have htΛ : (t : ℝ) ^ 2 * max 1 (4 * bernoulliChiSq (p n : ℝ) (q n : ℝ)) ≤ A :=
          (mul_le_mul htSqLe hΛle (by positivity) (by positivity)).trans_eq (by simp only [A]; ring)
        refine (pow_le_pow_left₀ (by positivity) htΛ _).trans ?_
        rw [← Real.rpow_natCast A]
        refine (Real.rpow_le_rpow_of_exponent_le (by linarith)
          (min_le_mul_sqrt (D n) t)).trans_eq ?_
        rw [Real.rpow_def_of_pos hApos, ← Real.exp_nat_mul]; congr 1; ring
      have hrPow : r ^ t ≤ (n : ℝ) ^ (-δ₀) := by
        refine ((pow_le_pow_left₀ (by positivity) hrLe t).trans
          (pow_le_pow_of_le_one (by positivity) hrLe1 ht2)).trans_eq ?_
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-δ₀ / 2)) 2, ← Real.rpow_mul hn0.le]; congr 1; norm_num
      refine (mul_le_mul (mul_le_mul htSqLe (pow_le_pow_left₀ (by positivity) hBaseK t)
        (by positivity) (by positivity)) hFactor2 (by positivity) (by positivity)).trans ?_
      rw [show 4 * (D n : ℝ) ^ 2 * (K₁ * (n : ℝ) ^ (-δ₀)) ^ t *
        Real.exp (Real.sqrt (D n : ℝ) * Real.log A) ^ t = 4 * (D n : ℝ) ^ 2 * r ^ t by
        simp only [r]; rw [mul_pow]; ring]
      exact mul_le_mul_of_nonneg_left hrPow (by positivity)
    have hAleN : A ≤ (n : ℝ) ^ (δ₀ / 4) := by
      have hSqrt1 : 1 ≤ Real.sqrt (D n : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hD1
      rw [← Real.exp_log hApos, Real.rpow_def_of_pos hn0, mul_comm (Real.log (n : ℝ))]
      exact Real.exp_le_exp.mpr <| (by nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ A)] :
        Real.log A ≤ Real.sqrt (D n : ℝ) * Real.log A).trans hExpBound
    have h8D3Le1 : 8 * (D n : ℝ) ^ 3 * (n : ℝ) ^ (-δ₀) ≤ 1 := by
      have hA2leN : A ^ 2 ≤ (n : ℝ) ^ δ₀ := (pow_le_pow_left₀ hApos.le hAleN 2).trans <| by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn0.le]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have h8D3leA2 : 8 * (D n : ℝ) ^ 3 ≤ A ^ 2 := by
        have hD34 : (D n : ℝ) ^ 3 ≤ (D n : ℝ) ^ 4 := pow_le_pow_right₀ hD1 (by omega)
        have hΛ₀sq : 1 ≤ Λ₀ ^ 2 := by nlinarith [hΛ₀1]
        rw [show A ^ 2 = 16 * Λ₀ ^ 2 * (D n : ℝ) ^ 4 by simp only [A]; ring]
        nlinarith [show (0 : ℝ) ≤ (D n : ℝ) ^ 4 by positivity]
      refine (mul_le_mul_of_nonneg_right (h8D3leA2.trans hA2leN) (by positivity)).trans_eq ?_
      rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
    have hCardNat : #(Finset.Icc 2 (2 * D n)) ≤ 2 * D n := by rw [Nat.card_Icc]; omega
    refine (Finset.sum_le_sum hTerm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hCardNat) (by positivity)).trans
      ((by ring : (2 * (D n : ℝ)) * (4 * (D n : ℝ) ^ 2 * (n : ℝ) ^ (-δ₀)) =
        8 * (D n : ℝ) ^ 3 * (n : ℝ) ^ (-δ₀)).le.trans h8D3Le1)

private lemma bernoulliChiSq_isBigO_one_of_Icc {p q : ℕ → unitInterval} {q₀ c : ℝ}
    (hq₀ : 0 < q₀) (hc : c < 1)
    (hq : ∀ᶠ n : ℕ in Filter.atTop, q₀ ≤ (q n : ℝ) ∧ (q n : ℝ) ≤ c) :
    (∀ᶠ n in Filter.atTop, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧
      (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ)) =O[Filter.atTop] (fun _ ↦ (1 : ℝ)) := by
  have hqIoo : ∀ᶠ n in Filter.atTop, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    hq.mono fun _ hn ↦ ⟨hq₀.trans_le hn.1, hn.2.trans_lt hc⟩
  refine ⟨hqIoo, IsBigO.of_bound (1 / (q₀ * (1 - c))) ?_⟩
  have h1c : 0 < 1 - c := sub_pos.mpr hc
  filter_upwards [hq, hqIoo] with n hn hqn
  rw [Real.norm_of_nonneg (bernoulliChiSq_nonneg (p n : ℝ) hqn), norm_one, mul_one,
    bernoulliChiSq_def]
  exact div_le_div₀ zero_le_one
    (by nlinarith [(p n).2.1, (p n).2.2, (q n).2.1, (q n).2.2]) (mul_pos hq₀ h1c)
    (mul_le_mul hn.1 (by linarith [hn.2]) h1c.le (hq₀.trans_le hn.1).le)

/-- **Dense-regime polylogarithmic low-degree upper bound**: when `0 < q₀ ≤ q(n) ≤ c < 1`
eventually and `max(kR(n)², kL(n)²) ≪ n`, the low-degree likelihood ratio norm remains bounded
for every polylogarithmic degree schedule `D(n) ≤ C * (log n) ^ (1 + ε)` with `ε ∈ (0, 1)`. -/
theorem theorem_gap_dense_upper_polylog {p q : ℕ → unitInterval} {kR kL D : ℕ → ℕ}
    {q₀ c : ℝ} (hq₀ : 0 < q₀) (hc : c < 1)
    (hq : ∀ᶠ n in Filter.atTop, q₀ ≤ (q n : ℝ) ∧ (q n : ℝ) ≤ c)
    (hk : IsPolyLess (fun n ↦ max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2)) (fun n ↦ (n : ℝ)))
    {ε C : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hC : 0 < C)
    (hD : ∀ᶠ n in Filter.atTop, (D n : ℝ) ≤ C * (Real.log (n : ℝ)) ^ (1 + ε)) :
    IsLowDegreeHard q (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D := by
  rcases bernoulliChiSq_isBigO_one_of_Icc (p := p) hq₀ hc hq with ⟨hqIoo, hChi⟩
  exact lowDegreeHard_plantedBipartite_dense_of_chiSq_isBigO hqIoo hChi hk hε.2 hC hD

/-- **Dense-regime logarithmic low-degree upper bound**: when `0 < q₀ ≤ q(n) ≤ c < 1`
eventually and `max(kR(n)², kL(n)²) ≪ n`, the low-degree likelihood ratio norm remains bounded
for every logarithmic degree schedule `D(n) ≤ C * log n` with `C > 0`. -/
theorem theorem_gap_dense_upper {p q : ℕ → unitInterval} {kR kL D : ℕ → ℕ}
    {q₀ c : ℝ} (hq₀ : 0 < q₀) (hc : c < 1)
    (hq : ∀ᶠ n in Filter.atTop, q₀ ≤ (q n : ℝ) ∧ (q n : ℝ) ≤ c)
    (hk : IsPolyLess (fun n ↦ max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2)) (fun n ↦ (n : ℝ)))
    {C : ℝ} (hC : 0 < C) (hD : ∀ᶠ n in Filter.atTop, (D n : ℝ) ≤ C * Real.log (n : ℝ)) :
    IsLowDegreeHard q (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D := by
  rcases bernoulliChiSq_isBigO_one_of_Icc (p := p) hq₀ hc hq with ⟨hqIoo, hChi⟩
  refine lowDegreeHard_plantedBipartite_dense_of_chiSq_isBigO hqIoo hChi hk (ε := 0)
    zero_lt_one hC (hD.mono fun _ hnD ↦ by simpa [add_zero, Real.rpow_one] using hnD)

/-! ### 2. Sparse-Regime and Log-Density Low-Degree Upper Bounds -/

private lemma sum_pow_range_le_two {β : ℝ} (hβ0 : 0 ≤ β) (hβHalf : β ≤ 1 / 2) (k : ℕ) :
    ∑ i ∈ Finset.range k, β ^ i ≤ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ', pow_zero, show ∑ i ∈ Finset.range k, β ^ (i + 1) =
      β * ∑ i ∈ Finset.range k, β ^ i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ pow_succ' β i]
    nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range k) ↦ pow_nonneg hβ0 i]

private lemma sum_pow_Icc_le_two_mul {β : ℝ} (hβ0 : 0 ≤ β) (hβHalf : β ≤ 1 / 2) (a b : ℕ) :
    ∑ m ∈ Finset.Icc a b, β ^ m ≤ 2 * β ^ a := by
  by_cases hab : a ≤ b
  · have hEq : ∑ m ∈ Finset.Icc a b, β ^ m = β ^ a * ∑ i ∈ Finset.range (b + 1 - a), β ^ i := by
      rw [Finset.mul_sum]; refine Finset.sum_bij (fun m _ ↦ m - a)
        (fun m hm ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hm).2; omega))
        (fun m₁ hm₁ m₂ hm₂ _ ↦ by
          have := (Finset.mem_Icc.mp hm₁).1; have := (Finset.mem_Icc.mp hm₂).1; omega)
        (fun i hi ↦ ⟨a + i, Finset.mem_Icc.mpr
          ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, by omega⟩)
        (fun m hm ↦ by rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hm).1])
    rw [hEq, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (sum_pow_range_le_two hβ0 hβHalf _) (pow_nonneg hβ0 a)
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]; positivity

/-- Finite-graph sparse Parseval upper bound summing over bipartition part sizes
`(ℓ₁, ℓ₂) ∈ Finset.Icc 1 D ×ˢ Finset.Icc 1 D` whenever `2 * max kR kL ≤ Fintype.card V` and
`2 * D² * bernoulliChiSq p q ≤ 1 / 2`. -/
theorem probNormSq_lowDegreeLikelihoodRatio_plantedBipartite_le_sparse
    {V : Type*} [Fintype V] [DecidableEq V] {kR kL : ℕ}
    (h2k : 2 * max kR kL ≤ Fintype.card V) (p : unitInterval) {q : unitInterval}
    (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {D : ℕ}
    (hβ : 2 * (D : ℝ) ^ 2 * bernoulliChiSq (p : ℝ) (q : ℝ) ≤ 1 / 2) :
    probNormSq (binomialRandomMeasure V q)
        (lowDegreeLikelihoodRatio q (plantedBipartiteMeasure V kR kL p q) D) ≤
      1 + 2 * ∑ l ∈ Finset.Icc 1 D ×ˢ Finset.Icc 1 D,
        ((Real.exp 1) ^ 2 * (kR : ℝ) ^ 2 / (Fintype.card V : ℝ)) ^ l.1 *
          (4 * (Real.exp 1) ^ 2 * (kL : ℝ) ^ 2 / (Fintype.card V : ℝ)) ^ l.2 *
          (2 * (D : ℝ) ^ 2 * bernoulliChiSq (p : ℝ) (q : ℝ)) ^ (max l.1 l.2) := by
  classical
  set n := Fintype.card V; have hsum : kR + kL ≤ n := by omega
  rw [probNormSq_lowDegreeLikelihoodRatio_plantedBipartite_bipartite hsum p hq D]
  refine add_le_add le_rfl ?_
  set chi2 := bernoulliChiSq (p : ℝ) (q : ℝ); have hchi0 : 0 ≤ chi2 := bernoulliChiSq_nonneg _ hq
  set β := 2 * (D : ℝ) ^ 2 * chi2; have hβ0 : 0 ≤ β := by positivity
  set g₁ := (Real.exp 1) ^ 2 * (kR : ℝ) ^ 2 / (n : ℝ) ^ 2
  set g₂ := 4 * (Real.exp 1) ^ 2 * (kL : ℝ) ^ 2 / (n : ℝ) ^ 2
  let ℬ := (Finset.univ : Finset (Finset (NonDiagPair V))).filter
    (fun S ↦ 1 ≤ S.card ∧ S.card ≤ D ∧ (compatibleBipartitions S).Nonempty)
  have hCS : ∑ S ∈ ℬ, chi2 ^ S.card * (bipartiteCoverProb V kR kL S) ^ 2 ≤
      ∑ S ∈ ℬ, ∑ bp ∈ compatibleBipartitions S,
        (2 * chi2) ^ S.card * (g₁ ^ bp.1.card * g₂ ^ bp.2.card) := Finset.sum_le_sum fun S _ ↦ by
    refine (mul_le_mul_of_nonneg_left (bipartiteCoverProb_sq_le (V := V) hsum S)
      (pow_nonneg hchi0 S.card)).trans ?_
    rw [← mul_assoc, ← mul_pow, mul_comm chi2 2, Finset.mul_sum]
    exact Finset.sum_le_sum fun bp _ ↦ mul_le_mul_of_nonneg_left
      (bipartite_choose_div_sq_le hsum (by omega)) (by positivity)
  let T := (Finset.Icc 1 D ×ˢ Finset.Icc 1 D).sigma fun l ↦
    (bipartiteConfigs V l.1 l.2).sigma fun bp ↦
      (Finset.Icc (max l.1 l.2) D).sigma fun m ↦ (pairsBetween bp.1 bp.2).powersetCard m
  let Φ : (S : Finset (NonDiagPair V)) × (Finset V × Finset V) →
      (l : ℕ × ℕ) × (bp : Finset V × Finset V) × (m : ℕ) × Finset (NonDiagPair V) :=
    fun x ↦ ⟨(x.2.1.card, x.2.2.card), ⟨x.2, ⟨x.1.card, x.1⟩⟩⟩
  have hΦInj : Function.Injective Φ := fun ⟨_, _⟩ ⟨_, _⟩ hEq ↦ by
    rcases Sigma.mk.inj_iff.mp hEq with ⟨_, h2⟩
    rcases Sigma.mk.inj_iff.mp (eq_of_heq h2) with ⟨rfl, h3⟩
    rcases Sigma.mk.inj_iff.mp (eq_of_heq h3) with ⟨_, h4⟩; exact Sigma.ext (eq_of_heq h4) HEq.rfl
  have hΦMem : (ℬ.sigma compatibleBipartitions).image Φ ⊆ T := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨⟨S, bp⟩, hx, rfl⟩
    rcases Finset.mem_sigma.mp hx with ⟨hSB, hbp⟩
    rcases (Finset.mem_filter.mp hSB).2 with ⟨h1, hSD, _⟩
    have hP := card_parts_of_mem_compatibleBipartitions hbp
    rcases hP.1 (Finset.card_pos.mp h1) with ⟨hp1Pos, hp2Pos⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp1Pos, hP.2.1.trans hSD⟩,
       Finset.mem_Icc.mpr ⟨hp2Pos, hP.2.2.trans hSD⟩⟩,
      Finset.mem_sigma.mpr ⟨mem_bipartiteConfigs_iff.mpr
        ⟨rfl, rfl, (mem_compatibleBipartitions_iff.mp hbp).1⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨max_le hP.2.1 hP.2.2, hSD⟩,
        Finset.mem_powersetCard.mpr ⟨subset_pairsBetween_of_mem_compatibleBipartitions hbp, rfl⟩⟩⟩⟩
  have hInter : ∑ S ∈ ℬ, ∑ bp ∈ compatibleBipartitions S,
        (2 * chi2) ^ S.card * (g₁ ^ bp.1.card * g₂ ^ bp.2.card) ≤
      ∑ l ∈ Finset.Icc 1 D ×ˢ Finset.Icc 1 D, ∑ bp ∈ bipartiteConfigs V l.1 l.2,
        ∑ m ∈ Finset.Icc (max l.1 l.2) D, ∑ _S ∈ (pairsBetween bp.1 bp.2).powersetCard m,
          (2 * chi2) ^ m * (g₁ ^ l.1 * g₂ ^ l.2) := by
    rw [← Finset.sum_sigma (s := ℬ) (t := compatibleBipartitions)
      (f := fun x ↦ (2 * chi2) ^ x.1.card * (g₁ ^ x.2.1.card * g₂ ^ x.2.2.card))]
    let F : (l : ℕ × ℕ) × (bp : Finset V × Finset V) × (m : ℕ) × Finset (NonDiagPair V) → ℝ :=
      fun y ↦ (2 * chi2) ^ y.2.2.1 * (g₁ ^ y.1.1 * g₂ ^ y.1.2)
    refine ((Finset.sum_image (f := F) fun _ _ _ _ h ↦ hΦInj h).symm.le.trans
      (Finset.sum_le_sum_of_subset_of_nonneg hΦMem fun _ _ _ ↦ by positivity)).trans_eq ?_
    simp only [T, F, Finset.sum_sigma]
  refine hCS.trans (hInter.trans ?_); rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l hl ↦ ?_
  rcases Finset.mem_product.mp hl with ⟨hl1, hl2⟩
  have hInnerBP : ∀ bp ∈ bipartiteConfigs V l.1 l.2,
      ∑ m ∈ Finset.Icc (max l.1 l.2) D, ∑ _S ∈ (pairsBetween bp.1 bp.2).powersetCard m,
        (2 * chi2) ^ m * (g₁ ^ l.1 * g₂ ^ l.2) ≤
      2 * (g₁ ^ l.1 * g₂ ^ l.2) * β ^ (max l.1 l.2) := fun bp hbp ↦ by
    rcases mem_bipartiteConfigs_iff.mp hbp with ⟨hc1, hc2, _⟩
    have hPBle : (pairsBetween bp.1 bp.2).card ≤ D ^ 2 :=
      (card_pairsBetween_le bp.1 bp.2).trans <| by
        rw [hc1, hc2, sq]; exact Nat.mul_le_mul (Finset.mem_Icc.mp hl1).2 (Finset.mem_Icc.mp hl2).2
    have hInnerM : ∀ m ∈ Finset.Icc (max l.1 l.2) D,
        ∑ _S ∈ (pairsBetween bp.1 bp.2).powersetCard m, (2 * chi2) ^ m * (g₁ ^ l.1 * g₂ ^ l.2) ≤
          (g₁ ^ l.1 * g₂ ^ l.2) * β ^ m := fun m _ ↦ by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
      have hCh : (((pairsBetween bp.1 bp.2).card.choose m : ℕ) : ℝ) ≤ ((D : ℝ) ^ 2) ^ m :=
        (Nat.cast_le.mpr (Nat.choose_le_choose m hPBle)).trans
          ((choose_le_pow_real (D ^ 2) m).trans_eq (by push_cast; rfl))
      have hEqβ : ((D : ℝ) ^ 2) ^ m * (2 * chi2) ^ m = β ^ m := by
        rw [← mul_pow]; simp only [β]; congr 1; ring
      refine (by ring : (((pairsBetween bp.1 bp.2).card.choose m : ℕ) : ℝ) *
        ((2 * chi2) ^ m * (g₁ ^ l.1 * g₂ ^ l.2)) =
        (g₁ ^ l.1 * g₂ ^ l.2) * ((((pairsBetween bp.1 bp.2).card.choose m : ℕ) : ℝ) *
          (2 * chi2) ^ m)).le.trans ?_
      rw [← hEqβ]; exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hCh (by positivity)) (by positivity)
    refine (Finset.sum_le_sum hInnerM).trans ?_; rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_pow_Icc_le_two_mul hβ0 hβ _ _) (by positivity)).trans_eq
      (by ring)
  have hCardCfg : (#(bipartiteConfigs V l.1 l.2) : ℝ) ≤ (n : ℝ) ^ l.1 * (n : ℝ) ^ l.2 := by
    rw [card_bipartiteConfigs]; push_cast
    exact mul_le_mul (choose_le_pow_real n l.1)
      ((Nat.cast_le.mpr (Nat.choose_le_choose l.2 (Nat.sub_le n l.1))).trans
        (choose_le_pow_real n l.2)) (by positivity) (by positivity)
  have hng1 : (n : ℝ) * g₁ = (Real.exp 1) ^ 2 * (kR : ℝ) ^ 2 / (n : ℝ) := by
    simp only [g₁]; by_cases hn0 : (n : ℝ) = 0 <;> [simp [hn0]; field_simp [hn0]]
  have hng2 : (n : ℝ) * g₂ = 4 * (Real.exp 1) ^ 2 * (kL : ℝ) ^ 2 / (n : ℝ) := by
    simp only [g₂]; by_cases hn0 : (n : ℝ) = 0 <;> [simp [hn0]; field_simp [hn0]]
  refine (Finset.sum_le_sum hInnerBP).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hCardCfg (by positivity)).trans_eq ?_
  rw [← hng1, ← hng2, mul_pow, mul_pow]; ring

private lemma term_sparse_le_of_le {a₁ a₂ β r : ℝ} {ℓ₁ ℓ₂ : ℕ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hβ : 0 ≤ β) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hProd : a₁ * a₂ * β ≤ r) (h1 : a₁ * β ≤ r)
    (hℓ1 : 1 ≤ ℓ₁) (hle : ℓ₂ ≤ ℓ₁) : a₁ ^ ℓ₁ * a₂ ^ ℓ₂ * β ^ ℓ₁ ≤ r := by
  have hrPow : r ^ ℓ₁ ≤ r := (pow_le_pow_of_le_one hr0 hr1 hℓ1).trans_eq (pow_one r)
  rcases le_total a₂ 1 with ha₂1 | ha₂1
  · refine ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_one₀ ha₂ ha₂1)
      (pow_nonneg ha₁ ℓ₁)) (pow_nonneg hβ ℓ₁)).trans_eq (by rw [mul_one, ← mul_pow])).trans ?_
    exact (pow_le_pow_left₀ (by positivity) h1 ℓ₁).trans hrPow
  · refine ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha₂1 hle)
      (pow_nonneg ha₁ ℓ₁)) (pow_nonneg hβ ℓ₁)).trans_eq (by rw [← mul_pow, ← mul_pow])).trans ?_
    exact (pow_le_pow_left₀ (by positivity) hProd ℓ₁).trans hrPow

private lemma sum_sparse_W1_W2_W3_le {a₁ a₂ β r : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hβ : 0 ≤ β) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hProd : a₁ * a₂ * β ≤ r) (h1 : a₁ * β ≤ r) (h2 : a₂ * β ≤ r) (D : ℕ) :
    ∑ l ∈ Finset.Icc 1 D ×ˢ Finset.Icc 1 D,
        a₁ ^ l.1 * a₂ ^ l.2 * β ^ (max l.1 l.2) ≤ (D : ℝ) ^ 2 * r := by
  have hPointwise : ∀ l ∈ Finset.Icc 1 D ×ˢ Finset.Icc 1 D,
      a₁ ^ l.1 * a₂ ^ l.2 * β ^ (max l.1 l.2) ≤ r := fun ⟨ℓ₁, ℓ₂⟩ hl ↦ by
    rcases Finset.mem_product.mp hl with ⟨hℓ1, hℓ2⟩
    rcases le_total ℓ₂ ℓ₁ with hle | hle
    · rw [max_eq_left hle]
      exact term_sparse_le_of_le ha₁ ha₂ hβ hr0 hr1 hProd h1 (Finset.mem_Icc.mp hℓ1).1 hle
    · rw [max_eq_right hle, mul_comm (a₁ ^ ℓ₁) (a₂ ^ ℓ₂)]
      exact term_sparse_le_of_le ha₂ ha₁ hβ hr0 hr1 (by linarith [mul_comm a₁ a₂]) h2
        (Finset.mem_Icc.mp hℓ2).1 hle
  have hCardNat : #(Finset.Icc 1 D ×ˢ Finset.Icc 1 D) ≤ D ^ 2 := by
    rw [Finset.card_product, Nat.card_Icc, sq]; exact Nat.mul_le_mul (by omega) (by omega)
  refine (Finset.sum_le_sum hPointwise).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCardNat) hr0

private lemma mul_div_le_of_le_div {x c A B : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (hB : 0 < B)
    (h : x ≤ c * (B / A)) : x * (A / B) ≤ c := by
  rcases eq_or_lt_of_le hA with rfl | hApos
  · simpa using hc
  · rw [mul_div_assoc', div_le_iff₀ hB]
    simpa [mul_assoc, div_mul_cancel₀ B hApos.ne'] using mul_le_mul_of_nonneg_right h hApos.le

/-- **Master low-degree upper bound under polynomial `bernoulliChiSq` decay**: whenever
`bernoulliChiSq (p n) (q n) = O(n^{-γ})` for some `γ > 0`,
`bernoulliChiSq (p n) (q n) ≪ min (n² / (kR² kL²)) (n / max(kR², kL²))`, and `D(n) = n^{o(1)}`,
the planted bipartite detection problem satisfies `IsLowDegreeHard`. -/
theorem lowDegreeHard_plantedBipartite_of_chiSq_polyLess
    {p q : ℕ → unitInterval} {kR kL D : ℕ → ℕ}
    (hq : ∀ᶠ n in Filter.atTop, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hk : ∀ᶠ n in Filter.atTop, 2 * max (kR n) (kL n) ≤ n)
    (hChiDecay : ∃ γ > (0 : ℝ),
      (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ)) =O[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-γ)))
    (hChi : IsPolyLess (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ))
      (fun n ↦ min ((n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2))
        ((n : ℝ) / max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2))))
    (hD : IsSubpolySeq (fun n ↦ (D n : ℝ))) :
    IsLowDegreeHard q (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D := by
  rcases hChiDecay with ⟨γ, hγ, hDecayO⟩
  have hD2 : IsSubpolySeq (fun n ↦ (D n : ℝ) ^ 2) := by simpa only [sq] using hD.mul hD
  have hD4 : IsSubpolySeq (fun n ↦ (D n : ℝ) ^ 4) := by
    rw [isSubpolySeq_iff]; intro ε hε
    exact (isSubpolySeq_iff.mp (hD2.mul hD2) ε hε).congr'
      (Filter.Eventually.of_forall fun _ ↦ by ring) (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hβLittleO : (fun n ↦ (D n : ℝ) ^ 2 * bernoulliChiSq (p n : ℝ) (q n : ℝ)) =o[Filter.atTop]
      (fun n ↦ (n : ℝ) ^ (-γ / 2)) := by
    refine ((isSubpolySeq_iff.mp hD2 (γ / 2) (half_pos hγ)).mul_isBigO hDecayO).congr'
      (Filter.Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    rw [← Real.rpow_add (by exact_mod_cast hn1 : (0 : ℝ) < (n : ℝ))]; congr 1; ring
  have hβEv : ∀ᶠ n in Filter.atTop,
      2 * (D n : ℝ) ^ 2 * bernoulliChiSq (p n : ℝ) (q n : ℝ) ≤ 1 / 2 := by
    filter_upwards [hq, hβLittleO.bound (c := 1 / 4) (by norm_num),
      Filter.eventually_ge_atTop 1] with n hqn hnB hn1
    have hchi0 := bernoulliChiSq_nonneg (p n : ℝ) hqn
    have hrpowLe1 := Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast hn1 : (1 : ℝ) ≤ (n : ℝ)) (by linarith : -γ / 2 ≤ 0)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hnB; nlinarith
  rcases isPolyLess_iff.mp (hChi.mul_isSubpolySeq hD4) with ⟨ε₀, hε₀, hD4O⟩
  rcases isBigO_iff'.mp hD4O with ⟨C₀, hC₀, hD4Bound⟩
  set K : ℝ := 8 * (Real.exp 1) ^ 4 * C₀
  rw [isLowDegreeHard_iff]; refine ⟨2, ?_⟩
  filter_upwards [hq, hk, hβEv, hD4Bound,
    ((tendsto_rpow_atTop hε₀).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * K),
    Filter.eventually_ge_atTop 1] with n hqn h2kn hβn hD4n hn2K hn1
  dsimp only [Function.comp_def] at hn2K; have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hSparse := probNormSq_lowDegreeLikelihoodRatio_plantedBipartite_le_sparse
    (V := Fin n) (by simpa using h2kn) (p n) hqn hβn
  rw [Fintype.card_fin] at hSparse
  set chi2 := bernoulliChiSq (p n : ℝ) (q n : ℝ)
  have hchi0 : 0 ≤ chi2 := bernoulliChiSq_nonneg _ hqn
  set a₁ := (Real.exp 1) ^ 2 * (kR n : ℝ) ^ 2 / (n : ℝ)
  set a₂ := 4 * (Real.exp 1) ^ 2 * (kL n : ℝ) ^ 2 / (n : ℝ); set β := 2 * (D n : ℝ) ^ 2 * chi2
  suffices hSumLe : ∑ l ∈ Finset.Icc 1 (D n) ×ˢ Finset.Icc 1 (D n),
      a₁ ^ l.1 * a₂ ^ l.2 * β ^ (max l.1 l.2) ≤ 1 / 2 by
    rw [probNorm_def]; exact Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩
  rcases Nat.eq_zero_or_pos (D n) with hD0 | hDpos
  · simp [hD0]
  · have hD2Pos : 0 < (D n : ℝ) ^ 2 := by positivity
    have hKnLe : K * (n : ℝ) ^ (-ε₀) ≤ 1 / 2 := by
      have hMul := mul_le_mul_of_nonneg_right hn2K (Real.rpow_nonneg hn0.le (-ε₀))
      rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero] at hMul; linarith
    set r : ℝ := K * (n : ℝ) ^ (-ε₀) / (D n : ℝ) ^ 2; have hr0 : 0 ≤ r := by positivity
    have hD1 : (1 : ℝ) ≤ (D n : ℝ) := by exact_mod_cast hDpos
    have hr1 : r ≤ 1 := div_le_one_of_le₀ (hKnLe.trans (by nlinarith)) hD2Pos.le
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (mul_nonneg (by positivity) (le_min (by positivity) (by positivity)))]
      at hD4n
    have hExp2Le4 : (Real.exp 1) ^ 2 ≤ (Real.exp 1) ^ 4 := pow_le_pow_right₀ (by simp) (by omega)
    have hExp2Nonneg : 0 ≤ (Real.exp 1) ^ 2 := by positivity
    have hC1 : ((D n : ℝ) ^ 4 * chi2) *
        (((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2) / (n : ℝ) ^ 2) ≤ C₀ * (n : ℝ) ^ (-ε₀) :=
      mul_div_le_of_le_div (by positivity) (by positivity) (sq_pos_of_pos hn0) <|
        (hD4n.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (min_le_left _ _) (by positivity)) hC₀.le)).trans_eq (by ring)
    have hCM : ((D n : ℝ) ^ 4 * chi2) *
        (max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2) / (n : ℝ)) ≤ C₀ * (n : ℝ) ^ (-ε₀) :=
      mul_div_le_of_le_div (by positivity) (by positivity) hn0 <|
        (hD4n.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (min_le_right _ _) (by positivity)) hC₀.le)).trans_eq (by ring)
    have hProdR : a₁ * a₂ * β ≤ r := (le_div_iff₀ hD2Pos).mpr <| by
      rw [show a₁ * a₂ * β * (D n : ℝ) ^ 2 = 8 * (Real.exp 1) ^ 4 * (((D n : ℝ) ^ 4 * chi2) *
        (((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2) / (n : ℝ) ^ 2)) by simp only [a₁, a₂, β]; ring]
      exact (mul_le_mul_of_nonneg_left hC1 (by positivity)).trans_eq (by simp only [K]; ring)
    have h1R : a₁ * β ≤ r := (le_div_iff₀ hD2Pos).mpr <| by
      have hCR := (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (le_max_left _ _) hn0.le) (by positivity)).trans hCM
      rw [show a₁ * β * (D n : ℝ) ^ 2 =
        2 * (Real.exp 1) ^ 2 * (((D n : ℝ) ^ 4 * chi2) * ((kR n : ℝ) ^ 2 / (n : ℝ))) by
        simp only [a₁, β]; ring]
      exact (mul_le_mul (show 2 * (Real.exp 1) ^ 2 ≤ 8 * (Real.exp 1) ^ 4 by linarith) hCR
        (by positivity) (by positivity)).trans_eq (by simp only [K]; ring)
    have h2R : a₂ * β ≤ r := (le_div_iff₀ hD2Pos).mpr <| by
      have hCL := (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (le_max_right _ _) hn0.le) (by positivity)).trans hCM
      rw [show a₂ * β * (D n : ℝ) ^ 2 =
        8 * (Real.exp 1) ^ 2 * (((D n : ℝ) ^ 4 * chi2) * ((kL n : ℝ) ^ 2 / (n : ℝ))) by
        simp only [a₂, β]; ring]
      exact (mul_le_mul (show 8 * (Real.exp 1) ^ 2 ≤ 8 * (Real.exp 1) ^ 4 by linarith) hCL
        (by positivity) (by positivity)).trans_eq (by simp only [K]; ring)
    exact (sum_sparse_W1_W2_W3_le (by positivity) (by positivity) (by positivity)
      hr0 hr1 hProdR h1R h2R (D n)).trans ((mul_div_cancel₀ _ hD2Pos.ne').le.trans hKnLe)

/-- Asymptotic upper bound `bernoulliChiSq (p n) (q n) = O(n^{-(2α - β)})` and eventual interior
membership `q(n) ∈ (0, 1)` when `p(n) = O(n^{-α})`, `q(n) = Θ(n^{-β})`, `0 < β`, and `α ≤ β`. -/
theorem bernoulliChiSq_isBigO_of_isTheta {p q : ℕ → unitInterval} {α β : ℝ}
    (hβ : 0 < β) (hαβ : α ≤ β)
    (hp : (fun n ↦ (p n : ℝ)) =O[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-α)))
    (hq : (fun n ↦ (q n : ℝ)) =Θ[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-β))) :
    (∀ᶠ n in Filter.atTop, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧
      (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ)) =O[Filter.atTop]
        (fun n ↦ (n : ℝ) ^ (-(2 * α - β))) := by
  rcases isBigO_iff'.mp hp with ⟨Cp, _, hpUp⟩
  rcases isBigO_iff'.mp hq.isBigO with ⟨Cq, hCq, hqUp⟩
  rcases isBigO_iff'.mp hq.isBigO_symm with ⟨Cq', hCq', hqLow⟩
  have hqHalf : ∀ᶠ n in Filter.atTop, (q n : ℝ) ≤ 1 / 2 :=
    (hq.isBigO.trans_tendsto
      ((tendsto_rpow_neg_atTop hβ).comp tendsto_natCast_atTop_atTop)).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hqIoo : ∀ᶠ n in Filter.atTop, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [hqLow, hqHalf, Filter.eventually_ge_atTop 1] with n hnLow hnHalf hn1
    have hrpowPos := Real.rpow_pos_of_pos (by exact_mod_cast hn1 : (0 : ℝ) < (n : ℝ)) (-β)
    rw [Real.norm_of_nonneg hrpowPos.le, Real.norm_of_nonneg (q n).2.1] at hnLow
    refine ⟨lt_of_le_of_ne (q n).2.1 fun h0 ↦ ?_, hnHalf.trans_lt (by norm_num)⟩
    rw [← h0, mul_zero] at hnLow; linarith
  set c₁ : ℝ := 1 / Cq'; have hc₁ : 0 < c₁ := by positivity
  refine ⟨hqIoo, IsBigO.of_bound ((Cp + Cq) ^ 2 / (c₁ * (1 / 2))) ?_⟩
  filter_upwards [hpUp, hqUp, hqLow, hqHalf, hqIoo, Filter.eventually_ge_atTop 1] with
    n hpn hnUp hnLow hnHalf hqn hn1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  rw [Real.norm_of_nonneg (bernoulliChiSq_nonneg (p n : ℝ) hqn),
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _), bernoulliChiSq_def]
  rw [Real.norm_of_nonneg (p n).2.1, Real.norm_of_nonneg (Real.rpow_nonneg hn0.le (-α))] at hpn
  rw [Real.norm_of_nonneg (q n).2.1, Real.norm_of_nonneg (Real.rpow_nonneg hn0.le (-β))] at hnUp
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn0.le (-β)), Real.norm_of_nonneg (q n).2.1] at hnLow
  have hqnUpα : (q n : ℝ) ≤ Cq * (n : ℝ) ^ (-α) := hnUp.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR1 (by linarith)) hCq.le)
  have hDiffAbs : |(p n : ℝ) - (q n : ℝ)| ≤ (Cp + Cq) * (n : ℝ) ^ (-α) :=
    abs_le.mpr ⟨by linarith [(p n).2.1, hqnUpα], by linarith [(q n).2.1, hpn]⟩
  have hNum : ((p n : ℝ) - (q n : ℝ)) ^ 2 ≤ (Cp + Cq) ^ 2 * (n : ℝ) ^ (-2 * α) := by
    rw [← sq_abs]; refine (pow_le_pow_left₀ (abs_nonneg _) hDiffAbs 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-α)) 2, ← Real.rpow_mul hn0.le]; congr 2; ring
  have hqnLow : c₁ * (n : ℝ) ^ (-β) ≤ (q n : ℝ) := by
    simp only [c₁]; rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hCq']; linarith
  have hDen : (c₁ * (1 / 2)) * (n : ℝ) ^ (-β) ≤ (q n : ℝ) * (1 - (q n : ℝ)) := by
    rw [mul_right_comm c₁]; exact mul_le_mul hqnLow (by linarith) (by norm_num) hqn.1.le
  refine (div_le_div₀ (by positivity) hNum (by positivity) hDen).trans_eq ?_
  rw [← div_mul_div_comm, ← Real.rpow_sub hn0]; congr 2; ring

private lemma eventually_two_mul_max_le_of_isLittleO {kR kL : ℕ → ℕ}
    (hk : (fun n ↦ (kR n : ℝ) + (kL n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ))) :
    ∀ᶠ n in Filter.atTop, 2 * max (kR n) (kL n) ≤ n := by
  filter_upwards [hk.bound (c := 1 / 2) (by norm_num)] with n hn
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (kR n : ℝ) + (kL n : ℝ)),
    Real.norm_of_nonneg (Nat.cast_nonneg n)] at hn
  have hMaxLe : ((max (kR n) (kL n) : ℕ) : ℝ) ≤ (kR n : ℝ) + (kL n : ℝ) := by
    rcases le_total (kR n) (kL n) with hle | hle
    · rw [max_eq_right hle]; linarith [Nat.cast_nonneg (α := ℝ) (kR n)]
    · rw [max_eq_left hle]; linarith [Nat.cast_nonneg (α := ℝ) (kL n)]
  exact_mod_cast (by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith :
    ((2 * max (kR n) (kL n) : ℕ) : ℝ) ≤ (n : ℝ))

/-- **Log-density low-degree upper bound**: for `0 < α ≤ β < 2 * α`, `p(n) = O(n^{-α})`,
`q(n) = Θ(n^{-β})`, `kR(n) + kL(n) = o(n)`, and
`bernoulliChiSq (p n) (q n) ≪ min (n² / (kR² kL²)) (n / max(kR², kL²))`, the low-degree
likelihood ratio norm remains bounded for every subpolynomial degree schedule `D(n) = n^{o(1)}`. -/
theorem remark_log_density_upper {p q : ℕ → unitInterval} {kR kL D : ℕ → ℕ}
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hβ2α : β < 2 * α)
    (hp : (fun n ↦ (p n : ℝ)) =O[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-α)))
    (hq : (fun n ↦ (q n : ℝ)) =Θ[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-β)))
    (hk : (fun n ↦ (kR n : ℝ) + (kL n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ)))
    (hChi : IsPolyLess (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ))
      (fun n ↦ min ((n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2))
        ((n : ℝ) / max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2))))
    (hD : IsSubpolySeq (fun n ↦ (D n : ℝ))) :
    IsLowDegreeHard q (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D := by
  rcases bernoulliChiSq_isBigO_of_isTheta (hα.trans_le hαβ) hαβ hp hq with ⟨hqIoo, hChiDecay⟩
  exact lowDegreeHard_plantedBipartite_of_chiSq_polyLess hqIoo
    (eventually_two_mul_max_le_of_isLittleO hk) ⟨2 * α - β, by linarith, hChiDecay⟩ hChi hD

/-- **Sparse-regime low-degree upper bound**: for `α ∈ (0, 2]`, `p(n), q(n) = Θ(n^{-α})`,
`kR(n) + kL(n) = o(n)`, and
`bernoulliChiSq (p n) (q n) ≪ min (n² / (kR² kL²)) (n / max(kR², kL²))`, the low-degree
likelihood ratio norm remains bounded for every subpolynomial degree schedule `D(n) = n^{o(1)}`. -/
theorem theorem_gap_sparse_upper {p q : ℕ → unitInterval} {kR kL D : ℕ → ℕ}
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 2)
    (hp : (fun n ↦ (p n : ℝ)) =Θ[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-α)))
    (hq : (fun n ↦ (q n : ℝ)) =Θ[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-α)))
    (hk : (fun n ↦ (kR n : ℝ) + (kL n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ)))
    (hChi : IsPolyLess (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ))
      (fun n ↦ min ((n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2))
        ((n : ℝ) / max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2))))
    (hD : IsSubpolySeq (fun n ↦ (D n : ℝ))) :
    IsLowDegreeHard q (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D :=
  remark_log_density_upper hα.1 le_rfl (by linarith [hα.1]) hp.isBigO hq hk hChi hD

end Papers.arxiv_2302_03658
