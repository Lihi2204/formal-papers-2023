module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Panayotis Mertikopoulos,
   Nicholas Bambos, Jose Blanchet, "Payoff-based learning with matrix multiplicative weights in
   quantum games", arXiv:2311.02423 (v1), https://arxiv.org/abs/2311.02423. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02423.OnePointMartingale

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# One-Point Bandit Convergence Theorem (`thm:1point`)

Formalizes Theorem 3 (`\label{thm:1point}`, `Body/BMMW.tex:228-242`,
`Appendix/App-BMMW.tex:394-448`) for Algorithm 1 (`(3MW)` with the one-point bandit estimator
`(1PE)`):
- `onePoint_expected_anchoredGap_le` and `onePoint_expected_anchoredGap_tuned_le`: untuned and
  tuned `O(T^{-1/4})` expected anchored duality-gap bounds.
- `onePoint_expected_saddleGap_le` and `onePoint_expected_saddleGap_tuned_le`: untuned and tuned
  `O(T^{-1/4})` expected Nikaido–Isoda saddle-gap bounds via `L²` martingale orthogonality.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_02423

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Theorem 3 Convergence Bounds -/

section Theorem3

private lemma continuousOn_unilateral_payoff {d : Fin 2 → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] {Outcomes : Type*} [Fintype Outcomes]
    (G : QuantumGame (Fin 2) d Outcomes) (i : Fin 2) (X : JointMatrix d) :
    ContinuousOn (fun Z ↦ G.expectedPayoff i (WithLp.toLp 2 (Function.update X.ofLp i Z)) -
      G.expectedPayoff i X) (spectraplex (d i)) :=
  (((G.continuous_expectedPayoff i).comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
    if h : j = i then by subst h; simp_rw [Function.update_self]; exact continuous_id
    else by simp only [Function.update_of_ne h]; exact continuous_const))).sub
    continuous_const).continuousOn

private lemma bounded_expectedPayoff_unilateral {d : Fin 2 → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] {Outcomes : Type*} [Fintype Outcomes]
    (G : QuantumGame (Fin 2) d Outcomes) (i : Fin 2) (X : JointMatrix d) :
    BddAbove ((fun Z ↦ G.expectedPayoff i (WithLp.toLp 2 (Function.update X.ofLp i Z)) -
      G.expectedPayoff i X) '' spectraplex (d i)) :=
  ((isCompact_spectraplex (d i)).image_of_continuousOn
    (continuousOn_unilateral_payoff G i X)).bddAbove

private lemma exists_anchoredGap_eq_saddleGap {d : Fin 2 → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] [∀ i, Nonempty (d i)] {Outcomes : Type*} [Fintype Outcomes]
    {G : QuantumGame (Fin 2) d Outcomes} (hZS : G.IsZeroSum) (X : JointMatrix d) :
    ∃ Q ∈ jointSpectraplex d, G.saddleGap X = G.anchoredGap Q X := by
  have hne : ∀ i : Fin 2, (spectraplex (d i)).Nonempty := fun i ↦ spectraplex_nonempty (d i)
  have hmax (i : Fin 2) : ∃ P_i ∈ spectraplex (d i),
      G.expectedPayoff i (WithLp.toLp 2 (Function.update X.ofLp i P_i)) -
        G.expectedPayoff i X = GameTheory.playerRegretOn (fun j ↦ spectraplex (d j))
        (fun j p ↦ G.expectedPayoff j (WithLp.toLp 2 p)) i X.ofLp := by
    obtain ⟨P_i, hPi, hmax_i⟩ := (isCompact_spectraplex (d i)).exists_isMaxOn
      (hne i) (continuousOn_unilateral_payoff G i X)
    refine ⟨P_i, hPi, le_antisymm
      (le_csSup (bounded_expectedPayoff_unilateral G i X) (Set.mem_image_of_mem _ hPi)) ?_⟩
    rw [GameTheory.playerRegretOn_def]
    exact csSup_le ((hne i).image _) (by rintro _ ⟨Z, hZ, rfl⟩; exact hmax_i hZ)
  obtain ⟨P0, hP0, hreg0⟩ := hmax 0; obtain ⟨P1, hP1, hreg1⟩ := hmax 1
  let Q : JointMatrix d := WithLp.toLp 2 (fun i : Fin 2 ↦ match i with | 0 => P0 | 1 => P1)
  refine ⟨Q, mem_jointSpectraplex_of_forall (Fin.forall_fin_two.mpr
    ⟨mem_spectraplex_iff.mp hP0, mem_spectraplex_iff.mp hP1⟩), ?_⟩
  rw [QuantumGame.saddleGap_def, GameTheory.nikaidoIsodaRegretOn_eq_sum_playerRegretOn
    hne (fun i ↦ bounded_expectedPayoff_unilateral G i X), Fin.sum_univ_two, ← hreg0, ← hreg1,
    QuantumGame.anchoredGap_def, QuantumGame.loss_def, QuantumGame.loss_def,
    show Q 0 = P0 from rfl, show Q 1 = P1 from rfl]
  linarith [QuantumGame.IsZeroSum.apply G hZS X,
    QuantumGame.IsZeroSum.apply G hZS (WithLp.toLp 2 (Function.update X.ofLp 1 P1))]

private lemma continuous_playerRegret {d : Fin 2 → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] [∀ i, Nonempty (d i)] {Outcomes : Type*} [Fintype Outcomes]
    (G : QuantumGame (Fin 2) d Outcomes) (i : Fin 2) :
    Continuous (fun X : JointMatrix d ↦
      GameTheory.playerRegretOn (fun j ↦ spectraplex (d j))
        (fun j p ↦ G.expectedPayoff j (WithLp.toLp 2 p)) i X.ofLp) := by
  have hne := spectraplex_nonempty (d i)
  rw [continuous_iff_continuousAt]; intro X₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  have hV : ∀ᶠ X in nhds X₀, ‖G.payoffGrad i X - G.payoffGrad i X₀‖ < ε / 3 := by
    have hcont : Continuous (fun X : JointMatrix d ↦ ‖G.payoffGrad i X - G.payoffGrad i X₀‖) := by
      have hsq : (fun X : JointMatrix d ↦ ‖G.payoffGrad i X - G.payoffGrad i X₀‖) =
          fun X ↦ Real.sqrt (∑ a : d i, ∑ b : d i,
            Complex.normSq ((G.payoffGrad i X - G.payoffGrad i X₀) a b)) := by
        funext X; rw [← Real.sqrt_sq (norm_nonneg _), Matrix.frobenius_norm_sq_eq_sum_normSq]
      rw [hsq]
      refine (continuous_sum_finset Finset.univ fun a _ ↦
        continuous_sum_finset Finset.univ fun b _ ↦ ?_).sqrt
      exact Complex.continuous_normSq.comp
        (((continuous_apply_apply a b).comp (G.continuous_payoffGrad i)).sub continuous_const)
    exact hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hε3)
  have hu : ∀ᶠ X in nhds X₀, |G.expectedPayoff i X - G.expectedPayoff i X₀| < ε / 3 := by
    have ht := (G.continuous_expectedPayoff i).continuousAt (x := X₀)
    rw [ContinuousAt, Metric.tendsto_nhds] at ht
    filter_upwards [ht (ε / 3) hε3] with X hX; simpa [Real.dist_eq] using hX
  filter_upwards [hV, hu] with X hVX huX
  let g (Y : JointMatrix d) (Z : Matrix (d i) (d i) ℂ) : ℝ :=
    G.expectedPayoff i (WithLp.toLp 2 (Function.update Y.ofLp i Z)) - G.expectedPayoff i Y
  have hdiff (Z : Matrix (d i) (d i) ℂ) (hZ : Z ∈ spectraplex (d i)) :
      |g X Z - g X₀ Z| ≤ 2 * (ε / 3) := by
    have htr : RCLike.re (Z * G.payoffGrad i X).trace - RCLike.re (Z * G.payoffGrad i X₀).trace =
        RCLike.re (Z * (G.payoffGrad i X - G.payoffGrad i X₀)).trace := by
      rw [mul_sub, Matrix.trace_sub, map_sub]
    have hre_le : |RCLike.re (Z * (G.payoffGrad i X - G.payoffGrad i X₀)).trace| ≤
        ‖G.payoffGrad i X - G.payoffGrad i X₀‖ := by
      have hZ_dm := mem_spectraplex_iff.mp hZ
      exact (abs_re_trace_mul_le hZ_dm.isHermitian).trans <|
        (mul_le_mul_of_nonneg_right hZ_dm.frobenius_norm_le_one (norm_nonneg _)).trans_eq
          (one_mul _)
    have heq : g X Z - g X₀ Z =
        RCLike.re (Z * (G.payoffGrad i X - G.payoffGrad i X₀)).trace -
          (G.expectedPayoff i X - G.expectedPayoff i X₀) := by
      dsimp only [g]
      rw [G.expectedPayoff_update_eq_re_trace_mul_payoffGrad,
        G.expectedPayoff_update_eq_re_trace_mul_payoffGrad, ← htr]; ring
    rw [heq]; exact (abs_sub _ _).trans (by linarith [hre_le, hVX.le, huX.le])
  have hle (A B : JointMatrix d) (hAB : ∀ Z ∈ spectraplex (d i), g A Z ≤ g B Z + 2 * (ε / 3)) :
      GameTheory.playerRegretOn (fun j ↦ spectraplex (d j))
        (fun j p ↦ G.expectedPayoff j (WithLp.toLp 2 p)) i A.ofLp ≤
      GameTheory.playerRegretOn (fun j ↦ spectraplex (d j))
        (fun j p ↦ G.expectedPayoff j (WithLp.toLp 2 p)) i B.ofLp + 2 * (ε / 3) := by
    rw [GameTheory.playerRegretOn_def, GameTheory.playerRegretOn_def]
    simp only [WithLp.toLp_ofLp]
    refine csSup_le (hne.image _) ?_; rintro _ ⟨Z, hZ, rfl⟩
    have h := hAB Z hZ; dsimp only [g] at h
    exact h.trans <| add_le_add
      (le_csSup (bounded_expectedPayoff_unilateral G i B) (Set.mem_image_of_mem _ hZ)) le_rfl
  have h1 := hle X X₀ fun Z hZ ↦ by linarith [(abs_le.mp (hdiff Z hZ)).2]
  have h2 := hle X₀ X fun Z hZ ↦ by linarith [(abs_le.mp (hdiff Z hZ)).1]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma continuous_saddleGap {d : Fin 2 → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] [∀ i, Nonempty (d i)] {Outcomes : Type*} [Fintype Outcomes]
    (G : QuantumGame (Fin 2) d Outcomes) : Continuous G.saddleGap := by
  have hne : ∀ i : Fin 2, (spectraplex (d i)).Nonempty := fun i ↦ spectraplex_nonempty (d i)
  rw [show G.saddleGap = fun X ↦
      GameTheory.playerRegretOn (fun j ↦ spectraplex (d j))
        (fun j p ↦ G.expectedPayoff j (WithLp.toLp 2 p)) 0 X.ofLp +
      GameTheory.playerRegretOn (fun j ↦ spectraplex (d j))
        (fun j p ↦ G.expectedPayoff j (WithLp.toLp 2 p)) 1 X.ofLp by
    funext X; rw [QuantumGame.saddleGap_def, GameTheory.nikaidoIsodaRegretOn_eq_sum_playerRegretOn
      hne (fun i ↦ bounded_expectedPayoff_unilateral G i X), Fin.sum_univ_two]]
  exact (continuous_playerRegret G 0).add (continuous_playerRegret G 1)

private lemma abs_expectedPayoff_le {d : Fin 2 → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] {Outcomes : Type*} [Fintype Outcomes]
    (G : QuantumGame (Fin 2) d Outcomes) {B : ℝ} (hB : ∀ i ω, |G.payoffObs i ω| ≤ B)
    (i : Fin 2) {Z : JointMatrix d} (hZ : Z ∈ jointSpectraplex d) :
    |G.expectedPayoff i Z| ≤ B := by
  rw [QuantumGame.expectedPayoff_def]
  calc |∑ o, G.bornProb o Z * G.payoffObs i o|
      ≤ ∑ o, |G.bornProb o Z * G.payoffObs i o| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ o, G.bornProb o Z * |G.payoffObs i o| := Finset.sum_congr rfl fun o _ ↦ by
        rw [abs_mul, abs_of_nonneg (G.bornProb_nonneg hZ o)]
    _ ≤ ∑ o, G.bornProb o Z * B := Finset.sum_le_sum fun o _ ↦
        mul_le_mul_of_nonneg_left (hB i o) (G.bornProb_nonneg hZ o)
    _ = B := by rw [← Finset.sum_mul, G.sum_bornProb_eq_one hZ, one_mul]

variable {d : Fin 2 → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nontrivial (d i)]
  {Outcomes : Type*} [Fintype Outcomes]
  {G : QuantumGame (Fin 2) d Outcomes} {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma ergodicAvg_stronglyMeasurable (P : OnePointProcess G Ω) (T : ℕ) :
    StronglyMeasurable (fun ω ↦ ergodicAvg (P.primalSeq ω) T) := by
  have : ContinuousAdd (JointMatrix d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup.toContinuousAdd
  have : ContinuousSMul ℝ (JointMatrix d) := IsBoundedSMul.continuousSMul
  simp only [ergodicAvg_def]
  exact (Finset.stronglyMeasurable_fun_sum (Finset.range T) fun t _ ↦
    (P.primalSeq_stronglyMeasurable t).mono (P.ℱ.le t)).const_smul (T : ℝ)⁻¹

private lemma integrable_anchoredGap {P : OnePointProcess G Ω} {B : ℝ}
    (hB : ∀ i ω, |G.payoffObs i ω| ≤ B) {T : ℕ} (hT : 0 < T) (Q : JointMatrix d)
    (hQ : Q ∈ jointSpectraplex d) :
    Integrable (fun ω ↦ G.anchoredGap Q (ergodicAvg (P.primalSeq ω) T)) P.μ := by
  let _ := P.isProbabilityMeasure
  have hcont : Continuous (fun X : JointMatrix d ↦ G.anchoredGap Q X) := by
    have hupd (i : Fin 2) : Continuous (fun X : JointMatrix d ↦
        WithLp.toLp 2 (Function.update X.ofLp i (Q i))) := by
      refine (PiLp.continuous_toLp 2 (fun j ↦ Matrix (d j) (d j) ℂ)).comp
        (continuous_pi fun j ↦ ?_)
      rcases eq_or_ne j i with rfl | hji
      · simpa only [Function.update_self] using continuous_const
      · simpa only [Function.update_of_ne hji] using
          (PiLp.continuous_apply 2 (fun k ↦ Matrix (d k) (d k) ℂ) j)
    simp only [QuantumGame.anchoredGap_def, QuantumGame.loss_def]
    exact ((G.continuous_expectedPayoff 0).comp (hupd 0)).sub
      ((G.continuous_expectedPayoff 0).comp (hupd 1))
  refine integrable_of_stronglyMeasurable_bounded
    (hcont.comp_stronglyMeasurable (ergodicAvg_stronglyMeasurable P T)) ⟨2 * B, fun ω ↦ ?_⟩
  have hXbar := ergodicAvg_mem_jointSpectraplex hT fun t _ ↦ P.primalSeq_mem_jointSpectraplex ω t
  rw [QuantumGame.anchoredGap_def, QuantumGame.loss_def, QuantumGame.loss_def, Real.norm_eq_abs]
  have hm0 : WithLp.toLp 2 (Function.update (ergodicAvg (P.primalSeq ω) T).ofLp 0 (Q 0)) ∈
      jointSpectraplex d := mem_jointSpectraplex_of_forall fun j ↦ by
    fin_cases j
    · exact isDensityMatrix_of_mem_jointSpectraplex hQ 0
    · exact isDensityMatrix_of_mem_jointSpectraplex hXbar 1
  have hm1 : WithLp.toLp 2 (Function.update (ergodicAvg (P.primalSeq ω) T).ofLp 1 (Q 1)) ∈
      jointSpectraplex d := mem_jointSpectraplex_of_forall fun j ↦ by
    fin_cases j
    · exact isDensityMatrix_of_mem_jointSpectraplex hXbar 0
    · exact isDensityMatrix_of_mem_jointSpectraplex hQ 1
  exact (abs_sub _ _).trans
    (by linarith [abs_expectedPayoff_le G hB 0 hm0, abs_expectedPayoff_le G hB 0 hm1])

private lemma integrable_saddleGap {P : OnePointProcess G Ω} {B : ℝ}
    (hB : ∀ i ω, |G.payoffObs i ω| ≤ B) {T : ℕ} (hT : 0 < T) :
    Integrable (fun ω ↦ G.saddleGap (ergodicAvg (P.primalSeq ω) T)) P.μ := by
  let _ := P.isProbabilityMeasure
  refine integrable_of_stronglyMeasurable_bounded
    ((continuous_saddleGap G).comp_stronglyMeasurable (ergodicAvg_stronglyMeasurable P T))
    ⟨4 * B, fun ω ↦ ?_⟩
  let Xbar := ergodicAvg (P.primalSeq ω) T
  have hXbar := ergodicAvg_mem_jointSpectraplex hT fun t _ ↦ P.primalSeq_mem_jointSpectraplex ω t
  have hreg_le (i : Fin 2) :
      |GameTheory.playerRegretOn (fun j ↦ spectraplex (d j))
        (fun j p ↦ G.expectedPayoff j (WithLp.toLp 2 p)) i Xbar.ofLp| ≤ 2 * B := by
    rw [GameTheory.playerRegretOn_def]
    have hne_s := spectraplex_nonempty (d i)
    have hle_top : sSup ((fun y ↦ G.expectedPayoff i
        (WithLp.toLp 2 (Function.update Xbar.ofLp i y)) -
        G.expectedPayoff i Xbar) '' spectraplex (d i)) ≤ 2 * B := by
      refine csSup_le (hne_s.image _) ?_; rintro _ ⟨Z, hZ, rfl⟩
      have hm : WithLp.toLp 2 (Function.update Xbar.ofLp i Z) ∈ jointSpectraplex d :=
        mem_jointSpectraplex_of_forall fun j ↦ by
          rcases eq_or_ne j i with rfl | hji
          · simpa only [Function.update_self] using mem_spectraplex_iff.mp hZ
          · simpa only [Function.update_of_ne hji] using
              isDensityMatrix_of_mem_jointSpectraplex hXbar j
      linarith [(abs_le.mp (abs_expectedPayoff_le G hB i hm)).2,
        (abs_le.mp (abs_expectedPayoff_le G hB i hXbar)).1]
    have hnonneg : 0 ≤ GameTheory.playerRegretOn (fun j ↦ spectraplex (d j))
        (fun j p ↦ G.expectedPayoff j (WithLp.toLp 2 p)) i Xbar.ofLp :=
      GameTheory.playerRegretOn_nonneg
        (mem_spectraplex_iff.mpr (isDensityMatrix_of_mem_jointSpectraplex hXbar i))
        (bounded_expectedPayoff_unilateral G i Xbar)
    rw [GameTheory.playerRegretOn_def] at hnonneg
    rw [abs_of_nonneg hnonneg]; exact hle_top
  dsimp only [Xbar] at hreg_le
  rw [QuantumGame.saddleGap_def, GameTheory.nikaidoIsodaRegretOn_eq_sum_playerRegretOn
    (fun j ↦ spectraplex_nonempty (d j)) (fun i ↦ bounded_expectedPayoff_unilateral G i Xbar),
    Fin.sum_univ_two, Real.norm_eq_abs]
  have hadd := (add_le_add (hreg_le 0) (hreg_le 1)).trans_eq (show 2 * B + 2 * B = 4 * B by ring)
  exact (abs_add_le _ _).trans hadd

private lemma onePoint_tuned_main_eq {D H B L : ℝ} {T : ℕ}
    (hD : 0 < D) (hH : 0 < H) (hB : 0 < B) (hL : 0 < L) (hT : 0 < T) :
    let γ : ℝ := (H / (2 * (T : ℝ))) ^ (3 / 4 : ℝ) * (2 * D * Real.sqrt (B * L))⁻¹
    let δ : ℝ := (H / (2 * (T : ℝ))) ^ (1 / 4 : ℝ) * Real.sqrt (B / (4 * L))
    H / (γ * T) + 2 * D ^ 2 * B ^ 2 * γ / δ ^ 2 + 16 * D * L * δ =
      2 ^ (3 / 4 : ℝ) * 8 * H ^ (1 / 4 : ℝ) * D * Real.sqrt (B * L) / (T : ℝ) ^ (1 / 4 : ℝ) := by
  dsimp only; let u : ℝ := H / (2 * (T : ℝ))
  let γ : ℝ := u ^ (3 / 4 : ℝ) * (2 * D * Real.sqrt (B * L))⁻¹
  let δ : ℝ := u ^ (1 / 4 : ℝ) * Real.sqrt (B / (4 * L))
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsBL_pos : 0 < Real.sqrt (B * L) := Real.sqrt_pos.mpr (mul_pos hB hL)
  have hu_pos : 0 < u := by positivity
  have hu_rpow : 2 * u ^ (1 / 4 : ℝ) =
      2 ^ (3 / 4 : ℝ) * H ^ (1 / 4 : ℝ) / (T : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show u = H / (2 * (T : ℝ)) from rfl, Real.div_rpow hH.le (by positivity),
      Real.mul_rpow (by norm_num) hT_pos.le]
    have h2 : (2 : ℝ) / (2 : ℝ) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (3 / 4 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; norm_num
    rw [← h2]; ring
  have hterm1 : H / (γ * T) = 4 * u ^ (1 / 4 : ℝ) * D * Real.sqrt (B * L) := by
    have hpow : u / u ^ (3 / 4 : ℝ) = u ^ (1 / 4 : ℝ) := by
      nth_rw 1 [← Real.rpow_one u]; rw [← Real.rpow_sub hu_pos]; norm_num
    have hH2 : H / T = 2 * u := by dsimp [u]; field_simp [hT_pos.ne']
    calc H / (γ * T) = (H / T) / γ := by ring
      _ = (2 * u) / (u ^ (3 / 4 : ℝ) * (2 * D * Real.sqrt (B * L))⁻¹) := by rw [hH2]
      _ = 4 * (u / u ^ (3 / 4 : ℝ)) * D * Real.sqrt (B * L) := by
          field_simp [hD.ne', hsBL_pos.ne', (Real.rpow_pos_of_pos hu_pos _).ne']; norm_num
      _ = 4 * u ^ (1 / 4 : ℝ) * D * Real.sqrt (B * L) := by rw [hpow]
  have hterm2 : 2 * D ^ 2 * B ^ 2 * γ / δ ^ 2 = 4 * u ^ (1 / 4 : ℝ) * D * Real.sqrt (B * L) := by
    have hδsq : δ ^ 2 = u ^ (1 / 2 : ℝ) * (B / (4 * L)) := by
      dsimp only [δ]; rw [mul_pow, ← Real.rpow_two, ← Real.rpow_mul hu_pos.le,
        Real.sq_sqrt (by positivity)]; norm_num
    have hupow : u ^ (3 / 4 : ℝ) / u ^ (1 / 2 : ℝ) = u ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_sub hu_pos]; norm_num
    have hBL : B * L / Real.sqrt (B * L) = Real.sqrt (B * L) := by
      rw [div_eq_iff hsBL_pos.ne', ← sq, Real.sq_sqrt (mul_pos hB hL).le]
    calc 2 * D ^ 2 * B ^ 2 * γ / δ ^ 2
        = 2 * D ^ 2 * B ^ 2 * (u ^ (3 / 4 : ℝ) * (2 * D * Real.sqrt (B * L))⁻¹) /
            (u ^ (1 / 2 : ℝ) * (B / (4 * L))) := by rw [hδsq]
      _ = 4 * (u ^ (3 / 4 : ℝ) / u ^ (1 / 2 : ℝ)) * D * (B * L / Real.sqrt (B * L)) := by
          field_simp [hD.ne', hB.ne', hL.ne', hsBL_pos.ne', (Real.rpow_pos_of_pos hu_pos _).ne']
      _ = 4 * u ^ (1 / 4 : ℝ) * D * Real.sqrt (B * L) := by rw [hupow, hBL]
  have hterm3 : 16 * D * L * δ = 8 * u ^ (1 / 4 : ℝ) * D * Real.sqrt (B * L) := by
    have hLsq : L * Real.sqrt (B / (4 * L)) = Real.sqrt (B * L) / 2 := by
      have hsq : (L * Real.sqrt (B / (4 * L))) ^ 2 = (Real.sqrt (B * L) / 2) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hL.ne']; ring
      nlinarith [mul_nonneg hL.le (Real.sqrt_nonneg (B / (4 * L))), hsBL_pos]
    calc 16 * D * L * δ = 16 * D * u ^ (1 / 4 : ℝ) * (L * Real.sqrt (B / (4 * L))) := by
          dsimp only [δ]; ring
      _ = 8 * u ^ (1 / 4 : ℝ) * D * Real.sqrt (B * L) := by rw [hLsq]; ring
  rw [hterm1, hterm2, hterm3]
  calc 4 * u ^ (1 / 4 : ℝ) * D * Real.sqrt (B * L) + 4 * u ^ (1 / 4 : ℝ) * D * Real.sqrt (B * L) +
        8 * u ^ (1 / 4 : ℝ) * D * Real.sqrt (B * L)
      = 8 * (2 * u ^ (1 / 4 : ℝ)) * D * Real.sqrt (B * L) := by ring
    _ = 2 ^ (3 / 4 : ℝ) * 8 * H ^ (1 / 4 : ℝ) * D *
          Real.sqrt (B * L) / (T : ℝ) ^ (1 / 4 : ℝ) := by
        rw [hu_rpow]; ring

/-- **Theorem 3 (`\label{thm:1point}`, `Body/BMMW.tex:228-236`)**, untuned anchored duality-gap
bound for `(3MW)` with one-point bandit feedback `(1PE)`. -/
theorem onePoint_expected_anchoredGap_le (hZS : G.IsZeroSum) (P : OnePointProcess G Ω)
    {B L γ δ : ℝ} (hB_nn : 0 ≤ B) (hL_nn : 0 ≤ L) (hγ_pos : 0 < γ)
    (hB : ∀ i ω, |G.payoffObs i ω| ≤ B)
    (hSmooth : ∀ i, ∀ Z ∈ jointSpectraplex d, ∀ Z' ∈ jointSpectraplex d,
      ‖G.payoffGrad i Z - G.payoffGrad i Z'‖ ≤ L * ‖Z - Z'‖)
    (hY₀ : ∀ ω, P.Y₀ ω = 0) (hγ : ∀ t, P.γ t = γ) (hδ : ∀ t, P.δ t = δ)
    {T : ℕ} (hT : 0 < T) {Q : JointMatrix d} (hQ : Q ∈ jointSpectraplex d) :
    let D : ℝ := (onePointMaxTangentDim d : ℝ)
    let H : ℝ := Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1))
    ∫ ω, G.anchoredGap Q (ergodicAvg (P.primalSeq ω) T) ∂P.μ ≤
      H / (γ * T) + 2 * D ^ 2 * B ^ 2 * γ / δ ^ 2 + 16 * D * L * δ := by
  dsimp only; let _ := P.isProbabilityMeasure
  have : IsTopologicalAddGroup (JointMatrix d) := SeminormedAddCommGroup.toIsTopologicalAddGroup
  let C : ℝ := Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1)) / (γ * T) +
    2 * (onePointMaxTangentDim d : ℝ) ^ 2 * B ^ 2 * γ / δ ^ 2 +
    16 * (onePointMaxTangentDim d : ℝ) * L * δ
  have hdiam (t : ℕ) (ω : Ω) : ‖P.primalSeq ω t - Q‖ ≤ 2 := by
    have hd := norm_sub_le_sqrt_two_mul_card_of_mem_jointSpectraplex
      (P.primalSeq_mem_jointSpectraplex ω t) hQ
    rw [show (Fintype.card (Fin 2) : ℝ) = 2 by norm_num,
      show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hd; exact hd
  have hterm_int (t : ℕ) :
      Integrable (fun ω ↦ jointReTraceCLM (estNoise P t ω) (P.primalSeq ω t - Q)) P.μ :=
    integrable_jointReTraceCLM ((estNoise_stronglyMeasurable_succ P t).mono (P.ℱ.le (t + 1)))
      (((P.primalSeq_stronglyMeasurable t).mono (P.ℱ.le t)).sub stronglyMeasurable_const)
      (estNoise_bounded P t) ⟨2, hdiam t⟩
  have hterm_zero (t : ℕ) :
      ∫ ω, jointReTraceCLM (estNoise P t ω) (P.primalSeq ω t - Q) ∂P.μ = 0 :=
    integral_jointReTrace_estNoise_eq_zero P t
      ((P.primalSeq_stronglyMeasurable t).sub stronglyMeasurable_const) ⟨2, hdiam t⟩
  have hsum_int : Integrable (fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      jointReTraceCLM (estNoise P t ω) (P.primalSeq ω t - Q)) P.μ :=
    (MeasureTheory.integrable_finsetSum _ fun t _ ↦ hterm_int t).const_mul _
  have hsum_zero : ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      jointReTraceCLM (estNoise P t ω) (P.primalSeq ω t - Q) ∂P.μ = 0 := by
    rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun t _ ↦ hterm_int t,
      Finset.sum_eq_zero fun t _ ↦ hterm_zero t, mul_zero]
  calc ∫ ω, G.anchoredGap Q (ergodicAvg (P.primalSeq ω) T) ∂P.μ
      ≤ ∫ ω, (C + (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          jointReTraceCLM (estNoise P t ω) (P.primalSeq ω t - Q)) ∂P.μ :=
        integral_mono (integrable_anchoredGap hB hT Q hQ) ((integrable_const C).add hsum_int)
          (onePoint_anchoredGap_pointwise_le hZS P hB_nn hL_nn hγ_pos hB hSmooth hY₀ hγ hδ hT hQ)
    _ = C := by
        rw [integral_add (integrable_const C) hsum_int, integral_const, probReal_univ,
          smul_eq_mul, one_mul, hsum_zero, add_zero]

/-- **Theorem 3 (`\label{thm:1point}`, `Body/BMMW.tex:237-241`)**, tuned `O(T^{-1/4})` expected
anchored duality-gap bound. -/
theorem onePoint_expected_anchoredGap_tuned_le (hZS : G.IsZeroSum) (P : OnePointProcess G Ω)
    {B L : ℝ} (hB_pos : 0 < B) (hL_pos : 0 < L)
    (hB : ∀ i ω, |G.payoffObs i ω| ≤ B)
    (hSmooth : ∀ i, ∀ Z ∈ jointSpectraplex d, ∀ Z' ∈ jointSpectraplex d,
      ‖G.payoffGrad i Z - G.payoffGrad i Z'‖ ≤ L * ‖Z - Z'‖)
    (hY₀ : ∀ ω, P.Y₀ ω = 0) {T : ℕ} (hT : 0 < T)
    (hγ : ∀ t, P.γ t =
      (Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1)) / (2 * (T : ℝ))) ^ (3 / 4 : ℝ) *
        (2 * (onePointMaxTangentDim d : ℝ) * Real.sqrt (B * L))⁻¹)
    (hδ : ∀ t, P.δ t =
      (Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1)) / (2 * (T : ℝ))) ^ (1 / 4 : ℝ) *
        Real.sqrt (B / (4 * L)))
    {Q : JointMatrix d} (hQ : Q ∈ jointSpectraplex d) :
    let D : ℝ := (onePointMaxTangentDim d : ℝ)
    let H : ℝ := Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1))
    ∫ ω, G.anchoredGap Q (ergodicAvg (P.primalSeq ω) T) ∂P.μ ≤
      2 ^ (3 / 4 : ℝ) * 8 * H ^ (1 / 4 : ℝ) * D * Real.sqrt (B * L) / (T : ℝ) ^ (1 / 4 : ℝ) := by
  dsimp only; let D : ℝ := (onePointMaxTangentDim d : ℝ)
  let H : ℝ := Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1))
  have hH_pos : 0 < H := zero_lt_one.trans one_lt_log_card_prod
  have hD_pos : 0 < D := lt_of_lt_of_le (by norm_num) three_le_onePointMaxTangentDim
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsBL_pos : 0 < Real.sqrt (B * L) := Real.sqrt_pos.mpr (mul_pos hB_pos hL_pos)
  have hγ_pos : 0 < (H / (2 * (T : ℝ))) ^ (3 / 4 : ℝ) * (2 * D * Real.sqrt (B * L))⁻¹ :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (inv_pos.mpr (mul_pos (mul_pos two_pos hD_pos) hsBL_pos))
  have hbase := onePoint_expected_anchoredGap_le hZS P hB_pos.le hL_pos.le hγ_pos hB hSmooth
    hY₀ hγ hδ hT hQ
  dsimp only at hbase
  exact hbase.trans_eq (onePoint_tuned_main_eq hD_pos hH_pos hB_pos hL_pos hT)

/-- **Theorem 3 — Full Saddle-Gap Form (untuned)**: via `L²` martingale
orthogonality, `E[saddleGap(X̄_T)]` satisfies the untuned Theorem 3 bound plus
`2 D B / (δ √T)`. -/
theorem onePoint_expected_saddleGap_le (hZS : G.IsZeroSum) (P : OnePointProcess G Ω)
    {B L γ δ : ℝ} (hB_nn : 0 ≤ B) (hL_nn : 0 ≤ L) (hγ_pos : 0 < γ)
    (hB : ∀ i ω, |G.payoffObs i ω| ≤ B)
    (hSmooth : ∀ i, ∀ Z ∈ jointSpectraplex d, ∀ Z' ∈ jointSpectraplex d,
      ‖G.payoffGrad i Z - G.payoffGrad i Z'‖ ≤ L * ‖Z - Z'‖)
    (hY₀ : ∀ ω, P.Y₀ ω = 0) (hγ : ∀ t, P.γ t = γ) (hδ : ∀ t, P.δ t = δ)
    {T : ℕ} (hT : 0 < T) :
    let D : ℝ := (onePointMaxTangentDim d : ℝ)
    let H : ℝ := Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1))
    ∫ ω, G.saddleGap (ergodicAvg (P.primalSeq ω) T) ∂P.μ ≤
      H / (γ * T) + 2 * D ^ 2 * B ^ 2 * γ / δ ^ 2 + 16 * D * L * δ +
        2 * D * B / (δ * Real.sqrt T) := by
  dsimp only; let _ := P.isProbabilityMeasure
  have : ContinuousAdd (JointMatrix d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup.toContinuousAdd
  let D : ℝ := (onePointMaxTangentDim d : ℝ)
  let H : ℝ := Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1))
  let C : ℝ := H / (γ * T) + 2 * D ^ 2 * B ^ 2 * γ / δ ^ 2 + 16 * D * L * δ
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hδ_pos : 0 < δ := by rw [← hδ 0]; exact P.δ_pos 0
  have hpt (ω : Ω) : G.saddleGap (ergodicAvg (P.primalSeq ω) T) ≤
      C + (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, jointReTraceCLM (estNoise P t ω) (P.primalSeq ω t) +
        (T : ℝ)⁻¹ * Real.sqrt 2 * ‖∑ t ∈ Finset.range T, estNoise P t ω‖ := by
    obtain ⟨Q, hQ, hgap⟩ := exists_anchoredGap_eq_saddleGap hZS (ergodicAvg (P.primalSeq ω) T)
    rw [hgap]
    have hbase := onePoint_anchoredGap_pointwise_le hZS P hB_nn hL_nn hγ_pos hB hSmooth hY₀ hγ hδ
      hT hQ ω
    have hQnorm : ‖Q‖ ≤ Real.sqrt 2 := norm_le_sqrt_two_of_mem_jointSpectraplex hQ
    have hsplit : ∑ t ∈ Finset.range T, jointReTraceCLM (estNoise P t ω) (P.primalSeq ω t - Q) =
        (∑ t ∈ Finset.range T, jointReTraceCLM (estNoise P t ω) (P.primalSeq ω t)) -
          jointReTraceCLM (∑ t ∈ Finset.range T, estNoise P t ω) Q := by
      simp_rw [map_sub, Finset.sum_sub_distrib, map_sum, sum_apply]
    have htail : -jointReTraceCLM (∑ t ∈ Finset.range T, estNoise P t ω) Q ≤
        Real.sqrt 2 * ‖∑ t ∈ Finset.range T, estNoise P t ω‖ := by
      have h1 : |jointReTraceCLM (∑ t ∈ Finset.range T, estNoise P t ω) Q| ≤
          ‖∑ t ∈ Finset.range T, estNoise P t ω‖ * Real.sqrt 2 :=
        (abs_jointReTrace_le _ _).trans (mul_le_mul_of_nonneg_left hQnorm (norm_nonneg _))
      linarith [(abs_le.mp h1).1]
    have hmul := mul_le_mul_of_nonneg_left (add_le_add_right htail
      (∑ t ∈ Finset.range T, jointReTraceCLM (estNoise P t ω) (P.primalSeq ω t)))
      (inv_nonneg.mpr hT_pos.le)
    rw [hsplit] at hbase; change G.anchoredGap Q (ergodicAvg (P.primalSeq ω) T) ≤ C + _ at hbase
    linarith [show (T : ℝ)⁻¹ * ((∑ t ∈ Finset.range T,
        jointReTraceCLM (estNoise P t ω) (P.primalSeq ω t)) -
        jointReTraceCLM (∑ t ∈ Finset.range T, estNoise P t ω) Q) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, jointReTraceCLM (estNoise P t ω) (P.primalSeq ω t) +
        (T : ℝ)⁻¹ * (-jointReTraceCLM (∑ t ∈ Finset.range T, estNoise P t ω) Q) by ring,
      show (T : ℝ)⁻¹ * ((∑ t ∈ Finset.range T,
        jointReTraceCLM (estNoise P t ω) (P.primalSeq ω t)) +
        Real.sqrt 2 * ‖∑ t ∈ Finset.range T, estNoise P t ω‖) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, jointReTraceCLM (estNoise P t ω) (P.primalSeq ω t) +
        (T : ℝ)⁻¹ * Real.sqrt 2 * ‖∑ t ∈ Finset.range T, estNoise P t ω‖ by ring]
  have hmart_int (t : ℕ) :
      Integrable (fun ω ↦ jointReTraceCLM (estNoise P t ω) (P.primalSeq ω t)) P.μ :=
    integrable_jointReTraceCLM ((estNoise_stronglyMeasurable_succ P t).mono (P.ℱ.le (t + 1)))
      ((P.primalSeq_stronglyMeasurable t).mono (P.ℱ.le t)) (estNoise_bounded P t)
      ⟨Real.sqrt 2, fun ω ↦ norm_le_sqrt_two_of_mem_jointSpectraplex
        (P.primalSeq_mem_jointSpectraplex ω t)⟩
  have hmart_zero (t : ℕ) :
      ∫ ω, jointReTraceCLM (estNoise P t ω) (P.primalSeq ω t) ∂P.μ = 0 :=
    integral_jointReTrace_estNoise_eq_zero P t (P.primalSeq_stronglyMeasurable t)
      ⟨Real.sqrt 2, fun ω ↦ norm_le_sqrt_two_of_mem_jointSpectraplex
        (P.primalSeq_mem_jointSpectraplex ω t)⟩
  have hsum_mart_int : Integrable (fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      jointReTraceCLM (estNoise P t ω) (P.primalSeq ω t)) P.μ :=
    (MeasureTheory.integrable_finsetSum _ fun t _ ↦ hmart_int t).const_mul _
  have hsum_mart_zero : ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      jointReTraceCLM (estNoise P t ω) (P.primalSeq ω t) ∂P.μ = 0 := by
    rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun t _ ↦ hmart_int t,
      Finset.sum_eq_zero fun t _ ↦ hmart_zero t, mul_zero]
  have hS_sm : StronglyMeasurable (fun ω ↦ ∑ t ∈ Finset.range T, estNoise P t ω) :=
    Finset.stronglyMeasurable_fun_sum _ fun t _ ↦
      (estNoise_stronglyMeasurable_succ P t).mono (P.ℱ.le (t + 1))
  have hS_bdd : ∃ Cs : ℝ, ∀ ω, ‖∑ t ∈ Finset.range T, estNoise P t ω‖ ≤ Cs := by
    choose Cs hCs using fun t : ℕ ↦ estNoise_bounded P t
    exact ⟨∑ t ∈ Finset.range T, Cs t, fun ω ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ hCs t ω)⟩
  have hSn_int : Integrable (fun ω ↦ ‖∑ t ∈ Finset.range T, estNoise P t ω‖) P.μ :=
    integrable_of_stronglyMeasurable_bounded hS_sm.norm ⟨max hS_bdd.choose 0, fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact (hS_bdd.choose_spec ω).trans (le_max_left _ _)⟩
  have hSn2_int : Integrable (fun ω ↦ ‖∑ t ∈ Finset.range T, estNoise P t ω‖ ^ 2) P.μ :=
    integrable_of_stronglyMeasurable_bounded (hS_sm.norm.pow 2)
      ⟨max hS_bdd.choose 0 ^ 2, fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((hS_bdd.choose_spec ω).trans (le_max_left _ _)) 2⟩
  have hSn_le : ∫ ω, ‖∑ t ∈ Finset.range T, estNoise P t ω‖ ∂P.μ ≤
      Real.sqrt 2 * D * B * Real.sqrt T / δ := by
    have hsq := (sq_integral_le_integral_sq hSn_int hSn2_int).trans
      (integral_norm_sum_estNoise_sq_le P rfl hB hδ T)
    rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)]
    refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
    have hprod : (T : ℝ) * (2 * D ^ 2 * B ^ 2 / δ ^ 2) =
        (Real.sqrt 2 * D * B * Real.sqrt T / δ) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hT_pos.le]
      ring
    have hD_nn : 0 ≤ D := Nat.cast_nonneg _
    rw [hprod, Real.sqrt_sq (by positivity)]
  have hint1 : Integrable (fun ω ↦ C + (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      jointReTraceCLM (estNoise P t ω) (P.primalSeq ω t)) P.μ :=
    (integrable_const C).add hsum_mart_int
  have htail_int : Integrable (fun ω ↦ (T : ℝ)⁻¹ * Real.sqrt 2 *
      ‖∑ t ∈ Finset.range T, estNoise P t ω‖) P.μ :=
    hSn_int.const_mul ((T : ℝ)⁻¹ * Real.sqrt 2)
  calc ∫ ω, G.saddleGap (ergodicAvg (P.primalSeq ω) T) ∂P.μ
      ≤ ∫ ω, (C + (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
            jointReTraceCLM (estNoise P t ω) (P.primalSeq ω t) +
          (T : ℝ)⁻¹ * Real.sqrt 2 * ‖∑ t ∈ Finset.range T, estNoise P t ω‖) ∂P.μ :=
        integral_mono (integrable_saddleGap hB hT) (hint1.add htail_int) hpt
    _ = C + (T : ℝ)⁻¹ * Real.sqrt 2 * ∫ ω, ‖∑ t ∈ Finset.range T, estNoise P t ω‖ ∂P.μ := by
        rw [integral_add hint1 htail_int, integral_add (integrable_const C) hsum_mart_int,
          integral_const, probReal_univ, smul_eq_mul, one_mul, hsum_mart_zero, add_zero,
          integral_const_mul]
    _ ≤ C + (T : ℝ)⁻¹ * Real.sqrt 2 * (Real.sqrt 2 * D * B * Real.sqrt T / δ) := by gcongr
    _ = C + 2 * D * B / (δ * Real.sqrt T) := by
        have hsT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
        have hT_eq : (T : ℝ) = Real.sqrt T * Real.sqrt T := (Real.mul_self_sqrt hT_pos.le).symm
        have h2_eq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        rw [show (T : ℝ)⁻¹ * Real.sqrt 2 * (Real.sqrt 2 * D * B * Real.sqrt T / δ) =
            (Real.sqrt 2 * Real.sqrt 2) * D * B * Real.sqrt T /
              ((Real.sqrt T * Real.sqrt T) * δ) by
            conv_rhs => rw [← hT_eq]
            ring, h2_eq]
        field_simp [hsT, hδ_pos.ne']

/-- **Theorem 3 — Full Saddle-Gap Form (tuned)**: `O(T^{-1/4})` expected
Nikaido–Isoda saddle-gap bound under the tuned schedule of Theorem 3. -/
theorem onePoint_expected_saddleGap_tuned_le (hZS : G.IsZeroSum) (P : OnePointProcess G Ω)
    {B L : ℝ} (hB_pos : 0 < B) (hL_pos : 0 < L)
    (hB : ∀ i ω, |G.payoffObs i ω| ≤ B)
    (hSmooth : ∀ i, ∀ Z ∈ jointSpectraplex d, ∀ Z' ∈ jointSpectraplex d,
      ‖G.payoffGrad i Z - G.payoffGrad i Z'‖ ≤ L * ‖Z - Z'‖)
    (hY₀ : ∀ ω, P.Y₀ ω = 0) {T : ℕ} (hT : 0 < T)
    (hγ : ∀ t, P.γ t =
      (Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1)) / (2 * (T : ℝ))) ^ (3 / 4 : ℝ) *
        (2 * (onePointMaxTangentDim d : ℝ) * Real.sqrt (B * L))⁻¹)
    (hδ : ∀ t, P.δ t =
      (Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1)) / (2 * (T : ℝ))) ^ (1 / 4 : ℝ) *
        Real.sqrt (B / (4 * L))) :
    let D : ℝ := (onePointMaxTangentDim d : ℝ)
    let H : ℝ := Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1))
    ∫ ω, G.saddleGap (ergodicAvg (P.primalSeq ω) T) ∂P.μ ≤
      2 ^ (3 / 4 : ℝ) * 12 * H ^ (1 / 4 : ℝ) * D * Real.sqrt (B * L) / (T : ℝ) ^ (1 / 4 : ℝ) := by
  dsimp only; let D : ℝ := (onePointMaxTangentDim d : ℝ)
  let H : ℝ := Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1))
  let γ : ℝ := (H / (2 * (T : ℝ))) ^ (3 / 4 : ℝ) * (2 * D * Real.sqrt (B * L))⁻¹
  let δ : ℝ := (H / (2 * (T : ℝ))) ^ (1 / 4 : ℝ) * Real.sqrt (B / (4 * L))
  have hH_gt : 1 < H := one_lt_log_card_prod; have hH_pos : 0 < H := zero_lt_one.trans hH_gt
  have hD_pos : 0 < D := lt_of_lt_of_le (by norm_num) three_le_onePointMaxTangentDim
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsBL_pos : 0 < Real.sqrt (B * L) := Real.sqrt_pos.mpr (mul_pos hB_pos hL_pos)
  have hγ_pos : 0 < γ := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (inv_pos.mpr (mul_pos (mul_pos two_pos hD_pos) hsBL_pos))
  have hbase := onePoint_expected_saddleGap_le hZS P hB_pos.le hL_pos.le hγ_pos hB hSmooth
    hY₀ hγ hδ hT
  dsimp only at hbase
  have hmain_eq := onePoint_tuned_main_eq hD_pos hH_pos hB_pos hL_pos hT
  dsimp only at hmain_eq
  have htail_le : 2 * D * B / (δ * Real.sqrt T) ≤
      2 ^ (3 / 4 : ℝ) * 4 * H ^ (1 / 4 : ℝ) * D * Real.sqrt (B * L) / (T : ℝ) ^ (1 / 4 : ℝ) := by
    have hBs : B / Real.sqrt (B / (4 * L)) = 2 * Real.sqrt (B * L) := by
      have hs : 0 < Real.sqrt (B / (4 * L)) := Real.sqrt_pos.mpr (by positivity)
      rw [div_eq_iff hs.ne']
      have hsq : B ^ 2 = (2 * Real.sqrt (B * L) * Real.sqrt (B / (4 * L))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hL_pos.ne']; ring
      nlinarith [mul_nonneg (mul_nonneg zero_le_two hsBL_pos.le) hs.le, hB_pos]
    have hTpow : Real.sqrt T / (T : ℝ) ^ (1 / 4 : ℝ) = (T : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hT_pos]; norm_num
    have hδ_eq : δ = H ^ (1 / 4 : ℝ) / ((2 : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ)) *
        Real.sqrt (B / (4 * L)) := by
      dsimp only [δ]
      rw [Real.div_rpow hH_pos.le (by positivity), Real.mul_rpow (by norm_num) hT_pos.le]
    have htail_eq : 2 * D * B / (δ * Real.sqrt T) = 4 * (2 : ℝ) ^ (1 / 4 : ℝ) * D *
        Real.sqrt (B * L) / (H ^ (1 / 4 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [hδ_eq]
      have hH4 : (0 : ℝ) < H ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hH_pos _
      have hT4 : (0 : ℝ) < (T : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hT_pos _
      have h24 : (0 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
      have hs : 0 < Real.sqrt (B / (4 * L)) := Real.sqrt_pos.mpr (by positivity)
      calc 2 * D * B /
              ((H ^ (1 / 4 : ℝ) / ((2 : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ)) *
                Real.sqrt (B / (4 * L))) * Real.sqrt T)
          = 2 * D * (B / Real.sqrt (B / (4 * L))) * (2 : ℝ) ^ (1 / 4 : ℝ) /
              (H ^ (1 / 4 : ℝ) * (Real.sqrt T / (T : ℝ) ^ (1 / 4 : ℝ))) := by
            field_simp [hH4.ne', hT4.ne', h24.ne', hs.ne']
        _ = 4 * (2 : ℝ) ^ (1 / 4 : ℝ) * D * Real.sqrt (B * L) /
              (H ^ (1 / 4 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ)) := by rw [hBs, hTpow]; ring
    rw [htail_eq]
    have h2le : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h1leH : (1 : ℝ) ≤ H ^ (1 / 4 : ℝ) := Real.one_le_rpow hH_gt.le (by norm_num)
    have hHinv : (H ^ (1 / 4 : ℝ))⁻¹ ≤ H ^ (1 / 4 : ℝ) := (inv_le_one_of_one_le₀ h1leH).trans h1leH
    have hT4 : (0 : ℝ) < (T : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hT_pos _
    calc 4 * (2 : ℝ) ^ (1 / 4 : ℝ) * D * Real.sqrt (B * L) /
            (H ^ (1 / 4 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ))
        = (4 * (2 : ℝ) ^ (1 / 4 : ℝ) * D * Real.sqrt (B * L) / (T : ℝ) ^ (1 / 4 : ℝ)) *
            (H ^ (1 / 4 : ℝ))⁻¹ := by ring
      _ ≤ (4 * (2 : ℝ) ^ (3 / 4 : ℝ) * D * Real.sqrt (B * L) / (T : ℝ) ^ (1 / 4 : ℝ)) *
            H ^ (1 / 4 : ℝ) := by
          refine mul_le_mul ?_ hHinv (inv_nonneg.mpr (Real.rpow_nonneg hH_pos.le _))
            (by positivity)
          gcongr
      _ = 2 ^ (3 / 4 : ℝ) * 4 * H ^ (1 / 4 : ℝ) * D *
            Real.sqrt (B * L) / (T : ℝ) ^ (1 / 4 : ℝ) := by ring
  calc ∫ ω, G.saddleGap (ergodicAvg (P.primalSeq ω) T) ∂P.μ
      ≤ (H / (γ * T) + 2 * D ^ 2 * B ^ 2 * γ / δ ^ 2 + 16 * D * L * δ) +
          2 * D * B / (δ * Real.sqrt T) := hbase
    _ ≤ 2 ^ (3 / 4 : ℝ) * 8 * H ^ (1 / 4 : ℝ) * D * Real.sqrt (B * L) / (T : ℝ) ^ (1 / 4 : ℝ) +
          2 ^ (3 / 4 : ℝ) * 4 * H ^ (1 / 4 : ℝ) * D * Real.sqrt (B * L) /
            (T : ℝ) ^ (1 / 4 : ℝ) := by rw [hmain_eq]; gcongr
    _ = 2 ^ (3 / 4 : ℝ) * 12 * H ^ (1 / 4 : ℝ) * D * Real.sqrt (B * L) / (T : ℝ) ^ (1 / 4 : ℝ) :=
        by ring

end Theorem3

end Papers.arxiv_2311_02423
