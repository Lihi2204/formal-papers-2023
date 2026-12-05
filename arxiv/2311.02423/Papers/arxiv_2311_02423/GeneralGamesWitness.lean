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

public import Papers.arxiv_2311_02423.GeneralGames

import Mathlib.Analysis.PSeries

/-!
# Concrete Nontrivial 2-Qubit Witness for Theorem 4

Provides a concrete nontrivial 2-qubit non-zero-sum coordination game (`coordGame`), establishes
variational stability of the pure Nash profile `|0⟩⟨0| ⊗ |0⟩⟨0|`, and instantiates
`onePoint_variationalStability_local_attraction` via `exists_onePointProcess` with diminishing
step-size and sampling-radius schedules (`exists_nontrivial_thm4_VS_witness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_02423

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Concrete Nontrivial 2-Qubit Non-Zero-Sum Coordination Game Witness -/

section Witness

private def coordCompKet (ω : Fin 2 × Fin 2) : EuclideanSpace ℂ (Fin 2 → Fin 2) :=
  WithLp.toLp 2 (Pi.single (fun j : Fin 2 ↦ if j = 0 then ω.1 else ω.2) (1 : ℂ))

private def coordGame : QuantumGame (Fin 2) (fun _ ↦ Fin 2) (Fin 2 × Fin 2) where
  povm ω := pureStateDensity (coordCompKet ω)
  povm_posSemidef ω := posSemidef_pureStateDensity (coordCompKet ω)
  povm_sum_eq_one := by
    ext a b
    simp only [Matrix.sum_apply, pureStateDensity_apply, coordCompKet, Pi.single_apply,
      Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; rw [Finset.sum_eq_single (a 0, a 1)]
      · simp [show (fun j : Fin 2 ↦ if j = 0 then a 0 else a 1) = a by ext j; fin_cases j <;> rfl]
      · intro ω _ hω
        have hne : (fun j : Fin 2 ↦ if j = 0 then ω.1 else ω.2) ≠ a := fun h ↦
          hω <| Prod.ext (by simpa using congrFun h 0) (by simpa using congrFun h 1)
        simp [hne.symm]
      · exact fun h ↦ absurd (Finset.mem_univ (a 0, a 1)) h
    · simp only [hab, ↓reduceIte]
      exact Finset.sum_eq_zero fun ω _ ↦
        if h1 : a = (fun j : Fin 2 ↦ if j = 0 then ω.1 else ω.2)
        then by simp [h1, show b ≠ _ from fun h ↦ hab (h1.trans h.symm)] else by simp [h1]
  payoffObs _ ω := if ω.1 = 0 ∧ ω.2 = 0 then 1 else 0

private lemma coordGame_expectedPayoff (i : Fin 2) {X : JointMatrix (fun _ : Fin 2 ↦ Fin 2)}
    (hX : (X 0).IsHermitian ∨ (X 1).IsHermitian) :
    coordGame.expectedPayoff i X = (X 0 0 0).re * (X 1 0 0).re := by
  have hbp : coordGame.bornProb (0, 0) X = RCLike.re (X 0 0 0 * X 1 0 0) := by
    let e : Fin 2 → Fin 2 := fun _ ↦ 0
    have hstar : star (Pi.single e (1 : ℂ)) = (Pi.single e (1 : ℂ) : (Fin 2 → Fin 2) → ℂ) := by
      ext x; by_cases hx : x = e <;> simp [hx]
    rw [QuantumGame.bornProb_def, Matrix.trace_mul_comm]
    change RCLike.re
      (tensorProfile (fun j ↦ X j) * pureStateDensity (coordCompKet (0, 0))).trace = _
    rw [trace_mul_pureStateDensity,
      show (coordCompKet (0, 0)).ofLp = Pi.single e (1 : ℂ) from by
        ext j; simp [coordCompKet, e, Pi.single_apply, funext_iff],
      Matrix.mulVec_single, hstar, single_dotProduct]
    simp [e, tensorProfile_apply, Fin.prod_univ_two, Matrix.col_apply]
  have him (j) (hj : (X j).IsHermitian) : (X j 0 0).im = 0 :=
    Complex.conj_eq_iff_im.mp (congrFun (congrFun hj.eq 0) 0)
  rw [QuantumGame.expectedPayoff_def, Finset.sum_eq_single (0, 0)
    (fun ω _ hω ↦ by
      have hnot : ¬(ω.1 = 0 ∧ ω.2 = 0) := fun ⟨h1, h2⟩ ↦ hω (Prod.ext h1 h2)
      simp [coordGame, hnot])
    (fun h ↦ absurd (Finset.mem_univ (0, 0)) h)]
  change coordGame.bornProb (0, 0) X * 1 = _
  rw [mul_one, hbp, RCLike.re_to_complex, Complex.mul_re]
  rcases hX with h0 | h1 <;> [rw [him 0 h0]; rw [him 1 h1]] <;> ring

private def zeroKet : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (Pi.single 0 (1 : ℂ))

private lemma norm_zeroKet : ‖zeroKet‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg zeroKet), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [zeroKet]

private def coordStar : JointMatrix (fun _ : Fin 2 ↦ Fin 2) :=
  WithLp.toLp 2 fun _ ↦ pureStateDensity zeroKet

private lemma coordStar_mem : coordStar ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2) :=
  mem_jointSpectraplex_of_forall fun _ ↦ isDensityMatrix_pureStateDensity_iff.mpr norm_zeroKet

private lemma eq_pureStateDensity_zeroKet_of_re_eq_one {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.IsDensityMatrix) (h00 : (M 0 0).re = 1) : M = pureStateDensity zeroKet := by
  have him (k : Fin 2) : (M k k).im = 0 :=
    Complex.conj_eq_iff_im.mp (congrFun (congrFun hM.isHermitian.eq k) k)
  have h11_nn : 0 ≤ (M 1 1).re := by
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using
      hM.posSemidef.re_dotProduct_nonneg (Pi.single 1 1)
  have htr : (M 0 0).re + (M 1 1).re = 1 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using congrArg Complex.re hM.trace
  have hM00 : M 0 0 = 1 := Complex.ext h00 (him 0)
  have hM11 : M 1 1 = 0 := Complex.ext (by rw [Complex.zero_re]; linarith) (him 1)
  have hM10 : M 1 0 = star (M 0 1) := by rw [← Matrix.conjTranspose_apply, hM.isHermitian.eq]
  let x : Fin 2 → ℂ := fun k ↦ if k = 0 then -(M 0 1) else 1
  have hpsd := hM.posSemidef.re_dotProduct_nonneg x
  have hquad : RCLike.re (star x ⬝ᵥ M.mulVec x) = -Complex.normSq (M 0 1) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, x, ↓reduceIte,
      one_ne_zero, hM00, hM11, hM10, one_mul, mul_one, mul_neg, add_zero, star_one]
    rw [neg_add_cancel, mul_zero, zero_add, RCLike.re_to_complex, Complex.neg_re,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hnormSq0 : Complex.normSq (M 0 1) = 0 :=
    le_antisymm (by linarith) (Complex.normSq_nonneg _)
  have hM01 : M 0 1 = 0 := Complex.normSq_eq_zero.mp hnormSq0
  have hM10_zero : M 1 0 = 0 := by rw [hM10, hM01, star_zero]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [hM00, hM01, hM10_zero, hM11, pureStateDensity_apply, zeroKet]

private lemma coordGame_isVariationallyStable : coordGame.IsVariationallyStable coordStar := by
  rw [QuantumGame.isVariationallyStable_iff]
  refine ⟨coordStar_mem, Metric.ball coordStar (1 / 2), Metric.ball_mem_nhds _ (by norm_num),
    fun X ⟨hX_ball, hX_mem⟩ hX_ne ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hX_ball
  have hden (j : Fin 2) := isDensityMatrix_of_mem_jointSpectraplex hX_mem j
  have h00_le (j : Fin 2) : (X j 0 0).re ≤ 1 := by
    have hdiag (k : Fin 2) : 0 ≤ (X j k k).re := by
      have h := (hden j).posSemidef.re_dotProduct_nonneg (Pi.single k 1)
      fin_cases k <;> simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
    have htr : (X j 0 0).re + (X j 1 1).re = 1 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using congrArg Complex.re (hden j).trace
    linarith [hdiag 1]
  have h00_gt (j : Fin 2) : (1 / 2 : ℝ) < (X j 0 0).re := by
    have h1 : |(X j 0 0).re - 1| ≤ ‖X j - coordStar j‖ := by
      have hcs : coordStar j 0 0 = 1 := by simp [coordStar, pureStateDensity_apply, zeroKet]
      have hre : |(X j 0 0).re - 1| = |((X j - coordStar j) 0 0).re| := by
        simp [hcs]
      rw [hre]
      exact (Complex.abs_re_le_norm _).trans (Matrix.norm_apply_le_frobenius_norm _ 0 0)
    have h2 : ‖X j - coordStar j‖ ≤ ‖X - coordStar‖ := PiLp.norm_apply_le (X - coordStar) j
    linarith [(abs_lt.mp (h1.trans_lt (h2.trans_lt hX_ball))).1]
  have hex_lt : ∃ j : Fin 2, (X j 0 0).re < 1 := by
    by_contra h
    push Not at h
    apply hX_ne
    ext j a b
    have hj : (X j 0 0).re = 1 := le_antisymm (h00_le j) (h j)
    rw [eq_pureStateDensity_zeroKet_of_re_eq_one (hden j) hj]
    rfl
  have hterm (j : Fin 2) :
      RCLike.re (coordGame.payoffGrad j X * (X j - coordStar j)).trace =
        ((X j 0 0).re - 1) * (X (1 - j) 0 0).re := by
    rw [Matrix.trace_mul_comm, ← coordGame.expectedPayoff_update_eq_re_trace_mul_payoffGrad]
    fin_cases j
    · dsimp
      have h1H :
          ((WithLp.toLp 2 (Function.update X.ofLp 0 (X 0 - coordStar 0))) 1).IsHermitian := by
        simpa using (hden 1).isHermitian
      rw [coordGame_expectedPayoff 0 (Or.inr h1H)]
      simp [coordStar, pureStateDensity_apply, zeroKet]
    · dsimp
      have h0H :
          ((WithLp.toLp 2 (Function.update X.ofLp 1 (X 1 - coordStar 1))) 0).IsHermitian := by
        simpa using (hden 0).isHermitian
      rw [coordGame_expectedPayoff 1 (Or.inl h0H)]
      simp [coordStar, pureStateDensity_apply, zeroKet]; ring
  rw [Fin.sum_univ_two, hterm 0, hterm 1]
  simp only [sub_zero, sub_self]
  have hnp0 : ((X 0 0 0).re - 1) * (X 1 0 0).re ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [h00_le 0]) (by linarith [h00_gt 1])
  have hnp1 : ((X 1 0 0).re - 1) * (X 0 0 0).re ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [h00_le 1]) (by linarith [h00_gt 0])
  obtain ⟨j, hj⟩ := hex_lt
  fin_cases j
  · have hlt0 : ((X 0 0 0).re - 1) * (X 1 0 0).re < 0 :=
      mul_neg_of_neg_of_pos (by linarith [show (X 0 0 0).re < 1 from hj]) (by linarith [h00_gt 1])
    linarith
  · have hlt1 : ((X 1 0 0).re - 1) * (X 0 0 0).re < 0 :=
      mul_neg_of_neg_of_pos (by linarith [show (X 1 0 0).re < 1 from hj]) (by linarith [h00_gt 0])
    linarith

private lemma summable_inv_rpow_four_thirds :
    Summable (fun t : ℕ ↦ ((t + 2 : ℝ)) ^ (-(4 / 3 : ℝ))) := by
  have hsum : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (4 / 3 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  refine ((summable_nat_add_iff 2).mpr hsum).congr fun t ↦ ?_
  rw [one_div, ← Real.rpow_neg (by positivity)]
  push_cast; rfl

/-- Concrete nontrivial 2-qubit non-zero-sum coordination game witness instantiating Theorem 4
via `onePoint_variationalStability_local_attraction` (`∃ U ∈ 𝓝 Xstar`) and
`exists_onePointProcess`. -/
theorem exists_nontrivial_thm4_VS_witness :
    ∃ (G : QuantumGame (Fin 2) (fun _ : Fin 2 ↦ Fin 2) (Fin 2 × Fin 2))
      (Xstar : JointMatrix (fun _ : Fin 2 ↦ Fin 2))
      (U : Set (JointMatrix (fun _ : Fin 2 ↦ Fin 2)))
      (Y₀ : JointMatrix (fun _ : Fin 2 ↦ Fin 2))
      (Ω : Type) (mΩ : MeasurableSpace Ω)
      (P : @OnePointProcess _ _ _ _ _ _ _ _ _ G Ω mΩ),
      G.IsVariationallyStable Xstar ∧
      ¬ G.IsZeroSum ∧
      (∃ X Y : JointMatrix (fun _ : Fin 2 ↦ Fin 2),
        X ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2) ∧
        Y ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2) ∧
        G.expectedPayoff 0 X ≠ G.expectedPayoff 0 Y) ∧
      U ∈ 𝓝 Xstar ∧
      (∀ i, (Y₀ i).IsHermitian) ∧
      jointMmwMap Y₀ ∈ U ∧
      ‖jointMmwMap Y₀ - Xstar‖ < 1 / 4 ∧
      (∀ ω, P.Y₀ ω = Y₀) ∧
      (∀ ω, P.primalSeq ω 0 ∈ U) ∧
      (∀ t, P.γ t = (t + 2 : ℝ)⁻¹) ∧
      (∀ t, P.δ t = safetyRadius (Fin 2) / (t + 2 : ℝ) ^ (1 / 3 : ℝ)) ∧
      (1 / 2 : ℝ) ≤ P.μ.real {ω | Tendsto (P.primalSeq ω) atTop (𝓝 Xstar)} := by
  let γ : ℕ → ℝ := fun t ↦ (t + 2 : ℝ)⁻¹
  let δ : ℕ → ℝ := fun t ↦ safetyRadius (Fin 2) / (t + 2 : ℝ) ^ (1 / 3 : ℝ)
  have hγ_nn : ∀ t, 0 ≤ γ t := fun t ↦ by dsimp [γ]; positivity
  have hr_pos : 0 < safetyRadius (Fin 2) := pos_safetyRadius (by decide)
  have hδ_pos : ∀ t, 0 < δ t := fun t ↦ by dsimp [δ]; positivity
  have hδ_safe : ∀ t (_ : Fin 2), δ t ≤ safetyRadius (Fin 2) := fun t _ ↦ by
    dsimp [δ]
    have hge1 : (1 : ℝ) ≤ (t + 2 : ℝ) := by linarith [show (0 : ℝ) ≤ t from Nat.cast_nonneg t]
    exact div_le_self hr_pos.le (Real.one_le_rpow hge1 (by norm_num))
  have hγ_div : ¬ Summable γ := by
    intro hsum
    have h1 : Summable (fun n : ℕ ↦ 1 / (n : ℝ)) := by
      refine (summable_nat_add_iff 2).mp (hsum.congr fun t ↦ ?_)
      simp only [γ, one_div]; push_cast; rfl
    exact Real.not_summable_one_div_natCast h1
  have hγδ_sum : Summable (fun t ↦ γ t * δ t) := by
    refine (summable_inv_rpow_four_thirds.mul_left (safetyRadius (Fin 2))).congr fun t ↦ ?_
    have hpos : 0 < (t + 2 : ℝ) := by positivity
    dsimp [γ, δ]
    rw [show (t + 2 : ℝ)⁻¹ * (safetyRadius (Fin 2) / (t + 2 : ℝ) ^ (1 / 3 : ℝ)) =
        safetyRadius (Fin 2) * ((t + 2 : ℝ) ^ (-1 : ℝ) * (t + 2 : ℝ) ^ (-(1 / 3 : ℝ))) by
      rw [Real.rpow_neg hpos.le, Real.rpow_one, Real.rpow_neg hpos.le, div_eq_mul_inv]; ring]
    rw [← Real.rpow_add hpos]; ring_nf
  have hγδ2_sum : Summable (fun t ↦ (γ t) ^ 2 / (δ t) ^ 2) := by
    refine (summable_inv_rpow_four_thirds.mul_left ((safetyRadius (Fin 2)) ^ 2)⁻¹).congr fun t ↦ ?_
    have hpos : 0 < (t + 2 : ℝ) := by positivity
    dsimp [γ, δ]
    rw [div_pow, inv_pow, div_div_eq_mul_div, div_eq_mul_inv]
    have hsq : ((t + 2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (t + 2 : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast ((t + 2 : ℝ) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hpos.le]
      norm_num
    have hm2 : ((t + 2 : ℝ) ^ 2)⁻¹ = (t + 2 : ℝ) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hpos.le]; norm_cast
    rw [hsq, hm2, ← Real.rpow_add hpos]
    ring_nf
  obtain ⟨U, hU_nhds, hmain⟩ :=
    onePoint_variationalStability_local_attraction coordGame coordGame_isVariationallyStable
      (η := 1 / 2) (by norm_num) (by norm_num) hγ_nn hδ_pos hδ_safe hγ_div hγδ_sum hγδ2_sum
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  obtain ⟨Y₀, hY₀_herm, -, hY₀_min⟩ :=
    exists_posDef_mem_bregmanSublevel coordStar_mem (fun _ ↦ ⟨zeroKet, norm_zeroKet, rfl⟩)
      one_pos (lt_min hr_pos (by norm_num : (0 : ℝ) < 1 / 4))
  have hY₀_U : jointMmwMap Y₀ ∈ U :=
    hr_sub (by rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hY₀_min (min_le_left _ _))
  have hY₀_ball : ‖jointMmwMap Y₀ - coordStar‖ < 1 / 4 :=
    lt_of_lt_of_le hY₀_min (min_le_right _ _)
  obtain ⟨Ω, mΩ, P, hPY₀, hPγ, hPδ⟩ :=
    exists_onePointProcess coordGame Y₀ hY₀_herm γ δ hδ_pos hδ_safe
  have hinit_P : ∀ ω, P.primalSeq ω 0 ∈ U := fun ω ↦ by
    have heq : P.primalSeq ω 0 = jointMmwMap Y₀ := PiLp.ext fun i ↦ by
      rw [OnePointProcess.primalSeq_def, mmwPrimalSeq_apply, mmwDualSeq_zero, hPY₀,
        jointMmwMap_apply]
    rwa [heq]
  have hprob := hmain P hPγ hPδ hinit_P
  have hnotZS : ¬ coordGame.IsZeroSum := by
    intro hzs
    have h0 := QuantumGame.IsZeroSum.apply _ hzs coordStar
    have hpay0 : coordGame.expectedPayoff 0 coordStar = 1 := by
      rw [coordGame_expectedPayoff 0 (Or.inl (isHermitian_pureStateDensity zeroKet))]
      simp [coordStar, pureStateDensity_apply, zeroKet]
    have hpay1 : coordGame.expectedPayoff 1 coordStar = 1 := by
      rw [coordGame_expectedPayoff 1 (Or.inl (isHermitian_pureStateDensity zeroKet))]
      simp [coordStar, pureStateDensity_apply, zeroKet]
    linarith
  have hnontriv : ∃ X Y : JointMatrix (fun _ : Fin 2 ↦ Fin 2),
      X ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2) ∧
      Y ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2) ∧
      coordGame.expectedPayoff 0 X ≠ coordGame.expectedPayoff 0 Y := by
    let oneKet : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (Pi.single 1 (1 : ℂ))
    have hone : ‖oneKet‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg oneKet), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [oneKet]
    let Y : JointMatrix (fun _ : Fin 2 ↦ Fin 2) := WithLp.toLp 2 fun _ ↦ pureStateDensity oneKet
    refine ⟨coordStar, Y, coordStar_mem,
      mem_jointSpectraplex_of_forall fun _ ↦ isDensityMatrix_pureStateDensity_iff.mpr hone, ?_⟩
    rw [coordGame_expectedPayoff 0 (Or.inl (isHermitian_pureStateDensity zeroKet)),
      coordGame_expectedPayoff 0 (Or.inl (isHermitian_pureStateDensity oneKet))]
    simp [coordStar, Y, pureStateDensity_apply, zeroKet, oneKet]
  refine ⟨coordGame, coordStar, U, Y₀, Ω, mΩ, P, coordGame_isVariationallyStable, hnotZS,
    hnontriv, hU_nhds, hY₀_herm, hY₀_U, hY₀_ball, hPY₀, hinit_P,
    congrFun hPγ, congrFun hPδ, ?_⟩
  linarith

end Witness

end Papers.arxiv_2311_02423
