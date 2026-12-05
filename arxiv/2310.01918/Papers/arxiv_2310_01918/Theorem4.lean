module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiming Jiang, Johann A. Gagnon-Bartsch,
   Terence P. Speed, "Building A Theoretical Foundation for Combining Negative Controls and
   Replicates", arXiv:2310.01918 (v2), https://arxiv.org/abs/2310.01918. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_01918.Theorem2
public import Papers.arxiv_2310_01918.Theorem3

/-!
# Theorem 4: Consistency of Data-Driven Dimension Selection (`k̂`)

Formalizes Section 3.2 (`Theorem 4` and the practical recommendation `K = m - s`) of
`aism.tex` (`arXiv:2310.01918v2`, repaired with `m / (λ_m n) → 0`
and `ξ_c ξ_cᵀ > 0` w.p. → 1). Combines Corollary 1 (`k₀ ≤ k̂` w.p. → 1), `k̂ ≤ K ≤ m - s`, and the
uniform over-fitted approximation in Theorem 3 via the reusable filter/measure bridge
`approxUnwantedVariation_of_uniform_and_random_range`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2310_01918

/-! ### 1. Uniform-Range Random-Index Bridge -/

section UniformRandomBridge

/-- General filter/measure bridge from uniform approximation over `k_lo ≤ k ≤ k_hi q` and
eventual in-range random selection `k_lo ≤ k_hat q ω ≤ k_hi q` with probability tending to `1` to
`ApproxUnwantedVariation` for the selected estimator `Est q ω (k_hat q ω)`. -/
theorem approxUnwantedVariation_of_uniform_and_random_range {ι : Type*} {Ω : ι → Type*}
    [∀ q, MeasurableSpace (Ω q)] {μ : ∀ q, Measure (Ω q)} [∀ q, IsFiniteMeasure (μ q)]
    {l : Filter ι} {m n : ι → ℕ}
    {Est : ∀ q, Ω q → ℕ → Matrix (Fin (m q)) (Fin (n q)) ℝ}
    {Target : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (n q)) ℝ}
    {k_lo : ℕ} {k_hi : ι → ℕ} {k_hat : ∀ q, Ω q → ℕ}
    (h_unif : ∀ δ : ℝ, 0 < δ → WithProbTendstoOne μ l fun q ω ↦
      ∀ k, k_lo ≤ k → k ≤ k_hi q → ‖Est q ω k - Target q ω‖ ≤ δ * ‖Target q ω‖)
    (h_range : WithProbTendstoOne μ l fun q ω ↦ k_lo ≤ k_hat q ω ∧ k_hat q ω ≤ k_hi q) :
    ApproxUnwantedVariation μ l (fun q ω ↦ Est q ω (k_hat q ω)) Target := by
  rw [approxUnwantedVariation_def]
  intro δ hδ
  exact ((h_unif δ hδ).and h_range).mono
    (Eventually.of_forall fun q ω ⟨hunif, hlo, hhi⟩ ↦ hunif (k_hat q ω) hlo hhi)

end UniformRandomBridge

/-! ### 2. Main Theorem 4 and Fixed-`K` / Maximal-`K` Specializations -/

section MainTheorem4

variable {ι : Type*} {Ω : ι → Type*} [∀ q, MeasurableSpace (Ω q)] {μ : ∀ q, Measure (Ω q)}
  {l : Filter ι} {k₀ : ℕ} {m s p n n_c : ι → ℕ}
  {M : ∀ q, Matrix (Fin (m q)) (Fin (s q)) ℝ} {mu : ∀ q, Matrix (Fin 1) (Fin (n q)) ℝ}
  {X : ∀ q, Matrix (Fin (s q)) (Fin (p q)) ℝ} {beta : ∀ q, Matrix (Fin (p q)) (Fin (n q)) ℝ}
  {W : ∀ q, Matrix (Fin (m q)) (Fin k₀) ℝ} {α : ∀ q, Ω q → Matrix (Fin k₀) (Fin (n q)) ℝ}
  {ε Y : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (n q)) ℝ}
  {U : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (m q)) ℝ} {d : ∀ q, Ω q → Fin (m q) → ℝ}
  {Sigma : Matrix (Fin k₀) (Fin k₀) ℝ} {M₄ : ℝ}
  (hk₀ : 0 < k₀) (hnc_le : ∀ q, n_c q ≤ n q)
  (hnc_pos : ∃ c_nc > 0, ∀ᶠ q in l, c_nc * (n q : ℝ) ≤ (n_c q : ℝ))
  (hM : ∀ q, IsMappingMatrix (M q)) (hn : Tendsto n l atTop)
  (hms : Tendsto (fun q ↦ m q - s q) l atTop) (hW_orth : ∀ᶠ q in l, (onesCol (m q))ᵀ * W q = 0)
  (hW_cond1 : ∃ C_W > 0, ∀ᶠ q in l,
    lambdaMaxTotal hk₀ (W q) ≤ C_W * lambdaMinWithin hk₀ (hM q) (W q))
  (hW_cond2 : Tendsto (fun q ↦ lambdaMinWithin hk₀ (hM q) (W q)) l atTop)
  (hSigma : Sigma.PosDef) (hα : ∀ᶠ q in l, IsZeroMeanCovFourthMomentCols (α q) (μ q) Sigma M₄)
  (hβ_nc : ∀ᶠ q in l, negControlSubmatrix (hnc_le q) (beta q) = 0)
  (hU : ∀ᶠ q in l, ∀ ω, IsRuvEigendecomp
    (repPerp (M q) * Y q ω * (Y q ω)ᵀ * repPerp (M q)) (U q ω) (d q ω))

section GeneralNoiseMain

variable (hε_op : IsLittleOInProb μ l (fun q ω ↦ ‖ε q ω‖)
    (fun q ↦ Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))))
  (hY : ∀ᶠ q in l, ∀ ω, Y q ω = onesCol (m q) * mu q + M q * X q * beta q + W q * α q ω + ε q ω)
  (hxic_pd : WithProbTendstoOne μ l fun q ω ↦
    ((W q * negControlSubmatrix (hnc_le q) (α q ω) + negControlSubmatrix (hnc_le q) (ε q ω)) *
     (W q * negControlSubmatrix (hnc_le q) (α q ω) +
       negControlSubmatrix (hnc_le q) (ε q ω))ᵀ).PosDef)
  (hadd_cond : IsBigOInProb μ l (fun q ω ↦
    let ξ_c := W q * negControlSubmatrix (hnc_le q) (α q ω) +
      negControlSubmatrix (hnc_le q) (ε q ω)
    let ξ_d := W q * nonControlSubmatrix (hnc_le q) (α q ω) +
      nonControlSubmatrix (hnc_le q) (ε q ω)
    ‖(CFC.sqrt (ξ_c * ξ_cᵀ))⁻¹ * (ξ_d * ξ_dᵀ) * (CFC.sqrt (ξ_c * ξ_cᵀ))⁻¹‖) (fun _ ↦ 1))
include hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc hU hε_op hY
  hxic_pd hadd_cond

/-- **Theorem 4 (general noise)**: under general noise `‖ε‖ = o_P(√(λ_m n))`, `(17)`,
`ξ_c ξ_cᵀ > 0` w.p. → `1`, and `k₀ ≤ K ≤ m - s` eventually, any maximizer `k_hat` of
`frobNormSq (ruvEstimate ...)` over `1 ≤ k ≤ K` satisfies `ApproxUnwantedVariation`. -/
theorem theorem4_random_k_hat_general_noise [∀ q, IsProbabilityMeasure (μ q)]
    {K : ι → ℕ} (hK : ∀ᶠ q in l, k₀ ≤ K q ∧ K q ≤ m q - s q) {k_hat : ∀ q, Ω q → ℕ}
    (hk_hat : WithProbTendstoOne μ l fun q ω ↦
      IsRuvDimMaximizer (hnc_le q) (U q ω) (Y q ω) (K q) (k_hat q ω)) :
    ApproxUnwantedVariation μ l
      (fun q ω ↦ ruvEstimate (hnc_le q) (U q ω) (k_hat q ω) (Y q ω)) (fun q ω ↦ W q * α q ω) := by
  have hk_ge : WithProbTendstoOne μ l fun q ω ↦ k₀ ≤ k_hat q ω :=
    corollary1_k_hat_ge_k0_general_noise hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1
      hW_cond2 hSigma hα hβ_nc hU hε_op hY (hK.mono fun _ h ↦ h.1) hk_hat
  have hk_le : WithProbTendstoOne μ l fun q ω ↦ k_hat q ω ≤ m q - s q :=
    hk_hat.mono (hK.mono fun _ hq _ hmax ↦
      ((isRuvDimMaximizer_iff _ _ _ _ _).mp hmax).2.1.trans hq.2)
  exact approxUnwantedVariation_of_uniform_and_random_range
    (theorem3_uniform_ge_k0_general_noise hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1
      hW_cond2 hSigma hα hβ_nc hU hε_op hY hxic_pd hadd_cond)
    (hk_ge.and hk_le)

end GeneralNoiseMain

section IIDMain

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
  {X₀ : Ω₀ → ℝ} (hm_rate : Tendsto (fun q ↦ (m q : ℝ) /
    (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))) l (𝓝 0))
  (hX₀_meas : AEStronglyMeasurable X₀ μ₀) (hX₀_mean : ∫ x, X₀ x ∂μ₀ = 0)
  (hX₀_int4 : Integrable (fun x ↦ (X₀ x) ^ 4) μ₀)
  (hε : ∀ᶠ q in l, IsIIDZeroMeanFourthMomentEntries (μ q) (ε q))
  (hε_id : ∀ᶠ q in l, ∀ i j, IdentDistrib (fun ω ↦ ε q ω i j) X₀ (μ q) μ₀)
  (hY : ∀ᶠ q in l, ∀ ω, Y q ω = onesCol (m q) * mu q + M q * X q * beta q + W q * α q ω + ε q ω)
  (hxic_pd : WithProbTendstoOne μ l fun q ω ↦
    ((W q * negControlSubmatrix (hnc_le q) (α q ω) + negControlSubmatrix (hnc_le q) (ε q ω)) *
     (W q * negControlSubmatrix (hnc_le q) (α q ω) +
       negControlSubmatrix (hnc_le q) (ε q ω))ᵀ).PosDef)
  (hadd_cond : IsBigOInProb μ l (fun q ω ↦
    let ξ_c := W q * negControlSubmatrix (hnc_le q) (α q ω) +
      negControlSubmatrix (hnc_le q) (ε q ω)
    let ξ_d := W q * nonControlSubmatrix (hnc_le q) (α q ω) +
      nonControlSubmatrix (hnc_le q) (ε q ω)
    ‖(CFC.sqrt (ξ_c * ξ_cᵀ))⁻¹ * (ξ_d * ξ_dᵀ) * (CFC.sqrt (ξ_c * ξ_cᵀ))⁻¹‖) (fun _ ↦ 1))
include hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc hU hm_rate
  hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY hxic_pd hadd_cond

/-- **Theorem 4 (`aism.tex` Section 3.2, repaired with `m / (λ_m n) → 0` and `ξ_c ξ_cᵀ > 0`)**:
under the conditions of Theorem 3 and `k₀ ≤ K ≤ m - s` eventually, any maximizer `k_hat` of
`frobNormSq (ruvEstimate ...)` over `1 ≤ k ≤ K` satisfies `ApproxUnwantedVariation`. -/
theorem theorem4_random_k_hat [∀ q, IsProbabilityMeasure (μ q)]
    {K : ι → ℕ} (hK : ∀ᶠ q in l, k₀ ≤ K q ∧ K q ≤ m q - s q) {k_hat : ∀ q, Ω q → ℕ}
    (hk_hat : WithProbTendstoOne μ l fun q ω ↦
      IsRuvDimMaximizer (hnc_le q) (U q ω) (Y q ω) (K q) (k_hat q ω)) :
    ApproxUnwantedVariation μ l
      (fun q ω ↦ ruvEstimate (hnc_le q) (U q ω) (k_hat q ω) (Y q ω)) (fun q ω ↦ W q * α q ω) :=
  theorem4_random_k_hat_general_noise hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2
    hSigma hα hβ_nc hU (opNorm_eps_isLittleOInProb_of_iid hk₀ hM hX₀_meas hX₀_mean hX₀_int4 hε
      hε_id hW_cond2 hn hm_rate) hY hxic_pd hadd_cond hK hk_hat

/-- Theorem 4 specialized to the canonical maximizer `ruvDimHat`. -/
theorem theorem4_ruvDimHat [∀ q, IsProbabilityMeasure (μ q)]
    {K : ι → ℕ} (hK : ∀ᶠ q in l, k₀ ≤ K q ∧ K q ≤ m q - s q) :
    ApproxUnwantedVariation μ l
      (fun q ω ↦ ruvEstimate (hnc_le q) (U q ω) (ruvDimHat (hnc_le q) (U q ω) (Y q ω) (K q))
        (Y q ω))
      (fun q ω ↦ W q * α q ω) :=
  theorem4_random_k_hat hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc
    hU hm_rate hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY hxic_pd hadd_cond hK
    (WithProbTendstoOne.eventually_forall (hK.mono fun q hq ω ↦
      ruvDimHat_isRuvDimMaximizer (hnc_le q) (U q ω) (Y q ω) (hk₀.trans_le hq.1)))

/-- **Theorem 4 (fixed `K ≥ k₀`)**: for any fixed search upper bound `K ≥ k₀`, any maximizer
`k_hat` of `frobNormSq (ruvEstimate ...)` over `1 ≤ k ≤ K` satisfies `ApproxUnwantedVariation`. -/
theorem theorem4_fixed_K [∀ q, IsProbabilityMeasure (μ q)] {K : ℕ} (hK : k₀ ≤ K)
    {k_hat : ∀ q, Ω q → ℕ} (hk_hat : WithProbTendstoOne μ l fun q ω ↦
      IsRuvDimMaximizer (hnc_le q) (U q ω) (Y q ω) K (k_hat q ω)) :
    ApproxUnwantedVariation μ l
      (fun q ω ↦ ruvEstimate (hnc_le q) (U q ω) (k_hat q ω) (Y q ω)) (fun q ω ↦ W q * α q ω) :=
  theorem4_random_k_hat hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc
    hU hm_rate hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY hxic_pd hadd_cond
    ((hms.eventually (eventually_ge_atTop K)).mono fun _ hq ↦ ⟨hK, hq⟩) hk_hat

/-- Theorem 4 (fixed `K ≥ k₀`) specialized to the canonical maximizer `ruvDimHat`. -/
theorem theorem4_ruvDimHat_fixed_K [∀ q, IsProbabilityMeasure (μ q)] {K : ℕ} (hK : k₀ ≤ K) :
    ApproxUnwantedVariation μ l
      (fun q ω ↦ ruvEstimate (hnc_le q) (U q ω) (ruvDimHat (hnc_le q) (U q ω) (Y q ω) K)
        (Y q ω))
      (fun q ω ↦ W q * α q ω) :=
  theorem4_ruvDimHat hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc hU
    hm_rate hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY hxic_pd hadd_cond
    ((hms.eventually (eventually_ge_atTop K)).mono fun _ hq ↦ ⟨hK, hq⟩)

/-- **Theorem 4 (maximal `K = m - s`, `aism.tex` Section 3.2)**: using the maximal search upper
bound `K q = m q - s q`, any maximizer `k_hat` satisfies `ApproxUnwantedVariation`. -/
theorem theorem4_k_max [∀ q, IsProbabilityMeasure (μ q)] {k_hat : ∀ q, Ω q → ℕ}
    (hk_hat : WithProbTendstoOne μ l fun q ω ↦
      IsRuvDimMaximizer (hnc_le q) (U q ω) (Y q ω) (m q - s q) (k_hat q ω)) :
    ApproxUnwantedVariation μ l
      (fun q ω ↦ ruvEstimate (hnc_le q) (U q ω) (k_hat q ω) (Y q ω)) (fun q ω ↦ W q * α q ω) :=
  theorem4_random_k_hat hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc
    hU hm_rate hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY hxic_pd hadd_cond
    ((hms.eventually (eventually_ge_atTop k₀)).mono fun _ hq ↦ ⟨hq, le_rfl⟩) hk_hat

/-- Theorem 4 (maximal `K = m - s`) specialized to the canonical maximizer `ruvDimHat`. -/
theorem theorem4_ruvDimHat_k_max [∀ q, IsProbabilityMeasure (μ q)] :
    ApproxUnwantedVariation μ l
      (fun q ω ↦ ruvEstimate (hnc_le q) (U q ω)
        (ruvDimHat (hnc_le q) (U q ω) (Y q ω) (m q - s q)) (Y q ω))
      (fun q ω ↦ W q * α q ω) :=
  theorem4_ruvDimHat hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc hU
    hm_rate hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY hxic_pd hadd_cond
    ((hms.eventually (eventually_ge_atTop k₀)).mono fun _ hq ↦ ⟨hq, le_rfl⟩)

end IIDMain

end MainTheorem4

end Papers.arxiv_2310_01918
