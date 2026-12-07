module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuanqiang Zhao, Lei Zhang, Benchi Zhao, Xin
   Wang, "Power of quantum measurement in simulating unphysical operations", arXiv:2309.09963
   (v2), https://arxiv.org/abs/2309.09963, DOI:
   https://doi.org/10.1103/PhysRevResearch.7.013334. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.DiamondNormSDP
public import Papers.arxiv_2309_09963.TwistedChannel

/-!
# Diamond Norm as the Simulation Cost and Absolute Robustness

Formalization of the simulation-cost optimality theorem and resource-theoretic robustness
equivalence from Xuanqiang Zhao, Lei Zhang, Benchi Zhao, and Xin Wang, *"Power of quantum
measurement in simulating unphysical operations"*, `arXiv:2309.09963` (`v1`), Phys. Rev. Research 7,
013334 (2025).

## Main declarations

- `Papers.arxiv_2309_09963.simulationCost`,
  `Papers.arxiv_2309_09963.simulationCost_def`,
  `Papers.arxiv_2309_09963.simulationCost_nonneg`,
  `Papers.arxiv_2309_09963.simulationCost_le_of_eq_smul`,
  `Papers.arxiv_2309_09963.IsTwistedChannel.simulationCost_le_one`,
  `Papers.arxiv_2309_09963.QuantumChannel.IsCPTP.simulationCost_eq_one`:
  twisted-channel simulation cost $\gamma_{\mathrm{TC}}(\mathcal{E})$, nonnegativity, upper
  bounds, and unit cost of quantum channels.
- `Papers.arxiv_2309_09963.simulationCost_eq_diamondSDPVal`,
  `Papers.arxiv_2309_09963.simulationCost_eq_diamondNorm`,
  `Papers.arxiv_2309_09963.exists_optimal_twistedChannel`:
  Choi SDP formulation $\gamma_{\mathrm{TC}}(\mathcal{E}) = \mathrm{diamondSDPVal}(\mathcal{E})$,
  equality with the diamond norm $\gamma_{\mathrm{TC}}(\mathcal{E}) = \|\mathcal{E}\|_\diamond$,
  and attainment by an optimal twisted channel.
- `Papers.arxiv_2309_09963.absoluteRobustness`,
  `Papers.arxiv_2309_09963.absoluteRobustness_def`,
  `Papers.arxiv_2309_09963.absoluteRobustness_nonneg`,
  `Papers.arxiv_2309_09963.absoluteRobustness_eq_max_zero`,
  `Papers.arxiv_2309_09963.absoluteRobustness_eq_of_one_le_diamondNorm`,
  `Papers.arxiv_2309_09963.absoluteRobustness_eq_of_isTracePreserving`:
  absolute robustness $R(\mathcal{E})$ and
  `\label{prop:robustness_and_diamond}`, proving
  $R(\mathcal{E}) = \max(0, (\|\mathcal{E}\|_\diamond - 1)/2)$ for all Hermitian-preserving maps
  and $R(\mathcal{E}) = (\|\mathcal{E}\|_\diamond - 1)/2$ whenever $\|\mathcal{E}\|_\diamond \ge 1$
  (in particular for all trace-preserving maps).
- `Papers.arxiv_2309_09963.simulationCost_transposeMap_fin_two`,
  `Papers.arxiv_2309_09963.absoluteRobustness_transposeMap_fin_two`,
  `Papers.arxiv_2309_09963.counterexample_robustness_prop_scaled_transpose_fin_two`,
  `Papers.arxiv_2309_09963.counterexample_robustness_prop_scaled_id_fin_two`,
  `Papers.arxiv_2309_09963.counterexample_robustness_prop_zero_fin_two`:
  qubit transposition witnesses ($\gamma_{\mathrm{TC}} = 2$, $R = 1/2$) and nonzero unphysical
  ($\frac{1}{3} T_{M_2(\mathbb{C})}$), nonzero CPTN ($\frac{1}{2} \mathrm{id}_{M_2(\mathbb{C})}$),
  and zero-map counterexamples showing why the boundary condition $\|\mathcal{E}\|_\diamond \ge 1$
  is necessary for $R(\mathcal{E}) = (\|\mathcal{E}\|_\diamond - 1)/2$.

## Source correspondence

Formalized from `manuscript.tex` (`arXiv:2309.09963v2`):
- Simulation cost $\gamma_{\mathrm{TC}}$ (lines 167–170): `simulationCost`, `simulationCost_def`,
  `simulationCost_nonneg`, `simulationCost_le_of_eq_smul`.
- Theorem 3 (`\label{theorem:diamond_norm}`, lines 187–198 & 334–371):
  `simulationCost_eq_diamondSDPVal`, `simulationCost_eq_diamondNorm`,
  `exists_optimal_twistedChannel`.
- Absolute robustness $R(\mathcal{E})$ (`\label{eq:robustness_def}`, lines 206–209 & 374–377):
  `absoluteRobustness`, `absoluteRobustness_def`, `absoluteRobustness_nonneg`.
- Appendix B, Proposition 6 (`\label{prop:robustness_and_diamond}`, lines 211–213 & 380–398):
  `absoluteRobustness_eq_max_zero`, `absoluteRobustness_eq_of_one_le_diamondNorm`,
  `absoluteRobustness_eq_of_isTracePreserving`.

## Formalization Notes

See `README.md#formalization-notes` for the boundary condition $\|\mathcal{E}\|_\diamond \ge 1$
(or $\lambda \ge 0$ clipping $R(\mathcal{E}) = \max(0, (\|\mathcal{E}\|_\diamond - 1)/2)$) in
`\label{prop:robustness_and_diamond}` (lines 212 & 380–398), witnessed on $M_2(\mathbb{C})$ by
`counterexample_robustness_prop_scaled_transpose_fin_two` and
`counterexample_robustness_prop_scaled_id_fin_two`.
-/

@[expose] public section

noncomputable section

open PaperLib
open scoped ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2309_09963

/-! ### Section 1: Twisted-Channel Simulation Cost -/

section SimulationCostDefs

/-- The twisted-channel simulation cost $\gamma_{\mathrm{TC}}(\mathcal{E})$ of a linear map
$\mathcal{E} : M_A(\mathbb{C}) \to M_B(\mathbb{C})$, defined as the infimum of $\alpha \ge 0$ such
that $\mathcal{E} = \alpha \mathcal{T}$ for some twisted channel $\mathcal{T}$. -/
def simulationCost {A B : Type*} [Fintype A] [Fintype B]
    (E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧ ∃ T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ,
    IsTwistedChannel T ∧ E = α • T}

/-- Explicit infimum characterization of `simulationCost`. -/
theorem simulationCost_def {A B : Type*} [Fintype A] [Fintype B]
    (E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    simulationCost E = sInf {α : ℝ | 0 ≤ α ∧ ∃ T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ,
      IsTwistedChannel T ∧ E = α • T} := rfl

private lemma bddBelow_simulationCost_set {A B : Type*} [Fintype A] [Fintype B]
    (E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    BddBelow {α : ℝ | 0 ≤ α ∧ ∃ T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ,
      IsTwistedChannel T ∧ E = α • T} :=
  ⟨0, fun _ h ↦ h.1⟩

private lemma nonempty_simulationCost_set {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    {E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hE : QuantumChannel.IsHermitianPreserving E) :
    {α : ℝ | 0 ≤ α ∧ ∃ T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ,
      IsTwistedChannel T ∧ E = α • T}.Nonempty := by
  obtain ⟨α, T, hα, hT, hET⟩ :=
    (exists_nonneg_smul_twistedChannel_iff_isHermitianPreserving E).mpr hE
  exact ⟨α, hα, T, hT, hET⟩

/-- The twisted-channel simulation cost is always nonnegative. -/
theorem simulationCost_nonneg {A B : Type*} [Fintype A] [Fintype B]
    (E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    0 ≤ simulationCost E := by
  rw [simulationCost_def]
  exact Real.sInf_nonneg fun _ h ↦ h.1

/-- Any decomposition $\mathcal{E} = \alpha \mathcal{T}$ with $\alpha \ge 0$ and $\mathcal{T}$ a
twisted channel upper-bounds `simulationCost E` by $\alpha$. -/
theorem simulationCost_le_of_eq_smul {A B : Type*} [Fintype A] [Fintype B]
    {E T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {α : ℝ}
    (hα : 0 ≤ α) (hT : IsTwistedChannel T) (hE : E = α • T) :
    simulationCost E ≤ α := by
  rw [simulationCost_def]
  exact csInf_le (bddBelow_simulationCost_set E) ⟨hα, T, hT, hE⟩

/-- Every twisted channel has simulation cost at most $1$. -/
theorem IsTwistedChannel.simulationCost_le_one {A B : Type*} [Fintype A] [Fintype B]
    {T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hT : IsTwistedChannel T) :
    simulationCost T ≤ 1 :=
  simulationCost_le_of_eq_smul zero_le_one hT (one_smul ℝ T).symm

end SimulationCostDefs

/-! ### Section 2: Choi SDP Equivalence and Diamond-Norm Optimality -/

section DiamondNormIsCost

private lemma psd_eq_zero_of_trace_re_eq_zero {n : Type*} [Fintype n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (htr : M.trace.re = 0) :
    M = 0 := by
  classical
  have hdiag : ∀ i : n, (M i i).re = 0 := by
    have hnonneg : ∀ i ∈ (Finset.univ : Finset n), 0 ≤ (M i i).re := fun i _ ↦
      (Complex.nonneg_iff.mp (hM.diag_nonneg (i := i))).1
    have hsum : ∑ i ∈ (Finset.univ : Finset n), (M i i).re = 0 := by
      simpa [Matrix.trace, Complex.re_sum] using htr
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
  ext i j
  have hMii : M i i = 0 := by
    have him : (M i i).im = 0 := (Complex.nonneg_iff.mp (hM.diag_nonneg (i := i))).2.symm
    exact Complex.ext (hdiag i) him
  have hMjj : M j j = 0 := by
    have him : (M j j).im = 0 := (Complex.nonneg_iff.mp (hM.diag_nonneg (i := j))).2.symm
    exact Complex.ext (hdiag j) him
  have hji : M j i = star (M i j) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hM.isHermitian.eq j) i).symm
  let v : n →₀ ℂ := Finsupp.single i (1 : ℂ) + Finsupp.single j (-star (M i j))
  have h0 : 0 ≤ (v.sum fun p xp ↦ v.sum fun q xq ↦ star xp * M p q * xq).re :=
    (Complex.nonneg_iff.mp (hM.2 v)).1
  have hsum_eq : (v.sum fun p xp ↦ v.sum fun q xq ↦ star xp * M p q * xq) =
      M i j * (-star (M i j)) + (-M i j) * star (M i j) := by
    have h1 : (v.sum fun p xp ↦ v.sum fun q xq ↦ star xp * M p q * xq) =
        ∑ p : n, ∑ q : n, star (v p) * M p q * v q := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    rw [h1]
    simp only [v, Finsupp.add_apply, Finsupp.single_apply, star_add, apply_ite star,
      star_one, star_zero, star_neg, star_star, add_mul, mul_add, Finset.sum_add_distrib,
      ite_mul, zero_mul, one_mul, mul_ite, mul_zero, mul_one,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hMii, hMjj, hji]
    ring
  rw [hsum_eq] at h0
  have hmul : (M i j * (-star (M i j)) + (-M i j) * star (M i j)).re =
      -2 * ‖M i j‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.add_re, Complex.mul_re]
    ring
  rw [hmul] at h0
  have hnorm0 : ‖M i j‖ = 0 := by nlinarith [norm_nonneg (M i j)]
  exact norm_eq_zero.mp hnorm0

private lemma isTwistedChannel_of_choi_decomp_pos {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A]
    {E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    {Mplus Mminus : Matrix (A × B) (A × B) ℂ} {α : ℝ}
    (hMp : Mplus.PosSemidef) (hMm : Mminus.PosSemidef)
    (hJ : QuantumChannel.choiMatrix E = Mplus - Mminus)
    (hpt : Matrix.partialTraceRight (Mplus + Mminus) = α • (1 : Matrix A A ℂ))
    (hα : 0 < α) :
    ∃ T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ, IsTwistedChannel T ∧ E = α • T := by
  have hinv_pos : 0 < α⁻¹ := inv_pos.mpr hα
  let Pplus : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ :=
    QuantumChannel.choiEquiv.symm (α⁻¹ • Mplus)
  let Pminus : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ :=
    QuantumChannel.choiEquiv.symm (α⁻¹ • Mminus)
  have hPp_choi : QuantumChannel.choiMatrix Pplus = α⁻¹ • Mplus :=
    QuantumChannel.choiEquiv.apply_symm_apply _
  have hPm_choi : QuantumChannel.choiMatrix Pminus = α⁻¹ • Mminus :=
    QuantumChannel.choiEquiv.apply_symm_apply _
  have hsum_pt : Matrix.partialTraceRight (α⁻¹ • Mplus + α⁻¹ • Mminus) =
      (1 : Matrix A A ℂ) := by
    rw [← smul_add, Matrix.partialTraceRight_smul, hpt, smul_smul, inv_mul_cancel₀ hα.ne',
      one_smul]
  have hPp_cptn : QuantumChannel.IsCPTN Pplus := by
    rw [QuantumChannel.isCPTN_iff_choiMatrix, hPp_choi]
    refine ⟨hMp.smul hinv_pos.le, ?_⟩
    have hdiff : (1 : Matrix A A ℂ) - Matrix.partialTraceRight (α⁻¹ • Mplus) =
        Matrix.partialTraceRight (α⁻¹ • Mminus) := by
      rw [← hsum_pt, Matrix.partialTraceRight_add, add_sub_cancel_left]
    rw [hdiff]
    exact (hMm.smul hinv_pos.le).partialTraceRight
  have hPm_cptn : QuantumChannel.IsCPTN Pminus := by
    rw [QuantumChannel.isCPTN_iff_choiMatrix, hPm_choi]
    refine ⟨hMm.smul hinv_pos.le, ?_⟩
    have hdiff : (1 : Matrix A A ℂ) - Matrix.partialTraceRight (α⁻¹ • Mminus) =
        Matrix.partialTraceRight (α⁻¹ • Mplus) := by
      rw [← hsum_pt, Matrix.partialTraceRight_add, add_sub_cancel_right]
    rw [hdiff]
    exact (hMp.smul hinv_pos.le).partialTraceRight
  have hPsum_cptp : QuantumChannel.IsCPTP (Pplus + Pminus) := by
    rw [QuantumChannel.isCPTP_iff_choiMatrix, QuantumChannel.choiMatrix_add, hPp_choi, hPm_choi]
    exact ⟨(hMp.smul hinv_pos.le).add (hMm.smul hinv_pos.le), hsum_pt⟩
  refine ⟨Pplus - Pminus,
    (isTwistedChannel_iff_exists_cpn _).mpr ⟨Pplus, Pminus, hPp_cptn, hPm_cptn, hPsum_cptp, rfl⟩,
    ?_⟩
  apply QuantumChannel.choiEquiv.injective
  simp only [QuantumChannel.choiEquiv_apply, QuantumChannel.choiMatrix_real_smul,
    QuantumChannel.choiMatrix_sub, hPp_choi, hPm_choi, hJ]
  rw [← smul_sub, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]

/-- **Choi SDP formulation of the simulation cost**: for any Hermitian-preserving linear map
$\mathcal{E} : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ with $A, B$ nonempty,
$\gamma_{\mathrm{TC}}(\mathcal{E}) = \mathrm{diamondSDPVal}(\mathcal{E})$. -/
theorem simulationCost_eq_diamondSDPVal {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hE : QuantumChannel.IsHermitianPreserving E) :
    simulationCost E = QuantumChannel.diamondSDPVal E := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  refine le_antisymm ?_ ?_
  · obtain ⟨α₀, Mplus₀, Mminus₀, _, hMp₀, hMm₀, hJ₀, hpt₀⟩ :=
      hE.exists_choi_posSemidef_decomp
    rw [QuantumChannel.diamondSDPVal_def]
    refine le_csInf ⟨α₀, Mplus₀, Mminus₀, hMp₀, hMm₀, hJ₀, hpt₀⟩ ?_
    rintro α ⟨Mplus, Mminus, hMp, hMm, hJ, hpt⟩
    have hpsd_pt : (α • (1 : Matrix A A ℂ)).PosSemidef := hpt ▸ (hMp.add hMm).partialTraceRight
    have hα_nn : 0 ≤ α := by
      have hd := (Complex.nonneg_iff.mp (hpsd_pt.diag_nonneg (i := a₀))).1
      simpa [Complex.real_smul] using hd
    rcases eq_or_lt_of_le hα_nn with rfl | hα_pos
    · have htr0 : (Mplus + Mminus).trace.re = 0 := by
        have htr : (Mplus + Mminus).trace = 0 := by
          rw [← Matrix.trace_partialTraceRight (Mplus + Mminus), hpt, zero_smul, Matrix.trace_zero]
        simp [htr]
      have hsum0 : Mplus + Mminus = 0 := psd_eq_zero_of_trace_re_eq_zero (hMp.add hMm) htr0
      have hMp0 : Mplus = 0 := by
        refine psd_eq_zero_of_trace_re_eq_zero hMp (le_antisymm ?_
          (Complex.nonneg_iff.mp hMp.trace_nonneg).1)
        have hle : Mplus.trace.re ≤ (Mplus + Mminus).trace.re := by
          rw [Matrix.trace_add, Complex.add_re]
          linarith [(Complex.nonneg_iff.mp hMm.trace_nonneg).1]
        simpa [hsum0] using hle
      have hMm0 : Mminus = 0 := by simpa [hMp0] using hsum0
      have hE0 : E = 0 := by
        apply QuantumChannel.choiEquiv.injective
        simp [hJ, hMp0, hMm0]
      obtain ⟨T₀, hT₀⟩ := exists_isTwistedChannel (A := A) (B := B)
      exact simulationCost_le_of_eq_smul le_rfl hT₀ (by simp [hE0])
    · obtain ⟨T, hT, hET⟩ := isTwistedChannel_of_choi_decomp_pos hMp hMm hJ hpt hα_pos
      exact simulationCost_le_of_eq_smul hα_nn hT hET
  · have hbdd : BddBelow {α : ℝ | ∃ Mplus Mminus : Matrix (A × B) (A × B) ℂ,
        Mplus.PosSemidef ∧ Mminus.PosSemidef ∧ QuantumChannel.choiMatrix E = Mplus - Mminus ∧
          Matrix.partialTraceRight (Mplus + Mminus) = α • (1 : Matrix A A ℂ)} := by
      refine ⟨0, ?_⟩
      rintro β ⟨Mplus, Mminus, hMp, hMm, _, hpt⟩
      have hpsd := hpt ▸ (hMp.add hMm).partialTraceRight
      simpa [Complex.real_smul] using (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := a₀))).1
    rw [simulationCost_def]
    refine le_csInf (nonempty_simulationCost_set hE) ?_
    rintro α ⟨hα, T, hT, rfl⟩
    obtain ⟨Pplus, Pminus, hPp, hPm, hPsum, rfl⟩ := (isTwistedChannel_iff_exists_cpn T).mp hT
    obtain ⟨hCp_psd, _⟩ := (QuantumChannel.isCPTN_iff_choiMatrix Pplus).mp hPp
    obtain ⟨hCm_psd, _⟩ := (QuantumChannel.isCPTN_iff_choiMatrix Pminus).mp hPm
    have hPsum_pt : Matrix.partialTraceRight (QuantumChannel.choiMatrix (Pplus + Pminus)) =
        (1 : Matrix A A ℂ) :=
      (QuantumChannel.isTracePreserving_iff_partialTraceRight_choiMatrix _).mp hPsum.2
    rw [QuantumChannel.diamondSDPVal_def]
    refine csInf_le hbdd
      ⟨α • QuantumChannel.choiMatrix Pplus, α • QuantumChannel.choiMatrix Pminus,
        hCp_psd.smul hα, hCm_psd.smul hα, ?_, ?_⟩
    · simp [QuantumChannel.choiMatrix_real_smul, QuantumChannel.choiMatrix_sub, smul_sub]
    · rw [← smul_add, ← QuantumChannel.choiMatrix_add, Matrix.partialTraceRight_smul, hPsum_pt]

/-- **Diamond norm equals the simulation cost**: for any Hermitian-preserving linear map
$\mathcal{E} : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ with $A, B$ nonempty, the minimum
twisted-channel simulation cost equals the diamond norm:
$\gamma_{\mathrm{TC}}(\mathcal{E}) = \|\mathcal{E}\|_\diamond$. -/
theorem simulationCost_eq_diamondNorm {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hE : QuantumChannel.IsHermitianPreserving E) :
    simulationCost E = QuantumChannel.diamondNorm E := by
  rw [simulationCost_eq_diamondSDPVal hE, hE.diamondNorm_eq_diamondSDPVal]

/-- **Attainment of optimal twisted-channel simulation**: for any Hermitian-preserving linear map
$\mathcal{E} : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ with $A, B$ nonempty, there exists a twisted
channel $\mathcal{T}$ realizing $\mathcal{E} = \|\mathcal{E}\|_\diamond \mathcal{T}$ (and hence
$\mathcal{E} = \gamma_{\mathrm{TC}}(\mathcal{E}) \mathcal{T}$). -/
theorem exists_optimal_twistedChannel {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hE : QuantumChannel.IsHermitianPreserving E) :
    ∃ T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ,
      IsTwistedChannel T ∧ E = QuantumChannel.diamondNorm E • T := by
  classical
  rcases eq_or_lt_of_le (QuantumChannel.diamondNorm_nonneg E) with h0 | hpos
  · obtain ⟨Mplus, Mminus, hMp, hMm, hJ, hpt⟩ := hE.exists_diamondSDP_optimal
    rw [← h0, zero_smul] at hpt
    have htr0 : (Mplus + Mminus).trace.re = 0 := by
      have htr : (Mplus + Mminus).trace = 0 := by
        rw [← Matrix.trace_partialTraceRight (Mplus + Mminus), hpt, Matrix.trace_zero]
      simp [htr]
    have hsum0 : Mplus + Mminus = 0 := psd_eq_zero_of_trace_re_eq_zero (hMp.add hMm) htr0
    have hMp0 : Mplus = 0 := by
      refine psd_eq_zero_of_trace_re_eq_zero hMp (le_antisymm ?_
        (Complex.nonneg_iff.mp hMp.trace_nonneg).1)
      have hle : Mplus.trace.re ≤ (Mplus + Mminus).trace.re := by
        rw [Matrix.trace_add, Complex.add_re]
        linarith [(Complex.nonneg_iff.mp hMm.trace_nonneg).1]
      simpa [hsum0] using hle
    have hMm0 : Mminus = 0 := by simpa [hMp0] using hsum0
    have hE0 : E = 0 := by
      apply QuantumChannel.choiEquiv.injective
      simp [hJ, hMp0, hMm0]
    obtain ⟨T₀, hT₀⟩ := exists_isTwistedChannel (A := A) (B := B)
    exact ⟨T₀, hT₀, by rw [← h0, hE0, zero_smul]⟩
  · obtain ⟨Mplus, Mminus, hMp, hMm, hJ, hpt⟩ := hE.exists_diamondSDP_optimal
    exact isTwistedChannel_of_choi_decomp_pos hMp hMm hJ hpt hpos

/-- Every quantum channel (`IsCPTP`) has twisted-channel simulation cost equal to $1$. -/
theorem QuantumChannel.IsCPTP.simulationCost_eq_one {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : QuantumChannel.IsCPTP Φ) :
    simulationCost Φ = 1 := by
  rw [simulationCost_eq_diamondNorm hΦ.isHermitianPreserving, hΦ.diamondNorm_eq_one]

end DiamondNormIsCost

/-! ### Section 3: Absolute Robustness and Appendix B Proposition -/

section AbsoluteRobustness

/-- The absolute robustness $R(\mathcal{E})$ of a linear map
$\mathcal{E} : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ relative to the free set of twisted channels,
defined as the infimum of $\lambda \ge 0$ such that
$\frac{\mathcal{E} + \lambda \mathcal{T}}{1 + \lambda}$ is a twisted channel for some
$\mathcal{T} \in \mathrm{TC}$. -/
def absoluteRobustness {A B : Type*} [Fintype A] [Fintype B]
    (E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ,
    IsTwistedChannel T ∧ IsTwistedChannel ((1 + r)⁻¹ • (E + r • T))}

/-- Explicit infimum characterization of `absoluteRobustness`. -/
theorem absoluteRobustness_def {A B : Type*} [Fintype A] [Fintype B]
    (E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    absoluteRobustness E = sInf {r : ℝ | 0 ≤ r ∧ ∃ T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ,
      IsTwistedChannel T ∧ IsTwistedChannel ((1 + r)⁻¹ • (E + r • T))} := rfl

private lemma bddBelow_absoluteRobustness_set {A B : Type*} [Fintype A] [Fintype B]
    (E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    BddBelow {r : ℝ | 0 ≤ r ∧ ∃ T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ,
      IsTwistedChannel T ∧ IsTwistedChannel ((1 + r)⁻¹ • (E + r • T))} :=
  ⟨0, fun _ h ↦ h.1⟩

/-- The absolute robustness is always nonnegative. -/
theorem absoluteRobustness_nonneg {A B : Type*} [Fintype A] [Fintype B]
    (E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    0 ≤ absoluteRobustness E := by
  rw [absoluteRobustness_def]
  exact Real.sInf_nonneg fun _ h ↦ h.1

private lemma feasible_of_diamondNorm_ge_one {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hE : QuantumChannel.IsHermitianPreserving E)
    (hge : 1 ≤ QuantumChannel.diamondNorm E) :
    ((QuantumChannel.diamondNorm E - 1) / 2) ∈
      {r : ℝ | 0 ≤ r ∧ ∃ T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ,
        IsTwistedChannel T ∧ IsTwistedChannel ((1 + r)⁻¹ • (E + r • T))} := by
  obtain ⟨T, hT, hET⟩ := exists_optimal_twistedChannel hE
  let s : ℝ := (QuantumChannel.diamondNorm E - 1) / 2
  have hs_nn : 0 ≤ s := by dsimp only [s]; linarith
  have h1s : 1 + s = (QuantumChannel.diamondNorm E + 1) / 2 := by dsimp only [s]; ring
  refine ⟨hs_nn, -T, hT.neg, ?_⟩
  have hmix : (1 + s)⁻¹ • (E + s • (-T)) = T := by
    rw [hET, smul_neg, ← sub_eq_add_neg, ← sub_smul, smul_smul]
    have hcoeff : (1 + s)⁻¹ * (QuantumChannel.diamondNorm E - s) = 1 := by
      rw [h1s]
      have hnum : QuantumChannel.diamondNorm E - s = (QuantumChannel.diamondNorm E + 1) / 2 := by
        dsimp only [s]; ring
      rw [hnum, inv_mul_cancel₀ (by linarith)]
    rw [hcoeff, one_smul]
  rw [hmix]
  exact hT

private lemma nonempty_absoluteRobustness_set {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hE : QuantumChannel.IsHermitianPreserving E) :
    {r : ℝ | 0 ≤ r ∧ ∃ T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ,
      IsTwistedChannel T ∧ IsTwistedChannel ((1 + r)⁻¹ • (E + r • T))}.Nonempty := by
  rcases le_or_gt 1 (QuantumChannel.diamondNorm E) with hge | hlt
  · exact ⟨_, feasible_of_diamondNorm_ge_one hE hge⟩
  · obtain ⟨T, hT, hET⟩ := exists_optimal_twistedChannel hE
    have habs : |QuantumChannel.diamondNorm E| ≤ 1 := by
      rw [abs_of_nonneg (QuantumChannel.diamondNorm_nonneg E)]
      exact hlt.le
    have hE_tc : IsTwistedChannel E := hET ▸ hT.smul_of_abs_le_one habs
    refine ⟨0, le_rfl, T, hT, ?_⟩
    simpa using hE_tc

/-- **Absolute robustness in terms of the diamond norm**: for every Hermitian-preserving linear map
$\mathcal{E} : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ with $A, B$ nonempty, the absolute robustness
relative to twisted channels equals
$$R(\mathcal{E}) = \max\!\left(0, \frac{\|\mathcal{E}\|_\diamond - 1}{2}\right).$$ -/
theorem absoluteRobustness_eq_max_zero {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hE : QuantumChannel.IsHermitianPreserving E) :
    absoluteRobustness E = max 0 ((QuantumChannel.diamondNorm E - 1) / 2) := by
  refine le_antisymm ?_ ?_
  · rcases le_or_gt 1 (QuantumChannel.diamondNorm E) with hge | hlt
    · have hle : absoluteRobustness E ≤ (QuantumChannel.diamondNorm E - 1) / 2 :=
        csInf_le (bddBelow_absoluteRobustness_set E) (feasible_of_diamondNorm_ge_one hE hge)
      exact hle.trans (le_max_right _ _)
    · obtain ⟨T, hT, hET⟩ := exists_optimal_twistedChannel hE
      have habs : |QuantumChannel.diamondNorm E| ≤ 1 := by
        rw [abs_of_nonneg (QuantumChannel.diamondNorm_nonneg E)]
        exact hlt.le
      have hE_tc : IsTwistedChannel E := hET ▸ hT.smul_of_abs_le_one habs
      have hle : absoluteRobustness E ≤ 0 :=
        csInf_le (bddBelow_absoluteRobustness_set E) ⟨le_rfl, T, hT, by simpa using hE_tc⟩
      exact hle.trans (le_max_left _ _)
  · refine max_le (absoluteRobustness_nonneg E) ?_
    rw [absoluteRobustness_def]
    refine le_csInf (nonempty_absoluteRobustness_set hE) ?_
    rintro r ⟨hr, T, hT, hΨ⟩
    have h1r : 0 < 1 + r := by linarith
    have hE_eq : E = (1 + r) • ((1 + r)⁻¹ • (E + r • T)) + (-r) • T := by
      ext X p q
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply, Matrix.smul_apply,
        Complex.real_smul]
      have hne : ((1 + r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1r.ne'
      push_cast
      field_simp [hne]
      ring
    obtain ⟨T', hT', hcomb⟩ := one_twisted_channel ![1 + r, -r]
      ![(1 + r)⁻¹ • (E + r • T), T] (fun j ↦ by
        fin_cases j
        · exact hΨ
        · exact hT)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hcomb
    have hE_single : E = (1 + 2 * r) • T' := by
      have habs_sum : |1 + r| + |-r| = 1 + 2 * r := by
        rw [abs_of_pos h1r, abs_neg, abs_of_nonneg hr]
        ring
      rw [hE_eq, ← hcomb, habs_sum]
    have hcost_le : simulationCost E ≤ 1 + 2 * r :=
      simulationCost_le_of_eq_smul (by linarith) hT' hE_single
    rw [simulationCost_eq_diamondNorm hE] at hcost_le
    linarith

/-- Whenever $\|\mathcal{E}\|_\diamond \ge 1$, the absolute robustness satisfies
$R(\mathcal{E}) = (\|\mathcal{E}\|_\diamond - 1)/2$, i.e.,
$\|\mathcal{E}\|_\diamond = 2 R(\mathcal{E}) + 1$. -/
theorem absoluteRobustness_eq_of_one_le_diamondNorm {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hE : QuantumChannel.IsHermitianPreserving E)
    (hge : 1 ≤ QuantumChannel.diamondNorm E) :
    absoluteRobustness E = (QuantumChannel.diamondNorm E - 1) / 2 := by
  rw [absoluteRobustness_eq_max_zero hE, max_eq_right (by linarith)]

/-- For every Hermitian-preserving and trace-preserving map $\mathcal{E}$,
$R(\mathcal{E}) = (\|\mathcal{E}\|_\diamond - 1)/2$. -/
theorem absoluteRobustness_eq_of_isTracePreserving {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hE : QuantumChannel.IsHermitianPreserving E)
    (hTP : QuantumChannel.IsTracePreserving E) :
    absoluteRobustness E = (QuantumChannel.diamondNorm E - 1) / 2 := by
  classical
  apply absoluteRobustness_eq_of_one_le_diamondNorm hE
  let ρ₀ : Matrix (A × A) (A × A) ℂ := (Fintype.card (A × A) : ℝ)⁻¹ • 1
  have hρ₀ : ρ₀.IsDensityMatrix := Matrix.isDensityMatrix_inv_card_smul_one
  have hM_herm : (QuantumChannel.tensorId A E ρ₀).IsHermitian :=
    (hE.tensorId A) ρ₀ hρ₀.isHermitian
  have htr_out : (QuantumChannel.tensorId A E ρ₀).trace = 1 := by
    rw [(hTP.tensorId A) ρ₀, hρ₀.trace]
  calc (1 : ℝ) = Matrix.hermTraceInner (1 : Matrix (A × B) (A × B) ℂ)
          (QuantumChannel.tensorId A E ρ₀) := by
        simp [Matrix.hermTraceInner_def, htr_out]
    _ ≤ (QuantumChannel.tensorId A E ρ₀).traceNorm :=
        QuantumChannel.IsHermitian.hermTraceInner_le_traceNorm Matrix.isHermitian_one hM_herm
          (by simpa using (Matrix.PosSemidef.zero : (0 : Matrix (A × B) (A × B) ℂ).PosSemidef))
          (by simpa using
            ((Matrix.PosSemidef.one : (1 : Matrix (A × B) (A × B) ℂ).PosSemidef).add
              Matrix.PosSemidef.one))
    _ ≤ QuantumChannel.diamondNorm E :=
        QuantumChannel.traceNorm_tensorId_le_diamondNorm E hρ₀

end AbsoluteRobustness

/-! ### Section 4: Qubit (`Fin 2`) Witnesses and Boundary Counterexample -/

section FinTwoWitnesses

/-- Qubit transposition simulation cost witness:
$\gamma_{\mathrm{TC}}(T_{M_2(\mathbb{C})}) = \|T_{M_2(\mathbb{C})}\|_\diamond = 2$. -/
theorem simulationCost_transposeMap_fin_two :
    simulationCost (QuantumChannel.transposeMap (Fin 2)) = 2 := by
  have hHP : QuantumChannel.IsHermitianPreserving (QuantumChannel.transposeMap (Fin 2)) :=
    fun X hX ↦ hX.transpose
  rw [simulationCost_eq_diamondNorm hHP, QuantumChannel.diamondNorm_transposeMap_fin_two]

/-- Qubit transposition absolute robustness witness:
$R(T_{M_2(\mathbb{C})}) = (2 - 1)/2 = 1/2$. -/
theorem absoluteRobustness_transposeMap_fin_two :
    absoluteRobustness (QuantumChannel.transposeMap (Fin 2)) = 1 / 2 := by
  have hHP : QuantumChannel.IsHermitianPreserving (QuantumChannel.transposeMap (Fin 2)) :=
    fun X hX ↦ hX.transpose
  rw [absoluteRobustness_eq_of_one_le_diamondNorm hHP,
    QuantumChannel.diamondNorm_transposeMap_fin_two]
  · norm_num
  · rw [QuantumChannel.diamondNorm_transposeMap_fin_two]; norm_num

/-- **Nonzero unphysical qubit counterexample for the unclipped robustness formula**: on
$M_2(\mathbb{C})$, the scaled transposition map $\mathcal{E} = \frac{1}{3} T_{M_2(\mathbb{C})}$ is
nonzero, Hermitian-preserving, and genuinely unphysical ($\neg\,\mathrm{IsCompletelyPositive}$ and
$\neg\,\mathrm{IsCPTN}$), with $\|\mathcal{E}\|_\diamond = 2/3 < 1$, yet $R(\mathcal{E}) = 0 \neq
-1/6 = (\|\mathcal{E}\|_\diamond - 1)/2$. -/
theorem counterexample_robustness_prop_scaled_transpose_fin_two :
    let E : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
      (1 / 3 : ℝ) • QuantumChannel.transposeMap (Fin 2)
    E ≠ 0 ∧
    QuantumChannel.IsHermitianPreserving E ∧
    ¬ QuantumChannel.IsCompletelyPositive E ∧
    ¬ QuantumChannel.IsCPTN E ∧
    QuantumChannel.diamondNorm E = 2 / 3 ∧
    absoluteRobustness E = 0 ∧
    (QuantumChannel.diamondNorm E - 1) / 2 = -1 / 6 ∧
    absoluteRobustness E ≠ (QuantumChannel.diamondNorm E - 1) / 2 := by
  intro E
  obtain ⟨hT_hp, _, hT_not_cp⟩ :=
    QuantumChannel.transposeMap_isHermitianPreserving_isTracePreserving_not_isCompletelyPositive
  have hHP : QuantumChannel.IsHermitianPreserving E := hT_hp.smul (1 / 3)
  have hnorm : QuantumChannel.diamondNorm E = 2 / 3 := by
    dsimp only [E]
    rw [QuantumChannel.diamondNorm_real_smul, QuantumChannel.diamondNorm_transposeMap_fin_two]
    norm_num
  have hne : E ≠ 0 := by
    intro h0
    have hnorm0 : QuantumChannel.diamondNorm E = 0 := h0 ▸ QuantumChannel.diamondNorm_zero
    linarith
  have hnot_cp : ¬ QuantumChannel.IsCompletelyPositive E := by
    intro hcp
    apply hT_not_cp
    have heq : QuantumChannel.transposeMap (Fin 2) = (3 : ℝ) • E := by
      dsimp only [E]; rw [smul_smul]; norm_num
    rw [heq]
    exact hcp.smul (by norm_num)
  have hnot_cptn : ¬ QuantumChannel.IsCPTN E := fun h ↦ hnot_cp h.1
  have hR : absoluteRobustness E = 0 := by
    rw [absoluteRobustness_eq_max_zero hHP, hnorm]
    norm_num
  refine ⟨hne, hHP, hnot_cp, hnot_cptn, hnorm, hR, ?_, ?_⟩
  · rw [hnorm]; norm_num
  · rw [hR, hnorm]; norm_num

/-- **Nonzero quantum-operation (`IsCPTN`) counterexample for the unclipped robustness formula**:
on $M_2(\mathbb{C})$, the trace-decreasing map
$\mathcal{E} = \frac{1}{2}\mathrm{id}_{M_2(\mathbb{C})}$ is nonzero, `IsCPTN`, and
Hermitian-preserving, with $\|\mathcal{E}\|_\diamond = 1/2 < 1$, yet
$R(\mathcal{E}) = 0 \neq -1/4 = (\|\mathcal{E}\|_\diamond - 1)/2$. -/
theorem counterexample_robustness_prop_scaled_id_fin_two :
    let E : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
      (1 / 2 : ℝ) • LinearMap.id
    E ≠ 0 ∧
    QuantumChannel.IsCPTN E ∧
    QuantumChannel.IsHermitianPreserving E ∧
    QuantumChannel.diamondNorm E = 1 / 2 ∧
    absoluteRobustness E = 0 ∧
    (QuantumChannel.diamondNorm E - 1) / 2 = -1 / 4 ∧
    absoluteRobustness E ≠ (QuantumChannel.diamondNorm E - 1) / 2 := by
  intro E
  have hCPTN : QuantumChannel.IsCPTN E :=
    ⟨QuantumChannel.isCPTP_id_fin_two.isCPTN.1.smul (by norm_num),
      QuantumChannel.isCPTP_id_fin_two.isCPTN.2.smul (by norm_num) (by norm_num)⟩
  have hHP : QuantumChannel.IsHermitianPreserving E := hCPTN.1.isHermitianPreserving
  have hnorm : QuantumChannel.diamondNorm E = 1 / 2 := by
    dsimp only [E]
    rw [QuantumChannel.diamondNorm_real_smul, QuantumChannel.diamondNorm_id_fin_two]
    norm_num
  have hne : E ≠ 0 := by
    intro h0
    have hnorm0 : QuantumChannel.diamondNorm E = 0 := h0 ▸ QuantumChannel.diamondNorm_zero
    linarith
  have hR : absoluteRobustness E = 0 := by
    rw [absoluteRobustness_eq_max_zero hHP, hnorm]
    norm_num
  refine ⟨hne, hCPTN, hHP, hnorm, hR, ?_, ?_⟩
  · rw [hnorm]; norm_num
  · rw [hR, hnorm]; norm_num

/-- **Zero-map boundary counterexample for the unclipped robustness formula**: on $M_2(\mathbb{C})$,
the zero linear map $\mathcal{E} = 0$ is Hermitian-preserving
(`QuantumChannel.isHermitianPreserving_zero`), yet $R(0) = 0 \neq -1/2 = (\|0\|_\diamond - 1)/2$.
-/
theorem counterexample_robustness_prop_zero_fin_two :
    let E : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := 0
    QuantumChannel.IsHermitianPreserving E ∧
    absoluteRobustness E = 0 ∧
    (QuantumChannel.diamondNorm E - 1) / 2 = -1 / 2 ∧
    absoluteRobustness E ≠ (QuantumChannel.diamondNorm E - 1) / 2 := by
  intro E
  have hHP : QuantumChannel.IsHermitianPreserving E := QuantumChannel.isHermitianPreserving_zero
  have hR : absoluteRobustness E = 0 := by
    rw [absoluteRobustness_eq_max_zero hHP, QuantumChannel.diamondNorm_zero]
    norm_num
  refine ⟨hHP, hR, ?_, ?_⟩
  · simp [E]
  · rw [hR]; simp [E]; norm_num

end FinTwoWitnesses

end Papers.arxiv_2309_09963
