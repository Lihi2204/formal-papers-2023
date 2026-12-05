module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Abdalmoaty, Jared Miller, Mingzhou
   Yin, Roy S. Smith, "Frequency-Domain Identification of Discrete-Time Systems using
   Sum-of-Rational Optimization", arXiv:2312.15722 (v1), https://arxiv.org/abs/2312.15722v1, DOI:
   https://doi.org/10.3929/ethz-b-000646581. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15722.Defs

/-!
# Sum-of-Rational SDP Hierarchy, Plant Recovery, and Third-Order System Example

This module formalizes the finite-degree moment-SOS semidefinite programming (SDP) relaxation
hierarchy, asymptotic convergence over the `δ`-margin Schur-stable locus, block matrix
dimensions, optimal and `ε`-optimal plant recovery via flat truncation, and the fixed third-order
system identification benchmark of `arXiv:2312.15722v1`, proved under standard Lean axioms.

## Main declarations

- **SDP monotonicity and lower bounds**: `sysidSDP_K0EReal_mono`, `sysidSDP_K0_mono`,
  `sysidSDP_KsEReal_mono`, `sysidSDP_Ks_mono`, `sysidSDP_K0_le_measLP`,
  `sysidSDP_K0_le_opt_regularLocus`, `sysidSDP_Ks_le_measLP`, `sysidSDP_Ks_le_opt`, and
  truncated-Riesz equivalences `sysidSDP_K0_eq_sInf_truncatedRieszMap`,
  `sysidSDP_Ks_eq_sInf_truncatedRieszMap`.
- **Asymptotic convergence over `K_s`**: `tendsto_sysidSDP_KsEReal`,
  `tendsto_sysidSDP_KsEReal_of_assumption1`, `tendsto_sysidSDP_Ks`,
  `tendsto_sysidSDP_Ks_of_assumption1`, `tendsto_sysidSDP_Ks_of_assumption1_margin`.
- **SDP block dimensions**: `card_sdp_K0_mu`, `card_sdp_Ks_mu_pmi`, `card_sdp_K0_nu`,
  `card_sdp_K0_nu_eq_choose_param`, `card_sdp_Ks_nu_pmi`, `card_sdp_non_pmi_mu_le`,
  `card_sdp_non_pmi_nu_le`.
- **Flat-truncation plant recovery**: `exists_global_optimal_plants_Ks`,
  `exists_eps_optimal_plant_Ks`, `exists_eps_optimal_plant_Ks_of_weighted_sum`.
- **Fixed third-order identification benchmark**: `omega11`, `weights11`, `boxG3`, `deltaEx1`,
  `aCirc3`, `bCirc3`, `aHat3`, `bHat3`, `boxG3_finite`, `boxG3_isArchimedean`,
  `transferFunction_aCirc3_bCirc3`, `transferFunction_aHat3_bHat3`,
  `schurCohnRecipPoly_aCirc3_factor`, `aCirc3_mem_KsSet`, `aHat3_mem_KsSet`,
  `ex1_assumption1_assumption2`, `ex1_global_optimality_certificate`.

## Source correspondence

Corresponds to `arXiv:2312.15722v1`:
- `sections/rational_sdp.tex`:
  - `\eqref{eq:sum_of_rational_lmi}`: `sysidSDP_K0_eq_sInf_truncatedRieszMap`,
    `sysidSDP_Ks_eq_sInf_truncatedRieszMap`.
  - Corollary (`rational_sdp.tex:30-32`, repairing the `p^*_k` index typo to `p^*_d`):
    `sysidSDP_K0EReal_mono`, `sysidSDP_K0_mono`, `sysidSDP_KsEReal_mono`, `sysidSDP_Ks_mono`,
    `sysidSDP_K0_le_measLP`, `sysidSDP_K0_le_opt_regularLocus`, `sysidSDP_Ks_le_measLP`,
    `sysidSDP_Ks_le_opt`.
  - Theorem (`rational_sdp.tex:39-41`): `tendsto_sysidSDP_KsEReal`,
    `tendsto_sysidSDP_KsEReal_of_assumption1`, `tendsto_sysidSDP_Ks`,
    `tendsto_sysidSDP_Ks_of_assumption1`, `tendsto_sysidSDP_Ks_of_assumption1_margin`.
  - Table `\ref{tab:mom_size}` and Section 4.2 (`rational_sdp.tex:50-65`, repairing the
    `k`-index typo in row 2 col 4 to `n \binom{2n+d}{d}`): `card_sdp_K0_mu`,
    `card_sdp_Ks_mu_pmi`, `card_sdp_K0_nu`, `card_sdp_Ks_nu_pmi`, `card_sdp_non_pmi_nu_le`.
  - Section 4.3 (`\label{sec:recovery}`, `rational_sdp.tex:69-78`) and
    `sections/prelim_sos_rat.tex` (`\label{thm:bugarin_lmi}`, `\eqref{eq:flat_extension}`):
    `exists_global_optimal_plants_Ks`, `exists_eps_optimal_plant_Ks`,
    `exists_eps_optimal_plant_Ks_of_weighted_sum`.
- `sections/examples.tex`:
  - Section 5.1 (`\eqref{eq:truth_3}`, `\eqref{eq:mse_3}`, `examples.tex:10-44`): `omega11`,
    `weights11`, `boxG3`, `deltaEx1`, `aCirc3`, `bCirc3`, `aHat3`, `bHat3`, `boxG3_finite`,
    `boxG3_isArchimedean`, `schurCohnRecipPoly_aCirc3_factor`, `aCirc3_mem_KsSet`,
    `aHat3_mem_KsSet`, `ex1_assumption1_assumption2`, `ex1_global_optimality_certificate`.
  - Section 5.2 (`examples.tex:66-76`) reports empirical Monte-Carlo simulations over `K_0` with
    random parameters and is not a deterministic theorem.

## Formalization Notes

See `README.md#formalization-notes` and `Errata.lean` for the source-paper errata regarding
the `p^*_k` typo in the monotonicity corollary (`sections/rational_sdp.tex:31`), the `k` index
typo in Table `\ref{tab:mom_size}` (`sections/rational_sdp.tex:58`), and the block-size
dominance remark (`sections/rational_sdp.tex:65`).
-/

public section

open Complex MvPolynomial Optimization.SumOfSquares
open scoped Matrix Topology

namespace Papers.arxiv_2312_15722

/-! ### 1. Regularity on `K_s`, SDP monotonicity, and lower bounds -/

private lemma eval_qPoly_pos_of_mem_KsSet {n N_f : ℕ} {ω : Fin N_f → ℝ}
    {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)} {δ : ℝ} (hδ : 0 < δ)
    {x : Fin n ⊕ Fin n → ℝ} (hx : x ∈ KsSet Gset δ) (f : Fin N_f) :
    0 < MvPolynomial.eval x (qPoly n (ω f)) := by
  have hx_pmi := mem_schurStableMargin_iff.mp (mem_KsSet_iff.mp hx).2
  have hnorm : ‖Complex.exp (-Complex.I * (ω f : ℂ))‖ = 1 := by
    rw [show -Complex.I * (ω f : ℂ) = ((-ω f : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-ω f)
  have hne := Polynomial.ne_zero_unitCircle_of_posSemidef_schurCohnMatrix_sub hδ hx_pmi hnorm
  refine (eval_qPoly_pos_iff x (ω f)).mpr ?_
  rw [denPolyVal_apply]
  simpa only [← Complex.exp_neg, neg_mul] using hne

private lemma ksSet_subset_regularLocus {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    KsSet Gset δ ⊆ regularLocus n N_f ω := fun x hx ↦
  mem_regularLocus_iff.mpr fun f ↦
    (eval_qPoly_pos_iff x (ω f)).mp (eval_qPoly_pos_of_mem_KsSet hδ hx f)

private lemma exists_measFeasible_of_assumption2 {n N_f : ℕ} {ω : Fin N_f → ℝ}
    {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)} (h2 : Assumption2 Gset ω) :
    ∃ μ ν, IsSumOfRatiosMeasFeasible
      (MvPolynomial.basicClosedSet Gset ∩
        pmiSet (0 : Matrix Empty Empty (MvPolynomial (Fin n ⊕ Fin n) ℝ)))
      (fun f ↦ qPoly n (ω f)) μ ν := by
  obtain ⟨x, hxK0, hxreg⟩ := assumption2_iff.mp h2
  have hx' : x ∈ MvPolynomial.basicClosedSet Gset ∩
      pmiSet (0 : Matrix Empty Empty (MvPolynomial (Fin n ⊕ Fin n) ℝ)) := by
    rwa [← K0Set_eq_basicClosedSet_inter_pmiSet_empty]
  have hq : ∀ f : Fin N_f, 0 < MvPolynomial.eval x (qPoly n (ω f)) := fun f ↦
    (eval_qPoly_pos_iff x (ω f)).mpr (mem_regularLocus_iff.mp hxreg f)
  obtain ⟨hmeas, _⟩ := isSumOfRatiosMeasFeasible_dirac
    (p := fun f ↦ pPoly n (ω f) 0 0) hx' hq
  exact ⟨_, _, hmeas⟩

private lemma exists_measFeasible_of_ksSet_nonempty {n N_f : ℕ} (ω : Fin N_f → ℝ)
    {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (hKne : (KsSet Gset δ).Nonempty) :
    ∃ μ ν, IsSumOfRatiosMeasFeasible
      (MvPolynomial.basicClosedSet Gset ∩ pmiSet (schurCohnPMI n δ))
      (fun f ↦ qPoly n (ω f)) μ ν := by
  obtain ⟨x, hx⟩ := hKne
  have hq : ∀ f : Fin N_f, 0 < MvPolynomial.eval x (qPoly n (ω f)) :=
    eval_qPoly_pos_of_mem_KsSet hδ hx
  rw [← KsSet_eq_basicClosedSet_inter_pmiSet]
  obtain ⟨hmeas, _⟩ := isSumOfRatiosMeasFeasible_dirac (p := fun f ↦ pPoly n (ω f) 0 0) hx hq
  exact ⟨_, _, hmeas⟩

/-- Extended-real monotonicity of the order-`d` SDP relaxation over `K_0`. -/
theorem sysidSDP_K0EReal_mono {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    sysidSDP_K0EReal ω G W Gset d₁ ≤ sysidSDP_K0EReal ω G W Gset d₂ := by
  rw [sysidSDP_K0EReal_def, sysidSDP_K0EReal_def]
  exact sumOfRatiosSDPEReal_mono hd (fun _ ↦ 1)

/-- Monotonicity of the order-`d` SDP relaxation over `K_0` under the regularity witness
assumption. -/
theorem sysidSDP_K0_mono {n N_f : ℕ} {ω : Fin N_f → ℝ} (G W : Fin N_f → ℂ)
    {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)} (h2 : Assumption2 Gset ω)
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    sysidSDP_K0 ω G W Gset d₁ ≤ sysidSDP_K0 ω G W Gset d₂ := by
  obtain ⟨μ, ν, hmeas⟩ := exists_measFeasible_of_assumption2 h2
  obtain ⟨L_μ, L_ν, hSDP, _⟩ := isSumOfRatiosSDPFeasible_of_isSumOfRatiosMeasFeasible
    (p := fun f ↦ pPoly n (ω f) (G f) (W f)) d₂ (fun _ ↦ 1) hmeas
  rw [sysidSDP_K0_def, sysidSDP_K0_def]
  exact sumOfRatiosSDP_mono hd ⟨L_μ, L_ν, hSDP⟩ (bddBelow_sysidSDP_K0 ω G W Gset d₁)

/-- Extended-real monotonicity of the order-`d` SDP relaxation over `K_s`. -/
theorem sysidSDP_KsEReal_mono {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) (δ : ℝ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    sysidSDP_KsEReal ω G W Gset δ d₁ ≤ sysidSDP_KsEReal ω G W Gset δ d₂ := by
  rw [sysidSDP_KsEReal_def, sysidSDP_KsEReal_def]
  exact sumOfRatiosSDPEReal_mono hd (fun _ ↦ 1)

/-- Monotonicity of the order-`d` SDP relaxation over `K_s` when `0 < δ` and `K_s` is
nonempty. -/
theorem sysidSDP_Ks_mono {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (hKne : (KsSet Gset δ).Nonempty) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    sysidSDP_Ks ω G W Gset δ d₁ ≤ sysidSDP_Ks ω G W Gset δ d₂ := by
  obtain ⟨μ, ν, hmeas⟩ := exists_measFeasible_of_ksSet_nonempty ω hδ hKne
  obtain ⟨L_μ, L_ν, hSDP, _⟩ := isSumOfRatiosSDPFeasible_of_isSumOfRatiosMeasFeasible
    (p := fun f ↦ pPoly n (ω f) (G f) (W f)) d₂ (fun _ ↦ 1) hmeas
  rw [sysidSDP_Ks_def, sysidSDP_Ks_def]
  exact sumOfRatiosSDP_mono hd ⟨L_μ, L_ν, hSDP⟩ (bddBelow_sysidSDP_Ks ω G W Gset δ d₁)

/-- Weak duality of the order-`d` SDP relaxation against the measure LP over `K_0`. -/
theorem sysidSDP_K0_le_measLP {n N_f : ℕ} {ω : Fin N_f → ℝ} (G W : Fin N_f → ℂ)
    {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)} (h2 : Assumption2 Gset ω) (d : ℕ) :
    sysidSDP_K0 ω G W Gset d ≤ sysidMeasLP ω G W (K0Set Gset) := by
  have hne := exists_measFeasible_of_assumption2 h2
  rw [sysidSDP_K0_def, sysidMeasLP_def, K0Set_eq_basicClosedSet_inter_pmiSet_empty]
  exact sumOfRatiosSDP_le_measLP (bddBelow_sysidSDP_K0 ω G W Gset d) hne

/-- The order-`d` SDP relaxation over `K_0` lower-bounds the identification optimum restricted to
the regular locus `K_0 ∩ regularLocus n N_f ω`. -/
theorem sysidSDP_K0_le_opt_regularLocus {n N_f : ℕ} {ω : Fin N_f → ℝ} (G W : Fin N_f → ℂ)
    {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)} (h2 : Assumption2 Gset ω) (d : ℕ) :
    sysidSDP_K0 ω G W Gset d ≤ sysidOpt ω G W (K0Set Gset ∩ regularLocus n N_f ω) := by
  rw [sysidOpt_def]
  refine le_csInf ((assumption2_iff.mp h2).image _) fun _ ⟨x, hx, hv⟩ ↦ ?_
  have hx' : x ∈ MvPolynomial.basicClosedSet Gset ∩
      pmiSet (0 : Matrix Empty Empty (MvPolynomial (Fin n ⊕ Fin n) ℝ)) :=
    K0Set_eq_basicClosedSet_inter_pmiSet_empty Gset ▸ hx.1
  have hden : ∀ f : Fin N_f, denPolyVal (aPart x) (Complex.exp (Complex.I * ω f)) ≠ 0 :=
    mem_regularLocus_iff.mp hx.2
  have hq : ∀ f : Fin N_f, 0 < MvPolynomial.eval x (qPoly n (ω f)) := fun f ↦
    (eval_qPoly_pos_iff x (ω f)).mpr (hden f)
  have hle := sumOfRatiosSDP_le_eval (bddBelow_sysidSDP_K0 ω G W Gset d) hx' hq
  rw [← sysidSDP_K0_def] at hle
  rw [← hv]; dsimp only; rw [weightedFreqMSE_aPart_bPart_eq_sumOfRatiosEval ω G W hden]
  exact hle

/-- Weak duality of the order-`d` SDP relaxation against the measure LP over `K_s`. -/
theorem sysidSDP_Ks_le_measLP {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (hKne : (KsSet Gset δ).Nonempty) (d : ℕ) :
    sysidSDP_Ks ω G W Gset δ d ≤ sysidMeasLP ω G W (KsSet Gset δ) := by
  have hne := exists_measFeasible_of_ksSet_nonempty ω hδ hKne
  rw [sysidSDP_Ks_def, sysidMeasLP_def, KsSet_eq_basicClosedSet_inter_pmiSet]
  exact sumOfRatiosSDP_le_measLP (bddBelow_sysidSDP_Ks ω G W Gset δ d) hne

/-- The order-`d` SDP relaxation over `K_s` lower-bounds the identification optimum `P^*` over
`K_s` when `0 < δ` and `K_s` is nonempty. -/
theorem sysidSDP_Ks_le_opt {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (hKne : (KsSet Gset δ).Nonempty) (d : ℕ) :
    sysidSDP_Ks ω G W Gset δ d ≤ sysidOpt ω G W (KsSet Gset δ) := by
  rw [sysidOpt_def]
  refine le_csInf (hKne.image _) fun _ ⟨x, hx, hv⟩ ↦ ?_
  have hden : ∀ f : Fin N_f, denPolyVal (aPart x) (Complex.exp (Complex.I * ω f)) ≠ 0 :=
    mem_regularLocus_iff.mp (ksSet_subset_regularLocus ω Gset hδ hx)
  have hq : ∀ f : Fin N_f, 0 < MvPolynomial.eval x (qPoly n (ω f)) :=
    eval_qPoly_pos_of_mem_KsSet hδ hx
  have hx' : x ∈ MvPolynomial.basicClosedSet Gset ∩ pmiSet (schurCohnPMI n δ) := by
    rwa [← KsSet_eq_basicClosedSet_inter_pmiSet]
  have hle := sumOfRatiosSDP_le_eval (bddBelow_sysidSDP_Ks ω G W Gset δ d) hx' hq
  rw [← sysidSDP_Ks_def] at hle
  rw [← hv]; dsimp only; rw [weightedFreqMSE_aPart_bPart_eq_sumOfRatiosEval ω G W hden]
  exact hle

/-- Finite-dimensional truncated pseudomoment formulation of the order-`d` SDP relaxation over
`K_0`. -/
theorem sysidSDP_K0_eq_sInf_truncatedRieszMap {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) (d : ℕ) :
    sysidSDP_K0 ω G W Gset d =
      sInf {v | ∃ (y_μ : BoundedDegreeIndex (Fin n ⊕ Fin n) (2 * d) → ℝ)
        (y_ν : ∀ _ : Fin N_f, BoundedDegreeIndex (Fin n ⊕ Fin n) (2 * (d + 1)) → ℝ),
        IsSumOfRatiosSDPFeasible d (fun _ ↦ 1) Gset
          (0 : Matrix Empty Empty (MvPolynomial (Fin n ⊕ Fin n) ℝ))
          (fun f ↦ qPoly n (ω f)) (truncatedRieszMap d y_μ)
          (fun f ↦ truncatedRieszMap (d + 1) (y_ν f)) ∧
        v = sumOfRatiosSDPObj (fun f ↦ pPoly n (ω f) (G f) (W f))
          (fun f ↦ truncatedRieszMap (d + 1) (y_ν f))} := by
  rw [sysidSDP_K0_def]
  exact sumOfRatiosSDP_eq_sInf_truncatedRieszMap
    (fun f ↦ polyHalfDegree_qPoly_le n (ω f))
    (fun f ↦ (totalDegree_pPoly_le n (ω f) (G f) (W f)).trans (by omega))

/-- Finite-dimensional truncated pseudomoment formulation of the order-`d` SDP relaxation over
`K_s`. -/
theorem sysidSDP_Ks_eq_sInf_truncatedRieszMap {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) (δ : ℝ) (d : ℕ) :
    sysidSDP_Ks ω G W Gset δ d =
      sInf {v | ∃ (y_μ : BoundedDegreeIndex (Fin n ⊕ Fin n) (2 * d) → ℝ)
        (y_ν : ∀ _ : Fin N_f, BoundedDegreeIndex (Fin n ⊕ Fin n) (2 * (d + 1)) → ℝ),
        IsSumOfRatiosSDPFeasible d (fun _ ↦ 1) Gset (schurCohnPMI n δ)
          (fun f ↦ qPoly n (ω f)) (truncatedRieszMap d y_μ)
          (fun f ↦ truncatedRieszMap (d + 1) (y_ν f)) ∧
        v = sumOfRatiosSDPObj (fun f ↦ pPoly n (ω f) (G f) (W f))
          (fun f ↦ truncatedRieszMap (d + 1) (y_ν f))} := by
  rw [sysidSDP_Ks_def]
  exact sumOfRatiosSDP_eq_sInf_truncatedRieszMap
    (fun f ↦ polyHalfDegree_qPoly_le n (ω f))
    (fun f ↦ (totalDegree_pPoly_le n (ω f) (G f) (W f)).trans (by omega))

/-! ### 2. Asymptotic convergence of the SDP hierarchy over `K_s` -/

/-- Extended-real asymptotic convergence of the order-`d` SDP lower bounds over `K_s` to the
optimal value under the Archimedean quadratic-module assumption and `0 < δ`. -/
theorem tendsto_sysidSDP_KsEReal {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)}
    (hArch : (AddSubmonoid.quadraticModuleClosure Gset).IsArchimedeanQuadraticModule)
    {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun d ↦ sysidSDP_KsEReal ω G W Gset δ d) Filter.atTop
      (nhds (sysidOptEReal ω G W (KsSet Gset δ))) := by
  have hq : ∀ x ∈ MvPolynomial.basicClosedSet Gset ∩ pmiSet (schurCohnPMI n δ),
      ∀ f : Fin N_f, 0 < MvPolynomial.eval x (qPoly n (ω f)) := fun x hx ↦
    eval_qPoly_pos_of_mem_KsSet hδ ((KsSet_eq_basicClosedSet_inter_pmiSet Gset δ).symm ▸ hx)
  have htend := tendsto_sumOfRatiosSDPEReal (fun f ↦ pPoly n (ω f) (G f) (W f))
    (fun f ↦ qPoly n (ω f)) Gset hArch (schurCohnPMI_isSymm n δ) (fun _ ↦ 1) hq
  simp_rw [← sysidSDP_KsEReal_def] at htend
  rw [← KsSet_eq_basicClosedSet_inter_pmiSet, ← sysidRatOptEReal_def,
    ← sysidOptEReal_eq_sysidRatOptEReal_of_subset_regularLocus ω G W
      (ksSet_subset_regularLocus ω Gset hδ)] at htend
  exact htend

/-- Wrapper of `tendsto_sysidSDP_KsEReal` accepting the first standing assumption directly. -/
theorem tendsto_sysidSDP_KsEReal_of_assumption1 {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (G W : Fin N_f → ℂ) {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)}
    {aStar bStar : Fin n → ℝ} (h1 : Assumption1 Gset aStar bStar) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun d ↦ sysidSDP_KsEReal ω G W Gset δ d) Filter.atTop
      (nhds (sysidOptEReal ω G W (KsSet Gset δ))) :=
  tendsto_sysidSDP_KsEReal ω G W (assumption1_iff.mp h1).2.1 hδ

/-- Real-valued asymptotic convergence of the order-`d` SDP lower bounds over nonempty `K_s` to
the global identification optimum `P^*` under the Archimedean assumption and `0 < δ`. -/
theorem tendsto_sysidSDP_Ks {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)}
    (hArch : (AddSubmonoid.quadraticModuleClosure Gset).IsArchimedeanQuadraticModule)
    {δ : ℝ} (hδ : 0 < δ) (hKne : (KsSet Gset δ).Nonempty) :
    Filter.Tendsto (fun d ↦ sysidSDP_Ks ω G W Gset δ d) Filter.atTop
      (nhds (sysidOpt ω G W (KsSet Gset δ))) := by
  have hKne' : (MvPolynomial.basicClosedSet Gset ∩ pmiSet (schurCohnPMI n δ)).Nonempty := by
    rwa [← KsSet_eq_basicClosedSet_inter_pmiSet]
  have hq : ∀ x ∈ MvPolynomial.basicClosedSet Gset ∩ pmiSet (schurCohnPMI n δ),
      ∀ f : Fin N_f, 0 < MvPolynomial.eval x (qPoly n (ω f)) := fun x hx ↦
    eval_qPoly_pos_of_mem_KsSet hδ ((KsSet_eq_basicClosedSet_inter_pmiSet Gset δ).symm ▸ hx)
  have htend := tendsto_sumOfRatiosSDP (fun f ↦ pPoly n (ω f) (G f) (W f))
    (fun f ↦ qPoly n (ω f)) Gset hArch (schurCohnPMI_isSymm n δ) (fun _ ↦ 1) hKne' hq
  simp_rw [← sysidSDP_Ks_def] at htend
  rw [← KsSet_eq_basicClosedSet_inter_pmiSet, ← sysidRatOpt_def,
    ← sysidOpt_eq_sysidRatOpt_of_subset_regularLocus ω G W
      (ksSet_subset_regularLocus ω Gset hδ)] at htend
  exact htend

/-- Wrapper of `tendsto_sysidSDP_Ks` accepting the first standing assumption and nonemptiness of
`K_s`. -/
theorem tendsto_sysidSDP_Ks_of_assumption1 {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)} {aStar bStar : Fin n → ℝ}
    (h1 : Assumption1 Gset aStar bStar) {δ : ℝ} (hδ : 0 < δ)
    (hKne : (KsSet Gset δ).Nonempty) :
    Filter.Tendsto (fun d ↦ sysidSDP_Ks ω G W Gset δ d) Filter.atTop
      (nhds (sysidOpt ω G W (KsSet Gset δ))) :=
  tendsto_sysidSDP_Ks ω G W (assumption1_iff.mp h1).2.1 hδ hKne

/-- Wrapper of `tendsto_sysidSDP_Ks` when the standing assumption point itself lies in the
`δ`-margin Schur-stable locus. -/
theorem tendsto_sysidSDP_Ks_of_assumption1_margin {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (G W : Fin N_f → ℂ) {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)}
    {aStar bStar : Fin n → ℝ} (h1 : Assumption1 Gset aStar bStar) {δ : ℝ} (hδ : 0 < δ)
    (hstab : mkParam aStar bStar ∈ schurStableMargin n δ) :
    Filter.Tendsto (fun d ↦ sysidSDP_Ks ω G W Gset δ d) Filter.atTop
      (nhds (sysidOpt ω G W (KsSet Gset δ))) :=
  tendsto_sysidSDP_Ks_of_assumption1 ω G W h1 hδ
    ⟨mkParam aStar bStar, mem_KsSet_iff.mpr ⟨(assumption1_iff.mp h1).2.2, hstab⟩⟩

/-! ### 3. Matrix dimensions and block-size comparisons -/

private lemma card_boundedDegreeIndex_param (n m : ℕ) :
    Fintype.card (BoundedDegreeIndex (Fin n ⊕ Fin n) m) = (2 * n + m).choose m := by
  rw [card_boundedDegreeIndex, card_paramIndex, add_comm m (2 * n), Nat.choose_symm_add]

/-- Moment matrix dimension `M_d[1 y]` for `μ` over `K_0` in `2n` variables. -/
theorem card_sdp_K0_mu (n d : ℕ) :
    Fintype.card (BoundedDegreeIndex (Fin n ⊕ Fin n) d) = (2 * n + d).choose d :=
  card_boundedDegreeIndex_param n d

/-- PMI localizing matrix dimension `M_{d-1}[Ξ y]` for `μ` over `K_s`. -/
theorem card_sdp_Ks_mu_pmi (n d : ℕ) :
    Fintype.card (Fin n × BoundedDegreeIndex (Fin n ⊕ Fin n) (d - 1)) =
      n * (2 * n + d - 1).choose (d - 1) := by
  rw [Fintype.card_prod, Fintype.card_fin, card_boundedDegreeIndex_param]
  cases d with
  | zero => simp
  | succ k => simp

/-- Moment matrix dimension `M_{d+1}[1 y^f]` for each `ν_f` over `K_0`. -/
theorem card_sdp_K0_nu (n d : ℕ) :
    Fintype.card (BoundedDegreeIndex (Fin n ⊕ Fin n) (d + 1)) =
      (2 * n + d + 1).choose (d + 1) := by
  rw [card_boundedDegreeIndex_param, add_assoc]

/-- Alternate binomial representation of the moment matrix dimension for `ν_f` over `K_0`. -/
theorem card_sdp_K0_nu_eq_choose_param (n d : ℕ) :
    Fintype.card (BoundedDegreeIndex (Fin n ⊕ Fin n) (d + 1)) =
      (2 * n + d + 1).choose (2 * n) := by
  rw [card_sdp_K0_nu, show 2 * n + d + 1 = 2 * n + (d + 1) by omega, Nat.choose_symm_add]

/-- Repaired PMI localizing matrix dimension `M_d[Ξ y^f]` for each `ν_f` over `K_s`. -/
theorem card_sdp_Ks_nu_pmi (n d : ℕ) :
    Fintype.card (Fin n × BoundedDegreeIndex (Fin n ⊕ Fin n) d) = n * (2 * n + d).choose d := by
  rw [Fintype.card_prod, Fintype.card_fin, card_boundedDegreeIndex_param]

/-- Every non-PMI localizing block for `μ` has dimension at most that of `M_d[1 y]`. -/
theorem card_sdp_non_pmi_mu_le (n d : ℕ) (g : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    Fintype.card (BoundedDegreeIndex (Fin n ⊕ Fin n) (d - polyHalfDegree g)) ≤
      (2 * n + d).choose d := by
  rw [card_boundedDegreeIndex, card_paramIndex]
  have hle : d - polyHalfDegree g + 2 * n ≤ d + 2 * n := by omega
  have hch := Nat.choose_le_choose (2 * n) hle
  rwa [add_comm d (2 * n), Nat.choose_symm_add] at hch

/-- Every non-PMI localizing block for `ν_f` has dimension at most that of the moment block
`M_{d+1}[1 y^f]`. -/
theorem card_sdp_non_pmi_nu_le (n d : ℕ) (g : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    Fintype.card (BoundedDegreeIndex (Fin n ⊕ Fin n) (d + 1 - polyHalfDegree g)) ≤
      (2 * n + d + 1).choose (d + 1) := by
  rw [card_boundedDegreeIndex, card_paramIndex]
  have hle : d + 1 - polyHalfDegree g + 2 * n ≤ d + 1 + 2 * n := by omega
  have hch := Nat.choose_le_choose (2 * n) hle
  rwa [add_comm (d + 1) (2 * n), Nat.choose_symm_add, ← add_assoc] at hch

/-! ### 4. Global and approximate optimal plant recovery -/

/-- Under joint flatness of `(L_μ, L_ν)` at SDP optimality over `K_s` with `0 < δ`, the moment
hierarchy has zero relaxation gap and extracts `r ≥ 1` plants in `K_s` that globally minimize the
weighted frequency-domain MSE over `K_s`. -/
theorem exists_global_optimal_plants_Ks {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)} {δ : ℝ} (hδ : 0 < δ) {d k : ℕ}
    {L_μ : MvPolynomial (Fin n ⊕ Fin n) ℝ →ₗ[ℝ] ℝ}
    {L_ν : Fin N_f → MvPolynomial (Fin n ⊕ Fin n) ℝ →ₗ[ℝ] ℝ}
    (hG_deg : ∀ g ∈ Gset, polyHalfDegree g ≤ k)
    (hfeas : IsSumOfRatiosSDPFeasible d (fun _ ↦ 1) Gset (schurCohnPMI n δ)
      (fun f ↦ qPoly n (ω f)) L_μ L_ν)
    (hflat : IsFlatSumOfRatios d k (fun _ ↦ 1) L_μ L_ν)
    (hopt : sumOfRatiosSDPObj (fun f ↦ pPoly n (ω f) (G f) (W f)) L_ν ≤
      sysidSDP_Ks ω G W Gset δ d) :
    let r := (momentMatrix d L_μ).rank
    1 ≤ r ∧ sysidSDP_Ks ω G W Gset δ d = sysidOpt ω G W (KsSet Gset δ) ∧
    ∃ (pts : Fin r → Fin n ⊕ Fin n → ℝ) (w : Fin r → ℝ),
      Function.Injective pts ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, pts i ∈ KsSet Gset δ) ∧
      (∀ rPoly : MvPolynomial (Fin n ⊕ Fin n) ℝ, rPoly.totalDegree ≤ 2 * d →
        L_μ rPoly = ∑ i, w i * MvPolynomial.eval (pts i) rPoly) ∧
      (∀ f : Fin N_f, ∀ rPoly : MvPolynomial (Fin n ⊕ Fin n) ℝ,
        rPoly.totalDegree ≤ 2 * (d + 1) →
        L_ν f rPoly = ∑ i, (w i / MvPolynomial.eval (pts i) (qPoly n (ω f))) *
          MvPolynomial.eval (pts i) rPoly) ∧
      (∀ i, IsMinOn (fun x ↦ weightedFreqMSE ω G W (aPart x) (bPart x))
        (KsSet Gset δ) (pts i)) ∧
      (∀ i, weightedFreqMSE ω G W (aPart (pts i)) (bPart (pts i)) =
        sysidOpt ω G W (KsSet Gset δ)) := by
  intro r
  have hk1 : 1 ≤ k := (isFlatMomentMatrix_iff.mp (isFlatSumOfRatios_iff.mp hflat).1).1
  have hQ_deg : pmiHalfDegree (schurCohnPMI n δ) ≤ k :=
    (pmiHalfDegree_schurCohnPMI_le n δ).trans hk1
  have hq_deg : ∀ f : Fin N_f, polyHalfDegree (qPoly n (ω f)) ≤ 1 := fun f ↦
    polyHalfDegree_qPoly_le n (ω f)
  have hp_deg : ∀ f : Fin N_f, (pPoly n (ω f) (G f) (W f)).totalDegree ≤ 2 * (d + 1) := fun f ↦
    (totalDegree_pPoly_le n (ω f) (G f) (W f)).trans (by omega)
  have hq_pos : ∀ x ∈ MvPolynomial.basicClosedSet Gset ∩ pmiSet (schurCohnPMI n δ),
      ∀ f : Fin N_f, 0 < MvPolynomial.eval x (qPoly n (ω f)) := fun x hx ↦
    eval_qPoly_pos_of_mem_KsSet hδ ((KsSet_eq_basicClosedSet_inter_pmiSet Gset δ).symm ▸ hx)
  have hopt_ereal : (sumOfRatiosSDPObj (fun f ↦ pPoly n (ω f) (G f) (W f)) L_ν : EReal) ≤
      sysidSDP_KsEReal ω G W Gset δ d := by
    rw [sysidSDP_KsEReal_def, sumOfRatiosSDPEReal_eq_coe_sumOfRatiosSDP ⟨L_μ, L_ν, hfeas⟩
      (bddBelow_sysidSDP_Ks ω G W Gset δ d), ← sysidSDP_Ks_def]
    exact EReal.coe_le_coe_iff.mpr hopt
  rw [sysidSDP_KsEReal_def] at hopt_ereal
  obtain ⟨hr, hgap, pts, w, hinj, hw_pos, hw_sum, hpts_K, hrep_μ, hrep_ν, hmin, heval⟩ :=
    exists_global_optimal_atoms_of_isFlatSumOfRatios (schurCohnPMI_isSymm n δ) hG_deg hQ_deg
      hq_deg hp_deg hq_pos hfeas hflat hopt_ereal
  rw [← sysidSDP_Ks_def, ← KsSet_eq_basicClosedSet_inter_pmiSet, ← sysidRatOpt_def,
    ← sysidOpt_eq_sysidRatOpt_of_subset_regularLocus ω G W
      (ksSet_subset_regularLocus ω Gset hδ)] at hgap
  have hpts_Ks : ∀ i, pts i ∈ KsSet Gset δ := fun i ↦ by
    rw [KsSet_eq_basicClosedSet_inter_pmiSet]; exact hpts_K i
  have hmse_eq : ∀ i, weightedFreqMSE ω G W (aPart (pts i)) (bPart (pts i)) =
      sumOfRatiosEval (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) (pts i) :=
    fun i ↦ weightedFreqMSE_aPart_bPart_eq_sumOfRatiosEval ω G W
      (mem_regularLocus_iff.mp (ksSet_subset_regularLocus ω Gset hδ (hpts_Ks i)))
  have hopt_eq : sumOfRatiosOpt (fun f ↦ pPoly n (ω f) (G f) (W f))
      (fun f ↦ qPoly n (ω f)) (KsSet Gset δ) = sysidOpt ω G W (KsSet Gset δ) := by
    rw [← sysidRatOpt_def, ← sysidOpt_eq_sysidRatOpt_of_subset_regularLocus ω G W
      (ksSet_subset_regularLocus ω Gset hδ)]
  refine ⟨hr, hgap, pts, w, hinj, hw_pos, hw_sum, hpts_Ks, hrep_μ, hrep_ν, ?_, fun i ↦ ?_⟩
  · intro i y hy
    have hxy : sumOfRatiosEval (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f))
        (pts i) ≤ sumOfRatiosEval (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f))
        y := hmin i (by rwa [← KsSet_eq_basicClosedSet_inter_pmiSet])
    have hy_mse : weightedFreqMSE ω G W (aPart y) (bPart y) = sumOfRatiosEval
        (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) y :=
      weightedFreqMSE_aPart_bPart_eq_sumOfRatiosEval ω G W
        (mem_regularLocus_iff.mp (ksSet_subset_regularLocus ω Gset hδ hy))
    change weightedFreqMSE ω G W (aPart (pts i)) (bPart (pts i)) ≤
      weightedFreqMSE ω G W (aPart y) (bPart y)
    rw [hmse_eq i, hy_mse]
    exact hxy
  · have hi := heval i
    rw [← KsSet_eq_basicClosedSet_inter_pmiSet, hopt_eq] at hi
    rw [hmse_eq i, hi]

/-- Approximate optimal plant extraction over `K_s`: when the truncated moment matrix `M_d[1 y]`
is flat of rank `r'`, it yields `r' ≥ 1` distinct support points in `K_s`, and any extracted point
whose MSE lies in `[p^*_d, p^*_d + ε]` is `ε`-optimal in `[P^*, P^* + ε]`. -/
theorem exists_eps_optimal_plant_Ks {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)} {δ : ℝ} (hδ : 0 < δ) {d k : ℕ}
    {L_μ : MvPolynomial (Fin n ⊕ Fin n) ℝ →ₗ[ℝ] ℝ}
    {L_ν : Fin N_f → MvPolynomial (Fin n ⊕ Fin n) ℝ →ₗ[ℝ] ℝ}
    (hG_deg : ∀ g ∈ Gset, polyHalfDegree g ≤ k)
    (hfeas : IsSumOfRatiosSDPFeasible d (fun _ ↦ 1) Gset (schurCohnPMI n δ)
      (fun f ↦ qPoly n (ω f)) L_μ L_ν)
    (hflat : IsFlatMomentMatrix d k L_μ) :
    let r' := (momentMatrix d L_μ).rank
    1 ≤ r' ∧
    ∃ (pts : Fin r' → Fin n ⊕ Fin n → ℝ) (w : Fin r' → ℝ)
      (interp : Fin r' → MvPolynomial (Fin n ⊕ Fin n) ℝ),
      Function.Injective pts ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, pts i ∈ KsSet Gset δ) ∧
      (∀ rPoly : MvPolynomial (Fin n ⊕ Fin n) ℝ, rPoly.totalDegree ≤ 2 * d →
        L_μ rPoly = ∑ i, w i * MvPolynomial.eval (pts i) rPoly) ∧
      (∀ i, (interp i).totalDegree ≤ d - k) ∧
      (∀ i j, MvPolynomial.eval (pts j) (interp i) = if j = i then 1 else 0) ∧
      sysidSDP_Ks ω G W Gset δ d ≤ sysidOpt ω G W (KsSet Gset δ) ∧
      (∀ i, sysidOpt ω G W (KsSet Gset δ) ≤
        weightedFreqMSE ω G W (aPart (pts i)) (bPart (pts i))) ∧
      (∀ i (ε : ℝ),
        weightedFreqMSE ω G W (aPart (pts i)) (bPart (pts i)) ∈
          Set.Icc (sysidSDP_Ks ω G W Gset δ d) (sysidSDP_Ks ω G W Gset δ d + ε) →
        weightedFreqMSE ω G W (aPart (pts i)) (bPart (pts i)) ∈
          Set.Icc (sysidOpt ω G W (KsSet Gset δ)) (sysidOpt ω G W (KsSet Gset δ) + ε)) := by
  intro r'
  have hk1 : 1 ≤ k := (isFlatMomentMatrix_iff.mp hflat).1
  have hQ_deg : pmiHalfDegree (schurCohnPMI n δ) ≤ k :=
    (pmiHalfDegree_schurCohnPMI_le n δ).trans hk1
  obtain ⟨hr', pts, w, interp, hinj, hw_pos, hw_sum, hpts_K, hrep_μ, hdeg, heval, _, _⟩ :=
    exists_optimal_atoms_of_isFlatMomentMatrix_only (p := fun f ↦ pPoly n (ω f) (G f) (W f))
      (schurCohnPMI_isSymm n δ) hG_deg hQ_deg hfeas hflat
  have hpts_Ks : ∀ i, pts i ∈ KsSet Gset δ := fun i ↦ by
    rw [KsSet_eq_basicClosedSet_inter_pmiSet]; exact hpts_K i
  have hKne : (KsSet Gset δ).Nonempty := ⟨pts ⟨0, hr'⟩, hpts_Ks ⟨0, hr'⟩⟩
  have hlb : sysidSDP_Ks ω G W Gset δ d ≤ sysidOpt ω G W (KsSet Gset δ) :=
    sysidSDP_Ks_le_opt ω G W hδ hKne d
  have hopt_le : ∀ i, sysidOpt ω G W (KsSet Gset δ) ≤
      weightedFreqMSE ω G W (aPart (pts i)) (bPart (pts i)) := fun i ↦
    sysidOpt_le_eval ω G W (hpts_Ks i)
  refine ⟨hr', pts, w, interp, hinj, hw_pos, hw_sum, hpts_Ks, hrep_μ, hdeg, heval, hlb, hopt_le,
    fun i ε hmem ↦ ⟨hopt_le i, by linarith [hmem.2]⟩⟩

/-- When extracted support points in `K_s` achieve a convex-combination MSE within `ε` of
`sysidOpt ω G W (KsSet Gset δ)`, at least one extracted plant is `ε`-optimal. -/
theorem exists_eps_optimal_plant_Ks_of_weighted_sum {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (G W : Fin N_f → ℂ) {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)} {δ : ℝ} (hδ : 0 < δ)
    {r : ℕ} {pts : Fin r → Fin n ⊕ Fin n → ℝ} {w : Fin r → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hpts : ∀ i, pts i ∈ KsSet Gset δ)
    {ε : ℝ}
    (hsum : ∑ i, w i * weightedFreqMSE ω G W (aPart (pts i)) (bPart (pts i)) ≤
      sysidOpt ω G W (KsSet Gset δ) + ε) :
    ∃ i : Fin r, pts i ∈ KsSet Gset δ ∧
      weightedFreqMSE ω G W (aPart (pts i)) (bPart (pts i)) ∈
        Set.Icc (sysidOpt ω G W (KsSet Gset δ)) (sysidOpt ω G W (KsSet Gset δ) + ε) := by
  have hsum' : ∑ i, w i * sumOfRatiosEval (fun f ↦ pPoly n (ω f) (G f) (W f))
      (fun f ↦ qPoly n (ω f)) (pts i) ≤
      sumOfRatiosOpt (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f))
        (KsSet Gset δ) + ε := by
    rw [← sysidRatOpt_def, ← sysidOpt_eq_sysidRatOpt_of_subset_regularLocus ω G W
      (ksSet_subset_regularLocus ω Gset hδ)]
    refine hsum.trans_eq' (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [weightedFreqMSE_aPart_bPart_eq_sumOfRatiosEval ω G W
      (mem_regularLocus_iff.mp (ksSet_subset_regularLocus ω Gset hδ (hpts i)))]
  obtain ⟨i, hiK, hi_ub⟩ := exists_eps_optimal_atom_of_weighted_sum_le hw_pos hw_sum hpts hsum'
  rw [← sysidRatOpt_def, ← sysidOpt_eq_sysidRatOpt_of_subset_regularLocus ω G W
    (ksSet_subset_regularLocus ω Gset hδ),
    ← weightedFreqMSE_aPart_bPart_eq_sumOfRatiosEval ω G W
      (mem_regularLocus_iff.mp (ksSet_subset_regularLocus ω Gset hδ hiK))] at hi_ub
  exact ⟨i, hiK, sysidOpt_le_eval ω G W hiK, hi_ub⟩

/-! ### 5. Fixed third-order system example -/

/-- The `11` uniformly spaced grid frequencies `(f * π) / 10` for `f = 0, ..., 10`. -/
noncomputable def omega11 : Fin 11 → ℝ := fun f ↦ (f.1 : ℝ) * Real.pi / 10
theorem omega11_def : omega11 = fun f : Fin 11 ↦ (f.1 : ℝ) * Real.pi / 10 := by rfl
@[simp, grind =] theorem omega11_apply (f : Fin 11) : omega11 f = (f.1 : ℝ) * Real.pi / 10 := by
  rfl

/-- Unit frequency weights `W f = 1` across the `11` frequencies. -/
def weights11 : Fin 11 → ℂ := fun _ ↦ 1
theorem weights11_def : weights11 = fun _ : Fin 11 ↦ (1 : ℂ) := by rfl
@[simp, grind =] theorem weights11_apply (f : Fin 11) : weights11 f = 1 := by rfl

/-- Box constraints `‖(a, b)‖_∞ ≤ 2` defining `K_0` for the third-order benchmark. -/
noncomputable def boxG3 : Set (MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) :=
  (Set.range fun i ↦ MvPolynomial.X i - MvPolynomial.C (-2)) ∪
    (Set.range fun i ↦ MvPolynomial.C 2 - MvPolynomial.X i)
theorem boxG3_def : boxG3 =
    (Set.range fun i : Fin 3 ⊕ Fin 3 ↦ MvPolynomial.X i - MvPolynomial.C (-2)) ∪
      (Set.range fun i : Fin 3 ⊕ Fin 3 ↦ MvPolynomial.C 2 - MvPolynomial.X i) := by rfl

theorem mem_K0Set_boxG3_iff {x : Fin 3 ⊕ Fin 3 → ℝ} :
    x ∈ K0Set boxG3 ↔ ∀ i : Fin 3 ⊕ Fin 3, -2 ≤ x i ∧ x i ≤ 2 := by
  rw [mem_K0Set_iff, boxG3_def]
  constructor
  · intro h i
    have h1 := h (MvPolynomial.X i - MvPolynomial.C (-2)) (Or.inl ⟨i, rfl⟩)
    have h2 := h (MvPolynomial.C 2 - MvPolynomial.X i) (Or.inr ⟨i, rfl⟩)
    simp only [map_sub, eval_X, map_neg, map_ofNat] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro h g (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · simp only [map_sub, eval_X, map_neg, map_ofNat]; linarith [(h i).1]
    · simp only [map_sub, map_ofNat, eval_X]; linarith [(h i).2]

/-- Stability margin `δ = 10⁻⁴` used for the third-order benchmark. -/
noncomputable def deltaEx1 : ℝ := 1 / 10000
theorem deltaEx1_def : deltaEx1 = 1 / 10000 := by rfl
theorem deltaEx1_pos : 0 < deltaEx1 := by rw [deltaEx1_def]; norm_num

/-- Ground-truth denominator coefficients `a_∘ = (-0.18, -0.134, -0.637)`. -/
noncomputable def aCirc3 : Fin 3 → ℝ := ![-18 / 100, -134 / 1000, -637 / 1000]
theorem aCirc3_def : aCirc3 = ![-18 / 100, -134 / 1000, -637 / 1000] := by rfl

/-- Ground-truth numerator coefficients `b_∘ = (2, 0, -1)`. -/
noncomputable def bCirc3 : Fin 3 → ℝ := ![2, 0, -1]
theorem bCirc3_def : bCirc3 = ![2, 0, -1] := by rfl

/-- Recovered denominator coefficients `a_hat = (-0.1415, -0.2016, -0.6107)`. -/
noncomputable def aHat3 : Fin 3 → ℝ := ![-1415 / 10000, -2016 / 10000, -6107 / 10000]
theorem aHat3_def : aHat3 = ![-1415 / 10000, -2016 / 10000, -6107 / 10000] := by rfl

/-- Recovered numerator coefficients `b_hat = (1.978, 0.0835, -1.109)`. -/
noncomputable def bHat3 : Fin 3 → ℝ := ![1978 / 1000, 835 / 10000, -1109 / 1000]
theorem bHat3_def : bHat3 = ![1978 / 1000, 835 / 10000, -1109 / 1000] := by rfl

/-- Finiteness of the third-order benchmark generator set `boxG3`. -/
theorem boxG3_finite : boxG3.Finite := by
  rw [boxG3_def]
  exact (Set.finite_range _).union (Set.finite_range _)

/-- Archimedean quadratic-module property of `boxG3`. -/
theorem boxG3_isArchimedean :
    (AddSubmonoid.quadraticModuleClosure boxG3).IsArchimedeanQuadraticModule := by
  refine isArchimedeanQuadraticModule_of_box_bounds (G := boxG3)
    (a := fun _ ↦ -2) (b := fun _ ↦ 2) ?_ ?_
  · intro i; rw [boxG3_def]; exact Or.inl ⟨i, rfl⟩
  · intro i; rw [boxG3_def]; exact Or.inr ⟨i, rfl⟩

/-- Every generator in `boxG3` has half-degree at most `1`. -/
theorem polyHalfDegree_mem_boxG3_le {g : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ} (hg : g ∈ boxG3) :
    polyHalfDegree g ≤ 1 := by
  rw [polyHalfDegree_le_iff, boxG3_def] at *; rcases hg with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · dsimp only; rw [sub_eq_add_neg, ← map_neg]
    exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
  · dsimp only; rw [sub_eq_add_neg]
    have hneg : (-MvPolynomial.X i : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ).totalDegree ≤ 1 := by
      rw [show (-MvPolynomial.X i : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) = (-1 : ℝ) • MvPolynomial.X i
        by simp]
      exact (MvPolynomial.totalDegree_smul_le _ _).trans (by simp)
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (hneg.trans (by omega)))

/-- Exact complex factorization and open-unit-disk root localization for the ground-truth
denominator reciprocal polynomial `schurCohnRecipPoly 3 aCirc3`. -/
theorem schurCohnRecipPoly_aCirc3_factor :
    (∀ z : ℂ, Polynomial.aeval z (Polynomial.schurCohnRecipPoly 3 aCirc3) =
      (z - 98 / 100) * (z - (-4 / 10 + 7 / 10 * Complex.I)) *
        (z - (-4 / 10 - 7 / 10 * Complex.I))) ∧
    (∀ z : ℂ, Polynomial.aeval z (Polynomial.schurCohnRecipPoly 3 aCirc3) = 0 ↔
      z = 98 / 100 ∨ z = -4 / 10 + 7 / 10 * Complex.I ∨ z = -4 / 10 - 7 / 10 * Complex.I) ∧
    ‖(98 / 100 : ℂ)‖ < 1 ∧ ‖(-4 / 10 + 7 / 10 * Complex.I : ℂ)‖ < 1 ∧
    ‖(-4 / 10 - 7 / 10 * Complex.I : ℂ)‖ < 1 ∧
    (Polynomial.schurCohnRecipPoly 3 aCirc3).HasRootsInUnitDisk := by
  have hfac : ∀ z : ℂ, Polynomial.aeval z (Polynomial.schurCohnRecipPoly 3 aCirc3) =
      (z - 98 / 100) * (z - (-4 / 10 + 7 / 10 * Complex.I)) *
        (z - (-4 / 10 - 7 / 10 * Complex.I)) := fun z ↦ by
    rw [Polynomial.aeval_schurCohnRecipPoly, Fin.sum_univ_three, aCirc3_def]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hroots : ∀ z : ℂ, Polynomial.aeval z (Polynomial.schurCohnRecipPoly 3 aCirc3) = 0 ↔
      z = 98 / 100 ∨ z = -4 / 10 + 7 / 10 * Complex.I ∨ z = -4 / 10 - 7 / 10 * Complex.I :=
    fun z ↦ by
      rw [hfac z, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, or_assoc]
  have hn1 : ‖(98 / 100 : ℂ)‖ < 1 := by
    rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    norm_num
  have hn2 : ‖(-4 / 10 + 7 / 10 * Complex.I : ℂ)‖ < 1 := by
    rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    simp; norm_num
  have hn3 : ‖(-4 / 10 - 7 / 10 * Complex.I : ℂ)‖ < 1 := by
    rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    simp; norm_num
  refine ⟨hfac, hroots, hn1, hn2, hn3, Polynomial.hasRootsInUnitDisk_iff.mpr fun z hz ↦ ?_⟩
  rcases (hroots z).mp hz with rfl | rfl | rfl <;> assumption

private lemma abs_mul_sq_add_two_mul {a x y : ℝ} :
    0 ≤ |a| * (x ^ 2 + y ^ 2) + 2 * a * x * y := by
  rcases le_total a 0 with ha | ha
  · rw [abs_of_nonpos ha]; nlinarith [sq_nonneg (x - y)]
  · rw [abs_of_nonneg ha]; nlinarith [sq_nonneg (x + y)]

private lemma posSemidef_fin3_of_diagDom {M : Matrix (Fin 3) (Fin 3) ℝ} (hSymm : M.IsSymm)
    (h0 : |M 0 1| + |M 0 2| ≤ M 0 0) (h1 : |M 0 1| + |M 1 2| ≤ M 1 1)
    (h2 : |M 0 2| + |M 1 2| ≤ M 2 2) : M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hSymm)
    fun v ↦ ?_
  have h10 : M 1 0 = M 0 1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm 0) 1
  have h20 : M 2 0 = M 0 2 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm 0) 2
  have h21 : M 2 1 = M 1 2 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm 1) 2
  have hdot : star v ⬝ᵥ M *ᵥ v =
      M 0 0 * v 0 ^ 2 + M 1 1 * v 1 ^ 2 + M 2 2 * v 2 ^ 2 +
        2 * M 0 1 * v 0 * v 1 + 2 * M 0 2 * v 0 * v 2 + 2 * M 1 2 * v 1 * v 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, h10, h20, h21]
    ring
  rw [hdot]
  have hp01 := abs_mul_sq_add_two_mul (a := M 0 1) (x := v 0) (y := v 1)
  have hp02 := abs_mul_sq_add_two_mul (a := M 0 2) (x := v 0) (y := v 2)
  have hp12 := abs_mul_sq_add_two_mul (a := M 1 2) (x := v 1) (y := v 2)
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

private lemma schurCohnMatrix_fin3_entries (a : Fin 3 → ℝ) :
    Polynomial.schurCohnMatrix 3 a 0 0 = 1 - a 2 ^ 2 ∧
    Polynomial.schurCohnMatrix 3 a 0 1 = a 0 - a 1 * a 2 ∧
    Polynomial.schurCohnMatrix 3 a 0 2 = a 1 - a 0 * a 2 ∧
    Polynomial.schurCohnMatrix 3 a 1 1 = 1 + a 0 ^ 2 - a 1 ^ 2 - a 2 ^ 2 ∧
    Polynomial.schurCohnMatrix 3 a 1 2 = a 0 - a 1 * a 2 ∧
    Polynomial.schurCohnMatrix 3 a 2 2 = 1 - a 2 ^ 2 := by
  simp only [Polynomial.schurCohnMatrix_apply, Polynomial.schurCohnUpperToeplitz_apply,
    Polynomial.schurCohnRevToeplitz_apply, Polynomial.schurCohnCoeff_apply, Fin.sum_univ_three,
    Fin.le_iff_val_le_val, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- The ground-truth third-order plant `(aCirc3, bCirc3)` belongs to `KsSet boxG3 deltaEx1`. -/
theorem aCirc3_mem_KsSet : mkParam aCirc3 bCirc3 ∈ KsSet boxG3 deltaEx1 := by
  rw [mem_KsSet_iff]
  refine ⟨mem_K0Set_boxG3_iff.mpr fun i ↦ ?_, mem_schurStableMargin_iff.mpr ?_⟩
  · rcases i with i | i <;> fin_cases i <;>
      simp [aCirc3_def, bCirc3_def] <;> norm_num
  · rw [aPart_mkParam]
    set M := Polynomial.schurCohnMatrix 3 aCirc3 - deltaEx1 • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    have hSymm : M.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
        (Polynomial.isSymm_schurCohnMatrix 3 aCirc3).eq]
    obtain ⟨e00, e01, e02, e11, e12, e22⟩ := schurCohnMatrix_fin3_entries aCirc3
    have hM00 : M 0 0 = 1 - aCirc3 2 ^ 2 - deltaEx1 := by
      dsimp only [M]
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, e00]
    have hM01 : M 0 1 = aCirc3 0 - aCirc3 1 * aCirc3 2 := by
      dsimp only [M]
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne (by decide), smul_zero,
        sub_zero, e01]
    have hM02 : M 0 2 = aCirc3 1 - aCirc3 0 * aCirc3 2 := by
      dsimp only [M]
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne (by decide), smul_zero,
        sub_zero, e02]
    have hM11 : M 1 1 = 1 + aCirc3 0 ^ 2 - aCirc3 1 ^ 2 - aCirc3 2 ^ 2 - deltaEx1 := by
      dsimp only [M]
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, e11]
    have hM12 : M 1 2 = aCirc3 0 - aCirc3 1 * aCirc3 2 := by
      dsimp only [M]
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne (by decide), smul_zero,
        sub_zero, e12]
    have hM22 : M 2 2 = 1 - aCirc3 2 ^ 2 - deltaEx1 := by
      dsimp only [M]
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, e22]
    refine posSemidef_fin3_of_diagDom hSymm ?_ ?_ ?_
    · rw [hM00, hM01, hM02, aCirc3_def, deltaEx1_def]; norm_num
    · rw [hM01, hM11, hM12, aCirc3_def, deltaEx1_def]; norm_num
    · rw [hM02, hM12, hM22, aCirc3_def, deltaEx1_def]; norm_num

/-- The recovered third-order plant `(aHat3, bHat3)` belongs to `KsSet boxG3 deltaEx1`. -/
theorem aHat3_mem_KsSet : mkParam aHat3 bHat3 ∈ KsSet boxG3 deltaEx1 := by
  rw [mem_KsSet_iff]
  refine ⟨mem_K0Set_boxG3_iff.mpr fun i ↦ ?_, mem_schurStableMargin_iff.mpr ?_⟩
  · rcases i with i | i <;> fin_cases i <;>
      simp [aHat3_def, bHat3_def] <;> norm_num
  · rw [aPart_mkParam]
    set M := Polynomial.schurCohnMatrix 3 aHat3 - deltaEx1 • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    have hSymm : M.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
        (Polynomial.isSymm_schurCohnMatrix 3 aHat3).eq]
    obtain ⟨e00, e01, e02, e11, e12, e22⟩ := schurCohnMatrix_fin3_entries aHat3
    have hM00 : M 0 0 = 1 - aHat3 2 ^ 2 - deltaEx1 := by
      dsimp only [M]
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, e00]
    have hM01 : M 0 1 = aHat3 0 - aHat3 1 * aHat3 2 := by
      dsimp only [M]
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne (by decide), smul_zero,
        sub_zero, e01]
    have hM02 : M 0 2 = aHat3 1 - aHat3 0 * aHat3 2 := by
      dsimp only [M]
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne (by decide), smul_zero,
        sub_zero, e02]
    have hM11 : M 1 1 = 1 + aHat3 0 ^ 2 - aHat3 1 ^ 2 - aHat3 2 ^ 2 - deltaEx1 := by
      dsimp only [M]
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, e11]
    have hM12 : M 1 2 = aHat3 0 - aHat3 1 * aHat3 2 := by
      dsimp only [M]
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne (by decide), smul_zero,
        sub_zero, e12]
    have hM22 : M 2 2 = 1 - aHat3 2 ^ 2 - deltaEx1 := by
      dsimp only [M]
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, e22]
    refine posSemidef_fin3_of_diagDom hSymm ?_ ?_ ?_
    · rw [hM00, hM01, hM02, aHat3_def, deltaEx1_def]; norm_num
    · rw [hM01, hM11, hM12, aHat3_def, deltaEx1_def]; norm_num
    · rw [hM02, hM12, hM22, aHat3_def, deltaEx1_def]; norm_num

/-- The recovered denominator reciprocal polynomial `schurCohnRecipPoly 3 aHat3` is
Schur-stable. -/
theorem aHat3_hasRootsInUnitDisk :
    (Polynomial.schurCohnRecipPoly 3 aHat3).HasRootsInUnitDisk := by
  have hx :=
    schurStableMargin_subset_schurStableOpen deltaEx1_pos (mem_KsSet_iff.mp aHat3_mem_KsSet).2
  simpa only [mem_schurStableOpen_iff_hasRootsInUnitDisk, aPart_mkParam] using hx

/-- Explicit rational transfer function formula for the ground-truth third-order system. -/
theorem transferFunction_aCirc3_bCirc3 (z : ℂ) :
    transferFunction aCirc3 bCirc3 z =
      (2 * z⁻¹ - z⁻¹ ^ 3) /
        (1 - (18 / 100 : ℂ) * z⁻¹ - (134 / 1000 : ℂ) * z⁻¹ ^ 2 - (637 / 1000 : ℂ) * z⁻¹ ^ 3) := by
  rw [transferFunction_apply, numPolyVal_apply, denPolyVal_apply, Fin.sum_univ_three,
    Fin.sum_univ_three, aCirc3_def, bCirc3_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  push_cast; ring

/-- Explicit rational transfer function formula for the recovered third-order system. -/
theorem transferFunction_aHat3_bHat3 (z : ℂ) :
    transferFunction aHat3 bHat3 z =
      ((1978 / 1000 : ℂ) * z⁻¹ + (835 / 10000 : ℂ) * z⁻¹ ^ 2 - (1109 / 1000 : ℂ) * z⁻¹ ^ 3) /
        (1 - (1415 / 10000 : ℂ) * z⁻¹ - (2016 / 10000 : ℂ) * z⁻¹ ^ 2 -
          (6107 / 10000 : ℂ) * z⁻¹ ^ 3) := by
  rw [transferFunction_apply, numPolyVal_apply, denPolyVal_apply, Fin.sum_univ_three,
    Fin.sum_univ_three, aHat3_def, bHat3_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  push_cast; ring

/-- Standing assumptions for the fixed third-order system identification benchmark hold for both
the ground-truth plant and the recovered plant. -/
theorem ex1_assumption1_assumption2 :
    Assumption1 boxG3 aCirc3 bCirc3 ∧ Assumption1 boxG3 aHat3 bHat3 ∧
      Assumption2 boxG3 omega11 := by
  have hcK0 : mkParam aCirc3 bCirc3 ∈ K0Set boxG3 := (mem_KsSet_iff.mp aCirc3_mem_KsSet).1
  have hhK0 : mkParam aHat3 bHat3 ∈ K0Set boxG3 := (mem_KsSet_iff.mp aHat3_mem_KsSet).1
  have hcReg : mkParam aCirc3 bCirc3 ∈ regularLocus 3 11 omega11 :=
    ksSet_subset_regularLocus omega11 boxG3 deltaEx1_pos aCirc3_mem_KsSet
  exact ⟨assumption1_iff.mpr ⟨boxG3_finite, boxG3_isArchimedean, hcK0⟩,
    assumption1_iff.mpr ⟨boxG3_finite, boxG3_isArchimedean, hhK0⟩,
    assumption2_iff.mpr ⟨mkParam aCirc3 bCirc3, hcK0, hcReg⟩⟩

/-- Global optimality certificate for the recovered third-order plant `(aHat3, bHat3)`: for any
measured frequency response `G` and any relaxation order `d`, if the SDP lower bound meets the
evaluated MSE of `(aHat3, bHat3)`, then `(aHat3, bHat3)` is a global minimizer over
`KsSet boxG3 deltaEx1` and attains `sysidOpt`. -/
theorem ex1_global_optimality_certificate (G : Fin 11 → ℂ) (d : ℕ)
    (hcert : weightedFreqMSE omega11 G weights11 aHat3 bHat3 ≤
      sysidSDP_Ks omega11 G weights11 boxG3 deltaEx1 d) :
    IsMinOn (fun x ↦ weightedFreqMSE omega11 G weights11 (aPart x) (bPart x))
      (KsSet boxG3 deltaEx1) (mkParam aHat3 bHat3) ∧
    weightedFreqMSE omega11 G weights11 aHat3 bHat3 =
      sysidOpt omega11 G weights11 (KsSet boxG3 deltaEx1) ∧
    sysidSDP_Ks omega11 G weights11 boxG3 deltaEx1 d =
      sysidOpt omega11 G weights11 (KsSet boxG3 deltaEx1) := by
  have hmem := aHat3_mem_KsSet
  have hKne : (KsSet boxG3 deltaEx1).Nonempty := ⟨mkParam aHat3 bHat3, hmem⟩
  have hlb := sysidSDP_Ks_le_opt omega11 G weights11 deltaEx1_pos hKne d
  have hub := sysidOpt_le_eval omega11 G weights11 hmem
  rw [aPart_mkParam, bPart_mkParam] at hub
  have hmse_eq : weightedFreqMSE omega11 G weights11 aHat3 bHat3 =
      sysidOpt omega11 G weights11 (KsSet boxG3 deltaEx1) := by linarith
  have hsdp_eq : sysidSDP_Ks omega11 G weights11 boxG3 deltaEx1 d =
      sysidOpt omega11 G weights11 (KsSet boxG3 deltaEx1) := by linarith
  refine ⟨fun y hy ↦ ?_, hmse_eq, hsdp_eq⟩
  change weightedFreqMSE omega11 G weights11 (aPart (mkParam aHat3 bHat3))
      (bPart (mkParam aHat3 bHat3)) ≤
    weightedFreqMSE omega11 G weights11 (aPart y) (bPart y)
  rw [aPart_mkParam, bPart_mkParam, hmse_eq]
  exact sysidOpt_le_eval omega11 G weights11 hy

end Papers.arxiv_2312_15722
