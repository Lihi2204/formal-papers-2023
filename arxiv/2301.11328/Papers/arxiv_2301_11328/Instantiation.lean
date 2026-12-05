module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umut Demirhan, Ahmed Alkhateeb, "Cell-Free
   ISAC MIMO Systems: Joint Sensing and Communication Beamforming", arXiv:2301.11328 (v1),
   https://arxiv.org/abs/2301.11328. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11328.SystemModel
public import Papers.arxiv_2301_11328.PowerAllocationSDP
public import Papers.arxiv_2301_11328.JointBeamformingSDP
public import Papers.arxiv_2301_11328.PrioritizedBeamforming
public import Papers.arxiv_2301_11328.SensingStreamBounds

/-!
# Concrete Domain Instantiation and Section V-B Eigenvalue Verification

This module instantiates the cell-free ISAC MIMO system model and all main optimization
formulations (`(P1.2)`, `(P1.2-SOCP)`, `(P2.1)`, `(P2.1-SDP)`, `(P2.1-SDR)`, `(P3.1a)`,
`(P3.1b)`, `(P3.1-SDP)`, and Remark 2 / Proposition 3) on a concrete, non-degenerate two-AP,
two-antenna system ($M_t = 2$, $M_r = 1$, $N_t = 2$, $U = 1$, $Q = 1$) with non-collinear ULA
steering vectors and unit-gain sensing/communication channels.

It also formally verifies the exact eigenvalue factor $\nu_m^\star = N_t \bar{\zeta}_m$ for the
diagonal blocks $\mathbf{A}_m - \nu_m^\star \mathbf{I}_{N_t}$ in Section V-B (`JSC_journal.tex`,
line 419), demonstrating on $N_t = 2, \bar{\zeta}_m = 1$ that $\nu_m^\star = \bar{\zeta}_m = 1$
produces an invertible matrix with trivial nullspace whereas $\nu_m^\star = N_t \bar{\zeta}_m = 2$
places $\mathbf{a}(\theta_m)$ in the nullspace with matrix rank $M_t(N_t - 1) = 2$.
-/

public section

namespace Papers.arxiv_2301_11328

open scoped ComplexOrder InnerProductSpace Matrix
open Complex Matrix

noncomputable section

/-- Non-collinear array steering vectors for $M_t = 2$ transmit APs with $N_t = 2$ antennas:
$\mathbf{a}(\theta_0) = [1, 1]^T$ and $\mathbf{a}(\theta_1) = [1, -1]^T$. -/
@[expose] def exATx : Fin 2 → Fin 2 → ℂ
  | 0 => ![1, 1]
  | 1 => ![1, -1]

/-- Unit sensing channel variances $\zeta_{m_t, m_r}^2 = 1$ for $M_t = 2, M_r = 1$. -/
@[expose] def exZetaSq : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1

/-- Unit radar receiver noise variance $\varsigma_0^2 = 1$. -/
@[expose] def exVarsigmaSq : Fin 1 → ℝ := fun _ ↦ 1

/-- Orthogonal per-AP communication channels for $U = 1$:
$\mathbf{h}_{0,0} = [1, 0]^T$ and $\mathbf{h}_{1,0} = [0, 1]^T$. -/
@[expose] def exH : Fin 2 → Fin 1 → Fin 2 → ℂ
  | 0, 0 => ![1, 0]
  | 1, 0 => ![0, 1]

/-- Target SINR threshold $\gamma_0 = 1$. -/
@[expose] def exGamma : Fin 1 → ℝ := fun _ ↦ 1

/-- Communication receiver noise variance $\sigma_0^2 = 1$. -/
@[expose] def exSigmaSq : Fin 1 → ℝ := fun _ ↦ 1

/-- Per-AP transmit power budget $P_m = 4$. -/
@[expose] def exPower : Fin 2 → ℝ := fun _ ↦ 4

/-- Joint communication and sensing beamforming vectors ($U = 1, Q = 1$) on the two-AP system:
communication beam $\mathbf{f}_{0,0} = [1, 0]^T, \mathbf{f}_{1,0} = [0, 1]^T$ and
zero-interference sensing beam $\mathbf{f}_{0,1} = [0, 1]^T, \mathbf{f}_{1,1} = [1, 0]^T$. -/
@[expose] def exBeam : Fin 2 → Fin 1 ⊕ Fin 1 → Fin 2 → ℂ
  | 0, Sum.inl 0 => ![1, 0]
  | 1, Sum.inl 0 => ![0, 1]
  | 0, Sum.inr 0 => ![0, 1]
  | 1, Sum.inr 0 => ![1, 0]

/-- Unit-norm pre-determined beams matching `exBeam` for fixed-beam power allocation. -/
@[expose] def exUnitBeam : Fin 2 → Fin 1 ⊕ Fin 1 → Fin 2 → ℂ := exBeam

/-- Feasible power allocation $p_{ms} = 1$ for every AP $m \in \{0, 1\}$ and stream $s$. -/
@[expose] def exPowerAlloc : Fin 2 → Fin 1 ⊕ Fin 1 → ℝ := fun _ _ ↦ 1

lemma exATx_vecNormSq (m : Fin 2) : vecNormSq (exATx m) = 2 := by
  fin_cases m <;> simp [vecNormSq_def, exATx, Fin.sum_univ_two] <;> norm_num

lemma exATx_ne_zero (m : Fin 2) : exATx m ≠ 0 := by
  intro h0
  have hnorm := exATx_vecNormSq m
  rw [h0] at hnorm
  simp [vecNormSq_def] at hnorm

lemma exTotalSensingGain (m : Fin 2) : totalSensingGain exZetaSq m = 1 := by
  simp [totalSensingGain_def, exZetaSq]

lemma exBeam_commSinr : commSinr exH exBeam exSigmaSq 0 = 4 := by
  rw [← commSinrPerAp_eq_commSinr, commSinrPerAp_def]
  simp only [exH, exBeam, exSigmaSq, dotProduct, Pi.star_apply, Fin.sum_univ_two,
    Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton, Finset.sum_empty,
    Matrix.cons_val_zero, Matrix.cons_val_one, star_one, star_zero, one_mul, zero_mul,
    add_zero, zero_add]
  have h11 : (1 : ℂ) + 1 = 2 := by norm_num
  have h2 : Complex.normSq (2 : ℂ) = 4 := by norm_num
  rw [h11, h2]
  norm_num

lemma exBeam_sensingSnr : sensingSnr exATx exBeam exZetaSq exVarsigmaSq = 4 := by
  simp only [sensingSnr_def, vecNormSq_def, exATx, exBeam, exZetaSq, exVarsigmaSq,
    dotProduct, Pi.star_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fintype.sum_sum_type,
    Matrix.cons_val_zero, Matrix.cons_val_one, star_one, star_neg, one_mul, neg_mul,
    add_zero, zero_add, Complex.normSq_one, Complex.normSq_neg]
  norm_num

/-- Joint feasibility and objective witness for `(P2.1)`, `(P2.1-SDP)`, and `(P2.1-SDR)` on the
non-degenerate two-AP cell-free ISAC system (`IsFeasibleP21`, `IsFeasibleP21Sdp`,
`IsFeasibleP21Sdr`, and `sensingSnr = sensingSnrSdp = 4`). -/
theorem exampleSystem_feasibleP21_and_sdp :
    IsFeasibleP21 exH exGamma exSigmaSq exPower exBeam ∧
    IsFeasibleP21Sdp (ιQ := Fin 1) exH exGamma exSigmaSq exPower
      (fun u : Fin 1 ↦ outerSelf (stackedBeam exBeam (Sum.inl u)))
      (∑ q : Fin 1, outerSelf (stackedBeam exBeam (Sum.inr q))) ∧
    IsFeasibleP21Sdr exH exGamma exSigmaSq exPower
      (fun u : Fin 1 ↦ outerSelf (stackedBeam exBeam (Sum.inl u)))
      (∑ q : Fin 1, outerSelf (stackedBeam exBeam (Sum.inr q))) ∧
    sensingSnrSdp exATx exZetaSq exVarsigmaSq
      (fun s : Fin 1 ⊕ Fin 1 ↦ outerSelf (stackedBeam exBeam s)) = 4 := by
  have hp21 : IsFeasibleP21 exH exGamma exSigmaSq exPower exBeam := by
    refine ⟨fun u ↦ ?_, fun m ↦ ?_⟩
    · have hu : u = 0 := Subsingleton.elim u 0
      subst hu
      rw [exBeam_commSinr]
      simp [exGamma]
    · fin_cases m <;>
        simp [exBeam, exPower, vecNormSq_def, Fin.sum_univ_two] <;>
        norm_num
  have hgamma : ∀ u : Fin 1, 0 < exGamma u := fun _ ↦ by simp [exGamma]
  have hsigma : ∀ u : Fin 1, 0 < exSigmaSq u := fun _ ↦ by simp [exSigmaSq]
  have hsdp :
      IsFeasibleP21Sdp (ιQ := Fin 1) exH exGamma exSigmaSq exPower
        (fun u : Fin 1 ↦ outerSelf (stackedBeam exBeam (Sum.inl u)))
        (∑ q : Fin 1, outerSelf (stackedBeam exBeam (Sum.inr q))) :=
    (feasibleP21_to_p21Sdp (aTx := exATx) (zetaSq := exZetaSq) (varsigSq := exVarsigmaSq)
      hp21 hgamma hsigma).1
  have hsdr := p21Sdr_relaxes_p21Sdp hsdp
  have hsnr :
      sensingSnrSdp exATx exZetaSq exVarsigmaSq
        (fun s : Fin 1 ⊕ Fin 1 ↦ outerSelf (stackedBeam exBeam s)) = 4 := by
    rw [← sensingSnr_eq_sensingSnrSdp, exBeam_sensingSnr]
  exact ⟨hp21, hsdp, hsdr, hsnr⟩

/-- Joint feasibility witness for `(P1.2)` and its SOCP reformulation `(P1.2-SOCP)` on the
non-degenerate two-AP cell-free ISAC system (`IsFeasibleP12` and `IsFeasibleP12Socp`). -/
theorem exampleSystem_feasibleP12_and_socp :
    IsFeasibleP12 exH (fun m q ↦ exBeam m (Sum.inr q)) exSigmaSq exPower 1
      (fun m u ↦ exBeam m (Sum.inl u)) ∧
    IsFeasibleP12Socp exH (fun m q ↦ exBeam m (Sum.inr q)) exSigmaSq exPower 1
      (fun m u ↦ exBeam m (Sum.inl u)) := by
  have hp12 : IsFeasibleP12 exH (fun m q ↦ exBeam m (Sum.inr q)) exSigmaSq exPower 1
      (fun m u ↦ exBeam m (Sum.inl u)) := by
    refine ⟨fun u ↦ ?_, fun m ↦ ?_⟩
    · have hu : u = 0 := Subsingleton.elim u 0
      subst hu
      have hcomm :
          commSinr exH
            (fun m s ↦ Sum.elim (fun u' ↦ exBeam m (Sum.inl u'))
              (fun q ↦ exBeam m (Sum.inr q)) s) exSigmaSq 0 = 4 := by
        convert exBeam_commSinr using 2
        ext m s i
        cases s <;> rfl
      rw [hcomm]
      norm_num
    · fin_cases m <;>
        simp [exBeam, exPower, vecNormSq_def, Fin.sum_univ_two]
  have hsocp : IsFeasibleP12Socp exH (fun m q ↦ exBeam m (Sum.inr q)) exSigmaSq exPower 1
      (fun m u ↦ exBeam m (Sum.inl u)) := by
    refine ⟨fun u ↦ ?_, hp12.2⟩
    have hu : u = 0 := Subsingleton.elim u 0
    subst hu
    simp only [exH, exBeam, exSigmaSq, dotProduct, Pi.star_apply, Fin.sum_univ_two,
      Fin.sum_univ_one, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_one, star_zero, one_mul, zero_mul,
      add_zero, zero_add, Complex.add_re, Complex.one_re, Complex.normSq_zero]
    have h11 : (1 : ℂ) + 1 = 2 := by norm_num
    have h2 : Complex.normSq (2 : ℂ) = 4 := by norm_num
    rw [h11, h2]
    norm_num
    have hsq5 : Real.sqrt 5 ≤ Real.sqrt 8 := Real.sqrt_le_sqrt (by norm_num)
    have hsq8 : Real.sqrt 2 * 2 = Real.sqrt 8 := by
      have h8 : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
      rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      ring
    linarith
  exact ⟨hp12, hsocp⟩

/-- Joint feasibility witness for `(P3.1a)`, `(P3.1b)`, and `(P3.1-SDP)` on the non-degenerate
two-AP cell-free ISAC system. -/
theorem exampleSystem_feasibleP31a_and_sdp :
    IsFeasibleP31a exH exUnitBeam exGamma exSigmaSq exPower exPowerAlloc ∧
    IsFeasibleP31b exH exUnitBeam exGamma exSigmaSq exPower
      (sqrtPowerVec exPowerAlloc) ∧
    IsFeasibleP31Sdp exH exUnitBeam exGamma exSigmaSq exPower
      (fun s ↦ realOuterSelf (sqrtPowerVec exPowerAlloc s)) := by
  have hp31a : IsFeasibleP31a exH exUnitBeam exGamma exSigmaSq exPower exPowerAlloc := by
    refine ⟨fun _ _ ↦ by simp [exPowerAlloc], fun u ↦ ?_, fun m ↦ ?_⟩
    · have hu : u = 0 := Subsingleton.elim u 0
      subst hu
      have herase :
          (Finset.univ : Finset (Fin 1 ⊕ Fin 1)).erase (Sum.inl 0) = {Sum.inr 0} := by
        decide
      simp only [exGamma, exSigmaSq, exPowerAlloc, effectiveCommChannel_def, exH, exUnitBeam,
        exBeam, herase, Finset.sum_singleton, dotProduct, Pi.star_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_one, star_zero, one_mul, zero_mul,
        add_zero, zero_add, Real.sqrt_one, Complex.ofReal_one, Complex.normSq_zero]
      have h11 : (1 : ℂ) + 1 = 2 := by norm_num
      have h2 : Complex.normSq (2 : ℂ) = 4 := by norm_num
      rw [h11, h2]
      norm_num
    · fin_cases m <;>
        simp [exPowerAlloc, exPower] <;>
        norm_num
  have hp31b :=
    (p31a_to_p31b exATx exH exUnitBeam exZetaSq exGamma exSigmaSq exPower exPowerAlloc hp31a).1
  have hp31sdp :=
    (p31b_to_p31Sdp exATx exH exUnitBeam exZetaSq exGamma exSigmaSq exPower
      (sqrtPowerVec exPowerAlloc) hp31b).1
  exact ⟨hp31a, hp31b, hp31sdp⟩

/-- Non-degenerate rank witness for Remark 2: $\mathrm{rank}(\mathbf{A}) = M_t = 2$. -/
theorem exampleSystem_sensingMatrix_rank_eq_two :
    (sensingMatrix exATx exZetaSq).rank = 2 := by
  have hrem := remark2_sensingMatrix_blockDiagonal exATx exZetaSq
  exact hrem.2.2.2.2 (fun m ↦ by simp [exTotalSensingGain]) exATx_ne_zero

private lemma exSensingMatrix_apply (p q : Fin 2 × Fin 2) :
    sensingMatrix exATx exZetaSq p q =
      if p.1 = q.1 then exATx p.1 p.2 * star (exATx p.1 q.2) else 0 := by
  have h := (remark2_sensingMatrix_blockDiagonal exATx exZetaSq).1 p q
  simpa [exTotalSensingGain, outerSelf_apply] using h

private lemma exApSel_apply (m : Fin 2) (p q : Fin 2 × Fin 2) :
    apSelectionMatrix (ιNt := Fin 2) m p q =
      if p.1 = m ∧ q.1 = m ∧ p.2 = q.2 then 1 else 0 :=
  rfl

/-- Section V-B eigenvalue counterexample (`JSC_journal.tex`, line 419):
for $N_t = 2$ and $\bar{\zeta}_m = 1$, setting $\nu_m^\star = \bar{\zeta}_m = 1$ (instead of
$N_t \bar{\zeta}_m = 2$) does NOT put $\mathbf{a}(\theta_m)$ in the nullspace of
$\mathbf{A}_m - \nu_m^\star \mathbf{I}_{N_t}$; instead $(\mathbf{A}_m - \mathbf{I}_2)
\mathbf{a}(\theta_m) = \mathbf{a}(\theta_m) \neq \mathbf{0}$ and
$\ker(\mathbf{A} - \sum_m \mathbf{D}_m) = \{\mathbf{0}\}$. -/
theorem erratum_secVB_eigenvalue_counterexample :
    (∀ m : Fin 2,
      (((totalSensingGain exZetaSq m : ℂ) • outerSelf (exATx m) -
        (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ exATx m) = exATx m) ∧
    (∀ x : Fin 2 × Fin 2 → ℂ,
      (sensingMatrix exATx exZetaSq -
        ∑ m : Fin 2, (1 : ℂ) • apSelectionMatrix (ιNt := Fin 2) m) *ᵥ x = 0 → x = 0) := by
  refine ⟨fun m ↦ ?_, fun x hx ↦ ?_⟩
  · fin_cases m <;>
      · ext i
        fin_cases i <;>
          simp [exTotalSensingGain, outerSelf_apply, exATx, mulVec, dotProduct,
            Fin.sum_univ_two]
  · ext ⟨m, i⟩
    have h0 := congrFun hx (m, 0)
    have h1 := congrFun hx (m, 1)
    simp only [mulVec, dotProduct, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.zero_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h0 h1
    simp_rw [exSensingMatrix_apply, exApSel_apply] at h0 h1
    fin_cases m <;> fin_cases i
    · simpa [exATx] using h1
    · simpa [exATx] using h0
    · simpa [exATx] using h1
    · simpa [exATx] using h0

/-- Section V-B eigenvalue repair (`JSC_journal.tex`, lines 419 and 425):
with the corrected multiplier $\nu_m^\star = N_t \bar{\zeta}_m = 2$, each diagonal block
$\mathbf{A}_m - 2\mathbf{I}_2$ annihilates $\mathbf{a}(\theta_m)$, each block steering vector
$\mathbf{a}_{\mathrm{block}, m} \neq \mathbf{0}$ lies in
$\ker(\mathbf{A} - \sum_m 2 \mathbf{D}_m)$, and
$\mathrm{rank}(\mathbf{A} - \sum_m 2 \mathbf{D}_m) = M_t (N_t - 1) = 2$. -/
theorem erratum_secVB_eigenvalue_repair :
    (∀ m : Fin 2,
      (((totalSensingGain exZetaSq m : ℂ) • outerSelf (exATx m) -
        (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ exATx m) = 0) ∧
    (∀ m : Fin 2,
      (sensingMatrix exATx exZetaSq -
        ∑ m' : Fin 2, (2 : ℂ) • apSelectionMatrix (ιNt := Fin 2) m') *ᵥ
          sensingBlockVec exATx m = 0) ∧
    (sensingMatrix exATx exZetaSq -
      ∑ m' : Fin 2, (2 : ℂ) • apSelectionMatrix (ιNt := Fin 2) m').rank =
        Fintype.card (Fin 2) * (Fintype.card (Fin 2) - 1) := by
  have hblock : ∀ m : Fin 2,
      (((totalSensingGain exZetaSq m : ℂ) • outerSelf (exATx m) -
        (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ exATx m) = 0 := by
    intro m
    fin_cases m <;>
      · ext i
        fin_cases i <;>
          simp [exTotalSensingGain, outerSelf_apply, exATx, mulVec, dotProduct,
            Fin.sum_univ_two] <;>
          ring
  have hnull : ∀ m : Fin 2,
      (sensingMatrix exATx exZetaSq -
        ∑ m' : Fin 2, (2 : ℂ) • apSelectionMatrix (ιNt := Fin 2) m') *ᵥ
          sensingBlockVec exATx m = 0 := by
    intro m
    ext ⟨m', i⟩
    simp only [mulVec, dotProduct, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.zero_apply, sensingBlockVec_def, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp_rw [exSensingMatrix_apply, exApSel_apply]
    fin_cases m <;> fin_cases m' <;> fin_cases i <;>
      simp [exATx] <;>
      norm_num
  refine ⟨hblock, hnull, ?_⟩
  let M := sensingMatrix exATx exZetaSq -
    ∑ m' : Fin 2, (2 : ℂ) • apSelectionMatrix (ιNt := Fin 2) m'
  have hprop3 := proposition3_sensingStreams_le_numTxAp exATx exZetaSq (fun _ ↦ 2) 0
    (fun _ ↦ by norm_num) (Matrix.mul_zero _)
  have hge : Fintype.card (Fin 2) * (Fintype.card (Fin 2) - 1) ≤ M.rank := hprop3.2
  have hsub_le : sensingBeamSubspace exATx ≤ LinearMap.ker M.mulVecLin := by
    rw [sensingBeamSubspace_def, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hnull m
  have hli : LinearIndependent ℂ (sensingBlockVec exATx) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc m
    have h0 := congrFun hc (m, 0)
    fin_cases m <;>
      simpa [Finset.sum_apply, Pi.smul_apply, sensingBlockVec_def, exATx] using h0
  have hspan : Module.finrank ℂ (sensingBeamSubspace exATx) = 2 := by
    rw [sensingBeamSubspace_def, finrank_span_eq_card hli]
    simp
  have hmono : Module.finrank ℂ (sensingBeamSubspace exATx) ≤
      Module.finrank ℂ (LinearMap.ker M.mulVecLin) :=
    Submodule.finrank_mono hsub_le
  have hrk := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hrk
  have hM_rank : M.rank = Module.finrank ℂ (LinearMap.range M.mulVecLin) := rfl
  change M.rank = Fintype.card (Fin 2) * (Fintype.card (Fin 2) - 1)
  rw [Fintype.card_fin] at hge ⊢
  omega

end

end Papers.arxiv_2301_11328
