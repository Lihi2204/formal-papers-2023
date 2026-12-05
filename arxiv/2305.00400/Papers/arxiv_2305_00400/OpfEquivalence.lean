module

/- Source paper attribution (adapted work): Shourya Bose, Kejun Chen, and Yu Zhang,
"On LinDistFlow Model Congestion Pricing: Bounding the Changes in Power Tariffs",
arXiv:2305.00400 (2023-04-30), https://arxiv.org/abs/2305.00400.
Copyright © 2023 Shourya Bose, Kejun Chen, and Yu Zhang.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (Section 5).
AI-generated Lean 4 adaptation with no author endorsement. -/

public import Papers.arxiv_2305_00400.Incidence

/-!
# Equivalence of Original and Reduced LDF-OPF, Joint Convexity, and `case4ba` Equations

This module establishes the equivalence between the original and reduced LinDistFlow Optimal
Power Flow (LDF-OPF) formulations, the joint convexity of the reduced optimal-value function
`\mathcal{J}(\ell, \bar{f})`, and the explicit `case4ba` illustrative equations from Bose, Chen,
and Zhang (`arXiv:2305.00400v1`):

1. **Exact equivalence of original and reduced LDF-OPF (`Remark 1`)**: constructs the canonical
   lifting `P.toOrigDispatch ℓ pg qg`, proves `P.origFeasible_toOrigDispatch_iff`,
   `P.toOrigDispatch_genSel_loadSel_eq`, the bundled equivalence `P.origFeasibleEquivReduced`, the
   exact objective relation `P.origObj_eq_reducedObj_sub`, optimal-value correspondence
   `P.origOptVal_eq_reducedOptVal_sub`, and optimality equivalences
   `P.isOrigOptimal_toOrigDispatch_iff` and `P.isOrigOptimal_iff_isReducedOptimal`.
2. **Joint convexity of the reduced optimal value**: proves joint convexity of the reduced
   feasible set (`P.reducedFeasible_add_smul`), convexity of the epigraph of `P.reducedOptVal`
   (`P.convex_epigraph_reducedOptVal`), and convexity of its effective domain
   (`P.convex_effectiveDomain_reducedOptVal`).
3. **Section II.C `case4ba` exact matrix and constraint equations**: verifies entrywise formulas
   for `case4baNetwork.flowMatrix`, `case4baNetwork.canonicalR`, `case4baNetwork.canonicalX`,
   branch-2 sensitivity vectors `rVec 1`, `sVec 1`, `tVec 1`, real and reactive branch flows across
   all three branches, reduced constraint rows `linMp`, `linMq`, `linG` (including the slack
   constraint `-p_g - [1, 1, 0, 0] ℓ ≤ 1`), and original feasibility of `case4baZeroDispatch`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2305_00400`:
- `LinDistFlowOpf.toOrigDispatch`, `LinDistFlowOpf.origFeasible_toOrigDispatch_iff`,
  `LinDistFlowOpf.toOrigDispatch_genSel_loadSel_eq`, `LinDistFlowOpf.origFeasibleEquivReduced`,
  `LinDistFlowOpf.origObj_eq_reducedObj_sub`, `LinDistFlowOpf.origObj_toOrigDispatch`,
  `LinDistFlowOpf.origOptVal_eq_reducedOptVal_sub`,
  `LinDistFlowOpf.isOrigOptimal_toOrigDispatch_iff`,
  `LinDistFlowOpf.isOrigOptimal_iff_isReducedOptimal`.
- `LinDistFlowOpf.reducedFeasible_add_smul`, `LinDistFlowOpf.convex_epigraph_reducedOptVal`,
  `LinDistFlowOpf.convex_effectiveDomain_reducedOptVal`.
- `case4baNetwork_flowMatrix_apply`, `case4baNetwork_flowMatrix_eq`,
  `case4baNetwork_canonicalR_apply`, `case4baNetwork_canonicalX_apply`,
  `case4baNetwork_rVec_one`, `case4baNetwork_sVec_one`, `case4baNetwork_tVec_one`,
  `case4baNetwork_branchRealFlow`, `case4baNetwork_branchImagFlow`, `case4baOpf_linMp_row`,
  `case4baOpf_linMq_row`, `case4baOpf_linG_row`, `case4baOpf_slack_row_zero`,
  `case4baZeroDispatch_origFeasible`.

## Source correspondence

`ISIECameraReady.tex` (`arXiv:2305.00400v1`, compiled text before
`\end{document}`):
- Section II.B (line 183): joint convexity of `\mathcal{J}(\ell, \bar{f})` in `(\ell, \bar{f})`.
- Section II.B (Remark 1, lines 184–186): equivalence of original LDF-OPF `\eqref{eq:opf_orig}`
  and reduced LDF-OPF `\eqref{eq:reduced_opf}`; for any dispatch satisfying `A_l p = p̂_l` and
  `p_s = -1ᵀ p`, the original objective equals the reduced objective shifted by the
  `(p_g, q_g)`-independent constant `- c_s * ∑ l, p̂_l(l)` (`origObj_eq_reducedObj_sub` and
  `origOptVal_eq_reducedOptVal_sub`), so optimal solution sets coincide
  (`isOrigOptimal_iff_isReducedOptimal`).
- Section II.C (lines 243–276): 4-bus `case4ba` radial example matrices `R`, `X`, `F`,
  reduced constraint equations, branch flows, and sensitivity vectors `r_2, s_2, t_2`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_00400

open Finset Matrix
open scoped BigOperators InnerProductSpace

/-! ### 1. Exact equivalence of original and reduced LDF-OPF -/

section OpfEquivalence

variable {n : ℕ} {N : RadialNetwork n} (P : LinDistFlowOpf N)

private lemma dotProduct_genSel_transpose_mulVec (w : Fin n → ℝ) (pg : GenBus N → ℝ) :
    w ⬝ᵥ (N.genSelMatrixᵀ *ᵥ pg) = ∑ g : GenBus N, w g.1 * pg g := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [N.genSelMatrix_mulVec_apply]

private lemma dotProduct_loadSel_transpose_mulVec (w : Fin n → ℝ) (pl : LoadBus N → ℝ) :
    w ⬝ᵥ (N.loadSelMatrixᵀ *ᵥ pl) = ∑ l : LoadBus N, w l.1 * pl l := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [N.loadSelMatrix_mulVec_apply]

private lemma sum_split_gen_load (pg : GenBus N → ℝ) (pl : LoadBus N → ℝ) :
    ∑ i : Fin n, (N.genSelMatrixᵀ *ᵥ pg + N.loadSelMatrixᵀ *ᵥ pl) i =
      (∑ g : GenBus N, pg g) + ∑ l : LoadBus N, pl l := by
  have hdot :
      ∑ i : Fin n, (N.genSelMatrixᵀ *ᵥ pg + N.loadSelMatrixᵀ *ᵥ pl) i =
        (fun _ : Fin n ↦ (1 : ℝ)) ⬝ᵥ (N.genSelMatrixᵀ *ᵥ pg + N.loadSelMatrixᵀ *ᵥ pl) := by
    simp [dotProduct]
  rw [hdot, dotProduct_add, dotProduct_genSel_transpose_mulVec,
    dotProduct_loadSel_transpose_mulVec]
  simp

private lemma mulVec_split_gen_load {m : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (pg : GenBus N → ℝ) (pl : LoadBus N → ℝ) (k : Fin m) :
    (M *ᵥ (N.genSelMatrixᵀ *ᵥ pg + N.loadSelMatrixᵀ *ᵥ pl)) k =
      (∑ g : GenBus N, M k g.1 * pg g) + ∑ l : LoadBus N, M k l.1 * pl l := by
  change M k ⬝ᵥ (N.genSelMatrixᵀ *ᵥ pg + N.loadSelMatrixᵀ *ᵥ pl) = _
  rw [dotProduct_add, dotProduct_genSel_transpose_mulVec,
    dotProduct_loadSel_transpose_mulVec]

/-- Lifts a reduced dispatch `(p_g, q_g)` together with load demand `ℓ` to a full original dispatch
`(p, q, v, p_s, q_s)` in `OrigDispatch n`. -/
def LinDistFlowOpf.toOrigDispatch (ℓ : LoadDemand N) (pg qg : GenVec N) :
    OrigDispatch n where
  p := N.genSelMatrixᵀ *ᵥ pg.ofLp + N.loadSelMatrixᵀ *ᵥ loadRealDemand ℓ
  q := N.genSelMatrixᵀ *ᵥ qg.ofLp + N.loadSelMatrixᵀ *ᵥ loadImagDemand ℓ
  v := P.R *ᵥ (N.genSelMatrixᵀ *ᵥ pg.ofLp + N.loadSelMatrixᵀ *ᵥ loadRealDemand ℓ) +
    P.X *ᵥ (N.genSelMatrixᵀ *ᵥ qg.ofLp + N.loadSelMatrixᵀ *ᵥ loadImagDemand ℓ) +
    fun _ ↦ P.v0
  ps := -(∑ g : GenBus N, pg.ofLp g) - ∑ l : LoadBus N, ℓ.ofLp (.inl l)
  qs := -(∑ g : GenBus N, qg.ofLp g) - ∑ l : LoadBus N, ℓ.ofLp (.inr l)

theorem LinDistFlowOpf.toOrigDispatch_def (ℓ : LoadDemand N) (pg qg : GenVec N) :
    P.toOrigDispatch ℓ pg qg =
      { p := N.genSelMatrixᵀ *ᵥ pg.ofLp + N.loadSelMatrixᵀ *ᵥ loadRealDemand ℓ
        q := N.genSelMatrixᵀ *ᵥ qg.ofLp + N.loadSelMatrixᵀ *ᵥ loadImagDemand ℓ
        v := P.R *ᵥ (N.genSelMatrixᵀ *ᵥ pg.ofLp + N.loadSelMatrixᵀ *ᵥ loadRealDemand ℓ) +
          P.X *ᵥ (N.genSelMatrixᵀ *ᵥ qg.ofLp + N.loadSelMatrixᵀ *ᵥ loadImagDemand ℓ) +
          fun _ ↦ P.v0
        ps := -(∑ g : GenBus N, pg.ofLp g) - ∑ l : LoadBus N, ℓ.ofLp (.inl l)
        qs := -(∑ g : GenBus N, qg.ofLp g) - ∑ l : LoadBus N, ℓ.ofLp (.inr l) } := rfl

@[simp, grind =]
theorem LinDistFlowOpf.toOrigDispatch_p (ℓ : LoadDemand N) (pg qg : GenVec N) :
    (P.toOrigDispatch ℓ pg qg).p =
      N.genSelMatrixᵀ *ᵥ pg.ofLp + N.loadSelMatrixᵀ *ᵥ loadRealDemand ℓ := rfl

@[simp, grind =]
theorem LinDistFlowOpf.toOrigDispatch_q (ℓ : LoadDemand N) (pg qg : GenVec N) :
    (P.toOrigDispatch ℓ pg qg).q =
      N.genSelMatrixᵀ *ᵥ qg.ofLp + N.loadSelMatrixᵀ *ᵥ loadImagDemand ℓ := rfl

@[simp, grind =]
theorem LinDistFlowOpf.toOrigDispatch_v (ℓ : LoadDemand N) (pg qg : GenVec N) :
    (P.toOrigDispatch ℓ pg qg).v =
      P.R *ᵥ (N.genSelMatrixᵀ *ᵥ pg.ofLp + N.loadSelMatrixᵀ *ᵥ loadRealDemand ℓ) +
        P.X *ᵥ (N.genSelMatrixᵀ *ᵥ qg.ofLp + N.loadSelMatrixᵀ *ᵥ loadImagDemand ℓ) +
        fun _ ↦ P.v0 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.toOrigDispatch_ps (ℓ : LoadDemand N) (pg qg : GenVec N) :
    (P.toOrigDispatch ℓ pg qg).ps =
      -(∑ g : GenBus N, pg.ofLp g) - ∑ l : LoadBus N, ℓ.ofLp (.inl l) := rfl

@[simp, grind =]
theorem LinDistFlowOpf.toOrigDispatch_qs (ℓ : LoadDemand N) (pg qg : GenVec N) :
    (P.toOrigDispatch ℓ pg qg).qs =
      -(∑ g : GenBus N, qg.ofLp g) - ∑ l : LoadBus N, ℓ.ofLp (.inr l) := rfl

private lemma genSelMatrix_mulVec_toOrigDispatch_p (ℓ : LoadDemand N) (pg qg : GenVec N) :
    N.genSelMatrix *ᵥ (P.toOrigDispatch ℓ pg qg).p = pg.ofLp := by
  rw [P.toOrigDispatch_p, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    N.genSelMatrix_mul_transpose, N.genSelMatrix_mul_loadSelMatrix_transpose,
    Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]

private lemma genSelMatrix_mulVec_toOrigDispatch_q (ℓ : LoadDemand N) (pg qg : GenVec N) :
    N.genSelMatrix *ᵥ (P.toOrigDispatch ℓ pg qg).q = qg.ofLp := by
  rw [P.toOrigDispatch_q, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    N.genSelMatrix_mul_transpose, N.genSelMatrix_mul_loadSelMatrix_transpose,
    Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]

private lemma loadSelMatrix_mulVec_toOrigDispatch_p (ℓ : LoadDemand N) (pg qg : GenVec N) :
    N.loadSelMatrix *ᵥ (P.toOrigDispatch ℓ pg qg).p = loadRealDemand ℓ := by
  rw [P.toOrigDispatch_p, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    N.loadSelMatrix_mul_genSelMatrix_transpose, N.loadSelMatrix_mul_transpose,
    Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]

private lemma loadSelMatrix_mulVec_toOrigDispatch_q (ℓ : LoadDemand N) (pg qg : GenVec N) :
    N.loadSelMatrix *ᵥ (P.toOrigDispatch ℓ pg qg).q = loadImagDemand ℓ := by
  rw [P.toOrigDispatch_q, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    N.loadSelMatrix_mul_genSelMatrix_transpose, N.loadSelMatrix_mul_transpose,
    Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]

private lemma flowMatrix_mulVec_toOrigDispatch_p (ℓ : LoadDemand N) (pg qg : GenVec N)
    (i : Fin n) :
    (N.flowMatrix *ᵥ (P.toOrigDispatch ℓ pg qg).p) i = N.branchRealFlow i pg ℓ := by
  rw [P.toOrigDispatch_p, mulVec_split_gen_load, N.branchRealFlow_def]
  have h1 : inner ℝ (N.rVec i) pg = ∑ g : GenBus N, N.flowMatrix i g.1 * pg.ofLp g := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp [mul_comm]
  have h2 : inner ℝ (N.sVec i) ℓ = ∑ l : LoadBus N, N.flowMatrix i l.1 * loadRealDemand ℓ l := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type]
    simp [loadRealDemand_apply, mul_comm]
  rw [h1, h2]

private lemma flowMatrix_mulVec_toOrigDispatch_q (ℓ : LoadDemand N) (pg qg : GenVec N)
    (i : Fin n) :
    (N.flowMatrix *ᵥ (P.toOrigDispatch ℓ pg qg).q) i = N.branchImagFlow i qg ℓ := by
  rw [P.toOrigDispatch_q, mulVec_split_gen_load, N.branchImagFlow_def]
  have h1 : inner ℝ (N.rVec i) qg = ∑ g : GenBus N, N.flowMatrix i g.1 * qg.ofLp g := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp [mul_comm]
  have h2 : inner ℝ (N.tVec i) ℓ = ∑ l : LoadBus N, N.flowMatrix i l.1 * loadImagDemand ℓ l := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type]
    simp [loadImagDemand_apply, mul_comm]
  rw [h1, h2]

private lemma linMp_add_linMq_inl (pg qg : GenVec N) (k : Fin n) :
    (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp) (.inl k) =
      (∑ g : GenBus N, P.R k g.1 * pg.ofLp g) + ∑ g : GenBus N, P.X k g.1 * qg.ofLp g := by
  simp [Matrix.mulVec, dotProduct]

private lemma linMp_add_linMq_inr_inl (pg qg : GenVec N) (k : Fin n) :
    (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp) (.inr (.inl k)) =
      -(∑ g : GenBus N, P.R k g.1 * pg.ofLp g) - ∑ g : GenBus N, P.X k g.1 * qg.ofLp g := by
  simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  ring

private lemma linG_add_linH_inl (ℓ : LoadDemand N) (k : Fin n) :
    (P.linG *ᵥ ℓ.ofLp + P.linH) (.inl k) =
      -(∑ l : LoadBus N, P.R k l.1 * loadRealDemand ℓ l) -
        (∑ l : LoadBus N, P.X k l.1 * loadImagDemand ℓ l) + (P.vMax k - P.v0) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib,
    loadRealDemand_apply, loadImagDemand_apply]
  ring

private lemma linG_add_linH_inr_inl (ℓ : LoadDemand N) (k : Fin n) :
    (P.linG *ᵥ ℓ.ofLp + P.linH) (.inr (.inl k)) =
      (∑ l : LoadBus N, P.R k l.1 * loadRealDemand ℓ l) +
        (∑ l : LoadBus N, P.X k l.1 * loadImagDemand ℓ l) + (P.v0 - P.vMin k) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    loadRealDemand_apply, loadImagDemand_apply]

private lemma linCons_toOrigDispatch_iff (ℓ : LoadDemand N) (pg qg : GenVec N) :
    (∀ r : LinConsIdx n,
      (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp) r ≤ (P.linG *ᵥ ℓ.ofLp + P.linH) r) ↔
      (∀ k : Fin n,
        P.vMin k ≤ (P.toOrigDispatch ℓ pg qg).v k ∧
          (P.toOrigDispatch ℓ pg qg).v k ≤ P.vMax k) ∧
      P.psMin ≤ (P.toOrigDispatch ℓ pg qg).ps ∧ (P.toOrigDispatch ℓ pg qg).ps ≤ P.psMax ∧
      P.qsMin ≤ (P.toOrigDispatch ℓ pg qg).qs ∧ (P.toOrigDispatch ℓ pg qg).qs ≤ P.qsMax := by
  have hv_eval : ∀ k : Fin n,
      (P.toOrigDispatch ℓ pg qg).v k =
        (∑ g : GenBus N, P.R k g.1 * pg.ofLp g) +
          (∑ l : LoadBus N, P.R k l.1 * loadRealDemand ℓ l) +
          ((∑ g : GenBus N, P.X k g.1 * qg.ofLp g) +
            ∑ l : LoadBus N, P.X k l.1 * loadImagDemand ℓ l) + P.v0 := by
    intro k
    simp only [P.toOrigDispatch_v, Pi.add_apply, mulVec_split_gen_load]
  have hps_ub :
      (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp) (.inr (.inr 0)) ≤
          (P.linG *ᵥ ℓ.ofLp + P.linH) (.inr (.inr 0)) ↔
        (P.toOrigDispatch ℓ pg qg).ps ≤ P.psMax := by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, P.linMp_inr_inr_zero,
      P.linMq_inr_inr_zero, P.linG_inr_inr_zero_inl, P.linG_inr_inr_zero_inr,
      P.linH_inr_inr_zero, Fintype.sum_sum_type, neg_one_mul, zero_mul, one_mul,
      Finset.sum_neg_distrib, Finset.sum_const_zero, add_zero, P.toOrigDispatch_ps]
    constructor <;> intro h <;> linarith
  have hps_lb :
      (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp) (.inr (.inr 1)) ≤
          (P.linG *ᵥ ℓ.ofLp + P.linH) (.inr (.inr 1)) ↔
        P.psMin ≤ (P.toOrigDispatch ℓ pg qg).ps := by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, P.linMp_inr_inr_one,
      P.linMq_inr_inr_one, P.linG_inr_inr_one_inl, P.linG_inr_inr_one_inr,
      P.linH_inr_inr_one, Fintype.sum_sum_type, one_mul, zero_mul, neg_one_mul,
      Finset.sum_neg_distrib, Finset.sum_const_zero, add_zero, P.toOrigDispatch_ps]
    constructor <;> intro h <;> linarith
  have hqs_ub :
      (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp) (.inr (.inr 2)) ≤
          (P.linG *ᵥ ℓ.ofLp + P.linH) (.inr (.inr 2)) ↔
        (P.toOrigDispatch ℓ pg qg).qs ≤ P.qsMax := by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, P.linMp_inr_inr_two,
      P.linMq_inr_inr_two, P.linG_inr_inr_two_inl, P.linG_inr_inr_two_inr,
      P.linH_inr_inr_two, Fintype.sum_sum_type, zero_mul, neg_one_mul, one_mul,
      Finset.sum_neg_distrib, Finset.sum_const_zero, zero_add, P.toOrigDispatch_qs]
    constructor <;> intro h <;> linarith
  have hqs_lb :
      (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp) (.inr (.inr 3)) ≤
          (P.linG *ᵥ ℓ.ofLp + P.linH) (.inr (.inr 3)) ↔
        P.qsMin ≤ (P.toOrigDispatch ℓ pg qg).qs := by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, P.linMp_inr_inr_three,
      P.linMq_inr_inr_three, P.linG_inr_inr_three_inl, P.linG_inr_inr_three_inr,
      P.linH_inr_inr_three, Fintype.sum_sum_type, zero_mul, one_mul, neg_one_mul,
      Finset.sum_neg_distrib, Finset.sum_const_zero, zero_add, P.toOrigDispatch_qs]
    constructor <;> intro h <;> linarith
  have hv_ub : ∀ k : Fin n,
      (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp) (.inl k) ≤
          (P.linG *ᵥ ℓ.ofLp + P.linH) (.inl k) ↔
        (P.toOrigDispatch ℓ pg qg).v k ≤ P.vMax k := by
    intro k
    rw [linMp_add_linMq_inl, linG_add_linH_inl, hv_eval]
    constructor <;> intro h <;> linarith
  have hv_lb : ∀ k : Fin n,
      (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp) (.inr (.inl k)) ≤
          (P.linG *ᵥ ℓ.ofLp + P.linH) (.inr (.inl k)) ↔
        P.vMin k ≤ (P.toOrigDispatch ℓ pg qg).v k := by
    intro k
    rw [linMp_add_linMq_inr_inl, linG_add_linH_inr_inl, hv_eval]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    refine ⟨fun k ↦ ⟨(hv_lb k).mp (h (.inr (.inl k))), (hv_ub k).mp (h (.inl k))⟩,
      hps_lb.mp (h (.inr (.inr 1))), hps_ub.mp (h (.inr (.inr 0))),
      hqs_lb.mp (h (.inr (.inr 3))), hqs_ub.mp (h (.inr (.inr 2)))⟩
  · rintro ⟨hv, hps1, hps0, hqs1, hqs0⟩ r
    rcases r with k | k | f4
    · exact (hv_ub k).mpr (hv k).2
    · exact (hv_lb k).mpr (hv k).1
    · fin_cases f4
      · exact hps_ub.mpr hps0
      · exact hps_lb.mpr hps1
      · exact hqs_ub.mpr hqs0
      · exact hqs_lb.mpr hqs1

/-- A lifted dispatch `P.toOrigDispatch ℓ pg qg` is original-feasible if and only if `(pg, qg)`
is reduced-feasible. -/
theorem LinDistFlowOpf.origFeasible_toOrigDispatch_iff (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (pg qg : GenVec N) :
    P.OrigFeasible ℓ fBar (P.toOrigDispatch ℓ pg qg) ↔ P.ReducedFeasible ℓ fBar pg qg := by
  rw [P.origFeasible_def, P.reducedFeasible_iff]
  have hps_eq :
      (P.toOrigDispatch ℓ pg qg).ps = -(∑ i : Fin n, (P.toOrigDispatch ℓ pg qg).p i) := by
    rw [P.toOrigDispatch_p, sum_split_gen_load, P.toOrigDispatch_ps]
    simp only [loadRealDemand_apply]
    ring
  have hqs_eq :
      (P.toOrigDispatch ℓ pg qg).qs = -(∑ i : Fin n, (P.toOrigDispatch ℓ pg qg).q i) := by
    rw [P.toOrigDispatch_q, sum_split_gen_load, P.toOrigDispatch_qs]
    simp only [loadImagDemand_apply]
    ring
  have hflow_eq : ∀ i : Fin n,
      WithLp.toLp 2 ((N.flowMatrix *ᵥ (P.toOrigDispatch ℓ pg qg).p) i,
        (N.flowMatrix *ᵥ (P.toOrigDispatch ℓ pg qg).q) i) = N.branchFlowVec i pg qg ℓ := by
    intro i
    rw [flowMatrix_mulVec_toOrigDispatch_p, flowMatrix_mulVec_toOrigDispatch_q, N.branchFlowVec_def]
  constructor
  · rintro ⟨_, hv, _, _, hpg, hqg, _, _, hps1, hps0, hqs1, hqs0, hflow⟩
    refine ⟨(linCons_toOrigDispatch_iff P ℓ pg qg).mpr ⟨hv, hps1, hps0, hqs1, hqs0⟩,
      fun g ↦ ?_, fun i ↦ ?_⟩
    · have hpg_g := hpg g
      have hqg_g := hqg g
      rw [genSelMatrix_mulVec_toOrigDispatch_p] at hpg_g
      rw [genSelMatrix_mulVec_toOrigDispatch_q] at hqg_g
      exact ⟨hpg_g.1, hpg_g.2, hqg_g.1, hqg_g.2⟩
    · simpa only [hflow_eq i] using hflow i
  · rintro ⟨hlin, hg, hflow⟩
    obtain ⟨hv, hps1, hps0, hqs1, hqs0⟩ := (linCons_toOrigDispatch_iff P ℓ pg qg).mp hlin
    refine ⟨rfl, hv, loadSelMatrix_mulVec_toOrigDispatch_p P ℓ pg qg,
      loadSelMatrix_mulVec_toOrigDispatch_q P ℓ pg qg,
      fun g ↦ ?_, fun g ↦ ?_, hps_eq, hqs_eq, hps1, hps0, hqs1, hqs0, fun i ↦ ?_⟩
    · rw [genSelMatrix_mulVec_toOrigDispatch_p]
      exact ⟨(hg g).1, (hg g).2.1⟩
    · rw [genSelMatrix_mulVec_toOrigDispatch_q]
      exact ⟨(hg g).2.2.1, (hg g).2.2.2⟩
    · simpa only [hflow_eq i] using hflow i

/-- Every original-feasible dispatch `d` is canonically reconstructed from its generator slices
`N.genSelMatrix *ᵥ d.p` and `N.genSelMatrix *ᵥ d.q` via `P.toOrigDispatch`. -/
theorem LinDistFlowOpf.toOrigDispatch_genSel_loadSel_eq {ℓ : LoadDemand N} {fBar : BranchLimit n}
    {d : OrigDispatch n} (hd : P.OrigFeasible ℓ fBar d) :
    d = P.toOrigDispatch ℓ
      (WithLp.toLp 2 (N.genSelMatrix *ᵥ d.p)) (WithLp.toLp 2 (N.genSelMatrix *ᵥ d.q)) := by
  rw [P.origFeasible_def] at hd
  rcases hd with ⟨hv, _, hlp, hlq, _, _, hps, hqs, _⟩
  have hp_eq :
      d.p = N.genSelMatrixᵀ *ᵥ (N.genSelMatrix *ᵥ d.p) + N.loadSelMatrixᵀ *ᵥ loadRealDemand ℓ := by
    rw [← hlp, N.split_gen_load_eq]
  have hq_eq :
      d.q = N.genSelMatrixᵀ *ᵥ (N.genSelMatrix *ᵥ d.q) + N.loadSelMatrixᵀ *ᵥ loadImagDemand ℓ := by
    rw [← hlq, N.split_gen_load_eq]
  ext k
  · rw [P.toOrigDispatch_p, WithLp.ofLp_toLp, ← hp_eq]
  · rw [P.toOrigDispatch_q, WithLp.ofLp_toLp, ← hq_eq]
  · rw [P.toOrigDispatch_v, WithLp.ofLp_toLp, hv, ← hp_eq, ← hq_eq]
  · rw [P.toOrigDispatch_ps, WithLp.ofLp_toLp, hps]
    conv_lhs => rw [hp_eq, sum_split_gen_load]
    simp only [loadRealDemand_apply]
    ring
  · rw [P.toOrigDispatch_qs, WithLp.ofLp_toLp, hqs]
    conv_lhs => rw [hq_eq, sum_split_gen_load]
    simp only [loadImagDemand_apply]
    ring

/-- Explicit bijection between original-feasible dispatches `{d // P.OrigFeasible ℓ fBar d}` and
reduced-feasible generator dispatches `{x // P.ReducedFeasible ℓ fBar x.1 x.2}`. -/
noncomputable def LinDistFlowOpf.origFeasibleEquivReduced (ℓ : LoadDemand N)
    (fBar : BranchLimit n) :
    {d : OrigDispatch n // P.OrigFeasible ℓ fBar d} ≃
      {x : GenVec N × GenVec N // P.ReducedFeasible ℓ fBar x.1 x.2} where
  toFun d :=
    ⟨(WithLp.toLp 2 (N.genSelMatrix *ᵥ d.1.p), WithLp.toLp 2 (N.genSelMatrix *ᵥ d.1.q)),
      (P.origFeasible_toOrigDispatch_iff ℓ fBar _ _).mp
        ((P.toOrigDispatch_genSel_loadSel_eq d.2) ▸ d.2)⟩
  invFun x :=
    ⟨P.toOrigDispatch ℓ x.1.1 x.1.2, (P.origFeasible_toOrigDispatch_iff ℓ fBar x.1.1 x.1.2).mpr x.2⟩
  left_inv d := Subtype.ext (P.toOrigDispatch_genSel_loadSel_eq d.2).symm
  right_inv x := by
    apply Subtype.ext
    ext g
    · change (N.genSelMatrix *ᵥ (P.toOrigDispatch ℓ x.1.1 x.1.2).p) g = x.1.1.ofLp g
      rw [genSelMatrix_mulVec_toOrigDispatch_p]
    · change (N.genSelMatrix *ᵥ (P.toOrigDispatch ℓ x.1.1 x.1.2).q) g = x.1.2.ofLp g
      rw [genSelMatrix_mulVec_toOrigDispatch_q]

@[simp]
theorem LinDistFlowOpf.origFeasibleEquivReduced_apply (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (d : {d : OrigDispatch n // P.OrigFeasible ℓ fBar d}) :
    (P.origFeasibleEquivReduced ℓ fBar d).1 =
      (WithLp.toLp 2 (N.genSelMatrix *ᵥ d.1.p), WithLp.toLp 2 (N.genSelMatrix *ᵥ d.1.q)) := rfl

@[simp]
theorem LinDistFlowOpf.origFeasibleEquivReduced_symm_apply (ℓ : LoadDemand N)
    (fBar : BranchLimit n)
    (x : {x : GenVec N × GenVec N // P.ReducedFeasible ℓ fBar x.1 x.2}) :
    ((P.origFeasibleEquivReduced ℓ fBar).symm x).1 = P.toOrigDispatch ℓ x.1.1 x.1.2 := rfl

/-- Exact objective relation between original and reduced LDF-OPF under load-balance and
slack-balance equations: `origObj d` equals `reducedObj (A_g p)` shifted by
`- c_s * ∑ l, p̂_l(l)`. -/
theorem LinDistFlowOpf.origObj_eq_reducedObj_sub {ℓ : LoadDemand N} {d : OrigDispatch n}
    (hload : N.loadSelMatrix *ᵥ d.p = loadRealDemand ℓ)
    (hps : d.ps = -(∑ i : Fin n, d.p i)) :
    P.origObj d =
      P.reducedObj (WithLp.toLp 2 (N.genSelMatrix *ᵥ d.p)) -
        P.cSlack * ∑ l : LoadBus N, loadRealDemand ℓ l := by
  have hp_eq :
      d.p = N.genSelMatrixᵀ *ᵥ (N.genSelMatrix *ᵥ d.p) + N.loadSelMatrixᵀ *ᵥ loadRealDemand ℓ := by
    rw [← hload, N.split_gen_load_eq]
  have hsum :
      ∑ i : Fin n, d.p i =
        (∑ g : GenBus N, (N.genSelMatrix *ᵥ d.p) g) + ∑ l : LoadBus N, loadRealDemand ℓ l := by
    nth_rw 1 [hp_eq]
    exact sum_split_gen_load _ _
  rw [P.origObj_def, P.reducedObj_def, PiLp.inner_apply, hps, hsum]
  simp only [dotProduct, P.tildeCg_apply, RCLike.inner_apply, conj_trivial]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul]
  have hcomm :
      ∑ g : GenBus N, P.cGen g * (N.genSelMatrix *ᵥ d.p) g =
        ∑ g : GenBus N, (N.genSelMatrix *ᵥ d.p) g * P.cGen g :=
    Finset.sum_congr rfl fun g _ ↦ mul_comm _ _
  rw [hcomm]
  ring

/-- Objective value of a lifted dispatch `P.toOrigDispatch ℓ pg qg` equals `P.reducedObj pg`
shifted by `- c_s * ∑ l, p̂_l(l)`. -/
theorem LinDistFlowOpf.origObj_toOrigDispatch (ℓ : LoadDemand N) (pg qg : GenVec N) :
    P.origObj (P.toOrigDispatch ℓ pg qg) =
      P.reducedObj pg - P.cSlack * ∑ l : LoadBus N, loadRealDemand ℓ l := by
  have hps : (P.toOrigDispatch ℓ pg qg).ps = -(∑ i : Fin n, (P.toOrigDispatch ℓ pg qg).p i) := by
    rw [P.toOrigDispatch_p, sum_split_gen_load, P.toOrigDispatch_ps]
    simp only [loadRealDemand_apply]
    ring
  have h := P.origObj_eq_reducedObj_sub (loadSelMatrix_mulVec_toOrigDispatch_p P ℓ pg qg) hps
  simpa only [genSelMatrix_mulVec_toOrigDispatch_p, WithLp.toLp_ofLp] using h

private lemma ereal_le_sub_coe_iff {x y : EReal} {c : ℝ} :
    x ≤ y - (c : EReal) ↔ x + (c : EReal) ≤ y := by
  cases x <;> cases y <;> simp [← EReal.coe_sub, ← EReal.coe_add, le_sub_iff_add_le]

private lemma ereal_sub_coe_le_sub_coe {x y : EReal} (c : ℝ) (h : x ≤ y) :
    x - (c : EReal) ≤ y - (c : EReal) := by
  cases x <;> cases y <;> simp_all [← EReal.coe_sub]

/-- The extended-real optimal value of the original LDF-OPF equals that of the reduced LDF-OPF
shifted by `- c_s * ∑ l, p̂_l(l)`. -/
theorem LinDistFlowOpf.origOptVal_eq_reducedOptVal_sub (ℓ : LoadDemand N) (fBar : BranchLimit n) :
    P.origOptVal ℓ fBar =
      P.reducedOptVal ℓ fBar -
        ((P.cSlack * ∑ l : LoadBus N, loadRealDemand ℓ l : ℝ) : EReal) := by
  let c : ℝ := P.cSlack * ∑ l : LoadBus N, loadRealDemand ℓ l
  change P.origOptVal ℓ fBar = P.reducedOptVal ℓ fBar - (c : EReal)
  apply le_antisymm
  · rw [ereal_le_sub_coe_iff, P.reducedOptVal_def]
    refine le_sInf ?_
    rintro y ⟨⟨pg, qg⟩, hred, rfl⟩
    rw [← ereal_le_sub_coe_iff]
    have hle : P.origOptVal ℓ fBar ≤ (P.origObj (P.toOrigDispatch ℓ pg qg) : EReal) := by
      rw [P.origOptVal_def]
      exact sInf_le ⟨P.toOrigDispatch ℓ pg qg,
        (P.origFeasible_toOrigDispatch_iff ℓ fBar pg qg).mpr hred, rfl⟩
    refine le_trans hle ?_
    dsimp only
    rw [P.origObj_toOrigDispatch]
    change ((P.reducedObj pg - c : ℝ) : EReal) ≤ (P.reducedObj pg : EReal) - (c : EReal)
    rw [EReal.coe_sub]
  · rw [P.origOptVal_def]
    refine le_sInf ?_
    rintro y ⟨d, hd, rfl⟩
    have hd' : P.OrigFeasible ℓ fBar d := hd
    rw [P.origFeasible_def] at hd'
    rcases hd' with ⟨_, _, hload, _, _, _, hps, _⟩
    have hred : P.ReducedFeasible ℓ fBar
        (WithLp.toLp 2 (N.genSelMatrix *ᵥ d.p)) (WithLp.toLp 2 (N.genSelMatrix *ᵥ d.q)) :=
      (P.origFeasible_toOrigDispatch_iff ℓ fBar _ _).mp
        ((P.toOrigDispatch_genSel_loadSel_eq hd) ▸ hd)
    have hle : P.reducedOptVal ℓ fBar ≤
        (P.reducedObj (WithLp.toLp 2 (N.genSelMatrix *ᵥ d.p)) : EReal) := by
      rw [P.reducedOptVal_def]
      exact sInf_le
        ⟨(WithLp.toLp 2 (N.genSelMatrix *ᵥ d.p), WithLp.toLp 2 (N.genSelMatrix *ᵥ d.q)),
          hred, rfl⟩
    refine le_trans (ereal_sub_coe_le_sub_coe c hle) ?_
    dsimp only
    rw [P.origObj_eq_reducedObj_sub hload hps]
    change (P.reducedObj (WithLp.toLp 2 (N.genSelMatrix *ᵥ d.p)) : EReal) - (c : EReal) ≤
      ((P.reducedObj (WithLp.toLp 2 (N.genSelMatrix *ᵥ d.p)) - c : ℝ) : EReal)
    rw [EReal.coe_sub]

/-- A lifted dispatch `P.toOrigDispatch ℓ pg qg` is optimal for the original LDF-OPF if and only
if `(pg, qg)` is optimal for the reduced LDF-OPF. -/
theorem LinDistFlowOpf.isOrigOptimal_toOrigDispatch_iff (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (pg qg : GenVec N) :
    P.IsOrigOptimal ℓ fBar (P.toOrigDispatch ℓ pg qg) ↔ P.IsReducedOptimal ℓ fBar pg qg := by
  rw [P.isOrigOptimal_iff, P.isReducedOptimal_iff, P.origFeasible_toOrigDispatch_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h pg' qg' hred'
    have hle := h (P.toOrigDispatch ℓ pg' qg')
      ((P.origFeasible_toOrigDispatch_iff ℓ fBar pg' qg').mpr hred')
    rw [P.origObj_toOrigDispatch, P.origObj_toOrigDispatch] at hle
    linarith
  · intro h d' hd'
    have hd'' : P.OrigFeasible ℓ fBar d' := hd'
    rw [P.origFeasible_def] at hd''
    rcases hd'' with ⟨_, _, hload, _, _, _, hps, _⟩
    have hred' : P.ReducedFeasible ℓ fBar
        (WithLp.toLp 2 (N.genSelMatrix *ᵥ d'.p)) (WithLp.toLp 2 (N.genSelMatrix *ᵥ d'.q)) :=
      (P.origFeasible_toOrigDispatch_iff ℓ fBar _ _).mp
        ((P.toOrigDispatch_genSel_loadSel_eq hd') ▸ hd')
    have hle := h _ _ hred'
    rw [P.origObj_toOrigDispatch, P.origObj_eq_reducedObj_sub hload hps]
    linarith

/-- Equivalence between original optimality of `d` and reduced optimality of its generator
component `(A_g d.p, A_g d.q)` together with original feasibility of `d`. -/
theorem LinDistFlowOpf.isOrigOptimal_iff_isReducedOptimal (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (d : OrigDispatch n) :
    P.IsOrigOptimal ℓ fBar d ↔
      P.OrigFeasible ℓ fBar d ∧
        P.IsReducedOptimal ℓ fBar
          (WithLp.toLp 2 (N.genSelMatrix *ᵥ d.p)) (WithLp.toLp 2 (N.genSelMatrix *ᵥ d.q)) := by
  constructor
  · intro h
    have hd : P.OrigFeasible ℓ fBar d := (P.isOrigOptimal_iff.mp h).1
    refine ⟨hd, (P.isOrigOptimal_toOrigDispatch_iff ℓ fBar _ _).mp ?_⟩
    rwa [← P.toOrigDispatch_genSel_loadSel_eq hd]
  · rintro ⟨hd, hred⟩
    rw [P.toOrigDispatch_genSel_loadSel_eq hd]
    exact (P.isOrigOptimal_toOrigDispatch_iff ℓ fBar _ _).mpr hred

end OpfEquivalence

/-! ### 2. Joint convexity of the reduced optimal value `J(ℓ, f̄)` -/

section JointConvexity

variable {n : ℕ} {N : RadialNetwork n} (P : LinDistFlowOpf N)

private lemma branchRealFlow_add_smul (i : Fin n) {a b : ℝ}
    (pg₁ pg₂ : GenVec N) (ℓ₁ ℓ₂ : LoadDemand N) :
    N.branchRealFlow i (a • pg₁ + b • pg₂) (a • ℓ₁ + b • ℓ₂) =
      a * N.branchRealFlow i pg₁ ℓ₁ + b * N.branchRealFlow i pg₂ ℓ₂ := by
  rw [N.branchRealFlow_def, N.branchRealFlow_def, N.branchRealFlow_def,
    inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, inner_smul_right]
  ring

private lemma branchImagFlow_add_smul (i : Fin n) {a b : ℝ}
    (qg₁ qg₂ : GenVec N) (ℓ₁ ℓ₂ : LoadDemand N) :
    N.branchImagFlow i (a • qg₁ + b • qg₂) (a • ℓ₁ + b • ℓ₂) =
      a * N.branchImagFlow i qg₁ ℓ₁ + b * N.branchImagFlow i qg₂ ℓ₂ := by
  rw [N.branchImagFlow_def, N.branchImagFlow_def, N.branchImagFlow_def,
    inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, inner_smul_right]
  ring

private lemma branchFlowVec_add_smul (i : Fin n) {a b : ℝ}
    (pg₁ qg₁ pg₂ qg₂ : GenVec N) (ℓ₁ ℓ₂ : LoadDemand N) :
    N.branchFlowVec i (a • pg₁ + b • pg₂) (a • qg₁ + b • qg₂) (a • ℓ₁ + b • ℓ₂) =
      a • N.branchFlowVec i pg₁ qg₁ ℓ₁ + b • N.branchFlowVec i pg₂ qg₂ ℓ₂ := by
  apply WithLp.ofLp_injective
  ext
  · simp [N.branchFlowVec_fst, branchRealFlow_add_smul]
  · simp [N.branchFlowVec_snd, branchImagFlow_add_smul]

/-- Joint convexity of the reduced LDF-OPF feasibility relation in `(ℓ, fBar, pg, qg)`. -/
theorem LinDistFlowOpf.reducedFeasible_add_smul
    {ℓ₁ ℓ₂ : LoadDemand N} {fBar₁ fBar₂ : BranchLimit n} {pg₁ qg₁ pg₂ qg₂ : GenVec N}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : P.ReducedFeasible ℓ₁ fBar₁ pg₁ qg₁)
    (h₂ : P.ReducedFeasible ℓ₂ fBar₂ pg₂ qg₂) :
    P.ReducedFeasible (a • ℓ₁ + b • ℓ₂) (a • fBar₁ + b • fBar₂)
      (a • pg₁ + b • pg₂) (a • qg₁ + b • qg₂) := by
  rw [P.reducedFeasible_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨hlin₁, hbox₁, hsoc₁⟩
  rcases h₂ with ⟨hlin₂, hbox₂, hsoc₂⟩
  refine ⟨fun r ↦ ?_, fun g ↦ ?_, fun i ↦ ?_⟩
  · have hl := mul_le_mul_of_nonneg_left (hlin₁ r) ha
    have hr := mul_le_mul_of_nonneg_left (hlin₂ r) hb
    simp only [Pi.add_apply, mul_add] at hl hr
    have hmv : ∀ {α : Type} [Fintype α] (M : Matrix (LinConsIdx n) α ℝ) (u v : α → ℝ),
        (M *ᵥ (fun j ↦ a * u j + b * v j)) r = a * (M *ᵥ u) r + b * (M *ᵥ v) r := by
      intro α _ M u v
      simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
    change (P.linMp *ᵥ (fun j ↦ a * pg₁.ofLp j + b * pg₂.ofLp j)) r +
        (P.linMq *ᵥ (fun j ↦ a * qg₁.ofLp j + b * qg₂.ofLp j)) r ≤
      (P.linG *ᵥ (fun j ↦ a * ℓ₁.ofLp j + b * ℓ₂.ofLp j)) r + P.linH r
    rw [hmv P.linMp pg₁.ofLp pg₂.ofLp, hmv P.linMq qg₁.ofLp qg₂.ofLp,
      hmv P.linG ℓ₁.ofLp ℓ₂.ofLp]
    have hH : P.linH r = a * P.linH r + b * P.linH r := by
      calc P.linH r = (a + b) * P.linH r := by rw [hab, one_mul]
        _ = a * P.linH r + b * P.linH r := add_mul a b (P.linH r)
    linarith
  · have h1 := hbox₁ g
    have h2 := hbox₂ g
    have hpgMin : P.pgMin g = a * P.pgMin g + b * P.pgMin g := by rw [← add_mul, hab, one_mul]
    have hpgMax : P.pgMax g = a * P.pgMax g + b * P.pgMax g := by rw [← add_mul, hab, one_mul]
    have hqgMin : P.qgMin g = a * P.qgMin g + b * P.qgMin g := by rw [← add_mul, hab, one_mul]
    have hqgMax : P.qgMax g = a * P.qgMax g + b * P.qgMax g := by rw [← add_mul, hab, one_mul]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_left h1.1 ha, mul_le_mul_of_nonneg_left h2.1 hb]
    · linarith [mul_le_mul_of_nonneg_left h1.2.1 ha, mul_le_mul_of_nonneg_left h2.2.1 hb]
    · linarith [mul_le_mul_of_nonneg_left h1.2.2.1 ha, mul_le_mul_of_nonneg_left h2.2.2.1 hb]
    · linarith [mul_le_mul_of_nonneg_left h1.2.2.2 ha, mul_le_mul_of_nonneg_left h2.2.2.2 hb]
  · rw [branchFlowVec_add_smul]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hl := mul_le_mul_of_nonneg_left (hsoc₁ i) ha
    have hr := mul_le_mul_of_nonneg_left (hsoc₂ i) hb
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith

/-- Joint convexity of the epigraph of `P.reducedOptVal` in `(ℓ, fBar)`. -/
theorem LinDistFlowOpf.convex_epigraph_reducedOptVal :
    Convex ℝ
      {p : (LoadDemand N × BranchLimit n) × ℝ | P.reducedOptVal p.1.1 p.1.2 ≤ (p.2 : EReal)} := by
  rintro ⟨⟨ℓ₁, fBar₁⟩, t₁⟩ ht₁ ⟨⟨ℓ₂, fBar₂⟩, t₂⟩ ht₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at ht₁ ht₂ ⊢
  suffices hforall : ∀ ε : ℝ, 0 < ε →
      P.reducedOptVal (a • ℓ₁ + b • ℓ₂) (a • fBar₁ + b • fBar₂) ≤
        ((a * t₁ + b * t₂ + ε : ℝ) : EReal) by
    cases hz : P.reducedOptVal (a • ℓ₁ + b • ℓ₂) (a • fBar₁ + b • fBar₂) with
    | bot => exact bot_le
    | top =>
      have h1 := hforall 1 zero_lt_one
      rw [hz] at h1
      exact False.elim ((EReal.coe_lt_top _).not_ge h1)
    | coe w =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hε' := hforall ε hε
      rw [hz, EReal.coe_le_coe_iff] at hε'
      exact hε'
  intro ε hε
  have h1lt : P.reducedOptVal ℓ₁ fBar₁ < ((t₁ + ε : ℝ) : EReal) :=
    lt_of_le_of_lt ht₁ (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right t₁ hε))
  have h2lt : P.reducedOptVal ℓ₂ fBar₂ < ((t₂ + ε : ℝ) : EReal) :=
    lt_of_le_of_lt ht₂ (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right t₂ hε))
  rw [P.reducedOptVal_def, sInf_lt_iff] at h1lt h2lt
  rcases h1lt with ⟨_, ⟨⟨pg₁, qg₁⟩, hred₁, rfl⟩, hobj₁⟩
  rcases h2lt with ⟨_, ⟨⟨pg₂, qg₂⟩, hred₂, rfl⟩, hobj₂⟩
  dsimp only at hobj₁ hobj₂
  rw [EReal.coe_lt_coe_iff] at hobj₁ hobj₂
  have hred_comb := P.reducedFeasible_add_smul ha hb hab hred₁ hred₂
  rw [P.reducedOptVal_def]
  refine le_trans (sInf_le ⟨⟨a • pg₁ + b • pg₂, a • qg₁ + b • qg₂⟩, hred_comb, rfl⟩) ?_
  dsimp only
  rw [EReal.coe_le_coe_iff]
  rw [P.reducedObj_def] at hobj₁ hobj₂ ⊢
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  nlinarith

/-- Convexity of the effective domain `{(ℓ, fBar) | P.reducedOptVal ℓ fBar ≠ ⊤}` where the
reduced LDF-OPF is feasible. -/
theorem LinDistFlowOpf.convex_effectiveDomain_reducedOptVal :
    Convex ℝ {x : LoadDemand N × BranchLimit n | P.reducedOptVal x.1 x.2 ≠ ⊤} := by
  rintro ⟨ℓ₁, fBar₁⟩ h₁ ⟨ℓ₂, fBar₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] at h₁ h₂ ⊢
  have hex : ∀ {ℓ : LoadDemand N} {fBar : BranchLimit n},
      P.reducedOptVal ℓ fBar ≠ ⊤ → ∃ t : ℝ, P.reducedOptVal ℓ fBar ≤ (t : EReal) := by
    intro ℓ fBar hne
    cases hval : P.reducedOptVal ℓ fBar with
    | bot => exact ⟨0, bot_le⟩
    | top => exact False.elim (hne hval)
    | coe r => exact ⟨r, le_rfl⟩
  obtain ⟨t₁, ht₁⟩ := hex h₁
  obtain ⟨t₂, ht₂⟩ := hex h₂
  have hepi :
      P.reducedOptVal (a • ℓ₁ + b • ℓ₂) (a • fBar₁ + b • fBar₂) ≤
        ((a * t₁ + b * t₂ : ℝ) : EReal) := by
    have hmem := P.convex_epigraph_reducedOptVal (x := ((ℓ₁, fBar₁), t₁)) ht₁
      (y := ((ℓ₂, fBar₂), t₂)) ht₂ ha hb hab
    simpa only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] using hmem
  exact ne_of_lt (lt_of_le_of_lt hepi (EReal.coe_lt_top _))

end JointConvexity

/-! ### 3. Section II.C `case4ba` exact matrix and constraint equations -/

section Case4ba

private lemma case4baNetwork_digraph : case4baNetwork.digraph = case4baDigraph := by
  rw [case4baNetwork_def]

private lemma case4ba_downstream_leaf {r : Fin 4} (hr : r = 1 ∨ r = 3) :
    case4baNetwork.downstreamSet r = {r} := by
  ext v
  rw [case4baNetwork.mem_downstreamSet_iff, case4baNetwork_digraph]
  change Relation.ReflTransGen case4baDigraph.Adj r v ↔ v ∈ ({r} : Finset (Fin 4))
  constructor
  · intro h
    rcases h.cases_head with h_eq | ⟨u, hru, _⟩
    · subst h_eq; simp
    · rw [case4baDigraph_adj] at hru
      rcases hr with rfl | rfl <;>
        rcases hru with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact absurd h0 (by decide)
  · intro hv
    rw [Finset.mem_singleton] at hv
    subst hv
    exact Relation.ReflTransGen.refl

private lemma case4ba_downstream_2 :
    case4baNetwork.downstreamSet 2 = {1, 2} := by
  ext v
  rw [case4baNetwork.mem_downstreamSet_iff, case4baNetwork_digraph]
  change Relation.ReflTransGen case4baDigraph.Adj 2 v ↔ v ∈ ({1, 2} : Finset (Fin 4))
  constructor
  · intro h
    rcases h.cases_head with h_eq | ⟨u, h2u, huv⟩
    · subst h_eq; simp
    · rw [case4baDigraph_adj] at h2u
      rcases h2u with ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩
      · exact absurd h0 (by decide)
      · rcases huv.cases_head with h_eq' | ⟨w, h1w, _⟩
        · subst h_eq'; simp
        · rw [case4baDigraph_adj] at h1w
          rcases h1w with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
  · intro hv
    fin_cases v
    · simp at hv
    · exact Relation.ReflTransGen.single (by simp)
    · exact Relation.ReflTransGen.refl
    · simp at hv

/-- Entrywise formula for `case4baNetwork.flowMatrix`, matching
`[[-1, 0, 0], [-1, -1, 0], [0, 0, -1]]`. -/
theorem case4baNetwork_flowMatrix_apply (i j : Fin 3) :
    case4baNetwork.flowMatrix i j =
      match i, j with
      | 0, 0 => -1
      | 1, 0 => -1
      | 1, 1 => -1
      | 2, 2 => -1
      | _, _ => 0 := by
  rw [case4baNetwork.flowMatrix_apply_eq_ite_mem]
  fin_cases i
  · change (if j.succ ∈ case4baNetwork.downstreamSet 1 then (-1 : ℝ) else 0) = _
    rw [case4ba_downstream_leaf (Or.inl rfl)]
    fin_cases j <;> simp
  · change (if j.succ ∈ case4baNetwork.downstreamSet 2 then (-1 : ℝ) else 0) = _
    rw [case4ba_downstream_2]
    fin_cases j <;> simp
  · change (if j.succ ∈ case4baNetwork.downstreamSet 3 then (-1 : ℝ) else 0) = _
    rw [case4ba_downstream_leaf (Or.inr rfl)]
    fin_cases j <;> simp

/-- Matrix equality identifying `case4baNetwork.flowMatrix` entrywise as
`[[-1, 0, 0], [-1, -1, 0], [0, 0, -1]]`. -/
theorem case4baNetwork_flowMatrix_eq :
    case4baNetwork.flowMatrix =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => -1
        | 1, 0 => -1
        | 1, 1 => -1
        | 2, 2 => -1
        | _, _ => 0 := by
  ext i j
  exact case4baNetwork_flowMatrix_apply i j

/-- Entrywise formula for `case4baNetwork.canonicalR`, matching
`[[0.012, 0.006, 0], [0.006, 0.006, 0], [0, 0, 0.006]]`. -/
theorem case4baNetwork_canonicalR_apply (i j : Fin 3) :
    case4baNetwork.canonicalR i j =
      match i, j with
      | 0, 0 => 3 / 250
      | 0, 1 => 3 / 500
      | 1, 0 => 3 / 500
      | 1, 1 => 3 / 500
      | 2, 2 => 3 / 500
      | _, _ => 0 := by
  rw [case4baNetwork.canonicalR_def]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    case4baNetwork_resistance, smul_eq_mul, Fin.sum_univ_three]
  simp_rw [case4baNetwork_flowMatrix_apply]
  fin_cases i <;> fin_cases j <;> dsimp only <;> norm_num

/-- Entrywise formula for `case4baNetwork.canonicalX`, matching
`[[0.024, 0.012, 0], [0.012, 0.012, 0], [0, 0, 0.012]]`. -/
theorem case4baNetwork_canonicalX_apply (i j : Fin 3) :
    case4baNetwork.canonicalX i j =
      match i, j with
      | 0, 0 => 3 / 125
      | 0, 1 => 3 / 250
      | 1, 0 => 3 / 250
      | 1, 1 => 3 / 250
      | 2, 2 => 3 / 250
      | _, _ => 0 := by
  rw [case4baNetwork.canonicalX_def]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    case4baNetwork_reactance, smul_eq_mul, Fin.sum_univ_three]
  simp_rw [case4baNetwork_flowMatrix_apply]
  fin_cases i <;> fin_cases j <;> dsimp only <;> norm_num

private lemma case4ba_genBus_val_eq_zero (g : GenBus case4baNetwork) : g.1 = 0 := by
  rcases g with ⟨i, hi⟩
  rw [case4baNetwork_isGen] at hi
  fin_cases i
  · rfl
  · simp at hi
  · simp at hi

private lemma case4ba_loadBus_val_cases (l : LoadBus case4baNetwork) : l.1 = 1 ∨ l.1 = 2 := by
  rcases l with ⟨i, hi⟩
  rw [case4baNetwork_isGen] at hi
  fin_cases i
  · simp at hi
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Branch `1` (`0`-based index for paper branch `2`) generator sensitivity `r_2 = [-1]`. -/
theorem case4baNetwork_rVec_one (g : GenBus case4baNetwork) :
    (case4baNetwork.rVec 1).ofLp g = -1 := by
  rw [case4baNetwork.rVec_apply, case4baNetwork_flowMatrix_apply, case4ba_genBus_val_eq_zero g]
  rfl

/-- Branch `1` (`0`-based index for paper branch `2`) real load sensitivity
`s_2ᵀ = [-1, 0, 0, 0]`. -/
theorem case4baNetwork_sVec_one (u : LoadBus case4baNetwork ⊕ LoadBus case4baNetwork) :
    (case4baNetwork.sVec 1).ofLp u =
      match u with
      | .inl l => if l.1 = 1 then -1 else 0
      | .inr _ => 0 := by
  rcases u with l | _
  · rw [case4baNetwork.sVec_apply_inl, case4baNetwork_flowMatrix_apply]
    rcases case4ba_loadBus_val_cases l with hl | hl <;> simp [hl]
  · rw [case4baNetwork.sVec_apply_inr]

/-- Branch `1` (`0`-based index for paper branch `2`) reactive load sensitivity
`t_2ᵀ = [0, 0, -1, 0]`. -/
theorem case4baNetwork_tVec_one (u : LoadBus case4baNetwork ⊕ LoadBus case4baNetwork) :
    (case4baNetwork.tVec 1).ofLp u =
      match u with
      | .inl _ => 0
      | .inr l => if l.1 = 1 then -1 else 0 := by
  rcases u with _ | l
  · rw [case4baNetwork.tVec_apply_inl]
  · rw [case4baNetwork.tVec_apply_inr, case4baNetwork_flowMatrix_apply]
    rcases case4ba_loadBus_val_cases l with hl | hl <;> simp [hl]

private lemma case4ba_sum_gen (f : GenBus case4baNetwork → ℝ) :
    ∑ g : GenBus case4baNetwork, f g = f ⟨0, by rw [case4baNetwork_isGen]; rfl⟩ := by
  refine Finset.sum_eq_single
    (⟨0, by rw [case4baNetwork_isGen]; rfl⟩ : GenBus case4baNetwork) ?_ ?_
  · intro g _ hne
    exact absurd (Subtype.ext (case4ba_genBus_val_eq_zero g)) hne
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma case4ba_sum_load (f : LoadBus case4baNetwork → ℝ) :
    ∑ l : LoadBus case4baNetwork, f l =
      f ⟨1, by rw [case4baNetwork_isGen]; rfl⟩ + f ⟨2, by rw [case4baNetwork_isGen]; rfl⟩ := by
  have h12 :
      (⟨1, by rw [case4baNetwork_isGen]; rfl⟩ : LoadBus case4baNetwork) ≠
        ⟨2, by rw [case4baNetwork_isGen]; rfl⟩ := by
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  rw [← Finset.sum_pair h12]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext l
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
    true_iff]
  exact case4ba_loadBus_val_cases l

/-- Explicit real branch power flows `f^p(0), f^p(1), f^p(2)` on `case4baNetwork`. -/
theorem case4baNetwork_branchRealFlow (pg : GenVec case4baNetwork)
    (ℓ : LoadDemand case4baNetwork) :
    case4baNetwork.branchRealFlow 0 pg ℓ = -pg.ofLp ⟨0, by rw [case4baNetwork_isGen]; rfl⟩ ∧
      case4baNetwork.branchRealFlow 1 pg ℓ =
        -pg.ofLp ⟨0, by rw [case4baNetwork_isGen]; rfl⟩ -
          loadRealDemand ℓ ⟨1, by rw [case4baNetwork_isGen]; rfl⟩ ∧
      case4baNetwork.branchRealFlow 2 pg ℓ =
        -loadRealDemand ℓ ⟨2, by rw [case4baNetwork_isGen]; rfl⟩ := by
  have heval : ∀ i : Fin 3,
      case4baNetwork.branchRealFlow i pg ℓ =
        case4baNetwork.flowMatrix i 0 * pg.ofLp ⟨0, by rw [case4baNetwork_isGen]; rfl⟩ +
          case4baNetwork.flowMatrix i 1 *
            loadRealDemand ℓ ⟨1, by rw [case4baNetwork_isGen]; rfl⟩ +
          case4baNetwork.flowMatrix i 2 *
            loadRealDemand ℓ ⟨2, by rw [case4baNetwork_isGen]; rfl⟩ := by
    intro i
    rw [case4baNetwork.branchRealFlow_def, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type,
      case4ba_sum_gen, case4ba_sum_load]
    simp only [RCLike.inner_apply, conj_trivial, case4baNetwork.sVec_apply_inr, mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [case4baNetwork.rVec_apply, case4baNetwork.sVec_apply_inl,
      case4baNetwork.sVec_apply_inl, loadRealDemand_apply, loadRealDemand_apply]
    ring
  simp_rw [heval, case4baNetwork_flowMatrix_apply]
  refine ⟨by ring, by ring, by ring⟩

/-- Explicit reactive branch power flows `f^q(0), f^q(1), f^q(2)` on `case4baNetwork`. -/
theorem case4baNetwork_branchImagFlow (qg : GenVec case4baNetwork)
    (ℓ : LoadDemand case4baNetwork) :
    case4baNetwork.branchImagFlow 0 qg ℓ = -qg.ofLp ⟨0, by rw [case4baNetwork_isGen]; rfl⟩ ∧
      case4baNetwork.branchImagFlow 1 qg ℓ =
        -qg.ofLp ⟨0, by rw [case4baNetwork_isGen]; rfl⟩ -
          loadImagDemand ℓ ⟨1, by rw [case4baNetwork_isGen]; rfl⟩ ∧
      case4baNetwork.branchImagFlow 2 qg ℓ =
        -loadImagDemand ℓ ⟨2, by rw [case4baNetwork_isGen]; rfl⟩ := by
  have heval : ∀ i : Fin 3,
      case4baNetwork.branchImagFlow i qg ℓ =
        case4baNetwork.flowMatrix i 0 * qg.ofLp ⟨0, by rw [case4baNetwork_isGen]; rfl⟩ +
          case4baNetwork.flowMatrix i 1 *
            loadImagDemand ℓ ⟨1, by rw [case4baNetwork_isGen]; rfl⟩ +
          case4baNetwork.flowMatrix i 2 *
            loadImagDemand ℓ ⟨2, by rw [case4baNetwork_isGen]; rfl⟩ := by
    intro i
    rw [case4baNetwork.branchImagFlow_def, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type,
      case4ba_sum_gen, case4ba_sum_load, case4ba_sum_load]
    simp only [RCLike.inner_apply, conj_trivial, case4baNetwork.tVec_apply_inl, mul_zero,
      zero_add]
    rw [case4baNetwork.rVec_apply, case4baNetwork.tVec_apply_inr,
      case4baNetwork.tVec_apply_inr, loadImagDemand_apply, loadImagDemand_apply]
    ring
  simp_rw [heval, case4baNetwork_flowMatrix_apply]
  refine ⟨by ring, by ring, by ring⟩

private lemma case4baOpf_R : case4baOpf.R = case4baNetwork.canonicalR := rfl
private lemma case4baOpf_X : case4baOpf.X = case4baNetwork.canonicalX := rfl
private lemma case4baOpf_v0 : case4baOpf.v0 = 21 / 20 := rfl
private lemma case4baOpf_vMin :
    case4baOpf.vMin = fun k ↦ if k = 0 then 21 / 20 else 19 / 20 := rfl
private lemma case4baOpf_vMax : case4baOpf.vMax = fun _ ↦ 21 / 20 := rfl
private lemma case4baOpf_pgMin : case4baOpf.pgMin = fun _ ↦ -10 := rfl
private lemma case4baOpf_pgMax : case4baOpf.pgMax = fun _ ↦ 10 := rfl
private lemma case4baOpf_qgMin : case4baOpf.qgMin = fun _ ↦ -10 := rfl
private lemma case4baOpf_qgMax : case4baOpf.qgMax = fun _ ↦ 10 := rfl
private lemma case4baOpf_psMin : case4baOpf.psMin = -10 := rfl
private lemma case4baOpf_psMax : case4baOpf.psMax = 1 := rfl
private lemma case4baOpf_qsMin : case4baOpf.qsMin = -10 := rfl
private lemma case4baOpf_qsMax : case4baOpf.qsMax = 10 := rfl

/-- Explicit row entries of `case4baOpf.linMp`. -/
theorem case4baOpf_linMp_row (row : LinConsIdx 3) (g : GenBus case4baNetwork) :
    case4baOpf.linMp row g =
      match row with
      | .inl 0 => 3 / 250
      | .inl 1 => 3 / 500
      | .inl 2 => 0
      | .inr (.inl 0) => -(3 / 250)
      | .inr (.inl 1) => -(3 / 500)
      | .inr (.inl 2) => 0
      | .inr (.inr 0) => -1
      | .inr (.inr 1) => 1
      | .inr (.inr 2) => 0
      | .inr (.inr 3) => 0 := by
  rcases row with k | k | f4
  · rw [case4baOpf.linMp_inl, case4baOpf_R, case4baNetwork_canonicalR_apply,
      case4ba_genBus_val_eq_zero g]
    fin_cases k <;> dsimp only <;> norm_num
  · rw [case4baOpf.linMp_inr_inl, case4baOpf_R, case4baNetwork_canonicalR_apply,
      case4ba_genBus_val_eq_zero g]
    fin_cases k <;> dsimp only <;> norm_num
  · fin_cases f4
    · exact case4baOpf.linMp_inr_inr_zero g
    · exact case4baOpf.linMp_inr_inr_one g
    · exact case4baOpf.linMp_inr_inr_two g
    · exact case4baOpf.linMp_inr_inr_three g

/-- Explicit row entries of `case4baOpf.linMq`. -/
theorem case4baOpf_linMq_row (row : LinConsIdx 3) (g : GenBus case4baNetwork) :
    case4baOpf.linMq row g =
      match row with
      | .inl 0 => 3 / 125
      | .inl 1 => 3 / 250
      | .inl 2 => 0
      | .inr (.inl 0) => -(3 / 125)
      | .inr (.inl 1) => -(3 / 250)
      | .inr (.inl 2) => 0
      | .inr (.inr 0) => 0
      | .inr (.inr 1) => 0
      | .inr (.inr 2) => -1
      | .inr (.inr 3) => 1 := by
  rcases row with k | k | f4
  · rw [case4baOpf.linMq_inl, case4baOpf_X, case4baNetwork_canonicalX_apply,
      case4ba_genBus_val_eq_zero g]
    fin_cases k <;> dsimp only <;> norm_num
  · rw [case4baOpf.linMq_inr_inl, case4baOpf_X, case4baNetwork_canonicalX_apply,
      case4ba_genBus_val_eq_zero g]
    fin_cases k <;> dsimp only <;> norm_num
  · fin_cases f4
    · exact case4baOpf.linMq_inr_inr_zero g
    · exact case4baOpf.linMq_inr_inr_one g
    · exact case4baOpf.linMq_inr_inr_two g
    · exact case4baOpf.linMq_inr_inr_three g

/-- Explicit row entries of `case4baOpf.linG`. -/
theorem case4baOpf_linG_row (row : LinConsIdx 3)
    (col : LoadBus case4baNetwork ⊕ LoadBus case4baNetwork) :
    case4baOpf.linG row col =
      match row, col with
      | .inl 0, .inl l => if l.1 = 1 then -(3 / 500) else 0
      | .inl 0, .inr l => if l.1 = 1 then -(3 / 250) else 0
      | .inl 1, .inl l => if l.1 = 1 then -(3 / 500) else 0
      | .inl 1, .inr l => if l.1 = 1 then -(3 / 250) else 0
      | .inl 2, .inl l => if l.1 = 2 then -(3 / 500) else 0
      | .inl 2, .inr l => if l.1 = 2 then -(3 / 250) else 0
      | .inr (.inl 0), .inl l => if l.1 = 1 then 3 / 500 else 0
      | .inr (.inl 0), .inr l => if l.1 = 1 then 3 / 250 else 0
      | .inr (.inl 1), .inl l => if l.1 = 1 then 3 / 500 else 0
      | .inr (.inl 1), .inr l => if l.1 = 1 then 3 / 250 else 0
      | .inr (.inl 2), .inl l => if l.1 = 2 then 3 / 500 else 0
      | .inr (.inl 2), .inr l => if l.1 = 2 then 3 / 250 else 0
      | .inr (.inr 0), .inl _ => 1
      | .inr (.inr 0), .inr _ => 0
      | .inr (.inr 1), .inl _ => -1
      | .inr (.inr 1), .inr _ => 0
      | .inr (.inr 2), .inl _ => 0
      | .inr (.inr 2), .inr _ => 1
      | .inr (.inr 3), .inl _ => 0
      | .inr (.inr 3), .inr _ => -1 := by
  rcases row with k | k | f4 <;> rcases col with l | l
  · rw [case4baOpf.linG_inl_inl, case4baOpf_R, case4baNetwork_canonicalR_apply]
    rcases case4ba_loadBus_val_cases l with hl | hl <;> fin_cases k <;> simp [hl]
  · rw [case4baOpf.linG_inl_inr, case4baOpf_X, case4baNetwork_canonicalX_apply]
    rcases case4ba_loadBus_val_cases l with hl | hl <;> fin_cases k <;> simp [hl]
  · rw [case4baOpf.linG_inr_inl_inl, case4baOpf_R, case4baNetwork_canonicalR_apply]
    rcases case4ba_loadBus_val_cases l with hl | hl <;> fin_cases k <;> simp [hl]
  · rw [case4baOpf.linG_inr_inl_inr, case4baOpf_X, case4baNetwork_canonicalX_apply]
    rcases case4ba_loadBus_val_cases l with hl | hl <;> fin_cases k <;> simp [hl]
  · fin_cases f4
    · exact case4baOpf.linG_inr_inr_zero_inl l
    · exact case4baOpf.linG_inr_inr_one_inl l
    · exact case4baOpf.linG_inr_inr_two_inl l
    · exact case4baOpf.linG_inr_inr_three_inl l
  · fin_cases f4
    · exact case4baOpf.linG_inr_inr_zero_inr l
    · exact case4baOpf.linG_inr_inr_one_inr l
    · exact case4baOpf.linG_inr_inr_two_inr l
    · exact case4baOpf.linG_inr_inr_three_inr l

/-- The slack real-power upper-bound row `inr (inr 0)` in `case4baOpf` reduces to
`-p_g - [1, 1, 0, 0] ℓ ≤ 1`. -/
theorem case4baOpf_slack_row_zero (pg qg : GenVec case4baNetwork)
    (ℓ : LoadDemand case4baNetwork) :
    (case4baOpf.linMp *ᵥ pg.ofLp + case4baOpf.linMq *ᵥ qg.ofLp) (.inr (.inr 0)) ≤
        (case4baOpf.linG *ᵥ ℓ.ofLp + case4baOpf.linH) (.inr (.inr 0)) ↔
      -pg.ofLp ⟨0, by rw [case4baNetwork_isGen]; rfl⟩ -
          (loadRealDemand ℓ ⟨1, by rw [case4baNetwork_isGen]; rfl⟩ +
            loadRealDemand ℓ ⟨2, by rw [case4baNetwork_isGen]; rfl⟩) ≤ 1 := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    case4ba_sum_gen, case4ba_sum_load, case4baOpf.linMp_inr_inr_zero,
    case4baOpf.linMq_inr_inr_zero, case4baOpf.linG_inr_inr_zero_inl,
    case4baOpf.linG_inr_inr_zero_inr, case4baOpf.linH_inr_inr_zero, case4baOpf_psMax,
    loadRealDemand_apply]
  norm_num
  constructor <;> intro h <;> linarith

private lemma case4baZeroDispatch_p : case4baZeroDispatch.p = 0 := rfl
private lemma case4baZeroDispatch_q : case4baZeroDispatch.q = 0 := rfl
private lemma case4baZeroDispatch_v : case4baZeroDispatch.v = fun _ ↦ 21 / 20 := rfl
private lemma case4baZeroDispatch_ps : case4baZeroDispatch.ps = 0 := rfl
private lemma case4baZeroDispatch_qs : case4baZeroDispatch.qs = 0 := rfl

/-- The zero-injection dispatch `case4baZeroDispatch` is original-feasible for `case4baOpf` under
zero demand and branch limit `3` p.u. -/
theorem case4baZeroDispatch_origFeasible :
    case4baOpf.OrigFeasible 0 (WithLp.toLp 2 fun _ ↦ 3) case4baZeroDispatch := by
  rw [case4baOpf.origFeasible_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [case4baZeroDispatch_v, case4baZeroDispatch_p, case4baZeroDispatch_q, case4baOpf_v0]
  · intro k
    fin_cases k <;> simp [case4baZeroDispatch_v, case4baOpf_vMin, case4baOpf_vMax] <;> norm_num
  · ext l
    simp [case4baZeroDispatch_p, loadRealDemand_apply]
  · ext l
    simp [case4baZeroDispatch_q, loadImagDemand_apply]
  · intro g
    simp [case4baZeroDispatch_p, case4baOpf_pgMin, case4baOpf_pgMax]
  · intro g
    simp [case4baZeroDispatch_q, case4baOpf_qgMin, case4baOpf_qgMax]
  · simp [case4baZeroDispatch_ps, case4baZeroDispatch_p]
  · simp [case4baZeroDispatch_qs, case4baZeroDispatch_q]
  · simp [case4baZeroDispatch_ps, case4baOpf_psMin]
  · simp [case4baZeroDispatch_ps, case4baOpf_psMax]
  · simp [case4baZeroDispatch_qs, case4baOpf_qsMin]
  · simp [case4baZeroDispatch_qs, case4baOpf_qsMax]
  · intro i
    simp only [case4baZeroDispatch_p, case4baZeroDispatch_q, Matrix.mulVec_zero, Pi.zero_apply]
    have hnorm : ‖WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))‖ = 0 := by
      change ‖(0 : WithLp 2 (ℝ × ℝ))‖ = 0
      exact norm_zero
    rw [hnorm]
    norm_num

end Case4ba

end Papers.arxiv_2305_00400
