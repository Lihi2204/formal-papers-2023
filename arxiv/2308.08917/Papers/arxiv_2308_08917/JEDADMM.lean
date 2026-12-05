/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Swati
Bhattacharya, K. V. S. Hari, and Yonina C. Eldar, "Unfolding for Joint Channel Estimation and Symbol
Detection in MIMO Communication Systems", arXiv:2308.08917 (v1), https://arxiv.org/abs/2308.08917v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2308_08917/README.md. -/

public import Papers.arxiv_2308_08917.DetectionAndJEDAM

/-!
# JED-ADMM Alternating Direction Method of Multipliers and FLOPS Complexity

Formalizes Section IV of `arXiv:2308.08917v1` (Bhattacharya, Hari, and Eldar):

1. **ADMM variable splitting and augmented Lagrangians (`Papers.arxiv_2308_08917.jed_eq_split`,
   `Papers.arxiv_2308_08917.jedUnscaledLagrangian_eq_scaled`,
   `Papers.arxiv_2308_08917.jedScaledLagrangian_admm_bridge`)**: proves equivalence of Eq. (9) to
   Eq. (8), proves the completing-the-square identity relating the repaired real unscaled
   Lagrangian to Eq. (11), and bridges Eq. (11) to `ADMM.admmAugLagrangian`.
2. **JED-ADMM updates (`Papers.arxiv_2308_08917.jedAdmmInit`,
   `Papers.arxiv_2308_08917.jedAdmmStep1`, `Papers.arxiv_2308_08917.jedAdmmStep2`,
   `Papers.arxiv_2308_08917.jedAdmmStep3`, `Papers.arxiv_2308_08917.jedAdmmStep4`,
   `Papers.arxiv_2308_08917.jedAdmmIterate`, `Papers.arxiv_2308_08917.jedAdmmDetect`)**:
   formalizes Algorithm 2 initialization and Steps 1–4.
3. **Subproblem optimality (`Papers.arxiv_2308_08917.isLeast_jedAdmmStep1`,
   `Papers.arxiv_2308_08917.isMinOn_jedAdmmStep2_iff`,
   `Papers.arxiv_2308_08917.isLeast_jedAdmmStep4`) and dual ascent repair
   (`Papers.arxiv_2308_08917.isMax_jedAdmmStep3_proxDual`)**: proves unique global optimality of
   Step 1 Eq. (13), Step 2 Eq. (15) (with convex-hull radius `√β - 1`), and Step 4 Eq. (19), while
   proving that Eq. (16)'s dual minimization is unbounded below
   (`Papers.arxiv_2308_08917.jedScaledLagrangian_dual_unbounded`) and Eq. (17) is the unique
   proximal dual ascent step.
4. **FLOPS complexity (`Papers.arxiv_2308_08917.jedInitFlops`,
   `Papers.arxiv_2308_08917.jedAdmmIterFlopsPaperTotal`,
   `Papers.arxiv_2308_08917.jedAmIterFlopsPaperTotal`,
   `Papers.arxiv_2308_08917.jedFlops_example_16`,
   `Papers.arxiv_2308_08917.jedTableII_errata_witness`)**: formalizes Section IV-B and Table III
   FLOPS counts and arithmetic discrepancies.

## Main declarations

- `Papers.arxiv_2308_08917.jed_eq_split`,
  `Papers.arxiv_2308_08917.jedUnscaledLagrangianRaw_erratum_witness`,
  `Papers.arxiv_2308_08917.jedUnscaledLagrangian_eq_scaled`,
  `Papers.arxiv_2308_08917.jedScaledLagrangian_admm_bridge`: split JED formulation and augmented
  Lagrangian identities.
- `Papers.arxiv_2308_08917.jedAdmmInit`, `Papers.arxiv_2308_08917.jedAdmmStep1`,
  `Papers.arxiv_2308_08917.jedAdmmStep2`, `Papers.arxiv_2308_08917.jedAdmmStep3`,
  `Papers.arxiv_2308_08917.jedAdmmStep4`, `Papers.arxiv_2308_08917.jedAdmmStep`,
  `Papers.arxiv_2308_08917.jedAdmmIterate`, `Papers.arxiv_2308_08917.jedAdmmDetect`:
  Algorithm 2 (JED-ADMM) definitions.
- `Papers.arxiv_2308_08917.isLeast_jedAdmmStep1`,
  `Papers.arxiv_2308_08917.isMinOn_jedAdmmStep2_iff`,
  `Papers.arxiv_2308_08917.jedScaledLagrangian_dual_unbounded`,
  `Papers.arxiv_2308_08917.isMax_jedAdmmStep3_proxDual`,
  `Papers.arxiv_2308_08917.isLeast_jedAdmmStep4`,
  `Papers.arxiv_2308_08917.jedAdmmDetect_mem`: subproblem optimality, dual unboundedness
  counterexample, and proximal dual ascent repair.
- `Papers.arxiv_2308_08917.jedInitFlops`,
  `Papers.arxiv_2308_08917.jedAdmmIterFlopsPaperTotal`,
  `Papers.arxiv_2308_08917.jedAmIterFlopsPaperTotal`,
  `Papers.arxiv_2308_08917.jedAdmmIterFlopsPaperTotal_sub_jedAm`,
  `Papers.arxiv_2308_08917.jedFlops_example_16`,
  `Papers.arxiv_2308_08917.jedTableII_errata_witness`: Section IV-B FLOPS analysis.

## Source correspondence

- `arXiv:2308.08917v1` (`doubleColumn_finalJournal_ver1.tex`), Sections IV-A and IV-B,
  Eqs. (9)–(19), Algorithm 2, and Table III.

## Formalization Notes

- **Eq. (10) unprojected complex trace**: `tr(Λ'ᴴ(X_d - Z_d))` can have nonzero imaginary part
  (`Papers.arxiv_2308_08917.jedUnscaledLagrangianRaw_erratum_witness`); taking
  `Re(tr(Λ'ᴴ(X_d - Z_d)))` yields exact equivalence with Eq. (11)
  (`Papers.arxiv_2308_08917.jedUnscaledLagrangian_eq_scaled`).
- **Eq. (15) & Algorithm 2 Step 2 projection radius**: `𝒫_{∞, √β}` projects onto radius `√β` rather
  than `√β - 1` (`qamProj`), which uniquely minimizes Eq. (14)
  (`Papers.arxiv_2308_08917.isMinOn_jedAdmmStep2_iff`).
- **Eq. (16) dual minimization**: minimizing `ℒ_ρ` over `Λ` is unbounded below whenever `X_d ≠ Z_d`
  (`Papers.arxiv_2308_08917.jedScaledLagrangian_dual_unbounded`); Eq. (17) is instead the unique
  maximizer of the proximal dual objective
  (`Papers.arxiv_2308_08917.isMax_jedAdmmStep3_proxDual`).
- **Table III and Section IV-B FLOPS counts**:
  Step 4 omits `+ K^3` for the `K × K` matrix inversion; on `(16, 16, 16, 512)` the printed totals
  evaluate to `561152` (`557056 + 16^3`) and `430080` (`425984 + 16^3`); and on `(64, 80, 80, 512)`
  the printed total formula evaluates to `15892480`, disagreeing with both the sum of printed
  per-step entries (`14131200`) and line 397's `14315520`
  (`Papers.arxiv_2308_08917.jedTableII_errata_witness`).

Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2308_08917

/-! ### Split formulation and augmented Lagrangians -/

/-- **JED variable-splitting equivalence.** A pair `(H, X_d)` minimizes `jedObjective obs` with
`X_d ∈ qamConvexHull K T_d m` if and only if `(H, X_d, X_d)` minimizes `jedObjective obs H X_d`
subject to `Z_d ∈ qamConvexHull K T_d m ∧ X_d = Z_d`. -/
theorem jed_eq_split {N K T_t T_d m : ℕ} (obs : UplinkObservation N K T_t T_d)
    (H : Matrix (Fin N) (Fin K) ℂ) (X_d : Matrix (Fin K) (Fin T_d) ℂ) :
    (X_d ∈ qamConvexHull K T_d m ∧
        ∀ H' : Matrix (Fin N) (Fin K) ℂ, ∀ Z' ∈ qamConvexHull K T_d m,
          jedObjective obs H X_d ≤ jedObjective obs H' Z') ↔
      ((X_d ∈ qamConvexHull K T_d m ∧ X_d = X_d) ∧
        ∀ H' : Matrix (Fin N) (Fin K) ℂ, ∀ X' Z' : Matrix (Fin K) (Fin T_d) ℂ,
          Z' ∈ qamConvexHull K T_d m ∧ X' = Z' →
            jedObjective obs H X_d ≤ jedObjective obs H' X') := by
  constructor
  · rintro ⟨hX, hmin⟩
    refine ⟨⟨hX, rfl⟩, fun H' X' Z' ⟨hZ, hXZ⟩ ↦ ?_⟩
    rw [hXZ]
    exact hmin H' Z' hZ
  · rintro ⟨⟨hX, _⟩, hmin⟩
    exact ⟨hX, fun H' Z' hZ ↦ hmin H' Z' Z' ⟨hZ, rfl⟩⟩

/-- **Counterexample showing `jedUnscaledLagrangianRaw` can be non-real.** For
`N = K = T_t = T_d = 1`, `dualPrime = 1`, `X_d = I • 1`, and `Z_d = 0`, `jedUnscaledLagrangianRaw`
has imaginary part `1`. -/
theorem jedUnscaledLagrangianRaw_erratum_witness (obs : UplinkObservation 1 1 1 1) (ρ : ℝ)
    (H : Matrix (Fin 1) (Fin 1) ℂ) :
    (jedUnscaledLagrangianRaw obs ρ (Complex.I • 1) 0 1 H).im = 1 := by
  rw [jedUnscaledLagrangianRaw_def, Complex.add_im, Complex.add_im, Complex.ofReal_im,
    Complex.ofReal_im]
  simp [Matrix.trace]

/-- **Completing-the-square identity between `jedUnscaledLagrangian` and `jedScaledLagrangian`.**
For any `ρ : ℝ` and scaled dual `dual : Matrix (Fin K) (Fin T_d) ℂ`, substituting
`dualPrime = (ρ : ℂ) • dual` into `jedUnscaledLagrangian` gives `jedScaledLagrangian`. -/
theorem jedUnscaledLagrangian_eq_scaled {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (ρ : ℝ) (X_d Z_d dual : Matrix (Fin K) (Fin T_d) ℂ)
    (H : Matrix (Fin N) (Fin K) ℂ) :
    jedUnscaledLagrangian obs ρ X_d Z_d ((ρ : ℂ) • dual) H =
      jedScaledLagrangian obs ρ X_d Z_d dual H := by
  rw [jedUnscaledLagrangian_def, jedScaledLagrangian_def]
  have htr : (((ρ : ℂ) • dual)ᴴ * (X_d - Z_d)).trace.re =
      ρ * (inner ℂ dual (X_d - Z_d)).re := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.star_def,
      Complex.conj_ofReal, smul_eq_mul, Complex.re_ofReal_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  have hnorm : ‖X_d - Z_d + dual‖ ^ 2 =
      ‖X_d - Z_d‖ ^ 2 + 2 * (inner ℂ dual (X_d - Z_d)).re + ‖dual‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), ← inner_conj_symm dual (X_d - Z_d), RCLike.re_eq_complex_re,
      Complex.conj_re]
  rw [htr, hnorm]
  ring

/-- **Bridge between `jedScaledLagrangian` and `ADMM.admmAugLagrangian`.** For fixed channel `H`,
`jedScaledLagrangian obs ρ X_d Z_d dual H` equals `ADMM.admmAugLagrangian` on
`EuclideanSpace ℝ ((Fin K ⊕ Fin K) × Fin T_d)` with `A = id`, `B = -id`, `c = 0`, and dual
multiplier `ρ • toE dual`. -/
theorem jedScaledLagrangian_admm_bridge {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (ρ : ℝ) (X_d Z_d dual : Matrix (Fin K) (Fin T_d) ℂ) (H : Matrix (Fin N) (Fin K) ℂ) :
    let E := EuclideanSpace ℝ ((Fin K ⊕ Fin K) × Fin T_d)
    let toE : Matrix (Fin K) (Fin T_d) ℂ → E := fun M ↦ WithLp.toLp 2 (fun p ↦ M.realStack p.1 p.2)
    let f : E → EReal := fun u ↦
      ((‖obs.pilotRx - H * obs.pilotTx‖ ^ 2 +
          ‖obs.dataRx.realStack - H.realify * Matrix.of (fun a b ↦ u (a, b))‖ ^ 2 +
          (obs.noiseVar / obs.channelVar) * ‖H‖ ^ 2 : ℝ) : EReal)
    let g : E → EReal := fun _ ↦ 0
    ADMM.admmAugLagrangian f g (ContinuousLinearMap.id ℝ E) (-ContinuousLinearMap.id ℝ E) 0
        ρ (toE X_d) (toE Z_d) (ρ • toE dual) =
      ((jedScaledLagrangian obs ρ X_d Z_d dual H : ℝ) : EReal) := by
  intro E toE f g
  have hnorm : ∀ M : Matrix (Fin K) (Fin T_d) ℂ, ‖toE M‖ ^ 2 = ‖M‖ ^ 2 := fun M ↦ by
    rw [← Matrix.frobenius_norm_sq_realStack M, EuclideanSpace.norm_sq_eq]
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [Real.rpow_two, toE, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
  have hfx : f (toE X_d) =
      ((‖obs.pilotRx - H * obs.pilotTx‖ ^ 2 + ‖obs.dataRx - H * X_d‖ ^ 2 +
          (obs.noiseVar / obs.channelVar) * ‖H‖ ^ 2 : ℝ) : EReal) := by
    have hmat : Matrix.of (fun a b ↦ toE X_d (a, b)) = X_d.realStack := by
      ext a b
      rfl
    have hsub : obs.dataRx.realStack - H.realify * X_d.realStack =
        (obs.dataRx - H * X_d).realStack := by
      rw [Matrix.realStack_sub, Matrix.realStack_mul]
    rw [EReal.coe_eq_coe_iff]
    dsimp only [f]
    rw [hmat, hsub, Matrix.frobenius_norm_sq_realStack]
  have hsubE : ∀ A B : Matrix (Fin K) (Fin T_d) ℂ, toE A - toE B = toE (A - B) := fun A B ↦ by
    simp only [toE, Matrix.realStack_sub]
    rfl
  have hpen : ‖ContinuousLinearMap.id ℝ E (toE X_d) +
      (-ContinuousLinearMap.id ℝ E) (toE Z_d) - 0‖ ^ 2 = ‖X_d - Z_d‖ ^ 2 := by
    simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero, ← sub_eq_add_neg,
      hsubE X_d Z_d, hnorm]
  have hdiff_eq : ContinuousLinearMap.id ℝ E (toE X_d) +
      (-ContinuousLinearMap.id ℝ E) (toE Z_d) - 0 = toE (X_d - Z_d) := by
    simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero, ← sub_eq_add_neg, hsubE X_d Z_d]
  have hinner : inner ℝ (ρ • toE dual)
      (ContinuousLinearMap.id ℝ E (toE X_d) + (-ContinuousLinearMap.id ℝ E) (toE Z_d) - 0) +
      (ρ / 2) * ‖X_d - Z_d‖ ^ 2 =
      -(ρ / 2) * ‖dual‖ ^ 2 + (ρ / 2) * ‖X_d - Z_d + dual‖ ^ 2 := by
    rw [hdiff_eq, real_inner_smul_left]
    have hadd : toE (X_d - Z_d) + toE dual = toE (X_d - Z_d + dual) := by
      simp only [toE, Matrix.realStack_add]
      rfl
    have hid : ‖toE (X_d - Z_d) + toE dual‖ ^ 2 = ‖X_d - Z_d + dual‖ ^ 2 := by
      rw [hadd, hnorm]
    rw [norm_add_sq_real, hnorm (X_d - Z_d), hnorm dual] at hid
    have h2 : inner ℝ (toE (X_d - Z_d)) (toE dual) =
        (‖X_d - Z_d + dual‖ ^ 2 - ‖X_d - Z_d‖ ^ 2 - ‖dual‖ ^ 2) / 2 := by linarith
    rw [real_inner_comm, h2]
    ring
  rw [ADMM.admmAugLagrangian_eq, hfx, hpen, hinner, jedScaledLagrangian_def]
  dsimp only [g]
  rw [add_zero, ← EReal.coe_add]
  congr 1
  ring

/-! ### JED-ADMM definitions -/

/-- Initial state `(H̃^{(0)}, 0, 0, 0)` for JED-ADMM. -/
noncomputable def jedAdmmInit {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d) :
    JedAdmmState N K T_d :=
  ⟨jedAmInit obs, 0, 0, 0⟩

/-- Definitional formula for `jedAdmmInit`. -/
theorem jedAdmmInit_def {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d) :
    jedAdmmInit obs = ⟨jedAmInit obs, 0, 0, 0⟩ := by rfl

/-- JED-ADMM primal symbol update:
`X̃_d^{(l)} = (H̃^{(l-1)ᴴ} H̃^{(l-1)} + (ρ / 2) I_K)⁻¹ *
  (H̃^{(l-1)ᴴ} Y_d + (ρ / 2) (Z̃_d^{(l-1)} - Λ̃^{(l-1)}))`. -/
noncomputable def jedAdmmStep1 {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (ρ : ℝ) (st : JedAdmmState N K T_d) : Matrix (Fin K) (Fin T_d) ℂ :=
  Matrix.frobeniusRidgeSol st.channelEst obs.dataRx (st.auxEst - st.dualEst) (ρ / 2)

/-- Closed-form matrix expression for `jedAdmmStep1`. -/
theorem jedAdmmStep1_def {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (ρ : ℝ) (st : JedAdmmState N K T_d) :
    jedAdmmStep1 obs ρ st =
      (st.channelEstᴴ * st.channelEst +
          ((ρ / 2 : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ))⁻¹ *
        (st.channelEstᴴ * obs.dataRx + ((ρ / 2 : ℝ) : ℂ) • (st.auxEst - st.dualEst)) := by
  rw [jedAdmmStep1, Matrix.frobeniusRidgeSol_def]
  rfl

/-- JED-ADMM box-projection update `Z̃_d^{(l)} = 𝒫_{∞, √β - 1}(X̃_d^{(l)} + Λ̃^{(l-1)})` onto
`𝒞`. -/
noncomputable def jedAdmmStep2 {K T_d : ℕ} (m : ℕ)
    (X_next dual_prev : Matrix (Fin K) (Fin T_d) ℂ) : Matrix (Fin K) (Fin T_d) ℂ :=
  qamProj K T_d m (X_next + dual_prev)

/-- Definitional formula for `jedAdmmStep2`. -/
theorem jedAdmmStep2_def {K T_d : ℕ} (m : ℕ)
    (X_next dual_prev : Matrix (Fin K) (Fin T_d) ℂ) :
    jedAdmmStep2 m X_next dual_prev = qamProj K T_d m (X_next + dual_prev) := by rfl

/-- JED-ADMM scaled dual ascent update `Λ̃^{(l)} = Λ̃^{(l-1)} + (X̃_d^{(l)} - Z̃_d^{(l)})`. -/
def jedAdmmStep3 {K T_d : ℕ}
    (X_next Z_next dual_prev : Matrix (Fin K) (Fin T_d) ℂ) : Matrix (Fin K) (Fin T_d) ℂ :=
  dual_prev + (X_next - Z_next)

/-- Definitional formula for `jedAdmmStep3`. -/
theorem jedAdmmStep3_def {K T_d : ℕ}
    (X_next Z_next dual_prev : Matrix (Fin K) (Fin T_d) ℂ) :
    jedAdmmStep3 X_next Z_next dual_prev = dual_prev + (X_next - Z_next) := by rfl

/-- JED-ADMM MMSE channel update. -/
noncomputable def jedAdmmStep4 {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (X_next : Matrix (Fin K) (Fin T_d) ℂ) : Matrix (Fin N) (Fin K) ℂ :=
  jedAmStep2 obs X_next

/-- Closed-form matrix expression for `jedAdmmStep4`. -/
theorem jedAdmmStep4_def {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (X_next : Matrix (Fin K) (Fin T_d) ℂ) :
    jedAdmmStep4 obs X_next =
      (obs.pilotRx * obs.pilotTxᴴ + obs.dataRx * X_nextᴴ) *
        (obs.pilotTx * obs.pilotTxᴴ + X_next * X_nextᴴ +
          ((obs.noiseVar / obs.channelVar : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ))⁻¹ :=
  jedAmStep2_def obs X_next

/-- Single iteration of JED-ADMM. -/
noncomputable def jedAdmmStep {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (m : ℕ) (ρ : ℝ) (st : JedAdmmState N K T_d) : JedAdmmState N K T_d :=
  let X_next := jedAdmmStep1 obs ρ st
  let Z_next := jedAdmmStep2 m X_next st.dualEst
  let dual_next := jedAdmmStep3 X_next Z_next st.dualEst
  let H_next := jedAdmmStep4 obs X_next
  ⟨H_next, X_next, Z_next, dual_next⟩

/-- Definitional formula for `jedAdmmStep`. -/
theorem jedAdmmStep_def {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (m : ℕ) (ρ : ℝ) (st : JedAdmmState N K T_d) :
    jedAdmmStep obs m ρ st =
      let X_next := jedAdmmStep1 obs ρ st
      let Z_next := jedAdmmStep2 m X_next st.dualEst
      let dual_next := jedAdmmStep3 X_next Z_next st.dualEst
      let H_next := jedAdmmStep4 obs X_next
      ⟨H_next, X_next, Z_next, dual_next⟩ := by rfl

/-- Iteration sequence `l ↦ (H̃^{(l)}, X̃_d^{(l)}, Z̃_d^{(l)}, Λ̃^{(l)})` of JED-ADMM. -/
noncomputable def jedAdmmIterate {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (m : ℕ) (ρ : ℝ) : ℕ → JedAdmmState N K T_d
  | 0 => jedAdmmInit obs
  | l + 1 => jedAdmmStep obs m ρ (jedAdmmIterate obs m ρ l)

@[simp]
theorem jedAdmmIterate_zero {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (m : ℕ) (ρ : ℝ) :
    jedAdmmIterate obs m ρ 0 = jedAdmmInit obs := by rfl

@[simp]
theorem jedAdmmIterate_succ {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (m : ℕ) (ρ : ℝ) (l : ℕ) :
    jedAdmmIterate obs m ρ (l + 1) = jedAdmmStep obs m ρ (jedAdmmIterate obs m ρ l) := by rfl

/-- Final hard-decision JED-ADMM estimator after `L` iterations:
`X̂_d = 𝕊_β(X̃_d^{(L)})`, `Ĥ = H̃^{(L)}`. -/
noncomputable def jedAdmmDetect {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (m : ℕ) (ρ : ℝ) (L : ℕ) : JedAdmmState N K T_d :=
  let st := jedAdmmIterate obs m ρ L
  ⟨st.channelEst, qamHardSlice K T_d m st.dataEst, st.auxEst, st.dualEst⟩

/-- Definitional formula for `jedAdmmDetect`. -/
theorem jedAdmmDetect_def {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (m : ℕ) (ρ : ℝ) (L : ℕ) :
    jedAdmmDetect obs m ρ L =
      let st := jedAdmmIterate obs m ρ L
      ⟨st.channelEst, qamHardSlice K T_d m st.dataEst, st.auxEst, st.dualEst⟩ := by rfl

/-! ### Global optimality of primal/channel updates and dual ascent repair -/

private lemma jedScaledLagrangian_eq_step1_obj {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) (ρ : ℝ) (st : JedAdmmState N K T_d)
    (X_d : Matrix (Fin K) (Fin T_d) ℂ) :
    jedScaledLagrangian obs ρ X_d st.auxEst st.dualEst st.channelEst =
      (‖obs.pilotRx - st.channelEst * obs.pilotTx‖ ^ 2 - (ρ / 2) * ‖st.dualEst‖ ^ 2 +
          (obs.noiseVar / obs.channelVar) * ‖st.channelEst‖ ^ 2) +
        st.channelEst.frobeniusRidgeObj obs.dataRx (st.auxEst - st.dualEst) (ρ / 2) X_d := by
  rw [jedScaledLagrangian_def, Matrix.frobeniusRidgeObj_def,
    norm_sub_rev (st.channelEst * X_d) obs.dataRx]
  have hnorm : ‖X_d - (st.auxEst - st.dualEst)‖ ^ 2 = ‖X_d - st.auxEst + st.dualEst‖ ^ 2 := by
    have hsub : X_d - (st.auxEst - st.dualEst) = X_d - st.auxEst + st.dualEst := by abel
    rw [hsub]
  rw [hnorm]
  ring

/-- **Global optimality of the JED-ADMM primal symbol update.** For `0 < ρ`,
`jedAdmmStep1 obs ρ st` is the unique global minimizer of
`X_d ↦ ℒ_ρ(X_d, Z̃_d^{(l-1)}, Λ̃^{(l-1)}, H̃^{(l-1)})`. -/
theorem isLeast_jedAdmmStep1 {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    {ρ : ℝ} (hρ : 0 < ρ) (st : JedAdmmState N K T_d) :
    IsLeast
      (Set.range fun X_d : Matrix (Fin K) (Fin T_d) ℂ ↦
        jedScaledLagrangian obs ρ X_d st.auxEst st.dualEst st.channelEst)
      (jedScaledLagrangian obs ρ (jedAdmmStep1 obs ρ st) st.auxEst st.dualEst st.channelEst) := by
  have hrho2 : 0 < ρ / 2 := half_pos hρ
  have hleast := Matrix.isLeast_frobeniusRidgeObj st.channelEst obs.dataRx
    (st.auxEst - st.dualEst) hrho2
  refine ⟨⟨jedAdmmStep1 obs ρ st, rfl⟩, ?_⟩
  rintro _ ⟨X_d, rfl⟩
  dsimp only
  rw [jedScaledLagrangian_eq_step1_obj obs ρ st X_d,
    jedScaledLagrangian_eq_step1_obj obs ρ st (jedAdmmStep1 obs ρ st), jedAdmmStep1]
  have hle : st.channelEst.frobeniusRidgeObj obs.dataRx (st.auxEst - st.dualEst) (ρ / 2)
      (st.channelEst.frobeniusRidgeSol obs.dataRx (st.auxEst - st.dualEst) (ρ / 2)) ≤
      st.channelEst.frobeniusRidgeObj obs.dataRx (st.auxEst - st.dualEst) (ρ / 2) X_d :=
    hleast.2 ⟨X_d, rfl⟩
  linarith

/-- Uniqueness of the JED-ADMM primal symbol minimizer: for `0 < ρ`, `X_d` attains the minimum of
`X ↦ ℒ_ρ(X, st.auxEst, st.dualEst, st.channelEst)` if and only if `X_d = jedAdmmStep1 obs ρ st`. -/
theorem jedAdmmStep1_eq_iff {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    {ρ : ℝ} (hρ : 0 < ρ) (st : JedAdmmState N K T_d) (X_d : Matrix (Fin K) (Fin T_d) ℂ) :
    jedScaledLagrangian obs ρ X_d st.auxEst st.dualEst st.channelEst =
        jedScaledLagrangian obs ρ (jedAdmmStep1 obs ρ st) st.auxEst st.dualEst st.channelEst ↔
      X_d = jedAdmmStep1 obs ρ st := by
  have hrho2 : 0 < ρ / 2 := half_pos hρ
  rw [jedScaledLagrangian_eq_step1_obj obs ρ st X_d,
    jedScaledLagrangian_eq_step1_obj obs ρ st (jedAdmmStep1 obs ρ st), add_left_cancel_iff,
    jedAdmmStep1]
  exact Matrix.frobeniusRidgeObj_eq_iff st.channelEst obs.dataRx (st.auxEst - st.dualEst) hrho2 X_d

/-- **Unique global minimization of the JED-ADMM box-projection update.** For `1 ≤ m` and `0 < ρ`,
`Z_d` lies in `qamConvexHull K T_d m` and minimizes `Z ↦ ℒ_ρ(X_next, Z, dual_prev, H_prev)` over
`qamConvexHull K T_d m` if and only if `Z_d = jedAdmmStep2 m X_next dual_prev`. -/
theorem isMinOn_jedAdmmStep2_iff {N K T_t T_d m : ℕ} (hm : 1 ≤ m)
    (obs : UplinkObservation N K T_t T_d) {ρ : ℝ} (hρ : 0 < ρ)
    (X_next dual_prev : Matrix (Fin K) (Fin T_d) ℂ) (H_prev : Matrix (Fin N) (Fin K) ℂ)
    (Z_d : Matrix (Fin K) (Fin T_d) ℂ) :
    (Z_d ∈ qamConvexHull K T_d m ∧
        IsMinOn (fun Z ↦ jedScaledLagrangian obs ρ X_next Z dual_prev H_prev)
          (qamConvexHull K T_d m) Z_d) ↔
      Z_d = jedAdmmStep2 m X_next dual_prev := by
  have hrho2 : 0 < ρ / 2 := half_pos hρ
  have hobj : ∀ Z : Matrix (Fin K) (Fin T_d) ℂ,
      jedScaledLagrangian obs ρ X_next Z dual_prev H_prev =
        (‖obs.pilotRx - H_prev * obs.pilotTx‖ ^ 2 + ‖obs.dataRx - H_prev * X_next‖ ^ 2 -
            (ρ / 2) * ‖dual_prev‖ ^ 2 + (obs.noiseVar / obs.channelVar) * ‖H_prev‖ ^ 2) +
          (ρ / 2) * ‖Z - (X_next + dual_prev)‖ ^ 2 := by
    intro Z
    rw [jedScaledLagrangian_def]
    have hnorm : ‖Z - (X_next + dual_prev)‖ ^ 2 = ‖X_next - Z + dual_prev‖ ^ 2 := by
      rw [← norm_neg]
      have hneg : -(Z - (X_next + dual_prev)) = X_next - Z + dual_prev := by abel
      rw [hneg]
    rw [hnorm]
    ring
  rw [jedAdmmStep2_def, ← isMinOn_frobenius_qamProj_iff K T_d hm (X_next + dual_prev) Z_d]
  refine and_congr_right fun _ ↦ ⟨fun hmin Z hZ ↦ ?_, fun hmin Z hZ ↦ ?_⟩
  · have hle : jedScaledLagrangian obs ρ X_next Z_d dual_prev H_prev ≤
        jedScaledLagrangian obs ρ X_next Z dual_prev H_prev := hmin hZ
    rw [hobj Z_d, hobj Z] at hle
    have hmul : (ρ / 2) * ‖Z_d - (X_next + dual_prev)‖ ^ 2 ≤
        (ρ / 2) * ‖Z - (X_next + dual_prev)‖ ^ 2 := by linarith
    exact le_of_mul_le_mul_left hmul hrho2
  · change jedScaledLagrangian obs ρ X_next Z_d dual_prev H_prev ≤
      jedScaledLagrangian obs ρ X_next Z dual_prev H_prev
    rw [hobj Z_d, hobj Z]
    have hmul : (ρ / 2) * ‖Z_d - (X_next + dual_prev)‖ ^ 2 ≤
        (ρ / 2) * ‖Z - (X_next + dual_prev)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (hmin hZ) hrho2.le
    linarith

/-- **Global optimality of the JED-ADMM channel update.** For `0 < obs.channelVar` and
`0 < obs.noiseVar`, `jedAdmmStep4 obs X_next` is the unique global minimizer of
`H ↦ ℒ_ρ(X_next, Z_next, dual_next, H)`. -/
theorem isLeast_jedAdmmStep4 {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (hcv : 0 < obs.channelVar) (hnv : 0 < obs.noiseVar) (ρ : ℝ)
    (X_next Z_next dual_next : Matrix (Fin K) (Fin T_d) ℂ) :
    IsLeast
      (Set.range fun H : Matrix (Fin N) (Fin K) ℂ ↦
        jedScaledLagrangian obs ρ X_next Z_next dual_next H)
      (jedScaledLagrangian obs ρ X_next Z_next dual_next (jedAdmmStep4 obs X_next)) := by
  have hleast := isLeast_jedAmStep2 obs hcv hnv X_next
  have hobj : ∀ H : Matrix (Fin N) (Fin K) ℂ,
      jedScaledLagrangian obs ρ X_next Z_next dual_next H =
        jedObjective obs H X_next +
          (-(ρ / 2) * ‖dual_next‖ ^ 2 + (ρ / 2) * ‖X_next - Z_next + dual_next‖ ^ 2) := by
    intro H
    rw [jedScaledLagrangian_def, jedObjective_def]
    ring
  refine ⟨⟨jedAdmmStep4 obs X_next, rfl⟩, ?_⟩
  rintro _ ⟨H, rfl⟩
  dsimp only
  rw [hobj H, hobj (jedAdmmStep4 obs X_next), jedAdmmStep4]
  have hle : jedObjective obs (jedAmStep2 obs X_next) X_next ≤ jedObjective obs H X_next :=
    hleast.2 ⟨H, rfl⟩
  linarith

/-- **Unboundedness theorem for dual minimization of `jedScaledLagrangian`.** For `0 < ρ`, whenever
`X_next ≠ Z_next`, the map `dual ↦ ℒ_ρ(X_next, Z_next, dual, H_prev)` is unbounded below on
`Matrix (Fin K) (Fin T_d) ℂ` and attains no global minimum. -/
theorem jedScaledLagrangian_dual_unbounded {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) {ρ : ℝ} (hρ : 0 < ρ)
    {X_next Z_next : Matrix (Fin K) (Fin T_d) ℂ} (hne : X_next ≠ Z_next)
    (H_prev : Matrix (Fin N) (Fin K) ℂ) :
    ¬ ∃ m : ℝ, IsLeast
      (Set.range fun dual : Matrix (Fin K) (Fin T_d) ℂ ↦
        jedScaledLagrangian obs ρ X_next Z_next dual H_prev) m := by
  rintro ⟨m, _, hm_le⟩
  set D : Matrix (Fin K) (Fin T_d) ℂ := X_next - Z_next
  have hD_ne : ‖D‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hD_pos : 0 < ‖D‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  set C : ℝ := ‖obs.pilotRx - H_prev * obs.pilotTx‖ ^ 2 + ‖obs.dataRx - H_prev * X_next‖ ^ 2 +
    (obs.noiseVar / obs.channelVar) * ‖H_prev‖ ^ 2 + (ρ / 2) * ‖D‖ ^ 2
  set t : ℝ := (|m| + |C| + 1) / (ρ * ‖D‖ ^ 2)
  have ht_pos : 0 < t := div_pos (by positivity) (mul_pos hρ hD_pos)
  let dual : Matrix (Fin K) (Fin T_d) ℂ := ((-t : ℝ) : ℂ) • D
  have hle : m ≤ jedScaledLagrangian obs ρ X_next Z_next dual H_prev := hm_le ⟨dual, rfl⟩
  have hval : jedScaledLagrangian obs ρ X_next Z_next dual H_prev = C - (|m| + |C| + 1) := by
    rw [jedScaledLagrangian_def]
    have hnorm1 : ‖dual‖ ^ 2 = t ^ 2 * ‖D‖ ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonpos (neg_nonpos.mpr ht_pos.le), neg_neg,
        mul_pow]
    have hadd : X_next - Z_next + dual = (((1 - t : ℝ) : ℂ)) • D := by
      have h1 : X_next - Z_next = (1 : ℂ) • D := (one_smul ℂ D).symm
      rw [h1, ← add_smul]
      congr 1
      push_cast
      ring
    have hnorm2 : ‖X_next - Z_next + dual‖ ^ 2 = (1 - t) ^ 2 * ‖D‖ ^ 2 := by
      rw [hadd, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have ht_eq : ρ * t * ‖D‖ ^ 2 = |m| + |C| + 1 := by
      dsimp only [t]
      field_simp [hρ.ne', hD_ne]
    rw [hnorm1, hnorm2]
    dsimp only [C, D]
    nlinarith
  rw [hval] at hle
  have hm_neg : -|m| ≤ m := neg_abs_le m
  have hC_pos : C ≤ |C| := le_abs_self C
  linarith

/-- **Repaired dual update characterization via proximal dual ascent.** For `0 < ρ`,
`jedAdmmStep3 X_next Z_next dual_prev = dual_prev + (X_next - Z_next)` is the unique global
maximizer of the proximal dual objective
`dual ↦ jedUnscaledLagrangian obs ρ X_next Z_next ((ρ : ℂ) • dual) H_prev -
  (ρ / 2) * ‖dual - dual_prev‖ ^ 2`. -/
theorem isMax_jedAdmmStep3_proxDual {N K T_t T_d : ℕ}
    (obs : UplinkObservation N K T_t T_d) {ρ : ℝ} (hρ : 0 < ρ)
    (X_next Z_next dual_prev : Matrix (Fin K) (Fin T_d) ℂ)
    (H_prev : Matrix (Fin N) (Fin K) ℂ) :
    let proxDual : Matrix (Fin K) (Fin T_d) ℂ → ℝ := fun dual ↦
      jedUnscaledLagrangian obs ρ X_next Z_next ((ρ : ℂ) • dual) H_prev -
        (ρ / 2) * ‖dual - dual_prev‖ ^ 2
    let dual_star := jedAdmmStep3 X_next Z_next dual_prev
    IsGreatest (Set.range proxDual) (proxDual dual_star) ∧
      ∀ dual, proxDual dual = proxDual dual_star ↔ dual = dual_star := by
  intro proxDual dual_star
  set D : Matrix (Fin K) (Fin T_d) ℂ := X_next - Z_next
  set A : ℝ := ‖obs.pilotRx - H_prev * obs.pilotTx‖ ^ 2 + ‖obs.dataRx - H_prev * X_next‖ ^ 2 +
    (obs.noiseVar / obs.channelVar) * ‖H_prev‖ ^ 2
  have hid : ∀ dual : Matrix (Fin K) (Fin T_d) ℂ,
      proxDual dual_star - proxDual dual = (ρ / 2) * ‖dual - dual_star‖ ^ 2 := by
    intro dual
    have hL : ∀ M : Matrix (Fin K) (Fin T_d) ℂ,
        jedScaledLagrangian obs ρ X_next Z_next M H_prev =
          A + (-(ρ / 2) * ‖M‖ ^ 2 + (ρ / 2) * ‖D + M‖ ^ 2) := fun M ↦ by
      rw [jedScaledLagrangian_def]
      have hDM : X_next - Z_next + M = D + M := rfl
      rw [hDM]
      dsimp only [A]
      ring
    have hinner1 : ∀ M : Matrix (Fin K) (Fin T_d) ℂ,
        -(ρ / 2) * ‖M‖ ^ 2 + (ρ / 2) * ‖D + M‖ ^ 2 =
          (ρ / 2) * ‖D‖ ^ 2 + ρ * (inner ℂ M D).re := fun M ↦ by
      rw [norm_add_sq (𝕜 := ℂ), ← inner_conj_symm M D, RCLike.re_eq_complex_re, Complex.conj_re]
      ring
    have hinner2 : ‖dual - dual_prev‖ ^ 2 - ‖dual_star - dual_prev‖ ^ 2 =
        ‖dual - dual_star‖ ^ 2 + 2 * (inner ℂ (dual - dual_star) D).re := by
      have hsplit : dual - dual_prev = (dual - dual_star) + D := by
        dsimp only [dual_star, D]
        rw [jedAdmmStep3_def]
        abel
      have hstar : dual_star - dual_prev = D := by
        dsimp only [dual_star, D]
        rw [jedAdmmStep3_def]
        abel
      rw [hsplit, hstar, norm_add_sq (𝕜 := ℂ), RCLike.re_eq_complex_re]
      ring
    have hlin : (inner ℂ dual_star D).re - (inner ℂ dual D).re =
        -(inner ℂ (dual - dual_star) D).re := by
      rw [inner_sub_left, Complex.sub_re]
      ring
    dsimp only [proxDual]
    rw [jedUnscaledLagrangian_eq_scaled, jedUnscaledLagrangian_eq_scaled, hL dual_star, hL dual,
      hinner1 dual_star, hinner1 dual]
    calc (A + ((ρ / 2) * ‖D‖ ^ 2 + ρ * (inner ℂ dual_star D).re) -
            (ρ / 2) * ‖dual_star - dual_prev‖ ^ 2) -
          (A + ((ρ / 2) * ‖D‖ ^ 2 + ρ * (inner ℂ dual D).re) -
            (ρ / 2) * ‖dual - dual_prev‖ ^ 2)
        = ρ * ((inner ℂ dual_star D).re - (inner ℂ dual D).re) +
            (ρ / 2) * (‖dual - dual_prev‖ ^ 2 - ‖dual_star - dual_prev‖ ^ 2) := by ring
      _ = ρ * -(inner ℂ (dual - dual_star) D).re +
            (ρ / 2) * (‖dual - dual_star‖ ^ 2 + 2 * (inner ℂ (dual - dual_star) D).re) := by
          rw [hlin, hinner2]
      _ = (ρ / 2) * ‖dual - dual_star‖ ^ 2 := by ring
  refine ⟨⟨⟨dual_star, rfl⟩, ?_⟩, fun dual ↦ ?_⟩
  · rintro _ ⟨dual, rfl⟩
    have hsub := hid dual
    have hnn : 0 ≤ (ρ / 2) * ‖dual - dual_star‖ ^ 2 := by positivity
    linarith
  · refine ⟨fun heq ↦ ?_, fun h ↦ congrArg proxDual h⟩
    have hsub := hid dual
    rw [heq, sub_self] at hsub
    have hzero : ‖dual - dual_star‖ ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

/-- For `1 ≤ m`, the final JED-ADMM hard-decision estimate `(jedAdmmDetect obs m ρ L).dataEst`
lies in the discrete constellation set `qamMatrixSet K T_d m`. -/
theorem jedAdmmDetect_mem {N K T_t T_d m : ℕ} (hm : 1 ≤ m)
    (obs : UplinkObservation N K T_t T_d) (ρ : ℝ) (L : ℕ) :
    (jedAdmmDetect obs m ρ L).dataEst ∈ qamMatrixSet K T_d m := by
  rw [jedAdmmDetect_def]
  exact qamHardSlice_mem K T_d hm (jedAdmmIterate obs m ρ L).dataEst

/-! ### Computational complexity -/

/-- Initialization FLOPS count `N * K * T_t + K^2 * T_t + K^2 * N + K^3` for `H̃^{(0)}`. -/
def jedInitFlops (N K T_t : ℕ) : ℕ :=
  N * K * T_t + K ^ 2 * T_t + K ^ 2 * N + K ^ 3

/-- Definitional formula for `jedInitFlops`. -/
theorem jedInitFlops_def (N K T_t : ℕ) :
    jedInitFlops N K T_t = N * K * T_t + K ^ 2 * T_t + K ^ 2 * N + K ^ 3 := by rfl

/-- Printed `L`-iteration total FLOPS formula for JED-ADMM:
`(3 * K^2 * N + K^2 * (2 * T_d + 2 * T_t) + N * K * (2 * T_d + 2 * T_t) + 2 * K^3) * L`. -/
def jedAdmmIterFlopsPaperTotal (N K T_t T_d L : ℕ) : ℕ :=
  (3 * K ^ 2 * N + K ^ 2 * (2 * T_d + 2 * T_t) + N * K * (2 * T_d + 2 * T_t) + 2 * K ^ 3) * L

/-- Definitional formula for `jedAdmmIterFlopsPaperTotal`. -/
theorem jedAdmmIterFlopsPaperTotal_def (N K T_t T_d L : ℕ) :
    jedAdmmIterFlopsPaperTotal N K T_t T_d L =
      (3 * K ^ 2 * N + K ^ 2 * (2 * T_d + 2 * T_t) + N * K * (2 * T_d + 2 * T_t) + 2 * K ^ 3) *
        L := by rfl

/-- Printed `L`-iteration total FLOPS formula for JED-AM:
`(3 * K^2 * N + K^2 * (2 * T_d + 2 * T_t) + N * K * (T_d + 2 * T_t) + 2 * K^3) * L`. -/
def jedAmIterFlopsPaperTotal (N K T_t T_d L : ℕ) : ℕ :=
  (3 * K ^ 2 * N + K ^ 2 * (2 * T_d + 2 * T_t) + N * K * (T_d + 2 * T_t) + 2 * K ^ 3) * L

/-- Definitional formula for `jedAmIterFlopsPaperTotal`. -/
theorem jedAmIterFlopsPaperTotal_def (N K T_t T_d L : ℕ) :
    jedAmIterFlopsPaperTotal N K T_t T_d L =
      (3 * K ^ 2 * N + K ^ 2 * (2 * T_d + 2 * T_t) + N * K * (T_d + 2 * T_t) + 2 * K ^ 3) *
        L := by rfl

/-- In the printed total FLOPS formulas, JED-ADMM exceeds JED-AM by `N * K * T_d` FLOPS per
iteration. -/
theorem jedAdmmIterFlopsPaperTotal_sub_jedAm (N K T_t T_d L : ℕ) :
    jedAdmmIterFlopsPaperTotal N K T_t T_d L =
      jedAmIterFlopsPaperTotal N K T_t T_d L + N * K * T_d * L := by
  rw [jedAdmmIterFlopsPaperTotal_def, jedAmIterFlopsPaperTotal_def]
  ring

/-- Evaluation of the printed `L`-iteration total FLOPS formulas on the `16 × 16` benchmark
(`561152` vs `430080` per iteration, and `5611520` vs `21504000` for `L = 10` vs `L = 50`). -/
theorem jedFlops_example_16 :
    jedAdmmIterFlopsPaperTotal 16 16 16 512 1 = 561152 ∧
      jedAmIterFlopsPaperTotal 16 16 16 512 1 = 430080 ∧
      jedAdmmIterFlopsPaperTotal 16 16 16 512 10 = 5611520 ∧
      jedAmIterFlopsPaperTotal 16 16 16 512 50 = 21504000 := by
  simp only [jedAdmmIterFlopsPaperTotal_def, jedAmIterFlopsPaperTotal_def]
  norm_num

/-- **Witnesses for FLOPS count arithmetic discrepancies.**
1. The printed channel-update cell `N * K * (T_t + T_d) + K^2 * (T_t + T_d) + K^2 * N` omits the
   `K^3` matrix inversion cost;
2. On `(64, 80, 80, 512, 1)`, the sum of the printed per-step JED-ADMM cells (`14131200`) differs
   from the printed 1-iteration total (`15892480`), which also differs from `14315520`;
3. On `(16, 16, 16, 512, 1)`, the printed totals equal `561152 = 557056 + 16^3` and
   `430080 = 425984 + 16^3`, differing from `557056` and `425984` by `16^3 = 4096`. -/
theorem jedTableII_errata_witness :
    let step1 := 80 ^ 2 * 64 + 80 ^ 3 + 80 * 64 * 512 + 80 ^ 2 * 512
    let step2 := 2 * 80 * 512
    let step4Printed := 64 * 80 * (80 + 512) + 80 ^ 2 * (80 + 512) + 80 ^ 2 * 64
    step4Printed + 80 ^ 3 ≠ step4Printed ∧
      step1 + step2 + step4Printed ≠ jedAdmmIterFlopsPaperTotal 64 80 80 512 1 ∧
      jedAdmmIterFlopsPaperTotal 64 80 80 512 1 = 15892480 ∧
      jedAdmmIterFlopsPaperTotal 16 16 16 512 1 = 557056 + 16 ^ 3 ∧
      jedAmIterFlopsPaperTotal 16 16 16 512 1 = 425984 + 16 ^ 3 := by
  simp only [jedAdmmIterFlopsPaperTotal_def, jedAmIterFlopsPaperTotal_def]
  norm_num

end Papers.arxiv_2308_08917
