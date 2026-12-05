module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningshan Wang, Reza Hamrah, Amit K. Sanyal,
   Mark N. Glauser, "Geometric Active Disturbance Rejection Control of Rotorcraft on $SE(3)$
   with Fast Finite-Time Stability", arXiv:2306.08090, https://arxiv.org/abs/2306.08090v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08090.TranslationalESO

/-!
# Translational Fast Finite-Time Stable Position-Tracking ADRC (Section VI-A, Theorem 4)

Under standard Lean axioms, this module formalizes the translational FFTS-ADRC scheme from
Section VI-A (Proposition 3, Theorem 4, and thrust axis $r_{3d} = \varphi / \|\varphi\|$) of
Wang, Hamrah, Sanyal, and Glauser (`arXiv:2306.08090v1`), together with the closed-loop
counterexample and sharp $L_T$-weighted Lyapunov repair for anisotropic $L_T \succ 0$.

## Main declarations

* `Papers.arxiv_2306_08090.transTrackPsi`, `Papers.arxiv_2306_08090.transControlForce`,
  `Papers.arxiv_2306_08090.desiredThrustAxis`,
  `Papers.arxiv_2306_08090.IsTranslationalAdrcGains`:
  Proposition 3 position-tracking ADRC law, thrust-axis extraction, and gain constraints.
* `Papers.arxiv_2306_08090.translational_adrc_error_dynamics`,
  `Papers.arxiv_2306_08090.transAdrcLyapunov`,
  `Papers.arxiv_2306_08090.translational_adrc_ffts`,
  `Papers.arxiv_2306_08090.translational_adrc_closed_loop_ffts`,
  `Papers.arxiv_2306_08090.translational_adrc_ffts_isotropic`:
  Theorem 4 error dynamics, general-$L_T$ FFTS proof, and isotropic $L_T = I_3$ specialization.
* `Papers.arxiv_2306_08090.counterexample_anisotropic_LT_lyapunov_ineq`,
  `Papers.arxiv_2306_08090.benchmark_translational_adrc_nonvacuous`:
  anisotropic-$L_T$ counterexample and joint `benchmarkRotorcraftParams` non-vacuity witness.

## Source correspondence and errata

* `IEEE_TCST_FFTSESO.tex`, Section VI-A (lines 907–1015).
* In `arXiv:2306.08090v1` Section VI-A, `\eqref{eqn:Translational ADRC Lyapunov Function}` (line
  961) omits $L_T$ on $\frac{1}{2} k_{TP} \tilde{b}^\top \tilde{b}$ while line 970 replaces
  $-k_{TP} \psi_T^\top L_T \tilde{b}$ by $-k_{TP} \psi_T^\top \tilde{b}$. For anisotropic diagonal
  $L_T \succ 0$, $\dot{V}_T^{\mathrm{paper}}$ can be strictly positive
  (`counterexample_anisotropic_LT_lyapunov_ineq`); `transAdrcLyapunov` repairs Theorem 4 for all
  symmetric $L_T \succ 0$ and reduces identically to eqs. (66)–(68) when $L_T = I_3$.
-/

public section

open Set Filter Topology Real Matrix
open scoped Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2306_08090

/-! ### 1. Proposition 3: Position-Tracking ADRC Law, Thrust Axis, and Gain Constraints -/

/-- Translational tracking sliding variable $\psi_T$ (`\eqref{eqn:psiT}`). -/
noncomputable def transTrackPsi (p κ_T : ℝ) (bTilde vTilde : Fin 3 → ℝ) : Fin 3 → ℝ :=
  transEsoPsi p κ_T bTilde vTilde

theorem transTrackPsi_def (p κ_T : ℝ) (bTilde vTilde : Fin 3 → ℝ) :
    transTrackPsi p κ_T bTilde vTilde = transEsoPsi p κ_T bTilde vTilde := by rfl

theorem transTrackPsi_zero (p κ_T : ℝ) : transTrackPsi p κ_T 0 0 = 0 := by
  simp [transTrackPsi_def]

@[simp] theorem transTrackPsi_zero_left (p κ_T : ℝ) (vTilde : Fin 3 → ℝ) :
    transTrackPsi p κ_T 0 vTilde = vTilde := by simp [transTrackPsi_def]

theorem continuous_transTrackPsi {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2) (κ_T : ℝ) :
    Continuous (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => transTrackPsi p κ_T z.1 z.2) := by
  simpa [transTrackPsi_def] using continuous_transEsoPsi hp₀ hp₂ κ_T

/-- Desired translational control force $\varphi = f R \mathbf{e}_3 \in \mathbb{R}^3$ from
Proposition 3 (`\eqref{eqn:Translation Tracking}`). -/
noncomputable def transControlForce (P : RotorcraftParams) (p k_TD k_TP κ_T : ℝ)
    (L_T : Matrix (Fin 3) (Fin 3) ℝ) (bTilde vTilde v_d' φHat_D : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let ψ_T := transTrackPsi p κ_T bTilde vTilde
  (P.mass * P.gravity) • e3Vec +
    k_TD • (L_T *ᵥ (ψ_T + (dotProduct ψ_T ψ_T) ^ ((1 - p) / p) • ψ_T)) + k_TP • (L_T *ᵥ bTilde) +
    (P.mass * κ_T) • (vTilde + (dotProduct bTilde bTilde) ^ ((1 - p) / p) •
      (reflectionPerturbMatrix bTilde ((p - 1) / p) *ᵥ vTilde)) - P.mass • v_d' + φHat_D

theorem transControlForce_def (P : RotorcraftParams) (p k_TD k_TP κ_T : ℝ)
    (L_T : Matrix (Fin 3) (Fin 3) ℝ) (bTilde vTilde v_d' φHat_D : Fin 3 → ℝ) :
    transControlForce P p k_TD k_TP κ_T L_T bTilde vTilde v_d' φHat_D =
      let ψ_T := transTrackPsi p κ_T bTilde vTilde
      (P.mass * P.gravity) • e3Vec +
        k_TD • (L_T *ᵥ (ψ_T + (dotProduct ψ_T ψ_T) ^ ((1 - p) / p) • ψ_T)) +
        k_TP • (L_T *ᵥ bTilde) + (P.mass * κ_T) • (vTilde +
          (dotProduct bTilde bTilde) ^ ((1 - p) / p) •
            (reflectionPerturbMatrix bTilde ((p - 1) / p) *ᵥ vTilde)) -
        P.mass • v_d' + φHat_D := by rfl

/-- Desired unit thrust-direction vector $r_{3d} := \varphi / \|\varphi\|$ (line 1014). -/
noncomputable def desiredThrustAxis (φ : Fin 3 → ℝ) : Fin 3 → ℝ := (euclidNorm φ)⁻¹ • φ

theorem desiredThrustAxis_def (φ : Fin 3 → ℝ) :
    desiredThrustAxis φ = (euclidNorm φ)⁻¹ • φ := by rfl

@[simp] theorem desiredThrustAxis_zero : desiredThrustAxis 0 = 0 := by
  simp [desiredThrustAxis_def]

/-- Unit-norm property `euclidNorm (desiredThrustAxis φ) = 1` whenever `φ ≠ 0`. -/
theorem desiredThrustAxis_unit {φ : Fin 3 → ℝ} (hφ : φ ≠ 0) :
    euclidNorm (desiredThrustAxis φ) = 1 := by
  have hpos := euclidNorm_pos_of_ne_zero hφ
  rw [desiredThrustAxis_def, euclidNorm_smul, abs_of_pos (inv_pos.2 hpos),
    inv_mul_cancel₀ hpos.ne']

/-- Exact force decomposition `euclidNorm φ • desiredThrustAxis φ = φ` for all `φ : ℝ³`. -/
theorem smul_desiredThrustAxis (φ : Fin 3 → ℝ) : euclidNorm φ • desiredThrustAxis φ = φ := by
  by_cases hφ : φ = 0; · subst hφ; simp
  rw [desiredThrustAxis_def, smul_smul, mul_inv_cancel₀ (euclidNorm_pos_of_ne_zero hφ).ne',
    one_smul]

/-- Joint ESO + position-tracking ADRC gain constraints of Propositions 1 and 3. -/
structure IsTranslationalAdrcGains (P : RotorcraftParams) (p k_t1 k_t2 k_t3 κ_t k_TD k_TP κ_T : ℝ)
    (Q_t : Matrix (Fin 2) (Fin 2) ℝ) (L_T : Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  mass_pos : 0 < P.mass
  esoGains : IsTranslationalEsoGains p k_t1 k_t2 k_t3 κ_t Q_t
  k_TD_pos : 0 < k_TD
  k_TP_pos : 0 < k_TP
  κ_T_pos : 0 < κ_T
  posDef_LT : L_T.PosDef
  damping_constraint : 0 < k_TD * posDef_LT.isHermitian.minEigenvalue - 1 / 2
  eso_coupling_constraint :
    0 < transEsoGamma1 k_t3 κ_t esoGains.posDef_Pt.isHermitian esoGains.posDef_Qt.isHermitian -
      P.mass ^ 2 / (2 * esoGains.posDef_Pt.isHermitian.minEigenvalue)

/-! ### 2. Closed-Loop Translational Tracking Error Dynamics and Lyapunov Candidates -/

/-- **Theorem 4, Part 1 (`\eqref{eqn:Translational Tracking Error Dynamics}`)**: closed-loop
translational tracking error dynamics under `transControlForce`. -/
theorem translational_adrc_error_dynamics {P : RotorcraftParams} {p k_TD k_TP κ_T : ℝ}
    {L_T : Matrix (Fin 3) (Fin 3) ℝ} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {b v b_d v_d : ℝ → Fin 3 → ℝ} {f : ℝ → ℝ} {φ_D φHat_D : ℝ → Fin 3 → ℝ}
    {v' v_d' : Fin 3 → ℝ} {t : ℝ} (hb : HasDerivAt b (v t) t) (hb_d : HasDerivAt b_d (v_d t) t)
    (hv : HasDerivAt v v' t) (hv_d : HasDerivAt v_d v_d' t)
    (hdyn : P.mass • v' = (P.mass * P.gravity) • e3Vec - f t • (R t *ᵥ e3Vec) + φ_D t)
    (hctrl : f t • (R t *ᵥ e3Vec) = transControlForce P p k_TD k_TP κ_T L_T
      (posTrackingErrInertial (b_d t) (b t)) (velTrackingErr (v_d t) (v t)) v_d' (φHat_D t)) :
    let bTilde := posTrackingErrInertial (b_d t) (b t)
    let vTilde := velTrackingErr (v_d t) (v t)
    let ψ_T := transTrackPsi p κ_T bTilde vTilde
    HasDerivAt (fun s => posTrackingErrInertial (b_d s) (b s)) vTilde t ∧
      HasDerivAt (fun s => velTrackingErr (v_d s) (v s)) (v' - v_d') t ∧
      P.mass • (v' - v_d') = forceDistEsoErr (φ_D t) (φHat_D t) -
        k_TD • (L_T *ᵥ (ψ_T + (dotProduct ψ_T ψ_T) ^ ((1 - p) / p) • ψ_T)) -
        k_TP • (L_T *ᵥ bTilde) - (P.mass * κ_T) • (vTilde +
          (dotProduct bTilde bTilde) ^ ((1 - p) / p) •
            (reflectionPerturbMatrix bTilde ((p - 1) / p) *ᵥ vTilde)) := by
  dsimp only; obtain ⟨h1, h2, h3⟩ := translational_tracking_error_dynamics hb hb_d hv hv_d hdyn
  refine ⟨h1, h2, ?_⟩
  rw [h3, hctrl, transControlForce_def, forceDistEsoErr_def]; dsimp only; abel

/-- Trajectory-level right-derivative predicate for
`\eqref{eqn:Translational Tracking Error Dynamics}`. -/
def HasTranslationalAdrcErrorDerivWithinAt (mass p k_TD k_TP κ_T : ℝ)
    (L_T : Matrix (Fin 3) (Fin 3) ℝ) (bTilde vTilde e_φ : ℝ → Fin 3 → ℝ)
    (s : Set ℝ) (t : ℝ) : Prop :=
  let ψ_T := transTrackPsi p κ_T (bTilde t) (vTilde t)
  HasDerivWithinAt bTilde (vTilde t) s t ∧
    HasDerivWithinAt vTilde
      (mass⁻¹ • (e_φ t - k_TD • (L_T *ᵥ (ψ_T + (dotProduct ψ_T ψ_T) ^ ((1 - p) / p) • ψ_T)) -
        k_TP • (L_T *ᵥ bTilde t) - (mass * κ_T) • (vTilde t +
          (dotProduct (bTilde t) (bTilde t)) ^ ((1 - p) / p) •
            (reflectionPerturbMatrix (bTilde t) ((p - 1) / p) *ᵥ vTilde t)))) s t

theorem hasTranslationalAdrcErrorDerivWithinAt_iff {mass p k_TD k_TP κ_T : ℝ}
    {L_T : Matrix (Fin 3) (Fin 3) ℝ} {bTilde vTilde e_φ : ℝ → Fin 3 → ℝ} {s : Set ℝ} {t : ℝ} :
    HasTranslationalAdrcErrorDerivWithinAt mass p k_TD k_TP κ_T L_T bTilde vTilde e_φ s t ↔
      let ψ_T := transTrackPsi p κ_T (bTilde t) (vTilde t)
      HasDerivWithinAt bTilde (vTilde t) s t ∧
        HasDerivWithinAt vTilde
          (mass⁻¹ • (e_φ t - k_TD • (L_T *ᵥ (ψ_T + (dotProduct ψ_T ψ_T) ^ ((1 - p) / p) • ψ_T)) -
            k_TP • (L_T *ᵥ bTilde t) - (mass * κ_T) • (vTilde t +
              (dotProduct (bTilde t) (bTilde t)) ^ ((1 - p) / p) •
                (reflectionPerturbMatrix (bTilde t) ((p - 1) / p) *ᵥ vTilde t)))) s t := by rfl

theorem hasTranslationalAdrcErrorDerivWithinAt_of_plant {P : RotorcraftParams} (hm : 0 < P.mass)
    {p k_TD k_TP κ_T : ℝ} {L_T : Matrix (Fin 3) (Fin 3) ℝ} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {b v b_d v_d : ℝ → Fin 3 → ℝ} {f : ℝ → ℝ} {φ_D φHat_D : ℝ → Fin 3 → ℝ}
    {v' v_d' : Fin 3 → ℝ} {s : Set ℝ} {t : ℝ} (hb : HasDerivAt b (v t) t)
    (hb_d : HasDerivAt b_d (v_d t) t) (hv : HasDerivAt v v' t) (hv_d : HasDerivAt v_d v_d' t)
    (hdyn : P.mass • v' = (P.mass * P.gravity) • e3Vec - f t • (R t *ᵥ e3Vec) + φ_D t)
    (hctrl : f t • (R t *ᵥ e3Vec) = transControlForce P p k_TD k_TP κ_T L_T
      (posTrackingErrInertial (b_d t) (b t)) (velTrackingErr (v_d t) (v t)) v_d' (φHat_D t)) :
    HasTranslationalAdrcErrorDerivWithinAt P.mass p k_TD k_TP κ_T L_T
      (fun τ => posTrackingErrInertial (b_d τ) (b τ)) (fun τ => velTrackingErr (v_d τ) (v τ))
      (fun τ => forceDistEsoErr (φ_D τ) (φHat_D τ)) s t := by
  obtain ⟨hd_b, hd_v, hmv⟩ := translational_adrc_error_dynamics hb hb_d hv hv_d hdyn hctrl
  refine ⟨hd_b.hasDerivWithinAt, hd_v.hasDerivWithinAt.congr_deriv ?_⟩
  have hinv := congrArg (fun w : Fin 3 → ℝ => P.mass⁻¹ • w) hmv
  rwa [inv_smul_smul₀ hm.ne'] at hinv

/-- **Simplified `ψ_T` derivative (`\eqref{eqn:Translational Tracking Error Dynamics 1}`)**: away
from `bTilde t = 0`, $m \dot{\psi}_T = e_\varphi - k_{TD} L_T \bigl(\psi_T +
(\psi_T^\top \psi_T)^{\frac{1-p}{p}} \psi_T\bigr) - k_{TP} L_T \tilde{b}$. -/
theorem hasDerivWithinAt_transTrackPsi_of_ne_zero {mass p k_TD k_TP κ_T : ℝ} (hm : 0 < mass)
    {L_T : Matrix (Fin 3) (Fin 3) ℝ} {bTilde vTilde e_φ : ℝ → Fin 3 → ℝ} {s : Set ℝ} {t : ℝ}
    (htrk : HasTranslationalAdrcErrorDerivWithinAt mass p k_TD k_TP κ_T L_T bTilde vTilde e_φ s t)
    (hb_ne : bTilde t ≠ 0) :
    let ψ_T := transTrackPsi p κ_T (bTilde t) (vTilde t)
    HasDerivWithinAt (fun τ => transTrackPsi p κ_T (bTilde τ) (vTilde τ))
      (mass⁻¹ • (e_φ t - k_TD • (L_T *ᵥ (ψ_T + (dotProduct ψ_T ψ_T) ^ ((1 - p) / p) • ψ_T)) -
        k_TP • (L_T *ᵥ bTilde t))) s t := by
  intro ψ_T; rcases htrk with ⟨hd_b, hd_v⟩
  have hd_pow := hasDerivWithinAt_dotProduct_rpow_neg_smul ((p - 1) / p) hd_b hb_ne
  rw [show -((p - 1) / p) = (1 - p) / p by ring] at hd_pow
  refine ((hd_v.add ((hd_b.add hd_pow).const_smul κ_T)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ => by simp [transTrackPsi_def, transEsoPsi_def])
    (by simp [transTrackPsi_def, transEsoPsi_def])).congr_deriv ?_
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hm.ne']; ring

/-- Paper's unweighted ADRC Lyapunov function (`\eqref{eqn:Translational ADRC Lyapunov Function}`,
line 961): $V_T^{\mathrm{paper}} = V_t + \frac{1}{2} m \psi_T^\top \psi_T +
\frac{1}{2} k_{TP} \tilde{b}^\top \tilde{b}$. -/
noncomputable def transAdrcPaperLyapunov (p k_t3 κ_t κ_T k_TP mass : ℝ)
    (P_t : Matrix (Fin 2) (Fin 2) ℝ) (bTilde vTilde e_b e_v e_φ : Fin 3 → ℝ) : ℝ :=
  transEsoLyapunov p k_t3 κ_t mass P_t e_b e_v e_φ +
    (1 / 2) * mass * dotProduct (transTrackPsi p κ_T bTilde vTilde)
      (transTrackPsi p κ_T bTilde vTilde) + (1 / 2) * k_TP * dotProduct bTilde bTilde

theorem transAdrcPaperLyapunov_def (p k_t3 κ_t κ_T k_TP mass : ℝ) (P_t : Matrix (Fin 2) (Fin 2) ℝ)
    (bTilde vTilde e_b e_v e_φ : Fin 3 → ℝ) :
    transAdrcPaperLyapunov p k_t3 κ_t κ_T k_TP mass P_t bTilde vTilde e_b e_v e_φ =
      transEsoLyapunov p k_t3 κ_t mass P_t e_b e_v e_φ +
        (1 / 2) * mass * dotProduct (transTrackPsi p κ_T bTilde vTilde)
          (transTrackPsi p κ_T bTilde vTilde) +
        (1 / 2) * k_TP * dotProduct bTilde bTilde := by rfl

/-- Repaired $L_T$-weighted ADRC Lyapunov function
$V_T = V_t + \frac{1}{2} m \psi_T^\top \psi_T + \frac{1}{2} k_{TP} \tilde{b}^\top L_T \tilde{b}$.
-/
noncomputable def transAdrcLyapunov (p k_t3 κ_t κ_T k_TP mass : ℝ)
    (P_t : Matrix (Fin 2) (Fin 2) ℝ) (L_T : Matrix (Fin 3) (Fin 3) ℝ)
    (bTilde vTilde e_b e_v e_φ : Fin 3 → ℝ) : ℝ :=
  transEsoLyapunov p k_t3 κ_t mass P_t e_b e_v e_φ +
    (1 / 2) * mass * dotProduct (transTrackPsi p κ_T bTilde vTilde)
      (transTrackPsi p κ_T bTilde vTilde) + (1 / 2) * k_TP * dotProduct bTilde (L_T *ᵥ bTilde)

theorem transAdrcLyapunov_def (p k_t3 κ_t κ_T k_TP mass : ℝ) (P_t : Matrix (Fin 2) (Fin 2) ℝ)
    (L_T : Matrix (Fin 3) (Fin 3) ℝ) (bTilde vTilde e_b e_v e_φ : Fin 3 → ℝ) :
    transAdrcLyapunov p k_t3 κ_t κ_T k_TP mass P_t L_T bTilde vTilde e_b e_v e_φ =
      transEsoLyapunov p k_t3 κ_t mass P_t e_b e_v e_φ +
        (1 / 2) * mass * dotProduct (transTrackPsi p κ_T bTilde vTilde)
          (transTrackPsi p κ_T bTilde vTilde) +
        (1 / 2) * k_TP * dotProduct bTilde (L_T *ᵥ bTilde) := by rfl

@[simp] theorem transAdrcLyapunov_zero (p k_t3 κ_t κ_T k_TP mass : ℝ)
    (P_t : Matrix (Fin 2) (Fin 2) ℝ) (L_T : Matrix (Fin 3) (Fin 3) ℝ) :
    transAdrcLyapunov p k_t3 κ_t κ_T k_TP mass P_t L_T 0 0 0 0 0 = 0 := by
  simp [transAdrcLyapunov_def]

/-- Exact reduction to `transAdrcPaperLyapunov` when `L_T = 1`. -/
@[simp] theorem transAdrcLyapunov_one_LT (p k_t3 κ_t κ_T k_TP mass : ℝ)
    (P_t : Matrix (Fin 2) (Fin 2) ℝ) (bTilde vTilde e_b e_v e_φ : Fin 3 → ℝ) :
    transAdrcLyapunov p k_t3 κ_t κ_T k_TP mass P_t 1 bTilde vTilde e_b e_v e_φ =
      transAdrcPaperLyapunov p k_t3 κ_t κ_T k_TP mass P_t bTilde vTilde e_b e_v e_φ := by
  simp [transAdrcLyapunov_def, transAdrcPaperLyapunov_def]

/-- Linear decay constant $\Gamma_{T1}$ of Theorem 4 (lines 1003–1004). -/
noncomputable def transAdrcGamma1 (k_t3 κ_t k_TD κ_T mass : ℝ)
    {P_t Q_t : Matrix (Fin 2) (Fin 2) ℝ} {L_T : Matrix (Fin 3) (Fin 3) ℝ}
    (hP_t : P_t.IsHermitian) (hQ_t : Q_t.IsHermitian) (hL_T : L_T.IsHermitian) : ℝ :=
  min (min ((2 * k_TD * hL_T.minEigenvalue - 1) * mass⁻¹) (2 * κ_T))
    (transEsoGamma1 k_t3 κ_t hP_t hQ_t - mass ^ 2 / (2 * hP_t.minEigenvalue))

/-- Paper's unweighted fractional-power decay constant $\Gamma_{T2}^{\mathrm{paper}}$
(lines 1006–1007, valid for $L_T = I_3$). -/
noncomputable def transAdrcPaperGamma2 (p κ_t k_TD k_TP κ_T mass : ℝ)
    {P_t Q_t : Matrix (Fin 2) (Fin 2) ℝ} {L_T : Matrix (Fin 3) (Fin 3) ℝ}
    (hP_t : P_t.IsHermitian) (hQ_t : Q_t.IsHermitian) (hL_T : L_T.IsHermitian) : ℝ :=
  min (min (2 ^ (1 / p) * k_TD * hL_T.minEigenvalue * mass ^ (-(1 / p)))
      (2 ^ (1 / p) * κ_T * k_TP ^ ((p - 1) / p))) (transEsoGamma2 p κ_t hP_t hQ_t)

/-- Repaired fractional-power decay constant $\Gamma_{T2}$ for symmetric $L_T \succ 0$. -/
noncomputable def transAdrcGamma2 (p κ_t k_TD k_TP κ_T mass : ℝ)
    {P_t Q_t : Matrix (Fin 2) (Fin 2) ℝ} {L_T : Matrix (Fin 3) (Fin 3) ℝ}
    (hP_t : P_t.IsHermitian) (hQ_t : Q_t.IsHermitian) (hL_T : L_T.IsHermitian) : ℝ :=
  min (min (2 ^ (1 / p) * k_TD * hL_T.minEigenvalue * mass ^ (-(1 / p)))
      (2 ^ (1 / p) * κ_T * (k_TP * hL_T.minEigenvalue) ^ ((p - 1) / p)))
    (transEsoGamma2 p κ_t hP_t hQ_t)

theorem transAdrcGamma1_def (k_t3 κ_t k_TD κ_T mass : ℝ) {P_t Q_t : Matrix (Fin 2) (Fin 2) ℝ}
    {L_T : Matrix (Fin 3) (Fin 3) ℝ} (hP_t : P_t.IsHermitian) (hQ_t : Q_t.IsHermitian)
    (hL_T : L_T.IsHermitian) :
    transAdrcGamma1 k_t3 κ_t k_TD κ_T mass hP_t hQ_t hL_T =
      min (min ((2 * k_TD * hL_T.minEigenvalue - 1) * mass⁻¹) (2 * κ_T))
        (transEsoGamma1 k_t3 κ_t hP_t hQ_t - mass ^ 2 / (2 * hP_t.minEigenvalue)) := by rfl

theorem transAdrcGamma2_def (p κ_t k_TD k_TP κ_T mass : ℝ) {P_t Q_t : Matrix (Fin 2) (Fin 2) ℝ}
    {L_T : Matrix (Fin 3) (Fin 3) ℝ} (hP_t : P_t.IsHermitian) (hQ_t : Q_t.IsHermitian)
    (hL_T : L_T.IsHermitian) :
    transAdrcGamma2 p κ_t k_TD k_TP κ_T mass hP_t hQ_t hL_T =
      min (min (2 ^ (1 / p) * k_TD * hL_T.minEigenvalue * mass ^ (-(1 / p)))
          (2 ^ (1 / p) * κ_T * (k_TP * hL_T.minEigenvalue) ^ ((p - 1) / p)))
        (transEsoGamma2 p κ_t hP_t hQ_t) := by rfl

theorem transAdrcGamma1_pos {P : RotorcraftParams} {p k_t1 k_t2 k_t3 κ_t k_TD k_TP κ_T : ℝ}
    {Q_t : Matrix (Fin 2) (Fin 2) ℝ} {L_T : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsTranslationalAdrcGains P p k_t1 k_t2 k_t3 κ_t k_TD k_TP κ_T Q_t L_T) :
    0 < transAdrcGamma1 k_t3 κ_t k_TD κ_T P.mass hg.esoGains.posDef_Pt.isHermitian
      hg.esoGains.posDef_Qt.isHermitian hg.posDef_LT.isHermitian := by
  rw [transAdrcGamma1_def]
  exact lt_min (lt_min (mul_pos (by linarith [hg.damping_constraint]) (inv_pos.2 hg.mass_pos))
    (by linarith [hg.κ_T_pos])) hg.eso_coupling_constraint

theorem transAdrcGamma2_pos {P : RotorcraftParams} {p k_t1 k_t2 k_t3 κ_t k_TD k_TP κ_T : ℝ}
    {Q_t : Matrix (Fin 2) (Fin 2) ℝ} {L_T : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsTranslationalAdrcGains P p k_t1 k_t2 k_t3 κ_t k_TD k_TP κ_T Q_t L_T) :
    0 < transAdrcGamma2 p κ_t k_TD k_TP κ_T P.mass hg.esoGains.posDef_Pt.isHermitian
      hg.esoGains.posDef_Qt.isHermitian hg.posDef_LT.isHermitian := by
  rw [transAdrcGamma2_def]; have hLmin := hg.posDef_LT.minEigenvalue_pos
  exact lt_min (lt_min
    (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) hg.k_TD_pos) hLmin)
      (Real.rpow_pos_of_pos hg.mass_pos _))
    (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) hg.κ_T_pos)
      (Real.rpow_pos_of_pos (mul_pos hg.k_TP_pos hLmin) _))) (transEsoGamma2_pos hg.esoGains)

private theorem dotProduct_posDef_nonneg {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : L.PosDef)
    (v : Fin 3 → ℝ) : 0 ≤ dotProduct v (L *ᵥ v) := by
  by_cases hv : v = 0; · simp [hv]
  exact (dotProduct_pos_of_posDef hL hv).le

private theorem continuous_quadForm_vec3 (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous (fun w : Fin 3 → ℝ => dotProduct w (M *ᵥ w)) := by
  simp only [dotProduct, Matrix.mulVec]; fun_prop

/-- Positive definiteness `IsPosDefOn` of `transAdrcLyapunov` on `(ℝ³)⁵`. -/
theorem isPosDefOn_transAdrcLyapunov {p k_t3 κ_t κ_T k_TP mass : ℝ}
    (hp₁ : 1 < p) (hp₂ : p < 2) (hk_t3 : 0 < k_t3) (hk_TP : 0 < k_TP) (hm : 0 < mass)
    {P_t : Matrix (Fin 2) (Fin 2) ℝ} {L_T : Matrix (Fin 3) (Fin 3) ℝ}
    (hP_t : P_t.PosDef) (hL_T : L_T.PosDef) :
    IsPosDefOn (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      transAdrcLyapunov p k_t3 κ_t κ_T k_TP mass P_t L_T
        z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) univ := by
  let Z := (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)
  have hc_eso := (continuous_transEsoLyapunov hp₁ hp₂ k_t3 κ_t mass P_t).comp
    (continuous_snd.comp (continuous_snd : Continuous fun z : Z => z.2))
  have hc_psi := (continuous_transTrackPsi (by linarith) hp₂ κ_T).comp
    (continuous_fst.prodMk (continuous_fst.comp (continuous_snd : Continuous fun z : Z => z.2)))
  have hc_dot : Continuous (fun w : Fin 3 → ℝ => dotProduct w w) := by
    simpa using continuous_quadForm_vec3 1
  have hc_all : Continuous (fun z : Z => transAdrcLyapunov p k_t3 κ_t κ_T k_TP mass P_t L_T
      z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
    simp_rw [transAdrcLyapunov_def]
    exact (hc_eso.add (continuous_const.mul (hc_dot.comp hc_psi))).add
      (continuous_const.mul ((continuous_quadForm_vec3 L_T).comp continuous_fst))
  refine ⟨hc_all.continuousOn, transAdrcLyapunov_zero p k_t3 κ_t κ_T k_TP mass P_t L_T,
    fun z _ hz => ?_⟩
  rw [transAdrcLyapunov_def]
  have hVt_pd := isPosDefOn_transEsoLyapunov (κ_t := κ_t) hp₁ hp₂ hk_t3 hm hP_t
  have hVt_nn := hVt_pd.nonneg (z := z.2.2) (mem_univ _)
  have hψ_nn : 0 ≤ (1 / 2) * mass *
      dotProduct (transTrackPsi p κ_T z.1 z.2.1) (transTrackPsi p κ_T z.1 z.2.1) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  by_cases hb0 : z.1 = 0
  · have hb_zero : (1 / 2) * k_TP * dotProduct z.1 (L_T *ᵥ z.1) = 0 := by simp [hb0]
    by_cases hv0 : z.2.1 = 0
    · linarith [hVt_pd.pos_of_ne_zero (z := z.2.2) (mem_univ _)
        (fun h0 => hz (Prod.ext hb0 (Prod.ext hv0 h0)))]
    · have hψ_ne : transTrackPsi p κ_T z.1 z.2.1 ≠ 0 := by rwa [hb0, transTrackPsi_zero_left]
      linarith [mul_pos (by positivity : 0 < (1 / 2) * mass) (dotProduct_self_pos_iff.2 hψ_ne)]
  · linarith [mul_pos (by positivity : 0 < (1 / 2) * k_TP) (dotProduct_pos_of_posDef hL_T hb0)]

/-! ### 3. Theorem 4: General-`L_T` FFTS Proof and Isotropic Specialization -/

private theorem hasDerivWithinAt_quadForm_vec3 {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    {g : ℝ → Fin 3 → ℝ} {g' : Fin 3 → ℝ} {s : Set ℝ} {t : ℝ} (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun τ => dotProduct (g τ) (M *ᵥ g τ))
      (2 * dotProduct (g t) (M *ᵥ g')) s t := by
  have hpi := hasDerivWithinAt_pi.1 hg
  have hmul : ∀ i, HasDerivWithinAt (fun τ => (M *ᵥ g τ) i) ((M *ᵥ g') i) s t := fun i => by
    convert HasDerivWithinAt.sum (u := Finset.univ) (fun j _ => (hpi j).const_mul (M i j)) using 1
    · ext τ; simp [Matrix.mulVec, dotProduct]
    · simp [Matrix.mulVec, dotProduct]
  have hsym : dotProduct g' (M *ᵥ g t) = dotProduct (g t) (M *ᵥ g') := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  convert HasDerivWithinAt.sum (u := Finset.univ) (fun i _ => (hpi i).mul (hmul i)) using 1
  · ext τ; simp [dotProduct]
  · rw [show (∑ i : Fin 3, (g' i * (M *ᵥ g t) i + g t i * (M *ᵥ g') i)) =
      dotProduct g' (M *ᵥ g t) + dotProduct (g t) (M *ᵥ g') by
      simp [dotProduct, Finset.sum_add_distrib], hsym]; ring

private theorem two_rpow_half_mul_rpow {p c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    2 ^ (1 / p) * ((1 / 2) * c * s) ^ (1 / p) = c ^ (1 / p) * s ^ (1 / p) := by
  rw [Real.mul_rpow (mul_nonneg (by positivity) hc.le) hs, Real.mul_rpow (by positivity) hc.le,
    show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.inv_rpow zero_le_two, ← mul_assoc, ← mul_assoc,
    ← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]

private theorem weighted_rpow_quadForm_ge {p k_TP : ℝ} (hp₁ : 1 < p) (hk_TP : 0 < k_TP)
    {L_T : Matrix (Fin 3) (Fin 3) ℝ} (hL_T : L_T.PosDef) {b : Fin 3 → ℝ} (hb_ne : b ≠ 0) :
    2 ^ (1 / p) * (k_TP * hL_T.isHermitian.minEigenvalue) ^ ((p - 1) / p) *
        ((1 / 2) * k_TP * dotProduct b (L_T *ᵥ b)) ^ (1 / p) ≤
      k_TP * (dotProduct b b) ^ ((1 - p) / p) * dotProduct b (L_T *ᵥ b) := by
  have hp_pos : 0 < p := by linarith
  let μ := hL_T.isHermitian.minEigenvalue; have hμ : 0 < μ := hL_T.minEigenvalue_pos
  let s := dotProduct b b; let q := dotProduct b (L_T *ᵥ b)
  have hs : 0 < s := dotProduct_self_pos_iff.2 hb_ne
  have hq : 0 < q := dotProduct_pos_of_posDef hL_T hb_ne
  have hs_le : s ≤ q / μ := (le_div_iff₀ hμ).2
    (by rw [mul_comm]; exact hL_T.isHermitian.minEigenvalue_mul_dotProduct_le b)
  have hinv_le : ((q / μ) ^ ((p - 1) / p))⁻¹ ≤ (s ^ ((p - 1) / p))⁻¹ :=
    inv_anti₀ (Real.rpow_pos_of_pos hs _)
      (Real.rpow_le_rpow hs.le hs_le (div_nonneg (by linarith) hp_pos.le))
  rw [← Real.rpow_neg (div_pos hq hμ).le, ← Real.rpow_neg hs.le,
    show -((p - 1) / p) = (1 - p) / p by ring] at hinv_le
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le hk_TP.le) hq.le)
  have hq_id : (q / μ) ^ ((1 - p) / p) * q = μ ^ ((p - 1) / p) * q ^ (1 / p) := by
    rw [div_eq_mul_inv, Real.mul_rpow hq.le (inv_pos.2 hμ).le, Real.inv_rpow hμ.le,
      ← Real.rpow_neg hμ.le, show -((1 - p) / p) = (p - 1) / p by ring, mul_comm (q ^ _) _,
      mul_assoc, ← Real.rpow_add_one hq.ne',
      show (1 - p) / p + 1 = 1 / p by rw [div_add_one hp_pos.ne']; congr 1; ring]
  have hk_id : k_TP * μ ^ ((p - 1) / p) = (k_TP * μ) ^ ((p - 1) / p) * k_TP ^ (1 / p) := by
    rw [Real.mul_rpow hk_TP.le hμ.le, mul_comm ((k_TP ^ _) * _), ← mul_assoc,
      ← Real.rpow_add hk_TP, show 1 / p + (p - 1) / p = 1 by
        rw [← add_div, add_sub_cancel, div_self hp_pos.ne'], Real.rpow_one]
  rw [show 2 ^ (1 / p) * (k_TP * μ) ^ ((p - 1) / p) * ((1 / 2) * k_TP * q) ^ (1 / p) =
    (k_TP * μ) ^ ((p - 1) / p) * (2 ^ (1 / p) * ((1 / 2) * k_TP * q) ^ (1 / p)) by ring,
    two_rpow_half_mul_rpow hk_TP hq.le, ← mul_assoc, ← hk_id, mul_assoc, ← hq_id]; ring

private noncomputable def transAdrcTrackLyapunov (p κ_T k_TP mass : ℝ)
    (L_T : Matrix (Fin 3) (Fin 3) ℝ) (bTilde vTilde : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * mass * dotProduct (transTrackPsi p κ_T bTilde vTilde)
      (transTrackPsi p κ_T bTilde vTilde) + (1 / 2) * k_TP * dotProduct bTilde (L_T *ᵥ bTilde)

private noncomputable def transAdrcTrackDeriv (p k_TD k_TP κ_T : ℝ)
    (L_T : Matrix (Fin 3) (Fin 3) ℝ) (bTilde vTilde e_φ : Fin 3 → ℝ) : ℝ :=
  let ψ := transTrackPsi p κ_T bTilde vTilde
  dotProduct ψ (e_φ - k_TD • (L_T *ᵥ (ψ + (dotProduct ψ ψ) ^ ((1 - p) / p) • ψ)) -
    k_TP • (L_T *ᵥ bTilde)) + k_TP * dotProduct bTilde (L_T *ᵥ vTilde)

private noncomputable def transAdrcTrackBound (mass p k_TD k_TP κ_T : ℝ)
    {L_T : Matrix (Fin 3) (Fin 3) ℝ} (hL_T : L_T.IsHermitian)
    (bTilde vTilde e_φ : Fin 3 → ℝ) : ℝ :=
  let ψ := transTrackPsi p κ_T bTilde vTilde;
  let wψ := (1 / 2) * mass * dotProduct ψ ψ;
  let wb := (1 / 2) * k_TP * dotProduct bTilde (L_T *ᵥ bTilde);
  (1 / 2) * dotProduct e_φ e_φ - ((2 * k_TD * hL_T.minEigenvalue - 1) * mass⁻¹) * wψ -
    (2 ^ (1 / p) * k_TD * hL_T.minEigenvalue * mass ^ (-(1 / p))) * wψ ^ (1 / p) -
    (2 * κ_T) * wb -
    (2 ^ (1 / p) * κ_T * (k_TP * hL_T.minEigenvalue) ^ ((p - 1) / p)) * wb ^ (1 / p)

private theorem hasDerivWithinAt_transAdrcTrackLyapunov_of_ne_zero {mass p k_TD k_TP κ_T : ℝ}
    (hp₁ : 1 < p) (hm : 0 < mass) (hk_TD : 0 < k_TD) (hk_TP : 0 < k_TP) (hκ_T : 0 < κ_T)
    {L_T : Matrix (Fin 3) (Fin 3) ℝ} (hL_T : L_T.PosDef)
    {bTilde vTilde e_φ : ℝ → Fin 3 → ℝ} {s : Set ℝ} {t : ℝ}
    (htrk : HasTranslationalAdrcErrorDerivWithinAt mass p k_TD k_TP κ_T L_T bTilde vTilde e_φ s t)
    (hb_ne : bTilde t ≠ 0) :
    HasDerivWithinAt
      (fun τ => transAdrcTrackLyapunov p κ_T k_TP mass L_T (bTilde τ) (vTilde τ))
      (transAdrcTrackDeriv p k_TD k_TP κ_T L_T (bTilde t) (vTilde t) (e_φ t)) s t ∧
    transAdrcTrackDeriv p k_TD k_TP κ_T L_T (bTilde t) (vTilde t) (e_φ t) ≤
      transAdrcTrackBound mass p k_TD k_TP κ_T hL_T.isHermitian
        (bTilde t) (vTilde t) (e_φ t) := by
  have hp_pos : 0 < p := by linarith
  have hL_symm : L_T.IsSymm := Matrix.isHermitian_iff_isSymm.1 hL_T.isHermitian
  let ψ_t := transTrackPsi p κ_T (bTilde t) (vTilde t)
  let ψ_rhs := e_φ t - k_TD • (L_T *ᵥ (ψ_t + (dotProduct ψ_t ψ_t) ^ ((1 - p) / p) • ψ_t)) -
    k_TP • (L_T *ᵥ bTilde t)
  have hd_ψ_sq := hasDerivWithinAt_quadForm_vec3 Matrix.isSymm_one
    (hasDerivWithinAt_transTrackPsi_of_ne_zero hm htrk hb_ne)
  have hd_b_L := hasDerivWithinAt_quadForm_vec3 hL_symm htrk.1
  refine ⟨(((hd_ψ_sq.const_mul ((1 / 2) * mass)).add
      (hd_b_L.const_mul ((1 / 2) * k_TP))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ => by simp [transAdrcTrackLyapunov])
      (by simp [transAdrcTrackLyapunov])).congr_deriv (by
        simp only [Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, transAdrcTrackDeriv]
        field_simp [hm.ne']), ?_⟩
  have hsym_cross : dotProduct (bTilde t) (L_T *ᵥ ψ_t) = dotProduct ψ_t (L_T *ᵥ bTilde t) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hL_symm.eq, dotProduct_comm]
  have hv_eq : vTilde t = ψ_t - κ_T • bTilde t -
      (κ_T * (dotProduct (bTilde t) (bTilde t)) ^ ((1 - p) / p)) • bTilde t := by
    dsimp [ψ_t]; rw [transTrackPsi_def, transEsoPsi_def, smul_add, smul_smul]; abel
  have hw_expand : transAdrcTrackDeriv p k_TD k_TP κ_T L_T (bTilde t) (vTilde t) (e_φ t) =
      dotProduct ψ_t (e_φ t) - k_TD * dotProduct ψ_t (L_T *ᵥ ψ_t) -
      k_TD * (dotProduct ψ_t ψ_t) ^ ((1 - p) / p) * dotProduct ψ_t (L_T *ᵥ ψ_t) -
      κ_T * k_TP * dotProduct (bTilde t) (L_T *ᵥ bTilde t) -
      κ_T * (k_TP * (dotProduct (bTilde t) (bTilde t)) ^ ((1 - p) / p) *
        dotProduct (bTilde t) (L_T *ᵥ bTilde t)) := by
    change dotProduct ψ_t ψ_rhs + k_TP * dotProduct (bTilde t) (L_T *ᵥ vTilde t) = _
    rw [hv_eq]; dsimp only [ψ_rhs]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub,
      dotProduct_add, dotProduct_smul, smul_eq_mul, hsym_cross]; ring
  have hyoung : dotProduct ψ_t (e_φ t) ≤
      (1 / 2) * dotProduct ψ_t ψ_t + (1 / 2) * dotProduct (e_φ t) (e_φ t) := by
    have hnn : 0 ≤ dotProduct (ψ_t - e_φ t) (ψ_t - e_φ t) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (e_φ t) ψ_t] at hnn
    linarith
  have hL_ψ1 := hL_T.isHermitian.minEigenvalue_mul_dotProduct_le ψ_t
  have hL_ψ2 : 2 ^ (1 / p) * k_TD * hL_T.isHermitian.minEigenvalue * mass ^ (-(1 / p)) *
      ((1 / 2) * mass * dotProduct ψ_t ψ_t) ^ (1 / p) ≤
      k_TD * (dotProduct ψ_t ψ_t) ^ ((1 - p) / p) * dotProduct ψ_t (L_T *ᵥ ψ_t) := by
    by_cases hψ0 : ψ_t = 0; · simp [hψ0, Real.zero_rpow (inv_ne_zero hp_pos.ne')]
    have hs_pos : 0 < dotProduct ψ_t ψ_t := dotProduct_self_pos_iff.2 hψ0
    refine le_trans (le_of_eq ?_)
      (show k_TD * hL_T.isHermitian.minEigenvalue * (dotProduct ψ_t ψ_t) ^ (1 / p) ≤ _ by
        rw [show (1 : ℝ) / p = (1 - p) / p + 1 by rw [div_add_one hp_pos.ne']; congr 1; ring,
          Real.rpow_add hs_pos, Real.rpow_one,
          show k_TD * hL_T.isHermitian.minEigenvalue *
              ((dotProduct ψ_t ψ_t) ^ ((1 - p) / p) * dotProduct ψ_t ψ_t) =
            k_TD * (dotProduct ψ_t ψ_t) ^ ((1 - p) / p) *
              (hL_T.isHermitian.minEigenvalue * dotProduct ψ_t ψ_t) by ring]
        exact mul_le_mul_of_nonneg_left hL_ψ1
          (mul_pos hk_TD (Real.rpow_pos_of_pos hs_pos _)).le)
    rw [show 2 ^ (1 / p) * k_TD * hL_T.isHermitian.minEigenvalue * mass ^ (-(1 / p)) *
        ((1 / 2) * mass * dotProduct ψ_t ψ_t) ^ (1 / p) =
      k_TD * hL_T.isHermitian.minEigenvalue * mass ^ (-(1 / p)) *
        (2 ^ (1 / p) * ((1 / 2) * mass * dotProduct ψ_t ψ_t) ^ (1 / p)) by ring,
      two_rpow_half_mul_rpow hm hs_pos.le, ← mul_assoc,
      show k_TD * hL_T.isHermitian.minEigenvalue * mass ^ (-(1 / p)) * mass ^ (1 / p) =
        k_TD * hL_T.isHermitian.minEigenvalue * (mass ^ (-(1 / p)) * mass ^ (1 / p)) by ring,
      ← Real.rpow_add hm, neg_add_cancel, Real.rpow_zero, mul_one]
  have hL_b := weighted_rpow_quadForm_ge hp₁ hk_TP hL_T hb_ne
  have hlin_ψ : ((2 * k_TD * hL_T.isHermitian.minEigenvalue - 1) * mass⁻¹) *
      ((1 / 2) * mass * dotProduct ψ_t ψ_t) =
      (k_TD * hL_T.isHermitian.minEigenvalue - 1 / 2) * dotProduct ψ_t ψ_t := by
    field_simp [hm.ne']
  rw [hw_expand]; dsimp only [transAdrcTrackBound, ψ_t] at hlin_ψ hL_ψ1 hL_ψ2 hyoung ⊢
  nlinarith [mul_le_mul_of_nonneg_left hL_ψ1 hk_TD.le, mul_le_mul_of_nonneg_left hL_b hκ_T.le]

/-- **Theorem 4, Part 2 (`\label{thr:Translational Tracking Error Dynamics}`, repaired for
general symmetric $L_T \succ 0$)**: fast finite-time stability of the combined translational
tracking and ESO error dynamics at `(bTilde, vTilde, e_b, e_v, e_φ) = (0, 0, 0, 0, 0)` under
`IsTranslationalAdrcGains`, proved with zero artificial trajectory assumptions. -/
theorem translational_adrc_ffts {P : RotorcraftParams} {p k_t1 k_t2 k_t3 κ_t k_TD k_TP κ_T t₀ : ℝ}
    {Q_t : Matrix (Fin 2) (Fin 2) ℝ} {L_T : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsTranslationalAdrcGains P p k_t1 k_t2 k_t3 κ_t k_TD k_TP κ_T Q_t L_T)
    {bTilde vTilde e_b e_v e_φ : ℝ → Fin 3 → ℝ}
    (hb_cont : ContinuousOn bTilde (Ici t₀)) (hv_cont : ContinuousOn vTilde (Ici t₀))
    (heb_cont : ContinuousOn e_b (Ici t₀)) (hev_cont : ContinuousOn e_v (Ici t₀))
    (heφ_cont : ContinuousOn e_φ (Ici t₀))
    (heso : ∀ t ≥ t₀, HasTranslationalEsoErrorDerivWithinAt P.mass p k_t1 k_t2 k_t3 κ_t
      e_b e_v e_φ 0 (Ici t) t)
    (htrk : ∀ t ≥ t₀, HasTranslationalAdrcErrorDerivWithinAt P.mass p k_TD k_TP κ_T L_T
      bTilde vTilde e_φ (Ici t) t) :
    ∃ T, 0 ≤ T ∧
      T ≤ fftsSettlingTimeBound
        (transAdrcLyapunov p k_t3 κ_t κ_T k_TP P.mass (lyapunovSol2 k_t1 k_t2 Q_t) L_T
          (bTilde t₀) (vTilde t₀) (e_b t₀) (e_v t₀) (e_φ t₀))
        (transAdrcGamma1 k_t3 κ_t k_TD κ_T P.mass hg.esoGains.posDef_Pt.isHermitian
          hg.esoGains.posDef_Qt.isHermitian hg.posDef_LT.isHermitian)
        (transAdrcGamma2 p κ_t k_TD k_TP κ_T P.mass hg.esoGains.posDef_Pt.isHermitian
          hg.esoGains.posDef_Qt.isHermitian hg.posDef_LT.isHermitian) (1 / p) ∧
      ∀ t ≥ t₀ + T, bTilde t = 0 ∧ vTilde t = 0 ∧ e_b t = 0 ∧ e_v t = 0 ∧ e_φ t = 0 := by
  let hP_t := hg.esoGains.posDef_Pt; let hQ_t := hg.esoGains.posDef_Qt; let hL_T := hg.posDef_LT
  obtain ⟨S_t, v_t', hSt_cnt, hv_t'⟩ := exists_hasDerivWithinAt_transEsoLyapunov_off_countable
    hg.mass_pos hg.esoGains heb_cont hev_cont heφ_cont heso
  let S_T1 : Set ℝ := {t | t₀ ≤ t ∧ bTilde t = 0 ∧ vTilde t ≠ 0}
  let S_T2 : Set ℝ := {t | t₀ ≤ t ∧ bTilde t = 0 ∧ vTilde t = 0 ∧ e_φ t ≠ 0}
  have hST1_cnt : S_T1.Countable :=
    countable_of_forall_right_isolated fun t ⟨ht₀, hb0, hv_ne⟩ => by
      obtain ⟨δ, hδ, hne⟩ :=
        exists_Ioo_ne_zero_of_hasDerivWithinAt_ne_zero hb0 (htrk t ht₀).1 hv_ne
      exact ⟨δ, hδ, Set.disjoint_left.2 fun u hu ⟨_, hu0, _⟩ => hne u hu hu0⟩
  have hST2_cnt : S_T2.Countable :=
    countable_of_forall_right_isolated fun t ⟨ht₀, hb0, hv0, heφ_ne⟩ => by
      have hd_v : HasDerivWithinAt vTilde (P.mass⁻¹ • e_φ t) (Ici t) t :=
        (htrk t ht₀).2.congr_deriv (by simp [hb0, hv0])
      obtain ⟨δ, hδ, hne⟩ := exists_Ioo_ne_zero_of_hasDerivWithinAt_ne_zero hv0 hd_v fun h0 =>
        heφ_ne ((smul_eq_zero.1 h0).resolve_left (inv_ne_zero hg.mass_pos.ne'))
      exact ⟨δ, hδ, Set.disjoint_left.2 fun u hu ⟨_, _, huv0, _⟩ => hne u hu huv0⟩
  let S_all := (S_t ∪ S_T1) ∪ S_T2
  have hS_cnt : S_all.Countable := (hSt_cnt.union hST1_cnt).union hST2_cnt
  let W_fn : ℝ → ℝ := fun τ => transAdrcTrackLyapunov p κ_T k_TP P.mass L_T (bTilde τ) (vTilde τ)
  let w_T' : ℝ → ℝ := fun τ =>
    transAdrcTrackDeriv p k_TD k_TP κ_T L_T (bTilde τ) (vTilde τ) (e_φ τ)
  have hW_cont : ContinuousOn W_fn (Ici t₀) := by
    have hc_psi : ContinuousOn (fun τ => transTrackPsi p κ_T (bTilde τ) (vTilde τ)) (Ici t₀) :=
      (continuous_transTrackPsi (by linarith [hg.esoGains.one_lt_p]) hg.esoGains.p_lt_two κ_T
        |>.continuousOn).comp (hb_cont.prodMk hv_cont) fun _ _ => mem_univ _
    have hc_dot : Continuous (fun w : Fin 3 → ℝ => dotProduct w w) := by
      simpa using continuous_quadForm_vec3 1
    exact (continuousOn_const.mul (hc_dot.comp_continuousOn hc_psi)).add
      (continuousOn_const.mul ((continuous_quadForm_vec3 L_T).comp_continuousOn hb_cont))
  have hW_nn : ∀ s, 0 ≤ W_fn s := fun s => add_nonneg
    (mul_nonneg (mul_nonneg (by positivity) hg.mass_pos.le)
      (Finset.sum_nonneg fun i _ => mul_self_nonneg _))
    (mul_nonneg (mul_nonneg (by positivity) hg.k_TP_pos.le) (dotProduct_posDef_nonneg hL_T _))
  have hex_W : ∀ t ≥ t₀, t ∉ S_T1 ∪ S_T2 → HasDerivWithinAt W_fn (w_T' t) (Ici t) t ∧
      w_T' t ≤ transAdrcTrackBound P.mass p k_TD k_TP κ_T hL_T.isHermitian
        (bTilde t) (vTilde t) (e_φ t) := fun t ht htS => by
    by_cases hb_ne : bTilde t ≠ 0
    · exact hasDerivWithinAt_transAdrcTrackLyapunov_of_ne_zero hg.esoGains.one_lt_p hg.mass_pos
        hg.k_TD_pos hg.k_TP_pos hg.κ_T_pos hL_T (htrk t ht) hb_ne
    · rw [not_ne_iff] at hb_ne
      have hv0 : vTilde t = 0 := by by_contra hne; exact htS (Or.inl ⟨ht, hb_ne, hne⟩)
      have heφ0 : e_φ t = 0 := by by_contra hne; exact htS (Or.inr ⟨ht, hb_ne, hv0, hne⟩)
      have hWt0 : W_fn t = 0 := by dsimp [W_fn, transAdrcTrackLyapunov]; simp [hb_ne, hv0]
      have hw0 : w_T' t = 0 := by dsimp [w_T', transAdrcTrackDeriv]; simp [hb_ne, hv0]
      have hc_g : Continuous (fun w : Fin 3 → ℝ => (1 / 2 : ℝ) * dotProduct w w) :=
        continuous_const.mul (by simpa using continuous_quadForm_vec3 1)
      have hne_s : ∀ s > t, 0 < W_fn s → s ∉ S_T1 → bTilde s ≠ 0 := fun s hs hWs hsS1 hbs0 =>
        hsS1 ⟨ht.trans hs.le, hbs0, fun hvs0 =>
          hWs.ne' (by dsimp [W_fn, transAdrcTrackLyapunov]; simp [hbs0, hvs0])⟩
      have hd0 := hasDerivWithinAt_zero_of_pos_deriv_le_off_countable
        (g := fun s => (1 / 2) * dotProduct (e_φ s) (e_φ s)) (w' := w_T') ht hST1_cnt hW_cont
        (fun s _ => hW_nn s) hWt0
        (((hc_g.comp_continuousOn heφ_cont) t ht).mono (Ici_subset_Ici.2 ht)) (by simp [heφ0])
        (fun s hs hWs hsS => (hasDerivWithinAt_transAdrcTrackLyapunov_of_ne_zero
          hg.esoGains.one_lt_p hg.mass_pos hg.k_TD_pos hg.k_TP_pos hg.κ_T_pos hL_T
          (htrk s (ht.trans hs.le)) (hne_s s hs hWs hsS)).1)
        (fun s hs hWs hsS => by
          have hbd := (hasDerivWithinAt_transAdrcTrackLyapunov_of_ne_zero hg.esoGains.one_lt_p
            hg.mass_pos hg.k_TD_pos hg.k_TP_pos hg.κ_T_pos hL_T (htrk s (ht.trans hs.le))
            (hne_s s hs hWs hsS)).2
          have hm := hg.mass_pos; have hkTD := hg.k_TD_pos; have hkTP := hg.k_TP_pos
          have hκT := hg.κ_T_pos; have hLmin := hL_T.minEigenvalue_pos
          let ψ_s := transTrackPsi p κ_T (bTilde s) (vTilde s)
          have hc1_nn : 0 ≤ (2 * k_TD * hL_T.isHermitian.minEigenvalue - 1) * P.mass⁻¹ :=
            mul_nonneg (by linarith [hg.damping_constraint]) (inv_pos.2 hm).le
          have hWψ_nn : 0 ≤ (1 / 2) * P.mass * dotProduct ψ_s ψ_s :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
          have hWb_nn : 0 ≤ (1 / 2) * k_TP * dotProduct (bTilde s) (L_T *ᵥ bTilde s) :=
            mul_nonneg (by positivity) (dotProduct_posDef_nonneg hL_T _)
          dsimp [transAdrcTrackBound] at hbd; dsimp [ψ_s] at hWψ_nn ⊢
          nlinarith [mul_nonneg hc1_nn hWψ_nn, mul_nonneg (by positivity : 0 ≤ 2 * κ_T) hWb_nn,
            show 0 ≤ (2 ^ (1 / p) * k_TD * hL_T.isHermitian.minEigenvalue * P.mass ^ (-(1 / p))) *
              ((1 / 2) * P.mass * dotProduct ψ_s ψ_s) ^ (1 / p) by positivity,
            show 0 ≤ (2 ^ (1 / p) * κ_T *
                (k_TP * hL_T.isHermitian.minEigenvalue) ^ ((p - 1) / p)) *
              ((1 / 2) * k_TP * dotProduct (bTilde s) (L_T *ᵥ bTilde s)) ^ (1 / p) by positivity])
      have hp0 : p ≠ 0 := by linarith [hg.esoGains.one_lt_p]
      rw [hw0]; exact ⟨hd0, by simp [transAdrcTrackBound, hb_ne, hv0, heφ0, hp0]⟩
  have hα₁ : 1 / p < 1 := (div_lt_one (by linarith [hg.esoGains.one_lt_p])).2 hg.esoGains.one_lt_p
  let ca := transEsoGamma1 k_t3 κ_t hP_t.isHermitian hQ_t.isHermitian -
    P.mass ^ 2 / (2 * hP_t.isHermitian.minEigenvalue)
  let cb := (2 * k_TD * hL_T.isHermitian.minEigenvalue - 1) * P.mass⁻¹
  let da := transEsoGamma2 p κ_t hP_t.isHermitian hQ_t.isHermitian
  let db := 2 ^ (1 / p) * k_TD * hL_T.isHermitian.minEigenvalue * P.mass ^ (-(1 / p))
  let dc := 2 ^ (1 / p) * κ_T * (k_TP * hL_T.isHermitian.minEigenvalue) ^ ((p - 1) / p)
  obtain ⟨T, hT0, hT_le, hT_zero⟩ :=
    lyapunov_ffts_off_countable (x := fun t => (bTilde t, vTilde t, e_b t, e_v t, e_φ t))
      (v' := fun t => v_t' t + w_T' t)
      (isPosDefOn_transAdrcLyapunov (κ_t := κ_t) (κ_T := κ_T) hg.esoGains.one_lt_p
        hg.esoGains.p_lt_two hg.esoGains.k_t3_pos hg.k_TP_pos hg.mass_pos hP_t hL_T)
      (hb_cont.prodMk (hv_cont.prodMk (heb_cont.prodMk (hev_cont.prodMk heφ_cont))))
      (fun _ _ => mem_univ _) hS_cnt (transAdrcGamma1_pos hg) (transAdrcGamma2_pos hg) hα₁
      (fun t ht _ htS => by
        refine ((hv_t' t ht (fun hm => htS (Or.inl (Or.inl hm)))).1.add
          (hex_W t ht (fun hm =>
            htS (hm.elim (fun h1 => Or.inl (Or.inr h1)) Or.inr))).1).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun τ => ?_) ?_ <;>
          simp [transAdrcLyapunov_def, W_fn, transAdrcTrackLyapunov, add_assoc])
      (fun t ht _ htS => by
        have hbd1 := (hv_t' t ht (fun hm => htS (Or.inl (Or.inl hm)))).2
        have hbd2 := (hex_W t ht
          (fun hm => htS (hm.elim (fun h1 => Or.inl (Or.inr h1)) Or.inr))).2
        dsimp only [transAdrcTrackBound] at hbd2
        have heφ_le := dotProduct_ePhi_le_transEsoLyapunov (p := p) (k_t3 := k_t3) (κ_t := κ_t)
          hg.mass_pos hP_t (e_b t) (e_v t) (e_φ t)
        let a := transEsoLyapunov p k_t3 κ_t P.mass (lyapunovSol2 k_t1 k_t2 Q_t)
          (e_b t) (e_v t) (e_φ t)
        let b := (1 / 2) * P.mass * dotProduct (transTrackPsi p κ_T (bTilde t) (vTilde t))
          (transTrackPsi p κ_T (bTilde t) (vTilde t))
        let c := (1 / 2) * k_TP * dotProduct (bTilde t) (L_T *ᵥ bTilde t)
        have ha : 0 ≤ a := (isPosDefOn_transEsoLyapunov (κ_t := κ_t) hg.esoGains.one_lt_p
          hg.esoGains.p_lt_two hg.esoGains.k_t3_pos hg.mass_pos hP_t).nonneg
          (z := (e_b t, e_v t, e_φ t)) (mem_univ _)
        have hb_nn : 0 ≤ b := mul_nonneg (mul_nonneg (by positivity) hg.mass_pos.le)
          (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        have hc_nn : 0 ≤ c := mul_nonneg (mul_nonneg (by positivity) hg.k_TP_pos.le)
          (dotProduct_posDef_nonneg hL_T _)
        let Γ1 := transAdrcGamma1 k_t3 κ_t k_TD κ_T P.mass hP_t.isHermitian hQ_t.isHermitian
          hL_T.isHermitian
        let Γ2 := transAdrcGamma2 p κ_t k_TD k_TP κ_T P.mass hP_t.isHermitian hQ_t.isHermitian
          hL_T.isHermitian
        have h1_le := add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right (min_le_right _ _ : Γ1 ≤ ca) ha)
          (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _) : Γ1 ≤ cb)
            hb_nn))
          (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _) : Γ1 ≤ 2 * κ_T)
            hc_nn)
        have h2_le := add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right (min_le_right _ _ : Γ2 ≤ da) (Real.rpow_nonneg ha (1 / p)))
          (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _) : Γ2 ≤ db)
            (Real.rpow_nonneg hb_nn (1 / p))))
          (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _) : Γ2 ≤ dc)
            (Real.rpow_nonneg hc_nn (1 / p)))
        have hrpow3 := rpow_inv_add₃_le ha hb_nn hc_nn hg.esoGains.one_lt_p
        have hsum_top : v_t' t + w_T' t ≤ -(ca * a + cb * b + (2 * κ_T) * c) -
            (da * a ^ (1 / p) + db * b ^ (1 / p) + dc * c ^ (1 / p)) := by
          have := mul_le_mul_of_nonneg_left heφ_le (by positivity : (0 : ℝ) ≤ 1 / 2)
          dsimp only [a, b, c, ca, cb, da, db, dc] at this ⊢
          linarith [hbd1, hbd2, this, show (1 / 2 : ℝ) *
            (P.mass ^ 2 / hP_t.isHermitian.minEigenvalue * a) -
            transEsoGamma1 k_t3 κ_t hP_t.isHermitian hQ_t.isHermitian * a = -ca * a by
            dsimp [ca]; ring]
        change v_t' t + w_T' t ≤ -Γ1 * (a + b + c) - Γ2 * (a + b + c) ^ (1 / p)
        calc
          v_t' t + w_T' t ≤ -(Γ1 * a + Γ1 * b + Γ1 * c) -
              (Γ2 * a ^ (1 / p) + Γ2 * b ^ (1 / p) + Γ2 * c ^ (1 / p)) :=
            hsum_top.trans (sub_le_sub (neg_le_neg h1_le) h2_le)
          _ = -Γ1 * (a + b + c) - Γ2 * (a ^ (1 / p) + b ^ (1 / p) + c ^ (1 / p)) := by ring
          _ ≤ -Γ1 * (a + b + c) - Γ2 * (a + b + c) ^ (1 / p) :=
            sub_le_sub_left (mul_le_mul_of_nonneg_left hrpow3 (transAdrcGamma2_pos hg).le) _)
  refine ⟨T, hT0, hT_le, fun t ht => ?_⟩; have hz := hT_zero t ht
  exact ⟨congrArg Prod.fst hz, congrArg (Prod.fst ∘ Prod.snd) hz,
    congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) hz,
    congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) hz,
    congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) hz⟩

/-- Closed-loop plant + observer + reference trajectory formulation of Theorem 4. -/
theorem translational_adrc_closed_loop_ffts {P : RotorcraftParams}
    {p k_t1 k_t2 k_t3 κ_t k_TD k_TP κ_T t₀ : ℝ}
    {Q_t : Matrix (Fin 2) (Fin 2) ℝ} {L_T : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsTranslationalAdrcGains P p k_t1 k_t2 k_t3 κ_t k_TD k_TP κ_T Q_t L_T)
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {b v b_d v_d : ℝ → Fin 3 → ℝ} {f : ℝ → ℝ}
    {φ_D bHat vHat φHat_D : ℝ → Fin 3 → ℝ}
    (hplant : ∀ t ≥ t₀, ∃ v' v_d' : Fin 3 → ℝ,
      HasDerivAt b (v t) t ∧ HasDerivAt b_d (v_d t) t ∧
      HasDerivAt v v' t ∧ HasDerivAt v_d v_d' t ∧ HasDerivAt φ_D 0 t ∧
      P.mass • v' = (P.mass * P.gravity) • e3Vec - f t • (R t *ᵥ e3Vec) + φ_D t ∧
      f t • (R t *ᵥ e3Vec) = transControlForce P p k_TD k_TP κ_T L_T
        (posTrackingErrInertial (b_d t) (b t)) (velTrackingErr (v_d t) (v t)) v_d' (φHat_D t))
    (heso : ∀ t ≥ t₀, ∃ vHat' φHat_D' : Fin 3 → ℝ,
      HasTranslationalEsoAt P p k_t1 k_t2 k_t3 κ_t R b v f bHat vHat φHat_D vHat' φHat_D' t) :
    ∃ T, 0 ≤ T ∧
      T ≤ fftsSettlingTimeBound
        (transAdrcLyapunov p k_t3 κ_t κ_T k_TP P.mass (lyapunovSol2 k_t1 k_t2 Q_t) L_T
          (posTrackingErrInertial (b_d t₀) (b t₀)) (velTrackingErr (v_d t₀) (v t₀))
          (transPosEsoErr (b t₀) (bHat t₀)) (transVelEsoErr (v t₀) (vHat t₀))
          (forceDistEsoErr (φ_D t₀) (φHat_D t₀)))
        (transAdrcGamma1 k_t3 κ_t k_TD κ_T P.mass hg.esoGains.posDef_Pt.isHermitian
          hg.esoGains.posDef_Qt.isHermitian hg.posDef_LT.isHermitian)
        (transAdrcGamma2 p κ_t k_TD k_TP κ_T P.mass hg.esoGains.posDef_Pt.isHermitian
          hg.esoGains.posDef_Qt.isHermitian hg.posDef_LT.isHermitian) (1 / p) ∧
      ∀ t ≥ t₀ + T,
        posTrackingErrInertial (b_d t) (b t) = 0 ∧ velTrackingErr (v_d t) (v t) = 0 ∧
        transPosEsoErr (b t) (bHat t) = 0 ∧ transVelEsoErr (v t) (vHat t) = 0 ∧
        forceDistEsoErr (φ_D t) (φHat_D t) = 0 := by
  let bT := fun τ => posTrackingErrInertial (b_d τ) (b τ)
  let vT := fun τ => velTrackingErr (v_d τ) (v τ)
  let eb := fun τ => transPosEsoErr (b τ) (bHat τ)
  let ev := fun τ => transVelEsoErr (v τ) (vHat τ)
  let eφ := fun τ => forceDistEsoErr (φ_D τ) (φHat_D τ)
  have hall : ∀ t ≥ t₀, ContinuousWithinAt bT (Ici t₀) t ∧ ContinuousWithinAt vT (Ici t₀) t ∧
      ContinuousWithinAt eb (Ici t₀) t ∧ ContinuousWithinAt ev (Ici t₀) t ∧
      ContinuousWithinAt eφ (Ici t₀) t ∧
      HasTranslationalEsoErrorDerivWithinAt P.mass p k_t1 k_t2 k_t3 κ_t eb ev eφ 0 (Ici t) t ∧
      HasTranslationalAdrcErrorDerivWithinAt P.mass p k_TD k_TP κ_T L_T bT vT eφ (Ici t) t :=
    fun t ht => by
      rcases hplant t ht with ⟨_, _, hb, hb_d, hv, hv_d, hφ, hdyn, hctrl⟩
      rcases heso t ht with ⟨_, _, he⟩
      have h1 := translational_adrc_error_dynamics hb hb_d hv hv_d hdyn hctrl
      have h2 := translational_eso_error_dynamics hb hv hφ hdyn he
      exact ⟨h1.1.continuousAt.continuousWithinAt, h1.2.1.continuousAt.continuousWithinAt,
        h2.1.continuousAt.continuousWithinAt, h2.2.1.continuousAt.continuousWithinAt,
        h2.2.2.1.continuousAt.continuousWithinAt,
        hasTranslationalEsoErrorDerivWithinAt_of_plant hg.mass_pos hb hv hφ hdyn he,
        hasTranslationalAdrcErrorDerivWithinAt_of_plant hg.mass_pos hb hb_d hv hv_d hdyn hctrl⟩
  exact translational_adrc_ffts hg (fun t ht => (hall t ht).1) (fun t ht => (hall t ht).2.1)
    (fun t ht => (hall t ht).2.2.1) (fun t ht => (hall t ht).2.2.2.1)
    (fun t ht => (hall t ht).2.2.2.2.1) (fun t ht => (hall t ht).2.2.2.2.2.1)
    (fun t ht => (hall t ht).2.2.2.2.2.2)

/-- **Exact paper eqs. (66)–(68) when $L_T = I_3$ (`translational_adrc_ffts_isotropic`)**:
for $L_T = I_3$ (as in Section VII-B), `transAdrcLyapunov` and `transAdrcGamma2` coincide
identically with `transAdrcPaperLyapunov` and `transAdrcPaperGamma2`. -/
theorem translational_adrc_ffts_isotropic {P : RotorcraftParams}
    {p k_t1 k_t2 k_t3 κ_t k_TD k_TP κ_T t₀ : ℝ} {Q_t : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsTranslationalAdrcGains P p k_t1 k_t2 k_t3 κ_t k_TD k_TP κ_T Q_t 1)
    {bTilde vTilde e_b e_v e_φ : ℝ → Fin 3 → ℝ}
    (hb_cont : ContinuousOn bTilde (Ici t₀)) (hv_cont : ContinuousOn vTilde (Ici t₀))
    (heb_cont : ContinuousOn e_b (Ici t₀)) (hev_cont : ContinuousOn e_v (Ici t₀))
    (heφ_cont : ContinuousOn e_φ (Ici t₀))
    (heso : ∀ t ≥ t₀, HasTranslationalEsoErrorDerivWithinAt P.mass p k_t1 k_t2 k_t3 κ_t
      e_b e_v e_φ 0 (Ici t) t)
    (htrk : ∀ t ≥ t₀, HasTranslationalAdrcErrorDerivWithinAt P.mass p k_TD k_TP κ_T 1
      bTilde vTilde e_φ (Ici t) t) :
    ∃ T, 0 ≤ T ∧
      T ≤ fftsSettlingTimeBound
        (transAdrcPaperLyapunov p k_t3 κ_t κ_T k_TP P.mass (lyapunovSol2 k_t1 k_t2 Q_t)
          (bTilde t₀) (vTilde t₀) (e_b t₀) (e_v t₀) (e_φ t₀))
        (transAdrcGamma1 k_t3 κ_t k_TD κ_T P.mass hg.esoGains.posDef_Pt.isHermitian
          hg.esoGains.posDef_Qt.isHermitian hg.posDef_LT.isHermitian)
        (transAdrcPaperGamma2 p κ_t k_TD k_TP κ_T P.mass hg.esoGains.posDef_Pt.isHermitian
          hg.esoGains.posDef_Qt.isHermitian hg.posDef_LT.isHermitian) (1 / p) ∧
      ∀ t ≥ t₀ + T, bTilde t = 0 ∧ vTilde t = 0 ∧ e_b t = 0 ∧ e_v t = 0 ∧ e_φ t = 0 := by
  have hmin1 : hg.posDef_LT.isHermitian.minEigenvalue = 1 :=
    minEigenvalue_eq_of_rayleigh hg.posDef_LT.isHermitian
      (fun v => by simp) ⟨e3Vec, by intro h; simpa [e3Vec_def] using congrFun h 2, by simp⟩
  have hΓ2_eq : transAdrcGamma2 p κ_t k_TD k_TP κ_T P.mass hg.esoGains.posDef_Pt.isHermitian
      hg.esoGains.posDef_Qt.isHermitian hg.posDef_LT.isHermitian =
      transAdrcPaperGamma2 p κ_t k_TD k_TP κ_T P.mass hg.esoGains.posDef_Pt.isHermitian
        hg.esoGains.posDef_Qt.isHermitian hg.posDef_LT.isHermitian := by
    rw [transAdrcGamma2_def, transAdrcPaperGamma2, hmin1, mul_one, mul_one]
  obtain ⟨T, hT0, hT_le, hT_zero⟩ :=
    translational_adrc_ffts hg hb_cont hv_cont heb_cont hev_cont heφ_cont heso htrk
  rw [transAdrcLyapunov_one_LT, hΓ2_eq] at hT_le; exact ⟨T, hT0, hT_le, hT_zero⟩

/-! ### 4. Benchmark Gain Verification, Anisotropic-`L_T` Counterexample, and Joint Witness -/

private theorem benchmark_eso_adrc_gains_valid {L_T : Matrix (Fin 3) (Fin 3) ℝ}
    (hL_T : L_T.PosDef) (hL_min : 1 ≤ hL_T.isHermitian.minEigenvalue)
    {k_TP : ℝ} (hk_TP : 0 < k_TP) :
    IsTranslationalAdrcGains benchmarkRotorcraftParams
      (6 / 5) 2 2 4 2 1 k_TP 1 ((100 : ℝ) • 1) L_T := by
  have hQ_herm : (((100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.2 (Matrix.isSymm_one.smul 100)
  have hQ_pd : (((100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).PosDef :=
    posDef_of_rayleigh_pos hQ_herm (by norm_num : (0 : ℝ) < 100) fun v => by
      simp [Matrix.smul_mulVec, dotProduct_smul]
  have hQ_min : hQ_herm.minEigenvalue = 100 :=
    minEigenvalue_eq_of_rayleigh hQ_herm (fun v => by simp [Matrix.smul_mulVec, dotProduct_smul])
      ⟨![1, 0], by intro h; have := congrFun h 0; norm_num at this, by simp [Matrix.smul_mulVec]⟩
  have hHurw : (companionMatrix2 (2 : ℝ) 2).IsHurwitzStable :=
    (isHurwitzStable_companionMatrix2_iff 2 2).2 ⟨by norm_num, by norm_num⟩
  let hP_pd := posDef_lyapunovSol2 (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) hQ_pd
  have hP_eval : ∀ v : Fin 2 → ℝ, dotProduct v (lyapunovSol2 2 2 ((100 : ℝ) • 1) *ᵥ v) =
      75 * v 0 ^ 2 - 100 * v 0 * v 1 + (175 / 2) * v 1 ^ 2 := fun v => by
    simp only [lyapunovSol2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    norm_num; ring
  have hdot2 : ∀ v : Fin 2 → ℝ, dotProduct v v = v 0 ^ 2 + v 1 ^ 2 := fun v => by
    simp [dotProduct, Fin.sum_univ_two, sq]
  have hP_min : 25 ≤ hP_pd.isHermitian.minEigenvalue :=
    le_minEigenvalue_of_rayleigh hP_pd.isHermitian fun v => by
      rw [hP_eval v, hdot2 v]; nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1)]
  have hP_max : hP_pd.isHermitian.maxEigenvalue ≤ 275 / 2 :=
    maxEigenvalue_le_of_rayleigh hP_pd.isHermitian fun v => by
      rw [hP_eval v, hdot2 v]; nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]
  have hP_max_pos := lt_of_lt_of_le hP_pd.minEigenvalue_pos
    hP_pd.isHermitian.minEigenvalue_le_maxEigenvalue
  have hγ1_ge : 32 / 11 ≤ diffGamma1 4 hP_pd.isHermitian hQ_pd.isHermitian := by
    rw [diffGamma1_def, show hQ_pd.isHermitian.minEigenvalue = 100 from hQ_min]
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 100) hP_max_pos hP_max]
  have hinv_le : 1 / ((4 : ℝ) ^ 2 * hP_pd.isHermitian.minEigenvalue) ≤ 1 / 400 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hm_eq : benchmarkRotorcraftParams.mass = 4.34 := rfl
  have hm_le : benchmarkRotorcraftParams.mass ^ 2 /
      (2 * hP_pd.isHermitian.minEigenvalue) ≤ 1 / 2 := by
    rw [hm_eq, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have heso : IsTranslationalEsoGains (6 / 5) 2 2 4 2 ((100 : ℝ) • 1) :=
    ⟨by norm_num, by norm_num, hHurw, by norm_num, hQ_pd, by dsimp only; linarith, by norm_num⟩
  refine ⟨isPhysicalRotorcraft_benchmark.mass_pos, heso, by norm_num, hk_TP, by norm_num, hL_T,
    by linarith, ?_⟩
  have hΓt1_ge : 32 / 11 - 1 / 400 ≤
      transEsoGamma1 4 2 heso.posDef_Pt.isHermitian heso.posDef_Qt.isHermitian := by
    rw [transEsoGamma1_def]; exact le_min (by linarith) (by norm_num)
  linarith

/-- **Genuine-carrier counterexample to `\eqref{eqn:Translational ADRC Lyapunov Derivative 2}`
for anisotropic diagonal $L_T \succ 0$ (`arXiv:2306.08090v1` Section VI-A, lines 961 & 970)**:
on `benchmarkRotorcraftParams` (`m = 4.34`) with valid ESO and ADRC gains including diagonal
$L_T = \mathrm{diag}(1, 10, 1) \succ 0$, there exist smooth global rotorcraft, observer, and
reference trajectories satisfying the closed-loop equations and Proposition 3 control law such
that $\dot{V}_T^{\mathrm{paper}}(0) \ge 472 > 0 > -\Gamma_{T1} V_T^{\mathrm{paper}}(0) -
\Gamma_{T2} V_T^{\mathrm{paper}}(0)^{1/p}$. -/
theorem counterexample_anisotropic_LT_lyapunov_ineq :
    ∃ (p k_t1 k_t2 k_t3 κ_t k_TD k_TP κ_T V_T_deriv₀ : ℝ) (Q_t : Matrix (Fin 2) (Fin 2) ℝ)
      (L_T : Matrix (Fin 3) (Fin 3) ℝ) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
      (b v ν Ω b_d v_d : ℝ → Fin 3 → ℝ) (f : ℝ → ℝ) (τ φ_D τ_D bHat vHat φHat_D : ℝ → Fin 3 → ℝ)
      (v_d'₀ : Fin 3 → ℝ),
      (∃ d : Fin 3 → ℝ, (∀ i, 0 < d i) ∧ L_T = Matrix.diagonal d) ∧
      ∃ hg : IsTranslationalAdrcGains benchmarkRotorcraftParams
        p k_t1 k_t2 k_t3 κ_t k_TD k_TP κ_T Q_t L_T,
        let V_T := fun t => transAdrcPaperLyapunov p k_t3 κ_t κ_T k_TP
          benchmarkRotorcraftParams.mass (lyapunovSol2 k_t1 k_t2 Q_t)
          (posTrackingErrInertial (b_d t) (b t)) (velTrackingErr (v_d t) (v t))
          (transPosEsoErr (b t) (bHat t)) (transVelEsoErr (v t) (vHat t))
          (forceDistEsoErr (φ_D t) (φHat_D t))
        IsRotorcraftMotion benchmarkRotorcraftParams R b v ν Ω f τ φ_D τ_D ∧ (∀ t, φ_D t = 0) ∧
        (∀ t, ∃ vHat' φHat_D', HasTranslationalEsoAt benchmarkRotorcraftParams
          p k_t1 k_t2 k_t3 κ_t R b v f bHat vHat φHat_D vHat' φHat_D' t) ∧
        (∀ t, HasDerivAt b_d (v_d t) t) ∧ HasDerivAt v_d v_d'₀ 0 ∧
        f 0 • (R 0 *ᵥ e3Vec) = transControlForce benchmarkRotorcraftParams p k_TD k_TP κ_T L_T
          (posTrackingErrInertial (b_d 0) (b 0)) (velTrackingErr (v_d 0) (v 0))
          v_d'₀ (φHat_D 0) ∧
        HasDerivAt V_T V_T_deriv₀ 0 ∧ 472 ≤ V_T_deriv₀ ∧
        -transAdrcGamma1 k_t3 κ_t k_TD κ_T benchmarkRotorcraftParams.mass
            hg.esoGains.posDef_Pt.isHermitian hg.esoGains.posDef_Qt.isHermitian
            hg.posDef_LT.isHermitian * V_T 0 -
          transAdrcPaperGamma2 p κ_t k_TD k_TP κ_T benchmarkRotorcraftParams.mass
            hg.esoGains.posDef_Pt.isHermitian hg.esoGains.posDef_Qt.isHermitian
            hg.posDef_LT.isHermitian * (V_T 0) ^ (1 / p) < 0 := by
  let P := benchmarkRotorcraftParams; let p : ℝ := 6 / 5
  let L_T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 10, 1]
  have hL_pd : L_T.PosDef := by rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hL_min : 1 ≤ hL_pd.isHermitian.minEigenvalue :=
    le_minEigenvalue_of_rayleigh hL_pd.isHermitian fun v => by
      simp only [L_T, dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal]
      norm_num; nlinarith [sq_nonneg (v 1)]
  have hg := benchmark_eso_adrc_gains_valid hL_pd hL_min (by norm_num : (0 : ℝ) < 100)
  let bTilde₀ : Fin 3 → ℝ := ![1, 1, 0]; let ψ_T₀ : Fin 3 → ℝ := ![2, -1, 0]
  let vTilde₀ : Fin 3 → ℝ :=
    ψ_T₀ - (bTilde₀ + (dotProduct bTilde₀ bTilde₀) ^ ((1 - p) / p) • bTilde₀)
  have hψ_at_0 : transTrackPsi p 1 bTilde₀ vTilde₀ = ψ_T₀ := by
    rw [transTrackPsi_def, transEsoPsi_def, one_smul]; dsimp [vTilde₀]; abel
  let a₀ : Fin 3 → ℝ := P.mass⁻¹ •
    (-(L_T *ᵥ (ψ_T₀ + (dotProduct ψ_T₀ ψ_T₀) ^ ((1 - p) / p) • ψ_T₀)) -
      (100 : ℝ) • (L_T *ᵥ bTilde₀) - P.mass • (vTilde₀ +
        (dotProduct bTilde₀ bTilde₀) ^ ((1 - p) / p) •
          (reflectionPerturbMatrix bTilde₀ ((p - 1) / p) *ᵥ vTilde₀)))
  let b_d : ℝ → Fin 3 → ℝ := fun t => -bTilde₀ - t • vTilde₀ - (t ^ 2 / 2) • a₀
  let v_d : ℝ → Fin 3 → ℝ := fun t => -vTilde₀ - t • a₀
  have hb_d_deriv : ∀ t, HasDerivAt b_d (v_d t) t := fun t => hasDerivAt_pi.2 fun i => by
    have hp2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    exact ((((hasDerivAt_const t (-bTilde₀ i)).sub
      ((hasDerivAt_id t).mul_const (vTilde₀ i))).sub
      ((hp2.div_const 2).mul_const (a₀ i))).congr_deriv (by simp [v_d])).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp [b_d])
  have hv_d_deriv0 : HasDerivAt v_d (-a₀) 0 := hasDerivAt_pi.2 fun i =>
    (((hasDerivAt_const (0 : ℝ) (-vTilde₀ i)).sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (a₀ i))).congr_deriv (by simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp [v_d])
  have hbT0 : posTrackingErrInertial (b_d 0) 0 = bTilde₀ := by ext i; simp [b_d]
  have hvT0 : velTrackingErr (v_d 0) 0 = vTilde₀ := by ext i; simp [v_d]
  have hbT_ne : posTrackingErrInertial (b_d 0) 0 ≠ 0 := by
    rw [hbT0]; intro h; have := congrFun h 0; norm_num [bTilde₀] at this
  have hctrl0 : (P.mass * P.gravity) • ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ e3Vec) =
      transControlForce P p 1 100 1 L_T (posTrackingErrInertial (b_d 0) 0)
        (velTrackingErr (v_d 0) 0) (-a₀) 0 := by
    rw [Matrix.one_mulVec, transControlForce_def, hbT0, hvT0, hψ_at_0]; dsimp [a₀]
    rw [smul_neg, sub_neg_eq_add, smul_smul, mul_inv_cancel₀ hg.mass_pos.ne', one_smul, one_smul,
      mul_one]; abel
  have hmotion : IsRotorcraftMotion P (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => P.mass * P.gravity) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    fun t => ⟨0, 0, ⟨⟨Submonoid.one_mem _, by simp, hasDerivAt_const t 0,
      (hasDerivAt_const t (1 : Matrix (Fin 3) (Fin 3) ℝ)).congr_deriv (by simp)⟩,
      hasDerivAt_const t 0, hasDerivAt_const t 0, by simp, by simp⟩⟩
  have heso_all : ∀ t, ∃ vHat' φHat_D', HasTranslationalEsoAt P p 2 2 4 2
      (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => P.mass * P.gravity)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) vHat' φHat_D' t := fun t =>
    ⟨0, 0, hasTranslationalEsoAt_iff.2 ⟨hasDerivAt_const t 0, hasDerivAt_const t 0,
      hasDerivAt_const t 0, by simp [transPosEsoErr_def, transVelEsoErr_def],
      by simp [transPosEsoErr_def, transVelEsoErr_def]⟩⟩
  have htrk_w : HasTranslationalAdrcErrorDerivWithinAt P.mass p 1 100 1 L_T
      (fun t => posTrackingErrInertial (b_d t) 0)
      (fun t => velTrackingErr (v_d t) 0) (fun _ => 0) univ 0 := by
    simpa [forceDistEsoErr_def] using hasTranslationalAdrcErrorDerivWithinAt_of_plant (P := P)
      (R := fun _ => 1) (b := fun _ => 0) (v := fun _ => 0) (f := fun _ => P.mass * P.gravity)
      (φ_D := fun _ => 0) (φHat_D := fun _ => 0) (s := univ) hg.mass_pos
      (hasDerivAt_const 0 0) (hb_d_deriv 0) (hasDerivAt_const 0 0) hv_d_deriv0 (by simp) hctrl0
  have hd_ψ_sq := hasDerivWithinAt_quadForm_vec3 Matrix.isSymm_one
    (hasDerivWithinAt_transTrackPsi_of_ne_zero hg.mass_pos htrk_w hbT_ne)
  have hd_b_sq := hasDerivWithinAt_quadForm_vec3 Matrix.isSymm_one htrk_w.1
  let ψ_rhs₀ := -(L_T *ᵥ (ψ_T₀ + (dotProduct ψ_T₀ ψ_T₀) ^ ((1 - p) / p) • ψ_T₀)) -
    (100 : ℝ) • (L_T *ᵥ bTilde₀)
  let V_deriv₀ := dotProduct ψ_T₀ ψ_rhs₀ + 100 * dotProduct bTilde₀ vTilde₀
  have hd_VT : HasDerivAt (fun t => transAdrcPaperLyapunov p 4 2 1 100 P.mass
      (lyapunovSol2 2 2 ((100 : ℝ) • 1)) (posTrackingErrInertial (b_d t) 0)
      (velTrackingErr (v_d t) 0) (transPosEsoErr 0 0) (transVelEsoErr 0 0)
      (forceDistEsoErr 0 0)) V_deriv₀ 0 := by
    rw [← hasDerivWithinAt_univ]
    refine ((((hasDerivWithinAt_const (0 : ℝ) univ (0 : ℝ)).add
      (hd_ψ_sq.const_mul ((1 / 2) * P.mass))).add
      (hd_b_sq.const_mul ((1 / 2) * 100))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by
        simp [transAdrcPaperLyapunov_def, transPosEsoErr_def, transVelEsoErr_def,
          forceDistEsoErr_def])
      (by simp [transAdrcPaperLyapunov_def, transPosEsoErr_def, transVelEsoErr_def,
        forceDistEsoErr_def])).congr_deriv ?_
    dsimp only [P, V_deriv₀, ψ_rhs₀]
    simp only [Matrix.one_mulVec, one_smul, dotProduct_smul, smul_eq_mul, hbT0, hvT0, hψ_at_0,
      zero_sub]; field_simp [hg.mass_pos.ne']; ring
  have hψ_norm : dotProduct ψ_T₀ ψ_T₀ = 5 := by
    simp [ψ_T₀, dotProduct, Fin.sum_univ_three]; norm_num
  have hb_norm : dotProduct bTilde₀ bTilde₀ = 2 := by
    simp [bTilde₀, dotProduct, Fin.sum_univ_three]; norm_num
  have hderiv_ge : 472 ≤ V_deriv₀ := by
    have hψLψ : dotProduct ψ_T₀ (L_T *ᵥ ψ_T₀) = 14 := by
      simp [ψ_T₀, L_T, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]; norm_num
    have hψLb : dotProduct ψ_T₀ (L_T *ᵥ bTilde₀) = -8 := by
      simp [ψ_T₀, bTilde₀, L_T, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]; norm_num
    have hbψ : dotProduct bTilde₀ ψ_T₀ = 1 := by
      simp [bTilde₀, ψ_T₀, dotProduct, Fin.sum_univ_three]; norm_num
    have hexpand : V_deriv₀ = -(1 + (5 : ℝ) ^ (-1 / 6 : ℝ)) * 14 - 100 * (-8) +
        100 * (1 - (1 + (2 : ℝ) ^ (-1 / 6 : ℝ)) * 2) := by
      dsimp [V_deriv₀, ψ_rhs₀, vTilde₀]; rw [hψ_norm, hb_norm, show (1 - p) / p = -1 / 6 by
        dsimp [p]; norm_num]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_sub, dotProduct_add,
        dotProduct_smul, dotProduct_neg, smul_eq_mul, hψLψ, hψLb, hbψ, hb_norm]; ring
    have hn : (-1 / 6 : ℝ) ≤ 0 := by norm_num
    rw [hexpand]; linarith [
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 5) hn,
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2) hn,
      Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5) (-1 / 6 : ℝ),
      Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-1 / 6 : ℝ)]
  refine ⟨p, 2, 2, 4, 2, 1, 100, 1, V_deriv₀, (100 : ℝ) • 1, L_T, fun _ => 1, fun _ => 0,
    fun _ => 0, fun _ => 0, fun _ => 0, b_d, v_d, fun _ => P.mass * P.gravity, fun _ => 0,
    fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, -a₀,
    ⟨![1, 10, 1], fun i => by fin_cases i <;> norm_num, rfl⟩,
    hg, hmotion, fun _ => rfl, heso_all, hb_d_deriv, hv_d_deriv0, hctrl0, hd_VT, hderiv_ge, ?_⟩
  have hVT0_pos : 0 < transAdrcPaperLyapunov p 4 2 1 100 P.mass
      (lyapunovSol2 2 2 ((100 : ℝ) • 1)) (posTrackingErrInertial (b_d 0) 0)
      (velTrackingErr (v_d 0) 0) (transPosEsoErr 0 0) (transVelEsoErr 0 0)
      (forceDistEsoErr 0 0) := by
    rw [transAdrcPaperLyapunov_def, hbT0, hvT0, hψ_at_0]
    simp only [transPosEsoErr_def, transVelEsoErr_def, forceDistEsoErr_def, sub_self,
      transEsoLyapunov_zero, zero_add, hψ_norm, hb_norm]; linarith [hg.mass_pos]
  have hΓ2_paper_pos : 0 < transAdrcPaperGamma2 p 2 1 100 1 P.mass
      hg.esoGains.posDef_Pt.isHermitian hg.esoGains.posDef_Qt.isHermitian
      hg.posDef_LT.isHermitian :=
    lt_min (lt_min (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) hg.k_TD_pos)
        hg.posDef_LT.minEigenvalue_pos) (Real.rpow_pos_of_pos hg.mass_pos _))
      (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) hg.κ_T_pos)
        (Real.rpow_pos_of_pos hg.k_TP_pos _))) (transEsoGamma2_pos hg.esoGains)
  nlinarith [mul_pos (transAdrcGamma1_pos hg) hVT0_pos,
    mul_pos hΓ2_paper_pos (Real.rpow_pos_of_pos hVT0_pos (1 / p))]

/-- **Joint non-vacuity witness (`benchmark_translational_adrc_nonvacuous`)**: instantiates
`benchmarkRotorcraftParams` (`m = 4.34`, `J = diag(0.0820, 0.0845, 0.1377)`, `g = 9.81`) with
explicit numerical ESO and ADRC gains satisfying Propositions 1 and 3 jointly and a nonzero
initial tracking + ESO error state. -/
theorem benchmark_translational_adrc_nonvacuous :
    ∃ (p k_t1 k_t2 k_t3 κ_t k_TD k_TP κ_T : ℝ)
      (Q_t : Matrix (Fin 2) (Fin 2) ℝ) (L_T : Matrix (Fin 3) (Fin 3) ℝ)
      (bTilde₀ vTilde₀ e_b₀ e_v₀ e_φ₀ : Fin 3 → ℝ),
      IsPhysicalRotorcraft benchmarkRotorcraftParams ∧
      ∃ hg : IsTranslationalAdrcGains benchmarkRotorcraftParams
        p k_t1 k_t2 k_t3 κ_t k_TD k_TP κ_T Q_t L_T,
        bTilde₀ ≠ 0 ∧ e_b₀ ≠ 0 ∧ e_φ₀ ≠ 0 ∧
        0 < transEsoLyapunov p k_t3 κ_t benchmarkRotorcraftParams.mass
          (lyapunovSol2 k_t1 k_t2 Q_t) e_b₀ e_v₀ e_φ₀ ∧
        0 < transAdrcLyapunov p k_t3 κ_t κ_T k_TP benchmarkRotorcraftParams.mass
          (lyapunovSol2 k_t1 k_t2 Q_t) L_T bTilde₀ vTilde₀ e_b₀ e_v₀ e_φ₀ ∧
        0 < transAdrcGamma1 k_t3 κ_t k_TD κ_T benchmarkRotorcraftParams.mass
          hg.esoGains.posDef_Pt.isHermitian hg.esoGains.posDef_Qt.isHermitian
          hg.posDef_LT.isHermitian ∧
        0 < transAdrcGamma2 p κ_t k_TD k_TP κ_T benchmarkRotorcraftParams.mass
          hg.esoGains.posDef_Pt.isHermitian hg.esoGains.posDef_Qt.isHermitian
          hg.posDef_LT.isHermitian := by
  have hL1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosDef :=
    posDef_of_rayleigh_pos Matrix.isHermitian_one zero_lt_one fun v => by simp
  have hL_min : 1 ≤ hL1.isHermitian.minEigenvalue :=
    le_minEigenvalue_of_rayleigh hL1.isHermitian fun v => by simp
  have hg := benchmark_eso_adrc_gains_valid hL1 hL_min (by norm_num : (0 : ℝ) < 5)
  have hb_ne : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := by intro h; simpa using congrFun h 0
  have heb_ne : (![0, 1, 0] : Fin 3 → ℝ) ≠ 0 := by intro h; simpa using congrFun h 1
  have heφ_ne : (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 := by intro h; simpa using congrFun h 2
  refine ⟨6 / 5, 2, 2, 4, 2, 1, 5, 1, (100 : ℝ) • 1, 1, ![1, 0, 0], ![0, 1, 0], ![0, 1, 0],
    ![1, 0, 0], ![0, 0, 1], isPhysicalRotorcraft_benchmark, hg, hb_ne, heb_ne, heφ_ne, ?_, ?_,
    transAdrcGamma1_pos hg, transAdrcGamma2_pos hg⟩
  · exact (isPosDefOn_transEsoLyapunov (κ_t := 2) hg.esoGains.one_lt_p hg.esoGains.p_lt_two
      hg.esoGains.k_t3_pos hg.mass_pos hg.esoGains.posDef_Pt).pos_of_ne_zero
      (z := (![0, 1, 0], ![1, 0, 0], ![0, 0, 1])) (mem_univ _)
      (fun h => heb_ne (congrArg Prod.fst h))
  · exact (isPosDefOn_transAdrcLyapunov (κ_t := 2) (κ_T := 1) hg.esoGains.one_lt_p
      hg.esoGains.p_lt_two hg.esoGains.k_t3_pos hg.k_TP_pos hg.mass_pos
      hg.esoGains.posDef_Pt hL1).pos_of_ne_zero
      (z := (![1, 0, 0], ![0, 1, 0], ![0, 1, 0], ![1, 0, 0], ![0, 0, 1])) (mem_univ _)
      (fun h => hb_ne (congrArg Prod.fst h))

end Papers.arxiv_2306_08090
