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

public import Papers.arxiv_2306_08090.HolderDifferentiator
public import Papers.arxiv_2306_08090.KinematicsAndMorse

/-!
# Translational Fast Finite-Time Stable Extended State Observer (FFTS-ESO, Theorem 2)

Under standard Lean axioms, this module formalizes the translational fast finite-time stable
extended state observer (FFTS-ESO) from Section V-A (Proposition 1, Theorem 2) and Remarks 2–3
of Wang, Hamrah, Sanyal, and Glauser (`arXiv:2306.08090v1`).

## Main declarations

* `Papers.arxiv_2306_08090.transEsoPsi`, `Papers.arxiv_2306_08090.HasTranslationalEsoAt`,
  `Papers.arxiv_2306_08090.IsTranslationalEsoGains`, `Papers.arxiv_2306_08090.transEsoGamma1`,
  `Papers.arxiv_2306_08090.transEsoGamma2`, `Papers.arxiv_2306_08090.transEsoLyapunov`:
  Proposition 1 translational ESO design, gain constraints, decay rates, and Lyapunov function.
* `Papers.arxiv_2306_08090.translational_eso_error_dynamics`,
  `Papers.arxiv_2306_08090.hasDerivWithinAt_transEsoPsi_of_ne_zero`,
  `Papers.arxiv_2306_08090.exists_hasDerivWithinAt_transEsoLyapunov_off_countable`:
  Theorem 2 translational ESO error dynamics, simplified $\dot{\psi}_t$ identity away from
  $e_b = 0$, and unified off-countable right-derivative dissipation bound (valid at both nonzero
  states and equilibrium visits).
* `Papers.arxiv_2306_08090.translational_eso_ffts`,
  `Papers.arxiv_2306_08090.translational_eso_closed_loop_ffts`,
  `Papers.arxiv_2306_08090.pftsResidualBound_mono_eta`,
  `Papers.arxiv_2306_08090.translational_eso_pfts_disturbance`:
  Theorem 2 fast finite-time convergence of the translational ESO and Remarks 2–3 time-varying
  disturbance PFTS and residual monotonicity.

## Source correspondence

* `IEEE_TCST_FFTSESO.tex`, Section V-A
  (`\label{prop:Translational ESO}`, lines
  616–731) and Remarks 2–3 (lines 885–895).

## Formalization Notes

None.
-/

public section

open Set Filter Topology Real Matrix

namespace Papers.arxiv_2306_08090

/-! ### Translational FFTS-ESO (Proposition 1, Theorem 2, and Remarks 2–3) -/

private theorem continuous_rpow_smul_vec3 {r : ℝ} (hr : -1 / 2 < r) :
    Continuous (fun x : Fin 3 → ℝ => (dotProduct x x) ^ r • x) := by
  rw [continuous_iff_continuousAt]; intro x₀
  have hcont_dot : Continuous (fun x : Fin 3 → ℝ => dotProduct x x) := by
    simp only [dotProduct]; fun_prop
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    rw [ContinuousAt, show (dotProduct (0 : Fin 3 → ℝ) 0) ^ r • (0 : Fin 3 → ℝ) = 0 by simp,
      tendsto_pi_nhds]
    intro i
    have hr_pos : 0 < r + 1 / 2 := by linarith
    have hmaj : Tendsto (fun x : Fin 3 → ℝ => (dotProduct x x) ^ (r + 1 / 2)) (𝓝 0) (𝓝 0) := by
      have hc := ((hcont_dot.continuousAt (x := 0)).rpow_const (Or.inr hr_pos.le)).tendsto
      rwa [dotProduct_zero, Real.zero_rpow hr_pos.ne'] at hc
    refine squeeze_zero_norm (fun x => ?_) hmaj
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
    by_cases hx : x = 0
    · subst hx; simp only [dotProduct_zero, Pi.zero_apply, abs_zero, mul_zero]; positivity
    · have hpos : 0 < dotProduct x x := dotProduct_self_pos_iff.2 hx
      have hcoord : |x i| ≤ (dotProduct x x) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
        simpa [dotProduct, sq] using
          Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
      rw [abs_of_pos (Real.rpow_pos_of_pos hpos r), Real.rpow_add hpos]
      exact mul_le_mul_of_nonneg_left hcoord (Real.rpow_pos_of_pos hpos r).le
  · exact (hcont_dot.continuousAt.rpow_const
      (Or.inl (dotProduct_self_pos_iff.2 hx₀).ne')).smul continuousAt_id

/-- Translational ESO sliding surface
$\psi_t = e_v + \kappa_t \bigl(e_b + (e_b^\top e_b)^{\frac{1-p}{p}} e_b\bigr)$
(`\eqref{eqn:psit}`). -/
noncomputable def transEsoPsi (p κ_t : ℝ) (e_b e_v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  e_v + κ_t • (e_b + (dotProduct e_b e_b) ^ ((1 - p) / p) • e_b)

theorem transEsoPsi_def (p κ_t : ℝ) (e_b e_v : Fin 3 → ℝ) :
    transEsoPsi p κ_t e_b e_v =
      e_v + κ_t • (e_b + (dotProduct e_b e_b) ^ ((1 - p) / p) • e_b) := by rfl

theorem transEsoPsi_zero (p κ_t : ℝ) : transEsoPsi p κ_t 0 0 = 0 := by
  simp [transEsoPsi_def]

@[simp] theorem transEsoPsi_zero_left (p κ_t : ℝ) (e_v : Fin 3 → ℝ) :
    transEsoPsi p κ_t 0 e_v = e_v := by simp [transEsoPsi_def]

/-- Continuity of `(e_b, e_v) ↦ transEsoPsi p κ_t e_b e_v` for `p ∈ (0, 2)`. -/
theorem continuous_transEsoPsi {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2) (κ_t : ℝ) :
    Continuous (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => transEsoPsi p κ_t z.1 z.2) := by
  have hr : -1 / 2 < (1 - p) / p := by rw [div_lt_div_iff₀ (by norm_num) hp₀]; linarith
  have hc_pow : Continuous (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      (dotProduct z.1 z.1) ^ ((1 - p) / p) • z.1) :=
    (continuous_rpow_smul_vec3 hr).comp continuous_fst
  exact continuous_snd.add
    ((continuous_const : Continuous fun _ : (Fin 3 → ℝ) × (Fin 3 → ℝ) => κ_t).smul
      (continuous_fst.add hc_pow))

/-- Pointwise translational FFTS-ESO equations (`\eqref{eqn:Translational ESO}`) at time `t`. -/
def HasTranslationalEsoAt (P : RotorcraftParams) (p k_t1 k_t2 k_t3 κ_t : ℝ)
    (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (b v : ℝ → Fin 3 → ℝ) (f : ℝ → ℝ)
    (bHat vHat φHat_D : ℝ → Fin 3 → ℝ) (vHat' φHat_D' : Fin 3 → ℝ) (t : ℝ) : Prop :=
  let e_b := transPosEsoErr (b t) (bHat t)
  let e_v := transVelEsoErr (v t) (vHat t)
  let ψ_t := transEsoPsi p κ_t e_b e_v
  HasDerivAt bHat (vHat t) t ∧ HasDerivAt vHat vHat' t ∧ HasDerivAt φHat_D φHat_D' t ∧
    P.mass • vHat' =
      (P.mass * P.gravity) • e3Vec - f t • (R t *ᵥ e3Vec) +
        (P.mass * k_t1) • holderPhi1 p k_t3 ψ_t +
        (P.mass * κ_t) •
          ((dotProduct e_b e_b) ^ ((1 - p) / p) •
              (reflectionPerturbMatrix e_b ((p - 1) / p) *ᵥ e_v) + e_v) + φHat_D t ∧
    φHat_D' = (P.mass * k_t2) • holderPhi2 p k_t3 ψ_t

theorem hasTranslationalEsoAt_iff {P : RotorcraftParams} {p k_t1 k_t2 k_t3 κ_t : ℝ}
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {b v : ℝ → Fin 3 → ℝ} {f : ℝ → ℝ}
    {bHat vHat φHat_D : ℝ → Fin 3 → ℝ} {vHat' φHat_D' : Fin 3 → ℝ} {t : ℝ} :
    HasTranslationalEsoAt P p k_t1 k_t2 k_t3 κ_t R b v f bHat vHat φHat_D vHat' φHat_D' t ↔
      let e_b := transPosEsoErr (b t) (bHat t)
      let e_v := transVelEsoErr (v t) (vHat t)
      let ψ_t := transEsoPsi p κ_t e_b e_v
      HasDerivAt bHat (vHat t) t ∧ HasDerivAt vHat vHat' t ∧ HasDerivAt φHat_D φHat_D' t ∧
        P.mass • vHat' = (P.mass * P.gravity) • e3Vec - f t • (R t *ᵥ e3Vec) +
          (P.mass * k_t1) • holderPhi1 p k_t3 ψ_t +
          (P.mass * κ_t) • ((dotProduct e_b e_b) ^ ((1 - p) / p) •
            (reflectionPerturbMatrix e_b ((p - 1) / p) *ᵥ e_v) + e_v) + φHat_D t ∧
        φHat_D' = (P.mass * k_t2) • holderPhi2 p k_t3 ψ_t := by rfl

/-- Gain constraints of Proposition 1 (`\label{prop:Translational ESO}`, Constraints 1–3). -/
structure IsTranslationalEsoGains (p k_t1 k_t2 k_t3 κ_t : ℝ)
    (Q_t : Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  /-- Hölder exponent lower bound `1 < p`. -/
  one_lt_p : 1 < p
  /-- Hölder exponent upper bound `p < 2`. -/
  p_lt_two : p < 2
  /-- Constraint 1: `𝒜_t = companionMatrix2 k_t1 k_t2` is Hurwitz. -/
  hurwitz_At : (companionMatrix2 k_t1 k_t2).IsHurwitzStable
  /-- Positive Hölder linear gain `0 < k_t3`. -/
  k_t3_pos : 0 < k_t3
  /-- Constraint 2a: `𝒬_t ≻ 0`. -/
  posDef_Qt : Q_t.PosDef
  /-- Constraint 2b (`\eqref{eqn:Translational ESO Constraint}`). -/
  eigenvalue_constraint :
    let hkt := (isHurwitzStable_companionMatrix2_iff k_t1 k_t2).1 hurwitz_At
    let hPt := posDef_lyapunovSol2 hkt.1 hkt.2 posDef_Qt
    0 < diffGamma1 k_t3 hPt.isHermitian posDef_Qt.isHermitian -
      1 / (k_t3 ^ 2 * hPt.isHermitian.minEigenvalue)
  /-- Constraint 3: `1 / 2 < κ_t`. -/
  half_lt_κ_t : 1 / 2 < κ_t

theorem IsTranslationalEsoGains.k_t1_pos {p k_t1 k_t2 k_t3 κ_t : ℝ}
    {Q_t : Matrix (Fin 2) (Fin 2) ℝ} (hg : IsTranslationalEsoGains p k_t1 k_t2 k_t3 κ_t Q_t) :
    0 < k_t1 := ((isHurwitzStable_companionMatrix2_iff k_t1 k_t2).1 hg.hurwitz_At).1

theorem IsTranslationalEsoGains.k_t2_pos {p k_t1 k_t2 k_t3 κ_t : ℝ}
    {Q_t : Matrix (Fin 2) (Fin 2) ℝ} (hg : IsTranslationalEsoGains p k_t1 k_t2 k_t3 κ_t Q_t) :
    0 < k_t2 := ((isHurwitzStable_companionMatrix2_iff k_t1 k_t2).1 hg.hurwitz_At).2

theorem IsTranslationalEsoGains.κ_t_pos {p k_t1 k_t2 k_t3 κ_t : ℝ}
    {Q_t : Matrix (Fin 2) (Fin 2) ℝ} (hg : IsTranslationalEsoGains p k_t1 k_t2 k_t3 κ_t Q_t) :
    0 < κ_t := by linarith [hg.half_lt_κ_t]

theorem IsTranslationalEsoGains.posDef_Pt {p k_t1 k_t2 k_t3 κ_t : ℝ}
    {Q_t : Matrix (Fin 2) (Fin 2) ℝ} (hg : IsTranslationalEsoGains p k_t1 k_t2 k_t3 κ_t Q_t) :
    (lyapunovSol2 k_t1 k_t2 Q_t).PosDef :=
  posDef_lyapunovSol2 hg.k_t1_pos hg.k_t2_pos hg.posDef_Qt

/-- Translational ESO linear decay constant $\Gamma_{t1}$ (`\eqref{eqn:Gammat1 Gammat2}`). -/
noncomputable def transEsoGamma1 (k_t3 κ_t : ℝ) {P_t Q_t : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_t : P_t.IsHermitian) (hQ_t : Q_t.IsHermitian) : ℝ :=
  min (diffGamma1 k_t3 hP_t hQ_t - 1 / (k_t3 ^ 2 * hP_t.minEigenvalue)) (2 * κ_t - 1)

/-- Translational ESO fractional-power decay constant $\Gamma_{t2}$
(`\eqref{eqn:Gammat1 Gammat2}`). -/
noncomputable def transEsoGamma2 (p κ_t : ℝ) {P_t Q_t : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_t : P_t.IsHermitian) (hQ_t : Q_t.IsHermitian) : ℝ :=
  min (diffGamma2 p hP_t hQ_t) (2 * κ_t)

theorem transEsoGamma1_def (k_t3 κ_t : ℝ) {P_t Q_t : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_t : P_t.IsHermitian) (hQ_t : Q_t.IsHermitian) :
    transEsoGamma1 k_t3 κ_t hP_t hQ_t =
      min (diffGamma1 k_t3 hP_t hQ_t - 1 / (k_t3 ^ 2 * hP_t.minEigenvalue)) (2 * κ_t - 1) := by
  rfl

theorem transEsoGamma2_def (p κ_t : ℝ) {P_t Q_t : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_t : P_t.IsHermitian) (hQ_t : Q_t.IsHermitian) :
    transEsoGamma2 p κ_t hP_t hQ_t = min (diffGamma2 p hP_t hQ_t) (2 * κ_t) := by rfl

theorem transEsoGamma1_pos {p k_t1 k_t2 k_t3 κ_t : ℝ} {Q_t : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsTranslationalEsoGains p k_t1 k_t2 k_t3 κ_t Q_t) :
    0 < transEsoGamma1 k_t3 κ_t hg.posDef_Pt.isHermitian hg.posDef_Qt.isHermitian :=
  lt_min hg.eigenvalue_constraint (by linarith [hg.half_lt_κ_t])

theorem transEsoGamma2_pos {p k_t1 k_t2 k_t3 κ_t : ℝ} {Q_t : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsTranslationalEsoGains p k_t1 k_t2 k_t3 κ_t Q_t) :
    0 < transEsoGamma2 p κ_t hg.posDef_Pt.isHermitian hg.posDef_Qt.isHermitian :=
  lt_min (diffGamma2_pos hg.one_lt_p hg.posDef_Pt hg.posDef_Qt) (by linarith [hg.κ_t_pos])

/-- **Theorem 2, Part 1 (`\eqref{eqn:Translational ESO Error Dynamics}`)**: exact translational
ESO estimation error dynamics from the plant equations and `HasTranslationalEsoAt`. -/
theorem translational_eso_error_dynamics {P : RotorcraftParams} {p k_t1 k_t2 k_t3 κ_t : ℝ}
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {b v : ℝ → Fin 3 → ℝ} {f : ℝ → ℝ}
    {φ_D bHat vHat φHat_D : ℝ → Fin 3 → ℝ} {v' φ_D' vHat' φHat_D' : Fin 3 → ℝ} {t : ℝ}
    (hb : HasDerivAt b (v t) t) (hv : HasDerivAt v v' t) (hφ_D : HasDerivAt φ_D φ_D' t)
    (hdyn : P.mass • v' = (P.mass * P.gravity) • e3Vec - f t • (R t *ᵥ e3Vec) + φ_D t)
    (heso : HasTranslationalEsoAt P p k_t1 k_t2 k_t3 κ_t R b v f
      bHat vHat φHat_D vHat' φHat_D' t) :
    let e_b := transPosEsoErr (b t) (bHat t)
    let e_v := transVelEsoErr (v t) (vHat t)
    let ψ_t := transEsoPsi p κ_t e_b e_v
    HasDerivAt (fun s => transPosEsoErr (b s) (bHat s)) e_v t ∧
      HasDerivAt (fun s => transVelEsoErr (v s) (vHat s)) (v' - vHat') t ∧
      HasDerivAt (fun s => forceDistEsoErr (φ_D s) (φHat_D s))
        (-(P.mass * k_t2) • holderPhi2 p k_t3 ψ_t + φ_D') t ∧
      P.mass • (v' - vHat') =
        -(P.mass * k_t1) • holderPhi1 p k_t3 ψ_t -
          (P.mass * κ_t) •
            ((dotProduct e_b e_b) ^ ((1 - p) / p) •
                (reflectionPerturbMatrix e_b ((p - 1) / p) *ᵥ e_v) + e_v) +
          forceDistEsoErr (φ_D t) (φHat_D t) := by
  rcases heso with ⟨hbHat, hvHat, hφHat, hvHat_eq, hφHat_eq⟩
  refine ⟨hasDerivAt_transPosEsoErr hb hbHat, hv.sub hvHat, ?_, ?_⟩
  · refine (hφ_D.sub hφHat).congr_deriv ?_; rw [hφHat_eq, neg_smul]; abel
  · rw [smul_sub, hdyn, hvHat_eq, forceDistEsoErr_def, neg_smul]; abel

/-- Trajectory-level right-derivative predicate for
`\eqref{eqn:Translational ESO Error Dynamics}`. -/
def HasTranslationalEsoErrorDerivWithinAt (mass p k_t1 k_t2 k_t3 κ_t : ℝ)
    (e_b e_v e_φ : ℝ → Fin 3 → ℝ) (φ_D' : Fin 3 → ℝ) (s : Set ℝ) (t : ℝ) : Prop :=
  let ψ_t := transEsoPsi p κ_t (e_b t) (e_v t)
  HasDerivWithinAt e_b (e_v t) s t ∧
    HasDerivWithinAt e_v
      (-k_t1 • holderPhi1 p k_t3 ψ_t -
        κ_t • ((dotProduct (e_b t) (e_b t)) ^ ((1 - p) / p) •
          (reflectionPerturbMatrix (e_b t) ((p - 1) / p) *ᵥ e_v t) + e_v t) +
        mass⁻¹ • e_φ t) s t ∧
    HasDerivWithinAt e_φ (-(mass * k_t2) • holderPhi2 p k_t3 ψ_t + φ_D') s t

theorem hasTranslationalEsoErrorDerivWithinAt_iff {mass p k_t1 k_t2 k_t3 κ_t : ℝ}
    {e_b e_v e_φ : ℝ → Fin 3 → ℝ} {φ_D' : Fin 3 → ℝ} {s : Set ℝ} {t : ℝ} :
    HasTranslationalEsoErrorDerivWithinAt mass p k_t1 k_t2 k_t3 κ_t e_b e_v e_φ φ_D' s t ↔
      let ψ_t := transEsoPsi p κ_t (e_b t) (e_v t)
      HasDerivWithinAt e_b (e_v t) s t ∧
        HasDerivWithinAt e_v (-k_t1 • holderPhi1 p k_t3 ψ_t -
          κ_t • ((dotProduct (e_b t) (e_b t)) ^ ((1 - p) / p) •
            (reflectionPerturbMatrix (e_b t) ((p - 1) / p) *ᵥ e_v t) + e_v t) +
          mass⁻¹ • e_φ t) s t ∧
        HasDerivWithinAt e_φ (-(mass * k_t2) • holderPhi2 p k_t3 ψ_t + φ_D') s t := by rfl

theorem hasTranslationalEsoErrorDerivWithinAt_of_plant {P : RotorcraftParams}
    (hm : 0 < P.mass) {p k_t1 k_t2 k_t3 κ_t : ℝ}
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {b v : ℝ → Fin 3 → ℝ} {f : ℝ → ℝ}
    {φ_D bHat vHat φHat_D : ℝ → Fin 3 → ℝ} {v' φ_D' vHat' φHat_D' : Fin 3 → ℝ}
    {s : Set ℝ} {t : ℝ}
    (hb : HasDerivAt b (v t) t) (hv : HasDerivAt v v' t) (hφ_D : HasDerivAt φ_D φ_D' t)
    (hdyn : P.mass • v' = (P.mass * P.gravity) • e3Vec - f t • (R t *ᵥ e3Vec) + φ_D t)
    (heso : HasTranslationalEsoAt P p k_t1 k_t2 k_t3 κ_t R b v f
      bHat vHat φHat_D vHat' φHat_D' t) :
    HasTranslationalEsoErrorDerivWithinAt P.mass p k_t1 k_t2 k_t3 κ_t
      (fun τ => transPosEsoErr (b τ) (bHat τ))
      (fun τ => transVelEsoErr (v τ) (vHat τ))
      (fun τ => forceDistEsoErr (φ_D τ) (φHat_D τ)) φ_D' s t := by
  obtain ⟨hd_eb, hd_ev, hd_eφ, hmv⟩ := translational_eso_error_dynamics hb hv hφ_D hdyn heso
  refine ⟨hd_eb.hasDerivWithinAt, hd_ev.hasDerivWithinAt.congr_deriv ?_, hd_eφ.hasDerivWithinAt⟩
  ext i
  have hi := congrFun hmv i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  field_simp [hm.ne']
  linarith

/-- **Simplified `ψ_t` derivative (`\eqref{eqn:Translational ESO Error Dynamics 1}`)**: away from
`e_b t = 0`, $\dot{\psi}_t = -k_{t1} \phi_1(\psi_t) + m^{-1} e_\varphi$. -/
theorem hasDerivWithinAt_transEsoPsi_of_ne_zero {mass p k_t1 k_t2 k_t3 κ_t : ℝ}
    {e_b e_v e_φ : ℝ → Fin 3 → ℝ} {φ_D' : Fin 3 → ℝ} {s : Set ℝ} {t : ℝ}
    (herr : HasTranslationalEsoErrorDerivWithinAt mass p k_t1 k_t2 k_t3 κ_t e_b e_v e_φ φ_D' s t)
    (heb_ne : e_b t ≠ 0) :
    HasDerivWithinAt (fun τ => transEsoPsi p κ_t (e_b τ) (e_v τ))
      (-k_t1 • holderPhi1 p k_t3 (transEsoPsi p κ_t (e_b t) (e_v t)) + mass⁻¹ • e_φ t) s t := by
  rcases herr with ⟨hd_eb, hd_ev, _⟩
  have hd_pow := hasDerivWithinAt_dotProduct_rpow_neg_smul ((p - 1) / p) hd_eb heb_ne
  rw [show -((p - 1) / p) = (1 - p) / p by ring] at hd_pow
  change HasDerivWithinAt
    (fun τ => e_v τ + κ_t • (e_b τ + (dotProduct (e_b τ) (e_b τ)) ^ ((1 - p) / p) • e_b τ)) _ s t
  refine (hd_ev.add ((hd_eb.add hd_pow).const_smul κ_t)).congr_deriv ?_
  rw [smul_add, smul_add]; abel

/-- Scaled disturbance error derivative `(m⁻¹ • e_φ)' = -k_t2 • φ_2(ψ_t) + m⁻¹ • φ_D'`. -/
theorem hasDerivWithinAt_inv_mass_smul_ePhi {mass p k_t1 k_t2 k_t3 κ_t : ℝ} (hm : 0 < mass)
    {e_b e_v e_φ : ℝ → Fin 3 → ℝ} {φ_D' : Fin 3 → ℝ} {s : Set ℝ} {t : ℝ}
    (herr : HasTranslationalEsoErrorDerivWithinAt mass p k_t1 k_t2 k_t3 κ_t
      e_b e_v e_φ φ_D' s t) :
    HasDerivWithinAt (fun τ => mass⁻¹ • e_φ τ)
      (-k_t2 • holderPhi2 p k_t3 (transEsoPsi p κ_t (e_b t) (e_v t)) + mass⁻¹ • φ_D') s t := by
  refine (herr.2.2.const_smul mass⁻¹).congr_deriv ?_
  rw [smul_add, neg_smul, smul_neg, smul_smul, inv_mul_cancel_left₀ hm.ne', neg_smul]

/-- Translational ESO Lyapunov candidate
$V_t = \zeta_t^\top \mathcal{P}_t \zeta_t + e_b^\top e_b$
(`\eqref{eqn:Lyapunov Translational ESO}`). -/
noncomputable def transEsoLyapunov (p k_t3 κ_t mass : ℝ) (P_t : Matrix (Fin 2) (Fin 2) ℝ)
    (e_b e_v e_φ : Fin 3 → ℝ) : ℝ :=
  diffLyapunov p k_t3 P_t (transEsoPsi p κ_t e_b e_v) (mass⁻¹ • e_φ) + dotProduct e_b e_b

theorem transEsoLyapunov_def (p k_t3 κ_t mass : ℝ) (P_t : Matrix (Fin 2) (Fin 2) ℝ)
    (e_b e_v e_φ : Fin 3 → ℝ) :
    transEsoLyapunov p k_t3 κ_t mass P_t e_b e_v e_φ =
      diffLyapunov p k_t3 P_t (transEsoPsi p κ_t e_b e_v) (mass⁻¹ • e_φ) +
        dotProduct e_b e_b := by rfl

@[simp] theorem transEsoLyapunov_zero (p k_t3 κ_t mass : ℝ) (P_t : Matrix (Fin 2) (Fin 2) ℝ) :
    transEsoLyapunov p k_t3 κ_t mass P_t 0 0 0 = 0 := by simp [transEsoLyapunov_def]

/-- Continuity of `transEsoLyapunov` on `ℝ³ × ℝ³ × ℝ³` for `p ∈ (1, 2)`. -/
theorem continuous_transEsoLyapunov {p : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2) (k_t3 κ_t mass : ℝ)
    (P_t : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      transEsoLyapunov p k_t3 κ_t mass P_t z.1 z.2.1 z.2.2) := by
  have hc_psi : Continuous (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      transEsoPsi p κ_t z.1 z.2.1) :=
    (continuous_transEsoPsi (by linarith) hp₂ κ_t).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hc_phi : Continuous (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      mass⁻¹ • z.2.2) :=
    (continuous_const :
      Continuous fun _ : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) => mass⁻¹).smul
      (continuous_snd.comp continuous_snd)
  have hc_V0 := (continuous_diffLyapunov hp₁ k_t3 P_t).comp (hc_psi.prodMk hc_phi)
  have hc_eb : Continuous (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      dotProduct z.1 z.1) := by simp only [dotProduct]; fun_prop
  exact hc_V0.add hc_eb

/-- Positive definiteness `IsPosDefOn` of `transEsoLyapunov` on `ℝ³ × ℝ³ × ℝ³`. -/
theorem isPosDefOn_transEsoLyapunov {p k_t3 κ_t mass : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2)
    (hk_t3 : 0 < k_t3) (hm : 0 < mass) {P_t : Matrix (Fin 2) (Fin 2) ℝ} (hP_t : P_t.PosDef) :
    IsPosDefOn (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      transEsoLyapunov p k_t3 κ_t mass P_t z.1 z.2.1 z.2.2) univ := by
  refine ⟨(continuous_transEsoLyapunov hp₁ hp₂ k_t3 κ_t mass P_t).continuousOn,
    transEsoLyapunov_zero p k_t3 κ_t mass P_t, fun z _ hz => ?_⟩
  rw [transEsoLyapunov_def]
  have hV0_pd := isPosDefOn_diffLyapunov (n := 3) hp₁ hk_t3 hP_t
  have hV0_nn : 0 ≤ diffLyapunov p k_t3 P_t (transEsoPsi p κ_t z.1 z.2.1) (mass⁻¹ • z.2.2) :=
    hV0_pd.nonneg (z := (transEsoPsi p κ_t z.1 z.2.1, mass⁻¹ • z.2.2)) (mem_univ _)
  by_cases heb : z.1 = 0
  · have hpair_ne : (transEsoPsi p κ_t z.1 z.2.1, mass⁻¹ • z.2.2) ≠ 0 := by
      intro h0
      have hψ0 : transEsoPsi p κ_t z.1 z.2.1 = 0 := congrArg Prod.fst h0
      have hev : z.2.1 = 0 := by rwa [heb, transEsoPsi_zero_left] at hψ0
      have heφ : z.2.2 = 0 :=
        (smul_eq_zero.1 (congrArg Prod.snd h0)).resolve_left (inv_ne_zero hm.ne')
      exact hz (Prod.ext heb (Prod.ext hev heφ))
    have hpos : 0 < diffLyapunov p k_t3 P_t (transEsoPsi p κ_t z.1 z.2.1) (mass⁻¹ • z.2.2) :=
      hV0_pd.pos_of_ne_zero (z := (transEsoPsi p κ_t z.1 z.2.1, mass⁻¹ • z.2.2))
        (mem_univ _) hpair_ne
    rw [heb] at hpos ⊢; rw [dotProduct_zero, add_zero]; exact hpos
  · exact add_pos_of_nonneg_of_pos hV0_nn (dotProduct_self_pos_iff.2 heb)

/-- Disturbance-error bound
$e_\varphi^\top e_\varphi \le \frac{m^2}{\lambda_{\min}(\mathcal{P}_t)} V_t$. -/
theorem dotProduct_ePhi_le_transEsoLyapunov {p k_t3 κ_t mass : ℝ} (hm : 0 < mass)
    {P_t : Matrix (Fin 2) (Fin 2) ℝ} (hP_t : P_t.PosDef) (e_b e_v e_φ : Fin 3 → ℝ) :
    dotProduct e_φ e_φ ≤ (mass ^ 2 / hP_t.isHermitian.minEigenvalue) *
      transEsoLyapunov p k_t3 κ_t mass P_t e_b e_v e_φ := by
  have hPmin : 0 < hP_t.isHermitian.minEigenvalue := hP_t.minEigenvalue_pos
  have hlo := (diffLyapunov_bounds p k_t3 hP_t.isHermitian
    (transEsoPsi p κ_t e_b e_v) (mass⁻¹ • e_φ)).1
  rw [diffZeta_def, euclidNorm_sum_elim_sq, euclidNorm_sq, euclidNorm_sq] at hlo
  have hphi_nn : 0 ≤ dotProduct (holderPhi1 p k_t3 (transEsoPsi p κ_t e_b e_v))
      (holderPhi1 p k_t3 (transEsoPsi p κ_t e_b e_v)) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have heb_nn : 0 ≤ dotProduct e_b e_b := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hsmul : dotProduct (mass⁻¹ • e_φ) (mass⁻¹ • e_φ) = mass⁻¹ ^ 2 * dotProduct e_φ e_φ := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [hsmul] at hlo
  have h1 : hP_t.isHermitian.minEigenvalue * (mass⁻¹ ^ 2 * dotProduct e_φ e_φ) ≤
      transEsoLyapunov p k_t3 κ_t mass P_t e_b e_v e_φ := by
    rw [transEsoLyapunov_def]; nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (sq_nonneg mass) hPmin.le)
  have hid : (mass ^ 2 / hP_t.isHermitian.minEigenvalue) *
      (hP_t.isHermitian.minEigenvalue * (mass⁻¹ ^ 2 * dotProduct e_φ e_φ)) =
      dotProduct e_φ e_φ := by field_simp [hm.ne', hPmin.ne']
  rwa [hid] at h2

private def transEsoSingularSet (p κ_t t₀ : ℝ) (e_b e_v e_φ : ℝ → Fin 3 → ℝ) : Set ℝ :=
  {t | t₀ ≤ t ∧ ((e_b t = 0 ∧ e_v t ≠ 0) ∨ (e_b t = 0 ∧ e_v t = 0 ∧ e_φ t ≠ 0) ∨
    (e_b t ≠ 0 ∧ transEsoPsi p κ_t (e_b t) (e_v t) = 0 ∧ e_φ t ≠ 0))}

private theorem countable_transEsoSingularSet {mass p k_t1 k_t2 k_t3 κ_t t₀ : ℝ}
    (hm : 0 < mass) {e_b e_v e_φ φ_D' : ℝ → Fin 3 → ℝ}
    (herr : ∀ t ≥ t₀, HasTranslationalEsoErrorDerivWithinAt mass p k_t1 k_t2 k_t3 κ_t
      e_b e_v e_φ (φ_D' t) (Ici t) t) :
    (transEsoSingularSet p κ_t t₀ e_b e_v e_φ).Countable := by
  have hne_smul : ∀ {w : Fin 3 → ℝ}, w ≠ 0 → mass⁻¹ • w ≠ 0 :=
    fun hw h0 => hw ((smul_eq_zero.1 h0).resolve_left (inv_ne_zero hm.ne'))
  have hS1 : {t | t₀ ≤ t ∧ e_b t = 0 ∧ e_v t ≠ 0}.Countable :=
    countable_of_forall_right_isolated fun t ⟨ht₀, heb0, hev_ne⟩ => by
      obtain ⟨δ, hδ, hne⟩ :=
        exists_Ioo_ne_zero_of_hasDerivWithinAt_ne_zero heb0 (herr t ht₀).1 hev_ne
      exact ⟨δ, hδ, Set.disjoint_left.2 fun u hu ⟨_, hu0, _⟩ => hne u hu hu0⟩
  have hS2 : {t | t₀ ≤ t ∧ e_b t = 0 ∧ e_v t = 0 ∧ e_φ t ≠ 0}.Countable :=
    countable_of_forall_right_isolated fun t ⟨ht₀, heb0, hev0, heφ_ne⟩ => by
      have hd_ev : HasDerivWithinAt e_v (mass⁻¹ • e_φ t) (Ici t) t :=
        (herr t ht₀).2.1.congr_deriv (by simp [heb0, hev0])
      obtain ⟨δ, hδ, hne⟩ :=
        exists_Ioo_ne_zero_of_hasDerivWithinAt_ne_zero hev0 hd_ev (hne_smul heφ_ne)
      exact ⟨δ, hδ, Set.disjoint_left.2 fun u hu ⟨_, _, huv0, _⟩ => hne u hu huv0⟩
  have hS3 : {t | t₀ ≤ t ∧ e_b t ≠ 0 ∧ transEsoPsi p κ_t (e_b t) (e_v t) = 0 ∧
      e_φ t ≠ 0}.Countable :=
    countable_of_forall_right_isolated fun t ⟨ht₀, heb_ne, hψ0, heφ_ne⟩ => by
      have hd_ψ : HasDerivWithinAt (fun τ => transEsoPsi p κ_t (e_b τ) (e_v τ))
          (mass⁻¹ • e_φ t) (Ici t) t :=
        (hasDerivWithinAt_transEsoPsi_of_ne_zero (herr t ht₀) heb_ne).congr_deriv (by simp [hψ0])
      obtain ⟨δ, hδ, hne⟩ :=
        exists_Ioo_ne_zero_of_hasDerivWithinAt_ne_zero hψ0 hd_ψ (hne_smul heφ_ne)
      exact ⟨δ, hδ, Set.disjoint_left.2 fun u hu ⟨_, _, huψ0, _⟩ => hne u hu huψ0⟩
  refine ((hS1.union hS2).union hS3).mono fun t ht => ?_
  rcases ht with ⟨ht₀, h1 | h2 | h3⟩
  · exact Or.inl (Or.inl ⟨ht₀, h1⟩)
  · exact Or.inl (Or.inr ⟨ht₀, h2⟩)
  · exact Or.inr ⟨ht₀, h3⟩

private theorem hasDerivWithinAt_dotProduct_vec3 {g : ℝ → Fin 3 → ℝ} {g' : Fin 3 → ℝ}
    {s : Set ℝ} {t : ℝ} (hd : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun τ => dotProduct (g τ) (g τ)) (2 * dotProduct (g t) g') s t := by
  have hpi := hasDerivWithinAt_pi.1 hd
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      HasDerivWithinAt (fun τ => g τ i * g τ i) (2 * (g t i * g' i)) s t := by
    intro i _; convert (hpi i).mul (hpi i) using 1; ring
  convert HasDerivWithinAt.sum hterm using 1
  · ext τ; simp [dotProduct]
  · simp [dotProduct, Finset.mul_sum]

private theorem two_dotProduct_eb_ev_le {p κ_t : ℝ} (hp₁ : 1 < p) {e_b : Fin 3 → ℝ}
    (heb_ne : e_b ≠ 0) (e_v : Fin 3 → ℝ) :
    2 * dotProduct e_b e_v ≤
      dotProduct (transEsoPsi p κ_t e_b e_v) (transEsoPsi p κ_t e_b e_v) -
        (2 * κ_t - 1) * dotProduct e_b e_b - 2 * κ_t * (dotProduct e_b e_b) ^ (1 / p) := by
  let ψ := transEsoPsi p κ_t e_b e_v
  have hs_pos : 0 < dotProduct e_b e_b := dotProduct_self_pos_iff.2 heb_ne
  have hp_ne : p ≠ 0 := by linarith
  have hev_eq : e_v = ψ - κ_t • e_b - (κ_t * (dotProduct e_b e_b) ^ ((1 - p) / p)) • e_b := by
    dsimp [ψ]; rw [transEsoPsi_def, smul_add, smul_smul]; abel
  have hrpow : (dotProduct e_b e_b) ^ ((1 - p) / p) * dotProduct e_b e_b =
      (dotProduct e_b e_b) ^ (1 / p) := by
    rw [show (1 : ℝ) / p = (1 - p) / p + 1 by rw [div_add_one hp_ne]; congr 1; ring,
      Real.rpow_add hs_pos, Real.rpow_one]
  have hdot : 2 * dotProduct e_b e_v =
      2 * dotProduct e_b ψ - 2 * κ_t * dotProduct e_b e_b -
        2 * κ_t * (dotProduct e_b e_b) ^ (1 / p) := by
    rw [hev_eq, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, mul_assoc κ_t, hrpow]; ring
  have hnn : 0 ≤ dotProduct (ψ - e_b) (ψ - e_b) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm ψ e_b] at hnn
  linarith

private theorem exists_hasDerivWithinAt_transEsoLyapunov_perturbed_off_singular
    {mass p k_t1 k_t2 k_t3 κ_t t₀ φDotBar : ℝ} {Q_t : Matrix (Fin 2) (Fin 2) ℝ}
    (hm : 0 < mass) (hg : IsTranslationalEsoGains p k_t1 k_t2 k_t3 κ_t Q_t)
    {e_b e_v e_φ φ_D' : ℝ → Fin 3 → ℝ}
    (herr : ∀ t ≥ t₀, HasTranslationalEsoErrorDerivWithinAt mass p k_t1 k_t2 k_t3 κ_t
      e_b e_v e_φ (φ_D' t) (Ici t) t)
    (hφ_bd : ∀ t ≥ t₀, euclidNorm (φ_D' t) ≤ φDotBar) :
    let P_t := lyapunovSol2 k_t1 k_t2 Q_t
    let hP_t := hg.posDef_Pt
    ∃ v' : ℝ → ℝ, ∀ t ≥ t₀,
      (e_b t, e_v t, e_φ t) ≠ 0 →
      t ∉ transEsoSingularSet p κ_t t₀ e_b e_v e_φ →
      HasDerivWithinAt (fun τ => transEsoLyapunov p k_t3 κ_t mass P_t (e_b τ) (e_v τ) (e_φ τ))
          (v' t) (Ici t) t ∧
        v' t ≤
          -(min (diffGamma1 k_t3 hP_t.isHermitian hg.posDef_Qt.isHermitian -
              1 / (k_t3 ^ 2 * hP_t.isHermitian.minEigenvalue) -
              (if φDotBar = 0 then 0
               else hP_t.isHermitian.maxEigenvalue / hP_t.isHermitian.minEigenvalue))
              (2 * κ_t - 1)) *
            transEsoLyapunov p k_t3 κ_t mass P_t (e_b t) (e_v t) (e_φ t) -
          transEsoGamma2 p κ_t hP_t.isHermitian hg.posDef_Qt.isHermitian *
            transEsoLyapunov p k_t3 κ_t mass P_t (e_b t) (e_v t) (e_φ t) ^ (1 / p) +
          hP_t.isHermitian.maxEigenvalue * (mass⁻¹ * φDotBar) ^ 2 := by
  let P_t := lyapunovSol2 k_t1 k_t2 Q_t
  have hP_t : P_t.PosDef := hg.posDef_Pt
  have hQ_t : Q_t.PosDef := hg.posDef_Qt
  have hLyap : (companionMatrix2 k_t1 k_t2)ᵀ * P_t + P_t * companionMatrix2 k_t1 k_t2 = -Q_t :=
    (lyapunovEq2_iff_eq_lyapunovSol2 hg.k_t1_pos.ne' hg.k_t2_pos.ne'
      (Matrix.isHermitian_iff_isSymm.1 hQ_t.isHermitian)
      (isSymm_lyapunovSol2 k_t1 k_t2 Q_t)).2 rfl
  let ψ_fn : ℝ → Fin 3 → ℝ := fun τ => transEsoPsi p κ_t (e_b τ) (e_v τ)
  let v₀' : ℝ → ℝ := fun t =>
    if ψ_fn t = 0 then 0
    else -dotProduct (diffZeta p k_t3 (ψ_fn t) (mass⁻¹ • e_φ t))
        ((augmentMatrix2 3 Q_t * diffDiagJacobian p k_t3 (ψ_fn t)) *ᵥ
          diffZeta p k_t3 (ψ_fn t) (mass⁻¹ • e_φ t)) +
      2 * dotProduct (diffZeta p k_t3 (ψ_fn t) (mass⁻¹ • e_φ t))
        (augmentMatrix2 3 P_t *ᵥ
          Sum.elim (holderPhi1Jacobian p k_t3 (ψ_fn t) *ᵥ (0 : Fin 3 → ℝ))
            (mass⁻¹ • φ_D' t))
  refine ⟨fun t => v₀' t + 2 * dotProduct (e_b t) (e_v t), fun t ht hne htS => ?_⟩
  have heb_ne : e_b t ≠ 0 := by
    intro heb0
    have hev0 : e_v t = 0 := by
      by_contra hne_v; exact htS ⟨ht, Or.inl ⟨heb0, hne_v⟩⟩
    have heφ0 : e_φ t = 0 := by
      by_contra hne_φ; exact htS ⟨ht, Or.inr (Or.inl ⟨heb0, hev0, hne_φ⟩)⟩
    exact hne (Prod.ext heb0 (Prod.ext hev0 heφ0))
  have hd_ψ := hasDerivWithinAt_transEsoPsi_of_ne_zero (herr t ht) heb_ne
  have hd_eφ := hasDerivWithinAt_inv_mass_smul_ePhi hm (herr t ht)
  have hd_eb2 := hasDerivWithinAt_dotProduct_vec3 (herr t ht).1
  let V₀ := diffLyapunov p k_t3 P_t (ψ_fn t) (mass⁻¹ • e_φ t)
  have hV₀_nn : 0 ≤ V₀ :=
    (isPosDefOn_diffLyapunov (n := 3) hg.one_lt_p hg.k_t3_pos hP_t).nonneg
      (z := (ψ_fn t, mass⁻¹ • e_φ t)) (mem_univ _)
  have heb_nn : 0 ≤ dotProduct (e_b t) (e_b t) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hPmin : 0 < hP_t.isHermitian.minEigenvalue := hP_t.minEigenvalue_pos
  have hPmax : 0 < hP_t.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hPmin hP_t.isHermitian.minEigenvalue_le_maxEigenvalue
  have hψ_le_V₀ : dotProduct (ψ_fn t) (ψ_fn t) ≤
      (1 / (k_t3 ^ 2 * hP_t.isHermitian.minEigenvalue)) * V₀ := by
    have hsq := sq_mul_dotProduct_le_diffLyapunov hg.one_lt_p hg.k_t3_pos.le hP_t
      (ψ_fn t) (mass⁻¹ • e_φ t)
    have hden_pos : 0 < k_t3 ^ 2 * hP_t.isHermitian.minEigenvalue :=
      mul_pos (sq_pos_of_pos hg.k_t3_pos) hPmin
    rw [one_div_mul_eq_div, le_div_iff₀ hden_pos, mul_comm]; exact hsq
  have hd_and_bd_V₀ : HasDerivWithinAt
      (fun τ => diffLyapunov p k_t3 P_t (ψ_fn τ) (mass⁻¹ • e_φ τ)) (v₀' t) (Ici t) t ∧
      v₀' t ≤ -(diffGamma1 k_t3 hP_t.isHermitian hQ_t.isHermitian -
          (if φDotBar = 0 then 0
           else hP_t.isHermitian.maxEigenvalue / hP_t.isHermitian.minEigenvalue)) * V₀ -
        diffGamma2 p hP_t.isHermitian hQ_t.isHermitian * V₀ ^ (1 / p) +
        hP_t.isHermitian.maxEigenvalue * (mass⁻¹ * φDotBar) ^ 2 := by
    by_cases hψ0 : ψ_fn t = 0
    · have heφ0 : e_φ t = 0 := by
        by_contra hne_φ; exact htS ⟨ht, Or.inr (Or.inr ⟨heb_ne, hψ0, hne_φ⟩)⟩
      have heφ_smul0 : mass⁻¹ • e_φ t = 0 := by rw [heφ0, smul_zero]
      simp only [v₀', hψ0, ↓reduceIte]
      refine ⟨hasDerivWithinAt_diffLyapunov_zero_of_eq_zero hg.one_lt_p hg.p_lt_two k_t3 hP_t
        hψ0 heφ_smul0 hd_ψ hd_eφ, ?_⟩
      have hV₀_zero : V₀ = 0 := by dsimp [V₀]; rw [hψ0, heφ_smul0, diffLyapunov_zero]
      have hp_ne : (1 : ℝ) / p ≠ 0 := one_div_ne_zero (by linarith [hg.one_lt_p])
      rw [hV₀_zero, Real.zero_rpow hp_ne, mul_zero, mul_zero, sub_zero, zero_add]; positivity
    · simp only [v₀', hψ0, ↓reduceIte]
      refine ⟨hasDerivWithinAt_diffLyapunov_perturbed_of_ne_zero (δ₁ := 0)
        (δ₂ := mass⁻¹ • φ_D' t) hg.one_lt_p (Matrix.isHermitian_iff_isSymm.1 hP_t.isHermitian)
        hLyap hψ0 (by simpa [ψ_fn] using hd_ψ) hd_eφ, ?_⟩
      have hmain := neg_dotProduct_mul_diffDiagJacobian_le hg.one_lt_p hg.k_t3_pos hP_t hQ_t
        hψ0 (mass⁻¹ • e_φ t)
      let ζ := diffZeta p k_t3 (ψ_fn t) (mass⁻¹ • e_φ t)
      let δ : Fin 3 ⊕ Fin 3 → ℝ :=
        Sum.elim (holderPhi1Jacobian p k_t3 (ψ_fn t) *ᵥ (0 : Fin 3 → ℝ)) (mass⁻¹ • φ_D' t)
      have hδ_norm : euclidNorm δ ≤ mass⁻¹ * φDotBar := by
        have hδ_sq : euclidNorm δ ^ 2 = (mass⁻¹ * euclidNorm (φ_D' t)) ^ 2 := by
          dsimp [δ]; rw [Matrix.mulVec_zero, euclidNorm_sum_elim_sq, euclidNorm_zero,
            euclidNorm_smul, abs_of_pos (inv_pos.2 hm)]; ring
        have h1 : euclidNorm δ = mass⁻¹ * euclidNorm (φ_D' t) := by
          nlinarith [euclidNorm_nonneg δ,
            mul_nonneg (inv_pos.2 hm).le (euclidNorm_nonneg (φ_D' t)), hδ_sq]
        rw [h1]; exact mul_le_mul_of_nonneg_left (hφ_bd t ht) (inv_pos.2 hm).le
      by_cases hφ0 : φDotBar = 0
      · have hφt0 : φ_D' t = 0 :=
          euclidNorm_eq_zero_iff.1
            (le_antisymm (by simpa [hφ0] using hφ_bd t ht) (euclidNorm_nonneg _))
        have hδ0 : δ = 0 := by
          dsimp [δ]; rw [hφt0, smul_zero, Matrix.mulVec_zero]; ext x; cases x <;> rfl
        simp only [hφ0, ↓reduceIte, sub_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero]
        have hpert0 : 2 * dotProduct ζ (augmentMatrix2 3 P_t *ᵥ δ) = 0 := by
          rw [hδ0, Matrix.mulVec_zero, dotProduct_zero, mul_zero]
        dsimp [ζ, δ] at hpert0; linarith
      · simp only [hφ0, ↓reduceIte]
        have hP_aug := posDef_augmentMatrix2 3 hP_t
        have hcs := abs_dotProduct_mulVec_le_maxEigenvalue hP_aug ζ δ
        rw [maxEigenvalue_augmentMatrix2 3 hP_t.isHermitian] at hcs
        have hle_abs := (le_abs_self _).trans hcs
        have hpert_le : 2 * dotProduct ζ (augmentMatrix2 3 P_t *ᵥ δ) ≤
            hP_t.isHermitian.maxEigenvalue * euclidNorm ζ ^ 2 +
              hP_t.isHermitian.maxEigenvalue * (mass⁻¹ * φDotBar) ^ 2 := by
          have h2 : 2 * (hP_t.isHermitian.maxEigenvalue * euclidNorm ζ * euclidNorm δ) ≤
              hP_t.isHermitian.maxEigenvalue * euclidNorm ζ ^ 2 +
                hP_t.isHermitian.maxEigenvalue * euclidNorm δ ^ 2 := by
            nlinarith [sq_nonneg (euclidNorm ζ - euclidNorm δ), hPmax]
          have hδ_sq_le := pow_le_pow_left₀ (euclidNorm_nonneg δ) hδ_norm 2
          nlinarith
        have hζ_le_V₀ : euclidNorm ζ ^ 2 ≤ V₀ / hP_t.isHermitian.minEigenvalue := by
          rw [le_div_iff₀ hPmin, mul_comm]
          exact (diffLyapunov_bounds p k_t3 hP_t.isHermitian (ψ_fn t) (mass⁻¹ • e_φ t)).1
        have hmul_V₀ : hP_t.isHermitian.maxEigenvalue * euclidNorm ζ ^ 2 ≤
            (hP_t.isHermitian.maxEigenvalue / hP_t.isHermitian.minEigenvalue) * V₀ := by
          calc
            hP_t.isHermitian.maxEigenvalue * euclidNorm ζ ^ 2 ≤
                hP_t.isHermitian.maxEigenvalue * (V₀ / hP_t.isHermitian.minEigenvalue) :=
              mul_le_mul_of_nonneg_left hζ_le_V₀ hPmax.le
            _ = (hP_t.isHermitian.maxEigenvalue / hP_t.isHermitian.minEigenvalue) * V₀ := by ring
        dsimp [ζ, δ] at hpert_le; linarith
  have hd_Vt : HasDerivWithinAt
      (fun τ => transEsoLyapunov p k_t3 κ_t mass P_t (e_b τ) (e_v τ) (e_φ τ))
      (v₀' t + 2 * dotProduct (e_b t) (e_v t)) (Ici t) t := by
    simp_rw [transEsoLyapunov_def]; exact hd_and_bd_V₀.1.add hd_eb2
  refine ⟨hd_Vt, ?_⟩
  have heb_ineq := two_dotProduct_eb_ev_le (κ_t := κ_t) hg.one_lt_p heb_ne (e_v t)
  let c₁ := min (diffGamma1 k_t3 hP_t.isHermitian hQ_t.isHermitian -
      1 / (k_t3 ^ 2 * hP_t.isHermitian.minEigenvalue) -
      (if φDotBar = 0 then 0
       else hP_t.isHermitian.maxEigenvalue / hP_t.isHermitian.minEigenvalue)) (2 * κ_t - 1)
  let c₂ := transEsoGamma2 p κ_t hP_t.isHermitian hQ_t.isHermitian
  have hc₂_pos : 0 < c₂ := transEsoGamma2_pos hg
  have hc₂_le1 : c₂ ≤ diffGamma2 p hP_t.isHermitian hQ_t.isHermitian := by
    dsimp [c₂]; rw [transEsoGamma2_def]; exact min_le_left _ _
  have hc₂_le2 : c₂ ≤ 2 * κ_t := by
    dsimp [c₂]; rw [transEsoGamma2_def]; exact min_le_right _ _
  have hrpow_sub := rpow_inv_add_ge_of_one_lt hV₀_nn heb_nn hg.one_lt_p
  rw [transEsoLyapunov_def]
  dsimp only [ψ_fn, V₀, P_t] at hd_and_bd_V₀ hψ_le_V₀ hV₀_nn hrpow_sub hc₂_le1 ⊢
  nlinarith [hd_and_bd_V₀.2, hψ_le_V₀, heb_ineq,
    mul_le_mul_of_nonneg_left hrpow_sub hc₂_pos.le,
    mul_le_mul_of_nonneg_right (min_le_left _ _ : c₁ ≤ _) hV₀_nn,
    mul_le_mul_of_nonneg_right (min_le_right _ _ : c₁ ≤ 2 * κ_t - 1) heb_nn,
    mul_le_mul_of_nonneg_right hc₂_le1 (Real.rpow_nonneg hV₀_nn (1 / p)),
    mul_le_mul_of_nonneg_right hc₂_le2 (Real.rpow_nonneg heb_nn (1 / p))]

/-- Unified off-countable right-derivative and FFTS dissipation bound for `transEsoLyapunov`
(holding at **all** `t ≥ t₀` outside a countable set `S_t`, including equilibrium visits
`(e_b t, e_v t, e_φ t) = 0`, for direct coupling in Theorem 4). -/
theorem exists_hasDerivWithinAt_transEsoLyapunov_off_countable
    {mass p k_t1 k_t2 k_t3 κ_t t₀ : ℝ} {Q_t : Matrix (Fin 2) (Fin 2) ℝ}
    (hm : 0 < mass) (hg : IsTranslationalEsoGains p k_t1 k_t2 k_t3 κ_t Q_t)
    {e_b e_v e_φ : ℝ → Fin 3 → ℝ}
    (heb_cont : ContinuousOn e_b (Ici t₀)) (hev_cont : ContinuousOn e_v (Ici t₀))
    (heφ_cont : ContinuousOn e_φ (Ici t₀))
    (herr : ∀ t ≥ t₀, HasTranslationalEsoErrorDerivWithinAt mass p k_t1 k_t2 k_t3 κ_t
      e_b e_v e_φ 0 (Ici t) t) :
    let P_t := lyapunovSol2 k_t1 k_t2 Q_t
    let hP_t := hg.posDef_Pt
    ∃ (S_t : Set ℝ) (v_t' : ℝ → ℝ), S_t.Countable ∧
      ∀ t ≥ t₀, t ∉ S_t →
        HasDerivWithinAt (fun τ => transEsoLyapunov p k_t3 κ_t mass P_t (e_b τ) (e_v τ) (e_φ τ))
          (v_t' t) (Ici t) t ∧
        v_t' t ≤ -transEsoGamma1 k_t3 κ_t hP_t.isHermitian hg.posDef_Qt.isHermitian *
            transEsoLyapunov p k_t3 κ_t mass P_t (e_b t) (e_v t) (e_φ t) -
          transEsoGamma2 p κ_t hP_t.isHermitian hg.posDef_Qt.isHermitian *
            transEsoLyapunov p k_t3 κ_t mass P_t (e_b t) (e_v t) (e_φ t) ^ (1 / p) := by
  let P_t := lyapunovSol2 k_t1 k_t2 Q_t
  have hP_t : P_t.PosDef := hg.posDef_Pt
  have hpd := isPosDefOn_transEsoLyapunov (κ_t := κ_t) hg.one_lt_p hg.p_lt_two hg.k_t3_pos hm hP_t
  let V_fn : ℝ → ℝ := fun τ => transEsoLyapunov p k_t3 κ_t mass P_t (e_b τ) (e_v τ) (e_φ τ)
  have hV_cont : ContinuousOn V_fn (Ici t₀) :=
    hpd.continuousOn.comp (heb_cont.prodMk (hev_cont.prodMk heφ_cont)) fun _ _ => mem_univ _
  obtain ⟨v', hv'⟩ := exists_hasDerivWithinAt_transEsoLyapunov_perturbed_off_singular
    (φDotBar := 0) (φ_D' := fun _ => 0) hm hg herr (fun _ _ => by simp)
  let S_t := transEsoSingularSet p κ_t t₀ e_b e_v e_φ
  have hS_cnt : S_t.Countable := countable_transEsoSingularSet (φ_D' := fun _ => 0) hm herr
  refine ⟨S_t, fun t => if (e_b t, e_v t, e_φ t) = 0 then 0 else v' t, hS_cnt,
    fun t ht htS => ?_⟩
  by_cases hz0 : (e_b t, e_v t, e_φ t) = 0
  · simp only [hz0, ↓reduceIte]
    have hVt0 : V_fn t = 0 := (hpd.eq_zero_iff (mem_univ _)).2 hz0
    have hd0 : HasDerivWithinAt V_fn 0 (Ici t) t := by
      refine hasDerivWithinAt_zero_of_pos_deriv_le_off_countable (w' := v') (g := fun _ => 0)
        ht hS_cnt hV_cont (fun s _ => hpd.nonneg (z := (e_b s, e_v s, e_φ s)) (mem_univ _))
        hVt0 continuousWithinAt_const rfl
        (fun s hs hVs hsS => (hv' s (ht.trans hs.le)
          (fun h0 => hVs.ne' ((hpd.eq_zero_iff (mem_univ _)).2 h0)) hsS).1)
        (fun s hs hVs hsS => ?_)
      have hbd : v' s ≤ -transEsoGamma1 k_t3 κ_t hP_t.isHermitian hg.posDef_Qt.isHermitian *
          V_fn s - transEsoGamma2 p κ_t hP_t.isHermitian hg.posDef_Qt.isHermitian *
          V_fn s ^ (1 / p) := by
        simpa [transEsoGamma1_def, V_fn] using (hv' s (ht.trans hs.le)
          (fun h0 => hVs.ne' ((hpd.eq_zero_iff (mem_univ _)).2 h0)) hsS).2
      nlinarith [transEsoGamma1_pos hg, transEsoGamma2_pos hg, hVs,
        Real.rpow_pos_of_pos hVs (1 / p)]
    refine ⟨hd0, ?_⟩
    have hp_ne : (1 : ℝ) / p ≠ 0 := one_div_ne_zero (by linarith [hg.one_lt_p])
    change (0 : ℝ) ≤ -transEsoGamma1 k_t3 κ_t hP_t.isHermitian hg.posDef_Qt.isHermitian * V_fn t -
      transEsoGamma2 p κ_t hP_t.isHermitian hg.posDef_Qt.isHermitian * V_fn t ^ (1 / p)
    rw [hVt0, Real.zero_rpow hp_ne, mul_zero, mul_zero, sub_self]
  · simp only [hz0, ↓reduceIte]
    exact ⟨(hv' t ht hz0 htS).1, by simpa [transEsoGamma1_def] using (hv' t ht hz0 htS).2⟩

/-- **Theorem 2, Part 2**: fast finite-time
stability of `\eqref{eqn:Translational ESO Error Dynamics}` at `(0, 0, 0)` when `φ_D' = 0` and
`IsTranslationalEsoGains` holds. -/
theorem translational_eso_ffts {mass p k_t1 k_t2 k_t3 κ_t t₀ : ℝ}
    {Q_t : Matrix (Fin 2) (Fin 2) ℝ} (hm : 0 < mass)
    (hg : IsTranslationalEsoGains p k_t1 k_t2 k_t3 κ_t Q_t)
    {e_b e_v e_φ : ℝ → Fin 3 → ℝ}
    (heb_cont : ContinuousOn e_b (Ici t₀)) (hev_cont : ContinuousOn e_v (Ici t₀))
    (heφ_cont : ContinuousOn e_φ (Ici t₀))
    (herr : ∀ t ≥ t₀, HasTranslationalEsoErrorDerivWithinAt mass p k_t1 k_t2 k_t3 κ_t
      e_b e_v e_φ 0 (Ici t) t) :
    let P_t := lyapunovSol2 k_t1 k_t2 Q_t
    let hP_t := hg.posDef_Pt
    ∃ T, 0 ≤ T ∧
      T ≤ fftsSettlingTimeBound (transEsoLyapunov p k_t3 κ_t mass P_t (e_b t₀) (e_v t₀) (e_φ t₀))
        (transEsoGamma1 k_t3 κ_t hP_t.isHermitian hg.posDef_Qt.isHermitian)
        (transEsoGamma2 p κ_t hP_t.isHermitian hg.posDef_Qt.isHermitian) (1 / p) ∧
      ∀ t ≥ t₀ + T, e_b t = 0 ∧ e_v t = 0 ∧ e_φ t = 0 := by
  let P_t := lyapunovSol2 k_t1 k_t2 Q_t
  have hP_t : P_t.PosDef := hg.posDef_Pt
  obtain ⟨S_t, v_t', hS_cnt, hv_t'⟩ :=
    exists_hasDerivWithinAt_transEsoLyapunov_off_countable hm hg heb_cont hev_cont heφ_cont herr
  have hα₁ : 1 / p < 1 := (div_lt_one (by linarith [hg.one_lt_p])).2 hg.one_lt_p
  obtain ⟨T, hT0, hT_le, hT_zero⟩ :=
    lyapunov_ffts_off_countable (x := fun t => (e_b t, e_v t, e_φ t))
      (isPosDefOn_transEsoLyapunov hg.one_lt_p hg.p_lt_two hg.k_t3_pos hm hP_t)
      (heb_cont.prodMk (hev_cont.prodMk heφ_cont)) (fun _ _ => mem_univ _)
      hS_cnt (transEsoGamma1_pos hg) (transEsoGamma2_pos hg) hα₁
      (fun t ht _ htS => (hv_t' t ht htS).1)
      (fun t ht _ htS => (hv_t' t ht htS).2)
  refine ⟨T, hT0, hT_le, fun t ht => ?_⟩
  have hz := hT_zero t ht
  exact ⟨congrArg Prod.fst hz, congrArg (Prod.fst ∘ Prod.snd) hz,
    congrArg (Prod.snd ∘ Prod.snd) hz⟩

/-- Closed-loop plant + observer formulation of Theorem 2. -/
theorem translational_eso_closed_loop_ffts {P : RotorcraftParams} (hm : 0 < P.mass)
    {p k_t1 k_t2 k_t3 κ_t t₀ : ℝ} {Q_t : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsTranslationalEsoGains p k_t1 k_t2 k_t3 κ_t Q_t)
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {b v : ℝ → Fin 3 → ℝ} {f : ℝ → ℝ}
    {φ_D bHat vHat φHat_D : ℝ → Fin 3 → ℝ}
    (hplant : ∀ t ≥ t₀, ∃ v' : Fin 3 → ℝ,
      HasDerivAt b (v t) t ∧ HasDerivAt v v' t ∧ HasDerivAt φ_D 0 t ∧
      P.mass • v' = (P.mass * P.gravity) • e3Vec - f t • (R t *ᵥ e3Vec) + φ_D t)
    (heso : ∀ t ≥ t₀, ∃ vHat' φHat_D' : Fin 3 → ℝ,
      HasTranslationalEsoAt P p k_t1 k_t2 k_t3 κ_t R b v f bHat vHat φHat_D vHat' φHat_D' t) :
    let P_t := lyapunovSol2 k_t1 k_t2 Q_t
    let hP_t := hg.posDef_Pt
    let e_b0 := transPosEsoErr (b t₀) (bHat t₀)
    let e_v0 := transVelEsoErr (v t₀) (vHat t₀)
    let e_φ0 := forceDistEsoErr (φ_D t₀) (φHat_D t₀)
    ∃ T, 0 ≤ T ∧
      T ≤ fftsSettlingTimeBound (transEsoLyapunov p k_t3 κ_t P.mass P_t e_b0 e_v0 e_φ0)
        (transEsoGamma1 k_t3 κ_t hP_t.isHermitian hg.posDef_Qt.isHermitian)
        (transEsoGamma2 p κ_t hP_t.isHermitian hg.posDef_Qt.isHermitian) (1 / p) ∧
      ∀ t ≥ t₀ + T,
        transPosEsoErr (b t) (bHat t) = 0 ∧
        transVelEsoErr (v t) (vHat t) = 0 ∧
        forceDistEsoErr (φ_D t) (φHat_D t) = 0 := by
  have herr_at : ∀ t ≥ t₀, ∃ ev' eφ' : Fin 3 → ℝ,
      HasDerivAt (fun s => transPosEsoErr (b s) (bHat s)) (transVelEsoErr (v t) (vHat t)) t ∧
      HasDerivAt (fun s => transVelEsoErr (v s) (vHat s)) ev' t ∧
      HasDerivAt (fun s => forceDistEsoErr (φ_D s) (φHat_D s)) eφ' t ∧
      HasTranslationalEsoErrorDerivWithinAt P.mass p k_t1 k_t2 k_t3 κ_t
        (fun τ => transPosEsoErr (b τ) (bHat τ))
        (fun τ => transVelEsoErr (v τ) (vHat τ))
        (fun τ => forceDistEsoErr (φ_D τ) (φHat_D τ)) 0 (Ici t) t := by
    intro t ht
    rcases hplant t ht with ⟨v', hb, hv, hφ, hdyn⟩
    rcases heso t ht with ⟨vHat', φHat_D', heso_t⟩
    obtain ⟨h1, h2, h3, _⟩ := translational_eso_error_dynamics hb hv hφ hdyn heso_t
    exact ⟨_, _, h1, h2, h3,
      hasTranslationalEsoErrorDerivWithinAt_of_plant hm hb hv hφ hdyn heso_t⟩
  exact translational_eso_ffts hm hg
    (fun t ht => (herr_at t ht).choose_spec.choose_spec.1.continuousAt.continuousWithinAt)
    (fun t ht => (herr_at t ht).choose_spec.choose_spec.2.1.continuousAt.continuousWithinAt)
    (fun t ht => (herr_at t ht).choose_spec.choose_spec.2.2.1.continuousAt.continuousWithinAt)
    (fun t ht => (herr_at t ht).choose_spec.choose_spec.2.2.2)

/-- Monotonicity of `pftsResidualBound` in the perturbation bound `η` (Remarks 2–3). -/
theorem pftsResidualBound_mono_eta {lam₁ lam₂ α η₁ η₂ θ₀ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hα₀ : 0 < α) (hθ₁ : θ₀ < 1)
    (hη₁ : 0 ≤ η₁) (hη : η₁ ≤ η₂) :
    pftsResidualBound lam₁ lam₂ α η₁ θ₀ ≤ pftsResidualBound lam₁ lam₂ α η₂ θ₀ := by
  have h1θ : 0 < 1 - θ₀ := sub_pos.2 hθ₁
  rw [pftsResidualBound_def, pftsResidualBound_def]
  exact min_le_min (div_le_div_of_nonneg_right hη (mul_pos h1θ hlam₁).le)
    (Real.rpow_le_rpow (div_nonneg hη₁ (mul_pos h1θ hlam₂).le)
      (div_le_div_of_nonneg_right hη (mul_pos h1θ hlam₂).le) (one_div_pos.2 hα₀).le)

/-- **Remark 2 (Time-varying force disturbance PFTS of translational ESO)**: when
`euclidNorm (φ_D' t) ≤ φDotBar` and `diffGamma1 k_t3 ... - 1 / (k_t3^2 * λ_min(P_t)) -
λ_max(P_t) / λ_min(P_t) > 0`, the translational ESO is PFTS with residual monotonic in
`φDotBar`. -/
theorem translational_eso_pfts_disturbance {mass p k_t1 k_t2 k_t3 κ_t t₀ φDotBar θ₀ : ℝ}
    {Q_t : Matrix (Fin 2) (Fin 2) ℝ} (hm : 0 < mass)
    (hg : IsTranslationalEsoGains p k_t1 k_t2 k_t3 κ_t Q_t)
    (hrob : 0 < diffGamma1 k_t3 hg.posDef_Pt.isHermitian hg.posDef_Qt.isHermitian -
      1 / (k_t3 ^ 2 * hg.posDef_Pt.isHermitian.minEigenvalue) -
      hg.posDef_Pt.isHermitian.maxEigenvalue / hg.posDef_Pt.isHermitian.minEigenvalue)
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1)
    {e_b e_v e_φ φ_D' : ℝ → Fin 3 → ℝ}
    (heb_cont : ContinuousOn e_b (Ici t₀)) (hev_cont : ContinuousOn e_v (Ici t₀))
    (heφ_cont : ContinuousOn e_φ (Ici t₀))
    (herr : ∀ t ≥ t₀, HasTranslationalEsoErrorDerivWithinAt mass p k_t1 k_t2 k_t3 κ_t
      e_b e_v e_φ (φ_D' t) (Ici t) t)
    (hφ_bd : ∀ t ≥ t₀, euclidNorm (φ_D' t) ≤ φDotBar) :
    let P_t := lyapunovSol2 k_t1 k_t2 Q_t
    let hP_t := hg.posDef_Pt
    let lam₁ := min (diffGamma1 k_t3 hP_t.isHermitian hg.posDef_Qt.isHermitian -
        1 / (k_t3 ^ 2 * hP_t.isHermitian.minEigenvalue) -
        hP_t.isHermitian.maxEigenvalue / hP_t.isHermitian.minEigenvalue) (2 * κ_t - 1)
    let lam₂ := transEsoGamma2 p κ_t hP_t.isHermitian hg.posDef_Qt.isHermitian
    let η := hP_t.isHermitian.maxEigenvalue * (mass⁻¹ * φDotBar) ^ 2
    ∃ T ∈ Icc t₀ (pftsSettlingTimeBound t₀
        (transEsoLyapunov p k_t3 κ_t mass P_t (e_b t₀) (e_v t₀) (e_φ t₀))
        lam₁ lam₂ (1 / p) θ₀),
      ∀ t ≥ T,
        transEsoLyapunov p k_t3 κ_t mass P_t (e_b t) (e_v t) (e_φ t) ≤
          pftsResidualBound lam₁ lam₂ (1 / p) η θ₀ := by
  let P_t := lyapunovSol2 k_t1 k_t2 Q_t
  have hP_t : P_t.PosDef := hg.posDef_Pt
  have hPmin : 0 < hP_t.isHermitian.minEigenvalue := hP_t.minEigenvalue_pos
  have hPmax : 0 < hP_t.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hPmin hP_t.isHermitian.minEigenvalue_le_maxEigenvalue
  let lam₁ := min (diffGamma1 k_t3 hP_t.isHermitian hg.posDef_Qt.isHermitian -
      1 / (k_t3 ^ 2 * hP_t.isHermitian.minEigenvalue) -
      hP_t.isHermitian.maxEigenvalue / hP_t.isHermitian.minEigenvalue) (2 * κ_t - 1)
  let lam₂ := transEsoGamma2 p κ_t hP_t.isHermitian hg.posDef_Qt.isHermitian
  let η := hP_t.isHermitian.maxEigenvalue * (mass⁻¹ * φDotBar) ^ 2
  obtain ⟨v', hv'⟩ :=
    exists_hasDerivWithinAt_transEsoLyapunov_perturbed_off_singular hm hg herr hφ_bd
  refine lyapunov_pfts_off_countable (x := fun t => (e_b t, e_v t, e_φ t))
    (isPosDefOn_transEsoLyapunov hg.one_lt_p hg.p_lt_two hg.k_t3_pos hm hP_t)
    (heb_cont.prodMk (hev_cont.prodMk heφ_cont)) (fun _ _ => mem_univ _)
    (countable_transEsoSingularSet hm herr) (lt_min hrob (by linarith [hg.half_lt_κ_t]))
    (transEsoGamma2_pos hg) (one_div_pos.2 (by linarith [hg.one_lt_p]))
    ((div_lt_one (by linarith [hg.one_lt_p])).2 hg.one_lt_p)
    (mul_nonneg hPmax.le (sq_nonneg _)) hθ₀ hθ₁
    (fun t ht hx htS => (hv' t ht hx htS).1) (fun t ht hx htS => ?_)
  have h := (hv' t ht hx htS).2
  have hV_nn : 0 ≤ transEsoLyapunov p k_t3 κ_t mass P_t (e_b t) (e_v t) (e_φ t) :=
    (isPosDefOn_transEsoLyapunov (κ_t := κ_t) hg.one_lt_p hg.p_lt_two hg.k_t3_pos hm hP_t).nonneg
      (z := (e_b t, e_v t, e_φ t)) (mem_univ _)
  have hlam_le : lam₁ ≤ min (diffGamma1 k_t3 hP_t.isHermitian hg.posDef_Qt.isHermitian -
      1 / (k_t3 ^ 2 * hP_t.isHermitian.minEigenvalue) -
      (if φDotBar = 0 then 0
       else hP_t.isHermitian.maxEigenvalue / hP_t.isHermitian.minEigenvalue)) (2 * κ_t - 1) := by
    dsimp [lam₁]; refine min_le_min ?_ le_rfl
    split_ifs; exacts [by linarith [div_pos hPmax hPmin], le_rfl]
  nlinarith [mul_le_mul_of_nonneg_right hlam_le hV_nn]

end Papers.arxiv_2306_08090
