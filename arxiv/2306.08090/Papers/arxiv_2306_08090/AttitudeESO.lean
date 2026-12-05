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
public import Papers.arxiv_2306_08090.MorseSO3

/-!
# Fast Finite-Time Stable Rotational Extended State Observer on $\mathrm{SO}(3)$

Under standard Lean axioms, this module formalizes Section V-B (Proposition 2, Theorem 3,
equilibrium set $S$, and Remark 2) of Wang, Hamrah, Sanyal, and Glauser (`arXiv:2306.08090v1`):
the rotational Hölder FFTS extended state observer on $\mathrm{SO}(3)$, closed-loop estimation
error dynamics, Morse–Lyapunov dissipation to the four-point equilibrium set $S$, stationary
counterexample to global equation `\eqref{eqn:Lyapunov Derivative Attitude ESO 4}`, Lyapunov
instability of the three non-identity critical equilibria, local FFTS on $\{V_a \le 3 K_3\}$,
almost-global FFTS on every sublevel $\{V_a \le c\}$ with $c < 2(K_2 + K_3)$, and practical
finite-time stability under bounded time-varying torque disturbances.
-/

public section

open Set Filter Topology Real Matrix

namespace Papers.arxiv_2306_08090

section Helpers

theorem mulVec_inv_mulVec_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosDef) (v : n → ℝ) : M⁻¹ *ᵥ (M *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).1 hM.isUnit),
    Matrix.one_mulVec]

theorem mulVec_mulVec_inv_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosDef) (v : n → ℝ) : M *ᵥ (M⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).1 hM.isUnit),
    Matrix.one_mulVec]

theorem inv_mulVec_eq_zero_iff_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosDef) {v : n → ℝ} : M⁻¹ *ᵥ v = 0 ↔ v = 0 :=
  ⟨fun h => by rw [← mulVec_mulVec_inv_of_posDef hM v, h, Matrix.mulVec_zero],
   fun h => by rw [h, Matrix.mulVec_zero]⟩

theorem euclidNorm_inv_mulVec_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.PosDef) (v : n → ℝ) :
    euclidNorm (M⁻¹ *ᵥ v) ≤ hM.isHermitian.minEigenvalue⁻¹ * euclidNorm v := by
  have h := hM.norm_toEuclideanLin_inv_le (WithLp.toLp 2 v)
  have hlin : M⁻¹.toEuclideanLin (WithLp.toLp 2 v) = WithLp.toLp 2 (M⁻¹ *ᵥ v) := rfl
  rwa [hlin, ← euclidNorm_def, ← euclidNorm_def] at h

theorem hasDerivWithinAt_mulVec_const {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) {u : ℝ → n → ℝ} {u' : n → ℝ} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun τ => A *ᵥ u τ) (A *ᵥ u') s t := by
  refine hasDerivWithinAt_pi.2 fun i => ?_
  convert HasDerivWithinAt.sum (u := Finset.univ)
    (fun j _ => ((hasDerivWithinAt_pi.1 hu) j).const_mul (A i j)) using 1
  · ext τ; simp [Matrix.mulVec, dotProduct]
  · simp [Matrix.mulVec, dotProduct]

theorem dotProduct_le_half_sum_sq {n : ℕ} (x y : Fin n → ℝ) :
    dotProduct x y ≤ (1 / 2) * dotProduct y y + (1 / 2) * dotProduct x x := by
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - y i)]

theorem hasDerivWithinAt_morseFunction (K : Fin 3 → ℝ)
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Ω : ℝ → Fin 3 → ℝ} {s : Set ℝ} {t : ℝ}
    (hR : HasDerivWithinAt R (R t * TauCeti.crossProductMatrix ℝ (Ω t)) s t) :
    HasDerivWithinAt (fun τ => morseFunction K (R τ)) (Ω t ⬝ᵥ morseGradVec K (R t)) s t := by
  have hRe := fun i j => (hasDerivWithinAt_pi.1 ((hasDerivWithinAt_pi.1 hR) i)) j
  have hd := ((((hasDerivWithinAt_const t s (1 : ℝ)).sub (hRe 0 0)).const_mul (K 0)).add
    (((hasDerivWithinAt_const t s (1 : ℝ)).sub (hRe 1 1)).const_mul (K 1))).add
    (((hasDerivWithinAt_const t s (1 : ℝ)).sub (hRe 2 2)).const_mul (K 2))
  refine (hd.congr (fun τ _ => morseFunction_eq K (R τ)) (morseFunction_eq K (R t))).congr_deriv ?_
  simp only [Fin.sum_univ_three, Matrix.mul_apply, TauCeti.crossProductMatrix_apply, dotProduct,
    morseGradVec_zero, morseGradVec_one, morseGradVec_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

theorem hasDerivWithinAt_morseGradVec (K : Fin 3 → ℝ)
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Ω : ℝ → Fin 3 → ℝ} {s : Set ℝ} {t : ℝ}
    (hR : HasDerivWithinAt R (R t * TauCeti.crossProductMatrix ℝ (Ω t)) s t) :
    HasDerivWithinAt (fun τ => morseGradVec K (R τ)) (morseGradDerivVec K (R t) (Ω t)) s t := by
  have hRe := fun i j => (hasDerivWithinAt_pi.1 ((hasDerivWithinAt_pi.1 hR) i)) j
  refine hasDerivWithinAt_pi.2 fun k => ?_
  fin_cases k <;> dsimp
  · refine ((((hRe 2 1).const_mul (K 2)).sub ((hRe 1 2).const_mul (K 1))).congr
      (fun τ _ => morseGradVec_zero K (R τ)) (morseGradVec_zero K (R t))).congr_deriv ?_
    simp [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply,
      morseGradDerivVec_zero]; ring
  · refine ((((hRe 0 2).const_mul (K 0)).sub ((hRe 2 0).const_mul (K 2))).congr
      (fun τ _ => morseGradVec_one K (R τ)) (morseGradVec_one K (R t))).congr_deriv ?_
    simp [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply,
      morseGradDerivVec_one]; ring
  · refine ((((hRe 1 0).const_mul (K 1)).sub ((hRe 0 1).const_mul (K 0))).congr
      (fun τ _ => morseGradVec_two K (R τ)) (morseGradVec_two K (R t))).congr_deriv ?_
    simp [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply,
      morseGradDerivVec_two]; ring

theorem continuous_rpow_dotProduct_smul {n : ℕ} {r : ℝ} (hr : -1 / 2 < r) :
    Continuous (fun x : Fin n → ℝ => (dotProduct x x) ^ r • x) := by
  rw [continuous_iff_continuousAt]; intro x₀
  have hcont_dot : Continuous (fun x : Fin n → ℝ => dotProduct x x) := by
    simp only [dotProduct]; fun_prop
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    rw [ContinuousAt, show (dotProduct (0 : Fin n → ℝ) 0) ^ r • (0 : Fin n → ℝ) = 0 by simp,
      tendsto_pi_nhds]; intro i
    have hr_pos : 0 < r + 1 / 2 := by linarith
    have hmaj : Tendsto (fun x : Fin n → ℝ => (dotProduct x x) ^ (r + 1 / 2)) (𝓝 0) (𝓝 0) := by
      have hc := ((hcont_dot.continuousAt (x := 0)).rpow_const (Or.inr hr_pos.le)).tendsto
      rwa [dotProduct_zero, Real.zero_rpow hr_pos.ne'] at hc
    refine squeeze_zero_norm (fun x => ?_) hmaj
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
    by_cases hx : x = 0
    · subst hx; simp only [dotProduct_zero, Pi.zero_apply, abs_zero, mul_zero]; positivity
    · have hpos : 0 < dotProduct x x := dotProduct_self_pos_iff.2 hx
      have hcoord : |x i| ≤ (dotProduct x x) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by
          simpa [dotProduct, sq] using
            Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i))
      rw [abs_of_pos (Real.rpow_pos_of_pos hpos r), Real.rpow_add hpos]
      exact mul_le_mul_of_nonneg_left hcoord (Real.rpow_pos_of_pos hpos r).le
  · exact (hcont_dot.continuousAt.rpow_const
      (Or.inl (dotProduct_self_pos_iff.2 hx₀).ne')).smul continuousAt_id

theorem continuous_morseFunction (K : Fin 3 → ℝ) : Continuous (morseFunction K) := by
  rw [show morseFunction K = fun R =>
    K 0 * (1 - R 0 0) + K 1 * (1 - R 1 1) + K 2 * (1 - R 2 2) from funext (morseFunction_eq K)]
  fun_prop

theorem continuous_morseGradVec (K : Fin 3 → ℝ) : Continuous (morseGradVec K) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · simp only [Fin.zero_eta, morseGradVec_zero]; fun_prop
  · simp only [Fin.mk_one, morseGradVec_one]; fun_prop
  · simp only [Fin.reduceFinMk, morseGradVec_two]; fun_prop

end Helpers

/-! ### Proposition 2: Rotational FFTS-ESO on `SO(3)` -/

section AttitudeESO

/-- Rotational ESO sliding variable
$\psi_a = e_\Omega + \kappa_a \bigl(e_R + (e_R^\top e_R)^{\frac{1-p}{p}} e_R\bigr)$. -/
noncomputable def attEsoPsi (p κ_a : ℝ) (K : Fin 3 → ℝ)
    (E_R : Matrix (Fin 3) (Fin 3) ℝ) (e_Ω : Fin 3 → ℝ) : Fin 3 → ℝ :=
  e_Ω + κ_a • (morseGradVec K E_R +
    (dotProduct (morseGradVec K E_R) (morseGradVec K E_R)) ^ ((1 - p) / p) • morseGradVec K E_R)

theorem attEsoPsi_def (p κ_a : ℝ) (K : Fin 3 → ℝ)
    (E_R : Matrix (Fin 3) (Fin 3) ℝ) (e_Ω : Fin 3 → ℝ) :
    attEsoPsi p κ_a K E_R e_Ω = e_Ω + κ_a • (morseGradVec K E_R +
      (dotProduct (morseGradVec K E_R) (morseGradVec K E_R)) ^ ((1 - p) / p) •
        morseGradVec K E_R) := by rfl

@[simp] theorem attEsoPsi_apply (p κ_a : ℝ) (K : Fin 3 → ℝ)
    (E_R : Matrix (Fin 3) (Fin 3) ℝ) (e_Ω : Fin 3 → ℝ) (i : Fin 3) :
    attEsoPsi p κ_a K E_R e_Ω i = e_Ω i + κ_a * (morseGradVec K E_R i +
      (dotProduct (morseGradVec K E_R) (morseGradVec K E_R)) ^ ((1 - p) / p) *
        morseGradVec K E_R i) := by simp [attEsoPsi_def]; ring

theorem attEsoPsi_of_morseGradVec_eq_zero (p κ_a : ℝ) {K : Fin 3 → ℝ}
    {E_R : Matrix (Fin 3) (Fin 3) ℝ} (he_R : morseGradVec K E_R = 0) (e_Ω : Fin 3 → ℝ) :
    attEsoPsi p κ_a K E_R e_Ω = e_Ω := by simp [attEsoPsi_def, he_R]

@[simp] theorem attEsoPsi_one_zero (p κ_a : ℝ) (K : Fin 3 → ℝ) : attEsoPsi p κ_a K 1 0 = 0 := by
  simp [attEsoPsi_def]

theorem continuous_attEsoPsi {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2) (κ_a : ℝ) (K : Fin 3 → ℝ) :
    Continuous (fun z : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) =>
      attEsoPsi p κ_a K z.1 z.2) := by
  have hr : -1 / 2 < (1 - p) / p := by rw [div_lt_div_iff₀ (by norm_num) hp₀]; linarith
  have hg : Continuous (fun z : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) => morseGradVec K z.1) :=
    (continuous_morseGradVec K).comp continuous_fst
  have hc : Continuous (fun _ : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) => κ_a) := continuous_const
  exact (continuous_snd.add (hc.smul
    (hg.add ((continuous_rpow_dotProduct_smul hr).comp hg)))).congr
    fun z => (attEsoPsi_def p κ_a K z.1 z.2).symm

theorem dotProduct_morseGradVec_eq_of_attEsoPsi {p : ℝ} (hp₀ : 0 < p) (κ_a : ℝ) (K : Fin 3 → ℝ)
    (E_R : Matrix (Fin 3) (Fin 3) ℝ) (e_Ω : Fin 3 → ℝ) :
    dotProduct (morseGradVec K E_R) e_Ω =
      dotProduct (morseGradVec K E_R) (attEsoPsi p κ_a K E_R e_Ω) -
        κ_a * dotProduct (morseGradVec K E_R) (morseGradVec K E_R) -
        κ_a * (dotProduct (morseGradVec K E_R) (morseGradVec K E_R)) ^ (1 / p) := by
  set e_R := morseGradVec K E_R
  by_cases he : e_R = 0
  · rw [attEsoPsi_of_morseGradVec_eq_zero p κ_a he, he, zero_dotProduct, dotProduct_zero,
      Real.zero_rpow (one_div_ne_zero hp₀.ne')]; ring
  · have hs : 0 < dotProduct e_R e_R := dotProduct_self_pos_iff.2 he
    have hrpow : (dotProduct e_R e_R) ^ ((1 - p) / p) * dotProduct e_R e_R =
        (dotProduct e_R e_R) ^ (1 / p) := by
      rw [← Real.rpow_add_one hs.ne', show (1 - p) / p + 1 = 1 / p by
        rw [div_add_one hp₀.ne']; congr 1; ring]
    rw [attEsoPsi_def]
    change dotProduct e_R e_Ω =
      dotProduct e_R (e_Ω + κ_a • (e_R + (dotProduct e_R e_R) ^ ((1 - p) / p) • e_R)) -
        κ_a * dotProduct e_R e_R - κ_a * (dotProduct e_R e_R) ^ (1 / p)
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hrpow]; ring

/-- Angular velocity observer right-hand side $\dot{\widehat{\Omega}}$ from Proposition 2. -/
noncomputable def attEsoAngVelRhs (P : RotorcraftParams) (p k_a1 k_a3 κ_a : ℝ)
    (K : Fin 3 → ℝ) (RHat R : Matrix (Fin 3) (Fin 3) ℝ)
    (ΩHat Ω τHat_D τ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let E_R := attEsoErr RHat R; let e_Ω := angVelEsoErr RHat R ΩHat Ω
  let e_R := morseGradVec K E_R; let e_w := morseGradDerivVec K E_R e_Ω
  (E_R * P.inertia⁻¹) *ᵥ ((P.inertia *ᵥ Ω) ⨯₃ Ω + τHat_D + τ +
      k_a1 • (P.inertia *ᵥ holderPhi1 p k_a3 (attEsoPsi p κ_a K E_R e_Ω))) +
    (E_R * P.inertia⁻¹) *ᵥ (κ_a • (P.inertia *ᵥ ((dotProduct e_R e_R) ^ ((1 - p) / p) •
      (reflectionPerturbMatrix3 e_R ((p - 1) / p) *ᵥ e_w)))) +
    (E_R * P.inertia⁻¹) *ᵥ (κ_a • (P.inertia *ᵥ e_w)) +
    (E_R * TauCeti.crossProductMatrix ℝ e_Ω * E_Rᵀ) *ᵥ ΩHat

theorem attEsoAngVelRhs_def (P : RotorcraftParams) (p k_a1 k_a3 κ_a : ℝ) (K : Fin 3 → ℝ)
    (RHat R : Matrix (Fin 3) (Fin 3) ℝ) (ΩHat Ω τHat_D τ : Fin 3 → ℝ) :
    attEsoAngVelRhs P p k_a1 k_a3 κ_a K RHat R ΩHat Ω τHat_D τ =
      let E_R := attEsoErr RHat R; let e_Ω := angVelEsoErr RHat R ΩHat Ω
      let e_R := morseGradVec K E_R; let e_w := morseGradDerivVec K E_R e_Ω
      (E_R * P.inertia⁻¹) *ᵥ ((P.inertia *ᵥ Ω) ⨯₃ Ω + τHat_D + τ +
          k_a1 • (P.inertia *ᵥ holderPhi1 p k_a3 (attEsoPsi p κ_a K E_R e_Ω))) +
        (E_R * P.inertia⁻¹) *ᵥ (κ_a • (P.inertia *ᵥ ((dotProduct e_R e_R) ^ ((1 - p) / p) •
          (reflectionPerturbMatrix3 e_R ((p - 1) / p) *ᵥ e_w)))) +
        (E_R * P.inertia⁻¹) *ᵥ (κ_a • (P.inertia *ᵥ e_w)) +
        (E_R * TauCeti.crossProductMatrix ℝ e_Ω * E_Rᵀ) *ᵥ ΩHat := by rfl

/-- Pointwise rotational FFTS-ESO differential equations (Proposition 2) at time $t$. -/
def HasAttitudeEsoAt (P : RotorcraftParams) (p k_a1 k_a2 k_a3 κ_a : ℝ) (K : Fin 3 → ℝ)
    (RHat R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ΩHat Ω τHat_D τ : ℝ → Fin 3 → ℝ) (t : ℝ) : Prop :=
  RHat t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
    HasDerivAt RHat (RHat t * TauCeti.crossProductMatrix ℝ (ΩHat t)) t ∧
    HasDerivAt ΩHat
      (attEsoAngVelRhs P p k_a1 k_a3 κ_a K (RHat t) (R t) (ΩHat t) (Ω t) (τHat_D t) (τ t)) t ∧
    HasDerivAt τHat_D (P.inertia *ᵥ (k_a2 • holderPhi2 p k_a3
      (attEsoPsi p κ_a K (attEsoErr (RHat t) (R t))
        (angVelEsoErr (RHat t) (R t) (ΩHat t) (Ω t))))) t

theorem HasAttitudeEsoAt_def (P : RotorcraftParams) (p k_a1 k_a2 k_a3 κ_a : ℝ) (K : Fin 3 → ℝ)
    (RHat R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ΩHat Ω τHat_D τ : ℝ → Fin 3 → ℝ) (t : ℝ) :
    HasAttitudeEsoAt P p k_a1 k_a2 k_a3 κ_a K RHat R ΩHat Ω τHat_D τ t ↔
      RHat t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
        HasDerivAt RHat (RHat t * TauCeti.crossProductMatrix ℝ (ΩHat t)) t ∧
        HasDerivAt ΩHat
          (attEsoAngVelRhs P p k_a1 k_a3 κ_a K (RHat t) (R t) (ΩHat t) (Ω t) (τHat_D t) (τ t)) t ∧
        HasDerivAt τHat_D (P.inertia *ᵥ (k_a2 • holderPhi2 p k_a3
          (attEsoPsi p κ_a K (attEsoErr (RHat t) (R t))
            (angVelEsoErr (RHat t) (R t) (ΩHat t) (Ω t))))) t := by rfl

/-- Gain admissibility predicate for Proposition 2. -/
def IsAttitudeEsoGains (p k_a1 k_a2 k_a3 κ_a : ℝ) (K : Fin 3 → ℝ)
    (Q_a : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  1 < p ∧ p < 2 ∧ IsMorseWeightVec K ∧
    (companionMatrix2 k_a1 k_a2).IsHurwitzStable ∧ 0 < k_a3 ∧ 1 / 2 < κ_a ∧
    ∃ (hQ_a : Q_a.PosDef) (hP_a : (lyapunovSol2 k_a1 k_a2 Q_a).PosDef),
      0 < diffGamma1 k_a3 hP_a.isHermitian hQ_a.isHermitian -
        1 / (2 * k_a3 ^ 2 * hP_a.isHermitian.minEigenvalue)

theorem IsAttitudeEsoGains_def (p k_a1 k_a2 k_a3 κ_a : ℝ) (K : Fin 3 → ℝ)
    (Q_a : Matrix (Fin 2) (Fin 2) ℝ) :
    IsAttitudeEsoGains p k_a1 k_a2 k_a3 κ_a K Q_a ↔
      1 < p ∧ p < 2 ∧ IsMorseWeightVec K ∧
        (companionMatrix2 k_a1 k_a2).IsHurwitzStable ∧ 0 < k_a3 ∧ 1 / 2 < κ_a ∧
        ∃ (hQ_a : Q_a.PosDef) (hP_a : (lyapunovSol2 k_a1 k_a2 Q_a).PosDef),
          0 < diffGamma1 k_a3 hP_a.isHermitian hQ_a.isHermitian -
            1 / (2 * k_a3 ^ 2 * hP_a.isHermitian.minEigenvalue) := by rfl

theorem IsAttitudeEsoGains.k_a1_pos {p k_a1 k_a2 k_a3 κ_a : ℝ} {K : Fin 3 → ℝ}
    {Q_a : Matrix (Fin 2) (Fin 2) ℝ} (hg : IsAttitudeEsoGains p k_a1 k_a2 k_a3 κ_a K Q_a) :
    0 < k_a1 := ((isHurwitzStable_companionMatrix2_iff k_a1 k_a2).1 hg.2.2.2.1).1

theorem IsAttitudeEsoGains.k_a2_pos {p k_a1 k_a2 k_a3 κ_a : ℝ} {K : Fin 3 → ℝ}
    {Q_a : Matrix (Fin 2) (Fin 2) ℝ} (hg : IsAttitudeEsoGains p k_a1 k_a2 k_a3 κ_a K Q_a) :
    0 < k_a2 := ((isHurwitzStable_companionMatrix2_iff k_a1 k_a2).1 hg.2.2.2.1).2

theorem IsAttitudeEsoGains.posDef_Q {p k_a1 k_a2 k_a3 κ_a : ℝ} {K : Fin 3 → ℝ}
    {Q_a : Matrix (Fin 2) (Fin 2) ℝ} (hg : IsAttitudeEsoGains p k_a1 k_a2 k_a3 κ_a K Q_a) :
    Q_a.PosDef := hg.2.2.2.2.2.2.choose

theorem IsAttitudeEsoGains.posDef_P {p k_a1 k_a2 k_a3 κ_a : ℝ} {K : Fin 3 → ℝ}
    {Q_a : Matrix (Fin 2) (Fin 2) ℝ} (hg : IsAttitudeEsoGains p k_a1 k_a2 k_a3 κ_a K Q_a) :
    (lyapunovSol2 k_a1 k_a2 Q_a).PosDef := hg.2.2.2.2.2.2.choose_spec.choose

theorem IsAttitudeEsoGains.lyapunovEq {p k_a1 k_a2 k_a3 κ_a : ℝ} {K : Fin 3 → ℝ}
    {Q_a : Matrix (Fin 2) (Fin 2) ℝ} (hg : IsAttitudeEsoGains p k_a1 k_a2 k_a3 κ_a K Q_a) :
    (companionMatrix2 k_a1 k_a2)ᵀ * lyapunovSol2 k_a1 k_a2 Q_a +
      lyapunovSol2 k_a1 k_a2 Q_a * companionMatrix2 k_a1 k_a2 = -Q_a :=
  (lyapunovEq2_iff_eq_lyapunovSol2 hg.k_a1_pos.ne' hg.k_a2_pos.ne'
    (Matrix.isHermitian_iff_isSymm.1 hg.posDef_Q.isHermitian)
    (isSymm_lyapunovSol2 k_a1 k_a2 Q_a)).2 rfl

/-- Linear decay constant $\Gamma_{a1}$ for the rotational ESO. -/
noncomputable def attEsoGamma1 (k_a3 κ_a : ℝ) {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian) : ℝ :=
  min (diffGamma1 k_a3 hP_a hQ_a - 1 / (2 * k_a3 ^ 2 * hP_a.minEigenvalue)) (κ_a - 1 / 2)

/-- Fractional-power decay constant $\Gamma_{a2}$ for the rotational ESO. -/
noncomputable def attEsoGamma2 (p κ_a : ℝ) {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian) : ℝ :=
  min (diffGamma2 p hP_a hQ_a) κ_a

/-- Sublevel-weighted linear decay constant $\Gamma_{a1,\mu}$. -/
noncomputable def attEsoSublevelGamma1 (μ k_a3 κ_a : ℝ) {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian) : ℝ :=
  min (diffGamma1 k_a3 hP_a hQ_a - 1 / (2 * k_a3 ^ 2 * hP_a.minEigenvalue)) (μ * (κ_a - 1 / 2))

/-- Sublevel-weighted fractional-power decay constant $\Gamma_{a2,\mu}$. -/
noncomputable def attEsoSublevelGamma2 (μ p κ_a : ℝ) {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian) : ℝ :=
  min (diffGamma2 p hP_a hQ_a) (μ ^ (1 / p) * κ_a)

theorem attEsoGamma1_def (k_a3 κ_a : ℝ) {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian) :
    attEsoGamma1 k_a3 κ_a hP_a hQ_a =
      min (diffGamma1 k_a3 hP_a hQ_a - 1 / (2 * k_a3 ^ 2 * hP_a.minEigenvalue))
        (κ_a - 1 / 2) := by rfl

theorem attEsoGamma2_def (p κ_a : ℝ) {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian) :
    attEsoGamma2 p κ_a hP_a hQ_a = min (diffGamma2 p hP_a hQ_a) κ_a := by rfl

theorem attEsoSublevelGamma1_def (μ k_a3 κ_a : ℝ) {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian) :
    attEsoSublevelGamma1 μ k_a3 κ_a hP_a hQ_a =
      min (diffGamma1 k_a3 hP_a hQ_a - 1 / (2 * k_a3 ^ 2 * hP_a.minEigenvalue))
        (μ * (κ_a - 1 / 2)) := by rfl

theorem attEsoSublevelGamma2_def (μ p κ_a : ℝ) {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian) :
    attEsoSublevelGamma2 μ p κ_a hP_a hQ_a =
      min (diffGamma2 p hP_a hQ_a) (μ ^ (1 / p) * κ_a) := by rfl

@[simp] theorem attEsoSublevelGamma1_one (k_a3 κ_a : ℝ) {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian) :
    attEsoSublevelGamma1 1 k_a3 κ_a hP_a hQ_a = attEsoGamma1 k_a3 κ_a hP_a hQ_a := by
  simp [attEsoSublevelGamma1_def, attEsoGamma1_def]

@[simp] theorem attEsoSublevelGamma2_one (p κ_a : ℝ) {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian) :
    attEsoSublevelGamma2 1 p κ_a hP_a hQ_a = attEsoGamma2 p κ_a hP_a hQ_a := by
  simp [attEsoSublevelGamma2_def, attEsoGamma2_def]

theorem attEsoSublevelGamma1_pos {μ p k_a1 k_a2 k_a3 κ_a : ℝ} {K : Fin 3 → ℝ}
    {Q_a : Matrix (Fin 2) (Fin 2) ℝ} (hμ : 0 < μ)
    (hg : IsAttitudeEsoGains p k_a1 k_a2 k_a3 κ_a K Q_a) :
    0 < attEsoSublevelGamma1 μ k_a3 κ_a hg.posDef_P.isHermitian hg.posDef_Q.isHermitian :=
  lt_min hg.2.2.2.2.2.2.choose_spec.choose_spec (mul_pos hμ (by linarith [hg.2.2.2.2.2.1]))

theorem attEsoSublevelGamma2_pos {μ p k_a1 k_a2 k_a3 κ_a : ℝ} {K : Fin 3 → ℝ}
    {Q_a : Matrix (Fin 2) (Fin 2) ℝ} (hμ : 0 < μ)
    (hg : IsAttitudeEsoGains p k_a1 k_a2 k_a3 κ_a K Q_a) :
    0 < attEsoSublevelGamma2 μ p κ_a hg.posDef_P.isHermitian hg.posDef_Q.isHermitian :=
  lt_min (diffGamma2_pos hg.1 hg.posDef_P hg.posDef_Q)
    (mul_pos (Real.rpow_pos_of_pos hμ _) (by linarith [hg.2.2.2.2.2.1]))

theorem attEsoGamma1_pos {p k_a1 k_a2 k_a3 κ_a : ℝ} {K : Fin 3 → ℝ}
    {Q_a : Matrix (Fin 2) (Fin 2) ℝ} (hg : IsAttitudeEsoGains p k_a1 k_a2 k_a3 κ_a K Q_a) :
    0 < attEsoGamma1 k_a3 κ_a hg.posDef_P.isHermitian hg.posDef_Q.isHermitian := by
  rw [← attEsoSublevelGamma1_one]; exact attEsoSublevelGamma1_pos zero_lt_one hg

theorem attEsoGamma2_pos {p k_a1 k_a2 k_a3 κ_a : ℝ} {K : Fin 3 → ℝ}
    {Q_a : Matrix (Fin 2) (Fin 2) ℝ} (hg : IsAttitudeEsoGains p k_a1 k_a2 k_a3 κ_a K Q_a) :
    0 < attEsoGamma2 p κ_a hg.posDef_P.isHermitian hg.posDef_Q.isHermitian := by
  rw [← attEsoSublevelGamma2_one]; exact attEsoSublevelGamma2_pos zero_lt_one hg

/-- Closed-loop rotational ESO error dynamics (Theorem 3, part 1). -/
theorem attitude_eso_error_dynamics {P : RotorcraftParams} (hJ : P.inertia.PosDef)
    {p k_a1 k_a2 k_a3 κ_a : ℝ} {K : Fin 3 → ℝ}
    {RHat R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ΩHat Ω τHat_D τ τ_D : ℝ → Fin 3 → ℝ}
    {Ω' τ_D' : Fin 3 → ℝ} {t : ℝ}
    (hRSO : R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ (Ω t)) t) (hΩ : HasDerivAt Ω Ω' t)
    (hEuler : P.inertia *ᵥ Ω' = (P.inertia *ᵥ Ω t) ⨯₃ Ω t + τ t + τ_D t)
    (hτ_D : HasDerivAt τ_D τ_D' t)
    (hEso : HasAttitudeEsoAt P p k_a1 k_a2 k_a3 κ_a K RHat R ΩHat Ω τHat_D τ t) :
    let E_R := attEsoErr (RHat t) (R t); let e_Ω := angVelEsoErr (RHat t) (R t) (ΩHat t) (Ω t)
    let e_R := morseGradVec K E_R; let e_w := morseGradDerivVec K E_R e_Ω
    let ψ_a := attEsoPsi p κ_a K E_R e_Ω
    ∃ e_Ω' : Fin 3 → ℝ,
      HasDerivAt (fun s => attEsoErr (RHat s) (R s))
        (E_R * TauCeti.crossProductMatrix ℝ e_Ω) t ∧
      HasDerivAt (fun s => angVelEsoErr (RHat s) (R s) (ΩHat s) (Ω s)) e_Ω' t ∧
      P.inertia *ᵥ e_Ω' =
        -k_a1 • (P.inertia *ᵥ holderPhi1 p k_a3 ψ_a) -
          κ_a • (P.inertia *ᵥ ((dotProduct e_R e_R) ^ ((1 - p) / p) •
            (reflectionPerturbMatrix3 e_R ((p - 1) / p) *ᵥ e_w) + e_w)) +
          torqueDistEsoErr (τ_D t) (τHat_D t) ∧
      HasDerivAt (fun s => torqueDistEsoErr (τ_D s) (τHat_D s))
        (-k_a2 • (P.inertia *ᵥ holderPhi2 p k_a3 ψ_a) + τ_D') t := by
  rcases hEso with ⟨hRHatSO, hRHat, hΩHat, hτHat⟩
  let E_R := attEsoErr (RHat t) (R t); let e_Ω := angVelEsoErr (RHat t) (R t) (ΩHat t) (Ω t)
  have hEtE : E_Rᵀ * E_R = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).1 (attEsoErr_mem_SO3 hRHatSO hRSO).1
  have hJ_cancel : ∀ v : Fin 3 → ℝ, P.inertia *ᵥ (E_Rᵀ *ᵥ ((E_R * P.inertia⁻¹) *ᵥ v)) = v := by
    intro v
    rw [show E_Rᵀ *ᵥ ((E_R * P.inertia⁻¹) *ᵥ v) = P.inertia⁻¹ *ᵥ v by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hEtE, Matrix.one_mul],
      mulVec_mulVec_inv_of_posDef hJ]
  have hEt_cross :
      E_Rᵀ *ᵥ ((E_R * TauCeti.crossProductMatrix ℝ e_Ω * E_Rᵀ) *ᵥ ΩHat t) =
        TauCeti.crossProductMatrix ℝ e_Ω *ᵥ (E_Rᵀ *ᵥ ΩHat t) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hEtE, Matrix.one_mul,
      Matrix.mulVec_mulVec]
  let ΩHat' := attEsoAngVelRhs P p k_a1 k_a3 κ_a K (RHat t) (R t) (ΩHat t) (Ω t) (τHat_D t) (τ t)
  refine ⟨Ω' + TauCeti.crossProductMatrix ℝ e_Ω *ᵥ (E_Rᵀ *ᵥ ΩHat t) - E_Rᵀ *ᵥ ΩHat',
    hasDerivAt_attEsoErr hRHatSO hRSO hRHat hR,
    hasDerivAt_angVelEsoErr hRHatSO hRSO hRHat hR hΩHat hΩ, ?_, ?_⟩
  · dsimp only [ΩHat', attEsoAngVelRhs]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, hEt_cross,
      Matrix.mulVec_sub, Matrix.mulVec_add, hEuler, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_add, hJ_cancel, hJ_cancel, hJ_cancel, torqueDistEsoErr_def,
      Matrix.mulVec_add, smul_add, neg_smul]; abel
  · refine (hτ_D.sub hτHat).congr_deriv ?_
    rw [Matrix.mulVec_smul, neg_smul]; abel

/-- Simplified $\dot{\psi}_a$ dynamics away from $s_K(E_R) = 0$. -/
theorem hasDerivWithinAt_attEsoPsi_of_ne_zero {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {p k_a1 k_a3 κ_a : ℝ} {K : Fin 3 → ℝ}
    {E_R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {e_Ω e_τ : ℝ → Fin 3 → ℝ} {e_Ω' : Fin 3 → ℝ}
    {s : Set ℝ} {t : ℝ} (he_R : morseGradVec K (E_R t) ≠ 0)
    (hE_R : HasDerivWithinAt E_R (E_R t * TauCeti.crossProductMatrix ℝ (e_Ω t)) s t)
    (he_Ω : HasDerivWithinAt e_Ω e_Ω' s t)
    (hdyn : J *ᵥ e_Ω' =
      -k_a1 • (J *ᵥ holderPhi1 p k_a3 (attEsoPsi p κ_a K (E_R t) (e_Ω t))) -
        κ_a • (J *ᵥ ((dotProduct (morseGradVec K (E_R t)) (morseGradVec K (E_R t))) ^
            ((1 - p) / p) •
          (reflectionPerturbMatrix3 (morseGradVec K (E_R t)) ((p - 1) / p) *ᵥ
            morseGradDerivVec K (E_R t) (e_Ω t)) +
          morseGradDerivVec K (E_R t) (e_Ω t))) + e_τ t) :
    HasDerivWithinAt (fun τ => attEsoPsi p κ_a K (E_R τ) (e_Ω τ))
      (-k_a1 • holderPhi1 p k_a3 (attEsoPsi p κ_a K (E_R t) (e_Ω t)) + J⁻¹ *ᵥ e_τ t) s t := by
  have hg := hasDerivWithinAt_morseGradVec K hE_R
  have hrpow := hasDerivWithinAt_dotProduct_rpow_neg_smul ((p - 1) / p) hg he_R
  rw [show -((p - 1) / p) = (1 - p) / p by ring] at hrpow
  refine ((he_Ω.add ((hg.add hrpow).const_smul κ_a)).congr
    (fun τ _ => attEsoPsi_def p κ_a K (E_R τ) (e_Ω τ))
    (attEsoPsi_def p κ_a K (E_R t) (e_Ω t))).congr_deriv ?_
  have hmul := congrArg (J⁻¹ *ᵥ ·) hdyn
  rw [mulVec_inv_mulVec_of_posDef hJ, Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_smul, Matrix.mulVec_smul, mulVec_inv_mulVec_of_posDef hJ,
    mulVec_inv_mulVec_of_posDef hJ] at hmul
  rw [hmul, smul_add, smul_add]; abel

/-- Rotational ESO Morse–Lyapunov function
$V_a = \zeta_a^\top \mathcal{P}_a \zeta_a + \langle K, I - E_R \rangle$. -/
noncomputable def attEsoLyapunov (p k_a3 κ_a : ℝ) (K : Fin 3 → ℝ)
    (J : Matrix (Fin 3) (Fin 3) ℝ) (P_a : Matrix (Fin 2) (Fin 2) ℝ)
    (E_R : Matrix (Fin 3) (Fin 3) ℝ) (e_Ω e_τ : Fin 3 → ℝ) : ℝ :=
  diffLyapunov p k_a3 P_a (attEsoPsi p κ_a K E_R e_Ω) (J⁻¹ *ᵥ e_τ) + morseFunction K E_R

theorem attEsoLyapunov_def (p k_a3 κ_a : ℝ) (K : Fin 3 → ℝ)
    (J : Matrix (Fin 3) (Fin 3) ℝ) (P_a : Matrix (Fin 2) (Fin 2) ℝ)
    (E_R : Matrix (Fin 3) (Fin 3) ℝ) (e_Ω e_τ : Fin 3 → ℝ) :
    attEsoLyapunov p k_a3 κ_a K J P_a E_R e_Ω e_τ =
      diffLyapunov p k_a3 P_a (attEsoPsi p κ_a K E_R e_Ω) (J⁻¹ *ᵥ e_τ) +
        morseFunction K E_R := by rfl

@[simp] theorem attEsoLyapunov_origin (p k_a3 κ_a : ℝ) (K : Fin 3 → ℝ)
    (J : Matrix (Fin 3) (Fin 3) ℝ) (P_a : Matrix (Fin 2) (Fin 2) ℝ) :
    attEsoLyapunov p k_a3 κ_a K J P_a 1 0 0 = 0 := by simp [attEsoLyapunov_def]

theorem continuous_attEsoLyapunov {p : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2) (k_a3 κ_a : ℝ)
    (K : Fin 3 → ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) (P_a : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (fun z : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      attEsoLyapunov p k_a3 κ_a K J P_a z.1 z.2.1 z.2.2) := by
  have hpsi : Continuous (fun z : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      attEsoPsi p κ_a K z.1 z.2.1) :=
    (continuous_attEsoPsi (by linarith) hp₂ κ_a K).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have htau : Continuous (fun z : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      J⁻¹ *ᵥ z.2.2) := by
    refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
  exact ((continuous_diffLyapunov hp₁ k_a3 P_a).comp (hpsi.prodMk htau)).add
    ((continuous_morseFunction K).comp continuous_fst)

theorem attEsoLyapunov_nonneg {p k_a3 κ_a : ℝ} (hp₁ : 1 < p) (hk_a3 : 0 < k_a3)
    {K : Fin 3 → ℝ} (hK : IsMorseWeightVec K) (J : Matrix (Fin 3) (Fin 3) ℝ)
    {P_a : Matrix (Fin 2) (Fin 2) ℝ} (hP_a : P_a.PosDef)
    {E_R : Matrix (Fin 3) (Fin 3) ℝ} (hE_R : E_R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (e_Ω e_τ : Fin 3 → ℝ) : 0 ≤ attEsoLyapunov p k_a3 κ_a K J P_a E_R e_Ω e_τ :=
  add_nonneg ((isPosDefOn_diffLyapunov hp₁ hk_a3 hP_a).nonneg
    (z := (attEsoPsi p κ_a K E_R e_Ω, J⁻¹ *ᵥ e_τ)) (mem_univ _))
    (morseFunction_nonneg_of_mem_SO3 (fun i => (hK.pos i).le) hE_R)

theorem attEsoLyapunov_eq_zero_iff {p k_a3 κ_a : ℝ} (hp₁ : 1 < p) (hk_a3 : 0 < k_a3)
    {K : Fin 3 → ℝ} (hK : IsMorseWeightVec K) {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {P_a : Matrix (Fin 2) (Fin 2) ℝ} (hP_a : P_a.PosDef)
    {E_R : Matrix (Fin 3) (Fin 3) ℝ} (hE_R : E_R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {e_Ω e_τ : Fin 3 → ℝ} :
    attEsoLyapunov p k_a3 κ_a K J P_a E_R e_Ω e_τ = 0 ↔ E_R = 1 ∧ e_Ω = 0 ∧ e_τ = 0 := by
  refine ⟨fun h0 => ?_, fun ⟨h1, h2, h3⟩ => by subst h1 h2 h3; exact attEsoLyapunov_origin ..⟩
  rw [attEsoLyapunov_def] at h0
  have hV0_nn := (isPosDefOn_diffLyapunov hp₁ hk_a3 hP_a).nonneg
    (z := (attEsoPsi p κ_a K E_R e_Ω, J⁻¹ *ᵥ e_τ)) (mem_univ _)
  have hm_nn := morseFunction_nonneg_of_mem_SO3 (fun i => (hK.pos i).le) hE_R
  have hE1 : E_R = 1 := (morseFunction_eq_zero_iff_of_mem_SO3 hK.pos hE_R).1 (by linarith)
  obtain ⟨hpsi0, hJtau0⟩ := Prod.mk.inj (((isPosDefOn_diffLyapunov hp₁ hk_a3 hP_a).eq_zero_iff
    (z := (attEsoPsi p κ_a K E_R e_Ω, J⁻¹ *ᵥ e_τ)) (mem_univ _)).1 (by linarith))
  rw [hE1, attEsoPsi_of_morseGradVec_eq_zero _ _ (morseGradVec_one_mat K)] at hpsi0
  exact ⟨hE1, hpsi0, (inv_mulVec_eq_zero_iff_of_posDef hJ).1 hJtau0⟩

/-- Four-point rotational ESO equilibrium set
$S = \{(E_R, e_\Omega, e_\tau) \mid E_R \in C,\; e_\Omega = 0,\; e_\tau = 0\}$. -/
def attEsoEquilibriumSet : Set (Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {z | z.1 ∈ morseCriticalSet ∧ z.2.1 = 0 ∧ z.2.2 = 0}

theorem attEsoEquilibriumSet_def :
    attEsoEquilibriumSet = {z | z.1 ∈ morseCriticalSet ∧ z.2.1 = 0 ∧ z.2.2 = 0} := by rfl

@[simp] theorem mem_attEsoEquilibriumSet_iff
    {z : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)} :
    z ∈ attEsoEquilibriumSet ↔ z.1 ∈ morseCriticalSet ∧ z.2.1 = 0 ∧ z.2.2 = 0 := by rfl

/-- Equilibrium set characterization: for $E_R \in \mathrm{SO}(3)$,
$s_K(E_R) = 0 \wedge \zeta_a = 0 \iff (E_R, e_\Omega, e_\tau) \in S$. -/
theorem attEsoEquilibriumSet_characterization {p k_a3 κ_a : ℝ} (hk_a3 : 0 < k_a3)
    {K : Fin 3 → ℝ} (hK : IsMorseWeightVec K) {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {E_R : Matrix (Fin 3) (Fin 3) ℝ} (hE_R : E_R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {e_Ω e_τ : Fin 3 → ℝ} :
    (morseGradVec K E_R = 0 ∧
      diffZeta p k_a3 (attEsoPsi p κ_a K E_R e_Ω) (J⁻¹ *ᵥ e_τ) = 0) ↔
      (E_R, e_Ω, e_τ) ∈ attEsoEquilibriumSet := by
  rw [mem_attEsoEquilibriumSet_iff, diffZeta_eq_zero_iff hk_a3,
    inv_mulVec_eq_zero_iff_of_posDef hJ]
  refine ⟨fun ⟨hs, hpsi, htau⟩ => ?_, fun ⟨hC, heΩ, heτ⟩ => ?_⟩
  · rw [attEsoPsi_of_morseGradVec_eq_zero p κ_a hs] at hpsi
    exact ⟨(morseGradVec_eq_zero_iff_mem_morseCriticalSet (hK.pos 2) hK.2.1 hK.2.2 hE_R).1 hs,
      hpsi, htau⟩
  · have hs := (morseGradVec_eq_zero_iff_mem_morseCriticalSet (hK.pos 2) hK.2.1 hK.2.2 hE_R).2 hC
    exact ⟨hs, by rw [attEsoPsi_of_morseGradVec_eq_zero p κ_a hs]; exact heΩ, heτ⟩

end AttitudeESO

/-! ### Theorem 3, Global Eq. (52) Counterexample, AG-FFTS, and Remark 2 PFTS -/

section AttitudeESODissipation

/-- Pointwise rotational ESO error ODE system on a time set `s` at `t`. -/
def HasAttitudeEsoErrorOdeAt (J : Matrix (Fin 3) (Fin 3) ℝ) (p k_a1 k_a2 k_a3 κ_a : ℝ)
    (K : Fin 3 → ℝ) (E_R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (e_Ω e_τ : ℝ → Fin 3 → ℝ)
    (e_Ω' τ_D' : Fin 3 → ℝ) (s : Set ℝ) (t : ℝ) : Prop :=
  E_R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
    HasDerivWithinAt E_R (E_R t * TauCeti.crossProductMatrix ℝ (e_Ω t)) s t ∧
    HasDerivWithinAt e_Ω e_Ω' s t ∧
    J *ᵥ e_Ω' =
      -k_a1 • (J *ᵥ holderPhi1 p k_a3 (attEsoPsi p κ_a K (E_R t) (e_Ω t))) -
        κ_a • (J *ᵥ ((dotProduct (morseGradVec K (E_R t)) (morseGradVec K (E_R t))) ^
            ((1 - p) / p) •
          (reflectionPerturbMatrix3 (morseGradVec K (E_R t)) ((p - 1) / p) *ᵥ
            morseGradDerivVec K (E_R t) (e_Ω t)) +
          morseGradDerivVec K (E_R t) (e_Ω t))) + e_τ t ∧
    HasDerivWithinAt e_τ
      (-k_a2 • (J *ᵥ holderPhi2 p k_a3 (attEsoPsi p κ_a K (E_R t) (e_Ω t))) + τ_D') s t

theorem HasAttitudeEsoErrorOdeAt_def (J : Matrix (Fin 3) (Fin 3) ℝ) (p k_a1 k_a2 k_a3 κ_a : ℝ)
    (K : Fin 3 → ℝ) (E_R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (e_Ω e_τ : ℝ → Fin 3 → ℝ)
    (e_Ω' τ_D' : Fin 3 → ℝ) (s : Set ℝ) (t : ℝ) :
    HasAttitudeEsoErrorOdeAt J p k_a1 k_a2 k_a3 κ_a K E_R e_Ω e_τ e_Ω' τ_D' s t ↔
      E_R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
        HasDerivWithinAt E_R (E_R t * TauCeti.crossProductMatrix ℝ (e_Ω t)) s t ∧
        HasDerivWithinAt e_Ω e_Ω' s t ∧
        J *ᵥ e_Ω' =
          -k_a1 • (J *ᵥ holderPhi1 p k_a3 (attEsoPsi p κ_a K (E_R t) (e_Ω t))) -
            κ_a • (J *ᵥ ((dotProduct (morseGradVec K (E_R t)) (morseGradVec K (E_R t))) ^
                ((1 - p) / p) •
              (reflectionPerturbMatrix3 (morseGradVec K (E_R t)) ((p - 1) / p) *ᵥ
                morseGradDerivVec K (E_R t) (e_Ω t)) +
              morseGradDerivVec K (E_R t) (e_Ω t))) + e_τ t ∧
        HasDerivWithinAt e_τ
          (-k_a2 • (J *ᵥ holderPhi2 p k_a3 (attEsoPsi p κ_a K (E_R t) (e_Ω t))) + τ_D') s t := by
  rfl

/-- Right-isolated singular crossing set for the rotational ESO Morse–Lyapunov function. -/
def attEsoSingularSet (p κ_a t₀ : ℝ) (K : Fin 3 → ℝ)
    (E_R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (e_Ω e_τ : ℝ → Fin 3 → ℝ) : Set ℝ :=
  {s | t₀ ≤ s ∧ morseGradVec K (E_R s) ≠ 0 ∧
      attEsoPsi p κ_a K (E_R s) (e_Ω s) = 0 ∧ e_τ s ≠ 0} ∪
    {s | t₀ ≤ s ∧ morseGradVec K (E_R s) = 0 ∧ e_Ω s ≠ 0} ∪
    {s | t₀ ≤ s ∧ morseGradVec K (E_R s) = 0 ∧ e_Ω s = 0 ∧ e_τ s ≠ 0}

theorem attEsoSingularSet_def (p κ_a t₀ : ℝ) (K : Fin 3 → ℝ)
    (E_R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (e_Ω e_τ : ℝ → Fin 3 → ℝ) :
    attEsoSingularSet p κ_a t₀ K E_R e_Ω e_τ =
      {s | t₀ ≤ s ∧ morseGradVec K (E_R s) ≠ 0 ∧
          attEsoPsi p κ_a K (E_R s) (e_Ω s) = 0 ∧ e_τ s ≠ 0} ∪
        {s | t₀ ≤ s ∧ morseGradVec K (E_R s) = 0 ∧ e_Ω s ≠ 0} ∪
        {s | t₀ ≤ s ∧ morseGradVec K (E_R s) = 0 ∧ e_Ω s = 0 ∧ e_τ s ≠ 0} := by rfl

/-- Countability of `attEsoSingularSet` along any rotational ESO error trajectory on `[t₀, ∞)`. -/
theorem countable_attEsoSingularSet {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {p k_a1 k_a2 k_a3 κ_a t₀ : ℝ} {K : Fin 3 → ℝ} (hK : IsMorseWeightVec K)
    {E_R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {e_Ω e_τ e_Ω' τ_D' : ℝ → Fin 3 → ℝ}
    (hode : ∀ t ≥ t₀, HasAttitudeEsoErrorOdeAt J p k_a1 k_a2 k_a3 κ_a K
      E_R e_Ω e_τ (e_Ω' t) (τ_D' t) (Ici t) t) :
    (attEsoSingularSet p κ_a t₀ K E_R e_Ω e_τ).Countable := by
  rw [attEsoSingularSet_def]; refine Countable.union (Countable.union ?_ ?_) ?_
  · refine countable_of_forall_right_isolated fun t ⟨ht₀, he_R, hpsi0, he_τ⟩ => ?_
    obtain ⟨_, hE_R, he_Ω, hdyn, _⟩ := hode t ht₀
    have hd_psi : HasDerivWithinAt (fun τ => attEsoPsi p κ_a K (E_R τ) (e_Ω τ))
        (J⁻¹ *ᵥ e_τ t) (Ici t) t := by
      simpa [hpsi0] using hasDerivWithinAt_attEsoPsi_of_ne_zero hJ he_R hE_R he_Ω hdyn
    obtain ⟨δ, hδ, hIoo⟩ := exists_Ioo_ne_zero_of_hasDerivWithinAt_ne_zero hpsi0 hd_psi
      ((inv_mulVec_eq_zero_iff_of_posDef hJ).not.2 he_τ)
    exact ⟨δ, hδ, Set.disjoint_left.2 fun u hu ⟨_, _, hu0, _⟩ => hIoo u hu hu0⟩
  · refine countable_of_forall_right_isolated fun t ⟨ht₀, he_R0, he_Ω_ne⟩ => ?_
    obtain ⟨hSO, hE_R, _, _, _⟩ := hode t ht₀
    have hC := (morseGradVec_eq_zero_iff_mem_morseCriticalSet
      (hK.pos 2) hK.2.1 hK.2.2 hSO).1 he_R0
    have hew_ne := (morseGradDerivVec_eq_zero_iff_of_mem_morseCriticalSet
      (hK.pos 2) hK.2.1 hK.2.2 hC (e_Ω t)).not.2 he_Ω_ne
    obtain ⟨δ, hδ, hIoo⟩ := exists_Ioo_ne_zero_of_hasDerivWithinAt_ne_zero he_R0
      (hasDerivWithinAt_morseGradVec K hE_R) hew_ne
    exact ⟨δ, hδ, Set.disjoint_left.2 fun u hu ⟨_, hu0, _⟩ => hIoo u hu hu0⟩
  · refine countable_of_forall_right_isolated fun t ⟨ht₀, he_R0, he_Ω0, he_τ_ne⟩ => ?_
    obtain ⟨_, _, he_Ω, hdyn, _⟩ := hode t ht₀
    have hpsi0 : attEsoPsi p κ_a K (E_R t) (e_Ω t) = 0 := by
      rw [attEsoPsi_of_morseGradVec_eq_zero p κ_a he_R0, he_Ω0]
    have hdyn0 : J *ᵥ e_Ω' t = e_τ t := by rw [hpsi0, he_R0, he_Ω0] at hdyn; simpa using hdyn
    have he_Ω'_ne : e_Ω' t ≠ 0 := by
      rw [← mulVec_inv_mulVec_of_posDef hJ (e_Ω' t), hdyn0]
      exact (inv_mulVec_eq_zero_iff_of_posDef hJ).not.2 he_τ_ne
    obtain ⟨δ, hδ, hIoo⟩ := exists_Ioo_ne_zero_of_hasDerivWithinAt_ne_zero he_Ω0 he_Ω he_Ω'_ne
    exact ⟨δ, hδ, Set.disjoint_left.2 fun u hu ⟨_, _, hu0, _⟩ => hIoo u hu hu0⟩

/-- Unperturbed Morse–Lyapunov dissipation upper bound from equation
`\eqref{eqn:Lyapunov Derivative Attitude ESO 2}`:
$-\bigl(\gamma_{a1} - \frac{1}{2 k_{a3}^2 \lambda_{\min}(\mathcal{P}_a)}\bigr) V_{a0} -
\gamma_{a2} V_{a0}^{1/p} - (\kappa_a - 1/2) \|s_K(E_R)\|^2 - \kappa_a \|s_K(E_R)\|^{2/p}$. -/
noncomputable def attEsoDissRate (p k_a3 κ_a : ℝ) (K : Fin 3 → ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ} (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian)
    (E_R : Matrix (Fin 3) (Fin 3) ℝ) (e_Ω e_τ : Fin 3 → ℝ) : ℝ :=
  -(diffGamma1 k_a3 hP_a hQ_a - 1 / (2 * k_a3 ^ 2 * hP_a.minEigenvalue)) *
      diffLyapunov p k_a3 P_a (attEsoPsi p κ_a K E_R e_Ω) (J⁻¹ *ᵥ e_τ) -
    diffGamma2 p hP_a hQ_a *
      diffLyapunov p k_a3 P_a (attEsoPsi p κ_a K E_R e_Ω) (J⁻¹ *ᵥ e_τ) ^ (1 / p) -
    (κ_a - 1 / 2) * dotProduct (morseGradVec K E_R) (morseGradVec K E_R) -
    κ_a * (dotProduct (morseGradVec K E_R) (morseGradVec K E_R)) ^ (1 / p)

theorem attEsoDissRate_def (p k_a3 κ_a : ℝ) (K : Fin 3 → ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ} (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian)
    (E_R : Matrix (Fin 3) (Fin 3) ℝ) (e_Ω e_τ : Fin 3 → ℝ) :
    attEsoDissRate p k_a3 κ_a K J hP_a hQ_a E_R e_Ω e_τ =
      -(diffGamma1 k_a3 hP_a hQ_a - 1 / (2 * k_a3 ^ 2 * hP_a.minEigenvalue)) *
          diffLyapunov p k_a3 P_a (attEsoPsi p κ_a K E_R e_Ω) (J⁻¹ *ᵥ e_τ) -
        diffGamma2 p hP_a hQ_a *
          diffLyapunov p k_a3 P_a (attEsoPsi p κ_a K E_R e_Ω) (J⁻¹ *ᵥ e_τ) ^ (1 / p) -
        (κ_a - 1 / 2) * dotProduct (morseGradVec K E_R) (morseGradVec K E_R) -
        κ_a * (dotProduct (morseGradVec K E_R) (morseGradVec K E_R)) ^ (1 / p) := by rfl

/-- Unified right derivative of $V_a$ off `attEsoSingularSet`, supporting both constant
($\dot{\tau}_D = 0$) and bounded time-varying ($\|\dot{\tau}_D(t)\| \le \bar{\dot{\tau}}_D$)
torque disturbances. -/
theorem exists_hasDerivWithinAt_attEsoLyapunov_off_singular
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {p k_a1 k_a2 k_a3 κ_a t₀ τDotBar : ℝ} {K : Fin 3 → ℝ} {Q_a : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsAttitudeEsoGains p k_a1 k_a2 k_a3 κ_a K Q_a) (hτBar : 0 ≤ τDotBar)
    {E_R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {e_Ω e_τ e_Ω' τ_D' : ℝ → Fin 3 → ℝ}
    (hE_R_cont : ContinuousOn E_R (Ici t₀)) (he_Ω_cont : ContinuousOn e_Ω (Ici t₀))
    (he_τ_cont : ContinuousOn e_τ (Ici t₀))
    (hode : ∀ t ≥ t₀, HasAttitudeEsoErrorOdeAt J p k_a1 k_a2 k_a3 κ_a K
      E_R e_Ω e_τ (e_Ω' t) (τ_D' t) (Ici t) t)
    (hτ_bound : ∀ t ≥ t₀, euclidNorm (τ_D' t) ≤ τDotBar) :
    ∃ v' : ℝ → ℝ, ∀ t ≥ t₀, t ∉ attEsoSingularSet p κ_a t₀ K E_R e_Ω e_τ →
      HasDerivWithinAt
          (fun τ => attEsoLyapunov p k_a3 κ_a K J (lyapunovSol2 k_a1 k_a2 Q_a)
            (E_R τ) (e_Ω τ) (e_τ τ)) (v' t) (Ici t) t ∧
        v' t ≤ attEsoDissRate p k_a3 κ_a K J hg.posDef_P.isHermitian hg.posDef_Q.isHermitian
            (E_R t) (e_Ω t) (e_τ t) +
          2 * hg.posDef_P.isHermitian.maxEigenvalue * (hJ.isHermitian.minEigenvalue⁻¹ * τDotBar) *
            euclidNorm (diffZeta p k_a3 (attEsoPsi p κ_a K (E_R t) (e_Ω t)) (J⁻¹ *ᵥ e_τ t)) ∧
        (morseGradVec K (E_R t) = 0 ∧ e_Ω t = 0 → v' t = 0) := by
  let P_a := lyapunovSol2 k_a1 k_a2 Q_a
  have hP_a : P_a.PosDef := hg.posDef_P; have hQ_a : Q_a.PosDef := hg.posDef_Q
  have hp₁ := hg.1; have hp₂ := hg.2.1; have hK := hg.2.2.1; have hk_a3 := hg.2.2.2.2.1
  let ψ_a : ℝ → Fin 3 → ℝ := fun τ => attEsoPsi p κ_a K (E_R τ) (e_Ω τ)
  let e₂ : ℝ → Fin 3 → ℝ := fun τ => J⁻¹ *ᵥ e_τ τ
  let V₀ : ℝ → ℝ := fun τ => diffLyapunov p k_a3 P_a (ψ_a τ) (e₂ τ)
  let ζ : ℝ → Fin 3 ⊕ Fin 3 → ℝ := fun τ => diffZeta p k_a3 (ψ_a τ) (e₂ τ)
  let S_a := attEsoSingularSet p κ_a t₀ K E_R e_Ω e_τ
  have hS_cnt : S_a.Countable := countable_attEsoSingularSet hJ hK hode
  have hψ_cont : ContinuousOn ψ_a (Ici t₀) :=
    (continuous_attEsoPsi (by linarith) hp₂ κ_a K).comp_continuousOn (hE_R_cont.prodMk he_Ω_cont)
  have hlin : Continuous (fun v : Fin 3 → ℝ => J⁻¹ *ᵥ v) := by
    refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
  have he₂_cont : ContinuousOn e₂ (Ici t₀) := hlin.comp_continuousOn he_τ_cont
  have hV₀_cont : ContinuousOn V₀ (Ici t₀) :=
    (continuous_diffLyapunov hp₁ k_a3 P_a).comp_continuousOn (hψ_cont.prodMk he₂_cont)
  have hζ_norm_cont : ContinuousOn (fun τ => euclidNorm (ζ τ)) (Ici t₀) := by
    have hc_zeta : Continuous (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => diffZeta p k_a3 z.1 z.2) := by
      simp_rw [diffZeta_def]; refine continuous_pi fun idx => ?_
      cases idx with
      | inl i =>
          exact (continuous_apply i).comp ((continuous_holderPhi1 hp₁ k_a3).comp continuous_fst)
      | inr i => exact (continuous_apply i).comp continuous_snd
    have hc_norm : Continuous (euclidNorm (ι := Fin 3 ⊕ Fin 3)) := by
      rw [funext euclidNorm_eq_sqrt_dotProduct]; simp only [dotProduct]; fun_prop
    exact (hc_norm.comp hc_zeta).comp_continuousOn (hψ_cont.prodMk he₂_cont)
  let w₀' : ℝ → ℝ := fun s =>
    if morseGradVec K (E_R s) = 0 ∨ ψ_a s = 0 then 0
    else -dotProduct (ζ s)
        ((augmentMatrix2 3 Q_a * diffDiagJacobian p k_a3 (ψ_a s)) *ᵥ ζ s) +
      2 * dotProduct (ζ s) (augmentMatrix2 3 P_a *ᵥ Sum.elim (0 : Fin 3 → ℝ) (J⁻¹ *ᵥ τ_D' s))
  have hpert_le : ∀ s ≥ t₀,
      2 * dotProduct (ζ s) (augmentMatrix2 3 P_a *ᵥ Sum.elim (0 : Fin 3 → ℝ) (J⁻¹ *ᵥ τ_D' s)) ≤
        2 * hP_a.isHermitian.maxEigenvalue * (hJ.isHermitian.minEigenvalue⁻¹ * τDotBar) *
          euclidNorm (ζ s) := by
    intro s hs
    have habs := abs_dotProduct_mulVec_le_maxEigenvalue (posDef_augmentMatrix2 3 hP_a) (ζ s)
      (Sum.elim (0 : Fin 3 → ℝ) (J⁻¹ *ᵥ τ_D' s))
    rw [maxEigenvalue_augmentMatrix2 3 hP_a.isHermitian] at habs
    have hsq := euclidNorm_sum_elim_sq (0 : Fin 3 → ℝ) (J⁻¹ *ᵥ τ_D' s)
    rw [euclidNorm_zero, zero_pow two_ne_zero, zero_add] at hsq
    have hsum_norm : euclidNorm (Sum.elim (0 : Fin 3 → ℝ) (J⁻¹ *ᵥ τ_D' s)) =
        euclidNorm (J⁻¹ *ᵥ τ_D' s) := by
      nlinarith [euclidNorm_nonneg (Sum.elim (0 : Fin 3 → ℝ) (J⁻¹ *ᵥ τ_D' s)),
        euclidNorm_nonneg (J⁻¹ *ᵥ τ_D' s)]
    rw [hsum_norm] at habs
    have hinv_le := (euclidNorm_inv_mulVec_le hJ (τ_D' s)).trans
      (mul_le_mul_of_nonneg_left (hτ_bound s hs) (inv_nonneg.2 hJ.minEigenvalue_pos.le))
    have h1 := (le_abs_self _).trans (habs.trans (mul_le_mul_of_nonneg_left hinv_le
      (mul_nonneg (lt_of_lt_of_le hP_a.minEigenvalue_pos
        hP_a.isHermitian.minEigenvalue_le_maxEigenvalue).le (euclidNorm_nonneg _))))
    linarith
  have hV₀_zero_of_or : ∀ s ≥ t₀, s ∉ S_a → (morseGradVec K (E_R s) = 0 ∨ ψ_a s = 0) →
      V₀ s = 0 := by
    intro s hs hsS hor
    by_cases h0 : morseGradVec K (E_R s) = 0
    · have hΩs : e_Ω s = 0 := by by_contra hne; exact hsS (Or.inl (Or.inr ⟨hs, h0, hne⟩))
      have hτs : e_τ s = 0 := by by_contra hne; exact hsS (Or.inr ⟨hs, h0, hΩs, hne⟩)
      have hψs : ψ_a s = 0 := by dsimp [ψ_a]; rw [attEsoPsi_of_morseGradVec_eq_zero p κ_a h0, hΩs]
      have he₂s : e₂ s = 0 := by dsimp [e₂]; rw [hτs, Matrix.mulVec_zero]
      dsimp [V₀]; rw [hψs, he₂s, diffLyapunov_zero]
    · have hψs : ψ_a s = 0 := hor.resolve_left h0
      have hτs : e_τ s = 0 := by by_contra hne; exact hsS (Or.inl (Or.inl ⟨hs, h0, hψs, hne⟩))
      have he₂s : e₂ s = 0 := by dsimp [e₂]; rw [hτs, Matrix.mulVec_zero]
      dsimp [V₀]; rw [hψs, he₂s, diffLyapunov_zero]
  have hd_active : ∀ s ≥ t₀, morseGradVec K (E_R s) ≠ 0 → ψ_a s ≠ 0 →
      HasDerivWithinAt V₀ (w₀' s) (Ici s) s := by
    intro s hs he_R hψ_ne
    obtain ⟨_, hE_R, he_Ω, hdyn, he_τ⟩ := hode s hs
    have hd_ψ := hasDerivWithinAt_attEsoPsi_of_ne_zero hJ he_R hE_R he_Ω hdyn
    have hd_e₂ : HasDerivWithinAt e₂ (-k_a2 • holderPhi2 p k_a3 (ψ_a s) + J⁻¹ *ᵥ τ_D' s)
        (Ici s) s := (hasDerivWithinAt_mulVec_const J⁻¹ he_τ).congr_deriv (by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, mulVec_inv_mulVec_of_posDef hJ])
    have hd_V₀ := hasDerivWithinAt_diffLyapunov_perturbed_of_ne_zero (δ₁ := 0)
      (δ₂ := J⁻¹ *ᵥ τ_D' s) hp₁ (isSymm_lyapunovSol2 k_a1 k_a2 Q_a) hg.lyapunovEq hψ_ne
      (by simpa using hd_ψ) hd_e₂
    simp only [w₀', he_R, hψ_ne, or_self, ↓reduceIte]
    exact hd_V₀.congr_deriv (by rw [Matrix.mulVec_zero])
  have hd_V₀_off : ∀ t ≥ t₀, t ∉ S_a → HasDerivWithinAt V₀ (w₀' t) (Ici t) t := by
    intro t ht htS
    by_cases he_R0 : morseGradVec K (E_R t) = 0
    · simp only [w₀', he_R0, true_or, ↓reduceIte]
      have he_Ω0 : e_Ω t = 0 := by by_contra hne; exact htS (Or.inl (Or.inr ⟨ht, he_R0, hne⟩))
      have he_τ0 : e_τ t = 0 := by by_contra hne; exact htS (Or.inr ⟨ht, he_R0, he_Ω0, hne⟩)
      have hψ0 : ψ_a t = 0 := by
        dsimp [ψ_a]; rw [attEsoPsi_of_morseGradVec_eq_zero p κ_a he_R0, he_Ω0]
      have he₂0 : e₂ t = 0 := by dsimp [e₂]; rw [he_τ0, Matrix.mulVec_zero]
      let g : ℝ → ℝ := fun s =>
        2 * hP_a.isHermitian.maxEigenvalue * (hJ.isHermitian.minEigenvalue⁻¹ * τDotBar) *
          euclidNorm (ζ s)
      have hg_cont : ContinuousWithinAt g (Ici t) t :=
        ((continuousOn_const.mul hζ_norm_cont).mono (Ici_subset_Ici.2 ht)) t (le_rfl : t ∈ Ici t)
      have hgt : g t = 0 := by
        dsimp [g, ζ]; rw [hψ0, he₂0, diffZeta_def, holderPhi1_zero]
        have hz0 : Sum.elim (0 : Fin 3 → ℝ) (0 : Fin 3 → ℝ) = 0 := by ext x; cases x <;> rfl
        rw [hz0, euclidNorm_zero, mul_zero]
      refine hasDerivWithinAt_zero_of_pos_deriv_le_off_countable (w' := w₀') ht hS_cnt hV₀_cont
        (fun s _ => (isPosDefOn_diffLyapunov hp₁ hk_a3 hP_a).nonneg
          (z := (ψ_a s, e₂ s)) (mem_univ _))
        (hV₀_zero_of_or t ht htS (Or.inl he_R0)) hg_cont hgt
        (fun s hs_gt hVpos hsS => hd_active s (ht.trans hs_gt.le)
          (fun h0 => hVpos.ne' (hV₀_zero_of_or s (ht.trans hs_gt.le) hsS (Or.inl h0)))
          (fun h0 => hVpos.ne' (hV₀_zero_of_or s (ht.trans hs_gt.le) hsS (Or.inr h0))))
        fun s hs_gt hVpos hsS => ?_
      have he_Rs : morseGradVec K (E_R s) ≠ 0 :=
        fun h0 => hVpos.ne' (hV₀_zero_of_or s (ht.trans hs_gt.le) hsS (Or.inl h0))
      have hψs : ψ_a s ≠ 0 :=
        fun h0 => hVpos.ne' (hV₀_zero_of_or s (ht.trans hs_gt.le) hsS (Or.inr h0))
      simp only [w₀', he_Rs, hψs, or_self, ↓reduceIte]
      have hneg_diss := neg_dotProduct_mul_diffDiagJacobian_le hp₁ hk_a3 hP_a hQ_a hψs (e₂ s)
      have hVnn := (isPosDefOn_diffLyapunov hp₁ hk_a3 hP_a).nonneg
        (z := (ψ_a s, e₂ s)) (mem_univ _)
      dsimp at hVnn
      have h1 := diffGamma1_pos hk_a3 hP_a hQ_a; have h2 := diffGamma2_pos hp₁ hP_a hQ_a
      have h3 := Real.rpow_nonneg hVnn (1 / p); have hp_le := hpert_le s (ht.trans hs_gt.le)
      dsimp [g, V₀, ζ] at hneg_diss hp_le ⊢; nlinarith
    · by_cases hψ0 : ψ_a t = 0
      · simp only [w₀', he_R0, hψ0, or_true, ↓reduceIte]
        have he_τ0 : e_τ t = 0 := by
          by_contra hne; exact htS (Or.inl (Or.inl ⟨ht, he_R0, hψ0, hne⟩))
        have he₂0 : e₂ t = 0 := by dsimp [e₂]; rw [he_τ0, Matrix.mulVec_zero]
        obtain ⟨_, hE_R, he_Ω, hdyn, he_τ⟩ := hode t ht
        exact hasDerivWithinAt_diffLyapunov_zero_of_eq_zero hp₁ hp₂ k_a3 hP_a hψ0 he₂0
          (hasDerivWithinAt_attEsoPsi_of_ne_zero hJ he_R0 hE_R he_Ω hdyn)
          (hasDerivWithinAt_mulVec_const J⁻¹ he_τ)
      · exact hd_active t ht he_R0 hψ0
  refine ⟨fun t => w₀' t + dotProduct (e_Ω t) (morseGradVec K (E_R t)), fun t ht htS => ?_⟩
  obtain ⟨_, hE_R, _, _, _⟩ := hode t ht
  refine ⟨(((hd_V₀_off t ht htS).add (hasDerivWithinAt_morseFunction K hE_R)).congr
    (fun τ _ => attEsoLyapunov_def p k_a3 κ_a K J P_a (E_R τ) (e_Ω τ) (e_τ τ))
    (attEsoLyapunov_def p k_a3 κ_a K J P_a (E_R t) (e_Ω t) (e_τ t))), ?_, ?_⟩
  · rw [attEsoDissRate_def]
    have hcross : dotProduct (e_Ω t) (morseGradVec K (E_R t)) ≤
        (1 / (2 * k_a3 ^ 2 * hP_a.isHermitian.minEigenvalue)) * V₀ t -
          (κ_a - 1 / 2) * dotProduct (morseGradVec K (E_R t)) (morseGradVec K (E_R t)) -
          κ_a * (dotProduct (morseGradVec K (E_R t)) (morseGradVec K (E_R t))) ^ (1 / p) := by
      rw [dotProduct_comm, dotProduct_morseGradVec_eq_of_attEsoPsi (p := p) (by linarith)
        κ_a K (E_R t) (e_Ω t)]
      have hyoung := dotProduct_le_half_sum_sq (morseGradVec K (E_R t)) (ψ_a t)
      have hVbound := sq_mul_dotProduct_le_diffLyapunov hp₁ hk_a3.le hP_a (ψ_a t) (e₂ t)
      have hden_pos : 0 < k_a3 ^ 2 * hP_a.isHermitian.minEigenvalue :=
        mul_pos (sq_pos_of_pos hk_a3) hP_a.minEigenvalue_pos
      have hpsi_le : (1 / 2) * dotProduct (ψ_a t) (ψ_a t) ≤
          (1 / (2 * k_a3 ^ 2 * hP_a.isHermitian.minEigenvalue)) * V₀ t := by
        rw [show 1 / (2 * k_a3 ^ 2 * hP_a.isHermitian.minEigenvalue) * V₀ t =
          V₀ t / (2 * (k_a3 ^ 2 * hP_a.isHermitian.minEigenvalue)) by ring,
          le_div_iff₀ (mul_pos two_pos hden_pos)]
        dsimp [V₀]; linarith
      dsimp [ψ_a] at hyoung hpsi_le; linarith
    by_cases hor : morseGradVec K (E_R t) = 0 ∨ ψ_a t = 0
    · simp only [w₀', hor, ↓reduceIte, zero_add]
      have hV₀_zero := hV₀_zero_of_or t ht htS hor
      have hp_ne : (1 : ℝ) / p ≠ 0 := one_div_ne_zero (by linarith)
      have hpert_nn : 0 ≤ 2 * hP_a.isHermitian.maxEigenvalue *
          (hJ.isHermitian.minEigenvalue⁻¹ * τDotBar) * euclidNorm (ζ t) :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
          (lt_of_lt_of_le hP_a.minEigenvalue_pos
            hP_a.isHermitian.minEigenvalue_le_maxEigenvalue).le)
          (mul_nonneg (inv_nonneg.2 hJ.minEigenvalue_pos.le) hτBar)) (euclidNorm_nonneg _)
      dsimp [V₀, ψ_a, e₂, ζ, P_a] at hV₀_zero hcross hpert_nn ⊢
      rw [hV₀_zero] at hcross; rw [hV₀_zero, Real.zero_rpow hp_ne]; linarith
    · simp only [w₀', hor, ↓reduceIte]; push Not at hor
      have hneg_diss := neg_dotProduct_mul_diffDiagJacobian_le hp₁ hk_a3 hP_a hQ_a hor.2 (e₂ t)
      have hp_le := hpert_le t ht
      dsimp [V₀, ψ_a, e₂, ζ, P_a] at hneg_diss hp_le hcross ⊢; linarith
  · rintro ⟨hs0, hΩ0⟩; simp [w₀', hs0, hΩ0]

/-- Global Morse–Lyapunov dissipation on $\mathrm{SO}(3)$ when $\dot{\tau}_D = 0$:
$V_a$ is nonincreasing on $[t_0, \infty)$ and its right derivative off `attEsoSingularSet` is
nonpositive, vanishing if and only if $(E_R(t), e_\Omega(t), e_\tau(t)) \in S$. -/
theorem attitude_eso_dissipation_to_equilibrium_set
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {p k_a1 k_a2 k_a3 κ_a t₀ : ℝ} {K : Fin 3 → ℝ} {Q_a : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsAttitudeEsoGains p k_a1 k_a2 k_a3 κ_a K Q_a)
    {E_R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {e_Ω e_τ e_Ω' : ℝ → Fin 3 → ℝ}
    (hE_R_cont : ContinuousOn E_R (Ici t₀)) (he_Ω_cont : ContinuousOn e_Ω (Ici t₀))
    (he_τ_cont : ContinuousOn e_τ (Ici t₀))
    (hode : ∀ t ≥ t₀, HasAttitudeEsoErrorOdeAt J p k_a1 k_a2 k_a3 κ_a K
      E_R e_Ω e_τ (e_Ω' t) 0 (Ici t) t) :
    let V_a := fun τ => attEsoLyapunov p k_a3 κ_a K J (lyapunovSol2 k_a1 k_a2 Q_a)
      (E_R τ) (e_Ω τ) (e_τ τ)
    AntitoneOn V_a (Ici t₀) ∧
      ∃ v' : ℝ → ℝ, ∀ t ≥ t₀, t ∉ attEsoSingularSet p κ_a t₀ K E_R e_Ω e_τ →
        HasDerivWithinAt V_a (v' t) (Ici t) t ∧
        v' t ≤ attEsoDissRate p k_a3 κ_a K J hg.posDef_P.isHermitian hg.posDef_Q.isHermitian
          (E_R t) (e_Ω t) (e_τ t) ∧
        v' t ≤ 0 ∧ (v' t = 0 ↔ (E_R t, e_Ω t, e_τ t) ∈ attEsoEquilibriumSet) := by
  let P_a := lyapunovSol2 k_a1 k_a2 Q_a
  have hP_a : P_a.PosDef := hg.posDef_P; have hQ_a : Q_a.PosDef := hg.posDef_Q
  obtain ⟨v', hv'⟩ := exists_hasDerivWithinAt_attEsoLyapunov_off_singular (τDotBar := 0)
    (τ_D' := fun _ => 0) hJ hg le_rfl hE_R_cont he_Ω_cont he_τ_cont hode
    (fun _ _ => by simp [euclidNorm_zero])
  have hc1 := hg.2.2.2.2.2.2.choose_spec.choose_spec; have hc2 := diffGamma2_pos hg.1 hP_a hQ_a
  have hc3 : 0 < κ_a - 1 / 2 := by linarith [hg.2.2.2.2.2.1]
  have hc4 : 0 < κ_a := by linarith [hg.2.2.2.2.2.1]
  have hnonpos : ∀ t ≥ t₀, t ∉ attEsoSingularSet p κ_a t₀ K E_R e_Ω e_τ → v' t ≤ 0 := by
    intro t ht htS
    have hle := (hv' t ht htS).2.1
    rw [mul_zero, mul_zero, zero_mul, add_zero, attEsoDissRate_def] at hle
    have hV0_nn := (isPosDefOn_diffLyapunov hg.1 hg.2.2.2.2.1 hP_a).nonneg
      (z := (attEsoPsi p κ_a K (E_R t) (e_Ω t), J⁻¹ *ᵥ e_τ t)) (mem_univ _)
    dsimp at hV0_nn
    have hs_nn : 0 ≤ dotProduct (morseGradVec K (E_R t)) (morseGradVec K (E_R t)) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hr1 := Real.rpow_nonneg hV0_nn (1 / p); have hr2 := Real.rpow_nonneg hs_nn (1 / p)
    nlinarith
  have hVa_cont : ContinuousOn
      (fun τ => attEsoLyapunov p k_a3 κ_a K J P_a (E_R τ) (e_Ω τ) (e_τ τ)) (Ici t₀) :=
    (continuous_attEsoLyapunov hg.1 hg.2.1 k_a3 κ_a K J P_a).comp_continuousOn
      (hE_R_cont.prodMk (he_Ω_cont.prodMk he_τ_cont))
  refine ⟨antitoneOn_Ici_of_hasDerivWithinAt_Ici_nonpos_off_countable
    (countable_attEsoSingularSet hJ hg.2.2.1 hode) hVa_cont
    (fun t ht htS => (hv' t ht htS).1) hnonpos, v', fun t ht htS => ?_⟩
  obtain ⟨hd, hle, hzero_if⟩ := hv' t ht htS
  rw [mul_zero, mul_zero, zero_mul, add_zero] at hle
  refine ⟨hd, hle, hnonpos t ht htS, ⟨fun hv0 => ?_, fun hmem => ?_⟩⟩
  · rw [attEsoDissRate_def] at hle
    have hV0_nn := (isPosDefOn_diffLyapunov hg.1 hg.2.2.2.2.1 hP_a).nonneg
      (z := (attEsoPsi p κ_a K (E_R t) (e_Ω t), J⁻¹ *ᵥ e_τ t)) (mem_univ _)
    dsimp at hV0_nn
    have hs_nn : 0 ≤ dotProduct (morseGradVec K (E_R t)) (morseGradVec K (E_R t)) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hr1 := Real.rpow_nonneg hV0_nn (1 / p); have hr2 := Real.rpow_nonneg hs_nn (1 / p)
    have hV0_z : diffLyapunov p k_a3 P_a
        (attEsoPsi p κ_a K (E_R t) (e_Ω t)) (J⁻¹ *ᵥ e_τ t) = 0 := by nlinarith
    have hs_z : dotProduct (morseGradVec K (E_R t)) (morseGradVec K (E_R t)) = 0 := by nlinarith
    have hs_vec : morseGradVec K (E_R t) = 0 := by
      by_contra hne; exact (dotProduct_self_pos_iff.2 hne).ne' hs_z
    obtain ⟨hpsi0, hJtau0⟩ := Prod.mk.inj
      (((isPosDefOn_diffLyapunov hg.1 hg.2.2.2.2.1 hP_a).eq_zero_iff
        (z := (attEsoPsi p κ_a K (E_R t) (e_Ω t), J⁻¹ *ᵥ e_τ t)) (mem_univ _)).1 hV0_z)
    exact (attEsoEquilibriumSet_characterization hg.2.2.2.2.1 hg.2.2.1 hJ (hode t ht).1).1
      ⟨hs_vec, (diffZeta_eq_zero_iff hg.2.2.2.2.1).2 ⟨hpsi0, hJtau0⟩⟩
  · obtain ⟨hC, heΩ, _⟩ := mem_attEsoEquilibriumSet_iff.1 hmem
    exact hzero_if ⟨(morseGradVec_eq_zero_iff_mem_morseCriticalSet
      (hg.2.2.1.pos 2) hg.2.2.1.2.1 hg.2.2.1.2.2 (hode t ht).1).2 hC, heΩ⟩

/-- **Stationary counterexample to global equation `\eqref{eqn:Lyapunov Derivative Attitude ESO 4}`
(Section V-B, `README.md#formalization-notes` item 4)**: hover motion $R \equiv I$ paired with the
stationary observer
$\widehat{R} \equiv \mathrm{diag}(1,-1,-1) \in C$, $\widehat{\Omega} \equiv 0$,
$\widehat{\tau}_D \equiv 0$ satisfies `IsRotorcraftMotion` and `HasAttitudeEsoAt`, while
$V_a(t) = 2(K_2 + K_3) > 0$ and $\dot{V}_a(t) = 0 > -\Gamma_{a1} V_a - \Gamma_{a2} V_a^{1/p}$. -/
theorem counterexample_global_attEso_lyapunov_ineq
    {P : RotorcraftParams}
    {p k_a1 k_a2 k_a3 κ_a : ℝ} {K : Fin 3 → ℝ} {Q_a : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsAttitudeEsoGains p k_a1 k_a2 k_a3 κ_a K Q_a) :
    let R_c : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, -1]
    let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun _ => 1
    let RHat : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun _ => R_c
    let z3 : ℝ → Fin 3 → ℝ := fun _ => 0
    let V_a : ℝ → ℝ := fun t =>
      attEsoLyapunov p k_a3 κ_a K P.inertia (lyapunovSol2 k_a1 k_a2 Q_a)
        (attEsoErr (RHat t) (R t)) (angVelEsoErr (RHat t) (R t) (z3 t) (z3 t))
        (torqueDistEsoErr (z3 t) (z3 t))
    IsRotorcraftMotion P R z3 z3 z3 z3 (fun _ => P.mass * P.gravity) z3 z3 z3 ∧
      (∀ t : ℝ, HasAttitudeEsoAt P p k_a1 k_a2 k_a3 κ_a K RHat R z3 z3 z3 z3 t) ∧
      (∀ t : ℝ, V_a t = 2 * (K 1 + K 2) ∧ 0 < V_a t ∧ HasDerivAt V_a 0 t ∧
        -attEsoGamma1 k_a3 κ_a hg.posDef_P.isHermitian hg.posDef_Q.isHermitian * V_a t -
          attEsoGamma2 p κ_a hg.posDef_P.isHermitian hg.posDef_Q.isHermitian * V_a t ^ (1 / p) <
          0) := by
  let R_c : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, -1]
  have hRc_mem : R_c ∈ morseCriticalSet := by simp [R_c, mem_morseCriticalSet_iff]
  have hRc_SO : R_c ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := morseCriticalSet_subset_SO3 hRc_mem
  have hER : attEsoErr R_c 1 = R_c := by
    rw [attEsoErr_def, Matrix.mul_one, Matrix.diagonal_transpose]
  have hs0 : morseGradVec K R_c = 0 :=
    (morseGradVec_eq_zero_iff_mem_morseCriticalSet
      (hg.2.2.1.pos 2) hg.2.2.1.2.1 hg.2.2.1.2.2 hRc_SO).2 hRc_mem
  have heΩ0 : angVelEsoErr R_c 1 0 0 = 0 := by simp [angVelEsoErr_def]
  have hψ0 : attEsoPsi p κ_a K R_c 0 = 0 := by rw [attEsoPsi_of_morseGradVec_eq_zero p κ_a hs0]
  have hcross0 : TauCeti.crossProductMatrix ℝ (0 : Fin 3 → ℝ) = 0 := map_zero _
  refine ⟨fun t => ⟨0, 0, ?_⟩, fun t => ?_, fun t => ?_⟩
  · rw [HasRotorcraftDerivAt_def, HasSE3KinematicsAt_def]
    refine ⟨⟨Submonoid.one_mem _, by simp, hasDerivAt_const t (0 : Fin 3 → ℝ), ?_⟩,
      hasDerivAt_const t (0 : Fin 3 → ℝ), hasDerivAt_const t (0 : Fin 3 → ℝ), by simp,
      by simp [crossProduct]⟩
    rw [hcross0, Matrix.mul_zero]; exact hasDerivAt_matrix_iff.2 fun _ _ => hasDerivAt_const t _
  · rw [HasAttitudeEsoAt_def]; refine ⟨hRc_SO, ?_, ?_, ?_⟩
    · rw [hcross0, Matrix.mul_zero]; exact hasDerivAt_matrix_iff.2 fun _ _ => hasDerivAt_const t _
    · have hrhs : attEsoAngVelRhs P p k_a1 k_a3 κ_a K R_c 1 0 0 0 0 = 0 := by
        rw [attEsoAngVelRhs_def]; dsimp only
        rw [hER, heΩ0, hs0, morseGradDerivVec_zero_right, hψ0, holderPhi1_zero, hcross0]
        simp [crossProduct]
      rw [hrhs]; exact hasDerivAt_const t (0 : Fin 3 → ℝ)
    · rw [hER, heΩ0, hψ0, holderPhi2_zero, smul_zero, Matrix.mulVec_zero]
      exact hasDerivAt_const t (0 : Fin 3 → ℝ)
  · have hVt : ∀ _ : ℝ, attEsoLyapunov p k_a3 κ_a K P.inertia (lyapunovSol2 k_a1 k_a2 Q_a)
        (attEsoErr R_c 1) (angVelEsoErr R_c 1 0 0) (torqueDistEsoErr 0 0) = 2 * (K 1 + K 2) :=
      fun _ => by rw [attEsoLyapunov_def, hER, heΩ0, torqueDistEsoErr_def, sub_self,
        Matrix.mulVec_zero, hψ0, diffLyapunov_zero, zero_add, morseFunction_diag_one_neg_neg]
    have hVpos : 0 < 2 * (K 1 + K 2) := by
      have := hg.2.2.1.pos 1; have := hg.2.2.1.pos 2; linarith
    have hg1 := attEsoGamma1_pos hg; have hg2 := attEsoGamma2_pos hg
    have hrpos := Real.rpow_pos_of_pos hVpos (1 / p)
    exact ⟨hVt t, by dsimp; rw [hVt t]; exact hVpos,
      (hasDerivAt_const t (2 * (K 1 + K 2))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hVt),
      by dsimp; rw [hVt t]; nlinarith⟩

private noncomputable def rotX (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos θ, -Real.sin θ; 0, Real.sin θ, Real.cos θ]

private theorem rotX_zero : rotX 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [rotX]

private theorem rotX_mem_SO3 (θ : ℝ) : rotX θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hsc := Real.cos_sq_add_sin_sq θ
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  refine ⟨?_, by rw [Matrix.det_fin_three]; simp [rotX]; nlinarith [hsc]⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotX, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hsc]

private theorem continuous_rotX : Continuous rotX := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> dsimp [rotX] <;> fun_prop

private noncomputable def rotZ (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

private theorem rotZ_zero : rotZ 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [rotZ]

private theorem rotZ_mem_SO3 (θ : ℝ) : rotZ θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hsc := Real.cos_sq_add_sin_sq θ
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  refine ⟨?_, by rw [Matrix.det_fin_three]; simp [rotZ]; nlinarith [hsc]⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hsc]

private theorem continuous_rotZ : Continuous rotZ := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> dsimp [rotZ] <;> fun_prop

private theorem exists_nearby_sliding_sublevel_of_non_identity_critical
    {p κ_a : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2)
    {K : Fin 3 → ℝ} (hK : IsMorseWeightVec K) {R_c : Matrix (Fin 3) (Fin 3) ℝ}
    (hRc : R_c ∈ morseCriticalSet) (hne : R_c ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (E_R0 : Matrix (Fin 3) (Fin 3) ℝ) (e_Ω0 : Fin 3 → ℝ),
      E_R0 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      (∀ i j, |E_R0 i j - R_c i j| < ε) ∧ euclidNorm e_Ω0 < ε ∧
      attEsoPsi p κ_a K E_R0 e_Ω0 = 0 ∧ morseFunction K E_R0 < morseFunction K R_c := by
  have hRc_SO := morseCriticalSet_subset_SO3 hRc
  have hs_Rc := (morseGradVec_eq_zero_iff_mem_morseCriticalSet
    (hK.pos 2) hK.2.1 hK.2.2 hRc_SO).2 hRc
  have hex_curve : ∃ γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      γ 0 = R_c ∧ Continuous γ ∧ (∀ θ, γ θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      (∀ θ, Real.cos θ < 1 → morseFunction K (γ θ) < morseFunction K R_c) := by
    rcases (mem_morseCriticalSet_iff.1 hRc).resolve_left hne with rfl | rfl | rfl
    · refine ⟨fun θ => Matrix.diagonal ![1, -1, -1] * rotX θ, by simp [rotX_zero],
        continuous_const.mul continuous_rotX,
        fun θ => Submonoid.mul_mem _ hRc_SO (rotX_mem_SO3 θ), fun θ _ => ?_⟩
      rw [morseFunction_eq, morseFunction_eq]; simp [rotX, Matrix.mul_apply, Fin.sum_univ_three]
      have := hK.pos 1; have := hK.pos 2; nlinarith
    · refine ⟨fun θ => Matrix.diagonal ![-1, 1, -1] * rotZ θ, by simp [rotZ_zero],
        continuous_const.mul continuous_rotZ,
        fun θ => Submonoid.mul_mem _ hRc_SO (rotZ_mem_SO3 θ), fun θ _ => ?_⟩
      rw [morseFunction_eq, morseFunction_eq]; simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three]
      have := hK.2.2; nlinarith
    · refine ⟨fun θ => Matrix.diagonal ![-1, -1, 1] * rotX θ, by simp [rotX_zero],
        continuous_const.mul continuous_rotX,
        fun θ => Submonoid.mul_mem _ hRc_SO (rotX_mem_SO3 θ), fun θ _ => ?_⟩
      rw [morseFunction_eq, morseFunction_eq]; simp [rotX, Matrix.mul_apply, Fin.sum_univ_three]
      have := hK.2.1; nlinarith
  obtain ⟨γ, hγ0, hγ_cont, hγ_SO, hγ_lt⟩ := hex_curve
  let ω_slide : ℝ → Fin 3 → ℝ := fun θ => -attEsoPsi p κ_a K (γ θ) 0
  have hω0 : ω_slide 0 = 0 := by
    dsimp [ω_slide]; rw [hγ0, attEsoPsi_of_morseGradVec_eq_zero p κ_a hs_Rc, neg_zero]
  have hω_cont : Continuous (fun θ => euclidNorm (ω_slide θ)) := by
    have hc_norm : Continuous (euclidNorm (ι := Fin 3)) := by
      rw [funext euclidNorm_eq_sqrt_dotProduct]; simp only [dotProduct]; fun_prop
    exact hc_norm.comp
      (((continuous_attEsoPsi hp₀ hp₂ κ_a K).comp (hγ_cont.prodMk continuous_const)).neg)
  have hev1 : ∀ᶠ θ in 𝓝 0, ∀ i j : Fin 3, |γ θ i j - R_c i j| < ε := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    have hc : Continuous (fun θ => |γ θ i j - R_c i j|) := by fun_prop
    exact (hc.continuousAt (x := 0)).eventually
      (gt_mem_nhds (show |γ 0 i j - R_c i j| < ε by rw [hγ0, sub_self, abs_zero]; exact hε))
  have hev2 : ∀ᶠ θ in 𝓝 0, euclidNorm (ω_slide θ) < ε :=
    (hω_cont.continuousAt (x := 0)).eventually
      (gt_mem_nhds (show euclidNorm (ω_slide 0) < ε by rw [hω0, euclidNorm_zero]; exact hε))
  obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff.1 (hev1.and hev2)
  let δ := min (r / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hr) zero_lt_one
  have hδ_lt_r : dist δ 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have hcos_lt : Real.cos δ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos (left_mem_Icc.2 Real.pi_pos.le)
      ⟨hδ_pos.le, (min_le_right _ _).trans (by linarith [Real.two_le_pi])⟩ hδ_pos
  obtain ⟨hclose, hω_lt⟩ := hr_ball hδ_lt_r
  exact ⟨γ δ, ω_slide δ, hγ_SO δ, hclose, hω_lt, by ext i; simp [ω_slide, attEsoPsi_apply],
    hγ_lt δ hcos_lt⟩

/-- **Lyapunov instability of the three non-identity equilibria in $S$**: for each
$R_c \in C \setminus \{I\}$ and every $\varepsilon > 0$, there exists $(E_{R0}, e_{\Omega 0}, 0)$
within $\varepsilon$ of $(R_c, 0, 0)$ such that every unperturbed ($\dot{\tau}_D = 0$) rotational
ESO error trajectory starting at $(E_{R0}, e_{\Omega 0}, 0)$ leaves
$\{R \mid \max_{i,j} |R_{ij} - (R_c)_{ij}| \le 1\}$ in finite time. -/
theorem non_identity_attEso_equilibria_unstable
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {p k_a1 k_a2 k_a3 κ_a : ℝ} {K : Fin 3 → ℝ} {Q_a : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsAttitudeEsoGains p k_a1 k_a2 k_a3 κ_a K Q_a)
    {R_c : Matrix (Fin 3) (Fin 3) ℝ} (hRc : R_c ∈ morseCriticalSet) (hne : R_c ≠ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (E_R0 : Matrix (Fin 3) (Fin 3) ℝ) (e_Ω0 : Fin 3 → ℝ),
      E_R0 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      (∀ i j, |E_R0 i j - R_c i j| < ε) ∧ euclidNorm e_Ω0 < ε ∧
      morseFunction K E_R0 < morseFunction K R_c ∧
      ∀ (t₀ : ℝ) (E_R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (e_Ω e_τ e_Ω' : ℝ → Fin 3 → ℝ),
        ContinuousOn E_R (Ici t₀) → ContinuousOn e_Ω (Ici t₀) → ContinuousOn e_τ (Ici t₀) →
        E_R t₀ = E_R0 → e_Ω t₀ = e_Ω0 → e_τ t₀ = 0 →
        (∀ t ≥ t₀, HasAttitudeEsoErrorOdeAt J p k_a1 k_a2 k_a3 κ_a K
          E_R e_Ω e_τ (e_Ω' t) 0 (Ici t) t) →
        ∃ t ≥ t₀, ∃ i j : Fin 3, 1 < |E_R t i j - R_c i j| := by
  have hK := hg.2.2.1
  obtain ⟨E_R0, e_Ω0, hE_R0_SO, hclose, hω_lt, hψ0, hm_lt⟩ :=
    exists_nearby_sliding_sublevel_of_non_identity_critical (by linarith [hg.1]) hg.2.1
      hK hRc hne (lt_min hε zero_lt_one)
  refine ⟨E_R0, e_Ω0, hE_R0_SO, fun i j => (hclose i j).trans_le (min_le_left _ _),
    hω_lt.trans_le (min_le_left _ _), hm_lt, ?_⟩
  intro t₀ E_R e_Ω e_τ e_Ω' hER_c heΩ_c heτ_c hER0 heΩ0 heτ0 hode
  by_contra! hstay
  let P_a := lyapunovSol2 k_a1 k_a2 Q_a
  let V_a := fun τ => attEsoLyapunov p k_a3 κ_a K J P_a (E_R τ) (e_Ω τ) (e_τ τ)
  obtain ⟨hanti, v', hv'⟩ := attitude_eso_dissipation_to_equilibrium_set hJ hg
    hER_c heΩ_c heτ_c hode
  have hVa0 : V_a t₀ = morseFunction K E_R0 := by
    dsimp [V_a]; rw [attEsoLyapunov_def, hER0, heΩ0, heτ0, hψ0, Matrix.mulVec_zero,
      diffLyapunov_zero, zero_add]
  let K_set : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
    (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) ∩
      {R | ∀ i j, |R i j - R_c i j| ≤ 1} ∩ {R | morseFunction K R ≤ morseFunction K E_R0}
  have hcl1 : IsClosed {R : Matrix (Fin 3) (Fin 3) ℝ | ∀ i j, |R i j - R_c i j| ≤ 1} := by
    rw [show {R : Matrix (Fin 3) (Fin 3) ℝ | ∀ i j, |R i j - R_c i j| ≤ 1} =
      ⋂ i : Fin 3, ⋂ j : Fin 3, {R | |R i j - R_c i j| ≤ 1} by ext R; simp]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le (by fun_prop) continuous_const
  have hK_compact : IsCompact K_set :=
    (isCompact_specialOrthogonalGroup3.inter_right hcl1).inter_right
      (isClosed_le (continuous_morseFunction K) continuous_const)
  have hER_mem : ∀ t ≥ t₀, E_R t ∈ K_set := by
    intro t ht
    have hV_le : V_a t ≤ morseFunction K E_R0 := by
      rw [← hVa0]; exact hanti (le_rfl : t₀ ∈ Ici t₀) ht ht
    have hV0_nn := (isPosDefOn_diffLyapunov hg.1 hg.2.2.2.2.1 hg.posDef_P).nonneg
      (z := (attEsoPsi p κ_a K (E_R t) (e_Ω t), J⁻¹ *ᵥ e_τ t)) (mem_univ _)
    dsimp at hV0_nn
    exact ⟨⟨(hode t ht).1, hstay t ht⟩, show morseFunction K (E_R t) ≤ morseFunction K E_R0 by
      dsimp [V_a] at hV_le; rw [attEsoLyapunov_def] at hV_le; dsimp [P_a] at hV_le; linarith⟩
  let g_sq : Matrix (Fin 3) (Fin 3) ℝ → ℝ :=
    fun R => dotProduct (morseGradVec K R) (morseGradVec K R)
  have hg_cont : ContinuousOn g_sq K_set := by
    have hc : Continuous g_sq := by
      simp only [g_sq, dotProduct]; have := continuous_morseGradVec K; fun_prop
    exact hc.continuousOn
  obtain ⟨R_m, hRm_mem, hRm_min⟩ :=
    hK_compact.exists_isMinOn ⟨E_R t₀, hER_mem t₀ le_rfl⟩ hg_cont
  have hRm_not_C : R_m ∉ morseCriticalSet := by
    intro hC
    by_cases heq : R_m = R_c
    · subst heq; exact hm_lt.not_ge hRm_mem.2
    · have hbox : ∀ i j, |R_m i j - R_c i j| ≤ 1 := hRm_mem.1.2
      rcases mem_morseCriticalSet_iff.1 hC with rfl | rfl | rfl | rfl <;>
        rcases mem_morseCriticalSet_iff.1 hRc with rfl | rfl | rfl | rfl
      all_goals solve
        | exact heq rfl
        | (have h0 := hbox 0 0; simp at h0; norm_num at h0)
        | (have h1 := hbox 1 1; simp at h1; norm_num at h1)
  have hRm_grad_ne : morseGradVec K R_m ≠ 0 :=
    (morseGradVec_eq_zero_iff_mem_morseCriticalSet (hK.pos 2) hK.2.1 hK.2.2 hRm_mem.1.1).not.2
      hRm_not_C
  have hδ_pos : 0 < g_sq R_m := dotProduct_self_pos_iff.2 hRm_grad_ne
  have hrate_pos : 0 < (κ_a - 1 / 2) * g_sq R_m := mul_pos (by linarith [hg.2.2.2.2.2.1]) hδ_pos
  let T_esc := (morseFunction K E_R0 + 1) / ((κ_a - 1 / 2) * g_sq R_m)
  have hT_nn : 0 ≤ T_esc := div_nonneg (by
    have := morseFunction_nonneg_of_mem_SO3 (fun i => (hK.pos i).le) hE_R0_SO; linarith)
    hrate_pos.le
  have hVa_cont : ContinuousOn V_a (Icc t₀ (t₀ + T_esc)) :=
    ((continuous_attEsoLyapunov hg.1 hg.2.1 k_a3 κ_a K J P_a).comp_continuousOn
      (hER_c.prodMk (heΩ_c.prodMk heτ_c))).mono Icc_subset_Ici_self
  have hsub := image_sub_le_mul_sub_of_hasDerivWithinAt_Ici_off_countable
    (c := -((κ_a - 1 / 2) * g_sq R_m))
    (by linarith) (countable_attEsoSingularSet hJ hK hode) hVa_cont
    (fun s hs => (hv' s hs.1.1 hs.2).1) fun s hs => by
      have hle := (hv' s hs.1.1 hs.2).2.1; rw [attEsoDissRate_def] at hle
      have hV0_nn := (isPosDefOn_diffLyapunov hg.1 hg.2.2.2.2.1 hg.posDef_P).nonneg
        (z := (attEsoPsi p κ_a K (E_R s) (e_Ω s), J⁻¹ *ᵥ e_τ s)) (mem_univ _)
      dsimp at hV0_nn
      have hc1 := hg.2.2.2.2.2.2.choose_spec.choose_spec
      have hc2 := diffGamma2_pos hg.1 hg.posDef_P hg.posDef_Q
      have hc4 : 0 < κ_a := by linarith [hg.2.2.2.2.2.1]
      have hr1 := Real.rpow_nonneg hV0_nn (1 / p)
      have hr2 := Real.rpow_nonneg (hδ_pos.le.trans (hRm_min (hER_mem s hs.1.1))) (1 / p)
      have hgsq : g_sq R_m ≤ dotProduct (morseGradVec K (E_R s)) (morseGradVec K (E_R s)) :=
        hRm_min (hER_mem s hs.1.1)
      have hkap : 0 < κ_a - 1 / 2 := by linarith [hg.2.2.2.2.2.1]
      nlinarith
  have hcalc : -((κ_a - 1 / 2) * g_sq R_m) * (t₀ + T_esc - t₀) = -(morseFunction K E_R0 + 1) := by
    dsimp [T_esc]; rw [add_sub_cancel_left, neg_mul, mul_div_cancel₀ _ hrate_pos.ne']
  rw [hcalc, hVa0] at hsub
  have hVa_end_nn : 0 ≤ V_a (t₀ + T_esc) :=
    attEsoLyapunov_nonneg hg.1 hg.2.2.2.2.1 hK J hg.posDef_P
      (hode (t₀ + T_esc) (by linarith)).1 (e_Ω (t₀ + T_esc)) (e_τ (t₀ + T_esc))
  linarith

/-- Sublevel FFTS engine for the rotational ESO whenever $s_K(R)^\top s_K(R) \ge
\mu \langle K, I - R \rangle$ on $\{R \in \mathrm{SO}(3) \mid \langle K, I - R \rangle \le c\}$. -/
theorem attitude_eso_ffts_of_rayleigh_sublevel
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {p k_a1 k_a2 k_a3 κ_a t₀ c μ : ℝ} {K : Fin 3 → ℝ} {Q_a : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsAttitudeEsoGains p k_a1 k_a2 k_a3 κ_a K Q_a) (hμ : 0 < μ)
    (hray : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, morseFunction K R ≤ c →
      μ * morseFunction K R ≤ dotProduct (morseGradVec K R) (morseGradVec K R))
    {E_R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {e_Ω e_τ e_Ω' : ℝ → Fin 3 → ℝ}
    (hE_R_cont : ContinuousOn E_R (Ici t₀)) (he_Ω_cont : ContinuousOn e_Ω (Ici t₀))
    (he_τ_cont : ContinuousOn e_τ (Ici t₀))
    (hode : ∀ t ≥ t₀, HasAttitudeEsoErrorOdeAt J p k_a1 k_a2 k_a3 κ_a K
      E_R e_Ω e_τ (e_Ω' t) 0 (Ici t) t)
    (hV₀_sub : attEsoLyapunov p k_a3 κ_a K J (lyapunovSol2 k_a1 k_a2 Q_a)
      (E_R t₀) (e_Ω t₀) (e_τ t₀) ≤ c) :
    let V_a := fun τ => attEsoLyapunov p k_a3 κ_a K J (lyapunovSol2 k_a1 k_a2 Q_a)
      (E_R τ) (e_Ω τ) (e_τ τ)
    let Γ₁ := attEsoSublevelGamma1 μ k_a3 κ_a hg.posDef_P.isHermitian hg.posDef_Q.isHermitian
    let Γ₂ := attEsoSublevelGamma2 μ p κ_a hg.posDef_P.isHermitian hg.posDef_Q.isHermitian
    (∀ t ≥ t₀, V_a t ≤ V_a t₀) ∧
      (∀ t ≥ t₀ + fftsSettlingTimeBound (V_a t₀) Γ₁ Γ₂ (1 / p),
        V_a t = 0 ∧ E_R t = 1 ∧ e_Ω t = 0 ∧ e_τ t = 0) := by
  let P_a := lyapunovSol2 k_a1 k_a2 Q_a
  have hP_a : P_a.PosDef := hg.posDef_P; have hQ_a : Q_a.PosDef := hg.posDef_Q
  let V_a := fun τ => attEsoLyapunov p k_a3 κ_a K J P_a (E_R τ) (e_Ω τ) (e_τ τ)
  let Γ₁ := attEsoSublevelGamma1 μ k_a3 κ_a hP_a.isHermitian hQ_a.isHermitian
  let Γ₂ := attEsoSublevelGamma2 μ p κ_a hP_a.isHermitian hQ_a.isHermitian
  obtain ⟨hanti, v', hv'⟩ := attitude_eso_dissipation_to_equilibrium_set hJ hg
    hE_R_cont he_Ω_cont he_τ_cont hode
  have hVa_cont : ContinuousOn V_a (Ici t₀) :=
    (continuous_attEsoLyapunov hg.1 hg.2.1 k_a3 κ_a K J P_a).comp_continuousOn
      (hE_R_cont.prodMk (he_Ω_cont.prodMk he_τ_cont))
  have hVa_nn : ∀ t ≥ t₀, 0 ≤ V_a t := fun t ht =>
    attEsoLyapunov_nonneg hg.1 hg.2.2.2.2.1 hg.2.2.1 J hP_a (hode t ht).1 (e_Ω t) (e_τ t)
  have hα₁ : 1 / p < 1 := (div_lt_one (by linarith [hg.1])).2 hg.1
  obtain ⟨T, hT_nn, hT_le, hffts⟩ := scalar_ffts_of_hasDerivWithinAt_off_countable
    (countable_attEsoSingularSet hJ hg.2.2.1 hode) (attEsoSublevelGamma1_pos hμ hg)
    (attEsoSublevelGamma2_pos hμ hg) hα₁ hVa_cont hVa_nn
    (fun t ht _ htS => (hv' t ht htS).1) fun t ht _ htS => by
      have hle := (hv' t ht htS).2.1; rw [attEsoDissRate_def] at hle
      have hVt_le : V_a t ≤ c := (hanti (le_rfl : t₀ ∈ Ici t₀) ht ht).trans hV₀_sub
      have hV0_nn := (isPosDefOn_diffLyapunov hg.1 hg.2.2.2.2.1 hP_a).nonneg
        (z := (attEsoPsi p κ_a K (E_R t) (e_Ω t), J⁻¹ *ᵥ e_τ t)) (mem_univ _)
      dsimp at hV0_nn
      have hm_nn := morseFunction_nonneg_of_mem_SO3 (fun i => (hg.2.2.1.pos i).le) (hode t ht).1
      have hm_le : morseFunction K (E_R t) ≤ c := by
        dsimp [V_a] at hVt_le; rw [attEsoLyapunov_def] at hVt_le; linarith
      have hray_t := hray (E_R t) (hode t ht).1 hm_le
      have hrpow_ray : μ ^ (1 / p) * morseFunction K (E_R t) ^ (1 / p) ≤
          (dotProduct (morseGradVec K (E_R t)) (morseGradVec K (E_R t))) ^ (1 / p) := by
        rw [← Real.mul_rpow hμ.le hm_nn]
        exact Real.rpow_le_rpow (mul_nonneg hμ.le hm_nn) hray_t (by have := hg.1; positivity)
      have hsubadd := rpow_inv_add_ge_of_one_lt hV0_nn hm_nn hg.1
      have hΓ₁_le1 : Γ₁ ≤ diffGamma1 k_a3 hP_a.isHermitian hQ_a.isHermitian -
          1 / (2 * k_a3 ^ 2 * hP_a.isHermitian.minEigenvalue) := min_le_left _ _
      have hΓ₁_le2 : Γ₁ ≤ μ * (κ_a - 1 / 2) := min_le_right _ _
      have hΓ₂_le1 : Γ₂ ≤ diffGamma2 p hP_a.isHermitian hQ_a.isHermitian := min_le_left _ _
      have hΓ₂_le2 : Γ₂ ≤ μ ^ (1 / p) * κ_a := min_le_right _ _
      have hΓ₂_pos := attEsoSublevelGamma2_pos hμ hg
      have hkap : 0 < κ_a - 1 / 2 := by linarith [hg.2.2.2.2.2.1]
      have hkap0 : 0 < κ_a := by linarith [hg.2.2.2.2.2.1]
      have hr1 := Real.rpow_nonneg hV0_nn (1 / p); have hr2 := Real.rpow_nonneg hm_nn (1 / p)
      dsimp [V_a]; rw [attEsoLyapunov_def]; dsimp [P_a] at hle ⊢; nlinarith
  refine ⟨fun t ht => hanti (le_rfl : t₀ ∈ Ici t₀) ht ht, fun t ht => ?_⟩
  have ht₀ : t ≥ t₀ := by linarith
  have hVt0 : V_a t = 0 := hffts t (by linarith)
  exact ⟨hVt0, (attEsoLyapunov_eq_zero_iff hg.1 hg.2.2.2.2.1 hg.2.2.1 hJ hP_a
    (hode t ht₀).1).1 hVt0⟩

/-- **Local FFTS on $\{V_a(t_0) \le 3 K_3\}$ with exact paper decay constants**: when
$V_a(t_0) \le 3 K_3$ and $\dot{\tau}_D = 0$, $(E_R, e_\Omega, e_\tau)$ converges to $(I, 0, 0)$
within `fftsSettlingTimeBound (V_a t₀) Γ_{a1} Γ_{a2} (1 / p)`. -/
theorem attitude_eso_ffts_local
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {p k_a1 k_a2 k_a3 κ_a t₀ : ℝ} {K : Fin 3 → ℝ} {Q_a : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsAttitudeEsoGains p k_a1 k_a2 k_a3 κ_a K Q_a)
    {E_R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {e_Ω e_τ e_Ω' : ℝ → Fin 3 → ℝ}
    (hE_R_cont : ContinuousOn E_R (Ici t₀)) (he_Ω_cont : ContinuousOn e_Ω (Ici t₀))
    (he_τ_cont : ContinuousOn e_τ (Ici t₀))
    (hode : ∀ t ≥ t₀, HasAttitudeEsoErrorOdeAt J p k_a1 k_a2 k_a3 κ_a K
      E_R e_Ω e_τ (e_Ω' t) 0 (Ici t) t)
    (hV₀_sub : attEsoLyapunov p k_a3 κ_a K J (lyapunovSol2 k_a1 k_a2 Q_a)
      (E_R t₀) (e_Ω t₀) (e_τ t₀) ≤ 3 * K 2) :
    let V_a := fun τ => attEsoLyapunov p k_a3 κ_a K J (lyapunovSol2 k_a1 k_a2 Q_a)
      (E_R τ) (e_Ω τ) (e_τ τ)
    let Γ₁ := attEsoGamma1 k_a3 κ_a hg.posDef_P.isHermitian hg.posDef_Q.isHermitian
    let Γ₂ := attEsoGamma2 p κ_a hg.posDef_P.isHermitian hg.posDef_Q.isHermitian
    (∀ t ≥ t₀, V_a t ≤ V_a t₀) ∧
      (∀ t ≥ t₀ + fftsSettlingTimeBound (V_a t₀) Γ₁ Γ₂ (1 / p),
        V_a t = 0 ∧ E_R t = 1 ∧ e_Ω t = 0 ∧ e_τ t = 0) := by
  have hsub := attitude_eso_ffts_of_rayleigh_sublevel (μ := 1) (c := 3 * K 2) hJ hg zero_lt_one
    (fun R hR hm => by
      rw [one_mul]
      exact morseFunction_le_dotProduct_morseGradVec_of_morseFunction_le_three_mul
        hg.2.2.1.1 hg.2.2.1.2.1.le hg.2.2.1.2.2.le hR hm)
    hE_R_cont he_Ω_cont he_τ_cont hode hV₀_sub
  simpa only [attEsoSublevelGamma1_one, attEsoSublevelGamma2_one] using hsub

/-- **Almost-global FFTS of the rotational ESO on every sublevel $\{V_a(t_0) \le c\}$ with
$c < 2(K_2 + K_3)$ (Theorem 3)**. -/
theorem attitude_eso_ag_ffts
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {p k_a1 k_a2 k_a3 κ_a t₀ c : ℝ} {K : Fin 3 → ℝ} {Q_a : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsAttitudeEsoGains p k_a1 k_a2 k_a3 κ_a K Q_a) (hc : c < 2 * (K 1 + K 2)) :
    ∃ μ > 0, μ ≤ 1 ∧
      ∀ {E_R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {e_Ω e_τ e_Ω' : ℝ → Fin 3 → ℝ},
        ContinuousOn E_R (Ici t₀) → ContinuousOn e_Ω (Ici t₀) → ContinuousOn e_τ (Ici t₀) →
        (∀ t ≥ t₀, HasAttitudeEsoErrorOdeAt J p k_a1 k_a2 k_a3 κ_a K
          E_R e_Ω e_τ (e_Ω' t) 0 (Ici t) t) →
        attEsoLyapunov p k_a3 κ_a K J (lyapunovSol2 k_a1 k_a2 Q_a)
          (E_R t₀) (e_Ω t₀) (e_τ t₀) ≤ c →
        let V_a := fun τ => attEsoLyapunov p k_a3 κ_a K J (lyapunovSol2 k_a1 k_a2 Q_a)
          (E_R τ) (e_Ω τ) (e_τ τ)
        let Γ₁ := attEsoSublevelGamma1 μ k_a3 κ_a hg.posDef_P.isHermitian hg.posDef_Q.isHermitian
        let Γ₂ := attEsoSublevelGamma2 μ p κ_a hg.posDef_P.isHermitian hg.posDef_Q.isHermitian
        (∀ t ≥ t₀, V_a t ≤ V_a t₀) ∧
          (∀ t ≥ t₀ + fftsSettlingTimeBound (V_a t₀) Γ₁ Γ₂ (1 / p),
            V_a t = 0 ∧ E_R t = 1 ∧ e_Ω t = 0 ∧ e_τ t = 0) := by
  obtain ⟨μ, hμ_pos, hμ_le, hray⟩ := exists_pos_rayleigh_morseGradVec_on_sublevel hg.2.2.1 hc
  exact ⟨μ, hμ_pos, hμ_le, fun hER hΩ hτ hode hsub =>
    attitude_eso_ffts_of_rayleigh_sublevel hJ hg hμ_pos hray hER hΩ hτ hode hsub⟩

/-- **Remark 2 (Time-varying torque disturbance robustness / PFTS of the rotational ESO)**:
under $\|\dot{\tau}_D(t)\| \le \bar{\dot{\tau}}_D$ and $\Gamma_{a1} >
\lambda_{\max}(\mathcal{P}_a) / \lambda_{\min}(\mathcal{P}_a)$, $\{V_a \le 3 K_3\}$ is
forward-invariant and $V_a$ enters `pftsResidualBound` within `pftsSettlingTimeBound`. -/
theorem attitude_eso_pfts_disturbance
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {p k_a1 k_a2 k_a3 κ_a t₀ τDotBar θ₀ : ℝ} {K : Fin 3 → ℝ} {Q_a : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsAttitudeEsoGains p k_a1 k_a2 k_a3 κ_a K Q_a)
    (hτBar : 0 ≤ τDotBar) (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1)
    (hmargin : 0 < attEsoGamma1 k_a3 κ_a hg.posDef_P.isHermitian hg.posDef_Q.isHermitian -
      hg.posDef_P.isHermitian.maxEigenvalue / hg.posDef_P.isHermitian.minEigenvalue)
    {E_R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {e_Ω e_τ e_Ω' τ_D' : ℝ → Fin 3 → ℝ}
    (hE_R_cont : ContinuousOn E_R (Ici t₀)) (he_Ω_cont : ContinuousOn e_Ω (Ici t₀))
    (he_τ_cont : ContinuousOn e_τ (Ici t₀))
    (hode : ∀ t ≥ t₀, HasAttitudeEsoErrorOdeAt J p k_a1 k_a2 k_a3 κ_a K
      E_R e_Ω e_τ (e_Ω' t) (τ_D' t) (Ici t) t)
    (hτ_bound : ∀ t ≥ t₀, euclidNorm (τ_D' t) ≤ τDotBar)
    (hV₀_lt : attEsoLyapunov p k_a3 κ_a K J (lyapunovSol2 k_a1 k_a2 Q_a)
      (E_R t₀) (e_Ω t₀) (e_τ t₀) < 3 * K 2)
    (hη_lt : hg.posDef_P.isHermitian.maxEigenvalue *
        (hJ.isHermitian.minEigenvalue⁻¹ * τDotBar) ^ 2 <
      (attEsoGamma1 k_a3 κ_a hg.posDef_P.isHermitian hg.posDef_Q.isHermitian -
        hg.posDef_P.isHermitian.maxEigenvalue / hg.posDef_P.isHermitian.minEigenvalue) *
      (3 * K 2)) :
    let hP_a := hg.posDef_P; let hQ_a := hg.posDef_Q
    let V_a := fun τ => attEsoLyapunov p k_a3 κ_a K J (lyapunovSol2 k_a1 k_a2 Q_a)
      (E_R τ) (e_Ω τ) (e_τ τ)
    let lam₁ := attEsoGamma1 k_a3 κ_a hP_a.isHermitian hQ_a.isHermitian -
      hP_a.isHermitian.maxEigenvalue / hP_a.isHermitian.minEigenvalue
    let lam₂ := attEsoGamma2 p κ_a hP_a.isHermitian hQ_a.isHermitian
    let η := hP_a.isHermitian.maxEigenvalue * (hJ.isHermitian.minEigenvalue⁻¹ * τDotBar) ^ 2
    (∀ t ≥ t₀, V_a t ≤ 3 * K 2) ∧
      ∃ T ∈ Icc t₀ (pftsSettlingTimeBound t₀ (V_a t₀) lam₁ lam₂ (1 / p) θ₀),
        ∀ t ≥ T, V_a t ≤ pftsResidualBound lam₁ lam₂ (1 / p) η θ₀ := by
  let P_a := lyapunovSol2 k_a1 k_a2 Q_a
  have hP_a : P_a.PosDef := hg.posDef_P; have hQ_a : Q_a.PosDef := hg.posDef_Q
  let V_a := fun τ => attEsoLyapunov p k_a3 κ_a K J P_a (E_R τ) (e_Ω τ) (e_τ τ)
  let lam₁ := attEsoGamma1 k_a3 κ_a hP_a.isHermitian hQ_a.isHermitian -
    hP_a.isHermitian.maxEigenvalue / hP_a.isHermitian.minEigenvalue
  let lam₂ := attEsoGamma2 p κ_a hP_a.isHermitian hQ_a.isHermitian
  let δBar := hJ.isHermitian.minEigenvalue⁻¹ * τDotBar
  let η := hP_a.isHermitian.maxEigenvalue * δBar ^ 2
  have hlam₂_pos := attEsoGamma2_pos hg
  have hPmax_pos := lt_of_lt_of_le hP_a.minEigenvalue_pos
    hP_a.isHermitian.minEigenvalue_le_maxEigenvalue
  have hη_nn : 0 ≤ η := mul_nonneg hPmax_pos.le (sq_nonneg _)
  let S_a := attEsoSingularSet p κ_a t₀ K E_R e_Ω e_τ
  have hS_cnt : S_a.Countable := countable_attEsoSingularSet hJ hg.2.2.1 hode
  have hVa_cont : ContinuousOn V_a (Ici t₀) :=
    (continuous_attEsoLyapunov hg.1 hg.2.1 k_a3 κ_a K J P_a).comp_continuousOn
      (hE_R_cont.prodMk (he_Ω_cont.prodMk he_τ_cont))
  have hVa_nn : ∀ t ≥ t₀, 0 ≤ V_a t := fun t ht =>
    attEsoLyapunov_nonneg hg.1 hg.2.2.2.2.1 hg.2.2.1 J hP_a (hode t ht).1 (e_Ω t) (e_τ t)
  obtain ⟨v', hv'⟩ := exists_hasDerivWithinAt_attEsoLyapunov_off_singular hJ hg hτBar
    hE_R_cont he_Ω_cont he_τ_cont hode hτ_bound
  have hv'_sub : ∀ t ≥ t₀, V_a t ≤ 3 * K 2 → t ∉ S_a →
      v' t ≤ -lam₁ * V_a t - lam₂ * V_a t ^ (1 / p) + η := by
    intro t ht hVle htS
    have hle := (hv' t ht htS).2.1; rw [attEsoDissRate_def] at hle
    let ψ_t := attEsoPsi p κ_a K (E_R t) (e_Ω t); let e₂_t := J⁻¹ *ᵥ e_τ t
    let ζ_t := diffZeta p k_a3 ψ_t e₂_t; let V₀_t := diffLyapunov p k_a3 P_a ψ_t e₂_t
    have hV0_nn := (isPosDefOn_diffLyapunov hg.1 hg.2.2.2.2.1 hP_a).nonneg
      (z := (ψ_t, e₂_t)) (mem_univ _)
    dsimp at hV0_nn
    have hm_nn := morseFunction_nonneg_of_mem_SO3 (fun i => (hg.2.2.1.pos i).le) (hode t ht).1
    have hm_le : morseFunction K (E_R t) ≤ 3 * K 2 := by
      dsimp [V_a] at hVle; rw [attEsoLyapunov_def] at hVle; linarith
    have hray_t := morseFunction_le_dotProduct_morseGradVec_of_morseFunction_le_three_mul
      hg.2.2.1.1 hg.2.2.1.2.1.le hg.2.2.1.2.2.le (hode t ht).1 hm_le
    have hrpow_ray := Real.rpow_le_rpow (z := 1 / p) hm_nn hray_t (by have := hg.1; positivity)
    have hsubadd := rpow_inv_add_ge_of_one_lt hV0_nn hm_nn hg.1
    have hyoung : 2 * hP_a.isHermitian.maxEigenvalue * δBar * euclidNorm ζ_t ≤
        hP_a.isHermitian.maxEigenvalue * euclidNorm ζ_t ^ 2 + η := by
      dsimp [η]; nlinarith [sq_nonneg (euclidNorm ζ_t - δBar), hPmax_pos]
    have hζ_sq : hP_a.isHermitian.maxEigenvalue * euclidNorm ζ_t ^ 2 ≤
        (hP_a.isHermitian.maxEigenvalue / hP_a.isHermitian.minEigenvalue) * V_a t := by
      have hb := (diffLyapunov_bounds p k_a3 hP_a.isHermitian ψ_t e₂_t).1
      rw [div_mul_eq_mul_div, le_div_iff₀ hP_a.minEigenvalue_pos]
      have hV0_le_Va : V₀_t ≤ V_a t := by
        dsimp [V_a, V₀_t, ψ_t, e₂_t]; rw [attEsoLyapunov_def]; linarith
      nlinarith [hPmax_pos]
    have hΓ1_le1 : attEsoGamma1 k_a3 κ_a hP_a.isHermitian hQ_a.isHermitian ≤
        diffGamma1 k_a3 hP_a.isHermitian hQ_a.isHermitian -
          1 / (2 * k_a3 ^ 2 * hP_a.isHermitian.minEigenvalue) := min_le_left _ _
    have hΓ1_le2 : attEsoGamma1 k_a3 κ_a hP_a.isHermitian hQ_a.isHermitian ≤ κ_a - 1 / 2 :=
      min_le_right _ _
    have hΓ2_le1 : lam₂ ≤ diffGamma2 p hP_a.isHermitian hQ_a.isHermitian := min_le_left _ _
    have hΓ2_le2 : lam₂ ≤ κ_a := min_le_right _ _
    have hkap : 0 < κ_a - 1 / 2 := by linarith [hg.2.2.2.2.2.1]
    have hkap0 : 0 < κ_a := by linarith [hg.2.2.2.2.2.1]
    have hr1 := Real.rpow_nonneg hV0_nn (1 / p); have hr2 := Real.rpow_nonneg hm_nn (1 / p)
    have hVa_eq : V_a t = V₀_t + morseFunction K (E_R t) :=
      attEsoLyapunov_def p k_a3 κ_a K J P_a (E_R t) (e_Ω t) (e_τ t)
    dsimp [lam₁, δBar, ψ_t, e₂_t, ζ_t, V₀_t, P_a] at hle hyoung hζ_sq ⊢
    rw [hVa_eq] at hζ_sq ⊢; nlinarith
  have hinv : ∀ t ≥ t₀, V_a t ≤ 3 * K 2 := by
    intro t ht; by_contra! hgt
    let c₀ := max (V_a t₀) (η / lam₁)
    have hc₀_lt : c₀ < 3 * K 2 := max_lt hV₀_lt ((div_lt_iff₀ hmargin).2 (by linarith))
    let A₁ := {s ∈ Icc t₀ t | V_a s ≤ c₀}
    have hA₁_bdd : BddAbove A₁ := ⟨t, fun s hs => hs.1.2⟩
    have hA₁_cl : IsClosed A₁ := by
      rw [show A₁ = Icc t₀ t ∩ V_a ⁻¹' Iic c₀ by ext s; simp [A₁]]
      exact (hVa_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    set s₁ := sSup A₁
    have hs₁_mem : s₁ ∈ A₁ := hA₁_cl.csSup_mem ⟨t₀, ⟨le_rfl, ht⟩, le_max_left _ _⟩ hA₁_bdd
    have hs₁_lt_t : s₁ < t := lt_of_le_of_ne hs₁_mem.1.2 fun heq => by
      rw [heq] at hs₁_mem; linarith [hs₁_mem.2]
    have hgt_c₀ : ∀ u ∈ Ioc s₁ t, c₀ < V_a u := fun u hu => by
      by_contra! hle
      exact hu.1.not_ge (le_csSup hA₁_bdd ⟨⟨hs₁_mem.1.1.trans hu.1.le, hu.2⟩, hle⟩)
    let A₂ := {s ∈ Icc s₁ t | 3 * K 2 ≤ V_a s}
    have hA₂_bdd : BddBelow A₂ := ⟨s₁, fun s hs => hs.1.1⟩
    have hA₂_cl : IsClosed A₂ := by
      rw [show A₂ = Icc s₁ t ∩ V_a ⁻¹' Ici (3 * K 2) by ext s; simp [A₂]]
      exact (hVa_cont.mono (fun u (hu : u ∈ Icc s₁ t) =>
        hs₁_mem.1.1.trans hu.1)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    set s₂ := sInf A₂
    have hs₂_mem : s₂ ∈ A₂ := hA₂_cl.csInf_mem ⟨t, ⟨hs₁_lt_t.le, le_rfl⟩, hgt.le⟩ hA₂_bdd
    have hs₁_lt_s₂ : s₁ < s₂ := lt_of_le_of_ne hs₂_mem.1.1 fun heq => by
      rw [← heq] at hs₂_mem; linarith [hs₁_mem.2, hs₂_mem.2]
    have hle_3K : ∀ u ∈ Ico s₁ s₂, V_a u ≤ 3 * K 2 := fun u hu => by
      by_contra! hgt_u
      exact hu.2.not_ge (csInf_le hA₂_bdd ⟨⟨hu.1, hu.2.le.trans hs₂_mem.1.2⟩, hgt_u.le⟩)
    have hev : ∀ᶠ u in 𝓝[>] s₁, V_a s₂ ≤ V_a u := by
      filter_upwards [Ioo_mem_nhdsGT hs₁_lt_s₂] with u (hu : u ∈ Ioo s₁ s₂)
      exact antitoneOn_Icc_of_hasDerivWithinAt_Ici_nonpos_off_countable hS_cnt
        (hVa_cont.mono fun τ (hτ : τ ∈ Icc u s₂) => hs₁_mem.1.1.trans (hu.1.le.trans hτ.1))
        (fun τ (hτ : τ ∈ Ico u s₂ \ S_a) =>
          (hv' τ (hs₁_mem.1.1.trans (hu.1.le.trans hτ.1.1)) hτ.2).1)
        (fun τ (hτ : τ ∈ Ico u s₂ \ S_a) => by
          have hτ_gt := hgt_c₀ τ ⟨hu.1.trans_le hτ.1.1, hτ.1.2.le.trans hs₂_mem.1.2⟩
          have hτ_le := hle_3K τ ⟨hu.1.le.trans hτ.1.1, hτ.1.2⟩
          have hη_le_τ : η ≤ lam₁ * V_a τ := by
            have h1 := (div_le_iff₀ hmargin).1 ((le_max_right (V_a t₀) (η / lam₁)).trans hτ_gt.le)
            linarith
          have hv_le := hv'_sub τ (hs₁_mem.1.1.trans (hu.1.le.trans hτ.1.1)) hτ_le hτ.2
          have hr_nn :=
            Real.rpow_nonneg (hVa_nn τ (hs₁_mem.1.1.trans (hu.1.le.trans hτ.1.1))) (1 / p)
          nlinarith)
        (left_mem_Icc.2 hu.2.le) (right_mem_Icc.2 hu.2.le) hu.2.le
    have hcont_s₁ : Tendsto V_a (𝓝[>] s₁) (𝓝 (V_a s₁)) :=
      (hVa_cont s₁ hs₁_mem.1.1).tendsto.mono_left (nhdsWithin_le_iff.2 (by
        filter_upwards [self_mem_nhdsWithin] with u (hu : s₁ < u) using hs₁_mem.1.1.trans hu.le))
    linarith [ge_of_tendsto hcont_s₁ hev, hs₁_mem.2, hs₂_mem.2]
  have hα₀ : 0 < 1 / p := by have := hg.1; positivity
  have hα₁ : 1 / p < 1 := (div_lt_one (by linarith [hg.1])).2 hg.1
  exact ⟨hinv, scalar_pfts_of_hasDerivWithinAt_off_countable hS_cnt hmargin hlam₂_pos hα₀ hα₁
    hη_nn hθ₀ hθ₁ hVa_cont hVa_nn (fun t ht _ htS => (hv' t ht htS).1)
    (fun t ht _ htS => hv'_sub t ht (hinv t ht) htS)⟩

end AttitudeESODissipation

end Papers.arxiv_2306_08090
