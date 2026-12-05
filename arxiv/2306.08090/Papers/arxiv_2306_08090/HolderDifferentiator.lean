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

public import Papers.arxiv_2306_08090.AugmentedLyapunov

/-!
# Hölder-Continuous Fast Finite-Time Stable Differentiator (HC-FFTSD, Theorem 1)

Under standard Lean axioms, this module formalizes the trajectory-level perturbed, unperturbed,
and sliding-zero right derivatives of the Hölder Lyapunov candidate $V(e_1, e_2)$, right-isolation
countability of the non-differentiability locus $\{t \ge t_0 \mid e_1(t) = 0 \wedge e_2(t) \ne 0\}$,
and Theorem 1 of Wang, Hamrah, Sanyal, and Glauser
(`arXiv:2306.08090v1`).

## Main declarations

* `Papers.arxiv_2306_08090.hasDerivWithinAt_diffLyapunov_perturbed_of_ne_zero`,
  `Papers.arxiv_2306_08090.hasDerivWithinAt_diffLyapunov_of_ne_zero`:
  trajectory-level right derivatives of $V(e_1, e_2)$ away from $e_1(t) = 0$.
* `Papers.arxiv_2306_08090.hasDerivWithinAt_diffLyapunov_zero_of_eq_zero`,
  `Papers.arxiv_2306_08090.countable_singular_set_diffLyapunov`,
  `Papers.arxiv_2306_08090.exists_hasDerivWithinAt_diffLyapunov_off_singular`:
  sliding-zero right derivative $0$ at $(e_1, e_2) = (0, 0)$, countability of the isolated
  crossing set $\{e_1 = 0 \wedge e_2 \ne 0\}$, and unified off-countable FFTS differential
  inequality.
* `Papers.arxiv_2306_08090.holder_differentiator_ffts`,
  `Papers.arxiv_2306_08090.holder_differentiator_fts`,
  `Papers.arxiv_2306_08090.benchmark_holderDifferentiator_nonvacuous`:
  Theorem 1 (fast finite-time and finite-time convergence of the HC-FFTSD) and benchmark witness.

## Source correspondence

* `IEEE_TCST_FFTSESO.tex`, Section III
  (`\label{thr:FFTS Differentiator}`, lines 255–419).

## Formalization Notes

None.
-/

public section

open Set Filter Topology Real Matrix

namespace Papers.arxiv_2306_08090

/-! ### Trajectory-level right derivatives of `V(e₁, e₂)` and Theorem 1 -/

private theorem hasDerivWithinAt_quadForm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) {ζ : ℝ → ι → ℝ} {ζ' : ι → ℝ} {s : Set ℝ} {t : ℝ}
    (hζ : HasDerivWithinAt ζ ζ' s t) :
    HasDerivWithinAt (fun τ => dotProduct (ζ τ) (M *ᵥ ζ τ))
      (2 * dotProduct (ζ t) (M *ᵥ ζ')) s t := by
  have hpi : ∀ i, HasDerivWithinAt (fun τ => ζ τ i) (ζ' i) s t :=
    fun i => (hasDerivWithinAt_pi.1 hζ) i
  have hmul : ∀ i, HasDerivWithinAt (fun τ => (M *ᵥ ζ τ) i) ((M *ᵥ ζ') i) s t := by
    intro i
    have hrow : ∀ j ∈ (Finset.univ : Finset ι),
        HasDerivWithinAt (fun τ => M i j * ζ τ j) (M i j * ζ' j) s t :=
      fun j _ => (hpi j).const_mul (M i j)
    convert HasDerivWithinAt.sum hrow using 1
    · ext τ; simp [Matrix.mulVec, dotProduct]
    · simp [Matrix.mulVec, dotProduct]
  have hsum : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivWithinAt (fun τ => ζ τ i * (M *ᵥ ζ τ) i)
        (ζ' i * (M *ᵥ ζ t) i + ζ t i * (M *ᵥ ζ') i) s t :=
    fun i _ => (hpi i).mul (hmul i)
  have hsym : dotProduct ζ' (M *ᵥ ζ t) = dotProduct (ζ t) (M *ᵥ ζ') := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  convert HasDerivWithinAt.sum hsum using 1
  · ext τ; simp [dotProduct]
  · have hexp : (∑ i : ι, (ζ' i * (M *ᵥ ζ t) i + ζ t i * (M *ᵥ ζ') i)) =
        dotProduct ζ' (M *ᵥ ζ t) + dotProduct (ζ t) (M *ᵥ ζ') := by
      simp [dotProduct, Finset.sum_add_distrib]
    rw [hexp, hsym]; ring

/-- **General perturbed right derivative of `diffLyapunov` away from `e₁ t = 0`**: along any
trajectory satisfying $\dot{e}_1 = -k_1 \phi_1(e_1) + e_2 + \delta_1$ and
$\dot{e}_2 = -k_2 \phi_2(e_1) + \delta_2$ at $t$ with $e_1(t) \ne 0$,
$\dot{V} = -\zeta^\top (\mathcal{Q} \mathcal{D}(e_1)) \zeta +
2 \zeta^\top \mathcal{P} [\phi_1'(e_1)\delta_1; \delta_2]$. -/
theorem hasDerivWithinAt_diffLyapunov_perturbed_of_ne_zero {n : ℕ} {p k₁ k₂ k₃ : ℝ}
    (hp₁ : 1 < p) {Pstar Qstar : Matrix (Fin 2) (Fin 2) ℝ} (hP_symm : Pstar.IsSymm)
    (hLyap : (companionMatrix2 k₁ k₂)ᵀ * Pstar + Pstar * companionMatrix2 k₁ k₂ = -Qstar)
    {e₁ e₂ : ℝ → Fin n → ℝ} {δ₁ δ₂ : Fin n → ℝ} {s : Set ℝ} {t : ℝ}
    (he₁_ne : e₁ t ≠ 0)
    (he₁ : HasDerivWithinAt e₁ (-k₁ • holderPhi1 p k₃ (e₁ t) + e₂ t + δ₁) s t)
    (he₂ : HasDerivWithinAt e₂ (-k₂ • holderPhi2 p k₃ (e₁ t) + δ₂) s t) :
    HasDerivWithinAt (fun τ => diffLyapunov p k₃ Pstar (e₁ τ) (e₂ τ))
      (-dotProduct (diffZeta p k₃ (e₁ t) (e₂ t))
          ((augmentMatrix2 n Qstar * diffDiagJacobian p k₃ (e₁ t)) *ᵥ
            diffZeta p k₃ (e₁ t) (e₂ t)) +
        2 * dotProduct (diffZeta p k₃ (e₁ t) (e₂ t))
          (augmentMatrix2 n Pstar *ᵥ
            Sum.elim (holderPhi1Jacobian p k₃ (e₁ t) *ᵥ δ₁) δ₂)) s t := by
  let Φ := holderPhi1Jacobian p k₃ (e₁ t)
  have hd_phi1 := hasDerivWithinAt_holderPhi1 p k₃ he₁ he₁_ne
  let ζ' : Fin n ⊕ Fin n → ℝ :=
    Sum.elim (Φ *ᵥ (-k₁ • holderPhi1 p k₃ (e₁ t) + e₂ t + δ₁))
      (-k₂ • holderPhi2 p k₃ (e₁ t) + δ₂)
  have hd_zeta : HasDerivWithinAt (fun τ => diffZeta p k₃ (e₁ τ) (e₂ τ)) ζ' s t := by
    simp_rw [diffZeta_def]
    rw [hasDerivWithinAt_pi]
    intro idx; cases idx with
    | inl i => exact (hasDerivWithinAt_pi.1 hd_phi1) i
    | inr i => exact (hasDerivWithinAt_pi.1 he₂) i
  have hd_V := hasDerivWithinAt_quadForm (isSymm_augmentMatrix2 n hP_symm) hd_zeta
  simp_rw [diffLyapunov_def]
  refine hd_V.congr_deriv ?_
  let ζ := diffZeta p k₃ (e₁ t) (e₂ t)
  let DA := diffDiagJacobian p k₃ (e₁ t) * augmentMatrix2 n (companionMatrix2 k₁ k₂)
  let P := augmentMatrix2 n Pstar
  have hζ'_split : ζ' = DA *ᵥ ζ + Sum.elim (Φ *ᵥ δ₁) δ₂ := by
    dsimp [ζ', DA, ζ, Φ]
    rw [diffZeta_def, ← holderPhi1Jacobian_mulVec_holderPhi1 hp₁ k₃ (e₁ t)]
    ext idx; cases idx with
    | inl i =>
        simp [diffDiagJacobian_def, augmentMatrix2_def, companionMatrix2_def,
          Matrix.fromBlocks_multiply, Matrix.fromBlocks_mulVec, Matrix.mulVec_add,
          Matrix.mulVec_neg, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, add_assoc]
    | inr i =>
        simp [diffDiagJacobian_def, augmentMatrix2_def, companionMatrix2_def,
          Matrix.fromBlocks_multiply, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec,
          Matrix.smul_mulVec]
  have hsym_quad : 2 * dotProduct ζ (P *ᵥ (DA *ᵥ ζ)) =
      -dotProduct ζ ((augmentMatrix2 n Qstar * diffDiagJacobian p k₃ (e₁ t)) *ᵥ ζ) := by
    have hP_sym : Pᵀ = P := (isSymm_augmentMatrix2 n hP_symm).eq
    have h1 : dotProduct ζ (P *ᵥ (DA *ᵥ ζ)) = dotProduct ζ ((DAᵀ * P) *ᵥ ζ) := by
      calc
        dotProduct ζ (P *ᵥ (DA *ᵥ ζ)) = dotProduct (Pᵀ *ᵥ ζ) (DA *ᵥ ζ) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct (P *ᵥ ζ) (DA *ᵥ ζ) := by rw [hP_sym]
        _ = dotProduct (DAᵀ *ᵥ (P *ᵥ ζ)) ζ := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct ζ ((DAᵀ * P) *ᵥ ζ) := by rw [dotProduct_comm, Matrix.mulVec_mulVec]
    calc
      2 * dotProduct ζ (P *ᵥ (DA *ᵥ ζ))
        = dotProduct ζ ((DAᵀ * P) *ᵥ ζ) + dotProduct ζ ((P * DA) *ᵥ ζ) := by
            rw [← h1, Matrix.mulVec_mulVec]; ring
      _ = dotProduct ζ ((DAᵀ * P + P * DA) *ᵥ ζ) := by
            rw [Matrix.add_mulVec, dotProduct_add]
      _ = -dotProduct ζ (diffQBar p k₁ k₂ k₃ Pstar (e₁ t) *ᵥ ζ) := by
            rw [diffQBar_def]; simp only [DA, P, Matrix.neg_mulVec, dotProduct_neg, neg_neg]
      _ = -dotProduct ζ ((augmentMatrix2 n Qstar * diffDiagJacobian p k₃ (e₁ t)) *ᵥ ζ) := by
            rw [diffQBar_eq_mul p k₁ k₂ k₃ hLyap (e₁ t)]
  rw [hζ'_split, Matrix.mulVec_add, dotProduct_add, mul_add, hsym_quad]

/-- **Unperturbed right derivative of `diffLyapunov` away from `e₁ t = 0`
(`\eqref{eqn:Lyapunov Derivative 1}`–`\eqref{eqn:Lyapunov Derivative 2}`)**: along
$\dot{e}_1 = -k_1 \phi_1(e_1) + e_2$, $\dot{e}_2 = -k_2 \phi_2(e_1)$ with $e_1(t) \ne 0$,
$\dot{V} = -\zeta^\top (\mathcal{Q} \mathcal{D}(e_1)) \zeta$. -/
theorem hasDerivWithinAt_diffLyapunov_of_ne_zero {n : ℕ} {p k₁ k₂ k₃ : ℝ} (hp₁ : 1 < p)
    {Pstar Qstar : Matrix (Fin 2) (Fin 2) ℝ} (hP_symm : Pstar.IsSymm)
    (hLyap : (companionMatrix2 k₁ k₂)ᵀ * Pstar + Pstar * companionMatrix2 k₁ k₂ = -Qstar)
    {e₁ e₂ : ℝ → Fin n → ℝ} {s : Set ℝ} {t : ℝ} (he₁_ne : e₁ t ≠ 0)
    (he₁ : HasDerivWithinAt e₁ (-k₁ • holderPhi1 p k₃ (e₁ t) + e₂ t) s t)
    (he₂ : HasDerivWithinAt e₂ (-k₂ • holderPhi2 p k₃ (e₁ t)) s t) :
    HasDerivWithinAt (fun τ => diffLyapunov p k₃ Pstar (e₁ τ) (e₂ τ))
      (-dotProduct (diffZeta p k₃ (e₁ t) (e₂ t))
        ((augmentMatrix2 n Qstar * diffDiagJacobian p k₃ (e₁ t)) *ᵥ
          diffZeta p k₃ (e₁ t) (e₂ t))) s t := by
  have hd := hasDerivWithinAt_diffLyapunov_perturbed_of_ne_zero (δ₁ := 0) (δ₂ := 0)
    hp₁ hP_symm hLyap he₁_ne (by simpa using he₁) (by simpa using he₂)
  refine hd.congr_deriv ?_
  have hzero : Sum.elim (holderPhi1Jacobian p k₃ (e₁ t) *ᵥ (0 : Fin n → ℝ)) (0 : Fin n → ℝ) =
      0 := by
    ext x; cases x <;> simp
  rw [hzero, Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero]

private theorem tendsto_sum_finset {α ι : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {c : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_dotProduct_div_sq_of_hasDerivWithinAt_zero {n : ℕ}
    {g : ℝ → Fin n → ℝ} {d : Fin n → ℝ} {t : ℝ} (hg0 : g t = 0)
    (hg : HasDerivWithinAt g d (Ici t) t) :
    Tendsto (fun τ => dotProduct (g τ) (g τ) / (τ - t) ^ 2) (𝓝[>] t) (𝓝 (dotProduct d d)) := by
  have hpi : ∀ i : Fin n, Tendsto (slope (fun s => g s i) t) (𝓝[>] t) (𝓝 (d i)) :=
    fun i => (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).1
      ((hasDerivWithinAt_pi.1 hg) i).Ioi_of_Ici
  have hsum : Tendsto (fun τ => ∑ i : Fin n, slope (fun s => g s i) t τ *
      slope (fun s => g s i) t τ) (𝓝[>] t) (𝓝 (dotProduct d d)) := by
    simpa [dotProduct] using tendsto_sum_finset Finset.univ fun i _ => (hpi i).mul (hpi i)
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : t < τ)
  simp only [slope_def_field, hg0, Pi.zero_apply, sub_zero, dotProduct, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp [(sub_pos.2 hτ).ne']

/-- **Sliding-zero right differentiability**: at any time $t$ where $e_1(t) = 0$ and $e_2(t) = 0$,
if $e_1$ and $e_2$ have right derivatives $d_1, d_2 \in \mathbb{R}^n$ at $t$, then for
$p \in (1, 2)$ and $\mathcal{P}^* \succ 0$, $\tau \mapsto V(e_1(\tau), e_2(\tau))$ has right
derivative $0$ at $t$ (because $\frac{2p}{3p-2} > 1$). -/
theorem hasDerivWithinAt_diffLyapunov_zero_of_eq_zero {n : ℕ} [NeZero n] {p : ℝ}
    (hp₁ : 1 < p) (hp₂ : p < 2) (k₃ : ℝ) {Pstar : Matrix (Fin 2) (Fin 2) ℝ} (hP : Pstar.PosDef)
    {e₁ e₂ : ℝ → Fin n → ℝ} {d₁ d₂ : Fin n → ℝ} {t : ℝ}
    (he₁0 : e₁ t = 0) (he₂0 : e₂ t = 0)
    (he₁ : HasDerivWithinAt e₁ d₁ (Ici t) t) (he₂ : HasDerivWithinAt e₂ d₂ (Ici t) t) :
    HasDerivWithinAt (fun τ => diffLyapunov p k₃ Pstar (e₁ τ) (e₂ τ)) 0 (Ici t) t := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)]
  let q : ℝ := p / (3 * p - 2)
  have hden : 0 < 3 * p - 2 := by linarith
  have hq_pos : 0 < q := div_pos (by linarith) hden
  have h2q1 : 0 < 2 * q - 1 := by
    have hexp : 2 * q - 1 = (2 - p) / (3 * p - 2) := by
      dsimp [q]; rw [← mul_div_assoc, div_sub_one hden.ne']; congr 1; ring
    rw [hexp]; exact div_pos (by linarith) hden
  have hlim_e₁_q := tendsto_dotProduct_div_sq_of_hasDerivWithinAt_zero he₁0 he₁
  have hlim_e₂_q := tendsto_dotProduct_div_sq_of_hasDerivWithinAt_zero he₂0 he₂
  have hsub : Tendsto (fun τ : ℝ => τ - t) (𝓝[>] t) (𝓝 0) := by
    have hc : Continuous (fun τ : ℝ => τ - t) := by fun_prop
    simpa using (hc.tendsto t).mono_left nhdsWithin_le_nhds
  have hlim_lin₁ : Tendsto (fun τ => (τ - t) * (dotProduct (e₁ τ) (e₁ τ) / (τ - t) ^ 2))
      (𝓝[>] t) (𝓝 0) := by
    simpa using hsub.mul hlim_e₁_q
  have hlim_lin₂ : Tendsto (fun τ => (τ - t) * (dotProduct (e₂ τ) (e₂ τ) / (τ - t) ^ 2))
      (𝓝[>] t) (𝓝 0) := by
    simpa using hsub.mul hlim_e₂_q
  have hlim_pow : Tendsto
      (fun τ => (τ - t) ^ (2 * q - 1) * (dotProduct (e₁ τ) (e₁ τ) / (τ - t) ^ 2) ^ q)
      (𝓝[>] t) (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ => (τ - t) ^ (2 * q - 1)) (𝓝[>] t) (𝓝 0) := by
      have hc := ((continuousAt_id (x := (0 : ℝ))).rpow_const (Or.inr h2q1.le)).tendsto
      rw [id, Real.zero_rpow h2q1.ne'] at hc
      exact hc.comp hsub
    have h2 : Tendsto (fun τ => (dotProduct (e₁ τ) (e₁ τ) / (τ - t) ^ 2) ^ q)
        (𝓝[>] t) (𝓝 ((dotProduct d₁ d₁) ^ q)) :=
      ((continuousAt_id (x := dotProduct d₁ d₁)).rpow_const (Or.inr hq_pos.le)).tendsto.comp
        hlim_e₁_q
    simpa using h1.mul h2
  let M : ℝ := hP.isHermitian.maxEigenvalue
  have hM_pos : 0 < M :=
    lt_of_lt_of_le hP.minEigenvalue_pos hP.isHermitian.minEigenvalue_le_maxEigenvalue
  let maj : ℝ → ℝ := fun τ =>
    M * (2 * k₃ ^ 2 * ((τ - t) * (dotProduct (e₁ τ) (e₁ τ) / (τ - t) ^ 2)) +
      2 * ((τ - t) ^ (2 * q - 1) * (dotProduct (e₁ τ) (e₁ τ) / (τ - t) ^ 2) ^ q) +
      (τ - t) * (dotProduct (e₂ τ) (e₂ τ) / (τ - t) ^ 2))
  have hmaj_lim : Tendsto maj (𝓝[>] t) (𝓝 0) := by
    have h0 := ((hlim_lin₁.const_mul (2 * k₃ ^ 2)).add (hlim_pow.const_mul 2)).add hlim_lin₂
    simpa [maj] using h0.const_mul M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : t < τ)
    rw [slope_def_field, he₁0, he₂0, diffLyapunov_zero, sub_zero]
    have hV_nn : 0 ≤ diffLyapunov p k₃ Pstar (e₁ τ) (e₂ τ) :=
      le_trans (mul_nonneg hP.minEigenvalue_pos.le (sq_nonneg _))
        (diffLyapunov_bounds p k₃ hP.isHermitian (e₁ τ) (e₂ τ)).1
    exact div_nonneg hV_nn (sub_pos.2 hτ).le
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : t < τ)
    let h : ℝ := τ - t
    have hh : 0 < h := sub_pos.2 hτ
    rw [slope_def_field, he₁0, he₂0, diffLyapunov_zero, sub_zero]
    have hV_up : diffLyapunov p k₃ Pstar (e₁ τ) (e₂ τ) ≤
        M * (2 * k₃ ^ 2 * dotProduct (e₁ τ) (e₁ τ) +
          2 * (dotProduct (e₁ τ) (e₁ τ)) ^ q + dotProduct (e₂ τ) (e₂ τ)) := by
      have hb := (diffLyapunov_bounds p k₃ hP.isHermitian (e₁ τ) (e₂ τ)).2
      rw [diffZeta_def, euclidNorm_sum_elim_sq, euclidNorm_sq, euclidNorm_sq] at hb
      have hphi := dotProduct_holderPhi1_self_le hp₁ k₃ (e₁ τ)
      dsimp [M, q] at hb ⊢
      nlinarith
    have hlin₁_eq : dotProduct (e₁ τ) (e₁ τ) / h =
        h * (dotProduct (e₁ τ) (e₁ τ) / h ^ 2) := by field_simp [hh.ne']
    have hlin₂_eq : dotProduct (e₂ τ) (e₂ τ) / h =
        h * (dotProduct (e₂ τ) (e₂ τ) / h ^ 2) := by field_simp [hh.ne']
    have hs_nn : 0 ≤ dotProduct (e₁ τ) (e₁ τ) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg (e₁ τ i)
    have hpow_eq : (dotProduct (e₁ τ) (e₁ τ)) ^ q / h =
        h ^ (2 * q - 1) * (dotProduct (e₁ τ) (e₁ τ) / h ^ 2) ^ q := by
      rw [Real.div_rpow hs_nn (sq_nonneg h), ← Real.rpow_natCast h 2,
        ← Real.rpow_mul hh.le, show ((2 : ℕ) : ℝ) * q = 2 * q by norm_num,
        mul_div_left_comm, ← Real.rpow_sub hh,
        show 2 * q - 1 - 2 * q = (-1 : ℝ) by ring, Real.rpow_neg_one, ← div_eq_mul_inv]
    calc
      diffLyapunov p k₃ Pstar (e₁ τ) (e₂ τ) / h
        ≤ M * (2 * k₃ ^ 2 * (dotProduct (e₁ τ) (e₁ τ) / h) +
            2 * ((dotProduct (e₁ τ) (e₁ τ)) ^ q / h) +
            dotProduct (e₂ τ) (e₂ τ) / h) := by
            have := div_le_div_of_nonneg_right hV_up hh.le
            linarith [show M * (2 * k₃ ^ 2 * dotProduct (e₁ τ) (e₁ τ) +
                2 * (dotProduct (e₁ τ) (e₁ τ)) ^ q + dotProduct (e₂ τ) (e₂ τ)) / h =
              M * (2 * k₃ ^ 2 * (dotProduct (e₁ τ) (e₁ τ) / h) +
                2 * ((dotProduct (e₁ τ) (e₁ τ)) ^ q / h) +
                dotProduct (e₂ τ) (e₂ τ) / h) by ring]
      _ = maj τ := by dsimp [maj, h]; rw [hlin₁_eq, hlin₂_eq, hpow_eq]

/-- Countability of the singular time set $\{t \ge t_0 \mid e_1(t) = 0 \wedge e_2(t) \ne 0\}$
along any trajectory satisfying $\dot{e}_1 = -k_1 \phi_1(e_1) + e_2$. -/
theorem countable_singular_set_diffLyapunov {n : ℕ} {p k₁ k₃ t₀ : ℝ}
    {e₁ e₂ : ℝ → Fin n → ℝ}
    (he₁ : ∀ t ≥ t₀, HasDerivWithinAt e₁ (-k₁ • holderPhi1 p k₃ (e₁ t) + e₂ t) (Ici t) t) :
    {t : ℝ | t₀ ≤ t ∧ e₁ t = 0 ∧ e₂ t ≠ 0}.Countable := by
  refine countable_of_forall_right_isolated fun t ⟨ht₀, he₁0, he₂_ne⟩ => ?_
  have hd0 : HasDerivWithinAt e₁ (e₂ t) (Ici t) t := by
    simpa [he₁0] using he₁ t ht₀
  obtain ⟨δ, hδ, hne⟩ := exists_Ioo_ne_zero_of_hasDerivWithinAt_ne_zero he₁0 hd0 he₂_ne
  exact ⟨δ, hδ, Set.disjoint_left.2 fun u hu ⟨_, hu0, _⟩ => hne u hu hu0⟩

/-- Right differentiability at a zero of a nonnegative continuous function `W`: if `W ≥ 0` is
continuous on `[t₀, ∞)` with `W t = 0` (`t ≥ t₀`), `S` is countable, `g` is continuous at `t`
within `[t, ∞)` with `g t = 0`, and `W' s ≤ g s` whenever `s > t`, `0 < W s`, and `s ∉ S`, then
`HasDerivWithinAt W 0 (Ici t) t`. -/
theorem hasDerivWithinAt_zero_of_pos_deriv_le_off_countable {W w' g : ℝ → ℝ} {t₀ t : ℝ}
    {S : Set ℝ} (ht₀ : t₀ ≤ t) (hS : S.Countable) (hW_cont : ContinuousOn W (Ici t₀))
    (hW_nn : ∀ s ≥ t, 0 ≤ W s) (hWt : W t = 0)
    (hg_cont : ContinuousWithinAt g (Ici t) t) (hgt : g t = 0)
    (hd : ∀ s > t, 0 < W s → s ∉ S → HasDerivWithinAt W (w' s) (Ici s) s)
    (hineq : ∀ s > t, 0 < W s → s ∉ S → w' s ≤ g s) :
    HasDerivWithinAt W 0 (Ici t) t := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t),
    Metric.tendsto_nhds]
  intro ε hε
  let ε' : ℝ := ε / 2
  have hε' : 0 < ε' := half_pos hε
  have hg_mem : g ⁻¹' Iio ε' ∈ 𝓝[≥] t :=
    hg_cont.preimage_mem_nhdsWithin (Iio_mem_nhds (by rw [hgt]; exact hε'))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hg_mem
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t hδ)] with τ ⟨hτ_gt, hτ_lt⟩
  have hsub_pos : 0 < τ - t := sub_pos.2 hτ_gt
  have hW_bound : W τ ≤ ε' * (τ - t) := by
    rcases (hW_nn τ hτ_gt.le).eq_or_lt with hW0 | hW_pos
    · rw [← hW0]; positivity
    · let A : Set ℝ := {s ∈ Icc t τ | W s = 0}
      let t₁ : ℝ := sSup A
      have ht_mem : t ∈ A := ⟨⟨le_rfl, hτ_gt.le⟩, hWt⟩
      have hbdd : BddAbove A := ⟨τ, fun _ hs => hs.1.2⟩
      have ht₁_ge : t ≤ t₁ := le_csSup hbdd ht_mem
      have ht₁_le : t₁ ≤ τ := csSup_le ⟨t, ht_mem⟩ fun _ hs => hs.1.2
      have hWt₁ : W t₁ = 0 := by
        obtain ⟨u, hu_mem, hu_lim⟩ :=
          mem_closure_iff_seq_limit.1 (csSup_mem_closure ⟨t, ht_mem⟩ hbdd)
        have hu_nhds : Tendsto u atTop (𝓝[Ici t₀] t₁) :=
          tendsto_nhdsWithin_iff.2
            ⟨hu_lim, Eventually.of_forall fun n => ht₀.trans (hu_mem n).1.1⟩
        have hWu_lim : Tendsto (W ∘ u) atTop (𝓝 (W t₁)) :=
          (hW_cont t₁ (ht₀.trans ht₁_ge)).tendsto.comp hu_nhds
        have hWu_zero : Tendsto (W ∘ u) atTop (𝓝 0) :=
          tendsto_const_nhds.congr fun n => ((hu_mem n).2).symm
        exact tendsto_nhds_unique hWu_lim hWu_zero
      have ht₁_lt : t₁ < τ := lt_of_le_of_ne ht₁_le fun heq => by
        rw [heq] at hWt₁; exact hW_pos.ne' hWt₁
      have hpos_Ioc : ∀ s ∈ Ioc t₁ τ, 0 < W s := by
        intro s ⟨hs_gt, hs_le⟩
        rcases (hW_nn s (ht₁_ge.trans hs_gt.le)).eq_or_lt with hs0 | hs_pos
        · exact (not_le_of_gt hs_gt
            (le_csSup hbdd ⟨⟨ht₁_ge.trans hs_gt.le, hs_le⟩, hs0.symm⟩)).elim
        · exact hs_pos
      have hle_u : ∀ u ∈ Ioo t₁ τ, W τ ≤ W u + ε' * (τ - t) := by
        intro u ⟨hu_gt, hu_lt⟩
        have hmvt := image_sub_le_mul_sub_of_hasDerivWithinAt_Ici_off_countable (c := ε')
          hu_lt.le hS (hW_cont.mono fun s hs => ht₀.trans (ht₁_ge.trans (hu_gt.le.trans hs.1)))
          (fun s ⟨hs_Ico, hsS⟩ => hd s (ht₁_ge.trans_lt (hu_gt.trans_le hs_Ico.1))
            (hpos_Ioc s ⟨hu_gt.trans_le hs_Ico.1, hs_Ico.2.le⟩) hsS)
          (fun s ⟨hs_Ico, hsS⟩ => by
            have hs_gt_t : t < s := ht₁_ge.trans_lt (hu_gt.trans_le hs_Ico.1)
            have hdist : dist s t < δ := by
              rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs_gt_t)]
              linarith [hs_Ico.2, hτ_lt]
            have hg_lt : g s < ε' := hball ⟨hdist, hs_gt_t.le⟩
            exact (hineq s hs_gt_t (hpos_Ioc s ⟨hu_gt.trans_le hs_Ico.1, hs_Ico.2.le⟩) hsS).trans
              hg_lt.le)
        have hle_sub : ε' * (τ - u) ≤ ε' * (τ - t) :=
          mul_le_mul_of_nonneg_left (by linarith [ht₁_ge]) hε'.le
        linarith
      have hlim_rhs : Tendsto (fun u => W u + ε' * (τ - t)) (𝓝[>] t₁) (𝓝 (ε' * (τ - t))) := by
        have hWu : Tendsto W (𝓝[>] t₁) (𝓝 0) := by
          rw [← hWt₁]
          exact (hW_cont t₁ (ht₀.trans ht₁_ge)).tendsto.mono_left
            (nhdsWithin_mono t₁ fun s (hs : t₁ < s) => ht₀.trans (ht₁_ge.trans hs.le))
        simpa using hWu.add tendsto_const_nhds
      have hneBot : (𝓝[>] t₁).NeBot := nhdsWithin_Ioi_neBot le_rfl
      refine ge_of_tendsto hlim_rhs ?_
      filter_upwards [Ioo_mem_nhdsGT ht₁_lt] with u hu
      exact hle_u u hu
  rw [slope_def_field, hWt, sub_zero, Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (hW_nn τ hτ_gt.le) hsub_pos.le)]
  have hdiv : W τ / (τ - t) ≤ ε' := (div_le_iff₀ hsub_pos).2 hW_bound
  dsimp [ε'] at hdiv
  linarith

/-- Unified trajectory-level right derivative and FFTS differential inequality for
`diffLyapunov p k₃ Pstar (e₁ t) (e₂ t)` outside the countable singular set
`{t ≥ t₀ | e₁ t = 0 ∧ e₂ t ≠ 0}` (valid at **both** `e₁ t ≠ 0` and sliding zeros
`(e₁ t, e₂ t) = (0, 0)`!). -/
theorem exists_hasDerivWithinAt_diffLyapunov_off_singular {n : ℕ} [NeZero n]
    {p k₁ k₂ k₃ t₀ : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2) (hk₃ : 0 < k₃)
    {Pstar Qstar : Matrix (Fin 2) (Fin 2) ℝ} (hP : Pstar.PosDef) (hQ : Qstar.PosDef)
    (hLyap : (companionMatrix2 k₁ k₂)ᵀ * Pstar + Pstar * companionMatrix2 k₁ k₂ = -Qstar)
    {e₁ e₂ : ℝ → Fin n → ℝ}
    (he₁ : ∀ t ≥ t₀, HasDerivWithinAt e₁ (-k₁ • holderPhi1 p k₃ (e₁ t) + e₂ t) (Ici t) t)
    (he₂ : ∀ t ≥ t₀, HasDerivWithinAt e₂ (-k₂ • holderPhi2 p k₃ (e₁ t)) (Ici t) t) :
    ∃ v' : ℝ → ℝ, ∀ t ≥ t₀, t ∉ {s : ℝ | t₀ ≤ s ∧ e₁ s = 0 ∧ e₂ s ≠ 0} →
      HasDerivWithinAt (fun τ => diffLyapunov p k₃ Pstar (e₁ τ) (e₂ τ)) (v' t) (Ici t) t ∧
        v' t ≤ -diffGamma1 k₃ hP.isHermitian hQ.isHermitian *
            diffLyapunov p k₃ Pstar (e₁ t) (e₂ t) -
          diffGamma2 p hP.isHermitian hQ.isHermitian *
            diffLyapunov p k₃ Pstar (e₁ t) (e₂ t) ^ (1 / p) := by
  let v' : ℝ → ℝ := fun t =>
    if e₁ t = 0 then 0
    else -dotProduct (diffZeta p k₃ (e₁ t) (e₂ t))
      ((augmentMatrix2 n Qstar * diffDiagJacobian p k₃ (e₁ t)) *ᵥ
        diffZeta p k₃ (e₁ t) (e₂ t))
  refine ⟨v', fun t ht htS => ?_⟩
  by_cases he₁0 : e₁ t = 0
  · have he₂0 : e₂ t = 0 := by
      by_contra hne; exact htS ⟨ht, he₁0, hne⟩
    have hp_pos : (1 : ℝ) / p ≠ 0 := one_div_ne_zero (by linarith)
    simp only [v', he₁0, ↓reduceIte]
    refine ⟨hasDerivWithinAt_diffLyapunov_zero_of_eq_zero hp₁ hp₂ k₃ hP he₁0 he₂0
      (he₁ t ht) (he₂ t ht), ?_⟩
    rw [he₂0, diffLyapunov_zero, Real.zero_rpow hp_pos]
    linarith
  · simp only [v', he₁0, ↓reduceIte]
    exact ⟨hasDerivWithinAt_diffLyapunov_of_ne_zero hp₁
        (Matrix.isHermitian_iff_isSymm.1 hP.isHermitian) hLyap he₁0 (he₁ t ht) (he₂ t ht),
      neg_dotProduct_mul_diffDiagJacobian_le hp₁ hk₃ hP hQ he₁0 (e₂ t)⟩

/-- **Theorem 1 (FFTS of HC-FFTSD)**: for $p \in (1, 2)$,
$k_1, k_2, k_3 > 0$, and any symmetric positive-definite $\mathcal{Q}^* \succ 0$ with unique
Lyapunov solution $\mathcal{P}^* = \mathrm{lyapunovSol2}\; k_1\; k_2\; \mathcal{Q}^* \succ 0$,
every continuous trajectory $(e_1, e_2) : \mathbb{R} \to \mathbb{R}^n \times \mathbb{R}^n$ on
$[t_0, \infty)$ satisfying $\dot{e}_1 = -k_1 \phi_1(e_1) + e_2$ and
$\dot{e}_2 = -k_2 \phi_2(e_1)$ converges to $(0, 0)$ in fast finite time
$T \le \mathrm{fftsSettlingTimeBound}(V(e_1(t_0), e_2(t_0)), \gamma_1, \gamma_2, 1/p)$. -/
theorem holder_differentiator_ffts {n : ℕ} [NeZero n] {p k₁ k₂ k₃ t₀ : ℝ}
    (hp₁ : 1 < p) (hp₂ : p < 2) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃)
    {Qstar : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Qstar.PosDef)
    {e₁ e₂ : ℝ → Fin n → ℝ}
    (he₁_cont : ContinuousOn e₁ (Ici t₀)) (he₂_cont : ContinuousOn e₂ (Ici t₀))
    (he₁_ode : ∀ t ≥ t₀, HasDerivWithinAt e₁ (-k₁ • holderPhi1 p k₃ (e₁ t) + e₂ t) (Ici t) t)
    (he₂_ode : ∀ t ≥ t₀, HasDerivWithinAt e₂ (-k₂ • holderPhi2 p k₃ (e₁ t)) (Ici t) t) :
    let Pstar := lyapunovSol2 k₁ k₂ Qstar
    let hP := posDef_lyapunovSol2 hk₁ hk₂ hQ
    ∃ T, 0 ≤ T ∧
      T ≤ fftsSettlingTimeBound (diffLyapunov p k₃ Pstar (e₁ t₀) (e₂ t₀))
        (diffGamma1 k₃ hP.isHermitian hQ.isHermitian)
        (diffGamma2 p hP.isHermitian hQ.isHermitian) (1 / p) ∧
      ∀ t ≥ t₀ + T, e₁ t = 0 ∧ e₂ t = 0 := by
  let Pstar := lyapunovSol2 k₁ k₂ Qstar
  have hP : Pstar.PosDef := posDef_lyapunovSol2 hk₁ hk₂ hQ
  have hLyap : (companionMatrix2 k₁ k₂)ᵀ * Pstar + Pstar * companionMatrix2 k₁ k₂ = -Qstar :=
    (lyapunovEq2_iff_eq_lyapunovSol2 hk₁.ne' hk₂.ne'
      (Matrix.isHermitian_iff_isSymm.1 hQ.isHermitian) (isSymm_lyapunovSol2 k₁ k₂ Qstar)).2 rfl
  obtain ⟨v', hv'⟩ := exists_hasDerivWithinAt_diffLyapunov_off_singular hp₁ hp₂ hk₃ hP hQ hLyap
    he₁_ode he₂_ode
  have hα₁ : 1 / p < 1 := (div_lt_one (by linarith)).2 hp₁
  obtain ⟨T, hT0, hT_le, hT_zero⟩ :=
    lyapunov_ffts_off_countable (x := fun t => (e₁ t, e₂ t))
      (isPosDefOn_diffLyapunov hp₁ hk₃ hP) (he₁_cont.prodMk he₂_cont) (fun _ _ => mem_univ _)
      (countable_singular_set_diffLyapunov he₁_ode) (diffGamma1_pos hk₃ hP hQ)
      (diffGamma2_pos hp₁ hP hQ) hα₁
      (fun t ht _ htS => (hv' t ht htS).1) (fun t ht _ htS => (hv' t ht htS).2)
  exact ⟨T, hT0, hT_le, fun t ht => Prod.mk.inj (hT_zero t ht)⟩

/-- Finite-time stability companion bound for Theorem 1 (`\label{thr:FFTS Differentiator}`,
invoking Lemma 1 alongside Lemma 2 as in line 416 of the paper). -/
theorem holder_differentiator_fts {n : ℕ} [NeZero n] {p k₁ k₂ k₃ t₀ : ℝ}
    (hp₁ : 1 < p) (hp₂ : p < 2) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃)
    {Qstar : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Qstar.PosDef)
    {e₁ e₂ : ℝ → Fin n → ℝ}
    (he₁_cont : ContinuousOn e₁ (Ici t₀)) (he₂_cont : ContinuousOn e₂ (Ici t₀))
    (he₁_ode : ∀ t ≥ t₀, HasDerivWithinAt e₁ (-k₁ • holderPhi1 p k₃ (e₁ t) + e₂ t) (Ici t) t)
    (he₂_ode : ∀ t ≥ t₀, HasDerivWithinAt e₂ (-k₂ • holderPhi2 p k₃ (e₁ t)) (Ici t) t) :
    let Pstar := lyapunovSol2 k₁ k₂ Qstar
    let hP := posDef_lyapunovSol2 hk₁ hk₂ hQ
    ∃ T, 0 ≤ T ∧
      T ≤ ftsSettlingTimeBound (diffLyapunov p k₃ Pstar (e₁ t₀) (e₂ t₀))
        (diffGamma2 p hP.isHermitian hQ.isHermitian) (1 / p) ∧
      ∀ t ≥ t₀ + T, e₁ t = 0 ∧ e₂ t = 0 := by
  let Pstar := lyapunovSol2 k₁ k₂ Qstar
  have hP : Pstar.PosDef := posDef_lyapunovSol2 hk₁ hk₂ hQ
  obtain ⟨T, hT0, hT_le, hT_zero⟩ :=
    holder_differentiator_ffts hp₁ hp₂ hk₁ hk₂ hk₃ hQ he₁_cont he₂_cont he₁_ode he₂_ode
  have hV_nn : 0 ≤ diffLyapunov p k₃ Pstar (e₁ t₀) (e₂ t₀) :=
    (isPosDefOn_diffLyapunov hp₁ hk₃ hP).nonneg (z := (e₁ t₀, e₂ t₀)) (mem_univ _)
  have hffts_le := fftsSettlingTimeBound_le_fts hV_nn (diffGamma1_pos hk₃ hP hQ)
    (diffGamma2_pos hp₁ hP hQ) ((div_lt_one (by linarith)).2 hp₁)
  exact ⟨T, hT0, hT_le.trans hffts_le, hT_zero⟩

/-- Concrete non-vacuity witness on `ℝ³` (`n = 3`, `p = 6 / 5`, `k₁ = 4`, `k₂ = 4`, `k₃ = 2`,
`Q* = I₂`) verifying joint Hurwitz stability, positive definiteness of `P*`, and strict positivity
of `γ₁`, `γ₂`, and `V(e₁, e₂)` at a nonzero state. -/
theorem benchmark_holderDifferentiator_nonvacuous :
    let p : ℝ := 6 / 5
    let k₁ : ℝ := 4
    let k₂ : ℝ := 4
    let k₃ : ℝ := 2
    let Qstar : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Pstar := lyapunovSol2 k₁ k₂ Qstar
    (companionMatrix2 k₁ k₂).IsHurwitzStable ∧
      Pstar.PosDef ∧
      0 < diffLyapunov p k₃ Pstar (![1, 0, 0] : Fin 3 → ℝ) ![0, 1, 0] := by
  dsimp only
  have hk₁ : (0 : ℝ) < 4 := by norm_num
  have hk₂ : (0 : ℝ) < 4 := by norm_num
  have hk₃ : (0 : ℝ) < 2 := by norm_num
  have hp₁ : (1 : ℝ) < 6 / 5 := by norm_num
  have hQ : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
    posDef_of_rayleigh_pos Matrix.isHermitian_one zero_lt_one fun v => by simp
  have hP := posDef_lyapunovSol2 hk₁ hk₂ hQ
  refine ⟨(isHurwitzStable_companionMatrix2_iff 4 4).2 ⟨hk₁, hk₂⟩, hP, ?_⟩
  refine (isPosDefOn_diffLyapunov (n := 3) hp₁ hk₃ hP).pos_of_ne_zero
    (z := (![1, 0, 0], ![0, 1, 0])) (mem_univ _) ?_
  intro h; have := congrFun (congrArg Prod.fst h) 0; norm_num at this

end Papers.arxiv_2306_08090
