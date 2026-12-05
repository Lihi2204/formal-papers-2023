module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván León, Riccardo Muolo, Shigefumi Hata,
   Hiroya Nakao, "Higher-order interactions induce anomalous transitions to synchrony",
   arXiv:2309.09265 (v2), https://arxiv.org/abs/2309.09265, DOI:
   https://doi.org/10.1063/5.0176748. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09265.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Full Synchronization, Incoherent-State Stability, and Heterogeneity

Complete formalization under standard Lean axioms of Section IV (linear stability of full
synchronization and the incoherent state, Eqs. (3)–(4)) and Section V (impossibility of full
synchronization under heterogeneous natural frequencies and Gaussian frequency law) of León,
Muolo, Hata, and Nakao (`arXiv:2309.09265v2`).

## Main declarations

- `rescaledTwoThreeBodyRHS_const`, `hasDerivAt_fullSyncSolution`: any uniform point cluster
  $\theta_j(t) = \theta_0 + \Omega t$ with collective frequency $\Omega = \sin\alpha + K\sin\beta$
  solves the rescaled two- and three-body phase dynamics.
- `hasDerivAt_rescaledTwoThreeBodyRHS_fullSync`, `fullSync_phaseShift_neutral`,
  `fullSync_transverse_eigenvector`, `fullSyncTransverseEigenvalue_neg_iff`: linearization around
  full synchronization yields a neutral phase-shift mode along $(1, \dots, 1)$ and an
  $(N - 1)$-dimensional transverse eigenspace with eigenvalue
  $\lambda_{\mathrm{sync}} = -(\cos\alpha + 2K\cos\beta) < 0 \iff \cos\alpha + 2K\cos\beta > 0$
  (Eq. (3)).
- `rescaledTwoThreeBodyRHS_eq_zero_of_kuramotoMeanField_eq_zero`, `splayState`,
  `kuramotoMeanField_splayState_eq_zero`, `secondHarmonic_splayState_eq_zero`: any configuration
  with vanishing Kuramoto mean field $Z_1 = 0$ (such as the $N$-oscillator splay state for
  $N \ge 2$) is an equilibrium of the rescaled phase dynamics.
- `hasDerivAt_linearizedFirstHarmonic_incoherent`, `re_incoherentEigenvalue_eq`,
  `incoherentGrowthRate_pos_iff`, `incoherentGrowthRate_neg_iff`, `erratum_eq4_counterexample`:
  around a balanced incoherent configuration ($Z_1 = Z_2 = 0$), the three-body contribution to the
  linearized first-harmonic evolution vanishes and the $m = 1$ eigenvalue is
  $\frac{1}{2}e^{i\alpha}$ with real growth rate
  $\mathrm{Re}(\lambda_{\mathrm{incoh}}) = \frac{1}{2}\cos\alpha$. Thus linear instability occurs
  for $\cos\alpha > 0$ (correcting the reversed sign $\cos\alpha < 0$ in Eq. (4) of
  `arXiv:2309.09265v2`), as witnessed explicitly at $N = 3$, $K = 0$, $\alpha = \beta = 0$.
- `no_fullSync_of_nonconst_freq`, `gaussianFreqLaw_isProbabilityMeasure`: non-identical natural
  frequencies ($\omega_{j_1} \ne \omega_{j_2}$) preclude synchronized point-cluster trajectories,
  and the centered Gaussian law $\mathcal{N}(0, \sigma^2)$ is a probability measure (Section V).
-/

public section

namespace Papers.arxiv_2309_09265

/-! ### Private Derivative Helpers -/

private theorem hasDerivAt_fun_add {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ f t + g t) (f' + g') x := by
  convert hf.add hg using 1

private theorem hasDerivAt_fun_sub {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ f t - g t) (f' - g') x := by
  convert hf.sub hg using 1

private theorem hasDerivAt_fun_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {f' : ι → ℝ}
    {x : ℝ} (h : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) x := by
  convert HasDerivAt.sum h using 1
  ext t
  exact (Finset.sum_apply t s f).symm

/-! ### Full Synchronization Solution and Linear Stability (Section IV, Eq. (3)) -/

/-- Evaluating `rescaledTwoThreeBodyRHS` at a uniform phase configuration `fun _ ↦ ψ` yields the
collective frequency $\Omega = \sin\alpha + K\sin\beta$ whenever $N > 0$. -/
theorem rescaledTwoThreeBodyRHS_const {N : ℕ} (hN : 0 < N) (K α β ψ : ℝ) (j : Fin N) :
    rescaledTwoThreeBodyRHS K α β (fun _ ↦ ψ) j = fullSyncFrequency K α β := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [rescaledTwoThreeBodyRHS_def, twoThreeBodyRHS_def, fullSyncFrequency_def,
    sub_self, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hβ : ψ + ψ - 2 * ψ + β = β := by ring
  simp only [hβ]
  field_simp [hN0]

/-- The uniform point-cluster trajectory $\theta_j(t) = \theta_0 + \Omega t$ with
$\Omega = \sin\alpha + K\sin\beta$ is an exact solution of the rescaled dynamics for $N > 0$. -/
theorem hasDerivAt_fullSyncSolution {N : ℕ} (hN : 0 < N) (K α β θ₀ t : ℝ) (j : Fin N) :
    let θ : ℝ → Fin N → ℝ := fun s _ ↦ θ₀ + fullSyncFrequency K α β * s
    HasDerivAt (fun s ↦ θ s j) (rescaledTwoThreeBodyRHS K α β (θ t) j) t := by
  intro θ
  have hd : HasDerivAt (fun s ↦ θ₀ + fullSyncFrequency K α β * s)
      (fullSyncFrequency K α β) t := by
    simpa using ((hasDerivAt_id t).const_mul (fullSyncFrequency K α β)).const_add θ₀
  rwa [rescaledTwoThreeBodyRHS_const hN K α β (θ₀ + fullSyncFrequency K α β * t) j]

/-- Directional derivative of `rescaledTwoThreeBodyRHS` at an arbitrary base configuration `θ₀`
along a perturbation `v`. -/
private theorem hasDerivAt_rescaledTwoThreeBodyRHS_general {N : ℕ} (K α β : ℝ)
    (θ₀ v : Fin N → ℝ) (j : Fin N) :
    HasDerivAt (fun ε ↦ rescaledTwoThreeBodyRHS K α β (fun k ↦ θ₀ k + ε * v k) j)
      ((1 / (N : ℝ)) * ∑ k : Fin N, Real.cos (θ₀ k - θ₀ j + α) * (v k - v j) +
        (K / ((N : ℝ) ^ 2)) * ∑ k : Fin N, ∑ l : Fin N,
          Real.cos (θ₀ k + θ₀ l - 2 * θ₀ j + β) * (v k + v l - 2 * v j)) 0 := by
  have hcoord : ∀ k : Fin N, HasDerivAt (fun ε ↦ θ₀ k + ε * v k) (v k) 0 := by
    intro k
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v k)).const_add (θ₀ k)
  have hpair : ∀ k : Fin N, HasDerivAt
      (fun ε ↦ Real.sin ((θ₀ k + ε * v k) - (θ₀ j + ε * v j) + α))
      (Real.cos (θ₀ k - θ₀ j + α) * (v k - v j)) 0 := by
    intro k
    have harg : HasDerivAt (fun ε ↦ (θ₀ k + ε * v k) - (θ₀ j + ε * v j) + α) (v k - v j) 0 :=
      (hasDerivAt_fun_sub (hcoord k) (hcoord j)).add_const α
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin ((θ₀ k + 0 * v k) - (θ₀ j + 0 * v j) + α)).comp 0 harg
  have htrip : ∀ k l : Fin N, HasDerivAt
      (fun ε ↦ Real.sin ((θ₀ k + ε * v k) + (θ₀ l + ε * v l) - 2 * (θ₀ j + ε * v j) + β))
      (Real.cos (θ₀ k + θ₀ l - 2 * θ₀ j + β) * (v k + v l - 2 * v j)) 0 := by
    intro k l
    have harg : HasDerivAt
        (fun ε ↦ (θ₀ k + ε * v k) + (θ₀ l + ε * v l) - 2 * (θ₀ j + ε * v j) + β)
        (v k + v l - 2 * v j) 0 :=
      (hasDerivAt_fun_sub (hasDerivAt_fun_add (hcoord k) (hcoord l))
        ((hcoord j).const_mul 2)).add_const β
    simpa [Function.comp_def, zero_mul, add_zero] using (Real.hasDerivAt_sin
      ((θ₀ k + 0 * v k) + (θ₀ l + 0 * v l) - 2 * (θ₀ j + 0 * v j) + β)).comp 0 harg
  have hsum1 := hasDerivAt_fun_sum Finset.univ fun k _ ↦ hpair k
  have hsum2 := hasDerivAt_fun_sum Finset.univ fun k _ ↦
    hasDerivAt_fun_sum Finset.univ fun l _ ↦ htrip k l
  simpa only [rescaledTwoThreeBodyRHS_def, twoThreeBodyRHS_def, zero_add] using
    hasDerivAt_fun_add (hsum1.const_mul (1 / (N : ℝ))) (hsum2.const_mul (K / ((N : ℝ) ^ 2)))

/-- Linearization of `rescaledTwoThreeBodyRHS` around the fully synchronized cluster `fun _ ↦ θ₀`
along a perturbation `v : Fin N → ℝ` (for $N > 0$). -/
theorem hasDerivAt_rescaledTwoThreeBodyRHS_fullSync {N : ℕ} (hN : 0 < N)
    (K α β θ₀ : ℝ) (v : Fin N → ℝ) (j : Fin N) :
    HasDerivAt (fun ε ↦ rescaledTwoThreeBodyRHS K α β (fun k ↦ θ₀ + ε * v k) j)
      ((Real.cos α + 2 * K * Real.cos β) * ((N : ℝ)⁻¹ * ∑ k : Fin N, v k - v j)) 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hd := hasDerivAt_rescaledTwoThreeBodyRHS_general K α β (fun _ ↦ θ₀) v j
  have h1 : (1 / (N : ℝ)) * ∑ k : Fin N, Real.cos (θ₀ - θ₀ + α) * (v k - v j) =
      Real.cos α * ((N : ℝ)⁻¹ * ∑ k : Fin N, v k - v j) := by
    simp only [sub_self, zero_add, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN0]
  have hβ : θ₀ + θ₀ - 2 * θ₀ + β = β := by ring
  have h2 : (K / ((N : ℝ) ^ 2)) * ∑ k : Fin N, ∑ l : Fin N,
      Real.cos (θ₀ + θ₀ - 2 * θ₀ + β) * (v k + v l - 2 * v j) =
      2 * K * Real.cos β * ((N : ℝ)⁻¹ * ∑ k : Fin N, v k - v j) := by
    simp only [hβ, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN0]
    ring
  have htot : (1 / (N : ℝ)) * ∑ k : Fin N, Real.cos (θ₀ - θ₀ + α) * (v k - v j) +
      (K / ((N : ℝ) ^ 2)) * ∑ k : Fin N, ∑ l : Fin N,
        Real.cos (θ₀ + θ₀ - 2 * θ₀ + β) * (v k + v l - 2 * v j) =
      (Real.cos α + 2 * K * Real.cos β) * ((N : ℝ)⁻¹ * ∑ k : Fin N, v k - v j) := by
    rw [h1, h2]
    ring
  rwa [htot] at hd

/-- Uniform phase shifts `fun _ ↦ 1` lie in the neutral eigenspace (eigenvalue $0$) of the
linearized dynamics around full synchronization. -/
theorem fullSync_phaseShift_neutral {N : ℕ} (hN : 0 < N) (K α β θ₀ : ℝ) (j : Fin N) :
    HasDerivAt (fun ε ↦ rescaledTwoThreeBodyRHS K α β (fun _ ↦ θ₀ + ε * 1) j) 0 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hd := hasDerivAt_rescaledTwoThreeBodyRHS_fullSync hN K α β θ₀ (fun _ ↦ 1) j
  have hzero : (Real.cos α + 2 * K * Real.cos β) *
      ((N : ℝ)⁻¹ * ∑ _ : Fin N, (1 : ℝ) - 1) = 0 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [inv_mul_cancel₀ hN0, sub_self, mul_zero]
  rwa [hzero] at hd

/-- Every zero-sum perturbation $\sum_{k=1}^N v_k = 0$ is an eigenvector of the linearization
around full synchronization with eigenvalue
$\lambda_{\mathrm{sync}} = -(\cos\alpha + 2K\cos\beta)$. -/
theorem fullSync_transverse_eigenvector {N : ℕ} (hN : 0 < N) (K α β θ₀ : ℝ) {v : Fin N → ℝ}
    (hv : ∑ k : Fin N, v k = 0) (j : Fin N) :
    HasDerivAt (fun ε ↦ rescaledTwoThreeBodyRHS K α β (fun k ↦ θ₀ + ε * v k) j)
      (fullSyncTransverseEigenvalue K α β * v j) 0 := by
  have hd := hasDerivAt_rescaledTwoThreeBodyRHS_fullSync hN K α β θ₀ v j
  have heig : (Real.cos α + 2 * K * Real.cos β) * ((N : ℝ)⁻¹ * ∑ k : Fin N, v k - v j) =
      fullSyncTransverseEigenvalue K α β * v j := by
    rw [hv, fullSyncTransverseEigenvalue_def]
    ring
  rwa [heig] at hd

/-- Negative transverse eigenvalue $\lambda_{\mathrm{sync}} < 0$ is equivalent to the linear
stability criterion $\cos\alpha + 2K\cos\beta > 0$ of full synchronization (Eq. (3)). -/
theorem fullSyncTransverseEigenvalue_neg_iff (K α β : ℝ) :
    fullSyncTransverseEigenvalue K α β < 0 ↔ IsLinearlyStableFullSync K α β := by
  rw [fullSyncTransverseEigenvalue_def, isLinearlyStableFullSync_def, neg_lt_zero]

/-! ### Incoherent State Equilibrium and Linear Stability (Section IV, Eq. (4)) -/

/-- Any phase configuration whose Kuramoto mean field vanishes ($Z_1 = 0$, hence $R = 0$) is an
equilibrium of `rescaledTwoThreeBodyRHS`. -/
theorem rescaledTwoThreeBodyRHS_eq_zero_of_kuramotoMeanField_eq_zero {N : ℕ} (K α β : ℝ)
    {θ : Fin N → ℝ} (hθ : Dynamics.kuramotoMeanField N θ = 0) (j : Fin N) :
    rescaledTwoThreeBodyRHS K α β θ j = 0 := by
  have hN : 0 < N := Fin.pos j
  have hN0 : ((N : ℝ)⁻¹ : ℂ) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [Dynamics.kuramotoMeanField_def, mul_eq_zero] at hθ
  have hsum : ∑ k : Fin N, Complex.exp (Complex.I * (θ k : ℂ)) = 0 :=
    hθ.resolve_left hN0
  have hpair_im : (∑ k : Fin N, Complex.exp (Complex.I * ((θ k - θ j + α : ℝ) : ℂ))).im = 0 := by
    have hfac : ∀ k : Fin N, Complex.exp (Complex.I * ((θ k - θ j + α : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((α - θ j : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (θ k : ℂ)) := by
      intro k
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hfac, ← Finset.mul_sum, hsum, mul_zero, Complex.zero_im]
  have hpair : ∑ k : Fin N, Real.sin (θ k - θ j + α) = 0 := by
    have hsin : ∀ k : Fin N, Real.sin (θ k - θ j + α) =
        (Complex.exp (Complex.I * ((θ k - θ j + α : ℝ) : ℂ))).im := by
      intro k
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    simp_rw [hsin]
    rw [← Complex.im_sum, hpair_im]
  have htrip_im : (∑ k : Fin N, ∑ l : Fin N,
      Complex.exp (Complex.I * ((θ k + θ l - 2 * θ j + β : ℝ) : ℂ))).im = 0 := by
    have hfac : ∀ k l : Fin N, Complex.exp (Complex.I * ((θ k + θ l - 2 * θ j + β : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((β - 2 * θ j : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (θ k : ℂ)) * Complex.exp (Complex.I * (θ l : ℂ))) := by
      intro k l
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul, hsum, zero_mul, mul_zero, Complex.zero_im]
  have htrip : ∑ k : Fin N, ∑ l : Fin N, Real.sin (θ k + θ l - 2 * θ j + β) = 0 := by
    have hsin : ∀ k l : Fin N, Real.sin (θ k + θ l - 2 * θ j + β) =
        (Complex.exp (Complex.I * ((θ k + θ l - 2 * θ j + β : ℝ) : ℂ))).im := by
      intro k l
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    simp_rw [hsin, ← Complex.im_sum]
    exact htrip_im
  simp [rescaledTwoThreeBodyRHS_def, twoThreeBodyRHS_def, hpair, htrip]

/-- Canonical $N$-oscillator splay configuration $\theta_j = 2\pi j / N$. -/
@[expose] noncomputable def splayState (N : ℕ) (j : Fin N) : ℝ :=
  2 * Real.pi * (j : ℝ) / (N : ℝ)

@[simp]
theorem splayState_def (N : ℕ) (j : Fin N) :
    splayState N j = 2 * Real.pi * (j : ℝ) / (N : ℝ) :=
  rfl

/-- Helper: the $m$-th harmonic sum of the $N$-oscillator splay state vanishes whenever
$0 < m < N$. -/
private theorem sum_exp_nat_mul_splayState_eq_zero {m N : ℕ} (hm : 0 < m) (hmN : m < N) :
    ∑ j : Fin N, Complex.exp (Complex.I * ((m : ℂ) * (splayState N j : ℂ))) = 0 := by
  have hN : 0 < N := lt_trans hm hmN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNc0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set ζ : ℂ := Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (N : ℂ)))
  have hpow : ∀ j : ℕ,
      Complex.exp (Complex.I * ((m : ℂ) * (2 * (Real.pi : ℂ) * (j : ℂ) / (N : ℂ)))) =
        ζ ^ j := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hζN : ζ ^ N = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (N : ℂ) * (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (N : ℂ))) =
        (m : ℕ) * (2 * Real.pi * Complex.I) := by
      field_simp [hNc0]
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hζ1 : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have harg : Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (N : ℂ)) =
        Complex.I * (((2 * Real.pi * (m : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg] at hk
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add, Complex.intCast_re, Complex.intCast_im, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero, add_zero] at him
    have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hdiv : (m : ℝ) / (N : ℝ) = (k : ℝ) := by
      apply mul_left_cancel₀ hpi
      linarith [mul_div_assoc (2 * Real.pi) (m : ℝ) (N : ℝ)]
    have hmul : (m : ℝ) = (k : ℝ) * (N : ℝ) := (div_eq_iff hN0).mp hdiv
    have hmulZ : (m : ℤ) = k * (N : ℤ) := by exact_mod_cast hmul
    have hkpos : 0 < k := by
      by_contra hle
      push Not at hle
      have : k * (N : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (by positivity)
      omega
    have : (N : ℤ) ≤ k * (N : ℤ) := le_mul_of_one_le_left (by positivity) hkpos
    omega
  simp_rw [splayState_def]
  push_cast
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
    Complex.exp (Complex.I * ((m : ℂ) * (2 * (Real.pi : ℂ) * (j : ℂ) / (N : ℂ)))))]
  simp_rw [hpow]
  have hgeom : (ζ - 1) * ∑ j ∈ Finset.range N, ζ ^ j = 0 := by
    rw [mul_geom_sum, hζN, sub_self]
  exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ1)

/-- For $N \ge 2$, the $N$-oscillator splay state has zero Kuramoto mean field ($Z_1 = 0$). -/
theorem kuramotoMeanField_splayState_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    Dynamics.kuramotoMeanField N (splayState N) = 0 := by
  rw [Dynamics.kuramotoMeanField_def]
  have h1 := sum_exp_nat_mul_splayState_eq_zero zero_lt_one (lt_of_lt_of_le one_lt_two hN)
  simp only [Nat.cast_one, one_mul] at h1
  rw [h1, mul_zero]

/-- For $N \ge 3$, the second circular harmonic $\sum_{j=1}^N e^{2i\theta_j}$ of the splay state
vanishes ($Z_2 = 0$). -/
theorem secondHarmonic_splayState_eq_zero {N : ℕ} (hN : 3 ≤ N) :
    ∑ j : Fin N, Complex.exp (Complex.I * (2 * splayState N j : ℂ)) = 0 := by
  simpa [Nat.cast_ofNat] using
    sum_exp_nat_mul_splayState_eq_zero (by decide : 0 < 2) (lt_of_lt_of_le (by decide : 2 < 3) hN)

/-- Linearized evolution of the first Fourier mode $\delta Z_1$ around a balanced incoherent
configuration ($Z_1 = Z_2 = 0$). The three-body contribution vanishes identically and the linear
operator acts on $\delta Z_1$ by multiplication by $\frac{1}{2}e^{i\alpha}$. -/
theorem hasDerivAt_linearizedFirstHarmonic_incoherent {N : ℕ} (hN : 0 < N)
    (K α β : ℝ) {θ₀ : Fin N → ℝ}
    (hZ₁ : Dynamics.kuramotoMeanField N θ₀ = 0)
    (hZ₂ : ∑ j : Fin N, Complex.exp (Complex.I * (2 * θ₀ j : ℂ)) = 0)
    (v : Fin N → ℝ) :
    let δZ₁ : ℂ := ((N : ℝ)⁻¹ : ℂ) * ∑ k : Fin N,
      Complex.I * Complex.exp (Complex.I * (θ₀ k : ℂ)) * (v k : ℂ)
    HasDerivAt (fun ε : ℝ ↦ ((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N,
      Complex.I * Complex.exp (Complex.I * (θ₀ j : ℂ)) *
        (rescaledTwoThreeBodyRHS K α β (fun k ↦ θ₀ k + ε * v k) j : ℂ))
      ((1 / 2 : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * δZ₁) 0 := by
  intro δZ₁
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNc0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNinv0 : ((N : ℝ)⁻¹ : ℂ) ≠ 0 := inv_ne_zero hNc0
  rw [Dynamics.kuramotoMeanField_def, mul_eq_zero] at hZ₁
  have hz : ∑ k : Fin N, Complex.exp (Complex.I * (θ₀ k : ℂ)) = 0 := hZ₁.resolve_left hNinv0
  have hzbar : ∑ k : Fin N, Complex.exp (-Complex.I * (θ₀ k : ℂ)) = 0 := by
    have hconj := congrArg (starRingEnd ℂ) hz
    simp only [map_sum, map_zero, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal] at hconj
    exact hconj
  have hcos_euler : ∀ x : ℝ, (Real.cos x : ℂ) =
      (1 / 2 : ℂ) * (Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-Complex.I * (x : ℂ))) := by
    intro x
    rw [Complex.ofReal_cos, Complex.cos]
    ring_nf
  have hsum_pair : ∑ j : Fin N, Complex.exp (Complex.I * (θ₀ j : ℂ)) *
      ∑ k : Fin N, (Real.cos (θ₀ k - θ₀ j + α) : ℂ) * ((v k : ℂ) - (v j : ℂ)) =
      (1 / 2 : ℂ) * (N : ℂ) * Complex.exp (Complex.I * (α : ℂ)) *
        ∑ k : Fin N, Complex.exp (Complex.I * (θ₀ k : ℂ)) * (v k : ℂ) := by
    have hterm : ∀ j k : Fin N, Complex.exp (Complex.I * (θ₀ j : ℂ)) *
        ((Real.cos (θ₀ k - θ₀ j + α) : ℂ) * ((v k : ℂ) - (v j : ℂ))) =
        (1 / 2 : ℂ) * Complex.exp (Complex.I * (α : ℂ)) *
          (Complex.exp (Complex.I * (θ₀ k : ℂ)) * (v k : ℂ) -
            Complex.exp (Complex.I * (θ₀ k : ℂ)) * (v j : ℂ)) +
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) *
          (Complex.exp (Complex.I * (2 * θ₀ j : ℂ)) *
              (Complex.exp (-Complex.I * (θ₀ k : ℂ)) * (v k : ℂ)) -
            (Complex.exp (Complex.I * (2 * θ₀ j : ℂ)) * (v j : ℂ)) *
              Complex.exp (-Complex.I * (θ₀ k : ℂ))) := by
      intro j k
      rw [hcos_euler]
      have e1 : Complex.exp (Complex.I * (θ₀ j : ℂ)) *
          Complex.exp (Complex.I * ((θ₀ k - θ₀ j + α : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (θ₀ k : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      have e2 : Complex.exp (Complex.I * (θ₀ j : ℂ)) *
          Complex.exp (-Complex.I * ((θ₀ k - θ₀ j + α : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (α : ℂ)) *
            (Complex.exp (Complex.I * (2 * θ₀ j : ℂ)) * Complex.exp (-Complex.I * (θ₀ k : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      linear_combination ((v k : ℂ) - (v j : ℂ)) / 2 * e1 + ((v k : ℂ) - (v j : ℂ)) / 2 * e2
    simp_rw [Finset.mul_sum, hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      hz, hzbar, hZ₂, mul_zero, zero_mul, sub_zero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsum_trip : ∑ j : Fin N, Complex.exp (Complex.I * (θ₀ j : ℂ)) *
      ∑ k : Fin N, ∑ l : Fin N,
        (Real.cos (θ₀ k + θ₀ l - 2 * θ₀ j + β) : ℂ) *
          ((v k : ℂ) + (v l : ℂ) - 2 * (v j : ℂ)) = 0 := by
    have hterm : ∀ j k l : Fin N, Complex.exp (Complex.I * (θ₀ j : ℂ)) *
        ((Real.cos (θ₀ k + θ₀ l - 2 * θ₀ j + β) : ℂ) *
          ((v k : ℂ) + (v l : ℂ) - 2 * (v j : ℂ))) =
        (1 / 2 : ℂ) * Complex.exp (Complex.I * (β : ℂ)) *
          ((Complex.exp (-Complex.I * (θ₀ j : ℂ)) *
              (Complex.exp (Complex.I * (θ₀ k : ℂ)) * (v k : ℂ))) *
              Complex.exp (Complex.I * (θ₀ l : ℂ)) +
            (Complex.exp (-Complex.I * (θ₀ j : ℂ)) * Complex.exp (Complex.I * (θ₀ k : ℂ))) *
              (Complex.exp (Complex.I * (θ₀ l : ℂ)) * (v l : ℂ)) -
            2 * ((Complex.exp (-Complex.I * (θ₀ j : ℂ)) * (v j : ℂ)) *
              Complex.exp (Complex.I * (θ₀ k : ℂ))) * Complex.exp (Complex.I * (θ₀ l : ℂ))) +
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * (β : ℂ)) *
          ((Complex.exp (Complex.I * (3 * θ₀ j : ℂ)) *
              (Complex.exp (-Complex.I * (θ₀ k : ℂ)) * (v k : ℂ))) *
              Complex.exp (-Complex.I * (θ₀ l : ℂ)) +
            (Complex.exp (Complex.I * (3 * θ₀ j : ℂ)) * Complex.exp (-Complex.I * (θ₀ k : ℂ))) *
              (Complex.exp (-Complex.I * (θ₀ l : ℂ)) * (v l : ℂ)) -
            2 * ((Complex.exp (Complex.I * (3 * θ₀ j : ℂ)) * (v j : ℂ)) *
              Complex.exp (-Complex.I * (θ₀ k : ℂ))) * Complex.exp (-Complex.I * (θ₀ l : ℂ))) := by
      intro j k l
      rw [hcos_euler]
      have e1 : Complex.exp (Complex.I * (θ₀ j : ℂ)) *
          Complex.exp (Complex.I * ((θ₀ k + θ₀ l - 2 * θ₀ j + β : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (β : ℂ)) *
            (Complex.exp (-Complex.I * (θ₀ j : ℂ)) *
              (Complex.exp (Complex.I * (θ₀ k : ℂ)) * Complex.exp (Complex.I * (θ₀ l : ℂ)))) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      have e2 : Complex.exp (Complex.I * (θ₀ j : ℂ)) *
          Complex.exp (-Complex.I * ((θ₀ k + θ₀ l - 2 * θ₀ j + β : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (β : ℂ)) *
            (Complex.exp (Complex.I * (3 * θ₀ j : ℂ)) *
              (Complex.exp (-Complex.I * (θ₀ k : ℂ)) * Complex.exp (-Complex.I * (θ₀ l : ℂ)))) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      linear_combination ((v k : ℂ) + (v l : ℂ) - 2 * (v j : ℂ)) / 2 * e1 +
        ((v k : ℂ) + (v l : ℂ) - 2 * (v j : ℂ)) / 2 * e2
    simp_rw [Finset.mul_sum, hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      hz, hzbar, Finset.sum_const_zero, mul_zero, zero_mul, sub_zero, add_zero]
  have hd_each : ∀ j : Fin N, HasDerivAt
      (fun ε : ℝ ↦ Complex.I * Complex.exp (Complex.I * (θ₀ j : ℂ)) *
        (rescaledTwoThreeBodyRHS K α β (fun k ↦ θ₀ k + ε * v k) j : ℂ))
      (Complex.I * Complex.exp (Complex.I * (θ₀ j : ℂ)) *
        (((1 / (N : ℝ)) * ∑ k : Fin N, Real.cos (θ₀ k - θ₀ j + α) * (v k - v j) +
          (K / ((N : ℝ) ^ 2)) * ∑ k : Fin N, ∑ l : Fin N,
            Real.cos (θ₀ k + θ₀ l - 2 * θ₀ j + β) * (v k + v l - 2 * v j) : ℝ) : ℂ)) 0 := by
    intro j
    have hd_real := hasDerivAt_rescaledTwoThreeBodyRHS_general K α β θ₀ v j
    exact hd_real.ofReal_comp.const_mul (Complex.I * Complex.exp (Complex.I * (θ₀ j : ℂ)))
  have hd_sum : HasDerivAt (fun ε : ℝ ↦ ((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N,
      Complex.I * Complex.exp (Complex.I * (θ₀ j : ℂ)) *
        (rescaledTwoThreeBodyRHS K α β (fun k ↦ θ₀ k + ε * v k) j : ℂ))
      (((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N, Complex.I * Complex.exp (Complex.I * (θ₀ j : ℂ)) *
        (((1 / (N : ℝ)) * ∑ k : Fin N, Real.cos (θ₀ k - θ₀ j + α) * (v k - v j) +
          (K / ((N : ℝ) ^ 2)) * ∑ k : Fin N, ∑ l : Fin N,
            Real.cos (θ₀ k + θ₀ l - 2 * θ₀ j + β) * (v k + v l - 2 * v j) : ℝ) : ℂ)) 0 := by
    convert (HasDerivAt.sum fun j _ ↦ hd_each j).const_mul ((N : ℝ)⁻¹ : ℂ) using 1
    ext ε
    congr 1
    exact (Finset.sum_apply ε Finset.univ (fun j ε ↦
      Complex.I * Complex.exp (Complex.I * (θ₀ j : ℂ)) *
        (rescaledTwoThreeBodyRHS K α β (fun k ↦ θ₀ k + ε * v k) j : ℂ))).symm
  have hval : ((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N, Complex.I * Complex.exp (Complex.I * (θ₀ j : ℂ)) *
      (((1 / (N : ℝ)) * ∑ k : Fin N, Real.cos (θ₀ k - θ₀ j + α) * (v k - v j) +
        (K / ((N : ℝ) ^ 2)) * ∑ k : Fin N, ∑ l : Fin N,
          Real.cos (θ₀ k + θ₀ l - 2 * θ₀ j + β) * (v k + v l - 2 * v j) : ℝ) : ℂ) =
      (1 / 2 : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * δZ₁ := by
    have hsplit : ∑ j : Fin N, Complex.I * Complex.exp (Complex.I * (θ₀ j : ℂ)) *
        (((1 / (N : ℝ)) * ∑ k : Fin N, Real.cos (θ₀ k - θ₀ j + α) * (v k - v j) +
          (K / ((N : ℝ) ^ 2)) * ∑ k : Fin N, ∑ l : Fin N,
            Real.cos (θ₀ k + θ₀ l - 2 * θ₀ j + β) * (v k + v l - 2 * v j) : ℝ) : ℂ) =
        Complex.I * ((1 / (N : ℂ)) * ∑ j : Fin N, Complex.exp (Complex.I * (θ₀ j : ℂ)) *
          ∑ k : Fin N, (Real.cos (θ₀ k - θ₀ j + α) : ℂ) * ((v k : ℂ) - (v j : ℂ))) +
        Complex.I * ((K : ℂ) / ((N : ℂ) ^ 2)) * ∑ j : Fin N, Complex.exp (Complex.I * (θ₀ j : ℂ)) *
          ∑ k : Fin N, ∑ l : Fin N,
            (Real.cos (θ₀ k + θ₀ l - 2 * θ₀ j + β) : ℂ) *
              ((v k : ℂ) + (v l : ℂ) - 2 * (v j : ℂ)) := by
      push_cast
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
          Finset.sum_congr rfl fun l _ ↦ ?_
        ring
    rw [hsplit, hsum_pair, hsum_trip, mul_zero, add_zero]
    dsimp only [δZ₁]
    simp only [Finset.mul_sum, mul_assoc]
    field_simp [hNc0]
  rwa [hval] at hd_sum

/-- Real part of the $m = 1$ incoherent eigenvalue $\frac{1}{2}e^{i\alpha}$ equals
`incoherentGrowthRate α` $= \frac{1}{2}\cos\alpha$. -/
theorem re_incoherentEigenvalue_eq (α : ℝ) :
    ((1 / 2 : ℂ) * Complex.exp (Complex.I * (α : ℂ))).re = incoherentGrowthRate α := by
  have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [h12, Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re,
    incoherentGrowthRate_def]
  ring

/-- Positive real growth rate $\frac{1}{2}\cos\alpha > 0$ characterizes linear instability
$\cos\alpha > 0$ of the incoherent state. -/
theorem incoherentGrowthRate_pos_iff (α : ℝ) :
    0 < incoherentGrowthRate α ↔ IsLinearlyUnstableIncoherent α := by
  rw [incoherentGrowthRate_def, isLinearlyUnstableIncoherent_def]
  constructor <;> intro h <;> linarith

/-- Negative real growth rate $\frac{1}{2}\cos\alpha < 0$ characterizes linear stability
$\cos\alpha < 0$ of the incoherent state. -/
theorem incoherentGrowthRate_neg_iff (α : ℝ) :
    incoherentGrowthRate α < 0 ↔ IsLinearlyStableIncoherent α := by
  rw [incoherentGrowthRate_def, isLinearlyStableIncoherent_def]
  constructor <;> intro h <;> linarith

/-- Counterexample refuting the sign in Eq. (4) of `arXiv:2309.09265v2`: for $N = 3$,
$\theta_0 = \mathrm{splayState}\,3$, $K = 0$, $\alpha = 0$, $\beta = 0$, we have $\cos 0 = 1 > 0$
(so Eq. (4)'s condition $\cos\alpha < 0$ fails), the linearized $m = 1$ growth rate is
$+\frac{1}{2} > 0$, and the transverse perturbation $v = (0, -1, 1)$ excites a nonzero first
harmonic whose linearized amplitude grows exponentially as $e^{t/2}$. -/
theorem erratum_eq4_counterexample :
    ∃ (v : Fin 3 → ℝ),
      Dynamics.kuramotoMeanField 3 (splayState 3) = 0 ∧
      (∑ j : Fin 3, Complex.exp (Complex.I * (2 * splayState 3 j : ℂ))) = 0 ∧
      (∀ j : Fin 3, rescaledTwoThreeBodyRHS 0 0 0 (splayState 3) j = 0) ∧
      ¬ IsLinearlyStableIncoherent 0 ∧
      IsLinearlyUnstableIncoherent 0 ∧
      incoherentGrowthRate 0 = 1 / 2 ∧
      (∑ k : Fin 3, v k) = 0 ∧
      let δZ₁ : ℂ := ((3 : ℝ)⁻¹ : ℂ) * ∑ k : Fin 3,
        Complex.I * Complex.exp (Complex.I * (splayState 3 k : ℂ)) * (v k : ℂ)
      let Z₁Lin : ℝ → ℂ := fun t ↦ Complex.exp (((1 / 2 : ℝ) * t : ℝ) : ℂ) * δZ₁
      δZ₁ ≠ 0 ∧
      (∀ t : ℝ, HasDerivAt Z₁Lin
        ((1 / 2 : ℂ) * Complex.exp (Complex.I * (0 : ℂ)) * Z₁Lin t) t) ∧
      (∀ t : ℝ, 0 < t → ‖δZ₁‖ < ‖Z₁Lin t‖) ∧
      Filter.Tendsto (fun t ↦ ‖Z₁Lin t‖) Filter.atTop Filter.atTop := by
  let v : Fin 3 → ℝ := ![0, -1, 1]
  refine ⟨v, kuramotoMeanField_splayState_eq_zero (by decide),
    secondHarmonic_splayState_eq_zero (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact rescaledTwoThreeBodyRHS_eq_zero_of_kuramotoMeanField_eq_zero 0 0 0
      (kuramotoMeanField_splayState_eq_zero (by decide)) j
  · simp [isLinearlyStableIncoherent_def]
  · simp [isLinearlyUnstableIncoherent_def]
  · simp [incoherentGrowthRate_def]
  · simp [Fin.sum_univ_three, v]
  · intro δZ₁ Z₁Lin
    have hδZ₁_ne : δZ₁ ≠ 0 := by
      have hre : δZ₁.re = Real.sqrt 3 / 3 := by
        dsimp only [δZ₁]
        simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, splayState_def,
          Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
        have h0 : Complex.exp (Complex.I * ((2 * Real.pi * 0 / 3 : ℝ) : ℂ)) = 1 := by simp
        have h1 : Complex.exp (Complex.I * ((2 * Real.pi * 1 / 3 : ℝ) : ℂ)) =
            (Real.cos (2 * Real.pi / 3) : ℂ) + (Real.sin (2 * Real.pi / 3) : ℂ) * Complex.I := by
          have : ((2 * Real.pi * 1 / 3 : ℝ) : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) := by
            push_cast; ring
          rw [this, mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        have h2 : Complex.exp (Complex.I * ((2 * Real.pi * 2 / 3 : ℝ) : ℂ)) =
            (Real.cos (4 * Real.pi / 3) : ℂ) + (Real.sin (4 * Real.pi / 3) : ℂ) * Complex.I := by
          have : ((2 * Real.pi * 2 / 3 : ℝ) : ℂ) = ((4 * Real.pi / 3 : ℝ) : ℂ) := by
            push_cast; ring
          rw [this, mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        have hcos1 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
          rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
            Real.cos_pi_div_three]
        have hcos2 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
          rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
            Real.cos_pi_div_three]
        have hsin1 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
          rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
            Real.sin_pi_div_three]
        have hsin2 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
          rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
            Real.sin_pi_div_three]
        rw [h0, h1, h2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one,
          Complex.ofReal_ofNat, mul_zero, zero_add, v]
        norm_num [Complex.mul_re, Complex.add_re, Complex.sub_re, hcos1, hcos2, hsin1, hsin2]
        ring
      intro h0
      rw [h0, Complex.zero_re] at hre
      have hpos : 0 < Real.sqrt 3 / 3 := by positivity
      linarith
    have hnorm : ∀ t : ℝ, ‖Z₁Lin t‖ = Real.exp ((1 / 2 : ℝ) * t) * ‖δZ₁‖ := by
      intro t
      dsimp only [Z₁Lin]
      rw [norm_mul, Complex.norm_exp_ofReal]
    refine ⟨hδZ₁_ne, ?_, ?_, ?_⟩
    · intro t
      have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (((1 / 2 : ℝ) * s : ℝ) : ℂ))
          (Complex.exp (((1 / 2 : ℝ) * t : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) t := by
        have hd_r : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s) (1 / 2 : ℝ) t := by
          simpa using (hasDerivAt_id t).const_mul (1 / 2 : ℝ)
        exact hd_r.ofReal_comp.cexp
      have hmul := hexp.mul_const δZ₁
      have hcoeff : Complex.exp (((1 / 2 : ℝ) * t : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) * δZ₁ =
          (1 / 2 : ℂ) * Complex.exp (Complex.I * (0 : ℂ)) * Z₁Lin t := by
        dsimp only [Z₁Lin]
        simp only [mul_zero, Complex.exp_zero, mul_one]
        norm_num
        ring
      rwa [hcoeff] at hmul
    · intro t ht
      rw [hnorm t]
      have hexp1 : 1 < Real.exp ((1 / 2 : ℝ) * t) := Real.one_lt_exp_iff.mpr (by linarith)
      exact lt_mul_of_one_lt_left (norm_pos_iff.mpr hδZ₁_ne) hexp1
    · simp_rw [hnorm]
      have ht_tend : Filter.Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * t) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) Filter.tendsto_id
      exact (Real.tendsto_exp_atTop.comp ht_tend).atTop_mul_const (norm_pos_iff.mpr hδZ₁_ne)

/-! ### Effects of Frequency Heterogeneity (Section V) -/

/-- When natural frequencies are non-identical ($\omega_{j_1} \ne \omega_{j_2}$), no differentiable
solution of `heterogeneousTwoThreeBodyRHS` can remain in a synchronized point cluster
($\theta_j(t) - \theta_k(t) \in 2\pi\mathbb{Z}$ for all $t, j, k$). -/
theorem no_fullSync_of_nonconst_freq {N : ℕ} {ω : Fin N → ℝ}
    (hω : ∃ j₁ j₂ : Fin N, ω j₁ ≠ ω j₂) (K₁ K₂ α β : ℝ) :
    ¬ ∃ θ : ℝ → Fin N → ℝ,
      (∀ t : ℝ, ∀ j : Fin N,
        HasDerivAt (fun s ↦ θ s j) (heterogeneousTwoThreeBodyRHS ω K₁ K₂ α β (θ t) j) t) ∧
      (∀ t : ℝ, ∀ j k : Fin N, ∃ m : ℤ, θ t j - θ t k = 2 * Real.pi * (m : ℝ)) := by
  rintro ⟨θ, hode, hsync⟩
  obtain ⟨j₁, j₂, hne⟩ := hω
  have hrhs_diff : ∀ t : ℝ,
      heterogeneousTwoThreeBodyRHS ω K₁ K₂ α β (θ t) j₁ -
        heterogeneousTwoThreeBodyRHS ω K₁ K₂ α β (θ t) j₂ = ω j₁ - ω j₂ := by
    intro t
    obtain ⟨m, hm⟩ := hsync t j₂ j₁
    have hpair : ∀ k : Fin N,
        Real.sin (θ t k - θ t j₁ + α) = Real.sin (θ t k - θ t j₂ + α) := by
      intro k
      have harg : θ t k - θ t j₁ + α = (θ t k - θ t j₂ + α) + (m : ℝ) * (2 * Real.pi) := by
        linarith
      rw [harg, Real.sin_add_int_mul_two_pi]
    have htrip : ∀ k l : Fin N,
        Real.sin (θ t k + θ t l - 2 * θ t j₁ + β) =
          Real.sin (θ t k + θ t l - 2 * θ t j₂ + β) := by
      intro k l
      have harg : θ t k + θ t l - 2 * θ t j₁ + β =
          (θ t k + θ t l - 2 * θ t j₂ + β) + ((2 * m : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        linarith
      rw [harg, Real.sin_add_int_mul_two_pi]
    simp only [heterogeneousTwoThreeBodyRHS_def]
    simp_rw [hpair, htrip]
    ring
  let g : ℝ → ℝ := fun t ↦ θ t j₁ - θ t j₂ - (ω j₁ - ω j₂) * t
  have hg_hasDeriv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have hd1 : HasDerivAt (fun s ↦ θ s j₁ - θ s j₂) (ω j₁ - ω j₂) t := by
      have hsub := hasDerivAt_fun_sub (hode t j₁) (hode t j₂)
      rwa [hrhs_diff t] at hsub
    have hd2 : HasDerivAt (fun s ↦ (ω j₁ - ω j₂) * s) (ω j₁ - ω j₂) t := by
      simpa using (hasDerivAt_id t).const_mul (ω j₁ - ω j₂)
    have hsub := hasDerivAt_fun_sub hd1 hd2
    rwa [sub_self] at hsub
  have hg_const : ∀ t : ℝ, g t = g 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun x ↦ (hg_hasDeriv x).differentiableAt)
      (fun x ↦ (hg_hasDeriv x).deriv) t 0
  have hdiff_ne : ω j₁ - ω j₂ ≠ 0 := sub_ne_zero.mpr hne
  let t₀ : ℝ := Real.pi / |ω j₁ - ω j₂|
  have ht₀ : g t₀ = g 0 := hg_const t₀
  obtain ⟨m₁, hm₁⟩ := hsync t₀ j₁ j₂
  obtain ⟨m₀, hm₀⟩ := hsync 0 j₁ j₂
  have hlin : (ω j₁ - ω j₂) * t₀ = 2 * Real.pi * ((m₁ - m₀ : ℤ) : ℝ) := by
    dsimp only [g] at ht₀
    rw [hm₁, hm₀, mul_zero, sub_zero] at ht₀
    push_cast
    linarith
  have habs := congrArg abs hlin
  have habs_lhs : |(ω j₁ - ω j₂) * t₀| = Real.pi := by
    dsimp only [t₀]
    rw [abs_mul, abs_div, abs_abs, mul_div_cancel₀ _ (abs_ne_zero.mpr hdiff_ne),
      abs_of_pos Real.pi_pos]
  have habs_rhs : |2 * Real.pi * ((m₁ - m₀ : ℤ) : ℝ)| =
      2 * Real.pi * |((m₁ - m₀ : ℤ) : ℝ)| := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
  rw [habs_lhs, habs_rhs] at habs
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hint : (1 : ℝ) = 2 * |((m₁ - m₀ : ℤ) : ℝ)| := by
    apply mul_left_cancel₀ hpi
    linarith
  have hintZ : (1 : ℤ) = 2 * |m₁ - m₀| := by exact_mod_cast hint
  omega

/-- The centered Gaussian distribution $\mathcal{N}(0, \sigma^2)$ used in Section V to model
heterogeneous natural frequencies is a probability measure. -/
theorem gaussianFreqLaw_isProbabilityMeasure (σ : NNReal) :
    MeasureTheory.IsProbabilityMeasure (gaussianFreqLaw σ) := by
  rw [gaussianFreqLaw_def]
  infer_instance

end Papers.arxiv_2309_09265
