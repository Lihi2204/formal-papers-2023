module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan V. Fyodorov, "On the density of complex
   eigenvalues of Wigner reaction matrix in a disordered or chaotic system with absorption",
   arXiv:2308.05682 (v1), https://arxiv.org/abs/2308.05682. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05682.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Connected Nonlinear Sigma-Model Kernel and Combinatorial Collapse

Derivation of equivalent algebraic and differential representations of the connected
nonlinear $\sigma$-model kernel $\mathcal{R}_M(p, q \mid \lambda, \lambda_1)$, the
Leibniz–binomial collapse from the pre-summed connected density to the closed-form
derivative representation, and the Cartan coordinate Laplacian identity.

## Main declarations

- `one_le_cartanVar`, `cartanVar_eq_one_iff`, `one_lt_cartanVar`: lower bound $x_\gamma(u, v) \ge 1$
  and characterization of the boundary point $(u, v) = (0, \gamma)$.
- `planarLaplacian_cartanVar`, `gradNormSq_cartanVar`, `planarLaplacian_comp_cartanVar`,
  `quarterLaplacian_comp_cartanVar`: Laplacian and gradient identities relating
  $\partial_u^2 + \partial_v^2$ to the Legendre-type operator $\mathcal{L}_x$.
- `sigmaKernelProd_eq_one_sub`, `sigmaKernelProd_eq_cartan_ratio`,
  `sigmaConnectedKernel_eq_legendreDiffOp`, `sigmaConnectedKernel_eq_binomial_sum`:
  equivalent forms of the connected $\sigma$-model kernel for $M$ equivalent channels.
- `leibniz_power_mul`, `binomial_alternating_double_sum`, `binomial_leibniz_collapse`,
  `connectedDensityPreSum_eq_connectedDensity`: Leibniz and binomial identities collapsing
  the $M$-term sum into a single $(M-1)$-th derivative.

## Source correspondence

- `K-eigenvalues.tex` (`arXiv:2308.05682v1`):
  Section 2.2 (Eqs. `\ref{corrGperf1}`, `\ref{corrGperf2}`, `\ref{denKcontB}`,
  `\ref{denKcontFINA}`, Remarks 1–2, Eqs. `\ref{xdef}`, `\ref{identdiff}`, `\ref{xtilddef}`,
  `\ref{corrGperf1xtild}`).

## Formalization notes

- Corrected typographical omissions in `arXiv:2308.05682v1`: missing factor $q$ in the
  linear-in-$\lambda, \lambda_1$ denominator/numerator terms of Eqs. `\ref{corrG}`,
  `\ref{corrGperf1}`, and `\ref{corrGperf2}`. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2308_05682

public section

/-! ### Cartan Coordinate and Differential Operator Identities -/

/-- For $\gamma > 0$ and $v > 0$, the Cartan radial variable satisfies
$x_\gamma(u, v) = \frac{u^2 + v^2 + \gamma^2}{2\gamma v} \ge 1$. -/
theorem one_le_cartanVar {γ u v : ℝ} (hγ : 0 < γ) (hv : 0 < v) :
    1 ≤ cartanVar γ u v := by
  rw [cartanVar_def, one_le_div (by positivity)]
  nlinarith [sq_nonneg u, sq_nonneg (v - γ)]

/-- For $\gamma > 0$ and $v > 0$, $x_\gamma(u, v) = 1$ if and only if $(u, v) = (0, \gamma)$. -/
theorem cartanVar_eq_one_iff {γ u v : ℝ} (hγ : 0 < γ) (hv : 0 < v) :
    cartanVar γ u v = 1 ↔ u = 0 ∧ v = γ := by
  rw [cartanVar_def, div_eq_one_iff_eq (by positivity)]
  constructor
  · intro h
    have hsq : u ^ 2 + (v - γ) ^ 2 = 0 := by linarith
    have hu : u ^ 2 = 0 := by nlinarith [sq_nonneg u, sq_nonneg (v - γ)]
    have hvγ : (v - γ) ^ 2 = 0 := by nlinarith [sq_nonneg u, sq_nonneg (v - γ)]
    exact ⟨sq_eq_zero_iff.mp hu, sub_eq_zero.mp (sq_eq_zero_iff.mp hvγ)⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- For $\gamma > 0$, $v > 0$, and $(u, v) \ne (0, \gamma)$, we have $1 < x_\gamma(u, v)$. -/
theorem one_lt_cartanVar {γ u v : ℝ} (hγ : 0 < γ) (hv : 0 < v) (huv : ¬(u = 0 ∧ v = γ)) :
    1 < cartanVar γ u v :=
  lt_of_le_of_ne (one_le_cartanVar hγ hv) (fun h ↦ huv ((cartanVar_eq_one_iff hγ hv).mp h.symm))

private lemma hasDerivAt_cartanVar_fst (γ u v : ℝ) :
    HasDerivAt (fun u' ↦ cartanVar γ u' v) (u / (γ * v)) u := by
  rw [show (fun u' ↦ cartanVar γ u' v) = fun u' ↦ (u' ^ 2 + v ^ 2 + γ ^ 2) / (2 * γ * v) from
    funext fun u' ↦ cartanVar_def γ u' v]
  convert (((hasDerivAt_pow 2 u).add_const (v ^ 2)).add_const (γ ^ 2)).div_const (2 * γ * v) using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring

private lemma hasDerivAt_cartanVar_snd {γ : ℝ} (hγ : γ ≠ 0) (u : ℝ) {v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (fun v' ↦ cartanVar γ u v') ((v ^ 2 - u ^ 2 - γ ^ 2) / (2 * γ * v ^ 2)) v := by
  rw [show (fun v' ↦ cartanVar γ u v') = fun v' ↦ (u ^ 2 + v' ^ 2 + γ ^ 2) / (2 * γ * v') from
    funext fun v' ↦ cartanVar_def γ u v']
  have hnum : HasDerivAt (fun v' : ℝ ↦ u ^ 2 + v' ^ 2 + γ ^ 2) (2 * v) v := by
    convert (((hasDerivAt_pow 2 v).const_add (u ^ 2)).add_const (γ ^ 2)) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hden : HasDerivAt (fun v' : ℝ ↦ 2 * γ * v') (2 * γ) v := by
    simpa using (hasDerivAt_id v).const_mul (2 * γ)
  convert hnum.div hden (mul_ne_zero (mul_ne_zero (by norm_num) hγ) hv) using 1
  field_simp; ring

/-- The two-dimensional Euclidean Laplacian of $x_\gamma(u, v)$ is
$(\partial_u^2 + \partial_v^2) x_\gamma(u, v) = \frac{2 x_\gamma(u, v)}{v^2}$. -/
theorem planarLaplacian_cartanVar {γ u v : ℝ} (hγ : 0 < γ) (hv : 0 < v) :
    planarLaplacian (cartanVar γ) u v = 2 * cartanVar γ u v / v ^ 2 := by
  rw [planarLaplacian_def, cartanVar_def]
  have hdu1 : (fun u' ↦ deriv (fun u'' ↦ cartanVar γ u'' v) u') = fun u' ↦ u' / (γ * v) :=
    funext fun u' ↦ (hasDerivAt_cartanVar_fst γ u' v).deriv
  have hdu2 : deriv (fun u' ↦ deriv (fun u'' ↦ cartanVar γ u'' v) u') u = 1 / (γ * v) := by
    rw [hdu1]; exact (by simpa using (hasDerivAt_id u).div_const (γ * v) :
      HasDerivAt (fun u' : ℝ ↦ u' / (γ * v)) (1 / (γ * v)) u).deriv
  have hdv1 : (fun v' ↦ deriv (fun v'' ↦ cartanVar γ u v'') v') =ᶠ[nhds v]
      fun v' ↦ (v' ^ 2 - u ^ 2 - γ ^ 2) / (2 * γ * v' ^ 2) :=
    (eventually_ne_nhds hv.ne').mono fun v' hv' ↦ (hasDerivAt_cartanVar_snd hγ.ne' u hv').deriv
  have hdv_aux : HasDerivAt (fun v' : ℝ ↦ (v' ^ 2 - u ^ 2 - γ ^ 2) / (2 * γ * v' ^ 2))
      ((2 * v * (2 * γ * v ^ 2) - (v ^ 2 - u ^ 2 - γ ^ 2) * (2 * γ * (2 * v))) /
        (2 * γ * v ^ 2) ^ 2) v := by
    have hnum : HasDerivAt (fun v' : ℝ ↦ v' ^ 2 - u ^ 2 - γ ^ 2) (2 * v) v := by
      convert (((hasDerivAt_pow 2 v).sub_const (u ^ 2)).sub_const (γ ^ 2)) using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    have hden : HasDerivAt (fun v' : ℝ ↦ 2 * γ * v' ^ 2) (2 * γ * (2 * v)) v := by
      convert (hasDerivAt_pow 2 v).const_mul (2 * γ) using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    exact hnum.div hden (by positivity)
  rw [hdu2, hdv1.deriv_eq, hdv_aux.deriv]
  field_simp; ring

/-- The squared Euclidean gradient norm of $x_\gamma(u, v)$ is
$(\partial_u x_\gamma)^2 + (\partial_v x_\gamma)^2 = \frac{x_\gamma(u, v)^2 - 1}{v^2}$. -/
theorem gradNormSq_cartanVar {γ u v : ℝ} (hγ : 0 < γ) (hv : 0 < v) :
    (deriv (fun u' ↦ cartanVar γ u' v) u) ^ 2 +
      (deriv (fun v' ↦ cartanVar γ u v') v) ^ 2 =
      ((cartanVar γ u v) ^ 2 - 1) / v ^ 2 := by
  rw [(hasDerivAt_cartanVar_fst γ u v).deriv, (hasDerivAt_cartanVar_snd hγ.ne' u hv.ne').deriv,
    cartanVar_def]
  field_simp; ring

private lemma contDiffAt_cartanVar_fst (γ u v : ℝ) :
    ContDiffAt ℝ 2 (fun u' ↦ cartanVar γ u' v) u := by
  rw [show (fun u' ↦ cartanVar γ u' v) = fun u' ↦ (u' ^ 2 + v ^ 2 + γ ^ 2) / (2 * γ * v) from
    funext fun u' ↦ cartanVar_def γ u' v]
  fun_prop

private lemma contDiffAt_cartanVar_snd {γ : ℝ} (hγ : γ ≠ 0) (u : ℝ) {v : ℝ} (hv : v ≠ 0) :
    ContDiffAt ℝ 2 (fun v' ↦ cartanVar γ u v') v := by
  rw [show (fun v' ↦ cartanVar γ u v') = fun v' ↦ (u ^ 2 + v' ^ 2 + γ ^ 2) / (2 * γ * v') from
    funext fun v' ↦ cartanVar_def γ u v']
  have hden : (2 * γ * v) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hγ) hv
  fun_prop (disch := assumption)

private lemma secondDeriv_comp_oneDim {Φ g : ℝ → ℝ} {s : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (g s)) (hg : ContDiffAt ℝ 2 g s) :
    deriv (fun s' ↦ deriv (fun s'' ↦ Φ (g s'')) s') s =
      deriv (deriv Φ) (g s) * (deriv g s) ^ 2 + deriv Φ (g s) * deriv (deriv g) s := by
  have h1_ev : (fun s' ↦ deriv (fun s'' ↦ Φ (g s'')) s') =ᶠ[nhds s]
      fun s' ↦ deriv Φ (g s') * deriv g s' := by
    filter_upwards [hg.continuousAt.preimage_mem_nhds (hΦ.eventually (by simp)),
      hg.eventually (by simp)] with s' hΦ' hg'
    dsimp at hΦ'
    exact ((hΦ'.differentiableAt (by simp)).hasDerivAt.comp s'
      (hg'.differentiableAt (by simp)).hasDerivAt).deriv
  have hd1 : HasDerivAt (deriv Φ) (deriv (deriv Φ) (g s)) (g s) :=
    ((hΦ.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hdg0 : HasDerivAt g (deriv g s) s := (hg.differentiableAt (by simp)).hasDerivAt
  have hdg1 : HasDerivAt (deriv g) (deriv (deriv g) s) s :=
    ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hmul : HasDerivAt (fun s' ↦ deriv Φ (g s') * deriv g s')
      (deriv (deriv Φ) (g s) * deriv g s * deriv g s + deriv Φ (g s) * deriv (deriv g) s) s :=
    (hd1.comp s hdg0).mul hdg1
  rw [h1_ev.deriv_eq, hmul.deriv]
  ring

/-- Remark 1 (Eq. `\ref{identdiff}`): for $\gamma > 0$, $v > 0$, and $C^2$ radial profile $\Phi$,
$(\partial_u^2 + \partial_v^2)\Phi(x_\gamma(u, v))
= \frac{1}{v^2}\frac{d}{dx}\left((x^2 - 1)\frac{d\Phi}{dx}\right)\Big|_{x = x_\gamma(u, v)}$. -/
theorem planarLaplacian_comp_cartanVar {Φ : ℝ → ℝ} {γ u v : ℝ}
    (hγ : 0 < γ) (hv : 0 < v) (hΦ : ContDiffAt ℝ 2 Φ (cartanVar γ u v)) :
    planarLaplacian (fun u' v' ↦ Φ (cartanVar γ u' v')) u v =
      (1 / v ^ 2) * legendreDiffOp Φ (cartanVar γ u v) := by
  rw [planarLaplacian_def, legendreDiffOp_def]
  have hdu := secondDeriv_comp_oneDim (g := fun u' ↦ cartanVar γ u' v) hΦ
    (contDiffAt_cartanVar_fst γ u v)
  have hdv := secondDeriv_comp_oneDim (g := fun v' ↦ cartanVar γ u v') hΦ
    (contDiffAt_cartanVar_snd hγ.ne' u hv.ne')
  have hlap := planarLaplacian_cartanVar (u := u) hγ hv
  rw [planarLaplacian_def] at hlap
  have hgrad := gradNormSq_cartanVar (u := u) hγ hv
  have hd_leg : HasDerivAt (fun t : ℝ ↦ (t ^ 2 - 1) * deriv Φ t)
      (2 * cartanVar γ u v * deriv Φ (cartanVar γ u v) +
        ((cartanVar γ u v) ^ 2 - 1) * deriv (deriv Φ) (cartanVar γ u v))
      (cartanVar γ u v) := by
    have ht : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * cartanVar γ u v) (cartanVar γ u v) := by
      convert (hasDerivAt_pow 2 (cartanVar γ u v)).sub_const (1 : ℝ) using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    have hdΦ : HasDerivAt (deriv Φ) (deriv (deriv Φ) (cartanVar γ u v)) (cartanVar γ u v) :=
      ((hΦ.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
    convert ht.mul hdΦ using 1
  rw [hdu, hdv, hd_leg.deriv]
  linear_combination
    deriv (deriv Φ) (cartanVar γ u v) * hgrad + deriv Φ (cartanVar γ u v) * hlap

/-- Remark 2 (Eq. `\ref{corrGperf1xtild}`): for $\gamma > 0$, $q > 0$, and $C^2$ profile $f$,
$\mathcal{L}_{p,q} f(\tilde{x}) = \frac{1}{4q^2}\mathcal{L}_{\tilde{x}} f(\tilde{x})$
at $\tilde{x} = x_\gamma(p, q)$. -/
theorem quarterLaplacian_comp_cartanVar {f : ℝ → ℝ} {γ p q : ℝ}
    (hγ : 0 < γ) (hq : 0 < q) (hf : ContDiffAt ℝ 2 f (cartanVar γ p q)) :
    quarterLaplacian (fun p' q' ↦ f (cartanVar γ p' q')) p q =
      (1 / (4 * q ^ 2)) * legendreDiffOp f (cartanVar γ p q) := by
  rw [quarterLaplacian_def, planarLaplacian_comp_cartanVar hγ hq hf]
  ring

private lemma planarLaplacian_congr {f g : ℝ → ℝ → ℝ} {p q : ℝ}
    (hp : ∀ p', f p' q = g p' q) (hq : ∀ᶠ q' in nhds q, f p q' = g p q') :
    planarLaplacian f p q = planarLaplacian g p q := by
  rw [planarLaplacian_def, planarLaplacian_def]
  have h1 : (fun p' ↦ deriv (fun p'' ↦ f p'' q) p') = fun p' ↦ deriv (fun p'' ↦ g p'' q) p' := by
    ext p'; congr 1; ext p''; exact hp p''
  have h2 : (fun q' ↦ deriv (fun q'' ↦ f p q'') q') =ᶠ[nhds q]
      fun q' ↦ deriv (fun q'' ↦ g p q'') q' :=
    hq.eventually_nhds.mono fun _ hq' ↦ Filter.EventuallyEq.deriv_eq hq'
  rw [h1, h2.deriv_eq]

private lemma quarterLaplacian_congr {f g : ℝ → ℝ → ℝ} {p q : ℝ}
    (hp : ∀ p', f p' q = g p' q) (hq : ∀ᶠ q' in nhds q, f p q' = g p q') :
    quarterLaplacian f p q = quarterLaplacian g p q := by
  rw [quarterLaplacian_def, quarterLaplacian_def, planarLaplacian_congr hp hq]

/-! ### Equivalent Forms of the Connected Nonlinear Sigma-Model Kernel -/

private lemma sigma_denom_pos {γ₀ p q t : ℝ} (hγ₀ : 0 < γ₀) (hq : 0 < q) (ht : 0 ≤ t) :
    0 < p ^ 2 + q ^ 2 + 2 * γ₀ * q * t + γ₀ ^ 2 := by
  have : 0 ≤ 2 * γ₀ * q * t := by positivity
  positivity

/-- Eq. `\ref{corrGperf1}`: for $E = 0$, $\nu = 1/\pi$, and $M$ equivalent channels
$\gamma_c = \gamma_0 > 0$, the $\sigma$-model channel product takes the form
$\left(1 - \frac{2 q \gamma_0 (\lambda_1 - \lambda)}
{p^2 + q^2 + 2 \gamma_0 q \lambda_1 + \gamma_0^2}\right)^M$. -/
theorem sigmaKernelProd_eq_one_sub {M : ℕ} {γ : Fin M → ℝ} {γ₀ lam lam1 p q : ℝ}
    (hγ : ∀ c, γ c = γ₀) (hγ₀ : 0 < γ₀) (hq : 0 < q) (hlam1 : 1 ≤ lam1) :
    sigmaKernelProd γ 0 (1 / Real.pi) lam lam1 p q =
      (1 - 2 * q * γ₀ * (lam1 - lam) / (p ^ 2 + q ^ 2 + 2 * γ₀ * q * lam1 + γ₀ ^ 2)) ^ M := by
  rw [sigmaKernelProd_def]
  have hden : p ^ 2 + q ^ 2 + 2 * γ₀ * q * lam1 + γ₀ ^ 2 ≠ 0 :=
    (sigma_denom_pos hγ₀ hq (by linarith)).ne'
  have hpi : Real.pi * (1 / Real.pi) = 1 := mul_one_div_cancel Real.pi_ne_zero
  have hterm : ∀ c : Fin M,
      ((p - γ c * 0 / 2) ^ 2 + q ^ 2 + 2 * Real.pi * (1 / Real.pi) * γ c * q * lam +
        (Real.pi * (1 / Real.pi) * γ c) ^ 2) /
      ((p - γ c * 0 / 2) ^ 2 + q ^ 2 + 2 * Real.pi * (1 / Real.pi) * γ c * q * lam1 +
        (Real.pi * (1 / Real.pi) * γ c) ^ 2) =
      1 - 2 * q * γ₀ * (lam1 - lam) / (p ^ 2 + q ^ 2 + 2 * γ₀ * q * lam1 + γ₀ ^ 2) := by
    intro c
    rw [hγ c]
    have h1 : (p - γ₀ * 0 / 2) ^ 2 + q ^ 2 + 2 * Real.pi * (1 / Real.pi) * γ₀ * q * lam +
        (Real.pi * (1 / Real.pi) * γ₀) ^ 2 =
        (p ^ 2 + q ^ 2 + 2 * γ₀ * q * lam1 + γ₀ ^ 2) - 2 * q * γ₀ * (lam1 - lam) := by
      linear_combination (2 * γ₀ * q * lam + Real.pi * (1 / Real.pi) * γ₀ ^ 2 + γ₀ ^ 2) * hpi
    have h2 : (p - γ₀ * 0 / 2) ^ 2 + q ^ 2 + 2 * Real.pi * (1 / Real.pi) * γ₀ * q * lam1 +
        (Real.pi * (1 / Real.pi) * γ₀) ^ 2 =
        p ^ 2 + q ^ 2 + 2 * γ₀ * q * lam1 + γ₀ ^ 2 := by
      linear_combination (2 * γ₀ * q * lam1 + Real.pi * (1 / Real.pi) * γ₀ ^ 2 + γ₀ ^ 2) * hpi
    rw [h1, h2, sub_div, div_self hden]
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Remark 2 (Eqs. `\ref{xtilddef}`, `\ref{corrGperf1xtild}`): in terms of the Cartan variable
$\tilde{x} = x_{\gamma_0}(p, q)$, the $\sigma$-model channel product equals
$\left(\frac{\tilde{x} + \lambda}{\tilde{x} + \lambda_1}\right)^M$. -/
theorem sigmaKernelProd_eq_cartan_ratio {M : ℕ} {γ : Fin M → ℝ} {γ₀ lam lam1 p q : ℝ}
    (hγ : ∀ c, γ c = γ₀) (hγ₀ : 0 < γ₀) (hq : 0 < q) (hlam1 : 1 ≤ lam1) :
    sigmaKernelProd γ 0 (1 / Real.pi) lam lam1 p q =
      ((cartanVar γ₀ p q + lam) / (cartanVar γ₀ p q + lam1)) ^ M := by
  rw [sigmaKernelProd_eq_one_sub hγ hγ₀ hq hlam1, cartanVar_def]
  have hden : p ^ 2 + q ^ 2 + 2 * γ₀ * q * lam1 + γ₀ ^ 2 ≠ 0 :=
    (sigma_denom_pos hγ₀ hq (by linarith)).ne'
  have h2 : (2 * γ₀ * q) ≠ 0 := by positivity
  congr 1; field_simp; ring

/-- Remark 2 (Eq. `\ref{corrGperf1xtild}`): for $M$ equivalent channels $\gamma_c = \gamma_0 > 0$,
$\mathcal{R}_M(p, q \mid \lambda, \lambda_1) = \frac{1}{4 q^2}\mathcal{L}_{\tilde{x}}
\left[\left(\frac{\tilde{x} + \lambda}{\tilde{x} + \lambda_1}\right)^M\right]$
at $\tilde{x} = x_{\gamma_0}(p, q)$. -/
theorem sigmaConnectedKernel_eq_legendreDiffOp {M : ℕ} {γ₀ lam lam1 p q : ℝ}
    (hγ₀ : 0 < γ₀) (hq : 0 < q) (hlam1 : 1 ≤ lam1) :
    sigmaConnectedKernel (fun _ : Fin M ↦ γ₀) 0 (1 / Real.pi) lam lam1 p q =
      (1 / (4 * q ^ 2)) *
        legendreDiffOp (fun t ↦ ((t + lam) / (t + lam1)) ^ M) (cartanVar γ₀ p q) := by
  rw [sigmaConnectedKernel_def, quarterLaplacian_congr
    (f := fun p' q' ↦ sigmaKernelProd (fun _ : Fin M ↦ γ₀) 0 (1 / Real.pi) lam lam1 p' q')
    (g := fun p' q' ↦ ((cartanVar γ₀ p' q' + lam) / (cartanVar γ₀ p' q' + lam1)) ^ M)
    (fun p' ↦ sigmaKernelProd_eq_cartan_ratio (p := p') (fun _ ↦ rfl) hγ₀ hq hlam1)
    ((eventually_gt_nhds hq).mono fun q' hq' ↦
      sigmaKernelProd_eq_cartan_ratio (p := p) (fun _ ↦ rfl) hγ₀ hq' hlam1)]
  have hx1 : 1 ≤ cartanVar γ₀ p q := one_le_cartanVar hγ₀ hq
  have hden : cartanVar γ₀ p q + lam1 ≠ 0 := by linarith
  have hf : ContDiffAt ℝ 2 (fun t : ℝ ↦ ((t + lam) / (t + lam1)) ^ M) (cartanVar γ₀ p q) := by
    fun_prop (disch := assumption)
  exact quarterLaplacian_comp_cartanVar hγ₀ hq hf

private lemma iteratedDeriv_const_div_add_mul (A B : ℝ) :
    ∀ (n : ℕ) {t : ℝ}, A + B * t ≠ 0 →
      iteratedDeriv n (fun s ↦ B / (A + B * s)) t =
        (-1 : ℝ) ^ n * (Nat.factorial n : ℝ) * (B / (A + B * t)) ^ (n + 1)
  | 0, t, _ => by simp
  | n + 1, t, ht => by
    have hopen : IsOpen { s : ℝ | A + B * s ≠ 0 } :=
      isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_id))
    have hev : iteratedDeriv n (fun s ↦ B / (A + B * s)) =ᶠ[nhds t]
        fun s ↦ (-1 : ℝ) ^ n * (Nat.factorial n : ℝ) * (B / (A + B * s)) ^ (n + 1) := by
      filter_upwards [hopen.mem_nhds ht] with s hs
      exact iteratedDeriv_const_div_add_mul A B n hs
    have hd_inner : HasDerivAt (fun s : ℝ ↦ B / (A + B * s)) (-B ^ 2 / (A + B * t) ^ 2) t := by
      have hden : HasDerivAt (fun s : ℝ ↦ A + B * s) B t := by
        simpa using (hasDerivAt_id t).const_mul B |>.const_add A
      have h := (hasDerivAt_const t B).div hden ht
      convert h using 1
      ring
    have hd_pow : HasDerivAt (fun s : ℝ ↦ (B / (A + B * s)) ^ (n + 1))
        ((↑(n + 1) : ℝ) * (B / (A + B * t)) ^ n * (-B ^ 2 / (A + B * t) ^ 2)) t := by
      have hc := (hasDerivAt_pow (n + 1) (B / (A + B * t))).comp t hd_inner
      simp only [Function.comp_def, Nat.add_one_sub_one] at hc
      exact hc
    rw [iteratedDeriv_succ, hev.deriv_eq, (hd_pow.const_mul _).deriv, Nat.factorial_succ,
      Nat.cast_mul, pow_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    have hpow : (A + B * t) ^ (n + 2) ≠ 0 := pow_ne_zero (n + 2) ht
    have heq1 : (B / (A + B * t)) ^ n = B ^ n / (A + B * t) ^ n := div_pow B (A + B * t) n
    have heq2 : (B / (A + B * t)) ^ (n + 1 + 1) = B ^ (n + 2) / (A + B * t) ^ (n + 2) :=
      div_pow B (A + B * t) (n + 2)
    rw [heq1, heq2]
    have hmul : (A + B * t) ^ n * (A + B * t) ^ 2 = (A + B * t) ^ (n + 2) := by
      rw [← pow_add]
    field_simp [ht, hpow]
    rw [← pow_add]
    ring

private lemma contDiffAt_iteratedDeriv_slice_nat {g : ℝ → ℝ → ℝ} :
    ∀ (n m : ℕ) {t x : ℝ},
      ContDiffAt ℝ ((n + m : ℕ) : WithTop ℕ∞) (Function.uncurry g) (t, x) →
        ContDiffAt ℝ (m : WithTop ℕ∞)
          (Function.uncurry (fun s r ↦ iteratedDeriv n (fun s' ↦ g s' r) s)) (t, x)
  | 0, m, _, _, hg => by simpa [Function.uncurry] using hg
  | n + 1, m, t, x, hg => by
    have hord : ((n + (m + 1) : ℕ) : WithTop ℕ∞) = ((n + 1 + m : ℕ) : WithTop ℕ∞) := by
      congr 1; omega
    have hIH : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞)
        (Function.uncurry (fun s r ↦ iteratedDeriv n (fun s' ↦ g s' r) s)) (t, x) :=
      contDiffAt_iteratedDeriv_slice_nat n (m + 1) (hord ▸ hg)
    have hopen : ∀ᶠ p in nhds (t, x), ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞)
        (Function.uncurry (fun s r ↦ iteratedDeriv n (fun s' ↦ g s' r) s)) p :=
      hIH.eventually (by simp)
    have hev : (Function.uncurry (fun s r ↦ iteratedDeriv (n + 1) (fun s' ↦ g s' r) s)) =ᶠ[
        nhds (t, x)]
        fun p : ℝ × ℝ ↦ fderiv ℝ
          (Function.uncurry (fun s r ↦ iteratedDeriv n (fun s' ↦ g s' r) s)) p (1, 0) := by
      filter_upwards [hopen] with p hp
      rw [Function.uncurry_apply_pair, iteratedDeriv_succ]
      have hd : DifferentiableAt ℝ
          (Function.uncurry (fun s r ↦ iteratedDeriv n (fun s' ↦ g s' r) s)) p :=
        hp.differentiableAt (by simp)
      exact (TauCeti.hasDerivAt_parameterCurve_uncurry hd).deriv
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact (hIH.fderiv_right (by norm_cast)).clm_apply contDiffAt_const

private lemma iteratedDeriv_deriv_comm_nat {g : ℝ → ℝ → ℝ} :
    ∀ (n : ℕ) {t x : ℝ},
      ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry g) (t, x) →
        iteratedDeriv n (fun s ↦ deriv (fun r ↦ g s r) x) t =
          deriv (fun r ↦ iteratedDeriv n (fun s ↦ g s r) t) x
  | 0, t, x, hg => by simp only [iteratedDeriv_zero]
  | n + 1, t, x, hg => by
    have hopen : ∀ᶠ p in nhds (t, x),
        ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry g) p := by
      have hord : ((n + 2 : ℕ) : WithTop ℕ∞) ≤ ((n + 1 + 2 : ℕ) : WithTop ℕ∞) := by
        norm_cast; omega
      exact (hg.of_le hord).eventually (fun h ↦ ENat.natCast_ne_top (n + 2) (WithTop.coe_inj.mp h))
    have hIH_ev : (iteratedDeriv n (fun s ↦ deriv (fun r ↦ g s r) x)) =ᶠ[nhds t]
        fun s ↦ deriv (fun r ↦ iteratedDeriv n (fun s' ↦ g s' r) s) x := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hopen]
        with s hs
      exact iteratedDeriv_deriv_comm_nat n hs
    have hH : ContDiffAt ℝ (minSmoothness ℝ 2)
        (Function.uncurry (fun s r ↦ iteratedDeriv n (fun s' ↦ g s' r) s)) (t, x) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact contDiffAt_iteratedDeriv_slice_nat n 2 (hg.of_le (by norm_cast; omega))
    rw [iteratedDeriv_succ, hIH_ev.deriv_eq]
    have hcomm := deriv_deriv_comm hH
    dsimp [Function.uncurry] at hcomm
    rw [hcomm]
    congr 1; ext r
    rw [iteratedDeriv_succ]

private lemma iteratedDeriv_quarterLaplacian_comm {h : ℝ → ℝ → ℝ → ℝ} {t p q : ℝ} (n : ℕ)
    (hp : ContDiffAt ℝ ((n + 5 : ℕ) : WithTop ℕ∞)
      (Function.uncurry (fun t' p' ↦ h t' p' q)) (t, p))
    (hq : ContDiffAt ℝ ((n + 5 : ℕ) : WithTop ℕ∞)
      (Function.uncurry (fun t' q' ↦ h t' p q')) (t, q)) :
    iteratedDeriv n (fun t' ↦ quarterLaplacian (fun p' q' ↦ h t' p' q') p q) t =
      quarterLaplacian (fun p' q' ↦ iteratedDeriv n (fun t' ↦ h t' p' q') t) p q := by
  have comm_slice : ∀ {F : ℝ → ℝ → ℝ} {x : ℝ},
      ContDiffAt ℝ ((n + 5 : ℕ) : WithTop ℕ∞) (Function.uncurry F) (t, x) →
        ContDiffAt ℝ (n : WithTop ℕ∞)
            (fun t' ↦ deriv (fun x' ↦ deriv (fun x'' ↦ F t' x'') x') x) t ∧
          iteratedDeriv n (fun t' ↦ deriv (fun x' ↦ deriv (fun x'' ↦ F t' x'') x') x) t =
            deriv (fun x' ↦ deriv (fun x'' ↦ iteratedDeriv n (fun t' ↦ F t' x'') t) x') x := by
    intro F x hF
    have hsw : ContDiffAt ℝ ((1 + (n + 4) : ℕ) : WithTop ℕ∞)
        (Function.uncurry (fun x' t' ↦ F t' x')) (x, t) := by
      have hord : ((1 + (n + 4) : ℕ) : WithTop ℕ∞) ≤ ((n + 5 : ℕ) : WithTop ℕ∞) := by
        norm_cast; omega
      exact (hF.of_le hord).comp (x, t) (contDiffAt_snd.prodMk contDiffAt_fst)
    have hs1 := contDiffAt_iteratedDeriv_slice_nat (g := fun x' t' ↦ F t' x') 1 (n + 4) hsw
    have hs2 := contDiffAt_iteratedDeriv_slice_nat
      (g := fun x' t' ↦ iteratedDeriv 1 (fun x'' ↦ F t' x'') x') 1 n
      (hs1.of_le (by norm_cast; omega))
    have hslice : ContDiffAt ℝ (n : WithTop ℕ∞)
        (fun t' ↦ deriv (fun x' ↦ deriv (fun x'' ↦ F t' x'') x') x) t := by
      have hsub := hs2.comp t (contDiffAt_const.prodMk contDiffAt_id)
      convert hsub using 1
      ext t'
      simp [Function.uncurry, iteratedDeriv_one]
    refine ⟨hslice, ?_⟩
    have hs1' : ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞)
        (Function.uncurry (fun t' x' ↦ deriv (fun x'' ↦ F t' x'') x')) (t, x) := by
      have hord : ((n + 2 : ℕ) : WithTop ℕ∞) ≤ ((n + 4 : ℕ) : WithTop ℕ∞) := by
        norm_cast; omega
      have hsub := (hs1.of_le hord).comp (t, x) (contDiffAt_snd.prodMk contDiffAt_fst)
      convert hsub using 1
      ext ⟨t', x'⟩
      simp [Function.uncurry, iteratedDeriv_one]
    rw [iteratedDeriv_deriv_comm_nat (g := fun t' x' ↦ deriv (fun x'' ↦ F t' x'') x') n hs1']
    have hopen : ∀ᶠ r in nhds (t, x),
        ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry F) r := by
      have hord : ((n + 2 : ℕ) : WithTop ℕ∞) ≤ ((n + 5 : ℕ) : WithTop ℕ∞) := by
        norm_cast; omega
      exact (hF.of_le hord).eventually (fun h ↦ ENat.natCast_ne_top (n + 2) (WithTop.coe_inj.mp h))
    have hev : (fun x' ↦ iteratedDeriv n (fun t' ↦ deriv (fun x'' ↦ F t' x'') x') t) =ᶠ[
        nhds x] fun x' ↦ deriv (fun x'' ↦ iteratedDeriv n (fun t' ↦ F t' x'') t) x' := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hopen]
        with x' hx'
      exact iteratedDeriv_deriv_comm_nat (g := F) n hx'
    exact hev.deriv_eq
  obtain ⟨hdiff_p, hcomm_p⟩ := comm_slice (F := fun t' p' ↦ h t' p' q) hp
  obtain ⟨hdiff_q, hcomm_q⟩ := comm_slice (F := fun t' q' ↦ h t' p q') hq
  simp only [quarterLaplacian_def, planarLaplacian_def]
  have h_sum : (fun t' : ℝ ↦ deriv (fun p' ↦ deriv (fun p'' ↦ h t' p'' q) p') p +
      deriv (fun q' ↦ deriv (fun q'' ↦ h t' p q'') q') q) =
      (fun t' ↦ deriv (fun p' ↦ deriv (fun p'' ↦ h t' p'' q) p') p) +
      (fun t' ↦ deriv (fun q' ↦ deriv (fun q'' ↦ h t' p q'') q') q) := rfl
  rw [iteratedDeriv_const_mul_field, h_sum, iteratedDeriv_add hdiff_p hdiff_q, hcomm_p, hcomm_q]

private lemma quarterLaplacian_add {f g : ℝ → ℝ → ℝ} {p q : ℝ}
    (hf1 : DifferentiableAt ℝ (fun p' ↦ deriv (fun p'' ↦ f p'' q) p') p)
    (hg1 : DifferentiableAt ℝ (fun p' ↦ deriv (fun p'' ↦ g p'' q) p') p)
    (hf2 : DifferentiableAt ℝ (fun q' ↦ deriv (fun q'' ↦ f p q'') q') q)
    (hg2 : DifferentiableAt ℝ (fun q' ↦ deriv (fun q'' ↦ g p q'') q') q)
    (hfp : ∀ᶠ p' in nhds p, DifferentiableAt ℝ (fun p'' ↦ f p'' q) p')
    (hgp : ∀ᶠ p' in nhds p, DifferentiableAt ℝ (fun p'' ↦ g p'' q) p')
    (hfq : ∀ᶠ q' in nhds q, DifferentiableAt ℝ (fun q'' ↦ f p q'') q')
    (hgq : ∀ᶠ q' in nhds q, DifferentiableAt ℝ (fun q'' ↦ g p q'') q') :
    quarterLaplacian (fun p' q' ↦ f p' q' + g p' q') p q =
      quarterLaplacian f p q + quarterLaplacian g p q := by
  rw [quarterLaplacian_def, quarterLaplacian_def, quarterLaplacian_def,
    planarLaplacian_def, planarLaplacian_def, planarLaplacian_def]
  have hp_ev : (fun p' ↦ deriv (fun p'' ↦ f p'' q + g p'' q) p') =ᶠ[nhds p]
      fun p' ↦ deriv (fun p'' ↦ f p'' q) p' + deriv (fun p'' ↦ g p'' q) p' :=
    (hfp.and hgp).mono fun _ h ↦ deriv_add h.1 h.2
  have hq_ev : (fun q' ↦ deriv (fun q'' ↦ f p q'' + g p q'') q') =ᶠ[nhds q]
      fun q' ↦ deriv (fun q'' ↦ f p q'') q' + deriv (fun q'' ↦ g p q'') q' :=
    (hfq.and hgq).mono fun _ h ↦ deriv_add h.1 h.2
  rw [hp_ev.deriv_eq, hq_ev.deriv_eq,
    show deriv (fun p' ↦ deriv (fun p'' ↦ f p'' q) p' + deriv (fun p'' ↦ g p'' q) p') p =
      deriv (fun p' ↦ deriv (fun p'' ↦ f p'' q) p') p +
        deriv (fun p' ↦ deriv (fun p'' ↦ g p'' q) p') p from deriv_add hf1 hg1,
    show deriv (fun q' ↦ deriv (fun q'' ↦ f p q'') q' + deriv (fun q'' ↦ g p q'') q') q =
      deriv (fun q' ↦ deriv (fun q'' ↦ f p q'') q') q +
        deriv (fun q' ↦ deriv (fun q'' ↦ g p q'') q') q from deriv_add hf2 hg2]
  ring

private lemma quarterLaplacian_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ) (p q : ℝ) :
    quarterLaplacian (fun p' q' ↦ c * f p' q') p q = c * quarterLaplacian f p q := by
  rw [quarterLaplacian_def, quarterLaplacian_def, planarLaplacian_def, planarLaplacian_def,
    show (fun p' ↦ deriv (fun p'' ↦ c * f p'' q) p') =
      fun p' ↦ c * deriv (fun p'' ↦ f p'' q) p' from
      funext fun _ ↦ deriv_const_mul_field c (v := fun p'' ↦ f p'' q),
    show (fun q' ↦ deriv (fun q'' ↦ c * f p q'') q') =
      fun q' ↦ c * deriv (fun q'' ↦ f p q'') q' from
      funext fun _ ↦ deriv_const_mul_field c (v := fun q'' ↦ f p q''),
    deriv_const_mul_field c (v := fun p' ↦ deriv (fun p'' ↦ f p'' q) p'),
    deriv_const_mul_field c (v := fun q' ↦ deriv (fun q'' ↦ f p q'') q')]
  ring

private lemma quarterLaplacian_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ → ℝ) (p q : ℝ)
    (hp : ∀ i ∈ s, ∀ p', ContDiffAt ℝ 2 (fun p'' ↦ f i p'' q) p')
    (hq : ∀ i ∈ s, ∀ᶠ q' in nhds q, ContDiffAt ℝ 2 (fun q'' ↦ f i p q'') q') :
    ∑ i ∈ s, quarterLaplacian (f i) p q =
      quarterLaplacian (fun p' q' ↦ ∑ i ∈ s, f i p' q') p q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quarterLaplacian_def, planarLaplacian_def]
  | @insert a t ha ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hp hq
    rw [Finset.sum_insert ha, ih hp.2 hq.2]
    have htp : ∀ p', ContDiffAt ℝ 2 (fun p'' ↦ ∑ i ∈ t, f i p'' q) p' :=
      fun p' ↦ ContDiffAt.sum fun i hi ↦ hp.2 i hi p'
    have htq : ∀ᶠ q' in nhds q, ContDiffAt ℝ 2 (fun q'' ↦ ∑ i ∈ t, f i p q'') q' := by
      rw [← Finset.eventually_all] at hq
      exact hq.2.mono fun q' hq' ↦ ContDiffAt.sum fun i hi ↦ hq' i hi
    simp_rw [Finset.sum_insert ha]
    symm
    exact quarterLaplacian_add
      (((hp.1 p).derivWithin (m := 1) (by norm_num)).differentiableAt (by simp))
      (((htp p).derivWithin (m := 1) (by norm_num)).differentiableAt (by simp))
      (((hq.1.self_of_nhds).derivWithin (m := 1) (by norm_num)).differentiableAt (by simp))
      (((htq.self_of_nhds).derivWithin (m := 1) (by norm_num)).differentiableAt (by simp))
      (Filter.Eventually.of_forall fun p' ↦ (hp.1 p').differentiableAt (by simp))
      (Filter.Eventually.of_forall fun p' ↦ (htp p').differentiableAt (by simp))
      (hq.1.mono fun q' hq' ↦ hq'.differentiableAt (by simp))
      (htq.mono fun q' hq' ↦ hq'.differentiableAt (by simp))

/-- Eq. `\ref{corrGperf2}`: expanding the binomial in Eq. `\ref{corrGperf1}` expresses the
connected $\sigma$-model kernel for $M \ge 1$ equivalent channels as a finite sum of
$(\lambda_1 - \lambda)^l / (l - 1)!$ times the $(l - 1)$-th $\lambda_1$-derivative of
$\mathcal{L}_{p,q}\frac{2 q \gamma_0}{p^2 + q^2 + 2\gamma_0 q \lambda_1 + \gamma_0^2}$. -/
theorem sigmaConnectedKernel_eq_binomial_sum {M : ℕ} (hM : 1 ≤ M) {γ₀ lam lam1 p q : ℝ}
    (hγ₀ : 0 < γ₀) (hq : 0 < q) (hlam1 : 1 ≤ lam1) :
    sigmaConnectedKernel (fun _ : Fin M ↦ γ₀) 0 (1 / Real.pi) lam lam1 p q =
      -∑ l ∈ Finset.Icc 1 M,
        (Nat.choose M l : ℝ) * ((lam1 - lam) ^ l / (Nat.factorial (l - 1) : ℝ)) *
          iteratedDeriv (l - 1) (fun t ↦ quarterLaplacian
            (fun p' q' ↦ 2 * q' * γ₀ / (p' ^ 2 + q' ^ 2 + 2 * γ₀ * q' * t + γ₀ ^ 2)) p q) lam1 := by
  let h : ℝ → ℝ → ℝ → ℝ := fun t p' q' ↦
    2 * q' * γ₀ / (p' ^ 2 + q' ^ 2 + 2 * γ₀ * q' * t + γ₀ ^ 2)
  have h_smooth : ∀ {n : WithTop ℕ∞} {t p' q' : ℝ}, 0 < t → 0 < q' →
      ContDiffAt ℝ n (fun r : ℝ × ℝ × ℝ ↦ h r.1 r.2.1 r.2.2) (t, p', q') := by
    intro n t p' q' ht hq'
    have hden : p' ^ 2 + q' ^ 2 + 2 * γ₀ * q' * t + γ₀ ^ 2 ≠ 0 :=
      (sigma_denom_pos hγ₀ hq' ht.le).ne'
    dsimp [h]; fun_prop (disch := assumption)
  have h_comm : ∀ l ∈ Finset.Icc 1 M,
      iteratedDeriv (l - 1) (fun t ↦ quarterLaplacian (fun p' q' ↦ h t p' q') p q) lam1 =
        quarterLaplacian (fun p' q' ↦ iteratedDeriv (l - 1) (fun t ↦ h t p' q') lam1) p q := by
    intro l _
    refine iteratedDeriv_quarterLaplacian_comm (h := h) (l - 1) ?_ ?_
    · have hcomp : (Function.uncurry (fun t' p' ↦ h t' p' q)) =
          (fun r : ℝ × ℝ × ℝ ↦ h r.1 r.2.1 r.2.2) ∘ fun r : ℝ × ℝ ↦ (r.1, r.2, q) := rfl
      rw [hcomp]
      exact (h_smooth (t := lam1) (p' := p) (q' := q) (by linarith) hq).comp (lam1, p)
        (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))
    · have hcomp : (Function.uncurry (fun t' q' ↦ h t' p q')) =
          (fun r : ℝ × ℝ × ℝ ↦ h r.1 r.2.1 r.2.2) ∘ fun r : ℝ × ℝ ↦ (r.1, p, r.2) := rfl
      rw [hcomp]
      exact (h_smooth (t := lam1) (p' := p) (q' := q) (by linarith) hq).comp (lam1, q)
        (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
  have h_term_eval : ∀ l ∈ Finset.Icc 1 M,
      -(Nat.choose M l : ℝ) * ((lam1 - lam) ^ l / (Nat.factorial (l - 1) : ℝ)) *
        quarterLaplacian (fun p' q' ↦ iteratedDeriv (l - 1) (fun t ↦ h t p' q') lam1) p q =
      quarterLaplacian (fun p' q' ↦
        (Nat.choose M l : ℝ) * (-(lam1 - lam) * h lam1 p' q') ^ l) p q := by
    intro l hl
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have h_it : ∀ p' q', 0 < q' →
        iteratedDeriv (l - 1) (fun t ↦ h t p' q') lam1 =
          (-1 : ℝ) ^ (l - 1) * (Nat.factorial (l - 1) : ℝ) * (h lam1 p' q') ^ l := by
      intro p' q' hq'
      have hden : p' ^ 2 + q' ^ 2 + γ₀ ^ 2 + (2 * γ₀ * q') * lam1 ≠ 0 := by
        have := sigma_denom_pos (p := p') hγ₀ hq' (by linarith : 0 ≤ lam1); linarith
      have heq := iteratedDeriv_const_div_add_mul (p' ^ 2 + q' ^ 2 + γ₀ ^ 2)
        (2 * γ₀ * q') (l - 1) hden
      have hfun_eq : (fun s ↦ 2 * γ₀ * q' / (p' ^ 2 + q' ^ 2 + γ₀ ^ 2 + 2 * γ₀ * q' * s)) =
          fun s ↦ h s p' q' := by ext s; dsimp [h]; ring
      rw [hfun_eq] at heq
      rw [heq, Nat.sub_add_cancel hl1]; dsimp [h]; ring
    rw [quarterLaplacian_congr
      (f := fun p' q' ↦ iteratedDeriv (l - 1) (fun t ↦ h t p' q') lam1)
      (g := fun p' q' ↦ (-1 : ℝ) ^ (l - 1) * (Nat.factorial (l - 1) : ℝ) * (h lam1 p' q') ^ l)
      (fun p' ↦ h_it p' q hq) ((eventually_gt_nhds hq).mono fun q' hq' ↦ h_it p q' hq'),
      quarterLaplacian_const_mul, ← mul_assoc, ← quarterLaplacian_const_mul]
    congr 1; ext p' q'
    have hfac_ne : (Nat.factorial (l - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow_neg : (-1 : ℝ) ^ l = -(-1 : ℝ) ^ (l - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hl1, pow_succ]
      ring
    rw [mul_pow, neg_eq_neg_one_mul (lam1 - lam), mul_pow, hpow_neg]
    field_simp [hfac_ne]
  have h_sum_lap :
      ∑ l ∈ Finset.Icc 1 M,
        quarterLaplacian
          (fun p' q' ↦ (Nat.choose M l : ℝ) * (-(lam1 - lam) * h lam1 p' q') ^ l) p q =
      quarterLaplacian (fun p' q' ↦
        ∑ l ∈ Finset.Icc 1 M, (Nat.choose M l : ℝ) * (-(lam1 - lam) * h lam1 p' q') ^ l) p q := by
    refine quarterLaplacian_sum _ _ p q (fun l _ p' ↦ ?_) (fun l _ ↦ ?_)
    · have hden : p' ^ 2 + q ^ 2 + 2 * γ₀ * q * lam1 + γ₀ ^ 2 ≠ 0 :=
        (sigma_denom_pos hγ₀ hq (by linarith)).ne'
      dsimp [h]; fun_prop (disch := assumption)
    · filter_upwards [eventually_gt_nhds hq] with q' hq'
      have hden : p ^ 2 + q' ^ 2 + 2 * γ₀ * q' * lam1 + γ₀ ^ 2 ≠ 0 :=
        (sigma_denom_pos hγ₀ hq' (by linarith)).ne'
      dsimp [h]; fun_prop (disch := assumption)
  have hbinom : ∀ p' q', 0 < q' →
      sigmaKernelProd (fun _ : Fin M ↦ γ₀) 0 (1 / Real.pi) lam lam1 p' q' =
        (∑ l ∈ Finset.Icc 1 M, (Nat.choose M l : ℝ) * (-(lam1 - lam) * h lam1 p' q') ^ l) + 1 := by
    intro p' q' hq'
    rw [sigmaKernelProd_eq_one_sub (fun _ ↦ rfl) hγ₀ hq' hlam1]
    have hsub : 1 - 2 * q' * γ₀ * (lam1 - lam) / (p' ^ 2 + q' ^ 2 + 2 * γ₀ * q' * lam1 + γ₀ ^ 2) =
        (-(lam1 - lam) * h lam1 p' q') + 1 := by dsimp [h]; ring
    rw [hsub, add_pow]
    have hrange : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_pow]
    rw [add_comm]
    exact congrArg (· + 1) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  calc
    sigmaConnectedKernel (fun _ : Fin M ↦ γ₀) 0 (1 / Real.pi) lam lam1 p q
      = quarterLaplacian
          (fun p' q' ↦ sigmaKernelProd (fun _ : Fin M ↦ γ₀) 0 (1 / Real.pi) lam lam1 p' q') p q :=
        sigmaConnectedKernel_def _ _ _ _ _ _ _
    _ = quarterLaplacian (fun p' q' ↦
          ∑ l ∈ Finset.Icc 1 M, (Nat.choose M l : ℝ) * (-(lam1 - lam) * h lam1 p' q') ^ l) p q := by
        rw [quarterLaplacian_congr
          (f := fun p' q' ↦ sigmaKernelProd (fun _ : Fin M ↦ γ₀) 0 (1 / Real.pi) lam lam1 p' q')
          (g := fun p' q' ↦
            (∑ l ∈ Finset.Icc 1 M, (Nat.choose M l : ℝ) * (-(lam1 - lam) * h lam1 p' q') ^ l) + 1)
          (fun p' ↦ hbinom p' q hq) ((eventually_gt_nhds hq).mono fun q' hq' ↦ hbinom p q' hq'),
          quarterLaplacian_def, quarterLaplacian_def, planarLaplacian_def, planarLaplacian_def,
          deriv_add_const' (1 : ℝ),
          Filter.EventuallyEq.deriv_eq ((eventually_gt_nhds hq).mono fun _ _ ↦
            by rw [deriv_add_const' (1 : ℝ)])]
    _ = ∑ l ∈ Finset.Icc 1 M,
          quarterLaplacian
            (fun p' q' ↦ (Nat.choose M l : ℝ) * (-(lam1 - lam) * h lam1 p' q') ^ l) p q :=
        h_sum_lap.symm
    _ = ∑ l ∈ Finset.Icc 1 M,
          -(Nat.choose M l : ℝ) * ((lam1 - lam) ^ l / (Nat.factorial (l - 1) : ℝ)) *
            quarterLaplacian (fun p' q' ↦ iteratedDeriv (l - 1) (fun t ↦ h t p' q') lam1) p q :=
        Finset.sum_congr rfl fun l hl ↦ (h_term_eval l hl).symm
    _ = -∑ l ∈ Finset.Icc 1 M,
          (Nat.choose M l : ℝ) * ((lam1 - lam) ^ l / (Nat.factorial (l - 1) : ℝ)) *
            iteratedDeriv (l - 1) (fun t ↦ quarterLaplacian
              (fun p' q' ↦ 2 * q' * γ₀ / (p' ^ 2 + q' ^ 2 + 2 * γ₀ * q' * t + γ₀ ^ 2)) p q)
              lam1 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [h_comm l hl]; ring

/-! ### Combinatorial and Leibniz Collapse (`denKcontB` to `denKcontFINA`) -/

private lemma iteratedDeriv_sub_const_pow (m k : ℕ) (lam x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ (t - lam) ^ m) x =
      (Nat.descFactorial m k : ℝ) * (x - lam) ^ (m - k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hev : iteratedDeriv k (fun t : ℝ ↦ (t - lam) ^ m) =ᶠ[nhds x]
        fun t : ℝ ↦ (Nat.descFactorial m k : ℝ) * (t - lam) ^ (m - k) :=
      Filter.Eventually.of_forall fun t ↦ ih t
    rw [iteratedDeriv_succ, hev.deriv_eq]
    by_cases hmk : m - k = 0
    · simp [hmk]
    · have hd : HasDerivAt (fun t : ℝ ↦ (Nat.descFactorial m k : ℝ) * (t - lam) ^ (m - k))
          ((Nat.descFactorial m k : ℝ) * ((m - k : ℕ) * (x - lam) ^ (m - k - 1))) x := by
        have h1 := ((hasDerivAt_id x).sub_const lam)
        have h2 := (hasDerivAt_pow (m - k) (x - lam)).comp x h1
        simp only [Function.comp_def, mul_one] at h2
        exact h2.const_mul _
      rw [hd.deriv, Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub]
      ring

/-- Leibniz differentiation formula for $(t - \lambda)^l T(t)$ of order $l - 1$:
$\frac{d^{l-1}}{dx^{l-1}}\left[(x - \lambda)^l T(x)\right]
= \sum_{k=0}^{l-1} \binom{l-1}{k} \frac{l!}{(k+1)!} (x - \lambda)^{k+1} T^{(k)}(x)$. -/
theorem leibniz_power_mul {l : ℕ} (hl : 1 ≤ l) (lam x : ℝ) {T : ℝ → ℝ}
    (hT : ContDiffAt ℝ ((l - 1 : ℕ) : WithTop ℕ∞) T x) :
    iteratedDeriv (l - 1) (fun t ↦ (t - lam) ^ l * T t) x =
      ∑ k ∈ Finset.range l,
        (Nat.choose (l - 1) k : ℝ) * ((Nat.factorial l : ℝ) / (Nat.factorial (k + 1) : ℝ)) *
          (x - lam) ^ (k + 1) * iteratedDeriv k T x := by
  have hfun : (fun t ↦ (t - lam) ^ l * T t) = (fun t ↦ (t - lam) ^ l) * T := rfl
  have hpow_smooth : ContDiffAt ℝ ((l - 1 : ℕ) : WithTop ℕ∞) (fun t : ℝ ↦ (t - lam) ^ l) x := by
    fun_prop
  rw [hfun, iteratedDeriv_mul hpow_smooth hT, Nat.sub_add_cancel hl]
  rw [← Finset.sum_range_reflect (fun i : ℕ ↦ (Nat.choose (l - 1) i : ℝ) *
    iteratedDeriv i (fun t : ℝ ↦ (t - lam) ^ l) x * iteratedDeriv (l - 1 - i) T x) l]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkl : k < l := Finset.mem_range.mp hk
  have hsub : l - (l - 1 - k) = k + 1 := by omega
  have hsub2 : l - 1 - (l - 1 - k) = k := by omega
  rw [← Nat.choose_symm (by omega : l - 1 - k ≤ l - 1), hsub2, iteratedDeriv_sub_const_pow, hsub,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hchoose : (Nat.choose l (l - 1 - k) : ℝ) * (Nat.factorial (l - 1 - k) : ℝ) *
      (Nat.factorial (k + 1) : ℝ) = (Nat.factorial l : ℝ) := by
    have hmul := Nat.choose_mul_factorial_mul_factorial (by omega : l - 1 - k ≤ l)
    rw [hsub] at hmul; exact_mod_cast hmul
  have hfac_ne : (Nat.factorial (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfac_ne]
  linear_combination
    (Nat.choose (l - 1) k : ℝ) * (x - lam) ^ (k + 1) * iteratedDeriv k T x * hchoose

/-- Alternating binomial sum identity collapsing the double sum over $l \in \{k+1, \ldots, M\}$:
$\sum_{l=k+1}^M \binom{M}{l} \frac{(-1)^{l-1}}{(l-1)!} \binom{l-1}{k} \frac{l!}{(k+1)!}
= \frac{(-1)^{M-1}}{(M-1)!} \delta_{k, M-1}$. -/
theorem binomial_alternating_double_sum {M k : ℕ} (hM : 1 ≤ M) (hk : k < M) :
    ∑ l ∈ Finset.Icc (k + 1) M,
      (Nat.choose M l : ℝ) * ((-1 : ℝ) ^ (l - 1) / (Nat.factorial (l - 1) : ℝ)) *
        (Nat.choose (l - 1) k : ℝ) * ((Nat.factorial l : ℝ) / (Nat.factorial (k + 1) : ℝ)) =
      if k = M - 1 then (-1 : ℝ) ^ (M - 1) / (Nat.factorial (M - 1) : ℝ) else 0 := by
  have hico : Finset.Icc (k + 1) M = Finset.Ico (k + 1) (M + 1) := by
    ext l; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hico, Finset.sum_Ico_eq_sum_range, show M + 1 - (k + 1) = (M - 1 - k) + 1 by omega]
  have hterm : ∀ n ∈ Finset.range ((M - 1 - k) + 1),
      (Nat.choose M (k + 1 + n) : ℝ) * ((-1 : ℝ) ^ (k + 1 + n - 1) /
        (Nat.factorial (k + 1 + n - 1) : ℝ)) *
        (Nat.choose (k + 1 + n - 1) k : ℝ) *
        ((Nat.factorial (k + 1 + n) : ℝ) / (Nat.factorial (k + 1) : ℝ)) =
      ((-1 : ℝ) ^ k * (Nat.factorial M : ℝ) /
        ((Nat.factorial (M - 1 - k) : ℝ) * (Nat.factorial k : ℝ) *
          (Nat.factorial (k + 1) : ℝ))) *
        ((-1 : ℝ) ^ n * (Nat.choose (M - 1 - k) n : ℝ)) := by
    intro n hn
    have hn_le : n ≤ M - 1 - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have h1 : k + 1 + n - 1 = k + n := by omega
    have h2 : M - (k + 1 + n) = (M - 1 - k) - n := by omega
    have h3 : k + n - k = n := by omega
    rw [h1]
    have hch1 : (Nat.choose M (k + 1 + n) : ℝ) * (Nat.factorial (k + 1 + n) : ℝ) *
        (Nat.factorial ((M - 1 - k) - n) : ℝ) = (Nat.factorial M : ℝ) := by
      have hmul := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 + n ≤ M)
      rw [h2] at hmul; exact_mod_cast hmul
    have hch2 : (Nat.choose (k + n) k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial n : ℝ) =
        (Nat.factorial (k + n) : ℝ) := by
      have hmul := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ k + n)
      rw [h3] at hmul; exact_mod_cast hmul
    have hch3 : (Nat.choose (M - 1 - k) n : ℝ) * (Nat.factorial n : ℝ) *
        (Nat.factorial ((M - 1 - k) - n) : ℝ) = (Nat.factorial (M - 1 - k) : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hn_le
    have hfac_ne : ∀ m : ℕ, (Nat.factorial m : ℝ) ≠ 0 :=
      fun m ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [pow_add]
    field_simp [hfac_ne (k + n), hfac_ne (k + 1), hfac_ne (M - 1 - k),
      hfac_ne k, hfac_ne n, hfac_ne ((M - 1 - k) - n)]
    rw [← hch1, ← hch2, ← hch3]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have halt : (∑ n ∈ Finset.range ((M - 1 - k) + 1),
      (-1 : ℝ) ^ n * (Nat.choose (M - 1 - k) n : ℝ)) = if M - 1 - k = 0 then 1 else 0 := by
    have hz : ((∑ n ∈ Finset.range ((M - 1 - k) + 1),
        ((-1 : ℤ) ^ n * (Nat.choose (M - 1 - k) n : ℤ))) : ℝ) =
        ((if M - 1 - k = 0 then (1 : ℤ) else 0) : ℝ) := by
      exact_mod_cast (Int.alternating_sum_range_choose (n := M - 1 - k))
    simpa [Int.cast_sum] using hz
  rw [halt]
  by_cases hkm : k = M - 1
  · subst hkm
    simp only [Nat.sub_self, ↓reduceIte, mul_one, Nat.factorial_zero, Nat.cast_one, one_mul]
    have hM_fac : (Nat.factorial M : ℝ) = (M : ℝ) * (Nat.factorial (M - 1) : ℝ) := by
      conv_lhs =>
        rw [← Nat.sub_add_cancel hM, Nat.factorial_succ, Nat.cast_mul, Nat.sub_add_cancel hM]
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hf_ne : (Nat.factorial (M - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hM_fac, Nat.sub_add_cancel hM]; field_simp [hM_ne, hf_ne]; exact hM_fac.symm
  · have hsub0 : M - 1 - k ≠ 0 := by omega
    simp [hkm, hsub0]

/-- Collapsing the $M$-term Leibniz–binomial sum (Eqs. `\ref{denKcontB}` to `\ref{denKcontFINA}`):
$\sum_{l=1}^M \binom{M}{l}\frac{(-1)^{l-1}}{(l-1)!}\frac{\partial^{l-1}}{\partial x^{l-1}}
\left[(x - \lambda)^l T(x)\right]
= \frac{(-1)^{M-1}}{(M-1)!}(x - \lambda)^M \frac{\partial^{M-1} T}{\partial x^{M-1}}(x)$. -/
theorem binomial_leibniz_collapse {M : ℕ} (hM : 1 ≤ M) (lam x : ℝ) {T : ℝ → ℝ}
    (hT : ContDiffAt ℝ ((M - 1 : ℕ) : WithTop ℕ∞) T x) :
    ∑ l ∈ Finset.Icc 1 M,
      (Nat.choose M l : ℝ) * ((-1 : ℝ) ^ (l - 1) / (Nat.factorial (l - 1) : ℝ)) *
        iteratedDeriv (l - 1) (fun t ↦ (t - lam) ^ l * T t) x =
      ((-1 : ℝ) ^ (M - 1) / (Nat.factorial (M - 1) : ℝ)) *
        (x - lam) ^ M * iteratedDeriv (M - 1) T x := by
  have hinner : ∀ l ∈ Finset.Icc 1 M,
      (Nat.choose M l : ℝ) * ((-1 : ℝ) ^ (l - 1) / (Nat.factorial (l - 1) : ℝ)) *
        iteratedDeriv (l - 1) (fun t ↦ (t - lam) ^ l * T t) x =
      ∑ k ∈ Finset.range M,
        if k < l then
          ((Nat.choose M l : ℝ) * ((-1 : ℝ) ^ (l - 1) / (Nat.factorial (l - 1) : ℝ)) *
            (Nat.choose (l - 1) k : ℝ) * ((Nat.factorial l : ℝ) / (Nat.factorial (k + 1) : ℝ))) *
            ((x - lam) ^ (k + 1) * iteratedDeriv k T x)
        else 0 := by
    intro l hl
    obtain ⟨hl1, hlM⟩ := Finset.mem_Icc.mp hl
    rw [leibniz_power_mul hl1 lam x (hT.of_le (by norm_cast; omega)), Finset.mul_sum]
    have hsub : Finset.range l = (Finset.range M).filter (fun k ↦ k < l) := by
      ext k; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have hcol : ∀ k ∈ Finset.range M,
      (∑ l ∈ Finset.Icc 1 M,
        if k < l then
          ((Nat.choose M l : ℝ) * ((-1 : ℝ) ^ (l - 1) / (Nat.factorial (l - 1) : ℝ)) *
            (Nat.choose (l - 1) k : ℝ) * ((Nat.factorial l : ℝ) / (Nat.factorial (k + 1) : ℝ))) *
            ((x - lam) ^ (k + 1) * iteratedDeriv k T x)
        else 0) =
      if k = M - 1 then
        ((-1 : ℝ) ^ (M - 1) / (Nat.factorial (M - 1) : ℝ)) *
          (x - lam) ^ M * iteratedDeriv (M - 1) T x
      else 0 := by
    intro k hk
    have hkM : k < M := Finset.mem_range.mp hk
    have hfilt : (Finset.Icc 1 M).filter (fun l ↦ k < l) = Finset.Icc (k + 1) M := by
      ext l; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, binomial_alternating_double_sum hM hkM]
    by_cases hkm : k = M - 1
    · subst hkm; simp only [↓reduceIte, Nat.sub_add_cancel hM]; ring
    · simp [hkm]
  rw [Finset.sum_congr rfl hcol, Finset.sum_ite_eq' (Finset.range M) (M - 1)]
  simp [show M - 1 < M by omega]

/-- Eq. `\ref{denKcontFINA}`: for $M \ge 1$ equivalent channels ($\gamma > 0$), $v > 0$,
$(u, v) \ne (0, \gamma)$ (so $x_\gamma(u, v) > 1$), and $F(\lambda, x)$ smooth of order $M - 1$
in $x \in (1, \infty)$, the pre-summed connected density `connectedDensityPreSum` collapses
to `connectedDensity`. -/
theorem connectedDensityPreSum_eq_connectedDensity {M : ℕ} (hM : 1 ≤ M) {F : ℝ → ℝ → ℝ}
    {γ u v : ℝ} (hγ : 0 < γ) (hv : 0 < v) (huv : ¬(u = 0 ∧ v = γ))
    (hF : ∀ lam ∈ Set.Icc (-1 : ℝ) 1,
      ContDiffOn ℝ ((M - 1 : ℕ) : WithTop ℕ∞) (F lam) (Set.Ioi 1)) :
    connectedDensityPreSum M F γ u v = connectedDensity M F γ u v := by
  rw [connectedDensityPreSum_def, connectedDensity_def]
  set c : ℝ := (-1 : ℝ) ^ (M - 1) / (Nat.factorial (M - 1) : ℝ)
  have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ cartanVar γ p.1 p.2) (u, v) := by
    rw [show (fun p : ℝ × ℝ ↦ cartanVar γ p.1 p.2) =
      fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2 + γ ^ 2) / (2 * γ * p.2) from
      funext fun p ↦ cartanVar_def γ p.1 p.2]
    have hden : 2 * γ * v ≠ 0 := by positivity
    fun_prop (disch := assumption)
  have hopen : ∀ᶠ p : ℝ × ℝ in nhds (u, v), 1 < cartanVar γ p.1 p.2 :=
    hcont.eventually (isOpen_Ioi.mem_nhds (one_lt_cartanVar hγ hv huv))
  have hpt : ∀ u' v', 1 < cartanVar γ u' v' →
      (∫ lam in (-1 : ℝ)..1, ∑ l ∈ Finset.Icc 1 M,
        (Nat.choose M l : ℝ) * ((-1 : ℝ) ^ (l - 1) / (Nat.factorial (l - 1) : ℝ)) *
          iteratedDeriv (l - 1)
            (fun t ↦ (t - lam) ^ l * (F lam t / (t - lam) ^ 2)) (cartanVar γ u' v')) =
      c * ∫ lam in (-1 : ℝ)..1,
        (cartanVar γ u' v' - lam) ^ M *
          iteratedDeriv (M - 1) (fun t ↦ F lam t / (t - lam) ^ 2) (cartanVar γ u' v') := by
    intro u' v' hx'
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun lam hlam ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hlam
    have hden : (cartanVar γ u' v' - lam) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (sub_ne_zero.mpr (lt_of_le_of_lt hlam.2 hx').ne')
    have hFl : ContDiffAt ℝ ((M - 1 : ℕ) : WithTop ℕ∞) (F lam) (cartanVar γ u' v') :=
      (hF lam hlam).contDiffAt (isOpen_Ioi.mem_nhds hx')
    have hTl : ContDiffAt ℝ ((M - 1 : ℕ) : WithTop ℕ∞)
        (fun t ↦ F lam t / (t - lam) ^ 2) (cartanVar γ u' v') := by fun_prop (disch := assumption)
    dsimp [c]; rw [← mul_assoc]
    exact binomial_leibniz_collapse hM lam (cartanVar γ u' v') hTl
  have hopen_u : ∀ᶠ u' in nhds u, 1 < cartanVar γ u' v :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hopen
  have hopen_v : ∀ᶠ v' in nhds v, 1 < cartanVar γ u v' :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hopen
  have hdu : (fun u' ↦ deriv (fun u'' ↦
      ∫ lam in (-1 : ℝ)..1, ∑ l ∈ Finset.Icc 1 M,
        (Nat.choose M l : ℝ) * ((-1 : ℝ) ^ (l - 1) / (Nat.factorial (l - 1) : ℝ)) *
          iteratedDeriv (l - 1)
            (fun t ↦ (t - lam) ^ l * (F lam t / (t - lam) ^ 2)) (cartanVar γ u'' v)) u') =ᶠ[
      nhds u] fun u' ↦ c * deriv (fun u'' ↦
        ∫ lam in (-1 : ℝ)..1, (cartanVar γ u'' v - lam) ^ M *
          iteratedDeriv (M - 1) (fun t ↦ F lam t / (t - lam) ^ 2) (cartanVar γ u'' v)) u' := by
    filter_upwards [hopen_u.eventually_nhds] with u' hu'
    rw [Filter.EventuallyEq.deriv_eq (hu'.mono fun u'' hu'' ↦ hpt u'' v hu''),
      deriv_const_mul_field]
  have hdv : (fun v' ↦ deriv (fun v'' ↦
      ∫ lam in (-1 : ℝ)..1, ∑ l ∈ Finset.Icc 1 M,
        (Nat.choose M l : ℝ) * ((-1 : ℝ) ^ (l - 1) / (Nat.factorial (l - 1) : ℝ)) *
          iteratedDeriv (l - 1)
            (fun t ↦ (t - lam) ^ l * (F lam t / (t - lam) ^ 2)) (cartanVar γ u v'')) v') =ᶠ[
      nhds v] fun v' ↦ c * deriv (fun v'' ↦
        ∫ lam in (-1 : ℝ)..1, (cartanVar γ u v'' - lam) ^ M *
          iteratedDeriv (M - 1) (fun t ↦ F lam t / (t - lam) ^ 2) (cartanVar γ u v'')) v' := by
    filter_upwards [hopen_v.eventually_nhds] with v' hv'
    rw [Filter.EventuallyEq.deriv_eq (hv'.mono fun v'' hv'' ↦ hpt u v'' hv''),
      deriv_const_mul_field]
  rw [planarLaplacian_def, planarLaplacian_def, hdu.deriv_eq, hdv.deriv_eq,
    deriv_const_mul_field, deriv_const_mul_field]
  ring

end

end Papers.arxiv_2308_05682
