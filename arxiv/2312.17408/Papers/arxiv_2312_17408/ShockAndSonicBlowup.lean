module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Angelopoulos, "Supersonic flow past
   an airfoil", arXiv:2312.17408, https://arxiv.org/abs/2312.17408. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17408.EnergyAndBootstrap
public import TauCeti.Analysis.ODE.Gronwall

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Interior Grönwall Propagation, Transport Integration, and Asymptotic Limits

Sound upstream analytic estimates used in Sections 5 and 7 of Yannis Angelopoulos,
*Supersonic flow past an airfoil* (`arXiv:2312.17408`,
`supersonic.tex`):

1. **Negative-part functional $[p]_-$ and interior $u$-Grönwall bound** (lines 451, 760–768):
   Definition and properties of `negPart`, and exponential Grönwall propagation
   `interior_gronwall_L_bound` of smallness for $|L\Phi_1| + |L\Phi_2|$ across the interior
   characteristic strip $[U_0, U]$ via `TauCeti.le_mul_exp_of_le_add_mul_integral`.
2. **Transport integration along integral curves of $L = \partial_t$** (lines 768–835):
   General first-order linear asymptotic remainder estimate `taylor_linear_remainder_bound` and
   specialized transport bounds for $\mu(t, u)$ (`transport_mu_asymptotic`) and $q^2(t, u)$
   (`transport_speed_sq_asymptotic`, using the exact $2\delta_2$ leading rate from line 831).
3. **Asymptotic limit preservation as $u \to -\infty$** (line 486, Subsection 6.3 line 690):
   `asymptotic_mach_invariance_at_infinity` showing that a vanishing-at-$-\infty$ uniform time
   deviation preserves $\lim_{u \to -\infty} \Phi_1(t, u) = 0$ and
   $\lim_{u \to -\infty} \Phi_2(t, u) = K$.
4. **Interior $t$-integration bootstrap closure and bilinear remainder** (lines 768–792, 807–809):
   `interior_Phi_L_bootstrap_closure` (integrating $|L\Phi_1| + |L\Phi_2| \le \mathcal{C}'\epsilon$
   to close the $\mathcal{O}(\epsilon)$ and $\mathcal{O}(K)$ bounds on $\Phi_1, \Phi_2$),
   `interior_LBarCheck_Phi_bootstrap_closure` (integrating
   $|L\underline{\check{L}}\Phi_1| + |L\underline{\check{L}}\Phi_2| \le \mathcal{C}_B
   K\delta\epsilon$
   to close the $\mathcal{O}(\delta)$ and improved $\mathcal{O}(\epsilon)$ bounds on
   $\underline{\check{L}}\Phi_1, \underline{\check{L}}\Phi_2$), and
   `interior_quadratic_transport_remainder_bound` for bilinear products
   $\Phi_{\kappa_1}\underline{\check{L}}\Phi_{\kappa_2}$.

`Theorem \ref{thm:main}` (`supersonic.tex`, lines 423–487) itself is refuted in
`Papers/arxiv_2312_17408/MainTheoremRefutation.lean` via an exact $C^3$ Prandtl–Meyer simple-wave
solution of `\eqref{eq:phi}`; see `Papers/arxiv_2312_17408/README.md` (`## Formalization Notes`).

## Main declarations

- `Papers.arxiv_2312_17408.negPart`, `negPart_nonneg`, `negPart_eq_max_neg_zero`,
  `negPart_of_nonneg`, `negPart_of_neg`, `neg_negPart_le`.
- `Papers.arxiv_2312_17408.interior_gronwall_L_bound`, `taylor_linear_remainder_bound`,
  `transport_mu_asymptotic`, `transport_speed_sq_asymptotic`,
  `asymptotic_mach_invariance_at_infinity`.
- `Papers.arxiv_2312_17408.interior_Phi_L_bootstrap_closure`,
  `interior_LBarCheck_Phi_bootstrap_closure`, `interior_quadratic_transport_remainder_bound`.

## Source correspondence

Corresponds to `supersonic.tex` (`arXiv:2312.17408`):
- Section 5 (line 451): `negPart` definition and inequalities.
- Section 7 (lines 756–835): `interior_gronwall_L_bound`, `taylor_linear_remainder_bound`,
  `transport_mu_asymptotic`, `transport_speed_sq_asymptotic`,
  `asymptotic_mach_invariance_at_infinity`, `interior_Phi_L_bootstrap_closure`,
  `interior_LBarCheck_Phi_bootstrap_closure`, `interior_quadratic_transport_remainder_bound`.

## Formalization Notes

- In `supersonic.tex` lines 457, 481, 483, 833, 839, and 840, the leading rate of decrease of
  $\inf_u q^2(t, u)$ is printed as $4 \delta_2$ instead of $2 \delta_2$, even though line 452
  writes $\frac{\min_u q^2(0, u) - q_{cr}^2}{2\delta_2}$ and line 831 writes
  $q^2(t, u) = q^2(0, u) + 2 \int_0^t [\Phi_1 L\Phi_1 + \Phi_2 L\Phi_2]\,dt'$. Moreover,
  `Theorem \ref{thm:main}` itself is irreparably refuted in `MainTheoremRefutation.lean`.
  See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2312_17408

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Negative-Part Functional and Interior $u$-Grönwall Bound -/

section GronwallAndNegPart

/-- Negative part $[p]_- = |p|$ if $p < 0$ and $0$ otherwise (`Theorem \ref{thm:main}`,
line 451). -/
def negPart (p : ℝ) : ℝ :=
  if p < 0 then |p| else 0

theorem negPart_def (p : ℝ) : negPart p = if p < 0 then |p| else 0 := rfl

/-- `negPart p` is always nonnegative. -/
theorem negPart_nonneg (p : ℝ) : 0 ≤ negPart p := by
  dsimp only [negPart]
  split_ifs
  · exact abs_nonneg p
  · exact le_rfl

/-- `negPart p` equals $\max(-p, 0)$. -/
theorem negPart_eq_max_neg_zero (p : ℝ) : negPart p = max (-p) 0 := by
  dsimp only [negPart]
  split_ifs with hp
  · rw [abs_of_neg hp, max_eq_left (by linarith)]
  · push Not at hp
    rw [max_eq_right (by linarith)]

@[simp, grind =]
theorem negPart_of_nonneg {p : ℝ} (hp : 0 ≤ p) : negPart p = 0 := by
  dsimp only [negPart]
  simp [not_lt.mpr hp]

@[simp, grind =]
theorem negPart_of_neg {p : ℝ} (hp : p < 0) : negPart p = -p := by
  dsimp only [negPart]
  simp [hp, abs_of_neg hp]

/-- Lower bound $- [p]_- \le p$ for all $p \in \mathbb{R}$. -/
theorem neg_negPart_le (p : ℝ) : -negPart p ≤ p := by
  rw [negPart_eq_max_neg_zero]
  linarith [le_max_left (-p) 0]

/-- **Interior $u$-Grönwall estimate** (Section 7, lines 760–768): if $S(u) = |L\Phi_1(t, u)| +
|L\Phi_2(t, u)|$ is continuous on $[U_0, U]$ and satisfies the integral Grönwall inequality
$S(u) \le S(U_0) + C_g \int_{U_0}^u S(s)\,ds$ with $C_g \ge 0$ and $S(U_0) \le C_0 \epsilon$,
then throughout $[U_0, U]$ we have
$$S(u) \le C_0 \exp(C_g (U - U_0)) \epsilon.$$ -/
theorem interior_gronwall_L_bound {S : ℝ → ℝ} {U₀ U Cg C₀ ε : ℝ}
    (hS : ContinuousOn S (Icc U₀ U))
    (hCg : 0 ≤ Cg) (hC₀ : 0 ≤ C₀) (hε : 0 ≤ ε)
    (hint : ∀ u ∈ Icc U₀ U, S u ≤ S U₀ + Cg * ∫ s in U₀..u, S s)
    (hU₀ : S U₀ ≤ C₀ * ε) :
    ∀ u ∈ Icc U₀ U, S u ≤ C₀ * Real.exp (Cg * (U - U₀)) * ε := by
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hS hCg hint
  intro u hu
  have hexp_le : Real.exp (Cg * (u - U₀)) ≤ Real.exp (Cg * (U - U₀)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hu.2 U₀) hCg)
  calc S u ≤ S U₀ * Real.exp (Cg * (u - U₀)) := hgr u hu
    _ ≤ (C₀ * ε) * Real.exp (Cg * (U - U₀)) :=
        mul_le_mul hU₀ hexp_le (Real.exp_nonneg _) (mul_nonneg hC₀ hε)
    _ = C₀ * Real.exp (Cg * (U - U₀)) * ε := by ring

end GronwallAndNegPart

/-! ### 2. Transport Integration Along Integral Curves of $L = \partial_t$ -/

section TransportIntegration

/-- **First-order linear transport remainder estimate**: if $f : \mathbb{R} \to \mathbb{R}$ is
differentiable on $[0, T]$ with derivative $f'$ interval-integrable on $[0, T]$ and
$|f'(s) - r_0| \le E$ for all $s \in [0, T]$, then for every $t \in [0, T]$,
$$|f(t) - (f(0) + r_0 t)| \le E t.$$ -/
theorem taylor_linear_remainder_bound {f f' : ℝ → ℝ} {T r₀ E : ℝ}
    (hderiv : ∀ s ∈ Icc 0 T, HasDerivAt f (f' s) s)
    (hint : IntervalIntegrable f' volume 0 T)
    (herr : ∀ s ∈ Icc 0 T, |f' s - r₀| ≤ E) :
    ∀ t ∈ Icc 0 T, |f t - (f 0 + r₀ * t)| ≤ E * t := by
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hftc : ∫ s in (0 : ℝ)..t, f' s = f t - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hderiv s (hsub (by rwa [uIcc_of_le ht0] at hs)))
      (hint.mono_set (by rw [uIcc_of_le ht0, uIcc_of_le (ht0.trans ht.2)]; exact hsub))
  have hconst : ∫ _ in (0 : ℝ)..t, r₀ = r₀ * t := by
    simp [sub_zero, mul_comm]
  have hint_diff : IntervalIntegrable (fun s ↦ f' s - r₀) volume 0 t :=
    (hint.mono_set (by rw [uIcc_of_le ht0, uIcc_of_le (ht0.trans ht.2)]; exact hsub)).sub
      intervalIntegrable_const
  have hint_E : IntervalIntegrable (fun _ : ℝ ↦ E) volume 0 t := intervalIntegrable_const
  have h_id : f t - (f 0 + r₀ * t) = ∫ s in (0 : ℝ)..t, (f' s - r₀) := by
    rw [intervalIntegral.integral_sub
      (hint.mono_set (by rw [uIcc_of_le ht0, uIcc_of_le (ht0.trans ht.2)]; exact hsub))
      intervalIntegrable_const, hftc, hconst]
    ring
  rw [h_id]
  calc |∫ s in (0 : ℝ)..t, (f' s - r₀)|
      ≤ ∫ s in (0 : ℝ)..t, |f' s - r₀| := intervalIntegral.abs_integral_le_integral_abs ht0
    _ ≤ ∫ _ in (0 : ℝ)..t, E :=
        intervalIntegral.integral_mono_on ht0 hint_diff.abs hint_E
          (fun s hs ↦ herr s (hsub hs))
    _ = E * t := by simp [sub_zero, mul_comm]

/-- **Asymptotic transport expansion of $\mu(t, u)$** (`\eqref{l3}`, line 816):
if $\partial_t \mu(s, u) = \omega_1(s, u) + \mu(s, u) \omega_2(s, u)$ and
$|(\omega_1(s, u) + \mu(s, u)\omega_2(s, u)) - \omega_1(0, u)| \le E_\mu$ for all $s \in [0, T]$,
then for all $t \in [0, T]$,
$$|\mu(t, u) - (\mu(0, u) + \omega_1(0, u) t)| \le E_\mu t.$$ -/
theorem transport_mu_asymptotic {μ_t ω₁_t ω₂_t : ℝ → ℝ} {T Eμ : ℝ}
    (hderiv : ∀ s ∈ Icc 0 T, HasDerivAt μ_t (riccatiMuRHS (μ_t s) (ω₁_t s) (ω₂_t s)) s)
    (hint : IntervalIntegrable (fun s ↦ riccatiMuRHS (μ_t s) (ω₁_t s) (ω₂_t s)) volume 0 T)
    (herr : ∀ s ∈ Icc 0 T, |riccatiMuRHS (μ_t s) (ω₁_t s) (ω₂_t s) - ω₁_t 0| ≤ Eμ) :
    ∀ t ∈ Icc 0 T, |μ_t t - (μ_t 0 + ω₁_t 0 * t)| ≤ Eμ * t :=
  taylor_linear_remainder_bound hderiv hint herr

/-- **Asymptotic transport expansion of squared speed $q^2(t, u)$** (Subsubsection 7.1.2,
lines 829–833): if
$\partial_t(q^2)(s, u) = 2(\Phi_1(s, u) L\Phi_1(s, u) + \Phi_2(s, u) L\Phi_2(s, u))$
and $|2(\Phi_1(s, u) L\Phi_1(s, u) + \Phi_2(s, u) L\Phi_2(s, u)) -
2(\Phi_1(0, u) L\Phi_1(0, u) + \Phi_2(0, u) L\Phi_2(0, u))| \le E_q$ for all $s \in [0, T]$,
then for all $t \in [0, T]$,
$$|q^2(t, u) - (q^2(0, u) + 2(\Phi_1(0, u) L\Phi_1(0, u) + \Phi_2(0, u) L\Phi_2(0, u)) t)| \le
E_q t.$$ -/
theorem transport_speed_sq_asymptotic {qSq Φ₁ LΦ₁ Φ₂ LΦ₂ : ℝ → ℝ} {T Eq : ℝ}
    (hderiv : ∀ s ∈ Icc 0 T, HasDerivAt qSq (2 * (Φ₁ s * LΦ₁ s + Φ₂ s * LΦ₂ s)) s)
    (hint : IntervalIntegrable (fun s ↦ 2 * (Φ₁ s * LΦ₁ s + Φ₂ s * LΦ₂ s)) volume 0 T)
    (herr : ∀ s ∈ Icc 0 T,
      |2 * (Φ₁ s * LΦ₁ s + Φ₂ s * LΦ₂ s) - 2 * (Φ₁ 0 * LΦ₁ 0 + Φ₂ 0 * LΦ₂ 0)| ≤ Eq) :
    ∀ t ∈ Icc 0 T,
      |qSq t - (qSq 0 + 2 * (Φ₁ 0 * LΦ₁ 0 + Φ₂ 0 * LΦ₂ 0) * t)| ≤ Eq * t :=
  taylor_linear_remainder_bound hderiv hint herr

end TransportIntegration

/-! ### 3. Asymptotic Limit Preservation as $u \to -\infty$ -/

section AsymptoticInvariance

/-- **Asymptotic Mach invariance at spacelike infinity** (line 486 and Subsection 6.3, line 690):
if $\lim_{u \to -\infty} \Phi_1(0, u) = 0$, $\lim_{u \to -\infty} \Phi_2(0, u) = K$, and
$|\Phi_\kappa(t, u) - \Phi_\kappa(0, u)| \le B(u) t$ with $\lim_{u \to -\infty} B(u) = 0$, then
$$\lim_{u \to -\infty} \Phi_1(t, u) = 0 \qquad \text{and} \qquad
\lim_{u \to -\infty} \Phi_2(t, u) = K.$$ -/
theorem asymptotic_mach_invariance_at_infinity
    {Φ₁ Φ₂ : ℝ → ℝ → ℝ} {B : ℝ → ℝ} {K t : ℝ}
    (hΦ₁₀ : Tendsto (fun u ↦ Φ₁ 0 u) atBot (𝓝 0))
    (hΦ₂₀ : Tendsto (fun u ↦ Φ₂ 0 u) atBot (𝓝 K))
    (hB : Tendsto B atBot (𝓝 0))
    (hdev₁ : ∀ u, |Φ₁ t u - Φ₁ 0 u| ≤ B u * t)
    (hdev₂ : ∀ u, |Φ₂ t u - Φ₂ 0 u| ≤ B u * t) :
    Tendsto (fun u ↦ Φ₁ t u) atBot (𝓝 0) ∧
      Tendsto (fun u ↦ Φ₂ t u) atBot (𝓝 K) := by
  have hBt : Tendsto (fun u ↦ B u * t) atBot (𝓝 0) := by
    simpa using hB.mul_const t
  have hnegBt : Tendsto (fun u ↦ -(B u * t)) atBot (𝓝 0) := by
    simpa using hBt.neg
  have hdiff₁ : Tendsto (fun u ↦ Φ₁ t u - Φ₁ 0 u) atBot (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hnegBt hBt
      (fun u ↦ (abs_le.mp (hdev₁ u)).1)
      (fun u ↦ (abs_le.mp (hdev₁ u)).2)
  have hdiff₂ : Tendsto (fun u ↦ Φ₂ t u - Φ₂ 0 u) atBot (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hnegBt hBt
      (fun u ↦ (abs_le.mp (hdev₂ u)).1)
      (fun u ↦ (abs_le.mp (hdev₂ u)).2)
  have hlim₁ : Tendsto (fun u ↦ Φ₁ t u) atBot (𝓝 0) := by
    have hsum := hΦ₁₀.add hdiff₁
    simpa using hsum
  have hlim₂ : Tendsto (fun u ↦ Φ₂ t u) atBot (𝓝 K) := by
    have hsum := hΦ₂₀.add hdiff₂
    simpa using hsum
  exact ⟨hlim₁, hlim₂⟩

end AsymptoticInvariance

/-! ### 4. Interior $t$-Integration Bootstrap Closure and Bilinear Remainder -/

section InteriorBootstrapClosure

/-- **Interior $t$-integration bootstrap closure for $\Phi_1, \Phi_2$** (Section 7,
lines 768–776, `\eqref{l1}`, `\eqref{eq:aux1}`, `\eqref{eq:aux3}`): integrating
$|L\Phi_1(s, u)| + |L\Phi_2(s, u)| \le \mathcal{C}'\epsilon$ over $s \in [0, t] \subseteq [0, T]$
yields $|\Phi_\kappa(t, u) - \Phi_\kappa(0, u)| \le \mathcal{C}'\epsilon t$ and
$|\Phi_\kappa(t, u)| \le |\Phi_\kappa(0, u)| + \mathcal{C}'\epsilon t$ for $\kappa \in \{1, 2\}$,
closing the interior bounds $|\Phi_1(t, u)| \le (\bar{c}_1 + \mathcal{C}' T)\epsilon$ and
$|\Phi_2(t, u)| \le (d_1 + \mathcal{C}'(\epsilon/K)T) K$ from initial bounds
$|\Phi_1(0, u)| \le \bar{c}_1\epsilon$ and $|\Phi_2(0, u)| \le d_1 K$ ($K > 0$). -/
theorem interior_Phi_L_bootstrap_closure
    {Φ₁ Φ₂ LΦ₁ LΦ₂ : ℝ → ℝ} {T C' ε c₁ d₁ K : ℝ}
    (hderiv₁ : ∀ s ∈ Icc 0 T, HasDerivAt Φ₁ (LΦ₁ s) s)
    (hderiv₂ : ∀ s ∈ Icc 0 T, HasDerivAt Φ₂ (LΦ₂ s) s)
    (hint₁ : IntervalIntegrable LΦ₁ volume 0 T)
    (hint₂ : IntervalIntegrable LΦ₂ volume 0 T)
    (hC' : 0 ≤ C') (hε : 0 ≤ ε)
    (hL : ∀ s ∈ Icc 0 T, |LΦ₁ s| + |LΦ₂ s| ≤ C' * ε) :
    ∀ t ∈ Icc 0 T,
      |Φ₁ t - Φ₁ 0| ≤ C' * ε * t ∧
      |Φ₂ t - Φ₂ 0| ≤ C' * ε * t ∧
      |Φ₁ t| ≤ |Φ₁ 0| + C' * ε * t ∧
      |Φ₂ t| ≤ |Φ₂ 0| + C' * ε * t ∧
      (|Φ₁ 0| ≤ c₁ * ε → |Φ₂ 0| ≤ d₁ * K → 0 < K →
        |Φ₁ t| ≤ (c₁ + C' * T) * ε ∧
        |Φ₂ t| ≤ (d₁ + C' * (ε / K) * T) * K) := by
  have herr₁ : ∀ s ∈ Icc 0 T, |LΦ₁ s - 0| ≤ C' * ε := by
    intro s hs
    rw [sub_zero]
    linarith [hL s hs, abs_nonneg (LΦ₂ s)]
  have herr₂ : ∀ s ∈ Icc 0 T, |LΦ₂ s - 0| ≤ C' * ε := by
    intro s hs
    rw [sub_zero]
    linarith [hL s hs, abs_nonneg (LΦ₁ s)]
  have hb₁ := taylor_linear_remainder_bound hderiv₁ hint₁ herr₁
  have hb₂ := taylor_linear_remainder_bound hderiv₂ hint₂ herr₂
  intro t ht
  have hdiff₁ : |Φ₁ t - Φ₁ 0| ≤ C' * ε * t := by
    have h := hb₁ t ht
    simpa only [zero_mul, add_zero] using h
  have hdiff₂ : |Φ₂ t - Φ₂ 0| ≤ C' * ε * t := by
    have h := hb₂ t ht
    simpa only [zero_mul, add_zero] using h
  have habs₁ : |Φ₁ t| ≤ |Φ₁ 0| + C' * ε * t := by
    linarith [abs_sub_abs_le_abs_sub (Φ₁ t) (Φ₁ 0), hdiff₁]
  have habs₂ : |Φ₂ t| ≤ |Φ₂ 0| + C' * ε * t := by
    linarith [abs_sub_abs_le_abs_sub (Φ₂ t) (Φ₂ 0), hdiff₂]
  refine ⟨hdiff₁, hdiff₂, habs₁, habs₂, ?_⟩
  intro hΦ₁₀ hΦ₂₀ hK
  have hC'ε : 0 ≤ C' * ε := mul_nonneg hC' hε
  have htT : C' * ε * t ≤ C' * ε * T := mul_le_mul_of_nonneg_left ht.2 hC'ε
  have hdiv : ε / K * K = ε := div_mul_cancel₀ ε (ne_of_gt hK)
  refine ⟨?_, ?_⟩
  · calc |Φ₁ t| ≤ |Φ₁ 0| + C' * ε * t := habs₁
      _ ≤ c₁ * ε + C' * ε * T := add_le_add hΦ₁₀ htT
      _ = (c₁ + C' * T) * ε := by ring
  · calc |Φ₂ t| ≤ |Φ₂ 0| + C' * ε * t := habs₂
      _ ≤ d₁ * K + C' * ε * T := add_le_add hΦ₂₀ htT
      _ = d₁ * K + C' * (ε / K * K) * T := by rw [hdiv]
      _ = (d₁ + C' * (ε / K) * T) * K := by ring

/-- **Interior $t$-integration bootstrap closure for $\underline{\check{L}}\Phi_1,
\underline{\check{L}}\Phi_2$** (Section 7, lines 778–792, `\eqref{l2}`, `\eqref{eq:aux2}`):
integrating $|L\underline{\check{L}}\Phi_1(s, u)| + |L\underline{\check{L}}\Phi_2(s, u)| \le
\mathcal{C}_B K\delta\epsilon$ over $s \in [0, t] \subseteq [0, T]$ yields
$|\underline{\check{L}}\Phi_\kappa(t, u) - \underline{\check{L}}\Phi_\kappa(0, u)| \le
\mathcal{C}_B K\delta\epsilon t$ and
$|\underline{\check{L}}\Phi_\kappa(t, u)| \le |\underline{\check{L}}\Phi_\kappa(0, u)| +
\mathcal{C}_B K\delta\epsilon t$, closing both the $\mathcal{O}(\delta)$ bound on $u \le U$
and the improved $\mathcal{O}(\epsilon)$ bound when $\delta = \epsilon$ on $u \le U_c$. -/
theorem interior_LBarCheck_Phi_bootstrap_closure
    {LBΦ₁ LBΦ₂ LLBΦ₁ LLBΦ₂ : ℝ → ℝ} {T C_B K δ ε d₀ d_c : ℝ}
    (hderiv₁ : ∀ s ∈ Icc 0 T, HasDerivAt LBΦ₁ (LLBΦ₁ s) s)
    (hderiv₂ : ∀ s ∈ Icc 0 T, HasDerivAt LBΦ₂ (LLBΦ₂ s) s)
    (hint₁ : IntervalIntegrable LLBΦ₁ volume 0 T)
    (hint₂ : IntervalIntegrable LLBΦ₂ volume 0 T)
    (hCB : 0 ≤ C_B) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hLLB : ∀ s ∈ Icc 0 T, |LLBΦ₁ s| + |LLBΦ₂ s| ≤ C_B * K * δ * ε) :
    ∀ t ∈ Icc 0 T,
      |LBΦ₁ t - LBΦ₁ 0| ≤ C_B * K * δ * ε * t ∧
      |LBΦ₂ t - LBΦ₂ 0| ≤ C_B * K * δ * ε * t ∧
      |LBΦ₁ t| ≤ |LBΦ₁ 0| + C_B * K * δ * ε * t ∧
      |LBΦ₂ t| ≤ |LBΦ₂ 0| + C_B * K * δ * ε * t ∧
      (|LBΦ₁ 0| ≤ d₀ * δ → |LBΦ₂ 0| ≤ d₀ * δ →
        |LBΦ₁ t| ≤ (d₀ + C_B * K * T * ε) * δ ∧
        |LBΦ₂ t| ≤ (d₀ + C_B * K * T * ε) * δ) ∧
      (δ = ε → |LBΦ₁ 0| ≤ d_c * ε → |LBΦ₂ 0| ≤ d_c * ε →
        |LBΦ₁ t| ≤ (d_c + C_B * K * ε * T) * ε ∧
        |LBΦ₂ t| ≤ (d_c + C_B * K * ε * T) * ε) := by
  have herr₁ : ∀ s ∈ Icc 0 T, |LLBΦ₁ s - 0| ≤ C_B * K * δ * ε := by
    intro s hs
    rw [sub_zero]
    linarith [hLLB s hs, abs_nonneg (LLBΦ₂ s)]
  have herr₂ : ∀ s ∈ Icc 0 T, |LLBΦ₂ s - 0| ≤ C_B * K * δ * ε := by
    intro s hs
    rw [sub_zero]
    linarith [hLLB s hs, abs_nonneg (LLBΦ₁ s)]
  have hb₁ := taylor_linear_remainder_bound hderiv₁ hint₁ herr₁
  have hb₂ := taylor_linear_remainder_bound hderiv₂ hint₂ herr₂
  intro t ht
  have hdiff₁ : |LBΦ₁ t - LBΦ₁ 0| ≤ C_B * K * δ * ε * t := by
    have h := hb₁ t ht
    simpa only [zero_mul, add_zero] using h
  have hdiff₂ : |LBΦ₂ t - LBΦ₂ 0| ≤ C_B * K * δ * ε * t := by
    have h := hb₂ t ht
    simpa only [zero_mul, add_zero] using h
  have habs₁ : |LBΦ₁ t| ≤ |LBΦ₁ 0| + C_B * K * δ * ε * t := by
    linarith [abs_sub_abs_le_abs_sub (LBΦ₁ t) (LBΦ₁ 0), hdiff₁]
  have habs₂ : |LBΦ₂ t| ≤ |LBΦ₂ 0| + C_B * K * δ * ε * t := by
    linarith [abs_sub_abs_le_abs_sub (LBΦ₂ t) (LBΦ₂ 0), hdiff₂]
  have hrate : 0 ≤ C_B * K * δ * ε :=
    mul_nonneg (mul_nonneg (mul_nonneg hCB hK) hδ) hε
  have htT : C_B * K * δ * ε * t ≤ C_B * K * δ * ε * T :=
    mul_le_mul_of_nonneg_left ht.2 hrate
  refine ⟨hdiff₁, hdiff₂, habs₁, habs₂, ?_, ?_⟩
  · intro hLB₁₀ hLB₂₀
    refine ⟨?_, ?_⟩
    · calc |LBΦ₁ t| ≤ |LBΦ₁ 0| + C_B * K * δ * ε * t := habs₁
        _ ≤ d₀ * δ + C_B * K * δ * ε * T := add_le_add hLB₁₀ htT
        _ = (d₀ + C_B * K * T * ε) * δ := by ring
    · calc |LBΦ₂ t| ≤ |LBΦ₂ 0| + C_B * K * δ * ε * t := habs₂
        _ ≤ d₀ * δ + C_B * K * δ * ε * T := add_le_add hLB₂₀ htT
        _ = (d₀ + C_B * K * T * ε) * δ := by ring
  · rintro rfl hLB₁₀ hLB₂₀
    refine ⟨?_, ?_⟩
    · calc |LBΦ₁ t| ≤ |LBΦ₁ 0| + C_B * K * δ * δ * t := habs₁
        _ ≤ d_c * δ + C_B * K * δ * δ * T := add_le_add hLB₁₀ htT
        _ = (d_c + C_B * K * δ * T) * δ := by ring
    · calc |LBΦ₂ t| ≤ |LBΦ₂ 0| + C_B * K * δ * δ * t := habs₂
        _ ≤ d_c * δ + C_B * K * δ * δ * T := add_le_add hLB₂₀ htT
        _ = (d_c + C_B * K * δ * T) * δ := by ring

/-- **Bilinear transport remainder estimate** (Subsubsection 7.1.1, lines 807–809):
if $|f(0)| \le M_1$, $|g(0)| \le M_2$, $|f(t) - f(0)| \le E_1$, and $|g(t) - g(0)| \le E_2$,
then
$$|f(t) g(t) - f(0) g(0)| \le M_1 E_2 + E_1 M_2 + E_1 E_2,$$
producing the $\mathcal{O}(K\epsilon) + \mathcal{O}(\delta\epsilon) + \mathcal{O}(\epsilon^2)$
remainder when multiplying $\Phi_{\kappa_1}(t, u)$ by $\underline{\check{L}}\Phi_{\kappa_2}(t, u)$.
-/
theorem interior_quadratic_transport_remainder_bound
    {f g : ℝ → ℝ} {t M₁ M₂ E₁ E₂ : ℝ}
    (hf₀ : |f 0| ≤ M₁) (hg₀ : |g 0| ≤ M₂)
    (hfE : |f t - f 0| ≤ E₁) (hgE : |g t - g 0| ≤ E₂) :
    |f t * g t - f 0 * g 0| ≤ M₁ * E₂ + E₁ * M₂ + E₁ * E₂ := by
  have hdecomp :
      f t * g t - f 0 * g 0 =
        f 0 * (g t - g 0) + (f t - f 0) * g 0 + (f t - f 0) * (g t - g 0) := by
    ring
  have htri :
      |f t * g t - f 0 * g 0| ≤
        |f 0| * |g t - g 0| + |f t - f 0| * |g 0| + |f t - f 0| * |g t - g 0| := by
    rw [hdecomp]
    calc |f 0 * (g t - g 0) + (f t - f 0) * g 0 + (f t - f 0) * (g t - g 0)|
        ≤ |f 0 * (g t - g 0) + (f t - f 0) * g 0| + |(f t - f 0) * (g t - g 0)| :=
          abs_add_le _ _
      _ ≤ |f 0 * (g t - g 0)| + |(f t - f 0) * g 0| + |(f t - f 0) * (g t - g 0)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = |f 0| * |g t - g 0| + |f t - f 0| * |g 0| + |f t - f 0| * |g t - g 0| := by
          rw [abs_mul, abs_mul, abs_mul]
  have h1 : |f 0| * |g t - g 0| ≤ M₁ * E₂ :=
    mul_le_mul hf₀ hgE (abs_nonneg _) (le_trans (abs_nonneg _) hf₀)
  have h2 : |f t - f 0| * |g 0| ≤ E₁ * M₂ :=
    mul_le_mul hfE hg₀ (abs_nonneg _) (le_trans (abs_nonneg _) hfE)
  have h3 : |f t - f 0| * |g t - g 0| ≤ E₁ * E₂ :=
    mul_le_mul hfE hgE (abs_nonneg _) (le_trans (abs_nonneg _) hfE)
  linarith

end InteriorBootstrapClosure

end Papers.arxiv_2312_17408
