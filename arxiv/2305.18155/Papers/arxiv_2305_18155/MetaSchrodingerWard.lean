module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Dynamical
   symmetries in the non-equilibrium dynamics of the directed spherical model", arXiv:2305.18155
   (v2), https://arxiv.org/abs/2305.18155v2, DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18155.MetaConformalWard
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Meta-Schrödinger Two-Point Ward Identities (`arXiv:2305.18155v2`, Sec. 5)

Formalization of the standard and ageing meta-Schrödinger two-point Ward PDEs in Section 5
(`sec:cov-2point`) of Henkel and Stoimenov,
*Dynamical symmetries in the non-equilibrium dynamics of the directed spherical model*
(`arXiv:2305.18155v2`, *Nucl. Phys. B* **997**, 116379 (2023)):
1. Galilean `p`-integration (`eq:pdependence`) and standard 1D Ward solution (`msStdWard_iff`).
2. Rotationally invariant ageing meta-Schrödinger two-point function `msAgeingTwoPtRadial`
   in arbitrary transverse dimension `d_⊥` (`eq:twopointmetaschfinal2`) and full 9-generator
   covariance (`msTwoPtWardRadial_iff_condX1`, `msTwoPtWardRadial_covariant`).
3. Refutation `msDynmetasch_counterexample` of the printed `+3/2` sign in `eq:dynmetasch`.

All declarations live strictly in `namespace Papers.arxiv_2305_18155`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Set Complex
open scoped Topology

section MetaSchrodingerWard

/-- Printed (erroneous $+3/2$) meta-Schrödinger dynamical scaling operator (`eq:dynmetasch`). -/
def msErroneousDynOp (par_a par_b : OpParams) (f : ℝ × ℝ × ℝ → ℂ) (τ q p : ℝ) : ℂ :=
  (τ : ℂ) * dt3 f τ q p - (q : ℂ) * dq3 f τ q p - ((p : ℂ) / 2) * dp3 f τ q p +
    (par_a.delta + par_b.delta + (3 / 2 : ℂ)) * f (τ, q, p)
theorem msErroneousDynOp_def (par_a par_b : OpParams) (f : ℝ × ℝ × ℝ → ℂ) (τ q p : ℝ) :
    msErroneousDynOp par_a par_b f τ q p = (τ : ℂ) * dt3 f τ q p - (q : ℂ) * dq3 f τ q p -
      ((p : ℂ) / 2) * dp3 f τ q p + (par_a.delta + par_b.delta + (3 / 2 : ℂ)) * f (τ, q, p) := by
  rfl

/-- Repaired ($-3/2$) meta-Schrödinger dynamical scaling operator (`eq:dynmetasch`). -/
def msRepairedDynOp (par_a par_b : OpParams) (f : ℝ × ℝ × ℝ → ℂ) (τ q p : ℝ) : ℂ :=
  (τ : ℂ) * dt3 f τ q p - (q : ℂ) * dq3 f τ q p - ((p : ℂ) / 2) * dp3 f τ q p +
    (par_a.delta + par_b.delta - (3 / 2 : ℂ)) * f (τ, q, p)
theorem msRepairedDynOp_def (par_a par_b : OpParams) (f : ℝ × ℝ × ℝ → ℂ) (τ q p : ℝ) :
    msRepairedDynOp par_a par_b f τ q p = (τ : ℂ) * dt3 f τ q p - (q : ℂ) * dq3 f τ q p -
      ((p : ℂ) / 2) * dp3 f τ q p + (par_a.delta + par_b.delta - (3 / 2 : ℂ)) * f (τ, q, p) := by
  rfl

/-- Standard meta-Schrödinger $Y_0^{(\|)}$ Ward operator (`eq:covschy0`). -/
def msStdY0Op (β : ℂ) (par_a par_b : OpParams) (f : ℝ × ℝ × ℝ → ℂ) (τ q p : ℝ) : ℂ :=
  I * (τ : ℂ) * (q : ℂ) * f (τ, q, p) - β * (q : ℂ) * dq3 f τ q p +
    (par_a.gamma + par_b.gamma - β) * f (τ, q, p)
theorem msStdY0Op_def (β : ℂ) (par_a par_b : OpParams) (f : ℝ × ℝ × ℝ → ℂ) (τ q p : ℝ) :
    msStdY0Op β par_a par_b f τ q p = Complex.I * (τ : ℂ) * (q : ℂ) * f (τ, q, p) -
      β * (q : ℂ) * dq3 f τ q p + (par_a.gamma + par_b.gamma - β) * f (τ, q, p) := by rfl

/-- Meta-Schrödinger Galilean Ward operator $Y_{1/2}^{(\perp)}$ (`eq:galcovariance`). -/
def msGalOp (mass : ℂ) (f : ℝ × ℝ × ℝ → ℂ) (τ q p : ℝ) : ℂ :=
  (τ : ℂ) * (p : ℂ) * f (τ, q, p) + mass * dp3 f τ q p
theorem msGalOp_def (mass : ℂ) (f : ℝ × ℝ × ℝ → ℂ) (τ q p : ℝ) :
    msGalOp mass f τ q p = (τ : ℂ) * (p : ℂ) * f (τ, q, p) + mass * dp3 f τ q p := by rfl

/-- Standard ($\xi_a = \xi_b = 0$) meta-Schrödinger Ward reduction on $f(t_a - t_b, q, p)$. -/
theorem msTwoPtWard_std_reduction (β mass : ℂ) (par_a par_b : OpParams)
    (hξa : par_a.xi = 0) (hξb : par_b.xi = 0) (f : ℝ × ℝ × ℝ → ℂ) (t_a t_b q p : ℝ)
    (hτ : DifferentiableAt ℝ (fun s => f (s, q, p)) (t_a - t_b)) :
    msTwoPtWard β mass par_a par_b .xm1 (fun (a, b, r, s) => f (a - b, r, s)) t_a t_b q p = 0 ∧
    msTwoPtWard β mass par_a par_b .ym1 (fun (a, b, r, s) => f (a - b, r, s)) t_a t_b q p = 0 ∧
    msTwoPtWard β mass par_a par_b .ypm (fun (a, b, r, s) => f (a - b, r, s)) t_a t_b q p = 0 ∧
    msTwoPtWard β mass par_a par_b .m0 (fun (a, b, r, s) => f (a - b, r, s)) t_a t_b q p = 0 ∧
    msTwoPtWard β mass par_a par_b .x0 (fun (a, b, r, s) => f (a - b, r, s)) t_a t_b q p =
      -msRepairedDynOp par_a par_b f (t_a - t_b) q p ∧
    msTwoPtWard β mass par_a par_b .y0 (fun (a, b, r, s) => f (a - b, r, s)) t_a t_b q p =
      -msStdY0Op β par_a par_b f (t_a - t_b) q p ∧
    msTwoPtWard β mass par_a par_b .ypp (fun (a, b, r, s) => f (a - b, r, s)) t_a t_b q p =
      -Complex.I * msGalOp mass f (t_a - t_b) q p := by
  rw [show (fun (a, b, r, s) => f (a - b, r, s)) = fun x : ℝ × ℝ × ℝ × ℝ =>
    f (x.1 - x.2.1, x.2.2.1, x.2.2.2) from funext fun ⟨_, _, _, _⟩ => rfl]
  simp only [msTwoPtWard_def, msRepairedDynOp_def, msStdY0Op_def, msGalOp_def, hξa, hξb, dt4A_def,
    dt4B_def, dt3_def, dq4A_def, dq3_def, dp4A_def, dp3_def, zero_div, zero_mul, add_zero,
    (hasDerivAt_sub_comp hτ.hasDerivAt).deriv, (hasDerivAt_const_sub_comp hτ.hasDerivAt).deriv]
  exact ⟨by ring, trivial, trivial, trivial, by push_cast; ring, by push_cast; ring,
    by push_cast; ring⟩

/-- Galilean integration (`eq:pdependence`): for $\mathcal{M}_a \ne 0$, `msGalOp = 0` iff
$f(\tau, q, p) = f(\tau, q, 0) \exp(-p^2 \tau / (2 \mathcal{M}_a))$. -/
theorem msGalilean_p_iff {mass : ℂ} (hmass : mass ≠ 0) (f : ℝ × ℝ × ℝ → ℂ) (τ q : ℝ)
    (hp : ∀ p : ℝ, DifferentiableAt ℝ (fun r => f (τ, q, r)) p) :
    (∀ p : ℝ, msGalOp mass f τ q p = 0) ↔
      ∀ p : ℝ, f (τ, q, p) = f (τ, q, 0) * Complex.exp (-(p : ℂ) ^ 2 * (τ : ℂ) / (2 * mass)) := by
  have hexp : ∀ (c : ℂ) (p : ℝ), HasDerivAt (fun r : ℝ => exp ((r : ℂ) ^ 2 * c))
      ((2 * (p : ℂ) * c) * exp ((p : ℂ) ^ 2 * c)) p := fun c p =>
    (((by simpa using (hasDerivAt_id' p).ofReal_comp :
      HasDerivAt (fun r : ℝ => (r : ℂ)) 1 p).pow 2).mul_const c).cexp.congr_deriv (by simp; ring)
  constructor
  · intro hgal; let W : ℝ → ℂ := fun p => f (τ, q, p) * exp ((p : ℂ) ^ 2 * ((τ : ℂ) / (2 * mass)))
    have hc : ∀ p, W p = W 0 := fun p => isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
      (fun r _ => ((hp r).mul (hexp _ r).differentiableAt).differentiableWithinAt) (fun r _ => by
        have hdp : dp3 f τ q r = -((τ : ℂ) * (r : ℂ) / mass) * f (τ, q, r) :=
          mul_left_cancel₀ hmass <| by
            have hG := hgal r; rw [msGalOp_def] at hG
            rw [show mass * dp3 f τ q r = -(τ : ℂ) * (r : ℂ) * f (τ, q, r) by
              linear_combination hG]; field_simp [hmass]
        have hW := (hp r).hasDerivAt.fun_mul (hexp ((τ : ℂ) / (2 * mass)) r)
        simp only [Pi.zero_apply] at hW ⊢; rw [← dp3_def] at hW
        exact hW.deriv.trans (by rw [hdp]; field_simp [hmass]; ring)) (mem_univ p) (mem_univ 0)
    intro p; have hp0 : f (τ, q, p) * exp ((p : ℂ) ^ 2 * ((τ : ℂ) / (2 * mass))) = f (τ, q, 0) :=
      by simpa [W] using hc p
    rw [← hp0, mul_assoc, ← exp_add, show (p : ℂ) ^ 2 * ((τ : ℂ) / (2 * mass)) +
      -(p : ℂ) ^ 2 * (τ : ℂ) / (2 * mass) = 0 by ring, exp_zero, mul_one]
  · intro hf p; have hev : (fun r => f (τ, q, r)) =ᶠ[𝓝 p]
        fun r => f (τ, q, 0) * exp ((r : ℂ) ^ 2 * (-(τ : ℂ) / (2 * mass))) :=
      Filter.Eventually.of_forall fun r => (hf r).trans (by ring_nf)
    rw [msGalOp_def, dp3_def, hev.deriv_eq,
      ((hexp (-(τ : ℂ) / (2 * mass)) p).const_mul (f (τ, q, 0))).deriv, hf p,
      show -(p : ℂ) ^ 2 * (τ : ℂ) / (2 * mass) = (p : ℂ) ^ 2 * (-(τ : ℂ) / (2 * mass)) by ring]
    field_simp [hmass]; ring

/-- Intermediate standard meta-Schrödinger reduced two-point function. -/
def msStdTwoPtMedium (F₀ β mass : ℂ) (par_a par_b : OpParams) (τ q p : ℝ) : ℂ :=
  F₀ * (τ : ℂ) ^ (-par_a.delta - par_b.delta + (par_a.gamma + par_b.gamma) / β + (1 / 2 : ℂ)) *
    (q : ℂ) ^ ((par_a.gamma + par_b.gamma) / β - 1) *
    exp (I * (τ : ℂ) * (q : ℂ) / β - (p : ℂ) ^ 2 * (τ : ℂ) / (2 * mass))
theorem msStdTwoPtMedium_def (F₀ β mass : ℂ) (par_a par_b : OpParams) (τ q p : ℝ) :
    msStdTwoPtMedium F₀ β mass par_a par_b τ q p = F₀ * (τ : ℂ) ^ (-par_a.delta - par_b.delta +
      (par_a.gamma + par_b.gamma) / β + (1 / 2 : ℂ)) *
      (q : ℂ) ^ ((par_a.gamma + par_b.gamma) / β - 1) * Complex.exp
        (Complex.I * (τ : ℂ) * (q : ℂ) / β - (p : ℂ) ^ 2 * (τ : ℂ) / (2 * mass)) := by rfl

private lemma msStdTwoPtMedium_eq_genKernel (F₀ β mass : ℂ) (par_a par_b : OpParams) (τ q p : ℝ) :
    msStdTwoPtMedium F₀ β mass par_a par_b τ q p = twoPtPowerExpKernel F₀ 0 0
      (-par_a.delta - par_b.delta + (par_a.gamma + par_b.gamma) / β + (1 / 2 : ℂ))
      ((par_a.gamma + par_b.gamma) / β - 1) (I / β) (-1 / (2 * mass)) τ 0 q (p ^ 2) := by
  rw [msStdTwoPtMedium_def, twoPtPowerExpKernel_def]
  simp only [cpow_zero, mul_one, sub_zero, ofReal_pow]; ring_nf

/-- Forward and converse uniqueness for standard meta-Schrödinger
`(X_0, Y_0^{(‖)}, Y_{1/2}^{(⊥)})`. -/
theorem msStdWard_iff {β mass : ℂ} (hβ : β ≠ 0) (hmass : mass ≠ 0) (par_a par_b : OpParams)
    (f : ℝ × ℝ × ℝ → ℂ)
    (hτ : ∀ τ > 0, ∀ q > 0, ∀ p : ℝ, DifferentiableAt ℝ (fun s => f (s, q, p)) τ)
    (hq : ∀ τ > 0, ∀ q > 0, ∀ p : ℝ, DifferentiableAt ℝ (fun r => f (τ, r, p)) q)
    (hp : ∀ τ > 0, ∀ q > 0, ∀ p : ℝ, DifferentiableAt ℝ (fun r => f (τ, q, r)) p) :
    (∀ τ > 0, ∀ q > 0, ∀ p : ℝ, msRepairedDynOp par_a par_b f τ q p = 0 ∧
        msStdY0Op β par_a par_b f τ q p = 0 ∧ msGalOp mass f τ q p = 0) ↔
      ∃ F₀ : ℂ, ∀ τ > 0, ∀ q > 0, ∀ p : ℝ,
        f (τ, q, p) = msStdTwoPtMedium F₀ β mass par_a par_b τ q p := by
  let par_a' : OpParams := ⟨par_a.delta - (1 / 2 : ℂ), par_a.gamma, 0⟩
  constructor
  · intro hpde; let g : ℝ × ℝ → ℂ := fun (τ, q) => f (τ, q, 0)
    have hg_pde : ∀ τ > 0, ∀ q > 0, mcStdDynOp par_a' par_b g τ q = 0 ∧
        mcStdY0Op β par_a' par_b g τ q = 0 := fun τ hτp q hqp => by
      obtain ⟨hx0, hy0, _⟩ := hpde τ hτp q hqp 0
      rw [msRepairedDynOp_def] at hx0; rw [msStdY0Op_def] at hy0
      rw [mcStdDynOp_def, mcStdY0Op_def, dt2_def, dq2_def]
      simp only [ofReal_zero, zero_div, zero_mul, sub_zero] at hx0
      exact ⟨by rw [← dt3_def, ← dq3_def]; dsimp [par_a', g]; linear_combination hx0,
        by rw [← dq3_def]; dsimp [par_a', g]; linear_combination hy0⟩
    obtain ⟨F₀, hF₀⟩ := (mcStdWardX0Y0_iff hβ par_a' par_b g (fun τ hτp q hqp => hτ τ hτp q hqp 0)
      (fun τ hτp q hqp => hq τ hτp q hqp 0)).mp hg_pde
    refine ⟨F₀, fun τ hτp q hqp p => ?_⟩
    have hgal := (msGalilean_p_iff hmass f τ q (hp τ hτp q hqp)).mp
      (fun r => (hpde τ hτp q hqp r).2.2) p
    have hg0 := hF₀ τ hτp q hqp; dsimp [g] at hg0; rw [hg0, mcStdTwoPtMedium_def] at hgal
    rw [hgal, msStdTwoPtMedium_def, mul_assoc, ← exp_add]; dsimp [par_a']; ring_nf
  · rintro ⟨F₀, hf⟩ τ hτp q hqp p
    set c := -par_a.delta - par_b.delta + (par_a.gamma + par_b.gamma) / β + (1 / 2 : ℂ)
    set d := (par_a.gamma + par_b.gamma) / β - 1; set α := I / β; set κ := -1 / (2 * mass)
    have hgk : ∀ a r s, 0 < a → 0 < r →
        f (a, r, s) = twoPtPowerExpKernel F₀ 0 0 c d α κ a 0 r (s ^ 2) :=
      fun a r s ha hr =>
        (hf a ha r hr s).trans (msStdTwoPtMedium_eq_genKernel F₀ β mass par_a par_b a r s)
    rw [msRepairedDynOp_def, msStdY0Op_def, msGalOp_def,
      show dt3 f τ q p = (c / (τ : ℂ) + α * (q : ℂ) + κ * ((p ^ 2 : ℝ) : ℂ)) *
          twoPtPowerExpKernel F₀ 0 0 c d α κ τ 0 q (p ^ 2) from by
        rw [dt3_def]; exact twoPtPowerExpKernel_deriv_tA0 hτp fun s hs => hgk s q p hs hqp,
      show dq3 f τ q p = (d / (q : ℂ) + α * (τ : ℂ)) *
          twoPtPowerExpKernel F₀ 0 0 c d α κ τ 0 q (p ^ 2) from by
        rw [dq3_def]; exact twoPtPowerExpKernel_deriv_q0 hqp fun r hr => hgk τ r p hτp hr,
      show dp3 f τ q p = (2 * κ * (τ : ℂ) * (p : ℂ)) *
          twoPtPowerExpKernel F₀ 0 0 c d α κ τ 0 q (p ^ 2) from by
        rw [dp3_def, Filter.EventuallyEq.deriv_eq (Filter.Eventually.of_forall fun r =>
            hgk τ q r hτp hqp),
          (hasDerivAt_sq_comp
            (twoPtPowerExpKernel_hasDerivAt_s F₀ 0 0 c d α κ τ 0 q (p ^ 2))).deriv,
          real_smul]
        push_cast; ring, hgk τ q p hτp hqp]
    generalize twoPtPowerExpKernel F₀ 0 0 c d α κ τ 0 q (p ^ 2) = K
    refine ⟨?_, ?_, ?_⟩ <;> [dsimp [c, d, α, κ]; dsimp [d, α]; dsimp [κ]] <;>
      [push_cast; skip; skip] <;>
      field_simp [hβ, hmass, ofReal_ne_zero.mpr hτp.ne', ofReal_ne_zero.mpr hqp.ne'] <;> ring

/-- Rotationally invariant ageing meta-Schrödinger two-point function (`eq:twopointmetaschfinal2`)
in arbitrary transverse dimension $d_\perp$, evaluated at $p_\perp^2 = \mathtt{pSq}$. -/
def msAgeingTwoPtRadial (F₀ dPerp β mass : ℂ) (par_a par_b : OpParams)
    (t_a t_b q pSq : ℝ) : ℂ :=
  F₀ * (t_a : ℂ) ^ par_a.xi * (t_b : ℂ) ^ par_b.xi * ((t_a - t_b : ℝ) : ℂ) ^
      (-par_a.delta - par_b.delta + (par_a.gamma + par_b.gamma) / β + dPerp / 2) *
    (q : ℂ) ^ ((par_a.gamma + par_b.gamma) / β - 1) * exp (I * ((t_a - t_b : ℝ) : ℂ) *
      (q : ℂ) / β - (pSq : ℂ) * ((t_a - t_b : ℝ) : ℂ) / (2 * mass))
theorem msAgeingTwoPtRadial_def (F₀ dPerp β mass : ℂ) (par_a par_b : OpParams)
    (t_a t_b q pSq : ℝ) :
    msAgeingTwoPtRadial F₀ dPerp β mass par_a par_b t_a t_b q pSq =
      F₀ * (t_a : ℂ) ^ par_a.xi * (t_b : ℂ) ^ par_b.xi * ((t_a - t_b : ℝ) : ℂ) ^
          (-par_a.delta - par_b.delta + (par_a.gamma + par_b.gamma) / β + dPerp / 2) *
        (q : ℂ) ^ ((par_a.gamma + par_b.gamma) / β - 1) * Complex.exp
          (Complex.I * ((t_a - t_b : ℝ) : ℂ) * (q : ℂ) / β -
            (pSq : ℂ) * ((t_a - t_b : ℝ) : ℂ) / (2 * mass)) := by rfl

/-- 1D transverse ageing meta-Schrödinger two-point function (`d_⊥ = 1`, `pSq = p^2`). -/
def msTwoPtMedium (F₀ β mass : ℂ) (par_a par_b : OpParams) (t_a t_b q p : ℝ) : ℂ :=
  msAgeingTwoPtRadial F₀ 1 β mass par_a par_b t_a t_b q (p ^ 2)
theorem msTwoPtMedium_def (F₀ β mass : ℂ) (par_a par_b : OpParams) (t_a t_b q p : ℝ) :
    msTwoPtMedium F₀ β mass par_a par_b t_a t_b q p =
      msAgeingTwoPtRadial F₀ 1 β mass par_a par_b t_a t_b q (p ^ 2) := by rfl

private lemma msAgeingTwoPtRadial_eq_genKernel (F₀ dPerp β mass : ℂ) (par_a par_b : OpParams)
    (t_a t_b q pSq : ℝ) :
    msAgeingTwoPtRadial F₀ dPerp β mass par_a par_b t_a t_b q pSq =
      twoPtPowerExpKernel F₀ par_a.xi par_b.xi
        (-par_a.delta - par_b.delta + (par_a.gamma + par_b.gamma) / β + dPerp / 2)
        ((par_a.gamma + par_b.gamma) / β - 1) (I / β) (-1 / (2 * mass)) t_a t_b q pSq := by
  rw [msAgeingTwoPtRadial_def, twoPtPowerExpKernel_def]; ring_nf

/-- Exact 9-generator meta-Schrödinger Ward residuals of `msAgeingTwoPtRadial`. -/
theorem msTwoPtWardRadial_ageingMedium (F₀ dPerp : ℂ) {β mass : ℂ} (hβ : β ≠ 0) (hmass : mass ≠ 0)
    (par_a par_b : OpParams) (tag : MSGenTag) {t_a t_b q : ℝ} (htb : 0 < t_b) (hτ : t_b < t_a)
    (hq : 0 < q) (pSq : ℝ) :
    msTwoPtWardRadial dPerp β mass par_a par_b tag
        (fun (a, b, r, s) => msAgeingTwoPtRadial F₀ dPerp β mass par_a par_b a b r s)
        t_a t_b q pSq =
      match tag with
      | .x1 => (-(par_a.delta - par_b.delta - (par_a.gamma - par_b.gamma) / β) *
            ((t_a - t_b : ℝ) : ℂ) + Complex.I * (par_a.gamma + par_b.gamma - β) *
            (par_b.gamma - par_a.gamma) / (β * (q : ℂ))) *
          msAgeingTwoPtRadial F₀ dPerp β mass par_a par_b t_a t_b q pSq
      | .y1 => (Complex.I * (par_a.gamma + par_b.gamma - β) * (par_b.gamma - par_a.gamma) /
            (q : ℂ)) * msAgeingTwoPtRadial F₀ dPerp β mass par_a par_b t_a t_b q pSq
      | _ => 0 := by
  have hI3 : I ^ 3 = -I := by linear_combination I * I_sq
  set c := -par_a.delta - par_b.delta + (par_a.gamma + par_b.gamma) / β + dPerp / 2
  set d := (par_a.gamma + par_b.gamma) / β - 1; set α := I / β; set κ := -1 / (2 * mass)
  obtain ⟨hdt_a, hdt_b, hdq, hdq2, hdp, hdp2⟩ :=
    twoPtPowerExpKernel_deriv4 F₀ par_a.xi par_b.xi c d α κ htb hτ hq pSq
  rw [show (fun (a, b, r, s) => msAgeingTwoPtRadial F₀ dPerp β mass par_a par_b a b r s) =
      fun x : ℝ × ℝ × ℝ × ℝ =>
        twoPtPowerExpKernel F₀ par_a.xi par_b.xi c d α κ x.1 x.2.1 x.2.2.1 x.2.2.2
      from funext fun ⟨_, _, _, _⟩ => msAgeingTwoPtRadial_eq_genKernel ..,
    msAgeingTwoPtRadial_eq_genKernel]
  cases tag <;> simp only [msTwoPtWardRadial_def, hdt_a, hdt_b, hdq, hdq2, hdp, hdp2]
  all_goals
    generalize twoPtPowerExpKernel F₀ par_a.xi par_b.xi c d α κ t_a t_b q pSq = K
    dsimp only [c, d, α, κ]; push_cast
    field_simp [hβ, hmass, ofReal_ne_zero.mpr (htb.trans hτ).ne', ofReal_ne_zero.mpr htb.ne',
      (by exact_mod_cast (sub_pos.mpr hτ).ne' : (t_a : ℂ) - (t_b : ℂ) ≠ 0),
      ofReal_ne_zero.mpr hq.ne']; ring_nf
  all_goals simp only [I_sq, hI3]; ring

/-- Exact 1D 9-generator meta-Schrödinger Ward residuals of `msTwoPtMedium`. -/
theorem msTwoPtWard_ageingMedium (F₀ : ℂ) {β mass : ℂ} (hβ : β ≠ 0) (hmass : mass ≠ 0)
    (par_a par_b : OpParams) (tag : MSGenTag) {t_a t_b q : ℝ} (htb : 0 < t_b) (hτ : t_b < t_a)
    (hq : 0 < q) (p : ℝ) :
    msTwoPtWard β mass par_a par_b tag
        (fun (a, b, r, x) => msTwoPtMedium F₀ β mass par_a par_b a b r x) t_a t_b q p =
      match tag with
      | .x1 => (-(par_a.delta - par_b.delta - (par_a.gamma - par_b.gamma) / β) *
            ((t_a - t_b : ℝ) : ℂ) + Complex.I * (par_a.gamma + par_b.gamma - β) *
            (par_b.gamma - par_a.gamma) / (β * (q : ℂ))) *
          msTwoPtMedium F₀ β mass par_a par_b t_a t_b q p
      | .y1 => (Complex.I * (par_a.gamma + par_b.gamma - β) * (par_b.gamma - par_a.gamma) /
            (q : ℂ)) * msTwoPtMedium F₀ β mass par_a par_b t_a t_b q p
      | _ => 0 := by
  set c := -par_a.delta - par_b.delta + (par_a.gamma + par_b.gamma) / β + (1 : ℂ) / 2
  set d := (par_a.gamma + par_b.gamma) / β - 1; set α := I / β; set κ := -1 / (2 * mass)
  let g : ℝ × ℝ × ℝ × ℝ → ℂ := fun (a, b, r, s) =>
    msAgeingTwoPtRadial F₀ 1 β mass par_a par_b a b r s
  have hgk : ∀ s, g (t_a, t_b, q, s) =
      twoPtPowerExpKernel F₀ par_a.xi par_b.xi c d α κ t_a t_b q s :=
    fun s => msAgeingTwoPtRadial_eq_genKernel F₀ 1 β mass par_a par_b t_a t_b q s
  have hp1 : ∀ r : ℝ, DifferentiableAt ℝ (fun s => g (t_a, t_b, q, s)) r := fun r => by
    simpa [hgk] using
      (twoPtPowerExpKernel_hasDerivAt_s F₀ par_a.xi par_b.xi c d α κ t_a t_b q r).differentiableAt
  have hp2 : DifferentiableAt ℝ (fun s => dp4A g t_a t_b q s) (p ^ 2) := by
    rw [show (fun s => dp4A g t_a t_b q s) = fun s => κ * ((t_a - t_b : ℝ) : ℂ) *
      twoPtPowerExpKernel F₀ par_a.xi par_b.xi c d α κ t_a t_b q s from funext fun s => by
        rw [dp4A_def]; simp_rw [hgk]
        exact (twoPtPowerExpKernel_hasDerivAt_s F₀ par_a.xi par_b.xi c d α κ t_a t_b q s).deriv]
    exact ((twoPtPowerExpKernel_hasDerivAt_s F₀ par_a.xi par_b.xi c d α κ t_a t_b q
      (p ^ 2)).const_mul _).differentiableAt
  change msTwoPtWard β mass par_a par_b tag (fun (a, b, r, x) => g (a, b, r, x ^ 2))
      t_a t_b q p = _
  rw [msTwoPtWard_eq_radial β mass par_a par_b tag g hp1 hp2,
    msTwoPtWardRadial_ageingMedium F₀ 1 hβ hmass par_a par_b tag htb hτ hq (p ^ 2)]
  cases tag <;> simp [msTwoPtMedium_def]

/-- Necessary and sufficient condition `mcCondX1` for full 9-generator covariance of
`msAgeingTwoPtRadial` ($F_0 \ne 0, \beta \ne 0, \mathcal{M}_a \ne 0$). -/
theorem msTwoPtWardRadial_iff_condX1 {F₀ β mass : ℂ} (hF : F₀ ≠ 0) (hβ : β ≠ 0)
    (hmass : mass ≠ 0) (dPerp : ℂ) (par_a par_b : OpParams) :
    (∀ tag : MSGenTag, ∀ t_a t_b q pSq : ℝ, 0 < t_b → t_b < t_a → 0 < q →
      msTwoPtWardRadial dPerp β mass par_a par_b tag
        (fun (a, b, r, s) => msAgeingTwoPtRadial F₀ dPerp β mass par_a par_b a b r s)
        t_a t_b q pSq = 0) ↔ mcCondX1 β par_a par_b :=
  ⟨fun hw => mcCondX1_of_x1_y1 β (msAgeingTwoPtRadial F₀ dPerp β mass par_a par_b 2 1 1 0)
      (by rw [msAgeingTwoPtRadial_eq_genKernel]
          exact twoPtPowerExpKernel_ne_zero hF one_pos one_lt_two one_pos)
      par_a par_b
      (by simpa [msTwoPtWardRadial_ageingMedium F₀ dPerp hβ hmass par_a par_b .x1
            one_pos one_lt_two one_pos 0] using hw .x1 2 1 1 0 one_pos one_lt_two one_pos)
      (by simpa [msTwoPtWardRadial_ageingMedium F₀ dPerp hβ hmass par_a par_b .y1
            one_pos one_lt_two one_pos 0] using hw .y1 2 1 1 0 one_pos one_lt_two one_pos),
    fun h tag _ _ _ _ htb hτ hq => by
      obtain ⟨hδ, hγ⟩ := (mcCondX1_def β par_a par_b).mp h
      rw [msTwoPtWardRadial_ageingMedium F₀ dPerp hβ hmass par_a par_b tag htb hτ hq]
      cases tag <;> simp [hδ, mul_assoc, hγ]⟩

/-- Necessary and sufficient condition `mcCondX1` for full 9-generator covariance of
`msTwoPtMedium` ($F_0 \ne 0, \beta \ne 0, \mathcal{M}_a \ne 0$). -/
theorem msTwoPtWard_iff_condX1 {F₀ β mass : ℂ} (hF : F₀ ≠ 0) (hβ : β ≠ 0)
    (hmass : mass ≠ 0) (par_a par_b : OpParams) :
    (∀ tag : MSGenTag, ∀ t_a t_b q p : ℝ, 0 < t_b → t_b < t_a → 0 < q →
      msTwoPtWard β mass par_a par_b tag
        (fun (a, b, r, x) => msTwoPtMedium F₀ β mass par_a par_b a b r x) t_a t_b q p = 0) ↔
      mcCondX1 β par_a par_b :=
  ⟨fun hw => mcCondX1_of_x1_y1 β (msTwoPtMedium F₀ β mass par_a par_b 2 1 1 0)
      (by rw [msTwoPtMedium_def, msAgeingTwoPtRadial_eq_genKernel]
          exact twoPtPowerExpKernel_ne_zero hF one_pos one_lt_two one_pos) par_a par_b
      (by simpa [msTwoPtWard_ageingMedium F₀ hβ hmass par_a par_b .x1
            one_pos one_lt_two one_pos 0] using hw .x1 2 1 1 0 one_pos one_lt_two one_pos)
      (by simpa [msTwoPtWard_ageingMedium F₀ hβ hmass par_a par_b .y1
            one_pos one_lt_two one_pos 0] using hw .y1 2 1 1 0 one_pos one_lt_two one_pos),
    fun h tag _ _ _ _ htb hτ hq => by
      obtain ⟨hδ, hγ⟩ := (mcCondX1_def β par_a par_b).mp h
      rw [msTwoPtWard_ageingMedium F₀ hβ hmass par_a par_b tag htb hτ hq]
      cases tag <;> simp [hδ, mul_assoc, hγ]⟩

/-- Full 9-generator covariance of `msAgeingTwoPtRadial` (`eq:twopointmetaschfinal2`) for
$\delta_a = \delta_b, \gamma_a = \gamma_b$. -/
theorem msTwoPtWardRadial_covariant (F₀ dPerp : ℂ) {β mass : ℂ} (hβ : β ≠ 0) (hmass : mass ≠ 0)
    (par_a par_b : OpParams) (hδ : par_a.delta = par_b.delta) (hγ : par_a.gamma = par_b.gamma)
    (tag : MSGenTag) {t_a t_b q : ℝ} (htb : 0 < t_b) (hτ : t_b < t_a) (hq : 0 < q) (pSq : ℝ) :
    msTwoPtWardRadial dPerp β mass par_a par_b tag
      (fun (a, b, r, s) => msAgeingTwoPtRadial F₀ dPerp β mass par_a par_b a b r s)
      t_a t_b q pSq = 0 := by
  rw [msTwoPtWardRadial_ageingMedium F₀ dPerp hβ hmass par_a par_b tag htb hτ hq pSq]
  cases tag <;> simp [hδ, hγ]

/-- 9-generator covariance of `msTwoPtMedium` for $\delta_a = \delta_b, \gamma_a = \gamma_b$. -/
theorem msTwoPtWard_covariant (F₀ : ℂ) {β mass : ℂ} (hβ : β ≠ 0) (hmass : mass ≠ 0)
    (par_a par_b : OpParams) (hδ : par_a.delta = par_b.delta) (hγ : par_a.gamma = par_b.gamma)
    (tag : MSGenTag) {t_a t_b q : ℝ} (htb : 0 < t_b) (hτ : t_b < t_a) (hq : 0 < q) (p : ℝ) :
    msTwoPtWard β mass par_a par_b tag
      (fun (a, b, r, x) => msTwoPtMedium F₀ β mass par_a par_b a b r x) t_a t_b q p = 0 := by
  rw [msTwoPtWard_ageingMedium F₀ hβ hmass par_a par_b tag htb hτ hq p]
  cases tag <;> simp [hδ, hγ]

/-- Counterexample refuting the printed $+3/2$ sign in `eq:dynmetasch`: at $F_0 = 1$,
$\delta_a = \delta_b = 1, \gamma_a = \gamma_b = 1, \beta = 2, \mathcal{M}_a = 1/2$, the exact
solution satisfies all Ward identities while `msErroneousDynOp` equals
$3 \exp(\mathrm{i}/2) \ne 0$. -/
theorem msDynmetasch_counterexample :
    let par_a : OpParams := ⟨1, 1, 0⟩
    let par_b : OpParams := ⟨1, 1, 0⟩
    let f : ℝ × ℝ × ℝ → ℂ := fun (τ, q, p) => msStdTwoPtMedium 1 2 (1 / 2) par_a par_b τ q p
    (∀ τ > 0, ∀ q > 0, ∀ p : ℝ, msRepairedDynOp par_a par_b f τ q p = 0 ∧
        msStdY0Op 2 par_a par_b f τ q p = 0 ∧ msGalOp (1 / 2) f τ q p = 0) ∧
    (∀ tag : MSGenTag, ∀ t_a t_b q p : ℝ, 0 < t_b → t_b < t_a → 0 < q →
      msTwoPtWard 2 (1 / 2) par_a par_b tag (fun (a, b, r, x) => f (a - b, r, x))
        t_a t_b q p = 0) ∧
    msErroneousDynOp par_a par_b f 1 1 0 = 3 * Complex.exp (Complex.I / 2) ∧
    msErroneousDynOp par_a par_b f 1 1 0 ≠ 0 := by
  intro par_a par_b f
  set c := -par_a.delta - par_b.delta + (par_a.gamma + par_b.gamma) / 2 + (1 / 2 : ℂ)
  set d := (par_a.gamma + par_b.gamma) / 2 - 1; set α := I / 2; set κ := -1 / (2 * (1 / 2 : ℂ))
  have hkeq : ∀ a r s : ℝ, f (a, r, s) = twoPtPowerExpKernel 1 0 0 c d α κ a 0 r (s ^ 2) :=
    fun a r s => msStdTwoPtMedium_eq_genKernel 1 2 (1 / 2) par_a par_b a r s
  have h1 := (msStdWard_iff (by norm_num : (2 : ℂ) ≠ 0) (by norm_num : (1 / 2 : ℂ) ≠ 0) par_a
    par_b f (fun _ hτ q _ p => by
      simp only [hkeq]
      exact (twoPtPowerExpKernel_hasDerivAt_tA 1 0 0 c d α κ hτ hτ (q := q)
        (s := p ^ 2)).differentiableAt)
    (fun τ _ _ hq p => by
      simp only [hkeq]
      exact (twoPtPowerExpKernel_hasDerivAt_q 1 0 0 c d α κ (t_a := τ) (t_b := 0)
        (s := p ^ 2) hq).differentiableAt)
    (fun τ _ q _ p => by
      simp only [hkeq]
      exact (hasDerivAt_sq_comp
        (twoPtPowerExpKernel_hasDerivAt_s 1 0 0 c d α κ τ 0 q (p ^ 2))).differentiableAt)).mpr
    ⟨1, fun _ _ _ _ _ => rfl⟩
  have herr : msErroneousDynOp par_a par_b f 1 1 0 = 3 * exp (I / 2) := by
    have hx := (h1 1 one_pos 1 one_pos 0).1
    have hf1 : f (1, 1, 0) = exp (I / 2) := by
      dsimp [f]; rw [msStdTwoPtMedium_def]; simp [par_a, par_b]
    rw [msErroneousDynOp_def, msRepairedDynOp_def] at *; linear_combination hx + 3 * hf1
  refine ⟨h1, fun tag t_a t_b q p htb hτ hq => ?_, herr,
    by rw [herr]; exact mul_ne_zero (by norm_num) (exp_ne_zero _)⟩
  have heq : (fun (a, b, r, x) => f (a - b, r, x)) =
      fun (a, b, r, x) => msTwoPtMedium 1 2 (1 / 2) par_a par_b a b r x := by
    funext ⟨_, _, _, _⟩; dsimp only [f]
    rw [msStdTwoPtMedium_def, msTwoPtMedium_def, msAgeingTwoPtRadial_def]; simp [par_a, par_b]
  rw [heq]; exact msTwoPtWard_covariant 1 (by norm_num) (by norm_num) par_a par_b rfl rfl tag htb
    hτ hq p

end MetaSchrodingerWard

end Papers.arxiv_2305_18155

end
