module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Dynamical
   symmetries in the non-equilibrium dynamics of the directed spherical model", arXiv:2305.18155
   (v1), https://arxiv.org/abs/2305.18155v1, DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18155.WardOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Meta-Conformal Two-Point Ward Identities (`arXiv:2305.18155v1`, Sec. 5)

Formalization of the standard and ageing meta-conformal two-point Ward PDEs in Section 5
(`sec:cov-2point`) of Henkel and Stoimenov,
*Dynamical symmetries in the non-equilibrium dynamics of the directed spherical model*
(`arXiv:2305.18155v1`, *Nucl. Phys. B* **997**, 116379 (2023)):
1. Standard (`\xi_a = \xi_b = 0`) `(X_0, Y_0)` reduction and uniqueness
   (`eq:mataconftwopointmedium`).
2. Ageing `(X_{-1}, X_0, Y_0)` coordinate reduction and `u = t_a/t_b` factorization
   (`eq:ucondition`, `eq:udependence2`, `eq:dynmetaconf-xi`).
3. Repaired `(X_1, Y_1)` parameter condition `mcCondX1` and the `mcCondX1_counterexample`
   showing non-uniqueness along `\gamma_a + \gamma_b = \beta` (`condx1`).
4. Full 6-generator covariance of `eq:agemetaconftwopointfinal` and `eq:metaconftwopointfinal`.

All declarations live strictly in `namespace Papers.arxiv_2305_18155`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Set Complex
open scoped Topology

section MetaConformalWard

private lemma cpow_neg_mul_pos {x : ℝ} (hx : 0 < x) (c : ℂ) :
    (x : ℂ) ^ (-c) * (x : ℂ) ^ c = 1 := by
  rw [← cpow_add _ _ (ofReal_ne_zero.mpr hx.ne')]; simp

/-- Standard meta-conformal dynamical scaling operator (`eq:dynmetaconf`):
$(\tau \partial_\tau - q \partial_q + \delta_a + \delta_b - 1) f(\tau, q)$. -/
def mcStdDynOp (par_a par_b : OpParams) (f : ℝ × ℝ → ℂ) (τ q : ℝ) : ℂ :=
  (τ : ℂ) * dt2 f τ q - (q : ℂ) * dq2 f τ q + (par_a.delta + par_b.delta - 1) * f (τ, q)
theorem mcStdDynOp_def (par_a par_b : OpParams) (f : ℝ × ℝ → ℂ) (τ q : ℝ) :
    mcStdDynOp par_a par_b f τ q = (τ : ℂ) * dt2 f τ q - (q : ℂ) * dq2 f τ q +
      (par_a.delta + par_b.delta - 1) * f (τ, q) := by rfl

/-- Standard meta-conformal $Y_0$ Ward operator (`eq:covy0`):
$(\mathrm{i} \tau q - \beta q \partial_q + \gamma_a + \gamma_b - \beta) f(\tau, q)$. -/
def mcStdY0Op (β : ℂ) (par_a par_b : OpParams) (f : ℝ × ℝ → ℂ) (τ q : ℝ) : ℂ :=
  I * (τ : ℂ) * (q : ℂ) * f (τ, q) - β * (q : ℂ) * dq2 f τ q +
    (par_a.gamma + par_b.gamma - β) * f (τ, q)
theorem mcStdY0Op_def (β : ℂ) (par_a par_b : OpParams) (f : ℝ × ℝ → ℂ) (τ q : ℝ) :
    mcStdY0Op β par_a par_b f τ q = Complex.I * (τ : ℂ) * (q : ℂ) * f (τ, q) - β * (q : ℂ) *
      dq2 f τ q + (par_a.gamma + par_b.gamma - β) * f (τ, q) := by rfl

/-- Intermediate standard meta-conformal reduced two-point function (`eq:mataconftwopointmedium`).
-/
def mcStdTwoPtMedium (F₀ β : ℂ) (par_a par_b : OpParams) (τ q : ℝ) : ℂ :=
  F₀ * (τ : ℂ) ^ (-par_a.delta - par_b.delta + (par_a.gamma + par_b.gamma) / β) *
    (q : ℂ) ^ ((par_a.gamma + par_b.gamma) / β - 1) * exp (I * (τ : ℂ) * (q : ℂ) / β)
theorem mcStdTwoPtMedium_def (F₀ β : ℂ) (par_a par_b : OpParams) (τ q : ℝ) :
    mcStdTwoPtMedium F₀ β par_a par_b τ q = F₀ *
      (τ : ℂ) ^ (-par_a.delta - par_b.delta + (par_a.gamma + par_b.gamma) / β) *
      (q : ℂ) ^ ((par_a.gamma + par_b.gamma) / β - 1) *
      Complex.exp (Complex.I * (τ : ℂ) * (q : ℂ) / β) := by rfl

private lemma mcStdTwoPtMedium_eq_genKernel (F₀ β : ℂ) (par_a par_b : OpParams) (τ q : ℝ) :
    mcStdTwoPtMedium F₀ β par_a par_b τ q = twoPtPowerExpKernel F₀ 0 0
      (-par_a.delta - par_b.delta + (par_a.gamma + par_b.gamma) / β)
      ((par_a.gamma + par_b.gamma) / β - 1) (I / β) 0 τ 0 q 0 := by
  rw [mcStdTwoPtMedium_def, twoPtPowerExpKernel_def]
  simp only [cpow_zero, mul_one, sub_zero, ofReal_zero, zero_mul, add_zero]; ring_nf

/-- Standard ($\xi_a = \xi_b = 0$) meta-conformal Ward reduction on $f(t_a - t_b, q)$. -/
theorem mcTwoPtWard_std_x0_y0 (β : ℂ) (par_a par_b : OpParams)
    (hξa : par_a.xi = 0) (hξb : par_b.xi = 0) (f : ℝ × ℝ → ℂ) (t_a t_b q : ℝ)
    (hτ : DifferentiableAt ℝ (fun s => f (s, q)) (t_a - t_b)) :
    mcTwoPtWard β par_a par_b .xm1 (fun (a, b, r) => f (a - b, r)) t_a t_b q = 0 ∧
    mcTwoPtWard β par_a par_b .ym1 (fun (a, b, r) => f (a - b, r)) t_a t_b q = 0 ∧
    mcTwoPtWard β par_a par_b .x0 (fun (a, b, r) => f (a - b, r)) t_a t_b q =
      -mcStdDynOp par_a par_b f (t_a - t_b) q ∧
    mcTwoPtWard β par_a par_b .y0 (fun (a, b, r) => f (a - b, r)) t_a t_b q =
      -mcStdY0Op β par_a par_b f (t_a - t_b) q := by
  simp only [mcTwoPtWard_def, mcStdDynOp_def, mcStdY0Op_def, hξa, hξb, dt3_def, dq3_def, dp3_def,
    dt2_def, dq2_def, (hasDerivAt_sub_comp hτ.hasDerivAt).deriv,
    (hasDerivAt_const_sub_comp hτ.hasDerivAt).deriv, zero_div, zero_mul, add_zero]
  exact ⟨by ring, trivial, by push_cast; ring, by push_cast; ring⟩

/-- Forward and converse uniqueness for standard meta-conformal `(X_0, Y_0)` on
$\{\tau > 0, q > 0\}$ (`eq:mataconftwopointmedium`). -/
theorem mcStdWardX0Y0_iff {β : ℂ} (hβ : β ≠ 0) (par_a par_b : OpParams) (f : ℝ × ℝ → ℂ)
    (hτ : ∀ τ > 0, ∀ q > 0, DifferentiableAt ℝ (fun s => f (s, q)) τ)
    (hq : ∀ τ > 0, ∀ q > 0, DifferentiableAt ℝ (fun r => f (τ, r)) q) :
    (∀ τ > 0, ∀ q > 0, mcStdDynOp par_a par_b f τ q = 0 ∧ mcStdY0Op β par_a par_b f τ q = 0) ↔
    ∃ F₀ : ℂ, ∀ τ > 0, ∀ q > 0, f (τ, q) = mcStdTwoPtMedium F₀ β par_a par_b τ q := by
  set c := -par_a.delta - par_b.delta + (par_a.gamma + par_b.gamma) / β
  set d := (par_a.gamma + par_b.gamma) / β - 1; set α := I / β
  constructor
  · intro hpde; let K := twoPtPowerExpKernel 1 0 0 (-c) (-d) (-α) 0
    have hq_c : ∀ τ > 0, ∀ q > 0, f (τ, q) * K τ 0 q 0 = f (τ, 1) * K τ 0 1 0 :=
      fun τ hτp q hqp => ode_mul_const_on_Ioi (hq τ hτp)
        (fun r hr => twoPtPowerExpKernel_hasDerivAt_q 1 0 0 (-c) (-d) (-α) 0 hr)
        (fun r hr => mul_left_cancel₀ (mul_ne_zero hβ (ofReal_ne_zero.mpr hr.ne')) <| by
          have hy0 := (hpde τ hτp r hr).2; rw [mcStdY0Op_def, dq2_def] at hy0
          rw [mul_zero, mul_add, ← mul_assoc, ← mul_assoc,
            show β * (r : ℂ) * deriv (fun x => f (τ, x)) r = (I * (τ : ℂ) * (r : ℂ) +
              (par_a.gamma + par_b.gamma - β)) * f (τ, r) by linear_combination -hy0]
          dsimp [d, α]; field_simp [hβ, ofReal_ne_zero.mpr hr.ne']
          push_cast; simp only [sub_zero]; ring) hqp one_pos
    have hτ_c : ∀ τ > 0, f (τ, 1) * K τ 0 1 0 = f (1, 1) * K 1 0 1 0 := fun τ hτp =>
      ode_mul_const_on_Ioi (fun s hs => hτ s hs 1 one_pos)
        (fun s hs => twoPtPowerExpKernel_hasDerivAt_tA 1 0 0 (-c) (-d) (-α) 0 hs hs)
        (fun s hs => mul_left_cancel₀ (mul_ne_zero hβ (ofReal_ne_zero.mpr hs.ne')) <| by
          obtain ⟨hx0, hy0⟩ := hpde s hs 1 one_pos
          rw [mcStdDynOp_def, dt2_def, dq2_def] at hx0; rw [mcStdY0Op_def, dq2_def] at hy0
          simp only [ofReal_one, mul_one, one_mul] at hx0 hy0
          rw [mul_zero, mul_add, ← mul_assoc, ← mul_assoc,
            show β * (s : ℂ) * deriv (fun x => f (x, 1)) s = (I * (s : ℂ) +
              (par_a.gamma + par_b.gamma - β) - β * (par_a.delta + par_b.delta - 1)) * f (s, 1)
              by linear_combination β * hx0 - hy0]
          dsimp [c, α]; field_simp [hβ, ofReal_ne_zero.mpr hs.ne']
          push_cast; simp only [sub_zero]; ring) hτp one_pos
    refine ⟨f (1, 1) * K 1 0 1 0, fun τ hτp q hqp => ?_⟩
    have hprod : K τ 0 q 0 * twoPtPowerExpKernel 1 0 0 c d α 0 τ 0 q 0 = 1 := by
      rw [show K τ 0 q 0 * twoPtPowerExpKernel 1 0 0 c d α 0 τ 0 q 0 =
          ((τ : ℂ) ^ (-c) * (τ : ℂ) ^ c) * ((q : ℂ) ^ (-d) * (q : ℂ) ^ d) *
            (exp (-α * (τ : ℂ) * (q : ℂ)) * exp (α * (τ : ℂ) * (q : ℂ))) by
          simp [K, twoPtPowerExpKernel_def]; ring,
        cpow_neg_mul_pos hτp, cpow_neg_mul_pos hqp, ← exp_add]; simp
    rw [show f (τ, q) = (f (τ, q) * K τ 0 q 0) * twoPtPowerExpKernel 1 0 0 c d α 0 τ 0 q 0 by
        rw [mul_assoc, hprod, mul_one], hq_c τ hτp q hqp, hτ_c τ hτp,
      mcStdTwoPtMedium_eq_genKernel, twoPtPowerExpKernel_def, twoPtPowerExpKernel_def]; ring
  · rintro ⟨F₀, hf⟩ τ hτp q hqp
    have hgk : ∀ a r, 0 < a → 0 < r → f (a, r) = twoPtPowerExpKernel F₀ 0 0 c d α 0 a 0 r 0 :=
      fun a r ha hr => (hf a ha r hr).trans (mcStdTwoPtMedium_eq_genKernel F₀ β par_a par_b a r)
    rw [mcStdDynOp_def, mcStdY0Op_def,
      show dt2 f τ q = (c / (τ : ℂ) + α * (q : ℂ)) *
          twoPtPowerExpKernel F₀ 0 0 c d α 0 τ 0 q 0 from by
        rw [dt2_def, twoPtPowerExpKernel_deriv_tA0 hτp fun s hs => hgk s q hs hqp]; simp,
      show dq2 f τ q = (d / (q : ℂ) + α * (τ : ℂ)) *
          twoPtPowerExpKernel F₀ 0 0 c d α 0 τ 0 q 0 from by
        rw [dq2_def]; exact twoPtPowerExpKernel_deriv_q0 hqp fun r hr => hgk τ r hτp hr,
      hgk τ q hτp hqp]
    generalize twoPtPowerExpKernel F₀ 0 0 c d α 0 τ 0 q 0 = K
    refine ⟨?_, ?_⟩ <;> [dsimp [c, d, α]; dsimp [d, α]]
    all_goals field_simp [hβ, ofReal_ne_zero.mpr hτp.ne', ofReal_ne_zero.mpr hqp.ne']; ring

/-- Ageing $X_{-1}$ Ward operator in $(u = t_a / t_b)$ coordinates (`eq:ucondition`). -/
def mcAgeingUOp (par_a par_b : OpParams) (F : ℝ × ℝ × ℝ → ℂ) (τ u q : ℝ) : ℂ :=
  ((u : ℂ) - 1) * (u : ℂ) * deriv (fun v => F (τ, v, q)) u +
    (par_a.xi + (u : ℂ) * par_b.xi) * F (τ, u, q)
theorem mcAgeingUOp_def (par_a par_b : OpParams) (F : ℝ × ℝ × ℝ → ℂ) (τ u q : ℝ) :
    mcAgeingUOp par_a par_b F τ u q = ((u : ℂ) - 1) * (u : ℂ) * deriv (fun v => F (τ, v, q)) u +
      (par_a.xi + (u : ℂ) * par_b.xi) * F (τ, u, q) := by rfl

/-- Coordinate change $\tau = t_a - t_b$, $u = t_a / t_b$ reducing `mcTwoPtWard .xm1` to
`mcAgeingUOp` (`eq:ucondition`). -/
theorem mcAgeingCoord_xm1_iff (β : ℂ) (par_a par_b : OpParams) (F : ℝ × ℝ × ℝ → ℂ)
    {t_a t_b q : ℝ} (hta : t_a ≠ 0) (htb : 0 < t_b)
    (hF : DifferentiableAt ℝ (fun p : ℝ × ℝ => F (p.1, p.2, q)) (t_a - t_b, t_a / t_b)) :
    (t_a : ℂ) * mcTwoPtWard β par_a par_b .xm1 (fun (a, b, r) => F (a - b, a / b, r)) t_a t_b q =
      mcAgeingUOp par_a par_b F (t_a - t_b) (t_a / t_b) q := by
  set L := fderiv ℝ (fun p : ℝ × ℝ => F (p.1, p.2, q)) (t_a - t_b, t_a / t_b)
  have hda : dt3 (fun x => F (x.1 - x.2.1, x.1 / x.2.1, x.2.2)) t_a t_b q = L (1, t_b⁻¹) := by
    rw [dt3_def]; simpa [Function.comp_def] using (hF.hasFDerivAt.comp t_a
      (((hasDerivAt_id' t_a).sub_const t_b).hasFDerivAt.prodMk
        ((hasDerivAt_id' t_a).div_const t_b).hasFDerivAt)).hasDerivAt.deriv
  have hdb : dq3 (fun x => F (x.1 - x.2.1, x.1 / x.2.1, x.2.2)) t_a t_b q =
      L (-1, -t_a / t_b ^ 2) := by
    rw [dq3_def]; simpa [Function.comp_def] using (hF.hasFDerivAt.comp t_b
      (((hasDerivAt_const t_b t_a).fun_sub (hasDerivAt_id' t_b)).hasFDerivAt.prodMk
        ((hasDerivAt_const t_b t_a).fun_div (hasDerivAt_id' t_b)
          htb.ne').hasFDerivAt)).hasDerivAt.deriv
  have hdu : deriv (fun v => F (t_a - t_b, v, q)) (t_a / t_b) = L (0, 1) := by
    simpa [Function.comp_def] using (hF.hasFDerivAt.comp (t_a / t_b)
      ((hasDerivAt_const (t_a / t_b) (t_a - t_b)).hasFDerivAt.prodMk
        (hasDerivAt_id' (t_a / t_b)).hasFDerivAt)).hasDerivAt.deriv
  have hcomb : -L (1, t_b⁻¹) - L (-1, -t_a / t_b ^ 2) =
      ((t_a - t_b) / t_b ^ 2 : ℝ) • L (0, 1) := by
    rw [← L.map_neg, ← L.map_sub, ← L.map_smul]; congr 1
    exact Prod.ext (by simp) (by simp; field_simp [htb.ne']; ring)
  rw [show (fun (a, b, r) => F (a - b, a / b, r)) = fun x : ℝ × ℝ × ℝ =>
      F (x.1 - x.2.1, x.1 / x.2.1, x.2.2) from funext fun ⟨_, _, _⟩ => rfl,
    mcTwoPtWard_def, mcAgeingUOp_def, hda, hdb, hdu]; dsimp only
  rw [show -L (1, t_b⁻¹) + par_a.xi / (t_a : ℂ) * F (t_a - t_b, t_a / t_b, q) -
      L (-1, -t_a / t_b ^ 2) + par_b.xi / (t_b : ℂ) * F (t_a - t_b, t_a / t_b, q) =
      (-L (1, t_b⁻¹) - L (-1, -t_a / t_b ^ 2)) + (par_a.xi / (t_a : ℂ) + par_b.xi / (t_b : ℂ)) *
      F (t_a - t_b, t_a / t_b, q) by ring, hcomb, real_smul]
  push_cast; field_simp [ofReal_ne_zero.mpr hta, ofReal_ne_zero.mpr htb.ne']

/-- Unique solution of `mcAgeingUOp = 0` on $u > 1$ (`eq:udependence2`):
$u^{\xi_a} (u - 1)^{-\xi_a - \xi_b} C(\tau, q)$. -/
theorem mcAgeingU_iff (par_a par_b : OpParams) (H : ℝ → ℂ)
    (hH : ∀ u > 1, DifferentiableAt ℝ H u) :
    (∀ u : ℝ, 1 < u → ((u : ℂ) - 1) * (u : ℂ) * deriv H u +
        (par_a.xi + (u : ℂ) * par_b.xi) * H u = 0) ↔
    ∃ C : ℂ, ∀ u : ℝ, 1 < u →
      H u = C * (u : ℂ) ^ par_a.xi * ((u - 1 : ℝ) : ℂ) ^ (-par_a.xi - par_b.xi) := by
  constructor
  · intro hode
    let m : ℝ → ℂ := fun u => (u : ℂ) ^ (-par_a.xi) * ((u - 1 : ℝ) : ℂ) ^ (par_a.xi + par_b.xi)
    have hc : ∀ u > 1, H u * m u = H 2 * m 2 := fun u hu => ode_mul_const_on_Ioi hH
      (fun v hv => (ofReal_cpow_hasDerivAt (by linarith) (-par_a.xi)).fun_mul
        (hasDerivAt_sub_comp (ofReal_cpow_hasDerivAt (sub_pos.mpr hv) (par_a.xi + par_b.xi))))
      (fun v hv => by
        have hv0 : (v : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
        have hv1 : (v : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_pos.mpr hv).ne'
        refine mul_left_cancel₀ (mul_ne_zero hv1 hv0) ?_
        rw [mul_zero, mul_add, ← mul_assoc, ← mul_assoc,
          show ((v : ℂ) - 1) * (v : ℂ) * deriv H v = -(par_a.xi + (v : ℂ) * par_b.xi) * H v
            by linear_combination hode v hv]
        push_cast; field_simp [hv0, hv1]; ring) hu (by norm_num)
    refine ⟨H 2 * m 2, fun u hu => ?_⟩; rw [← hc u hu]; dsimp [m]
    rw [show -par_a.xi - par_b.xi = -(par_a.xi + par_b.xi) by ring,
      show H u * ((u : ℂ) ^ (-par_a.xi) * ((u - 1 : ℝ) : ℂ) ^ (par_a.xi + par_b.xi)) *
          (u : ℂ) ^ par_a.xi * ((u - 1 : ℝ) : ℂ) ^ (-(par_a.xi + par_b.xi)) =
        H u * (((u : ℂ) ^ (-par_a.xi) * (u : ℂ) ^ par_a.xi) *
          (((u - 1 : ℝ) : ℂ) ^ (-(par_a.xi + par_b.xi)) *
            ((u - 1 : ℝ) : ℂ) ^ (par_a.xi + par_b.xi))) by ring,
      cpow_neg_mul_pos (by linarith), cpow_neg_mul_pos (sub_pos.mpr hu), mul_one, mul_one]
  · rintro ⟨C, hC⟩ u hu
    rw [(Filter.eventuallyEq_of_mem (Ioi_mem_nhds hu) fun x hx => hC x hx).deriv_eq,
      (((ofReal_cpow_hasDerivAt (by linarith) par_a.xi).const_mul C).fun_mul
        (hasDerivAt_sub_comp (ofReal_cpow_hasDerivAt (sub_pos.mpr hu) (-par_a.xi - par_b.xi))
          (a := 1))).deriv, hC u hu]
    push_cast; field_simp [ofReal_ne_zero.mpr (by linarith : u ≠ 0),
      (by exact_mod_cast (sub_pos.mpr hu).ne' : (u : ℂ) - 1 ≠ 0)]; ring

/-- Rewrite $u^{\xi_a} (u - 1)^{-\xi_a - \xi_b} = t_a^{\xi_a} t_b^{\xi_b}
(t_a - t_b)^{-\xi_a - \xi_b}$ for $t_a > t_b > 0$. -/
theorem mcAgeing_u_to_tb_ta (par_a par_b : OpParams) {t_a t_b : ℝ}
    (htb : 0 < t_b) (hτ : t_b < t_a) :
    ((t_a / t_b : ℝ) : ℂ) ^ par_a.xi * ((t_a / t_b - 1 : ℝ) : ℂ) ^ (-par_a.xi - par_b.xi) =
      (t_a : ℂ) ^ par_a.xi * (t_b : ℂ) ^ par_b.xi *
        ((t_a - t_b : ℝ) : ℂ) ^ (-par_a.xi - par_b.xi) := by
  have htb_ne : (t_b : ℂ) ≠ 0 := ofReal_ne_zero.mpr htb.ne'
  rw [ofReal_div, div_cpow_ofReal_nonneg (htb.trans hτ).le htb.le par_a.xi,
    show t_a / t_b - 1 = (t_a - t_b) / t_b by field_simp [htb.ne'], ofReal_div,
    div_cpow_ofReal_nonneg (sub_pos.mpr hτ).le htb.le (-par_a.xi - par_b.xi),
    show (t_b : ℂ) ^ (-par_a.xi - par_b.xi) = ((t_b : ℂ) ^ par_a.xi * (t_b : ℂ) ^ par_b.xi)⁻¹ by
      rw [← cpow_add _ _ htb_ne, show -par_a.xi - par_b.xi = -(par_a.xi + par_b.xi) by ring,
        cpow_neg], div_inv_eq_mul]
  field_simp [cpow_ne_zero_iff.mpr (Or.inl htb_ne)]

/-- Reduction of ageing $X_0$ covariance (`mcTwoPtWard .x0`) to `mcStdDynOp`
(`eq:dynmetaconf-xi`). -/
theorem mcAgeing_x0_reduced_eq (β : ℂ) (par_a par_b : OpParams) (f : ℝ × ℝ → ℂ)
    {t_a t_b q : ℝ} (htb : 0 < t_b) (hτ : t_b < t_a)
    (hft : DifferentiableAt ℝ (fun s => f (s, q)) (t_a - t_b)) :
    mcTwoPtWard β par_a par_b .x0
        (fun (a, b, r) => (a : ℂ) ^ par_a.xi * (b : ℂ) ^ par_b.xi *
          ((a - b : ℝ) : ℂ) ^ (-par_a.xi - par_b.xi) * f (a - b, r)) t_a t_b q =
      -(t_a : ℂ) ^ par_a.xi * (t_b : ℂ) ^ par_b.xi *
        ((t_a - t_b : ℝ) : ℂ) ^ (-par_a.xi - par_b.xi) *
        mcStdDynOp ⟨par_a.delta - par_a.xi, par_a.gamma, 0⟩
          ⟨par_b.delta - par_b.xi, par_b.gamma, 0⟩ f (t_a - t_b) q := by
  set P : ℝ → ℝ → ℂ := fun a b =>
    (a : ℂ) ^ par_a.xi * (b : ℂ) ^ par_b.xi * ((a - b : ℝ) : ℂ) ^ (-par_a.xi - par_b.xi)
  have hPa : HasDerivAt (fun a => P a t_b) ((par_a.xi / (t_a : ℂ) +
      (-par_a.xi - par_b.xi) / ((t_a - t_b : ℝ) : ℂ)) * P t_a t_b) t_a :=
    ((twoPtPowerExpKernel_hasDerivAt_tA 1 par_a.xi par_b.xi (-par_a.xi - par_b.xi) 0 0 0
      (htb.trans hτ) hτ (q := 1) (s := 0)).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun _ => by simp [P, twoPtPowerExpKernel_def])).congr_deriv
      (by simp [P, twoPtPowerExpKernel_def])
  have hPb : HasDerivAt (fun b => P t_a b) ((par_b.xi / (t_b : ℂ) -
      (-par_a.xi - par_b.xi) / ((t_a - t_b : ℝ) : ℂ)) * P t_a t_b) t_b :=
    ((twoPtPowerExpKernel_hasDerivAt_tB 1 par_a.xi par_b.xi (-par_a.xi - par_b.xi) 0 0 0 htb hτ
      (q := 1) (s := 0)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by
        simp [P, twoPtPowerExpKernel_def])).congr_deriv (by simp [P, twoPtPowerExpKernel_def])
  have hdt : dt3 (fun x => P x.1 x.2.1 * f (x.1 - x.2.1, x.2.2)) t_a t_b q =
      ((par_a.xi / (t_a : ℂ) + (-par_a.xi - par_b.xi) / ((t_a - t_b : ℝ) : ℂ)) * P t_a t_b) *
        f (t_a - t_b, q) + P t_a t_b * dt2 f (t_a - t_b) q := by
    rw [dt3_def, dt2_def]; exact (hPa.fun_mul (hasDerivAt_sub_comp hft.hasDerivAt)).deriv
  have hdq : dq3 (fun x => P x.1 x.2.1 * f (x.1 - x.2.1, x.2.2)) t_a t_b q =
      ((par_b.xi / (t_b : ℂ) - (-par_a.xi - par_b.xi) / ((t_a - t_b : ℝ) : ℂ)) * P t_a t_b) *
        f (t_a - t_b, q) + P t_a t_b * (-dt2 f (t_a - t_b) q) := by
    rw [dq3_def, dt2_def]; exact (hPb.fun_mul (hasDerivAt_const_sub_comp hft.hasDerivAt)).deriv
  have hdp : dp3 (fun x => P x.1 x.2.1 * f (x.1 - x.2.1, x.2.2)) t_a t_b q =
      P t_a t_b * dq2 f (t_a - t_b) q := by
    rw [dp3_def, dq2_def]; exact deriv_const_mul_field (P t_a t_b)
  rw [show (fun (a, b, r) => (a : ℂ) ^ par_a.xi * (b : ℂ) ^ par_b.xi *
      ((a - b : ℝ) : ℂ) ^ (-par_a.xi - par_b.xi) * f (a - b, r)) =
    fun x : ℝ × ℝ × ℝ => P x.1 x.2.1 * f (x.1 - x.2.1, x.2.2) from funext fun ⟨_, _, _⟩ => rfl,
    mcTwoPtWard_def, mcStdDynOp_def, hdt, hdq, hdp]
  dsimp only [P]; push_cast
  field_simp [ofReal_ne_zero.mpr (htb.trans hτ).ne', ofReal_ne_zero.mpr htb.ne',
    (by exact_mod_cast (sub_pos.mpr hτ).ne' : (t_a : ℂ) - (t_b : ℂ) ≠ 0)]; ring

/-- Ageing meta-conformal two-point function before imposing `(X_1, Y_1)` constraints. -/
def mcAgeingTwoPtMedium (F₀ β : ℂ) (par_a par_b : OpParams) (t_a t_b q : ℝ) : ℂ :=
  F₀ * (t_a : ℂ) ^ par_a.xi * (t_b : ℂ) ^ par_b.xi *
    ((t_a - t_b : ℝ) : ℂ) ^ (-par_a.delta - par_b.delta + (par_a.gamma + par_b.gamma) / β) *
    (q : ℂ) ^ ((par_a.gamma + par_b.gamma) / β - 1) *
    exp (I * ((t_a - t_b : ℝ) : ℂ) * (q : ℂ) / β)
theorem mcAgeingTwoPtMedium_def (F₀ β : ℂ) (par_a par_b : OpParams) (t_a t_b q : ℝ) :
    mcAgeingTwoPtMedium F₀ β par_a par_b t_a t_b q = F₀ * (t_a : ℂ) ^ par_a.xi *
      (t_b : ℂ) ^ par_b.xi * ((t_a - t_b : ℝ) : ℂ) ^ (-par_a.delta - par_b.delta +
        (par_a.gamma + par_b.gamma) / β) * (q : ℂ) ^ ((par_a.gamma + par_b.gamma) / β - 1) *
      Complex.exp (Complex.I * ((t_a - t_b : ℝ) : ℂ) * (q : ℂ) / β) := by rfl

/-- Cancellation of $(t_a - t_b)^{\pm(\xi_a + \xi_b)}$ relating `mcAgeingTwoPtMedium` to the
factored ansatz (`eq:udependence2` vs `eq:agemetaconftwopointfinal`). -/
theorem mcAgeingTwoPtMedium_eq_factored (F₀ β : ℂ) (par_a par_b : OpParams) {t_a t_b q : ℝ}
    (hτ : t_b < t_a) :
    (t_a : ℂ) ^ par_a.xi * (t_b : ℂ) ^ par_b.xi * ((t_a - t_b : ℝ) : ℂ) ^ (-par_a.xi - par_b.xi) *
        mcStdTwoPtMedium F₀ β ⟨par_a.delta - par_a.xi, par_a.gamma, 0⟩
          ⟨par_b.delta - par_b.xi, par_b.gamma, 0⟩ (t_a - t_b) q =
      mcAgeingTwoPtMedium F₀ β par_a par_b t_a t_b q := by
  have hcp : ((t_a - t_b : ℝ) : ℂ) ^ (-par_a.xi - par_b.xi) * ((t_a - t_b : ℝ) : ℂ) ^
      (-(par_a.delta - par_a.xi) - (par_b.delta - par_b.xi) + (par_a.gamma + par_b.gamma) / β) =
      ((t_a - t_b : ℝ) : ℂ) ^ (-par_a.delta - par_b.delta + (par_a.gamma + par_b.gamma) / β) := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr (sub_pos.mpr hτ).ne')]; congr 1; ring
  rw [mcStdTwoPtMedium_def, mcAgeingTwoPtMedium_def, show ∀ a b c d e f g : ℂ,
    a * b * c * (d * e * f * g) = d * a * b * (c * e) * f * g by intros; ring, hcp]

private lemma mcAgeingTwoPtMedium_eq_genKernel (F₀ β : ℂ) (par_a par_b : OpParams)
    (t_a t_b q : ℝ) :
    mcAgeingTwoPtMedium F₀ β par_a par_b t_a t_b q = twoPtPowerExpKernel F₀ par_a.xi par_b.xi
      (-par_a.delta - par_b.delta + (par_a.gamma + par_b.gamma) / β)
      ((par_a.gamma + par_b.gamma) / β - 1) (I / β) 0 t_a t_b q 0 := by
  rw [mcAgeingTwoPtMedium_def, twoPtPowerExpKernel_def]
  simp only [ofReal_zero, zero_mul, add_zero]; ring_nf

/-- Repaired exact $(X_1, Y_1)$ Ward constraint (`condx1`). -/
def mcCondX1 (β : ℂ) (par_a par_b : OpParams) : Prop :=
  par_a.delta - par_b.delta = (par_a.gamma - par_b.gamma) / β ∧
    (par_a.gamma + par_b.gamma - β) * (par_b.gamma - par_a.gamma) = 0
theorem mcCondX1_def (β : ℂ) (par_a par_b : OpParams) :
    mcCondX1 β par_a par_b ↔ par_a.delta - par_b.delta = (par_a.gamma - par_b.gamma) / β ∧
      (par_a.gamma + par_b.gamma - β) * (par_b.gamma - par_a.gamma) = 0 := Iff.rfl

/-- Deduction of `mcCondX1` from the $(X_1, Y_1)$ Ward residuals at $(t_a, t_b, q) = (2, 1, 1)$. -/
theorem mcCondX1_of_x1_y1 (β K : ℂ) (hK : K ≠ 0) (par_a par_b : OpParams)
    (hx1 : (-(par_a.delta - par_b.delta - (par_a.gamma - par_b.gamma) / β) *
      ((2 - 1 : ℝ) : ℂ) + I * (par_a.gamma + par_b.gamma - β) *
        (par_b.gamma - par_a.gamma) / (β * (1 : ℝ))) * K = 0)
    (hy1 : (I * (par_a.gamma + par_b.gamma - β) * (par_b.gamma - par_a.gamma) /
      ((1 : ℝ) : ℂ)) * K = 0) : mcCondX1 β par_a par_b := by
  have h1 : I * ((par_a.gamma + par_b.gamma - β) * (par_b.gamma - par_a.gamma)) = 0 := by
    simpa [mul_assoc] using (mul_eq_zero.mp hy1).resolve_right hK
  have hγ := (mul_eq_zero.mp h1).resolve_left I_ne_zero
  have h2 := (mul_eq_zero.mp hx1).resolve_right hK
  simp only [show I * (par_a.gamma + par_b.gamma - β) * (par_b.gamma - par_a.gamma) =
    I * ((par_a.gamma + par_b.gamma - β) * (par_b.gamma - par_a.gamma)) by ring, hγ, mul_zero,
    zero_div, add_zero, show ((2 - 1 : ℝ) : ℂ) = 1 by norm_num, mul_one, neg_eq_zero] at h2
  exact ⟨sub_eq_zero.mp h2, hγ⟩

/-- Exact 6-generator meta-conformal Ward residuals of `mcAgeingTwoPtMedium`. -/
theorem mcTwoPtWard_ageingMedium (F₀ : ℂ) {β : ℂ} (hβ : β ≠ 0) (par_a par_b : OpParams)
    (tag : MCGenTag) {t_a t_b q : ℝ} (htb : 0 < t_b) (hτ : t_b < t_a) (hq : 0 < q) :
    mcTwoPtWard β par_a par_b tag (fun (a, b, r) => mcAgeingTwoPtMedium F₀ β par_a par_b a b r)
        t_a t_b q =
      match tag with
      | .x1 => (-(par_a.delta - par_b.delta - (par_a.gamma - par_b.gamma) / β) *
            ((t_a - t_b : ℝ) : ℂ) + Complex.I * (par_a.gamma + par_b.gamma - β) *
            (par_b.gamma - par_a.gamma) / (β * (q : ℂ))) *
          mcAgeingTwoPtMedium F₀ β par_a par_b t_a t_b q
      | .y1 => (Complex.I * (par_a.gamma + par_b.gamma - β) * (par_b.gamma - par_a.gamma) /
            (q : ℂ)) * mcAgeingTwoPtMedium F₀ β par_a par_b t_a t_b q
      | _ => 0 := by
  have hI3 : I ^ 3 = -I := by linear_combination I * I_sq
  set c := -par_a.delta - par_b.delta + (par_a.gamma + par_b.gamma) / β
  set d := (par_a.gamma + par_b.gamma) / β - 1; set α := I / β
  obtain ⟨hdt_a, hdt_b, hdq, hdq2⟩ :=
    twoPtPowerExpKernel_deriv3 F₀ par_a.xi par_b.xi c d α htb hτ hq
  rw [show (fun (a, b, r) => mcAgeingTwoPtMedium F₀ β par_a par_b a b r) =
      fun x : ℝ × ℝ × ℝ => twoPtPowerExpKernel F₀ par_a.xi par_b.xi c d α 0 x.1 x.2.1 x.2.2 0
      from funext fun ⟨_, _, _⟩ => mcAgeingTwoPtMedium_eq_genKernel ..,
    mcAgeingTwoPtMedium_eq_genKernel]
  cases tag <;> simp only [mcTwoPtWard_def, hdt_a, hdt_b, hdq, hdq2]
  all_goals
    generalize twoPtPowerExpKernel F₀ par_a.xi par_b.xi c d α 0 t_a t_b q 0 = K
    dsimp only [c, d, α]; push_cast
    field_simp [hβ, ofReal_ne_zero.mpr (htb.trans hτ).ne', ofReal_ne_zero.mpr htb.ne',
      (by exact_mod_cast (sub_pos.mpr hτ).ne' : (t_a : ℂ) - (t_b : ℂ) ≠ 0),
      ofReal_ne_zero.mpr hq.ne']; ring_nf
  all_goals simp only [I_sq, hI3]; ring

/-- Necessary and sufficient condition `mcCondX1` for full 6-generator covariance of
`mcAgeingTwoPtMedium` ($F_0 \ne 0, \beta \ne 0$). -/
theorem mcTwoPtWard_ageingMedium_iff_condX1 {F₀ β : ℂ} (hF : F₀ ≠ 0) (hβ : β ≠ 0)
    (par_a par_b : OpParams) :
    (∀ tag : MCGenTag, ∀ t_a t_b q : ℝ, 0 < t_b → t_b < t_a → 0 < q →
      mcTwoPtWard β par_a par_b tag (fun (a, b, r) => mcAgeingTwoPtMedium F₀ β par_a par_b a b r)
        t_a t_b q = 0) ↔ mcCondX1 β par_a par_b :=
  ⟨fun hw => mcCondX1_of_x1_y1 β (mcAgeingTwoPtMedium F₀ β par_a par_b 2 1 1)
      (by rw [mcAgeingTwoPtMedium_eq_genKernel]
          exact twoPtPowerExpKernel_ne_zero hF one_pos one_lt_two one_pos)
      par_a par_b
      (by simpa [mcTwoPtWard_ageingMedium F₀ hβ par_a par_b .x1 one_pos one_lt_two one_pos] using
            hw .x1 2 1 1 one_pos one_lt_two one_pos)
      (by simpa [mcTwoPtWard_ageingMedium F₀ hβ par_a par_b .y1 one_pos one_lt_two one_pos] using
            hw .y1 2 1 1 one_pos one_lt_two one_pos),
    fun ⟨hδ, hγ⟩ tag _ _ _ htb hτ hq => by
      rw [mcTwoPtWard_ageingMedium F₀ hβ par_a par_b tag htb hτ hq]
      cases tag <;> simp [hδ, mul_assoc, hγ]⟩

/-- Uniqueness of $\delta_a = \delta_b$ and $\gamma_a = \gamma_b$ holds under `mcCondX1` when
$\gamma_a + \gamma_b \ne \beta$. -/
theorem mcCondX1_unique_of_ne {β : ℂ} (par_a par_b : OpParams) (h : mcCondX1 β par_a par_b)
    (hne : par_a.gamma + par_b.gamma ≠ β) :
    par_a.delta = par_b.delta ∧ par_a.gamma = par_b.gamma := by
  have hγ : par_a.gamma = par_b.gamma :=
    (sub_eq_zero.mp ((mul_eq_zero.mp h.2).resolve_left (sub_ne_zero.mpr hne))).symm
  have hδ := h.1; rw [hγ, sub_self, zero_div] at hδ; exact ⟨sub_eq_zero.mp hδ, hγ⟩

/-- Non-uniqueness counterexample along $\gamma_a + \gamma_b = \beta$:
$(\beta, \delta_a, \delta_b, \gamma_a, \gamma_b) = (2, 1, 0, 2, 0)$. -/
theorem mcCondX1_counterexample (F₀ : ℂ) :
    let par_a : OpParams := ⟨1, 2, 0⟩
    let par_b : OpParams := ⟨0, 0, 0⟩
    par_a.delta ≠ par_b.delta ∧ par_a.gamma ≠ par_b.gamma ∧
    ∀ tag : MCGenTag, ∀ t_a t_b q : ℝ, 0 < t_b → t_b < t_a → 0 < q →
      mcTwoPtWard 2 par_a par_b tag (fun (a, b, r) => mcAgeingTwoPtMedium F₀ 2 par_a par_b a b r)
        t_a t_b q = 0 := by
  intro par_a par_b
  refine ⟨by norm_num [par_a, par_b], by norm_num [par_a, par_b], fun tag _ _ _ htb hτ hq => by
    rw [mcTwoPtWard_ageingMedium F₀ (by norm_num) par_a par_b tag htb hτ hq]
    cases tag <;> simp [par_a, par_b]⟩

/-- Full 6-generator covariance of `eq:agemetaconftwopointfinal` for
$\delta_a = \delta_b, \gamma_a = \gamma_b$. -/
theorem mcTwoPtWard_ageingFinal_covariant (F₀ : ℂ) {β : ℂ} (hβ : β ≠ 0)
    (par_a par_b : OpParams) (hδ : par_a.delta = par_b.delta) (hγ : par_a.gamma = par_b.gamma)
    (tag : MCGenTag) {t_a t_b q : ℝ} (htb : 0 < t_b) (hτ : t_b < t_a) (hq : 0 < q) :
    mcTwoPtWard β par_a par_b tag
      (fun (a, b, r) => F₀ * (a : ℂ) ^ par_a.xi * (b : ℂ) ^ par_b.xi *
        ((a - b : ℝ) : ℂ) ^ (-2 * par_a.delta + 2 * par_a.gamma / β) *
        (r : ℂ) ^ (2 * par_a.gamma / β - 1) *
        Complex.exp (Complex.I * ((a - b : ℝ) : ℂ) * (r : ℂ) / β)) t_a t_b q = 0 := by
  have heq : (fun (a, b, r) => F₀ * (a : ℂ) ^ par_a.xi * (b : ℂ) ^ par_b.xi *
      ((a - b : ℝ) : ℂ) ^ (-2 * par_a.delta + 2 * par_a.gamma / β) *
      (r : ℂ) ^ (2 * par_a.gamma / β - 1) *
      Complex.exp (Complex.I * ((a - b : ℝ) : ℂ) * (r : ℂ) / β)) =
      fun (a, b, r) => mcAgeingTwoPtMedium F₀ β par_a par_b a b r := by
    funext ⟨_, _, _⟩; dsimp only; rw [mcAgeingTwoPtMedium_def, hδ, hγ]; ring_nf
  rw [heq, mcTwoPtWard_ageingMedium F₀ hβ par_a par_b tag htb hτ hq]; cases tag <;> simp [hδ, hγ]

/-- Full 6-generator covariance of `eq:metaconftwopointfinal` for
$\xi_a = \xi_b = 0, \delta_a = \delta_b, \gamma_a = \gamma_b$. -/
theorem mcTwoPtWard_stdFinal_covariant (F₀ : ℂ) {β : ℂ} (hβ : β ≠ 0)
    (par_a par_b : OpParams) (hξa : par_a.xi = 0) (hξb : par_b.xi = 0)
    (hδ : par_a.delta = par_b.delta) (hγ : par_a.gamma = par_b.gamma)
    (tag : MCGenTag) {t_a t_b q : ℝ} (htb : 0 < t_b) (hτ : t_b < t_a) (hq : 0 < q) :
    mcTwoPtWard β par_a par_b tag
      (fun (a, b, r) => F₀ * ((a - b : ℝ) : ℂ) ^ (-2 * par_a.delta + 2 * par_a.gamma / β) *
        (r : ℂ) ^ (2 * par_a.gamma / β - 1) *
        Complex.exp (Complex.I * ((a - b : ℝ) : ℂ) * (r : ℂ) / β)) t_a t_b q = 0 := by
  simpa [hξa, hξb, cpow_zero, mul_one] using
    mcTwoPtWard_ageingFinal_covariant F₀ hβ par_a par_b hδ hγ tag htb hτ hq

end MetaConformalWard

end Papers.arxiv_2305_18155

end
