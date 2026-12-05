module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Quadruple Inequalities:
Between Cauchy--Schwarz and Triangle", arXiv:2307.01361, https://arxiv.org/abs/2307.01361.
Original paper copyright (c) 2023-2026 Christof Schötz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2307_01361.ConvexConcave

import Mathlib.Analysis.Convex.Deriv
import Papers.arxiv_2307_01361.MechanicalCalc

/-!
# Parametric Upper Reduction Branch ($a \le c$)

This module formalizes the parametric functional shorthands $\ell_\tau$ and $F_\tau$ together with
the complete $a \le c$ branch of the $r$-eliminated parametric quadruple inequality for smooth
transformations $\tau \in \mathcal{S}_0^3$ from Christof Schötz, *Quadruple Inequalities: Between
Cauchy--Schwarz and Triangle* (`arXiv:2307.01361`).

For $\tau \in \mathcal{S}_0^3$, $a, b, c \ge 0$ with $a \le c$, and $s \in [-1, 1]$ satisfying
$(s + 1) c \le 2 a$, we establish
$\tau(a) - \tau(c) - \tau(|a - b|) + \tau_{\sqrt{}}(c^2 - 2 s c b + b^2) \le 2 b \tau'(a - s c)$
across the three sub-regimes $b \le a$ with $s c \le b$, $b \le a$ with $b \le s c$ (via the
directional derivative bound $\partial_b g + \partial_c g \le 0$), and $a \le b$.

## Main declarations

* Parametric functional shorthands: `paramLHS`, `paramLHS_def`, `paramLHS_apply`,
  `paramDiff`, `paramDiff_def`, `paramDiff_apply`.
* Regime $c \ge a \ge b \ge s c$: `IsZeroSmoothConvexConcaveDeriv.param_le_of_le_of_mul_le`,
  `IsZeroSmoothConvexConcaveDeriv.param_abs_le_of_le_of_mul_le`.
* Directional derivative bound and regime $c \ge a \ge b$, $b \le s c$:
  `IsZeroSmoothConvexConcaveDeriv.gbcs_deriv_sum_nonpos`,
  `IsZeroSmoothConvexConcaveDeriv.hasDerivAt_gbcs_diag`,
  `IsZeroSmoothConvexConcaveDeriv.gbcs_nonpos`,
  `IsZeroSmoothConvexConcaveDeriv.param_le_of_le_of_le_mul`,
  `IsZeroSmoothConvexConcaveDeriv.param_abs_le_of_le_of_le_mul`.
* Regime $c \ge a$, $a \le b$ and combined $a \le c$ branch:
  `IsZeroSmoothConvexConcaveDeriv.param_le_of_le_of_le_right`,
  `IsZeroSmoothConvexConcaveDeriv.param_abs_le_of_le_of_le_right`,
  `IsZeroSmoothConvexConcaveDeriv.param_abs_le_of_le_right`.

## Source correspondence

* Parametric shorthands $\ell_\tau$ and $F_\tau$ (`proof.tex:131–136`): `paramLHS`,
  `paramDiff`.
* `\label{lmm:param:reduicGaGbGsc}` (`proof.tex:327–398`):
  `IsZeroSmoothConvexConcaveDeriv.param_le_of_le_of_mul_le`,
  `IsZeroSmoothConvexConcaveDeriv.param_abs_le_of_le_of_mul_le`.
* `\label{lmm:gbcs}` (`proof.tex:449–522`):
  `IsZeroSmoothConvexConcaveDeriv.gbcs_deriv_sum_nonpos`,
  `IsZeroSmoothConvexConcaveDeriv.hasDerivAt_gbcs_diag`,
  `IsZeroSmoothConvexConcaveDeriv.gbcs_nonpos`.
* `\label{lmm:param:reduicGaGbLsc}` (`proof.tex:405–445`):
  `IsZeroSmoothConvexConcaveDeriv.param_le_of_le_of_le_mul`,
  `IsZeroSmoothConvexConcaveDeriv.param_abs_le_of_le_of_le_mul`.
* `\label{lmm:param:reduicGaLb}` (`proof.tex:528–576`, where `proof.tex:534` writes $\tau(a - b)$
  for $\tau(b - a) = \tau(|a - b|)$ under $a \le b$, matching `proof.tex:85, 544`):
  `IsZeroSmoothConvexConcaveDeriv.param_le_of_le_of_le_right`,
  `IsZeroSmoothConvexConcaveDeriv.param_abs_le_of_le_of_le_right`,
  `IsZeroSmoothConvexConcaveDeriv.param_abs_le_of_le_right`.

## Formalization Notes

* In the proof of `\label{lmm:gbcs}` (`proof.tex`, lines 478 and
  483), the intermediate bound $f(b, c, s)$ inherits the extraneous factor $c$ on two
  first-derivative terms from `\label{mech:17}` (`auxiliary.tex`, lines 1019–1033), whereas
  $h(u, c) = c f(c - u, c, s_{\min})$ (`proof.tex`, lines 508–511) and the conclusion
  $\partial_b g(b, c, s) + \partial_c g(b, c, s) \le 0$ (`proof.tex`, line 459) use the repaired
  bound without the extraneous factor $c$ (`mech_seventeen` in
  `Papers.arxiv_2307_01361.MechanicalCalc`). The statement of `\label{lmm:gbcs}` holds unchanged.
-/

public section

namespace Papers.arxiv_2307_01361

open Filter Set
open scoped Topology

/-! ### Parametric functional shorthands -/

/-- Parametric left-hand side
$\ell_\tau(a, b, c, r, s) = \tau(a) - \tau(c) - \tau_{\sqrt{}}(a^2 - 2 r a b + b^2) +
\tau_{\sqrt{}}(c^2 - 2 s c b + b^2)$. -/
noncomputable def paramLHS (τ : ℝ → ℝ) (a b c r s : ℝ) : ℝ :=
  τ a - τ c - sqrtComp τ (a ^ 2 - 2 * r * a * b + b ^ 2) +
    sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2)

theorem paramLHS_def (τ : ℝ → ℝ) (a b c r s : ℝ) :
    paramLHS τ a b c r s = τ a - τ c - sqrtComp τ (a ^ 2 - 2 * r * a * b + b ^ 2) +
      sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) := by rfl

@[simp, grind =]
theorem paramLHS_apply (τ : ℝ → ℝ) (a b c r s : ℝ) :
    paramLHS τ a b c r s = τ a - τ c - sqrtComp τ (a ^ 2 - 2 * r * a * b + b ^ 2) +
      sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) := by rfl

/-- Parametric difference functional
$F_\tau(a, b, c, r, s) = \ell_\tau(a, b, c, r, s) - 2 b \tau'(r a - s c)$, where $\tau'$ is the
right-extended derivative `derivWithin τ (Set.Ici 0)`. -/
noncomputable def paramDiff (τ : ℝ → ℝ) (a b c r s : ℝ) : ℝ :=
  paramLHS τ a b c r s - 2 * b * derivWithin τ (Set.Ici 0) (r * a - s * c)

theorem paramDiff_def (τ : ℝ → ℝ) (a b c r s : ℝ) :
    paramDiff τ a b c r s =
      paramLHS τ a b c r s - 2 * b * derivWithin τ (Set.Ici 0) (r * a - s * c) := by rfl

@[simp, grind =]
theorem paramDiff_apply (τ : ℝ → ℝ) (a b c r s : ℝ) :
    paramDiff τ a b c r s =
      paramLHS τ a b c r s - 2 * b * derivWithin τ (Set.Ici 0) (r * a - s * c) := by rfl

/-! ### Private calculus and quadratic helpers -/

private lemma apply_le_of_hasDerivAt_nonpos {φ φ' : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn φ (Set.Icc u v))
    (hderiv : ∀ x ∈ Set.Ioo u v, HasDerivAt φ (φ' x) x)
    (hnonpos : ∀ x ∈ Set.Ioo u v, φ' x ≤ 0) :
    φ v ≤ φ u := by
  have hanti : AntitoneOn φ (Set.Icc u v) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u v) hcont
      (fun x hx ↦ (hderiv x (by simpa only [interior_Icc] using hx)).hasDerivWithinAt)
      (fun x hx ↦ hnonpos x (by simpa only [interior_Icc] using hx))
  exact hanti ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv

private lemma continuousOn_Icc_of_nonneg {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0))
    {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (h : ∀ x ∈ Set.Icc a b, 0 ≤ f x) :
    ContinuousOn (fun x ↦ g (f x)) (Set.Icc a b) :=
  hg.comp hf.continuousOn h

private lemma hasDerivAt_comp_eval {f g : ℝ → ℝ} {x y f' g' : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' y) (hy : f x = y) :
    HasDerivAt (fun z ↦ g (f z)) (g' * f') x := by
  rw [← hy] at hg
  exact hg.comp x hf

private lemma hasDerivAt_sub_right (x d : ℝ) : HasDerivAt (fun z ↦ z - d) 1 x := by
  simpa only [Pi.sub_def, id_eq, sub_zero] using (hasDerivAt_id x).sub (hasDerivAt_const x d)

private lemma hasDerivAt_add_right (x d : ℝ) : HasDerivAt (fun z ↦ z + d) 1 x := by
  simpa only [Pi.add_def, id_eq, add_zero] using (hasDerivAt_id x).add (hasDerivAt_const x d)

private lemma hasDerivAt_two_mul_const (x k : ℝ) : HasDerivAt (fun z ↦ 2 * z * k) (2 * k) x :=
  (((hasDerivAt_id x).const_mul 2).mul_const k).congr_deriv (by ring)

private lemma hasDerivAt_tau_of_pos {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ)
    {x : ℝ} (hx : 0 < x) : HasDerivAt τ (derivWithin τ (Set.Ici 0) x) x := by
  rw [hτ.derivWithin_eq_deriv hx]; exact (hτ.differentiableAt hx).hasDerivAt

private lemma hasDerivAt_derivWithin_of_pos {τ : ℝ → ℝ}
    (hτ : IsSmoothConvexConcaveDeriv 2 τ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (derivWithin τ (Set.Ici 0)) (iteratedDerivWithin 2 τ (Set.Ici 0) x) x := by
  have hdiff1 : DifferentiableOn ℝ (derivWithin τ (Set.Ici 0)) (Set.Ici 0) := by
    simpa only [iteratedDerivWithin_one] using
      hτ.contDiffOn.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
        (uniqueDiffOn_Ici 0)
  have h := ((hdiff1 x hx.le).differentiableAt (Ici_mem_nhds hx)).hasDerivAt
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx)] at h
  have hi2 : iteratedDerivWithin 2 τ (Set.Ici 0) x =
      derivWithin (derivWithin τ (Set.Ici 0)) (Set.Ici 0) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  rwa [hi2]

private lemma quad_nonneg_of_le_one {b c s : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hs1 : s ≤ 1) :
    0 ≤ c ^ 2 - 2 * s * c * b + b ^ 2 := by
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  rw [show c ^ 2 - 2 * s * c * b + b ^ 2 = (c - b) ^ 2 + 2 * (1 - s) * c * b by ring]
  positivity

private lemma quad_pos_of_pos_of_lt_one {b c s : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hs1 : s < 1) :
    0 < c ^ 2 - 2 * s * c * b + b ^ 2 := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  rw [show c ^ 2 - 2 * s * c * b + b ^ 2 = (c - b) ^ 2 + 2 * (1 - s) * c * b by ring]
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp [hc]
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)

private lemma hasDerivAt_sqrtComp_quad {τ : ℝ → ℝ} (hτ : IsZeroConvexConcaveDeriv τ)
    {x c s : ℝ} (hx : 0 ≤ x) (hc : 0 < c) (hs1 : s < 1) :
    HasDerivAt (fun z ↦ sqrtComp τ (c ^ 2 - 2 * s * c * z + z ^ 2))
      (2 * (x - s * c) * deriv (sqrtComp τ) (c ^ 2 - 2 * s * c * x + x ^ 2)) x := by
  have hq_pos : 0 < c ^ 2 - 2 * s * c * x + x ^ 2 := quad_pos_of_pos_of_lt_one hx hc hs1
  have hlin : HasDerivAt (fun z : ℝ ↦ 2 * s * c * z) (2 * s * c) x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (2 * s * c)
  have hinner : HasDerivAt (fun z : ℝ ↦ c ^ 2 - 2 * s * c * z + z ^ 2) (2 * (x - s * c)) x :=
    (((hasDerivAt_const x (c ^ 2)).sub hlin).add (hasDerivAt_pow 2 x)).congr_deriv (by ring)
  exact (hasDerivAt_comp_eval hinner (hτ.differentiableAt_sqrtComp hq_pos).hasDerivAt
    rfl).congr_deriv (by ring)

private lemma param_le_amin_of_le_mul {τ : ℝ → ℝ} (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ)
    {a b c s : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hs : s ∈ Set.Icc (-1) 1) (hs_lt : s < 1)
    (hsac : (s + 1) * c ≤ 2 * a) (hbsc : b ≤ s * c) :
    τ a - τ c - τ (a - b) + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) -
        2 * b * derivWithin τ (Set.Ici 0) (a - s * c) ≤
      τ ((1 + s) * c / 2) - τ c - τ ((1 + s) * c / 2 - b) +
        sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) -
        2 * b * derivWithin τ (Set.Ici 0) ((1 - s) * c / 2) := by
  have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
  have hs2 : IsSmoothConvexConcaveDeriv 2 τ := hτ.isSmoothConvexConcaveDeriv.of_le (by norm_num)
  let amin : ℝ := (1 + s) * c / 2
  have hamin_nn : 0 ≤ amin := div_nonneg (mul_nonneg (by linarith [hs.1]) hc.le) zero_le_two
  have hamin_le : amin ≤ a := by dsimp [amin]; linarith
  have hv_pos : 0 < (1 - s) * c / 2 := div_pos (mul_pos (sub_pos.mpr hs_lt) hc) zero_lt_two
  have hamin_sc : amin - s * c = (1 - s) * c / 2 := by dsimp [amin]; ring
  let f : ℝ → ℝ := fun x ↦
    τ x - τ c - τ (x - b) + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) -
      2 * b * derivWithin τ (Set.Ici 0) (x - s * c)
  have hf_cont : ContinuousOn f (Set.Icc amin a) := by
    have hc1 := continuousOn_Icc_of_nonneg hcc.continuousOn (by fun_prop)
      (a := amin) (b := a) fun _ hx ↦ hamin_nn.trans hx.1
    have hc2 := continuousOn_Icc_of_nonneg hcc.continuousOn (by fun_prop)
      (a := amin) (b := a) fun x hx ↦ show 0 ≤ x - b by linarith [hx.1]
    have hc3 := continuousOn_Icc_of_nonneg hcc.continuousOn_derivWithin (by fun_prop)
      (a := amin) (b := a) fun x hx ↦ show 0 ≤ x - s * c by linarith [hx.1]
    exact (((hc1.sub continuousOn_const).sub hc2).add continuousOn_const).sub
      (continuousOn_const.mul hc3)
  have hf_step : f a ≤ f amin := by
    refine apply_le_of_hasDerivAt_nonpos hamin_le hf_cont
      (φ' := fun x ↦ derivWithin τ (Set.Ici 0) x - derivWithin τ (Set.Ici 0) (x - b) -
        2 * b * iteratedDerivWithin 2 τ (Set.Ici 0) (x - s * c)) ?_ ?_
    · intro x hx
      have hxsc_pos : 0 < x - s * c := by linarith [hx.1]
      have hd1 := (hasDerivAt_tau_of_pos hcc (by linarith : 0 < x)).sub_const (τ c)
      have hd2 := (hasDerivAt_comp_eval (hasDerivAt_sub_right x b)
        (hasDerivAt_tau_of_pos hcc (by linarith : 0 < x - b)) rfl).congr_deriv (mul_one _)
      have hd3 := ((hasDerivAt_comp_eval (hasDerivAt_sub_right x (s * c))
        (hasDerivAt_derivWithin_of_pos hs2 hxsc_pos) rfl).congr_deriv (mul_one _)).const_mul (2 * b)
      exact ((hd1.sub hd2).add_const (sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2))).sub hd3
    · intro x hx
      have hxsc_pos : 0 < x - s * c := by linarith [hx.1]
      exact mech_nine hτ (by linarith) hb hc.le hs hbsc (by linarith)
  dsimp only [f] at hf_step
  rwa [hamin_sc] at hf_step

private lemma param_uv_antitone_step {τ : ℝ → ℝ} (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ)
    {u₀ u v q : ℝ} (hu₀ : 0 ≤ u₀) (hle : u₀ ≤ u) (hv : 0 < v) (hq : 0 ≤ q)
    (hmech : ∀ t ∈ Set.Ioo u₀ u,
      derivWithin τ (Set.Ici 0) t - derivWithin τ (Set.Ici 0) (t + v) +
        4 * v * deriv (sqrtComp τ) (4 * t * v + q) - 2 * derivWithin τ (Set.Ici 0) v ≤ 0) :
    τ u - τ (u + v) + sqrtComp τ (4 * u * v + q) - 2 * u * derivWithin τ (Set.Ici 0) v ≤
      τ u₀ - τ (u₀ + v) + sqrtComp τ (4 * u₀ * v + q) -
        2 * u₀ * derivWithin τ (Set.Ici 0) v := by
  have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
  have hzc : IsZeroConvexConcaveDeriv τ := hτ.isZeroConvexConcaveDeriv
  let ψ : ℝ → ℝ := fun t ↦
    τ t - τ (t + v) + sqrtComp τ (4 * t * v + q) - 2 * t * derivWithin τ (Set.Ici 0) v
  have hcont : ContinuousOn ψ (Set.Icc u₀ u) := by
    have hc1 := continuousOn_Icc_of_nonneg hcc.continuousOn (by fun_prop)
      (a := u₀) (b := u) fun _ ht ↦ hu₀.trans ht.1
    have hc2 := continuousOn_Icc_of_nonneg hcc.continuousOn (by fun_prop)
      (a := u₀) (b := u) fun t ht ↦ add_nonneg (hu₀.trans ht.1) hv.le
    have hc3 := continuousOn_Icc_of_nonneg hzc.continuousOn_sqrtComp (by fun_prop)
      (a := u₀) (b := u) fun t ht ↦
        add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hu₀.trans ht.1)) hv.le) hq
    exact ((hc1.sub hc2).add hc3).sub (by fun_prop : Continuous _).continuousOn
  refine apply_le_of_hasDerivAt_nonpos hle hcont
    (φ' := fun t ↦ derivWithin τ (Set.Ici 0) t - derivWithin τ (Set.Ici 0) (t + v) +
      4 * v * deriv (sqrtComp τ) (4 * t * v + q) - 2 * derivWithin τ (Set.Ici 0) v) ?_ hmech
  intro t ht
  have ht_pos : 0 < t := lt_of_le_of_lt hu₀ ht.1
  have hq_pos : 0 < 4 * t * v + q :=
    add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num) ht_pos) hv) hq
  have hd1 := hasDerivAt_tau_of_pos hcc ht_pos
  have hd2 := (hasDerivAt_comp_eval (hasDerivAt_add_right t v)
    (hasDerivAt_tau_of_pos hcc (add_pos ht_pos hv)) rfl).congr_deriv (mul_one _)
  have hlin : HasDerivAt (fun z : ℝ ↦ 4 * z * v + q) (4 * v) t := by
    simpa only [Pi.add_def, id_eq] using
      ((((hasDerivAt_id t).const_mul 4).mul_const v).add
        (hasDerivAt_const t q)).congr_deriv (by ring)
  have hd3 := (hasDerivAt_comp_eval hlin (hzc.differentiableAt_sqrtComp hq_pos).hasDerivAt
    rfl).congr_deriv (mul_comm _ _)
  exact ((hd1.sub hd2).add hd3).sub (hasDerivAt_two_mul_const t (derivWithin τ (Set.Ici 0) v))

/-! ### Regime $c \ge a \ge b \ge s c$ -/

/-- Parametric upper reduction in the regime $c \ge a \ge b \ge s c$: for
$\tau \in \mathcal{S}_0^3$, $a, b, c \ge 0$, and $s \in [-1, 1]$ with $(s + 1) c \le 2 a$,
$a \le c$, $b \le a$, and $s c \le b$,
$\tau(a) - \tau(c) - \tau(a - b) + \tau_{\sqrt{}}(c^2 - 2 s c b + b^2) \le 2 b \tau'(a - s c)$. -/
theorem IsZeroSmoothConvexConcaveDeriv.param_le_of_le_of_mul_le {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : s ∈ Set.Icc (-1) 1)
    (hsac : (s + 1) * c ≤ 2 * a) (hac : a ≤ c) (hba : b ≤ a) (hscb : s * c ≤ b) :
    τ a - τ c - τ (a - b) + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
      2 * b * derivWithin τ (Set.Ici 0) (a - s * c) := by
  have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
  have hzc : IsZeroConvexConcaveDeriv τ := hτ.isZeroConvexConcaveDeriv
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [le_antisymm hac ha, le_antisymm (hba.trans hac) hb]; simp [hτ.map_zero]
  · rcases hs.2.eq_or_lt with rfl | hs_lt
    · have ha_eq : a = c := le_antisymm hac (by linarith)
      rw [ha_eq, le_antisymm (hba.trans_eq ha_eq) (by linarith),
        show c ^ 2 - 2 * 1 * c * c + c ^ 2 = 0 by ring, sqrtComp_zero, one_mul]
      simp only [sub_self, hτ.map_zero, zero_add]
      exact mul_nonneg (by positivity) (hcc.derivWithin_nonneg le_rfl)
    · let bmin : ℝ := max 0 (s * c)
      have hbmin_nn : 0 ≤ bmin := le_max_left 0 (s * c)
      have hbmin_le : bmin ≤ b := max_le hb hscb
      let f : ℝ → ℝ := fun x ↦
        τ a - τ c - τ (a - x) + sqrtComp τ (c ^ 2 - 2 * s * c * x + x ^ 2) -
          2 * x * derivWithin τ (Set.Ici 0) (a - s * c)
      have hf_cont : ContinuousOn f (Set.Icc bmin b) := by
        have hc_sub := continuousOn_Icc_of_nonneg hcc.continuousOn (by fun_prop)
          (a := bmin) (b := b) fun x hx ↦ show 0 ≤ a - x by linarith [hx.2]
        have hc_sq := continuousOn_Icc_of_nonneg hzc.continuousOn_sqrtComp (by fun_prop)
          (a := bmin) (b := b) fun _ hx ↦
            quad_nonneg_of_le_one (hbmin_nn.trans hx.1) hc_pos.le hs_lt.le
        exact ((continuousOn_const.sub hc_sub).add hc_sq).sub
          (by fun_prop : Continuous _).continuousOn
      have hf_step : f b ≤ f bmin := by
        refine apply_le_of_hasDerivAt_nonpos hbmin_le hf_cont
          (φ' := fun x ↦ derivWithin τ (Set.Ici 0) (a - x) +
            2 * (x - s * c) * deriv (sqrtComp τ) (c ^ 2 - 2 * s * c * x + x ^ 2) -
            2 * derivWithin τ (Set.Ici 0) (a - s * c)) ?_ ?_
        · intro x hx
          have hlin : HasDerivAt (fun z : ℝ ↦ a - z) (-1) x := by
            simpa only [Pi.sub_def, id_eq, zero_sub] using
              (hasDerivAt_const x a).sub (hasDerivAt_id x)
          have hd_sub := (hasDerivAt_comp_eval hlin
            (hasDerivAt_tau_of_pos hcc (by linarith [hx.2])) rfl).congr_deriv (mul_neg_one _)
          have hd1 : HasDerivAt (fun z ↦ τ a - τ c - τ (a - z))
              (derivWithin τ (Set.Ici 0) (a - x)) x :=
            ((hasDerivAt_const x (τ a - τ c)).sub hd_sub).congr_deriv (by ring)
          have hd2 := hasDerivAt_sqrtComp_quad hzc (hbmin_nn.trans hx.1.le) hc_pos hs_lt
          exact (hd1.add hd2).sub
            (hasDerivAt_two_mul_const x (derivWithin τ (Set.Ici 0) (a - s * c)))
        · intro x hx
          exact mech_three hτ ha (hbmin_nn.trans hx.1.le) hc_pos.le hs
            ((le_max_right 0 (s * c)).trans hx.1.le) (hx.2.le.trans hba)
      rcases le_or_gt s 0 with hs_nonpos | hs_pos
      · rw [show bmin = 0 from max_eq_left (mul_nonpos_of_nonpos_of_nonneg hs_nonpos hc_pos.le)]
          at hf_step
        have hf0 : f 0 = 0 := by
          dsimp only [f]
          rw [sub_zero, show c ^ 2 - 2 * s * c * 0 + 0 ^ 2 = c ^ 2 by ring,
            sqrtComp_sq_of_nonneg τ hc_pos.le]; ring
        rw [hf0] at hf_step; dsimp only [f] at hf_step; linarith
      · have hsc_pos : 0 < s * c := mul_pos hs_pos hc_pos
        rw [show bmin = s * c from max_eq_right hsc_pos.le] at hf_step
        have hg_step := param_le_amin_of_le_mul hτ hsc_pos.le hc_pos hs hs_lt hsac le_rfl
        let u : ℝ := (1 + s) * c / 2
        let v : ℝ := (1 - s) * c / 2
        have hv_pos : 0 < v := div_pos (mul_pos (sub_pos.mpr hs_lt) hc_pos) zero_lt_two
        have huv := param_uv_antitone_step hτ hv_pos.le (show v ≤ u by dsimp [u, v]; linarith)
          hv_pos le_rfl fun t ht ↦ by
            simpa only [add_zero] using mech_five hτ (hv_pos.trans ht.1).le hv_pos.le ht.1.le
        rw [add_zero, add_zero, show 4 * v * v = (2 * v) ^ 2 by ring,
          show v + v = 2 * v by ring, sqrtComp_sq_of_nonneg τ (by positivity),
          show u + v = c by dsimp [u, v]; ring,
          show 4 * u * v = c ^ 2 - 2 * s * c * (s * c) + (s * c) ^ 2 by dsimp [u, v]; ring] at huv
        have hlin_uv : 2 * u * derivWithin τ (Set.Ici 0) v - 2 * v * derivWithin τ (Set.Ici 0) v =
            2 * (s * c) * derivWithin τ (Set.Ici 0) v := by dsimp [u, v]; ring
        have hsub_uv : (1 + s) * c / 2 - s * c = v := by dsimp [v]; ring
        rw [hsub_uv] at hg_step
        dsimp only [f] at hf_step; linarith

/-- Absolute-difference form of `param_le_of_le_of_mul_le`: for $\tau \in \mathcal{S}_0^3$,
$a, b, c \ge 0$, and $s \in [-1, 1]$ with $(s + 1) c \le 2 a$, $a \le c$, $b \le a$, and
$s c \le b$,
$\tau(a) - \tau(c) - \tau(|a - b|) + \tau_{\sqrt{}}(c^2 - 2 s c b + b^2) \le 2 b \tau'(a - s c)$. -/
theorem IsZeroSmoothConvexConcaveDeriv.param_abs_le_of_le_of_mul_le {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : s ∈ Set.Icc (-1) 1)
    (hsac : (s + 1) * c ≤ 2 * a) (hac : a ≤ c) (hba : b ≤ a) (hscb : s * c ≤ b) :
    τ a - τ c - τ |a - b| + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
      2 * b * derivWithin τ (Set.Ici 0) (a - s * c) := by
  rw [abs_of_nonneg (sub_nonneg.mpr hba)]
  exact hτ.param_le_of_le_of_mul_le ha hb hc hs hsac hac hba hscb

/-! ### Directional derivative bound and regime $c \ge a \ge b$, $b \le s c$ -/

private lemma gbcs_endpoint_nonpos {τ : ℝ → ℝ} (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ)
    {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hbc : b < c) :
    (1 - b / c) / 2 * derivWithin τ (Set.Ici 0) (c - b) +
        2 * (1 - b / c) * (b + c) * deriv (sqrtComp τ) ((c - b) ^ 2) -
        2 * derivWithin τ (Set.Ici 0) ((1 - b / c) * c / 2) -
        (1 - b / c) / 2 * derivWithin τ (Set.Ici 0) c -
        b * (1 - b / c) * iteratedDerivWithin 2 τ (Set.Ici 0) ((c - b) / 2) ≤ 0 := by
  have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
  have hzc : IsZeroConvexConcaveDeriv τ := hτ.isZeroConvexConcaveDeriv
  have hs2 : IsSmoothConvexConcaveDeriv 2 τ := hτ.isSmoothConvexConcaveDeriv.of_le (by norm_num)
  let u : ℝ := c - b
  have hu_pos : 0 < u := sub_pos.mpr hbc
  have huc : u ≤ c := by dsimp [u]; linarith
  let h : ℝ → ℝ := fun z ↦
    (4 * z - u) / 2 * derivWithin τ (Set.Ici 0) u -
      2 * z * derivWithin τ (Set.Ici 0) (u / 2) -
      (u / 2) * derivWithin τ (Set.Ici 0) z -
      (z - u) * u * iteratedDerivWithin 2 τ (Set.Ici 0) (u / 2)
  have hh_cont : ContinuousOn h (Set.Icc u c) := by
    have hc_d := continuousOn_Icc_of_nonneg hcc.continuousOn_derivWithin (by fun_prop)
      (a := u) (b := c) fun _ hz ↦ hu_pos.le.trans hz.1
    exact (((by fun_prop : Continuous _).continuousOn.sub
      (by fun_prop : Continuous _).continuousOn).sub (continuousOn_const.mul hc_d)).sub
      (by fun_prop : Continuous _).continuousOn
  have hh_step : h c ≤ h u := by
    refine apply_le_of_hasDerivAt_nonpos huc hh_cont
      (φ' := fun z ↦ 2 * derivWithin τ (Set.Ici 0) u -
        2 * derivWithin τ (Set.Ici 0) (u / 2) -
        (u / 2) * iteratedDerivWithin 2 τ (Set.Ici 0) z -
        u * iteratedDerivWithin 2 τ (Set.Ici 0) (u / 2)) ?_ ?_
    · intro z hz
      have hd1 : HasDerivAt (fun w ↦ (4 * w - u) / 2 * derivWithin τ (Set.Ici 0) u)
          (2 * derivWithin τ (Set.Ici 0) u) z :=
        ((((hasDerivAt_sub_right (4 * z) u).comp z
          (((hasDerivAt_id z).const_mul 4).congr_deriv (mul_one 4))).div_const 2).mul_const
          (derivWithin τ (Set.Ici 0) u)).congr_deriv (by ring)
      have hd2 := hasDerivAt_two_mul_const z (derivWithin τ (Set.Ici 0) (u / 2))
      have hd3 := (hasDerivAt_derivWithin_of_pos hs2 (hu_pos.trans hz.1)).const_mul (u / 2)
      have hd4 : HasDerivAt
          (fun w ↦ (w - u) * u * iteratedDerivWithin 2 τ (Set.Ici 0) (u / 2))
          (u * iteratedDerivWithin 2 τ (Set.Ici 0) (u / 2)) z :=
        (((hasDerivAt_sub_right z u).mul_const u).mul_const
          (iteratedDerivWithin 2 τ (Set.Ici 0) (u / 2))).congr_deriv (by ring)
      exact ((hd1.sub hd2).sub hd3).sub hd4
    · intro z hz
      exact mech_fifteen hτ hu_pos.le (hu_pos.trans hz.1).le
  have hh_u : h u ≤ 0 := by have := mech_sixteen hτ hu_pos.le; dsimp only [h]; linarith
  refine nonpos_of_mul_nonpos_right ?_ hc
  have hd_sq : deriv (sqrtComp τ) (u ^ 2) = derivWithin τ (Set.Ici 0) u / (2 * u) := by
    rw [hzc.deriv_sqrtComp_eq_derivWithin (sq_pos_of_pos hu_pos), Real.sqrt_sq hu_pos.le]
  have hc_eq : c * ((1 - b / c) / 2 * derivWithin τ (Set.Ici 0) (c - b) +
        2 * (1 - b / c) * (b + c) * deriv (sqrtComp τ) ((c - b) ^ 2) -
        2 * derivWithin τ (Set.Ici 0) ((1 - b / c) * c / 2) -
        (1 - b / c) / 2 * derivWithin τ (Set.Ici 0) c -
        b * (1 - b / c) * iteratedDerivWithin 2 τ (Set.Ici 0) ((c - b) / 2)) = h c := by
    have h1bc : (1 - b / c) * c = u := by dsimp [u]; field_simp [hc.ne']
    rw [show c - b = u from rfl, hd_sq, h1bc]
    dsimp only [h]
    rw [show b = c - u by dsimp [u]; ring]
    field_simp [hc.ne', hu_pos.ne']; ring
  rw [hc_eq]; exact hh_step.trans hh_u

/-- Nonpositivity of $\partial_b g(b, c, s) + \partial_c g(b, c, s)$ for
$g(b, c, s) = \tau(\frac{1 + s}{2} c) - \tau(c) - \tau(\frac{1 + s}{2} c - b) +
\tau_{\sqrt{}}(c^2 - 2 s c b + b^2) - 2 b \tau'(\frac{1 - s}{2} c)$ when
$\tau \in \mathcal{S}_0^3$, $b, c \ge 0$, $s \in [-1, 1]$, and $b \le s c$. -/
theorem IsZeroSmoothConvexConcaveDeriv.gbcs_deriv_sum_nonpos {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {b c s : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : s ∈ Set.Icc (-1) 1) (hbsc : b ≤ s * c) :
    (1 - s) / 2 * derivWithin τ (Set.Ici 0) ((1 + s) * c / 2 - b) +
        2 * (1 - s) * (b + c) * deriv (sqrtComp τ) (c ^ 2 - 2 * s * c * b + b ^ 2) -
        2 * derivWithin τ (Set.Ici 0) ((1 - s) * c / 2) +
        (1 + s) / 2 * derivWithin τ (Set.Ici 0) ((1 + s) * c / 2) -
        derivWithin τ (Set.Ici 0) c -
        b * (1 - s) * iteratedDerivWithin 2 τ (Set.Ici 0) ((1 - s) * c / 2) ≤ 0 := by
  have hm17 := mech_seventeen hτ hb hc hs hbsc
  have hd0 : 0 ≤ derivWithin τ (Set.Ici 0) 0 := hτ.isConvexConcaveDeriv.derivWithin_nonneg le_rfl
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [le_antisymm (by simpa using hbsc) hb] at hm17 ⊢
    simp only [sub_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_mul, zero_div] at hm17 ⊢
    linarith
  · rcases hs.2.eq_or_lt with rfl | hs_lt
    · simp only [sub_self, zero_div, zero_mul, mul_zero, add_zero] at hm17 ⊢; linarith
    · have hbc_lt : b < c := hbsc.trans_lt (by nlinarith)
      have hb_div_le : b / c ≤ s := (div_le_iff₀ hc_pos).mpr hbsc
      have hden_pos : 0 < 1 - b / c := sub_pos.mpr ((div_lt_one hc_pos).mpr hbc_lt)
      let α : ℝ := (1 - s) / (1 - b / c)
      let β : ℝ := (s - b / c) / (1 - b / c)
      have hα_nn : 0 ≤ α := div_nonneg (sub_nonneg.mpr hs_lt.le) hden_pos.le
      have hβ_nn : 0 ≤ β := div_nonneg (sub_nonneg.mpr hb_div_le) hden_pos.le
      have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [hden_pos.ne']; ring
      have h1s_eq : 1 - s = α * (1 - b / c) := by dsimp [α]; field_simp [hden_pos.ne']
      have harg_eq : α * ((1 - b / c) * c / 2) + β * 0 = (1 - s) * c / 2 := by
        rw [h1s_eq]; ring
      have hconc := hτ.isConvexConcaveDeriv.concaveOn_derivWithin.2
        (Set.mem_Ici.mpr (show 0 ≤ (1 - b / c) * c / 2 by positivity))
        self_mem_Ici hα_nn hβ_nn hαβ
      simp only [smul_eq_mul, harg_eq] at hconc
      have hα_end := mul_nonpos_of_nonneg_of_nonpos hα_nn (gbcs_endpoint_nonpos hτ hb hc_pos hbc_lt)
      have hβ_end : 0 ≤ 2 * (β * derivWithin τ (Set.Ici 0) 0) :=
        mul_nonneg zero_le_two (mul_nonneg hβ_nn hd0)
      have hlin_id : (1 - s) / 2 * derivWithin τ (Set.Ici 0) (c - b) +
            2 * (1 - s) * (b + c) * deriv (sqrtComp τ) ((c - b) ^ 2) -
            (1 - s) / 2 * derivWithin τ (Set.Ici 0) c -
            b * (1 - s) * iteratedDerivWithin 2 τ (Set.Ici 0) ((c - b) / 2) =
          α * ((1 - b / c) / 2 * derivWithin τ (Set.Ici 0) (c - b) +
            2 * (1 - b / c) * (b + c) * deriv (sqrtComp τ) ((c - b) ^ 2) -
            (1 - b / c) / 2 * derivWithin τ (Set.Ici 0) c -
            b * (1 - b / c) * iteratedDerivWithin 2 τ (Set.Ici 0) ((c - b) / 2)) := by
        rw [h1s_eq]; ring
      linarith

/-- Directional derivative of
$t \mapsto g(b + t, c + t, s) = \tau(\frac{1 + s}{2}(c + t)) - \tau(c + t) -
\tau(\frac{1 + s}{2}(c + t) - (b + t)) + \tau_{\sqrt{}}((c + t)^2 - 2 s (c + t)(b + t) +
(b + t)^2) - 2 (b + t) \tau'(\frac{1 - s}{2}(c + t))$
at $t = 0$ for $\tau \in \mathcal{S}_0^3$, $b \ge 0$, $c > 0$, $s \in [-1, 1)$, and $b \le s c$. -/
theorem IsZeroSmoothConvexConcaveDeriv.hasDerivAt_gbcs_diag {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {b c s : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) (hs : s ∈ Set.Ico (-1) 1) (hbsc : b ≤ s * c) :
    HasDerivAt
      (fun t ↦
        τ ((1 + s) * (c + t) / 2) - τ (c + t) - τ ((1 + s) * (c + t) / 2 - (b + t)) +
          sqrtComp τ ((c + t) ^ 2 - 2 * s * (c + t) * (b + t) + (b + t) ^ 2) -
          2 * (b + t) * derivWithin τ (Set.Ici 0) ((1 - s) * (c + t) / 2))
      ((1 - s) / 2 * derivWithin τ (Set.Ici 0) ((1 + s) * c / 2 - b) +
        2 * (1 - s) * (b + c) * deriv (sqrtComp τ) (c ^ 2 - 2 * s * c * b + b ^ 2) -
        2 * derivWithin τ (Set.Ici 0) ((1 - s) * c / 2) +
        (1 + s) / 2 * derivWithin τ (Set.Ici 0) ((1 + s) * c / 2) -
        derivWithin τ (Set.Ici 0) c -
        b * (1 - s) * iteratedDerivWithin 2 τ (Set.Ici 0) ((1 - s) * c / 2))
      0 := by
  have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
  have hzc : IsZeroConvexConcaveDeriv τ := hτ.isZeroConvexConcaveDeriv
  have hs2 : IsSmoothConvexConcaveDeriv 2 τ := hτ.isSmoothConvexConcaveDeriv.of_le (by norm_num)
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
  have hv_pos : 0 < (1 - s) * c / 2 := by positivity
  have hsub_pos : 0 < (1 + s) * c / 2 - b := by linarith
  have hu_pos : 0 < (1 + s) * c / 2 := by linarith
  have hq_pos : 0 < c ^ 2 - 2 * s * c * b + b ^ 2 := quad_pos_of_pos_of_lt_one hb hc hs.2
  have hct : HasDerivAt (fun t : ℝ ↦ c + t) 1 0 := by
    simpa only [add_comm] using hasDerivAt_add_right 0 c
  have hbt : HasDerivAt (fun t : ℝ ↦ b + t) 1 0 := by
    simpa only [add_comm] using hasDerivAt_add_right 0 b
  have hd1 : HasDerivAt (fun t ↦ τ ((1 + s) * (c + t) / 2))
      ((1 + s) / 2 * derivWithin τ (Set.Ici 0) ((1 + s) * c / 2)) 0 :=
    (hasDerivAt_comp_eval ((hct.const_mul (1 + s)).div_const 2)
      (hasDerivAt_tau_of_pos hcc hu_pos) (by ring)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t ↦ τ (c + t)) (derivWithin τ (Set.Ici 0) c) 0 :=
    (hasDerivAt_comp_eval hct (hasDerivAt_tau_of_pos hcc hc) (add_zero c)).congr_deriv (mul_one _)
  have hsub_lin : HasDerivAt (fun t : ℝ ↦ (1 + s) * (c + t) / 2 - (b + t)) (-((1 - s) / 2)) 0 := by
    simpa only [Pi.sub_def] using
      (((hct.const_mul (1 + s)).div_const 2).sub hbt).congr_deriv (by ring)
  have hd3 : HasDerivAt (fun t ↦ τ ((1 + s) * (c + t) / 2 - (b + t)))
      (-((1 - s) / 2) * derivWithin τ (Set.Ici 0) ((1 + s) * c / 2 - b)) 0 :=
    (hasDerivAt_comp_eval hsub_lin (hasDerivAt_tau_of_pos hcc hsub_pos)
      (by ring)).congr_deriv (by ring)
  have hq_lin : HasDerivAt
      (fun t : ℝ ↦ (c + t) ^ 2 - 2 * s * (c + t) * (b + t) + (b + t) ^ 2)
      (2 * (1 - s) * (b + c)) 0 := by
    simpa only [Pi.sub_def, Pi.add_def, Pi.mul_def, Pi.pow_apply] using
      (((hct.pow 2).sub ((hct.const_mul (2 * s)).mul hbt)).add (hbt.pow 2)).congr_deriv (by ring)
  have hd4 : HasDerivAt
      (fun t ↦ sqrtComp τ ((c + t) ^ 2 - 2 * s * (c + t) * (b + t) + (b + t) ^ 2))
      (2 * (1 - s) * (b + c) * deriv (sqrtComp τ) (c ^ 2 - 2 * s * c * b + b ^ 2)) 0 :=
    (hasDerivAt_comp_eval hq_lin (hzc.differentiableAt_sqrtComp hq_pos).hasDerivAt
      (by ring)).congr_deriv (by ring)
  have hv_d : HasDerivAt (fun t ↦ derivWithin τ (Set.Ici 0) ((1 - s) * (c + t) / 2))
      ((1 - s) / 2 * iteratedDerivWithin 2 τ (Set.Ici 0) ((1 - s) * c / 2)) 0 :=
    (hasDerivAt_comp_eval ((hct.const_mul (1 - s)).div_const 2)
      (hasDerivAt_derivWithin_of_pos hs2 hv_pos) (by ring)).congr_deriv (by ring)
  have hd5 : HasDerivAt
      (fun t ↦ 2 * (b + t) * derivWithin τ (Set.Ici 0) ((1 - s) * (c + t) / 2))
      (2 * derivWithin τ (Set.Ici 0) ((1 - s) * c / 2) +
        b * (1 - s) * iteratedDerivWithin 2 τ (Set.Ici 0) ((1 - s) * c / 2)) 0 := by
    refine ((hbt.const_mul 2).mul hv_d).congr_deriv ?_
    rw [show (1 - s) * (c + 0) / 2 = (1 - s) * c / 2 by ring, add_zero]; ring
  exact ((((hd1.sub hd2).sub hd3).add hd4).sub hd5).congr_deriv (by ring)

/-- Nonpositivity of
$g(b, c, s) = \tau(\frac{1 + s}{2} c) - \tau(c) - \tau(\frac{1 + s}{2} c - b) +
\tau_{\sqrt{}}(c^2 - 2 s c b + b^2) - 2 b \tau'(\frac{1 - s}{2} c)$
for all $\tau \in \mathcal{S}_0^3$, $b, c \ge 0$, $s \in [-1, 1]$, and $b \le s c$. -/
theorem IsZeroSmoothConvexConcaveDeriv.gbcs_nonpos {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {b c s : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : s ∈ Set.Icc (-1) 1) (hbsc : b ≤ s * c) :
    τ ((1 + s) * c / 2) - τ c - τ ((1 + s) * c / 2 - b) +
        sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) -
        2 * b * derivWithin τ (Set.Ici 0) ((1 - s) * c / 2) ≤ 0 := by
  have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
  have hzc : IsZeroConvexConcaveDeriv τ := hτ.isZeroConvexConcaveDeriv
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [sub_zero, show c ^ 2 - 2 * s * c * 0 + 0 ^ 2 = c ^ 2 by ring,
      sqrtComp_sq_of_nonneg τ hc]; linarith
  · rcases hs.2.eq_or_lt with rfl | hs_lt
    · rw [show (1 + (1 : ℝ)) * c / 2 = c by ring, show (1 - (1 : ℝ)) * c / 2 = 0 by ring,
        show c ^ 2 - 2 * 1 * c * b + b ^ 2 = (c - b) ^ 2 by ring,
        sqrtComp_sq_of_nonneg τ (by linarith)]
      have hmul : 0 ≤ 2 * b * derivWithin τ (Set.Ici 0) 0 :=
        mul_nonneg (by positivity) (hcc.derivWithin_nonneg le_rfl)
      linarith
    · have hc_pos : 0 < c := hc.eq_or_lt.resolve_left (by rintro rfl; linarith)
      let u : ℝ := c - b
      have hu_nn : 0 ≤ u := by dsimp [u]; linarith [mul_le_of_le_one_left hc_pos.le hs_lt.le]
      have h1ps_nn : 0 ≤ 1 + s := by linarith [hs.1]
      have h1s_nn : 0 ≤ 1 - s := sub_nonneg.mpr hs_lt.le
      have ht_bsc : ∀ t ∈ Set.Icc 0 b, t ≤ s * (u + t) := fun t ht ↦ by
        dsimp [u]; linarith [mul_nonneg h1s_nn (sub_nonneg.mpr ht.2)]
      let H : ℝ → ℝ := fun t ↦
        τ ((1 + s) * (u + t) / 2) - τ (u + t) - τ ((1 + s) * (u + t) / 2 - t) +
          sqrtComp τ ((u + t) ^ 2 - 2 * s * (u + t) * t + t ^ 2) -
          2 * t * derivWithin τ (Set.Ici 0) ((1 - s) * (u + t) / 2)
      have hH_cont : ContinuousOn H (Set.Icc 0 b) := by
        have hc1 := continuousOn_Icc_of_nonneg hcc.continuousOn (by fun_prop) (a := 0) (b := b)
          fun t ht ↦ div_nonneg (mul_nonneg h1ps_nn (add_nonneg hu_nn ht.1)) zero_le_two
        have hc2 := continuousOn_Icc_of_nonneg hcc.continuousOn (by fun_prop) (a := 0) (b := b)
          fun t ht ↦ add_nonneg hu_nn ht.1
        have hc3 := continuousOn_Icc_of_nonneg hcc.continuousOn
          (by fun_prop : Continuous fun t : ℝ ↦ (1 + s) * (u + t) / 2 - t) (a := 0) (b := b)
          fun t ht ↦ show 0 ≤ (1 + s) * (u + t) / 2 - t by
            linarith [ht_bsc t ht,
              div_nonneg (mul_nonneg h1s_nn (add_nonneg hu_nn ht.1)) zero_le_two]
        have hc4 := continuousOn_Icc_of_nonneg hzc.continuousOn_sqrtComp (by fun_prop)
          (a := 0) (b := b) fun t ht ↦ quad_nonneg_of_le_one ht.1 (add_nonneg hu_nn ht.1) hs_lt.le
        have hc5 := continuousOn_Icc_of_nonneg hcc.continuousOn_derivWithin (by fun_prop)
          (a := 0) (b := b) fun t ht ↦
            div_nonneg (mul_nonneg h1s_nn (add_nonneg hu_nn ht.1)) zero_le_two
        exact (((hc1.sub hc2).sub hc3).add hc4).sub
          ((continuousOn_const.mul continuousOn_id).mul hc5)
      have hH_step : H b ≤ H 0 := by
        refine apply_le_of_hasDerivAt_nonpos hb_pos.le hH_cont
          (φ' := fun x ↦
            (1 - s) / 2 * derivWithin τ (Set.Ici 0) ((1 + s) * (u + x) / 2 - x) +
              2 * (1 - s) * (x + (u + x)) *
                deriv (sqrtComp τ) ((u + x) ^ 2 - 2 * s * (u + x) * x + x ^ 2) -
              2 * derivWithin τ (Set.Ici 0) ((1 - s) * (u + x) / 2) +
              (1 + s) / 2 * derivWithin τ (Set.Ici 0) ((1 + s) * (u + x) / 2) -
              derivWithin τ (Set.Ici 0) (u + x) -
              x * (1 - s) * iteratedDerivWithin 2 τ (Set.Ici 0) ((1 - s) * (u + x) / 2)) ?_ ?_
        · intro x hx
          have hdiag := hτ.hasDerivAt_gbcs_diag hx.1.le (add_pos_of_nonneg_of_pos hu_nn hx.1)
            ⟨hs.1, hs_lt⟩ (ht_bsc x ⟨hx.1.le, hx.2.le⟩)
          have hcomp := (hasDerivAt_comp_eval (hasDerivAt_sub_right x x) hdiag
            (sub_self x)).congr_deriv (mul_one _)
          refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
          dsimp only [H]
          rw [show x + (z - x) = z by ring, show u + x + (z - x) = u + z by ring]
        · intro x hx
          exact hτ.gbcs_deriv_sum_nonpos hx.1.le (add_nonneg hu_nn hx.1.le) hs
            (ht_bsc x ⟨hx.1.le, hx.2.le⟩)
      dsimp only [H] at hH_step
      rw [show u + b = c by dsimp [u]; ring,
        show (u + 0) ^ 2 - 2 * s * (u + 0) * 0 + 0 ^ 2 = u ^ 2 by ring,
        add_zero, sub_zero, sqrtComp_sq_of_nonneg τ hu_nn] at hH_step
      linarith

/-- Parametric upper reduction in the regime $c \ge a \ge b$ with $b \le s c$: for
$\tau \in \mathcal{S}_0^3$, $a, b, c \ge 0$, and $s \in [-1, 1]$ with $a \le c$,
$(s + 1) c \le 2 a$, $b \le a$, and $b \le s c$,
$\tau(a) - \tau(c) - \tau(a - b) + \tau_{\sqrt{}}(c^2 - 2 s c b + b^2) \le 2 b \tau'(a - s c)$. -/
theorem IsZeroSmoothConvexConcaveDeriv.param_le_of_le_of_le_mul {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : s ∈ Set.Icc (-1) 1)
    (hac : a ≤ c) (hsac : (s + 1) * c ≤ 2 * a) (hba : b ≤ a) (hbsc : b ≤ s * c) :
    τ a - τ c - τ (a - b) + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
      2 * b * derivWithin τ (Set.Ici 0) (a - s * c) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [le_antisymm hac ha, le_antisymm (hba.trans hac) hb]; simp [hτ.map_zero]
  · rcases hs.2.eq_or_lt with rfl | hs_lt
    · rw [le_antisymm hac (by linarith)]
      have hgb := hτ.gbcs_nonpos hb hc_pos.le hs hbsc
      rw [show (1 + (1 : ℝ)) * c / 2 = c by ring,
        show (1 - (1 : ℝ)) * c / 2 = c - 1 * c by ring] at hgb
      linarith
    · linarith [param_le_amin_of_le_mul hτ hb hc_pos hs hs_lt hsac hbsc,
        hτ.gbcs_nonpos hb hc_pos.le hs hbsc]

/-- Absolute-difference form of `param_le_of_le_of_le_mul`: for $\tau \in \mathcal{S}_0^3$,
$a, b, c \ge 0$, and $s \in [-1, 1]$ with $a \le c$, $(s + 1) c \le 2 a$, $b \le a$, and
$b \le s c$,
$\tau(a) - \tau(c) - \tau(|a - b|) + \tau_{\sqrt{}}(c^2 - 2 s c b + b^2) \le 2 b \tau'(a - s c)$. -/
theorem IsZeroSmoothConvexConcaveDeriv.param_abs_le_of_le_of_le_mul {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : s ∈ Set.Icc (-1) 1)
    (hac : a ≤ c) (hsac : (s + 1) * c ≤ 2 * a) (hba : b ≤ a) (hbsc : b ≤ s * c) :
    τ a - τ c - τ |a - b| + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
      2 * b * derivWithin τ (Set.Ici 0) (a - s * c) := by
  rw [abs_of_nonneg (sub_nonneg.mpr hba)]
  exact hτ.param_le_of_le_of_le_mul ha hb hc hs hac hsac hba hbsc

/-! ### Regime $c \ge a$ with $a \le b$ and combined $a \le c$ branch -/

/-- Parametric upper reduction in the regime $c \ge a$ with $a \le b$: for
$\tau \in \mathcal{S}_0^3$, $a, b, c \ge 0$, and $s \in [-1, 1]$ with $(s + 1) c \le 2 a$,
$a \le c$, and $a \le b$,
$\tau(a) - \tau(c) - \tau(b - a) + \tau_{\sqrt{}}(c^2 - 2 s c b + b^2) \le 2 b \tau'(a - s c)$. -/
theorem IsZeroSmoothConvexConcaveDeriv.param_le_of_le_of_le_right {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : s ∈ Set.Icc (-1) 1)
    (hsac : (s + 1) * c ≤ 2 * a) (hac : a ≤ c) (hab : a ≤ b) :
    τ a - τ c - τ (b - a) + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
      2 * b * derivWithin τ (Set.Ici 0) (a - s * c) := by
  have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
  have hzc : IsZeroConvexConcaveDeriv τ := hτ.isZeroConvexConcaveDeriv
  have hs2 : IsSmoothConvexConcaveDeriv 2 τ := hτ.isSmoothConvexConcaveDeriv.of_le (by norm_num)
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [le_antisymm hac ha, show 0 ^ 2 - 2 * s * 0 * b + b ^ 2 = b ^ 2 by ring,
      sqrtComp_sq_of_nonneg τ hb]
    simp only [sub_zero, mul_zero, sub_self, zero_sub, neg_add_cancel]
    exact mul_nonneg (by positivity) (hcc.derivWithin_nonneg le_rfl)
  · rcases hs.2.eq_or_lt with rfl | hs_lt
    · have ha_eq : a = c := le_antisymm hac (by linarith)
      rw [ha_eq, show c ^ 2 - 2 * 1 * c * b + b ^ 2 = (b - c) ^ 2 by ring,
        sqrtComp_sq_of_nonneg τ (sub_nonneg.mpr (ha_eq ▸ hab))]
      simp only [one_mul, sub_self, zero_sub, neg_add_cancel]
      exact mul_nonneg (by positivity) (hcc.derivWithin_nonneg le_rfl)
    · let f : ℝ → ℝ := fun x ↦
        τ a - τ c - τ (x - a) + sqrtComp τ (c ^ 2 - 2 * s * c * x + x ^ 2) -
          2 * x * derivWithin τ (Set.Ici 0) (a - s * c)
      have hf_cont : ContinuousOn f (Set.Icc a b) := by
        have hc_sub := continuousOn_Icc_of_nonneg hcc.continuousOn (by fun_prop)
          (a := a) (b := b) fun _ hx ↦ sub_nonneg.mpr hx.1
        have hc_sq := continuousOn_Icc_of_nonneg hzc.continuousOn_sqrtComp (by fun_prop)
          (a := a) (b := b) fun _ hx ↦ quad_nonneg_of_le_one (ha.trans hx.1) hc_pos.le hs_lt.le
        exact ((continuousOn_const.sub hc_sub).add hc_sq).sub
          (by fun_prop : Continuous _).continuousOn
      have hf_step : f b ≤ f a := by
        refine apply_le_of_hasDerivAt_nonpos hab hf_cont
          (φ' := fun x ↦ -derivWithin τ (Set.Ici 0) (x - a) +
            2 * (x - s * c) * deriv (sqrtComp τ) (c ^ 2 - 2 * s * c * x + x ^ 2) -
            2 * derivWithin τ (Set.Ici 0) (a - s * c)) ?_ ?_
        · intro x hx
          have hc_t := (hasDerivAt_comp_eval (hasDerivAt_sub_right x a)
            (hasDerivAt_tau_of_pos hcc (sub_pos.mpr hx.1)) rfl).congr_deriv (mul_one _)
          have hd1 : HasDerivAt (fun z ↦ τ a - τ c - τ (z - a))
              (-derivWithin τ (Set.Ici 0) (x - a)) x :=
            ((hasDerivAt_const x (τ a - τ c)).sub hc_t).congr_deriv (by ring)
          have hd2 := hasDerivAt_sqrtComp_quad hzc (ha.trans hx.1.le) hc_pos hs_lt
          exact (hd1.add hd2).sub
            (hasDerivAt_two_mul_const x (derivWithin τ (Set.Ici 0) (a - s * c)))
        · intro x hx
          exact mech_six hτ ha (ha.trans hx.1.le) hc_pos.le hs hsac hx.1.le
      let amin : ℝ := (s + 1) * c / 2
      let v : ℝ := (1 - s) * c / 2
      have hamin_nn : 0 ≤ amin := div_nonneg (mul_nonneg (by linarith [hs.1]) hc_pos.le) zero_le_two
      have hamin_le : amin ≤ a := by dsimp [amin]; linarith
      have hv_pos : 0 < v := div_pos (mul_pos (sub_pos.mpr hs_lt) hc_pos) zero_lt_two
      have hamin_sc : amin - s * c = v := by dsimp [amin, v]; ring
      let g : ℝ → ℝ := fun x ↦
        τ x - τ c + sqrtComp τ (c ^ 2 - 2 * s * c * x + x ^ 2) -
          2 * x * derivWithin τ (Set.Ici 0) (x - s * c)
      have hg_cont : ContinuousOn g (Set.Icc amin a) := by
        have hc1 := continuousOn_Icc_of_nonneg hcc.continuousOn (by fun_prop)
          (a := amin) (b := a) fun _ hx ↦ hamin_nn.trans hx.1
        have hc2 := continuousOn_Icc_of_nonneg hzc.continuousOn_sqrtComp (by fun_prop)
          (a := amin) (b := a) fun _ hx ↦
            quad_nonneg_of_le_one (hamin_nn.trans hx.1) hc_pos.le hs_lt.le
        have hc3 := continuousOn_Icc_of_nonneg hcc.continuousOn_derivWithin (by fun_prop)
          (a := amin) (b := a) fun x hx ↦ show 0 ≤ x - s * c by linarith [hx.1]
        exact ((hc1.sub continuousOn_const).add hc2).sub
          ((continuousOn_const.mul continuousOn_id).mul hc3)
      have hg_step : g a ≤ g amin := by
        refine apply_le_of_hasDerivAt_nonpos hamin_le hg_cont
          (φ' := fun x ↦ derivWithin τ (Set.Ici 0) x +
            2 * (x - s * c) * deriv (sqrtComp τ) (c ^ 2 - 2 * s * c * x + x ^ 2) -
            2 * derivWithin τ (Set.Ici 0) (x - s * c) -
            2 * x * iteratedDerivWithin 2 τ (Set.Ici 0) (x - s * c)) ?_ ?_
        · intro x hx
          have hd1 := (hasDerivAt_tau_of_pos hcc (lt_of_le_of_lt hamin_nn hx.1)).sub_const (τ c)
          have hd2 := hasDerivAt_sqrtComp_quad hzc (lt_of_le_of_lt hamin_nn hx.1).le hc_pos hs_lt
          have hv_d := (hasDerivAt_comp_eval (hasDerivAt_sub_right x (s * c))
            (hasDerivAt_derivWithin_of_pos hs2 (by linarith [hx.1])) rfl).congr_deriv (mul_one _)
          have hd3 : HasDerivAt (fun z ↦ 2 * z * derivWithin τ (Set.Ici 0) (z - s * c))
              (2 * derivWithin τ (Set.Ici 0) (x - s * c) +
                2 * x * iteratedDerivWithin 2 τ (Set.Ici 0) (x - s * c)) x :=
            ((((hasDerivAt_id' x).const_mul 2).congr_deriv (mul_one 2)).mul hv_d).congr_deriv
              (by ring)
          exact ((hd1.add hd2).sub hd3).congr_deriv (by ring)
        · intro x hx
          have hxsc_pos : 0 < x - s * c := by linarith [hx.1]
          exact mech_seven hτ (lt_of_le_of_lt hamin_nn hx.1).le hc_pos.le hs (by linarith)
      have huv := param_uv_antitone_step hτ le_rfl hamin_nn hv_pos (sq_nonneg v)
        fun t ht ↦ mech_eight hτ ht.1.le hv_pos.le
      rw [zero_add, show 4 * (0 : ℝ) * v + v ^ 2 = v ^ 2 by ring, hτ.map_zero,
        sqrtComp_sq_of_nonneg τ hv_pos.le,
        show amin + v = c by dsimp [amin, v]; ring,
        show 4 * amin * v + v ^ 2 = c ^ 2 - 2 * s * c * amin + amin ^ 2 by dsimp [amin, v]; ring]
        at huv
      have hfa_eq : f a = g a := by dsimp only [f, g]; rw [sub_self, hτ.map_zero, sub_zero]
      dsimp only [g] at hg_step
      rw [hamin_sc] at hg_step; rw [hfa_eq] at hf_step; dsimp only [f] at hf_step; linarith

/-- Absolute-difference form of `param_le_of_le_of_le_right`: for $\tau \in \mathcal{S}_0^3$,
$a, b, c \ge 0$, and $s \in [-1, 1]$ with $(s + 1) c \le 2 a$, $a \le c$, and $a \le b$,
$\tau(a) - \tau(c) - \tau(|a - b|) + \tau_{\sqrt{}}(c^2 - 2 s c b + b^2) \le 2 b \tau'(a - s c)$. -/
theorem IsZeroSmoothConvexConcaveDeriv.param_abs_le_of_le_of_le_right {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : s ∈ Set.Icc (-1) 1)
    (hsac : (s + 1) * c ≤ 2 * a) (hac : a ≤ c) (hab : a ≤ b) :
    τ a - τ c - τ |a - b| + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
      2 * b * derivWithin τ (Set.Ici 0) (a - s * c) := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
  exact hτ.param_le_of_le_of_le_right ha hb hc hs hsac hac hab

/-- Combined $a \le c$ branch of the $r$-eliminated parametric quadruple inequality: for
$\tau \in \mathcal{S}_0^3$, $a, b, c \ge 0$ with $a \le c$, and $s \in [-1, 1]$ satisfying
$(s + 1) c \le 2 a$,
$\tau(a) - \tau(c) - \tau(|a - b|) + \tau_{\sqrt{}}(c^2 - 2 s c b + b^2) \le 2 b \tau'(a - s c)$. -/
theorem IsZeroSmoothConvexConcaveDeriv.param_abs_le_of_le_right {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hac : a ≤ c) (hs : s ∈ Set.Icc (-1) 1)
    (hsac : (s + 1) * c ≤ 2 * a) :
    τ a - τ c - τ |a - b| + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
      2 * b * derivWithin τ (Set.Ici 0) (a - s * c) := by
  rcases le_total a b with hab | hba
  · exact hτ.param_abs_le_of_le_of_le_right ha hb hc hs hsac hac hab
  · rcases le_total (s * c) b with hscb | hbsc
    · exact hτ.param_abs_le_of_le_of_mul_le ha hb hc hs hsac hac hba hscb
    · exact hτ.param_abs_le_of_le_of_le_mul ha hb hc hs hac hsac hba hbsc

end Papers.arxiv_2307_01361
