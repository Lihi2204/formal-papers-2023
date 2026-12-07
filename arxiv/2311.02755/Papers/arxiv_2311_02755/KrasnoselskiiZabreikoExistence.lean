module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nourredine Houari and Faouzi Haddouchi,
   "Solvability of a sixth-order boundary value problem with multi-point and multi-term
   integral boundary conditions", arXiv:2311.02755 (v2), https://arxiv.org/abs/2311.02755.
   Original paper copyright (c) 2023 Nourredine Houari and Faouzi Haddouchi, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2311_02755.IntegralOperator

import PaperLib.Analysis.FixedPoint.KrasnoselskiiZabreiko
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Nontrivial Solutions via Krasnosel'skii--Zabreiko Fixed-Point Theorem

Formalizes the Krasnosel'skii--Zabreiko asymptotic constant
`Papers.arxiv_2311_02755.NonlocalBVP6.kzConst`, the asymptotic linear integral operator
`Papers.arxiv_2311_02755.NonlocalBVP6.linearAsymptoticOp` from `\eqref{eqOPL}`, the
non-eigenvalue-`1` spectral condition
`Papers.arxiv_2311_02755.not_hasEigenvalue_one_linearAsymptoticOp`, the asymptotic linearization
limit `\eqref{eqZK}` (`Papers.arxiv_2311_02755.tendsto_norm_sub_div_cobounded_integralOp`),
Theorem 3.2 (`\label{thm1}`,
`Papers.arxiv_2311_02755.exists_nontrivial_bvp6Sol_of_krasnoselskiiZabreiko`) yielding at least
one nontrivial $C^6([0, 1])$ solution of `\eqref{eq001}`–`\eqref{eq002}`, and an explicit
counterexample (`Papers.arxiv_2311_02755.exists_no_bvp6Sol_of_tendsto_atTop_only`) showing that
replacing two-sided $|u| \to \infty$ (`cobounded ℝ`) by one-sided $u \to +\infty$ (`atTop`) breaks
Theorem 3.2.

## Main declarations

- `Papers.arxiv_2311_02755.NonlocalBVP6.kzConst`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.kzConst_def`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.kzConst_nonneg`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.kzConst_eq_mul_div`,
  `Papers.arxiv_2311_02755.abs_le_supAbsUnitIcc`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.kzConst_pos_of_ne_zero`: Krasnosel'skii--Zabreiko
  constant $M$ and its positivity and closed-form $\frac{1}{1440}$ expression.
- `Papers.arxiv_2311_02755.NonlocalBVP6.linearAsymptoticOp`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.linearAsymptoticOp_def`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.linearAsymptoticOp_apply`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.linearAsymptoticOp_apply_eqOPL`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.linearAsymptoticOp_eq_integralOp`,
  `Papers.arxiv_2311_02755.isLinearBVP6Sol_extendUnitIcc_iff_isFixedPt_linearAsymptoticOp`:
  bounded linear asymptotic operator `\eqref{eqOPL}` and equivalence with `\eqref{eqLin}`.
- `Papers.arxiv_2311_02755.not_hasEigenvalue_one_linearAsymptoticOp`: $1$ is not an eigenvalue of
  `P.linearAsymptoticOp γ p hp` under $|\gamma| \le 1 / M$ (including $|\gamma| M = 1$).
- `Papers.arxiv_2311_02755.tendsto_norm_sub_div_cobounded_integralOp`: asymptotic linearity
  limit `\eqref{eqZK}` along `cobounded C(Set.Icc (0 : ℝ) 1, ℝ)`.
- `exists_nontrivial_bvp6Sol_of_krasnoselskiiZabreiko`: Theorem 3.2, existence of at least one
  nontrivial $C^6([0, 1])$ solution.
- `Papers.arxiv_2311_02755.exists_no_bvp6Sol_of_tendsto_atTop_only`: counterexample proving
  necessity of the two-sided asymptotic limit `cobounded ℝ` (`|u| → ∞`) in Theorem 3.2.

## Source correspondence

All labels refer to `main.tex` (`arXiv:2311.02755v2`):
- Section 2, Theorem 2.5 (`\label{Thm Kras-Zabr}`, `\eqref{eqZK}`, lines 139–145): applied via
  `FixedPoint.exists_fixedPoint_krasnoselskiiZabreiko`.
- Section 3, Theorem 3.2 (`\label{thm1}`, `\eqref{eqLin}`, `\eqref{eqOPL}`, lines 346–404):
  `Papers.arxiv_2311_02755.NonlocalBVP6.kzConst`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.linearAsymptoticOp`,
  `Papers.arxiv_2311_02755.not_hasEigenvalue_one_linearAsymptoticOp`,
  `Papers.arxiv_2311_02755.tendsto_norm_sub_div_cobounded_integralOp`,
  `Papers.arxiv_2311_02755.exists_nontrivial_bvp6Sol_of_krasnoselskiiZabreiko`.

## Formalization Notes

See `README.md#formalization-notes`:
1. **One-sided vs. two-sided limit (`u → ∞` vs `|u| → ∞` in Theorem 3.2, line 349)**: the source
   states `(H1)` with the one-sided limit $\lim_{u \to \infty} g(u)/u = \gamma$ (`atTop`) while
   invoking estimates on $|u| > \rho$ (`cobounded ℝ`) in the proof (lines 384–392). Theorem
   `Papers.arxiv_2311_02755.exists_nontrivial_bvp6Sol_of_krasnoselskiiZabreiko` uses
   `cobounded ℝ`, and `Papers.arxiv_2311_02755.exists_no_bvp6Sol_of_tendsto_atTop_only` exhibits
   parameters satisfying every hypothesis with `atTop` that admit no solution.
2. **Boundary-case gap (Theorem 3.2, line 378)**: the source writes $|\gamma| M \|u\| < \|u\|$
   under the non-strict bound $|\gamma| \le 1/M$.
   `Papers.arxiv_2311_02755.not_hasEigenvalue_one_linearAsymptoticOp` resolves the equality case
   $|\gamma| M = 1$ via continuity, vanishing of the residual integral, and
   `Papers.arxiv_2311_02755.isLinearBVP6Sol_extendUnitIcc_iff_isFixedPt_linearAsymptoticOp`.
-/

public section

namespace Papers.arxiv_2311_02755

open MeasureTheory Set Filter Function Bornology FixedPoint
open scoped BigOperators Topology

private lemma kernelFactor_nonneg (P : NonlocalBVP6) :
    0 ≤ 1 + (1 / |P.mu|) * ∑ i : Fin (P.m - 1),
        |P.α i| * (P.η (P.rightIdx i) - P.η (P.leftIdx i)) +
      (1 / |P.mu|) * ∑ j : Fin P.m, |P.β j| := by
  have h1 : 0 ≤ ∑ i : Fin (P.m - 1),
      |P.α i| * (P.η (P.rightIdx i) - P.η (P.leftIdx i)) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (P.η_left_lt_right i).le)
  have h2 : 0 ≤ ∑ j : Fin P.m, |P.β j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  positivity

private lemma one_le_kernelFactor (P : NonlocalBVP6) :
    1 ≤ 1 + (1 / |P.mu|) * ∑ i : Fin (P.m - 1),
        |P.α i| * (P.η (P.rightIdx i) - P.η (P.leftIdx i)) +
      (1 / |P.mu|) * ∑ j : Fin P.m, |P.β j| := by
  have h1 : 0 ≤ (1 / |P.mu|) * ∑ i : Fin (P.m - 1),
      |P.α i| * (P.η (P.rightIdx i) - P.η (P.leftIdx i)) :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (P.η_left_lt_right i).le))
  have h2 : 0 ≤ (1 / |P.mu|) * ∑ j : Fin P.m, |P.β j| :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  linarith

private lemma supAbsUnitIcc_nonneg (p : ℝ → ℝ) :
    0 ≤ sSup ((fun t ↦ |p t|) '' Set.Icc 0 1) :=
  Real.sSup_nonneg fun _ ⟨t, _, ht⟩ ↦ ht ▸ abs_nonneg (p t)

/-- Pointwise bound on `|p t|` by the supremum norm `sup_{s ∈ [0, 1]} |p s|` when `p` is
continuous on `[0, 1]`. -/
lemma abs_le_supAbsUnitIcc {p : ℝ → ℝ} (hp : ContinuousOn p (Set.Icc 0 1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |p t| ≤ sSup ((fun s ↦ |p s|) '' Set.Icc 0 1) :=
  le_csSup (isCompact_Icc.image_of_continuousOn hp.abs).bddAbove ⟨t, ht, rfl⟩

namespace NonlocalBVP6

/-- Krasnosel'skii--Zabreiko asymptotic constant $M$:
$$M = p^* \left(1 + \frac{1}{|\mu|}\sum_{i=1}^{m-1} |\alpha_i|(\eta_{i+1} - \eta_i) +
\frac{1}{|\mu|}\sum_{j=1}^m |\beta_j|\right) \int_0^1 G(1, s)\,\mathrm{d}s,$$
where $p^* = \sup_{t \in [0, 1]} |p(t)|$. -/
noncomputable def kzConst (P : NonlocalBVP6) (p : ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ |p t|) '' Set.Icc 0 1) *
    (1 + (1 / |P.mu|) * ∑ i : Fin (P.m - 1),
        |P.α i| * (P.η (P.rightIdx i) - P.η (P.leftIdx i)) +
      (1 / |P.mu|) * ∑ j : Fin P.m, |P.β j|) *
    (∫ s in (0 : ℝ)..1, greenKernel 1 s)

/-- Explicit unfolding formula for `NonlocalBVP6.kzConst`. -/
lemma kzConst_def (P : NonlocalBVP6) (p : ℝ → ℝ) :
    P.kzConst p =
      sSup ((fun t ↦ |p t|) '' Set.Icc 0 1) *
        (1 + (1 / |P.mu|) * ∑ i : Fin (P.m - 1),
            |P.α i| * (P.η (P.rightIdx i) - P.η (P.leftIdx i)) +
          (1 / |P.mu|) * ∑ j : Fin P.m, |P.β j|) *
        (∫ s in (0 : ℝ)..1, greenKernel 1 s) := by
  rfl

/-- Nonnegativity of `NonlocalBVP6.kzConst`. -/
lemma kzConst_nonneg (P : NonlocalBVP6) (p : ℝ → ℝ) : 0 ≤ P.kzConst p := by
  rw [kzConst_def]
  exact mul_nonneg (mul_nonneg (supAbsUnitIcc_nonneg p) (kernelFactor_nonneg P))
    (by rw [integral_greenKernel_one]; norm_num)

/-- Closed-form evaluation of `NonlocalBVP6.kzConst` substituting
$\int_0^1 G(1, s)\,\mathrm{d}s = \frac{1}{1440}$. -/
lemma kzConst_eq_mul_div (P : NonlocalBVP6) (p : ℝ → ℝ) :
    P.kzConst p =
      sSup ((fun t ↦ |p t|) '' Set.Icc 0 1) *
        (1 + (1 / |P.mu|) * ∑ i : Fin (P.m - 1),
            |P.α i| * (P.η (P.rightIdx i) - P.η (P.leftIdx i)) +
          (1 / |P.mu|) * ∑ j : Fin P.m, |P.β j|) / 1440 := by
  rw [kzConst_def, integral_greenKernel_one]
  ring

/-- Strict positivity of `NonlocalBVP6.kzConst` whenever `p` is continuous on `[0, 1]` and
nonvanishing at some point of `[0, 1]`. -/
lemma kzConst_pos_of_ne_zero (P : NonlocalBVP6) {p : ℝ → ℝ}
    (hp : ContinuousOn p (Set.Icc 0 1)) (ht₀ : ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, p t₀ ≠ 0) :
    0 < P.kzConst p := by
  obtain ⟨t₀, ht₀_mem, hp₀⟩ := ht₀
  have hp_pos : 0 < sSup ((fun t ↦ |p t|) '' Set.Icc 0 1) :=
    lt_of_lt_of_le (abs_pos.mpr hp₀) (abs_le_supAbsUnitIcc hp ht₀_mem)
  have hC_pos : 0 < 1 + (1 / |P.mu|) * ∑ i : Fin (P.m - 1),
      |P.α i| * (P.η (P.rightIdx i) - P.η (P.leftIdx i)) +
    (1 / |P.mu|) * ∑ j : Fin P.m, |P.β j| :=
    lt_of_lt_of_le zero_lt_one (one_le_kernelFactor P)
  rw [kzConst_def, integral_greenKernel_one]
  positivity

/-- Bounded linear asymptotic operator `L : C([0, 1], ℝ) →L[ℝ] C([0, 1], ℝ)` defined by
$(L v)(t) = \int_0^1 H(t, s) \gamma p(s) v(s)\,\mathrm{d}s$. -/
noncomputable def linearAsymptoticOp (P : NonlocalBVP6) (γ : ℝ) (p : ℝ → ℝ)
    (hp : ContinuousOn p (Set.Icc 0 1)) :
    C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  P.greenCLM.comp (LinearMap.mkContinuous
    ({ toFun := fun v ↦
        ⟨fun t ↦ γ * p t * v t,
          (continuous_const.mul (hp.comp_continuous continuous_subtype_val fun t ↦ t.2)).mul
            v.continuous⟩
       map_add' := fun u v ↦ by ext t; simp [mul_add]
       map_smul' := fun c v ↦ by ext t; simp [smul_eq_mul]; ring } :
      C(Set.Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ))
    (|γ| * sSup ((fun t ↦ |p t|) '' Set.Icc 0 1))
    (fun v ↦ by
      have hp_nn : 0 ≤ sSup ((fun t ↦ |p t|) '' Set.Icc 0 1) :=
        Real.sSup_nonneg fun _ ⟨s, _, hs⟩ ↦ hs ▸ abs_nonneg (p s)
      refine (ContinuousMap.norm_le _
        (mul_nonneg (mul_nonneg (abs_nonneg γ) hp_nn) (norm_nonneg v))).mpr fun t ↦ ?_
      simpa [Real.norm_eq_abs, abs_mul, mul_assoc] using
        mul_le_mul_of_nonneg_left
          (mul_le_mul (abs_le_supAbsUnitIcc hp t.2) (ContinuousMap.norm_coe_le_norm v t)
            (abs_nonneg _) hp_nn)
          (abs_nonneg γ)))

/-- Explicit unfolding formula for `NonlocalBVP6.linearAsymptoticOp`. -/
lemma linearAsymptoticOp_def (P : NonlocalBVP6) (γ : ℝ) (p : ℝ → ℝ)
    (hp : ContinuousOn p (Set.Icc 0 1)) :
    P.linearAsymptoticOp γ p hp =
      P.greenCLM.comp (LinearMap.mkContinuous
        ({ toFun := fun v ↦
            ⟨fun t ↦ γ * p t * v t,
              (continuous_const.mul (hp.comp_continuous continuous_subtype_val fun t ↦ t.2)).mul
                v.continuous⟩
           map_add' := fun u v ↦ by ext t; simp [mul_add]
           map_smul' := fun c v ↦ by ext t; simp [smul_eq_mul]; ring } :
          C(Set.Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ))
        (|γ| * sSup ((fun t ↦ |p t|) '' Set.Icc 0 1))
        (fun v ↦ by
          have hp_nn : 0 ≤ sSup ((fun t ↦ |p t|) '' Set.Icc 0 1) :=
            Real.sSup_nonneg fun _ ⟨s, _, hs⟩ ↦ hs ▸ abs_nonneg (p s)
          refine (ContinuousMap.norm_le _
            (mul_nonneg (mul_nonneg (abs_nonneg γ) hp_nn) (norm_nonneg v))).mpr fun t ↦ ?_
          simpa [Real.norm_eq_abs, abs_mul, mul_assoc] using
            mul_le_mul_of_nonneg_left
              (mul_le_mul (abs_le_supAbsUnitIcc hp t.2) (ContinuousMap.norm_coe_le_norm v t)
                (abs_nonneg _) hp_nn)
              (abs_nonneg γ))) := by
  rfl

/-- Pointwise integral evaluation of `NonlocalBVP6.linearAsymptoticOp`. -/
@[simp, grind =]
lemma linearAsymptoticOp_apply (P : NonlocalBVP6) (γ : ℝ) (p : ℝ → ℝ)
    (hp : ContinuousOn p (Set.Icc 0 1)) (v : C(Set.Icc (0 : ℝ) 1, ℝ))
    (t : Set.Icc (0 : ℝ) 1) :
    P.linearAsymptoticOp γ p hp v t =
      ∫ s in (0 : ℝ)..1, P.fullGreenKernel t s * (γ * p s * extendUnitIcc v s) := by
  rw [linearAsymptoticOp_def, ContinuousLinearMap.comp_apply, greenCLM_apply]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  rw [extendUnitIcc_of_mem _ hs, extendUnitIcc_of_mem _ hs]
  rfl

/-- Expansion of `P.linearAsymptoticOp γ p hp v t` in terms of `greenKernel` and
`antiderivGreenKernel` differences. -/
lemma linearAsymptoticOp_apply_eqOPL (P : NonlocalBVP6) (γ : ℝ) (p : ℝ → ℝ)
    (hp : ContinuousOn p (Set.Icc 0 1)) (v : C(Set.Icc (0 : ℝ) 1, ℝ))
    (t : Set.Icc (0 : ℝ) 1) :
    P.linearAsymptoticOp γ p hp v t =
      ∫ s in (0 : ℝ)..1,
        (greenKernel t s +
          (1 / P.mu) * ∑ i : Fin (P.m - 1),
            P.α i * (antiderivGreenKernel (P.η (P.rightIdx i)) s -
              antiderivGreenKernel (P.η (P.leftIdx i)) s) +
          (1 / P.mu) * ∑ j : Fin P.m, P.β j * greenKernel (P.η j) s) *
        (γ * p s * extendUnitIcc v s) := by
  simp only [linearAsymptoticOp_apply, fullGreenKernel_def]

/-- Coercion equality identifying `P.linearAsymptoticOp γ p hp` with the nonlinear integral
operator `P.integralOp` for the linear forcing `(t, u) ↦ γ * p t * u`. -/
lemma linearAsymptoticOp_eq_integralOp (P : NonlocalBVP6) (γ : ℝ) (p : ℝ → ℝ)
    (hp : ContinuousOn p (Set.Icc 0 1))
    (hf : ContinuousOn (fun q : ℝ × ℝ ↦ γ * p q.1 * q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)) :
    (P.linearAsymptoticOp γ p hp :
        C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ)) =
      P.integralOp (fun t u ↦ γ * p t * u) hf := by
  ext v t
  simp only [linearAsymptoticOp_apply, integralOp_apply]

end NonlocalBVP6

/-- Fixed-point equivalence for the linear sixth-order nonlocal boundary value problem when
`P.mu ≠ 0`: `extendUnitIcc v` solves $u^{(6)} + \gamma p(t) u = 0$ on `[0, 1]` with the nonlocal
boundary conditions if and only if `v` is a fixed point of `P.linearAsymptoticOp γ p hp`. -/
theorem isLinearBVP6Sol_extendUnitIcc_iff_isFixedPt_linearAsymptoticOp (P : NonlocalBVP6)
    (hμ : P.mu ≠ 0) (γ : ℝ) {p : ℝ → ℝ} (hp : ContinuousOn p (Set.Icc 0 1))
    (v : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    IsLinearBVP6Sol P (fun t ↦ γ * p t * extendUnitIcc v t) (extendUnitIcc v) ↔
      IsFixedPt (P.linearAsymptoticOp γ p hp) v := by
  have hlin : ContinuousOn (fun q : ℝ × ℝ ↦ γ * p q.1 * q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
    (continuousOn_const.mul
      (hp.comp (continuousOn_fst (s := Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)) fun q hq ↦ hq.1)).mul
      continuousOn_snd
  rw [← isBVP6Sol_iff, isBVP6Sol_extendUnitIcc_iff_isFixedPt P hμ hlin v,
    ← P.linearAsymptoticOp_eq_integralOp γ p hp hlin]

private lemma eq_zero_on_Icc_of_continuousOn_of_nonneg_of_integral_eq_zero {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 1)) (hf_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f s)
    (hf_int : ∫ s in (0 : ℝ)..1, f s = 0) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, f s = 0 := by
  let F : C(Set.Icc (0 : ℝ) 1, ℝ) := restrictUnitIcc f hf_cont
  have hF_nn : 0 ≤ (F : Set.Icc (0 : ℝ) 1 → ℝ) := fun s ↦ by
    simpa [F] using hf_nn s.1 s.2
  have hF_int : ∫ s : Set.Icc (0 : ℝ) 1, F s ∂unitIccMeasure = 0 := by
    have heq : (fun s : Set.Icc (0 : ℝ) 1 ↦ F s) =
        fun s : Set.Icc (0 : ℝ) 1 ↦ extendUnitIcc F s := by
      ext s; rw [extendUnitIcc_coe]
    have heq2 : ∫ s in (0 : ℝ)..1, extendUnitIcc F s = ∫ s in (0 : ℝ)..1, f s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hs
        exact extendUnitIcc_restrictUnitIcc f hf_cont hs
    rw [heq, integral_unitIccMeasure_eq_intervalIntegral, heq2, hf_int]
  have hF_integrable : Integrable (F : Set.Icc (0 : ℝ) 1 → ℝ) unitIccMeasure :=
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF_ae : (F : Set.Icc (0 : ℝ) 1 → ℝ) =ᵐ[unitIccMeasure] 0 :=
    (integral_eq_zero_iff_of_nonneg hF_nn hF_integrable).mp hF_int
  have hF0 : F = 0 := continuous_eq_zero_of_ae_eq_zero_unitIcc hF_ae
  intro s hs
  have hpt := congrArg (fun q : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ q ⟨s, hs⟩) hF0
  simpa [F] using hpt

private lemma greenKernel_one_pos_of_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < greenKernel 1 s := by
  rw [greenKernel_one_of_le_one hs.2.le]
  have hfac : (1 / 120 : ℝ) * ((1 - s) ^ 3 - (1 - s) ^ 5) =
      (1 / 120 : ℝ) * (1 - s) ^ 3 * s * (2 - s) := by ring
  rw [hfac]
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have h2s : 0 < 2 - s := by linarith [hs.2]
  have hs0 : 0 < s := hs.1
  positivity

private lemma constant_on_Ioo_of_abs_eq {v : C(Set.Icc (0 : ℝ) 1, ℝ)} (hv : 0 < ‖v‖)
    (habs : ∀ s ∈ Set.Ioo (0 : ℝ) 1, |extendUnitIcc v s| = ‖v‖) :
    ∃ c : ℝ, |c| = ‖v‖ ∧ ∀ s ∈ Set.Ioo (0 : ℝ) 1, extendUnitIcc v s = c := by
  have hne : ∀ s ∈ Set.Ioo (0 : ℝ) 1, extendUnitIcc v s ≠ 0 := fun s hs h0 ↦ by
    have h := habs s hs
    rw [h0, abs_zero] at h
    linarith
  have hsgn : ∀ s₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ s₂ ∈ Set.Ioo (0 : ℝ) 1,
      extendUnitIcc v s₁ = extendUnitIcc v s₂ := by
    intro s₁ hs₁ s₂ hs₂
    by_contra hne_val
    have h1 : extendUnitIcc v s₁ = ‖v‖ ∨ extendUnitIcc v s₁ = -‖v‖ :=
      abs_eq (norm_nonneg v) |>.mp (habs s₁ hs₁)
    have h2 : extendUnitIcc v s₂ = ‖v‖ ∨ extendUnitIcc v s₂ = -‖v‖ :=
      abs_eq (norm_nonneg v) |>.mp (habs s₂ hs₂)
    have hopp : (extendUnitIcc v s₁ = ‖v‖ ∧ extendUnitIcc v s₂ = -‖v‖) ∨
        (extendUnitIcc v s₁ = -‖v‖ ∧ extendUnitIcc v s₂ = ‖v‖) := by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne_val
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) hne_val
    have h0_mem : ∃ s ∈ Set.Ioo (0 : ℝ) 1, extendUnitIcc v s = 0 := by
      rcases le_total s₁ s₂ with hle | hle
      · have hc12 : ContinuousOn (extendUnitIcc v) (Set.Icc s₁ s₂) :=
          (continuous_extendUnitIcc v).continuousOn
        rcases hopp with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · obtain ⟨s, hs, hvs⟩ := intermediate_value_Ioo' hle hc12
            (by rw [ha, hb]; exact ⟨neg_lt_zero.mpr hv, hv⟩)
          exact ⟨s, ⟨hs₁.1.trans hs.1, hs.2.trans hs₂.2⟩, hvs⟩
        · obtain ⟨s, hs, hvs⟩ := intermediate_value_Ioo hle hc12
            (by rw [ha, hb]; exact ⟨neg_lt_zero.mpr hv, hv⟩)
          exact ⟨s, ⟨hs₁.1.trans hs.1, hs.2.trans hs₂.2⟩, hvs⟩
      · rcases hopp with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · obtain ⟨s, hs, hvs⟩ := intermediate_value_Ioo hle
            (continuous_extendUnitIcc v).continuousOn
            (by rw [ha, hb]; exact ⟨neg_lt_zero.mpr hv, hv⟩)
          exact ⟨s, ⟨hs₂.1.trans hs.1, hs.2.trans hs₁.2⟩, hvs⟩
        · obtain ⟨s, hs, hvs⟩ := intermediate_value_Ioo' hle
            (continuous_extendUnitIcc v).continuousOn
            (by rw [ha, hb]; exact ⟨neg_lt_zero.mpr hv, hv⟩)
          exact ⟨s, ⟨hs₂.1.trans hs.1, hs.2.trans hs₁.2⟩, hvs⟩
    obtain ⟨s, hs, hvs⟩ := h0_mem
    exact hne s hs hvs
  refine ⟨extendUnitIcc v (1 / 2), habs (1 / 2) (by constructor <;> norm_num), fun s hs ↦ ?_⟩
  exact hsgn s hs (1 / 2) (by constructor <;> norm_num)

/-- Spectral non-eigenvalue condition: under $\mu \neq 0$, $p \in C([0, 1])$ not identically zero
on $(0, 1]$, and $|\gamma| \le 1 / M$, the real number $1$ is not an eigenvalue of
`P.linearAsymptoticOp γ p hp` (covering $\gamma = 0$, $|\gamma| M < 1$, and the boundary case
$|\gamma| M = 1$). -/
theorem not_hasEigenvalue_one_linearAsymptoticOp (P : NonlocalBVP6) (hμ : P.mu ≠ 0) {γ : ℝ}
    {p : ℝ → ℝ} (hp : ContinuousOn p (Set.Icc 0 1))
    (ht₀ : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1, p t₀ ≠ 0) (hγ : |γ| ≤ 1 / P.kzConst p) :
    ¬ Module.End.HasEigenvalue
        (P.linearAsymptoticOp γ p hp : Module.End ℝ C(Set.Icc (0 : ℝ) 1, ℝ)) 1 := by
  intro heig
  obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
  have hv_fix : P.linearAsymptoticOp γ p hp v = v := by
    have heq := hv.apply_eq_smul
    rw [one_smul] at heq
    exact heq
  have hv_ne : v ≠ 0 := hv.2
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  by_cases hγ0 : γ = 0
  · subst hγ0
    have hv0 : v = 0 := by
      rw [← hv_fix]
      ext t
      simp only [NonlocalBVP6.linearAsymptoticOp_apply, zero_mul, mul_zero,
        intervalIntegral.integral_zero, ContinuousMap.zero_apply]
    exact hv_ne hv0
  obtain ⟨t₀, ht₀_mem, hp₀⟩ := ht₀
  have hkz_pos : 0 < P.kzConst p :=
    P.kzConst_pos_of_ne_zero hp ⟨t₀, Set.Ioc_subset_Icc_self ht₀_mem, hp₀⟩
  let C : ℝ := 1 + (1 / |P.mu|) * ∑ i : Fin (P.m - 1),
      |P.α i| * (P.η (P.rightIdx i) - P.η (P.leftIdx i)) +
    (1 / |P.mu|) * ∑ j : Fin P.m, |P.β j|
  let pStar : ℝ := sSup ((fun t ↦ |p t|) '' Set.Icc 0 1)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (one_le_kernelFactor P)
  have hpStar_pos : 0 < pStar :=
    lt_of_lt_of_le (abs_pos.mpr hp₀) (abs_le_supAbsUnitIcc hp (Set.Ioc_subset_Icc_self ht₀_mem))
  have hγ_pos : 0 < |γ| := abs_pos.mpr hγ0
  have hγM_le : |γ| * P.kzConst p ≤ 1 := (le_div_iff₀ hkz_pos).mp hγ
  have hmaj_int : ∫ s in (0 : ℝ)..1, (C * greenKernel 1 s) * |γ| * pStar * ‖v‖ =
      |γ| * P.kzConst p * ‖v‖ := by
    have heq : (fun s ↦ (C * greenKernel 1 s) * |γ| * pStar * ‖v‖) =
        fun s ↦ (|γ| * (pStar * C) * ‖v‖) * greenKernel 1 s := funext fun s ↦ by ring
    rw [heq, intervalIntegral.integral_const_mul, P.kzConst_def]
    dsimp only [C, pStar]
    ring
  rcases lt_or_eq_of_le hγM_le with hlt | heq1
  · have hnorm_le : ‖v‖ ≤ |γ| * P.kzConst p * ‖v‖ := by
      calc ‖v‖ = ‖P.linearAsymptoticOp γ p hp v‖ := by rw [hv_fix]
        _ ≤ |γ| * P.kzConst p * ‖v‖ := by
          refine (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg (abs_nonneg γ)
            (P.kzConst_nonneg p)) (norm_nonneg v))).mpr fun t ↦ ?_
          rw [Real.norm_eq_abs, NonlocalBVP6.linearAsymptoticOp_apply]
          have hint1 : IntervalIntegrable
              (fun s ↦ |P.fullGreenKernel t s * (γ * p s * extendUnitIcc v s)|) volume 0 1 :=
            ((((P.continuous_fullGreenKernel.comp (continuous_const.prodMk continuous_id)
              ).continuousOn).mul ((continuousOn_const.mul hp).mul
              (continuousOn_extendUnitIcc v))).abs).intervalIntegrable_of_Icc zero_le_one
          have hint2 : IntervalIntegrable
              (fun s ↦ (C * greenKernel 1 s) * |γ| * pStar * ‖v‖) volume 0 1 :=
            ((((continuous_const.mul (continuous_greenKernel.comp
                (continuous_const.prodMk continuous_id))).mul continuous_const).mul
                continuous_const).mul continuous_const).continuousOn.intervalIntegrable_of_Icc
              zero_le_one
          calc |∫ s in (0 : ℝ)..1, P.fullGreenKernel t s * (γ * p s * extendUnitIcc v s)|
              ≤ ∫ s in (0 : ℝ)..1, |P.fullGreenKernel t s * (γ * p s * extendUnitIcc v s)| :=
                intervalIntegral.abs_integral_le_integral_abs zero_le_one
            _ ≤ ∫ s in (0 : ℝ)..1, (C * greenKernel 1 s) * |γ| * pStar * ‖v‖ := by
                refine intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun s hs ↦ ?_
                simp only [abs_mul, ← mul_assoc]
                refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
                  (P.abs_fullGreenKernel_le t.2 hs) (abs_nonneg γ))
                  (abs_le_supAbsUnitIcc hp hs) (abs_nonneg _)
                  (mul_nonneg (mul_nonneg hC_pos.le (greenKernel_nonneg ⟨zero_le_one, le_rfl⟩ hs))
                    (abs_nonneg γ)))
                  (abs_extendUnitIcc_le v s) (abs_nonneg _)
                  (mul_nonneg (mul_nonneg (mul_nonneg hC_pos.le
                    (greenKernel_nonneg ⟨zero_le_one, le_rfl⟩ hs)) (abs_nonneg γ)) hpStar_pos.le)
            _ = |γ| * P.kzConst p * ‖v‖ := hmaj_int
    have hlt_norm : |γ| * P.kzConst p * ‖v‖ < ‖v‖ := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hlt hv_pos
    linarith
  · obtain ⟨t₁, -, ht₁_max⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty v.continuous.abs.continuousOn
    have ht₁_eq : |v t₁| = ‖v‖ := by
      refine le_antisymm ?_ ((ContinuousMap.norm_le _ (abs_nonneg (v t₁))).mpr fun t ↦ ?_)
      · simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm v t₁
      · rw [Real.norm_eq_abs]
        exact ht₁_max (Set.mem_univ t)
    let g₁ : ℝ → ℝ := fun s ↦ (C * greenKernel 1 s) * |γ| * pStar * ‖v‖
    let g₂ : ℝ → ℝ := fun s ↦ |P.fullGreenKernel t₁ s| * |γ| * |p s| * |extendUnitIcc v s|
    have hg₁_cont : ContinuousOn g₁ (Set.Icc 0 1) :=
      ((((continuous_const.mul (continuous_greenKernel.comp
        (continuous_const.prodMk continuous_id))).mul continuous_const).mul
        continuous_const).mul continuous_const).continuousOn
    have hg₂_cont : ContinuousOn g₂ (Set.Icc 0 1) :=
      ((((P.continuous_fullGreenKernel.comp (continuous_const.prodMk continuous_id)).continuousOn
        ).abs.mul continuousOn_const).mul hp.abs).mul (continuousOn_extendUnitIcc v).abs
    have hg₂_le_g₁ : ∀ s ∈ Set.Icc (0 : ℝ) 1, g₂ s ≤ g₁ s := fun s hs ↦ by
      dsimp only [g₁, g₂]
      refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
        (P.abs_fullGreenKernel_le t₁.2 hs) (abs_nonneg γ))
        (abs_le_supAbsUnitIcc hp hs) (abs_nonneg _)
        (mul_nonneg (mul_nonneg hC_pos.le (greenKernel_nonneg ⟨zero_le_one, le_rfl⟩ hs))
          (abs_nonneg γ)))
        (abs_extendUnitIcc_le v s) (abs_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg hC_pos.le
          (greenKernel_nonneg ⟨zero_le_one, le_rfl⟩ hs)) (abs_nonneg γ)) hpStar_pos.le)
    have hint1 : IntervalIntegrable g₁ volume 0 1 := hg₁_cont.intervalIntegrable_of_Icc zero_le_one
    have hint2 : IntervalIntegrable g₂ volume 0 1 := hg₂_cont.intervalIntegrable_of_Icc zero_le_one
    have hg₁_int : ∫ s in (0 : ℝ)..1, g₁ s = ‖v‖ := by
      dsimp only [g₁]
      rw [hmaj_int, heq1, one_mul]
    have hv_le_g₂ : ‖v‖ ≤ ∫ s in (0 : ℝ)..1, g₂ s := by
      calc ‖v‖ = |v t₁| := ht₁_eq.symm
        _ = |P.linearAsymptoticOp γ p hp v t₁| := by rw [hv_fix]
        _ = |∫ s in (0 : ℝ)..1, P.fullGreenKernel t₁ s * (γ * p s * extendUnitIcc v s)| := by
            rw [NonlocalBVP6.linearAsymptoticOp_apply]
        _ ≤ ∫ s in (0 : ℝ)..1, |P.fullGreenKernel t₁ s * (γ * p s * extendUnitIcc v s)| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ = ∫ s in (0 : ℝ)..1, g₂ s := intervalIntegral.integral_congr fun s _ ↦ by
            dsimp only [g₂]; rw [abs_mul, abs_mul, abs_mul]; ring
    have hg₂_le_int : ∫ s in (0 : ℝ)..1, g₂ s ≤ ∫ s in (0 : ℝ)..1, g₁ s :=
      intervalIntegral.integral_mono_on zero_le_one hint2 hint1 hg₂_le_g₁
    have hdiff_int : ∫ s in (0 : ℝ)..1, (g₁ s - g₂ s) = 0 := by
      rw [intervalIntegral.integral_sub hint1 hint2]
      linarith
    have hdiff_zero : ∀ s ∈ Set.Icc (0 : ℝ) 1, g₁ s - g₂ s = 0 :=
      eq_zero_on_Icc_of_continuousOn_of_nonneg_of_integral_eq_zero (hg₁_cont.sub hg₂_cont)
        (fun s hs ↦ sub_nonneg.mpr (hg₂_le_g₁ s hs)) hdiff_int
    have hv_eq_Ioo : ∀ s ∈ Set.Ioo (0 : ℝ) 1, |extendUnitIcc v s| = ‖v‖ := fun s hs ↦ by
      have hsI : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hs
      have heq_s : g₂ s = g₁ s := by linarith [hdiff_zero s hsI]
      have hG1 : 0 < greenKernel 1 s := greenKernel_one_pos_of_mem_Ioo hs
      have hcoef_pos : 0 < (C * greenKernel 1 s) * |γ| * pStar := by positivity
      have hcoef_le : |P.fullGreenKernel t₁ s| * |γ| * |p s| ≤
          (C * greenKernel 1 s) * |γ| * pStar :=
        mul_le_mul (mul_le_mul_of_nonneg_right (P.abs_fullGreenKernel_le t₁.2 hsI)
          (abs_nonneg γ)) (abs_le_supAbsUnitIcc hp hsI) (abs_nonneg _)
          (mul_nonneg (mul_nonneg hC_pos.le hG1.le) (abs_nonneg γ))
      refine le_antisymm (abs_extendUnitIcc_le v s) ?_
      by_contra hlt_v
      rw [not_le] at hlt_v
      have hstrict : g₂ s < g₁ s := by
        dsimp only [g₁, g₂]
        exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hcoef_le hlt_v (by positivity) hcoef_pos
      linarith
    have hp_eq_Ioo : ∀ s ∈ Set.Ioo (0 : ℝ) 1, |p s| = pStar := fun s hs ↦ by
      have hsI : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hs
      have heq_s : g₂ s = g₁ s := by linarith [hdiff_zero s hsI]
      have hG1 : 0 < greenKernel 1 s := greenKernel_one_pos_of_mem_Ioo hs
      have hfactor_pos : 0 < (C * greenKernel 1 s) * |γ| * ‖v‖ := by positivity
      have hfactor_le : |P.fullGreenKernel t₁ s| * |γ| * |extendUnitIcc v s| ≤
          (C * greenKernel 1 s) * |γ| * ‖v‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_right (P.abs_fullGreenKernel_le t₁.2 hsI)
          (abs_nonneg γ)) (abs_extendUnitIcc_le v s) (abs_nonneg _)
          (mul_nonneg (mul_nonneg hC_pos.le hG1.le) (abs_nonneg γ))
      refine le_antisymm (abs_le_supAbsUnitIcc hp hsI) ?_
      by_contra hlt_p
      rw [not_le] at hlt_p
      have hstrict : g₂ s < g₁ s := by
        have hg2_rw : g₂ s = (|P.fullGreenKernel t₁ s| * |γ| * |extendUnitIcc v s|) * |p s| := by
          dsimp only [g₂]; ring
        have hg1_rw : g₁ s = ((C * greenKernel 1 s) * |γ| * ‖v‖) * pStar := by
          dsimp only [g₁]; ring
        rw [hg2_rw, hg1_rw]
        exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hfactor_le hlt_p (abs_nonneg _) hfactor_pos
      linarith
    obtain ⟨c, hc_abs, hc_Ioo⟩ := constant_on_Ioo_of_abs_eq hv_pos hv_eq_Ioo
    have hc_Icc : Set.EqOn (extendUnitIcc v) (fun _ ↦ c) (Set.Icc 0 1) := by
      have hclos : Set.Icc (0 : ℝ) 1 ⊆ closure (Set.Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo (zero_ne_one' ℝ)]
      exact Set.EqOn.of_subset_closure hc_Ioo (continuousOn_extendUnitIcc v) continuousOn_const
        Set.Ioo_subset_Icc_self hclos
    have hsol : IsLinearBVP6Sol P (fun t ↦ γ * p t * extendUnitIcc v t) (extendUnitIcc v) :=
      (isLinearBVP6Sol_extendUnitIcc_iff_isFixedPt_linearAsymptoticOp P hμ γ hp v).mpr hv_fix
    rw [isLinearBVP6Sol_iff] at hsol
    have hmid_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have hmid_ode := hsol.2.1 (1 / 2) hmid_mem
    have hderiv0 : iteratedDerivWithin 6 (extendUnitIcc v) (Set.Icc 0 1) (1 / 2) = 0 := by
      rw [iteratedDerivWithin_congr hc_Icc (Set.Ioo_subset_Icc_self hmid_mem),
        iteratedDerivWithin_const]
      simp
    have hval_c : extendUnitIcc v (1 / 2) = c := hc_Ioo (1 / 2) hmid_mem
    rw [hderiv0, zero_add, hval_c] at hmid_ode
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, abs_zero] at hc_abs
      linarith
    have hp_mid0 : p (1 / 2) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hmid_ode).resolve_right hc_ne)).resolve_left hγ0
    have hp_mid_pos : |p (1 / 2)| = pStar := hp_eq_Ioo (1 / 2) hmid_mem
    rw [hp_mid0, abs_zero] at hp_mid_pos
    linarith

private lemma tendsto_norm_sub_div_cobounded_real {g : ℝ → ℝ} {γ : ℝ}
    (hlim : Tendsto (fun u : ℝ ↦ g u / u) (cobounded ℝ) (𝓝 γ)) :
    Tendsto (fun u : ℝ ↦ ‖g u - γ * u‖ / ‖u‖) (cobounded ℝ) (𝓝 0) := by
  have hsub : Tendsto (fun u : ℝ ↦ g u / u - γ) (cobounded ℝ) (𝓝 0) := by
    simpa only [sub_self] using hlim.sub (tendsto_const_nhds (x := γ))
  have habs : Tendsto (fun u : ℝ ↦ |g u / u - γ|) (cobounded ℝ) (𝓝 0) := by
    simpa only [abs_zero] using hsub.abs
  have hcob : ∀ᶠ u : ℝ in cobounded ℝ, (1 : ℝ) ≤ ‖u‖ :=
    (tendsto_norm_cobounded_atTop (E := ℝ)).eventually (Ici_mem_atTop 1)
  refine habs.congr' ?_
  filter_upwards [hcob] with u hu
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_div, sub_div, mul_div_cancel_right₀ γ hu0]

/-- Asymptotic linearization limit: if $p$ is continuous on `[0, 1]`, $g$ is continuous on
$\mathbb{R}$, and $\lim_{|u| \to \infty} g(u)/u = \gamma$, then
$\lim_{\|v\| \to \infty} \|A v - L v\| / \|v\| = 0$ in $C([0, 1], \mathbb{R})$. -/
theorem tendsto_norm_sub_div_cobounded_integralOp (P : NonlocalBVP6) {p g : ℝ → ℝ}
    (hp : ContinuousOn p (Set.Icc 0 1)) (hg : Continuous g) {γ : ℝ}
    (hlim : Tendsto (fun u : ℝ ↦ g u / u) (cobounded ℝ) (𝓝 γ))
    (hf : ContinuousOn (fun q : ℝ × ℝ ↦ p q.1 * g q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)) :
    Tendsto
      (fun v : C(Set.Icc (0 : ℝ) 1, ℝ) ↦
        ‖P.integralOp (fun t u ↦ p t * g u) hf v - P.linearAsymptoticOp γ p hp v‖ / ‖v‖)
      (cobounded C(Set.Icc (0 : ℝ) 1, ℝ)) (𝓝 0) := by
  rw [tendsto_norm_sub_div_norm_cobounded_iff]
  intro ε hε
  let M₀ : ℝ := P.kzConst p + 1
  have hM₀_pos : 0 < M₀ := add_pos_of_nonneg_of_pos (P.kzConst_nonneg p) zero_lt_one
  let ε₁ : ℝ := ε / M₀
  have hε₁_pos : 0 < ε₁ := div_pos hε hM₀_pos
  obtain ⟨ρ, hρ_pos, hbd_g⟩ :=
    tendsto_norm_sub_div_norm_cobounded_iff.mp (tendsto_norm_sub_div_cobounded_real hlim) ε₁
      hε₁_pos
  have hg_compact : IsCompact (g '' Set.Icc (-ρ) ρ) :=
    isCompact_Icc.image_of_continuousOn hg.continuousOn
  obtain ⟨gStar, hgStar⟩ := isBounded_iff_forall_norm_le.mp hg_compact.isBounded
  let B : ℝ := max gStar 0 + |γ| * ρ
  have hB_nonneg : 0 ≤ B := add_nonneg (le_max_right _ _) (mul_nonneg (abs_nonneg γ) hρ_pos.le)
  let R : ℝ := B / ε₁ + 1
  have hR_pos : 0 < R := add_pos_of_nonneg_of_pos (div_nonneg hB_nonneg hε₁_pos.le) zero_lt_one
  refine ⟨R, hR_pos, fun v hvR ↦ ?_⟩
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le hR_pos hvR
  have hB_le : B ≤ ε₁ * ‖v‖ := by
    calc B = ε₁ * (B / ε₁) := by field_simp [hε₁_pos.ne']
      _ ≤ ε₁ * R := mul_le_mul_of_nonneg_left (by dsimp only [R]; linarith) hε₁_pos.le
      _ ≤ ε₁ * ‖v‖ := mul_le_mul_of_nonneg_left hvR hε₁_pos.le
  have hpt_g : ∀ s : ℝ, |g (extendUnitIcc v s) - γ * extendUnitIcc v s| ≤ ε₁ * ‖v‖ := fun s ↦ by
    let y : ℝ := extendUnitIcc v s
    by_cases hy : ρ ≤ |y|
    · have h1 : |g y - γ * y| ≤ ε₁ * |y| := by simpa only [Real.norm_eq_abs] using hbd_g y hy
      exact h1.trans (mul_le_mul_of_nonneg_left (abs_extendUnitIcc_le v s) hε₁_pos.le)
    · have hy_mem : y ∈ Set.Icc (-ρ) ρ := abs_le.mp (not_le.mp hy).le
      have hg_y : |g y| ≤ max gStar 0 :=
        (hgStar (g y) ⟨y, hy_mem, rfl⟩).trans (le_max_left _ _)
      have hγ_y : |γ * y| ≤ |γ| * ρ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (not_le.mp hy).le (abs_nonneg γ)
      calc |g y - γ * y| ≤ |g y| + |γ * y| := abs_sub _ _
        _ ≤ B := add_le_add hg_y hγ_y
        _ ≤ ε₁ * ‖v‖ := hB_le
  let C : ℝ := 1 + (1 / |P.mu|) * ∑ i : Fin (P.m - 1),
      |P.α i| * (P.η (P.rightIdx i) - P.η (P.leftIdx i)) +
    (1 / |P.mu|) * ∑ j : Fin P.m, |P.β j|
  let pStar : ℝ := sSup ((fun t ↦ |p t|) '' Set.Icc 0 1)
  have hC_nn : 0 ≤ C := kernelFactor_nonneg P
  have hpStar_nn : 0 ≤ pStar := supAbsUnitIcc_nonneg p
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg v))).mpr fun t ↦ ?_
  rw [Real.norm_eq_abs, ContinuousMap.sub_apply, NonlocalBVP6.integralOp_apply,
    NonlocalBVP6.linearAsymptoticOp_apply]
  have hint_A : IntervalIntegrable
      (fun s ↦ P.fullGreenKernel t s * (p s * g (extendUnitIcc v s))) volume 0 1 :=
    ((P.continuous_fullGreenKernel.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
      (hp.mul (hg.comp (continuous_extendUnitIcc v)).continuousOn)).intervalIntegrable_of_Icc
      zero_le_one
  have hint_L : IntervalIntegrable
      (fun s ↦ P.fullGreenKernel t s * (γ * p s * extendUnitIcc v s)) volume 0 1 :=
    ((P.continuous_fullGreenKernel.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
      ((continuousOn_const.mul hp).mul (continuousOn_extendUnitIcc v))).intervalIntegrable_of_Icc
      zero_le_one
  have hint_diff : IntervalIntegrable
      (fun s ↦ |P.fullGreenKernel t s * (p s * g (extendUnitIcc v s)) -
        P.fullGreenKernel t s * (γ * p s * extendUnitIcc v s)|) volume 0 1 :=
    (((((P.continuous_fullGreenKernel.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
      (hp.mul (hg.comp (continuous_extendUnitIcc v)).continuousOn)).sub
      ((P.continuous_fullGreenKernel.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
        ((continuousOn_const.mul hp).mul (continuousOn_extendUnitIcc v))))).abs
      ).intervalIntegrable_of_Icc zero_le_one
  have hint_maj : IntervalIntegrable
      (fun s ↦ (C * greenKernel 1 s) * pStar * (ε₁ * ‖v‖)) volume 0 1 :=
    (((continuous_const.mul (continuous_greenKernel.comp
      (continuous_const.prodMk continuous_id))).mul continuous_const).mul
      continuous_const).continuousOn.intervalIntegrable_of_Icc zero_le_one
  rw [← intervalIntegral.integral_sub hint_A hint_L]
  calc |∫ s in (0 : ℝ)..1,
        (P.fullGreenKernel t s * (p s * g (extendUnitIcc v s)) -
          P.fullGreenKernel t s * (γ * p s * extendUnitIcc v s))|
      ≤ ∫ s in (0 : ℝ)..1,
          |P.fullGreenKernel t s * (p s * g (extendUnitIcc v s)) -
            P.fullGreenKernel t s * (γ * p s * extendUnitIcc v s)| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ s in (0 : ℝ)..1, (C * greenKernel 1 s) * pStar * (ε₁ * ‖v‖) := by
        refine intervalIntegral.integral_mono_on zero_le_one hint_diff hint_maj fun s hs ↦ ?_
        have hfac : P.fullGreenKernel t s * (p s * g (extendUnitIcc v s)) -
            P.fullGreenKernel t s * (γ * p s * extendUnitIcc v s) =
            P.fullGreenKernel t s * p s * (g (extendUnitIcc v s) - γ * extendUnitIcc v s) := by
          ring
        rw [hfac, abs_mul, abs_mul]
        exact mul_le_mul
          (mul_le_mul (P.abs_fullGreenKernel_le t.2 hs) (abs_le_supAbsUnitIcc hp hs)
            (abs_nonneg _) (mul_nonneg hC_nn (greenKernel_nonneg ⟨zero_le_one, le_rfl⟩ hs)))
          (hpt_g s) (abs_nonneg _)
          (mul_nonneg (mul_nonneg hC_nn (greenKernel_nonneg ⟨zero_le_one, le_rfl⟩ hs)) hpStar_nn)
    _ = P.kzConst p * (ε₁ * ‖v‖) := by
        have heq : (fun s ↦ (C * greenKernel 1 s) * pStar * (ε₁ * ‖v‖)) =
            fun s ↦ ((pStar * C) * (ε₁ * ‖v‖)) * greenKernel 1 s := funext fun s ↦ by ring
        rw [heq, intervalIntegral.integral_const_mul, P.kzConst_def]
        dsimp only [C, pStar]
        ring
    _ ≤ M₀ * (ε₁ * ‖v‖) :=
        mul_le_mul_of_nonneg_right (by dsimp only [M₀]; linarith)
          (mul_nonneg hε₁_pos.le hv_pos.le)
    _ = ε * ‖v‖ := by
        dsimp only [ε₁]
        field_simp [hM₀_pos.ne']

/-- Under $\mu \neq 0$, $p \in C([0, 1])$, $g \in C(\mathbb{R})$, the two-sided asymptotic limit
$\lim_{|u| \to \infty} g(u)/u = \gamma$ (`cobounded ℝ`), the nonvanishing condition
$\exists t_0 \in (0, 1], p(t_0) g(0) \neq 0$, and $|\gamma| \le 1 / M$, the sixth-order nonlocal
boundary value problem with $f(t, u) = p(t) g(u)$ admits at least one nontrivial $C^6([0, 1])$
solution. -/
theorem exists_nontrivial_bvp6Sol_of_krasnoselskiiZabreiko (P : NonlocalBVP6) (hμ : P.mu ≠ 0)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Set.Icc 0 1)) {g : ℝ → ℝ} (hg : Continuous g) {γ : ℝ}
    (hlim : Tendsto (fun u : ℝ ↦ g u / u) (cobounded ℝ) (𝓝 γ))
    (ht₀ : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1, p t₀ * g 0 ≠ 0) (hγ : |γ| ≤ 1 / P.kzConst p) :
    ∃ u : ℝ → ℝ, IsBVP6Sol P (fun t y ↦ p t * g y) u ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, u t ≠ 0 := by
  have hf : ContinuousOn (fun q : ℝ × ℝ ↦ p q.1 * g q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
    (hp.comp (continuousOn_fst (s := Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)) fun q hq ↦ hq.1).mul
      (hg.comp continuous_snd).continuousOn
  have hA : IsCompletelyContinuousMap (P.integralOp (fun t y ↦ p t * g y) hf) :=
    isCompletelyContinuousMap_integralOp P hf
  obtain ⟨t₀, ht₀_mem, hpg₀⟩ := ht₀
  have hp₀ : p t₀ ≠ 0 := (mul_ne_zero_iff.mp hpg₀).1
  have heig : ¬ Module.End.HasEigenvalue
      (P.linearAsymptoticOp γ p hp : Module.End ℝ C(Set.Icc (0 : ℝ) 1, ℝ)) 1 :=
    not_hasEigenvalue_one_linearAsymptoticOp P hμ hp ⟨t₀, ht₀_mem, hp₀⟩ hγ
  have hlim_op := tendsto_norm_sub_div_cobounded_integralOp P hp hg hlim hf
  obtain ⟨v, hv⟩ := exists_fixedPoint_krasnoselskiiZabreiko hA.continuous
    (fun _ hs ↦ hA.isCompact_closure_image hs) heig hlim_op
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hsol := (isBVP6Sol_extendUnitIcc_iff_isFixedPt P hμ hf v).mpr hv
    rw [hv0, isBVP6Sol_iff, isLinearBVP6Sol_iff] at hsol
    have hIoo : Set.EqOn (fun t ↦ p t * g 0) (fun _ ↦ 0) (Set.Ioo (0 : ℝ) 1) := by
      intro t ht
      have hode := hsol.2.1 t ht
      have h0 : extendUnitIcc (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) = fun _ ↦ 0 :=
        funext extendUnitIcc_zero
      rw [h0, iteratedDerivWithin_const] at hode
      simpa using hode
    have hclos : Set.Icc (0 : ℝ) 1 ⊆ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (zero_ne_one' ℝ)]
    have hIcc : Set.EqOn (fun t ↦ p t * g 0) (fun _ ↦ 0) (Set.Icc 0 1) :=
      Set.EqOn.of_subset_closure hIoo (hp.mul continuousOn_const) continuousOn_const
        Set.Ioo_subset_Icc_self hclos
    exact hpg₀ (hIcc (Set.Ioc_subset_Icc_self ht₀_mem))
  exact (exists_nontrivial_isBVP6Sol_iff_exists_ne_zero_isFixedPt P hμ hf).mpr ⟨v, hv, hv_ne⟩

private lemma poly_w0_bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ 2 - 3 * t ^ 5 + 2 * t ^ 6 ∧ 2 - 3 * t ^ 5 + 2 * t ^ 6 ≤ 2 := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have ht5_le1 : t ^ 5 ≤ 1 := pow_le_one₀ ht0 ht1
  have ht5_let : t ^ 5 ≤ t := by
    calc t ^ 5 = t * t ^ 4 := by ring
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht0 ht1) ht0
      _ = t := mul_one t
  have hfac1 : (2 - 3 * t ^ 5 + 2 * t ^ 6) - 1 =
      (1 - t) * ((1 - t ^ 5) + (t - t ^ 5) + t ^ 2 + t ^ 3 + t ^ 4) := by ring
  have hfac2 : 2 - (2 - 3 * t ^ 5 + 2 * t ^ 6) = t ^ 5 * (3 - 2 * t) := by ring
  have hp1 : 0 ≤ (1 - t) * ((1 - t ^ 5) + (t - t ^ 5) + t ^ 2 + t ^ 3 + t ^ 4) :=
    mul_nonneg h1t (by positivity [sub_nonneg.mpr ht5_le1, sub_nonneg.mpr ht5_let])
  have hp2 : 0 ≤ t ^ 5 * (3 - 2 * t) := mul_nonneg (pow_nonneg ht0 5) (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma iteratedDeriv_w0 (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun x : ℝ ↦ 2 - 3 * x ^ 5 + 2 * x ^ 6) t =
      (if k = 0 then 2 else 0) - 3 * ((Nat.descFactorial 5 k : ℝ) * t ^ (5 - k)) +
        2 * ((Nat.descFactorial 6 k : ℝ) * t ^ (6 - k)) := by
  have hcd1 : ContDiffAt ℝ k (fun _ : ℝ ↦ (2 : ℝ)) t := contDiffAt_const
  have hcd2 : ContDiffAt ℝ k (fun x : ℝ ↦ 3 * x ^ 5) t :=
    contDiffAt_const.mul ((contDiff_id.pow 5).contDiffAt)
  have hcd3 : ContDiffAt ℝ k (fun x : ℝ ↦ 2 * x ^ 6) t :=
    contDiffAt_const.mul ((contDiff_id.pow 6).contDiffAt)
  rw [iteratedDeriv_fun_add (hcd1.sub hcd2) hcd3, iteratedDeriv_fun_sub hcd1 hcd2,
    iteratedDeriv_const, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_pow, iteratedDeriv_pow]

/-- Sharpness counterexample for one-sided asymptotic linearity: replacing `cobounded ℝ`
(`|u| → ∞`) in `exists_nontrivial_bvp6Sol_of_krasnoselskiiZabreiko` by one-sided `atTop`
(`u → +∞`) yields a parameter tuple `(P, p, g)` satisfying `P.mu ≠ 0`, continuity of `p` and `g`,
`Tendsto (fun u ↦ g u / u) atTop (𝓝 0)`, `(∃ t₀ ∈ Set.Ioc 0 1, p t₀ * g 0 ≠ 0)`, and
`|(0 : ℝ)| ≤ 1 / P.kzConst p` for which the sixth-order nonlocal boundary value problem has no
$C^6([0, 1])$ solution. -/
theorem exists_no_bvp6Sol_of_tendsto_atTop_only :
    ∃ (P : NonlocalBVP6) (p g : ℝ → ℝ),
      P.mu ≠ 0 ∧ ContinuousOn p (Set.Icc 0 1) ∧ Continuous g ∧
        Tendsto (fun u : ℝ ↦ g u / u) atTop (𝓝 0) ∧
        (∃ t₀ ∈ Set.Ioc (0 : ℝ) 1, p t₀ * g 0 ≠ 0) ∧
        |(0 : ℝ)| ≤ 1 / P.kzConst p ∧
        ¬ ∃ u : ℝ → ℝ, IsBVP6Sol P (fun t y ↦ p t * g y) u := by
  let P : NonlocalBVP6 :=
    { m := 2
      hm := le_rfl
      α := ![0]
      β := ![0, 2]
      η := ![1 / 2, 1]
      η_pos := by norm_num
      η_strictMono := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp at hab ⊢; norm_num
      η_le_one := by norm_num }
  let w₀ : ℝ → ℝ := fun t ↦ 2 - 3 * t ^ 5 + 2 * t ^ 6
  let p : ℝ → ℝ := fun t ↦ -1440 / max 1 (w₀ t)
  let g : ℝ → ℝ := fun u ↦ min u 0 - 1
  have hP_mu : P.mu = -1 := by
    rw [NonlocalBVP6.mu_def]
    simp [P, Fin.sum_univ_two]
    norm_num
  have hμ_ne : P.mu ≠ 0 := by rw [hP_mu]; norm_num
  have hp_cont : ContinuousOn p (Set.Icc 0 1) := by
    have hcont : Continuous p := by
      refine Continuous.div continuous_const
        (continuous_const.max (by dsimp only [w₀]; fun_prop)) fun t ↦ ?_
      exact (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    exact hcont.continuousOn
  have hg_cont : Continuous g := (continuous_id.min continuous_const).sub continuous_const
  have hlim_top : Tendsto (fun u : ℝ ↦ g u / u) atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ (-1 : ℝ) / u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    dsimp only [g]
    rw [min_eq_right hu]
    ring
  have hp1 : p 1 = -1440 := by
    dsimp only [p, w₀]
    norm_num
  have ht₀ : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1, p t₀ * g 0 ≠ 0 := by
    refine ⟨1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
    rw [hp1]
    norm_num [g]
  have hγ_le : |(0 : ℝ)| ≤ 1 / P.kzConst p := by
    rw [abs_zero]
    exact div_nonneg zero_le_one (P.kzConst_nonneg p)
  have hno : ¬ ∃ u : ℝ → ℝ, IsBVP6Sol P (fun t y ↦ p t * g y) u := by
    rintro ⟨u, hu_sol⟩
    have hu_cont : ContinuousOn u (Set.Icc 0 1) :=
      ((isLinearBVP6Sol_iff _ _ _).mp ((isBVP6Sol_iff _ _ _).mp hu_sol)).1.continuousOn
    have hfull_eq : ∀ t s : ℝ, P.fullGreenKernel t s = greenKernel t s - 2 * greenKernel 1 s :=
      fun t s ↦ by
        rw [NonlocalBVP6.fullGreenKernel_def, hP_mu]
        simp [P, Fin.sum_univ_two]
        ring
    have hfull_le : ∀ {t s : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 →
        P.fullGreenKernel t s ≤ -greenKernel 1 s := fun {t s} ht hs ↦ by
      rw [hfull_eq t s]
      linarith [greenKernel_le_one ht hs]
    have hp_eq_div : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → p s = -1440 / w₀ s := fun {s} hs ↦ by
      dsimp only [p]
      rw [max_eq_right (poly_w0_bounds hs).1]
    have hp_mul_w0 : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → p s * w₀ s = -1440 := fun {s} hs ↦ by
      rw [hp_eq_div hs]
      have hw_pos : 0 < w₀ s := lt_of_lt_of_le zero_lt_one (poly_w0_bounds hs).1
      field_simp [hw_pos.ne']
    have hp_le_neg720 : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → p s ≤ -720 := fun {s} hs ↦ by
      have hw_pos : 0 < w₀ s := lt_of_lt_of_le zero_lt_one (poly_w0_bounds hs).1
      have hw_le2 : w₀ s ≤ 2 := (poly_w0_bounds hs).2
      have hdiv : (720 : ℝ) ≤ 1440 / w₀ s := by
        rw [le_div_iff₀ hw_pos]
        linarith
      rw [hp_eq_div hs, neg_div]
      linarith
    have hkernel_prod_ge : ∀ {t s : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 →
        720 * greenKernel 1 s ≤ P.fullGreenKernel t s * p s := fun {t s} ht hs ↦ by
      have hG_nn : 0 ≤ greenKernel 1 s := greenKernel_nonneg ⟨zero_le_one, le_rfl⟩ hs
      have h1 : greenKernel 1 s ≤ -P.fullGreenKernel t s := by linarith [hfull_le ht hs]
      have h2 : (720 : ℝ) ≤ -p s := by linarith [hp_le_neg720 hs]
      have hmul : 720 * greenKernel 1 s ≤ (-p s) * (-P.fullGreenKernel t s) :=
        mul_le_mul h2 h1 hG_nn (by linarith)
      linarith
    have hpg_cont : ContinuousOn (fun t ↦ p t * g (u t)) (Set.Icc 0 1) :=
      hp_cont.mul (hg_cont.comp_continuousOn hu_cont)
    have hu_int : Set.EqOn u (P.linearSol fun s ↦ p s * g (u s)) (Set.Icc 0 1) :=
      (P.isLinearBVP6Sol_iff_eq hμ_ne hpg_cont).mp ((isBVP6Sol_iff _ _ _).mp hu_sol)
    have hu_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, u t ≤ 0 := fun t ht ↦ by
      rw [hu_int ht, P.linearSol_def]
      have hint_u : IntervalIntegrable
          (fun s ↦ P.fullGreenKernel t s * (p s * g (u s))) volume 0 1 :=
        ((P.continuous_fullGreenKernel.comp
          (continuous_const.prodMk continuous_id)).continuousOn.mul
          hpg_cont).intervalIntegrable_of_Icc zero_le_one
      calc ∫ s in (0 : ℝ)..1, P.fullGreenKernel t s * (p s * g (u s))
          ≤ ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
            refine intervalIntegral.integral_mono_on zero_le_one hint_u intervalIntegrable_const
              fun s hs ↦ ?_
            have hkp : 0 ≤ P.fullGreenKernel t s * p s :=
              le_trans (mul_nonneg (by norm_num) (greenKernel_nonneg ⟨zero_le_one, le_rfl⟩ hs))
                (hkernel_prod_ge ht hs)
            have hg_neg : g (u s) ≤ -1 := by
              dsimp only [g]
              linarith [min_le_right (u s) 0]
            calc P.fullGreenKernel t s * (p s * g (u s))
                = (P.fullGreenKernel t s * p s) * g (u s) := by ring
              _ ≤ (P.fullGreenKernel t s * p s) * 0 :=
                mul_le_mul_of_nonneg_left (by linarith) hkp
              _ = 0 := mul_zero _
        _ = 0 := intervalIntegral.integral_zero
    have hw0_sol : IsLinearBVP6Sol P (fun t ↦ p t * w₀ t) w₀ := by
      have hw0_cd : ContDiff ℝ 6 w₀ := by dsimp only [w₀]; fun_prop
      have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
      rw [isLinearBVP6Sol_iff]
      refine ⟨hw0_cd.contDiffOn, fun t ht ↦ ?_, fun j hj ↦ ?_, ?_, ?_⟩
      · have htI : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
        rw [iteratedDerivWithin_eq_iteratedDeriv huniq hw0_cd.contDiffAt htI]
        dsimp only [w₀]
        rw [iteratedDeriv_w0 6 t, hp_mul_w0 htI]
        norm_num
      · have hw0_cdj : ContDiff ℝ j w₀ := by dsimp only [w₀]; fun_prop
        rw [iteratedDerivWithin_eq_iteratedDeriv huniq hw0_cdj.contDiffAt ⟨le_rfl, zero_le_one⟩]
        dsimp only [w₀]
        rw [iteratedDeriv_w0 j 0]
        have hj0 : j ≠ 0 := by have := hj.1; omega
        have hj5 : 5 - j ≠ 0 := by have := hj.2; omega
        have hj6 : 6 - j ≠ 0 := by have := hj.2; omega
        simp [hj0, hj5, hj6]
      · have hw0_cd2 : ContDiff ℝ 2 w₀ := by dsimp only [w₀]; fun_prop
        rw [iteratedDerivWithin_eq_iteratedDeriv huniq hw0_cd2.contDiffAt ⟨zero_le_one, le_rfl⟩]
        dsimp only [w₀]
        rw [iteratedDeriv_w0 2 1]
        norm_num
      · simp [P, w₀, Fin.sum_univ_two]
        norm_num
    have hpw0_cont : ContinuousOn (fun t ↦ p t * w₀ t) (Set.Icc 0 1) :=
      hp_cont.mul (by dsimp only [w₀]; fun_prop : Continuous w₀).continuousOn
    have hw0_int : Set.EqOn w₀ (P.linearSol fun s ↦ p s * w₀ s) (Set.Icc 0 1) :=
      (P.isLinearBVP6Sol_iff_eq hμ_ne hpw0_cont).mp hw0_sol
    have hratio_cont : ContinuousOn (fun t ↦ -u t / w₀ t) (Set.Icc 0 1) :=
      (hu_cont.neg).div (by dsimp only [w₀]; fun_prop : Continuous w₀).continuousOn
        fun t ht ↦ (lt_of_lt_of_le zero_lt_one (poly_w0_bounds ht).1).ne'
    obtain ⟨tStar, htStar, htStar_min⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hratio_cont
    let m₀ : ℝ := -u tStar / w₀ tStar
    have hw_tStar_pos : 0 < w₀ tStar := lt_of_lt_of_le zero_lt_one (poly_w0_bounds htStar).1
    have hm₀_eq : m₀ * w₀ tStar = -u tStar := by
      dsimp only [m₀]
      field_simp [hw_tStar_pos.ne']
    have hm₀_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, m₀ * w₀ s ≤ -u s := fun s hs ↦ by
      have hw_s_pos : 0 < w₀ s := lt_of_lt_of_le zero_lt_one (poly_w0_bounds hs).1
      exact (le_div_iff₀ hw_s_pos).mp (htStar_min hs)
    have hint_kp : IntervalIntegrable (fun s ↦ P.fullGreenKernel tStar s * p s) volume 0 1 :=
      ((P.continuous_fullGreenKernel.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
        hp_cont).intervalIntegrable_of_Icc zero_le_one
    have hint_kpu : IntervalIntegrable
        (fun s ↦ (P.fullGreenKernel tStar s * p s) * (-u s)) volume 0 1 :=
      (((P.continuous_fullGreenKernel.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
        hp_cont).mul hu_cont.neg).intervalIntegrable_of_Icc zero_le_one
    have hint_kpw : IntervalIntegrable
        (fun s ↦ (P.fullGreenKernel tStar s * p s) * (m₀ * w₀ s)) volume 0 1 :=
      (((P.continuous_fullGreenKernel.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
        hp_cont).mul (continuousOn_const.mul
        (by dsimp only [w₀]; fun_prop : Continuous w₀).continuousOn)).intervalIntegrable_of_Icc
        zero_le_one
    have hint_720 : IntervalIntegrable (fun s ↦ (720 : ℝ) * greenKernel 1 s) volume 0 1 :=
      (continuous_const.mul (continuous_greenKernel.comp
        (continuous_const.prodMk continuous_id))).continuousOn.intervalIntegrable_of_Icc
        zero_le_one
    have hu_neg_eq : -u tStar =
        (∫ s in (0 : ℝ)..1, (P.fullGreenKernel tStar s * p s) * (-u s)) +
          ∫ s in (0 : ℝ)..1, P.fullGreenKernel tStar s * p s := by
      have hu_tStar := hu_int htStar
      rw [P.linearSol_def] at hu_tStar
      have heq_g : Set.EqOn (fun s ↦ P.fullGreenKernel tStar s * (p s * g (u s)))
          (fun s ↦ -(P.fullGreenKernel tStar s * p s * (-u s) +
            P.fullGreenKernel tStar s * p s)) (Set.uIcc 0 1) := fun s hs ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hs
        dsimp only [g]
        rw [min_eq_left (hu_nonpos s hs)]
        ring
      rw [hu_tStar, intervalIntegral.integral_congr heq_g, intervalIntegral.integral_neg,
        intervalIntegral.integral_add hint_kpu hint_kp]
      ring
    have hlow1 : m₀ * w₀ tStar ≤ ∫ s in (0 : ℝ)..1, (P.fullGreenKernel tStar s * p s) * (-u s) := by
      have hw_eq : m₀ * w₀ tStar =
          ∫ s in (0 : ℝ)..1, (P.fullGreenKernel tStar s * p s) * (m₀ * w₀ s) := by
        have hw0_tStar := hw0_int htStar
        rw [P.linearSol_def] at hw0_tStar
        have heq_w : (fun s ↦ (P.fullGreenKernel tStar s * p s) * (m₀ * w₀ s)) =
            fun s ↦ m₀ * (P.fullGreenKernel tStar s * (p s * w₀ s)) := funext fun s ↦ by ring
        rw [heq_w, intervalIntegral.integral_const_mul, ← hw0_tStar]
      rw [hw_eq]
      refine intervalIntegral.integral_mono_on zero_le_one hint_kpw hint_kpu fun s hs ↦ ?_
      have hkp : 0 ≤ P.fullGreenKernel tStar s * p s :=
        le_trans (mul_nonneg (by norm_num) (greenKernel_nonneg ⟨zero_le_one, le_rfl⟩ hs))
          (hkernel_prod_ge htStar hs)
      exact mul_le_mul_of_nonneg_left (hm₀_le s hs) hkp
    have hlow2 : (1 / 2 : ℝ) ≤ ∫ s in (0 : ℝ)..1, P.fullGreenKernel tStar s * p s := by
      calc (1 / 2 : ℝ) = ∫ s in (0 : ℝ)..1, (720 : ℝ) * greenKernel 1 s := by
            rw [intervalIntegral.integral_const_mul, integral_greenKernel_one]
            norm_num
        _ ≤ ∫ s in (0 : ℝ)..1, P.fullGreenKernel tStar s * p s :=
            intervalIntegral.integral_mono_on zero_le_one hint_720 hint_kp fun s hs ↦
              hkernel_prod_ge htStar hs
    linarith
  exact ⟨P, p, g, hμ_ne, hp_cont, hg_cont, hlim_top, ht₀, hγ_le, hno⟩

end Papers.arxiv_2311_02755
