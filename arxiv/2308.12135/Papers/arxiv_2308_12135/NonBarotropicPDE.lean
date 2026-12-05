module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistühler,
   "On Phase Boundaries in Relativistic Korteweg Fluids", arXiv:2308.12135 (v1),
   https://arxiv.org/abs/2308.12135. Original paper copyright (c) 2023 Heinrich Freistühler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md.
-/

public import Papers.arxiv_2308_12135.KortewegPDE
public import Papers.arxiv_2308_12135.VanDerWaals

/-!
# Relativistic Non-Barotropic Euler and Euler–Korteweg PDEs

Formalization of the PDE and thermodynamic foundations of Section 5 (`\label{Eulernonbaro}`–
`\label{defKofn}`, `lines 653–720`) of Heinrich Freistühler, *On Phase Boundaries in Relativistic
Korteweg Fluids* (`arXiv:2308.12135v1`, `main.tex`). All results are
proved under standard Lean axioms.

## Main declarations

* **Non-barotropic EOS, Erratum 5 & smooth entropy conservation**:
  * `Papers.arxiv_2308_12135.particleCurrent` ($N^\beta = n U^\beta$).
  * `Papers.arxiv_2308_12135.nonBarotropicPressure` (repaired `\label{reltilderhotildep}`:
    $\tilde p(n, s) = n\,\partial_n\tilde\rho(n, s) - \tilde\rho(n, s)$) and
    `Papers.arxiv_2308_12135.nonBarotropicPressureLit` (literal line 669 formula).
  * `Papers.arxiv_2308_12135.not_isentropic_and_pos_nonBarotropicPressureLit`: Erratum 5
    counterexample on $\tilde\rho(n, s) = e^s\,\mathrm{polyVdW}(n)$.
  * `Papers.arxiv_2308_12135.entropyDiv_eq_zero_iff_materialDeriv_eq_zero`,
    `Papers.arxiv_2308_12135.tensorDiv_nonBarotropicIdealStressTensor_eq`,
    `Papers.arxiv_2308_12135.minkowskiInner_tensorDiv_nonBarotropicIdealStressTensor_eq`, and
    `Papers.arxiv_2308_12135.materialDeriv_entropy_eq_zero_of_nonBarotropicEuler`: derivation of
    $U^\beta s_{,\beta} = 0$ and $(S U^\beta)_{,\beta} = 0$ for smooth solutions of
    `\eqref{Eulernonbaro}`.
  * `Papers.arxiv_2308_12135.nonBarotropicEuler_const_entropy_iff`: equivalence of the
    constant-entropy ($s \equiv s_*$) non-barotropic Euler system with the barotropic system for
    $r(n) = \tilde\rho(n, s_*)$.
* **Non-barotropic Euler–Korteweg system, isentropic reduction & van der Waals scaling**:
  * `Papers.arxiv_2308_12135.nonBarotropicExtendedEnergy`,
    `Papers.arxiv_2308_12135.nonBarotropicVariationalN`,
    `Papers.arxiv_2308_12135.nonBarotropicExtendedPressure`,
    `Papers.arxiv_2308_12135.nonBarotropicKortewegNonScalar`,
    `Papers.arxiv_2308_12135.nonBarotropicKortewegTensor`, and
    `Papers.arxiv_2308_12135.nonBarotropicKortewegStressTensor`.
  * Constant-entropy ($s \equiv s_*$) reduction theorems (`*_const_entropy` and
    `tensorDiv_nonBarotropicKortewegStressTensor_const_entropy`) identifying the non-barotropic
    Korteweg system with `KortewegPDE.lean` at $r(n) = \tilde\rho(n, s_*)$ and
    $\kappa(n) = \kappa_{\mathrm{NB}}(n, s_*)$.
  * `Papers.arxiv_2308_12135.isVanDerWaalsEOS_const_mul`,
    `Papers.arxiv_2308_12135.instIsVanDerWaalsEOSExpMulPolyVdW`, and
    `Papers.arxiv_2308_12135.exists_vapor_pressure_ge_exp_mul_polyVdW`: non-barotropic van der
    Waals witness $\tilde\rho(n, s) = e^s\,\mathrm{polyVdW}(n)$ at every $s_* \in \mathbb{R}$.

## Source correspondence

* `\label{Eulernonbaro}`–`\label{ristilderho}` (`lines 654–687`): `particleCurrent`,
  `nonBarotropicPressure`, `nonBarotropicPressureLit`,
  `not_isentropic_and_pos_nonBarotropicPressureLit`,
  `entropyDiv_eq_zero_iff_materialDeriv_eq_zero`,
  `materialDeriv_entropy_eq_zero_of_nonBarotropicEuler`, `nonBarotropicEuler_const_entropy_iff`.
* `\label{barrhons}`–`\label{defKofn}` (`lines 688–720`): `nonBarotropicExtendedEnergy`,
  `nonBarotropicVariationalN`, `nonBarotropicExtendedPressure`,
  `nonBarotropicKortewegNonScalar`, `nonBarotropicKortewegTensor`,
  `nonBarotropicKortewegStressTensor`, and constant-entropy reduction theorems.

## Formalization Notes

In `arXiv:2308.12135v1`, Section 5 (`\label{reltilderhotildep}`, `line 669`) prints
$\tilde p(n, s) = n\tilde\rho(n, s) - \tilde\rho(n, s)$, omitting the partial derivative
$\partial/\partial n$ on the first term. The thermodynamic Legendre relation and the paper's own
isentropic specialization (`lines 682–687`) require
$\tilde p(n, s) = n\,\partial_n\tilde\rho(n, s) - \tilde\rho(n, s)$ (`nonBarotropicPressure`):
for $\tilde\rho(n, s) = e^s\,\mathrm{polyVdW}(n)$ at $s = 0$, the literal formula vanishes at
$n = 1$ (disagreeing with $\check p(1) > 0$) and becomes negative at $n = 1/2$
(`not_isentropic_and_pos_nonBarotropicPressureLit`).
-/

@[expose] public section

noncomputable section

open Filter PseudoEuclidean Set Topology
open scoped BigOperators ContDiff

namespace Papers.arxiv_2308_12135

section NonBarotropicEuler

/-- Particle number current 4-vector $N^\beta = n U^\beta$. -/
def particleCurrent (n : (Fin 4 → ℝ) → ℝ) (U : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  n x • U x

/-- Definitional unfolding lemma for `particleCurrent`. -/
theorem particleCurrent_def (n : (Fin 4 → ℝ) → ℝ) (U : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) :
    particleCurrent n U x = n x • U x := rfl

@[simp, grind =]
theorem particleCurrent_apply (n : (Fin 4 → ℝ) → ℝ) (U : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (β : Fin 4) :
    particleCurrent n U x β = n x * U x β := rfl

@[simp, grind =]
theorem particleCurrent_zero (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    particleCurrent 0 U x = 0 := by simp [particleCurrent_def]

/-- Divergence of `particleCurrent` expressed in scalar-multiple form `vecDiv (fun y ↦ n y • U y)`.
-/
theorem vecDiv_particleCurrent_eq (n : (Fin 4 → ℝ) → ℝ) (U : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) :
    vecDiv (particleCurrent n U) x = vecDiv (fun y ↦ n y • U y) x := rfl

/-- Repaired non-barotropic pressure law
$\tilde p(n, s) = n\,\partial_n\tilde\rho(n, s) - \tilde\rho(n, s)$.
-/
def nonBarotropicPressure (ρTilde : ℝ → ℝ → ℝ) (n s : ℝ) : ℝ :=
  n * deriv (fun m ↦ ρTilde m s) n - ρTilde n s

/-- Definitional unfolding lemma for `nonBarotropicPressure`. -/
theorem nonBarotropicPressure_def (ρTilde : ℝ → ℝ → ℝ) (n s : ℝ) :
    nonBarotropicPressure ρTilde n s = n * deriv (fun m ↦ ρTilde m s) n - ρTilde n s := rfl

/-- At fixed specific entropy $s$, `nonBarotropicPressure` coincides with `barotropicPressure`
of $m \mapsto \tilde\rho(m, s)$. -/
theorem nonBarotropicPressure_eq_barotropicPressure (ρTilde : ℝ → ℝ → ℝ) (n s : ℝ) :
    nonBarotropicPressure ρTilde n s = barotropicPressure (fun m ↦ ρTilde m s) n := rfl

@[simp, grind =]
theorem nonBarotropicPressure_add_self (ρTilde : ℝ → ℝ → ℝ) (n s : ℝ) :
    nonBarotropicPressure ρTilde n s + ρTilde n s = n * deriv (fun m ↦ ρTilde m s) n := by
  rw [nonBarotropicPressure_def]; ring

@[simp, grind =]
theorem add_nonBarotropicPressure_self (ρTilde : ℝ → ℝ → ℝ) (n s : ℝ) :
    ρTilde n s + nonBarotropicPressure ρTilde n s = n * deriv (fun m ↦ ρTilde m s) n := by
  rw [nonBarotropicPressure_def]; ring

/-- Literal printed expression $n\tilde\rho(n, s) - \tilde\rho(n, s)$ in `\label{reltilderhotildep}`
(omitting the partial derivative $\partial_n$). -/
def nonBarotropicPressureLit (ρTilde : ℝ → ℝ → ℝ) (n s : ℝ) : ℝ :=
  n * ρTilde n s - ρTilde n s

/-- Definitional unfolding lemma for `nonBarotropicPressureLit`. -/
theorem nonBarotropicPressureLit_def (ρTilde : ℝ → ℝ → ℝ) (n s : ℝ) :
    nonBarotropicPressureLit ρTilde n s = n * ρTilde n s - ρTilde n s := rfl

/-- Counterexample for the literal formula `\label{reltilderhotildep}`: on
$\tilde\rho(n, s) = e^s\,\mathrm{polyVdW}(n)$, at $s = 0$ and $n = 1$ the literal pressure is $0$
whereas the isentropic barotropic pressure $\check p(1)$ is strictly positive, and at $n = 1/2$ the
literal pressure is strictly negative. -/
theorem not_isentropic_and_pos_nonBarotropicPressureLit :
    let ρTilde : ℝ → ℝ → ℝ := fun n s ↦ Real.exp s * polyVdW n
    nonBarotropicPressureLit ρTilde 1 0 = 0 ∧
      0 < barotropicPressure (fun m ↦ ρTilde m 0) 1 ∧
      nonBarotropicPressureLit ρTilde 1 0 ≠ barotropicPressure (fun m ↦ ρTilde m 0) 1 ∧
      nonBarotropicPressureLit ρTilde (1 / 2) 0 < 0 := by
  intro ρTilde
  have hr0 : (fun m ↦ ρTilde m 0) = polyVdW := by ext m; simp [ρTilde]
  have hp1 : 0 < barotropicPressure (fun m ↦ ρTilde m 0) 1 := by
    rw [hr0]; exact IsBarotropicFluidEOS.barotropicPressure_pos one_pos
  have hlit1 : nonBarotropicPressureLit ρTilde 1 0 = 0 := by
    simp [nonBarotropicPressureLit_def]
  have hlit_half : nonBarotropicPressureLit ρTilde (1 / 2) 0 < 0 := by
    rw [nonBarotropicPressureLit_def]
    have hpos : 0 < polyVdW (1 / 2) := IsBarotropicFluidEOS.pos (1 / 2) (by norm_num)
    simp only [ρTilde, Real.exp_zero, one_mul]
    linarith
  exact ⟨hlit1, hp1, by rw [hlit1]; exact hp1.ne, hlit_half⟩

/-- Product-rule expansion of the entropy current divergence $((n s) U^\beta)_{,\beta}$ in terms of
the particle-current divergence $(n U^\beta)_{,\beta}$ and the material derivative
$U^\beta s_{,\beta}$. -/
theorem vecDiv_entropyCurrent_eq {n s : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {x : Fin 4 → ℝ} (hn : DifferentiableAt ℝ n x) (hs : DifferentiableAt ℝ s x)
    (hU : ∀ β : Fin 4, DifferentiableAt ℝ (fun y ↦ U y β) x) :
    vecDiv (fun y ↦ (n y * s y) • U y) x =
      s x * vecDiv (particleCurrent n U) x + n x * ∑ β : Fin 4, U x β * partialDeriv β s x := by
  have hrew : (fun y ↦ (n y * s y) • U y) = fun y ↦ s y • particleCurrent n U y := by
    ext y β; simp [particleCurrent_def, smul_eq_mul]; ring
  have hpc : ∀ β : Fin 4, DifferentiableAt ℝ (fun y ↦ particleCurrent n U y β) x :=
    fun β ↦ hn.fun_mul (hU β)
  rw [hrew, vecDiv_smul hs hpc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun β _ ↦ by simp only [particleCurrent_apply]; ring

/-- Along any differentiable flow with $n(x) \ne 0$ and $(n U^\beta)_{,\beta} = 0$, entropy
conservation $((n s) U^\beta)_{,\beta} = 0$ holds iff specific entropy is stationary along particle
paths ($U^\beta s_{,\beta} = 0$). -/
theorem entropyDiv_eq_zero_iff_materialDeriv_eq_zero
    {n s : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hn : DifferentiableAt ℝ n x) (hs : DifferentiableAt ℝ s x)
    (hU : ∀ β : Fin 4, DifferentiableAt ℝ (fun y ↦ U y β) x)
    (hn_ne : n x ≠ 0) (hN : vecDiv (particleCurrent n U) x = 0) :
    vecDiv (fun y ↦ (n y * s y) • U y) x = 0 ↔
      ∑ β : Fin 4, U x β * partialDeriv β s x = 0 := by
  rw [vecDiv_entropyCurrent_eq hn hs hU, hN, mul_zero, zero_add]
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hn_ne, fun h ↦ by rw [h, mul_zero]⟩

private lemma differentiableAt_partial_rhoTilde_n {ρTilde : ℝ → ℝ → ℝ}
    {n s : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hρ : ContDiffAt ℝ 2 (Function.uncurry ρTilde) (n x, s x))
    (hn : DifferentiableAt ℝ n x) (hs : DifferentiableAt ℝ s x) :
    DifferentiableAt ℝ (fun y ↦ deriv (fun m ↦ ρTilde m (s y)) (n y)) x := by
  let F : ℝ × ℝ → ℝ := Function.uncurry ρTilde
  let G : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ F p (1, 0)
  have hG_diff : DifferentiableAt ℝ G (n x, s x) :=
    ((hρ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have hns_diff : DifferentiableAt ℝ (fun y ↦ (n y, s y)) x :=
    (hn.hasFDerivAt.prodMk hs.hasFDerivAt).differentiableAt
  have hevF : ∀ᶠ p in 𝓝 (n x, s x), DifferentiableAt ℝ F p :=
    ((hρ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono
      fun _ hp ↦ hp.differentiableAt one_ne_zero
  have hev : (fun y ↦ deriv (fun m ↦ ρTilde m (s y)) (n y)) =ᶠ[𝓝 x] fun y ↦ G (n y, s y) :=
    (hns_diff.continuousAt.tendsto.eventually hevF).mono fun y hdF ↦ by
      have ht : HasDerivAt (fun m : ℝ ↦ (m, s y)) (1, 0) (n y) :=
        (hasDerivAt_id (n y)).prodMk (hasDerivAt_const (n y) (s y))
      exact (hdF.hasFDerivAt.comp_hasDerivAt (n y) ht).deriv
  have hGns : DifferentiableAt ℝ (fun y ↦ G (n y, s y)) x := by
    simpa [Function.comp_def] using hG_diff.comp x hns_diff
  exact hGns.congr_of_eventuallyEq hev

/-- Divergence identity for the non-barotropic ideal stress-energy tensor
$T^{\alpha\beta} = \tilde\rho(n, s) U^\alpha U^\beta + \tilde p(n, s) \Pi^{\alpha\beta}$:
$T^{\alpha\beta}_{,\beta} = (n U^\beta)_{,\beta}\,\tilde\rho_n\,U^\alpha +
n\left(U^\beta(\tilde\rho_n U^\alpha)_{,\beta} + \tilde\rho_n^{,\alpha}\right) -
\tilde\rho_s\,s^{,\alpha}$. -/
theorem tensorDiv_nonBarotropicIdealStressTensor_eq {ρTilde : ℝ → ℝ → ℝ}
    {n s : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hρ : ContDiffAt ℝ 2 (Function.uncurry ρTilde) (n x, s x))
    (hn : DifferentiableAt ℝ n x) (hs : DifferentiableAt ℝ s x)
    (hU : ∀ α : Fin 4, DifferentiableAt ℝ (fun y ↦ U y α) x) (α : Fin 4) :
    tensorDiv (idealStressTensor (fun y ↦ ρTilde (n y) (s y))
        (fun y ↦ nonBarotropicPressure ρTilde (n y) (s y)) U) x α =
      vecDiv (particleCurrent n U) x * deriv (fun m ↦ ρTilde m (s x)) (n x) * U x α +
        n x * eulerEOM (fun y ↦ deriv (fun m ↦ ρTilde m (s y)) (n y)) U x α -
        deriv (fun σ ↦ ρTilde (n x) σ) (s x) * gradContravariant s x α := by
  let fn : (Fin 4 → ℝ) → ℝ := fun y ↦ deriv (fun m ↦ ρTilde m (s y)) (n y)
  have hfn : DifferentiableAt ℝ fn x := differentiableAt_partial_rhoTilde_n hρ hn hs
  have hF_diff : DifferentiableAt ℝ (Function.uncurry ρTilde) (n x, s x) :=
    (hρ.of_le (by norm_num)).differentiableAt one_ne_zero
  have hns_diff : DifferentiableAt ℝ (fun y ↦ (n y, s y)) x :=
    (hn.hasFDerivAt.prodMk hs.hasFDerivAt).differentiableAt
  have hρns : DifferentiableAt ℝ (fun y ↦ ρTilde (n y) (s y)) x := by
    simpa [Function.comp_def] using hF_diff.comp x hns_diff
  have hp_diff : DifferentiableAt ℝ (fun y ↦ nonBarotropicPressure ρTilde (n y) (s y)) x := by
    rw [show (fun y ↦ nonBarotropicPressure ρTilde (n y) (s y)) =
        fun y ↦ n y * fn y - ρTilde (n y) (s y) from
      funext fun y ↦ nonBarotropicPressure_def ρTilde (n y) (s y)]
    exact (hn.mul hfn).sub hρns
  have hT1 : ∀ γ β : Fin 4, DifferentiableAt ℝ (fun y ↦ (n y * fn y) * U y γ * U y β) x :=
    fun γ β ↦ ((hn.mul hfn).mul (hU γ)).mul (hU β)
  have hT2 : ∀ γ β : Fin 4, DifferentiableAt ℝ
      (fun y ↦ nonBarotropicPressure ρTilde (n y) (s y) * minkowskiMetric γ β) x :=
    fun γ β ↦ hp_diff.mul_const (minkowskiMetric γ β)
  have hsplit : idealStressTensor (fun y ↦ ρTilde (n y) (s y))
      (fun y ↦ nonBarotropicPressure ρTilde (n y) (s y)) U =
      fun y ↦ (fun γ β ↦ (n y * fn y) * U y γ * U y β) +
        (fun γ β ↦ nonBarotropicPressure ρTilde (n y) (s y) * minkowskiMetric γ β) := by
    ext y γ β
    rw [idealStressTensor_eq_add_metric, add_nonBarotropicPressure_self]
    rfl
  rw [hsplit, tensorDiv_add hT1 hT2 α]
  have hgrad_ρ : gradContravariant (fun y ↦ ρTilde (n y) (s y)) x α =
      fn x * gradContravariant n x α +
        deriv (fun σ ↦ ρTilde (n x) σ) (s x) * gradContravariant s x α := by
    have hpd := partialDeriv_comp_two (α := α) hF_diff hn hs
    dsimp only [Function.uncurry] at hpd
    simp only [gradContravariant_def, hpd, fn]; ring
  have hdiv2 : tensorDiv
      (fun y γ β ↦ nonBarotropicPressure ρTilde (n y) (s y) * minkowskiMetric γ β) x α =
      n x * gradContravariant fn x α -
        deriv (fun σ ↦ ρTilde (n x) σ) (s x) * gradContravariant s x α := by
    rw [tensorDiv_mul_minkowskiMetric hp_diff α,
      show (fun y ↦ nonBarotropicPressure ρTilde (n y) (s y)) =
        fun y ↦ n y * fn y - ρTilde (n y) (s y) from
        funext fun y ↦ nonBarotropicPressure_def ρTilde (n y) (s y),
      gradContravariant_sub (hn.fun_mul hfn) hρns α, gradContravariant_mul hn hfn α, hgrad_ρ]
    ring
  rw [tensorDiv_mul_vec_eulerEOM hn hfn hU α, hdiv2, eulerEOM_def]
  change (vecDiv (particleCurrent n U) x * fn x * U x α + _) + _ = _
  ring

/-- Projection of $T^{\alpha\beta}_{,\beta}$ along a unit timelike 4-velocity $U$:
$U_\alpha T^{\alpha\beta}_{,\beta} = -(n U^\beta)_{,\beta}\,\tilde\rho_n -
\tilde\rho_s\,(U^\beta s_{,\beta})$. -/
theorem minkowskiInner_tensorDiv_nonBarotropicIdealStressTensor_eq
    {Ω : Set (Fin 4 → ℝ)} (hΩ : IsOpen Ω) {ρTilde : ℝ → ℝ → ℝ}
    {n s : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hU : ∀ y ∈ Ω, IsUnitTimelike (U y)) {x : Fin 4 → ℝ} (hx : x ∈ Ω)
    (hρ : ContDiffAt ℝ 2 (Function.uncurry ρTilde) (n x, s x))
    (hn : DifferentiableAt ℝ n x) (hs : DifferentiableAt ℝ s x)
    (hU_diff : ∀ α : Fin 4, DifferentiableAt ℝ (fun y ↦ U y α) x) :
    minkowskiInner (U x) (tensorDiv (idealStressTensor (fun y ↦ ρTilde (n y) (s y))
        (fun y ↦ nonBarotropicPressure ρTilde (n y) (s y)) U) x) =
      -vecDiv (particleCurrent n U) x * deriv (fun m ↦ ρTilde m (s x)) (n x) -
        deriv (fun σ ↦ ρTilde (n x) σ) (s x) * ∑ β : Fin 4, U x β * partialDeriv β s x := by
  let fn : (Fin 4 → ℝ) → ℝ := fun y ↦ deriv (fun m ↦ ρTilde m (s y)) (n y)
  have hfn : DifferentiableAt ℝ fn x := differentiableAt_partial_rhoTilde_n hρ hn hs
  have hdiv :
      tensorDiv (idealStressTensor (fun y ↦ ρTilde (n y) (s y))
          (fun y ↦ nonBarotropicPressure ρTilde (n y) (s y)) U) x =
        ((vecDiv (particleCurrent n U) x * fn x) • U x + n x • eulerEOM fn U x) +
          (-deriv (fun σ ↦ ρTilde (n x) σ) (s x)) • gradContravariant s x := by
    ext α
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg, neg_mul, mul_assoc, fn] using
      tensorDiv_nonBarotropicIdealStressTensor_eq hρ hn hs hU_diff α
  rw [hdiv, minkowskiInner_add_right, minkowskiInner_add_right, minkowskiInner_smul_right,
    minkowskiInner_smul_right, minkowskiInner_smul_right,
    (isUnitTimelike_def (U x)).mp (hU x hx),
    minkowskiInner_eulerEOM_eq_zero hΩ hU hx hfn hU_diff, minkowskiInner_gradContravariant]
  ring

/-- Smooth entropy conservation and constancy of specific entropy along particle paths: for any
smooth solution of `\label{Eulernonbaro}` ($T^{\alpha\beta}_{,\beta} = 0$ and
$N^\beta_{,\beta} = 0$) with $\partial_s\tilde\rho(n, s) \ne 0$, both $U^\beta s_{,\beta} = 0$ and
$((n s) U^\beta)_{,\beta} = 0$ hold. -/
theorem materialDeriv_entropy_eq_zero_of_nonBarotropicEuler
    {Ω : Set (Fin 4 → ℝ)} (hΩ : IsOpen Ω) {ρTilde : ℝ → ℝ → ℝ}
    {n s : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hU : ∀ y ∈ Ω, IsUnitTimelike (U y)) {x : Fin 4 → ℝ} (hx : x ∈ Ω)
    (hρ : ContDiffAt ℝ 2 (Function.uncurry ρTilde) (n x, s x))
    (hn : DifferentiableAt ℝ n x) (hs : DifferentiableAt ℝ s x)
    (hU_diff : ∀ α : Fin 4, DifferentiableAt ℝ (fun y ↦ U y α) x)
    (hT : ∀ α : Fin 4, tensorDiv (idealStressTensor (fun y ↦ ρTilde (n y) (s y))
      (fun y ↦ nonBarotropicPressure ρTilde (n y) (s y)) U) x α = 0)
    (hN : vecDiv (particleCurrent n U) x = 0)
    (hρ_s : deriv (fun σ ↦ ρTilde (n x) σ) (s x) ≠ 0) :
    (∑ β : Fin 4, U x β * partialDeriv β s x = 0) ∧
      vecDiv (fun y ↦ (n y * s y) • U y) x = 0 := by
  have hinner := minkowskiInner_tensorDiv_nonBarotropicIdealStressTensor_eq
    hΩ hU hx hρ hn hs hU_diff
  have hT0 : tensorDiv (idealStressTensor (fun y ↦ ρTilde (n y) (s y))
      (fun y ↦ nonBarotropicPressure ρTilde (n y) (s y)) U) x = 0 := funext hT
  rw [hT0, minkowskiInner_zero_right, hN, neg_zero, zero_mul, zero_sub] at hinner
  have hmat : ∑ β : Fin 4, U x β * partialDeriv β s x = 0 :=
    (mul_eq_zero.mp (neg_eq_zero.mp hinner.symm)).resolve_left hρ_s
  refine ⟨hmat, ?_⟩
  rw [vecDiv_entropyCurrent_eq hn hs hU_diff, hN, hmat, mul_zero, mul_zero, add_zero]

/-- At constant specific entropy $s \equiv s_*$, the non-barotropic ideal stress-energy tensor
coincides identically with the barotropic stress-energy tensor for $r(m) = \tilde\rho(m, s_*)$. -/
theorem nonBarotropicIdealStressTensor_const_entropy (ρTilde : ℝ → ℝ → ℝ) (sStar : ℝ)
    (n : (Fin 4 → ℝ) → ℝ) (U : (Fin 4 → ℝ) → Fin 4 → ℝ) :
    idealStressTensor (fun y ↦ ρTilde (n y) sStar)
        (fun y ↦ nonBarotropicPressure ρTilde (n y) sStar) U =
      idealStressTensor ((fun m ↦ ρTilde m sStar) ∘ n)
        (barotropicPressure (fun m ↦ ρTilde m sStar) ∘ n) U := rfl

/-- Isentropic specialization: for constant specific entropy $s \equiv s_*$
and $r(m) = \tilde\rho(m, s_*)$, the non-barotropic Euler system `\label{Eulernonbaro}` is
equivalent to the barotropic Euler conservation system
`tensorDiv (idealStressTensor (r ∘ n) (barotropicPressure r ∘ n) U) = 0` (and hence to particle
conservation $(n U^\beta)_{,\beta} = 0$ together with the enthalpy equations of motion). -/
theorem nonBarotropicEuler_const_entropy_iff {Ω : Set (Fin 4 → ℝ)} (hΩ : IsOpen Ω)
    {ρTilde : ℝ → ℝ → ℝ} (sStar : ℝ)
    [IsBarotropicFluidEOS (fun m ↦ ρTilde m sStar)]
    (hr : ContDiffOn ℝ 2 (fun m ↦ ρTilde m sStar) (Ioi 0))
    {n : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hn : ContDiffOn ℝ 2 n Ω) (hU : ContDiffOn ℝ 1 U Ω)
    (hdom : ∀ y ∈ Ω, 0 < n y ∧ IsUnitTimelike (U y)) :
    let r : ℝ → ℝ := fun m ↦ ρTilde m sStar
    (∀ x ∈ Ω, (∀ α : Fin 4, tensorDiv (idealStressTensor (fun y ↦ ρTilde (n y) sStar)
          (fun y ↦ nonBarotropicPressure ρTilde (n y) sStar) U) x α = 0) ∧
        vecDiv (particleCurrent n U) x = 0) ↔
      (∀ x ∈ Ω, ∀ α : Fin 4,
        tensorDiv (idealStressTensor (r ∘ n) (barotropicPressure r ∘ n) U) x α = 0) := by
  intro r
  have hbaro := barotropicEuler_iff (r := r) hΩ hr hn hU hdom
  exact ⟨fun h x hx α ↦ (h x hx).1 α,
    fun hT x hx ↦ ⟨hT x hx, (hbaro.mp hT x hx).1⟩⟩

end NonBarotropicEuler

section NonBarotropicKorteweg

/-- Non-barotropic extended energy density
$\bar\rho(n, \partial n, s) = \tilde\rho(n, s) + \frac{1}{2}\kappa(n,
s)\,n_{,\gamma}n^{,\gamma}$. -/
def nonBarotropicExtendedEnergy (ρTilde κNB : ℝ → ℝ → ℝ) (n s : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) : ℝ :=
  ρTilde (n x) (s x) +
    (1 / 2) * κNB (n x) (s x) * minkowskiInner (gradContravariant n x) (gradContravariant n x)

/-- Definitional unfolding lemma for `nonBarotropicExtendedEnergy`. -/
theorem nonBarotropicExtendedEnergy_def (ρTilde κNB : ℝ → ℝ → ℝ) (n s : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) :
    nonBarotropicExtendedEnergy ρTilde κNB n s x =
      ρTilde (n x) (s x) + (1 / 2) * κNB (n x) (s x) *
        minkowskiInner (gradContravariant n x) (gradContravariant n x) := rfl

@[simp, grind =]
theorem nonBarotropicExtendedEnergy_zero_kappa (ρTilde : ℝ → ℝ → ℝ) (n s : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) :
    nonBarotropicExtendedEnergy ρTilde 0 n s x = ρTilde (n x) (s x) := by
  simp [nonBarotropicExtendedEnergy_def]

/-- Variational derivative $\frac{\delta\bar\rho(n, \partial n, s)}{\delta n} =
\partial_n\tilde\rho(n, s) + \frac{1}{2}\partial_n\kappa(n, s)\,n_{,\gamma}n^{,\gamma} -
(\kappa(n, s) n^{,\gamma})_{,\gamma}$ appearing in `\label{barpns}`. -/
def nonBarotropicVariationalN (ρTilde κNB : ℝ → ℝ → ℝ) (n s : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) : ℝ :=
  deriv (fun m ↦ ρTilde m (s x)) (n x) +
    (1 / 2) * deriv (fun m ↦ κNB m (s x)) (n x) *
      minkowskiInner (gradContravariant n x) (gradContravariant n x) -
    vecDiv (fun y γ ↦ κNB (n y) (s y) * gradContravariant n y γ) x

/-- Definitional unfolding lemma for `nonBarotropicVariationalN`. -/
theorem nonBarotropicVariationalN_def (ρTilde κNB : ℝ → ℝ → ℝ) (n s : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) :
    nonBarotropicVariationalN ρTilde κNB n s x =
      deriv (fun m ↦ ρTilde m (s x)) (n x) +
        (1 / 2) * deriv (fun m ↦ κNB m (s x)) (n x) *
          minkowskiInner (gradContravariant n x) (gradContravariant n x) -
        vecDiv (fun y γ ↦ κNB (n y) (s y) * gradContravariant n y γ) x := rfl

@[simp, grind =]
theorem nonBarotropicVariationalN_zero_kappa (ρTilde : ℝ → ℝ → ℝ) (n s : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) :
    nonBarotropicVariationalN ρTilde 0 n s x = deriv (fun m ↦ ρTilde m (s x)) (n x) := by
  simp [nonBarotropicVariationalN_def]

/-- Non-barotropic extended pressure
$\bar p(n, \partial n, \partial^2 n, s) = n\frac{\delta\bar\rho}{\delta n} - \bar\rho$. -/
def nonBarotropicExtendedPressure (ρTilde κNB : ℝ → ℝ → ℝ) (n s : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) : ℝ :=
  n x * nonBarotropicVariationalN ρTilde κNB n s x -
    nonBarotropicExtendedEnergy ρTilde κNB n s x

/-- Definitional unfolding lemma for `nonBarotropicExtendedPressure`. -/
theorem nonBarotropicExtendedPressure_def (ρTilde κNB : ℝ → ℝ → ℝ) (n s : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) :
    nonBarotropicExtendedPressure ρTilde κNB n s x =
      n x * nonBarotropicVariationalN ρTilde κNB n s x -
        nonBarotropicExtendedEnergy ρTilde κNB n s x := rfl

@[simp, grind =]
theorem nonBarotropicExtendedPressure_zero_kappa (ρTilde : ℝ → ℝ → ℝ) (n s : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) :
    nonBarotropicExtendedPressure ρTilde 0 n s x =
      nonBarotropicPressure ρTilde (n x) (s x) := by
  simp [nonBarotropicExtendedPressure_def, nonBarotropicPressure_def]

/-- Non-scalar part $\check K^{\alpha\beta} = \kappa(n, s)\,n^{,\alpha}n^{,\beta}$ of the
non-barotropic Korteweg tensor. -/
def nonBarotropicKortewegNonScalar (κNB : ℝ → ℝ → ℝ) (n s : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) (α β : Fin 4) : ℝ :=
  κNB (n x) (s x) * gradContravariant n x α * gradContravariant n x β

/-- Definitional unfolding lemma for `nonBarotropicKortewegNonScalar`. -/
theorem nonBarotropicKortewegNonScalar_def (κNB : ℝ → ℝ → ℝ) (n s : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) (α β : Fin 4) :
    nonBarotropicKortewegNonScalar κNB n s x α β =
      κNB (n x) (s x) * gradContravariant n x α * gradContravariant n x β := rfl

@[simp, grind =]
theorem nonBarotropicKortewegNonScalar_zero_kappa (n s : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) (α β : Fin 4) :
    nonBarotropicKortewegNonScalar 0 n s x α β = 0 := by
  simp [nonBarotropicKortewegNonScalar_def]

/-- Symmetry of `nonBarotropicKortewegNonScalar` in its tensor indices. -/
theorem nonBarotropicKortewegNonScalar_symm (κNB : ℝ → ℝ → ℝ) (n s : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) (α β : Fin 4) :
    nonBarotropicKortewegNonScalar κNB n s x α β =
      nonBarotropicKortewegNonScalar κNB n s x β α := by
  simp only [nonBarotropicKortewegNonScalar_def]; ring

/-- Negative non-barotropic Korteweg tensor
$K^{\alpha\beta} = -n(\kappa(n, s) n^{,\gamma})_{,\gamma}\Pi^{\alpha\beta} +
\kappa(n, s) n^{,\alpha}n^{,\beta}$. -/
def nonBarotropicKortewegTensor (κNB : ℝ → ℝ → ℝ) (n s : (Fin 4 → ℝ) → ℝ)
    (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (α β : Fin 4) : ℝ :=
  -(n x * vecDiv (fun y γ ↦ κNB (n y) (s y) * gradContravariant n y γ) x) *
      minkowskiOrthoProj (U x) α β +
    nonBarotropicKortewegNonScalar κNB n s x α β

/-- Definitional unfolding lemma for `nonBarotropicKortewegTensor`. -/
theorem nonBarotropicKortewegTensor_def (κNB : ℝ → ℝ → ℝ) (n s : (Fin 4 → ℝ) → ℝ)
    (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (α β : Fin 4) :
    nonBarotropicKortewegTensor κNB n s U x α β =
      -(n x * vecDiv (fun y γ ↦ κNB (n y) (s y) * gradContravariant n y γ) x) *
          minkowskiOrthoProj (U x) α β +
        nonBarotropicKortewegNonScalar κNB n s x α β := rfl

@[simp, grind =]
theorem nonBarotropicKortewegTensor_zero_kappa (n s : (Fin 4 → ℝ) → ℝ)
    (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (α β : Fin 4) :
    nonBarotropicKortewegTensor 0 n s U x α β = 0 := by
  simp [nonBarotropicKortewegTensor_def]

/-- Symmetry of `nonBarotropicKortewegTensor` in its tensor indices. -/
theorem nonBarotropicKortewegTensor_symm (κNB : ℝ → ℝ → ℝ) (n s : (Fin 4 → ℝ) → ℝ)
    (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (α β : Fin 4) :
    nonBarotropicKortewegTensor κNB n s U x α β =
      nonBarotropicKortewegTensor κNB n s U x β α := by
  simp only [nonBarotropicKortewegTensor_def, minkowskiOrthoProj_symm,
    nonBarotropicKortewegNonScalar_symm]

/-- Full non-barotropic Korteweg stress-energy tensor
$\bar T^{\alpha\beta} = \bar\rho U^\alpha U^\beta + \bar p \Pi^{\alpha\beta} +
\check K^{\alpha\beta}$. -/
def nonBarotropicKortewegStressTensor (ρTilde κNB : ℝ → ℝ → ℝ) (n s : (Fin 4 → ℝ) → ℝ)
    (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (α β : Fin 4) : ℝ :=
  nonBarotropicExtendedEnergy ρTilde κNB n s x * U x α * U x β +
    nonBarotropicExtendedPressure ρTilde κNB n s x * minkowskiOrthoProj (U x) α β +
    nonBarotropicKortewegNonScalar κNB n s x α β

/-- Definitional unfolding lemma for `nonBarotropicKortewegStressTensor`. -/
theorem nonBarotropicKortewegStressTensor_def (ρTilde κNB : ℝ → ℝ → ℝ) (n s : (Fin 4 → ℝ) → ℝ)
    (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (α β : Fin 4) :
    nonBarotropicKortewegStressTensor ρTilde κNB n s U x α β =
      nonBarotropicExtendedEnergy ρTilde κNB n s x * U x α * U x β +
        nonBarotropicExtendedPressure ρTilde κNB n s x * minkowskiOrthoProj (U x) α β +
        nonBarotropicKortewegNonScalar κNB n s x α β := rfl

@[simp, grind =]
theorem nonBarotropicKortewegStressTensor_zero_kappa (ρTilde : ℝ → ℝ → ℝ)
    (n s : (Fin 4 → ℝ) → ℝ) (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (α β : Fin 4) :
    nonBarotropicKortewegStressTensor ρTilde 0 n s U x α β =
      idealStressTensor (fun y ↦ ρTilde (n y) (s y))
        (fun y ↦ nonBarotropicPressure ρTilde (n y) (s y)) U x α β := by
  simp [nonBarotropicKortewegStressTensor_def, idealStressTensor_def]

/-- Symmetry of `nonBarotropicKortewegStressTensor` in its tensor indices. -/
theorem nonBarotropicKortewegStressTensor_symm (ρTilde κNB : ℝ → ℝ → ℝ) (n s : (Fin 4 → ℝ) → ℝ)
    (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (α β : Fin 4) :
    nonBarotropicKortewegStressTensor ρTilde κNB n s U x α β =
      nonBarotropicKortewegStressTensor ρTilde κNB n s U x β α := by
  simp only [nonBarotropicKortewegStressTensor_def, minkowskiOrthoProj_symm,
    nonBarotropicKortewegNonScalar_symm]; ring

/-- At constant specific entropy $s \equiv s_*$, `nonBarotropicExtendedEnergy` coincides with
`extendedEnergy` for $r(m) = \tilde\rho(m, s_*)$ and $\kappa(m) = \kappa_{\mathrm{NB}}(m, s_*)$. -/
theorem nonBarotropicExtendedEnergy_const_entropy (ρTilde κNB : ℝ → ℝ → ℝ) (sStar : ℝ)
    (n : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    nonBarotropicExtendedEnergy ρTilde κNB n (fun _ ↦ sStar) x =
      extendedEnergy (fun m ↦ ρTilde m sStar) (fun m ↦ κNB m sStar) n x := rfl

/-- At constant specific entropy $s \equiv s_*$, `nonBarotropicKortewegNonScalar` coincides with
`kortewegNonScalar` for $\kappa(m) = \kappa_{\mathrm{NB}}(m, s_*)$. -/
theorem nonBarotropicKortewegNonScalar_const_entropy (κNB : ℝ → ℝ → ℝ) (sStar : ℝ)
    (n : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (α β : Fin 4) :
    nonBarotropicKortewegNonScalar κNB n (fun _ ↦ sStar) x α β =
      kortewegNonScalar (fun m ↦ κNB m sStar) n x α β := rfl

/-- At constant specific entropy $s \equiv s_*$, `nonBarotropicKortewegTensor` coincides with
`kortewegTensor` for $\kappa(m) = \kappa_{\mathrm{NB}}(m, s_*)$. -/
theorem nonBarotropicKortewegTensor_const_entropy (κNB : ℝ → ℝ → ℝ) (sStar : ℝ)
    (n : (Fin 4 → ℝ) → ℝ) (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (α β : Fin 4) :
    nonBarotropicKortewegTensor κNB n (fun _ ↦ sStar) U x α β =
      kortewegTensor (fun m ↦ κNB m sStar) n U x α β := rfl

/-- At constant specific entropy $s \equiv s_*$ and a $C^2$ density field $n$,
`nonBarotropicVariationalN` coincides with `extendedLichnerowicz` for $r(m) = \tilde\rho(m, s_*)$
and $\kappa(m) = \kappa_{\mathrm{NB}}(m, s_*)$. -/
theorem nonBarotropicVariationalN_const_entropy {ρTilde κNB : ℝ → ℝ → ℝ} {sStar : ℝ}
    {n : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hκ : DifferentiableAt ℝ (fun m ↦ κNB m sStar) (n x)) (hn : ContDiffAt ℝ 2 n x) :
    nonBarotropicVariationalN ρTilde κNB n (fun _ ↦ sStar) x =
      extendedLichnerowicz (fun m ↦ ρTilde m sStar) (fun m ↦ κNB m sStar) n x :=
  (extendedLichnerowicz_eq_eulerLagrange hκ hn).symm

/-- At constant specific entropy $s \equiv s_*$ and a $C^2$ density field $n$,
`nonBarotropicExtendedPressure` coincides with `extendedPressure` for $r(m) = \tilde\rho(m, s_*)$
and $\kappa(m) = \kappa_{\mathrm{NB}}(m, s_*)$. -/
theorem nonBarotropicExtendedPressure_const_entropy {ρTilde κNB : ℝ → ℝ → ℝ} {sStar : ℝ}
    {n : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hκ : DifferentiableAt ℝ (fun m ↦ κNB m sStar) (n x)) (hn : ContDiffAt ℝ 2 n x) :
    nonBarotropicExtendedPressure ρTilde κNB n (fun _ ↦ sStar) x =
      extendedPressure (fun m ↦ ρTilde m sStar) (fun m ↦ κNB m sStar) n x := by
  rw [nonBarotropicExtendedPressure_def, extendedPressure_def,
    nonBarotropicVariationalN_const_entropy hκ hn, nonBarotropicExtendedEnergy_const_entropy]

/-- At constant specific entropy $s \equiv s_*$ and a $C^2$ density field $n$,
`nonBarotropicKortewegStressTensor` coincides with `kortewegStressTensor` for
$r(m) = \tilde\rho(m, s_*)$ and $\kappa(m) = \kappa_{\mathrm{NB}}(m, s_*)$. -/
theorem nonBarotropicKortewegStressTensor_const_entropy {ρTilde κNB : ℝ → ℝ → ℝ} {sStar : ℝ}
    {n : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hκ : DifferentiableAt ℝ (fun m ↦ κNB m sStar) (n x)) (hn : ContDiffAt ℝ 2 n x)
    (α β : Fin 4) :
    nonBarotropicKortewegStressTensor ρTilde κNB n (fun _ ↦ sStar) U x α β =
      kortewegStressTensor (fun m ↦ ρTilde m sStar) (fun m ↦ κNB m sStar) n U x α β := by
  rw [nonBarotropicKortewegStressTensor_def, kortewegStressTensor_def,
    nonBarotropicExtendedEnergy_const_entropy, nonBarotropicExtendedPressure_const_entropy hκ hn,
    nonBarotropicKortewegNonScalar_const_entropy]

/-- On any open set $\Omega$ where $n > 0$ is $C^2$ and $m \mapsto \kappa_{\mathrm{NB}}(m, s_*)$ is
differentiable on $(0, \infty)$, the divergence `tensorDiv` of `nonBarotropicKortewegStressTensor`
at $s \equiv s_*$ agrees with `tensorDiv` of the barotropic `kortewegStressTensor`. -/
theorem tensorDiv_nonBarotropicKortewegStressTensor_const_entropy
    {Ω : Set (Fin 4 → ℝ)} (hΩ : IsOpen Ω) {ρTilde κNB : ℝ → ℝ → ℝ} {sStar : ℝ}
    {n : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ} (hx : x ∈ Ω)
    (hn : ContDiffOn ℝ 2 n Ω) (hn_pos : ∀ y ∈ Ω, 0 < n y)
    (hκ : DifferentiableOn ℝ (fun m ↦ κNB m sStar) (Ioi 0)) (α : Fin 4) :
    tensorDiv (nonBarotropicKortewegStressTensor ρTilde κNB n (fun _ ↦ sStar) U) x α =
      tensorDiv (kortewegStressTensor (fun m ↦ ρTilde m sStar) (fun m ↦ κNB m sStar) n U) x α := by
  refine tensorDiv_congr_of_eventuallyEq (Eventually.mono (hΩ.mem_nhds hx) fun y hy ↦ ?_) α
  ext γ β
  exact nonBarotropicKortewegStressTensor_const_entropy
    ((hκ (n y) (hn_pos y hy)).differentiableAt (isOpen_Ioi.mem_nhds (hn_pos y hy)))
    (hn.contDiffAt (hΩ.mem_nhds hy)) γ β

end NonBarotropicKorteweg

section VanDerWaalsEntropyScaling

/-- Positive constant scaling preserves `barotropicPressure` linearly. -/
theorem barotropicPressure_const_mul (c : ℝ) (r : ℝ → ℝ) (n : ℝ) :
    barotropicPressure (fun m ↦ c * r m) n = c * barotropicPressure r n := by
  rw [barotropicPressure_def, barotropicPressure_def, deriv_const_mul_field]; ring

/-- Positive constant scaling $m \mapsto c\,r(m)$ ($c > 0$) preserves `IsVanDerWaalsEOS` with the
same spinodal interval $(\nu_A, \nu_B)$. -/
theorem isVanDerWaalsEOS_const_mul {r : ℝ → ℝ} {νA νB c : ℝ}
    [IsVanDerWaalsEOS r νA νB] (hc : 0 < c) :
    IsVanDerWaalsEOS (fun m ↦ c * r m) νA νB where
  differentiableAt n hn := (IsBarotropicFluidEOS.differentiableAt n hn).const_mul c
  pos n hn := mul_pos hc (IsBarotropicFluidEOS.pos n hn)
  pressure_pos n hn := by
    rw [deriv_const_mul_field]
    nlinarith [IsBarotropicFluidEOS.pressure_pos (r := r) n hn]
  hνA := IsVanDerWaalsEOS.hνA r
  hAB := IsVanDerWaalsEOS.hAB r
  contDiffOn_two := contDiffOn_const.mul (IsVanDerWaalsEOS.contDiffOn_two (r := r))
  secondDeriv_pos_left n hn := by
    rw [show deriv (fun m ↦ c * r m) = fun m ↦ c * deriv r m from
      funext fun _ ↦ deriv_const_mul_field c, deriv_const_mul_field]
    exact mul_pos hc (IsVanDerWaalsEOS.secondDeriv_pos_left n hn)
  secondDeriv_neg_mid n hn := by
    rw [show deriv (fun m ↦ c * r m) = fun m ↦ c * deriv r m from
      funext fun _ ↦ deriv_const_mul_field c, deriv_const_mul_field]
    exact mul_neg_of_pos_of_neg hc (IsVanDerWaalsEOS.secondDeriv_neg_mid n hn)
  secondDeriv_pos_right n hn := by
    rw [show deriv (fun m ↦ c * r m) = fun m ↦ c * deriv r m from
      funext fun _ ↦ deriv_const_mul_field c, deriv_const_mul_field]
    exact mul_pos hc (IsVanDerWaalsEOS.secondDeriv_pos_right n hn)

/-- For every specific entropy $s_* \in \mathbb{R}$, the non-barotropic energy law
$\tilde\rho(n, s) = e^s\,\mathrm{polyVdW}(n)$ defines a van der Waals equation of state on
$(2, 3)$. -/
instance instIsVanDerWaalsEOSExpMulPolyVdW (sStar : ℝ) :
    IsVanDerWaalsEOS (fun n ↦ Real.exp sStar * polyVdW n) 2 3 :=
  isVanDerWaalsEOS_const_mul (Real.exp_pos sStar)

/-- For every specific entropy $s_* \in \mathbb{R}$, $n \mapsto e^{s_*}\,\mathrm{polyVdW}(n)$
attains vapor-branch pressure at $n > 3$ exceeding its spinodal peak at $n = 2$. -/
theorem exists_vapor_pressure_ge_exp_mul_polyVdW (sStar : ℝ) :
    ∃ n > (3 : ℝ), barotropicPressure (fun m ↦ Real.exp sStar * polyVdW m) 2 ≤
      barotropicPressure (fun m ↦ Real.exp sStar * polyVdW m) n := by
  obtain ⟨n, hn, hle⟩ := exists_vapor_pressure_ge_polyVdW
  refine ⟨n, hn, ?_⟩
  rw [barotropicPressure_const_mul, barotropicPressure_const_mul]
  exact mul_le_mul_of_nonneg_left hle (Real.exp_pos sStar).le

end VanDerWaalsEntropyScaling

end Papers.arxiv_2308_12135

end
