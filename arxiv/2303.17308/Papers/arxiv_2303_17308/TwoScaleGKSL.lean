module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François-Marie Le Régent and Pierre Rouchon, "Heisenberg formulation of adiabatic elimination for
open quantum systems with two time-scales", arXiv:2303.17308 (v2),
https://arxiv.org/abs/2303.17308. Original paper copyright (c) 2023 François-Marie Le Régent and
Pierre Rouchon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_17308.FrobeniusAdjoint

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# Two-Time-Scale GKSL Quantum Systems

Finite-dimensional two-time-scale open quantum system $\dot{\rho}_t = \mathcal{L}_0(\rho_t) +
\epsilon \mathcal{L}_1(\rho_t)$ converging exponentially towards $\overline{\mathcal{K}}_0$ at
$\epsilon = 0$, together with CPTP propagation, idempotence, $\mathcal{D}_0 = \ker \mathcal{L}_0$,
and Heisenberg adjoint semigroup convergence.

## Main declarations

- `Papers.«arxiv-2303.17308».TwoScaleGKSL`: finite-dimensional two-time-scale GKSL system
  with exponential convergence $\|\exp(t\mathcal{L}_0)(\rho) - \overline{\mathcal{K}}_0(\rho)\|_F
  \le M_0 \mathrm{e}^{-\gamma_0 t} \|\rho\|_F$.
- `Papers.«arxiv-2303.17308».TwoScaleGKSL.isCPTP_superopExp_lEps`,
  `Papers.«arxiv-2303.17308».TwoScaleGKSL.isCPTP_k0Bar`,
  `Papers.«arxiv-2303.17308».TwoScaleGKSL.range_k0Bar_eq_ker_l0`,
  `Papers.«arxiv-2303.17308».TwoScaleGKSL.exp_conv_adjoint`: CPTP propagation, idempotence,
  $\mathcal{D}_0 = \ker \mathcal{L}_0$, and dual semigroup convergence.

## Source correspondence

Cites Section 2.2 (`\label{sec:slowfastdyn}`, lines 187–220) of
`main.tex` (`arXiv:2303.17308v2`), Eqs. `\eqref{eq:dynL0L1}` and
`\eqref{eq:Kchanel}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_17308

open scoped Matrix ComplexOrder

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
  Matrix.frobeniusTopologicalSpace Matrix.frobeniusCompleteSpace

private def conjTransposeCLM (n : Type*) [Fintype n] :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r X ↦ by ext i j; simp [Complex.real_smul] }

/-- A finite-dimensional open quantum system governed by a two-time-scale GKSL generator
$\mathcal{L}_0 + \epsilon \mathcal{L}_1$ (Eq. `\eqref{eq:dynL0L1}`), where the fast dynamics
$\exp(t\mathcal{L}_0)$ converges exponentially towards a quasi-equilibrium map
$\overline{\mathcal{K}}_0$ (Eq. `\eqref{eq:Kchanel}`). -/
structure TwoScaleGKSL where
  /-- Index type of the underlying finite-dimensional Hilbert space $\mathcal{H}$. -/
  n : Type*
  [fintypeN : Fintype n]
  [nonemptyN : Nonempty n]
  /-- Index type for the jump operators of the fast generator $\mathcal{L}_0$. -/
  ι₀ : Type*
  [fintypeI₀ : Fintype ι₀]
  /-- Fast Hamiltonian $\mathbf{H}_0$. -/
  H₀ : Matrix n n ℂ
  /-- Hermiticity of $\mathbf{H}_0$. -/
  hH₀ : H₀.IsHermitian
  /-- Fast Lindblad jump operators $(\mathbf{L}_{0,\nu})_{\nu \in \iota_0}$. -/
  L₀ : ι₀ → Matrix n n ℂ
  /-- Index type for the jump operators of the slow perturbation $\mathcal{L}_1$. -/
  ι₁ : Type*
  [fintypeI₁ : Fintype ι₁]
  /-- Perturbation Hamiltonian $\mathbf{H}_1$. -/
  H₁ : Matrix n n ℂ
  /-- Hermiticity of $\mathbf{H}_1$. -/
  hH₁ : H₁.IsHermitian
  /-- Perturbation Lindblad jump operators $(\mathbf{L}_{1,\nu})_{\nu \in \iota_1}$. -/
  L₁ : ι₁ → Matrix n n ℂ
  /-- Asymptotic steady-state quantum channel $\overline{\mathcal{K}}_0$ for $\epsilon = 0$. -/
  k0Bar : Module.End ℂ (Matrix n n ℂ)
  /-- Exponential convergence prefactor $M_0 > 0$. -/
  M₀ : ℝ
  hM₀ : 0 < M₀
  /-- Exponential convergence rate $\gamma_0 > 0$. -/
  γ₀ : ℝ
  hγ₀ : 0 < γ₀
  /-- Exponential convergence $\|\exp(t\mathcal{L}_0)(\rho) - \overline{\mathcal{K}}_0(\rho)\|_F
  \le M_0 \mathrm{e}^{-\gamma_0 t} \|\rho\|_F$ for all $t \ge 0$. -/
  exp_conv : ∀ (t : ℝ), 0 ≤ t → ∀ ρ : Matrix n n ℂ,
    ‖Matrix.superopExp t (Matrix.gklsGenerator H₀ L₀) ρ - k0Bar ρ‖ ≤
      M₀ * Real.exp (-γ₀ * t) * ‖ρ‖

attribute [scoped instance] TwoScaleGKSL.fintypeN TwoScaleGKSL.nonemptyN
  TwoScaleGKSL.fintypeI₀ TwoScaleGKSL.fintypeI₁

namespace TwoScaleGKSL

variable (G : TwoScaleGKSL)

/-- The fast GKSL generator $\mathcal{L}_0$. -/
@[expose] def l0 : Module.End ℂ (Matrix G.n G.n ℂ) := Matrix.gklsGenerator G.H₀ G.L₀

theorem l0_def : G.l0 = Matrix.gklsGenerator G.H₀ G.L₀ := rfl

/-- The slow perturbation GKSL generator $\mathcal{L}_1$. -/
@[expose] def l1 : Module.End ℂ (Matrix G.n G.n ℂ) := Matrix.gklsGenerator G.H₁ G.L₁

theorem l1_def : G.l1 = Matrix.gklsGenerator G.H₁ G.L₁ := rfl

/-- The perturbed generator $\mathcal{L}_0 + \epsilon \mathcal{L}_1$. -/
@[expose] def lEps (ε : ℝ) : Module.End ℂ (Matrix G.n G.n ℂ) := G.l0 + (ε : ℂ) • G.l1

theorem lEps_def (ε : ℝ) : G.lEps ε = G.l0 + (ε : ℂ) • G.l1 := rfl

/-- The Frobenius adjoint $\mathcal{L}_0^*$ of the fast GKSL generator. -/
@[expose] def l0Adj : Module.End ℂ (Matrix G.n G.n ℂ) := frobeniusAdjoint G.l0

theorem l0Adj_def : G.l0Adj = frobeniusAdjoint G.l0 := rfl

/-- The Frobenius adjoint $\mathcal{L}_1^*$ of the perturbation GKSL generator. -/
@[expose] def l1Adj : Module.End ℂ (Matrix G.n G.n ℂ) := frobeniusAdjoint G.l1

theorem l1Adj_def : G.l1Adj = frobeniusAdjoint G.l1 := rfl

/-- The perturbed adjoint generator $\mathcal{L}_0^* + \epsilon \mathcal{L}_1^*$. -/
@[expose] def lEpsAdj (ε : ℝ) : Module.End ℂ (Matrix G.n G.n ℂ) := G.l0Adj + (ε : ℂ) • G.l1Adj

theorem lEpsAdj_def (ε : ℝ) : G.lEpsAdj ε = G.l0Adj + (ε : ℂ) • G.l1Adj := rfl

/-- The Frobenius adjoint $\overline{\mathcal{K}}_0^*$ of the quasi-equilibrium channel. -/
@[expose] def k0BarAdj : Module.End ℂ (Matrix G.n G.n ℂ) := frobeniusAdjoint G.k0Bar

theorem k0BarAdj_def : G.k0BarAdj = frobeniusAdjoint G.k0Bar := rfl

theorem lEpsAdj_eq_frobeniusAdjoint (ε : ℝ) :
    G.lEpsAdj ε = frobeniusAdjoint (G.lEps ε) := by
  rw [lEpsAdj_def, lEps_def, frobeniusAdjoint_add, frobeniusAdjoint_smul]
  simp [l0Adj_def, l1Adj_def, RCLike.star_def]

theorem l0Adj_eq_gklsAdjoint : G.l0Adj = gklsAdjoint G.H₀ G.L₀ := by
  rw [l0Adj_def, l0_def]
  exact frobeniusAdjoint_gklsGenerator G.hH₀ G.L₀

theorem l1Adj_eq_gklsAdjoint : G.l1Adj = gklsAdjoint G.H₁ G.L₁ := by
  rw [l1Adj_def, l1_def]
  exact frobeniusAdjoint_gklsGenerator G.hH₁ G.L₁

theorem isQDSGenerator_l0 : Matrix.IsQDSGenerator G.l0 := by
  rw [l0_def]
  exact Matrix.isQDSGenerator_gklsGenerator G.hH₀ G.L₀

theorem isQDSGenerator_l1 : Matrix.IsQDSGenerator G.l1 := by
  rw [l1_def]
  exact Matrix.isQDSGenerator_gklsGenerator G.hH₁ G.L₁

/-- For $\epsilon \ge 0$, $\mathcal{L}_0 + \epsilon \mathcal{L}_1$ is explicitly a GKSL generator
with Hamiltonian $\mathbf{H}_0 + \epsilon \mathbf{H}_1$ and jump operators
$(\mathbf{L}_{0,\nu}, \sqrt{\epsilon}\,\mathbf{L}_{1,\mu})$. -/
theorem lEps_eq_gklsGenerator {ε : ℝ} (hε : 0 ≤ ε) :
    G.lEps ε = Matrix.gklsGenerator (G.H₀ + (ε : ℂ) • G.H₁)
      (Sum.elim G.L₀ fun i ↦ (Real.sqrt ε : ℂ) • G.L₁ i) := by
  ext ρ a b
  have hsq : (Real.sqrt ε : ℂ) * (Real.sqrt ε : ℂ) = (ε : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hε]
  simp only [lEps_def, l0_def, l1_def, LinearMap.add_apply, LinearMap.smul_apply,
    Matrix.gklsGenerator_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add, smul_smul, hsq,
    Finset.smul_sum, Finset.mul_sum, Finset.sum_mul, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [mul_assoc, mul_left_comm, mul_comm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

/-- For $\epsilon \ge 0$, $\mathcal{L}_0 + \epsilon \mathcal{L}_1$ is a QDS generator. -/
theorem isQDSGenerator_lEps {ε : ℝ} (hε : 0 ≤ ε) : Matrix.IsQDSGenerator (G.lEps ε) := by
  rw [G.lEps_eq_gklsGenerator hε]
  refine Matrix.isQDSGenerator_gklsGenerator ?_ _
  have h0 : (G.H₀)ᴴ = G.H₀ := G.hH₀.eq
  have h1 : (G.H₁)ᴴ = G.H₁ := G.hH₁.eq
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, h0, h1,
    RCLike.star_def, Complex.conj_ofReal]

/-- For $\epsilon \ge 0$ and $t \ge 0$, the perturbed propagator
$\exp(t(\mathcal{L}_0 + \epsilon \mathcal{L}_1))$ is CPTP. -/
theorem isCPTP_superopExp_lEps {ε : ℝ} (hε : 0 ≤ ε) {t : ℝ} (ht : 0 ≤ t) :
    Matrix.IsCPTP (Matrix.superopExp t (G.lEps ε)) :=
  G.isQDSGenerator_lEps hε t ht

/-- Pointwise limit $\lim_{t \to +\infty} \exp(t\mathcal{L}_0)(\rho_0) =
\overline{\mathcal{K}}_0(\rho_0)$ (Eq. `\eqref{eq:Kchanel}`). -/
theorem tendsto_superopExp_l0 (ρ₀ : Matrix G.n G.n ℂ) :
    Filter.Tendsto (fun t : ℝ ↦ Matrix.superopExp t G.l0 ρ₀)
      Filter.atTop (nhds (G.k0Bar ρ₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ G.exp_conv t ht ρ₀⟩) ?_
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-G.γ₀ * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr G.hγ₀))
  simpa using (hexp.const_mul G.M₀).mul_const ‖ρ₀‖

/-- The asymptotic map $\overline{\mathcal{K}}_0$ is a completely positive trace-preserving (CPTP)
quantum channel. -/
theorem isCPTP_k0Bar : Matrix.IsCPTP G.k0Bar := by
  refine ⟨Matrix.isCompletelyPositive_of_tendsto (l := Filter.atTop)
    (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ (G.isQDSGenerator_l0 t ht).1⟩)
    G.tendsto_superopExp_l0, fun ρ ↦ ?_⟩
  have htr : Filter.Tendsto (fun t : ℝ ↦ (Matrix.superopExp t G.l0 ρ).trace)
      Filter.atTop (nhds (G.k0Bar ρ).trace) :=
    ((LinearMap.toContinuousLinearMap (Matrix.traceLinearMap G.n ℂ ℂ)).continuous.tendsto _).comp
      (G.tendsto_superopExp_l0 ρ)
  have hconst : Filter.Tendsto (fun t : ℝ ↦ (Matrix.superopExp t G.l0 ρ).trace)
      Filter.atTop (nhds ρ.trace) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦
      ((G.isQDSGenerator_l0 t ht).2 ρ).symm⟩)
  exact tendsto_nhds_unique htr hconst

@[simp]
theorem k0Bar_superopExp_l0 (s : ℝ) (ρ : Matrix G.n G.n ℂ) :
    G.k0Bar (Matrix.superopExp s G.l0 ρ) = G.k0Bar ρ := by
  have ht1 : Filter.Tendsto (fun t : ℝ ↦ Matrix.superopExp (t + s) G.l0 ρ)
      Filter.atTop (nhds (G.k0Bar ρ)) :=
    (G.tendsto_superopExp_l0 ρ).comp (Filter.tendsto_atTop_add_const_right _ s Filter.tendsto_id)
  have ht2 : Filter.Tendsto (fun t : ℝ ↦ Matrix.superopExp (t + s) G.l0 ρ)
      Filter.atTop (nhds (G.k0Bar (Matrix.superopExp s G.l0 ρ))) := by
    have heq : (fun t : ℝ ↦ Matrix.superopExp (t + s) G.l0 ρ) =
        fun t : ℝ ↦ Matrix.superopExp t G.l0 (Matrix.superopExp s G.l0 ρ) := by
      ext1 t; rw [Matrix.superopExp_add, LinearMap.comp_apply]
    rw [heq]; exact G.tendsto_superopExp_l0 (Matrix.superopExp s G.l0 ρ)
  exact tendsto_nhds_unique ht2 ht1

/-- $\overline{\mathcal{K}}_0(\overline{\mathcal{K}}_0(\rho)) = \overline{\mathcal{K}}_0(\rho)$. -/
@[simp]
theorem k0Bar_k0Bar (ρ : Matrix G.n G.n ℂ) : G.k0Bar (G.k0Bar ρ) = G.k0Bar ρ := by
  have hk_cont : Continuous G.k0Bar := (LinearMap.toContinuousLinearMap G.k0Bar).continuous
  have ht3 : Filter.Tendsto (fun s : ℝ ↦ G.k0Bar (Matrix.superopExp s G.l0 ρ))
      Filter.atTop (nhds (G.k0Bar (G.k0Bar ρ))) :=
    (hk_cont.tendsto _).comp (G.tendsto_superopExp_l0 ρ)
  have ht4 : Filter.Tendsto (fun s : ℝ ↦ G.k0Bar (Matrix.superopExp s G.l0 ρ))
      Filter.atTop (nhds (G.k0Bar ρ)) :=
    tendsto_const_nhds.congr fun s ↦ (G.k0Bar_superopExp_l0 s ρ).symm
  exact tendsto_nhds_unique ht3 ht4

theorem k0Bar_comp_k0Bar : G.k0Bar ∘ₗ G.k0Bar = G.k0Bar :=
  LinearMap.ext G.k0Bar_k0Bar

theorem superopExp_l0_k0Bar (t : ℝ) (ρ : Matrix G.n G.n ℂ) :
    Matrix.superopExp t G.l0 (G.k0Bar ρ) = G.k0Bar ρ := by
  have ht1 : Filter.Tendsto (fun s : ℝ ↦ Matrix.superopExp t G.l0 (Matrix.superopExp s G.l0 ρ))
      Filter.atTop (nhds (Matrix.superopExp t G.l0 (G.k0Bar ρ))) :=
    ((LinearMap.toContinuousLinearMap (Matrix.superopExp t G.l0)).continuous.tendsto _).comp
      (G.tendsto_superopExp_l0 ρ)
  have ht2 : Filter.Tendsto (fun s : ℝ ↦ Matrix.superopExp t G.l0 (Matrix.superopExp s G.l0 ρ))
      Filter.atTop (nhds (G.k0Bar ρ)) := by
    have heq : (fun s : ℝ ↦ Matrix.superopExp t G.l0 (Matrix.superopExp s G.l0 ρ)) =
        fun s : ℝ ↦ Matrix.superopExp (t + s) G.l0 ρ := by
      ext1 s; rw [Matrix.superopExp_add, LinearMap.comp_apply]
    rw [heq]
    exact (G.tendsto_superopExp_l0 ρ).comp
      (Filter.tendsto_atTop_add_const_left _ t Filter.tendsto_id)
  exact tendsto_nhds_unique ht1 ht2

/-- Every element in the range of $\overline{\mathcal{K}}_0$ is a steady state of $\mathcal{L}_0$:
$\mathcal{L}_0(\overline{\mathcal{K}}_0(\rho)) = 0$. -/
@[simp]
theorem l0_k0Bar (ρ : Matrix G.n G.n ℂ) : G.l0 (G.k0Bar ρ) = 0 := by
  have hd1 := Matrix.hasDerivAt_superopExp_zero G.l0 (G.k0Bar ρ)
  have hd2 : HasDerivAt (fun _ : ℝ ↦ G.k0Bar ρ) 0 0 := hasDerivAt_const 0 (G.k0Bar ρ)
  have heq : (fun s : ℝ ↦ Matrix.superopExp s G.l0 (G.k0Bar ρ)) = fun _ : ℝ ↦ G.k0Bar ρ :=
    funext fun s ↦ G.superopExp_l0_k0Bar s ρ
  rw [heq] at hd1
  exact hd1.unique hd2

/-- $\overline{\mathcal{K}}_0(\mathcal{L}_0(\rho)) = 0$ for every operator $\rho$. -/
@[simp]
theorem k0Bar_l0 (ρ : Matrix G.n G.n ℂ) : G.k0Bar (G.l0 ρ) = 0 := by
  let Kc := (LinearMap.toContinuousLinearMap G.k0Bar).restrictScalars ℝ
  have hd1 : HasDerivAt (fun s : ℝ ↦ G.k0Bar (Matrix.superopExp s G.l0 ρ))
      (G.k0Bar (G.l0 ρ)) 0 :=
    Kc.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (Matrix.hasDerivAt_superopExp_zero G.l0 ρ)
  have hd2 : HasDerivAt (fun _ : ℝ ↦ G.k0Bar ρ) 0 0 := hasDerivAt_const 0 (G.k0Bar ρ)
  have heq : (fun s : ℝ ↦ G.k0Bar (Matrix.superopExp s G.l0 ρ)) = fun _ : ℝ ↦ G.k0Bar ρ :=
    funext fun s ↦ G.k0Bar_superopExp_l0 s ρ
  rw [heq] at hd1
  exact hd1.unique hd2

theorem superopExp_l0_eq_of_l0_eq_zero {ρ : Matrix G.n G.n ℂ} (hρ : G.l0 ρ = 0) (t : ℝ) :
    Matrix.superopExp t G.l0 ρ = ρ :=
  superopExp_eq_of_eq_zero hρ t

/-- The quasi-equilibrium subspace $\mathcal{D}_0 = \mathrm{range}(\overline{\mathcal{K}}_0)$
equals $\ker(\mathcal{L}_0)$. -/
theorem range_k0Bar_eq_ker_l0 : LinearMap.range G.k0Bar = LinearMap.ker G.l0 := by
  ext ρ
  refine ⟨?_, fun hρ ↦ ⟨ρ, ?_⟩⟩
  · rintro ⟨σ, rfl⟩; exact G.l0_k0Bar σ
  · have ht1 := G.tendsto_superopExp_l0 ρ
    have ht2 : Filter.Tendsto (fun t : ℝ ↦ Matrix.superopExp t G.l0 ρ) Filter.atTop (nhds ρ) :=
      tendsto_const_nhds.congr fun t ↦ (G.superopExp_l0_eq_of_l0_eq_zero hρ t).symm
    exact tendsto_nhds_unique ht1 ht2

theorem mem_range_k0Bar_iff {ρ : Matrix G.n G.n ℂ} :
    ρ ∈ LinearMap.range G.k0Bar ↔ G.k0Bar ρ = ρ :=
  ⟨fun ⟨σ, hσ⟩ ↦ hσ ▸ G.k0Bar_k0Bar σ, fun h ↦ ⟨ρ, h⟩⟩

theorem l0_conjTranspose (ρ : Matrix G.n G.n ℂ) : G.l0 (ρᴴ) = (G.l0 ρ)ᴴ :=
  G.isQDSGenerator_l0.map_conjTranspose ρ

theorem l1_conjTranspose (ρ : Matrix G.n G.n ℂ) : G.l1 (ρᴴ) = (G.l1 ρ)ᴴ :=
  G.isQDSGenerator_l1.map_conjTranspose ρ

theorem isHermitian_l1 {ρ : Matrix G.n G.n ℂ} (hρ : ρ.IsHermitian) : (G.l1 ρ).IsHermitian := by
  rw [Matrix.IsHermitian, ← G.l1_conjTranspose, hρ.eq]

theorem lEps_conjTranspose (ε : ℝ) (ρ : Matrix G.n G.n ℂ) :
    G.lEps ε (ρᴴ) = (G.lEps ε ρ)ᴴ := by
  simp only [lEps_def, LinearMap.add_apply, LinearMap.smul_apply, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, G.l0_conjTranspose,
    G.l1_conjTranspose]

theorem isHermitian_lEps (ε : ℝ) {ρ : Matrix G.n G.n ℂ} (hρ : ρ.IsHermitian) :
    (G.lEps ε ρ).IsHermitian := by
  rw [Matrix.IsHermitian, ← G.lEps_conjTranspose, hρ.eq]

theorem superopExp_lEps_conjTranspose (ε t : ℝ) (ρ : Matrix G.n G.n ℂ) :
    Matrix.superopExp t (G.lEps ε) (ρᴴ) = (Matrix.superopExp t (G.lEps ε) ρ)ᴴ := by
  let +nondep : CompleteSpace (Matrix G.n G.n ℂ →L[ℂ] Matrix G.n G.n ℂ) :=
    FiniteDimensional.completeSpace ℂ _
  let A := LinearMap.toContinuousLinearMap (G.lEps ε)
  have hpow (k : ℕ) : (((t : ℂ) • A) ^ k) (ρᴴ) = ((((t : ℂ) • A) ^ k) ρ)ᴴ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change (t : ℂ) • G.lEps ε ((((t : ℂ) • A) ^ k) (ρᴴ)) =
        ((t : ℂ) • G.lEps ε ((((t : ℂ) • A) ^ k) ρ))ᴴ
      rw [ih, G.lEps_conjTranspose, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]
  have h1 : HasSum (fun k : ℕ ↦ ((k.factorial⁻¹ : ℂ) • ((t : ℂ) • A) ^ k) (ρᴴ))
      (Matrix.superopExp t (G.lEps ε) (ρᴴ)) := by
    have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • A)).map
      (ContinuousLinearMap.apply ℂ (Matrix G.n G.n ℂ) (ρᴴ))
      (ContinuousLinearMap.apply ℂ _ (ρᴴ)).continuous
    rw [Matrix.superopExp_def]
    exact hs.congr_fun fun _ ↦ rfl
  have h2 : HasSum (fun k : ℕ ↦ (((k.factorial⁻¹ : ℂ) • ((t : ℂ) • A) ^ k) ρ)ᴴ)
      ((Matrix.superopExp t (G.lEps ε) ρ)ᴴ) := by
    have hs := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • A)).map
      (ContinuousLinearMap.apply ℂ (Matrix G.n G.n ℂ) ρ)
      (ContinuousLinearMap.apply ℂ _ ρ).continuous).map
      (conjTransposeCLM G.n) (conjTransposeCLM G.n).continuous
    rw [Matrix.superopExp_def]
    exact hs.congr_fun fun _ ↦ rfl
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  simp only [smul_apply, hpow k, Matrix.conjTranspose_smul, RCLike.star_def,
    map_inv₀, map_natCast]

theorem k0Bar_conjTranspose (ρ : Matrix G.n G.n ℂ) : G.k0Bar (ρᴴ) = (G.k0Bar ρ)ᴴ :=
  G.isCPTP_k0Bar.1.map_conjTranspose ρ

theorem isHermitian_k0Bar {ρ : Matrix G.n G.n ℂ} (hρ : ρ.IsHermitian) :
    (G.k0Bar ρ).IsHermitian :=
  G.isCPTP_k0Bar.1.isHermitian hρ

/-- Exponential convergence of the Heisenberg semigroup $\exp(t\mathcal{L}_0^*) \to
\overline{\mathcal{K}}_0^*$ with the same prefactor $M_0$ and rate $\gamma_0$. -/
theorem exp_conv_adjoint (t : ℝ) (ht : 0 ≤ t) (A : Matrix G.n G.n ℂ) :
    ‖Matrix.superopExp t G.l0Adj A - G.k0BarAdj A‖ ≤ G.M₀ * Real.exp (-G.γ₀ * t) * ‖A‖ := by
  set Y := Matrix.superopExp t G.l0Adj A - G.k0BarAdj A
  by_cases hY0 : ‖Y‖ = 0
  · have := G.hM₀; rw [hY0]; positivity
  · have hY_pos : 0 < ‖Y‖ := lt_of_le_of_ne (norm_nonneg Y) (Ne.symm hY0)
    have hadj : frobeniusAdjoint (Matrix.superopExp t G.l0 - G.k0Bar) A = Y := by
      simp [Y, l0Adj_def, k0BarAdj_def, superopExp_frobeniusAdjoint]
    have hsq : ‖Y‖ ^ 2 ≤ G.M₀ * Real.exp (-G.γ₀ * t) * ‖A‖ * ‖Y‖ := by
      have hre : ‖Y‖ ^ 2 = ((Yᴴ * Y).trace).re := by
        rw [trace_conjTranspose_mul_self_eq_norm_sq, Complex.ofReal_re (‖Y‖ ^ 2)]
      rw [hre]
      conv_lhs => arg 1; arg 1; arg 1; arg 1; rw [← hadj]
      rw [trace_conjTranspose_mul_frobeniusAdjoint]
      calc ((Aᴴ * (Matrix.superopExp t G.l0 - G.k0Bar) Y).trace).re
          ≤ ‖(Aᴴ * (Matrix.superopExp t G.l0 - G.k0Bar) Y).trace‖ := Complex.re_le_norm _
        _ ≤ ‖A‖ * ‖(Matrix.superopExp t G.l0 - G.k0Bar) Y‖ :=
            norm_trace_conjTranspose_mul_le A _
        _ ≤ ‖A‖ * (G.M₀ * Real.exp (-G.γ₀ * t) * ‖Y‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg A)
            simpa [l0_def] using G.exp_conv t ht Y
        _ = G.M₀ * Real.exp (-G.γ₀ * t) * ‖A‖ * ‖Y‖ := by ring
    nlinarith

/-- Pointwise convergence $\lim_{t \to +\infty} \exp(t\mathcal{L}_0^*)(A) =
\overline{\mathcal{K}}_0^*(A)$. -/
theorem tendsto_superopExp_l0Adj (A : Matrix G.n G.n ℂ) :
    Filter.Tendsto (fun t : ℝ ↦ Matrix.superopExp t G.l0Adj A)
      Filter.atTop (nhds (G.k0BarAdj A)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ G.exp_conv_adjoint t ht A⟩) ?_
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-G.γ₀ * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr G.hγ₀))
  simpa using (hexp.const_mul G.M₀).mul_const ‖A‖

@[simp]
theorem k0BarAdj_k0BarAdj (A : Matrix G.n G.n ℂ) :
    G.k0BarAdj (G.k0BarAdj A) = G.k0BarAdj A := by
  rw [k0BarAdj_def, ← LinearMap.comp_apply, ← frobeniusAdjoint_comp, G.k0Bar_comp_k0Bar]

@[simp]
theorem l0Adj_k0BarAdj (A : Matrix G.n G.n ℂ) : G.l0Adj (G.k0BarAdj A) = 0 := by
  have hcomp : G.k0Bar.comp G.l0 = 0 := LinearMap.ext G.k0Bar_l0
  rw [l0Adj_def, k0BarAdj_def, ← LinearMap.comp_apply, ← frobeniusAdjoint_comp, hcomp,
    frobeniusAdjoint_zero, LinearMap.zero_apply]

@[simp]
theorem k0BarAdj_l0Adj (A : Matrix G.n G.n ℂ) : G.k0BarAdj (G.l0Adj A) = 0 := by
  have hcomp : G.l0.comp G.k0Bar = 0 := LinearMap.ext G.l0_k0Bar
  rw [l0Adj_def, k0BarAdj_def, ← LinearMap.comp_apply, ← frobeniusAdjoint_comp, hcomp,
    frobeniusAdjoint_zero, LinearMap.zero_apply]

theorem l0Adj_conjTranspose (A : Matrix G.n G.n ℂ) :
    G.l0Adj (Aᴴ) = (G.l0Adj A)ᴴ := by
  rw [l0Adj_def]
  exact frobeniusAdjoint_conjTranspose G.l0_conjTranspose A

theorem l1Adj_conjTranspose (A : Matrix G.n G.n ℂ) :
    G.l1Adj (Aᴴ) = (G.l1Adj A)ᴴ := by
  rw [l1Adj_def]
  exact frobeniusAdjoint_conjTranspose G.l1_conjTranspose A

theorem isHermitian_l1Adj {A : Matrix G.n G.n ℂ} (hA : A.IsHermitian) :
    (G.l1Adj A).IsHermitian := by
  rw [Matrix.IsHermitian, ← G.l1Adj_conjTranspose, hA.eq]

theorem lEpsAdj_conjTranspose (ε : ℝ) (A : Matrix G.n G.n ℂ) :
    G.lEpsAdj ε (Aᴴ) = (G.lEpsAdj ε A)ᴴ := by
  rw [G.lEpsAdj_eq_frobeniusAdjoint]
  exact frobeniusAdjoint_conjTranspose (G.lEps_conjTranspose ε) A

theorem isHermitian_lEpsAdj (ε : ℝ) {A : Matrix G.n G.n ℂ} (hA : A.IsHermitian) :
    (G.lEpsAdj ε A).IsHermitian := by
  rw [Matrix.IsHermitian, ← G.lEpsAdj_conjTranspose, hA.eq]

theorem k0BarAdj_conjTranspose (A : Matrix G.n G.n ℂ) :
    G.k0BarAdj (Aᴴ) = (G.k0BarAdj A)ᴴ := by
  rw [k0BarAdj_def]
  exact frobeniusAdjoint_conjTranspose G.k0Bar_conjTranspose A

theorem isHermitian_k0BarAdj {A : Matrix G.n G.n ℂ} (hA : A.IsHermitian) :
    (G.k0BarAdj A).IsHermitian := by
  rw [Matrix.IsHermitian, ← G.k0BarAdj_conjTranspose, hA.eq]

/-- Uniform operator bound prefactor $\frac{M_0}{\gamma_0}(1 + 2|n|)$ for
$\overline{\mathcal{R}}_0$ and $\overline{\mathcal{R}}_0^*$. -/
@[expose] def r0BarBound : ℝ := (G.M₀ / G.γ₀) * (1 + 2 * (Fintype.card G.n : ℝ))

theorem r0BarBound_def :
    G.r0BarBound = (G.M₀ / G.γ₀) * (1 + 2 * (Fintype.card G.n : ℝ)) := rfl

theorem r0BarBound_pos : 0 < G.r0BarBound := by
  rw [r0BarBound_def]
  have hcard : (0 : ℝ) ≤ Fintype.card G.n := Nat.cast_nonneg _
  exact mul_pos (div_pos G.hM₀ G.hγ₀) (by linarith)

/-- Uniform Frobenius norm bound $\|\overline{\mathcal{K}}_0(W)\|_F \le 2|n|\,\|W\|_F$. -/
theorem norm_k0Bar_le (W : Matrix G.n G.n ℂ) :
    ‖G.k0Bar W‖ ≤ 2 * (Fintype.card G.n : ℝ) * ‖W‖ :=
  cptp_norm_apply_le G.isCPTP_k0Bar W

/-- Operator norm of $\mathcal{L}_1$ on $(M_n(\mathbb{C}), \|\cdot\|_F)$. -/
@[expose] def l1Norm : ℝ := ‖LinearMap.toContinuousLinearMap G.l1‖

theorem l1Norm_def : G.l1Norm = ‖LinearMap.toContinuousLinearMap G.l1‖ := rfl

theorem l1Norm_nonneg : 0 ≤ G.l1Norm := by
  rw [l1Norm_def]
  exact norm_nonneg _

theorem norm_l1_apply_le (W : Matrix G.n G.n ℂ) : ‖G.l1 W‖ ≤ G.l1Norm * ‖W‖ := by
  rw [l1Norm_def]
  exact (LinearMap.toContinuousLinearMap G.l1).le_opNorm W

theorem norm_l1Adj_apply_le (W : Matrix G.n G.n ℂ) : ‖G.l1Adj W‖ ≤ G.l1Norm * ‖W‖ := by
  rw [l1Adj_def, l1Norm_def]
  exact norm_frobeniusAdjoint_apply_le G.l1 W

end TwoScaleGKSL

end Papers.arxiv_2303_17308
