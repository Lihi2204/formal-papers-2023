module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Niklas Kolbe, Siegfried
   Müller, "A central scheme for coupled hyperbolic systems", arXiv:2304.13946,
   https://arxiv.org/abs/2304.13946v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2304_13946.RelaxationSystem

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.Basic

/-!
# Well-Posedness and Discrete Relaxation Limit of Coupled Riemann Solvers

Formalizes Section 3.2 and Section 3.4 of Herty, Kolbe, and Müller (`arXiv:2304.13946v1`):

- **Parametrized coupling map and half-Riemann characterization**
  (`\eqref{eq:couplingdataparameterized}`–`\eqref{eq:Q0leftright}`):
  $\tilde{\Psi}_Q(\Sigma; Q_0) = \Psi_Q(Q_R(\Sigma; Q_0), Q_L(\Sigma; Q_0))$ and equivalence
  between coupled half-Riemann solutions and roots of $\tilde{\Psi}_Q(\cdot; Q_0) = 0$.
- **Local implicit-function well-posedness** and counterexample to
  unlocalized global uniqueness: when $\Psi_Q$ is $C^1$, $\tilde{\Psi}_Q(\Sigma_0; Q_0^*) = 0$,
  and $D_\Sigma \tilde{\Psi}_Q(\Sigma_0; Q_0^*)$ is invertible, there exist open balls around
  $Q_0^*$ and $\Sigma_0$ on which a unique $C^1$ local root branch $\Xi$ and local Riemann
  solver $\mathcal{RS}_{\mathrm{loc}}$ exist.
- **Contraction-mapping well-posedness (`\label{lem:banach}` and `\label{rmk:matrixnorm}`)** and
  counterexamples on non-closed/non-convex domains: if $\mathcal{C} \subset \mathbb{R}^{2n}$ is
  nonempty and closed and $T_{Q_0}(\Sigma) = \Sigma - A(Q_0) \tilde{\Psi}_Q(\Sigma; Q_0)$ maps
  $\mathcal{C}$ into itself with Lipschitz constant $K < 1$ (in particular when
  $\sup_{\Sigma \in \mathcal{C}} \|I - A(Q_0) D_\Sigma \tilde{\Psi}_Q(\Sigma; Q_0)\| \le K < 1$
  on convex $\mathcal{C}$), then a unique $\mathcal{C}$-restricted Riemann solver exists.
- **Discrete zero-relaxation limit**: asymptotic preservation
  $Q_0(\varepsilon) = Q_0^0 + \mathcal{O}(\varepsilon) \implies
  \mathcal{RS}(Q_0(\varepsilon)) = \mathcal{RS}(Q_0^0) + \mathcal{O}(\varepsilon)$ and
  $\Psi_Q(\mathcal{RS}(Q_0^0)) = 0$.

## Main declarations

- `Papers.arxiv_2304_13946.paramCoupling`, `Papers.arxiv_2304_13946.laxStatePair_injective`,
  `Papers.arxiv_2304_13946.isHalfRiemannSolution_iff_exists_paramCoupling`,
  `Papers.arxiv_2304_13946.exists_local_riemannSolver_of_contDiff`,
  `Papers.arxiv_2304_13946.lemma1_global_counterexample`,
  `Papers.arxiv_2304_13946.fixedPointStep`,
  `Papers.arxiv_2304_13946.exists_unique_riemannSolver_on_closed_of_contracting`,
  `Papers.arxiv_2304_13946.fderiv_fixedPointStep`,
  `Papers.arxiv_2304_13946.contractingOn_fixedPointStep_of_opNorm_deriv_le`,
  `Papers.arxiv_2304_13946.contractingOn_fixedPointStep_of_opNorm_I_sub_mul_deriv_le`,
  `Papers.arxiv_2304_13946.lemma2_open_set_counterexample`,
  `Papers.arxiv_2304_13946.lemma2_global_nonuniqueness_counterexample`,
  `Papers.arxiv_2304_13946.remark1_nonconvex_counterexample`,
  `Papers.arxiv_2304_13946.riemannSolver_isBigO_of_differentiableAt`,
  `Papers.arxiv_2304_13946.coupling_limit_of_riemannSolver_isBigO`,
  `Papers.arxiv_2304_13946.discrete_relaxation_limit_of_global_implicit`,
  `Papers.arxiv_2304_13946.wellPosedness_nonvacuity_witness`.

## Source correspondence

- `system-coupling.tex`:
  Section 3.2 (`\label{sec:generalcoupling}`: `\label{lem:implicit}`) and Section 3.4
  (`\label{sec:discretelimit}`, `\eqref{eq:limitpara}`).
  See `Papers/arxiv_2304_13946/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2304_13946

open Filter Topology

/-! ### 1. Parametrized Coupling Map and Half-Riemann Equivalence -/

section ParametrizedCoupling

variable {n l : ℕ}

/-- Shorthand for a pair of left and right relaxation states
$Q = (Q^-, Q^+) \in (\mathbb{R}^n \times \mathbb{R}^n)^2$. -/
abbrev StatePair (n : ℕ) :=
  (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))

/-- Shorthand for the wave-strength parameter pair
$\Sigma = (\Sigma^-, \Sigma^+) \in \mathbb{R}^n \times \mathbb{R}^n$. -/
abbrev WaveParam (n : ℕ) :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-- Parametrized coupling data map
$\Sigma \mapsto (Q_R(\Sigma^-; Q_0^-), Q_L(\Sigma^+; Q_0^+))$
(`\eqref{eq:couplingdataparameterized}`). -/
noncomputable def laxStatePair (a₁ a₂ : Fin n → ℝ) (Q₀ : StatePair n)
    (σ : WaveParam n) : StatePair n :=
  (laxStateMinus a₁ Q₀.1 σ.1, laxStatePlus a₂ Q₀.2 σ.2)

theorem laxStatePair_def (a₁ a₂ : Fin n → ℝ) (Q₀ : StatePair n)
    (σ : WaveParam n) :
    laxStatePair a₁ a₂ Q₀ σ = (laxStateMinus a₁ Q₀.1 σ.1, laxStatePlus a₂ Q₀.2 σ.2) := rfl

@[simp, grind =]
theorem laxStatePair_zero (a₁ a₂ : Fin n → ℝ) (Q₀ : StatePair n) :
    laxStatePair a₁ a₂ Q₀ 0 = Q₀ := by
  simp [laxStatePair]

/-- Parametrized coupling function
$\tilde{\Psi}_Q(\Sigma; Q_0) := \Psi_Q(Q_R(\Sigma^-; Q_0^-), Q_L(\Sigma^+; Q_0^+))$. -/
noncomputable def paramCoupling (a₁ a₂ : Fin n → ℝ)
    (psiQ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin l))
    (σ : WaveParam n) (Q₀ : StatePair n) : EuclideanSpace ℝ (Fin l) :=
  psiQ (laxStateMinus a₁ Q₀.1 σ.1) (laxStatePlus a₂ Q₀.2 σ.2)

theorem paramCoupling_def (a₁ a₂ : Fin n → ℝ)
    (psiQ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin l))
    (σ : WaveParam n) (Q₀ : StatePair n) :
    paramCoupling a₁ a₂ psiQ σ Q₀ =
      psiQ (laxStateMinus a₁ Q₀.1 σ.1) (laxStatePlus a₂ Q₀.2 σ.2) := rfl

/-- For any $a_1, a_2$ and $Q_0$, the wave-strength parametrization
$\Sigma \mapsto (Q_R(\Sigma; Q_0), Q_L(\Sigma; Q_0))$ is injective. -/
theorem laxStatePair_injective (a₁ a₂ : Fin n → ℝ) (Q₀ : StatePair n) :
    Function.Injective (laxStatePair a₁ a₂ Q₀) := by
  intro σ₁ σ₂ h
  have h1 : Q₀.1.2 + σ₁.1 = Q₀.1.2 + σ₂.1 := congrArg (fun p ↦ p.1.2) h
  have h2 : Q₀.2.2 + σ₁.2 = Q₀.2.2 + σ₂.2 := congrArg (fun p ↦ p.2.2) h
  ext1
  · exact add_left_cancel h1
  · exact add_left_cancel h2

/-- A pair $(Q_R, Q_L)$ solves the coupled half-Riemann problem for $(Q_0^-, Q_0^+)$ if and only
if there exists $\Sigma = (\Sigma^-, \Sigma^+)$ with $(Q_R, Q_L) = (Q_R(\Sigma; Q_0),
Q_L(\Sigma; Q_0))$ and $\tilde{\Psi}_Q(\Sigma; Q_0) = 0$. -/
theorem isHalfRiemannSolution_iff_exists_paramCoupling (a₁ a₂ : Fin n → ℝ)
    (psiQ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin l))
    (Q₀ : StatePair n) (QR QL : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    IsHalfRiemannSolution a₁ a₂ psiQ Q₀.1 Q₀.2 QR QL ↔
      ∃ σ : WaveParam n, laxStatePair a₁ a₂ Q₀ σ = (QR, QL) ∧
        paramCoupling a₁ a₂ psiQ σ Q₀ = 0 := by
  constructor
  · rintro ⟨⟨σ₁, rfl⟩, ⟨σ₂, rfl⟩, hpsi⟩
    exact ⟨(σ₁, σ₂), rfl, hpsi⟩
  · rintro ⟨⟨σ₁, σ₂⟩, hp, hpsi⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact ⟨⟨σ₁, rfl⟩, ⟨σ₂, rfl⟩, hpsi⟩

end ParametrizedCoupling

/-! ### 2. Local Implicit-Function Well-Posedness (Lemma 1) -/

section ImplicitFunctionWellPosedness

variable {n l : ℕ}

private theorem contDiff_lpCoord (m : ℕ) (i : Fin m) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) :=
  ({ toFun := fun x ↦ x i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
     cont := PiLp.continuous_apply 2 _ i } : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff

private theorem contDiff_toLp2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f : E → EuclideanSpace ℝ (Fin m)} (hf : ∀ i, ContDiff ℝ 1 (fun x ↦ f x i)) :
    ContDiff ℝ 1 f := by
  let L : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := WithLp.toLp 2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := by fun_prop }
  exact L.contDiff.comp (contDiff_pi.mpr hf)

private theorem contDiff_sp1 {f : StatePair 1 → EuclideanSpace ℝ (Fin 1)}
    (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (fun p ↦ f p 0) :=
  (contDiff_lpCoord 1 0).comp hf

private theorem contDiff_statePair1_toLp2 {c₀ c₁ : StatePair 1 → ℝ}
    (hc₀ : ContDiff ℝ 1 c₀) (hc₁ : ContDiff ℝ 1 c₁) :
    ContDiff ℝ 1 (fun p : StatePair 1 ↦ WithLp.toLp 2 ![c₀ p, c₁ p]) := by
  refine contDiff_toLp2 (fun i ↦ ?_)
  fin_cases i <;> assumption

private theorem dist_lp1_eq (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq]; simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- Smoothness (`ContDiff ℝ 1`) of the linear map `mulDiagVec d` on `EuclideanSpace ℝ (Fin n)`. -/
private theorem contDiff_mulDiagVec (d : Fin n → ℝ) :
    ContDiff ℝ 1 (mulDiagVec d) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := mulDiagVec d
      map_add' := mulDiagVec_add d
      map_smul' := mulDiagVec_smul d
      cont := by
        rw [funext (mulDiagVec_def d)]
        fun_prop }
  exact L.contDiff

/-- Smoothness (`ContDiff ℝ 1`) of `laxStatePair a₁ a₂` in `(Q₀, σ)`. -/
private theorem contDiff_laxStatePair (a₁ a₂ : Fin n → ℝ) :
    ContDiff ℝ 1 (fun p : StatePair n × WaveParam n ↦ laxStatePair a₁ a₂ p.1 p.2) := by
  simp only [laxStatePair, laxStateMinus_def, laxStatePlus_def]
  have h1 := contDiff_mulDiagVec (fun j ↦ (Real.sqrt (a₁ j))⁻¹)
  have h2 := contDiff_mulDiagVec (fun j ↦ (Real.sqrt (a₂ j))⁻¹)
  fun_prop

/-- **`\label{lem:implicit}`, repaired local version**:
Suppose $\Psi_Q$ is $C^1$ (`ContDiff ℝ 1`), $\tilde{\Psi}_Q(\Sigma_0; Q_0^*) = 0$, and the
partial derivative $D_\Sigma \tilde{\Psi}_Q(\Sigma_0; Q_0^*) : \mathbb{R}^{2n} \simeq_L
\mathbb{R}^l$ is a continuous linear equivalence (invertible Jacobian). Then there exist open
balls $B_{Q_0^*}$ around $Q_0^*$ and $B_{\Sigma_0}$ around $\Sigma_0$, together with a $C^1$
parameter map $\Xi : \mathbb{R}^{4n} \to \mathbb{R}^{2n}$ and local Riemann solver
$\mathcal{RS}_{\mathrm{loc}} : \mathbb{R}^{4n} \to \mathbb{R}^{4n}$, such that:
1. $\Xi$ and $\mathcal{RS}_{\mathrm{loc}}$ are $C^1$ (`ContDiffOn ℝ 1`) on $B_{Q_0^*}$;
2. for every $\tilde{Q}_0 \in B_{Q_0^*}$ and $\tilde{\Sigma} \in B_{\Sigma_0}$,
   $\tilde{\Psi}_Q(\tilde{\Sigma}; \tilde{Q}_0) = 0 \iff \tilde{\Sigma} = \Xi(\tilde{Q}_0)$;
3. $\mathcal{RS}_{\mathrm{loc}}(\tilde{Q}_0) = (Q_R(\Xi(\tilde{Q}_0); \tilde{Q}_0),
   Q_L(\Xi(\tilde{Q}_0); \tilde{Q}_0))$ is the unique half-Riemann solution for $\tilde{Q}_0$
   with wave strength in $B_{\Sigma_0}$. -/
theorem exists_local_riemannSolver_of_contDiff (a₁ a₂ : Fin n → ℝ)
    {psiQ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin l)}
    (hpsi : ContDiff ℝ 1 (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ psiQ p.1 p.2))
    {Q₀ : StatePair n} {σ₀ : WaveParam n}
    (hroot : paramCoupling a₁ a₂ psiQ σ₀ Q₀ = 0)
    {Dσ : WaveParam n ≃L[ℝ] EuclideanSpace ℝ (Fin l)}
    (hDσ : HasFDerivAt (fun σ ↦ paramCoupling a₁ a₂ psiQ σ Q₀) (Dσ : WaveParam n →L[ℝ] _) σ₀) :
    ∃ (rQ rσ : ℝ) (Ξ : StatePair n → WaveParam n) (RS : StatePair n → StatePair n),
      0 < rQ ∧ 0 < rσ ∧
      ContDiffOn ℝ 1 Ξ (Metric.ball Q₀ rQ) ∧
      ContDiffOn ℝ 1 RS (Metric.ball Q₀ rQ) ∧
      (∀ q ∈ Metric.ball Q₀ rQ, Ξ q ∈ Metric.ball σ₀ rσ) ∧
      (∀ q ∈ Metric.ball Q₀ rQ, ∀ σ ∈ Metric.ball σ₀ rσ,
        paramCoupling a₁ a₂ psiQ σ q = 0 ↔ σ = Ξ q) ∧
      (∀ q ∈ Metric.ball Q₀ rQ,
        RS q = laxStatePair a₁ a₂ q (Ξ q) ∧
        IsHalfRiemannSolution a₁ a₂ psiQ q.1 q.2 (RS q).1 (RS q).2) := by
  let g : StatePair n × WaveParam n → EuclideanSpace ℝ (Fin l) :=
    fun p ↦ paramCoupling a₁ a₂ psiQ p.2 p.1
  have hg_cd : ContDiff ℝ 1 g := hpsi.comp (contDiff_laxStatePair a₁ a₂)
  let Φ : StatePair n × WaveParam n → StatePair n × EuclideanSpace ℝ (Fin l) := fun p ↦ (p.1, g p)
  have hΦ_cd : ContDiff ℝ 1 Φ := contDiff_fst.prodMk hg_cd
  have hg_diff : DifferentiableAt ℝ g (Q₀, σ₀) := hg_cd.differentiable one_ne_zero (Q₀, σ₀)
  let Dg : (StatePair n × WaveParam n) →L[ℝ] EuclideanSpace ℝ (Fin l) := fderiv ℝ g (Q₀, σ₀)
  have hDg_snd : ∀ v : WaveParam n, Dg (0, v) = Dσ v := by
    intro v
    have hcomp : HasFDerivAt (fun σ : WaveParam n ↦ g (Q₀, σ))
        (Dg.comp (ContinuousLinearMap.inr ℝ (StatePair n) (WaveParam n))) σ₀ :=
      hg_diff.hasFDerivAt.comp σ₀ ((hasFDerivAt_const Q₀ σ₀).prodMk (hasFDerivAt_id σ₀))
    exact DFunLike.congr_fun (hcomp.unique hDσ) v
  let Dq : StatePair n →L[ℝ] EuclideanSpace ℝ (Fin l) :=
    Dg.comp (ContinuousLinearMap.inl ℝ (StatePair n) (WaveParam n))
  let DΦ : (StatePair n × WaveParam n) ≃L[ℝ] (StatePair n × EuclideanSpace ℝ (Fin l)) :=
    { toFun := fun p ↦ (p.1, Dq p.1 + Dσ p.2)
      map_add' := fun _ _ ↦ by ext1 <;> simp [map_add]; abel
      map_smul' := fun _ _ ↦ by ext1 <;> simp [map_smul]
      invFun := fun r ↦ (r.1, Dσ.symm (r.2 - Dq r.1))
      left_inv := fun _ ↦ by
        ext1
        · rfl
        · simp [add_sub_cancel_left]
      right_inv := fun _ ↦ by
        ext1
        · rfl
        · simp [add_sub_cancel]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hΦ_fderiv : HasFDerivAt Φ (DΦ : (StatePair n × WaveParam n) →L[ℝ] _) (Q₀, σ₀) := by
    have h1 : HasFDerivAt (fun p : StatePair n × WaveParam n ↦ p.1)
        (ContinuousLinearMap.fst ℝ (StatePair n) (WaveParam n)) (Q₀, σ₀) := hasFDerivAt_fst
    convert h1.prodMk hg_diff.hasFDerivAt using 1
    apply ContinuousLinearMap.ext; rintro ⟨dq, dσ⟩
    change (dq, Dq dq + Dσ dσ) = (dq, Dg (dq, dσ))
    have hsplit : (dq, dσ) = (dq, (0 : WaveParam n)) + ((0 : StatePair n), dσ) := by simp
    rw [hsplit, map_add, hDg_snd]; rfl
  let φ := hΦ_cd.contDiffAt.toOpenPartialHomeomorph Φ hΦ_fderiv one_ne_zero
  have hsrc_mem : (Q₀, σ₀) ∈ φ.source :=
    hΦ_cd.contDiffAt.mem_toOpenPartialHomeomorph_source hΦ_fderiv one_ne_zero
  have hΦ_pt : Φ (Q₀, σ₀) = (Q₀, 0) := Prod.ext rfl hroot
  have htgt_mem : (Q₀, (0 : EuclideanSpace ℝ (Fin l))) ∈ φ.target := by
    rw [← hΦ_pt]
    exact hΦ_cd.contDiffAt.image_mem_toOpenPartialHomeomorph_target hΦ_fderiv one_ne_zero
  let Ξ : StatePair n → WaveParam n := fun q ↦ (φ.symm (q, 0)).2
  let RS : StatePair n → StatePair n := fun q ↦ laxStatePair a₁ a₂ q (Ξ q)
  have hsymm_cdAt : ContDiffAt ℝ 1 φ.symm (Q₀, (0 : EuclideanSpace ℝ (Fin l))) := by
    rw [← hΦ_pt]; exact hΦ_cd.contDiffAt.to_localInverse hΦ_fderiv one_ne_zero
  obtain ⟨r_cd, hr_cd, hsymm_ball_cdAt⟩ :=
    Metric.nhds_basis_ball.eventually_iff.mp (hsymm_cdAt.eventually (by norm_num))
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp φ.open_source (Q₀, σ₀) hsrc_mem
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp φ.open_target (Q₀, 0) htgt_mem
  let rσ : ℝ := r₁ / 2
  have hrσ : 0 < rσ := half_pos hr₁
  have hΞ_cont : ContinuousAt Ξ Q₀ :=
    ContinuousAt.comp (f := fun q : StatePair n ↦ (q, (0 : EuclideanSpace ℝ (Fin l))))
      (g := fun p ↦ (φ.symm p).2) (φ.continuousAt_symm htgt_mem).snd
      (continuousAt_id.prodMk continuousAt_const)
  obtain ⟨r₃, hr₃, hΞ_ball⟩ := Metric.continuousAt_iff.mp hΞ_cont rσ hrσ
  have hΞ_self : Ξ Q₀ = σ₀ := by
    have hinv : φ.symm (Φ (Q₀, σ₀)) = (Q₀, σ₀) := φ.left_inv hsrc_mem
    rw [hΦ_pt] at hinv; exact congrArg Prod.snd hinv
  let rQ : ℝ := min (min (r₁ / 2) r_cd) (min r₂ r₃)
  have hrQ : 0 < rQ := lt_min (lt_min (half_pos hr₁) hr_cd) (lt_min hr₂ hr₃)
  have hq_tgt : ∀ q ∈ Metric.ball Q₀ rQ, (q, (0 : EuclideanSpace ℝ (Fin l))) ∈ φ.target := by
    intro q hq; apply hball₂
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact lt_of_lt_of_le (Metric.mem_ball.mp hq) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hΞ_mem : ∀ q ∈ Metric.ball Q₀ rQ, Ξ q ∈ Metric.ball σ₀ rσ := by
    intro q hq; rw [Metric.mem_ball, ← hΞ_self]; apply hΞ_ball
    exact lt_of_lt_of_le (Metric.mem_ball.mp hq) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hpair_src : ∀ q ∈ Metric.ball Q₀ rQ, ∀ σ ∈ Metric.ball σ₀ rσ, (q, σ) ∈ φ.source := by
    intro q hq σ hσ; apply hball₁; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hq)
      (le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hr₁).le),
      lt_of_lt_of_le (Metric.mem_ball.mp hσ) (half_lt_self hr₁).le⟩
  have hΞ_cdOn : ContDiffOn ℝ 1 Ξ (Metric.ball Q₀ rQ) := by
    have hmap : Set.MapsTo (fun q : StatePair n ↦ (q, (0 : EuclideanSpace ℝ (Fin l))))
        (Metric.ball Q₀ rQ) (Metric.ball (Q₀, (0 : EuclideanSpace ℝ (Fin l))) r_cd) := by
      intro q hq; rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact lt_of_lt_of_le (Metric.mem_ball.mp hq) (le_trans (min_le_left _ _) (min_le_right _ _))
    have hsymm_cdOn : ContDiffOn ℝ 1 φ.symm
        (Metric.ball (Q₀, (0 : EuclideanSpace ℝ (Fin l))) r_cd) :=
      fun y hy ↦ (hsymm_ball_cdAt hy).contDiffWithinAt
    exact contDiff_snd.comp_contDiffOn
      (hsymm_cdOn.comp (contDiffOn_id.prodMk contDiffOn_const) hmap)
  have hRS_cdOn : ContDiffOn ℝ 1 RS (Metric.ball Q₀ rQ) :=
    (contDiff_laxStatePair a₁ a₂).comp_contDiffOn (contDiffOn_id.prodMk hΞ_cdOn)
  have hroot_q : ∀ q ∈ Metric.ball Q₀ rQ, paramCoupling a₁ a₂ psiQ (Ξ q) q = 0 := by
    intro q hq
    have hright := φ.right_inv (hq_tgt q hq)
    change Φ (φ.symm (q, 0)) = (q, 0) at hright
    have hfst : (φ.symm (q, 0)).1 = q := congrArg Prod.fst hright
    have hsnd : g (φ.symm (q, 0)) = 0 := congrArg Prod.snd hright
    have hpair_eq : (φ.symm (q, 0)) = (q, Ξ q) := Prod.ext hfst rfl
    rwa [hpair_eq] at hsnd
  refine ⟨rQ, rσ, Ξ, RS, hrQ, hrσ, hΞ_cdOn, hRS_cdOn, hΞ_mem, ?_, ?_⟩
  · intro q hq σ hσ
    refine ⟨fun hzero ↦ ?_, by rintro rfl; exact hroot_q q hq⟩
    have hΦ_eq : Φ (q, σ) = (q, 0) := Prod.ext rfl hzero
    have hinv := φ.left_inv (hpair_src q hq σ hσ)
    change φ.symm (Φ (q, σ)) = (q, σ) at hinv
    rw [hΦ_eq] at hinv
    exact (congrArg Prod.snd hinv).symm
  · intro q hq
    exact ⟨rfl, (isHalfRiemannSolution_iff_exists_paramCoupling a₁ a₂ psiQ q _ _).mpr
      ⟨Ξ q, rfl, hroot_q q hq⟩⟩

/-- **Counterexample to unlocalized implicit-function uniqueness**:
For $n = 1$, $a_1 = a_2 = 1$, and the polynomial ($C^\infty$) coupling function
$\Psi_Q(Q_R, Q_L) = \bigl(\frac{1}{2}(V_R - U_R),\; \frac{1}{2}(V_L + U_L) -
\frac{1}{2}(V_R + U_R)\bigl(\frac{1}{2}(V_L + U_L)\bigr)^2\bigr)$,
all unlocalized implicit-function hypotheses hold globally at $Q_0^* = (0, 0)$ ($\Psi_Q$ is $C^1$,
$\Sigma_0 = (0, 0)$ is the unique global root in $\mathbb{R}^2$, and
$D_\Sigma \tilde{\Psi}_Q(0; 0) = I_2$ is invertible), yet every open ball $B(0, r)$ around $Q_0^*$
contains a state $\tilde{Q}_0$ admitting two distinct coupled half-Riemann solutions. -/
theorem lemma1_global_counterexample :
    let a : Fin 1 → ℝ := fun _ ↦ 1
    let psiQ : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 2) :=
      fun QR QL ↦ WithLp.toLp 2 ![
        (1 / 2 : ℝ) * (QR.2 0 - QR.1 0),
        (1 / 2 : ℝ) * (QL.2 0 + QL.1 0) -
          (1 / 2 : ℝ) * (QR.2 0 + QR.1 0) * ((1 / 2 : ℝ) * (QL.2 0 + QL.1 0)) ^ 2]
    ContDiff ℝ 1 (fun p : StatePair 1 ↦ psiQ p.1 p.2) ∧
    (∀ σ : WaveParam 1, paramCoupling a a psiQ σ 0 = 0 ↔ σ = 0) ∧
    (∃ Dσ : WaveParam 1 ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun σ ↦ paramCoupling a a psiQ σ 0) (Dσ : WaveParam 1 →L[ℝ] _) 0) ∧
    (∀ r : ℝ, 0 < r →
      ∃ q ∈ Metric.ball (0 : StatePair 1) r,
      ∃ QRQL₁ QRQL₂ : StatePair 1,
        QRQL₁ ≠ QRQL₂ ∧
        IsHalfRiemannSolution a a psiQ q.1 q.2 QRQL₁.1 QRQL₁.2 ∧
        IsHalfRiemannSolution a a psiQ q.1 q.2 QRQL₂.1 QRQL₂.2) := by
  dsimp only
  have h1 := contDiff_sp1 (contDiff_fst.comp contDiff_fst)
  have h2 := contDiff_sp1 (contDiff_snd.comp contDiff_fst)
  have h3 := contDiff_sp1 (contDiff_fst.comp contDiff_snd)
  have h4 := contDiff_sp1 (contDiff_snd.comp contDiff_snd)
  refine ⟨contDiff_statePair1_toLp2 (by fun_prop) (by fun_prop), ?_, ?_, ?_⟩
  · intro σ
    constructor
    · intro h
      have h0 := congrFun (congrArg WithLp.ofLp h) 0
      have h1 := congrFun (congrArg WithLp.ofLp h) 1
      simp [paramCoupling, laxStateMinus_def, laxStatePlus_def] at h0 h1
      ext1 <;> ext j <;> fin_cases j <;> simp <;> linarith
    · rintro rfl
      ext j
      fin_cases j <;> simp [paramCoupling, laxStateMinus_def, laxStatePlus_def]
  · let Dσ : WaveParam 1 ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun σ ↦ WithLp.toLp 2 ![σ.1 0, σ.2 0]
        map_add' := fun _ _ ↦ by ext j; fin_cases j <;> rfl
        map_smul' := fun _ _ ↦ by ext j; fin_cases j <;> rfl
        invFun := fun y ↦ (WithLp.toLp 2 ![y 0], WithLp.toLp 2 ![y 1])
        left_inv := fun _ ↦ by ext1 <;> ext j <;> fin_cases j <;> rfl
        right_inv := fun _ ↦ by ext j; fin_cases j <;> rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    refine ⟨Dσ, ?_⟩
    have hlin : (fun σ : WaveParam 1 ↦ paramCoupling (fun _ ↦ 1) (fun _ ↦ 1)
        (fun QR QL ↦ WithLp.toLp 2 ![
          (1 / 2 : ℝ) * (QR.2 0 - QR.1 0),
          (1 / 2 : ℝ) * (QL.2 0 + QL.1 0) -
            (1 / 2 : ℝ) * (QR.2 0 + QR.1 0) * ((1 / 2 : ℝ) * (QL.2 0 + QL.1 0)) ^ 2]) σ 0) =
        (Dσ : WaveParam 1 →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
      funext σ; ext j
      fin_cases j <;> simp [Dσ, paramCoupling, laxStateMinus_def, laxStatePlus_def] <;> ring
    rw [hlin]
    exact Dσ.hasFDerivAt
  · intro r hr
    let δ : ℝ := r / 2
    have hδ_pos : 0 < δ := half_pos hr
    have hδ : δ ≠ 0 := ne_of_gt hδ_pos
    let qδ : StatePair 1 := ((WithLp.toLp 2 ![δ], WithLp.toLp 2 ![δ]), (0, 0))
    let σ₁ : WaveParam 1 := 0
    let σ₂ : WaveParam 1 := (0, WithLp.toLp 2 ![δ⁻¹])
    have hq_mem : qδ ∈ Metric.ball (0 : StatePair 1) r := by
      have hd1 : dist (WithLp.toLp 2 ![δ] : EuclideanSpace ℝ (Fin 1)) 0 = δ := by
        rw [dist_lp1_eq]; simp [abs_of_pos hδ_pos]
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      simp only [qδ, Prod.fst_zero, Prod.snd_zero, dist_self, hd1, max_self,
        max_eq_left hδ_pos.le]
      exact half_lt_self hr
    have hσ_ne : σ₁ ≠ σ₂ := by
      intro heq
      have h0 := congrFun (congrArg WithLp.ofLp (congrArg Prod.snd heq)) 0
      simp [σ₁, σ₂] at h0
      exact hδ h0.symm
    refine ⟨qδ, hq_mem, laxStatePair (fun _ ↦ 1) (fun _ ↦ 1) qδ σ₁,
      laxStatePair (fun _ ↦ 1) (fun _ ↦ 1) qδ σ₂, ?_, ?_, ?_⟩
    · exact fun heq ↦ hσ_ne (laxStatePair_injective _ _ qδ heq)
    · refine (isHalfRiemannSolution_iff_exists_paramCoupling _ _ _ qδ _ _).mpr ⟨σ₁, rfl, ?_⟩
      ext j
      fin_cases j <;> simp [qδ, σ₁, paramCoupling, laxStateMinus_def, laxStatePlus_def]
    · refine (isHalfRiemannSolution_iff_exists_paramCoupling _ _ _ qδ _ _).mpr ⟨σ₂, rfl, ?_⟩
      ext j
      fin_cases j <;> simp [qδ, σ₂, paramCoupling, laxStateMinus_def, laxStatePlus_def]
      field_simp [hδ]; ring

end ImplicitFunctionWellPosedness

/-! ### 3. Contraction-Mapping Well-Posedness (Lemma 2 & Remark 1) -/

section ContractionWellPosedness

variable {n : ℕ}

/-- Fixed-point iteration operator
$T_{Q_0}(\Sigma) = \Sigma - A(Q_0) \tilde{\Psi}_Q(\Sigma; Q_0)$ (`\eqref{eq:fpiteration}`). -/
noncomputable def fixedPointStep (a₁ a₂ : Fin n → ℝ)
    (psiQ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → WaveParam n)
    (A : StatePair n → WaveParam n →ₗ[ℝ] WaveParam n)
    (Q₀ : StatePair n) (σ : WaveParam n) : WaveParam n :=
  σ - A Q₀ (psiQ (laxStateMinus a₁ Q₀.1 σ.1) (laxStatePlus a₂ Q₀.2 σ.2))

theorem fixedPointStep_def (a₁ a₂ : Fin n → ℝ)
    (psiQ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → WaveParam n)
    (A : StatePair n → WaveParam n →ₗ[ℝ] WaveParam n)
    (Q₀ : StatePair n) (σ : WaveParam n) :
    fixedPointStep a₁ a₂ psiQ A Q₀ σ =
      σ - A Q₀ (psiQ (laxStateMinus a₁ Q₀.1 σ.1) (laxStatePlus a₂ Q₀.2 σ.2)) := rfl

/-- When $A(Q_0)$ is injective, fixed points of $T_{Q_0}$ coincide with roots of
$\tilde{\Psi}_Q(\cdot; Q_0) = 0$. -/
theorem isFixedPt_fixedPointStep_iff (a₁ a₂ : Fin n → ℝ)
    (psiQ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → WaveParam n)
    (A : StatePair n → WaveParam n →ₗ[ℝ] WaveParam n)
    {Q₀ : StatePair n} (hA : Function.Injective (A Q₀)) (σ : WaveParam n) :
    Function.IsFixedPt (fixedPointStep a₁ a₂ psiQ A Q₀) σ ↔
      psiQ (laxStateMinus a₁ Q₀.1 σ.1) (laxStatePlus a₂ Q₀.2 σ.2) = 0 := by
  simp only [Function.IsFixedPt, fixedPointStep_def, sub_eq_self]
  exact ⟨fun h ↦ hA (by simpa using h), fun h ↦ by simp [h]⟩

/-- **`\label{lem:banach}`, repaired closed-set version**:
Let $\mathcal{S} \subset \mathbb{R}^{4n}$ and let $\mathcal{C} \subset \mathbb{R}^{2n}$ be
**nonempty and closed**. Suppose that for every $Q_0 \in \mathcal{S}$ there exist an injective
linear map $A(Q_0) : \mathbb{R}^{2n} \to \mathbb{R}^{2n}$ and a contraction constant
$K < 1$ (`ℝ≥0`) such that $T_{Q_0}(\mathcal{C}) \subseteq \mathcal{C}$ and $T_{Q_0}$ is
$K$-Lipschitz on $\mathcal{C}$. Then there is a unique $\mathcal{C}$-restricted Riemann solver
$\mathcal{RS} : \mathcal{S} \to \mathbb{R}^{4n}$ (in particular, when
$\mathcal{C} = \mathrm{Set.univ}$, a unique global Riemann solver on $\mathcal{S}$): for every
$Q_0 \in \mathcal{S}$, there exists a unique wave-strength vector $\sigma \in \mathcal{C}$ with
$\tilde{\Psi}_Q(\sigma; Q_0) = 0$, and for every $\sigma \in \mathcal{C}$,
$\tilde{\Psi}_Q(\sigma; Q_0) = 0 \iff (Q_R(\sigma; Q_0), Q_L(\sigma; Q_0)) = \mathcal{RS}(Q_0)$. -/
theorem exists_unique_riemannSolver_on_closed_of_contracting (a₁ a₂ : Fin n → ℝ)
    (psiQ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → WaveParam n)
    (S : Set (StatePair n)) (C : Set (WaveParam n))
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (A : StatePair n → WaveParam n →ₗ[ℝ] WaveParam n)
    (hA_inj : ∀ Q₀ ∈ S, Function.Injective (A Q₀))
    (hmap : ∀ Q₀ ∈ S, Set.MapsTo (fixedPointStep a₁ a₂ psiQ A Q₀) C C)
    (hcontr : ∀ Q₀ ∈ S, ∃ K : NNReal, K < 1 ∧
      LipschitzOnWith K (fixedPointStep a₁ a₂ psiQ A Q₀) C) :
    ∃ RS : StatePair n → StatePair n,
      (∀ Q₀ ∈ S, (RS Q₀).1 ∈ laxCurveMinus a₁ Q₀.1 ∧
        (RS Q₀).2 ∈ laxCurvePlus a₂ Q₀.2 ∧ psiQ (RS Q₀).1 (RS Q₀).2 = 0) ∧
      (∀ Q₀ ∈ S, ∃! σ ∈ C,
        psiQ (laxStateMinus a₁ Q₀.1 σ.1) (laxStatePlus a₂ Q₀.2 σ.2) = 0) ∧
      (∀ Q₀ ∈ S, ∀ σ ∈ C,
        psiQ (laxStateMinus a₁ Q₀.1 σ.1) (laxStatePlus a₂ Q₀.2 σ.2) = 0 ↔
          laxStatePair a₁ a₂ Q₀ σ = RS Q₀) := by
  classical
  have : Nonempty C := hC_ne.to_subtype
  have : CompleteSpace C := hC_closed.completeSpace_coe
  have hex : ∀ Q₀ ∈ S,
      ∃! σ ∈ C, psiQ (laxStateMinus a₁ Q₀.1 σ.1) (laxStatePlus a₂ Q₀.2 σ.2) = 0 := by
    intro Q₀ hQ₀
    obtain ⟨K, hK, hlip⟩ := hcontr Q₀ hQ₀
    let fC : C → C := fun x ↦ ⟨fixedPointStep a₁ a₂ psiQ A Q₀ x.1, hmap Q₀ hQ₀ x.2⟩
    have hfC : ContractingWith K fC := ⟨hK, hlip.to_restrict⟩
    let σstar : C := hfC.fixedPoint fC
    refine ⟨σstar.1, ⟨σstar.2, ?_⟩, ?_⟩
    · rw [← isFixedPt_fixedPointStep_iff a₁ a₂ psiQ A (hA_inj Q₀ hQ₀)]
      exact congrArg Subtype.val hfC.fixedPoint_isFixedPt
    · rintro σ ⟨hσC, hzero⟩
      have hfix : Function.IsFixedPt fC ⟨σ, hσC⟩ := by
        ext1
        exact (isFixedPt_fixedPointStep_iff a₁ a₂ psiQ A (hA_inj Q₀ hQ₀) σ).mpr hzero
      exact congrArg Subtype.val (hfC.fixedPoint_unique hfix)
  choose Ξ hΞ using hex
  let RS : StatePair n → StatePair n := fun Q₀ ↦
    if h : Q₀ ∈ S then laxStatePair a₁ a₂ Q₀ (Ξ Q₀ h) else 0
  refine ⟨RS, ?_, fun Q₀ hQ₀ ↦ ⟨Ξ Q₀ hQ₀, (hΞ Q₀ hQ₀).1, (hΞ Q₀ hQ₀).2⟩, ?_⟩
  · intro Q₀ hQ₀
    have hRS : RS Q₀ = laxStatePair a₁ a₂ Q₀ (Ξ Q₀ hQ₀) := by simp [RS, hQ₀]
    rw [hRS]
    exact ⟨⟨(Ξ Q₀ hQ₀).1, rfl⟩, ⟨(Ξ Q₀ hQ₀).2, rfl⟩, (hΞ Q₀ hQ₀).1.2⟩
  · intro Q₀ hQ₀ σ hσC
    have hRS : RS Q₀ = laxStatePair a₁ a₂ Q₀ (Ξ Q₀ hQ₀) := by simp [RS, hQ₀]
    rw [hRS]
    refine ⟨fun hzero ↦ congrArg (laxStatePair a₁ a₂ Q₀) ((hΞ Q₀ hQ₀).2 σ ⟨hσC, hzero⟩), ?_⟩
    intro heq
    rw [laxStatePair_injective a₁ a₂ Q₀ heq]
    exact (hΞ Q₀ hQ₀).1.2

/-- Exact Fréchet derivative of the fixed-point operator $T_{Q_0}(\Sigma) = \Sigma - A(Q_0)
\tilde{\Psi}_Q(\Sigma; Q_0)$ (`\label{rmk:matrixnorm}`, `\eqref{eq:fpderivativebound}`):
$D_\Sigma T_{Q_0}(\Sigma) = I - A(Q_0) D_\Sigma \tilde{\Psi}_Q(\Sigma; Q_0)$. -/
theorem fderiv_fixedPointStep (a₁ a₂ : Fin n → ℝ)
    (psiQ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → WaveParam n)
    (A : StatePair n → WaveParam n →ₗ[ℝ] WaveParam n)
    (Q₀ : StatePair n) {σ : WaveParam n}
    (hdiff : DifferentiableAt ℝ
      (fun σ' ↦ psiQ (laxStateMinus a₁ Q₀.1 σ'.1) (laxStatePlus a₂ Q₀.2 σ'.2)) σ) :
    fderiv ℝ (fixedPointStep a₁ a₂ psiQ A Q₀) σ =
      ContinuousLinearMap.id ℝ (WaveParam n) -
        (A Q₀).toContinuousLinearMap.comp
          (fderiv ℝ
            (fun σ' ↦ psiQ (laxStateMinus a₁ Q₀.1 σ'.1) (laxStatePlus a₂ Q₀.2 σ'.2)) σ) := by
  have hlin : HasFDerivAt (fun y : WaveParam n ↦ A Q₀ y) (A Q₀).toContinuousLinearMap
      (psiQ (laxStateMinus a₁ Q₀.1 σ.1) (laxStatePlus a₂ Q₀.2 σ.2)) :=
    (A Q₀).toContinuousLinearMap.hasFDerivAt
  have hcomp : HasFDerivAt
      (fun σ' ↦ A Q₀ (psiQ (laxStateMinus a₁ Q₀.1 σ'.1) (laxStatePlus a₂ Q₀.2 σ'.2)))
      ((A Q₀).toContinuousLinearMap.comp
        (fderiv ℝ (fun σ' ↦ psiQ (laxStateMinus a₁ Q₀.1 σ'.1) (laxStatePlus a₂ Q₀.2 σ'.2)) σ))
      σ :=
    hlin.comp σ hdiff.hasFDerivAt
  exact ((hasFDerivAt_id σ).sub hcomp).fderiv

/-- **`\label{rmk:matrixnorm}`, `\eqref{eq:fpderivativebound}`**:
On a convex set $\mathcal{P} \subset \mathbb{R}^{2n}$, if the operator norm of the derivative
of $T_{Q_0}(\Sigma) = \Sigma - A(Q_0) \tilde{\Psi}_Q(\Sigma; Q_0)$ satisfies
$\|D_\Sigma T_{Q_0}(\Sigma)\| \le K < 1$ for all $\Sigma \in \mathcal{P}$, then $T_{Q_0}$ is
$K$-Lipschitz on $\mathcal{P}$. -/
theorem contractingOn_fixedPointStep_of_opNorm_deriv_le (a₁ a₂ : Fin n → ℝ)
    (psiQ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → WaveParam n)
    (A : StatePair n → WaveParam n →ₗ[ℝ] WaveParam n)
    (Q₀ : StatePair n) {P : Set (WaveParam n)} (hP : Convex ℝ P)
    (hdiff : ∀ σ ∈ P, DifferentiableAt ℝ (fixedPointStep a₁ a₂ psiQ A Q₀) σ)
    {K : NNReal}
    (hbound : ∀ σ ∈ P, ‖fderiv ℝ (fixedPointStep a₁ a₂ psiQ A Q₀) σ‖ ≤ K) :
    LipschitzOnWith K (fixedPointStep a₁ a₂ psiQ A Q₀) P :=
  hP.lipschitzOnWith_of_nnNorm_fderiv_le hdiff (fun σ hσ ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact hbound σ hσ)

/-- **`\label{rmk:matrixnorm}`, `\eqref{eq:fpderivativebound}`, explicit matrix-norm
form**: on a convex set $\mathcal{P} \subset \mathbb{R}^{2n}$, if
$\|I - A(Q_0) D_\Sigma \tilde{\Psi}_Q(\Sigma; Q_0)\| \le K$ for all $\Sigma \in \mathcal{P}$,
then $T_{Q_0}$ is $K$-Lipschitz on $\mathcal{P}$. -/
theorem contractingOn_fixedPointStep_of_opNorm_I_sub_mul_deriv_le (a₁ a₂ : Fin n → ℝ)
    (psiQ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → WaveParam n)
    (A : StatePair n → WaveParam n →ₗ[ℝ] WaveParam n)
    (Q₀ : StatePair n) {P : Set (WaveParam n)} (hP : Convex ℝ P)
    (hdiff : ∀ σ ∈ P, DifferentiableAt ℝ
      (fun σ' ↦ psiQ (laxStateMinus a₁ Q₀.1 σ'.1) (laxStatePlus a₂ Q₀.2 σ'.2)) σ)
    {K : NNReal}
    (hbound : ∀ σ ∈ P, ‖ContinuousLinearMap.id ℝ (WaveParam n) -
      (A Q₀).toContinuousLinearMap.comp
        (fderiv ℝ
          (fun σ' ↦ psiQ (laxStateMinus a₁ Q₀.1 σ'.1) (laxStatePlus a₂ Q₀.2 σ'.2)) σ)‖ ≤ K) :
    LipschitzOnWith K (fixedPointStep a₁ a₂ psiQ A Q₀) P := by
  refine contractingOn_fixedPointStep_of_opNorm_deriv_le a₁ a₂ psiQ A Q₀ hP ?_ ?_
  · intro σ hσ
    exact differentiableAt_id.sub
      ((A Q₀).toContinuousLinearMap.differentiableAt.comp σ (hdiff σ hσ))
  · intro σ hσ
    rw [fderiv_fixedPointStep a₁ a₂ psiQ A Q₀ (hdiff σ hσ)]
    exact hbound σ hσ

/-- **Counterexample to open-set contraction well-posedness
(`\label{lem:banach}`, failure of existence)**:
For $n = 1$, $a_1 = a_2 = 1$, $\mathcal{S} = \mathbb{R}^4$ (nonempty and open), and
$\mathcal{P} = \mathbb{R}^2 \setminus \{0\}$ (nonempty and open, but not closed), there is a
family of bijective matrices $A(Q_0)$ such that for every $Q_0 \in \mathcal{S}$, $T_{Q_0}$ maps
$\mathcal{P}$ into $\mathcal{P}$ and is $\frac{1}{2}$-Lipschitz on $\mathcal{P}$, yet at
$Q_0 = 0 \in \mathcal{S}$ the equation $\tilde{\Psi}_Q(\Sigma; 0) = 0$ has **no** root in
$\mathcal{P}$ because its unique root $\Sigma = 0$ lies on $\partial \mathcal{P} \setminus
\mathcal{P}$. -/
theorem lemma2_open_set_counterexample :
    let a : Fin 1 → ℝ := fun _ ↦ 1
    let S : Set (StatePair 1) := Set.univ
    let P : Set (WaveParam 1) := ({0} : Set (WaveParam 1))ᶜ
    let psiQ : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → WaveParam 1 :=
      fun QR QL ↦ (WithLp.toLp 2 ![(1 / 2 : ℝ) * (QR.2 0 - QR.1 0)],
        WithLp.toLp 2 ![(1 / 2 : ℝ) * (QL.2 0 + QL.1 0)])
    let A : StatePair 1 → WaveParam 1 →ₗ[ℝ] WaveParam 1 :=
      fun Q₀ ↦ if psiQ Q₀.1 Q₀.2 = 0 then (1 / 2 : ℝ) • LinearMap.id else LinearMap.id
    IsOpen S ∧ S.Nonempty ∧ IsOpen P ∧ P.Nonempty ∧
    (1 / 2 : NNReal) < 1 ∧
    (∀ Q₀ ∈ S, Function.Bijective (A Q₀) ∧
      Set.MapsTo (fixedPointStep a a psiQ A Q₀) P P ∧
      LipschitzOnWith (1 / 2 : NNReal) (fixedPointStep a a psiQ A Q₀) P) ∧
    (0 ∈ S ∧ ∀ σ ∈ P, psiQ (laxStateMinus a (0 : StatePair 1).1 σ.1)
      (laxStatePlus a (0 : StatePair 1).2 σ.2) ≠ 0) := by
  dsimp only
  let a : Fin 1 → ℝ := fun _ ↦ 1
  let psiQ : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → WaveParam 1 :=
    fun QR QL ↦ (WithLp.toLp 2 ![(1 / 2 : ℝ) * (QR.2 0 - QR.1 0)],
      WithLp.toLp 2 ![(1 / 2 : ℝ) * (QL.2 0 + QL.1 0)])
  let A : StatePair 1 → WaveParam 1 →ₗ[ℝ] WaveParam 1 :=
    fun Q₀ ↦ if psiQ Q₀.1 Q₀.2 = 0 then (1 / 2 : ℝ) • LinearMap.id else LinearMap.id
  have hpsi_eq : ∀ (Q₀ : StatePair 1) (σ : WaveParam 1),
      psiQ (laxStateMinus a Q₀.1 σ.1) (laxStatePlus a Q₀.2 σ.2) = σ + psiQ Q₀.1 Q₀.2 := by
    intro Q₀ σ
    ext1 <;> ext j <;> fin_cases j <;>
      simp [a, psiQ, laxStateMinus_def, laxStatePlus_def] <;> ring
  refine ⟨isOpen_univ, Set.univ_nonempty, isOpen_compl_singleton,
    ⟨(WithLp.toLp 2 ![1], 0), by simp⟩, by norm_num, ?_, ?_⟩
  · intro Q₀ _
    by_cases hc : psiQ Q₀.1 Q₀.2 = 0
    · have hA : A Q₀ = (1 / 2 : ℝ) • LinearMap.id := ite_eq_left_iff.mpr (fun h ↦ absurd hc h)
      have hstep : ∀ σ : WaveParam 1, fixedPointStep a a psiQ A Q₀ σ = (1 / 2 : ℝ) • σ := by
        intro σ
        simp only [fixedPointStep_def, hpsi_eq, hc, add_zero, hA, LinearMap.smul_apply,
          LinearMap.id_coe, id_eq]
        module
      refine ⟨?_, fun σ hσ ↦ hstep σ ▸ smul_ne_zero (by norm_num) hσ, fun σ₁ _ σ₂ _ ↦ ?_⟩
      · change Function.Bijective (A Q₀); rw [hA]
        exact ⟨fun σ₁ σ₂ h ↦ smul_right_injective (WaveParam 1) (by norm_num : (1 / 2 : ℝ) ≠ 0) h,
          fun σ ↦ ⟨(2 : ℝ) • σ, by simp [smul_smul]⟩⟩
      · rw [hstep, hstep, edist_dist, edist_dist, dist_smul₀, Real.norm_of_nonneg (by norm_num),
          ENNReal.ofReal_mul (by norm_num)]
        simp [one_div, ENNReal.ofReal_inv_of_pos]
    · have hA : A Q₀ = LinearMap.id := ite_eq_right_iff.mpr (fun h ↦ absurd h hc)
      have hstep : ∀ σ : WaveParam 1, fixedPointStep a a psiQ A Q₀ σ = -psiQ Q₀.1 Q₀.2 := by
        intro σ; simp [fixedPointStep_def, hpsi_eq, hA]
      refine ⟨?_, fun σ _ ↦ hstep σ ▸ neg_ne_zero.mpr hc,
        fun σ₁ _ σ₂ _ ↦ by rw [hstep, hstep, edist_self]; exact zero_le⟩
      change Function.Bijective (A Q₀); rw [hA]; exact Function.bijective_id
  · refine ⟨Set.mem_univ _, fun σ hσ hzero ↦ hσ ?_⟩
    have h0 : psiQ (0 : StatePair 1).1 (0 : StatePair 1).2 = 0 := by
      ext1 <;> ext j <;> fin_cases j <;> simp [psiQ]
    have hzero' : psiQ (laxStateMinus a (0 : StatePair 1).1 σ.1)
        (laxStatePlus a (0 : StatePair 1).2 σ.2) = 0 := hzero
    rw [hpsi_eq 0 σ, h0, add_zero] at hzero'
    exact hzero'

/-- **Counterexample to open-set contraction well-posedness
(`\label{lem:banach}`, failure of global uniqueness)**:
On nonempty open sets $\mathcal{S} = \{Q_0 \mid |V_0^- - U_0^-| < 1/8\}$ and
$\mathcal{P} = \{\Sigma \mid |\Sigma^-| < 1/4\}$ with $A(Q_0) = I$, the smooth polynomial
coupling $\Psi_Q(Q_R, Q_L) = (\frac{1}{2}(V_R - U_R) - \frac{1}{4}(V_R - U_R)^2,\;
\frac{1}{2}(V_L + U_L))$ satisfies $T_{Q_0}(\mathcal{P}) \subseteq \mathcal{P}$ and is a
$\frac{5}{8}$-contraction on $\mathcal{P}$ for every $Q_0 \in \mathcal{S}$, yet every
$Q_0 \in \mathcal{S}$ admits two distinct global roots $\Sigma_1 \ne \Sigma_2$ in
$\mathbb{R}^2$. -/
theorem lemma2_global_nonuniqueness_counterexample :
    let a : Fin 1 → ℝ := fun _ ↦ 1
    let S : Set (StatePair 1) := {Q₀ : StatePair 1 | |Q₀.1.2 0 - Q₀.1.1 0| < 1 / 8}
    let P : Set (WaveParam 1) := {σ : WaveParam 1 | |σ.1 0| < 1 / 4}
    let psiQ : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → WaveParam 1 :=
      fun QR QL ↦ (WithLp.toLp 2 ![((1 / 2 : ℝ) * (QR.2 0 - QR.1 0)) -
          ((1 / 2 : ℝ) * (QR.2 0 - QR.1 0)) ^ 2],
        WithLp.toLp 2 ![(1 / 2 : ℝ) * (QL.2 0 + QL.1 0)])
    let A : StatePair 1 → WaveParam 1 →ₗ[ℝ] WaveParam 1 := fun _ ↦ LinearMap.id
    IsOpen S ∧ S.Nonempty ∧ IsOpen P ∧ P.Nonempty ∧
    (∀ Q₀ ∈ S, Set.MapsTo (fixedPointStep a a psiQ A Q₀) P P ∧
      LipschitzOnWith (5 / 8 : NNReal) (fixedPointStep a a psiQ A Q₀) P) ∧
    (5 / 8 : NNReal) < 1 ∧
    (∀ Q₀ ∈ S, ∃ σ₁ σ₂ : WaveParam 1, σ₁ ≠ σ₂ ∧
      psiQ (laxStateMinus a Q₀.1 σ₁.1) (laxStatePlus a Q₀.2 σ₁.2) = 0 ∧
      psiQ (laxStateMinus a Q₀.1 σ₂.1) (laxStatePlus a Q₀.2 σ₂.2) = 0) := by
  dsimp only
  let a : Fin 1 → ℝ := fun _ ↦ 1
  let psiQ : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → WaveParam 1 :=
    fun QR QL ↦ (WithLp.toLp 2 ![((1 / 2 : ℝ) * (QR.2 0 - QR.1 0)) -
        ((1 / 2 : ℝ) * (QR.2 0 - QR.1 0)) ^ 2],
      WithLp.toLp 2 ![(1 / 2 : ℝ) * (QL.2 0 + QL.1 0)])
  let A : StatePair 1 → WaveParam 1 →ₗ[ℝ] WaveParam 1 := fun _ ↦ LinearMap.id
  have hstep1 : ∀ (Q₀ : StatePair 1) (σ : WaveParam 1),
      (fixedPointStep a a psiQ A Q₀ σ).1 0 =
        ((1 / 2 : ℝ) * (Q₀.1.2 0 - Q₀.1.1 0) + σ.1 0) ^ 2 -
          (1 / 2 : ℝ) * (Q₀.1.2 0 - Q₀.1.1 0) := by
    intro Q₀ σ; simp [fixedPointStep_def, a, psiQ, A, laxStateMinus_def, laxStatePlus_def]; ring
  have hstep2 : ∀ (Q₀ : StatePair 1) (σ : WaveParam 1),
      (fixedPointStep a a psiQ A Q₀ σ).2 0 = -((1 / 2 : ℝ) * (Q₀.2.2 0 + Q₀.2.1 0)) := by
    intro Q₀ σ; simp [fixedPointStep_def, a, psiQ, A, laxStateMinus_def, laxStatePlus_def]; ring
  refine ⟨?_, ⟨0, by norm_num⟩, ?_, ⟨0, by norm_num⟩, ?_, by norm_num, ?_⟩
  · exact isOpen_lt (continuous_abs.comp
      (((PiLp.continuous_apply 2 _ 0).comp (continuous_snd.comp continuous_fst)).sub
        ((PiLp.continuous_apply 2 _ 0).comp (continuous_fst.comp continuous_fst)))) continuous_const
  · exact isOpen_lt (continuous_abs.comp ((PiLp.continuous_apply 2 _ 0).comp continuous_fst))
      continuous_const
  · intro Q₀ hQ₀
    let d₁ : ℝ := (1 / 2 : ℝ) * (Q₀.1.2 0 - Q₀.1.1 0)
    have hd₁ : |d₁| < 1 / 16 := by
      have hq : |Q₀.1.2 0 - Q₀.1.1 0| < 1 / 8 := hQ₀
      dsimp only [d₁]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    refine ⟨?_, ?_⟩
    · intro σ hσ
      have hσ_abs : |σ.1 0| < 1 / 4 := hσ
      change |(fixedPointStep a a psiQ A Q₀ σ).1 0| < 1 / 4
      rw [hstep1]
      have hsum : |d₁ + σ.1 0| < 5 / 16 := by linarith [abs_add_le d₁ (σ.1 0)]
      have hsq : (d₁ + σ.1 0) ^ 2 < 25 / 256 := by
        have h1 : |d₁ + σ.1 0| ^ 2 < (5 / 16 : ℝ) ^ 2 := by nlinarith [abs_nonneg (d₁ + σ.1 0)]
        rw [sq_abs] at h1; linarith
      calc |(d₁ + σ.1 0) ^ 2 - d₁| ≤ |(d₁ + σ.1 0) ^ 2| + |d₁| := abs_sub _ _
        _ = (d₁ + σ.1 0) ^ 2 + |d₁| := by rw [abs_of_nonneg (sq_nonneg _)]
        _ < 1 / 4 := by linarith
    · intro σ₁ hσ₁ σ₂ hσ₂
      have hσ₁_abs : |σ₁.1 0| < 1 / 4 := hσ₁
      have hσ₂_abs : |σ₂.1 0| < 1 / 4 := hσ₂
      rw [edist_dist, edist_dist]
      have hfst : dist (fixedPointStep a a psiQ A Q₀ σ₁).1 (fixedPointStep a a psiQ A Q₀ σ₂).1 ≤
          (5 / 8 : ℝ) * dist σ₁.1 σ₂.1 := by
        rw [dist_lp1_eq, dist_lp1_eq, hstep1, hstep1]
        have hfac : ((d₁ + σ₁.1 0) ^ 2 - d₁) - ((d₁ + σ₂.1 0) ^ 2 - d₁) =
            (2 * d₁ + σ₁.1 0 + σ₂.1 0) * (σ₁.1 0 - σ₂.1 0) := by ring
        rw [hfac, abs_mul]
        have hcoef : |2 * d₁ + σ₁.1 0 + σ₂.1 0| ≤ 5 / 8 := by
          have h1 := abs_add_le (2 * d₁ + σ₁.1 0) (σ₂.1 0)
          have h2 := abs_add_le (2 * d₁) (σ₁.1 0)
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2; linarith
        exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
      have hdiff : dist (fixedPointStep a a psiQ A Q₀ σ₁) (fixedPointStep a a psiQ A Q₀ σ₂) ≤
          (5 / 8 : ℝ) * dist σ₁ σ₂ := by
        have hsnd : dist (fixedPointStep a a psiQ A Q₀ σ₁).2
            (fixedPointStep a a psiQ A Q₀ σ₂).2 = 0 := by
          rw [dist_lp1_eq, hstep2, hstep2, sub_self, abs_zero]
        rw [Prod.dist_eq, Prod.dist_eq, hsnd, max_eq_left dist_nonneg]
        exact le_trans hfst (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      calc ENNReal.ofReal (dist _ _) ≤ ENNReal.ofReal ((5 / 8 : ℝ) * dist σ₁ σ₂) :=
            ENNReal.ofReal_le_ofReal hdiff
        _ = ↑(5 / 8 : NNReal) * ENNReal.ofReal (dist σ₁ σ₂) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  · intro Q₀ _
    let d₁ : ℝ := (1 / 2 : ℝ) * (Q₀.1.2 0 - Q₀.1.1 0)
    let d₂ : ℝ := (1 / 2 : ℝ) * (Q₀.2.2 0 + Q₀.2.1 0)
    let σ₁ : WaveParam 1 := (WithLp.toLp 2 ![-d₁], WithLp.toLp 2 ![-d₂])
    let σ₂ : WaveParam 1 := (WithLp.toLp 2 ![1 - d₁], WithLp.toLp 2 ![-d₂])
    refine ⟨σ₁, σ₂, fun heq ↦ ?_, ?_, ?_⟩
    · have h0 := congrFun (congrArg WithLp.ofLp (congrArg Prod.fst heq)) 0
      simp [σ₁, σ₂] at h0; linarith
    · ext1 <;> ext j <;> fin_cases j <;>
        simp [σ₁, d₁, d₂, laxStateMinus_def, laxStatePlus_def] <;> ring
    · ext1 <;> ext j <;> fin_cases j <;>
        simp [σ₂, d₁, d₂, laxStateMinus_def, laxStatePlus_def] <;> ring

/-- Smooth $C^1$ bump step $\theta(y)$ transitioning from $-1$ on $(-\infty, -1]$ to
$1$ on $[1, \infty)$ with $\theta(y) = (3y - y^3)/2$ on $(-1, 1)$. -/
private noncomputable def nonconvexBumpTheta (y : ℝ) : ℝ :=
  if y ≤ -1 then -1 else if 1 ≤ y then 1 else (3 * y - y ^ 3) / 2

private noncomputable def nonconvexBumpThetaDeriv (y : ℝ) : ℝ :=
  max 0 ((3 - 3 * y ^ 2) / 2)

/-- Smooth $C^1$ transition $\varphi(x) = (2 - x)^2 / 40$ for $x \le 2$ and $0$ for $x \ge 2$. -/
private noncomputable def nonconvexPhi (x : ℝ) : ℝ :=
  if 2 ≤ x then 0 else (2 - x) ^ 2 / 40

private noncomputable def nonconvexPhiDeriv (x : ℝ) : ℝ :=
  min 0 (-(2 - x) / 20)

private theorem hasDerivAt_nonconvexBumpTheta (y : ℝ) :
    HasDerivAt nonconvexBumpTheta (nonconvexBumpThetaDeriv y) y := by
  have hpoly : ∀ t : ℝ,
      HasDerivAt (fun z : ℝ ↦ (3 * z - z ^ 3) / 2) ((3 - 3 * t ^ 2) / 2) t := fun t ↦ by
    have h1 := ((hasDerivAt_id t).const_mul (3 : ℝ)).sub ((hasDerivAt_id t).pow 3)
    have h2 : HasDerivAt (fun z : ℝ ↦ (3 * z - z ^ 3) / 2)
        (((3 : ℝ) * 1 - (3 : ℝ) * t ^ 2) / 2) t := by
      simpa using h1.div_const (2 : ℝ)
    convert h2 using 1
    ring
  rcases lt_trichotomy y (-1) with hy_lt | rfl | hy_gt
  · have hev : nonconvexBumpTheta =ᶠ[𝓝 y] fun _ ↦ (-1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hy_lt] with z hz
      simp [nonconvexBumpTheta, hz.le]
    have hd : nonconvexBumpThetaDeriv y = 0 := by
      rw [nonconvexBumpThetaDeriv, max_eq_left]; nlinarith
    rw [hd]
    exact (hasDerivAt_const y (-1 : ℝ)).congr_of_eventuallyEq hev
  · have hval_neg1 : nonconvexBumpTheta (-1) = -1 := by
      simp [nonconvexBumpTheta]
    have hleft : HasDerivWithinAt nonconvexBumpTheta 0 (Set.Iic (-1)) (-1) := by
      have heq : Set.EqOn nonconvexBumpTheta (fun _ ↦ (-1 : ℝ)) (Set.Iic (-1)) :=
        fun z hz ↦ by simp [nonconvexBumpTheta, show z ≤ -1 from hz]
      exact (hasDerivAt_const (-1 : ℝ) (-1 : ℝ)).hasDerivWithinAt.congr heq hval_neg1
    have hright : HasDerivWithinAt nonconvexBumpTheta 0 (Set.Ici (-1)) (-1) := by
      have hev : (fun z : ℝ ↦ if 1 ≤ z then (1 : ℝ) else (3 * z - z ^ 3) / 2) =ᶠ[𝓝 (-1)]
          fun z ↦ (3 * z - z ^ 3) / 2 := by
        filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1)] with z hz
        simp [not_le.mpr hz]
      have hp : HasDerivAt (fun z : ℝ ↦ (3 * z - z ^ 3) / 2) 0 (-1) := by
        convert hpoly (-1) using 1; norm_num
      have hg := hp.congr_of_eventuallyEq hev
      have heq : Set.EqOn nonconvexBumpTheta
          (fun z : ℝ ↦ if 1 ≤ z then (1 : ℝ) else (3 * z - z ^ 3) / 2) (Set.Ici (-1)) := by
        intro z hz
        rcases eq_or_lt_of_le (show (-1 : ℝ) ≤ z from hz) with rfl | hgt
        · simp [nonconvexBumpTheta]; norm_num
        · simp [nonconvexBumpTheta, not_le.mpr hgt]
      exact hg.hasDerivWithinAt.congr heq (by rw [hval_neg1]; norm_num)
    have hd : nonconvexBumpThetaDeriv (-1) = 0 := by
      norm_num [nonconvexBumpThetaDeriv]
    rw [hd]
    simpa [Set.Iic_union_Ici] using hleft.union hright
  · rcases lt_trichotomy y 1 with hy_lt1 | rfl | hy_gt1
    · have hev : nonconvexBumpTheta =ᶠ[𝓝 y] fun z ↦ (3 * z - z ^ 3) / 2 := by
        filter_upwards [Ioo_mem_nhds hy_gt hy_lt1] with z hz
        simp [nonconvexBumpTheta, not_le.mpr hz.1, not_le.mpr hz.2]
      have hd : nonconvexBumpThetaDeriv y = (3 - 3 * y ^ 2) / 2 := by
        rw [nonconvexBumpThetaDeriv, max_eq_right]; nlinarith
      rw [hd]
      exact (hpoly y).congr_of_eventuallyEq hev
    · have hval_1 : nonconvexBumpTheta 1 = 1 := by
        norm_num [nonconvexBumpTheta]
      have hleft : HasDerivWithinAt nonconvexBumpTheta 0 (Set.Iic 1) 1 := by
        have hev : (fun z : ℝ ↦ if z ≤ -1 then (-1 : ℝ) else (3 * z - z ^ 3) / 2) =ᶠ[𝓝 1]
            fun z ↦ (3 * z - z ^ 3) / 2 := by
          filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)] with z hz
          simp [not_le.mpr hz]
        have hp : HasDerivAt (fun z : ℝ ↦ (3 * z - z ^ 3) / 2) 0 1 := by
          convert hpoly 1 using 1; norm_num
        have hg := hp.congr_of_eventuallyEq hev
        have heq : Set.EqOn nonconvexBumpTheta
            (fun z : ℝ ↦ if z ≤ -1 then (-1 : ℝ) else (3 * z - z ^ 3) / 2) (Set.Iic 1) := by
          intro z hz
          rcases eq_or_lt_of_le (show z ≤ 1 from hz) with rfl | hlt
          · norm_num [nonconvexBumpTheta]
          · simp [nonconvexBumpTheta, not_le.mpr hlt]
        exact hg.hasDerivWithinAt.congr heq (by rw [hval_1]; norm_num)
      have hright : HasDerivWithinAt nonconvexBumpTheta 0 (Set.Ici 1) 1 := by
        have heq : Set.EqOn nonconvexBumpTheta (fun _ ↦ (1 : ℝ)) (Set.Ici 1) := by
          intro z hz
          have hnz : ¬ z ≤ -1 := by linarith [show (1 : ℝ) ≤ z from hz]
          simp [nonconvexBumpTheta, hnz, show (1 : ℝ) ≤ z from hz]
        exact (hasDerivAt_const (1 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr heq hval_1
      have hd : nonconvexBumpThetaDeriv 1 = 0 := by norm_num [nonconvexBumpThetaDeriv]
      rw [hd]
      simpa [Set.Iic_union_Ici] using hleft.union hright
    · have hev : nonconvexBumpTheta =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hy_gt1] with z hz
        have hnz : ¬ z ≤ -1 := by linarith [show (1 : ℝ) < z from hz]
        simp [nonconvexBumpTheta, hnz, hz.le]
      have hd : nonconvexBumpThetaDeriv y = 0 := by
        rw [nonconvexBumpThetaDeriv, max_eq_left]; nlinarith
      rw [hd]
      exact (hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq hev

private theorem continuous_toSpanSingleton_comp {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun x : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (f x)) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ, hfx⟩ := Metric.continuous_iff.mp hf x ε hε
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖ContinuousLinearMap.toSpanSingleton ℝ (f y) -
      ContinuousLinearMap.toSpanSingleton ℝ (f x)‖ ≤ dist (f y) (f x) := by
    refine ContinuousLinearMap.opNorm_le_bound _ dist_nonneg fun z ↦ ?_
    have hz : ‖(ContinuousLinearMap.toSpanSingleton ℝ (f y) -
        ContinuousLinearMap.toSpanSingleton ℝ (f x)) z‖ = dist (f y) (f x) * |z| := by
      simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.dist_eq, ← mul_sub,
        mul_comm]
    rw [hz]
    rfl
  exact hle.trans_lt (hfx y hy)

private theorem contDiff_nonconvexBumpTheta : ContDiff ℝ 1 nonconvexBumpTheta := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y ↦ (hasDerivAt_nonconvexBumpTheta y).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ nonconvexBumpTheta =
      fun y ↦ ContinuousLinearMap.toSpanSingleton ℝ (nonconvexBumpThetaDeriv y) :=
    funext fun y ↦ (hasDerivAt_nonconvexBumpTheta y).hasFDerivAt.fderiv
  rw [hfderiv]
  exact continuous_toSpanSingleton_comp (by unfold nonconvexBumpThetaDeriv; fun_prop)

private theorem hasDerivAt_nonconvexPhi (x : ℝ) :
    HasDerivAt nonconvexPhi (nonconvexPhiDeriv x) x := by
  have hpoly : ∀ t : ℝ, HasDerivAt (fun z : ℝ ↦ (2 - z) ^ 2 / 40) (-(2 - t) / 20) t := fun t ↦ by
    have h1 := ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).pow 2
    have h2 : HasDerivAt (fun z : ℝ ↦ (2 - z) ^ 2 / 40)
        ((2 * (2 - t) ^ 1 * (0 - 1)) / 40) t := h1.div_const 40
    convert h2 using 1
    ring
  rcases lt_trichotomy x 2 with hx_lt | rfl | hx_gt
  · have hev : nonconvexPhi =ᶠ[𝓝 x] fun z ↦ (2 - z) ^ 2 / 40 := by
      filter_upwards [Iio_mem_nhds hx_lt] with z hz
      simp [nonconvexPhi, not_le.mpr hz]
    have hd : nonconvexPhiDeriv x = -(2 - x) / 20 := by
      rw [nonconvexPhiDeriv, min_eq_right]; linarith
    rw [hd]
    exact (hpoly x).congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt nonconvexPhi 0 (Set.Iic 2) 2 := by
      have heq : Set.EqOn nonconvexPhi (fun z ↦ (2 - z) ^ 2 / 40) (Set.Iic 2) := by
        intro z hz
        rcases eq_or_lt_of_le (show z ≤ 2 from hz) with rfl | hlt
        · simp [nonconvexPhi]
        · simp [nonconvexPhi, not_le.mpr hlt]
      have hp : HasDerivAt (fun z : ℝ ↦ (2 - z) ^ 2 / 40) 0 2 := by
        convert hpoly 2 using 1; norm_num
      exact hp.hasDerivWithinAt.congr heq (by simp [nonconvexPhi])
    have hright : HasDerivWithinAt nonconvexPhi 0 (Set.Ici 2) 2 := by
      have heq : Set.EqOn nonconvexPhi (fun _ ↦ (0 : ℝ)) (Set.Ici 2) :=
        fun z hz ↦ by simp [nonconvexPhi, show (2 : ℝ) ≤ z from hz]
      exact (hasDerivAt_const (2 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr heq
        (by simp [nonconvexPhi])
    have hd : nonconvexPhiDeriv 2 = 0 := by norm_num [nonconvexPhiDeriv]
    rw [hd]
    simpa [Set.Iic_union_Ici] using hleft.union hright
  · have hev : nonconvexPhi =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx_gt] with z hz
      simp [nonconvexPhi, hz.le]
    have hd : nonconvexPhiDeriv x = 0 := by
      rw [nonconvexPhiDeriv, min_eq_left]; linarith
    rw [hd]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

private theorem contDiff_nonconvexPhi : ContDiff ℝ 1 nonconvexPhi := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasDerivAt_nonconvexPhi x).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ nonconvexPhi =
      fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (nonconvexPhiDeriv x) :=
    funext fun x ↦ (hasDerivAt_nonconvexPhi x).hasFDerivAt.fderiv
  rw [hfderiv]
  exact continuous_toSpanSingleton_comp (by unfold nonconvexPhiDeriv; fun_prop)

private theorem opNorm_rank1_le {d : ℝ} (hd : |d| ≤ 17 / 20)
    (pr0 : WaveParam 1 →L[ℝ] ℝ) (hpr0 : ∀ τ, pr0 τ = τ.1 0)
    (toE : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))
    (htoE : ∀ t, toE t = WithLp.toLp 2 ![t]) :
    ‖(0 : WaveParam 1 →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod
      ((toE.comp (ContinuousLinearMap.toSpanSingleton ℝ d)).comp pr0)‖ ≤ (17 / 20 : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun τ ↦ ?_
  have hτ1 : |τ.1 0| ≤ ‖τ‖ := by
    calc |τ.1 0| = ‖τ.1‖ := by rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
      _ ≤ ‖τ‖ := norm_fst_le τ
  have hL : ‖((0 : WaveParam 1 →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod
      ((toE.comp (ContinuousLinearMap.toSpanSingleton ℝ d)).comp pr0)) τ‖ = |d| * |τ.1 0| := by
    rw [Prod.norm_def]
    simp only [ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, norm_zero, Fin.isValue, hpr0, htoE,
      EuclideanSpace.norm_eq, Fin.sum_univ_one, Matrix.cons_val_zero, Real.norm_eq_abs,
      Real.sqrt_sq_eq_abs, abs_mul, abs_abs, mul_comm, max_eq_right (mul_nonneg (abs_nonneg d)
        (abs_nonneg (τ.1 0)))]
  rw [hL]
  exact (mul_le_mul hd hτ1 (abs_nonneg _) (by norm_num)).trans (by linarith)

/-- **Counterexample to derivative-norm Lipschitz bound without convexity (`\label{rmk:matrixnorm}`,
`\eqref{eq:fpderivativebound}`)**:
On the connected, nonempty, non-convex open domain
$\mathcal{P} = \{(\sigma_1, \sigma_2) \in \mathbb{R}^2 \mid -15 < \sigma_1 \text{ and }
(|\sigma_2| > 1 \text{ or } \sigma_1 > 2)\}$ with globally $C^1$ coupling $\Psi_Q$, $a = 1$,
$Q_0 = 0$, and $A(Q_0) = I$, the fixed-point map $T_0$ maps $\mathcal{P}$ into $\mathcal{P}$
and satisfies $\|I - A(0) D_\Sigma \tilde{\Psi}_Q(\Sigma; 0)\| \le \frac{17}{20} < 1$ at every
$\Sigma \in \mathcal{P}$, yet $T_0$ is not $K$-Lipschitz on $\mathcal{P}$ for any $K < 1$
(across the slit at $\sigma_1 = -12, \sigma_2 = \pm 2$, $\mathrm{dist} = 4$ while
$\mathrm{dist}(T_0(\Sigma_1), T_0(\Sigma_2)) = 9.8$). -/
theorem remark1_nonconvex_counterexample :
    let a : Fin 1 → ℝ := fun _ ↦ 1
    let Q₀ : StatePair 1 := 0
    let P : Set (WaveParam 1) :=
      {σ : WaveParam 1 | -15 < σ.1 0 ∧ (1 < |σ.2 0| ∨ 2 < σ.1 0)}
    let psiQ : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → WaveParam 1 :=
      fun QR QL ↦
        let u := (QR.2 0 - QR.1 0) / 2
        let v := (QL.2 0 + QL.1 0) / 2
        let theta : ℝ := if v ≤ -1 then -1 else if 1 ≤ v then 1 else (3 * v - v ^ 3) / 2
        let phi : ℝ := if 2 ≤ u then 0 else (2 - u) ^ 2 / 40
        (WithLp.toLp 2 ![u - 4],
          WithLp.toLp 2 ![v - theta * phi])
    let A : StatePair 1 → WaveParam 1 →ₗ[ℝ] WaveParam 1 := fun _ ↦ LinearMap.id
    IsOpen P ∧ P.Nonempty ∧ IsPreconnected P ∧ ¬ Convex ℝ P ∧
    ContDiff ℝ 1 (fun p : StatePair 1 ↦ psiQ p.1 p.2) ∧
    Set.MapsTo (fixedPointStep a a psiQ A Q₀) P P ∧
    (∀ σ ∈ P, DifferentiableAt ℝ
      (fun σ' ↦ psiQ (laxStateMinus a Q₀.1 σ'.1) (laxStatePlus a Q₀.2 σ'.2)) σ) ∧
    (∀ σ ∈ P, ‖ContinuousLinearMap.id ℝ (WaveParam 1) -
      (A Q₀).toContinuousLinearMap.comp
        (fderiv ℝ
          (fun σ' ↦ psiQ (laxStateMinus a Q₀.1 σ'.1) (laxStatePlus a Q₀.2 σ'.2)) σ)‖ ≤
        (17 / 20 : ℝ)) ∧
    (17 / 20 : NNReal) < 1 ∧
    ¬ ∃ K : NNReal, K < 1 ∧ LipschitzOnWith K (fixedPointStep a a psiQ A Q₀) P := by
  dsimp only
  let a : Fin 1 → ℝ := fun _ ↦ 1
  let Q₀ : StatePair 1 := 0
  let P : Set (WaveParam 1) :=
    {σ : WaveParam 1 | -15 < σ.1 0 ∧ (1 < |σ.2 0| ∨ 2 < σ.1 0)}
  let psiQ : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → WaveParam 1 :=
    fun QR QL ↦
      let u := (QR.2 0 - QR.1 0) / 2
      let v := (QL.2 0 + QL.1 0) / 2
      (WithLp.toLp 2 ![u - 4],
        WithLp.toLp 2 ![v - nonconvexBumpTheta v * nonconvexPhi u])
  let A : StatePair 1 → WaveParam 1 →ₗ[ℝ] WaveParam 1 := fun _ ↦ LinearMap.id
  have hstep_eq : ∀ σ : WaveParam 1,
      fixedPointStep a a psiQ A Q₀ σ =
        (WithLp.toLp 2 ![4],
         WithLp.toLp 2 ![nonconvexBumpTheta (σ.2 0) * nonconvexPhi (σ.1 0)]) := by
    intro σ
    ext1 <;> ext j <;> fin_cases j <;>
      simp [fixedPointStep_def, a, psiQ, A, Q₀, laxStateMinus_def, laxStatePlus_def]
  have h1 := contDiff_sp1 (contDiff_fst.comp contDiff_fst)
  have h2 := contDiff_sp1 (contDiff_snd.comp contDiff_fst)
  have h3 := contDiff_sp1 (contDiff_fst.comp contDiff_snd)
  have h4 := contDiff_sp1 (contDiff_snd.comp contDiff_snd)
  have hpsi_cd : ContDiff ℝ 1 (fun p : StatePair 1 ↦ psiQ p.1 p.2) := by
    let uFn : StatePair 1 → ℝ := fun p ↦ (p.1.2 0 - p.1.1 0) / 2
    let vFn : StatePair 1 → ℝ := fun p ↦ (p.2.2 0 + p.2.1 0) / 2
    have hu_cd : ContDiff ℝ 1 uFn := (h2.sub h1).div_const 2
    have hv_cd : ContDiff ℝ 1 vFn := (h4.add h3).div_const 2
    have hcomp1 : ContDiff ℝ 1 (fun p : StatePair 1 ↦ WithLp.toLp 2 ![uFn p - 4]) :=
      contDiff_toLp2 (fun i ↦ by fin_cases i; exact hu_cd.sub contDiff_const)
    have hcomp2 : ContDiff ℝ 1 (fun p : StatePair 1 ↦
        WithLp.toLp 2 ![vFn p - nonconvexBumpTheta (vFn p) * nonconvexPhi (uFn p)]) :=
      contDiff_toLp2 (fun i ↦ by
        fin_cases i
        exact hv_cd.sub ((contDiff_nonconvexBumpTheta.comp hv_cd).mul
          (contDiff_nonconvexPhi.comp hu_cd)))
    exact hcomp1.prodMk hcomp2
  have hP_open : IsOpen P := by
    have hcx : Continuous (fun σ : WaveParam 1 ↦ σ.1 0) :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_fst
    have hcy : Continuous (fun σ : WaveParam 1 ↦ σ.2 0) :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_snd
    exact (isOpen_lt continuous_const hcx).inter
      ((isOpen_lt continuous_const (continuous_abs.comp hcy)).union
        (isOpen_lt continuous_const hcx))
  let base : WaveParam 1 := (WithLp.toLp 2 ![4], WithLp.toLp 2 ![0])
  have hbase_mem : base ∈ P := by simp [P, base]; norm_num
  have hP_pre : IsPreconnected P := by
    refine IsConnected.isPreconnected (IsPathConnected.isConnected ⟨base, hbase_mem, fun σ hσ ↦ ?_⟩)
    rcases hσ with ⟨hx, hy | hx2⟩
    · let mid : WaveParam 1 := (WithLp.toLp 2 ![4], σ.2)
      have hseg1 : JoinedIn P mid σ := by
        refine ⟨(Path.segment mid σ).cast (by rfl) (by rfl), fun t ↦ ?_⟩
        simp only [Path.cast_coe, Path.segment_apply, AffineMap.lineMap_apply_module, P,
          Set.mem_ofPred_eq, mid]
        have hmx : (1 - (t : ℝ)) * 4 + (t : ℝ) * σ.1 0 ∈ Set.Ioi (-15 : ℝ) :=
          (convex_Ioi (-15 : ℝ)) (by norm_num : (4 : ℝ) ∈ Set.Ioi (-15)) hx
            (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
        have hfst : ((1 - (t : ℝ)) • ((WithLp.toLp 2 ![4] : EuclideanSpace ℝ (Fin 1)), σ.2) +
            (t : ℝ) • σ).1 0 = (1 - (t : ℝ)) * 4 + (t : ℝ) * σ.1 0 := by simp
        have hsnd : ((1 - (t : ℝ)) • ((WithLp.toLp 2 ![4] : EuclideanSpace ℝ (Fin 1)), σ.2) +
            (t : ℝ) • σ).2 0 = σ.2 0 := by simp; ring
        rw [hfst, hsnd]
        exact ⟨hmx, Or.inl hy⟩
      have hseg2 : JoinedIn P base mid := by
        refine ⟨(Path.segment base mid).cast (by rfl) (by rfl), fun t ↦ ?_⟩
        simp only [Path.cast_coe, Path.segment_apply, AffineMap.lineMap_apply_module, P,
          Set.mem_ofPred_eq, mid, base]
        have hfst : ((1 - (t : ℝ)) •
            ((WithLp.toLp 2 ![4] : EuclideanSpace ℝ (Fin 1)),
             (WithLp.toLp 2 ![0] : EuclideanSpace ℝ (Fin 1))) +
            (t : ℝ) • ((WithLp.toLp 2 ![4] : EuclideanSpace ℝ (Fin 1)), σ.2)).1 0 = 4 := by
          simp; ring
        rw [hfst]; norm_num
      exact hseg2.trans hseg1
    · refine ⟨(Path.segment base σ).cast (by rfl) (by rfl), fun t ↦ ?_⟩
      simp only [Path.cast_coe, Path.segment_apply, AffineMap.lineMap_apply_module, P,
        Set.mem_ofPred_eq, base]
      have hx2' : (1 - (t : ℝ)) * 4 + (t : ℝ) * σ.1 0 ∈ Set.Ioi (2 : ℝ) :=
        (convex_Ioi (2 : ℝ)) (by norm_num : (4 : ℝ) ∈ Set.Ioi 2) hx2
          (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
      have hfst : ((1 - (t : ℝ)) •
          ((WithLp.toLp 2 ![4] : EuclideanSpace ℝ (Fin 1)),
           (WithLp.toLp 2 ![0] : EuclideanSpace ℝ (Fin 1))) +
          (t : ℝ) • σ).1 0 = (1 - (t : ℝ)) * 4 + (t : ℝ) * σ.1 0 := by simp
      rw [hfst]
      exact ⟨by linarith [show (2 : ℝ) < (1 - (t : ℝ)) * 4 + (t : ℝ) * σ.1 0 from hx2'],
        Or.inr hx2'⟩
  have hσ1_mem : ((WithLp.toLp 2 ![-12], WithLp.toLp 2 ![2]) : WaveParam 1) ∈ P := by
    simp [P]; norm_num
  have hσ2_mem : ((WithLp.toLp 2 ![-12], WithLp.toLp 2 ![-2]) : WaveParam 1) ∈ P := by
    simp [P]; norm_num
  have hP_not_conv : ¬ Convex ℝ P := by
    intro hconv
    have hmid : (1 / 2 : ℝ) • ((WithLp.toLp 2 ![-12], WithLp.toLp 2 ![2]) : WaveParam 1) +
        (1 / 2 : ℝ) • ((WithLp.toLp 2 ![-12], WithLp.toLp 2 ![-2]) : WaveParam 1) ∈ P :=
      hconv hσ1_mem hσ2_mem (by norm_num) (by norm_num) (by norm_num)
    simp only [P, Set.mem_ofPred_eq] at hmid
    norm_num at hmid
  have hmaps : Set.MapsTo (fixedPointStep a a psiQ A Q₀) P P := fun σ _ ↦ by
    rw [hstep_eq]; simp only [P, Set.mem_ofPred_eq]; norm_num
  have hdiffP : ∀ σ ∈ P, DifferentiableAt ℝ
      (fun σ' ↦ psiQ (laxStateMinus a Q₀.1 σ'.1) (laxStatePlus a Q₀.2 σ'.2)) σ := by
    intro σ _
    let Φ : WaveParam 1 → StatePair 1 :=
      fun σ' ↦ (laxStateMinus a Q₀.1 σ'.1, laxStatePlus a Q₀.2 σ'.2)
    have hΦ_diff : DifferentiableAt ℝ Φ σ := by
      have hcd : ContDiff ℝ 1 (fun p : StatePair 1 × WaveParam 1 ↦ laxStatePair a a p.1 p.2) :=
        contDiff_laxStatePair a a
      exact (hcd.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero σ
    exact (hpsi_cd.differentiable one_ne_zero (Φ σ)).comp σ hΦ_diff
  let pr0 : WaveParam 1 →L[ℝ] ℝ :=
    { toFun := fun τ ↦ τ.1 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := (PiLp.continuous_apply 2 _ 0).comp continuous_fst }
  let toE : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun t ↦ WithLp.toLp 2 ![t],
      map_add' := fun _ _ ↦ by ext i; fin_cases i; rfl,
      map_smul' := fun _ _ ↦ by ext i; fin_cases i; rfl,
      cont := by fun_prop }
  have hbound : ∀ σ ∈ P, ‖ContinuousLinearMap.id ℝ (WaveParam 1) -
      (A Q₀).toContinuousLinearMap.comp
        (fderiv ℝ
          (fun σ' ↦ psiQ (laxStateMinus a Q₀.1 σ'.1) (laxStatePlus a Q₀.2 σ'.2)) σ)‖ ≤
        (17 / 20 : ℝ) := by
    intro σ hσ
    rw [← fderiv_fixedPointStep a a psiQ A Q₀ (hdiffP σ hσ)]
    rcases hσ with ⟨hx, hy | hx2⟩
    · let dPhi : ℝ := nonconvexPhiDeriv (σ.1 0)
      have hderiv_bd : |dPhi| ≤ 17 / 20 := by
        dsimp only [dPhi]
        by_cases h2 : σ.1 0 ≤ 2
        · simp only [nonconvexPhiDeriv, min_eq_right (by linarith : -(2 - σ.1 0) / 20 ≤ 0),
            abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
          rw [abs_of_nonneg (by linarith)]; linarith
        · have hmin : min 0 (-(2 - σ.1 0) / 20) = 0 := min_eq_left (by linarith)
          simp only [nonconvexPhiDeriv, hmin, abs_zero]; norm_num
      have h1st : HasFDerivAt (fun _ : WaveParam 1 ↦
          (WithLp.toLp 2 ![4] : EuclideanSpace ℝ (Fin 1)))
          (0 : WaveParam 1 →L[ℝ] EuclideanSpace ℝ (Fin 1)) σ := hasFDerivAt_const _ _
      by_cases hy1 : 1 < σ.2 0
      · have hev : fixedPointStep a a psiQ A Q₀ =ᶠ[𝓝 σ] fun τ ↦
            (WithLp.toLp 2 ![4], WithLp.toLp 2 ![nonconvexPhi (τ.1 0)]) := by
          filter_upwards [(isOpen_lt continuous_const
            ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)).mem_nhds hy1] with τ hτ
          have hτ' : (1 : ℝ) < τ.2 0 := hτ
          have hn : ¬ τ.2 0 ≤ -1 := by linarith
          have h1 : (1 : ℝ) ≤ τ.2 0 := hτ'.le
          have hth : nonconvexBumpTheta (τ.2 0) = 1 := by
            rw [nonconvexBumpTheta, ite_eq_right_iff.mpr (fun h ↦ absurd h hn),
              ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
          rw [hstep_eq, hth, one_mul]
        have h2nd : HasFDerivAt (fun τ : WaveParam 1 ↦ WithLp.toLp 2 ![nonconvexPhi (τ.1 0)])
            ((toE.comp (ContinuousLinearMap.toSpanSingleton ℝ dPhi)).comp pr0) σ := by
          have hc := toE.hasFDerivAt.comp σ (HasFDerivAt.comp (g := nonconvexPhi)
            (f := fun τ : WaveParam 1 ↦ τ.1 0) σ
            (hasDerivAt_nonconvexPhi (σ.1 0)).hasFDerivAt pr0.hasFDerivAt)
          exact ContinuousLinearMap.comp_assoc toE
            (ContinuousLinearMap.toSpanSingleton ℝ dPhi) pr0 ▸ hc
        rw [((h1st.prodMk h2nd).congr_of_eventuallyEq hev).fderiv]
        exact opNorm_rank1_le hderiv_bd pr0 (fun _ ↦ rfl) toE (fun _ ↦ rfl)
      · have hy_neg : σ.2 0 < -1 := by
          rcases abs_cases (σ.2 0) with ⟨h0, _⟩ | ⟨h0, _⟩ <;> linarith
        have hev : fixedPointStep a a psiQ A Q₀ =ᶠ[𝓝 σ] fun τ ↦
            (WithLp.toLp 2 ![4], WithLp.toLp 2 ![-nonconvexPhi (τ.1 0)]) := by
          filter_upwards [(isOpen_lt ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)
            continuous_const).mem_nhds hy_neg] with τ hτ
          have hτ' : τ.2 0 < -1 := hτ
          have hth : nonconvexBumpTheta (τ.2 0) = -1 :=
            ite_eq_left_iff.mpr (fun h ↦ absurd hτ'.le h)
          rw [hstep_eq, hth, neg_one_mul]
        have h2nd : HasFDerivAt (fun τ : WaveParam 1 ↦ WithLp.toLp 2 ![-nonconvexPhi (τ.1 0)])
            ((toE.comp (ContinuousLinearMap.toSpanSingleton ℝ (-dPhi))).comp pr0) σ := by
          have hc := toE.hasFDerivAt.comp σ (HasFDerivAt.comp (g := fun y : ℝ ↦ -nonconvexPhi y)
            (f := fun τ : WaveParam 1 ↦ τ.1 0) σ
            (hasDerivAt_nonconvexPhi (σ.1 0)).neg.hasFDerivAt pr0.hasFDerivAt)
          exact ContinuousLinearMap.comp_assoc toE
            (ContinuousLinearMap.toSpanSingleton ℝ (-dPhi)) pr0 ▸ hc
        rw [((h1st.prodMk h2nd).congr_of_eventuallyEq hev).fderiv]
        exact opNorm_rank1_le (by simpa [abs_neg] using hderiv_bd)
          pr0 (fun _ ↦ rfl) toE (fun _ ↦ rfl)
    · have hev : fixedPointStep a a psiQ A Q₀ =ᶠ[𝓝 σ] fun _ ↦ base := by
        filter_upwards [(isOpen_lt continuous_const
          ((PiLp.continuous_apply 2 _ 0).comp continuous_fst)).mem_nhds hx2] with τ hτ
        rw [hstep_eq]
        have hphi0 : nonconvexPhi (τ.1 0) = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hτ.le h
        simp [hphi0, base]
      rw [((hasFDerivAt_const base σ).congr_of_eventuallyEq hev).fderiv, norm_zero]
      norm_num
  have hnot_lip : ¬ ∃ K : NNReal, K < 1 ∧ LipschitzOnWith K (fixedPointStep a a psiQ A Q₀) P := by
    rintro ⟨K, hK, hlip⟩
    let σ₁ : WaveParam 1 := (WithLp.toLp 2 ![-12], WithLp.toLp 2 ![2])
    let σ₂ : WaveParam 1 := (WithLp.toLp 2 ![-12], WithLp.toLp 2 ![-2])
    have hdist : edist (fixedPointStep a a psiQ A Q₀ σ₁) (fixedPointStep a a psiQ A Q₀ σ₂) ≤
        (K : ENNReal) * edist σ₁ σ₂ := hlip hσ1_mem hσ2_mem
    have hd_dom : edist σ₁ σ₂ = ENNReal.ofReal 4 := by
      rw [edist_dist, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_lp1_eq]
      norm_num [σ₁, σ₂]
    have hd_img : edist (fixedPointStep a a psiQ A Q₀ σ₁) (fixedPointStep a a psiQ A Q₀ σ₂) =
        ENNReal.ofReal (49 / 5) := by
      rw [hstep_eq, hstep_eq, edist_dist, Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
        dist_lp1_eq]
      have hval1 : nonconvexBumpTheta (σ₁.2 0) * nonconvexPhi (σ₁.1 0) = 49 / 10 := by
        simp [σ₁, nonconvexBumpTheta, nonconvexPhi]; norm_num
      have hval2 : nonconvexBumpTheta (σ₂.2 0) * nonconvexPhi (σ₂.1 0) = -(49 / 10) := by
        simp [σ₂, nonconvexBumpTheta, nonconvexPhi]; norm_num
      simp only [Matrix.cons_val_fin_one, hval1, hval2]
      norm_num
    rw [hd_dom, hd_img, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)] at hdist
    have hreal : (49 / 5 : ℝ) ≤ (K : ℝ) * 4 :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg K) (by norm_num))).mp hdist
    have hK1 : (K : ℝ) < 1 := hK
    linarith
  exact ⟨hP_open, ⟨base, hbase_mem⟩, hP_pre, hP_not_conv, hpsi_cd, hmaps, hdiffP, hbound,
    by norm_num, hnot_lip⟩

end ContractionWellPosedness

/-! ### 4. Discrete Zero-Relaxation Limit (Section 3.4) -/

section DiscreteRelaxationLimit

variable {n l : ℕ}

/-- **Discrete zero-relaxation limit**:
If the wave-strength map $\Xi$ is differentiable at $Q_0^0$ and the trace data satisfies
$Q_0(\varepsilon) = Q_0^0 + \mathcal{O}(\varepsilon)$ as $\varepsilon \to 0^+$, then
$\Xi(Q_0(\varepsilon)) = \Xi(Q_0^0) + \mathcal{O}(\varepsilon)$ and the parametrized Riemann
solver satisfies $\mathcal{RS}(Q_0(\varepsilon)) = \mathcal{RS}(Q_0^0) + \mathcal{O}(\varepsilon)$.
-/
theorem riemannSolver_isBigO_of_differentiableAt (a₁ a₂ : Fin n → ℝ)
    {Ξ : StatePair n → WaveParam n} {Q₀ : ℝ → StatePair n} {q₀ : StatePair n}
    (hΞ : DifferentiableAt ℝ Ξ q₀)
    (hexp : (fun eps ↦ Q₀ eps - q₀) =O[𝓝[>] (0 : ℝ)] id) :
    (fun eps ↦ Ξ (Q₀ eps) - Ξ q₀) =O[𝓝[>] (0 : ℝ)] id ∧
    (fun eps ↦ laxStatePair a₁ a₂ (Q₀ eps) (Ξ (Q₀ eps)) - laxStatePair a₁ a₂ q₀ (Ξ q₀))
      =O[𝓝[>] (0 : ℝ)] id := by
  have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hQ₀_tendsto : Tendsto Q₀ (𝓝[>] (0 : ℝ)) (𝓝 q₀) := by
    have h1 := (hexp.trans_tendsto hid).add (tendsto_const_nhds (x := q₀))
    simpa only [sub_add_cancel, zero_add] using h1
  have hΞ_bigO : (fun eps ↦ Ξ (Q₀ eps) - Ξ q₀) =O[𝓝[>] (0 : ℝ)] id := by
    have h1 := hΞ.hasFDerivAt.isBigO_sub.comp_tendsto hQ₀_tendsto
    exact h1.trans hexp
  refine ⟨hΞ_bigO, ?_⟩
  let Φ : StatePair n × WaveParam n → StatePair n :=
    fun p ↦ laxStatePair a₁ a₂ p.1 p.2
  have hΦ_diff : DifferentiableAt ℝ Φ (q₀, Ξ q₀) :=
    (contDiff_laxStatePair a₁ a₂).differentiable one_ne_zero (q₀, Ξ q₀)
  have hpair_bigO : (fun eps ↦ (Q₀ eps, Ξ (Q₀ eps)) - (q₀, Ξ q₀)) =O[𝓝[>] (0 : ℝ)] id := by
    obtain ⟨c₁, hc₁⟩ := hexp.bound
    obtain ⟨c₂, hc₂⟩ := hΞ_bigO.bound
    refine Asymptotics.IsBigO.of_bound (max c₁ c₂) ?_
    filter_upwards [hc₁, hc₂] with eps h1 h2
    rw [Prod.norm_def]
    exact max_le (le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      (le_trans h2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  have hp_tendsto : Tendsto (fun eps ↦ (Q₀ eps, Ξ (Q₀ eps))) (𝓝[>] (0 : ℝ)) (𝓝 (q₀, Ξ q₀)) :=
    hQ₀_tendsto.prodMk_nhds (hΞ.continuousAt.tendsto.comp hQ₀_tendsto)
  exact (hΦ_diff.hasFDerivAt.isBigO_sub.comp_tendsto hp_tendsto).trans hpair_bigO

/-- **Zero-relaxation coupling preservation**:
Under the hypotheses of `riemannSolver_isBigO_of_differentiableAt`, if $\Psi_Q$ is continuous
at $\mathcal{RS}(Q_0^0)$ and $\Psi_Q(\mathcal{RS}(Q_0(\varepsilon))) = 0$ for sufficiently
small $\varepsilon > 0$, then $\Psi_Q(\mathcal{RS}(Q_0^0)) = 0$. -/
theorem coupling_limit_of_riemannSolver_isBigO (a₁ a₂ : Fin n → ℝ)
    {psiQ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin l)}
    {Ξ : StatePair n → WaveParam n} {Q₀ : ℝ → StatePair n} {q₀ : StatePair n}
    (hΞ : DifferentiableAt ℝ Ξ q₀)
    (hexp : (fun eps ↦ Q₀ eps - q₀) =O[𝓝[>] (0 : ℝ)] id)
    (hcont : ContinuousAt (fun p : StatePair n ↦ psiQ p.1 p.2)
      (laxStatePair a₁ a₂ q₀ (Ξ q₀)))
    (hzero : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      psiQ (laxStatePair a₁ a₂ (Q₀ eps) (Ξ (Q₀ eps))).1
        (laxStatePair a₁ a₂ (Q₀ eps) (Ξ (Q₀ eps))).2 = 0) :
    psiQ (laxStatePair a₁ a₂ q₀ (Ξ q₀)).1 (laxStatePair a₁ a₂ q₀ (Ξ q₀)).2 = 0 := by
  have hRS_bigO := (riemannSolver_isBigO_of_differentiableAt a₁ a₂ hΞ hexp).2
  exact @coupling_eq_zero_of_isBigO_tendsto _ _ _ _
    (fun p : StatePair n ↦ psiQ p.1 p.2)
    (fun eps ↦ laxStatePair a₁ a₂ (Q₀ eps) (Ξ (Q₀ eps)))
    (fun _ ↦ laxStatePair a₁ a₂ q₀ (Ξ q₀))
    (laxStatePair a₁ a₂ q₀ (Ξ q₀))
    hcont (Eventually.of_forall fun _ ↦ rfl) hRS_bigO hzero

/-- **Full Section 3.4 theorem (`\label{sec:discretelimit}`, `\eqref{eq:limitpara}`)**:
When $\Psi_Q$ is $C^1$, every $Q_0$ admits a unique wave-strength root $\Xi(Q_0)$, and
$D_\Sigma \tilde{\Psi}_Q(\Xi(Q_0); Q_0)$ is invertible everywhere, the global wave-strength
map $\Xi$ and global Riemann solver $\mathcal{RS}$ are $C^1$ on all of $\mathbb{R}^{4n}$, and
for every asymptotic family $Q_0(\varepsilon) = Q_0^0 + \mathcal{O}(\varepsilon)$ as
$\varepsilon \to 0^+$, $\Xi(Q_0(\varepsilon)) = \Xi(Q_0^0) + \mathcal{O}(\varepsilon)$,
$\mathcal{RS}(Q_0(\varepsilon)) = \mathcal{RS}(Q_0^0) + \mathcal{O}(\varepsilon)$,
$\Psi_Q(\mathcal{RS}(Q_0(\varepsilon))) = \Psi_Q(\mathcal{RS}(Q_0^0)) + \mathcal{O}(\varepsilon)$,
and $\Psi_Q(\mathcal{RS}(Q_0^0)) = 0$. -/
theorem discrete_relaxation_limit_of_global_implicit (a₁ a₂ : Fin n → ℝ)
    {psiQ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin l)}
    (hpsi : ContDiff ℝ 1 (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ psiQ p.1 p.2))
    (huniq : ∀ q : StatePair n, ∃! σ : WaveParam n, paramCoupling a₁ a₂ psiQ σ q = 0)
    (hinv : ∀ q : StatePair n, ∀ σ : WaveParam n, paramCoupling a₁ a₂ psiQ σ q = 0 →
      ∃ Dσ : WaveParam n ≃L[ℝ] EuclideanSpace ℝ (Fin l),
        HasFDerivAt (fun σ' ↦ paramCoupling a₁ a₂ psiQ σ' q) (Dσ : WaveParam n →L[ℝ] _) σ) :
    ∃ (Ξ : StatePair n → WaveParam n) (RS : StatePair n → StatePair n),
      ContDiff ℝ 1 Ξ ∧ ContDiff ℝ 1 RS ∧
      (∀ q : StatePair n,
        RS q = laxStatePair a₁ a₂ q (Ξ q) ∧
        IsHalfRiemannSolution a₁ a₂ psiQ q.1 q.2 (RS q).1 (RS q).2 ∧
        (∀ σ : WaveParam n, paramCoupling a₁ a₂ psiQ σ q = 0 ↔ σ = Ξ q)) ∧
      (∀ (q₀ : StatePair n) (Qₜ : ℝ → StatePair n),
        (fun eps ↦ Qₜ eps - q₀) =O[𝓝[>] (0 : ℝ)] id →
          (fun eps ↦ Ξ (Qₜ eps) - Ξ q₀) =O[𝓝[>] (0 : ℝ)] id ∧
          (fun eps ↦ RS (Qₜ eps) - RS q₀) =O[𝓝[>] (0 : ℝ)] id ∧
          (fun eps ↦ psiQ (RS (Qₜ eps)).1 (RS (Qₜ eps)).2 - psiQ (RS q₀).1 (RS q₀).2)
            =O[𝓝[>] (0 : ℝ)] id ∧
          psiQ (RS q₀).1 (RS q₀).2 = 0) := by
  classical
  choose Ξ hΞ using huniq
  let RS : StatePair n → StatePair n := fun q ↦ laxStatePair a₁ a₂ q (Ξ q)
  have hΞ_cd : ContDiff ℝ 1 Ξ := by
    rw [contDiff_iff_contDiffAt]; intro q₀
    obtain ⟨Dσ, hDσ⟩ := hinv q₀ (Ξ q₀) (hΞ q₀).1
    obtain ⟨rQ, _, Ξ_loc, _, hrQ, _, hΞ_loc_cdOn, _, hΞ_loc_mem, hΞ_loc_iff, _⟩ :=
      exists_local_riemannSolver_of_contDiff a₁ a₂ hpsi (hΞ q₀).1 hDσ
    have heq : Ξ =ᶠ[𝓝 q₀] Ξ_loc := Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds q₀ hrQ)
      (fun q hq ↦ ((hΞ q).2 (Ξ_loc q) ((hΞ_loc_iff q hq (Ξ_loc q) (hΞ_loc_mem q hq)).mpr rfl)).symm)
    exact ((hΞ_loc_cdOn q₀ (Metric.mem_ball_self hrQ)).contDiffAt
      (Metric.ball_mem_nhds q₀ hrQ)).congr_of_eventuallyEq heq
  have hRS_cd : ContDiff ℝ 1 RS := (contDiff_laxStatePair a₁ a₂).comp (contDiff_id.prodMk hΞ_cd)
  refine ⟨Ξ, RS, hΞ_cd, hRS_cd, fun q ↦ ⟨rfl,
    (isHalfRiemannSolution_iff_exists_paramCoupling a₁ a₂ psiQ q _ _).mpr ⟨Ξ q, rfl, (hΞ q).1⟩,
    fun σ ↦ ⟨(hΞ q).2 σ, by rintro rfl; exact (hΞ q).1⟩⟩, ?_⟩
  intro q₀ Qₜ hexp
  obtain ⟨hΞ_bigO, hRS_bigO⟩ :=
    riemannSolver_isBigO_of_differentiableAt a₁ a₂ (hΞ_cd.differentiable one_ne_zero q₀) hexp
  have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hQₜ_tendsto : Tendsto Qₜ (𝓝[>] (0 : ℝ)) (𝓝 q₀) := by
    simpa only [sub_add_cancel, zero_add] using
      (hexp.trans_tendsto hid).add (tendsto_const_nhds (x := q₀))
  have hRS_tendsto : Tendsto (fun eps ↦ RS (Qₜ eps)) (𝓝[>] (0 : ℝ)) (𝓝 (RS q₀)) :=
    (hRS_cd.continuous.tendsto q₀).comp hQₜ_tendsto
  have hpsi_diff : DifferentiableAt ℝ (fun p : StatePair n ↦ psiQ p.1 p.2) (RS q₀) :=
    hpsi.differentiable one_ne_zero (RS q₀)
  exact ⟨hΞ_bigO, hRS_bigO,
    (hpsi_diff.hasFDerivAt.isBigO_sub.comp_tendsto hRS_tendsto).trans hRS_bigO, (hΞ q₀).1⟩

/-- Non-degenerate non-vacuity witness instantiating both the local implicit-function theorem
(`exists_local_riemannSolver_of_contDiff`) and the global contraction theorem
(`exists_unique_riemannSolver_on_closed_of_contracting`) for the $n = 1$ state-continuity
coupling $\Psi_Q(Q_R, Q_L) = (U_R - U_L, V_R - V_L)$ at a non-zero equilibrium state $Q_0 \ne 0$.
-/
theorem wellPosedness_nonvacuity_witness :
    let a : Fin 1 → ℝ := fun _ ↦ 1
    let psiQ : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 2) :=
      fun QR QL ↦ WithLp.toLp 2 ![QR.1 0 - QL.1 0, QR.2 0 - QL.2 0]
    let u₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let Q₀ : StatePair 1 := ((u₀, u₀), (u₀, u₀))
    Q₀ ≠ 0 ∧
    (∃ (rQ rσ : ℝ) (Ξ : StatePair 1 → WaveParam 1) (RS_loc : StatePair 1 → StatePair 1),
      0 < rQ ∧ 0 < rσ ∧
      ContDiffOn ℝ 1 Ξ (Metric.ball Q₀ rQ) ∧
      ContDiffOn ℝ 1 RS_loc (Metric.ball Q₀ rQ) ∧
      IsRiemannSolverOn a a psiQ (Metric.ball Q₀ rQ) RS_loc) ∧
    (∃ RS_glob : StatePair 1 → StatePair 1,
      IsRiemannSolverOn a a psiQ Set.univ RS_glob ∧
      RS_glob Q₀ = Q₀) := by
  dsimp only
  let a : Fin 1 → ℝ := fun _ ↦ 1
  let psiQ : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 2) :=
    fun QR QL ↦ WithLp.toLp 2 ![QR.1 0 - QL.1 0, QR.2 0 - QL.2 0]
  let u₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let Q₀ : StatePair 1 := ((u₀, u₀), (u₀, u₀))
  let L : WaveParam 1 ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun σ ↦ WithLp.toLp 2 ![-σ.1 0 - σ.2 0, σ.1 0 - σ.2 0]
      map_add' := fun _ _ ↦ by ext j; fin_cases j <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext j; fin_cases j <;> simp <;> ring
      invFun := fun y ↦ (WithLp.toLp 2 ![(1 / 2 : ℝ) * (-y 0 + y 1)],
        WithLp.toLp 2 ![(1 / 2 : ℝ) * (-y 0 - y 1)])
      left_inv := fun _ ↦ by ext1 <;> ext j <;> fin_cases j <;> simp <;> ring
      right_inv := fun _ ↦ by ext j; fin_cases j <;> simp <;> ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hparam : ∀ (q : StatePair 1) (σ : WaveParam 1),
      paramCoupling a a psiQ σ q =
        WithLp.toLp 2 ![q.1.1 0 - q.2.1 0, q.1.2 0 - q.2.2 0] + L σ := by
    intro q σ
    ext j
    fin_cases j <;>
      simp [L, a, psiQ, paramCoupling, laxStateMinus_def, laxStatePlus_def] <;> ring
  have hQ₀_ne : Q₀ ≠ 0 := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp (congrArg (fun p : StatePair 1 ↦ p.1.1) h)) 0
    simp [Q₀, u₀] at h0
  have h1 := contDiff_sp1 (contDiff_fst.comp contDiff_fst)
  have h2 := contDiff_sp1 (contDiff_snd.comp contDiff_fst)
  have h3 := contDiff_sp1 (contDiff_fst.comp contDiff_snd)
  have h4 := contDiff_sp1 (contDiff_snd.comp contDiff_snd)
  have hpsi_cd : ContDiff ℝ 1 (fun p : StatePair 1 ↦ psiQ p.1 p.2) :=
    contDiff_statePair1_toLp2 (by fun_prop) (by fun_prop)
  have hroot : paramCoupling a a psiQ 0 Q₀ = 0 := by
    rw [hparam]
    ext j
    fin_cases j <;> simp [Q₀]
  have hDσ : HasFDerivAt (fun σ ↦ paramCoupling a a psiQ σ Q₀)
      (L : WaveParam 1 →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 := by
    have hlin : (fun σ : WaveParam 1 ↦ paramCoupling a a psiQ σ Q₀) =
        (L : WaveParam 1 →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
      funext σ
      rw [hparam]
      ext j
      fin_cases j <;> simp [Q₀]
    rw [hlin]
    exact L.hasFDerivAt
  obtain ⟨rQ, rσ, Ξ, RS_loc, hrQ, hrσ, hΞ_cdOn, hRS_cdOn, _, _, hloc_sol⟩ :=
    exists_local_riemannSolver_of_contDiff a a hpsi_cd hroot hDσ
  let psiQ_pair : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → WaveParam 1 :=
    fun QR QL ↦ L.symm (psiQ QR QL)
  let A : StatePair 1 → WaveParam 1 →ₗ[ℝ] WaveParam 1 := fun _ ↦ LinearMap.id
  have hstep_const : ∀ (q : StatePair 1) (σ : WaveParam 1),
      fixedPointStep a a psiQ_pair A q σ =
        -L.symm (WithLp.toLp 2 ![q.1.1 0 - q.2.1 0, q.1.2 0 - q.2.2 0]) := by
    intro q σ
    have hc : psiQ (laxStateMinus a q.1 σ.1) (laxStatePlus a q.2 σ.2) =
        WithLp.toLp 2 ![q.1.1 0 - q.2.1 0, q.1.2 0 - q.2.2 0] + L σ := hparam q σ
    simp only [fixedPointStep_def, psiQ_pair, hc, A, LinearMap.id_coe, id_eq, map_add,
      L.symm_apply_apply]
    abel
  obtain ⟨RS_glob, hglob_sol, _, hglob_iff⟩ :=
    exists_unique_riemannSolver_on_closed_of_contracting a a psiQ_pair Set.univ Set.univ
      Set.univ_nonempty isClosed_univ A (fun _ _ ↦ Function.injective_id)
      (fun _ _ _ _ ↦ trivial)
      (fun q _ ↦ ⟨0, zero_lt_one, fun σ₁ _ σ₂ _ ↦ by simp [hstep_const]⟩)
  have hRS_Q₀ : RS_glob Q₀ = Q₀ := by
    have h0 : psiQ_pair (laxStateMinus a Q₀.1 0) (laxStatePlus a Q₀.2 0) = 0 := by
      have hp : paramCoupling a a psiQ 0 Q₀ = 0 := hroot
      simpa [psiQ_pair, paramCoupling] using congrArg L.symm hp
    have heq := (hglob_iff Q₀ trivial 0 trivial).mp h0
    simpa [laxStatePair_zero] using heq.symm
  refine ⟨hQ₀_ne, ⟨rQ, rσ, Ξ, RS_loc, hrQ, hrσ, hΞ_cdOn, hRS_cdOn,
    fun q hq ↦ (hloc_sol q hq).2⟩, ⟨RS_glob, fun q _ ↦ ?_, hRS_Q₀⟩⟩
  obtain ⟨h1, h2, h3⟩ := hglob_sol q trivial
  exact ⟨h1, h2, L.symm.injective (h3.trans (map_zero L.symm).symm)⟩

end DiscreteRelaxationLimit

end Papers.arxiv_2304_13946
