module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaushik Mohanta, Jagmohan Tyagi, "Improved
   Hardy inequalities on Riemannian Manifolds", arXiv:2308.10303,
   https://arxiv.org/abs/2308.10303v1, DOI: https://doi.org/10.1080/17476933.2023.2247998.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Core Definitions for Improved Hardy Inequalities on Riemannian Manifolds

This module defines the fundamental differential-geometric and functional-analytic objects for
the formalization of Kaushik Mohanta and Jagmohan Tyagi, *Improved Hardy inequalities on
Riemannian Manifolds* (`arXiv:2308.10303v1`):

* `Papers.arxiv_2308_10303.IsCc1On`: compactly supported $C^1$ functions on a domain $\Omega$
  in a Riemannian manifold $(M, g)$ ($C_c^1(\Omega)$).
* `Papers.arxiv_2308_10303.pGradientField`: the nonlinear $p$-gradient vector field
  $|\nabla f|_g^{p-2} \nabla f$.
* `Papers.arxiv_2308_10303.pLaplaceBeltrami`: the Riemannian $p$-Laplacian
  $\Delta_p f = \mathrm{div}(|\nabla f|_g^{p-2} \nabla f)$.
* `hardyConstantC`: the constant $C(p) > 0$ appearing in Lemma 10 and Theorem 2 (`main.tex:176,
  331`).
* `Papers.arxiv_2308_10303.hardyBestCoeff`: the Hardy coefficient
  $\left(\frac{|p - 1 + \beta|}{p}\right)^p$.
* `Papers.arxiv_2308_10303.WeakSuperharmonicWeight`,
  `Papers.arxiv_2308_10303.WeakSubquadraticWeight`, and
  `Papers.arxiv_2308_10303.WeakRemainderSubsolution`: the weak integral formulations
  `\eqref{suphar-weak}`, `\eqref{p<2}`, and `\eqref{ode-weak}` (`main.tex:165-192`).

## Main declarations

* `Papers.arxiv_2308_10303.IsCc1On`
* `Papers.arxiv_2308_10303.pGradientField`
* `Papers.arxiv_2308_10303.pLaplaceBeltrami`
* `Papers.arxiv_2308_10303.hardyConstantC`
* `Papers.arxiv_2308_10303.hardyBestCoeff`
* `Papers.arxiv_2308_10303.WeakSuperharmonicWeight`
* `Papers.arxiv_2308_10303.WeakSubquadraticWeight`
* `Papers.arxiv_2308_10303.WeakRemainderSubsolution`
-/

public section

noncomputable section

namespace Papers.arxiv_2308_10303

open Bundle FiberBundle MeasureTheory Riemannian.Tensor Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Compactly supported $C^1$ test functions on a manifold domain -/

variable (I) in
/-- A function $u : M \to \mathbb{R}$ belongs to $C_c^1(\Omega)$ on a subset $\Omega \subseteq M$
if $u$ is $C^1$ on $M$, has compact support, and its topological support is contained in $\Omega$.
Corresponds to $u \in C_c^1(\Omega)$ in `main.tex:167, 177, 186, 324, 369`. -/
def IsCc1On (Ω : Set M) (u : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω

variable (I) in
theorem isCc1On_def (Ω : Set M) (u : M → ℝ) :
    IsCc1On I Ω u = (ContMDiff I 𝓘(ℝ) 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω) := by
  rfl

variable (I) in
@[simp]
theorem isCc1On_iff (Ω : Set M) (u : M → ℝ) :
    IsCc1On I Ω u ↔ ContMDiff I 𝓘(ℝ) 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω := by
  rfl

theorem IsCc1On.contMDiff {Ω : Set M} {u : M → ℝ} (hu : IsCc1On I Ω u) :
    ContMDiff I 𝓘(ℝ) 1 u := by
  exact hu.1

theorem IsCc1On.hasCompactSupport {Ω : Set M} {u : M → ℝ} (hu : IsCc1On I Ω u) :
    HasCompactSupport u := by
  exact hu.2.1

theorem IsCc1On.tsupport_subset {Ω : Set M} {u : M → ℝ} (hu : IsCc1On I Ω u) :
    tsupport u ⊆ Ω := by
  exact hu.2.2

theorem IsCc1On.continuous {Ω : Set M} {u : M → ℝ} (hu : IsCc1On I Ω u) :
    Continuous u :=
  hu.contMDiff.continuous

theorem IsCc1On.mdifferentiable {Ω : Set M} {u : M → ℝ} (hu : IsCc1On I Ω u) :
    MDifferentiable I 𝓘(ℝ) u :=
  hu.contMDiff.mdifferentiable one_ne_zero

theorem IsCc1On.eq_zero_of_notMem {Ω : Set M} {u : M → ℝ} (hu : IsCc1On I Ω u) {x : M}
    (hx : x ∉ Ω) : u x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx (hu.tsupport_subset h)

variable (I) in
theorem isCc1On_zero (Ω : Set M) : IsCc1On I Ω (0 : M → ℝ) := by
  refine ⟨contMDiff_const, HasCompactSupport.zero, ?_⟩
  simp

theorem IsCc1On.abs_rpow {Ω : Set M} {u : M → ℝ} (hu : IsCc1On I Ω u) {p : ℝ} (hp : 1 < p) :
    IsCc1On I Ω (fun x ↦ |u x| ^ p) := by
  have hnorm : ContDiff ℝ 1 (fun t : ℝ ↦ |t| ^ p) := by
    simpa only [Real.norm_eq_abs] using (contDiff_norm_rpow (E := ℝ) hp)
  have hsupp : Function.support (fun x ↦ |u x| ^ p) ⊆ Function.support u := by
    intro x hx
    simp only [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    rw [h0, abs_zero, Real.zero_rpow (by linarith)]
  have htsupp : tsupport (fun x ↦ |u x| ^ p) ⊆ tsupport u :=
    closure_mono hsupp
  exact ⟨hnorm.comp_contMDiff hu.contMDiff,
    hu.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) htsupp,
    htsupp.trans hu.tsupport_subset⟩

/-- Smoothness of $\rho^r$ at a point where $\rho(x) > 0$. -/
theorem contMDiffAt_rpow_of_pos {n : ℕ∞ω} {ρ : M → ℝ} {x : M}
    (hρ : ContMDiffAt I 𝓘(ℝ) n ρ x) (hpos : 0 < ρ x) (r : ℝ) :
    ContMDiffAt I 𝓘(ℝ) n (fun y ↦ ρ y ^ r) x :=
  ((ContDiffAt.rpow contDiffAt_id contDiffAt_const hpos.ne').contMDiffAt).comp x hρ

/-- Differentiability of $\rho^r$ at a point where $\rho(x) > 0$. -/
theorem mdifferentiableAt_rpow_of_pos {ρ : M → ℝ} {x : M}
    (hρ : MDifferentiableAt I 𝓘(ℝ) ρ x) (hpos : 0 < ρ x) (r : ℝ) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ρ y ^ r) x :=
  ((Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).differentiableAt.mdifferentiableAt).comp x hρ

theorem continuous_of_isCc1On_of_continuousAt {Ω : Set M} {u F : M → ℝ}
    (hu : IsCc1On I Ω u) (hcont : ∀ x ∈ Ω, ContinuousAt F x)
    (hsupp : ∀ x ∉ tsupport u, F x = 0) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport u
  · exact hcont x (hu.tsupport_subset hx)
  · have hopen : IsOpen (tsupport u)ᶜ := (isClosed_tsupport u).isOpen_compl
    have hev : F =ᶠ[𝓝 x] (0 : M → ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦ hsupp y hy
    exact continuousAt_const.congr hev.symm

theorem hasCompactSupport_of_isCc1On {Ω : Set M} {u F : M → ℝ}
    (hu : IsCc1On I Ω u) (hsupp : ∀ x ∉ tsupport u, F x = 0) : HasCompactSupport F := by
  refine hu.hasCompactSupport.of_isClosed_subset (isClosed_tsupport F) ?_
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport u)
  by_contra hnot
  exact hx (hsupp x hnot)

/-! ### The $p$-gradient field and $p$-Laplace-Beltrami operator -/

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The $p$-gradient vector field $|\nabla f|_g^{p-2} \nabla f$ on a Riemannian manifold.
Corresponds to $|\nabla f|^{p-2} \nabla f$ in `main.tex:165, 181, 188, 326`. -/
def pGradientField (p : ℝ) (f : M → ℝ) (x : M) :
    TangentSpace I x :=
  (‖mgradient I f x‖ ^ (p - 2)) • mgradient I f x

variable (I) in
theorem pGradientField_def (p : ℝ) (f : M → ℝ) :
    pGradientField I p f = fun x ↦ (‖mgradient I f x‖ ^ (p - 2)) • mgradient I f x := by
  rfl

variable (I) in
@[simp]
theorem pGradientField_apply (p : ℝ) (f : M → ℝ) (x : M) :
    pGradientField I p f x = (‖mgradient I f x‖ ^ (p - 2)) • mgradient I f x := by
  rfl

variable (I) in
theorem pGradientField_two (f : M → ℝ) (x : M) :
    pGradientField I 2 f x = mgradient I f x := by
  simp [pGradientField]

variable (I) in
theorem inner_pGradientField_self {p : ℝ} (hp : 1 < p)
    (f : M → ℝ) (x : M) :
    inner ℝ (pGradientField I p f x) (mgradient I f x) = ‖mgradient I f x‖ ^ p := by
  rw [pGradientField_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
  by_cases h0 : ‖mgradient I f x‖ = 0
  · rw [h0, sq, mul_zero, mul_zero, Real.zero_rpow (by linarith)]
  · have hpos : 0 < ‖mgradient I f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [← Real.rpow_natCast ‖mgradient I f x‖ 2, ← Real.rpow_add hpos]
    ring_nf

variable (I) in
theorem inner_self_pGradientField {p : ℝ} (hp : 1 < p)
    (f : M → ℝ) (x : M) :
    inner ℝ (mgradient I f x) (pGradientField I p f x) = ‖mgradient I f x‖ ^ p := by
  rw [real_inner_comm, inner_pGradientField_self I hp]

variable (I) in
theorem norm_pGradientField {p : ℝ} (hp : 1 < p)
    (f : M → ℝ) (x : M) :
    ‖pGradientField I p f x‖ = ‖mgradient I f x‖ ^ (p - 1) := by
  rw [pGradientField_apply, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  by_cases h0 : ‖mgradient I f x‖ = 0
  · rw [h0, mul_zero, Real.zero_rpow (by linarith)]
  · rw [← Real.rpow_add_one h0]
    ring_nf

/-- Chain rule for the Riemannian gradient of $|u|^p$ when $1 < p$:
$\nabla(|u|^p) = p |u|^{p-2} u \nabla u$. -/
theorem mgradient_abs_rpow {u : M → ℝ} {x : M} (hu : MDifferentiableAt I 𝓘(ℝ) u x)
    {p : ℝ} (hp : 1 < p) :
    mgradient I (fun y ↦ |u y| ^ p) x = (p * |u x| ^ (p - 2) * u x) • mgradient I u x :=
  mgradient_comp_hasDerivAt (hasDerivAt_abs_rpow (u x) hp) hu

/-- Chain rule for the Riemannian gradient of $\rho^r$ when $\rho(x) > 0$:
$\nabla(\rho^r)(x) = r \rho(x)^{r-1} \nabla \rho(x)$. -/
theorem mgradient_rpow_of_pos {ρ : M → ℝ} {x : M} (hρ : MDifferentiableAt I 𝓘(ℝ) ρ x)
    (hpos : 0 < ρ x) (r : ℝ) :
    mgradient I (fun y ↦ ρ y ^ r) x = (r * ρ x ^ (r - 1)) • mgradient I ρ x :=
  mgradient_comp_hasDerivAt (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')) hρ

variable (I) in
/-- The Riemannian gradient of a function vanishes outside its topological support. -/
theorem mgradient_eq_zero_of_notMem_tsupport {f : M → ℝ} {x : M} (hx : x ∉ tsupport f) :
    mgradient I f x = 0 :=
  mgradient_eq_zero_iff.2 <|
    (notMem_tsupport_iff_eventuallyEq.1 hx).mvfderiv_eq.trans mvfderiv_zero

theorem IsCc1On.mgradient_eq_zero_of_notMem {Ω : Set M} {u : M → ℝ} (hu : IsCc1On I Ω u)
    {x : M} (hx : x ∉ Ω) : mgradient I u x = 0 :=
  mgradient_eq_zero_of_notMem_tsupport I fun h ↦ hx (hu.tsupport_subset h)

/-- Pointwise product rule for the Riemannian gradient at a point $x$. -/
theorem mgradient_mul_apply {f g : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    mgradient I (fun y ↦ f y * g y) x = f x • mgradient I g x + g x • mgradient I f x := by
  open ContinuousLinearMap in
  apply ext_inner_right ℝ
  intro v
  rw [inner_mgradient]
  change mvfderiv I (f * g) x v = inner ℝ (f x • mgradient I g x + g x • mgradient I f x) v
  rw [mvfderiv_mul hf hg]
  simp only [inner_add_left, real_inner_smul_left, inner_mgradient, add_apply,
    smul_apply, smul_eq_mul]

section PLaplaceBeltrami

variable [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The Riemannian $p$-Laplace-Beltrami operator
$\Delta_p f = \mathrm{div}(|\nabla f|_g^{p-2} \nabla f)$.
Corresponds to $\Delta_p$ in `main.tex:149, 203, 219, 224, 326`. -/
def pLaplaceBeltrami (p : ℝ) (f : M → ℝ) (x : M) : ℝ :=
  divergence I (pGradientField I p f) x

variable (I) in
theorem pLaplaceBeltrami_def (p : ℝ) (f : M → ℝ) :
    pLaplaceBeltrami I p f = divergence I (pGradientField I p f) := by
  rfl

variable (I) in
@[simp]
theorem pLaplaceBeltrami_apply (p : ℝ) (f : M → ℝ) (x : M) :
    pLaplaceBeltrami I p f x = divergence I (pGradientField I p f) x := by
  rfl

variable (I) in
theorem pLaplaceBeltrami_two (f : M → ℝ) (x : M) :
    pLaplaceBeltrami I 2 f x = laplaceBeltrami I f x := by
  rw [pLaplaceBeltrami_apply, laplaceBeltrami_def]
  congr 1
  ext y
  exact pGradientField_two I f y

end PLaplaceBeltrami

/-! ### Constants $C(p)$ and $\left(\frac{|p - 1 + \beta|}{p}\right)^p$ -/

/-- The constant $C(p) > 0$ from Theorem 2 (`main.tex:176`) and Lemma 10 (`\label{p-estimate}`,
`main.tex:331`): for $1 < p < 2$, $C(p) = 2^{p-3} p (p - 1)$; for $p \ge 2$,
$C(p) = 2^{-2p-1} p$ is an explicit positive constant satisfying the superquadratic vector
inequality of Lemma 10. -/
def hardyConstantC (p : ℝ) : ℝ :=
  if p < 2 then 2 ^ (p - 3) * p * (p - 1) else 2 ^ (-2 * p - 1) * p

theorem hardyConstantC_def (p : ℝ) :
    hardyConstantC p = if p < 2 then 2 ^ (p - 3) * p * (p - 1) else 2 ^ (-2 * p - 1) * p := by
  rfl

@[simp]
theorem hardyConstantC_of_lt_two {p : ℝ} (hp : p < 2) :
    hardyConstantC p = 2 ^ (p - 3) * p * (p - 1) := by
  simp [hardyConstantC_def, hp]

@[simp]
theorem hardyConstantC_of_two_le {p : ℝ} (hp : 2 ≤ p) :
    hardyConstantC p = 2 ^ (-2 * p - 1) * p := by
  have hnot : ¬p < 2 := not_lt.mpr hp
  simp [hardyConstantC_def, hnot]

theorem hardyConstantC_pos {p : ℝ} (hp : 1 < p) : 0 < hardyConstantC p := by
  rw [hardyConstantC_def]
  split_ifs with hlt
  · have h2 : (0 : ℝ) < 2 ^ (p - 3) := Real.rpow_pos_of_pos two_pos _
    have hp0 : 0 < p := by linarith
    have hp1 : 0 < p - 1 := by linarith
    positivity
  · have h2 : (0 : ℝ) < 2 ^ (-2 * p - 1) := Real.rpow_pos_of_pos two_pos _
    have hp0 : 0 < p := by linarith
    positivity

theorem hardyConstantC_ne_zero {p : ℝ} (hp : 1 < p) : hardyConstantC p ≠ 0 :=
  (hardyConstantC_pos hp).ne'

/-- The principal Hardy constant $\left(\frac{|p - 1 + \beta|}{p}\right)^p$ appearing on the
right-hand side of Theorem 1 and Theorem 2 (`main.tex:172, 196`). -/
def hardyBestCoeff (p β : ℝ) : ℝ :=
  (|p - 1 + β| / p) ^ p

theorem hardyBestCoeff_def (p β : ℝ) :
    hardyBestCoeff p β = (|p - 1 + β| / p) ^ p := by
  rfl

@[simp]
theorem hardyBestCoeff_apply (p β : ℝ) :
    hardyBestCoeff p β = (|p - 1 + β| / p) ^ p := by
  rfl

theorem hardyBestCoeff_nonneg {p : ℝ} (hp : 0 < p) (β : ℝ) :
    0 ≤ hardyBestCoeff p β := by
  rw [hardyBestCoeff_def]
  exact Real.rpow_nonneg (div_nonneg (abs_nonneg _) hp.le) p

theorem hardyBestCoeff_pos {p β : ℝ} (hp : 0 < p) (hβ : p - 1 + β ≠ 0) :
    0 < hardyBestCoeff p β := by
  rw [hardyBestCoeff_def]
  exact Real.rpow_pos_of_pos (div_pos (abs_pos.mpr hβ) hp) p

/-! ### Weak formulation predicates for Theorems 1 and 2 -/

variable [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- Hypothesis `\eqref{suphar-weak}` of Theorem 1 (`main.tex:165-167`): for all nonnegative
$\xi \in C_c^1(\Omega)$,
$$\frac{1}{p - 1 + \beta} \int_\Omega \langle \nabla \xi, |\nabla \rho|^{p-2} \nabla \rho \rangle
  \rho^{-p+1+\alpha} \, dV_g \ge \int_\Omega \frac{|\nabla \rho|^p}{\rho^{p-\alpha}} \xi \, dV_g.$$
-/
def WeakSuperharmonicWeight (Ω : Set M) (p α β : ℝ)
    (ρ : M → ℝ) : Prop :=
  ∀ ξ : M → ℝ, IsCc1On I Ω ξ → (∀ x ∈ Ω, 0 ≤ ξ x) →
    ∫ x in Ω, (‖mgradient I ρ x‖ ^ p / ρ x ^ (p - α)) * ξ x ∂riemannianVolume I M ≤
      (1 / (p - 1 + β)) *
        ∫ x in Ω, inner ℝ (mgradient I ξ x) (pGradientField I p ρ x) *
          ρ x ^ (-p + 1 + α) ∂riemannianVolume I M

variable (I) in
theorem weakSuperharmonicWeight_def (Ω : Set M) (p α β : ℝ)
    (ρ : M → ℝ) :
    WeakSuperharmonicWeight I Ω p α β ρ =
      (∀ ξ : M → ℝ, IsCc1On I Ω ξ → (∀ x ∈ Ω, 0 ≤ ξ x) →
        ∫ x in Ω, (‖mgradient I ρ x‖ ^ p / ρ x ^ (p - α)) * ξ x ∂riemannianVolume I M ≤
          (1 / (p - 1 + β)) *
            ∫ x in Ω, inner ℝ (mgradient I ξ x) (pGradientField I p ρ x) *
              ρ x ^ (-p + 1 + α) ∂riemannianVolume I M) := by
  rfl

variable (I) in
@[simp]
theorem weakSuperharmonicWeight_iff (Ω : Set M) (p α β : ℝ)
    (ρ : M → ℝ) :
    WeakSuperharmonicWeight I Ω p α β ρ ↔
      ∀ ξ : M → ℝ, IsCc1On I Ω ξ → (∀ x ∈ Ω, 0 ≤ ξ x) →
        ∫ x in Ω, (‖mgradient I ρ x‖ ^ p / ρ x ^ (p - α)) * ξ x ∂riemannianVolume I M ≤
          (1 / (p - 1 + β)) *
            ∫ x in Ω, inner ℝ (mgradient I ξ x) (pGradientField I p ρ x) *
              ρ x ^ (-p + 1 + α) ∂riemannianVolume I M := by
  rfl

variable (I) in
/-- The second condition of hypothesis `\eqref{p<2}` of Theorem 2 (`main.tex:181-182, 219-220`)
for $1 < p < 2$, repaired with the weak-formulation prefactor $\frac{1}{p - 1 + \beta}$:
for all nonnegative $\xi \in C_c^1(\Omega)$,
$$\frac{1}{p - 1 + \beta} \int_\Omega \langle \nabla \xi, |\nabla \rho|^{p-2} \nabla \rho \rangle
  \rho^{\alpha+\beta} \, dV_g \ge \int_\Omega \frac{|\nabla \rho|^p}{\rho}
  \rho^{\alpha+\beta} \xi \, dV_g.$$ -/
def WeakSubquadraticWeight (Ω : Set M) (p α β : ℝ)
    (ρ : M → ℝ) : Prop :=
  ∀ ξ : M → ℝ, IsCc1On I Ω ξ → (∀ x ∈ Ω, 0 ≤ ξ x) →
    ∫ x in Ω, (‖mgradient I ρ x‖ ^ p / ρ x) * ρ x ^ (α + β) * ξ x ∂riemannianVolume I M ≤
      (1 / (p - 1 + β)) *
        ∫ x in Ω, inner ℝ (mgradient I ξ x) (pGradientField I p ρ x) *
          ρ x ^ (α + β) ∂riemannianVolume I M

variable (I) in
theorem weakSubquadraticWeight_def (Ω : Set M) (p α β : ℝ)
    (ρ : M → ℝ) :
    WeakSubquadraticWeight I Ω p α β ρ =
      (∀ ξ : M → ℝ, IsCc1On I Ω ξ → (∀ x ∈ Ω, 0 ≤ ξ x) →
        ∫ x in Ω, (‖mgradient I ρ x‖ ^ p / ρ x) * ρ x ^ (α + β) * ξ x ∂riemannianVolume I M ≤
          (1 / (p - 1 + β)) *
            ∫ x in Ω, inner ℝ (mgradient I ξ x) (pGradientField I p ρ x) *
              ρ x ^ (α + β) ∂riemannianVolume I M) := by
  rfl

variable (I) in
@[simp]
theorem weakSubquadraticWeight_iff (Ω : Set M) (p α β : ℝ)
    (ρ : M → ℝ) :
    WeakSubquadraticWeight I Ω p α β ρ ↔
      ∀ ξ : M → ℝ, IsCc1On I Ω ξ → (∀ x ∈ Ω, 0 ≤ ξ x) →
        ∫ x in Ω, (‖mgradient I ρ x‖ ^ p / ρ x) * ρ x ^ (α + β) * ξ x ∂riemannianVolume I M ≤
          (1 / (p - 1 + β)) *
            ∫ x in Ω, inner ℝ (mgradient I ξ x) (pGradientField I p ρ x) *
              ρ x ^ (α + β) ∂riemannianVolume I M := by
  rfl

variable (I) in
/-- The literally printed form of the second condition in `\eqref{p<2}` (`main.tex:181-182`),
which writes $(p - 1 + \beta)$ in the numerator on the left-hand side instead of
$\frac{1}{p - 1 + \beta}$. Used to state the errata counterexample in
`README.md#formalization-notes` and prove
that it implies `WeakSubquadraticWeight` whenever $0 < |p - 1 + \beta| \le 1$. -/
def PrintedWeakSubquadraticWeight (Ω : Set M) (p α β : ℝ)
    (ρ : M → ℝ) : Prop :=
  ∀ ξ : M → ℝ, IsCc1On I Ω ξ → (∀ x ∈ Ω, 0 ≤ ξ x) →
    ∫ x in Ω, (‖mgradient I ρ x‖ ^ p / ρ x) * ρ x ^ (α + β) * ξ x ∂riemannianVolume I M ≤
      (p - 1 + β) *
        ∫ x in Ω, inner ℝ (mgradient I ξ x) (pGradientField I p ρ x) *
          ρ x ^ (α + β) ∂riemannianVolume I M

variable (I) in
theorem printedWeakSubquadraticWeight_def (Ω : Set M) (p α β : ℝ)
    (ρ : M → ℝ) :
    PrintedWeakSubquadraticWeight I Ω p α β ρ =
      (∀ ξ : M → ℝ, IsCc1On I Ω ξ → (∀ x ∈ Ω, 0 ≤ ξ x) →
        ∫ x in Ω, (‖mgradient I ρ x‖ ^ p / ρ x) * ρ x ^ (α + β) * ξ x ∂riemannianVolume I M ≤
          (p - 1 + β) *
            ∫ x in Ω, inner ℝ (mgradient I ξ x) (pGradientField I p ρ x) *
              ρ x ^ (α + β) ∂riemannianVolume I M) := by
  rfl

variable (I) in
@[simp]
theorem printedWeakSubquadraticWeight_iff (Ω : Set M) (p α β : ℝ)
    (ρ : M → ℝ) :
    PrintedWeakSubquadraticWeight I Ω p α β ρ ↔
      ∀ ξ : M → ℝ, IsCc1On I Ω ξ → (∀ x ∈ Ω, 0 ≤ ξ x) →
        ∫ x in Ω, (‖mgradient I ρ x‖ ^ p / ρ x) * ρ x ^ (α + β) * ξ x ∂riemannianVolume I M ≤
          (p - 1 + β) *
            ∫ x in Ω, inner ℝ (mgradient I ξ x) (pGradientField I p ρ x) *
              ρ x ^ (α + β) ∂riemannianVolume I M := by
  rfl

variable (I) in
/-- Hypothesis `\eqref{ode-weak}` of Theorem 2 (`main.tex:188-192`): weak subsolution condition
linking the remainder potential $V$ and the auxiliary positive function $\varphi$. -/
def WeakRemainderSubsolution (Ω : Set M) (p α β : ℝ)
    (ρ V φ : M → ℝ) : Prop :=
  ∀ ξ : M → ℝ, IsCc1On I Ω ξ → (∀ x ∈ Ω, 0 ≤ ξ x) →
    ∫ x in Ω, (V x / hardyConstantC p) * ξ x * ρ x ^ α ∂riemannianVolume I M ≤
      ∫ x in Ω, inner ℝ (pGradientField I p φ x) (mgradient I ξ x) *
        φ x ^ (-p + 1) * ρ x ^ α ∂riemannianVolume I M
      - (p - 1) * ∫ x in Ω, ‖mgradient I φ x‖ ^ p * ξ x *
          ρ x ^ α * φ x ^ (-p) ∂riemannianVolume I M
      - (p - 1 + β) * ∫ x in Ω, inner ℝ (pGradientField I p φ x) (mgradient I ρ x) *
          ξ x * φ x ^ (-p + 1) * ρ x ^ (-1 + α) ∂riemannianVolume I M

variable (I) in
theorem weakRemainderSubsolution_def (Ω : Set M) (p α β : ℝ)
    (ρ V φ : M → ℝ) :
    WeakRemainderSubsolution I Ω p α β ρ V φ =
      (∀ ξ : M → ℝ, IsCc1On I Ω ξ → (∀ x ∈ Ω, 0 ≤ ξ x) →
        ∫ x in Ω, (V x / hardyConstantC p) * ξ x * ρ x ^ α ∂riemannianVolume I M ≤
          ∫ x in Ω, inner ℝ (pGradientField I p φ x) (mgradient I ξ x) *
            φ x ^ (-p + 1) * ρ x ^ α ∂riemannianVolume I M
          - (p - 1) * ∫ x in Ω, ‖mgradient I φ x‖ ^ p * ξ x *
              ρ x ^ α * φ x ^ (-p) ∂riemannianVolume I M
          - (p - 1 + β) * ∫ x in Ω, inner ℝ (pGradientField I p φ x) (mgradient I ρ x) *
              ξ x * φ x ^ (-p + 1) * ρ x ^ (-1 + α) ∂riemannianVolume I M) := by
  rfl

variable (I) in
@[simp]
theorem weakRemainderSubsolution_iff (Ω : Set M) (p α β : ℝ)
    (ρ V φ : M → ℝ) :
    WeakRemainderSubsolution I Ω p α β ρ V φ ↔
      ∀ ξ : M → ℝ, IsCc1On I Ω ξ → (∀ x ∈ Ω, 0 ≤ ξ x) →
        ∫ x in Ω, (V x / hardyConstantC p) * ξ x * ρ x ^ α ∂riemannianVolume I M ≤
          ∫ x in Ω, inner ℝ (pGradientField I p φ x) (mgradient I ξ x) *
            φ x ^ (-p + 1) * ρ x ^ α ∂riemannianVolume I M
          - (p - 1) * ∫ x in Ω, ‖mgradient I φ x‖ ^ p * ξ x *
              ρ x ^ α * φ x ^ (-p) ∂riemannianVolume I M
          - (p - 1 + β) * ∫ x in Ω, inner ℝ (pGradientField I p φ x) (mgradient I ρ x) *
              ξ x * φ x ^ (-p + 1) * ρ x ^ (-1 + α) ∂riemannianVolume I M := by
  rfl

/-- `WeakSubquadraticWeight I Ω p α β ρ` is equivalent to `WeakSuperharmonicWeight` with shifted
weight exponent $\tilde{\alpha} = p - 1 + \alpha + \beta$, as used in the proof of Theorem 2
(`main.tex:468`) when applying Theorem 1 to $w = u \rho^{(-p+1-\beta)/p}$. -/
theorem weakSubquadraticWeight_iff_weakSuperharmonicWeight {Ω : Set M} (hΩ : MeasurableSet Ω)
    {p α β : ℝ} {ρ : M → ℝ} (hρ : ∀ x ∈ Ω, 0 < ρ x) :
    WeakSubquadraticWeight I Ω p α β ρ ↔
      WeakSuperharmonicWeight I Ω p (p - 1 + α + β) β ρ := by
  rw [weakSubquadraticWeight_iff, weakSuperharmonicWeight_iff]
  have hexp1 : -p + 1 + (p - 1 + α + β) = α + β := by ring
  have hexp2 : p - (p - 1 + α + β) = 1 - (α + β) := by ring
  constructor <;> intro h ξ hξ hξ_nonneg
  · have h1 := h ξ hξ hξ_nonneg
    rw [hexp1]
    refine le_trans ?_ h1
    refine le_of_eq (setIntegral_congr_fun hΩ fun x hx ↦ ?_)
    have hρx : 0 < ρ x := hρ x hx
    have hne : ρ x ^ (α + β) ≠ 0 := (Real.rpow_pos_of_pos hρx _).ne'
    rw [hexp2, Real.rpow_sub hρx, Real.rpow_one]
    field_simp
  · have h1 := h ξ hξ hξ_nonneg
    rw [hexp1] at h1
    refine le_trans ?_ h1
    refine le_of_eq (setIntegral_congr_fun hΩ fun x hx ↦ ?_)
    have hρx : 0 < ρ x := hρ x hx
    have hne : ρ x ^ (α + β) ≠ 0 := (Real.rpow_pos_of_pos hρx _).ne'
    rw [hexp2, Real.rpow_sub hρx, Real.rpow_one]
    field_simp

/-! ### Compact-support integrability helpers -/

theorem integrable_of_isCc1On_of_continuousAt {Ω : Set M} {u F : M → ℝ}
    (hu : IsCc1On I Ω u) (hcont : ∀ x ∈ Ω, ContinuousAt F x)
    (hsupp : ∀ x ∉ tsupport u, F x = 0) : Integrable F (riemannianVolume I M) :=
  (continuous_of_isCc1On_of_continuousAt hu hcont hsupp).integrable_of_hasCompactSupport
    (hasCompactSupport_of_isCc1On hu hsupp)

theorem integrableOn_of_isCc1On_of_continuousAt {Ω : Set M} {u F : M → ℝ}
    (hu : IsCc1On I Ω u) (hcont : ∀ x ∈ Ω, ContinuousAt F x)
    (hsupp : ∀ x ∉ tsupport u, F x = 0) : IntegrableOn F Ω (riemannianVolume I M) :=
  (integrable_of_isCc1On_of_continuousAt hu hcont hsupp).integrableOn

theorem setIntegral_eq_integral_of_isCc1On {Ω : Set M} {u F : M → ℝ}
    (hu : IsCc1On I Ω u) (hsupp : ∀ x ∉ tsupport u, F x = 0) :
    ∫ x in Ω, F x ∂riemannianVolume I M = ∫ x, F x ∂riemannianVolume I M :=
  MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
    hsupp x fun hmem ↦ hx (hu.tsupport_subset hmem)

end Papers.arxiv_2308_10303
