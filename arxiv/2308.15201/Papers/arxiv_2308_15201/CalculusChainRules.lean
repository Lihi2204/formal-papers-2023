module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. L. Stachó, "On Hermitian interpolation
   of first order data with locally generated C1-splines over triangular meshes",
   arXiv:2308.15201, https://arxiv.org/abs/2308.15201v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15201.CalculusDomains
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Univariate $C^1(I)$, Boundary-Vanishing $C_0^k(\Omega)$, and Chain-Rule Closure Laws

Univariate $C^1(I)$ calculus, boundary-vanishing spaces $C_0^0(\Omega)$, $C_0^1(\Omega)$, and
$C_0^1(I)$, and arithmetic, smooth open-set, affine, and univariate-composition closure laws for
`IsC1On` and `IsC1OnReal`, following Section 2 of Stachó (`arXiv:2308.15201`).

## Main declarations (`namespace Papers.arxiv_2308_15201`)

- Univariate $C^1(I)$ calculus: `extDerivReal`, `IsC1OnReal`, `IsC1OnReal.hasDerivAt_extDerivReal`,
  `hasDerivWithinAt_extDerivReal_of_convex`.
- Boundary-vanishing spaces: `IsC0ZeroOn`, `IsC0OneOn`, `IsC0OneOnReal`,
  `mem_diff_interior_iff_mem_frontier_of_isClosed`, `diff_interior_eq_frontier_of_isClosed`.
- Arithmetic and smooth closure laws: `isC1On_of_continuousOn_hasFDerivAt`,
  `c1FDeriv_eq_of_continuousOn_hasFDerivAt`, `IsC1On.of_contDiffOn_open`, `IsC1On.add`,
  `IsC1On.neg`, `IsC1On.sub`, `IsC1On.smul`, `IsC1On.mul`, `IsC1On.sum`, and parallel closure
  for `IsC0ZeroOn`, `IsC0OneOn`, and `IsC1OnReal`.
- Affine and univariate chain rules: `IsC1On.comp_affine`, `IsC1On.comp_affine_of_convex`,
  `IsC1On.comp_affine_real`, `IsC1On.comp_affine_real_of_convex`, `IsC1OnReal.comp_isC1On`,
  `IsC1OnReal.comp_isC1On_of_convex`.

## Source correspondence & errata

Corresponds to Section 2 of `main.tex` (lines 406–449 and 483–486).
Source discrepancies: None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2308_15201

private theorem single_eq_smul {N : ℕ} (k : Fin N) (t : ℝ) :
    EuclideanSpace.single k t = t • EuclideanSpace.single k (1 : ℝ) := by
  ext m; simp only [PiLp.single_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hm : m = k <;> simp [hm]

/-! ### 1. Univariate $C^1(I)$ and Boundary-Vanishing Spaces $C_0^k(\Omega)$ -/

section UnivariateAndBoundary

/-- The continuous extension of `deriv f` from `interior I` to `I`. -/
noncomputable def extDerivReal (I : Set ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  limUnder (𝓝[interior I] x) (deriv f)

theorem extDerivReal_def (I : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :
    extDerivReal I f x = limUnder (𝓝[interior I] x) (deriv f) := rfl

/-- A function $f \colon \mathbb{R} \to \mathbb{R}$ belongs to $C^1(I)$ if $I \subseteq
\overline{I^\circ}$, $f$ is continuous on $I$, and $f'$ on $I^\circ$ admits a continuous
extension $g$ to $I$. -/
def IsC1OnReal (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  I ⊆ closure (interior I) ∧ ContinuousOn f I ∧
    ∃ g : ℝ → ℝ, ContinuousOn g I ∧ ∀ x ∈ interior I, HasDerivAt f (g x) x

theorem isC1OnReal_def (I : Set ℝ) (f : ℝ → ℝ) :
    IsC1OnReal I f ↔ I ⊆ closure (interior I) ∧ ContinuousOn f I ∧
      ∃ g : ℝ → ℝ, ContinuousOn g I ∧ ∀ x ∈ interior I, HasDerivAt f (g x) x := Iff.rfl

theorem IsC1OnReal.subset_closure_interior {I : Set ℝ} {f : ℝ → ℝ} (hf : IsC1OnReal I f) :
    I ⊆ closure (interior I) := hf.1
theorem IsC1OnReal.continuousOn {I : Set ℝ} {f : ℝ → ℝ} (hf : IsC1OnReal I f) :
    ContinuousOn f I := hf.2.1

theorem extDerivReal_eq_of_continuousOn {I : Set ℝ} {f : ℝ → ℝ}
    (hdense : I ⊆ closure (interior I)) {g : ℝ → ℝ} (hg_cont : ContinuousOn g I)
    (hg_deriv : ∀ x ∈ interior I, HasDerivAt f (g x) x) {x : ℝ} (hx : x ∈ I) :
    extDerivReal I f x = g x := by
  have hne : (𝓝[interior I] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hdense hx)
  have htend_g : Tendsto g (𝓝[interior I] x) (𝓝 (g x)) :=
    (hg_cont x hx).mono_left (nhdsWithin_mono x interior_subset)
  have heq : deriv f =ᶠ[𝓝[interior I] x] g :=
    eventually_nhdsWithin_of_forall fun y hy ↦ (hg_deriv y hy).deriv
  exact (htend_g.congr' heq.symm).limUnder_eq

theorem IsC1OnReal.continuousOn_extDerivReal {I : Set ℝ} {f : ℝ → ℝ} (hf : IsC1OnReal I f) :
    ContinuousOn (extDerivReal I f) I := by
  obtain ⟨hdense, _, g, hg_cont, hg_deriv⟩ := hf
  exact hg_cont.congr fun _ hx ↦ extDerivReal_eq_of_continuousOn hdense hg_cont hg_deriv hx

theorem IsC1OnReal.extDerivReal_eq_deriv {I : Set ℝ} {f : ℝ → ℝ} (hf : IsC1OnReal I f)
    {x : ℝ} (hx : x ∈ interior I) : extDerivReal I f x = deriv f x := by
  obtain ⟨hdense, _, g, hg_cont, hg_deriv⟩ := hf
  exact (extDerivReal_eq_of_continuousOn hdense hg_cont hg_deriv (interior_subset hx)).trans
    (hg_deriv x hx).deriv.symm

theorem IsC1OnReal.hasDerivAt_extDerivReal {I : Set ℝ} {f : ℝ → ℝ} (hf : IsC1OnReal I f)
    {x : ℝ} (hx : x ∈ interior I) : HasDerivAt f (extDerivReal I f x) x := by
  obtain ⟨hdense, _, g, hg_cont, hg_deriv⟩ := hf
  rw [extDerivReal_eq_of_continuousOn hdense hg_cont hg_deriv (interior_subset hx)]
  exact hg_deriv x hx

theorem extDerivReal_congr {I : Set ℝ} {f₁ f₂ : ℝ → ℝ} (h : EqOn f₁ f₂ I) (x : ℝ) :
    extDerivReal I f₁ x = extDerivReal I f₂ x := by
  have heq : EqOn (deriv f₁) (deriv f₂) (interior I) := fun y hy ↦
    Filter.EventuallyEq.deriv_eq
      (eventually_of_mem (isOpen_interior.mem_nhds hy) fun _ ht ↦ h (interior_subset ht))
  exact congrArg Filter.lim (Filter.map_congr (eventually_nhdsWithin_of_forall heq))

theorem IsC1OnReal.congr {I : Set ℝ} {f₁ f₂ : ℝ → ℝ} (hf₁ : IsC1OnReal I f₁)
    (h : EqOn f₁ f₂ I) : IsC1OnReal I f₂ :=
  ⟨hf₁.subset_closure_interior, hf₁.continuousOn.congr (fun _ hx ↦ (h hx).symm),
    extDerivReal I f₁, hf₁.continuousOn_extDerivReal, fun _ hx ↦
      (hf₁.hasDerivAt_extDerivReal hx).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_interior.mem_nhds hx) fun _ ht ↦ (h (interior_subset ht)).symm)⟩

theorem extDerivReal_mono {I₁ I₂ : Set ℝ} {f : ℝ → ℝ} (hsub : I₁ ⊆ I₂) (hf : IsC1OnReal I₂ f)
    (hdense : I₁ ⊆ closure (interior I₁)) {x : ℝ} (hx : x ∈ I₁) :
    extDerivReal I₁ f x = extDerivReal I₂ f x :=
  extDerivReal_eq_of_continuousOn hdense (hf.continuousOn_extDerivReal.mono hsub)
    (fun _ hy ↦ hf.hasDerivAt_extDerivReal (interior_mono hsub hy)) hx

theorem IsC1OnReal.mono {I₁ I₂ : Set ℝ} {f : ℝ → ℝ} (hsub : I₁ ⊆ I₂) (hf : IsC1OnReal I₂ f)
    (hdense : I₁ ⊆ closure (interior I₁)) : IsC1OnReal I₁ f :=
  ⟨hdense, hf.continuousOn.mono hsub, extDerivReal I₂ f, hf.continuousOn_extDerivReal.mono hsub,
    fun _ hx ↦ hf.hasDerivAt_extDerivReal (interior_mono hsub hx)⟩

/-- **Univariate convex differentiability bridge**: if `I` is convex and `IsC1OnReal I f`, then
`f` has within-`I` derivative `extDerivReal I f x` at every point `x ∈ I`. -/
theorem hasDerivWithinAt_extDerivReal_of_convex {I : Set ℝ} (hconv : Convex ℝ I)
    {f : ℝ → ℝ} (hf : IsC1OnReal I f) {x : ℝ} (hx : x ∈ I) :
    HasDerivWithinAt f (extDerivReal I f x) I x := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨z₀, hz₀⟩ := closure_nonempty_iff.mp ⟨x, hf.subset_closure_interior hx⟩
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousWithinAt_iff.mp (hf.continuousOn_extDerivReal x hx) c hc
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ0), self_mem_nhdsWithin] with
    y hyB hyI
  have hyx_dist : dist y x < δ := Metric.mem_ball.mp hyB
  simpa [smul_eq_mul, mul_comm (y - x)] using
    convex_eps_limit hconv hx hyI hz₀ hf.continuousOn
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (extDerivReal I f x)) hyx_dist fun ε hε ↦ by
    have hε_le1 : ε ≤ 1 := (lt_of_lt_of_le hε.2 (min_le_left _ _)).le
    let xε := (1 - ε) * x + ε * z₀; let yε := (1 - ε) * y + ε * z₀
    obtain ⟨hxε_ball, hyε_ball⟩ := convex_endpoints_in_ball hyx_dist hε.1 hε.2
    have hseg_int : Set.uIcc xε yε ⊆ interior I := hconv.interior.ordConnected.uIcc_subset
      (convex_combo_mem_interior hconv hx hz₀ hε.1 hε_le1)
      (convex_combo_mem_interior hconv hyI hz₀ hε.1 hε_le1)
    have hseg_ball : Set.uIcc xε yε ⊆ Metric.ball x δ :=
      (convex_ball x δ).ordConnected.uIcc_subset hxε_ball hyε_ball
    let φ : ℝ → ℝ := fun t ↦ f t - extDerivReal I f x * t
    have hφ_deriv : ∀ z ∈ Set.uIcc xε yε,
        HasDerivWithinAt φ (extDerivReal I f z - extDerivReal I f x) (Set.uIcc xε yε) z :=
      fun z hz ↦ ((hf.hasDerivAt_extDerivReal (hseg_int hz)).fun_sub
        (by simpa using (hasDerivAt_id' z).const_mul (extDerivReal I f x))).hasDerivWithinAt
    have hmvt := (convex_uIcc xε yε).norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv
      (fun z hz ↦ (hδ (interior_subset (hseg_int hz)) (Metric.mem_ball.mp (hseg_ball hz))).le)
      Set.left_mem_uIcc Set.right_mem_uIcc
    have hyεxε : yε - xε = (1 - ε) * (y - x) := by dsimp [yε, xε]; ring
    have hφ_eq : φ yε - φ xε = f yε - f xε - (1 - ε) * ((y - x) * extDerivReal I f x) := by
      dsimp [φ]; linear_combination -extDerivReal I f x * hyεxε
    simpa [hφ_eq, hyεxε, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr hε_le1),
      smul_eq_mul, mul_comm (y - x)] using hmvt

theorem mem_diff_interior_iff_mem_frontier_of_isClosed {X : Type*} [TopologicalSpace X]
    {Ω : Set X} (hΩ : IsClosed Ω) {x : X} : x ∈ Ω \ interior Ω ↔ x ∈ frontier Ω := by
  rw [hΩ.frontier_eq]
theorem diff_interior_eq_frontier_of_isClosed {X : Type*} [TopologicalSpace X]
    {Ω : Set X} (hΩ : IsClosed Ω) : Ω \ interior Ω = frontier Ω := hΩ.frontier_eq.symm

/-- The space $C_0^0(\Omega)$ of continuous functions on a closed domain $\Omega$ vanishing on
the boundary $\partial\Omega$. -/
def IsC0ZeroOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  IsClosed Ω ∧ ContinuousOn f Ω ∧ ∀ x ∈ frontier Ω, f x = 0

/-- The space $C_0^1(\Omega)$ of $C^1(\Omega)$ functions on a closed domain $\Omega$ vanishing on
the boundary $\partial\Omega$. -/
def IsC0OneOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  IsClosed Ω ∧ IsC1On Ω f ∧ ∀ x ∈ frontier Ω, f x = 0

/-- Univariate boundary-vanishing $C_0^1(I)$ space on a closed subset $I \subseteq \mathbb{R}$. -/
def IsC0OneOnReal (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  IsClosed I ∧ IsC1OnReal I f ∧ ∀ x ∈ frontier I, f x = 0

theorem isC0ZeroOn_def {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsC0ZeroOn Ω f ↔ IsClosed Ω ∧ ContinuousOn f Ω ∧ ∀ x ∈ frontier Ω, f x = 0 := Iff.rfl
theorem isC0OneOn_def {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsC0OneOn Ω f ↔ IsClosed Ω ∧ IsC1On Ω f ∧ ∀ x ∈ frontier Ω, f x = 0 := Iff.rfl
theorem isC0OneOnReal_def (I : Set ℝ) (f : ℝ → ℝ) :
    IsC0OneOnReal I f ↔ IsClosed I ∧ IsC1OnReal I f ∧ ∀ x ∈ frontier I, f x = 0 := Iff.rfl

theorem IsC0OneOn.isC0ZeroOn {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IsC0OneOn Ω f) : IsC0ZeroOn Ω f :=
  ⟨hf.1, hf.2.1.continuousOn, hf.2.2⟩
theorem IsC0ZeroOn.eq_zero_of_mem_diff_interior {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IsC0ZeroOn Ω f)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω \ interior Ω) : f x = 0 :=
  hf.2.2 x ((mem_diff_interior_iff_mem_frontier_of_isClosed hf.1).mp hx)
theorem IsC0OneOn.eq_zero_of_mem_diff_interior {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IsC0OneOn Ω f)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω \ interior Ω) : f x = 0 :=
  hf.isC0ZeroOn.eq_zero_of_mem_diff_interior hx
theorem IsC0OneOnReal.eq_zero_of_mem_diff_interior {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsC0OneOnReal I f) {x : ℝ} (hx : x ∈ I \ interior I) : f x = 0 :=
  hf.2.2 x ((mem_diff_interior_iff_mem_frontier_of_isClosed hf.1).mp hx)

end UnivariateAndBoundary

/-! ### 2. Regularity, Arithmetic, and Chain-Rule Closure Laws -/

section ClosureAndComposition

private theorem isC1On_and_c1FDeriv_of_continuousOn_hasFDerivAt {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {L : EuclideanSpace ℝ (Fin N) → (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)}
    (hdense : Ω ⊆ closure (interior Ω)) (hf : ContinuousOn f Ω) (hL : ContinuousOn L Ω)
    (hfd : ∀ x ∈ interior Ω, HasFDerivAt f (L x) x) :
    IsC1On Ω f ∧ ∀ x ∈ Ω, c1FDeriv Ω f x = L x := by
  let g : Fin N → EuclideanSpace ℝ (Fin N) → ℝ := fun k z ↦ L z (EuclideanSpace.single k 1)
  have hg_cont : ∀ k, ContinuousOn (g k) Ω := fun k ↦
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).continuous).comp_continuousOn
      hL
  have hg_deriv : ∀ z ∈ interior Ω, ∀ k,
      HasDerivAt (fun t : ℝ ↦ f (z + EuclideanSpace.single k t)) (g k z) 0 := fun z hz k ↦ by
    have heq : (fun t : ℝ ↦ f (z + EuclideanSpace.single k t)) =
        (fun t : ℝ ↦ f (z + t • EuclideanSpace.single k (1 : ℝ))) :=
      funext fun t ↦ by rw [single_eq_smul]
    rw [heq]
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • EuclideanSpace.single k (1 : ℝ))
        (EuclideanSpace.single k 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add z
    have hfd_z : HasFDerivAt f (L z) (z + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by
      simpa using hfd z hz
    exact hfd_z.comp_hasDerivAt 0 hline
  refine ⟨⟨hdense, hf, g, hg_cont, hg_deriv⟩, fun x hx ↦ ?_⟩
  ext u; rw [c1FDeriv_apply]
  simp_rw [extPartialDeriv_eq_of_continuousOn hdense hg_cont hg_deriv hx, g]
  have hsum : (∑ k : Fin N, L x (EuclideanSpace.single k 1) * u k) =
      L x (∑ k : Fin N, u k • stdBasisVec k) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm, stdBasisVec_def]
  rw [hsum, sum_smul_stdBasisVec]

theorem isC1On_of_continuousOn_hasFDerivAt {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {L : EuclideanSpace ℝ (Fin N) → (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)}
    (hdense : Ω ⊆ closure (interior Ω)) (hf : ContinuousOn f Ω) (hL : ContinuousOn L Ω)
    (hfd : ∀ x ∈ interior Ω, HasFDerivAt f (L x) x) : IsC1On Ω f :=
  (isC1On_and_c1FDeriv_of_continuousOn_hasFDerivAt hdense hf hL hfd).1

theorem c1FDeriv_eq_of_continuousOn_hasFDerivAt {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {L : EuclideanSpace ℝ (Fin N) → (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)}
    (hdense : Ω ⊆ closure (interior Ω)) (hf : ContinuousOn f Ω) (hL : ContinuousOn L Ω)
    (hfd : ∀ x ∈ interior Ω, HasFDerivAt f (L x) x)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) : c1FDeriv Ω f x = L x :=
  (isC1On_and_c1FDeriv_of_continuousOn_hasFDerivAt hdense hf hL hfd).2 x hx

private theorem isC1OnReal_and_extDerivReal_of_continuousOn_hasDerivAt {I : Set ℝ} {f g : ℝ → ℝ}
    (hdense : I ⊆ closure (interior I)) (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (hd : ∀ x ∈ interior I, HasDerivAt f (g x) x) :
    IsC1OnReal I f ∧ ∀ x ∈ I, extDerivReal I f x = g x :=
  ⟨⟨hdense, hf, g, hg, hd⟩, fun _ hx ↦ extDerivReal_eq_of_continuousOn hdense hg hd hx⟩

theorem IsC1On.of_contDiffOn_open {N : ℕ} {U Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) (hsub : Ω ⊆ U) (hdense : Ω ⊆ closure (interior Ω))
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContDiffOn ℝ 1 f U) : IsC1On Ω f :=
  isC1On_of_continuousOn_hasFDerivAt hdense (hf.continuousOn.mono hsub)
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub)
    fun _ hx ↦ ((hf.differentiableOn (by simp) _ (hsub (interior_subset hx))).differentiableAt
      (hU.mem_nhds (hsub (interior_subset hx)))).hasFDerivAt

theorem c1FDeriv_eq_fderiv_of_contDiffOn_open {N : ℕ} {U Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) (hsub : Ω ⊆ U) (hdense : Ω ⊆ closure (interior Ω))
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContDiffOn ℝ 1 f U)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) : c1FDeriv Ω f x = fderiv ℝ f x :=
  c1FDeriv_eq_of_continuousOn_hasFDerivAt hdense (hf.continuousOn.mono hsub)
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub)
    (fun _ hy ↦ ((hf.differentiableOn (by simp) _ (hsub (interior_subset hy))).differentiableAt
      (hU.mem_nhds (hsub (interior_subset hy)))).hasFDerivAt) hx

theorem IsC1On.of_contDiff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hdense : Ω ⊆ closure (interior Ω)) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContDiff ℝ 1 f) : IsC1On Ω f :=
  IsC1On.of_contDiffOn_open isOpen_univ (Set.subset_univ Ω) hdense hf.contDiffOn

theorem c1FDeriv_eq_fderiv_of_contDiff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hdense : Ω ⊆ closure (interior Ω)) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContDiff ℝ 1 f) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    c1FDeriv Ω f x = fderiv ℝ f x :=
  c1FDeriv_eq_fderiv_of_contDiffOn_open isOpen_univ (Set.subset_univ Ω) hdense hf.contDiffOn hx

theorem IsC1On.const {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hdense : Ω ⊆ closure (interior Ω)) (c : ℝ) : IsC1On Ω (fun _ ↦ c) :=
  IsC1On.of_contDiff hdense contDiff_const

@[simp] theorem c1FDeriv_const {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hdense : Ω ⊆ closure (interior Ω)) (c : ℝ) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    c1FDeriv Ω (fun _ ↦ c) x = 0 := by
  rw [c1FDeriv_eq_fderiv_of_contDiff hdense contDiff_const hx, fderiv_const_apply]

theorem IsC1On.zero {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hdense : Ω ⊆ closure (interior Ω)) : IsC1On Ω 0 := IsC1On.const hdense 0

theorem IsC1On.add {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ} (hf₁ : IsC1On Ω f₁) (hf₂ : IsC1On Ω f₂) :
    IsC1On Ω (f₁ + f₂) :=
  isC1On_of_continuousOn_hasFDerivAt hf₁.subset_closure_interior
    (hf₁.continuousOn.add hf₂.continuousOn)
    (hf₁.continuousOn_c1FDeriv.add hf₂.continuousOn_c1FDeriv)
    fun _ hx ↦ (hasFDerivAt_c1FDeriv_of_isC1On_interior hf₁ hx).add
      (hasFDerivAt_c1FDeriv_of_isC1On_interior hf₂ hx)

theorem c1FDeriv_add {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ} (hf₁ : IsC1On Ω f₁) (hf₂ : IsC1On Ω f₂)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    c1FDeriv Ω (f₁ + f₂) x = c1FDeriv Ω f₁ x + c1FDeriv Ω f₂ x :=
  c1FDeriv_eq_of_continuousOn_hasFDerivAt hf₁.subset_closure_interior
    (hf₁.continuousOn.add hf₂.continuousOn)
    (hf₁.continuousOn_c1FDeriv.add hf₂.continuousOn_c1FDeriv)
    (fun _ hy ↦ (hasFDerivAt_c1FDeriv_of_isC1On_interior hf₁ hy).add
      (hasFDerivAt_c1FDeriv_of_isC1On_interior hf₂ hy)) hx

theorem extPartialDeriv_add {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ} (hf₁ : IsC1On Ω f₁) (hf₂ : IsC1On Ω f₂)
    (k : Fin N) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    extPartialDeriv Ω (f₁ + f₂) k x = extPartialDeriv Ω f₁ k x + extPartialDeriv Ω f₂ k x := by
  simpa using congrArg (fun L ↦ L (EuclideanSpace.single k 1)) (c1FDeriv_add hf₁ hf₂ hx)

theorem IsC1On.neg {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IsC1On Ω f) : IsC1On Ω (-f) :=
  isC1On_of_continuousOn_hasFDerivAt hf.subset_closure_interior hf.continuousOn.neg
    hf.continuousOn_c1FDeriv.neg fun _ hx ↦ (hasFDerivAt_c1FDeriv_of_isC1On_interior hf hx).neg

theorem c1FDeriv_neg {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IsC1On Ω f) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Ω) : c1FDeriv Ω (-f) x = -c1FDeriv Ω f x :=
  c1FDeriv_eq_of_continuousOn_hasFDerivAt hf.subset_closure_interior hf.continuousOn.neg
    hf.continuousOn_c1FDeriv.neg
    (fun _ hy ↦ (hasFDerivAt_c1FDeriv_of_isC1On_interior hf hy).neg) hx

theorem IsC1On.sub {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ} (hf₁ : IsC1On Ω f₁) (hf₂ : IsC1On Ω f₂) :
    IsC1On Ω (f₁ - f₂) := by simpa [sub_eq_add_neg] using hf₁.add hf₂.neg

theorem c1FDeriv_sub {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ} (hf₁ : IsC1On Ω f₁) (hf₂ : IsC1On Ω f₂)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    c1FDeriv Ω (f₁ - f₂) x = c1FDeriv Ω f₁ x - c1FDeriv Ω f₂ x := by
  rw [sub_eq_add_neg, c1FDeriv_add hf₁ hf₂.neg hx, c1FDeriv_neg hf₂ hx, sub_eq_add_neg]

theorem IsC1On.smul {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (c : ℝ)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IsC1On Ω f) : IsC1On Ω (c • f) :=
  isC1On_of_continuousOn_hasFDerivAt hf.subset_closure_interior
    (continuousOn_const.mul hf.continuousOn) (hf.continuousOn_c1FDeriv.const_smul c)
    fun _ hx ↦ (hasFDerivAt_c1FDeriv_of_isC1On_interior hf hx).const_smul c

theorem c1FDeriv_smul {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (c : ℝ)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IsC1On Ω f) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Ω) : c1FDeriv Ω (c • f) x = c • c1FDeriv Ω f x :=
  c1FDeriv_eq_of_continuousOn_hasFDerivAt hf.subset_closure_interior
    (continuousOn_const.mul hf.continuousOn) (hf.continuousOn_c1FDeriv.const_smul c)
    (fun _ hy ↦ (hasFDerivAt_c1FDeriv_of_isC1On_interior hf hy).const_smul c) hx

theorem IsC1On.mul {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ} (hf₁ : IsC1On Ω f₁) (hf₂ : IsC1On Ω f₂) :
    IsC1On Ω (f₁ * f₂) :=
  isC1On_of_continuousOn_hasFDerivAt hf₁.subset_closure_interior
    (hf₁.continuousOn.mul hf₂.continuousOn)
    ((hf₁.continuousOn.smul hf₂.continuousOn_c1FDeriv).add
      (hf₂.continuousOn.smul hf₁.continuousOn_c1FDeriv))
    fun _ hx ↦ (hasFDerivAt_c1FDeriv_of_isC1On_interior hf₁ hx).mul
      (hasFDerivAt_c1FDeriv_of_isC1On_interior hf₂ hx)

theorem c1FDeriv_mul {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ} (hf₁ : IsC1On Ω f₁) (hf₂ : IsC1On Ω f₂)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    c1FDeriv Ω (f₁ * f₂) x = f₁ x • c1FDeriv Ω f₂ x + f₂ x • c1FDeriv Ω f₁ x :=
  c1FDeriv_eq_of_continuousOn_hasFDerivAt hf₁.subset_closure_interior
    (hf₁.continuousOn.mul hf₂.continuousOn)
    ((hf₁.continuousOn.smul hf₂.continuousOn_c1FDeriv).add
      (hf₂.continuousOn.smul hf₁.continuousOn_c1FDeriv))
    (fun _ hy ↦ (hasFDerivAt_c1FDeriv_of_isC1On_interior hf₁ hy).mul
      (hasFDerivAt_c1FDeriv_of_isC1On_interior hf₂ hy)) hx

theorem extPartialDeriv_mul {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ} (hf₁ : IsC1On Ω f₁) (hf₂ : IsC1On Ω f₂)
    (k : Fin N) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    extPartialDeriv Ω (f₁ * f₂) k x =
      f₁ x * extPartialDeriv Ω f₂ k x + f₂ x * extPartialDeriv Ω f₁ k x := by
  simpa [smul_eq_mul] using
    congrArg (fun L ↦ L (EuclideanSpace.single k 1)) (c1FDeriv_mul hf₁ hf₂ hx)

theorem IsC1On.sum {N : ℕ} {ι : Type*} (s : Finset ι) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hdense : Ω ⊆ closure (interior Ω)) (f : ι → EuclideanSpace ℝ (Fin N) → ℝ)
    (hf : ∀ i ∈ s, IsC1On Ω (f i)) : IsC1On Ω (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsC1On.zero hdense
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem c1FDeriv_sum {N : ℕ} {ι : Type*} (s : Finset ι) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hdense : Ω ⊆ closure (interior Ω)) (f : ι → EuclideanSpace ℝ (Fin N) → ℝ)
    (hf : ∀ i ∈ s, IsC1On Ω (f i)) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    c1FDeriv Ω (∑ i ∈ s, f i) x = ∑ i ∈ s, c1FDeriv Ω (f i) x := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact c1FDeriv_const hdense 0 hx
  | @insert a s ha ih =>
    have hf_s : ∀ i ∈ s, IsC1On Ω (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      c1FDeriv_add (hf a (Finset.mem_insert_self a s)) (IsC1On.sum s hdense f hf_s) hx, ih hf_s]

theorem IsC0ZeroOn.zero {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsClosed Ω) :
    IsC0ZeroOn Ω 0 := ⟨hΩ, continuousOn_const, fun _ _ ↦ rfl⟩
theorem IsC0ZeroOn.add {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ} (hf₁ : IsC0ZeroOn Ω f₁) (hf₂ : IsC0ZeroOn Ω f₂) :
    IsC0ZeroOn Ω (f₁ + f₂) :=
  ⟨hf₁.1, hf₁.2.1.add hf₂.2.1, fun x hx ↦ by simp [hf₁.2.2 x hx, hf₂.2.2 x hx]⟩
theorem IsC0ZeroOn.neg {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IsC0ZeroOn Ω f) : IsC0ZeroOn Ω (-f) :=
  ⟨hf.1, hf.2.1.neg, fun x hx ↦ by simp [hf.2.2 x hx]⟩
theorem IsC0ZeroOn.sub {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ} (hf₁ : IsC0ZeroOn Ω f₁) (hf₂ : IsC0ZeroOn Ω f₂) :
    IsC0ZeroOn Ω (f₁ - f₂) := by simpa [sub_eq_add_neg] using hf₁.add hf₂.neg
theorem IsC0ZeroOn.smul {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (c : ℝ)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IsC0ZeroOn Ω f) : IsC0ZeroOn Ω (c • f) :=
  ⟨hf.1, continuousOn_const.mul hf.2.1, fun x hx ↦ by simp [hf.2.2 x hx]⟩
theorem IsC0ZeroOn.mul {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ} (hf₁ : IsC0ZeroOn Ω f₁) (hf₂ : IsC0ZeroOn Ω f₂) :
    IsC0ZeroOn Ω (f₁ * f₂) :=
  ⟨hf₁.1, hf₁.2.1.mul hf₂.2.1, fun x hx ↦ by simp [hf₁.2.2 x hx]⟩
theorem IsC0ZeroOn.sum {N : ℕ} {ι : Type*} (s : Finset ι) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsClosed Ω) (f : ι → EuclideanSpace ℝ (Fin N) → ℝ) (hf : ∀ i ∈ s, IsC0ZeroOn Ω (f i)) :
    IsC0ZeroOn Ω (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsC0ZeroOn.zero hΩ
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem IsC0OneOn.zero {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsClosed Ω)
    (hdense : Ω ⊆ closure (interior Ω)) : IsC0OneOn Ω 0 := ⟨hΩ, IsC1On.zero hdense, fun _ _ ↦ rfl⟩
theorem IsC0OneOn.add {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ} (hf₁ : IsC0OneOn Ω f₁) (hf₂ : IsC0OneOn Ω f₂) :
    IsC0OneOn Ω (f₁ + f₂) :=
  ⟨hf₁.1, hf₁.2.1.add hf₂.2.1, fun x hx ↦ by simp [hf₁.2.2 x hx, hf₂.2.2 x hx]⟩
theorem IsC0OneOn.neg {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IsC0OneOn Ω f) : IsC0OneOn Ω (-f) :=
  ⟨hf.1, hf.2.1.neg, fun x hx ↦ by simp [hf.2.2 x hx]⟩
theorem IsC0OneOn.sub {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ} (hf₁ : IsC0OneOn Ω f₁) (hf₂ : IsC0OneOn Ω f₂) :
    IsC0OneOn Ω (f₁ - f₂) := by simpa [sub_eq_add_neg] using hf₁.add hf₂.neg
theorem IsC0OneOn.smul {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (c : ℝ)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IsC0OneOn Ω f) : IsC0OneOn Ω (c • f) :=
  ⟨hf.1, hf.2.1.smul c, fun x hx ↦ by simp [hf.2.2 x hx]⟩
theorem IsC0OneOn.mul {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ} (hf₁ : IsC0OneOn Ω f₁) (hf₂ : IsC0OneOn Ω f₂) :
    IsC0OneOn Ω (f₁ * f₂) :=
  ⟨hf₁.1, hf₁.2.1.mul hf₂.2.1, fun x hx ↦ by simp [hf₁.2.2 x hx]⟩
theorem IsC0OneOn.sum {N : ℕ} {ι : Type*} (s : Finset ι) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsClosed Ω) (hdense : Ω ⊆ closure (interior Ω))
    (f : ι → EuclideanSpace ℝ (Fin N) → ℝ) (hf : ∀ i ∈ s, IsC0OneOn Ω (f i)) :
    IsC0OneOn Ω (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsC0OneOn.zero hΩ hdense
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem isC1OnReal_contDiffOn_aux {U I : Set ℝ} (hU : IsOpen U) (hsub : I ⊆ U)
    (hdense : I ⊆ closure (interior I)) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    IsC1OnReal I f ∧ ∀ x ∈ I, extDerivReal I f x = deriv f x :=
  isC1OnReal_and_extDerivReal_of_continuousOn_hasDerivAt hdense (hf.continuousOn.mono hsub)
    (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen hU le_rfl)).congr (fun _ _ ↦ rfl) |>.mono hsub)
    fun x hx ↦ ((hf.differentiableOn (by simp) x (hsub (interior_subset hx))).differentiableAt
      (hU.mem_nhds (hsub (interior_subset hx)))).hasDerivAt

theorem IsC1OnReal.of_contDiffOn_open {U I : Set ℝ} (hU : IsOpen U) (hsub : I ⊆ U)
    (hdense : I ⊆ closure (interior I)) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f U) : IsC1OnReal I f :=
  (isC1OnReal_contDiffOn_aux hU hsub hdense hf).1
theorem extDerivReal_eq_deriv_of_contDiffOn_open {U I : Set ℝ} (hU : IsOpen U) (hsub : I ⊆ U)
    (hdense : I ⊆ closure (interior I)) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f U)
    {x : ℝ} (hx : x ∈ I) : extDerivReal I f x = deriv f x :=
  (isC1OnReal_contDiffOn_aux hU hsub hdense hf).2 x hx
theorem IsC1OnReal.of_contDiff {I : Set ℝ} (hdense : I ⊆ closure (interior I))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) : IsC1OnReal I f :=
  IsC1OnReal.of_contDiffOn_open isOpen_univ (Set.subset_univ I) hdense hf.contDiffOn
theorem extDerivReal_eq_deriv_of_contDiff {I : Set ℝ} (hdense : I ⊆ closure (interior I))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {x : ℝ} (hx : x ∈ I) :
    extDerivReal I f x = deriv f x :=
  extDerivReal_eq_deriv_of_contDiffOn_open isOpen_univ (Set.subset_univ I) hdense hf.contDiffOn hx
theorem IsC1OnReal.const {I : Set ℝ} (hdense : I ⊆ closure (interior I)) (c : ℝ) :
    IsC1OnReal I (fun _ ↦ c) := IsC1OnReal.of_contDiff hdense contDiff_const
@[simp] theorem extDerivReal_const {I : Set ℝ} (hdense : I ⊆ closure (interior I)) (c x : ℝ)
    (hx : x ∈ I) : extDerivReal I (fun _ ↦ c) x = 0 := by
  rw [extDerivReal_eq_deriv_of_contDiff hdense contDiff_const hx, deriv_const]
theorem IsC1OnReal.id {I : Set ℝ} (hdense : I ⊆ closure (interior I)) : IsC1OnReal I id :=
  IsC1OnReal.of_contDiff hdense contDiff_id
theorem IsC1OnReal.zero {I : Set ℝ} (hdense : I ⊆ closure (interior I)) : IsC1OnReal I 0 :=
  IsC1OnReal.const hdense 0

theorem IsC1OnReal.add {I : Set ℝ} {f₁ f₂ : ℝ → ℝ} (hf₁ : IsC1OnReal I f₁)
    (hf₂ : IsC1OnReal I f₂) : IsC1OnReal I (f₁ + f₂) :=
  ⟨hf₁.subset_closure_interior, hf₁.continuousOn.add hf₂.continuousOn,
    extDerivReal I f₁ + extDerivReal I f₂,
    hf₁.continuousOn_extDerivReal.add hf₂.continuousOn_extDerivReal,
    fun _ hx ↦ (hf₁.hasDerivAt_extDerivReal hx).add (hf₂.hasDerivAt_extDerivReal hx)⟩
theorem extDerivReal_add {I : Set ℝ} {f₁ f₂ : ℝ → ℝ} (hf₁ : IsC1OnReal I f₁)
    (hf₂ : IsC1OnReal I f₂) {x : ℝ} (hx : x ∈ I) :
    extDerivReal I (f₁ + f₂) x = extDerivReal I f₁ x + extDerivReal I f₂ x :=
  extDerivReal_eq_of_continuousOn hf₁.subset_closure_interior
    (hf₁.continuousOn_extDerivReal.add hf₂.continuousOn_extDerivReal)
    (fun _ hy ↦ (hf₁.hasDerivAt_extDerivReal hy).add (hf₂.hasDerivAt_extDerivReal hy)) hx
theorem IsC1OnReal.neg {I : Set ℝ} {f : ℝ → ℝ} (hf : IsC1OnReal I f) : IsC1OnReal I (-f) :=
  ⟨hf.subset_closure_interior, hf.continuousOn.neg, -extDerivReal I f,
    hf.continuousOn_extDerivReal.neg, fun _ hx ↦ (hf.hasDerivAt_extDerivReal hx).neg⟩
theorem extDerivReal_neg {I : Set ℝ} {f : ℝ → ℝ} (hf : IsC1OnReal I f) {x : ℝ} (hx : x ∈ I) :
    extDerivReal I (-f) x = -extDerivReal I f x :=
  extDerivReal_eq_of_continuousOn hf.subset_closure_interior hf.continuousOn_extDerivReal.neg
    (fun _ hy ↦ (hf.hasDerivAt_extDerivReal hy).neg) hx
theorem IsC1OnReal.sub {I : Set ℝ} {f₁ f₂ : ℝ → ℝ} (hf₁ : IsC1OnReal I f₁)
    (hf₂ : IsC1OnReal I f₂) : IsC1OnReal I (f₁ - f₂) := by
  simpa [sub_eq_add_neg] using hf₁.add hf₂.neg
theorem extDerivReal_sub {I : Set ℝ} {f₁ f₂ : ℝ → ℝ} (hf₁ : IsC1OnReal I f₁)
    (hf₂ : IsC1OnReal I f₂) {x : ℝ} (hx : x ∈ I) :
    extDerivReal I (f₁ - f₂) x = extDerivReal I f₁ x - extDerivReal I f₂ x := by
  rw [sub_eq_add_neg, extDerivReal_add hf₁ hf₂.neg hx, extDerivReal_neg hf₂ hx, sub_eq_add_neg]
theorem IsC1OnReal.smul {I : Set ℝ} (c : ℝ) {f : ℝ → ℝ} (hf : IsC1OnReal I f) :
    IsC1OnReal I (c • f) :=
  ⟨hf.subset_closure_interior, continuousOn_const.mul hf.continuousOn, c • extDerivReal I f,
    continuousOn_const.mul hf.continuousOn_extDerivReal,
    fun _ hx ↦ (hf.hasDerivAt_extDerivReal hx).const_smul c⟩
theorem extDerivReal_smul {I : Set ℝ} (c : ℝ) {f : ℝ → ℝ} (hf : IsC1OnReal I f) {x : ℝ}
    (hx : x ∈ I) : extDerivReal I (c • f) x = c * extDerivReal I f x :=
  extDerivReal_eq_of_continuousOn hf.subset_closure_interior
    (continuousOn_const.mul hf.continuousOn_extDerivReal)
    (fun _ hy ↦ (hf.hasDerivAt_extDerivReal hy).const_smul c) hx
theorem IsC1OnReal.mul {I : Set ℝ} {f₁ f₂ : ℝ → ℝ} (hf₁ : IsC1OnReal I f₁)
    (hf₂ : IsC1OnReal I f₂) : IsC1OnReal I (f₁ * f₂) :=
  ⟨hf₁.subset_closure_interior, hf₁.continuousOn.mul hf₂.continuousOn,
    fun x ↦ extDerivReal I f₁ x * f₂ x + f₁ x * extDerivReal I f₂ x,
    (hf₁.continuousOn_extDerivReal.mul hf₂.continuousOn).add
      (hf₁.continuousOn.mul hf₂.continuousOn_extDerivReal),
    fun _ hx ↦ (hf₁.hasDerivAt_extDerivReal hx).mul (hf₂.hasDerivAt_extDerivReal hx)⟩
theorem extDerivReal_mul {I : Set ℝ} {f₁ f₂ : ℝ → ℝ} (hf₁ : IsC1OnReal I f₁)
    (hf₂ : IsC1OnReal I f₂) {x : ℝ} (hx : x ∈ I) :
    extDerivReal I (f₁ * f₂) x = extDerivReal I f₁ x * f₂ x + f₁ x * extDerivReal I f₂ x :=
  extDerivReal_eq_of_continuousOn hf₁.subset_closure_interior
    ((hf₁.continuousOn_extDerivReal.mul hf₂.continuousOn).add
      (hf₁.continuousOn.mul hf₂.continuousOn_extDerivReal))
    (fun _ hy ↦ (hf₁.hasDerivAt_extDerivReal hy).mul (hf₂.hasDerivAt_extDerivReal hy)) hx
theorem IsC1OnReal.sum {ι : Type*} (s : Finset ι) {I : Set ℝ} (hdense : I ⊆ closure (interior I))
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IsC1OnReal I (f i)) : IsC1OnReal I (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsC1OnReal.zero hdense
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem isC1OnReal_comp_aux {I J : Set ℝ} {g h : ℝ → ℝ} (hg : IsC1OnReal J g)
    (hh : IsC1OnReal I h) (hmap : MapsTo h I J)
    (hd : ∀ x ∈ interior I, HasDerivAt (g ∘ h) (extDerivReal J g (h x) * extDerivReal I h x) x) :
    IsC1OnReal I (g ∘ h) ∧
      ∀ x ∈ I, extDerivReal I (g ∘ h) x = extDerivReal J g (h x) * extDerivReal I h x :=
  isC1OnReal_and_extDerivReal_of_continuousOn_hasDerivAt hh.subset_closure_interior
    (hg.continuousOn.comp hh.continuousOn hmap)
    ((hg.continuousOn_extDerivReal.comp hh.continuousOn hmap).mul hh.continuousOn_extDerivReal) hd

theorem IsC1OnReal.comp {I J : Set ℝ} {g h : ℝ → ℝ} (hg : IsC1OnReal J g) (hh : IsC1OnReal I h)
    (hmap : MapsTo h I J) (hmap_int : MapsTo h (interior I) (interior J)) :
    IsC1OnReal I (g ∘ h) :=
  (isC1OnReal_comp_aux hg hh hmap
    fun x hx ↦ (hg.hasDerivAt_extDerivReal (hmap_int hx)).comp x (hh.hasDerivAt_extDerivReal hx)).1
theorem extDerivReal_comp {I J : Set ℝ} {g h : ℝ → ℝ} (hg : IsC1OnReal J g)
    (hh : IsC1OnReal I h) (hmap : MapsTo h I J)
    (hmap_int : MapsTo h (interior I) (interior J)) {x : ℝ} (hx : x ∈ I) :
    extDerivReal I (g ∘ h) x = extDerivReal J g (h x) * extDerivReal I h x :=
  (isC1OnReal_comp_aux hg hh hmap
    fun y hy ↦ (hg.hasDerivAt_extDerivReal (hmap_int hy)).comp y (hh.hasDerivAt_extDerivReal hy)).2
      x hx
theorem IsC1OnReal.comp_of_convex {I J : Set ℝ} (hJ : Convex ℝ J) {g h : ℝ → ℝ}
    (hg : IsC1OnReal J g) (hh : IsC1OnReal I h) (hmap : MapsTo h I J) : IsC1OnReal I (g ∘ h) :=
  (isC1OnReal_comp_aux hg hh hmap fun x hx ↦
    ((hasDerivWithinAt_extDerivReal_of_convex hJ hg (hmap (interior_subset hx))).comp x
      (hh.hasDerivAt_extDerivReal hx).hasDerivWithinAt
      (fun _ hy ↦ hmap (interior_subset hy))).hasDerivAt (isOpen_interior.mem_nhds hx)).1
theorem extDerivReal_comp_of_convex {I J : Set ℝ} (hJ : Convex ℝ J) {g h : ℝ → ℝ}
    (hg : IsC1OnReal J g) (hh : IsC1OnReal I h) (hmap : MapsTo h I J) {x : ℝ} (hx : x ∈ I) :
    extDerivReal I (g ∘ h) x = extDerivReal J g (h x) * extDerivReal I h x :=
  (isC1OnReal_comp_aux hg hh hmap fun y hy ↦
    ((hasDerivWithinAt_extDerivReal_of_convex hJ hg (hmap (interior_subset hy))).comp y
      (hh.hasDerivAt_extDerivReal hy).hasDerivWithinAt
      (fun _ hz ↦ hmap (interior_subset hz))).hasDerivAt (isOpen_interior.mem_nhds hy)).2 x hx

private theorem affine_continuous {K M : ℕ}
    (A : EuclideanSpace ℝ (Fin K) →ᵃ[ℝ] EuclideanSpace ℝ (Fin M)) : Continuous A := by
  have heq : (A : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin M)) =
      fun x ↦ A.linear.toContinuousLinearMap x + A 0 := funext fun x ↦ by
    change A x = A.linear x + A 0
    have h := A.map_vadd 0 x
    simpa only [vadd_eq_add, add_zero] using h
  rw [heq]; exact A.linear.toContinuousLinearMap.continuous.add continuous_const

private theorem affine_hasFDerivAt {K M : ℕ}
    (A : EuclideanSpace ℝ (Fin K) →ᵃ[ℝ] EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin K)) : HasFDerivAt A A.linear.toContinuousLinearMap x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hz : (fun h ↦ A (x + h) - A x - A.linear.toContinuousLinearMap h) = 0 := funext fun h ↦ by
    have hadd : A (x + h) = A.linear h + A x := by
      rw [add_comm x h]; exact A.map_vadd x h
    simp [hadd]
  rw [hz]; exact Asymptotics.isLittleO_zero _ _

private theorem isC1On_comp_affine_aux {K M : ℕ} {S : Set (EuclideanSpace ℝ (Fin K))}
    {Ω : Set (EuclideanSpace ℝ (Fin M))} {h : EuclideanSpace ℝ (Fin M) → ℝ}
    (hh : IsC1On Ω h) (hdense : S ⊆ closure (interior S))
    (A : EuclideanSpace ℝ (Fin K) →ᵃ[ℝ] EuclideanSpace ℝ (Fin M)) (hmap : MapsTo A S Ω)
    (hfd : ∀ x ∈ interior S,
      HasFDerivAt (h ∘ A) ((c1FDeriv Ω h (A x)).comp A.linear.toContinuousLinearMap) x) :
    IsC1On S (h ∘ A) ∧ ∀ x ∈ S,
      c1FDeriv S (h ∘ A) x = (c1FDeriv Ω h (A x)).comp A.linear.toContinuousLinearMap :=
  isC1On_and_c1FDeriv_of_continuousOn_hasFDerivAt hdense
    (hh.continuousOn.comp (affine_continuous A).continuousOn hmap)
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin K)) (EuclideanSpace ℝ (Fin M)) ℝ
      |>.flip A.linear.toContinuousLinearMap).continuous.comp_continuousOn
      (hh.continuousOn_c1FDeriv.comp (affine_continuous A).continuousOn hmap)) hfd

/-- **Affine chain rule**: composing `h ∈ IsC1On Ω` with an affine map `A : ℝ^K →ᵃ[ℝ] ℝ^M`
mapping `S` to `Ω` and `interior S` to `interior Ω` gives `IsC1On S (h ∘ A)`. -/
theorem IsC1On.comp_affine {K M : ℕ} {S : Set (EuclideanSpace ℝ (Fin K))}
    {Ω : Set (EuclideanSpace ℝ (Fin M))} {h : EuclideanSpace ℝ (Fin M) → ℝ}
    (hh : IsC1On Ω h) (hdense : S ⊆ closure (interior S))
    (A : EuclideanSpace ℝ (Fin K) →ᵃ[ℝ] EuclideanSpace ℝ (Fin M))
    (hmap : MapsTo A S Ω) (hmap_int : MapsTo A (interior S) (interior Ω)) :
    IsC1On S (h ∘ A) :=
  (isC1On_comp_affine_aux hh hdense A hmap fun x hx ↦
    (hasFDerivAt_c1FDeriv_of_isC1On_interior hh (hmap_int hx)).comp x (affine_hasFDerivAt A x)).1

theorem c1FDeriv_comp_affine {K M : ℕ} {S : Set (EuclideanSpace ℝ (Fin K))}
    {Ω : Set (EuclideanSpace ℝ (Fin M))} {h : EuclideanSpace ℝ (Fin M) → ℝ}
    (hh : IsC1On Ω h) (hdense : S ⊆ closure (interior S))
    (A : EuclideanSpace ℝ (Fin K) →ᵃ[ℝ] EuclideanSpace ℝ (Fin M))
    (hmap : MapsTo A S Ω) (hmap_int : MapsTo A (interior S) (interior Ω))
    {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ S) (v : EuclideanSpace ℝ (Fin K)) :
    c1FDeriv S (h ∘ A) x v = c1FDeriv Ω h (A x) (A.linear v) := by
  have heq := (isC1On_comp_affine_aux hh hdense A hmap fun y hy ↦
    (hasFDerivAt_c1FDeriv_of_isC1On_interior hh (hmap_int hy)).comp y
      (affine_hasFDerivAt A y)).2 x hx
  simpa using congrArg (fun L ↦ L v) heq

theorem extPartialDeriv_comp_affine {K M : ℕ} {S : Set (EuclideanSpace ℝ (Fin K))}
    {Ω : Set (EuclideanSpace ℝ (Fin M))} {h : EuclideanSpace ℝ (Fin M) → ℝ}
    (hh : IsC1On Ω h) (hdense : S ⊆ closure (interior S))
    (A : EuclideanSpace ℝ (Fin K) →ᵃ[ℝ] EuclideanSpace ℝ (Fin M))
    (hmap : MapsTo A S Ω) (hmap_int : MapsTo A (interior S) (interior Ω))
    (q : Fin K) {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ S) :
    extPartialDeriv S (h ∘ A) q x =
      ∑ p : Fin M, extPartialDeriv Ω h p (A x) * (A.linear (EuclideanSpace.single q 1) p) := by
  rw [← c1FDeriv_single S (h ∘ A) x q,
    c1FDeriv_comp_affine hh hdense A hmap hmap_int hx (EuclideanSpace.single q 1), c1FDeriv_apply]

/-- **Convex affine chain rule**: when `Ω` is convex, `hmap : MapsTo A S Ω` alone suffices
without requiring `MapsTo A (interior S) (interior Ω)`. -/
theorem IsC1On.comp_affine_of_convex {K M : ℕ} {S : Set (EuclideanSpace ℝ (Fin K))}
    {Ω : Set (EuclideanSpace ℝ (Fin M))} (hconv : Convex ℝ Ω)
    {h : EuclideanSpace ℝ (Fin M) → ℝ} (hh : IsC1On Ω h) (hdense : S ⊆ closure (interior S))
    (A : EuclideanSpace ℝ (Fin K) →ᵃ[ℝ] EuclideanSpace ℝ (Fin M)) (hmap : MapsTo A S Ω) :
    IsC1On S (h ∘ A) :=
  (isC1On_comp_affine_aux hh hdense A hmap fun x hx ↦
    ((hasFDerivWithinAt_c1FDeriv_of_convex hconv hh (hmap (interior_subset hx))).comp x
      (affine_hasFDerivAt A x).hasFDerivWithinAt
      (fun _ hy ↦ hmap (interior_subset hy))).hasFDerivAt (isOpen_interior.mem_nhds hx)).1

theorem c1FDeriv_comp_affine_of_convex {K M : ℕ} {S : Set (EuclideanSpace ℝ (Fin K))}
    {Ω : Set (EuclideanSpace ℝ (Fin M))} (hconv : Convex ℝ Ω)
    {h : EuclideanSpace ℝ (Fin M) → ℝ} (hh : IsC1On Ω h) (hdense : S ⊆ closure (interior S))
    (A : EuclideanSpace ℝ (Fin K) →ᵃ[ℝ] EuclideanSpace ℝ (Fin M)) (hmap : MapsTo A S Ω)
    {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ S) (v : EuclideanSpace ℝ (Fin K)) :
    c1FDeriv S (h ∘ A) x v = c1FDeriv Ω h (A x) (A.linear v) := by
  have heq := (isC1On_comp_affine_aux hh hdense A hmap fun y hy ↦
    ((hasFDerivWithinAt_c1FDeriv_of_convex hconv hh (hmap (interior_subset hy))).comp y
      (affine_hasFDerivAt A y).hasFDerivWithinAt
      (fun _ hz ↦ hmap (interior_subset hz))).hasFDerivAt (isOpen_interior.mem_nhds hy)).2 x hx
  simpa using congrArg (fun L ↦ L v) heq

theorem extPartialDeriv_comp_affine_of_convex {K M : ℕ} {S : Set (EuclideanSpace ℝ (Fin K))}
    {Ω : Set (EuclideanSpace ℝ (Fin M))} (hconv : Convex ℝ Ω)
    {h : EuclideanSpace ℝ (Fin M) → ℝ} (hh : IsC1On Ω h) (hdense : S ⊆ closure (interior S))
    (A : EuclideanSpace ℝ (Fin K) →ᵃ[ℝ] EuclideanSpace ℝ (Fin M)) (hmap : MapsTo A S Ω)
    (q : Fin K) {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ S) :
    extPartialDeriv S (h ∘ A) q x =
      ∑ p : Fin M, extPartialDeriv Ω h p (A x) * (A.linear (EuclideanSpace.single q 1) p) := by
  rw [← c1FDeriv_single S (h ∘ A) x q,
    c1FDeriv_comp_affine_of_convex hconv hh hdense A hmap hx (EuclideanSpace.single q 1),
    c1FDeriv_apply]

private theorem realAffine_eq {M : ℕ} (γ : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin M)) :
    (γ : ℝ → EuclideanSpace ℝ (Fin M)) = fun t ↦ t • γ.linear 1 + γ 0 := funext fun t ↦ by
  have hlin : γ.linear t = t • γ.linear 1 := by
    simpa [smul_eq_mul] using map_smul γ.linear t (1 : ℝ)
  have hv : γ t = γ.linear t + γ 0 := by
    have h := γ.map_vadd 0 t
    simpa only [vadd_eq_add, add_zero] using h
  rw [hv, hlin]

private theorem realAffine_continuous {M : ℕ} (γ : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin M)) :
    Continuous γ := by
  rw [realAffine_eq γ]; exact (continuous_id.smul continuous_const).add continuous_const

private theorem realAffine_hasDerivAt {M : ℕ} (γ : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin M)) (t : ℝ) :
    HasDerivAt γ (γ.linear 1) t := by
  rw [realAffine_eq γ]; simpa using ((hasDerivAt_id t).smul_const (γ.linear 1)).add_const (γ 0)

private theorem comp_affine_real_aux {M : ℕ} {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin M))}
    {h : EuclideanSpace ℝ (Fin M) → ℝ} (hh : IsC1On Ω h) (hdense : I ⊆ closure (interior I))
    (γ : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin M)) (hmap : MapsTo γ I Ω)
    (hd : ∀ t ∈ interior I, HasDerivAt (h ∘ γ) (c1FDeriv Ω h (γ t) (γ.linear 1)) t) :
    IsC1OnReal I (h ∘ γ) ∧ ∀ t ∈ I, extDerivReal I (h ∘ γ) t = c1FDeriv Ω h (γ t) (γ.linear 1) :=
  isC1OnReal_and_extDerivReal_of_continuousOn_hasDerivAt hdense
    (hh.continuousOn.comp (realAffine_continuous γ).continuousOn hmap)
    (((ContinuousLinearMap.apply ℝ ℝ (γ.linear 1)).continuous).comp_continuousOn
      (hh.continuousOn_c1FDeriv.comp (realAffine_continuous γ).continuousOn hmap)) hd

/-- Composing `h ∈ IsC1On Ω` with a 1D affine curve `γ : ℝ →ᵃ[ℝ] ℝ^M` on a convex target `Ω`. -/
theorem IsC1On.comp_affine_real_of_convex {M : ℕ} {I : Set ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin M))} (hconv : Convex ℝ Ω)
    {h : EuclideanSpace ℝ (Fin M) → ℝ} (hh : IsC1On Ω h) (hdense : I ⊆ closure (interior I))
    (γ : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin M)) (hmap : MapsTo γ I Ω) : IsC1OnReal I (h ∘ γ) :=
  (comp_affine_real_aux hh hdense γ hmap fun t ht ↦
    ((hasFDerivWithinAt_c1FDeriv_of_convex hconv hh
      (hmap (interior_subset ht))).comp_hasDerivWithinAt t
      (realAffine_hasDerivAt γ t).hasDerivWithinAt
      (fun _ hs ↦ hmap (interior_subset hs))).hasDerivAt (isOpen_interior.mem_nhds ht)).1

theorem extDerivReal_comp_affine_real_of_convex {M : ℕ} {I : Set ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin M))} (hconv : Convex ℝ Ω)
    {h : EuclideanSpace ℝ (Fin M) → ℝ} (hh : IsC1On Ω h) (hdense : I ⊆ closure (interior I))
    (γ : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin M)) (hmap : MapsTo γ I Ω)
    {t : ℝ} (ht : t ∈ I) : extDerivReal I (h ∘ γ) t = c1FDeriv Ω h (γ t) (γ.linear 1) :=
  (comp_affine_real_aux hh hdense γ hmap fun s hs ↦
    ((hasFDerivWithinAt_c1FDeriv_of_convex hconv hh
      (hmap (interior_subset hs))).comp_hasDerivWithinAt s
      (realAffine_hasDerivAt γ s).hasDerivWithinAt
      (fun _ hz ↦ hmap (interior_subset hz))).hasDerivAt (isOpen_interior.mem_nhds hs)).2 t ht

theorem IsC1On.comp_affine_real {M : ℕ} {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin M))}
    {h : EuclideanSpace ℝ (Fin M) → ℝ} (hh : IsC1On Ω h) (hdense : I ⊆ closure (interior I))
    (γ : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin M)) (hmap : MapsTo γ I Ω)
    (hmap_int : MapsTo γ (interior I) (interior Ω)) : IsC1OnReal I (h ∘ γ) :=
  (comp_affine_real_aux hh hdense γ hmap fun t ht ↦
    (hasFDerivAt_c1FDeriv_of_isC1On_interior hh (hmap_int ht)).comp_hasDerivAt t
      (realAffine_hasDerivAt γ t)).1

theorem extDerivReal_comp_affine_real {M : ℕ} {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin M))}
    {h : EuclideanSpace ℝ (Fin M) → ℝ} (hh : IsC1On Ω h) (hdense : I ⊆ closure (interior I))
    (γ : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin M)) (hmap : MapsTo γ I Ω)
    (hmap_int : MapsTo γ (interior I) (interior Ω)) {t : ℝ} (ht : t ∈ I) :
    extDerivReal I (h ∘ γ) t = c1FDeriv Ω h (γ t) (γ.linear 1) :=
  (comp_affine_real_aux hh hdense γ hmap fun s hs ↦
    (hasFDerivAt_c1FDeriv_of_isC1On_interior hh (hmap_int hs)).comp_hasDerivAt s
      (realAffine_hasDerivAt γ s)).2 t ht

private theorem comp_isC1On_aux {N : ℕ} {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {g : ℝ → ℝ} {h : EuclideanSpace ℝ (Fin N) → ℝ} (hg : IsC1OnReal I g) (hh : IsC1On Ω h)
    (hmap : MapsTo h Ω I)
    (hfd : ∀ x ∈ interior Ω, HasFDerivAt (g ∘ h) (extDerivReal I g (h x) • c1FDeriv Ω h x) x) :
    IsC1On Ω (g ∘ h) ∧ ∀ x ∈ Ω, c1FDeriv Ω (g ∘ h) x = extDerivReal I g (h x) • c1FDeriv Ω h x :=
  isC1On_and_c1FDeriv_of_continuousOn_hasFDerivAt hh.subset_closure_interior
    (hg.continuousOn.comp hh.continuousOn hmap)
    ((hg.continuousOn_extDerivReal.comp hh.continuousOn hmap).smul hh.continuousOn_c1FDeriv) hfd

/-- **Univariate-on-multivariate chain rule**: composing `g ∈ IsC1OnReal I` with `h ∈ IsC1On Ω`
when `h` maps `Ω` to `I` and `interior Ω` to `interior I`. -/
theorem IsC1OnReal.comp_isC1On {N : ℕ} {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {g : ℝ → ℝ} {h : EuclideanSpace ℝ (Fin N) → ℝ} (hg : IsC1OnReal I g) (hh : IsC1On Ω h)
    (hmap : MapsTo h Ω I) (hmap_int : MapsTo h (interior Ω) (interior I)) :
    IsC1On Ω (g ∘ h) :=
  (comp_isC1On_aux hg hh hmap fun x hx ↦
    (hg.hasDerivAt_extDerivReal (hmap_int hx)).comp_hasFDerivAt x
      (hasFDerivAt_c1FDeriv_of_isC1On_interior hh hx)).1

theorem c1FDeriv_comp_isC1On {N : ℕ} {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {g : ℝ → ℝ} {h : EuclideanSpace ℝ (Fin N) → ℝ} (hg : IsC1OnReal I g) (hh : IsC1On Ω h)
    (hmap : MapsTo h Ω I) (hmap_int : MapsTo h (interior Ω) (interior I))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    c1FDeriv Ω (g ∘ h) x = extDerivReal I g (h x) • c1FDeriv Ω h x :=
  (comp_isC1On_aux hg hh hmap fun y hy ↦
    (hg.hasDerivAt_extDerivReal (hmap_int hy)).comp_hasFDerivAt y
      (hasFDerivAt_c1FDeriv_of_isC1On_interior hh hy)).2 x hx

theorem extPartialDeriv_comp_isC1On {N : ℕ} {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {g : ℝ → ℝ} {h : EuclideanSpace ℝ (Fin N) → ℝ} (hg : IsC1OnReal I g) (hh : IsC1On Ω h)
    (hmap : MapsTo h Ω I) (hmap_int : MapsTo h (interior Ω) (interior I))
    (k : Fin N) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    extPartialDeriv Ω (g ∘ h) k x = extDerivReal I g (h x) * extPartialDeriv Ω h k x := by
  simpa [smul_eq_mul] using
    congrArg (fun L ↦ L (EuclideanSpace.single k 1)) (c1FDeriv_comp_isC1On hg hh hmap hmap_int hx)

/-- **Convex univariate-on-multivariate chain rule**: when `I` is convex, `hmap : MapsTo h Ω I`
suffices without requiring `MapsTo h (interior Ω) (interior I)`. -/
theorem IsC1OnReal.comp_isC1On_of_convex {N : ℕ} {I : Set ℝ} (hI : Convex ℝ I)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {g : ℝ → ℝ} {h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : IsC1OnReal I g) (hh : IsC1On Ω h) (hmap : MapsTo h Ω I) : IsC1On Ω (g ∘ h) :=
  (comp_isC1On_aux hg hh hmap fun x hx ↦
    ((hasDerivWithinAt_extDerivReal_of_convex hI hg
      (hmap (interior_subset hx))).comp_hasFDerivWithinAt x
      (hasFDerivAt_c1FDeriv_of_isC1On_interior hh hx).hasFDerivWithinAt
      (fun _ hy ↦ hmap (interior_subset hy))).hasFDerivAt (isOpen_interior.mem_nhds hx)).1

theorem c1FDeriv_comp_isC1On_of_convex {N : ℕ} {I : Set ℝ} (hI : Convex ℝ I)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {g : ℝ → ℝ} {h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : IsC1OnReal I g) (hh : IsC1On Ω h) (hmap : MapsTo h Ω I)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    c1FDeriv Ω (g ∘ h) x = extDerivReal I g (h x) • c1FDeriv Ω h x :=
  (comp_isC1On_aux hg hh hmap fun y hy ↦
    ((hasDerivWithinAt_extDerivReal_of_convex hI hg
      (hmap (interior_subset hy))).comp_hasFDerivWithinAt y
      (hasFDerivAt_c1FDeriv_of_isC1On_interior hh hy).hasFDerivWithinAt
      (fun _ hz ↦ hmap (interior_subset hz))).hasFDerivAt (isOpen_interior.mem_nhds hy)).2 x hx

theorem extPartialDeriv_comp_isC1On_of_convex {N : ℕ} {I : Set ℝ} (hI : Convex ℝ I)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {g : ℝ → ℝ} {h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : IsC1OnReal I g) (hh : IsC1On Ω h) (hmap : MapsTo h Ω I)
    (k : Fin N) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    extPartialDeriv Ω (g ∘ h) k x = extDerivReal I g (h x) * extPartialDeriv Ω h k x := by
  simpa [smul_eq_mul] using congrArg (fun L ↦ L (EuclideanSpace.single k 1))
    (c1FDeriv_comp_isC1On_of_convex hI hg hh hmap hx)

end ClosureAndComposition

/-! ### 3. Non-Vacuity Benchmark Witnesses -/

section Benchmarks

/-- The polynomial modifier `30 t₀² t₁² t₂` belongs to $C_0^1(\mathbb{R}_+^3)$. -/
theorem isC0OneOn_cubicProd_nonnegOrthant3 :
    IsC0OneOn (nonnegOrthant 3)
      (fun t : EuclideanSpace ℝ (Fin 3) ↦ 30 * t 0 ^ 2 * t 1 ^ 2 * t 2) := by
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hsmooth : ContDiff ℝ 1
      (fun t : EuclideanSpace ℝ (Fin 3) ↦ 30 * t 0 ^ 2 * t 1 ^ 2 * t 2) :=
    (((contDiff_const.mul (p0.contDiff.pow 2)).mul (p1.contDiff.pow 2)).mul p2.contDiff)
  refine ⟨isClosed_nonnegOrthant 3,
    IsC1On.of_contDiff (nonnegOrthant_subset_closure_interior 3) hsmooth, fun x hx ↦ ?_⟩
  rw [frontier_nonnegOrthant] at hx; obtain ⟨-, k, hk⟩ := hx
  fin_cases k <;> dsimp at hk <;> simp [hk]

/-- The quintic Hermite shape polynomial `t³ (10 - 15t + 6t²)` belongs to $C^1([0,1])$ with
extended derivative `30 t² (1 - t)²` at every point of `[0, 1]`. -/
theorem isC1OnReal_quinticShape_unitInterval :
    let φ : ℝ → ℝ := fun t ↦ t ^ 3 * (10 - 15 * t + 6 * t ^ 2)
    IsC1OnReal (Set.Icc 0 1) φ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, extDerivReal (Set.Icc 0 1) φ t = 30 * t ^ 2 * (1 - t) ^ 2 := by
  intro φ
  have hsmooth : ContDiff ℝ 1 φ :=
    (contDiff_id.pow 3).mul ((contDiff_const.sub (contDiff_const.mul contDiff_id)).add
      (contDiff_const.mul (contDiff_id.pow 2)))
  refine ⟨IsC1OnReal.of_contDiff unitInterval_subset_closure_interior hsmooth, fun t ht ↦ ?_⟩
  rw [extDerivReal_eq_deriv_of_contDiff unitInterval_subset_closure_interior hsmooth ht]
  have hd : HasDerivAt φ (30 * t ^ 2 * (1 - t) ^ 2) t := by
    have h2 : HasDerivAt (fun s : ℝ ↦ s * s) (2 * t) t := by
      convert (hasDerivAt_id' t).mul (hasDerivAt_id' t) using 1; ring
    have h3 : HasDerivAt (fun s : ℝ ↦ s * (s * s)) (3 * t ^ 2) t := by
      convert (hasDerivAt_id' t).mul h2 using 1; ring
    have hq : HasDerivAt (fun s : ℝ ↦ 10 - 15 * s + 6 * (s * s)) (-15 + 12 * t) t := by
      convert ((hasDerivAt_const t (10 : ℝ)).sub ((hasDerivAt_id' t).const_mul 15)).add
        (h2.const_mul 6) using 1; ring
    have hd0 : HasDerivAt (fun s : ℝ ↦ (s * (s * s)) * (10 - 15 * s + 6 * (s * s)))
        (30 * t ^ 2 * (1 - t) ^ 2) t := by
      convert h3.mul hq using 1; ring
    convert hd0 using 1; ext s; ring
  exact hd.deriv

end Benchmarks

end Papers.arxiv_2308_15201
