module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Vladimir Rovenski, "Geometry of a weak para-$f$-structure", arXiv:2306.03062 (v1),
   https://arxiv.org/abs/2306.03062. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic

/-!
# Weak Para-`f`-Structures: Core Definitions and Projections

Core pointwise and smooth manifold definitions (`WeakParaF`, `WeakAlmostParaFPointwise`,
`WeakAlmostParaF`, and `MetricWeakParaF`) and elementary linear-bundle projections for Vladimir
Rovenski, *Geometry of a weak para-`f`-structure* (`arXiv:2306.03062v1`).

## Source correspondence

- `main.tex` (`arXiv:2306.03062v1`), Section 1:
  eqs. `\eqref{E-fQ-1}`, `\eqref{2.1}`, `\eqref{2.1-D}`, `\eqref{2.2}`.
-/

public section

open Bundle FiberBundle Manifold TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2306_03062

/-! ### 1. Pointwise Weak Almost Para-`f`-Structures -/

section Pointwise

variable (V : Type*) [AddCommGroup V] [Module ℝ V] (p : ℕ)

/-- A pointwise **weak almost para-`f`-structure** `(f, Q, ξ_i, η^i)` of corank `p` on a real
vector space `V`, satisfying eqs. `\eqref{E-fQ-1}` and `\eqref{2.1}` together with the adapted
coframe condition `η^i ∘ f = 0` (`\eqref{2.1-D}`). -/
structure WeakAlmostParaFPointwise where
  /-- The `(1, 1)`-tensor `f : V →ₗ[ℝ] V`. -/
  f : V →ₗ[ℝ] V
  /-- The nonsingular `(1, 1)`-tensor `Q : V →ₗ[ℝ] V`. -/
  Q : V →ₗ[ℝ] V
  /-- Characteristic frame vectors `ξ_i` (`1 ≤ i ≤ p`). -/
  ξ : Fin p → V
  /-- Dual `1`-forms `η^i` (`1 ≤ i ≤ p`). -/
  η : Fin p → Module.Dual ℝ V
  /-- Nonsingularity (bijectivity) of `Q`. -/
  Q_bijective : Function.Bijective Q
  /-- Structural identity `f³ = f ∘ Q` (`\eqref{E-fQ-1}`). -/
  f_cube : ∀ u : V, f (f (f u)) = f (Q u)
  /-- `Q` acts as the identity on `ker f` (`\eqref{E-fQ-1}`). -/
  Q_ker : ∀ u : V, f u = 0 → Q u = u
  /-- Defining identity `f² u = Q u - ∑ i, η^i(u) • ξ_i` (`\eqref{2.1}`). -/
  f_sq : ∀ u : V, f (f u) = Q u - ∑ i : Fin p, η i u • ξ i
  /-- Duality `η^i(ξ_j) = δ^i_j` (`\eqref{2.1}`). -/
  η_ξ : ∀ i j : Fin p, η i (ξ j) = if i = j then 1 else 0
  /-- Dual-coframe vanishing `η^i ∘ f = 0` on `f(V)` (`\eqref{2.1-D}`). -/
  η_f : ∀ (i : Fin p) (u : V), η i (f u) = 0

end Pointwise

/-! ### 2. Smooth Non-Metric and Metric Weak Para-`f`-Structures -/

section SmoothStructures

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth **weak para-`f`-structure** `(f, Q)` on a smooth manifold `M` (`main.tex:129-136`):
a `(1, 1)`-tensor field `f` and a nonsingular `(1, 1)`-tensor field `Q` satisfying `f³ - f Q = 0`
and `Q|_{ker f} = id` (`\eqref{E-fQ-1}`). -/
structure WeakParaF where
  /-- The smooth `(1, 1)`-tensor field `f : TM → TM`. -/
  fCLM : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x
  /-- The smooth nonsingular `(1, 1)`-tensor field `Q : TM → TM`. -/
  QCLM : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x
  /-- Smoothness of `f` as a section of `End(TM)`. -/
  contMDiff_f : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (fCLM x))
  /-- Smoothness of `Q` as a section of `End(TM)`. -/
  contMDiff_Q : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (QCLM x))
  /-- Pointwise nonsingularity of `Q`. -/
  Q_bijective : ∀ x : M, Function.Bijective (QCLM x)
  /-- Structural identity `f³ = f ∘ Q` (`\eqref{E-fQ-1}`). -/
  f_cube : ∀ (x : M) (u : TangentSpace I x), fCLM x (fCLM x (fCLM x u)) = fCLM x (QCLM x u)
  /-- `Q` acts as the identity on `ker f` (`\eqref{E-fQ-1}`). -/
  Q_ker : ∀ (x : M) (u : TangentSpace I x), fCLM x u = 0 → QCLM x u = u

/-- A smooth non-metric **weak almost para-`f`-structure** `(f, Q, ξ_i, η^i)` of corank `p` on
`M` (`main.tex:137-149`), equipping a `WeakParaF` with parallelizable `ker f` framed by `ξ_i` and
adapted dual `1`-forms `η^i` (`η^i ∘ f = 0`). -/
structure WeakAlmostParaF (p : ℕ) extends WeakParaF I M where
  /-- Smooth characteristic vector fields `ξ_i` (`1 ≤ i ≤ p`). -/
  ξ : Fin p → Π x : M, TangentSpace I x
  /-- Dual `1`-forms `η^i` (`1 ≤ i ≤ p`). -/
  η : Fin p → Π x : M, Module.Dual ℝ (TangentSpace I x)
  /-- Smoothness of every characteristic vector field `ξ_i`. -/
  contMDiff_ξ : ∀ i : Fin p, CMDiff ∞ (T% (ξ i))
  /-- Defining identity `f² u = Q u - ∑ i, η^i(u) • ξ_i` (`\eqref{2.1}`). -/
  f_sq : ∀ (x : M) (u : TangentSpace I x),
    fCLM x (fCLM x u) = QCLM x u - ∑ i : Fin p, η i x u • ξ i x
  /-- Duality `η^i(ξ_j) = δ^i_j` (`\eqref{2.1}`). -/
  η_ξ : ∀ (x : M) (i j : Fin p), η i x (ξ j x) = if i = j then 1 else 0
  /-- Adapted coframe vanishing `η^i ∘ f = 0` (`\eqref{2.1-D}`). -/
  η_f : ∀ (x : M) (i : Fin p) (u : TangentSpace I x), η i x (fCLM x u) = 0

/-- A smooth **metric weak para-`f`-structure** `(f, Q, ξ_i, η^i, g)` of corank `p` on a smooth
manifold `M` equipped with a smooth pseudo-Riemannian metric `g`
(`TauCeti.Manifold.ContMDiffNondegenerateMetric`). Notice `Q ξ_i = ξ_i`, `η^i ∘ f = 0`,
`η^i ∘ Q = η^i`, `[Q, f] = 0`, skew-adjointness of `f`, and self-adjointness of `Q` are **not**
assumed as fields: all are proved unconditionally in `PointwiseAlgebra.lean`. -/
structure MetricWeakParaF (p : ℕ) where
  /-- The smooth pseudo-Riemannian metric `g`. -/
  metric : ContMDiffNondegenerateMetric (I := I) (M := M)
  /-- The smooth `(1, 1)`-tensor field `f : TM → TM`. -/
  fCLM : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x
  /-- The smooth nonsingular `(1, 1)`-tensor field `Q : TM → TM`. -/
  QCLM : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x
  /-- Smooth characteristic vector fields `ξ_i` (`1 ≤ i ≤ p`). -/
  ξ : Fin p → Π x : M, TangentSpace I x
  /-- Dual `1`-forms `η^i` (`1 ≤ i ≤ p`). -/
  η : Fin p → Π x : M, Module.Dual ℝ (TangentSpace I x)
  /-- Smoothness of `f` as a section of `End(TM)`. -/
  contMDiff_f : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (fCLM x))
  /-- Smoothness of `Q` as a section of `End(TM)`. -/
  contMDiff_Q : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (QCLM x))
  /-- Smoothness of every characteristic vector field `ξ_i`. -/
  contMDiff_ξ : ∀ i : Fin p, CMDiff ∞ (T% (ξ i))
  /-- Pointwise nonsingularity of `Q` (`\eqref{E-fQ-1}`). -/
  Q_bijective : ∀ x : M, Function.Bijective (QCLM x)
  /-- Structural identity `f³ = f ∘ Q` (`\eqref{E-fQ-1}`). -/
  f_cube : ∀ (x : M) (u : TangentSpace I x), fCLM x (fCLM x (fCLM x u)) = fCLM x (QCLM x u)
  /-- `Q` acts as the identity on `ker f` (`\eqref{E-fQ-1}`). -/
  Q_ker : ∀ (x : M) (u : TangentSpace I x), fCLM x u = 0 → QCLM x u = u
  /-- Defining identity `f² u = Q u - ∑ i, η^i(u) • ξ_i` (`\eqref{2.1}`). -/
  f_sq : ∀ (x : M) (u : TangentSpace I x),
    fCLM x (fCLM x u) = QCLM x u - ∑ i : Fin p, η i x u • ξ i x
  /-- Duality `η^i(ξ_j) = δ^i_j` (`\eqref{2.1}`). -/
  η_ξ : ∀ (x : M) (i j : Fin p), η i x (ξ j x) = if i = j then 1 else 0
  /-- Metric compatibility `g(f u, f v) = -g(u, Q v) + ∑ i, η^i(u) η^i(v)` (`\eqref{2.2}`). -/
  metric_f_f : ∀ (x : M) (u v : TangentSpace I x),
    metric x (fCLM x u) (fCLM x v) =
      -metric x u (QCLM x v) + ∑ i : Fin p, η i x u * η i x v

end SmoothStructures

/-! ### 3. Core Linear Operators and Distributions on `MetricWeakParaF` -/

namespace MetricWeakParaF

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℕ} (S : MetricWeakParaF I M p)

/-- The `(1, 1)`-tensor `f` at `x : M` as an `ℝ`-linear map. -/
def f (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (S.fCLM x).toLinearMap

/-- The `(1, 1)`-tensor `Q` at `x : M` as an `ℝ`-linear map. -/
def Q (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (S.QCLM x).toLinearMap

/-- Unfolding lemma for `f`. -/
theorem f_def (x : M) : S.f x = (S.fCLM x).toLinearMap := by rfl

/-- Unfolding lemma for `Q`. -/
theorem Q_def (x : M) : S.Q x = (S.QCLM x).toLinearMap := by rfl

/-- Evaluation of `f` in terms of `fCLM` (untagged so `simp` keeps `S.f` canonical). -/
theorem f_apply (x : M) (u : TangentSpace I x) : S.f x u = S.fCLM x u := by rfl

/-- Evaluation of `Q` in terms of `QCLM` (untagged so `simp` keeps `S.Q` canonical). -/
theorem Q_apply (x : M) (u : TangentSpace I x) : S.Q x u = S.QCLM x u := by rfl

/-- The difference tensor `Q̃ = Q - id` as a continuous linear map at `x : M`. -/
def QtildeCLM (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  S.QCLM x - ContinuousLinearMap.id ℝ (TangentSpace I x)

/-- The difference tensor `Q̃ = Q - id` as a linear map at `x : M`. -/
def Qtilde (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (S.QtildeCLM x).toLinearMap

/-- Unfolding lemma for `Qtilde`. -/
theorem Qtilde_def (x : M) : S.Qtilde x = S.Q x - LinearMap.id := by rfl

/-- Evaluation of `Qtilde`: `Q̃ u = Q u - u`. -/
@[simp, grind =] theorem Qtilde_apply (x : M) (u : TangentSpace I x) :
    S.Qtilde x u = S.Q x u - u := by rfl

/-- Evaluation of `QtildeCLM`. -/
@[simp, grind =] theorem QtildeCLM_apply (x : M) (u : TangentSpace I x) :
    S.QtildeCLM x u = S.Q x u - u := by rfl

/-- The inverse linear equivalence `Q⁻¹` at `x : M`. -/
def QEquiv (x : M) : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x :=
  LinearEquiv.ofBijective (S.Q x) (S.Q_bijective x)

/-- The pointwise inverse `Q⁻¹` as a linear map at `x : M`. -/
def Qinv (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (S.QEquiv x).symm.toLinearMap

/-- `Q (Q⁻¹ u) = u`. -/
@[simp, grind =] theorem Q_Qinv (x : M) (u : TangentSpace I x) : S.Q x (S.Qinv x u) = u :=
  (S.QEquiv x).apply_symm_apply u

/-- `Q⁻¹ (Q u) = u`. -/
@[simp, grind =] theorem Qinv_Q (x : M) (u : TangentSpace I x) : S.Qinv x (S.Q x u) = u :=
  (S.QEquiv x).symm_apply_apply u

/-- Injectivity of `Q` at every point. -/
theorem Q_injective (x : M) : Function.Injective (S.Q x) := (S.Q_bijective x).1

/-- Surjectivity of `Q` at every point. -/
theorem Q_surjective (x : M) : Function.Surjective (S.Q x) := (S.Q_bijective x).2

/-- `f² u = Q u - ∑ i, η^i(u) • ξ_i` (`\eqref{2.1}`). -/
theorem f_apply_f (x : M) (u : TangentSpace I x) :
    S.f x (S.f x u) = S.Q x u - ∑ i : Fin p, S.η i x u • S.ξ i x := S.f_sq x u

/-- `f³ u = f (Q u)` (`\eqref{E-fQ-1}`). -/
theorem f_apply_f_apply_f (x : M) (u : TangentSpace I x) :
    S.f x (S.f x (S.f x u)) = S.f x (S.Q x u) := S.f_cube x u

/-- `η^i(ξ_j) = δ^i_j` (`\eqref{2.1}`). -/
@[simp, grind =] theorem η_apply_ξ (x : M) (i j : Fin p) :
    S.η i x (S.ξ j x) = if i = j then 1 else 0 := S.η_ξ x i j

/-- Horizontal projection `u^⊤ = u - ∑ i, η^i(u) • ξ_i` onto `⋂_i ker η^i`. -/
def horizProj (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  LinearMap.id - ∑ i : Fin p, (S.η i x).smulRight (S.ξ i x)

/-- Vertical projection `u^⊥ = ∑ i, η^i(u) • ξ_i` onto `span {ξ_i}`. -/
def vertProj (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  ∑ i : Fin p, (S.η i x).smulRight (S.ξ i x)

/-- Evaluation of `horizProj`. -/
@[simp, grind =] theorem horizProj_apply (x : M) (u : TangentSpace I x) :
    S.horizProj x u = u - ∑ i : Fin p, S.η i x u • S.ξ i x := by
  simp [horizProj]

/-- Evaluation of `vertProj`. -/
@[simp, grind =] theorem vertProj_apply (x : M) (u : TangentSpace I x) :
    S.vertProj x u = ∑ i : Fin p, S.η i x u • S.ξ i x := by
  simp [vertProj]

/-- Decomposition `u = u^⊤ + u^⊥`. -/
theorem horizProj_add_vertProj (x : M) (u : TangentSpace I x) :
    S.horizProj x u + S.vertProj x u = u := by
  simp [horizProj_apply, vertProj_apply]

/-- The characteristic distribution `ker f`. -/
def kerDist (x : M) : Submodule ℝ (TangentSpace I x) := LinearMap.ker (S.f x)

/-- The horizontal distribution `f(TM) = ⋂_i ker η^i`. -/
def imgDist (x : M) : Submodule ℝ (TangentSpace I x) := LinearMap.range (S.f x)

/-- Unfolding lemma for `kerDist`. -/
theorem kerDist_def (x : M) : S.kerDist x = LinearMap.ker (S.f x) := by rfl

/-- Unfolding lemma for `imgDist`. -/
theorem imgDist_def (x : M) : S.imgDist x = LinearMap.range (S.f x) := by rfl

/-- Membership in `kerDist`: `u ∈ ker f ↔ f u = 0`. -/
@[simp, grind =] theorem mem_kerDist_iff (x : M) (u : TangentSpace I x) :
    u ∈ S.kerDist x ↔ S.f x u = 0 := LinearMap.mem_ker

/-- `g(f u, f v) = -g(u, Q v) + ∑ i, η^i(u) η^i(v)` (stated in terms of `S.f` and `S.Q`). -/
theorem metric_f_f' (x : M) (u v : TangentSpace I x) :
    S.metric x (S.f x u) (S.f x v) =
      -S.metric x u (S.Q x v) + ∑ i : Fin p, S.η i x u * S.η i x v := S.metric_f_f x u v

end MetricWeakParaF

end Papers.arxiv_2306_03062
