module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mancho Manev, "Pairs of associated Yamabe
   almost solitons with vertical potential on almost contact complex Riemannian manifolds",
   arXiv:2305.17508 (v1), https://arxiv.org/abs/2305.17508, DOI:
   https://doi.org/10.3390/math11132870. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17508.AssociatedConnection

/-!
# Non-Existence of Vertical-Potential Yamabe Almost Solitons on Sasaki-Like Manifolds

Formalization of Section 4 of Manev (`arXiv:2305.17508v1`): on every Sasaki-like almost contact
complex Riemannian (B-metric) manifold `(M, φ, ξ, η, g)` of dimension `2n + 1` (`n ≥ 1`), there
exists neither a `g`-generated nor a `g̃`-generated Yamabe almost soliton with a vertical potential
`V = k • ξ` (`k` differentiable and nowhere vanishing), nor any pair of such associated Yamabe
almost solitons.

For the associated B-metric `g̃`, the Reeb covariant derivative identity `∇̃_u ξ = -φ u` is proved
directly following the paper's computation from the general `(F̃, F)` comparison identity via the
Sasaki-like fundamental tensor `F(u, v, w) = g(φ u, φ v) η(w) + g(φ u, φ w) η(v)`. The module
concludes with a concrete 3-dimensional Sasaki-like manifold `ℝ² ⋊_J ℝ` instantiating both
non-existence theorems and confirming non-vacuity of the standing hypotheses.

## Main declarations

- **GMG class `𝓕₄` and Ricci/curvature identities**:
  `isF4_of_isSasakiLike`, `not_isCosymplectic_of_isSasakiLike`,
  `curvatureTensor_ξ_left_of_isSasakiLike`,
  `ricciTensor_ξ_right_of_isSasakiLike`, `ricciTensor_ξ_ξ_of_isSasakiLike`.
- **`g`-generated Yamabe almost solitons**:
  `lieDerivMetric_vertical_of_isSasakiLike`, `yamabeEq_vertical_of_isSasakiLike`,
  `mvfderiv_k_ξ_eq_of_isSasakiLike`, `mvfderiv_k_ξ_eq_dim_mul_of_isSasakiLike`,
  `not_exists_yamabeAlmostSoliton_of_isSasakiLike`.
- **Associated connection & `g̃`-generated Yamabe almost solitons**:
  `two_associatedMetric_associatedCov_ξ_of_isSasakiLike`, `associatedCov_ξ_of_isSasakiLike`,
  `lieDerivAssociatedMetric_vertical_of_isSasakiLike`,
  `associatedYamabeEq_vertical_of_isSasakiLike`, `mvfderiv_k_ξ_add_dim_eq_of_isSasakiLike`,
  `mvfderiv_k_ξ_eq_associated_of_isSasakiLike`,
  `not_exists_associatedYamabeAlmostSoliton_of_isSasakiLike`,
  `not_exists_associatedYamabeAlmostSolitonPair_of_isSasakiLike`.
- **Concrete 3-dimensional Sasaki-like witness**:
  `jE2`, `jE2_apply`, `sasakiLikeSemidirect3`, `sasakiLikeSemidirect3_def`,
  `halfDim_sasakiLikeSemidirect3`, `isSasakiLike_sasakiLikeSemidirect3`,
  `not_exists_yamabeAlmostSoliton_sasakiLikeSemidirect3`,
  `not_exists_associatedYamabeAlmostSoliton_sasakiLikeSemidirect3`,
  `not_exists_associatedYamabeAlmostSolitonPair_sasakiLikeSemidirect3`.

## Source correspondence

- `main.tex` (`arXiv:2305.17508v1`), Section 4:
  - Class `𝓕₄` inclusion and `\eqref{curSl}` curvature/Ricci identities:
    `isF4_of_isSasakiLike`, `curvatureTensor_ξ_left_of_isSasakiLike`,
    `ricciTensor_ξ_right_of_isSasakiLike`, `ricciTensor_ξ_ξ_of_isSasakiLike`.
  - `\eqref{Lg-Sl}`, `\eqref{YS-Sl}`, `\eqref{YS-Sl-Dk1}`, `\eqref{YS-Sl-Dk2}`:
    `lieDerivMetric_vertical_of_isSasakiLike`, `yamabeEq_vertical_of_isSasakiLike`,
    `mvfderiv_k_ξ_eq_of_isSasakiLike`, `mvfderiv_k_ξ_eq_dim_mul_of_isSasakiLike`.
  - Theorem 4.1 (unlabelled theorem in Section 4):
    `not_exists_yamabeAlmostSoliton_of_isSasakiLike`.
  - `\eqref{tFF-xi2}` and Lemma 4.2:
    `two_associatedMetric_associatedCov_ξ_of_isSasakiLike`, `associatedCov_ξ_of_isSasakiLike`.
  - `\eqref{Ltg2}`, `\eqref{YS-tg2}`, `\eqref{YS-tg2tr}`, `\eqref{YS-tg2xx}`:
    `lieDerivAssociatedMetric_vertical_of_isSasakiLike`,
    `associatedYamabeEq_vertical_of_isSasakiLike`, `mvfderiv_k_ξ_add_dim_eq_of_isSasakiLike`,
    `mvfderiv_k_ξ_eq_associated_of_isSasakiLike`.
  - Theorem 4.3 (unlabelled theorem in Section 4) and pair corollary:
    `not_exists_associatedYamabeAlmostSoliton_of_isSasakiLike`,
    `not_exists_associatedYamabeAlmostSolitonPair_of_isSasakiLike`.

## Formalization notes

None in Section 4.
-/

public section

namespace Papers.arxiv_2305_17508

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. `g`-Generated Yamabe Almost Solitons on Sasaki-Like Manifolds -/

section SasakiLikeMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Every Sasaki-like almost contact B-metric manifold belongs to the Ganchev–Mihova–Gribachev
class `𝓕₄`. -/
theorem isF4_of_isSasakiLike {S : AlmostContactBMetricStructure I M} (hs : S.IsSasakiLike) :
    S.IsF4 := by
  rw [S.isF4_iff]
  intro x u v w
  rw [(S.isSasakiLike_iff_tensorF.1 hs) x u v w, S.gmgComponent_three x u v w,
    hs.leeFormTheta_eq x (S.ξ x), S.η_ξ, mul_one]
  by_cases hn0 : (S.halfDim : ℝ) = 0
  · have _ : Nonempty M := ⟨x⟩
    have h0 : S.halfDim = 0 := Nat.cast_eq_zero.mp hn0
    have hdim : Module.finrank ℝ (TangentSpace I x) = 1 := by
      have hd : Module.finrank ℝ (TangentSpace I x) = 2 * S.halfDim + 1 :=
        S.finrank_eq_two_mul_halfDim_add_one
      omega
    have hker0 : Module.finrank ℝ (LinearMap.ker (S.η x)) = 0 := by
      have h := (S.toAlmostContact x).finrank_ker_η
      change Module.finrank ℝ (LinearMap.ker (S.η x)) =
        Module.finrank ℝ (TangentSpace I x) - 1 at h
      omega
    have hbot : LinearMap.ker (S.η x) = ⊥ := Submodule.finrank_eq_zero.mp hker0
    have hφu : S.φ x u = 0 := by
      have hmem : S.φ x u ∈ LinearMap.ker (S.η x) := LinearMap.mem_ker.mpr (S.η_φ x u)
      rw [hbot] at hmem
      simpa using hmem
    simp [hn0, hφu]
  · have h2n : (2 * (S.halfDim : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero hn0
    rw [neg_div, neg_neg, div_self h2n, one_mul]

/-- The classes of Sasaki-like manifolds and cosymplectic B-metric manifolds are disjoint in
dimension `2n + 1 ≥ 3` on any nonempty manifold (Section 1, L217). -/
theorem not_isCosymplectic_of_isSasakiLike {S : AlmostContactBMetricStructure I M} [Nonempty M]
    (hs : S.IsSasakiLike) (hn : 1 ≤ S.halfDim) : ¬ S.IsCosymplectic := by
  intro hcos
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨u, huη, hguu⟩ := exists_ker_η_metric_ne_zero S hn x
  have hF := (S.isSasakiLike_iff_tensorF.1 hs) x u u (S.ξ x)
  rw [(S.isCosymplectic_iff.1 hcos) x u u (S.ξ x), S.η_ξ, mul_one, S.φ_ξ, map_zero, zero_mul,
    add_zero, S.metric_φ_φ', huη, mul_zero, add_zero] at hF
  exact hguu (by linarith)

/-- On a Sasaki-like almost contact B-metric manifold, the curvature tensor with `ξ` in the first
slot satisfies `R(ξ, u) v = g(u, v) ξ - η(v) u` (`\eqref{curSl}`). -/
theorem curvatureTensor_ξ_left_of_isSasakiLike [T2Space M]
    {S : AlmostContactBMetricStructure I M} (hs : S.IsSasakiLike)
    (x : M) (u v : TangentSpace I x) :
    S.cov.curvatureTensor x (S.ξ x) u v = S.metric x u v • S.ξ x - S.η x v • u := by
  refine sub_eq_zero.mp ((S.metric.nondegenerate x).1 _ fun w ↦ ?_)
  change S.metric x (S.cov.curvatureTensor x (S.ξ x) u v -
      (S.metric x u v • S.ξ x - S.η x v • u)) w = 0
  rw [map_sub, sub_apply, S.isLeviCivitaConnection.apply_curvatureTensor_swap_pairs,
    hs.curvatureTensor_ξ x v w]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, S.metric_ξ_apply,
    S.metric.apply_comm x w u, S.metric.apply_comm x v u]
  ring

/-- On a Sasaki-like almost contact B-metric manifold of dimension `2n + 1`, the Ricci tensor
satisfies `Ric(u, ξ) = 2n η(u)`. -/
theorem ricciTensor_ξ_right_of_isSasakiLike [T2Space M]
    {S : AlmostContactBMetricStructure I M} (hs : S.IsSasakiLike)
    (x : M) (u : TangentSpace I x) :
    S.cov.ricciTensor x u (S.ξ x) = 2 * (S.halfDim : ℝ) * S.η x u := by
  have : Nonempty M := ⟨x⟩
  rw [S.cov.ricciTensor_apply]
  have hlin : (((S.cov.curvatureTensor x).flip u).flip (S.ξ x)) =
      S.η x u • LinearMap.id - (S.η x).smulRight u := by
    ext w
    exact hs.curvatureTensor_ξ x w u
  have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = 2 * (S.halfDim : ℝ) + 1 := by
    change (Module.finrank ℝ E : ℝ) = 2 * (S.halfDim : ℝ) + 1
    exact_mod_cast S.finrank_eq_two_mul_halfDim_add_one
  rw [hlin, map_sub, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight, smul_eq_mul, hdim]
  ring

/-- On a Sasaki-like almost contact B-metric manifold of dimension `2n + 1`, the Ricci curvature
along the Reeb vector field is `Ric(ξ, ξ) = 2n`. -/
theorem ricciTensor_ξ_ξ_of_isSasakiLike [T2Space M]
    {S : AlmostContactBMetricStructure I M} (hs : S.IsSasakiLike) (x : M) :
    S.cov.ricciTensor x (S.ξ x) (S.ξ x) = 2 * (S.halfDim : ℝ) := by
  rw [ricciTensor_ξ_right_of_isSasakiLike hs x (S.ξ x), S.η_ξ, mul_one]

/-- On a Sasaki-like manifold, the Lie derivative of the B-metric `g` along a vertical potential
`V = k • ξ` satisfies `(𝓛_V g)(u, v) = dk(u) η(v) + dk(v) η(u) - 2 k g(u, φ v)`. -/
theorem lieDerivMetric_vertical_of_isSasakiLike
    {S : AlmostContactBMetricStructure I M} (hs : S.IsSasakiLike)
    {V : Π y : M, TangentSpace I y} {k : M → ℝ} (hV : IsVerticalPotential S V k)
    (x : M) (u v : TangentSpace I x) :
    S.metric.lieDerivMetric S.cov V x u v =
      mvfderiv I k x u * S.η x v + mvfderiv I k x v * S.η x u -
        2 * k x * S.metric x u (S.φ x v) := by
  rw [lieDerivMetric_vertical S hV x u v, hs.cov_ξ x u, hs.cov_ξ x v]
  simp only [map_neg, neg_apply, S.metric_φ_apply]
  ring

section SasakiLikeMetricSoliton

variable [T2Space M]

/-- On a Sasaki-like manifold, the Yamabe almost soliton equation for `(g; V, λ)` with vertical
potential `V = k • ξ` takes the form
`(1 / 2) (dk(u) η(v) + dk(v) η(u)) - k g(u, φ v) = (τ - λ) g(u, v)`. -/
theorem yamabeEq_vertical_of_isSasakiLike
    {S : AlmostContactBMetricStructure I M} (hs : S.IsSasakiLike)
    {V : Π y : M, TangentSpace I y} {k lm : M → ℝ}
    (hV : IsVerticalPotential S V k) (hsol : IsYamabeAlmostSoliton S.metric V lm)
    (x : M) (u v : TangentSpace I x) :
    (1 / 2 : ℝ) * (mvfderiv I k x u * S.η x v + mvfderiv I k x v * S.η x u) -
        k x * S.metric x u (S.φ x v) =
      (S.scalarCurvature x - lm x) * S.metric x u v := by
  have h := (isYamabeAlmostSoliton_metric_iff S V lm).1 hsol x u v
  rw [lieDerivMetric_vertical_of_isSasakiLike hs hV x u v] at h
  linarith

/-- Evaluating the vertical-potential Yamabe almost soliton equation on a Sasaki-like manifold at
`(ξ, ξ)` yields `dk(ξ) = τ - λ`. -/
theorem mvfderiv_k_ξ_eq_of_isSasakiLike
    {S : AlmostContactBMetricStructure I M} (hs : S.IsSasakiLike)
    {V : Π y : M, TangentSpace I y} {k lm : M → ℝ}
    (hV : IsVerticalPotential S V k) (hsol : IsYamabeAlmostSoliton S.metric V lm)
    (x : M) :
    mvfderiv I k x (S.ξ x) = S.scalarCurvature x - lm x := by
  have h := yamabeEq_vertical_of_isSasakiLike hs hV hsol x (S.ξ x) (S.ξ x)
  rw [S.η_ξ, S.φ_ξ, map_zero, S.metric_ξ_ξ] at h
  linarith

/-- Taking the `g`-trace of the vertical-potential Yamabe almost soliton equation on a Sasaki-like
manifold of dimension `2n + 1` yields `dk(ξ) = (2n + 1)(τ - λ)`. -/
theorem mvfderiv_k_ξ_eq_dim_mul_of_isSasakiLike
    {S : AlmostContactBMetricStructure I M} (hs : S.IsSasakiLike)
    {V : Π y : M, TangentSpace I y} {k lm : M → ℝ}
    (hV : IsVerticalPotential S V k) (hsol : IsYamabeAlmostSoliton S.metric V lm)
    (x : M) :
    mvfderiv I k x (S.ξ x) = (2 * (S.halfDim : ℝ) + 1) * (S.scalarCurvature x - lm x) := by
  have : Nonempty M := ⟨x⟩
  have hbil :
      (1 / 2 : ℝ) • ((mvfderiv I k x).toLinearMap.smulRight (S.η x) +
          (S.η x).smulRight (mvfderiv I k x).toLinearMap) -
        k x • (S.metric x).toBilinForm.compRight (S.φ x) =
      (S.scalarCurvature x - lm x) • (S.metric x).toBilinForm := by
    ext u v
    have h := yamabeEq_vertical_of_isSasakiLike hs hV hsol x u v
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, LinearMap.BilinForm.compRight_apply,
      ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]
    linarith
  have htr := congrArg ((S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)) hbil
  rw [LinearMap.BilinForm.metricTrace_sub, metricTrace_symm_mul_η S x (mvfderiv I k x).toLinearMap,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    metricTrace_metric_compRight_φ S x, LinearMap.BilinForm.metricTrace_self] at htr
  have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = 2 * (S.halfDim : ℝ) + 1 := by
    change (Module.finrank ℝ E : ℝ) = 2 * (S.halfDim : ℝ) + 1
    exact_mod_cast S.finrank_eq_two_mul_halfDim_add_one
  rw [hdim] at htr
  simp only [ContinuousLinearMap.coe_coe, mul_zero, sub_zero] at htr
  linarith

/-- On a nonempty Sasaki-like almost contact B-metric manifold of dimension `2n + 1` (`n ≥ 1`),
there does not exist a `g`-generated Yamabe almost soliton with a vertical potential. -/
theorem not_exists_yamabeAlmostSoliton_of_isSasakiLike
    {S : AlmostContactBMetricStructure I M} [Nonempty M]
    (hs : S.IsSasakiLike) (hn : 1 ≤ S.halfDim) :
    ¬ ∃ (V : Π x : M, TangentSpace I x) (k lm : M → ℝ),
      IsVerticalPotential S V k ∧ IsYamabeAlmostSoliton S.metric V lm := by
  obtain ⟨x⟩ := ‹Nonempty M›
  rintro ⟨V, k, lm, hV, hsol⟩
  have h1 := mvfderiv_k_ξ_eq_of_isSasakiLike hs hV hsol x
  have h2 := mvfderiv_k_ξ_eq_dim_mul_of_isSasakiLike hs hV hsol x
  have hn0 : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  have htau : S.scalarCurvature x - lm x = 0 := by
    have hmul : (2 * (S.halfDim : ℝ)) * (S.scalarCurvature x - lm x) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hn0
  obtain ⟨u, huη, hguu⟩ := exists_ker_η_metric_ne_zero S hn x
  have heq := yamabeEq_vertical_of_isSasakiLike hs hV hsol x u (S.φ x u)
  rw [huη, S.η_φ, htau, S.φ_apply_φ, huη, zero_smul, add_zero, map_neg] at heq
  have hk0 : k x * S.metric x u u = 0 := by linarith
  exact hV.ne_zero x ((mul_eq_zero.mp hk0).resolve_right hguu)

end SasakiLikeMetricSoliton

end SasakiLikeMetric

/-! ### 2. Associated Reeb Derivative and `g̃`-Generated Yamabe Almost Solitons -/

section SasakiLikeAssociated

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- On a Sasaki-like manifold, expanding the general associated-connection formula via
`φ² v = -v + η(v) ξ`, `F(ξ, ξ, ·) = 0`, and `F(·, ξ, ξ) = 0` yields
`2 g̃(∇̃_u ξ, v) = F(ξ, u, v) + F(u, φ v, ξ) - F(v, φ u, ξ) - F(u, v, ξ) - F(v, u, ξ)`. -/
theorem two_associatedMetric_associatedCov_ξ_of_isSasakiLike
    {S : AlmostContactBMetricStructure I M} (hs : S.IsSasakiLike)
    (x : M) (u v : TangentSpace I x) :
    2 * S.associatedMetric x (S.associatedCov S.ξ x u) v =
      S.tensorF x (S.ξ x) u v + S.tensorF x u (S.φ x v) (S.ξ x) -
        S.tensorF x v (S.φ x u) (S.ξ x) - S.tensorF x u v (S.ξ x) -
        S.tensorF x v u (S.ξ x) := by
  have hFξ : ∀ w : TangentSpace I x, S.tensorF x (S.ξ x) (S.ξ x) w = 0 := fun w ↦ by
    simp only [(S.isSasakiLike_iff_tensorF.1 hs) x (S.ξ x) (S.ξ x) w, S.φ_ξ, map_zero, zero_apply,
      zero_mul, add_zero]
  have hFξφ : ∀ w : TangentSpace I x, S.tensorF x (S.ξ x) w (S.ξ x) = 0 := fun w ↦ by
    rw [S.tensorF_comm_right, hFξ]
  have h := two_associatedMetric_associatedCov_ξ_eq S x u v
  rw [S.φ_apply_φ] at h
  simp only [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, smul_eq_mul, S.tensorF_ξ_ξ, hFξ, hFξφ, mul_zero, zero_mul, add_zero] at h
  have hc1 : S.tensorF x v (S.ξ x) u = S.tensorF x v u (S.ξ x) := S.tensorF_comm_right x v (S.ξ x) u
  have hc2 : S.tensorF x (S.ξ x) v u = S.tensorF x (S.ξ x) u v := S.tensorF_comm_right x (S.ξ x) v u
  rw [hc1, hc2] at h
  linarith

/-- On a Sasaki-like manifold with associated B-metric `g̃` and Levi-Civita connection `∇̃`,
the Reeb vector field satisfies `∇̃_u ξ = -φ u`. -/
theorem associatedCov_ξ_of_isSasakiLike
    {S : AlmostContactBMetricStructure I M} (hs : S.IsSasakiLike)
    (x : M) (u : TangentSpace I x) :
    S.associatedCov S.ξ x u = -S.φ x u := by
  have hF : ∀ a b c : TangentSpace I x,
      S.tensorF x a b c =
        S.metric x (S.φ x a) (S.φ x b) * S.η x c + S.metric x (S.φ x a) (S.φ x c) * S.η x b :=
    (S.isSasakiLike_iff_tensorF.1 hs) x
  have hFξ : ∀ a b : TangentSpace I x, S.tensorF x (S.ξ x) a b = 0 := fun a b ↦ by
    simp only [hF, S.φ_ξ, map_zero, zero_apply, zero_mul, add_zero]
  have hFabξ : ∀ a b : TangentSpace I x,
      S.tensorF x a b (S.ξ x) = S.metric x (S.φ x a) (S.φ x b) := fun a b ↦ by
    rw [hF, S.η_ξ, mul_one, S.φ_ξ, map_zero, zero_mul, add_zero]
  have hFaφbξ : ∀ a b : TangentSpace I x,
      S.tensorF x a (S.φ x b) (S.ξ x) = -S.metric x a (S.φ x b) := fun a b ↦ by
    rw [hFabξ, S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul, S.metric_apply_ξ, S.η_φ,
      mul_zero, add_zero, S.metric_φ_apply]
  have hgt : ∀ v : TangentSpace I x,
      S.associatedMetric x (S.associatedCov S.ξ x u) v = -S.associatedMetric x (S.φ x u) v := by
    intro v
    have h2 := two_associatedMetric_associatedCov_ξ_of_isSasakiLike hs x u v
    rw [hFξ, hFaφbξ, hFaφbξ, hFabξ, hFabξ] at h2
    have hsym1 : S.metric x v (S.φ x u) = S.metric x u (S.φ x v) := by
      rw [S.metric.apply_comm, S.metric_φ_apply]
    have hsym2 : S.metric x (S.φ x v) (S.φ x u) = S.metric x (S.φ x u) (S.φ x v) :=
      S.metric.apply_comm x (S.φ x v) (S.φ x u)
    have hgtφ : S.associatedMetric x (S.φ x u) v = S.metric x (S.φ x u) (S.φ x v) := by
      rw [S.associatedMetric_apply, S.η_φ, zero_mul, add_zero]
    rw [hsym1, hsym2, ← hgtφ] at h2
    linarith
  refine eq_neg_of_add_eq_zero_left ((S.associatedMetric.nondegenerate x).1 _ fun v ↦ ?_)
  change S.associatedMetric x (S.associatedCov S.ξ x u + S.φ x u) v = 0
  rw [map_add, add_apply, hgt v, neg_add_cancel]

/-- On a Sasaki-like manifold, the Lie derivative of the associated B-metric `g̃` along a vertical
potential `V = k • ξ` satisfies
`(𝓛_V g̃)(u, v) = dk(u) η(v) + dk(v) η(u) - 2 k g(φ u, φ v)`. -/
theorem lieDerivAssociatedMetric_vertical_of_isSasakiLike
    {S : AlmostContactBMetricStructure I M} (hs : S.IsSasakiLike)
    {V : Π y : M, TangentSpace I y} {k : M → ℝ} (hV : IsVerticalPotential S V k)
    (x : M) (u v : TangentSpace I x) :
    S.associatedMetric.lieDerivMetric S.associatedCov V x u v =
      mvfderiv I k x u * S.η x v + mvfderiv I k x v * S.η x u -
        2 * k x * S.metric x (S.φ x u) (S.φ x v) := by
  rw [lieDerivAssociatedMetric_vertical S hV x u v, associatedCov_ξ_of_isSasakiLike hs x u,
    associatedCov_ξ_of_isSasakiLike hs x v]
  simp only [map_neg, neg_apply, S.associatedMetric_apply, S.η_φ, zero_mul, add_zero,
    ← S.metric_φ_apply]
  ring

section SasakiLikeAssociatedSoliton

variable [T2Space M]

/-- On a Sasaki-like manifold, the Yamabe almost soliton equation for `(g̃; V, λ̃)` with vertical
potential `V = k̃ • ξ` takes the form
`(1 / 2) (dk̃(u) η(v) + dk̃(v) η(u)) - k̃ g(φ u, φ v) = (τ̃ - λ̃) g̃(u, v)`. -/
theorem associatedYamabeEq_vertical_of_isSasakiLike
    {S : AlmostContactBMetricStructure I M} (hs : S.IsSasakiLike)
    {V : Π y : M, TangentSpace I y} {k lm : M → ℝ}
    (hV : IsVerticalPotential S V k) (hsol : IsYamabeAlmostSoliton S.associatedMetric V lm)
    (x : M) (u v : TangentSpace I x) :
    (1 / 2 : ℝ) * (mvfderiv I k x u * S.η x v + mvfderiv I k x v * S.η x u) -
        k x * S.metric x (S.φ x u) (S.φ x v) =
      (S.associatedScalarCurvature x - lm x) * S.associatedMetric x u v := by
  have h := (isYamabeAlmostSoliton_associatedMetric_iff S V lm).1 hsol x u v
  rw [lieDerivAssociatedMetric_vertical_of_isSasakiLike hs hV x u v] at h
  linarith

/-- Contracting the associated Yamabe almost soliton equation on a Sasaki-like manifold of
dimension `2n + 1` with `g` yields `dk̃(ξ) + 2n k̃ = τ̃ - λ̃`. -/
theorem mvfderiv_k_ξ_add_dim_eq_of_isSasakiLike
    {S : AlmostContactBMetricStructure I M} (hs : S.IsSasakiLike)
    {V : Π y : M, TangentSpace I y} {k lm : M → ℝ}
    (hV : IsVerticalPotential S V k) (hsol : IsYamabeAlmostSoliton S.associatedMetric V lm)
    (x : M) :
    mvfderiv I k x (S.ξ x) + 2 * (S.halfDim : ℝ) * k x = S.associatedScalarCurvature x - lm x := by
  have hbil :
      (1 / 2 : ℝ) • ((mvfderiv I k x).toLinearMap.smulRight (S.η x) +
          (S.η x).smulRight (mvfderiv I k x).toLinearMap) -
        k x • LinearMap.BilinForm.comp (S.metric x).toBilinForm (S.φ x) (S.φ x) =
      (S.associatedScalarCurvature x - lm x) • (S.associatedMetric x).toBilinForm := by
    ext u v
    have h := associatedYamabeEq_vertical_of_isSasakiLike hs hV hsol x u v
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, LinearMap.BilinForm.comp_apply,
      ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]
    linarith
  have htr := congrArg ((S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)) hbil
  rw [LinearMap.BilinForm.metricTrace_sub, metricTrace_symm_mul_η S x (mvfderiv I k x).toLinearMap,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    metricTrace_metric_φ_φ S x, metricTrace_associatedMetric S x] at htr
  simp only [ContinuousLinearMap.coe_coe] at htr
  linarith

/-- Evaluating the associated Yamabe almost soliton equation on a Sasaki-like manifold at `(ξ, ξ)`
yields `dk̃(ξ) = τ̃ - λ̃`. -/
theorem mvfderiv_k_ξ_eq_associated_of_isSasakiLike
    {S : AlmostContactBMetricStructure I M} (hs : S.IsSasakiLike)
    {V : Π y : M, TangentSpace I y} {k lm : M → ℝ}
    (hV : IsVerticalPotential S V k) (hsol : IsYamabeAlmostSoliton S.associatedMetric V lm)
    (x : M) :
    mvfderiv I k x (S.ξ x) = S.associatedScalarCurvature x - lm x := by
  have h := associatedYamabeEq_vertical_of_isSasakiLike hs hV hsol x (S.ξ x) (S.ξ x)
  simp only [S.associatedMetric_apply, S.η_ξ, S.φ_ξ, map_zero, mul_one, zero_add] at h
  linarith

/-- On a nonempty Sasaki-like almost contact B-metric manifold of dimension `2n + 1` (`n ≥ 1`),
there does not exist a `g̃`-generated Yamabe almost soliton with a vertical potential. -/
theorem not_exists_associatedYamabeAlmostSoliton_of_isSasakiLike
    {S : AlmostContactBMetricStructure I M} [Nonempty M]
    (hs : S.IsSasakiLike) (hn : 1 ≤ S.halfDim) :
    ¬ ∃ (V : Π x : M, TangentSpace I x) (k lm : M → ℝ),
      IsVerticalPotential S V k ∧ IsYamabeAlmostSoliton S.associatedMetric V lm := by
  obtain ⟨x⟩ := ‹Nonempty M›
  rintro ⟨V, k, lm, hV, hsol⟩
  have h1 := mvfderiv_k_ξ_add_dim_eq_of_isSasakiLike hs hV hsol x
  have h2 := mvfderiv_k_ξ_eq_associated_of_isSasakiLike hs hV hsol x
  have hmul : (2 * (S.halfDim : ℝ)) * k x = 0 := by linarith
  have hn0 : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  exact hV.ne_zero x ((mul_eq_zero.mp hmul).resolve_left hn0)

/-- On a nonempty Sasaki-like almost contact B-metric manifold of dimension `2n + 1` (`n ≥ 1`),
there does not exist a pair of associated Yamabe almost solitons with vertical potentials. -/
theorem not_exists_associatedYamabeAlmostSolitonPair_of_isSasakiLike
    {S : AlmostContactBMetricStructure I M} [Nonempty M]
    (hs : S.IsSasakiLike) (hn : 1 ≤ S.halfDim) :
    ¬ ∃ (V : Π x : M, TangentSpace I x) (k lm : M → ℝ)
      (Vtilde : Π x : M, TangentSpace I x) (ktilde lmtilde : M → ℝ),
      IsVerticalPotential S V k ∧ IsVerticalPotential S Vtilde ktilde ∧
        IsAssociatedYamabeAlmostSolitonPair S V lm Vtilde lmtilde := by
  rintro ⟨V, k, lm, _, _, _, hV, _, hpair⟩
  exact not_exists_yamabeAlmostSoliton_of_isSasakiLike hs hn
    ⟨V, k, lm, hV, ((isAssociatedYamabeAlmostSolitonPair_iff S V lm _ _).1 hpair).1⟩

end SasakiLikeAssociatedSoliton

end SasakiLikeAssociated

/-! ### 3. Concrete 3-Dimensional Sasaki-Like Non-Vacuity Witness -/

section ConcreteWitness

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The `90°` rotation `J(v₀, v₁) = (-v₁, v₀)` on `ℝ²`, whose semidirect product `ℝ² ⋊_J ℝ`
carries a canonical left-invariant 3-dimensional Sasaki-like almost contact B-metric structure. -/
def jE2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (LinearMap.mk
    (AddHom.mk (fun v : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![-v 1, v 0])
      (fun u v ↦ by ext i; fin_cases i <;> simp [add_comm]))
    (fun c v ↦ by ext i; fin_cases i <;> simp)).toContinuousLinearMap

@[simp] theorem jE2_apply (v : EuclideanSpace ℝ (Fin 2)) :
    jE2 v = WithLp.toLp 2 ![-v 1, v 0] := by rfl

/-- Canonical 3-dimensional Sasaki-like almost contact B-metric structure on the solvable Lie
group `ℝ² ⋊_J ℝ`. -/
def sasakiLikeSemidirect3 :
    AlmostContactBMetricStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
      (TauCeti.SemidirectProdR jE2) :=
  semidirectBMetric3 jE2

theorem sasakiLikeSemidirect3_def :
    sasakiLikeSemidirect3 = semidirectBMetric3 jE2 := by rfl

/-- The half-dimension of `sasakiLikeSemidirect3` is `1` (`dim = 3`). -/
theorem halfDim_sasakiLikeSemidirect3 : sasakiLikeSemidirect3.halfDim = 1 :=
  halfDim_semidirectBMetric3 jE2

private def jNablaProd : (E2 × ℝ) →ₗ[ℝ] (E2 × ℝ) →ₗ[ℝ] (E2 × ℝ) :=
  LinearMap.mk₂ ℝ
    (fun p q ↦ (-(q.2) • jE2 p.1, -(p.1 0 * q.1 1 + p.1 1 * q.1 0)))
    (fun p₁ p₂ q ↦ by ext i <;> [fin_cases i; skip] <;> simp <;> ring)
    (fun r p q ↦ by ext i <;> [fin_cases i; skip] <;> simp <;> ring)
    (fun p q₁ q₂ ↦ by ext i <;> [fin_cases i; skip] <;> simp <;> ring)
    (fun r p q ↦ by ext i <;> [fin_cases i; skip] <;> simp <;> ring)

private theorem cov_sasakiLikeSemidirect3_mulInvariant
    (p q : E2 × ℝ) (y : TauCeti.SemidirectProdR jE2) :
    (semidirectBMetric3 jE2).cov
        (mulInvariantVectorField (TauCeti.SemidirectProdR.ofProd jE2 q)) y
        (mulInvariantVectorField (TauCeti.SemidirectProdR.ofProd jE2 p) y) =
      mulInvariantVectorField (TauCeti.SemidirectProdR.ofProd jE2 (jNablaProd p q)) y :=
  TauCeti.SemidirectProdR.apply_mulInvariantVectorField_eq jE2 standardBMetricBilin21
    isBMetric_standardBMetricBilin21.isSymm isBMetric_standardBMetricBilin21.nondegenerate
    (cov := (semidirectBMetric3 jE2).cov)
    (semidirectBMetric3_metric_eq jE2 ▸ (semidirectBMetric3 jE2).isLeviCivitaConnection)
    (v₁ := p) (v₂ := q) (c := jNablaProd p q) (fun d ↦ by
      simp only [jNablaProd, LinearMap.mk₂_apply, standardBMetricBilin21_apply, jE2_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring) y

/-- The left-invariant 3-dimensional B-metric structure `sasakiLikeSemidirect3` on `ℝ² ⋊_J ℝ` is
Sasaki-like. -/
theorem isSasakiLike_sasakiLikeSemidirect3 : sasakiLikeSemidirect3.IsSasakiLike := by
  rw [sasakiLikeSemidirect3_def, (semidirectBMetric3 jE2).isSasakiLike_iff_tensorF]
  intro x u v w
  have : ContMDiffMul 𝓘(ℝ, E2 × ℝ) 1 (TauCeti.SemidirectProdR jE2) :=
    ContMDiffMul.of_le (n := ∞) (by simp)
  obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
  obtain ⟨c, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
  obtain ⟨d, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq w
  obtain ⟨p, rfl⟩ : ∃ p : E2 × ℝ, TauCeti.SemidirectProdR.ofProd jE2 p = a :=
    ⟨(TauCeti.SemidirectProdR.ofProd jE2).symm a,
      (TauCeti.SemidirectProdR.ofProd jE2).apply_symm_apply a⟩
  obtain ⟨q, rfl⟩ : ∃ q : E2 × ℝ, TauCeti.SemidirectProdR.ofProd jE2 q = c :=
    ⟨(TauCeti.SemidirectProdR.ofProd jE2).symm c,
      (TauCeti.SemidirectProdR.ofProd jE2).apply_symm_apply c⟩
  obtain ⟨r, rfl⟩ : ∃ r : E2 × ℝ, TauCeti.SemidirectProdR.ofProd jE2 r = d :=
    ⟨(TauCeti.SemidirectProdR.ofProd jE2).symm d,
      (TauCeti.SemidirectProdR.ofProd jE2).apply_symm_apply d⟩
  rw [semidirectBMetric3_tensorF_mulInvariant jE2 jNablaProd
      cov_sasakiLikeSemidirect3_mulInvariant p q r x,
    semidirectBMetric3_φ_mulInvariant jE2 p x, semidirectBMetric3_φ_mulInvariant jE2 q x,
    semidirectBMetric3_φ_mulInvariant jE2 r x, semidirectBMetric3_η_mulInvariant jE2 q x,
    semidirectBMetric3_η_mulInvariant jE2 r x,
    semidirectBMetric3_metric_mulInvariant jE2
      (standardAlmostContact21.φ p) (standardAlmostContact21.φ q) x,
    semidirectBMetric3_metric_mulInvariant jE2
      (standardAlmostContact21.φ p) (standardAlmostContact21.φ r) x]
  simp only [jNablaProd, LinearMap.mk₂_apply, standardAlmostContact21_φ_apply,
    standardBMetricBilin21_apply, jE2_apply, Prod.fst_sub, Prod.snd_sub, PiLp.sub_apply,
    PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, neg_zero, zero_smul, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Concrete instantiation of the `g`-generated non-existence theorem on the 3-dimensional
Sasaki-like manifold `ℝ² ⋊_J ℝ`. -/
theorem not_exists_yamabeAlmostSoliton_sasakiLikeSemidirect3 :
    ¬ ∃ (V : Π x : TauCeti.SemidirectProdR jE2,
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) x)
      (k lm : TauCeti.SemidirectProdR jE2 → ℝ),
      IsVerticalPotential sasakiLikeSemidirect3 V k ∧
        IsYamabeAlmostSoliton sasakiLikeSemidirect3.metric V lm :=
  not_exists_yamabeAlmostSoliton_of_isSasakiLike isSasakiLike_sasakiLikeSemidirect3
    (by rw [halfDim_sasakiLikeSemidirect3])

/-- Concrete instantiation of the `g̃`-generated non-existence theorem on the 3-dimensional
Sasaki-like manifold `ℝ² ⋊_J ℝ`. -/
theorem not_exists_associatedYamabeAlmostSoliton_sasakiLikeSemidirect3 :
    ¬ ∃ (V : Π x : TauCeti.SemidirectProdR jE2,
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) x)
      (k lm : TauCeti.SemidirectProdR jE2 → ℝ),
      IsVerticalPotential sasakiLikeSemidirect3 V k ∧
        IsYamabeAlmostSoliton sasakiLikeSemidirect3.associatedMetric V lm :=
  not_exists_associatedYamabeAlmostSoliton_of_isSasakiLike isSasakiLike_sasakiLikeSemidirect3
    (by rw [halfDim_sasakiLikeSemidirect3])

/-- Concrete instantiation of the pair non-existence theorem on `ℝ² ⋊_J ℝ`. -/
theorem not_exists_associatedYamabeAlmostSolitonPair_sasakiLikeSemidirect3 :
    ¬ ∃ (V : Π x : TauCeti.SemidirectProdR jE2,
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) x)
      (k lm : TauCeti.SemidirectProdR jE2 → ℝ)
      (Vtilde : Π x : TauCeti.SemidirectProdR jE2,
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) x)
      (ktilde lmtilde : TauCeti.SemidirectProdR jE2 → ℝ),
      IsVerticalPotential sasakiLikeSemidirect3 V k ∧
        IsVerticalPotential sasakiLikeSemidirect3 Vtilde ktilde ∧
        IsAssociatedYamabeAlmostSolitonPair sasakiLikeSemidirect3 V lm Vtilde lmtilde :=
  not_exists_associatedYamabeAlmostSolitonPair_of_isSasakiLike isSasakiLike_sasakiLikeSemidirect3
    (by rw [halfDim_sasakiLikeSemidirect3])

end ConcreteWitness

end

end Papers.arxiv_2305_17508
