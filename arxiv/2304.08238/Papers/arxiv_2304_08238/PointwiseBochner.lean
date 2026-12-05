module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie He, Youde Wang, Guodong Wei, "Gradient
   estimate for solutions of the equation $$\Delta _pv +av^{q}=0$$ on a complete Riemannian
   manifold", arXiv:2304.08238, https://arxiv.org/abs/2304.08238, DOI:
   https://doi.org/10.1007/s00209-024-03446-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08238.AlgebraicBounds
public import Papers.arxiv_2304_08238.LogTransform

/-!
# Pointwise Linearized `p`-Laplace Bochner Estimates for Lane–Emden Solutions

Pointwise lower bounds (under standard Lean axioms) on the divergence-form linearized `p`-Laplace
operator $\mathcal{L}_u(f^\alpha)$ applied to powers of the squared gradient norm
$f(y) = \|\nabla u(y)\|^2$ of $u = -(p - 1) \ln v$ for positive weak solutions of
$\Delta_p v + a v^q = 0$ on an $n$-dimensional Riemannian manifold ($n \ge 2$, $p > 1$) with
$\mathrm{Ric} \ge -(n - 1)\kappa$.

Combining `logTransform_bochner_master` and `linearizedPLaplaceDiv_ge_of_normalized_ge` from
`LogTransform.lean` with `bochner_algebraic_case1`, `bochner_algebraic_case2`,
`betaParam_pos_of_cond2`, and `bochner_algebraic_unified` from `AlgebraicBounds.lean`, this module
establishes:
1. Normalized and un-normalized pointwise Bochner bounds under `Cond1 n a p q` for $\alpha \ge 1$;
2. Explicit and existentially quantified pointwise Bochner bounds under `Cond2 n p q` for
   $\alpha \ge \alpha_0(n, p, q)$;
3. Unified `(n, p, q)`-only normalized and un-normalized pointwise Bochner bounds under
   `AdmissibleParams n a p q` at `heAlpha0 n p q` with positive leading coefficient `heBeta n p q`
   (both in sharp $-(n - 1)\kappa f$ form for arbitrary $\kappa \in \mathbb{R}$ and in line 711's
   factored $-2(n - 1)\kappa f$ form when $0 \le \kappa$).

## Main declarations

* `Papers.arxiv_2304_08238.lemma2_3_linearized_bochner_identity`: pointwise `p`-Bochner identity
  for $\mathcal{L}_w(f^\alpha)$ on the non-vanishing gradient locus.
* `Papers.arxiv_2304_08238.lemma3_1_case1_normalized`, `Papers.arxiv_2304_08238.lemma3_1_case1`:
  normalized and un-normalized pointwise linearized `p`-Laplace Bochner bounds in the first
  parameter regime (`Cond1`).
* `Papers.arxiv_2304_08238.lemma3_1_case2_explicit`, `Papers.arxiv_2304_08238.lemma3_1_case2`:
  explicit-threshold and existentially quantified pointwise Bochner bounds in the second parameter
  regime (`Cond2`).
* `Papers.arxiv_2304_08238.lemma3_1_unified_normalized`,
  `Papers.arxiv_2304_08238.lemma3_1_unified`,
  `Papers.arxiv_2304_08238.lemma3_1_unified_of_nonneg_curv`: unified `(n, p, q)`-only normalized,
  sharp un-normalized, and nonnegative-curvature un-normalized Bochner bounds under
  `AdmissibleParams`.

## Source correspondence

* `main.tex` (`arXiv:2304.08238`):
  - Section 2, Lemma 2.3 (`\label{bochner1}`, lines 343–361):
    `Papers.arxiv_2304_08238.lemma2_3_linearized_bochner_identity`.
  - Section 3.1, Lemma 3.1, Case (1), lines 461–467 and
    603–613: `lemma3_1_case1_normalized`, `lemma3_1_case1`.
  - Section 3.1, Lemma 3.1, Case (2) and `\eqref{defofdelta}`,
    lines 468–483 and 625–690: `lemma3_1_case2_explicit`, `lemma3_1_case2`.
  - Section 3.1, unified `(n, p, q)`-only Bochner bound `\eqref{equa3.14}`, lines 693–715:
    `lemma3_1_unified_normalized`, `lemma3_1_unified`, `lemma3_1_unified_of_nonneg_curv`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_08238

open Bundle CovariantDerivative TauCeti.Manifold
open scoped ContDiff Manifold

private lemma unnormalize_bochner_rhs {f α p c₀ c₁ c₂ G L : ℝ} (hf : 0 < f) (hα : 0 < α)
    (hnorm : c₀ * f ^ 2 - c₁ * f - (c₂ / 2) * G * f ^ ((1 : ℝ) / 2) ≤
      f ^ (2 - α - p / 2) / (2 * α) * L) :
    2 * α * f ^ (α + p / 2 - 2) *
        (c₀ * f ^ 2 - c₁ * f - (c₂ / 2) * f ^ ((1 : ℝ) / 2) * G) ≤ L ∧
      2 * α * c₀ * f ^ (α + p / 2) - 2 * α * c₁ * f ^ (α + p / 2 - 1) -
        α * c₂ * f ^ (α + p / 2 - 3 / 2) * G ≤ L := by
  have hbase := linearizedPLaplaceDiv_ge_of_normalized_ge hf hα hnorm
  have hr2 : f ^ (α + p / 2 - 2) * f ^ 2 = f ^ (α + p / 2) := by
    rw [← Real.rpow_natCast f 2, ← Real.rpow_add hf]; congr 1; push_cast; ring
  have hr1 : f ^ (α + p / 2 - 2) * f = f ^ (α + p / 2 - 1) := by
    rw [← Real.rpow_add_one hf.ne']; congr 1; ring
  have hrh : f ^ (α + p / 2 - 2) * f ^ ((1 : ℝ) / 2) = f ^ (α + p / 2 - 3 / 2) := by
    rw [← Real.rpow_add hf]; congr 1; ring
  have hexp :
      2 * α * f ^ (α + p / 2 - 2) * (c₀ * f ^ 2 - c₁ * f - (c₂ / 2) * G * f ^ ((1 : ℝ) / 2)) =
        2 * α * c₀ * f ^ (α + p / 2) - 2 * α * c₁ * f ^ (α + p / 2 - 1) -
          α * c₂ * f ^ (α + p / 2 - 3 / 2) * G := by
    linear_combination 2 * α * c₀ * hr2 - 2 * α * c₁ * hr1 - α * c₂ * G * hrh
  exact ⟨by linarith, hexp ▸ hbase⟩

section PointwiseBochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instManifoldOne_PointwiseBochner : IsManifold I 1 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
local instance instManifoldTwo_PointwiseBochner : IsManifold I 2 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
local instance instContRiem_PointwiseBochner :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)
local instance instContMDiffRiemOne_PointwiseBochner :
    IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

/-! ### 0. Pointwise linearized `p`-Laplace Bochner identity -/

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- Pointwise linearized `p`-Laplace Bochner identity on the non-vanishing gradient locus
(Lemma 2.3, `\label{bochner1}` in `main.tex`, lines 343–361):
for any `p, α : ℝ` and any `C³` function `w : M → ℝ` at an interior point `x ∉ I.boundary M` with
`∇w(x) ≠ 0`, setting `f y = ‖∇w(y)‖^2`,
`ℒ_w(f^α)(x) = α(α + p/2 - 2) f(x)^(α + p/2 - 3) ‖∇f(x)‖^2 +`
`2α f(x)^(α + p/2 - 2) (|H_w(x)|^2 + Ric_x(∇w(x), ∇w(x))) +`
`α(p - 2)(α - 1) f(x)^(α + p/2 - 4) ⟪∇f(x), ∇w(x)⟫^2 +`
`2α f(x)^(α - 1) ⟪∇(Δ_p w)(x), ∇w(x)⟫`. -/
theorem lemma2_3_linearized_bochner_identity
    (p α : ℝ) {w : M → ℝ} {x : M} (hx : x ∉ I.boundary M)
    (hw : ContMDiffAt I 𝓘(ℝ) 3 w x) (hgrad : mgradient I w x ≠ 0) :
    let f : M → ℝ := fun y ↦ ‖mgradient I w y‖ ^ 2
    linearizedPLaplaceDiv I p w (fun y ↦ f y ^ α) x =
      α * (α + p / 2 - 2) * f x ^ (α + p / 2 - 3) * ‖mgradient I f x‖ ^ 2 +
        2 * α * f x ^ (α + p / 2 - 2) *
          (hessianSqNorm I w x +
            (leviCivitaConnection I M).ricciTensor x (mgradient I w x) (mgradient I w x)) +
        α * (p - 2) * (α - 1) * f x ^ (α + p / 2 - 4) *
          inner ℝ (mgradient I f x) (mgradient I w x) ^ 2 +
        2 * α * f x ^ (α - 1) *
          inner ℝ (mgradient I (pLaplaceBeltrami I p w) x) (mgradient I w x) :=
  linearizedPLaplaceDiv_norm_sq_rpow p α hx hw hgrad

/-! ### 1. First parameter regime (`Cond1`) -/

/-- Normalized pointwise linearized `p`-Laplace Bochner estimate in the first parameter regime:
on an open subset `Ω` of a smooth Hausdorff boundaryless Riemannian manifold of dimension `n ≥ 2`
with Ricci curvature bounded below by `-(n - 1) κ`, if `1 < p`, `1 ≤ α`, `Cond1 n a p q` holds,
and `v` is a positive weak solution of `Δ_p v + a v^q = 0` on `Ω`, then at every `x ∈ Ω` where
`f x = ‖∇u(x)‖^2 > 0` for `u = logTransform p v`, `u` is `C³` at `x`, `f` is `C²` at `x`, and
`f(x)^(2 - α - p / 2) / (2α) * ℒ_u(f^α)(x)` is bounded below by
`1 / (n - 1) * f(x)^2 - (n - 1) κ f(x) - (bochnerC1 n p / 2) ‖∇f(x)‖ f(x)^(1 / 2)`. -/
theorem lemma3_1_case1_normalized
    (hn : 2 ≤ Module.finrank ℝ E) {p a q κ α : ℝ} (hp : 1 < p) (hα : 1 ≤ α)
    (hcond : Cond1 (Module.finrank ℝ E) a p q) {Ω : Set M} (hΩ : IsOpen Ω)
    (hRic : ∀ x ∈ Ω, ∀ V : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    {v : M → ℝ} (hv : IsLaneEmdenPLaplaceSolOn I p a q Ω v)
    (hvpos : ∀ x ∈ Ω, 0 < v x) {x : M} (hx : x ∈ Ω)
    (hfx : 0 < ‖mgradient I (logTransform p v) x‖ ^ 2) :
    let u : M → ℝ := logTransform p v
    let f : M → ℝ := fun y ↦ ‖mgradient I u y‖ ^ 2
    let n : ℕ := Module.finrank ℝ E
    ContMDiffAt I 𝓘(ℝ) 3 u x ∧
      ContMDiffAt I 𝓘(ℝ) 2 f x ∧
      1 / ((n : ℝ) - 1) * f x ^ 2 - ((n : ℝ) - 1) * κ * f x -
          (bochnerC1 n p / 2) * ‖mgradient I f x‖ * f x ^ ((1 : ℝ) / 2) ≤
        f x ^ (2 - α - p / 2) / (2 * α) *
          linearizedPLaplaceDiv I p u (fun y ↦ f y ^ α) x := by
  intro u f n
  obtain ⟨hu_cd3, hf_cd2, hS_pos, hmaster⟩ :=
    logTransform_bochner_master I hn hp hα hΩ hRic hv hvpos hx hfx
  have halg :=
    bochner_algebraic_case1 hn hp hα hfx.le hS_pos.le hcond (normalizedHessianGrad I u x)
  refine ⟨hu_cd3, hf_cd2, ?_⟩
  rw [bochnerC1_def]; linarith

/-- Un-normalized pointwise linearized `p`-Laplace Bochner estimate in the first parameter regime:
under `2 ≤ n`, `1 < p`, `1 ≤ α`, `Cond1 n a p q`, and `Ric ≥ -(n - 1) κ` on an open set `Ω`, a
positive weak solution `v` of `Δ_p v + a v^q = 0` on `Ω` satisfies the pointwise lower bound on
`ℒ_u(f^α)(x)` at every `x ∈ Ω` with `f x = ‖∇u(x)‖^2 > 0` for `u = logTransform p v`. -/
theorem lemma3_1_case1
    (hn : 2 ≤ Module.finrank ℝ E) {p a q κ α : ℝ} (hp : 1 < p) (hα : 1 ≤ α)
    (hcond : Cond1 (Module.finrank ℝ E) a p q) {Ω : Set M} (hΩ : IsOpen Ω)
    (hRic : ∀ x ∈ Ω, ∀ V : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    {v : M → ℝ} (hv : IsLaneEmdenPLaplaceSolOn I p a q Ω v)
    (hvpos : ∀ x ∈ Ω, 0 < v x) {x : M} (hx : x ∈ Ω)
    (hfx : 0 < ‖mgradient I (logTransform p v) x‖ ^ 2) :
    let u : M → ℝ := logTransform p v
    let f : M → ℝ := fun y ↦ ‖mgradient I u y‖ ^ 2
    let n : ℕ := Module.finrank ℝ E
    2 * α * f x ^ (α + p / 2) / ((n : ℝ) - 1) -
        2 * ((n : ℝ) - 1) * α * κ * f x ^ (α + p / 2 - 1) -
        α * bochnerC1 n p * f x ^ (α + p / 2 - 3 / 2) * ‖mgradient I f x‖ ≤
      linearizedPLaplaceDiv I p u (fun y ↦ f y ^ α) x := by
  intro u f n
  have hf_pos : 0 < f x := hfx
  have hnorm := (lemma3_1_case1_normalized hn hp hα hcond hΩ hRic hv hvpos hx hfx).2.2
  exact le_of_eq_of_le (by ring) (unnormalize_bochner_rhs hf_pos (by linarith : 0 < α) hnorm).2

/-! ### 2. Second parameter regime (`Cond2`) -/

/-- Explicit-threshold pointwise linearized `p`-Laplace Bochner estimate in the second parameter
regime: under `2 ≤ n`, `1 < p`, `Cond2 n p q`, `alpha0Case2 n p q ≤ α`, and `Ric ≥ -(n - 1) κ` on
an open set `Ω`, at every `x ∈ Ω` where `f x = ‖∇u(x)‖^2 > 0` for `u = logTransform p v`, one has
`0 < betaParam n p q α`, interior `C³`/`C²` regularity of `u` and `f` at `x`, and both the
normalized and un-normalized pointwise lower bounds on `ℒ_u(f^α)(x)`. -/
theorem lemma3_1_case2_explicit
    (hn : 2 ≤ Module.finrank ℝ E) {p a q κ α : ℝ} (hp : 1 < p)
    (hq : Cond2 (Module.finrank ℝ E) p q)
    (hα : alpha0Case2 (Module.finrank ℝ E) p q ≤ α) {Ω : Set M} (hΩ : IsOpen Ω)
    (hRic : ∀ x ∈ Ω, ∀ V : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    {v : M → ℝ} (hv : IsLaneEmdenPLaplaceSolOn I p a q Ω v)
    (hvpos : ∀ x ∈ Ω, 0 < v x) {x : M} (hx : x ∈ Ω)
    (hfx : 0 < ‖mgradient I (logTransform p v) x‖ ^ 2) :
    let u : M → ℝ := logTransform p v
    let f : M → ℝ := fun y ↦ ‖mgradient I u y‖ ^ 2
    let n : ℕ := Module.finrank ℝ E
    0 < betaParam n p q α ∧
      ContMDiffAt I 𝓘(ℝ) 3 u x ∧
      ContMDiffAt I 𝓘(ℝ) 2 f x ∧
      betaParam n p q α * f x ^ 2 - ((n : ℝ) - 1) * κ * f x -
          (bochnerC1 n p / 2) * ‖mgradient I f x‖ * f x ^ ((1 : ℝ) / 2) ≤
        f x ^ (2 - α - p / 2) / (2 * α) *
          linearizedPLaplaceDiv I p u (fun y ↦ f y ^ α) x ∧
      2 * α * betaParam n p q α * f x ^ (α + p / 2) -
          2 * α * ((n : ℝ) - 1) * κ * f x ^ (α + p / 2 - 1) -
          α * bochnerC1 n p * f x ^ (α + p / 2 - 3 / 2) * ‖mgradient I f x‖ ≤
        linearizedPLaplaceDiv I p u (fun y ↦ f y ^ α) x := by
  intro u f n
  have hα1 : 1 ≤ α := (one_le_alpha0Case2 n p q).trans hα
  obtain ⟨hu_cd3, hf_cd2, -, hmaster⟩ :=
    logTransform_bochner_master I hn hp hα1 hΩ hRic hv hvpos hx hfx
  set S : ℝ := (p - 1) ^ (p - 1) * Real.exp (logParamC p q * u x) * f x ^ (1 - p / 2)
  have halg :=
    bochner_algebraic_case2 (q := q) hn hp hα1 (a * S) (normalizedHessianGrad I u x) (f x)
  have hnorm :
      betaParam n p q α * f x ^ 2 - ((n : ℝ) - 1) * κ * f x -
          (bochnerC1 n p / 2) * ‖mgradient I f x‖ * f x ^ ((1 : ℝ) / 2) ≤
        f x ^ (2 - α - p / 2) / (2 * α) *
          linearizedPLaplaceDiv I p u (fun y ↦ f y ^ α) x := by
    rw [bochnerC1_def]; linarith
  have hf_pos : 0 < f x := hfx
  exact ⟨betaParam_pos_of_cond2 hn hp hq hα, hu_cd3, hf_cd2, hnorm,
    le_of_eq_of_le (by ring) (unnormalize_bochner_rhs hf_pos (by linarith : 0 < α) hnorm).2⟩

/-- Existentially quantified second-regime pointwise linearized `p`-Laplace Bochner estimate: for
`2 ≤ n`, `1 < p`, and `Cond2 n p q`, there exists `α₀ > 0` depending only on `(n, p, q)` such that
for every `α ≥ α₀`, `0 < betaParam n p q α` and every positive weak solution `v` of
`Δ_p v + a v^q = 0` on any open subset `Ω ⊆ M` with `Ric ≥ -(n - 1) κ` satisfies the pointwise
lower bound on `ℒ_u(f^α)(x)` wherever `f x = ‖∇u(x)‖^2 > 0`. -/
theorem lemma3_1_case2
    (hn : 2 ≤ Module.finrank ℝ E) {p q : ℝ} (hp : 1 < p)
    (hq : Cond2 (Module.finrank ℝ E) p q) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ≥ α₀,
      0 < betaParam (Module.finrank ℝ E) p q α ∧
      ∀ {a κ : ℝ} {Ω : Set M}, IsOpen Ω →
        (∀ x ∈ Ω, ∀ V : TangentSpace I x,
          -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
            (leviCivitaConnection I M).ricciTensor x V V) →
        ∀ {v : M → ℝ}, IsLaneEmdenPLaplaceSolOn I p a q Ω v → (∀ x ∈ Ω, 0 < v x) →
          ∀ x ∈ Ω, 0 < ‖mgradient I (logTransform p v) x‖ ^ 2 →
            2 * α * betaParam (Module.finrank ℝ E) p q α *
                (‖mgradient I (logTransform p v) x‖ ^ 2) ^ (α + p / 2) -
              2 * α * ((Module.finrank ℝ E : ℝ) - 1) * κ *
                (‖mgradient I (logTransform p v) x‖ ^ 2) ^ (α + p / 2 - 1) -
              α * bochnerC1 (Module.finrank ℝ E) p *
                (‖mgradient I (logTransform p v) x‖ ^ 2) ^ (α + p / 2 - 3 / 2) *
                ‖mgradient I (fun y ↦ ‖mgradient I (logTransform p v) y‖ ^ 2) x‖ ≤
              linearizedPLaplaceDiv I p (logTransform p v)
                (fun y ↦ (‖mgradient I (logTransform p v) y‖ ^ 2) ^ α) x := by
  refine ⟨alpha0Case2 (Module.finrank ℝ E) p q, ?_, fun α hα ↦ ⟨?_, ?_⟩⟩
  · linarith [two_le_alpha0Case2 (Module.finrank ℝ E) p q]
  · exact betaParam_pos_of_cond2 hn hp hq hα
  · intro a κ Ω hΩ hRic v hv hvpos x hx hfx
    exact (lemma3_1_case2_explicit hn hp hq hα hΩ hRic hv hvpos hx hfx).2.2.2.2

/-! ### 3. Unified `(n, p, q)`-only Bochner bounds (`AdmissibleParams`) -/

/-- Unified `(n, p, q)`-only normalized pointwise Bochner estimate: under `2 ≤ n`, `1 < p`,
`AdmissibleParams n a p q`, and `Ric ≥ -(n - 1) κ` on an open set `Ω`, at every `x ∈ Ω` where
`f x = ‖∇u(x)‖^2 > 0` for `u = logTransform p v`, `u` is `C³` at `x`, `f` is `C²` at `x`, and
`ℒ_u(f^(heAlpha0 n p q))(x)` satisfies the normalized Bochner inequality with `(n, p, q)`-only
leading coefficient `heBeta n p q`. -/
theorem lemma3_1_unified_normalized
    (hn : 2 ≤ Module.finrank ℝ E) {p a q κ : ℝ} (hp : 1 < p)
    (hadm : AdmissibleParams (Module.finrank ℝ E) a p q) {Ω : Set M} (hΩ : IsOpen Ω)
    (hRic : ∀ x ∈ Ω, ∀ V : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    {v : M → ℝ} (hv : IsLaneEmdenPLaplaceSolOn I p a q Ω v)
    (hvpos : ∀ x ∈ Ω, 0 < v x) {x : M} (hx : x ∈ Ω)
    (hfx : 0 < ‖mgradient I (logTransform p v) x‖ ^ 2) :
    let n : ℕ := Module.finrank ℝ E
    let u : M → ℝ := logTransform p v
    let f : M → ℝ := fun y ↦ ‖mgradient I u y‖ ^ 2
    ContMDiffAt I 𝓘(ℝ) 3 u x ∧
      ContMDiffAt I 𝓘(ℝ) 2 f x ∧
      heBeta n p q * f x ^ 2 - ((n : ℝ) - 1) * κ * f x -
          (bochnerC1 n p / 2) * ‖mgradient I f x‖ * f x ^ ((1 : ℝ) / 2) ≤
        f x ^ (2 - heAlpha0 n p q - p / 2) / (2 * heAlpha0 n p q) *
          linearizedPLaplaceDiv I p u (fun y ↦ f y ^ heAlpha0 n p q) x := by
  intro n u f
  obtain ⟨hu_cd3, hf_cd2, hS_pos, hmaster⟩ :=
    logTransform_bochner_master I hn hp (one_le_heAlpha0 n p q) hΩ hRic hv hvpos hx hfx
  have halg :=
    bochner_algebraic_unified hn hp hfx.le hS_pos.le hadm (normalizedHessianGrad I u x)
  refine ⟨hu_cd3, hf_cd2, ?_⟩
  rw [bochnerC1_def]; linarith

/-- Unified `(n, p, q)`-only un-normalized pointwise Bochner estimate: under `2 ≤ n`, `1 < p`,
`AdmissibleParams n a p q`, and `Ric ≥ -(n - 1) κ` on an open set `Ω`, at every `x ∈ Ω` where
`f x = ‖∇u(x)‖^2 > 0` for `u = logTransform p v`, both the factored and expanded un-normalized
pointwise lower bounds hold for `ℒ_u(f^(heAlpha0 n p q))(x)` with the sharp `-(n - 1) κ` curvature
term. -/
theorem lemma3_1_unified
    (hn : 2 ≤ Module.finrank ℝ E) {p a q κ : ℝ} (hp : 1 < p)
    (hadm : AdmissibleParams (Module.finrank ℝ E) a p q) {Ω : Set M} (hΩ : IsOpen Ω)
    (hRic : ∀ x ∈ Ω, ∀ V : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    {v : M → ℝ} (hv : IsLaneEmdenPLaplaceSolOn I p a q Ω v)
    (hvpos : ∀ x ∈ Ω, 0 < v x) {x : M} (hx : x ∈ Ω)
    (hfx : 0 < ‖mgradient I (logTransform p v) x‖ ^ 2) :
    let n : ℕ := Module.finrank ℝ E
    let u : M → ℝ := logTransform p v
    let f : M → ℝ := fun y ↦ ‖mgradient I u y‖ ^ 2
    let α₀ : ℝ := heAlpha0 n p q
    let β : ℝ := heBeta n p q
    2 * α₀ * f x ^ (α₀ + p / 2 - 2) *
        (β * f x ^ 2 - ((n : ℝ) - 1) * κ * f x -
          (bochnerC1 n p / 2) * f x ^ ((1 : ℝ) / 2) * ‖mgradient I f x‖) ≤
      linearizedPLaplaceDiv I p u (fun y ↦ f y ^ α₀) x ∧
    2 * α₀ * β * f x ^ (α₀ + p / 2) -
        2 * α₀ * ((n : ℝ) - 1) * κ * f x ^ (α₀ + p / 2 - 1) -
        α₀ * bochnerC1 n p * f x ^ (α₀ + p / 2 - 3 / 2) * ‖mgradient I f x‖ ≤
      linearizedPLaplaceDiv I p u (fun y ↦ f y ^ α₀) x := by
  intro n u f α₀ β
  have hf_pos : 0 < f x := hfx
  have hnorm := (lemma3_1_unified_normalized hn hp hadm hΩ hRic hv hvpos hx hfx).2.2
  obtain ⟨hun1, hun2⟩ :=
    unnormalize_bochner_rhs hf_pos (by linarith [two_le_heAlpha0 n p q] : 0 < α₀) hnorm
  exact ⟨hun1, le_of_eq_of_le (by ring) hun2⟩

/-- Nonnegative-curvature specialization of `lemma3_1_unified`: when `0 ≤ κ`, the factored unified
Bochner lower bound also holds with `-2 * (n - 1) * κ * f x` inside the parentheses. -/
theorem lemma3_1_unified_of_nonneg_curv
    (hn : 2 ≤ Module.finrank ℝ E) {p a q κ : ℝ} (hp : 1 < p) (hκ : 0 ≤ κ)
    (hadm : AdmissibleParams (Module.finrank ℝ E) a p q) {Ω : Set M} (hΩ : IsOpen Ω)
    (hRic : ∀ x ∈ Ω, ∀ V : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    {v : M → ℝ} (hv : IsLaneEmdenPLaplaceSolOn I p a q Ω v)
    (hvpos : ∀ x ∈ Ω, 0 < v x) {x : M} (hx : x ∈ Ω)
    (hfx : 0 < ‖mgradient I (logTransform p v) x‖ ^ 2) :
    let n : ℕ := Module.finrank ℝ E
    let u : M → ℝ := logTransform p v
    let f : M → ℝ := fun y ↦ ‖mgradient I u y‖ ^ 2
    let α₀ : ℝ := heAlpha0 n p q
    let β : ℝ := heBeta n p q
    2 * α₀ * f x ^ (α₀ + p / 2 - 2) *
        (β * f x ^ 2 - 2 * ((n : ℝ) - 1) * κ * f x -
          (bochnerC1 n p / 2) * f x ^ ((1 : ℝ) / 2) * ‖mgradient I f x‖) ≤
      linearizedPLaplaceDiv I p u (fun y ↦ f y ^ α₀) x := by
  intro n u f α₀ β
  have hsharp := (lemma3_1_unified hn hp hadm hΩ hRic hv hvpos hx hfx).1
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hα₀_pos : 0 < α₀ := by linarith [two_le_heAlpha0 n p q]
  have hfac : 0 ≤ 2 * α₀ * f x ^ (α₀ + p / 2 - 2) :=
    mul_nonneg (mul_pos two_pos hα₀_pos).le (Real.rpow_nonneg hfx.le _)
  have hcurv : 0 ≤ ((n : ℝ) - 1) * κ * f x := mul_nonneg (mul_nonneg (by linarith) hκ) hfx.le
  exact (mul_le_mul_of_nonneg_left (by linarith) hfac).trans hsharp

end PointwiseBochner

end Papers.arxiv_2304_08238

end
