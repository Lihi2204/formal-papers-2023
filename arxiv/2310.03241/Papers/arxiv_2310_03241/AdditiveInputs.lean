module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Alon Duvall and Eduardo Sontag, "Global exponential stability
(and contraction of an unforced system) does not imply entrainment to periodic
inputs", arXiv:2310.03241, https://arxiv.org/abs/2310.03241. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.RiemannianContraction.Basic

/-!
# Additive Inputs, Constant Metrics, and Bounded Controls (`arXiv:2310.03241`, Section 4)

This module formalizes Section 4 (*Constant and non-constant inputs, and entrainment*) of
Alon Duvall and Eduardo Sontag, *"Global exponential stability (and contraction of an unforced
system) does not imply entrainment to periodic inputs"*
([arXiv:2310.03241](https://arxiv.org/abs/2310.03241)), modeled on `EuclideanSpace ℝ ι` with
`Matrix ι ι ℝ` Riemannian metric fields from `PaperLib.Analysis.RiemannianContraction.Basic`:

1. **Section 4.1 — Connecting constant and non-constant additive inputs (`thm:additive`)**:
   - `isUniformlyContractiveOn_const_add_iff`: additive contraction-operator decomposition
     characterizing uniform contractivity over constant inputs `c ∈ U`.
   - `isTimeUniformlyContractiveOn_add_of_const` and
     `isTimeUniformlyContractiveOn_univ_add_of_const`: uniform contractivity over constant
     additive inputs in `U` implies uniform contractivity along arbitrary time-varying inputs
     taking values in `U`.
   - `isUniformlyContractiveOn_add_eval_of_const` and the sharp equivalence
     `isUniformlyContractiveOn_const_add_iff_forall_time`.
2. **Section 4.2 — Direct scaling proof that arbitrary additive constants force a constant metric
   (`thm: all c implies constant M`)**:
   - `exists_inner_riemannianContractOp_add_const_pos_of_nonconst`: if `M` is `C¹`, pointwise
     symmetric, and non-constant, scaling a direction `c` with `zᵀ (D_c M)(x) z > 0` makes the
     quadratic form of `Matrix.riemannianContractOp M (fun y ↦ f y + c) x` strictly positive.
   - `exists_not_riemannianContractOp_add_const_nonpos_of_nonconst`,
     `const_metric_of_forall_riemannianContractOp_add_const_nonpos`,
     `exists_not_isContractionMetric_add_const_by_scaling`, and
     `const_metric_of_isUniformlyContractiveOn_univ_const_add`.
3. **Section 4.3 — Bounded additive controls admit non-constant contraction metrics**:
   - Gaussian perturbation family `boundedAdditiveEps` ($\epsilon_m(x) = e^{-x^2/m}$), scalar
     metric `boundedAdditiveScalarM` ($M_m(x) = 1 + \epsilon_m(x)$), and `1 × 1` metric field
     `boundedAdditiveMetric` on `EuclideanSpace ℝ (Fin 1)`.
   - Exact contraction-operator identity `riemannianContractOp_boundedAdditiveMetric_apply` and
     characterization `riemannianContractOp_boundedAdditiveMetric_le_neg_iff`.
   - Sharp uniform bound `sub_mul_deriv_boundedAdditiveEps_le`
     ($(c - r)\epsilon_m'(r) \le 2 e^{-1} + 2 R / \sqrt{m}$), explicit closed-ball contraction
     theorem `isUniformlyContractiveOn_closedBall_boundedAdditiveMetric`, and Section 4.3's
     Proposition (`exists_nonconst_boundedAdditiveMetric_of_isBounded` and
     `exists_nonconst_isUniformlyContractiveOn_of_isBounded`).
   - Witness at $x = \sqrt{m}$ (`sub_mul_deriv_boundedAdditiveEps_sqrt`,
     `not_tendstoUniformly_sub_mul_deriv_boundedAdditiveEps`) showing that
     $(c - x)\epsilon_m'(x)$ does not converge uniformly on $\mathbb{R}$ to $0$ as $m \to \infty$.
4. **Concrete non-vacuity and sharpness witnesses**:
   - Time-varying `Fin 2` witness `isTimeUniformlyContractiveOn_neg_id_sin_cos_fin_two`.
   - Explicit `m = 400` non-constant metric witness on `Metric.closedBall 0 1`
     (`isUniformlyContractiveOn_boundedAdditiveMetric_four_hundred`) paired with an explicit
     outside constant input `c = -100` breaking contraction at `x = 20`
     (`not_isContractionMetric_boundedAdditiveMetric_four_hundred_neg_hundred`).

## Main declarations

- `isUniformlyContractiveOn_const_add_iff`,
  `isTimeUniformlyContractiveOn_add_of_const`,
  `isTimeUniformlyContractiveOn_univ_add_of_const`,
  `isUniformlyContractiveOn_add_eval_of_const`,
  `isUniformlyContractiveOn_const_add_iff_forall_time`.
- `exists_inner_riemannianContractOp_add_const_pos_of_nonconst`,
  `exists_not_riemannianContractOp_add_const_nonpos_of_nonconst`,
  `const_metric_of_forall_riemannianContractOp_add_const_nonpos`,
  `exists_not_isContractionMetric_add_const_by_scaling`,
  `const_metric_of_isUniformlyContractiveOn_univ_const_add`.
- `boundedAdditiveEps`, `boundedAdditiveEps_def`, `boundedAdditiveEps_zero_right`,
  `hasDerivAt_boundedAdditiveEps`, `deriv_boundedAdditiveEps`,
  `sub_mul_deriv_boundedAdditiveEps`.
- `boundedAdditiveScalarM`, `boundedAdditiveScalarM_def`,
  `boundedAdditiveScalarM_zero_right`, `boundedAdditiveMetric`,
  `boundedAdditiveMetric_def`, `boundedAdditiveMetric_apply`,
  `exists_boundedAdditiveMetric_ne`, `isUniformlyPosDef_boundedAdditiveMetric`,
  `contDiff_boundedAdditiveMetric`.
- `riemannianContractOp_boundedAdditiveMetric_apply`,
  `riemannianContractOp_boundedAdditiveMetric_le_neg_iff`,
  `two_mul_exp_neg_one_lt_one`, `sub_mul_deriv_boundedAdditiveEps_le`,
  `isUniformlyContractiveOn_closedBall_boundedAdditiveMetric`,
  `exists_nonconst_boundedAdditiveMetric_of_isBounded`,
  `exists_nonconst_isUniformlyContractiveOn_of_isBounded`.
- `sub_mul_deriv_boundedAdditiveEps_sqrt`,
  `sub_mul_deriv_boundedAdditiveEps_zero_sqrt`,
  `not_tendstoUniformly_sub_mul_deriv_boundedAdditiveEps`.
- `isTimeUniformlyContractiveOn_neg_id_sin_cos_fin_two`,
  `isUniformlyContractiveOn_boundedAdditiveMetric_four_hundred`,
  `not_isContractionMetric_boundedAdditiveMetric_four_hundred_neg_hundred`.

## Source correspondence

- `root.tex` (`arXiv:2310.03241`), Section 4 (lines 311–415):
  - Section 4.1, Theorem 1 (, lines 318–350):
    `isUniformlyContractiveOn_const_add_iff`, `isTimeUniformlyContractiveOn_add_of_const`,
    `isTimeUniformlyContractiveOn_univ_add_of_const`,
    `isUniformlyContractiveOn_add_eval_of_const`, and
    `isUniformlyContractiveOn_const_add_iff_forall_time`. (The periodic-entrainment remark on
    lines 351–354 connects to Section 5.2's metric-space contraction framework.)
  - Section 4.2, Theorem 2 (, lines 363–384):
    direct directional-derivative scaling proof via
    `exists_inner_riemannianContractOp_add_const_pos_of_nonconst`,
    `exists_not_riemannianContractOp_add_const_nonpos_of_nonconst`, and
    `exists_not_isContractionMetric_add_const_by_scaling` (complementing Section 5.1 Example 2's
    asymptotic proof in `Papers.arxiv-2310.03241.GeneralConstantMetric`).
  - Section 4.3, Proposition 1 (lines 390–415):
    `boundedAdditiveEps`, `boundedAdditiveScalarM`, `boundedAdditiveMetric`,
    `riemannianContractOp_boundedAdditiveMetric_le_neg_iff`,
    `sub_mul_deriv_boundedAdditiveEps_le`,
    `exists_nonconst_boundedAdditiveMetric_of_isBounded`, and
    `exists_nonconst_isUniformlyContractiveOn_of_isBounded`.

## Formalization Notes

- In Section 4.3 (`root.tex`, line 413, `arXiv:2310.03241`), the proof of Proposition 1 states that
  for a bounded set $B$, $(c - x)\epsilon_m'(x) = \frac{-2x(c - x)}{m} e^{-x^2/m}$ converges
  uniformly in $x \in \mathbb{R}$ to $0$ as $m \to \infty$. Evaluating at $x = \sqrt{m}$ ($m > 0$)
  gives $(c - \sqrt{m})\epsilon_m'(\sqrt{m}) = 2(1 - c/\sqrt{m})e^{-1} \to 2e^{-1} > 0$ (and equals
  $2e^{-1}$ for every $m > 0$ when $c = 0$), refuting uniform convergence to $0$ on $\mathbb{R}$
  (`sub_mul_deriv_boundedAdditiveEps_sqrt` and
  `not_tendstoUniformly_sub_mul_deriv_boundedAdditiveEps`). Because $2e^{-1} < 1$, the sharp
  global bound $(c - x)\epsilon_m'(x) \le 2e^{-1} + 2R/\sqrt{m}$
  (`sub_mul_deriv_boundedAdditiveEps_le`) still yields $(c - x)\epsilon_m'(x) \le 1 <
  1 + \epsilon_m(x)$ for sufficiently large $m$, so Proposition 1 holds as stated.
-/

@[expose] public section

namespace Papers.arxiv_2310_03241

open Filter Function Metric PaperLib PaperLib.ODE Set
open scoped InnerProductSpace MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Connecting Constant and Non-Constant Additive Inputs (Section 4.1) -/

section ConstantToTimeVarying

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Decomposition characterization of uniform contractivity over constant additive inputs `c ∈ U`
(matching equations (339)–(341) in `arXiv:2310.03241`, Section 4.1): when `U` is nonempty,
`IsUniformlyContractiveOn (fun c x ↦ f x + c) U M β` holds if and only if `f` and `M` are `C¹`,
`M` is uniformly positive definite, `0 < β`, and
`riemannianContractOp M f x + metricDirDeriv M c x ≤ -(β • M x)` for all `c ∈ U` and `x`. -/
theorem isUniformlyContractiveOn_const_add_iff
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {U : Set (EuclideanSpace ℝ ι)} (hU : U.Nonempty)
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {β : ℝ} :
    IsUniformlyContractiveOn (fun c x ↦ f x + c) U M β ↔
      ContDiff ℝ 1 f ∧ ContDiff ℝ 1 M ∧ Matrix.IsUniformlyPosDef M ∧ 0 < β ∧
        ∀ c ∈ U, ∀ x,
          Matrix.riemannianContractOp M f x + Matrix.metricDirDeriv M c x ≤ -(β • M x) := by
  rw [isUniformlyContractiveOn_iff]
  constructor
  · rintro ⟨hM_c1, hM_pd, hβ, hcon⟩
    obtain ⟨c₀, hc₀⟩ := hU
    have hf_c1 : ContDiff ℝ 1 f := by
      have hadd : ContDiff ℝ 1 (fun x ↦ f x + c₀) := (hcon c₀ hc₀).1
      simpa only [add_sub_cancel_right] using hadd.sub (contDiff_const (c := c₀))
    refine ⟨hf_c1, hM_c1, hM_pd, hβ, fun c hc x ↦ ?_⟩
    rw [← Matrix.riemannianContractOp_add_const]
    exact (hcon c hc).2 x
  · rintro ⟨hf_c1, hM_c1, hM_pd, hβ, hcon⟩
    refine ⟨hM_c1, hM_pd, hβ, fun c hc ↦ ⟨hf_c1.add contDiff_const, fun x ↦ ?_⟩⟩
    rw [Matrix.riemannianContractOp_add_const]
    exact hcon c hc x

/-- **Theorem 1 (`thm:additive`)**: if an additive-input system `x' = f x + u` is uniformly
contractive with respect to `M` at rate `β` over all constant inputs `c ∈ U`, then for every
time-varying input `u : ℝ → EuclideanSpace ℝ ι` taking values in `U` on `S : Set ℝ`, the forced
system `x' = f x + u t` is uniformly contractive on `S` with respect to `M` at rate `β`. -/
theorem isTimeUniformlyContractiveOn_add_of_const
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {U : Set (EuclideanSpace ℝ ι)}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {β : ℝ}
    (hf : IsUniformlyContractiveOn (fun c x ↦ f x + c) U M β)
    {u : ℝ → EuclideanSpace ℝ ι} {S : Set ℝ} (hu : ∀ t ∈ S, u t ∈ U) :
    IsTimeUniformlyContractiveOn (fun t x ↦ f x + u t) S M β :=
  hf.comp_input hu

/-- **Theorem 1 (`thm:additive`, all-time specialization)**: uniform contractivity over constant
additive inputs `c ∈ U` implies `IsTimeUniformlyContractiveOn` on `Set.univ` for every input signal
`u : ℝ → EuclideanSpace ℝ ι` satisfying `∀ t, u t ∈ U`. -/
theorem isTimeUniformlyContractiveOn_univ_add_of_const
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {U : Set (EuclideanSpace ℝ ι)}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {β : ℝ}
    (hf : IsUniformlyContractiveOn (fun c x ↦ f x + c) U M β)
    {u : ℝ → EuclideanSpace ℝ ι} (hu : ∀ t, u t ∈ U) :
    IsTimeUniformlyContractiveOn (fun t x ↦ f x + u t) Set.univ M β :=
  isTimeUniformlyContractiveOn_add_of_const hf fun t _ ↦ hu t

/-- Uniform contractivity over constant additive inputs `c ∈ U` implies uniform contractivity of the
frozen-time family `(u, x) ↦ f x + u t₀` at any `t₀ ∈ S` over the admissible input space
`{u : ℝ → EuclideanSpace ℝ ι | ∀ t ∈ S, u t ∈ U}`. -/
theorem isUniformlyContractiveOn_add_eval_of_const
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {U : Set (EuclideanSpace ℝ ι)}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {β : ℝ}
    (hf : IsUniformlyContractiveOn (fun c x ↦ f x + c) U M β)
    {S : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ S) :
    IsUniformlyContractiveOn (fun (u : ℝ → EuclideanSpace ℝ ι) x ↦ f x + u t₀)
      {u | ∀ t ∈ S, u t ∈ U} M β := by
  rw [isUniformlyContractiveOn_iff] at hf ⊢
  rcases hf with ⟨hM_c1, hM_pd, hβ, hcon⟩
  exact ⟨hM_c1, hM_pd, hβ, fun u hu ↦ hcon (u t₀) (hu t₀ ht₀)⟩

/-- Sharp equivalence on nonempty `U` and nonempty time domain `S`: uniform contractivity over
constant additive inputs in `U` is equivalent to time-uniform contractivity on `S` for all
time-varying inputs taking values in `U` on `S`. -/
theorem isUniformlyContractiveOn_const_add_iff_forall_time
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {U : Set (EuclideanSpace ℝ ι)} (hU : U.Nonempty)
    {S : Set ℝ} (hS : S.Nonempty)
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {β : ℝ} :
    IsUniformlyContractiveOn (fun c x ↦ f x + c) U M β ↔
      ∀ u : ℝ → EuclideanSpace ℝ ι, (∀ t ∈ S, u t ∈ U) →
        IsTimeUniformlyContractiveOn (fun t x ↦ f x + u t) S M β := by
  constructor
  · exact fun hf u hu ↦ isTimeUniformlyContractiveOn_add_of_const hf hu
  · intro hall
    obtain ⟨c₀, hc₀⟩ := hU
    obtain ⟨t₀, ht₀⟩ := hS
    have h0 := hall (fun _ ↦ c₀) (fun _ _ ↦ hc₀)
    rw [isTimeUniformlyContractiveOn_iff] at h0
    rcases h0 with ⟨hM_c1, hM_pd, hβ, _⟩
    rw [isUniformlyContractiveOn_iff]
    refine ⟨hM_c1, hM_pd, hβ, fun c hc ↦ ?_⟩
    have hc_time := hall (fun _ ↦ c) (fun _ _ ↦ hc)
    rw [isTimeUniformlyContractiveOn_iff] at hc_time
    exact hc_time.2.2.2 t₀ ht₀

end ConstantToTimeVarying

/-! ### 2. Direct Scaling Proof of Metric Constancy (Section 4.2) -/

section DirectScalingConstancy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma exists_inner_ne_zero_of_isSymm_ne_zero {D : Matrix ι ι ℝ}
    (hD_symm : D.IsSymm) (hD_ne : D ≠ 0) :
    ∃ z : EuclideanSpace ℝ ι, ⟪z, D.toEuclideanLin z⟫_ℝ ≠ 0 := by
  by_contra! hzero
  have hbilin : ∀ x y : EuclideanSpace ℝ ι, ⟪x, D.toEuclideanLin y⟫_ℝ = 0 := fun x y ↦ by
    have hxy := hzero (x + y)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hzero x, hzero y,
      Matrix.inner_toEuclideanLin_comm_of_isSymm hD_symm y x] at hxy
    linarith
  have hlin : D.toEuclideanLin = 0 := LinearMap.ext fun y ↦
    ext_inner_left ℝ fun x ↦ by simpa using hbilin x y
  exact hD_ne (by simpa using congrArg Matrix.toEuclideanLin.symm hlin)

/-- Direct scaling lemma (`arXiv:2310.03241`, Section 4.2, lines 377–382): if `M` is `C¹`,
pointwise symmetric, and non-constant, then for any vector field `f`, there exist `c ≠ 0`, `x`, and
`z ≠ 0` such that the quadratic form `⟪z, (riemannianContractOp M (fun y ↦ f y + c) x) z⟫_ℝ` is
strictly positive. -/
theorem exists_inner_riemannianContractOp_add_const_pos_of_nonconst
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hM_c1 : ContDiff ℝ 1 M) (hM_symm : ∀ x, (M x).IsSymm)
    (hnonconst : ∃ x y : EuclideanSpace ℝ ι, M x ≠ M y)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    ∃ c x z : EuclideanSpace ℝ ι, c ≠ 0 ∧ z ≠ 0 ∧
      0 < ⟪z, (Matrix.riemannianContractOp M (fun y ↦ f y + c) x).toEuclideanLin z⟫_ℝ := by
  have hM_diff : Differentiable ℝ M := hM_c1.differentiable one_ne_zero
  have hex_dir : ∃ x c₀ : EuclideanSpace ℝ ι, Matrix.metricDirDeriv M c₀ x ≠ 0 := by
    by_contra! hall_zero
    have hfderiv : ∀ x : EuclideanSpace ℝ ι, fderiv ℝ M x = 0 := fun x ↦
      ContinuousLinearMap.ext fun v ↦ by
        rw [← Matrix.metricDirDeriv_def]
        exact hall_zero x v
    obtain ⟨x, y, hxy⟩ := hnonconst
    exact hxy (is_const_of_fderiv_eq_zero hM_diff hfderiv x y)
  obtain ⟨x, c₀, hc₀_ne⟩ := hex_dir
  obtain ⟨z, hz_quad⟩ := exists_inner_ne_zero_of_isSymm_ne_zero
    (Matrix.isSymm_metricDirDeriv hM_symm c₀ x) hc₀_ne
  have hz_ne : z ≠ 0 := fun hz0 ↦ by simp [hz0] at hz_quad
  let α₀ : ℝ := ⟪z, (Matrix.metricDirDeriv M c₀ x).toEuclideanLin z⟫_ℝ
  let v : EuclideanSpace ℝ ι := if 0 < α₀ then c₀ else -c₀
  have hα_pos : 0 < ⟪z, (Matrix.metricDirDeriv M v x).toEuclideanLin z⟫_ℝ := by
    dsimp only [v]
    split_ifs with hsign
    · exact hsign
    · rw [Matrix.metricDirDeriv_neg_dir, map_neg, LinearMap.neg_apply, inner_neg_right]
      have hlt : α₀ < 0 := lt_of_le_of_ne (not_lt.mp hsign) hz_quad
      linarith
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    simp [hv0] at hα_pos
  set α : ℝ := ⟪z, (Matrix.metricDirDeriv M v x).toEuclideanLin z⟫_ℝ
  set b : ℝ := ⟪z, (Matrix.riemannianContractOp M f x).toEuclideanLin z⟫_ℝ
  obtain ⟨N, hN⟩ := exists_nat_gt (|b| / α)
  let s : ℝ := (N : ℝ) + 1
  have hs_pos : 0 < s := by positivity
  refine ⟨s • v, x, z, smul_ne_zero hs_pos.ne' hv_ne, hz_ne, ?_⟩
  have hgt : |b| / α < s := hN.trans (by dsimp only [s]; linarith)
  have habs_lt : |b| < s * α := (div_lt_iff₀ hα_pos).mp hgt
  have hneg_lt : -(s * α) < b := (abs_lt.mp habs_lt).1
  rw [Matrix.riemannianContractOp_add_const, Matrix.metricDirDeriv_smul_dir,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    inner_add_right, inner_smul_right]
  linarith

/-- Weak-contraction refutation (`arXiv:2310.03241`, Section 4.2, equation (371)): if `M` is `C¹`,
pointwise symmetric, and non-constant, then for any vector field `f`, there exist `c ≠ 0` and `x`
such that `¬ Matrix.riemannianContractOp M (fun y ↦ f y + c) x ≤ 0`. -/
theorem exists_not_riemannianContractOp_add_const_nonpos_of_nonconst
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hM_c1 : ContDiff ℝ 1 M) (hM_symm : ∀ x, (M x).IsSymm)
    (hnonconst : ∃ x y : EuclideanSpace ℝ ι, M x ≠ M y)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    ∃ c x : EuclideanSpace ℝ ι, c ≠ 0 ∧
      ¬ Matrix.riemannianContractOp M (fun y ↦ f y + c) x ≤ 0 := by
  obtain ⟨c, x, z, hc_ne, _, hpos⟩ :=
    exists_inner_riemannianContractOp_add_const_pos_of_nonconst hM_c1 hM_symm hnonconst f
  refine ⟨c, x, hc_ne, fun hle ↦ ?_⟩
  have hA_symm : (Matrix.riemannianContractOp M (fun y ↦ f y + c) x).IsSymm :=
    Matrix.isSymm_riemannianContractOp hM_symm (fun y ↦ f y + c) x
  have hle_quad := (Matrix.le_iff_forall_inner_toEuclideanLin_le
    (Matrix.isHermitian_iff_isSymm.mpr hA_symm) Matrix.isHermitian_zero).mp hle z
  simp only [map_zero, LinearMap.zero_apply, inner_zero_right] at hle_quad
  linarith

/-- Contrapositive weak-contraction constancy theorem: if `M` is `C¹` and pointwise symmetric and
`Matrix.riemannianContractOp M (fun y ↦ f y + c) x ≤ 0` holds for every `c` and `x`, then `M` is
constant. -/
theorem const_metric_of_forall_riemannianContractOp_add_const_nonpos
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hM_c1 : ContDiff ℝ 1 M) (hM_symm : ∀ x, (M x).IsSymm)
    (hcon : ∀ c x : EuclideanSpace ℝ ι, Matrix.riemannianContractOp M (fun y ↦ f y + c) x ≤ 0) :
    ∀ x y : EuclideanSpace ℝ ι, M x = M y := by
  intro x y
  by_contra hxy
  obtain ⟨c, x₀, _, hnot⟩ :=
    exists_not_riemannianContractOp_add_const_nonpos_of_nonconst hM_c1 hM_symm ⟨x, y, hxy⟩ f
  exact hnot (hcon c x₀)

/-- **Theorem 2 (`thm: all c implies constant M`, direct scaling proof)**: if `x' = f x` is
contractive with respect to a non-constant metric `M`, then scaling a constant additive input `c`
yields `c ≠ 0` such that `x' = f x + c` is not contractive with respect to `M` at any rate `β`. -/
theorem exists_not_isContractionMetric_add_const_by_scaling
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {β₀ : ℝ}
    (hf : IsContractionMetric f M β₀)
    (hnonconst : ∃ x y : EuclideanSpace ℝ ι, M x ≠ M y) :
    ∃ c : EuclideanSpace ℝ ι, c ≠ 0 ∧
      ∀ β : ℝ, ¬ IsContractionMetric (fun x ↦ f x + c) M β := by
  rw [isContractionMetric_iff] at hf
  rcases hf with ⟨_, hM_c1, hM_pd, _, _⟩
  obtain ⟨c, x, hc_ne, hnot_nonpos⟩ :=
    exists_not_riemannianContractOp_add_const_nonpos_of_nonconst hM_c1 hM_pd.isSymm hnonconst f
  refine ⟨c, hc_ne, fun β hcon ↦ hnot_nonpos ?_⟩
  rw [isContractionMetric_iff] at hcon
  rcases hcon with ⟨_, _, _, hβ_pos, hle⟩
  have hneg_nonpos : -(β • M x) ≤ 0 := by
    rw [Matrix.le_iff, sub_neg_eq_add, zero_add]
    exact (hM_pd.posSemidef x).smul hβ_pos.le
  exact (hle x).trans hneg_nonpos

/-- If `x' = f x + c` is uniformly contractive on `Set.univ` with respect to `M`, then `M` must be
constant. -/
theorem const_metric_of_isUniformlyContractiveOn_univ_const_add
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {β : ℝ}
    (hf : IsUniformlyContractiveOn (fun c x ↦ f x + c) Set.univ M β) :
    ∀ x y : EuclideanSpace ℝ ι, M x = M y := by
  have h0 : IsContractionMetric f M β := by
    simpa only [add_zero] using hf.isContractionMetric (Set.mem_univ (0 : EuclideanSpace ℝ ι))
  intro x y
  by_contra hxy
  obtain ⟨c, _, hnot⟩ := exists_not_isContractionMetric_add_const_by_scaling h0 ⟨x, y, hxy⟩
  exact hnot β (hf.isContractionMetric (Set.mem_univ c))

end DirectScalingConstancy

/-! ### 3. Bounded Additive Controls Admit Non-Constant Contraction Metrics (Section 4.3) -/

section BoundedAdditiveControls

/-- Gaussian scalar metric perturbation `ε_m(x) = exp(-x^2 / m)` from Section 4.3
(`arXiv:2310.03241`, line 409). -/
noncomputable def boundedAdditiveEps (m x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / m)

/-- Definitional unfolding of `boundedAdditiveEps`. -/
theorem boundedAdditiveEps_def (m x : ℝ) :
    boundedAdditiveEps m x = Real.exp (-(x ^ 2) / m) := rfl

@[simp, grind =]
theorem boundedAdditiveEps_zero_right (m : ℝ) : boundedAdditiveEps m 0 = 1 := by
  simp [boundedAdditiveEps_def]

/-- `boundedAdditiveEps m x` is strictly positive everywhere. -/
theorem boundedAdditiveEps_pos (m x : ℝ) : 0 < boundedAdditiveEps m x :=
  Real.exp_pos _

/-- For `0 < m`, `boundedAdditiveEps m x ≤ 1` for all `x : ℝ`. -/
theorem boundedAdditiveEps_le_one {m : ℝ} (hm : 0 < m) (x : ℝ) :
    boundedAdditiveEps m x ≤ 1 := by
  rw [boundedAdditiveEps_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) hm.le

/-- Derivative of `boundedAdditiveEps m` at `r : ℝ`. -/
theorem hasDerivAt_boundedAdditiveEps (m r : ℝ) :
    HasDerivAt (boundedAdditiveEps m) ((-2 * r / m) * Real.exp (-(r ^ 2) / m)) r := by
  have hinner : HasDerivAt (fun t : ℝ ↦ -(t ^ 2) / m) (-(2 * r ^ (2 - 1)) / m) r :=
    ((hasDerivAt_pow 2 r).neg).div_const m
  have hexp : HasDerivAt (boundedAdditiveEps m)
      (Real.exp (-(r ^ 2) / m) * (-(2 * r ^ (2 - 1)) / m)) r := hinner.exp
  exact hexp.congr_deriv (by ring)

/-- Explicit `deriv` formula for `boundedAdditiveEps m`. -/
theorem deriv_boundedAdditiveEps (m r : ℝ) :
    deriv (boundedAdditiveEps m) r = (-2 * r / m) * Real.exp (-(r ^ 2) / m) :=
  (hasDerivAt_boundedAdditiveEps m r).deriv

/-- Exact identity `(c - r) * ε_m'(r) = (-2 * r * (c - r) / m) * exp(-r^2 / m)`
(`arXiv:2310.03241`, Section 4.3, line 411). -/
theorem sub_mul_deriv_boundedAdditiveEps (m c r : ℝ) :
    (c - r) * deriv (boundedAdditiveEps m) r =
      (-2 * r * (c - r) / m) * Real.exp (-(r ^ 2) / m) := by
  rw [deriv_boundedAdditiveEps]
  ring

/-- Scalar Riemannian metric coefficient `M_m(x) = 1 + ε_m(x)` (`arXiv:2310.03241`, line 405). -/
noncomputable def boundedAdditiveScalarM (m x : ℝ) : ℝ :=
  1 + boundedAdditiveEps m x

/-- Definitional unfolding of `boundedAdditiveScalarM`. -/
theorem boundedAdditiveScalarM_def (m x : ℝ) :
    boundedAdditiveScalarM m x = 1 + boundedAdditiveEps m x := rfl

@[simp, grind =]
theorem boundedAdditiveScalarM_zero_right (m : ℝ) : boundedAdditiveScalarM m 0 = 2 := by
  norm_num [boundedAdditiveScalarM_def, boundedAdditiveEps_zero_right]

/-- Global strict lower bound `1 < boundedAdditiveScalarM m x`. -/
theorem one_lt_boundedAdditiveScalarM (m x : ℝ) : 1 < boundedAdditiveScalarM m x := by
  rw [boundedAdditiveScalarM_def]
  linarith [boundedAdditiveEps_pos m x]

/-- Global lower bound `1 ≤ boundedAdditiveScalarM m x`. -/
theorem one_le_boundedAdditiveScalarM (m x : ℝ) : 1 ≤ boundedAdditiveScalarM m x :=
  (one_lt_boundedAdditiveScalarM m x).le

/-- For `0 < m`, `boundedAdditiveScalarM m x ≤ 2` for all `x : ℝ`. -/
theorem boundedAdditiveScalarM_le_two {m : ℝ} (hm : 0 < m) (x : ℝ) :
    boundedAdditiveScalarM m x ≤ 2 := by
  rw [boundedAdditiveScalarM_def]
  linarith [boundedAdditiveEps_le_one hm x]

/-- One-dimensional `1 × 1` Riemannian metric field `M_m(x) = (1 + exp(-x_0^2 / m)) • 1` on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def boundedAdditiveMetric (m : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ boundedAdditiveScalarM m (x 0)

/-- Definitional unfolding of `boundedAdditiveMetric`. -/
theorem boundedAdditiveMetric_def (m : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    boundedAdditiveMetric m x = Matrix.of fun _ _ ↦ boundedAdditiveScalarM m (x 0) := rfl

@[simp, grind =]
theorem boundedAdditiveMetric_apply (m : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (i j : Fin 1) :
    boundedAdditiveMetric m x i j = boundedAdditiveScalarM m (x 0) := rfl

private lemma boundedAdditiveMetric_eq_smul (m : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    boundedAdditiveMetric m x =
      boundedAdditiveScalarM m (x 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp

/-- For `0 < m`, `boundedAdditiveMetric m` takes distinct values at `0` and `single 0 1`. -/
theorem boundedAdditiveMetric_zero_ne_single_one {m : ℝ} (hm : 0 < m) :
    boundedAdditiveMetric m 0 ≠
      boundedAdditiveMetric m (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  have hx0 : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
  have hx1 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by
    simp
  rw [boundedAdditiveMetric_apply, boundedAdditiveMetric_apply, hx0, hx1,
    boundedAdditiveScalarM_zero_right, boundedAdditiveScalarM_def, boundedAdditiveEps_def,
    one_pow] at h00
  have hexp_lt : Real.exp (-1 / m) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hm)
  linarith

/-- For `0 < m`, `boundedAdditiveMetric m` is non-constant on `EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_boundedAdditiveMetric_ne {m : ℝ} (hm : 0 < m) :
    ∃ x y : EuclideanSpace ℝ (Fin 1), boundedAdditiveMetric m x ≠ boundedAdditiveMetric m y :=
  ⟨0, EuclideanSpace.single 0 1, boundedAdditiveMetric_zero_ne_single_one hm⟩

/-- `boundedAdditiveMetric m` is uniformly positive definite with lower bound `a = 1`. -/
theorem isUniformlyPosDef_boundedAdditiveMetric (m : ℝ) :
    Matrix.IsUniformlyPosDef (boundedAdditiveMetric m) := by
  rw [Matrix.isUniformlyPosDef_iff]
  refine ⟨fun x ↦ ?_, 1, zero_lt_one, fun x v ↦ ?_⟩
  · ext i j
    fin_cases i
    fin_cases j
    simp
  · have hnorm : ‖v‖ ^ 2 = (v 0) ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq]
    have hinner : ⟪v, (boundedAdditiveMetric m x).toEuclideanLin v⟫_ℝ =
        boundedAdditiveScalarM m (x 0) * (v 0) ^ 2 := by
      simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct]
      ring
    rw [one_mul, hnorm, hinner]
    exact le_mul_of_one_le_left (sq_nonneg (v 0)) (one_le_boundedAdditiveScalarM m (x 0))

/-- `boundedAdditiveMetric m` is `C¹` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem contDiff_boundedAdditiveMetric (m : ℝ) : ContDiff ℝ 1 (boundedAdditiveMetric m) := by
  have hfun : boundedAdditiveMetric m =
      fun x : EuclideanSpace ℝ (Fin 1) ↦
        (1 + Real.exp (-((x 0) ^ 2) / m)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext x i j
    have hmul := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M i j)
      (boundedAdditiveMetric_eq_smul m x)
    simpa only [boundedAdditiveScalarM_def, boundedAdditiveEps_def] using hmul
  rw [hfun]
  have hproj : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hscalar : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦
      1 + Real.exp (-((x 0) ^ 2) / m)) :=
    contDiff_const.add (((hproj.pow 2).neg.div_const m).exp)
  exact hscalar.smul contDiff_const

private lemma differentiableAt_boundedAdditiveMetric (m : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    DifferentiableAt ℝ (boundedAdditiveMetric m) x :=
  (contDiff_boundedAdditiveMetric m).differentiable one_ne_zero x

private lemma metricDirDeriv_boundedAdditiveMetric_apply
    (m : ℝ) (v x : EuclideanSpace ℝ (Fin 1)) :
    Matrix.metricDirDeriv (boundedAdditiveMetric m) v x 0 0 =
      v 0 * deriv (boundedAdditiveEps m) (x 0) := by
  rw [Matrix.metricDirDeriv_apply_entry (differentiableAt_boundedAdditiveMetric m x) v 0 0]
  let π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hscalar : HasDerivAt (boundedAdditiveScalarM m) (deriv (boundedAdditiveEps m) (x 0))
      (x 0) := by
    have hadd := (hasDerivAt_const (x 0) (1 : ℝ)).add (hasDerivAt_boundedAdditiveEps m (x 0))
    rw [zero_add, ← deriv_boundedAdditiveEps] at hadd
    exact hadd
  have hfun : (fun y ↦ boundedAdditiveMetric m y 0 0) = boundedAdditiveScalarM m ∘ π₀ := by
    ext y
    rfl
  have hcomp : HasFDerivAt (fun y ↦ boundedAdditiveMetric m y 0 0)
      (deriv (boundedAdditiveEps m) (x 0) • π₀) x := by
    rw [hfun]
    exact hscalar.comp_hasFDerivAt x π₀.hasFDerivAt
  rw [hcomp.fderiv]
  simp [π₀, mul_comm]

private lemma matrix_fin_one_le_iff (A B : Matrix (Fin 1) (Fin 1) ℝ) :
    A ≤ B ↔ A 0 0 ≤ B 0 0 := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩
    have hv := hpos (fun _ ↦ 1)
    simpa only [star_trivial, dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.sub_apply, mul_one, one_mul, sub_nonneg] using hv
  · intro hle
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j
      fin_cases i
      fin_cases j
      simp
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.sub_apply]
      nlinarith [sub_nonneg.mpr hle, sq_nonneg (v 0)]

/-- Exact entrywise formula for the Riemannian contraction operator of `x' = -x + c` with respect to
`boundedAdditiveMetric m`. -/
theorem riemannianContractOp_boundedAdditiveMetric_apply
    (m : ℝ) (c x : EuclideanSpace ℝ (Fin 1)) :
    Matrix.riemannianContractOp (boundedAdditiveMetric m) (fun y ↦ -y + c) x 0 0 =
      -2 * boundedAdditiveScalarM m (x 0) +
        (c 0 - x 0) * deriv (boundedAdditiveEps m) (x 0) := by
  have hdef : Matrix.deformationMatrix (fun y : EuclideanSpace ℝ (Fin 1) ↦ -y + c) x = -1 := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ -y + c) =
        fun y ↦ (-1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin y + c := by
      ext y i
      simp [Matrix.toEuclideanLin]
    rw [hfun, Matrix.deformationMatrix_affine]
  rw [Matrix.riemannianContractOp_def, hdef, Matrix.transpose_neg, Matrix.transpose_one,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.neg_apply, boundedAdditiveMetric_apply]
  rw [metricDirDeriv_boundedAdditiveMetric_apply]
  have hdir : (-x + c) 0 = c 0 - x 0 := by simp [sub_eq_neg_add]
  rw [hdir]
  ring

/-- Equivalence of the contraction inequality at rate `β = 1` for `x' = -x + c` and
`boundedAdditiveMetric m` with `(c 0 - x 0) * ε_m'(x 0) ≤ 1 + ε_m(x 0)`
(`arXiv:2310.03241`, Section 4.3, lines 405–408). -/
theorem riemannianContractOp_boundedAdditiveMetric_le_neg_iff
    (m : ℝ) (c x : EuclideanSpace ℝ (Fin 1)) :
    Matrix.riemannianContractOp (boundedAdditiveMetric m) (fun y ↦ -y + c) x ≤
        -boundedAdditiveMetric m x ↔
      (c 0 - x 0) * deriv (boundedAdditiveEps m) (x 0) ≤ 1 + boundedAdditiveEps m (x 0) := by
  rw [matrix_fin_one_le_iff, riemannianContractOp_boundedAdditiveMetric_apply,
    Matrix.neg_apply, boundedAdditiveMetric_apply, boundedAdditiveScalarM_def]
  constructor <;> intro h <;> linarith

/-- Elementary strict inequality `2 * exp(-1) < 1` (in fact `2 * exp(-1) ≤ 8 / 9` via
`3 / 2 ≤ exp(1 / 2)`). -/
theorem two_mul_exp_neg_one_lt_one : 2 * Real.exp (-1) < 1 := by
  have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hexp1 : (9 / 4 : ℝ) ≤ Real.exp 1 := by
    have hmul : (3 / 2 : ℝ) * (3 / 2) ≤ Real.exp (1 / 2) * Real.exp (1 / 2) :=
      mul_le_mul hhalf hhalf (by norm_num) (Real.exp_pos _).le
    rw [← Real.exp_add] at hmul
    norm_num at hmul ⊢
    exact hmul
  rw [Real.exp_neg]
  have hle : 2 * (Real.exp 1)⁻¹ ≤ 8 / 9 := by
    have hinv : (Real.exp 1)⁻¹ ≤ (9 / 4 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hexp1
    linarith
  linarith

private lemma mul_exp_neg_le_exp_neg_one (z : ℝ) :
    z * Real.exp (-z) ≤ Real.exp (-1) := by
  have hz : z ≤ Real.exp (z - 1) := by
    linarith [Real.add_one_le_exp (z - 1)]
  calc z * Real.exp (-z)
      ≤ Real.exp (z - 1) * Real.exp (-z) :=
        mul_le_mul_of_nonneg_right hz (Real.exp_pos (-z)).le
    _ = Real.exp (-1) := by
        rw [← Real.exp_add]
        ring_nf

private lemma abs_mul_exp_neg_sq_le_one (u : ℝ) :
    |u| * Real.exp (-(u ^ 2)) ≤ 1 := by
  have habs : |u| ≤ u ^ 2 + 1 := by
    nlinarith [sq_nonneg (|u| - 1 / 2), sq_abs u]
  have hexp : |u| ≤ Real.exp (u ^ 2) :=
    habs.trans (Real.add_one_le_exp (u ^ 2))
  calc |u| * Real.exp (-(u ^ 2))
      ≤ Real.exp (u ^ 2) * Real.exp (-(u ^ 2)) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Sharp global upper bound on `(c - r) * ε_m'(r)` for `0 < m` and `|c| ≤ R`:
`(c - r) * deriv (boundedAdditiveEps m) r ≤ 2 * exp(-1) + 2 * R / √m` for all `r : ℝ`. -/
theorem sub_mul_deriv_boundedAdditiveEps_le {m R c : ℝ}
    (hm : 0 < m) (hc : |c| ≤ R) (r : ℝ) :
    (c - r) * deriv (boundedAdditiveEps m) r ≤
      2 * Real.exp (-1) + 2 * R / Real.sqrt m := by
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hsq_sqrt : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm.le
  rw [sub_mul_deriv_boundedAdditiveEps]
  have hsplit : (-2 * r * (c - r) / m) * Real.exp (-(r ^ 2) / m) =
      2 * ((r ^ 2 / m) * Real.exp (-(r ^ 2 / m))) +
        (-2 * c * r / m) * Real.exp (-(r ^ 2) / m) := by
    rw [neg_div]
    ring
  rw [hsplit]
  have hterm1 : 2 * ((r ^ 2 / m) * Real.exp (-(r ^ 2 / m))) ≤ 2 * Real.exp (-1) :=
    mul_le_mul_of_nonneg_left (mul_exp_neg_le_exp_neg_one (r ^ 2 / m)) (by norm_num)
  let u : ℝ := r / Real.sqrt m
  have hu_sq : -(u ^ 2) = -(r ^ 2) / m := by
    dsimp only [u]
    rw [div_pow, Real.sq_sqrt hm.le, neg_div]
  have hterm2 : (-2 * c * r / m) * Real.exp (-(r ^ 2) / m) ≤ 2 * R / Real.sqrt m := by
    calc (-2 * c * r / m) * Real.exp (-(r ^ 2) / m)
        ≤ |(-2 * c * r / m) * Real.exp (-(r ^ 2) / m)| := le_abs_self _
      _ = (2 * |c| / Real.sqrt m) * (|u| * Real.exp (-(u ^ 2))) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _), hu_sq]
          have habs_u : |u| = |r| / Real.sqrt m := by
            dsimp only [u]
            rw [abs_div, abs_of_pos hsqrt_pos]
          rw [habs_u, abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos hm]
          have hdiv_eq : 2 * |c| * |r| / m = (2 * |c| / Real.sqrt m) * (|r| / Real.sqrt m) := by
            rw [div_mul_div_comm, hsq_sqrt]
          rw [hdiv_eq, mul_assoc]
      _ ≤ (2 * |c| / Real.sqrt m) * 1 :=
          mul_le_mul_of_nonneg_left (abs_mul_exp_neg_sq_le_one u) (by positivity)
      _ = 2 * |c| / Real.sqrt m := mul_one _
      _ ≤ 2 * R / Real.sqrt m := by gcongr
  exact add_le_add hterm1 hterm2

/-- Whenever `0 < m` and `2 * R / √m ≤ 1 - 2 * exp(-1)`, the additive-input system
`x' = -x + c` on `EuclideanSpace ℝ (Fin 1)` is uniformly contractive on `Metric.closedBall 0 R`
with respect to the non-constant metric `boundedAdditiveMetric m` at rate `β = 1`. -/
theorem isUniformlyContractiveOn_closedBall_boundedAdditiveMetric {m R : ℝ}
    (hm : 0 < m) (hbound : 2 * R / Real.sqrt m ≤ 1 - 2 * Real.exp (-1)) :
    IsUniformlyContractiveOn (fun (c : EuclideanSpace ℝ (Fin 1)) x ↦ -x + c)
      (Metric.closedBall 0 R) (boundedAdditiveMetric m) 1 := by
  rw [isUniformlyContractiveOn_iff]
  refine ⟨contDiff_boundedAdditiveMetric m, isUniformlyPosDef_boundedAdditiveMetric m, zero_lt_one,
    fun c hc ↦ ⟨contDiff_id.neg.add contDiff_const, fun x ↦ ?_⟩⟩
  rw [one_smul, riemannianContractOp_boundedAdditiveMetric_le_neg_iff]
  have hc_abs : |c 0| ≤ R := by
    have hnorm : ‖c‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hc
    have hnorm_eq : ‖c‖ = |c 0| := by
      have hsq : ‖c‖ ^ 2 = (c 0) ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq]
      rw [← Real.sqrt_sq (norm_nonneg c), hsq, Real.sqrt_sq_eq_abs]
    rwa [← hnorm_eq]
  calc (c 0 - x 0) * deriv (boundedAdditiveEps m) (x 0)
      ≤ 2 * Real.exp (-1) + 2 * R / Real.sqrt m :=
        sub_mul_deriv_boundedAdditiveEps_le hm hc_abs (x 0)
    _ ≤ 1 := by linarith
    _ ≤ 1 + boundedAdditiveEps m (x 0) :=
        le_add_of_nonneg_right (boundedAdditiveEps_pos m (x 0)).le

/-- **Section 4.3 Proposition (concrete Gaussian metric form)**: for any bounded set `B ⊆ ℝ`, there
exists `m > 0` such that `boundedAdditiveMetric m` is non-constant and makes `x' = -x + u(t)`
uniformly contractive at rate `1` over all constant inputs in `B` and all time-varying inputs
`u : ℝ → ℝ` satisfying `∀ t ≥ 0, u t ∈ B`. -/
theorem exists_nonconst_boundedAdditiveMetric_of_isBounded
    {B : Set ℝ} (hB : Bornology.IsBounded B) :
    ∃ m > 0,
      (∃ x y : EuclideanSpace ℝ (Fin 1), boundedAdditiveMetric m x ≠ boundedAdditiveMetric m y) ∧
      IsUniformlyContractiveOn (fun (c : EuclideanSpace ℝ (Fin 1)) x ↦ -x + c)
        {c : EuclideanSpace ℝ (Fin 1) | c 0 ∈ B} (boundedAdditiveMetric m) 1 ∧
      ∀ u : ℝ → ℝ, (∀ t ≥ 0, u t ∈ B) →
        IsTimeUniformlyContractiveOn
          (fun t (x : EuclideanSpace ℝ (Fin 1)) ↦ -x + WithLp.toLp 2 ![u t])
          (Set.Ici 0) (boundedAdditiveMetric m) 1 := by
  obtain ⟨R₀, hR₀⟩ := hB.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  let δ : ℝ := 1 - 2 * Real.exp (-1)
  have hδ_pos : 0 < δ := sub_pos.mpr two_mul_exp_neg_one_lt_one
  let m : ℝ := (2 * R / δ + 1) ^ 2
  have hbase_pos : 0 < 2 * R / δ + 1 := by positivity
  have hm_pos : 0 < m := sq_pos_of_pos hbase_pos
  have hsqrt_m : Real.sqrt m = 2 * R / δ + 1 := Real.sqrt_sq hbase_pos.le
  have hbound : 2 * R / Real.sqrt m ≤ δ := by
    rw [hsqrt_m, div_le_iff₀ hbase_pos]
    have hdiv : 2 * R / δ ≤ 2 * R / δ + 1 := le_add_of_nonneg_right zero_le_one
    have hmul := mul_le_mul_of_nonneg_left hdiv hδ_pos.le
    rwa [mul_div_cancel₀ _ hδ_pos.ne'] at hmul
  have hsub : {c : EuclideanSpace ℝ (Fin 1) | c 0 ∈ B} ⊆ Metric.closedBall 0 R := by
    intro c hc
    have hc_ball : c 0 ∈ Metric.closedBall (0 : ℝ) R₀ := hR₀ hc
    have hc_abs : |c 0| ≤ R := by
      have h1 : |c 0| ≤ R₀ := by simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        using hc_ball
      exact h1.trans (le_max_left R₀ 0)
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_eq : ‖c‖ = |c 0| := by
      have hsq : ‖c‖ ^ 2 = (c 0) ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq]
      rw [← Real.sqrt_sq (norm_nonneg c), hsq, Real.sqrt_sq_eq_abs]
    rwa [hnorm_eq]
  have hunif : IsUniformlyContractiveOn (fun (c : EuclideanSpace ℝ (Fin 1)) x ↦ -x + c)
      {c : EuclideanSpace ℝ (Fin 1) | c 0 ∈ B} (boundedAdditiveMetric m) 1 :=
    (isUniformlyContractiveOn_closedBall_boundedAdditiveMetric hm_pos hbound).mono hsub
  refine ⟨m, hm_pos, exists_boundedAdditiveMetric_ne hm_pos, hunif, fun u hu ↦ ?_⟩
  exact isTimeUniformlyContractiveOn_add_of_const hunif fun t ht ↦ hu t ht

/-- **Section 4.3 Proposition (`arXiv:2310.03241`, lines 390–392)**: given an arbitrary bounded set
`B ⊆ ℝ`, there exists a 1-dimensional additive-input system `x' = f x + u(t)` together with a
non-constant Riemannian metric `M` and rate `β > 0` for which the system is uniformly contractive
over all constant inputs in `B` and all time-varying inputs `u : ℝ → ℝ` with `u t ∈ B` for
`t ≥ 0`. -/
theorem exists_nonconst_isUniformlyContractiveOn_of_isBounded
    {B : Set ℝ} (hB : Bornology.IsBounded B) :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (M : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (β : ℝ),
      (∃ x y, M x ≠ M y) ∧
      IsUniformlyContractiveOn (fun c x ↦ f x + c)
        {c : EuclideanSpace ℝ (Fin 1) | c 0 ∈ B} M β ∧
      ∀ u : ℝ → ℝ, (∀ t ≥ 0, u t ∈ B) →
        IsTimeUniformlyContractiveOn
          (fun t x ↦ f x + WithLp.toLp 2 ![u t]) (Set.Ici 0) M β := by
  obtain ⟨m, _, hne, hunif, htime⟩ := exists_nonconst_boundedAdditiveMetric_of_isBounded hB
  exact ⟨fun x ↦ -x, boundedAdditiveMetric m, 1, hne, hunif, htime⟩

/-! #### Discrepancy Witness for Uniform-to-Zero Claim at `x = √m` -/

/-- Evaluating `(c - r) * ε_m'(r)` at `r = √m` (`0 < m`) yields `2 * (1 - c / √m) * exp(-1)`,
which converges to `2 * exp(-1) > 0` rather than `0` as `m → ∞`. -/
theorem sub_mul_deriv_boundedAdditiveEps_sqrt {m : ℝ} (hm : 0 < m) (c : ℝ) :
    (c - Real.sqrt m) * deriv (boundedAdditiveEps m) (Real.sqrt m) =
      2 * (1 - c / Real.sqrt m) * Real.exp (-1) := by
  have hsqrt_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  have hsq : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt hm.le
  have halg : -2 * Real.sqrt m * (c - Real.sqrt m) / m = 2 * (1 - c / Real.sqrt m) := by
    rw [div_eq_iff hm.ne']
    have hdiv : m / Real.sqrt m = Real.sqrt m :=
      (div_eq_iff hsqrt_ne).mpr (Real.mul_self_sqrt hm.le).symm
    calc -2 * Real.sqrt m * (c - Real.sqrt m)
        = 2 * (Real.sqrt m * Real.sqrt m) - 2 * c * Real.sqrt m := by ring
      _ = 2 * m - 2 * c * (m / Real.sqrt m) := by rw [Real.mul_self_sqrt hm.le, hdiv]
      _ = 2 * (1 - c / Real.sqrt m) * m := by ring
  rw [sub_mul_deriv_boundedAdditiveEps, hsq, neg_div, div_self hm.ne', halg]

/-- At `c = 0`, `(0 - √m) * ε_m'(√m) = 2 * exp(-1)` identically for every `m > 0`. -/
theorem sub_mul_deriv_boundedAdditiveEps_zero_sqrt {m : ℝ} (hm : 0 < m) :
    (0 - Real.sqrt m) * deriv (boundedAdditiveEps m) (Real.sqrt m) = 2 * Real.exp (-1) := by
  rw [sub_mul_deriv_boundedAdditiveEps_sqrt hm 0, zero_div, sub_zero, mul_one]

/-- Counterexample to the literal intermediate claim in Section 4.3 (`arXiv:2310.03241`, line 413):
for every fixed `c : ℝ`, the family `r ↦ (c - r) * ε_m'(r)` does **not** converge uniformly on `ℝ`
to `0` as `m → ∞`. -/
theorem not_tendstoUniformly_sub_mul_deriv_boundedAdditiveEps (c : ℝ) :
    ¬ TendstoUniformly (fun (m : ℝ) (r : ℝ) ↦ (c - r) * deriv (boundedAdditiveEps m) r)
      0 Filter.atTop := by
  intro hunif
  rw [Metric.tendstoUniformly_iff] at hunif
  have hev := hunif (Real.exp (-1)) (Real.exp_pos (-1))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M₀, hM₀⟩ := hev
  let m : ℝ := max M₀ ((2 * |c| + 1) ^ 2)
  have hbase_pos : 0 < 2 * |c| + 1 := by positivity
  have hm_ge_sq : (2 * |c| + 1) ^ 2 ≤ m := le_max_right M₀ _
  have hm_pos : 0 < m := (sq_pos_of_pos hbase_pos).trans_le hm_ge_sq
  have hsqrt_ge : 2 * |c| + 1 ≤ Real.sqrt m := by
    rw [← Real.sqrt_sq hbase_pos.le]
    exact Real.sqrt_le_sqrt hm_ge_sq
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hspec := hM₀ m (le_max_left M₀ _) (Real.sqrt m)
  rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs,
    sub_mul_deriv_boundedAdditiveEps_sqrt hm_pos c] at hspec
  have hdiv_le : c / Real.sqrt m ≤ 1 / 2 := by
    rw [div_le_iff₀ hsqrt_pos]
    have hc_le : c ≤ |c| := le_abs_self c
    linarith
  have hone_sub : (1 / 2 : ℝ) ≤ 1 - c / Real.sqrt m := by linarith
  have hval_ge : Real.exp (-1) ≤ 2 * (1 - c / Real.sqrt m) * Real.exp (-1) := by
    have htwo_ge : (1 : ℝ) ≤ 2 * (1 - c / Real.sqrt m) := by linarith
    exact le_mul_of_one_le_left (Real.exp_pos (-1)).le htwo_ge
  have habs_ge : Real.exp (-1) ≤ |2 * (1 - c / Real.sqrt m) * Real.exp (-1)| :=
    hval_ge.trans (le_abs_self _)
  linarith

end BoundedAdditiveControls

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses (`Fin 1` and `Fin 2`) -/

section Witnesses

/-- Positive `Fin 2` non-vacuity witness for Theorem 1 (`thm:additive`): `f(x) = -x` is uniformly
contractive at rate `2` with respect to the constant identity metric under the periodic input
`u(t) = ![sin t, cos t]`. -/
theorem isTimeUniformlyContractiveOn_neg_id_sin_cos_fin_two :
    IsTimeUniformlyContractiveOn
      (fun (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) ↦
        -x + WithLp.toLp 2 ![Real.sin t, Real.cos t])
      Set.univ
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 2 := by
  have hunif : IsUniformlyContractiveOn
      (fun (c : EuclideanSpace ℝ (Fin 2)) x ↦ -x + c) Set.univ
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 2 := by
    rw [isUniformlyContractiveOn_iff]
    refine ⟨contDiff_const, Matrix.isUniformlyPosDef_const Matrix.PosDef.one, by norm_num,
      fun c _ ↦ ⟨contDiff_id.neg.add contDiff_const, fun x ↦ ?_⟩⟩
    have hdef : Matrix.deformationMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y + c) x = -1 := by
      have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y + c) =
          fun y ↦ (-1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin y + c := by
        ext y i
        simp [Matrix.toEuclideanLin]
      rw [hfun, Matrix.deformationMatrix_affine]
    rw [Matrix.riemannianContractOp_const_metric, hdef, Matrix.transpose_neg, Matrix.transpose_one,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul,
      ← two_smul ℝ (-1 : Matrix (Fin 2) (Fin 2) ℝ), smul_neg]
  exact isTimeUniformlyContractiveOn_univ_add_of_const hunif fun t ↦ Set.mem_univ _

/-- Explicit non-constant metric witness for Section 4.3 on `EuclideanSpace ℝ (Fin 1)`: with
`m = 400`, `boundedAdditiveMetric 400` is non-constant and makes `x' = -x + c` uniformly
contractive at rate `1` on `Metric.closedBall 0 1`. -/
theorem isUniformlyContractiveOn_boundedAdditiveMetric_four_hundred :
    (∃ x y : EuclideanSpace ℝ (Fin 1),
      boundedAdditiveMetric 400 x ≠ boundedAdditiveMetric 400 y) ∧
    IsUniformlyContractiveOn (fun (c : EuclideanSpace ℝ (Fin 1)) x ↦ -x + c)
      (Metric.closedBall 0 1) (boundedAdditiveMetric 400) 1 := by
  refine ⟨exists_boundedAdditiveMetric_ne (by norm_num),
    isUniformlyContractiveOn_closedBall_boundedAdditiveMetric (by norm_num) ?_⟩
  have hsqrt : Real.sqrt 400 = 20 := by
    rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hexp1 : (9 / 4 : ℝ) ≤ Real.exp 1 := by
    have hmul : (3 / 2 : ℝ) * (3 / 2) ≤ Real.exp (1 / 2) * Real.exp (1 / 2) :=
      mul_le_mul hhalf hhalf (by norm_num) (Real.exp_pos _).le
    rw [← Real.exp_add] at hmul
    norm_num at hmul ⊢
    exact hmul
  have hexp_inv : Real.exp (-1) ≤ 4 / 9 := by
    rw [Real.exp_neg]
    have hinv : (Real.exp 1)⁻¹ ≤ (9 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp1
    linarith
  rw [hsqrt]
  linarith

/-- Sharpness witness for bounded vs. unbounded additive inputs on the same metric
`boundedAdditiveMetric 400`: under the larger constant shift `c = ![-100]`, the contraction
operator at `x = ![20]` is strictly positive (`≥ 1 / 2`), refuting `ODE.IsContractionMetric` at
every rate `β`. -/
theorem not_isContractionMetric_boundedAdditiveMetric_four_hundred_neg_hundred (β : ℝ) :
    ¬ IsContractionMetric
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ -x + WithLp.toLp 2 ![-100])
      (boundedAdditiveMetric 400) β := by
  rintro hcon
  rw [isContractionMetric_iff] at hcon
  rcases hcon with ⟨_, _, hM_pd, hβ_pos, hle⟩
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![20]
  have hx₀ : x₀ 0 = 20 := rfl
  have hle_x₀ := (matrix_fin_one_le_iff _ _).mp (hle x₀)
  simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, boundedAdditiveMetric_apply]
    at hle_x₀
  rw [riemannianContractOp_boundedAdditiveMetric_apply, sub_mul_deriv_boundedAdditiveEps, hx₀,
    show (WithLp.toLp 2 ![-100] : EuclideanSpace ℝ (Fin 1)) 0 = -100 from rfl,
    boundedAdditiveScalarM_def, boundedAdditiveEps_def] at hle_x₀
  norm_num at hle_x₀
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hexp_ge : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have hmul : (1 / 2 : ℝ) * (1 / 2) ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) :=
      mul_le_mul hhalf hhalf (by norm_num) (Real.exp_pos _).le
    rw [← Real.exp_add] at hmul
    norm_num at hmul ⊢
    exact hmul
  have hβ_term : 0 < β * (1 + Real.exp (-1)) :=
    mul_pos hβ_pos (add_pos zero_lt_one (Real.exp_pos (-1)))
  linarith

end Witnesses

end Papers.arxiv_2310_03241
