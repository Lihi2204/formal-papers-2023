module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. N. Storchak, "On the geometric
   representation of the path integral reduction Jacobian in the path integral for interacting
   systems: The case of dependent coordinates in the description of reduced motion on the orbit
   space", arXiv:2302.06095 (v1), https://arxiv.org/abs/2302.06095. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06095.RicciRemaindersOrbit

/-!
# Covariant Derivative of the Orbit Metric and Second Fundamental Form Cancellation

Defines the covariant derivative $\mathscr D_{\tilde E} d_{\mu\nu}$ (`covDerivOrbitMetric`) and
its adjoint-twisted counterpart $\tilde{\mathscr D}_{\tilde E} \tilde d_{\alpha\beta}$
(`twistedCovDerivOrbitMetric`), establishes adjoint equivariance, unimodular trace identities, the
squared second fundamental form $\|j\|^2$ (`secondFundFormSq`, `main.tex` line 1432), twisted-form
equivalences for the horizontal and orbit remainders, the inverse horizontal-derivative formula,
the second-order `horizDeriv` cancellation identity (`main.tex` lines 1310–1393), and the
simplified orbit remainder contraction `sum_twistedMetricInv_checkRicciRemainderOrbit_simplified`,
all proved under standard Lean axioms.

## Main declarations

- `covDerivOrbitMetric`, `covDerivOrbitMetric_def`, `covDerivOrbitMetric_symm`.
- `twistedCovDerivOrbitMetric`, `twistedCovDerivOrbitMetric_def`,
  `twistedCovDerivOrbitMetric_symm`, `twistedCovDerivOrbitMetric_eq_sum_adMatrix`.
- `horizDeriv_twistedMetric_eq_sum_projN_twistedCovDeriv`.
- `sum_orbitMetricInv_mul_covDerivOrbitMetric`,
  `sum_twistedMetricInv_mul_twistedCovDerivOrbitMetric`.
- `secondFundFormSq`, `secondFundFormSq_def`,
  `sum_horizMetricInv_mul_horizDeriv_twistedMetric_sq_left`,
  `sum_horizMetricInv_mul_horizDeriv_twistedMetric_sq_orbit`.
- `horizDeriv_twistedMetricInv_eq`, `sum_twistedMetricInv_horizDeriv_second_order`,
  `sum_twistedMetricInv_checkRicciRemainderOrbit_simplified`.

## Source correspondence

- `main.tex` (`arXiv:2302.06095v1`):
  Section 3.3 (lines 1281–1435).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_06095

open scoped ContDiff Manifold Matrix
open Filter Matrix Topology

section CovariantOrbitMetric

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H_G G] [Group G] [LieGroup I_G ∞ G]
  {nP nV nG : ℕ}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### Private algebraic, calculus, and Lie-adjoint helpers -/

private lemma sum_comm_2_1 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) : (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private lemma sum_comm_2_2 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
  (sum_comm_2_1 fun a b c ↦ ∑ d, f a b c d).trans (Finset.sum_congr rfl fun _ _ ↦ sum_comm_2_1 _)

private lemma sum_comm_4_1 {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] (f : α → β → γ → δ → ε → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e) = ∑ e, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d e := by
  rw [sum_comm_2_2]
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    sum_comm_2_1 _).trans ?_
  rw [sum_comm_2_1]
  exact Finset.sum_congr rfl fun _ _ ↦ sum_comm_2_2 _

private lemma diffAt_two (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) {φ : CoordSpace nP nV → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (fullDomain S)) : DifferentiableAt ℝ φ x :=
  differentiableAt_of_contDiffOn (isOpen_fullDomain S) (by norm_num) hφ hx

omit [FiniteDimensional ℝ E_G] [Group G] [LieGroup I_G ∞ G] in
private lemma mdiffAt_sum {ι : Type*} (s : Finset ι) {f : ι → G → ℝ} {a : G}
    (hf : ∀ i ∈ s, MDifferentiableAt I_G 𝓘(ℝ) (f i) a) :
    MDifferentiableAt I_G 𝓘(ℝ) (fun b ↦ ∑ i ∈ s, f i b) a :=
  (show (fun b ↦ ∑ i ∈ s, f i b) = ∑ i ∈ s, f i from
    funext fun _ ↦ (Finset.sum_apply ..).symm) ▸ MDifferentiableAt.sum hf

private lemma horizDeriv_congr_coord (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (A : Idx nP nV) {f g : CoordSpace nP nV → G → ℝ}
    (hfg : ∀ y ∈ fullDomain S, ∀ b, f y b = g y b) (a : G) :
    horizDeriv S A f x a = horizDeriv S A g x a := by
  simp_rw [horizDeriv_def]; refine Finset.sum_congr rfl fun T _ ↦ congrArg (projN S x T A * ·) ?_
  have hp : pderiv T (fun y ↦ f y a) x = pderiv T (fun y ↦ g y a) x :=
    pderiv_congr_of_eventuallyEq T
      (by filter_upwards [(isOpen_fullDomain S).mem_nhds hx] with y hy; exact hfg y hy a)
  simp_rw [leftField_def, show (fun b ↦ f x b) = fun b ↦ g x b from funext (hfg x hx), hp]

private lemma sum_orbitMetricInv_mul_orbitMetric (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (α β : Fin nG) :
    ∑ γ, orbitMetricInv S x α γ * orbitMetric S x γ β = if α = β then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    congrFun (congrFun (orbitMetricInv_mul_orbitMetric S ((mem_fullDomain S x).mp hx)) α) β

private lemma contDiffOn_twistedMetricInv_coord (S : GaugeSlice I_G G nP nV nG) (a : G)
    (α β : Fin nG) :
    ContDiffOn ℝ 3 (fun x ↦ twistedMetricInv S.basis (orbitMetricInv S x) a α β)
      (fullDomain S) := by
  simp_rw [twistedMetricInv_apply]
  exact ContDiffOn.sum fun α' _ ↦ ContDiffOn.sum fun β' _ ↦
    contDiffOn_const.mul (contDiffOn_orbitMetricInv_entry S α' β')

private lemma pderiv_twistedMetric_coord (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (T : Idx nP nV) (a : G) (α β : Fin nG) :
    pderiv T (fun y ↦ twistedMetric S.basis (orbitMetric S y) a α β) x =
      ∑ μ : Fin nG, ∑ ν : Fin nG,
        adMatrix S.basis a μ α * adMatrix S.basis a ν β *
          pderiv T (fun y ↦ orbitMetric S y μ ν) x := by
  have hd (μ ν) := diffAt_two S hx ((contDiffOn_orbitMetric_entry S μ ν).of_le (by norm_num))
  rw [show (fun y ↦ twistedMetric S.basis (orbitMetric S y) a α β) = fun y ↦
      ∑ μ, ∑ ν, (adMatrix S.basis a μ α * adMatrix S.basis a ν β) * orbitMetric S y μ ν from
      funext fun _ ↦ twistedMetric_apply ..,
    pderiv_sum Finset.univ T fun _ _ ↦ DifferentiableAt.fun_sum fun _ _ ↦ (hd _ _).const_mul _]
  exact Finset.sum_congr rfl fun _ _ ↦ (pderiv_sum Finset.univ T fun _ _ ↦
    (hd _ _).const_mul _).trans (Finset.sum_congr rfl fun _ _ ↦ pderiv_const_mul T _ _ x)

private lemma sum_adMatrixInv_structConst_adMatrix
    (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G)) (a : G) (r τ α : Fin nG) :
    ∑ γ : Fin nG, ∑ σ : Fin nG,
      adMatrixInv e a γ τ * structConst e σ γ α * adMatrix e a r σ =
      ∑ μ : Fin nG, adMatrix e a μ α * structConst e r τ μ := by
  calc ∑ γ, ∑ σ, adMatrixInv e a γ τ * structConst e σ γ α * adMatrix e a r σ
      = ∑ γ, adMatrixInv e a γ τ * ∑ σ, structConst e σ γ α * adMatrix e a r σ := by
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ by ring
    _ = ∑ γ, adMatrixInv e a γ τ *
          ∑ μ', ∑ μ, adMatrix e a μ' γ * adMatrix e a μ α * structConst e r μ' μ := by
        simp_rw [sum_adMatrix_structConst e a r]
    _ = ∑ μ', ∑ μ, (∑ γ, adMatrix e a μ' γ * adMatrixInv e a γ τ) *
          (adMatrix e a μ α * structConst e r μ' μ) := by
        simp_rw [Finset.mul_sum]; rw [← sum_comm_2_1]
        refine Finset.sum_congr rfl fun μ' _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun γ _ ↦ by ring
    _ = ∑ μ, adMatrix e a μ α * structConst e r τ μ := by
        simp_rw [sum_adMatrix_mul_adMatrixInv]; simp

private lemma sum_adMatrix_mul_twistedMetricInv_mul_adMatrix
    (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (dInv : Matrix (Fin nG) (Fin nG) ℝ) (a : G) (α' β' : Fin nG) :
    ∑ α, ∑ β, adMatrix e a α' α * twistedMetricInv e dInv a α β * adMatrix e a β' β =
      dInv α' β' := by
  have hmat : adMatrix e a * twistedMetricInv e dInv a * (adMatrix e a)ᵀ = dInv := by
    rw [twistedMetricInv_def]
    have ha : adMatrix e a * (adMatrixInv e a * dInv * (adMatrixInv e a)ᵀ) * (adMatrix e a)ᵀ =
        (adMatrix e a * adMatrixInv e a) * dInv * ((adMatrixInv e a)ᵀ * (adMatrix e a)ᵀ) := by
      simp only [Matrix.mul_assoc]
    rw [ha, adMatrix_mul_adMatrixInv, Matrix.one_mul, ← Matrix.transpose_mul,
      adMatrix_mul_adMatrixInv, Matrix.transpose_one, Matrix.mul_one]
  have h := congr_fun (congr_fun hmat α') β'
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at h
  exact Finset.sum_comm.trans h

/-! ### 1. Covariant derivatives of the orbit metric and twisted orbit metric -/

/-- Covariant derivative $\mathscr D_{\tilde E} d_{\mu\nu}$ of the orbit metric along the
coordinate direction $\tilde E$ (`main.tex` line 1285). -/
def covDerivOrbitMetric (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (E : Idx nP nV) (μ ν : Fin nG) : ℝ :=
  pderiv E (fun y ↦ orbitMetric S y μ ν) x -
    ∑ α : Fin nG, ∑ φ : Fin nG, mechConn S x α E *
      (structConst S.basis φ α μ * orbitMetric S x φ ν +
        structConst S.basis φ α ν * orbitMetric S x μ φ)

/-- Defining formula for `covDerivOrbitMetric`. -/
theorem covDerivOrbitMetric_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (E : Idx nP nV) (μ ν : Fin nG) :
    covDerivOrbitMetric S x E μ ν =
      pderiv E (fun y ↦ orbitMetric S y μ ν) x -
        ∑ α : Fin nG, ∑ φ : Fin nG, mechConn S x α E *
          (structConst S.basis φ α μ * orbitMetric S x φ ν +
            structConst S.basis φ α ν * orbitMetric S x μ φ) := by
  rw [covDerivOrbitMetric]

/-- Symmetry of `covDerivOrbitMetric` in its Lie-algebra indices on `S.domain`. -/
theorem covDerivOrbitMetric_symm (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : coordP x ∈ S.domain) (E : Idx nP nV) (μ ν : Fin nG) :
    covDerivOrbitMetric S x E μ ν = covDerivOrbitMetric S x E ν μ := by
  have hev : (fun y ↦ orbitMetric S y μ ν) =ᶠ[𝓝 x] fun y ↦ orbitMetric S y ν μ := by
    filter_upwards [(isOpen_fullDomain S).mem_nhds ((mem_fullDomain S x).mpr hx)] with y hy
    exact orbitMetric_symm S ((mem_fullDomain S y).mp hy) μ ν
  rw [covDerivOrbitMetric_def, covDerivOrbitMetric_def, pderiv_congr_of_eventuallyEq E hev]
  congr 1; refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [orbitMetric_symm S hx φ ν, orbitMetric_symm S hx μ φ]; ring

/-- Adjoint-twisted covariant derivative $\tilde{\mathscr D}_{\tilde E} \tilde d_{\alpha\beta}$ of
the right-invariant orbit metric (`main.tex` line 1283). -/
def twistedCovDerivOrbitMetric (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G)
    (E : Idx nP nV) (α β : Fin nG) : ℝ :=
  pderiv E (fun y ↦ twistedMetric S.basis (orbitMetric S y) a α β) x -
    ∑ γ : Fin nG, ∑ σ : Fin nG, twistedMechConn S x a γ E *
      (structConst S.basis σ γ α * twistedMetric S.basis (orbitMetric S x) a σ β +
        structConst S.basis σ γ β * twistedMetric S.basis (orbitMetric S x) a α σ)

/-- Defining formula for `twistedCovDerivOrbitMetric`. -/
theorem twistedCovDerivOrbitMetric_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (E : Idx nP nV) (α β : Fin nG) :
    twistedCovDerivOrbitMetric S x a E α β =
      pderiv E (fun y ↦ twistedMetric S.basis (orbitMetric S y) a α β) x -
        ∑ γ : Fin nG, ∑ σ : Fin nG, twistedMechConn S x a γ E *
          (structConst S.basis σ γ α * twistedMetric S.basis (orbitMetric S x) a σ β +
            structConst S.basis σ γ β * twistedMetric S.basis (orbitMetric S x) a α σ) := by
  rw [twistedCovDerivOrbitMetric]

/-- Symmetry of `twistedCovDerivOrbitMetric` in its Lie-algebra indices on `S.domain`. -/
theorem twistedCovDerivOrbitMetric_symm (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : coordP x ∈ S.domain) (a : G) (E : Idx nP nV) (α β : Fin nG) :
    twistedCovDerivOrbitMetric S x a E α β = twistedCovDerivOrbitMetric S x a E β α := by
  have hd (y : CoordSpace nP nV) (hy : coordP y ∈ S.domain) : (orbitMetric S y).IsSymm :=
    Matrix.ext fun i j ↦ orbitMetric_symm S hy j i
  have hev : (fun y ↦ twistedMetric S.basis (orbitMetric S y) a α β) =ᶠ[𝓝 x]
      fun y ↦ twistedMetric S.basis (orbitMetric S y) a β α := by
    filter_upwards [(isOpen_fullDomain S).mem_nhds ((mem_fullDomain S x).mpr hx)] with y hy
    exact (twistedMetric_symm S.basis (hd y ((mem_fullDomain S y).mp hy)) a).apply β α
  rw [twistedCovDerivOrbitMetric_def, twistedCovDerivOrbitMetric_def,
    pderiv_congr_of_eventuallyEq E hev]
  congr 1; refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [(twistedMetric_symm S.basis (hd x hx) a).apply β σ,
    (twistedMetric_symm S.basis (hd x hx) a).apply σ α]; ring

/-- Adjoint equivariance of the orbit-metric covariant derivative (`main.tex` line 1285):
$\tilde{\mathscr D}_{\tilde E} \tilde d_{\alpha\beta} =
\sum_{\mu,\nu} \rho^\mu_\alpha \rho^\nu_\beta \mathscr D_{\tilde E} d_{\mu\nu}$. -/
theorem twistedCovDerivOrbitMetric_eq_sum_adMatrix (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) (E : Idx nP nV) (α β : Fin nG) :
    twistedCovDerivOrbitMetric S x a E α β =
      ∑ μ : Fin nG, ∑ ν : Fin nG,
        adMatrix S.basis a μ α * adMatrix S.basis a ν β * covDerivOrbitMetric S x E μ ν := by
  have h1 : (∑ γ : Fin nG, ∑ σ : Fin nG, twistedMechConn S x a γ E *
        (structConst S.basis σ γ α * twistedMetric S.basis (orbitMetric S x) a σ β)) =
      ∑ μ : Fin nG, ∑ ν : Fin nG, adMatrix S.basis a μ α * adMatrix S.basis a ν β *
        ∑ τ : Fin nG, ∑ r : Fin nG,
          mechConn S x τ E * (structConst S.basis r τ μ * orbitMetric S x r ν) := by
    have hexp (γ σ) : twistedMechConn S x a γ E *
          (structConst S.basis σ γ α * twistedMetric S.basis (orbitMetric S x) a σ β) =
        ∑ τ, ∑ r, ∑ ν, (mechConn S x τ E * adMatrix S.basis a ν β * orbitMetric S x r ν) *
          (adMatrixInv S.basis a γ τ * structConst S.basis σ γ α * adMatrix S.basis a r σ) := by
      rw [twistedMechConn_def, twistedMetric_apply]; simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    have hswap : (∑ γ, ∑ σ, ∑ τ, ∑ r, ∑ ν,
          (mechConn S x τ E * adMatrix S.basis a ν β * orbitMetric S x r ν) *
            (adMatrixInv S.basis a γ τ * structConst S.basis σ γ α * adMatrix S.basis a r σ)) =
        ∑ τ, ∑ r, ∑ ν, (mechConn S x τ E * adMatrix S.basis a ν β * orbitMetric S x r ν) *
          ∑ μ, adMatrix S.basis a μ α * structConst S.basis r τ μ := by
      rw [sum_comm_2_1]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [sum_comm_2_1]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [sum_comm_2_1]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
      simp_rw [← Finset.mul_sum]; exact congrArg _ (sum_adMatrixInv_structConst_adMatrix ..)
    simp_rw [hexp, hswap, Finset.mul_sum]
    rw [sum_comm_2_2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
      Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  have h2 : (∑ γ : Fin nG, ∑ σ : Fin nG, twistedMechConn S x a γ E *
        (structConst S.basis σ γ β * twistedMetric S.basis (orbitMetric S x) a α σ)) =
      ∑ μ : Fin nG, ∑ ν : Fin nG, adMatrix S.basis a μ α * adMatrix S.basis a ν β *
        ∑ τ : Fin nG, ∑ r : Fin nG,
          mechConn S x τ E * (structConst S.basis r τ ν * orbitMetric S x μ r) := by
    have hexp (γ σ) : twistedMechConn S x a γ E *
          (structConst S.basis σ γ β * twistedMetric S.basis (orbitMetric S x) a α σ) =
        ∑ τ, ∑ μ, ∑ r, (mechConn S x τ E * adMatrix S.basis a μ α * orbitMetric S x μ r) *
          (adMatrixInv S.basis a γ τ * structConst S.basis σ γ β * adMatrix S.basis a r σ) := by
      rw [twistedMechConn_def, twistedMetric_apply]; simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    have hswap : (∑ γ, ∑ σ, ∑ τ, ∑ μ, ∑ r,
          (mechConn S x τ E * adMatrix S.basis a μ α * orbitMetric S x μ r) *
            (adMatrixInv S.basis a γ τ * structConst S.basis σ γ β * adMatrix S.basis a r σ)) =
        ∑ τ, ∑ μ, ∑ r, (mechConn S x τ E * adMatrix S.basis a μ α * orbitMetric S x μ r) *
          ∑ ν, adMatrix S.basis a ν β * structConst S.basis r τ ν := by
      rw [sum_comm_2_1]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [sum_comm_2_1]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [sum_comm_2_1]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [← Finset.mul_sum]; exact congrArg _ (sum_adMatrixInv_structConst_adMatrix ..)
    simp_rw [hexp, hswap, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [sum_comm_2_1]; refine Finset.sum_congr rfl fun ν _ ↦
      Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  rw [twistedCovDerivOrbitMetric_def, pderiv_twistedMetric_coord S hx E a α β]
  simp_rw [mul_add, Finset.sum_add_distrib, h1, h2]
  simp_rw [covDerivOrbitMetric_def, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
    mul_add, Finset.sum_add_distrib]

/-- Expression of $H_{\tilde B} \tilde d_{\alpha\beta}$ via `projN` and
`twistedCovDerivOrbitMetric` on `fullDomain S`. -/
theorem horizDeriv_twistedMetric_eq_sum_projN_twistedCovDeriv (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (B : Idx nP nV) (a : G) (α β : Fin nG) :
    horizDeriv S B (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b α β) x a =
      ∑ E : Idx nP nV, projN S x E B * twistedCovDerivOrbitMetric S x a E α β := by
  rw [horizDeriv_twistedMetric_eq S hx B a α β]
  refine Finset.sum_congr rfl fun E _ ↦ congrArg (projN S x E B * ·) ?_
  rw [twistedCovDerivOrbitMetric_def, pderiv_twistedMetric_coord S hx E a α β]; congr 1
  exact Finset.sum_congr rfl fun γ _ ↦ Finset.mul_sum ..

/-! ### 2. Unimodular trace identities (`main.tex` line 1302) -/

/-- Unimodular trace identity (`main.tex` line 1302):
$\sum_{\alpha,\beta} d^{\alpha\beta} \mathscr D_{\tilde E} d_{\alpha\beta} = \sigma_{\tilde E}$. -/
theorem sum_orbitMetricInv_mul_covDerivOrbitMetric
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S)
    (E : Idx nP nV) :
    ∑ α : Fin nG, ∑ β : Fin nG, orbitMetricInv S x α β * covDerivOrbitMetric S x E α β =
      sigmaDeriv S x E := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hpd : (∑ α : Fin nG, ∑ β : Fin nG,
        orbitMetricInv S x α β * pderiv E (fun y ↦ orbitMetric S y α β) x) =
      sigmaDeriv S x E := by
    rw [sigmaDeriv_eq_sum_orbitMetricInv_pderiv S hx]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ congrArg _ ?_
    refine pderiv_congr_of_eventuallyEq E ?_
    filter_upwards [(isOpen_fullDomain S).mem_nhds hx] with y hy
    exact orbitMetric_symm S ((mem_fullDomain S y).mp hy) α β
  have h1 : (∑ α : Fin nG, ∑ β : Fin nG, orbitMetricInv S x α β * ∑ γ : Fin nG, ∑ φ : Fin nG,
        mechConn S x γ E * (structConst S.basis φ γ α * orbitMetric S x φ β)) = 0 := by
    have hexp (α β) : orbitMetricInv S x α β * ∑ γ, ∑ φ, mechConn S x γ E *
          (structConst S.basis φ γ α * orbitMetric S x φ β) =
        ∑ γ, ∑ φ, mechConn S x γ E * structConst S.basis φ γ α *
          (orbitMetricInv S x α β * orbitMetric S x β φ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun φ _ ↦ ?_
      rw [orbitMetric_symm S hxP φ β]; ring
    simp_rw [hexp]; rw [sum_comm_2_2]; refine Finset.sum_eq_zero fun γ _ ↦ ?_
    simp_rw [← Finset.mul_sum, sum_orbitMetricInv_mul_orbitMetric S hx]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Finset.mul_sum, sum_structConst_diag_eq_zero, mul_zero]
  have h2 : (∑ α : Fin nG, ∑ β : Fin nG, orbitMetricInv S x α β * ∑ γ : Fin nG, ∑ φ : Fin nG,
        mechConn S x γ E * (structConst S.basis φ γ β * orbitMetric S x α φ)) = 0 := by
    have hexp (α β) : orbitMetricInv S x α β * ∑ γ, ∑ φ, mechConn S x γ E *
          (structConst S.basis φ γ β * orbitMetric S x α φ) =
        ∑ γ, ∑ φ, mechConn S x γ E * structConst S.basis φ γ β *
          (orbitMetricInv S x β α * orbitMetric S x α φ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun φ _ ↦ ?_
      rw [orbitMetricInv_symm S hxP α β]; ring
    simp_rw [hexp]; rw [sum_comm_2_2]; refine Finset.sum_eq_zero fun γ _ ↦ ?_
    conv_lhs => arg 2; ext φ; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_orbitMetricInv_mul_orbitMetric S hx]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Finset.mul_sum, sum_structConst_diag_eq_zero, mul_zero]
  simp_rw [covDerivOrbitMetric_def, mul_sub, Finset.sum_sub_distrib, mul_add,
    Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
  rw [hpd, h1, h2, add_zero, sub_zero]

/-- Twisted unimodular trace identity (`main.tex` line 1302):
$\sum_{\alpha,\beta} \tilde d^{\alpha\beta} \tilde{\mathscr D}_{\tilde E} \tilde d_{\alpha\beta} =
\sigma_{\tilde E}$. -/
theorem sum_twistedMetricInv_mul_twistedCovDerivOrbitMetric
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G)
    (E : Idx nP nV) :
    ∑ α : Fin nG, ∑ β : Fin nG,
      twistedMetricInv S.basis (orbitMetricInv S x) a α β *
        twistedCovDerivOrbitMetric S x a E α β = sigmaDeriv S x E := by
  simp_rw [twistedCovDerivOrbitMetric_eq_sum_adMatrix S hx, Finset.mul_sum]
  rw [sum_comm_2_2]
  have hs (μ ν : Fin nG) : (∑ α : Fin nG, ∑ β : Fin nG,
        twistedMetricInv S.basis (orbitMetricInv S x) a α β *
          (adMatrix S.basis a μ α * adMatrix S.basis a ν β * covDerivOrbitMetric S x E μ ν)) =
      orbitMetricInv S x μ ν * covDerivOrbitMetric S x E μ ν := by
    rw [← sum_adMatrix_mul_twistedMetricInv_mul_adMatrix S.basis (orbitMetricInv S x) a μ ν,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun β _ ↦ by ring
  simp_rw [hs]; exact sum_orbitMetricInv_mul_covDerivOrbitMetric S hx E

/-! ### 3. Squared second fundamental form and twisted-form equivalences (`main.tex` line 1432) -/

/-- Squared norm of the second fundamental form of the orbit (`main.tex` line 1432):
$\|j\|^2 = \frac{1}{4} h^{\tilde A' \tilde B'} d^{\alpha\varepsilon} d^{\nu\beta}
(\mathscr D_{\tilde A'} d_{\varepsilon\nu}) (\mathscr D_{\tilde B'} d_{\alpha\beta})$. -/
def secondFundFormSq (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) : ℝ :=
  (1 / 4 : ℝ) * ∑ A' : Idx nP nV, ∑ B' : Idx nP nV, ∑ α : Fin nG, ∑ ε : Fin nG,
    ∑ ν : Fin nG, ∑ β : Fin nG,
      horizMetricInv S x A' B' * orbitMetricInv S x α ε * orbitMetricInv S x ν β *
        covDerivOrbitMetric S x A' ε ν * covDerivOrbitMetric S x B' α β

/-- Defining formula for `secondFundFormSq`. -/
theorem secondFundFormSq_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    secondFundFormSq S x =
      (1 / 4 : ℝ) * ∑ A' : Idx nP nV, ∑ B' : Idx nP nV, ∑ α : Fin nG, ∑ ε : Fin nG,
        ∑ ν : Fin nG, ∑ β : Fin nG,
          horizMetricInv S x A' B' * orbitMetricInv S x α ε * orbitMetricInv S x ν β *
            covDerivOrbitMetric S x A' ε ν * covDerivOrbitMetric S x B' α β := by
  rw [secondFundFormSq]

/-- Unscaled twisted-derivative contraction equals $4 \|j\|^2$ on `fullDomain S`. -/
private lemma sum_horizMetricInv_mul_horizDeriv_twistedMetric_sq_base
    (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    (∑ A : Idx nP nV, ∑ C : Idx nP nV, horizMetricInv S x A C *
        ∑ μ : Fin nG, ∑ ν : Fin nG, ∑ α : Fin nG, ∑ σ : Fin nG,
          (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
            horizDeriv S C (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b ν α) x a) *
          (twistedMetricInv S.basis (orbitMetricInv S x) a α σ *
            horizDeriv S A (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b σ μ) x a)) =
      4 * secondFundFormSq S x := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hAC (f : Idx nP nV → Idx nP nV → ℝ) :
      (∑ A : Idx nP nV, ∑ C : Idx nP nV, horizMetricInv S x A C *
        ∑ B' : Idx nP nV, projN S x B' C * ∑ A' : Idx nP nV, projN S x A' A * f A' B') =
      ∑ A' : Idx nP nV, ∑ B' : Idx nP nV, horizMetricInv S x A' B' * f A' B' := by
    have hA (C : Idx nP nV) : (∑ A, horizMetricInv S x A C * ∑ B', projN S x B' C *
          ∑ A', projN S x A' A * f A' B') =
        ∑ A', horizMetricInv S x A' C * ∑ B', projN S x B' C * f A' B' := by
      have hterm (A : Idx nP nV) : horizMetricInv S x A C * ∑ B', projN S x B' C *
            ∑ A', projN S x A' A * f A' B' =
          ∑ A', horizMetricInv S x C A * projN S x A' A * ∑ B', projN S x B' C * f A' B' := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A' _ ↦ Finset.sum_congr rfl fun B' _ ↦ ?_
        rw [horizMetricInv_symm S hxP A C]; ring
      simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun A' _ ↦ ?_
      rw [← Finset.sum_mul, sum_horizMetricInv_mul_projN S hx C A', horizMetricInv_symm S hxP C A']
    have hC (A' : Idx nP nV) : (∑ C, horizMetricInv S x A' C * ∑ B', projN S x B' C * f A' B') =
        ∑ B', horizMetricInv S x A' B' * f A' B' := by
      conv_lhs => arg 2; ext C; rw [Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun B' _ ↦ ?_
      simp_rw [← mul_assoc, ← Finset.sum_mul, sum_horizMetricInv_mul_projN S hx A' B']
    rw [Finset.sum_comm]; simp_rw [hA]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun A' _ ↦ hC A'
  have h1 : (∑ A : Idx nP nV, ∑ C : Idx nP nV, horizMetricInv S x A C *
        ∑ μ, ∑ ν, ∑ α, ∑ σ,
          (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
            horizDeriv S C (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b ν α) x a) *
          (twistedMetricInv S.basis (orbitMetricInv S x) a α σ *
            horizDeriv S A (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b σ μ) x a)) =
      ∑ A' : Idx nP nV, ∑ B' : Idx nP nV, horizMetricInv S x A' B' *
        ∑ μ, ∑ ν, ∑ α, ∑ σ,
          (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
            twistedCovDerivOrbitMetric S x a B' ν α) *
          (twistedMetricInv S.basis (orbitMetricInv S x) a α σ *
            twistedCovDerivOrbitMetric S x a A' σ μ) := by
    conv_rhs => rw [← hAC]
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun C _ ↦ congrArg _ ?_
    simp_rw [horizDeriv_twistedMetric_eq_sum_projN_twistedCovDeriv S hx]
    have hsplit (μ ν α σ) : (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
          ∑ B', projN S x B' C * twistedCovDerivOrbitMetric S x a B' ν α) *
        (twistedMetricInv S.basis (orbitMetricInv S x) a α σ *
          ∑ A', projN S x A' A * twistedCovDerivOrbitMetric S x a A' σ μ) =
        ∑ B', projN S x B' C * ∑ A', projN S x A' A *
          ((twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
              twistedCovDerivOrbitMetric S x a B' ν α) *
            (twistedMetricInv S.basis (orbitMetricInv S x) a α σ *
              twistedCovDerivOrbitMetric S x a A' σ μ)) := by
      have hd1 : twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
            ∑ B', projN S x B' C * twistedCovDerivOrbitMetric S x a B' ν α =
          ∑ B', twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
            (projN S x B' C * twistedCovDerivOrbitMetric S x a B' ν α) := Finset.mul_sum ..
      have hd2 : twistedMetricInv S.basis (orbitMetricInv S x) a α σ *
            ∑ A', projN S x A' A * twistedCovDerivOrbitMetric S x a A' σ μ =
          ∑ A', twistedMetricInv S.basis (orbitMetricInv S x) a α σ *
            (projN S x A' A * twistedCovDerivOrbitMetric S x a A' σ μ) := Finset.mul_sum ..
      rw [hd1, hd2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun B' _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun A' _ ↦ by ring
    simp_rw [hsplit]
    rw [sum_comm_4_1]; refine Finset.sum_congr rfl fun B' _ ↦ ?_
    simp_rw [← Finset.mul_sum]; congr 1
    rw [sum_comm_4_1]; refine Finset.sum_congr rfl fun A' _ ↦ ?_
    simp_rw [← Finset.mul_sum]
  have hinner (A' B' : Idx nP nV) : (∑ μ, ∑ ν, ∑ α, ∑ σ,
        (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
          twistedCovDerivOrbitMetric S x a B' ν α) *
        (twistedMetricInv S.basis (orbitMetricInv S x) a α σ *
          twistedCovDerivOrbitMetric S x a A' σ μ)) =
      ∑ α, ∑ ε, ∑ ν, ∑ β, orbitMetricInv S x α ε * orbitMetricInv S x ν β *
        covDerivOrbitMetric S x A' ε ν * covDerivOrbitMetric S x B' α β := by
    have hexp (μ ν α σ) : (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
          twistedCovDerivOrbitMetric S x a B' ν α) *
        (twistedMetricInv S.basis (orbitMetricInv S x) a α σ *
          twistedCovDerivOrbitMetric S x a A' σ μ) =
        ∑ β, ∑ α', ∑ ε, ∑ ν',
          (adMatrix S.basis a ν' μ * twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
              adMatrix S.basis a β ν) *
            (adMatrix S.basis a α' α * twistedMetricInv S.basis (orbitMetricInv S x) a α σ *
              adMatrix S.basis a ε σ) *
            (covDerivOrbitMetric S x A' ε ν' * covDerivOrbitMetric S x B' β α') := by
      rw [twistedCovDerivOrbitMetric_eq_sum_adMatrix S hx,
        twistedCovDerivOrbitMetric_eq_sum_adMatrix S hx, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α' _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν' _ ↦ by ring
    simp_rw [hexp]
    refine (sum_comm_4_1 _).trans <| (Finset.sum_congr rfl fun β _ ↦ (sum_comm_4_1 _).trans <|
      Finset.sum_congr rfl fun α' _ ↦ (sum_comm_4_1 _).trans <|
      Finset.sum_congr rfl fun ε _ ↦ sum_comm_4_1 _).trans ?_
    have hcon (β α' ε ν') : (∑ μ, ∑ ν, ∑ α, ∑ σ,
          (adMatrix S.basis a ν' μ * twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
              adMatrix S.basis a β ν) *
            (adMatrix S.basis a α' α * twistedMetricInv S.basis (orbitMetricInv S x) a α σ *
              adMatrix S.basis a ε σ) *
            (covDerivOrbitMetric S x A' ε ν' * covDerivOrbitMetric S x B' β α')) =
        orbitMetricInv S x α' ε * orbitMetricInv S x ν' β *
          covDerivOrbitMetric S x A' ε ν' * covDerivOrbitMetric S x B' β α' := by
      have hf1 : (∑ μ, ∑ ν, adMatrix S.basis a ν' μ *
            twistedMetricInv S.basis (orbitMetricInv S x) a μ ν * adMatrix S.basis a β ν) =
          orbitMetricInv S x ν' β :=
        sum_adMatrix_mul_twistedMetricInv_mul_adMatrix ..
      have hf2 : (∑ α, ∑ σ, adMatrix S.basis a α' α *
            twistedMetricInv S.basis (orbitMetricInv S x) a α σ * adMatrix S.basis a ε σ) =
          orbitMetricInv S x α' ε :=
        sum_adMatrix_mul_twistedMetricInv_mul_adMatrix ..
      have hprod : (∑ μ, ∑ ν, ∑ α, ∑ σ,
            (adMatrix S.basis a ν' μ * twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
                adMatrix S.basis a β ν) *
              (adMatrix S.basis a α' α * twistedMetricInv S.basis (orbitMetricInv S x) a α σ *
                adMatrix S.basis a ε σ) *
              (covDerivOrbitMetric S x A' ε ν' * covDerivOrbitMetric S x B' β α')) =
          (∑ μ, ∑ ν, adMatrix S.basis a ν' μ *
              twistedMetricInv S.basis (orbitMetricInv S x) a μ ν * adMatrix S.basis a β ν) *
            (∑ α, ∑ σ, adMatrix S.basis a α' α *
              twistedMetricInv S.basis (orbitMetricInv S x) a α σ * adMatrix S.basis a ε σ) *
            (covDerivOrbitMetric S x A' ε ν' * covDerivOrbitMetric S x B' β α') := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      rw [hprod, hf1, hf2]; ring
    simp_rw [hcon]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ ↦
      Finset.sum_congr rfl fun β _ ↦ ?_
    rw [covDerivOrbitMetric_symm S hxP B' β α]
  rw [h1]; simp_rw [hinner, secondFundFormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A' _ ↦ Finset.sum_congr rfl fun B' _ ↦
    Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun ε _ ↦
    Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring

/-- Twisted-form equivalence of `secondFundFormSq` matching the horizontal remainder
(`RicciRemainders.lean`): $\frac{1}{4} h^{\tilde A \tilde C} \dots = \|j\|^2$. -/
theorem sum_horizMetricInv_mul_horizDeriv_twistedMetric_sq_left
    (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    (1 / 4 : ℝ) * ∑ A : Idx nP nV, ∑ C : Idx nP nV, horizMetricInv S x A C *
        ∑ μ : Fin nG, ∑ ν : Fin nG, ∑ α : Fin nG, ∑ σ : Fin nG,
          (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
            horizDeriv S C (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b ν α) x a) *
          (twistedMetricInv S.basis (orbitMetricInv S x) a α σ *
            horizDeriv S A (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b σ μ) x a) =
      secondFundFormSq S x := by
  rw [sum_horizMetricInv_mul_horizDeriv_twistedMetric_sq_base S hx a]; ring

/-- Twisted-form equivalence of `2 * secondFundFormSq` matching the orbit remainder
(`RicciRemaindersOrbit.lean`). -/
theorem sum_horizMetricInv_mul_horizDeriv_twistedMetric_sq_orbit
    (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    (1 / 2 : ℝ) * ∑ B : Idx nP nV, ∑ C : Idx nP nV, horizMetricInv S x B C *
        ∑ α : Fin nG, ∑ β : Fin nG, ∑ μ : Fin nG, ∑ ν : Fin nG,
          (twistedMetricInv S.basis (orbitMetricInv S x) a α β *
            horizDeriv S C (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ β) x a) *
          (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
            horizDeriv S B (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b ν α) x a) =
      2 * secondFundFormSq S x := by
  have heq : (∑ B : Idx nP nV, ∑ C : Idx nP nV, horizMetricInv S x B C *
        ∑ μ, ∑ ν, ∑ α, ∑ σ,
          (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
            horizDeriv S C (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b α ν) x a) *
          (twistedMetricInv S.basis (orbitMetricInv S x) a α σ *
            horizDeriv S B (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b σ μ) x a)) =
      4 * secondFundFormSq S x := by
    rw [← sum_horizMetricInv_mul_horizDeriv_twistedMetric_sq_base S hx a]
    refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun C _ ↦ congrArg _ <|
      Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
      Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [horizDeriv_twistedMetric_symm S hx C a α ν]
  linarith [heq]

/-! ### 4. Inverse horizontal derivative and second-order cancellation (`main.tex` lines 1312–1393)
-/

/-- Horizontal derivative of the inverse twisted orbit metric on `fullDomain S`:
$H_{\tilde B} \tilde d^{\alpha\beta} =
-\sum_{\gamma,\tau} \tilde d^{\alpha\gamma} (H_{\tilde B} \tilde d_{\gamma\tau})
\tilde d^{\tau\beta}$. -/
theorem horizDeriv_twistedMetricInv_eq (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (B : Idx nP nV) (a : G) (α β : Fin nG) :
    horizDeriv S B (fun y b ↦ twistedMetricInv S.basis (orbitMetricInv S y) b α β) x a =
      -∑ γ : Fin nG, ∑ τ : Fin nG,
        twistedMetricInv S.basis (orbitMetricInv S x) a α γ *
          horizDeriv S B (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b γ τ) x a *
          twistedMetricInv S.basis (orbitMetricInv S x) a τ β := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hdInvC (i j) :=
    diffAt_two S hx ((contDiffOn_twistedMetricInv_coord S a i j).of_le (by norm_num))
  have hdC (i j) := diffAt_two S hx ((contDiffOn_twistedMetric_coord S a i j).of_le (by norm_num))
  have hdInvG (i j) :=
    (contMDiff_twistedMetricInv_entry S.basis (orbitMetricInv S x) i j).mdifferentiable
      (by simp) a
  have hdG (i j) := (contMDiff_twistedMetric S x i j).mdifferentiable (by simp) a
  have hprod (τ : Fin nG) :
      (∑ γ : Fin nG,
        (horizDeriv S B (fun y b ↦ twistedMetricInv S.basis (orbitMetricInv S y) b α γ) x a *
            twistedMetric S.basis (orbitMetric S x) a γ τ +
          twistedMetricInv S.basis (orbitMetricInv S x) a α γ *
            horizDeriv S B (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b γ τ) x a)) = 0 := by
    have hzero : horizDeriv S B (fun y b ↦ ∑ γ : Fin nG,
        twistedMetricInv S.basis (orbitMetricInv S y) b α γ *
          twistedMetric S.basis (orbitMetric S y) b γ τ) x a = 0 := by
      rw [horizDeriv_congr_coord S hx B (fun y hy b ↦ sum_twistedMetricInv_mul_twistedMetric S.basis
        (orbitMetricInv_mul_orbitMetric S ((mem_fullDomain S y).mp hy)) b α τ) a, horizDeriv_const]
    rw [horizDeriv_sum S Finset.univ B (fun γ _ ↦ (hdInvC α γ).fun_mul (hdC γ τ))
      (fun γ _ ↦ (hdInvG α γ).mul (hdG γ τ))] at hzero
    rw [← hzero]; exact Finset.sum_congr rfl fun γ _ ↦
      (horizDeriv_mul S B
        (f := fun y b ↦ twistedMetricInv S.basis (orbitMetricInv S y) b α γ)
        (g := fun y b ↦ twistedMetric S.basis (orbitMetric S y) b γ τ)
        (hdInvC α γ) (hdC γ τ) (hdInvG α γ) (hdG γ τ)).symm
  have hsum : ∑ τ : Fin nG, (∑ γ : Fin nG,
        (horizDeriv S B (fun y b ↦ twistedMetricInv S.basis (orbitMetricInv S y) b α γ) x a *
            twistedMetric S.basis (orbitMetric S x) a γ τ +
          twistedMetricInv S.basis (orbitMetricInv S x) a α γ *
            horizDeriv S B (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b γ τ) x a)) *
        twistedMetricInv S.basis (orbitMetricInv S x) a τ β = 0 := by
    simp [hprod]
  have hleft : ∑ τ : Fin nG, (∑ γ : Fin nG,
        horizDeriv S B (fun y b ↦ twistedMetricInv S.basis (orbitMetricInv S y) b α γ) x a *
          twistedMetric S.basis (orbitMetric S x) a γ τ) *
        twistedMetricInv S.basis (orbitMetricInv S x) a τ β =
      horizDeriv S B (fun y b ↦ twistedMetricInv S.basis (orbitMetricInv S y) b α β) x a := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    have hc (γ : Fin nG) : (∑ τ, horizDeriv S B (fun y b ↦
          twistedMetricInv S.basis (orbitMetricInv S y) b α γ) x a *
          twistedMetric S.basis (orbitMetric S x) a γ τ *
          twistedMetricInv S.basis (orbitMetricInv S x) a τ β) =
        horizDeriv S B (fun y b ↦ twistedMetricInv S.basis (orbitMetricInv S y) b α γ) x a *
          ∑ τ, twistedMetricInv S.basis (orbitMetricInv S x) a β τ *
            twistedMetric S.basis (orbitMetric S x) a τ γ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [(twistedMetric_symm S.basis (Matrix.ext fun i j ↦ orbitMetric_symm S hxP j i) a).apply γ
        τ, (twistedMetricInv_symm S.basis (Matrix.ext fun i j ↦ orbitMetricInv_symm S hxP j i)
        a).apply τ β]; ring
    simp_rw [hc, sum_twistedMetricInv_mul_twistedMetric S.basis (orbitMetricInv_mul_orbitMetric S
      hxP) a]; simp
  have hright : ∑ τ : Fin nG, (∑ γ : Fin nG,
        twistedMetricInv S.basis (orbitMetricInv S x) a α γ *
          horizDeriv S B (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b γ τ) x a) *
        twistedMetricInv S.basis (orbitMetricInv S x) a τ β =
      ∑ γ : Fin nG, ∑ τ : Fin nG,
        twistedMetricInv S.basis (orbitMetricInv S x) a α γ *
          horizDeriv S B (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b γ τ) x a *
          twistedMetricInv S.basis (orbitMetricInv S x) a τ β := by
    simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  simp_rw [Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib, hleft, hright] at hsum
  linarith

private lemma sum_horizDeriv_twistedMetricInv_contraction
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    (∑ B : Idx nP nV, ∑ C : Idx nP nV, ∑ α : Fin nG, ∑ β : Fin nG,
        horizDeriv S B (fun y b ↦
          twistedMetricInv S.basis (orbitMetricInv S y) b α β * (horizMetricInv S y B C *
            horizDeriv S C (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) y b)) x a) =
      (∑ E : Idx nP nV, ∑ C : Idx nP nV,
          horizMetricInv S x E C * pderiv E (fun y ↦ sigmaDeriv S y C) x) -
      (∑ B : Idx nP nV, ∑ M : Idx nP nV, ∑ R : Idx nP nV,
          horizMetricInv S x B M * horizChristoffel S x R B M * sigmaDeriv S x R) -
      (∑ B : Idx nP nV, ∑ M : Idx nP nV, ∑ R : Idx nP nV,
          horizMetricInv S x B M * horizChristoffel S x R B R * sigmaDeriv S x M) := by
  have hdInvC (α β) :=
    diffAt_two S hx ((contDiffOn_twistedMetricInv_coord S a α β).of_le (by norm_num))
  have hdInvG (α β) :=
    (contMDiff_twistedMetricInv_entry S.basis (orbitMetricInv S x) α β).mdifferentiable
      (by simp) a
  have hC_diff (B C α β) := (diffAt_two S hx (contDiffOn_horizMetricInv_entry S B C)).fun_mul
    (diffAt_horizDeriv_twistedMetric S hx a C α β)
  have hG_diff (B C α β) : MDifferentiableAt I_G 𝓘(ℝ) (fun b ↦ horizMetricInv S x B C *
      horizDeriv S C (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) x b) a :=
    mdifferentiableAt_const.mul (mdiffAt_horizDeriv_twistedMetric S hx a C α β)
  have hB (B : Idx nP nV) : (∑ C, ∑ α, ∑ β, horizDeriv S B (fun y b ↦
        twistedMetricInv S.basis (orbitMetricInv S y) b α β * (horizMetricInv S y B C *
          horizDeriv S C (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) y b)) x a) =
      ∑ E : Idx nP nV, projN S x E B *
        pderiv E (fun y ↦ ∑ C, horizMetricInv S y B C * sigmaDeriv S y C) x := by
    have hαβ (C α) : (∑ β, horizDeriv S B (fun y b ↦
          twistedMetricInv S.basis (orbitMetricInv S y) b α β * (horizMetricInv S y B C *
            horizDeriv S C (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) y b)) x a) =
        horizDeriv S B (fun y b ↦ ∑ β, twistedMetricInv S.basis (orbitMetricInv S y) b α β *
          (horizMetricInv S y B C * horizDeriv S C
            (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) y b)) x a :=
      (horizDeriv_sum S Finset.univ B (fun β _ ↦ (hdInvC α β).fun_mul (hC_diff B C α β))
        (fun β _ ↦ (hdInvG α β).mul (hG_diff B C α β))).symm
    have hα (C) : (∑ α, horizDeriv S B (fun y b ↦ ∑ β,
          twistedMetricInv S.basis (orbitMetricInv S y) b α β * (horizMetricInv S y B C *
            horizDeriv S C (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) y b)) x a) =
        horizDeriv S B (fun y b ↦ ∑ α, ∑ β,
          twistedMetricInv S.basis (orbitMetricInv S y) b α β * (horizMetricInv S y B C *
            horizDeriv S C (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) y b)) x a :=
      (horizDeriv_sum S Finset.univ B
        (fun α _ ↦ DifferentiableAt.fun_sum fun β _ ↦ (hdInvC α β).fun_mul (hC_diff B C α β))
        (fun α _ ↦ mdiffAt_sum Finset.univ fun β _ ↦ (hdInvG α β).mul (hG_diff B C α β))).symm
    have hC : (∑ C, horizDeriv S B (fun y b ↦ ∑ α, ∑ β,
          twistedMetricInv S.basis (orbitMetricInv S y) b α β * (horizMetricInv S y B C *
            horizDeriv S C (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) y b)) x a) =
        horizDeriv S B (fun y b ↦ ∑ C, ∑ α, ∑ β,
          twistedMetricInv S.basis (orbitMetricInv S y) b α β * (horizMetricInv S y B C *
            horizDeriv S C (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) y b)) x a :=
      (horizDeriv_sum S Finset.univ B
        (fun C _ ↦ DifferentiableAt.fun_sum fun α _ ↦ DifferentiableAt.fun_sum fun β _ ↦
          (hdInvC α β).fun_mul (hC_diff B C α β))
        (fun C _ ↦ mdiffAt_sum Finset.univ fun α _ ↦ mdiffAt_sum Finset.univ fun β _ ↦
          (hdInvG α β).mul (hG_diff B C α β))).symm
    simp_rw [hαβ, hα, hC]
    rw [horizDeriv_congr_coord S hx B (fun y hy b ↦ Finset.sum_congr rfl fun C _ ↦ by
        have hm : (∑ α, ∑ β, twistedMetricInv S.basis (orbitMetricInv S y) b α β *
            (horizMetricInv S y B C * horizDeriv S C (fun z c ↦
              twistedMetric S.basis (orbitMetric S z) c α β) y b)) =
            horizMetricInv S y B C * ∑ α, ∑ β, twistedMetricInv S.basis (orbitMetricInv S y) b α β
              * horizDeriv S C (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) y b := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hm, sum_twistedMetricInv_mul_horizDeriv_twistedMetric S hy b C]) a,
      horizDeriv_of_indep_group]
  have hp (B E : Idx nP nV) :
      pderiv E (fun y ↦ ∑ C, horizMetricInv S y B C * sigmaDeriv S y C) x =
      ∑ C, (pderiv E (fun y ↦ horizMetricInv S y B C) x * sigmaDeriv S x C +
        horizMetricInv S x B C * pderiv E (fun y ↦ sigmaDeriv S y C) x) := by
    rw [pderiv_sum Finset.univ E fun C _ ↦
      (diffAt_two S hx (contDiffOn_horizMetricInv_entry S B C)).fun_mul
        (diffAt_two S hx (contDiffOn_sigmaDeriv S C))]
    exact Finset.sum_congr rfl fun C _ ↦ pderiv_mul E
      (diffAt_two S hx (contDiffOn_horizMetricInv_entry S B C))
      (diffAt_two S hx (contDiffOn_sigmaDeriv S C))
  simp_rw [hB, hp, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  have ht1 : (∑ B, ∑ E, ∑ C, projN S x E B * pderiv E (fun y ↦ horizMetricInv S y B C) x *
        sigmaDeriv S x C) =
      -(∑ B, ∑ M, ∑ R, horizMetricInv S x B M * horizChristoffel S x R B M * sigmaDeriv S x R) -
      (∑ B, ∑ M, ∑ R, horizMetricInv S x B M * horizChristoffel S x R B R * sigmaDeriv S x M) :=
    sum_projN_pderiv_horizMetricInv_mul_sigmaDeriv S hx
  have ht2 : (∑ B, ∑ E, ∑ C,
        projN S x E B * (horizMetricInv S x B C * pderiv E (fun y ↦ sigmaDeriv S y C) x)) =
      ∑ E, ∑ C, horizMetricInv S x E C * pderiv E (fun y ↦ sigmaDeriv S y C) x := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun E _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun C _ ↦ ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul, sum_projN_mul_horizMetricInv S hx E C]
  rw [ht2, show (∑ B, ∑ E, ∑ C, projN S x E B *
      (pderiv E (fun y ↦ horizMetricInv S y B C) x * sigmaDeriv S x C)) =
    ∑ B, ∑ E, ∑ C, projN S x E B * pderiv E (fun y ↦ horizMetricInv S y B C) x *
      sigmaDeriv S x C from Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ (mul_assoc ..).symm, ht1]
  ring

/-- Second-order `horizDeriv` cancellation identity (`main.tex` lines 1312–1393) on `fullDomain S`
for unimodular `G`: splits the nested `horizDeriv` term of
`sum_twistedMetricInv_checkRicciRemainderOrbit` into the second-order part of
`horizLaplacian S (logDetOrbit S) x`, the Christoffel trace term that cancels the remainder
trace term, and `+ 2 * secondFundFormSq S x`. -/
theorem sum_twistedMetricInv_horizDeriv_second_order
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    (1 / 2 : ℝ) * ∑ B : Idx nP nV, ∑ C : Idx nP nV, ∑ α : Fin nG, ∑ β : Fin nG,
        twistedMetricInv S.basis (orbitMetricInv S x) a α β *
          horizDeriv S B (fun y b ↦ horizMetricInv S y B C *
            horizDeriv S C (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) y b) x a =
      (1 / 2 : ℝ) * ∑ E : Idx nP nV, ∑ C : Idx nP nV,
        horizMetricInv S x E C * pderiv E (fun y ↦ sigmaDeriv S y C) x -
      (1 / 2 : ℝ) * ∑ B : Idx nP nV, ∑ M : Idx nP nV, ∑ R : Idx nP nV,
        horizMetricInv S x B M * horizChristoffel S x R B M * sigmaDeriv S x R -
      (1 / 2 : ℝ) * ∑ B : Idx nP nV, ∑ M : Idx nP nV, ∑ R : Idx nP nV,
        horizMetricInv S x B M * horizChristoffel S x R B R * sigmaDeriv S x M +
      2 * secondFundFormSq S x := by
  have hdInvC (α β) :=
    diffAt_two S hx ((contDiffOn_twistedMetricInv_coord S a α β).of_le (by norm_num))
  have hdInvG (α β) :=
    (contMDiff_twistedMetricInv_entry S.basis (orbitMetricInv S x) α β).mdifferentiable
      (by simp) a
  have hC_diff (B C α β) := (diffAt_two S hx (contDiffOn_horizMetricInv_entry S B C)).fun_mul
    (diffAt_horizDeriv_twistedMetric S hx a C α β)
  have hG_diff (B C α β) : MDifferentiableAt I_G 𝓘(ℝ) (fun b ↦ horizMetricInv S x B C *
      horizDeriv S C (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) x b) a :=
    mdifferentiableAt_const.mul (mdiffAt_horizDeriv_twistedMetric S hx a C α β)
  have hsplit (B C α β) : twistedMetricInv S.basis (orbitMetricInv S x) a α β *
        horizDeriv S B (fun y b ↦ horizMetricInv S y B C *
          horizDeriv S C (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) y b) x a =
      horizDeriv S B (fun y b ↦ twistedMetricInv S.basis (orbitMetricInv S y) b α β *
          (horizMetricInv S y B C *
            horizDeriv S C (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) y b)) x a -
        horizDeriv S B (fun y b ↦ twistedMetricInv S.basis (orbitMetricInv S y) b α β) x a *
          (horizMetricInv S x B C *
            horizDeriv S C (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) x a) := by
    linarith [horizDeriv_mul S B
      (f := fun y b ↦ twistedMetricInv S.basis (orbitMetricInv S y) b α β)
      (g := fun y b ↦ horizMetricInv S y B C *
        horizDeriv S C (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) y b)
      (hdInvC α β) (hC_diff B C α β) (hdInvG α β) (hG_diff B C α β)]
  have hpart2 : -(1 / 2 : ℝ) * ∑ B : Idx nP nV, ∑ C : Idx nP nV, ∑ α : Fin nG, ∑ β : Fin nG,
        horizDeriv S B (fun y b ↦ twistedMetricInv S.basis (orbitMetricInv S y) b α β) x a *
          (horizMetricInv S x B C *
            horizDeriv S C (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) x a) =
      2 * secondFundFormSq S x := by
    have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
    have hBC (B C : Idx nP nV) : -(∑ α, ∑ β,
          horizDeriv S B (fun y b ↦ twistedMetricInv S.basis (orbitMetricInv S y) b α β) x a *
            (horizMetricInv S x B C * horizDeriv S C (fun z c ↦
              twistedMetric S.basis (orbitMetric S z) c α β) x a)) =
        horizMetricInv S x B C * ∑ α', ∑ β', ∑ μ', ∑ ν',
          (twistedMetricInv S.basis (orbitMetricInv S x) a α' β' *
            horizDeriv S C (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ' β') x a) *
          (twistedMetricInv S.basis (orbitMetricInv S x) a μ' ν' *
            horizDeriv S B (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b ν' α') x a) := by
      simp_rw [horizDeriv_twistedMetricInv_eq S hx B a, neg_mul, Finset.sum_neg_distrib, neg_neg,
        Finset.sum_mul]
      rw [sum_comm_2_1]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α' _ ↦ Finset.sum_congr rfl fun β' _ ↦
        Finset.sum_congr rfl fun μ' _ ↦ Finset.sum_congr rfl fun ν' _ ↦ ?_
      rw [(twistedMetricInv_symm S.basis (Matrix.ext fun i j ↦ orbitMetricInv_symm S hxP j i)
          a).apply α' β',
        (twistedMetricInv_symm S.basis (Matrix.ext fun i j ↦ orbitMetricInv_symm S hxP j i)
          a).apply μ' ν',
        horizDeriv_twistedMetric_symm S hx C a β' μ',
        horizDeriv_twistedMetric_symm S hx B a α' ν']
      ring
    calc -(1 / 2 : ℝ) * ∑ B, ∑ C, ∑ α, ∑ β, _
        = (1 / 2 : ℝ) * ∑ B, ∑ C, -(∑ α, ∑ β,
            horizDeriv S B (fun y b ↦ twistedMetricInv S.basis (orbitMetricInv S y) b α β) x a *
              (horizMetricInv S x B C * horizDeriv S C
                (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) x a)) := by
          rw [show -(1 / 2 : ℝ) = (1 / 2 : ℝ) * (-1 : ℝ) by ring, mul_assoc]; congr 1
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ neg_one_mul _
      _ = _ := by
          simp_rw [hBC]; exact sum_horizMetricInv_mul_horizDeriv_twistedMetric_sq_orbit S hx a
  simp_rw [hsplit, Finset.sum_sub_distrib, mul_sub]
  rw [sum_horizDeriv_twistedMetricInv_contraction S hx a]
  linarith [hpart2]

/-- Simplified evaluation of $\tilde d^{\alpha\beta} \check R'_{\alpha\beta}$ on `fullDomain S`
for unimodular `G` (`main.tex` lines 1316–1441), after expanding the second-order `horizDeriv`
term and cancelling both the `horizChristoffel S x R B R` trace term and `2 * secondFundFormSq`.
-/
theorem sum_twistedMetricInv_checkRicciRemainderOrbit_simplified
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    (∑ α : Fin nG, ∑ β : Fin nG,
        twistedMetricInv S.basis (orbitMetricInv S x) a α β *
          checkRicciRemainderOrbit S x a α β) =
      (1 / 2 : ℝ) * ∑ E : Idx nP nV, ∑ C : Idx nP nV,
        horizMetricInv S x E C * pderiv E (fun y ↦ sigmaDeriv S y C) x -
      (1 / 2 : ℝ) * ∑ B : Idx nP nV, ∑ M : Idx nP nV, ∑ R : Idx nP nV,
        horizMetricInv S x B M * horizChristoffel S x R B M * sigmaDeriv S x R +
      (1 / 4 : ℝ) * sigmaGradSq S x -
      (1 / 4 : ℝ) * mechCurvSq S x := by
  rw [sum_twistedMetricInv_checkRicciRemainderOrbit S hx a,
    sum_twistedMetricInv_horizDeriv_second_order S hx a,
    sum_horizMetricInv_mul_horizDeriv_twistedMetric_sq_orbit S hx a]
  have htr : (∑ E : Idx nP nV, ∑ C : Idx nP nV, ∑ R : Idx nP nV,
        horizMetricInv S x E C * sigmaDeriv S x C * horizChristoffel S x R E R) =
      ∑ B : Idx nP nV, ∑ M : Idx nP nV, ∑ R : Idx nP nV,
        horizMetricInv S x B M * horizChristoffel S x R B R * sigmaDeriv S x M :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [htr]; ring

end CovariantOrbitMetric

end Papers.arxiv_2302_06095

end
