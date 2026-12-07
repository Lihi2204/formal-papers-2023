module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. N. Storchak, "On the geometric
   representation of the path integral reduction Jacobian in the path integral for interacting
   systems: The case of dependent coordinates in the description of reduced motion on the orbit
   space", arXiv:2302.06095 (v2), https://arxiv.org/abs/2302.06095. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06095.Projectors

/-!
# Killing Relations, Horizontal Christoffel Identities, and Log-Determinant Identities

This module establishes the Appendix A block projector contractions and horizontal-metric Killing
relations, the Section 3 horizontal Christoffel contraction identities, the Appendix C
log-determinant (`sigmaDeriv`) identities for unimodular Lie groups, and the exact repaired
partial derivative formula for `horizMetricInv` together with its Section 3.3 contractions from
`arXiv:2302.06095v2`, proved under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2302.06095v2`):
  Section 3 (lines 744, 825–847), Section 3.3 (lines 1256, 1288, 1299, 1332–1393),
  Appendix A (lines 1592–1637), Appendix C (lines 1947–1959).

## Formalization notes

- `main.tex` line 1610 prints `K^R_{\alpha,q}` instead of `K^r_{\alpha,q}` on the final term of
  Killing relation `II` (disproved in `O3Errata.lean`; repaired in `killing_horizMetric_caseII`).
- `main.tex` line 1332 omits the two `∂ N` terms in the uncontracted derivative formula for
  `∂_{\tilde A} h^{\tilde D \tilde E}`; `pderiv_horizMetricInv_exact` proves the exact identity
  with both `∂ N` terms restored, while `pderiv_inr_horizMetricInv_exact` and
  `sum_projN_pderiv_horizMetricInv_mul_sigmaDeriv` show that the omitted terms vanish identically
  in every `Fin nV`-derivative case and in the Section 3.3 contracted sum.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_06095

open scoped ContDiff Manifold Matrix
open Filter Matrix Topology

section KillingAndSigma

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H_G G] [Group G] [LieGroup I_G ∞ G]
  {nP nV nG : ℕ}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### Private algebraic and calculus helpers -/

private theorem sum_comm3 {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (f : ι₁ → ι₂ → ι₃ → ℝ) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private lemma diffAt_of_three (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) {φ : CoordSpace nP nV → ℝ}
    (hφ : ContDiffOn ℝ 3 φ (fullDomain S)) : DifferentiableAt ℝ φ x :=
  differentiableAt_of_contDiffOn (isOpen_fullDomain S) (by norm_num) hφ hx

private lemma diffAt_of_two (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) {φ : CoordSpace nP nV → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (fullDomain S)) : DifferentiableAt ℝ φ x :=
  differentiableAt_of_contDiffOn (isOpen_fullDomain S) (by norm_num) hφ hx

private lemma pderiv_sum_mul {κ : Type*} [Fintype κ] {x : CoordSpace nP nV} (I : Idx nP nV)
    {f g : κ → CoordSpace nP nV → ℝ}
    (hf : ∀ k, DifferentiableAt ℝ (f k) x) (hg : ∀ k, DifferentiableAt ℝ (g k) x) :
    pderiv I (fun y ↦ ∑ k, f k y * g k y) x =
      ∑ k, (pderiv I (f k) x * g k x + f k x * pderiv I (g k) x) := by
  rw [pderiv_sum Finset.univ I (φ := fun k y ↦ f k y * g k y) (fun k _ ↦ (hf k).mul (hg k))]
  exact Finset.sum_congr rfl fun k _ ↦ pderiv_mul I (hf k) (hg k)

private lemma sum_orbitMetricInv_mul_orbitMetric (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (α β : Fin nG) :
    ∑ γ, orbitMetricInv S x α γ * orbitMetric S x γ β = if α = β then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    congrFun (congrFun (orbitMetricInv_mul_orbitMetric S ((mem_fullDomain S x).mp hx)) α) β

private lemma sum_orbitMetric_mul_orbitMetricInv (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (α β : Fin nG) :
    ∑ γ, orbitMetric S x α γ * orbitMetricInv S x γ β = if α = β then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    congrFun (congrFun (orbitMetric_mul_orbitMetricInv S ((mem_fullDomain S x).mp hx)) α) β

private lemma sum_horizMetricInv_mul_horizMetric (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (A C : Idx nP nV) :
    ∑ B, horizMetricInv S x A B * horizMetric S x B C = projN S x A C := by
  simpa [Matrix.mul_apply] using congrFun (congrFun (horizMetricInv_mul_horizMetric S hx) A) C

private lemma sum_horizMetric_mul_horizMetricInv (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (B E : Idx nP nV) :
    ∑ C, horizMetric S x B C * horizMetricInv S x C E = projN S x E B := by
  simpa [Matrix.mul_apply, Matrix.transpose_apply] using
    congrFun (congrFun (horizMetric_mul_horizMetricInv S hx) B) E

private lemma pderiv_killingFull_inl_inl (S : GaugeSlice I_G G nP nV nG) (α : Fin nG)
    (A R : Fin nP) (x : CoordSpace nP nV) :
    pderiv (Sum.inl A) (fun y ↦ killingFull S α y (Sum.inl R)) x =
      pderiv A (fun Q ↦ S.killingP α Q R) (coordP x) := by
  have h : (fun y ↦ killingFull S α y (Sum.inl R)) = fun y ↦ S.killingP α (coordP y) R := by
    ext y; simp
  rw [h]; exact pderiv_comp_coordP_inl A (fun Q ↦ S.killingP α Q R) x

private lemma pderiv_killingFull_inl_inr (S : GaugeSlice I_G G nP nV nG) (α : Fin nG)
    (A : Fin nP) (r : Fin nV) (x : CoordSpace nP nV) :
    pderiv (Sum.inl A) (fun y ↦ killingFull S α y (Sum.inr r)) x = 0 := by
  have h : (fun y ↦ killingFull S α y (Sum.inr r)) = fun y ↦ killingV S α (coordV y) r := by
    ext y; simp
  rw [h]; exact pderiv_comp_coordV_inl A (fun f ↦ killingV S α f r) x

private lemma pderiv_killingFull_inr_inl (S : GaugeSlice I_G G nP nV nG) (α : Fin nG)
    (a : Fin nV) (R : Fin nP) (x : CoordSpace nP nV) :
    pderiv (Sum.inr a) (fun y ↦ killingFull S α y (Sum.inl R)) x = 0 := by
  have h : (fun y ↦ killingFull S α y (Sum.inl R)) = fun y ↦ S.killingP α (coordP y) R := by
    ext y; simp
  rw [h]; exact pderiv_comp_coordP_inr a (fun Q ↦ S.killingP α Q R) x

private lemma pderiv_killingFull_inr_inr (S : GaugeSlice I_G G nP nV nG) (α : Fin nG)
    (a r : Fin nV) (x : CoordSpace nP nV) :
    pderiv (Sum.inr a) (fun y ↦ killingFull S α y (Sum.inr r)) x = S.repGenV α r a := by
  have h : (fun y ↦ killingFull S α y (Sum.inr r)) = fun y ↦ killingV S α (coordV y) r := by
    ext y; simp
  rw [h, pderiv_comp_coordV_inr a (fun f ↦ killingV S α f r) x, pderiv_killingV]

private lemma pderiv_horizMetric_symm (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (A B C : Idx nP nV) :
    pderiv A (fun y ↦ horizMetric S y B C) x = pderiv A (fun y ↦ horizMetric S y C B) x :=
  pderiv_congr_of_eventuallyEq A <| by
    filter_upwards [(isOpen_fullDomain S).mem_nhds hx] with y hy
    exact horizMetric_symm S ((mem_fullDomain S y).mp hy) B C

private lemma pderiv_horizMetric_eq_add_horizChristoffelLower (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (A B C : Idx nP nV) :
    pderiv A (fun y ↦ horizMetric S y B C) x =
      horizChristoffelLower S x B A C + horizChristoffelLower S x C A B := by
  rw [horizChristoffelLower_def, horizChristoffelLower_def, pderiv_horizMetric_symm S hx A C B,
    pderiv_horizMetric_symm S hx B C A, pderiv_horizMetric_symm S hx C B A]; ring

private lemma sum_killingFull_mul_pderiv_horizMetric (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (γ : Fin nG) (A D : Idx nP nV) :
    ∑ R, killingFull S γ x R * pderiv D (fun y ↦ horizMetric S y R A) x =
      -∑ R, pderiv D (fun y ↦ killingFull S γ y R) x * horizMetric S x R A := by
  have h := pderiv_killingFull_mul_horizMetric S hx γ A D
  rw [Finset.sum_add_distrib] at h; linarith

private lemma pderiv_lambdaFull_inr (S : GaugeSlice I_G G nP nV nG) (q : Fin nV) (α : Fin nG)
    (C : Idx nP nV) (x : CoordSpace nP nV) :
    pderiv (Sum.inr q) (fun y ↦ lambdaFull S y α C) x = 0 := by
  cases C with
  | inr c =>
    have h : (fun y ↦ lambdaFull S y α (Sum.inr c)) = fun _ ↦ (0 : ℝ) := by ext y; simp
    rw [h, pderiv_const]
  | inl C' =>
    have hchi : ∀ (y : CoordSpace nP nV) μ A,
        chiGrad S y μ A = chiGrad S (mkCoord (coordP y) 0) μ A := fun y μ A ↦ by
      rw [chiGrad_eq_pderiv_coordP, chiGrad_eq_pderiv_coordP, coordP_mkCoord]
    have hfp : ∀ y : CoordSpace nP nV, fpMatrix S y = fpMatrix S (mkCoord (coordP y) 0) :=
      fun y ↦ by ext μ ν; simp [hchi y]
    have hlam : (fun y ↦ lambdaFull S y α (Sum.inl C')) =
        fun y ↦ (fun Q ↦ lambdaMat S (mkCoord Q 0) α C') (coordP y) := by
      ext y; simp only [lambdaFull_inl, lambdaMat_def, fpMatrixInv_def]
      exact Finset.sum_congr rfl fun μ _ ↦ by rw [hfp y, hchi y μ C']
    rw [hlam]; exact pderiv_comp_coordP_inr q (fun Q ↦ lambdaMat S (mkCoord Q 0) α C') x

private lemma pderiv_projN_inr_eq_zero (S : GaugeSlice I_G G nP nV nG) (M A : Idx nP nV)
    (b : Fin nV) (x : CoordSpace nP nV) :
    pderiv M (fun y ↦ projN S y A (Sum.inr b)) x = 0 := by
  cases A with
  | inl A' =>
    have h : (fun y ↦ projN S y (Sum.inl A') (Sum.inr b)) = fun _ ↦ (0 : ℝ) := by ext y; simp
    rw [h, pderiv_const]
  | inr a =>
    have h : (fun y ↦ projN S y (Sum.inr a) (Sum.inr b)) =
        fun _ ↦ if a = b then (1 : ℝ) else 0 := by ext y; simp
    rw [h, pderiv_const]

private lemma pderiv_projN_apply (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (M A B : Idx nP nV) :
    pderiv M (fun y ↦ projN S y A B) x =
      -∑ α, (pderiv M (fun y ↦ killingFull S α y A) x * lambdaFull S x α B +
        killingFull S α x A * pderiv M (fun y ↦ lambdaFull S y α B) x) := by
  have hfun : (fun y ↦ projN S y A B) = fun y ↦
      (if A = B then (1 : ℝ) else 0) - ∑ α, killingFull S α y A * lambdaFull S y α B := by
    ext y; exact projN_apply S y A B
  have hK : ∀ α, DifferentiableAt ℝ (fun y ↦ killingFull S α y A) x := fun α ↦
    diffAt_of_three S hx (contDiffOn_killingFull_entry S α A)
  have hL : ∀ α, DifferentiableAt ℝ (fun y ↦ lambdaFull S y α B) x := fun α ↦
    diffAt_of_two S hx (contDiffOn_lambdaFull S α B)
  rw [hfun, pderiv_sub M (differentiableAt_const _)
    (DifferentiableAt.fun_sum fun α _ ↦ (hK α).fun_mul (hL α)), pderiv_const, zero_sub,
    pderiv_sum_mul M hK hL]

private lemma sum_horizMetricInv_mul_pderiv_projN (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (A D E : Idx nP nV) :
    ∑ C, horizMetricInv S x C E * pderiv A (fun y ↦ projN S y D C) x =
      -∑ α, killingFull S α x D *
        ∑ C, horizMetricInv S x C E * pderiv A (fun y ↦ lambdaFull S y α C) x := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  simp_rw [pderiv_projN_apply S hx A D, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, mul_add,
    Finset.sum_add_distrib]
  congr 1
  have h1 : ∑ C, ∑ α, horizMetricInv S x C E *
      (pderiv A (fun y ↦ killingFull S α y D) x * lambdaFull S x α C) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun α _ ↦ ?_
    have h0 := horizMetricInv_mul_lambdaFull_eq_zero S hx E α
    have heq : (∑ C, horizMetricInv S x C E *
          (pderiv A (fun y ↦ killingFull S α y D) x * lambdaFull S x α C)) =
        pderiv A (fun y ↦ killingFull S α y D) x *
          ∑ C, horizMetricInv S x E C * lambdaFull S x α C := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun C _ ↦ ?_
      rw [horizMetricInv_symm S hxP C E]; ring
    rw [heq, h0, mul_zero]
  rw [h1, zero_add, Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun C _ ↦ by ring

private def killingCovec (S : GaugeSlice I_G G nP nV nG) (μ : Fin nG) (I : Idx nP nV)
    (y : CoordSpace nP nV) : ℝ := ∑ E, metricFull S y I E * killingFull S μ y E

private lemma diffAt_killingCovec (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (μ : Fin nG) (I : Idx nP nV) :
    DifferentiableAt ℝ (killingCovec S μ I) x :=
  DifferentiableAt.fun_sum fun E _ ↦
    (diffAt_of_three S hx (contDiffOn_metricFull_entry S I E)).mul
      (diffAt_of_three S hx (contDiffOn_killingFull_entry S μ E))

/-! ### 1. Appendix A projector contractions with `horizMetricInv` and `killingP` -/

/-- $\mathcal P$-block projector contraction $\sum_A h^{\tilde X A} N^E_A = h^{\tilde X E}$. -/
theorem sum_horizMetricInv_inl_mul_projN_inl (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (X : Idx nP nV) (E : Fin nP) :
    ∑ A : Fin nP, horizMetricInv S x X (Sum.inl A) * projN S x (Sum.inl E) (Sum.inl A) =
      horizMetricInv S x X (Sum.inl E) := by
  have h := sum_horizMetricInv_mul_projN S hx X (Sum.inl E)
  rw [Fintype.sum_sum_type] at h; simpa using h

/-- Mixed projector annihilation $\sum_A h^{\tilde X A} N^q_A = 0$
(`main.tex` lines 1256, 1288, 1299). -/
theorem sum_horizMetricInv_inl_mul_projN_inr (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (X : Idx nP nV) (q : Fin nV) :
    ∑ A : Fin nP, horizMetricInv S x X (Sum.inl A) * projN S x (Sum.inr q) (Sum.inl A) = 0 := by
  have h := sum_horizMetricInv_mul_projN S hx X (Sum.inr q)
  rw [Fintype.sum_sum_type] at h
  simp only [projN_inr_inr, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte] at h
  linarith

/-- Left $\mathcal P$-block projector contraction
$\sum_A N^E_A h^{A \tilde Y} = h^{E \tilde Y}$. -/
theorem sum_projN_inl_mul_horizMetricInv_inl (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (E : Fin nP) (Y : Idx nP nV) :
    ∑ A : Fin nP, projN S x (Sum.inl E) (Sum.inl A) * horizMetricInv S x (Sum.inl A) Y =
      horizMetricInv S x (Sum.inl E) Y := by
  have h := sum_projN_mul_horizMetricInv S hx (Sum.inl E) Y
  rw [Fintype.sum_sum_type] at h; simpa using h

/-- Left mixed projector annihilation $\sum_A N^q_A h^{A \tilde Y} = 0$ (`main.tex` line 1288). -/
theorem sum_projN_inr_mul_horizMetricInv_inl (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (q : Fin nV) (Y : Idx nP nV) :
    ∑ A : Fin nP, projN S x (Sum.inr q) (Sum.inl A) * horizMetricInv S x (Sum.inl A) Y = 0 := by
  have h := sum_projN_mul_horizMetricInv S hx (Sum.inr q) Y
  rw [Fintype.sum_sum_type] at h
  simp only [projN_inr_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte] at h
  linarith

/-- $\mathcal P$-block Killing annihilation $\sum_A N^E_A K^A_\alpha = 0$. -/
theorem sum_projN_inl_mul_killingP_eq_zero (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (E : Fin nP) (α : Fin nG) :
    ∑ A : Fin nP, projN S x (Sum.inl E) (Sum.inl A) * S.killingP α (coordP x) A = 0 := by
  have h := projN_mul_killingFull S hx (Sum.inl E) α
  rw [Fintype.sum_sum_type] at h; simpa using h

/-- $\mathcal P$-block annihilation $\sum_A h^{\tilde B A} \Lambda^\alpha_A = 0$. -/
theorem sum_horizMetricInv_inl_mul_lambdaMat_eq_zero (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (B : Idx nP nV) (α : Fin nG) :
    ∑ A : Fin nP, horizMetricInv S x B (Sum.inl A) * lambdaMat S x α A = 0 := by
  have h := horizMetricInv_mul_lambdaFull_eq_zero S hx B α
  rw [Fintype.sum_sum_type] at h; simpa using h

/-! ### 2. Full metric Killing relation, Killing bracket, and Appendix A Killing relations -/

/-- Full-index Killing equation for the product metric $G_{\tilde A \tilde B}$ on
$\mathcal P \times \mathcal V$. -/
theorem pderiv_metricFull_killingFull_eq_zero (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (α : Fin nG) (A B : Idx nP nV) :
    (∑ D, killingFull S α x D * pderiv D (fun y ↦ metricFull S y A B) x) +
      (∑ R, metricFull S x R B * pderiv A (fun y ↦ killingFull S α y R) x) +
      (∑ R, metricFull S x A R * pderiv B (fun y ↦ killingFull S α y R) x) = 0 := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  cases A with
  | inl A' =>
    cases B with
    | inl B' =>
      have hG : (fun y ↦ metricFull S y (Sum.inl A') (Sum.inl B')) =
          fun y ↦ S.metricP (coordP y) A' B' := by ext y; simp
      rw [hG, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp_rw [pderiv_killingFull_inl_inl]
      have hD : ∀ D : Fin nP, pderiv (Sum.inl D) (fun y ↦ S.metricP (coordP y) A' B') x =
          pderiv D (fun Q ↦ S.metricP Q A' B') (coordP x) :=
        fun D ↦ pderiv_comp_coordP_inl D (fun Q ↦ S.metricP Q A' B') x
      have hd : ∀ d : Fin nV, pderiv (Sum.inr d) (fun y ↦ S.metricP (coordP y) A' B') x = 0 :=
        fun d ↦ pderiv_comp_coordP_inr d (fun Q ↦ S.metricP Q A' B') x
      simp only [hD, hd, mul_zero, Finset.sum_const_zero, add_zero, metricFull_inl_inl,
        metricFull_inr_inl, metricFull_inl_inr, zero_mul, killingFull_inl]
      exact S.killing_metricP (coordP x) hxP α A' B'
    | inr b =>
      have hG : (fun y ↦ metricFull S y (Sum.inl A') (Sum.inr b)) = fun _ ↦ (0 : ℝ) := by
        ext y; simp
      rw [hG, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp_rw [pderiv_killingFull_inl_inr, pderiv_killingFull_inr_inl]; simp
  | inr a =>
    cases B with
    | inl B' =>
      have hG : (fun y ↦ metricFull S y (Sum.inr a) (Sum.inl B')) = fun _ ↦ (0 : ℝ) := by
        ext y; simp
      rw [hG, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp_rw [pderiv_killingFull_inl_inr, pderiv_killingFull_inr_inl]; simp
    | inr b =>
      have hG : (fun y ↦ metricFull S y (Sum.inr a) (Sum.inr b)) = fun _ ↦ S.metricV a b := by
        ext y; simp
      rw [hG, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp_rw [pderiv_killingFull_inr_inr]
      simp only [pderiv_const, mul_zero, Finset.sum_const_zero, zero_add, metricFull_inl_inr,
        metricFull_inr_inl, metricFull_inr_inr, zero_mul]
      exact killing_metricV_apply S α a b

/-- Full-index Lie bracket of the fundamental Killing vector fields:
$[K_\mu, K_\nu]^{\tilde A} = \sum_\sigma c^\sigma_{\mu\nu} K^{\tilde A}_\sigma$. -/
theorem killingFull_bracket (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (μ ν : Fin nG) (A : Idx nP nV) :
    ∑ D, (killingFull S μ x D * pderiv D (fun y ↦ killingFull S ν y A) x -
      killingFull S ν x D * pderiv D (fun y ↦ killingFull S μ y A) x) =
      ∑ σ, structConst S.basis σ μ ν * killingFull S σ x A := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  cases A with
  | inl A' =>
    rw [Fintype.sum_sum_type]
    simp_rw [pderiv_killingFull_inl_inl, pderiv_killingFull_inr_inl]
    simpa only [killingFull_inl, mul_zero, sub_self, Finset.sum_const_zero, add_zero] using
      S.killingP_bracket (coordP x) hxP μ ν A'
  | inr a =>
    rw [Fintype.sum_sum_type]
    simp_rw [pderiv_killingFull_inl_inr, pderiv_killingFull_inr_inr]
    simp only [killingFull_inr, mul_zero, sub_self, Finset.sum_const_zero, zero_add]
    have hbr := congrFun (congrFun (S.repGenV_bracket μ ν) a)
    calc ∑ d, (killingV S μ (coordV x) d * S.repGenV ν a d -
            killingV S ν (coordV x) d * S.repGenV μ a d)
        = ∑ b, (S.repGenV ν * S.repGenV μ - S.repGenV μ * S.repGenV ν) a b * coordV x b := by
          simp_rw [killingV_apply, Finset.sum_mul, Finset.sum_sub_distrib]
          conv_lhs => arg 1; rw [Finset.sum_comm]
          conv_lhs => arg 2; rw [Finset.sum_comm]
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [Matrix.sub_apply, Matrix.mul_apply, sub_mul, Finset.sum_mul]
          congr 1 <;> exact Finset.sum_congr rfl fun d _ ↦ by ring
      _ = ∑ b, (∑ σ, structConst S.basis σ μ ν • S.repGenV σ) a b * coordV x b :=
          Finset.sum_congr rfl fun b _ ↦ by rw [hbr b]
      _ = ∑ σ, structConst S.basis σ μ ν * killingV S σ (coordV x) a := by
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
            killingV_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma lieDeriv_killingCovec (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (α μ : Fin nG) (A : Idx nP nV) :
    (∑ D, killingFull S α x D * pderiv D (killingCovec S μ A) x) +
      (∑ R, killingCovec S μ R x * pderiv A (fun y ↦ killingFull S α y R) x) =
      ∑ σ, structConst S.basis σ α μ * killingCovec S σ A x := by
  have hp : ∀ D, pderiv D (killingCovec S μ A) x =
      ∑ E, (pderiv D (fun y ↦ metricFull S y A E) x * killingFull S μ x E +
        metricFull S x A E * pderiv D (fun y ↦ killingFull S μ y E) x) := fun D ↦
    pderiv_sum_mul D (fun E ↦ diffAt_of_three S hx (contDiffOn_metricFull_entry S A E))
      (fun E ↦ diffAt_of_three S hx (contDiffOn_killingFull_entry S μ E))
  simp_rw [hp, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ D, ∑ E, killingFull S α x D *
      (pderiv D (fun y ↦ metricFull S y A E) x * killingFull S μ x E)) +
      (∑ R, killingCovec S μ R x * pderiv A (fun y ↦ killingFull S α y R) x) =
      -∑ E, ∑ R, metricFull S x A R * pderiv E (fun y ↦ killingFull S α y R) x *
        killingFull S μ x E := by
    rw [Finset.sum_comm]
    have hR : ∑ R, killingCovec S μ R x * pderiv A (fun y ↦ killingFull S α y R) x =
        ∑ E, (∑ R, metricFull S x R E * pderiv A (fun y ↦ killingFull S α y R) x) *
          killingFull S μ x E := by
      simp_rw [killingCovec, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun E _ ↦ Finset.sum_congr rfl fun R _ ↦ by ring
    rw [hR, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    have hD : ∑ D, killingFull S α x D *
        (pderiv D (fun y ↦ metricFull S y A E) x * killingFull S μ x E) =
        (∑ D, killingFull S α x D * pderiv D (fun y ↦ metricFull S y A E) x) *
          killingFull S μ x E := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun D _ ↦ by ring
    rw [hD, ← Finset.sum_mul]
    linear_combination killingFull S μ x E * pderiv_metricFull_killingFull_eq_zero S hx α A E
  have h2 : (∑ D, ∑ E, killingFull S α x D *
      (metricFull S x A E * pderiv D (fun y ↦ killingFull S μ y E) x)) -
      (∑ E, ∑ R, metricFull S x A R * pderiv E (fun y ↦ killingFull S α y R) x *
        killingFull S μ x E) =
      ∑ σ, structConst S.basis σ α μ * killingCovec S σ A x := by
    conv_lhs => arg 1; rw [Finset.sum_comm]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    have hstep : ∀ R, (∑ D, killingFull S α x D *
          (metricFull S x A R * pderiv D (fun y ↦ killingFull S μ y R) x)) -
        (∑ D, metricFull S x A R * pderiv D (fun y ↦ killingFull S α y R) x *
          killingFull S μ x D) =
        ∑ σ, metricFull S x A R * (structConst S.basis σ α μ * killingFull S σ x R) := fun R ↦ by
      rw [← Finset.mul_sum, ← killingFull_bracket S hx α μ R, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun D _ ↦ by ring
    simp_rw [hstep]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [killingCovec, Finset.mul_sum]; exact Finset.sum_congr rfl fun R _ ↦ by ring
  linarith

/-- Appendix C identity (`main.tex` line 1947):
$\sum_{\tilde A} K^{\tilde A}_\alpha \partial_{\tilde A} d_{\mu\nu} =
\sum_\sigma (d_{\nu\sigma} c^\sigma_{\alpha\mu} + d_{\mu\sigma} c^\sigma_{\alpha\nu})$. -/
theorem pderiv_orbitMetric_killingFull_contract (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (α μ ν : Fin nG) :
    ∑ A, killingFull S α x A * pderiv A (fun y ↦ orbitMetric S y μ ν) x =
      ∑ σ, (orbitMetric S x ν σ * structConst S.basis σ α μ +
        orbitMetric S x μ σ * structConst S.basis σ α ν) := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hd_cov : ∀ γ δ y, orbitMetric S y γ δ = ∑ B, killingFull S γ y B * killingCovec S δ B y :=
    fun γ δ y ↦ by
      rw [orbitMetric_eq_sum_killingFull]
      exact Finset.sum_congr rfl fun B _ ↦ by
        rw [killingCovec, Finset.mul_sum]; exact Finset.sum_congr rfl fun C _ ↦ by ring
  have hp : ∀ A, pderiv A (fun y ↦ orbitMetric S y μ ν) x =
      ∑ B, (pderiv A (fun y ↦ killingFull S μ y B) x * killingCovec S ν B x +
        killingFull S μ x B * pderiv A (killingCovec S ν B) x) := fun A ↦ by
    have hfun : (fun y ↦ orbitMetric S y μ ν) =
        fun y ↦ ∑ B, killingFull S μ y B * killingCovec S ν B y := by ext y; exact hd_cov μ ν y
    rw [hfun]
    exact pderiv_sum_mul A (fun B ↦ diffAt_of_three S hx (contDiffOn_killingFull_entry S μ B))
      (fun B ↦ diffAt_killingCovec S hx ν B)
  simp_rw [hp, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  have hL2 : ∑ A, ∑ B, killingFull S α x A *
      (killingFull S μ x B * pderiv A (killingCovec S ν B) x) =
      (∑ σ, orbitMetric S x μ σ * structConst S.basis σ α ν) -
      ∑ B, ∑ R, killingFull S μ x B * killingCovec S ν R x *
        pderiv B (fun y ↦ killingFull S α y R) x := by
    rw [Finset.sum_comm]
    have hstep : ∀ B, ∑ A, killingFull S α x A *
        (killingFull S μ x B * pderiv A (killingCovec S ν B) x) =
        (∑ σ, killingFull S μ x B * (structConst S.basis σ α ν * killingCovec S σ B x)) -
        ∑ R, killingFull S μ x B * killingCovec S ν R x *
          pderiv B (fun y ↦ killingFull S α y R) x := fun B ↦ by
      have hA : (∑ A, killingFull S α x A *
            (killingFull S μ x B * pderiv A (killingCovec S ν B) x)) =
          killingFull S μ x B * ∑ A, killingFull S α x A * pderiv A (killingCovec S ν B) x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun A _ ↦ by ring
      have hR : (∑ R, killingFull S μ x B * killingCovec S ν R x *
            pderiv B (fun y ↦ killingFull S α y R) x) =
          killingFull S μ x B *
            ∑ R, killingCovec S ν R x * pderiv B (fun y ↦ killingFull S α y R) x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun R _ ↦ by ring
      rw [hA, hR, ← Finset.mul_sum]
      linear_combination killingFull S μ x B * lieDeriv_killingCovec S hx α ν B
    simp_rw [hstep, Finset.sum_sub_distrib]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hd_cov μ σ x, Finset.sum_mul]; exact Finset.sum_congr rfl fun B _ ↦ by ring
  have hL1 : (∑ A, ∑ B, killingFull S α x A *
        (pderiv A (fun y ↦ killingFull S μ y B) x * killingCovec S ν B x)) -
      (∑ B, ∑ R, killingFull S μ x B * killingCovec S ν R x *
        pderiv B (fun y ↦ killingFull S α y R) x) =
      ∑ σ, orbitMetric S x ν σ * structConst S.basis σ α μ := by
    conv_lhs => arg 1; rw [Finset.sum_comm]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    have hstep : ∀ R, (∑ D, killingFull S α x D *
          (pderiv D (fun y ↦ killingFull S μ y R) x * killingCovec S ν R x)) -
        (∑ D, killingFull S μ x D * killingCovec S ν R x *
          pderiv D (fun y ↦ killingFull S α y R) x) =
        ∑ σ, structConst S.basis σ α μ * killingFull S σ x R * killingCovec S ν R x := fun R ↦ by
      rw [← Finset.sum_mul, ← killingFull_bracket S hx α μ R, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun D _ ↦ by ring
    simp_rw [hstep]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [orbitMetric_symm S hxP ν σ, hd_cov σ ν x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun R _ ↦ by ring
  linarith

/-- Inverse orbit-metric contraction along Killing fields:
$\sum_{\tilde A} K^{\tilde A}_\alpha \partial_{\tilde A} d^{\mu\nu} =
-\sum_\sigma (d^{\sigma\nu} c^\mu_{\alpha\sigma} + d^{\mu\sigma} c^\nu_{\alpha\sigma})$. -/
theorem pderiv_orbitMetricInv_killingFull_contract (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (α μ ν : Fin nG) :
    ∑ A, killingFull S α x A * pderiv A (fun y ↦ orbitMetricInv S y μ ν) x =
      -∑ σ, (orbitMetricInv S x σ ν * structConst S.basis μ α σ +
        orbitMetricInv S x μ σ * structConst S.basis ν α σ) := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hpderiv : ∀ A, pderiv A (fun y ↦ orbitMetricInv S y μ ν) x =
      -∑ β, ∑ γ, orbitMetricInv S x μ β * pderiv A (fun y ↦ orbitMetric S y β γ) x *
        orbitMetricInv S x γ ν := fun A ↦ by
    have hfun : (fun y ↦ orbitMetricInv S y μ ν) = fun y ↦ (orbitMetric S y)⁻¹ μ ν := by
      ext y; rw [orbitMetricInv_def]
    rw [hfun, pderiv_matrix_inv
      (fun i j ↦ diffAt_of_three S hx (contDiffOn_orbitMetric_entry S i j))
      (isUnit_orbitMetric S hxP) A μ ν]
    simp only [orbitMetricInv_def]
  simp_rw [hpderiv, mul_neg, Finset.sum_neg_distrib]; congr 1
  have hre : ∑ A, killingFull S α x A *
      ∑ β, ∑ γ, orbitMetricInv S x μ β * pderiv A (fun y ↦ orbitMetric S y β γ) x *
        orbitMetricInv S x γ ν =
      ∑ β, ∑ γ, orbitMetricInv S x μ β *
        (∑ A, killingFull S α x A * pderiv A (fun y ↦ orbitMetric S y β γ) x) *
        orbitMetricInv S x γ ν := by
    simp_rw [Finset.mul_sum]; rw [← sum_comm3]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun A _ ↦ by ring
  rw [hre]; simp_rw [pderiv_orbitMetric_killingFull_contract S hx, Finset.mul_sum, Finset.sum_mul,
    mul_add, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ β, ∑ γ, ∑ σ, orbitMetricInv S x μ β *
      (orbitMetric S x γ σ * structConst S.basis σ α β) * orbitMetricInv S x γ ν =
      ∑ β, orbitMetricInv S x μ β * structConst S.basis ν α β := by
    refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [Finset.sum_comm]
    have hstep : ∀ σ, (∑ γ, orbitMetricInv S x μ β *
          (orbitMetric S x γ σ * structConst S.basis σ α β) * orbitMetricInv S x γ ν) =
        (∑ γ, orbitMetric S x σ γ * orbitMetricInv S x γ ν) *
          (orbitMetricInv S x μ β * structConst S.basis σ α β) := fun σ ↦ by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [orbitMetric_symm S hxP γ σ]; ring
    simp_rw [hstep, sum_orbitMetric_mul_orbitMetricInv S hx]; simp
  have h2 : ∑ β, ∑ γ, ∑ σ, orbitMetricInv S x μ β *
      (orbitMetric S x β σ * structConst S.basis σ α γ) * orbitMetricInv S x γ ν =
      ∑ γ, orbitMetricInv S x γ ν * structConst S.basis μ α γ := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ ↦ ?_; rw [Finset.sum_comm]
    have hstep : ∀ σ, (∑ β, orbitMetricInv S x μ β *
          (orbitMetric S x β σ * structConst S.basis σ α γ) * orbitMetricInv S x γ ν) =
        (∑ β, orbitMetricInv S x μ β * orbitMetric S x β σ) *
          (orbitMetricInv S x γ ν * structConst S.basis σ α γ) := fun σ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun β _ ↦ by ring
    simp_rw [hstep, sum_orbitMetricInv_mul_orbitMetric S hx]; simp
  rw [h1, h2, add_comm]

/-- Appendix A Killing relation for the horizontal metric (`main.tex` line 1592):
$\tilde G^{\mathrm H}_{\tilde A \tilde B,\tilde D} K^{\tilde D}_\alpha +
\tilde G^{\mathrm H}_{\tilde R \tilde B} K^{\tilde R}_{\alpha,\tilde A} +
\tilde G^{\mathrm H}_{\tilde A \tilde R} K^{\tilde R}_{\alpha,\tilde B} = 0$. -/
theorem killing_horizMetric (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (α : Fin nG) (A B : Idx nP nV) :
    (∑ D, pderiv D (fun y ↦ horizMetric S y A B) x * killingFull S α x D) +
      (∑ R, horizMetric S x R B * pderiv A (fun y ↦ killingFull S α y R) x) +
      (∑ R, horizMetric S x A R * pderiv B (fun y ↦ killingFull S α y R) x) = 0 := by
  have hv := fun μ I ↦ diffAt_killingCovec S hx μ I
  have hd := fun μ ν ↦ diffAt_of_three S hx (contDiffOn_orbitMetricInv_entry S μ ν)
  let v := fun μ I ↦ killingCovec S μ I x
  let dI := fun μ ν ↦ orbitMetricInv S x μ ν
  let c := fun σ μ ν ↦ structConst S.basis σ μ ν
  let dv := fun D μ I ↦ pderiv D (killingCovec S μ I) x
  let ddI := fun D μ ν ↦ pderiv D (fun y ↦ orbitMetricInv S y μ ν) x
  let K := fun D ↦ killingFull S α x D
  let dK := fun I R ↦ pderiv I (fun y ↦ killingFull S α y R) x
  have hH_at : ∀ {y}, y ∈ fullDomain S → ∀ I J, horizMetric S y I J = metricFull S y I J -
      ∑ μ, ∑ ν, killingCovec S μ I y * orbitMetricInv S y μ ν * killingCovec S ν J y := by
    intro y hy I J; rw [horizMetric_apply]; congr 1
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    simp only [killingCovec, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ ↦ Finset.sum_congr rfl fun R _ ↦ ?_
    rw [metricFull_symm S ((mem_fullDomain S y).mp hy) J D]; ring
  have hpH : ∀ D, pderiv D (fun y ↦ horizMetric S y A B) x =
      pderiv D (fun y ↦ metricFull S y A B) x -
        ∑ μ, ∑ ν, (dv D μ A * dI μ ν * v ν B + v μ A * ddI D μ ν * v ν B +
          v μ A * dI μ ν * dv D ν B) := fun D ↦ by
    have hev : (fun y ↦ horizMetric S y A B) =ᶠ[𝓝 x] fun y ↦ metricFull S y A B -
        ∑ μ, ∑ ν, killingCovec S μ A y * orbitMetricInv S y μ ν * killingCovec S ν B y := by
      filter_upwards [(isOpen_fullDomain S).mem_nhds hx] with y hy; exact hH_at hy A B
    have hterm : ∀ μ ν, DifferentiableAt ℝ (fun y ↦
        killingCovec S μ A y * orbitMetricInv S y μ ν * killingCovec S ν B y) x :=
      fun μ ν ↦ ((hv μ A).fun_mul (hd μ ν)).fun_mul (hv ν B)
    rw [pderiv_congr_of_eventuallyEq D hev,
      pderiv_sub D (diffAt_of_three S hx (contDiffOn_metricFull_entry S A B))
        (DifferentiableAt.fun_sum fun μ _ ↦ DifferentiableAt.fun_sum fun ν _ ↦ hterm μ ν)]
    congr 1
    rw [pderiv_sum Finset.univ D (φ := fun μ y ↦ ∑ ν,
        killingCovec S μ A y * orbitMetricInv S y μ ν * killingCovec S ν B y)
      (fun μ _ ↦ DifferentiableAt.fun_sum fun ν _ ↦ hterm μ ν)]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [pderiv_sum Finset.univ D (φ := fun ν y ↦
        killingCovec S μ A y * orbitMetricInv S y μ ν * killingCovec S ν B y)
      (fun ν _ ↦ hterm μ ν)]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [pderiv_mul D ((hv μ A).fun_mul (hd μ ν)) (hv ν B), pderiv_mul D (hv μ A) (hd μ ν)]; ring
  have hsub_zero : ∑ μ, ∑ ν,
      (((∑ D, K D * dv D μ A) + (∑ R, v μ R * dK A R)) * dI μ ν * v ν B +
        v μ A * (∑ D, K D * ddI D μ ν) * v ν B +
        v μ A * dI μ ν * ((∑ D, K D * dv D ν B) + (∑ R, v ν R * dK B R))) = 0 := by
    have hlie : ∀ γ I, (∑ D, K D * dv D γ I) + (∑ R, v γ R * dK I R) = ∑ σ, c σ α γ * v σ I :=
      fun γ I ↦ lieDeriv_killingCovec S hx α γ I
    have hddI : ∀ μ ν, ∑ D, K D * ddI D μ ν = -∑ σ, (dI σ ν * c μ α σ + dI μ σ * c ν α σ) :=
      fun μ ν ↦ pderiv_orbitMetricInv_killingFull_contract S hx α μ ν
    simp_rw [hlie, hddI]
    have hsplit : ∀ μ ν,
        ((∑ σ, c σ α μ * v σ A) * dI μ ν * v ν B +
          v μ A * (-∑ σ, (dI σ ν * c μ α σ + dI μ σ * c ν α σ)) * v ν B +
          v μ A * dI μ ν * (∑ σ, c σ α ν * v σ B)) =
        (∑ σ, c σ α μ * v σ A * dI μ ν * v ν B) - (∑ σ, v μ A * dI σ ν * c μ α σ * v ν B) +
        ((∑ σ, v μ A * dI μ ν * c σ α ν * v σ B) -
          (∑ σ, v μ A * dI μ σ * c ν α σ * v ν B)) := fun μ ν ↦ by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_neg, neg_mul, mul_add, add_mul,
        Finset.sum_add_distrib, mul_assoc]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hc1 : (∑ μ, ∑ ν, ∑ σ, c σ α μ * v σ A * dI μ ν * v ν B) =
        ∑ μ, ∑ ν, ∑ σ, v μ A * dI σ ν * c μ α σ * v ν B := by
      rw [sum_comm3]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring
    have hc2 : (∑ μ, ∑ ν, ∑ σ, v μ A * dI μ ν * c σ α ν * v σ B) =
        ∑ μ, ∑ ν, ∑ σ, v μ A * dI μ σ * c ν α σ * v ν B :=
      Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm.trans <|
        Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring
    rw [hc1, hc2]; ring
  have hG0 := pderiv_metricFull_killingFull_eq_zero S hx α A B
  simp_rw [hpH, hH_at hx _ B, hH_at hx A _, sub_mul, Finset.sum_sub_distrib]
  have hcommG : (∑ D, pderiv D (fun y ↦ metricFull S y A B) x * K D) =
      ∑ D, K D * pderiv D (fun y ↦ metricFull S y A B) x :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hre : (∑ D, (∑ μ, ∑ ν, (dv D μ A * dI μ ν * v ν B + v μ A * ddI D μ ν * v ν B +
          v μ A * dI μ ν * dv D ν B)) * K D) +
      (∑ R, (∑ μ, ∑ ν, v μ R * dI μ ν * v ν B) * dK A R) +
      (∑ R, (∑ μ, ∑ ν, v μ A * dI μ ν * v ν R) * dK B R) = 0 := by
    rw [← hsub_zero]; simp_rw [Finset.sum_mul]
    conv_lhs => arg 1; arg 1; rw [← sum_comm3]
    conv_lhs => arg 1; arg 2; rw [← sum_comm3]
    conv_lhs => arg 2; rw [← sum_comm3]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Appendix A Killing relation `I` (`main.tex` line 1600): $\tilde A = A, \tilde B = B$. -/
theorem killing_horizMetric_caseI (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (α : Fin nG) (A B : Fin nP) :
    (∑ D : Fin nP, pderiv (Sum.inl D) (fun y ↦ horizMetric S y (Sum.inl A) (Sum.inl B)) x *
        killingFull S α x (Sum.inl D)) +
      (∑ p : Fin nV, pderiv (Sum.inr p) (fun y ↦ horizMetric S y (Sum.inl A) (Sum.inl B)) x *
        killingFull S α x (Sum.inr p)) +
      (∑ R : Fin nP, horizMetric S x (Sum.inl R) (Sum.inl B) *
        pderiv (Sum.inl A) (fun y ↦ killingFull S α y (Sum.inl R)) x) +
      (∑ R : Fin nP, horizMetric S x (Sum.inl A) (Sum.inl R) *
        pderiv (Sum.inl B) (fun y ↦ killingFull S α y (Sum.inl R)) x) = 0 := by
  have h := killing_horizMetric S hx α (Sum.inl A) (Sum.inl B)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  simp only [pderiv_killingFull_inl_inr, mul_zero, Finset.sum_const_zero, add_zero] at h; linarith

/-- Appendix A Killing relation `II` (`main.tex` line 1610, with `Fin nV` index `r` on the final
term): $\tilde A = p, \tilde B = q$. -/
theorem killing_horizMetric_caseII (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (α : Fin nG) (p q : Fin nV) :
    (∑ D : Fin nP, pderiv (Sum.inl D) (fun y ↦ horizMetric S y (Sum.inr p) (Sum.inr q)) x *
        killingFull S α x (Sum.inl D)) +
      (∑ r : Fin nV, pderiv (Sum.inr r) (fun y ↦ horizMetric S y (Sum.inr p) (Sum.inr q)) x *
        killingFull S α x (Sum.inr r)) +
      (∑ r : Fin nV, horizMetric S x (Sum.inr r) (Sum.inr q) *
        pderiv (Sum.inr p) (fun y ↦ killingFull S α y (Sum.inr r)) x) +
      (∑ r : Fin nV, horizMetric S x (Sum.inr p) (Sum.inr r) *
        pderiv (Sum.inr q) (fun y ↦ killingFull S α y (Sum.inr r)) x) = 0 := by
  have h := killing_horizMetric S hx α (Sum.inr p) (Sum.inr q)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  simp only [pderiv_killingFull_inr_inl, mul_zero, Finset.sum_const_zero, zero_add] at h; linarith

/-- Appendix A Killing relation `III` (`main.tex` line 1622): $\tilde A = p, \tilde B = B$. -/
theorem killing_horizMetric_caseIII (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (α : Fin nG) (p : Fin nV) (B : Fin nP) :
    (∑ D : Fin nP, pderiv (Sum.inl D) (fun y ↦ horizMetric S y (Sum.inr p) (Sum.inl B)) x *
        killingFull S α x (Sum.inl D)) +
      (∑ r : Fin nV, pderiv (Sum.inr r) (fun y ↦ horizMetric S y (Sum.inr p) (Sum.inl B)) x *
        killingFull S α x (Sum.inr r)) +
      (∑ r : Fin nV, horizMetric S x (Sum.inr r) (Sum.inl B) *
        pderiv (Sum.inr p) (fun y ↦ killingFull S α y (Sum.inr r)) x) +
      (∑ R : Fin nP, horizMetric S x (Sum.inr p) (Sum.inl R) *
        pderiv (Sum.inl B) (fun y ↦ killingFull S α y (Sum.inl R)) x) = 0 := by
  have h := killing_horizMetric S hx α (Sum.inr p) (Sum.inl B)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  simp only [pderiv_killingFull_inr_inl, pderiv_killingFull_inl_inr, mul_zero,
    Finset.sum_const_zero, zero_add, add_zero] at h; linarith

/-- Appendix A Killing relation `IV` (`main.tex` line 1634): $\tilde A = B, \tilde B = p$. -/
theorem killing_horizMetric_caseIV (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (α : Fin nG) (B : Fin nP) (p : Fin nV) :
    (∑ D : Fin nP, pderiv (Sum.inl D) (fun y ↦ horizMetric S y (Sum.inl B) (Sum.inr p)) x *
        killingFull S α x (Sum.inl D)) +
      (∑ r : Fin nV, pderiv (Sum.inr r) (fun y ↦ horizMetric S y (Sum.inl B) (Sum.inr p)) x *
        killingFull S α x (Sum.inr r)) +
      (∑ R : Fin nP, horizMetric S x (Sum.inl R) (Sum.inr p) *
        pderiv (Sum.inl B) (fun y ↦ killingFull S α y (Sum.inl R)) x) +
      (∑ r : Fin nV, horizMetric S x (Sum.inl B) (Sum.inr r) *
        pderiv (Sum.inr p) (fun y ↦ killingFull S α y (Sum.inr r)) x) = 0 := by
  have h := killing_horizMetric S hx α (Sum.inl B) (Sum.inr p)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  simp only [pderiv_killingFull_inr_inl, pderiv_killingFull_inl_inr, mul_zero,
    Finset.sum_const_zero, zero_add, add_zero] at h; linarith

/-! ### 3. Horizontal Christoffel identities (`main.tex` lines 744, 825–847) -/

/-- Vertical annihilation of the first-kind horizontal Christoffel symbols (`main.tex` line 744
generalized): $\sum_{\tilde T} K^{\tilde T}_\gamma {}^{\mathrm H}\tilde\Gamma_{\tilde A \tilde B
\tilde T} = 0$. -/
theorem sum_killingFull_mul_horizChristoffelLower_eq_zero (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (γ : Fin nG) (A B : Idx nP nV) :
    ∑ T, killingFull S γ x T * horizChristoffelLower S x A B T = 0 := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hexp : ∑ T, killingFull S γ x T * horizChristoffelLower S x A B T = (1 / 2 : ℝ) *
      ((∑ T, killingFull S γ x T * pderiv A (fun y ↦ horizMetric S y T B) x) +
        (∑ T, killingFull S γ x T * pderiv B (fun y ↦ horizMetric S y T A) x) -
        (∑ T, pderiv T (fun y ↦ horizMetric S y A B) x * killingFull S γ x T)) := by
    rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [horizChristoffelLower_def, pderiv_horizMetric_symm S hx A B T,
      pderiv_horizMetric_symm S hx B A T]; ring
  rw [hexp, sum_killingFull_mul_pderiv_horizMetric S hx γ B A,
    sum_killingFull_mul_pderiv_horizMetric S hx γ A B]
  have h4 : (∑ T, pderiv A (fun y ↦ killingFull S γ y T) x * horizMetric S x T B) =
      ∑ T, horizMetric S x T B * pderiv A (fun y ↦ killingFull S γ y T) x :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h5 : (∑ T, pderiv B (fun y ↦ killingFull S γ y T) x * horizMetric S x T A) =
      ∑ T, horizMetric S x A T * pderiv B (fun y ↦ killingFull S γ y T) x :=
    Finset.sum_congr rfl fun T _ ↦ by rw [horizMetric_symm S hxP T A, mul_comm]
  rw [h4, h5]; linarith [killing_horizMetric S hx γ A B]

/-- Lowering the upper index of the horizontal Christoffel symbol (`main.tex` line 825):
$\sum_{\tilde R} \tilde G^{\mathrm H}_{\tilde R \tilde C}
{}^{\mathrm H}\Gamma^{\tilde R}_{\tilde I \tilde J} =
{}^{\mathrm H}\tilde\Gamma_{\tilde I \tilde J \tilde C}$. -/
theorem sum_horizMetric_mul_horizChristoffel (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (C I J : Idx nP nV) :
    ∑ R, horizMetric S x R C * horizChristoffel S x R I J =
      horizChristoffelLower S x I J C := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  calc ∑ R, horizMetric S x R C * horizChristoffel S x R I J
      = ∑ D, (∑ R, horizMetric S x C R * horizMetricInv S x R D) *
          horizChristoffelLower S x I J D := by
        simp_rw [horizChristoffel_def, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun D _ ↦ ?_; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun R _ ↦ by rw [horizMetric_symm S hxP R C]; ring
    _ = ∑ D, projN S x D C * horizChristoffelLower S x I J D := by
        simp_rw [sum_horizMetric_mul_horizMetricInv S hx]
    _ = (∑ D, (if D = C then (1 : ℝ) else 0) * horizChristoffelLower S x I J D) -
        ∑ α, (∑ D, killingFull S α x D * horizChristoffelLower S x I J D) *
          lambdaFull S x α C := by
        simp_rw [projN_apply, sub_mul, Finset.sum_sub_distrib]; congr 1
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun D _ ↦ by ring
    _ = horizChristoffelLower S x I J C := by
        simp [sum_killingFull_mul_horizChristoffelLower_eq_zero S hx]

/-- Gauge-slice projector invariance of the horizontal Christoffel symbols:
$\sum_{\tilde D} N^{\tilde R}_{\tilde D} {}^{\mathrm H}\Gamma^{\tilde D}_{\tilde I \tilde J} =
{}^{\mathrm H}\Gamma^{\tilde R}_{\tilde I \tilde J}$. -/
theorem sum_projN_mul_horizChristoffel (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (R I J : Idx nP nV) :
    ∑ D, projN S x R D * horizChristoffel S x D I J = horizChristoffel S x R I J := by
  calc ∑ D, projN S x R D * horizChristoffel S x D I J
      = ∑ C, (∑ D, projN S x R D * horizMetricInv S x D C) *
          horizChristoffelLower S x I J C := by
        simp_rw [horizChristoffel_def, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun C _ ↦ ?_; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun D _ ↦ by ring
    _ = horizChristoffel S x R I J := by
        simp_rw [sum_projN_mul_horizMetricInv S hx, horizChristoffel_def]

/-- Dual-form annihilation of the horizontal Christoffel symbols:
$\sum_{\tilde D} \Lambda^\alpha_{\tilde D} {}^{\mathrm H}\Gamma^{\tilde D}_{\tilde I \tilde J}
= 0$. -/
theorem sum_lambdaFull_mul_horizChristoffel_eq_zero (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (α : Fin nG) (I J : Idx nP nV) :
    ∑ D, lambdaFull S x α D * horizChristoffel S x D I J = 0 := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  calc ∑ D, lambdaFull S x α D * horizChristoffel S x D I J
      = ∑ C, (∑ D, horizMetricInv S x C D * lambdaFull S x α D) *
          horizChristoffelLower S x I J C := by
        simp_rw [horizChristoffel_def, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun C _ ↦ ?_; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun D _ ↦ by rw [horizMetricInv_symm S hxP D C]; ring
    _ = 0 := by simp [horizMetricInv_mul_lambdaFull_eq_zero S hx]

/-- Contraction of a Killing field into the second slot of `horizChristoffelLower`:
$\sum_{\tilde E} K^{\tilde E}_\gamma {}^{\mathrm H}\tilde\Gamma_{\tilde C \tilde E \tilde L} =
-\sum_{\tilde R} K^{\tilde R}_{\gamma,\tilde C} \tilde G^{\mathrm H}_{\tilde R \tilde L}$. -/
theorem sum_killingFull_mul_horizChristoffelLower (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (γ : Fin nG) (C L : Idx nP nV) :
    ∑ E, killingFull S γ x E * horizChristoffelLower S x C E L =
      -∑ R, pderiv C (fun y ↦ killingFull S γ y R) x * horizMetric S x R L := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hexp : ∑ E, killingFull S γ x E * horizChristoffelLower S x C E L = (1 / 2 : ℝ) *
      ((∑ E, killingFull S γ x E * pderiv C (fun y ↦ horizMetric S y E L) x) +
        (∑ E, pderiv E (fun y ↦ horizMetric S y C L) x * killingFull S γ x E) -
        (∑ E, killingFull S γ x E * pderiv L (fun y ↦ horizMetric S y E C) x)) := by
    rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    rw [horizChristoffelLower_def, pderiv_horizMetric_symm S hx L C E]; ring
  rw [hexp, sum_killingFull_mul_pderiv_horizMetric S hx γ L C,
    sum_killingFull_mul_pderiv_horizMetric S hx γ C L]
  have h4 : (∑ R, horizMetric S x R L * pderiv C (fun y ↦ killingFull S γ y R) x) =
      ∑ R, pderiv C (fun y ↦ killingFull S γ y R) x * horizMetric S x R L :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h5 : (∑ R, horizMetric S x C R * pderiv L (fun y ↦ killingFull S γ y R) x) =
      ∑ R, pderiv L (fun y ↦ killingFull S γ y R) x * horizMetric S x R C :=
    Finset.sum_congr rfl fun R _ ↦ by rw [horizMetric_symm S hxP C R, mul_comm]
  linarith [killing_horizMetric S hx γ C L]

/-- Contraction of a Killing field into `horizChristoffel`:
$\sum_{\tilde E} K^{\tilde E}_\gamma {}^{\mathrm H}\Gamma^{\tilde M}_{\tilde C \tilde E} =
-\sum_{\tilde R} N^{\tilde M}_{\tilde R} K^{\tilde R}_{\gamma,\tilde C}$. -/
theorem sum_killingFull_mul_horizChristoffel (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (γ : Fin nG) (M C : Idx nP nV) :
    ∑ E, killingFull S γ x E * horizChristoffel S x M C E =
      -∑ R, projN S x M R * pderiv C (fun y ↦ killingFull S γ y R) x := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  calc ∑ E, killingFull S γ x E * horizChristoffel S x M C E
      = ∑ L, horizMetricInv S x M L *
          ∑ E, killingFull S γ x E * horizChristoffelLower S x C E L := by
        simp_rw [horizChristoffel_def, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun L _ ↦ Finset.sum_congr rfl fun E _ ↦ by ring
    _ = -∑ R, (∑ L, horizMetricInv S x M L * horizMetric S x L R) *
          pderiv C (fun y ↦ killingFull S γ y R) x := by
        simp_rw [sum_killingFull_mul_horizChristoffelLower S hx, mul_neg, Finset.sum_neg_distrib,
          Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun R _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun L _ ↦ by rw [horizMetric_symm S hxP R L]; ring
    _ = -∑ R, projN S x M R * pderiv C (fun y ↦ killingFull S γ y R) x := by
        simp_rw [sum_horizMetricInv_mul_horizMetric S hx]

/-- Integrability of the slice distribution ($\mathcal P$-block):
$\sum_{D,R} N^D_A N^R_B (\Lambda^\alpha_{R,D} - \Lambda^\alpha_{D,R}) = 0$. -/
theorem sum_projN_inl_mul_pderiv_lambdaMat_skew (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (α : Fin nG) (A B : Fin nP) :
    ∑ D : Fin nP, ∑ R : Fin nP,
      projN S x (Sum.inl D) (Sum.inl A) * projN S x (Sum.inl R) (Sum.inl B) *
        (pderiv (Sum.inl D) (fun y ↦ lambdaMat S y α R) x -
          pderiv (Sum.inl R) (fun y ↦ lambdaMat S y α D) x) = 0 := by
  have hpLam : ∀ D R : Fin nP, pderiv (Sum.inl D) (fun y ↦ lambdaMat S y α R) x =
      ∑ μ, (pderiv (Sum.inl D) (fun y ↦ fpMatrixInv S y α μ) x * chiGrad S x μ R +
        fpMatrixInv S x α μ * pderiv (Sum.inl D) (fun y ↦ chiGrad S y μ R) x) := fun D R ↦ by
    have hfun : (fun y ↦ lambdaMat S y α R) =
        fun y ↦ ∑ μ, fpMatrixInv S y α μ * chiGrad S y μ R := by ext y; rw [lambdaMat_def]
    rw [hfun]; exact pderiv_sum_mul (Sum.inl D)
      (fun μ ↦ diffAt_of_two S hx (contDiffOn_fpMatrixInv_entry S α μ))
      (fun μ ↦ diffAt_of_two S hx (contDiffOn_chiGrad S μ R))
  have hcomm_chi : ∀ μ (D R : Fin nP), pderiv (Sum.inl D) (fun y ↦ chiGrad S y μ R) x =
      pderiv (Sum.inl R) (fun y ↦ chiGrad S y μ D) x := fun μ D R ↦ by
    have h1 : (fun y ↦ chiGrad S y μ R) = pderiv (Sum.inl R) (fun y ↦ S.chi (coordP y) μ) := by
      ext y; rw [chiGrad_def]
    have h2 : (fun y ↦ chiGrad S y μ D) = pderiv (Sum.inl D) (fun y ↦ S.chi (coordP y) μ) := by
      ext y; rw [chiGrad_def]
    have hC2 : ContDiffAt ℝ 2 (fun y ↦ S.chi (coordP y) μ) x :=
      (((S.contDiffOn_chi μ).comp contDiff_coordP.contDiffOn
        fun _ hy ↦ (mem_fullDomain S _).mp hy).contDiffAt
          ((isOpen_fullDomain S).mem_nhds hx)).of_le (by norm_num)
    rw [h1, h2]; exact pderiv_comm (Sum.inl D) (Sum.inl R) hC2
  have hdiff : ∀ D R : Fin nP, pderiv (Sum.inl D) (fun y ↦ lambdaMat S y α R) x -
        pderiv (Sum.inl R) (fun y ↦ lambdaMat S y α D) x =
      (∑ μ, pderiv (Sum.inl D) (fun y ↦ fpMatrixInv S y α μ) x * chiGrad S x μ R) -
      (∑ μ, pderiv (Sum.inl R) (fun y ↦ fpMatrixInv S y α μ) x * chiGrad S x μ D) := fun D R ↦ by
    rw [hpLam D R, hpLam R D, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have heq : (∑ μ, fpMatrixInv S x α μ * pderiv (Sum.inl D) (fun y ↦ chiGrad S y μ R) x) =
        ∑ μ, fpMatrixInv S x α μ * pderiv (Sum.inl R) (fun y ↦ chiGrad S y μ D) x :=
      Finset.sum_congr rfl fun μ _ ↦ by rw [hcomm_chi μ D R]
    linarith
  simp_rw [hdiff, mul_sub, Finset.sum_sub_distrib]
  have ht : ∀ X Y : Fin nP, ∑ D : Fin nP, ∑ R : Fin nP,
      projN S x (Sum.inl D) (Sum.inl X) * projN S x (Sum.inl R) (Sum.inl Y) *
        ∑ μ, pderiv (Sum.inl D) (fun y ↦ fpMatrixInv S y α μ) x * chiGrad S x μ R = 0 := by
    intro X Y; refine Finset.sum_eq_zero fun D _ ↦ ?_
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun μ _ ↦ ?_
    have heq : (∑ R : Fin nP, projN S x (Sum.inl D) (Sum.inl X) *
          projN S x (Sum.inl R) (Sum.inl Y) *
          (pderiv (Sum.inl D) (fun y ↦ fpMatrixInv S y α μ) x * chiGrad S x μ R)) =
        (projN S x (Sum.inl D) (Sum.inl X) *
          pderiv (Sum.inl D) (fun y ↦ fpMatrixInv S y α μ) x) *
          ∑ R : Fin nP, chiGrad S x μ R * projN S x (Sum.inl R) (Sum.inl Y) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun R _ ↦ by ring
    rw [heq, sum_chiGrad_mul_projN_P S hx μ Y, mul_zero]
  have ht2 : ∑ D : Fin nP, ∑ R : Fin nP,
      projN S x (Sum.inl D) (Sum.inl A) * projN S x (Sum.inl R) (Sum.inl B) *
        ∑ μ, pderiv (Sum.inl R) (fun y ↦ fpMatrixInv S y α μ) x * chiGrad S x μ D = 0 := by
    rw [Finset.sum_comm, ← ht B A]
    exact Finset.sum_congr rfl fun R _ ↦ Finset.sum_congr rfl fun D _ ↦ by ring
  rw [ht A B, ht2, sub_self]

/-- Full-index integrability of the slice distribution:
$\sum_{\tilde D, \tilde R} N^{\tilde D}_{\tilde A} N^{\tilde R}_{\tilde B}
(\Lambda^\alpha_{\tilde R,\tilde D} - \Lambda^\alpha_{\tilde D,\tilde R}) = 0$. -/
theorem sum_projN_mul_pderiv_lambdaFull_skew (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (α : Fin nG) (A B : Idx nP nV) :
    ∑ D, ∑ R, projN S x D A * projN S x R B *
      (pderiv D (fun y ↦ lambdaFull S y α R) x -
        pderiv R (fun y ↦ lambdaFull S y α D) x) = 0 := by
  have hzero_inr : ∀ (I : Idx nP nV) (r : Fin nV),
      pderiv I (fun y ↦ lambdaFull S y α (Sum.inr r)) x = 0 := fun I r ↦ by
    have h : (fun y ↦ lambdaFull S y α (Sum.inr r)) = fun _ ↦ (0 : ℝ) := by ext y; simp
    rw [h, pderiv_const]
  rw [Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type, hzero_inr, pderiv_lambdaFull_inr, sub_self, mul_zero,
    Finset.sum_const_zero, add_zero]
  cases A with
  | inr a => simp
  | inl A' =>
    cases B with
    | inr b => simp
    | inl B' =>
      simpa only [lambdaFull_inl, Finset.sum_const_zero, add_zero] using
        sum_projN_inl_mul_pderiv_lambdaMat_skew S hx α A' B'

/-! ### 4. Appendix C $\sigma$ identities (`main.tex` lines 1951–1959) -/

/-- Derivative of the orbit log-determinant:
$\sigma_{\tilde A} = \sum_{\mu,\nu} d^{\mu\nu} \partial_{\tilde A} d_{\nu\mu}$. -/
theorem sigmaDeriv_eq_sum_orbitMetricInv_pderiv (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (A : Idx nP nV) :
    sigmaDeriv S x A =
      ∑ μ, ∑ ν, orbitMetricInv S x μ ν * pderiv A (fun y ↦ orbitMetric S y ν μ) x := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hfun : logDetOrbit S = fun y ↦ Real.log (orbitMetric S y).det := by
    ext y; exact logDetOrbit_def S y
  rw [sigmaDeriv_def, hfun, pderiv_log_det_posDef
    (fun i j ↦ diffAt_of_three S hx (contDiffOn_orbitMetric_entry S i j))
    (posDef_orbitMetric S hxP) A]
  simp only [orbitMetricInv_def]

/-- Appendix C Killing invariance of $\sigma$ for unimodular `G` (`main.tex` line 1951):
$\sum_{\tilde A} K^{\tilde A}_\alpha \sigma_{\tilde A} = 0$. -/
theorem sum_killingFull_mul_sigmaDeriv_eq_zero
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (α : Fin nG) :
    ∑ A, killingFull S α x A * sigmaDeriv S x A = 0 := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  simp_rw [sigmaDeriv_eq_sum_orbitMetricInv_pderiv S hx, Finset.mul_sum]
  calc ∑ A, ∑ μ, ∑ ν, killingFull S α x A *
          (orbitMetricInv S x μ ν * pderiv A (fun y ↦ orbitMetric S y ν μ) x)
      = ∑ μ, ∑ ν, orbitMetricInv S x μ ν *
          ∑ A, killingFull S α x A * pderiv A (fun y ↦ orbitMetric S y ν μ) x := by
        rw [← sum_comm3]; refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun A _ ↦ by ring
    _ = (∑ μ, ∑ ν, ∑ σ,
            orbitMetricInv S x μ ν * orbitMetric S x μ σ * structConst S.basis σ α ν) +
        (∑ μ, ∑ ν, ∑ σ,
            orbitMetricInv S x μ ν * orbitMetric S x ν σ * structConst S.basis σ α μ) := by
        simp_rw [pderiv_orbitMetric_killingFull_contract S hx, Finset.mul_sum, mul_add,
          Finset.sum_add_distrib]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ ν, structConst S.basis ν α ν) + (∑ μ, structConst S.basis μ α μ) := by
        congr 1
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ ↦ ?_; rw [Finset.sum_comm]
          have heq : (∑ σ, ∑ μ, orbitMetricInv S x μ ν * orbitMetric S x μ σ *
                structConst S.basis σ α ν) =
              ∑ σ, (∑ μ, orbitMetricInv S x ν μ * orbitMetric S x μ σ) *
                structConst S.basis σ α ν :=
            Finset.sum_congr rfl fun σ _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun μ _ ↦ by
                rw [orbitMetricInv_symm S hxP μ ν]
          rw [heq]; simp_rw [sum_orbitMetricInv_mul_orbitMetric S hx]; simp
        · refine Finset.sum_congr rfl fun μ _ ↦ ?_; rw [Finset.sum_comm]
          simp_rw [← Finset.sum_mul, sum_orbitMetricInv_mul_orbitMetric S hx]; simp
    _ = 0 := by simp [sum_structConst_diag_eq_zero]

/-- Appendix C projector invariance of $\sigma_{\tilde C}$ (`main.tex` line 1953, full index):
$\sum_{\tilde A} N^{\tilde A}_{\tilde C} \sigma_{\tilde A} = \sigma_{\tilde C}$. -/
theorem sum_projN_mul_sigmaDeriv (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S)
    (C : Idx nP nV) :
    ∑ A, projN S x A C * sigmaDeriv S x A = sigmaDeriv S x C := by
  simp_rw [projN_apply, sub_mul, Finset.sum_sub_distrib]
  have h2 : ∑ A, (∑ α, killingFull S α x A * lambdaFull S x α C) * sigmaDeriv S x A = 0 := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun α _ ↦ ?_
    have heq : (∑ A, killingFull S α x A * lambdaFull S x α C * sigmaDeriv S x A) =
        (∑ A, killingFull S α x A * sigmaDeriv S x A) * lambdaFull S x α C := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun A _ ↦ by ring
    rw [heq, sum_killingFull_mul_sigmaDeriv_eq_zero S hx α, zero_mul]
  simp [h2]

/-- Appendix C projector invariance of $\sigma_C$ (`main.tex` line 1953, split form):
$\sum_A N^A_C \sigma_A + \sum_a N^a_C \sigma_a = \sigma_C$. -/
theorem sum_projN_inl_mul_sigmaDeriv (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (C : Fin nP) :
    (∑ A : Fin nP, projN S x (Sum.inl A) (Sum.inl C) * sigmaDeriv S x (Sum.inl A)) +
      (∑ a : Fin nV, projN S x (Sum.inr a) (Sum.inl C) * sigmaDeriv S x (Sum.inr a)) =
      sigmaDeriv S x (Sum.inl C) := by
  simpa only [Fintype.sum_sum_type] using sum_projN_mul_sigmaDeriv S hx (Sum.inl C)

/-- Pointwise Appendix C differentiated-projector vanishing for any indices $\tilde X, \tilde M$:
$\sum_{\tilde B} h^{\tilde X \tilde B} \sum_{\tilde A} N^{\tilde A}_{\tilde B,\tilde M}
\sigma_{\tilde A} = 0$. -/
theorem sum_horizMetricInv_mul_pderiv_projN_mul_sigmaDeriv_at
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S)
    (X M : Idx nP nV) :
    ∑ B, horizMetricInv S x X B *
      ∑ A, pderiv M (fun y ↦ projN S y A B) x * sigmaDeriv S x A = 0 := by
  have hinner : ∀ B, ∑ A, pderiv M (fun y ↦ projN S y A B) x * sigmaDeriv S x A =
      -∑ α, (∑ A, pderiv M (fun y ↦ killingFull S α y A) x * sigmaDeriv S x A) *
        lambdaFull S x α B := fun B ↦ by
    simp_rw [pderiv_projN_apply S hx M _ B, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul,
      add_mul, Finset.sum_add_distrib]; congr 1
    have h0 : ∑ A, ∑ α, killingFull S α x A * pderiv M (fun y ↦ lambdaFull S y α B) x *
        sigmaDeriv S x A = 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun α _ ↦ ?_
      have heq : (∑ A, killingFull S α x A * pderiv M (fun y ↦ lambdaFull S y α B) x *
            sigmaDeriv S x A) =
          (∑ A, killingFull S α x A * sigmaDeriv S x A) *
            pderiv M (fun y ↦ lambdaFull S y α B) x := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun A _ ↦ by ring
      rw [heq, sum_killingFull_mul_sigmaDeriv_eq_zero S hx α, zero_mul]
    rw [h0, add_zero, Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun A _ ↦ by ring
  simp_rw [hinner, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  rw [neg_eq_zero, Finset.sum_comm]; refine Finset.sum_eq_zero fun α _ ↦ ?_
  have heq : (∑ B, horizMetricInv S x X B *
        ((∑ A, pderiv M (fun y ↦ killingFull S α y A) x * sigmaDeriv S x A) *
          lambdaFull S x α B)) =
      (∑ A, pderiv M (fun y ↦ killingFull S α y A) x * sigmaDeriv S x A) *
        ∑ B, horizMetricInv S x X B * lambdaFull S x α B := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun B _ ↦ by ring
  rw [heq, horizMetricInv_mul_lambdaFull_eq_zero S hx X α, mul_zero]

/-- Full-index Appendix C identity (`main.tex` line 1957 generalized to $\tilde M$):
$\sum_{\tilde B, \tilde M} h^{\tilde B \tilde M} \sum_{\tilde A} N^{\tilde A}_{\tilde B,\tilde M}
\sigma_{\tilde A} = 0$. -/
theorem sum_horizMetricInv_mul_pderiv_projN_mul_sigmaDeriv_full
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) :
    ∑ B, ∑ M, horizMetricInv S x B M *
      ∑ A, pderiv M (fun y ↦ projN S y A B) x * sigmaDeriv S x A = 0 := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun M _ ↦ ?_
  have heq : (∑ B, horizMetricInv S x B M *
        ∑ A, pderiv M (fun y ↦ projN S y A B) x * sigmaDeriv S x A) =
      ∑ B, horizMetricInv S x M B *
        ∑ A, pderiv M (fun y ↦ projN S y A B) x * sigmaDeriv S x A :=
    Finset.sum_congr rfl fun B _ ↦ by rw [horizMetricInv_symm S hxP B M]
  rw [heq]; exact sum_horizMetricInv_mul_pderiv_projN_mul_sigmaDeriv_at S hx M M

/-- Appendix C identity (`main.tex` line 1957):
$\sum_{B, M : \mathrm{Fin}\, n_P} h^{BM} \sum_{\tilde A} N^{\tilde A}_{B, M} \sigma_{\tilde A}
= 0$. -/
theorem sum_horizMetricInv_mul_pderiv_projN_mul_sigmaDeriv
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) :
    ∑ B : Fin nP, ∑ M : Fin nP, horizMetricInv S x (Sum.inl B) (Sum.inl M) *
      ∑ A, pderiv (Sum.inl M) (fun y ↦ projN S y A (Sum.inl B)) x * sigmaDeriv S x A = 0 := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun M _ ↦ ?_
  have h := sum_horizMetricInv_mul_pderiv_projN_mul_sigmaDeriv_at S hx (Sum.inl M) (Sum.inl M)
  rw [Fintype.sum_sum_type] at h
  simp only [pderiv_projN_inr_eq_zero, zero_mul, Finset.sum_const_zero, mul_zero, add_zero] at h
  rw [← h]; exact Finset.sum_congr rfl fun B _ ↦ by rw [horizMetricInv_symm S hxP]

/-! ### 5. Exact derivative of `horizMetricInv` and Section 3.3 contracted identities -/

/-- Exact repaired partial derivative of `horizMetricInv` (`main.tex` line 1332 with both
$\partial N$ terms restored):
$\partial_{\tilde A} h^{\tilde D \tilde E} =
-\sum_{\tilde B} h^{\tilde B \tilde D} {}^{\mathrm H}\Gamma^{\tilde E}_{\tilde B \tilde A}
-\sum_{\tilde C} h^{\tilde C \tilde E} {}^{\mathrm H}\Gamma^{\tilde D}_{\tilde C \tilde A}
+\sum_{\tilde C} h^{\tilde C \tilde E} \partial_{\tilde A} N^{\tilde D}_{\tilde C}
+\sum_{\tilde B} h^{\tilde D \tilde B} \partial_{\tilde A} N^{\tilde E}_{\tilde B}$. -/
theorem pderiv_horizMetricInv_exact (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (A D E : Idx nP nV) :
    pderiv A (fun y ↦ horizMetricInv S y D E) x =
      -(∑ B, horizMetricInv S x B D * horizChristoffel S x E B A) -
      (∑ C, horizMetricInv S x C E * horizChristoffel S x D C A) +
      (∑ C, horizMetricInv S x C E * pderiv A (fun y ↦ projN S y D C) x) +
      (∑ B, horizMetricInv S x D B * pderiv A (fun y ↦ projN S y E B) x) := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hh := fun I J ↦ diffAt_of_two S hx (contDiffOn_horizMetricInv_entry S I J)
  have hH := fun I J ↦ diffAt_of_three S hx (contDiffOn_horizMetric_entry S I J)
  have hN := fun I J ↦ diffAt_of_two S hx (contDiffOn_projN_entry S I J)
  have hdiff_hH : ∀ C,
      (∑ B, pderiv A (fun y ↦ horizMetricInv S y D B) x * horizMetric S x B C) +
      (∑ B, horizMetricInv S x D B * pderiv A (fun y ↦ horizMetric S y B C) x) =
      pderiv A (fun y ↦ projN S y D C) x := fun C ↦ by
    have hev : (fun y ↦ ∑ B, horizMetricInv S y D B * horizMetric S y B C) =ᶠ[𝓝 x]
        fun y ↦ projN S y D C := by
      filter_upwards [(isOpen_fullDomain S).mem_nhds hx] with y hy
      exact sum_horizMetricInv_mul_horizMetric S hy D C
    rw [← pderiv_congr_of_eventuallyEq A hev, pderiv_sum_mul A (hh D) (fun B ↦ hH B C),
      Finset.sum_add_distrib]
  have hdiff_hN :
      (∑ B, pderiv A (fun y ↦ horizMetricInv S y D B) x * projN S x E B) +
      (∑ B, horizMetricInv S x D B * pderiv A (fun y ↦ projN S y E B) x) =
      pderiv A (fun y ↦ horizMetricInv S y D E) x := by
    have hev : (fun y ↦ ∑ B, horizMetricInv S y D B * projN S y E B) =ᶠ[𝓝 x]
        fun y ↦ horizMetricInv S y D E := by
      filter_upwards [(isOpen_fullDomain S).mem_nhds hx] with y hy
      exact sum_horizMetricInv_mul_projN S hy D E
    rw [← pderiv_congr_of_eventuallyEq A hev, pderiv_sum_mul A (hh D) (hN E),
      Finset.sum_add_distrib]
  have hcontract :
      (∑ C, horizMetricInv S x C E *
        ∑ B, pderiv A (fun y ↦ horizMetricInv S y D B) x * horizMetric S x B C) +
      (∑ C, horizMetricInv S x C E *
        ∑ B, horizMetricInv S x D B * pderiv A (fun y ↦ horizMetric S y B C) x) =
      ∑ C, horizMetricInv S x C E * pderiv A (fun y ↦ projN S y D C) x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun C _ ↦ by rw [← mul_add, hdiff_hH C]
  have hL1 : (∑ C, horizMetricInv S x C E *
        ∑ B, pderiv A (fun y ↦ horizMetricInv S y D B) x * horizMetric S x B C) =
      ∑ B, pderiv A (fun y ↦ horizMetricInv S y D B) x * projN S x E B := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [← sum_horizMetric_mul_horizMetricInv S hx B E, Finset.mul_sum]
    exact Finset.sum_congr rfl fun C _ ↦ by ring
  have hL2 : (∑ C, horizMetricInv S x C E *
        ∑ B, horizMetricInv S x D B * pderiv A (fun y ↦ horizMetric S y B C) x) =
      (∑ B, horizMetricInv S x B D * horizChristoffel S x E B A) +
      (∑ C, horizMetricInv S x C E * horizChristoffel S x D C A) := by
    have hsplit : ∀ C, horizMetricInv S x C E *
        ∑ B, horizMetricInv S x D B * pderiv A (fun y ↦ horizMetric S y B C) x =
        (∑ B, horizMetricInv S x C E *
          (horizMetricInv S x D B * horizChristoffelLower S x B A C)) +
        (∑ B, horizMetricInv S x C E *
          (horizMetricInv S x D B * horizChristoffelLower S x C A B)) := fun C ↦ by
      rw [Finset.mul_sum]
      simp_rw [pderiv_horizMetric_eq_add_horizChristoffelLower S hx A, mul_add,
        Finset.sum_add_distrib]
    simp_rw [hsplit, Finset.sum_add_distrib]; congr 1
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [horizChristoffel_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun C _ ↦ ?_
      rw [horizMetricInv_symm S hxP C E, horizMetricInv_symm S hxP B D]; ring
    · refine Finset.sum_congr rfl fun C _ ↦ ?_
      rw [horizChristoffel_def, Finset.mul_sum]
  linarith

/-- Exact $\mathcal V$-derivative of `horizMetricInv` (both $\partial N$ terms vanish):
$\partial_q h^{\tilde D \tilde E} =
-\sum_{\tilde B} h^{\tilde B \tilde D} {}^{\mathrm H}\Gamma^{\tilde E}_{\tilde B q}
-\sum_{\tilde C} h^{\tilde C \tilde E} {}^{\mathrm H}\Gamma^{\tilde D}_{\tilde C q}$. -/
theorem pderiv_inr_horizMetricInv_exact (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (q : Fin nV) (D E : Idx nP nV) :
    pderiv (Sum.inr q) (fun y ↦ horizMetricInv S y D E) x =
      -(∑ B, horizMetricInv S x B D * horizChristoffel S x E B (Sum.inr q)) -
      (∑ C, horizMetricInv S x C E * horizChristoffel S x D C (Sum.inr q)) := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have h1 : ∑ C, horizMetricInv S x C E * pderiv (Sum.inr q) (fun y ↦ projN S y D C) x = 0 := by
    rw [sum_horizMetricInv_mul_pderiv_projN S hx]; simp [pderiv_lambdaFull_inr]
  have h2 : ∑ B, horizMetricInv S x D B * pderiv (Sum.inr q) (fun y ↦ projN S y E B) x = 0 := by
    have heq : (∑ B, horizMetricInv S x D B * pderiv (Sum.inr q) (fun y ↦ projN S y E B) x) =
        ∑ B, horizMetricInv S x B D * pderiv (Sum.inr q) (fun y ↦ projN S y E B) x :=
      Finset.sum_congr rfl fun B _ ↦ by rw [horizMetricInv_symm S hxP D B]
    rw [heq, sum_horizMetricInv_mul_pderiv_projN S hx]; simp [pderiv_lambdaFull_inr]
  rw [pderiv_horizMetricInv_exact S hx (Sum.inr q) D E, h1, h2, add_zero, add_zero]

private lemma pderiv_inr_horizMetricInv_diag (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (q : Fin nV) (Y : Idx nP nV) :
    pderiv (Sum.inr q) (fun y ↦ horizMetricInv S y (Sum.inr q) Y) x =
      -(∑ D : Fin nP, horizMetricInv S x (Sum.inr q) (Sum.inl D) *
          horizChristoffel S x Y (Sum.inl D) (Sum.inr q)) -
      (∑ p : Fin nV, horizMetricInv S x (Sum.inr q) (Sum.inr p) *
          horizChristoffel S x Y (Sum.inr p) (Sum.inr q)) -
      (∑ T : Fin nP, horizMetricInv S x (Sum.inl T) Y *
          horizChristoffel S x (Sum.inr q) (Sum.inl T) (Sum.inr q)) -
      (∑ p : Fin nV, horizMetricInv S x (Sum.inr p) Y *
          horizChristoffel S x (Sum.inr q) (Sum.inr p) (Sum.inr q)) := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  rw [pderiv_inr_horizMetricInv_exact S hx q (Sum.inr q) Y,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hs1 : ∀ D : Fin nP, horizMetricInv S x (Sum.inl D) (Sum.inr q) =
      horizMetricInv S x (Sum.inr q) (Sum.inl D) := fun D ↦ horizMetricInv_symm S hxP _ _
  have hs2 : ∀ p : Fin nV, horizMetricInv S x (Sum.inr p) (Sum.inr q) =
      horizMetricInv S x (Sum.inr q) (Sum.inr p) := fun p ↦ horizMetricInv_symm S hxP _ _
  simp_rw [hs1, hs2]; ring

/-- Exact Section 3.3 formula (`main.tex` line 1389) for $\partial_q h^{q E}$. -/
theorem pderiv_inr_horizMetricInv_inl_exact (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (q : Fin nV) (E : Fin nP) :
    pderiv (Sum.inr q) (fun y ↦ horizMetricInv S y (Sum.inr q) (Sum.inl E)) x =
      -(∑ D : Fin nP, horizMetricInv S x (Sum.inr q) (Sum.inl D) *
          horizChristoffel S x (Sum.inl E) (Sum.inl D) (Sum.inr q)) -
      (∑ p : Fin nV, horizMetricInv S x (Sum.inr q) (Sum.inr p) *
          horizChristoffel S x (Sum.inl E) (Sum.inr p) (Sum.inr q)) -
      (∑ T : Fin nP, horizMetricInv S x (Sum.inl T) (Sum.inl E) *
          horizChristoffel S x (Sum.inr q) (Sum.inl T) (Sum.inr q)) -
      (∑ p : Fin nV, horizMetricInv S x (Sum.inr p) (Sum.inl E) *
          horizChristoffel S x (Sum.inr q) (Sum.inr p) (Sum.inr q)) :=
  pderiv_inr_horizMetricInv_diag S hx q (Sum.inl E)

/-- Exact Section 3.3 formula (`main.tex` line 1392) for $\partial_q h^{q b}$. -/
theorem pderiv_inr_horizMetricInv_inr_exact (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (q b : Fin nV) :
    pderiv (Sum.inr q) (fun y ↦ horizMetricInv S y (Sum.inr q) (Sum.inr b)) x =
      -(∑ D : Fin nP, horizMetricInv S x (Sum.inr q) (Sum.inl D) *
          horizChristoffel S x (Sum.inr b) (Sum.inl D) (Sum.inr q)) -
      (∑ p : Fin nV, horizMetricInv S x (Sum.inr q) (Sum.inr p) *
          horizChristoffel S x (Sum.inr b) (Sum.inr p) (Sum.inr q)) -
      (∑ T : Fin nP, horizMetricInv S x (Sum.inl T) (Sum.inr b) *
          horizChristoffel S x (Sum.inr q) (Sum.inl T) (Sum.inr q)) -
      (∑ p : Fin nV, horizMetricInv S x (Sum.inr p) (Sum.inr b) *
          horizChristoffel S x (Sum.inr q) (Sum.inr p) (Sum.inr q)) :=
  pderiv_inr_horizMetricInv_diag S hx q (Sum.inr b)

private lemma sum_projN_inr_pderiv_horizMetricInv_gen (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (p : Fin nV) (Y : Idx nP nV) :
    ∑ B : Fin nP, projN S x (Sum.inr p) (Sum.inl B) *
        pderiv (Sum.inr p) (fun y ↦ horizMetricInv S y (Sum.inl B) Y) x =
      -(∑ B : Fin nP, ∑ T : Fin nP, horizMetricInv S x (Sum.inl T) Y *
          projN S x (Sum.inr p) (Sum.inl B) *
          horizChristoffel S x (Sum.inl B) (Sum.inl T) (Sum.inr p)) -
      (∑ B : Fin nP, ∑ q : Fin nV, horizMetricInv S x (Sum.inr q) Y *
          projN S x (Sum.inr p) (Sum.inl B) *
          horizChristoffel S x (Sum.inl B) (Sum.inr q) (Sum.inr p)) := by
  simp_rw [pderiv_inr_horizMetricInv_exact S hx p _ Y, mul_sub, mul_neg,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have h1 : ∑ B : Fin nP, projN S x (Sum.inr p) (Sum.inl B) *
      ∑ D, horizMetricInv S x D (Sum.inl B) * horizChristoffel S x Y D (Sum.inr p) = 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun D _ ↦ ?_
    have heq : (∑ B : Fin nP, projN S x (Sum.inr p) (Sum.inl B) *
          (horizMetricInv S x D (Sum.inl B) * horizChristoffel S x Y D (Sum.inr p))) =
        (∑ B : Fin nP, horizMetricInv S x D (Sum.inl B) * projN S x (Sum.inr p) (Sum.inl B)) *
          horizChristoffel S x Y D (Sum.inr p) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun B _ ↦ by ring
    rw [heq, sum_horizMetricInv_inl_mul_projN_inr S hx D p, zero_mul]
  rw [h1, neg_zero, zero_sub]
  simp_rw [Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have h2 : ∀ B : Fin nP, ∑ T : Fin nP, projN S x (Sum.inr p) (Sum.inl B) *
        (horizMetricInv S x (Sum.inl T) Y *
          horizChristoffel S x (Sum.inl B) (Sum.inl T) (Sum.inr p)) =
      ∑ T : Fin nP, horizMetricInv S x (Sum.inl T) Y * projN S x (Sum.inr p) (Sum.inl B) *
        horizChristoffel S x (Sum.inl B) (Sum.inl T) (Sum.inr p) :=
    fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : ∀ B : Fin nP, ∑ q : Fin nV, projN S x (Sum.inr p) (Sum.inl B) *
        (horizMetricInv S x (Sum.inr q) Y *
          horizChristoffel S x (Sum.inl B) (Sum.inr q) (Sum.inr p)) =
      ∑ q : Fin nV, horizMetricInv S x (Sum.inr q) Y * projN S x (Sum.inr p) (Sum.inl B) *
        horizChristoffel S x (Sum.inl B) (Sum.inr q) (Sum.inr p) :=
    fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h2, h3]; ring

/-- Exact Section 3.3 formula (`main.tex` line 1366) for $\sum_B N^p_B \partial_p h^{B M}$. -/
theorem sum_projN_inr_pderiv_horizMetricInv_inl_exact (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (p : Fin nV) (M : Fin nP) :
    ∑ B : Fin nP, projN S x (Sum.inr p) (Sum.inl B) *
        pderiv (Sum.inr p) (fun y ↦ horizMetricInv S y (Sum.inl B) (Sum.inl M)) x =
      -(∑ B : Fin nP, ∑ T : Fin nP, horizMetricInv S x (Sum.inl T) (Sum.inl M) *
          projN S x (Sum.inr p) (Sum.inl B) *
          horizChristoffel S x (Sum.inl B) (Sum.inl T) (Sum.inr p)) -
      (∑ B : Fin nP, ∑ q : Fin nV, horizMetricInv S x (Sum.inr q) (Sum.inl M) *
          projN S x (Sum.inr p) (Sum.inl B) *
          horizChristoffel S x (Sum.inl B) (Sum.inr q) (Sum.inr p)) :=
  sum_projN_inr_pderiv_horizMetricInv_gen S hx p (Sum.inl M)

/-- Exact Section 3.3 formula (`main.tex` line 1373) for $\sum_B N^p_B \partial_p h^{B b}$. -/
theorem sum_projN_inr_pderiv_horizMetricInv_inr_exact (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (p b : Fin nV) :
    ∑ B : Fin nP, projN S x (Sum.inr p) (Sum.inl B) *
        pderiv (Sum.inr p) (fun y ↦ horizMetricInv S y (Sum.inl B) (Sum.inr b)) x =
      -(∑ B : Fin nP, ∑ T : Fin nP, horizMetricInv S x (Sum.inl T) (Sum.inr b) *
          projN S x (Sum.inr p) (Sum.inl B) *
          horizChristoffel S x (Sum.inl B) (Sum.inl T) (Sum.inr p)) -
      (∑ B : Fin nP, ∑ q : Fin nV, horizMetricInv S x (Sum.inr q) (Sum.inr b) *
          projN S x (Sum.inr p) (Sum.inl B) *
          horizChristoffel S x (Sum.inl B) (Sum.inr q) (Sum.inr p)) :=
  sum_projN_inr_pderiv_horizMetricInv_gen S hx p (Sum.inr b)

/-- Exact Section 3.3 contracted identity (`main.tex` lines 1345 and 1383 combined):
$\sum_{\tilde B, \tilde E, \tilde M} N^{\tilde E}_{\tilde B} (\partial_{\tilde E}
h^{\tilde B \tilde M}) \sigma_{\tilde M} =
-\sum_{\tilde B, \tilde M, \tilde R} h^{\tilde B \tilde M}
{}^{\mathrm H}\Gamma^{\tilde R}_{\tilde B \tilde M} \sigma_{\tilde R}
-\sum_{\tilde B, \tilde M, \tilde R} h^{\tilde B \tilde M}
{}^{\mathrm H}\Gamma^{\tilde R}_{\tilde B \tilde R} \sigma_{\tilde M}$. -/
theorem sum_projN_pderiv_horizMetricInv_mul_sigmaDeriv
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) :
    ∑ B, ∑ E, ∑ M, projN S x E B * pderiv E (fun y ↦ horizMetricInv S y B M) x *
        sigmaDeriv S x M =
      -(∑ B, ∑ M, ∑ R, horizMetricInv S x B M * horizChristoffel S x R B M *
          sigmaDeriv S x R) -
      (∑ B, ∑ M, ∑ R, horizMetricInv S x B M * horizChristoffel S x R B R *
          sigmaDeriv S x M) := by
  simp_rw [pderiv_horizMetricInv_exact S hx, mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have ht1 : ∑ B, ∑ E, ∑ M, projN S x E B *
        (∑ R, horizMetricInv S x R B * horizChristoffel S x M R E) * sigmaDeriv S x M =
      ∑ B, ∑ M, ∑ R, horizMetricInv S x B M * horizChristoffel S x R B M * sigmaDeriv S x R := by
    calc ∑ B, ∑ E, ∑ M, projN S x E B *
            (∑ R, horizMetricInv S x R B * horizChristoffel S x M R E) * sigmaDeriv S x M
        = ∑ E, ∑ M, ∑ R, (∑ B, horizMetricInv S x R B * projN S x E B) *
            horizChristoffel S x M R E * sigmaDeriv S x M := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [← sum_comm3]
          refine Finset.sum_congr rfl fun E _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun R _ ↦
            Finset.sum_congr rfl fun B _ ↦ by ring
      _ = ∑ E, ∑ M, ∑ R,
            horizMetricInv S x R E * horizChristoffel S x M R E * sigmaDeriv S x M := by
          simp_rw [sum_horizMetricInv_mul_projN S hx]
      _ = ∑ B, ∑ M, ∑ R, horizMetricInv S x B M * horizChristoffel S x R B M * sigmaDeriv S x R :=
          sum_comm3 _
  have ht2 : ∑ B, ∑ E, ∑ M, projN S x E B *
        (∑ C, horizMetricInv S x C M * horizChristoffel S x B C E) * sigmaDeriv S x M =
      ∑ B, ∑ M, ∑ R, horizMetricInv S x B M * horizChristoffel S x R B R * sigmaDeriv S x M := by
    calc ∑ B, ∑ E, ∑ M, projN S x E B *
            (∑ C, horizMetricInv S x C M * horizChristoffel S x B C E) * sigmaDeriv S x M
        = ∑ E, ∑ M, ∑ C, horizMetricInv S x C M *
            (∑ B, projN S x E B * horizChristoffel S x B C E) * sigmaDeriv S x M := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [← sum_comm3]
          refine Finset.sum_congr rfl fun E _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun C _ ↦
            Finset.sum_congr rfl fun B _ ↦ by ring
      _ = ∑ E, ∑ M, ∑ C,
            horizMetricInv S x C M * horizChristoffel S x E C E * sigmaDeriv S x M := by
          simp_rw [sum_projN_mul_horizChristoffel S hx]
      _ = ∑ B, ∑ M, ∑ R,
            horizMetricInv S x B M * horizChristoffel S x R B R * sigmaDeriv S x M := by
          rw [sum_comm3]; exact Finset.sum_congr rfl fun C _ ↦ Finset.sum_comm
  have ht3 : ∑ B, ∑ E, ∑ M, projN S x E B *
        (∑ C, horizMetricInv S x C M * pderiv E (fun y ↦ projN S y B C) x) *
        sigmaDeriv S x M = 0 := by
    simp_rw [sum_horizMetricInv_mul_pderiv_projN S hx, mul_neg, neg_mul, Finset.sum_neg_distrib]
    rw [neg_eq_zero]
    have h1 : ∀ B E M, projN S x E B * (∑ α, killingFull S α x B *
          ∑ C, horizMetricInv S x C M * pderiv E (fun y ↦ lambdaFull S y α C) x) *
          sigmaDeriv S x M =
        ∑ α, (projN S x E B * killingFull S α x B) *
          ((∑ C, horizMetricInv S x C M * pderiv E (fun y ↦ lambdaFull S y α C) x) *
            sigmaDeriv S x M) := fun B E M ↦ by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun α _ ↦ by ring
    simp_rw [h1]; rw [← sum_comm3]
    refine Finset.sum_eq_zero fun E _ ↦ Finset.sum_eq_zero fun M _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [← Finset.sum_mul, projN_mul_killingFull S hx E α, zero_mul]
  have ht4 : ∑ B, ∑ E, ∑ M, projN S x E B *
        (∑ R, horizMetricInv S x B R * pderiv E (fun y ↦ projN S y M R) x) *
        sigmaDeriv S x M = 0 := by
    calc ∑ B, ∑ E, ∑ M, projN S x E B *
            (∑ R, horizMetricInv S x B R * pderiv E (fun y ↦ projN S y M R) x) * sigmaDeriv S x M
        = ∑ E, ∑ R, (∑ B, projN S x E B * horizMetricInv S x B R) *
            ∑ M, pderiv E (fun y ↦ projN S y M R) x * sigmaDeriv S x M := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun E _ ↦ ?_
          rw [Finset.sum_comm]; conv_lhs => arg 2; ext M; rw [Finset.sum_comm]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun R _ ↦ ?_
          exact Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun M _ ↦ by ring
      _ = ∑ E, ∑ R, horizMetricInv S x E R *
            ∑ M, pderiv E (fun y ↦ projN S y M R) x * sigmaDeriv S x M := by
          simp_rw [sum_projN_mul_horizMetricInv S hx]
      _ = 0 := Finset.sum_eq_zero fun E _ ↦
          sum_horizMetricInv_mul_pderiv_projN_mul_sigmaDeriv_at S hx E E
  rw [ht1, ht2, ht3, ht4]; ring

/-- Split $\mathcal P/\mathcal V$ form of `sum_projN_pderiv_horizMetricInv_mul_sigmaDeriv`,
matching the six terms of `main.tex` lines 1345 and 1383. -/
theorem sum_projN_pderiv_horizMetricInv_mul_sigmaDeriv_split
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) :
    (∑ B : Fin nP, ∑ E : Fin nP, ∑ M : Fin nP, projN S x (Sum.inl E) (Sum.inl B) *
        pderiv (Sum.inl E) (fun y ↦ horizMetricInv S y (Sum.inl B) (Sum.inl M)) x *
        sigmaDeriv S x (Sum.inl M)) +
      (∑ B : Fin nP, ∑ p : Fin nV, ∑ M : Fin nP, projN S x (Sum.inr p) (Sum.inl B) *
        pderiv (Sum.inr p) (fun y ↦ horizMetricInv S y (Sum.inl B) (Sum.inl M)) x *
        sigmaDeriv S x (Sum.inl M)) +
      (∑ B : Fin nP, ∑ E : Fin nP, ∑ b : Fin nV, projN S x (Sum.inl E) (Sum.inl B) *
        pderiv (Sum.inl E) (fun y ↦ horizMetricInv S y (Sum.inl B) (Sum.inr b)) x *
        sigmaDeriv S x (Sum.inr b)) +
      (∑ B : Fin nP, ∑ p : Fin nV, ∑ b : Fin nV, projN S x (Sum.inr p) (Sum.inl B) *
        pderiv (Sum.inr p) (fun y ↦ horizMetricInv S y (Sum.inl B) (Sum.inr b)) x *
        sigmaDeriv S x (Sum.inr b)) +
      (∑ q : Fin nV, ∑ E : Fin nP,
        pderiv (Sum.inr q) (fun y ↦ horizMetricInv S y (Sum.inr q) (Sum.inl E)) x *
        sigmaDeriv S x (Sum.inl E)) +
      (∑ q : Fin nV, ∑ b : Fin nV,
        pderiv (Sum.inr q) (fun y ↦ horizMetricInv S y (Sum.inr q) (Sum.inr b)) x *
        sigmaDeriv S x (Sum.inr b)) =
      -(∑ B, ∑ M, ∑ R, horizMetricInv S x B M * horizChristoffel S x R B M *
          sigmaDeriv S x R) -
      (∑ B, ∑ M, ∑ R, horizMetricInv S x B M * horizChristoffel S x R B R *
          sigmaDeriv S x M) := by
  rw [← sum_projN_pderiv_horizMetricInv_mul_sigmaDeriv S hx]
  have hite : ∀ {ι : Type} [Fintype ι] (f : Fin nV → Fin nV → ι → ℝ),
      (∑ q : Fin nV, ∑ p : Fin nV, ∑ i : ι, if p = q then f q p i else 0) =
        ∑ q : Fin nV, ∑ i : ι, f q q i := fun f ↦
    Finset.sum_congr rfl fun q _ ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by simp
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, projN_inl_inr, zero_mul,
    Finset.sum_const_zero, projN_inr_inr, ite_mul, one_mul]
  rw [hite (ι := Fin nP)
        (fun q p E ↦ pderiv (Sum.inr p) (fun y ↦ horizMetricInv S y (Sum.inr q) (Sum.inl E)) x *
          sigmaDeriv S x (Sum.inl E)),
      hite (ι := Fin nV)
        (fun q p b ↦ pderiv (Sum.inr p) (fun y ↦ horizMetricInv S y (Sum.inr q) (Sum.inr b)) x *
          sigmaDeriv S x (Sum.inr b))]; ring

end KillingAndSigma

end Papers.arxiv_2302_06095

end
