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

public import Papers.arxiv_2302_06095.Projectors
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Horizontal Lift Basis, Structure Functions, and Nonholonomic Commutators

Formalizes the horizontal-lift basis `(H_A, H_p, L_α)` of `arXiv:2302.06095v1`, mechanical
connection/curvature identities, structure functions `frameStructConst`, mixed Schwarz symmetry
`leftDeriv_pderiv_comm`, all six commutators (`comm_bundleDeriv`), and regularity of
`horizMetric`, `twistedMetric`, and `frameStructConst`, proved under standard Lean axioms.

## Source correspondence
- `main.tex` (`arXiv:2302.06095v1`):
  Section 3 (lines 471–531), Appendix B (line 1652).

## Formalization notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_06095

open scoped ContDiff Manifold Matrix
open Filter Manifold Matrix TauCeti Topology

section HorizontalLift

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H_G G] [Group G] [LieGroup I_G ∞ G]
  {nP nV nG : ℕ} (S : GaugeSlice I_G G nP nV nG)

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### Private helpers -/

private lemma diffAt_dom {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) {m : WithTop ℕ∞}
    (hm : m ≠ 0) {φ : CoordSpace nP nV → ℝ} (hφ : ContDiffOn ℝ m φ (fullDomain S)) :
    DifferentiableAt ℝ φ x := differentiableAt_of_contDiffOn (isOpen_fullDomain S) hm hφ hx

omit [FiniteDimensional ℝ E_G] [Group G] [LieGroup I_G ∞ G] in
private lemma sum_comm3 {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (f : ι₁ → ι₂ → ι₃ → ℝ) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private lemma contMDiffAt_prod_coord {r : WithTop ℕ∞} {φ : CoordSpace nP nV → ℝ}
    (hφ : ContDiffOn ℝ r φ (fullDomain S)) {x : CoordSpace nP nV} (hx : x ∈ fullDomain S)
    (a : G) : ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) r
      (fun p : CoordSpace nP nV × G ↦ φ p.1) (x, a) :=
  ((hφ.contDiffAt ((isOpen_fullDomain S).mem_nhds hx)).contMDiffAt).comp (x, a) contMDiffAt_fst

omit [FiniteDimensional ℝ E_G] [Group G] [LieGroup I_G ∞ G] in
private lemma contMDiffAt_prod_group {r : WithTop ℕ∞} (hr : r ≤ ∞) {ψ : G → ℝ}
    (hψ : ContMDiff I_G 𝓘(ℝ) ∞ ψ) (x : CoordSpace nP nV) (a : G) :
    ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) r
      (fun p : CoordSpace nP nV × G ↦ ψ p.2) (x, a) :=
  ((hψ.of_le hr).contMDiffAt).comp (x, a) contMDiffAt_snd

omit [FiniteDimensional ℝ E_G] [Group G] [LieGroup I_G ∞ G] in
private lemma mdiffAt_of_prod {g : CoordSpace nP nV × G → ℝ} {x : CoordSpace nP nV} {a : G}
    {r : WithTop ℕ∞} (hr : r ≠ 0)
    (hg : ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) r g (x, a)) :
    MDifferentiableAt I_G 𝓘(ℝ) (fun b ↦ g (x, b)) a :=
  (hg.comp_of_eq (x := a) (contMDiffAt_const.prodMk contMDiffAt_id) rfl).mdifferentiableAt hr

omit [FiniteDimensional ℝ E_G] [Group G] [LieGroup I_G ∞ G] in
private lemma diffAt_of_prod {g : CoordSpace nP nV × G → ℝ} {x : CoordSpace nP nV} {a : G}
    {r : WithTop ℕ∞} (hr : r ≠ 0)
    (hg : ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) r g (x, a)) :
    DifferentiableAt ℝ (fun y ↦ g (y, a)) x :=
  ((hg.comp_of_eq (x := x) (contMDiffAt_id.prodMk contMDiffAt_const) rfl).mdifferentiableAt
    hr).differentiableAt

omit [FiniteDimensional ℝ E_G] [Group G] [LieGroup I_G ∞ G] in
private lemma mdiffAt_sum {ι : Type*} (s : Finset ι) {f : ι → G → ℝ} {a : G}
    (hf : ∀ i ∈ s, MDifferentiableAt I_G 𝓘(ℝ) (f i) a) :
    MDifferentiableAt I_G 𝓘(ℝ) (fun b ↦ ∑ i ∈ s, f i b) a := by
  rw [show (fun b ↦ ∑ i ∈ s, f i b) = ∑ i ∈ s, f i from
    funext fun b ↦ (Finset.sum_apply b s f).symm]
  exact MDifferentiableAt.sum hf

private lemma pderiv_killingFull_inr_inr_eq (α : Fin nG) (p q : Fin nV) (x : CoordSpace nP nV) :
    pderiv (Sum.inr p) (fun y ↦ killingFull S α y (Sum.inr q)) x = S.repGenV α q p := by
  rw [show (fun y ↦ killingFull S α y (Sum.inr q)) = fun y ↦ killingV S α (coordV y) q from
    funext fun _ ↦ killingFull_inr _ _ _ _,
    pderiv_comp_coordV_inr p (fun f ↦ killingV S α f q) x, pderiv_killingV]

private lemma pderiv_projN_inr {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (p : Fin nV)
    (T : Idx nP nV) (A : Fin nP) : pderiv (Sum.inr p) (fun y ↦ projN S y T (Sum.inl A)) x =
      Sum.elim (fun _ ↦ (0 : ℝ)) (fun q ↦ -∑ α, S.repGenV α q p * lambdaMat S x α A) T := by
  have hlam (y α) : lambdaMat S y α A = lambdaMat S (mkCoord (coordP y) 0) α A := by
    have hc (μ B) : chiGrad S y μ B = chiGrad S (mkCoord (coordP y) 0) μ B := by
      simp only [chiGrad_eq_pderiv_coordP, coordP_mkCoord]
    have hf : fpMatrix S y = fpMatrix S (mkCoord (coordP y) 0) := by ext μ ν; simp [hc]
    simp only [lambdaMat_def, fpMatrixInv_def, hf, hc]
  cases T with
  | inl T' =>
    rw [show (fun y ↦ projN S y (Sum.inl T') (Sum.inl A)) = fun y ↦
      projN S (mkCoord (coordP y) 0) (Sum.inl T') (Sum.inl A) from funext fun y ↦ by
        simp only [projN_inl_inl, coordP_mkCoord, hlam], Sum.elim_inl]
    exact pderiv_comp_coordP_inr p (fun Q ↦ projN S (mkCoord Q 0) (Sum.inl T') (Sum.inl A)) x
  | inr q =>
    simp only [Sum.elim_inr]
    have hKV (α) : DifferentiableAt ℝ (fun y ↦ killingV S α (coordV y) q) x :=
      ((contDiff_killingV S α q (m := 1)).comp contDiff_coordV).differentiable (by norm_num) x
    have hL (α) := diffAt_dom S hx (by norm_num) (contDiffOn_lambdaMat S α A)
    have hL0 (α) : pderiv (Sum.inr p) (fun y ↦ lambdaMat S y α A) x = 0 := by
      rw [show (fun y ↦ lambdaMat S y α A) = fun y ↦ lambdaMat S (mkCoord (coordP y) 0) α A from
        funext fun y ↦ hlam y α]
      exact pderiv_comp_coordP_inr p (fun Q ↦ lambdaMat S (mkCoord Q 0) α A) x
    rw [show (fun y ↦ projN S y (Sum.inr q) (Sum.inl A)) = fun y ↦
        -∑ α, killingV S α (coordV y) q * lambdaMat S y α A from funext fun y ↦
          projN_inr_inl S y q A,
      pderiv_neg, pderiv_sum Finset.univ (Sum.inr p) fun α _ ↦ (hKV α).fun_mul (hL α)]
    congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [pderiv_mul _ (hKV α) (hL α), pderiv_comp_coordV_inr p (fun f ↦ killingV S α f q) x,
      pderiv_killingV, hL0, mul_zero, add_zero]

/-! ### 1. Horizontal lift and left-invariant directional derivatives -/

/-- Directional derivative along $L_\alpha$ (`main.tex` line 473). -/
def leftField (α : Fin nG) (f : CoordSpace nP nV → G → ℝ) (x : CoordSpace nP nV) (a : G) : ℝ :=
  leftDeriv S.basis α (fun b ↦ f x b) a
/-- Defining formula for `leftField`. -/
theorem leftField_def (α : Fin nG) (f : CoordSpace nP nV → G → ℝ) (x : CoordSpace nP nV)
    (a : G) : leftField S α f x a = leftDeriv S.basis α (fun b ↦ f x b) a := by rw [leftField]
@[simp] theorem leftField_of_indep_group (α : Fin nG) (φ : CoordSpace nP nV → ℝ)
    (x : CoordSpace nP nV) (a : G) :
    leftField S α (fun y _ ↦ φ y) x a = 0 := by simp [leftField_def]
theorem leftField_const (α : Fin nG) (c : ℝ) (x : CoordSpace nP nV) (a : G) :
    leftField S α (fun _ _ ↦ c) x a = 0 := leftField_of_indep_group S α (fun _ ↦ c) x a
theorem leftField_add (α : Fin nG) {f g : CoordSpace nP nV → G → ℝ} {x : CoordSpace nP nV} {a : G}
    (hf : MDifferentiableAt I_G 𝓘(ℝ) (f x) a) (hg : MDifferentiableAt I_G 𝓘(ℝ) (g x) a) :
    leftField S α (fun y b ↦ f y b + g y b) x a = leftField S α f x a + leftField S α g x a :=
  leftDeriv_add S.basis α hf hg
theorem leftField_sub (α : Fin nG) {f g : CoordSpace nP nV → G → ℝ} {x : CoordSpace nP nV} {a : G}
    (hf : MDifferentiableAt I_G 𝓘(ℝ) (f x) a) (hg : MDifferentiableAt I_G 𝓘(ℝ) (g x) a) :
    leftField S α (fun y b ↦ f y b - g y b) x a = leftField S α f x a - leftField S α g x a :=
  leftDeriv_sub S.basis α hf hg
theorem leftField_neg (α : Fin nG) {f : CoordSpace nP nV → G → ℝ} {x : CoordSpace nP nV} {a : G}
    (hf : MDifferentiableAt I_G 𝓘(ℝ) (f x) a) :
    leftField S α (fun y b ↦ -f y b) x a = -leftField S α f x a := leftDeriv_neg S.basis α hf
theorem leftField_const_mul (α : Fin nG) (c : ℝ) {f : CoordSpace nP nV → G → ℝ}
    {x : CoordSpace nP nV} {a : G} (hf : MDifferentiableAt I_G 𝓘(ℝ) (f x) a) :
    leftField S α (fun y b ↦ c * f y b) x a = c * leftField S α f x a :=
  leftDeriv_const_mul S.basis α c hf
theorem leftField_coord_mul (α : Fin nG) (c : CoordSpace nP nV → ℝ) {f : CoordSpace nP nV → G → ℝ}
    {x : CoordSpace nP nV} {a : G} (hf : MDifferentiableAt I_G 𝓘(ℝ) (f x) a) :
    leftField S α (fun y b ↦ c y * f y b) x a = c x * leftField S α f x a :=
  leftDeriv_const_mul S.basis α (c x) hf
theorem leftField_mul (α : Fin nG) {f g : CoordSpace nP nV → G → ℝ} {x : CoordSpace nP nV} {a : G}
    (hf : MDifferentiableAt I_G 𝓘(ℝ) (f x) a) (hg : MDifferentiableAt I_G 𝓘(ℝ) (g x) a) :
    leftField S α (fun y b ↦ f y b * g y b) x a =
      leftField S α f x a * g x a + f x a * leftField S α g x a := leftDeriv_mul S.basis α hf hg
theorem leftField_sum {ι : Type*} (s : Finset ι) (α : Fin nG) {f : ι → CoordSpace nP nV → G → ℝ}
    {x : CoordSpace nP nV} {a : G} (hf : ∀ i ∈ s, MDifferentiableAt I_G 𝓘(ℝ) (f i x) a) :
    leftField S α (fun y b ↦ ∑ i ∈ s, f i y b) x a = ∑ i ∈ s, leftField S α (f i) x a := by
  simp_rw [leftField_def]; exact leftDeriv_sum s S.basis α (f := fun i b ↦ f i x b) hf

private def coordLiftDeriv (T : Idx nP nV) (f : CoordSpace nP nV → G → ℝ)
    (x : CoordSpace nP nV) (a : G) : ℝ :=
  pderiv T (fun y ↦ f y a) x - ∑ α, twistedMechConn S x a α T * leftField S α f x a

private lemma coordLiftDeriv_mul (T : Idx nP nV) {f g : CoordSpace nP nV → G → ℝ}
    {x : CoordSpace nP nV} {a : G} (hfC : DifferentiableAt ℝ (fun y ↦ f y a) x)
    (hgC : DifferentiableAt ℝ (fun y ↦ g y a) x) (hfG : MDifferentiableAt I_G 𝓘(ℝ) (f x) a)
    (hgG : MDifferentiableAt I_G 𝓘(ℝ) (g x) a) : coordLiftDeriv S T (fun y b ↦ f y b * g y b) x a
      = coordLiftDeriv S T f x a * g x a + f x a * coordLiftDeriv S T g x a := by
  simp only [coordLiftDeriv, pderiv_mul T hfC hgC, leftField_mul S _ hfG hgG, mul_add, sub_mul,
    mul_sub, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  simp_rw [mul_left_comm (twistedMechConn S x a _ T) (f x a), ← mul_assoc]; ring

private lemma coordLiftDeriv_sum {ι : Type*} (s : Finset ι) (T : Idx nP nV)
    {f : ι → CoordSpace nP nV → G → ℝ} {x : CoordSpace nP nV} {a : G}
    (hfC : ∀ i ∈ s, DifferentiableAt ℝ (fun y ↦ f i y a) x)
    (hfG : ∀ i ∈ s, MDifferentiableAt I_G 𝓘(ℝ) (f i x) a) : coordLiftDeriv S T
      (fun y b ↦ ∑ i ∈ s, f i y b) x a = ∑ i ∈ s, coordLiftDeriv S T (f i) x a := by
  simp only [coordLiftDeriv, pderiv_sum s T hfC]
  simp_rw [leftField_sum S s _ hfG, Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_comm

/-- Horizontal-lift directional derivative $H_{\tilde A} f(x, a)$ (`main.tex` lines 476–478). -/
def horizDeriv (A : Idx nP nV) (f : CoordSpace nP nV → G → ℝ) (x : CoordSpace nP nV) (a : G) :
    ℝ := ∑ T : Idx nP nV, projN S x T A *
  (pderiv T (fun y ↦ f y a) x - ∑ α, twistedMechConn S x a α T * leftField S α f x a)
private lemma horizDeriv_eq_sum_coordLiftDeriv (A : Idx nP nV) (f : CoordSpace nP nV → G → ℝ)
    (x : CoordSpace nP nV) (a : G) :
    horizDeriv S A f x a = ∑ T : Idx nP nV, projN S x T A * coordLiftDeriv S T f x a := rfl
/-- Defining formula for `horizDeriv`. -/
theorem horizDeriv_def (A : Idx nP nV) (f : CoordSpace nP nV → G → ℝ)
    (x : CoordSpace nP nV) (a : G) : horizDeriv S A f x a = ∑ T : Idx nP nV, projN S x T A *
      (pderiv T (fun y ↦ f y a) x - ∑ α, twistedMechConn S x a α T * leftField S α f x a) := by
  rw [horizDeriv]
/-- Horizontal derivative $H_A$ along a $\mathcal P$-index (`main.tex` line 476). -/
theorem horizDeriv_inl (A : Fin nP) (f : CoordSpace nP nV → G → ℝ) (x : CoordSpace nP nV)
    (a : G) : horizDeriv S (Sum.inl A) f x a = (∑ T : Fin nP, projN S x (Sum.inl T) (Sum.inl A) *
      (pderiv (Sum.inl T) (fun y ↦ f y a) x -
        ∑ α, twistedMechConn S x a α (Sum.inl T) * leftField S α f x a)) +
      (∑ p : Fin nV, projN S x (Sum.inr p) (Sum.inl A) *
        (pderiv (Sum.inr p) (fun y ↦ f y a) x -
          ∑ α, twistedMechConn S x a α (Sum.inr p) * leftField S α f x a)) := by
  rw [horizDeriv_def, Fintype.sum_sum_type]
/-- Horizontal derivative $H_p$ along a $\mathcal V$-index (`main.tex` line 478). -/
@[simp] theorem horizDeriv_inr (p : Fin nV) (f : CoordSpace nP nV → G → ℝ)
    (x : CoordSpace nP nV) (a : G) : horizDeriv S (Sum.inr p) f x a =
      pderiv (Sum.inr p) (fun y ↦ f y a) x -
        ∑ α, twistedMechConn S x a α (Sum.inr p) * leftField S α f x a := by
  rw [horizDeriv_def, Fintype.sum_sum_type]; simp [projN_inl_inr, projN_inr_inr]
theorem horizDeriv_of_indep_group (A : Idx nP nV) (φ : CoordSpace nP nV → ℝ)
    (x : CoordSpace nP nV) (a : G) :
    horizDeriv S A (fun y _ ↦ φ y) x a = ∑ T : Idx nP nV, projN S x T A * pderiv T φ x := by
  simp [horizDeriv_def]
@[simp] theorem horizDeriv_const (A : Idx nP nV) (c : ℝ) (x : CoordSpace nP nV) (a : G) :
    horizDeriv S A (fun _ _ ↦ c) x a = 0 := by simp [horizDeriv_def]
theorem horizDeriv_add (A : Idx nP nV) {f g : CoordSpace nP nV → G → ℝ} {x : CoordSpace nP nV}
    {a : G} (hfC : DifferentiableAt ℝ (fun y ↦ f y a) x)
    (hgC : DifferentiableAt ℝ (fun y ↦ g y a) x) (hfG : MDifferentiableAt I_G 𝓘(ℝ) (f x) a)
    (hgG : MDifferentiableAt I_G 𝓘(ℝ) (g x) a) : horizDeriv S A (fun y b ↦ f y b + g y b) x a =
      horizDeriv S A f x a + horizDeriv S A g x a := by
  simp only [horizDeriv_def, pderiv_add _ hfC hgC, leftField_add S _ hfG hgG]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_add, Finset.sum_add_distrib]; ring
theorem horizDeriv_sub (A : Idx nP nV) {f g : CoordSpace nP nV → G → ℝ} {x : CoordSpace nP nV}
    {a : G} (hfC : DifferentiableAt ℝ (fun y ↦ f y a) x)
    (hgC : DifferentiableAt ℝ (fun y ↦ g y a) x) (hfG : MDifferentiableAt I_G 𝓘(ℝ) (f x) a)
    (hgG : MDifferentiableAt I_G 𝓘(ℝ) (g x) a) : horizDeriv S A (fun y b ↦ f y b - g y b) x a =
      horizDeriv S A f x a - horizDeriv S A g x a := by
  simp only [horizDeriv_def, pderiv_sub _ hfC hgC, leftField_sub S _ hfG hgG]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_sub, Finset.sum_sub_distrib]; ring
theorem horizDeriv_neg (A : Idx nP nV) {f : CoordSpace nP nV → G → ℝ} {x : CoordSpace nP nV}
    {a : G} (hfG : MDifferentiableAt I_G 𝓘(ℝ) (f x) a) :
    horizDeriv S A (fun y b ↦ -f y b) x a = -horizDeriv S A f x a := by
  simp only [horizDeriv_def, pderiv_neg, leftField_neg S _ hfG]; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_neg, Finset.sum_neg_distrib]; ring
theorem horizDeriv_const_mul (A : Idx nP nV) (c : ℝ) {f : CoordSpace nP nV → G → ℝ}
    {x : CoordSpace nP nV} {a : G} (hfG : MDifferentiableAt I_G 𝓘(ℝ) (f x) a) :
    horizDeriv S A (fun y b ↦ c * f y b) x a = c * horizDeriv S A f x a := by
  simp only [horizDeriv_def, pderiv_const_mul, leftField_const_mul S _ c hfG]; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_left_comm _ c, ← Finset.mul_sum]; ring
theorem horizDeriv_mul (A : Idx nP nV) {f g : CoordSpace nP nV → G → ℝ} {x : CoordSpace nP nV}
    {a : G} (hfC : DifferentiableAt ℝ (fun y ↦ f y a) x)
    (hgC : DifferentiableAt ℝ (fun y ↦ g y a) x) (hfG : MDifferentiableAt I_G 𝓘(ℝ) (f x) a)
    (hgG : MDifferentiableAt I_G 𝓘(ℝ) (g x) a) : horizDeriv S A (fun y b ↦ f y b * g y b) x a =
      horizDeriv S A f x a * g x a + f x a * horizDeriv S A g x a := by
  simp only [horizDeriv_eq_sum_coordLiftDeriv, coordLiftDeriv_mul S _ hfC hgC hfG hgG,
    mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem horizDeriv_sum {ι : Type*} (s : Finset ι) (A : Idx nP nV)
    {f : ι → CoordSpace nP nV → G → ℝ} {x : CoordSpace nP nV} {a : G}
    (hfC : ∀ i ∈ s, DifferentiableAt ℝ (fun y ↦ f i y a) x)
    (hfG : ∀ i ∈ s, MDifferentiableAt I_G 𝓘(ℝ) (f i x) a) :
    horizDeriv S A (fun y b ↦ ∑ i ∈ s, f i y b) x a = ∑ i ∈ s, horizDeriv S A (f i) x a := by
  simp only [horizDeriv_eq_sum_coordLiftDeriv, coordLiftDeriv_sum S s _ hfC hfG, Finset.mul_sum]
  exact Finset.sum_comm
/-- Killing annihilation $\sum_{\tilde A} K^{\tilde A}_\gamma H_{\tilde A} f = 0$. -/
theorem sum_killingFull_horizDeriv_eq_zero {x : CoordSpace nP nV} (hx : x ∈ fullDomain S)
    (γ : Fin nG) (f : CoordSpace nP nV → G → ℝ) (a : G) :
    ∑ A, killingFull S γ x A * horizDeriv S A f x a = 0 := by
  simp_rw [horizDeriv_eq_sum_coordLiftDeriv, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun T _ ↦ ?_
  simp_rw [mul_left_comm (killingFull S γ x _) (projN S x T _), ← mul_assoc, ← Finset.sum_mul,
    projN_mul_killingFull S hx T γ, zero_mul]

/-- Full nonholonomic frame directional derivative `(H_{\tilde A}, L_\alpha)`. -/
def bundleDeriv : BundleIdx nP nV nG → (CoordSpace nP nV → G → ℝ) → CoordSpace nP nV → G → ℝ :=
  Sum.elim (fun A f x a ↦ horizDeriv S A f x a) (fun α f x a ↦ leftField S α f x a)
theorem bundleDeriv_def : bundleDeriv S =
    Sum.elim (fun A f x a ↦ horizDeriv S A f x a) (fun α f x a ↦ leftField S α f x a) := by
  rw [bundleDeriv]
@[simp] theorem bundleDeriv_inl (A : Idx nP nV) (f : CoordSpace nP nV → G → ℝ)
    (x : CoordSpace nP nV) (a : G) : bundleDeriv S (Sum.inl A) f x a = horizDeriv S A f x a := by
  rw [bundleDeriv, Sum.elim_inl]
@[simp] theorem bundleDeriv_inr (α : Fin nG) (f : CoordSpace nP nV → G → ℝ)
    (x : CoordSpace nP nV) (a : G) : bundleDeriv S (Sum.inr α) f x a = leftField S α f x a := by
  rw [bundleDeriv, Sum.elim_inr]

/-! ### 2. Mechanical connection and curvature identities -/

/-- Pairing $\sum_{\tilde P} \mathscr A^\mu_{\tilde P} K^{\tilde P}_\gamma = \delta^\mu_\gamma$.
-/
theorem sum_mechConn_mul_killingFull {x : CoordSpace nP nV} (hx : x ∈ fullDomain S)
    (μ γ : Fin nG) : ∑ P, mechConn S x μ P * killingFull S γ x P = if μ = γ then 1 else 0 := by
  have hO (ν : Fin nG) : (∑ P, ∑ R, orbitMetricInv S x μ ν * killingFull S ν x R *
      metricFull S x R P * killingFull S γ x P) = orbitMetricInv S x μ ν *
      orbitMetric S x ν γ := by
    rw [orbitMetric_eq_sum_killingFull]; simp_rw [Finset.mul_sum, ← mul_assoc]
    exact Finset.sum_comm
  rw [show (∑ P, mechConn S x μ P * killingFull S γ x P) =
      ∑ ν, orbitMetricInv S x μ ν * orbitMetric S x ν γ from by
    simp_rw [mechConn_def, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ ↦ hO ν]
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    congrFun (congrFun (orbitMetricInv_mul_orbitMetric S ((mem_fullDomain S x).mp hx)) μ) γ

/-- Pairing $\sum_{\tilde P} \tilde{\mathscr A}^\alpha_{\tilde P} K^{\tilde P}_\gamma =
\bar\rho^\alpha_\gamma$. -/
theorem sum_twistedMechConn_mul_killingFull {x : CoordSpace nP nV} (hx : x ∈ fullDomain S)
    (a : G) (α γ : Fin nG) :
    ∑ P, twistedMechConn S x a α P * killingFull S γ x P = adMatrixInv S.basis a α γ := by
  simp_rw [twistedMechConn_def, Finset.sum_mul]; rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_mechConn_mul_killingFull S hx]; simp

/-- Coordinate $C^3$ regularity of `twistedMechConn` on `fullDomain S`. -/
theorem contDiffOn_twistedMechConn_coord (a : G) (α : Fin nG) (P : Idx nP nV) :
    ContDiffOn ℝ 3 (fun x ↦ twistedMechConn S x a α P) (fullDomain S) := by
  rw [show (fun x ↦ twistedMechConn S x a α P) = fun x ↦ ∑ μ, adMatrixInv S.basis a α μ *
    mechConn S x μ P from funext fun x ↦ twistedMechConn_def S x a α P]
  exact ContDiffOn.sum fun μ _ ↦ contDiffOn_const.mul (contDiffOn_mechConn S μ P)

/-- Group $C^\infty$ regularity of `twistedMechConn` for fixed coordinate `x`. -/
theorem contMDiff_twistedMechConn (x : CoordSpace nP nV) (α : Fin nG) (P : Idx nP nV) :
    ContMDiff I_G 𝓘(ℝ) ∞ (fun a ↦ twistedMechConn S x a α P) := by
  rw [show (fun a ↦ twistedMechConn S x a α P) = fun a ↦ ∑ μ, adMatrixInv S.basis a α μ *
    mechConn S x μ P from funext fun a ↦ twistedMechConn_def S x a α P]
  exact ContMDiff.sum fun μ _ ↦ (contMDiff_adMatrixInv_entry S.basis α μ).mul contMDiff_const

/-- Joint $C^3$ regularity of `twistedMechConn` on `fullDomain S ×ˢ Set.univ`. -/
theorem contMDiffAt_twistedMechConn {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G)
    (α : Fin nG) (P : Idx nP nV) : ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 3
      (fun p : CoordSpace nP nV × G ↦ twistedMechConn S p.1 p.2 α P) (x, a) := by
  rw [show (fun p : CoordSpace nP nV × G ↦ twistedMechConn S p.1 p.2 α P) = fun p ↦
    ∑ μ, adMatrixInv S.basis p.2 α μ * mechConn S p.1 μ P from
      funext fun p ↦ twistedMechConn_def S p.1 p.2 α P]
  exact ContMDiffAt.sum (t := Finset.univ) fun μ _ ↦
    (contMDiffAt_prod_group (by norm_num) (contMDiff_adMatrixInv_entry S.basis α μ) x a).mul
      (contMDiffAt_prod_coord S (contDiffOn_mechConn S μ P) hx a)

private lemma leftDeriv_sum_adMatrixInv (a : G) (α β : Fin nG) (c : Fin nG → ℝ)
    (g : Fin nG → G → ℝ) (hg : ∀ σ, g σ a = ∑ μ, adMatrixInv S.basis a σ μ * c μ) :
    leftDeriv S.basis α (fun b ↦ ∑ μ, adMatrixInv S.basis b β μ * c μ) a =
      ∑ σ, structConst S.basis β σ α * g σ a := by
  have hm (μ) := (contMDiff_adMatrixInv_entry S.basis β μ).mdifferentiable (by simp) a
  rw [show (fun b ↦ ∑ μ, adMatrixInv S.basis b β μ * c μ) = fun b ↦
      ∑ μ, c μ * adMatrixInv S.basis b β μ from funext fun _ ↦ Finset.sum_congr rfl fun _ _ ↦
        mul_comm _ _,
    leftDeriv_sum Finset.univ S.basis α (f := fun μ b ↦ c μ * adMatrixInv S.basis b β μ)
      (fun μ _ ↦ mdifferentiableAt_const.mul (hm μ))]
  simp_rw [leftDeriv_const_mul S.basis α _ (hm _), leftDeriv_adMatrixInv, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [hg σ, Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ ↦ by ring

/-- Left-invariant derivative $L_\alpha \tilde{\mathscr A}^\beta_{\tilde T} =
\sum_\sigma c^\beta_{\sigma\alpha} \tilde{\mathscr A}^\sigma_{\tilde T}$. -/
theorem leftDeriv_twistedMechConn (x : CoordSpace nP nV) (a : G) (α β : Fin nG) (T : Idx nP nV) :
    leftDeriv S.basis α (fun b ↦ twistedMechConn S x b β T) a =
      ∑ σ, structConst S.basis β σ α * twistedMechConn S x a σ T := by
  rw [show (fun b ↦ twistedMechConn S x b β T) = fun b ↦ ∑ μ, adMatrixInv S.basis b β μ *
    mechConn S x μ T from funext fun b ↦ twistedMechConn_def S x b β T]
  exact leftDeriv_sum_adMatrixInv S a α β (fun μ ↦ mechConn S x μ T)
    (fun σ b ↦ twistedMechConn S x b σ T) (fun σ ↦ twistedMechConn_def S x a σ T)

/-- Factorized mechanical curvature $\tilde{\mathscr F}^\alpha_{\tilde S \tilde P}(x, a) =
\sum_\mu \bar\rho^\alpha_\mu(a) \mathscr F^\mu_{\tilde S \tilde P}(x)$ (`main.tex` line 504). -/
theorem twistedMechCurv_eq_sum_adMatrixInv_mechCurv {x : CoordSpace nP nV} (hx : x ∈ fullDomain S)
    (a : G) (α : Fin nG) (S_idx P : Idx nP nV) : twistedMechCurv S x a α S_idx P =
      ∑ μ, adMatrixInv S.basis a α μ * mechCurv S x μ S_idx P := by
  have hd (I Q) : pderiv I (fun y ↦ twistedMechConn S y a α Q) x =
      ∑ μ, adMatrixInv S.basis a α μ * pderiv I (fun y ↦ mechConn S y μ Q) x := by
    rw [show (fun y ↦ twistedMechConn S y a α Q) = fun y ↦ ∑ μ, adMatrixInv S.basis a α μ *
        mechConn S y μ Q from funext fun y ↦ twistedMechConn_def S y a α Q,
      pderiv_sum Finset.univ I fun μ _ ↦
        (diffAt_dom S hx (by norm_num) (contDiffOn_mechConn S μ Q)).const_mul _]
    exact Finset.sum_congr rfl fun μ _ ↦ pderiv_const_mul I _ _ x
  have hq : (∑ ν, ∑ σ, structConst S.basis α ν σ * twistedMechConn S x a ν S_idx *
        twistedMechConn S x a σ P) = ∑ γ, adMatrixInv S.basis a α γ *
      ∑ μ, ∑ τ, structConst S.basis γ μ τ * mechConn S x μ S_idx * mechConn S x τ P := by
    have hexp (ν σ) : structConst S.basis α ν σ * twistedMechConn S x a ν S_idx *
        twistedMechConn S x a σ P = ∑ μ, ∑ τ, adMatrixInv S.basis a ν μ *
          adMatrixInv S.basis a σ τ * structConst S.basis α ν σ *
          mechConn S x μ S_idx * mechConn S x τ P := by
      rw [twistedMechConn_def, twistedMechConn_def]; conv_lhs => arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hexp]; rw [sum_comm3]; conv_lhs => arg 2; ext μ; rw [sum_comm3]
    have h1 (μ τ) : (∑ ν, ∑ σ, adMatrixInv S.basis a ν μ * adMatrixInv S.basis a σ τ *
        structConst S.basis α ν σ * mechConn S x μ S_idx * mechConn S x τ P) =
        ∑ γ, adMatrixInv S.basis a α γ *
          (structConst S.basis γ μ τ * mechConn S x μ S_idx * mechConn S x τ P) := by
      simp_rw [← Finset.sum_mul]
      rw [sum_adMatrixInv_structConst, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [h1]; rw [sum_comm3]; simp_rw [Finset.mul_sum]
  rw [twistedMechCurv_def, hd S_idx P, hd P S_idx, hq]
  simp_rw [mechCurv_def, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- Coordinate $C^2$ regularity of `twistedMechCurv` on `fullDomain S`. -/
theorem contDiffOn_twistedMechCurv_coord (a : G) (α : Fin nG) (S_idx P : Idx nP nV) :
    ContDiffOn ℝ 2 (fun x ↦ twistedMechCurv S x a α S_idx P) (fullDomain S) :=
  (ContDiffOn.sum fun μ _ ↦ contDiffOn_const.mul (contDiffOn_mechCurv S μ S_idx P)).congr
    fun _ hx ↦ twistedMechCurv_eq_sum_adMatrixInv_mechCurv S hx a α S_idx P

/-- Group $C^\infty$ regularity of `twistedMechCurv` for fixed coordinate `x ∈ fullDomain S`. -/
theorem contMDiff_twistedMechCurv {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (α : Fin nG)
    (S_idx P : Idx nP nV) : ContMDiff I_G 𝓘(ℝ) ∞ (fun a ↦ twistedMechCurv S x a α S_idx P) := by
  rw [show (fun a ↦ twistedMechCurv S x a α S_idx P) = fun a ↦ ∑ μ, adMatrixInv S.basis a α μ *
    mechCurv S x μ S_idx P from funext fun a ↦
      twistedMechCurv_eq_sum_adMatrixInv_mechCurv S hx a α S_idx P]
  exact ContMDiff.sum fun μ _ ↦ (contMDiff_adMatrixInv_entry S.basis α μ).mul contMDiff_const

/-- Joint $C^2$ regularity of `twistedMechCurv` on `fullDomain S ×ˢ Set.univ`. -/
theorem contMDiffAt_twistedMechCurv {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G)
    (α : Fin nG) (S_idx P : Idx nP nV) :
    ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2
      (fun p : CoordSpace nP nV × G ↦ twistedMechCurv S p.1 p.2 α S_idx P) (x, a) := by
  refine (ContMDiffAt.sum (t := Finset.univ) fun μ _ ↦
    (contMDiffAt_prod_group (by norm_num) (contMDiff_adMatrixInv_entry S.basis α μ) x a).mul
      (contMDiffAt_prod_coord S (contDiffOn_mechCurv S μ S_idx P) hx a)).congr_of_eventuallyEq ?_
  filter_upwards [((isOpen_fullDomain S).prod isOpen_univ).mem_nhds ⟨hx, trivial⟩] with p hp
  exact twistedMechCurv_eq_sum_adMatrixInv_mechCurv S hp.1 p.2 α S_idx P

/-- Left-invariant derivative $L_\alpha \tilde{\mathscr F}^\beta_{\tilde S \tilde P} =
\sum_\sigma c^\beta_{\sigma\alpha} \tilde{\mathscr F}^\sigma_{\tilde S \tilde P}$. -/
theorem leftDeriv_twistedMechCurv {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G)
    (α β : Fin nG) (S_idx P : Idx nP nV) :
    leftDeriv S.basis α (fun b ↦ twistedMechCurv S x b β S_idx P) a =
      ∑ σ, structConst S.basis β σ α * twistedMechCurv S x a σ S_idx P := by
  rw [show (fun b ↦ twistedMechCurv S x b β S_idx P) = fun b ↦
    ∑ μ, adMatrixInv S.basis b β μ * mechCurv S x μ S_idx P from
      funext fun b ↦ twistedMechCurv_eq_sum_adMatrixInv_mechCurv S hx b β S_idx P]
  exact leftDeriv_sum_adMatrixInv S a α β (fun μ ↦ mechCurv S x μ S_idx P)
    (fun σ b ↦ twistedMechCurv S x b σ S_idx P)
    (fun σ ↦ twistedMechCurv_eq_sum_adMatrixInv_mechCurv S hx a σ S_idx P)

/-- Divergence of twisted mechanical curvature vanishes for unimodular Lie groups (`main.tex`
line 1652): $\sum_\alpha L_\alpha \tilde{\mathscr F}^\alpha_{\tilde S \tilde P} = 0$. -/
theorem sum_leftDeriv_twistedMechCurv_eq_zero [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) (S_idx P : Idx nP nV) :
    ∑ α, leftDeriv S.basis α (fun b ↦ twistedMechCurv S x b α S_idx P) a = 0 := by
  simp_rw [leftDeriv_twistedMechCurv S hx]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [← Finset.sum_mul, sum_structConst_diag_eq_zero, zero_mul]

/-! ### 3. Nonholonomic structure functions `frameStructConst` (`main.tex` lines 493–498) -/

/-- Nonholonomic structure functions $\mathbb C^{\mathscr E}_{\mathscr A \mathscr B}(x, a)$ of
the horizontal-lift basis $(H_A, H_p, L_\alpha)$ (`main.tex` lines 493–498). -/
def frameStructConst (x : CoordSpace nP nV) (a : G) (E A B : BundleIdx nP nV nG) : ℝ :=
  match E, A, B with
  | Sum.inl (Sum.inl T), Sum.inl (Sum.inl A'), Sum.inl (Sum.inl B') => ∑ γ : Fin nG, ∑ R : Fin nP,
      (lambdaMat S x γ A' * projN S x (Sum.inl R) (Sum.inl B') - lambdaMat S x γ B' *
        projN S x (Sum.inl R) (Sum.inl A')) *
        pderiv (Sum.inl R) (fun y ↦ killingFull S γ y (Sum.inl T)) x
  | Sum.inl (Sum.inr p), Sum.inl (Sum.inl A'), Sum.inl (Sum.inl B') =>
      -(∑ D : Fin nP, ∑ R : Fin nP, ∑ α : Fin nG, projN S x (Sum.inl D) (Sum.inl A') *
          projN S x (Sum.inl R) (Sum.inl B') * (pderiv (Sum.inl D) (fun y ↦ lambdaMat S y α R) x -
            pderiv (Sum.inl R) (fun y ↦ lambdaMat S y α D) x) * killingFull S α x (Sum.inr p)) -
        ∑ σ : Fin nG, ∑ α : Fin nG, ∑ β : Fin nG, structConst S.basis σ α β *
          lambdaMat S x β A' * lambdaMat S x α B' * killingFull S σ x (Sum.inr p)
  | Sum.inl (Sum.inr q), Sum.inl (Sum.inl A'), Sum.inl (Sum.inr p) => ∑ α : Fin nG,
      pderiv (Sum.inr p) (fun y ↦ killingFull S α y (Sum.inr q)) x * lambdaMat S x α A'
  | Sum.inl (Sum.inr q), Sum.inl (Sum.inr p), Sum.inl (Sum.inl B') => -∑ α : Fin nG,
      pderiv (Sum.inr p) (fun y ↦ killingFull S α y (Sum.inr q)) x * lambdaMat S x α B'
  | Sum.inr α, Sum.inl A', Sum.inl B' => -∑ S_idx : Idx nP nV, ∑ R_idx : Idx nP nV,
      projN S x S_idx A' * projN S x R_idx B' * twistedMechCurv S x a α S_idx R_idx
  | Sum.inr γ, Sum.inr α, Sum.inr β => structConst S.basis γ α β
  | _, _, _ => 0

/-- Defining formula for `frameStructConst`. -/
theorem frameStructConst_def (x : CoordSpace nP nV) (a : G) (E A B : BundleIdx nP nV nG) :
    frameStructConst S x a E A B = match E, A, B with
  | Sum.inl (Sum.inl T), Sum.inl (Sum.inl A'), Sum.inl (Sum.inl B') => ∑ γ : Fin nG, ∑ R : Fin nP,
      (lambdaMat S x γ A' * projN S x (Sum.inl R) (Sum.inl B') - lambdaMat S x γ B' *
        projN S x (Sum.inl R) (Sum.inl A')) *
        pderiv (Sum.inl R) (fun y ↦ killingFull S γ y (Sum.inl T)) x
  | Sum.inl (Sum.inr p), Sum.inl (Sum.inl A'), Sum.inl (Sum.inl B') =>
      -(∑ D : Fin nP, ∑ R : Fin nP, ∑ α : Fin nG, projN S x (Sum.inl D) (Sum.inl A') *
          projN S x (Sum.inl R) (Sum.inl B') * (pderiv (Sum.inl D) (fun y ↦ lambdaMat S y α R) x -
            pderiv (Sum.inl R) (fun y ↦ lambdaMat S y α D) x) * killingFull S α x (Sum.inr p)) -
        ∑ σ : Fin nG, ∑ α : Fin nG, ∑ β : Fin nG, structConst S.basis σ α β *
          lambdaMat S x β A' * lambdaMat S x α B' * killingFull S σ x (Sum.inr p)
  | Sum.inl (Sum.inr q), Sum.inl (Sum.inl A'), Sum.inl (Sum.inr p) => ∑ α : Fin nG,
      pderiv (Sum.inr p) (fun y ↦ killingFull S α y (Sum.inr q)) x * lambdaMat S x α A'
  | Sum.inl (Sum.inr q), Sum.inl (Sum.inr p), Sum.inl (Sum.inl B') => -∑ α : Fin nG,
      pderiv (Sum.inr p) (fun y ↦ killingFull S α y (Sum.inr q)) x * lambdaMat S x α B'
  | Sum.inr α, Sum.inl A', Sum.inl B' => -∑ S_idx : Idx nP nV, ∑ R_idx : Idx nP nV,
      projN S x S_idx A' * projN S x R_idx B' * twistedMechCurv S x a α S_idx R_idx
  | Sum.inr γ, Sum.inr α, Sum.inr β => structConst S.basis γ α β
  | _, _, _ => 0 := by
  rcases E with (T | p) | γ <;> rcases A with (A' | r) | α <;> rcases B with (B' | s) | β <;> rfl

@[simp] theorem frameStructConst_inl_left (x : CoordSpace nP nV) (a : G) (E A : Idx nP nV)
    (β : Fin nG) : frameStructConst S x a (Sum.inl E) (Sum.inl A) (Sum.inr β) = 0 := by
  rcases E with T | p <;> rcases A with A' | r <;> rfl
@[simp] theorem frameStructConst_inl_right (x : CoordSpace nP nV) (a : G) (E : Idx nP nV)
    (α : Fin nG) (B : Idx nP nV) : frameStructConst S x a (Sum.inl E) (Sum.inr α) (Sum.inl B) = 0
    := by rcases E with T | p <;> rfl
@[simp] theorem frameStructConst_inl_grp (x : CoordSpace nP nV) (a : G) (E : Idx nP nV)
    (α β : Fin nG) : frameStructConst S x a (Sum.inl E) (Sum.inr α) (Sum.inr β) = 0 := by
  rcases E with T | p <;> rfl
@[simp] theorem frameStructConst_inr_inl_inr_grp (x : CoordSpace nP nV) (a : G) (α : Fin nG)
    (A : Idx nP nV) (β : Fin nG) : frameStructConst S x a (Sum.inr α) (Sum.inl A) (Sum.inr β) = 0
    := by rfl
@[simp] theorem frameStructConst_inr_grp_inl (x : CoordSpace nP nV) (a : G) (α β : Fin nG)
    (B : Idx nP nV) : frameStructConst S x a (Sum.inr α) (Sum.inr β) (Sum.inl B) = 0 := by rfl
@[simp] theorem frameStructConst_inl_inl_inl_inr (x : CoordSpace nP nV) (a : G) (T A' : Fin nP)
    (p : Fin nV) : frameStructConst S x a (Sum.inl (Sum.inl T)) (Sum.inl (Sum.inl A'))
      (Sum.inl (Sum.inr p)) = 0 := by rfl
@[simp] theorem frameStructConst_inl_inl_inr_inl (x : CoordSpace nP nV) (a : G) (T : Fin nP)
    (p : Fin nV) (B' : Fin nP) :
    frameStructConst S x a (Sum.inl (Sum.inl T)) (Sum.inl (Sum.inr p))
      (Sum.inl (Sum.inl B')) = 0 := by rfl
@[simp] theorem frameStructConst_inl_inl_inr_inr (x : CoordSpace nP nV) (a : G) (T : Fin nP)
    (p q : Fin nV) : frameStructConst S x a (Sum.inl (Sum.inl T)) (Sum.inl (Sum.inr p))
      (Sum.inl (Sum.inr q)) = 0 := by rfl
@[simp] theorem frameStructConst_inl_inr_inr_inr (x : CoordSpace nP nV) (a : G) (q p r : Fin nV) :
    frameStructConst S x a (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inr p)) (Sum.inl (Sum.inr r)) = 0
    := by rfl

/-- Structure function $\mathbb C^T_{AB}$ (`main.tex` line 493). -/
theorem frameStructConst_inl_inl_inl_inl (x : CoordSpace nP nV) (a : G) (T A' B' : Fin nP) :
    frameStructConst S x a (Sum.inl (Sum.inl T)) (Sum.inl (Sum.inl A')) (Sum.inl (Sum.inl B')) =
      ∑ γ : Fin nG, ∑ R : Fin nP, (lambdaMat S x γ A' * projN S x (Sum.inl R) (Sum.inl B') -
        lambdaMat S x γ B' * projN S x (Sum.inl R) (Sum.inl A')) *
        pderiv (Sum.inl R) (fun y ↦ killingFull S γ y (Sum.inl T)) x := by rfl

/-- Structure function $\mathbb C^p_{AB}$ (`main.tex` line 494). -/
theorem frameStructConst_inl_inr_inl_inl (x : CoordSpace nP nV) (a : G) (p : Fin nV)
    (A' B' : Fin nP) :
    frameStructConst S x a (Sum.inl (Sum.inr p)) (Sum.inl (Sum.inl A')) (Sum.inl (Sum.inl B')) =
      -(∑ D : Fin nP, ∑ R : Fin nP, ∑ α : Fin nG, projN S x (Sum.inl D) (Sum.inl A') *
          projN S x (Sum.inl R) (Sum.inl B') * (pderiv (Sum.inl D) (fun y ↦ lambdaMat S y α R) x -
            pderiv (Sum.inl R) (fun y ↦ lambdaMat S y α D) x) * killingFull S α x (Sum.inr p)) -
        ∑ σ : Fin nG, ∑ α : Fin nG, ∑ β : Fin nG, structConst S.basis σ α β *
          lambdaMat S x β A' * lambdaMat S x α B' * killingFull S σ x (Sum.inr p) := by rfl

private lemma sum_projN_inl_mul_pderiv_lambdaMat_skew_eq_zero {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (α : Fin nG) (A' B' : Fin nP) :
    ∑ D : Fin nP, ∑ R : Fin nP, projN S x (Sum.inl D) (Sum.inl A') *
      projN S x (Sum.inl R) (Sum.inl B') * (pderiv (Sum.inl D) (fun y ↦ lambdaMat S y α R) x -
        pderiv (Sum.inl R) (fun y ↦ lambdaMat S y α D) x) = 0 := by
  have hF (μ) := diffAt_dom S hx (by norm_num) (contDiffOn_fpMatrixInv_entry S α μ)
  have hC (μ Q) := diffAt_dom S hx (by norm_num) (contDiffOn_chiGrad S μ Q)
  have hchi (μ D R) : pderiv (Sum.inl D) (fun y ↦ chiGrad S y μ R) x =
      pderiv (Sum.inl R) (fun y ↦ chiGrad S y μ D) x := by
    have hc : ContDiffAt ℝ 2 (fun z ↦ S.chi (coordP z) μ) x :=
      (((S.contDiffOn_chi μ).comp contDiff_coordP.contDiffOn fun _ h ↦
        (mem_fullDomain S _).mp h).contDiffAt ((isOpen_fullDomain S).mem_nhds hx)).of_le
        (by norm_num)
    simp_rw [show ∀ Q, (fun y ↦ chiGrad S y μ Q) = pderiv (Sum.inl Q) (fun z ↦ S.chi (coordP z) μ)
      from fun Q ↦ funext fun _ ↦ chiGrad_def ..]; exact pderiv_comm (Sum.inl D) (Sum.inl R) hc
  have hlam (D R) : pderiv (Sum.inl D) (fun y ↦ lambdaMat S y α R) x =
      ∑ μ, (pderiv (Sum.inl D) (fun y ↦ fpMatrixInv S y α μ) x * chiGrad S x μ R +
        fpMatrixInv S x α μ * pderiv (Sum.inl D) (fun y ↦ chiGrad S y μ R) x) := by
    rw [show (fun y ↦ lambdaMat S y α R) = fun y ↦ ∑ μ, fpMatrixInv S y α μ * chiGrad S y μ R
        from funext fun y ↦ lambdaMat_def S y α R,
      pderiv_sum Finset.univ _ fun μ _ ↦ (hF μ).fun_mul (hC μ R)]
    exact Finset.sum_congr rfl fun μ _ ↦ pderiv_mul _ (hF μ) (hC μ R)
  have hpart (X Y : Fin nP) : (∑ D, ∑ R, projN S x (Sum.inl D) (Sum.inl X) *
        projN S x (Sum.inl R) (Sum.inl Y) * pderiv (Sum.inl D) (fun y ↦ lambdaMat S y α R) x) =
      ∑ D, ∑ R, ∑ μ, projN S x (Sum.inl D) (Sum.inl X) * projN S x (Sum.inl R) (Sum.inl Y) *
        (fpMatrixInv S x α μ * pderiv (Sum.inl D) (fun y ↦ chiGrad S y μ R) x) := by
    simp_rw [hlam, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    have h0 : (∑ D, ∑ R, ∑ μ, projN S x (Sum.inl D) (Sum.inl X) * projN S x (Sum.inl R)
        (Sum.inl Y) * (pderiv (Sum.inl D) (fun y ↦ fpMatrixInv S y α μ) x * chiGrad S x μ R)) =
        0 := by
      rw [sum_comm3]; refine Finset.sum_eq_zero fun μ _ ↦ Finset.sum_eq_zero fun D _ ↦ ?_
      simp_rw [show ∀ R, projN S x (Sum.inl D) (Sum.inl X) * projN S x (Sum.inl R) (Sum.inl Y) *
          (pderiv (Sum.inl D) (fun y ↦ fpMatrixInv S y α μ) x * chiGrad S x μ R) =
          (projN S x (Sum.inl D) (Sum.inl X) * pderiv (Sum.inl D) (fun y ↦ fpMatrixInv S y α μ)
            x) * (chiGrad S x μ R * projN S x (Sum.inl R) (Sum.inl Y)) from fun _ ↦ by ring,
        ← Finset.mul_sum, sum_chiGrad_mul_projN_P S hx μ Y, mul_zero]
    rw [h0, zero_add]
  simp_rw [mul_sub, Finset.sum_sub_distrib, hpart A' B']
  conv_lhs =>
    arg 2; rw [Finset.sum_comm]; arg 2; ext R; arg 2; ext D
    rw [mul_comm (projN S x (Sum.inl D) (Sum.inl A')) _]
  rw [hpart B' A', Finset.sum_comm]; simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun D _ ↦ Finset.sum_eq_zero fun R _ ↦ Finset.sum_eq_zero fun μ _ ↦ ?_
  rw [hchi μ D R]; ring

/-- Vanishing of the first term in $\mathbb C^p_{AB}$. -/
theorem first_term_frameStructConst_inr_inl_inl_eq_zero {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (p : Fin nV) (A' B' : Fin nP) :
    ∑ D : Fin nP, ∑ R : Fin nP, ∑ α : Fin nG, projN S x (Sum.inl D) (Sum.inl A') *
      projN S x (Sum.inl R) (Sum.inl B') * (pderiv (Sum.inl D) (fun y ↦ lambdaMat S y α R) x -
        pderiv (Sum.inl R) (fun y ↦ lambdaMat S y α D) x) *
      killingFull S α x (Sum.inr p) = 0 := by
  rw [sum_comm3]; refine Finset.sum_eq_zero fun α _ ↦ ?_
  simp_rw [← Finset.sum_mul, sum_projN_inl_mul_pderiv_lambdaMat_skew_eq_zero S hx α A' B',
    zero_mul]

/-- Simplified form of $\mathbb C^p_{AB}$ on `fullDomain S`. -/
theorem frameStructConst_inl_inr_inl_inl_on_domain {x : CoordSpace nP nV} (hx : x ∈ fullDomain S)
    (a : G) (p : Fin nV) (A' B' : Fin nP) :
    frameStructConst S x a (Sum.inl (Sum.inr p)) (Sum.inl (Sum.inl A')) (Sum.inl (Sum.inl B')) =
      -∑ σ : Fin nG, ∑ α : Fin nG, ∑ β : Fin nG, structConst S.basis σ α β *
        lambdaMat S x β A' * lambdaMat S x α B' * killingFull S σ x (Sum.inr p) := by
  rw [frameStructConst_inl_inr_inl_inl,
    first_term_frameStructConst_inr_inl_inl_eq_zero S hx p A' B', neg_zero, zero_sub]

/-- Structure function $\mathbb C^q_{Ap}$ (`main.tex` line 496). -/
theorem frameStructConst_inl_inr_inl_inr (x : CoordSpace nP nV) (a : G) (q : Fin nV)
    (A' : Fin nP) (p : Fin nV) :
    frameStructConst S x a (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inl A')) (Sum.inl (Sum.inr p)) =
      ∑ α : Fin nG, pderiv (Sum.inr p) (fun y ↦ killingFull S α y (Sum.inr q)) x *
        lambdaMat S x α A' := by rfl

/-- Generator representation
$\mathbb C^q_{Ap} = \sum_\alpha (\bar J_\alpha)^q_p \Lambda^\alpha_A$ (`main.tex` line 496). -/
theorem frameStructConst_inl_inr_inl_inr_eq_repGenV (x : CoordSpace nP nV) (a : G) (q : Fin nV)
    (A' : Fin nP) (p : Fin nV) :
    frameStructConst S x a (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inl A')) (Sum.inl (Sum.inr p)) =
      ∑ α : Fin nG, S.repGenV α q p * lambdaMat S x α A' := by
  rw [frameStructConst_inl_inr_inl_inr]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [pderiv_killingFull_inr_inr_eq]

/-- Structure function $\mathbb C^q_{pB} = -\mathbb C^q_{Bp}$ (`main.tex` line 506). -/
theorem frameStructConst_inl_inr_inr_inl (x : CoordSpace nP nV) (a : G) (q p : Fin nV)
    (B' : Fin nP) :
    frameStructConst S x a (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inr p)) (Sum.inl (Sum.inl B')) =
      -∑ α : Fin nG, pderiv (Sum.inr p) (fun y ↦ killingFull S α y (Sum.inr q)) x *
        lambdaMat S x α B' := by rfl

/-- Generator representation
$\mathbb C^q_{pB} = -\sum_\alpha (\bar J_\alpha)^q_p \Lambda^\alpha_B$. -/
theorem frameStructConst_inl_inr_inr_inl_eq_repGenV (x : CoordSpace nP nV) (a : G) (q p : Fin nV)
    (B' : Fin nP) :
    frameStructConst S x a (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inr p)) (Sum.inl (Sum.inl B')) =
      -∑ α : Fin nG, S.repGenV α q p * lambdaMat S x α B' := by
  rw [frameStructConst_inl_inr_inr_inl]; congr 1
  exact Finset.sum_congr rfl fun α _ ↦ by rw [pderiv_killingFull_inr_inr_eq]

/-- Horizontal–horizontal vertical structure function $\mathbb C^\alpha_{\tilde A \tilde B}$. -/
theorem frameStructConst_inr_inl_inl (x : CoordSpace nP nV) (a : G) (α : Fin nG)
    (A' B' : Idx nP nV) : frameStructConst S x a (Sum.inr α) (Sum.inl A') (Sum.inl B') =
      -∑ S_idx : Idx nP nV, ∑ R_idx : Idx nP nV,
        projN S x S_idx A' * projN S x R_idx B' * twistedMechCurv S x a α S_idx R_idx := by rfl

private lemma frameStructConst_inr_inl_inl_antisymm (x : CoordSpace nP nV) (a : G) (γ : Fin nG)
    (U V : Idx nP nV) : frameStructConst S x a (Sum.inr γ) (Sum.inl U) (Sum.inl V) =
      -frameStructConst S x a (Sum.inr γ) (Sum.inl V) (Sum.inl U) := by
  rw [frameStructConst_inr_inl_inl, frameStructConst_inr_inl_inl, Finset.sum_comm]; congr 1
  simp_rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun R _ ↦ Finset.sum_congr rfl fun S' _ ↦ by
    rw [twistedMechCurv_antisymm S x a γ S' R]; ring

/-- Expanded form of $\mathbb C^\alpha_{AB}$ matching `main.tex` line 495. -/
theorem frameStructConst_inr_inl_inl_expanded (x : CoordSpace nP nV) (a : G) (α : Fin nG)
    (A' B' : Fin nP) :
    frameStructConst S x a (Sum.inr α) (Sum.inl (Sum.inl A')) (Sum.inl (Sum.inl B')) =
      -∑ S_idx : Fin nP, ∑ P_idx : Fin nP, projN S x (Sum.inl S_idx) (Sum.inl A') *
          projN S x (Sum.inl P_idx) (Sum.inl B') *
          twistedMechCurv S x a α (Sum.inl S_idx) (Sum.inl P_idx) -
      ∑ E_idx : Fin nP, ∑ p : Fin nV, (projN S x (Sum.inl E_idx) (Sum.inl A') *
          projN S x (Sum.inr p) (Sum.inl B') - projN S x (Sum.inl E_idx) (Sum.inl B') *
          projN S x (Sum.inr p) (Sum.inl A')) *
          twistedMechCurv S x a α (Sum.inl E_idx) (Sum.inr p) +
      ∑ b : Fin nV, ∑ p : Fin nV, projN S x (Sum.inr b) (Sum.inl A') *
        projN S x (Sum.inr p) (Sum.inl B') * twistedMechCurv S x a α (Sum.inr p) (Sum.inr b) := by
  rw [frameStructConst_inr_inl_inl, Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  conv_lhs =>
    arg 1; arg 2; arg 1; rw [Finset.sum_comm]; arg 2; ext E; arg 2; ext p
    rw [twistedMechCurv_antisymm S x a α (Sum.inr p) (Sum.inl E)]
  conv_lhs =>
    arg 1; arg 2; arg 2; arg 2; ext b; arg 2; ext p
    rw [twistedMechCurv_antisymm S x a α (Sum.inr b) (Sum.inr p)]
  simp_rw [mul_neg, Finset.sum_neg_distrib, sub_mul, Finset.sum_sub_distrib]
  simp only [neg_add, neg_neg, sub_eq_add_neg, add_assoc]; congr 2
  exact congr_arg₂ (· + ·)
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring) rfl

/-- Structure function $\mathbb C^\alpha_{Ap}$ (`main.tex` line 497). -/
theorem frameStructConst_inr_inl_inl_inr (x : CoordSpace nP nV) (a : G) (α : Fin nG)
    (A' : Fin nP) (p : Fin nV) :
    frameStructConst S x a (Sum.inr α) (Sum.inl (Sum.inl A')) (Sum.inl (Sum.inr p)) =
      -∑ E : Fin nP,
          projN S x (Sum.inl E) (Sum.inl A') * twistedMechCurv S x a α (Sum.inl E) (Sum.inr p) -
        ∑ q : Fin nV, projN S x (Sum.inr q) (Sum.inl A') *
          twistedMechCurv S x a α (Sum.inr q) (Sum.inr p) := by
  rw [frameStructConst_inr_inl_inl, Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type]; simp [projN_inl_inr, projN_inr_inr]; ring

/-- Structure function $\mathbb C^\alpha_{pB} = -\mathbb C^\alpha_{Bp}$. -/
theorem frameStructConst_inr_inl_inr_inl (x : CoordSpace nP nV) (a : G) (α : Fin nG)
    (p : Fin nV) (B' : Fin nP) :
    frameStructConst S x a (Sum.inr α) (Sum.inl (Sum.inr p)) (Sum.inl (Sum.inl B')) =
      ∑ E : Fin nP,
          projN S x (Sum.inl E) (Sum.inl B') * twistedMechCurv S x a α (Sum.inl E) (Sum.inr p) +
        ∑ q : Fin nV, projN S x (Sum.inr q) (Sum.inl B') *
          twistedMechCurv S x a α (Sum.inr q) (Sum.inr p) := by
  rw [frameStructConst_inr_inl_inl_antisymm, frameStructConst_inr_inl_inl_inr]; ring

/-- Structure function $\mathbb C^\alpha_{pq} = -\tilde{\mathscr F}^\alpha_{pq}$
(`main.tex` line 497). -/
@[simp] theorem frameStructConst_inr_inl_inr_inr (x : CoordSpace nP nV) (a : G) (α : Fin nG)
    (p q : Fin nV) : frameStructConst S x a (Sum.inr α) (Sum.inl (Sum.inr p))
      (Sum.inl (Sum.inr q)) = -twistedMechCurv S x a α (Sum.inr p) (Sum.inr q) := by
  rw [frameStructConst_inr_inl_inl, Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type]; simp [projN_inl_inr, projN_inr_inr]

/-- Vertical structure function $\mathbb C^\gamma_{\alpha\beta} = c^\gamma_{\alpha\beta}$. -/
@[simp] theorem frameStructConst_inr_inr_inr (x : CoordSpace nP nV) (a : G) (γ α β : Fin nG) :
    frameStructConst S x a (Sum.inr γ) (Sum.inr α) (Sum.inr β) =
      structConst S.basis γ α β := by rfl

/-- Antisymmetry $\mathbb C^{\mathscr E}_{\mathscr A \mathscr B} =
-\mathbb C^{\mathscr E}_{\mathscr B \mathscr A}$. -/
theorem frameStructConst_antisymm (x : CoordSpace nP nV) (a : G) (E A B : BundleIdx nP nV nG) :
    frameStructConst S x a E A B = -frameStructConst S x a E B A := by
  rcases E with (T | p) | γ <;> rcases A with (A' | r) | α <;> rcases B with (B' | s) | β <;>
    try (simp; done)
  all_goals try exact frameStructConst_inr_inl_inl_antisymm S x a _ _ _
  · rw [frameStructConst_inl_inl_inl_inl, frameStructConst_inl_inl_inl_inl]
    simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [frameStructConst_inl_inr_inl_inl, frameStructConst_inl_inr_inl_inl]
    conv_lhs => arg 1; arg 1; rw [Finset.sum_comm]
    conv_lhs => arg 2; arg 2; ext σ; rw [Finset.sum_comm]
    simp only [sub_eq_add_neg, neg_add, neg_neg]; congr 1
    · simp_rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp_rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun σ _ ↦
        Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
          rw [structConst_antisymm S.basis σ α β]; ring
  · rw [frameStructConst_inl_inr_inl_inr, frameStructConst_inl_inr_inr_inl, neg_neg]
  · rw [frameStructConst_inl_inr_inr_inl, frameStructConst_inl_inr_inl_inr]
  · rw [frameStructConst_inr_inr_inr, frameStructConst_inr_inr_inr]
    exact structConst_antisymm S.basis γ α β

/-- Diagonal vanishing of `frameStructConst`. -/
@[simp] theorem frameStructConst_self (x : CoordSpace nP nV) (a : G)
    (E A : BundleIdx nP nV nG) : frameStructConst S x a E A A = 0 := by
  have h := frameStructConst_antisymm S x a E A A; linarith

/-! ### 4. Mixed Schwarz symmetry, all six commutators, and tensor regularity -/

omit [FiniteDimensional ℝ E_G] in
private lemma contMDiffAt_pderiv_coord {f : CoordSpace nP nV → G → ℝ} {x : CoordSpace nP nV}
    {a : G} (T : Idx nP nV)
    (hf : ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2 (Function.uncurry f) (x, a)) :
    ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 1
      (fun p : CoordSpace nP nV × G ↦ pderiv T (fun y ↦ f y p.2) p.1) (x, a) := by
  let _ : IsManifold I_G 2 G := IsManifold.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)
  let _ : IsManifold (I_G.prod 𝓘(ℝ, CoordSpace nP nV)) 2 (G × CoordSpace nP nV) := inferInstance
  let g : G × CoordSpace nP nV → ℝ := fun q ↦ f q.2 q.1
  let W : Set (G × CoordSpace nP nV) :=
    {q | ContMDiffAt (I_G.prod 𝓘(ℝ, CoordSpace nP nV)) 𝓘(ℝ) 2 g q}
  have hWo : IsOpen W := TauCeti.isOpen_setOfPred_contMDiffAt (by norm_num : (2 : WithTop ℕ∞) ≠ ∞)
  have hV : ContMDiff 𝓘(ℝ, CoordSpace nP nV) 𝓘(ℝ, CoordSpace nP nV).tangent 1
      (fun z : CoordSpace nP nV ↦ (⟨z, (Pi.single T (1 : ℝ) :
        TangentSpace 𝓘(ℝ, CoordSpace nP nV) z)⟩ :
        TangentBundle 𝓘(ℝ, CoordSpace nP nV) (CoordSpace nP nV))) :=
    (contMDiff_vectorSpace_iff_contDiff
      (V := fun _ : CoordSpace nP nV ↦ Pi.single T (1 : ℝ))).2 contDiff_const
  have hfW : ContMDiffOn (I_G.prod 𝓘(ℝ, CoordSpace nP nV)) 𝓘(ℝ) 2 g W := fun _ h ↦
    h.contMDiffWithinAt
  have hderiv := ContMDiffOn.contMDiffOn_mvfderiv_snd_apply hfW hWo
    (hV.comp contMDiff_snd).contMDiffOn (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hgAt := hf.comp_of_eq (x := (a, x)) (contMDiffAt_snd.prodMk contMDiffAt_fst) rfl
  exact ((hderiv.contMDiffAt (hWo.mem_nhds hgAt)).comp_of_eq (x := (x, a))
    (contMDiffAt_snd.prodMk contMDiffAt_fst) rfl).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by
        dsimp only [Function.comp_apply, g]; rw [pderiv_def, mvfderiv_eq_fderiv]; rfl)

private lemma contMDiffAt_leftField {f : CoordSpace nP nV → G → ℝ} {x : CoordSpace nP nV} {a : G}
    (α : Fin nG)
    (hf : ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2 (Function.uncurry f) (x, a)) :
    ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 1
      (fun p : CoordSpace nP nV × G ↦ leftField S α f p.1 p.2) (x, a) := by
  let _ : IsManifold I_G 2 G := IsManifold.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)
  let _ : IsManifold (𝓘(ℝ, CoordSpace nP nV).prod I_G) 2 (CoordSpace nP nV × G) := inferInstance
  let W : Set (CoordSpace nP nV × G) :=
    {q | ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2 (Function.uncurry f) q}
  have hWo : IsOpen W := TauCeti.isOpen_setOfPred_contMDiffAt (by norm_num : (2 : WithTop ℕ∞) ≠ ∞)
  have hA : ContMDiffOn (𝓘(ℝ, CoordSpace nP nV).prod I_G) I_G.tangent 1 (fun q ↦
      (⟨q.2, mulInvariantVectorField (I := I_G) (S.basis α) q.2⟩ : TangentBundle I_G G)) W :=
    (((contMDiff_mulInvariantVectorField_infty (I := I_G) (S.basis α)).of_le
      (by norm_num)).comp contMDiff_snd).contMDiffOn
  have hfW : ContMDiffOn (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2 (Function.uncurry f) W :=
    fun _ hq ↦ hq.contMDiffWithinAt
  have hderiv := ContMDiffOn.contMDiffOn_mvfderiv_snd_apply hfW hWo hA
    (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  exact (hderiv.contMDiffAt (hWo.mem_nhds hf)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ by dsimp only; rw [leftField_def, leftDeriv_def]; rfl)

private lemma mdiffAt_coordLiftDeriv_of_prod {f : CoordSpace nP nV → G → ℝ}
    {x : CoordSpace nP nV} {a : G} (T : Idx nP nV)
    (hf : ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2 (Function.uncurry f) (x, a)) :
    MDifferentiableAt I_G 𝓘(ℝ) (fun b ↦ coordLiftDeriv S T f x b) a :=
  (mdiffAt_of_prod (by norm_num) (contMDiffAt_pderiv_coord T hf)).sub <|
    mdiffAt_sum Finset.univ fun α _ ↦
      ((contMDiff_twistedMechConn S x α T).mdifferentiable (by simp) a).mul
        (mdiffAt_of_prod (by norm_num) (contMDiffAt_leftField S α hf))

private lemma diffAt_coordLiftDeriv_of_prod {f : CoordSpace nP nV → G → ℝ}
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) {a : G} (T : Idx nP nV)
    (hf : ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2 (Function.uncurry f) (x, a)) :
    DifferentiableAt ℝ (fun y ↦ coordLiftDeriv S T f y a) x :=
  diffAt_of_prod (by norm_num) <| (contMDiffAt_pderiv_coord T hf).sub
    (ContMDiffAt.sum (t := Finset.univ) fun α _ ↦
      ((contMDiffAt_twistedMechConn S hx a α T).of_le (by norm_num)).mul
        (contMDiffAt_leftField S α hf))

private lemma horizDeriv_inr_eq (p : Fin nV) (f : CoordSpace nP nV → G → ℝ) :
    horizDeriv S (Sum.inr p) f = coordLiftDeriv S (Sum.inr p) f := funext₂ fun y b ↦
  horizDeriv_inr S p f y b

/-- Mixed Schwarz symmetry between left-invariant derivatives and coordinate partial derivatives
for jointly $C^2$ functions (`main.tex` line 488). -/
theorem leftDeriv_pderiv_comm (α : Fin nG) (T : Idx nP nV) {f : CoordSpace nP nV → G → ℝ}
    {x : CoordSpace nP nV} {a : G}
    (hf : ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2 (Function.uncurry f) (x, a)) :
    leftDeriv S.basis α (fun b ↦ pderiv T (fun y ↦ f y b) x) a =
      pderiv T (fun y ↦ leftDeriv S.basis α (fun b ↦ f y b) a) x := by
  let _ : CompleteSpace E_G := FiniteDimensional.completeSpace ℝ E_G
  let _ : T2Space G := I_G.t2Space_of_lieGroup ∞
  let γ : ℝ → G := fun t ↦ a * mulInvariantExp (I := I_G) (G := G) (t • S.basis α)
  let F : CoordSpace nP nV × ℝ → ℝ := fun p ↦ f p.1 (γ p.2)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I_G ∞ γ :=
    contMDiff_const.mul (contMDiff_mulInvariantExp_smul (I := I_G) (G := G) (S.basis α))
  have hF : ContDiffAt ℝ (minSmoothness ℝ 2) F (x, 0) := by
    have hF_m : ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 2 F (x, 0) :=
      hf.comp_of_eq (x := (x, 0)) (contMDiffAt_fst.prodMk
        ((hγ.of_le (by norm_num)).contMDiffAt.comp (x, 0) contMDiffAt_snd))
        (by simp [γ, mulInvariantExp_zero])
    rw [contMDiffAt_prod_modelWithCornersSelf_iff, contMDiffAt_iff_contDiffAt] at hF_m
    simpa using hF_m
  have hRHS : fderiv ℝ (fun t ↦ fderiv ℝ (fun q ↦ F (q, t)) x (Pi.single T 1)) 0 1 =
      leftDeriv S.basis α (fun b ↦ pderiv T (fun y ↦ f y b) x) a := by
    rw [fderiv_apply_one_eq_deriv, show (fun t ↦ fderiv ℝ (fun q ↦ F (q, t)) x (Pi.single T 1)) =
      fun t ↦ pderiv T (fun q ↦ F (q, t)) x from funext fun t ↦ (pderiv_def T _ x).symm,
      leftDeriv_def, mvfderiv_apply_eq_mfderiv_apply]
    exact ((mdiffAt_of_prod (by norm_num) (contMDiffAt_pderiv_coord T
      hf)).hasMFDerivAt.hasDerivAt_comp_mul_mulInvariantExp_smul_zero (S.basis α)).deriv
  let _ : IsManifold I_G 2 G := IsManifold.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)
  let _ : IsManifold (𝓘(ℝ, CoordSpace nP nV).prod I_G) 2 (CoordSpace nP nV × G) := inferInstance
  have hnear : ∀ᶠ q in 𝓝 x, ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2
      (Function.uncurry f) (q, a) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually
      ((TauCeti.isOpen_setOfPred_contMDiffAt (by norm_num : (2 : WithTop ℕ∞) ≠ ∞)).mem_nhds hf)
  have hLHS_eq : (fun q ↦ fderiv ℝ (fun t ↦ F (q, t)) 0 1) =ᶠ[𝓝 x]
      fun q ↦ leftDeriv S.basis α (fun b ↦ f q b) a := by
    filter_upwards [hnear] with q hq
    rw [fderiv_apply_one_eq_deriv, leftDeriv_def, mvfderiv_apply_eq_mfderiv_apply]
    exact ((mdiffAt_of_prod (by norm_num)
      hq).hasMFDerivAt.hasDerivAt_comp_mul_mulInvariantExp_smul_zero (S.basis α)).deriv
  rw [← hRHS, ← show fderiv ℝ (fun q ↦ fderiv ℝ (fun t ↦ F (q, t)) 0 1) x (Pi.single T 1) =
    pderiv T (fun y ↦ leftDeriv S.basis α (fun b ↦ f y b) a) x from by
      rw [hLHS_eq.fderiv_eq, ← pderiv_def],
    TauCeti.fderiv_fderiv_slice_apply_comm hF (Pi.single T (1 : ℝ)) (1 : ℝ)]

/-- Left-invariant commutator `[L_α, L_β]` for jointly $C^2$ functions (`main.tex` line 488). -/
theorem comm_leftField_leftField (α β : Fin nG) {f : CoordSpace nP nV → G → ℝ}
    {x : CoordSpace nP nV} {a : G}
    (hf : ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2 (Function.uncurry f) (x, a)) :
    leftField S α (leftField S β f) x a - leftField S β (leftField S α f) x a =
      ∑ γ, structConst S.basis γ α β * leftField S γ f x a := by
  let _ : CompleteSpace E_G := FiniteDimensional.completeSpace ℝ E_G
  let _ : IsManifold I_G 2 G := IsManifold.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)
  have hV (γ : Fin nG) := ((contMDiff_mulInvariantVectorField_infty
    (I := I_G) (S.basis γ)).mdifferentiable (by simp)).mdifferentiableAt (x := a)
  have hbr := mvfderiv_mlieBracket (f := f x)
    (V := mulInvariantVectorField (I := I_G) (S.basis α))
    (W := mulInvariantVectorField (I := I_G) (S.basis β)) (x := a)
    (hf.comp_of_eq (x := a) (contMDiffAt_const.prodMk contMDiffAt_id) rfl) (by simp) (hV α) (hV β)
  have hmlie : VectorField.mlieBracket I_G (mulInvariantVectorField (I := I_G) (S.basis α))
      (mulInvariantVectorField (I := I_G) (S.basis β)) a =
      ∑ γ, structConst S.basis γ α β • mulInvariantVectorField (I := I_G) (S.basis γ) a := by
    rw [← mulInvariantVector_mlieBracket, ← GroupLieAlgebra.bracket_def,
      lie_basis_eq_sum_structConst S.basis α β]
    simp_rw [GroupLieAlgebra.mulInvariantVectorField_apply, map_sum, map_smul]; rfl
  rw [hmlie, map_sum] at hbr; simp_rw [map_smul, smul_eq_mul] at hbr
  simp only [leftField_def, leftDeriv_def]; exact hbr.symm

private lemma comm_coordLiftDeriv_leftField_eq_zero (T : Idx nP nV) (α : Fin nG)
    {f : CoordSpace nP nV → G → ℝ} {x : CoordSpace nP nV} {a : G}
    (hf : ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2 (Function.uncurry f) (x, a)) :
    coordLiftDeriv S T (leftField S α f) x a - leftField S α (coordLiftDeriv S T f) x a = 0 := by
  have hLF (β) := mdiffAt_of_prod (by norm_num) (contMDiffAt_leftField S β hf)
  have hM (β) := (contMDiff_twistedMechConn S x β T).mdifferentiable (by simp) a
  have hm (β) : MDifferentiableAt I_G 𝓘(ℝ)
      (fun b ↦ twistedMechConn S x b β T * leftField S β f x b) a := (hM β).mul (hLF β)
  have hR_sum : leftField S α (fun y b ↦ ∑ β, twistedMechConn S y b β T * leftField S β f y b) x a
      = ∑ β, (leftDeriv S.basis α (fun b ↦ twistedMechConn S x b β T) a * leftField S β f x a +
        twistedMechConn S x a β T * leftField S α (leftField S β f) x a) := by
    rw [leftField_sum S Finset.univ α (fun β _ ↦ hm β)]
    exact Finset.sum_congr rfl fun β _ ↦ leftDeriv_mul S.basis α (hM β) (hLF β)
  have hR : leftField S α (coordLiftDeriv S T f) x a =
      leftDeriv S.basis α (fun b ↦ pderiv T (fun y ↦ f y b) x) a -
        leftField S α (fun y b ↦ ∑ β, twistedMechConn S y b β T * leftField S β f y b) x a :=
    leftDeriv_sub S.basis α (mdiffAt_of_prod (by norm_num) (contMDiffAt_pderiv_coord T hf))
      (mdiffAt_sum Finset.univ fun β _ ↦ hm β)
  have hAB : (∑ β, (leftDeriv S.basis α (fun b ↦ twistedMechConn S x b β T) a *
        leftField S β f x a + twistedMechConn S x a β T *
          (leftField S α (leftField S β f) x a - leftField S β (leftField S α f) x a))) = 0 := by
    simp_rw [leftDeriv_twistedMechConn, comm_leftField_leftField S α _ hf, Finset.sum_mul,
      Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun γ _ ↦ by rw [structConst_antisymm S.basis γ α σ]; ring
  change (pderiv T (fun y ↦ leftField S α f y a) x -
      ∑ β, twistedMechConn S x a β T * leftField S β (leftField S α f) x a) - _ = 0
  rw [hR, hR_sum, show pderiv T (fun y ↦ leftField S α f y a) x = pderiv T (fun y ↦
    leftDeriv S.basis α (fun b ↦ f y b) a) x from by simp_rw [leftField_def],
    leftDeriv_pderiv_comm S α T hf]
  simp only [Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib] at hAB ⊢; linarith

/-- Commutator $[H_{\tilde A}, L_\alpha] = 0$ for jointly $C^2$ functions
(`main.tex` line 488). -/
theorem comm_horizDeriv_leftField_eq_zero (A : Idx nP nV) (α : Fin nG)
    {f : CoordSpace nP nV → G → ℝ} {x : CoordSpace nP nV} {a : G}
    (hf : ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2 (Function.uncurry f) (x, a)) :
    horizDeriv S A (leftField S α f) x a - leftField S α (horizDeriv S A f) x a = 0 := by
  have h2 : leftField S α (horizDeriv S A f) x a =
      ∑ T, projN S x T A * leftField S α (coordLiftDeriv S T f) x a := by
    rw [leftField_def, show (fun b ↦ horizDeriv S A f x b) =
        fun b ↦ ∑ T, projN S x T A * coordLiftDeriv S T f x b from rfl,
      leftDeriv_sum Finset.univ S.basis α
        (f := fun T b ↦ projN S x T A * coordLiftDeriv S T f x b)
        (fun T _ ↦ mdifferentiableAt_const.mul (mdiffAt_coordLiftDeriv_of_prod S T hf))]
    exact Finset.sum_congr rfl fun T _ ↦ leftDeriv_const_mul S.basis α _
      (mdiffAt_coordLiftDeriv_of_prod S T hf)
  rw [horizDeriv_eq_sum_coordLiftDeriv, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun T _ ↦ ?_
  rw [← mul_sub, comm_coordLiftDeriv_leftField_eq_zero S T α hf, mul_zero]

private lemma comm_coordLiftDeriv_coordLiftDeriv {x : CoordSpace nP nV} (hx : x ∈ fullDomain S)
    (a : G) (S_idx R_idx : Idx nP nV) {f : CoordSpace nP nV → G → ℝ}
    (hf : ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2 (Function.uncurry f) (x, a)) :
    coordLiftDeriv S S_idx (coordLiftDeriv S R_idx f) x a -
        coordLiftDeriv S R_idx (coordLiftDeriv S S_idx f) x a =
      -∑ α, twistedMechCurv S x a α S_idx R_idx * leftField S α f x a := by
  have hLF_d (α) := diffAt_of_prod (by norm_num) (contMDiffAt_leftField S α hf)
  have hLF_m (α) := mdiffAt_of_prod (by norm_num) (contMDiffAt_leftField S α hf)
  have hp_sub (I J : Idx nP nV) : pderiv I (fun y ↦ coordLiftDeriv S J f y a) x =
      pderiv I (pderiv J (fun y ↦ f y a)) x -
      ∑ α, (pderiv I (fun y ↦ twistedMechConn S y a α J) x * leftField S α f x a +
        twistedMechConn S x a α J * pderiv I (fun y ↦ leftField S α f y a) x) := by
    have hC (α) := diffAt_dom S hx (by norm_num) (contDiffOn_twistedMechConn_coord S a α J)
    have hm_d (α) : DifferentiableAt ℝ
        (fun y ↦ twistedMechConn S y a α J * leftField S α f y a) x := (hC α).mul (hLF_d α)
    rw [show (fun y ↦ coordLiftDeriv S J f y a) = fun y ↦ pderiv J (fun z ↦ f z a) y -
          ∑ α, twistedMechConn S y a α J * leftField S α f y a from rfl,
      pderiv_sub I (diffAt_of_prod (by norm_num) (contMDiffAt_pderiv_coord J hf))
        (DifferentiableAt.fun_sum fun α _ ↦ hm_d α),
      pderiv_sum Finset.univ I (fun α _ ↦ hm_d α)]
    congr 1; exact Finset.sum_congr rfl fun α _ ↦ pderiv_mul I (hC α) (hLF_d α)
  have hl_sub (β : Fin nG) (J : Idx nP nV) : leftField S β (coordLiftDeriv S J f) x a =
      leftDeriv S.basis β (fun b ↦ pderiv J (fun y ↦ f y b) x) a -
      ∑ α, (leftDeriv S.basis β (fun b ↦ twistedMechConn S x b α J) a * leftField S α f x a +
        twistedMechConn S x a α J * leftField S β (leftField S α f) x a) := by
    have hM (α) := (contMDiff_twistedMechConn S x α J).mdifferentiable (by simp) a
    have hm (α) : MDifferentiableAt I_G 𝓘(ℝ)
        (fun b ↦ twistedMechConn S x b α J * leftField S α f x b) a := (hM α).mul (hLF_m α)
    rw [leftField_def, show (fun b ↦ coordLiftDeriv S J f x b) = fun b ↦
          pderiv J (fun y ↦ f y b) x - ∑ α, twistedMechConn S x b α J * leftField S α f x b
        from rfl,
      leftDeriv_sub S.basis β (mdiffAt_of_prod (by norm_num) (contMDiffAt_pderiv_coord J hf))
        (mdiffAt_sum Finset.univ fun α _ ↦ hm α),
      leftDeriv_sum Finset.univ S.basis β
        (f := fun α b ↦ twistedMechConn S x b α J * leftField S α f x b) (fun α _ ↦ hm α)]
    congr 1; exact Finset.sum_congr rfl fun α _ ↦ leftDeriv_mul S.basis β (hM α) (hLF_m α)
  change (pderiv S_idx (fun y ↦ coordLiftDeriv S R_idx f y a) x -
      ∑ β, twistedMechConn S x a β S_idx * leftField S β (coordLiftDeriv S R_idx f) x a) -
    (pderiv R_idx (fun y ↦ coordLiftDeriv S S_idx f y a) x -
      ∑ β, twistedMechConn S x a β R_idx * leftField S β (coordLiftDeriv S S_idx f) x a) = _
  rw [hp_sub S_idx R_idx, hp_sub R_idx S_idx]
  simp_rw [hl_sub _ R_idx, hl_sub _ S_idx, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
    mul_add, Finset.sum_add_distrib, ← mul_assoc]
  have hpcomm : pderiv S_idx (pderiv R_idx (fun y ↦ f y a)) x =
      pderiv R_idx (pderiv S_idx (fun y ↦ f y a)) x := pderiv_comm S_idx R_idx
    (contMDiffAt_iff_contDiffAt.mp (hf.comp_of_eq (x := x)
      (contMDiffAt_id.prodMk contMDiffAt_const) rfl))
  have hL_pd (K : Idx nP nV) (α : Fin nG) : pderiv K (fun y ↦ leftField S α f y a) x =
      leftDeriv S.basis α (fun b ↦ pderiv K (fun y ↦ f y b) x) a := by
    simp_rw [leftField_def]; exact (leftDeriv_pderiv_comm S α K hf).symm
  have hsw1 (I J : Idx nP nV) : (∑ β, ∑ α, twistedMechConn S x a β I *
        leftDeriv S.basis β (fun b ↦ twistedMechConn S x b α J) a * leftField S α f x a) =
      ∑ α, ∑ β, ∑ σ, structConst S.basis α σ β * twistedMechConn S x a β I *
        twistedMechConn S x a σ J * leftField S α f x a := by
    simp_rw [leftDeriv_twistedMechConn, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1 : (∑ β, ∑ α, twistedMechConn S x a β S_idx *
        leftDeriv S.basis β (fun b ↦ twistedMechConn S x b α R_idx) a * leftField S α f x a) -
      (∑ β, ∑ α, twistedMechConn S x a β R_idx *
        leftDeriv S.basis β (fun b ↦ twistedMechConn S x b α S_idx) a * leftField S α f x a) =
      -2 * ∑ α, ∑ ν, ∑ σ, structConst S.basis α ν σ * twistedMechConn S x a ν S_idx *
        twistedMechConn S x a σ R_idx * leftField S α f x a := by
    rw [hsw1 S_idx R_idx, hsw1 R_idx S_idx]
    conv_lhs => arg 2; arg 2; ext α; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [structConst_antisymm S.basis α σ ν]; ring
  have h2 : (∑ β, ∑ α, twistedMechConn S x a β S_idx * twistedMechConn S x a α R_idx *
        leftField S β (leftField S α f) x a) -
      (∑ β, ∑ α, twistedMechConn S x a β R_idx * twistedMechConn S x a α S_idx *
        leftField S β (leftField S α f) x a) = ∑ α, ∑ ν, ∑ σ, structConst S.basis α ν σ *
        twistedMechConn S x a ν S_idx * twistedMechConn S x a σ R_idx * leftField S α f x a := by
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, show ∀ β α, twistedMechConn S x a β S_idx *
        twistedMechConn S x a α R_idx * leftField S β (leftField S α f) x a -
        twistedMechConn S x a α R_idx * twistedMechConn S x a β S_idx *
        leftField S α (leftField S β f) x a = twistedMechConn S x a β S_idx *
        twistedMechConn S x a α R_idx * (∑ γ, structConst S.basis γ β α * leftField S γ f x a)
      from fun β α ↦ by rw [← comm_leftField_leftField S β α hf]; ring, Finset.mul_sum]
    rw [sum_comm3]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcurv : (-∑ α, twistedMechCurv S x a α S_idx R_idx * leftField S α f x a) =
      -(∑ α, pderiv S_idx (fun y ↦ twistedMechConn S y a α R_idx) x * leftField S α f x a) +
      (∑ α, pderiv R_idx (fun y ↦ twistedMechConn S y a α S_idx) x * leftField S α f x a) -
      ∑ α, ∑ ν, ∑ σ, structConst S.basis α ν σ * twistedMechConn S x a ν S_idx *
        twistedMechConn S x a σ R_idx * leftField S α f x a := by
    simp_rw [twistedMechCurv_def, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_mul]; ring
  simp_rw [hL_pd] at *; linarith

private lemma coordLiftDeriv_horizDeriv_inl {x : CoordSpace nP nV} (hx : x ∈ fullDomain S)
    (a : G) (R : Idx nP nV) (Y : Fin nP) {f : CoordSpace nP nV → G → ℝ}
    (hf : ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2 (Function.uncurry f) (x, a)) :
    coordLiftDeriv S R (horizDeriv S (Sum.inl Y) f) x a =
      ∑ I, (pderiv R (fun y ↦ projN S y I (Sum.inl Y)) x * coordLiftDeriv S I f x a +
        projN S x I (Sum.inl Y) * coordLiftDeriv S R (coordLiftDeriv S I f) x a) := by
  rw [show horizDeriv S (Sum.inl Y) f =
      fun y b ↦ ∑ I, projN S y I (Sum.inl Y) * coordLiftDeriv S I f y b from rfl,
    coordLiftDeriv_sum S Finset.univ R
      (fun I _ ↦ (diffAt_dom S hx (by norm_num) (contDiffOn_projN_entry S I (Sum.inl Y))).mul
        (diffAt_coordLiftDeriv_of_prod S hx I hf))
      (fun I _ ↦ mdifferentiableAt_const.mul (mdiffAt_coordLiftDeriv_of_prod S I hf))]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [coordLiftDeriv_mul S R
    (diffAt_dom S hx (by norm_num) (contDiffOn_projN_entry S I (Sum.inl Y)))
    (diffAt_coordLiftDeriv_of_prod S hx I hf) mdifferentiableAt_const
    (mdiffAt_coordLiftDeriv_of_prod S I hf),
    show coordLiftDeriv S R (fun y _ ↦ projN S y I (Sum.inl Y)) x a =
      pderiv R (fun y ↦ projN S y I (Sum.inl Y)) x by simp [coordLiftDeriv]]

/-- Commutator $[H_p, H_q] = -\tilde{\mathscr F}^\alpha_{pq} L_\alpha$ (`main.tex` line 487). -/
theorem comm_horizDeriv_inr_inr {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G)
    (p q : Fin nV) {f : CoordSpace nP nV → G → ℝ}
    (hf : ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2 (Function.uncurry f) (x, a)) :
    horizDeriv S (Sum.inr p) (horizDeriv S (Sum.inr q) f) x a -
        horizDeriv S (Sum.inr q) (horizDeriv S (Sum.inr p) f) x a =
      ∑ α, frameStructConst S x a (Sum.inr α) (Sum.inl (Sum.inr p)) (Sum.inl (Sum.inr q)) *
        leftField S α f x a := by
  rw [horizDeriv_inr_eq S p, horizDeriv_inr_eq S q, horizDeriv_inr_eq S q, horizDeriv_inr_eq S p,
    comm_coordLiftDeriv_coordLiftDeriv S hx a (Sum.inr p) (Sum.inr q) hf,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [frameStructConst_inr_inl_inr_inr]; ring

/-- Commutator $[H_A, H_p] = \mathbb C^q_{Ap} H_q + \mathbb C^\alpha_{Ap} L_\alpha$
(`main.tex` line 486). -/
theorem comm_horizDeriv_inl_inr {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G)
    (A' : Fin nP) (p : Fin nV) {f : CoordSpace nP nV → G → ℝ}
    (hf : ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2 (Function.uncurry f) (x, a)) :
    horizDeriv S (Sum.inl A') (horizDeriv S (Sum.inr p) f) x a -
        horizDeriv S (Sum.inr p) (horizDeriv S (Sum.inl A') f) x a =
      (∑ q : Fin nV, frameStructConst S x a (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inl A'))
        (Sum.inl (Sum.inr p)) * horizDeriv S (Sum.inr q) f x a) +
      (∑ α : Fin nG, frameStructConst S x a (Sum.inr α) (Sum.inl (Sum.inl A'))
        (Sum.inl (Sum.inr p)) * leftField S α f x a) := by
  rw [horizDeriv_eq_sum_coordLiftDeriv, horizDeriv_inr_eq S p, horizDeriv_inr_eq S p,
    coordLiftDeriv_horizDeriv_inl S hx a (Sum.inr p) A' hf, Finset.sum_add_distrib,
    sub_add_eq_sub_sub_swap, ← Finset.sum_sub_distrib, sub_eq_add_neg]
  have hbr : (∑ T, (projN S x T (Sum.inl A') *
        coordLiftDeriv S T (coordLiftDeriv S (Sum.inr p) f) x a -
      projN S x T (Sum.inl A') * coordLiftDeriv S (Sum.inr p) (coordLiftDeriv S T f) x a)) =
      ∑ α, frameStructConst S x a (Sum.inr α) (Sum.inl (Sum.inl A'))
        (Sum.inl (Sum.inr p)) * leftField S α f x a := by
    have hstep (T) : projN S x T (Sum.inl A') *
          coordLiftDeriv S T (coordLiftDeriv S (Sum.inr p) f) x a -
        projN S x T (Sum.inl A') * coordLiftDeriv S (Sum.inr p) (coordLiftDeriv S T f) x a =
        -∑ α, projN S x T (Sum.inl A') * twistedMechCurv S x a α T (Sum.inr p) *
          leftField S α f x a := by
      rw [← mul_sub, comm_coordLiftDeriv_coordLiftDeriv S hx a T (Sum.inr p) hf, mul_neg,
        Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hstep, Finset.sum_neg_distrib]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [frameStructConst_inr_inl_inl_inr, Fintype.sum_sum_type]
    simp only [sub_mul, neg_mul, Finset.sum_mul]; ring
  have hq : -(∑ T, pderiv (Sum.inr p) (fun y ↦ projN S y T (Sum.inl A')) x *
        coordLiftDeriv S T f x a) =
      ∑ q, frameStructConst S x a (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inl A'))
        (Sum.inl (Sum.inr p)) * horizDeriv S (Sum.inr q) f x a := by
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun T' _ ↦ by
        rw [pderiv_projN_inr S hx p (Sum.inl T') A', Sum.elim_inl, zero_mul]),
      zero_add, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [pderiv_projN_inr S hx p (Sum.inr q) A', Sum.elim_inr,
      frameStructConst_inl_inr_inl_inr_eq_repGenV, horizDeriv_inr_eq S q]; ring
  rw [hbr, hq, add_comm]

private lemma sum_C_P_mul_lambdaMat {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G)
    (α : Fin nG) (A' B' : Fin nP) :
    ∑ T : Fin nP, frameStructConst S x a (Sum.inl (Sum.inl T)) (Sum.inl (Sum.inl A'))
        (Sum.inl (Sum.inl B')) * lambdaMat S x α T = -∑ R : Fin nP,
      (projN S x (Sum.inl R) (Sum.inl B') * pderiv (Sum.inl R) (fun y ↦ lambdaMat S y α A') x -
        projN S x (Sum.inl R) (Sum.inl A') *
          pderiv (Sum.inl R) (fun y ↦ lambdaMat S y α B') x) := by
  have hLK (γ : Fin nG) (R : Fin nP) :
      ∑ T, lambdaMat S x α T * pderiv (Sum.inl R) (fun y ↦ killingFull S γ y (Sum.inl T)) x =
      -∑ T, pderiv (Sum.inl R) (fun y ↦ lambdaMat S y α T) x *
        killingFull S γ x (Sum.inl T) := by
    have hev : (fun y ↦ ∑ T, lambdaMat S y α T * killingFull S γ y (Sum.inl T)) =ᶠ[𝓝 x]
        fun _ ↦ if α = γ then (1 : ℝ) else 0 := by
      filter_upwards [(isOpen_fullDomain S).mem_nhds hx] with y hy
      simpa [killingFull_inl] using sum_lambdaMat_mul_killingP S hy α γ
    have h0 : pderiv (Sum.inl R)
        (fun y ↦ ∑ T, lambdaMat S y α T * killingFull S γ y (Sum.inl T)) x = 0 := by
      rw [pderiv_congr_of_eventuallyEq _ hev, pderiv_const]
    have hL (T) := diffAt_dom S hx (by norm_num) (contDiffOn_lambdaMat S α T)
    have hK (T) := diffAt_dom S hx (by norm_num) (contDiffOn_killingFull_entry S γ (Sum.inl T))
    rw [pderiv_sum Finset.univ _ (fun T _ ↦ (hL T).fun_mul (hK T)),
      Finset.sum_congr rfl fun T _ ↦ pderiv_mul (Sum.inl R) (hL T) (hK T),
      Finset.sum_add_distrib] at h0; linarith
  have hlamK (X T : Fin nP) : ∑ γ, lambdaMat S x γ X * killingFull S γ x (Sum.inl T) =
      (if T = X then (1 : ℝ) else 0) - projN S x (Sum.inl T) (Sum.inl X) := by
    rw [projN_inl_inl, Finset.sum_congr rfl fun γ _ ↦ by rw [killingFull_inl, mul_comm]]; ring
  have hskew0 := sum_projN_inl_mul_pderiv_lambdaMat_skew_eq_zero S hx α A' B'
  simp_rw [mul_sub, Finset.sum_sub_distrib] at hskew0
  simp_rw [frameStructConst_inl_inl_inl_inl, Finset.sum_mul]; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext γ; rw [Finset.sum_comm]
  simp_rw [show ∀ (u v w : ℝ), u * v * w = u * (w * v) from fun _ _ _ ↦ by ring,
    ← Finset.mul_sum, hLK, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  congr 1; rw [Finset.sum_comm]; conv_lhs => arg 2; ext R; rw [Finset.sum_comm]
  have hT (R T) : (∑ γ, (lambdaMat S x γ A' * projN S x (Sum.inl R) (Sum.inl B') -
      lambdaMat S x γ B' * projN S x (Sum.inl R) (Sum.inl A')) *
      (pderiv (Sum.inl R) (fun y ↦ lambdaMat S y α T) x * killingFull S γ x (Sum.inl T))) =
    (projN S x (Sum.inl R) (Sum.inl B') * ((if T = A' then 1 else 0) -
      projN S x (Sum.inl T) (Sum.inl A')) - projN S x (Sum.inl R) (Sum.inl A') *
      ((if T = B' then 1 else 0) - projN S x (Sum.inl T) (Sum.inl B'))) *
      pderiv (Sum.inl R) (fun y ↦ lambdaMat S y α T) x := by
    simp_rw [← hlamK, sub_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hT]; simp only [sub_mul, mul_sub, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  conv_lhs => arg 1; arg 2; rw [Finset.sum_comm]
  have hswap : (∑ T, ∑ R, projN S x (Sum.inl R) (Sum.inl B') * projN S x (Sum.inl T)
      (Sum.inl A') * pderiv (Sum.inl R) (fun y ↦ lambdaMat S y α T) x) = ∑ T, ∑ R,
      projN S x (Sum.inl T) (Sum.inl A') * projN S x (Sum.inl R) (Sum.inl B') *
      pderiv (Sum.inl R) (fun y ↦ lambdaMat S y α T) x :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma sum_repGenV_mul_killingV (x : CoordSpace nP nV) (α β : Fin nG) (p : Fin nV) :
    ∑ q, S.repGenV α p q * killingV S β (coordV x) q =
      ∑ r, (S.repGenV α * S.repGenV β) p r * coordV x r := by
  simp_rw [killingV_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ by simp_rw [Matrix.mul_apply, Finset.sum_mul, mul_assoc]

private lemma sum_C_P_mul_projN {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G)
    (I : Idx nP nV) (A' B' : Fin nP) :
    (∑ T : Fin nP, frameStructConst S x a (Sum.inl (Sum.inl T)) (Sum.inl (Sum.inl A'))
        (Sum.inl (Sum.inl B')) * projN S x I (Sum.inl T)) =
      (∑ R : Idx nP nV, (projN S x R (Sum.inl A') *
        pderiv R (fun y ↦ projN S y I (Sum.inl B')) x -
        projN S x R (Sum.inl B') * pderiv R (fun y ↦ projN S y I (Sum.inl A')) x)) -
      Sum.elim (fun _ ↦ (0 : ℝ)) (fun p ↦ frameStructConst S x a (Sum.inl (Sum.inr p))
        (Sum.inl (Sum.inl A')) (Sum.inl (Sum.inl B'))) I := by
  have hN_I (T : Fin nP) : projN S x I (Sum.inl T) =
      (if I = Sum.inl T then (1 : ℝ) else 0) - ∑ α, killingFull S α x I * lambdaMat S x α T := by
    rw [projN_apply]; simp only [lambdaFull_inl]
  have hp_inl (X R' : Fin nP) : pderiv (Sum.inl R') (fun y ↦ projN S y I (Sum.inl X)) x =
      -∑ α, (pderiv (Sum.inl R') (fun y ↦ killingFull S α y I) x * lambdaMat S x α X +
        killingFull S α x I * pderiv (Sum.inl R') (fun y ↦ lambdaMat S y α X) x) := by
    have heq : (fun y ↦ projN S y I (Sum.inl X)) = fun y ↦ (if I = Sum.inl X then (1 : ℝ) else 0)
        - ∑ α, killingFull S α y I * lambdaMat S y α X :=
      funext fun y ↦ by rw [projN_apply]; simp only [lambdaFull_inl]
    have hK (α) := diffAt_dom S hx (by norm_num) (contDiffOn_killingFull_entry S α I)
    have hL (α) := diffAt_dom S hx (by norm_num) (contDiffOn_lambdaMat S α X)
    rw [heq, pderiv_sub _ (differentiableAt_const _)
      (DifferentiableAt.fun_sum fun α _ ↦ (hK α).fun_mul (hL α)), pderiv_const, zero_sub,
      pderiv_sum Finset.univ _ (fun α _ ↦ (hK α).fun_mul (hL α))]
    congr 1; exact Finset.sum_congr rfl fun α _ ↦ pderiv_mul _ (hK α) (hL α)
  have hsub : (∑ T, frameStructConst S x a (Sum.inl (Sum.inl T)) (Sum.inl (Sum.inl A'))
      (Sum.inl (Sum.inl B')) * ∑ α, killingFull S α x I * lambdaMat S x α T) =
    -∑ α, killingFull S α x I * ∑ R, (projN S x (Sum.inl R) (Sum.inl B') *
      pderiv (Sum.inl R) (fun y ↦ lambdaMat S y α A') x - projN S x (Sum.inl R) (Sum.inl A') *
      pderiv (Sum.inl R) (fun y ↦ lambdaMat S y α B') x) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp_rw [mul_left_comm _ (killingFull S α x I), ← Finset.mul_sum,
      sum_C_P_mul_lambdaMat S hx a α A' B', mul_neg]
  have hP_sum : (∑ R, (projN S x (Sum.inl R) (Sum.inl A') *
        pderiv (Sum.inl R) (fun y ↦ projN S y I (Sum.inl B')) x -
      projN S x (Sum.inl R) (Sum.inl B') *
        pderiv (Sum.inl R) (fun y ↦ projN S y I (Sum.inl A')) x)) =
      (∑ γ, ∑ R, (lambdaMat S x γ A' * projN S x (Sum.inl R) (Sum.inl B') -
          lambdaMat S x γ B' * projN S x (Sum.inl R) (Sum.inl A')) *
          pderiv (Sum.inl R) (fun y ↦ killingFull S γ y I) x) +
      ∑ α : Fin nG, killingFull S α x I * ∑ R : Fin nP,
        (projN S x (Sum.inl R) (Sum.inl B') * pderiv (Sum.inl R) (fun y ↦ lambdaMat S y α A') x -
        projN S x (Sum.inl R) (Sum.inl A') *
          pderiv (Sum.inl R) (fun y ↦ lambdaMat S y α B') x) := by
    conv_rhs => arg 1; rw [Finset.sum_comm]
    conv_rhs => arg 2; simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    simp_rw [hp_inl, mul_neg, Finset.mul_sum, mul_add, sub_neg_eq_add, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun R _ ↦ ?_
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  simp_rw [hN_I, mul_sub]; rw [Finset.sum_sub_distrib, hsub, sub_neg_eq_add, Fintype.sum_sum_type,
    hP_sum]; cases I with
  | inl S' =>
    simp only [pderiv_projN_inr S hx, Sum.elim_inl, mul_zero, sub_self, Finset.sum_const_zero,
      add_zero, sub_zero, Sum.inl.injEq, mul_ite, mul_one, frameStructConst_inl_inl_inl_inl]
    rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]
  | inr p =>
    have hK0 (R' : Fin nP) (α : Fin nG) :
        pderiv (Sum.inl R') (fun y ↦ killingFull S α y (Sum.inr p)) x = 0 := by
      rw [show (fun y ↦ killingFull S α y (Sum.inr p)) = fun y ↦ killingV S α (coordV y) p from
        funext fun _ ↦ killingFull_inr _ _ _ _]
      exact pderiv_comp_coordV_inl R' (fun f ↦ killingV S α f p) x
    have hrearr (X Y : Fin nP) : (∑ q, projN S x (Sum.inr q) (Sum.inl X) *
          pderiv (Sum.inr q) (fun y ↦ projN S y (Sum.inr p) (Sum.inl Y)) x) =
        ∑ α, ∑ β, lambdaMat S x α X * lambdaMat S x β Y *
          ∑ r, (S.repGenV β * S.repGenV α) p r * coordV x r := by
      simp_rw [pderiv_projN_inr S hx _ (Sum.inr p), Sum.elim_inr, projN_inr_inl, neg_mul, mul_neg,
        neg_neg, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [← Finset.mul_sum, ← sum_repGenV_mul_killingV, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hV : (∑ q, (projN S x (Sum.inr q) (Sum.inl A') *
          pderiv (Sum.inr q) (fun y ↦ projN S y (Sum.inr p) (Sum.inl B')) x -
        projN S x (Sum.inr q) (Sum.inl B') *
          pderiv (Sum.inr q) (fun y ↦ projN S y (Sum.inr p) (Sum.inl A')) x)) =
        -∑ σ, ∑ α, ∑ β, structConst S.basis σ α β * lambdaMat S x β A' * lambdaMat S x α B' *
          killingFull S σ x (Sum.inr p) := by
      rw [Finset.sum_sub_distrib, hrearr A' B', hrearr B' A']
      conv_lhs => arg 1; rw [Finset.sum_comm]
      rw [← Finset.sum_sub_distrib, sum_comm3, sum_comm3, ← Finset.sum_neg_distrib]
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      have hc (r) : (S.repGenV α * S.repGenV β - S.repGenV β * S.repGenV α) p r =
          -∑ σ, structConst S.basis σ α β * S.repGenV σ p r := by
        have h := congrFun (congrFun (S.repGenV_bracket β α) p) r
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
        rw [h, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun σ _ ↦ by rw [structConst_antisymm S.basis σ β α]; ring
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, show ∀ r, lambdaMat S x β A' *
          lambdaMat S x α B' * ((S.repGenV α * S.repGenV β) p r * coordV x r) -
          lambdaMat S x α B' * lambdaMat S x β A' *
            ((S.repGenV β * S.repGenV α) p r * coordV x r) =
          lambdaMat S x β A' * lambdaMat S x α B' *
            ((S.repGenV α * S.repGenV β - S.repGenV β * S.repGenV α) p r * coordV x r) from
        fun _ ↦ by simp only [Matrix.sub_apply]; ring, hc, neg_mul, Finset.sum_neg_distrib,
        mul_neg, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_neg_distrib]; congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [killingFull_inr, killingV_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [hK0, mul_zero, Finset.sum_const_zero, zero_add, hV, Sum.elim_inr]
    rw [frameStructConst_inl_inr_inl_inl_on_domain S hx a p A' B']; simp

/-- Commutator $[H_A, H_B] = \mathbb C^T_{AB} H_T + \mathbb C^p_{AB} H_p +
\mathbb C^\alpha_{AB} L_\alpha$ for jointly $C^2$ functions (`main.tex` line 485). -/
theorem comm_horizDeriv_inl_inl {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G)
    (A' B' : Fin nP) {f : CoordSpace nP nV → G → ℝ}
    (hf : ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2 (Function.uncurry f) (x, a)) :
    horizDeriv S (Sum.inl A') (horizDeriv S (Sum.inl B') f) x a -
        horizDeriv S (Sum.inl B') (horizDeriv S (Sum.inl A') f) x a =
      (∑ T : Fin nP, frameStructConst S x a (Sum.inl (Sum.inl T)) (Sum.inl (Sum.inl A'))
        (Sum.inl (Sum.inl B')) * horizDeriv S (Sum.inl T) f x a) +
      (∑ p : Fin nV, frameStructConst S x a (Sum.inl (Sum.inr p)) (Sum.inl (Sum.inl A'))
        (Sum.inl (Sum.inl B')) * horizDeriv S (Sum.inr p) f x a) +
      (∑ α : Fin nG, frameStructConst S x a (Sum.inr α) (Sum.inl (Sum.inl A'))
        (Sum.inl (Sum.inl B')) * leftField S α f x a) := by
  have hexp (X Y : Fin nP) : horizDeriv S (Sum.inl X) (horizDeriv S (Sum.inl Y) f) x a =
      (∑ I, ∑ R, projN S x R (Sum.inl X) * pderiv R (fun y ↦ projN S y I (Sum.inl Y)) x *
        coordLiftDeriv S I f x a) +
      ∑ R, ∑ I, projN S x R (Sum.inl X) * projN S x I (Sum.inl Y) *
        coordLiftDeriv S R (coordLiftDeriv S I f) x a := by
    rw [horizDeriv_eq_sum_coordLiftDeriv]
    simp_rw [coordLiftDeriv_horizDeriv_inl S hx a _ Y hf, Finset.mul_sum, mul_add,
      Finset.sum_add_distrib]; refine congr_arg₂ (· + ·) (Finset.sum_comm.trans ?_) ?_ <;>
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp A' B', hexp B' A', add_sub_add_comm]; congr 1
  · simp_rw [← Finset.sum_sub_distrib, ← sub_mul, ← Finset.sum_mul,
      fun I ↦ sub_eq_iff_eq_add.mp (sum_C_P_mul_projN S hx a I A' B').symm,
      add_mul, Finset.sum_add_distrib, Finset.sum_mul]; congr 1
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [horizDeriv_eq_sum_coordLiftDeriv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Fintype.sum_sum_type]; simp_rw [horizDeriv_inr_eq S]; simp
  · conv_lhs => arg 2; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_sub_distrib, mul_comm (projN S x _ (Sum.inl B')) _, ← mul_sub,
      comm_coordLiftDeriv_coordLiftDeriv S hx a _ _ hf, mul_neg, Finset.mul_sum,
      Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    rw [sum_comm3]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [frameStructConst_inr_inl_inl, ← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Unified frame commutation relation for all $A, B \in \mathcal{I} \sqcup \mathfrak{g}$
(`main.tex` lines 485–488). -/
theorem comm_bundleDeriv {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G)
    (A B : BundleIdx nP nV nG) {f : CoordSpace nP nV → G → ℝ}
    (hf : ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2 (Function.uncurry f) (x, a)) :
    bundleDeriv S A (bundleDeriv S B f) x a - bundleDeriv S B (bundleDeriv S A f) x a =
      ∑ E : BundleIdx nP nV nG, frameStructConst S x a E A B * bundleDeriv S E f x a := by
  have hb_inl (C) : bundleDeriv S (Sum.inl C) f = horizDeriv S C f :=
    funext₂ fun _ _ ↦ bundleDeriv_inl S C f _ _
  have hb_inr (γ) : bundleDeriv S (Sum.inr γ) f = leftField S γ f :=
    funext₂ fun _ _ ↦ bundleDeriv_inr S γ f _ _
  simp_rw [Fintype.sum_sum_type]; rcases A with (A' | p) | α <;> rcases B with (B' | q) | β <;>
    simp only [bundleDeriv_inl, bundleDeriv_inr, hb_inl, hb_inr]
  · exact comm_horizDeriv_inl_inl S hx a A' B' hf
  · simpa [add_comm] using comm_horizDeriv_inl_inr S hx a A' q hf
  · simpa using comm_horizDeriv_leftField_eq_zero S (Sum.inl A') β hf
  · rw [← neg_sub (horizDeriv S (Sum.inl B') (horizDeriv S (Sum.inr p) f) x a),
      comm_horizDeriv_inl_inr S hx a B' p hf]
    simp_rw [frameStructConst_antisymm S x a _ (Sum.inl (Sum.inr p)) (Sum.inl (Sum.inl B')),
      neg_mul, Finset.sum_neg_distrib]; simp [frameStructConst_inl_inl_inl_inr]; ring
  · simpa using comm_horizDeriv_inr_inr S hx a p q hf
  · simpa using comm_horizDeriv_leftField_eq_zero S (Sum.inr p) β hf
  · simp only [frameStructConst_inl_right, frameStructConst_inr_grp_inl, zero_mul,
      Finset.sum_const_zero, add_zero]
    linarith [comm_horizDeriv_leftField_eq_zero S (Sum.inl B') α hf]
  · simp only [frameStructConst_inl_right, frameStructConst_inr_grp_inl, zero_mul,
      Finset.sum_const_zero, add_zero]
    linarith [comm_horizDeriv_leftField_eq_zero S (Sum.inr q) α hf]
  · simpa using comm_leftField_leftField S α β hf

/-! ### Regularity of `horizMetric`, `twistedMetric`, and `frameStructConst` -/

/-- Group $C^\infty$ regularity of `horizMetric` for fixed coordinate `x`. -/
theorem contMDiff_horizMetric (x : CoordSpace nP nV) (I J : Idx nP nV) :
    ContMDiff I_G 𝓘(ℝ) ∞ (fun _ : G ↦ horizMetric S x I J) := contMDiff_const

/-- Joint $C^2$ regularity of `horizMetric` on `fullDomain S ×ˢ Set.univ`. -/
theorem contMDiffAt_horizMetric {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G)
    (I J : Idx nP nV) : ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2
      (fun p : CoordSpace nP nV × G ↦ horizMetric S p.1 I J) (x, a) :=
  (contMDiffAt_prod_coord S (contDiffOn_horizMetric_entry S I J) hx a).of_le (by norm_num)

/-- Coordinate $C^3$ regularity of `twistedMetric` on `fullDomain S`. -/
theorem contDiffOn_twistedMetric_coord (a : G) (α β : Fin nG) :
    ContDiffOn ℝ 3 (fun x ↦ twistedMetric S.basis (orbitMetric S x) a α β) (fullDomain S) := by
  simp_rw [twistedMetric_apply]
  exact ContDiffOn.sum fun α' _ ↦ ContDiffOn.sum fun β' _ ↦
    contDiffOn_const.mul (contDiffOn_orbitMetric_entry S α' β')

/-- Group $C^\infty$ regularity of `twistedMetric` for fixed coordinate `x`. -/
theorem contMDiff_twistedMetric (x : CoordSpace nP nV) (α β : Fin nG) :
    ContMDiff I_G 𝓘(ℝ) ∞ (fun a ↦ twistedMetric S.basis (orbitMetric S x) a α β) :=
  contMDiff_twistedMetric_entry S.basis (orbitMetric S x) α β

/-- Joint $C^2$ regularity of `twistedMetric` on `fullDomain S ×ˢ Set.univ`. -/
theorem contMDiffAt_twistedMetric {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G)
    (α β : Fin nG) : ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2
      (fun p : CoordSpace nP nV × G ↦ twistedMetric S.basis (orbitMetric S p.1) p.2 α β)
      (x, a) := by
  simp_rw [twistedMetric_apply]
  exact ContMDiffAt.sum (t := Finset.univ) fun α' _ ↦
    ContMDiffAt.sum (t := Finset.univ) fun β' _ ↦
      ((contMDiffAt_prod_group (by norm_num) (contMDiff_adMatrix_entry S.basis α' α) x a).mul
        (contMDiffAt_prod_group (by norm_num) (contMDiff_adMatrix_entry S.basis β' β) x a)).mul
        ((contMDiffAt_prod_coord S (contDiffOn_orbitMetric_entry S α' β') hx a).of_le
          (by norm_num))

private lemma contDiffOn_pderiv_killingP (γ : Fin nG) (R T : Fin nP) :
    ContDiffOn ℝ 2 (fun x ↦ pderiv (Sum.inl R) (fun y ↦ killingFull S γ y (Sum.inl T)) x)
      (fullDomain S) := contDiffOn_pderiv (isOpen_fullDomain S)
  (show ContDiffOn ℝ ((2 : WithTop ℕ∞) + 1) (fun y ↦ killingFull S γ y (Sum.inl T))
    (fullDomain S) from contDiffOn_killingFull_entry S γ (Sum.inl T)) (Sum.inl R)

/-- Coordinate $C^2$ regularity of `frameStructConst` on `fullDomain S`. -/
theorem contDiffOn_frameStructConst_coord (a : G) (E A B : BundleIdx nP nV nG) :
    ContDiffOn ℝ 2 (fun x ↦ frameStructConst S x a E A B) (fullDomain S) := by
  rcases E with (T | p) | γ <;> rcases A with (A' | r) | α <;> rcases B with (B' | s) | β <;>
    try simp only [frameStructConst_inl_left, frameStructConst_inl_right,
      frameStructConst_inl_grp, frameStructConst_inr_inl_inr_grp, frameStructConst_inr_grp_inl,
      frameStructConst_inl_inl_inl_inr, frameStructConst_inl_inl_inr_inl,
      frameStructConst_inl_inl_inr_inr, frameStructConst_inl_inr_inr_inr,
      frameStructConst_inr_inr_inr, contDiffOn_const]
  · exact ContDiffOn.sum fun γ _ ↦ ContDiffOn.sum fun R _ ↦ (((contDiffOn_lambdaMat S γ A').mul
      (contDiffOn_projN_entry S (Sum.inl R) (Sum.inl B'))).sub ((contDiffOn_lambdaMat S γ B').mul
      (contDiffOn_projN_entry S (Sum.inl R) (Sum.inl A')))).mul
      (contDiffOn_pderiv_killingP S γ R T)
  · exact ((ContDiffOn.sum fun σ _ ↦ ContDiffOn.sum fun α _ ↦ ContDiffOn.sum fun β _ ↦
      (((contDiffOn_const.mul (contDiffOn_lambdaMat S β A')).mul
        (contDiffOn_lambdaMat S α B')).mul
        ((contDiffOn_killingFull_entry S σ (Sum.inr p)).of_le (by norm_num)))).neg).congr
      fun x hx ↦ frameStructConst_inl_inr_inl_inl_on_domain S hx a p A' B'
  · simp_rw [frameStructConst_inl_inr_inl_inr_eq_repGenV]
    exact ContDiffOn.sum fun α _ ↦ contDiffOn_const.mul (contDiffOn_lambdaMat S α A')
  · simp_rw [frameStructConst_inl_inr_inr_inl_eq_repGenV]
    exact (ContDiffOn.sum fun α _ ↦ contDiffOn_const.mul (contDiffOn_lambdaMat S α B')).neg
  all_goals exact (ContDiffOn.sum fun S_idx _ ↦ ContDiffOn.sum fun R_idx _ ↦
    ((contDiffOn_projN_entry S S_idx _).mul (contDiffOn_projN_entry S R_idx _)).mul
      (contDiffOn_twistedMechCurv_coord S a γ S_idx R_idx)).neg

/-- Group $C^\infty$ regularity of `frameStructConst` for fixed coordinate `x ∈ fullDomain S`. -/
theorem contMDiff_frameStructConst {x : CoordSpace nP nV} (hx : x ∈ fullDomain S)
    (E A B : BundleIdx nP nV nG) :
    ContMDiff I_G 𝓘(ℝ) ∞ (fun a ↦ frameStructConst S x a E A B) := by
  rcases E with (T | p) | γ <;> rcases A with (A' | r) | α <;> rcases B with (B' | s) | β <;>
    try exact contMDiff_const
  all_goals exact (ContMDiff.sum fun S_idx _ ↦ ContMDiff.sum fun R_idx _ ↦
    contMDiff_const.mul (contMDiff_twistedMechCurv S hx γ S_idx R_idx)).neg

/-- Joint $C^2$ regularity of `frameStructConst` on `fullDomain S ×ˢ Set.univ`. -/
theorem contMDiffAt_frameStructConst {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G)
    (E A B : BundleIdx nP nV nG) : ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2
      (fun p : CoordSpace nP nV × G ↦ frameStructConst S p.1 p.2 E A B) (x, a) := by
  rcases E with E' | γ
  · have h_ind : (fun p : CoordSpace nP nV × G ↦ frameStructConst S p.1 p.2 (Sum.inl E') A B) =
        fun p ↦ frameStructConst S p.1 a (Sum.inl E') A B := funext fun p ↦ by
      rcases E' with T | p' <;> rcases A with (A' | r) | α <;> rcases B with (B' | s) | β <;> rfl
    rw [h_ind]
    exact contMDiffAt_prod_coord S (contDiffOn_frameStructConst_coord S a (Sum.inl E') A B) hx a
  · rcases A with A' | α <;> rcases B with B' | β
    · exact (ContMDiffAt.sum (t := Finset.univ) fun S_idx _ ↦
        ContMDiffAt.sum (t := Finset.univ) fun R_idx _ ↦
          ((contMDiffAt_prod_coord S (contDiffOn_projN_entry S S_idx _) hx a).mul
            (contMDiffAt_prod_coord S (contDiffOn_projN_entry S R_idx _) hx a)).mul
            (contMDiffAt_twistedMechCurv S hx a γ S_idx R_idx)).neg
    all_goals simp only [frameStructConst_inr_inl_inr_grp, frameStructConst_inr_grp_inl,
      frameStructConst_inr_inr_inr, contMDiffAt_const]

end HorizontalLift

end Papers.arxiv_2302_06095

end
