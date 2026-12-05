module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Wang, Cosmin G. Petra, "Local
   convergence of a sequential quadratic programming method for a class of nonsmooth nonconvex
   objectives", arXiv:2310.19286, https://arxiv.org/abs/2310.19286. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19286.Defs
public import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
public import PaperLib.Analysis.AnalyticOMinimality.PowerField.AnalyticStruct
public import PaperLib.Optimization.VariationalAnalysis.PolynomiallyBoundedKL
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.Equiv.Prod

import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Basic
import PaperLib.Analysis.AnalyticOMinimality.PowerField.AnalyticTame
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Fenchel Duality, Subanalyticity, and Potential KL Property (`arXiv:2310.19286`)

Formalizes Proposition 2.1 (`prop_conj`, `Twostage.tex:241-250`) and Section 4
(`Algorithm_local.tex:1-68`):
- `prop_conj`: conjugate–subgradient reciprocity `∂F* = (∂F)⁻¹` and Fenchel–Young relations.
- `coordGramMatrix`, `coordinateConjugate`, `fenchelConjugate_apply_equiv`: Gram-matrix coordinate
  transfer along `e : (Fin n → ℝ) ≃L[ℝ] E`.
- `prop_convex_subanalytic`: conjugate finiteness, convexity, `C¹` Lipschitz-gradient smoothness,
  and o-minimal definability (`prop:convex-subanalytic`).
- `isDefinableFun_of_isUpperC2RepOn_definable`: definability of upper-`C²` infima.
- `thm_upperC2andKL_of_definable`, `thm_upperC2andKL_analytic`, `thm_upperC2andKL`: Łojasiewicz
  (`θ ∈ [1/2, 1)`) and `IsSubdiffKLFun` for `upperC2Potential` (`thm:upperC2andKL`), plus
  `potentialKL_analytic_witness`.
-/

namespace Papers.arxiv_2310_19286

@[expose] public section

open Filter Set Optimization VariationalAnalysis VariationalAnalysis.OMinimalDefinable
  Real.OMinimalStructure
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

/-! ### 1. Conjugate–Subdifferential Reciprocity (`prop:conj`) -/

section ConjugateReciprocity

/-- Proposition 2.1 (`prop:conj`, `Twostage.tex:241-250`): for a proper, convex, lower
semicontinuous function `F : E → EReal` on a real Hilbert space, `∂F* = (∂F)⁻¹` and
`y ∈ ∂F(x) ↔ x ∈ ∂F*(y) ↔ F x + F* y = ⟪x, y⟫_ℝ`, while `⟪x, y⟫_ℝ ≤ F x + F* y` holds
everywhere. -/
theorem prop_conj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : E → EReal} (hprop : IsProperPotential F)
    (hconv : Convex ℝ {p : E × ℝ | F p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous F) (x y : E) :
    (y ∈ TauCeti.subdifferential (innerₗ E) F x ↔
      x ∈ TauCeti.subdifferential (innerₗ E) (TauCeti.fenchelConjugate (innerₗ E) F) y) ∧
    (x ∈ TauCeti.subdifferential (innerₗ E) (TauCeti.fenchelConjugate (innerₗ E) F) y ↔
      F x + TauCeti.fenchelConjugate (innerₗ E) F y = ((⟪x, y⟫_ℝ : ℝ) : EReal)) ∧
    ((⟪x, y⟫_ℝ : ℝ) : EReal) ≤ F x + TauCeti.fenchelConjugate (innerₗ E) F y := by
  have hbi := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hprop.ne_bot
  have hrec : y ∈ TauCeti.subdifferential (innerₗ E) F x ↔
      x ∈ TauCeti.subdifferential (innerₗ E) (TauCeti.fenchelConjugate (innerₗ E) F) y := by
    simpa only [flip_innerₗ] using (TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ E)
      (x := x) (y := y) (by simpa only [flip_innerₗ] using congrFun hbi x)).symm
  obtain ⟨x₀, hx₀⟩ := hprop.exists_ne_top
  refine ⟨hrec, hrec.symm.trans ?_, ?_⟩
  · rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ E), innerₗ_apply_apply]
  · simpa only [innerₗ_apply_apply] using TauCeti.le_add_fenchelConjugate (innerₗ E)
      (hprop.ne_bot x) (TauCeti.fenchelConjugate_ne_bot (innerₗ E) hx₀ y)

/-- Boundedness of `range ∂F* ⊆ D_set` and global `R`-Lipschitz continuity of `(F* ·).toReal` for
strongly convex `F = upperC2ConvReg f D_set σ` on `D_set ⊆ Metric.closedBall 0 R`
(`Algorithm_local.tex:18`). -/
theorem prop_upperC2ConvReg_fenchelConjugate_range_bounded {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {D_set : Set E} {σ μ : ℝ} {R : ℝ≥0}
    (hD_ne : D_set.Nonempty) (hD_sub : D_set ⊆ Metric.closedBall 0 R)
    (hlsc : LowerSemicontinuous (upperC2ConvReg f D_set σ)) (hμ : 0 < μ)
    (hstr : IsStronglyConvexWith μ (upperC2ConvReg f D_set σ)) :
    let F := upperC2ConvReg f D_set σ
    let Fstar := TauCeti.fenchelConjugate (innerₗ E) F
    let phi : E → ℝ := fun y ↦ (Fstar y).toReal
    (∀ y v, v ∈ TauCeti.subdifferential (innerₗ E) Fstar y ↔
      y ∈ TauCeti.subdifferential (innerₗ E) F v) ∧
      {v | (TauCeti.subdifferential (innerₗ E) F v).Nonempty} ⊆ D_set ∧
      {v | ∃ y, v ∈ TauCeti.subdifferential (innerₗ E) Fstar y} ⊆ D_set ∧
      Bornology.IsBounded {v | ∃ y, v ∈ TauCeti.subdifferential (innerₗ E) Fstar y} ∧
      (∀ y v, v ∈ TauCeti.subdifferential (innerₗ E) Fstar y → ‖v‖ ≤ R) ∧
      (∀ y, HasGradientAt phi (gradient phi y) y) ∧
      TauCeti.HasLipschitzGrad (1 / μ) phi (gradient phi) ∧ LipschitzWith R phi := by
  intro F Fstar phi
  have hprop := isProperPotential_upperC2ConvReg f hD_ne σ
  have hconv := hstr.convex_epigraph hμ.le
  have hrec : ∀ y v, v ∈ TauCeti.subdifferential (innerₗ E) Fstar y ↔
      y ∈ TauCeti.subdifferential (innerₗ E) F v := fun y v ↦
    (prop_conj hprop hconv hlsc v y).1.symm
  have hdom_F : {v : E | (TauCeti.subdifferential (innerₗ E) F v).Nonempty} ⊆ D_set := by
    rintro v ⟨y, hy⟩; by_contra hvD
    rw [TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ E)
      (upperC2ConvReg_of_notMem hvD)] at hy; exact hy
  have himg_sub : {v : E | ∃ y, v ∈ TauCeti.subdifferential (innerₗ E) Fstar y} ⊆ D_set :=
    fun v ⟨y, hy⟩ ↦ hdom_F ⟨y, (hrec y v).1 hy⟩
  have hv_norm : ∀ y v, v ∈ TauCeti.subdifferential (innerₗ E) Fstar y → ‖v‖ ≤ R := fun y v hv ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hD_sub (himg_sub ⟨y, hv⟩)
  obtain ⟨hfin, hga, hLipGrad, hsing, _, _⟩ :=
    isStronglyConvexWith_fenchelConjugate_gradient_spec hprop hconv hlsc hμ hstr
  have hcoe : ∀ y, Fstar y = ((phi y : ℝ) : EReal) := fun y ↦ (EReal.coe_toReal (hfin y)
    (TauCeti.fenchelConjugate_ne_bot (innerₗ E) (by
      dsimp [F]; rw [upperC2ConvReg_of_mem hD_ne.some_mem]; exact EReal.coe_ne_top _) y)).symm
  have hdiff_le : ∀ y₁ y₂ : E, phi y₁ - phi y₂ ≤ R * ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    have hsub1 : gradient phi y₁ ∈ TauCeti.subdifferential (innerₗ E) Fstar y₁ :=
      (hsing y₁).symm ▸ Set.mem_singleton _
    have hle := TauCeti.add_le_of_mem_subdifferential (innerₗ E) hsub1 y₂
    rw [hcoe y₁, hcoe y₂, innerₗ_apply_apply, real_inner_comm, ← EReal.coe_add,
      EReal.coe_le_coe_iff, ← neg_sub y₁ y₂, inner_neg_right] at hle
    exact (by linarith : phi y₁ - phi y₂ ≤ ⟪gradient phi y₁, y₁ - y₂⟫_ℝ).trans
      ((real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hv_norm y₁ _ hsub1) (norm_nonneg _)))
  exact ⟨hrec, hdom_F, himg_sub,
    (Metric.isBounded_closedBall (x := (0 : E)) (r := R)).subset (himg_sub.trans hD_sub),
    hv_norm, hga, by simpa [one_div] using hLipGrad, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      rw [Real.dist_eq, abs_sub_le_iff]; simp only [dist_eq_norm]
      exact ⟨hdiff_le y₁ y₂, by simpa [norm_sub_rev] using hdiff_le y₂ y₁⟩⟩

end ConjugateReciprocity

/-! ### 2. Coordinate Gram Transfer and `prop:convex-subanalytic` -/

section CoordinateTransfer

/-- Coordinate Gram linear map `(coordGramMatrix e v) i := ⟪e (Pi.single i 1), e v⟫_ℝ`
associated with a continuous linear equivalence `e : (Fin n → ℝ) ≃L[ℝ] E`. -/
noncomputable def coordGramMatrix {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : (Fin n → ℝ) ≃L[ℝ] E) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := ⟪e (Pi.single i 1), e v⟫_ℝ
  map_add' u v := by ext i; simp [map_add, inner_add_right]
  map_smul' r v := by ext i; simp [map_smul, real_inner_smul_right]

@[simp]
lemma coordGramMatrix_apply {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : (Fin n → ℝ) ≃L[ℝ] E) (v : Fin n → ℝ) (i : Fin n) :
    (coordGramMatrix e v) i = ⟪e (Pi.single i 1), e v⟫_ℝ := rfl

/-- Inner product in coordinates via `coordGramMatrix e`. -/
theorem inner_equiv_eq_sum_coordGramMatrix {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : (Fin n → ℝ) ≃L[ℝ] E) (u v : Fin n → ℝ) :
    ⟪e u, e v⟫_ℝ = ∑ i : Fin n, u i * (coordGramMatrix e v) i := by
  have hu : u = ∑ i : Fin n, u i • Pi.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu, map_sum, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, real_inner_smul_left, coordGramMatrix_apply]

/-- Standard dot-product Fenchel conjugate on `Fin n → ℝ`. -/
noncomputable def coordinateConjugate {n : ℕ} (φ : (Fin n → ℝ) → EReal) (y : Fin n → ℝ) : EReal :=
  ⨆ x : Fin n → ℝ, ((∑ i : Fin n, x i * y i : ℝ) : EReal) - φ x

lemma coordinateConjugate_def {n : ℕ} (φ : (Fin n → ℝ) → EReal) (y : Fin n → ℝ) :
    coordinateConjugate φ y =
      ⨆ x : Fin n → ℝ, ((∑ i : Fin n, x i * y i : ℝ) : EReal) - φ x := rfl

/-- Hilbert-space Fenchel conjugate pulled back along `e : (Fin n → ℝ) ≃L[ℝ] E` equals the
coordinate Fenchel conjugate evaluated at `coordGramMatrix e v`. -/
theorem fenchelConjugate_apply_equiv {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : (Fin n → ℝ) ≃L[ℝ] E) (F : E → EReal) (v : Fin n → ℝ) :
    TauCeti.fenchelConjugate (innerₗ E) F (e v) =
      coordinateConjugate (F ∘ e) (coordGramMatrix e v) := by
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun u ↦ ?_)
  · rw [innerₗ_apply_apply]; nth_rw 1 [← e.apply_symm_apply x]; nth_rw 2 [← e.apply_symm_apply x]
    rw [inner_equiv_eq_sum_coordGramMatrix]
    exact le_iSup (fun u ↦ ((∑ i, u i * (coordGramMatrix e v) i : ℝ) : EReal) - (F ∘ e) u) _
  · rw [← inner_equiv_eq_sum_coordGramMatrix]
    simpa only [innerₗ_apply_apply, Function.comp_apply] using
      le_iSup (fun x ↦ ((innerₗ E x (e v) : ℝ) : EReal) - F x) (e u)

/-- O-minimal definability of `F ∘ e` is preserved by the Hilbert-space Fenchel conjugate when
`F` is finite somewhere. -/
theorem isDefinableEReal_fenchelConjugate_comp_equiv {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : Real.OMinimalStructure} (e : (Fin n → ℝ) ≃L[ℝ] E)
    {F : E → EReal} (hF : IsDefinableEReal D (F ∘ e)) (hne : ∃ x₀ : E, F x₀ ≠ ⊤) :
    IsDefinableEReal D ((TauCeti.fenchelConjugate (innerₗ E) F) ∘ e) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hcomp := isDefinableEReal_comp_linearMap
    (isDefinableEReal_fenchelConjugate hF ⟨e.symm x₀, by simpa using hx₀⟩)
    (coordGramMatrix e)
  rwa [show (fun v ↦ ⨆ x, ((∑ i, x i * coordGramMatrix e v i : ℝ) : EReal) - (F ∘ e) x) =
    (TauCeti.fenchelConjugate (innerₗ E) F) ∘ e from
    funext fun v ↦ (fenchelConjugate_apply_equiv e F v).symm] at hcomp

/-- Proposition 4.1 (`prop:convex-subanalytic`, `Algorithm_local.tex:47-49`): for a proper,
lower semicontinuous, convex, `μ`-strongly convex (`0 < μ`) function `F : E → EReal` with
definable coordinate pullback `F ∘ e`, its conjugate `F*` is everywhere finite, convex,
continuously differentiable (`ContDiff ℝ 1`) with `μ⁻¹`-Lipschitz gradient, and definable in
`D`. -/
theorem prop_convex_subanalytic {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (e : (Fin n → ℝ) ≃L[ℝ] E)
    {D : Real.OMinimalStructure} {F : E → EReal} {μ : ℝ} (hμ : 0 < μ)
    (hprop : IsProperPotential F) (hlsc : LowerSemicontinuous F)
    (hconv : Convex ℝ {p : E × ℝ | F p.1 ≤ (p.2 : EReal)})
    (hstr : IsStronglyConvexWith μ F) (hdef : IsDefinableEReal D (F ∘ e)) :
    (∀ y : E, TauCeti.fenchelConjugate (innerₗ E) F y ≠ ⊥ ∧
      TauCeti.fenchelConjugate (innerₗ E) F y ≠ ⊤) ∧
    Convex ℝ {p : E × ℝ | TauCeti.fenchelConjugate (innerₗ E) F p.1 ≤ (p.2 : EReal)} ∧
    ContDiff ℝ 1 (fun z ↦ (TauCeti.fenchelConjugate (innerₗ E) F z).toReal) ∧
    (∀ y : E, DifferentiableAt ℝ (fun z ↦ (TauCeti.fenchelConjugate (innerₗ E) F z).toReal) y) ∧
    (∀ y : E, HasGradientAt (fun z ↦ (TauCeti.fenchelConjugate (innerₗ E) F z).toReal)
      (gradient (fun z ↦ (TauCeti.fenchelConjugate (innerₗ E) F z).toReal) y) y) ∧
    LipschitzWith (Real.toNNReal μ⁻¹)
      (gradient (fun z ↦ (TauCeti.fenchelConjugate (innerₗ E) F z).toReal)) ∧
    IsDefinableEReal D ((TauCeti.fenchelConjugate (innerₗ E) F) ∘ e) ∧
    D.IsDefinableFun Set.univ
      (fun v ↦ (TauCeti.fenchelConjugate (innerₗ E) F (e v)).toReal) := by
  obtain ⟨x₀, hx₀⟩ := hprop.exists_ne_top
  have hspec := isStronglyConvexWith_fenchelConjugate_gradient_spec hprop hconv hlsc hμ hstr
  have hFstar_def := isDefinableEReal_fenchelConjugate_comp_equiv e hdef ⟨x₀, hx₀⟩
  let φ : E → ℝ := fun z ↦ (TauCeti.fenchelConjugate (innerₗ E) F z).toReal
  have hfderiv : fderiv ℝ φ = fun y ↦ InnerProductSpace.toDual ℝ E (gradient φ y) :=
    funext fun y ↦ (hasGradientAt_iff_hasFDerivAt.1 (hspec.2.1 y)).fderiv
  have hc1 : ContDiff ℝ 1 φ := contDiff_one_iff_fderiv.2
    ⟨fun y ↦ (hspec.2.1 y).differentiableAt,
      hfderiv ▸ (InnerProductSpace.toDual ℝ E).continuous.comp hspec.2.2.2.2.2.continuous⟩
  exact ⟨fun y ↦ ⟨TauCeti.fenchelConjugate_ne_bot (innerₗ E) hx₀ y, hspec.1 y⟩,
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) F, hc1,
    fun y ↦ (hspec.2.1 y).differentiableAt, hspec.2.1, hspec.2.2.2.2.2, hFstar_def,
    isDefinableFun_toReal hFstar_def fun v ↦ hspec.1 (e v)⟩

end CoordinateTransfer

/-! ### 3. Definability of Upper-`C²` Representations and Coordinate Forms -/

section UpperC2Definability

/-- Pointwise infima of definable upper-`C²` representation families over nonempty parameter
sets are definable on `U`. -/
theorem isDefinableFun_of_isUpperC2RepOn_definable {D : Real.OMinimalStructure} {n m : ℕ}
    {E : Type*} (e : (Fin n → ℝ) → E) {U : Set (Fin n → ℝ)} {T : Set (Fin m → ℝ)}
    {p : (Fin m → ℝ) → E → ℝ} {f : E → ℝ}
    (hU : D.IsDefinable U) (hT_ne : T.Nonempty)
    (hp : D.IsDefinableFun {z : Fin (n + m) → ℝ | splitLeft z ∈ U ∧ splitRight z ∈ T}
      (fun z ↦ p (splitRight z) (e (splitLeft z))))
    (hglb : ∀ u ∈ U, IsGLB ((fun t ↦ p t (e u)) '' T) (f (e u))) :
    D.IsDefinableFun U (f ∘ e) := by
  have hfib_eq : ∀ u ∈ U, {r : ℝ | ∃ t : Fin m → ℝ,
        Fin.append u t ∈ {z : Fin (n + m) → ℝ | splitLeft z ∈ U ∧ splitRight z ∈ T} ∧
        r = p (splitRight (Fin.append u t)) (e (splitLeft (Fin.append u t)))} =
      (fun t ↦ p t (e u)) '' T := fun u hu ↦ by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_image, splitLeft_append, splitRight_append]
    exact ⟨fun ⟨t, ⟨_, ht⟩, hr⟩ ↦ ⟨t, ht, hr.symm⟩, fun ⟨t, ht, hr⟩ ↦ ⟨t, ⟨hu, ht⟩, hr.symm⟩⟩
  refine (Real.OMinimalStructure.isDefinableFun_parametric_sInf hU hp
    (fun u hu ↦ ⟨hT_ne.some, by simp [hu, hT_ne.some_mem]⟩)
    (fun u hu ↦ by rw [hfib_eq u hu]; exact (hglb u hu).bddBelow)).congr fun u hu ↦ ?_
  dsimp only; rw [hfib_eq u hu]; exact (hglb u hu).csInf_eq (hT_ne.image _)

private lemma isDefinableFun_finset_sum {D : Real.OMinimalStructure} {ι : Type*} {k : ℕ}
    {U : Set (Fin k → ℝ)} (hU : D.IsDefinable U) (s : Finset ι)
    {f : ι → (Fin k → ℝ) → ℝ} (hf : ∀ i ∈ s, D.IsDefinableFun U (f i)) :
    D.IsDefinableFun U (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsDefinableFun.const hU 0
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi))).congr fun x _ ↦ by rw [Finset.sum_insert ha]

private lemma isDefinableFun_inner_equiv_pair {D : Real.OMinimalStructure} {k n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : (Fin n → ℝ) ≃L[ℝ] E)
    {U : Set (Fin k → ℝ)} (hU : D.IsDefinable U) {a b : (Fin k → ℝ) → Fin n → ℝ}
    (ha : ∀ i : Fin n, D.IsDefinableFun U (fun z ↦ a z i))
    (hb : ∀ j : Fin n, D.IsDefinableFun U (fun z ↦ b z j)) :
    D.IsDefinableFun U (fun z ↦ ⟪e (a z), e (b z)⟫_ℝ) := by
  have hid : ∀ z : Fin k → ℝ, ⟪e (a z), e (b z)⟫_ℝ =
      ∑ i : Fin n, a z i * ∑ j : Fin n, ⟪e (Pi.single i 1), e (Pi.single j 1)⟫_ℝ * b z j := by
    intro z; rw [inner_equiv_eq_sum_coordGramMatrix]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (a z i * ·) ?_
    rw [coordGramMatrix_apply, real_inner_comm, inner_equiv_eq_sum_coordGramMatrix]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [coordGramMatrix_apply, real_inner_comm]; ring
  refine (isDefinableFun_finset_sum hU Finset.univ fun i _ ↦ (ha i).mul
    (isDefinableFun_finset_sum hU Finset.univ fun j _ ↦
      (IsDefinableFun.const hU _).mul (hb j))).congr fun z _ ↦ (hid z).symm

private lemma isDefinableFun_norm_sq_equiv {D : Real.OMinimalStructure} {k n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : (Fin n → ℝ) ≃L[ℝ] E)
    {U : Set (Fin k → ℝ)} (hU : D.IsDefinable U) {a : (Fin k → ℝ) → Fin n → ℝ}
    (ha : ∀ i : Fin n, D.IsDefinableFun U (fun z ↦ a z i)) :
    D.IsDefinableFun U (fun z ↦ ‖e (a z)‖ ^ 2) :=
  (isDefinableFun_inner_equiv_pair e hU ha ha).congr fun _ _ ↦ real_inner_self_eq_norm_sq _

end UpperC2Definability

/-! ### 4. Coordinate Equivalence for `PotentialSpace` and General Definable KL Theorem -/

section PotentialKLGeneral

/-- Canonical continuous linear equivalence splitting `Fin (p + m) → ℝ` into
`(Fin p → ℝ) × (Fin m → ℝ)`. -/
noncomputable def splitEquiv (p m : ℕ) : (Fin (p + m) → ℝ) ≃L[ℝ] (Fin p → ℝ) × (Fin m → ℝ) where
  toFun z := (splitLeft z, splitRight z)
  invFun q := Fin.append q.1 q.2
  left_inv z := append_splitLeft_splitRight z
  right_inv q := Prod.ext (splitLeft_append q.1 q.2) (splitRight_append q.1 q.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun :=
    (continuous_pi fun _ ↦ continuous_apply _).prodMk (continuous_pi fun _ ↦ continuous_apply _)
  continuous_invFun := continuous_pi fun k ↦ Fin.addCases
    (fun i ↦ by simp only [Fin.append_left]; exact (continuous_apply i).comp continuous_fst)
    (fun j ↦ by simp only [Fin.append_right]; exact (continuous_apply j).comp continuous_snd) k

@[simp]
lemma splitEquiv_apply (p m : ℕ) (z : Fin (p + m) → ℝ) :
    splitEquiv p m z = (splitLeft z, splitRight z) := rfl

@[simp]
lemma splitEquiv_symm_apply (p m : ℕ) (q : (Fin p → ℝ) × (Fin m → ℝ)) :
    (splitEquiv p m).symm q = Fin.append q.1 q.2 := by
  rw [(splitEquiv p m).symm_apply_eq]
  exact Prod.ext (splitLeft_append q.1 q.2).symm (splitRight_append q.1 q.2).symm

/-- Canonical continuous linear equivalence identifying `Fin (n + (n + n)) → ℝ` with
`PotentialSpace E = WithLp 2 (E × WithLp 2 (E × E))` along `e : (Fin n → ℝ) ≃L[ℝ] E`. -/
noncomputable def potentialCoordEquiv {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : (Fin n → ℝ) ≃L[ℝ] E) :
    (Fin (n + (n + n)) → ℝ) ≃L[ℝ] PotentialSpace E :=
  let ePair := (e.prodCongr e).trans (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm
  let eTriple := (e.prodCongr ePair).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ E (WithLp 2 (E × E))).symm
  ((splitEquiv n (n + n)).trans
    ((ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)).prodCongr (splitEquiv n n))).trans eTriple

@[simp]
lemma potentialCoordEquiv_apply {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : (Fin n → ℝ) ≃L[ℝ] E) (Z : Fin (n + (n + n)) → ℝ) :
    potentialCoordEquiv e Z = mkPotential (e (splitLeft Z))
      (e (splitLeft (splitRight Z))) (e (splitRight (splitRight Z))) := by
  simp only [potentialCoordEquiv, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.prodCongr_apply, splitEquiv_apply,
    WithLp.prodContinuousLinearEquiv_symm_apply]
  rfl

@[simp]
lemma potentialCoordEquiv_symm_apply {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : (Fin n → ℝ) ≃L[ℝ] E) (z : PotentialSpace E) :
    (potentialCoordEquiv e).symm z =
      Fin.append (e.symm z.fst) (Fin.append (e.symm z.snd.fst) (e.symm z.snd.snd)) := by
  rw [(potentialCoordEquiv e).symm_apply_eq, potentialCoordEquiv_apply]
  simp only [splitLeft_append, splitRight_append, ContinuousLinearEquiv.apply_symm_apply]; rfl

private lemma hasDerivAt_update_self {n : ℕ} (i : Fin n) (x : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Function.update x i s) (Pi.single i (1 : ℝ)) t := by
  have heq : (fun s : ℝ ↦ Function.update x i s) =
      fun s : ℝ ↦ Function.update x i 0 + s • Pi.single i (1 : ℝ) := by
    ext s j; by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
  rw [heq]; simpa using ((hasDerivAt_id t).smul_const _).const_add (Function.update x i 0)

/-- Coordinate partial derivatives and linearized constraints along `e : (Fin n → ℝ) ≃L[ℝ] E`. -/
theorem linearApproxCon_apply_equiv {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (e : (Fin n → ℝ) ≃L[ℝ] E)
    {c : E → ℝ} {w : Fin n → ℝ} (hc : DifferentiableAt ℝ (c ∘ e) w) (u : Fin n → ℝ) :
    (∀ k : Fin n, partialDeriv k (c ∘ e) w = ⟪∇ c (e w), e (Pi.single k 1)⟫_ℝ) ∧
    linearApproxCon c (e u) (e w) =
      (c ∘ e) w + ∑ k : Fin n, partialDeriv k (c ∘ e) w * (u k - w k) := by
  have hcE : DifferentiableAt ℝ c (e w) := by
    simpa only [Function.comp_def, e.apply_symm_apply] using
      (show DifferentiableAt ℝ (c ∘ e) (e.symm (e w)) by
        simpa only [e.symm_apply_apply] using hc).comp (e w) e.symm.differentiableAt
  have hfd_comp : fderiv ℝ (c ∘ e) w = (fderiv ℝ c (e w)).comp (e : (Fin n → ℝ) →L[ℝ] E) :=
    (hcE.hasFDerivAt.comp w e.hasFDerivAt).fderiv
  have hpd : ∀ k : Fin n, partialDeriv k (c ∘ e) w = ⟪∇ c (e w), e (Pi.single k 1)⟫_ℝ := fun k ↦ by
    have h0 : HasFDerivAt (c ∘ e) (fderiv ℝ (c ∘ e) w) (Function.update w k (w k)) := by
      simpa only [Function.update_eq_self] using hc.hasFDerivAt
    have hdrv := (h0.comp_hasDerivAt (w k) (hasDerivAt_update_self k w (w k))).deriv
    change partialDeriv k (c ∘ e) w = fderiv ℝ (c ∘ e) w (Pi.single k 1) at hdrv
    rw [hdrv, hfd_comp]; exact (inner_gradient_left (f := c) (x := e w)).symm
  refine ⟨hpd, ?_⟩
  rw [linearApproxCon_apply, ← map_sub, show u - w = ∑ k : Fin n, (u k - w k) • Pi.single k 1 from
    funext fun k ↦ by simp [Finset.sum_apply, Pi.single_apply], map_sum]
  simp only [map_smul, inner_sum, real_inner_smul_right, Function.comp_apply]
  exact congrArg (c (e w) + ·) (Finset.sum_congr rfl fun k _ ↦ by rw [hpd k, mul_comm])

/-- General definable KL theorem for `upperC2Potential`: over any polynomially bounded
o-minimal structure `D`, if `D_set` and `P.obj` on `D_set` are `D`-definable and the constraints
are locally `D`-definable and differentiable around every point, then `upperC2Potential` has the
subdifferential Łojasiewicz property with exponent `θ ∈ [1/2, 1)` at every finite point and is an
`IsSubdiffKLFun`. -/
theorem thm_upperC2andKL_of_definable {n : ℕ} {E ιEq ιIneq : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Finite ιEq] [Finite ιIneq]
    {D : Real.OMinimalStructure} (hPoly : D.IsPolynomiallyBounded)
    (e : (Fin n → ℝ) ≃L[ℝ] E) (P : NonlinearProgram E ιEq ιIneq) {D_set : Set E}
    (hD_ne : D_set.Nonempty) (hD_def : D.IsDefinable (e ⁻¹' D_set))
    (hobj_def : D.IsDefinableFun (e ⁻¹' D_set) (P.obj ∘ e))
    (hCon_loc : ∀ w : E, ∃ W : Set (Fin n → ℝ), IsOpen W ∧ D.IsDefinable W ∧ e.symm w ∈ W ∧
      (∀ i : ιEq, D.IsDefinableFun W (P.eqCon i ∘ e) ∧
        ∀ u ∈ W, DifferentiableAt ℝ (P.eqCon i ∘ e) u) ∧
      (∀ j : ιIneq, D.IsDefinableFun W (P.ineqCon j ∘ e) ∧
        ∀ u ∈ W, DifferentiableAt ℝ (P.ineqCon j ∘ e) u))
    (σ l : ℝ) :
    (∀ z₀ : PotentialSpace E, upperC2Potential P D_set σ l z₀ ≠ ⊤ →
      ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1,
        HasSubdiffLojasiewiczAt (upperC2Potential P D_set σ l) z₀ θ) ∧
    IsSubdiffKLFun (upperC2Potential P D_set σ l) := by
  classical
  let _ : Fintype ιEq := Fintype.ofFinite ιEq
  let _ : Fintype ιIneq := Fintype.ofFinite ιIneq
  have hUniv := IsDefinable.univ D (n + (n + n))
  have hp := IsDefinableFun.proj hUniv
  have h_u k := hp (Fin.castAdd (n + n) k)
  have h_v k := hp (Fin.natAdd n (Fin.castAdd n k))
  have h_w k := hp (Fin.natAdd n (Fin.natAdd n k))
  let q : (Fin (n + (n + n)) → ℝ) → ℝ := fun Z ↦
    -⟪e (splitLeft (splitRight Z)), e (splitLeft Z)⟫_ℝ +
      (σ / 2) * ‖e (splitLeft Z)‖ ^ 2 + (l / 2) * ‖e (splitLeft Z - splitRight (splitRight Z))‖ ^ 2
  have hq_def : D.IsDefinableFun Set.univ q :=
    (((isDefinableFun_inner_equiv_pair e hUniv h_v h_u).neg).add
      ((IsDefinableFun.const hUniv (σ / 2)).mul (isDefinableFun_norm_sq_equiv e hUniv h_u))).add
      ((IsDefinableFun.const hUniv (l / 2)).mul
        (isDefinableFun_norm_sq_equiv e hUniv fun k ↦ (h_u k).sub (h_w k)))
  have hF_def : IsDefinableEReal D ((upperC2ConvReg P.obj D_set σ) ∘ e) := by
    have hreg : D.IsDefinableFun (e ⁻¹' D_set) (fun u ↦ -P.obj (e u) + (σ / 2) * ‖e u‖ ^ 2) :=
      hobj_def.neg.add ((IsDefinableFun.const hD_def (σ / 2)).mul
        (isDefinableFun_norm_sq_equiv e hD_def fun k ↦ IsDefinableFun.proj hD_def k))
    rw [show (upperC2ConvReg P.obj D_set σ) ∘ e = fun u ↦ if u ∈ e ⁻¹' D_set then
        ((-P.obj (e u) + (σ / 2) * ‖e u‖ ^ 2 : ℝ) : EReal) else ⊤ from
      funext fun u ↦ by by_cases hu : e u ∈ D_set <;> simp [Set.mem_preimage, hu]]
    exact isDefinableEReal_coeOn hreg
  obtain ⟨x₀, hx₀⟩ := hD_ne
  let L_y : (Fin (n + (n + n)) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun Z ↦ splitLeft (splitRight Z), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  have hFstar_Z := isDefinableEReal_comp_linearMap
    (isDefinableEReal_fenchelConjugate_comp_equiv e hF_def
      ⟨x₀, by rw [upperC2ConvReg_of_mem hx₀]; exact EReal.coe_ne_top _⟩) L_y
  have hLoja : ∀ z₀ : PotentialSpace E, upperC2Potential P D_set σ l z₀ ≠ ⊤ →
      ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1,
        HasSubdiffLojasiewiczAt (upperC2Potential P D_set σ l) z₀ θ := by
    intro z₀ hz₀_top
    obtain ⟨W, hWo, hW_def, hw₀, hEq_W, hIneq_W⟩ := hCon_loc z₀.snd.snd
    let mapW : (Fin (n + (n + n)) → ℝ) → Fin n → ℝ := fun Z ↦ splitRight (splitRight Z)
    let U_W : Set (Fin (n + (n + n)) → ℝ) := {Z | mapW Z ∈ W}
    have hUW_def : D.IsDefinable U_W := hW_def.preimage_splitRight.preimage_splitRight
    have hmapW : D.IsDefinableMap U_W mapW :=
      ⟨hUW_def, fun k ↦ IsDefinableFun.proj hUW_def (Fin.natAdd n (Fin.natAdd n k))⟩
    have hlin_def : ∀ {c : E → ℝ}, D.IsDefinableFun W (c ∘ e) →
        (∀ u ∈ W, DifferentiableAt ℝ (c ∘ e) u) → D.IsDefinableFun U_W (fun Z ↦
          (c ∘ e) (mapW Z) + ∑ k : Fin n, partialDeriv k (c ∘ e) (mapW Z) *
            (splitLeft Z k - mapW Z k)) := by
      intro c hc_def hc_diff
      have hpd_W : ∀ k : Fin n, D.IsDefinableFun W (partialDeriv k (c ∘ e)) := fun k ↦ by
        refine (IsDefinableFun.partialDeriv hWo hc_def k).mono hW_def fun u hu ↦ ⟨hu, ?_⟩
        exact (show DifferentiableAt ℝ (c ∘ e) (Function.update u k (u k)) by
          simpa only [Function.update_eq_self] using hc_diff u hu).comp (u k)
          (hasDerivAt_update_self k u (u k)).differentiableAt
      exact (hc_def.comp_map hmapW (fun _ hZ ↦ hZ)).add
        (isDefinableFun_finset_sum hUW_def Finset.univ fun k _ ↦
          ((hpd_W k).comp_map hmapW (fun _ hZ ↦ hZ)).mul
            ((IsDefinableFun.proj hUW_def (Fin.castAdd (n + n) k)).sub
              (IsDefinableFun.proj hUW_def (Fin.natAdd n (Fin.natAdd n k)))))
    let C_loc : Set (Fin (n + (n + n)) → ℝ) := {Z | Z ∈ U_W ∧
      (∀ i : ιEq, (P.eqCon i ∘ e) (mapW Z) +
        ∑ k : Fin n, partialDeriv k (P.eqCon i ∘ e) (mapW Z) * (splitLeft Z k - mapW Z k) = 0) ∧
      (∀ j : ιIneq, 0 ≤ (P.ineqCon j ∘ e) (mapW Z) +
        ∑ k : Fin n, partialDeriv k (P.ineqCon j ∘ e) (mapW Z) * (splitLeft Z k - mapW Z k))}
    have hC_def : D.IsDefinable C_loc :=
      ((hUW_def.inter (IsDefinable.biInter_finset Finset.univ fun i _ ↦
        IsDefinable.eq_fun (hlin_def (hEq_W i).1 (hEq_W i).2)
          (IsDefinableFun.const hUW_def 0))).inter
        (IsDefinable.biInter_finset Finset.univ fun j _ ↦
          IsDefinable.le_fun (IsDefinableFun.const hUW_def 0)
            (hlin_def (hIneq_W j).1 (hIneq_W j).2))).of_eq (by
        ext Z; simp only [C_loc, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
          Finset.mem_univ, forall_const]
        exact ⟨fun ⟨⟨hU, hE⟩, hI⟩ ↦ ⟨hU, fun i ↦ (hE i).2, fun j ↦ (hI j).2⟩,
          fun ⟨hU, hE, hI⟩ ↦ ⟨⟨hU, fun i ↦ ⟨hU, hE i⟩⟩, fun j ↦ ⟨hU, hI j⟩⟩⟩)
    let φ_loc : (Fin (n + (n + n)) → ℝ) → EReal := fun Z ↦ ((q Z : ℝ) : EReal) +
      TauCeti.fenchelConjugate (innerₗ E) (upperC2ConvReg P.obj D_set σ)
        (e (splitLeft (splitRight Z))) + charIndicator C_loc Z
    have hφ_def : IsDefinableEReal D φ_loc :=
      isDefinableEReal_add (isDefinableEReal_add (isDefinableEReal_coe hq_def) hFstar_Z)
        (isDefinableEReal_charIndicator hC_def)
    let Z₀ : Fin (n + (n + n)) → ℝ := (potentialCoordEquiv e).symm z₀
    have hUW_open : IsOpen U_W := hWo.preimage (continuous_pi fun _ ↦ continuous_apply _)
    have hev : (upperC2Potential P D_set σ l) ∘ (potentialCoordEquiv e) =ᶠ[𝓝 Z₀] φ_loc := by
      filter_upwards [hUW_open.mem_nhds (by simpa only [U_W, mapW, Z₀,
        potentialCoordEquiv_symm_apply, splitRight_append, Set.mem_ofPred_eq] using hw₀)]
        with Z hZ
      have hlin_iff : WithLp.toLp 2 (e (splitLeft Z), e (mapW Z)) ∈ linearApproxSet P ↔
          Z ∈ C_loc := by
        simp only [mem_linearApproxSet_iff, C_loc, Set.mem_ofPred_eq, hZ, true_and]
        refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun j ↦ ?_)
        · change linearApproxCon (P.eqCon i) (e (splitLeft Z)) (e (mapW Z)) = 0 ↔ _
          rw [(linearApproxCon_apply_equiv e ((hEq_W i).2 (mapW Z) hZ) (splitLeft Z)).2]
        · change 0 ≤ linearApproxCon (P.ineqCon j) (e (splitLeft Z)) (e (mapW Z)) ↔ _
          rw [(linearApproxCon_apply_equiv e ((hIneq_W j).2 (mapW Z) hZ) (splitLeft Z)).2]
      have hchar : charIndicator (linearApproxSet P)
          (WithLp.toLp 2 (e (splitLeft Z), e (mapW Z))) = charIndicator C_loc Z := by
        by_cases hC : Z ∈ C_loc
        · rw [charIndicator_of_mem (hlin_iff.2 hC), charIndicator_of_mem hC]
        · rw [charIndicator_of_notMem (mt hlin_iff.1 hC), charIndicator_of_notMem hC]
      simp only [Function.comp_apply, potentialCoordEquiv_apply, upperC2Potential_def,
        mkPotential_fst, mkPotential_snd_fst, mkPotential_snd_snd, φ_loc, q]
      rw [← hchar, ← map_sub]
    obtain ⟨θ, hθ, hkl⟩ := hasSubdiffLojasiewiczAt_of_isDefinableEReal
      hPoly hφ_def (by rw [← hev.eq_of_nhds, Function.comp_apply,
        ContinuousLinearEquiv.apply_symm_apply]; exact hz₀_top)
    rw [← VariationalAnalysis.hasSubdiffLojasiewiczAt_congr_nhds hev,
      VariationalAnalysis.hasSubdiffLojasiewiczAt_comp_continuousLinearEquiv
        (potentialCoordEquiv e), ContinuousLinearEquiv.apply_symm_apply] at hkl
    exact ⟨θ, hθ, hkl⟩
  exact ⟨hLoja, fun z₀ ⟨_, hξ⟩ ↦ (hLoja z₀ hξ.2.1).choose_spec.2.hasLocalSubdiffKLAt⟩

end PotentialKLGeneral

/-! ### 5. Analytic Upper-`C²` Potential KL Theorem (`thm:upperC2andKL`) -/

section PotentialKLAnalytic

private lemma isDefinableFun_biUnion_finset {D : Real.OMinimalStructure} {ι : Type*} {k : ℕ}
    (s : Finset ι) {U : ι → Set (Fin k → ℝ)} {g : (Fin k → ℝ) → ℝ}
    (hU : ∀ i ∈ s, D.IsDefinableFun (U i) g) :
    D.IsDefinableFun (⋃ i ∈ s, U i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IsDefinable.empty D (k + 1)).of_eq (by ext z; simp)
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hU a (Finset.mem_insert_self a s)).glue
      (ih fun i hi ↦ hU i (Finset.mem_insert_of_mem hi)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma isDefinableFun_compact_of_analyticOnNhd {d : ℕ} {K O : Set (Fin d → ℝ)}
    {g : (Fin d → ℝ) → ℝ} (hK_comp : IsCompact K)
    (hK_def : Real.analyticOMinimalStructure.IsDefinable K)
    (hO_open : IsOpen O) (hKO : K ⊆ O) (hg : AnalyticOnNhd ℝ g O) :
    Real.analyticOMinimalStructure.IsDefinableFun K g := by
  have hpt : ∀ z : K, ∃ r > (0 : ℝ),
      Real.compactBox (fun i ↦ z.1 i - r) (fun i ↦ z.1 i + r) ⊆ O := fun z ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO_open z.1 (hKO z.2)
    refine ⟨ε / 2, half_pos hε, fun y hy ↦ hball ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro i
    have hyi := (Real.mem_compactBox_iff.mp hy) i; rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  choose r hr_pos hbox_sub using hpt
  let a : K → Fin d → ℝ := fun z i ↦ z.1 i - r z
  let b : K → Fin d → ℝ := fun z i ↦ z.1 i + r z
  obtain ⟨S, hS_cov⟩ := hK_comp.elim_finite_subcover
    (fun z : K ↦ Real.OpenBox (a z) (b z)) (fun z ↦ Real.isOpen_openBox (a z) (b z))
    fun z hz ↦ Set.mem_iUnion.2 ⟨⟨z, hz⟩,
      fun i ↦ ⟨by linarith [hr_pos ⟨z, hz⟩], by linarith [hr_pos ⟨z, hz⟩]⟩⟩
  refine (isDefinableFun_biUnion_finset S fun z _ ↦ isDefinableFun_compactBox_of_analyticOnNhd
    Real.analyticOMinimalStructure_isExpansion_restrictedAnalyticFamily
    (fun i ↦ by linarith [hr_pos z]) hO_open (hbox_sub z) hg).mono hK_def fun y hy ↦ ?_
  obtain ⟨z, hzS, hyz⟩ := Set.mem_iUnion₂.1 (hS_cov hy)
  exact Set.mem_iUnion₂.2 ⟨z, hzS, Real.mem_compactBox_iff.mpr fun i ↦ ⟨(hyz i).1.le, (hyz i).2.le⟩⟩

/-- Analytic potential KL theorem: if `D_set` is compact, nonempty, and `ℝ_an`-definable, `P.obj`
has an analytic upper-`C²` representation over a nonempty compact `ℝ_an`-definable parameter set
`T`, and all constraints are real-analytic everywhere, then `upperC2Potential P D_set σ l`
satisfies the subdifferential Łojasiewicz property with exponent `θ ∈ [1/2, 1)` at every finite
point and is an `IsSubdiffKLFun`. -/
theorem thm_upperC2andKL_analytic {n m : ℕ} {E ιEq ιIneq : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Finite ιEq] [Finite ιIneq]
    (e : (Fin n → ℝ) ≃L[ℝ] E) (P : NonlinearProgram E ιEq ιIneq) {D_set : Set E}
    (hD_ne : D_set.Nonempty) (hD_comp : IsCompact D_set)
    (hD_def : Real.analyticOMinimalStructure.IsDefinable (e ⁻¹' D_set))
    {T : Set (Fin m → ℝ)} (hT_ne : T.Nonempty) (hT_comp : IsCompact T)
    (hT_def : Real.analyticOMinimalStructure.IsDefinable T)
    {p : (Fin m → ℝ) → E → ℝ} {O_rep : Set ((Fin n → ℝ) × (Fin m → ℝ))}
    (hO_open : IsOpen O_rep) (hKT_sub : (e ⁻¹' D_set) ×ˢ T ⊆ O_rep)
    (hp_an : AnalyticOnNhd ℝ (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ p q.2 (e q.1)) O_rep)
    (hglb : ∀ u ∈ e ⁻¹' D_set, IsGLB ((fun t ↦ p t (e u)) '' T) (P.obj (e u)))
    (hEq : ∀ i : ιEq, AnalyticOnNhd ℝ (P.eqCon i) Set.univ)
    (hIneq : ∀ j : ιIneq, AnalyticOnNhd ℝ (P.ineqCon j) Set.univ)
    (σ l : ℝ) :
    (∀ z₀ : PotentialSpace E, upperC2Potential P D_set σ l z₀ ≠ ⊤ →
      ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1,
        HasSubdiffLojasiewiczAt (upperC2Potential P D_set σ l) z₀ θ) ∧
    IsSubdiffKLFun (upperC2Potential P D_set σ l) := by
  let D := Real.analyticOMinimalStructure
  let K : Set (Fin n → ℝ) := e ⁻¹' D_set
  let KT : Set (Fin (n + m) → ℝ) := {z | splitLeft z ∈ K ∧ splitRight z ∈ T}
  have hKT_comp : IsCompact KT := by
    rw [show KT = (splitEquiv n m) ⁻¹' (K ×ˢ T) from by ext z; simp [KT, K]]
    exact (splitEquiv n m).toHomeomorph.isCompact_preimage.mpr
      ((e.toHomeomorph.isCompact_preimage.mpr hD_comp).prod hT_comp)
  have hp_def : D.IsDefinableFun KT (fun z ↦ p (splitRight z) (e (splitLeft z))) :=
    isDefinableFun_compact_of_analyticOnNhd hKT_comp (IsDefinable.prod hD_def hT_def)
      (hO_open.preimage (splitEquiv n m).continuous) (fun _ hz ↦ hKT_sub hz) fun z hz ↦
      (hp_an ((splitEquiv n m) z) hz).comp
        ((splitEquiv n m : (Fin (n + m) → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin m → ℝ)).analyticAt z)
  have hobj_def : D.IsDefinableFun K (P.obj ∘ e) :=
    isDefinableFun_of_isUpperC2RepOn_definable e hD_def hT_ne hp_def hglb
  have hCon_loc : ∀ w : E, ∃ W : Set (Fin n → ℝ), IsOpen W ∧ D.IsDefinable W ∧ e.symm w ∈ W ∧
      (∀ i : ιEq, D.IsDefinableFun W (P.eqCon i ∘ e) ∧
        ∀ u ∈ W, DifferentiableAt ℝ (P.eqCon i ∘ e) u) ∧
      (∀ j : ιIneq, D.IsDefinableFun W (P.ineqCon j ∘ e) ∧
        ∀ u ∈ W, DifferentiableAt ℝ (P.ineqCon j ∘ e) u) := fun w ↦ by
    let a : Fin n → ℝ := fun k ↦ e.symm w k - 1
    let b : Fin n → ℝ := fun k ↦ e.symm w k + 1
    let W : Set (Fin n → ℝ) := Real.OpenBox a b
    have hW_def : D.IsDefinable W := Real.isDefinable_openBox D a b
    have hbox_con : ∀ {c : E → ℝ}, AnalyticOnNhd ℝ c Set.univ →
        D.IsDefinableFun W (c ∘ e) ∧ ∀ u ∈ W, DifferentiableAt ℝ (c ∘ e) u := fun {c} hc_an ↦ by
      have hce_an : AnalyticOnNhd ℝ (c ∘ e) Set.univ := fun u _ ↦
        (hc_an (e u) (Set.mem_univ _)).comp ((e : (Fin n → ℝ) →L[ℝ] E).analyticAt u)
      have hce_box : D.IsDefinableFun (Real.compactBox a b) (c ∘ e) :=
        isDefinableFun_compactBox_of_analyticOnNhd
          Real.analyticOMinimalStructure_isExpansion_restrictedAnalyticFamily
          (fun k ↦ by linarith) isOpen_univ (Set.subset_univ _) hce_an
      exact ⟨hce_box.mono hW_def fun u hu ↦ Real.mem_compactBox_iff.mpr fun k ↦
        ⟨(hu k).1.le, (hu k).2.le⟩, fun u _ ↦ (hce_an u (Set.mem_univ u)).differentiableAt⟩
    exact ⟨W, Real.isOpen_openBox a b, hW_def, fun k ↦ ⟨by linarith, by linarith⟩,
      fun i ↦ hbox_con (hEq i), fun j ↦ hbox_con (hIneq j)⟩
  exact thm_upperC2andKL_of_definable Real.isPolynomiallyBounded_analyticOMinimalStructure
    e P hD_ne hD_def hobj_def hCon_loc σ l

/-- Theorem 4.2 (`thm:upperC2andKL`, `Algorithm_local.tex:58-66`): under `HasUpperC2Objective` on
a compact convex `ℝ_an`-definable domain `D_set` with `hobj.rho < σ`, an analytic upper-`C²`
representation over a nonempty compact `ℝ_an`-definable parameter set `T`, and real-analytic
constraints, `upperC2ConvReg P.obj D_set σ` is `(σ - hobj.rho)`-strongly convex with `C¹`
everywhere-finite conjugate, and `upperC2Potential P D_set σ l` is finite with subdifferential
Łojasiewicz exponent `θ ∈ [1/2, 1)` on `linearApproxSet P` and `dom ∂L`, hence an
`IsSubdiffKLFun`. -/
theorem thm_upperC2andKL {n m : ℕ} {E ιEq ιIneq : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Finite ιEq] [Finite ιIneq]
    (e : (Fin n → ℝ) ≃L[ℝ] E) (P : NonlinearProgram E ιEq ιIneq) {O D_set : Set E}
    (hobj : HasUpperC2Objective P O D_set)
    (hD_def : Real.analyticOMinimalStructure.IsDefinable (e ⁻¹' D_set))
    {T : Set (Fin m → ℝ)} (hT_ne : T.Nonempty) (hT_comp : IsCompact T)
    (hT_def : Real.analyticOMinimalStructure.IsDefinable T)
    {p : (Fin m → ℝ) → E → ℝ} {O_rep : Set ((Fin n → ℝ) × (Fin m → ℝ))}
    (hO_open : IsOpen O_rep) (hKT_sub : (e ⁻¹' D_set) ×ˢ T ⊆ O_rep)
    (hp_an : AnalyticOnNhd ℝ (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ p q.2 (e q.1)) O_rep)
    (hglb : ∀ u ∈ e ⁻¹' D_set, IsGLB ((fun t ↦ p t (e u)) '' T) (P.obj (e u)))
    (hEq : ∀ i : ιEq, AnalyticOnNhd ℝ (P.eqCon i) Set.univ)
    (hIneq : ∀ j : ιIneq, AnalyticOnNhd ℝ (P.ineqCon j) Set.univ)
    {σ : ℝ} (hσ : hobj.rho < σ) (l : ℝ) :
    IsStronglyConvexWith (σ - hobj.rho) (upperC2ConvReg P.obj D_set σ) ∧
    ContDiff ℝ 1
      (fun y ↦ (TauCeti.fenchelConjugate (innerₗ E) (upperC2ConvReg P.obj D_set σ) y).toReal) ∧
    (∀ z₀ : PotentialSpace E, WithLp.toLp 2 (z₀.fst, z₀.snd.snd) ∈ linearApproxSet P →
      upperC2Potential P D_set σ l z₀ ≠ ⊤ ∧
      ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1,
        HasSubdiffLojasiewiczAt (upperC2Potential P D_set σ l) z₀ θ) ∧
    (∀ z₀ : PotentialSpace E, (limitingSubdiff (upperC2Potential P D_set σ l) z₀).Nonempty →
      ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1,
        HasSubdiffLojasiewiczAt (upperC2Potential P D_set σ l) z₀ θ) ∧
    IsSubdiffKLFun (upperC2Potential P D_set σ l) := by
  have hconv_D : ConvexOn ℝ D_set (fun x ↦ -P.obj x + (hobj.rho / 2) * ‖x‖ ^ 2) :=
    hobj.convexOn_reg.subset hobj.D_subset_U hobj.isConvex_D
  have hstr : IsStronglyConvexWith (σ - hobj.rho) (upperC2ConvReg P.obj D_set σ) :=
    isStronglyConvexWith_upperC2ConvReg hconv_D
  have hf_cont : ContinuousOn P.obj D_set := fun x hx ↦
    (hobj.locallyLipschitz_obj x (hobj.D_subset_O hx)).continuousAt.continuousWithinAt
  have hlsc : LowerSemicontinuous (upperC2ConvReg P.obj D_set σ) :=
    lowerSemicontinuous_upperC2ConvReg hobj.isCompact_D.isClosed hf_cont
  have hprop : IsProperPotential (upperC2ConvReg P.obj D_set σ) :=
    isProperPotential_upperC2ConvReg P.obj hobj.nonempty_D σ
  have hspec := isStronglyConvexWith_fenchelConjugate_gradient_spec hprop
    (hstr.convex_epigraph (sub_pos.2 hσ).le) hlsc (sub_pos.2 hσ) hstr
  let φ : E → ℝ :=
    fun y ↦ (TauCeti.fenchelConjugate (innerₗ E) (upperC2ConvReg P.obj D_set σ) y).toReal
  have hfderiv : fderiv ℝ φ = fun y ↦ InnerProductSpace.toDual ℝ E (gradient φ y) :=
    funext fun y ↦ (hasGradientAt_iff_hasFDerivAt.1 (hspec.2.1 y)).fderiv
  have hc1 : ContDiff ℝ 1 φ := contDiff_one_iff_fderiv.2
    ⟨fun y ↦ (hspec.2.1 y).differentiableAt,
      hfderiv ▸ (InnerProductSpace.toDual ℝ E).continuous.comp hspec.2.2.2.2.2.continuous⟩
  obtain ⟨hLoja, hKL⟩ := thm_upperC2andKL_analytic e P hobj.nonempty_D hobj.isCompact_D hD_def
    hT_ne hT_comp hT_def hO_open hKT_sub hp_an hglb hEq hIneq σ l
  refine ⟨hstr, hc1, fun z₀ hc ↦ ?_, fun z₀ ⟨_, hξ⟩ ↦ hLoja z₀ hξ.2.1, hKL⟩
  have hz_top : upperC2Potential P D_set σ l z₀ ≠ ⊤ := by
    rw [upperC2Potential_def, charIndicator_of_mem hc, add_zero]
    exact EReal.add_ne_top (EReal.coe_ne_top _) (hspec.1 z₀.snd.fst)
  exact ⟨hz_top, hLoja z₀ hz_top⟩

/-- Specialization of `thm_upperC2andKL` to `EuclideanSpace ℝ (Fin 2)` on `Metric.closedBall 0 R`
for nonsmooth upper-`C²` objectives `a * x₀ + c * |x₁| + (ρ / 2) * ‖x‖²` (`c ≤ 0`) and globally
real-analytic equality and inequality constraints. -/
theorem thm_upperC2andKL_closedBall_absModel {ιEq ιIneq : Type*} [Finite ιEq] [Finite ιIneq]
    (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) ιEq ιIneq) {a c ρ R : ℝ}
    (hc : c ≤ 0) (hR : 0 ≤ R)
    (hobj : HasUpperC2Objective P Set.univ (Metric.closedBall 0 R))
    (hobj_eq : P.obj = fun x ↦ a * x 0 + c * |x 1| + (ρ / 2) * ‖x‖ ^ 2)
    (hEq : ∀ i, AnalyticOnNhd ℝ (P.eqCon i) Set.univ)
    (hIneq : ∀ j, AnalyticOnNhd ℝ (P.ineqCon j) Set.univ)
    {σ : ℝ} (hσ : hobj.rho < σ) (l : ℝ) :
    let D_set : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 R
    let F := upperC2ConvReg P.obj D_set σ
    IsStronglyConvexWith (σ - hobj.rho) F ∧
      ContDiff ℝ 1 (fun y ↦ (TauCeti.fenchelConjugate
        (innerₗ (EuclideanSpace ℝ (Fin 2))) F y).toReal) ∧
      (∀ z₀ : PotentialSpace (EuclideanSpace ℝ (Fin 2)),
        WithLp.toLp 2 (z₀.fst, z₀.snd.snd) ∈ linearApproxSet P →
        upperC2Potential P D_set σ l z₀ ≠ ⊤ ∧
          ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1,
            HasSubdiffLojasiewiczAt (upperC2Potential P D_set σ l) z₀ θ) ∧
      (∀ z₀ : PotentialSpace (EuclideanSpace ℝ (Fin 2)),
        (limitingSubdiff (upperC2Potential P D_set σ l) z₀).Nonempty →
        ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1,
          HasSubdiffLojasiewiczAt (upperC2Potential P D_set σ l) z₀ θ) ∧
      IsSubdiffKLFun (upperC2Potential P D_set σ l) := by
  let e : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let D_set : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 R
  let T : Set (Fin 1 → ℝ) := Real.compactBox (fun _ ↦ c) (fun _ ↦ -c)
  let p : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun t x ↦ a * x 0 + t 0 * x 1 + (ρ / 2) * ‖x‖ ^ 2
  have hD_def : Real.analyticOMinimalStructure.IsDefinable (e ⁻¹' D_set) := by
    refine (IsDefinable.poly_le Real.analyticOMinimalStructure
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) (MvPolynomial.C (R ^ 2))).of_eq
      (Set.ext fun u ↦ ?_)
    have hnorm : ‖e u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [e]
    simp only [Set.mem_preimage, D_set, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq,
      map_add, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]
    exact ⟨fun hle ↦ by rw [← hnorm] at hle; exact le_of_sq_le_sq hle hR,
      fun hle ↦ by rw [← hnorm]; nlinarith [norm_nonneg (e u)]⟩
  have hp_an : AnalyticOnNhd ℝ (fun q : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ p q.2 (e q.1)) Set.univ := by
    intro q _
    have hq1 : ∀ i : Fin 2, AnalyticAt ℝ (fun r : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ r.1 i) q := fun i ↦
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)).analyticAt q
    have hq2 : AnalyticAt ℝ (fun r : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ r.2 0) q :=
      ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)).analyticAt q
    have heq : (fun r : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ p r.2 (e r.1)) = fun r ↦
        a * r.1 0 + r.2 0 * r.1 1 + (ρ / 2) * ((r.1 0) ^ 2 + (r.1 1) ^ 2) := by
      ext r; change a * (e r.1) 0 + r.2 0 * (e r.1) 1 + (ρ / 2) * ‖e r.1‖ ^ 2 = _
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [e]
    rw [heq]
    exact ((analyticAt_const.mul (hq1 0)).add (hq2.mul (hq1 1))).add
      (analyticAt_const.mul (((hq1 0).pow 2).add ((hq1 1).pow 2)))
  have hglb : ∀ u ∈ e ⁻¹' D_set, IsGLB ((fun t ↦ p t (e u)) '' T) (P.obj (e u)) := fun u _ ↦ by
    refine IsLeast.isGLB ⟨⟨fun _ ↦ if 0 ≤ (e u) 1 then c else -c, Real.mem_compactBox_iff.mpr
        fun _ ↦ by split_ifs <;> exact ⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
    · rw [hobj_eq]; dsimp only [p]; split_ifs with h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg (not_le.mp h)]; ring
    · rintro _ ⟨t, ht, rfl⟩
      have ht0 := (Real.mem_compactBox_iff.mp ht) 0
      have habs : |t 0 * (e u) 1| ≤ (-c) * |(e u) 1| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [ht0.1], ht0.2⟩)
          (abs_nonneg _)
      rw [hobj_eq]; dsimp only [p]; linarith [neg_le_of_abs_le habs]
  exact thm_upperC2andKL e P hobj hD_def
    ⟨0, Real.mem_compactBox_iff.mpr fun _ ↦ ⟨hc, neg_nonneg.mpr hc⟩⟩
    (by rw [Real.compactBox_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc)
    (isDefinable_pi_Icc _ _ _) isOpen_univ (Set.subset_univ _) hp_an hglb hEq hIneq hσ l

end PotentialKLAnalytic

/-! ### 6. Concrete Non-Vacuity Witness -/

section AnalyticNonVacuityWitness

/-- Coordinate projections on `EuclideanSpace ℝ (Fin 2)` are globally real-analytic. -/
lemma analyticOnNhd_e2_coord (k : Fin 2) :
    AnalyticOnNhd ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x k) Set.univ := fun x _ ↦
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).comp
    (EuclideanSpace.equiv (Fin 2) ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ))).analyticAt x

private lemma convexOn_e2_abs1 :
    ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 1|) :=
  ⟨convex_univ, fun u _ v _ s t hs ht _ ↦ by
    simp only [smul_eq_mul]; change |s * u 1 + t * v 1| ≤ _
    exact (abs_add_le _ _).trans_eq (by simp [abs_mul, abs_of_nonneg hs, abs_of_nonneg ht])⟩

/-- Upper-`C²` objective certificate on `Metric.closedBall 0 R` for planar nonsmooth models
`f(x) = a * x₀ + c * |x₁| + (ρ / 2) * ‖x‖²` with `c ≤ 0` and `0 < ρ`. -/
noncomputable def hasUpperC2Objective_closedBall_absModel {ιEq ιIneq : Type*}
    (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) ιEq ιIneq) (a c ρ R : ℝ)
    (hc : c ≤ 0) (hρ : 0 < ρ) (hR : 0 ≤ R)
    (hobj : P.obj = fun z ↦ a * z 0 + c * |z 1| + (ρ / 2) * ‖z‖ ^ 2) :
    HasUpperC2Objective P Set.univ (Metric.closedBall 0 R) :=
  have haff : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (-a) * z 0 + (-c) * |z 1|) :=
    by
      have hlin : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (-a) * z 0) :=
        ⟨convex_univ, fun u _ v _ s t _ _ _ ↦ by
          simp only [smul_eq_mul]; change (-a) * (s * u 0 + t * v 0) ≤ _; linarith⟩
      exact hlin.add (convexOn_e2_abs1.smul (neg_nonneg.2 hc))
  have hreg : ConvexOn ℝ Set.univ (fun z ↦ -P.obj z + (ρ / 2) * ‖z‖ ^ 2) :=
    haff.congr fun z _ ↦ by rw [hobj]; dsimp; ring
  { isOpen_O := isOpen_univ, nonempty_D := ⟨0, Metric.mem_closedBall_self hR⟩,
    isConvex_D := convex_closedBall 0 R, isCompact_D := isCompact_closedBall 0 R, rho := ρ,
    D_subset_O := Set.subset_univ _, U := Set.univ, isOpen_U := isOpen_univ, rho_pos := hρ,
    isConvex_U := convex_univ, D_subset_U := Set.subset_univ _, U_subset_O := Set.subset_univ _,
    upperC2_obj := fun _ _ ↦ ⟨Set.univ, Filter.univ_mem, convex_univ, ρ, hρ, hreg⟩,
    convexOn_reg := hreg, locallyLipschitz_obj := fun x _ ↦ by
      have h0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) := PiLp.continuous_apply 2 _ 0
      have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) := PiLp.continuous_apply 2 _ 1
      have hlip : IsLocallyLipschitzAt
          (-(fun z : EuclideanSpace ℝ (Fin 2) ↦ (-a) * z 0 + (-c) * |z 1|) +
            fun z ↦ (ρ / 2) * ‖z‖ ^ 2) x :=
        (isLocallyLipschitzAt_of_convexOn_of_continuousAt haff (by fun_prop)).neg.add
          (isLocallyLipschitzAt_of_convexOn_of_continuousAt
            (((convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2).smul (half_pos hρ).le)
            (by fun_prop))
      rwa [show -(fun z : EuclideanSpace ℝ (Fin 2) ↦ (-a) * z 0 + (-c) * |z 1|) +
        (fun z ↦ (ρ / 2) * ‖z‖ ^ 2) = P.obj by ext z; rw [hobj]; dsimp; ring] at hlip }

/-- Regularization modulus projection for `hasUpperC2Objective_closedBall_absModel`. -/
@[simp] lemma hasUpperC2Objective_closedBall_absModel_rho {ιEq ιIneq : Type*}
    (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) ιEq ιIneq) (a c ρ R : ℝ)
    (hc : c ≤ 0) (hρ : 0 < ρ) (hR : 0 ≤ R)
    (hobj : P.obj = fun z ↦ a * z 0 + c * |z 1| + (ρ / 2) * ‖z‖ ^ 2) :
    (hasUpperC2Objective_closedBall_absModel P a c ρ R hc hρ hR hobj).rho = ρ := rfl

/-- Clarke subdifferential membership at `x₁ = 0` for planar nonsmooth models
`f(z) = a * z₀ + c * |z₁| + (ρ / 2) * ‖z‖²` (`c < 0`, `|g₁| ≤ -c`, `g₀ = a + ρ * x₀`). -/
lemma mem_clarkeGradSubdiff_e2_absModel {f : EuclideanSpace ℝ (Fin 2) → ℝ} {a c ρ : ℝ}
    (hf : f = fun z ↦ a * z 0 + c * |z 1| + (ρ / 2) * ‖z‖ ^ 2) (hc : c < 0)
    {g x : EuclideanSpace ℝ (Fin 2)} (hx1 : x 1 = 0) (hg0 : g 0 = a + ρ * x 0)
    (hg1 : |g 1| ≤ -c) : g ∈ clarkeGradSubdiff f x := by
  subst hf
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hcont : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 1|) x :=
    (PiLp.continuous_apply 2 _ 1).abs.continuousAt
  have hu_le : |g 1 / c| ≤ 1 := by
    rw [abs_div, abs_of_neg hc]; exact (div_le_one (neg_pos.2 hc)).2 hg1
  have hu_mem : ((g 1 / c) • e₁) ∈ clarkeGradSubdiff (fun z ↦ |z 1|) x := by
    rw [clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn convexOn_e2_abs1 hcont]; intro y
    have he1 : ∀ z, ⟪e₁, z⟫_ℝ = z 1 := fun z ↦ by
      dsimp [e₁]; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [inner]
    rw [hx1, abs_zero, zero_add, real_inner_smul_left, inner_sub_right, he1, he1, hx1, sub_zero]
    exact (le_abs_self _).trans ((abs_mul (g 1 / c) (y 1)).trans_le
      (by simpa using mul_le_mul_of_nonneg_right hu_le (abs_nonneg (y 1))))
  have hsmul : (g 1 • e₁) ∈ clarkeGradSubdiff (fun z ↦ c * |z 1|) x := by
    rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ c * |z 1|) = c • fun z ↦ |z 1| from rfl,
      clarkeGradSubdiff_smul
        (isLocallyLipschitzAt_of_convexOn_of_continuousAt convexOn_e2_abs1 hcont) c]
    exact ⟨(g 1 / c) • e₁, hu_mem, by dsimp only; rw [smul_smul, mul_div_cancel₀ _ hc.ne]⟩
  have hsq : HasStrictFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (ρ / 2) * ‖z‖ ^ 2)
      (innerSL ℝ (ρ • x)) x := by
    convert (hasStrictFDerivAt_norm_sq x).const_mul (ρ / 2) using 1; ext v; simp; ring
  rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ a * z 0 + c * |z 1| + (ρ / 2) * ‖z‖ ^ 2) =
      (fun z ↦ c * |z 1|) + ((fun z ↦ ⟪a • e₀, z⟫_ℝ) + fun z ↦ (ρ / 2) * ‖z‖ ^ 2) by
      ext z; dsimp [e₀]; rw [real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
      simp [inner]; ring,
    clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt (by
      rw [map_add]; exact ((innerSL ℝ _).hasStrictFDerivAt).add hsq)]
  exact Set.mem_add.2 ⟨g 1 • e₁, hsmul, a • e₀ + ρ • x, rfl, by
    ext i; fin_cases i <;> simp [e₀, e₁, hx1, hg0]⟩

/-- Non-differentiability at `x₁ = 0` for planar nonsmooth models
`f(z) = a * z₀ + c * |z₁| + (ρ / 2) * ‖z‖²` with `c ≠ 0`. -/
lemma not_differentiableAt_e2_absModel {f : EuclideanSpace ℝ (Fin 2) → ℝ} {a c ρ : ℝ}
    (hf : f = fun z ↦ a * z 0 + c * |z 1| + (ρ / 2) * ‖z‖ ^ 2) (hc : c ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx1 : x 1 = 0) : ¬ DifferentiableAt ℝ f x := fun hdiff ↦ by
  subst hf
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hcomp := (show DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
    a * z 0 + c * |z 1| + (ρ / 2) * ‖z‖ ^ 2) (x + (0 : ℝ) • e₁) by simpa using hdiff).comp (0 : ℝ)
    ((differentiableAt_id.smul_const e₁).const_add x)
  have heq : (fun t : ℝ ↦ |t|) = fun t : ℝ ↦ c⁻¹ * ((a * (x + t • e₁) 0 + c * |(x + t • e₁) 1| +
      (ρ / 2) * ‖x + t • e₁‖ ^ 2) - a * x 0 - (ρ / 2) * ((x 0) ^ 2 + t ^ 2)) := funext fun t ↦ by
    rw [show ‖x + t • e₁‖ ^ 2 = (x 0) ^ 2 + t ^ 2 by
      simp [e₁, hx1, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]]
    simp [e₁, hx1]; field_simp [hc]; ring
  exact not_differentiableAt_abs_zero (heq ▸ ((hcomp.sub (by fun_prop)).sub
    (by fun_prop)).const_mul c⁻¹ : DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0)

private noncomputable def witnessKLProgram :
    NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 2) where
  obj x := -|x 1| + (1 / 2 : ℝ) * ‖x‖ ^ 2
  eqCon _ x := x 1 - Real.sin (x 0)
  ineqCon j x := if j = 0 then x 0 + 1 else 1 - x 0

/-- Concrete non-vacuity witness for `thm_upperC2andKL`: on `EuclideanSpace ℝ (Fin 2)`, with
nonsmooth upper-`C²` objective `f(x) = -|x₁| + ½‖x‖²` (`¬ DifferentiableAt ℝ f 0`, `ρ = 1 < 2 = σ`),
compact convex semialgebraic domain `D = closedBall 0 2`, and analytic nonlinear/affine
constraints `x₁ - sin(x₀) = 0`, `x₀ + 1 ≥ 0`, `1 - x₀ ≥ 0`, the potential `L(x, y, w)` with
`σ = 2`, `l = 1` satisfies `IsSubdiffKLFun` and `HasSubdiffLojasiewiczAt` at `(0, 0, 0)` for
some exponent `θ ∈ [1/2, 1)`. -/
theorem potentialKL_analytic_witness :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 2))
      (D_set : Set (EuclideanSpace ℝ (Fin 2))),
      D_set.Nonempty ∧ IsCompact D_set ∧ Convex ℝ D_set ∧ P.IsFeasible 0 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ D_set ∧ ¬ DifferentiableAt ℝ P.obj 0 ∧
      IsSubdiffKLFun (upperC2Potential P D_set 2 1) ∧
      ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1,
        HasSubdiffLojasiewiczAt (upperC2Potential P D_set 2 1) (mkPotential 0 0 0) θ := by
  have hobj_eq : witnessKLProgram.obj =
      fun x ↦ 0 * x 0 + (-1 : ℝ) * |x 1| + (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
    ext x; dsimp [witnessKLProgram]; ring
  let hobj := hasUpperC2Objective_closedBall_absModel witnessKLProgram 0 (-1) 1 2 (by norm_num)
    one_pos zero_le_two hobj_eq
  have hEq : ∀ i : Fin 1, AnalyticOnNhd ℝ (witnessKLProgram.eqCon i) Set.univ := fun i x _ ↦ by
    fin_cases i; exact (analyticOnNhd_e2_coord 1 x (Set.mem_univ _)).sub
      ((Real.analyticOnNhd_sin _ (Set.mem_univ _)).comp
        (analyticOnNhd_e2_coord 0 x (Set.mem_univ _)))
  have hIneq : ∀ j : Fin 2, AnalyticOnNhd ℝ (witnessKLProgram.ineqCon j) Set.univ := fun j x _ ↦ by
    fin_cases j
    · exact (analyticOnNhd_e2_coord 0 x (Set.mem_univ _)).add analyticAt_const
    · exact analyticAt_const.sub (analyticOnNhd_e2_coord 0 x (Set.mem_univ _))
  obtain ⟨_, _, hLoja_lin, _, hKL⟩ := thm_upperC2andKL_closedBall_absModel witnessKLProgram
    (by norm_num) zero_le_two hobj hobj_eq hEq hIneq (σ := 2) one_lt_two 1
  have hfeas : witnessKLProgram.IsFeasible 0 := by
    rw [witnessKLProgram.isFeasible_iff]
    exact ⟨fun i ↦ by fin_cases i; simp [witnessKLProgram],
      fun j ↦ by fin_cases j <;> simp [witnessKLProgram]⟩
  have hlin0 : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), 0) ∈
      linearApproxSet witnessKLProgram := by
    rw [mem_linearApproxSet_iff]
    exact ⟨fun i ↦ by fin_cases i; simp [witnessKLProgram],
      fun j ↦ by fin_cases j <;> simp [witnessKLProgram]⟩
  exact ⟨witnessKLProgram, Metric.closedBall 0 2, hobj.nonempty_D, hobj.isCompact_D,
    hobj.isConvex_D, hfeas, Metric.mem_closedBall_self (by norm_num),
    not_differentiableAt_e2_absModel hobj_eq (by norm_num) rfl, hKL,
    (hLoja_lin (mkPotential 0 0 0) hlin0).2⟩

end AnalyticNonVacuityWitness

end

end Papers.arxiv_2310_19286
