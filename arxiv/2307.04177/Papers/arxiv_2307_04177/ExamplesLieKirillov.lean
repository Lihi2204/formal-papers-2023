module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bravetti, S. Grillo, J. C. Marrero, E.
   Padron, "Kirillov structures and reduction of Hamiltonian systems by scaling and standard
   symmetries", arXiv:2307.04177 (v1), https://arxiv.org/abs/2307.04177. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.PoissonManifold.Symplectic
public import Papers.arxiv_2307_04177.ExamplesLinear

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Lie–Kirillov Structure on `ℙ(𝔰𝔬(3)*)`

Formalizes the `𝔰𝔬(3)*` Lie–Poisson and projective Lie–Kirillov examples of Bravetti, Grillo,
Marrero, and Padrón, *"Kirillov structures and reduction of Hamiltonian systems by scaling and
standard symmetries"* (`arXiv:2307.04177v1`, Examples `ex:projective0`, `ex:linear`, and
`ex:2dlinear2`, eqs. `\label{Lie-Poisson}`, `\label{h1}`, `\label{21'}`).

## Main declarations

- `SO3DualChart`, `so3ProjQuotient`: open affine chart `{α ∈ 𝔰𝔬(3)* | α₂ ≠ 0}` and scaling quotient
  onto `ℝ²` modeling an affine chart of `ℙ(𝔰𝔬(3)*)`.
- `so3ChartPosBracket`, `so3ChartLiePoissonBracket`, `isPoissonSmoothMap_so3ChartPosBracket`,
  `isHomogeneousPoissonBracket_so3ChartLiePoissonBracket`: restriction of the canonical
  `EuclideanSpace.so3LiePoissonBracket` and its left-trivialized negation on `SO3DualChart`.
- `so3_lieKirillovBracket_linear`, `so3_symbolVectorField_comp_proj`,
  `so3_projective_ratio_formula`, `so3_projective_ratio_chart_e2_ne_zero`: Lie–Kirillov bracket on
  linear sections and the projective ratio evolution formula eq. `(\ref{21'})`.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Function Kirillov Manifold Set TauCeti VectorField
open scoped ContDiff Manifold Topology InnerProductSpace

namespace Papers.arxiv_2307_04177

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Lie–Kirillov Structure on `ℙ(𝔰𝔬(3)*)` (Examples `ex:projective0`, `ex:linear`) -/

/-- Open submanifold `{α ∈ 𝔰𝔬(3)* | α₂ ≠ 0}` of `EuclideanSpace ℝ (Fin 3)` carrying the linear
scaling action `s • α = (s : ℝ) • α` (`\label{2sc}`). -/
abbrev SO3DualChart : TopologicalSpace.Opens E3 :=
  ⟨{α : E3 | α 2 ≠ 0}, isOpen_ne_fun (EuclideanSpace.proj (2 : Fin 3)).continuous continuous_const⟩

local notation "SO3Fun" => C^∞⟮𝓘(ℝ, E3), SO3DualChart; ℝ⟯
local notation "e3" => EuclideanSpace.basisFun (Fin 3) ℝ

namespace SO3DualChart
scoped instance instNonempty : Nonempty SO3DualChart := ⟨⟨e3 2, by simp⟩⟩
scoped instance instNonemptySubtype : Nonempty {α : E3 // α ∈ (SO3DualChart : Set _)} :=
  ⟨⟨e3 2, by simp⟩⟩
/-- Bundled smooth inclusion `SO3DualChart → EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def inclMap : C^∞⟮𝓘(ℝ, E3), SO3DualChart; 𝓘(ℝ, E3), E3⟯ :=
  ⟨Subtype.val, contMDiff_subtype_val⟩
theorem contMDiff_coord (i : Fin 3) : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun α : SO3DualChart ↦ α.1 i) :=
  ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contMDiff (n := ∞)).comp contMDiff_subtype_val
/-- Linear scaling action `s • α = (s : ℝ) • α` of `ℝˣ` on `SO3DualChart` (`\label{2sc}`). -/
scoped instance instMulAction : MulAction ℝˣ SO3DualChart where
  smul s α := ⟨(s : ℝ) • α.1, mul_ne_zero s.ne_zero α.2⟩
  one_smul _ := Subtype.ext (one_smul ℝ _)
  mul_smul s t α := Subtype.ext (mul_smul (s : ℝ) (t : ℝ) α.1)
@[simp] theorem val_smul (s : ℝˣ) (α : SO3DualChart) :
    ((s • α : SO3DualChart) : E3) = (s : ℝ) • α.1 := rfl
scoped instance instContMDiffSMul : ContMDiffSMul 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) ∞ ℝˣ SO3DualChart where
  contMDiff_smul := contMDiff_opens_mk SO3DualChart
    ((Units.contMDiff_val.comp contMDiff_fst).smul (contMDiff_subtype_val.comp contMDiff_snd))
scoped instance instContMDiffConstSMul : ContMDiffConstSMul 𝓘(ℝ, E3) ∞ ℝˣ SO3DualChart :=
  ⟨fun s ↦ ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, ℝ)) s⟩
end SO3DualChart

open scoped SO3DualChart

/-- Construct a vector in `EuclideanSpace ℝ (Fin 3)` from three real coordinates. -/
@[expose] def mkSO3Vec (u v w : ℝ) : E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![u, v, w]

@[simp] lemma mkSO3Vec_apply_zero (u v w : ℝ) : mkSO3Vec u v w 0 = u := rfl
@[simp] lemma mkSO3Vec_apply_one (u v w : ℝ) : mkSO3Vec u v w 1 = v := rfl
@[simp] lemma mkSO3Vec_apply_two (u v w : ℝ) : mkSO3Vec u v w 2 = w := rfl

lemma so3Proj_section_mul (α : SO3DualChart) :
    Units.mk0 (α.1 2) α.2 •
      (⟨mkSO3Vec (α.1 0 / α.1 2) (α.1 1 / α.1 2) 1, one_ne_zero⟩ : SO3DualChart) = α := by
  apply Subtype.ext; ext i; fin_cases i
  · exact mul_div_cancel₀ _ α.2
  · exact mul_div_cancel₀ _ α.2
  · exact mul_one _

/-- Scaling quotient `so3ProjQuotient : {α ∈ 𝔰𝔬(3)* | α₂ ≠ 0} → ℝ²`, `α ↦ (α₀ / α₂, α₁ / α₂)`
modeling the affine chart `{α₂ ≠ 0}` of `ℙ(𝔰𝔬(3)*)`. -/
@[expose] def so3ProjQuotient :
    SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ 𝓘(ℝ, E3) SO3DualChart 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) := by
  have hlin : (fun uv : ℝ × ℝ ↦ mkSO3Vec uv.1 uv.2 1) =
      fun uv : ℝ × ℝ ↦ uv.1 • e3 0 + uv.2 • e3 1 + e3 2 := by
    funext uv; ext i; fin_cases i <;> simp
  have hsec0 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E3) ∞
      (fun uv : ℝ × ℝ ↦ uv.1 • e3 0 + uv.2 • e3 1 + e3 2) :=
    (((contDiff_fst.contMDiff (n := ∞)).smul (contMDiff_const (n := ∞))).add
      ((contDiff_snd.contMDiff (n := ∞)).smul (contMDiff_const (n := ∞)))).add
      (contMDiff_const (n := ∞))
  have hc2 := SO3DualChart.contMDiff_coord 2
  exact mkGlobalQuotient (fun α : SO3DualChart ↦ (α.1 0 / α.1 2, α.1 1 / α.1 2))
    (((SO3DualChart.contMDiff_coord 0).div₀ hc2 fun α ↦ α.2).prodMk_space
      ((SO3DualChart.contMDiff_coord 1).div₀ hc2 fun α ↦ α.2))
    (fun s α ↦ Prod.ext (mul_div_mul_left _ _ s.ne_zero) (mul_div_mul_left _ _ s.ne_zero))
    (fun _ _ α h ↦
      Units.ext (mul_right_cancel₀ α.2 (congrArg (fun γ : SO3DualChart ↦ γ.1 2) h)))
    (fun uv : ℝ × ℝ ↦ ⟨mkSO3Vec uv.1 uv.2 1, one_ne_zero⟩)
    (contMDiff_opens_mk SO3DualChart
      (g := fun uv : ℝ × ℝ ↦ (⟨mkSO3Vec uv.1 uv.2 1, one_ne_zero⟩ : SO3DualChart))
      (hlin.symm ▸ hsec0)) (fun _ ↦ by ext <;> simp) (fun α ↦ Units.mk0 (α.1 2) α.2)
    (ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val hc2) so3Proj_section_mul

@[simp] theorem so3ProjQuotient_proj (α : SO3DualChart) :
    so3ProjQuotient.proj α = (α.1 0 / α.1 2, α.1 1 / α.1 2) := by
  simp [so3ProjQuotient]

/-- Zero-extension of a smooth function on `SO3DualChart` to `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def so3Extend (f : SO3Fun) (x : E3) : ℝ := if h : x 2 ≠ 0 then f ⟨x, h⟩ else 0

lemma so3Extend_apply (f : SO3Fun) (α : SO3DualChart) : so3Extend f α.1 = f α := dite_eq_left α.2

lemma contDiffAt_so3Extend (f : SO3Fun) (α : SO3DualChart) : ContDiffAt ℝ ∞ (so3Extend f) α.1 := by
  have h2 : ContDiffAt ℝ ∞ (⇑f ∘ (SO3DualChart.openPartialHomeomorphSubtypeCoe ⟨α⟩).symm) α.1 := by
    rw [← contDiffWithinAt_univ]
    simpa [extChartAt, TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr]
      using (contMDiffAt_iff.mp (f.contMDiff α)).2
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [SO3DualChart.isOpen.mem_nhds α.2] with u hu
  have hmem : u ∈ (SO3DualChart.openPartialHomeomorphSubtypeCoe ⟨α⟩).target := by
    simpa [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe] using hu
  have hsymm : (SO3DualChart.openPartialHomeomorphSubtypeCoe ⟨α⟩).symm u = ⟨u, hu⟩ :=
    Subtype.ext ((SO3DualChart.openPartialHomeomorphSubtypeCoe ⟨α⟩).right_inv hmem)
  simp [so3Extend, (show u 2 ≠ 0 from hu), hsymm]

lemma mvfderiv_eq_fderiv_so3Extend (f : SO3Fun) (α : SO3DualChart) (v : TangentSpace 𝓘(ℝ, E3) α) :
    mvfderiv 𝓘(ℝ, E3) f α v = fderiv ℝ (so3Extend f) α.1 (openTangentEquiv α v) :=
  mvfderiv_opens_to_space (g := (f : SO3DualChart → ℝ)) (G := so3Extend f)
    (funext fun β ↦ (so3Extend_apply f β).symm)
    ((contDiffAt_so3Extend f α).differentiableAt (by simp)).hasFDerivAt v

/-- Coordinate directional derivation `∂_i` on `C^∞(SO3DualChart, ℝ)`. -/
@[expose] def so3ChartDeriv (i : Fin 3) : Derivation ℝ SO3Fun SO3Fun where
  toFun f :=
    ⟨fun α ↦ mvfderiv 𝓘(ℝ, E3) f α ((openTangentEquiv α).symm (e3 i)), fun α ↦ by
      have hcd := ((contDiffAt_so3Extend f α).fderiv_right (m := ∞) (n := ∞) (by simp)).clm_apply
        (contDiffAt_const (c := e3 i))
      exact (hcd.contMDiffAt.comp α (contMDiff_subtype_val α)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun β ↦ by
          simp only [mvfderiv_eq_fderiv_so3Extend, ContinuousLinearEquiv.apply_symm_apply,
            Function.comp_apply])⟩
  map_add' f g := ContMDiffMap.ext fun α ↦ by
    change mvfderiv _ (⇑f + ⇑g) α _ = mvfderiv _ ⇑f α _ + mvfderiv _ ⇑g α _
    rw [mvfderiv_add (f.contMDiff.mdifferentiableAt (by simp))
      (g.contMDiff.mdifferentiableAt (by simp)), add_apply]
  map_smul' r f := ContMDiffMap.ext fun α ↦ by
    change mvfderiv _ (r • ⇑f) α _ = r * mvfderiv _ ⇑f α _
    rw [mvfderiv_const_smul_field (⇑f) α r, smul_apply, smul_eq_mul]
  map_one_eq_zero' := ContMDiffMap.ext fun α ↦ by
    change mvfderiv _ (fun _ : SO3DualChart ↦ (1 : ℝ)) α _ = 0; simp [mvfderiv_const]
  leibniz' f g := ContMDiffMap.ext fun α ↦ by
    change mvfderiv _ (⇑f * ⇑g) α _ = f α * mvfderiv _ ⇑g α _ + g α * mvfderiv _ ⇑f α _
    rw [mvfderiv_mul (f.contMDiff.mdifferentiableAt (by simp))
      (g.contMDiff.mdifferentiableAt (by simp))]
    simp only [add_apply, smul_apply, smul_eq_mul]

lemma so3ChartDeriv_apply (i : Fin 3) (f : SO3Fun) (α : SO3DualChart) :
    so3ChartDeriv i f α = mvfderiv 𝓘(ℝ, E3) f α ((openTangentEquiv α).symm (e3 i)) := rfl

lemma so3ChartDeriv_comm (i j : Fin 3) (f : SO3Fun) :
    so3ChartDeriv i (so3ChartDeriv j f) = so3ChartDeriv j (so3ChartDeriv i f) := by
  ext α
  have hev (k : Fin 3) : so3Extend (so3ChartDeriv k f) =ᶠ[𝓝 α.1]
      fun u ↦ fderiv ℝ (so3Extend f) u (e3 k) := by
    filter_upwards [SO3DualChart.isOpen.mem_nhds α.2] with u hu
    rw [so3Extend_apply _ ⟨u, hu⟩, so3ChartDeriv_apply, mvfderiv_eq_fderiv_so3Extend,
      ContinuousLinearEquiv.apply_symm_apply]
  have hfd_f := ((contDiffAt_so3Extend f α).fderiv_right (m := ∞) (n := ∞)
    (by simp)).differentiableAt (by simp)
  have hiter (a b : Fin 3) : fderiv ℝ (fun u ↦ fderiv ℝ (so3Extend f) u (e3 b)) α.1 (e3 a) =
      fderiv ℝ (fderiv ℝ (so3Extend f)) α.1 (e3 a) (e3 b) := by
    rw [(hfd_f.hasFDerivAt.clm_apply (hasFDerivAt_const _ α.1)).fderiv]; simp
  rw [so3ChartDeriv_apply, mvfderiv_eq_fderiv_so3Extend, ContinuousLinearEquiv.apply_symm_apply,
    (hev j).fderiv_eq, so3ChartDeriv_apply, mvfderiv_eq_fderiv_so3Extend,
    ContinuousLinearEquiv.apply_symm_apply, (hev i).fderiv_eq, hiter i j, hiter j i]
  exact ((contDiffAt_so3Extend f α).isSymmSndFDerivAt (by simp)).eq _ _

/-- Coordinate projection `α ↦ α_i` as a smooth function on `SO3DualChart`. -/
@[expose] def so3CoordFun (i : Fin 3) : SO3Fun := ⟨fun α ↦ α.1 i, SO3DualChart.contMDiff_coord i⟩

lemma so3ChartDeriv_so3CoordFun (i j : Fin 3) :
    so3ChartDeriv i (so3CoordFun j) = if j = i then 1 else 0 := by
  ext α
  rw [so3ChartDeriv_apply,
    mvfderiv_opens_to_space (g := (so3CoordFun j : SO3DualChart → ℝ)) (funext fun _ ↦ rfl)
      (EuclideanSpace.proj j).hasFDerivAt, ContinuousLinearEquiv.apply_symm_apply,
    EuclideanSpace.basisFun_apply]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single]

/-- Restriction of the canonical `EuclideanSpace.so3LiePoissonBracket` (`{x₀, x₁} = x₂`, cyclic)
to the open submanifold `SO3DualChart = {α ∈ 𝔰𝔬(3)* | α₂ ≠ 0}`. -/
@[expose] def so3ChartPosBracket : SO3Fun →ₗ[ℝ] SO3Fun →ₗ[ℝ] SO3Fun :=
  so3CoordFun 2 • (LinearMap.wedgeBiderivation (so3ChartDeriv 1) (so3ChartDeriv 0)).restrictScalars
    ℝ + so3CoordFun 0 • (LinearMap.wedgeBiderivation (so3ChartDeriv 2)
    (so3ChartDeriv 1)).restrictScalars ℝ + so3CoordFun 1 • (LinearMap.wedgeBiderivation
    (so3ChartDeriv 0) (so3ChartDeriv 2)).restrictScalars ℝ

theorem so3ChartPosBracket_def (f g : SO3Fun) :
    so3ChartPosBracket f g =
      so3CoordFun 2 * (so3ChartDeriv 0 f * so3ChartDeriv 1 g -
          so3ChartDeriv 1 f * so3ChartDeriv 0 g) +
        so3CoordFun 0 * (so3ChartDeriv 1 f * so3ChartDeriv 2 g -
          so3ChartDeriv 2 f * so3ChartDeriv 1 g) +
        so3CoordFun 1 * (so3ChartDeriv 2 f * so3ChartDeriv 0 g -
          so3ChartDeriv 0 f * so3ChartDeriv 2 g) := by
  simp only [so3ChartPosBracket, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.restrictScalars_apply, LinearMap.wedgeBiderivation_apply, smul_eq_mul]

/-- The open inclusion `SO3DualChart.inclMap` is a smooth Poisson map from `so3ChartPosBracket`
to the canonical `EuclideanSpace.so3LiePoissonBracket`. -/
theorem isPoissonSmoothMap_so3ChartPosBracket :
    LinearMap.IsPoissonSmoothMap EuclideanSpace.so3LiePoissonBracket so3ChartPosBracket
      SO3DualChart.inclMap := by
  rw [LinearMap.isPoissonSmoothMap_iff]; intro F G; ext α
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hd (K : C^∞⟮𝓘(ℝ, E3), E3; ℝ⟯) (i : Fin 3) :
      so3ChartDeriv i (K.comp SO3DualChart.inclMap) α = lineDerivation ℝ (b i) K α.1 := by
    have hK := (K.contMDiff.contDiff.differentiable (by simp) α.1).hasFDerivAt
    rw [so3ChartDeriv_apply, mvfderiv_opens_to_space (g := ⇑(K.comp SO3DualChart.inclMap))
      (G := ⇑K) (funext fun _ ↦ rfl) hK, ContinuousLinearEquiv.apply_symm_apply,
      lineDerivation_apply_apply]; rfl
  have h1 := congrArg (fun k : SO3Fun ↦ k α)
    (so3ChartPosBracket_def (F.comp SO3DualChart.inclMap) (G.comp SO3DualChart.inclMap))
  have h2 := congrArg (fun k : C^∞⟮𝓘(ℝ, E3), E3; ℝ⟯ ↦ (k.comp SO3DualChart.inclMap) α)
    (EuclideanSpace.so3LiePoissonBracket_def F G)
  have hc (i : Fin 3) : b.smoothCoord i α.1 = so3CoordFun i α := by
    simp [b, so3CoordFun]
  have hincl : SO3DualChart.inclMap α = α.1 := rfl
  rw [h1, h2]
  simp only [ContMDiffMap.comp_apply, hincl, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
    ContMDiffMap.coe_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
    show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis = b from rfl, hd, hc]

theorem isPoissonBracket_so3ChartPosBracket : so3ChartPosBracket.IsPoissonBracket := by
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun f ↦ by rw [so3ChartPosBracket_def]; ring, fun f g h ↦ ?_, fun f g h ↦ ?_⟩
  · simp only [so3ChartPosBracket_def, map_add, map_sub, Derivation.leibniz, smul_eq_mul,
      so3ChartDeriv_so3CoordFun, ↓reduceIte, Fin.isValue, Fin.zero_ne_one, one_ne_zero,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    simp only [so3ChartDeriv_comm 1 0, so3ChartDeriv_comm 2 0, so3ChartDeriv_comm 2 1]; ring
  · simp only [so3ChartPosBracket_def, Derivation.leibniz, smul_eq_mul]; ring

/-- `so3ChartPosBracket` is `unitsRealCharacter`-homogeneous of degree `1` under scaling
`s • α = (s : ℝ) • α`. -/
theorem isHomogeneousPoissonBracket_so3ChartPosBracket :
    IsHomogeneousPoissonBracket unitsRealCharacter so3ChartPosBracket := by
  rw [isHomogeneousPoissonBracket_iff]
  refine ⟨isPoissonBracket_so3ChartPosBracket, fun s F G ↦ ContMDiffMap.ext fun α ↦ ?_⟩
  have hsmul : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (fun β : SO3DualChart ↦ s • β) α :=
    (contMDiff_const_smul (n := ∞) s α).mdifferentiableAt (by simp)
  have hsmul_deriv (K : SO3Fun) (i : Fin 3) :
      so3ChartDeriv i (K.comp (smulMap s)) α = (s : ℝ) * so3ChartDeriv i K (s • α) := by
    let v := (openTangentEquiv α).symm (e3 i)
    have hmf := mfderiv_opens_to_opens hsmul rfl ((hasFDerivAt_id α.1).const_smul (s : ℝ)) v
    simp only [v, ContinuousLinearEquiv.apply_symm_apply, smul_apply,
      ContinuousLinearMap.id_apply] at hmf
    have hmf' : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (fun β : SO3DualChart ↦ s • β) α v =
        (s : ℝ) • (openTangentEquiv (s • α)).symm (e3 i) :=
      (openTangentEquiv (s • α)).injective (by
        rw [hmf, map_smul, ContinuousLinearEquiv.apply_symm_apply])
    have hKcomp : ⇑(K.comp (smulMap s)) = ⇑K ∘ (fun β : SO3DualChart ↦ s • β) := by ext β; simp
    rw [so3ChartDeriv_apply, so3ChartDeriv_apply, hKcomp,
      mvfderiv_comp_apply α (K.contMDiff.mdifferentiableAt (by simp)) hsmul v, hmf',
      map_smul, smul_eq_mul]
  have h1 := congrArg (fun k : SO3Fun ↦ k α)
    (so3ChartPosBracket_def (F.comp (smulMap s)) (G.comp (smulMap s)))
  have h2 := congrArg (fun k : SO3Fun ↦ k (s • α)) (so3ChartPosBracket_def F G)
  have hcoord (i : Fin 3) (β : SO3DualChart) : so3CoordFun i β = β.1 i := rfl
  simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, ContMDiffMap.comp_apply,
    smulMap_apply, unitsRealCharacter_eval]
  rw [h1, h2]
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.add_apply,
    Pi.sub_apply, Pi.mul_apply, hsmul_deriv, hcoord, SO3DualChart.val_smul, PiLp.smul_apply,
    smul_eq_mul]; ring

/-- Left-trivialized `𝔰𝔬(3)*` Lie–Poisson bracket `-so3ChartPosBracket` matching eq.
`(\ref{Lie-Poisson})` of `arXiv:2307.04177v1` (`\{ξ₁^ℓ, ξ₂^ℓ\}_- = -([ξ₁, ξ₂])^ℓ`). -/
@[expose] def so3ChartLiePoissonBracket : SO3Fun →ₗ[ℝ] SO3Fun →ₗ[ℝ] SO3Fun := -so3ChartPosBracket

theorem isHomogeneousPoissonBracket_so3ChartLiePoissonBracket :
    IsHomogeneousPoissonBracket unitsRealCharacter so3ChartLiePoissonBracket :=
  isHomogeneousPoissonBracket_neg isHomogeneousPoissonBracket_so3ChartPosBracket

/-- Standard cross-product Lie bracket `[ξ, η] = ξ × η` on `𝔰𝔬(3) ≅ EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def so3Cross (ξ η : E3) : E3 :=
  mkSO3Vec (ξ 1 * η 2 - ξ 2 * η 1) (ξ 2 * η 0 - ξ 0 * η 2) (ξ 0 * η 1 - ξ 1 * η 0)

/-- Linear Hamiltonian `ξ^ℓ(α) = ⟨α, ξ⟩` on `SO3DualChart`. -/
@[expose] def so3LinearFun (ξ : E3) : SO3Fun :=
  ⟨fun α ↦ ⟪α.1, ξ⟫_ℝ, by
    have hfun : (fun α : SO3DualChart ↦ ⟪α.1, ξ⟫_ℝ) = (innerSL ℝ ξ : _ → ℝ) ∘ Subtype.val := by
      ext α; exact real_inner_comm ξ α.1
    rw [hfun]; exact ((innerSL ℝ ξ).contDiff.contMDiff (n := ∞)).comp contMDiff_subtype_val⟩

@[simp] theorem so3LinearFun_apply (ξ : E3) (α : SO3DualChart) :
    so3LinearFun ξ α = ⟪α.1, ξ⟫_ℝ := rfl

theorem so3LinearFun_mem_homogeneous (ξ : E3) :
    so3LinearFun ξ ∈ SmoothPrincipalQuotient.homogeneousFunctions
      (IP := 𝓘(ℝ, E3)) (P := SO3DualChart) unitsRealCharacter := by
  rw [SmoothPrincipalQuotient.mem_homogeneousFunctions]; intro s α
  simp [so3LinearFun, real_inner_smul_left]

private lemma so3ChartDeriv_so3LinearFun (i : Fin 3) (ξ : E3) (α : SO3DualChart) :
    so3ChartDeriv i (so3LinearFun ξ) α = ξ i := by
  have hcomp : (so3LinearFun ξ : SO3DualChart → ℝ) = (innerSL ℝ ξ : _ → ℝ) ∘ Subtype.val := by
    ext β; exact real_inner_comm ξ β.1
  rw [so3ChartDeriv_apply, mvfderiv_opens_to_space hcomp (innerSL ℝ ξ).hasFDerivAt,
    ContinuousLinearEquiv.apply_symm_apply, innerSL_apply_apply, EuclideanSpace.basisFun_apply]
  simp [EuclideanSpace.inner_single_right]

/-- Positive Lie–Poisson bracket on linear functions: `{ξ₁^ℓ, ξ₂^ℓ}_+ = ([ξ₁, ξ₂])^ℓ`. -/
theorem so3ChartPosBracket_linearFun (ξ₁ ξ₂ : E3) :
    so3ChartPosBracket (so3LinearFun ξ₁) (so3LinearFun ξ₂) = so3LinearFun (so3Cross ξ₁ ξ₂) := by
  ext α
  rw [congrArg (fun k : SO3Fun ↦ k α)
    (so3ChartPosBracket_def (so3LinearFun ξ₁) (so3LinearFun ξ₂))]
  have hcoord (i : Fin 3) (β : SO3DualChart) : so3CoordFun i β = β.1 i := rfl
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.add_apply,
    Pi.sub_apply, Pi.mul_apply, so3ChartDeriv_so3LinearFun, hcoord, so3LinearFun_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, star_trivial,
    so3Cross, mkSO3Vec_apply_zero, mkSO3Vec_apply_one, mkSO3Vec_apply_two]; ring

/-- Left-trivialized Lie–Poisson relation eq. `(\ref{Lie-Poisson})`:
`{ξ₁^ℓ, ξ₂^ℓ}_- = -([ξ₁, ξ₂])^ℓ`. -/
theorem so3ChartLiePoissonBracket_linearFun (ξ₁ ξ₂ : E3) :
    so3ChartLiePoissonBracket (so3LinearFun ξ₁) (so3LinearFun ξ₂) =
      -so3LinearFun (so3Cross ξ₁ ξ₂) := by
  rw [so3ChartLiePoissonBracket, LinearMap.neg_apply, LinearMap.neg_apply,
    so3ChartPosBracket_linearFun]

/-- Every linear Hamiltonian `ξ^ℓ` on `SO3DualChart` defines a Poisson scaling symmetry for
`so3ProjQuotient` and `so3ChartLiePoissonBracket`. -/
theorem isPoissonScalingAction_so3 (ξ : E3) :
    IsPoissonScalingAction so3ProjQuotient unitsRealCharacter
      so3ChartLiePoissonBracket (so3LinearFun ξ) :=
  ⟨isHomogeneousPoissonBracket_so3ChartLiePoissonBracket, so3LinearFun_mem_homogeneous ξ⟩

/-- Lie–Kirillov bracket on `Γ(L*) → ℙ(𝔰𝔬(3)*)` evaluated on linear sections:
`[h_{ξ₁}, h_{ξ₂}]_{scaling} = +h_{[ξ₁, ξ₂]}` (`scalingKirillovBracket`, Example `ex:linear`),
while `[h_{ξ₁}, h_{ξ₂}]_{paper} = -h_{[ξ₁, ξ₂]}` (`paperKirillovBracket`). -/
theorem so3_lieKirillovBracket_linear (ξ₁ ξ₂ : E3) :
    let h₁ := so3ProjQuotient.homogeneousToSectionFun unitsRealCharacter
      ⟨so3LinearFun ξ₁, so3LinearFun_mem_homogeneous ξ₁⟩
    let h₂ := so3ProjQuotient.homogeneousToSectionFun unitsRealCharacter
      ⟨so3LinearFun ξ₂, so3LinearFun_mem_homogeneous ξ₂⟩
    let h₁₂ := so3ProjQuotient.homogeneousToSectionFun unitsRealCharacter
      ⟨so3LinearFun (so3Cross ξ₁ ξ₂), so3LinearFun_mem_homogeneous (so3Cross ξ₁ ξ₂)⟩
    so3ProjQuotient.scalingKirillovBracket unitsRealCharacter
        isHomogeneousPoissonBracket_so3ChartLiePoissonBracket h₁ h₂ = h₁₂ ∧
    (isPoissonScalingAction_so3 ξ₁).paperKirillovBracket h₁ h₂ = -h₁₂ := by
  intro h₁ h₂ h₁₂
  constructor <;>
    (apply (so3ProjQuotient.homogeneousFunctionsEquivSections unitsRealCharacter).symm.injective
     apply Subtype.ext)
  · simp [h₁, h₂, h₁₂, so3ChartLiePoissonBracket_linearFun]
  · rw [map_neg, so3ProjQuotient.homogeneousFunctionsEquivSections_symm_apply,
      so3ProjQuotient.homogeneousFunctionsEquivSections_symm_apply,
      IsPoissonScalingAction.sectionToHomogeneousFun_paperKirillovBracket,
      so3ProjQuotient.sectionToHomogeneousFun_homogeneousToSectionFun,
      so3ProjQuotient.sectionToHomogeneousFun_homogeneousToSectionFun,
      so3ProjQuotient.sectionToHomogeneousFun_homogeneousToSectionFun,
      so3ChartLiePoissonBracket_linearFun]; rfl

/-- Equation `(\ref{h1})` (`arXiv:2307.04177v1`, Example `ex:projective0` Lie-group case):
`X_{h_ξ}(f) (p α) = {f ∘ p, ξ^ℓ}_- (α)` for every smooth `f : ℝ × ℝ → ℝ`. -/
theorem so3_symbolVectorField_comp_proj (ξ : E3) (f : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; ℝ⟯)
    (α : SO3DualChart) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) f (so3ProjQuotient.proj α)
        ((isPoissonScalingAction_so3 ξ).isKirillovBracket_paperKirillovBracket.symbolVectorField
          (isPoissonScalingAction_so3 ξ).reducedSection (so3ProjQuotient.proj α)) =
      so3ChartLiePoissonBracket (f.comp so3ProjQuotient.projMap) (so3LinearFun ξ) α := by
  rw [← (isPoissonScalingAction_so3 ξ).mfderiv_proj_systemHamiltonian α,
    ← mvfderiv_comp_apply α (f.contMDiff.mdifferentiableAt (by simp))
      ((so3ProjQuotient.contMDiff_proj α).mdifferentiableAt (by simp))]
  have hcomp : ⇑f ∘ so3ProjQuotient.proj = ⇑(f.comp so3ProjQuotient.projMap) := by ext β; simp
  rw [hcomp, mvfderiv_poissonHamiltonianRight]

/-- **Projective ratio formula eq. `(\ref{21'})`** (`arXiv:2307.04177v1`, Examples
`ex:projective0`/`ex:linear`/`ex:2dlinear2`): for `ξ, ζ, ν ∈ 𝔰𝔬(3)` and `r ∈ C^∞(ℝ², ℝ)`
agreeing near `α` with `ζ^ℓ / ν^ℓ` (`ν^ℓ(α) ≠ 0`),
`X_{h_ξ}(r)(p α) = (ζ^ℓ(α) * ([ν, ξ])^ℓ(α) - ν^ℓ(α) * ([ζ, ξ])^ℓ(α)) / (ν^ℓ(α))²`. -/
theorem so3_projective_ratio_formula (ξ ζ ν : E3) (r : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; ℝ⟯)
    {α : SO3DualChart} (hν : so3LinearFun ν α ≠ 0)
    (hr : (fun β : SO3DualChart ↦ r (so3ProjQuotient.proj β)) =ᶠ[𝓝 α]
      fun β ↦ so3LinearFun ζ β / so3LinearFun ν β) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) r (so3ProjQuotient.proj α)
        ((isPoissonScalingAction_so3 ξ).isKirillovBracket_paperKirillovBracket.symbolVectorField
          (isPoissonScalingAction_so3 ξ).reducedSection (so3ProjQuotient.proj α)) =
      (so3LinearFun ζ α * so3LinearFun (so3Cross ν ξ) α -
        so3LinearFun ν α * so3LinearFun (so3Cross ζ ξ) α) / (so3LinearFun ν α) ^ 2 := by
  rw [so3_symbolVectorField_comp_proj]
  have hν_open : {β : SO3DualChart | so3LinearFun ν β ≠ 0} ∈ 𝓝 α :=
    (isOpen_ne_fun (so3LinearFun ν).contMDiff.continuous continuous_const).mem_nhds hν
  have hmul_ev :
      ⇑((r.comp so3ProjQuotient.projMap) * so3LinearFun ν) =ᶠ[𝓝 α] ⇑(so3LinearFun ζ) := by
    filter_upwards [hr, hν_open] with β hβ hβν
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.comp_apply,
      SmoothPrincipalQuotient.projMap_apply]
    rw [hβ]; exact div_mul_cancel₀ _ hβν
  have hB := isHomogeneousPoissonBracket_so3ChartLiePoissonBracket.isPoissonBracket
  have hcongr := hB.apply_congr_of_mvfderiv_eq (g₁ := so3LinearFun ξ) (g₂ := so3LinearFun ξ)
    hmul_ev.mvfderiv_eq rfl
  have hleib := congrArg (fun k : SO3Fun ↦ k α)
    (hB.leibniz_left (r.comp so3ProjQuotient.projMap) (so3LinearFun ν) (so3LinearFun ξ))
  have hrα : r (so3ProjQuotient.proj α) = so3LinearFun ζ α / so3LinearFun ν α := hr.self_of_nhds
  rw [hleib] at hcongr
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply,
    ContMDiffMap.comp_apply, SmoothPrincipalQuotient.projMap_apply, hrα,
    so3ChartLiePoissonBracket_linearFun, ContMDiffMap.coe_neg, Pi.neg_apply] at hcongr
  field_simp [hν] at hcongr ⊢; linear_combination hcongr

/-- Global affine-chart specialization of eq. `(\ref{21'})` for `ν = e₂` (`r(ζ, e₂)(u, v) =
ζ₀ u + ζ₁ v + ζ₂`), together with nonvanishing (`= 1 ≠ 0` at `ξ = e₀, ζ = e₁, α = e₂`). -/
theorem so3_projective_ratio_chart_e2_ne_zero :
    let α₀ : SO3DualChart := ⟨e3 2, by simp⟩
    let rζ (ζ : E3) : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; ℝ⟯ :=
      ⟨fun uv ↦ ζ 0 * uv.1 + ζ 1 * uv.2 + ζ 2,
        ((contMDiff_const.mul contDiff_fst.contMDiff).add
          (contMDiff_const.mul contDiff_snd.contMDiff)).add contMDiff_const⟩
    let X (ξ : E3) :=
      (isPoissonScalingAction_so3 ξ).isKirillovBracket_paperKirillovBracket.symbolVectorField
        (isPoissonScalingAction_so3 ξ).reducedSection
    (∀ (ξ ζ : E3) (α : SO3DualChart),
      mvfderiv 𝓘(ℝ, ℝ × ℝ) (rζ ζ) (so3ProjQuotient.proj α) (X ξ (so3ProjQuotient.proj α)) =
        (so3LinearFun ζ α * so3LinearFun (so3Cross (e3 2) ξ) α -
          so3LinearFun (e3 2) α * so3LinearFun (so3Cross ζ ξ) α) / (so3LinearFun (e3 2) α) ^ 2) ∧
    mvfderiv 𝓘(ℝ, ℝ × ℝ) (rζ (e3 1)) (so3ProjQuotient.proj α₀)
      (X (e3 0) (so3ProjQuotient.proj α₀)) = 1 := by
  intro α₀ rζ X
  have he₂_val (β : SO3DualChart) : so3LinearFun (e3 2) β = β.1 2 := by
    simp [so3LinearFun, EuclideanSpace.inner_single_right]
  have hchart (ξ ζ : E3) (α : SO3DualChart) :
      mvfderiv 𝓘(ℝ, ℝ × ℝ) (rζ ζ) (so3ProjQuotient.proj α) (X ξ (so3ProjQuotient.proj α)) =
        (so3LinearFun ζ α * so3LinearFun (so3Cross (e3 2) ξ) α -
          so3LinearFun (e3 2) α * so3LinearFun (so3Cross ζ ξ) α) / (so3LinearFun (e3 2) α) ^ 2 := by
    refine so3_projective_ratio_formula ξ ζ (e3 2) (rζ ζ) (by rw [he₂_val]; exact α.2)
      (Filter.Eventually.of_forall fun β ↦ ?_)
    dsimp only; rw [he₂_val]
    have hζ : so3LinearFun ζ β = β.1 0 * ζ 0 + β.1 1 * ζ 1 + β.1 2 * ζ 2 := by
      simp [so3LinearFun, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      ring
    have hrζ (uv : ℝ × ℝ) : rζ ζ uv = ζ 0 * uv.1 + ζ 1 * uv.2 + ζ 2 := rfl
    rw [hζ, so3ProjQuotient_proj, hrζ]
    have hne : β.1 2 ≠ 0 := β.2; field_simp [hne]
  refine ⟨hchart, ?_⟩
  rw [hchart (e3 0) (e3 1) α₀]
  have h1 : so3LinearFun (e3 1) α₀ = 0 := by
    simp [so3LinearFun, α₀, EuclideanSpace.inner_single_right]
  have h2 : so3LinearFun (e3 2) α₀ = 1 := by
    simp [so3LinearFun, α₀, EuclideanSpace.inner_single_right]
  have h3 : so3LinearFun (so3Cross (e3 1) (e3 0)) α₀ = -1 := by
    simp [so3LinearFun, so3Cross, α₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three]
  rw [h1, h2, h3]; norm_num

end Papers.arxiv_2307_04177
