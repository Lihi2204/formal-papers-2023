module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian P. C. Lim, "An unitary
   representation of inhomogeneous ${\rm SL}(2,\mathbb{C})$ using surfaces in $\mathbb{R}^4$",
   arXiv:2303.00156 (v1), https://arxiv.org/abs/2303.00156. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Topology.Algebra.SeparationQuotient.Basic
public import Mathlib.Topology.Bases
public import Papers.arxiv_2303_00156.SurfaceVectorSpace

import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.FinCases

/-!
# Quantum Hilbert Space (`ℋ`) and Non-Separability

Formalizes the Hilbert-space completion `QuantumHilbertSpace 𝒱` ($\mathscr{H}$, Section 3,
Definition `d.inn.2`, and the non-separability proposition `main.tex:335-341`) of Adrian P. C. Lim,
*An unitary representation of inhomogeneous $\mathrm{SL}(2, \mathbb{C})$ using surfaces in
$\mathbb{R}^4$* (`arXiv:2303.00156v1`), under standard Lean axioms:

- `QuantumHilbertSpace 𝒱`: completion of the separation quotient of `SurfaceVectorSpace 𝒱` with
  canonical linear isometry `toHilbert` (`toHilbertCLM`), piece embedding `ofSurfacePiece`, and
  multi-piece section embedding `SurfaceSection.toHilbert`.
- Norm evaluations for general constant rectangular sections (`inner_ofSurfacePiece_eq_const_rect`)
  and concrete `n = 2` multi-piece sections (`norm_sq_twoSliceUnitSection`,
  `norm_sq_twoFrameSection`).
- Proposition `main.tex:335-341`: non-separability (`not_separableSpace_quantumHilbertSpace`)
  whenever `𝒱` is nontrivial.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_00156

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

/-! ### `QuantumHilbertSpace 𝒱` and Canonical Embeddings -/

/-- The quantum Hilbert space $\mathscr{H}$ (`main.tex:328`), obtained as the Hilbert-space
completion of the separation quotient of the pre-Hilbert space `SurfaceVectorSpace 𝒱`. -/
abbrev QuantumHilbertSpace (𝒱 : Type*) [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱] :
    Type _ :=
  UniformSpace.Completion (SeparationQuotient (SurfaceVectorSpace 𝒱))

section QuantumHilbertSpaceProps

variable {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]

/-- Canonical continuous `ℂ`-linear map `SurfaceVectorSpace 𝒱 →L[ℂ] QuantumHilbertSpace 𝒱`. -/
def toHilbertCLM : SurfaceVectorSpace 𝒱 →L[ℂ] QuantumHilbertSpace 𝒱 :=
  (UniformSpace.Completion.toComplL :
    SeparationQuotient (SurfaceVectorSpace 𝒱) →L[ℂ] QuantumHilbertSpace 𝒱).comp
    (SeparationQuotient.mkCLM ℂ (SurfaceVectorSpace 𝒱))

/-- Canonical map sending a vector in `SurfaceVectorSpace 𝒱` to `QuantumHilbertSpace 𝒱`. -/
def toHilbert (u : SurfaceVectorSpace 𝒱) : QuantumHilbertSpace 𝒱 :=
  toHilbertCLM u

theorem toHilbert_def (u : SurfaceVectorSpace 𝒱) :
    toHilbert u = toHilbertCLM u := by rfl

/-- Embed an elementary section `SurfacePieceSection 𝒱` directly into `QuantumHilbertSpace 𝒱`. -/
def ofSurfacePiece (s : SurfacePieceSection 𝒱) : QuantumHilbertSpace 𝒱 :=
  toHilbert (elemVector s)

theorem ofSurfacePiece_def (s : SurfacePieceSection 𝒱) :
    ofSurfacePiece s = toHilbert (elemVector s) := by rfl

/-- Physics-convention sesquilinear inner product `hilbertSesqInner x y = ⟪y, x⟫_ℂ` on
`QuantumHilbertSpace 𝒱`, linear in the first argument and conjugate-linear in the second. -/
def hilbertSesqInner (x y : QuantumHilbertSpace 𝒱) : ℂ := ⟪y, x⟫_ℂ

theorem hilbertSesqInner_def (x y : QuantumHilbertSpace 𝒱) :
    hilbertSesqInner x y = ⟪y, x⟫_ℂ := by rfl

theorem hilbertSesqInner_eq_star_inner (x y : QuantumHilbertSpace 𝒱) :
    hilbertSesqInner x y = star ⟪x, y⟫_ℂ := by
  rw [hilbertSesqInner_def, RCLike.star_def, inner_conj_symm]

@[simp]
theorem toHilbert_zero : toHilbert (0 : SurfaceVectorSpace 𝒱) = 0 := by
  change toHilbertCLM (0 : SurfaceVectorSpace 𝒱) = 0
  exact toHilbertCLM.map_zero

@[simp]
theorem toHilbert_add (u v : SurfaceVectorSpace 𝒱) :
    toHilbert (u + v) = toHilbert u + toHilbert v :=
  toHilbertCLM.map_add u v

@[simp]
theorem toHilbert_neg (u : SurfaceVectorSpace 𝒱) :
    toHilbert (-u) = -toHilbert u :=
  toHilbertCLM.map_neg u

@[simp]
theorem toHilbert_sub (u v : SurfaceVectorSpace 𝒱) :
    toHilbert (u - v) = toHilbert u - toHilbert v :=
  toHilbertCLM.map_sub u v

@[simp]
theorem toHilbert_smul (c : ℂ) (u : SurfaceVectorSpace 𝒱) :
    toHilbert (c • u) = c • toHilbert u :=
  toHilbertCLM.map_smul c u

@[simp]
theorem inner_toHilbert (u v : SurfaceVectorSpace 𝒱) :
    ⟪toHilbert u, toHilbert v⟫_ℂ = ⟪u, v⟫_ℂ := by
  change ⟪((SeparationQuotient.mk u : SeparationQuotient (SurfaceVectorSpace 𝒱)) :
      QuantumHilbertSpace 𝒱),
    ((SeparationQuotient.mk v : SeparationQuotient (SurfaceVectorSpace 𝒱)) :
      QuantumHilbertSpace 𝒱)⟫_ℂ = ⟪u, v⟫_ℂ
  rw [UniformSpace.Completion.inner_coe, SeparationQuotient.inner_mk_mk]

@[simp]
theorem norm_toHilbert (u : SurfaceVectorSpace 𝒱) : ‖toHilbert u‖ = ‖u‖ := by
  change ‖((SeparationQuotient.mk u : SeparationQuotient (SurfaceVectorSpace 𝒱)) :
      QuantumHilbertSpace 𝒱)‖ = ‖u‖
  rw [UniformSpace.Completion.norm_coe, SeparationQuotient.norm_mk]

@[simp]
theorem hilbertSesqInner_toHilbert (u v : SurfaceVectorSpace 𝒱) :
    hilbertSesqInner (toHilbert u) (toHilbert v) = surfaceSesqInner u v := by
  rw [hilbertSesqInner_def, inner_toHilbert, surfaceSesqInner_def]

@[simp]
theorem hilbertSesqInner_ofSurfacePiece (s₁ s₂ : SurfacePieceSection 𝒱) :
    hilbertSesqInner (ofSurfacePiece s₁) (ofSurfacePiece s₂) =
      surfaceSesqInner (elemVector s₁) (elemVector s₂) := by
  rw [ofSurfacePiece_def, ofSurfacePiece_def, hilbertSesqInner_toHilbert]

theorem toHilbert_denseRange : DenseRange (toHilbert (𝒱 := 𝒱)) := by
  have hcomp : (toHilbert (𝒱 := 𝒱)) =
      ((↑) : SeparationQuotient (SurfaceVectorSpace 𝒱) → QuantumHilbertSpace 𝒱) ∘
        SeparationQuotient.mk := rfl
  rw [DenseRange, hcomp, Set.range_comp, SeparationQuotient.surjective_mk.range_eq,
    Set.image_univ]
  exact UniformSpace.Completion.denseRange_coe

theorem completeSpace_quantumHilbertSpace : CompleteSpace (QuantumHilbertSpace 𝒱) :=
  inferInstance

/-! ### Norm Evaluations on Rectangular Pieces -/

/-- General inner-product formula for any `SurfacePieceSection 𝒱` that takes a constant value `v`
on a space-like rectangle `rectParam Λ a₀ a b₂ b₃ '' Q` (`openUnitSquare ⊆ Q ⊆ unitSquare`). -/
theorem inner_ofSurfacePiece_eq_const_rect {s : SurfacePieceSection 𝒱}
    {Λ : LorentzGroup4} {a₀ a : Spacetime} {b₂ b₃ : ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin 2))}
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = s.frame.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = s.frame.f₁)
    (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (hopen : openUnitSquare ⊆ Q) (hsub : Q ⊆ unitSquare)
    (hS : s.surface = rectParam Λ a₀ a b₂ b₃ '' Q)
    {v : WithLp 2 (TauCeti.Complexification 𝒱)}
    (hfield : ∀ x ∈ s.surface, s.field x = v) :
    ⟪ofSurfacePiece s, ofSurfacePiece s⟫_ℂ = ((|b₂| * |b₃| * ‖v‖ ^ 2 : ℝ) : ℂ) := by
  have hs_slice : s.sliceCoord = frameCoord s.frame a := by
    refine s.sliceCoord_eq_of_subset ?_
    rw [hS]
    rintro x ⟨p, _, rfl⟩
    rw [mem_affineSlice_iff, rectParam_apply, frameCoord_add, frameCoord_def,
      ← h₀, ← h₁, lorentzGroup4_map_minkowskiInner, lorentzGroup4_map_minkowskiInner]
    have hzero : (-minkowskiInner e₀ (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p),
        minkowskiInner e₁ (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p)) = 0 := by
      ext <;> simp [minkowskiInner_def, ha0, ha1]
    rw [hzero, zero_add]
  rw [ofSurfacePiece_def, inner_toHilbert, ← surfaceSesqInner_def,
    surfaceSesqInner_elemVector_elemVector rfl rfl hs_slice hs_slice, hS, Set.inter_self,
    setIntegral_planeMeasure_sesqInner_eq_wickIntegrand_of_subset h₀ h₁ ha0 ha1 hb₂ hb₃
      hopen hsub s.field s.field]
  have hcongr : Set.EqOn
      (fun p ↦ WithLp.sesqInner (s.field (rectParam Λ a₀ a b₂ b₃ p))
        (s.field (rectParam Λ a₀ a b₂ b₃ p)) * (‖wickIntegrand (rectParam Λ a₀ a b₂ b₃) p‖ : ℂ))
      (fun p ↦ WithLp.sesqInner v v * (‖wickIntegrand (rectParam Λ a₀ a b₂ b₃) p‖ : ℂ))
      openUnitSquare := by
    intro p hp
    dsimp only
    have hmem : rectParam Λ a₀ a b₂ b₃ p ∈ s.surface := by rw [hS]; exact ⟨p, hopen hp, rfl⟩
    rw [hfield _ hmem]
  rw [← setIntegral_eq_setIntegral_unitSquare_of_subset Set.Subset.rfl
      openUnitSquare_subset_unitSquare,
    MeasureTheory.setIntegral_congr_fun measurableSet_openUnitSquare hcongr,
    setIntegral_eq_setIntegral_unitSquare_of_subset Set.Subset.rfl
      openUnitSquare_subset_unitSquare]
  have hwick : (∫ p in unitSquare,
      WithLp.sesqInner v v * (‖wickIntegrand (rectParam Λ a₀ a b₂ b₃) p‖ : ℂ)) =
      WithLp.sesqInner v v * (wickAbsIntegral (rectParam Λ a₀ a b₂ b₃) : ℂ) := by
    have hc := wickSesqIntegral_const s.frame (rectParam Λ a₀ a b₂ b₃) v v
    rw [wickSesqIntegral_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hc
    exact hc
  have hself : WithLp.sesqInner v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [WithLp.sesqInner_def, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hwick, wickAbsIntegral_rectParam, hself, ← Complex.ofReal_mul, mul_comm (‖v‖ ^ 2)]

/-- Self inner product of a constant rectangular section in `QuantumHilbertSpace 𝒱`. -/
theorem inner_ofSurfacePiece_constRect_self (F : SpacelikeFrame) (Λ : LorentzGroup4)
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁)
    (a₀ a : Spacetime) (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0)
    (b₂ b₃ : ℝ) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (v : WithLp 2 (TauCeti.Complexification 𝒱)) :
    let s := SurfacePieceSection.constRect F Λ h₀ h₁ a₀ a ha0 ha1 b₂ b₃ hb₂ hb₃ v
    ⟪ofSurfacePiece s, ofSurfacePiece s⟫_ℂ = ((|b₂| * |b₃| * ‖v‖ ^ 2 : ℝ) : ℂ) := by
  intro s
  refine inner_ofSurfacePiece_eq_const_rect (s := s) (Λ := Λ) (a₀ := a₀) (a := a)
    (b₂ := b₂) (b₃ := b₃) (Q := unitSquare) ?_ ?_ ha0 ha1 hb₂ hb₃
    openUnitSquare_subset_unitSquare Set.Subset.rfl ?_ ?_
  · rw [SurfacePieceSection.constRect_frame]; exact h₀
  · rw [SurfacePieceSection.constRect_frame]; exact h₁
  · exact SurfacePieceSection.constRect_surface _ _ _ _ _ _ _ _ _ _ _ _ _
  · intro x _
    exact congrFun (SurfacePieceSection.constRect_field _ _ _ _ _ _ _ _ _ _ _ _ _) x

/-- Exact norm formula for a constant rectangular section in `QuantumHilbertSpace 𝒱`. -/
theorem norm_ofSurfacePiece_constRect (F : SpacelikeFrame) (Λ : LorentzGroup4)
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁)
    (a₀ a : Spacetime) (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0)
    (b₂ b₃ : ℝ) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (v : WithLp 2 (TauCeti.Complexification 𝒱)) :
    let s := SurfacePieceSection.constRect F Λ h₀ h₁ a₀ a ha0 ha1 b₂ b₃ hb₂ hb₃ v
    ‖ofSurfacePiece s‖ = Real.sqrt (|b₂| * |b₃|) * ‖v‖ := by
  intro s
  have hsq : ‖ofSurfacePiece s‖ ^ 2 = (Real.sqrt (|b₂| * |b₃|) * ‖v‖) ^ 2 := by
    have hre := congrArg RCLike.re
      (inner_ofSurfacePiece_constRect_self F Λ h₀ h₁ a₀ a ha0 ha1 b₂ b₃ hb₂ hb₃ v)
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at hre
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]
    dsimp only [s] at hre ⊢
    rw [hre, mul_pow, Real.sq_sqrt (mul_nonneg (abs_nonneg b₂) (abs_nonneg b₃))]
  exact (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-! ### Non-Separability (Proposition `main.tex:335-341`) -/

/-- Proposition (`main.tex:335-341`): whenever `𝒱` is nontrivial, `QuantumHilbertSpace 𝒱`
is non-separable, witnessed by the uncountable orthogonal family of translated $x^2$-$x^3$
unit-square sections `{(S₀ + t e₀, E, {e₀, e₁}) : t ∈ ℝ}`. -/
theorem not_separableSpace_quantumHilbertSpace [Nontrivial 𝒱] :
    ¬ TopologicalSpace.SeparableSpace (QuantumHilbertSpace 𝒱) := by
  intro hsep
  obtain ⟨x, hx⟩ := exists_ne (0 : 𝒱)
  let e : 𝒱 := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  let u₀ : WithLp 2 (TauCeti.Complexification 𝒱) :=
    WithLp.complexificationOfRealLI e
  have hu₀ : ‖u₀‖ = 1 := by simpa [u₀] using he
  have h₀ : ((1 : LorentzGroup4) : Spacetime → Spacetime) e₀ = stdFrame.f₀ := by
    rw [lorentzGroup4_one_apply, stdFrame_f₀]
  have h₁ : ((1 : LorentzGroup4) : Spacetime → Spacetime) e₁ = stdFrame.f₁ := by
    rw [lorentzGroup4_one_apply, stdFrame_f₁]
  have hz0 : (0 : Spacetime) 0 = 0 := by simp
  have hz1 : (0 : Spacetime) 1 = 0 := by simp
  let sec : ℝ → SurfacePieceSection 𝒱 := fun t ↦
    SurfacePieceSection.constRect stdFrame 1 h₀ h₁ 0 (t • e₀) hz0 hz1 1 1
      one_ne_zero one_ne_zero u₀
  let v : ℝ → QuantumHilbertSpace 𝒱 := fun t ↦ ofSurfacePiece (sec t)
  have hv_norm : ∀ t : ℝ, ‖v t‖ = 1 := fun t ↦ by
    have hn := norm_ofSurfacePiece_constRect stdFrame 1 h₀ h₁ 0 (t • e₀) hz0 hz1 1 1
      one_ne_zero one_ne_zero u₀
    simpa [v, sec, hu₀] using hn
  have hslice_ne : ∀ {t₁ t₂ : ℝ}, t₁ ≠ t₂ → (sec t₁).sliceCoord ≠ (sec t₂).sliceCoord := by
    intro t₁ t₂ hne h
    apply hne
    have h1 : (sec t₁).sliceCoord = (t₁, 0) := by
      dsimp only [sec]
      rw [SurfacePieceSection.constRect_sliceCoord, frameCoord_stdFrame]
      simp
    have h2 : (sec t₂).sliceCoord = (t₂, 0) := by
      dsimp only [sec]
      rw [SurfacePieceSection.constRect_sliceCoord, frameCoord_stdFrame]
      simp
    rw [h1, h2] at h
    exact (Prod.mk.inj h).1
  have hv_orth : ∀ {t₁ t₂ : ℝ}, t₁ ≠ t₂ → ⟪v t₁, v t₂⟫_ℂ = 0 := by
    intro t₁ t₂ hne
    rw [show v t₁ = ofSurfacePiece (sec t₁) from rfl,
      show v t₂ = ofSurfacePiece (sec t₂) from rfl,
      ofSurfacePiece_def, ofSurfacePiece_def, inner_toHilbert, ← surfaceSesqInner_def]
    exact surfaceSesqInner_elemVector_eq_zero_of_slice_ne (hslice_ne hne.symm)
  have hdist : ∀ {t₁ t₂ : ℝ}, t₁ ≠ t₂ → dist (v t₁) (v t₂) = Real.sqrt 2 := by
    intro t₁ t₂ hne
    rw [dist_eq_norm]
    have hsq : ‖v t₁ - v t₂‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), hv_norm t₁, hv_norm t₂, hv_orth hne]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp
      (hsq.trans (Real.sq_sqrt (by norm_num)).symm)
  let r : ℝ := Real.sqrt 2 / 2
  have hr : 0 < r := by positivity
  have hdisj : Pairwise (Function.onFun Disjoint fun t : ℝ ↦ Metric.ball (v t) r) := by
    intro t₁ t₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    rw [Metric.mem_ball] at hz₁ hz₂
    have htri : dist (v t₁) (v t₂) < Real.sqrt 2 := by
      calc dist (v t₁) (v t₂) ≤ dist (v t₁) z + dist z (v t₂) := dist_triangle _ _ _
        _ = dist z (v t₁) + dist z (v t₂) := by rw [dist_comm]
        _ < r + r := add_lt_add hz₁ hz₂
        _ = Real.sqrt 2 := add_halves _
    linarith [hdist hne]
  have hcnt : Countable ℝ :=
    hdisj.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
      (fun t ↦ ⟨v t, Metric.mem_ball_self hr⟩)
  exact Cardinal.not_countable_real (@Set.countable_univ ℝ hcnt)

/-- When the fiber space `𝒱` is trivial (`Subsingleton 𝒱`), `QuantumHilbertSpace 𝒱` is a
singleton (`Subsingleton`) and hence separable, showing `[Nontrivial 𝒱]` in
`not_separableSpace_quantumHilbertSpace` is sharp. -/
theorem separableSpace_quantumHilbertSpace_of_subsingleton [Subsingleton 𝒱] :
    TopologicalSpace.SeparableSpace (QuantumHilbertSpace 𝒱) := by
  have hsub_c : Subsingleton (WithLp 2 (TauCeti.Complexification 𝒱)) := by
    refine ⟨fun z w ↦ ?_⟩
    have hz := WithLp.complexification_eq_ofReal_add_I_smul z
    have hw := WithLp.complexification_eq_ofReal_add_I_smul w
    rw [Subsingleton.elim z.ofLp.re 0, Subsingleton.elim z.ofLp.im 0] at hz
    rw [Subsingleton.elim w.ofLp.re 0, Subsingleton.elim w.ofLp.im 0] at hw
    simp [hz, hw]
  have hsub_v : Subsingleton (SurfaceVectorSpace 𝒱) := by
    refine ⟨fun u v ↦ ?_⟩
    have hu : ∀ x : SurfaceVectorSpace 𝒱, x = 0 := by
      intro x
      have hx : x.toAmbient ∈ surfaceSubmodule 𝒱 := x.mem_span
      rw [surfaceSubmodule_def] at hx
      have h0 : x.toAmbient = 0 := by
        refine Submodule.span_induction (p := fun a _ ↦ a = 0) ?_ rfl ?_ ?_ hx
        · rintro _ ⟨s, rfl⟩
          have hs0 : elemVector s = 0 :=
            elemVector_eq_zero_of_forall_eq_zero s fun y _ ↦ Subsingleton.elim _ _
          rw [← toAmbient_elemVector]
          exact (congrArg SurfaceVectorSpace.toAmbient hs0).trans toAmbient_zero
        · intro a b _ _ ha hb; rw [ha, hb, add_zero]
        · intro c a _ ha; rw [ha, smul_zero]
      exact SurfaceVectorSpace.ext h0
    rw [hu u, hu v]
  have hsub_q : Subsingleton (SeparationQuotient (SurfaceVectorSpace 𝒱)) :=
    ⟨Quotient.ind₂ fun u v ↦ congrArg SeparationQuotient.mk (hsub_v.elim u v)⟩
  have hsub_h : Subsingleton (QuantumHilbertSpace 𝒱) := by
    refine ⟨fun x y ↦ ?_⟩
    refine UniformSpace.Completion.induction_on₂ x y
      (isClosed_eq continuous_fst continuous_snd) fun u v ↦ ?_
    exact congrArg ((↑) : SeparationQuotient (SurfaceVectorSpace 𝒱) → QuantumHilbertSpace 𝒱)
      (hsub_q.elim u v)
  refine ⟨⟨{0}, Set.countable_singleton 0, fun x ↦ ?_⟩⟩
  rw [hsub_h.elim x 0]
  exact subset_closure (Set.mem_singleton 0)

/-- Exact characterization of non-separability: `QuantumHilbertSpace 𝒱` is non-separable
if and only if `𝒱` is nontrivial. -/
theorem not_separableSpace_quantumHilbertSpace_iff :
    ¬ TopologicalSpace.SeparableSpace (QuantumHilbertSpace 𝒱) ↔ Nontrivial 𝒱 := by
  constructor
  · intro hnot
    by_contra hnot_nt
    rw [not_nontrivial_iff_subsingleton] at hnot_nt
    exact hnot (separableSpace_quantumHilbertSpace_of_subsingleton)
  · intro _
    exact not_separableSpace_quantumHilbertSpace

end QuantumHilbertSpaceProps

/-! ### Multi-Piece `SurfaceSection` Embedding and `n = 2` Norm Instantiations -/

namespace SurfaceSection

variable {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]

/-- Canonical Hilbert-space element corresponding to a multi-piece section
$\sum_{u=1}^n (S_u, f^u, \{\hat{f}_0^u, \hat{f}_1^u\}) \in \mathscr{H}$ (`main.tex:292-294`). -/
def toHilbert (σ : SurfaceSection 𝒱) : QuantumHilbertSpace 𝒱 :=
  Papers.arxiv_2303_00156.toHilbert σ.toVector

theorem toHilbert_def (σ : SurfaceSection 𝒱) :
    σ.toHilbert = Papers.arxiv_2303_00156.toHilbert σ.toVector := by rfl

theorem toHilbert_eq_sum (σ : SurfaceSection 𝒱) :
    σ.toHilbert = ∑ u : Fin σ.surface.n, ofSurfacePiece (σ.piece u) := by
  rw [toHilbert_def, SurfaceSection.toVector_def, Papers.arxiv_2303_00156.toHilbert_def,
    map_sum]
  rfl

@[simp]
theorem toHilbert_ofPiece (s : SurfacePieceSection 𝒱) :
    (ofPiece s).toHilbert = ofSurfacePiece s := by
  rw [toHilbert_def, toVector_ofPiece s, ofSurfacePiece_def s]

@[simp]
theorem toHilbert_zero (S : SpacelikeSurface) :
    (zero (𝒱 := 𝒱) S).toHilbert = 0 := by
  rw [toHilbert_def, toVector_zero, Papers.arxiv_2303_00156.toHilbert_zero]

theorem hilbertSesqInner_toHilbert (σ₁ σ₂ : SurfaceSection 𝒱) :
    hilbertSesqInner σ₁.toHilbert σ₂.toHilbert =
      ∑ u : Fin σ₁.surface.n, ∑ v : Fin σ₂.surface.n,
        hilbertSesqInner (ofSurfacePiece (σ₁.piece u)) (ofSurfacePiece (σ₂.piece v)) := by
  rw [toHilbert_def, toHilbert_def,
    Papers.arxiv_2303_00156.hilbertSesqInner_toHilbert, surfaceSesqInner_toVector]
  simp only [hilbertSesqInner_ofSurfacePiece]

theorem inner_toHilbert_self (σ : SurfaceSection 𝒱) :
    ⟪σ.toHilbert, σ.toHilbert⟫_ℂ =
      ∑ u : Fin σ.surface.n, ⟪ofSurfacePiece (σ.piece u), ofSurfacePiece (σ.piece u)⟫_ℂ := by
  rw [toHilbert_def, inner_toHilbert, ← surfaceSesqInner_def,
    surfaceSesqInner_toVector_self]
  simp only [surfaceSesqInner_def, ofSurfacePiece_def, inner_toHilbert]

theorem norm_sq_toHilbert (σ : SurfaceSection 𝒱) :
    ‖σ.toHilbert‖ ^ 2 = ∑ u : Fin σ.surface.n, ‖ofSurfacePiece (σ.piece u)‖ ^ 2 := by
  have hre := congrArg RCLike.re σ.inner_toHilbert_self
  simp only [RCLike.re_to_complex, Complex.re_sum] at hre
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, hre]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]

end SurfaceSection

private theorem rectParam_one_zero_image_unitSquare (a : Spacetime) (b₂ b₃ : ℝ) :
    rectParam 1 0 a b₂ b₃ '' unitSquare = affineRectSet a (b₂ • e₂) (b₃ • e₃) := by
  ext x
  simp only [Set.mem_image, rectParam_apply, lorentzGroup4_one_apply, mem_affineRectSet_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_unitSquare_iff] at hp
    refine ⟨p 0, hp.1, p 1, hp.2, ?_⟩
    rw [affineRectParam_apply, zero_add]
    abel
  · rintro ⟨s, hs, t, ht, rfl⟩
    refine ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![s, t],
      (mem_unitSquare_iff _).mpr ⟨hs, ht⟩, ?_⟩
    rw [affineRectParam_apply, zero_add]
    have h0 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![s, t] :
        EuclideanSpace ℝ (Fin 2)) 0 = s := by simp [EuclideanSpace.equiv]
    have h1 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![s, t] :
        EuclideanSpace ℝ (Fin 2)) 1 = t := by simp [EuclideanSpace.equiv]
    rw [h0, h1]
    abel

private theorem rectParam_one_zero_image_unitSquare_nat1 (a : Spacetime) :
    rectParam 1 0 a 1 1 '' unitSquare = affineRectSet a ((1 : ℕ) • e₂) ((1 : ℕ) • e₃) := by
  rw [rectParam_one_zero_image_unitSquare, one_smul, one_smul, one_smul, one_smul]

private theorem rectParam_add_image_unitSquare_nat2 (Λ : LorentzGroup4) (a : Spacetime) :
    rectParam Λ 0 a 2 1 '' unitSquare =
      (fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
        affineRectSet 0 ((2 : ℕ) • e₂) ((1 : ℕ) • e₃) := by
  have h2 : (2 : ℝ) • e₂ = (2 : ℕ) • e₂ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ 2 e₂]; norm_num
  have h1 : (1 : ℝ) • e₃ = (1 : ℕ) • e₃ := by simp
  rw [← h2, ← h1, ← rectParam_one_zero_image_unitSquare 0 2 1, Set.image_image]
  congr 1
  funext p
  simp only [rectParam_apply, lorentzGroup4_one_apply, add_zero]

private theorem norm_sq_ofSurfacePiece_const_rect {𝒱 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] {s : SurfacePieceSection 𝒱}
    {Λ : LorentzGroup4} {a₀ a : Spacetime} {b₂ b₃ : ℝ}
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = s.frame.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = s.frame.f₁)
    (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (hS : s.surface = rectParam Λ a₀ a b₂ b₃ '' unitSquare)
    {v : WithLp 2 (TauCeti.Complexification 𝒱)} (hfield : ∀ x ∈ s.surface, s.field x = v) :
    ‖ofSurfacePiece s‖ ^ 2 = |b₂| * |b₃| * ‖v‖ ^ 2 := by
  have hre := congrArg RCLike.re (inner_ofSurfacePiece_eq_const_rect h₀ h₁ ha0 ha1 hb₂ hb₃
    openUnitSquare_subset_unitSquare Set.Subset.rfl hS hfield)
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at hre
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, hre]

/-- Exact squared norm `‖v₀‖² + ‖v₁‖²` of the concrete two-piece parallel-slice section
`twoSliceUnitSection v₀ v₁`. -/
theorem norm_sq_twoSliceUnitSection {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (v₀ v₁ : WithLp 2 (TauCeti.Complexification 𝒱)) :
    ‖(twoSliceUnitSection v₀ v₁).toHilbert‖ ^ 2 = ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 := by
  have hn : (twoSliceUnitSection v₀ v₁).surface.n = 2 := twoSliceUnitSurface_n
  rw [SurfaceSection.norm_sq_toHilbert,
    Fintype.sum_equiv (finCongr hn)
      (fun u ↦ ‖ofSurfacePiece ((twoSliceUnitSection v₀ v₁).piece u)‖ ^ 2)
      (fun k : Fin 2 ↦ ‖ofSurfacePiece ((twoSliceUnitSection v₀ v₁).piece
        (Fin.cast hn.symm k))‖ ^ 2)
      (fun u ↦ congrArg (fun x ↦ ‖ofSurfacePiece
        ((twoSliceUnitSection v₀ v₁).piece x)‖ ^ 2) (Fin.ext rfl)),
    Fin.sum_univ_two]
  have h0 : ‖ofSurfacePiece ((twoSliceUnitSection v₀ v₁).piece (Fin.cast hn.symm 0))‖ ^ 2 =
      ‖v₀‖ ^ 2 := by
    have hnorm := norm_sq_ofSurfacePiece_const_rect
      (s := (twoSliceUnitSection v₀ v₁).piece (Fin.cast hn.symm 0))
      (Λ := (1 : LorentzGroup4)) (a₀ := 0) (a := 0) (b₂ := 1) (b₃ := 1)
      (by rw [SurfaceSection.piece_frame, lorentzGroup4_one_apply]
          exact (twoSliceUnitSurface_frames (Fin.cast hn.symm 0)).symm ▸ stdFrame_f₀.symm)
      (by rw [SurfaceSection.piece_frame, lorentzGroup4_one_apply]
          exact (twoSliceUnitSurface_frames (Fin.cast hn.symm 0)).symm ▸ stdFrame_f₁.symm)
      (by simp) (by simp) one_ne_zero one_ne_zero
      (by rw [SurfaceSection.piece_surface]
          exact twoSliceUnitSurface_pieces_zero.trans
            (rectParam_one_zero_image_unitSquare_nat1 0).symm)
      (v := v₀) (fun x _ ↦ by
        rw [SurfaceSection.piece_field]
        have h := SurfaceSection.const_fields twoSliceUnitSurface
          (fun u ↦ ![v₀, v₁] (Fin.cast twoSliceUnitSurface_n u))
          (Fin.cast twoSliceUnitSurface_n.symm 0) x
        exact h.trans (by simp [Fin.cast]))
    simpa using hnorm
  have h1 : ‖ofSurfacePiece ((twoSliceUnitSection v₀ v₁).piece (Fin.cast hn.symm 1))‖ ^ 2 =
      ‖v₁‖ ^ 2 := by
    have hnorm := norm_sq_ofSurfacePiece_const_rect
      (s := (twoSliceUnitSection v₀ v₁).piece (Fin.cast hn.symm 1))
      (Λ := (1 : LorentzGroup4)) (a₀ := 0) (a := e₀) (b₂ := 1) (b₃ := 1)
      (by rw [SurfaceSection.piece_frame, lorentzGroup4_one_apply]
          exact (twoSliceUnitSurface_frames (Fin.cast hn.symm 1)).symm ▸ stdFrame_f₀.symm)
      (by rw [SurfaceSection.piece_frame, lorentzGroup4_one_apply]
          exact (twoSliceUnitSurface_frames (Fin.cast hn.symm 1)).symm ▸ stdFrame_f₁.symm)
      (by simp) (by simp) one_ne_zero one_ne_zero
      (by rw [SurfaceSection.piece_surface]
          exact twoSliceUnitSurface_pieces_one.trans
            (rectParam_one_zero_image_unitSquare_nat1 e₀).symm)
      (v := v₁) (fun x _ ↦ by
        rw [SurfaceSection.piece_field]
        have h := SurfaceSection.const_fields twoSliceUnitSurface
          (fun u ↦ ![v₀, v₁] (Fin.cast twoSliceUnitSurface_n u))
          (Fin.cast twoSliceUnitSurface_n.symm 1) x
        exact h.trans (by simp [Fin.cast]))
    simpa using hnorm
  rw [h0, h1]

/-- Exact squared norm `‖v₀‖² + 2 * ‖v₁‖²` of the concrete two-frame section
`twoFrameSection v₀ v₁`. -/
theorem norm_sq_twoFrameSection {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (v₀ v₁ : WithLp 2 (TauCeti.Complexification 𝒱)) :
    ‖(twoFrameSection v₀ v₁).toHilbert‖ ^ 2 = ‖v₀‖ ^ 2 + 2 * ‖v₁‖ ^ 2 := by
  have hn : (twoFrameSection v₀ v₁).surface.n = 2 := twoFrameSurface_n
  rw [SurfaceSection.norm_sq_toHilbert,
    Fintype.sum_equiv (finCongr hn)
      (fun u ↦ ‖ofSurfacePiece ((twoFrameSection v₀ v₁).piece u)‖ ^ 2)
      (fun k : Fin 2 ↦ ‖ofSurfacePiece ((twoFrameSection v₀ v₁).piece
        (Fin.cast hn.symm k))‖ ^ 2)
      (fun u ↦ congrArg (fun x ↦ ‖ofSurfacePiece
        ((twoFrameSection v₀ v₁).piece x)‖ ^ 2) (Fin.ext rfl)),
    Fin.sum_univ_two]
  have h0 : ‖ofSurfacePiece ((twoFrameSection v₀ v₁).piece (Fin.cast hn.symm 0))‖ ^ 2 =
      ‖v₀‖ ^ 2 := by
    have hnorm := norm_sq_ofSurfacePiece_const_rect
      (s := (twoFrameSection v₀ v₁).piece (Fin.cast hn.symm 0))
      (Λ := (1 : LorentzGroup4)) (a₀ := 0) (a := 0) (b₂ := 1) (b₃ := 1)
      (by rw [SurfaceSection.piece_frame, lorentzGroup4_one_apply]
          exact twoFrameSurface_frames_zero.symm ▸ stdFrame_f₀.symm)
      (by rw [SurfaceSection.piece_frame, lorentzGroup4_one_apply]
          exact twoFrameSurface_frames_zero.symm ▸ stdFrame_f₁.symm)
      (by simp) (by simp) one_ne_zero one_ne_zero
      (by rw [SurfaceSection.piece_surface]
          exact twoFrameSurface_pieces_zero.trans
            (rectParam_one_zero_image_unitSquare_nat1 0).symm)
      (v := v₀) (fun x _ ↦ by
        rw [SurfaceSection.piece_field]
        have h := SurfaceSection.const_fields twoFrameSurface
          (fun u ↦ ![v₀, v₁] (Fin.cast twoFrameSurface_n u))
          (Fin.cast twoFrameSurface_n.symm 0) x
        exact h.trans (by simp [Fin.cast]))
    simpa using hnorm
  have h1 : ‖ofSurfacePiece ((twoFrameSection v₀ v₁).piece (Fin.cast hn.symm 1))‖ ^ 2 =
      2 * ‖v₁‖ ^ 2 := by
    let Λ₁ : LorentzGroup4 := (boostX3 (1 : ℝ) : LorentzGroup4)
    have hnorm := norm_sq_ofSurfacePiece_const_rect
      (s := (twoFrameSection v₀ v₁).piece (Fin.cast hn.symm 1))
      (Λ := Λ₁) (a₀ := 0) (a := (2 : ℕ) • e₀) (b₂ := 2) (b₃ := 1)
      (by rw [SurfaceSection.piece_frame]
          change ((boostX3 (1 : ℝ) : LorentzGroup4) : Spacetime → Spacetime) e₀ =
            (twoFrameSurface.frames (Fin.cast hn.symm 1)).f₀
          rw [twoFrameSurface_frames_one, lorentz_smul_frame_f₀, stdFrame_f₀])
      (by rw [SurfaceSection.piece_frame]
          change ((boostX3 (1 : ℝ) : LorentzGroup4) : Spacetime → Spacetime) e₁ =
            (twoFrameSurface.frames (Fin.cast hn.symm 1)).f₁
          rw [twoFrameSurface_frames_one, lorentz_smul_frame_f₁, stdFrame_f₁])
      (by simp) (by simp) two_ne_zero one_ne_zero
      (by rw [SurfaceSection.piece_surface]
          change (twoFrameSurface.pieces (Fin.cast hn.symm 1)) =
            rectParam Λ₁ 0 ((2 : ℕ) • e₀) 2 1 '' unitSquare
          rw [twoFrameSurface_pieces_one]
          exact (rectParam_add_image_unitSquare_nat2 Λ₁ ((2 : ℕ) • e₀)).symm)
      (v := v₁) (fun x _ ↦ by
        rw [SurfaceSection.piece_field]
        have h := SurfaceSection.const_fields twoFrameSurface
          (fun u ↦ ![v₀, v₁] (Fin.cast twoFrameSurface_n u))
          (Fin.cast twoFrameSurface_n.symm 1) x
        exact h.trans (by simp [Fin.cast]))
    simpa using hnorm
  rw [h0, h1]

/-- Joint non-vacuity check on `twoFrameSurface` (`n = 2`, distinct Lorentz frames, nonzero norm,
and componentwise orthogonality) whenever `𝒱` is nontrivial. -/
theorem exists_nondegenerate_twoFrameSection {𝒱 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [Nontrivial 𝒱] :
    ∃ v₀ v₁ : WithLp 2 (TauCeti.Complexification 𝒱),
      ‖v₀‖ = 1 ∧ ‖v₁‖ = 1 ∧
      (twoFrameSection v₀ v₁).surface = twoFrameSurface ∧
      (twoFrameSection v₀ v₁).surface.n = 2 ∧
      ((twoFrameSection v₀ v₁).piece (Fin.cast twoFrameSurface_n.symm 0)).frame ≠
        ((twoFrameSection v₀ v₁).piece (Fin.cast twoFrameSurface_n.symm 1)).frame ∧
      ⟪ofSurfacePiece ((twoFrameSection v₀ v₁).piece (Fin.cast twoFrameSurface_n.symm 0)),
        ofSurfacePiece ((twoFrameSection v₀ v₁).piece (Fin.cast twoFrameSurface_n.symm 1))⟫_ℂ =
        0 ∧
      ‖(twoFrameSection v₀ v₁).toHilbert‖ = Real.sqrt 3 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : 𝒱)
  let e : 𝒱 := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  let u₀ : WithLp 2 (TauCeti.Complexification 𝒱) :=
    WithLp.complexificationOfRealLI e
  have hu₀ : ‖u₀‖ = 1 := by simpa [u₀] using he
  refine ⟨u₀, u₀, hu₀, hu₀, twoFrameSection_surface u₀ u₀, twoFrameSurface_n, ?_, ?_, ?_⟩
  · simp only [SurfaceSection.piece_frame]
    exact twoFrameSurface_frames_ne
  · rw [ofSurfacePiece_def, ofSurfacePiece_def, inner_toHilbert, ← surfaceSesqInner_def]
    refine surfaceSesqInner_elemVector_eq_zero_of_frame_ne ?_
    simp only [SurfaceSection.piece_frame]
    exact twoFrameSurface_frames_ne.symm
  · have hsq : ‖(twoFrameSection u₀ u₀).toHilbert‖ ^ 2 = 3 := by
      rw [norm_sq_twoFrameSection, hu₀]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 3)).mp
      (hsq.trans (Real.sq_sqrt (by norm_num)).symm)

end Papers.arxiv_2303_00156
