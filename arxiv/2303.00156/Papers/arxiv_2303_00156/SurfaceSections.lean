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

public import Papers.arxiv_2303_00156.SurfacePieceInner

import Mathlib.Tactic.FinCases

/-!
# Sections Over Space-Like Rectangular Pieces and Multi-Piece Surfaces

Formalizes sections with values in the complexified fiber `WithLp 2 (TauCeti.Complexification 𝒱)`
over single rectangular pieces (`SurfacePieceSection`) and finite disjoint multi-piece space-like
surfaces (`SurfaceSection`) from Section 3 (`main.tex:273-295`) of Adrian P. C. Lim, *An unitary
representation of inhomogeneous $\mathrm{SL}(2, \mathbb{C})$ using surfaces in $\mathbb{R}^4$*
(`arXiv:2303.00156v1`), under standard Lean axioms.

Also constructs concrete `n = 2` multi-piece sections `twoSliceUnitSection` and `twoFrameSection`
over `twoSliceUnitSurface` and `twoFrameSurface`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_00156

open scoped InnerProductSpace

/-! ### Single-Piece Sections (`SurfacePieceSection`) -/

/-- A continuous bounded $\mathcal{V}_{\mathbb{C}}$-valued section defined on a single bounded
rectangular space-like surface piece $S \subset \mathbb{R}^4$ with frame $F$. -/
structure SurfacePieceSection (𝒱 : Type*) [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] where
  /-- Attached frame $\{\hat{f}_0, \hat{f}_1\}$. -/
  frame : SpacelikeFrame
  /-- Underlying bounded rectangular space-like surface piece $S \subset \mathbb{R}^4$. -/
  surface : Set Spacetime
  /-- Proof that `surface` is a space-like rectangular piece for `frame`. -/
  isRect : IsSpacelikeRectSet frame surface
  /-- Section values $f : \mathbb{R}^4 \to \mathcal{V}_{\mathbb{C}}$. -/
  field : Spacetime → WithLp 2 (TauCeti.Complexification 𝒱)
  /-- Continuity of `field` on `surface`. -/
  continuousOn_field : ContinuousOn field surface
  /-- Boundedness of the image `field '' surface`. -/
  bounded_field : Bornology.IsBounded (field '' surface)

namespace SurfacePieceSection

variable {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]

/-- Extensionality for `SurfacePieceSection` on `frame`, `surface`, and `field`. -/
theorem ext {s₁ s₂ : SurfacePieceSection 𝒱} (hframe : s₁.frame = s₂.frame)
    (hsurf : s₁.surface = s₂.surface) (hfield : s₁.field = s₂.field) : s₁ = s₂ := by
  cases s₁
  cases s₂
  dsimp at hframe hsurf hfield
  subst hframe hsurf hfield
  rfl

/-- Unique transverse affine-slice coordinate $(c^0, c^1)$ of the plane containing `s.surface`. -/
def sliceCoord (s : SurfacePieceSection 𝒱) : ℝ × ℝ :=
  frameCoord s.frame s.isRect.nonempty.some

theorem sliceCoord_def (s : SurfacePieceSection 𝒱) :
    s.sliceCoord = frameCoord s.frame s.isRect.nonempty.some := by rfl

theorem subset_affineSlice (s : SurfacePieceSection 𝒱) :
    s.surface ⊆ affineSlice s.frame s.sliceCoord := by
  obtain ⟨c, hc⟩ := s.isRect.subset_affineSlice
  have hmem : frameCoord s.frame s.isRect.nonempty.some = c :=
    (mem_affineSlice_iff s.frame c _).mp (hc s.isRect.nonempty.some_mem)
  rw [sliceCoord_def, hmem]
  exact hc

theorem sliceCoord_eq_of_mem {s : SurfacePieceSection 𝒱} {x : Spacetime}
    (hx : x ∈ s.surface) : s.sliceCoord = frameCoord s.frame x :=
  ((mem_affineSlice_iff s.frame s.sliceCoord x).mp (s.subset_affineSlice hx)).symm

theorem sliceCoord_eq_of_subset {s : SurfacePieceSection 𝒱} {c : ℝ × ℝ}
    (hc : s.surface ⊆ affineSlice s.frame c) : s.sliceCoord = c :=
  (mem_affineSlice_iff s.frame c _).mp (hc s.isRect.nonempty.some_mem)

theorem exists_measurable_ae_eq (s : SurfacePieceSection 𝒱) :
    ∃ S₀ : Set Spacetime, S₀ ⊆ s.surface ∧ MeasurableSet S₀ ∧
      ∀ (F : SpacelikeFrame) (c : ℝ × ℝ),
        planeMeasure F c (s.surface \ S₀) = 0 ∧
        (s.surface : Set Spacetime) =ᵐ[planeMeasure F c] S₀ :=
  s.isRect.exists_measurable_ae_eq

theorem measurableSet (s : SurfacePieceSection 𝒱) {μ : MeasureTheory.Measure Spacetime}
    (hμ : ∀ (x v : Spacetime),
      μ ((fun t ↦ x + t) '' (Submodule.span ℝ {v} : Set Spacetime)) = 0) :
    MeasureTheory.NullMeasurableSet s.surface μ :=
  s.isRect.measurableSet hμ

theorem nullMeasurableSet (s : SurfacePieceSection 𝒱) (F : SpacelikeFrame) (c : ℝ × ℝ) :
    MeasureTheory.NullMeasurableSet s.surface (planeMeasure F c) :=
  s.isRect.nullMeasurableSet F c

/-- Zero-extended field $\tilde{f}(p) = f(p)$ for $p \in S$, $0$ otherwise (`main.tex:286`). -/
def extField (s : SurfacePieceSection 𝒱) :
    Spacetime → WithLp 2 (TauCeti.Complexification 𝒱) :=
  s.surface.indicator s.field

theorem extField_def (s : SurfacePieceSection 𝒱) :
    s.extField = s.surface.indicator s.field := by rfl

@[simp]
theorem extField_of_mem (s : SurfacePieceSection 𝒱) {x : Spacetime} (hx : x ∈ s.surface) :
    s.extField x = s.field x := by
  rw [extField_def s, Set.indicator_of_mem hx]

@[simp]
theorem extField_of_notMem (s : SurfacePieceSection 𝒱) {x : Spacetime} (hx : x ∉ s.surface) :
    s.extField x = 0 := by
  rw [extField_def s, Set.indicator_of_notMem hx]

/-- Zero section over a given space-like rectangular piece `(F, S)`. -/
def zero (F : SpacelikeFrame) (S : Set Spacetime) (hS : IsSpacelikeRectSet F S) :
    SurfacePieceSection 𝒱 where
  frame := F
  surface := S
  isRect := hS
  field := 0
  continuousOn_field := continuousOn_const
  bounded_field := Bornology.isBounded_singleton.subset (by rintro _ ⟨_, _, rfl⟩; rfl)

@[simp]
theorem zero_frame (F : SpacelikeFrame) (S : Set Spacetime) (hS : IsSpacelikeRectSet F S) :
    (zero (𝒱 := 𝒱) F S hS).frame = F := by rfl

@[simp]
theorem zero_surface (F : SpacelikeFrame) (S : Set Spacetime) (hS : IsSpacelikeRectSet F S) :
    (zero (𝒱 := 𝒱) F S hS).surface = S := by rfl

@[simp]
theorem zero_field (F : SpacelikeFrame) (S : Set Spacetime) (hS : IsSpacelikeRectSet F S) :
    (zero (𝒱 := 𝒱) F S hS).field = 0 := by rfl

/-- Constant section `v` on the compact space-like rectangle
`rectParam Λ a₀ a b₂ b₃ '' unitSquare`. -/
def constRect (F : SpacelikeFrame) (Λ : LorentzGroup4)
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁)
    (a₀ a : Spacetime) (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0)
    (b₂ b₃ : ℝ) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (v : WithLp 2 (TauCeti.Complexification 𝒱)) : SurfacePieceSection 𝒱 where
  frame := F
  surface := rectParam Λ a₀ a b₂ b₃ '' unitSquare
  isRect := by
    rw [isSpacelikeRectSet_def]
    refine ⟨Λ, a₀, a, b₂, b₃, unitSquare, ha0, ha1, hb₂, hb₃,
      openUnitSquare_subset_unitSquare, Set.Subset.rfl, h₀, h₁, ?_⟩
    rw [Set.image_image]
    simp only [rectParam_apply]
  field _ := v
  continuousOn_field := continuousOn_const
  bounded_field := Bornology.isBounded_singleton.subset (by rintro _ ⟨_, _, rfl⟩; rfl)

@[simp]
theorem constRect_frame (F : SpacelikeFrame) (Λ : LorentzGroup4)
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁)
    (a₀ a : Spacetime) (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0)
    (b₂ b₃ : ℝ) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (v : WithLp 2 (TauCeti.Complexification 𝒱)) :
    (constRect F Λ h₀ h₁ a₀ a ha0 ha1 b₂ b₃ hb₂ hb₃ v).frame = F := by rfl

@[simp]
theorem constRect_surface (F : SpacelikeFrame) (Λ : LorentzGroup4)
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁)
    (a₀ a : Spacetime) (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0)
    (b₂ b₃ : ℝ) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (v : WithLp 2 (TauCeti.Complexification 𝒱)) :
    (constRect F Λ h₀ h₁ a₀ a ha0 ha1 b₂ b₃ hb₂ hb₃ v).surface =
      rectParam Λ a₀ a b₂ b₃ '' unitSquare := by rfl

@[simp]
theorem constRect_field (F : SpacelikeFrame) (Λ : LorentzGroup4)
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁)
    (a₀ a : Spacetime) (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0)
    (b₂ b₃ : ℝ) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (v : WithLp 2 (TauCeti.Complexification 𝒱)) :
    (constRect F Λ h₀ h₁ a₀ a ha0 ha1 b₂ b₃ hb₂ hb₃ v).field = fun _ ↦ v := by rfl

@[simp]
theorem constRect_sliceCoord (F : SpacelikeFrame) (Λ : LorentzGroup4)
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁)
    (a₀ a : Spacetime) (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0)
    (b₂ b₃ : ℝ) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (v : WithLp 2 (TauCeti.Complexification 𝒱)) :
    (constRect F Λ h₀ h₁ a₀ a ha0 ha1 b₂ b₃ hb₂ hb₃ v).sliceCoord = frameCoord F a := by
  refine sliceCoord_eq_of_subset ?_
  rintro x ⟨p, _, rfl⟩
  rw [constRect_frame, mem_affineSlice_iff, rectParam_apply, frameCoord_add, frameCoord_def,
    ← h₀, ← h₁, lorentzGroup4_map_minkowskiInner, lorentzGroup4_map_minkowskiInner]
  have hzero : (-minkowskiInner e₀ (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p),
      minkowskiInner e₁ (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p)) = 0 := by
    ext <;> simp [minkowskiInner_def, ha0, ha1]
  rw [hzero, zero_add]

/-- Section `f_α ⊗ E^α` built from an orthonormal basis `b` of `𝒱` and bounded continuous
component functions `f : ι → Spacetime → ℂ` on `S`. -/
def ofBasisCoeff {ι : Type*} [Fintype ι] (F : SpacelikeFrame) (S : Set Spacetime)
    (hS : IsSpacelikeRectSet F S) (b : OrthonormalBasis ι ℝ 𝒱) (f : ι → Spacetime → ℂ)
    (hcont : ∀ α, ContinuousOn (f α) S)
    (hbdd : ∀ α, Bornology.IsBounded (f α '' S)) : SurfacePieceSection 𝒱 where
  frame := F
  surface := S
  isRect := hS
  field x := ∑ α, f α x • b.complexifyL2 α
  continuousOn_field :=
    continuousOn_finsetSum Finset.univ fun α _ ↦ (hcont α).smul continuousOn_const
  bounded_field := by
    have hC : ∀ α, ∃ C : ℝ, ∀ y ∈ f α '' S, ‖y‖ ≤ C := fun α ↦ by
      obtain ⟨R, hR⟩ := (hbdd α).subset_closedBall 0
      exact ⟨R, fun y hy ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy⟩
    choose C hC using hC
    refine (Metric.isBounded_closedBall :
      Bornology.IsBounded (Metric.closedBall
        (0 : WithLp 2 (TauCeti.Complexification 𝒱)) (∑ α, C α))).subset ?_
    rintro _ ⟨x, hxS, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
    rw [norm_smul, b.complexifyL2.orthonormal.1 α, mul_one]
    exact hC α (f α x) ⟨x, hxS, rfl⟩

@[simp]
theorem ofBasisCoeff_frame {ι : Type*} [Fintype ι] (F : SpacelikeFrame) (S : Set Spacetime)
    (hS : IsSpacelikeRectSet F S) (b : OrthonormalBasis ι ℝ 𝒱) (f : ι → Spacetime → ℂ)
    (hcont : ∀ α, ContinuousOn (f α) S) (hbdd : ∀ α, Bornology.IsBounded (f α '' S)) :
    (ofBasisCoeff F S hS b f hcont hbdd).frame = F := by rfl

@[simp]
theorem ofBasisCoeff_surface {ι : Type*} [Fintype ι] (F : SpacelikeFrame) (S : Set Spacetime)
    (hS : IsSpacelikeRectSet F S) (b : OrthonormalBasis ι ℝ 𝒱) (f : ι → Spacetime → ℂ)
    (hcont : ∀ α, ContinuousOn (f α) S) (hbdd : ∀ α, Bornology.IsBounded (f α '' S)) :
    (ofBasisCoeff F S hS b f hcont hbdd).surface = S := by rfl

@[simp]
theorem ofBasisCoeff_field {ι : Type*} [Fintype ι] (F : SpacelikeFrame) (S : Set Spacetime)
    (hS : IsSpacelikeRectSet F S) (b : OrthonormalBasis ι ℝ 𝒱) (f : ι → Spacetime → ℂ)
    (hcont : ∀ α, ContinuousOn (f α) S) (hbdd : ∀ α, Bornology.IsBounded (f α '' S))
    (x : Spacetime) :
    (ofBasisCoeff F S hS b f hcont hbdd).field x =
      ∑ α, f α x • b.complexifyL2 α := by rfl

end SurfacePieceSection

/-! ### Multi-Piece Surface Section Families (`SurfaceSection`) -/

/-- A multi-piece section $\sum_{u=1}^n (S_u, f^u, \{\hat{f}_0^u, \hat{f}_1^u\})$ defined over a
bounded space-like surface `surface : SpacelikeSurface`, assigning a continuous bounded
$\mathcal{V}_{\mathbb{C}}$-valued field to each rectangular component (`main.tex:292-294`). -/
structure SurfaceSection (𝒱 : Type*) [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱] where
  /-- Underlying bounded disjoint union of rectangular space-like pieces and frames. -/
  surface : SpacelikeSurface
  /-- Field assigned to each rectangular component `u : Fin surface.n`. -/
  fields : Fin surface.n → Spacetime → WithLp 2 (TauCeti.Complexification 𝒱)
  /-- Continuity of each component field on its rectangular piece. -/
  continuousOn_fields : ∀ u, ContinuousOn (fields u) (surface.pieces u)
  /-- Boundedness of the image `fields u '' surface.pieces u` on each component. -/
  bounded_fields : ∀ u, Bornology.IsBounded (fields u '' surface.pieces u)

namespace SurfaceSection

variable {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]

/-- Extensionality for `SurfaceSection` on `surface` and `fields`. -/
theorem ext {σ₁ σ₂ : SurfaceSection 𝒱} (hsurf : σ₁.surface = σ₂.surface)
    (hfields : ∀ u : Fin σ₁.surface.n,
      σ₁.fields u = σ₂.fields (Fin.cast (congrArg SpacelikeSurface.n hsurf) u)) :
    σ₁ = σ₂ := by
  cases σ₁ with | mk S₁ f₁ hc₁ hb₁ =>
  cases σ₂ with | mk S₂ f₂ hc₂ hb₂ =>
  dsimp at hsurf hfields
  subst hsurf
  have hf : f₁ = f₂ := funext fun u ↦ hfields u
  subst hf
  rfl

/-- Extract the `u`-th component of a `SurfaceSection 𝒱` as a `SurfacePieceSection 𝒱`. -/
def piece (σ : SurfaceSection 𝒱) (u : Fin σ.surface.n) : SurfacePieceSection 𝒱 where
  frame := σ.surface.frames u
  surface := σ.surface.pieces u
  isRect := σ.surface.isRect u
  field := σ.fields u
  continuousOn_field := σ.continuousOn_fields u
  bounded_field := σ.bounded_fields u

@[simp]
theorem piece_frame (σ : SurfaceSection 𝒱) (u : Fin σ.surface.n) :
    (σ.piece u).frame = σ.surface.frames u := by rfl

@[simp]
theorem piece_surface (σ : SurfaceSection 𝒱) (u : Fin σ.surface.n) :
    (σ.piece u).surface = σ.surface.pieces u := by rfl

@[simp]
theorem piece_field (σ : SurfaceSection 𝒱) (u : Fin σ.surface.n) :
    (σ.piece u).field = σ.fields u := by rfl

theorem piece_sliceCoord (σ : SurfaceSection 𝒱) (u : Fin σ.surface.n) :
    (σ.piece u).sliceCoord = σ.surface.sliceCoord u := by
  rw [SurfacePieceSection.sliceCoord_def, SpacelikeSurface.sliceCoord_def]
  rfl

/-- Embed a single `SurfacePieceSection 𝒱` as a one-component `SurfaceSection 𝒱`. -/
@[expose] def ofPiece (s : SurfacePieceSection 𝒱) : SurfaceSection 𝒱 where
  surface :=
    { n := 1
      pieces _ := s.surface
      frames _ := s.frame
      isRect _ := s.isRect
      pairwiseDisjoint u v hne := absurd (Subsingleton.elim u v) hne }
  fields _ := s.field
  continuousOn_fields _ := s.continuousOn_field
  bounded_fields _ := s.bounded_field

@[simp]
theorem ofPiece_n (s : SurfacePieceSection 𝒱) : (ofPiece s).surface.n = 1 := by rfl

@[simp]
theorem ofPiece_piece (s : SurfacePieceSection 𝒱) (u : Fin 1) :
    (ofPiece s).piece u = s :=
  SurfacePieceSection.ext rfl rfl (rfl : ((ofPiece s).piece u).field = s.field)

/-- Zero multi-piece section over a `SpacelikeSurface`. -/
@[expose] def zero (S : SpacelikeSurface) : SurfaceSection 𝒱 where
  surface := S
  fields _ := 0
  continuousOn_fields _ := continuousOn_const
  bounded_fields _ :=
    (Bornology.isBounded_singleton (x := (0 : WithLp 2 (TauCeti.Complexification 𝒱)))).subset
      (by rintro _ ⟨_, _, rfl⟩; rfl)

@[simp]
theorem zero_surface (S : SpacelikeSurface) : (zero (𝒱 := 𝒱) S).surface = S := by rfl

@[simp]
theorem zero_fields (S : SpacelikeSurface) (u : Fin S.n) :
    (zero (𝒱 := 𝒱) S).fields u = 0 := by rfl

/-- Piecewise-constant multi-piece section over `S : SpacelikeSurface`. -/
@[expose] def const (S : SpacelikeSurface) (v : Fin S.n → WithLp 2 (TauCeti.Complexification 𝒱)) :
    SurfaceSection 𝒱 where
  surface := S
  fields u _ := v u
  continuousOn_fields _ := continuousOn_const
  bounded_fields u := (Bornology.isBounded_singleton (x := v u)).subset
    (by rintro _ ⟨_, _, rfl⟩; rfl)

@[simp]
theorem const_surface (S : SpacelikeSurface)
    (v : Fin S.n → WithLp 2 (TauCeti.Complexification 𝒱)) :
    (const S v).surface = S := by rfl

@[simp]
theorem const_fields (S : SpacelikeSurface)
    (v : Fin S.n → WithLp 2 (TauCeti.Complexification 𝒱)) (u : Fin S.n) (x : Spacetime) :
    (const S v).fields u x = v u := by rfl

/-- Multi-piece section $\sum_{u=1}^n (S_u, f_\alpha^u \otimes E^\alpha, \{\hat{f}_0^u,
\hat{f}_1^u\})$ built from an orthonormal basis `b` of `𝒱` and component functions `f`
(`main.tex:292-294`). -/
@[expose] def ofBasisCoeff {ι : Type*} [Fintype ι] (S : SpacelikeSurface)
    (b : OrthonormalBasis ι ℝ 𝒱) (f : Fin S.n → ι → Spacetime → ℂ)
    (hcont : ∀ u α, ContinuousOn (f u α) (S.pieces u))
    (hbdd : ∀ u α, Bornology.IsBounded (f u α '' S.pieces u)) : SurfaceSection 𝒱 where
  surface := S
  fields u x := ∑ α, f u α x • b.complexifyL2 α
  continuousOn_fields u :=
    continuousOn_finsetSum Finset.univ fun α _ ↦ (hcont u α).smul continuousOn_const
  bounded_fields u := by
    have hC : ∀ α, ∃ C : ℝ, ∀ y ∈ f u α '' S.pieces u, ‖y‖ ≤ C := fun α ↦ by
      obtain ⟨R, hR⟩ := (hbdd u α).subset_closedBall 0
      exact ⟨R, fun y hy ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy⟩
    choose C hC using hC
    refine (Metric.isBounded_closedBall :
      Bornology.IsBounded (Metric.closedBall
        (0 : WithLp 2 (TauCeti.Complexification 𝒱)) (∑ α, C α))).subset ?_
    rintro _ ⟨x, hxS, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
    rw [norm_smul, b.complexifyL2.orthonormal.1 α, mul_one]
    exact hC α (f u α x) ⟨x, hxS, rfl⟩

@[simp]
theorem ofBasisCoeff_surface {ι : Type*} [Fintype ι] (S : SpacelikeSurface)
    (b : OrthonormalBasis ι ℝ 𝒱) (f : Fin S.n → ι → Spacetime → ℂ)
    (hcont : ∀ u α, ContinuousOn (f u α) (S.pieces u))
    (hbdd : ∀ u α, Bornology.IsBounded (f u α '' S.pieces u)) :
    (ofBasisCoeff S b f hcont hbdd).surface = S := by rfl

@[simp]
theorem ofBasisCoeff_piece {ι : Type*} [Fintype ι] (S : SpacelikeSurface)
    (b : OrthonormalBasis ι ℝ 𝒱) (f : Fin S.n → ι → Spacetime → ℂ)
    (hcont : ∀ u α, ContinuousOn (f u α) (S.pieces u))
    (hbdd : ∀ u α, Bornology.IsBounded (f u α '' S.pieces u)) (u : Fin S.n) :
    (ofBasisCoeff S b f hcont hbdd).piece u =
      SurfacePieceSection.ofBasisCoeff (S.frames u) (S.pieces u) (S.isRect u) b
        (f u) (hcont u) (hbdd u) :=
  SurfacePieceSection.ext rfl rfl rfl

end SurfaceSection

/-- Concrete two-piece constant section over the parallel disjoint unit squares
`twoSliceUnitSurface` (`n = 2`). -/
@[expose] def twoSliceUnitSection {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (v₀ v₁ : WithLp 2 (TauCeti.Complexification 𝒱)) : SurfaceSection 𝒱 :=
  SurfaceSection.const twoSliceUnitSurface fun u ↦ ![v₀, v₁] (Fin.cast twoSliceUnitSurface_n u)

@[simp]
theorem twoSliceUnitSection_surface {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (v₀ v₁ : WithLp 2 (TauCeti.Complexification 𝒱)) :
    (twoSliceUnitSection v₀ v₁).surface = twoSliceUnitSurface := by rfl

/-- Concrete two-piece constant section over `twoFrameSurface` (`n = 2`), carrying distinct
Lorentz frames `stdFrame` and `(boostX3 1 : LorentzGroup4) • stdFrame`. -/
@[expose] def twoFrameSection {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (v₀ v₁ : WithLp 2 (TauCeti.Complexification 𝒱)) : SurfaceSection 𝒱 :=
  SurfaceSection.const twoFrameSurface fun u ↦ ![v₀, v₁] (Fin.cast twoFrameSurface_n u)

@[simp]
theorem twoFrameSection_surface {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (v₀ v₁ : WithLp 2 (TauCeti.Complexification 𝒱)) :
    (twoFrameSection v₀ v₁).surface = twoFrameSurface := by rfl

end Papers.arxiv_2303_00156
