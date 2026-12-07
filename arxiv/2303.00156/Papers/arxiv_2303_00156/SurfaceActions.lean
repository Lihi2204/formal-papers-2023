module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian P. C. Lim, "An unitary
   representation of inhomogeneous ${\rm SL}(2,\mathbb{C})$ using surfaces in $\mathbb{R}^4$",
   arXiv:2303.00156 (v4), https://arxiv.org/abs/2303.00156. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00156.QuantumHilbertSpace

/-!
# Poincaré and Inhomogeneous $\mathrm{SL}(2, \mathbb{C})$ Actions on Surface Sections

Formalizes the group actions underlying Section 4 (Eq. `e.u.4` and the cocycle / isometry core
of Theorem `t.b.2`) of Adrian P. C. Lim, *An unitary representation of inhomogeneous
$\mathrm{SL}(2, \mathbb{C})$ using surfaces in $\mathbb{R}^4$* (`arXiv:2303.00156v4`), under
standard Lean axioms:

- `poincarePhaseFactor` and `phaseFactor`: unimodular phase factors and group-action cocycle
  laws (`poincarePhaseFactor_mul`, `phaseFactor_mul`).
- `poincareKeyAct`, `poincareKeyEquiv`, and `poincareActHomeomorph`.
- Induced actions on piece sections (`poincareActSection`, `sl2ActSection`), multi-piece
  section families (`poincareActSurfaceSection`, `sl2ActSurfaceSection`), ambient space
  (`poincareActAmbient`), and the pre-Hilbert space (`poincareActVec`) together with
  equivariance (`poincareActVec_toVector`, `sl2ActVec_toVector`) and inner-product preservation
  (`inner_poincareActVec_poincareActVec`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_00156

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate Matrix

/-! ### Private Upstream Helpers -/

private theorem inhomSL2C_eq_mk (g : InhomogeneousSL2C) :
    g = inhomSL2CMk (Multiplicative.toAdd g.left) g.right := by
  rw [inhomSL2CMk_def]
  exact SemidirectProduct.ext rfl rfl

private theorem inhomSL2CToPoincare_left (g : InhomogeneousSL2C) :
    (inhomSL2CToPoincare g).left = g.left := by
  conv_lhs => rw [inhomSL2C_eq_mk g]
  rw [inhomSL2CToPoincare_mk, poincareMk_left]
  rfl

private theorem inhomSL2CToPoincare_right (g : InhomogeneousSL2C) :
    (inhomSL2CToPoincare g).right = (spinorToLorentz g.right : LorentzGroup4) := by
  conv_lhs => rw [inhomSL2C_eq_mk g]
  rw [inhomSL2CToPoincare_mk, poincareMk_right]

private theorem sl2_smul_frame_eq (M : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (F : SpacelikeFrame) :
    ((spinorToLorentz M : RestrictedLorentzGroup4) : LorentzGroup4) • F = M • F := by
  ext <;> simp

/-! ### Phase Factor, Group Key Action, and Cocycle Laws -/

/-- Unimodular phase factor $e^{-i \vec{a} \cdot (\hat{H} \Lambda \hat{f}_0 +
\hat{P} \Lambda \hat{f}_1)}$ for an element `g` of the Poincaré group acting on frame `F`. -/
def poincarePhaseFactor (Hhat Phat : ℝ) (g : PoincareGroup) (F : SpacelikeFrame) : ℂ :=
  Complex.exp (-Complex.I *
    ((minkowskiInner (Multiplicative.toAdd g.left)
      (Hhat • (g.right • F).f₀ + Phat • (g.right • F).f₁) : ℝ) : ℂ))

theorem poincarePhaseFactor_def (Hhat Phat : ℝ) (g : PoincareGroup) (F : SpacelikeFrame) :
    poincarePhaseFactor Hhat Phat g F = Complex.exp (-Complex.I *
      ((minkowskiInner (Multiplicative.toAdd g.left)
        (Hhat • (g.right • F).f₀ + Phat • (g.right • F).f₁) : ℝ) : ℂ)) := by rfl

/-- Unimodular phase factor for an element `g` of inhomogeneous $\mathrm{SL}(2, \mathbb{C})$
acting on frame `F`. -/
def phaseFactor (Hhat Phat : ℝ) (g : InhomogeneousSL2C) (F : SpacelikeFrame) : ℂ :=
  poincarePhaseFactor Hhat Phat (inhomSL2CToPoincare g) F

theorem phaseFactor_def (Hhat Phat : ℝ) (g : InhomogeneousSL2C) (F : SpacelikeFrame) :
    phaseFactor Hhat Phat g F = poincarePhaseFactor Hhat Phat (inhomSL2CToPoincare g) F := by
  rfl

theorem phaseFactor_eq_poincarePhaseFactor (Hhat Phat : ℝ) (g : InhomogeneousSL2C)
    (F : SpacelikeFrame) :
    phaseFactor Hhat Phat g F = poincarePhaseFactor Hhat Phat (inhomSL2CToPoincare g) F := by
  rfl

theorem poincarePhaseFactor_mk (Hhat Phat : ℝ) (a : Spacetime) (Λ : LorentzGroup4)
    (F : SpacelikeFrame) :
    poincarePhaseFactor Hhat Phat (poincareMk a Λ) F =
      Complex.exp (-Complex.I *
        ((minkowskiInner a (Hhat • (Λ • F).f₀ + Phat • (Λ • F).f₁) : ℝ) : ℂ)) := by
  rw [poincarePhaseFactor_def, poincareMk_left, poincareMk_right]
  rfl

theorem phaseFactor_mk (Hhat Phat : ℝ) (a : Spacetime)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (F : SpacelikeFrame) :
    phaseFactor Hhat Phat (inhomSL2CMk a Λ) F =
      Complex.exp (-Complex.I *
        ((minkowskiInner a (Hhat • (Λ • F).f₀ + Phat • (Λ • F).f₁) : ℝ) : ℂ)) := by
  rw [phaseFactor_def, inhomSL2CToPoincare_mk, poincarePhaseFactor_mk, sl2_smul_frame_eq]

@[simp]
theorem norm_poincarePhaseFactor (Hhat Phat : ℝ) (g : PoincareGroup) (F : SpacelikeFrame) :
    ‖poincarePhaseFactor Hhat Phat g F‖ = 1 := by
  rw [poincarePhaseFactor_def]
  set r : ℝ := minkowskiInner (Multiplicative.toAdd g.left)
    (Hhat • (g.right • F).f₀ + Phat • (g.right • F).f₁)
  have h : -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (-r)

@[simp]
theorem norm_phaseFactor (Hhat Phat : ℝ) (g : InhomogeneousSL2C) (F : SpacelikeFrame) :
    ‖phaseFactor Hhat Phat g F‖ = 1 :=
  norm_poincarePhaseFactor Hhat Phat (inhomSL2CToPoincare g) F

@[simp]
theorem conj_mul_poincarePhaseFactor (Hhat Phat : ℝ) (g : PoincareGroup) (F : SpacelikeFrame) :
    conj (poincarePhaseFactor Hhat Phat g F) * poincarePhaseFactor Hhat Phat g F = 1 := by
  have h : Complex.normSq (poincarePhaseFactor Hhat Phat g F) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_poincarePhaseFactor, one_pow]
  rw [mul_comm, Complex.mul_conj, h, Complex.ofReal_one]

theorem poincarePhaseFactor_ne_zero (Hhat Phat : ℝ) (g : PoincareGroup) (F : SpacelikeFrame) :
    poincarePhaseFactor Hhat Phat g F ≠ 0 := by
  rw [poincarePhaseFactor_def]
  exact Complex.exp_ne_zero _

@[simp]
theorem poincarePhaseFactor_one (Hhat Phat : ℝ) (F : SpacelikeFrame) :
    poincarePhaseFactor Hhat Phat 1 F = 1 := by
  rw [poincarePhaseFactor_def]
  have h0 : Multiplicative.toAdd (1 : PoincareGroup).left = 0 := rfl
  rw [h0, minkowskiInner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

@[simp]
theorem phaseFactor_one (Hhat Phat : ℝ) (F : SpacelikeFrame) :
    phaseFactor Hhat Phat 1 F = 1 := by
  rw [phaseFactor_def, map_one, poincarePhaseFactor_one]

theorem poincarePhaseFactor_mul (Hhat Phat : ℝ) (g h : PoincareGroup) (F : SpacelikeFrame) :
    poincarePhaseFactor Hhat Phat (g * h) F =
      poincarePhaseFactor Hhat Phat g (h.right • F) * poincarePhaseFactor Hhat Phat h F := by
  rw [poincarePhaseFactor_def, poincarePhaseFactor_def, poincarePhaseFactor_def,
    ← Complex.exp_add]
  congr 1
  have hleft : Multiplicative.toAdd (g * h).left =
      Multiplicative.toAdd g.left +
        (g.right : Spacetime → Spacetime) (Multiplicative.toAdd h.left) := by
    rw [SemidirectProduct.mul_left, toAdd_mul, toAdd_lorentzMulAut]; rfl
  have hright : (g * h).right • F = g.right • (h.right • F) := by
    rw [SemidirectProduct.mul_right, mul_smul]
  let F' := h.right • F
  let w : Spacetime := Hhat • F'.f₀ + Phat • F'.f₁
  have hw : Hhat • (g.right • F').f₀ + Phat • (g.right • F').f₁ =
      (g.right : Spacetime → Spacetime) w := by
    simp only [w, lorentz_smul_frame_f₀, lorentz_smul_frame_f₁]
    change _ = (g.right : Spacetime ≃L[ℝ] Spacetime) (Hhat • F'.f₀ + Phat • F'.f₁)
    rw [map_add, map_smul, map_smul]; rfl
  rw [hleft, hright]
  change -Complex.I * ((minkowskiInner (Multiplicative.toAdd g.left +
      (g.right : Spacetime → Spacetime) (Multiplicative.toAdd h.left))
      (Hhat • (g.right • F').f₀ + Phat • (g.right • F').f₁) : ℝ) : ℂ) =
    -Complex.I * ((minkowskiInner (Multiplicative.toAdd g.left)
      (Hhat • (g.right • F').f₀ + Phat • (g.right • F').f₁) : ℝ) : ℂ) +
    -Complex.I * ((minkowskiInner (Multiplicative.toAdd h.left) w : ℝ) : ℂ)
  rw [hw, minkowskiInner_add_left, lorentzGroup4_map_minkowskiInner g.right]
  push_cast
  ring

theorem phaseFactor_mul (Hhat Phat : ℝ) (g h : InhomogeneousSL2C) (F : SpacelikeFrame) :
    phaseFactor Hhat Phat (g * h) F =
      phaseFactor Hhat Phat g (h.right • F) * phaseFactor Hhat Phat h F := by
  rw [phaseFactor_def, phaseFactor_def, phaseFactor_def, map_mul, poincarePhaseFactor_mul,
    inhomSL2CToPoincare_right, sl2_smul_frame_eq]

/-- Action of the Poincaré group on `(frame, sliceCoord)` keys. -/
def poincareKeyAct (g : PoincareGroup) (k : SpacelikeFrame × (ℝ × ℝ)) :
    SpacelikeFrame × (ℝ × ℝ) :=
  (g.right • k.1, k.2 + frameCoord (g.right • k.1) (Multiplicative.toAdd g.left))

theorem poincareKeyAct_def (g : PoincareGroup) (k : SpacelikeFrame × (ℝ × ℝ)) :
    poincareKeyAct g k =
      (g.right • k.1, k.2 + frameCoord (g.right • k.1) (Multiplicative.toAdd g.left)) := by rfl

@[simp]
theorem poincareKeyAct_one (k : SpacelikeFrame × (ℝ × ℝ)) : poincareKeyAct 1 k = k := by
  rw [poincareKeyAct_def]
  have hr : (1 : PoincareGroup).right • k.1 = k.1 := one_smul _ _
  have hl : Multiplicative.toAdd (1 : PoincareGroup).left = 0 := rfl
  rw [hr, hl, frameCoord_zero, add_zero]

theorem poincareKeyAct_mul (g h : PoincareGroup) (k : SpacelikeFrame × (ℝ × ℝ)) :
    poincareKeyAct (g * h) k = poincareKeyAct g (poincareKeyAct h k) := by
  rw [poincareKeyAct_def, poincareKeyAct_def, poincareKeyAct_def]
  have hr : (g * h).right • k.1 = g.right • (h.right • k.1) := by
    rw [SemidirectProduct.mul_right, mul_smul]
  have hl : Multiplicative.toAdd (g * h).left =
      Multiplicative.toAdd g.left +
        (g.right : Spacetime → Spacetime) (Multiplicative.toAdd h.left) := by
    rw [SemidirectProduct.mul_left, toAdd_mul, toAdd_lorentzMulAut]; rfl
  ext : 1
  · exact hr
  · dsimp only
    rw [hr, hl, frameCoord_add, frameCoord_lorentz_smul]
    abel

/-- Equiv on `(frame, sliceCoord)` keys induced by a Poincaré group element `g`. -/
def poincareKeyEquiv (g : PoincareGroup) :
    (SpacelikeFrame × (ℝ × ℝ)) ≃ (SpacelikeFrame × (ℝ × ℝ)) where
  toFun := poincareKeyAct g
  invFun := poincareKeyAct g⁻¹
  left_inv k := by rw [← poincareKeyAct_mul, inv_mul_cancel, poincareKeyAct_one]
  right_inv k := by rw [← poincareKeyAct_mul, mul_inv_cancel, poincareKeyAct_one]

@[simp]
theorem poincareKeyEquiv_apply (g : PoincareGroup) (k : SpacelikeFrame × (ℝ × ℝ)) :
    poincareKeyEquiv g k = poincareKeyAct g k := by rfl

@[simp]
theorem poincareKeyEquiv_symm (g : PoincareGroup) :
    (poincareKeyEquiv g).symm = poincareKeyEquiv g⁻¹ := by
  ext : 1; rfl

theorem poincareKeyEquiv_symm_apply (g : PoincareGroup) (k : SpacelikeFrame × (ℝ × ℝ)) :
    (poincareKeyEquiv g).symm k = poincareKeyAct g⁻¹ k := by rfl

/-- Homeomorphism of `Spacetime` given by the affine Poincaré transformation `poincareAct g`. -/
def poincareActHomeomorph (g : PoincareGroup) : Spacetime ≃ₜ Spacetime where
  toFun := poincareAct g
  invFun := poincareAct g⁻¹
  left_inv x := by rw [← poincareAct_mul, inv_mul_cancel, poincareAct_one]
  right_inv x := by rw [← poincareAct_mul, mul_inv_cancel, poincareAct_one]
  continuous_toFun := by
    have h : poincareAct g =
        fun x ↦ (g.right : Spacetime ≃L[ℝ] Spacetime) x + Multiplicative.toAdd g.left := by
      funext x; rw [poincareAct_def]; rfl
    rw [h]
    exact (g.right : Spacetime ≃L[ℝ] Spacetime).continuous.add continuous_const
  continuous_invFun := by
    have h : poincareAct g⁻¹ =
        fun x ↦ (g⁻¹.right : Spacetime ≃L[ℝ] Spacetime) x +
          Multiplicative.toAdd g⁻¹.left := by
      funext x; rw [poincareAct_def]; rfl
    rw [h]
    exact (g⁻¹.right : Spacetime ≃L[ℝ] Spacetime).continuous.add continuous_const

@[simp]
theorem poincareActHomeomorph_apply (g : PoincareGroup) (x : Spacetime) :
    poincareActHomeomorph g x = poincareAct g x := by rfl

@[simp]
theorem poincareActHomeomorph_symm_apply (g : PoincareGroup) (x : Spacetime) :
    (poincareActHomeomorph g).symm x = poincareAct g⁻¹ x := by rfl

/-! ### Action on `SurfacePieceSection 𝒱` and `SurfaceSection 𝒱` -/

section SurfaceAction

variable {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]

/-- Action of a Poincaré group element `g` on a single `SurfacePieceSection 𝒱`. -/
def poincareActSection (Hhat Phat : ℝ) (g : PoincareGroup) (s : SurfacePieceSection 𝒱) :
    SurfacePieceSection 𝒱 where
  frame := g.right • s.frame
  surface := poincareAct g '' s.surface
  isRect := by
    have himg : poincareAct g '' s.surface =
        (fun x ↦ (g.right : Spacetime → Spacetime) x +
          Multiplicative.toAdd g.left) '' s.surface := by
      ext y; simp [poincareAct_def]
    rw [himg]
    exact s.isRect.lorentz_add g.right (Multiplicative.toAdd g.left)
  field y := poincarePhaseFactor Hhat Phat g s.frame • s.field (poincareAct g⁻¹ y)
  continuousOn_field := by
    have hsub : Set.MapsTo (poincareAct g⁻¹) (poincareAct g '' s.surface) s.surface := by
      rintro y ⟨x, hx, rfl⟩
      rw [← poincareAct_mul, inv_mul_cancel, poincareAct_one]
      exact hx
    have hcomp : ContinuousOn (fun y ↦ s.field (poincareAct g⁻¹ y))
        (poincareAct g '' s.surface) :=
      s.continuousOn_field.comp (poincareActHomeomorph g).symm.continuous.continuousOn hsub
    exact hcomp.const_smul (poincarePhaseFactor Hhat Phat g s.frame)
  bounded_field := by
    obtain ⟨R, hR⟩ := s.bounded_field.subset_closedBall 0
    refine (Metric.isBounded_closedBall :
      Bornology.IsBounded (Metric.closedBall
        (0 : WithLp 2 (TauCeti.Complexification 𝒱)) R)).subset ?_
    rintro _ ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    dsimp only
    rw [Metric.mem_closedBall, dist_zero_right, ← poincareAct_mul, inv_mul_cancel,
      poincareAct_one, norm_smul, norm_poincarePhaseFactor, one_mul]
    simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨x, hx, rfl⟩

@[simp]
theorem poincareActSection_frame (Hhat Phat : ℝ) (g : PoincareGroup)
    (s : SurfacePieceSection 𝒱) :
    (poincareActSection Hhat Phat g s).frame = g.right • s.frame := by rfl

@[simp]
theorem poincareActSection_surface (Hhat Phat : ℝ) (g : PoincareGroup)
    (s : SurfacePieceSection 𝒱) :
    (poincareActSection Hhat Phat g s).surface = poincareAct g '' s.surface := by rfl

@[simp]
theorem poincareActSection_field (Hhat Phat : ℝ) (g : PoincareGroup)
    (s : SurfacePieceSection 𝒱) (y : Spacetime) :
    (poincareActSection Hhat Phat g s).field y =
      poincarePhaseFactor Hhat Phat g s.frame • s.field (poincareAct g⁻¹ y) := by rfl

/-- Action of `InhomogeneousSL2C` on a `SurfacePieceSection 𝒱` (Eq. `e.u.4`). -/
def sl2ActSection (Hhat Phat : ℝ) (g : InhomogeneousSL2C) (s : SurfacePieceSection 𝒱) :
    SurfacePieceSection 𝒱 :=
  poincareActSection Hhat Phat (inhomSL2CToPoincare g) s

theorem sl2ActSection_def (Hhat Phat : ℝ) (g : InhomogeneousSL2C)
    (s : SurfacePieceSection 𝒱) :
    sl2ActSection Hhat Phat g s =
      poincareActSection Hhat Phat (inhomSL2CToPoincare g) s := by rfl

@[simp]
theorem sl2ActSection_frame (Hhat Phat : ℝ) (g : InhomogeneousSL2C)
    (s : SurfacePieceSection 𝒱) :
    (sl2ActSection Hhat Phat g s).frame = g.right • s.frame := by
  rw [sl2ActSection_def, poincareActSection_frame, inhomSL2CToPoincare_right,
    sl2_smul_frame_eq]

@[simp]
theorem sl2ActSection_surface (Hhat Phat : ℝ) (g : InhomogeneousSL2C)
    (s : SurfacePieceSection 𝒱) :
    (sl2ActSection Hhat Phat g s).surface = (fun x ↦ g • x) '' s.surface := by
  rw [sl2ActSection_def, poincareActSection_surface]
  congr 1
  funext x
  rw [poincareAct_def, inhomSL2CToPoincare_left, inhomSL2CToPoincare_right,
    inhomSL2C_smul_apply]
  rfl

@[simp]
theorem sl2ActSection_field (Hhat Phat : ℝ) (g : InhomogeneousSL2C)
    (s : SurfacePieceSection 𝒱) (y : Spacetime) :
    (sl2ActSection Hhat Phat g s).field y =
      phaseFactor Hhat Phat g s.frame • s.field (g⁻¹ • y) := by
  rw [sl2ActSection_def, poincareActSection_field, phaseFactor_eq_poincarePhaseFactor]
  congr 2
  rw [← map_inv, poincareAct_def, inhomSL2CToPoincare_left, inhomSL2CToPoincare_right,
    inhomSL2C_smul_apply]
  rfl

theorem poincareActSection_sliceCoord (Hhat Phat : ℝ) (g : PoincareGroup)
    (s : SurfacePieceSection 𝒱) :
    (poincareActSection Hhat Phat g s).sliceCoord =
      s.sliceCoord + frameCoord (g.right • s.frame) (Multiplicative.toAdd g.left) := by
  refine SurfacePieceSection.sliceCoord_eq_of_subset ?_
  rw [poincareActSection_surface, poincareActSection_frame]
  have himg : poincareAct g '' s.surface =
      (fun x ↦ (g.right : Spacetime → Spacetime) x +
        Multiplicative.toAdd g.left) '' s.surface := by
    ext y; simp [poincareAct_def]
  rw [himg, ← affineSlice_lorentz_add g.right (Multiplicative.toAdd g.left) s.frame s.sliceCoord]
  exact Set.image_mono s.subset_affineSlice

theorem poincareActSection_extField (Hhat Phat : ℝ) (g : PoincareGroup)
    (s : SurfacePieceSection 𝒱) (y : Spacetime) :
    (poincareActSection Hhat Phat g s).extField y =
      poincarePhaseFactor Hhat Phat g s.frame • s.extField (poincareAct g⁻¹ y) := by
  have hmem : y ∈ poincareAct g '' s.surface ↔ poincareAct g⁻¹ y ∈ s.surface := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [← poincareAct_mul, inv_mul_cancel, poincareAct_one]
    · intro hx
      exact ⟨poincareAct g⁻¹ y, hx, by rw [← poincareAct_mul, mul_inv_cancel, poincareAct_one]⟩
  by_cases hy : y ∈ poincareAct g '' s.surface
  · have hy' : poincareAct g⁻¹ y ∈ s.surface := hmem.mp hy
    rw [(poincareActSection Hhat Phat g s).extField_of_mem hy, s.extField_of_mem hy',
      poincareActSection_field]
  · have hy' : poincareAct g⁻¹ y ∉ s.surface := mt hmem.mpr hy
    rw [(poincareActSection Hhat Phat g s).extField_of_notMem hy, s.extField_of_notMem hy',
      smul_zero]

/-- Induced action of `PoincareGroup` on a multi-piece section `σ : SurfaceSection 𝒱`,
transforming the underlying `SpacelikeSurface` by `g • σ.surface` and each component field
by Eq. `e.u.4`. -/
@[expose] def poincareActSurfaceSection (Hhat Phat : ℝ) (g : PoincareGroup)
    (σ : SurfaceSection 𝒱) : SurfaceSection 𝒱 where
  surface := g • σ.surface
  fields u :=
    let u₀ : Fin σ.surface.n := Fin.cast (poincare_smul_surface_n g σ.surface) u
    (poincareActSection Hhat Phat g (σ.piece u₀)).field
  continuousOn_fields u := by
    let u₀ : Fin σ.surface.n := Fin.cast (poincare_smul_surface_n g σ.surface) u
    have hpiece : (g • σ.surface).pieces u =
        (poincareActSection Hhat Phat g (σ.piece u₀)).surface := by
      rw [poincareActSection_surface, SurfaceSection.piece_surface,
        ← poincare_smul_surface_pieces g σ.surface u₀]
      rfl
    rw [hpiece]
    exact (poincareActSection Hhat Phat g (σ.piece u₀)).continuousOn_field
  bounded_fields u := by
    let u₀ : Fin σ.surface.n := Fin.cast (poincare_smul_surface_n g σ.surface) u
    have hpiece : (g • σ.surface).pieces u =
        (poincareActSection Hhat Phat g (σ.piece u₀)).surface := by
      rw [poincareActSection_surface, SurfaceSection.piece_surface,
        ← poincare_smul_surface_pieces g σ.surface u₀]
      rfl
    rw [hpiece]
    exact (poincareActSection Hhat Phat g (σ.piece u₀)).bounded_field

@[simp]
theorem poincareActSurfaceSection_surface (Hhat Phat : ℝ) (g : PoincareGroup)
    (σ : SurfaceSection 𝒱) :
    (poincareActSurfaceSection Hhat Phat g σ).surface = g • σ.surface := by rfl

theorem poincareActSurfaceSection_piece (Hhat Phat : ℝ) (g : PoincareGroup)
    (σ : SurfaceSection 𝒱) (u : Fin σ.surface.n) :
    (poincareActSurfaceSection Hhat Phat g σ).piece
        (Fin.cast (poincare_smul_surface_n g σ.surface).symm u) =
      poincareActSection Hhat Phat g (σ.piece u) := by
  refine SurfacePieceSection.ext ?_ ?_ ?_
  · rw [SurfaceSection.piece_frame, poincareActSection_frame, SurfaceSection.piece_frame]
    exact poincare_smul_surface_frames g σ.surface u
  · rw [SurfaceSection.piece_surface, poincareActSection_surface, SurfaceSection.piece_surface]
    exact poincare_smul_surface_pieces g σ.surface u
  · rw [SurfaceSection.piece_field]
    dsimp only [poincareActSurfaceSection]
    congr 2

@[simp]
theorem poincareActSurfaceSection_fields (Hhat Phat : ℝ) (g : PoincareGroup)
    (σ : SurfaceSection 𝒱) (u : Fin σ.surface.n) (y : Spacetime) :
    (poincareActSurfaceSection Hhat Phat g σ).fields
        (Fin.cast (poincare_smul_surface_n g σ.surface).symm u) y =
      poincarePhaseFactor Hhat Phat g (σ.surface.frames u) • σ.fields u (poincareAct g⁻¹ y) := by
  rw [← SurfaceSection.piece_field, poincareActSurfaceSection_piece, poincareActSection_field,
    SurfaceSection.piece_frame, SurfaceSection.piece_field]

/-- Induced action of `InhomogeneousSL2C` on a multi-piece section `σ : SurfaceSection 𝒱`,
transforming the underlying `SpacelikeSurface` by `g • σ.surface` (Eq. `e.u.4`). -/
@[expose] def sl2ActSurfaceSection (Hhat Phat : ℝ) (g : InhomogeneousSL2C)
    (σ : SurfaceSection 𝒱) : SurfaceSection 𝒱 where
  surface := g • σ.surface
  fields u :=
    let u₀ : Fin σ.surface.n := Fin.cast (inhomSL2C_smul_surface_n g σ.surface) u
    (sl2ActSection Hhat Phat g (σ.piece u₀)).field
  continuousOn_fields u := by
    let u₀ : Fin σ.surface.n := Fin.cast (inhomSL2C_smul_surface_n g σ.surface) u
    have hpiece : (g • σ.surface).pieces u =
        (sl2ActSection Hhat Phat g (σ.piece u₀)).surface := by
      rw [sl2ActSection_surface, SurfaceSection.piece_surface,
        ← inhomSL2C_smul_surface_pieces g σ.surface u₀]
      rfl
    rw [hpiece]
    exact (sl2ActSection Hhat Phat g (σ.piece u₀)).continuousOn_field
  bounded_fields u := by
    let u₀ : Fin σ.surface.n := Fin.cast (inhomSL2C_smul_surface_n g σ.surface) u
    have hpiece : (g • σ.surface).pieces u =
        (sl2ActSection Hhat Phat g (σ.piece u₀)).surface := by
      rw [sl2ActSection_surface, SurfaceSection.piece_surface,
        ← inhomSL2C_smul_surface_pieces g σ.surface u₀]
      rfl
    rw [hpiece]
    exact (sl2ActSection Hhat Phat g (σ.piece u₀)).bounded_field

@[simp]
theorem sl2ActSurfaceSection_surface (Hhat Phat : ℝ) (g : InhomogeneousSL2C)
    (σ : SurfaceSection 𝒱) :
    (sl2ActSurfaceSection Hhat Phat g σ).surface = g • σ.surface := by rfl

theorem sl2ActSurfaceSection_piece (Hhat Phat : ℝ) (g : InhomogeneousSL2C)
    (σ : SurfaceSection 𝒱) (u : Fin σ.surface.n) :
    (sl2ActSurfaceSection Hhat Phat g σ).piece
        (Fin.cast (inhomSL2C_smul_surface_n g σ.surface).symm u) =
      sl2ActSection Hhat Phat g (σ.piece u) := by
  refine SurfacePieceSection.ext ?_ ?_ ?_
  · rw [SurfaceSection.piece_frame, sl2ActSection_frame, SurfaceSection.piece_frame]
    exact inhomSL2C_smul_surface_frames g σ.surface u
  · rw [SurfaceSection.piece_surface, sl2ActSection_surface, SurfaceSection.piece_surface]
    exact inhomSL2C_smul_surface_pieces g σ.surface u
  · rw [SurfaceSection.piece_field]
    dsimp only [sl2ActSurfaceSection]
    congr 2

@[simp]
theorem sl2ActSurfaceSection_fields (Hhat Phat : ℝ) (g : InhomogeneousSL2C)
    (σ : SurfaceSection 𝒱) (u : Fin σ.surface.n) (y : Spacetime) :
    (sl2ActSurfaceSection Hhat Phat g σ).fields
        (Fin.cast (inhomSL2C_smul_surface_n g σ.surface).symm u) y =
      phaseFactor Hhat Phat g (σ.surface.frames u) • σ.fields u (g⁻¹ • y) := by
  rw [← SurfaceSection.piece_field, sl2ActSurfaceSection_piece, sl2ActSection_field,
    SurfaceSection.piece_frame, SurfaceSection.piece_field]

@[simp]
theorem poincareActSurfaceSection_one (Hhat Phat : ℝ) (σ : SurfaceSection 𝒱) :
    poincareActSurfaceSection Hhat Phat 1 σ = σ := by
  refine SurfaceSection.ext (one_smul PoincareGroup σ.surface) fun u ↦ ?_
  dsimp only [poincareActSurfaceSection]
  funext y
  rw [poincareActSection_field, SurfaceSection.piece_field, poincarePhaseFactor_one,
    inv_one, poincareAct_one, one_smul]

@[simp]
theorem sl2ActSurfaceSection_one (Hhat Phat : ℝ) (σ : SurfaceSection 𝒱) :
    sl2ActSurfaceSection Hhat Phat 1 σ = σ := by
  refine SurfaceSection.ext (one_smul InhomogeneousSL2C σ.surface) fun u ↦ ?_
  dsimp only [sl2ActSurfaceSection]
  funext y
  have hy : (1 : InhomogeneousSL2C)⁻¹ • y = y := by rw [inv_one, one_smul]
  rw [sl2ActSection_field, SurfaceSection.piece_field, phaseFactor_one, one_smul, hy]

theorem poincareActSurfaceSection_mul (Hhat Phat : ℝ) (g h : PoincareGroup)
    (σ : SurfaceSection 𝒱) :
    poincareActSurfaceSection Hhat Phat (g * h) σ =
      poincareActSurfaceSection Hhat Phat g (poincareActSurfaceSection Hhat Phat h σ) := by
  refine SurfaceSection.ext (mul_smul g h σ.surface) fun u ↦ ?_
  dsimp only [poincareActSurfaceSection]
  funext y
  rw [poincareActSection_field, poincareActSection_field, SurfaceSection.piece_field,
    SurfaceSection.piece_field, SurfaceSection.piece_frame, SurfaceSection.piece_frame]
  dsimp only
  rw [poincareActSection_field, SurfaceSection.piece_field, SurfaceSection.piece_frame]
  have hcast1 : Fin.cast (poincare_smul_surface_n h σ.surface)
        (Fin.cast (poincare_smul_surface_n g (h • σ.surface))
          (Fin.cast (congrArg SpacelikeSurface.n (mul_smul g h σ.surface)) u)) =
      Fin.cast (poincare_smul_surface_n (g * h) σ.surface) u :=
    Fin.ext rfl
  have hcast2 : Fin.cast (poincare_smul_surface_n g (h • σ.surface))
        (Fin.cast (congrArg SpacelikeSurface.n (mul_smul g h σ.surface)) u) =
      Fin.cast (poincare_smul_surface_n h σ.surface).symm
        (Fin.cast (poincare_smul_surface_n (g * h) σ.surface) u) :=
    Fin.ext rfl
  rw [hcast2, poincare_smul_surface_frames, poincarePhaseFactor_mul, mul_smul,
    ← poincareAct_mul, mul_inv_rev, hcast1]

theorem sl2ActSurfaceSection_mul (Hhat Phat : ℝ) (g h : InhomogeneousSL2C)
    (σ : SurfaceSection 𝒱) :
    sl2ActSurfaceSection Hhat Phat (g * h) σ =
      sl2ActSurfaceSection Hhat Phat g (sl2ActSurfaceSection Hhat Phat h σ) := by
  refine SurfaceSection.ext (mul_smul g h σ.surface) fun u ↦ ?_
  dsimp only [sl2ActSurfaceSection]
  funext y
  rw [sl2ActSection_field, sl2ActSection_field, SurfaceSection.piece_field,
    SurfaceSection.piece_field, SurfaceSection.piece_frame, SurfaceSection.piece_frame]
  dsimp only
  rw [sl2ActSection_field, SurfaceSection.piece_field, SurfaceSection.piece_frame]
  have hcast1 : Fin.cast (inhomSL2C_smul_surface_n h σ.surface)
        (Fin.cast (inhomSL2C_smul_surface_n g (h • σ.surface))
          (Fin.cast (congrArg SpacelikeSurface.n (mul_smul g h σ.surface)) u)) =
      Fin.cast (inhomSL2C_smul_surface_n (g * h) σ.surface) u :=
    Fin.ext rfl
  have hcast2 : Fin.cast (inhomSL2C_smul_surface_n g (h • σ.surface))
        (Fin.cast (congrArg SpacelikeSurface.n (mul_smul g h σ.surface)) u) =
      Fin.cast (inhomSL2C_smul_surface_n h σ.surface).symm
        (Fin.cast (inhomSL2C_smul_surface_n (g * h) σ.surface) u) :=
    Fin.ext rfl
  have hy : (g * h)⁻¹ • y = h⁻¹ • g⁻¹ • y := by rw [mul_inv_rev, mul_smul]
  rw [hcast2, inhomSL2C_smul_surface_frames, phaseFactor_mul, mul_smul, hy, hcast1]

/-! ### Action on `SurfaceAmbientSpace 𝒱` and `SurfaceVectorSpace 𝒱` -/

/-- Action of `PoincareGroup` on the ambient space `SurfaceAmbientSpace 𝒱`. -/
def poincareActAmbient (Hhat Phat : ℝ) (g : PoincareGroup) (u : SurfaceAmbientSpace 𝒱) :
    SurfaceAmbientSpace 𝒱 where
  toFun k' :=
    let k := (poincareKeyEquiv g).symm k'
    fun y ↦ poincarePhaseFactor Hhat Phat g k.1 • u k (poincareAct g⁻¹ y)
  support := u.support.map (poincareKeyEquiv g).toEmbedding
  mem_support_toFun k' := by
    classical
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finsupp.mem_support_iff, ne_eq]
    constructor
    · rintro ⟨k, hk, rfl⟩ hzero
      apply hk
      funext x
      have h0 := congrFun hzero (poincareAct g x)
      change poincarePhaseFactor Hhat Phat g
          ((poincareKeyEquiv g).symm (poincareKeyEquiv g k)).1 •
        u ((poincareKeyEquiv g).symm (poincareKeyEquiv g k))
          (poincareAct g⁻¹ (poincareAct g x)) = 0 at h0
      rw [Equiv.symm_apply_apply, ← poincareAct_mul, inv_mul_cancel, poincareAct_one] at h0
      have hc : poincarePhaseFactor Hhat Phat g k.1 ≠ 0 := poincarePhaseFactor_ne_zero _ _ _ _
      exact (smul_eq_zero.mp h0).resolve_left hc
    · intro hne
      refine ⟨(poincareKeyEquiv g).symm k', ?_, Equiv.apply_symm_apply _ _⟩
      intro hk0
      apply hne
      funext y
      change poincarePhaseFactor Hhat Phat g ((poincareKeyEquiv g).symm k').1 •
          u ((poincareKeyEquiv g).symm k') (poincareAct g⁻¹ y) = 0
      simp only [hk0, Pi.zero_apply, smul_zero]

@[simp]
theorem poincareActAmbient_apply (Hhat Phat : ℝ) (g : PoincareGroup)
    (u : SurfaceAmbientSpace 𝒱) (k' : SpacelikeFrame × (ℝ × ℝ)) (y : Spacetime) :
    poincareActAmbient Hhat Phat g u k' y =
      poincarePhaseFactor Hhat Phat g ((poincareKeyEquiv g).symm k').1 •
        u ((poincareKeyEquiv g).symm k') (poincareAct g⁻¹ y) := by rfl

theorem poincareActAmbient_support (Hhat Phat : ℝ) (g : PoincareGroup)
    (u : SurfaceAmbientSpace 𝒱) :
    (poincareActAmbient Hhat Phat g u).support =
      u.support.map (poincareKeyEquiv g).toEmbedding := by rfl

theorem poincareActAmbient_elemAmbient (Hhat Phat : ℝ) (g : PoincareGroup)
    (s : SurfacePieceSection 𝒱) :
    poincareActAmbient Hhat Phat g (elemAmbient s) =
      elemAmbient (poincareActSection Hhat Phat g s) := by
  classical
  apply Finsupp.ext
  intro k'
  funext y
  rw [poincareActAmbient_apply, elemAmbient_def, elemAmbient_def, Finsupp.single_apply,
    Finsupp.single_apply]
  have hkey : poincareKeyEquiv g (s.frame, s.sliceCoord) =
      ((poincareActSection Hhat Phat g s).frame,
        (poincareActSection Hhat Phat g s).sliceCoord) := by
    ext : 1
    · rfl
    · exact (poincareActSection_sliceCoord Hhat Phat g s).symm
  have hiff : (s.frame, s.sliceCoord) = (poincareKeyEquiv g).symm k' ↔
      ((poincareActSection Hhat Phat g s).frame,
        (poincareActSection Hhat Phat g s).sliceCoord) = k' := by
    rw [← hkey]
    exact ⟨fun h ↦ by rw [h, Equiv.apply_symm_apply],
      fun h ↦ by rw [← h, Equiv.symm_apply_apply]⟩
  split_ifs with h1 h2 h2
  · have hframe : ((poincareKeyEquiv g).symm k').1 = s.frame := by rw [← h1]
    rw [hframe, ← poincareActSection_extField]
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · simp only [Pi.zero_apply, smul_zero]

@[simp]
theorem poincareActAmbient_zero (Hhat Phat : ℝ) (g : PoincareGroup) :
    poincareActAmbient Hhat Phat g (0 : SurfaceAmbientSpace 𝒱) = 0 := by
  apply Finsupp.ext
  intro k'
  funext y
  rw [poincareActAmbient_apply, Finsupp.zero_apply, Pi.zero_apply, smul_zero]
  rfl

@[simp]
theorem poincareActAmbient_add (Hhat Phat : ℝ) (g : PoincareGroup)
    (u v : SurfaceAmbientSpace 𝒱) :
    poincareActAmbient Hhat Phat g (u + v) =
      poincareActAmbient Hhat Phat g u + poincareActAmbient Hhat Phat g v := by
  apply Finsupp.ext
  intro k'
  funext y
  rw [poincareActAmbient_apply, Finsupp.add_apply, Finsupp.add_apply, Pi.add_apply, Pi.add_apply,
    poincareActAmbient_apply, poincareActAmbient_apply, smul_add]

@[simp]
theorem poincareActAmbient_smul (Hhat Phat : ℝ) (g : PoincareGroup) (c : ℂ)
    (u : SurfaceAmbientSpace 𝒱) :
    poincareActAmbient Hhat Phat g (c • u) = c • poincareActAmbient Hhat Phat g u := by
  apply Finsupp.ext
  intro k'
  funext y
  rw [poincareActAmbient_apply, Finsupp.smul_apply, Finsupp.smul_apply, Pi.smul_apply,
    Pi.smul_apply, poincareActAmbient_apply, smul_comm]

@[simp]
theorem poincareActAmbient_one (Hhat Phat : ℝ) (u : SurfaceAmbientSpace 𝒱) :
    poincareActAmbient Hhat Phat 1 u = u := by
  apply Finsupp.ext
  intro k'
  funext y
  rw [poincareActAmbient_apply, poincareKeyEquiv_symm, inv_one, poincareKeyEquiv_apply,
    poincareKeyAct_one, poincarePhaseFactor_one, poincareAct_one, one_smul]

theorem poincareActAmbient_mul (Hhat Phat : ℝ) (g h : PoincareGroup)
    (u : SurfaceAmbientSpace 𝒱) :
    poincareActAmbient Hhat Phat (g * h) u =
      poincareActAmbient Hhat Phat g (poincareActAmbient Hhat Phat h u) := by
  apply Finsupp.ext
  intro k'
  funext y
  have hsymm : (poincareKeyEquiv (g * h)).symm k' =
      (poincareKeyEquiv h).symm ((poincareKeyEquiv g).symm k') := by
    apply (poincareKeyEquiv (g * h)).injective
    rw [Equiv.apply_symm_apply, poincareKeyEquiv_apply, poincareKeyAct_mul,
      ← poincareKeyEquiv_apply h, ← poincareKeyEquiv_apply g,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hframe : ((poincareKeyEquiv g).symm k').1 =
      h.right • ((poincareKeyEquiv h).symm ((poincareKeyEquiv g).symm k')).1 := by
    conv_lhs => rw [← (poincareKeyEquiv h).apply_symm_apply ((poincareKeyEquiv g).symm k')]
    rfl
  rw [poincareActAmbient_apply, poincareActAmbient_apply, poincareActAmbient_apply, hsymm,
    hframe, poincarePhaseFactor_mul, mul_smul, ← poincareAct_mul, mul_inv_rev]

theorem poincareActAmbient_mem_surfaceSubmodule (Hhat Phat : ℝ) (g : PoincareGroup)
    {u : SurfaceAmbientSpace 𝒱} (hu : u ∈ surfaceSubmodule 𝒱) :
    poincareActAmbient Hhat Phat g u ∈ surfaceSubmodule 𝒱 := by
  rw [surfaceSubmodule_def] at hu ⊢
  refine Submodule.span_induction (p := fun a _ ↦
    poincareActAmbient Hhat Phat g a ∈ Submodule.span ℂ (Set.range (elemAmbient (𝒱 := 𝒱))))
    ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨s, rfl⟩
    rw [poincareActAmbient_elemAmbient]
    exact Submodule.subset_span ⟨poincareActSection Hhat Phat g s, rfl⟩
  · rw [poincareActAmbient_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [poincareActAmbient_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [poincareActAmbient_smul]
    exact Submodule.smul_mem _ c hx

/-- Linear isometric action of `PoincareGroup` on the pre-Hilbert space `SurfaceVectorSpace 𝒱`. -/
def poincareActVec (Hhat Phat : ℝ) (g : PoincareGroup) (u : SurfaceVectorSpace 𝒱) :
    SurfaceVectorSpace 𝒱 where
  toAmbient := poincareActAmbient Hhat Phat g u.toAmbient
  mem_span := poincareActAmbient_mem_surfaceSubmodule Hhat Phat g u.mem_span

@[simp]
theorem toAmbient_poincareActVec (Hhat Phat : ℝ) (g : PoincareGroup)
    (u : SurfaceVectorSpace 𝒱) :
    (poincareActVec Hhat Phat g u).toAmbient =
      poincareActAmbient Hhat Phat g u.toAmbient := by rfl

@[simp]
theorem poincareActVec_elemVector (Hhat Phat : ℝ) (g : PoincareGroup)
    (s : SurfacePieceSection 𝒱) :
    poincareActVec Hhat Phat g (elemVector s) =
      elemVector (poincareActSection Hhat Phat g s) := by
  apply SurfaceVectorSpace.ext
  rw [toAmbient_poincareActVec, toAmbient_elemVector s,
    toAmbient_elemVector (poincareActSection Hhat Phat g s),
    poincareActAmbient_elemAmbient Hhat Phat g s]

@[simp]
theorem poincareActVec_zero (Hhat Phat : ℝ) (g : PoincareGroup) :
    poincareActVec Hhat Phat g (0 : SurfaceVectorSpace 𝒱) = 0 := by
  have h0 : (0 : SurfaceVectorSpace 𝒱).toAmbient = 0 := toAmbient_zero
  apply SurfaceVectorSpace.ext
  rw [toAmbient_poincareActVec, h0, poincareActAmbient_zero Hhat Phat g]

@[simp]
theorem poincareActVec_add (Hhat Phat : ℝ) (g : PoincareGroup)
    (u v : SurfaceVectorSpace 𝒱) :
    poincareActVec Hhat Phat g (u + v) =
      poincareActVec Hhat Phat g u + poincareActVec Hhat Phat g v := by
  apply SurfaceVectorSpace.ext
  exact poincareActAmbient_add Hhat Phat g u.toAmbient v.toAmbient

@[simp]
theorem poincareActVec_smul (Hhat Phat : ℝ) (g : PoincareGroup) (c : ℂ)
    (u : SurfaceVectorSpace 𝒱) :
    poincareActVec Hhat Phat g (c • u) = c • poincareActVec Hhat Phat g u := by
  apply SurfaceVectorSpace.ext
  exact poincareActAmbient_smul Hhat Phat g c u.toAmbient

@[simp]
theorem poincareActVec_one (Hhat Phat : ℝ) (u : SurfaceVectorSpace 𝒱) :
    poincareActVec Hhat Phat 1 u = u := by
  apply SurfaceVectorSpace.ext
  exact poincareActAmbient_one Hhat Phat u.toAmbient

theorem poincareActVec_mul (Hhat Phat : ℝ) (g h : PoincareGroup)
    (u : SurfaceVectorSpace 𝒱) :
    poincareActVec Hhat Phat (g * h) u =
      poincareActVec Hhat Phat g (poincareActVec Hhat Phat h u) := by
  apply SurfaceVectorSpace.ext
  exact poincareActAmbient_mul Hhat Phat g h u.toAmbient

theorem poincareActVec_sum {ι : Type*} (Hhat Phat : ℝ) (g : PoincareGroup)
    (s : Finset ι) (u : ι → SurfaceVectorSpace 𝒱) :
    poincareActVec Hhat Phat g (∑ i ∈ s, u i) =
      ∑ i ∈ s, poincareActVec Hhat Phat g (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

/-- Equivariance connecting the pre-Hilbert action `poincareActVec` to
`poincareActSurfaceSection` on multi-piece sections. -/
theorem poincareActVec_toVector (Hhat Phat : ℝ) (g : PoincareGroup)
    (σ : SurfaceSection 𝒱) :
    poincareActVec Hhat Phat g σ.toVector =
      (poincareActSurfaceSection Hhat Phat g σ).toVector := by
  rw [SurfaceSection.toVector_def, SurfaceSection.toVector_def, poincareActVec_sum]
  refine Fintype.sum_equiv (finCongr (poincare_smul_surface_n g σ.surface).symm) _ _ fun u ↦ ?_
  rw [poincareActVec_elemVector]
  exact congrArg elemVector (poincareActSurfaceSection_piece Hhat Phat g σ u).symm

/-- Equivariance connecting `poincareActVec` along `inhomSL2CToPoincare` to
`sl2ActSurfaceSection` on multi-piece sections. -/
theorem sl2ActVec_toVector (Hhat Phat : ℝ) (g : InhomogeneousSL2C)
    (σ : SurfaceSection 𝒱) :
    poincareActVec Hhat Phat (inhomSL2CToPoincare g) σ.toVector =
      (sl2ActSurfaceSection Hhat Phat g σ).toVector := by
  rw [SurfaceSection.toVector_def, SurfaceSection.toVector_def, poincareActVec_sum]
  refine Fintype.sum_equiv (finCongr (inhomSL2C_smul_surface_n g σ.surface).symm) _ _ fun u ↦ ?_
  rw [poincareActVec_elemVector]
  congr 1
  exact (sl2ActSurfaceSection_piece Hhat Phat g σ u).symm

/-- Inner-product preservation on `SurfaceVectorSpace 𝒱` (Theorem `t.b.2`). -/
theorem inner_poincareActVec_poincareActVec (Hhat Phat : ℝ) (g : PoincareGroup)
    (u v : SurfaceVectorSpace 𝒱) :
    ⟪poincareActVec Hhat Phat g u, poincareActVec Hhat Phat g v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [inner_def, inner_def, toAmbient_poincareActVec, poincareActAmbient_support, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [Equiv.coe_toEmbedding]
  have hmeas : planeMeasure (poincareKeyEquiv g k).1 (poincareKeyEquiv g k).2 =
      Measure.map (poincareActHomeomorph g) (planeMeasure k.1 k.2) := by
    have himg : (poincareActHomeomorph g : Spacetime → Spacetime) =
        fun x ↦ (g.right : Spacetime → Spacetime) x + Multiplicative.toAdd g.left := by
      funext x; rw [poincareActHomeomorph_apply, poincareAct_def]
    rw [himg, planeMeasure_map_lorentz_add]
    rfl
  rw [hmeas, (poincareActHomeomorph g).measurableEmbedding.integral_map]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [toAmbient_poincareActVec, poincareActAmbient_apply, poincareActAmbient_apply,
    poincareActHomeomorph_apply, Equiv.symm_apply_apply,
    ← poincareAct_mul, inv_mul_cancel, poincareAct_one, inner_smul_left, inner_smul_right,
    ← mul_assoc, conj_mul_poincarePhaseFactor, one_mul]

@[simp]
theorem norm_poincareActVec (Hhat Phat : ℝ) (g : PoincareGroup) (u : SurfaceVectorSpace 𝒱) :
    ‖poincareActVec Hhat Phat g u‖ = ‖u‖ := by
  have hsq : ‖poincareActVec Hhat Phat g u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← @inner_self_eq_norm_sq ℂ, ← @inner_self_eq_norm_sq ℂ,
      inner_poincareActVec_poincareActVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end SurfaceAction

end Papers.arxiv_2303_00156
