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

public import Papers.arxiv_2303_00156.SpacelikePlanes

import Mathlib.Tactic.FinCases

/-!
# Space-Like Frames, Affine Slices, and Bounded Space-Like Surfaces

Formalizes Lorentz frames $\{\hat{f}_0, \hat{f}_1\}$ attached to planar space-like surfaces
(Definition `d.a.1`), their orthogonal space-like direction planes, transverse frame coordinates
and affine slices, bounded rectangular space-like pieces (Definition `d.sur.1`), and the Poincaré
and inhomogeneous $\mathrm{SL}(2, \mathbb{C})$ group actions on `SpacelikeSurface` from Section 3
of Adrian P. C. Lim, *An unitary representation of inhomogeneous $\mathrm{SL}(2, \mathbb{C})$
using surfaces in $\mathbb{R}^4$* (`arXiv:2303.00156v4`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_00156

/-! ### Space-Like Frames and Frame Planes (Definition `d.a.1`) -/

/-- A Lorentz frame $\{\hat{f}_0, \hat{f}_1\}$ attached to a planar space-like surface as in
Definition `d.a.1`: images of $\{e_0, e_1\}$ under a Lorentz transformation $\Lambda \in L$. -/
@[ext]
structure SpacelikeFrame where
  /-- Time-like frame vector $\hat{f}_0 = \Lambda e_0$. -/
  f₀ : Spacetime
  /-- Space-like frame vector $\hat{f}_1 = \Lambda e_1$. -/
  f₁ : Spacetime
  /-- Witness Lorentz transformation mapping $(e_0, e_1)$ to $(\hat{f}_0, \hat{f}_1)$. -/
  exists_lorentz : ∃ Λ : LorentzGroup4,
    (Λ : Spacetime → Spacetime) e₀ = f₀ ∧ (Λ : Spacetime → Spacetime) e₁ = f₁

/-- Standard frame $\{e_0, e_1\}$ for surfaces in the $x^2$-$x^3$ plane. -/
noncomputable def stdFrame : SpacelikeFrame where
  f₀ := e₀
  f₁ := e₁
  exists_lorentz := ⟨1, lorentzGroup4_one_apply e₀, lorentzGroup4_one_apply e₁⟩

@[simp] theorem stdFrame_f₀ : stdFrame.f₀ = e₀ := by rfl
@[simp] theorem stdFrame_f₁ : stdFrame.f₁ = e₁ := by rfl

/-- Action of `LorentzGroup4` on `SpacelikeFrame` given by $\Lambda \cdot \{\hat{f}_0, \hat{f}_1\}
= \{\Lambda \hat{f}_0, \Lambda \hat{f}_1\}$. -/
noncomputable instance instMulActionLorentzGroup4SpacelikeFrame :
    MulAction LorentzGroup4 SpacelikeFrame where
  smul Λ F :=
    { f₀ := (Λ : Spacetime → Spacetime) F.f₀
      f₁ := (Λ : Spacetime → Spacetime) F.f₁
      exists_lorentz := by
        obtain ⟨Γ, h₀, h₁⟩ := F.exists_lorentz
        refine ⟨Λ * Γ, ?_, ?_⟩
        · rw [lorentzGroup4_mul_apply, h₀]
        · rw [lorentzGroup4_mul_apply, h₁] }
  one_smul F := by
    ext : 1
    · exact lorentzGroup4_one_apply F.f₀
    · exact lorentzGroup4_one_apply F.f₁
  mul_smul Λ₁ Λ₂ F := by
    ext : 1
    · exact lorentzGroup4_mul_apply Λ₁ Λ₂ F.f₀
    · exact lorentzGroup4_mul_apply Λ₁ Λ₂ F.f₁

@[simp] theorem lorentz_smul_frame_f₀ (Λ : LorentzGroup4) (F : SpacelikeFrame) :
    (Λ • F).f₀ = (Λ : Spacetime → Spacetime) F.f₀ := by rfl

@[simp] theorem lorentz_smul_frame_f₁ (Λ : LorentzGroup4) (F : SpacelikeFrame) :
    (Λ • F).f₁ = (Λ : Spacetime → Spacetime) F.f₁ := by rfl

/-- Action of $\mathrm{SL}(2, \mathbb{C})$ on `SpacelikeFrame` via the spinor covering
homomorphism `spinorToLorentz`. -/
noncomputable instance instMulActionSL2CSpacelikeFrame :
    MulAction (Matrix.SpecialLinearGroup (Fin 2) ℂ) SpacelikeFrame where
  smul M F := ((spinorToLorentz M : RestrictedLorentzGroup4) : LorentzGroup4) • F
  one_smul F := by
    change ((spinorToLorentz 1 : RestrictedLorentzGroup4) : LorentzGroup4) • F = F
    rw [map_one, Subgroup.coe_one, one_smul]
  mul_smul M N F := by
    change ((spinorToLorentz (M * N) : RestrictedLorentzGroup4) : LorentzGroup4) • F =
      ((spinorToLorentz M : RestrictedLorentzGroup4) : LorentzGroup4) •
        (((spinorToLorentz N : RestrictedLorentzGroup4) : LorentzGroup4) • F)
    rw [map_mul, Subgroup.coe_mul, mul_smul]

@[simp] theorem sl2_smul_frame_f₀ (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (F : SpacelikeFrame) :
    (M • F).f₀ = ((spinorToLorentz M : LorentzGroup4) : Spacetime → Spacetime) F.f₀ := by rfl

@[simp] theorem sl2_smul_frame_f₁ (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (F : SpacelikeFrame) :
    (M • F).f₁ = ((spinorToLorentz M : LorentzGroup4) : Spacetime → Spacetime) F.f₁ := by rfl

theorem minkowskiInner_f₀_self (F : SpacelikeFrame) : minkowskiInner F.f₀ F.f₀ = -1 := by
  obtain ⟨Λ, h₀, _⟩ := F.exists_lorentz
  rw [← h₀, lorentzGroup4_map_minkowskiInner, minkowskiInner_e₀_self]

theorem minkowskiInner_f₁_self (F : SpacelikeFrame) : minkowskiInner F.f₁ F.f₁ = 1 := by
  obtain ⟨Λ, _, h₁⟩ := F.exists_lorentz
  rw [← h₁, lorentzGroup4_map_minkowskiInner, minkowskiInner_e₁_self]

theorem minkowskiInner_f₀_f₁ (F : SpacelikeFrame) : minkowskiInner F.f₀ F.f₁ = 0 := by
  obtain ⟨Λ, h₀, h₁⟩ := F.exists_lorentz
  rw [← h₀, ← h₁, lorentzGroup4_map_minkowskiInner, e₀_def, e₁_def, minkowskiInner_stdBasis]
  simp

theorem isTimelikeVec_f₀ (F : SpacelikeFrame) : IsTimelikeVec F.f₀ := by
  rw [isTimelikeVec_iff, minkowskiInner_f₀_self]; norm_num

theorem isSpacelikeVec_f₁ (F : SpacelikeFrame) : IsSpacelikeVec F.f₁ := by
  rw [isSpacelikeVec_iff, minkowskiInner_f₁_self]; norm_num

/-- Equality of unordered frame pairs $\{\hat{f}_0, \hat{f}_1\} = \{\hat{g}_0, \hat{g}_1\}$ forces
componentwise frame equality because $\hat{f}_0$ is unit time-like and $\hat{f}_1$ is unit
space-like. -/
theorem frame_pair_eq_iff (F G : SpacelikeFrame) :
    ({F.f₀, F.f₁} : Set Spacetime) = {G.f₀, G.f₁} ↔ F = G := by
  constructor
  · intro h
    have h0 : F.f₀ ∈ ({G.f₀, G.f₁} : Set Spacetime) := h ▸ Set.mem_insert _ _
    have h1 : F.f₁ ∈ ({G.f₀, G.f₁} : Set Spacetime) := h ▸ Set.mem_insert_of_mem _ rfl
    have hf₀ : F.f₀ = G.f₀ := by
      rcases h0 with heq | heq
      · exact heq
      · exfalso
        have hmink := minkowskiInner_f₀_self F
        rw [heq, minkowskiInner_f₁_self] at hmink
        norm_num at hmink
    have hf₁ : F.f₁ = G.f₁ := by
      rcases h1 with heq | heq
      · exfalso
        have hmink := minkowskiInner_f₁_self F
        rw [heq, minkowskiInner_f₀_self] at hmink
        norm_num at hmink
      · exact heq
    exact SpacelikeFrame.ext hf₀ hf₁
  · rintro rfl; rfl

/-- The two-dimensional space-like direction plane $\{ v \in \mathbb{R}^4 \mid \hat{f}_0 \cdot v = 0
\land \hat{f}_1 \cdot v = 0 \}$ orthogonal to a frame $F$. -/
def framePlane (F : SpacelikeFrame) : Submodule ℝ Spacetime where
  carrier := { v | minkowskiInner F.f₀ v = 0 ∧ minkowskiInner F.f₁ v = 0 }
  add_mem' {u v} hu hv :=
    ⟨by rw [minkowskiInner_add_right, hu.1, hv.1, add_zero],
     by rw [minkowskiInner_add_right, hu.2, hv.2, add_zero]⟩
  zero_mem' := ⟨minkowskiInner_zero_right _, minkowskiInner_zero_right _⟩
  smul_mem' c {v} hv :=
    ⟨by rw [minkowskiInner_smul_right, hv.1, mul_zero],
     by rw [minkowskiInner_smul_right, hv.2, mul_zero]⟩

@[simp] theorem mem_framePlane_iff (F : SpacelikeFrame) (v : Spacetime) :
    v ∈ framePlane F ↔ minkowskiInner F.f₀ v = 0 ∧ minkowskiInner F.f₁ v = 0 := by rfl

/-- Applying $\Lambda^{-1}$ to $\Lambda u = v$ recovers $u$. -/
theorem lorentz_inv_apply_eq {Λ : LorentzGroup4} {u v : Spacetime}
    (h : (Λ : Spacetime → Spacetime) u = v) :
    ((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime) v = u := by
  rw [← h, ← lorentzGroup4_mul_apply, inv_mul_cancel, lorentzGroup4_one_apply]

private theorem mem_framePlane_iff_lorentz {Λ : LorentzGroup4} {F : SpacelikeFrame}
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁) (v : Spacetime) :
    v ∈ framePlane F ↔
      ((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime) v 0 = 0 ∧
        ((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime) v 1 = 0 := by
  rw [mem_framePlane_iff]
  have he0 : minkowskiInner F.f₀ v =
      -((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime) v 0 := by
    rw [← lorentzGroup4_map_minkowskiInner Λ⁻¹ F.f₀ v, lorentz_inv_apply_eq h₀, minkowskiInner_def]
    simp
  have he1 : minkowskiInner F.f₁ v =
      ((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime) v 1 := by
    rw [← lorentzGroup4_map_minkowskiInner Λ⁻¹ F.f₁ v, lorentz_inv_apply_eq h₁, minkowskiInner_def]
    simp
  rw [he0, he1, neg_eq_zero]

theorem minkowskiInner_pos_on_framePlane (F : SpacelikeFrame) {v : Spacetime}
    (hv : v ∈ framePlane F) (hv0 : v ≠ 0) : 0 < minkowskiInner v v := by
  obtain ⟨Λ, h₀, h₁⟩ := F.exists_lorentz
  set w := ((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime) v
  have hw_coord : w 0 = 0 ∧ w 1 = 0 := (mem_framePlane_iff_lorentz h₀ h₁ v).mp hv
  have hw_ne : w ≠ 0 := by
    intro h
    apply hv0
    have h' := congrArg (Λ : Spacetime → Spacetime) h
    rw [← lorentzGroup4_mul_apply, mul_inv_cancel, lorentzGroup4_one_apply] at h'
    change v = (Λ : Spacetime ≃L[ℝ] Spacetime) 0 at h'
    rw [ContinuousLinearEquiv.map_zero] at h'
    exact h'
  have hnorm : 0 < w 2 ^ 2 + w 3 ^ 2 := by
    have hsq := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw_ne)
    rw [normSq_spacetime, normSq_spatialPart, hw_coord.1, hw_coord.2] at hsq
    linarith
  rw [← lorentzGroup4_map_minkowskiInner Λ⁻¹ v v]
  change 0 < minkowskiInner w w
  rw [minkowskiInner_self_eq, normSq_spatialPart, hw_coord.1, hw_coord.2]
  linarith

theorem isSpacelikePlane_framePlane (F : SpacelikeFrame) : IsSpacelikePlane (framePlane F) := by
  rw [isSpacelikePlane_iff]
  obtain ⟨Λ, h₀, h₁⟩ := F.exists_lorentz
  have he₂_mem : (Λ : Spacetime → Spacetime) e₂ ∈ framePlane F := by
    rw [mem_framePlane_iff, ← h₀, ← h₁, lorentzGroup4_map_minkowskiInner,
      lorentzGroup4_map_minkowskiInner, e₀_def, e₁_def, e₂_def, minkowskiInner_stdBasis,
      minkowskiInner_stdBasis]
    simp
  have he₂_ne : (Λ : Spacetime → Spacetime) e₂ ≠ 0 := by
    intro h
    have h2 : e₂ = 0 := (Λ : Spacetime ≃L[ℝ] Spacetime).injective (by simpa using h)
    have := congrArg (fun x : Spacetime ↦ x 2) h2
    simp at this
  exact ⟨⟨_, he₂_mem, he₂_ne⟩,
    fun v hv hv0 ↦ (isSpacelikeVec_iff v).mpr (minkowskiInner_pos_on_framePlane F hv hv0)⟩

theorem finrank_framePlane (F : SpacelikeFrame) : Module.finrank ℝ (framePlane F) = 2 := by
  obtain ⟨Λ, h₀, h₁⟩ := F.exists_lorentz
  let L : Spacetime ≃L[ℝ] Spacetime := (Λ : Spacetime ≃L[ℝ] Spacetime)
  let φ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] framePlane F :=
    { toFun := fun u ↦ ⟨L (u 0 • e₂ + u 1 • e₃), by
        rw [mem_framePlane_iff_lorentz h₀ h₁]
        have hinv : ((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime) (L (u 0 • e₂ + u 1 • e₃)) =
            u 0 • e₂ + u 1 • e₃ := by
          change ((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime)
            ((Λ : Spacetime → Spacetime) (u 0 • e₂ + u 1 • e₃)) = _
          rw [← lorentzGroup4_mul_apply, inv_mul_cancel, lorentzGroup4_one_apply]
        rw [hinv]
        simp⟩
      invFun := fun v ↦ WithLp.toLp 2 ![L.symm v.1 2, L.symm v.1 3]
      map_add' := fun u v ↦ by
        apply Subtype.ext; dsimp
        simp only [add_smul, map_add]
        module
      map_smul' := fun c u ↦ by
        apply Subtype.ext; dsimp
        simp only [mul_smul, map_add, map_smul]
        module
      left_inv := fun u ↦ by
        ext i; dsimp
        rw [L.symm_apply_apply]
        fin_cases i <;> simp
      right_inv := fun ⟨v, hv⟩ ↦ by
        apply Subtype.ext; dsimp
        set w := L.symm v
        have hw : w 0 = 0 ∧ w 1 = 0 := by
          have hw' := (mem_framePlane_iff_lorentz h₀ h₁ v).mp hv
          have hsym : ((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime) v = L.symm v := rfl
          rwa [hsym] at hw'
        have hw_eq : w 2 • e₂ + w 3 • e₃ = w := by
          ext i; fin_cases i
          · simp [hw.1]
          · simp [hw.2]
          · simp
          · simp
        rw [hw_eq]
        exact L.apply_symm_apply v }
  rw [φ.symm.finrank_eq, finrank_euclideanSpace_fin]

theorem framePlane_smul (Λ : LorentzGroup4) (F : SpacelikeFrame) :
    framePlane (Λ • F) = (framePlane F).map (Λ : Spacetime ≃L[ℝ] Spacetime).toLinearMap := by
  ext v
  simp only [mem_framePlane_iff, lorentz_smul_frame_f₀, lorentz_smul_frame_f₁, Submodule.mem_map]
  constructor
  · intro ⟨hv₀, hv₁⟩
    refine ⟨(Λ : Spacetime ≃L[ℝ] Spacetime).symm v, ⟨?_, ?_⟩,
      lorentzGroup4_apply_inv_self Λ v⟩
    · rw [← lorentzGroup4_map_minkowskiInner Λ]
      change minkowskiInner ((Λ : Spacetime → Spacetime) F.f₀)
        ((Λ : Spacetime ≃L[ℝ] Spacetime) ((Λ : Spacetime ≃L[ℝ] Spacetime).symm v)) = 0
      rw [lorentzGroup4_apply_inv_self]; exact hv₀
    · rw [← lorentzGroup4_map_minkowskiInner Λ]
      change minkowskiInner ((Λ : Spacetime → Spacetime) F.f₁)
        ((Λ : Spacetime ≃L[ℝ] Spacetime) ((Λ : Spacetime ≃L[ℝ] Spacetime).symm v)) = 0
      rw [lorentzGroup4_apply_inv_self]; exact hv₁
  · rintro ⟨u, ⟨hu₀, hu₁⟩, rfl⟩
    change minkowskiInner ((Λ : Spacetime → Spacetime) F.f₀) ((Λ : Spacetime → Spacetime) u) = 0 ∧
      minkowskiInner ((Λ : Spacetime → Spacetime) F.f₁) ((Λ : Spacetime → Spacetime) u) = 0
    rw [lorentzGroup4_map_minkowskiInner, lorentzGroup4_map_minkowskiInner]
    exact ⟨hu₀, hu₁⟩

/-! ### Frame Coordinates, Affine Slices, and Space-Like Surfaces (`d.sur.1`) -/

/-- Transverse frame coordinates $(-\hat{f}_0 \cdot x, \hat{f}_1 \cdot x)$ locating the affine
plane slice containing $x$. -/
def frameCoord (F : SpacelikeFrame) (x : Spacetime) : ℝ × ℝ :=
  (-minkowskiInner F.f₀ x, minkowskiInner F.f₁ x)

theorem frameCoord_def (F : SpacelikeFrame) (x : Spacetime) :
    frameCoord F x = (-minkowskiInner F.f₀ x, minkowskiInner F.f₁ x) := by rfl

@[simp] theorem frameCoord_apply (F : SpacelikeFrame) (x : Spacetime) :
    frameCoord F x = (-minkowskiInner F.f₀ x, minkowskiInner F.f₁ x) := by rfl

theorem frameCoord_zero (F : SpacelikeFrame) : frameCoord F 0 = 0 := by
  simp

theorem frameCoord_add (F : SpacelikeFrame) (x y : Spacetime) :
    frameCoord F (x + y) = frameCoord F x + frameCoord F y := by
  ext <;> simp [minkowskiInner_add_right]; ring

theorem frameCoord_sub (F : SpacelikeFrame) (x y : Spacetime) :
    frameCoord F (x - y) = frameCoord F x - frameCoord F y := by
  ext <;> simp [minkowskiInner_sub_right]; ring

theorem frameCoord_smul (F : SpacelikeFrame) (r : ℝ) (x : Spacetime) :
    frameCoord F (r • x) = r • frameCoord F x := by
  ext <;> simp [minkowskiInner_smul_right]

theorem frameCoord_stdFrame (x : Spacetime) : frameCoord stdFrame x = (x 0, x 1) := by
  ext <;> simp [minkowskiInner_def]

theorem frameCoord_lorentz_smul (Λ : LorentzGroup4) (F : SpacelikeFrame) (x : Spacetime) :
    frameCoord (Λ • F) ((Λ : Spacetime → Spacetime) x) = frameCoord F x := by
  change (-minkowskiInner ((Λ : Spacetime → Spacetime) F.f₀) ((Λ : Spacetime → Spacetime) x),
    minkowskiInner ((Λ : Spacetime → Spacetime) F.f₁) ((Λ : Spacetime → Spacetime) x)) =
    (-minkowskiInner F.f₀ x, minkowskiInner F.f₁ x)
  rw [lorentzGroup4_map_minkowskiInner, lorentzGroup4_map_minkowskiInner]

private theorem continuous_minkowskiInner_right (u : Spacetime) :
    Continuous (fun x : Spacetime ↦ minkowskiInner u x) := by
  have h : (fun x : Spacetime ↦ minkowskiInner u x) =
      fun x ↦ -u 0 * x 0 + (u 1 * x 1 + u 2 * x 2 + u 3 * x 3) := by
    funext x; rw [minkowskiInner_def]
  rw [h]
  exact ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).add
    (((continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)).add
      (continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2))).add
      (continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 3))))

theorem continuous_frameCoord (F : SpacelikeFrame) : Continuous (frameCoord F) := by
  have h : frameCoord F = fun x ↦ (-minkowskiInner F.f₀ x, minkowskiInner F.f₁ x) := by
    funext x; rw [frameCoord_def]
  rw [h]
  exact (continuous_minkowskiInner_right F.f₀).neg.prodMk (continuous_minkowskiInner_right F.f₁)

/-- Affine space-like plane slice $\{x \in \mathbb{R}^4 \mid \mathrm{frameCoord}\,F\,x = c\}$. -/
def affineSlice (F : SpacelikeFrame) (c : ℝ × ℝ) : Set Spacetime :=
  { x | frameCoord F x = c }

theorem affineSlice_def (F : SpacelikeFrame) (c : ℝ × ℝ) :
    affineSlice F c = { x | frameCoord F x = c } := by rfl

@[simp] theorem mem_affineSlice_iff (F : SpacelikeFrame) (c : ℝ × ℝ) (x : Spacetime) :
    x ∈ affineSlice F c ↔ frameCoord F x = c := by rfl

theorem isClosed_affineSlice (F : SpacelikeFrame) (c : ℝ × ℝ) : IsClosed (affineSlice F c) := by
  rw [affineSlice_def]
  exact isClosed_singleton.preimage (continuous_frameCoord F)

theorem measurableSet_affineSlice (F : SpacelikeFrame) (c : ℝ × ℝ) :
    MeasurableSet (affineSlice F c) :=
  (isClosed_affineSlice F c).measurableSet

theorem disjoint_affineSlice_of_ne {F : SpacelikeFrame} {c₁ c₂ : ℝ × ℝ} (hc : c₁ ≠ c₂) :
    Disjoint (affineSlice F c₁) (affineSlice F c₂) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hc (hx₁.symm.trans hx₂)

theorem affineSlice_lorentz_add (Γ : LorentzGroup4) (a : Spacetime) (F : SpacelikeFrame)
    (c : ℝ × ℝ) :
    (fun x ↦ (Γ : Spacetime → Spacetime) x + a) '' affineSlice F c =
      affineSlice (Γ • F) (c + frameCoord (Γ • F) a) := by
  ext y
  simp only [Set.mem_image, mem_affineSlice_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [frameCoord_add, frameCoord_lorentz_smul, hx]
  · intro hy
    have hΓ : (Γ : Spacetime → Spacetime) ((Γ : Spacetime ≃L[ℝ] Spacetime).symm (y - a)) = y - a :=
      lorentzGroup4_apply_inv_self Γ (y - a)
    refine ⟨(Γ : Spacetime ≃L[ℝ] Spacetime).symm (y - a), ?_, ?_⟩
    · rw [← frameCoord_lorentz_smul Γ F, hΓ, frameCoord_sub, hy, add_sub_cancel_right]
    · rw [hΓ, sub_add_cancel]

/-- A compact rectangular space-like surface with frame $F$, as in Definition `d.a.1`:
$S = \Lambda S_0 + \vec{a}$ where $S_0$ is a non-degenerate compact rectangle in the $x^2$-$x^3$
plane and $\Lambda e_0 = F.\hat{f}_0$, $\Lambda e_1 = F.\hat{f}_1$. -/
def IsCompactRectSet (F : SpacelikeFrame) (S : Set Spacetime) : Prop :=
  ∃ (Λ : LorentzGroup4) (a₀ a : Spacetime) (b₂ b₃ : ℝ),
    a₀ 0 = 0 ∧ a₀ 1 = 0 ∧ b₂ ≠ 0 ∧ b₃ ≠ 0 ∧
    (Λ : Spacetime → Spacetime) e₀ = F.f₀ ∧
    (Λ : Spacetime → Spacetime) e₁ = F.f₁ ∧
    S = (fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
      affineRectSet a₀ (b₂ • e₂) (b₃ • e₃)

theorem isCompactRectSet_def (F : SpacelikeFrame) (S : Set Spacetime) :
    IsCompactRectSet F S ↔
      ∃ (Λ : LorentzGroup4) (a₀ a : Spacetime) (b₂ b₃ : ℝ),
        a₀ 0 = 0 ∧ a₀ 1 = 0 ∧ b₂ ≠ 0 ∧ b₃ ≠ 0 ∧
        (Λ : Spacetime → Spacetime) e₀ = F.f₀ ∧
        (Λ : Spacetime → Spacetime) e₁ = F.f₁ ∧
        S = (fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
          affineRectSet a₀ (b₂ • e₂) (b₃ • e₃) := by rfl

theorem IsCompactRectSet.isCompact {F : SpacelikeFrame} {S : Set Spacetime}
    (hS : IsCompactRectSet F S) : IsCompact S := by
  obtain ⟨Λ, a₀, a, b₂, b₃, _, _, _, _, _, _, rfl⟩ := hS
  have hcont : Continuous (fun x ↦ (Λ : Spacetime → Spacetime) x + a) :=
    (Λ : Spacetime ≃L[ℝ] Spacetime).continuous.add continuous_const
  exact (isCompact_affineRectSet a₀ (b₂ • e₂) (b₃ • e₃)).image hcont

theorem IsCompactRectSet.isBounded {F : SpacelikeFrame} {S : Set Spacetime}
    (hS : IsCompactRectSet F S) : Bornology.IsBounded S :=
  hS.isCompact.isBounded

theorem IsCompactRectSet.lorentz_add {F : SpacelikeFrame} {S : Set Spacetime}
    (hS : IsCompactRectSet F S) (Γ : LorentzGroup4) (v : Spacetime) :
    IsCompactRectSet (Γ • F) ((fun x ↦ (Γ : Spacetime → Spacetime) x + v) '' S) := by
  obtain ⟨Λ, a₀, a, b₂, b₃, ha0, ha1, hb2, hb3, h₀, h₁, rfl⟩ := hS
  refine ⟨Γ * Λ, a₀, (Γ : Spacetime → Spacetime) a + v, b₂, b₃, ha0, ha1, hb2, hb3,
    by rw [lorentzGroup4_mul_apply, h₀, lorentz_smul_frame_f₀],
    by rw [lorentzGroup4_mul_apply, h₁, lorentz_smul_frame_f₁], ?_⟩
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨z, hz, ?_⟩
    have hadd : (Γ : Spacetime → Spacetime) ((Λ : Spacetime → Spacetime) z + a) =
        (Γ : Spacetime → Spacetime) ((Λ : Spacetime → Spacetime) z) +
          (Γ : Spacetime → Spacetime) a := (Γ : Spacetime ≃L[ℝ] Spacetime).map_add _ _
    rw [lorentzGroup4_mul_apply, hadd, add_assoc]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(Λ : Spacetime → Spacetime) z + a, ⟨z, hz, rfl⟩, ?_⟩
    have hadd : (Γ : Spacetime → Spacetime) ((Λ : Spacetime → Spacetime) z + a) =
        (Γ : Spacetime → Spacetime) ((Λ : Spacetime → Spacetime) z) +
          (Γ : Spacetime → Spacetime) a := (Γ : Spacetime ≃L[ℝ] Spacetime).map_add _ _
    rw [lorentzGroup4_mul_apply, hadd, add_assoc]

theorem IsCompactRectSet.inhomSL2C {F : SpacelikeFrame} {S : Set Spacetime}
    (hS : IsCompactRectSet F S) (g : InhomogeneousSL2C) :
    IsCompactRectSet (g.right • F) ((fun x ↦ g • x) '' S) := by
  have himg : (fun x ↦ g • x) '' S =
      (fun x ↦ ((spinorToLorentz g.right : LorentzGroup4) : Spacetime → Spacetime) x +
        Multiplicative.toAdd g.left) '' S := by
    ext y; simp [inhomSL2C_smul_apply]
  rw [himg]
  exact hS.lorentz_add ((spinorToLorentz g.right : RestrictedLorentzGroup4) : LorentzGroup4) _

theorem isCompactRectSet_canonRectSet (a : Spacetime) {b0 b2 b3 : ℝ}
    (h : |b0| < |b2|) (hb3 : b3 ≠ 0) :
    ∃ φ : ℝ, IsCompactRectSet ((boostX2 φ : LorentzGroup4) • stdFrame)
      (canonRectSet a b0 b2 b3) := by
  obtain ⟨α, φ, hα0, hparam⟩ := boostX2_spacelike_param a b3 h
  refine ⟨φ, boostX2 φ, 0, a, α, b3, by simp, by simp, hα0, hb3, rfl, rfl, ?_⟩
  ext x
  rw [canonRectSet_def, affineRectSet_def, affineRectSet_def]
  simp only [Set.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨affineRectParam 0 (α • e₂) (b3 • e₃) p, ⟨p, hp, rfl⟩, ?_⟩
    rw [← canonRectParam_def]
    exact (add_comm _ _).trans (hparam p).symm
  · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨p, hp, ?_⟩
    rw [← canonRectParam_def]
    exact (hparam p).trans (add_comm _ _)

/-- A bounded rectangular space-like surface piece with frame $F$ containing none, some, or all
of its boundary points, as in Definition `d.sur.1`. -/
def IsSpacelikeRectSet (F : SpacelikeFrame) (S : Set Spacetime) : Prop :=
  ∃ (Λ : LorentzGroup4) (a₀ a : Spacetime) (b₂ b₃ : ℝ) (Q : Set (EuclideanSpace ℝ (Fin 2))),
    a₀ 0 = 0 ∧ a₀ 1 = 0 ∧ b₂ ≠ 0 ∧ b₃ ≠ 0 ∧
    openUnitSquare ⊆ Q ∧ Q ⊆ unitSquare ∧
    (Λ : Spacetime → Spacetime) e₀ = F.f₀ ∧
    (Λ : Spacetime → Spacetime) e₁ = F.f₁ ∧
    S = (fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
      (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' Q)

theorem isSpacelikeRectSet_def (F : SpacelikeFrame) (S : Set Spacetime) :
    IsSpacelikeRectSet F S ↔
      ∃ (Λ : LorentzGroup4) (a₀ a : Spacetime) (b₂ b₃ : ℝ) (Q : Set (EuclideanSpace ℝ (Fin 2))),
        a₀ 0 = 0 ∧ a₀ 1 = 0 ∧ b₂ ≠ 0 ∧ b₃ ≠ 0 ∧
        openUnitSquare ⊆ Q ∧ Q ⊆ unitSquare ∧
        (Λ : Spacetime → Spacetime) e₀ = F.f₀ ∧
        (Λ : Spacetime → Spacetime) e₁ = F.f₁ ∧
        S = (fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
          (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' Q) := by rfl

theorem isSpacelikeRectSet_iff (F : SpacelikeFrame) (S : Set Spacetime) :
    IsSpacelikeRectSet F S ↔
      ∃ (Λ : LorentzGroup4) (a₀ a : Spacetime) (b₂ b₃ : ℝ) (Q : Set (EuclideanSpace ℝ (Fin 2))),
        a₀ 0 = 0 ∧ a₀ 1 = 0 ∧ b₂ ≠ 0 ∧ b₃ ≠ 0 ∧
        (∀ p : EuclideanSpace ℝ (Fin 2),
          p 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ p 1 ∈ Set.Ioo (0 : ℝ) 1 → p ∈ Q) ∧
        (∀ p : EuclideanSpace ℝ (Fin 2),
          p ∈ Q → p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1) ∧
        (Λ : Spacetime → Spacetime) e₀ = F.f₀ ∧
        (Λ : Spacetime → Spacetime) e₁ = F.f₁ ∧
        S = (fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
          (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' Q) := by
  simp only [isSpacelikeRectSet_def, Set.subset_def, mem_openUnitSquare_iff, mem_unitSquare_iff]

theorem IsCompactRectSet.isSpacelikeRectSet {F : SpacelikeFrame} {S : Set Spacetime}
    (hS : IsCompactRectSet F S) : IsSpacelikeRectSet F S := by
  obtain ⟨Λ, a₀, a, b₂, b₃, ha0, ha1, hb2, hb3, h₀, h₁, rfl⟩ := hS
  rw [affineRectSet_def]
  exact ⟨Λ, a₀, a, b₂, b₃, unitSquare, ha0, ha1, hb2, hb3,
    openUnitSquare_subset_unitSquare, Set.Subset.rfl, h₀, h₁, rfl⟩

theorem isSpacelikeRectSet_of_intervals {F : SpacelikeFrame} {Λ : LorentzGroup4}
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁)
    {a₀ a : Spacetime} (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0)
    {b₂ b₃ : ℝ} (hb2 : b₂ ≠ 0) (hb3 : b₃ ≠ 0)
    {I₁ I₂ : Set ℝ}
    (hsub₁ : Set.Ioo (0 : ℝ) 1 ⊆ I₁) (hI₁ : I₁ ⊆ Set.Icc (0 : ℝ) 1)
    (hsub₂ : Set.Ioo (0 : ℝ) 1 ⊆ I₂) (hI₂ : I₂ ⊆ Set.Icc (0 : ℝ) 1) :
    IsSpacelikeRectSet F
      ((fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
        (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) ''
          { p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ I₁ ∧ p 1 ∈ I₂ })) := by
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := { p | p 0 ∈ I₁ ∧ p 1 ∈ I₂ }
  refine ⟨Λ, a₀, a, b₂, b₃, Q, ha0, ha1, hb2, hb3, ?_, ?_, h₀, h₁, rfl⟩
  · intro p hp
    rw [mem_openUnitSquare_iff] at hp
    exact ⟨hsub₁ hp.1, hsub₂ hp.2⟩
  · intro p hp
    rw [mem_unitSquare_iff]
    exact ⟨hI₁ hp.1, hI₂ hp.2⟩

theorem IsSpacelikeRectSet.isBounded {F : SpacelikeFrame} {S : Set Spacetime}
    (hS : IsSpacelikeRectSet F S) : Bornology.IsBounded S := by
  obtain ⟨Λ, a₀, a, b₂, b₃, Q, _, _, _, _, _, hQsub, _, _, rfl⟩ := hS
  have hcomp : IsCompact ((fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
      affineRectSet a₀ (b₂ • e₂) (b₃ • e₃)) :=
    (isCompact_affineRectSet a₀ (b₂ • e₂) (b₃ • e₃)).image
      ((Λ : Spacetime ≃L[ℝ] Spacetime).continuous.add continuous_const)
  refine hcomp.isBounded.subset ?_
  rw [affineRectSet_def]
  exact Set.image_mono (Set.image_mono hQsub)

theorem IsSpacelikeRectSet.nonempty {F : SpacelikeFrame} {S : Set Spacetime}
    (hS : IsSpacelikeRectSet F S) : S.Nonempty := by
  obtain ⟨Λ, a₀, a, b₂, b₃, Q, _, _, _, _, hopen, _, _, _, rfl⟩ := hS
  obtain ⟨p, hp⟩ := nonempty_openUnitSquare
  exact ⟨_, _, ⟨p, hopen hp, rfl⟩, rfl⟩

theorem IsSpacelikeRectSet.subset_affineSlice {F : SpacelikeFrame} {S : Set Spacetime}
    (hS : IsSpacelikeRectSet F S) : ∃ c : ℝ × ℝ, S ⊆ affineSlice F c := by
  obtain ⟨Λ, a₀, a, b₂, b₃, Q, ha0, ha1, _, _, _, _, h₀, h₁, rfl⟩ := hS
  refine ⟨frameCoord F a, ?_⟩
  rintro x ⟨y, ⟨p, _, rfl⟩, rfl⟩
  rw [mem_affineSlice_iff, frameCoord_add]
  have hf0 : frameCoord F ((Λ : Spacetime → Spacetime) (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p)) =
      0 := by
    rw [frameCoord_def, ← h₀, ← h₁, lorentzGroup4_map_minkowskiInner,
      lorentzGroup4_map_minkowskiInner]
    ext <;> simp [minkowskiInner_def, ha0, ha1]
  rw [hf0, zero_add]

theorem measurableSet_rectImage_of_measurableSet {F : SpacelikeFrame} {Λ : LorentzGroup4}
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁)
    {a₀ a : Spacetime} (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0)
    {b₂ b₃ : ℝ} (hb2 : b₂ ≠ 0) (hb3 : b₃ ≠ 0)
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hmQ : MeasurableSet Q) :
    MeasurableSet
      ((fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
        (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' Q)) := by
  let L : Spacetime ≃L[ℝ] Spacetime := ((Λ⁻¹ : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime)
  let g : Spacetime → EuclideanSpace ℝ (Fin 2) := fun x ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![(L (x - a) 2 - a₀ 2) / b₂, (L (x - a) 3 - a₀ 3) / b₃]
  have hg_cont : Continuous g := by
    have hg0 : Continuous (fun x : Spacetime ↦ (L (x - a) 2 - a₀ 2) / b₂) :=
      (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2).comp
        (L.continuous.comp (continuous_id.sub continuous_const))).sub continuous_const).div_const b₂
    have hg1 : Continuous (fun x : Spacetime ↦ (L (x - a) 3 - a₀ 3) / b₃) :=
      (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 3).comp
        (L.continuous.comp (continuous_id.sub continuous_const))).sub continuous_const).div_const b₃
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact hg0
    · exact hg1
  have hS_eq :
      (fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
          (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' Q) =
        affineSlice F (frameCoord F a) ∩ g ⁻¹' Q := by
    ext x
    simp only [Set.mem_image, Set.mem_inter_iff, mem_affineSlice_iff, Set.mem_preimage]
    constructor
    · rintro ⟨y, ⟨p, hpQ, rfl⟩, rfl⟩
      have hcoord : frameCoord F ((Λ : Spacetime → Spacetime)
          (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p) + a) = frameCoord F a := by
        rw [frameCoord_add, frameCoord_def, ← h₀, ← h₁, lorentzGroup4_map_minkowskiInner,
          lorentzGroup4_map_minkowskiInner]
        have hzero : (-minkowskiInner e₀ (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p),
            minkowskiInner e₁ (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p)) = 0 := by
          ext <;> simp [minkowskiInner_def, ha0, ha1]
        rw [hzero, zero_add]
      have hg_val : g ((Λ : Spacetime → Spacetime)
          (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p) + a) = p := by
        have hLx : L ((Λ : Spacetime ≃L[ℝ] Spacetime)
            (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p) + a - a) =
            affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p := by
          rw [add_sub_cancel_right]
          change ((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime)
            ((Λ : Spacetime → Spacetime) (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p)) = _
          rw [← lorentzGroup4_mul_apply, inv_mul_cancel, lorentzGroup4_one_apply]
        ext i
        dsimp [g]
        change ((EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![(L ((Λ : Spacetime ≃L[ℝ] Spacetime) (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p) +
            a - a) 2 - a₀ 2) / b₂,
            (L ((Λ : Spacetime ≃L[ℝ] Spacetime) (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p) +
            a - a) 3 - a₀ 3) / b₃]) i = p i
        rw [hLx]
        fin_cases i
        · simp [affineRectParam_apply, hb2]
        · simp [affineRectParam_apply, hb3]
      exact ⟨hcoord, by rwa [hg_val]⟩
    · rintro ⟨hx_slice, hxg⟩
      let y := L (x - a)
      have hy_plane : x - a ∈ framePlane F := by
        rw [mem_framePlane_iff]
        have hsub : frameCoord F (x - a) = 0 := by rw [frameCoord_sub, hx_slice, sub_self]
        have h0 := congrArg Prod.fst hsub
        have h1 := congrArg Prod.snd hsub
        simp only [frameCoord_def, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h0 h1
        exact ⟨h0, h1⟩
      have hy01 : y 0 = 0 ∧ y 1 = 0 := (mem_framePlane_iff_lorentz h₀ h₁ (x - a)).mp hy_plane
      refine ⟨affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) (g x), ⟨g x, hxg, rfl⟩, ?_⟩
      have hparam_eq : affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) (g x) = y := by
        ext i
        fin_cases i
        · simp [affineRectParam_apply, ha0, hy01.1]
        · simp [affineRectParam_apply, ha1, hy01.2]
        · simp [affineRectParam_apply, g, y, div_mul_cancel₀ _ hb2]
        · simp [affineRectParam_apply, g, y, div_mul_cancel₀ _ hb3]
      rw [hparam_eq]
      have hΛy : (Λ : Spacetime → Spacetime) y = x - a := by
        change (Λ : Spacetime → Spacetime)
          (((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime) (x - a)) = x - a
        rw [← lorentzGroup4_mul_apply, mul_inv_cancel, lorentzGroup4_one_apply]
      rw [hΛy, sub_add_cancel]
  rw [hS_eq]
  exact (measurableSet_affineSlice F (frameCoord F a)).inter (hmQ.preimage hg_cont.measurable)

/-- The difference between a closed affine rectangle and its open interior rectangle is covered
by four 1-dimensional affine lines. -/
theorem rectImage_sdiff_open_subset_four_lines (Λ : LorentzGroup4) (a₀ a : Spacetime) (b₂ b₃ : ℝ) :
    ∃ (x₀ x₁ x₂ x₃ : Spacetime) (v₀ v₁ v₂ v₃ : Spacetime),
      ((fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
          (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' unitSquare)) \
        ((fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
          (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' openUnitSquare)) ⊆
        (fun t ↦ x₀ + t) '' (Submodule.span ℝ {v₀} : Set Spacetime) ∪
        (fun t ↦ x₁ + t) '' (Submodule.span ℝ {v₁} : Set Spacetime) ∪
        (fun t ↦ x₂ + t) '' (Submodule.span ℝ {v₂} : Set Spacetime) ∪
        (fun t ↦ x₃ + t) '' (Submodule.span ℝ {v₃} : Set Spacetime) := by
  let L := (Λ : Spacetime ≃L[ℝ] Spacetime)
  let base : Spacetime := L a₀ + a
  let w₁ : Spacetime := L (b₂ • e₂)
  let w₂ : Spacetime := L (b₃ • e₃)
  refine ⟨base, base + w₁, base, base + w₂, w₂, w₂, w₁, w₁, ?_⟩
  rintro x ⟨⟨y, ⟨p, hp1, rfl⟩, rfl⟩, hx0⟩
  have hp_not_open : p ∉ openUnitSquare := fun hpo ↦
    hx0 ⟨affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p, ⟨p, hpo, rfl⟩, rfl⟩
  rw [mem_unitSquare_iff] at hp1
  rw [mem_openUnitSquare_iff] at hp_not_open
  have hx_eq : L (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p) + a =
      base + p 0 • w₁ + p 1 • w₂ := by
    simp only [affineRectParam_apply, base, w₁, w₂, L, ContinuousLinearEquiv.map_add,
      ContinuousLinearEquiv.map_smul]
    abel
  have hmem_span : ∀ (r : ℝ) (v : Spacetime), r • v ∈ (Submodule.span ℝ {v} : Set Spacetime) :=
    fun r v ↦ Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton v))
  have hbdry : p 0 = 0 ∨ p 0 = 1 ∨ p 1 = 0 ∨ p 1 = 1 := by
    rcases eq_or_lt_of_le hp1.1.1 with h00 | h00
    · exact Or.inl h00.symm
    · rcases eq_or_lt_of_le hp1.1.2 with h01 | h01
      · exact Or.inr (Or.inl h01)
      · rcases eq_or_lt_of_le hp1.2.1 with h10 | h10
        · exact Or.inr (Or.inr (Or.inl h10.symm))
        · rcases eq_or_lt_of_le hp1.2.2 with h11 | h11
          · exact Or.inr (Or.inr (Or.inr h11))
          · exact False.elim (hp_not_open ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩)
  change L (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p) + a ∈ _
  rw [hx_eq]
  rcases hbdry with h0 | h0 | h1 | h1
  · left; left; left
    refine ⟨p 1 • w₂, hmem_span (p 1) w₂, ?_⟩
    rw [h0, zero_smul, add_zero]
  · left; left; right
    refine ⟨p 1 • w₂, hmem_span (p 1) w₂, ?_⟩
    rw [h0, one_smul]
  · left; right
    refine ⟨p 0 • w₁, hmem_span (p 0) w₁, ?_⟩
    rw [h1, zero_smul, add_zero]
  · right
    refine ⟨p 0 • w₁, hmem_span (p 0) w₁, ?_⟩
    rw [h1, one_smul]
    abel

/-- Any `IsSpacelikeRectSet F S` is sandwiched between Borel-measurable open and closed
rectangles `S₀ ⊆ S ⊆ S₁` whose difference `S₁ \ S₀` is covered by four 1-dimensional lines. -/
theorem IsSpacelikeRectSet.exists_measurable_sandwich {F : SpacelikeFrame} {S : Set Spacetime}
    (hS : IsSpacelikeRectSet F S) :
    ∃ (Λ : LorentzGroup4) (a₀ a : Spacetime) (b₂ b₃ : ℝ) (S₀ S₁ : Set Spacetime),
      a₀ 0 = 0 ∧ a₀ 1 = 0 ∧ b₂ ≠ 0 ∧ b₃ ≠ 0 ∧
      (Λ : Spacetime → Spacetime) e₀ = F.f₀ ∧
      (Λ : Spacetime → Spacetime) e₁ = F.f₁ ∧
      S₀ = (fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
        (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' openUnitSquare) ∧
      S₁ = (fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
        (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' unitSquare) ∧
      S₀ ⊆ S ∧ S ⊆ S₁ ∧ MeasurableSet S₀ ∧ MeasurableSet S₁ ∧
      ∃ (x₀ x₁ x₂ x₃ : Spacetime) (v₀ v₁ v₂ v₃ : Spacetime),
        S₁ \ S₀ ⊆
          (fun t ↦ x₀ + t) '' (Submodule.span ℝ {v₀} : Set Spacetime) ∪
          (fun t ↦ x₁ + t) '' (Submodule.span ℝ {v₁} : Set Spacetime) ∪
          (fun t ↦ x₂ + t) '' (Submodule.span ℝ {v₂} : Set Spacetime) ∪
          (fun t ↦ x₃ + t) '' (Submodule.span ℝ {v₃} : Set Spacetime) := by
  obtain ⟨Λ, a₀, a, b₂, b₃, Q, ha0, ha1, hb2, hb3, hopen, hsub, h₀, h₁, rfl⟩ := hS
  let S₀ := (fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
    (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' openUnitSquare)
  let S₁ := (fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
    (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' unitSquare)
  exact ⟨Λ, a₀, a, b₂, b₃, S₀, S₁, ha0, ha1, hb2, hb3, h₀, h₁, rfl, rfl,
    Set.image_mono (Set.image_mono hopen), Set.image_mono (Set.image_mono hsub),
    measurableSet_rectImage_of_measurableSet h₀ h₁ ha0 ha1 hb2 hb3 measurableSet_openUnitSquare,
    measurableSet_rectImage_of_measurableSet h₀ h₁ ha0 ha1 hb2 hb3 measurableSet_unitSquare,
    rectImage_sdiff_open_subset_four_lines Λ a₀ a b₂ b₃⟩

/-- Any `IsSpacelikeRectSet F S` is `μ`-measurable (`NullMeasurableSet S μ`) for any measure `μ`
on `Spacetime` giving measure zero to 1-dimensional affine lines. -/
theorem IsSpacelikeRectSet.measurableSet {F : SpacelikeFrame} {S : Set Spacetime}
    (hS : IsSpacelikeRectSet F S) {μ : MeasureTheory.Measure Spacetime}
    (hμ : ∀ (x v : Spacetime),
      μ ((fun t ↦ x + t) '' (Submodule.span ℝ {v} : Set Spacetime)) = 0) :
    MeasureTheory.NullMeasurableSet S μ := by
  obtain ⟨_, _, _, _, _, S₀, S₁, _, _, _, _, _, _, _, _, hS₀S, hSS₁, hmS₀,
    _, x₀, x₁, x₂, x₃, v₀, v₁, v₂, v₃, hcov⟩ := hS.exists_measurable_sandwich
  have hdiff : μ (S₁ \ S₀) = 0 :=
    MeasureTheory.measure_mono_null hcov
      (MeasureTheory.measure_union_null
        (MeasureTheory.measure_union_null
          (MeasureTheory.measure_union_null (hμ x₀ v₀) (hμ x₁ v₁)) (hμ x₂ v₂))
        (hμ x₃ v₃))
  have hSdiff : μ (S \ S₀) = 0 :=
    MeasureTheory.measure_mono_null (Set.sdiff_subset_sdiff_left hSS₁) hdiff
  rw [← Set.union_sdiff_cancel hS₀S]
  exact hmS₀.nullMeasurableSet.union (MeasureTheory.NullMeasurableSet.of_null hSdiff)

theorem IsSpacelikeRectSet.lorentz_add {F : SpacelikeFrame} {S : Set Spacetime}
    (hS : IsSpacelikeRectSet F S) (Γ : LorentzGroup4) (v : Spacetime) :
    IsSpacelikeRectSet (Γ • F) ((fun x ↦ (Γ : Spacetime → Spacetime) x + v) '' S) := by
  obtain ⟨Λ, a₀, a, b₂, b₃, Q, ha0, ha1, hb2, hb3, hopen, hsub, h₀, h₁, rfl⟩ := hS
  refine ⟨Γ * Λ, a₀, (Γ : Spacetime → Spacetime) a + v, b₂, b₃, Q, ha0, ha1, hb2, hb3,
    hopen, hsub,
    by rw [lorentzGroup4_mul_apply, h₀, lorentz_smul_frame_f₀],
    by rw [lorentzGroup4_mul_apply, h₁, lorentz_smul_frame_f₁], ?_⟩
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨z, hz, ?_⟩
    have hadd : (Γ : Spacetime → Spacetime) ((Λ : Spacetime → Spacetime) z + a) =
        (Γ : Spacetime → Spacetime) ((Λ : Spacetime → Spacetime) z) +
          (Γ : Spacetime → Spacetime) a := (Γ : Spacetime ≃L[ℝ] Spacetime).map_add _ _
    rw [lorentzGroup4_mul_apply, hadd, add_assoc]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(Λ : Spacetime → Spacetime) z + a, ⟨z, hz, rfl⟩, ?_⟩
    have hadd : (Γ : Spacetime → Spacetime) ((Λ : Spacetime → Spacetime) z + a) =
        (Γ : Spacetime → Spacetime) ((Λ : Spacetime → Spacetime) z) +
          (Γ : Spacetime → Spacetime) a := (Γ : Spacetime ≃L[ℝ] Spacetime).map_add _ _
    rw [lorentzGroup4_mul_apply, hadd, add_assoc]

theorem IsSpacelikeRectSet.inhomSL2C {F : SpacelikeFrame} {S : Set Spacetime}
    (hS : IsSpacelikeRectSet F S) (g : InhomogeneousSL2C) :
    IsSpacelikeRectSet (g.right • F) ((fun x ↦ g • x) '' S) := by
  have himg : (fun x ↦ g • x) '' S =
      (fun x ↦ ((spinorToLorentz g.right : LorentzGroup4) : Spacetime → Spacetime) x +
        Multiplicative.toAdd g.left) '' S := by
    ext y; simp [inhomSL2C_smul_apply]
  rw [himg]
  exact hS.lorentz_add ((spinorToLorentz g.right : RestrictedLorentzGroup4) : LorentzGroup4) _

/-- A space-like surface $S = \bigcup_{u=1}^n S_u$ as in Definition `d.sur.1`: a finite,
pairwise-disjoint family of bounded rectangular space-like pieces equipped with frames
$\{\hat{f}_0^u, \hat{f}_1^u\}$. -/
structure SpacelikeSurface where
  /-- Number of rectangular connected components. -/
  n : ℕ
  /-- Component sets $S_u \subset \mathbb{R}^4$. -/
  pieces : Fin n → Set Spacetime
  /-- Attached frame $\{\hat{f}_0^u, \hat{f}_1^u\}$ for each component. -/
  frames : Fin n → SpacelikeFrame
  /-- Each component is a bounded rectangular space-like surface with its frame. -/
  isRect : ∀ u, IsSpacelikeRectSet (frames u) (pieces u)
  /-- Components are pairwise disjoint: $S_u \cap S_v = \emptyset$ for $u \neq v$. -/
  pairwiseDisjoint : Pairwise fun u v ↦ Disjoint (pieces u) (pieces v)

namespace SpacelikeSurface

/-- The empty space-like surface with zero components. -/
def empty : SpacelikeSurface where
  n := 0
  pieces := Fin.elim0
  frames := Fin.elim0
  isRect u := Fin.elim0 u
  pairwiseDisjoint u := Fin.elim0 u

/-- A single-component space-like surface built from a rectangular space-like set. -/
def singleton (F : SpacelikeFrame) (S : Set Spacetime) (hS : IsSpacelikeRectSet F S) :
    SpacelikeSurface where
  n := 1
  pieces _ := S
  frames _ := F
  isRect _ := hS
  pairwiseDisjoint u v hne := absurd (Subsingleton.elim u v) hne

/-- Underlying point set $\bigcup_{u=1}^n S_u \subset \mathbb{R}^4$ of a `SpacelikeSurface`. -/
def carrier (S : SpacelikeSurface) : Set Spacetime :=
  ⋃ u, S.pieces u

theorem carrier_def (S : SpacelikeSurface) : S.carrier = ⋃ u, S.pieces u := by rfl

theorem isBounded_carrier (S : SpacelikeSurface) : Bornology.IsBounded S.carrier := by
  rw [carrier_def]
  exact Bornology.isBounded_iUnion.mpr fun u ↦ (S.isRect u).isBounded

/-- Unique transverse frame coordinate $(-\hat{f}_0^u \cdot x, \hat{f}_1^u \cdot x)$ of the
affine slice containing the $u$-th rectangular piece of `S`. -/
noncomputable def sliceCoord (S : SpacelikeSurface) (u : Fin S.n) : ℝ × ℝ :=
  frameCoord (S.frames u) (S.isRect u).nonempty.some

/-- Definitional unfolding of `SpacelikeSurface.sliceCoord`. -/
theorem sliceCoord_def (S : SpacelikeSurface) (u : Fin S.n) :
    S.sliceCoord u = frameCoord (S.frames u) (S.isRect u).nonempty.some := by rfl

/-- Each piece of a `SpacelikeSurface` lies in the affine slice determined by its `sliceCoord`. -/
theorem subset_affineSlice (S : SpacelikeSurface) (u : Fin S.n) :
    S.pieces u ⊆ affineSlice (S.frames u) (S.sliceCoord u) := by
  obtain ⟨c, hc⟩ := (S.isRect u).subset_affineSlice
  have hmem : frameCoord (S.frames u) (S.isRect u).nonempty.some = c :=
    (mem_affineSlice_iff (S.frames u) c _).mp (hc (S.isRect u).nonempty.some_mem)
  rw [sliceCoord_def, hmem]
  exact hc

/-- Any point in `S.pieces u` computes `S.sliceCoord u` via `frameCoord (S.frames u)`. -/
theorem sliceCoord_eq_of_mem {S : SpacelikeSurface} {u : Fin S.n} {x : Spacetime}
    (hx : x ∈ S.pieces u) : S.sliceCoord u = frameCoord (S.frames u) x :=
  ((mem_affineSlice_iff (S.frames u) (S.sliceCoord u) x).mp (S.subset_affineSlice u hx)).symm

/-- Any affine slice containing `S.pieces u` has coordinate equal to `S.sliceCoord u`. -/
theorem sliceCoord_eq_of_subset {S : SpacelikeSurface} {u : Fin S.n} {c : ℝ × ℝ}
    (hc : S.pieces u ⊆ affineSlice (S.frames u) c) : S.sliceCoord u = c :=
  (mem_affineSlice_iff (S.frames u) c _).mp (hc (S.isRect u).nonempty.some_mem)

/-- Construct a two-component space-like surface from two disjoint rectangular space-like
pieces. -/
def ofPair (F₁ F₂ : SpacelikeFrame) (S₁ S₂ : Set Spacetime)
    (h₁ : IsSpacelikeRectSet F₁ S₁) (h₂ : IsSpacelikeRectSet F₂ S₂)
    (hdisj : Disjoint S₁ S₂) : SpacelikeSurface where
  n := 2
  pieces := ![S₁, S₂]
  frames := ![F₁, F₂]
  isRect u := by fin_cases u <;> assumption
  pairwiseDisjoint u v hne := by
    fin_cases u <;> fin_cases v
    · exact (hne rfl).elim
    · exact hdisj
    · exact hdisj.symm
    · exact (hne rfl).elim

/-- Component count of `SpacelikeSurface.ofPair`. -/
@[simp] theorem ofPair_n (F₁ F₂ : SpacelikeFrame) (S₁ S₂ : Set Spacetime)
    (h₁ : IsSpacelikeRectSet F₁ S₁) (h₂ : IsSpacelikeRectSet F₂ S₂)
    (hdisj : Disjoint S₁ S₂) :
    (ofPair F₁ F₂ S₁ S₂ h₁ h₂ hdisj).n = 2 := by rfl

/-- First piece of `SpacelikeSurface.ofPair`. -/
@[simp] theorem ofPair_pieces_zero (F₁ F₂ : SpacelikeFrame) (S₁ S₂ : Set Spacetime)
    (h₁ : IsSpacelikeRectSet F₁ S₁) (h₂ : IsSpacelikeRectSet F₂ S₂)
    (hdisj : Disjoint S₁ S₂) :
    (ofPair F₁ F₂ S₁ S₂ h₁ h₂ hdisj).pieces
      (Fin.cast (ofPair_n F₁ F₂ S₁ S₂ h₁ h₂ hdisj).symm 0) = S₁ := by rfl

/-- Second piece of `SpacelikeSurface.ofPair`. -/
@[simp] theorem ofPair_pieces_one (F₁ F₂ : SpacelikeFrame) (S₁ S₂ : Set Spacetime)
    (h₁ : IsSpacelikeRectSet F₁ S₁) (h₂ : IsSpacelikeRectSet F₂ S₂)
    (hdisj : Disjoint S₁ S₂) :
    (ofPair F₁ F₂ S₁ S₂ h₁ h₂ hdisj).pieces
      (Fin.cast (ofPair_n F₁ F₂ S₁ S₂ h₁ h₂ hdisj).symm 1) = S₂ := by rfl

/-- First frame of `SpacelikeSurface.ofPair`. -/
@[simp] theorem ofPair_frames_zero (F₁ F₂ : SpacelikeFrame) (S₁ S₂ : Set Spacetime)
    (h₁ : IsSpacelikeRectSet F₁ S₁) (h₂ : IsSpacelikeRectSet F₂ S₂)
    (hdisj : Disjoint S₁ S₂) :
    (ofPair F₁ F₂ S₁ S₂ h₁ h₂ hdisj).frames
      (Fin.cast (ofPair_n F₁ F₂ S₁ S₂ h₁ h₂ hdisj).symm 0) = F₁ := by rfl

/-- Second frame of `SpacelikeSurface.ofPair`. -/
@[simp] theorem ofPair_frames_one (F₁ F₂ : SpacelikeFrame) (S₁ S₂ : Set Spacetime)
    (h₁ : IsSpacelikeRectSet F₁ S₁) (h₂ : IsSpacelikeRectSet F₂ S₂)
    (hdisj : Disjoint S₁ S₂) :
    (ofPair F₁ F₂ S₁ S₂ h₁ h₂ hdisj).frames
      (Fin.cast (ofPair_n F₁ F₂ S₁ S₂ h₁ h₂ hdisj).symm 1) = F₂ := by rfl

/-- Disjoint union of two space-like surfaces whose carriers are disjoint. -/
def disjointUnion (S T : SpacelikeSurface) (hdisj : Disjoint S.carrier T.carrier) :
    SpacelikeSurface where
  n := S.n + T.n
  pieces := Fin.addCases S.pieces T.pieces
  frames := Fin.addCases S.frames T.frames
  isRect u := by
    refine Fin.addCases (motive := fun i ↦
      IsSpacelikeRectSet (Fin.addCases S.frames T.frames i) (Fin.addCases S.pieces T.pieces i))
      (fun i ↦ ?_) (fun j ↦ ?_) u
    · rw [Fin.addCases_left, Fin.addCases_left]
      exact S.isRect i
    · rw [Fin.addCases_right, Fin.addCases_right]
      exact T.isRect j
  pairwiseDisjoint := by
    intro u v hne
    revert v hne
    refine Fin.addCases ?_ ?_ u
    · intro i v
      refine Fin.addCases ?_ ?_ v
      · intro i' hne'
        rw [Fin.addCases_left, Fin.addCases_left]
        exact S.pairwiseDisjoint (fun h ↦ hne' (congrArg _ h))
      · intro j _
        rw [Fin.addCases_left, Fin.addCases_right]
        exact hdisj.mono (Set.subset_iUnion S.pieces i) (Set.subset_iUnion T.pieces j)
    · intro j v
      refine Fin.addCases ?_ ?_ v
      · intro i _
        rw [Fin.addCases_right, Fin.addCases_left]
        exact (hdisj.mono (Set.subset_iUnion S.pieces i) (Set.subset_iUnion T.pieces j)).symm
      · intro j' hne'
        rw [Fin.addCases_right, Fin.addCases_right]
        exact T.pairwiseDisjoint (fun h ↦ hne' (congrArg _ h))

/-- Component count of `SpacelikeSurface.disjointUnion`. -/
@[simp] theorem disjointUnion_n (S T : SpacelikeSurface)
    (hdisj : Disjoint S.carrier T.carrier) :
    (disjointUnion S T hdisj).n = S.n + T.n := by rfl

/-- Left-piece evaluation of `SpacelikeSurface.disjointUnion`. -/
@[simp] theorem disjointUnion_pieces_castAdd (S T : SpacelikeSurface)
    (hdisj : Disjoint S.carrier T.carrier) (u : Fin S.n) :
    (disjointUnion S T hdisj).pieces
      (Fin.cast (disjointUnion_n S T hdisj).symm (Fin.castAdd T.n u)) = S.pieces u := by
  change Fin.addCases S.pieces T.pieces (Fin.castAdd T.n u) = S.pieces u
  exact Fin.addCases_left u

/-- Right-piece evaluation of `SpacelikeSurface.disjointUnion`. -/
@[simp] theorem disjointUnion_pieces_natAdd (S T : SpacelikeSurface)
    (hdisj : Disjoint S.carrier T.carrier) (v : Fin T.n) :
    (disjointUnion S T hdisj).pieces
      (Fin.cast (disjointUnion_n S T hdisj).symm (Fin.natAdd S.n v)) = T.pieces v := by
  change Fin.addCases S.pieces T.pieces (Fin.natAdd S.n v) = T.pieces v
  exact Fin.addCases_right v

/-- Left-frame evaluation of `SpacelikeSurface.disjointUnion`. -/
@[simp] theorem disjointUnion_frames_castAdd (S T : SpacelikeSurface)
    (hdisj : Disjoint S.carrier T.carrier) (u : Fin S.n) :
    (disjointUnion S T hdisj).frames
      (Fin.cast (disjointUnion_n S T hdisj).symm (Fin.castAdd T.n u)) = S.frames u := by
  change Fin.addCases S.frames T.frames (Fin.castAdd T.n u) = S.frames u
  exact Fin.addCases_left u

/-- Right-frame evaluation of `SpacelikeSurface.disjointUnion`. -/
@[simp] theorem disjointUnion_frames_natAdd (S T : SpacelikeSurface)
    (hdisj : Disjoint S.carrier T.carrier) (v : Fin T.n) :
    (disjointUnion S T hdisj).frames
      (Fin.cast (disjointUnion_n S T hdisj).symm (Fin.natAdd S.n v)) = T.frames v := by
  change Fin.addCases S.frames T.frames (Fin.natAdd S.n v) = T.frames v
  exact Fin.addCases_right v

/-- Carrier set of `SpacelikeSurface.disjointUnion` equals `S.carrier ∪ T.carrier`. -/
@[simp] theorem disjointUnion_carrier (S T : SpacelikeSurface)
    (hdisj : Disjoint S.carrier T.carrier) :
    (disjointUnion S T hdisj).carrier = S.carrier ∪ T.carrier := by
  ext x
  simp only [carrier_def, Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨k, hk⟩
    let k' : Fin (S.n + T.n) := Fin.cast (disjointUnion_n S T hdisj) k
    have hk' : x ∈ (disjointUnion S T hdisj).pieces
        (Fin.cast (disjointUnion_n S T hdisj).symm k') := hk
    refine Fin.addCases (motive := fun j ↦
      x ∈ (disjointUnion S T hdisj).pieces (Fin.cast (disjointUnion_n S T hdisj).symm j) →
        (∃ i, x ∈ S.pieces i) ∨ ∃ j, x ∈ T.pieces j)
      (fun u hu ↦ Or.inl ⟨u, by rwa [disjointUnion_pieces_castAdd] at hu⟩)
      (fun v hv ↦ Or.inr ⟨v, by rwa [disjointUnion_pieces_natAdd] at hv⟩) k' hk'
  · rintro (⟨u, hu⟩ | ⟨v, hv⟩)
    · exact ⟨Fin.cast (disjointUnion_n S T hdisj).symm (Fin.castAdd T.n u),
        by rwa [disjointUnion_pieces_castAdd]⟩
    · exact ⟨Fin.cast (disjointUnion_n S T hdisj).symm (Fin.natAdd S.n v),
        by rwa [disjointUnion_pieces_natAdd]⟩

end SpacelikeSurface

/-- Affine action of the Poincaré group $\mathscr{P}$ on spacetime $\mathbb{R}^4$. -/
noncomputable def poincareAct (g : PoincareGroup) (x : Spacetime) : Spacetime :=
  (g.right : Spacetime → Spacetime) x + Multiplicative.toAdd g.left

theorem poincareAct_def (g : PoincareGroup) (x : Spacetime) :
    poincareAct g x = (g.right : Spacetime → Spacetime) x + Multiplicative.toAdd g.left := by rfl

@[simp] theorem poincareAct_one (x : Spacetime) : poincareAct 1 x = x := by
  simp [poincareAct_def]; rfl

theorem poincareAct_mul (g h : PoincareGroup) (x : Spacetime) :
    poincareAct (g * h) x = poincareAct g (poincareAct h x) := by
  simp only [poincareAct_def, SemidirectProduct.mul_right, SemidirectProduct.mul_left,
    lorentzGroup4_mul_apply, toAdd_mul, toAdd_lorentzMulAut]
  have hadd : (g.right : Spacetime → Spacetime)
      ((h.right : Spacetime → Spacetime) x + Multiplicative.toAdd h.left) =
      (g.right : Spacetime → Spacetime) ((h.right : Spacetime → Spacetime) x) +
        (g.right : Spacetime → Spacetime) (Multiplicative.toAdd h.left) :=
    (g.right : Spacetime ≃L[ℝ] Spacetime).map_add _ _
  rw [hadd]
  abel

/-- Action of `PoincareGroup` on `SpacelikeSurface`. -/
noncomputable instance instMulActionPoincareGroupSpacelikeSurface :
    MulAction PoincareGroup SpacelikeSurface where
  smul g S :=
    { n := S.n
      pieces := fun u ↦ (poincareAct g) '' S.pieces u
      frames := fun u ↦ g.right • S.frames u
      isRect := fun u ↦ by
        have himg : (poincareAct g) '' S.pieces u =
            (fun x ↦ (g.right : Spacetime → Spacetime) x +
              Multiplicative.toAdd g.left) '' S.pieces u := by
          ext y; simp [poincareAct_def]
        rw [himg]
        exact (S.isRect u).lorentz_add g.right (Multiplicative.toAdd g.left)
      pairwiseDisjoint := fun u v huv ↦ by
        refine (S.pairwiseDisjoint huv).image (fun x _ y _ hxy ↦ ?_)
          (Set.subset_univ _) (Set.subset_univ _)
        simpa [poincareAct_def] using hxy }
  one_smul S := by
    cases S with | mk n pieces frames isRect pd =>
    change ({ n := n
              pieces := fun u ↦ (poincareAct (1 : PoincareGroup)) '' pieces u
              frames := fun u ↦ (1 : PoincareGroup).right • frames u
              isRect := _
              pairwiseDisjoint := _ } : SpacelikeSurface) =
      { n := n, pieces := pieces, frames := frames, isRect := isRect, pairwiseDisjoint := pd }
    congr 1
    funext u; ext x; simp
  mul_smul g h S := by
    cases S with | mk n pieces frames isRect pd =>
    change ({ n := n
              pieces := fun u ↦ (poincareAct (g * h)) '' pieces u
              frames := fun u ↦ (g * h).right • frames u
              isRect := _
              pairwiseDisjoint := _ } : SpacelikeSurface) =
      { n := n
        pieces := fun u ↦ (poincareAct g) '' ((poincareAct h) '' pieces u)
        frames := fun u ↦ g.right • (h.right • frames u)
        isRect := _
        pairwiseDisjoint := _ }
    congr 1
    funext u; ext x
    simp [Set.mem_image, poincareAct_mul]

/-- Action of `InhomogeneousSL2C` on `SpacelikeSurface`. -/
noncomputable instance instMulActionInhomogeneousSL2CSpacelikeSurface :
    MulAction InhomogeneousSL2C SpacelikeSurface where
  smul g S :=
    { n := S.n
      pieces := fun u ↦ (fun x ↦ g • x) '' S.pieces u
      frames := fun u ↦ g.right • S.frames u
      isRect := fun u ↦ (S.isRect u).inhomSL2C g
      pairwiseDisjoint := fun u v huv ↦ by
        refine (S.pairwiseDisjoint huv).image (fun x _ y _ hxy ↦ ?_)
          (Set.subset_univ _) (Set.subset_univ _)
        simp only [inhomSL2C_smul_apply, add_left_inj] at hxy
        exact ((spinorToLorentz g.right : LorentzGroup4) :
          Spacetime ≃L[ℝ] Spacetime).injective hxy }
  one_smul S := by
    cases S with | mk n pieces frames isRect pd =>
    dsimp only [HSMul.hSMul, SMul.smul]
    congr 1
    · funext u; ext x
      simp only [Set.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        change (1 : InhomogeneousSL2C) • y ∈ pieces u
        rwa [one_smul]
      · intro hx
        exact ⟨x, hx, by change (1 : InhomogeneousSL2C) • x = x; exact one_smul InhomogeneousSL2C x⟩
    · funext u
      change (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) • frames u = frames u
      exact one_smul _ _
  mul_smul g h S := by
    cases S with | mk n pieces frames isRect pd =>
    dsimp only [HSMul.hSMul, SMul.smul]
    congr 1
    · funext u; ext x
      simp only [Set.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨h • y, ⟨y, hy, rfl⟩, ?_⟩
        change g • (h • y) = (g * h) • y
        exact (mul_smul g h y).symm
      · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨y, hy, ?_⟩
        change (g * h) • y = g • (h • y)
        exact mul_smul g h y
    · funext u; ext : 1
      · change ((spinorToLorentz (g.right * h.right) : LorentzGroup4) :
            Spacetime → Spacetime) (frames u).f₀ =
          ((spinorToLorentz g.right : LorentzGroup4) : Spacetime → Spacetime)
            (((spinorToLorentz h.right : LorentzGroup4) : Spacetime → Spacetime)
              (frames u).f₀)
        rw [map_mul, Subgroup.coe_mul, lorentzGroup4_mul_apply]
      · change ((spinorToLorentz (g.right * h.right) : LorentzGroup4) :
            Spacetime → Spacetime) (frames u).f₁ =
          ((spinorToLorentz g.right : LorentzGroup4) : Spacetime → Spacetime)
            (((spinorToLorentz h.right : LorentzGroup4) : Spacetime → Spacetime)
              (frames u).f₁)
        rw [map_mul, Subgroup.coe_mul, lorentzGroup4_mul_apply]

theorem poincare_smul_surface_n (g : PoincareGroup) (S : SpacelikeSurface) :
    (g • S).n = S.n := by rfl

theorem poincare_smul_surface_pieces (g : PoincareGroup) (S : SpacelikeSurface) (u : Fin S.n) :
    (g • S).pieces (Fin.cast (poincare_smul_surface_n g S).symm u) =
      poincareAct g '' S.pieces u := by rfl

theorem poincare_smul_surface_frames (g : PoincareGroup) (S : SpacelikeSurface) (u : Fin S.n) :
    (g • S).frames (Fin.cast (poincare_smul_surface_n g S).symm u) =
      g.right • S.frames u := by rfl

theorem inhomSL2C_smul_surface_n (g : InhomogeneousSL2C) (S : SpacelikeSurface) :
    (g • S).n = S.n := by rfl

theorem inhomSL2C_smul_surface_pieces (g : InhomogeneousSL2C) (S : SpacelikeSurface)
    (u : Fin S.n) :
    (g • S).pieces (Fin.cast (inhomSL2C_smul_surface_n g S).symm u) =
      (fun x ↦ g • x) '' S.pieces u := by rfl

theorem inhomSL2C_smul_surface_frames (g : InhomogeneousSL2C) (S : SpacelikeSurface)
    (u : Fin S.n) :
    (g • S).frames (Fin.cast (inhomSL2C_smul_surface_n g S).symm u) =
      g.right • S.frames u := by rfl

/-- Transformation law for `sliceCoord` under the Poincaré group action on `SpacelikeSurface`. -/
theorem poincare_smul_surface_sliceCoord (g : PoincareGroup) (S : SpacelikeSurface)
    (u : Fin S.n) :
    (g • S).sliceCoord (Fin.cast (poincare_smul_surface_n g S).symm u) =
      S.sliceCoord u + frameCoord (g.right • S.frames u) (Multiplicative.toAdd g.left) := by
  let x₀ := (S.isRect u).nonempty.some
  have hx₀ : x₀ ∈ S.pieces u := (S.isRect u).nonempty.some_mem
  have hmem : poincareAct g x₀ ∈
      (g • S).pieces (Fin.cast (poincare_smul_surface_n g S).symm u) := by
    rw [poincare_smul_surface_pieces]
    exact ⟨x₀, hx₀, rfl⟩
  rw [SpacelikeSurface.sliceCoord_eq_of_mem hmem, poincare_smul_surface_frames,
    poincareAct_def, frameCoord_add, frameCoord_lorentz_smul, SpacelikeSurface.sliceCoord_def]

/-- Transformation law for `sliceCoord` under the inhomogeneous $\mathrm{SL}(2, \mathbb{C})$
action on `SpacelikeSurface`. -/
theorem inhomSL2C_smul_surface_sliceCoord (g : InhomogeneousSL2C) (S : SpacelikeSurface)
    (u : Fin S.n) :
    (g • S).sliceCoord (Fin.cast (inhomSL2C_smul_surface_n g S).symm u) =
      S.sliceCoord u + frameCoord (g.right • S.frames u) (Multiplicative.toAdd g.left) := by
  let x₀ := (S.isRect u).nonempty.some
  have hx₀ : x₀ ∈ S.pieces u := (S.isRect u).nonempty.some_mem
  have hmem : g • x₀ ∈
      (g • S).pieces (Fin.cast (inhomSL2C_smul_surface_n g S).symm u) := by
    rw [inhomSL2C_smul_surface_pieces]
    exact ⟨x₀, hx₀, rfl⟩
  rw [SpacelikeSurface.sliceCoord_eq_of_mem hmem, inhomSL2C_smul_surface_frames,
    inhomSL2C_smul_apply, frameCoord_add]
  have hfc : frameCoord (g.right • S.frames u)
      (((spinorToLorentz g.right : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime) x₀) =
      S.sliceCoord u := by
    rw [SpacelikeSurface.sliceCoord_def]
    exact frameCoord_lorentz_smul
      ((spinorToLorentz g.right : RestrictedLorentzGroup4) : LorentzGroup4) (S.frames u) x₀
  rw [hfc]

theorem carrier_smul_poincare (g : PoincareGroup) (S : SpacelikeSurface) :
    (g • S).carrier = (poincareAct g) '' S.carrier := by
  ext x
  rw [SpacelikeSurface.carrier_def, SpacelikeSurface.carrier_def, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨u, hu⟩
    let u' : Fin S.n := Fin.cast (poincare_smul_surface_n g S) u
    have hcast : Fin.cast (poincare_smul_surface_n g S).symm u' = u := by ext; rfl
    have hu' : x ∈ (g • S).pieces (Fin.cast (poincare_smul_surface_n g S).symm u') := by
      rwa [hcast]
    rw [poincare_smul_surface_pieces] at hu'
    rcases hu' with ⟨y, hy, rfl⟩
    exact ⟨y, Set.mem_iUnion.mpr ⟨u', hy⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rw [Set.mem_iUnion] at hy
    rcases hy with ⟨u, hyu⟩
    refine ⟨Fin.cast (poincare_smul_surface_n g S).symm u, ?_⟩
    rw [poincare_smul_surface_pieces]
    exact ⟨y, hyu, rfl⟩

theorem carrier_smul_inhomSL2C (g : InhomogeneousSL2C) (S : SpacelikeSurface) :
    (g • S).carrier = (fun x ↦ g • x) '' S.carrier := by
  ext x
  rw [SpacelikeSurface.carrier_def, SpacelikeSurface.carrier_def, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨u, hu⟩
    let u' : Fin S.n := Fin.cast (inhomSL2C_smul_surface_n g S) u
    have hcast : Fin.cast (inhomSL2C_smul_surface_n g S).symm u' = u := by ext; rfl
    have hu' : x ∈ (g • S).pieces (Fin.cast (inhomSL2C_smul_surface_n g S).symm u') := by
      rwa [hcast]
    rw [inhomSL2C_smul_surface_pieces] at hu'
    rcases hu' with ⟨y, hy, rfl⟩
    exact ⟨y, Set.mem_iUnion.mpr ⟨u', hy⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rw [Set.mem_iUnion] at hy
    rcases hy with ⟨u, hyu⟩
    refine ⟨Fin.cast (inhomSL2C_smul_surface_n g S).symm u, ?_⟩
    rw [inhomSL2C_smul_surface_pieces]
    exact ⟨y, hyu, rfl⟩

/-! ### Multi-Piece Space-Like Surface Examples (`n = 2`) -/

/-- Concrete two-piece space-like surface with parallel disjoint unit squares in the
`stdFrame` slices `(0, 0)` and `(1, 0)`. -/
noncomputable def twoSliceUnitSurface : SpacelikeSurface :=
  SpacelikeSurface.ofPair stdFrame stdFrame
    (affineRectSet 0 (1 • e₂) (1 • e₃))
    (affineRectSet e₀ (1 • e₂) (1 • e₃))
    (by
      have h0 : IsCompactRectSet stdFrame (affineRectSet 0 (1 • e₂) (1 • e₃)) := by
        refine ⟨1, 0, 0, 1, 1, by simp, by simp, one_ne_zero, one_ne_zero,
          lorentzGroup4_one_apply e₀, lorentzGroup4_one_apply e₁, ?_⟩
        ext x
        simp only [Set.mem_image, lorentzGroup4_one_apply, add_zero, exists_eq_right, one_smul]
      exact h0.isSpacelikeRectSet)
    (by
      have h1 : IsCompactRectSet stdFrame (affineRectSet e₀ (1 • e₂) (1 • e₃)) := by
        refine ⟨1, 0, e₀, 1, 1, by simp, by simp, one_ne_zero, one_ne_zero,
          lorentzGroup4_one_apply e₀, lorentzGroup4_one_apply e₁, ?_⟩
        ext x
        simp only [Set.mem_image, lorentzGroup4_one_apply, mem_affineRectSet_iff, one_smul]
        constructor
        · rintro ⟨s, hs, t, ht, rfl⟩
          exact ⟨0 + s • e₂ + t • e₃, ⟨s, hs, t, ht, rfl⟩, by abel⟩
        · rintro ⟨y, ⟨s, hs, t, ht, rfl⟩, rfl⟩
          exact ⟨s, hs, t, ht, by abel⟩
      exact h1.isSpacelikeRectSet)
    (by
      rw [Set.disjoint_left]
      intro x hx₀ hx₁
      rw [mem_affineRectSet_iff] at hx₀ hx₁
      rcases hx₀ with ⟨s₀, _, t₀, _, rfl⟩
      rcases hx₁ with ⟨s₁, _, t₁, _, h⟩
      have hc := congrArg (fun v : Spacetime ↦ v 0) h
      simp at hc)

/-- Component count of `twoSliceUnitSurface`. -/
theorem twoSliceUnitSurface_n : twoSliceUnitSurface.n = 2 := by rfl

/-- Every component of `twoSliceUnitSurface` carries the standard frame `stdFrame`. -/
theorem twoSliceUnitSurface_frames (u : Fin twoSliceUnitSurface.n) :
    twoSliceUnitSurface.frames u = stdFrame := by
  have h : ∀ k : Fin 2, twoSliceUnitSurface.frames (Fin.cast twoSliceUnitSurface_n.symm k) =
      stdFrame := fun k ↦ by fin_cases k <;> rfl
  simpa using h (Fin.cast twoSliceUnitSurface_n u)

/-- First rectangular piece of `twoSliceUnitSurface`. -/
theorem twoSliceUnitSurface_pieces_zero :
    twoSliceUnitSurface.pieces (Fin.cast twoSliceUnitSurface_n.symm 0) =
      affineRectSet 0 (1 • e₂) (1 • e₃) := by rfl

/-- Second rectangular piece of `twoSliceUnitSurface`. -/
theorem twoSliceUnitSurface_pieces_one :
    twoSliceUnitSurface.pieces (Fin.cast twoSliceUnitSurface_n.symm 1) =
      affineRectSet e₀ (1 • e₂) (1 • e₃) := by rfl

/-- Concrete two-piece space-like surface with distinct Lorentz frames `stdFrame` and
`(boostX3 1 : LorentzGroup4) • stdFrame`. -/
noncomputable def twoFrameSurface : SpacelikeSurface :=
  SpacelikeSurface.ofPair stdFrame ((boostX3 (1 : ℝ) : LorentzGroup4) • stdFrame)
    (affineRectSet 0 (1 • e₂) (1 • e₃))
    ((fun x ↦ ((boostX3 (1 : ℝ) : LorentzGroup4) : Spacetime → Spacetime) x + (2 • e₀)) ''
      affineRectSet 0 (2 • e₂) (1 • e₃))
    (by
      have h0 : IsCompactRectSet stdFrame (affineRectSet 0 (1 • e₂) (1 • e₃)) := by
        refine ⟨1, 0, 0, 1, 1, by simp, by simp, one_ne_zero, one_ne_zero,
          lorentzGroup4_one_apply e₀, lorentzGroup4_one_apply e₁, ?_⟩
        ext x
        simp only [Set.mem_image, lorentzGroup4_one_apply, add_zero, exists_eq_right, one_smul]
      exact h0.isSpacelikeRectSet)
    (by
      have hbase : IsCompactRectSet stdFrame (affineRectSet 0 (2 • e₂) (1 • e₃)) := by
        refine ⟨1, 0, 0, 2, 1, by simp, by simp, two_ne_zero, one_ne_zero,
          lorentzGroup4_one_apply e₀, lorentzGroup4_one_apply e₁, ?_⟩
        have h2 : (2 : ℝ) • e₂ = (2 : ℕ) • e₂ := by
          rw [← Nat.cast_smul_eq_nsmul ℝ 2 e₂]; norm_num
        ext x
        simp only [Set.mem_image, lorentzGroup4_one_apply, add_zero, exists_eq_right, one_smul, h2]
      exact hbase.isSpacelikeRectSet.lorentz_add (boostX3 (1 : ℝ) : LorentzGroup4) (2 • e₀))
    (by
      rw [Set.disjoint_left]
      rintro x hx₀ ⟨y, hy, hxy⟩
      rw [mem_affineRectSet_iff] at hx₀ hy
      rcases hx₀ with ⟨s₀, _, t₀, _, rfl⟩
      rcases hy with ⟨s₁, _, t₁, ⟨ht₁0, _⟩, rfl⟩
      have h0 := congrArg (fun v : Spacetime ↦ v 0) hxy
      have hlhs : (((boostX3 (1 : ℝ) : LorentzGroup4) : Spacetime → Spacetime)
          (0 + s₁ • (2 • e₂) + t₁ • (1 • e₃)) + 2 • e₀) 0 = Real.sinh 1 * t₁ + 2 := by
        change ((boostX3 (1 : ℝ) : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime)
          (0 + s₁ • (2 • e₂) + t₁ • (1 • e₃)) 0 + (2 • e₀) 0 = _
        rw [boostX3_apply]
        simp
      have hrhs : ((0 : Spacetime) + s₀ • (1 • e₂) + t₀ • (1 • e₃)) 0 = 0 := by simp
      rw [hlhs, hrhs] at h0
      have hsinh : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
      linarith [mul_nonneg hsinh.le ht₁0])

/-- Component count of `twoFrameSurface`. -/
theorem twoFrameSurface_n : twoFrameSurface.n = 2 := by rfl

/-- First rectangular piece of `twoFrameSurface`. -/
theorem twoFrameSurface_pieces_zero :
    twoFrameSurface.pieces (Fin.cast twoFrameSurface_n.symm 0) =
      affineRectSet 0 (1 • e₂) (1 • e₃) := by rfl

/-- Second rectangular piece of `twoFrameSurface`. -/
theorem twoFrameSurface_pieces_one :
    twoFrameSurface.pieces (Fin.cast twoFrameSurface_n.symm 1) =
      (fun x ↦ ((boostX3 (1 : ℝ) : LorentzGroup4) : Spacetime → Spacetime) x + (2 • e₀)) ''
        affineRectSet 0 (2 • e₂) (1 • e₃) := by rfl

/-- First frame of `twoFrameSurface`. -/
theorem twoFrameSurface_frames_zero :
    twoFrameSurface.frames (Fin.cast twoFrameSurface_n.symm 0) = stdFrame := by rfl

/-- Second frame of `twoFrameSurface`. -/
theorem twoFrameSurface_frames_one :
    twoFrameSurface.frames (Fin.cast twoFrameSurface_n.symm 1) =
      (boostX3 (1 : ℝ) : LorentzGroup4) • stdFrame := by rfl

/-- The two components of `twoFrameSurface` have distinct Lorentz frames. -/
theorem twoFrameSurface_frames_ne :
    twoFrameSurface.frames (Fin.cast twoFrameSurface_n.symm 0) ≠
      twoFrameSurface.frames (Fin.cast twoFrameSurface_n.symm 1) := by
  intro h
  have h3 := congrArg (fun F : SpacelikeFrame ↦ F.f₀ 3) h
  rw [twoFrameSurface_frames_zero, twoFrameSurface_frames_one] at h3
  change e₀ 3 = ((boostX3 (1 : ℝ) : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime) e₀ 3 at h3
  rw [boostX3_apply] at h3
  simp only [e₀_apply, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero,
    Matrix.cons_val_three] at h3
  exact (Real.sinh_pos_iff.mpr one_pos).ne h3

end Papers.arxiv_2303_00156
