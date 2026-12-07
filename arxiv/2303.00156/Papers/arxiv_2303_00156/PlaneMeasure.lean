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

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2303_00156.SpacelikeSurfaces

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.FinCases

/-!
# Intrinsic Plane Slice Measure and Integration on Space-Like Surfaces

Formalizes the canonical slice embedding $\mathbb{R}^2 \hookrightarrow \mathbb{R}^4$, the
intrinsic two-dimensional Lebesgue slice measure `planeMeasure F c` on each affine slice
`affineSlice F c`, Lorentz-representation independence, affine Poincaré pushforward equivariance,
exact measures of compact and partial-boundary space-like rectangles, null-measure results for
disjoint slices and lower-dimensional affine intersections, and change-of-variables integration
formulas from Section 3 of Adrian P. C. Lim, *An unitary representation of inhomogeneous
$\mathrm{SL}(2, \mathbb{C})$ using surfaces in $\mathbb{R}^4$* (`arXiv:2303.00156v4`), under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_00156

open MeasureTheory
open scoped ENNReal

/-! ### Canonical Slice Embedding and Plane Measure -/

/-- Slice parametrization $\mathbb{R}^2 \to \mathbb{R}^4$ associated with a Lorentz
representative $\Lambda$ at frame coordinates $c = (c^0, c^1)$. -/
noncomputable def sliceEmbeddingOf (Λ : LorentzGroup4) (c : ℝ × ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) : Spacetime :=
  (Λ : Spacetime → Spacetime) (c.1 • e₀ + c.2 • e₁ + u 0 • e₂ + u 1 • e₃)

theorem sliceEmbeddingOf_def (Λ : LorentzGroup4) (c : ℝ × ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    sliceEmbeddingOf Λ c u =
      (Λ : Spacetime → Spacetime) (c.1 • e₀ + c.2 • e₁ + u 0 • e₂ + u 1 • e₃) := by rfl

theorem continuous_sliceEmbeddingOf (Λ : LorentzGroup4) (c : ℝ × ℝ) :
    Continuous (sliceEmbeddingOf Λ c) := by
  have h : (sliceEmbeddingOf Λ c) = fun u ↦ (Λ : Spacetime ≃L[ℝ] Spacetime)
      (c.1 • e₀ + c.2 • e₁ + u 0 • e₂ + u 1 • e₃) := rfl
  rw [h]
  exact (Λ : Spacetime ≃L[ℝ] Spacetime).continuous.comp
    ((continuous_const.add ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).smul continuous_const)).add
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).smul continuous_const))

theorem measurable_sliceEmbeddingOf (Λ : LorentzGroup4) (c : ℝ × ℝ) :
    Measurable (sliceEmbeddingOf Λ c) :=
  (continuous_sliceEmbeddingOf Λ c).measurable

theorem isClosedEmbedding_sliceEmbeddingOf (Λ : LorentzGroup4) (c : ℝ × ℝ) :
    Topology.IsClosedEmbedding (sliceEmbeddingOf Λ c) := by
  let L : Spacetime ≃L[ℝ] Spacetime := ((Λ⁻¹ : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime)
  let proj : Spacetime → EuclideanSpace ℝ (Fin 2) := fun x ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![L x 2, L x 3]
  have hcont_proj : Continuous proj := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2).comp L.continuous
    · exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 3).comp L.continuous
  have hleft : Function.LeftInverse proj (sliceEmbeddingOf Λ c) := by
    intro u
    have hL : L (sliceEmbeddingOf Λ c u) = c.1 • e₀ + c.2 • e₁ + u 0 • e₂ + u 1 • e₃ := by
      change ((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime)
        ((Λ : Spacetime → Spacetime) (c.1 • e₀ + c.2 • e₁ + u 0 • e₂ + u 1 • e₃)) = _
      rw [← lorentzGroup4_mul_apply, inv_mul_cancel, lorentzGroup4_one_apply]
    ext i
    dsimp [proj]
    change ((EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![L (sliceEmbeddingOf Λ c u) 2, L (sliceEmbeddingOf Λ c u) 3]) i = u i
    rw [hL]
    fin_cases i <;> simp
  have hemb : Topology.IsEmbedding (sliceEmbeddingOf Λ c) :=
    Topology.IsEmbedding.of_leftInverse hleft hcont_proj (continuous_sliceEmbeddingOf Λ c)
  have hrange : Set.range (sliceEmbeddingOf Λ c) = { x | sliceEmbeddingOf Λ c (proj x) = x } := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact congrArg (sliceEmbeddingOf Λ c) (hleft u)
    · intro hx
      exact ⟨proj x, hx⟩
  have hclosed : IsClosed (Set.range (sliceEmbeddingOf Λ c)) := by
    rw [hrange]
    exact isClosed_eq ((continuous_sliceEmbeddingOf Λ c).comp hcont_proj) continuous_id
  exact ⟨hemb, hclosed⟩

theorem measurableEmbedding_sliceEmbeddingOf (Λ : LorentzGroup4) (c : ℝ × ℝ) :
    MeasurableEmbedding (sliceEmbeddingOf Λ c) :=
  (isClosedEmbedding_sliceEmbeddingOf Λ c).measurableEmbedding

private theorem inv_lorentz_coord01 {Λ : LorentzGroup4} {F : SpacelikeFrame}
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁) (a : Spacetime) :
    (((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime) a) 0 = (frameCoord F a).1 ∧
      (((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime) a) 1 = (frameCoord F a).2 := by
  set d := ((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime) a
  have hd0 : -minkowskiInner e₀ d = -minkowskiInner F.f₀ a := by
    rw [← lorentzGroup4_map_minkowskiInner Λ⁻¹ F.f₀ a, lorentz_inv_apply_eq h₀]
  have hd1 : minkowskiInner e₁ d = minkowskiInner F.f₁ a := by
    rw [← lorentzGroup4_map_minkowskiInner Λ⁻¹ F.f₁ a, lorentz_inv_apply_eq h₁]
  have hd0' : d 0 = -minkowskiInner e₀ d := by simp [minkowskiInner_def]
  have hd1' : d 1 = minkowskiInner e₁ d := by simp [minkowskiInner_def]
  rw [hd0', hd1', hd0, hd1, frameCoord_def]
  exact ⟨rfl, rfl⟩

theorem frameCoord_sliceEmbeddingOf {Λ : LorentzGroup4} {F : SpacelikeFrame}
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁)
    (c : ℝ × ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    frameCoord F (sliceEmbeddingOf Λ c u) = c := by
  rw [sliceEmbeddingOf_def, frameCoord_def, ← h₀, ← h₁, lorentzGroup4_map_minkowskiInner,
    lorentzGroup4_map_minkowskiInner]
  ext <;> simp [minkowskiInner_def]

theorem range_sliceEmbeddingOf {Λ : LorentzGroup4} {F : SpacelikeFrame}
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁) (c : ℝ × ℝ) :
    Set.range (sliceEmbeddingOf Λ c) = affineSlice F c := by
  ext x
  rw [Set.mem_range, mem_affineSlice_iff]
  constructor
  · rintro ⟨u, rfl⟩; exact frameCoord_sliceEmbeddingOf h₀ h₁ c u
  · intro hx
    set y := ((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime) x
    have hy01 : y 0 = c.1 ∧ y 1 = c.2 := by
      have hyc := inv_lorentz_coord01 h₀ h₁ x
      rwa [hx] at hyc
    refine ⟨WithLp.toLp 2 ![y 2, y 3], ?_⟩
    rw [sliceEmbeddingOf_def]
    have hsum : c.1 • e₀ + c.2 • e₁ + (WithLp.toLp 2 ![y 2, y 3]) 0 • e₂ +
        (WithLp.toLp 2 ![y 2, y 3]) 1 • e₃ = y := by
      ext i; fin_cases i <;> simp [hy01.1, hy01.2]
    rw [hsum]
    change (Λ : Spacetime → Spacetime) (((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime) x) = x
    rw [← lorentzGroup4_mul_apply, mul_inv_cancel, lorentzGroup4_one_apply]

/-- Canonical slice parametrization $\mathbb{R}^2 \to \mathbb{R}^4$ for frame $F$ at slice
coordinate $c$. -/
noncomputable def sliceEmbedding (F : SpacelikeFrame) (c : ℝ × ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) : Spacetime :=
  sliceEmbeddingOf F.exists_lorentz.choose c u

theorem sliceEmbedding_def (F : SpacelikeFrame) (c : ℝ × ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    sliceEmbedding F c u = sliceEmbeddingOf F.exists_lorentz.choose c u := by rfl

theorem continuous_sliceEmbedding (F : SpacelikeFrame) (c : ℝ × ℝ) :
    Continuous (sliceEmbedding F c) :=
  continuous_sliceEmbeddingOf F.exists_lorentz.choose c

theorem measurable_sliceEmbedding (F : SpacelikeFrame) (c : ℝ × ℝ) :
    Measurable (sliceEmbedding F c) :=
  (continuous_sliceEmbedding F c).measurable

theorem measurableEmbedding_sliceEmbedding (F : SpacelikeFrame) (c : ℝ × ℝ) :
    MeasurableEmbedding (sliceEmbedding F c) :=
  measurableEmbedding_sliceEmbeddingOf F.exists_lorentz.choose c

theorem frameCoord_sliceEmbedding (F : SpacelikeFrame) (c : ℝ × ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) : frameCoord F (sliceEmbedding F c u) = c :=
  frameCoord_sliceEmbeddingOf F.exists_lorentz.choose_spec.1
    F.exists_lorentz.choose_spec.2 c u

theorem range_sliceEmbedding (F : SpacelikeFrame) (c : ℝ × ℝ) :
    Set.range (sliceEmbedding F c) = affineSlice F c :=
  range_sliceEmbeddingOf F.exists_lorentz.choose_spec.1
    F.exists_lorentz.choose_spec.2 c

/-- Intrinsic two-dimensional Lebesgue slice measure on `affineSlice F c` obtained by pushing
forward `volume` on $\mathbb{R}^2$ along `sliceEmbedding F c`. -/
noncomputable def planeMeasure (F : SpacelikeFrame) (c : ℝ × ℝ) : Measure Spacetime :=
  Measure.map (sliceEmbedding F c) volume

theorem planeMeasure_def (F : SpacelikeFrame) (c : ℝ × ℝ) :
    planeMeasure F c = Measure.map (sliceEmbedding F c) volume := by rfl

private noncomputable def orthogonalOn23 (Ω : LorentzGroup4)
    (h₀ : (Ω : Spacetime → Spacetime) e₀ = e₀)
    (h₁ : (Ω : Spacetime → Spacetime) e₁ = e₁) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let lift : EuclideanSpace ℝ (Fin 2) → Spacetime := fun u ↦ u 0 • e₂ + u 1 • e₃
  let proj : Spacetime → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2 ![x 2, x 3]
  have hzero01 (Γ : LorentzGroup4) (hg₀ : (Γ : Spacetime → Spacetime) e₀ = e₀)
      (hg₁ : (Γ : Spacetime → Spacetime) e₁ = e₁) (u : EuclideanSpace ℝ (Fin 2)) :
      (Γ : Spacetime → Spacetime) (lift u) 0 = 0 ∧
        (Γ : Spacetime → Spacetime) (lift u) 1 = 0 := by
    have he0 : minkowskiInner e₀ ((Γ : Spacetime → Spacetime) (lift u)) = 0 := by
      rw [← hg₀, lorentzGroup4_map_minkowskiInner]; simp [lift, minkowskiInner_def]
    have he1 : minkowskiInner e₁ ((Γ : Spacetime → Spacetime) (lift u)) = 0 := by
      rw [← hg₁, lorentzGroup4_map_minkowskiInner]; simp [lift, minkowskiInner_def]
    have hx0 : ((Γ : Spacetime → Spacetime) (lift u)) 0 =
        -minkowskiInner e₀ ((Γ : Spacetime → Spacetime) (lift u)) := by
      simp [minkowskiInner_def]
    have hx1 : ((Γ : Spacetime → Spacetime) (lift u)) 1 =
        minkowskiInner e₁ ((Γ : Spacetime → Spacetime) (lift u)) := by
      simp [minkowskiInner_def]
    exact ⟨by rw [hx0, he0, neg_zero], by rw [hx1, he1]⟩
  have hinv₀ : ((Ω⁻¹ : LorentzGroup4) : Spacetime → Spacetime) e₀ = e₀ :=
    lorentz_inv_apply_eq h₀
  have hinv₁ : ((Ω⁻¹ : LorentzGroup4) : Spacetime → Spacetime) e₁ = e₁ :=
    lorentz_inv_apply_eq h₁
  { toFun := fun u ↦ proj ((Ω : Spacetime → Spacetime) (lift u))
    invFun := fun u ↦ proj (((Ω⁻¹ : LorentzGroup4) : Spacetime → Spacetime) (lift u))
    map_add' := fun u v ↦ by
      have hl : lift (u + v) = lift u + lift v := by
        ext i; fin_cases i <;> simp [lift]
      have hadd : (Ω : Spacetime → Spacetime) (lift u + lift v) =
          (Ω : Spacetime → Spacetime) (lift u) + (Ω : Spacetime → Spacetime) (lift v) :=
        (Ω : Spacetime ≃L[ℝ] Spacetime).map_add _ _
      rw [hl, hadd]
      ext i; fin_cases i <;> simp [proj]
    map_smul' := fun r u ↦ by
      have hl : lift (r • u) = r • lift u := by
        ext i; fin_cases i <;> simp [lift]
      have hsm : (Ω : Spacetime → Spacetime) (r • lift u) =
          r • (Ω : Spacetime → Spacetime) (lift u) :=
        (Ω : Spacetime ≃L[ℝ] Spacetime).map_smul _ _
      rw [hl, hsm]
      ext i; fin_cases i <;> simp [proj]
    left_inv := fun u ↦ by
      have hz := hzero01 Ω h₀ h₁ u
      have hl : lift (proj ((Ω : Spacetime → Spacetime) (lift u))) =
          (Ω : Spacetime → Spacetime) (lift u) := by
        ext i; fin_cases i
        · conv_lhs => simp [lift, proj]
          exact hz.1.symm
        · conv_lhs => simp [lift, proj]
          exact hz.2.symm
        · simp [lift, proj]
        · simp [lift, proj]
      ext i
      change (proj (((Ω⁻¹ : LorentzGroup4) : Spacetime → Spacetime)
        (lift (proj ((Ω : Spacetime → Spacetime) (lift u)))))) i = u i
      rw [hl, ← lorentzGroup4_mul_apply, inv_mul_cancel, lorentzGroup4_one_apply]
      fin_cases i <;> simp [proj, lift]
    right_inv := fun u ↦ by
      have hz := hzero01 Ω⁻¹ hinv₀ hinv₁ u
      have hl : lift (proj (((Ω⁻¹ : LorentzGroup4) : Spacetime → Spacetime) (lift u))) =
          ((Ω⁻¹ : LorentzGroup4) : Spacetime → Spacetime) (lift u) := by
        ext i; fin_cases i
        · conv_lhs => simp [lift, proj]
          exact hz.1.symm
        · conv_lhs => simp [lift, proj]
          exact hz.2.symm
        · simp [lift, proj]
        · simp [lift, proj]
      ext i
      change (proj ((Ω : Spacetime → Spacetime)
        (lift (proj (((Ω⁻¹ : LorentzGroup4) : Spacetime → Spacetime) (lift u)))))) i = u i
      rw [hl, ← lorentzGroup4_mul_apply, mul_inv_cancel, lorentzGroup4_one_apply]
      fin_cases i <;> simp [proj, lift]
    norm_map' := fun u ↦ by
      have hz := hzero01 Ω h₀ h₁ u
      have hsq : ‖proj ((Ω : Spacetime → Spacetime) (lift u))‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [normSq_fin2, normSq_fin2]
        have hmink := lorentzGroup4_map_minkowskiInner Ω (lift u) (lift u)
        rw [minkowskiInner_self_eq, minkowskiInner_self_eq, normSq_spatialPart,
          normSq_spatialPart] at hmink
        have hx0 : ((Ω : Spacetime → Spacetime) (lift u)) 0 = 0 := hz.1
        have hx1 : ((Ω : Spacetime → Spacetime) (lift u)) 1 = 0 := hz.2
        have hl0 : (lift u) 0 = 0 := by simp [lift]
        have hl1 : (lift u) 1 = 0 := by simp [lift]
        have hl2 : (lift u) 2 = u 0 := by simp [lift]
        have hl3 : (lift u) 3 = u 1 := by simp [lift]
        rw [hx0, hx1, hl0, hl1, hl2, hl3] at hmink
        have hp0 : (proj ((Ω : Spacetime → Spacetime) (lift u))) 0 =
            ((Ω : Spacetime → Spacetime) (lift u)) 2 := rfl
        have hp1 : (proj ((Ω : Spacetime → Spacetime) (lift u))) 1 =
            ((Ω : Spacetime → Spacetime) (lift u)) 3 := rfl
        rw [hp0, hp1]
        linarith
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- Independence of `planeMeasure` from the choice of Lorentz representative $\Lambda$ mapping
$(e_0, e_1)$ to $(F.\hat{f}_0, F.\hat{f}_1)$. -/
theorem planeMeasure_eq_map_of_lorentz (F : SpacelikeFrame) (c : ℝ × ℝ) (Λ : LorentzGroup4)
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁) :
    planeMeasure F c = Measure.map (sliceEmbeddingOf Λ c) volume := by
  let Λ₀ := F.exists_lorentz.choose
  have h₀' : (Λ₀ : Spacetime → Spacetime) e₀ = F.f₀ := F.exists_lorentz.choose_spec.1
  have h₁' : (Λ₀ : Spacetime → Spacetime) e₁ = F.f₁ := F.exists_lorentz.choose_spec.2
  let Ω := Λ₀⁻¹ * Λ
  have hΩ₀ : (Ω : Spacetime → Spacetime) e₀ = e₀ := by
    rw [lorentzGroup4_mul_apply, h₀, lorentz_inv_apply_eq h₀']
  have hΩ₁ : (Ω : Spacetime → Spacetime) e₁ = e₁ := by
    rw [lorentzGroup4_mul_apply, h₁, lorentz_inv_apply_eq h₁']
  let U := orthogonalOn23 Ω hΩ₀ hΩ₁
  have hcomp : sliceEmbeddingOf Λ c = sliceEmbeddingOf Λ₀ c ∘ U := by
    funext u
    have hz : ((Ω : Spacetime → Spacetime) (u 0 • e₂ + u 1 • e₃)) 0 = 0 ∧
        ((Ω : Spacetime → Spacetime) (u 0 • e₂ + u 1 • e₃)) 1 = 0 := by
      have he0 : minkowskiInner e₀ ((Ω : Spacetime → Spacetime) (u 0 • e₂ + u 1 • e₃)) = 0 := by
        rw [← hΩ₀, lorentzGroup4_map_minkowskiInner]; simp [minkowskiInner_def]
      have he1 : minkowskiInner e₁ ((Ω : Spacetime → Spacetime) (u 0 • e₂ + u 1 • e₃)) = 0 := by
        rw [← hΩ₁, lorentzGroup4_map_minkowskiInner]; simp [minkowskiInner_def]
      have hx0 : ((Ω : Spacetime → Spacetime) (u 0 • e₂ + u 1 • e₃)) 0 =
          -minkowskiInner e₀ ((Ω : Spacetime → Spacetime) (u 0 • e₂ + u 1 • e₃)) := by
        simp [minkowskiInner_def]
      have hx1 : ((Ω : Spacetime → Spacetime) (u 0 • e₂ + u 1 • e₃)) 1 =
          minkowskiInner e₁ ((Ω : Spacetime → Spacetime) (u 0 • e₂ + u 1 • e₃)) := by
        simp [minkowskiInner_def]
      exact ⟨by rw [hx0, he0, neg_zero], by rw [hx1, he1]⟩
    have hU : U u 0 • e₂ + U u 1 • e₃ = (Ω : Spacetime → Spacetime) (u 0 • e₂ + u 1 • e₃) := by
      have hU0 : U u 0 = ((Ω : Spacetime → Spacetime) (u 0 • e₂ + u 1 • e₃)) 2 := rfl
      have hU1 : U u 1 = ((Ω : Spacetime → Spacetime) (u 0 • e₂ + u 1 • e₃)) 3 := rfl
      rw [hU0, hU1]
      ext i; fin_cases i
      · conv_lhs => simp
        exact hz.1.symm
      · conv_lhs => simp
        exact hz.2.symm
      · simp
      · simp
    have hΩfull : c.1 • e₀ + c.2 • e₁ + (Ω : Spacetime → Spacetime) (u 0 • e₂ + u 1 • e₃) =
        (Ω : Spacetime → Spacetime) (c.1 • e₀ + c.2 • e₁ + u 0 • e₂ + u 1 • e₃) := by
      have hadd := (Ω : Spacetime ≃L[ℝ] Spacetime).map_add (c.1 • e₀ + c.2 • e₁)
        (u 0 • e₂ + u 1 • e₃)
      have hadd' := (Ω : Spacetime ≃L[ℝ] Spacetime).map_add (c.1 • e₀) (c.2 • e₁)
      have hs0 := (Ω : Spacetime ≃L[ℝ] Spacetime).map_smul c.1 e₀
      have hs1 := (Ω : Spacetime ≃L[ℝ] Spacetime).map_smul c.2 e₁
      change c.1 • e₀ + c.2 • e₁ + (Ω : Spacetime ≃L[ℝ] Spacetime) (u 0 • e₂ + u 1 • e₃) =
        (Ω : Spacetime ≃L[ℝ] Spacetime) (c.1 • e₀ + c.2 • e₁ + u 0 • e₂ + u 1 • e₃)
      rw [add_assoc (c.1 • e₀ + c.2 • e₁), hadd, hadd', hs0, hs1]
      change c.1 • e₀ + c.2 • e₁ + _ =
        c.1 • (Ω : Spacetime → Spacetime) e₀ + c.2 • (Ω : Spacetime → Spacetime) e₁ + _
      rw [hΩ₀, hΩ₁]
    rw [Function.comp_apply]
    conv_rhs => rw [sliceEmbeddingOf_def, add_assoc (c.1 • e₀ + c.2 • e₁), hU, hΩfull]
    rw [sliceEmbeddingOf_def, ← lorentzGroup4_mul_apply]
    simp [Ω, ← mul_assoc]
  have hslice_eq : sliceEmbedding F c = sliceEmbeddingOf Λ₀ c := rfl
  rw [planeMeasure_def, hslice_eq, hcomp,
    ← Measure.map_map (measurable_sliceEmbeddingOf Λ₀ c) U.continuous.measurable,
    U.measurePreserving.map_eq]

/-- Pushforward equivariance of `planeMeasure` under affine Poincaré transformations
$x \mapsto \Gamma x + a$. -/
theorem planeMeasure_map_lorentz_add (Γ : LorentzGroup4) (a : Spacetime)
    (F : SpacelikeFrame) (c : ℝ × ℝ) :
    Measure.map (fun x ↦ (Γ : Spacetime → Spacetime) x + a) (planeMeasure F c) =
      planeMeasure (Γ • F) (c + frameCoord (Γ • F) a) := by
  let Λ := F.exists_lorentz.choose
  have h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀ := F.exists_lorentz.choose_spec.1
  have h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁ := F.exists_lorentz.choose_spec.2
  let Λ' := Γ * Λ
  have h₀' : (Λ' : Spacetime → Spacetime) e₀ = (Γ • F).f₀ := by
    rw [lorentzGroup4_mul_apply, h₀, lorentz_smul_frame_f₀]
  have h₁' : (Λ' : Spacetime → Spacetime) e₁ = (Γ • F).f₁ := by
    rw [lorentzGroup4_mul_apply, h₁, lorentz_smul_frame_f₁]
  set b := ((Λ'⁻¹ : LorentzGroup4) : Spacetime → Spacetime) a
  have hb01 : b 0 = (frameCoord (Γ • F) a).1 ∧ b 1 = (frameCoord (Γ • F) a).2 :=
    inv_lorentz_coord01 h₀' h₁' a
  let t₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![b 2, b 3]
  have hb_eq : b = (frameCoord (Γ • F) a).1 • e₀ + (frameCoord (Γ • F) a).2 • e₁ +
      t₀ 0 • e₂ + t₀ 1 • e₃ := by
    ext i; fin_cases i <;> simp [t₀, hb01.1, hb01.2]
  have hcomp : (fun x ↦ (Γ : Spacetime → Spacetime) x + a) ∘ sliceEmbedding F c =
      sliceEmbeddingOf Λ' (c + frameCoord (Γ • F) a) ∘ (· + t₀) := by
    funext u
    change (Γ : Spacetime → Spacetime) (sliceEmbeddingOf Λ c u) + a =
      sliceEmbeddingOf Λ' (c + frameCoord (Γ • F) a) (u + t₀)
    have ha_eq : a = (Λ' : Spacetime → Spacetime) b := by
      change a = (Λ' : Spacetime → Spacetime)
        (((Λ'⁻¹ : LorentzGroup4) : Spacetime → Spacetime) a)
      rw [← lorentzGroup4_mul_apply, mul_inv_cancel, lorentzGroup4_one_apply]
    rw [sliceEmbeddingOf_def, sliceEmbeddingOf_def, ← lorentzGroup4_mul_apply]
    conv_lhs => rw [ha_eq, hb_eq]
    have hadd := (Λ' : Spacetime ≃L[ℝ] Spacetime).map_add
      (c.1 • e₀ + c.2 • e₁ + u 0 • e₂ + u 1 • e₃)
      ((frameCoord (Γ • F) a).1 • e₀ + (frameCoord (Γ • F) a).2 • e₁ +
        t₀ 0 • e₂ + t₀ 1 • e₃)
    change (Λ' : Spacetime ≃L[ℝ] Spacetime) _ + (Λ' : Spacetime ≃L[ℝ] Spacetime) _ =
      (Λ' : Spacetime ≃L[ℝ] Spacetime) _
    rw [← hadd]
    congr 1
    simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply]
    module
  have hmeas_aff : Measurable (fun x ↦ (Γ : Spacetime → Spacetime) x + a) :=
    ((Γ : Spacetime ≃L[ℝ] Spacetime).continuous.add continuous_const).measurable
  rw [planeMeasure_def, Measure.map_map hmeas_aff (measurable_sliceEmbedding F c), hcomp,
    ← Measure.map_map (measurable_sliceEmbeddingOf Λ' _) (measurable_add_const t₀),
    (measurePreserving_add_right volume t₀).map_eq,
    planeMeasure_eq_map_of_lorentz (Γ • F) (c + frameCoord (Γ • F) a) Λ' h₀' h₁']

/-! ### Null Sets, Finrank Criterion, and Rectangle Measures -/

theorem planeMeasure_compl_affineSlice (F : SpacelikeFrame) (c : ℝ × ℝ) :
    planeMeasure F c (affineSlice F c)ᶜ = 0 := by
  have hmeas : MeasurableSet (affineSlice F c)ᶜ := (measurableSet_affineSlice F c).compl
  rw [planeMeasure_def, Measure.map_apply (measurable_sliceEmbedding F c) hmeas]
  have hempty : sliceEmbedding F c ⁻¹' (affineSlice F c)ᶜ = ∅ := by
    ext u
    rw [Set.mem_preimage, Set.mem_compl_iff, mem_affineSlice_iff, frameCoord_sliceEmbedding]
    simp
  rw [hempty, measure_empty]

theorem planeMeasure_eq_zero_of_disjoint_affineSlice {F : SpacelikeFrame} {c : ℝ × ℝ}
    {S : Set Spacetime} (hdisj : Disjoint S (affineSlice F c)) :
    planeMeasure F c S = 0 :=
  measure_mono_null hdisj.subset_compl_right (planeMeasure_compl_affineSlice F c)

theorem planeMeasure_eq_zero_of_ne {F : SpacelikeFrame} {c₁ c₂ : ℝ × ℝ} (hc : c₁ ≠ c₂)
    {S : Set Spacetime} (hS : S ⊆ affineSlice F c₁) :
    planeMeasure F c₂ S = 0 :=
  planeMeasure_eq_zero_of_disjoint_affineSlice ((disjoint_affineSlice_of_ne hc).mono_left hS)

theorem planeMeasure_inter_ne_slice {F₁ F₂ : SpacelikeFrame} (hF : F₁ = F₂)
    {c₁ c₂ : ℝ × ℝ} (hc : c₁ ≠ c₂) {S₁ S₂ : Set Spacetime}
    (h₁ : S₁ ⊆ affineSlice F₁ c₁) (h₂ : S₂ ⊆ affineSlice F₂ c₂) :
    S₁ ∩ S₂ = ∅ := by
  subst hF
  exact (disjoint_affineSlice_of_ne hc).mono h₁ h₂ |>.inter_eq

theorem planeMeasure_eq_zero_of_lt_finrank (F : SpacelikeFrame) (c : ℝ × ℝ)
    {x₀ : Spacetime} {V : Submodule ℝ Spacetime} (hV : Module.finrank ℝ V < 2)
    {S : Set Spacetime} (hS : S ⊆ (fun v ↦ x₀ + v) '' (V : Set Spacetime)) :
    planeMeasure F c S = 0 := by
  refine measure_mono_null hS ?_
  have hV_closed : IsClosed ((fun v : Spacetime ↦ x₀ + v) '' (V : Set Spacetime)) := by
    have heq : (fun v : Spacetime ↦ x₀ + v) '' (V : Set Spacetime) =
        (Homeomorph.addLeft x₀) '' (V : Set Spacetime) := rfl
    rw [heq]
    exact (Homeomorph.addLeft x₀).isClosed_image.mpr V.isClosed_of_finiteDimensional
  rw [planeMeasure_def, Measure.map_apply (measurable_sliceEmbedding F c) hV_closed.measurableSet]
  set A := sliceEmbedding F c ⁻¹' ((fun v : Spacetime ↦ x₀ + v) '' (V : Set Spacetime))
  by_cases hA : A.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hA
    let Λ := F.exists_lorentz.choose
    let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Spacetime :=
      { toFun := fun w ↦ (Λ : Spacetime ≃L[ℝ] Spacetime) (w 0 • e₂ + w 1 • e₃)
        map_add' := fun w₁ w₂ ↦ by
          have hl : (w₁ + w₂) 0 • e₂ + (w₁ + w₂) 1 • e₃ =
              (w₁ 0 • e₂ + w₁ 1 • e₃) + (w₂ 0 • e₂ + w₂ 1 • e₃) := by
            simp only [PiLp.add_apply]; module
          rw [hl, map_add]
        map_smul' := fun r w ↦ by
          have hl : (r • w) 0 • e₂ + (r • w) 1 • e₃ = r • (w 0 • e₂ + w 1 • e₃) := by
            simp only [PiLp.smul_apply, smul_eq_mul]; module
          rw [hl, map_smul, RingHom.id_apply] }
    have hT_inj : Function.Injective T := by
      intro w₁ w₂ htw
      have hlin := (Λ : Spacetime ≃L[ℝ] Spacetime).injective htw
      ext i
      fin_cases i
      · have h2 := congrArg (fun x : Spacetime ↦ x 2) hlin
        simpa using h2
      · have h3 := congrArg (fun x : Spacetime ↦ x 3) hlin
        simpa using h3
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := V.comap T
    have hW_fin : Module.finrank ℝ W < 2 := by
      have hle : Module.finrank ℝ W ≤ Module.finrank ℝ V := by
        have hker : LinearMap.ker (T.domRestrict W) = ⊥ := by
          rw [LinearMap.ker_eq_bot]
          intro a b hab
          exact Subtype.ext (hT_inj hab)
        have hrange_le : LinearMap.range (T.domRestrict W) ≤ V := by
          rintro y ⟨⟨w, hw⟩, rfl⟩
          exact hw
        have heq := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker)
        rw [← heq]
        exact Submodule.finrank_mono hrange_le
      exact lt_of_le_of_lt hle hV
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at hW_fin
      exact lt_irrefl 2 hW_fin
    have hvol_W : volume (W : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
      Measure.addHaar_submodule volume W hW_ne_top
    have hA_sub : A ⊆ (fun w ↦ u₀ + w) '' (W : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro u hu
      rcases hu with ⟨v, hv, hv_eq⟩
      rcases hu₀ with ⟨v₀, hv₀, hv₀_eq⟩
      have hsub_V : sliceEmbedding F c u - sliceEmbedding F c u₀ ∈ V := by
        have hv_diff : (x₀ + v) - (x₀ + v₀) = v - v₀ := by abel
        rw [← hv_eq, ← hv₀_eq]
        change (x₀ + v) - (x₀ + v₀) ∈ V
        rw [hv_diff]
        exact V.sub_mem hv hv₀
      have hsub_T : sliceEmbedding F c u - sliceEmbedding F c u₀ = T (u - u₀) := by
        change (Λ : Spacetime ≃L[ℝ] Spacetime) (c.1 • e₀ + c.2 • e₁ + u 0 • e₂ + u 1 • e₃) -
          (Λ : Spacetime ≃L[ℝ] Spacetime) (c.1 • e₀ + c.2 • e₁ + u₀ 0 • e₂ + u₀ 1 • e₃) =
          (Λ : Spacetime ≃L[ℝ] Spacetime) ((u - u₀) 0 • e₂ + (u - u₀) 1 • e₃)
        rw [← map_sub]
        congr 1
        simp only [PiLp.sub_apply]
        module
      have hu_mem : u - u₀ ∈ W := by
        change T (u - u₀) ∈ V
        rw [← hsub_T]
        exact hsub_V
      exact ⟨u - u₀, hu_mem, add_sub_cancel u₀ u⟩
    have hvol_shift : volume ((fun w ↦ u₀ + w) '' (W : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
      have himg_pre : (fun w ↦ u₀ + w) '' (W : Set (EuclideanSpace ℝ (Fin 2))) =
          (fun w ↦ -u₀ + w) ⁻¹' (W : Set (EuclideanSpace ℝ (Fin 2))) := by
        ext w
        simp only [Set.mem_image, Set.mem_preimage, SetLike.mem_coe]
        constructor
        · rintro ⟨z, hz, rfl⟩; simpa [add_assoc] using hz
        · intro hw; exact ⟨-u₀ + w, hw, by abel⟩
      rw [himg_pre, ← Measure.map_apply (measurable_const_add (-u₀))
        W.isClosed_of_finiteDimensional.measurableSet,
        (measurePreserving_add_left volume (-u₀)).map_eq, hvol_W]
    exact measure_mono_null hA_sub hvol_shift
  · rw [Set.not_nonempty_iff_eq_empty.mp hA, measure_empty]

theorem planeMeasure_inter_eq_zero_of_framePlane_ne {F₁ F₂ : SpacelikeFrame}
    (hne : framePlane F₁ ≠ framePlane F₂) (c₁ c₂ : ℝ × ℝ) {S₁ S₂ : Set Spacetime}
    (h₁ : S₁ ⊆ affineSlice F₁ c₁) (h₂ : S₂ ⊆ affineSlice F₂ c₂) :
    planeMeasure F₁ c₁ (S₁ ∩ S₂) = 0 := by
  by_cases hne_inter : (affineSlice F₁ c₁ ∩ affineSlice F₂ c₂).Nonempty
  · obtain ⟨x₀, hx₀₁, hx₀₂⟩ := hne_inter
    have hsub : S₁ ∩ S₂ ⊆ (fun v ↦ x₀ + v) ''
        ((framePlane F₁ ⊓ framePlane F₂ : Submodule ℝ Spacetime) : Set Spacetime) := by
      rintro x ⟨hx₁, hx₂⟩
      have hx₁' := h₁ hx₁
      have hx₂' := h₂ hx₂
      rw [mem_affineSlice_iff] at hx₀₁ hx₀₂ hx₁' hx₂'
      refine ⟨x - x₀, ⟨?_, ?_⟩, add_sub_cancel x₀ x⟩
      · rw [SetLike.mem_coe, mem_framePlane_iff]
        have hsub1 : frameCoord F₁ (x - x₀) = 0 := by rw [frameCoord_sub, hx₁', hx₀₁, sub_self]
        have h0 := congrArg Prod.fst hsub1
        have h1 := congrArg Prod.snd hsub1
        simp only [frameCoord_def, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h0 h1
        exact ⟨h0, h1⟩
      · rw [SetLike.mem_coe, mem_framePlane_iff]
        have hsub2 : frameCoord F₂ (x - x₀) = 0 := by rw [frameCoord_sub, hx₂', hx₀₂, sub_self]
        have h0 := congrArg Prod.fst hsub2
        have h1 := congrArg Prod.snd hsub2
        simp only [frameCoord_def, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h0 h1
        exact ⟨h0, h1⟩
    have hlt : Module.finrank ℝ ↥(framePlane F₁ ⊓ framePlane F₂) < 2 := by
      have hnot_le : ¬ framePlane F₁ ≤ framePlane F₂ := by
        intro hle
        exact hne (Submodule.eq_of_le_of_finrank_eq hle
          ((finrank_framePlane F₁).trans (finrank_framePlane F₂).symm))
      have hlt_sub : framePlane F₁ ⊓ framePlane F₂ < framePlane F₁ :=
        lt_of_le_of_ne inf_le_left fun heq ↦ hnot_le (heq ▸ inf_le_right)
      have hfin_lt := Submodule.finrank_lt_finrank_of_lt hlt_sub
      rwa [finrank_framePlane] at hfin_lt
    exact planeMeasure_eq_zero_of_lt_finrank F₁ c₁ hlt hsub
  · have hempty : S₁ ∩ S₂ = ∅ :=
      Set.eq_empty_of_subset_empty
        ((Set.inter_subset_inter h₁ h₂).trans (Set.not_nonempty_iff_eq_empty.mp hne_inter).subset)
    rw [hempty, measure_empty]

theorem planeMeasure_lt_top_of_bounded (F : SpacelikeFrame) (c : ℝ × ℝ) {S : Set Spacetime}
    (hS : Bornology.IsBounded S) : planeMeasure F c S < ⊤ := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall 0
  let Λ := F.exists_lorentz.choose
  let L : Spacetime →L[ℝ] Spacetime :=
    ((Λ⁻¹ : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime).toContinuousLinearMap
  have hsub : sliceEmbedding F c ⁻¹' Metric.closedBall 0 R ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (‖L‖ * R) := by
    intro u hu
    rw [Set.mem_preimage] at hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    have hLy : ‖L (sliceEmbedding F c u)‖ ≤ ‖L‖ * R :=
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
    have hLval : L (sliceEmbedding F c u) = c.1 • e₀ + c.2 • e₁ + u 0 • e₂ + u 1 • e₃ := by
      change ((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime)
        ((Λ : Spacetime → Spacetime) (c.1 • e₀ + c.2 • e₁ + u 0 • e₂ + u 1 • e₃)) = _
      rw [← lorentzGroup4_mul_apply, inv_mul_cancel, lorentzGroup4_one_apply]
    have husq : ‖u‖ ^ 2 ≤ ‖L (sliceEmbedding F c u)‖ ^ 2 := by
      rw [normSq_fin2, normSq_spacetime, normSq_spatialPart, hLval]
      simp [e₀_apply, e₁_apply, e₂_apply, e₃_apply]
      nlinarith [sq_nonneg c.1, sq_nonneg c.2]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _)
      (le_trans (norm_nonneg _) hu))).mp (husq.trans (pow_le_pow_left₀ (norm_nonneg _) hLy 2))
  calc planeMeasure F c S
      ≤ planeMeasure F c (Metric.closedBall 0 R) := measure_mono hR
    _ = volume (sliceEmbedding F c ⁻¹' Metric.closedBall 0 R) :=
        Measure.map_apply (measurable_sliceEmbedding F c) measurableSet_closedBall
    _ ≤ volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (‖L‖ * R)) :=
        measure_mono hsub
    _ < ⊤ := measure_closedBall_lt_top

private theorem volume_fin2_Icc {x₀ y₀ x₁ y₁ : ℝ} :
    volume { u : EuclideanSpace ℝ (Fin 2) | u 0 ∈ Set.Icc x₀ y₀ ∧ u 1 ∈ Set.Icc x₁ y₁ } =
      ENNReal.ofReal (y₀ - x₀) * ENNReal.ofReal (y₁ - x₁) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have hpre : e ⁻¹' Set.Icc ![x₀, x₁] ![y₀, y₁] =
      { u : EuclideanSpace ℝ (Fin 2) | u 0 ∈ Set.Icc x₀ y₀ ∧ u 1 ∈ Set.Icc x₁ y₁ } := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two, e,
      MeasurableEquiv.toLp_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_ofPred_eq]
    tauto
  rw [← hpre,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).measure_preimage
      measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi, Fin.prod_univ_two]
  rfl

private theorem volume_fin2_Ioo {x₀ y₀ x₁ y₁ : ℝ} :
    volume { u : EuclideanSpace ℝ (Fin 2) | u 0 ∈ Set.Ioo x₀ y₀ ∧ u 1 ∈ Set.Ioo x₁ y₁ } =
      ENNReal.ofReal (y₀ - x₀) * ENNReal.ofReal (y₁ - x₁) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have hpre : e ⁻¹' Set.pi Set.univ (fun i : Fin 2 ↦ Set.Ioo (![x₀, x₁] i) (![y₀, y₁] i)) =
      { u : EuclideanSpace ℝ (Fin 2) | u 0 ∈ Set.Ioo x₀ y₀ ∧ u 1 ∈ Set.Ioo x₁ y₁ } := by
    ext u
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_two,
      Set.mem_Ioo, e, MeasurableEquiv.toLp_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_ofPred_eq]
  have hm :
      MeasurableSet (Set.pi Set.univ fun i : Fin 2 ↦ Set.Ioo (![x₀, x₁] i) (![y₀, y₁] i)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  rw [← hpre,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).measure_preimage
      hm.nullMeasurableSet,
    Real.volume_pi_Ioo, Fin.prod_univ_two]
  rfl

private theorem image_affine1d_Icc {d b : ℝ} (hb : b ≠ 0) :
    (fun s : ℝ ↦ d + s * b) '' Set.Icc 0 1 = Set.Icc (min d (d + b)) (max d (d + b)) := by
  rcases lt_or_gt_of_ne hb with hlt | hgt
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    ext x; simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩; constructor <;> nlinarith
    · intro ⟨hx0, hx1⟩
      refine ⟨(x - d) / b, ⟨div_nonneg_of_nonpos (by linarith) hlt.le, ?_⟩, ?_⟩
      · rw [div_le_one_of_neg hlt]; linarith
      · rw [div_mul_cancel₀ _ hb]; ring
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    ext x; simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩; constructor <;> nlinarith
    · intro ⟨hx0, hx1⟩
      refine ⟨(x - d) / b, ⟨div_nonneg (by linarith) hgt.le, ?_⟩, ?_⟩
      · rw [div_le_one hgt]; linarith
      · rw [div_mul_cancel₀ _ hb]; ring

private theorem image_affine1d_Ioo {d b : ℝ} (hb : b ≠ 0) :
    (fun s : ℝ ↦ d + s * b) '' Set.Ioo 0 1 = Set.Ioo (min d (d + b)) (max d (d + b)) := by
  rcases lt_or_gt_of_ne hb with hlt | hgt
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    ext x; simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩; constructor <;> nlinarith
    · intro ⟨hx0, hx1⟩
      refine ⟨(x - d) / b, ⟨div_pos_of_neg_of_neg (by linarith) hlt, ?_⟩, ?_⟩
      · rw [div_lt_one_of_neg hlt]; linarith
      · rw [div_mul_cancel₀ _ hb]; ring
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    ext x; simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩; constructor <;> nlinarith
    · intro ⟨hx0, hx1⟩
      refine ⟨(x - d) / b, ⟨div_pos (by linarith) hgt, ?_⟩, ?_⟩
      · rw [div_lt_one hgt]; linarith
      · rw [div_mul_cancel₀ _ hb]; ring

/-- Exact measure of a non-degenerate compact spacelike rectangle in `affineSlice F c`. -/
theorem planeMeasure_compactRect_eq (F : SpacelikeFrame) (c : ℝ × ℝ) (Λ : LorentzGroup4)
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁)
    (a₀ a : Spacetime) (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0)
    (b₂ b₃ : ℝ) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0) (hc : frameCoord F a = c) :
    planeMeasure F c
      ((fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
        affineRectSet a₀ (b₂ • e₂) (b₃ • e₃)) = ENNReal.ofReal (|b₂| * |b₃|) := by
  let S := (fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
    affineRectSet a₀ (b₂ • e₂) (b₃ • e₃)
  have hcomp : IsCompact S := (isCompact_affineRectSet a₀ (b₂ • e₂) (b₃ • e₃)).image
    ((Λ : Spacetime ≃L[ℝ] Spacetime).continuous.add continuous_const)
  rw [planeMeasure_eq_map_of_lorentz F c Λ h₀ h₁,
    Measure.map_apply (measurable_sliceEmbeddingOf Λ c) hcomp.measurableSet]
  set d := ((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime) a
  have hd01 : d 0 = c.1 ∧ d 1 = c.2 := by
    have hdc := inv_lorentz_coord01 h₀ h₁ a
    rwa [hc] at hdc
  have ha_eq : a = (Λ : Spacetime → Spacetime) d := by
    change a = (Λ : Spacetime → Spacetime) (((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime) a)
    rw [← lorentzGroup4_mul_apply, mul_inv_cancel, lorentzGroup4_one_apply]
  have hpre : sliceEmbeddingOf Λ c ⁻¹' S =
      { u : EuclideanSpace ℝ (Fin 2) |
        u 0 ∈ Set.Icc (min (a₀ 2 + d 2) (a₀ 2 + d 2 + b₂))
          (max (a₀ 2 + d 2) (a₀ 2 + d 2 + b₂)) ∧
        u 1 ∈ Set.Icc (min (a₀ 3 + d 3) (a₀ 3 + d 3 + b₃))
          (max (a₀ 3 + d 3) (a₀ 3 + d 3 + b₃)) } := by
    ext u
    rw [Set.mem_preimage, sliceEmbeddingOf_def, ← image_affine1d_Icc hb₂,
      ← image_affine1d_Icc hb₃]
    simp only [S, Set.mem_image, mem_affineRectSet_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨s, hs, t, ht, rfl⟩, hx⟩
      have hadd : (Λ : Spacetime → Spacetime) (a₀ + s • (b₂ • e₂) + t • (b₃ • e₃)) +
          (Λ : Spacetime → Spacetime) d =
          (Λ : Spacetime → Spacetime) (a₀ + s • (b₂ • e₂) + t • (b₃ • e₃) + d) :=
        ((Λ : Spacetime ≃L[ℝ] Spacetime).map_add _ _).symm
      rw [ha_eq, hadd] at hx
      have hinj := (Λ : Spacetime ≃L[ℝ] Spacetime).injective hx
      refine ⟨⟨s, hs, ?_⟩, ⟨t, ht, ?_⟩⟩
      · have := congrArg (fun v : Spacetime ↦ v 2) hinj
        simp at this; linarith
      · have := congrArg (fun v : Spacetime ↦ v 3) hinj
        simp at this; linarith
    · rintro ⟨⟨s, hs, hs2⟩, ⟨t, ht, ht3⟩⟩
      refine ⟨a₀ + s • (b₂ • e₂) + t • (b₃ • e₃), ⟨s, hs, t, ht, rfl⟩, ?_⟩
      have hadd : (Λ : Spacetime → Spacetime) (a₀ + s • (b₂ • e₂) + t • (b₃ • e₃)) +
          (Λ : Spacetime → Spacetime) d =
          (Λ : Spacetime → Spacetime) (a₀ + s • (b₂ • e₂) + t • (b₃ • e₃) + d) :=
        ((Λ : Spacetime ≃L[ℝ] Spacetime).map_add _ _).symm
      rw [ha_eq, hadd]
      congr 1
      ext i; fin_cases i <;> simp [ha0, ha1, hd01.1, hd01.2] <;> linarith
  rw [hpre, volume_fin2_Icc, max_sub_min_eq_abs, max_sub_min_eq_abs,
    show a₀ 2 + d 2 + b₂ - (a₀ 2 + d 2) = b₂ by ring,
    show a₀ 3 + d 3 + b₃ - (a₀ 3 + d 3) = b₃ by ring,
    ENNReal.ofReal_mul (abs_nonneg b₂)]

/-- Positivity and finiteness of `planeMeasure` on a non-degenerate compact spacelike rectangle in
`affineSlice F c`. -/
theorem planeMeasure_compactRect_pos (F : SpacelikeFrame) (c : ℝ × ℝ) (Λ : LorentzGroup4)
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁)
    (a₀ a : Spacetime) (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0)
    (b₂ b₃ : ℝ) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0) (hc : frameCoord F a = c) :
    0 < planeMeasure F c
        ((fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
          affineRectSet a₀ (b₂ • e₂) (b₃ • e₃)) ∧
      planeMeasure F c
        ((fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
          affineRectSet a₀ (b₂ • e₂) (b₃ • e₃)) < ⊤ := by
  rw [planeMeasure_compactRect_eq F c Λ h₀ h₁ a₀ a ha0 ha1 b₂ b₃ hb₂ hb₃ hc]
  exact ⟨ENNReal.ofReal_pos.mpr (mul_pos (abs_pos.mpr hb₂) (abs_pos.mpr hb₃)),
    ENNReal.ofReal_lt_top⟩

/-- Exact measure of a general (possibly partial-boundary) spacelike rectangle in
`affineSlice F c`. -/
theorem planeMeasure_spacelikeRect_eq {F : SpacelikeFrame} {S : Set Spacetime}
    (Λ : LorentzGroup4) (a₀ a : Spacetime) (b₂ b₃ : ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin 2)))
    (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (hopen : ∀ p : EuclideanSpace ℝ (Fin 2),
      p 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ p 1 ∈ Set.Ioo (0 : ℝ) 1 → p ∈ Q)
    (hsub : ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ Q → p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1)
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁)
    (hS : S = (fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
      (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' Q)) :
    planeMeasure F (frameCoord F a) S = ENNReal.ofReal (|b₂| * |b₃|) := by
  let c := frameCoord F a
  let S₀ := (fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
    (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' openUnitSquare)
  let S₁ := (fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
    affineRectSet a₀ (b₂ • e₂) (b₃ • e₃)
  have hS_sub : S ⊆ S₁ := by
    dsimp only [S₁]
    rw [hS, affineRectSet_def]
    exact Set.image_mono (Set.image_mono fun p hp ↦ (mem_unitSquare_iff p).mpr (hsub p hp))
  have hS₀_sub : S₀ ⊆ S := by
    rw [hS]
    exact Set.image_mono (Set.image_mono fun p hp ↦ hopen p ((mem_openUnitSquare_iff p).mp hp))
  have hS₁_meas : planeMeasure F c S₁ = ENNReal.ofReal (|b₂| * |b₃|) :=
    planeMeasure_compactRect_eq F c Λ h₀ h₁ a₀ a ha0 ha1 b₂ b₃ hb₂ hb₃ rfl
  have hS₀_meas : planeMeasure F c S₀ = ENNReal.ofReal (|b₂| * |b₃|) := by
    set d := ((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime) a
    have hd01 : d 0 = c.1 ∧ d 1 = c.2 := inv_lorentz_coord01 h₀ h₁ a
    have ha_eq : a = (Λ : Spacetime → Spacetime) d := by
      change a = (Λ : Spacetime → Spacetime) (((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime) a)
      rw [← lorentzGroup4_mul_apply, mul_inv_cancel, lorentzGroup4_one_apply]
    have hpre : sliceEmbeddingOf Λ c ⁻¹' S₀ =
        { u : EuclideanSpace ℝ (Fin 2) |
          u 0 ∈ Set.Ioo (min (a₀ 2 + d 2) (a₀ 2 + d 2 + b₂))
            (max (a₀ 2 + d 2) (a₀ 2 + d 2 + b₂)) ∧
          u 1 ∈ Set.Ioo (min (a₀ 3 + d 3) (a₀ 3 + d 3 + b₃))
            (max (a₀ 3 + d 3) (a₀ 3 + d 3 + b₃)) } := by
      ext u
      rw [Set.mem_preimage, sliceEmbeddingOf_def, ← image_affine1d_Ioo hb₂,
        ← image_affine1d_Ioo hb₃]
      simp only [S₀, Set.mem_image, mem_openUnitSquare_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, ⟨p, hp, rfl⟩, hx⟩
        have hadd : (Λ : Spacetime → Spacetime) (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p) +
            (Λ : Spacetime → Spacetime) d =
            (Λ : Spacetime → Spacetime) (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p + d) :=
          ((Λ : Spacetime ≃L[ℝ] Spacetime).map_add _ _).symm
        rw [ha_eq, hadd] at hx
        have hinj := (Λ : Spacetime ≃L[ℝ] Spacetime).injective hx
        refine ⟨⟨p 0, hp.1, ?_⟩, ⟨p 1, hp.2, ?_⟩⟩
        · have := congrArg (fun v : Spacetime ↦ v 2) hinj
          simp [affineRectParam_apply] at this; linarith
        · have := congrArg (fun v : Spacetime ↦ v 3) hinj
          simp [affineRectParam_apply] at this; linarith
      · rintro ⟨⟨s, hs, hs2⟩, ⟨t, ht, ht3⟩⟩
        refine ⟨affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) (WithLp.toLp 2 ![s, t]),
          ⟨WithLp.toLp 2 ![s, t], ⟨hs, ht⟩, rfl⟩, ?_⟩
        have hadd : (Λ : Spacetime → Spacetime)
            (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) (WithLp.toLp 2 ![s, t])) +
            (Λ : Spacetime → Spacetime) d =
            (Λ : Spacetime → Spacetime)
              (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) (WithLp.toLp 2 ![s, t]) + d) :=
          ((Λ : Spacetime ≃L[ℝ] Spacetime).map_add _ _).symm
        rw [ha_eq, hadd]
        congr 1
        ext i; fin_cases i <;> simp [affineRectParam_apply, ha0, ha1, hd01.1, hd01.2] <;> linarith
    have hmS₀ : MeasurableSet S₀ :=
      measurableSet_rectImage_of_measurableSet h₀ h₁ ha0 ha1 hb₂ hb₃ measurableSet_openUnitSquare
    rw [planeMeasure_eq_map_of_lorentz F c Λ h₀ h₁,
      Measure.map_apply (measurable_sliceEmbeddingOf Λ c) hmS₀, hpre, volume_fin2_Ioo,
      max_sub_min_eq_abs, max_sub_min_eq_abs,
      show a₀ 2 + d 2 + b₂ - (a₀ 2 + d 2) = b₂ by ring,
      show a₀ 3 + d 3 + b₃ - (a₀ 3 + d 3) = b₃ by ring,
      ENNReal.ofReal_mul (abs_nonneg b₂)]
  exact le_antisymm ((measure_mono hS_sub).trans hS₁_meas.le)
    (hS₀_meas.symm.le.trans (measure_mono hS₀_sub))

/-! ### Change-of-Variables Integration on Rectangular Space-Like Pieces -/

private noncomputable def rectAffineLin (b₂ b₃ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ WithLp.toLp 2 ![b₂ * p 0, b₃ * p 1]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r p ↦ by ext i; fin_cases i <;> simp <;> ring }

private theorem rectAffineLin_apply (b₂ b₃ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rectAffineLin b₂ b₃ p = WithLp.toLp 2 ![b₂ * p 0, b₃ * p 1] := rfl

private theorem det_rectAffineLin (b₂ b₃ : ℝ) : (rectAffineLin b₂ b₃).det = b₂ * b₃ := by
  let b2 : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b2 (rectAffineLin b₂ b₃).toLinearMap,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, b2, rectAffineLin_apply, EuclideanSpace.single]

private noncomputable def rectAffineMap (Λ : LorentzGroup4) (a₀ a : Spacetime) (b₂ b₃ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![a₀ 2 + (((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime) a) 2,
      a₀ 3 + (((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime) a) 3] +
    rectAffineLin b₂ b₃ p

private theorem rectAffineMap_hasFDerivWithinAt (Λ : LorentzGroup4) (a₀ a : Spacetime)
    (b₂ b₃ : ℝ) (Q : Set (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivWithinAt (rectAffineMap Λ a₀ a b₂ b₃) (rectAffineLin b₂ b₃) Q p :=
  (HasFDerivAt.const_add _ (rectAffineLin b₂ b₃).hasFDerivAt).hasFDerivWithinAt

private theorem rectAffineMap_inj {b₂ b₃ : ℝ} (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (Λ : LorentzGroup4) (a₀ a : Spacetime) :
    Function.Injective (rectAffineMap Λ a₀ a b₂ b₃) := by
  intro p q hpq
  have hlin : rectAffineLin b₂ b₃ p = rectAffineLin b₂ b₃ q := add_left_cancel hpq
  ext i; fin_cases i
  · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hlin
    simp only [rectAffineLin_apply, Matrix.cons_val_zero] at h0
    exact mul_left_cancel₀ hb₂ h0
  · have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hlin
    simp only [rectAffineLin_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    exact mul_left_cancel₀ hb₃ h1

private theorem rectAffineMap_comp_eq {F : SpacelikeFrame} {Λ : LorentzGroup4}
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁)
    (a₀ a : Spacetime) (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0)
    (b₂ b₃ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    sliceEmbeddingOf Λ (frameCoord F a) (rectAffineMap Λ a₀ a b₂ b₃ p) =
      (Λ : Spacetime → Spacetime) (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p) + a := by
  set d := ((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime) a
  have hd01 : d 0 = (frameCoord F a).1 ∧ d 1 = (frameCoord F a).2 :=
    inv_lorentz_coord01 h₀ h₁ a
  have ha_eq : a = (Λ : Spacetime → Spacetime) d := by
    change a = (Λ : Spacetime → Spacetime) (((Λ⁻¹ : LorentzGroup4) : Spacetime → Spacetime) a)
    rw [← lorentzGroup4_mul_apply, mul_inv_cancel, lorentzGroup4_one_apply]
  have hadd : (Λ : Spacetime → Spacetime) (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p) +
      (Λ : Spacetime → Spacetime) d =
      (Λ : Spacetime → Spacetime) (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p + d) :=
    ((Λ : Spacetime ≃L[ℝ] Spacetime).map_add _ _).symm
  rw [sliceEmbeddingOf_def]
  conv_rhs => rw [ha_eq, hadd]
  congr 1
  ext i; fin_cases i
  · simp [rectAffineMap, rectAffineLin_apply, affineRectParam_apply, ha0, hd01.1]
  · simp [rectAffineMap, rectAffineLin_apply, affineRectParam_apply, ha1, hd01.2]
  · simp [rectAffineMap, rectAffineLin_apply, affineRectParam_apply, d]; ring
  · simp [rectAffineMap, rectAffineLin_apply, affineRectParam_apply, d]; ring

private theorem rectAffineMap_preimage_eq {F : SpacelikeFrame} {Λ : LorentzGroup4}
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁)
    (a₀ a : Spacetime) (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0)
    (b₂ b₃ : ℝ) (Q : Set (EuclideanSpace ℝ (Fin 2))) :
    (sliceEmbeddingOf Λ (frameCoord F a)) ⁻¹'
        ((fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
          (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' Q)) =
      rectAffineMap Λ a₀ a b₂ b₃ '' Q := by
  have hcomp : ∀ p, sliceEmbeddingOf Λ (frameCoord F a) (rectAffineMap Λ a₀ a b₂ b₃ p) =
      (Λ : Spacetime → Spacetime) (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p) + a :=
    fun p ↦ rectAffineMap_comp_eq h₀ h₁ a₀ a ha0 ha1 b₂ b₃ p
  ext u
  constructor
  · intro hu
    rcases hu with ⟨y, ⟨p, hpQ, rfl⟩, hy⟩
    refine ⟨p, hpQ, ?_⟩
    exact (isClosedEmbedding_sliceEmbeddingOf Λ (frameCoord F a)).injective ((hcomp p).trans hy)
  · rintro ⟨p, hpQ, rfl⟩
    exact ⟨affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p, ⟨p, hpQ, rfl⟩, (hcomp p).symm⟩

/-- Bochner set integral over a planar rectangular piece with respect to `planeMeasure`. -/
theorem setIntegral_planeMeasure_rect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpacelikeFrame} {Λ : LorentzGroup4}
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁)
    {a₀ a : Spacetime} (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0)
    {b₂ b₃ : ℝ} (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hmQ : MeasurableSet Q)
    (h : Spacetime → E) :
    ∫ x in (fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
        (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' Q),
        h x ∂(planeMeasure F (frameCoord F a)) =
      (|b₂| * |b₃|) •
        ∫ p in Q,
          h ((Λ : Spacetime → Spacetime) (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p) + a) := by
  rw [planeMeasure_eq_map_of_lorentz F (frameCoord F a) Λ h₀ h₁,
    (measurableEmbedding_sliceEmbeddingOf Λ (frameCoord F a)).setIntegral_map,
    rectAffineMap_preimage_eq h₀ h₁ a₀ a ha0 ha1 b₂ b₃ Q,
    integral_image_eq_integral_abs_det_fderiv_smul volume hmQ
      (fun p _ ↦ rectAffineMap_hasFDerivWithinAt Λ a₀ a b₂ b₃ Q p)
      (rectAffineMap_inj hb₂ hb₃ Λ a₀ a).injOn]
  simp_rw [det_rectAffineLin, abs_mul, rectAffineMap_comp_eq h₀ h₁ a₀ a ha0 ha1 b₂ b₃]
  exact integral_smul (|b₂| * |b₃|) _

/-- Lebesgue `ℝ≥0∞` set integral over a planar rectangular piece with respect to
`planeMeasure`. -/
theorem setLIntegral_planeMeasure_rect {F : SpacelikeFrame} {Λ : LorentzGroup4}
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁)
    {a₀ a : Spacetime} (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0)
    {b₂ b₃ : ℝ} (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hmQ : MeasurableSet Q)
    (g : Spacetime → ℝ≥0∞) :
    ∫⁻ x in (fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
        (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' Q),
        g x ∂(planeMeasure F (frameCoord F a)) =
      ENNReal.ofReal (|b₂| * |b₃|) *
        ∫⁻ p in Q,
          g ((Λ : Spacetime → Spacetime) (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p) + a) := by
  rw [planeMeasure_eq_map_of_lorentz F (frameCoord F a) Λ h₀ h₁,
    (measurableEmbedding_sliceEmbeddingOf Λ (frameCoord F a)).restrict_map,
    (measurableEmbedding_sliceEmbeddingOf Λ (frameCoord F a)).lintegral_map,
    rectAffineMap_preimage_eq h₀ h₁ a₀ a ha0 ha1 b₂ b₃ Q,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hmQ
      (fun p _ ↦ rectAffineMap_hasFDerivWithinAt Λ a₀ a b₂ b₃ Q p)
      (rectAffineMap_inj hb₂ hb₃ Λ a₀ a).injOn]
  simp_rw [det_rectAffineLin, abs_mul, rectAffineMap_comp_eq h₀ h₁ a₀ a ha0 ha1 b₂ b₃]
  exact lintegral_const_mul' (ENNReal.ofReal (|b₂| * |b₃|)) _ ENNReal.ofReal_ne_top

/-- Equivalence of `IntegrableOn` on a planar rectangular piece with respect to `planeMeasure`
and `IntegrableOn` over the parameter domain $Q \subset \mathbb{R}^2$. -/
theorem integrableOn_planeMeasure_rect_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpacelikeFrame} {Λ : LorentzGroup4}
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁)
    {a₀ a : Spacetime} (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0)
    {b₂ b₃ : ℝ} (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hmQ : MeasurableSet Q)
    (h : Spacetime → E) :
    IntegrableOn h
        ((fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
          (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' Q))
        (planeMeasure F (frameCoord F a)) ↔
      IntegrableOn
        (fun p ↦ h ((Λ : Spacetime → Spacetime) (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p) + a))
        Q := by
  have hne : |b₂| * |b₃| ≠ 0 := mul_ne_zero (abs_ne_zero.mpr hb₂) (abs_ne_zero.mpr hb₃)
  rw [IntegrableOn, planeMeasure_eq_map_of_lorentz F (frameCoord F a) Λ h₀ h₁,
    (measurableEmbedding_sliceEmbeddingOf Λ (frameCoord F a)).restrict_map,
    (measurableEmbedding_sliceEmbeddingOf Λ (frameCoord F a)).integrable_map_iff]
  change IntegrableOn (fun u ↦ h (sliceEmbeddingOf Λ (frameCoord F a) u))
    (sliceEmbeddingOf Λ (frameCoord F a) ⁻¹' _) _ ↔ _
  rw [rectAffineMap_preimage_eq h₀ h₁ a₀ a ha0 ha1 b₂ b₃ Q,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hmQ
      (fun p _ ↦ rectAffineMap_hasFDerivWithinAt Λ a₀ a b₂ b₃ Q p)
      (rectAffineMap_inj hb₂ hb₃ Λ a₀ a).injOn]
  simp_rw [det_rectAffineLin, abs_mul, rectAffineMap_comp_eq h₀ h₁ a₀ a ha0 ha1 b₂ b₃]
  exact integrable_smul_iff hne _

/-- Any `IsSpacelikeRectSet F S` agrees with a Borel-measurable open rectangle `S₀ ⊆ S` outside a
null set for every `planeMeasure F' c`. -/
theorem IsSpacelikeRectSet.exists_measurable_ae_eq {F : SpacelikeFrame} {S : Set Spacetime}
    (hS : IsSpacelikeRectSet F S) :
    ∃ S₀ : Set Spacetime, S₀ ⊆ S ∧ MeasurableSet S₀ ∧
      ∀ (F' : SpacelikeFrame) (c : ℝ × ℝ),
        planeMeasure F' c (S \ S₀) = 0 ∧
        (S : Set Spacetime) =ᵐ[planeMeasure F' c] S₀ := by
  obtain ⟨Λ, a₀, a, b₂, b₃, S₀, S₁, ha0, ha1, hb2, hb3, h₀, h₁, _, _, hS₀S, hSS₁, hmS₀,
    _, x₀, x₁, x₂, x₃, v₀, v₁, v₂, v₃, hcov⟩ := hS.exists_measurable_sandwich
  refine ⟨S₀, hS₀S, hmS₀, fun F' c ↦ ?_⟩
  have hfin : ∀ (x v : Spacetime),
      planeMeasure F' c ((fun t ↦ x + t) '' (Submodule.span ℝ {v} : Set Spacetime)) = 0 :=
    fun x v ↦ planeMeasure_eq_zero_of_lt_finrank F' c
      (lt_of_le_of_lt (finrank_span_le_card (R := ℝ) ({v} : Set Spacetime)) (by simp))
      Set.Subset.rfl
  have hdiff : planeMeasure F' c (S₁ \ S₀) = 0 := by
    refine measure_mono_null hcov ?_
    exact measure_union_null
      (measure_union_null (measure_union_null (hfin x₀ v₀) (hfin x₁ v₁)) (hfin x₂ v₂))
      (hfin x₃ v₃)
  have hSdiff : planeMeasure F' c (S \ S₀) = 0 :=
    measure_mono_null (Set.sdiff_subset_sdiff_left hSS₁) hdiff
  refine ⟨hSdiff, ?_⟩
  rw [MeasureTheory.ae_eq_set]
  exact ⟨hSdiff, measure_mono_null (Set.sdiff_eq_empty.mpr hS₀S).subset measure_empty⟩

/-- Every `IsSpacelikeRectSet` is null-measurable with respect to `planeMeasure F' c` for all
frames `F'` and slice coordinates `c`. -/
theorem IsSpacelikeRectSet.nullMeasurableSet {F : SpacelikeFrame} {S : Set Spacetime}
    (hS : IsSpacelikeRectSet F S) (F' : SpacelikeFrame) (c : ℝ × ℝ) :
    NullMeasurableSet S (planeMeasure F' c) :=
  hS.measurableSet fun x v ↦ planeMeasure_eq_zero_of_lt_finrank F' c
    (lt_of_le_of_lt (finrank_span_le_card (R := ℝ) ({v} : Set Spacetime)) (by simp))
    Set.Subset.rfl

private theorem volume_openUnitSquare_aux : MeasureTheory.volume openUnitSquare = 1 := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hm : MeasurableSet (Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hpre : openUnitSquare = e ⁻¹' (Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) := by
    ext p
    simp only [mem_openUnitSquare_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, e, MeasurableEquiv.toLp_symm_apply]
    exact ⟨fun h i ↦ by fin_cases i <;> [exact h.1; exact h.2], fun h ↦ ⟨h 0, h 1⟩⟩
  rw [hpre, he.measure_preimage hm.nullMeasurableSet, Real.volume_pi_Ioo, Fin.prod_univ_two]
  simp

private theorem ae_eq_openUnitSquare_of_subset {Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hopen : openUnitSquare ⊆ Q) (hsub : Q ⊆ unitSquare) :
    (Q : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume] openUnitSquare := by
  have hdiff : MeasureTheory.volume (unitSquare \ openUnitSquare) = 0 := by
    rw [MeasureTheory.measure_sdiff openUnitSquare_subset_unitSquare
        measurableSet_openUnitSquare.nullMeasurableSet
        (by rw [volume_openUnitSquare_aux]; exact ENNReal.one_ne_top),
      volume_unitSquare, volume_openUnitSquare_aux, tsub_self]
  rw [MeasureTheory.ae_eq_set]
  exact ⟨measure_mono_null (Set.sdiff_subset_sdiff_left hsub) hdiff,
    measure_mono_null (Set.sdiff_eq_empty.mpr hopen).subset measure_empty⟩

/-- Bochner set integral over any partial-boundary planar rectangular piece
`openUnitSquare ⊆ Q ⊆ unitSquare` with respect to `planeMeasure` (without assuming `Q` is
Borel-measurable). -/
theorem setIntegral_planeMeasure_rect_of_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpacelikeFrame} {Λ : LorentzGroup4}
    (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁)
    {a₀ a : Spacetime} (ha0 : a₀ 0 = 0) (ha1 : a₀ 1 = 0)
    {b₂ b₃ : ℝ} (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    {Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hopen : openUnitSquare ⊆ Q) (hsub : Q ⊆ unitSquare)
    (h : Spacetime → E) :
    ∫ x in (fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
        (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' Q),
        h x ∂(planeMeasure F (frameCoord F a)) =
      (|b₂| * |b₃|) •
        ∫ p in Q,
          h ((Λ : Spacetime → Spacetime) (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) p) + a) := by
  let S := (fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
    (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' Q)
  let S₀ := (fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
    (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' openUnitSquare)
  have hS₀_sub : S₀ ⊆ S := Set.image_mono (Set.image_mono hopen)
  have hae_S : (S : Set Spacetime) =ᵐ[planeMeasure F (frameCoord F a)] S₀ := by
    have hfin : ∀ (x v : Spacetime),
        planeMeasure F (frameCoord F a)
          ((fun t ↦ x + t) '' (Submodule.span ℝ {v} : Set Spacetime)) = 0 :=
      fun x v ↦ planeMeasure_eq_zero_of_lt_finrank F (frameCoord F a)
        (lt_of_le_of_lt (finrank_span_le_card (R := ℝ) ({v} : Set Spacetime)) (by simp))
        Set.Subset.rfl
    have hdiff1 : planeMeasure F (frameCoord F a)
        ((fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
            (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' unitSquare) \ S₀) = 0 := by
      obtain ⟨y₀, y₁, y₂, y₃, w₀, w₁, w₂, w₃, hcovu⟩ :=
        rectImage_sdiff_open_subset_four_lines Λ a₀ a b₂ b₃
      refine measure_mono_null hcovu ?_
      exact measure_union_null
        (measure_union_null (measure_union_null (hfin y₀ w₀) (hfin y₁ w₁)) (hfin y₂ w₂))
        (hfin y₃ w₃)
    have hS_sub_unit : S ⊆ (fun x ↦ (Λ : Spacetime → Spacetime) x + a) ''
        (affineRectParam a₀ (b₂ • e₂) (b₃ • e₃) '' unitSquare) :=
      Set.image_mono (Set.image_mono hsub)
    rw [MeasureTheory.ae_eq_set]
    exact ⟨measure_mono_null (Set.sdiff_subset_sdiff_left hS_sub_unit) hdiff1,
      measure_mono_null (Set.sdiff_eq_empty.mpr hS₀_sub).subset measure_empty⟩
  rw [MeasureTheory.setIntegral_congr_set hae_S,
    setIntegral_planeMeasure_rect h₀ h₁ ha0 ha1 hb₂ hb₃ measurableSet_openUnitSquare h,
    MeasureTheory.setIntegral_congr_set (ae_eq_openUnitSquare_of_subset hopen hsub).symm]

end Papers.arxiv_2303_00156
