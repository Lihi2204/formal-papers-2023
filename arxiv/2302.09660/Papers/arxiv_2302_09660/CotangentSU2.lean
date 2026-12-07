module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilham Ait Brik, Mohamed Boucetta, "On the
   Existence and Properties of Left Invariant $k$-Symplectic Structures on Lie Groups with
   Bi-Invariant Pseudo-Riemannian Metric", arXiv:2302.09660 (v1),
   https://arxiv.org/abs/2302.09660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09660.GeneralTheory
public import TauCeti.RepresentationTheory.SU2.StandardBasis

/-!
# Cotangent Automorphisms and Non-Existence of $k$-Symplectic Structures on $T^*\mathfrak{su}(2)$

This module formalizes the cotangent automorphism lift $T^*F = (F, (F^{-1})^*)$, the rotation
automorphisms and subalgebra classification for $T^*\mathfrak{su}(2)$, and the non-existence of
$k$-symplectic structures on $T^*\mathfrak{su}(2)$ from Section 3 of Ait Brik and Boucetta
(`arXiv:2302.09660v1`):

1. **Cotangent automorphism lift** (`CotangentLieAlgebra.autLift`,
   `CotangentLieAlgebra.metric_autLift`,
   `CotangentLieAlgebra.comap_inl_ne_top_of_finrank_between`).
2. **Automorphism transitivity on nonzero vectors of $\mathfrak{su}(2)$**
   (`exists_aut_su2_eq_smul_e1`), simplicity (`instIsSimpleSU2LieAlgebra`), and absence of
   2-dimensional Lie subalgebras (`not_finrank_eq_two_lieSubalgebra_su2`).
3. **Subalgebra classification on $T^*\mathfrak{su}(2)$**
   (`not_finrank_eq_five_lieSubalgebra_cotangentSU2`,
   `exists_autLift_map_eq_of_finrank_four_degenerate_cotangentSU2`).
4. **Non-existence of $k$-symplectic structures on $T^*\mathfrak{su}(2)$**
   (`isEmpty_kSymplecticStructure_cotangentSU2`).

## Source correspondence

* Cotangent lift $T^*F = (F, (F^{-1})^*)$ (`main.tex:634-636`).
* Lemma 3.1(1) (`main.tex:640`).
* Lemma 3.2 (`main.tex:651-683`).
* Proposition 3.1 (`main.tex:691-704`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09660

open LieAlgebra Matrix Module

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Cotangent automorphism lift $T^*F = (F, (F^{-1})^*)$ -/

namespace CotangentLieAlgebra

section AutLift

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- Lift `T*F = (F, (F⁻¹)*)` of a Lie algebra automorphism `F : L ≃ₗ⁅K⁆ L` to an automorphism of
`CotangentLieAlgebra K L`. -/
def autLift (F : L ≃ₗ⁅K⁆ L) : CotangentLieAlgebra K L ≃ₗ⁅K⁆ CotangentLieAlgebra K L where
  toFun x := mk (F x.act) (x.dual.comp F.symm.toLinearMap)
  map_add' x y := CotangentLieAlgebra.ext (by simp [map_add]) (by ext w; simp)
  map_smul' c x := CotangentLieAlgebra.ext (by simp [map_smul]) (by ext w; simp)
  map_lie' {x y} := by
    refine CotangentLieAlgebra.ext (by simp [F.map_lie]) ?_
    ext w
    simp only [dual_mk, dual_lie_apply, act_mk, LinearMap.comp_apply, LieHom.coe_toLinearMap,
      LieEquiv.coe_toLieHom]
    have hx : F.symm ⁅F x.act, w⁆ = ⁅x.act, F.symm w⁆ := by
      rw [F.symm.map_lie, F.symm_apply_apply]
    have hy : F.symm ⁅F y.act, w⁆ = ⁅y.act, F.symm w⁆ := by
      rw [F.symm.map_lie, F.symm_apply_apply]
    rw [hx, hy]
  invFun y := mk (F.symm y.act) (y.dual.comp F.toLinearMap)
  left_inv x := CotangentLieAlgebra.ext (by simp) (by ext w; simp)
  right_inv y := CotangentLieAlgebra.ext (by simp) (by ext w; simp)

@[simp]
lemma act_autLift (F : L ≃ₗ⁅K⁆ L) (x : CotangentLieAlgebra K L) :
    (autLift F x).act = F x.act := (rfl)

@[simp]
lemma dual_autLift_apply (F : L ≃ₗ⁅K⁆ L) (x : CotangentLieAlgebra K L) (w : L) :
    (autLift F x).dual w = x.dual (F.symm w) := (rfl)

@[simp]
lemma symm_autLift (F : L ≃ₗ⁅K⁆ L) : (autLift F).symm = autLift F.symm :=
  LieEquiv.ext fun _ ↦ CotangentLieAlgebra.ext rfl rfl

/-- `T*F` preserves the canonical neutral quadratic metric on `T*L`. -/
theorem metric_autLift (F : L ≃ₗ⁅K⁆ L) (x y : CotangentLieAlgebra K L) :
    metric K L (autLift F x) (autLift F y) = metric K L x y := by
  simp

end AutLift

section AutLiftField

variable {F₀ L : Type*} [Field F₀] [LieRing L] [LieAlgebra F₀ L]

/-- Mapping a subspace `W` by `autLift F` commutes with `metric`-orthogonality. -/
theorem orthogonal_map_autLift (F : L ≃ₗ⁅F₀⁆ L) (W : Submodule F₀ (CotangentLieAlgebra F₀ L)) :
    (metric F₀ L).orthogonal (W.map (autLift F).toLinearEquiv.toLinearMap) =
      ((metric F₀ L).orthogonal W).map (autLift F).toLinearEquiv.toLinearMap := by
  ext y
  rw [(metric F₀ L).mem_orthogonal_iff, Submodule.mem_map]
  constructor
  · intro hy
    refine ⟨(autLift F).symm y, (metric F₀ L).mem_orthogonal_iff.mpr fun x hx ↦ ?_,
      (autLift F).apply_symm_apply y⟩
    have h := hy (autLift F x) ⟨x, hx, rfl⟩
    have h2 : autLift F ((autLift F).symm y) = y := (autLift F).apply_symm_apply y
    rw [← metric_autLift F x ((autLift F).symm y), h2]
    exact h
  · rintro ⟨z, hz, rfl⟩ w ⟨x, hx, rfl⟩
    change metric F₀ L (autLift F x) (autLift F z) = 0
    rw [metric_autLift]
    exact ((metric F₀ L).mem_orthogonal_iff.mp hz) x hx

/-- `autLift F` preserves metric degeneracy of subspaces of `T*L`. -/
theorem map_autLift_degenerate_iff (F : L ≃ₗ⁅F₀⁆ L) (W : Submodule F₀ (CotangentLieAlgebra F₀ L)) :
    W.map (autLift F).toLinearEquiv.toLinearMap ⊓
        (metric F₀ L).orthogonal (W.map (autLift F).toLinearEquiv.toLinearMap) ≠ ⊥ ↔
      W ⊓ (metric F₀ L).orthogonal W ≠ ⊥ := by
  rw [orthogonal_map_autLift,
    ← Submodule.map_inf (autLift F).toLinearEquiv.toLinearMap (autLift F).injective]
  constructor
  · intro hne hbot
    rw [hbot, Submodule.map_bot] at hne
    exact hne rfl
  · intro hne hbot
    apply hne
    rw [eq_bot_iff]
    intro x hx
    have hm : autLift F x ∈ (⊥ : Submodule F₀ (CotangentLieAlgebra F₀ L)) :=
      hbot ▸ ⟨x, hx, rfl⟩
    rw [Submodule.mem_bot] at hm
    rw [Submodule.mem_bot]
    exact (autLift F).injective (hm.trans (map_zero _).symm)

/-- For any finite-dimensional simple Lie algebra `L`, no Lie subalgebra `H` of `T*L` satisfying
`finrank L < finrank H < 2 * finrank L` can contain the entire zero-section subalgebra `inl(L)`. -/
theorem comap_inl_ne_top_of_finrank_between [FiniteDimensional F₀ L] [LieAlgebra.IsSimple F₀ L]
    (H : LieSubalgebra F₀ (CotangentLieAlgebra F₀ L))
    (hgt : Module.finrank F₀ L < Module.finrank F₀ H)
    (hlt : Module.finrank F₀ H < 2 * Module.finrank F₀ L) :
    H.comap (inl (K := F₀) (L := L)) ≠ ⊤ := by
  intro htop
  have hinl_mem : ∀ u : L, inl (K := F₀) u ∈ H := fun u ↦ by
    have hu : u ∈ (H.comap (inl (K := F₀) (L := L))).toSubmodule := by
      rw [htop]; exact Submodule.mem_top
    exact hu
  let M := metric F₀ L
  let P := M.orthogonal H.toSubmodule
  have hdimG : Module.finrank F₀ (CotangentLieAlgebra F₀ L) = 2 * Module.finrank F₀ L :=
    finrank_eq
  have hdimP : Module.finrank F₀ P = 2 * Module.finrank F₀ L - Module.finrank F₀ H := by
    rw [M.finrank_orthogonal (IsQuadraticLieForm.nondegenerate (B := M)), hdimG]
    rfl
  have hPdual_zero : ∀ z ∈ P, z.dual = 0 := by
    intro z hz
    ext u
    have h0 := (M.mem_orthogonal_iff.mp hz) (inl (K := F₀) u) (hinl_mem u)
    rw [show M = metric F₀ L from rfl, metric_apply, act_inl, dual_inl, LinearMap.zero_apply,
      zero_add] at h0
    exact h0
  have hP_stab : ∀ (u : L) (z : CotangentLieAlgebra F₀ L),
      z ∈ P → ⁅inl (K := F₀) u, z⁆ ∈ P := by
    intro u z hz
    rw [M.mem_orthogonal_iff]
    intro y hy
    have hM : IsQuadraticLieForm M := inferInstance
    rw [hM.isSymm.eq y ⁅inl (K := F₀) u, z⁆,
      hM.lieInvariant.apply_lie_cyclic hM.isSymm y (inl (K := F₀) u) z]
    exact (M.mem_orthogonal_iff.mp hz) ⁅y, inl (K := F₀) u⁆ (H.lie_mem hy (hinl_mem u))
  let I : LieIdeal F₀ L :=
    { carrier := {x : L | inl (K := F₀) x ∈ P}
      zero_mem' := by simp [P.zero_mem]
      add_mem' {x y} hx hy := by simpa [map_add] using P.add_mem hx hy
      smul_mem' c {x} hx := by simpa [map_smul] using P.smul_mem c hx
      lie_mem {u x} hx := by
        change inl (K := F₀) ⁅u, x⁆ ∈ P
        rw [inl.map_lie]
        exact hP_stab u (inl (K := F₀) x) hx }
  let ePI : P ≃ₗ[F₀] I.toSubmodule :=
    { toFun z := ⟨z.1.act, by
        have h : inl (K := F₀) z.1.act = z.1 :=
          CotangentLieAlgebra.ext (by simp) (by simp [hPdual_zero z.1 z.2])
        change inl (K := F₀) z.1.act ∈ P
        rw [h]
        exact z.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun x := ⟨inl (K := F₀) x.1, x.2⟩
      left_inv z := Subtype.ext (CotangentLieAlgebra.ext (by simp) (by simp [hPdual_zero z.1 z.2]))
      right_inv x := Subtype.ext (by simp) }
  have hdimI : Module.finrank F₀ I.toSubmodule = Module.finrank F₀ P := ePI.symm.finrank_eq
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I with hI_bot | hI_top
  · have hb : I.toSubmodule = ⊥ := by rw [hI_bot]; rfl
    rw [hb, finrank_bot] at hdimI
    omega
  · have ht : I.toSubmodule = ⊤ := by rw [hI_top]; rfl
    rw [ht, finrank_top] at hdimI
    omega

end AutLiftField

end CotangentLieAlgebra

/-! ### Automorphisms and subalgebras of $\mathfrak{su}(2)$ and $T^*\mathfrak{su}(2)$ -/

section SU2Cotangent

scoped instance instFiniteDimensionalSU2LieAlgebra : FiniteDimensional ℝ TauCeti.SU2.lieAlgebra :=
  Module.Finite.equiv TauCeti.suTwoEquiv

/-- Standard basis `(e₁, e₂, e₃)` (`-i σ_a / 2`) of `TauCeti.SU2.lieAlgebra`. -/
def su2StdBasis (i : Fin 3) : TauCeti.SU2.lieAlgebra :=
  TauCeti.suTwoEquiv (Pi.single i 1)

private def su2AutOfLinear (f g : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (hfg : ∀ v, g (f v) = v) (hgf : ∀ v, f (g v) = v)
    (hcross : ∀ a b : Fin 3 → ℝ, f a ⨯₃ f b = f (a ⨯₃ b)) :
    TauCeti.SU2.lieAlgebra ≃ₗ⁅ℝ⁆ TauCeti.SU2.lieAlgebra where
  toFun X := TauCeti.suTwoEquiv (f (TauCeti.suTwoEquiv.symm X))
  map_add' X Y := by simp
  map_smul' c X := by simp
  map_lie' {X Y} := by
    obtain ⟨a, rfl⟩ := TauCeti.suTwoEquiv.surjective X
    obtain ⟨b, rfl⟩ := TauCeti.suTwoEquiv.surjective Y
    simp [TauCeti.lie_suTwoEquiv, hcross]
  invFun Y := TauCeti.suTwoEquiv (g (TauCeti.suTwoEquiv.symm Y))
  left_inv X := by simp [hfg]
  right_inv Y := by simp [hgf]

@[simp]
private lemma symm_su2AutOfLinear_apply (f g : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (hfg : ∀ v, g (f v) = v) (hgf : ∀ v, f (g v) = v)
    (hcross : ∀ a b : Fin 3 → ℝ, f a ⨯₃ f b = f (a ⨯₃ b)) (X : TauCeti.SU2.lieAlgebra) :
    TauCeti.suTwoEquiv.symm (su2AutOfLinear f g hfg hgf hcross X) =
      f (TauCeti.suTwoEquiv.symm X) := by
  change TauCeti.suTwoEquiv.symm (TauCeti.suTwoEquiv (f (TauCeti.suTwoEquiv.symm X))) = _
  exact TauCeti.suTwoEquiv.symm_apply_apply _

private def rotYZMap (c s : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v 0, c * v 1 + s * v 2, -s * v 1 + c * v 2]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp <;> ring

private def rotXYMap (c s : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![c * v 0 + s * v 1, -s * v 0 + c * v 1, v 2]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp <;> ring

private def su2RotYZ (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    TauCeti.SU2.lieAlgebra ≃ₗ⁅ℝ⁆ TauCeti.SU2.lieAlgebra :=
  su2AutOfLinear (rotYZMap c s) (rotYZMap c (-s))
    (fun v ↦ by
      ext i; fin_cases i
      · simp [rotYZMap]
      · simp [rotYZMap]; linear_combination v 1 * hcs
      · simp [rotYZMap]; linear_combination v 2 * hcs)
    (fun v ↦ by
      ext i; fin_cases i
      · simp [rotYZMap]
      · simp [rotYZMap]; linear_combination v 1 * hcs
      · simp [rotYZMap]; linear_combination v 2 * hcs)
    (fun a b ↦ by
      ext i; fin_cases i
      · simp [rotYZMap, crossProduct]; linear_combination (a 1 * b 2 - a 2 * b 1) * hcs
      · simp [rotYZMap, crossProduct]; ring
      · simp [rotYZMap, crossProduct]; ring)

private def su2RotXY (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    TauCeti.SU2.lieAlgebra ≃ₗ⁅ℝ⁆ TauCeti.SU2.lieAlgebra :=
  su2AutOfLinear (rotXYMap c s) (rotXYMap c (-s))
    (fun v ↦ by
      ext i; fin_cases i
      · simp [rotXYMap]; linear_combination v 0 * hcs
      · simp [rotXYMap]; linear_combination v 1 * hcs
      · simp [rotXYMap])
    (fun v ↦ by
      ext i; fin_cases i
      · simp [rotXYMap]; linear_combination v 0 * hcs
      · simp [rotXYMap]; linear_combination v 1 * hcs
      · simp [rotXYMap])
    (fun a b ↦ by
      ext i; fin_cases i
      · simp [rotXYMap, crossProduct]; ring
      · simp [rotXYMap, crossProduct]; ring
      · simp [rotXYMap, crossProduct]; linear_combination (a 0 * b 1 - a 1 * b 0) * hcs)

/-- For any nonzero vector `X ∈ 𝔰𝔲(2)`, there exists an automorphism `F` of `𝔰𝔲(2)` and a nonzero
real scalar `α` such that `F X = α • e₁`. -/
theorem exists_aut_su2_eq_smul_e1 {X : TauCeti.SU2.lieAlgebra} (hX : X ≠ 0) :
    ∃ (F : TauCeti.SU2.lieAlgebra ≃ₗ⁅ℝ⁆ TauCeti.SU2.lieAlgebra) (α : ℝ),
      α ≠ 0 ∧ F X = α • su2StdBasis 0 := by
  let v : Fin 3 → ℝ := TauCeti.suTwoEquiv.symm X
  have hv_ne : v ≠ 0 := fun hv0 ↦
    hX (TauCeti.suTwoEquiv.symm.injective (hv0.trans (map_zero _).symm))
  have step1 : ∃ F₁ : TauCeti.SU2.lieAlgebra ≃ₗ⁅ℝ⁆ TauCeti.SU2.lieAlgebra,
      TauCeti.suTwoEquiv.symm (F₁ X) ≠ 0 ∧ TauCeti.suTwoEquiv.symm (F₁ X) 2 = 0 := by
    by_cases h12 : v 1 ^ 2 + v 2 ^ 2 = 0
    · have hv2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
      exact ⟨LieEquiv.refl, hv_ne, hv2⟩
    · have hpos : 0 < v 1 ^ 2 + v 2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h12)
      let ρ := Real.sqrt (v 1 ^ 2 + v 2 ^ 2)
      have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hpos
      have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
      have hcs : (v 1 / ρ) ^ 2 + (v 2 / ρ) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hpos.le, div_self h12]
      let F₁ := su2RotYZ (v 1 / ρ) (v 2 / ρ) hcs
      refine ⟨F₁, ?_, ?_⟩
      · intro h0
        have h1_coord := congrFun h0 1
        simp only [F₁, su2RotYZ, symm_su2AutOfLinear_apply, rotYZMap, LinearMap.coe_mk,
          AddHom.coe_mk, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1_coord
        have hρ_sq : v 1 / ρ * v 1 + v 2 / ρ * v 2 = ρ := by
          field_simp [hρ_ne]
          exact (Real.sq_sqrt hpos.le).symm
        change v 1 / ρ * v 1 + v 2 / ρ * v 2 = 0 at h1_coord
        linarith
      · simp only [F₁, su2RotYZ, symm_su2AutOfLinear_apply, rotYZMap, LinearMap.coe_mk,
          AddHom.coe_mk]
        change -(v 2 / ρ) * v 1 + v 1 / ρ * v 2 = 0
        ring
  obtain ⟨F₁, hw_ne, hw2⟩ := step1
  let w := TauCeti.suTwoEquiv.symm (F₁ X)
  have hw01_ne : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by
    intro h0
    have hw0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have hw1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    apply hw_ne
    ext i; fin_cases i <;> assumption
  have hw_pos : 0 < w 0 ^ 2 + w 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hw01_ne)
  let r := Real.sqrt (w 0 ^ 2 + w 1 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hw_pos
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hcs2 : (w 0 / r) ^ 2 + (w 1 / r) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hw_pos.le, div_self hw01_ne]
  let F₂ := su2RotXY (w 0 / r) (w 1 / r) hcs2
  refine ⟨F₁.trans F₂, r, hr_ne, ?_⟩
  apply TauCeti.suTwoEquiv.symm.injective
  have hr_eq : w 0 / r * w 0 + w 1 / r * w 1 = r := by
    field_simp [hr_ne]
    exact (Real.sq_sqrt hw_pos.le).symm
  have hlhs : TauCeti.suTwoEquiv.symm ((F₁.trans F₂) X) = rotXYMap (w 0 / r) (w 1 / r) w := by
    simp [F₂, su2RotXY, w]
  have hrhs : TauCeti.suTwoEquiv.symm (r • su2StdBasis 0) = ![r, 0, 0] := by
    simp only [su2StdBasis, map_smul, LinearEquiv.symm_apply_apply]
    ext i; fin_cases i <;> simp
  rw [hlhs, hrhs]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, rotXYMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero]
    exact hr_eq
  · simp [rotXYMap]; ring
  · exact hw2

/-- `TauCeti.SU2.lieAlgebra` is a simple real Lie algebra. -/
scoped instance instIsSimpleSU2LieAlgebra : LieAlgebra.IsSimple ℝ TauCeti.SU2.lieAlgebra where
  non_abelian h := by
    have h01 : ⁅su2StdBasis 0, su2StdBasis 1⁆ = 0 := trivial_lie_zero _ _ _ _
    simp only [su2StdBasis, TauCeti.lie_suTwoEquiv] at h01
    have hvec := TauCeti.suTwoEquiv.injective (h01.trans (map_zero _).symm)
    have h2 := congrFun hvec 2
    simp [crossProduct] at h2
  eq_bot_or_eq_top I := by
    by_cases hI : I = ⊥
    · exact Or.inl hI
    · right
      have hI_sub : I.toSubmodule ≠ ⊥ := fun h ↦ hI ((LieSubmodule.toSubmodule_eq_bot _).mp h)
      obtain ⟨X, hXI, hX_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_sub
      obtain ⟨F, α, hα, hFX⟩ := exists_aut_su2_eq_smul_e1 hX_ne
      let J : LieIdeal ℝ TauCeti.SU2.lieAlgebra := I.map F.toLieHom
      have he0 : su2StdBasis 0 ∈ J := by
        have h1 : α • su2StdBasis 0 ∈ J := hFX ▸ LieIdeal.mem_map hXI
        simpa [inv_smul_smul₀ hα] using J.smul_mem α⁻¹ h1
      have he2 : su2StdBasis 2 ∈ J := by
        have hbr : ⁅su2StdBasis 1, su2StdBasis 0⁆ = -su2StdBasis 2 := by
          simp only [su2StdBasis, TauCeti.lie_suTwoEquiv, ← map_neg]
          congr 1; ext i; fin_cases i <;> simp [crossProduct]
        simpa [hbr] using J.neg_mem (J.lie_mem (x := su2StdBasis 1) he0)
      have he1 : su2StdBasis 1 ∈ J := by
        have hbr : ⁅su2StdBasis 2, su2StdBasis 0⁆ = su2StdBasis 1 := by
          simp only [su2StdBasis, TauCeti.lie_suTwoEquiv]
          congr 1; ext i; fin_cases i <;> simp [crossProduct]
        rw [← hbr, ← lie_skew (su2StdBasis 2) (su2StdBasis 0)]
        exact J.neg_mem (J.lie_mem (x := su2StdBasis 0) he2)
      have hJ_top : J = ⊤ := by
        rw [eq_top_iff]
        intro Y _
        obtain ⟨u, rfl⟩ := TauCeti.suTwoEquiv.surjective Y
        have hu : TauCeti.suTwoEquiv u =
            u 0 • su2StdBasis 0 + u 1 • su2StdBasis 1 + u 2 • su2StdBasis 2 := by
          simp only [su2StdBasis, ← map_smul, ← map_add]
          congr 1; ext i; fin_cases i <;> simp
        rw [hu]
        exact J.add_mem (J.add_mem (J.smul_mem _ he0) (J.smul_mem _ he1)) (J.smul_mem _ he2)
      rw [eq_top_iff]
      intro Z _
      have hFZ : F Z ∈ J := hJ_top ▸ LieSubmodule.mem_top (F Z)
      obtain ⟨⟨W, hWI⟩, hFW⟩ := LieIdeal.mem_map_of_surjective F.surjective hFZ
      rwa [← F.injective hFW]

/-- `TauCeti.SU2.lieAlgebra` contains no 2-dimensional Lie subalgebra. -/
theorem not_finrank_eq_two_lieSubalgebra_su2 (H : LieSubalgebra ℝ TauCeti.SU2.lieAlgebra) :
    Module.finrank ℝ H ≠ 2 := by
  intro hdim
  have hH_ne : H.toSubmodule ≠ ⊥ := by
    intro h
    have hd : Module.finrank ℝ H.toSubmodule = 2 := hdim
    rw [h, finrank_bot] at hd
    omega
  obtain ⟨X, hXH, hX_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH_ne
  obtain ⟨F, α, hα, hFX⟩ := exists_aut_su2_eq_smul_e1 hX_ne
  let H' : LieSubalgebra ℝ TauCeti.SU2.lieAlgebra := H.map F.toLieHom
  have hdim' : Module.finrank ℝ H'.toSubmodule = 2 := by
    have heq : H'.toSubmodule = H.toSubmodule.map F.toLinearEquiv.toLinearMap := rfl
    rw [heq, LinearEquiv.finrank_map_eq]
    exact hdim
  have he0 : su2StdBasis 0 ∈ H' := by
    have h1 : α • su2StdBasis 0 ∈ H' :=
      hFX ▸ show F X ∈ H'.toSubmodule from Submodule.mem_map.mpr ⟨X, hXH, rfl⟩
    simpa [inv_smul_smul₀ hα] using H'.smul_mem α⁻¹ h1
  have hnot_span : ∃ Y ∈ H', Y ∉ ℝ ∙ su2StdBasis 0 := by
    by_contra! hall
    let f0 : ℝ →ₗ[ℝ] TauCeti.SU2.lieAlgebra :=
      { toFun t := t • su2StdBasis 0
        map_add' a b := add_smul a b _
        map_smul' a b := by simp [mul_smul] }
    have hle_rng : H'.toSubmodule ≤ LinearMap.range f0 := fun Y hY ↦ by
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hall Y hY)
      exact ⟨t, ht⟩
    have hle_dim : Module.finrank ℝ H'.toSubmodule ≤ 1 :=
      (Submodule.finrank_mono hle_rng).trans
        ((LinearMap.finrank_range_le f0).trans (le_of_eq (Module.finrank_self ℝ)))
    omega
  obtain ⟨Y, hYH', hY_not⟩ := hnot_span
  let u := TauCeti.suTwoEquiv.symm Y
  let Y' := Y - u 0 • su2StdBasis 0
  have hY'_mem : Y' ∈ H' := H'.sub_mem hYH' (H'.smul_mem (u 0) he0)
  let b := u 1
  let c := u 2
  have hY'_eq : Y' = TauCeti.suTwoEquiv ![0, b, c] := by
    apply TauCeti.suTwoEquiv.symm.injective
    ext i; fin_cases i <;> simp [Y', u, b, c, su2StdBasis]
  have hbc_ne : b ^ 2 + c ^ 2 ≠ 0 := by
    intro h0
    have hb0 : b = 0 := by nlinarith [sq_nonneg b, sq_nonneg c]
    have hc0 : c = 0 := by nlinarith [sq_nonneg b, sq_nonneg c]
    have hY_eq : Y = u 0 • su2StdBasis 0 := by
      have : Y' = 0 := by rw [hY'_eq, hb0, hc0]; simp
      exact sub_eq_zero.mp this
    exact hY_not (hY_eq ▸
      Submodule.smul_mem _ (u 0) (Submodule.mem_span_singleton_self (su2StdBasis 0)))
  let Z := ⁅su2StdBasis 0, Y'⁆
  have hZ_mem : Z ∈ H' := H'.lie_mem he0 hY'_mem
  have hZ_eq : Z = TauCeti.suTwoEquiv ![0, -c, b] := by
    rw [show Z = ⁅su2StdBasis 0, Y'⁆ from rfl, hY'_eq, su2StdBasis, TauCeti.lie_suTwoEquiv]
    congr 1; ext i; fin_cases i <;> simp [crossProduct]
  have htop : H'.toSubmodule = ⊤ := by
    rw [eq_top_iff]
    intro W _
    obtain ⟨w, rfl⟩ := TauCeti.suTwoEquiv.surjective W
    let r₁ := (b * w 1 + c * w 2) / (b ^ 2 + c ^ 2)
    let r₂ := (-c * w 1 + b * w 2) / (b ^ 2 + c ^ 2)
    have he0_eq : su2StdBasis 0 = TauCeti.suTwoEquiv ![1, 0, 0] := by
      rw [su2StdBasis]; congr 1; ext i; fin_cases i <;> simp
    have hw_eq : TauCeti.suTwoEquiv w = w 0 • su2StdBasis 0 + r₁ • Y' + r₂ • Z := by
      rw [he0_eq, hY'_eq, hZ_eq, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
      congr 1
      ext i
      fin_cases i
      · simp
      · simp [r₁, r₂]; field_simp [hbc_ne]; ring
      · simp [r₁, r₂]; field_simp [hbc_ne]; ring
    rw [hw_eq]
    exact add_mem (add_mem (H'.smul_mem _ he0) (H'.smul_mem _ hY'_mem)) (H'.smul_mem _ hZ_mem)
  rw [htop, finrank_top, TauCeti.SU2.finrank_lieAlgebra] at hdim'
  omega

private def cotangentCongr {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (e : L₁ ≃ₗ⁅ℝ⁆ L₂) :
    CotangentLieAlgebra ℝ L₁ ≃ₗ⁅ℝ⁆ CotangentLieAlgebra ℝ L₂ where
  toFun x := CotangentLieAlgebra.mk (e x.act) (x.dual.comp e.symm.toLinearMap)
  map_add' x y := CotangentLieAlgebra.ext (by simp [map_add]) (by ext w; simp)
  map_smul' c x := CotangentLieAlgebra.ext (by simp [map_smul]) (by ext w; simp)
  map_lie' {x y} := by
    refine CotangentLieAlgebra.ext (by simp [e.map_lie]) ?_
    ext w
    simp only [CotangentLieAlgebra.dual_mk, CotangentLieAlgebra.dual_lie_apply,
      CotangentLieAlgebra.act_mk, LinearMap.comp_apply, LieHom.coe_toLinearMap,
      LieEquiv.coe_toLieHom]
    have hx : e.symm ⁅e x.act, w⁆ = ⁅x.act, e.symm w⁆ := by
      rw [e.symm.map_lie, e.symm_apply_apply]
    have hy : e.symm ⁅e y.act, w⁆ = ⁅y.act, e.symm w⁆ := by
      rw [e.symm.map_lie, e.symm_apply_apply]
    rw [hx, hy]
  invFun y := CotangentLieAlgebra.mk (e.symm y.act) (y.dual.comp e.toLinearMap)
  left_inv x := CotangentLieAlgebra.ext (by simp) (by ext w; simp)
  right_inv y := CotangentLieAlgebra.ext (by simp) (by ext w; simp)

@[simp]
private lemma act_cotangentCongr {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (e : L₁ ≃ₗ⁅ℝ⁆ L₂) (x : CotangentLieAlgebra ℝ L₁) :
    (cotangentCongr e x).act = e x.act := (rfl)

@[simp]
private lemma dual_cotangentCongr_apply {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (e : L₁ ≃ₗ⁅ℝ⁆ L₂) (x : CotangentLieAlgebra ℝ L₁) (w : L₂) :
    (cotangentCongr e x).dual w = x.dual (e.symm w) := (rfl)

@[simp]
private lemma symm_cotangentCongr {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (e : L₁ ≃ₗ⁅ℝ⁆ L₂) :
    (cotangentCongr e).symm = cotangentCongr e.symm :=
  LieEquiv.ext fun _ ↦ CotangentLieAlgebra.ext rfl rfl

private lemma metric_cotangentCongr {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (e : L₁ ≃ₗ⁅ℝ⁆ L₂) (x y : CotangentLieAlgebra ℝ L₁) :
    CotangentLieAlgebra.metric ℝ L₂ (cotangentCongr e x) (cotangentCongr e y) =
      CotangentLieAlgebra.metric ℝ L₁ x y := by
  simp

private lemma orthogonal_map_cotangentCongr {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (e : L₁ ≃ₗ⁅ℝ⁆ L₂)
    (W : Submodule ℝ (CotangentLieAlgebra ℝ L₁)) :
    (CotangentLieAlgebra.metric ℝ L₂).orthogonal (W.map (cotangentCongr e).toLinearMap) =
      ((CotangentLieAlgebra.metric ℝ L₁).orthogonal W).map (cotangentCongr e).toLinearMap := by
  ext y
  rw [(CotangentLieAlgebra.metric ℝ L₂).mem_orthogonal_iff, Submodule.mem_map]
  constructor
  · intro hy
    refine ⟨(cotangentCongr e).symm y,
      (CotangentLieAlgebra.metric ℝ L₁).mem_orthogonal_iff.mpr fun x hx ↦ ?_,
      (cotangentCongr e).apply_symm_apply y⟩
    have h := hy (cotangentCongr e x) ⟨x, hx, rfl⟩
    have h2 : cotangentCongr e ((cotangentCongr e).symm y) = y :=
      (cotangentCongr e).apply_symm_apply y
    rw [← metric_cotangentCongr e x ((cotangentCongr e).symm y), h2]
    exact h
  · rintro ⟨z, hz, rfl⟩ w ⟨x, hx, rfl⟩
    change CotangentLieAlgebra.metric ℝ L₂ (cotangentCongr e x) (cotangentCongr e z) = 0
    rw [metric_cotangentCongr]
    exact ((CotangentLieAlgebra.metric ℝ L₁).mem_orthogonal_iff.mp hz) x hx

private lemma map_cotangentCongr_degenerate_iff {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (e : L₁ ≃ₗ⁅ℝ⁆ L₂)
    (W : Submodule ℝ (CotangentLieAlgebra ℝ L₁)) :
    W.map (cotangentCongr e).toLinearMap ⊓
        (CotangentLieAlgebra.metric ℝ L₂).orthogonal (W.map (cotangentCongr e).toLinearMap) ≠ ⊥ ↔
      W ⊓ (CotangentLieAlgebra.metric ℝ L₁).orthogonal W ≠ ⊥ := by
  rw [orthogonal_map_cotangentCongr,
    ← Submodule.map_inf (cotangentCongr e).toLinearMap (cotangentCongr e).injective]
  constructor
  · intro hne hbot
    rw [hbot, Submodule.map_bot] at hne
    exact hne rfl
  · intro hne hbot
    apply hne
    rw [eq_bot_iff]
    intro x hx
    have hm : cotangentCongr e x ∈ (⊥ : Submodule ℝ (CotangentLieAlgebra ℝ L₂)) :=
      hbot ▸ ⟨x, hx, rfl⟩
    rw [Submodule.mem_bot] at hm
    rw [Submodule.mem_bot]
    exact (cotangentCongr e).injective (hm.trans (map_zero _).symm)

/-! ### Coordinate Lie algebra model `SU2Vec` (`ℝ³` with cross-product bracket) -/

@[ext]
private structure SU2Vec where
  vec : Fin 3 → ℝ

private instance : Zero SU2Vec := ⟨⟨0⟩⟩
private instance : Add SU2Vec := ⟨fun x y ↦ ⟨x.vec + y.vec⟩⟩
private instance : Neg SU2Vec := ⟨fun x ↦ ⟨-x.vec⟩⟩
private instance : Sub SU2Vec := ⟨fun x y ↦ ⟨x.vec - y.vec⟩⟩
private instance {S : Type*} [SMul S ℝ] : SMul S SU2Vec := ⟨fun c x ↦ ⟨c • x.vec⟩⟩

@[simp] private lemma su2Vec_zero : (0 : SU2Vec).vec = 0 := (rfl)
@[simp] private lemma su2Vec_add (x y : SU2Vec) : (x + y).vec = x.vec + y.vec := (rfl)
@[simp] private lemma su2Vec_neg (x : SU2Vec) : (-x).vec = -x.vec := (rfl)
@[simp] private lemma su2Vec_sub (x y : SU2Vec) : (x - y).vec = x.vec - y.vec := (rfl)
@[simp] private lemma su2Vec_smul {S : Type*} [SMul S ℝ] (c : S) (x : SU2Vec) :
    (c • x).vec = c • x.vec := (rfl)

private instance : AddCommGroup SU2Vec where
  add_assoc _ _ _ := SU2Vec.ext (add_assoc _ _ _)
  zero_add _ := SU2Vec.ext (zero_add _)
  add_zero _ := SU2Vec.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := SU2Vec.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := SU2Vec.ext (sub_eq_add_neg _ _)
  add_comm _ _ := SU2Vec.ext (add_comm _ _)

private instance : Module ℝ SU2Vec where
  one_smul _ := SU2Vec.ext (one_smul ℝ _)
  mul_smul r s _ := SU2Vec.ext (mul_smul r s _)
  smul_zero r := SU2Vec.ext (smul_zero r)
  smul_add r _ _ := SU2Vec.ext (smul_add r _ _)
  add_smul r s _ := SU2Vec.ext (add_smul r s _)
  zero_smul _ := SU2Vec.ext (zero_smul ℝ _)

private def su2VecEquivFun : SU2Vec ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := x.vec
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : FiniteDimensional ℝ SU2Vec :=
  Module.Finite.equiv su2VecEquivFun.symm

private lemma finrank_su2Vec : Module.finrank ℝ SU2Vec = 3 := by
  rw [su2VecEquivFun.finrank_eq, Module.finrank_fin_fun]

private instance : Bracket SU2Vec SU2Vec := ⟨fun u v ↦ ⟨u.vec ⨯₃ v.vec⟩⟩

@[simp]
private lemma su2Vec_lie (u v : SU2Vec) : (⁅u, v⁆ : SU2Vec).vec = u.vec ⨯₃ v.vec := (rfl)

private instance : LieRing SU2Vec where
  add_lie x y z := by ext i; fin_cases i <;> simp [crossProduct]
  lie_add x y z := by ext i; fin_cases i <;> simp [crossProduct] <;> ring
  lie_self x := by ext i; fin_cases i <;> simp [crossProduct] <;> ring
  leibniz_lie x y z := by ext i; fin_cases i <;> simp [crossProduct] <;> ring

private instance : LieAlgebra ℝ SU2Vec where
  lie_smul c x y := by ext i; fin_cases i <;> simp [crossProduct]

@[simp]
private lemma crossProduct_zero (u v : Fin 3 → ℝ) :
    (u ⨯₃ v) 0 = u 1 * v 2 - u 2 * v 1 := by
  simp [crossProduct]

@[simp]
private lemma crossProduct_one (u v : Fin 3 → ℝ) :
    (u ⨯₃ v) 1 = u 2 * v 0 - u 0 * v 2 := by
  simp [crossProduct]

@[simp]
private lemma crossProduct_two (u v : Fin 3 → ℝ) :
    (u ⨯₃ v) 2 = u 0 * v 1 - u 1 * v 0 := by
  simp [crossProduct]

private def su2VecLieEquiv : SU2Vec ≃ₗ⁅ℝ⁆ TauCeti.SU2.lieAlgebra where
  toFun u := TauCeti.suTwoEquiv u.vec
  map_add' u v := map_add TauCeti.suTwoEquiv u.vec v.vec
  map_smul' c u := map_smul TauCeti.suTwoEquiv c u.vec
  map_lie' {u v} := (TauCeti.lie_suTwoEquiv u.vec v.vec).symm
  invFun X := ⟨TauCeti.suTwoEquiv.symm X⟩
  left_inv u := SU2Vec.ext (TauCeti.suTwoEquiv.symm_apply_apply u.vec)
  right_inv X := TauCeti.suTwoEquiv.apply_symm_apply X

@[simp]
private lemma su2VecLieEquiv_apply (u : SU2Vec) :
    su2VecLieEquiv u = TauCeti.suTwoEquiv u.vec := (rfl)

@[simp]
private lemma su2VecLieEquiv_symm_vec (X : TauCeti.SU2.lieAlgebra) :
    (su2VecLieEquiv.symm X).vec = TauCeti.suTwoEquiv.symm X := (rfl)

private def su2VecBasis (i : Fin 3) : SU2Vec := ⟨Pi.single i 1⟩

private def su2VecDual (i : Fin 3) : Module.Dual ℝ SU2Vec where
  toFun u := u.vec i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private lemma su2VecDual_apply (i : Fin 3) (u : SU2Vec) : su2VecDual i u = u.vec i := (rfl)

private lemma su2Vec_eq_sum (u : SU2Vec) :
    u = u.vec 0 • su2VecBasis 0 + u.vec 1 • su2VecBasis 1 + u.vec 2 • su2VecBasis 2 := by
  ext i; fin_cases i <;> simp [su2VecBasis]

private lemma su2VecDual_eq_sum (α : Module.Dual ℝ SU2Vec) :
    α = α (su2VecBasis 0) • su2VecDual 0 + α (su2VecBasis 1) • su2VecDual 1 +
      α (su2VecBasis 2) • su2VecDual 2 := by
  ext u
  conv_lhs => rw [su2Vec_eq_sum u]
  simp [map_add, map_smul, mul_comm]

private lemma exists_aut_su2Vec_eq_smul_e0 {u : SU2Vec} (hu : u ≠ 0) :
    ∃ (F : SU2Vec ≃ₗ⁅ℝ⁆ SU2Vec) (α : ℝ), α ≠ 0 ∧ F u = α • su2VecBasis 0 := by
  have hX : su2VecLieEquiv u ≠ 0 := fun h0 ↦
    hu (su2VecLieEquiv.injective (h0.trans (map_zero _).symm))
  obtain ⟨F, α, hα, hFX⟩ := exists_aut_su2_eq_smul_e1 hX
  refine ⟨su2VecLieEquiv.trans (F.trans su2VecLieEquiv.symm), α, hα, ?_⟩
  change su2VecLieEquiv.symm (F (su2VecLieEquiv u)) = α • su2VecBasis 0
  rw [hFX, map_smul]
  congr 1
  apply SU2Vec.ext
  rw [su2VecLieEquiv_symm_vec, su2StdBasis, TauCeti.suTwoEquiv.symm_apply_apply]
  rfl

private instance instIsSimpleSU2Vec : LieAlgebra.IsSimple ℝ SU2Vec where
  non_abelian h := by
    have h0 : (⁅su2VecBasis 0, su2VecBasis 1⁆ : SU2Vec).vec 2 = 0 := by
      rw [trivial_lie_zero]; rfl
    simp [su2VecBasis] at h0
  eq_bot_or_eq_top I := by
    by_cases hI : I = ⊥
    · exact Or.inl hI
    · right
      have hI_sub : I.toSubmodule ≠ ⊥ := fun h ↦ hI ((LieSubmodule.toSubmodule_eq_bot _).mp h)
      obtain ⟨u, huI, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_sub
      obtain ⟨F, α, hα, hFu⟩ := exists_aut_su2Vec_eq_smul_e0 hu_ne
      let J : LieIdeal ℝ SU2Vec := I.map F.toLieHom
      have he0 : su2VecBasis 0 ∈ J := by
        have h1 : α • su2VecBasis 0 ∈ J := hFu ▸ LieIdeal.mem_map huI
        simpa [inv_smul_smul₀ hα] using J.smul_mem α⁻¹ h1
      have he2 : su2VecBasis 2 ∈ J := by
        have hbr : ⁅su2VecBasis 1, su2VecBasis 0⁆ = -su2VecBasis 2 := by
          ext i; fin_cases i <;> simp [su2VecBasis]
        simpa [hbr] using J.neg_mem (J.lie_mem (x := su2VecBasis 1) he0)
      have he1 : su2VecBasis 1 ∈ J := by
        have hbr : ⁅su2VecBasis 2, su2VecBasis 0⁆ = su2VecBasis 1 := by
          ext i; fin_cases i <;> simp [su2VecBasis]
        rw [← hbr, ← lie_skew (su2VecBasis 2) (su2VecBasis 0)]
        exact J.neg_mem (J.lie_mem (x := su2VecBasis 0) he2)
      have hJ_top : J = ⊤ := by
        rw [eq_top_iff]
        intro w _
        rw [su2Vec_eq_sum w]
        exact J.add_mem (J.add_mem (J.smul_mem _ he0) (J.smul_mem _ he1)) (J.smul_mem _ he2)
      rw [eq_top_iff]
      intro z _
      have hFz : F z ∈ J := hJ_top ▸ LieSubmodule.mem_top (F z)
      obtain ⟨⟨w, hwI⟩, hFw⟩ := LieIdeal.mem_map_of_surjective F.surjective hFz
      rwa [← F.injective hFw]

private lemma not_finrank_eq_two_su2Vec (K : LieSubalgebra ℝ SU2Vec) :
    Module.finrank ℝ K ≠ 2 := by
  intro h2
  let K' := K.map su2VecLieEquiv.toLieHom
  have hd : Module.finrank ℝ K' = 2 := by
    change Module.finrank ℝ (K.toSubmodule.map su2VecLieEquiv.toLinearEquiv.toLinearMap) = 2
    rw [LinearEquiv.finrank_map_eq]
    exact h2
  exact not_finrank_eq_two_lieSubalgebra_su2 K' hd

private def su2VecSndRes (H : LieSubalgebra ℝ (CotangentLieAlgebra ℝ SU2Vec)) :
    H →ₗ[ℝ] Module.Dual ℝ SU2Vec where
  toFun z := z.1.dual
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma comap_inl_finrank_su2Vec (H : LieSubalgebra ℝ (CotangentLieAlgebra ℝ SU2Vec)) :
    Module.finrank ℝ (H.comap (CotangentLieAlgebra.inl (K := ℝ) (L := SU2Vec))) =
      Module.finrank ℝ (LinearMap.ker (su2VecSndRes H)) := by
  let eKer : (H.comap (CotangentLieAlgebra.inl (K := ℝ) (L := SU2Vec))) ≃ₗ[ℝ]
      LinearMap.ker (su2VecSndRes H) :=
    { toFun u := ⟨⟨CotangentLieAlgebra.inl u.1, u.2⟩, CotangentLieAlgebra.dual_inl u.1⟩
      map_add' u v := Subtype.ext (Subtype.ext (map_add _ u.1 v.1))
      map_smul' c u := Subtype.ext (Subtype.ext (map_smul _ c u.1))
      invFun z := ⟨z.1.1.act, by
        have hz0 : z.1.1.dual = 0 := z.2
        have heq : CotangentLieAlgebra.inl z.1.1.act = z.1.1 :=
          CotangentLieAlgebra.ext (by simp) (by simp [hz0])
        change CotangentLieAlgebra.inl z.1.1.act ∈ H
        rw [heq]; exact z.1.2⟩
      left_inv u := Subtype.ext (by simp)
      right_inv z := Subtype.ext (Subtype.ext (CotangentLieAlgebra.ext (by simp)
        (by simp [show z.1.1.dual = 0 from z.2]))) }
  exact eKer.finrank_eq

private lemma snd_inj_on_orth_su2Vec
    (H : LieSubalgebra ℝ (CotangentLieAlgebra ℝ SU2Vec))
    (hdim : Module.finrank ℝ H = 4)
    (hK : Module.finrank ℝ (H.comap (CotangentLieAlgebra.inl (K := ℝ) (L := SU2Vec))) = 1)
    {z : CotangentLieAlgebra ℝ SU2Vec}
    (hz : z ∈ (CotangentLieAlgebra.metric ℝ SU2Vec).orthogonal H.toSubmodule)
    (hdual : z.dual = 0) : z = 0 := by
  let M := CotangentLieAlgebra.metric ℝ SU2Vec
  by_contra hz_ne
  have hact_ne : z.act ≠ 0 := fun hf0 ↦ hz_ne (CotangentLieAlgebra.ext hf0 hdual)
  let ev : Module.Dual ℝ SU2Vec →ₗ[ℝ] ℝ :=
    { toFun α := α z.act, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hrng_ker : LinearMap.range (su2VecSndRes H) ≤ LinearMap.ker ev := by
    rintro _ ⟨y, rfl⟩
    have hm := (M.mem_orthogonal_iff.mp hz) y.1 y.2
    rw [CotangentLieAlgebra.metric_apply, hdual, LinearMap.zero_apply, add_zero] at hm
    exact hm
  have hsurj_ev : LinearMap.range ev = ⊤ := by
    rw [eq_top_iff]
    intro r _
    have hne : ∃ i : Fin 3, z.act.vec i ≠ 0 := by
      by_contra! hall
      exact hact_ne (SU2Vec.ext (funext hall))
    obtain ⟨i, hi⟩ := hne
    refine ⟨(r / z.act.vec i) • su2VecDual i, ?_⟩
    simp [ev, div_mul_cancel₀ r hi]
  have hker_ev : Module.finrank ℝ (LinearMap.ker ev) = 2 := by
    have hr := LinearMap.finrank_range_add_finrank_ker ev
    rw [hsurj_ev, finrank_top, Module.finrank_self, Subspace.dual_finrank_eq, finrank_su2Vec] at hr
    omega
  have hrk := LinearMap.finrank_range_add_finrank_ker (su2VecSndRes H)
  have hle_rng := Submodule.finrank_mono hrng_ker
  rw [hdim, ← comap_inl_finrank_su2Vec H, hK] at hrk
  omega

private lemma not_finrank_eq_five_su2Vec (H : LieSubalgebra ℝ (CotangentLieAlgebra ℝ SU2Vec)) :
    Module.finrank ℝ H ≠ 5 := by
  intro hdim
  have hrk := LinearMap.finrank_range_add_finrank_ker (su2VecSndRes H)
  have hrng_le : Module.finrank ℝ (LinearMap.range (su2VecSndRes H)) ≤ 3 :=
    (Submodule.finrank_le _).trans (by rw [Subspace.dual_finrank_eq, finrank_su2Vec])
  have hK_le : Module.finrank ℝ (H.comap (CotangentLieAlgebra.inl (K := ℝ) (L := SU2Vec))) ≤ 3 := by
    rw [← finrank_su2Vec]
    exact Submodule.finrank_le
      (H.comap (CotangentLieAlgebra.inl (K := ℝ) (L := SU2Vec))).toSubmodule
  rw [← comap_inl_finrank_su2Vec H, hdim] at hrk
  have hK_ne2 : Module.finrank ℝ (H.comap (CotangentLieAlgebra.inl (K := ℝ) (L := SU2Vec))) ≠ 2 :=
    not_finrank_eq_two_su2Vec _
  have hK_eq3 : Module.finrank ℝ (H.comap (CotangentLieAlgebra.inl (K := ℝ) (L := SU2Vec))) = 3 :=
    by omega
  have hK_top : H.comap (CotangentLieAlgebra.inl (K := ℝ) (L := SU2Vec)) = ⊤ := by
    have htop_sub : (H.comap (CotangentLieAlgebra.inl (K := ℝ) (L := SU2Vec))).toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hK_eq3.trans finrank_su2Vec.symm)
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ show x ∈ (H.comap _).toSubmodule from
      htop_sub ▸ Submodule.mem_top⟩
  exact CotangentLieAlgebra.comap_inl_ne_top_of_finrank_between H
    (by rw [finrank_su2Vec, hdim]; omega) (by rw [finrank_su2Vec, hdim]; omega) hK_top

private def su2VecCanonicalFour : LieSubalgebra ℝ (CotangentLieAlgebra ℝ SU2Vec) where
  carrier := {z | z.act.vec 1 = 0 ∧ z.act.vec 2 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  smul_mem' c _ hx := ⟨by simp [hx.1], by simp [hx.2]⟩
  lie_mem' hx hy := ⟨by simp [hx.2, hy.2], by simp [hx.1, hy.1]⟩

private lemma four_deg_su2Vec_b_eq_zero
    (H' : LieSubalgebra ℝ (CotangentLieAlgebra ℝ SU2Vec))
    (w₁ w₂ : CotangentLieAlgebra ℝ SU2Vec)
    (hw₂P : w₂ ∈ (CotangentLieAlgebra.metric ℝ SU2Vec).orthogonal H'.toSubmodule)
    (hw₁_dual : w₁.dual = su2VecDual 1)
    (hP_span : ∀ p ∈ (CotangentLieAlgebra.metric ℝ SU2Vec).orthogonal H'.toSubmodule,
      p = p.dual (su2VecBasis 1) • w₁ + p.dual (su2VecBasis 2) • w₂)
    (b : ℝ)
    (hw₁_act : w₁.act = ⟨![0, 0, -b]⟩)
    (hw₂_act : w₂.act = ⟨![0, b, 0]⟩)
    (hMw12 : CotangentLieAlgebra.metric ℝ SU2Vec w₁ w₂ = 0) :
    b = 0 := by
  let M := CotangentLieAlgebra.metric ℝ SU2Vec
  have hM : IsQuadraticLieForm M := inferInstance
  have hH'_orth : H'.toSubmodule = M.orthogonal (M.orthogonal H'.toSubmodule) :=
    (M.orthogonal_orthogonal hM.nondegenerate hM.isRefl H'.toSubmodule).symm
  have hinr0_mem : CotangentLieAlgebra.inr (su2VecDual 0) ∈ H' := by
    change CotangentLieAlgebra.inr (su2VecDual 0) ∈ H'.toSubmodule
    exact hH'_orth ▸ (M.mem_orthogonal_iff.mpr fun p hp ↦ by
      have hm1 : M w₁ (CotangentLieAlgebra.inr (su2VecDual 0)) = 0 := by
        rw [show M = CotangentLieAlgebra.metric ℝ SU2Vec from rfl, CotangentLieAlgebra.metric_apply,
          CotangentLieAlgebra.act_inr, CotangentLieAlgebra.dual_inr, map_zero, zero_add, hw₁_act]
        simp
      have hm2 : M w₂ (CotangentLieAlgebra.inr (su2VecDual 0)) = 0 := by
        rw [show M = CotangentLieAlgebra.metric ℝ SU2Vec from rfl, CotangentLieAlgebra.metric_apply,
          CotangentLieAlgebra.act_inr, CotangentLieAlgebra.dual_inr, map_zero, zero_add, hw₂_act]
        simp
      rw [hP_span p hp, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, hm1, hm2, smul_zero, smul_zero, add_zero])
  have hw₁_mem : w₁ ∈ H' := by
    change w₁ ∈ H'.toSubmodule
    exact hH'_orth ▸ (M.mem_orthogonal_iff.mpr fun p hp ↦ by
      have hm1 : M w₁ w₁ = 0 := by
        rw [show M = CotangentLieAlgebra.metric ℝ SU2Vec from rfl, CotangentLieAlgebra.metric_apply,
          hw₁_act, hw₁_dual]
        simp
      rw [hP_span p hp, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, hM.isSymm.eq w₂ w₁, hm1, hMw12, smul_zero, smul_zero, add_zero])
  have hbr_mem : ⁅CotangentLieAlgebra.inr (su2VecDual 0), w₁⁆ ∈ H'.toSubmodule :=
    H'.lie_mem hinr0_mem hw₁_mem
  have hm := (M.mem_orthogonal_iff.mp (hH'_orth ▸ hbr_mem)) w₂ hw₂P
  have hm' : b * b = 0 := by
    rw [show M = CotangentLieAlgebra.metric ℝ SU2Vec from rfl, CotangentLieAlgebra.metric_apply,
      LieAlgebra.DoubleExtension.lie_act, CotangentLieAlgebra.act_inr, zero_lie, map_zero,
      zero_add, CotangentLieAlgebra.dual_lie_apply, CotangentLieAlgebra.act_inr, zero_lie,
      map_zero, neg_zero, zero_add, CotangentLieAlgebra.dual_inr, hw₁_act, hw₂_act] at hm
    simpa [su2VecDual_apply] using hm
  exact mul_self_eq_zero.mp hm'

private lemma four_deg_su2Vec_eq_canonical_aux
    (H' : LieSubalgebra ℝ (CotangentLieAlgebra ℝ SU2Vec))
    (w₁ w₂ : CotangentLieAlgebra ℝ SU2Vec)
    (hw₁P : w₁ ∈ (CotangentLieAlgebra.metric ℝ SU2Vec).orthogonal H'.toSubmodule)
    (hw₂P : w₂ ∈ (CotangentLieAlgebra.metric ℝ SU2Vec).orthogonal H'.toSubmodule)
    (hw₁_eq : w₁ = CotangentLieAlgebra.inr (su2VecDual 1))
    (hw₂_eq : w₂ = CotangentLieAlgebra.inr (su2VecDual 2))
    (hP_span : ∀ p ∈ (CotangentLieAlgebra.metric ℝ SU2Vec).orthogonal H'.toSubmodule,
      p = p.dual (su2VecBasis 1) • w₁ + p.dual (su2VecBasis 2) • w₂) :
    H' = su2VecCanonicalFour := by
  let M := CotangentLieAlgebra.metric ℝ SU2Vec
  have hM : IsQuadraticLieForm M := inferInstance
  have hH'_orth : H'.toSubmodule = M.orthogonal (M.orthogonal H'.toSubmodule) :=
    (M.orthogonal_orthogonal hM.nondegenerate hM.isRefl H'.toSubmodule).symm
  ext z
  change z ∈ H'.toSubmodule ↔ z.act.vec 1 = 0 ∧ z.act.vec 2 = 0
  rw [hH'_orth, M.mem_orthogonal_iff]
  constructor
  · intro hz
    have h1 := hz w₁ hw₁P
    have h2 := hz w₂ hw₂P
    rw [hw₁_eq, show M = CotangentLieAlgebra.metric ℝ SU2Vec from rfl,
      CotangentLieAlgebra.metric_apply, CotangentLieAlgebra.act_inr,
      CotangentLieAlgebra.dual_inr, map_zero, add_zero, su2VecDual_apply] at h1
    rw [hw₂_eq, show M = CotangentLieAlgebra.metric ℝ SU2Vec from rfl,
      CotangentLieAlgebra.metric_apply, CotangentLieAlgebra.act_inr,
      CotangentLieAlgebra.dual_inr, map_zero, add_zero, su2VecDual_apply] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨hz1, hz2⟩ p hp
    have hm1 : M (CotangentLieAlgebra.inr (su2VecDual 1)) z = 0 := by
      rw [show M = CotangentLieAlgebra.metric ℝ SU2Vec from rfl, CotangentLieAlgebra.metric_apply,
        CotangentLieAlgebra.act_inr, CotangentLieAlgebra.dual_inr, map_zero, add_zero,
        su2VecDual_apply, hz1]
    have hm2 : M (CotangentLieAlgebra.inr (su2VecDual 2)) z = 0 := by
      rw [show M = CotangentLieAlgebra.metric ℝ SU2Vec from rfl, CotangentLieAlgebra.metric_apply,
        CotangentLieAlgebra.act_inr, CotangentLieAlgebra.dual_inr, map_zero, add_zero,
        su2VecDual_apply, hz2]
    rw [hP_span p hp, hw₁_eq, hw₂_eq, map_add, map_smul, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, hm1, hm2, smul_zero, smul_zero, add_zero]

private lemma four_deg_su2Vec_of_orth_basis
    (H' : LieSubalgebra ℝ (CotangentLieAlgebra ℝ SU2Vec))
    (hdegH' : H'.toSubmodule ⊓
      (CotangentLieAlgebra.metric ℝ SU2Vec).orthogonal H'.toSubmodule ≠ ⊥)
    (w₁ w₂ : CotangentLieAlgebra ℝ SU2Vec)
    (hw₁P : w₁ ∈ (CotangentLieAlgebra.metric ℝ SU2Vec).orthogonal H'.toSubmodule)
    (hw₂P : w₂ ∈ (CotangentLieAlgebra.metric ℝ SU2Vec).orthogonal H'.toSubmodule)
    (hw₁_dual : w₁.dual = su2VecDual 1)
    (hw₂_dual : w₂.dual = su2VecDual 2)
    (hP_span : ∀ p ∈ (CotangentLieAlgebra.metric ℝ SU2Vec).orthogonal H'.toSubmodule,
      p = p.dual (su2VecBasis 1) • w₁ + p.dual (su2VecBasis 2) • w₂)
    (hbr_w₁ : ⁅CotangentLieAlgebra.inl (K := ℝ) (su2VecBasis 0), w₁⁆ = w₂)
    (hbr_w₂ : ⁅CotangentLieAlgebra.inl (K := ℝ) (su2VecBasis 0), w₂⁆ = -w₁) :
    H' = su2VecCanonicalFour := by
  let M := CotangentLieAlgebra.metric ℝ SU2Vec
  have hM : IsQuadraticLieForm M := inferInstance
  let a := w₁.act.vec 1
  let b := -(w₁.act.vec 2)
  have hw₂_act : w₂.act = ⟨![0, b, a]⟩ := by
    have hf := congrArg LieAlgebra.DoubleExtension.act hbr_w₁
    rw [← hf]
    ext i; fin_cases i <;> simp [su2VecBasis, a, b]
  have hw₁0 : w₁.act.vec 0 = 0 := by
    have hf := congrArg (fun q : CotangentLieAlgebra ℝ SU2Vec ↦ q.act.vec 0) hbr_w₂
    simp [su2VecBasis] at hf
    linarith only [hf]
  have hw₁_act : w₁.act = ⟨![0, a, -b]⟩ := by
    ext i; fin_cases i
    · exact hw₁0
    · rfl
    · simp [b]
  have hMw11 : M w₁ w₁ = 2 * a := by
    rw [show M = CotangentLieAlgebra.metric ℝ SU2Vec from rfl, CotangentLieAlgebra.metric_apply,
      hw₁_act, hw₁_dual]
    simp; ring
  have hMw22 : M w₂ w₂ = 2 * a := by
    rw [show M = CotangentLieAlgebra.metric ℝ SU2Vec from rfl, CotangentLieAlgebra.metric_apply,
      hw₂_act, hw₂_dual]
    simp; ring
  have hMw12 : M w₁ w₂ = 0 := by
    rw [show M = CotangentLieAlgebra.metric ℝ SU2Vec from rfl, CotangentLieAlgebra.metric_apply,
      hw₁_act, hw₁_dual, hw₂_act, hw₂_dual]
    simp
  have ha0 : a = 0 := by
    obtain ⟨z, ⟨hzH', hzP⟩, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdegH'
    have hz_eq := hP_span z hzP
    have hc_ne : z.dual (su2VecBasis 1) ≠ 0 ∨ z.dual (su2VecBasis 2) ≠ 0 := by
      by_contra! hall
      exact hz_ne (by rw [hz_eq, hall.1, hall.2, zero_smul, zero_smul, add_zero])
    have hm1 : M z w₁ = 0 := (M.mem_orthogonal_iff.mp hw₁P) z hzH'
    have hm2 : M z w₂ = 0 := (M.mem_orthogonal_iff.mp hw₂P) z hzH'
    rw [hz_eq, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hM.isSymm.eq w₂ w₁, hMw11, hMw12,
      mul_zero, add_zero] at hm1
    rw [hz_eq, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hMw12, hMw22, mul_zero, zero_add] at hm2
    rcases hc_ne with hc1 | hc2
    · linarith only [(mul_eq_zero.mp hm1).resolve_left hc1]
    · linarith only [(mul_eq_zero.mp hm2).resolve_left hc2]
  have hb0 : b = 0 :=
    four_deg_su2Vec_b_eq_zero H' w₁ w₂ hw₂P hw₁_dual hP_span b
      (by simpa [ha0] using hw₁_act) (by simpa [ha0] using hw₂_act) hMw12
  have hw₁_eq : w₁ = CotangentLieAlgebra.inr (su2VecDual 1) := by
    refine CotangentLieAlgebra.ext ?_ (hw₁_dual.trans (CotangentLieAlgebra.dual_inr _).symm)
    rw [CotangentLieAlgebra.act_inr, hw₁_act, ha0, hb0]
    ext i; fin_cases i <;> simp
  have hw₂_eq : w₂ = CotangentLieAlgebra.inr (su2VecDual 2) := by
    refine CotangentLieAlgebra.ext ?_ (hw₂_dual.trans (CotangentLieAlgebra.dual_inr _).symm)
    rw [CotangentLieAlgebra.act_inr, hw₂_act, ha0, hb0]
    ext i; fin_cases i <;> simp
  exact four_deg_su2Vec_eq_canonical_aux H' w₁ w₂ hw₁P hw₂P hw₁_eq hw₂_eq hP_span

private lemma four_deg_su2Vec_eq_canonical
    (H' : LieSubalgebra ℝ (CotangentLieAlgebra ℝ SU2Vec))
    (hdimH' : Module.finrank ℝ H' = 4)
    (hdegH' : H'.toSubmodule ⊓
      (CotangentLieAlgebra.metric ℝ SU2Vec).orthogonal H'.toSubmodule ≠ ⊥)
    (he0_mem : CotangentLieAlgebra.inl (su2VecBasis 0) ∈ H')
    (hdimK' : Module.finrank ℝ (H'.comap (CotangentLieAlgebra.inl (K := ℝ) (L := SU2Vec))) = 1) :
    H' = su2VecCanonicalFour := by
  let M := CotangentLieAlgebra.metric ℝ SU2Vec
  have hM : IsQuadraticLieForm M := inferInstance
  have hdimG : Module.finrank ℝ (CotangentLieAlgebra ℝ SU2Vec) = 6 := by
    rw [CotangentLieAlgebra.finrank_eq, finrank_su2Vec]
  let P := M.orthogonal H'.toSubmodule
  have hdimP : Module.finrank ℝ P = 2 := by
    rw [M.finrank_orthogonal hM.nondegenerate, hdimG]
    exact congrArg (6 - ·) (show Module.finrank ℝ H'.toSubmodule = 4 from hdimH')
  have hP_e0 : ∀ p ∈ P, p.dual (su2VecBasis 0) = 0 := fun p hp ↦ by
    have h := (M.mem_orthogonal_iff.mp hp) _ he0_mem
    rw [show M = CotangentLieAlgebra.metric ℝ SU2Vec from rfl, CotangentLieAlgebra.metric_apply,
      CotangentLieAlgebra.act_inl, CotangentLieAlgebra.dual_inl, LinearMap.zero_apply,
      zero_add] at h
    exact h
  let proj : P →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun p := ![p.1.dual (su2VecBasis 1), p.1.dual (su2VecBasis 2)]
      map_add' _ _ := by ext j; fin_cases j <;> simp
      map_smul' _ _ := by ext j; fin_cases j <;> simp }
  have hproj_inj : Function.Injective proj := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro p hp
    have hdual0 : p.1.dual = 0 := by
      rw [su2VecDual_eq_sum p.1.dual, hP_e0 p.1 p.2, show p.1.dual (su2VecBasis 1) = 0 from
        congrFun hp 0, show p.1.dual (su2VecBasis 2) = 0 from congrFun hp 1]
      simp
    exact Subtype.ext (snd_inj_on_orth_su2Vec H' hdimH' hdimK' p.2 hdual0)
  let eProj : P ≃ₗ[ℝ] (Fin 2 → ℝ) := LinearEquiv.ofBijective proj ⟨hproj_inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hdimP.trans (Module.finrank_fin_fun (R := ℝ) (n := 2)).symm)).mp hproj_inj⟩
  have hproj_app : ∀ q : P, proj q = ![q.1.dual (su2VecBasis 1), q.1.dual (su2VecBasis 2)] :=
    fun _ ↦ rfl
  let w₁ : P := eProj.symm ![1, 0]
  let w₂ : P := eProj.symm ![0, 1]
  have hproj_w₁ : proj w₁ = ![1, 0] := eProj.apply_symm_apply ![1, 0]
  have hproj_w₂ : proj w₂ = ![0, 1] := eProj.apply_symm_apply ![0, 1]
  have hw₁_dual : w₁.1.dual = su2VecDual 1 := by
    rw [su2VecDual_eq_sum w₁.1.dual, hP_e0 w₁.1 w₁.2,
      show w₁.1.dual (su2VecBasis 1) = 1 from congrFun hproj_w₁ 0,
      show w₁.1.dual (su2VecBasis 2) = 0 from congrFun hproj_w₁ 1]
    simp
  have hw₂_dual : w₂.1.dual = su2VecDual 2 := by
    rw [su2VecDual_eq_sum w₂.1.dual, hP_e0 w₂.1 w₂.2,
      show w₂.1.dual (su2VecBasis 1) = 0 from congrFun hproj_w₂ 0,
      show w₂.1.dual (su2VecBasis 2) = 1 from congrFun hproj_w₂ 1]
    simp
  have hP_span : ∀ p ∈ P, p = p.dual (su2VecBasis 1) • w₁.1 + p.dual (su2VecBasis 2) • w₂.1 := by
    intro p hp
    suffices (⟨p, hp⟩ : P) = p.dual (su2VecBasis 1) • w₁ + p.dual (su2VecBasis 2) • w₂ from
      congrArg Subtype.val this
    apply hproj_inj
    rw [proj.map_add, proj.map_smul, proj.map_smul, hproj_app, hproj_w₁, hproj_w₂]
    ext j; fin_cases j <;> simp
  have hP_stab : ∀ z ∈ P, ⁅CotangentLieAlgebra.inl (K := ℝ) (su2VecBasis 0), z⁆ ∈ P := by
    intro z hz
    rw [M.mem_orthogonal_iff]
    intro y hy
    rw [hM.isSymm.eq y _, hM.lieInvariant.apply_lie_cyclic hM.isSymm y _ z]
    exact (M.mem_orthogonal_iff.mp hz) _ (H'.lie_mem hy he0_mem)
  have hbr_w₁ : ⁅CotangentLieAlgebra.inl (K := ℝ) (su2VecBasis 0), w₁.1⁆ = w₂.1 := by
    let bw₁ : P := ⟨⁅CotangentLieAlgebra.inl (K := ℝ) (su2VecBasis 0), w₁.1⁆,
      hP_stab w₁.1 w₁.2⟩
    suffices bw₁ = w₂ from congrArg Subtype.val this
    apply hproj_inj
    rw [hproj_app, hproj_w₂]
    ext j; fin_cases j <;> simp [bw₁, hw₁_dual, su2VecBasis]
  have hbr_w₂ : ⁅CotangentLieAlgebra.inl (K := ℝ) (su2VecBasis 0), w₂.1⁆ = -w₁.1 := by
    let bw₂ : P := ⟨⁅CotangentLieAlgebra.inl (K := ℝ) (su2VecBasis 0), w₂.1⁆,
      hP_stab w₂.1 w₂.2⟩
    suffices bw₂ = -w₁ from congrArg Subtype.val this
    apply hproj_inj
    rw [proj.map_neg, hproj_app, hproj_w₁]
    ext j; fin_cases j <;> simp [bw₂, hw₂_dual, su2VecBasis]
  exact four_deg_su2Vec_of_orth_basis H' hdegH' w₁.1 w₂.1 w₁.2 w₂.2
    hw₁_dual hw₂_dual hP_span hbr_w₁ hbr_w₂

private lemma exists_autLift_four_deg_su2Vec
    (H : LieSubalgebra ℝ (CotangentLieAlgebra ℝ SU2Vec))
    (hdim : Module.finrank ℝ H = 4)
    (hdeg : H.toSubmodule ⊓
      (CotangentLieAlgebra.metric ℝ SU2Vec).orthogonal H.toSubmodule ≠ ⊥) :
    ∃ F : SU2Vec ≃ₗ⁅ℝ⁆ SU2Vec,
      H.map (CotangentLieAlgebra.autLift F).toLieHom = su2VecCanonicalFour := by
  let M := CotangentLieAlgebra.metric ℝ SU2Vec
  have hdimG : Module.finrank ℝ (CotangentLieAlgebra ℝ SU2Vec) = 6 := by
    rw [CotangentLieAlgebra.finrank_eq, finrank_su2Vec]
  have hrk := LinearMap.finrank_range_add_finrank_ker (su2VecSndRes H)
  have hrng_le : Module.finrank ℝ (LinearMap.range (su2VecSndRes H)) ≤ 3 :=
    (Submodule.finrank_le _).trans (by rw [Subspace.dual_finrank_eq, finrank_su2Vec])
  have hK_le : Module.finrank ℝ (H.comap (CotangentLieAlgebra.inl (K := ℝ) (L := SU2Vec))) ≤ 3 := by
    rw [← finrank_su2Vec]
    exact Submodule.finrank_le
      (H.comap (CotangentLieAlgebra.inl (K := ℝ) (L := SU2Vec))).toSubmodule
  rw [← comap_inl_finrank_su2Vec H, hdim] at hrk
  have hK_ne2 : Module.finrank ℝ (H.comap (CotangentLieAlgebra.inl (K := ℝ) (L := SU2Vec))) ≠ 2 :=
    not_finrank_eq_two_su2Vec _
  have hK_ne3 : Module.finrank ℝ (H.comap (CotangentLieAlgebra.inl (K := ℝ) (L := SU2Vec))) ≠ 3 :=
    by
    intro h3
    have htop_sub : (H.comap (CotangentLieAlgebra.inl (K := ℝ) (L := SU2Vec))).toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (h3.trans finrank_su2Vec.symm)
    have hK_top : H.comap (CotangentLieAlgebra.inl (K := ℝ) (L := SU2Vec)) = ⊤ := by
      ext x
      exact ⟨fun _ ↦ trivial, fun _ ↦ show x ∈ (H.comap _).toSubmodule from
        htop_sub ▸ Submodule.mem_top⟩
    exact CotangentLieAlgebra.comap_inl_ne_top_of_finrank_between H
      (by rw [finrank_su2Vec, hdim]; omega) (by rw [finrank_su2Vec, hdim]; omega) hK_top
  have hK_eq1 : Module.finrank ℝ (H.comap (CotangentLieAlgebra.inl (K := ℝ) (L := SU2Vec))) = 1 :=
    by omega
  let K := H.comap (CotangentLieAlgebra.inl (K := ℝ) (L := SU2Vec))
  have hK_ne_bot : K.toSubmodule ≠ ⊥ := by
    intro h; have hd : Module.finrank ℝ K.toSubmodule = 1 := hK_eq1
    rw [h, finrank_bot] at hd; omega
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne_bot
  obtain ⟨F, α₀, hα₀, hFu₀⟩ := exists_aut_su2Vec_eq_smul_e0 hu₀_ne
  refine ⟨F, ?_⟩
  let H' : LieSubalgebra ℝ (CotangentLieAlgebra ℝ SU2Vec) :=
    H.map (CotangentLieAlgebra.autLift F).toLieHom
  have hH'_sub_eq : H'.toSubmodule =
      H.toSubmodule.map (CotangentLieAlgebra.autLift F).toLinearEquiv.toLinearMap := rfl
  have hdimH' : Module.finrank ℝ H'.toSubmodule = 4 := by
    rw [hH'_sub_eq, LinearEquiv.finrank_map_eq]; exact hdim
  have hdegH' : H'.toSubmodule ⊓ M.orthogonal H'.toSubmodule ≠ ⊥ :=
    (CotangentLieAlgebra.map_autLift_degenerate_iff F H.toSubmodule).mpr hdeg
  have he0_mem : CotangentLieAlgebra.inl (su2VecBasis 0) ∈ H' := by
    have h1 : CotangentLieAlgebra.autLift F (CotangentLieAlgebra.inl u₀) =
        α₀ • CotangentLieAlgebra.inl (su2VecBasis 0) :=
      CotangentLieAlgebra.ext (by simp [hFu₀]) (by ext w; simp)
    have hmem : α₀ • CotangentLieAlgebra.inl (su2VecBasis 0) ∈ H' :=
      h1 ▸ show CotangentLieAlgebra.autLift F (CotangentLieAlgebra.inl u₀) ∈ H'.toSubmodule from
        Submodule.mem_map.mpr ⟨CotangentLieAlgebra.inl u₀, hu₀_mem, rfl⟩
    simpa [inv_smul_smul₀ hα₀] using H'.smul_mem α₀⁻¹ hmem
  have hdimK' : Module.finrank ℝ (H'.comap (CotangentLieAlgebra.inl (K := ℝ) (L := SU2Vec))) = 1 :=
    by
    have heq : (H'.comap (CotangentLieAlgebra.inl (K := ℝ) (L := SU2Vec))).toSubmodule =
        K.toSubmodule.map F.toLinearEquiv.toLinearMap := by
      ext u
      change CotangentLieAlgebra.inl u ∈ H'.toSubmodule ↔
        u ∈ K.toSubmodule.map F.toLinearEquiv.toLinearMap
      rw [hH'_sub_eq, Submodule.mem_map, Submodule.mem_map]
      constructor
      · rintro ⟨z, hzH, hz_eq⟩
        have hzdual : z.dual = 0 := by
          ext w
          simpa using congrArg (fun p : CotangentLieAlgebra ℝ SU2Vec ↦ p.dual (F w)) hz_eq
        have hzact : z = CotangentLieAlgebra.inl z.act :=
          CotangentLieAlgebra.ext (by simp) (by simp [hzdual])
        have hzK : z.act ∈ K.toSubmodule := by
          change CotangentLieAlgebra.inl z.act ∈ H; rw [← hzact]; exact hzH
        exact ⟨z.act, hzK, by simpa using congrArg LieAlgebra.DoubleExtension.act hz_eq⟩
      · rintro ⟨x, hxK, rfl⟩
        exact ⟨CotangentLieAlgebra.inl x, hxK,
          CotangentLieAlgebra.ext (by simp) (by ext w; simp)⟩
    change Module.finrank ℝ (H'.comap _).toSubmodule = 1
    rw [heq, LinearEquiv.finrank_map_eq]; exact hK_eq1
  exact four_deg_su2Vec_eq_canonical H' hdimH' hdegH' he0_mem hdimK'

private lemma su2Vec_canonicalFour_skewDeriv_inr0_eq_zero
    (D : skewDerivations (CotangentLieAlgebra.metric ℝ SU2Vec))
    (hinr1 : D.1 (CotangentLieAlgebra.inr (su2VecDual 1)) ∈
      (CotangentLieAlgebra.metric ℝ SU2Vec).orthogonal su2VecCanonicalFour.toSubmodule)
    (hinr2 : D.1 (CotangentLieAlgebra.inr (su2VecDual 2)) ∈
      (CotangentLieAlgebra.metric ℝ SU2Vec).orthogonal su2VecCanonicalFour.toSubmodule) :
    D.1 (CotangentLieAlgebra.inr (su2VecDual 0)) = 0 := by
  let M := CotangentLieAlgebra.metric ℝ SU2Vec
  obtain ⟨X, hX⟩ := exists_eq_adSkewDerivation_of_subsingleton_h2 M D
  have hD_apply : ∀ z : CotangentLieAlgebra ℝ SU2Vec, D.1 z = ⁅X, z⁆ := fun z ↦ by
    rw [← hX]; exact coe_adSkewDerivationMap_apply M X z
  have he0_sub : CotangentLieAlgebra.inl (su2VecBasis 0) ∈ su2VecCanonicalFour :=
    ⟨by simp [su2VecBasis], by simp [su2VecBasis]⟩
  have hb0 : (su2VecBasis 0).vec 0 = 1 := by simp [su2VecBasis]
  have hb1 : (su2VecBasis 0).vec 1 = 0 := by simp [su2VecBasis]
  have hb2 : (su2VecBasis 0).vec 2 = 0 := by simp [su2VecBasis]
  have hx2 : X.act.vec 2 = 0 := by
    have h := (M.mem_orthogonal_iff.mp hinr1) _ he0_sub
    rw [hD_apply, show M = CotangentLieAlgebra.metric ℝ SU2Vec from rfl,
      CotangentLieAlgebra.metric_apply, CotangentLieAlgebra.act_inl,
      CotangentLieAlgebra.dual_inl, LinearMap.zero_apply, zero_add,
      CotangentLieAlgebra.dual_lie_apply, CotangentLieAlgebra.act_inr,
      CotangentLieAlgebra.dual_inr, zero_lie, map_zero, add_zero,
      su2VecDual_apply, su2Vec_lie, crossProduct_one, hb0, hb2] at h
    linarith only [h]
  have hx1 : X.act.vec 1 = 0 := by
    have h := (M.mem_orthogonal_iff.mp hinr2) _ he0_sub
    rw [hD_apply, show M = CotangentLieAlgebra.metric ℝ SU2Vec from rfl,
      CotangentLieAlgebra.metric_apply, CotangentLieAlgebra.act_inl,
      CotangentLieAlgebra.dual_inl, LinearMap.zero_apply, zero_add,
      CotangentLieAlgebra.dual_lie_apply, CotangentLieAlgebra.act_inr,
      CotangentLieAlgebra.dual_inr, zero_lie, map_zero, add_zero,
      su2VecDual_apply, su2Vec_lie, crossProduct_two, hb0, hb1] at h
    linarith only [h]
  rw [hD_apply]
  refine CotangentLieAlgebra.ext ?_ ?_
  · rw [LieAlgebra.DoubleExtension.lie_act, CotangentLieAlgebra.act_inr, lie_zero]
    rfl
  · rw [LieAlgebra.DoubleExtension.zero_dual]
    ext w
    rw [LinearMap.zero_apply, CotangentLieAlgebra.dual_lie_apply, CotangentLieAlgebra.act_inr,
      zero_lie, map_zero, add_zero, CotangentLieAlgebra.dual_inr, su2VecDual_apply, su2Vec_lie,
      crossProduct_zero, hx1, hx2, zero_mul, zero_mul, sub_self, neg_zero]

private lemma su2Vec_canonicalFour_false
    (S' : KSymplecticStructure 2 (CotangentLieAlgebra ℝ SU2Vec))
    (hS'_sub : S'.subalg = su2VecCanonicalFour) : False := by
  let M := CotangentLieAlgebra.metric ℝ SU2Vec
  have hinr0_ne : (CotangentLieAlgebra.inr (su2VecDual 0) : CotangentLieAlgebra ℝ SU2Vec) ≠ 0 := by
    intro h0
    have h := congrArg (fun z : CotangentLieAlgebra ℝ SU2Vec ↦ z.dual (su2VecBasis 0)) h0
    simp [su2VecBasis] at h
  have hinr1_sub : CotangentLieAlgebra.inr (su2VecDual 1) ∈ S'.subalg := by
    rw [hS'_sub]; exact ⟨by simp, by simp⟩
  have hinr2_sub : CotangentLieAlgebra.inr (su2VecDual 2) ∈ S'.subalg := by
    rw [hS'_sub]; exact ⟨by simp, by simp⟩
  have hinr0_ker : CotangentLieAlgebra.inr (su2VecDual 0) ∈
      ⨅ i, LinearMap.ker (S'.skewDerivation M i).1.toLinearMap := by
    rw [Submodule.mem_iInf]
    intro i
    rw [LinearMap.mem_ker]
    have h1 := S'.skewDerivation_mem_orthogonal M i hinr1_sub
    have h2 := S'.skewDerivation_mem_orthogonal M i hinr2_sub
    rw [hS'_sub] at h1 h2
    exact su2Vec_canonicalFour_skewDeriv_inr0_eq_zero (S'.skewDerivation M i) h1 h2
  have hbot : (⨅ i, LinearMap.ker (S'.skewDerivation M i).1.toLinearMap) = ⊥ :=
    S'.iInf_ker_skewDerivation_eq_bot M
  exact hinr0_ne ((Submodule.mem_bot ℝ).mp (hbot ▸ hinr0_ker))

private lemma isEmpty_kSymplecticStructure_cotangentSU2Vec (k : ℕ) :
    IsEmpty (KSymplecticStructure k (CotangentLieAlgebra ℝ SU2Vec)) := by
  refine ⟨fun S ↦ ?_⟩
  let M := CotangentLieAlgebra.metric ℝ SU2Vec
  have hdimG : Module.finrank ℝ (CotangentLieAlgebra ℝ SU2Vec) = 6 := by
    rw [CotangentLieAlgebra.finrank_eq, finrank_su2Vec]
  have hprod : S.rankFactor * (k + 1) = 6 := S.finrank_eq.symm.trans hdimG
  have hk_pos : 0 < k := S.hk
  have hrf_pos : 0 < S.rankFactor := S.hrankFactor
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 5 := by
    generalize S.rankFactor = rf at hprod hrf_pos
    rcases rf with _ | _ | _ | _ | r
    · omega
    · right; right; omega
    · right; left; omega
    · left; omega
    · exfalso; nlinarith
  rcases hk_cases with rfl | rfl | rfl
  · have hnil : LieRing.IsNilpotent (CotangentLieAlgebra ℝ SU2Vec) :=
      isNilpotent_of_symplecticStructure M S.toSymplecticStructure
    have hinj : Function.Injective (CotangentLieAlgebra.inl (K := ℝ) (L := SU2Vec)) :=
      fun _ _ h ↦ by simpa using congrArg LieAlgebra.DoubleExtension.act h
    have hnil_su2 : LieRing.IsNilpotent SU2Vec := hinj.lieAlgebra_isNilpotent
    have hsolv : LieAlgebra.IsSolvable SU2Vec := inferInstance
    have hrad_top : LieAlgebra.radical ℝ SU2Vec = ⊤ :=
      LieAlgebra.radical_eq_top_of_isSolvable ℝ _
    have hrad_bot : LieAlgebra.radical ℝ SU2Vec = ⊥ :=
      LieAlgebra.HasTrivialRadical.radical_eq_bot
    have he0_mem : su2VecBasis 0 ∈ (⊥ : LieIdeal ℝ SU2Vec).toSubmodule := by
      change su2VecBasis 0 ∈ (⊥ : LieIdeal ℝ SU2Vec)
      rw [← hrad_bot, hrad_top]
      exact LieSubmodule.mem_top _
    rw [LieSubmodule.bot_toSubmodule, Submodule.mem_bot] at he0_mem
    have h0 := congrFun (congrArg SU2Vec.vec he0_mem) 0
    simp [su2VecBasis] at h0
  · have hrf : S.rankFactor = 2 := by omega
    have hdim_sub : Module.finrank ℝ S.subalg = 4 := by rw [S.finrank_subalg, hrf]
    have hdeg := S.subalg_degenerate_of_subsingleton_h2 M
    obtain ⟨F, hF_map⟩ := exists_autLift_four_deg_su2Vec S.subalg hdim_sub hdeg
    exact su2Vec_canonicalFour_false (S.map (CotangentLieAlgebra.autLift F)) (by simpa using hF_map)
  · have hrf : S.rankFactor = 1 := by omega
    have hdim5 : Module.finrank ℝ S.subalg = 5 := by rw [S.finrank_subalg, hrf, one_mul]
    exact not_finrank_eq_five_su2Vec S.subalg hdim5

/-! ### Public theorems on `CotangentLieAlgebra ℝ TauCeti.SU2.lieAlgebra` via `su2VecLieEquiv` -/

/-- There is no 5-dimensional Lie subalgebra of `T*𝔰𝔲(2)`. -/
theorem not_finrank_eq_five_lieSubalgebra_cotangentSU2
    (H : LieSubalgebra ℝ (CotangentLieAlgebra ℝ TauCeti.SU2.lieAlgebra)) :
    Module.finrank ℝ H ≠ 5 := by
  intro hdim
  let H₁ := H.map (cotangentCongr su2VecLieEquiv.symm).toLieHom
  have hdim₁ : Module.finrank ℝ H₁ = 5 := by
    change Module.finrank ℝ
      (H.toSubmodule.map (cotangentCongr su2VecLieEquiv.symm).toLinearEquiv.toLinearMap) = 5
    rw [LinearEquiv.finrank_map_eq]
    exact hdim
  exact not_finrank_eq_five_su2Vec H₁ hdim₁

/-- Canonical 4-dimensional degenerate Lie subalgebra `ℝ e₁ ⊕ 𝔰𝔲(2)*` of `T*𝔰𝔲(2)`. -/
def su2CanonicalFourSubalg :
    LieSubalgebra ℝ (CotangentLieAlgebra ℝ TauCeti.SU2.lieAlgebra) where
  carrier := {z | ∃ t : ℝ, z.act = t • su2StdBasis 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    exact ⟨t₁ + t₂, by simp [ht₁, ht₂, add_smul]⟩
  smul_mem' := by
    rintro c x ⟨t, ht⟩
    exact ⟨c * t, by simp [ht, mul_smul]⟩
  lie_mem' := by
    rintro x y ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    exact ⟨0, by simp [ht₁, ht₂, smul_lie, lie_smul]⟩

/-- Every 4-dimensional metric-degenerate Lie subalgebra `H` of `T*𝔰𝔲(2)` is mapped onto
`ℝ e₁ ⊕ 𝔰𝔲(2)*` (`su2CanonicalFourSubalg`) by `T*F` for some automorphism `F` of `𝔰𝔲(2)`. -/
theorem exists_autLift_map_eq_of_finrank_four_degenerate_cotangentSU2
    (H : LieSubalgebra ℝ (CotangentLieAlgebra ℝ TauCeti.SU2.lieAlgebra))
    (hdim : Module.finrank ℝ H = 4)
    (hdeg : H.toSubmodule ⊓
      (CotangentLieAlgebra.metric ℝ TauCeti.SU2.lieAlgebra).orthogonal H.toSubmodule ≠ ⊥) :
    ∃ F : TauCeti.SU2.lieAlgebra ≃ₗ⁅ℝ⁆ TauCeti.SU2.lieAlgebra,
      H.map (CotangentLieAlgebra.autLift F).toLieHom = su2CanonicalFourSubalg := by
  let e := su2VecLieEquiv
  let H₁ := H.map (cotangentCongr e.symm).toLieHom
  have hdim₁ : Module.finrank ℝ H₁ = 4 := by
    change Module.finrank ℝ
      (H.toSubmodule.map (cotangentCongr e.symm).toLinearEquiv.toLinearMap) = 4
    rw [LinearEquiv.finrank_map_eq]
    exact hdim
  have hdeg₁ : H₁.toSubmodule ⊓
      (CotangentLieAlgebra.metric ℝ SU2Vec).orthogonal H₁.toSubmodule ≠ ⊥ :=
    (map_cotangentCongr_degenerate_iff e.symm H.toSubmodule).mpr hdeg
  obtain ⟨F₀, hF₀⟩ := exists_autLift_four_deg_su2Vec H₁ hdim₁ hdeg₁
  let F : TauCeti.SU2.lieAlgebra ≃ₗ⁅ℝ⁆ TauCeti.SU2.lieAlgebra :=
    e.symm.trans (F₀.trans e)
  refine ⟨F, ?_⟩
  ext z
  have hmem_map : z ∈ H.map (CotangentLieAlgebra.autLift F).toLieHom ↔
      cotangentCongr e.symm z ∈ H₁.map (CotangentLieAlgebra.autLift F₀).toLieHom := by
    change z ∈ H.toSubmodule.map (CotangentLieAlgebra.autLift F).toLieHom.toLinearMap ↔
      cotangentCongr e.symm z ∈
        (H.toSubmodule.map (cotangentCongr e.symm).toLieHom.toLinearMap).map
          (CotangentLieAlgebra.autLift F₀).toLieHom.toLinearMap
    rw [Submodule.mem_map, Submodule.mem_map]
    constructor
    · rintro ⟨x, hxH, rfl⟩
      refine ⟨cotangentCongr e.symm x, Submodule.mem_map.mpr ⟨x, hxH, rfl⟩, ?_⟩
      exact CotangentLieAlgebra.ext (by simp [F]) (by ext u; simp [F])
    · rintro ⟨y, hy, hy_eq⟩
      obtain ⟨x, hxH, rfl⟩ := Submodule.mem_map.mp hy
      refine ⟨x, hxH, ?_⟩
      refine CotangentLieAlgebra.ext ?_ ?_
      · have hf := congrArg (fun q : CotangentLieAlgebra ℝ SU2Vec ↦ e q.act) hy_eq
        simpa [F] using hf
      · ext w
        have hs := congrArg (fun q : CotangentLieAlgebra ℝ SU2Vec ↦ q.dual (e.symm w)) hy_eq
        simpa [F] using hs
  rw [hmem_map, hF₀]
  change (e.symm z.act).vec 1 = 0 ∧ (e.symm z.act).vec 2 = 0 ↔
    ∃ t : ℝ, z.act = t • su2StdBasis 0
  constructor
  · rintro ⟨h1, h2⟩
    change TauCeti.suTwoEquiv.symm z.act 1 = 0 at h1
    change TauCeti.suTwoEquiv.symm z.act 2 = 0 at h2
    refine ⟨TauCeti.suTwoEquiv.symm z.act 0, ?_⟩
    apply TauCeti.suTwoEquiv.symm.injective
    rw [map_smul, su2StdBasis, TauCeti.suTwoEquiv.symm_apply_apply]
    ext i
    fin_cases i
    · simp
    · simp [h1]
    · simp [h2]
  · rintro ⟨t, ht⟩
    have hv : (e.symm z.act).vec = t • Pi.single 0 (1 : ℝ) := by
      change TauCeti.suTwoEquiv.symm z.act = _
      rw [ht, su2StdBasis, map_smul, TauCeti.suTwoEquiv.symm_apply_apply]
    rw [hv]
    exact ⟨by simp, by simp⟩

/-- There is no $k$-symplectic structure on `T*𝔰𝔲(2)` for any `k`. -/
theorem isEmpty_kSymplecticStructure_cotangentSU2 (k : ℕ) :
    IsEmpty (KSymplecticStructure k (CotangentLieAlgebra ℝ TauCeti.SU2.lieAlgebra)) :=
  ⟨fun S ↦ (isEmpty_kSymplecticStructure_cotangentSU2Vec k).false
    (S.map (cotangentCongr su2VecLieEquiv.symm))⟩

end SU2Cotangent

end Papers.arxiv_2302_09660

end
