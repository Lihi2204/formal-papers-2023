module

public import Papers.arxiv_2307_00961.HigherCohomology

import Mathlib.Tactic.Abel
import Papers.arxiv_2307_00961.TensorCohomology

/-!
# Higher-Degree Embedding Tensor Cohomology (`C^n_T`, `δ_T² = 0`, `H^n_T(V, L)`)

Formalizes the higher-degree cochain complex `(⊕_{n ≥ 1} C^n_T(V, L), δ_T)` and cohomology
groups `H^n_T(V, L) = Z^n_T(V, L) / B^n_T(V, L)` (`main.tex`, Section 3, lines 402–419 and
487–543) for any embedding tensor `T : V →ₗ[K] L` on a 3-Hom-Lie algebra `(L, [·, ·, ·], α)`
with respect to a representation `(V; ρ, β)`.

Unlike general (non-skew-symmetric) 3-Hom-Leibniz algebras, the induced algebra
`(V, [·, ·, ·]_T, β)` and its induced representation `(L; l_T, m_T, r_T, α)` are skew-symmetric
in all pair-operator inputs, so every boundary operator `(δ_T)` lifts canonically to the
exterior-square cochains `EmbeddingTensor.CochainN` (`⋀[K]^2 V`). Via the canonical surjection
`toWedge2 : V ⊗[K] V →ₗ ⋀[K]^2 V` and the induced injective cochain map
`cochainNToTensor : T.CochainN n →ₗ T.inducedRep.TensorCochainN n`, `δ_T ∘ δ_T = 0` in every
degree `n + 1 ≥ 1` follows directly from
`ThreeHomLeibnizRep.tensorCoboundaryN_comp_tensorCoboundaryN`.

## Main declarations

- `toWedge2`, `toWedge2_surjective`: canonical quotient map `V ⊗[K] V →ₗ[K] ⋀[K]^2 V` sending
  `u ⊗ₜ v` to `u ∧ v`.
- `EmbeddingTensor.CochainN`: the degree-`(n + 1)` cochain submodule `C^{n+1}_T(V, L)` (`n + 1 ≥ 1`)
  of multilinear maps `(Fin n → ⋀[K]^2 V) → (V →ₗ[K] L)` commuting with `(β̃^{⊗ n} ⊗ β)` and `α`.
- `EmbeddingTensor.coboundaryN`: the degree-`(n + 1)` coboundary operator
  `δ_T : C^{n+1}_T(V, L) →ₗ[K] C^{n+2}_T(V, L)` directly on `⋀[K]^2 V`.
- `EmbeddingTensor.coboundaryN_comp_coboundaryN`: proof that `δ_T ∘ δ_T = 0` on `T.CochainN n` for
  every `n : ℕ` (`n + 1 ≥ 1`).
- `EmbeddingTensor.CocyclesN`, `EmbeddingTensor.CoboundariesN`, `EmbeddingTensor.CohomologyN`,
  `EmbeddingTensor.cohomologyNZeroEquiv`: cocycles, coboundaries, and cohomology quotients
  `H^{n+1}_T(V, L)` for all degrees `n + 1 ≥ 1`, canonically recovering `Cohomology1` at `n = 0`.
-/

public section

namespace Papers.arxiv_2307_00961

open scoped TensorProduct

universe u v w

/-! ### Canonical quotient `toWedge2 : V ⊗[K] V →ₗ[K] ⋀[K]^2 V` -/

section ToWedge2

variable (K : Type u) (V : Type w) [CommRing K] [AddCommGroup V] [Module K V]

/-- The canonical surjective linear map `(V ⊗[K] V) →ₗ[K] ⋀[K]^2 V` sending `u ⊗ₜ v` to `u ∧ v`. -/
noncomputable def toWedge2 : (V ⊗[K] V) →ₗ[K] ⋀[K]^2 V :=
  TensorProduct.lift
    { toFun := fun u ↦
        { toFun := fun v ↦ ThreeHomLieAlgebra.wedge2 (K := K) u v
          map_add' := fun v₁ v₂ ↦ ThreeHomLieAlgebra.wedge2_add_right u v₁ v₂
          map_smul' := fun c v ↦ ThreeHomLieAlgebra.wedge2_smul_right c u v }
      map_add' := fun u₁ u₂ ↦ by
        apply LinearMap.ext; intro v
        exact ThreeHomLieAlgebra.wedge2_add_left u₁ u₂ v
      map_smul' := fun c u ↦ by
        apply LinearMap.ext; intro v
        exact ThreeHomLieAlgebra.wedge2_smul_left c u v }

@[simp]
lemma toWedge2_tmul (u v : V) :
    toWedge2 K V (u ⊗ₜ[K] v) = ThreeHomLieAlgebra.wedge2 (K := K) u v := by
  simp [toWedge2]

lemma toWedge2_surjective : Function.Surjective (toWedge2 K V) := by
  intro X
  induction X using ThreeHomLieAlgebra.wedge2_induction with
  | hzero => exact ⟨0, map_zero _⟩
  | hwedge x y => exact ⟨x ⊗ₜ[K] y, toWedge2_tmul K V x y⟩
  | hadd a b ha hb =>
    obtain ⟨ua, hua⟩ := ha
    obtain ⟨ub, hub⟩ := hb
    exact ⟨ua + ub, by rw [map_add, hua, hub]⟩
  | hsmul c a ha =>
    obtain ⟨ua, hua⟩ := ha
    exact ⟨c • ua, by rw [map_smul, hua]⟩

end ToWedge2

/-! ### Exterior-square operators for `(V, [·, ·, ·]_T, β)` and `(L; l_T, m_T, r_T, α)` -/

namespace EmbeddingTensor

variable {K : Type u} {L : Type v} {V : Type w} [CommRing K]
  [AddCommGroup L] [Module K L] [AddCommGroup V] [Module K V]
  {A : ThreeHomLieAlgebra K L} {R : ThreeHomLieRep A V}

private lemma wedge2_pow_map (φ : V →ₗ[K] V) (n : ℕ) (u v : V) :
    ((exteriorPower.map 2 φ ^ n) (ThreeHomLieAlgebra.wedge2 (K := K) u v)) =
      ThreeHomLieAlgebra.wedge2 (K := K) ((φ ^ n) u) ((φ ^ n) v) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    simp only [ThreeHomLieAlgebra.wedge2_def, exteriorPower.map_apply_ιMulti]
    congr 1; ext i; fin_cases i <;> simp [pow_succ', mul_apply_eq_comp]

/-- The induced twist `β̃ : ⋀[K]^2 V →ₗ[K] ⋀[K]^2 V` sending `u ∧ v ↦ β(u) ∧ β(v)`. -/
noncomputable def wedgeTwist (_T : EmbeddingTensor A R) : ⋀[K]^2 V →ₗ[K] ⋀[K]^2 V :=
  exteriorPower.map 2 R.twist

@[simp]
lemma wedgeTwist_wedge2 (T : EmbeddingTensor A R) (u v : V) :
    T.wedgeTwist (ThreeHomLieAlgebra.wedge2 (K := K) u v) =
      ThreeHomLieAlgebra.wedge2 (K := K) (R.twist u) (R.twist v) := by
  rw [show T.wedgeTwist = exteriorPower.map 2 R.twist from rfl,
    ThreeHomLieAlgebra.wedge2_def, exteriorPower.map_apply_ιMulti]
  congr 1; ext i; fin_cases i <;> rfl

lemma wedgeTwist_toWedge2 (T : EmbeddingTensor A R) (x : V ⊗[K] V) :
    T.wedgeTwist (toWedge2 K V x) = toWedge2 K V (T.inducedThreeHomLeibniz.pairTwist x) := by
  induction x using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [toWedge2_tmul, T.wedgeTwist_wedge2, ThreeHomLeibnizAlgebra.pairTwist_tmul]
    rfl
  | add a b ha hb => simp [ha, hb]

private noncomputable def wedgeBracketInner (T : EmbeddingTensor A R) (u₁ v₁ : V) :
    ⋀[K]^2 V →ₗ[K] ⋀[K]^2 V :=
  exteriorPower.alternatingMapLinearEquiv <|
    mkAlt2
      { toFun := fun u₂ ↦
          { toFun := fun v₂ ↦
              ThreeHomLieAlgebra.wedge2 (K := K) (R.twist u₂) (T.inducedBracket u₁ v₁ v₂) +
                ThreeHomLieAlgebra.wedge2 (K := K) (T.inducedBracket u₁ v₁ u₂) (R.twist v₂)
            map_add' := fun a b ↦ by
              simp only [map_add, ThreeHomLieAlgebra.wedge2_add_right]; abel
            map_smul' := fun c a ↦ by
              simp only [map_smul, ThreeHomLieAlgebra.wedge2_smul_right, RingHom.id_apply,
                smul_add] }
        map_add' := fun a b ↦ by
          apply LinearMap.ext; intro v₂
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
            ThreeHomLieAlgebra.wedge2_add_left]
          abel
        map_smul' := fun c a ↦ by
          apply LinearMap.ext; intro v₂
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
            map_smul, ThreeHomLieAlgebra.wedge2_smul_left, smul_add] }
      (fun u ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [ThreeHomLieAlgebra.wedge2_swap (R.twist u) (T.inducedBracket u₁ v₁ u),
          add_neg_cancel])

private lemma wedgeBracketInner_wedge2 (T : EmbeddingTensor A R) (u₁ v₁ u₂ v₂ : V) :
    T.wedgeBracketInner u₁ v₁ (ThreeHomLieAlgebra.wedge2 (K := K) u₂ v₂) =
      ThreeHomLieAlgebra.wedge2 (K := K) (R.twist u₂) (T.inducedBracket u₁ v₁ v₂) +
        ThreeHomLieAlgebra.wedge2 (K := K) (T.inducedBracket u₁ v₁ u₂) (R.twist v₂) := by
  simp only [wedgeBracketInner, ThreeHomLieAlgebra.wedge2_def,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, mkAlt2_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    LinearMap.coe_mk, AddHom.coe_mk]

private lemma wedge2_ext {M : Type*} [AddCommGroup M] [Module K M]
    (f g : ⋀[K]^2 V →ₗ[K] M)
    (hw : ∀ u v : V, f (ThreeHomLieAlgebra.wedge2 (K := K) u v) =
      g (ThreeHomLieAlgebra.wedge2 (K := K) u v)) : f = g := by
  apply LinearMap.ext; intro Y
  induction Y using ThreeHomLieAlgebra.wedge2_induction with
  | hzero => simp
  | hwedge u v => exact hw u v
  | hadd x y hx hy => simp [hx, hy]
  | hsmul c x hx => simp [hx]

private noncomputable def wedgeBracketAux (T : EmbeddingTensor A R) (u₁ : V) :
    V →ₗ[K] (⋀[K]^2 V →ₗ[K] ⋀[K]^2 V) where
  toFun v₁ := T.wedgeBracketInner u₁ v₁
  map_add' a b := wedge2_ext _ _ fun u₂ v₂ ↦ by
    simp only [LinearMap.add_apply, wedgeBracketInner_wedge2, inducedBracket_apply,
      map_add, ThreeHomLieAlgebra.wedge2_add_left, ThreeHomLieAlgebra.wedge2_add_right]
    abel
  map_smul' c a := wedge2_ext _ _ fun u₂ v₂ ↦ by
    simp only [LinearMap.smul_apply, RingHom.id_apply, wedgeBracketInner_wedge2,
      inducedBracket_apply, map_smul, ThreeHomLieAlgebra.wedge2_smul_left,
      ThreeHomLieAlgebra.wedge2_smul_right, smul_add]

private lemma wedgeBracketAux_self (T : EmbeddingTensor A R) (u : V) :
    T.wedgeBracketAux u u = 0 :=
  wedge2_ext _ _ fun u₂ v₂ ↦ by
    simp only [wedgeBracketAux, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
      wedgeBracketInner_wedge2, inducedBracket_apply, ThreeHomLieRep.act_self,
      ThreeHomLieAlgebra.wedge2_zero_left, ThreeHomLieAlgebra.wedge2_zero_right, add_zero]

/-- The fundamental pair bracket `[u₁ ∧ v₁, u₂ ∧ v₂]_T = β(u₂) ∧ [u₁, v₁, v₂]_T +
[u₁, v₁, u₂]_T ∧ β(v₂)` on `⋀[K]^2 V`. -/
noncomputable def wedgeBracket (T : EmbeddingTensor A R) :
    ⋀[K]^2 V →ₗ[K] ⋀[K]^2 V →ₗ[K] ⋀[K]^2 V :=
  exteriorPower.alternatingMapLinearEquiv <|
    mkAlt2
      { toFun := fun u₁ ↦ T.wedgeBracketAux u₁
        map_add' := fun a b ↦ by
          apply LinearMap.ext; intro v₁
          exact wedge2_ext _ _ fun u₂ v₂ ↦ by
            simp only [wedgeBracketAux, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
              wedgeBracketInner_wedge2, inducedBracket_apply, map_add,
              ThreeHomLieAlgebra.wedge2_add_left, ThreeHomLieAlgebra.wedge2_add_right]
            abel
        map_smul' := fun c a ↦ by
          apply LinearMap.ext; intro v₁
          exact wedge2_ext _ _ fun u₂ v₂ ↦ by
            simp only [wedgeBracketAux, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
              RingHom.id_apply, wedgeBracketInner_wedge2, inducedBracket_apply, map_smul,
              ThreeHomLieAlgebra.wedge2_smul_left, ThreeHomLieAlgebra.wedge2_smul_right, smul_add] }
      (fun u ↦ by
        change T.wedgeBracketAux u u = 0
        exact T.wedgeBracketAux_self u)

@[simp]
lemma wedgeBracket_wedge2 (T : EmbeddingTensor A R) (u₁ v₁ u₂ v₂ : V) :
    T.wedgeBracket (ThreeHomLieAlgebra.wedge2 (K := K) u₁ v₁)
        (ThreeHomLieAlgebra.wedge2 (K := K) u₂ v₂) =
      ThreeHomLieAlgebra.wedge2 (K := K) (R.twist u₂) (T.inducedBracket u₁ v₁ v₂) +
        ThreeHomLieAlgebra.wedge2 (K := K) (T.inducedBracket u₁ v₁ u₂) (R.twist v₂) := by
  simp only [wedgeBracket, ThreeHomLieAlgebra.wedge2_def,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, wedgeBracketAux]
  exact T.wedgeBracketInner_wedge2 u₁ v₁ u₂ v₂

lemma wedgeBracket_toWedge2 (T : EmbeddingTensor A R) (a b : V ⊗[K] V) :
    T.wedgeBracket (toWedge2 K V a) (toWedge2 K V b) =
      toWedge2 K V (T.inducedThreeHomLeibniz.pairBracket a b) := by
  induction a using TensorProduct.inductionOn with
  | tmul u₁ v₁ =>
    induction b using TensorProduct.inductionOn with
    | tmul u₂ v₂ =>
      simp only [toWedge2_tmul, T.wedgeBracket_wedge2, ThreeHomLeibnizAlgebra.pairBracket_tmul,
        map_add]
      rfl
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | add x y hx hy =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add, hx, hy]

/-- The action `u ∧ v ↦ [u, v, ·]_T` of `⋀[K]^2 V` on `V`. -/
noncomputable def wedgeAct (T : EmbeddingTensor A R) : ⋀[K]^2 V →ₗ[K] (V →ₗ[K] V) :=
  exteriorPower.alternatingMapLinearEquiv <|
    mkAlt2
      { toFun := fun u ↦
          { toFun := fun v ↦
              { toFun := fun w ↦ T.inducedBracket u v w
                map_add' := fun w₁ w₂ ↦ map_add (T.inducedBracket u v) w₁ w₂
                map_smul' := fun c w ↦ map_smul (T.inducedBracket u v) c w }
            map_add' := fun v₁ v₂ ↦ by
              ext w
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
                inducedBracket_apply, map_add]
            map_smul' := fun c v ↦ by
              ext w
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
                inducedBracket_apply, map_smul] }
        map_add' := fun u₁ u₂ ↦ by
          ext v w
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, inducedBracket_apply,
            map_add]
        map_smul' := fun c u ↦ by
          ext v w
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
            inducedBracket_apply, map_smul] }
      (fun u ↦ by
        ext w
        simp [inducedBracket_apply])

@[simp]
lemma wedgeAct_wedge2 (T : EmbeddingTensor A R) (u v w : V) :
    T.wedgeAct (ThreeHomLieAlgebra.wedge2 (K := K) u v) w = T.inducedBracket u v w := by
  simp only [wedgeAct, ThreeHomLieAlgebra.wedge2_def,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, mkAlt2_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    LinearMap.coe_mk, AddHom.coe_mk]

lemma wedgeAct_toWedge2 (T : EmbeddingTensor A R) (a : V ⊗[K] V) (w : V) :
    T.wedgeAct (toWedge2 K V a) w = T.inducedThreeHomLeibniz.pairAct a w := by
  induction a using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [toWedge2_tmul, T.wedgeAct_wedge2, ThreeHomLeibnizAlgebra.pairAct_tmul]
    rfl
  | add x y hx hy => simp [hx, hy]

/-- The left induced representation `u ∧ v ↦ l_T(u, v, ·)` on `⋀[K]^2 V`. -/
noncomputable def wedgeRepLeft (T : EmbeddingTensor A R) : ⋀[K]^2 V →ₗ[K] (L →ₗ[K] L) :=
  exteriorPower.alternatingMapLinearEquiv <|
    mkAlt2 T.repLeft (fun u ↦ by ext x; simp [ThreeHomLieAlgebra.br_self_12])

@[simp]
lemma wedgeRepLeft_wedge2 (T : EmbeddingTensor A R) (u v : V) (x : L) :
    T.wedgeRepLeft (ThreeHomLieAlgebra.wedge2 (K := K) u v) x = T.repLeft u v x := by
  simp only [wedgeRepLeft, ThreeHomLieAlgebra.wedge2_def,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, mkAlt2_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

lemma wedgeRepLeft_toWedge2 (T : EmbeddingTensor A R) (a : V ⊗[K] V) (x : L) :
    T.wedgeRepLeft (toWedge2 K V a) x = T.inducedRep.pairL a x := by
  induction a using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [toWedge2_tmul, T.wedgeRepLeft_wedge2, ThreeHomLeibnizRep.pairL_tmul,
      T.inducedRep_l_apply, repLeft_apply]
  | add x y hx hy => simp [hx, hy]

/-- The alternating `(m_T, r_T)` boundary operator `⋀[K]^2 V →ₗ (V →ₗ L) →ₗ (V →ₗ L)` at
twist power `n`, sending `u ∧ v` and `g` to `w ↦ m_T(βⁿ u, g v, βⁿ w) + r_T(g u, βⁿ v, βⁿ w)`. -/
noncomputable def wedgeRepMR (T : EmbeddingTensor A R) (n : ℕ) :
    ⋀[K]^2 V →ₗ[K] (V →ₗ[K] L) →ₗ[K] (V →ₗ[K] L) :=
  exteriorPower.alternatingMapLinearEquiv <|
    mkAlt2
      { toFun := fun u ↦
          { toFun := fun v ↦
              { toFun := fun g ↦
                  { toFun := fun w ↦
                      T.repMid ((R.twist ^ n) u) (g v) ((R.twist ^ n) w) +
                        T.repRight (g u) ((R.twist ^ n) v) ((R.twist ^ n) w)
                    map_add' := fun w₁ w₂ ↦ by simp only [map_add]; abel
                    map_smul' := fun c w ↦ by
                      simp only [map_smul, RingHom.id_apply, smul_add] }
                map_add' := fun g₁ g₂ ↦ by
                  ext w
                  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
                  abel
                map_smul' := fun c g ↦ by
                  ext w
                  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
                    RingHom.id_apply, map_smul, smul_add] }
            map_add' := fun v₁ v₂ ↦ by
              ext g w
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
              abel
            map_smul' := fun c v ↦ by
              ext g w
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
                map_smul, smul_add] }
        map_add' := fun u₁ u₂ ↦ by
          ext v g w
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
          abel
        map_smul' := fun c u ↦ by
          ext v g w
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
            map_smul, smul_add] }
      (fun u ↦ by
        ext g w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, repMid_apply,
          repRight_apply]
        have h1 : A.br (T ((R.twist ^ n) u)) (g u) (T ((R.twist ^ n) w)) +
            A.br (g u) (T ((R.twist ^ n) u)) (T ((R.twist ^ n) w)) = 0 := by
          rw [ThreeHomLieAlgebra.br_swap_12 A (T ((R.twist ^ n) u)) (g u), add_neg_cancel]
        have h2 : R.act (T ((R.twist ^ n) u)) (g u) ((R.twist ^ n) w) +
            R.act (g u) (T ((R.twist ^ n) u)) ((R.twist ^ n) w) = 0 := by
          rw [ThreeHomLieRep.act_swap R (T ((R.twist ^ n) u)) (g u), LinearMap.neg_apply,
            add_neg_cancel]
        calc (A.br (T ((R.twist ^ n) u)) (g u) (T ((R.twist ^ n) w)) -
                T (R.act (T ((R.twist ^ n) u)) (g u) ((R.twist ^ n) w))) +
              (A.br (g u) (T ((R.twist ^ n) u)) (T ((R.twist ^ n) w)) -
                T (R.act (g u) (T ((R.twist ^ n) u)) ((R.twist ^ n) w)))
            = (A.br (T ((R.twist ^ n) u)) (g u) (T ((R.twist ^ n) w)) +
                A.br (g u) (T ((R.twist ^ n) u)) (T ((R.twist ^ n) w))) -
              T (R.act (T ((R.twist ^ n) u)) (g u) ((R.twist ^ n) w) +
                R.act (g u) (T ((R.twist ^ n) u)) ((R.twist ^ n) w)) := by
              rw [map_add]; abel
          _ = 0 := by rw [h1, h2, map_zero, sub_zero])

@[simp]
lemma wedgeRepMR_wedge2 (T : EmbeddingTensor A R) (n : ℕ) (u v : V) (g : V →ₗ[K] L) (w : V) :
    T.wedgeRepMR n (ThreeHomLieAlgebra.wedge2 (K := K) u v) g w =
      T.repMid ((R.twist ^ n) u) (g v) ((R.twist ^ n) w) +
        T.repRight (g u) ((R.twist ^ n) v) ((R.twist ^ n) w) := by
  simp only [wedgeRepMR, ThreeHomLieAlgebra.wedge2_def,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, mkAlt2_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    LinearMap.coe_mk, AddHom.coe_mk]

lemma wedgeRepMR_toWedge2 (T : EmbeddingTensor A R) (n : ℕ) (a : V ⊗[K] V)
    (g : V →ₗ[K] L) (w : V) :
    T.wedgeRepMR n (toWedge2 K V a) g w = T.inducedRep.pairMR n a g w := by
  induction a using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [toWedge2_tmul, T.wedgeRepMR_wedge2, ThreeHomLeibnizRep.pairMR_tmul,
      T.inducedRep_m_apply, T.inducedRep_r_apply, EmbeddingTensor.inducedThreeHomLeibniz_twist,
      repMid_apply, repRight_apply]
  | add x y hx hy => simp [hx, hy]

/-! ### Cochains `C^{n+1}_T(V, L)` and direct exterior-square coboundary `δ_T` -/

/-- The degree-`(n + 1)` cochain module `C^{n+1}_T(V, L) := C^{n+1}_{3HLei}(V, L)` (`n + 1 ≥ 1`)
on `⋀[K]^2 V` (`main.tex` lines 402 and 541). -/
noncomputable abbrev CochainN (T : EmbeddingTensor A R) (n : ℕ) := T.inducedRep.CochainN n

/-- Canonical linear equivalence `C¹_T(V, L) = T.CochainN 0 ≃ₗ[K] T.Cochain1`. -/
noncomputable def cochainNZeroEquiv (T : EmbeddingTensor A R) :
    T.CochainN 0 ≃ₗ[K] T.Cochain1 where
  toFun f := ⟨f.1 Fin.elim0, (T.inducedRep.mem_cochain1_iff _).mpr fun v ↦ by
    have h := (T.inducedRep.mem_cochainN_iff 0 _).mp f.2 Fin.elim0 v
    have h0 : (fun i : Fin 0 ↦
        exteriorPower.map 2 T.inducedThreeHomLeibniz.twist (Fin.elim0 i)) = Fin.elim0 := by
      ext i; exact Fin.elim0 i
    rw [h0] at h
    exact h⟩
  invFun f :=
    ⟨{ toFun := fun _ ↦ f.1
       map_update_add' := fun _ i ↦ Fin.elim0 i
       map_update_smul' := fun _ i ↦ Fin.elim0 i },
     (T.inducedRep.mem_cochainN_iff 0 _).mpr fun _ v ↦
       (T.inducedRep.mem_cochain1_iff f.1).mp f.2 v⟩
  left_inv f := by
    ext X v
    have hX : X = Fin.elim0 := by ext i; exact Fin.elim0 i
    subst hX; rfl
  right_inv f := by ext v; rfl
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl

/-- Canonical embedding `T.CochainN 1 →ₗ[K] T.Cochain2`. -/
noncomputable def cochainNOneToCochain2 (T : EmbeddingTensor A R) :
    T.CochainN 1 →ₗ[K] T.Cochain2 where
  toFun f :=
    ⟨{ toFun := fun u ↦
        { toFun := fun v ↦ f.1 (fun _ ↦ ThreeHomLieAlgebra.wedge2 (K := K) u v)
          map_add' := fun v₁ v₂ ↦ by
            have h := f.1.map_update_add (fun _ ↦ ThreeHomLieAlgebra.wedge2 (K := K) u v₁) 0
              (ThreeHomLieAlgebra.wedge2 (K := K) u v₁)
              (ThreeHomLieAlgebra.wedge2 (K := K) u v₂)
            have h1 : Function.update (fun _ : Fin 1 ↦ ThreeHomLieAlgebra.wedge2 (K := K) u v₁) 0
                (ThreeHomLieAlgebra.wedge2 (K := K) u v₁ +
                  ThreeHomLieAlgebra.wedge2 (K := K) u v₂) =
                fun _ ↦ ThreeHomLieAlgebra.wedge2 (K := K) u (v₁ + v₂) := by
              ext i; fin_cases i; simp [ThreeHomLieAlgebra.wedge2_add_right]
            have h2 : Function.update (fun _ : Fin 1 ↦ ThreeHomLieAlgebra.wedge2 (K := K) u v₁) 0
                (ThreeHomLieAlgebra.wedge2 (K := K) u v₁) =
                fun _ ↦ ThreeHomLieAlgebra.wedge2 (K := K) u v₁ := by
              ext i; fin_cases i; rfl
            have h3 : Function.update (fun _ : Fin 1 ↦ ThreeHomLieAlgebra.wedge2 (K := K) u v₁) 0
                (ThreeHomLieAlgebra.wedge2 (K := K) u v₂) =
                fun _ ↦ ThreeHomLieAlgebra.wedge2 (K := K) u v₂ := by
              ext i; fin_cases i; rfl
            rw [h1, h2, h3] at h; exact h
          map_smul' := fun c v ↦ by
            have h := f.1.map_update_smul (fun _ ↦ ThreeHomLieAlgebra.wedge2 (K := K) u v) 0
              c (ThreeHomLieAlgebra.wedge2 (K := K) u v)
            have h1 : Function.update (fun _ : Fin 1 ↦ ThreeHomLieAlgebra.wedge2 (K := K) u v) 0
                (c • ThreeHomLieAlgebra.wedge2 (K := K) u v) =
                fun _ ↦ ThreeHomLieAlgebra.wedge2 (K := K) u (c • v) := by
              ext i; fin_cases i; simp [ThreeHomLieAlgebra.wedge2_smul_right]
            have h2 : Function.update (fun _ : Fin 1 ↦ ThreeHomLieAlgebra.wedge2 (K := K) u v) 0
                (ThreeHomLieAlgebra.wedge2 (K := K) u v) =
                fun _ ↦ ThreeHomLieAlgebra.wedge2 (K := K) u v := by
              ext i; fin_cases i; rfl
            rw [h1, h2] at h; exact h }
       map_add' := fun u₁ u₂ ↦ by
         ext v w
         have h := f.1.map_update_add (fun _ ↦ ThreeHomLieAlgebra.wedge2 (K := K) u₁ v) 0
           (ThreeHomLieAlgebra.wedge2 (K := K) u₁ v)
           (ThreeHomLieAlgebra.wedge2 (K := K) u₂ v)
         have h1 : Function.update (fun _ : Fin 1 ↦ ThreeHomLieAlgebra.wedge2 (K := K) u₁ v) 0
             (ThreeHomLieAlgebra.wedge2 (K := K) u₁ v +
               ThreeHomLieAlgebra.wedge2 (K := K) u₂ v) =
             fun _ ↦ ThreeHomLieAlgebra.wedge2 (K := K) (u₁ + u₂) v := by
           ext i; fin_cases i; simp [ThreeHomLieAlgebra.wedge2_add_left]
         have h2 : Function.update (fun _ : Fin 1 ↦ ThreeHomLieAlgebra.wedge2 (K := K) u₁ v) 0
             (ThreeHomLieAlgebra.wedge2 (K := K) u₁ v) =
             fun _ ↦ ThreeHomLieAlgebra.wedge2 (K := K) u₁ v := by
           ext i; fin_cases i; rfl
         have h3 : Function.update (fun _ : Fin 1 ↦ ThreeHomLieAlgebra.wedge2 (K := K) u₁ v) 0
             (ThreeHomLieAlgebra.wedge2 (K := K) u₂ v) =
             fun _ ↦ ThreeHomLieAlgebra.wedge2 (K := K) u₂ v := by
           ext i; fin_cases i; rfl
         rw [h1, h2, h3] at h
         exact LinearMap.congr_fun h w
       map_smul' := fun c u ↦ by
         ext v w
         have h := f.1.map_update_smul (fun _ ↦ ThreeHomLieAlgebra.wedge2 (K := K) u v) 0
           c (ThreeHomLieAlgebra.wedge2 (K := K) u v)
         have h1 : Function.update (fun _ : Fin 1 ↦ ThreeHomLieAlgebra.wedge2 (K := K) u v) 0
             (c • ThreeHomLieAlgebra.wedge2 (K := K) u v) =
             fun _ ↦ ThreeHomLieAlgebra.wedge2 (K := K) (c • u) v := by
           ext i; fin_cases i; simp [ThreeHomLieAlgebra.wedge2_smul_left]
         have h2 : Function.update (fun _ : Fin 1 ↦ ThreeHomLieAlgebra.wedge2 (K := K) u v) 0
             (ThreeHomLieAlgebra.wedge2 (K := K) u v) =
             fun _ ↦ ThreeHomLieAlgebra.wedge2 (K := K) u v := by
           ext i; fin_cases i; rfl
         rw [h1, h2] at h
         exact LinearMap.congr_fun h w },
     (T.inducedRep.mem_cochain2_iff _).mpr fun u v w ↦ by
       have h := (T.inducedRep.mem_cochainN_iff 1 _).mp f.2
         (fun _ ↦ ThreeHomLieAlgebra.wedge2 (K := K) u v) w
       have hX : (fun _ : Fin 1 ↦
           exteriorPower.map 2 T.inducedThreeHomLeibniz.twist
             (ThreeHomLieAlgebra.wedge2 (K := K) u v)) =
           fun _ ↦ ThreeHomLieAlgebra.wedge2 (K := K) (R.twist u) (R.twist v) := by
         funext i
         rw [EmbeddingTensor.inducedThreeHomLeibniz_twist]
         exact T.wedgeTwist_wedge2 u v
       rw [hX] at h
       exact h⟩
  map_add' _ _ := by ext u v w; rfl
  map_smul' _ _ := by ext u v w; rfl

lemma cochainNOneToCochain2_injective (T : EmbeddingTensor A R) :
    Function.Injective T.cochainNOneToCochain2 := by
  intro f g hfg
  ext X w
  have hX : X = fun _ ↦ X 0 := by ext i; fin_cases i; rfl
  rw [hX]
  suffices h : ∀ Y : ⋀[K]^2 V, f.1 (fun _ ↦ Y) w = g.1 (fun _ ↦ Y) w from h (X 0)
  intro Y
  induction Y using ThreeHomLieAlgebra.wedge2_induction with
  | hzero =>
    have hf := f.1.map_update_zero (fun _ : Fin 1 ↦ (0 : ⋀[K]^2 V)) 0
    have hg := g.1.map_update_zero (fun _ : Fin 1 ↦ (0 : ⋀[K]^2 V)) 0
    have h0 : Function.update (fun _ : Fin 1 ↦ (0 : ⋀[K]^2 V)) 0 0 = fun _ ↦ 0 := by
      ext i; fin_cases i; rfl
    rw [h0] at hf hg
    simp [hf, hg]
  | hwedge u v =>
    have h := congrArg (fun φ : T.Cochain2 ↦ φ.1 u v w) hfg
    exact h
  | hadd a b ha hb =>
    have hf := f.1.map_update_add (fun _ : Fin 1 ↦ a) 0 a b
    have hg := g.1.map_update_add (fun _ : Fin 1 ↦ a) 0 a b
    have h1 : Function.update (fun _ : Fin 1 ↦ a) 0 (a + b) = fun _ ↦ a + b := by
      ext i; fin_cases i; rfl
    have h2 : Function.update (fun _ : Fin 1 ↦ a) 0 a = fun _ ↦ a := by
      ext i; fin_cases i; rfl
    have h3 : Function.update (fun _ : Fin 1 ↦ a) 0 b = fun _ ↦ b := by
      ext i; fin_cases i; rfl
    rw [h1, h2, h3] at hf hg
    simp only [hf, hg, LinearMap.add_apply, ha, hb]
  | hsmul c a ha =>
    have hf := f.1.map_update_smul (fun _ : Fin 1 ↦ a) 0 c a
    have hg := g.1.map_update_smul (fun _ : Fin 1 ↦ a) 0 c a
    have h1 : Function.update (fun _ : Fin 1 ↦ a) 0 (c • a) = fun _ ↦ c • a := by
      ext i; fin_cases i; rfl
    have h2 : Function.update (fun _ : Fin 1 ↦ a) 0 a = fun _ ↦ a := by
      ext i; fin_cases i; rfl
    rw [h1, h2] at hf hg
    simp only [hf, hg, LinearMap.smul_apply, ha]

private lemma coboundaryTerm1_base_j (T : EmbeddingTensor A R) {n : ℕ}
    [DecidableEq (Fin (n + 1))] {j k : Fin (n + 1)} (hjk : j < k)
    (X : Fin (n + 1) → ⋀[K]^2 V) (x : ⋀[K]^2 V) :
    Function.update (fun i ↦ T.wedgeTwist ((Function.update X j x) (j.succAbove i)))
        (k.pred (Fin.ne_zero_of_lt hjk))
        (T.wedgeBracket ((Function.update X j x) j) ((Function.update X j x) k)) =
      Function.update (fun i ↦ T.wedgeTwist (X (j.succAbove i))) (k.pred (Fin.ne_zero_of_lt hjk))
        (T.wedgeBracket x (X k)) := by
  ext i
  by_cases hik : i = k.pred (Fin.ne_zero_of_lt hjk)
  · subst hik
    simp only [Function.update_self, Function.update_of_ne (ne_of_gt hjk)]
  · simp only [Function.update_of_ne hik, Function.update_of_ne (Fin.succAbove_ne j i)]

private lemma coboundaryTerm1_base_k (T : EmbeddingTensor A R) {n : ℕ}
    [DecidableEq (Fin (n + 1))] {j k : Fin (n + 1)} (hjk : j < k)
    (X : Fin (n + 1) → ⋀[K]^2 V) (x : ⋀[K]^2 V) :
    Function.update (fun i ↦ T.wedgeTwist ((Function.update X k x) (j.succAbove i)))
        (k.pred (Fin.ne_zero_of_lt hjk))
        (T.wedgeBracket ((Function.update X k x) j) ((Function.update X k x) k)) =
      Function.update (fun i ↦ T.wedgeTwist (X (j.succAbove i))) (k.pred (Fin.ne_zero_of_lt hjk))
        (T.wedgeBracket (X j) x) := by
  ext i
  by_cases hik : i = k.pred (Fin.ne_zero_of_lt hjk)
  · subst hik
    simp only [Function.update_self, Function.update_of_ne (ne_of_lt hjk)]
  · have hne : j.succAbove i ≠ k := by
      intro h; apply hik
      exact Fin.succAbove_right_injective (h.trans (succAbove_pred_of_lt hjk).symm)
    simp only [Function.update_of_ne hik, Function.update_of_ne hne]

private lemma coboundaryTerm1_base_other (T : EmbeddingTensor A R) {n : ℕ}
    [DecidableEq (Fin (n + 1))] {j k m : Fin (n + 1)} (hjk : j < k) (hmj : m ≠ j) (hmk : m ≠ k)
    (X : Fin (n + 1) → ⋀[K]^2 V) :
    ∃ m' : Fin n, ∀ x : ⋀[K]^2 V,
      Function.update (fun i ↦ T.wedgeTwist ((Function.update X m x) (j.succAbove i)))
          (k.pred (Fin.ne_zero_of_lt hjk))
          (T.wedgeBracket ((Function.update X m x) j) ((Function.update X m x) k)) =
        Function.update
          (Function.update (fun i ↦ T.wedgeTwist (X (j.succAbove i)))
            (k.pred (Fin.ne_zero_of_lt hjk)) (T.wedgeBracket (X j) (X k)))
          m' (T.wedgeTwist x) := by
  obtain ⟨m', hm'⟩ := Fin.exists_succAbove_eq hmj
  refine ⟨m', fun x ↦ ?_⟩
  have hm'k' : m' ≠ k.pred (Fin.ne_zero_of_lt hjk) := by
    intro h; apply hmk; rw [← hm', h, succAbove_pred_of_lt hjk]
  ext i
  by_cases hik : i = k.pred (Fin.ne_zero_of_lt hjk)
  · subst hik
    simp only [Function.update_self, Function.update_of_ne hm'k'.symm,
      Function.update_of_ne (Ne.symm hmj), Function.update_of_ne (Ne.symm hmk)]
  · by_cases him : i = m'
    · subst him
      simp only [Function.update_of_ne hik, Function.update_self, hm']
    · have hne : j.succAbove i ≠ m := by
        intro h; apply him; exact Fin.succAbove_right_injective (h.trans hm'.symm)
      simp only [Function.update_of_ne hik, Function.update_of_ne him,
        Function.update_of_ne hne]

private noncomputable def coboundaryTerm1 (T : EmbeddingTensor A R) (n : ℕ)
    (j k : Fin (n + 1)) (hjk : j < k)
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ ⋀[K]^2 V) (V →ₗ[K] L)) :
    MultilinearMap (RingHom.id K) (fun _ : Fin (n + 1) ↦ ⋀[K]^2 V) (V →ₗ[K] L) :=
  { toFun := fun X ↦
      ((-1 : ℤ) ^ (j.1 + 1)) •
        ((f (Function.update (fun i ↦ T.wedgeTwist (X (j.succAbove i)))
            (k.pred (Fin.ne_zero_of_lt hjk)) (T.wedgeBracket (X j) (X k)))).comp R.twist)
    map_update_add' := fun X m a b ↦ by
      by_cases hmj : m = j
      · subst hmj
        rw [coboundaryTerm1_base_j T hjk X (a + b), coboundaryTerm1_base_j T hjk X a,
          coboundaryTerm1_base_j T hjk X b]
        simp only [map_add, LinearMap.add_apply, MultilinearMap.map_update_add]
        ext w
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply, smul_add]
      · by_cases hmk : m = k
        · subst hmk
          rw [coboundaryTerm1_base_k T hjk X (a + b), coboundaryTerm1_base_k T hjk X a,
            coboundaryTerm1_base_k T hjk X b]
          simp only [map_add, MultilinearMap.map_update_add]
          ext w
          simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply, smul_add]
        · obtain ⟨m', hbase⟩ := coboundaryTerm1_base_other T hjk hmj hmk X
          rw [hbase (a + b), hbase a, hbase b]
          simp only [map_add, MultilinearMap.map_update_add]
          ext w
          simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply, smul_add]
    map_update_smul' := fun X m c a ↦ by
      by_cases hmj : m = j
      · subst hmj
        rw [coboundaryTerm1_base_j T hjk X (c • a), coboundaryTerm1_base_j T hjk X a]
        simp only [map_smul, LinearMap.smul_apply, MultilinearMap.map_update_smul,
          RingHom.id_apply]
        ext w
        simp only [LinearMap.smul_apply, LinearMap.comp_apply]
        exact smul_comm _ c _
      · by_cases hmk : m = k
        · subst hmk
          rw [coboundaryTerm1_base_k T hjk X (c • a), coboundaryTerm1_base_k T hjk X a]
          simp only [map_smul, MultilinearMap.map_update_smul, RingHom.id_apply]
          ext w
          simp only [LinearMap.smul_apply, LinearMap.comp_apply]
          exact smul_comm _ c _
        · obtain ⟨m', hbase⟩ := coboundaryTerm1_base_other T hjk hmj hmk X
          rw [hbase (c • a), hbase a]
          simp only [map_smul, MultilinearMap.map_update_smul, RingHom.id_apply]
          ext w
          simp only [LinearMap.smul_apply, LinearMap.comp_apply]
          exact smul_comm _ c _ }

private noncomputable def coboundaryTerm2 (T : EmbeddingTensor A R) (n : ℕ)
    (j : Fin (n + 1))
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ ⋀[K]^2 V) (V →ₗ[K] L)) :
    MultilinearMap (RingHom.id K) (fun _ : Fin (n + 1) ↦ ⋀[K]^2 V) (V →ₗ[K] L) where
  toFun X :=
    ((-1 : ℤ) ^ (j.1 + 1)) •
      ((f (fun i ↦ T.wedgeTwist (X (j.succAbove i)))).comp (T.wedgeAct (X j)))
  map_update_add' X m a b := by
    by_cases hmj : m = j
    · have harg : ∀ x : ⋀[K]^2 V,
          (fun i ↦ T.wedgeTwist ((Function.update X m x) (j.succAbove i))) =
            fun i ↦ T.wedgeTwist (X (j.succAbove i)) := by
        intro x; ext i; simp only [hmj, Function.update_of_ne (Fin.succAbove_ne j i)]
      rw [harg (a + b), harg a, harg b]
      ext w
      simp only [hmj, Function.update_self, map_add, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, smul_add]
    · obtain ⟨m', hm'⟩ := Fin.exists_succAbove_eq hmj
      have harg : ∀ x : ⋀[K]^2 V,
          (fun i ↦ T.wedgeTwist ((Function.update X m x) (j.succAbove i))) =
            Function.update (fun i ↦ T.wedgeTwist (X (j.succAbove i))) m' (T.wedgeTwist x) := by
        intro x; ext i
        by_cases him : i = m'
        · subst him; simp only [hm', Function.update_self]
        · have hne : j.succAbove i ≠ m := by
            intro h; apply him; exact Fin.succAbove_right_injective (h.trans hm'.symm)
          simp only [Function.update_of_ne him, Function.update_of_ne hne]
      rw [harg (a + b), harg a, harg b]
      simp only [Function.update_of_ne (Ne.symm hmj), map_add, MultilinearMap.map_update_add]
      ext w
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply, smul_add]
  map_update_smul' X m c a := by
    by_cases hmj : m = j
    · have harg : ∀ x : ⋀[K]^2 V,
          (fun i ↦ T.wedgeTwist ((Function.update X m x) (j.succAbove i))) =
            fun i ↦ T.wedgeTwist (X (j.succAbove i)) := by
        intro x; ext i; simp only [hmj, Function.update_of_ne (Fin.succAbove_ne j i)]
      rw [harg (c • a), harg a]
      ext w
      simp only [hmj, Function.update_self, map_smul, LinearMap.smul_apply, LinearMap.comp_apply,
        RingHom.id_apply]
      exact smul_comm _ c _
    · obtain ⟨m', hm'⟩ := Fin.exists_succAbove_eq hmj
      have harg : ∀ x : ⋀[K]^2 V,
          (fun i ↦ T.wedgeTwist ((Function.update X m x) (j.succAbove i))) =
            Function.update (fun i ↦ T.wedgeTwist (X (j.succAbove i))) m' (T.wedgeTwist x) := by
        intro x; ext i
        by_cases him : i = m'
        · subst him; simp only [hm', Function.update_self]
        · have hne : j.succAbove i ≠ m := by
            intro h; apply him; exact Fin.succAbove_right_injective (h.trans hm'.symm)
          simp only [Function.update_of_ne him, Function.update_of_ne hne]
      rw [harg (c • a), harg a]
      simp only [Function.update_of_ne (Ne.symm hmj), map_smul, MultilinearMap.map_update_smul,
        RingHom.id_apply]
      ext w
      simp only [LinearMap.smul_apply, LinearMap.comp_apply]
      exact smul_comm _ c _

private noncomputable def coboundaryTerm3 (T : EmbeddingTensor A R) (n : ℕ)
    (j : Fin (n + 1))
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ ⋀[K]^2 V) (V →ₗ[K] L)) :
    MultilinearMap (RingHom.id K) (fun _ : Fin (n + 1) ↦ ⋀[K]^2 V) (V →ₗ[K] L) where
  toFun X :=
    ((-1 : ℤ) ^ (j.1 + 2)) •
      ((T.wedgeRepLeft ((T.wedgeTwist ^ n) (X j))).comp (f (j.removeNth X)))
  map_update_add' X m a b := by
    by_cases hmj : m = j
    · have harg : ∀ x : ⋀[K]^2 V, j.removeNth (Function.update X m x) = j.removeNth X := by
        intro x; ext i
        simp only [Fin.removeNth_apply, hmj, Function.update_of_ne (Fin.succAbove_ne j i)]
      rw [harg (a + b), harg a, harg b]
      ext w
      simp only [hmj, Function.update_self, map_add, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, smul_add]
    · obtain ⟨m', hm'⟩ := Fin.exists_succAbove_eq hmj
      have harg : ∀ x : ⋀[K]^2 V,
          j.removeNth (Function.update X m x) = Function.update (j.removeNth X) m' x := by
        intro x; ext i
        by_cases him : i = m'
        · subst him; simp only [Fin.removeNth_apply, hm', Function.update_self]
        · have hne : j.succAbove i ≠ m := by
            intro h; apply him; exact Fin.succAbove_right_injective (h.trans hm'.symm)
          simp only [Fin.removeNth_apply, Function.update_of_ne him, Function.update_of_ne hne]
      rw [harg (a + b), harg a, harg b]
      simp only [Function.update_of_ne (Ne.symm hmj), MultilinearMap.map_update_add]
      ext w
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        smul_add]
  map_update_smul' X m c a := by
    by_cases hmj : m = j
    · have harg : ∀ x : ⋀[K]^2 V, j.removeNth (Function.update X m x) = j.removeNth X := by
        intro x; ext i
        simp only [Fin.removeNth_apply, hmj, Function.update_of_ne (Fin.succAbove_ne j i)]
      rw [harg (c • a), harg a]
      ext w
      simp only [hmj, Function.update_self, map_smul, LinearMap.smul_apply, LinearMap.comp_apply,
        RingHom.id_apply]
      exact smul_comm _ c _
    · obtain ⟨m', hm'⟩ := Fin.exists_succAbove_eq hmj
      have harg : ∀ x : ⋀[K]^2 V,
          j.removeNth (Function.update X m x) = Function.update (j.removeNth X) m' x := by
        intro x; ext i
        by_cases him : i = m'
        · subst him; simp only [Fin.removeNth_apply, hm', Function.update_self]
        · have hne : j.succAbove i ≠ m := by
            intro h; apply him; exact Fin.succAbove_right_injective (h.trans hm'.symm)
          simp only [Fin.removeNth_apply, Function.update_of_ne him, Function.update_of_ne hne]
      rw [harg (c • a), harg a]
      simp only [Function.update_of_ne (Ne.symm hmj), MultilinearMap.map_update_smul]
      ext w
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, RingHom.id_apply]
      exact smul_comm _ c _

private noncomputable def coboundaryTerm4 (T : EmbeddingTensor A R) (n : ℕ)
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ ⋀[K]^2 V) (V →ₗ[K] L)) :
    MultilinearMap (RingHom.id K) (fun _ : Fin (n + 1) ↦ ⋀[K]^2 V) (V →ₗ[K] L) where
  toFun X :=
    ((-1 : ℤ) ^ (n + 2)) •
      T.wedgeRepMR n (X (Fin.last n)) (f (fun i : Fin n ↦ X i.castSucc))
  map_update_add' X m a b := by
    by_cases hml : m = Fin.last n
    · have harg : ∀ x : ⋀[K]^2 V,
          (fun i : Fin n ↦ (Function.update X m x) i.castSucc) =
            fun i : Fin n ↦ X i.castSucc := by
        intro x; funext i
        have hne : i.castSucc ≠ m := by rw [hml]; exact (Fin.castSucc_lt_last i).ne
        exact Function.update_of_ne hne x X
      rw [harg (a + b), harg a, harg b]
      ext w
      simp only [hml, Function.update_self, map_add, LinearMap.add_apply, LinearMap.smul_apply,
        smul_add]
    · let m' : Fin n := m.castPred hml
      have harg : ∀ x : ⋀[K]^2 V,
          (fun i : Fin n ↦ (Function.update X m x) i.castSucc) =
            Function.update (fun i : Fin n ↦ X i.castSucc) m' x := by
        intro x; ext i
        by_cases him : i = m'
        · subst him; simp only [m', Fin.castSucc_castPred, Function.update_self]
        · have hne : i.castSucc ≠ m := by
            intro h; apply him
            exact Fin.castSucc_injective n (h.trans (Fin.castSucc_castPred m hml).symm)
          simp only [Function.update_of_ne him, Function.update_of_ne hne]
      rw [harg (a + b), harg a, harg b]
      simp only [Function.update_of_ne (Ne.symm hml), MultilinearMap.map_update_add]
      ext w
      simp only [map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_add]
  map_update_smul' X m c a := by
    by_cases hml : m = Fin.last n
    · have harg : ∀ x : ⋀[K]^2 V,
          (fun i : Fin n ↦ (Function.update X m x) i.castSucc) =
            fun i : Fin n ↦ X i.castSucc := by
        intro x; funext i
        have hne : i.castSucc ≠ m := by rw [hml]; exact (Fin.castSucc_lt_last i).ne
        exact Function.update_of_ne hne x X
      rw [harg (c • a), harg a]
      ext w
      simp only [hml, Function.update_self, map_smul, LinearMap.smul_apply, RingHom.id_apply]
      exact smul_comm _ c _
    · let m' : Fin n := m.castPred hml
      have harg : ∀ x : ⋀[K]^2 V,
          (fun i : Fin n ↦ (Function.update X m x) i.castSucc) =
            Function.update (fun i : Fin n ↦ X i.castSucc) m' x := by
        intro x; ext i
        by_cases him : i = m'
        · subst him; simp only [m', Fin.castSucc_castPred, Function.update_self]
        · have hne : i.castSucc ≠ m := by
            intro h; apply him
            exact Fin.castSucc_injective n (h.trans (Fin.castSucc_castPred m hml).symm)
          simp only [Function.update_of_ne him, Function.update_of_ne hne]
      rw [harg (c • a), harg a]
      simp only [Function.update_of_ne (Ne.symm hml), MultilinearMap.map_update_smul]
      ext w
      simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]
      exact smul_comm _ c _

private noncomputable def coboundaryRaw (T : EmbeddingTensor A R) (n : ℕ)
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ ⋀[K]^2 V) (V →ₗ[K] L)) :
    MultilinearMap (RingHom.id K) (fun _ : Fin (n + 1) ↦ ⋀[K]^2 V) (V →ₗ[K] L) :=
  (∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
      if hjk : j < k then T.coboundaryTerm1 n j k hjk f else 0) +
    (∑ j : Fin (n + 1), T.coboundaryTerm2 n j f) +
    (∑ j : Fin (n + 1), T.coboundaryTerm3 n j f) +
    T.coboundaryTerm4 n f

private lemma coboundaryRaw_apply (T : EmbeddingTensor A R) (n : ℕ)
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ ⋀[K]^2 V) (V →ₗ[K] L))
    (X : Fin (n + 1) → ⋀[K]^2 V) (w : V) :
    T.coboundaryRaw n f X w =
      (∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        if hjk : j < k then
          ((-1 : ℤ) ^ (j.1 + 1)) •
            f (Function.update (fun i ↦ T.wedgeTwist (X (j.succAbove i)))
                (k.pred (Fin.ne_zero_of_lt hjk)) (T.wedgeBracket (X j) (X k))) (R.twist w)
        else 0) +
      (∑ j : Fin (n + 1),
        ((-1 : ℤ) ^ (j.1 + 1)) •
          f (fun i ↦ T.wedgeTwist (X (j.succAbove i))) (T.wedgeAct (X j) w)) +
      (∑ j : Fin (n + 1),
        ((-1 : ℤ) ^ (j.1 + 2)) •
          T.wedgeRepLeft ((T.wedgeTwist ^ n) (X j)) (f (j.removeNth X) w)) +
      ((-1 : ℤ) ^ (n + 2)) •
        T.wedgeRepMR n (X (Fin.last n)) (f (fun i : Fin n ↦ X i.castSucc)) w := by
  simp only [coboundaryRaw, _root_.add_apply, _root_.sum_apply, LinearMap.add_apply,
    LinearMap.sum_apply, coboundaryTerm2, coboundaryTerm3, coboundaryTerm4,
    MultilinearMap.coe_mk]
  congr 1; congr 1; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hjk : j < k <;> simp [hjk, coboundaryTerm1]

/-- Pullback of an exterior-square cochain `f ∈ C^{n+1}_T(V, L)` to a tensor-pair cochain
`T.inducedRep.TensorCochainN n` along `toWedge2 : V ⊗[K] V →ₗ[K] ⋀[K]^2 V`. -/
noncomputable def cochainNToTensor (T : EmbeddingTensor A R) (n : ℕ) :
    T.CochainN n →ₗ[K] T.inducedRep.TensorCochainN n where
  toFun f :=
    ⟨{ toFun := fun p ↦ f.1 (fun i ↦ toWedge2 K V (p i))
       map_update_add' := fun p m a b ↦ by
         have h := f.1.map_update_add (fun i ↦ toWedge2 K V (p i)) m
           (toWedge2 K V a) (toWedge2 K V b)
         have h1 : (fun i ↦ toWedge2 K V (Function.update p m (a + b) i)) =
             Function.update (fun i ↦ toWedge2 K V (p i)) m (toWedge2 K V a + toWedge2 K V b) := by
           ext i
           by_cases hi : i = m
           · subst hi; simp [Function.update_self, map_add]
           · simp [Function.update_of_ne hi]
         have h2 : (fun i ↦ toWedge2 K V (Function.update p m a i)) =
             Function.update (fun i ↦ toWedge2 K V (p i)) m (toWedge2 K V a) := by
           ext i; by_cases hi : i = m <;> simp [hi]
         have h3 : (fun i ↦ toWedge2 K V (Function.update p m b i)) =
             Function.update (fun i ↦ toWedge2 K V (p i)) m (toWedge2 K V b) := by
           ext i; by_cases hi : i = m <;> simp [hi]
         rw [h1, h2, h3, h]
       map_update_smul' := fun p m c a ↦ by
         have h := f.1.map_update_smul (fun i ↦ toWedge2 K V (p i)) m c (toWedge2 K V a)
         have h1 : (fun i ↦ toWedge2 K V (Function.update p m (c • a) i)) =
             Function.update (fun i ↦ toWedge2 K V (p i)) m (c • toWedge2 K V a) := by
           ext i
           by_cases hi : i = m
           · subst hi; simp [Function.update_self, map_smul]
           · simp [Function.update_of_ne hi]
         have h2 : (fun i ↦ toWedge2 K V (Function.update p m a i)) =
             Function.update (fun i ↦ toWedge2 K V (p i)) m (toWedge2 K V a) := by
           ext i; by_cases hi : i = m <;> simp [hi]
         rw [h1, h2, h] },
     (T.inducedRep.mem_tensorCochainN_iff n _).mpr fun p w ↦ by
       have h := (T.inducedRep.mem_cochainN_iff n _).mp f.2 (fun i ↦ toWedge2 K V (p i)) w
       have hX : (fun i ↦ exteriorPower.map 2 T.inducedThreeHomLeibniz.twist
           (toWedge2 K V (p i))) =
           fun i ↦ toWedge2 K V (T.inducedThreeHomLeibniz.pairTwist (p i)) := by
         funext i
         rw [EmbeddingTensor.inducedThreeHomLeibniz_twist]
         exact T.wedgeTwist_toWedge2 (p i)
       rw [hX] at h
       exact h⟩
  map_add' _ _ := by ext p w; rfl
  map_smul' _ _ := by ext p w; rfl

lemma cochainNToTensor_apply (T : EmbeddingTensor A R) (n : ℕ) (f : T.CochainN n)
    (p : Fin n → V ⊗[K] V) (w : V) :
    (T.cochainNToTensor n f).1 p w = f.1 (fun i ↦ toWedge2 K V (p i)) w := by rfl

lemma cochainNToTensor_injective (T : EmbeddingTensor A R) (n : ℕ) :
    Function.Injective (T.cochainNToTensor n) := by
  intro f g hfg
  ext X w
  choose p hp using fun i ↦ toWedge2_surjective K V (X i)
  have hX : X = fun i ↦ toWedge2 K V (p i) := funext fun i ↦ (hp i).symm
  rw [hX]
  exact congrArg (fun φ : T.inducedRep.TensorCochainN n ↦ φ.1 p w) hfg

private lemma coboundaryRaw_toWedge2 (T : EmbeddingTensor A R) (n : ℕ) (f : T.CochainN n)
    (p : Fin (n + 1) → V ⊗[K] V) (w : V) :
    T.coboundaryRaw n f.1 (fun i ↦ toWedge2 K V (p i)) w =
      (T.inducedRep.tensorCoboundaryN n (T.cochainNToTensor n f)).1 p w := by
  rw [coboundaryRaw_apply, ThreeHomLeibnizRep.tensorCoboundaryN_apply]
  congr 1
  · congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hjk : j < k
        · simp only [hjk, ↓reduceDIte, cochainNToTensor_apply]
          congr 1; congr 1
          refine congrArg f.1 (funext fun i ↦ ?_)
          by_cases hik : i = k.pred (Fin.ne_zero_of_lt hjk)
          · subst hik; simp [Function.update_self, T.wedgeBracket_toWedge2]
          · simp [Function.update_of_ne hik, T.wedgeTwist_toWedge2]
        · simp [hjk]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [cochainNToTensor_apply, T.wedgeAct_toWedge2]
        congr 1; congr 1
        refine congrArg f.1 (funext fun i ↦ ?_)
        exact T.wedgeTwist_toWedge2 (p (j.succAbove i))
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow : ∀ m : ℕ, ∀ x : V ⊗[K] V,
          (T.wedgeTwist ^ m) (toWedge2 K V x) =
            toWedge2 K V ((T.inducedThreeHomLeibniz.pairTwist ^ m) x) := by
        intro m x
        induction m with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, T.wedgeTwist_toWedge2, ← mul_apply_eq_comp,
            ← pow_succ']
      rw [hpow n (p j), T.wedgeRepLeft_toWedge2]
      rfl
  · rw [T.wedgeRepMR_toWedge2]
    rfl

private lemma coboundaryRaw_add (T : EmbeddingTensor A R) (n : ℕ)
    (f g : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ ⋀[K]^2 V) (V →ₗ[K] L)) :
    T.coboundaryRaw n (f + g) = T.coboundaryRaw n f + T.coboundaryRaw n g := by
  ext X w
  simp only [coboundaryRaw_apply, _root_.add_apply, LinearMap.add_apply, map_add, smul_add,
    Finset.sum_add_distrib]
  have h1 :
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        if hxy : x < y then
          ((-1 : ℤ) ^ (x.1 + 1)) •
            f (Function.update (fun i ↦ T.wedgeTwist (X (x.succAbove i)))
                (y.pred (Fin.ne_zero_of_lt hxy)) (T.wedgeBracket (X x) (X y))) (R.twist w) +
          ((-1 : ℤ) ^ (x.1 + 1)) •
            g (Function.update (fun i ↦ T.wedgeTwist (X (x.succAbove i)))
                (y.pred (Fin.ne_zero_of_lt hxy)) (T.wedgeBracket (X x) (X y))) (R.twist w)
        else 0) =
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        if hxy : x < y then
          ((-1 : ℤ) ^ (x.1 + 1)) •
            f (Function.update (fun i ↦ T.wedgeTwist (X (x.succAbove i)))
                (y.pred (Fin.ne_zero_of_lt hxy)) (T.wedgeBracket (X x) (X y))) (R.twist w)
        else 0) +
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        if hxy : x < y then
          ((-1 : ℤ) ^ (x.1 + 1)) •
            g (Function.update (fun i ↦ T.wedgeTwist (X (x.succAbove i)))
                (y.pred (Fin.ne_zero_of_lt hxy)) (T.wedgeBracket (X x) (X y))) (R.twist w)
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : x < y <;> simp [hxy]
  rw [h1]
  abel

private lemma coboundaryRaw_smul (T : EmbeddingTensor A R) (n : ℕ) (c : K)
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ ⋀[K]^2 V) (V →ₗ[K] L)) :
    T.coboundaryRaw n (c • f) = c • T.coboundaryRaw n f := by
  ext X w
  simp only [coboundaryRaw_apply, _root_.smul_apply, LinearMap.smul_apply, map_smul, smul_add,
    Finset.smul_sum]
  congr 1
  · congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hxy : x < y
        · simp only [hxy, ↓reduceDIte]
          exact smul_comm _ c _
        · simp only [hxy, ↓reduceDIte, smul_zero]
      · refine Finset.sum_congr rfl fun x _ ↦ smul_comm _ c _
    · refine Finset.sum_congr rfl fun x _ ↦ smul_comm _ c _
  · exact smul_comm _ c _

private lemma coboundaryRaw_mem (T : EmbeddingTensor A R) (n : ℕ) (f : T.CochainN n) :
    T.coboundaryRaw n f.1 ∈ T.CochainN (n + 1) := by
  rw [ThreeHomLeibnizRep.mem_cochainN_iff]
  intro X w
  choose p hp using fun i ↦ toWedge2_surjective K V (X i)
  have hX : X = fun i ↦ toWedge2 K V (p i) := funext fun i ↦ (hp i).symm
  have hXw : (fun i ↦ exteriorPower.map 2 T.inducedThreeHomLeibniz.twist (X i)) =
      fun i ↦ toWedge2 K V (T.inducedThreeHomLeibniz.pairTwist (p i)) := by
    funext i
    rw [hX, EmbeddingTensor.inducedThreeHomLeibniz_twist]
    exact T.wedgeTwist_toWedge2 (p i)
  rw [hXw, hX, coboundaryRaw_toWedge2, coboundaryRaw_toWedge2]
  exact (T.inducedRep.mem_tensorCochainN_iff (n + 1) _).mp
    (T.inducedRep.tensorCoboundaryN n (T.cochainNToTensor n f)).2 p w

/-- The degree-`(n + 1)` coboundary operator `δ_T : C^{n+1}_T(V, L) →ₗ[K] C^{n+2}_T(V, L)`
(`main.tex`, lines 487–496). -/
noncomputable def coboundaryN (T : EmbeddingTensor A R) (n : ℕ) :
    T.CochainN n →ₗ[K] T.CochainN (n + 1) where
  toFun f := ⟨T.coboundaryRaw n f.1, T.coboundaryRaw_mem n f⟩
  map_add' f g := Subtype.ext (T.coboundaryRaw_add n f.1 g.1)
  map_smul' c f := Subtype.ext (T.coboundaryRaw_smul n c f.1)

lemma coboundaryN_apply (T : EmbeddingTensor A R) (n : ℕ) (f : T.CochainN n)
    (X : Fin (n + 1) → ⋀[K]^2 V) (w : V) :
    (T.coboundaryN n f).1 X w =
      (∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        if hjk : j < k then
          ((-1 : ℤ) ^ (j.1 + 1)) •
            f.1 (Function.update (fun i ↦ T.wedgeTwist (X (j.succAbove i)))
                (k.pred (Fin.ne_zero_of_lt hjk)) (T.wedgeBracket (X j) (X k))) (R.twist w)
        else 0) +
      (∑ j : Fin (n + 1),
        ((-1 : ℤ) ^ (j.1 + 1)) •
          f.1 (fun i ↦ T.wedgeTwist (X (j.succAbove i))) (T.wedgeAct (X j) w)) +
      (∑ j : Fin (n + 1),
        ((-1 : ℤ) ^ (j.1 + 2)) •
          T.wedgeRepLeft ((T.wedgeTwist ^ n) (X j)) (f.1 (j.removeNth X) w)) +
      ((-1 : ℤ) ^ (n + 2)) •
        T.wedgeRepMR n (X (Fin.last n)) (f.1 (fun i : Fin n ↦ X i.castSucc)) w :=
  T.coboundaryRaw_apply n f.1 X w

/-- Intertwining between `EmbeddingTensor.coboundaryN` on `⋀[K]^2 V` and
`ThreeHomLeibnizRep.tensorCoboundaryN` on `V ⊗[K] V`. -/
lemma cochainNToTensor_coboundaryN (T : EmbeddingTensor A R) (n : ℕ) (f : T.CochainN n) :
    T.cochainNToTensor (n + 1) (T.coboundaryN n f) =
      T.inducedRep.tensorCoboundaryN n (T.cochainNToTensor n f) := by
  ext p w
  exact T.coboundaryRaw_toWedge2 n f p w

/-- On pure wedges `uᵢ ∧ vᵢ`, `EmbeddingTensor.coboundaryN` agrees with
`ThreeHomLeibnizRep.coboundaryNOnPairs` (`main.tex`, lines 491–496). -/
lemma coboundaryN_on_pairs (T : EmbeddingTensor A R) (n : ℕ) (f : T.CochainN n)
    (X : Fin (n + 1) → V × V) (w : V) :
    (T.coboundaryN n f).1 (fun i ↦ ThreeHomLieAlgebra.wedge2 (K := K) (X i).1 (X i).2) w =
      T.inducedRep.coboundaryNOnPairs n f X w := by
  have hR := T.inducedRep.coboundaryNOnPairs_eq n f X w
  rw [coboundaryN_apply, hR]
  simp only [EmbeddingTensor.inducedThreeHomLeibniz_twist,
    EmbeddingTensor.inducedThreeHomLeibniz_bracket, T.inducedRep_l_apply, T.inducedRep_m_apply,
    T.inducedRep_r_apply]
  congr 1
  · congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hjk : j < k
        · simp only [hjk, ↓reduceIte, ↓reduceDIte]
          congr 1; congr 1
          refine congrArg f.1 ?_
          conv_rhs => rw [← succAbove_pred_of_lt hjk]
          rw [removeNth_update_succAbove]
          funext i
          rw [Function.update_apply, Function.update_apply]
          by_cases hik : i = k.pred (Fin.ne_zero_of_lt hjk)
          · subst hik
            simp only [↓reduceIte]
            rw [T.wedgeBracket_wedge2, succAbove_pred_of_lt hjk]
            simp only [inducedBracket_apply]
          · simp only [hik, ↓reduceIte, Fin.removeNth_apply, T.wedgeTwist_wedge2]
        · simp [hjk]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [T.wedgeAct_wedge2, inducedBracket_apply]
        congr 1; congr 1
        refine congrArg f.1 (funext fun i ↦ ?_)
        simp only [Fin.removeNth_apply, T.wedgeTwist_wedge2]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have htw : ((T.wedgeTwist ^ n) (ThreeHomLieAlgebra.wedge2 (K := K) (X j).1 (X j).2)) =
          ThreeHomLieAlgebra.wedge2 (K := K) ((R.twist ^ n) (X j).1) ((R.twist ^ n) (X j).2) :=
        wedge2_pow_map R.twist n (X j).1 (X j).2
      rw [htw, T.wedgeRepLeft_wedge2, repLeft_apply]
  · rw [T.wedgeRepMR_wedge2]
    simp only [repMid_apply, repRight_apply]

/-- Compatibility in degree `1`: under `cochainNZeroEquiv` and `cochainNOneToCochain2`,
`T.coboundaryN 0` agrees with `T.coboundary1`. -/
lemma cochainNOneToCochain2_coboundaryN_zero (T : EmbeddingTensor A R) (f : T.CochainN 0) :
    T.cochainNOneToCochain2 (T.coboundaryN 0 f) =
      T.coboundary1 (T.cochainNZeroEquiv f) := by
  ext u v w
  have hempty : ∀ q : Fin 0 → ⋀[K]^2 V, q = Fin.elim0 := fun q ↦ funext fun i ↦ Fin.elim0 i
  simp only [cochainNOneToCochain2, LinearMap.coe_mk, AddHom.coe_mk, coboundaryN_apply,
    Nat.reduceAdd, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, not_lt_zero, ↓reduceDIte,
    Finset.sum_singleton, Finset.sum_const_zero, zero_add, Fin.val_eq_zero, pow_one, neg_smul,
    one_smul, T.wedgeAct_wedge2, even_two, Even.neg_pow, one_pow, pow_zero, one_apply_eq_self,
    T.wedgeRepLeft_wedge2, T.wedgeRepMR_wedge2, smul_add, coboundary1_apply, cochainNZeroEquiv,
    LinearEquiv.coe_mk, hempty, inducedBracket_apply, repLeft_apply, repMid_apply, repRight_apply]
  abel

/-! ### `δ_T ∘ δ_T = 0` in all degrees and cohomology groups `H^n_T(V, L)` -/

/-- The composition `δ_T ∘ δ_T : C^{n+1}_T(V, L) →ₗ[K] C^{n+3}_T(V, L)` is zero for every
`n : ℕ` (`n + 1 ≥ 1`). -/
theorem coboundaryN_comp_coboundaryN (T : EmbeddingTensor A R) (n : ℕ) :
    (T.coboundaryN (n + 1)).comp (T.coboundaryN n) = 0 := by
  apply LinearMap.ext
  intro f
  apply T.cochainNToTensor_injective (n + 2)
  rw [LinearMap.zero_apply, map_zero, LinearMap.comp_apply, cochainNToTensor_coboundaryN,
    cochainNToTensor_coboundaryN]
  exact LinearMap.congr_fun (T.inducedRep.tensorCoboundaryN_comp_tensorCoboundaryN n)
    (T.cochainNToTensor n f)

/-- The `K`-submodule `Z^{n+1}_T(V, L) = ker δ_T` of `(n + 1)`-cocycles (`n + 1 ≥ 1`). -/
noncomputable def CocyclesN (T : EmbeddingTensor A R) (n : ℕ) : Submodule K (T.CochainN n) :=
  LinearMap.ker (T.coboundaryN n)

lemma mem_cocyclesN_iff (T : EmbeddingTensor A R) (n : ℕ) (f : T.CochainN n) :
    f ∈ T.CocyclesN n ↔ T.coboundaryN n f = 0 := by rfl

/-- The `K`-submodule `B^{n+1}_T(V, L) = im δ_T` of `(n + 1)`-coboundaries (`n + 1 ≥ 1`). -/
noncomputable def CoboundariesN (T : EmbeddingTensor A R) (hR : R.IsRegular) :
    (n : ℕ) → Submodule K (T.CochainN n)
  | 0 => (T.Coboundaries1 hR).comap (T.cochainNZeroEquiv : T.CochainN 0 →ₗ[K] T.Cochain1)
  | k + 1 => LinearMap.range (T.coboundaryN k)

/-- Every `(n + 1)`-coboundary of `T` is an `(n + 1)`-cocycle (`B^{n+1}_T ≤ Z^{n+1}_T`) for all
`n : ℕ` (`n + 1 ≥ 1`), under regularity in degree `1` (`n = 0`) and unconditionally for
`n ≥ 1`. -/
theorem coboundariesN_le_cocyclesN (T : EmbeddingTensor A R) (hA : A.IsRegular)
    (hR : R.IsRegular) (n : ℕ) :
    T.CoboundariesN hR n ≤ T.CocyclesN n := by
  cases n with
  | zero =>
    intro f hf
    rw [CoboundariesN, Submodule.mem_comap, LinearEquiv.coe_coe] at hf
    have h1 : T.coboundary1 (T.cochainNZeroEquiv f) = 0 :=
      (T.mem_cocycles1_iff _).mp (T.coboundaries1_le_cocycles1 hA hR hf)
    rw [mem_cocyclesN_iff]
    apply T.cochainNOneToCochain2_injective
    rw [cochainNOneToCochain2_coboundaryN_zero, h1, map_zero]
  | succ k =>
    rintro _ ⟨f, rfl⟩
    exact LinearMap.congr_fun (T.coboundaryN_comp_coboundaryN k) f

/-- `B^{n+1}_T(V, L)` viewed as a `K`-submodule of `Z^{n+1}_T(V, L)`. -/
noncomputable def coboundariesNInCocyclesN (T : EmbeddingTensor A R) (hR : R.IsRegular) (n : ℕ) :
    Submodule K (T.CocyclesN n) :=
  (T.CoboundariesN hR n).comap (T.CocyclesN n).subtype

/-- The `(n + 1)`-th cohomology group `H^{n+1}_T(V, L) = Z^{n+1}_T(V, L) / B^{n+1}_T(V, L)` of an
embedding tensor `T` for all degrees `n + 1 ≥ 1` (`main.tex`, lines 540–543). -/
abbrev CohomologyN (T : EmbeddingTensor A R) (hR : R.IsRegular) (n : ℕ) :=
  T.CocyclesN n ⧸ T.coboundariesNInCocyclesN hR n

/-- The cohomology class `[f] ∈ H^{n+1}_T(V, L)` of an `(n + 1)`-cocycle `f ∈ Z^{n+1}_T(V, L)`. -/
noncomputable def cohomologyClassN (T : EmbeddingTensor A R) (hR : R.IsRegular) (n : ℕ)
    (f : T.CocyclesN n) : T.CohomologyN hR n :=
  Submodule.Quotient.mk f

lemma cohomologyClassN_eq_iff (T : EmbeddingTensor A R) (hR : R.IsRegular) (n : ℕ)
    (f₁ f₂ : T.CocyclesN n) :
    T.cohomologyClassN hR n f₁ = T.cohomologyClassN hR n f₂ ↔
      f₁.1 - f₂.1 ∈ T.CoboundariesN hR n := by
  rw [show T.cohomologyClassN hR n f₁ = Submodule.Quotient.mk f₁ from rfl,
    show T.cohomologyClassN hR n f₂ = Submodule.Quotient.mk f₂ from rfl,
    Submodule.Quotient.eq, coboundariesNInCocyclesN, Submodule.mem_comap,
    Submodule.coe_subtype, Submodule.coe_sub]

/-- Canonical linear equivalence `H¹_T(V, L) = T.CohomologyN hR 0 ≃ₗ[K] T.Cohomology1 hR`. -/
noncomputable def cohomologyNZeroEquiv (T : EmbeddingTensor A R) (hR : R.IsRegular) :
    T.CohomologyN hR 0 ≃ₗ[K] T.Cohomology1 hR :=
  let hcocycles : T.CocyclesN 0 ≃ₗ[K] T.Cocycles1 :=
    { toFun := fun f ↦ ⟨T.cochainNZeroEquiv f.1, by
        rw [mem_cocycles1_iff, ← cochainNOneToCochain2_coboundaryN_zero,
          (T.mem_cocyclesN_iff 0 f.1).mp f.2, map_zero]⟩
      invFun := fun g ↦ ⟨T.cochainNZeroEquiv.symm g.1, by
        rw [mem_cocyclesN_iff]
        apply T.cochainNOneToCochain2_injective
        rw [cochainNOneToCochain2_coboundaryN_zero, LinearEquiv.apply_symm_apply,
          (T.mem_cocycles1_iff g.1).mp g.2, map_zero]⟩
      left_inv := fun f ↦ Subtype.ext (T.cochainNZeroEquiv.symm_apply_apply f.1)
      right_inv := fun g ↦ Subtype.ext (T.cochainNZeroEquiv.apply_symm_apply g.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  Submodule.Quotient.equiv (T.coboundariesNInCocyclesN hR 0) (T.coboundaries1InCocycles1 hR)
    hcocycles (by
      ext f
      rw [T.mem_coboundaries1InCocycles1_iff hR]
      simp only [Submodule.mem_map, coboundariesNInCocyclesN,
        Submodule.mem_comap, Submodule.coe_subtype, CoboundariesN, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact hg
      · intro hf
        refine ⟨hcocycles.symm f, ?_, hcocycles.apply_symm_apply f⟩
        change T.cochainNZeroEquiv (T.cochainNZeroEquiv.symm f.1) ∈ T.Coboundaries1 hR
        rw [LinearEquiv.apply_symm_apply]
        exact hf)

end EmbeddingTensor

end Papers.arxiv_2307_00961
