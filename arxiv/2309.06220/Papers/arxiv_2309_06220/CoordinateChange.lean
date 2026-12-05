module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Fisher, Mengzhen Liu, "Minimisation of
   2-coverings of genus 2 Jacobians", arXiv:2309.06220, https://arxiv.org/abs/2309.06220, DOI:
   https://doi.org/10.1007/s00229-024-01602-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.SteinbergThree
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Papers.arxiv_2309_06220.QuadraticForms

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Kernel, Rank, Reduction Surjectivity, and Exterior Coordinate Changes

Characteristic-free kernel and rank of `6`-variable quadratic forms, modular reduction surjectivity
for `GL_4` and `SL_4`, exterior subspaces `V₀` and `V₁`, and exterior coordinate-change
equivalences (`\label{lem:cc}`), proved under standard Lean axioms from Tom Fisher and Mengzhen Liu,
*Minimisation of 2-coverings of genus 2 Jacobians* (`arXiv:2309.06220`, Sections 2 and 3).
Source discrepancies: None.
-/

public section
namespace Papers.arxiv_2309_06220
open scoped Matrix

/-! ### 1. Kernel and Rank of Six-Variable Quadratic Forms -/
section KernelAndRank

/-- The kernel (radical) of `H : QuadraticForm k (Fin 6 → k)` in all characteristics. -/
def kerQuad {k : Type*} [Field k] (H : QuadraticForm k (Fin 6 → k)) : Submodule k (Fin 6 → k) :=
  H.radical
/-- Definitional unfolding of `kerQuad`. -/
theorem kerQuad_def {k : Type*} [Field k] (H : QuadraticForm k (Fin 6 → k)) :
    kerQuad H = H.radical := by rfl
/-- Membership criterion for `kerQuad H`. -/
@[simp] theorem mem_kerQuad_iff {k : Type*} [Field k] (H : QuadraticForm k (Fin 6 → k))
    (z : Fin 6 → k) : z ∈ kerQuad H ↔ H z = 0 ∧ QuadraticMap.polarBilin H z = 0 := by rfl

/-- The rank of `H : QuadraticForm k (Fin 6 → k)`, defined as `6 - dim (kerQuad H)`. -/
noncomputable def rankQuad {k : Type*} [Field k] (H : QuadraticForm k (Fin 6 → k)) : ℕ :=
  6 - Module.finrank k (kerQuad H)
/-- Definitional unfolding of `rankQuad`. -/
theorem rankQuad_def {k : Type*} [Field k] (H : QuadraticForm k (Fin 6 → k)) :
    rankQuad H = 6 - Module.finrank k (kerQuad H) := by rfl
/-- The rank of a `6`-variable quadratic form is at most `6`. -/
theorem rankQuad_le_six {k : Type*} [Field k] (H : QuadraticForm k (Fin 6 → k)) :
    rankQuad H ≤ 6 := Nat.sub_le _ _

/-- Dimension-rank identity `finrank k (kerQuad H) + rankQuad H = 6`. -/
theorem finrank_kerQuad_add_rankQuad_eq_six {k : Type*} [Field k]
    (H : QuadraticForm k (Fin 6 → k)) : Module.finrank k (kerQuad H) + rankQuad H = 6 := by
  have := Submodule.finrank_le (kerQuad H)
  rw [Module.finrank_fin_fun] at this; rw [rankQuad_def]; omega
private theorem coord_eq_sum_single {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R) :
    z = ∑ j : Fin n, z j • Pi.single j (1 : R) := by
  ext m; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
private theorem hessian_mulVec_eq_polar {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R))
    (z : Fin 6 → R) (i : Fin 6) :
    (hessianMat H *ᵥ z) i = QuadraticMap.polarBilin H z (Pi.single i 1) := by
  rw [Matrix.mulVec, dotProduct]; (conv_rhs => rw [coord_eq_sum_single z, map_sum])
  simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hessianMat_apply,
    QuadraticMap.polarBilin_apply_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [QuadraticMap.polar_comm, mul_comm]
private theorem eval_pderiv_quadToMvPoly {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R))
    (z : Fin 6 → R) (i : Fin 6) :
    MvPolynomial.eval z (MvPolynomial.pderiv i (quadToMvPoly H)) = (hessianMat H *ᵥ z) i := by
  rw [hessian_mulVec_eq_polar, QuadraticMap.polarBilin_apply_apply]
  (conv_rhs => rw [← quadOfUpper_coeffUpper H]); rw [quadToMvPoly_def]
  simp only [map_sum, QuadraticMap.polar, quadOfUpper_apply, Pi.add_apply]
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_assoc, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul]
  simp only [map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.pderiv_X, Pi.single_apply,
    MvPolynomial.eval_X, eq_comm]; split_ifs <;> simp <;> ring
private theorem polarBilin_eq_zero_iff_hessianMat {R : Type*} [CommRing R]
    (H : QuadraticForm R (Fin 6 → R)) (z : Fin 6 → R) :
    QuadraticMap.polarBilin H z = 0 ↔ hessianMat H *ᵥ z = 0 := by
  refine ⟨fun h ↦ by ext i; rw [hessian_mulVec_eq_polar, h]; rfl, fun h ↦ LinearMap.ext fun y ↦ ?_⟩
  rw [coord_eq_sum_single y, map_sum, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, ← hessian_mulVec_eq_polar, h]; simp

/-- Characteristic-free characterization of `kerQuad H` via `H` and partial derivatives. -/
theorem mem_kerQuad_iff_pderiv {k : Type*} [Field k] (H : QuadraticForm k (Fin 6 → k))
    (z : Fin 6 → k) : z ∈ kerQuad H ↔ H z = 0 ∧
      ∀ i : Fin 6, MvPolynomial.eval z (MvPolynomial.pderiv i (quadToMvPoly H)) = 0 := by
  rw [mem_kerQuad_iff, polarBilin_eq_zero_iff_hessianMat]
  simp_rw [eval_pderiv_quadToMvPoly, funext_iff, Pi.zero_apply]

/-- Over a field with `(2 : k) ≠ 0`, `kerQuad H` is the kernel of `hessianMat H`. -/
theorem kerQuad_eq_ker_hessianMat {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (H : QuadraticForm k (Fin 6 → k)) : kerQuad H = LinearMap.ker (hessianMat H).mulVecLin := by
  have := invertibleOfNonzero h2; rw [kerQuad_def, QuadraticMap.radical_eq_ker_polarBilin]
  ext z; simp [LinearMap.mem_ker, polarBilin_eq_zero_iff_hessianMat]
private theorem kerQuad_comp_gl {k : Type*} [Field k] (H : QuadraticForm k (Fin 6 → k))
    (M : GL (Fin 6) k) : kerQuad (H.comp M.1.mulVecLin) = (kerQuad H).comap M.1.mulVecLin := by
  ext z; simp only [mem_kerQuad_iff, QuadraticMap.comp_apply, Matrix.mulVecLin_apply,
    Submodule.mem_comap, LinearMap.ext_iff, LinearMap.zero_apply,
    QuadraticMap.polarBilin_apply_apply]
  refine ⟨fun ⟨hz, hp⟩ ↦ ⟨hz, fun y ↦ ?_⟩, fun ⟨hz, hp⟩ ↦ ⟨hz, fun y ↦ ?_⟩⟩
  · have h := hp (M⁻¹.1 *ᵥ y)
    simpa [QuadraticMap.polar, map_add, Matrix.mulVec_mulVec] using h
  · simpa [QuadraticMap.polar, map_add] using hp (M.1 *ᵥ y)

/-- Kernel of `H.comp (wedge2 P.1).mulVecLin` for `P : GL (Fin 4) k`. -/
theorem kerQuad_comp_wedge2 {k : Type*} [Field k] (H : QuadraticForm k (Fin 6 → k))
    (P : GL (Fin 4) k) : kerQuad (H.comp (wedge2 P.1).mulVecLin) =
      (kerQuad H).comap (wedge2 P.1).mulVecLin := kerQuad_comp_gl H (wedge2GLHom k P)
private theorem rankQuad_comp_gl {k : Type*} [Field k] (H : QuadraticForm k (Fin 6 → k))
    (M : GL (Fin 6) k) : rankQuad (H.comp M.1.mulVecLin) = rankQuad H := by
  let e := (Matrix.GeneralLinearGroup.toLin M).toLinearEquiv
  have hcm : (kerQuad H).comap e.toLinearMap = (kerQuad H).map e.symm.toLinearMap := by
    ext z; exact ⟨fun h ↦ ⟨e z, h, e.symm_apply_apply z⟩,
      fun ⟨_, h, hy⟩ ↦ by subst hy; simpa [Submodule.mem_comap] using h⟩
  rw [rankQuad_def, rankQuad_def, kerQuad_comp_gl, show M.1.mulVecLin = e.toLinearMap from rfl,
    hcm, LinearEquiv.finrank_map_eq e.symm]

/-- `rankQuad` is invariant under `wedge2 P` for `P : GL (Fin 4) k`. -/
theorem rankQuad_comp_wedge2 {k : Type*} [Field k] (H : QuadraticForm k (Fin 6 → k))
    (P : GL (Fin 4) k) : rankQuad (H.comp (wedge2 P.1).mulVecLin) = rankQuad H :=
  rankQuad_comp_gl H (wedge2GLHom k P)

/-- `rankQuad` is invariant under `(P.1.det)⁻¹ • H ∘ ∧^2 P`. -/
theorem rankQuad_det_inv_smul_wedge2 {k : Type*} [Field k] (H : QuadraticForm k (Fin 6 → k))
    (P : GL (Fin 4) k) : rankQuad ((P.1.det)⁻¹ • H.comp (wedge2 P.1).mulVecLin) = rankQuad H := by
  rw [rankQuad_def, show kerQuad ((P.1.det)⁻¹ • H.comp (wedge2 P.1).mulVecLin) =
    kerQuad (H.comp (wedge2 P.1).mulVecLin) from by ext z; simp [QuadraticMap.polar_smul,
    LinearMap.ext_iff, inv_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero P)],
    ← rankQuad_def, rankQuad_comp_wedge2]

/-- `rankQuad` is invariant under passing to the dual quadratic form `dualQuad H`. -/
theorem rankQuad_dualQuad {k : Type*} [Field k] (H : QuadraticForm k (Fin 6 → k)) :
    rankQuad (dualQuad H) = rankQuad H :=
  rankQuad_comp_gl H ⟨bG k, bG k, bG_mul_self k, bG_mul_self k⟩

/-- A rank-`1` quadratic form `H` over `k` factors as `c * ℓ(z)^2` with `ker ℓ = kerQuad H`. -/
theorem kerQuad_rankQuad_eq_one_exists_sq {k : Type*} [Field k]
    (H : QuadraticForm k (Fin 6 → k)) (h1 : rankQuad H = 1) :
    ∃ (ℓ : (Fin 6 → k) →ₗ[k] k) (c : kˣ),
      ℓ ≠ 0 ∧ LinearMap.ker ℓ = kerQuad H ∧ ∀ z, H z = c.1 * (ℓ z) ^ 2 := by
  have hker : Module.finrank k (kerQuad H) = 5 := by
    have := finrank_kerQuad_add_rankQuad_eq_six H; omega
  let φ := LinearEquiv.ofFinrankEq ((Fin 6 → k) ⧸ kerQuad H) k (by
    have := Submodule.finrank_quotient_add_finrank (kerQuad H)
    rw [Module.finrank_fin_fun, hker] at this; rw [Module.finrank_self]; omega)
  let ℓ : (Fin 6 → k) →ₗ[k] k := φ.toLinearMap.comp (kerQuad H).mkQ
  obtain ⟨v₀, hv₀⟩ := (φ.surjective.comp (Submodule.Quotient.mk_surjective _)) 1
  change ℓ v₀ = 1 at hv₀; have hker_eq : LinearMap.ker ℓ = kerQuad H := by ext z; simp [ℓ]
  have hform (z : Fin 6 → k) : H z = H v₀ * (ℓ z) ^ 2 := by
    have hr : z - ℓ z • v₀ ∈ kerQuad H := by rw [← hker_eq, LinearMap.mem_ker]; simp [hv₀]
    (conv_lhs => rw [show z = (z - ℓ z • v₀) + ℓ z • v₀ by abel])
    rw [QuadraticMap.map_add H _ (ℓ z • v₀), ((mem_kerQuad_iff H _).mp hr).1, zero_add,
      ← QuadraticMap.polarBilin_apply_apply, ((mem_kerQuad_iff H _).mp hr).2,
      LinearMap.zero_apply, add_zero, QuadraticMap.map_smul, smul_eq_mul]; ring
  refine ⟨ℓ, Units.mk0 (H v₀) fun h0 ↦ ?_, fun h ↦ one_ne_zero (by rw [← hv₀, h]; rfl),
    hker_eq, hform⟩
  have htop : kerQuad H = ⊤ := by
    ext z; simp [show H = 0 by ext w; simp [hform w, h0], LinearMap.ext_iff, QuadraticMap.polar]
  rw [htop, finrank_top, Module.finrank_fin_fun] at hker; omega

end KernelAndRank

/-! ### 2. Reduction Surjectivity -/
section ReductionSurjectivity

/-- Surjectivity of `GL_4(𝒪) →* GL_4(k)` for any local ring `𝒪`. -/
theorem gl_map_residue_surjective {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪] :
    Function.Surjective (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) :
      GL (Fin 4) 𝒪 →* GL (Fin 4) (IsLocalRing.ResidueField 𝒪)) := by
  intro A; let M : Matrix (Fin 4) (Fin 4) 𝒪 :=
    Matrix.of fun i j ↦ Classical.choose (IsLocalRing.residue_surjective (A i j))
  have hM : M.map (IsLocalRing.residue 𝒪) = A.1 := by
    ext i j; exact Classical.choose_spec (IsLocalRing.residue_surjective (A i j))
  exact ⟨Matrix.GeneralLinearGroup.mk'' M (isUnit_of_map_unit (IsLocalRing.residue 𝒪) M.det <| by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hM]; exact A.det.isUnit),
    by ext i j; exact congrFun (congrFun hM i) j⟩

/-- Surjectivity of modular reduction `SL_4(ℤ) →* SL_4(ℤ/mℤ)` for any `m > 0`. -/
theorem sl_map_zmod_surjective (m : ℕ) (hm : 0 < m) :
    Function.Surjective (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod m)) :
      Matrix.SpecialLinearGroup (Fin 4) ℤ →* Matrix.SpecialLinearGroup (Fin 4) (ZMod m)) :=
  Matrix.SpecialLinearGroup.map_intCast_zmod_surjective_of_pos 4 m hm

end ReductionSurjectivity

/-! ### 3. Exterior Pairing, Lemma 3.1, and Isotropic Coordinate Changes -/
section ExteriorPairingAndLemmaCC

/-- Embedding of `Fin 6 → k` into degree `2` of `ExteriorAlgebra k (Fin 4 → k)`. -/
noncomputable def bivectorToExt {k : Type*} [Field k] :
    (Fin 6 → k) →ₗ[k] ExteriorAlgebra k (Fin 4 → k) where
  toFun w := ∑ i : Fin 6, w i • (ExteriorAlgebra.ι k (Pi.single (pairOfFin6 i).1.1 (1 : k)) *
    ExteriorAlgebra.ι k (Pi.single (pairOfFin6 i).1.2 (1 : k)))
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
    smul_smul]
/-- Definitional unfolding of `bivectorToExt`. -/
theorem bivectorToExt_def {k : Type*} [Field k] (w : Fin 6 → k) : bivectorToExt w =
    ∑ i : Fin 6, w i • (ExteriorAlgebra.ι k (Pi.single (pairOfFin6 i).1.1 (1 : k)) *
      ExteriorAlgebra.ι k (Pi.single (pairOfFin6 i).1.2 (1 : k))) := by rfl
/-- Evaluation of `bivectorToExt` on `Pi.single i 1`. -/
@[simp] theorem bivectorToExt_single {k : Type*} [Field k] (i : Fin 6) :
    bivectorToExt (Pi.single i (1 : k)) = ExteriorAlgebra.ι k (Pi.single (pairOfFin6 i).1.1 1) *
      ExteriorAlgebra.ι k (Pi.single (pairOfFin6 i).1.2 1) := by
  rw [bivectorToExt_def, Finset.sum_eq_single i] <;> simp +contextual

/-- The annihilating subspace `V₀(W) = {v ∈ k⁴ | ∀ w ∈ W, v ∧ w = 0}`. -/
def subspaceV0 {k : Type*} [Field k] (W : Submodule k (Fin 6 → k)) : Submodule k (Fin 4 → k) where
  carrier := {v | ∀ w ∈ W, ExteriorAlgebra.ι k v * bivectorToExt w = 0}
  zero_mem' _ _ := by simp
  add_mem' h₁ h₂ w hw := by rw [map_add, add_mul, h₁ w hw, h₂ w hw, add_zero]
  smul_mem' _ _ h w hw := by rw [map_smul, Algebra.smul_mul_assoc, h w hw, smul_zero]
/-- Definitional unfolding of `subspaceV0`. -/
theorem subspaceV0_def {k : Type*} [Field k] (W : Submodule k (Fin 6 → k)) :
    (subspaceV0 W : Set (Fin 4 → k)) =
      {v | ∀ w ∈ W, ExteriorAlgebra.ι k v * bivectorToExt w = 0} := by rfl
/-- Membership criterion for `subspaceV0 W`. -/
@[simp] theorem mem_subspaceV0_iff {k : Type*} [Field k] (W : Submodule k (Fin 6 → k))
    (v : Fin 4 → k) : v ∈ subspaceV0 W ↔ ∀ w ∈ W, ExteriorAlgebra.ι k v * bivectorToExt w = 0 := by
  rfl

/-- The `G`-orthogonal complement `orthoG W = {z ∈ k⁶ | ∀ w ∈ W, polar (kleinG k) z w = 0}`. -/
def orthoG {k : Type*} [Field k] (W : Submodule k (Fin 6 → k)) : Submodule k (Fin 6 → k) where
  carrier := {z | ∀ w ∈ W, QuadraticMap.polar (kleinG k) z w = 0}
  zero_mem' _ _ := by simp
  add_mem' h₁ h₂ w hw := by rw [QuadraticMap.polar_add_left, h₁ w hw, h₂ w hw, add_zero]
  smul_mem' _ _ h w hw := by rw [QuadraticMap.polar_smul_left, smul_eq_mul, h w hw, mul_zero]
/-- Definitional unfolding of `orthoG`. -/
theorem orthoG_def {k : Type*} [Field k] (W : Submodule k (Fin 6 → k)) :
    (orthoG W : Set (Fin 6 → k)) = {z | ∀ w ∈ W, QuadraticMap.polar (kleinG k) z w = 0} := by rfl
/-- Membership criterion for `orthoG W`. -/
@[simp] theorem mem_orthoG_iff {k : Type*} [Field k] (W : Submodule k (Fin 6 → k)) (z : Fin 6 → k) :
    z ∈ orthoG W ↔ ∀ w ∈ W, QuadraticMap.polar (kleinG k) z w = 0 := by rfl

/-- The exterior annihilator `V₁(W) := V₀(W^{⊥_G})`. -/
def subspaceV1 {k : Type*} [Field k] (W : Submodule k (Fin 6 → k)) : Submodule k (Fin 4 → k) :=
  subspaceV0 (orthoG W)
/-- Definitional unfolding of `subspaceV1`. -/
theorem subspaceV1_def {k : Type*} [Field k] (W : Submodule k (Fin 6 → k)) :
    subspaceV1 W = subspaceV0 (orthoG W) := by rfl
/-- Membership criterion for `subspaceV1 W`. -/
@[simp] theorem mem_subspaceV1_iff {k : Type*} [Field k] (W : Submodule k (Fin 6 → k))
    (v : Fin 4 → k) : v ∈ subspaceV1 W ↔
      ∀ z ∈ orthoG W, ExteriorAlgebra.ι k v * bivectorToExt z = 0 := by rfl

/-- Subspace of `Fin 6 → k` spanned by standard basis vectors indexed by `s : Finset (Fin 6)`. -/
def spanFin6 {k : Type*} [Field k] (s : Finset (Fin 6)) : Submodule k (Fin 6 → k) :=
  Submodule.span k {v | ∃ i ∈ s, v = Pi.single i (1 : k)}
/-- Definitional unfolding of `spanFin6`. -/
theorem spanFin6_def {k : Type*} [Field k] (s : Finset (Fin 6)) :
    spanFin6 (k := k) s = Submodule.span k {v | ∃ i ∈ s, v = Pi.single i (1 : k)} := by rfl
private theorem mem_span_single_finset {k : Type*} [Field k] {n : ℕ}
    (s : Finset (Fin n)) (w : Fin n → k) :
    w ∈ Submodule.span k {v | ∃ i ∈ s, v = Pi.single i (1 : k)} ↔ ∀ i, i ∉ s → w i = 0 := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · induction hw using Submodule.span_induction with
    | mem _ h => rcases h with ⟨j, _, rfl⟩; exact fun i _ ↦ Pi.single_eq_of_ne (by grind) 1
    | zero => simp
    | add _ _ _ _ hx hy => exact fun i hi ↦ by simp [hx i hi, hy i hi]
    | smul _ _ _ hx => exact fun i hi ↦ by simp [hx i hi]
  · rw [show w = ∑ i ∈ s, w i • Pi.single i (1 : k) by
      ext j; rw [Finset.sum_apply]; by_cases hj : j ∈ s
      · rw [Finset.sum_eq_single j] <;> simp +contextual [hj]
      · rw [hw j hj, Finset.sum_eq_zero]; intro i _; simp [Pi.single_eq_of_ne (by grind : j ≠ i)]]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
/-- Coordinate characterization of membership in `spanFin6 s`. -/
@[simp] theorem mem_spanFin6_iff {k : Type*} [Field k] (s : Finset (Fin 6)) (w : Fin 6 → k) :
    w ∈ spanFin6 s ↔ ∀ i : Fin 6, i ∉ s → w i = 0 := by rw [spanFin6_def, mem_span_single_finset]

/-- Subspace of `Fin 4 → k` spanned by the first `r` standard basis vectors. -/
def spanFin4 {k : Type*} [Field k] (r : ℕ) : Submodule k (Fin 4 → k) :=
  Submodule.span k {v | ∃ i : Fin 4, (i : ℕ) < r ∧ v = Pi.single i (1 : k)}
/-- Definitional unfolding of `spanFin4`. -/
theorem spanFin4_def {k : Type*} [Field k] (r : ℕ) : spanFin4 (k := k) r =
    Submodule.span k {v | ∃ i : Fin 4, (i : ℕ) < r ∧ v = Pi.single i (1 : k)} := by rfl
/-- Coordinate characterization of membership in `spanFin4 r`. -/
@[simp] theorem mem_spanFin4_iff {k : Type*} [Field k] (r : ℕ) (v : Fin 4 → k) :
    v ∈ spanFin4 r ↔ ∀ i : Fin 4, r ≤ (i : ℕ) → v i = 0 := by
  rw [spanFin4_def, show {v : Fin 4 → k | ∃ i : Fin 4, (i : ℕ) < r ∧ v = Pi.single i 1} =
    {v | ∃ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ (i : ℕ) < r), v = Pi.single i (1 : k)} by
    ext; simp, mem_span_single_finset]; simp
/-- Dimension of `spanFin6 s` equals `s.card`. -/
theorem finrank_spanFin6 {k : Type*} [Field k] (s : Finset (Fin 6)) :
    Module.finrank k (spanFin6 (k := k) s) = s.card := by
  rw [spanFin6_def, show {v : Fin 6 → k | ∃ i ∈ s, v = Pi.single i 1} =
    Set.range (fun i : s ↦ (Pi.single i.1 (1 : k) : Fin 6 → k)) by ext v; simp [eq_comm]]
  have hli : LinearIndependent k (fun i : s ↦ Pi.basisFun k (Fin 6) i.1) :=
    (Pi.basisFun k (Fin 6)).linearIndependent.comp (Subtype.val : s → Fin 6) Subtype.val_injective
  have hli' : LinearIndependent k (fun i : s ↦ (Pi.single i.1 (1 : k) : Fin 6 → k)) := by
    rwa [show (fun i : s ↦ Pi.basisFun k (Fin 6) i.1) = _ from
      funext fun i ↦ Pi.basisFun_apply k (Fin 6) i.1] at hli
  rw [Module.finrank_eq_card_basis (Module.Basis.span hli'), Fintype.card_coe]
private theorem span04_eq {k : Type*} [Field k] : Submodule.span k {Pi.single 0 (1 : k),
    Pi.single 1 1, Pi.single 2 1, Pi.single 3 1, Pi.single 4 1} = spanFin6 {0, 1, 2, 3, 4} := by
  rw [spanFin6_def]; congr 1; ext; simp
private theorem span4_2_eq {k : Type*} [Field k] :
    Submodule.span k {Pi.single 0 (1 : k), Pi.single 1 1} = spanFin4 2 := by
  rw [spanFin4_def]; congr 1; ext v
  exact ⟨by rintro (rfl | rfl) <;> [exact ⟨0, by decide, rfl⟩; exact ⟨1, by decide, rfl⟩],
    by rintro ⟨i, hi, rfl⟩; fin_cases i <;> simp at hi ⊢⟩
private theorem wedge2_mulVec_inv {k : Type*} [Field k] (P : GL (Fin 4) k) (z : Fin 6 → k) :
    wedge2 P.1 *ᵥ (wedge2 P⁻¹.1 *ᵥ z) = z := by
  rw [Matrix.mulVec_mulVec, ← wedge2_mul, P.mul_inv, wedge2_one, Matrix.one_mulVec]
private theorem wedge2_inv_mulVec {k : Type*} [Field k] (P : GL (Fin 4) k) (z : Fin 6 → k) :
    wedge2 P⁻¹.1 *ᵥ (wedge2 P.1 *ᵥ z) = z := by
  rw [Matrix.mulVec_mulVec, ← wedge2_mul, P.inv_mul, wedge2_one, Matrix.one_mulVec]

/-- Preimage of a subspace under `wedge2 P` equals its image under `wedge2 P⁻¹`. -/
theorem comap_wedge2_eq_map_inv {k : Type*} [Field k] (W : Submodule k (Fin 6 → k))
    (P : GL (Fin 4) k) : W.comap (wedge2 P.1).mulVecLin = W.map (wedge2 P⁻¹.1).mulVecLin := by
  ext z; simp only [Submodule.mem_comap, Submodule.mem_map, Matrix.mulVecLin_apply]
  exact ⟨fun hz ↦ ⟨wedge2 P.1 *ᵥ z, hz, wedge2_inv_mulVec P z⟩,
    fun ⟨y, hy, hyz⟩ ↦ by rw [← hyz, wedge2_mulVec_inv]; exact hy⟩

/-- `wedge2 P` preserves subspace dimension. -/
theorem finrank_map_wedge2 {k : Type*} [Field k] (W : Submodule k (Fin 6 → k))
    (P : GL (Fin 4) k) : Module.finrank k (W.map (wedge2 P.1).mulVecLin) = Module.finrank k W :=
  LinearEquiv.finrank_map_eq ((Matrix.GeneralLinearGroup.toLin (wedge2GLHom k P)).toLinearEquiv) W
private theorem exteriorAlgebra_map_bivectorToExt {k : Type*} [Field k]
    (P : Matrix (Fin 4) (Fin 4) k) (w : Fin 6 → k) :
    ExteriorAlgebra.map P.mulVecLin (bivectorToExt w) = bivectorToExt (wedge2 P *ᵥ w) := by
  let E (r s : Fin 4) : ExteriorAlgebra k (Fin 4 → k) :=
    ExteriorAlgebra.ι k (Pi.single r 1) * ExteriorAlgebra.ι k (Pi.single s 1)
  have hswap (r s : Fin 4) : E s r = -E r s :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  have hmul (a : Fin 4) : P *ᵥ Pi.single a (1 : k) = ∑ r : Fin 4, P r a • Pi.single r 1 := by
    ext r; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  have hpair (i : Fin 6) : ExteriorAlgebra.map P.mulVecLin
      (E (pairOfFin6 i).1.1 (pairOfFin6 i).1.2) =
      ∑ q : Fin 6, wedge2 P q i • E (pairOfFin6 q).1.1 (pairOfFin6 q).1.2 := by
    rw [map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
    simp only [Matrix.mulVecLin_apply, hmul, map_sum, map_smul]; rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    change ∑ r : Fin 4, ∑ s : Fin 4, (P r (pairOfFin6 i).1.1 * P s (pairOfFin6 i).1.2) • E r s = _
    rw [Fin.sum_univ_four, Fin.sum_univ_six]; simp_rw [Fin.sum_univ_four]
    simp only [pairOfFin6_zero, pairOfFin6_one, pairOfFin6_two, pairOfFin6_three,
      pairOfFin6_four, pairOfFin6_five, wedge2_apply,
      show ∀ r : Fin 4, E r r = 0 from fun _ ↦ ExteriorAlgebra.ι_sq_zero _,
      smul_zero, zero_add, add_zero]
    rw [hswap 0 1, hswap 0 2, hswap 1 2, hswap 0 3, hswap 1 3, hswap 2 3]
    have hc (r s : Fin 4) : P r (pairOfFin6 i).1.1 * P s (pairOfFin6 i).1.2 =
        P s (pairOfFin6 i).1.2 * P r (pairOfFin6 i).1.1 := mul_comm _ _
    rw [hc 1 0, hc 2 0, hc 2 1, hc 3 0, hc 3 1, hc 3 2]
    simp only [smul_neg, ← sub_eq_add_neg, sub_smul]; abel
  rw [bivectorToExt_def, map_sum]; simp_rw [map_smul]
  change ∑ i : Fin 6, w i • ExteriorAlgebra.map P.mulVecLin
    (E (pairOfFin6 i).1.1 (pairOfFin6 i).1.2) = _
  simp_rw [hpair, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm, bivectorToExt_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [← Finset.sum_smul]; congr 1
  rw [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private theorem ι_mul_bivectorToExt_iff_coords {k : Type*} [Field k]
    (v : Fin 4 → k) (w : Fin 6 → k) : ExteriorAlgebra.ι k v * bivectorToExt w = 0 ↔
      v 1 * w 5 - v 2 * w 4 + v 3 * w 2 = 0 ∧ v 0 * w 5 - v 2 * w 3 + v 3 * w 1 = 0 ∧
      v 0 * w 4 - v 1 * w 3 + v 3 * w 0 = 0 ∧ v 0 * w 2 - v 1 * w 1 + v 2 * w 0 = 0 := by
  let b := Pi.basisFun k (Fin 4); have hw : bivectorToExt w =
      ∑ i : Fin 6, w i • b.ExteriorAlgebra {(pairOfFin6 i).1.1, (pairOfFin6 i).1.2} := by
    rw [bivectorToExt_def]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp [b, Pi.basisFun_apply, TauCeti.ExteriorAlgebra.basis_pair b (pairOfFin6_lt i)]
  have hexp : ExteriorAlgebra.ι k v * bivectorToExt w =
      (v 1 * w 5 - v 2 * w 4 + v 3 * w 2) • b.ExteriorAlgebra {1, 2, 3} +
      (v 0 * w 5 - v 2 * w 3 + v 3 * w 1) • b.ExteriorAlgebra {0, 2, 3} +
      (v 0 * w 4 - v 1 * w 3 + v 3 * w 0) • b.ExteriorAlgebra {0, 1, 3} +
      (v 0 * w 2 - v 1 * w 1 + v 2 * w 0) • b.ExteriorAlgebra {0, 1, 2} := by
    (conv_lhs => rw [show v = ∑ a : Fin 4, v a • b a from by ext m; simp [b, Finset.sum_apply,
      Pi.smul_apply, Pi.single_apply], hw, map_sum])
    simp_rw [map_smul, Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, TauCeti.ExteriorAlgebra.ι_mul_basis,
      TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
    rw [Fin.sum_univ_four]; simp_rw [Fin.sum_univ_six]
    simp only [pairOfFin6_zero, pairOfFin6_one, pairOfFin6_two, pairOfFin6_three,
      pairOfFin6_four, pairOfFin6_five]
    suffices (v 0 * w 2) • b.ExteriorAlgebra {0, 1, 2} +
        (v 0 * w 4) • b.ExteriorAlgebra {0, 1, 3} +
        (v 0 * w 5) • b.ExteriorAlgebra {0, 2, 3} +
        (-((v 1 * w 1) • b.ExteriorAlgebra {1, 0, 2}) +
          -((v 1 * w 3) • b.ExteriorAlgebra {1, 0, 3}) +
          (v 1 * w 5) • b.ExteriorAlgebra {1, 2, 3}) +
        ((v 2 * w 0) • b.ExteriorAlgebra {2, 0, 1} +
          -((v 2 * w 3) • b.ExteriorAlgebra {2, 0, 3}) +
          -((v 2 * w 4) • b.ExteriorAlgebra {2, 1, 3})) +
        ((v 3 * w 0) • b.ExteriorAlgebra {3, 0, 1} +
          (v 3 * w 1) • b.ExteriorAlgebra {3, 0, 2} +
          (v 3 * w 2) • b.ExteriorAlgebra {3, 1, 2}) =
        (v 1 * w 5 - v 2 * w 4 + v 3 * w 2) • b.ExteriorAlgebra {1, 2, 3} +
        (v 0 * w 5 - v 2 * w 3 + v 3 * w 1) • b.ExteriorAlgebra {0, 2, 3} +
        (v 0 * w 4 - v 1 * w 3 + v 3 * w 0) • b.ExteriorAlgebra {0, 1, 3} +
        (v 0 * w 2 - v 1 * w 1 + v 2 * w 0) • b.ExteriorAlgebra {0, 1, 2} by
      rw [← this]; simp +decide [Units.smul_def]
    rw [show insert (1 : Fin 4) {0, 2} = ({0, 1, 2} : Finset (Fin 4)) from by decide,
      show insert (2 : Fin 4) {0, 1} = ({0, 1, 2} : Finset (Fin 4)) from by decide,
      show insert (1 : Fin 4) {0, 3} = ({0, 1, 3} : Finset (Fin 4)) from by decide,
      show insert (3 : Fin 4) {0, 1} = ({0, 1, 3} : Finset (Fin 4)) from by decide,
      show insert (2 : Fin 4) {0, 3} = ({0, 2, 3} : Finset (Fin 4)) from by decide,
      show insert (3 : Fin 4) {0, 2} = ({0, 2, 3} : Finset (Fin 4)) from by decide,
      show insert (2 : Fin 4) {1, 3} = ({1, 2, 3} : Finset (Fin 4)) from by decide,
      show insert (3 : Fin 4) {1, 2} = ({1, 2, 3} : Finset (Fin 4)) from by decide]; module
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1, h2, h3⟩ ↦ by rw [hexp, h0, h1, h2, h3]; simp⟩
  have hc (s : Finset (Fin 4)) :
      b.ExteriorAlgebra.repr (ExteriorAlgebra.ι k v * bivectorToExt w) s = 0 := by
    rw [h, map_zero, Finsupp.zero_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> [have c := hc {1, 2, 3}; have c := hc {0, 2, 3};
      have c := hc {0, 1, 3}; have c := hc {0, 1, 2}] <;>
    · rw [hexp] at c; simp +decide only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply,
        ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at c; exact c
/-- Wedge product `v ∧ w = 0` in `ExteriorAlgebra` iff `altMatrix (bG k *ᵥ w) *ᵥ v = 0`. -/
theorem ι_mul_bivectorToExt_eq_zero_iff {k : Type*} [Field k]
    (v : Fin 4 → k) (w : Fin 6 → k) :
    ExteriorAlgebra.ι k v * bivectorToExt w = 0 ↔ altMatrix (bG k *ᵥ w) *ᵥ v = 0 := by
  rw [ι_mul_bivectorToExt_iff_coords, funext_iff]
  have hr (i : Fin 4) : (altMatrix (bG k *ᵥ w) *ᵥ v) i =
      ![v 1 * w 5 - v 2 * w 4 + v 3 * w 2, -(v 0 * w 5 - v 2 * w 3 + v 3 * w 1),
        v 0 * w 4 - v 1 * w 3 + v 3 * w 0, -(v 0 * w 2 - v 1 * w 1 + v 2 * w 0)] i := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four, bG_mulVec]
    fin_cases i <;> simp [altMatrix_apply] <;> ring
  simp_rw [hr]; exact ⟨fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> simp [h0, h1, h2, h3], fun h ↦
    ⟨by simpa using h 0, neg_eq_zero.mp (by simpa using h 1), by simpa using h 2,
      neg_eq_zero.mp (by simpa using h 3)⟩⟩

/-- Covariance of `subspaceV0` under `∧^2 P`. -/
theorem subspaceV0_map_wedge2 {k : Type*} [Field k] (W : Submodule k (Fin 6 → k))
    (P : GL (Fin 4) k) :
    subspaceV0 (W.map (wedge2 P.1).mulVecLin) = (subspaceV0 W).map P.1.mulVecLin := by
  let F := ExteriorAlgebra.map P.1.mulVecLin
  let G := ExteriorAlgebra.map P⁻¹.1.mulVecLin
  have hGF : G.comp F = AlgHom.id k _ :=
    ExteriorAlgebra.hom_ext (LinearMap.ext fun v ↦ by simp [F, G, Matrix.mulVec_mulVec])
  ext v'; simp only [mem_subspaceV0_iff, Submodule.mem_map, Matrix.mulVecLin_apply,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; constructor
  · intro hv; refine ⟨P⁻¹.1 *ᵥ v', fun w hw ↦ ?_, by simp⟩
    have h1 : F (ExteriorAlgebra.ι k (P⁻¹.1 *ᵥ v') *
        bivectorToExt w) = ExteriorAlgebra.ι k v' * bivectorToExt (wedge2 P.1 *ᵥ w) := by
      simp only [F, map_mul, ExteriorAlgebra.map_apply_ι, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, P.mul_inv, Matrix.one_mulVec, exteriorAlgebra_map_bivectorToExt]
    exact (AlgHom.congr_fun hGF _).symm.trans ((congrArg G (h1.trans (hv w hw))).trans (map_zero G))
  · rintro ⟨v, hv, rfl⟩ w hw; rw [← exteriorAlgebra_map_bivectorToExt, ← Matrix.mulVecLin_apply,
      ← ExteriorAlgebra.map_apply_ι, ← map_mul, hv w hw, map_zero]

/-- Covariance of `orthoG` under `∧^2 P`. -/
theorem orthoG_map_wedge2 {k : Type*} [Field k] (W : Submodule k (Fin 6 → k))
    (P : GL (Fin 4) k) :
    orthoG (W.map (wedge2 P.1).mulVecLin) = (orthoG W).map (wedge2 P.1).mulVecLin := by
  have hpol (z w : Fin 6 → k) : QuadraticMap.polar (kleinG k) (wedge2 P.1 *ᵥ z)
      (wedge2 P.1 *ᵥ w) = P.1.det * QuadraticMap.polar (kleinG k) z w := by
    simpa [QuadraticMap.polar, map_add, QuadraticMap.polar_smul, mul_sub] using congrArg
      (fun Q : QuadraticForm k (Fin 6 → k) ↦ QuadraticMap.polar Q z w) (kleinG_comp_wedge2 P.1)
  ext z'; simp only [mem_orthoG_iff, Submodule.mem_map, Matrix.mulVecLin_apply,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun hz ↦ ⟨wedge2 P⁻¹.1 *ᵥ z', fun w hw ↦ ?_,
      wedge2_mulVec_inv P z'⟩, fun ⟨z, hz, hz'⟩ w hw ↦ by rw [← hz', hpol, hz w hw, mul_zero]⟩
  have h0 := hz w hw; rw [← wedge2_mulVec_inv P z', hpol] at h0
  exact (mul_eq_zero.mp h0).resolve_left (P.det.ne_zero)

/-- Covariance of `subspaceV1` under `∧^2 P`. -/
theorem subspaceV1_map_wedge2 {k : Type*} [Field k] (W : Submodule k (Fin 6 → k))
    (P : GL (Fin 4) k) :
    subspaceV1 (W.map (wedge2 P.1).mulVecLin) = (subspaceV1 W).map P.1.mulVecLin := by
  rw [subspaceV1_def, orthoG_map_wedge2, subspaceV0_map_wedge2, ← subspaceV1_def]

/-- Dimension identity `finrank k W + finrank k (orthoG W) = 6`, using `det bG = -1`. -/
theorem finrank_orthoG_add {k : Type*} [Field k] (W : Submodule k (Fin 6 → k)) :
    Module.finrank k W + Module.finrank k (orthoG W) = 6 := by
  let Φ : (Fin 6 → k) →ₗ[k] Module.Dual k W :=
    { toFun := fun z ↦ (QuadraticMap.polarBilin (kleinG k) z).comp W.subtype
      map_add' := fun _ _ ↦ by ext ⟨w, _⟩; simp
      map_smul' := fun _ _ ↦ by ext ⟨w, _⟩; simp }
  have hker : LinearMap.ker Φ = orthoG W := (by ext z; simp [Φ, LinearMap.ext_iff, Subtype.forall])
  have hsurj : LinearMap.range Φ = ⊤ := by
    rw [eq_top_iff]; intro ψ _; obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
    let φ := ψ.comp (W.projectionOnto U hWU); let z := bG k *ᵥ fun i ↦ φ (Pi.single i 1)
    refine ⟨z, ?_⟩; ext ⟨w, hw⟩; change QuadraticMap.polar (kleinG k) z w = ψ ⟨w, hw⟩
    rw [show QuadraticMap.polar (kleinG k) z w = dotProduct (bG k *ᵥ z) w from by
      rw [polar_kleinG, bG_mulVec, dotProduct, Fin.sum_univ_six]; simp; ring,
      show bG k *ᵥ z = fun i ↦ φ (Pi.single i 1) by simp [z, Matrix.mulVec_mulVec], dotProduct]
    calc ∑ i : Fin 6, φ (Pi.single i 1) * w i
        = φ (∑ i : Fin 6, w i • Pi.single i (1 : k)) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
      _ = ψ ⟨w, hw⟩ := by
          rw [← coord_eq_sum_single]; simp [φ, Submodule.projectionOnto_apply_of_mem_left hWU hw]
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  rwa [hsurj, hker, finrank_top, Subspace.dual_finrank_eq, Module.finrank_fin_fun] at hrk

/-- Double `G`-orthogonal complement involution `orthoG (orthoG W) = W`. -/
@[simp] theorem orthoG_orthoG {k : Type*} [Field k] (W : Submodule k (Fin 6 → k)) :
    orthoG (orthoG W) = W :=
  (Submodule.eq_of_le_of_finrank_eq (fun _ hw _ hz ↦ by rw [QuadraticMap.polar_comm]; exact hz _ hw)
    (by have := finrank_orthoG_add W; have := finrank_orthoG_add (orthoG W); omega)).symm

/-- For a `1`-dimensional subspace `W ⊂ k⁶`, `(∧^2 P)(W) = ⟨e_{12}⟩` iff
`P(V₀(W)) = ⟨e_1, e_2⟩`. -/
theorem lemma_cc_one {k : Type*} [Field k] (W : Submodule k (Fin 6 → k))
    (hW : Module.finrank k W = 1) (P : GL (Fin 4) k) :
    W.map (wedge2 P.1).mulVecLin = Submodule.span k {Pi.single 0 1} ↔
      (subspaceV0 W).map P.1.mulVecLin = Submodule.span k {Pi.single 0 1, Pi.single 1 1} := by
  let W' := W.map (wedge2 P.1).mulVecLin
  have hW' : Module.finrank k W' = 1 := by rw [← hW]; exact finrank_map_wedge2 W P
  rw [← subspaceV0_map_wedge2]; change W' = _ ↔ subspaceV0 W' = _
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show W' ≠ ⊥ from fun h ↦ by rw [h, finrank_bot] at hW'; omega)
  constructor
  · intro h; rw [h, span4_2_eq]; ext v; simp only [mem_subspaceV0_iff,
      Submodule.mem_span_singleton, forall_exists_index, forall_apply_eq_imp_iff, mem_spanFin4_iff]
    refine ⟨fun hv i hi ↦ ?_, fun hv c ↦ ?_⟩
    · have hv1 := (ι_mul_bivectorToExt_iff_coords v (Pi.single 0 1)).mp (by simpa using hv 1)
      simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one,
        sub_zero, zero_add] at hv1
      fin_cases i <;> [simp at hi; simp at hi; exact hv1.2.2.2; exact hv1.2.2.1]
    · rw [ι_mul_bivectorToExt_iff_coords]; simp [hv 2 (by decide), hv 3 (by decide)]
  · intro h; have hpt (a : Fin 4) (ha : Pi.single a (1 : k) ∈ subspaceV0 W') :=
      (ι_mul_bivectorToExt_iff_coords (Pi.single a 1) w₀).mp (ha w₀ hw₀_mem)
    have h0 := hpt 0 (h ▸ Submodule.subset_span (by simp))
    have h1 := hpt 1 (h ▸ Submodule.subset_span (by simp))
    simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, one_mul,
      sub_zero, zero_sub, add_zero] at h0 h1
    have hw0_in : w₀ ∈ Submodule.span k {Pi.single 0 (1 : k)} := Submodule.mem_span_singleton.mpr
      ⟨w₀ 0, by ext i; fin_cases i <;> simp [neg_eq_zero.mp h1.2.2.2, h0.2.2.2,
        neg_eq_zero.mp h1.2.2.1, h0.2.2.1, h0.2.1]⟩
    exact (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hw₀_mem)
      (by rw [finrank_span_singleton hw₀_ne, hW'])).symm.trans (Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hw0_in)
        (by rw [finrank_span_singleton hw₀_ne, finrank_span_singleton (by simp)]))

/-- For a `2`- or `3`-dimensional subspace `W ⊂ k⁶`, `(∧^2 P)(W)` is contained in
`⟨e_{12}, e_{13}, e_{14}⟩` iff `P(V₀(W)) = ⟨e_1⟩`. -/
theorem lemma_cc_two_three {k : Type*} [Field k] (W : Submodule k (Fin 6 → k))
    (hW : Module.finrank k W = 2 ∨ Module.finrank k W = 3) (P : GL (Fin 4) k) :
    W.map (wedge2 P.1).mulVecLin ≤
        Submodule.span k {Pi.single 0 1, Pi.single 1 1, Pi.single 3 1} ↔
      (subspaceV0 W).map P.1.mulVecLin = Submodule.span k {Pi.single 0 1} := by
  let W' := W.map (wedge2 P.1).mulVecLin
  have hW' : Module.finrank k W' = 2 ∨ Module.finrank k W' = 3 := by
    dsimp [W']; rw [finrank_map_wedge2]; exact hW
  rw [← subspaceV0_map_wedge2, show Submodule.span k {Pi.single 0 (1 : k), Pi.single 1 1,
    Pi.single 3 1} = spanFin6 {0, 1, 3} by rw [spanFin6_def]; congr 1; ext; simp]
  change W' ≤ spanFin6 {0, 1, 3} ↔ subspaceV0 W' = Submodule.span k {Pi.single 0 1}; constructor
  · intro hle; refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    · intro v hv; by_contra hv_not
      have hne : v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0 := by
        by_contra! h0; exact hv_not (Submodule.mem_span_singleton.mpr
          ⟨v 0, by ext i; fin_cases i <;> simp [h0.1, h0.2.1, h0.2.2]⟩)
      let u : Fin 6 → k := ![v 1, v 2, 0, v 3, 0, 0]
      have hle_u : W' ≤ Submodule.span k {u} := fun w hw ↦ by
        have hw0 : w 2 = 0 ∧ w 4 = 0 ∧ w 5 = 0 := ⟨(mem_spanFin6_iff _ _).mp (hle hw) 2
          (by decide), (mem_spanFin6_iff _ _).mp (hle hw) 4 (by decide),
          (mem_spanFin6_iff _ _).mp (hle hw) 5 (by decide)⟩
        have hvw := (ι_mul_bivectorToExt_iff_coords v w).mp (hv w hw)
        simp only [hw0.1, hw0.2.1, hw0.2.2, mul_zero, sub_zero, add_zero] at hvw
        have e01 : v 1 * w 1 = v 2 * w 0 := by rw [← sub_eq_zero, ← neg_eq_zero, ← hvw.2.2.2]; ring
        have e03 : v 1 * w 3 = v 3 * w 0 := by rw [← sub_eq_zero, ← neg_eq_zero, ← hvw.2.2.1]; ring
        have e13 : v 2 * w 3 = v 3 * w 1 := by rw [← sub_eq_zero, ← neg_eq_zero, ← hvw.2.1]; ring
        have hsp (c : k) (hc0 : c * v 1 = w 0) (hc1 : c * v 2 = w 1) (hc3 : c * v 3 = w 3) :
            w = c • u := by ext i; fin_cases i <;> simp [u, hw0.1, hw0.2.1, hw0.2.2, hc0, hc1, hc3]
        rw [Submodule.mem_span_singleton]; rcases hne with hv1 | hv2 | hv3
        · exact ⟨w 0 / v 1, (hsp _ (by field_simp) (by field_simp; rw [mul_comm (w 0), e01])
            (by field_simp; rw [mul_comm (w 0), e03])).symm⟩
        · exact ⟨w 1 / v 2, (hsp _ (by field_simp; rw [mul_comm (w 1), e01]) (by field_simp)
            (by field_simp; rw [mul_comm (w 1), e13])).symm⟩
        · exact ⟨w 3 / v 3, (hsp _ (by field_simp; rw [mul_comm (w 3), e03])
            (by field_simp; rw [mul_comm (w 3), e13]) (by field_simp)).symm⟩
      have hdim : Module.finrank k W' ≤ 1 := (Submodule.finrank_mono hle_u).trans <| by
        by_cases hu : u = 0
        · rw [hu, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
        · simp [finrank_span_singleton hu]
      omega
    · intro w hw; rw [ι_mul_bivectorToExt_iff_coords]
      simp [(mem_spanFin6_iff _ _).mp (hle hw) 2 (by decide), (mem_spanFin6_iff _ _).mp (hle hw) 4
        (by decide), (mem_spanFin6_iff _ _).mp (hle hw) 5 (by decide)]
  · intro h w hw; rw [mem_spanFin6_iff]
    have h0 := (ι_mul_bivectorToExt_iff_coords (Pi.single 0 1) w).mp
      ((h ▸ Submodule.mem_span_singleton_self _ : Pi.single 0 (1 : k) ∈ subspaceV0 W') w hw)
    simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, one_mul,
      sub_zero, add_zero] at h0
    intro i hi; fin_cases i <;> [simp at hi; simp at hi; exact h0.2.2.2;
      simp at hi; exact h0.2.2.1; exact h0.2.1]

/-- The `G`-orthogonal complement of `spanFin6 {0, 1, 2, 3, 4}` is `⟨e₀⟩`. -/
theorem orthoG_span04 {k : Type*} [Field k] :
    orthoG (spanFin6 {0, 1, 2, 3, 4}) = Submodule.span k {Pi.single 0 (1 : k)} := by
  ext z; rw [mem_orthoG_iff, Submodule.mem_span_singleton]; constructor
  · intro hz; have hp (i : Fin 6) (hi : i ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6))) :=
      hz (Pi.single i 1) ((mem_spanFin6_iff _ _).mpr fun j hj ↦
        Pi.single_eq_of_ne (by rintro rfl; exact hj hi) 1)
    have h0 := hp 0 (by decide); have h1 := hp 1 (by decide); have h2 := hp 2 (by decide)
    have h3 := hp 3 (by decide); have h4 := hp 4 (by decide)
    simp only [polar_kleinG, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, zero_add, add_zero, sub_zero, zero_sub] at h0 h1 h2 h3 h4
    exact ⟨z 0, by ext i; fin_cases i <;> simp [neg_eq_zero.mp h1, h2, h3, neg_eq_zero.mp h4, h0]⟩
  · rintro ⟨c, rfl⟩ w hw; rw [polar_kleinG, (mem_spanFin6_iff _ _).mp hw 5 (by decide)]; simp

/-- For a `5`-dimensional subspace `W ⊂ k⁶`, `(∧^2 P)(W) = ⟨e_{12}, e_{13}, e_{23}, e_{14}, e_{24}⟩`
iff `P(V₁(W)) = ⟨e_1, e_2⟩`. -/
theorem lemma_cc_five {k : Type*} [Field k] (W : Submodule k (Fin 6 → k))
    (hW : Module.finrank k W = 5) (P : GL (Fin 4) k) :
    W.map (wedge2 P.1).mulVecLin =
        Submodule.span k {Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 3 1,
          Pi.single 4 1} ↔
      (subspaceV1 W).map P.1.mulVecLin = Submodule.span k {Pi.single 0 1, Pi.single 1 1} := by
  have hdim : Module.finrank k (orthoG W) = 1 := by have := finrank_orthoG_add W; omega
  rw [span04_eq, subspaceV1_def, ← lemma_cc_one (orthoG W) hdim P, ← orthoG_map_wedge2,
    ← orthoG_span04]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by have h' := congrArg orthoG h; rwa [orthoG_orthoG,
    orthoG_orthoG] at h'⟩

end ExteriorPairingAndLemmaCC
end Papers.arxiv_2309_06220
