module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George A. Elliott, Qingzhai Fan, Xiaochun
   Fang, "Non unital generalized tracially approximated C*-algebras", arXiv:2310.12548,
   https://arxiv.org/abs/2310.12548. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Stinespring
public import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.ArvesonExtension
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearDimension
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear
public import Papers.arxiv_2310_12548.CuntzCalculus
public import Papers.arxiv_2310_12548.Defs
public import Papers.arxiv_2310_12548.SimpleCuntzStructure

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Approximate C.P.C. Retractions onto Nuclear Subalgebras (Lin Theorem 2.3.13)

Formalizes **Lin `[L2]` Theorem 2.3.13** used in Section 3 of George A. Elliott, Qingzhai Fan, and
Xiaochun Fang, *Non unital generalized tracially approximated $C^*$-algebras* (`arXiv:2310.12548`):

- `exists_ccp_approx_retract_of_isNuclearCStarAlgebra` (Lin `[L2]` Theorem 2.3.13): any closed
  nuclear $C^*$-subalgebra $B \subseteq A$ admits contractive completely positive maps
  $\psi : A \to B$ arbitrarily close to the identity on any given finite subset of $B$.

## Main declarations

- `Papers.arxiv_2310_12548.exists_ccp_approx_retract_of_isNuclearCStarAlgebra`

## Source correspondence

- `main.tex` (`arXiv:2310.12548`):
  - Theorem 2.3.13 of `[L2]`: `exists_ccp_approx_retract_of_isNuclearCStarAlgebra`

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix NNReal TensorProduct

namespace Papers.arxiv_2310_12548

universe u

/-! ### Identification of $\mathrm{M}_k(\mathbb{C})$ with Operators on $\mathbb{C}^k$ -/

section MatrixCLMEquiv

private def cstarMatrixEquivMatrix (k : ℕ) :
    CStarMatrix (Fin k) (Fin k) ℂ ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ where
  toFun := CStarMatrix.ofMatrix.symm
  invFun := CStarMatrix.ofMatrix
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' := CStarMatrix.ofMatrix_symm_mul
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' := CStarMatrix.ofMatrix_symm_star

private def cstarMatrixStarAlgEquivEuclideanCLM (k : ℕ) :
    CStarMatrix (Fin k) (Fin k) ℂ ≃⋆ₐ[ℂ]
      (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)) :=
  (cstarMatrixEquivMatrix k).trans Matrix.toEuclideanCLM

end MatrixCLMEquiv

/-! ### Unital Stinespring Extension of Contractive CP Maps on Non-Unital $C^*$-Algebras -/

section UnitizeContractiveCP

private lemma exists_fin_tmul_nonunital {B H : Type*} [AddCommGroup B] [Module ℂ B]
    [AddCommGroup H] [Module ℂ H] (z : B ⊗[ℂ] H) :
    ∃ (n : ℕ) (b : Fin n → B) (ξ : Fin n → H), z = ∑ i : Fin n, b i ⊗ₜ[ℂ] ξ i := by
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
  exact ⟨S.card, fun i ↦ (S.equivFin.symm i).1.1, fun i ↦ (S.equivFin.symm i).1.2,
    (Finset.sum_coe_sort S _).symm.trans (Equiv.sum_comp S.equivFin.symm _).symm⟩

private lemma re_sum_inner_nonneg_of_cstarMatrix_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
    {M : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H)} (hM : 0 ≤ M) (ξ : Fin n → H) :
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, M i j (ξ j)⟫_ℂ).re := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  have hterm (i j : Fin n) :
      ⟪ξ i, (star R * R) i j (ξ j)⟫_ℂ = ∑ r : Fin n, ⟪R r i (ξ i), R r j (ξ j)⟫_ℂ := by
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, sum_apply, inner_sum,
      mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hsum : (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, (star R * R) i j (ξ j)⟫_ℂ) =
      ∑ r : Fin n, ⟪∑ j : Fin n, R r j (ξ j), ∑ j : Fin n, R r j (ξ j)⟫_ℂ := by
    simp_rw [hterm]
    refine ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans
      (Finset.sum_congr rfl fun _ _ ↦ ?_)
    simp_rw [sum_inner, inner_sum]
  rw [hsum, Complex.re_sum]
  exact Finset.sum_nonneg fun _ _ ↦ inner_self_nonneg (𝕜 := ℂ)

private lemma gram_cstarMatrix_nonunital_nonneg {B : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {n : ℕ} (b : Fin n → B) :
    0 ≤ CStarMatrix.ofMatrix (Matrix.of fun i j : Fin n ↦ star (b i) * b j) := by
  let X : CStarMatrix (Fin n) (Fin n) B :=
    CStarMatrix.ofMatrix (Matrix.of fun i j : Fin n ↦ if i.1 = 0 then b j else 0)
  have hXX : star X * X =
      CStarMatrix.ofMatrix (Matrix.of fun i j : Fin n ↦ star (b i) * b j) := by
    ext i j
    simp only [X, CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply,
      Matrix.of_apply]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Fin.elim0 i
    · rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp
      · intro r _ hr
        have hr0 : r.1 ≠ 0 := fun h0 ↦ hr (Fin.ext h0)
        simp [hr0]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  rw [← hXX]
  exact star_mul_self_nonneg X

private def nonUnitalStinespringForm {B H : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Φ : B →CP (H →L[ℂ] H)) :
    (B ⊗[ℂ] H) →ₗ⋆[ℂ] (B ⊗[ℂ] H) →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    { toFun a :=
        { toFun ξ := TensorProduct.lift
            { toFun b := { toFun η := ⟪ξ, Φ (star a * b) η⟫_ℂ, map_add' _ _ := by simp,
                           map_smul' c η := by
                             change ⟪ξ, Φ (star a * b) (c • η)⟫_ℂ = c * ⟪ξ, Φ (star a * b) η⟫_ℂ
                             rw [map_smul, inner_smul_right] }
              map_add' _ _ := by ext; simp [mul_add]
              map_smul' c b := by
                ext η
                change ⟪ξ, Φ (star a * (c • b)) η⟫_ℂ = c * ⟪ξ, Φ (star a * b) η⟫_ℂ
                rw [mul_smul_comm, map_smul, smul_apply, inner_smul_right] }
          map_add' _ _ := TensorProduct.ext' fun _ _ ↦ by simp
          map_smul' c ξ := TensorProduct.ext' fun b η ↦ by
            change ⟪c • ξ, Φ (star a * b) η⟫_ℂ = starRingEnd ℂ c * ⟪ξ, Φ (star a * b) η⟫_ℂ
            rw [inner_smul_left] }
      map_add' _ _ := LinearMap.ext fun _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [star_add, add_mul]
      map_smul' c a := LinearMap.ext fun ξ ↦ TensorProduct.ext' fun b η ↦ by
        change ⟪ξ, Φ (star (c • a) * b) η⟫_ℂ = starRingEnd ℂ c * ⟪ξ, Φ (star a * b) η⟫_ℂ
        rw [star_smul, smul_mul_assoc, map_smul, smul_apply, inner_smul_right, RCLike.star_def] }

@[simp] private lemma nonUnitalStinespringForm_tmul {B H : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Φ : B →CP (H →L[ℂ] H)) (a b : B) (ξ η : H) :
    nonUnitalStinespringForm Φ (a ⊗ₜ[ℂ] ξ) (b ⊗ₜ[ℂ] η) = ⟪ξ, Φ (star a * b) η⟫_ℂ := rfl

private lemma nonUnitalStinespringForm_sum_sum {B H : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Φ : B →CP (H →L[ℂ] H)) {m n : ℕ}
    (a : Fin m → B) (ξ : Fin m → H) (b : Fin n → B) (η : Fin n → H) :
    nonUnitalStinespringForm Φ (∑ i : Fin m, a i ⊗ₜ[ℂ] ξ i) (∑ j : Fin n, b j ⊗ₜ[ℂ] η j) =
      ∑ i : Fin m, ∑ j : Fin n, ⟪ξ i, Φ (star (a i) * b j) (η j)⟫_ℂ := by
  simp only [map_sum, LinearMap.sum_apply, nonUnitalStinespringForm_tmul]
  exact Finset.sum_comm

private lemma map_star_cp_nonunital {B H : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Φ : B →CP (H →L[ℂ] H)) (a : B) :
    Φ (star a) = star (Φ a) :=
  Φ.toLinearMap.map_star_of_cstarMatrix_fin_two (Φ.map_cstarMatrix_nonneg' 2) a

private def NonUnitalPreStinespring {B H : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (_Φ : B →CP (H →L[ℂ] H)) :=
  B ⊗[ℂ] H

private instance instAddCommGroupNonUnitalPreStinespring {B H : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Φ : B →CP (H →L[ℂ] H)) :
    AddCommGroup (NonUnitalPreStinespring Φ) :=
  inferInstanceAs (AddCommGroup (B ⊗[ℂ] H))

private instance instModuleNonUnitalPreStinespring {B H : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Φ : B →CP (H →L[ℂ] H)) :
    Module ℂ (NonUnitalPreStinespring Φ) :=
  inferInstanceAs (Module ℂ (B ⊗[ℂ] H))

private def toNonUnitalPreStinespring {B H : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Φ : B →CP (H →L[ℂ] H)) :
    (B ⊗[ℂ] H) ≃ₗ[ℂ] NonUnitalPreStinespring Φ :=
  LinearEquiv.refl ℂ (B ⊗[ℂ] H)

@[instance_reducible]
private def nonUnitalPreStinespringCore {B H : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Φ : B →CP (H →L[ℂ] H)) :
    PreInnerProductSpace.Core ℂ (NonUnitalPreStinespring Φ) where
  inner z w :=
    nonUnitalStinespringForm Φ ((toNonUnitalPreStinespring Φ).symm z)
      ((toNonUnitalPreStinespring Φ).symm w)
  conj_inner_symm z w := by
    induction (toNonUnitalPreStinespring Φ).symm w using TensorProduct.inductionOn with
    | tmul a ξ =>
      induction (toNonUnitalPreStinespring Φ).symm z using TensorProduct.inductionOn with
      | tmul b η =>
        simp only [nonUnitalStinespringForm_tmul, inner_conj_symm]
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star_cp_nonunital, star_mul, star_star]
      | add _ _ hz₁ hz₂ => simp [hz₁, hz₂]
    | add _ _ hw₁ hw₂ => simp [hw₁, hw₂]
  re_inner_nonneg z := by
    obtain ⟨n, a, ξ, hz⟩ := exists_fin_tmul_nonunital ((toNonUnitalPreStinespring Φ).symm z)
    rw [hz, nonUnitalStinespringForm_sum_sum]
    simpa only [CStarMatrix.map_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
      RCLike.re_to_complex] using re_sum_inner_nonneg_of_cstarMatrix_nonneg
        (Φ.map_cstarMatrix_nonneg _ (gram_cstarMatrix_nonunital_nonneg a)) ξ
  add_left _ _ _ := by simp
  smul_left _ _ _ := by simp

private instance instSeminormedAddCommGroupNonUnitalPreStinespring {B H : Type*}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Φ : B →CP (H →L[ℂ] H)) :
    SeminormedAddCommGroup (NonUnitalPreStinespring Φ) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := nonUnitalPreStinespringCore Φ)

private instance instInnerProductSpaceNonUnitalPreStinespring {B H : Type*}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Φ : B →CP (H →L[ℂ] H)) :
    InnerProductSpace ℂ (NonUnitalPreStinespring Φ) :=
  InnerProductSpace.ofCore (nonUnitalPreStinespringCore Φ)

private abbrev NonUnitalStinespringSpace {B H : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Φ : B →CP (H →L[ℂ] H)) :=
  UniformSpace.Completion (NonUnitalPreStinespring Φ)

private def toNonUnitalStinespringSpace {B H : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Φ : B →CP (H →L[ℂ] H)) :
    (B ⊗[ℂ] H) →ₗ[ℂ] NonUnitalStinespringSpace Φ :=
  (UniformSpace.Completion.toComplL :
    NonUnitalPreStinespring Φ →L[ℂ] NonUnitalStinespringSpace Φ).toLinearMap.comp
      (toNonUnitalPreStinespring Φ).toLinearMap

private lemma toNonUnitalStinespringSpace_def {B H : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Φ : B →CP (H →L[ℂ] H)) (z : B ⊗[ℂ] H) :
    toNonUnitalStinespringSpace Φ z =
      ((toNonUnitalPreStinespring Φ z : NonUnitalPreStinespring Φ) :
        NonUnitalStinespringSpace Φ) := rfl

private lemma norm_sum_map_apply_sq_le {B H : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Φ : B →CP (H →L[ℂ] H)} (hΦ : Φ.IsContractive) {m : ℕ}
    (b : Fin m → B) (η : Fin m → H) :
    ‖∑ j : Fin m, Φ (b j) (η j)‖ ^ 2 ≤
      (∑ i : Fin m, ∑ j : Fin m, ⟪η i, Φ (star (b i) * b j) (η j)⟫_ℂ).re := by
  let _ : PartialOrder (Unitization ℂ B) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ B) := CStarAlgebra.spectralOrderedRing _
  let ζ : H := ∑ j : Fin m, Φ (b j) (η j)
  let S : ℝ := (∑ i : Fin m, ∑ j : Fin m, ⟪η i, Φ (star (b i) * b j) (η j)⟫_ℂ).re
  change ‖ζ‖ ^ 2 ≤ S
  refine le_of_forall_pos_lt_add fun r hr ↦ ?_
  let C : ℝ := 2 * (‖ζ‖ + 1) * (∑ j : Fin m, ‖η j‖ + 1)
  have hC : 0 < C := by positivity
  let δ : ℝ := min 1 ((r / C) ^ 2)
  have hδ : 0 < δ := by positivity
  let h : B := ∑ i : Fin m, b i * star (b i)
  have hh_nn : 0 ≤ h := Finset.sum_nonneg fun i _ ↦ mul_star_self_nonneg (b i)
  let e : B := cfcₙ (CStarAlgebra.ratSatFun δ) h
  have he_nn : 0 ≤ e := cfcₙ_nonneg fun t _ ↦ CStarAlgebra.ratSatFun_nonneg hδ t
  have he_norm : ‖e‖ ≤ 1 := norm_cfcₙ_le fun t _ ↦ by
    rw [Real.norm_of_nonneg (CStarAlgebra.ratSatFun_nonneg hδ t)]
    exact CStarAlgebra.ratSatFun_le_one hδ t
  have heb_bound (j : Fin m) : ‖e * b j - b j‖ ≤ Real.sqrt δ := by
    have hle_h : b j * star (b j) ≤ h :=
      Finset.single_le_sum (fun i _ ↦ mul_star_self_nonneg (b i)) (Finset.mem_univ j)
    let u : Unitization ℂ B := (e : Unitization ℂ B) - 1
    have hu_sa : IsSelfAdjoint u := (he_nn.isSelfAdjoint.inr ℂ).sub (IsSelfAdjoint.one _)
    have hconj_le :
        u * ((b j * star (b j) : B) : Unitization ℂ B) * u ≤ u * (h : Unitization ℂ B) * u :=
      hu_sa.conjugate_le_conjugate (Unitization.inr_mono hle_h)
    have hlhs_eq :
        (((e * b j - b j) * star (e * b j - b j) : B) : Unitization ℂ B) =
          u * ((b j * star (b j) : B) : Unitization ℂ B) * u := by
      dsimp [u]
      rw [Unitization.inr_mul, Unitization.inr_star, Unitization.inr_sub, Unitization.inr_mul,
        Unitization.inr_mul, Unitization.inr_star, star_sub, star_mul,
        (he_nn.isSelfAdjoint.inr ℂ).star_eq]
      noncomm_ring
    have hrhs_eq :
        u * (h : Unitization ℂ B) * u =
          ((cfcₙ (fun t : ℝ ↦ (CStarAlgebra.ratSatFun δ t - 1) ^ 2 * t) h : B) :
            Unitization ℂ B) := by
      have he_inr : (e : Unitization ℂ B) = cfc (CStarAlgebra.ratSatFun δ) (h : Unitization ℂ B) :=
        Unitization.real_cfcₙ_eq_cfc_inr h (CStarAlgebra.ratSatFun δ)
          (CStarAlgebra.ratSatFun_zero δ)
      have hid_inr : (h : Unitization ℂ B) = cfc (fun t : ℝ ↦ t) (h : Unitization ℂ B) :=
        (cfc_id' ℝ (h : Unitization ℂ B) (hh_nn.isSelfAdjoint.inr ℂ)).symm
      have h1_inr : (1 : Unitization ℂ B) = cfc (fun _ : ℝ ↦ (1 : ℝ)) (h : Unitization ℂ B) :=
        (cfc_const (1 : ℝ) (h : Unitization ℂ B) (hh_nn.isSelfAdjoint.inr ℂ)).symm
      have hc1 : Continuous (fun t : ℝ ↦ CStarAlgebra.ratSatFun δ t - 1) :=
        (CStarAlgebra.continuous_ratSatFun hδ).sub continuous_const
      rw [Unitization.real_cfcₙ_eq_cfc_inr h _ (by simp [CStarAlgebra.ratSatFun_zero δ])]
      dsimp [u]
      rw [he_inr, h1_inr, ← cfc_sub (CStarAlgebra.ratSatFun δ) (fun _ : ℝ ↦ (1 : ℝ))
        (h : Unitization ℂ B) (CStarAlgebra.continuous_ratSatFun hδ).continuousOn
        continuousOn_const]
      conv_lhs => enter [1, 2]; rw [hid_inr]
      rw [← cfc_mul (fun t : ℝ ↦ CStarAlgebra.ratSatFun δ t - 1) (fun t : ℝ ↦ t)
        (h : Unitization ℂ B) hc1.continuousOn continuousOn_id,
        ← cfc_mul (fun t : ℝ ↦ (CStarAlgebra.ratSatFun δ t - 1) * t)
          (fun t : ℝ ↦ CStarAlgebra.ratSatFun δ t - 1) (h : Unitization ℂ B)
          (hc1.mul continuous_id).continuousOn hc1.continuousOn]
      refine cfc_congr fun t _ ↦ by ring
    have hnorm_sq : ‖e * b j - b j‖ ^ 2 ≤ δ := by
      rw [sq, ← CStarRing.norm_self_mul_star, ← Unitization.norm_inr (𝕜 := ℂ), hlhs_eq]
      have hnonneg_lhs : 0 ≤ u * ((b j * star (b j) : B) : Unitization ℂ B) * u := by
        rw [← hlhs_eq]
        exact Unitization.inr_nonneg_iff.mpr (mul_star_self_nonneg _)
      refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg hconj_le hnonneg_lhs).trans ?_
      rw [hrhs_eq, Unitization.norm_inr]
      refine norm_cfcₙ_le fun t ht ↦ ?_
      have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg h hh_nn t ht
      have hden : 0 < t + δ := add_pos_of_nonneg_of_pos ht0 hδ
      have hval : (CStarAlgebra.ratSatFun δ t - 1) ^ 2 * t = δ ^ 2 * t / (t + δ) ^ 2 := by
        rw [CStarAlgebra.ratSatFun_apply, max_eq_left ht0]; field_simp; ring
      rw [hval, Real.norm_of_nonneg (by positivity), div_le_iff₀ (sq_pos_of_pos hden)]
      nlinarith [sq_nonneg t, sq_nonneg δ, mul_nonneg hδ.le ht0]
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg δ)).mp
      (hnorm_sq.trans_eq (Real.sq_sqrt hδ.le).symm)
  let row : Fin (m + 1) → B := Fin.cases e b
  let w : Fin (m + 1) → H := Fin.cases (-ζ) η
  have hpos := re_sum_inner_nonneg_of_cstarMatrix_nonneg
    (Φ.map_cstarMatrix_nonneg _ (gram_cstarMatrix_nonunital_nonneg row)) w
  have hsplit : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        ⟪w i, ((CStarMatrix.ofMatrix (Matrix.of fun i j ↦ star (row i) * row j)).map Φ) i j
          (w j)⟫_ℂ) =
      ⟪-ζ, Φ (star e * e) (-ζ)⟫_ℂ +
        (∑ j : Fin m, ⟪-ζ, Φ (star e * b j) (η j)⟫_ℂ) +
        (∑ i : Fin m, ⟪η i, Φ (star (b i) * e) (-ζ)⟫_ℂ) +
        ∑ i : Fin m, ∑ j : Fin m, ⟪η i, Φ (star (b i) * b j) (η j)⟫_ℂ := by
    simp only [CStarMatrix.map_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
      Fin.sum_univ_succ, w, row, Fin.cases_zero, Fin.cases_succ, Finset.sum_add_distrib]
    ring
  rw [hsplit] at hpos
  let ζ' : H := ∑ j : Fin m, Φ (e * b j) (η j)
  have hterm1 : (⟪-ζ, Φ (star e * e) (-ζ)⟫_ℂ).re ≤ ‖ζ‖ ^ 2 := by
    rw [inner_neg_left, map_neg, inner_neg_right, neg_neg]
    calc (⟪ζ, Φ (star e * e) ζ⟫_ℂ).re
        ≤ ‖⟪ζ, Φ (star e * e) ζ⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖ζ‖ * ‖Φ (star e * e) ζ‖ := norm_inner_le_norm _ _
      _ ≤ ‖ζ‖ * (‖Φ (star e * e)‖ * ‖ζ‖) :=
          mul_le_mul_of_nonneg_left ((Φ (star e * e)).le_opNorm ζ) (norm_nonneg ζ)
      _ ≤ ‖ζ‖ * (‖star e * e‖ * ‖ζ‖) := by
          gcongr; exact hΦ (star e * e)
      _ ≤ ‖ζ‖ * ((‖star e‖ * ‖e‖) * ‖ζ‖) := by
          gcongr; exact norm_mul_le (star e) e
      _ ≤ ‖ζ‖ * ((1 * 1) * ‖ζ‖) := by
          rw [norm_star]; gcongr
      _ = ‖ζ‖ ^ 2 := by ring
  have hcross : (∑ j : Fin m, ⟪-ζ, Φ (star e * b j) (η j)⟫_ℂ) +
      (∑ i : Fin m, ⟪η i, Φ (star (b i) * e) (-ζ)⟫_ℂ) =
      -((⟪ζ, ζ'⟫_ℂ + starRingEnd ℂ ⟪ζ, ζ'⟫_ℂ)) := by
    have he_sa : star e = e := he_nn.isSelfAdjoint.star_eq
    have hsum1 : (∑ j : Fin m, ⟪-ζ, Φ (star e * b j) (η j)⟫_ℂ) = -⟪ζ, ζ'⟫_ℂ := by
      simp only [inner_neg_left, Finset.sum_neg_distrib, he_sa, ζ', inner_sum]
    have hsum2 : (∑ i : Fin m, ⟪η i, Φ (star (b i) * e) (-ζ)⟫_ℂ) = -starRingEnd ℂ ⟪ζ, ζ'⟫_ℂ := by
      have hcongr : (∑ i : Fin m, ⟪η i, Φ (star (b i) * e) (-ζ)⟫_ℂ) =
          ∑ i : Fin m, -starRingEnd ℂ ⟪ζ, Φ (e * b i) (η i)⟫_ℂ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_neg, inner_neg_right, inner_conj_symm,
          ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star_cp_nonunital, star_mul, he_sa]
      rw [hcongr, Finset.sum_neg_distrib, ← map_sum, inner_sum]
    rw [hsum1, hsum2]; ring
  have hcross_re : ((∑ j : Fin m, ⟪-ζ, Φ (star e * b j) (η j)⟫_ℂ) +
      (∑ i : Fin m, ⟪η i, Φ (star (b i) * e) (-ζ)⟫_ℂ)).re = -2 * (⟪ζ, ζ'⟫_ℂ).re := by
    rw [hcross, Complex.neg_re, Complex.add_re, Complex.conj_re]; ring
  have hζ'_diff : ‖ζ' - ζ‖ ≤ Real.sqrt δ * ∑ j : Fin m, ‖η j‖ := by
    have hsub_eq : ζ' - ζ = ∑ j : Fin m, Φ (e * b j - b j) (η j) := by
      dsimp [ζ', ζ]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_sub, sub_apply]
    rw [hsub_eq]
    calc ‖∑ j : Fin m, Φ (e * b j - b j) (η j)‖
        ≤ ∑ j : Fin m, ‖Φ (e * b j - b j) (η j)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin m, ‖Φ (e * b j - b j)‖ * ‖η j‖ :=
          Finset.sum_le_sum fun j _ ↦ (Φ (e * b j - b j)).le_opNorm (η j)
      _ ≤ ∑ j : Fin m, Real.sqrt δ * ‖η j‖ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right ((hΦ _).trans (heb_bound j)) (norm_nonneg (η j))
      _ = Real.sqrt δ * ∑ j : Fin m, ‖η j‖ := (Finset.mul_sum _ _ _).symm
  have hinner_ge : ‖ζ‖ ^ 2 - ‖ζ‖ * (Real.sqrt δ * ∑ j : Fin m, ‖η j‖) ≤ (⟪ζ, ζ'⟫_ℂ).re := by
    have hid : ⟪ζ, ζ'⟫_ℂ = ⟪ζ, ζ⟫_ℂ + ⟪ζ, ζ' - ζ⟫_ℂ := by
      rw [← inner_add_right, add_sub_cancel]
    have hre1 : (⟪ζ, ζ⟫_ℂ).re = ‖ζ‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) (x := ζ)).symm
    have hre2 : -(‖ζ‖ * (Real.sqrt δ * ∑ j : Fin m, ‖η j‖)) ≤ (⟪ζ, ζ' - ζ⟫_ℂ).re := by
      have habs : |(⟪ζ, ζ' - ζ⟫_ℂ).re| ≤ ‖ζ‖ * (Real.sqrt δ * ∑ j : Fin m, ‖η j‖) :=
        (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ζ (ζ' - ζ)).trans
          (mul_le_mul_of_nonneg_left hζ'_diff (norm_nonneg ζ)))
      linarith [(abs_le.mp habs).1]
    rw [hid, Complex.add_re, hre1]
    linarith
  have hsqrt_le : Real.sqrt δ ≤ r / C := by
    have hle : δ ≤ (r / C) ^ 2 := min_le_right _ _
    exact (sq_le_sq₀ (Real.sqrt_nonneg δ) (by positivity)).mp
      ((Real.sq_sqrt hδ.le).le.trans hle)
  have herr_lt : 2 * ‖ζ‖ * (Real.sqrt δ * ∑ j : Fin m, ‖η j‖) < r := by
    have hsum_nn : 0 ≤ ∑ j : Fin m, ‖η j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    calc 2 * ‖ζ‖ * (Real.sqrt δ * ∑ j : Fin m, ‖η j‖)
        ≤ 2 * ‖ζ‖ * ((r / C) * ∑ j : Fin m, ‖η j‖) := by gcongr
      _ < 2 * (‖ζ‖ + 1) * ((r / C) * (∑ j : Fin m, ‖η j‖ + 1)) := by
          have h1 : 2 * ‖ζ‖ < 2 * (‖ζ‖ + 1) := by linarith
          have h2 : (r / C) * ∑ j : Fin m, ‖η j‖ < (r / C) * (∑ j : Fin m, ‖η j‖ + 1) := by
            have hrC : 0 < r / C := div_pos hr hC
            nlinarith
          nlinarith [norm_nonneg ζ]
      _ = C * (r / C) := by dsimp [C]; ring
      _ = r := mul_div_cancel₀ r hC.ne'
  have hpos_re : 0 ≤ (⟪-ζ, Φ (star e * e) (-ζ)⟫_ℂ).re +
      ((∑ j : Fin m, ⟪-ζ, Φ (star e * b j) (η j)⟫_ℂ) +
        (∑ i : Fin m, ⟪η i, Φ (star (b i) * e) (-ζ)⟫_ℂ)).re + S := by
    simp only [Complex.add_re] at hpos ⊢
    change 0 ≤ (⟪-ζ, Φ (star e * e) (-ζ)⟫_ℂ).re + (∑ j : Fin m, ⟪-ζ, Φ (star e * b j) (η j)⟫_ℂ).re +
      (∑ i : Fin m, ⟪η i, Φ (star (b i) * e) (-ζ)⟫_ℂ).re + S at hpos
    linarith
  rw [hcross_re] at hpos_re
  linarith

private def preNonUnitalStinespringFunctional {B H : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Φ : B →CP (H →L[ℂ] H)} (hΦ : Φ.IsContractive) (ξ : H) :
    NonUnitalPreStinespring Φ →L[ℂ] ℂ :=
  let L : (B ⊗[ℂ] H) →ₗ[ℂ] ℂ := TensorProduct.lift
    { toFun b := { toFun η := ⟪ξ, Φ b η⟫_ℂ, map_add' _ _ := by simp,
                   map_smul' c η := by
                     change ⟪ξ, Φ b (c • η)⟫_ℂ = c * ⟪ξ, Φ b η⟫_ℂ
                     rw [map_smul, inner_smul_right] }
      map_add' _ _ := by ext; simp
      map_smul' c b := by
        ext η
        change ⟪ξ, Φ (c • b) η⟫_ℂ = c * ⟪ξ, Φ b η⟫_ℂ
        rw [map_smul, smul_apply, inner_smul_right] }
  (L.comp (toNonUnitalPreStinespring Φ).symm.toLinearMap).mkContinuous ‖ξ‖ fun z ↦ by
      obtain ⟨m, b, η, hz⟩ := exists_fin_tmul_nonunital ((toNonUnitalPreStinespring Φ).symm z)
      have hval : (L.comp (toNonUnitalPreStinespring Φ).symm.toLinearMap) z =
          ⟪ξ, ∑ j : Fin m, Φ (b j) (η j)⟫_ℂ := by
        simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, hz, map_sum,
          TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, inner_sum]
      rw [hval]
      refine (norm_inner_le_norm ξ _).trans ?_
      gcongr
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg z), norm_sq_eq_re_inner (𝕜 := ℂ) (x := z)]
      have hzz : ⟪z, z⟫_ℂ = ∑ i : Fin m, ∑ j : Fin m, ⟪η i, Φ (star (b i) * b j) (η j)⟫_ℂ := by
        change nonUnitalStinespringForm Φ ((toNonUnitalPreStinespring Φ).symm z)
          ((toNonUnitalPreStinespring Φ).symm z) = _
        rw [hz, nonUnitalStinespringForm_sum_sum]
      rw [hzz]
      exact norm_sum_map_apply_sq_le hΦ b η

private def nonUnitalStinespringFunctional {B H : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Φ : B →CP (H →L[ℂ] H)} (hΦ : Φ.IsContractive) (ξ : H) :
    NonUnitalStinespringSpace Φ →L[ℂ] ℂ :=
  (preNonUnitalStinespringFunctional hΦ ξ).extend
    (UniformSpace.Completion.toComplL :
      NonUnitalPreStinespring Φ →L[ℂ] NonUnitalStinespringSpace Φ)

private lemma nonUnitalStinespringFunctional_coe {B H : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Φ : B →CP (H →L[ℂ] H)} (hΦ : Φ.IsContractive) (ξ : H)
    (v : NonUnitalPreStinespring Φ) :
    nonUnitalStinespringFunctional hΦ ξ (v : NonUnitalStinespringSpace Φ) =
      preNonUnitalStinespringFunctional hΦ ξ v := by
  dsimp [nonUnitalStinespringFunctional]
  exact ContinuousLinearMap.extend_eq (preNonUnitalStinespringFunctional hΦ ξ)
    UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe (NonUnitalPreStinespring Φ)) v

private lemma nonUnitalStinespringFunctional_tmul {B H : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Φ : B →CP (H →L[ℂ] H)} (hΦ : Φ.IsContractive) (ξ : H) (b : B) (η : H) :
    nonUnitalStinespringFunctional hΦ ξ (toNonUnitalStinespringSpace Φ (b ⊗ₜ[ℂ] η)) =
      ⟪ξ, Φ b η⟫_ℂ := by
  rw [toNonUnitalStinespringSpace_def, nonUnitalStinespringFunctional_coe]
  rfl

private def nonUnitalStinespringOp {B H : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Φ : B →CP (H →L[ℂ] H)} (hΦ : Φ.IsContractive) :
    H →L[ℂ] NonUnitalStinespringSpace Φ :=
  LinearMap.mkContinuous
    { toFun ξ := (InnerProductSpace.toDual ℂ (NonUnitalStinespringSpace Φ)).symm
        (nonUnitalStinespringFunctional hΦ ξ)
      map_add' ξ₁ ξ₂ := (InnerProductSpace.toDual ℂ (NonUnitalStinespringSpace Φ)).injective (by
        ext w
        refine UniformSpace.Completion.induction_on w (isClosed_eq (by fun_prop) (by fun_prop))
          fun v ↦ ?_
        have hdual (t : B ⊗[ℂ] H) :
            ((InnerProductSpace.toDual ℂ (NonUnitalStinespringSpace Φ))
              ((InnerProductSpace.toDual ℂ (NonUnitalStinespringSpace Φ)).symm
                (nonUnitalStinespringFunctional hΦ (ξ₁ + ξ₂)))) (toNonUnitalStinespringSpace Φ t) =
            ((InnerProductSpace.toDual ℂ (NonUnitalStinespringSpace Φ))
              ((InnerProductSpace.toDual ℂ (NonUnitalStinespringSpace Φ)).symm
                  (nonUnitalStinespringFunctional hΦ ξ₁) +
                (InnerProductSpace.toDual ℂ (NonUnitalStinespringSpace Φ)).symm
                  (nonUnitalStinespringFunctional hΦ ξ₂))) (toNonUnitalStinespringSpace Φ t) := by
          induction t using TensorProduct.inductionOn with
          | tmul b η =>
            simp only [LinearIsometryEquiv.apply_symm_apply, map_add, add_apply,
              nonUnitalStinespringFunctional_tmul, inner_add_left]
          | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
        exact hdual ((toNonUnitalPreStinespring Φ).symm v))
      map_smul' c ξ := (InnerProductSpace.toDual ℂ (NonUnitalStinespringSpace Φ)).injective (by
        ext w
        refine UniformSpace.Completion.induction_on w (isClosed_eq (by fun_prop) (by fun_prop))
          fun v ↦ ?_
        have hdual (t : B ⊗[ℂ] H) :
            ((InnerProductSpace.toDual ℂ (NonUnitalStinespringSpace Φ))
              ((InnerProductSpace.toDual ℂ (NonUnitalStinespringSpace Φ)).symm
                (nonUnitalStinespringFunctional hΦ (c • ξ)))) (toNonUnitalStinespringSpace Φ t) =
            ((InnerProductSpace.toDual ℂ (NonUnitalStinespringSpace Φ))
              (c • (InnerProductSpace.toDual ℂ (NonUnitalStinespringSpace Φ)).symm
                (nonUnitalStinespringFunctional hΦ ξ))) (toNonUnitalStinespringSpace Φ t) := by
          induction t using TensorProduct.inductionOn with
          | tmul b η =>
            simp only [LinearIsometryEquiv.apply_symm_apply, map_smulₛₗ, FunLike.coe_smul,
              Pi.smul_apply, smul_eq_mul, nonUnitalStinespringFunctional_tmul, inner_smul_left]
          | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
        exact hdual ((toNonUnitalPreStinespring Φ).symm v)) }
    1 fun ξ ↦ by
      rw [one_mul]
      change ‖(InnerProductSpace.toDual ℂ (NonUnitalStinespringSpace Φ)).symm
        (nonUnitalStinespringFunctional hΦ ξ)‖ ≤ ‖ξ‖
      rw [LinearIsometryEquiv.norm_map]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ξ) fun w ↦ ?_
      refine UniformSpace.Completion.induction_on w
        (isClosed_le (by fun_prop) (by fun_prop)) fun v ↦ ?_
      rw [nonUnitalStinespringFunctional_coe, UniformSpace.Completion.norm_coe]
      have hop : ‖preNonUnitalStinespringFunctional hΦ ξ‖ ≤ ‖ξ‖ := by
        dsimp [preNonUnitalStinespringFunctional]
        exact LinearMap.mkContinuous_norm_le _ (norm_nonneg ξ) _
      exact (preNonUnitalStinespringFunctional hΦ ξ).le_opNorm v |>.trans
        (mul_le_mul_of_nonneg_right hop (norm_nonneg v))

private lemma inner_nonUnitalStinespringOp_tmul {B H : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Φ : B →CP (H →L[ℂ] H)} (hΦ : Φ.IsContractive) (ξ : H) (b : B) (η : H) :
    ⟪nonUnitalStinespringOp hΦ ξ, toNonUnitalStinespringSpace Φ (b ⊗ₜ[ℂ] η)⟫_ℂ =
      ⟪ξ, Φ b η⟫_ℂ := by
  have h1 : (InnerProductSpace.toDual ℂ (NonUnitalStinespringSpace Φ))
      (nonUnitalStinespringOp hΦ ξ) (toNonUnitalStinespringSpace Φ (b ⊗ₜ[ℂ] η)) =
      nonUnitalStinespringFunctional hΦ ξ (toNonUnitalStinespringSpace Φ (b ⊗ₜ[ℂ] η)) := by
    have h2 : (InnerProductSpace.toDual ℂ (NonUnitalStinespringSpace Φ))
        (nonUnitalStinespringOp hΦ ξ) = nonUnitalStinespringFunctional hΦ ξ :=
      LinearIsometryEquiv.apply_symm_apply _ _
    exact DFunLike.congr_fun h2 _
  exact h1.trans (nonUnitalStinespringFunctional_tmul hΦ ξ b η)

private def leftMulNonUnitalPreStinespring {B H : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Φ : B →CP (H →L[ℂ] H)) (x : B) :
    NonUnitalPreStinespring Φ →L[ℂ] NonUnitalPreStinespring Φ :=
  ((toNonUnitalPreStinespring Φ).toLinearMap.comp
    ((TensorProduct.map (LinearMap.mul ℂ B x) LinearMap.id).comp
      (toNonUnitalPreStinespring Φ).symm.toLinearMap)).mkContinuous ‖x‖ fun v ↦ by
    let _ : PartialOrder (Unitization ℂ B) := CStarAlgebra.spectralOrder _
    let _ : StarOrderedRing (Unitization ℂ B) := CStarAlgebra.spectralOrderedRing _
    set w : NonUnitalPreStinespring Φ := toNonUnitalPreStinespring Φ
      (TensorProduct.map (LinearMap.mul ℂ B x) LinearMap.id
        ((toNonUnitalPreStinespring Φ).symm v))
    change ‖w‖ ≤ ‖x‖ * ‖v‖
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      norm_sq_eq_re_inner (𝕜 := ℂ) (x := w), norm_sq_eq_re_inner (𝕜 := ℂ) (x := v)]
    obtain ⟨n, a, ξ, hz⟩ := exists_fin_tmul_nonunital ((toNonUnitalPreStinespring Φ).symm v)
    have hmul : TensorProduct.map (LinearMap.mul ℂ B x) LinearMap.id
        ((toNonUnitalPreStinespring Φ).symm v) = ∑ i : Fin n, (x * a i) ⊗ₜ[ℂ] ξ i := by
      rw [hz, map_sum]; simp
    have hlhs : ⟪w, w⟫_ℂ =
        ∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, Φ (star (a i) * (star x * x) * a j) (ξ j)⟫_ℂ := by
      change nonUnitalStinespringForm Φ
        (TensorProduct.map (LinearMap.mul ℂ B x) LinearMap.id
          ((toNonUnitalPreStinespring Φ).symm v))
        (TensorProduct.map (LinearMap.mul ℂ B x) LinearMap.id
          ((toNonUnitalPreStinespring Φ).symm v)) = _
      rw [hmul, nonUnitalStinespringForm_sum_sum]; simp_rw [star_mul, mul_assoc]
    have hrhs : ⟪v, v⟫_ℂ = ∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, Φ (star (a i) * a j) (ξ j)⟫_ℂ := by
      change nonUnitalStinespringForm Φ ((toNonUnitalPreStinespring Φ).symm v)
        ((toNonUnitalPreStinespring Φ).symm v) = _
      rw [hz, nonUnitalStinespringForm_sum_sum]
    let M : CStarMatrix (Fin n) (Fin n) B :=
      CStarMatrix.ofMatrix (Matrix.of fun i j : Fin n ↦
        ‖x‖ ^ 2 • (star (a i) * a j) - star (a i) * (star x * x) * a j)
    have hM : 0 ≤ M := by
      rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
      intro y
      rw [← Unitization.inr_nonneg_iff (A := B)]
      have hsub : 0 ≤ ‖x‖ ^ 2 • (1 : Unitization ℂ B) -
          star (x : Unitization ℂ B) * (x : Unitization ℂ B) := by
        rw [sub_nonneg, ← Algebra.algebraMap_eq_smul_one, ← Unitization.norm_inr (𝕜 := ℂ) x]
        exact CStarAlgebra.star_mul_le_algebraMap_norm_sq (x : Unitization ℂ B)
      obtain ⟨d, hd⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hsub
      let u : Unitization ℂ B := ∑ j : Fin n, d * ((a j * y j : B) : Unitization ℂ B)
      have hsum_eq_u : ((∑ i : Fin n, ∑ j : Fin n, star (y i) * M i j * y j : B) :
          Unitization ℂ B) = star u * u := by
        have hinr_sum (f : Fin n → B) :
            ((∑ i : Fin n, f i : B) : Unitization ℂ B) =
              ∑ i : Fin n, (f i : Unitization ℂ B) :=
          map_sum (Unitization.inrNonUnitalStarAlgHom ℂ B) f Finset.univ
        rw [hinr_sum]
        have hterm (i j : Fin n) :
            ((star (y i) * M i j * y j : B) : Unitization ℂ B) =
              star (d * ((a i * y i : B) : Unitization ℂ B)) *
                (d * ((a j * y j : B) : Unitization ℂ B)) := by
          simp only [M, CStarMatrix.ofMatrix_apply, Matrix.of_apply, mul_sub, sub_mul,
            mul_smul_comm, smul_mul_assoc, Unitization.inr_sub, Unitization.inr_smul,
            Unitization.inr_mul, Unitization.inr_star, star_mul]
          have hmid : star (y i : Unitization ℂ B) * star (a i : Unitization ℂ B) * star d *
              (d * ((a j : Unitization ℂ B) * (y j : Unitization ℂ B))) =
              star (y i : Unitization ℂ B) * star (a i : Unitization ℂ B) * (star d * d) *
                ((a j : Unitization ℂ B) * (y j : Unitization ℂ B)) := by
            simp only [mul_assoc]
          rw [hmid, ← hd]
          simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
        calc ∑ i : Fin n, ((∑ j : Fin n, star (y i) * M i j * y j : B) : Unitization ℂ B)
            = ∑ i : Fin n, ∑ j : Fin n,
                star (d * ((a i * y i : B) : Unitization ℂ B)) *
                  (d * ((a j * y j : B) : Unitization ℂ B)) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [hinr_sum]
                exact Finset.sum_congr rfl fun j _ ↦ hterm i j
          _ = star u * u := by
              dsimp [u]
              rw [star_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hsum_eq_u]
      exact star_mul_self_nonneg u
    have hΦM := re_sum_inner_nonneg_of_cstarMatrix_nonneg (Φ.map_cstarMatrix_nonneg' n M hM) ξ
    have hsum_eq : (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, (M.map Φ.toLinearMap) i j (ξ j)⟫_ℂ) =
        ((‖x‖ ^ 2 : ℝ) : ℂ) * ⟪v, v⟫_ℂ - ⟪w, w⟫_ℂ := by
      rw [hlhs, hrhs, Finset.mul_sum]
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp only [M, CStarMatrix.map_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
          map_sub, map_smul, ← Complex.coe_smul, inner_sub_right, inner_smul_right,
          sub_apply, smul_apply]
        rfl
    rw [hsum_eq] at hΦM
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hΦM
    simpa only [RCLike.re_to_complex] using sub_nonneg.mp hΦM

private lemma leftMulNonUnitalPreStinespring_smul {B H : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Φ : B →CP (H →L[ℂ] H)) (c : ℂ) (x : B) (v : NonUnitalPreStinespring Φ) :
    leftMulNonUnitalPreStinespring Φ (c • x) v = c • leftMulNonUnitalPreStinespring Φ x v := by
  dsimp [leftMulNonUnitalPreStinespring]
  have hmul : LinearMap.mul ℂ B (c • x) = c • LinearMap.mul ℂ B x := by ext; simp
  rw [hmul, TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul]

private def nonUnitalStinespringRep {B H : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Φ : B →CP (H →L[ℂ] H)) :
    B →⋆ₙₐ[ℂ] (NonUnitalStinespringSpace Φ →L[ℂ] NonUnitalStinespringSpace Φ) where
  toFun x := (leftMulNonUnitalPreStinespring Φ x).completion
  map_mul' x y := by
    ext w
    refine UniformSpace.Completion.induction_on w (isClosed_eq (by fun_prop) (by fun_prop))
      fun v ↦ ?_
    change (leftMulNonUnitalPreStinespring Φ (x * y)).completion v =
      (leftMulNonUnitalPreStinespring Φ x).completion
        ((leftMulNonUnitalPreStinespring Φ y).completion v)
    rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
      ContinuousLinearMap.completion_apply_coe]
    congr 1
    dsimp [leftMulNonUnitalPreStinespring]
    simp only [LinearEquiv.symm_apply_apply]
    congr 1
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id,
      show LinearMap.mul ℂ B (x * y) = (LinearMap.mul ℂ B x).comp (LinearMap.mul ℂ B y) by
        ext; simp [mul_assoc]]
  map_zero' := by
    ext w
    refine UniformSpace.Completion.induction_on w (isClosed_eq (by fun_prop) (by fun_prop))
      fun v ↦ ?_
    rw [ContinuousLinearMap.completion_apply_coe, zero_apply,
      ← UniformSpace.Completion.coe_zero]
    congr 1
    dsimp [leftMulNonUnitalPreStinespring]
    simp [show LinearMap.mul ℂ B 0 = 0 by ext; simp]
  map_add' x y := by
    ext w
    refine UniformSpace.Completion.induction_on w (isClosed_eq (by fun_prop) (by fun_prop))
      fun v ↦ ?_
    rw [add_apply, ContinuousLinearMap.completion_apply_coe,
      ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
      ← UniformSpace.Completion.coe_add]
    congr 1
    dsimp [leftMulNonUnitalPreStinespring]
    simp only [← map_add]
    congr 1
    rw [show LinearMap.mul ℂ B (x + y) = LinearMap.mul ℂ B x + LinearMap.mul ℂ B y by ext; simp,
      TensorProduct.map_add_left, LinearMap.add_apply]
  map_smul' c x := by
    ext w
    refine UniformSpace.Completion.induction_on w
      (isClosed_eq (leftMulNonUnitalPreStinespring Φ (c • x)).completion.continuous
        ((c • (leftMulNonUnitalPreStinespring Φ x).completion).continuous))
      fun v ↦ ?_
    rw [smul_apply, ContinuousLinearMap.completion_apply_coe,
      ContinuousLinearMap.completion_apply_coe, ← UniformSpace.Completion.coe_smul,
      leftMulNonUnitalPreStinespring_smul]
    rfl
  map_star' x := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun w₁ w₂ ↦ ?_
    induction w₁, w₂ using UniformSpace.Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih v₁ v₂ =>
      simp only [ContinuousLinearMap.completion_apply_coe, UniformSpace.Completion.inner_coe]
      change nonUnitalStinespringForm Φ
        (TensorProduct.map (LinearMap.mul ℂ B (star x)) LinearMap.id
          ((toNonUnitalPreStinespring Φ).symm v₁))
        ((toNonUnitalPreStinespring Φ).symm v₂) =
        nonUnitalStinespringForm Φ ((toNonUnitalPreStinespring Φ).symm v₁)
          (TensorProduct.map (LinearMap.mul ℂ B x) LinearMap.id
            ((toNonUnitalPreStinespring Φ).symm v₂))
      induction (toNonUnitalPreStinespring Φ).symm v₁ using TensorProduct.inductionOn with
      | tmul _ _ =>
        induction (toNonUnitalPreStinespring Φ).symm v₂ using TensorProduct.inductionOn with
        | tmul _ _ => simp [star_mul, mul_assoc]
        | add _ _ hu₁ hu₂ => simp only [map_add, hu₁, hu₂]
      | add _ _ ht₁ ht₂ => simp only [map_add, LinearMap.add_apply, ht₁, ht₂]

private lemma nonUnitalStinespring_compress_eq {B H : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Φ : B →CP (H →L[ℂ] H)} (hΦ : Φ.IsContractive) (a : B) :
    (nonUnitalStinespringOp hΦ).adjoint.comp
      ((nonUnitalStinespringRep Φ a).comp (nonUnitalStinespringOp hΦ)) = Φ a := by
  let V := nonUnitalStinespringOp hΦ
  let π := nonUnitalStinespringRep Φ
  have hinner_all (ζ : H) (k : NonUnitalStinespringSpace Φ) :
      ⟪V ζ, π a k⟫_ℂ = ⟪toNonUnitalStinespringSpace Φ (star a ⊗ₜ[ℂ] ζ), k⟫_ℂ := by
    refine UniformSpace.Completion.induction_on k (isClosed_eq (by fun_prop) (by fun_prop))
      fun v ↦ ?_
    have htp (t : B ⊗[ℂ] H) :
        ⟪V ζ, π a (toNonUnitalStinespringSpace Φ t)⟫_ℂ =
          ⟪toNonUnitalStinespringSpace Φ (star a ⊗ₜ[ℂ] ζ),
            toNonUnitalStinespringSpace Φ t⟫_ℂ := by
      induction t using TensorProduct.inductionOn with
      | tmul b ξ =>
        have hπ : π a (toNonUnitalStinespringSpace Φ (b ⊗ₜ[ℂ] ξ)) =
            toNonUnitalStinespringSpace Φ ((a * b) ⊗ₜ[ℂ] ξ) := by
          dsimp [π, nonUnitalStinespringRep, toNonUnitalStinespringSpace]
          rw [ContinuousLinearMap.completion_apply_coe]
          rfl
        rw [hπ, inner_nonUnitalStinespringOp_tmul, toNonUnitalStinespringSpace_def,
          toNonUnitalStinespringSpace_def, UniformSpace.Completion.inner_coe]
        change ⟪ζ, Φ (a * b) ξ⟫_ℂ =
          nonUnitalStinespringForm Φ (star a ⊗ₜ[ℂ] ζ) (b ⊗ₜ[ℂ] ξ)
        rw [nonUnitalStinespringForm_tmul, star_star]
      | add _ _ ih₁ ih₂ =>
        simp only [map_add, inner_add_right, ih₁, ih₂]
    exact htp ((toNonUnitalPreStinespring Φ).symm v)
  ext η
  refine ext_inner_left ℂ fun ζ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, hinner_all ζ (V η)]
  have hflip : ⟪toNonUnitalStinespringSpace Φ (star a ⊗ₜ[ℂ] ζ), V η⟫_ℂ =
      starRingEnd ℂ ⟪V η, toNonUnitalStinespringSpace Φ (star a ⊗ₜ[ℂ] ζ)⟫_ℂ :=
    (inner_conj_symm _ _).symm
  rw [hflip, inner_nonUnitalStinespringOp_tmul, inner_conj_symm,
    ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star_cp_nonunital, star_star]

private lemma exists_unital_cp_extension_of_isContractive {B H : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Φ : B →CP (H →L[ℂ] H)} (hΦ : Φ.IsContractive) :
    ∃ Φext : Unitization ℂ B →CP (H →L[ℂ] H),
      Φext 1 = 1 ∧ ∀ b : B, Φext (b : Unitization ℂ B) = Φ b := by
  let V := nonUnitalStinespringOp hΦ
  let πExt : Unitization ℂ B →⋆ₐ[ℂ]
      (NonUnitalStinespringSpace Φ →L[ℂ] NonUnitalStinespringSpace Φ) :=
    Unitization.starLift (nonUnitalStinespringRep Φ)
  let P : H →L[ℂ] H := 1 - V.adjoint.comp V
  have hP_nn : 0 ≤ P := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    have h1_sym : (1 : H →L[ℂ] H).IsSymmetric := fun _ _ ↦ rfl
    refine ⟨h1_sym.sub (ContinuousLinearMap.isPositive_adjoint_comp_self V).1, fun ξ ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    change 0 ≤ (⟪(1 - V.adjoint.comp V) ξ, ξ⟫_ℂ).re
    rw [sub_apply, one_apply_eq_self, inner_sub_left, Complex.sub_re, sub_nonneg,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    have hV_norm : ‖V‖ ≤ 1 := by
      dsimp [V, nonUnitalStinespringOp]
      exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    calc (⟪V ξ, V ξ⟫_ℂ).re = ‖V ξ‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) (x := V ξ)).symm
      _ ≤ (‖V‖ * ‖ξ‖) ^ 2 := sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr (V.le_opNorm ξ)
      _ ≤ (1 * ‖ξ‖) ^ 2 := by gcongr
      _ = (⟪ξ, ξ⟫_ℂ).re := by rw [one_mul, norm_sq_eq_re_inner (𝕜 := ℂ) (x := ξ)]; rfl
  let S : H →L[ℂ] H := CFC.sqrt P
  have hS_sa : IsSelfAdjoint S := (CFC.sqrt_nonneg P).isSelfAdjoint
  have hS_sq : S * S = P := CFC.sqrt_mul_sqrt_self P hP_nn
  let fstHom : Unitization ℂ B →⋆ₐ[ℂ] ℂ := Unitization.starLift (0 : B →⋆ₙₐ[ℂ] ℂ)
  let scalarHom : ℂ →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
    { toFun c := c • (1 : H →L[ℂ] H)
      map_mul' c₁ c₂ := by simp [smul_smul, mul_comm]
      map_zero' := zero_smul ℂ _
      map_add' c₁ c₂ := add_smul c₁ c₂ _
      map_smul' c₁ c₂ := by simp [smul_smul]
      map_star' c := by rw [star_smul, star_one] }
  let Φ₁ : Unitization ℂ B →CP (H →L[ℂ] H) :=
    CStarAlgebra.compressionCP πExt.toNonUnitalStarAlgHom V
  let Φ₂ : Unitization ℂ B →CP (H →L[ℂ] H) :=
    (CStarAlgebra.compressionCP scalarHom S).comp
      (CompletelyPositiveMap.ofNonUnitalStarAlgHom fstHom.toNonUnitalStarAlgHom)
  let Φext : Unitization ℂ B →CP (H →L[ℂ] H) :=
    { toLinearMap := Φ₁.toLinearMap + Φ₂.toLinearMap
      map_cstarMatrix_nonneg' := fun k M hM ↦ by
        have heq : M.map (Φ₁.toLinearMap + Φ₂.toLinearMap) =
            M.map Φ₁.toLinearMap + M.map Φ₂.toLinearMap := by ext; rfl
        rw [heq]
        exact add_nonneg (Φ₁.map_cstarMatrix_nonneg' k M hM) (Φ₂.map_cstarMatrix_nonneg' k M hM) }
  have hΦ₂_apply (x : Unitization ℂ B) : Φ₂ x = (Unitization.toProd x).1 • P := by
    have hfst : fstHom x = (Unitization.toProd x).1 := by
      change (0 : B →⋆ₙₐ[ℂ] ℂ).toNonUnitalAlgHom.toAlgHom x = (Unitization.toProd x).1
      rw [NonUnitalAlgHom.toAlgHom_apply]
      simp
    have hcomp : S.adjoint.comp ((scalarHom (Unitization.toProd x).1).comp S) =
        (Unitization.toProd x).1 • P := by
      dsimp [scalarHom]
      rw [← ContinuousLinearMap.star_eq_adjoint, hS_sa.star_eq]
      change S * ((Unitization.toProd x).1 • 1 * S) = (Unitization.toProd x).1 • P
      rw [smul_mul_assoc, one_mul, mul_smul_comm, hS_sq]
    change S.adjoint.comp ((scalarHom (fstHom x)).comp S) = (Unitization.toProd x).1 • P
    rw [hfst]
    exact hcomp
  refine ⟨Φext, ?_, ?_⟩
  · change Φ₁ 1 + Φ₂ 1 = 1
    rw [hΦ₂_apply 1, Unitization.fst_one, one_smul]
    have h1 : Φ₁ 1 = V.adjoint.comp V := by
      change V.adjoint.comp ((πExt 1).comp V) = V.adjoint.comp V
      rw [map_one]
      exact congrArg (V.adjoint.comp ·) (ContinuousLinearMap.id_comp V)
    rw [h1]
    dsimp [P]
    exact add_sub_cancel _ _
  · intro b
    change Φ₁ (b : Unitization ℂ B) + Φ₂ (b : Unitization ℂ B) = Φ b
    rw [hΦ₂_apply (b : Unitization ℂ B), Unitization.fst_inr, zero_smul, add_zero]
    have hb : Φ₁ (b : Unitization ℂ B) = Φ b := by
      change V.adjoint.comp ((πExt (b : Unitization ℂ B)).comp V) = Φ b
      have hπb : πExt (b : Unitization ℂ B) = nonUnitalStinespringRep Φ b := by
        change (nonUnitalStinespringRep Φ).toNonUnitalAlgHom.toAlgHom (b : Unitization ℂ B) = _
        rw [NonUnitalAlgHom.toAlgHom_apply]
        simp
      rw [hπb]
      exact nonUnitalStinespring_compress_eq hΦ b
    exact hb

end UnitizeContractiveCP

/-! ### Approximate C.P.C. Retraction onto a Nuclear $C^*$-Subalgebra (Lin `[L2]` Theorem 2.3.13) -/

section ApproxRetractNuclear

/-- **Lin `[L2]` Theorem 2.3.13**: let $A$ be a $C^*$-algebra, $B \subseteq A$ be a closed nuclear
$C^*$-subalgebra, $F \subseteq B$ be a finite subset, and $\varepsilon > 0$. Then there exists a
contractive completely positive map $\psi : A \to B$ such that $\|\psi(b) - b\| < \varepsilon$ for
all $b \in F$. -/
theorem exists_ccp_approx_retract_of_isNuclearCStarAlgebra {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (B : NonUnitalStarSubalgebra ℂ A) [IsClosed (B : Set A)]
    [CStarAlgebra.IsNuclearCStarAlgebra B]
    (F : Finset B) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : A →CP B, ψ.IsContractive ∧ ∀ b ∈ F, ‖ψ (b : A) - b‖ < ε := by
  let _ : PartialOrder (Unitization ℂ B) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ B) := CStarAlgebra.spectralOrderedRing _
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
  obtain ⟨k, α, β, hα, hβ, happrox⟩ := CStarAlgebra.IsNuclearCStarAlgebra.approx_cpap F hε
  let ek := cstarMatrixStarAlgEquivEuclideanCLM k
  let α₀ : B →CP (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)) :=
    (CompletelyPositiveMap.ofNonUnitalStarAlgHom ek.toNonUnitalStarAlgHom).comp α
  have hα₀ : α₀.IsContractive :=
    (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _).comp hα
  obtain ⟨alphaUnit, halphaUnit_one, halphaUnit_inr⟩ :=
    exists_unital_cp_extension_of_isContractive hα₀
  let valHom : B →⋆ₙₐ[ℂ] A :=
    { toFun := Subtype.val
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      map_star' _ := rfl }
  have hι_inj : Function.Injective (Unitization.starMap valHom) :=
    Unitization.starMap_injective Subtype.val_injective
  obtain ⟨alphaExt, halphaExt_ext⟩ :=
    PaperLib.CStarAlgebra.arveson_extension_euclideanSpace hι_inj alphaUnit
  have halphaExt_one : alphaExt 1 = 1 := by
    have h1 : (1 : Unitization ℂ A) = Unitization.starMap valHom 1 := (map_one _).symm
    rw [h1, halphaExt_ext 1, halphaUnit_one]
  have halphaExt_contr : alphaExt.IsContractive :=
    (CompletelyPositiveMap.isContractive_iff_map_one_le_one alphaExt).mpr
      (by rw [halphaExt_one])
  let ψ : A →CP B :=
    β.comp ((CompletelyPositiveMap.ofNonUnitalStarAlgHom ek.symm.toNonUnitalStarAlgHom).comp
      (alphaExt.comp (CompletelyPositiveMap.ofNonUnitalStarAlgHom
        (Unitization.inrNonUnitalStarAlgHom ℂ A))))
  refine ⟨ψ, hβ.comp ((CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _).comp
      (halphaExt_contr.comp (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _))), ?_⟩
  intro b hb
  have hψb : ψ (b : A) = β (α b) := by
    change β (ek.symm (alphaExt ((b : A) : Unitization ℂ A))) = β (α b)
    have hmap : ((b : A) : Unitization ℂ A) =
        Unitization.starMap valHom (b : Unitization ℂ B) :=
      (Unitization.starMap_inr valHom b).symm
    rw [hmap, halphaExt_ext (b : Unitization ℂ B), halphaUnit_inr b]
    change β (ek.symm (ek (α b))) = β (α b)
    rw [StarAlgEquiv.symm_apply_apply]
  rw [hψb]
  exact happrox b hb

end ApproxRetractNuclear

end Papers.arxiv_2310_12548
