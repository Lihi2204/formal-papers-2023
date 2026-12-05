module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalampos Magiatis, "Ideals with
   approximate unit in semicrossed products", arXiv:2301.04380,
   https://arxiv.org/abs/2301.04380v1, DOI: https://doi.org/10.4153/s0008439523000711. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Extend
public import Papers.arxiv_2301_04380.SemicrossedL1

import PaperLib.Analysis.OperatorSpace.CStarAlgebra
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Concrete Semicrossed Product $C_0(X) \times_\phi \mathbb{Z}_+$, Monomials, and Fourier Maps

Construction of the concrete semicrossed product operator algebra $C_0(X) \times_\phi \mathbb{Z}_+$
associated to a continuous proper map $\phi : X \to X$, together with norm independence, unitality
on compact spaces, monomials, and contractive Fourier coefficient projections, formalized in Lean
with standard axioms:

1. Finite block-matrix truncations and representation-independence of the operator norm
   (`norm_orbitRep_eq`).
2. Fock/orbit Hilbert space `OrbitHilbert X`, closed non-unital operator subalgebra
   `semicrossedNonUnitalSubalgebra`, concrete `SemicrossedProduct X φ hφ`, isometric embedding
   `toCLM`, and dense-range contraction `ofL1`.
3. Diamond-free unital structure (`constOne`, `semicrossedUnitalSubalgebra`, `unitalAlgEquiv`,
   `unitalLinearIsometryEquiv`) when `X` is compact.
4. Isometric monomials `monomial`, contractive Fourier coefficients `fourierCoeff`, block-matrix
   characterization `toCLM_apply_single`, and uniqueness (`ext`, `eq_zero_iff`).

## Main declarations
- `Papers.arxiv_2301_04380.SemicrossedProduct.norm_orbitRep_eq`
- `Papers.arxiv_2301_04380.SemicrossedProduct.OrbitHilbert`
- `Papers.arxiv_2301_04380.SemicrossedProduct.semicrossedNonUnitalSubalgebra`
- `Papers.arxiv_2301_04380.SemicrossedProduct`
- `Papers.arxiv_2301_04380.SemicrossedProduct.toCLM`
- `Papers.arxiv_2301_04380.SemicrossedProduct.ofL1`
- `Papers.arxiv_2301_04380.SemicrossedProduct.constOne`
- `Papers.arxiv_2301_04380.SemicrossedProduct.semicrossedUnitalSubalgebra`
- `Papers.arxiv_2301_04380.SemicrossedProduct.unitalAlgEquiv`
- `Papers.arxiv_2301_04380.SemicrossedProduct.unitalLinearIsometryEquiv`
- `Papers.arxiv_2301_04380.SemicrossedProduct.monomial`
- `Papers.arxiv_2301_04380.SemicrossedProduct.norm_monomial`
- `Papers.arxiv_2301_04380.SemicrossedProduct.fourierCoeff`
- `Papers.arxiv_2301_04380.SemicrossedProduct.norm_fourierCoeff_le`
- `Papers.arxiv_2301_04380.SemicrossedProduct.toCLM_apply_single`
- `Papers.arxiv_2301_04380.SemicrossedProduct.ext`
- `Papers.arxiv_2301_04380.SemicrossedProduct.eq_zero_iff`

## Source correspondence
`main.tex` (`arXiv:2301.04380v1`), Section 1 (`lines 54–61`):
`lines 54–59` (`norm_orbitRep_eq`, `OrbitHilbert`, `semicrossedNonUnitalSubalgebra`,
`SemicrossedProduct`, `toCLM`, `ofL1`, `constOne`, `semicrossedUnitalSubalgebra`, `monomial`),
`lines 60–61` (`fourierCoeff`, `norm_fourierCoeff_le`, `toCLM_apply_single`, `ext`, `eq_zero_iff`).

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2301_04380

open Filter Set
open scoped Topology ZeroAtInfty ENNReal NNReal CStarAlgebra Matrix

universe u v

namespace SemicrossedProduct

/-! ### 1. Representation-independence of the operator norm -/

section AtomicAndNormIndependence
variable {X : Type u} [TopologicalSpace X] {φ : X → X}
private lemma norm_truncEmbed_sq {H₀ : Type v} [NormedAddCommGroup H₀]
    (N : ℕ) (ξ : PiLp 2 (fun _ : Fin (N + 1) ↦ H₀)) :
    ‖∑ k : Fin (N + 1), lp.single (E := fun _ : ℕ ↦ H₀) 2 k.1 (ξ k)‖ = ‖ξ‖ := by
  let f : ℕ → H₀ := fun m ↦ if hm : m < N + 1 then ξ ⟨m, hm⟩ else 0
  have hf (k : Fin (N + 1)) : f k.1 = ξ k := by
    dsimp only [f]; split_ifs with h
    · exact congrArg ξ (Fin.ext rfl)
    · exact absurd k.isLt h
  have hsum : (∑ k : Fin (N + 1), lp.single (E := fun _ : ℕ ↦ H₀) 2 k.1 (ξ k)) =
      ∑ m ∈ Finset.range (N + 1), lp.single (E := fun _ : ℕ ↦ H₀) 2 m (f m) :=
    (Finset.sum_congr rfl fun k _ ↦ by rw [hf k]).trans
      (Fin.sum_univ_eq_sum_range (fun m ↦ lp.single (E := fun _ : ℕ ↦ H₀) 2 m (f m)) (N + 1))
  have h2 : (∑ k : Fin (N + 1), ‖ξ k‖ ^ 2) = ∑ k : Fin (N + 1), ‖f k.1‖ ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hf k]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hsum, lp.norm_sum_single_sq, PiLp.norm_sq_eq_of_L2, h2,
    Fin.sum_univ_eq_sum_range (fun m ↦ ‖f m‖ ^ 2) (N + 1)]
private def truncEmbed {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (N : ℕ) : PiLp 2 (fun _ : Fin (N + 1) ↦ H₀) →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ H₀) 2 where
  toFun ξ := ∑ k : Fin (N + 1), lp.single (E := fun _ : ℕ ↦ H₀) 2 k.1 (ξ k)
  map_add' _ _ := by simp only [PiLp.add_apply, lp.single_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [PiLp.smul_apply, lp.single_smul, RingHom.id_apply, Finset.smul_sum]
  norm_map' ξ := by exact norm_truncEmbed_sq N ξ
private lemma truncEmbed_apply {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (N : ℕ) (ξ : PiLp 2 (fun _ : Fin (N + 1) ↦ H₀)) (m : ℕ) :
    truncEmbed N ξ m = if hm : m < N + 1 then ξ ⟨m, hm⟩ else 0 := by
  have hdef : truncEmbed N ξ = ∑ k : Fin (N + 1), lp.single 2 k.1 (ξ k) := rfl
  rw [hdef, lp.coeFn_sum, Finset.sum_apply]; simp_rw [lp.single_apply]; split_ifs with hm
  · rw [Finset.sum_eq_single ⟨m, hm⟩ (fun k _ hk ↦ by
      simp [Pi.single_eq_of_ne (show m ≠ k.1 from fun h ↦ hk (Fin.ext h.symm))])
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))]; simp
  · exact Finset.sum_eq_zero fun k _ ↦ Pi.single_eq_of_ne (fun h ↦ hm (by omega)) _
private def blockMatrixOfTrunc (hφ : IsProperMap φ) (P : SemicrossedL1 X φ hφ) (M N : ℕ) :
    Matrix (Fin (N + M + 1)) (Fin (N + 1)) C₀(X, ℂ) := Matrix.of fun j k ↦
  if k.1 ≤ j.1 ∧ j.1 - k.1 ≤ M then shiftEndo hφ k.1 (P.toLp (j.1 - k.1)) else 0
private lemma orbitRep_truncEmbed {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (hφ : IsProperMap φ) (ρ₀ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀))
    {P : SemicrossedL1 X φ hφ} {M : ℕ} (hP : ∀ n > M, P.toLp n = 0) (N : ℕ)
    (ξ : PiLp 2 (fun _ : Fin (N + 1) ↦ H₀)) : orbitRep hφ ρ₀ P (truncEmbed N ξ) =
      truncEmbed (N + M)
        (ContinuousLinearMap.blockCLM ((blockMatrixOfTrunc hφ P M N).map ρ₀) ξ) := by
  ext m; have htrunc_def : truncEmbed N ξ = ∑ k : Fin (N + 1), lp.single 2 k.1 (ξ k) := rfl
  rw [htrunc_def, map_sum, lp.coeFn_sum, Finset.sum_apply, truncEmbed_apply]
  simp_rw [orbitRep_apply_single]; split_ifs with hm
  · rw [ContinuousLinearMap.blockCLM_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.map_apply, blockMatrixOfTrunc, Matrix.of_apply]; by_cases hkj : k.1 ≤ m
    · by_cases hdiff : m - k.1 ≤ M
      · simp [hkj, hdiff]
      · have h0 : P.toLp (m - k.1) = 0 := hP (m - k.1) (Nat.lt_of_not_ge hdiff)
        simp [hkj, hdiff, h0]
    · simp [hkj]
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk_lt : k.1 < N + 1 := k.isLt; have hm_ge : N + M + 1 ≤ m := Nat.le_of_not_lt hm
    split_ifs
    · have h0 : P.toLp (m - k.1) = 0 := hP (m - k.1) (by omega); simp [h0]
    · rfl
private lemma norm_orbitRep_eq_iSup_blockCLM {H₀ : Type v} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [CompleteSpace H₀] (hφ : IsProperMap φ)
    (ρ₀ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)) {P : SemicrossedL1 X φ hφ} {M : ℕ}
    (hP : ∀ n > M, P.toLp n = 0) : ‖orbitRep hφ ρ₀ P‖ =
      ⨆ N : ℕ, ‖ContinuousLinearMap.blockCLM ((blockMatrixOfTrunc hφ P M N).map ρ₀)‖ := by
  let a : ℕ → ℝ := fun N ↦ ‖ContinuousLinearMap.blockCLM ((blockMatrixOfTrunc hφ P M N).map ρ₀)‖
  have ha_le : ∀ N, a N ≤ ‖orbitRep hφ ρ₀ P‖ := fun N ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ calc
      ‖ContinuousLinearMap.blockCLM ((blockMatrixOfTrunc hφ P M N).map ρ₀) ξ‖
          = ‖orbitRep hφ ρ₀ P (truncEmbed N ξ)‖ := by
            rw [orbitRep_truncEmbed hφ ρ₀ hP N ξ, (truncEmbed (N + M)).norm_map]
      _ ≤ ‖orbitRep hφ ρ₀ P‖ * ‖ξ‖ :=
            ((orbitRep hφ ρ₀ P).le_opNorm _).trans_eq (by rw [(truncEmbed N).norm_map])
  have hbdd : BddAbove (Set.range a) := ⟨‖orbitRep hφ ρ₀ P‖, by rintro _ ⟨N, rfl⟩; exact ha_le N⟩
  refine le_antisymm ?_ (ciSup_le ha_le)
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.iSup_nonneg fun N ↦ norm_nonneg _) fun Ψ ↦ ?_
  let ξ : ∀ N, PiLp 2 (fun _ : Fin (N + 1) ↦ H₀) := fun N ↦ WithLp.toLp 2 (fun k ↦ Ψ k.1)
  have htrunc (N : ℕ) : truncEmbed N (ξ N) = ∑ m ∈ Finset.range (N + 1), lp.single 2 m (Ψ m) :=
    Fin.sum_univ_eq_sum_range (fun m ↦ lp.single (E := fun _ : ℕ ↦ H₀) 2 m (Ψ m)) (N + 1)
  have hξ_norm (N : ℕ) : ‖ξ N‖ ≤ ‖Ψ‖ := by
    rw [← (truncEmbed N).norm_map (ξ N), htrunc N]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg Ψ)).mp ?_; rw [lp.norm_sum_single_sq]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.sum_rpow_le_norm_rpow (p := (2 : ℝ≥0∞)) (by norm_num) Ψ (Finset.range (N + 1))
  have htend_Ψ : Tendsto (fun N ↦ truncEmbed N (ξ N)) atTop (𝓝 Ψ) := by
    simp_rw [htrunc]; exact (lp.hasSum_single (by simp) Ψ).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)
  refine le_of_tendsto (((orbitRep hφ ρ₀ P).continuous.continuousAt.tendsto.comp htend_Ψ).norm)
    (Eventually.of_forall fun N ↦ ?_)
  calc ‖orbitRep hφ ρ₀ P (truncEmbed N (ξ N))‖
      = ‖ContinuousLinearMap.blockCLM ((blockMatrixOfTrunc hφ P M N).map ρ₀) (ξ N)‖ := by
        rw [orbitRep_truncEmbed hφ ρ₀ hP N (ξ N), (truncEmbed (N + M)).norm_map]
    _ ≤ a N * ‖ξ N‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (⨆ N', a N') * ‖Ψ‖ := mul_le_mul (le_ciSup hbdd N) (hξ_norm N) (norm_nonneg _)
        (Real.iSup_nonneg fun N' ↦ norm_nonneg _)
/-- **Representation-independence of operator norm**: for every complex Hilbert space `H₀`, every
injective non-unital `⋆`-representation `ρ₀ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)`, and every
`A : SemicrossedL1 X φ hφ`, `‖orbitRep hφ ρ₀ A‖ = ‖orbitRep hφ (atomicRep X) A‖`. -/
theorem norm_orbitRep_eq {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (hφ : IsProperMap φ)
    {ρ₀ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)} (hρ₀ : Function.Injective ρ₀)
    (A : SemicrossedL1 X φ hφ) : ‖orbitRep hφ ρ₀ A‖ = ‖orbitRep hφ (atomicRep X) A‖ := by
  let P : ℕ → SemicrossedL1 X φ hφ :=
    fun M ↦ ∑ n ∈ Finset.range (M + 1), SemicrossedL1.monomialL1 hφ n (A.toLp n)
  have hP_supp (M n : ℕ) (hn : n > M) : (P M).toLp n = 0 := by
    have hnot : n ∉ Finset.range (M + 1) := by rw [Finset.mem_range]; omega
    simp only [P, SemicrossedL1.toLp_sum]; rw [lp.coeFn_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun m hm ↦ by simp [show n ≠ m from fun h ↦ hnot (h ▸ hm)]
  have hP_eq (M : ℕ) : ‖orbitRep hφ ρ₀ (P M)‖ = ‖orbitRep hφ (atomicRep X) (P M)‖ := by
    rw [norm_orbitRep_eq_iSup_blockCLM hφ ρ₀ (hP_supp M),
      norm_orbitRep_eq_iSup_blockCLM hφ (atomicRep X) (hP_supp M)]
    refine iSup_congr fun N ↦ ?_
    rw [← ContinuousLinearMap.matrixNorm_apply, ← ContinuousLinearMap.matrixNorm_apply,
      CStarAlgebra.matrixNorm_map_representation ρ₀ hρ₀,
      CStarAlgebra.matrixNorm_map_representation (atomicRep X) (atomicRep_injective X)]
  have h1 : Tendsto (fun M ↦ ‖orbitRep hφ ρ₀ (P M)‖) atTop (𝓝 ‖orbitRep hφ ρ₀ A‖) :=
    ((continuous_orbitRep hφ ρ₀).continuousAt.tendsto.comp
      (SemicrossedL1.tendsto_sum_monomialL1 A)).norm
  have h2 : Tendsto (fun M ↦ ‖orbitRep hφ (atomicRep X) (P M)‖) atTop
      (𝓝 ‖orbitRep hφ (atomicRep X) A‖) := ((continuous_orbitRep hφ (atomicRep X)).continuousAt
      |>.tendsto.comp (SemicrossedL1.tendsto_sum_monomialL1 A)).norm
  have h1' : Tendsto (fun M ↦ ‖orbitRep hφ (atomicRep X) (P M)‖) atTop (𝓝 ‖orbitRep hφ ρ₀ A‖) := by
    simpa only [hP_eq] using h1
  exact tendsto_nhds_unique h1' h2
end AtomicAndNormIndependence

/-! ### 2. Concrete semicrossed product `SemicrossedProduct X φ hφ` -/

section SemicrossedProductSubalgebra
/-- The canonical Fock/orbit Hilbert space `ℓ²(ℤ₊, BaseHilbert X)`. -/
abbrev OrbitHilbert (X : Type u) : Type u := lp (fun _ : ℕ ↦ BaseHilbert X) 2
/-- The concrete operator algebra `C₀(X) ×_φ ℤ₊` as a closed non-unital subalgebra of
`OrbitHilbert X →L[ℂ] OrbitHilbert X`. -/
def semicrossedNonUnitalSubalgebra (X : Type u) [TopologicalSpace X] (φ : X → X)
    (hφ : IsProperMap φ) : NonUnitalSubalgebra ℂ (OrbitHilbert X →L[ℂ] OrbitHilbert X) :=
  (orbitRep hφ (atomicRep X)).range.topologicalClosure
end SemicrossedProductSubalgebra

end SemicrossedProduct

/-- The semicrossed product `C₀(X) ×_φ ℤ₊` associated to a topological space `X` and proper map
`φ : X → X`. -/
def SemicrossedProduct (X : Type u) [TopologicalSpace X] (φ : X → X) (hφ : IsProperMap φ) :
    Type u :=
  ↥(SemicrossedProduct.semicrossedNonUnitalSubalgebra X φ hφ)

namespace SemicrossedProduct
section SemicrossedProductAPI
variable {X : Type u} [TopologicalSpace X] {φ : X → X}
/-- Non-unital normed ring structure on `SemicrossedProduct X φ hφ`. -/
instance instNonUnitalNormedRing (hφ : IsProperMap φ) :
    NonUnitalNormedRing (SemicrossedProduct X φ hφ) :=
  inferInstanceAs <| NonUnitalNormedRing (semicrossedNonUnitalSubalgebra X φ hφ)
/-- Complex normed vector space structure on `SemicrossedProduct X φ hφ`. -/
instance instNormedSpace (hφ : IsProperMap φ) : NormedSpace ℂ (SemicrossedProduct X φ hφ) :=
  inferInstanceAs <| NormedSpace ℂ (semicrossedNonUnitalSubalgebra X φ hφ)
/-- Left scalar compatibility for multiplication in `SemicrossedProduct X φ hφ`. -/
instance instIsScalarTower (hφ : IsProperMap φ) :
    IsScalarTower ℂ (SemicrossedProduct X φ hφ) (SemicrossedProduct X φ hφ) :=
  inferInstanceAs <| IsScalarTower ℂ (semicrossedNonUnitalSubalgebra X φ hφ)
    (semicrossedNonUnitalSubalgebra X φ hφ)
/-- Right scalar compatibility for multiplication in `SemicrossedProduct X φ hφ`. -/
instance instSMulCommClass (hφ : IsProperMap φ) :
    SMulCommClass ℂ (SemicrossedProduct X φ hφ) (SemicrossedProduct X φ hφ) :=
  inferInstanceAs <| SMulCommClass ℂ (semicrossedNonUnitalSubalgebra X φ hφ)
    (semicrossedNonUnitalSubalgebra X φ hφ)
/-- Completeness of `SemicrossedProduct X φ hφ`. -/
instance instCompleteSpace (hφ : IsProperMap φ) : CompleteSpace (SemicrossedProduct X φ hφ) :=
  (NonUnitalSubalgebra.isClosed_topologicalClosure _).completeSpace_coe
/-- Canonical isometric inclusion
`SemicrossedProduct X φ hφ →L[ℂ] (OrbitHilbert X →L[ℂ] OrbitHilbert X)`. -/
def toCLM (hφ : IsProperMap φ) :
    SemicrossedProduct X φ hφ →L[ℂ] (OrbitHilbert X →L[ℂ] OrbitHilbert X) :=
  (semicrossedNonUnitalSubalgebra X φ hφ).toSubmodule.subtypeL
/-- Definitional unfolding of `toCLM`. -/
lemma toCLM_def (hφ : IsProperMap φ) :
    toCLM hφ = (semicrossedNonUnitalSubalgebra X φ hφ).toSubmodule.subtypeL := rfl
@[grind =] theorem toCLM_apply (hφ : IsProperMap φ) (A : SemicrossedProduct X φ hφ) :
    toCLM hφ A = A.1 := rfl
@[simp, grind =] theorem norm_toCLM (hφ : IsProperMap φ) (A : SemicrossedProduct X φ hφ) :
    ‖toCLM hφ A‖ = ‖A‖ := rfl
/-- The inclusion `toCLM hφ` is an isometry. -/
theorem isometry_toCLM (hφ : IsProperMap φ) : Isometry (toCLM hφ) :=
  AddMonoidHomClass.isometry_of_norm (toCLM hφ) (norm_toCLM hφ)
/-- Injectivity of `toCLM hφ`. -/
theorem toCLM_injective (hφ : IsProperMap φ) : Function.Injective (toCLM hφ) :=
  (isometry_toCLM hφ).injective
@[simp] theorem toCLM_mul (hφ : IsProperMap φ) (A B : SemicrossedProduct X φ hφ) :
    toCLM hφ (A * B) = toCLM hφ A * toCLM hφ B := rfl
/-- Canonical contractive homomorphism `SemicrossedL1 X φ hφ →ₙₐ[ℂ] SemicrossedProduct X φ hφ`
with dense range. -/
def ofL1 (hφ : IsProperMap φ) : SemicrossedL1 X φ hφ →ₙₐ[ℂ] SemicrossedProduct X φ hφ where
  toFun B := ⟨orbitRep hφ (atomicRep X) B,
    NonUnitalSubalgebra.le_topologicalClosure _ (NonUnitalAlgHom.mem_range_self _ B)⟩
  map_zero' := Subtype.ext (map_zero _); map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _); map_mul' _ _ := Subtype.ext (map_mul _ _ _)
/-- Definitional unfolding of `ofL1`. -/
lemma ofL1_def (hφ : IsProperMap φ) (B : SemicrossedL1 X φ hφ) :
    toCLM hφ (ofL1 hφ B) = orbitRep hφ (atomicRep X) B := rfl
@[simp, grind =] theorem toCLM_ofL1 (hφ : IsProperMap φ) (B : SemicrossedL1 X φ hφ) :
    toCLM hφ (ofL1 hφ B) = orbitRep hφ (atomicRep X) B := rfl
/-- Contractivity `‖ofL1 hφ B‖ ≤ ‖B‖`. -/
theorem norm_ofL1_le (hφ : IsProperMap φ) (B : SemicrossedL1 X φ hφ) : ‖ofL1 hφ B‖ ≤ ‖B‖ :=
  norm_orbitRep_le hφ (atomicRep X) B
/-- Continuity of `ofL1 hφ`. -/
theorem continuous_ofL1 (hφ : IsProperMap φ) : Continuous (ofL1 hφ) :=
  AddMonoidHomClass.continuous_of_bound (ofL1 hφ) 1 fun B ↦ by
    simpa only [one_mul] using norm_ofL1_le hφ B
/-- The map `ofL1 hφ` has dense range in `SemicrossedProduct X φ hφ`. -/
theorem denseRange_ofL1 (hφ : IsProperMap φ) : DenseRange (ofL1 hφ) := by
  rw [Metric.denseRange_iff]; intro A ε hε
  obtain ⟨_, ⟨B, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp A.2 ε hε; exact ⟨B, hdist⟩
end SemicrossedProductAPI

/-! ### 3. Diamond-free unital structure on compact spaces -/

section CompactUnital
section CompactHelpers
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] {φ : X → X}
/-- The constant function `1` in `C₀(X, ℂ)` when `X` is compact. -/
def constOne : C₀(X, ℂ) := ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty 1
@[simp, grind =] theorem constOne_apply (x : X) : (constOne : C₀(X, ℂ)) x = 1 := rfl
/-- Under `[CompactSpace X]`, `U⁰ 1` represents the identity operator on `OrbitHilbert X`. -/
theorem orbitRep_atomicRep_monomialL1_constOne (hφ : IsProperMap φ) :
    orbitRep hφ (atomicRep X) (SemicrossedL1.monomialL1 hφ 0 constOne) = 1 := by
  refine ContinuousLinearMap.ext fun Ψ ↦ lp.ext (funext fun m ↦ lp.ext (funext fun x ↦ ?_))
  rw [orbitRep_monomialL1, monomialCLM_apply_coord]; split_ifs with h
  · rw [Nat.sub_zero, atomicRep_apply, shiftEndo_apply, constOne_apply, one_mul]; rfl
  · omega
private lemma one_mem_semicrossedNonUnitalSubalgebra (hφ : IsProperMap φ) :
    (1 : OrbitHilbert X →L[ℂ] OrbitHilbert X) ∈ semicrossedNonUnitalSubalgebra X φ hφ := by
  rw [← orbitRep_atomicRep_monomialL1_constOne hφ]
  exact NonUnitalSubalgebra.le_topologicalClosure _ (NonUnitalAlgHom.mem_range_self _ _)
end CompactHelpers
/-- When `X` is compact, the semicrossed product as a unital `ℂ`-subalgebra with identical carrier
set to `semicrossedNonUnitalSubalgebra X φ hφ`. -/
def semicrossedUnitalSubalgebra (X : Type u) [TopologicalSpace X] [CompactSpace X]
    (φ : X → X) (hφ : IsProperMap φ) : Subalgebra ℂ (OrbitHilbert X →L[ℂ] OrbitHilbert X) where
  carrier := (semicrossedNonUnitalSubalgebra X φ hφ : Set (OrbitHilbert X →L[ℂ] OrbitHilbert X))
  mul_mem' ha hb := (semicrossedNonUnitalSubalgebra X φ hφ).mul_mem ha hb
  one_mem' := by exact one_mem_semicrossedNonUnitalSubalgebra hφ
  add_mem' ha hb := (semicrossedNonUnitalSubalgebra X φ hφ).add_mem ha hb
  zero_mem' := (semicrossedNonUnitalSubalgebra X φ hφ).zero_mem
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact SMulMemClass.smul_mem c (one_mem_semicrossedNonUnitalSubalgebra hφ)
section CompactUnitalInstances
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] {φ : X → X}
/-- Multiplicative unit `1` in `SemicrossedProduct X φ hφ` when `X` is compact. -/
instance instOne (hφ : IsProperMap φ) : One (SemicrossedProduct X φ hφ) :=
  ⟨⟨1, by exact one_mem_semicrossedNonUnitalSubalgebra hφ⟩⟩
@[simp] theorem toCLM_one (hφ : IsProperMap φ) :
    toCLM hφ (1 : SemicrossedProduct X φ hφ) = 1 := rfl
/-- Unital ring structure on `SemicrossedProduct X φ hφ` when `X` is compact. -/
instance instRing (hφ : IsProperMap φ) : Ring (SemicrossedProduct X φ hφ) where
  __ := instNonUnitalNormedRing hφ; one := 1
  one_mul A := Subtype.ext (one_mul A.1); mul_one A := Subtype.ext (mul_one A.1)
  npow n A := ⟨A.1 ^ n, (semicrossedUnitalSubalgebra X φ hφ).pow_mem A.2 n⟩
  npow_zero A := Subtype.ext (pow_zero A.1); npow_succ n A := Subtype.ext (pow_succ A.1 n)
  natCast n := ⟨(n : OrbitHilbert X →L[ℂ] OrbitHilbert X),
    (semicrossedUnitalSubalgebra X φ hφ).natCast_mem n⟩
  natCast_zero := Subtype.ext Nat.cast_zero; natCast_succ n := Subtype.ext (Nat.cast_succ n)
  intCast z := ⟨(z : OrbitHilbert X →L[ℂ] OrbitHilbert X),
    (semicrossedUnitalSubalgebra X φ hφ).intCast_mem z⟩
  intCast_ofNat n := Subtype.ext (Int.cast_natCast n)
  intCast_negSucc n := Subtype.ext (Int.cast_negSucc n)
/-- Unital normed ring structure on `SemicrossedProduct X φ hφ` when `X` is compact. -/
instance instNormedRing (hφ : IsProperMap φ) : NormedRing (SemicrossedProduct X φ hφ) where
  __ := instNonUnitalNormedRing hφ; __ := instRing hφ
  dist_eq := (instNonUnitalNormedRing hφ).dist_eq
  norm_mul_le := (instNonUnitalNormedRing hφ).norm_mul_le
/-- Unital `ℂ`-algebra structure on `SemicrossedProduct X φ hφ` when `X` is compact. -/
instance instAlgebra (hφ : IsProperMap φ) : Algebra ℂ (SemicrossedProduct X φ hφ) where
  smul := (instNormedSpace hφ).smul
  algebraMap :=
    { toFun := fun c ↦ ⟨algebraMap ℂ (OrbitHilbert X →L[ℂ] OrbitHilbert X) c,
        (semicrossedUnitalSubalgebra X φ hφ).algebraMap_mem c⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  commutes' c A := Subtype.ext (Algebra.commutes c A.1)
  smul_def' c A := Subtype.ext (Algebra.smul_def c A.1)
/-- Unital normed `ℂ`-algebra structure on `SemicrossedProduct X φ hφ` when `X` is compact. -/
instance instNormedAlgebra (hφ : IsProperMap φ) : NormedAlgebra ℂ (SemicrossedProduct X φ hφ) where
  norm_smul_le := (instNormedSpace hφ).norm_smul_le
/-- Canonical unital `ℂ`-algebra isomorphism between `SemicrossedProduct X φ hφ` and
`↥(semicrossedUnitalSubalgebra X φ hφ)` when `X` is compact. -/
def unitalAlgEquiv (hφ : IsProperMap φ) :
    SemicrossedProduct X φ hφ ≃ₐ[ℂ] ↥(semicrossedUnitalSubalgebra X φ hφ) where
  toFun A := ⟨A.1, A.2⟩; invFun A := ⟨A.1, A.2⟩; left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := rfl; map_add' _ _ := rfl; commutes' _ := rfl
@[simp, grind =] theorem unitalAlgEquiv_apply (hφ : IsProperMap φ) (A : SemicrossedProduct X φ hφ) :
    (unitalAlgEquiv hφ A : OrbitHilbert X →L[ℂ] OrbitHilbert X) = toCLM hφ A := rfl
@[simp, grind =] theorem unitalAlgEquiv_symm_apply (hφ : IsProperMap φ)
    (A : ↥(semicrossedUnitalSubalgebra X φ hφ)) : toCLM hφ ((unitalAlgEquiv hφ).symm A) = A := rfl
/-- Canonical `ℂ`-linear isometric equivalence between `SemicrossedProduct X φ hφ` and
`↥(semicrossedUnitalSubalgebra X φ hφ)` when `X` is compact. -/
def unitalLinearIsometryEquiv (hφ : IsProperMap φ) :
    SemicrossedProduct X φ hφ ≃ₗᵢ[ℂ] ↥(semicrossedUnitalSubalgebra X φ hφ) where
  toFun A := ⟨A.1, A.2⟩; invFun A := ⟨A.1, A.2⟩; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' _ := rfl
@[simp, grind =] theorem unitalLinearIsometryEquiv_apply (hφ : IsProperMap φ)
    (A : SemicrossedProduct X φ hφ) :
    (unitalLinearIsometryEquiv hφ A : OrbitHilbert X →L[ℂ] OrbitHilbert X) = toCLM hφ A := rfl
@[simp, grind =] theorem unitalLinearIsometryEquiv_symm_apply (hφ : IsProperMap φ)
    (A : ↥(semicrossedUnitalSubalgebra X φ hφ)) :
    toCLM hφ ((unitalLinearIsometryEquiv hφ).symm A) = A := rfl
end CompactUnitalInstances
end CompactUnital

/-! ### 4. Monomials `Uⁿ f` and Fourier coefficients `Eₙ` -/

section MonomialsAndFourier
variable {X : Type u} [TopologicalSpace X] {φ : X → X}
/-- The monomial `Uⁿ f` in the semicrossed product `SemicrossedProduct X φ hφ`. -/
def monomial (hφ : IsProperMap φ) (n : ℕ) (f : C₀(X, ℂ)) : SemicrossedProduct X φ hφ :=
  ofL1 hφ (SemicrossedL1.monomialL1 hφ n f)
/-- Definitional unfolding of `monomial`. -/
lemma monomial_def (hφ : IsProperMap φ) (n : ℕ) (f : C₀(X, ℂ)) :
    monomial hφ n f = ofL1 hφ (SemicrossedL1.monomialL1 hφ n f) := rfl
@[simp, grind =] theorem toCLM_monomial (hφ : IsProperMap φ) (n : ℕ) (f : C₀(X, ℂ)) :
    toCLM hφ (monomial hφ n f) = monomialCLM hφ (atomicRep X) n f := by
  rw [monomial_def, toCLM_ofL1, orbitRep_monomialL1]
@[simp] theorem monomial_zero_right (hφ : IsProperMap φ) (n : ℕ) :
    monomial hφ n (0 : C₀(X, ℂ)) = 0 := by
  rw [monomial_def, SemicrossedL1.monomialL1_zero_right, map_zero]
theorem monomial_add (hφ : IsProperMap φ) (n : ℕ) (f g : C₀(X, ℂ)) :
    monomial hφ n (f + g) = monomial hφ n f + monomial hφ n g := by
  simp_rw [monomial_def]; rw [SemicrossedL1.monomialL1_add, map_add]
theorem monomial_smul (hφ : IsProperMap φ) (n : ℕ) (c : ℂ) (f : C₀(X, ℂ)) :
    monomial hφ n (c • f) = c • monomial hφ n f := by
  simp_rw [monomial_def]; rw [SemicrossedL1.monomialL1_smul, map_smul]
/-- Twisted multiplication law `(Uⁿ f)(Uᵐ g) = U^{n + m}(αₘ(f) g)` in `SemicrossedProduct`. -/
theorem monomial_mul_monomial (hφ : IsProperMap φ) (n m : ℕ) (f g : C₀(X, ℂ)) :
    monomial hφ n f * monomial hφ m g = monomial hφ (n + m) (shiftEndo hφ m f * g) := by
  simp_rw [monomial_def]; rw [← map_mul, SemicrossedL1.monomialL1_mul_monomialL1]
/-- Isometric norm formula `‖Uⁿ f‖ = ‖f‖`. -/
@[simp, grind =] theorem norm_monomial (hφ : IsProperMap φ) (n : ℕ) (f : C₀(X, ℂ)) :
    ‖monomial hφ n f‖ = ‖f‖ := by
  refine le_antisymm ((norm_ofL1_le hφ _).trans_eq (SemicrossedL1.norm_monomialL1 hφ n f)) ?_
  rw [← norm_atomicRep f]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ ?_
  have hsingle : (toCLM hφ (monomial hφ n f)) (lp.single 2 0 ξ) =
      lp.single 2 n (atomicRep X f ξ) := by
    rw [toCLM_monomial, monomialCLM_apply_single, zero_add, shiftEndo_zero]
  have hnorm := (toCLM hφ (monomial hφ n f)).le_opNorm (lp.single 2 0 ξ)
  rwa [hsingle, lp.norm_single (E := fun _ : ℕ ↦ BaseHilbert X) (p := 2) (by simp),
    lp.norm_single (E := fun _ : ℕ ↦ BaseHilbert X) (p := 2) (by simp), norm_toCLM] at hnorm

/-- Continuity of the monomial map `monomial hφ n : C₀(X, ℂ) → SemicrossedProduct X φ hφ`. -/
theorem continuous_monomial (hφ : IsProperMap φ) (n : ℕ) : Continuous (monomial hφ n) :=
  AddMonoidHomClass.continuous_of_bound
    (⟨⟨monomial hφ n, monomial_zero_right hφ n⟩, monomial_add hφ n⟩ :
      C₀(X, ℂ) →+ SemicrossedProduct X φ hφ) 1 fun f ↦ by
    simpa only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_mul] using (norm_monomial hφ n f).le
private lemma norm_toLp_le_norm_ofL1 (hφ : IsProperMap φ) (n : ℕ)
    (B : SemicrossedL1 X φ hφ) : ‖B.toLp n‖ ≤ 1 * ‖ofL1 hφ B‖ := by
  classical
  rw [one_mul, ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)]; intro x
  let ξ₀ : BaseHilbert X := lp.single 2 x (1 : ℂ)
  have hΨ₀ : ‖lp.single (E := fun _ : ℕ ↦ BaseHilbert X) 2 0 ξ₀‖ = 1 := by
    rw [lp.norm_single (E := fun _ : ℕ ↦ BaseHilbert X) (p := 2) (by simp)]
    simp [ξ₀, lp.norm_single (E := fun _ : X ↦ ℂ) (p := 2) (by simp)]
  calc ‖B.toLp n x‖ = ‖((toCLM hφ (ofL1 hφ B) (lp.single 2 0 ξ₀)) n) x‖ := by
        rw [toCLM_ofL1, orbitRep_apply_single]; simp [ξ₀, atomicRep_apply]
    _ ≤ ‖toCLM hφ (ofL1 hφ B) (lp.single (E := fun _ : ℕ ↦ BaseHilbert X) 2 0 ξ₀)‖ :=
        (lp.norm_apply_le_norm (by simp) _ x).trans (lp.norm_apply_le_norm (by simp) _ n)
    _ ≤ ‖ofL1 hφ B‖ := by
        simpa only [norm_toCLM, hΨ₀, mul_one] using ContinuousLinearMap.le_opNorm
          (toCLM hφ (ofL1 hφ B)) (lp.single (E := fun _ : ℕ ↦ BaseHilbert X) 2 0 ξ₀)
/-- Contractive `n`-th Fourier coefficient map `Eₙ : SemicrossedProduct X φ hφ →L[ℂ] C₀(X, ℂ)`. -/
def fourierCoeff (hφ : IsProperMap φ) (n : ℕ) : SemicrossedProduct X φ hφ →L[ℂ] C₀(X, ℂ) :=
  LinearMap.extendOfNorm
    (⟨⟨fun B ↦ B.toLp n, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ : SemicrossedL1 X φ hφ →ₗ[ℂ] C₀(X, ℂ))
    (LinearMap.ofClass (ofL1 hφ))
/-- Operator norm bound `‖fourierCoeff hφ n‖ ≤ 1`. -/
theorem opNorm_fourierCoeff_le (hφ : IsProperMap φ) (n : ℕ) : ‖fourierCoeff hφ n‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_ofL1 hφ) zero_le_one
    (fun B ↦ by dsimp only; exact norm_toLp_le_norm_ofL1 hφ n B)
/-- Contractivity `‖fourierCoeff hφ n A‖ ≤ ‖A‖`. -/
theorem norm_fourierCoeff_le (hφ : IsProperMap φ) (n : ℕ) (A : SemicrossedProduct X φ hφ) :
    ‖fourierCoeff hφ n A‖ ≤ ‖A‖ :=
  (LinearMap.norm_extendOfNorm_apply_le (denseRange_ofL1 hφ) 1
    (fun B ↦ by dsimp only; exact norm_toLp_le_norm_ofL1 hφ n B) A).trans_eq (one_mul _)
@[simp, grind =] theorem fourierCoeff_ofL1 (hφ : IsProperMap φ) (n : ℕ)
    (B : SemicrossedL1 X φ hφ) : fourierCoeff hφ n (ofL1 hφ B) = B.toLp n :=
  LinearMap.extendOfNorm_eq (denseRange_ofL1 hφ)
    ⟨1, fun B' ↦ by dsimp only; exact norm_toLp_le_norm_ofL1 hφ n B'⟩ B
theorem fourierCoeff_monomial (hφ : IsProperMap φ) (n m : ℕ) (f : C₀(X, ℂ)) :
    fourierCoeff hφ n (monomial hφ m f) = if n = m then f else 0 := by
  rw [monomial_def, fourierCoeff_ofL1, SemicrossedL1.toLp_monomialL1, lp.single_apply,
    Pi.single_apply]
@[simp, grind =] theorem fourierCoeff_monomial_self (hφ : IsProperMap φ) (n : ℕ) (f : C₀(X, ℂ)) :
    fourierCoeff hφ n (monomial hφ n f) = f := by simp [fourierCoeff_monomial]
theorem fourierCoeff_monomial_of_ne (hφ : IsProperMap φ) {n m : ℕ} (hnm : n ≠ m)
    (f : C₀(X, ℂ)) : fourierCoeff hφ n (monomial hφ m f) = 0 := by
  simp [fourierCoeff_monomial, hnm]
/-- Block matrix entry formula on `OrbitHilbert X` in terms of `fourierCoeff`. -/
theorem toCLM_apply_single (hφ : IsProperMap φ) (A : SemicrossedProduct X φ hφ)
    (j k : ℕ) (ξ : BaseHilbert X) : (toCLM hφ A (lp.single 2 k ξ)) j =
      if k ≤ j then atomicRep X (shiftEndo hφ k (fourierCoeff hφ (j - k) A)) ξ else 0 := by
  have hlhs_cont :
      Continuous fun C : SemicrossedProduct X φ hφ ↦ (toCLM hφ C (lp.single 2 k ξ)) j := by
    have h1 := ((lp.evalCLM ℂ (fun _ : ℕ ↦ BaseHilbert X) 2 j).comp
      ((ContinuousLinearMap.apply ℂ (OrbitHilbert X) (lp.single 2 k ξ)).comp (toCLM hφ))).continuous
    simpa only [Function.comp_def, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.apply_apply, lp.evalCLM_apply] using h1
  have hrhs_cont : Continuous fun C : SemicrossedProduct X φ hφ ↦
      if k ≤ j then atomicRep X (shiftEndo hφ k (fourierCoeff hφ (j - k) C)) ξ else 0 := by
    by_cases hkj : k ≤ j
    · simp only [hkj, ↓reduceIte]
      have hcont : Continuous (fun f : C₀(X, ℂ) ↦ atomicRep X (shiftEndo hφ k f) ξ) :=
        AddMonoidHomClass.continuous_of_bound (⟨⟨fun f ↦ atomicRep X (shiftEndo hφ k f) ξ,
          by simp⟩, fun _ _ ↦ by simp⟩ : C₀(X, ℂ) →+ BaseHilbert X) ‖ξ‖ fun f ↦
          (ContinuousLinearMap.le_opNorm _ _).trans <| by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left
              ((norm_atomicRep (shiftEndo hφ k f)).symm ▸ norm_shiftEndo_le hφ k f) (norm_nonneg _)
      exact hcont.comp (fourierCoeff hφ (j - k)).continuous
    · simp only [hkj, ↓reduceIte]; exact continuous_const
  exact congrFun ((denseRange_ofL1 hφ).equalizer hlhs_cont hrhs_cont <| funext fun B ↦ by
    simp only [Function.comp_apply, toCLM_ofL1, orbitRep_apply_single, fourierCoeff_ofL1]) A

/-- Elements of `SemicrossedProduct X φ hφ` are uniquely determined by their Fourier coefficients.
-/
@[ext] theorem ext (hφ : IsProperMap φ) {A B : SemicrossedProduct X φ hφ}
    (h : ∀ n : ℕ, fourierCoeff hφ n A = fourierCoeff hφ n B) : A = B := by
  suffices h0 : ∀ C : SemicrossedProduct X φ hφ, (∀ n, fourierCoeff hφ n C = 0) → C = 0 from
    sub_eq_zero.mp (h0 (A - B) fun n ↦ by rw [map_sub, h n, sub_self])
  intro C hC; apply toCLM_injective hφ; rw [map_zero]
  refine lp.ext_continuousLinearMap (p := (2 : ℝ≥0∞)) (by norm_num) fun k ↦ ?_
  refine ContinuousLinearMap.ext fun ξ ↦ lp.ext (funext fun j ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
    zero_apply, lp.coeFn_zero, Pi.zero_apply]
  rw [toCLM_apply_single]; simp [hC]

/-- Characterization of zero in `SemicrossedProduct X φ hφ` by vanishing Fourier coefficients. -/
theorem eq_zero_iff (hφ : IsProperMap φ) (A : SemicrossedProduct X φ hφ) :
    A = 0 ↔ ∀ n : ℕ, fourierCoeff hφ n A = 0 :=
  ⟨fun h n ↦ by rw [h, map_zero], fun h ↦ ext hφ fun n ↦ by simpa using h n⟩

end MonomialsAndFourier
end SemicrossedProduct

end Papers.arxiv_2301_04380
