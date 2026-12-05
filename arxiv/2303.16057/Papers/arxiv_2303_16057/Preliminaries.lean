module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaimae Mezzat, Samir Kabbaj, Abdelkarim
   Bourouihia, "$K$-$b$-frames for Hilbert spaces and the $b$-adjoint operator",
   arXiv:2303.16057, https://arxiv.org/abs/2303.16057. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GeneralizedFrame.Defs
public import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
public import PaperLib.Analysis.InnerProductSpace.MoorePenrose

/-!
# Section 1 Preliminaries and the $b$-Dual Product

This module formalizes Section 1 (Preliminaries), the $b$-orthonormal Parseval identities from
Lemma 2.1, and the repaired characterization of $b$-orthonormal bases from Proposition 1.2 in
Chaimae Mezzat, Samir Kabbaj, and Abdelkarim Bourouihia, *"$K$-$b$-frames for Hilbert spaces and
the $b$-adjoint operator"* (`arXiv:2303.16057`), under standard Lean axioms.

Working over an arbitrary scalar field `𝕜` satisfying `[RCLike 𝕜]`, complete Hilbert spaces `H`
and `Z`, a normed space `B`, and an arbitrary index type `ι`, we establish:

1. Douglas's range-inclusion and factorization theorem (`douglas_factorization_tfae`) and basic
   properties of Hilbert-space adjoints (`opNorm_adjoint_eq`,
   `isClosed_range_iff_isClosed_range_adjoint`, `surjective_iff_exists_pos_le_norm_adjoint`).
2. Bounded bilinear maps `b : H →L[𝕜] B →L[𝕜] Z` (`exists_pos_norm_le_of_clm`, `mkBilinearCLM`,
   `bLinearSpan`) and the Riesz-represented $b$-dual product `bDual b z x : H` satisfying
   `⟪h, bDual b z x⟫_𝕜 = ⟪b h x, z⟫_𝕜`, together with sesquilinearity, operator-norm bounds, joint
   continuity, `HasSum` compatibility, and left/right non-degeneracy.
3. $b$-orthonormal families (`IsBOrthonormal`), $b$-bases (`IsBBasis`), $b$-orthonormal bases
   (`IsBOrthonormalBasis`), $b$-completeness (`IsBComplete`, `IsBCompleteOn`), Bessel's inequality
   and Parseval's identity (`IsBOrthonormal.tsum_norm_bDual_sq_le`,
   `IsBOrthonormalBasis.tsum_norm_sq_eq`, `IsBOrthonormalBasis.tsum_norm_bDual_sq`), the repaired
   completeness characterization (`isBOrthonormalBasis_iff_isBComplete_of_isBOrthonormal`), and
   the counterexample to the unrestricted converse (`exists_isBComplete_not_isBOrthonormalBasis`).

## Source correspondence

* Theorem 1.1 (`\label{douglas}`, `main.tex` lines 176–183): `douglas_factorization_tfae`.
* Theorem 1.2 (`\label{prop de T}`, `main.tex` lines 185–192): `opNorm_adjoint_eq`,
  `isClosed_range_iff_isClosed_range_adjoint`, `surjective_iff_exists_pos_le_norm_adjoint`.
* Bounded bilinear condition and Riesz representation (`\label{majo}`, `main.tex` lines 196–211):
  `exists_pos_norm_le_of_clm`, `mkBilinearCLM`, `bDual`, `existsUnique_inner_eq_bDual`.
* Proposition 1.1 (`\label{dualprod}`, `main.tex` lines 212–243): `bDual_sesquilinear_left`,
  `bDual_sesquilinear_right`, `norm_bDual_le`, `norm_bDual_le_of_bound`, `continuous_bDual`,
  `eq_zero_of_forall_bDual_eq_zero`, `eq_zero_of_forall_bDual_eq_zero_of_denseRange`,
  `eq_zero_of_forall_bDual_eq_zero_right`.
* Definitions 1.1–1.3 (`\label{complisdegen}`, `main.tex` lines 245–267) and Remark 1.1:
  `IsBOrthonormal`, `IsBBasis`, `IsBOrthonormalBasis`, `IsBComplete`, `IsBCompleteOn`,
  `isBComplete_iff_dense_bLinearSpan`.
* Proposition 1.2 (`main.tex` lines 279–282): `IsBOrthonormalBasis.isBComplete`,
  `IsBOrthonormal.isBOrthonormalBasis_of_isBComplete`,
  `isBOrthonormalBasis_iff_isBComplete_of_isBOrthonormal`,
  `exists_isBComplete_not_isBOrthonormalBasis`.
* Lemma 2.1 (`\label{lem}`, `main.tex` lines 491–506): `IsBOrthonormal.hasSum_norm_sq_eq`,
  `IsBOrthonormalBasis.tsum_norm_sq_eq`, `IsBOrthonormalBasis.tsum_norm_bDual_sq`.
-/

public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal ComplexConjugate lp

namespace Papers.arxiv_2303_16057

/-! ### Douglas factorization and Hilbert-space adjoint preliminaries -/

section Douglas

variable {𝕜 H H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- **Douglas's Range-Inclusion and Factorization Equivalence** with strictly positive Loewner
bound `c > 0`: for bounded operators `S : H₁ →L[𝕜] H` and `T : H₂ →L[𝕜] H` between complete Hilbert
spaces, range inclusion, Loewner majorization
`S ∘L S.adjoint ≤ ((c ^ 2 : ℝ) : 𝕜) • (T ∘L T.adjoint)` for some `c > 0`, and bounded right
factorization `S = T ∘L U` are equivalent. -/
theorem douglas_factorization_tfae (S : H₁ →L[𝕜] H) (T : H₂ →L[𝕜] H) :
    [LinearMap.range (S : H₁ →ₗ[𝕜] H) ≤ LinearMap.range (T : H₂ →ₗ[𝕜] H),
      ∃ c : ℝ, 0 < c ∧ S ∘L S.adjoint ≤ ((c ^ 2 : ℝ) : 𝕜) • (T ∘L T.adjoint),
      ∃ U : H₁ →L[𝕜] H₂, S = T ∘L U].TFAE := by
  tfae_have 1 ↔ 3 := (S.range_le_iff_exists_comp_eq T).trans (exists_congr fun _ ↦ eq_comm)
  tfae_have 2 → 3 := by
    rintro ⟨c, hc, hle⟩
    have hnorm : ∀ z : H, ‖S.adjoint z‖ ≤ c * ‖T.adjoint z‖ :=
      (forall_norm_le_iff_adjoint_comp_self_le S.adjoint T.adjoint hc.le).mpr
        (by simpa only [adjoint_adjoint] using hle)
    obtain ⟨C, hC, -⟩ := (forall_norm_le_iff_exists_comp_eq S.adjoint T.adjoint hc.le).mp hnorm
    refine ⟨C.adjoint, ?_⟩
    simpa only [adjoint_comp, adjoint_adjoint] using (congrArg adjoint hC).symm
  tfae_have 3 → 2 := by
    rintro ⟨U, rfl⟩
    let c : ℝ := max ‖U‖ 1
    have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hnorm : ∀ z : H, ‖(T ∘L U).adjoint z‖ ≤ c * ‖T.adjoint z‖ := fun z ↦ by
      calc ‖(T ∘L U).adjoint z‖ = ‖U.adjoint (T.adjoint z)‖ := by rw [adjoint_comp, comp_apply]
        _ ≤ ‖U.adjoint‖ * ‖T.adjoint z‖ := U.adjoint.le_opNorm _
        _ = ‖U‖ * ‖T.adjoint z‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ c * ‖T.adjoint z‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    refine ⟨c, hc, ?_⟩
    simpa only [adjoint_adjoint] using
      (forall_norm_le_iff_adjoint_comp_self_le (T ∘L U).adjoint T.adjoint hc.le).mp hnorm
  tfae_finish

end Douglas

section OperatorAdjoint

variable {𝕜 H Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [CompleteSpace Z]

/-- The Hilbert-space adjoint preserves the operator norm: `‖T.adjoint‖ = ‖T‖`. -/
theorem opNorm_adjoint_eq (T : H →L[𝕜] Z) : ‖T.adjoint‖ = ‖T‖ :=
  ContinuousLinearMap.adjoint.norm_map T

/-- A bounded linear operator between complete Hilbert spaces has closed range if and only if its
adjoint has closed range. -/
theorem isClosed_range_iff_isClosed_range_adjoint (T : H →L[𝕜] Z) :
    IsClosed (LinearMap.range (T : H →ₗ[𝕜] Z) : Set Z) ↔
      IsClosed (LinearMap.range (T.adjoint : Z →ₗ[𝕜] H) : Set H) :=
  (ContinuousLinearMap.isClosed_range_adjoint_iff T).symm

/-- A bounded linear operator `T : H →L[𝕜] Z` between complete Hilbert spaces is surjective if and
only if its adjoint `T.adjoint` is bounded below by a positive constant `c > 0`. -/
theorem surjective_iff_exists_pos_le_norm_adjoint (T : H →L[𝕜] Z) :
    Function.Surjective T ↔ ∃ c : ℝ, 0 < c ∧ ∀ z : Z, c * ‖z‖ ≤ ‖T.adjoint z‖ := by
  have hsurj_iff : Function.Surjective T ↔ (ContinuousLinearMap.id 𝕜 Z).range ≤ T.range :=
    ⟨fun hsurj z _ ↦ hsurj z, fun hle z ↦ hle ⟨z, rfl⟩⟩
  rw [hsurj_iff, (ContinuousLinearMap.id 𝕜 Z).range_le_iff_exists_adjoint_norm_le T]
  constructor
  · rintro ⟨c₀, -, hbound⟩
    let M : ℝ := max c₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨M⁻¹, inv_pos.mpr hM_pos, fun z ↦ (inv_mul_le_iff₀ hM_pos).mpr ?_⟩
    calc ‖z‖ = ‖(ContinuousLinearMap.id 𝕜 Z).adjoint z‖ := by rw [adjoint_id, id_apply]
      _ ≤ c₀ * ‖T.adjoint z‖ := hbound z
      _ ≤ M * ‖T.adjoint z‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · rintro ⟨c, hc, hbound⟩
    refine ⟨c⁻¹, inv_nonneg.mpr hc.le, fun z ↦ ?_⟩
    rw [adjoint_id, id_apply, le_inv_mul_iff₀ hc]
    exact hbound z

end OperatorAdjoint

/-! ### Bounded bilinear mappings and the Riesz-represented $b$-dual product -/

section BilinearCLM

variable {𝕜 H B Z ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Every continuous bilinear map `b : H →L[𝕜] B →L[𝕜] Z` satisfies a strictly positive norm bound
`‖b h x‖ ≤ M * ‖h‖ * ‖x‖` with `M > 0`. -/
theorem exists_pos_norm_le_of_clm (b : H →L[𝕜] B →L[𝕜] Z) :
    ∃ M : ℝ, 0 < M ∧ ∀ (h : H) (x : B), ‖b h x‖ ≤ M * ‖h‖ * ‖x‖ := by
  let M : ℝ := max ‖b‖ 1
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun h x ↦ (b.le_opNorm₂ h x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg h)) (norm_nonneg x)

/-- Constructs a continuous bilinear map `H →L[𝕜] B →L[𝕜] Z` from an algebraic bilinear map
`b₀ : H →ₗ[𝕜] B →ₗ[𝕜] Z` satisfying `‖b₀ h x‖ ≤ M * ‖h‖ * ‖x‖`. -/
def mkBilinearCLM (b₀ : H →ₗ[𝕜] B →ₗ[𝕜] Z) (M : ℝ)
    (hM : ∀ (h : H) (x : B), ‖b₀ h x‖ ≤ M * ‖h‖ * ‖x‖) : H →L[𝕜] B →L[𝕜] Z :=
  LinearMap.mkContinuous₂ b₀ M hM

@[simp, grind =] theorem mkBilinearCLM_apply (b₀ : H →ₗ[𝕜] B →ₗ[𝕜] Z) (M : ℝ)
    (hM : ∀ (h : H) (x : B), ‖b₀ h x‖ ≤ M * ‖h‖ * ‖x‖) (h : H) (x : B) :
    mkBilinearCLM b₀ M hM h x = b₀ h x := by rfl

/-- Operator-norm bound `‖mkBilinearCLM b₀ M hM‖ ≤ M` when `0 ≤ M`. -/
theorem opNorm_mkBilinearCLM_le (b₀ : H →ₗ[𝕜] B →ₗ[𝕜] Z) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ (h : H) (x : B), ‖b₀ h x‖ ≤ M * ‖h‖ * ‖x‖) :
    ‖mkBilinearCLM b₀ M hM‖ ≤ M := by
  exact LinearMap.mkContinuous₂_norm_le b₀ hM₀ hM

/-- The linear span in `Z` of all bilinear products `b h x` (`h : H`, `x : B`). -/
def bLinearSpan (b : H →L[𝕜] B →L[𝕜] Z) : Submodule 𝕜 Z :=
  Submodule.span 𝕜 {z : Z | ∃ (h : H) (x : B), b h x = z}

theorem bLinearSpan_def (b : H →L[𝕜] B →L[𝕜] Z) :
    bLinearSpan b = Submodule.span 𝕜 {z : Z | ∃ (h : H) (x : B), b h x = z} := by rfl

/-- Every value `b h x` belongs to `bLinearSpan b`. -/
theorem apply_mem_bLinearSpan (b : H →L[𝕜] B →L[𝕜] Z) (h : H) (x : B) :
    b h x ∈ bLinearSpan b := by exact Submodule.subset_span ⟨h, x, rfl⟩

/-- An indexed family `x : ι → B` is a **$b$-basis** for `Z` if every `z : Z` admits a unique
coefficient family `h : ι → H` such that `∑ i, b (h i) (x i) = z` unconditionally. -/
def IsBBasis (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) : Prop :=
  ∀ z : Z, ∃! h : ι → H, HasSum (fun i ↦ b (h i) (x i)) z

theorem isBBasis_def (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) :
    IsBBasis b x = ∀ z : Z, ∃! h : ι → H, HasSum (fun i ↦ b (h i) (x i)) z := by rfl

@[simp, grind =] theorem isBBasis_iff {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} :
    IsBBasis b x ↔ ∀ z : Z, ∃! h : ι → H, HasSum (fun i ↦ b (h i) (x i)) z := by rfl

end BilinearCLM

section BDual

variable {𝕜 H B Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [CompleteSpace Z]

/-- The **$b$-dual product** `⟨z / x⟩` in `H` associated with a bounded bilinear mapping
`b : H →L[𝕜] B →L[𝕜] Z`, defined as `(b.flip x).adjoint z` via the Hilbert-space Riesz
representation of `h ↦ ⟪b h x, z⟫_𝕜`. -/
def bDual (b : H →L[𝕜] B →L[𝕜] Z) (z : Z) (x : B) : H :=
  (b.flip x).adjoint z

theorem bDual_def (b : H →L[𝕜] B →L[𝕜] Z) (z : Z) (x : B) :
    bDual b z x = (b.flip x).adjoint z := by rfl

@[simp, grind =] theorem inner_bDual_right (b : H →L[𝕜] B →L[𝕜] Z) (h : H) (z : Z) (x : B) :
    ⟪h, bDual b z x⟫_𝕜 = ⟪b h x, z⟫_𝕜 := by
  rw [bDual_def, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.flip_apply]

@[simp, grind =] theorem inner_bDual_left (b : H →L[𝕜] B →L[𝕜] Z) (z : Z) (x : B) (h : H) :
    ⟪bDual b z x, h⟫_𝕜 = ⟪z, b h x⟫_𝕜 := by
  rw [bDual_def, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.flip_apply]

/-- Riesz uniqueness characterization of `bDual b z x` by inner products against all `h : H`. -/
theorem eq_bDual_iff_forall_inner_eq {b : H →L[𝕜] B →L[𝕜] Z} {z : Z} {x : B} {v : H} :
    v = bDual b z x ↔ ∀ h : H, ⟪h, v⟫_𝕜 = ⟪b h x, z⟫_𝕜 :=
  ⟨fun hv h ↦ by rw [hv, inner_bDual_right],
    fun hv ↦ ext_inner_left 𝕜 fun h ↦ by rw [hv h, inner_bDual_right]⟩

/-- Existence and uniqueness of the Riesz representative `v : H` satisfying
`⟪h, v⟫_𝕜 = ⟪b h x, z⟫_𝕜` for all `h : H`. -/
theorem existsUnique_inner_eq_bDual (b : H →L[𝕜] B →L[𝕜] Z) (z : Z) (x : B) :
    ∃! v : H, ∀ h : H, ⟪h, v⟫_𝕜 = ⟪b h x, z⟫_𝕜 :=
  ⟨bDual b z x, fun h ↦ inner_bDual_right b h z x, fun _ hv ↦ eq_bDual_iff_forall_inner_eq.mpr hv⟩

@[simp, grind =] theorem bDual_zero_left (b : H →L[𝕜] B →L[𝕜] Z) (x : B) : bDual b 0 x = 0 := by
  exact map_zero (b.flip x).adjoint

@[simp, grind =] theorem bDual_zero_right (b : H →L[𝕜] B →L[𝕜] Z) (z : Z) : bDual b z 0 = 0 := by
  simp [bDual_def]

@[simp, grind =] theorem bDual_add_left (b : H →L[𝕜] B →L[𝕜] Z) (z₁ z₂ : Z) (x : B) :
    bDual b (z₁ + z₂) x = bDual b z₁ x + bDual b z₂ x := by
  exact map_add (b.flip x).adjoint z₁ z₂

@[simp, grind =] theorem bDual_add_right (b : H →L[𝕜] B →L[𝕜] Z) (z : Z) (x₁ x₂ : B) :
    bDual b z (x₁ + x₂) = bDual b z x₁ + bDual b z x₂ := by
  rw [bDual_def, map_add, map_add, add_apply, ← bDual_def, ← bDual_def]

@[simp, grind =] theorem bDual_neg_left (b : H →L[𝕜] B →L[𝕜] Z) (z : Z) (x : B) :
    bDual b (-z) x = -bDual b z x := by exact map_neg (b.flip x).adjoint z

@[simp, grind =] theorem bDual_neg_right (b : H →L[𝕜] B →L[𝕜] Z) (z : Z) (x : B) :
    bDual b z (-x) = -bDual b z x := by rw [bDual_def, map_neg, map_neg, neg_apply, ← bDual_def]

@[simp, grind =] theorem bDual_sub_left (b : H →L[𝕜] B →L[𝕜] Z) (z₁ z₂ : Z) (x : B) :
    bDual b (z₁ - z₂) x = bDual b z₁ x - bDual b z₂ x := by
  exact map_sub (b.flip x).adjoint z₁ z₂

@[simp, grind =] theorem bDual_sub_right (b : H →L[𝕜] B →L[𝕜] Z) (z : Z) (x₁ x₂ : B) :
    bDual b z (x₁ - x₂) = bDual b z x₁ - bDual b z x₂ := by
  rw [bDual_def, map_sub, map_sub, sub_apply, ← bDual_def, ← bDual_def]

@[simp, grind =] theorem bDual_smul_left (b : H →L[𝕜] B →L[𝕜] Z) (c : 𝕜) (z : Z) (x : B) :
    bDual b (c • z) x = c • bDual b z x := by exact map_smul (b.flip x).adjoint c z

@[simp, grind =] theorem bDual_smul_right (b : H →L[𝕜] B →L[𝕜] Z) (c : 𝕜) (z : Z) (x : B) :
    bDual b z (c • x) = star c • bDual b z x := by
  rw [bDual_def, map_smul, ContinuousLinearMap.adjoint.map_smulₛₗ, smul_apply]; rfl

@[simp, grind =] theorem bDual_sum_left {α : Type*} (b : H →L[𝕜] B →L[𝕜] Z) (s : Finset α)
    (f : α → Z) (x : B) :
    bDual b (∑ a ∈ s, f a) x = ∑ a ∈ s, bDual b (f a) x := by
  exact map_sum (b.flip x).adjoint f s

private def bDualRightAddHom (b : H →L[𝕜] B →L[𝕜] Z) (z : Z) : B →+ H where
  toFun x := bDual b z x
  map_zero' := bDual_zero_right b z
  map_add' x₁ x₂ := bDual_add_right b z x₁ x₂

@[simp, grind =] theorem bDual_sum_right {α : Type*} (b : H →L[𝕜] B →L[𝕜] Z) (z : Z)
    (s : Finset α) (g : α → B) :
    bDual b z (∑ a ∈ s, g a) = ∑ a ∈ s, bDual b z (g a) := by
  exact map_sum (bDualRightAddHom b z) g s

/-! ### Properties of the $b$-dual product: sesquilinearity, continuity, and non-degeneracy -/

/-- Linearity of `bDual` in its first argument:
`bDual b (c • z₁ + z₂) x = c • bDual b z₁ x + bDual b z₂ x`. -/
theorem bDual_sesquilinear_left (b : H →L[𝕜] B →L[𝕜] Z) (c : 𝕜) (z₁ z₂ : Z) (x : B) :
    bDual b (c • z₁ + z₂) x = c • bDual b z₁ x + bDual b z₂ x := by
  rw [bDual_add_left, bDual_smul_left]

/-- Conjugate-linearity of `bDual` in its second argument:
`bDual b z (c • x₁ + x₂) = star c • bDual b z x₁ + bDual b z x₂`. -/
theorem bDual_sesquilinear_right (b : H →L[𝕜] B →L[𝕜] Z) (c : 𝕜) (z : Z) (x₁ x₂ : B) :
    bDual b z (c • x₁ + x₂) = star c • bDual b z x₁ + bDual b z x₂ := by
  rw [bDual_add_right, bDual_smul_right]

/-- Explicit norm bound `‖bDual b z x‖ ≤ M * ‖x‖ * ‖z‖` from any bilinear bound
`‖b h y‖ ≤ M * ‖h‖ * ‖y‖` with `0 ≤ M`. -/
theorem norm_bDual_le_of_bound {b : H →L[𝕜] B →L[𝕜] Z} {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ (h : H) (y : B), ‖b h y‖ ≤ M * ‖h‖ * ‖y‖) (z : Z) (x : B) :
    ‖bDual b z x‖ ≤ M * ‖x‖ * ‖z‖ := by
  have hflip : ‖b.flip x‖ ≤ M * ‖x‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM₀ (norm_nonneg x)) fun h ↦ by
      calc ‖b.flip x h‖ = ‖b h x‖ := rfl
        _ ≤ M * ‖h‖ * ‖x‖ := hM h x
        _ = M * ‖x‖ * ‖h‖ := by ring
  calc ‖bDual b z x‖ = ‖(b.flip x).adjoint z‖ := rfl
    _ ≤ ‖(b.flip x).adjoint‖ * ‖z‖ := (b.flip x).adjoint.le_opNorm z
    _ = ‖b.flip x‖ * ‖z‖ := by rw [opNorm_adjoint_eq]
    _ ≤ M * ‖x‖ * ‖z‖ := mul_le_mul_of_nonneg_right hflip (norm_nonneg z)

/-- Canonical operator-norm bound `‖bDual b z x‖ ≤ ‖b‖ * ‖x‖ * ‖z‖`. -/
theorem norm_bDual_le (b : H →L[𝕜] B →L[𝕜] Z) (z : Z) (x : B) :
    ‖bDual b z x‖ ≤ ‖b‖ * ‖x‖ * ‖z‖ :=
  norm_bDual_le_of_bound (norm_nonneg b) (fun h y ↦ b.le_opNorm₂ h y) z x

/-- Joint continuity of `bDual b : Z × B → H` for the product topology. -/
theorem continuous_bDual (b : H →L[𝕜] B →L[𝕜] Z) :
    Continuous (fun p : Z × B ↦ bDual b p.1 p.2) := by
  exact isBoundedBilinearMap_apply.continuous.comp
    (((ContinuousLinearMap.adjoint.continuous.comp b.flip.continuous).comp continuous_snd).prodMk
      continuous_fst)

/-- Continuity of `z ↦ bDual b z x` for fixed `x : B`. -/
theorem continuous_bDual_left (b : H →L[𝕜] B →L[𝕜] Z) (x : B) :
    Continuous (fun z : Z ↦ bDual b z x) := by exact (b.flip x).adjoint.continuous

/-- Continuity of `x ↦ bDual b z x` for fixed `z : Z`. -/
theorem continuous_bDual_right (b : H →L[𝕜] B →L[𝕜] Z) (z : Z) :
    Continuous (fun x : B ↦ bDual b z x) :=
  (continuous_bDual b).comp (continuous_const.prodMk continuous_id)

/-- Compatibility of `bDual` in its first argument with unconditional summation `HasSum`. -/
theorem HasSum.bDual_left {α : Type*} {f : α → Z} {z : Z} (hf : HasSum f z)
    (b : H →L[𝕜] B →L[𝕜] Z) (x : B) :
    HasSum (fun a ↦ bDual b (f a) x) (bDual b z x) := by exact (b.flip x).adjoint.hasSum hf

/-- Compatibility of `bDual` in its second argument with unconditional summation `HasSum`. -/
theorem HasSum.bDual_right {α : Type*} {g : α → B} {x : B} (hg : HasSum g x)
    (b : H →L[𝕜] B →L[𝕜] Z) (z : Z) :
    HasSum (fun a ↦ bDual b z (g a)) (bDual b z x) := by
  exact hg.map (bDualRightAddHom b z) (continuous_bDual_right b z)

/-- Left non-degeneracy of `bDual`: if `bLinearSpan b` is dense in `Z` and `bDual b z x = 0` for
every `x : B`, then `z = 0`. -/
theorem eq_zero_of_forall_bDual_eq_zero {b : H →L[𝕜] B →L[𝕜] Z}
    (hdense : Dense (bLinearSpan b : Set Z)) {z : Z} (hz : ∀ x : B, bDual b z x = 0) :
    z = 0 := by
  have hspan : ∀ w ∈ bLinearSpan b, ⟪w, z⟫_𝕜 = 0 := fun w hw ↦
    Submodule.span_induction
      (fun u ⟨h, x, hu⟩ ↦ by rw [← hu, ← inner_bDual_right, hz x, inner_zero_right])
      (inner_zero_left z) (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
      (fun c u _ hu ↦ by rw [inner_smul_left, hu, mul_zero]) hw
  have hclosed : IsClosed {w : Z | ⟪w, z⟫_𝕜 = 0} :=
    isClosed_singleton.preimage (continuous_id.inner continuous_const)
  have hcl := closure_minimal (fun w hw ↦ hspan w hw) hclosed
  rw [hdense.closure_eq] at hcl
  exact (inner_self_eq_zero (𝕜 := 𝕜)).mp (hcl (Set.mem_univ z))

/-- Left non-degeneracy of `bDual` when `(h, x) ↦ b h x` has dense range in `Z`. -/
theorem eq_zero_of_forall_bDual_eq_zero_of_denseRange {b : H →L[𝕜] B →L[𝕜] Z}
    (hdense : DenseRange (fun p : H × B ↦ b p.1 p.2)) {z : Z}
    (hz : ∀ x : B, bDual b z x = 0) :
    z = 0 := by
  refine eq_zero_of_forall_bDual_eq_zero (hdense.mono ?_) hz
  rintro _ ⟨⟨h, x⟩, rfl⟩
  exact apply_mem_bLinearSpan b h x

/-- Right non-degeneracy of `bDual`: if `H` is nontrivial, `b` satisfies a lower bound
`m * ‖h‖ * ‖y‖ ≤ ‖b h y‖` with `m > 0`, and `bDual b z x = 0` for all `z : Z`, then `x = 0`. -/
theorem eq_zero_of_forall_bDual_eq_zero_right [Nontrivial H] {b : H →L[𝕜] B →L[𝕜] Z}
    (hlow : ∃ m : ℝ, 0 < m ∧ ∀ (h : H) (y : B), m * ‖h‖ * ‖y‖ ≤ ‖b h y‖) {x : B}
    (hx : ∀ z : Z, bDual b z x = 0) :
    x = 0 := by
  obtain ⟨h, hh⟩ := exists_ne (0 : H)
  obtain ⟨m, hm, hbound⟩ := hlow
  have hbhx : b h x = 0 := (inner_self_eq_zero (𝕜 := 𝕜)).mp
    (by rw [← inner_bDual_right, hx (b h x), inner_zero_right])
  have hle : m * ‖h‖ * ‖x‖ ≤ 0 := by simpa [hbhx] using hbound h x
  have hmh_pos : 0 < m * ‖h‖ := mul_pos hm (norm_pos_iff.mpr hh)
  exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hmh_pos) (norm_nonneg x))

end BDual

/-! ### $b$-orthonormality, $b$-bases, $b$-completeness, and Parseval's identity -/

section BOrthonormalBasis

variable {𝕜 H B Z ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [CompleteSpace Z]

/-- An indexed family `x : ι → B` is **$b$-orthonormal** if `bDual b (b h (x i)) (x j)` equals `h`
for `i = j` and `0` for `i ≠ j`, for every `h : H`. -/
def IsBOrthonormal (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) : Prop := by
  classical
  exact ∀ (h : H) (i j : ι), bDual b (b h (x i)) (x j) = if i = j then h else 0

@[simp, grind =] theorem isBOrthonormal_iff [DecidableEq ι] {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} :
    IsBOrthonormal b x ↔
      ∀ (h : H) (i j : ι), bDual b (b h (x i)) (x j) = if i = j then h else 0 := by
  unfold IsBOrthonormal
  refine forall_congr' fun h ↦ forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  congr!

theorem isBOrthonormal_def [DecidableEq ι] (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) :
    IsBOrthonormal b x =
      (∀ (h : H) (i j : ι), bDual b (b h (x i)) (x j) = if i = j then h else 0) :=
  propext isBOrthonormal_iff

/-- Diagonal identity `bDual b (b h (x i)) (x i) = h` for a $b$-orthonormal family. -/
theorem IsBOrthonormal.bDual_self {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormal b x) (h : H) (i : ι) :
    bDual b (b h (x i)) (x i) = h := by
  classical simpa using isBOrthonormal_iff.mp hx h i i

/-- Off-diagonal vanishing `bDual b (b h (x i)) (x j) = 0` (`i ≠ j`) for a $b$-orthonormal
family. -/
theorem IsBOrthonormal.bDual_ne {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormal b x) (h : H) {i j : ι} (hij : i ≠ j) :
    bDual b (b h (x i)) (x j) = 0 := by
  classical simpa [hij] using isBOrthonormal_iff.mp hx h i j

/-- Inner-product orthogonality `⟪b h (x i), b g (x j)⟫_𝕜 = if i = j then ⟪h, g⟫_𝕜 else 0` for a
$b$-orthonormal family. -/
theorem IsBOrthonormal.inner_apply [DecidableEq ι] {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormal b x) (h g : H) (i j : ι) :
    ⟪b h (x i), b g (x j)⟫_𝕜 = if i = j then ⟪h, g⟫_𝕜 else 0 := by
  rw [← inner_bDual_left, isBOrthonormal_iff.mp hx h i j]
  split_ifs
  · rfl
  · exact inner_zero_left g

/-- Isometric embedding property `‖b h (x i)‖ = ‖h‖` at each index of a $b$-orthonormal family. -/
theorem IsBOrthonormal.norm_apply {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormal b x) (h : H) (i : ι) :
    ‖b h (x i)‖ = ‖h‖ := by
  have hsq : ‖b h (x i)‖ ^ 2 = ‖h‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← inner_bDual_left, hx.bDual_self h i,
      inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (b h (x i)), norm_nonneg h]

/-- Pythagorean norm identity for finite combinations `∑ i ∈ s, b (h i) (x i)` of a
$b$-orthonormal family. -/
theorem IsBOrthonormal.norm_sum_sq {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormal b x) (s : Finset ι) (h : ι → H) :
    ‖∑ i ∈ s, b (h i) (x i)‖ ^ 2 = ∑ i ∈ s, ‖h i‖ ^ 2 := by
  classical
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), sum_inner]
  simp_rw [inner_sum]
  have hdiag : ∀ i ∈ s, ∑ j ∈ s, ⟪b (h i) (x i), b (h j) (x j)⟫_𝕜 = ⟪h i, h i⟫_𝕜 := fun i hi ↦ by
    rw [Finset.sum_eq_single i]
    · rw [hx.inner_apply]; split_ifs with hii <;> [rfl; exact (hii rfl).elim]
    · intro j _ hji; rw [hx.inner_apply]; split_ifs with hij <;> [exact (hji hij.symm).elim; rfl]
    · intro hni; exact (hni hi).elim
  rw [Finset.sum_congr rfl hdiag, map_sum]
  simp_rw [inner_self_eq_norm_sq]

/-- An indexed family `x : ι → B` is a **$b$-orthonormal basis** for `Z` if it is both a $b$-basis
and $b$-orthonormal. -/
def IsBOrthonormalBasis (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) : Prop :=
  IsBBasis b x ∧ IsBOrthonormal b x

theorem isBOrthonormalBasis_def (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) :
    IsBOrthonormalBasis b x = (IsBBasis b x ∧ IsBOrthonormal b x) := by rfl

@[simp, grind =] theorem isBOrthonormalBasis_iff {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} :
    IsBOrthonormalBasis b x ↔ IsBBasis b x ∧ IsBOrthonormal b x := by rfl

theorem IsBOrthonormalBasis.isBBasis {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) : IsBBasis b x := by exact hx.1

theorem IsBOrthonormalBasis.isBOrthonormal {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) : IsBOrthonormal b x := by exact hx.2

/-- An indexed family `x : ι → B` is **$b$-complete** in `Z` if `bDual b z (x i) = 0` for all
`i : ι` forces `z = 0`. -/
def IsBComplete (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) : Prop :=
  ∀ z : Z, (∀ i : ι, bDual b z (x i) = 0) → z = 0

theorem isBComplete_def (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) :
    IsBComplete b x = ∀ z : Z, (∀ i : ι, bDual b z (x i) = 0) → z = 0 := by rfl

@[simp, grind =] theorem isBComplete_iff {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} :
    IsBComplete b x ↔ ∀ z : Z, (∀ i : ι, bDual b z (x i) = 0) → z = 0 := by rfl

/-- An indexed family `x : ι → B` is **$b$-complete on a submodule `W ≤ Z`** if every `z ∈ W`
satisfying `∀ i, bDual b z (x i) = 0` equals `0`. -/
def IsBCompleteOn (b : H →L[𝕜] B →L[𝕜] Z) (W : Submodule 𝕜 Z) (x : ι → B) : Prop :=
  ∀ ⦃z : Z⦄, z ∈ W → (∀ i : ι, bDual b z (x i) = 0) → z = 0

theorem isBCompleteOn_def (b : H →L[𝕜] B →L[𝕜] Z) (W : Submodule 𝕜 Z) (x : ι → B) :
    IsBCompleteOn b W x = ∀ ⦃z : Z⦄, z ∈ W → (∀ i : ι, bDual b z (x i) = 0) → z = 0 := by rfl

@[simp, grind =] theorem isBCompleteOn_iff {b : H →L[𝕜] B →L[𝕜] Z} {W : Submodule 𝕜 Z}
    {x : ι → B} :
    IsBCompleteOn b W x ↔ ∀ ⦃z : Z⦄, z ∈ W → (∀ i : ι, bDual b z (x i) = 0) → z = 0 := by rfl

/-- Subspace $b$-completeness on `⊤` coincides with global $b$-completeness. -/
theorem isBCompleteOn_top_iff {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} :
    IsBCompleteOn b ⊤ x ↔ IsBComplete b x := by
  simp only [isBCompleteOn_iff, isBComplete_iff, Submodule.mem_top, forall_true_left]

/-- When `Submodule.span 𝕜 (Set.range x)` is dense in `B`, `x` is $b$-complete in `Z` if and only
if `bLinearSpan b` is dense in `Z`. -/
theorem isBComplete_iff_dense_bLinearSpan {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : Dense (Submodule.span 𝕜 (Set.range x) : Set B)) :
    IsBComplete b x ↔ Dense (bLinearSpan b : Set Z) := by
  have hvanish : ∀ z : Z, (∀ i : ι, bDual b z (x i) = 0) ↔ ∀ y : B, bDual b z y = 0 := fun z ↦
    ⟨fun hz y ↦ by
      have hspan : ∀ u ∈ Submodule.span 𝕜 (Set.range x), bDual b z u = 0 := fun u hu ↦
        Submodule.span_induction (fun v ⟨i, hv⟩ ↦ hv ▸ hz i) (bDual_zero_right b z)
          (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [bDual_add_right, h₁, h₂, add_zero])
          (fun c u _ hu ↦ by rw [bDual_smul_right, hu, smul_zero]) hu
      have hcl := closure_minimal (fun u hu ↦ hspan u hu)
        (isClosed_singleton.preimage (continuous_bDual_right b z))
      rw [hx.closure_eq] at hcl
      exact hcl (Set.mem_univ y), fun hz i ↦ hz (x i)⟩
  constructor
  · intro hcomp
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro z hz
    refine hcomp z ((hvanish z).mpr fun y ↦ ext_inner_right 𝕜 fun h ↦ ?_)
    rw [inner_bDual_left, inner_zero_left]
    exact (Submodule.mem_orthogonal' (bLinearSpan b) z).mp hz (b h y) (apply_mem_bLinearSpan b h y)
  · exact fun hdense z hz ↦ eq_zero_of_forall_bDual_eq_zero hdense ((hvanish z).mp hz)

private lemma sum_norm_bDual_sq_le_of_isBOrthonormal {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormal b x) (z : Z) (s : Finset ι) :
    (∑ i ∈ s, ‖bDual b z (x i)‖ ^ 2) ≤ ‖z‖ ^ 2 := by
  classical
  let w : Z := ∑ i ∈ s, b (bDual b z (x i)) (x i)
  have horth : ⟪w, z - w⟫_𝕜 = 0 := by
    rw [inner_sub_right, sum_inner, sum_inner]
    have h1 : ∀ i ∈ s,
        ⟪b (bDual b z (x i)) (x i), z⟫_𝕜 = ⟪bDual b z (x i), bDual b z (x i)⟫_𝕜 :=
      fun i _ ↦ (inner_bDual_right b (bDual b z (x i)) z (x i)).symm
    have h2 : ∀ i ∈ s,
        ⟪b (bDual b z (x i)) (x i), w⟫_𝕜 = ⟪bDual b z (x i), bDual b z (x i)⟫_𝕜 := fun i hi ↦ by
      rw [← inner_bDual_right, bDual_sum_left]
      congr 1
      rw [Finset.sum_eq_single i]
      · exact hx.bDual_self _ i
      · exact fun j _ hji ↦ hx.bDual_ne _ hji
      · exact fun hni ↦ (hni hi).elim
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, sub_self]
  have hpyth : ‖z‖ ^ 2 = ‖w‖ ^ 2 + ‖z - w‖ ^ 2 := by
    have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero w (z - w) horth
    rw [add_sub_cancel] at hadd; simpa only [sq] using hadd
  rw [hx.norm_sum_sq s (fun i ↦ bDual b z (x i))] at hpyth
  linarith [sq_nonneg ‖z - w‖]

/-- **Bessel Summability.** For any $b$-orthonormal family `x : ι → B` and `z : Z`, the squared
norms `i ↦ ‖bDual b z (x i)‖ ^ 2` are summable. -/
theorem IsBOrthonormal.summable_norm_bDual_sq {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormal b x) (z : Z) :
    Summable (fun i ↦ ‖bDual b z (x i)‖ ^ 2) :=
  summable_of_sum_le (fun _ ↦ sq_nonneg _) (sum_norm_bDual_sq_le_of_isBOrthonormal hx z)

/-- **Bessel's Inequality** for a $b$-orthonormal family:
`(∑' i, ‖bDual b z (x i)‖ ^ 2) ≤ ‖z‖ ^ 2` for every `z : Z`. -/
theorem IsBOrthonormal.tsum_norm_bDual_sq_le {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormal b x) (z : Z) :
    (∑' i, ‖bDual b z (x i)‖ ^ 2) ≤ ‖z‖ ^ 2 :=
  (hx.summable_norm_bDual_sq z).tsum_le_of_sum_le (sum_norm_bDual_sq_le_of_isBOrthonormal hx z)

/-- If `x` is $b$-orthonormal and `∑ i, b (h i) (x i) = z`, then each coefficient is recovered by
the $b$-dual product: `h j = bDual b z (x j)`. -/
theorem IsBOrthonormal.eq_bDual_of_hasSum {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormal b x) {h : ι → H} {z : Z}
    (hsum : HasSum (fun i ↦ b (h i) (x i)) z) (j : ι) :
    h j = bDual b z (x j) := by
  have hsingle : HasSum (fun i ↦ bDual b (b (h i) (x i)) (x j)) (h j) := by
    rw [← hx.bDual_self (h j) j]
    exact hasSum_single j fun i hij ↦ hx.bDual_ne (h i) hij
  exact hsingle.unique (HasSum.bDual_left hsum b (x j))

/-- For a $b$-orthonormal family `x`, any unconditionally convergent expansion
`HasSum (fun i ↦ b (h i) (x i)) z` satisfies `HasSum (fun i ↦ ‖h i‖ ^ 2) (‖z‖ ^ 2)`. -/
theorem IsBOrthonormal.hasSum_norm_sq_eq {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormal b x) {h : ι → H} {z : Z}
    (hsum : HasSum (fun i ↦ b (h i) (x i)) z) :
    HasSum (fun i ↦ ‖h i‖ ^ 2) (‖z‖ ^ 2) :=
  (((continuous_norm.pow 2).tendsto z).comp hsum).congr fun s ↦ hx.norm_sum_sq s h

/-- **Parseval Coefficient Norm Identity** for a $b$-orthonormal basis: if
`HasSum (fun i ↦ b (h i) (x i)) z`, then `i ↦ ‖h i‖ ^ 2` is summable with sum `‖z‖ ^ 2`. -/
theorem IsBOrthonormalBasis.tsum_norm_sq_eq {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) {h : ι → H} {z : Z}
    (hsum : HasSum (fun i ↦ b (h i) (x i)) z) :
    Summable (fun i ↦ ‖h i‖ ^ 2) ∧ (∑' i, ‖h i‖ ^ 2) = ‖z‖ ^ 2 :=
  let hs := hx.isBOrthonormal.hasSum_norm_sq_eq hsum; ⟨hs.summable, hs.tsum_eq⟩

/-- Canonical $b$-Fourier expansion `z = ∑ i, b (bDual b z (x i)) (x i)` for a $b$-orthonormal
basis. -/
theorem IsBOrthonormalBasis.hasSum_bDual {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) (z : Z) :
    HasSum (fun i ↦ b (bDual b z (x i)) (x i)) z := by
  obtain ⟨h, hsum, -⟩ := hx.isBBasis z
  simpa only [← hx.isBOrthonormal.eq_bDual_of_hasSum hsum] using hsum

/-- Unconditional Parseval identity `HasSum (fun i ↦ ‖bDual b z (x i)‖ ^ 2) (‖z‖ ^ 2)` for a
$b$-orthonormal basis. -/
theorem IsBOrthonormalBasis.hasSum_norm_bDual_sq {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) (z : Z) :
    HasSum (fun i ↦ ‖bDual b z (x i)‖ ^ 2) (‖z‖ ^ 2) :=
  hx.isBOrthonormal.hasSum_norm_sq_eq (hx.hasSum_bDual z)

/-- **Parseval's Identity** `(∑' i, ‖bDual b z (x i)‖ ^ 2) = ‖z‖ ^ 2` for a $b$-orthonormal
basis. -/
theorem IsBOrthonormalBasis.tsum_norm_bDual_sq {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) (z : Z) :
    (∑' i, ‖bDual b z (x i)‖ ^ 2) = ‖z‖ ^ 2 :=
  (hx.hasSum_norm_bDual_sq z).tsum_eq

/-- Every $b$-orthonormal basis is $b$-complete. -/
theorem IsBOrthonormalBasis.isBComplete {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) : IsBComplete b x := fun z hz ↦ by
  have hsum := hx.hasSum_bDual z
  simp only [hz, map_zero, zero_apply] at hsum
  exact (hasSum_zero.unique hsum).symm

/-- Square-summable coefficients `Summable (fun i ↦ ‖h i‖ ^ 2)` yield an unconditionally summable
series `Summable (fun i ↦ b (h i) (x i))` in `Z` for any $b$-orthonormal family `x`. -/
theorem IsBOrthonormal.summable_of_summable_norm_sq {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormal b x) {h : ι → H} (hs : Summable (fun i ↦ ‖h i‖ ^ 2)) :
    Summable (fun i ↦ b (h i) (x i)) := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs_vanish⟩ := summable_iff_vanishing_norm.mp hs (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s, fun t hts ↦ (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_⟩
  rw [hx.norm_sum_sq t h]
  exact (Real.le_norm_self _).trans_lt (hs_vanish t hts)

/-- Every $b$-complete $b$-orthonormal family in a complete Hilbert space `Z` is a
$b$-orthonormal basis. -/
theorem IsBOrthonormal.isBOrthonormalBasis_of_isBComplete {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (horth : IsBOrthonormal b x) (hcomp : IsBComplete b x) :
    IsBOrthonormalBasis b x := by
  refine ⟨fun z ↦ ?_, horth⟩
  have hsum_w := (horth.summable_of_summable_norm_sq (horth.summable_norm_bDual_sq z)).hasSum
  have hzw : z - ∑' i, b (bDual b z (x i)) (x i) = 0 := hcomp _ fun j ↦ by
    rw [bDual_sub_left, ← horth.eq_bDual_of_hasSum hsum_w j, sub_self]
  rw [(sub_eq_zero.mp hzw).symm] at hsum_w
  exact ⟨fun i ↦ bDual b z (x i), hsum_w, fun h' hh' ↦ funext (horth.eq_bDual_of_hasSum hh')⟩

/-- Under $b$-orthonormality, being a $b$-orthonormal basis is equivalent to $b$-completeness. -/
theorem isBOrthonormalBasis_iff_isBComplete_of_isBOrthonormal {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (horth : IsBOrthonormal b x) :
    IsBOrthonormalBasis b x ↔ IsBComplete b x :=
  ⟨IsBOrthonormalBasis.isBComplete, horth.isBOrthonormalBasis_of_isBComplete⟩

end BOrthonormalBasis

/-- Explicit counterexample on `ℂ` showing that a $b$-complete sequence for a non-degenerate
surjective bilinear map need not be $b$-orthonormal and hence need not be a $b$-orthonormal
basis. -/
theorem exists_isBComplete_not_isBOrthonormalBasis :
    ∃ (b : ℂ →L[ℂ] ℂ →L[ℂ] ℂ) (x : ℕ → ℂ),
      Dense (bLinearSpan b : Set ℂ) ∧
        (∀ h y : ℂ, ‖h‖ * ‖y‖ = ‖b h y‖) ∧
        IsBComplete b x ∧ ¬ IsBOrthonormal b x ∧ ¬ IsBOrthonormalBasis b x := by
  let b : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.mul ℂ ℂ
  let x : ℕ → ℂ := fun n ↦ if n = 0 then 2 else 0
  have hspan : Dense (bLinearSpan b : Set ℂ) := by
    refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun z ↦ subset_closure ?_)
    have hb : b z 1 = z := by simp [b]
    exact hb ▸ apply_mem_bLinearSpan b z 1
  have hcomp : IsBComplete b x := fun z hz ↦ by
    have h0 : ⟪b z (x 0), z⟫_ℂ = 0 := by rw [← inner_bDual_right, hz 0, inner_zero_right]
    have hbx : b z (x 0) = (2 : ℂ) • z := by change z * 2 = (2 : ℂ) * z; ring
    rw [hbx, inner_smul_left] at h0
    have h2 : (starRingEnd ℂ) (2 : ℂ) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr (by norm_num)
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp ((mul_eq_zero.mp h0).resolve_left h2)
  have hnot_orth : ¬ IsBOrthonormal b x := fun horth ↦ by
    have h1 := horth.norm_apply (1 : ℂ) 0
    have hb1 : ‖b (1 : ℂ) (x 0)‖ = 2 := by simp [b, x]
    rw [hb1, norm_one] at h1; norm_num at h1
  exact ⟨b, x, hspan, fun h y ↦ (norm_mul h y).symm, hcomp, hnot_orth,
    fun hbasis ↦ hnot_orth hbasis.isBOrthonormal⟩

end Papers.arxiv_2303_16057
