module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Puchkin, Nikita Zhivotovskiy,
   "Exploring Local Norms in Exp-concave Statistical Learning", arXiv:2302.10726 (v2),
   https://arxiv.org/abs/2302.10726v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_2302_10726.Defs

import PaperLib.Probability.GenericChaining.UniformConvexity

/-!
# Covering Numbers of Local Seminorm Balls

This module formalizes the local seminorm covering number bound for Puchkin and Zhivotovskiy
(2023), *Exploring Local Norms in Exp-concave Statistical Learning* (`arXiv:2302.10726v2`,
COLT 2023), proved completely under standard Lean axioms:

* `LocalSeminormSpace` and `toLocalSeminormSpace`: pseudometric structure on $\mathbb{R}^d$
  induced by `(CFC.sqrt H).toEuclideanLin`, agreeing with `psdSeminorm H (u - v)` for PSD `H`.
* `hermitianPseudoInverse_cfc_sqrt`, `norm_toEuclideanLin_cfc_sqrt_mul_pseudoInverse_le`,
  `toEuclideanLin_cfc_sqrt_mul_pseudoInverse_apply_self`, `psdSeminorm_sub_add_pseudoInverse_le`:
  spectral square-root Moore–Penrose pseudoinverse identities $(\mathsf{H}^{1/2})^\dagger =
  (\mathsf{H}^\dagger)^{1/2}$ and orthogonal range-projection contraction.
* `exists_finset_cover_localBall`, `exists_finset_internalCover_of_subset_localBall`,
  `exists_finset_internalCover_localBall`, `coveringNumber_localBall_ne_top`,
  `coveringNumber_localBall_enat_le`, `coveringNumber_localBall_le`,
  `coveringNumber_subset_localBall_le`, `coveringNumber_image_le_of_subset_localBall`: external
  and internal covering bounds of size at most $(6r/u)^d$ for $\mathcal{W}[0, r]$.

## Source correspondence

* `main.tex`:
  -  (lines 519–525) and empirical $L_2$ transfer (lines 500–510):
    `exists_finset_cover_localBall`, `coveringNumber_localBall_le`,
    `coveringNumber_image_le_of_subset_localBall`.
  -  (lines 784–825): `hermitianPseudoInverse_cfc_sqrt`,
    `norm_toEuclideanLin_cfc_sqrt_mul_pseudoInverse_le`,
    `toEuclideanLin_cfc_sqrt_mul_pseudoInverse_apply_self`, `psdSeminorm_sub_add_pseudoInverse_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped ENNReal MatrixOrder NNReal

namespace Papers.arxiv_2302_10726

/-! ### 1. Pseudometric Space Induced by the Local Matrix Seminorm -/

section LocalSeminormSpace

variable {d : ℕ}

/-- Type synonym for `EuclideanSpace ℝ (Fin d)` equipped with the pseudometric induced by
`(CFC.sqrt H).toEuclideanLin`, whose distance equals `psdSeminorm H (u - v)` for PSD `H`. -/
@[nolint unusedArguments]
def LocalSeminormSpace (_ : Matrix (Fin d) (Fin d) ℝ) : Type := EuclideanSpace ℝ (Fin d)

/-- Canonical equivalence between `EuclideanSpace ℝ (Fin d)` and `LocalSeminormSpace H`. -/
def toLocalSeminormSpace (H : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) ≃ LocalSeminormSpace H := Equiv.refl _

/-- Definitional expansion of `toLocalSeminormSpace`. -/
theorem toLocalSeminormSpace_def (H : Matrix (Fin d) (Fin d) ℝ) :
    toLocalSeminormSpace H = Equiv.refl (EuclideanSpace ℝ (Fin d)) := rfl

/-- Forward evaluation of `toLocalSeminormSpace`. -/
theorem toLocalSeminormSpace_apply (H : Matrix (Fin d) (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    toLocalSeminormSpace H w = w := rfl

/-- Inverse evaluation of `toLocalSeminormSpace`. -/
theorem toLocalSeminormSpace_symm_apply (H : Matrix (Fin d) (Fin d) ℝ)
    (u : LocalSeminormSpace H) : (toLocalSeminormSpace H).symm u = u := rfl

/-- Additive commutative group structure on `LocalSeminormSpace H`. -/
noncomputable instance instAddCommGroupLocalSeminormSpace (H : Matrix (Fin d) (Fin d) ℝ) :
    AddCommGroup (LocalSeminormSpace H) :=
  inferInstanceAs (AddCommGroup (EuclideanSpace ℝ (Fin d)))

/-- Real module structure on `LocalSeminormSpace H`. -/
noncomputable instance instModuleRealLocalSeminormSpace (H : Matrix (Fin d) (Fin d) ℝ) :
    Module ℝ (LocalSeminormSpace H) :=
  inferInstanceAs (Module ℝ (EuclideanSpace ℝ (Fin d)))

/-- Pseudometric space structure on `LocalSeminormSpace H` pulled back along
`(CFC.sqrt H).toEuclideanLin`. -/
noncomputable instance instPseudoMetricSpaceLocalSeminormSpace (H : Matrix (Fin d) (Fin d) ℝ) :
    PseudoMetricSpace (LocalSeminormSpace H) :=
  PseudoMetricSpace.induced
    (fun u ↦ Matrix.toEuclideanLin (CFC.sqrt H) ((toLocalSeminormSpace H).symm u)) inferInstance

/-- For positive-semidefinite `H`, distance on `LocalSeminormSpace H` is `psdSeminorm H (u - v)`. -/
@[simp]
theorem dist_toLocalSeminormSpace {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (u v : EuclideanSpace ℝ (Fin d)) :
    dist (toLocalSeminormSpace H u) (toLocalSeminormSpace H v) = psdSeminorm H (u - v) := by
  change dist (Matrix.toEuclideanLin (CFC.sqrt H) u) (Matrix.toEuclideanLin (CFC.sqrt H) v) =
    psdSeminorm H (u - v)
  rw [dist_eq_norm, ← map_sub, psdSeminorm_eq_norm_cfc_sqrt hH]

/-- Coercion of `nndist` on `LocalSeminormSpace H` equals `psdSeminorm H (u - v)` for PSD `H`. -/
theorem coe_nndist_toLocalSeminormSpace {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (u v : EuclideanSpace ℝ (Fin d)) :
    (nndist (toLocalSeminormSpace H u) (toLocalSeminormSpace H v) : ℝ) = psdSeminorm H (u - v) := by
  rw [coe_nndist, dist_toLocalSeminormSpace hH]

/-- Extended distance on `LocalSeminormSpace H` equals `ENNReal.ofReal (psdSeminorm H (u - v))`. -/
theorem edist_toLocalSeminormSpace {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (u v : EuclideanSpace ℝ (Fin d)) :
    edist (toLocalSeminormSpace H u) (toLocalSeminormSpace H v) =
      ENNReal.ofReal (psdSeminorm H (u - v)) := by
  rw [edist_dist, dist_toLocalSeminormSpace hH]

end LocalSeminormSpace

/-! ### 2. Spectral Square-Root Pseudoinverse Projection Identities -/

section SpectralProjection

variable {d : ℕ}

private lemma isHermitian_cfc_sqrt {H : Matrix (Fin d) (Fin d) ℝ} : (CFC.sqrt H).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian

private lemma toEuclideanLin_mul_apply (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (A * B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- For positive-semidefinite `H`, the Moore–Penrose pseudoinverse commutes with `CFC.sqrt`:
`(CFC.sqrt H).hermitianPseudoInverse = CFC.sqrt H.hermitianPseudoInverse`. -/
theorem hermitianPseudoInverse_cfc_sqrt {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) :
    (CFC.sqrt H).hermitianPseudoInverse = CFC.sqrt H.hermitianPseudoInverse := by
  have hsa : IsSelfAdjoint H := hH.isHermitian.isSelfAdjoint
  have hfin := H.finite_real_spectrum
  rw [Matrix.cfc_sqrt_eq_cfc_real_sqrt (Matrix.posSemidef_hermitianPseudoInverse hH),
    Matrix.cfc_sqrt_eq_cfc_real_sqrt hH, Matrix.hermitianPseudoInverse_def,
    Matrix.hermitianPseudoInverse_def,
    ← cfc_comp' (fun x : ℝ ↦ x⁻¹) Real.sqrt H ((hfin.image Real.sqrt).continuousOn _)
      (hfin.continuousOn _) hsa,
    ← cfc_comp' Real.sqrt (fun x : ℝ ↦ x⁻¹) H ((hfin.image (fun x : ℝ ↦ x⁻¹)).continuousOn _)
      (hfin.continuousOn _) hsa]
  exact cfc_congr fun x _ ↦ (Real.sqrt_inv x).symm

/-- `(CFC.sqrt H) * (CFC.sqrt H).hermitianPseudoInverse` equals
`(CFC.sqrt H).hermitianRangeProj`. -/
theorem cfc_sqrt_mul_hermitianPseudoInverse_eq_rangeProj (H : Matrix (Fin d) (Fin d) ℝ) :
    CFC.sqrt H * (CFC.sqrt H).hermitianPseudoInverse = (CFC.sqrt H).hermitianRangeProj :=
  (Matrix.hermitianRangeProj_def (CFC.sqrt H)).symm

/-- `(CFC.sqrt H) * (CFC.sqrt H).hermitianPseudoInverse` acts as an orthogonal projection on
`EuclideanSpace ℝ (Fin d)`, hence does not increase Euclidean norms. -/
theorem norm_toEuclideanLin_cfc_sqrt_mul_pseudoInverse_le (H : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin (CFC.sqrt H * (CFC.sqrt H).hermitianPseudoInverse) x‖ ≤ ‖x‖ := by
  rw [cfc_sqrt_mul_hermitianPseudoInverse_eq_rangeProj, ← Matrix.toEuclideanCLM_apply]
  have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt H).hermitianRangeProj‖ ≤ 1 :=
    Matrix.opNorm_toEuclideanCLM_hermitianRangeProj_le_one isHermitian_cfc_sqrt
  exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt H).hermitianRangeProj).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg x) hop)

/-- `(CFC.sqrt H) * (CFC.sqrt H).hermitianPseudoInverse` fixes every vector in the range of
`(CFC.sqrt H).toEuclideanLin`. -/
theorem toEuclideanLin_cfc_sqrt_mul_pseudoInverse_apply_self (H : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (CFC.sqrt H * (CFC.sqrt H).hermitianPseudoInverse)
        (Matrix.toEuclideanLin (CFC.sqrt H) u) =
      Matrix.toEuclideanLin (CFC.sqrt H) u := by
  rw [cfc_sqrt_mul_hermitianPseudoInverse_eq_rangeProj]
  exact (Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff isHermitian_cfc_sqrt _).mpr
    ⟨u, rfl⟩

/-- **Spectral square-root pseudoinverse contraction identity**: for positive-semidefinite `H` and
any `w, wStar, a₁ ∈ ℝ^d`, setting `w₁ = wStar + (CFC.sqrt H)⁺ a₁` yields
`psdSeminorm H (w - w₁) ≤ ‖(CFC.sqrt H) (w - wStar) - a₁‖`. -/
theorem psdSeminorm_sub_add_pseudoInverse_le {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (w wStar a₁ : EuclideanSpace ℝ (Fin d)) :
    psdSeminorm H
        (w - (wStar + Matrix.toEuclideanLin (CFC.sqrt H).hermitianPseudoInverse a₁)) ≤
      ‖Matrix.toEuclideanLin (CFC.sqrt H) (w - wStar) - a₁‖ := by
  let S := CFC.sqrt H
  have hsub : w - (wStar + Matrix.toEuclideanLin S.hermitianPseudoInverse a₁) =
      (w - wStar) - Matrix.toEuclideanLin S.hermitianPseudoInverse a₁ :=
    sub_add_eq_sub_sub w wStar _
  rw [psdSeminorm_eq_norm_cfc_sqrt hH, hsub, map_sub,
    ← toEuclideanLin_mul_apply S S.hermitianPseudoInverse a₁]
  conv_lhs => rw [← toEuclideanLin_cfc_sqrt_mul_pseudoInverse_apply_self H (w - wStar)]
  rw [← map_sub]
  exact norm_toEuclideanLin_cfc_sqrt_mul_pseudoInverse_le H _

end SpectralProjection

/-! ### 3. Volumetric External and Internal Covers of `localBall W H wStar 0 r` -/

section CoveringBounds

variable {d : ℕ}

private theorem exists_finset_half_cover_localBall {W : Set (EuclideanSpace ℝ (Fin d))}
    {H : Matrix (Fin d) (Fin d) ℝ} {wStar : EuclideanSpace ℝ (Fin d)} {r u : ℝ}
    (hH : H.PosSemidef) (hr : 0 < r) (hu : 0 < u) (hur : u ≤ r) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
      (N.card : ℝ) ≤ (6 * r / u) ^ d ∧
      ∀ w ∈ localBall W H wStar 0 r, ∃ c ∈ N, psdSeminorm H (w - c) ≤ u / 2 := by
  classical
  have h2r : 0 < 2 * r := by positivity
  have hε0 : 0 < u / (2 * r) := div_pos hu h2r
  have hε1 : u / (2 * r) ≤ 1 := (div_le_one h2r).mpr (by linarith)
  obtain ⟨F, -, hF_cov, hF_card⟩ :=
    ProbabilityTheory.exists_finset_cover_euclideanClosedBall (ι := Fin d) hε0 hε1
  have hratio : 3 / (u / (2 * r)) = 6 * r / u := by field_simp [hr.ne', hu.ne']; ring
  rw [Fintype.card_fin, hratio] at hF_card
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun a₁ ↦
    wStar + Matrix.toEuclideanLin (CFC.sqrt H).hermitianPseudoInverse (r • a₁)
  refine ⟨F.image φ, (Nat.cast_le.mpr Finset.card_image_le).trans hF_card, fun w hw ↦ ?_⟩
  let a : EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanLin (CFC.sqrt H) (w - wStar)
  have ha_norm : ‖a‖ ≤ r := by
    rw [← psdSeminorm_eq_norm_cfc_sqrt hH]
    exact (mem_localBall_iff.mp hw).2.2
  have hmem_ball : r⁻¹ • a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr)]
    exact (mul_le_mul_of_nonneg_left ha_norm (inv_nonneg.mpr hr.le)).trans_eq
      (inv_mul_cancel₀ hr.ne')
  obtain ⟨a₁, ha₁F, ha₁_dist⟩ := hF_cov (r⁻¹ • a) hmem_ball
  refine ⟨φ a₁, Finset.mem_image_of_mem φ ha₁F, ?_⟩
  have hscale : a - r • a₁ = r • (r⁻¹ • a - a₁) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  calc
    psdSeminorm H (w - φ a₁)
      ≤ ‖a - r • a₁‖ := psdSeminorm_sub_add_pseudoInverse_le hH w wStar (r • a₁)
    _ = r * ‖r⁻¹ • a - a₁‖ := by rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    _ ≤ r * (u / (2 * r)) := mul_le_mul_of_nonneg_left ha₁_dist hr.le
    _ = u / 2 := by field_simp [hr.ne']

/-- **External finite cover of `localBall W H wStar 0 r`**: for positive-semidefinite `H`, `0 < r`,
and `u ∈ (0, r]`, there exists a finite set `N` of cardinality at most `(6 * r / u) ^ d` that
`u`-covers `localBall W H wStar 0 r` under `psdSeminorm H`. -/
theorem exists_finset_cover_localBall {W : Set (EuclideanSpace ℝ (Fin d))}
    {H : Matrix (Fin d) (Fin d) ℝ} {wStar : EuclideanSpace ℝ (Fin d)} {r u : ℝ}
    (hH : H.PosSemidef) (hr : 0 < r) (hu : 0 < u) (hur : u ≤ r) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
      (N.card : ℝ) ≤ (6 * r / u) ^ d ∧
      ∀ w ∈ localBall W H wStar 0 r, ∃ c ∈ N, psdSeminorm H (w - c) ≤ u := by
  obtain ⟨N, hN_card, hN_cov⟩ := exists_finset_half_cover_localBall hH hr hu hur
  exact ⟨N, hN_card, fun w hw ↦ let ⟨c, hcN, hwc⟩ := hN_cov w hw; ⟨c, hcN, hwc.trans (by linarith)⟩⟩

/-- Core `ℕ∞` covering-number bound for any subset `A ⊆ localBall W H wStar 0 r` inside
`LocalSeminormSpace H`. -/
theorem coveringNumber_subset_localBall_enat_le {W A : Set (EuclideanSpace ℝ (Fin d))}
    {H : Matrix (Fin d) (Fin d) ℝ} {wStar : EuclideanSpace ℝ (Fin d)} {r u : ℝ}
    (hH : H.PosSemidef) (hr : 0 < r) (hu : u ∈ Ioc 0 r) (hA : A ⊆ localBall W H wStar 0 r) :
    Metric.coveringNumber (Real.toNNReal u) (toLocalSeminormSpace H '' A) ≤
      (Nat.floor ((6 * r / u) ^ d) : ℕ∞) := by
  obtain ⟨hu0, hur⟩ := hu
  obtain ⟨N, hN_card, hN_cov⟩ := exists_finset_half_cover_localBall hH hr hu0 hur
  let N' : Finset (LocalSeminormSpace H) := N.map (toLocalSeminormSpace H).toEmbedding
  have hcov : Metric.IsCover (Real.toNNReal (u / 2)) (toLocalSeminormSpace H '' A)
      (N' : Set (LocalSeminormSpace H)) := by
    rintro _ ⟨w, hwA, rfl⟩
    obtain ⟨c, hcN, hwc⟩ := hN_cov w (hA hwA)
    refine ⟨toLocalSeminormSpace H c, Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hcN), ?_⟩
    change edist (toLocalSeminormSpace H w) (toLocalSeminormSpace H c) ≤ ↑(Real.toNNReal (u / 2))
    rw [edist_nndist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
      coe_nndist_toLocalSeminormSpace hH, Real.coe_toNNReal _ (by positivity)]
    exact hwc
  have htwo : 2 * Real.toNNReal (u / 2) = Real.toNNReal u := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ hu0.le]
    ring
  calc
    Metric.coveringNumber (Real.toNNReal u) (toLocalSeminormSpace H '' A)
      = Metric.coveringNumber (2 * Real.toNNReal (u / 2)) (toLocalSeminormSpace H '' A) := by
        rw [htwo]
    _ ≤ Metric.externalCoveringNumber (Real.toNNReal (u / 2)) (toLocalSeminormSpace H '' A) :=
        Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _
    _ ≤ (N' : Set (LocalSeminormSpace H)).encard := hcov.externalCoveringNumber_le_encard
    _ = (N.card : ℕ∞) := by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_map]
    _ ≤ (Nat.floor ((6 * r / u) ^ d) : ℕ∞) := Nat.cast_le.mpr (Nat.le_floor hN_card)

/-- Finiteness of `Metric.coveringNumber` for any `A ⊆ localBall W H wStar 0 r`. -/
theorem coveringNumber_subset_localBall_ne_top {W A : Set (EuclideanSpace ℝ (Fin d))}
    {H : Matrix (Fin d) (Fin d) ℝ} {wStar : EuclideanSpace ℝ (Fin d)} {r u : ℝ}
    (hH : H.PosSemidef) (hr : 0 < r) (hu : u ∈ Ioc 0 r) (hA : A ⊆ localBall W H wStar 0 r) :
    Metric.coveringNumber (Real.toNNReal u) (toLocalSeminormSpace H '' A) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (coveringNumber_subset_localBall_enat_le hH hr hu hA)

/-- Real-valued covering-number bound for any `A ⊆ localBall W H wStar 0 r`. -/
theorem coveringNumber_subset_localBall_le {W A : Set (EuclideanSpace ℝ (Fin d))}
    {H : Matrix (Fin d) (Fin d) ℝ} {wStar : EuclideanSpace ℝ (Fin d)} {r u : ℝ}
    (hH : H.PosSemidef) (hr : 0 < r) (hu : u ∈ Ioc 0 r) (hA : A ⊆ localBall W H wStar 0 r) :
    ((Metric.coveringNumber (Real.toNNReal u) (toLocalSeminormSpace H '' A)).toNat : ℝ) ≤
      (6 * r / u) ^ d := by
  have hnat := ENat.toNat_le_of_le_natCast (coveringNumber_subset_localBall_enat_le hH hr hu hA)
  have hpos : 0 ≤ (6 * r / u) ^ d := by obtain ⟨hu0, _⟩ := hu; positivity
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hpos)

/-- Finiteness of `Metric.coveringNumber` for `localBall W H wStar 0 r` in
`LocalSeminormSpace H`. -/
theorem coveringNumber_localBall_ne_top {W : Set (EuclideanSpace ℝ (Fin d))}
    {H : Matrix (Fin d) (Fin d) ℝ} {wStar : EuclideanSpace ℝ (Fin d)} {r u : ℝ}
    (hH : H.PosSemidef) (hr : 0 < r) (hu : u ∈ Ioc 0 r) :
    Metric.coveringNumber (Real.toNNReal u)
      (toLocalSeminormSpace H '' localBall W H wStar 0 r) ≠ ⊤ :=
  coveringNumber_subset_localBall_ne_top hH hr hu Subset.rfl

/-- Exact `ℕ∞` covering-number bound for `localBall W H wStar 0 r` in `LocalSeminormSpace H`. -/
theorem coveringNumber_localBall_enat_le {W : Set (EuclideanSpace ℝ (Fin d))}
    {H : Matrix (Fin d) (Fin d) ℝ} {wStar : EuclideanSpace ℝ (Fin d)} {r u : ℝ}
    (hH : H.PosSemidef) (hr : 0 < r) (hu : u ∈ Ioc 0 r) :
    Metric.coveringNumber (Real.toNNReal u)
        (toLocalSeminormSpace H '' localBall W H wStar 0 r) ≤
      (Nat.floor ((6 * r / u) ^ d) : ℕ∞) :=
  coveringNumber_subset_localBall_enat_le hH hr hu Subset.rfl

/-- **Internal metric covering-number bound for `localBall W H wStar 0 r`**: for
positive-semidefinite `H`, `0 < r`, and `u ∈ (0, r]`, the `u`-covering number of
`localBall W H wStar 0 r` in `LocalSeminormSpace H` is at most `(6 * r / u) ^ d`. -/
theorem coveringNumber_localBall_le {W : Set (EuclideanSpace ℝ (Fin d))}
    {H : Matrix (Fin d) (Fin d) ℝ} {wStar : EuclideanSpace ℝ (Fin d)} {r u : ℝ}
    (hH : H.PosSemidef) (hr : 0 < r) (hu : u ∈ Ioc 0 r) :
    ((Metric.coveringNumber (Real.toNNReal u)
        (toLocalSeminormSpace H '' localBall W H wStar 0 r)).toNat : ℝ) ≤
      (6 * r / u) ^ d :=
  coveringNumber_subset_localBall_le hH hr hu Subset.rfl

/-- **Internal finite cover of any subset `A ⊆ localBall W H wStar 0 r`**: there exists a finite
subset `N ⊆ A` of cardinality at most `(6 * r / u) ^ d` that `u`-covers `A` under
`psdSeminorm H`. -/
theorem exists_finset_internalCover_of_subset_localBall {W A : Set (EuclideanSpace ℝ (Fin d))}
    {H : Matrix (Fin d) (Fin d) ℝ} {wStar : EuclideanSpace ℝ (Fin d)} {r u : ℝ}
    (hH : H.PosSemidef) (hr : 0 < r) (hu : 0 < u) (hur : u ≤ r)
    (hA : A ⊆ localBall W H wStar 0 r) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
      (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ A ∧
      (N.card : ℝ) ≤ (6 * r / u) ^ d ∧
      ∀ w ∈ A, ∃ c ∈ N, psdSeminorm H (w - c) ≤ u := by
  classical
  have hne_top := coveringNumber_subset_localBall_ne_top hH hr ⟨hu, hur⟩ hA
  obtain ⟨C, hC_sub, hC_fin, hC_cov, hC_encard⟩ :=
    Metric.exists_set_encard_eq_coveringNumber hne_top
  let N' : Finset (LocalSeminormSpace H) := hC_fin.toFinset
  let N : Finset (EuclideanSpace ℝ (Fin d)) := N'.map (toLocalSeminormSpace H).symm.toEmbedding
  refine ⟨N, ?_, ?_, fun w hwA ↦ ?_⟩
  · intro x hx
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨y, hyN', rfl⟩
    rcases hC_sub (hC_fin.mem_toFinset.mp hyN') with ⟨z, hzA, rfl⟩
    rwa [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  · have henc : (N' : Set (LocalSeminormSpace H)).encard =
        Metric.coveringNumber (Real.toNNReal u) (toLocalSeminormSpace H '' A) := by
      simpa [N'] using hC_encard
    rw [Set.encard_coe_eq_coe_finsetCard] at henc
    have hcard : N.card =
        (Metric.coveringNumber (Real.toNNReal u) (toLocalSeminormSpace H '' A)).toNat := by
      simpa [N] using (show N'.card = _ by rw [← henc, ENat.toNat_natCast])
    rw [hcard]
    exact coveringNumber_subset_localBall_le hH hr ⟨hu, hur⟩ hA
  · obtain ⟨y, hyC, hwy⟩ := hC_cov ⟨w, hwA, rfl⟩
    let c : EuclideanSpace ℝ (Fin d) := (toLocalSeminormSpace H).symm y
    refine ⟨c, Finset.mem_map_of_mem _ (hC_fin.mem_toFinset.mpr hyC), ?_⟩
    have hwy' : edist (toLocalSeminormSpace H w) (toLocalSeminormSpace H c) ≤
        ↑(Real.toNNReal u) := by rw [Equiv.apply_symm_apply]; exact hwy
    rw [edist_nndist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
      coe_nndist_toLocalSeminormSpace hH, Real.coe_toNNReal _ hu.le] at hwy'
    exact hwy'

/-- **Internal finite cover of `localBall W H wStar 0 r`**. -/
theorem exists_finset_internalCover_localBall {W : Set (EuclideanSpace ℝ (Fin d))}
    {H : Matrix (Fin d) (Fin d) ℝ} {wStar : EuclideanSpace ℝ (Fin d)} {r u : ℝ}
    (hH : H.PosSemidef) (hr : 0 < r) (hu : 0 < u) (hur : u ≤ r) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
      (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ localBall W H wStar 0 r ∧
      (N.card : ℝ) ≤ (6 * r / u) ^ d ∧
      ∀ w ∈ localBall W H wStar 0 r, ∃ c ∈ N, psdSeminorm H (w - c) ≤ u :=
  exists_finset_internalCover_of_subset_localBall hH hr hu hur Subset.rfl

/-- **Lipschitz image covering-number transfer on `localBall W H wStar 0 r`**: if `g` is
`L`-Lipschitz on `A ⊆ localBall W H wStar 0 r` with respect to `psdSeminorm H`, then for every
`ε ∈ (0, L * r]`, `g '' A` has finite `ε`-covering number at most `(6 * L * r / ε) ^ d`. -/
theorem coveringNumber_image_le_of_subset_localBall {Y : Type*} [PseudoMetricSpace Y]
    {W A : Set (EuclideanSpace ℝ (Fin d))} {H : Matrix (Fin d) (Fin d) ℝ}
    {wStar : EuclideanSpace ℝ (Fin d)} {L r ε : ℝ} (g : EuclideanSpace ℝ (Fin d) → Y)
    (hH : H.PosSemidef) (hL : 0 < L) (hr : 0 < r) (hε : ε ∈ Ioc 0 (L * r))
    (hA : A ⊆ localBall W H wStar 0 r)
    (hlip : ∀ u ∈ A, ∀ v ∈ A, dist (g u) (g v) ≤ L * psdSeminorm H (u - v)) :
    Metric.coveringNumber (Real.toNNReal ε) (g '' A) ≠ ⊤ ∧
      ((Metric.coveringNumber (Real.toNNReal ε) (g '' A)).toNat : ℝ) ≤
        (6 * L * r / ε) ^ d := by
  classical
  obtain ⟨hε0, hεLr⟩ := hε
  obtain ⟨N, hNA, hN_card, hN_cov⟩ := exists_finset_internalCover_of_subset_localBall hH hr
    (div_pos hε0 hL) ((div_le_iff₀ hL).mpr (by linarith)) hA
  have hratio : 6 * r / (ε / L) = 6 * L * r / ε := by field_simp [hL.ne', hε0.ne']
  rw [hratio] at hN_card
  let C : Finset Y := N.image g
  have hC_sub : (C : Set Y) ⊆ g '' A := fun y hy ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨w, hwN, rfl⟩
    exact ⟨w, hNA hwN, rfl⟩
  have hC_cov : Metric.IsCover (Real.toNNReal ε) (g '' A) (C : Set Y) := by
    rintro _ ⟨w, hwA, rfl⟩
    obtain ⟨c, hcN, hwc⟩ := hN_cov w hwA
    refine ⟨g c, Finset.mem_coe.mpr (Finset.mem_image_of_mem g hcN), ?_⟩
    change edist (g w) (g c) ≤ ↑(Real.toNNReal ε)
    rw [edist_nndist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nndist,
      Real.coe_toNNReal _ hε0.le]
    exact (hlip w hwA c (hNA hcN)).trans
      ((mul_le_mul_of_nonneg_left hwc hL.le).trans_eq (mul_div_cancel₀ ε hL.ne'))
  have hcov_le : Metric.coveringNumber (Real.toNNReal ε) (g '' A) ≤ (N.card : ℕ∞) :=
    (hC_cov.coveringNumber_le_encard hC_sub).trans
      ((Set.encard_coe_eq_coe_finsetCard C).trans_le (Nat.cast_le.mpr Finset.card_image_le))
  exact ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcov_le,
    (Nat.cast_le.mpr (ENat.toNat_le_of_le_natCast hcov_le)).trans hN_card⟩

/-- Non-vacuity witness on a singular rank-one matrix in `ℝ²`: `localBall univ H 0 0 1` contains an
entire unbounded Euclidean line along `ker H`, yet has finite `LocalSeminormSpace H` covering
number bounded by `36` at scale `u = 1`. -/
theorem exists_singular_psd_localBall_covering_witness :
    ∃ H : Matrix (Fin 2) (Fin 2) ℝ,
      H.PosSemidef ∧ H.det = 0 ∧
      (∀ t : ℝ, WithLp.toLp 2 ![0, t] ∈ localBall univ H 0 0 1) ∧
      Metric.coveringNumber 1 (toLocalSeminormSpace H '' localBall univ H 0 0 1) ≠ ⊤ ∧
      ((Metric.coveringNumber 1
          (toLocalSeminormSpace H '' localBall univ H 0 0 1)).toNat : ℝ) ≤ 36 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  have hH : H.PosSemidef :=
    Matrix.PosSemidef.diagonal (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)
  have hdet : H.det = 0 := by simp [H, Matrix.det_diagonal]
  have hmem : ∀ t : ℝ, WithLp.toLp 2 ![0, t] ∈ localBall univ H 0 0 1 := fun t ↦ by
    refine ⟨ trivial, psdSeminorm_nonneg H _, ?_ ⟩
    have hsq : psdSeminormSq H (WithLp.toLp 2 ![0, t] - 0) = 0 := by
      simp [psdSeminormSq_apply, H, Fin.sum_univ_two]
    rw [psdSeminorm_apply, hsq, Real.sqrt_zero]
    norm_num
  have hu : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hto : Real.toNNReal 1 = (1 : ℝ≥0) := by ext; simp
  refine ⟨H, hH, hdet, hmem, ?_, ?_⟩
  · simpa [hto] using coveringNumber_localBall_ne_top (W := univ) (wStar := 0) hH zero_lt_one hu
  · have hle := coveringNumber_localBall_le (W := univ) (wStar := 0) hH zero_lt_one hu
    norm_num at hle
    simpa [hto] using hle

end CoveringBounds

end Papers.arxiv_2302_10726

end
