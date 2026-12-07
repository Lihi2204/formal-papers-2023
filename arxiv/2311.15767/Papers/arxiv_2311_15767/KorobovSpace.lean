module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krieg, Peter Kritzer, "Homogeneous
   algorithms and solvable problems on cones", arXiv:2311.15767,
   https://arxiv.org/abs/2311.15767, DOI: https://doi.org/10.1016/j.jco.2024.101840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15767.DiagonalOperators
public import PaperLib.Analysis.Fourier.WeightedRKHS
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.KorobovCBC

/-!
# Weighted Korobov Hilbert Space and Pilot Projection (`sec:cone_simple` / Section 4.3.2)

Formalization of the weighted Korobov Hilbert space `KorobovSpace d α γ` on
`UnitAddTorus (Fin d)` as an abbreviation for
`UnitAddTorus.WeightedFourierSpace d (QMC.korobovWeight α γ)`, its standard point-evaluation
information `standardInfoKorobov`, orthonormal Hilbert bases, canonical embedding `korobovEmbedL2`
into `Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))`, `DiagonalOperatorData` connection, finite
pilot projection `korobovProj`, and pilot-sample cone `korobovCone` from Section 4.3.2
(`L1427-1465`) of David Krieg and Peter Kritzer, *Homogeneous algorithms and solvable problems
on cones* (`arXiv:2311.15767`).

## Main declarations

* `Papers.arxiv_2311_15767.KorobovSpace`,
  `Papers.arxiv_2311_15767.korobovPosFact`,
  `Papers.arxiv_2311_15767.korobovInvSummableFact`,
  `Papers.arxiv_2311_15767.standardInfoKorobov`.
* `Papers.arxiv_2311_15767.korobovHilbertBasis`,
  `Papers.arxiv_2311_15767.korobovBasis`,
  `Papers.arxiv_2311_15767.korobovL2Basis`,
  `Papers.arxiv_2311_15767.korobovEmbedL2`,
  `Papers.arxiv_2311_15767.korobovDiagonalData`.
* `Papers.arxiv_2311_15767.korobovPilotSet`,
  `Papers.arxiv_2311_15767.korobovProj`,
  `Papers.arxiv_2311_15767.korobovCone`.

## Source correspondence

* `Krieg_Kritzer_Accepted_Manuscript_2024.tex` (`arXiv:2311.15767`):
  - Section 4.3.2 (`L1431-1445`): `KorobovSpace`, `korobovPosFact`, `korobovInvSummableFact`,
    `standardInfoKorobov`.
  - Section 4.3.2 (`L1447-1465`): `korobovHilbertBasis`, `korobovL2Basis`, `korobovEmbedL2`,
    `korobovDiagonalData`, `korobovPilotSet`, `korobovProj`, `korobovCone`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2311_15767

noncomputable section

open scoped ENNReal Topology ComplexConjugate
open MeasureTheory

/-! ### 1. Cauchy-Schwarz and Korobov Weight Helpers -/

section Helpers

/-- Cauchy-Schwarz inequality for nonnegative square-summable real families over any index type. -/
theorem tsum_mul_le_sqrt_mul_sqrt {ι : Type*} {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ha2 : Summable fun i ↦ a i ^ 2) (hb2 : Summable fun i ↦ b i ^ 2) :
    Summable (fun i ↦ a i * b i) ∧
      ∑' i, a i * b i ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := by
  have hsum : Summable (fun i ↦ a i * b i) := by
    refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (ha i) (hb i)) (fun i ↦ ?_)
      ((ha2.add hb2).mul_left (1 / 2))
    linarith [two_mul_le_add_sq (a i) (b i)]
  refine ⟨hsum, hsum.tsum_le_of_sum_le fun s ↦ ?_⟩
  have hsq : (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑' i, a i ^ 2) * (∑' i, b i ^ 2) := by
    calc (∑ i ∈ s, a i * b i) ^ 2
        ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq s a b
      _ ≤ (∑' i, a i ^ 2) * (∑' i, b i ^ 2) :=
          mul_le_mul (ha2.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
            (hb2.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (tsum_nonneg fun _ ↦ sq_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (hb i)),
    Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _)] at hsqrt

/-- For `α ≥ 0` and weights `γ u ∈ (0, 1]`, the Korobov weight satisfies `1 ≤ r_{2α, γ}(k)`. -/
theorem korobovWeight_ge_one {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (hα : 0 ≤ α) (hγ : ∀ u, γ u ∈ Set.Ioc 0 1) (k : Fin d → ℤ) :
    1 ≤ QMC.korobovWeight α γ k := by
  rw [QMC.korobovWeight_def]
  have hγinv : 1 ≤ (γ (QMC.intVecSupport k))⁻¹ :=
    one_le_inv₀ (hγ _).1 |>.mpr (hγ _).2
  have hprod : 1 ≤ ∏ j ∈ QMC.intVecSupport k, |(k j : ℝ)| ^ (2 * α) := by
    refine Finset.one_le_prod₀ fun j hj ↦ ?_
    have hkj : k j ≠ 0 := QMC.mem_intVecSupport.mp hj
    have hk1 : (1 : ℝ) ≤ |(k j : ℝ)| := by exact_mod_cast Int.one_le_abs hkj
    exact Real.one_le_rpow hk1 (by linarith)
  exact one_le_mul_of_one_le_of_one_le hγinv hprod

/-- Product weights `u ↦ ∏ j ∈ u, γ₀ j` induced by coordinate weights `γ₀ j ∈ (0, 1]` satisfy
`u ↦ γ u ∈ (0, 1]` and `γ ∅ = 1`. -/
def prodKorobovWeights {d : ℕ} (γ₀ : Fin d → ℝ) (u : Finset (Fin d)) : ℝ :=
  ∏ j ∈ u, γ₀ j

theorem prodKorobovWeights_def {d : ℕ} (γ₀ : Fin d → ℝ) (u : Finset (Fin d)) :
    prodKorobovWeights γ₀ u = ∏ j ∈ u, γ₀ j := by
  rfl

@[simp]
theorem prodKorobovWeights_empty {d : ℕ} (γ₀ : Fin d → ℝ) :
    prodKorobovWeights γ₀ ∅ = 1 := by
  simp [prodKorobovWeights]

theorem prodKorobovWeights_mem_Ioc {d : ℕ} {γ₀ : Fin d → ℝ}
    (hγ₀ : ∀ j, γ₀ j ∈ Set.Ioc 0 1) (u : Finset (Fin d)) :
    prodKorobovWeights γ₀ u ∈ Set.Ioc 0 1 := by
  rw [prodKorobovWeights_def]
  exact ⟨Finset.prod_pos fun j _ ↦ (hγ₀ j).1,
    Finset.prod_le_one₀ (fun j _ ↦ (hγ₀ j).1.le) fun j _ ↦ (hγ₀ j).2⟩

end Helpers

/-! ### 2. Weighted Korobov Hilbert Space `KorobovSpace` (`L1431-1445`) -/

section KorobovSpaceDef

/-- Weighted Korobov Hilbert space `ℋ(r_{2α, γ})` of 1-periodic functions on `[0, 1]^d` with
Fourier coefficients `f̂(k)` satisfying `∑_k r_{2α, γ}(k) ‖f̂(k)‖² < ∞` (`L1431-1435`), defined as
`UnitAddTorus.WeightedFourierSpace d (QMC.korobovWeight α γ)`. -/
abbrev KorobovSpace (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ) : Type :=
  UnitAddTorus.WeightedFourierSpace d (QMC.korobovWeight α γ)

/-- Helper constructing the positivity `Fact` required by `UnitAddTorus.WeightedFourierSpace`
from `∀ u, 0 < γ u` (kept as a `theorem`, not an `instance`, to avoid orphan instances). -/
theorem korobovPosFact {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (hγ : ∀ u, 0 < γ u) : Fact (∀ k, 0 < QMC.korobovWeight α γ k) :=
  ⟨QMC.korobovWeight_pos hγ⟩

/-- Helper constructing the inverse-weight summability `Fact` required by the RKHS and `L²`
embedding API of `UnitAddTorus.WeightedFourierSpace` from `1 / 2 < α` and `∀ u, 0 < γ u`
(kept as a `theorem`, not an `instance`, to avoid orphan instances). -/
theorem korobovInvSummableFact {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ u, 0 < γ u) :
    Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹) :=
  ⟨QMC.summable_korobovWeight_inv hα hγ⟩

end KorobovSpaceDef

/-! ### 3. Standard Point-Evaluation Information (`L1435-1445`) -/

section StandardInfo

/-- Standard point-evaluation information class `Λ^{std}` on `KorobovSpace d α γ`. -/
def standardInfoKorobov (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    Set (KorobovSpace d α γ → ℂ) :=
  Set.range fun x : UnitAddTorus (Fin d) ↦
    (RKHS.eval (KorobovSpace d α γ) x : KorobovSpace d α γ → ℂ)

theorem standardInfoKorobov_def (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    standardInfoKorobov d α γ =
      Set.range fun x : UnitAddTorus (Fin d) ↦
        (RKHS.eval (KorobovSpace d α γ) x : KorobovSpace d α γ → ℂ) := by
  rfl

theorem standardInfoKorobov_nonempty (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    (standardInfoKorobov d α γ).Nonempty :=
  ⟨RKHS.eval (KorobovSpace d α γ) 0, ⟨0, rfl⟩⟩

theorem standardInfoKorobov_isLinear (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    ∀ L ∈ standardInfoKorobov d α γ, IsLinearMap ℂ L := by
  rintro L ⟨x, rfl⟩
  exact (RKHS.eval (KorobovSpace d α γ) x).toLinearMap.isLinear

theorem eval_mem_standardInfoKorobov (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)]
    (x : UnitAddTorus (Fin d)) :
    (RKHS.eval (KorobovSpace d α γ) x : KorobovSpace d α γ → ℂ) ∈
      standardInfoKorobov d α γ :=
  ⟨x, rfl⟩

end StandardInfo

/-! ### 4. Orthonormal Bases, Compact `L²` Embedding, and `DiagonalOperatorData` (`L1447-1465`) -/

section EmbeddingAndDiagonal

private noncomputable abbrev torusHaarMeasure (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle

private lemma torusHaarMeasure_eq_volume (d : ℕ) :
    torusHaarMeasure d = (volume : Measure (UnitAddTorus (Fin d))) := by
  change Measure.pi (fun _ : Fin d ↦ AddCircle.haarAddCircle) =
    Measure.pi (fun _ : Fin d ↦ (volume : Measure UnitAddCircle))
  congr 1; funext _
  rw [AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)), ENNReal.ofReal_one, one_smul]

private lemma measurePreserving_id_volume_to_haar (d : ℕ) :
    MeasurePreserving (id : UnitAddTorus (Fin d) → UnitAddTorus (Fin d))
      (volume : Measure (UnitAddTorus (Fin d))) (torusHaarMeasure d) :=
  ⟨measurable_id, by rw [Measure.map_id, torusHaarMeasure_eq_volume]⟩

private lemma measurePreserving_id_haar_to_volume (d : ℕ) :
    MeasurePreserving (id : UnitAddTorus (Fin d) → UnitAddTorus (Fin d))
      (torusHaarMeasure d) (volume : Measure (UnitAddTorus (Fin d))) :=
  ⟨measurable_id, by rw [Measure.map_id, torusHaarMeasure_eq_volume]⟩

private noncomputable def torusL2Equiv (d : ℕ) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) ≃ₗᵢ[ℂ] Lp ℂ 2 (torusHaarMeasure d) where
  toLinearMap := Lp.compMeasurePreservingₗ ℂ id (measurePreserving_id_haar_to_volume d)
  invFun := Lp.compMeasurePreserving id (measurePreserving_id_volume_to_haar d)
  left_inv g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving id (measurePreserving_id_haar_to_volume d) g)
        (measurePreserving_id_volume_to_haar d),
      (measurePreserving_id_volume_to_haar d).quasiMeasurePreserving.ae
        (Lp.coeFn_compMeasurePreserving g (measurePreserving_id_haar_to_volume d))] with x h1 h2
    change (Lp.compMeasurePreserving id (measurePreserving_id_volume_to_haar d)
      (Lp.compMeasurePreserving id (measurePreserving_id_haar_to_volume d) g)) x = g x
    rw [h1, Function.comp_apply, h2, Function.comp_apply, id_eq, id_eq]
  right_inv g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving id (measurePreserving_id_volume_to_haar d) g)
        (measurePreserving_id_haar_to_volume d),
      (measurePreserving_id_haar_to_volume d).quasiMeasurePreserving.ae
        (Lp.coeFn_compMeasurePreserving g (measurePreserving_id_volume_to_haar d))] with x h1 h2
    change (Lp.compMeasurePreserving id (measurePreserving_id_haar_to_volume d)
      (Lp.compMeasurePreserving id (measurePreserving_id_volume_to_haar d) g)) x = g x
    rw [h1, Function.comp_apply, h2, Function.comp_apply, id_eq, id_eq]
  norm_map' g := Lp.norm_compMeasurePreserving g (measurePreserving_id_haar_to_volume d)

/-- Orthonormal Hilbert basis of `KorobovSpace d α γ` indexed by `Fin d → ℤ`. -/
def korobovHilbertBasis (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)] :
    HilbertBasis (Fin d → ℤ) ℂ (KorobovSpace d α γ) :=
  HilbertBasis.ofRepr UnitAddTorus.WeightedFourierSpace.toLpEquiv

/-- Orthonormal basis vector `u_k` in `KorobovSpace d α γ` (`u_k(x) = r(k)⁻¹/² e^{2π i k · x}`). -/
def korobovBasis (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)] (k : Fin d → ℤ) :
    KorobovSpace d α γ :=
  korobovHilbertBasis d α γ k

theorem korobovBasis_def (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)] (k : Fin d → ℤ) :
    korobovBasis d α γ k = korobovHilbertBasis d α γ k := by
  rfl

@[simp]
theorem korobovHilbertBasis_apply (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)] (k : Fin d → ℤ) :
    korobovHilbertBasis d α γ k = korobovBasis d α γ k := by
  rfl

@[simp]
theorem korobovHilbertBasis_repr_apply (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    (f : KorobovSpace d α γ) (k : Fin d → ℤ) :
    (korobovHilbertBasis d α γ).repr f k =
      ((Real.sqrt (QMC.korobovWeight α γ k) : ℝ) : ℂ) * f.coeff k := by
  dsimp only [korobovHilbertBasis, HilbertBasis.ofRepr]
  exact UnitAddTorus.WeightedFourierSpace.toLpEquiv_apply f k

@[simp]
theorem korobovBasis_coeff (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)] (k j : Fin d → ℤ) :
    (korobovBasis d α γ k).coeff j =
      if j = k then (((Real.sqrt (QMC.korobovWeight α γ k))⁻¹ : ℝ) : ℂ) else 0 := by
  classical
  have h : UnitAddTorus.WeightedFourierSpace.toLpEquiv (korobovBasis d α γ k) =
      lp.single 2 k (1 : ℂ) := by
    rw [korobovBasis_def]
    exact (korobovHilbertBasis d α γ).repr_self k
  have hj := congrArg (fun u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 ↦
    ((UnitAddTorus.WeightedFourierSpace.toLpEquiv
      (d := d) (r := QMC.korobovWeight α γ)).symm u).coeff j) h
  rw [UnitAddTorus.WeightedFourierSpace.toLpEquiv.symm_apply_apply] at hj
  rw [hj, UnitAddTorus.WeightedFourierSpace.toLpEquiv_symm_coeff, lp.single_apply,
    Pi.single_apply]
  split_ifs with hjk
  · subst hjk; simp
  · simp

theorem korobovBasis_eq_smul_fourierMode (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)] (k : Fin d → ℤ) :
    korobovBasis d α γ k =
      (((Real.sqrt (QMC.korobovWeight α γ k))⁻¹ : ℝ) : ℂ) •
        UnitAddTorus.WeightedFourierSpace.fourierMode k := by
  ext j
  rw [korobovBasis_coeff, UnitAddTorus.WeightedFourierSpace.coeff_smul,
    UnitAddTorus.WeightedFourierSpace.coeff_fourierMode]
  split_ifs <;> simp

/-- Orthonormal Fourier Hilbert basis `mFourierBasis` transported to the canonical global `volume`
measure on `UnitAddTorus (Fin d)`. -/
def korobovL2Basis (d : ℕ) :
    HilbertBasis (Fin d → ℤ) ℂ (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :=
  HilbertBasis.ofRepr ((torusL2Equiv d).trans UnitAddTorus.mFourierBasis.repr)

@[simp]
theorem korobovL2Basis_apply (d : ℕ) (k : Fin d → ℤ) :
    korobovL2Basis d k =
      ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
        (UnitAddTorus.mFourier k) := by
  let g : Lp ℂ 2 (torusHaarMeasure d) := UnitAddTorus.mFourierLp 2 k
  have hg : (g : UnitAddTorus (Fin d) → ℂ) =ᵐ[torusHaarMeasure d] UnitAddTorus.mFourier k :=
    UnitAddTorus.coeFn_mFourierLp 2 k
  have h0 : UnitAddTorus.mFourierBasis k = g := by
    rw [UnitAddTorus.coe_mFourierBasis]
  have h1 : korobovL2Basis d k = (torusL2Equiv d).symm (UnitAddTorus.mFourierBasis k) := by
    dsimp only [korobovL2Basis]
    rfl
  rw [h1, h0]
  apply Lp.ext
  have hmp := measurePreserving_id_volume_to_haar d
  have hcoe : (torusL2Equiv d).symm g = Lp.compMeasurePreserving id hmp g := by
    rfl
  rw [hcoe]
  filter_upwards [Lp.coeFn_compMeasurePreserving g hmp,
    hmp.quasiMeasurePreserving.ae hg,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (volume : Measure (UnitAddTorus (Fin d)))
      (UnitAddTorus.mFourier k)] with x ha hb hc
  rw [ha, Function.comp_apply, hb, id_eq, hc]

/-- Canonical compact embedding `S : KorobovSpace d α γ →L[ℂ] Lp ℂ 2 volume` (`L1447`). -/
def korobovEmbedL2 (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    KorobovSpace d α γ →L[ℂ] Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  UnitAddTorus.WeightedFourierSpace.toL2

theorem korobovEmbedL2_def (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    korobovEmbedL2 d α γ =
      UnitAddTorus.WeightedFourierSpace.toL2
        (d := d) (r := QMC.korobovWeight α γ) := by
  rfl

theorem korobovEmbedL2_apply (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)]
    (f : KorobovSpace d α γ) :
    korobovEmbedL2 d α γ f = UnitAddTorus.WeightedFourierSpace.toL2 f := by
  rfl

theorem korobovEmbedL2_fourierMode (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] (k : Fin d → ℤ) :
    korobovEmbedL2 d α γ
        (UnitAddTorus.WeightedFourierSpace.fourierMode (d := d)
          (r := QMC.korobovWeight α γ) k) =
      korobovL2Basis d k := by
  rw [korobovEmbedL2_apply, korobovL2Basis_apply]
  apply Lp.ext
  filter_upwards [UnitAddTorus.WeightedFourierSpace.toL2_eq_ae_evalFun
      (UnitAddTorus.WeightedFourierSpace.fourierMode (d := d)
        (r := QMC.korobovWeight α γ) k),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (volume : Measure (UnitAddTorus (Fin d)))
      (UnitAddTorus.mFourier k)] with x hx hy
  rw [hx, hy]
  change UnitAddTorus.WeightedFourierSpace.evalFun
      (UnitAddTorus.WeightedFourierSpace.fourierMode (d := d)
        (r := QMC.korobovWeight α γ) k) x =
    UnitAddTorus.mFourier k x
  rw [← UnitAddTorus.WeightedFourierSpace.coe_eq_evalFun,
    UnitAddTorus.WeightedFourierSpace.fourierMode_apply]

@[simp]
theorem korobovL2Basis_repr_korobovEmbedL2 (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)]
    (f : KorobovSpace d α γ) (k : Fin d → ℤ) :
    (korobovL2Basis d).repr (korobovEmbedL2 d α γ f) k = f.coeff k := by
  rw [(korobovL2Basis d).repr_apply_apply, ← korobovEmbedL2_fourierMode d α γ k,
    korobovEmbedL2_apply, korobovEmbedL2_apply]
  exact UnitAddTorus.WeightedFourierSpace.inner_toL2_fourierMode k f

theorem korobovEmbedL2_norm_sq (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)]
    (f : KorobovSpace d α γ) :
    ‖korobovEmbedL2 d α γ f‖ ^ 2 = ∑' k : Fin d → ℤ, ‖f.coeff k‖ ^ 2 :=
  UnitAddTorus.WeightedFourierSpace.norm_toL2_sq_eq_tsum f

theorem korobovEmbedL2_norm_le {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ u, γ u ∈ Set.Ioc 0 1) (f : KorobovSpace d α γ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    ‖korobovEmbedL2 d α γ f‖ ≤ ‖f‖ := by
  have hsq : ‖korobovEmbedL2 d α γ f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [korobovEmbedL2_norm_sq, UnitAddTorus.WeightedFourierSpace.norm_sq_eq_tsum]
    refine (UnitAddTorus.WeightedFourierSpace.summable_norm_coeff_sq f).tsum_le_tsum
      (fun k ↦ ?_) f.summable_weighted_sq
    exact le_mul_of_one_le_left (sq_nonneg _) (korobovWeight_ge_one (by linarith) hγ k)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem korobovEmbedL2_korobovBasis (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)]
    (k : Fin d → ℤ) :
    korobovEmbedL2 d α γ (korobovBasis d α γ k) =
      (((Real.sqrt (QMC.korobovWeight α γ k))⁻¹ : ℝ) : ℂ) • korobovL2Basis d k := by
  rw [korobovBasis_eq_smul_fourierMode, map_smul, korobovEmbedL2_fourierMode]

theorem korobovEmbedL2_korobovHilbertBasis (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)]
    (k : Fin d → ℤ) :
    korobovEmbedL2 d α γ (korobovHilbertBasis d α γ k) =
      (((Real.sqrt (QMC.korobovWeight α γ k))⁻¹ : ℝ) : ℂ) • korobovL2Basis d k := by
  rw [korobovHilbertBasis_apply]
  exact korobovEmbedL2_korobovBasis d α γ k

/-- Diagonal operator setup (`L1447-1450`) connecting `KorobovSpace d α γ` and
`Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))` via `korobovEmbedL2` and singular values
`σ k = (QMC.korobovWeight α γ k)⁻¹/²`. -/
def korobovDiagonalData (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ)
    [hr : Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    DiagonalOperatorData ℂ (I := Fin d → ℤ) (ℱ := KorobovSpace d α γ)
      (𝒢 := Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :=
  diagonalOperatorDataOfHilbert (korobovHilbertBasis d α γ) (korobovL2Basis d)
    (fun k ↦ (Real.sqrt (QMC.korobovWeight α γ k))⁻¹)
    (fun k ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hr.out k)))
    (korobovEmbedL2 d α γ)
    (korobovEmbedL2_korobovHilbertBasis d α γ)

@[simp]
theorem korobovDiagonalData_S (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    (korobovDiagonalData d α γ).S = korobovEmbedL2 d α γ := by
  dsimp only [korobovDiagonalData]
  exact diagonalOperatorDataOfHilbert_S _ _ _ _ _ _

/-- Finite pilot frequency set `𝒜_{d, M} = {k ∈ ℤ^d | r_{2α, γ}(k) ≤ M}` (`L1452-1455`). -/
def korobovPilotSet (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ) (M : ℝ) : Finset (Fin d → ℤ) :=
  QMC.korobovFreqSet α γ M

theorem korobovPilotSet_def (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ) (M : ℝ) :
    korobovPilotSet d α γ M = QMC.korobovFreqSet α γ M := by
  rfl

@[simp]
theorem mem_korobovPilotSet {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (hα : 0 < α) (hγ : ∀ u, 0 < γ u) {M : ℝ} {k : Fin d → ℤ} :
    k ∈ korobovPilotSet d α γ M ↔ QMC.korobovWeight α γ k ≤ M :=
  QMC.mem_korobovFreqSet hα hγ

theorem korobovPilotSet_nonempty {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (hα : 0 < α) (hγ : ∀ u, 0 < γ u) (hγ0 : γ ∅ = 1) {M : ℝ} (hM : 1 ≤ M) :
    (korobovPilotSet d α γ M).Nonempty := by
  refine ⟨0, (mem_korobovPilotSet hα hγ).mpr ?_⟩
  simpa [hγ0] using hM

/-- Pilot frequency projection `T : KorobovSpace d α γ →L[ℂ] KorobovSpace d α γ` onto
`𝒜_{d, M}` (`L1465`). -/
def korobovProj (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ) (M : ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)] :
    KorobovSpace d α γ →L[ℂ] KorobovSpace d α γ :=
  UnitAddTorus.WeightedFourierSpace.freqProj (korobovPilotSet d α γ M)

theorem T_korobov_def (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ) (M : ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)] :
    korobovProj d α γ M =
      UnitAddTorus.WeightedFourierSpace.freqProj (korobovPilotSet d α γ M) := by
  rfl

@[simp]
theorem T_korobov_coeff (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ) (M : ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    (f : KorobovSpace d α γ) (k : Fin d → ℤ) :
    (korobovProj d α γ M f).coeff k =
      if k ∈ korobovPilotSet d α γ M then f.coeff k else 0 :=
  UnitAddTorus.WeightedFourierSpace.coeff_freqProj (korobovPilotSet d α γ M) f k

theorem T_korobov_apply (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ) (M : ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)] (f : KorobovSpace d α γ) :
    korobovProj d α γ M f =
      ∑ k ∈ korobovPilotSet d α γ M,
        f.coeff k • UnitAddTorus.WeightedFourierSpace.fourierMode k :=
  UnitAddTorus.WeightedFourierSpace.freqProj_eq_sum_fourierMode (korobovPilotSet d α γ M) f

theorem T_korobov_eq_hilbert_proj (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ) (M : ℝ)
    [hr : Fact (∀ k, 0 < QMC.korobovWeight α γ k)] :
    korobovProj d α γ M =
      (korobovHilbertBasis d α γ).toUnconditionalSchauderBasis.proj
        (korobovPilotSet d α γ M) := by
  classical
  ext1 f; ext k
  rw [T_korobov_coeff, GeneralSchauderBasis.proj_apply]
  simp only [UnitAddTorus.WeightedFourierSpace.coeff_sum,
    UnitAddTorus.WeightedFourierSpace.coeff_smul,
    HilbertBasis.toUnconditionalSchauderBasis_coord, innerSL_apply_apply,
    HilbertBasis.toUnconditionalSchauderBasis_basis]
  simp_rw [← (korobovHilbertBasis d α γ).repr_apply_apply, korobovHilbertBasis_repr_apply,
    korobovHilbertBasis_apply, korobovBasis_coeff]
  by_cases hk : k ∈ korobovPilotSet d α γ M
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, Finset.sum_eq_single k]
    · simp only [↓reduceIte]
      have hne : (Real.sqrt (QMC.korobovWeight α γ k) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hr.out k)).ne'
      rw [Complex.ofReal_inv]
      field_simp [hne]
    · intro j _ hjk
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjk, mul_zero]
    · intro h; exact absurd hk h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    exact (Finset.sum_eq_zero fun j hj ↦ by
      have hne : k ≠ j := fun h ↦ hk (h ▸ hj)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]).symm

theorem T_korobov_eq_basisProj (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ) (M : ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    (korobovDiagonalData d α γ).basisProj (korobovPilotSet d α γ M) = korobovProj d α γ M := by
  dsimp only [korobovDiagonalData]
  rw [diagonalOperatorDataOfHilbert_basisProj, ← T_korobov_eq_hilbert_proj]

/-- Pilot-sample cone `𝒞_t = { f ∈ ℋ(r_{2α, γ}) | ‖f‖_ℱ ≤ t * ‖T f‖_ℱ }` (`L1459-1464`). -/
def korobovCone (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ) (M t : ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)] :
    Set (KorobovSpace d α γ) :=
  inflationCone (korobovProj d α γ M) t

theorem korobovCone_def (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ) (M t : ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)] :
    korobovCone d α γ M t = inflationCone (korobovProj d α γ M) t := by
  rfl

@[simp]
theorem mem_korobovCone_iff (d : ℕ) (α : ℝ) (γ : Finset (Fin d) → ℝ) (M t : ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)] (f : KorobovSpace d α γ) :
    f ∈ korobovCone d α γ M t ↔ ‖f‖ ≤ t * ‖korobovProj d α γ M f‖ :=
  mem_inflationCone_iff

end EmbeddingAndDiagonal

end

end Papers.arxiv_2311_15767
