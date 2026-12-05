module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rossen Nenov, Dang-Khoa Nguyen, Peter
   Balazs, Radu Ioan Bot, "Accelerated Griffin-Lim algorithm: A fast and provably converging
   numerical method for phase retrieval", arXiv:2306.12504, https://arxiv.org/abs/2306.12504.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Phase Retrieval Setup and Algorithms

Canonical spaces, sets, projections, objective functions, and iterative phase retrieval algorithms
from Nenov, Nguyen, Balazs, and Bot (`arXiv:2306.12504`, Sections 2, 3, 5, and 6).

## Main declarations

- **Complex-to-real isometric identification**: `complexToRealIso`, `complexToRealIso_apply`,
  `complexToRealIso_symm_apply`, `complexToRealIso_symm_apply_re`,
  `complexToRealIso_symm_apply_im`, `inner_complexToRealIso`, `norm_complexToRealIso`,
  `dist_complexToRealIso`.
- **Canonical subspaces, magnitude sets, and operators**: `coeffSubspace`, `realCoeffSubspace`,
  `magSet`, `realMagSet`, `nonregSet`, `realNonregSet`, `absVec`, `sVec`, `signalObj`, `objFun`,
  `realObjFun`, `regObjFun`, `projC1`, `realProjC1`, `projC2Set`, `projC2`, `realProjC2`.
- **Topological and objective identities**: `isClosed_coeffSubspace`,
  `isClosed_realCoeffSubspace`, `isClosed_magSet`, `isCompact_magSet`, `nonempty_magSet_iff`,
  `nonempty_magSet`, `isClosed_realMagSet`, `isCompact_realMagSet`, `nonempty_realMagSet`,
  `projC1_mem`, `projC2_mem`, `realProjC2_mem`, `realObjFun_complexToRealIso`.
- **Phase retrieval algorithms**: `glaSeq`, `glaOutput`, `fglaSeq`, `fglaC`, `fglaT`, `fglaOutput`,
  `fglaDelta`, `aglaSeq`, `aglaC`, `aglaT`, `aglaD`, `aglaStepDiff`, `aglaDelta`, `aglaOutput`,
  `reflectMap`, `raarSeq`, `raarOutput`, `dmSeq`, `dmOutput`, `ssnr`, together with subspace
  invariance (`aglaT_mem_coeffSubspace`, `aglaD_mem_coeffSubspace`,
  `aglaC_mem_coeffSubspace_succ`, `fglaT_mem_coeffSubspace`, `fglaC_mem_coeffSubspace_succ`) and
  step-difference identities (`agla_c_sub_t_succ`, `agla_d_sub_t_succ`, `agla_c_sub_d_succ`).
- **Benchmark witness**: `witnessMap`, `witnessMap_injective`, `projC1_witnessMap_sample`.

## Source correspondence

- Section 2 (`\eqref{GOAL}`, `\eqref{obj}`, `\eqref{def:PC2}`): `coeffSubspace`, `magSet`,
  `nonregSet`, `absVec`, `sVec`, `signalObj`, `objFun`, `projC1`, `projC2Set`, `projC2`.
- Section 3: `glaSeq`, `glaOutput`,
  `fglaSeq`, `fglaC`, `fglaT`, `fglaOutput`, `aglaSeq`, `aglaC`, `aglaT`, `aglaD`, `aglaDelta`,
  `aglaOutput`.
- Section 5 (`\eqref{C2alg}`, `\eqref{i ct}`, `\eqref{i cd}`, `\eqref{i td}`):
  `complexToRealIso`, `realCoeffSubspace`, `realMagSet`, `realNonregSet`, `realObjFun`,
  `regObjFun`, `realProjC1`, `realProjC2`.
- Section 6 (`\label{alg:RAAR}`, `\mathrm{SSNR}`): `reflectMap`, `raarSeq`,
  `raarOutput`, `dmSeq`, `dmOutput`, `ssnr`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2306_12504

/-! ### Complex-to-real isometric identification -/

section ComplexToReal

/-- Real linear isometric equivalence identifying `EuclideanSpace ℂ (Fin M)` with
`EuclideanSpace ℝ (Fin M ⊕ Fin M)` by splitting each coordinate into its real (`Sum.inl`) and
imaginary (`Sum.inr`) components. -/
noncomputable def complexToRealIso (M : ℕ) :
    EuclideanSpace ℂ (Fin M) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin M ⊕ Fin M) where
  toFun c := TauCeti.complexToRealEuclidean (Fin M) c.ofLp
  invFun y := WithLp.toLp 2 ((TauCeti.complexToRealEuclidean (Fin M)).symm y)
  left_inv c := by
    ext i
    simp [TauCeti.complexToRealEuclidean_symm_apply]
  right_inv y := by
    ext j
    rcases j with i | i <;> simp
  map_add' c₁ c₂ := by
    ext j
    rcases j with i | i <;> simp
  map_smul' r c := by
    ext j
    rcases j with i | i <;> simp
  norm_map' c := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq]
    change ⟪TauCeti.complexToRealEuclidean (Fin M) c.ofLp,
        TauCeti.complexToRealEuclidean (Fin M) c.ofLp⟫_ℝ = ‖c‖ ^ 2
    rw [TauCeti.inner_complexToRealEuclidean, dotProduct_comm,
      ← EuclideanSpace.inner_eq_star_dotProduct]
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) c

/-- Definitional unfolding of `complexToRealIso` on a complex vector. -/
theorem complexToRealIso_def (M : ℕ) (c : EuclideanSpace ℂ (Fin M)) :
    complexToRealIso M c = TauCeti.complexToRealEuclidean (Fin M) c.ofLp := rfl

/-- Coordinate evaluation of `complexToRealIso`. -/
@[simp, grind =]
theorem complexToRealIso_apply (M : ℕ) (c : EuclideanSpace ℂ (Fin M)) (k : Fin M ⊕ Fin M) :
    complexToRealIso M c k = Sum.elim (fun i ↦ (c i).re) (fun i ↦ (c i).im) k := by
  simp [complexToRealIso_def]

/-- Coordinate evaluation of `(complexToRealIso M).symm`. -/
theorem complexToRealIso_symm_apply (M : ℕ) (y : EuclideanSpace ℝ (Fin M ⊕ Fin M)) (i : Fin M) :
    (complexToRealIso M).symm y i = (y (Sum.inl i) : ℂ) + (y (Sum.inr i) : ℂ) * Complex.I :=
  TauCeti.complexToRealEuclidean_symm_apply (Fin M) y i

/-- Real part of the `i`-th coordinate of `(complexToRealIso M).symm y`. -/
@[simp]
theorem complexToRealIso_symm_apply_re (M : ℕ) (y : EuclideanSpace ℝ (Fin M ⊕ Fin M))
    (i : Fin M) : ((complexToRealIso M).symm y i).re = y (Sum.inl i) := by
  simp [complexToRealIso_symm_apply]

/-- Imaginary part of the `i`-th coordinate of `(complexToRealIso M).symm y`. -/
@[simp]
theorem complexToRealIso_symm_apply_im (M : ℕ) (y : EuclideanSpace ℝ (Fin M ⊕ Fin M))
    (i : Fin M) : ((complexToRealIso M).symm y i).im = y (Sum.inr i) := by
  simp [complexToRealIso_symm_apply]

/-- The real Euclidean inner product under `complexToRealIso` equals the real part of the
complex Hermitian inner product. -/
theorem inner_complexToRealIso (M : ℕ) (z w : EuclideanSpace ℂ (Fin M)) :
    ⟪complexToRealIso M z, complexToRealIso M w⟫_ℝ = (⟪z, w⟫_ℂ).re := by
  rw [complexToRealIso_def, complexToRealIso_def, TauCeti.inner_complexToRealEuclidean,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- `complexToRealIso` preserves the Euclidean norm. -/
theorem norm_complexToRealIso (M : ℕ) (c : EuclideanSpace ℂ (Fin M)) :
    ‖complexToRealIso M c‖ = ‖c‖ :=
  (complexToRealIso M).norm_map c

/-- `complexToRealIso` preserves the Euclidean distance. -/
theorem dist_complexToRealIso (M : ℕ) (c₁ c₂ : EuclideanSpace ℂ (Fin M)) :
    dist (complexToRealIso M c₁) (complexToRealIso M c₂) = dist c₁ c₂ :=
  (complexToRealIso M).isometry.dist_eq c₁ c₂

/-- `complexToRealIso` intertwines real scalar multiplication on `EuclideanSpace ℂ (Fin M)`. -/
theorem complexToRealIso_real_smul (M : ℕ) (r : ℝ) (c : EuclideanSpace ℂ (Fin M)) :
    complexToRealIso M ((r : ℂ) • c) = r • complexToRealIso M c := by
  ext j
  rcases j with i | i <;> simp

/-- Squared norm of a coordinate of `(complexToRealIso M).symm y`. -/
theorem norm_sq_complexToRealIso_symm_apply (M : ℕ) (y : EuclideanSpace ℝ (Fin M ⊕ Fin M))
    (i : Fin M) :
    ‖(complexToRealIso M).symm y i‖ ^ 2 = y (Sum.inl i) ^ 2 + y (Sum.inr i) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

end ComplexToReal

/-! ### Canonical spaces, sets, objectives, and projections -/

section Subspaces

variable {L M : ℕ} (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M))

/-- The coefficient subspace `C₁ = range T ⊆ EuclideanSpace ℂ (Fin M)`. -/
noncomputable def coeffSubspace : Submodule ℂ (EuclideanSpace ℂ (Fin M)) :=
  LinearMap.range T

/-- Definitional unfolding of `coeffSubspace`. -/
theorem coeffSubspace_def : coeffSubspace T = LinearMap.range T := rfl

/-- Membership characterization of `coeffSubspace`. -/
@[simp, grind =]
theorem mem_coeffSubspace_iff {T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)}
    {c : EuclideanSpace ℂ (Fin M)} :
    c ∈ coeffSubspace T ↔ ∃ x : EuclideanSpace ℂ (Fin L), T x = c :=
  Iff.rfl

/-- Real representation of `coeffSubspace T` under `complexToRealIso M`. -/
noncomputable def realCoeffSubspace : Submodule ℝ (EuclideanSpace ℝ (Fin M ⊕ Fin M)) :=
  ((coeffSubspace T).restrictScalars ℝ).map (complexToRealIso M).toLinearEquiv.toLinearMap

/-- Definitional unfolding of `realCoeffSubspace`. -/
theorem realCoeffSubspace_def :
    realCoeffSubspace T =
      ((coeffSubspace T).restrictScalars ℝ).map (complexToRealIso M).toLinearEquiv.toLinearMap :=
  rfl

/-- Membership characterization of `realCoeffSubspace` via `(complexToRealIso M).symm`. -/
@[simp, grind =]
theorem mem_realCoeffSubspace_iff {T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)}
    {y : EuclideanSpace ℝ (Fin M ⊕ Fin M)} :
    y ∈ realCoeffSubspace T ↔ (complexToRealIso M).symm y ∈ coeffSubspace T := by
  simp only [realCoeffSubspace, Submodule.mem_map, Submodule.restrictScalars_mem,
    LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv]
  constructor
  · rintro ⟨c, hc, rfl⟩
    simpa using hc
  · intro hy
    exact ⟨(complexToRealIso M).symm y, hy, (complexToRealIso M).apply_symm_apply y⟩

/-- Membership of `complexToRealIso M c` in `realCoeffSubspace T`. -/
theorem complexToRealIso_mem_realCoeffSubspace_iff
    {T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)}
    {c : EuclideanSpace ℂ (Fin M)} :
    complexToRealIso M c ∈ realCoeffSubspace T ↔ c ∈ coeffSubspace T := by
  simp

/-- Projection `P_{C₁}(c) = T T† c` via the Moore–Penrose pseudoinverse of `T`. -/
noncomputable def projC1 (c : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M) :=
  T (T.moorePenroseInverse c)

/-- Definitional unfolding of `projC1`. -/
theorem projC1_def (c : EuclideanSpace ℂ (Fin M)) :
    projC1 T c = T (T.moorePenroseInverse c) := rfl

/-- Orthogonal projection onto `realCoeffSubspace T` in real coordinates. -/
noncomputable def realProjC1 :
    EuclideanSpace ℝ (Fin M ⊕ Fin M) → EuclideanSpace ℝ (Fin M ⊕ Fin M) :=
  (realCoeffSubspace T).starProjection

/-- Definitional unfolding of `realProjC1`. -/
theorem realProjC1_def : realProjC1 T = (realCoeffSubspace T).starProjection := rfl

/-- Evaluation of `realProjC1`. -/
@[simp, grind =]
theorem realProjC1_apply (y : EuclideanSpace ℝ (Fin M ⊕ Fin M)) :
    realProjC1 T y = (realCoeffSubspace T).starProjection y := rfl

/-- The coefficient subspace `coeffSubspace T` is closed in `EuclideanSpace ℂ (Fin M)`. -/
theorem isClosed_coeffSubspace :
    IsClosed (coeffSubspace T : Set (EuclideanSpace ℂ (Fin M))) :=
  Submodule.isClosed_of_finiteDimensional (coeffSubspace T)

/-- The real coefficient subspace `realCoeffSubspace T` is closed. -/
theorem isClosed_realCoeffSubspace :
    IsClosed (realCoeffSubspace T : Set (EuclideanSpace ℝ (Fin M ⊕ Fin M))) :=
  Submodule.isClosed_of_finiteDimensional (realCoeffSubspace T)

/-- `projC1 T c` belongs to `coeffSubspace T`. -/
theorem projC1_mem (c : EuclideanSpace ℂ (Fin M)) : projC1 T c ∈ coeffSubspace T :=
  LinearMap.mem_range_self T (T.moorePenroseInverse c)

end Subspaces

section MagnitudeSets

variable {M : ℕ} (s : Fin M → ℝ)

/-- The magnitude-constrained set `C₂ = {c | ∀ i, ‖c i‖ = s i}`. -/
def magSet : Set (EuclideanSpace ℂ (Fin M)) :=
  {c | ∀ i, ‖c i‖ = s i}

/-- Definitional unfolding of `magSet`. -/
theorem magSet_def : magSet s = {c | ∀ i, ‖c i‖ = s i} := rfl

/-- Membership characterization of `magSet`. -/
@[simp, grind =]
theorem mem_magSet_iff {s : Fin M → ℝ} {c : EuclideanSpace ℂ (Fin M)} :
    c ∈ magSet s ↔ ∀ i, ‖c i‖ = s i :=
  Iff.rfl

/-- Real representation of `magSet s` under `complexToRealIso M`. -/
noncomputable def realMagSet : Set (EuclideanSpace ℝ (Fin M ⊕ Fin M)) :=
  (complexToRealIso M).symm ⁻¹' magSet s

/-- Definitional unfolding of `realMagSet`. -/
theorem realMagSet_def : realMagSet s = (complexToRealIso M).symm ⁻¹' magSet s := rfl

/-- Membership characterization of `realMagSet`. -/
@[simp, grind =]
theorem mem_realMagSet_iff {s : Fin M → ℝ} {y : EuclideanSpace ℝ (Fin M ⊕ Fin M)} :
    y ∈ realMagSet s ↔ (complexToRealIso M).symm y ∈ magSet s :=
  Iff.rfl

/-- Membership of `complexToRealIso M c` in `realMagSet s`. -/
theorem complexToRealIso_mem_realMagSet_iff {s : Fin M → ℝ} {c : EuclideanSpace ℂ (Fin M)} :
    complexToRealIso M c ∈ realMagSet s ↔ c ∈ magSet s := by
  simp

/-- Coordinate characterization of `realMagSet` in terms of squared Euclidean pairs. -/
theorem mem_realMagSet_iff_coords {s : Fin M → ℝ} {y : EuclideanSpace ℝ (Fin M ⊕ Fin M)} :
    y ∈ realMagSet s ↔ ∀ i, Real.sqrt (y (Sum.inl i) ^ 2 + y (Sum.inr i) ^ 2) = s i := by
  simp only [mem_realMagSet_iff, mem_magSet_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_complexToRealIso_symm_apply]

/-- The set of nonregularity `D = {c | ∃ i, c i = 0 ∧ s i ≠ 0}` where `P_{C₂}` can be
multi-valued. -/
def nonregSet : Set (EuclideanSpace ℂ (Fin M)) :=
  {c | ∃ i, c i = 0 ∧ s i ≠ 0}

/-- Definitional unfolding of `nonregSet`. -/
theorem nonregSet_def : nonregSet s = {c | ∃ i, c i = 0 ∧ s i ≠ 0} := rfl

/-- Membership characterization of `nonregSet`. -/
@[simp, grind =]
theorem mem_nonregSet_iff {s : Fin M → ℝ} {c : EuclideanSpace ℂ (Fin M)} :
    c ∈ nonregSet s ↔ ∃ i, c i = 0 ∧ s i ≠ 0 :=
  Iff.rfl

/-- Real representation of `nonregSet s` under `complexToRealIso M`. -/
noncomputable def realNonregSet : Set (EuclideanSpace ℝ (Fin M ⊕ Fin M)) :=
  (complexToRealIso M).symm ⁻¹' nonregSet s

/-- Definitional unfolding of `realNonregSet`. -/
theorem realNonregSet_def : realNonregSet s = (complexToRealIso M).symm ⁻¹' nonregSet s := rfl

/-- Membership characterization of `realNonregSet`. -/
@[simp, grind =]
theorem mem_realNonregSet_iff {s : Fin M → ℝ} {y : EuclideanSpace ℝ (Fin M ⊕ Fin M)} :
    y ∈ realNonregSet s ↔ (complexToRealIso M).symm y ∈ nonregSet s :=
  Iff.rfl

/-- Membership of `complexToRealIso M c` in `realNonregSet s`. -/
theorem complexToRealIso_mem_realNonregSet_iff {s : Fin M → ℝ} {c : EuclideanSpace ℂ (Fin M)} :
    complexToRealIso M c ∈ realNonregSet s ↔ c ∈ nonregSet s := by
  simp

/-- Coordinate characterization of `realNonregSet`. -/
theorem mem_realNonregSet_iff_coords {s : Fin M → ℝ} {y : EuclideanSpace ℝ (Fin M ⊕ Fin M)} :
    y ∈ realNonregSet s ↔ ∃ i, y (Sum.inl i) = 0 ∧ y (Sum.inr i) = 0 ∧ s i ≠ 0 := by
  simp only [mem_realNonregSet_iff, mem_nonregSet_iff, Complex.ext_iff,
    complexToRealIso_symm_apply_re, complexToRealIso_symm_apply_im, Complex.zero_re,
    Complex.zero_im, and_assoc]

/-- Componentwise magnitude vector `|c|` in `EuclideanSpace ℝ (Fin M)`. -/
noncomputable def absVec (c : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 (fun i ↦ ‖c i‖)

/-- Definitional unfolding of `absVec`. -/
theorem absVec_def (c : EuclideanSpace ℂ (Fin M)) :
    absVec c = WithLp.toLp 2 (fun i ↦ ‖c i‖) := rfl

/-- Coordinate evaluation of `absVec`. -/
@[simp, grind =]
theorem absVec_apply (c : EuclideanSpace ℂ (Fin M)) (i : Fin M) : absVec c i = ‖c i‖ := rfl

/-- Embed a real measurement vector `s : Fin M → ℝ` into `EuclideanSpace ℝ (Fin M)`. -/
noncomputable def sVec : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 s

/-- Definitional unfolding of `sVec`. -/
theorem sVec_def : sVec s = WithLp.toLp 2 s := rfl

/-- Coordinate evaluation of `sVec`. -/
@[simp, grind =]
theorem sVec_apply (i : Fin M) : sVec s i = s i := rfl

/-- Set-valued metric projection `\overline{P}_{C₂}` onto `magSet s`. -/
noncomputable def projC2Set (c : EuclideanSpace ℂ (Fin M)) : Set (EuclideanSpace ℂ (Fin M)) :=
  VariationalAnalysis.nearestPts (magSet s) c

/-- Definitional unfolding of `projC2Set`. -/
theorem projC2Set_def (c : EuclideanSpace ℂ (Fin M)) :
    projC2Set s c = VariationalAnalysis.nearestPts (magSet s) c := rfl

/-- Membership characterization of `projC2Set`. -/
@[simp, grind =]
theorem mem_projC2Set_iff {s : Fin M → ℝ} {c v : EuclideanSpace ℂ (Fin M)} :
    v ∈ projC2Set s c ↔ v ∈ magSet s ∧ ∀ z ∈ magSet s, dist c v ≤ dist c z :=
  Iff.rfl

/-- Canonical single-valued projection selector `P_{C₂}` scaling each nonzero coordinate to
magnitude `s i` and sending `0` to `s i`. -/
noncomputable def projC2 (c : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 (fun i ↦ if c i = 0 then (s i : ℂ) else (s i : ℂ) * c i / (‖c i‖ : ℂ))

/-- Definitional unfolding of `projC2`. -/
theorem projC2_def (c : EuclideanSpace ℂ (Fin M)) :
    projC2 s c =
      WithLp.toLp 2 (fun i ↦ if c i = 0 then (s i : ℂ) else (s i : ℂ) * c i / (‖c i‖ : ℂ)) :=
  rfl

/-- Coordinate evaluation of `projC2`. -/
@[simp, grind =]
theorem projC2_apply (c : EuclideanSpace ℂ (Fin M)) (i : Fin M) :
    projC2 s c i = if c i = 0 then (s i : ℂ) else (s i : ℂ) * c i / (‖c i‖ : ℂ) := rfl

/-- Coordinate formula of `projC2` when `c i = 0`. -/
theorem projC2_apply_of_eq_zero {s : Fin M → ℝ} {c : EuclideanSpace ℂ (Fin M)} {i : Fin M}
    (hc : c i = 0) : projC2 s c i = (s i : ℂ) := by
  simp [hc]

/-- Coordinate formula of `projC2` when `c i ≠ 0`. -/
theorem projC2_apply_of_ne_zero {s : Fin M → ℝ} {c : EuclideanSpace ℂ (Fin M)} {i : Fin M}
    (hc : c i ≠ 0) : projC2 s c i = (s i : ℂ) * c i / (‖c i‖ : ℂ) := by
  simp [hc]

/-- Real-coordinate version of `projC2`. -/
noncomputable def realProjC2 (y : EuclideanSpace ℝ (Fin M ⊕ Fin M)) :
    EuclideanSpace ℝ (Fin M ⊕ Fin M) :=
  complexToRealIso M (projC2 s ((complexToRealIso M).symm y))

/-- Definitional unfolding of `realProjC2`. -/
theorem realProjC2_def (y : EuclideanSpace ℝ (Fin M ⊕ Fin M)) :
    realProjC2 s y = complexToRealIso M (projC2 s ((complexToRealIso M).symm y)) := rfl

/-- Evaluation of `realProjC2` in terms of `complexToRealIso` and `projC2`. -/
@[simp]
theorem realProjC2_apply (y : EuclideanSpace ℝ (Fin M ⊕ Fin M)) :
    realProjC2 s y = complexToRealIso M (projC2 s ((complexToRealIso M).symm y)) := rfl

/-- The magnitude set `magSet s` is closed in `EuclideanSpace ℂ (Fin M)`. -/
theorem isClosed_magSet : IsClosed (magSet s) := by
  have hset : magSet s = ⋂ i : Fin M, {c : EuclideanSpace ℂ (Fin M) | ‖c i‖ = s i} := by
    ext c
    simp
  rw [hset]
  exact isClosed_iInter fun i ↦
    isClosed_eq (PiLp.continuous_apply 2 _ i).norm continuous_const

/-- The magnitude set `magSet s` is compact in `EuclideanSpace ℂ (Fin M)`. -/
theorem isCompact_magSet : IsCompact (magSet s) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_magSet s) ?_
  refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℂ (Fin M))).2
    ⟨‖sVec s‖, fun c hc ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [mem_magSet_iff.1 hc i, sVec_apply]

/-- `magSet s` is nonempty if and only if every entry of `s` is nonnegative. -/
theorem nonempty_magSet_iff : (magSet s).Nonempty ↔ ∀ i, 0 ≤ s i := by
  constructor
  · rintro ⟨c, hc⟩ i
    rw [← mem_magSet_iff.1 hc i]
    exact norm_nonneg _
  · intro hs
    refine ⟨WithLp.toLp 2 (fun i ↦ (s i : ℂ)), fun i ↦ ?_⟩
    simpa [Complex.norm_real, Real.norm_eq_abs] using abs_of_nonneg (hs i)

/-- If all entries of `s` are nonnegative, then `magSet s` is nonempty. -/
theorem nonempty_magSet {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i) : (magSet s).Nonempty :=
  (nonempty_magSet_iff s).2 hs

/-- The real magnitude set `realMagSet s` is closed. -/
theorem isClosed_realMagSet : IsClosed (realMagSet s) :=
  (isClosed_magSet s).preimage (complexToRealIso M).symm.continuous

/-- The real magnitude set `realMagSet s` is compact. -/
theorem isCompact_realMagSet : IsCompact (realMagSet s) :=
  (complexToRealIso M).symm.toHomeomorph.isCompact_preimage.2 (isCompact_magSet s)

/-- `realMagSet s` is nonempty if and only if every entry of `s` is nonnegative. -/
theorem nonempty_realMagSet_iff : (realMagSet s).Nonempty ↔ ∀ i, 0 ≤ s i := by
  rw [realMagSet_def, (complexToRealIso M).symm.surjective.nonempty_preimage,
    nonempty_magSet_iff]

/-- If all entries of `s` are nonnegative, then `realMagSet s` is nonempty. -/
theorem nonempty_realMagSet {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i) : (realMagSet s).Nonempty :=
  (nonempty_realMagSet_iff s).2 hs

/-- When `∀ i, 0 ≤ s i`, `projC2 s c` belongs to `magSet s`. -/
theorem projC2_mem {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i) (c : EuclideanSpace ℂ (Fin M)) :
    projC2 s c ∈ magSet s := by
  intro i
  by_cases hci : c i = 0
  · rw [projC2_apply_of_eq_zero hci]
    simpa [Complex.norm_real, Real.norm_eq_abs] using abs_of_nonneg (hs i)
  · have hpos : 0 < ‖c i‖ := norm_pos_iff.2 hci
    rw [projC2_apply_of_ne_zero hci, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hs i), abs_of_pos hpos,
      mul_div_cancel_right₀ _ hpos.ne']

/-- When `∀ i, 0 ≤ s i`, `realProjC2 s y` belongs to `realMagSet s`. -/
theorem realProjC2_mem {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    (y : EuclideanSpace ℝ (Fin M ⊕ Fin M)) : realProjC2 s y ∈ realMagSet s := by
  simpa using projC2_mem hs ((complexToRealIso M).symm y)

end MagnitudeSets

section Objectives

variable {L M : ℕ} (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M))
  (s : Fin M → ℝ)

/-- Signal-domain phase retrieval objective `‖|T x| - s‖`. -/
noncomputable def signalObj (x : EuclideanSpace ℂ (Fin L)) : ℝ :=
  ‖absVec (T x) - sVec s‖

/-- Definitional unfolding of `signalObj`. -/
theorem signalObj_def (x : EuclideanSpace ℂ (Fin L)) :
    signalObj T s x = ‖absVec (T x) - sVec s‖ := rfl

/-- Coefficient-domain extended-real objective `δ_{C₁}(c) + (1/2) d_{C₂}(c)^2`. -/
noncomputable def objFun (c : EuclideanSpace ℂ (Fin M)) : EReal :=
  VariationalAnalysis.charIndicator (coeffSubspace T : Set (EuclideanSpace ℂ (Fin M))) c +
    (((1 / 2 : ℝ) * (Metric.infDist c (magSet s)) ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `objFun`. -/
theorem objFun_def (c : EuclideanSpace ℂ (Fin M)) :
    objFun T s c =
      VariationalAnalysis.charIndicator (coeffSubspace T : Set (EuclideanSpace ℂ (Fin M))) c +
        (((1 / 2 : ℝ) * (Metric.infDist c (magSet s)) ^ 2 : ℝ) : EReal) := rfl

/-- Real-coordinate version of `objFun`. -/
noncomputable def realObjFun (y : EuclideanSpace ℝ (Fin M ⊕ Fin M)) : EReal :=
  VariationalAnalysis.charIndicator
      (realCoeffSubspace T : Set (EuclideanSpace ℝ (Fin M ⊕ Fin M))) y +
    (((1 / 2 : ℝ) * (Metric.infDist y (realMagSet s)) ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `realObjFun`. -/
theorem realObjFun_def (y : EuclideanSpace ℝ (Fin M ⊕ Fin M)) :
    realObjFun T s y =
      VariationalAnalysis.charIndicator
          (realCoeffSubspace T : Set (EuclideanSpace ℝ (Fin M ⊕ Fin M))) y +
        (((1 / 2 : ℝ) * (Metric.infDist y (realMagSet s)) ^ 2 : ℝ) : EReal) := rfl

/-- Regularized extended-real objective `F_K(y, z) = f(y) + (K / (2 α^2)) ‖y - z‖^2` on the
`L²` product space. -/
noncomputable def regObjFun (K α : ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin M ⊕ Fin M) × EuclideanSpace ℝ (Fin M ⊕ Fin M))) :
    EReal :=
  realObjFun T s w.fst + (((K / (2 * α ^ 2)) * ‖w.fst - w.snd‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `regObjFun`. -/
theorem regObjFun_def (K α : ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin M ⊕ Fin M) × EuclideanSpace ℝ (Fin M ⊕ Fin M))) :
    regObjFun T s K α w =
      realObjFun T s w.fst + (((K / (2 * α ^ 2)) * ‖w.fst - w.snd‖ ^ 2 : ℝ) : EReal) := rfl

/-- `realObjFun T s` pulls back along `complexToRealIso M` to `objFun T s`. -/
theorem realObjFun_complexToRealIso (c : EuclideanSpace ℂ (Fin M)) :
    realObjFun T s (complexToRealIso M c) = objFun T s c := by
  rw [realObjFun_def, objFun_def]
  have hchar :
      VariationalAnalysis.charIndicator
          (realCoeffSubspace T : Set (EuclideanSpace ℝ (Fin M ⊕ Fin M)))
          (complexToRealIso M c) =
        VariationalAnalysis.charIndicator
          (coeffSubspace T : Set (EuclideanSpace ℂ (Fin M))) c := by
    by_cases hc : c ∈ coeffSubspace T
    · rw [VariationalAnalysis.charIndicator_of_mem hc,
        VariationalAnalysis.charIndicator_of_mem (complexToRealIso_mem_realCoeffSubspace_iff.2 hc)]
    · have hc' : complexToRealIso M c ∉
          (realCoeffSubspace T : Set (EuclideanSpace ℝ (Fin M ⊕ Fin M))) := by
        simpa using hc
      rw [VariationalAnalysis.charIndicator_of_notMem hc,
        VariationalAnalysis.charIndicator_of_notMem hc']
  have himg : realMagSet s = (complexToRealIso M) '' magSet s := by
    ext y
    constructor
    · intro hy
      exact ⟨(complexToRealIso M).symm y, hy, (complexToRealIso M).apply_symm_apply y⟩
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
  have hdist :
      Metric.infDist (complexToRealIso M c) (realMagSet s) = Metric.infDist c (magSet s) := by
    rw [himg]
    exact Metric.infDist_image (complexToRealIso M).isometry
  rw [hchar, hdist]

end Objectives

/-! ### Phase retrieval algorithms: GLA, FGLA, AGLA, RAAR, DM, and SSNR -/

section GLA

variable {L M : ℕ} (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M))
  (s : Fin M → ℝ) (c₀ : EuclideanSpace ℂ (Fin M))

/-- Griffin–Lim algorithm (GLA) iterate sequence. -/
noncomputable def glaSeq : ℕ → EuclideanSpace ℂ (Fin M)
  | 0 => c₀
  | n + 1 => projC1 T (projC2 s (glaSeq n))

/-- Base step of `glaSeq`. -/
@[simp, grind =]
theorem glaSeq_zero : glaSeq T s c₀ 0 = c₀ := rfl

/-- Recurrence step of `glaSeq`. -/
@[simp, grind =]
theorem glaSeq_succ (n : ℕ) : glaSeq T s c₀ (n + 1) = projC1 T (projC2 s (glaSeq T s c₀ n)) := rfl

/-- Output signal `T† c_N` returned by GLA after `N` iterations. -/
noncomputable def glaOutput (N : ℕ) : EuclideanSpace ℂ (Fin L) :=
  T.moorePenroseInverse (glaSeq T s c₀ N)

/-- Definitional unfolding of `glaOutput`. -/
theorem glaOutput_def (N : ℕ) : glaOutput T s c₀ N = T.moorePenroseInverse (glaSeq T s c₀ N) := rfl

/-- Every positive GLA iterate lies in `coeffSubspace T`. -/
theorem glaSeq_mem_coeffSubspace_succ (n : ℕ) : glaSeq T s c₀ (n + 1) ∈ coeffSubspace T :=
  projC1_mem T _

end GLA

section FGLA

variable {L M : ℕ} (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M))
  (s : Fin M → ℝ) (α : ℝ) (c₀ t₀ : EuclideanSpace ℂ (Fin M))

/-- Fast Griffin–Lim algorithm (FGLA) iterate pair sequence `(c_n, t_n)`. -/
noncomputable def fglaSeq : ℕ → EuclideanSpace ℂ (Fin M) × EuclideanSpace ℂ (Fin M)
  | 0 => (c₀, t₀)
  | n + 1 =>
    let prev := fglaSeq n
    let t_next := projC1 T (projC2 s prev.1)
    let c_next := t_next + (α : ℂ) • (t_next - prev.2)
    (c_next, t_next)

/-- Coefficient sequence `(c_n)` of FGLA. -/
noncomputable def fglaC (n : ℕ) : EuclideanSpace ℂ (Fin M) :=
  (fglaSeq T s α c₀ t₀ n).1

/-- Definitional unfolding of `fglaC`. -/
theorem fglaC_def (n : ℕ) : fglaC T s α c₀ t₀ n = (fglaSeq T s α c₀ t₀ n).1 := rfl

/-- Projected sequence `(t_n)` of FGLA. -/
noncomputable def fglaT (n : ℕ) : EuclideanSpace ℂ (Fin M) :=
  (fglaSeq T s α c₀ t₀ n).2

/-- Definitional unfolding of `fglaT`. -/
theorem fglaT_def (n : ℕ) : fglaT T s α c₀ t₀ n = (fglaSeq T s α c₀ t₀ n).2 := rfl

/-- Base step of `fglaSeq`. -/
@[simp]
theorem fglaSeq_zero : fglaSeq T s α c₀ t₀ 0 = (c₀, t₀) := rfl

/-- Base step of `fglaC`. -/
@[simp, grind =]
theorem fglaC_zero : fglaC T s α c₀ t₀ 0 = c₀ := rfl

/-- Base step of `fglaT`. -/
@[simp, grind =]
theorem fglaT_zero : fglaT T s α c₀ t₀ 0 = t₀ := rfl

/-- Recurrence step of `fglaT`. -/
@[simp, grind =]
theorem fglaT_succ (n : ℕ) :
    fglaT T s α c₀ t₀ (n + 1) = projC1 T (projC2 s (fglaC T s α c₀ t₀ n)) := rfl

/-- Recurrence step of `fglaC`. -/
@[simp, grind =]
theorem fglaC_succ (n : ℕ) :
    fglaC T s α c₀ t₀ (n + 1) =
      fglaT T s α c₀ t₀ (n + 1) +
        (α : ℂ) • (fglaT T s α c₀ t₀ (n + 1) - fglaT T s α c₀ t₀ n) := rfl

/-- Recurrence step of `fglaSeq`. -/
@[simp]
theorem fglaSeq_succ (n : ℕ) :
    fglaSeq T s α c₀ t₀ (n + 1) =
      (fglaC T s α c₀ t₀ (n + 1), fglaT T s α c₀ t₀ (n + 1)) := rfl

/-- Output signal `T† c_N` returned by FGLA after `N` iterations. -/
noncomputable def fglaOutput (N : ℕ) : EuclideanSpace ℂ (Fin L) :=
  T.moorePenroseInverse (fglaC T s α c₀ t₀ N)

/-- Definitional unfolding of `fglaOutput`. -/
theorem fglaOutput_def (N : ℕ) :
    fglaOutput T s α c₀ t₀ N = T.moorePenroseInverse (fglaC T s α c₀ t₀ N) := rfl

/-- Step-difference norm `Δ_{t_n} = ‖t_n - t_{n-1}‖` for FGLA. -/
noncomputable def fglaDelta (n : ℕ) : ℝ :=
  ‖fglaT T s α c₀ t₀ n - fglaT T s α c₀ t₀ (n - 1)‖

/-- Definitional unfolding of `fglaDelta`. -/
theorem fglaDelta_def (n : ℕ) :
    fglaDelta T s α c₀ t₀ n = ‖fglaT T s α c₀ t₀ n - fglaT T s α c₀ t₀ (n - 1)‖ := rfl

/-- At `n = 0`, `fglaDelta` vanishes. -/
@[simp]
theorem fglaDelta_zero : fglaDelta T s α c₀ t₀ 0 = 0 := by
  simp [fglaDelta_def]

/-- At `n + 1`, `fglaDelta` equals `‖t_{n+1} - t_n‖`. -/
theorem fglaDelta_succ (n : ℕ) :
    fglaDelta T s α c₀ t₀ (n + 1) = ‖fglaT T s α c₀ t₀ (n + 1) - fglaT T s α c₀ t₀ n‖ := rfl

/-- Nonnegativity of `fglaDelta`. -/
theorem fglaDelta_nonneg (n : ℕ) : 0 ≤ fglaDelta T s α c₀ t₀ n :=
  norm_nonneg _

/-- Exact inertial difference identity `c_{n+1} - t_{n+1} = α (t_{n+1} - t_n)` for FGLA. -/
theorem fgla_c_sub_t_succ (n : ℕ) :
    fglaC T s α c₀ t₀ (n + 1) - fglaT T s α c₀ t₀ (n + 1) =
      (α : ℂ) • (fglaT T s α c₀ t₀ (n + 1) - fglaT T s α c₀ t₀ n) := by
  rw [fglaC_succ, add_sub_cancel_left]

/-- If `t₀ ∈ coeffSubspace T`, then every FGLA iterate `fglaT ... n` lies in `coeffSubspace T`. -/
theorem fglaT_mem_coeffSubspace {c₀ t₀ : EuclideanSpace ℂ (Fin M)}
    (ht₀ : t₀ ∈ coeffSubspace T) (n : ℕ) : fglaT T s α c₀ t₀ n ∈ coeffSubspace T := by
  cases n with
  | zero => exact ht₀
  | succ k => exact projC1_mem T _

/-- If `t₀ ∈ coeffSubspace T`, then every positive FGLA iterate `fglaC ... (n + 1)` lies in
`coeffSubspace T`. -/
theorem fglaC_mem_coeffSubspace_succ {c₀ t₀ : EuclideanSpace ℂ (Fin M)}
    (ht₀ : t₀ ∈ coeffSubspace T) (n : ℕ) : fglaC T s α c₀ t₀ (n + 1) ∈ coeffSubspace T := by
  rw [fglaC_succ]
  exact (coeffSubspace T).add_mem (fglaT_mem_coeffSubspace T s α ht₀ (n + 1))
    ((coeffSubspace T).smul_mem (α : ℂ) ((coeffSubspace T).sub_mem
      (fglaT_mem_coeffSubspace T s α ht₀ (n + 1)) (fglaT_mem_coeffSubspace T s α ht₀ n)))

end FGLA

section AGLA

variable {L M : ℕ} (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M))
  (s : Fin M → ℝ) (α β γ : ℝ) (c₀ t₀ d₀ : EuclideanSpace ℂ (Fin M))

/-- Accelerated Griffin–Lim algorithm (AGLA) iterate triple sequence `(c_n, t_n, d_n)`. -/
noncomputable def aglaSeq :
    ℕ → EuclideanSpace ℂ (Fin M) × EuclideanSpace ℂ (Fin M) × EuclideanSpace ℂ (Fin M)
  | 0 => (c₀, t₀, d₀)
  | n + 1 =>
    let prev := aglaSeq n
    let t_next := ((1 - γ : ℝ) : ℂ) • prev.2.2 + (γ : ℂ) • projC1 T (projC2 s prev.1)
    let c_next := t_next + (α : ℂ) • (t_next - prev.2.1)
    let d_next := t_next + (β : ℂ) • (t_next - prev.2.1)
    (c_next, t_next, d_next)

/-- Coefficient sequence `(c_n)` of AGLA. -/
noncomputable def aglaC (n : ℕ) : EuclideanSpace ℂ (Fin M) :=
  (aglaSeq T s α β γ c₀ t₀ d₀ n).1

/-- Definitional unfolding of `aglaC`. -/
theorem aglaC_def (n : ℕ) : aglaC T s α β γ c₀ t₀ d₀ n = (aglaSeq T s α β γ c₀ t₀ d₀ n).1 := rfl

/-- Averaged projected sequence `(t_n)` of AGLA. -/
noncomputable def aglaT (n : ℕ) : EuclideanSpace ℂ (Fin M) :=
  (aglaSeq T s α β γ c₀ t₀ d₀ n).2.1

/-- Definitional unfolding of `aglaT`. -/
theorem aglaT_def (n : ℕ) :
    aglaT T s α β γ c₀ t₀ d₀ n = (aglaSeq T s α β γ c₀ t₀ d₀ n).2.1 := rfl

/-- Second inertial sequence `(d_n)` of AGLA. -/
noncomputable def aglaD (n : ℕ) : EuclideanSpace ℂ (Fin M) :=
  (aglaSeq T s α β γ c₀ t₀ d₀ n).2.2

/-- Definitional unfolding of `aglaD`. -/
theorem aglaD_def (n : ℕ) :
    aglaD T s α β γ c₀ t₀ d₀ n = (aglaSeq T s α β γ c₀ t₀ d₀ n).2.2 := rfl

/-- Base step of `aglaSeq`. -/
@[simp]
theorem aglaSeq_zero : aglaSeq T s α β γ c₀ t₀ d₀ 0 = (c₀, t₀, d₀) := rfl

/-- Base step of `aglaC`. -/
@[simp, grind =]
theorem aglaC_zero : aglaC T s α β γ c₀ t₀ d₀ 0 = c₀ := rfl

/-- Base step of `aglaT`. -/
@[simp, grind =]
theorem aglaT_zero : aglaT T s α β γ c₀ t₀ d₀ 0 = t₀ := rfl

/-- Base step of `aglaD`. -/
@[simp, grind =]
theorem aglaD_zero : aglaD T s α β γ c₀ t₀ d₀ 0 = d₀ := rfl

/-- Recurrence step of `aglaT`. -/
@[simp, grind =]
theorem aglaT_succ (n : ℕ) :
    aglaT T s α β γ c₀ t₀ d₀ (n + 1) =
      ((1 - γ : ℝ) : ℂ) • aglaD T s α β γ c₀ t₀ d₀ n +
        (γ : ℂ) • projC1 T (projC2 s (aglaC T s α β γ c₀ t₀ d₀ n)) := rfl

/-- Recurrence step of `aglaC`. -/
@[simp, grind =]
theorem aglaC_succ (n : ℕ) :
    aglaC T s α β γ c₀ t₀ d₀ (n + 1) =
      aglaT T s α β γ c₀ t₀ d₀ (n + 1) +
        (α : ℂ) • (aglaT T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ n) := rfl

/-- Recurrence step of `aglaD`. -/
@[simp, grind =]
theorem aglaD_succ (n : ℕ) :
    aglaD T s α β γ c₀ t₀ d₀ (n + 1) =
      aglaT T s α β γ c₀ t₀ d₀ (n + 1) +
        (β : ℂ) • (aglaT T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ n) := rfl

/-- Recurrence step of `aglaSeq`. -/
@[simp]
theorem aglaSeq_succ (n : ℕ) :
    aglaSeq T s α β γ c₀ t₀ d₀ (n + 1) =
      (aglaC T s α β γ c₀ t₀ d₀ (n + 1), aglaT T s α β γ c₀ t₀ d₀ (n + 1),
        aglaD T s α β γ c₀ t₀ d₀ (n + 1)) := rfl

/-- Forward step difference `t_{n+1} - t_n` of AGLA. -/
noncomputable def aglaStepDiff (n : ℕ) : EuclideanSpace ℂ (Fin M) :=
  aglaT T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ n

/-- Definitional unfolding of `aglaStepDiff`. -/
theorem aglaStepDiff_def (n : ℕ) :
    aglaStepDiff T s α β γ c₀ t₀ d₀ n =
      aglaT T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ n := rfl

/-- Step-difference norm `Δ_{t_n} = ‖t_n - t_{n-1}‖` for AGLA. -/
noncomputable def aglaDelta (n : ℕ) : ℝ :=
  ‖aglaT T s α β γ c₀ t₀ d₀ n - aglaT T s α β γ c₀ t₀ d₀ (n - 1)‖

/-- Definitional unfolding of `aglaDelta`. -/
theorem aglaDelta_def (n : ℕ) :
    aglaDelta T s α β γ c₀ t₀ d₀ n =
      ‖aglaT T s α β γ c₀ t₀ d₀ n - aglaT T s α β γ c₀ t₀ d₀ (n - 1)‖ := rfl

/-- At `n = 0`, `aglaDelta` vanishes. -/
@[simp]
theorem aglaDelta_zero : aglaDelta T s α β γ c₀ t₀ d₀ 0 = 0 := by
  simp [aglaDelta_def]

/-- At `n + 1`, `aglaDelta` equals `‖t_{n+1} - t_n‖`. -/
theorem aglaDelta_succ (n : ℕ) :
    aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) =
      ‖aglaT T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ n‖ := rfl

/-- Norm of `aglaStepDiff` expressed in terms of `aglaDelta`. -/
@[simp]
theorem norm_aglaStepDiff (n : ℕ) :
    ‖aglaStepDiff T s α β γ c₀ t₀ d₀ n‖ = aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) := rfl

/-- Nonnegativity of `aglaDelta`. -/
theorem aglaDelta_nonneg (n : ℕ) : 0 ≤ aglaDelta T s α β γ c₀ t₀ d₀ n :=
  norm_nonneg _

/-- Output signal `T† c_N` returned by AGLA after `N` iterations. -/
noncomputable def aglaOutput (N : ℕ) : EuclideanSpace ℂ (Fin L) :=
  T.moorePenroseInverse (aglaC T s α β γ c₀ t₀ d₀ N)

/-- Definitional unfolding of `aglaOutput`. -/
theorem aglaOutput_def (N : ℕ) :
    aglaOutput T s α β γ c₀ t₀ d₀ N = T.moorePenroseInverse (aglaC T s α β γ c₀ t₀ d₀ N) := rfl

/-- Exact inertial difference identity `c_{n+1} - t_{n+1} = α (t_{n+1} - t_n)` for AGLA. -/
theorem agla_c_sub_t_succ (n : ℕ) :
    aglaC T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ (n + 1) =
      (α : ℂ) • (aglaT T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ n) := by
  rw [aglaC_succ, add_sub_cancel_left]

/-- Exact inertial difference identity `d_{n+1} - t_{n+1} = β (t_{n+1} - t_n)` for AGLA. -/
theorem agla_d_sub_t_succ (n : ℕ) :
    aglaD T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ (n + 1) =
      (β : ℂ) • (aglaT T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ n) := by
  rw [aglaD_succ, add_sub_cancel_left]

/-- Exact inertial difference identity `c_{n+1} - d_{n+1} = (α - β) (t_{n+1} - t_n)` for AGLA. -/
theorem agla_c_sub_d_succ (n : ℕ) :
    aglaC T s α β γ c₀ t₀ d₀ (n + 1) - aglaD T s α β γ c₀ t₀ d₀ (n + 1) =
      ((α - β : ℝ) : ℂ) •
        (aglaT T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ n) := by
  rw [aglaC_succ, aglaD_succ, add_sub_add_left_eq_sub, Complex.ofReal_sub, sub_smul]

/-- Norm identity `‖c_{n+1} - t_{n+1}‖ = |α| * Δ_{t_{n+1}}` for AGLA. -/
theorem norm_aglaC_sub_aglaT_succ (n : ℕ) :
    ‖aglaC T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ (n + 1)‖ =
      |α| * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) := by
  rw [agla_c_sub_t_succ, norm_smul, Complex.norm_real, Real.norm_eq_abs, aglaDelta_succ]

/-- Norm identity `‖d_{n+1} - t_{n+1}‖ = |β| * Δ_{t_{n+1}}` for AGLA. -/
theorem norm_aglaD_sub_aglaT_succ (n : ℕ) :
    ‖aglaD T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ (n + 1)‖ =
      |β| * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) := by
  rw [agla_d_sub_t_succ, norm_smul, Complex.norm_real, Real.norm_eq_abs, aglaDelta_succ]

/-- Norm identity `‖c_{n+1} - d_{n+1}‖ = |α - β| * Δ_{t_{n+1}}` for AGLA. -/
theorem norm_aglaC_sub_aglaD_succ (n : ℕ) :
    ‖aglaC T s α β γ c₀ t₀ d₀ (n + 1) - aglaD T s α β γ c₀ t₀ d₀ (n + 1)‖ =
      |α - β| * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) := by
  rw [agla_c_sub_d_succ, norm_smul, Complex.norm_real, Real.norm_eq_abs, aglaDelta_succ]

private theorem aglaTD_mem_coeffSubspace {c₀ t₀ d₀ : EuclideanSpace ℂ (Fin M)}
    (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) (n : ℕ) :
    aglaT T s α β γ c₀ t₀ d₀ n ∈ coeffSubspace T ∧
      aglaD T s α β γ c₀ t₀ d₀ n ∈ coeffSubspace T := by
  induction n with
  | zero => exact ⟨ht₀, hd₀⟩
  | succ k ih =>
    have ht_next : aglaT T s α β γ c₀ t₀ d₀ (k + 1) ∈ coeffSubspace T := by
      rw [aglaT_succ]
      exact (coeffSubspace T).add_mem
        ((coeffSubspace T).smul_mem ((1 - γ : ℝ) : ℂ) ih.2)
        ((coeffSubspace T).smul_mem (γ : ℂ) (projC1_mem T _))
    have hd_next : aglaD T s α β γ c₀ t₀ d₀ (k + 1) ∈ coeffSubspace T := by
      rw [aglaD_succ]
      exact (coeffSubspace T).add_mem ht_next
        ((coeffSubspace T).smul_mem (β : ℂ) ((coeffSubspace T).sub_mem ht_next ih.1))
    exact ⟨ht_next, hd_next⟩

/-- If `t₀, d₀ ∈ coeffSubspace T`, then `aglaT ... n ∈ coeffSubspace T` for every `n`. -/
theorem aglaT_mem_coeffSubspace {c₀ t₀ d₀ : EuclideanSpace ℂ (Fin M)}
    (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) (n : ℕ) :
    aglaT T s α β γ c₀ t₀ d₀ n ∈ coeffSubspace T :=
  (aglaTD_mem_coeffSubspace T s α β γ ht₀ hd₀ n).1

/-- If `t₀, d₀ ∈ coeffSubspace T`, then `aglaD ... n ∈ coeffSubspace T` for every `n`. -/
theorem aglaD_mem_coeffSubspace {c₀ t₀ d₀ : EuclideanSpace ℂ (Fin M)}
    (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) (n : ℕ) :
    aglaD T s α β γ c₀ t₀ d₀ n ∈ coeffSubspace T :=
  (aglaTD_mem_coeffSubspace T s α β γ ht₀ hd₀ n).2

/-- If `t₀, d₀ ∈ coeffSubspace T`, then `aglaC ... (n + 1) ∈ coeffSubspace T` for every `n`,
without requiring `c₀ ∈ coeffSubspace T`. -/
theorem aglaC_mem_coeffSubspace_succ {c₀ t₀ d₀ : EuclideanSpace ℂ (Fin M)}
    (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) (n : ℕ) :
    aglaC T s α β γ c₀ t₀ d₀ (n + 1) ∈ coeffSubspace T := by
  rw [aglaC_succ]
  exact (coeffSubspace T).add_mem (aglaT_mem_coeffSubspace T s α β γ ht₀ hd₀ (n + 1))
    ((coeffSubspace T).smul_mem (α : ℂ) ((coeffSubspace T).sub_mem
      (aglaT_mem_coeffSubspace T s α β γ ht₀ hd₀ (n + 1))
      (aglaT_mem_coeffSubspace T s α β γ ht₀ hd₀ n)))

end AGLA

section OtherAlgorithms

/-- Reflection operator `R_P(c) = 2 P(c) - c`. -/
def reflectMap {E : Type*} [AddCommGroup E] [Module ℝ E] (P : E → E) (c : E) : E :=
  (2 : ℝ) • P c - c

/-- Definitional unfolding of `reflectMap`. -/
theorem reflectMap_def {E : Type*} [AddCommGroup E] [Module ℝ E] (P : E → E) (c : E) :
    reflectMap P c = (2 : ℝ) • P c - c := rfl

/-- Evaluation of `reflectMap`. -/
@[simp, grind =]
theorem reflectMap_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (P : E → E) (c : E) :
    reflectMap P c = (2 : ℝ) • P c - c := rfl

variable {L M : ℕ} (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M))
  (s : Fin M → ℝ)

/-- Relaxed Averaged Alternating Reflections (RAAR) iterate sequence. -/
noncomputable def raarSeq (lam : ℝ) (c₀ : EuclideanSpace ℂ (Fin M)) :
    ℕ → EuclideanSpace ℂ (Fin M)
  | 0 => c₀
  | n + 1 =>
    let c := raarSeq lam c₀ n
    ((lam / 2 : ℝ) : ℂ) • (c + reflectMap (projC1 T) (reflectMap (projC2 s) c)) +
      ((1 - lam : ℝ) : ℂ) • projC2 s c

/-- Base step of `raarSeq`. -/
@[simp]
theorem raarSeq_zero (lam : ℝ) (c₀ : EuclideanSpace ℂ (Fin M)) :
    raarSeq T s lam c₀ 0 = c₀ := rfl

/-- Recurrence step of `raarSeq`. -/
@[simp]
theorem raarSeq_succ (lam : ℝ) (c₀ : EuclideanSpace ℂ (Fin M)) (n : ℕ) :
    raarSeq T s lam c₀ (n + 1) =
      ((lam / 2 : ℝ) : ℂ) •
          (raarSeq T s lam c₀ n +
            reflectMap (projC1 T) (reflectMap (projC2 s) (raarSeq T s lam c₀ n))) +
        ((1 - lam : ℝ) : ℂ) • projC2 s (raarSeq T s lam c₀ n) := rfl

/-- Output signal `T† c_N` returned by RAAR after `N` iterations. -/
noncomputable def raarOutput (lam : ℝ) (c₀ : EuclideanSpace ℂ (Fin M)) (N : ℕ) :
    EuclideanSpace ℂ (Fin L) :=
  T.moorePenroseInverse (raarSeq T s lam c₀ N)

/-- Definitional unfolding of `raarOutput`. -/
theorem raarOutput_def (lam : ℝ) (c₀ : EuclideanSpace ℂ (Fin M)) (N : ℕ) :
    raarOutput T s lam c₀ N = T.moorePenroseInverse (raarSeq T s lam c₀ N) := rfl

/-- Difference Map (DM) iterate sequence. -/
noncomputable def dmSeq (rho : ℝ) (c₀ : EuclideanSpace ℂ (Fin M)) :
    ℕ → EuclideanSpace ℂ (Fin M)
  | 0 => c₀
  | n + 1 =>
    let c := dmSeq rho c₀ n
    let tₙ := projC2 s c + ((rho⁻¹ : ℝ) : ℂ) • (projC2 s c - c)
    let sₙ := projC1 T c + ((rho⁻¹ : ℝ) : ℂ) • (projC1 T c - c)
    c + (rho : ℂ) • (projC1 T tₙ - projC2 s sₙ)

/-- Base step of `dmSeq`. -/
@[simp]
theorem dmSeq_zero (rho : ℝ) (c₀ : EuclideanSpace ℂ (Fin M)) :
    dmSeq T s rho c₀ 0 = c₀ := rfl

/-- Recurrence step of `dmSeq`. -/
@[simp]
theorem dmSeq_succ (rho : ℝ) (c₀ : EuclideanSpace ℂ (Fin M)) (n : ℕ) :
    dmSeq T s rho c₀ (n + 1) =
      dmSeq T s rho c₀ n +
        (rho : ℂ) •
          (projC1 T
              (projC2 s (dmSeq T s rho c₀ n) +
                ((rho⁻¹ : ℝ) : ℂ) • (projC2 s (dmSeq T s rho c₀ n) - dmSeq T s rho c₀ n)) -
            projC2 s
              (projC1 T (dmSeq T s rho c₀ n) +
                ((rho⁻¹ : ℝ) : ℂ) • (projC1 T (dmSeq T s rho c₀ n) - dmSeq T s rho c₀ n))) :=
  rfl

/-- Output signal `T† c_N` returned by DM after `N` iterations. -/
noncomputable def dmOutput (rho : ℝ) (c₀ : EuclideanSpace ℂ (Fin M)) (N : ℕ) :
    EuclideanSpace ℂ (Fin L) :=
  T.moorePenroseInverse (dmSeq T s rho c₀ N)

/-- Definitional unfolding of `dmOutput`. -/
theorem dmOutput_def (rho : ℝ) (c₀ : EuclideanSpace ℂ (Fin M)) (N : ℕ) :
    dmOutput T s rho c₀ N = T.moorePenroseInverse (dmSeq T s rho c₀ N) := rfl

/-- Spectrogram Signal to Noise Ratio (SSNR), `-10 log₁₀ (‖|Tx| - s‖ / ‖s‖)`. -/
noncomputable def ssnr (x : EuclideanSpace ℂ (Fin L)) : ℝ :=
  -10 * Real.logb 10 (signalObj T s x / ‖sVec s‖)

/-- Definitional unfolding of `ssnr`. -/
theorem ssnr_def (x : EuclideanSpace ℂ (Fin L)) :
    ssnr T s x = -10 * Real.logb 10 (signalObj T s x / ‖sVec s‖) := rfl

end OtherAlgorithms

/-! ### Non-vacuity benchmark witness -/

section Witness

/-- Concrete injective linear map `z ↦ (z 0, z 0)` from `ℂ¹` to `ℂ²`. -/
noncomputable def witnessMap :
    EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun z := WithLp.toLp 2 (fun _ ↦ z 0)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- `witnessMap` is injective. -/
theorem witnessMap_injective : Function.Injective witnessMap := by
  intro z w h
  ext i
  rw [Fin.eq_zero i]
  exact congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h

private noncomputable def witnessPseudoInv :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 1) where
  toFun c := WithLp.toLp 2 (fun _ ↦ (c 0 + c 1) / 2)
  map_add' c₁ c₂ := by
    ext
    simp only [PiLp.add_apply]
    ring
  map_smul' a c := by
    ext
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem witnessMap_isMoorePenrose :
    witnessMap.IsMoorePenroseInverse witnessPseudoInv where
  comp_comp_self := LinearMap.ext fun z ↦ by
    ext i
    simp [witnessMap, witnessPseudoInv]
  comp_comp_self' := LinearMap.ext fun c ↦ by
    ext i
    simp [witnessMap, witnessPseudoInv]
  isSymmetric_comp := fun x y ↦ by
    simp only [LinearMap.comp_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, Pi.star_apply, witnessMap, witnessPseudoInv,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hhalf : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
    simp only [div_eq_mul_inv, star_mul', star_add, hhalf]
    ring
  isSymmetric_comp' := by
    have hid : witnessPseudoInv ∘ₗ witnessMap = LinearMap.id := LinearMap.ext fun z ↦ by
      ext i
      rw [Fin.eq_zero i]
      simp [witnessMap, witnessPseudoInv]
    rw [hid]
    exact LinearMap.IsSymmetric.id

/-- Concrete sanity check: projecting `(1, 2)` onto the diagonal subspace `range witnessMap`
produces `(3/2, 3/2)`. -/
theorem projC1_witnessMap_sample :
    projC1 witnessMap (WithLp.toLp 2 ![1, 2]) = WithLp.toLp 2 ![3 / 2, 3 / 2] := by
  have hmp : witnessMap.moorePenroseInverse = witnessPseudoInv :=
    ((LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse witnessMap).1
      witnessMap_isMoorePenrose).symm
  rw [projC1_def, hmp]
  ext i
  fin_cases i <;> simp [witnessMap, witnessPseudoInv] <;> norm_num

end Witness

end Papers.arxiv_2306_12504
