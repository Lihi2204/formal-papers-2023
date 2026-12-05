module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. G. De la Varga, S. Pineda,
   J. M. Morales, and Á. Porras, "Learning-based State Estimation in Distribution Systems with
   Limited Real-Time Measurements", arXiv:2307.16822 (2023-07-31),
   https://arxiv.org/abs/2307.16822. Original paper copyright (c) 2023 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16822.WeightedLeastSquares
public import Papers.arxiv_2307_16822.ACMeasurement
public import Papers.arxiv_2307_16822.MetricsAndModels

/-!
# Physics-Enhanced Learning-Based State Estimation Pipeline

Formalization of the end-to-end learning-based state estimation framework for distribution systems
with limited real-time measurements, connecting weighted least squares (WLS), AC polar measurement
equations, multi-output linear regression, and Euclidean $k$-nearest-neighbor baselines.

## Main declarations

- **Polar-state coordinates and WLS / $k$-NN benchmarks**:
  `Papers.arxiv_2307_16822.polarStateEquiv`, `Papers.arxiv_2307_16822.polarStateMatrix`,
  `Papers.arxiv_2307_16822.IsFullWLS`, `Papers.arxiv_2307_16822.IsUnobservableWLS`,
  `Papers.arxiv_2307_16822.isMeasurementConsistent_of_unobservable`,
  `Papers.arxiv_2307_16822.IsOneNNEstimate`, `Papers.arxiv_2307_16822.IsKNNEstimate`,
  `Papers.arxiv_2307_16822.isOneNNEstimate_iff_isKNNEstimate_one`,
  `Papers.arxiv_2307_16822.exists_isOneNNEstimate`.
- **State forecasting (`SF`, `SF*`) and pseudo-measurement (`PM`, `PM*`) models**:
  `Papers.arxiv_2307_16822.sfDesignMatrix`, `Papers.arxiv_2307_16822.sfAugDesignMatrix`,
  `Papers.arxiv_2307_16822.affinePredict`, `Papers.arxiv_2307_16822.augAffinePredict`,
  `Papers.arxiv_2307_16822.sfDesignMatrix_mul_eq_affinePredict`,
  `Papers.arxiv_2307_16822.sfAugDesignMatrix_mul_eq_augAffinePredict`,
  `Papers.arxiv_2307_16822.augAffinePredict_embedBaseParams`,
  `Papers.arxiv_2307_16822.IsOptimalSFParams`, `Papers.arxiv_2307_16822.sfPredict`,
  `Papers.arxiv_2307_16822.IsOptimalSFStarParams`,
  `Papers.arxiv_2307_16822.sfStarPredict`, `Papers.arxiv_2307_16822.IsOptimalPMParams`,
  `Papers.arxiv_2307_16822.IsPMEstimate`, `Papers.arxiv_2307_16822.IsOptimalPMStarParams`,
  `Papers.arxiv_2307_16822.pmStarWeights`, `Papers.arxiv_2307_16822.pmStarWeights_nonneg`,
  `Papers.arxiv_2307_16822.pmStarWeights_pos_iff`,
  `Papers.arxiv_2307_16822.diagWeightMatrix_sqrt_residualVariance_eq_pmStarWeights`,
  `Papers.arxiv_2307_16822.IsPMStarEstimate`.
- **Zero-mean residuals, dominance, $\Delta\mathrm{RMSE}$, and exact recovery**:
  `Papers.arxiv_2307_16822.pm_zero_mean_residuals`,
  `Papers.arxiv_2307_16822.pmStar_zero_mean_residuals`,
  `Papers.arxiv_2307_16822.sf_zero_mean_residuals`,
  `Papers.arxiv_2307_16822.sfStar_zero_mean_residuals`,
  `Papers.arxiv_2307_16822.pmStar_residualVariance_le_pm`,
  `Papers.arxiv_2307_16822.pmStarWeights_ge_of_pos`,
  `Papers.arxiv_2307_16822.pmStar_dominates_pm_inSample`,
  `Papers.arxiv_2307_16822.sfStar_dominates_sf_inSample`,
  `Papers.arxiv_2307_16822.pm_exact_recovery`,
  `Papers.arxiv_2307_16822.pmStar_exact_recovery`,
  `Papers.arxiv_2307_16822.pmStar_exact_recovery_with_pmStarWeights`.
- **Concrete AC distribution-network witness**:
  `Papers.arxiv_2307_16822.threeBusACPipelineWitness`.

## Source correspondence

From `main.tex` (`arXiv:2307.16822`):

- `\label{eq:wls-se}`, `\label{eq:za_zd_x_relation}` (lines 160–176): `IsFullWLS`,
  `polarStateEquiv`, `polarStateMatrix`.
- `\label{eq:optimal_paramaters}`, `\label{eq:direct}` (lines 178–186): `sfDesignMatrix`,
  `affinePredict`, `IsOptimalSFParams`, `sfPredict`.
- `\label{eq:optimal_paramaters_pseudo}`, `\label{eq:pseudo}` (lines 194–202):
  `IsOptimalPMParams`, `IsPMEstimate`, `pm_exact_recovery`.
- `\label{eq:wls_no_observable}` (lines 208–214): `IsUnobservableWLS`,
  `isMeasurementConsistent_of_unobservable`.
- `\label{eq:optimal_paramaters_improved}`, `\label{eq:direct_improved}` (lines 217–225):
  `sfAugDesignMatrix`, `augAffinePredict`, `IsOptimalSFStarParams`, `sfStarPredict`.
- `\label{eq:optimal_paramaters_pseudo_improved}`,
  `\label{eq:pseudo_improved}` (lines 231–247): `IsOptimalPMStarParams`, `pmStarWeights`,
  `IsPMStarEstimate`, `pmStar_exact_recovery`, `pmStar_exact_recovery_with_pmStarWeights`.
- `\label{sec:setup}`, `\label{tab:improvement_comparative}` (lines 304–399, 476–512):
  `IsOneNNEstimate`, `IsKNNEstimate`, `pm_zero_mean_residuals`, `pmStar_zero_mean_residuals`,
  `sf_zero_mean_residuals`, `sfStar_zero_mean_residuals`, `pmStar_residualVariance_le_pm`,
  `pmStar_dominates_pm_inSample`, `sfStar_dominates_sf_inSample`, `threeBusACPipelineWitness`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2307_16822

/-! ### Polar-State Coordinates and WLS / $k$-NN Benchmarks -/

section PolarCoordinates

variable {Bus K : Type*}

/-- Coordinate equivalence identifying a `PolarState Bus` with the combined vector of bus voltage
magnitudes (`Sum.inl b`) and bus voltage phase angles (`Sum.inr b`). -/
def polarStateEquiv : PolarState Bus ≃ (Bus ⊕ Bus → ℝ) where
  toFun x := Sum.elim x.voltageMag x.voltageAngle
  invFun v := ⟨fun b ↦ v (Sum.inl b), fun b ↦ v (Sum.inr b)⟩
  left_inv x := by ext b <;> rfl
  right_inv v := by ext p; cases p <;> rfl

@[simp, grind =] lemma polarStateEquiv_apply_inl (x : PolarState Bus) (b : Bus) :
    polarStateEquiv x (Sum.inl b) = x.voltageMag b := rfl

@[simp, grind =] lemma polarStateEquiv_apply_inr (x : PolarState Bus) (b : Bus) :
    polarStateEquiv x (Sum.inr b) = x.voltageAngle b := rfl

@[simp, grind =] lemma polarStateEquiv_symm_voltageMag (v : Bus ⊕ Bus → ℝ) (b : Bus) :
    (polarStateEquiv.symm v).voltageMag b = v (Sum.inl b) := rfl

@[simp, grind =] lemma polarStateEquiv_symm_voltageAngle (v : Bus ⊕ Bus → ℝ) (b : Bus) :
    (polarStateEquiv.symm v).voltageAngle b = v (Sum.inr b) := rfl

/-- Batch state matrix stacking the polar coordinates `(V, θ)` of historical states
`xr : K → PolarState Bus` across rows `k : K`. -/
def polarStateMatrix (xr : K → PolarState Bus) : Matrix K (Bus ⊕ Bus) ℝ :=
  Matrix.of fun k ↦ polarStateEquiv (xr k)

lemma polarStateMatrix_def (xr : K → PolarState Bus) :
    polarStateMatrix xr = Matrix.of fun k ↦ polarStateEquiv (xr k) := rfl

@[simp, grind =] lemma polarStateMatrix_apply_inl (xr : K → PolarState Bus) (k : K) (b : Bus) :
    polarStateMatrix xr k (Sum.inl b) = (xr k).voltageMag b := rfl

@[simp, grind =] lemma polarStateMatrix_apply_inr (xr : K → PolarState Bus) (k : K) (b : Bus) :
    polarStateMatrix xr k (Sum.inr b) = (xr k).voltageAngle b := rfl

end PolarCoordinates

section WLSBenchmarks

variable {X ιa ιd : Type*} [Fintype ιa]

/-- Full-measurement weighted least-squares estimator predicate $\hat{x} \in \texttt{wls}(z^a, z^d)$
combining available measurements `(ha, wa, za)` and delayed measurements `(hd, wd, zd)`. Used for
retrospective historical estimation, the observable benchmark (`BN`), and WLS post-processing. -/
def IsFullWLS [Fintype ιd] (ha : X → ιa → ℝ) (hd : X → ιd → ℝ) (wa : ιa → ℝ) (wd : ιd → ℝ)
    (za : ιa → ℝ) (zd : ιd → ℝ) (x : X) : Prop :=
  IsWLSMinimizer (fun y ↦ Sum.elim (ha y) (hd y)) (Sum.elim wa wd) (Sum.elim za zd) x

lemma isFullWLS_def [Fintype ιd] (ha : X → ιa → ℝ) (hd : X → ιd → ℝ) (wa : ιa → ℝ) (wd : ιd → ℝ)
    (za : ιa → ℝ) (zd : ιd → ℝ) (x : X) :
    IsFullWLS ha hd wa wd za zd x ↔
      IsWLSMinimizer (fun y ↦ Sum.elim (ha y) (hd y)) (Sum.elim wa wd) (Sum.elim za zd) x :=
  Iff.rfl

@[simp, grind =] lemma isFullWLS_iff [Fintype ιd] (ha : X → ιa → ℝ) (hd : X → ιd → ℝ)
    (wa : ιa → ℝ) (wd : ιd → ℝ) (za : ιa → ℝ) (zd : ιd → ℝ) (x : X) :
    IsFullWLS ha hd wa wd za zd x ↔
      IsWLSMinimizer (fun y ↦ Sum.elim (ha y) (hd y)) (Sum.elim wa wd) (Sum.elim za zd) x :=
  Iff.rfl

/-- Unobservable real-time weighted least-squares estimator predicate
$\tilde{x} \in \texttt{un}(z^a)$ using only the real-time available measurements `(ha, wa, za)`. -/
def IsUnobservableWLS (ha : X → ιa → ℝ) (wa : ιa → ℝ) (za : ιa → ℝ) (xTil : X) : Prop :=
  IsWLSMinimizer ha wa za xTil

lemma isUnobservableWLS_def (ha : X → ιa → ℝ) (wa : ιa → ℝ) (za : ιa → ℝ) (xTil : X) :
    IsUnobservableWLS ha wa za xTil ↔ IsWLSMinimizer ha wa za xTil := Iff.rfl

@[simp, grind =] lemma isUnobservableWLS_iff (ha : X → ιa → ℝ) (wa : ιa → ℝ) (za : ιa → ℝ)
    (xTil : X) :
    IsUnobservableWLS ha wa za xTil ↔ IsWLSMinimizer ha wa za xTil := Iff.rfl

/-- Any unobservable WLS solution `xTil` for realizable real-time measurements
`za ∈ Set.range ha` yields delayed pseudo-measurements `hd xTil` that are jointly consistent with
`(ha, hd)` and achieve zero full WLS objective at `xTil`. -/
theorem isMeasurementConsistent_of_unobservable [Fintype ιd] {ha : X → ιa → ℝ} (hd : X → ιd → ℝ)
    {wa : ιa → ℝ} {wd : ιd → ℝ} (hwa : ∀ i, 0 < wa i) (hwd : ∀ j, 0 ≤ wd j) {za : ιa → ℝ}
    (hza : za ∈ Set.range ha) {xTil : X} (hxTil : IsUnobservableWLS ha wa za xTil) :
    ha xTil = za ∧
      IsMeasurementConsistent ha hd za (hd xTil) ∧
      IsFullWLS ha hd wa wd za (hd xTil) xTil ∧
      wlsObjective (fun x ↦ Sum.elim (ha x) (hd x)) (Sum.elim wa wd)
        (Sum.elim za (hd xTil)) xTil = 0 :=
  isMeasurementConsistent_of_unobservableWLS hd hwa hwd hza
    ((isUnobservableWLS_iff _ _ _ _).mp hxTil)

end WLSBenchmarks

section KNNBenchmarks

variable {K ιa ιx : Type*} [Fintype ιa]

/-- `1-NN` state forecasting baseline: `xhat` equals the historical state `trainX k₀` of a
Euclidean nearest neighbor `k₀` of query measurement `za'` among `trainZa`. -/
def IsOneNNEstimate (trainZa : K → ιa → ℝ) (trainX : K → ιx → ℝ) (za' : ιa → ℝ)
    (xhat : ιx → ℝ) : Prop :=
  ∃ k₀ : K, IsNearestNeighbor trainZa za' k₀ ∧ xhat = trainX k₀

@[simp, grind =] lemma isOneNNEstimate_iff (trainZa : K → ιa → ℝ) (trainX : K → ιx → ℝ)
    (za' : ιa → ℝ) (xhat : ιx → ℝ) :
    IsOneNNEstimate trainZa trainX za' xhat ↔
      ∃ k₀ : K, IsNearestNeighbor trainZa za' k₀ ∧ xhat = trainX k₀ := Iff.rfl

/-- `k-NN` state forecasting baseline (including `20-NN` at `kCard = 20`): `xhat` is the coordinate
average `knnAverage S trainX` over a `kCard`-element nearest-neighbor subset `S : Finset K`. -/
def IsKNNEstimate (kCard : ℕ) (trainZa : K → ιa → ℝ) (trainX : K → ιx → ℝ) (za' : ιa → ℝ)
    (xhat : ιx → ℝ) : Prop :=
  ∃ S : Finset K, S.card = kCard ∧
    (∀ k ∈ S, ∀ k' ∉ S, sqDistVec za' (trainZa k) ≤ sqDistVec za' (trainZa k')) ∧
    xhat = knnAverage S trainX

@[simp, grind =] lemma isKNNEstimate_iff (kCard : ℕ) (trainZa : K → ιa → ℝ) (trainX : K → ιx → ℝ)
    (za' : ιa → ℝ) (xhat : ιx → ℝ) :
    IsKNNEstimate kCard trainZa trainX za' xhat ↔
      ∃ S : Finset K, S.card = kCard ∧
        (∀ k ∈ S, ∀ k' ∉ S, sqDistVec za' (trainZa k) ≤ sqDistVec za' (trainZa k')) ∧
        xhat = knnAverage S trainX := Iff.rfl

/-- The `1-NN` estimator coincides with the `k-NN` estimator at `kCard = 1`. -/
theorem isOneNNEstimate_iff_isKNNEstimate_one (trainZa : K → ιa → ℝ) (trainX : K → ιx → ℝ)
    (za' : ιa → ℝ) (xhat : ιx → ℝ) :
    IsOneNNEstimate trainZa trainX za' xhat ↔ IsKNNEstimate 1 trainZa trainX za' xhat := by
  classical
  constructor
  · rintro ⟨k₀, hnn, rfl⟩
    refine ⟨{k₀}, Finset.card_singleton k₀, fun k hk k' _ ↦ ?_, (knnAverage_singleton k₀ _).symm⟩
    rw [Finset.mem_singleton.mp hk]
    exact (isNearestNeighbor_iff trainZa za' k₀).mp hnn k'
  · rintro ⟨S, hcard, hmin, rfl⟩
    obtain ⟨k₀, rfl⟩ := Finset.card_eq_one.mp hcard
    refine ⟨k₀, (isNearestNeighbor_iff trainZa za' k₀).mpr fun k' ↦ ?_, knnAverage_singleton k₀ _⟩
    by_cases hk' : k' = k₀
    · subst hk'; exact le_rfl
    · exact hmin k₀ (Finset.mem_singleton_self k₀) k' (by simp [hk'])

/-- Every finite nonempty training set admits at least one `1-NN` state estimate for any query
measurement `za'`. -/
theorem exists_isOneNNEstimate [Finite K] [Nonempty K] (trainZa : K → ιa → ℝ)
    (trainX : K → ιx → ℝ) (za' : ιa → ℝ) :
    ∃ xhat : ιx → ℝ, IsOneNNEstimate trainZa trainX za' xhat := by
  obtain ⟨k₀, hk₀⟩ := exists_isNearestNeighbor trainZa za'
  exact ⟨trainX k₀, k₀, hk₀, rfl⟩

end KNNBenchmarks

/-! ### Affine Design Matrices, Predictors, and Learning Pipeline (`SF`, `SF*`, `PM`, `PM*`) -/

section AffineDesignAndPredictors

variable {K ιa ιd Q : Type*}

/-- Intercept-augmented affine design matrix `[1  z^a] : Matrix K (Unit ⊕ ιa) ℝ` constructed from
historical real-time measurements `za : K → ιa → ℝ`. -/
def sfDesignMatrix (za : K → ιa → ℝ) : Matrix K (Unit ⊕ ιa) ℝ :=
  Matrix.of fun k ↦ Sum.elim (fun _ ↦ 1) (za k)

lemma sfDesignMatrix_def (za : K → ιa → ℝ) :
    sfDesignMatrix za = Matrix.of fun k ↦ Sum.elim (fun _ ↦ 1) (za k) := rfl

@[simp, grind =] lemma sfDesignMatrix_apply_inl (za : K → ιa → ℝ) (k : K) (u : Unit) :
    sfDesignMatrix za k (Sum.inl u) = 1 := rfl

@[simp, grind =] lemma sfDesignMatrix_apply_inr (za : K → ιa → ℝ) (k : K) (i : ιa) :
    sfDesignMatrix za k (Sum.inr i) = za k i := rfl

/-- Physics-enhanced design matrix `[1  z^a  \tilde{z}^d]` appending unobservable-WLS
pseudo-measurements `tildeZd : K → ιd → ℝ` to `sfDesignMatrix za`. -/
def sfAugDesignMatrix (za : K → ιa → ℝ) (tildeZd : K → ιd → ℝ) :
    Matrix K ((Unit ⊕ ιa) ⊕ ιd) ℝ :=
  augDesignMatrix (sfDesignMatrix za) (Matrix.of tildeZd)

lemma sfAugDesignMatrix_def (za : K → ιa → ℝ) (tildeZd : K → ιd → ℝ) :
    sfAugDesignMatrix za tildeZd = augDesignMatrix (sfDesignMatrix za) (Matrix.of tildeZd) := rfl

@[simp, grind =] lemma sfAugDesignMatrix_apply_inl (za : K → ιa → ℝ) (tildeZd : K → ιd → ℝ)
    (k : K) (p : Unit ⊕ ιa) :
    sfAugDesignMatrix za tildeZd k (Sum.inl p) = sfDesignMatrix za k p := rfl

@[simp, grind =] lemma sfAugDesignMatrix_apply_inr (za : K → ιa → ℝ) (tildeZd : K → ιd → ℝ)
    (k : K) (j : ιd) :
    sfAugDesignMatrix za tildeZd k (Sum.inr j) = tildeZd k j := rfl

/-- Standard affine linear predictor $z^{a\prime} \mapsto \theta_0 + \sum_i z_i^{a\prime} \theta_i$
for parameter matrix `Θ : Matrix (Unit ⊕ ιa) Q ℝ`. -/
def affinePredict [Fintype ιa] (Θ : Matrix (Unit ⊕ ιa) Q ℝ) (za' : ιa → ℝ) : Q → ℝ :=
  fun q ↦ Θ (Sum.inl ()) q + ∑ i : ιa, za' i * Θ (Sum.inr i) q

lemma affinePredict_def [Fintype ιa] (Θ : Matrix (Unit ⊕ ιa) Q ℝ) (za' : ιa → ℝ) :
    affinePredict Θ za' = fun q ↦ Θ (Sum.inl ()) q + ∑ i : ιa, za' i * Θ (Sum.inr i) q := rfl

@[simp, grind =] lemma affinePredict_apply [Fintype ιa] (Θ : Matrix (Unit ⊕ ιa) Q ℝ)
    (za' : ιa → ℝ) (q : Q) :
    affinePredict Θ za' q = Θ (Sum.inl ()) q + ∑ i : ιa, za' i * Θ (Sum.inr i) q := rfl

/-- Matrix-product entries `(sfDesignMatrix za * Θ) k q` agree with `affinePredict Θ (za k) q`. -/
theorem sfDesignMatrix_mul_eq_affinePredict [Fintype ιa] (za : K → ιa → ℝ)
    (Θ : Matrix (Unit ⊕ ιa) Q ℝ) (k : K) (q : Q) :
    (sfDesignMatrix za * Θ) k q = affinePredict Θ (za k) q := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, affinePredict_apply]
  simp

/-- Physics-enhanced affine linear predictor mapping `(za', tildeZd')` via parameter matrix
`ΘStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) Q ℝ`. -/
def augAffinePredict [Fintype ιa] [Fintype ιd] (ΘStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) Q ℝ)
    (za' : ιa → ℝ) (tildeZd' : ιd → ℝ) : Q → ℝ :=
  fun q ↦ ΘStar (Sum.inl (Sum.inl ())) q +
    (∑ i : ιa, za' i * ΘStar (Sum.inl (Sum.inr i)) q) +
    (∑ j : ιd, tildeZd' j * ΘStar (Sum.inr j) q)

lemma augAffinePredict_def [Fintype ιa] [Fintype ιd] (ΘStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) Q ℝ)
    (za' : ιa → ℝ) (tildeZd' : ιd → ℝ) :
    augAffinePredict ΘStar za' tildeZd' =
      fun q ↦ ΘStar (Sum.inl (Sum.inl ())) q +
        (∑ i : ιa, za' i * ΘStar (Sum.inl (Sum.inr i)) q) +
        (∑ j : ιd, tildeZd' j * ΘStar (Sum.inr j) q) := rfl

@[simp, grind =] lemma augAffinePredict_apply [Fintype ιa] [Fintype ιd]
    (ΘStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) Q ℝ) (za' : ιa → ℝ) (tildeZd' : ιd → ℝ) (q : Q) :
    augAffinePredict ΘStar za' tildeZd' q =
      ΘStar (Sum.inl (Sum.inl ())) q +
        (∑ i : ιa, za' i * ΘStar (Sum.inl (Sum.inr i)) q) +
        (∑ j : ιd, tildeZd' j * ΘStar (Sum.inr j) q) := rfl

/-- Matrix-product entries `(sfAugDesignMatrix za tildeZd * ΘStar) k q` coincide with
`augAffinePredict ΘStar (za k) (tildeZd k) q`. -/
theorem sfAugDesignMatrix_mul_eq_augAffinePredict [Fintype ιa] [Fintype ιd] (za : K → ιa → ℝ)
    (tildeZd : K → ιd → ℝ) (ΘStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) Q ℝ) (k : K) (q : Q) :
    (sfAugDesignMatrix za tildeZd * ΘStar) k q =
      augAffinePredict ΘStar (za k) (tildeZd k) q := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique,
    augAffinePredict_apply]
  simp

/-- Zero-padding base parameters `Θ` via `embedBaseParams` makes `augAffinePredict` reproduce
`affinePredict Θ za'` identically for every extra feature vector `tildeZd'`. -/
theorem augAffinePredict_embedBaseParams [Fintype ιa] [Fintype ιd] (Θ : Matrix (Unit ⊕ ιa) Q ℝ)
    (za' : ιa → ℝ) (tildeZd' : ιd → ℝ) :
    augAffinePredict (embedBaseParams Θ) za' tildeZd' = affinePredict Θ za' := by
  ext q; simp [augAffinePredict_apply, affinePredict_apply]

end AffineDesignAndPredictors

section LearningModels

variable {X K ιa ιd Bus : Type*}

/-- Optimal parameter predicate for linear state forecasting (`SF`): $\omega^*$ minimizes the
in-sample multi-output OLS loss predicting retrospective polar states `xr` from `[1  z^a]`. -/
def IsOptimalSFParams [Fintype K] [Fintype ιa] [Fintype Bus] (za : K → ιa → ℝ)
    (xr : K → PolarState Bus) (ω : Matrix (Unit ⊕ ιa) (Bus ⊕ Bus) ℝ) : Prop :=
  IsMinOn (multiOutputOlsObjective (sfDesignMatrix za) (polarStateMatrix xr)) Set.univ ω

lemma isOptimalSFParams_def [Fintype K] [Fintype ιa] [Fintype Bus] (za : K → ιa → ℝ)
    (xr : K → PolarState Bus) (ω : Matrix (Unit ⊕ ιa) (Bus ⊕ Bus) ℝ) :
    IsOptimalSFParams za xr ω ↔
      IsMinOn (multiOutputOlsObjective (sfDesignMatrix za) (polarStateMatrix xr)) Set.univ ω :=
  Iff.rfl

@[simp, grind =] lemma isOptimalSFParams_iff [Fintype K] [Fintype ιa] [Fintype Bus]
    (za : K → ιa → ℝ) (xr : K → PolarState Bus) (ω : Matrix (Unit ⊕ ιa) (Bus ⊕ Bus) ℝ) :
    IsOptimalSFParams za xr ω ↔
      IsMinOn (multiOutputOlsObjective (sfDesignMatrix za) (polarStateMatrix xr)) Set.univ ω :=
  Iff.rfl

/-- State forecasting (`SF`) polar-state predictor mapping real-time measurements `za'` to a
`PolarState Bus` via `affinePredict ω za'`. -/
def sfPredict [Fintype ιa] (ω : Matrix (Unit ⊕ ιa) (Bus ⊕ Bus) ℝ) (za' : ιa → ℝ) :
    PolarState Bus :=
  polarStateEquiv.symm (affinePredict ω za')

lemma sfPredict_def [Fintype ιa] (ω : Matrix (Unit ⊕ ιa) (Bus ⊕ Bus) ℝ) (za' : ιa → ℝ) :
    sfPredict ω za' = polarStateEquiv.symm (affinePredict ω za') := rfl

@[simp, grind =] lemma polarStateEquiv_sfPredict [Fintype ιa]
    (ω : Matrix (Unit ⊕ ιa) (Bus ⊕ Bus) ℝ) (za' : ιa → ℝ) :
    polarStateEquiv (sfPredict ω za') = affinePredict ω za' :=
  polarStateEquiv.apply_symm_apply _

/-- Optimal parameter predicate for enhanced state forecasting (`SF*`): $\omega^*$ minimizes the
in-sample multi-output OLS loss predicting retrospective polar states `xr` from
`[1  z^a  \tilde{z}^d]`. -/
def IsOptimalSFStarParams [Fintype K] [Fintype ιa] [Fintype ιd] [Fintype Bus] (za : K → ιa → ℝ)
    (tildeZd : K → ιd → ℝ) (xr : K → PolarState Bus)
    (ωStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) (Bus ⊕ Bus) ℝ) : Prop :=
  IsMinOn (multiOutputOlsObjective (sfAugDesignMatrix za tildeZd) (polarStateMatrix xr))
    Set.univ ωStar

lemma isOptimalSFStarParams_def [Fintype K] [Fintype ιa] [Fintype ιd] [Fintype Bus]
    (za : K → ιa → ℝ) (tildeZd : K → ιd → ℝ) (xr : K → PolarState Bus)
    (ωStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) (Bus ⊕ Bus) ℝ) :
    IsOptimalSFStarParams za tildeZd xr ωStar ↔
      IsMinOn (multiOutputOlsObjective (sfAugDesignMatrix za tildeZd) (polarStateMatrix xr))
        Set.univ ωStar := Iff.rfl

@[simp, grind =] lemma isOptimalSFStarParams_iff [Fintype K] [Fintype ιa] [Fintype ιd]
    [Fintype Bus] (za : K → ιa → ℝ) (tildeZd : K → ιd → ℝ) (xr : K → PolarState Bus)
    (ωStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) (Bus ⊕ Bus) ℝ) :
    IsOptimalSFStarParams za tildeZd xr ωStar ↔
      IsMinOn (multiOutputOlsObjective (sfAugDesignMatrix za tildeZd) (polarStateMatrix xr))
        Set.univ ωStar := Iff.rfl

/-- Enhanced state forecasting (`SF*`) polar-state predictor mapping `(za', tildeZd')` to a
`PolarState Bus` via `augAffinePredict ωStar za' tildeZd'`. -/
def sfStarPredict [Fintype ιa] [Fintype ιd] (ωStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) (Bus ⊕ Bus) ℝ)
    (za' : ιa → ℝ) (tildeZd' : ιd → ℝ) : PolarState Bus :=
  polarStateEquiv.symm (augAffinePredict ωStar za' tildeZd')

lemma sfStarPredict_def [Fintype ιa] [Fintype ιd] (ωStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) (Bus ⊕ Bus) ℝ)
    (za' : ιa → ℝ) (tildeZd' : ιd → ℝ) :
    sfStarPredict ωStar za' tildeZd' = polarStateEquiv.symm (augAffinePredict ωStar za' tildeZd') :=
  rfl

@[simp, grind =] lemma polarStateEquiv_sfStarPredict [Fintype ιa] [Fintype ιd]
    (ωStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) (Bus ⊕ Bus) ℝ) (za' : ιa → ℝ) (tildeZd' : ιd → ℝ) :
    polarStateEquiv (sfStarPredict ωStar za' tildeZd') = augAffinePredict ωStar za' tildeZd' :=
  polarStateEquiv.apply_symm_apply _

/-- Optimal parameter predicate for pseudo-measurement regression (`PM`): $\lambda^*$ minimizes the
in-sample multi-output OLS loss predicting delayed measurements `zd` from `[1  z^a]`. -/
def IsOptimalPMParams [Fintype K] [Fintype ιa] [Fintype ιd] (za : K → ιa → ℝ) (zd : K → ιd → ℝ)
    (lam : Matrix (Unit ⊕ ιa) ιd ℝ) : Prop :=
  IsMinOn (multiOutputOlsObjective (sfDesignMatrix za) (Matrix.of zd)) Set.univ lam

lemma isOptimalPMParams_def [Fintype K] [Fintype ιa] [Fintype ιd] (za : K → ιa → ℝ)
    (zd : K → ιd → ℝ) (lam : Matrix (Unit ⊕ ιa) ιd ℝ) :
    IsOptimalPMParams za zd lam ↔
      IsMinOn (multiOutputOlsObjective (sfDesignMatrix za) (Matrix.of zd)) Set.univ lam := Iff.rfl

@[simp, grind =] lemma isOptimalPMParams_iff [Fintype K] [Fintype ιa] [Fintype ιd] (za : K → ιa → ℝ)
    (zd : K → ιd → ℝ) (lam : Matrix (Unit ⊕ ιa) ιd ℝ) :
    IsOptimalPMParams za zd lam ↔
      IsMinOn (multiOutputOlsObjective (sfDesignMatrix za) (Matrix.of zd)) Set.univ lam := Iff.rfl

/-- Pseudo-measurement state estimation predicate (`PM`): `xhat` solves the full WLS problem with
real-time measurements `za'` and inferred pseudo-measurements `affinePredict lam za'`. -/
def IsPMEstimate [Fintype ιa] [Fintype ιd] (ha : X → ιa → ℝ) (hd : X → ιd → ℝ) (wa : ιa → ℝ)
    (wd : ιd → ℝ) (lam : Matrix (Unit ⊕ ιa) ιd ℝ) (za' : ιa → ℝ) (xhat : X) : Prop :=
  IsFullWLS ha hd wa wd za' (affinePredict lam za') xhat

lemma isPMEstimate_def [Fintype ιa] [Fintype ιd] (ha : X → ιa → ℝ) (hd : X → ιd → ℝ) (wa : ιa → ℝ)
    (wd : ιd → ℝ) (lam : Matrix (Unit ⊕ ιa) ιd ℝ) (za' : ιa → ℝ) (xhat : X) :
    IsPMEstimate ha hd wa wd lam za' xhat ↔
      IsFullWLS ha hd wa wd za' (affinePredict lam za') xhat := Iff.rfl

@[simp, grind =] lemma isPMEstimate_iff [Fintype ιa] [Fintype ιd] (ha : X → ιa → ℝ)
    (hd : X → ιd → ℝ) (wa : ιa → ℝ) (wd : ιd → ℝ) (lam : Matrix (Unit ⊕ ιa) ιd ℝ) (za' : ιa → ℝ)
    (xhat : X) :
    IsPMEstimate ha hd wa wd lam za' xhat ↔
      IsFullWLS ha hd wa wd za' (affinePredict lam za') xhat := Iff.rfl

/-- Optimal parameter predicate for enhanced pseudo-measurement regression (`PM*`): $\lambda^*$
minimizes the in-sample multi-output OLS loss predicting delayed measurements `zd` from
`[1  z^a  \tilde{z}^d]`. -/
def IsOptimalPMStarParams [Fintype K] [Fintype ιa] [Fintype ιd] (za : K → ιa → ℝ)
    (tildeZd : K → ιd → ℝ) (zd : K → ιd → ℝ) (lamStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) ιd ℝ) : Prop :=
  IsMinOn (multiOutputOlsObjective (sfAugDesignMatrix za tildeZd) (Matrix.of zd)) Set.univ lamStar

lemma isOptimalPMStarParams_def [Fintype K] [Fintype ιa] [Fintype ιd] (za : K → ιa → ℝ)
    (tildeZd : K → ιd → ℝ) (zd : K → ιd → ℝ) (lamStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) ιd ℝ) :
    IsOptimalPMStarParams za tildeZd zd lamStar ↔
      IsMinOn (multiOutputOlsObjective (sfAugDesignMatrix za tildeZd) (Matrix.of zd))
        Set.univ lamStar := Iff.rfl

@[simp, grind =] lemma isOptimalPMStarParams_iff [Fintype K] [Fintype ιa] [Fintype ιd]
    (za : K → ιa → ℝ) (tildeZd : K → ιd → ℝ) (zd : K → ιd → ℝ)
    (lamStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) ιd ℝ) :
    IsOptimalPMStarParams za tildeZd zd lamStar ↔
      IsMinOn (multiOutputOlsObjective (sfAugDesignMatrix za tildeZd) (Matrix.of zd))
        Set.univ lamStar := Iff.rfl

/-- Inverse empirical residual-variance precision weights for enhanced pseudo-measurements (`PM*`),
setting $w_j^* = (\hat{\sigma}_j^2)^{-1}$ from the training residuals (totalized to `0` if
`residualVariance = 0`). -/
noncomputable def pmStarWeights [Fintype K] [Fintype ιa] [Fintype ιd] (za : K → ιa → ℝ)
    (tildeZd : K → ιd → ℝ) (zd : K → ιd → ℝ) (lamStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) ιd ℝ)
    (j : ιd) : ℝ :=
  (residualVariance (sfAugDesignMatrix za tildeZd) (Matrix.of zd) lamStar j)⁻¹

lemma pmStarWeights_def [Fintype K] [Fintype ιa] [Fintype ιd] (za : K → ιa → ℝ)
    (tildeZd : K → ιd → ℝ) (zd : K → ιd → ℝ) (lamStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) ιd ℝ) :
    pmStarWeights za tildeZd zd lamStar =
      fun j ↦ (residualVariance (sfAugDesignMatrix za tildeZd) (Matrix.of zd) lamStar j)⁻¹ := rfl

@[simp, grind =] lemma pmStarWeights_apply [Fintype K] [Fintype ιa] [Fintype ιd] (za : K → ιa → ℝ)
    (tildeZd : K → ιd → ℝ) (zd : K → ιd → ℝ) (lamStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) ιd ℝ)
    (j : ιd) :
    pmStarWeights za tildeZd zd lamStar j =
      (residualVariance (sfAugDesignMatrix za tildeZd) (Matrix.of zd) lamStar j)⁻¹ := rfl

/-- The empirical precision weights `pmStarWeights` are unconditionally nonnegative. -/
theorem pmStarWeights_nonneg [Fintype K] [Fintype ιa] [Fintype ιd] (za : K → ιa → ℝ)
    (tildeZd : K → ιd → ℝ) (zd : K → ιd → ℝ) (lamStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) ιd ℝ)
    (j : ιd) : 0 ≤ pmStarWeights za tildeZd zd lamStar j :=
  inv_nonneg.mpr (residualVariance_nonneg _ _ _ j)

/-- Under totalized real inversion (`0⁻¹ = 0`), `pmStarWeights ... j` is strictly positive if and
only if the empirical residual variance on delayed measurement `j` is strictly positive. -/
theorem pmStarWeights_pos_iff [Fintype K] [Fintype ιa] [Fintype ιd] (za : K → ιa → ℝ)
    (tildeZd : K → ιd → ℝ) (zd : K → ιd → ℝ) (lamStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) ιd ℝ)
    (j : ιd) :
    0 < pmStarWeights za tildeZd zd lamStar j ↔
      0 < residualVariance (sfAugDesignMatrix za tildeZd) (Matrix.of zd) lamStar j :=
  inv_pos

/-- The diagonal inverse-variance matrix `diagWeightMatrix` formed from the empirical residual
standard deviations $\sqrt{\hat{\sigma}_j^2}$ agrees on the diagonal with `pmStarWeights`. -/
theorem diagWeightMatrix_sqrt_residualVariance_eq_pmStarWeights [Fintype K] [Fintype ιa]
    [Fintype ιd] [DecidableEq ιd] (za : K → ιa → ℝ) (tildeZd : K → ιd → ℝ) (zd : K → ιd → ℝ)
    (lamStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) ιd ℝ) (j : ιd) :
    diagWeightMatrix (fun r ↦
        √(residualVariance (sfAugDesignMatrix za tildeZd) (Matrix.of zd) lamStar r)) j j =
      pmStarWeights za tildeZd zd lamStar j := by
  rw [diagWeightMatrix_apply_same,
    Real.sq_sqrt (residualVariance_nonneg _ _ _ j), pmStarWeights_apply]

/-- Enhanced pseudo-measurement state estimation predicate (`PM*`): `xhat` solves the full WLS
problem with real-time measurements `za'`, physics-enhanced pseudo-measurements
`augAffinePredict lamStar za' tildeZd'`, and delayed weights `wdStar`. -/
def IsPMStarEstimate [Fintype ιa] [Fintype ιd] (ha : X → ιa → ℝ) (hd : X → ιd → ℝ) (wa : ιa → ℝ)
    (wdStar : ιd → ℝ) (lamStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) ιd ℝ) (za' : ιa → ℝ)
    (tildeZd' : ιd → ℝ) (xhat : X) : Prop :=
  IsFullWLS ha hd wa wdStar za' (augAffinePredict lamStar za' tildeZd') xhat

lemma isPMStarEstimate_def [Fintype ιa] [Fintype ιd] (ha : X → ιa → ℝ) (hd : X → ιd → ℝ)
    (wa : ιa → ℝ) (wdStar : ιd → ℝ) (lamStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) ιd ℝ) (za' : ιa → ℝ)
    (tildeZd' : ιd → ℝ) (xhat : X) :
    IsPMStarEstimate ha hd wa wdStar lamStar za' tildeZd' xhat ↔
      IsFullWLS ha hd wa wdStar za' (augAffinePredict lamStar za' tildeZd') xhat := Iff.rfl

@[simp, grind =] lemma isPMStarEstimate_iff [Fintype ιa] [Fintype ιd] (ha : X → ιa → ℝ)
    (hd : X → ιd → ℝ) (wa : ιa → ℝ) (wdStar : ιd → ℝ) (lamStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) ιd ℝ)
    (za' : ιa → ℝ) (tildeZd' : ιd → ℝ) (xhat : X) :
    IsPMStarEstimate ha hd wa wdStar lamStar za' tildeZd' xhat ↔
      IsFullWLS ha hd wa wdStar za' (augAffinePredict lamStar za' tildeZd') xhat := Iff.rfl

end LearningModels

/-! ### Zero-Mean Residuals, Feature-Augmentation Dominance, and Exact Recovery -/

section PipelineTheorems

variable {X K ιa ιd Bus : Type*} [Fintype K] [Fintype ιa] [Fintype ιd]

/-- Unconditional zero sample-mean training residuals for `PM` on every delayed measurement `j`. -/
theorem pm_zero_mean_residuals {za : K → ιa → ℝ} {zd : K → ιd → ℝ}
    {lam : Matrix (Unit ⊕ ιa) ιd ℝ} (hmin : IsOptimalPMParams za zd lam) (j : ιd) :
    ∑ k : K, (zd k j - affinePredict lam (za k) j) = 0 := by
  have h := sum_multiOutputOlsResidual_eq_zero (p₀ := Sum.inl ()) (fun _ ↦ rfl)
    ((isOptimalPMParams_iff za zd lam).mp hmin) j
  simpa only [Matrix.of_apply, sfDesignMatrix_mul_eq_affinePredict] using h

/-- Unconditional zero sample-mean training residuals for `PM*` on every delayed measurement `j`. -/
theorem pmStar_zero_mean_residuals {za : K → ιa → ℝ} {tildeZd : K → ιd → ℝ} {zd : K → ιd → ℝ}
    {lamStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) ιd ℝ}
    (hmin : IsOptimalPMStarParams za tildeZd zd lamStar) (j : ιd) :
    ∑ k : K, (zd k j - augAffinePredict lamStar (za k) (tildeZd k) j) = 0 := by
  have h := sum_multiOutputOlsResidual_eq_zero (p₀ := Sum.inl (Sum.inl ())) (fun _ ↦ rfl)
    ((isOptimalPMStarParams_iff za tildeZd zd lamStar).mp hmin) j
  simpa only [Matrix.of_apply, sfAugDesignMatrix_mul_eq_augAffinePredict] using h

/-- Unconditional zero sample-mean training residuals for `SF` on both voltage magnitudes and
voltage phase angles at every bus `b`. -/
theorem sf_zero_mean_residuals [Fintype Bus] {za : K → ιa → ℝ} {xr : K → PolarState Bus}
    {ω : Matrix (Unit ⊕ ιa) (Bus ⊕ Bus) ℝ} (hmin : IsOptimalSFParams za xr ω) (b : Bus) :
    (∑ k : K, ((xr k).voltageMag b - (sfPredict ω (za k)).voltageMag b)) = 0 ∧
      (∑ k : K, ((xr k).voltageAngle b - (sfPredict ω (za k)).voltageAngle b)) = 0 := by
  have hmag := sum_multiOutputOlsResidual_eq_zero (p₀ := Sum.inl ()) (fun _ ↦ rfl)
    ((isOptimalSFParams_iff za xr ω).mp hmin) (Sum.inl b)
  have hang := sum_multiOutputOlsResidual_eq_zero (p₀ := Sum.inl ()) (fun _ ↦ rfl)
    ((isOptimalSFParams_iff za xr ω).mp hmin) (Sum.inr b)
  exact ⟨by simpa only [polarStateMatrix_apply_inl, sfDesignMatrix_mul_eq_affinePredict,
      sfPredict_def, polarStateEquiv_symm_voltageMag] using hmag,
    by simpa only [polarStateMatrix_apply_inr, sfDesignMatrix_mul_eq_affinePredict, sfPredict_def,
      polarStateEquiv_symm_voltageAngle] using hang⟩

/-- Unconditional zero sample-mean training residuals for `SF*` on both voltage magnitudes and
voltage phase angles at every bus `b`. -/
theorem sfStar_zero_mean_residuals [Fintype Bus] {za : K → ιa → ℝ} {tildeZd : K → ιd → ℝ}
    {xr : K → PolarState Bus} {ωStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) (Bus ⊕ Bus) ℝ}
    (hmin : IsOptimalSFStarParams za tildeZd xr ωStar) (b : Bus) :
    (∑ k : K, ((xr k).voltageMag b - (sfStarPredict ωStar (za k) (tildeZd k)).voltageMag b)) = 0 ∧
      (∑ k : K, ((xr k).voltageAngle b -
        (sfStarPredict ωStar (za k) (tildeZd k)).voltageAngle b)) = 0 := by
  have hmag := sum_multiOutputOlsResidual_eq_zero (p₀ := Sum.inl (Sum.inl ())) (fun _ ↦ rfl)
    ((isOptimalSFStarParams_iff za tildeZd xr ωStar).mp hmin) (Sum.inl b)
  have hang := sum_multiOutputOlsResidual_eq_zero (p₀ := Sum.inl (Sum.inl ())) (fun _ ↦ rfl)
    ((isOptimalSFStarParams_iff za tildeZd xr ωStar).mp hmin) (Sum.inr b)
  exact ⟨by simpa only [polarStateMatrix_apply_inl, sfAugDesignMatrix_mul_eq_augAffinePredict,
      sfStarPredict_def, polarStateEquiv_symm_voltageMag] using hmag,
    by simpa only [polarStateMatrix_apply_inr, sfAugDesignMatrix_mul_eq_augAffinePredict,
      sfStarPredict_def, polarStateEquiv_symm_voltageAngle] using hang⟩

/-- Coordinatewise residual-variance dominance of `PM*` over `PM`: on every delayed measurement `j`,
an optimal enhanced regression achieves residual variance no higher than any standard `PM` model. -/
theorem pmStar_residualVariance_le_pm {za : K → ιa → ℝ} {tildeZd : K → ιd → ℝ} {zd : K → ιd → ℝ}
    {lamStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) ιd ℝ}
    (hminStar : IsOptimalPMStarParams za tildeZd zd lamStar) (lam : Matrix (Unit ⊕ ιa) ιd ℝ)
    (j : ιd) :
    residualVariance (sfAugDesignMatrix za tildeZd) (Matrix.of zd) lamStar j ≤
      residualVariance (sfDesignMatrix za) (Matrix.of zd) lam j :=
  residualVariance_aug_le_base ((isOptimalPMStarParams_iff za tildeZd zd lamStar).mp hminStar) lam j

/-- Whenever `PM*` has strictly positive residual variance on delayed measurement `j`, its inverse
variance precision weight is at least that of any standard `PM` model. -/
theorem pmStarWeights_ge_of_pos {za : K → ιa → ℝ} {tildeZd : K → ιd → ℝ} {zd : K → ιd → ℝ}
    {lamStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) ιd ℝ}
    (hminStar : IsOptimalPMStarParams za tildeZd zd lamStar) (lam : Matrix (Unit ⊕ ιa) ιd ℝ)
    {j : ιd} (hpos : 0 < residualVariance (sfAugDesignMatrix za tildeZd) (Matrix.of zd) lamStar j) :
    (residualVariance (sfDesignMatrix za) (Matrix.of zd) lam j)⁻¹ ≤
      pmStarWeights za tildeZd zd lamStar j := by
  rw [pmStarWeights_apply]
  exact inv_anti₀ hpos (pmStar_residualVariance_le_pm hminStar lam j)

/-- In-sample dominance and exact strict improvement characterization comparing `PM*` to `PM` on
delayed measurements `zd`: `PM*` attains no higher OLS loss and nonnegative `deltaRMSE`, with
strict improvement `0 < deltaRMSE` on nonempty `(K, ιd)` if and only if the unobservable-WLS
features `tildeZd` are not orthogonal to the `PM` residual matrix. -/
theorem pmStar_dominates_pm_inSample [Nonempty K] [Nonempty ιd] {za : K → ιa → ℝ}
    {tildeZd : K → ιd → ℝ} {zd : K → ιd → ℝ} {lam : Matrix (Unit ⊕ ιa) ιd ℝ}
    {lamStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) ιd ℝ}
    (hmin : IsOptimalPMParams za zd lam) (hminStar : IsOptimalPMStarParams za tildeZd zd lamStar) :
    multiOutputOlsObjective (sfAugDesignMatrix za tildeZd) (Matrix.of zd) lamStar ≤
        multiOutputOlsObjective (sfDesignMatrix za) (Matrix.of zd) lam ∧
      0 ≤ deltaRMSE (matrixRMSE (Matrix.of zd) (Matrix.of fun k ↦ affinePredict lam (za k)))
        (matrixRMSE (Matrix.of zd)
          (Matrix.of fun k ↦ augAffinePredict lamStar (za k) (tildeZd k))) ∧
      (0 < deltaRMSE (matrixRMSE (Matrix.of zd) (Matrix.of fun k ↦ affinePredict lam (za k)))
          (matrixRMSE (Matrix.of zd)
            (Matrix.of fun k ↦ augAffinePredict lamStar (za k) (tildeZd k))) ↔
        (Matrix.of tildeZd)ᵀ * (Matrix.of zd - sfDesignMatrix za * lam) ≠ 0) := by
  have hbase_fit : (Matrix.of fun k ↦ affinePredict lam (za k)) = sfDesignMatrix za * lam := by
    ext k j; exact (sfDesignMatrix_mul_eq_affinePredict za lam k j).symm
  have haug_fit : (Matrix.of fun k ↦ augAffinePredict lamStar (za k) (tildeZd k)) =
      sfAugDesignMatrix za tildeZd * lamStar := by
    ext k j; exact (sfAugDesignMatrix_mul_eq_augAffinePredict za tildeZd lamStar k j).symm
  rw [hbase_fit, haug_fit]
  have hmin' := (isOptimalPMParams_iff za zd lam).mp hmin
  have hminStar' := (isOptimalPMStarParams_iff za tildeZd zd lamStar).mp hminStar
  exact ⟨multiOutputOlsObjective_aug_le_base hminStar' lam,
    deltaRMSE_nonneg_of_aug_ols hminStar' lam,
    deltaRMSE_pos_iff_of_aug_ols hmin' hminStar'⟩

/-- In-sample dominance and exact strict improvement characterization comparing `SF*` to `SF` on
retrospective polar states `xr`: `SF*` attains no higher joint OLS loss, nonnegative `deltaRMSE` on
voltage magnitudes, voltage angles, and full polar states, and strictly positive joint `deltaRMSE`
if and only if `tildeZd` is not orthogonal to the `SF` state residual matrix. -/
theorem sfStar_dominates_sf_inSample [Fintype Bus] [Nonempty K] [Nonempty Bus] {za : K → ιa → ℝ}
    {tildeZd : K → ιd → ℝ} {xr : K → PolarState Bus} {ω : Matrix (Unit ⊕ ιa) (Bus ⊕ Bus) ℝ}
    {ωStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) (Bus ⊕ Bus) ℝ}
    (hmin : IsOptimalSFParams za xr ω) (hminStar : IsOptimalSFStarParams za tildeZd xr ωStar) :
    multiOutputOlsObjective (sfAugDesignMatrix za tildeZd) (polarStateMatrix xr) ωStar ≤
        multiOutputOlsObjective (sfDesignMatrix za) (polarStateMatrix xr) ω ∧
      0 ≤ deltaRMSE
        (matrixRMSE (Matrix.of fun k b ↦ (xr k).voltageMag b)
          (Matrix.of fun k b ↦ (sfPredict ω (za k)).voltageMag b))
        (matrixRMSE (Matrix.of fun k b ↦ (xr k).voltageMag b)
          (Matrix.of fun k b ↦ (sfStarPredict ωStar (za k) (tildeZd k)).voltageMag b)) ∧
      0 ≤ deltaRMSE
        (matrixRMSE (Matrix.of fun k b ↦ (xr k).voltageAngle b)
          (Matrix.of fun k b ↦ (sfPredict ω (za k)).voltageAngle b))
        (matrixRMSE (Matrix.of fun k b ↦ (xr k).voltageAngle b)
          (Matrix.of fun k b ↦ (sfStarPredict ωStar (za k) (tildeZd k)).voltageAngle b)) ∧
      (0 < deltaRMSE
          (matrixRMSE (polarStateMatrix xr) (polarStateMatrix fun k ↦ sfPredict ω (za k)))
          (matrixRMSE (polarStateMatrix xr)
            (polarStateMatrix fun k ↦ sfStarPredict ωStar (za k) (tildeZd k))) ↔
        (Matrix.of tildeZd)ᵀ * (polarStateMatrix xr - sfDesignMatrix za * ω) ≠ 0) := by
  have hmin' := (isOptimalSFParams_iff za xr ω).mp hmin
  have hminStar' := (isOptimalSFStarParams_iff za tildeZd xr ωStar).mp hminStar
  have hcard_pos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcol_sq : ∀ q : Bus ⊕ Bus,
      (∑ k : K, (polarStateMatrix xr k q - (sfAugDesignMatrix za tildeZd * ωStar) k q) ^ 2) ≤
        ∑ k : K, (polarStateMatrix xr k q - (sfDesignMatrix za * ω) k q) ^ 2 := fun q ↦ by
    have hrv := residualVariance_aug_le_base hminStar' ω q
    rw [residualVariance_apply, residualVariance_apply,
      div_le_div_iff_of_pos_right hcard_pos] at hrv
    exact hrv
  have hmag_le :
      (∑ k : K, ∑ b : Bus,
          ((xr k).voltageMag b - (sfStarPredict ωStar (za k) (tildeZd k)).voltageMag b) ^ 2) ≤
        ∑ k : K, ∑ b : Bus, ((xr k).voltageMag b - (sfPredict ω (za k)).voltageMag b) ^ 2 := by
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    simpa only [polarStateMatrix_apply_inl, sfDesignMatrix_mul_eq_affinePredict,
      sfAugDesignMatrix_mul_eq_augAffinePredict, sfPredict_def, sfStarPredict_def,
      polarStateEquiv_symm_voltageMag] using hcol_sq (Sum.inl b)
  have hang_le :
      (∑ k : K, ∑ b : Bus,
          ((xr k).voltageAngle b - (sfStarPredict ωStar (za k) (tildeZd k)).voltageAngle b) ^ 2) ≤
        ∑ k : K, ∑ b : Bus, ((xr k).voltageAngle b - (sfPredict ω (za k)).voltageAngle b) ^ 2 := by
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    simpa only [polarStateMatrix_apply_inr, sfDesignMatrix_mul_eq_affinePredict,
      sfAugDesignMatrix_mul_eq_augAffinePredict, sfPredict_def, sfStarPredict_def,
      polarStateEquiv_symm_voltageAngle] using hcol_sq (Sum.inr b)
  have hbase_mat : (polarStateMatrix fun k ↦ sfPredict ω (za k)) = sfDesignMatrix za * ω := by
    ext k q
    rw [polarStateMatrix_def, Matrix.of_apply, polarStateEquiv_sfPredict,
      sfDesignMatrix_mul_eq_affinePredict]
  have haug_mat : (polarStateMatrix fun k ↦ sfStarPredict ωStar (za k) (tildeZd k)) =
      sfAugDesignMatrix za tildeZd * ωStar := by
    ext k q
    rw [polarStateMatrix_def, Matrix.of_apply, polarStateEquiv_sfStarPredict,
      sfAugDesignMatrix_mul_eq_augAffinePredict]
  have hmag_rmse : 0 ≤ deltaRMSE
      (matrixRMSE (Matrix.of fun k b ↦ (xr k).voltageMag b)
        (Matrix.of fun k b ↦ (sfPredict ω (za k)).voltageMag b))
      (matrixRMSE (Matrix.of fun k b ↦ (xr k).voltageMag b)
        (Matrix.of fun k b ↦ (sfStarPredict ωStar (za k) (tildeZd k)).voltageMag b)) := by
    rw [deltaRMSE_nonneg_iff]
    exact matrixRMSE_le_of_sum_sq_le (by simpa only [Matrix.of_apply] using hmag_le)
  have hang_rmse : 0 ≤ deltaRMSE
      (matrixRMSE (Matrix.of fun k b ↦ (xr k).voltageAngle b)
        (Matrix.of fun k b ↦ (sfPredict ω (za k)).voltageAngle b))
      (matrixRMSE (Matrix.of fun k b ↦ (xr k).voltageAngle b)
        (Matrix.of fun k b ↦ (sfStarPredict ωStar (za k) (tildeZd k)).voltageAngle b)) := by
    rw [deltaRMSE_nonneg_iff]
    exact matrixRMSE_le_of_sum_sq_le (by simpa only [Matrix.of_apply] using hang_le)
  refine ⟨multiOutputOlsObjective_aug_le_base hminStar' ω, hmag_rmse, hang_rmse, ?_⟩
  rw [hbase_mat, haug_mat]
  exact deltaRMSE_pos_iff_of_aug_ols hmin' hminStar'

omit [Fintype ιa] [Fintype ιd] in
private lemma sum_elim_pos {wa : ιa → ℝ} {wd : ιd → ℝ} (hwa : ∀ i, 0 < wa i)
    (hwd : ∀ j, 0 < wd j) (idx : ιa ⊕ ιd) : 0 < Sum.elim wa wd idx := by
  cases idx with
  | inl i => exact hwa i
  | inr j => exact hwd j

/-- Exact full-observability state recovery for `PM`: under strictly positive weights and injective
combined measurement map `(ha, hd)`, whenever `za' = ha xTrue` and the predicted pseudo-measurements
`affinePredict lam za'` match `hd xTrue`, `xTrue` is the unique global `PM` state estimate. -/
theorem pm_exact_recovery {ha : X → ιa → ℝ} {hd : X → ιd → ℝ} {wa : ιa → ℝ} {wd : ιd → ℝ}
    (hwa : ∀ i, 0 < wa i) (hwd : ∀ j, 0 < wd j)
    (hinj : Function.Injective fun x ↦ Sum.elim (ha x) (hd x))
    {lam : Matrix (Unit ⊕ ιa) ιd ℝ} {za' : ιa → ℝ} {xTrue : X}
    (hza : ha xTrue = za') (hzd : affinePredict lam za' = hd xTrue) (xhat : X) :
    IsPMEstimate ha hd wa wd lam za' xhat ↔ xhat = xTrue := by
  have hmem : Sum.elim za' (affinePredict lam za') ∈ Set.range fun x ↦ Sum.elim (ha x) (hd x) :=
    ⟨xTrue, by dsimp only; rw [hza, hzd]⟩
  rw [isPMEstimate_iff, isFullWLS_iff,
    isWLSMinimizer_iff_eq_of_mem_range (sum_elim_pos hwa hwd) hmem]
  exact ⟨fun h ↦ hinj (h.trans (by dsimp only; rw [hza, hzd])), fun h ↦ by rw [h, hza, hzd]⟩

/-- Exact full-observability state recovery for `PM*`: under strictly positive weights and injective
combined measurement map `(ha, hd)`, whenever `za' = ha xTrue` and the physics-enhanced
pseudo-measurements `augAffinePredict lamStar za' tildeZd'` match `hd xTrue`, `xTrue` is the unique
global `PM*` state estimate. -/
theorem pmStar_exact_recovery {ha : X → ιa → ℝ} {hd : X → ιd → ℝ} {wa : ιa → ℝ} {wdStar : ιd → ℝ}
    (hwa : ∀ i, 0 < wa i) (hwd : ∀ j, 0 < wdStar j)
    (hinj : Function.Injective fun x ↦ Sum.elim (ha x) (hd x))
    {lamStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) ιd ℝ} {za' : ιa → ℝ} {tildeZd' : ιd → ℝ} {xTrue : X}
    (hza : ha xTrue = za') (hzd : augAffinePredict lamStar za' tildeZd' = hd xTrue) (xhat : X) :
    IsPMStarEstimate ha hd wa wdStar lamStar za' tildeZd' xhat ↔ xhat = xTrue := by
  have hmem : Sum.elim za' (augAffinePredict lamStar za' tildeZd') ∈
      Set.range fun x ↦ Sum.elim (ha x) (hd x) := ⟨xTrue, by dsimp only; rw [hza, hzd]⟩
  rw [isPMStarEstimate_iff, isFullWLS_iff,
    isWLSMinimizer_iff_eq_of_mem_range (sum_elim_pos hwa hwd) hmem]
  exact ⟨fun h ↦ hinj (h.trans (by dsimp only; rw [hza, hzd])), fun h ↦ by rw [h, hza, hzd]⟩

/-- Specialization of `pmStar_exact_recovery` using the residual-variance weights `pmStarWeights`,
explicitly guarded by strict positivity of the training residual variance on every delayed channel
(preventing `0⁻¹ = 0` weight collapse). -/
theorem pmStar_exact_recovery_with_pmStarWeights {ha : X → ιa → ℝ} {hd : X → ιd → ℝ} {wa : ιa → ℝ}
    (hwa : ∀ i, 0 < wa i) (hinj : Function.Injective fun x ↦ Sum.elim (ha x) (hd x))
    {za : K → ιa → ℝ} {tildeZd : K → ιd → ℝ} {zd : K → ιd → ℝ}
    {lamStar : Matrix ((Unit ⊕ ιa) ⊕ ιd) ιd ℝ}
    (hvar : ∀ j : ιd, 0 < residualVariance (sfAugDesignMatrix za tildeZd) (Matrix.of zd) lamStar j)
    {za' : ιa → ℝ} {tildeZd' : ιd → ℝ} {xTrue : X}
    (hza : ha xTrue = za') (hzd : augAffinePredict lamStar za' tildeZd' = hd xTrue) (xhat : X) :
    IsPMStarEstimate ha hd wa (pmStarWeights za tildeZd zd lamStar) lamStar za' tildeZd' xhat ↔
      xhat = xTrue :=
  pmStar_exact_recovery hwa (fun j ↦ (pmStarWeights_pos_iff za tildeZd zd lamStar j).mpr (hvar j))
    hinj hza hzd xhat

end PipelineTheorems

/-! ### Concrete Non-Degenerate AC Distribution-Network Witness -/

section ThreeBusWitness

private lemma sum_fin_six (f : Fin 6 → ℝ) :
    ∑ k : Fin 6, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [Fin.sum_univ_six]

private lemma threeBusGrid_measActiveInjection_one {x : PolarState (Fin 3)}
    (hθ : ∀ b : Fin 3, x.voltageAngle b = 0) :
    measActiveInjection threeBusGrid x 1 =
      x.voltageMag 1 * (2 * x.voltageMag 1 - x.voltageMag 0 - x.voltageMag 2) := by
  rw [measActiveInjection_apply, Fin.sum_univ_three]
  have hc0 : threeBusGrid.conductance 1 0 = -1 := rfl
  have hc1 : threeBusGrid.conductance 1 1 = 2 := rfl
  have hc2 : threeBusGrid.conductance 1 2 = -1 := rfl
  have hs0 : threeBusGrid.susceptance 1 0 = 0 := rfl
  have hs1 : threeBusGrid.susceptance 1 1 = 0 := rfl
  have hs2 : threeBusGrid.susceptance 1 2 = 0 := rfl
  have hpd : ∀ i j : Fin 3, phaseDiff x i j = 0 := fun i j ↦ by
    rw [phaseDiff_def, hθ i, hθ j, sub_self]
  rw [hc0, hc1, hc2, hs0, hs1, hs2, hpd 1 0, hpd 1 1, hpd 1 2, Real.cos_zero, Real.sin_zero]
  ring

private noncomputable def witnessV0 : Fin 6 → ℝ := ![19 / 20, 19 / 20, 21 / 20, 21 / 20, 1, 1]
private noncomputable def witnessV1 : Fin 6 → ℝ := ![19 / 20, 21 / 20, 19 / 20, 21 / 20, 1, 1]
private noncomputable def witnessV2 : Fin 6 → ℝ :=
  ![19 / 20, 19 / 20, 19 / 20, 19 / 20, 97 / 100, 99 / 100]

private noncomputable def witnessState (k : Fin 6) : PolarState (Fin 3) :=
  ⟨![witnessV0 k, witnessV1 k, witnessV2 k], fun _ ↦ 0⟩

private noncomputable def witnessUnState (k : Fin 6) : PolarState (Fin 3) :=
  ⟨![witnessV0 k, witnessV1 k, 1], fun _ ↦ 0⟩

private def witnessHa (x : PolarState (Fin 3)) : Fin 2 → ℝ :=
  ![measVoltageMag x 0, measVoltageMag x 1]

private noncomputable def witnessHd (x : PolarState (Fin 3)) : Fin 1 → ℝ :=
  fun _ ↦ measActiveInjection threeBusGrid x 1

private noncomputable def witnessZa (k : Fin 6) : Fin 2 → ℝ := witnessHa (witnessState k)
private noncomputable def witnessZd (k : Fin 6) : Fin 1 → ℝ := witnessHd (witnessState k)
private noncomputable def witnessTildeZd (k : Fin 6) : Fin 1 → ℝ := witnessHd (witnessUnState k)

private lemma witnessZa_apply (k : Fin 6) (i : Fin 2) :
    witnessZa k i = if i = 0 then witnessV0 k else witnessV1 k := by
  fin_cases i <;> rfl

private lemma witnessZd_apply (k : Fin 6) (j : Fin 1) :
    witnessZd k j = witnessV1 k * (2 * witnessV1 k - witnessV0 k - witnessV2 k) := by
  fin_cases j
  simpa [witnessZd, witnessHd, witnessState] using
    threeBusGrid_measActiveInjection_one (x := witnessState k) (fun _ ↦ rfl)

private lemma witnessTildeZd_apply (k : Fin 6) (j : Fin 1) :
    witnessTildeZd k j = witnessV1 k * (2 * witnessV1 k - witnessV0 k - 1) := by
  fin_cases j
  simpa [witnessTildeZd, witnessHd, witnessUnState] using
    threeBusGrid_measActiveInjection_one (x := witnessUnState k) (fun _ ↦ rfl)

private noncomputable def witnessLam : Matrix (Unit ⊕ Fin 2) (Fin 1) ℝ :=
  Matrix.of fun p _ ↦ Sum.elim (fun _ ↦ -151 / 150) ![-1, 41 / 20] p

private noncomputable def witnessLamStar : Matrix ((Unit ⊕ Fin 2) ⊕ Fin 1) (Fin 1) ℝ :=
  Matrix.of fun p _ ↦
    Sum.elim (Sum.elim (fun _ ↦ 477 / 140) ![24 / 7, -953 / 140]) (fun _ ↦ 31 / 7) p

private noncomputable def witnessOmega : Matrix (Unit ⊕ Fin 2) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.of fun p q ↦
    match p, q with
    | Sum.inr 0, Sum.inl 0 => 1
    | Sum.inr 1, Sum.inl 1 => 1
    | Sum.inl (), Sum.inl 2 => 24 / 25
    | _, _ => 0

private noncomputable def witnessOmegaStar : Matrix ((Unit ⊕ Fin 2) ⊕ Fin 1) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.of fun p q ↦
    match p, q with
    | Sum.inl (Sum.inr 0), Sum.inl 0 => 1
    | Sum.inl (Sum.inr 1), Sum.inl 1 => 1
    | Sum.inl (Sum.inl ()), Sum.inl 2 => -86 / 35
    | Sum.inl (Sum.inr 0), Sum.inl 2 => -24 / 7
    | Sum.inl (Sum.inr 1), Sum.inl 2 => 48 / 7
    | Sum.inr 0, Sum.inl 2 => -24 / 7
    | _, _ => 0

private lemma witness_pm_normalEq : IsOptimalPMParams witnessZa witnessZd witnessLam := by
  rw [isOptimalPMParams_iff, isMinOn_multiOutputOlsObjective_iff_normalEq]
  ext p q; fin_cases q; rcases p with ⟨⟩ | i <;> try fin_cases i
  all_goals
    simp only [ProbabilityTheory.gramMatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, Fin.sum_univ_two, sum_fin_six,
      sfDesignMatrix_apply_inl, sfDesignMatrix_apply_inr, Matrix.of_apply, witnessZa_apply,
      witnessZd_apply, witnessLam]
    norm_num [witnessV0, witnessV1, witnessV2]

private lemma witness_pmStar_normalEq :
    IsOptimalPMStarParams witnessZa witnessTildeZd witnessZd witnessLamStar := by
  rw [isOptimalPMStarParams_iff, isMinOn_multiOutputOlsObjective_iff_normalEq]
  ext p q; fin_cases q; rcases p with (⟨⟩ | i) | j <;> try fin_cases i
  all_goals try fin_cases j
  all_goals
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [ProbabilityTheory.gramMatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, Fin.sum_univ_two, sum_fin_six,
      sfAugDesignMatrix_apply_inl, sfAugDesignMatrix_apply_inr, sfDesignMatrix_apply_inl,
      sfDesignMatrix_apply_inr, Matrix.of_apply, witnessZa_apply, witnessZd_apply,
      witnessTildeZd_apply, witnessLamStar]
    norm_num [witnessV0, witnessV1, witnessV2]

private lemma witness_sf_normalEq : IsOptimalSFParams witnessZa witnessState witnessOmega := by
  rw [isOptimalSFParams_iff, isMinOn_multiOutputOlsObjective_iff_normalEq]
  ext p q; rcases p with ⟨⟩ | i <;> rcases q with b | b <;> try fin_cases i
  all_goals fin_cases b
  all_goals
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [ProbabilityTheory.gramMatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, Fin.sum_univ_two, sum_fin_six,
      sfDesignMatrix_apply_inl, sfDesignMatrix_apply_inr, polarStateMatrix_apply_inl,
      polarStateMatrix_apply_inr, witnessZa_apply, witnessState, witnessOmega]
    norm_num [witnessV0, witnessV1, witnessV2]

private lemma witness_sfStar_normalEq :
    IsOptimalSFStarParams witnessZa witnessTildeZd witnessState witnessOmegaStar := by
  rw [isOptimalSFStarParams_iff, isMinOn_multiOutputOlsObjective_iff_normalEq]
  ext p q; rcases p with (⟨⟩ | i) | j <;> rcases q with b | b <;> try fin_cases i
  all_goals try fin_cases j
  all_goals fin_cases b
  all_goals
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [ProbabilityTheory.gramMatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, Fin.sum_univ_two, sum_fin_six,
      sfAugDesignMatrix_apply_inl, sfAugDesignMatrix_apply_inr, sfDesignMatrix_apply_inl,
      sfDesignMatrix_apply_inr, polarStateMatrix_apply_inl, polarStateMatrix_apply_inr,
      witnessZa_apply, witnessTildeZd_apply, witnessState, witnessOmegaStar]
    norm_num [witnessV0, witnessV1, witnessV2]

/-- Concrete non-degenerate 3-bus AC distribution-network witness on `threeBusGrid`:
with 6 operating states in $[0.95, 1.05]\text{ p.u.} \times \{0\}$, underdetermined real-time
voltage measurements $(V_0, V_1)$ ($m_a = 2 < 5$), and delayed nonlinear active power injection
$P_1 = h_{P_1}(x)$:
1. every training state solves the retrospective full WLS problem (`BN`),
2. the unobservable WLS problem (`UN`) admits distinct exact minimizers and produces biased delayed
   residuals (`∑ k, (zd k 0 - hd (xUn k) 0) > 0`),
3. optimal `PM` and `PM*` regressions yield zero-mean training residuals, `PM*` has strictly
   positive empirical residual variance and precision weight, and `0 < deltaRMSE` holds strictly
   for `PM*` over `PM`,
4. optimal `SF` and `SF*` regressions yield zero-mean state residuals and `0 < deltaRMSE` holds
   strictly for `SF*` over `SF` on both full polar states and voltage magnitudes alone. -/
theorem threeBusACPipelineWitness :
    let ha : PolarState (Fin 3) → Fin 2 → ℝ := fun x ↦ ![measVoltageMag x 0, measVoltageMag x 1]
    let hd : PolarState (Fin 3) → Fin 1 → ℝ := fun x _ ↦ measActiveInjection threeBusGrid x 1
    let wa : Fin 2 → ℝ := fun _ ↦ 1
    let wd : Fin 1 → ℝ := fun _ ↦ 1
    ∃ (xr xUn : Fin 6 → PolarState (Fin 3))
      (lam : Matrix (Unit ⊕ Fin 2) (Fin 1) ℝ)
      (lamStar : Matrix ((Unit ⊕ Fin 2) ⊕ Fin 1) (Fin 1) ℝ)
      (ω : Matrix (Unit ⊕ Fin 2) (Fin 3 ⊕ Fin 3) ℝ)
      (ωStar : Matrix ((Unit ⊕ Fin 2) ⊕ Fin 1) (Fin 3 ⊕ Fin 3) ℝ),
      let za := fun k ↦ ha (xr k)
      let zd := fun k ↦ hd (xr k)
      let tildeZd := fun k ↦ hd (xUn k)
      (∀ k b, 95 / 100 ≤ (xr k).voltageMag b ∧ (xr k).voltageMag b ≤ 105 / 100 ∧
          (xr k).voltageAngle b = 0) ∧
      (∀ k, IsFullWLS ha hd wa wd (za k) (zd k) (xr k)) ∧
      (∀ k, IsUnobservableWLS ha wa (za k) (xUn k)) ∧
      (∃ xAlt : PolarState (Fin 3), xAlt ≠ xUn 0 ∧ IsUnobservableWLS ha wa (za 0) xAlt) ∧
      (0 < ∑ k : Fin 6, (zd k 0 - tildeZd k 0)) ∧
      IsOptimalPMParams za zd lam ∧
      IsOptimalPMStarParams za tildeZd zd lamStar ∧
      (∑ k : Fin 6, (zd k 0 - affinePredict lam (za k) 0)) = 0 ∧
      (∑ k : Fin 6, (zd k 0 - augAffinePredict lamStar (za k) (tildeZd k) 0)) = 0 ∧
      0 < pmStarWeights za tildeZd zd lamStar 0 ∧
      0 < deltaRMSE (matrixRMSE (Matrix.of zd) (Matrix.of fun k ↦ affinePredict lam (za k)))
        (matrixRMSE (Matrix.of zd)
          (Matrix.of fun k ↦ augAffinePredict lamStar (za k) (tildeZd k))) ∧
      IsOptimalSFParams za xr ω ∧
      IsOptimalSFStarParams za tildeZd xr ωStar ∧
      0 < deltaRMSE
        (matrixRMSE (polarStateMatrix xr) (polarStateMatrix fun k ↦ sfPredict ω (za k)))
        (matrixRMSE (polarStateMatrix xr)
          (polarStateMatrix fun k ↦ sfStarPredict ωStar (za k) (tildeZd k))) ∧
      0 < deltaRMSE
        (matrixRMSE (Matrix.of fun k b ↦ (xr k).voltageMag b)
          (Matrix.of fun k b ↦ (sfPredict ω (za k)).voltageMag b))
        (matrixRMSE (Matrix.of fun k b ↦ (xr k).voltageMag b)
          (Matrix.of fun k b ↦ (sfStarPredict ωStar (za k) (tildeZd k)).voltageMag b)) := by
  intro ha hd wa wd
  refine ⟨witnessState, witnessUnState, witnessLam, witnessLamStar, witnessOmega, witnessOmegaStar,
    ?_, ?_, ?_, ?_, ?_, witness_pm_normalEq, witness_pmStar_normalEq, ?_, ?_, ?_, ?_,
    witness_sf_normalEq, witness_sfStar_normalEq, ?_, ?_⟩
  · intro k b
    fin_cases k <;> fin_cases b <;> norm_num [witnessState, witnessV0, witnessV1, witnessV2]
  · intro k
    rw [isFullWLS_iff]
    exact (isWLSMinimizer_of_eq (h := fun x ↦ Sum.elim (ha x) (hd x))
      (fun idx ↦ by cases idx <;> exact zero_le_one) rfl).1
  · intro k
    rw [isUnobservableWLS_iff]
    have hha : ha (witnessUnState k) = ha (witnessState k) := by ext i; fin_cases i <;> rfl
    exact (isWLSMinimizer_of_eq (h := ha) (fun _ ↦ zero_le_one) hha).1
  · refine ⟨witnessState 0, ?_, ?_⟩
    · intro heq
      have h2 := congrFun (congrArg PolarState.voltageMag heq) 2
      norm_num [witnessState, witnessUnState, witnessV2] at h2
    · rw [isUnobservableWLS_iff]
      exact (isWLSMinimizer_of_eq (h := ha) (fun _ ↦ zero_le_one) rfl).1
  · change 0 < ∑ k : Fin 6, (witnessZd k 0 - witnessTildeZd k 0)
    rw [sum_fin_six]
    simp only [witnessZd_apply, witnessTildeZd_apply]
    norm_num [witnessV0, witnessV1, witnessV2]
  · exact pm_zero_mean_residuals witness_pm_normalEq 0
  · exact pmStar_zero_mean_residuals witness_pmStar_normalEq 0
  · change 0 < pmStarWeights witnessZa witnessTildeZd witnessZd witnessLamStar 0
    rw [pmStarWeights_pos_iff, residualVariance_apply]
    refine div_pos ?_ (by norm_num)
    have hpos_term : (0 : ℝ) <
        ((Matrix.of witnessZd) 4 0 -
          (sfAugDesignMatrix witnessZa witnessTildeZd * witnessLamStar) 4 0) ^ 2 := by
      rw [sfAugDesignMatrix_mul_eq_augAffinePredict, augAffinePredict_apply, Fin.sum_univ_two,
        Fin.sum_univ_one]
      simp only [Matrix.of_apply, witnessZa_apply, witnessZd_apply, witnessTildeZd_apply,
        witnessLamStar]
      norm_num [witnessV0, witnessV1, witnessV2]
    exact lt_of_lt_of_le hpos_term (Finset.single_le_sum
      (f := fun k : Fin 6 ↦
        ((Matrix.of witnessZd) k 0 -
          (sfAugDesignMatrix witnessZa witnessTildeZd * witnessLamStar) k 0) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (4 : Fin 6)))
  · refine (pmStar_dominates_pm_inSample witness_pm_normalEq witness_pmStar_normalEq).2.2.mpr ?_
    intro hzero
    have h00 := congrFun (congrFun hzero 0) 0
    rw [Matrix.mul_apply, sum_fin_six] at h00
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.of_apply,
      sfDesignMatrix_mul_eq_affinePredict, affinePredict_apply, Fin.sum_univ_two, witnessZa_apply,
      witnessZd_apply, witnessTildeZd_apply, witnessLam] at h00
    norm_num [witnessV0, witnessV1, witnessV2] at h00
  · refine (sfStar_dominates_sf_inSample witness_sf_normalEq witness_sfStar_normalEq).2.2.2.mpr ?_
    intro hzero
    have h02 := congrFun (congrFun hzero 0) (Sum.inl 2)
    rw [Matrix.mul_apply, sum_fin_six] at h02
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.of_apply,
      polarStateMatrix_apply_inl, sfDesignMatrix_mul_eq_affinePredict, affinePredict_apply,
      Fin.sum_univ_two, witnessZa_apply, witnessTildeZd_apply, witnessState,
      witnessOmega] at h02
    norm_num [witnessV0, witnessV1, witnessV2] at h02
  · rw [deltaRMSE_pos_iff]
    refine matrixRMSE_lt_of_sum_sq_lt ?_
    change (∑ k : Fin 6, ∑ b : Fin 3,
        ((witnessState k).voltageMag b -
          (sfStarPredict witnessOmegaStar (witnessZa k) (witnessTildeZd k)).voltageMag b) ^ 2) <
      ∑ k : Fin 6, ∑ b : Fin 3,
        ((witnessState k).voltageMag b -
          (sfPredict witnessOmega (witnessZa k)).voltageMag b) ^ 2
    simp only [sum_fin_six, Fin.sum_univ_three, sfPredict_def, sfStarPredict_def,
      polarStateEquiv_symm_voltageMag, affinePredict_apply, augAffinePredict_apply,
      Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, witnessZa_apply, witnessTildeZd_apply,
      witnessState, witnessOmega, witnessOmegaStar]
    norm_num [witnessV0, witnessV1, witnessV2]

end ThreeBusWitness

end Papers.arxiv_2307_16822
