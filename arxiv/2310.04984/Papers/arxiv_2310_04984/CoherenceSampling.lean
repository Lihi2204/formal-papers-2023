module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Berk, Simone Brugiapaglia, Yaniv
   Plan, Matthew Scott, Xia Sheng, Ozgur Yilmaz, "Model-adapted Fourier sampling for generative
   compressed sensing", arXiv:2310.04984 (v1), https://arxiv.org/abs/2310.04984. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2310_04984.PiecewiseLinearExpansion

/-!
# Local Coherence and Model-Adapted Sampling

Formalizes random sampling matrices with i.i.d. canonical basis rows, the local coherence of a
vector and of a unitary matrix with respect to the piecewise linear expansion of a cone, subsampled
coherence for nonuniform sampling distributions, and the optimality of coherence-adapted sampling
probabilities.

## Main declarations

- `Papers.arxiv_2310_04984.probSimplex`: the standard probability simplex in $\mathbb{R}^n$.
- `Papers.arxiv_2310_04984.rowSelectionMatrix`: the $m \times n$ row-selection matrix
  associated with an index map $\omega : [m] \to [n]$.
- `Papers.arxiv_2310_04984.samplingPMF` and `Papers.arxiv_2310_04984.samplingMeasure`:
  canonical discrete probability mass function and product measure for row sampling.
- `Papers.arxiv_2310_04984.IsSamplingMatrix` and
  `Papers.arxiv_2310_04984.isSamplingMatrix_canonical`: predicate for random sampling matrices
  and verification for the canonical construction.
- `Papers.arxiv_2310_04984.localCoherence` and `Papers.arxiv_2310_04984.coherenceVec`: local
  coherence with respect to $\Delta(\mathcal{T})$ and the local coherence vector of a matrix,
  together with `Papers.arxiv_2310_04984.one_le_norm_coherenceVec_sq`.
- `Papers.arxiv_2310_04984.subsampledCoherence` and
  `Papers.arxiv_2310_04984.subsampledCoherenceReal`: subsampled coherence
  $\mu_{\mathcal{T}}(F, \boldsymbol{p})$.
- `Papers.arxiv_2310_04984.optimalSamplingProb`,
  `Papers.arxiv_2310_04984.subsampledCoherence_optimalSamplingProb`, and
  `Papers.arxiv_2310_04984.optimalSamplingProb_isMin`: construction and optimality of the
  coherence-adapted sampling distribution.

## Source correspondence

- `ms.tex`: Definitions `\label{sampling_matrix}` and `\label{local_coherence}`.
- `supp.tex`: Definition `\label{coherence_of_a_subsampled_isometry}` and Lemma
  `\label{adapt_with_replacement_sampling_scheme_given_fixed_local_coherences}`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2310_04984

section SamplingMatrix

open MeasureTheory ProbabilityTheory

/-- The standard probability simplex $\Delta^{n-1} \subseteq \mathbb{R}^n$ of nonnegative
vectors summing to $1$. -/
def probSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {p | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1}

/-- Definitional unfolding of `probSimplex`. -/
theorem probSimplex_def (n : ℕ) :
    probSimplex n = {p | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1} := by rfl

/-- Membership characterization for `probSimplex`. -/
@[simp, grind =]
theorem mem_probSimplex_iff {n : ℕ} (p : Fin n → ℝ) :
    p ∈ probSimplex n ↔ (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 := by rfl

/-- Coordinates of a vector in `probSimplex` are nonnegative. -/
theorem probSimplex.nonneg {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ probSimplex n) (j : Fin n) :
    0 ≤ p j :=
  hp.1 j

/-- Coordinates of a vector in `probSimplex` sum to `1`. -/
theorem probSimplex.sum_eq_one {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ probSimplex n) :
    ∑ j, p j = 1 :=
  hp.2

/-- Each coordinate of a vector in `probSimplex` is at most `1`. -/
theorem probSimplex.le_one {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ probSimplex n) (j : Fin n) :
    p j ≤ 1 :=
  (Finset.single_le_sum (fun k _ ↦ hp.1 k) (Finset.mem_univ j)).trans_eq hp.2

/-- The $m \times n$ matrix whose $i$-th row is the standard basis vector $e_{\omega(i)}$. -/
def rowSelectionMatrix {m n : ℕ} (ω : Fin m → Fin n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j = ω i then 1 else 0

/-- Entry formula for `rowSelectionMatrix`. -/
@[simp, grind =]
theorem rowSelectionMatrix_apply {m n : ℕ} (ω : Fin m → Fin n) (i : Fin m) (j : Fin n) :
    rowSelectionMatrix ω i j = if j = ω i then 1 else 0 := by rfl

/-- Each row of `rowSelectionMatrix ω` is a standard basis vector `Pi.single (ω i) 1`. -/
@[simp]
theorem rowSelectionMatrix_row {m n : ℕ} (ω : Fin m → Fin n) (i : Fin m) :
    (rowSelectionMatrix ω).row i = Pi.single (ω i) (1 : ℝ) := by
  ext j
  simp [Matrix.row_apply, Pi.single_apply]

/-- Equality of a row of `rowSelectionMatrix ω` with `Pi.single j 1` characterizes `ω i = j`. -/
theorem rowSelectionMatrix_row_eq_single_iff {m n : ℕ} (ω : Fin m → Fin n)
    (i : Fin m) (j : Fin n) :
    (rowSelectionMatrix ω).row i = Pi.single j (1 : ℝ) ↔ ω i = j := by
  constructor
  · intro h
    have hj := congr_fun h j
    simp at hj
    exact hj.symm
  · rintro rfl
    exact rowSelectionMatrix_row ω i

/-- Discrete probability mass function on `Fin n` with weights given by `p ∈ probSimplex n`. -/
noncomputable def samplingPMF {n : ℕ} (p : Fin n → ℝ) (hp : p ∈ probSimplex n) : PMF (Fin n) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (p j)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hp.1 j), hp.2, ENNReal.ofReal_one]

/-- Point mass evaluation of `samplingPMF`. -/
@[simp, grind =]
theorem samplingPMF_apply {n : ℕ} (p : Fin n → ℝ) (hp : p ∈ probSimplex n) (j : Fin n) :
    samplingPMF p hp j = ENNReal.ofReal (p j) := by rfl

/-- Product probability measure on `Fin m → Fin n` whose coordinates are independent draws from
`samplingPMF p hp`. -/
noncomputable def samplingMeasure {n : ℕ} (p : Fin n → ℝ) (hp : p ∈ probSimplex n) (m : ℕ) :
    Measure (Fin m → Fin n) :=
  Measure.pi fun _ : Fin m ↦ (samplingPMF p hp).toMeasure

instance samplingMeasure_isProbabilityMeasure {n : ℕ} (p : Fin n → ℝ)
    (hp : p ∈ probSimplex n) (m : ℕ) :
    IsProbabilityMeasure (samplingMeasure p hp m) :=
  Measure.pi.instIsProbabilityMeasure _

/-- A random $m \times n$ real matrix $S$ is a sampling matrix associated with probability vector
$\boldsymbol{p} \in \Delta^{n-1}$ if its rows are mutually independent and each row equals the
$j$-th canonical basis vector with probability $p_j$. -/
def IsSamplingMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m n : ℕ} (S : Ω → Matrix (Fin m) (Fin n) ℝ) (p : Fin n → ℝ) : Prop :=
  p ∈ probSimplex n ∧
    ProbabilityTheory.iIndepFun (fun i ω ↦ (S ω).row i) P ∧
    ∀ i j, P.real {ω | (S ω).row i = Pi.single j 1} = p j

/-- Definitional unfolding of `IsSamplingMatrix`. -/
theorem isSamplingMatrix_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m n : ℕ} (S : Ω → Matrix (Fin m) (Fin n) ℝ) (p : Fin n → ℝ) :
    IsSamplingMatrix P S p ↔
      p ∈ probSimplex n ∧
        ProbabilityTheory.iIndepFun (fun i ω ↦ (S ω).row i) P ∧
        ∀ i j, P.real {ω | (S ω).row i = Pi.single j 1} = p j := by rfl

/-- The canonical row-selection matrix on `(Fin m → Fin n, samplingMeasure p hp m)` is a
sampling matrix with row distribution `p`. -/
theorem isSamplingMatrix_canonical {n : ℕ} (p : Fin n → ℝ) (hp : p ∈ probSimplex n) (m : ℕ) :
    IsSamplingMatrix (samplingMeasure p hp m) (fun ω ↦ rowSelectionMatrix ω) p := by
  refine ⟨hp, ?_, ?_⟩
  · change ProbabilityTheory.iIndepFun
        (fun (i : Fin m) (ω : Fin m → Fin n) ↦ (rowSelectionMatrix ω).row i)
        (Measure.pi fun _ : Fin m ↦ (samplingPMF p hp).toMeasure)
    have hfun : (fun (i : Fin m) (ω : Fin m → Fin n) ↦ (rowSelectionMatrix ω).row i) =
        fun i ω ↦ Pi.single (ω i) (1 : ℝ) := by
      ext i ω j
      simp [Matrix.row_apply, Pi.single_apply]
    rw [hfun]
    exact ProbabilityTheory.iIndepFun_pi (X := fun (_ : Fin m) (j : Fin n) ↦ Pi.single j (1 : ℝ))
      fun _ ↦ measurable_from_top.aemeasurable
  · intro i j
    have hset : {ω : Fin m → Fin n | (rowSelectionMatrix ω).row i = Pi.single j 1} =
        (Function.eval i) ⁻¹' ({j} : Set (Fin n)) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        rowSelectionMatrix_row_eq_single_iff]
    rw [hset, Measure.real]
    have hmap : (samplingMeasure p hp m) ((Function.eval i) ⁻¹' ({j} : Set (Fin n))) =
        (samplingPMF p hp).toMeasure {j} := by
      change (Measure.pi fun _ : Fin m ↦ (samplingPMF p hp).toMeasure)
          ((Function.eval i) ⁻¹' ({j} : Set (Fin n))) =
        (samplingPMF p hp).toMeasure {j}
      rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton j),
        (measurePreserving_eval (fun _ : Fin m ↦ (samplingPMF p hp).toMeasure) i).map_eq]
    rw [hmap, (samplingPMF p hp).toMeasure_apply_singleton j (measurableSet_singleton j),
      samplingPMF_apply, ENNReal.toReal_ofReal (hp.1 j)]

end SamplingMatrix

section LocalCoherence

/-- Embeds a real Euclidean vector into complex Euclidean space coordinatewise. -/
def ofRealVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (x i : ℂ))

/-- Coordinate evaluation of `ofRealVec`. -/
@[simp, grind =]
theorem ofRealVec_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ofRealVec x i = (x i : ℂ) := by rfl

/-- `ofRealVec` preserves zero. -/
@[simp]
theorem ofRealVec_zero {n : ℕ} : ofRealVec (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i
  simp

/-- `ofRealVec` preserves addition. -/
@[simp]
theorem ofRealVec_add {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ofRealVec (x + y) = ofRealVec x + ofRealVec y := by
  ext i
  simp

/-- `ofRealVec` is $\mathbb{R}$-homogeneous. -/
@[simp]
theorem ofRealVec_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ofRealVec (c • x) = (c : ℂ) • ofRealVec x := by
  ext i
  simp

/-- `ofRealVec` preserves the Euclidean norm. -/
@[simp]
theorem norm_ofRealVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ‖ofRealVec x‖ = ‖x‖ := by
  simp only [EuclideanSpace.norm_eq, ofRealVec_apply, Complex.norm_real]

/-- The conjugate-transpose of the $j$-th row of an $n \times n$ complex matrix, viewed as an
element of $\mathbb{C}^n$. -/
def unitaryRow {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun r ↦ star (F j r))

/-- Coordinate evaluation of `unitaryRow`. -/
@[simp, grind =]
theorem unitaryRow_apply {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (j r : Fin n) :
    unitaryRow F j r = star (F j r) := by rfl

/-- Inner product of `unitaryRow F j` with `ofRealVec x` equals the $j$-th entry of $F x$. -/
theorem inner_unitaryRow_ofRealVec {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    inner ℂ (unitaryRow F j) (ofRealVec x) = ∑ r : Fin n, F j r * (x r : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- Each `unitaryRow` of a unitary matrix has unit Euclidean norm. -/
theorem norm_unitaryRow_eq_one {n : ℕ} {F : Matrix (Fin n) (Fin n) ℂ}
    (hF : F ∈ Matrix.unitaryGroup (Fin n) ℂ) (j : Fin n) :
    ‖unitaryRow F j‖ = 1 := by
  have hsq : ‖unitaryRow F j‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrow : ((∑ r : Fin n, ‖unitaryRow F j r‖ ^ 2 : ℝ) : ℂ) = 1 := by
      push_cast
      have hmul : (F * star F) j j = 1 := by
        rw [Matrix.mem_unitaryGroup_iff.mp hF, Matrix.one_apply_eq]
      rw [← hmul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [unitaryRow_apply, norm_star, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      apply Complex.ext
      · simp [Matrix.star_apply]
      · simp [Matrix.star_apply]
        ring
    exact Complex.ofReal_injective hrow
  nlinarith [norm_nonneg (unitaryRow F j)]

/-- The local coherence $\alpha_{\mathcal{T}}(\boldsymbol{\phi})$ of
$\boldsymbol{\phi} \in \mathbb{C}^n$ with respect to $\mathcal{T} \subseteq \mathbb{R}^n$,
defined as the supremum of $|\langle \boldsymbol{\phi}, \boldsymbol{x} \rangle|$ over unit
vectors $\boldsymbol{x} \in \Delta(\mathcal{T})$. -/
noncomputable def localCoherence {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℂ (Fin n)) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ piecewiseLinearExpansion T, ‖x‖ = 1 ∧
    r = ‖inner ℂ φ (ofRealVec x)‖}

/-- Definitional unfolding of `localCoherence`. -/
theorem localCoherence_def {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℂ (Fin n)) :
    localCoherence T φ = sSup {r : ℝ | ∃ x ∈ piecewiseLinearExpansion T, ‖x‖ = 1 ∧
      r = ‖inner ℂ φ (ofRealVec x)‖} := by rfl

private theorem localCoherence_set_le_norm {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℂ (Fin n)) :
    ∀ r ∈ {r : ℝ | ∃ x ∈ piecewiseLinearExpansion T, ‖x‖ = 1 ∧
      r = ‖inner ℂ φ (ofRealVec x)‖}, r ≤ ‖φ‖ := by
  rintro r ⟨x, _, hx1, rfl⟩
  calc
    ‖inner ℂ φ (ofRealVec x)‖ ≤ ‖φ‖ * ‖ofRealVec x‖ := norm_inner_le_norm φ (ofRealVec x)
    _ = ‖φ‖ * ‖x‖ := by rw [norm_ofRealVec]
    _ = ‖φ‖ := by rw [hx1, mul_one]

/-- Local coherence is always nonnegative. -/
theorem localCoherence_nonneg {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℂ (Fin n)) : 0 ≤ localCoherence T φ := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨x, _, _, rfl⟩
  exact norm_nonneg _

/-- Local coherence of $\boldsymbol{\phi}$ is bounded above by $\|\boldsymbol{\phi}\|_2$. -/
theorem localCoherence_le_norm {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℂ (Fin n)) : localCoherence T φ ≤ ‖φ‖ :=
  Real.sSup_le (localCoherence_set_le_norm T φ) (norm_nonneg φ)

/-- For any unit vector $\boldsymbol{x} \in \Delta(\mathcal{T})$,
$|\langle \boldsymbol{\phi}, \boldsymbol{x} \rangle| \le
\alpha_{\mathcal{T}}(\boldsymbol{\phi})$. -/
theorem norm_inner_le_localCoherence {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin n))}
    (φ : EuclideanSpace ℂ (Fin n)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ piecewiseLinearExpansion T) (hx1 : ‖x‖ = 1) :
    ‖inner ℂ φ (ofRealVec x)‖ ≤ localCoherence T φ :=
  le_csSup ⟨‖φ‖, localCoherence_set_le_norm T φ⟩ ⟨x, hx, hx1, rfl⟩

private theorem piecewiseLinearExpansion_mono {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T₁ T₂ : Set E} (hT : T₁ ⊆ T₂) :
    piecewiseLinearExpansion T₁ ⊆ piecewiseLinearExpansion T₂ := by
  intro v hv
  obtain ⟨y, hy, δ, hδ, hs⟩ := (mem_piecewiseLinearExpansion_iff T₁ v).mp hv
  exact (mem_piecewiseLinearExpansion_iff T₂ v).mpr ⟨y, hT hy, δ, hδ, fun s hso ↦ hT (hs s hso)⟩

private theorem piecewiseLinearExpansion_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : Set E} {v : E} (hv : v ∈ piecewiseLinearExpansion T) (c : ℝ) :
    c • v ∈ piecewiseLinearExpansion T := by
  obtain ⟨y, hy, δ, hδ, hs⟩ := (mem_piecewiseLinearExpansion_iff T v).mp hv
  rw [mem_piecewiseLinearExpansion_iff]
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨y, hy, 1, zero_lt_one, fun s _ ↦ ?_⟩
    simpa using hy
  · have hpos : 0 < δ / |c| := div_pos hδ (abs_pos.mpr hc)
    refine ⟨y, hy, δ / |c|, hpos, fun s hso ↦ ?_⟩
    have habs : |s| < δ / |c| := abs_lt.mpr hso
    have hmul : |s * c| < δ := by
      rw [abs_mul]
      exact (lt_div_iff₀ (abs_pos.mpr hc)).mp habs
    have hmem : y + (s * c) • v ∈ T := hs (s * c) (abs_lt.mp hmul)
    simpa [smul_smul] using hmem

/-- Homogeneous bound $|\langle \boldsymbol{\phi}, \boldsymbol{x} \rangle| \le
\alpha_{\mathcal{T}}(\boldsymbol{\phi}) \|\boldsymbol{x}\|_2$ for all
$\boldsymbol{x} \in \Delta(\mathcal{T})$. -/
theorem norm_inner_le_localCoherence_mul_norm {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin n))}
    (φ : EuclideanSpace ℂ (Fin n)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ piecewiseLinearExpansion T) :
    ‖inner ℂ φ (ofRealVec x)‖ ≤ localCoherence T φ * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
    have hu : u ∈ piecewiseLinearExpansion T := piecewiseLinearExpansion_smul hx ‖x‖⁻¹
    have hu1 : ‖u‖ = 1 := norm_smul_inv_norm hx0
    have hle := norm_inner_le_localCoherence φ hu hu1
    have hxu : ofRealVec x = (‖x‖ : ℂ) • ofRealVec u := by
      rw [← ofRealVec_smul, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    rw [hxu, inner_smul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
      mul_comm]
    exact mul_le_mul_of_nonneg_right hle hnorm_pos.le

/-- Local coherence is monotone with respect to set inclusion. -/
theorem localCoherence_mono {n : ℕ} {T₁ T₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hT : T₁ ⊆ T₂) (φ : EuclideanSpace ℂ (Fin n)) :
    localCoherence T₁ φ ≤ localCoherence T₂ φ := by
  refine Real.sSup_le ?_ (localCoherence_nonneg T₂ φ)
  rintro r ⟨x, hx, hx1, rfl⟩
  exact norm_inner_le_localCoherence φ (piecewiseLinearExpansion_mono hT hx) hx1

/-- The piecewise linear expansion of any real linear subspace equals the subspace itself. -/
theorem piecewiseLinearExpansion_submodule {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : Submodule ℝ E) :
    piecewiseLinearExpansion (U : Set E) = (U : Set E) := by
  refine subset_antisymm ?_ (subset_piecewiseLinearExpansion fun x hx c _ ↦ U.smul_mem c hx)
  rintro v hv
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    piecewiseLinearExpansion_subset_sub (fun x hx c _ ↦ U.smul_mem c hx) hv
  exact U.sub_mem ha hb

/-- The local coherence vector $\boldsymbol{\alpha} \in \mathbb{R}^n$ of a matrix $F$ with
respect to $\mathcal{T}$, with entries $\alpha_j = \alpha_{\mathcal{T}}(\boldsymbol{f}_j)$. -/
noncomputable def coherenceVec {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n)))
    (F : Matrix (Fin n) (Fin n) ℂ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ localCoherence T (unitaryRow F j))

/-- Coordinate evaluation of `coherenceVec`. -/
@[simp, grind =]
theorem coherenceVec_apply {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n)))
    (F : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    coherenceVec T F j = localCoherence T (unitaryRow F j) := by rfl

/-- Entries of `coherenceVec` are nonnegative. -/
theorem coherenceVec_nonneg {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n)))
    (F : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    0 ≤ coherenceVec T F j :=
  localCoherence_nonneg T (unitaryRow F j)

/-- Entrywise monotonicity of `coherenceVec` in the cone parameter. -/
theorem coherenceVec_mono {n : ℕ} {T₁ T₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hT : T₁ ⊆ T₂) (F : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    coherenceVec T₁ F j ≤ coherenceVec T₂ F j :=
  localCoherence_mono hT (unitaryRow F j)

/-- Norm monotonicity of `coherenceVec` in the cone parameter. -/
theorem norm_coherenceVec_mono {n : ℕ} {T₁ T₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hT : T₁ ⊆ T₂) (F : Matrix (Fin n) (Fin n) ℂ) :
    ‖coherenceVec T₁ F‖ ≤ ‖coherenceVec T₂ F‖ := by
  have hsq : ‖coherenceVec T₁ F‖ ^ 2 ≤ ‖coherenceVec T₂ F‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    exact sq_le_sq' (by linarith [coherenceVec_nonneg T₁ F j, coherenceVec_nonneg T₂ F j])
      (coherenceVec_mono hT F j)
  nlinarith [norm_nonneg (coherenceVec T₁ F), norm_nonneg (coherenceVec T₂ F)]

/-- Unitary matrices preserve the squared Euclidean norm of real vectors via `unitaryRow`. -/
theorem sum_norm_sq_inner_unitaryRow {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ)
    (hF : F ∈ Matrix.unitaryGroup (Fin n) ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, ‖inner ℂ (unitaryRow F j) (ofRealVec x)‖ ^ 2 = ‖x‖ ^ 2 := by
  have hC : ((∑ j : Fin n, ‖inner ℂ (unitaryRow F j) (ofRealVec x)‖ ^ 2 : ℝ) : ℂ) =
      ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hterm : ∀ j : Fin n, (‖inner ℂ (unitaryRow F j) (ofRealVec x)‖ : ℂ) ^ 2 =
        (∑ r : Fin n, (x r : ℂ) * (star F) r j) * (∑ s : Fin n, F j s * (x s : ℂ)) := by
      intro j
      have hsq : (‖inner ℂ (unitaryRow F j) (ofRealVec x)‖ : ℂ) ^ 2 =
          star (inner ℂ (unitaryRow F j) (ofRealVec x)) *
            inner ℂ (unitaryRow F j) (ofRealVec x) :=
        (Complex.conj_mul' _).symm
      rw [hsq, inner_unitaryRow_ofRealVec]
      congr 1
      rw [star_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [star_mul, RCLike.star_def, Complex.conj_ofReal, Matrix.star_apply, RCLike.star_def,
        mul_comm]
    simp_rw [hterm, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hmul_rs : ∀ r s : Fin n,
        (∑ j : Fin n, (x r : ℂ) * (star F) r j * (F j s * (x s : ℂ))) =
        (x r : ℂ) * (star F * F) r s * (x s : ℂ) := fun r s ↦ by
      rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hswap : (∑ r : Fin n, ∑ j : Fin n, ∑ s : Fin n,
        (x r : ℂ) * (star F) r j * (F j s * (x s : ℂ))) =
        ∑ r : Fin n, ∑ s : Fin n, (x r : ℂ) * (star F * F) r s * (x s : ℂ) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ hmul_rs r s
    rw [hswap, Matrix.mem_unitaryGroup_iff'.mp hF]
    have hdiag : (∑ r : Fin n, ∑ s : Fin n,
        (x r : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) r s * (x s : ℂ)) =
        ∑ r : Fin n, (x r : ℂ) ^ 2 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single r]
      · simp [sq]
      · intro s _ hsr
        simp [Ne.symm hsr]
      · intro hr
        exact False.elim (hr (Finset.mem_univ r))
    rw [hdiag]
    norm_cast
    rw [PiLp.norm_sq_eq_of_L2]
    simp
  exact Complex.ofReal_injective hC

/-- For any unitary matrix $F$ and any cone $\mathcal{T}$ whose piecewise linear expansion
contains a nonzero vector, $\|\boldsymbol{\alpha}\|_2^2 \ge 1$. -/
theorem one_le_norm_coherenceVec_sq {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin n))}
    {F : Matrix (Fin n) (Fin n) ℂ} (hF : F ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hne : ∃ x ∈ piecewiseLinearExpansion T, x ≠ 0) :
    1 ≤ ‖coherenceVec T F‖ ^ 2 := by
  obtain ⟨x, hx, hx0⟩ := hne
  let u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
  have hu : u ∈ piecewiseLinearExpansion T := piecewiseLinearExpansion_smul hx ‖x‖⁻¹
  have hu1 : ‖u‖ = 1 := norm_smul_inv_norm hx0
  have hsum : ∑ j : Fin n, ‖inner ℂ (unitaryRow F j) (ofRealVec u)‖ ^ 2 = 1 := by
    rw [sum_norm_sq_inner_unitaryRow F hF u, hu1, one_pow]
  rw [← hsum, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact sq_le_sq' (by linarith [norm_nonneg (inner ℂ (unitaryRow F j) (ofRealVec u)),
    coherenceVec_nonneg T F j]) (norm_inner_le_localCoherence (unitaryRow F j) hu hu1)

/-- For any unitary matrix $F$ and any cone $\mathcal{T}$ whose piecewise linear expansion
contains a nonzero vector, $\|\boldsymbol{\alpha}\|_2 \ge 1$. -/
theorem one_le_norm_coherenceVec {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin n))}
    {F : Matrix (Fin n) (Fin n) ℂ} (hF : F ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hne : ∃ x ∈ piecewiseLinearExpansion T, x ≠ 0) :
    1 ≤ ‖coherenceVec T F‖ := by
  nlinarith [norm_nonneg (coherenceVec T F), one_le_norm_coherenceVec_sq hF hne]

/-- Under the hypotheses of `one_le_norm_coherenceVec_sq`, the coherence vector is nonzero. -/
theorem coherenceVec_ne_zero {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin n))}
    {F : Matrix (Fin n) (Fin n) ℂ} (hF : F ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hne : ∃ x ∈ piecewiseLinearExpansion T, x ≠ 0) :
    coherenceVec T F ≠ 0 := by
  intro hzero
  have h1 := one_le_norm_coherenceVec hF hne
  rw [hzero, norm_zero] at h1
  norm_num at h1

end LocalCoherence

section SubsampledCoherence

/-- The subsampled coherence $\mu_{\mathcal{T}}(F, \boldsymbol{p}) =
\max_{j \in [n]} \frac{\alpha_j}{\sqrt{p_j}}$ in $\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def subsampledCoherence {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n)))
    (F : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℝ) : ℝ≥0∞ :=
  Finset.univ.sup fun j ↦
    ENNReal.ofReal (coherenceVec T F j) / ENNReal.ofReal (Real.sqrt (p j))

/-- Definitional unfolding of `subsampledCoherence`. -/
theorem subsampledCoherence_def {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n)))
    (F : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℝ) :
    subsampledCoherence T F p =
      Finset.univ.sup fun j ↦
        ENNReal.ofReal (coherenceVec T F j) / ENNReal.ofReal (Real.sqrt (p j)) := by rfl

/-- Real-valued subsampled coherence $\mu_{\mathcal{T}}(F, \boldsymbol{p})$. -/
noncomputable def subsampledCoherenceReal {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n)))
    (F : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℝ) : ℝ :=
  (subsampledCoherence T F p).toReal

/-- Definitional unfolding of `subsampledCoherenceReal`. -/
theorem subsampledCoherenceReal_def {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n)))
    (F : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℝ) :
    subsampledCoherenceReal T F p = (subsampledCoherence T F p).toReal := by rfl

/-- `subsampledCoherenceReal` is always nonnegative. -/
theorem subsampledCoherenceReal_nonneg {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n)))
    (F : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℝ) :
    0 ≤ subsampledCoherenceReal T F p :=
  ENNReal.toReal_nonneg

private theorem finset_univ_sup_ne_top_iff {n : ℕ} (f : Fin n → ℝ≥0∞) :
    Finset.univ.sup f ≠ ⊤ ↔ ∀ j, f j ≠ ⊤ := by
  constructor
  · intro h j hj
    exact h (top_unique (hj ▸ Finset.le_sup (f := f) (Finset.mem_univ j)))
  · intro h
    let M : NNReal := Finset.univ.sup fun j ↦ (f j).toNNReal
    have hle : Finset.univ.sup f ≤ (M : ℝ≥0∞) := by
      refine Finset.sup_le fun j _ ↦ ?_
      rw [← ENNReal.coe_toNNReal (h j)]
      exact ENNReal.coe_le_coe.mpr
        (Finset.le_sup (f := fun j ↦ (f j).toNNReal) (Finset.mem_univ j))
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top hle

/-- Finiteness characterization of `subsampledCoherence` for arbitrary real vectors `p`. -/
theorem subsampledCoherence_ne_top_iff_of_nonpos {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n)))
    (F : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℝ) :
    subsampledCoherence T F p ≠ ⊤ ↔ ∀ j, p j ≤ 0 → coherenceVec T F j = 0 := by
  rw [subsampledCoherence, finset_univ_sup_ne_top_iff]
  refine forall_congr' fun j ↦ ?_
  rw [Ne, ENNReal.div_eq_top]
  have h1 : ENNReal.ofReal (coherenceVec T F j) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h2 : ENNReal.ofReal (Real.sqrt (p j)) ≠ ⊤ := ENNReal.ofReal_ne_top
  simp only [h1, h2, ne_eq, not_false_eq_true, and_true, or_false, not_and]
  have hsqrt : Real.sqrt (p j) ≤ 0 ↔ p j ≤ 0 := by
    constructor
    · intro h
      by_contra hp
      push Not at hp
      linarith [Real.sqrt_pos.mpr hp]
    · intro h
      rw [Real.sqrt_eq_zero_of_nonpos h]
  rw [ENNReal.ofReal_eq_zero, ENNReal.ofReal_eq_zero, hsqrt]
  have hcj : coherenceVec T F j ≤ 0 ↔ coherenceVec T F j = 0 :=
    (le_antisymm_iff.trans (and_iff_left (coherenceVec_nonneg T F j))).symm
  rw [hcj]
  tauto

/-- Finiteness characterization of `subsampledCoherence` for nonnegative probability weights. -/
theorem subsampledCoherence_ne_top_iff {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n)))
    (F : Matrix (Fin n) (Fin n) ℂ) {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) :
    subsampledCoherence T F p ≠ ⊤ ↔ ∀ j, p j = 0 → coherenceVec T F j = 0 := by
  rw [subsampledCoherence_ne_top_iff_of_nonpos]
  exact forall_congr' fun j ↦ imp_congr_left (le_antisymm_iff.trans (and_iff_left (hp j))).symm

/-- Strictly positive weights always yield finite subsampled coherence. -/
theorem subsampledCoherence_ne_top_of_pos {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n)))
    (F : Matrix (Fin n) (Fin n) ℂ) {p : Fin n → ℝ} (hp : ∀ j, 0 < p j) :
    subsampledCoherence T F p ≠ ⊤ :=
  (subsampledCoherence_ne_top_iff T F fun j ↦ (hp j).le).mpr fun j hj ↦
    False.elim ((hp j).ne' hj)

/-- Embedding `subsampledCoherenceReal` back into $\mathbb{R}_{\ge 0}^\infty$ recovers
`subsampledCoherence` whenever it is finite. -/
theorem ennreal_ofReal_subsampledCoherenceReal {n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin n))} {F : Matrix (Fin n) (Fin n) ℂ}
    {p : Fin n → ℝ} (hp : subsampledCoherence T F p ≠ ⊤) :
    ENNReal.ofReal (subsampledCoherenceReal T F p) = subsampledCoherence T F p :=
  ENNReal.ofReal_toReal hp

/-- Entrywise ratio bound $\alpha_j / \sqrt{p_j} \le \mu_{\mathcal{T}}(F, \boldsymbol{p})$ when
the subsampled coherence is finite. -/
theorem div_sqrt_le_subsampledCoherenceReal {n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin n))} {F : Matrix (Fin n) (Fin n) ℂ}
    {p : Fin n → ℝ} (hp : subsampledCoherence T F p ≠ ⊤) (j : Fin n) :
    coherenceVec T F j / Real.sqrt (p j) ≤ subsampledCoherenceReal T F p := by
  rcases le_or_gt (p j) 0 with hpj | hpj
  · rw [Real.sqrt_eq_zero_of_nonpos hpj, div_zero]
    exact subsampledCoherenceReal_nonneg T F p
  · have hsqrt : 0 < Real.sqrt (p j) := Real.sqrt_pos.mpr hpj
    have hle : ENNReal.ofReal (coherenceVec T F j) / ENNReal.ofReal (Real.sqrt (p j)) ≤
        subsampledCoherence T F p :=
      Finset.le_sup
        (f := fun k ↦ ENNReal.ofReal (coherenceVec T F k) / ENNReal.ofReal (Real.sqrt (p k)))
        (Finset.mem_univ j)
    rw [← ENNReal.ofReal_div_of_pos hsqrt, ← ennreal_ofReal_subsampledCoherenceReal hp] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (subsampledCoherenceReal_nonneg T F p)).mp hle

/-- Multiplicative entrywise bound $\alpha_j \le \mu_{\mathcal{T}}(F, \boldsymbol{p}) \sqrt{p_j}$
when the subsampled coherence is finite. -/
theorem coherenceVec_le_subsampledCoherenceReal_mul_sqrt {n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin n))} {F : Matrix (Fin n) (Fin n) ℂ}
    {p : Fin n → ℝ} (hp : subsampledCoherence T F p ≠ ⊤) (j : Fin n) :
    coherenceVec T F j ≤ subsampledCoherenceReal T F p * Real.sqrt (p j) := by
  rcases le_or_gt (p j) 0 with hpj | hpj
  · have hzero : coherenceVec T F j = 0 :=
      (subsampledCoherence_ne_top_iff_of_nonpos T F p).mp hp j hpj
    rw [hzero]
    exact mul_nonneg (subsampledCoherenceReal_nonneg T F p) (Real.sqrt_nonneg (p j))
  · exact (div_le_iff₀ (Real.sqrt_pos.mpr hpj)).mp (div_sqrt_le_subsampledCoherenceReal hp j)

/-- Subsampled coherence is monotone with respect to set inclusion of cones. -/
theorem subsampledCoherence_mono {n : ℕ} {T₁ T₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hT : T₁ ⊆ T₂) (F : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℝ) :
    subsampledCoherence T₁ F p ≤ subsampledCoherence T₂ F p := by
  refine Finset.sup_le fun j _ ↦ ?_
  exact (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal (coherenceVec_mono hT F j)) _).trans
    (Finset.le_sup
      (f := fun k ↦ ENNReal.ofReal (coherenceVec T₂ F k) / ENNReal.ofReal (Real.sqrt (p k)))
      (Finset.mem_univ j))

/-- Real-valued subsampled coherence is monotone with respect to set inclusion when the larger
quantity is finite. -/
theorem subsampledCoherenceReal_mono {n : ℕ} {T₁ T₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hT : T₁ ⊆ T₂) (F : Matrix (Fin n) (Fin n) ℂ) {p : Fin n → ℝ}
    (hp : subsampledCoherence T₂ F p ≠ ⊤) :
    subsampledCoherenceReal T₁ F p ≤ subsampledCoherenceReal T₂ F p :=
  ENNReal.toReal_mono hp (subsampledCoherence_mono hT F p)

/-- Lower bound $\|\boldsymbol{\alpha}\|_2 \le \mu_{\mathcal{T}}(F, \boldsymbol{p})$ for any
probability vector $\boldsymbol{p} \in \Delta^{n-1}$. -/
theorem ennreal_ofReal_norm_coherenceVec_le {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n)))
    (F : Matrix (Fin n) (Fin n) ℂ) {p : Fin n → ℝ} (hp : p ∈ probSimplex n) :
    ENNReal.ofReal ‖coherenceVec T F‖ ≤ subsampledCoherence T F p := by
  by_cases hp_top : subsampledCoherence T F p = ⊤
  · rw [hp_top]
    exact le_top
  · rw [← ennreal_ofReal_subsampledCoherenceReal hp_top]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : ‖coherenceVec T F‖ ^ 2 ≤ subsampledCoherenceReal T F p ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
      calc
        ∑ j : Fin n, (coherenceVec T F j) ^ 2
            ≤ ∑ j : Fin n, (subsampledCoherenceReal T F p * Real.sqrt (p j)) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h0 : 0 ≤ coherenceVec T F j := coherenceVec_nonneg T F j
          have h1 : 0 ≤ subsampledCoherenceReal T F p * Real.sqrt (p j) :=
            mul_nonneg (subsampledCoherenceReal_nonneg T F p) (Real.sqrt_nonneg (p j))
          exact sq_le_sq' (by linarith) (coherenceVec_le_subsampledCoherenceReal_mul_sqrt hp_top j)
        _ = ∑ j : Fin n, subsampledCoherenceReal T F p ^ 2 * p j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt (hp.1 j)]
        _ = subsampledCoherenceReal T F p ^ 2 * ∑ j : Fin n, p j := by
          rw [← Finset.mul_sum]
        _ = subsampledCoherenceReal T F p ^ 2 := by rw [hp.2, mul_one]
    nlinarith [norm_nonneg (coherenceVec T F), subsampledCoherenceReal_nonneg T F p]

/-- For any unitary matrix $F$, any cone $\mathcal{T}$ whose piecewise linear expansion contains a
nonzero vector, and any $\boldsymbol{p} \in \Delta^{n-1}$, $\mu_{\mathcal{T}}(F, \boldsymbol{p})
\ge 1$. -/
theorem one_le_subsampledCoherence {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin n))}
    {F : Matrix (Fin n) (Fin n) ℂ} (hF : F ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {p : Fin n → ℝ} (hp : p ∈ probSimplex n)
    (hne : ∃ x ∈ piecewiseLinearExpansion T, x ≠ 0) :
    1 ≤ subsampledCoherence T F p := by
  calc
    (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal ‖coherenceVec T F‖ :=
      ENNReal.ofReal_le_ofReal (one_le_norm_coherenceVec hF hne)
    _ ≤ subsampledCoherence T F p := ennreal_ofReal_norm_coherenceVec_le T F hp

end SubsampledCoherence

section OptimalSampling

/-- Coherence-adapted sampling probability vector
$\boldsymbol{p}^*_j = \alpha_j^2 / \|\boldsymbol{\alpha}\|_2^2$. -/
noncomputable def optimalSamplingProb {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n)))
    (F : Matrix (Fin n) (Fin n) ℂ) : Fin n → ℝ :=
  fun j ↦ (coherenceVec T F j) ^ 2 / ‖coherenceVec T F‖ ^ 2

/-- Coordinate evaluation of `optimalSamplingProb`. -/
@[simp, grind =]
theorem optimalSamplingProb_apply {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n)))
    (F : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    optimalSamplingProb T F j = (coherenceVec T F j) ^ 2 / ‖coherenceVec T F‖ ^ 2 := by rfl

/-- Coordinates of `optimalSamplingProb` are nonnegative. -/
theorem optimalSamplingProb_nonneg {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n)))
    (F : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    0 ≤ optimalSamplingProb T F j :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- When the coherence vector is nonzero, `optimalSamplingProb` lies in the probability simplex. -/
theorem optimalSamplingProb_mem_simplex {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin n))}
    {F : Matrix (Fin n) (Fin n) ℂ} (h : coherenceVec T F ≠ 0) :
    optimalSamplingProb T F ∈ probSimplex n := by
  refine ⟨optimalSamplingProb_nonneg T F, ?_⟩
  simp only [optimalSamplingProb_apply, ← Finset.sum_div]
  have hnorm_sq : ∑ j : Fin n, (coherenceVec T F j) ^ 2 = ‖coherenceVec T F‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp
  rw [hnorm_sq]
  exact div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))

/-- When the coherence vector is nonzero, the coherence-adapted sampling distribution achieves
subsampled coherence $\|\boldsymbol{\alpha}\|_2$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem subsampledCoherence_optimalSamplingProb {n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin n))} {F : Matrix (Fin n) (Fin n) ℂ}
    (h : coherenceVec T F ≠ 0) :
    subsampledCoherence T F (optimalSamplingProb T F) = ENNReal.ofReal ‖coherenceVec T F‖ := by
  have hnorm : 0 < ‖coherenceVec T F‖ := norm_pos_iff.mpr h
  have hterm : ∀ j : Fin n,
      ENNReal.ofReal (coherenceVec T F j) /
        ENNReal.ofReal (Real.sqrt (optimalSamplingProb T F j)) =
        if coherenceVec T F j = 0 then 0 else ENNReal.ofReal ‖coherenceVec T F‖ := by
    intro j
    have hsqrt : Real.sqrt (optimalSamplingProb T F j) =
        coherenceVec T F j / ‖coherenceVec T F‖ := by
      rw [optimalSamplingProb_apply, ← div_pow]
      exact Real.sqrt_sq (div_nonneg (coherenceVec_nonneg T F j) hnorm.le)
    rw [hsqrt]
    by_cases hj : coherenceVec T F j = 0
    · rw [hj]
      simp
    · have hj_pos : 0 < coherenceVec T F j :=
        lt_of_le_of_ne (coherenceVec_nonneg T F j) (Ne.symm hj)
      have hdiv_pos : 0 < coherenceVec T F j / ‖coherenceVec T F‖ := div_pos hj_pos hnorm
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, ← ENNReal.ofReal_div_of_pos hdiv_pos,
        div_div_cancel₀ hj]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun j _ ↦ ?_
    rw [hterm j]
    split_ifs
    · exact bot_le
    · exact le_rfl
  · have hex : ∃ j₀ : Fin n, coherenceVec T F j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply h
      ext j
      simpa using hall j
    obtain ⟨j₀, hj₀⟩ := hex
    have hle : ENNReal.ofReal (coherenceVec T F j₀) /
        ENNReal.ofReal (Real.sqrt (optimalSamplingProb T F j₀)) ≤
        subsampledCoherence T F (optimalSamplingProb T F) :=
      Finset.le_sup (f := fun k ↦ ENNReal.ofReal (coherenceVec T F k) /
        ENNReal.ofReal (Real.sqrt (optimalSamplingProb T F k))) (Finset.mem_univ j₀)
    rwa [hterm j₀, ite_eq_right_iff.mpr fun h ↦ absurd h hj₀] at hle

/-- Real-valued subsampled coherence of the coherence-adapted distribution equals
$\|\boldsymbol{\alpha}\|_2$. -/
theorem subsampledCoherenceReal_optimalSamplingProb {n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin n))} {F : Matrix (Fin n) (Fin n) ℂ}
    (h : coherenceVec T F ≠ 0) :
    subsampledCoherenceReal T F (optimalSamplingProb T F) = ‖coherenceVec T F‖ := by
  rw [subsampledCoherenceReal, subsampledCoherence_optimalSamplingProb h,
    ENNReal.toReal_ofReal (norm_nonneg _)]

/-- **Optimality of the coherence-adapted sampling scheme**: `optimalSamplingProb` minimizes
`subsampledCoherence` over the probability simplex `probSimplex n`. -/
theorem optimalSamplingProb_isMin {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin n)))
    (F : Matrix (Fin n) (Fin n) ℂ) {p : Fin n → ℝ} (hp : p ∈ probSimplex n) :
    subsampledCoherence T F (optimalSamplingProb T F) ≤ subsampledCoherence T F p := by
  by_cases h : coherenceVec T F = 0
  · have hzero : subsampledCoherence T F (optimalSamplingProb T F) = 0 := by
      rw [subsampledCoherence, ← bot_eq_zero, Finset.sup_eq_bot_iff]
      intro j _
      simp [h]
    rw [hzero]
    exact bot_le
  · rw [subsampledCoherence_optimalSamplingProb h]
    exact ennreal_ofReal_norm_coherenceVec_le T F hp

/-- Real-valued optimality of `optimalSamplingProb` over `probSimplex n` for all distributions
with finite subsampled coherence. -/
theorem subsampledCoherenceReal_optimalSamplingProb_le {n : ℕ}
    (T : Set (EuclideanSpace ℝ (Fin n))) (F : Matrix (Fin n) (Fin n) ℂ)
    {p : Fin n → ℝ} (hp : p ∈ probSimplex n) (hp_top : subsampledCoherence T F p ≠ ⊤) :
    subsampledCoherenceReal T F (optimalSamplingProb T F) ≤ subsampledCoherenceReal T F p :=
  ENNReal.toReal_mono hp_top (optimalSamplingProb_isMin T F hp)

end OptimalSampling

end Papers.arxiv_2310_04984
