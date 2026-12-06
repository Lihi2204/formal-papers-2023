module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Probabilistic Bounds
   for Data Storage with Feature Selection and Undersampling", arXiv:2309.13653 (v1),
   https://arxiv.org/abs/2309.13653. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13653.DependentEncoding

/-!
# Data Storage with Feature Selection and Correlated Non-Vacuity Witness

Formalization of the *Data Storage With Feature Selection* subsection of Section 2
(`msast_prob_bds_str.tex:333-344`) of Ghurumuruhan Ganesan,
*"Probabilistic Bounds for Data Storage with Feature Selection and Undersampling"*
(`arXiv:2309.13653v1`), building on `Papers.«arxiv-2309.13653».DependentEncoding`.

## Main declarations

- `Papers.«arxiv-2309.13653».splitFeaturesEquiv`,
  `Papers.«arxiv-2309.13653».splitFeaturesPMF`,
  `Papers.«arxiv-2309.13653».jointEntropyBase2_splitFeaturesPMF`:
  exact partition of an `m`-feature vector `(Fin m → α)` and its joint law along any selected
  feature subset `S : Finset (Fin m)`.
- `Papers.«arxiv-2309.13653».dropFeaturesPMF`,
  `Papers.«arxiv-2309.13653».secondMarginalEntropyBase2_dropFeaturesPMF_eq_zero`,
  `Papers.«arxiv-2309.13653».jointEntropyBase2_dropFeaturesPMF_eq`,
  `Papers.«arxiv-2309.13653».hasUniformProbBounds_dropFeaturesPMF`,
  `Papers.«arxiv-2309.13653».HasFirstMarginalEntropyLimit`,
  `Papers.«arxiv-2309.13653».hasEntropyLimits_dropFeaturesPMF`,
  `Papers.«arxiv-2309.13653».StandaloneEncoder`,
  `Papers.«arxiv-2309.13653».standaloneErrorProb`,
  `Papers.«arxiv-2309.13653».eventually_exists_standaloneEncoder_errorProb_le`,
  `Papers.«arxiv-2309.13653».eventually_forall_standaloneEncoder_errorProb_ge`:
  trivial-side-information (`Y = Unit`, `H_Y = 0`, representing the paper's discarded-nothing
  specialization `\mathcal{Y} = \emptyset` at `msast_prob_bds_str.tex:341`) and resulting
  standalone encoding achievability and converse bounds around rate `H_X`.
- `Papers.«arxiv-2309.13653».hasEntropyLimits_const`,
  `Papers.«arxiv-2309.13653».secondMarginalEntropyBase2_le_jointEntropyBase2`,
  `Papers.«arxiv-2309.13653».entropyLimit_second_le_joint`,
  `Papers.«arxiv-2309.13653».entropyLimit_joint_le_add`,
  `Papers.«arxiv-2309.13653».storageSavingsRatio_nonneg`,
  `Papers.«arxiv-2309.13653».storageSavingsRatio_le_one`:
  i.i.d. Slepian–Wolf specialization, asymptotic entropy monotonicity and subadditivity, and
  `0 ≤ 1 - (H_XY - H_Y) / H_X ≤ 1`.
- `Papers.«arxiv-2309.13653».correlatedBoolPMF`,
  `Papers.«arxiv-2309.13653».correlatedBoolPMF_nonvacuity`:
  concrete correlated distribution on `Bool × Bool` witnessing dependent achievability at rate
  `R = 7 / 8`, standalone converse failure at the same rate, and strictly positive storage savings
  ratio `3 / 16 ≤ 1 - (H_XY - H_Y) / H_X ≤ 5 / 8`.
-/

public section

namespace Papers.arxiv_2309_13653

open scoped BigOperators ENNReal

/-! ### Feature-Set Partition of $m$-Dimensional Data Vectors -/

section FeaturePartition

/-- Canonical equivalence splitting an `m`-feature vector `(Fin m → α)` into retained features
indexed by `{i : Fin m // i ∈ S}` and discarded features indexed by `{j : Fin m // j ∉ S}`. -/
def splitFeaturesEquiv (α : Type*) {m : ℕ} (S : Finset (Fin m)) :
    (Fin m → α) ≃ ({i : Fin m // i ∈ S} → α) × ({j : Fin m // j ∉ S} → α) where
  toFun z := (fun i ↦ z i.1, fun j ↦ z j.1)
  invFun xy i := if hi : i ∈ S then xy.1 ⟨i, hi⟩ else xy.2 ⟨i, hi⟩
  left_inv z := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  right_inv xy := by
    ext i
    · simp [i.2]
    · simp [i.2]

/-- Pointwise evaluation of `splitFeaturesEquiv`. -/
theorem splitFeaturesEquiv_apply (α : Type*) {m : ℕ} (S : Finset (Fin m))
    (z : Fin m → α) :
    splitFeaturesEquiv α S z = (fun i ↦ z i.1, fun j ↦ z j.1) := by rfl

/-- Joint feature distribution induced on `(retained, discarded)` coordinate blocks along `S`. -/
noncomputable def splitFeaturesPMF {α : Type*} {m : ℕ}
    (q : PMF (Fin m → α)) (S : Finset (Fin m)) :
    PMF (({i : Fin m // i ∈ S} → α) × ({j : Fin m // j ∉ S} → α)) :=
  q.map (splitFeaturesEquiv α S)

/-- Definitional unfolding of `splitFeaturesPMF`. -/
theorem splitFeaturesPMF_def {α : Type*} {m : ℕ}
    (q : PMF (Fin m → α)) (S : Finset (Fin m)) :
    splitFeaturesPMF q S = q.map (splitFeaturesEquiv α S) := by rfl

/-- Pointwise evaluation of `splitFeaturesPMF` via the inverse splitting equivalence. -/
theorem splitFeaturesPMF_apply {α : Type*} {m : ℕ}
    (q : PMF (Fin m → α)) (S : Finset (Fin m))
    (xy : ({i : Fin m // i ∈ S} → α) × ({j : Fin m // j ∉ S} → α)) :
    splitFeaturesPMF q S xy = q ((splitFeaturesEquiv α S).symm xy) := by
  classical
  rw [splitFeaturesPMF_def, PMF.map_apply, tsum_eq_single ((splitFeaturesEquiv α S).symm xy)]
  · simp
  · intro z hz
    have hne : splitFeaturesEquiv α S z ≠ xy := fun h ↦
      hz ((splitFeaturesEquiv α S).eq_symm_apply.mpr h)
    simp [Ne.symm hne]

/-- The first marginal of `splitFeaturesPMF q S` is the restriction of `q` to retained features
in `S`. -/
theorem firstMarginalPMF_splitFeaturesPMF {α : Type*} {m : ℕ}
    (q : PMF (Fin m → α)) (S : Finset (Fin m)) :
    firstMarginalPMF (splitFeaturesPMF q S) = q.map (fun z (i : {i : Fin m // i ∈ S}) ↦ z i.1) := by
  rw [firstMarginalPMF_def, splitFeaturesPMF_def, PMF.map_comp]
  rfl

/-- The second marginal of `splitFeaturesPMF q S` is the restriction of `q` to discarded features
outside `S`. -/
theorem secondMarginalPMF_splitFeaturesPMF {α : Type*} {m : ℕ}
    (q : PMF (Fin m → α)) (S : Finset (Fin m)) :
    secondMarginalPMF (splitFeaturesPMF q S) =
      q.map (fun z (j : {j : Fin m // j ∉ S}) ↦ z j.1) := by
  rw [secondMarginalPMF_def, splitFeaturesPMF_def, PMF.map_comp]
  rfl

/-- Splitting an `m`-feature distribution `q` into retained and discarded coordinates preserves
joint base-$2$ Shannon entropy. -/
theorem jointEntropyBase2_splitFeaturesPMF {α : Type*} [Fintype α] {m : ℕ}
    (q : PMF (Fin m → α)) (S : Finset (Fin m)) :
    jointEntropyBase2 (splitFeaturesPMF q S) = InformationTheory.pmfEntropyBase 2 q := by
  classical
  rw [jointEntropyBase2_def, pmfEntropyBase_two_eq, pmfEntropyBase_two_eq]
  congr 1
  rw [← Equiv.sum_comp (splitFeaturesEquiv α S)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [splitFeaturesPMF_apply, Equiv.symm_apply_apply]

end FeaturePartition

/-! ### Trivial Side Information and Standalone Encoding Without Discarded Features -/

section StandaloneEncoding

variable {X Y : Type*}

/-- Collapse a joint distribution `q : PMF (X × Y)` to `PMF (X × Unit)` by discarding the `Y`
coordinate, formalizing the no-side-information specialization (`\mathcal{Y} = \emptyset` at
`msast_prob_bds_str.tex:341`, i.e., singleton side information with zero entropy). -/
noncomputable def dropFeaturesPMF (q : PMF (X × Y)) : PMF (X × Unit) :=
  q.map (fun xy ↦ (xy.1, ()))

/-- Definitional unfolding of `dropFeaturesPMF`. -/
theorem dropFeaturesPMF_def (q : PMF (X × Y)) :
    dropFeaturesPMF q = q.map (fun xy ↦ (xy.1, ())) := by rfl

/-- Pointwise evaluation of `dropFeaturesPMF` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem dropFeaturesPMF_apply (q : PMF (X × Y)) (x : X) (u : Unit) :
    dropFeaturesPMF q (x, u) = firstMarginalPMF q x := by
  classical
  rw [dropFeaturesPMF_def, firstMarginalPMF_def, PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun xy ↦ ?_
  by_cases hx : x = xy.1 <;> simp [hx, Prod.ext_iff]

/-- Pointwise real-valued evaluation of `dropFeaturesPMF`. -/
@[grind =]
theorem dropFeaturesPMF_toReal (q : PMF (X × Y)) (x : X) (u : Unit) :
    (dropFeaturesPMF q (x, u)).toReal = (firstMarginalPMF q x).toReal := by
  rw [dropFeaturesPMF_apply]

/-- The first marginal of `dropFeaturesPMF q` coincides with `firstMarginalPMF q`. -/
@[simp]
theorem firstMarginalPMF_dropFeaturesPMF (q : PMF (X × Y)) :
    firstMarginalPMF (dropFeaturesPMF q) = firstMarginalPMF q := by
  simp_rw [firstMarginalPMF_def, dropFeaturesPMF_def, PMF.map_comp]
  rfl

/-- The second marginal of `dropFeaturesPMF q` is the point mass `PMF.pure ()`. -/
@[simp]
theorem secondMarginalPMF_dropFeaturesPMF (q : PMF (X × Y)) :
    secondMarginalPMF (dropFeaturesPMF q) = PMF.pure () := by
  rw [secondMarginalPMF_def, dropFeaturesPMF_def, PMF.map_comp]
  exact PMF.map_const q ()

/-- Base-$2$ first-marginal entropy is preserved by `dropFeaturesPMF`. -/
@[simp]
theorem firstMarginalEntropyBase2_dropFeaturesPMF_eq [Fintype X] (q : PMF (X × Y)) :
    firstMarginalEntropyBase2 (dropFeaturesPMF q) = firstMarginalEntropyBase2 q := by
  rw [firstMarginalEntropyBase2_def, firstMarginalPMF_dropFeaturesPMF,
    firstMarginalEntropyBase2_def]

/-- Trivial `Unit` side information has zero base-$2$ entropy:
`secondMarginalEntropyBase2 (dropFeaturesPMF q) = 0`. -/
@[simp]
theorem secondMarginalEntropyBase2_dropFeaturesPMF_eq_zero (q : PMF (X × Y)) :
    secondMarginalEntropyBase2 (dropFeaturesPMF q) = 0 := by
  rw [secondMarginalEntropyBase2_def, secondMarginalPMF_dropFeaturesPMF,
    InformationTheory.pmfEntropyBase_pure]

/-- Joint entropy after discarding side information equals the first-marginal entropy
`H(X_i)`: `jointEntropyBase2 (dropFeaturesPMF q) = firstMarginalEntropyBase2 q`. -/
theorem jointEntropyBase2_dropFeaturesPMF_eq [Fintype X] (q : PMF (X × Y)) :
    jointEntropyBase2 (dropFeaturesPMF q) = firstMarginalEntropyBase2 q := by
  rw [jointEntropyBase2_eq_sum, firstMarginalEntropyBase2_eq_sum, Fintype.sum_prod_type]
  simp_rw [dropFeaturesPMF_toReal, Fintype.sum_unique]

/-- Uniform probability bounds `HasUniformProbBounds p ε₁ ε₂` transfer to the dropped-feature
distributions `fun i ↦ dropFeaturesPMF (p i)` with lower bound `ε₁` and upper bound `1`. -/
theorem hasUniformProbBounds_dropFeaturesPMF [Finite X] [Finite Y]
    (p : ℕ → PMF (X × Y)) {ε₁ ε₂ : ℝ} (hprob : HasUniformProbBounds p ε₁ ε₂) :
    HasUniformProbBounds (fun i ↦ dropFeaturesPMF (p i)) ε₁ 1 := by
  cases nonempty_fintype X
  cases nonempty_fintype Y
  obtain ⟨⟨_, y₀⟩, _⟩ := (p 0).support_nonempty
  have hp := (hasUniformProbBounds_def p ε₁ ε₂).mp hprob
  rw [hasUniformProbBounds_def]
  refine ⟨fun i x _ ↦ ?_, fun i _ ↦ ?_⟩
  · rw [dropFeaturesPMF_toReal, firstMarginalPMF_toReal]
    refine ⟨?_, ?_⟩
    · exact (hp.1 i x y₀).1.trans
        (Finset.single_le_sum (f := fun b : Y ↦ (p i (x, b)).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ y₀))
    · rw [← firstMarginalPMF_toReal]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((firstMarginalPMF (p i)).coe_le_one x)
  · rw [secondMarginalPMF_dropFeaturesPMF, PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one]
    refine ⟨(hp.2 0 y₀).1.trans ?_, le_rfl⟩
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((secondMarginalPMF (p 0)).coe_le_one y₀)

/-- Cesàro limit of the average first-marginal base-$2$ Shannon entropies
$\frac{1}{n} \sum_{i=0}^{n-1} H(X_i) \to H_X$ (`msast_prob_bds_str.tex:341`). -/
def HasFirstMarginalEntropyLimit [Fintype X]
    (p : ℕ → PMF (X × Y)) (H_X : ℝ) : Prop :=
  Filter.Tendsto
    (fun n : ℕ ↦ (∑ i ∈ Finset.range n, firstMarginalEntropyBase2 (p i)) / (n : ℝ))
    Filter.atTop (nhds H_X)

/-- Definitional unfolding of `HasFirstMarginalEntropyLimit`. -/
theorem hasFirstMarginalEntropyLimit_def [Fintype X]
    (p : ℕ → PMF (X × Y)) (H_X : ℝ) :
    HasFirstMarginalEntropyLimit p H_X ↔
      Filter.Tendsto
        (fun n : ℕ ↦ (∑ i ∈ Finset.range n, firstMarginalEntropyBase2 (p i)) / (n : ℝ))
        Filter.atTop (nhds H_X) := by rfl

/-- `HasFirstMarginalEntropyLimit p H_X` induces `HasEntropyLimits (fun i ↦ dropFeaturesPMF (p i))
H_X 0`. -/
theorem hasEntropyLimits_dropFeaturesPMF [Fintype X]
    (p : ℕ → PMF (X × Y)) {H_X : ℝ} (hX : HasFirstMarginalEntropyLimit p H_X) :
    HasEntropyLimits (fun i ↦ dropFeaturesPMF (p i)) H_X 0 := by
  rw [hasEntropyLimits_def]
  simp_rw [jointEntropyBase2_dropFeaturesPMF_eq, secondMarginalEntropyBase2_dropFeaturesPMF_eq_zero,
    Finset.sum_const_zero, zero_div]
  exact ⟨(hasFirstMarginalEntropyLimit_def p H_X).mp hX, tendsto_const_nhds⟩

/-- An $n$-length standalone encoder of $X^n$ based on a binary code
$\mathcal{C} \subseteq \{0, 1\}^n$, independent of discarded features $Y^n$. -/
structure StandaloneEncoder (X : Type*) (n : ℕ) (C : Finset (Fin n → Bool)) where
  /-- The single side-information-free encoding map $\{0, 1\}^n \to X^n$. -/
  encode : (Fin n → Bool) → (Fin n → X)
  /-- The encoding map is injective on $\mathcal{C}$. -/
  injOn : Set.InjOn encode (C : Set (Fin n → Bool))

/-- Lift a standalone encoder `f` to a constant-in-`Y` `DependentEncoder X Y n C`. -/
def StandaloneEncoder.toDependentEncoder (Y : Type*) {n : ℕ} {C : Finset (Fin n → Bool)}
    (f : StandaloneEncoder X n C) : DependentEncoder X Y n C where
  encode _ := f.encode
  injOn _ := f.injOn

/-- Definitional unfolding of `StandaloneEncoder.toDependentEncoder`. -/
theorem StandaloneEncoder.toDependentEncoder_def (Y : Type*) {n : ℕ}
    {C : Finset (Fin n → Bool)} (f : StandaloneEncoder X n C) :
    f.toDependentEncoder Y = ⟨fun _ ↦ f.encode, fun _ ↦ f.injOn⟩ := by rfl

/-- Pointwise evaluation of `StandaloneEncoder.toDependentEncoder`. -/
@[simp]
theorem StandaloneEncoder.toDependentEncoder_encode (Y : Type*) {n : ℕ}
    {C : Finset (Fin n → Bool)} (f : StandaloneEncoder X n C) (y : Fin n → Y) :
    (f.toDependentEncoder Y).encode y = f.encode := by rfl

/-- Probability of error $\mathbb{P}(U \notin f(\mathcal{C}))$ of a standalone encoder `f`. -/
noncomputable def standaloneErrorProb [Fintype X]
    (p : ℕ → PMF (X × Y)) {n : ℕ} {C : Finset (Fin n → Bool)}
    (f : StandaloneEncoder X n C) : ℝ :=
  ∑ u : Fin n → X,
    Set.indicator {u | u ∉ f.encode '' (C : Set (Fin n → Bool))} (firstTupleProb p n) u

/-- Definitional unfolding of `standaloneErrorProb`. -/
theorem standaloneErrorProb_def [Fintype X]
    (p : ℕ → PMF (X × Y)) {n : ℕ} {C : Finset (Fin n → Bool)}
    (f : StandaloneEncoder X n C) :
    standaloneErrorProb p f =
      ∑ u : Fin n → X,
        Set.indicator {u | u ∉ f.encode '' (C : Set (Fin n → Bool))}
          (firstTupleProb p n) u := by rfl

/-- The dependent encoding error probability of `f.toDependentEncoder Y` equals
`standaloneErrorProb p f`. -/
theorem encodingErrorProb_toDependentEncoder [Fintype X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) {n : ℕ} {C : Finset (Fin n → Bool)}
    (f : StandaloneEncoder X n C) :
    encodingErrorProb p (f.toDependentEncoder Y) = standaloneErrorProb p f := by
  rw [encodingErrorProb_def, standaloneErrorProb_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ∈ f.encode '' (C : Set (Fin n → Bool))
  · have hnot : u ∉ {u | u ∉ f.encode '' (C : Set (Fin n → Bool))} := by simpa using hu
    rw [Set.indicator_of_notMem hnot]
    exact Finset.sum_eq_zero fun v _ ↦ by
      have hnot' : u ∉ {u | u ∉ (f.toDependentEncoder Y).encode v '' (C : Set (Fin n → Bool))} :=
        hnot
      exact Set.indicator_of_notMem hnot' _
  · have hmem : u ∈ {u | u ∉ f.encode '' (C : Set (Fin n → Bool))} := hu
    rw [Set.indicator_of_mem hmem]
    simp_rw [StandaloneEncoder.toDependentEncoder, Set.indicator_of_mem hmem]
    exact sum_jointTupleProb_snd_eq_firstTupleProb p n u

private lemma firstTupleProb_dropFeaturesPMF
    (p : ℕ → PMF (X × Y)) (n : ℕ) (u : Fin n → X) :
    firstTupleProb (fun i ↦ dropFeaturesPMF (p i)) n u = firstTupleProb p n u := by
  simp_rw [firstTupleProb_def, firstMarginalPMF_dropFeaturesPMF]

/-- Discarding `Y` preserves `standaloneErrorProb p f`. -/
theorem standaloneErrorProb_dropFeaturesPMF [Fintype X]
    (p : ℕ → PMF (X × Y)) {n : ℕ} {C : Finset (Fin n → Bool)}
    (f : StandaloneEncoder X n C) :
    standaloneErrorProb (fun i ↦ dropFeaturesPMF (p i)) f = standaloneErrorProb p f := by
  have h : firstTupleProb (fun i ↦ dropFeaturesPMF (p i)) n = firstTupleProb p n :=
    funext (firstTupleProb_dropFeaturesPMF p n)
  rw [standaloneErrorProb_def (fun i ↦ dropFeaturesPMF (p i)) f, standaloneErrorProb_def p f, h]

/-- **Standalone encoding achievability without side information** (`msast_prob_bds_str.tex:341`):
by specializing Theorem 1(a) to `dropFeaturesPMF (p i)` (`Y = Unit`, `H_Y = 0`), whenever
`X` is nontrivial and `R > H_X + 5 * ε`, binary codes of size exceeding `2^(n * R) - 1`
eventually admit a standalone encoder `f₀` of `(X_1, ..., X_n)` with error probability at most
`4 * ε`. -/
theorem eventually_exists_standaloneEncoder_errorProb_le
    [Fintype X] [Finite Y] [Nontrivial X]
    (p : ℕ → PMF (X × Y)) {ε₁ ε₂ H_X ε R : ℝ}
    (hε₁ : 0 < ε₁) (hprob : HasUniformProbBounds p ε₁ ε₂)
    (hX : HasFirstMarginalEntropyLimit p H_X)
    (hε : 0 < ε) (hR_pos : 0 < R) (hR_gt : H_X + 5 * ε < R)
    (C : ∀ n : ℕ, Finset (Fin n → Bool))
    (hC : ∀ n : ℕ, (2 : ℝ) ^ ((n : ℝ) * R) - 1 < ((C n).card : ℝ)) :
    ∀ᶠ n in Filter.atTop,
      ∃ f₀ : StandaloneEncoder X n (C n), standaloneErrorProb p f₀ ≤ 4 * ε := by
  have hev := eventually_exists_dependentEncoder_errorProb_le
    (fun i ↦ dropFeaturesPMF (p i)) hε₁ (hasUniformProbBounds_dropFeaturesPMF p hprob)
    (hasEntropyLimits_dropFeaturesPMF p hX) hε hR_pos (by linarith) C hC
  refine hev.mono fun n ⟨f₀, hf₀⟩ ↦ ?_
  let g : StandaloneEncoder X n (C n) := ⟨f₀.encode default, f₀.injOn default⟩
  refine ⟨g, ?_⟩
  have heq : standaloneErrorProb p g =
      encodingErrorProb (fun i ↦ dropFeaturesPMF (p i)) f₀ := by
    rw [← standaloneErrorProb_dropFeaturesPMF p g,
      ← encodingErrorProb_toDependentEncoder (fun i ↦ dropFeaturesPMF (p i)) g,
      encodingErrorProb_def, encodingErrorProb_def]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hv : v = default := Subsingleton.elim v default
    rw [hv]
    rfl
  linarith

/-- **Standalone encoding converse without side information** (`msast_prob_bds_str.tex:341`):
by specializing Theorem 1(b) to `dropFeaturesPMF (p i)` (`Y = Unit`, `H_Y = 0`), whenever
`R < H_X - 3 * ε`, binary codes of size at most `2^(n * R) + 1` eventually force every standalone
encoder `f` to have error probability at least `1 - 4 * ε`. -/
theorem eventually_forall_standaloneEncoder_errorProb_ge
    [Fintype X] [Finite Y]
    (p : ℕ → PMF (X × Y)) {ε₁ ε₂ H_X ε R : ℝ}
    (hε₁ : 0 < ε₁) (hprob : HasUniformProbBounds p ε₁ ε₂)
    (hX : HasFirstMarginalEntropyLimit p H_X)
    (hε : 0 < ε) (hR_pos : 0 < R) (hR_lt : R < H_X - 3 * ε)
    (C : ∀ n : ℕ, Finset (Fin n → Bool))
    (hC : ∀ n : ℕ, ((C n).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) + 1) :
    ∀ᶠ n in Filter.atTop,
      ∀ f : StandaloneEncoder X n (C n), 1 - 4 * ε ≤ standaloneErrorProb p f := by
  cases nonempty_fintype Y
  have hev := eventually_forall_dependentEncoder_errorProb_ge
    (fun i ↦ dropFeaturesPMF (p i)) hε₁ (hasUniformProbBounds_dropFeaturesPMF p hprob)
    (hasEntropyLimits_dropFeaturesPMF p hX) hε hR_pos (by linarith) C hC
  refine hev.mono fun n hn f ↦ ?_
  have hlow := hn (f.toDependentEncoder Unit)
  rwa [encodingErrorProb_toDependentEncoder, standaloneErrorProb_dropFeaturesPMF] at hlow

end StandaloneEncoding

/-! ### Stationary Specialization, Entropy Inequalities, and Storage Savings Ratio -/

section StorageSavings

variable {X Y : Type*}

private lemma tendsto_cesaro_const (c : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (∑ _i ∈ Finset.range n, c) / (n : ℝ))
      Filter.atTop (nhds c) := by
  refine (tendsto_const_nhds (x := c)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ c hn_ne]

/-- **i.i.d. Slepian–Wolf specialization**: a stationary sequence `fun _ ↦ q` satisfies
`HasEntropyLimits (fun _ ↦ q) (jointEntropyBase2 q) (secondMarginalEntropyBase2 q)`. -/
theorem hasEntropyLimits_const [Fintype X] [Fintype Y] (q : PMF (X × Y)) :
    HasEntropyLimits (fun _ ↦ q) (jointEntropyBase2 q) (secondMarginalEntropyBase2 q) := by
  rw [hasEntropyLimits_def]
  exact ⟨tendsto_cesaro_const (jointEntropyBase2 q),
    tendsto_cesaro_const (secondMarginalEntropyBase2 q)⟩

/-- Monotonicity of base-$2$ Shannon entropy on a joint pair: `H(Y_i) ≤ H(X_i, Y_i)`. -/
theorem secondMarginalEntropyBase2_le_jointEntropyBase2 [Fintype X] [Fintype Y]
    (q : PMF (X × Y)) :
    secondMarginalEntropyBase2 q ≤ jointEntropyBase2 q := by
  rw [secondMarginalEntropyBase2_eq_sum, jointEntropyBase2_eq_sum, Fintype.sum_prod_type_right]
  have hy_eq : ∀ y : Y,
      -((secondMarginalPMF q y).toReal * Real.logb 2 (secondMarginalPMF q y).toReal) =
        ∑ x : X, -((q (x, y)).toReal * Real.logb 2 (secondMarginalPMF q y).toReal) := fun y ↦ by
    rw [secondMarginalPMF_toReal, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [hy_eq y, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hq : (q (x, y)).toReal = 0
  · simp [hq]
  · have hq_pos : 0 < (q (x, y)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq)
    have hq_le_y : (q (x, y)).toReal ≤ (secondMarginalPMF q y).toReal := by
      rw [secondMarginalPMF_toReal]
      exact Finset.single_le_sum (f := fun a : X ↦ (q (a, y)).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)
    have hlog : Real.logb 2 (q (x, y)).toReal ≤ Real.logb 2 (secondMarginalPMF q y).toReal :=
      Real.logb_le_logb_of_le one_lt_two hq_pos hq_le_y
    nlinarith

/-- Under `HasEntropyLimits p H_XY H_Y`, the Cesàro entropy limits satisfy `H_Y ≤ H_XY`. -/
theorem entropyLimit_second_le_joint [Fintype X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) {H_XY H_Y : ℝ} (hent : HasEntropyLimits p H_XY H_Y) :
    H_Y ≤ H_XY := by
  have hlim := (hasEntropyLimits_def p H_XY H_Y).mp hent
  refine le_of_tendsto_of_tendsto hlim.2 hlim.1 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ ↦ secondMarginalEntropyBase2_le_jointEntropyBase2 (p i))
    (Nat.cast_nonneg n)

/-- **Asymptotic entropy subadditivity** (`msast_prob_bds_str.tex:343`): if
`HasEntropyLimits p H_XY H_Y` and `(1 / n) * ∑_{i < n} H(X_i) → H_X`, then `H_XY ≤ H_X + H_Y`.
-/
theorem entropyLimit_joint_le_add [Fintype X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) {H_XY H_X H_Y : ℝ}
    (hent : HasEntropyLimits p H_XY H_Y)
    (hX : HasFirstMarginalEntropyLimit p H_X) :
    H_XY ≤ H_X + H_Y := by
  have hlim := (hasEntropyLimits_def p H_XY H_Y).mp hent
  have hXlim := (hasFirstMarginalEntropyLimit_def p H_X).mp hX
  refine le_of_tendsto_of_tendsto hlim.1 (hXlim.add hlim.2) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  rw [← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun i _ ↦ jointEntropyBase2_le_add (p i)))
    (Nat.cast_nonneg n)

/-- Nonnegativity of the relative storage savings ratio `1 - (H_XY - H_Y) / H_X` under
`H_X > 0` and `H_XY ≤ H_X + H_Y` (`msast_prob_bds_str.tex:343`). -/
theorem storageSavingsRatio_nonneg {H_XY H_X H_Y : ℝ}
    (hX : 0 < H_X) (hle : H_XY ≤ H_X + H_Y) :
    0 ≤ storageSavingsRatio H_XY H_X H_Y := by
  rw [storageSavingsRatio_def, sub_nonneg, div_le_one hX]
  linarith

/-- Upper bound `storageSavingsRatio H_XY H_X H_Y ≤ 1` when `0 < H_X` and `H_Y ≤ H_XY`. -/
theorem storageSavingsRatio_le_one {H_XY H_X H_Y : ℝ}
    (hX : 0 < H_X) (hle : H_Y ≤ H_XY) :
    storageSavingsRatio H_XY H_X H_Y ≤ 1 := by
  rw [storageSavingsRatio_def]
  have hnn : 0 ≤ (H_XY - H_Y) / H_X := div_nonneg (sub_nonneg.mpr hle) hX.le
  linarith

end StorageSavings

/-! ### Concrete Correlated Source Non-Vacuity Witness -/

section Witness

/-- Concrete correlated binary joint distribution on `Bool × Bool` assigning mass `7 / 16` to
`(true, true)` and `(false, false)` and mass `1 / 16` to `(true, false)` and `(false, true)`. -/
noncomputable def correlatedBoolPMF : PMF (Bool × Bool) :=
  PMF.ofFintype
    (fun xy : Bool × Bool ↦ if xy.1 = xy.2 then (7 : ℝ≥0∞) / 16 else (1 : ℝ≥0∞) / 16)
    (by
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, Bool.true_eq_false]
      simp only [↓reduceIte]
      have h1 : (7 : ℝ≥0∞) / 16 + 1 / 16 = 8 / 16 := by
        rw [← ENNReal.add_div]; norm_num
      have h2 : (1 : ℝ≥0∞) / 16 + 7 / 16 = 8 / 16 := by
        rw [← ENNReal.add_div]; norm_num
      rw [ite_eq_right (fun h ↦ Bool.false_ne_true h), h1, h2, ← ENNReal.add_div,
        show (8 : ℝ≥0∞) + 8 = 16 by norm_num]
      exact ENNReal.div_self (by norm_num) (by simp))

/-- Pointwise `ℝ≥0∞`-valued evaluation of `correlatedBoolPMF`. -/
theorem correlatedBoolPMF_apply (x y : Bool) :
    correlatedBoolPMF (x, y) = if x = y then (7 : ℝ≥0∞) / 16 else (1 : ℝ≥0∞) / 16 := by
  rw [correlatedBoolPMF, PMF.ofFintype_apply]

/-- Pointwise real-valued probability of `correlatedBoolPMF`. -/
theorem correlatedBoolPMF_toReal (x y : Bool) :
    (correlatedBoolPMF (x, y)).toReal = if x = y then 7 / 16 else 1 / 16 := by
  rw [correlatedBoolPMF, PMF.ofFintype_apply]
  split_ifs <;> norm_num

/-- Uniform second marginal of `correlatedBoolPMF`. -/
theorem secondMarginalPMF_correlatedBoolPMF_toReal (y : Bool) :
    (secondMarginalPMF correlatedBoolPMF y).toReal = 1 / 2 := by
  rw [secondMarginalPMF_toReal, Fintype.sum_bool,
    correlatedBoolPMF_toReal, correlatedBoolPMF_toReal]
  cases y <;> norm_num

/-- Uniform first marginal of `correlatedBoolPMF`. -/
theorem firstMarginalPMF_correlatedBoolPMF_toReal (x : Bool) :
    (firstMarginalPMF correlatedBoolPMF x).toReal = 1 / 2 := by
  rw [firstMarginalPMF_toReal, Fintype.sum_bool,
    correlatedBoolPMF_toReal, correlatedBoolPMF_toReal]
  cases x <;> norm_num

/-- Second-marginal base-$2$ entropy of `correlatedBoolPMF` equals `1`. -/
theorem secondMarginalEntropyBase2_correlatedBoolPMF :
    secondMarginalEntropyBase2 correlatedBoolPMF = 1 := by
  have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    have h : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
    rw [h, Real.logb_rpow zero_lt_two (ne_of_gt one_lt_two)]
  rw [secondMarginalEntropyBase2_eq_sum, Fintype.sum_bool,
    secondMarginalPMF_correlatedBoolPMF_toReal true,
    secondMarginalPMF_correlatedBoolPMF_toReal false, hlog]
  norm_num

/-- First-marginal base-$2$ entropy of `correlatedBoolPMF` equals `1`. -/
theorem firstMarginalEntropyBase2_correlatedBoolPMF :
    firstMarginalEntropyBase2 correlatedBoolPMF = 1 := by
  have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    have h : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
    rw [h, Real.logb_rpow zero_lt_two (ne_of_gt one_lt_two)]
  rw [firstMarginalEntropyBase2_eq_sum, Fintype.sum_bool,
    firstMarginalPMF_correlatedBoolPMF_toReal true,
    firstMarginalPMF_correlatedBoolPMF_toReal false, hlog]
  norm_num

/-- Sharp bounds `11 / 8 ≤ jointEntropyBase2 correlatedBoolPMF ≤ 29 / 16` on the joint entropy
$H(X, Y) = 4 - \frac{7}{8} \log_2 7$. -/
theorem jointEntropyBase2_correlatedBoolPMF_bounds :
    (11 / 8 : ℝ) ≤ jointEntropyBase2 correlatedBoolPMF ∧
      jointEntropyBase2 correlatedBoolPMF ≤ 29 / 16 := by
  have hlog16 : Real.logb 2 (16 : ℝ) = 4 := by
    have h : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [h, Real.logb_rpow zero_lt_two (ne_of_gt one_lt_two)]
  have hlog716 : Real.logb 2 (7 / 16 : ℝ) = Real.logb 2 7 - 4 := by
    rw [Real.logb_div (by norm_num) (by norm_num), hlog16]
  have hlog116 : Real.logb 2 (1 / 16 : ℝ) = -4 := by
    have h : (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℝ) := by norm_num
    rw [h, Real.logb_rpow zero_lt_two (ne_of_gt one_lt_two)]
  have hjoint_eq :
      jointEntropyBase2 correlatedBoolPMF = 4 - (7 / 8 : ℝ) * Real.logb 2 7 := by
    rw [jointEntropyBase2_eq_sum, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool, correlatedBoolPMF_toReal]
    simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, hlog716, hlog116]
    ring
  have hlog7_le : Real.logb 2 7 ≤ 3 := by
    have h1 : Real.logb 2 7 ≤ Real.logb 2 (2 ^ (3 : ℝ)) :=
      Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num)
    rwa [Real.logb_rpow zero_lt_two (ne_of_gt one_lt_two)] at h1
  have hlog7_ge : (5 / 2 : ℝ) ≤ Real.logb 2 7 := by
    have hpow : (2 : ℝ) ^ (5 / 2 : ℝ) ≤ 7 := by
      have hsq : ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ 2 ≤ (7 : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        norm_num
      nlinarith [Real.rpow_nonneg zero_le_two (5 / 2 : ℝ)]
    have h1 := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos zero_lt_two _) hpow
    rwa [Real.logb_rpow zero_lt_two (ne_of_gt one_lt_two)] at h1
  rw [hjoint_eq]
  constructor <;> linarith

/-- **Intended-domain non-vacuity witness for Section 2 (Theorem 1 + Feature Selection)**:
on the i.i.d. correlated binary source `fun _ ↦ correlatedBoolPMF`, all hypotheses of Theorem 1
hold jointly with `ε₁ = 1 / 16`, `ε₂ = 1 / 2`, `H_X = H_Y = 1`, `11 / 8 ≤ H_XY ≤ 29 / 16`,
and `ε = 1 / 128`; for a single concrete binary code family `C` of rate `R = 7 / 8`, dependent
encoding achieves error `≤ 1 / 32`, every standalone encoder fails with error `≥ 31 / 32`, and
the storage savings ratio satisfies `3 / 16 ≤ 1 - (H_XY - H_Y) / H_X ≤ 5 / 8`. -/
theorem correlatedBoolPMF_nonvacuity :
    ∃ (p : ℕ → PMF (Bool × Bool)) (ε₁ ε₂ H_XY H_X H_Y ε R : ℝ)
      (C : ∀ n : ℕ, Finset (Fin n → Bool)),
      0 < ε₁ ∧ 0 < ε₂ ∧ 0 < H_XY ∧ 0 < H_X ∧ 0 < H_Y ∧
      HasUniformProbBounds p ε₁ ε₂ ∧
      HasEntropyLimits p H_XY H_Y ∧
      HasFirstMarginalEntropyLimit p H_X ∧
      0 < ε ∧ 0 < R ∧ R < 1 ∧
      H_XY - H_Y + 5 * ε < R ∧
      R < H_X - 3 * ε ∧
      (3 / 16 : ℝ) ≤ storageSavingsRatio H_XY H_X H_Y ∧
      storageSavingsRatio H_XY H_X H_Y ≤ 5 / 8 ∧
      (∀ᶠ n in Filter.atTop,
        ∃ f₀ : DependentEncoder Bool Bool n (C n), encodingErrorProb p f₀ ≤ 4 * ε) ∧
      (∀ᶠ n in Filter.atTop,
        ∀ f : StandaloneEncoder Bool n (C n), 1 - 4 * ε ≤ standaloneErrorProb p f) := by
  let q := correlatedBoolPMF
  let p : ℕ → PMF (Bool × Bool) := fun _ ↦ q
  let H_XY := jointEntropyBase2 q
  let H_X := firstMarginalEntropyBase2 q
  let H_Y := secondMarginalEntropyBase2 q
  have hXY_bd := jointEntropyBase2_correlatedBoolPMF_bounds
  have hX1 : H_X = 1 := firstMarginalEntropyBase2_correlatedBoolPMF
  have hY1 : H_Y = 1 := secondMarginalEntropyBase2_correlatedBoolPMF
  have hprob : HasUniformProbBounds p (1 / 16) (1 / 2) := by
    rw [hasUniformProbBounds_def]
    refine ⟨fun _ x y ↦ ?_, fun _ y ↦ ?_⟩
    · dsimp [p, q]
      rw [correlatedBoolPMF_toReal]
      split_ifs <;> norm_num
    · dsimp [p, q]
      rw [secondMarginalPMF_correlatedBoolPMF_toReal]
      norm_num
  have hent : HasEntropyLimits p H_XY H_Y := hasEntropyLimits_const q
  have hXlim : HasFirstMarginalEntropyLimit p H_X := tendsto_cesaro_const H_X
  let R : ℝ := 7 / 8
  let ε : ℝ := 1 / 128
  have hC_ex : ∀ n : ℕ,
      ∃ S : Finset (Fin n → Bool), S.card = ⌈(2 : ℝ) ^ ((n : ℝ) * R)⌉₊ := fun n ↦ by
    have hle : ⌈(2 : ℝ) ^ ((n : ℝ) * R)⌉₊ ≤
        (Finset.univ : Finset (Fin n → Bool)).card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      refine Nat.ceil_le.mpr ?_
      have hpow : (2 : ℝ) ^ ((n : ℝ) * R) ≤ (2 : ℝ) ^ (n : ℝ) := by
        refine (Real.rpow_le_rpow_left_iff one_lt_two).mpr ?_
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        dsimp [R]
        nlinarith
      simpa [Real.rpow_natCast] using hpow
    obtain ⟨S, -, hSc⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n → Bool))) hle
    exact ⟨S, hSc⟩
  choose C hC_card using hC_ex
  have hC_low : ∀ n : ℕ, (2 : ℝ) ^ ((n : ℝ) * R) - 1 < ((C n).card : ℝ) := fun n ↦ by
    rw [hC_card n]
    have hle : (2 : ℝ) ^ ((n : ℝ) * R) ≤ (⌈(2 : ℝ) ^ ((n : ℝ) * R)⌉₊ : ℝ) := Nat.le_ceil _
    linarith
  have hC_up : ∀ n : ℕ, ((C n).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) + 1 := fun n ↦ by
    rw [hC_card n]
    exact (Nat.ceil_lt_add_one (Real.rpow_pos_of_pos zero_lt_two _).le).le
  have hsav :
      (3 / 16 : ℝ) ≤ storageSavingsRatio H_XY H_X H_Y ∧
        storageSavingsRatio H_XY H_X H_Y ≤ 5 / 8 := by
    rw [storageSavingsRatio_def, hX1, hY1]
    constructor <;> linarith [hXY_bd.1, hXY_bd.2]
  refine ⟨p, 1 / 16, 1 / 2, H_XY, H_X, H_Y, ε, R, C,
    by norm_num, by norm_num, by linarith [hXY_bd.1], by linarith [hX1], by linarith [hY1],
    hprob, hent, hXlim, by dsimp [ε]; norm_num, by dsimp [R]; norm_num,
    by dsimp [R]; norm_num, ?_, ?_, hsav.1, hsav.2,
    eventually_exists_dependentEncoder_errorProb_le p (by norm_num) hprob hent
      (by dsimp [ε]; norm_num) (by dsimp [R]; norm_num) ?_ C hC_low,
    eventually_forall_standaloneEncoder_errorProb_ge p (by norm_num) hprob hXlim
      (by dsimp [ε]; norm_num) (by dsimp [R]; norm_num) ?_ C hC_up⟩
  all_goals dsimp [R, ε]; linarith [hXY_bd.1, hXY_bd.2, hX1, hY1]

end Witness

end Papers.arxiv_2309_13653
