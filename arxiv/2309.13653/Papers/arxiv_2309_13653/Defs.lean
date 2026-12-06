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

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Domination.MultiDomination
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.Statistics.Nonparametric.NearestNeighbors

/-!
# Core Definitions for Feature Selection, Dependent Encoding, and Neighbourhood Domination

Shared core definitions and evaluation APIs for Ghurumuruhan Ganesan,
*"Probabilistic Bounds for Data Storage with Feature Selection and Undersampling"*
(`arXiv:2309.13653v1`), covering Section 2 (`msast_prob_bds_str.tex:181`) and Section 3
(`msast_prob_bds_str.tex:347`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- **Section 2 distributions, entropies, encoders, and typical sets**:
  `Papers.«arxiv-2309.13653».firstMarginalPMF`, `Papers.«arxiv-2309.13653».secondMarginalPMF`,
  `Papers.«arxiv-2309.13653».tuplePMF`, `Papers.«arxiv-2309.13653».tupleProb`,
  `Papers.«arxiv-2309.13653».jointTupleProb`, `Papers.«arxiv-2309.13653».firstTupleProb`,
  `Papers.«arxiv-2309.13653».secondTupleProb`, `Papers.«arxiv-2309.13653».jointTuplePMF`,
  `Papers.«arxiv-2309.13653».DependentEncoder`, `Papers.«arxiv-2309.13653».encodingErrorProb`,
  `Papers.«arxiv-2309.13653».jointEntropyBase2`,
  `Papers.«arxiv-2309.13653».firstMarginalEntropyBase2`,
  `Papers.«arxiv-2309.13653».secondMarginalEntropyBase2`,
  `Papers.«arxiv-2309.13653».HasUniformProbBounds`, `Papers.«arxiv-2309.13653».HasEntropyLimits`,
  `Papers.«arxiv-2309.13653».tupleSetProb`, `Papers.«arxiv-2309.13653».secondTupleSetProb`,
  `Papers.«arxiv-2309.13653».jointTupleSetProb`, `Papers.«arxiv-2309.13653».generalTypicalSet`,
  `Papers.«arxiv-2309.13653».typicalSetY`, `Papers.«arxiv-2309.13653».typicalSetXY`,
  `Papers.«arxiv-2309.13653».typicalSlice`, `Papers.«arxiv-2309.13653».heavySliceSetY`,
  `Papers.«arxiv-2309.13653».condTupleProb`, `Papers.«arxiv-2309.13653».condTupleSetProb`,
  `Papers.«arxiv-2309.13653».highCondSliceSetY`, `Papers.«arxiv-2309.13653».storageSavingsRatio`.
- **Section 3 undirected and directed $\theta$-neighbourhood domination and $k$-NN digraphs**:
  `Papers.«arxiv-2309.13653».IsNeighborhoodDominatingSet`,
  `Papers.«arxiv-2309.13653».minNeighborhoodDominatingSize`,
  `Papers.«arxiv-2309.13653».neighborhoodDominationRate`,
  `Papers.«arxiv-2309.13653».outRelDegree`,
  `Papers.«arxiv-2309.13653».IsOutNeighborhoodDominatingSet`,
  `Papers.«arxiv-2309.13653».minOutNeighborhoodDominatingSize`,
  `Papers.«arxiv-2309.13653».knnOutDigraph`, `Papers.«arxiv-2309.13653».knnStrictOutDigraph`,
  `Papers.«arxiv-2309.13653».internalEdgeCount`.
-/

public section

namespace Papers.arxiv_2309_13653

open scoped BigOperators ENNReal

/-! ### Section 2: Coordinate Marginals and $n$-Tuple Product Distributions -/

section Distributions

variable {α X Y : Type*}

/-- First-coordinate marginal probability mass function
$p_{i, X}(a) = \sum_{b \in \mathcal{Y}} p_i(a, b)$ of a joint distribution $q$ on $X \times Y$. -/
noncomputable def firstMarginalPMF (q : PMF (X × Y)) : PMF X := q.map Prod.fst

/-- Definitional unfolding of `firstMarginalPMF`. -/
theorem firstMarginalPMF_def (q : PMF (X × Y)) : firstMarginalPMF q = q.map Prod.fst := by rfl

/-- Second-coordinate marginal probability mass function
$p_{i, Y}(b) = \sum_{a \in \mathcal{X}} p_i(a, b)$ of a joint distribution $q$ on $X \times Y$. -/
noncomputable def secondMarginalPMF (q : PMF (X × Y)) : PMF Y := q.map Prod.snd

/-- Definitional unfolding of `secondMarginalPMF`. -/
theorem secondMarginalPMF_def (q : PMF (X × Y)) : secondMarginalPMF q = q.map Prod.snd := by rfl

@[simp, grind =]
theorem firstMarginalPMF_toReal [Finite X] [Fintype Y] (q : PMF (X × Y)) (a : X) :
    (firstMarginalPMF q a).toReal = ∑ b : Y, (q (a, b)).toReal := by
  classical
  cases nonempty_fintype X
  have hmap : firstMarginalPMF q a = ∑ b : Y, q (a, b) := by
    simp only [firstMarginalPMF, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; refine Finset.sum_eq_zero (fun b _ ↦ ?_); simp [Ne.symm hxa]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hmap, ENNReal.toReal_sum (fun b _ ↦ q.apply_ne_top (a, b))]

@[simp, grind =]
theorem secondMarginalPMF_toReal [Fintype X] [Finite Y] (q : PMF (X × Y)) (b : Y) :
    (secondMarginalPMF q b).toReal = ∑ a : X, (q (a, b)).toReal := by
  classical
  cases nonempty_fintype Y
  have hmap : secondMarginalPMF q b = ∑ a : X, q (a, b) := by
    simp only [secondMarginalPMF, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single b]
    · simp
    · intro y _ hyb; refine Finset.sum_eq_zero (fun a _ ↦ ?_); simp [Ne.symm hyb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  rw [hmap, ENNReal.toReal_sum (fun a _ ↦ q.apply_ne_top (a, b))]

/-- Product `PMF` on $n$-tuples $w \in \alpha^n$ induced by coordinate distributions
$q : \mathbb{N} \to \mathrm{PMF}(\alpha)$ via canonical `PMF.pi`. -/
noncomputable def tuplePMF (q : ℕ → PMF α) (n : ℕ) : PMF (Fin n → α) :=
  PMF.pi (fun i : Fin n ↦ q i.1)

/-- Definitional unfolding of `tuplePMF`. -/
theorem tuplePMF_def (q : ℕ → PMF α) (n : ℕ) :
    tuplePMF q n = PMF.pi (fun i : Fin n ↦ q i.1) := by rfl

@[simp, grind =]
theorem tuplePMF_apply (q : ℕ → PMF α) (n : ℕ) (w : Fin n → α) :
    tuplePMF q n w = ∏ i : Fin n, q i.1 (w i) :=
  PMF.pi_apply (fun i : Fin n ↦ q i.1) w

/-- Real-valued product probability $\prod_{i=0}^{n-1} q_i(w_i)$ of an $n$-tuple $w \in \alpha^n$
under independent coordinate distributions $q : \mathbb{N} \to \mathrm{PMF}(\alpha)$. -/
noncomputable def tupleProb (q : ℕ → PMF α) (n : ℕ) (w : Fin n → α) : ℝ :=
  ∏ i : Fin n, (q i.1 (w i)).toReal

/-- Definitional unfolding of `tupleProb`. -/
theorem tupleProb_def (q : ℕ → PMF α) (n : ℕ) (w : Fin n → α) :
    tupleProb q n w = ∏ i : Fin n, (q i.1 (w i)).toReal := by rfl

@[grind =]
theorem tuplePMF_toReal (q : ℕ → PMF α) (n : ℕ) (w : Fin n → α) :
    (tuplePMF q n w).toReal = tupleProb q n w := by
  rw [tuplePMF_apply, tupleProb_def, ENNReal.toReal_prod]

/-- Joint $n$-tuple probability $p_{UV}(u, v) = \prod_{i=0}^{n-1} p_i(u_i, v_i)$ for independent
non-stationary coordinate distributions $p : \mathbb{N} \to \mathrm{PMF}(X \times Y)$. -/
noncomputable def jointTupleProb (p : ℕ → PMF (X × Y)) (n : ℕ)
    (u : Fin n → X) (v : Fin n → Y) : ℝ :=
  ∏ i : Fin n, (p i.1 (u i, v i)).toReal

/-- Definitional unfolding of `jointTupleProb`. -/
theorem jointTupleProb_def (p : ℕ → PMF (X × Y)) (n : ℕ) (u : Fin n → X) (v : Fin n → Y) :
    jointTupleProb p n u v = ∏ i : Fin n, (p i.1 (u i, v i)).toReal := by rfl

/-- Bridge expressing `jointTupleProb p n u v` in terms of `tupleProb`. -/
theorem jointTupleProb_eq_tupleProb (p : ℕ → PMF (X × Y)) (n : ℕ)
    (u : Fin n → X) (v : Fin n → Y) :
    jointTupleProb p n u v = tupleProb p n (fun i ↦ (u i, v i)) := by rfl

/-- First-coordinate $n$-tuple marginal probability
$p_U(u) = \prod_{i=0}^{n-1} p_{i, X}(u_i)$. -/
noncomputable def firstTupleProb (p : ℕ → PMF (X × Y)) (n : ℕ) (u : Fin n → X) : ℝ :=
  ∏ i : Fin n, (firstMarginalPMF (p i.1) (u i)).toReal

/-- Definitional unfolding of `firstTupleProb`. -/
theorem firstTupleProb_def (p : ℕ → PMF (X × Y)) (n : ℕ) (u : Fin n → X) :
    firstTupleProb p n u = ∏ i : Fin n, (firstMarginalPMF (p i.1) (u i)).toReal := by rfl

/-- Bridge expressing `firstTupleProb` in terms of `tupleProb`. -/
theorem firstTupleProb_eq_tupleProb (p : ℕ → PMF (X × Y)) (n : ℕ) (u : Fin n → X) :
    firstTupleProb p n u = tupleProb (fun i ↦ firstMarginalPMF (p i)) n u := by rfl

/-- Second-coordinate $n$-tuple marginal probability
$p_V(v) = \prod_{i=0}^{n-1} p_{i, Y}(v_i)$. -/
noncomputable def secondTupleProb (p : ℕ → PMF (X × Y)) (n : ℕ) (v : Fin n → Y) : ℝ :=
  ∏ i : Fin n, (secondMarginalPMF (p i.1) (v i)).toReal

/-- Definitional unfolding of `secondTupleProb`. -/
theorem secondTupleProb_def (p : ℕ → PMF (X × Y)) (n : ℕ) (v : Fin n → Y) :
    secondTupleProb p n v = ∏ i : Fin n, (secondMarginalPMF (p i.1) (v i)).toReal := by rfl

/-- Bridge expressing `secondTupleProb` in terms of `tupleProb`. -/
theorem secondTupleProb_eq_tupleProb (p : ℕ → PMF (X × Y)) (n : ℕ) (v : Fin n → Y) :
    secondTupleProb p n v = tupleProb (fun i ↦ secondMarginalPMF (p i)) n v := by rfl

/-- The joint $n$-tuple probability mass function on $X^n \times Y^n$ induced via `PMF.pi` by
independent coordinate distributions $p : \mathbb{N} \to \mathrm{PMF}(X \times Y)$. -/
noncomputable def jointTuplePMF (p : ℕ → PMF (X × Y)) (n : ℕ) :
    PMF ((Fin n → X) × (Fin n → Y)) :=
  (tuplePMF p n).map (fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2))

/-- Definitional unfolding of `jointTuplePMF`. -/
theorem jointTuplePMF_def (p : ℕ → PMF (X × Y)) (n : ℕ) :
    jointTuplePMF p n =
      (tuplePMF p n).map (fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)) := by rfl

/-- Pointwise evaluation of `jointTuplePMF` via canonical `PMF.pi`. -/
theorem jointTuplePMF_apply (p : ℕ → PMF (X × Y)) (n : ℕ) (uv : (Fin n → X) × (Fin n → Y)) :
    jointTuplePMF p n uv = PMF.pi (fun i : Fin n ↦ p i.1) (fun i ↦ (uv.1 i, uv.2 i)) := by
  rw [jointTuplePMF_def, PMF.map_apply, tuplePMF_def]
  rw [tsum_eq_single (fun i ↦ (uv.1 i, uv.2 i))]
  · simp
  · intro w hw
    have hneq : (fun i ↦ (w i).1, fun i ↦ (w i).2) ≠ uv := fun heq ↦ by
      apply hw; funext i; exact Prod.ext (congrFun (congrArg Prod.fst heq) i)
        (congrFun (congrArg Prod.snd heq) i)
    simp [Ne.symm hneq]

@[simp, grind =]
theorem jointTuplePMF_toReal (p : ℕ → PMF (X × Y)) (n : ℕ) (uv : (Fin n → X) × (Fin n → Y)) :
    (jointTuplePMF p n uv).toReal = jointTupleProb p n uv.1 uv.2 := by
  rw [jointTuplePMF_apply, PMF.pi_apply, jointTupleProb_def, ENNReal.toReal_prod]

end Distributions

/-! ### Section 2: $Y$-Dependent Encoders, Base-2 Entropies, and Typical Sets -/

section EncodingAndEntropy

variable {α X Y : Type*}

/-- An $n$-length, $Y$-dependent encoder based on a binary code
$\mathcal{C} \subseteq \{0, 1\}^n$ (Definition 1, `msast_prob_bds_str.tex:185`), consisting of
maps $f_y : \{0, 1\}^n \to X^n$ for $y \in Y^n$ whose restrictions to $\mathcal{C}$ are
injective. -/
structure DependentEncoder (X Y : Type*) (n : ℕ) (C : Finset (Fin n → Bool)) where
  /-- The family of side-information dependent encoding maps $f_y : \{0, 1\}^n \to X^n$. -/
  encode : (Fin n → Y) → (Fin n → Bool) → (Fin n → X)
  /-- For every side-information vector $y \in Y^n$, $f_y$ is injective on $\mathcal{C}$. -/
  injOn : ∀ y : Fin n → Y, Set.InjOn (encode y) (C : Set (Fin n → Bool))

/-- Probability of encoding error $q(f, \mathcal{C}) = \mathbb{P}(U \notin f_V(\mathcal{C}))$
(`msast_prob_bds_str.tex:186`) for an $n$-length $Y$-dependent encoder $f$ based on
$\mathcal{C}$. -/
noncomputable def encodingErrorProb [Fintype X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) {n : ℕ} {C : Finset (Fin n → Bool)}
    (f : DependentEncoder X Y n C) : ℝ :=
  ∑ v : Fin n → Y, ∑ u : Fin n → X,
    Set.indicator {u | u ∉ f.encode v '' (C : Set (Fin n → Bool))}
      (fun u ↦ jointTupleProb p n u v) u

/-- Definitional unfolding of `encodingErrorProb`. -/
theorem encodingErrorProb_def [Fintype X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) {n : ℕ} {C : Finset (Fin n → Bool)}
    (f : DependentEncoder X Y n C) :
    encodingErrorProb p f =
      ∑ v : Fin n → Y, ∑ u : Fin n → X,
        Set.indicator {u | u ∉ f.encode v '' (C : Set (Fin n → Bool))}
          (fun u ↦ jointTupleProb p n u v) u := by rfl

/-- Base-$2$ joint Shannon entropy $H(X_i, Y_i)$ (`msast_prob_bds_str.tex:201`), defined via
canonical `InformationTheory.pmfEntropyBase 2`. -/
noncomputable def jointEntropyBase2 [Fintype X] [Fintype Y] (q : PMF (X × Y)) : ℝ :=
  InformationTheory.pmfEntropyBase 2 q

/-- Definitional unfolding of `jointEntropyBase2`. -/
theorem jointEntropyBase2_def [Fintype X] [Fintype Y] (q : PMF (X × Y)) :
    jointEntropyBase2 q = InformationTheory.pmfEntropyBase 2 q := by rfl

/-- Base-$2$ first-marginal Shannon entropy $H(X_i)$, defined via canonical
`InformationTheory.pmfEntropyBase 2`. -/
noncomputable def firstMarginalEntropyBase2 [Fintype X] (q : PMF (X × Y)) : ℝ :=
  InformationTheory.pmfEntropyBase 2 (firstMarginalPMF q)

/-- Definitional unfolding of `firstMarginalEntropyBase2`. -/
theorem firstMarginalEntropyBase2_def [Fintype X] (q : PMF (X × Y)) :
    firstMarginalEntropyBase2 q = InformationTheory.pmfEntropyBase 2 (firstMarginalPMF q) := by rfl

/-- Base-$2$ second-marginal Shannon entropy $H(Y_i)$ (`msast_prob_bds_str.tex:201`), defined via
canonical `InformationTheory.pmfEntropyBase 2`. -/
noncomputable def secondMarginalEntropyBase2 [Fintype Y] (q : PMF (X × Y)) : ℝ :=
  InformationTheory.pmfEntropyBase 2 (secondMarginalPMF q)

/-- Definitional unfolding of `secondMarginalEntropyBase2`. -/
theorem secondMarginalEntropyBase2_def [Fintype Y] (q : PMF (X × Y)) :
    secondMarginalEntropyBase2 q =
      InformationTheory.pmfEntropyBase 2 (secondMarginalPMF q) := by rfl

/-- Uniform upper and lower bounds $\epsilon_1 \le p_i(x, y) \le \epsilon_2$ and
$\epsilon_1 \le p_{i, Y}(y) \le \epsilon_2$ across all coordinates $i$
(`msast_prob_bds_str.tex:205`). -/
def HasUniformProbBounds (p : ℕ → PMF (X × Y)) (ε₁ ε₂ : ℝ) : Prop :=
  (∀ i (x : X) (y : Y), ε₁ ≤ (p i (x, y)).toReal ∧ (p i (x, y)).toReal ≤ ε₂) ∧
    (∀ i (y : Y),
      ε₁ ≤ (secondMarginalPMF (p i) y).toReal ∧ (secondMarginalPMF (p i) y).toReal ≤ ε₂)

/-- Definitional unfolding of `HasUniformProbBounds`. -/
theorem hasUniformProbBounds_def (p : ℕ → PMF (X × Y)) (ε₁ ε₂ : ℝ) :
    HasUniformProbBounds p ε₁ ε₂ ↔
      (∀ i (x : X) (y : Y), ε₁ ≤ (p i (x, y)).toReal ∧ (p i (x, y)).toReal ≤ ε₂) ∧
        (∀ i (y : Y),
          ε₁ ≤ (secondMarginalPMF (p i) y).toReal ∧
            (secondMarginalPMF (p i) y).toReal ≤ ε₂) := by rfl

/-- Cesàro convergence of the average joint and second-marginal base-$2$ entropies
(`msast_prob_bds_str.tex:209`): $\frac{1}{n} \sum_{i=0}^{n-1} H(X_i, Y_i) \to H_{XY}$ and
$\frac{1}{n} \sum_{i=0}^{n-1} H(Y_i) \to H_Y$. -/
def HasEntropyLimits [Fintype X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) (H_XY H_Y : ℝ) : Prop :=
  Filter.Tendsto
    (fun n : ℕ ↦ (∑ i ∈ Finset.range n, jointEntropyBase2 (p i)) / (n : ℝ))
    Filter.atTop (nhds H_XY) ∧
  Filter.Tendsto
    (fun n : ℕ ↦ (∑ i ∈ Finset.range n, secondMarginalEntropyBase2 (p i)) / (n : ℝ))
    Filter.atTop (nhds H_Y)

/-- Definitional unfolding of `HasEntropyLimits`. -/
theorem hasEntropyLimits_def [Fintype X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) (H_XY H_Y : ℝ) :
    HasEntropyLimits p H_XY H_Y ↔
      Filter.Tendsto
        (fun n : ℕ ↦ (∑ i ∈ Finset.range n, jointEntropyBase2 (p i)) / (n : ℝ))
        Filter.atTop (nhds H_XY) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (∑ i ∈ Finset.range n, secondMarginalEntropyBase2 (p i)) / (n : ℝ))
        Filter.atTop (nhds H_Y) := by rfl

/-- Probability mass of a subset $S \subseteq \alpha^n$ under `tupleProb q n`. -/
noncomputable def tupleSetProb [Fintype α] (q : ℕ → PMF α) (n : ℕ) (S : Set (Fin n → α)) : ℝ :=
  ∑ w : Fin n → α, S.indicator (tupleProb q n) w

/-- Definitional unfolding of `tupleSetProb`. -/
theorem tupleSetProb_def [Fintype α] (q : ℕ → PMF α) (n : ℕ) (S : Set (Fin n → α)) :
    tupleSetProb q n S = ∑ w : Fin n → α, S.indicator (tupleProb q n) w := by rfl

/-- Probability mass of a side-information event $S \subseteq Y^n$ under `secondTupleProb p n`. -/
noncomputable def secondTupleSetProb [Fintype Y] (p : ℕ → PMF (X × Y)) (n : ℕ)
    (S : Set (Fin n → Y)) : ℝ :=
  ∑ v : Fin n → Y, S.indicator (secondTupleProb p n) v

/-- Definitional unfolding of `secondTupleSetProb`. -/
theorem secondTupleSetProb_def [Fintype Y] (p : ℕ → PMF (X × Y)) (n : ℕ)
    (S : Set (Fin n → Y)) :
    secondTupleSetProb p n S = ∑ v : Fin n → Y, S.indicator (secondTupleProb p n) v := by rfl

/-- Bridge expressing `secondTupleSetProb` in terms of `tupleSetProb`. -/
theorem secondTupleSetProb_eq_tupleSetProb [Fintype Y] (p : ℕ → PMF (X × Y)) (n : ℕ)
    (S : Set (Fin n → Y)) :
    secondTupleSetProb p n S = tupleSetProb (fun i ↦ secondMarginalPMF (p i)) n S := by rfl

/-- Probability mass of a joint event $S \subseteq X^n \times Y^n$ under `jointTupleProb p n`. -/
noncomputable def jointTupleSetProb [Fintype X] [Fintype Y] (p : ℕ → PMF (X × Y)) (n : ℕ)
    (S : Set ((Fin n → X) × (Fin n → Y))) : ℝ :=
  ∑ uv : (Fin n → X) × (Fin n → Y), S.indicator (fun uv ↦ jointTupleProb p n uv.1 uv.2) uv

/-- Definitional unfolding of `jointTupleSetProb`. -/
theorem jointTupleSetProb_def [Fintype X] [Fintype Y] (p : ℕ → PMF (X × Y)) (n : ℕ)
    (S : Set ((Fin n → X) × (Fin n → Y))) :
    jointTupleSetProb p n S =
      ∑ uv : (Fin n → X) × (Fin n → Y),
        S.indicator (fun uv ↦ jointTupleProb p n uv.1 uv.2) uv := by rfl

/-- General typical set of $n$-tuples $w \in \alpha^n$ satisfying
$2^{-n(H + \epsilon)} \le \prod_{i=0}^{n-1} q_i(w_i) \le 2^{-n(H - \epsilon)}$. -/
def generalTypicalSet (q : ℕ → PMF α) (H ε : ℝ) (n : ℕ) : Set (Fin n → α) :=
  {w | (2 : ℝ) ^ (-(n : ℝ) * (H + ε)) ≤ tupleProb q n w ∧
    tupleProb q n w ≤ (2 : ℝ) ^ (-(n : ℝ) * (H - ε))}

/-- Definitional unfolding of `generalTypicalSet`. -/
theorem generalTypicalSet_def (q : ℕ → PMF α) (H ε : ℝ) (n : ℕ) :
    generalTypicalSet q H ε n =
      {w | (2 : ℝ) ^ (-(n : ℝ) * (H + ε)) ≤ tupleProb q n w ∧
        tupleProb q n w ≤ (2 : ℝ) ^ (-(n : ℝ) * (H - ε))} := by rfl

/-- Typical set $E_Y = \{y \in Y^n : 2^{-n(H_Y + \epsilon)} \le p_V(y) \le 2^{-n(H_Y - \epsilon)}\}$
(`msast_prob_bds_str.tex:234`). -/
def typicalSetY (p : ℕ → PMF (X × Y)) (H_Y ε : ℝ) (n : ℕ) : Set (Fin n → Y) :=
  {y | (2 : ℝ) ^ (-(n : ℝ) * (H_Y + ε)) ≤ secondTupleProb p n y ∧
    secondTupleProb p n y ≤ (2 : ℝ) ^ (-(n : ℝ) * (H_Y - ε))}

/-- Definitional unfolding of `typicalSetY`. -/
theorem typicalSetY_def (p : ℕ → PMF (X × Y)) (H_Y ε : ℝ) (n : ℕ) :
    typicalSetY p H_Y ε n =
      {y | (2 : ℝ) ^ (-(n : ℝ) * (H_Y + ε)) ≤ secondTupleProb p n y ∧
        secondTupleProb p n y ≤ (2 : ℝ) ^ (-(n : ℝ) * (H_Y - ε))} := by rfl

/-- Bridge expressing `typicalSetY` in terms of `generalTypicalSet`. -/
theorem typicalSetY_eq_generalTypicalSet (p : ℕ → PMF (X × Y)) (H_Y ε : ℝ) (n : ℕ) :
    typicalSetY p H_Y ε n = generalTypicalSet (fun i ↦ secondMarginalPMF (p i)) H_Y ε n := by rfl

/-- Joint typical set $E_{XY}$ (`msast_prob_bds_str.tex:253`) of pairs $(x, y) \in X^n \times Y^n$
with $2^{-n(H_{XY} + \epsilon)} \le p_{UV}(x, y) \le 2^{-n(H_{XY} - \epsilon)}$. -/
def typicalSetXY (p : ℕ → PMF (X × Y)) (H_XY ε : ℝ) (n : ℕ) :
    Set ((Fin n → X) × (Fin n → Y)) :=
  {xy | (2 : ℝ) ^ (-(n : ℝ) * (H_XY + ε)) ≤ jointTupleProb p n xy.1 xy.2 ∧
    jointTupleProb p n xy.1 xy.2 ≤ (2 : ℝ) ^ (-(n : ℝ) * (H_XY - ε))}

/-- Definitional unfolding of `typicalSetXY`. -/
theorem typicalSetXY_def (p : ℕ → PMF (X × Y)) (H_XY ε : ℝ) (n : ℕ) :
    typicalSetXY p H_XY ε n =
      {xy | (2 : ℝ) ^ (-(n : ℝ) * (H_XY + ε)) ≤ jointTupleProb p n xy.1 xy.2 ∧
        jointTupleProb p n xy.1 xy.2 ≤ (2 : ℝ) ^ (-(n : ℝ) * (H_XY - ε))} := by rfl

/-- Slice $A_y = \{x \in X^n : (x, y) \in E_{XY}\}$ (`msast_prob_bds_str.tex:277`). -/
def typicalSlice (p : ℕ → PMF (X × Y)) (H_XY ε : ℝ) (n : ℕ) (y : Fin n → Y) : Set (Fin n → X) :=
  {x | (x, y) ∈ typicalSetXY p H_XY ε n}

/-- Definitional unfolding of `typicalSlice`. -/
theorem typicalSlice_def (p : ℕ → PMF (X × Y)) (H_XY ε : ℝ) (n : ℕ) (y : Fin n → Y) :
    typicalSlice p H_XY ε n y = {x | (x, y) ∈ typicalSetXY p H_XY ε n} := by rfl

@[simp, grind =]
theorem mem_typicalSlice_iff (p : ℕ → PMF (X × Y)) (H_XY ε : ℝ) (n : ℕ)
    (x : Fin n → X) (y : Fin n → Y) :
    x ∈ typicalSlice p H_XY ε n y ↔ (x, y) ∈ typicalSetXY p H_XY ε n := by rfl

/-- Heavy-slice subset $B_Y = \{y \in E_Y : \# A_y \ge 2^{n(H_{XY} - H_Y + 5\epsilon)}\}$. -/
def heavySliceSetY (p : ℕ → PMF (X × Y)) (H_XY H_Y ε : ℝ) (n : ℕ) : Set (Fin n → Y) :=
  {y ∈ typicalSetY p H_Y ε n |
    (2 : ℝ) ^ ((n : ℝ) * (H_XY - H_Y + 5 * ε)) ≤ (Nat.card (typicalSlice p H_XY ε n y) : ℝ)}

/-- Definitional unfolding of `heavySliceSetY`. -/
theorem heavySliceSetY_def (p : ℕ → PMF (X × Y)) (H_XY H_Y ε : ℝ) (n : ℕ) :
    heavySliceSetY p H_XY H_Y ε n =
      {y ∈ typicalSetY p H_Y ε n |
        (2 : ℝ) ^ ((n : ℝ) * (H_XY - H_Y + 5 * ε)) ≤
          (Nat.card (typicalSlice p H_XY ε n y) : ℝ)} := by rfl

/-- Conditional $n$-tuple probability $p_{U \mid V}(x \mid y) = p_{UV}(x, y) / p_V(y)$. -/
noncomputable def condTupleProb (p : ℕ → PMF (X × Y)) (n : ℕ)
    (x : Fin n → X) (y : Fin n → Y) : ℝ :=
  jointTupleProb p n x y / secondTupleProb p n y

/-- Definitional unfolding of `condTupleProb`. -/
theorem condTupleProb_def (p : ℕ → PMF (X × Y)) (n : ℕ)
    (x : Fin n → X) (y : Fin n → Y) :
    condTupleProb p n x y = jointTupleProb p n x y / secondTupleProb p n y := by rfl

/-- Conditional probability $\mathbb{P}_y(S) = \sum_{x \in S} p_{U \mid V}(x \mid y)$
(`msast_prob_bds_str.tex:298`). -/
noncomputable def condTupleSetProb [Fintype X] (p : ℕ → PMF (X × Y)) (n : ℕ)
    (y : Fin n → Y) (S : Set (Fin n → X)) : ℝ :=
  ∑ x : Fin n → X, S.indicator (fun x ↦ condTupleProb p n x y) x

/-- Definitional unfolding of `condTupleSetProb`. -/
theorem condTupleSetProb_def [Fintype X] (p : ℕ → PMF (X × Y)) (n : ℕ)
    (y : Fin n → Y) (S : Set (Fin n → X)) :
    condTupleSetProb p n y S =
      ∑ x : Fin n → X, S.indicator (fun x ↦ condTupleProb p n x y) x := by rfl

/-- Subset $C_Y = \{y \in E_Y : \mathbb{P}_y(A_y) \ge \epsilon\}$ of typical side-information
vectors whose typical slice $A_y$ has conditional probability at least $\epsilon$. -/
def highCondSliceSetY [Fintype X] (p : ℕ → PMF (X × Y)) (H_XY H_Y ε : ℝ) (n : ℕ) :
    Set (Fin n → Y) :=
  {y ∈ typicalSetY p H_Y ε n | ε ≤ condTupleSetProb p n y (typicalSlice p H_XY ε n y)}

/-- Definitional unfolding of `highCondSliceSetY`. -/
theorem highCondSliceSetY_def [Fintype X] (p : ℕ → PMF (X × Y)) (H_XY H_Y ε : ℝ) (n : ℕ) :
    highCondSliceSetY p H_XY H_Y ε n =
      {y ∈ typicalSetY p H_Y ε n |
        ε ≤ condTupleSetProb p n y (typicalSlice p H_XY ε n y)} := by rfl

/-- Asymptotic relative storage savings ratio $1 - (H_{XY} - H_Y) / H_X$ achieved by
feature-selection dependent encoding. -/
noncomputable def storageSavingsRatio (H_XY H_X H_Y : ℝ) : ℝ := 1 - (H_XY - H_Y) / H_X

/-- Definitional unfolding of `storageSavingsRatio`. -/
theorem storageSavingsRatio_def (H_XY H_X H_Y : ℝ) :
    storageSavingsRatio H_XY H_X H_Y = 1 - (H_XY - H_Y) / H_X := by rfl

end EncodingAndEntropy

/-! ### Section 3: Undirected and Directed $\theta$-Neighbourhood Domination and $k$-NN Digraphs -/

section Domination

variable {V : Type*}

/-- A finite vertex subset `T : Finset V` is a **$\theta$-neighbourhood dominating set** of a
simple graph `H : SimpleGraph V` if every vertex `v : V` has at least `θ * d_H(v)` neighbors in
`T`, formulated via `SimpleGraph.relDegree`. -/
def IsNeighborhoodDominatingSet [Fintype V] (H : SimpleGraph V) (θ : ℝ) (T : Finset V) : Prop :=
  ∀ v : V, θ * (H.relDegree v Finset.univ : ℝ) ≤ (H.relDegree v T : ℝ)

/-- Definitional unfolding of `IsNeighborhoodDominatingSet`. -/
lemma isNeighborhoodDominatingSet_def [Fintype V] (H : SimpleGraph V) (θ : ℝ) (T : Finset V) :
    IsNeighborhoodDominatingSet H θ T =
      (∀ v : V, θ * (H.relDegree v Finset.univ : ℝ) ≤ (H.relDegree v T : ℝ)) := by rfl

/-- Characterization of `IsNeighborhoodDominatingSet` via relative degrees. -/
@[simp, grind =]
theorem isNeighborhoodDominatingSet_iff [Fintype V] {H : SimpleGraph V} {θ : ℝ} {T : Finset V} :
    IsNeighborhoodDominatingSet H θ T ↔
      ∀ v : V, θ * (H.relDegree v Finset.univ : ℝ) ≤ (H.relDegree v T : ℝ) := by rfl

/-- The **minimum size $M_n(\theta)$** of a $\theta$-neighbourhood dominating set of a finite
simple graph `H`. -/
noncomputable def minNeighborhoodDominatingSize [Fintype V] (H : SimpleGraph V) (θ : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ T : Finset V, IsNeighborhoodDominatingSet H θ T ∧ T.card = k}

/-- Definitional unfolding of `minNeighborhoodDominatingSize`. -/
lemma minNeighborhoodDominatingSize_def [Fintype V] (H : SimpleGraph V) (θ : ℝ) :
    minNeighborhoodDominatingSize H θ =
      sInf {k : ℕ | ∃ T : Finset V, IsNeighborhoodDominatingSet H θ T ∧ T.card = k} := by rfl

/-- Exponential rate parameter $z(\theta, \eta) = \eta^2(\theta + \eta) / 4$ in Theorem 2(a). -/
noncomputable def neighborhoodDominationRate (θ η : ℝ) : ℝ :=
  η ^ 2 * (θ + η) / 4

/-- Definitional unfolding of `neighborhoodDominationRate`. -/
lemma neighborhoodDominationRate_def (θ η : ℝ) :
    neighborhoodDominationRate θ η = η ^ 2 * (θ + η) / 4 := by rfl

/-- Out-relative degree `(S.filter fun w ↦ D.Adj v w).card` of a vertex `v` into `S : Finset V`
in a digraph `D : Digraph V`. -/
noncomputable def outRelDegree (D : Digraph V) (v : V) (S : Finset V) : ℕ := by
  classical exact (S.filter fun w ↦ D.Adj v w).card

/-- Definitional unfolding of `outRelDegree` using `Set.ncard`. -/
lemma outRelDegree_def (D : Digraph V) (v : V) (S : Finset V) :
    outRelDegree D v S = (D.outNeighborSet v ∩ (S : Set V)).ncard := by
  classical
  rw [outRelDegree, ← Set.ncard_coe_finset]
  congr 1; ext w; simp [and_comm]

/-- A finite vertex subset `T : Finset V` is a **$\theta$-out-neighbourhood dominating set** of
a digraph `D : Digraph V` if every vertex `v : V` has at least `θ * D.outDegree v` out-neighbors
in `T`. -/
def IsOutNeighborhoodDominatingSet [Fintype V] (D : Digraph V) (θ : ℝ) (T : Finset V) : Prop :=
  ∀ v : V, θ * (D.outDegree v : ℝ) ≤ (outRelDegree D v T : ℝ)

/-- Definitional unfolding of `IsOutNeighborhoodDominatingSet`. -/
lemma isOutNeighborhoodDominatingSet_def [Fintype V] (D : Digraph V) (θ : ℝ) (T : Finset V) :
    IsOutNeighborhoodDominatingSet D θ T =
      (∀ v : V, θ * (D.outDegree v : ℝ) ≤ (outRelDegree D v T : ℝ)) := by rfl

/-- Characterization of `IsOutNeighborhoodDominatingSet` via out-relative degrees. -/
@[simp, grind =]
theorem isOutNeighborhoodDominatingSet_iff [Fintype V] {D : Digraph V} {θ : ℝ}
    {T : Finset V} :
    IsOutNeighborhoodDominatingSet D θ T ↔
      ∀ v : V, θ * (D.outDegree v : ℝ) ≤ (outRelDegree D v T : ℝ) := by rfl

/-- Minimum size of a $\theta$-out-neighbourhood dominating set of a finite digraph `D`. -/
noncomputable def minOutNeighborhoodDominatingSize [Fintype V] (D : Digraph V) (θ : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ T : Finset V, IsOutNeighborhoodDominatingSet D θ T ∧ T.card = k}

/-- Definitional unfolding of `minOutNeighborhoodDominatingSize`. -/
lemma minOutNeighborhoodDominatingSize_def [Fintype V] (D : Digraph V) (θ : ℝ) :
    minOutNeighborhoodDominatingSize D θ =
      sInf {k : ℕ | ∃ T : Finset V, IsOutNeighborhoodDominatingSet D θ T ∧ T.card = k} := by rfl

/-- Directed $k$-nearest-neighbor digraph on a finite vertex set `V` embedded in a pseudometric
space `α` via `X : V → α`, drawing an arc `(u, v)` iff `v ∈ ProbabilityTheory.knnSet k X (X u)`.
-/
noncomputable def knnOutDigraph {α : Type*} [PseudoMetricSpace α] [Fintype V]
    (X : V → α) (k : ℕ) : Digraph V where
  Adj u v := v ∈ ProbabilityTheory.knnSet k X (X u)

/-- Definitional unfolding of `knnOutDigraph`. -/
lemma knnOutDigraph_def {α : Type*} [PseudoMetricSpace α] [Fintype V]
    (X : V → α) (k : ℕ) :
    knnOutDigraph X k = ⟨fun u v ↦ v ∈ ProbabilityTheory.knnSet k X (X u)⟩ := by rfl

@[simp, grind =]
theorem knnOutDigraph_adj {α : Type*} [PseudoMetricSpace α] [Fintype V]
    (X : V → α) (k : ℕ) (u v : V) :
    (knnOutDigraph X k).Adj u v ↔ v ∈ ProbabilityTheory.knnSet k X (X u) := by rfl

/-- Loopless directed $k$-nearest-neighbor digraph on `V` via `X : V → α`, drawing an arc
`(u, v)` iff `v ≠ u` and `v ∈ ProbabilityTheory.knnSet (k + 1) X (X u)`. -/
noncomputable def knnStrictOutDigraph {α : Type*} [PseudoMetricSpace α] [Fintype V]
    (X : V → α) (k : ℕ) : Digraph V where
  Adj u v := v ≠ u ∧ v ∈ ProbabilityTheory.knnSet (k + 1) X (X u)

/-- Definitional unfolding of `knnStrictOutDigraph`. -/
lemma knnStrictOutDigraph_def {α : Type*} [PseudoMetricSpace α] [Fintype V]
    (X : V → α) (k : ℕ) :
    knnStrictOutDigraph X k =
      ⟨fun u v ↦ v ≠ u ∧ v ∈ ProbabilityTheory.knnSet (k + 1) X (X u)⟩ := by rfl

@[simp, grind =]
theorem knnStrictOutDigraph_adj {α : Type*} [PseudoMetricSpace α] [Fintype V]
    (X : V → α) (k : ℕ) (u v : V) :
    (knnStrictOutDigraph X k).Adj u v ↔
      v ≠ u ∧ v ∈ ProbabilityTheory.knnSet (k + 1) X (X u) := by rfl

/-- Number of edges of `G : SimpleGraph V` with both endpoints in `S : Finset V`. -/
noncomputable def internalEdgeCount (G : SimpleGraph V) (S : Finset V) : ℕ :=
  (G.induce (S : Set V)).edgeSet.ncard

/-- Definitional unfolding of `internalEdgeCount`. -/
lemma internalEdgeCount_def (G : SimpleGraph V) (S : Finset V) :
    internalEdgeCount G S = (G.induce (S : Set V)).edgeSet.ncard := by rfl

end Domination

end Papers.arxiv_2309_13653
