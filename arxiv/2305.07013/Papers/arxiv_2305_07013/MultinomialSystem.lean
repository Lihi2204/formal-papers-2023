module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaitanya Goswami, Amanda Merkley, Pulkit
   Grover, "Computing Unique Information for Poisson and Multinomial Systems", arXiv:2305.07013
   (v1), https://arxiv.org/abs/2305.07013v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07013.MarkovChainCoupling
public import Papers.arxiv_2305_07013.PartialInformation
public import Papers.arxiv_2305_07013.MultinomialThinning

import PaperLib.InformationTheory.KullbackLeibler.MixtureCovering

/-!
# Unique Information and Blackwell Sufficiency in Multinomial Systems

This module formalizes Blackwell garbling via minimum simplex weights, Theorem 2 establishing
vanishing BROJA unique information in multinomial systems, the unconditional
zero-unique-information disjunction, closed-form bivariate PID recovery, a compiling counterexample
refuting proof equations (23)–(24) of Theorem 2, and an
intended-domain joint non-vacuity verification from Section IV of Chaitanya Goswami, Amanda Merkley,
and Pulkit Grover, *Computing Unique Information for Poisson and Multinomial Systems*
(`arXiv:2305.07013v1`). Multinomial channels and Lemma 4 are formalized in
`Papers.arxiv_2305_07013.MultinomialChannel` and
`Papers.arxiv_2305_07013.MultinomialThinning`.

## Main declarations

* `Papers.arxiv_2305_07013.minSimplexWeight`, `Papers.arxiv_2305_07013.argminSimplexIdx`,
  `Papers.arxiv_2305_07013.nonMinClassFinset`, `Papers.arxiv_2305_07013.rescaledTargetSimplex`,
  `Papers.arxiv_2305_07013.thinnedSimplex_rescaledTargetSimplex`:
  minimum simplex coordinate $\min_i p_i$, the excluded-minimum index set $I_Y^-$, the rescaled
  target probability vector $\mathbf{p}_Z^*$, and exact recovery of $\mathbf{p}_Z$ under thinning.
* `Papers.arxiv_2305_07013.multinomialGarblingKernel`,
  `Papers.arxiv_2305_07013.isBlackwellSufficient_multinomialChannelKernel`,
  `Papers.arxiv_2305_07013.uniqueInfoMZY_multinomial_eq_zero`,
  `Papers.arxiv_2305_07013.uniqueInfoMYZ_multinomial_eq_zero`,
  `Papers.arxiv_2305_07013.uniqueInfoMZY_eq_zero_or_uniqueInfoMYZ_eq_zero_multinomial`:
  Blackwell sufficiency of multinomial channels ordered by minimum class weight, existence of a
  Markov chain in $\Delta_P$ with vanishing BROJA unique information, and the unconditional
  zero-unique-information disjunction for every multinomial system.
* `Papers.arxiv_2305_07013.brojaPID_multinomial_of_minSimplexWeight_le`,
  `Papers.arxiv_2305_07013.redundantInfo_multinomial_eq_min`,
  `Papers.arxiv_2305_07013.not_sum_nonMinClassFinset_ge_weights_one`,
  `Papers.arxiv_2305_07013.multinomialBroadcastMeasure_three_two_nonvacuity`:
  closed-form BROJA PID atoms, counterexample to proof equations (23)–(24) at $s_Z = 1$, and an
  explicit joint non-vacuity verification on $s_Y = 3, s_Z = 2$.

## Source correspondence

* Section IV (`\label{sec:multinomial}`, lines 620, 636–681):
  - Theorem 2 ->
    `minSimplexWeight`, `nonMinClassFinset`, `sum_erase_lastClassIdx_le_sum_nonMinClassFinset`,
    `rescaledTargetSimplex`, `thinnedSimplex_rescaledTargetSimplex`, `multinomialGarblingKernel`,
    `isBlackwellSufficient_multinomialChannelKernel`, `uniqueInfoMZY_multinomial_eq_zero`,
    `uniqueInfoMYZ_multinomial_eq_zero`, `not_sum_nonMinClassFinset_ge_weights_one`.
  - Unconditional zero-UI claim (line 620) and closed-form PID recovery ->
    `uniqueInfoMZY_eq_zero_or_uniqueInfoMYZ_eq_zero_multinomial`,
    `uniqueInfo_eq_zero_both_of_minSimplexWeight_eq`,
    `brojaPID_multinomial_of_minSimplexWeight_le`, `redundantInfo_multinomial_eq_min`.

## Formalization Notes

* In Section IV, Theorem 2 (`\label{theorem:multinom_pid}`, eqs. (21), (23)–(24), lines 645–657),
  eq. (21) divides by $\sum_{j \in I_Y^-} p_{Y,j}$ without guarding $s_Y = 1$ (where $I_Y^- =
  \emptyset$), and eqs. (23)–(24) claim $\sum_{i \in I_Z^-} p_{Z,i} \ge p_{Z,i}$ and $1 \ge
  p_{Z,i} / \sum_{j \in I_Y^-} p_{Y,j}$ for all $i \in I_Z$, both of which fail when $s_Z = 1$ even
  with $s_Y = 2$ and $\sum_{j \in I_Y^-} p_{Y,j} > 0$ (`not_sum_nonMinClassFinset_ge_weights_one`).
  What actually holds for all $s_Y, s_Z \ge 1$ and suffices for $\mathbf{p}_Z^*$ to be a valid
  simplex vector is `sum_erase_lastClassIdx_le_sum_nonMinClassFinset`.
-/

public section

open Convexity MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_07013

/-! ### Minimum simplex weights, rescaled target $\mathbf{p}_Z^*$, and Blackwell sufficiency -/

section MultinomialGarblingAndPID

/-- The minimum coordinate probability $\min_{i \in [s]} p_i$ of a simplex vector
$\mathbf{p} \in \Delta_{s - 1}$ (`1 ≤ s`). -/
def minSimplexWeight {s : ℕ} (hs : 1 ≤ s) (p : StdSimplex ℝ≥0 (Fin s)) : ℝ≥0 :=
  Finset.univ.inf' ⟨⟨0, hs⟩, Finset.mem_univ _⟩ p.weights

/-- Definitional unfolding of `minSimplexWeight`. -/
theorem minSimplexWeight_def {s : ℕ} (hs : 1 ≤ s) (p : StdSimplex ℝ≥0 (Fin s)) :
    minSimplexWeight hs p = Finset.univ.inf' ⟨⟨0, hs⟩, Finset.mem_univ _⟩ p.weights := by rfl

theorem minSimplexWeight_le {s : ℕ} (hs : 1 ≤ s) (p : StdSimplex ℝ≥0 (Fin s)) (i : Fin s) :
    minSimplexWeight hs p ≤ p.weights i := Finset.inf'_le _ (Finset.mem_univ i)

@[simp]
theorem le_minSimplexWeight_iff {s : ℕ} (hs : 1 ≤ s) (p : StdSimplex ℝ≥0 (Fin s)) (c : ℝ≥0) :
    c ≤ minSimplexWeight hs p ↔ ∀ i : Fin s, c ≤ p.weights i :=
  ⟨fun h i ↦ h.trans (minSimplexWeight_le hs p i), fun h ↦ Finset.le_inf' _ _ fun i _ ↦ h i⟩

theorem exists_weights_eq_minSimplexWeight {s : ℕ} (hs : 1 ≤ s)
    (p : StdSimplex ℝ≥0 (Fin s)) : ∃ i₀ : Fin s, p.weights i₀ = minSimplexWeight hs p := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hs⟩, Finset.mem_univ _⟩ p.weights
  exact ⟨i₀, hi₀.symm⟩

/-- A chosen minimizing class index $\arg\min_{i \in [s]} p_i$ attaining `minSimplexWeight hs p`. -/
noncomputable def argminSimplexIdx {s : ℕ} (hs : 1 ≤ s) (p : StdSimplex ℝ≥0 (Fin s)) : Fin s :=
  (exists_weights_eq_minSimplexWeight hs p).choose

@[simp]
theorem weights_argminSimplexIdx {s : ℕ} (hs : 1 ≤ s) (p : StdSimplex ℝ≥0 (Fin s)) :
    p.weights (argminSimplexIdx hs p) = minSimplexWeight hs p :=
  (exists_weights_eq_minSimplexWeight hs p).choose_spec

/-- The set $I_Y^- = [s] \setminus \{\arg\min_{i} p_i\}$ of all class indices excluding a
minimum-probability index (`\label{theorem:multinom_pid}`, line 644). -/
noncomputable def nonMinClassFinset {s : ℕ} (hs : 1 ≤ s)
    (p : StdSimplex ℝ≥0 (Fin s)) : Finset (Fin s) :=
  Finset.univ.erase (argminSimplexIdx hs p)

/-- Definitional unfolding of `nonMinClassFinset`. -/
theorem nonMinClassFinset_def {s : ℕ} (hs : 1 ≤ s) (p : StdSimplex ℝ≥0 (Fin s)) :
    nonMinClassFinset hs p = Finset.univ.erase (argminSimplexIdx hs p) := by rfl

@[simp]
theorem sum_nonMinClassFinset {s : ℕ} (hs : 1 ≤ s) (p : StdSimplex ℝ≥0 (Fin s)) :
    ∑ j ∈ nonMinClassFinset hs p, p.weights j = 1 - minSimplexWeight hs p := by
  refine eq_tsub_of_add_eq ?_
  rw [add_comm, ← weights_argminSimplexIdx hs p, nonMinClassFinset_def,
    Finset.add_sum_erase _ _ (Finset.mem_univ _), p.total_of_fintype]

/-- **Complementary mass domination** (`\label{theorem:multinom_pid}`, lines 652–656): whenever
$\min_i p_{Y, i} \le \min_i p_{Z, i}$, the sum of the first $s_Z - 1$ class probabilities of
$\mathbf{p}_Z$ is bounded above by $\sum_{j \in I_Y^-} p_{Y, j}$. -/
theorem sum_erase_lastClassIdx_le_sum_nonMinClassFinset {sY sZ : ℕ}
    (hsY : 1 ≤ sY) (hsZ : 1 ≤ sZ)
    (pY : StdSimplex ℝ≥0 (Fin sY)) (pZ : StdSimplex ℝ≥0 (Fin sZ))
    (hmin : minSimplexWeight hsY pY ≤ minSimplexWeight hsZ pZ) :
    ∑ i ∈ Finset.univ.erase (lastClassIdx hsZ), pZ.weights i ≤
      ∑ j ∈ nonMinClassFinset hsY pY, pY.weights j := by
  have hZ_sum :
      ∑ i ∈ Finset.univ.erase (lastClassIdx hsZ), pZ.weights i =
        1 - pZ.weights (lastClassIdx hsZ) := by
    refine eq_tsub_of_add_eq ?_
    rw [add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ _), pZ.total_of_fintype]
  rw [hZ_sum, sum_nonMinClassFinset]
  exact tsub_le_tsub_left (hmin.trans (minSimplexWeight_le hsZ pZ (lastClassIdx hsZ))) 1

private lemma rescaledTargetWeights_sum_eq_one {sY sZ : ℕ} (hsY : 1 ≤ sY) (hsZ : 1 ≤ sZ)
    (pY : StdSimplex ℝ≥0 (Fin sY)) (pZ : StdSimplex ℝ≥0 (Fin sZ))
    (hmin : minSimplexWeight hsY pY ≤ minSimplexWeight hsZ pZ) :
    let SY := ∑ j ∈ nonMinClassFinset hsY pY, pY.weights j
    let SZ := ∑ l ∈ Finset.univ.erase (lastClassIdx hsZ), pZ.weights l
    (∑ i : Fin sZ,
        if SY = 0 then if i = lastClassIdx hsZ then (1 : ℝ≥0) else 0
        else if i = lastClassIdx hsZ then 1 - SZ / SY
        else pZ.weights i / SY) = 1 := by
  intro SY SZ
  have hSZ_le : SZ ≤ SY := sum_erase_lastClassIdx_le_sum_nonMinClassFinset hsY hsZ pY pZ hmin
  by_cases hS : SY = 0
  · simp [hS]
  · simp only [hS, ↓reduceIte]
    have hdiv_le : SZ / SY ≤ 1 := div_le_one_of_le₀ hSZ_le zero_le
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (lastClassIdx hsZ))]
    simp only [↓reduceIte]
    have hcongr :
        (∑ i ∈ Finset.univ.erase (lastClassIdx hsZ),
            if i = lastClassIdx hsZ then 1 - SZ / SY else pZ.weights i / SY) =
          ∑ i ∈ Finset.univ.erase (lastClassIdx hsZ), pZ.weights i / SY :=
      Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
    rw [hcongr, ← Finset.sum_div, tsub_add_cancel_of_le hdiv_le]

/-- The **rescaled target probability simplex vector** $\mathbf{p}_Z^* \in \Delta_{s_Z - 1}$
(`\label{theorem:multinom_pid}`, eq. (21), lines 645–649) with coordinates
$p_{Z, i} / \sum_{j \in I_Y^-} p_{Y, j}$ for $i \ne s_Z$ (or concentrated on $s_Z$ in the boundary
case $\sum_{j \in I_Y^-} p_{Y, j} = 0$). -/
noncomputable def rescaledTargetSimplex {sY sZ : ℕ} (hsY : 1 ≤ sY) (hsZ : 1 ≤ sZ)
    (pY : StdSimplex ℝ≥0 (Fin sY)) (pZ : StdSimplex ℝ≥0 (Fin sZ))
    (hmin : minSimplexWeight hsY pY ≤ minSimplexWeight hsZ pZ) : StdSimplex ℝ≥0 (Fin sZ) :=
  let SY := ∑ j ∈ nonMinClassFinset hsY pY, pY.weights j
  let SZ := ∑ l ∈ Finset.univ.erase (lastClassIdx hsZ), pZ.weights l
  mkStdSimplex
    (fun i ↦
      if SY = 0 then if i = lastClassIdx hsZ then 1 else 0
      else if i = lastClassIdx hsZ then 1 - SZ / SY
      else pZ.weights i / SY)
    (rescaledTargetWeights_sum_eq_one hsY hsZ pY pZ hmin)

@[simp]
theorem rescaledTargetSimplex_weights_apply {sY sZ : ℕ} (hsY : 1 ≤ sY) (hsZ : 1 ≤ sZ)
    (pY : StdSimplex ℝ≥0 (Fin sY)) (pZ : StdSimplex ℝ≥0 (Fin sZ))
    (hmin : minSimplexWeight hsY pY ≤ minSimplexWeight hsZ pZ) (i : Fin sZ) :
    (rescaledTargetSimplex hsY hsZ pY pZ hmin).weights i =
      if ∑ j ∈ nonMinClassFinset hsY pY, pY.weights j = 0 then
        if i = lastClassIdx hsZ then 1 else 0
      else if i = lastClassIdx hsZ then
        1 - (∑ l ∈ Finset.univ.erase (lastClassIdx hsZ), pZ.weights l) /
          (∑ j ∈ nonMinClassFinset hsY pY, pY.weights j)
      else pZ.weights i / (∑ j ∈ nonMinClassFinset hsY pY, pY.weights j) := by
  simp [rescaledTargetSimplex]

theorem rescaledTargetSimplex_weights_of_ne {sY sZ : ℕ} (hsY : 1 ≤ sY) (hsZ : 1 ≤ sZ)
    (pY : StdSimplex ℝ≥0 (Fin sY)) (pZ : StdSimplex ℝ≥0 (Fin sZ))
    (hmin : minSimplexWeight hsY pY ≤ minSimplexWeight hsZ pZ)
    (hSY : ∑ j ∈ nonMinClassFinset hsY pY, pY.weights j ≠ 0)
    {i : Fin sZ} (hi : i ≠ lastClassIdx hsZ) :
    (rescaledTargetSimplex hsY hsZ pY pZ hmin).weights i =
      pZ.weights i / ∑ j ∈ nonMinClassFinset hsY pY, pY.weights j := by
  rw [rescaledTargetSimplex_weights_apply]
  simp only [hSY, hi, ↓reduceIte]

theorem rescaledTargetSimplex_weights_last {sY sZ : ℕ} (hsY : 1 ≤ sY) (hsZ : 1 ≤ sZ)
    (pY : StdSimplex ℝ≥0 (Fin sY)) (pZ : StdSimplex ℝ≥0 (Fin sZ))
    (hmin : minSimplexWeight hsY pY ≤ minSimplexWeight hsZ pZ)
    (hSY : ∑ j ∈ nonMinClassFinset hsY pY, pY.weights j ≠ 0) :
    (rescaledTargetSimplex hsY hsZ pY pZ hmin).weights (lastClassIdx hsZ) =
      1 - (∑ l ∈ Finset.univ.erase (lastClassIdx hsZ), pZ.weights l) /
        (∑ j ∈ nonMinClassFinset hsY pY, pY.weights j) := by
  rw [rescaledTargetSimplex_weights_apply]
  simp only [hSY, ↓reduceIte]

/-- Thinning $\mathbf{p}_Y$ over $I_Y^-$ with target vector $\mathbf{p}_Z^*$ recovers
$\mathbf{p}_Z$ identically (`\label{theorem:multinom_pid}`, lines 675–678). -/
@[simp]
theorem thinnedSimplex_rescaledTargetSimplex {sY sZ : ℕ} (hsY : 1 ≤ sY) (hsZ : 1 ≤ sZ)
    (pY : StdSimplex ℝ≥0 (Fin sY)) (pZ : StdSimplex ℝ≥0 (Fin sZ))
    (hmin : minSimplexWeight hsY pY ≤ minSimplexWeight hsZ pZ) :
    thinnedSimplex hsZ pY (nonMinClassFinset hsY pY)
        (rescaledTargetSimplex hsY hsZ pY pZ hmin) = pZ := by
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun i ↦ ?_)
  set SY := ∑ j ∈ nonMinClassFinset hsY pY, pY.weights j with hSY_def
  set SZ := ∑ l ∈ Finset.univ.erase (lastClassIdx hsZ), pZ.weights l
  have hSZ_le : SZ ≤ SY := sum_erase_lastClassIdx_le_sum_nonMinClassFinset hsY hsZ pY pZ hmin
  have hpZ_last : pZ.weights (lastClassIdx hsZ) = 1 - SZ := by
    refine eq_tsub_of_add_eq ?_
    simpa [SZ] using
      (Finset.add_sum_erase Finset.univ pZ.weights (Finset.mem_univ (lastClassIdx hsZ))).trans
        pZ.total_of_fintype
  by_cases hS : SY = 0
  · have hSZ0 : SZ = 0 := nonpos_iff_eq_zero.mp (hS ▸ hSZ_le)
    by_cases hi : i = lastClassIdx hsZ
    · subst hi; rw [thinnedSimplex_weights_last, hpZ_last, hSZ0, ← hSY_def, hS, zero_mul, tsub_zero]
    · have hi_mem : i ∈ Finset.univ.erase (lastClassIdx hsZ) :=
        Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      have hpZi : pZ.weights i = 0 :=
        nonpos_iff_eq_zero.mp ((Finset.single_le_sum (fun _ _ ↦ zero_le) hi_mem).trans hSZ0.le)
      rw [thinnedSimplex_weights_of_ne _ _ _ _ hi, hpZi, ← hSY_def, hS, zero_mul]
  · by_cases hi : i = lastClassIdx hsZ
    · subst hi
      rw [thinnedSimplex_weights_last, hpZ_last]
      have hcongr :
          ∑ l ∈ Finset.univ.erase (lastClassIdx hsZ),
              (rescaledTargetSimplex hsY hsZ pY pZ hmin).weights l =
            ∑ l ∈ Finset.univ.erase (lastClassIdx hsZ), pZ.weights l / SY :=
        Finset.sum_congr rfl fun l hl ↦ by
          rw [rescaledTargetSimplex_weights_of_ne hsY hsZ pY pZ hmin hS
            (Finset.ne_of_mem_erase hl), ← hSY_def]
      rw [hcongr, ← Finset.sum_div, ← hSY_def, mul_div_cancel₀ _ hS]
    · rw [thinnedSimplex_weights_of_ne _ _ _ _ hi,
        rescaledTargetSimplex_weights_of_ne hsY hsZ pY pZ hmin hS hi, ← hSY_def,
        mul_div_cancel₀ _ hS]

/-- The explicit Markov garbling kernel $\tilde{Q}(\mathbf{Z} \mid \mathbf{Y})$ from
`\label{theorem:multinom_pid}` (line 644) realizing $\mathrm{Multinomial}(m, \mathbf{p}_Z)$ as a
stochastically degraded version of $\mathrm{Multinomial}(m, \mathbf{p}_Y)$. -/
noncomputable def multinomialGarblingKernel {sY sZ : ℕ} (hsY : 1 ≤ sY) (hsZ : 1 ≤ sZ)
    (pY : StdSimplex ℝ≥0 (Fin sY)) (pZ : StdSimplex ℝ≥0 (Fin sZ))
    (hmin : minSimplexWeight hsY pY ≤ minSimplexWeight hsZ pZ) :
    Kernel (Fin sY → ℕ) (Fin sZ → ℕ) :=
  multinomialThinKernel hsZ (nonMinClassFinset hsY pY)
    (rescaledTargetSimplex hsY hsZ pY pZ hmin)

/-- Definitional unfolding of `multinomialGarblingKernel`. -/
theorem multinomialGarblingKernel_def {sY sZ : ℕ} (hsY : 1 ≤ sY) (hsZ : 1 ≤ sZ)
    (pY : StdSimplex ℝ≥0 (Fin sY)) (pZ : StdSimplex ℝ≥0 (Fin sZ))
    (hmin : minSimplexWeight hsY pY ≤ minSimplexWeight hsZ pZ) :
    multinomialGarblingKernel hsY hsZ pY pZ hmin =
      multinomialThinKernel hsZ (nonMinClassFinset hsY pY)
        (rescaledTargetSimplex hsY hsZ pY pZ hmin) := by rfl

/-- `multinomialGarblingKernel` is a Markov kernel. -/
instance isMarkovKernel_multinomialGarblingKernel {sY sZ : ℕ} (hsY : 1 ≤ sY) (hsZ : 1 ≤ sZ)
    (pY : StdSimplex ℝ≥0 (Fin sY)) (pZ : StdSimplex ℝ≥0 (Fin sZ))
    (hmin : minSimplexWeight hsY pY ≤ minSimplexWeight hsZ pZ) :
    IsMarkovKernel (multinomialGarblingKernel hsY hsZ pY pZ hmin) := by
  rw [multinomialGarblingKernel_def]; infer_instance

@[simp]
theorem multinomialGarblingKernel_comp {sY sZ : ℕ} (hsY : 1 ≤ sY) (hsZ : 1 ≤ sZ)
    (pY : StdSimplex ℝ≥0 (Fin sY)) (pZ : StdSimplex ℝ≥0 (Fin sZ))
    (hmin : minSimplexWeight hsY pY ≤ minSimplexWeight hsZ pZ) :
    multinomialGarblingKernel hsY hsZ pY pZ hmin ∘ₖ multinomialChannelKernel pY =
      multinomialChannelKernel pZ := by
  rw [multinomialGarblingKernel_def, multinomialThinKernel_comp_multinomialChannelKernel,
    thinnedSimplex_rescaledTargetSimplex]

/-- **Blackwell sufficiency of multinomial channels ordered by minimum weight**: whenever
$\min_i p_{Y, i} \le \min_i p_{Z, i}$, the channel `multinomialChannelKernel pY` is Blackwell
sufficient for `multinomialChannelKernel pZ`. -/
theorem isBlackwellSufficient_multinomialChannelKernel {sY sZ : ℕ}
    (hsY : 1 ≤ sY) (hsZ : 1 ≤ sZ)
    (pY : StdSimplex ℝ≥0 (Fin sY)) (pZ : StdSimplex ℝ≥0 (Fin sZ))
    (hmin : minSimplexWeight hsY pY ≤ minSimplexWeight hsZ pZ) :
    ProbabilityTheory.IsBlackwellSufficient
      (multinomialChannelKernel pY) (multinomialChannelKernel pZ) :=
  ProbabilityTheory.isBlackwellSufficient_iff.mpr
    ⟨multinomialGarblingKernel hsY hsZ pY pZ hmin, inferInstance,
      (multinomialGarblingKernel_comp hsY hsZ pY pZ hmin).symm⟩

/-- **Blackwell totality for multinomial channels**: for any two nonempty class alphabets
($1 \le s_Y, 1 \le s_Z$) and probability vectors $\mathbf{p}_Y, \mathbf{p}_Z$, one multinomial
channel is Blackwell sufficient for the other. -/
theorem isBlackwellSufficient_total_multinomialChannelKernel {sY sZ : ℕ}
    (hsY : 1 ≤ sY) (hsZ : 1 ≤ sZ)
    (pY : StdSimplex ℝ≥0 (Fin sY)) (pZ : StdSimplex ℝ≥0 (Fin sZ)) :
    ProbabilityTheory.IsBlackwellSufficient
        (multinomialChannelKernel pY) (multinomialChannelKernel pZ) ∨
      ProbabilityTheory.IsBlackwellSufficient
        (multinomialChannelKernel pZ) (multinomialChannelKernel pY) := by
  rcases le_total (minSimplexWeight hsY pY) (minSimplexWeight hsZ pZ) with hYZ | hZY
  · exact Or.inl (isBlackwellSufficient_multinomialChannelKernel hsY hsZ pY pZ hYZ)
  · exact Or.inr (isBlackwellSufficient_multinomialChannelKernel hsZ hsY pZ pY hZY)

/-- Multinomial channels with equal minimum coordinate probability are Blackwell equivalent. -/
theorem isBlackwellEquivalent_multinomialChannelKernel_of_minSimplexWeight_eq {sY sZ : ℕ}
    (hsY : 1 ≤ sY) (hsZ : 1 ≤ sZ)
    (pY : StdSimplex ℝ≥0 (Fin sY)) (pZ : StdSimplex ℝ≥0 (Fin sZ))
    (heq : minSimplexWeight hsY pY = minSimplexWeight hsZ pZ) :
    ProbabilityTheory.IsBlackwellEquivalent
      (multinomialChannelKernel pY) (multinomialChannelKernel pZ) :=
  ProbabilityTheory.isBlackwellEquivalent_iff.mpr
    ⟨isBlackwellSufficient_multinomialChannelKernel hsY hsZ pY pZ heq.le,
      isBlackwellSufficient_multinomialChannelKernel hsZ hsY pZ pY heq.ge⟩

/-- **Vanishing unique information in the multinomial system**:
for any joint probability measure $P$ on $\mathbb{N} \times (\mathrm{Fin}\, s_Y \to \mathbb{N})
\times (\mathrm{Fin}\, s_Z \to \mathbb{N})$ whose $(M, Y)$ and $(M, Z)$ marginals are generated
from a prior $\mu_M$ by `multinomialChannelKernel pY` and `multinomialChannelKernel pZ`, if
$\min_i p_{Y, i} \le \min_i p_{Z, i}$, then the explicit coupling built from
`multinomialGarblingKernel` is a Markov chain $M \to Y \to Z$ in $\Delta_P$, and
$UI_{\mathrm{ext}}(M; Z \setminus Y) = 0$ and $UI(M; Z \setminus Y) = 0$. -/
theorem uniqueInfoMZY_multinomial_eq_zero {sY sZ : ℕ} (hsY : 1 ≤ sY) (hsZ : 1 ≤ sZ)
    {pY : StdSimplex ℝ≥0 (Fin sY)} {pZ : StdSimplex ℝ≥0 (Fin sZ)}
    {μM : Measure ℕ} [SFinite μM]
    {P : Measure (ℕ × (Fin sY → ℕ) × (Fin sZ → ℕ))} [IsProbabilityMeasure P]
    (hMY : marginalMY P = μM.compProd (multinomialChannelKernel pY))
    (hMZ : marginalMZ P = μM.compProd (multinomialChannelKernel pZ))
    (hmin : minSimplexWeight hsY pY ≤ minSimplexWeight hsZ pZ) :
    let Q := markovChainCoupling (marginalMY P)
      (multinomialGarblingKernel hsY hsZ pY pZ hmin)
    Q ∈ deltaP P ∧ IsMarkovChainMYZ Q ∧ eUniqueInfoMZY P = 0 ∧ uniqueInfoMZY P = 0 := by
  intro Q
  have hQ_mem : Q ∈ deltaP P :=
    markovChainCoupling_mem_deltaP_of_comp_eq hMY hMZ
      (multinomialGarblingKernel_comp hsY hsZ pY pZ hmin)
  have hQ_mc : IsMarkovChainMYZ Q :=
    isMarkovChainMYZ_markovChainCoupling (marginalMY P)
      (multinomialGarblingKernel hsY hsZ pY pZ hmin)
  obtain ⟨_, _, he0, hu0, _⟩ := uniqueInfoMZY_eq_zero_of_markovChain_in_deltaP hQ_mem hQ_mc
  exact ⟨hQ_mem, hQ_mc, he0, hu0⟩

/-- **Symmetric vanishing unique information in the multinomial system**: if
$\min_i p_{Z, i} \le \min_i p_{Y, i}$, then $\Delta_P$ contains a reverse Markov chain
$M \to Z \to Y$ and $UI_{\mathrm{ext}}(M; Y \setminus Z) = 0$ and
$UI(M; Y \setminus Z) = 0$. -/
theorem uniqueInfoMYZ_multinomial_eq_zero {sY sZ : ℕ} (hsY : 1 ≤ sY) (hsZ : 1 ≤ sZ)
    {pY : StdSimplex ℝ≥0 (Fin sY)} {pZ : StdSimplex ℝ≥0 (Fin sZ)}
    {μM : Measure ℕ} [SFinite μM]
    {P : Measure (ℕ × (Fin sY → ℕ) × (Fin sZ → ℕ))} [IsProbabilityMeasure P]
    (hMY : marginalMY P = μM.compProd (multinomialChannelKernel pY))
    (hMZ : marginalMZ P = μM.compProd (multinomialChannelKernel pZ))
    (hmin : minSimplexWeight hsZ pZ ≤ minSimplexWeight hsY pY) :
    ∃ Q ∈ deltaP P, IsMarkovChainMZY Q ∧ eUniqueInfoMYZ P = 0 ∧ uniqueInfoMYZ P = 0 :=
  uniqueInfoMYZ_eq_zero_of_isBlackwellSufficient hMY hMZ
    (isBlackwellSufficient_multinomialChannelKernel hsZ hsY pZ pY hmin)

/-- **Unconditional zero-unique-information disjunction for multinomial systems**
(`\label{sec:multinomial}`, line 620): in every multinomial system ($1 \le s_Y, 1 \le s_Z$), at
least one of $UI(M; Z \setminus Y)$ or $UI(M; Y \setminus Z)$ vanishes unconditionally. -/
theorem uniqueInfoMZY_eq_zero_or_uniqueInfoMYZ_eq_zero_multinomial {sY sZ : ℕ}
    (hsY : 1 ≤ sY) (hsZ : 1 ≤ sZ)
    {pY : StdSimplex ℝ≥0 (Fin sY)} {pZ : StdSimplex ℝ≥0 (Fin sZ)}
    {μM : Measure ℕ} [SFinite μM]
    {P : Measure (ℕ × (Fin sY → ℕ) × (Fin sZ → ℕ))} [IsProbabilityMeasure P]
    (hMY : marginalMY P = μM.compProd (multinomialChannelKernel pY))
    (hMZ : marginalMZ P = μM.compProd (multinomialChannelKernel pZ)) :
    (eUniqueInfoMZY P = 0 ∧ uniqueInfoMZY P = 0) ∨
      (eUniqueInfoMYZ P = 0 ∧ uniqueInfoMYZ P = 0) := by
  rcases le_total (minSimplexWeight hsY pY) (minSimplexWeight hsZ pZ) with hYZ | hZY
  · obtain ⟨_, _, he0, hu0⟩ := uniqueInfoMZY_multinomial_eq_zero hsY hsZ hMY hMZ hYZ
    exact Or.inl ⟨he0, hu0⟩
  · obtain ⟨_, _, _, he0, hu0⟩ := uniqueInfoMYZ_multinomial_eq_zero hsY hsZ hMY hMZ hZY
    exact Or.inr ⟨he0, hu0⟩

/-- When $\min_i p_{Y, i} = \min_i p_{Z, i}$, both BROJA unique information atoms vanish
simultaneously. -/
theorem uniqueInfo_eq_zero_both_of_minSimplexWeight_eq {sY sZ : ℕ}
    (hsY : 1 ≤ sY) (hsZ : 1 ≤ sZ)
    {pY : StdSimplex ℝ≥0 (Fin sY)} {pZ : StdSimplex ℝ≥0 (Fin sZ)}
    {μM : Measure ℕ} [SFinite μM]
    {P : Measure (ℕ × (Fin sY → ℕ) × (Fin sZ → ℕ))} [IsProbabilityMeasure P]
    (hMY : marginalMY P = μM.compProd (multinomialChannelKernel pY))
    (hMZ : marginalMZ P = μM.compProd (multinomialChannelKernel pZ))
    (heq : minSimplexWeight hsY pY = minSimplexWeight hsZ pZ) :
    uniqueInfoMZY P = 0 ∧ uniqueInfoMYZ P = 0 := by
  obtain ⟨_, _, _, huZY⟩ := uniqueInfoMZY_multinomial_eq_zero hsY hsZ hMY hMZ heq.le
  obtain ⟨_, _, _, _, huYZ⟩ := uniqueInfoMYZ_multinomial_eq_zero hsY hsZ hMY hMZ heq.ge
  exact ⟨huZY, huYZ⟩

/-! ### Closed-form BROJA bivariate PID recovery -/

/-- **Closed-form BROJA bivariate PID atoms** for a finite-information multinomial system satisfying
$\min_i p_{Y, i} \le \min_i p_{Z, i}$:
$UI(M; Z \setminus Y) = 0$, $RI(M; Y, Z) = I(M; Z)$,
$UI(M; Y \setminus Z) = I(M; Y) - I(M; Z)$, and $SI(M; Y, Z) = I(M; Y, Z) - I(M; Y)$. -/
theorem brojaPID_multinomial_of_minSimplexWeight_le {sY sZ : ℕ}
    (hsY : 1 ≤ sY) (hsZ : 1 ≤ sZ)
    {pY : StdSimplex ℝ≥0 (Fin sY)} {pZ : StdSimplex ℝ≥0 (Fin sZ)}
    {μM : Measure ℕ} [SFinite μM]
    {P : Measure (ℕ × (Fin sY → ℕ) × (Fin sZ → ℕ))} [IsProbabilityMeasure P]
    (hMY : marginalMY P = μM.compProd (multinomialChannelKernel pY))
    (hMZ : marginalMZ P = μM.compProd (multinomialChannelKernel pZ))
    (hmin : minSimplexWeight hsY pY ≤ minSimplexWeight hsZ pZ)
    (hfin : InformationTheory.mutualInfo P ≠ ∞) :
    uniqueInfoMZY P = 0 ∧
      redundantInfo P = mutualInfoMZReal P ∧
      uniqueInfoMYZ P = mutualInfoMYReal P - mutualInfoMZReal P ∧
      synergisticInfo P = mutualInfoMYZReal P - mutualInfoMYReal P := by
  obtain ⟨_, _, _, huZY⟩ := uniqueInfoMZY_multinomial_eq_zero hsY hsZ hMY hMZ hmin
  exact ⟨huZY, redundantInfo_of_uniqueInfoMZY_eq_zero huZY,
    uniqueInfoMYZ_of_uniqueInfoMZY_eq_zero hfin huZY,
    synergisticInfo_of_uniqueInfoMZY_eq_zero hfin huZY⟩

/-- **Minimum-mutual-information redundancy formula** for any finite-information multinomial system:
$RI(M; Y, Z) = \min(I(M; Y), I(M; Z))$ unconditionally. -/
theorem redundantInfo_multinomial_eq_min {sY sZ : ℕ}
    (hsY : 1 ≤ sY) (hsZ : 1 ≤ sZ)
    {pY : StdSimplex ℝ≥0 (Fin sY)} {pZ : StdSimplex ℝ≥0 (Fin sZ)}
    {μM : Measure ℕ} [SFinite μM]
    {P : Measure (ℕ × (Fin sY → ℕ) × (Fin sZ → ℕ))} [IsProbabilityMeasure P]
    (hMY : marginalMY P = μM.compProd (multinomialChannelKernel pY))
    (hMZ : marginalMZ P = μM.compProd (multinomialChannelKernel pZ))
    (hfin : InformationTheory.mutualInfo P ≠ ∞) :
    redundantInfo P = min (mutualInfoMYReal P) (mutualInfoMZReal P) := by
  have hsymm := mutualInfoMYReal_sub_uniqueInfoMYZ_eq hfin
  rw [redundantInfo_def]
  rcases uniqueInfoMZY_eq_zero_or_uniqueInfoMYZ_eq_zero_multinomial hsY hsZ hMY hMZ with
    ⟨_, huZY⟩ | ⟨_, huYZ⟩
  · have hle : mutualInfoMZReal P ≤ mutualInfoMYReal P := by linarith [uniqueInfoMYZ_nonneg P]
    rw [huZY, sub_zero, min_eq_right hle]
  · have hle : mutualInfoMYReal P ≤ mutualInfoMZReal P := by linarith [uniqueInfoMZY_nonneg P]
    rw [min_eq_left hle]; linarith

end MultinomialGarblingAndPID

/-! ### Finite-support mutual information finiteness and intended-domain non-vacuity check -/

section NonVacuity

private lemma mutualInfo_multinomialBroadcastMeasure_uniformMixture_ne_top
    {s : Finset ℕ} (hs : s.Nonempty) {sY sZ : ℕ}
    (pY : StdSimplex ℝ≥0 (Fin sY)) (pZ : StdSimplex ℝ≥0 (Fin sZ)) :
    InformationTheory.mutualInfo
      (multinomialBroadcastMeasure
        (InformationTheory.uniformMixture s Measure.dirac) pY pZ) ≠ ∞ := by
  set μM := InformationTheory.uniformMixture s Measure.dirac with hμM_def
  have : IsProbabilityMeasure μM :=
    InformationTheory.isProbabilityMeasure_uniformMixture hs fun _ _ ↦ inferInstance
  set κ := (multinomialChannelKernel pY).prod (multinomialChannelKernel pZ)
  set P := multinomialBroadcastMeasure μM pY pZ with hP_def
  have : IsProbabilityMeasure (P.fst.prod P.snd) := inferInstance
  let c : ℝ≥0 := (s.card : ℝ≥0)⁻¹
  have hc : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr hs.card_pos)
  have hc_coe : (c : ℝ≥0∞) = (s.card : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr hs.card_pos.ne'), ENNReal.coe_natCast]
  have hμM_lint : ∀ f : ℕ → ℝ≥0∞, ∫⁻ m, f m ∂μM = (s.card : ℝ≥0∞)⁻¹ * ∑ m ∈ s, f m := by
    intro f
    rw [hμM_def, InformationTheory.uniformMixture_def, lintegral_smul_measure,
      lintegral_finsetSum_measure, smul_eq_mul]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ lintegral_dirac' m Measurable.of_discrete
  have hPfst : P.fst = μM := by rw [← marginalM_def, hP_def, marginalM_multinomialBroadcastMeasure]
  have hle : (c : ℝ≥0∞) • P ≤ P.fst.prod P.snd := by
    rw [Measure.le_iff]
    intro E hE
    rw [smul_apply, smul_eq_mul, hc_coe]
    have hPE : P E = (s.card : ℝ≥0∞)⁻¹ * ∑ m ∈ s, κ m (Prod.mk m ⁻¹' E) := by
      rw [hP_def, multinomialBroadcastMeasure_def, Measure.compProd_apply hE, hμM_lint]
    have hProdE : (P.fst.prod P.snd) E = (s.card : ℝ≥0∞)⁻¹ * ∑ m ∈ s, P.snd (Prod.mk m ⁻¹' E) := by
      rw [hPfst, Measure.prod_apply hE, hμM_lint]
    rw [hPE, hProdE]
    gcongr
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hsnd : P.snd (Prod.mk m ⁻¹' E) =
        (s.card : ℝ≥0∞)⁻¹ * ∑ m' ∈ s, κ m' (Prod.mk m ⁻¹' E) := by
      rw [Measure.snd_apply (hE.preimage measurable_prodMk_left), hP_def,
        multinomialBroadcastMeasure_def,
        Measure.compProd_apply ((hE.preimage measurable_prodMk_left).preimage measurable_snd),
        hμM_lint]
      rfl
    rw [hsnd]
    gcongr
    exact Finset.single_le_sum_of_canonicallyOrdered
      (f := fun m' ↦ κ m' (Prod.mk m ⁻¹' E)) hm
  rw [InformationTheory.mutualInfo_def]
  exact InformationTheory.klDiv_ne_top_of_smul_le_right hc hle (by simp)

private noncomputable def witnessSimplexY : StdSimplex ℝ≥0 (Fin 3) :=
  mkStdSimplex ![2⁻¹, 3⁻¹, 6⁻¹] (by exact_mod_cast (by simp [Fin.sum_univ_three]; norm_num))

private noncomputable def witnessSimplexZ : StdSimplex ℝ≥0 (Fin 2) :=
  mkStdSimplex ![3 / 4, 4⁻¹] (by exact_mod_cast (by simp [Fin.sum_univ_two]; norm_num))

/-- **Counterexample to proof equations (23)–(24) of Theorem 2 (`\label{theorem:multinom_pid}`,
lines 654–656)**: even when $\min_i p_{Y, i} \le \min_i p_{Z, i}$ and the denominator
$\sum_{j \in I_Y^-} p_{Y, j} > 0$, both $\sum_{i \in I_Z^-} p_{Z, i} \ge p_{Z, 0}$ (eq. (23))
and $p_{Z, 0} / \sum_{j \in I_Y^-} p_{Y, j} \le 1$ (eq. (24)) fail at $s_Y = 2, s_Z = 1$ with
$\mathbf{p}_Y = (1/2, 1/2)$ and $\mathbf{p}_Z = (1)$. -/
theorem not_sum_nonMinClassFinset_ge_weights_one :
    let pY : StdSimplex ℝ≥0 (Fin 2) := uniformBinarySimplex
    let pZ : StdSimplex ℝ≥0 (Fin 1) := mkStdSimplex (fun _ ↦ (1 : ℝ≥0)) (by simp)
    minSimplexWeight (Nat.le_succ 1) pY ≤ minSimplexWeight le_rfl pZ ∧
      0 < ∑ j ∈ nonMinClassFinset (Nat.le_succ 1) pY, pY.weights j ∧
      ¬ (pZ.weights 0 ≤ ∑ i ∈ nonMinClassFinset le_rfl pZ, pZ.weights i) ∧
      ¬ (pZ.weights 0 / (∑ j ∈ nonMinClassFinset (Nat.le_succ 1) pY, pY.weights j) ≤ 1) := by
  dsimp only
  let pY : StdSimplex ℝ≥0 (Fin 2) := uniformBinarySimplex
  let pZ : StdSimplex ℝ≥0 (Fin 1) := mkStdSimplex (fun _ ↦ (1 : ℝ≥0)) (by simp)
  have hminY : minSimplexWeight (Nat.le_succ 1) pY = (2⁻¹ : ℝ≥0) := by
    refine le_antisymm ?_ ?_
    · simpa [pY] using minSimplexWeight_le (Nat.le_succ 1) pY 0
    · rw [le_minSimplexWeight_iff]
      intro i
      simp [pY]
  have hminZ : minSimplexWeight le_rfl pZ = 1 := by
    refine le_antisymm ?_ ?_
    · simpa [pZ] using minSimplexWeight_le le_rfl pZ 0
    · rw [le_minSimplexWeight_iff]
      intro i
      simp [pZ]
  have hsumY : ∑ j ∈ nonMinClassFinset (Nat.le_succ 1) pY, pY.weights j = (2⁻¹ : ℝ≥0) := by
    rw [sum_nonMinClassFinset, hminY]
    exact NNReal.eq (by norm_num)
  have hsumZ : ∑ i ∈ nonMinClassFinset le_rfl pZ, pZ.weights i = 0 := by
    rw [sum_nonMinClassFinset, hminZ, tsub_self]
  have hpZ0 : pZ.weights 0 = 1 := by simp [pZ]
  have hmin_le : minSimplexWeight (Nat.le_succ 1) pY ≤ minSimplexWeight le_rfl pZ := by
    rw [hminY, hminZ]
    exact NNReal.coe_le_coe.mp (by norm_num)
  have hposY : 0 < ∑ j ∈ nonMinClassFinset (Nat.le_succ 1) pY, pY.weights j := by
    rw [hsumY]
    norm_num
  have hnot23 : ¬ (pZ.weights 0 ≤ ∑ i ∈ nonMinClassFinset le_rfl pZ, pZ.weights i) := by
    rw [hpZ0, hsumZ]
    exact not_le_of_gt zero_lt_one
  have hnot24 :
      ¬ (pZ.weights 0 / (∑ j ∈ nonMinClassFinset (Nat.le_succ 1) pY, pY.weights j) ≤ 1) := by
    rw [hpZ0, hsumY, ← NNReal.coe_le_coe]
    norm_num
  exact ⟨hmin_le, hposY, hnot23, hnot24⟩

/-- **Joint non-vacuity verification on $s_Y = 3, s_Z = 2$**: for
$\mathbf{p}_Y = (1/2, 1/3, 1/6)$, $\mathbf{p}_Z = (3/4, 1/4)$, and uniform binary count prior
$\mu_M = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2$, all hypotheses of
`uniqueInfoMZY_multinomial_eq_zero` and `brojaPID_multinomial_of_minSimplexWeight_le` hold jointly
on $P = \mathrm{multinomialBroadcastMeasure}\, \mu_M\, \mathbf{p}_Y\, \mathbf{p}_Z$, yielding
`Nonempty (BivariatePID P)` with strict minimum-weight gap $1/6 < 1/4$, finite joint mutual
information $I(M; Y, Z) < \infty$, vanishing unique information $UI(M; Z \setminus Y) = 0$,
closed-form atoms, and strictly positive redundant information $0 < RI(M; Y, Z) = I(M; Z)$. -/
theorem multinomialBroadcastMeasure_three_two_nonvacuity :
    ∃ (pY : StdSimplex ℝ≥0 (Fin 3)) (pZ : StdSimplex ℝ≥0 (Fin 2)) (μM : Measure ℕ),
      IsProbabilityMeasure μM ∧
      minSimplexWeight (by omega : 1 ≤ 3) pY < minSimplexWeight (Nat.le_succ 1) pZ ∧
      let P := multinomialBroadcastMeasure μM pY pZ
      InformationTheory.mutualInfo P ≠ ∞ ∧
        Nonempty (BivariatePID P) ∧
        uniqueInfoMZY P = 0 ∧
        redundantInfo P = mutualInfoMZReal P ∧
        uniqueInfoMYZ P = mutualInfoMYReal P - mutualInfoMZReal P ∧
        synergisticInfo P = mutualInfoMYZReal P - mutualInfoMYReal P ∧
        0 < redundantInfo P := by
  let s : Finset ℕ := {1, 2}
  have hs : s.Nonempty := ⟨1, by simp [s]⟩
  let μM := InformationTheory.uniformMixture s Measure.dirac
  have hprobμ : IsProbabilityMeasure μM :=
    InformationTheory.isProbabilityMeasure_uniformMixture hs fun _ _ ↦ inferInstance
  have hminY : minSimplexWeight (by omega : 1 ≤ 3) witnessSimplexY = 6⁻¹ := by
    refine le_antisymm
      (by simpa [witnessSimplexY] using minSimplexWeight_le (by omega : 1 ≤ 3) witnessSimplexY 2)
      ?_
    rw [le_minSimplexWeight_iff]; intro i; fin_cases i
    · rw [← NNReal.coe_le_coe]; simp [witnessSimplexY]; norm_num
    · rw [← NNReal.coe_le_coe]; simp [witnessSimplexY]; norm_num
    · simp [witnessSimplexY]
  have hminZ : minSimplexWeight (Nat.le_succ 1) witnessSimplexZ = 4⁻¹ := by
    refine le_antisymm
      (by simpa [witnessSimplexZ] using minSimplexWeight_le (Nat.le_succ 1) witnessSimplexZ 1)
      ?_
    rw [le_minSimplexWeight_iff]; intro i; fin_cases i
    · rw [← NNReal.coe_le_coe]; simp [witnessSimplexZ]; norm_num
    · simp [witnessSimplexZ]
  have hlt : minSimplexWeight (by omega : 1 ≤ 3) witnessSimplexY <
      minSimplexWeight (Nat.le_succ 1) witnessSimplexZ := by
    rw [hminY, hminZ]; exact_mod_cast (by norm_num : (6⁻¹ : ℝ) < 4⁻¹)
  refine ⟨witnessSimplexY, witnessSimplexZ, μM, hprobμ, hlt, ?_⟩
  let P := multinomialBroadcastMeasure μM witnessSimplexY witnessSimplexZ
  have hfin : InformationTheory.mutualInfo P ≠ ∞ :=
    mutualInfo_multinomialBroadcastMeasure_uniformMixture_ne_top hs witnessSimplexY witnessSimplexZ
  obtain ⟨huZY, hri, huiYZ, hsi⟩ :=
    brojaPID_multinomial_of_minSimplexWeight_le (by omega : 1 ≤ 3) (Nat.le_succ 1)
      (marginalMY_multinomialBroadcastMeasure μM witnessSimplexY witnessSimplexZ)
      (marginalMZ_multinomialBroadcastMeasure μM witnessSimplexY witnessSimplexZ) hlt.le hfin
  refine ⟨hfin, ⟨brojaPID P hfin⟩, huZY, hri, huiYZ, hsi, ?_⟩
  rw [hri, mutualInfoMZReal_def]
  have hMZ_fin : InformationTheory.mutualInfo (marginalMZ P) ≠ ∞ := by
    have hchain := mutualInfo_eq_mutualInfo_marginalMZ_add_condMutualInfoMY P
    rw [hchain] at hfin; exact (ENNReal.add_ne_top.mp hfin).1
  have hMZ_ne0 : InformationTheory.mutualInfo (marginalMZ P) ≠ 0 := by
    rw [ne_eq, InformationTheory.mutualInfo_eq_zero_iff]; intro hprod_eq
    let z₁ : Fin 2 → ℕ := ![1, 0]
    have heval := congrArg (fun ν : Measure (ℕ × (Fin 2 → ℕ)) ↦ ν {(2, z₁)}) hprod_eq
    have hLHS0 : marginalMZ P {(2, z₁)} = 0 := by
      rw [marginalMZ_multinomialBroadcastMeasure,
        Measure.compProd_apply (measurableSet_singleton _)]
      have h2z : ∀ m : ℕ,
          multinomialChannelKernel witnessSimplexZ m (Prod.mk m ⁻¹' {(2, z₁)}) = 0 := by
        intro m; by_cases hm : m = 2
        · subst hm
          have hpre : Prod.mk (2 : ℕ) ⁻¹' ({(2, z₁)} : Set (ℕ × (Fin 2 → ℕ))) = {z₁} := by
            ext z; simp
          rw [hpre, multinomialChannelKernel_apply,
            TauCeti.Probability.multinomialMeasure_singleton]
          simp [z₁, Fin.sum_univ_two]
        · have hpre : Prod.mk m ⁻¹' ({(2, z₁)} : Set (ℕ × (Fin 2 → ℕ))) = ∅ := by ext z; simp [hm]
          simp [hpre]
      rw [lintegral_congr h2z, lintegral_zero]
    have hRHS_ne0 : ((marginalMZ P).fst.prod (marginalMZ P).snd) {(2, z₁)} ≠ 0 := by
      rw [← Set.singleton_prod_singleton, Measure.prod_prod, mul_ne_zero_iff]; refine ⟨?_, ?_⟩
      · rw [marginalMZ_fst, marginalM_multinomialBroadcastMeasure]
        dsimp [μM]; rw [InformationTheory.uniformMixture_apply]
        have hmem2 : (2 : ℕ) ∈ s := by simp [s]
        refine mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) ?_
        exact ne_of_gt (lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < Measure.dirac 2 {2})
          (Finset.single_le_sum_of_canonicallyOrdered (f := fun i ↦ Measure.dirac i {2}) hmem2))
      · rw [Measure.snd_apply (measurableSet_singleton _), marginalMZ_multinomialBroadcastMeasure,
          Measure.compProd_apply ((measurableSet_singleton z₁).preimage measurable_snd)]
        dsimp [μM]
        rw [InformationTheory.uniformMixture_def, lintegral_smul_measure,
          lintegral_finsetSum_measure, smul_eq_mul]
        refine mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) ?_
        have hmem1 : (1 : ℕ) ∈ s := by simp [s]
        let g : ℕ → ℝ≥0∞ := fun i ↦ ∫⁻ m, multinomialChannelKernel witnessSimplexZ m
          (Prod.mk m ⁻¹' (Prod.snd ⁻¹' {z₁})) ∂Measure.dirac i
        have hterm1 : 0 < g 1 := by
          dsimp [g]; rw [lintegral_dirac' 1 Measurable.of_discrete]
          have hpre : Prod.mk (1 : ℕ) ⁻¹' (Prod.snd ⁻¹' ({z₁} : Set (Fin 2 → ℕ))) = {z₁} := by
            ext z; simp
          rw [hpre, multinomialChannelKernel_apply, pos_iff_ne_zero,
            TauCeti.Probability.multinomialMeasure_singleton_ne_zero_iff]
          refine ⟨by simp [z₁, Fin.sum_univ_two], fun i hi ↦ ?_⟩
          fin_cases i <;> [simp [witnessSimplexZ]; simp [z₁] at hi]
        exact ne_of_gt (lt_of_lt_of_le hterm1
          (Finset.single_le_sum_of_canonicallyOrdered (f := g) hmem1))
    exact hRHS_ne0 (heval.symm.trans hLHS0)
  exact ENNReal.toReal_pos hMZ_ne0 hMZ_fin

end NonVacuity

end Papers.arxiv_2305_07013
