module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Galanis, Alkis Kalavasis, Anthimos
   Vardis Kandiros, "Learning Hard-Constrained Models with One Sample", arXiv:2311.03332 (v1),
   https://arxiv.org/abs/2311.03332. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2311_03332.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# $H$-Coloring and Proper $q$-Coloring Models and Conditions (`arXiv:2311.03332v1`)

This module formalizes the $H$-coloring and proper $q$-coloring Markov random fields, their
negative log-pseudo-likelihood objective, gradient, Hessian, constrained MPL estimator, and
structural uniqueness and learnability conditions (Dobrushin, Dobrushin–Shlosman, 1-Rainbow,
2-Rainbow, and permissive unconstrained colors) from Andreas Galanis, Alkis Kalavasis, and
Anthimos Vardis Kandiros, *"Learning Hard-Constrained Models with One Sample"*
(`arXiv:2311.03332v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2311.03332».IsHColoring`, `Papers.«arxiv-2311.03332».properColoringDigraph`,
  `Papers.«arxiv-2311.03332».hcolFinset`, `Papers.«arxiv-2311.03332».colorCount`: homomorphic
  $H$-colorings on constraint digraphs `Digraph (Fin q)` (allowing self-loops) and loopless clique
  digraph $K_q$ for proper $q$-colorings.
- `Papers.«arxiv-2311.03332».hcolZ`, `Papers.«arxiv-2311.03332».hcolPMF`,
  `Papers.«arxiv-2311.03332».hcolMeasure`: $H$-coloring Gibbs distribution and shift invariance
  `hcolPMF_add_const`.
- `Papers.«arxiv-2311.03332».CanRecolor`, `Papers.«arxiv-2311.03332».recolorInd`,
  `Papers.«arxiv-2311.03332».oneRainbowCount`, `Papers.«arxiv-2311.03332».twoRainbowCount`:
  single-site recolorability predicate/indicator and 1-rainbow / 2-rainbow counts $u_r(\sigma)$ and
  $u_{r s}(\sigma)$.
- `Papers.«arxiv-2311.03332».hcolLocalProb`, `Papers.«arxiv-2311.03332».embedReducedParam`,
  `Papers.«arxiv-2311.03332».hcolNPL`, `Papers.«arxiv-2311.03332».hcolNPLGrad`,
  `Papers.«arxiv-2311.03332».hcolSiteHess`, `Papers.«arxiv-2311.03332».hcolNPLHess`,
  `Papers.«arxiv-2311.03332».hcolParamBox`, `Papers.«arxiv-2311.03332».hcolMPLEstimator`:
  single-site conditional probability, reduced $(q - 1)$-parameter embedding ($\beta_q = 0$),
  negative log-pseudo-likelihood, gradient, Hessian, and constrained MPL estimator.
- `Papers.«arxiv-2311.03332».dobrushinInfluence`,
  `Papers.«arxiv-2311.03332».SatisfiesDobrushinHCol`,
  `Papers.«arxiv-2311.03332».SatisfiesDobrushinShlosmanHCol`,
  `Papers.«arxiv-2311.03332».SatisfiesRainbowSeq`,
  `Papers.«arxiv-2311.03332».SatisfiesTwoRainbow`,
  `Papers.«arxiv-2311.03332».HasUnconstrainedColor`: Dobrushin, Dobrushin–Shlosman, 1-Rainbow,
  2-Rainbow, and permissive model predicates.

## Source correspondence

- `output.tex` (`arXiv:2311.03332v1`):
  - `eq:h_coloring`, Footnote 3 (`fn:betaqzero`, lines 486–495): `IsHColoring`,
    `properColoringDigraph`, `colorCount`, `hcolPMF`, `hcolPMF_add_const`, `hcolMeasure`.
  - `eq:strong-rainbow` (lines 544–551), Section 4 & C.1 (lines 826–833, 1635–1650): `CanRecolor`,
    `recolorInd`, `twoRainbowCount`, `hcolLocalProb`, `embedReducedParam`, `hcolNPL`,
    `mplObjective_hcolPMF_eq_hcolNPL`, `hcolNPLGrad`, `hcolSiteHess`, `hcolNPLHess`,
    `hcolMPLEstimator`, `SatisfiesTwoRainbow`.
  - `def:dobrushin` (lines 1487–1504): `IsNhdConsistent`, `hcolNhdCondMarginal`,
    `dobrushinPairFinset`, `dobrushinInfluence`, `SatisfiesDobrushinHCol`,
    `SatisfiesDobrushinShlosmanHCol`.
  - `cond:1`, `eq:rainbow` (lines 1589–1600): `avgDegree`, `oneRainbowCount`,
    `SatisfiesRainbowSeq`.
  - Corollary 5 (`cor:permissive`, lines 601–605): `HasUnconstrainedColor`.
-/

public section

open Finset Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2311_03332

private lemma continuous_sum_finset' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section HColoring

variable {V : Type*} {q : ℕ}

/-- An assignment `σ : V → Fin q` is a valid $H$-coloring of `G : SimpleGraph V` if `(σ u, σ v)` is
an edge of `H` whenever `(u, v)` is an edge of `G`. -/
def IsHColoring (G : SimpleGraph V) (H : Digraph (Fin q)) (σ : V → Fin q) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → H.Adj (σ u) (σ v)

theorem isHColoring_iff {G : SimpleGraph V} {H : Digraph (Fin q)} {σ : V → Fin q} :
    IsHColoring G H σ ↔ ∀ ⦃u v : V⦄, G.Adj u v → H.Adj (σ u) (σ v) := Iff.rfl

/-- Loopless complete constraint digraph $K_q$ on `Fin q` encoding proper $q$-colorings. -/
def properColoringDigraph (q : ℕ) : Digraph (Fin q) :=
  (⊤ : SimpleGraph (Fin q)).toDigraph

@[simp]
theorem properColoringDigraph_adj {q : ℕ} {r s : Fin q} :
    (properColoringDigraph q).Adj r s ↔ r ≠ s := by
  simp [properColoringDigraph]

theorem isSymmetric_properColoringDigraph (q : ℕ) : (properColoringDigraph q).IsSymmetric :=
  SimpleGraph.isSymmetric_toDigraph ⊤

@[simp]
theorem isHColoring_properColoringDigraph_iff {G : SimpleGraph V} {σ : V → Fin q} :
    IsHColoring G (properColoringDigraph q) σ ↔ ∀ ⦃u v : V⦄, G.Adj u v → σ u ≠ σ v := by
  simp [IsHColoring]

/-- Finite set $\Omega_G^H \subseteq [q]^V$ of all valid $H$-colorings of `G`. -/
noncomputable def hcolFinset [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q)) :
    Finset (V → Fin q) :=
  let _ : DecidableEq V := Classical.decEq V
  @Finset.filter _ (IsHColoring G H) (Classical.decPred _) Finset.univ

@[simp]
theorem mem_hcolFinset [Fintype V] {G : SimpleGraph V} {H : Digraph (Fin q)} {σ : V → Fin q} :
    σ ∈ hcolFinset G H ↔ IsHColoring G H σ := by
  classical
  rw [hcolFinset, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ σ)

theorem hcolFinset_nonempty [Fintype V] {G : SimpleGraph V} {H : Digraph (Fin q)}
    (hΩ : ∃ σ, IsHColoring G H σ) : (hcolFinset G H).Nonempty := by
  rcases hΩ with ⟨σ, hσ⟩
  exact ⟨σ, mem_hcolFinset.mpr hσ⟩

/-- Number of vertices $c_i(\sigma) = |\{v \in V : \sigma(v) = i\}|$ assigned color `i`. -/
def colorCount [Fintype V] (σ : V → Fin q) (i : Fin q) : ℕ :=
  (Finset.univ.filter fun v : V ↦ σ v = i).card

theorem colorCount_def [Fintype V] (σ : V → Fin q) (i : Fin q) :
    colorCount σ i = (Finset.univ.filter fun v : V ↦ σ v = i).card := by rfl

theorem sum_colorCount [Fintype V] (σ : V → Fin q) :
    (∑ i : Fin q, colorCount σ i) = Fintype.card V := by
  classical
  simp only [colorCount]
  rw [← Finset.card_biUnion]
  · congr 1
    ext v
    simp
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    exact hij (hvi.symm.trans hvj)

theorem sum_mul_colorCount [Fintype V] (σ : V → Fin q) (f : Fin q → ℝ) :
    (∑ i : Fin q, f i * (colorCount σ i : ℝ)) = ∑ v : V, f (σ v) := by
  classical
  simp only [colorCount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp

/-- Partition function $Z_{G, H}(\bm\beta) = \sum_{\sigma \in \Omega_G^H}
\exp(\sum_{i=1}^q \beta_i c_i(\sigma))$ of the $H$-coloring MRF. -/
noncomputable def hcolZ [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q))
    (β : Fin q → ℝ) : ℝ :=
  expFamilyZ (hcolFinset G H) (fun σ i ↦ (colorCount σ i : ℝ)) β

theorem hcolZ_def [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q)) (β : Fin q → ℝ) :
    hcolZ G H β = ∑ σ ∈ hcolFinset G H, Real.exp (∑ i : Fin q, β i * (colorCount σ i : ℝ)) := by
  rw [hcolZ, expFamilyZ_def]

theorem hcolZ_pos [Fintype V] {G : SimpleGraph V} {H : Digraph (Fin q)}
    (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ) : 0 < hcolZ G H β :=
  expFamilyZ_pos (hcolFinset_nonempty hΩ) _ β

/-- $H$-coloring Gibbs probability mass function $\Pr_{G, H, \bm\beta}[\sigma] \propto
\exp(\sum_{i=1}^q \beta_i c_i(\sigma)) \mathbf{1}\{\sigma \in \Omega_G^H\}$. -/
noncomputable def hcolPMF [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q))
    (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ) : PMF (V → Fin q) :=
  expFamilyPMF (hcolFinset_nonempty hΩ) (fun σ i ↦ (colorCount σ i : ℝ)) β

theorem hcolPMF_def [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q))
    (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ) :
    hcolPMF G H hΩ β =
      expFamilyPMF (hcolFinset_nonempty hΩ) (fun σ i ↦ (colorCount σ i : ℝ)) β := by rfl

@[simp]
theorem hcolPMF_apply_of_isHColoring [Fintype V] {G : SimpleGraph V} {H : Digraph (Fin q)}
    (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ) {σ : V → Fin q} (hσ : IsHColoring G H σ) :
    hcolPMF G H hΩ β σ =
      ENNReal.ofReal (Real.exp (∑ i : Fin q, β i * (colorCount σ i : ℝ)) / hcolZ G H β) := by
  rw [hcolPMF, expFamilyPMF_apply_of_mem _ _ _ (mem_hcolFinset.mpr hσ), hcolZ]

@[simp]
theorem hcolPMF_apply_of_not_isHColoring [Fintype V] {G : SimpleGraph V} {H : Digraph (Fin q)}
    (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ) {σ : V → Fin q} (hσ : ¬ IsHColoring G H σ) :
    hcolPMF G H hΩ β σ = 0 := by
  rw [hcolPMF, expFamilyPMF_apply_of_notMem _ _ _ (mt mem_hcolFinset.mp hσ)]

/-- Shifting every coordinate of `β` by a constant `c` leaves `hcolPMF G H hΩ β` invariant because
$\sum_{i=1}^q c_i(\sigma) = |V(G)|$. -/
theorem hcolPMF_add_const [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q))
    (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ) (c : ℝ) :
    hcolPMF G H hΩ (fun i ↦ β i + c) = hcolPMF G H hΩ β := by
  ext σ
  by_cases hσ : IsHColoring G H σ
  · rw [hcolPMF_apply_of_isHColoring hΩ _ hσ, hcolPMF_apply_of_isHColoring hΩ _ hσ]
    have hshift : ∀ τ : V → Fin q,
        Real.exp (∑ i : Fin q, (β i + c) * (colorCount τ i : ℝ)) =
          Real.exp (c * (Fintype.card V : ℝ)) *
            Real.exp (∑ i : Fin q, β i * (colorCount τ i : ℝ)) := fun τ ↦ by
      have hsum : (∑ i : Fin q, (β i + c) * (colorCount τ i : ℝ)) =
          c * (Fintype.card V : ℝ) + ∑ i : Fin q, β i * (colorCount τ i : ℝ) := by
        calc
          (∑ i : Fin q, (β i + c) * (colorCount τ i : ℝ)) =
              (∑ i : Fin q, β i * (colorCount τ i : ℝ)) +
                c * ∑ i : Fin q, (colorCount τ i : ℝ) := by
            simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          _ = c * (Fintype.card V : ℝ) + ∑ i : Fin q, β i * (colorCount τ i : ℝ) := by
            rw [← Nat.cast_sum, sum_colorCount, add_comm]
      rw [hsum, Real.exp_add]
    congr 1
    rw [hcolZ_def, hcolZ_def, hshift σ]
    simp_rw [hshift]
    rw [← Finset.mul_sum, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  · rw [hcolPMF_apply_of_not_isHColoring hΩ _ hσ, hcolPMF_apply_of_not_isHColoring hΩ _ hσ]

/-- $H$-coloring Gibbs probability measure on `V → Fin q`. -/
noncomputable def hcolMeasure [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q))
    (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ) : Measure (V → Fin q) :=
  (hcolPMF G H hΩ β).toMeasure

theorem hcolMeasure_def [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q))
    (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ) :
    hcolMeasure G H hΩ β = (hcolPMF G H hΩ β).toMeasure := by rfl

theorem hcolMeasure_eq_expFamilyMeasure [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q))
    (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ) :
    hcolMeasure G H hΩ β =
      expFamilyMeasure (hcolFinset_nonempty hΩ) (fun σ i ↦ (colorCount σ i : ℝ)) β := by
  rw [hcolMeasure_def, hcolPMF_def, expFamilyMeasure_def]

/-- `hcolMeasure G H hΩ β` is a probability measure. -/
instance instIsProbabilityMeasureHCol [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q))
    (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ) :
    IsProbabilityMeasure (hcolMeasure G H hΩ β) := by
  rw [hcolMeasure_def]; infer_instance

/-- Vertex `v` can be recolored to color `s` in `σ` while remaining a valid $H$-coloring of `G`. -/
def CanRecolor (G : SimpleGraph V) (H : Digraph (Fin q)) (σ : V → Fin q) (v : V) (s : Fin q) :
    Prop :=
  IsHColoring G H (updateCoord σ v s)

theorem canRecolor_iff {G : SimpleGraph V} {H : Digraph (Fin q)} {σ : V → Fin q} {v : V}
    {s : Fin q} : CanRecolor G H σ v s ↔ IsHColoring G H (updateCoord σ v s) := Iff.rfl

theorem canRecolor_self {G : SimpleGraph V} {H : Digraph (Fin q)} {σ : V → Fin q}
    (hσ : IsHColoring G H σ) (v : V) : CanRecolor G H σ v (σ v) := by
  simpa [CanRecolor, updateCoord_self] using hσ

theorem canRecolor_iff_forall_adj {G : SimpleGraph V} {H : Digraph (Fin q)} (hH : H.IsSymmetric)
    {σ : V → Fin q} (hσ : IsHColoring G H σ) {v : V} {s : Fin q} :
    CanRecolor G H σ v s ↔ ∀ w : V, G.Adj v w → H.Adj s (σ w) := by
  refine ⟨fun h w hvw ↦ ?_, fun h a b hab ↦ ?_⟩
  · have hne : w ≠ v := G.ne_of_adj hvw.symm
    simpa [updateCoord_same, updateCoord_of_ne hne] using h hvw
  · by_cases hav : a = v
    · subst hav
      have hbv : b ≠ a := G.ne_of_adj hab.symm
      simpa [updateCoord_same, updateCoord_of_ne hbv] using h b hab
    · by_cases hbv : b = v
      · subst hbv
        simpa [updateCoord_same, updateCoord_of_ne hav] using hH (h a hab.symm)
      · simpa [updateCoord_of_ne hav, updateCoord_of_ne hbv] using hσ hab

/-- Real recolorability indicator $Q_\sigma(v, s) \in \{0, 1\}$. -/
noncomputable def recolorInd (G : SimpleGraph V) (H : Digraph (Fin q)) (σ : V → Fin q)
    (v : V) (s : Fin q) : ℝ :=
  @ite ℝ (CanRecolor G H σ v s) (Classical.propDecidable _) 1 0

@[simp]
theorem recolorInd_of_canRecolor {G : SimpleGraph V} {H : Digraph (Fin q)} {σ : V → Fin q}
    {v : V} {s : Fin q} (h : CanRecolor G H σ v s) : recolorInd G H σ v s = 1 := by
  classical exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'

@[simp]
theorem recolorInd_of_not_canRecolor {G : SimpleGraph V} {H : Digraph (Fin q)} {σ : V → Fin q}
    {v : V} {s : Fin q} (h : ¬ CanRecolor G H σ v s) : recolorInd G H σ v s = 0 := by
  classical exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h

theorem recolorInd_nonneg (G : SimpleGraph V) (H : Digraph (Fin q)) (σ : V → Fin q)
    (v : V) (s : Fin q) : 0 ≤ recolorInd G H σ v s := by
  by_cases h : CanRecolor G H σ v s
  · rw [recolorInd_of_canRecolor h]; norm_num
  · rw [recolorInd_of_not_canRecolor h]

theorem recolorInd_le_one (G : SimpleGraph V) (H : Digraph (Fin q)) (σ : V → Fin q)
    (v : V) (s : Fin q) : recolorInd G H σ v s ≤ 1 := by
  by_cases h : CanRecolor G H σ v s
  · rw [recolorInd_of_canRecolor h]
  · rw [recolorInd_of_not_canRecolor h]; norm_num

/-- 1-Rainbow count $u_r(\sigma)$: number of vertices $v \in V$ that can be recolored to `r` in
`σ`. -/
noncomputable def oneRainbowCount [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q))
    (σ : V → Fin q) (r : Fin q) : ℕ :=
  (@Finset.filter _ (fun v : V ↦ CanRecolor G H σ v r) (Classical.decPred _) Finset.univ).card

theorem oneRainbowCount_def [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q))
    (σ : V → Fin q) (r : Fin q) :
    oneRainbowCount G H σ r =
      (@Finset.filter _ (fun v : V ↦ CanRecolor G H σ v r) (Classical.decPred _)
        Finset.univ).card := by rfl

theorem oneRainbowCount_cast_eq_sum [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q))
    (σ : V → Fin q) (r : Fin q) :
    (oneRainbowCount G H σ r : ℝ) = ∑ v : V, recolorInd G H σ v r := by
  classical
  have hfilter : (@Finset.filter _ (fun v : V ↦ CanRecolor G H σ v r)
      (Classical.decPred _) Finset.univ) =
      Finset.univ.filter (fun v : V ↦ CanRecolor G H σ v r) := by
    ext v; simp
  rw [oneRainbowCount, hfilter, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs with hr
  · rw [recolorInd_of_canRecolor hr]; simp
  · rw [recolorInd_of_not_canRecolor hr]

/-- 2-Rainbow count $u_{r s}(\sigma)$: number of vertices $v \in V$ that can be recolored to both
`r` and `s` in `σ`. -/
noncomputable def twoRainbowCount [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q))
    (σ : V → Fin q) (r s : Fin q) : ℕ :=
  (@Finset.filter _ (fun v : V ↦ CanRecolor G H σ v r ∧ CanRecolor G H σ v s)
    (Classical.decPred _) Finset.univ).card

theorem twoRainbowCount_def [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q))
    (σ : V → Fin q) (r s : Fin q) :
    twoRainbowCount G H σ r s =
      (@Finset.filter _ (fun v : V ↦ CanRecolor G H σ v r ∧ CanRecolor G H σ v s)
        (Classical.decPred _) Finset.univ).card := by rfl

theorem twoRainbowCount_cast_eq_sum [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q))
    (σ : V → Fin q) (r s : Fin q) :
    (twoRainbowCount G H σ r s : ℝ) =
      ∑ v : V, recolorInd G H σ v r * recolorInd G H σ v s := by
  classical
  have hfilter : (@Finset.filter _ (fun v : V ↦ CanRecolor G H σ v r ∧ CanRecolor G H σ v s)
      (Classical.decPred _) Finset.univ) =
      Finset.univ.filter (fun v : V ↦ CanRecolor G H σ v r ∧ CanRecolor G H σ v s) := by
    ext v; simp
  rw [twoRainbowCount, hfilter, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs with h
  · rw [recolorInd_of_canRecolor h.1, recolorInd_of_canRecolor h.2]; norm_num
  · rcases not_and_or.mp h with hr | hs
    · rw [recolorInd_of_not_canRecolor hr]; ring
    · rw [recolorInd_of_not_canRecolor hs]; ring

/-- Local single-site conditional probability
$\theta_\sigma(v, r) = \frac{e^{\beta_r} Q_\sigma(v, r)}{\sum_{s=1}^q e^{\beta_s} Q_\sigma(v, s)}$.
-/
noncomputable def hcolLocalProb (G : SimpleGraph V) (H : Digraph (Fin q)) (β : Fin q → ℝ)
    (σ : V → Fin q) (v : V) (r : Fin q) : ℝ :=
  Real.exp (β r) * recolorInd G H σ v r /
    ∑ s : Fin q, Real.exp (β s) * recolorInd G H σ v s

theorem hcolLocalProb_def (G : SimpleGraph V) (H : Digraph (Fin q)) (β : Fin q → ℝ)
    (σ : V → Fin q) (v : V) (r : Fin q) :
    hcolLocalProb G H β σ v r =
      Real.exp (β r) * recolorInd G H σ v r /
        ∑ s : Fin q, Real.exp (β s) * recolorInd G H σ v s := by rfl

theorem hcolLocalProb_eq_siteCondProb [Fintype V] {G : SimpleGraph V} {H : Digraph (Fin q)}
    (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ) (σ : V → Fin q)
    (v : V) (r : Fin q) :
    hcolLocalProb G H β σ v r = siteCondProb (hcolPMF G H hΩ β) v (updateCoord σ v r) := by
  classical
  have hZ : 0 < hcolZ G H β := hcolZ_pos hΩ β
  have hupd_eq : ∀ s : Fin q, updateCoord (updateCoord σ v r) v s = updateCoord σ v s :=
    fun s ↦ updateCoord_idem σ v r s
  have hcount : ∀ s : Fin q,
      (∑ i : Fin q, β i * (colorCount (updateCoord σ v s) i : ℝ)) =
        (∑ u ∈ Finset.univ.erase v, β (σ u)) + β s := fun s ↦ by
    rw [sum_mul_colorCount, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), updateCoord_same,
      add_comm]
    congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [updateCoord_of_ne (Finset.mem_erase.mp hu).1]
  let C : ℝ := Real.exp (∑ u ∈ Finset.univ.erase v, β (σ u)) / hcolZ G H β
  have hC : 0 < C := div_pos (Real.exp_pos _) hZ
  have hterm : ∀ s : Fin q,
      (hcolPMF G H hΩ β (updateCoord σ v s)).toReal =
        C * (Real.exp (β s) * recolorInd G H σ v s) := fun s ↦ by
    by_cases hs : CanRecolor G H σ v s
    · rw [hcolPMF_apply_of_isHColoring hΩ β hs, recolorInd_of_canRecolor hs, mul_one,
        ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le), hcount s, Real.exp_add]
      dsimp only [C]; ring
    · rw [hcolPMF_apply_of_not_isHColoring hΩ β hs, recolorInd_of_not_canRecolor hs]
      simp
  rw [siteCondProb_def]
  simp_rw [hupd_eq, hterm]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hC.ne', hcolLocalProb_def]

/-- Embedding of reduced $(q - 1)$-dimensional parameter vector `θ : Fin (q - 1) → ℝ` into
`Fin q → ℝ` by appending $\beta_q = 0$. -/
def embedReducedParam (θ : Fin (q - 1) → ℝ) : Fin q → ℝ :=
  fun s ↦ if h : s.1 < q - 1 then θ ⟨s.1, h⟩ else 0

theorem embedReducedParam_def (θ : Fin (q - 1) → ℝ) (s : Fin q) :
    embedReducedParam θ s = if h : s.1 < q - 1 then θ ⟨s.1, h⟩ else 0 := by rfl

@[simp]
theorem embedReducedParam_castLE (θ : Fin (q - 1) → ℝ) (r : Fin (q - 1)) :
    embedReducedParam θ ⟨r.1, by omega⟩ = θ r := by
  simp [embedReducedParam, r.2]

@[simp]
theorem embedReducedParam_last {hq : 1 ≤ q} (θ : Fin (q - 1) → ℝ) :
    embedReducedParam θ ⟨q - 1, by omega⟩ = 0 := by
  simp [embedReducedParam]

theorem embedReducedParam_restrict_eq {hq : 1 ≤ q} {β : Fin q → ℝ}
    (hβq : β ⟨q - 1, by omega⟩ = 0) :
    embedReducedParam (fun r : Fin (q - 1) ↦ β ⟨r.1, by omega⟩) = β := by
  ext s
  by_cases hs : s.1 < q - 1
  · simp [embedReducedParam, hs]
  · have hseq : s = ⟨q - 1, by omega⟩ := by
      ext
      exact Nat.le_antisymm (Nat.le_sub_one_of_lt s.2) (Nat.not_lt.mp hs)
    rw [hseq, embedReducedParam_last (hq := hq), hβq]

/-- Negative log-pseudo-likelihood $\phi(\bm\beta; \sigma) = -\sum_{v \in V} \log
\theta_\sigma(v, \sigma_v)$ for the $H$-coloring model. -/
noncomputable def hcolNPL [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q))
    (β : Fin q → ℝ) (σ : V → Fin q) : ℝ :=
  -∑ v : V, Real.log (hcolLocalProb G H β σ v (σ v))

theorem hcolNPL_def [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q)) (β : Fin q → ℝ)
    (σ : V → Fin q) :
    hcolNPL G H β σ = -∑ v : V, Real.log (hcolLocalProb G H β σ v (σ v)) := by rfl

/-- On any valid $H$-coloring `σ`, the general MPL objective `mplObjective (hcolPMF G H hΩ) β σ`
equals `hcolNPL G H β σ`. -/
theorem mplObjective_hcolPMF_eq_hcolNPL [Fintype V] {G : SimpleGraph V} {H : Digraph (Fin q)}
    (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ) {σ : V → Fin q} (hσ : IsHColoring G H σ) :
    mplObjective (hcolPMF G H hΩ) β σ = hcolNPL G H β σ := by
  have hP_ne : hcolPMF G H hΩ β σ ≠ 0 := by
    rw [hcolPMF_apply_of_isHColoring hΩ β hσ]
    exact (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) (hcolZ_pos hΩ β))).ne'
  rw [mplObjective_eq_neg_sum_log hP_ne, hcolNPL_def]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [hcolLocalProb_eq_siteCondProb hΩ β σ v (σ v), updateCoord_self]

/-- Reduced parameter box $\{\bm\beta \in [-B, B]^q : \beta_q = 0\}$ for $H$-coloring MPL
estimation. -/
def hcolParamBox (q : ℕ) (B : ℝ) : Set (Fin q → ℝ) :=
  {β : Fin q → ℝ | (∀ i : Fin q, β i ∈ Set.Icc (-B) B) ∧ ∀ hq : 1 ≤ q, β ⟨q - 1, by omega⟩ = 0}

@[simp]
theorem mem_hcolParamBox_iff {q : ℕ} {B : ℝ} {β : Fin q → ℝ} :
    β ∈ hcolParamBox q B ↔
      (∀ i : Fin q, β i ∈ Set.Icc (-B) B) ∧ ∀ hq : 1 ≤ q, β ⟨q - 1, by omega⟩ = 0 := Iff.rfl

private lemma continuous_hcolNPL_of_isHColoring [Fintype V] {G : SimpleGraph V}
    {H : Digraph (Fin q)} {σ : V → Fin q} (hσ : IsHColoring G H σ) :
    Continuous fun β : Fin q → ℝ ↦ hcolNPL G H β σ := by
  unfold hcolNPL
  refine Continuous.neg (continuous_sum_finset' Finset.univ fun v _ ↦ ?_)
  have hself : CanRecolor G H σ v (σ v) := canRecolor_self hσ v
  have hden_pos : ∀ β : Fin q → ℝ, 0 < ∑ s : Fin q, Real.exp (β s) * recolorInd G H σ v s := by
    intro β
    have hle := Finset.single_le_sum (f := fun s : Fin q ↦ Real.exp (β s) * recolorInd G H σ v s)
      (fun s _ ↦ mul_nonneg (Real.exp_pos _).le (recolorInd_nonneg G H σ v s))
      (Finset.mem_univ (σ v))
    rw [recolorInd_of_canRecolor hself, mul_one] at hle
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  have hpos : ∀ β : Fin q → ℝ, 0 < hcolLocalProb G H β σ v (σ v) := fun β ↦ by
    rw [hcolLocalProb_def, recolorInd_of_canRecolor hself, mul_one]
    exact div_pos (Real.exp_pos _) (hden_pos β)
  refine Continuous.log ?_ fun β ↦ (hpos β).ne'
  refine Continuous.div ?_ ?_ fun β ↦ (hden_pos β).ne'
  · exact (Real.continuous_exp.comp (continuous_apply (σ v))).mul continuous_const
  · exact continuous_sum_finset' Finset.univ fun s _ ↦
      (Real.continuous_exp.comp (continuous_apply s)).mul continuous_const

private lemma isCompact_hcolParamBox (q : ℕ) (B : ℝ) : IsCompact (hcolParamBox q B) := by
  have heq : hcolParamBox q B =
      (Set.pi Set.univ fun _ : Fin q ↦ Set.Icc (-B) B) ∩
        ⋂ hq : 1 ≤ q, {β : Fin q → ℝ | β ⟨q - 1, by omega⟩ = 0} := by
    ext β
    simp only [hcolParamBox, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Icc, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [heq]
  refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right ?_
  exact isClosed_iInter fun _ ↦ isClosed_eq (continuous_apply _) continuous_const

private lemma exists_hcolMPLEstimator [Fintype V] (B : ℝ) (G : SimpleGraph V)
    (H : Digraph (Fin q)) (σ : V → Fin q) :
    ∃ βHat : Fin q → ℝ, (0 ≤ B → IsHColoring G H σ →
      βHat ∈ hcolParamBox q B ∧ ∀ β ∈ hcolParamBox q B, hcolNPL G H βHat σ ≤ hcolNPL G H β σ) := by
  by_cases h : 0 ≤ B ∧ IsHColoring G H σ
  · rcases h with ⟨hB, hσ⟩
    have h0 : (0 : Fin q → ℝ) ∈ hcolParamBox q B :=
      ⟨fun _ ↦ ⟨by simp; linarith, by simp; linarith⟩, fun _ ↦ rfl⟩
    rcases (isCompact_hcolParamBox q B).exists_isMinOn ⟨0, h0⟩
      (continuous_hcolNPL_of_isHColoring hσ).continuousOn with ⟨βHat, hmem, hmin⟩
    exact ⟨βHat, fun _ _ ↦ ⟨hmem, fun β hβ ↦ hmin hβ⟩⟩
  · exact ⟨0, fun hB hσ ↦ absurd ⟨hB, hσ⟩ h⟩

/-- Constrained Maximum Pseudo-Likelihood estimator $\widehat{\bm\beta}_\sigma \in [-B, B]^q$ (with
$\widehat{\beta}_{\sigma, q} = 0$) minimizing `hcolNPL G H · σ` over `hcolParamBox q B`. -/
noncomputable def hcolMPLEstimator [Fintype V] (B : ℝ) (G : SimpleGraph V) (H : Digraph (Fin q))
    (σ : V → Fin q) : Fin q → ℝ :=
  (exists_hcolMPLEstimator B G H σ).choose

theorem hcolMPLEstimator_mem_paramBox [Fintype V] {B : ℝ} (hB : 0 ≤ B) {G : SimpleGraph V}
    {H : Digraph (Fin q)} {σ : V → Fin q} (hσ : IsHColoring G H σ) :
    hcolMPLEstimator B G H σ ∈ hcolParamBox q B :=
  ((exists_hcolMPLEstimator B G H σ).choose_spec hB hσ).1

theorem hcolNPL_hcolMPLEstimator_le [Fintype V] {B : ℝ} (hB : 0 ≤ B) {G : SimpleGraph V}
    {H : Digraph (Fin q)} {σ : V → Fin q} (hσ : IsHColoring G H σ) {β : Fin q → ℝ}
    (hβ : β ∈ hcolParamBox q B) :
    hcolNPL G H (hcolMPLEstimator B G H σ) σ ≤ hcolNPL G H β σ :=
  ((exists_hcolMPLEstimator B G H σ).choose_spec hB hσ).2 β hβ

/-- On every valid $H$-coloring `σ`, `hcolMPLEstimator B G H σ` is a constrained MPL estimate of
`hcolPMF G H hΩ` on `hcolParamBox q B`. -/
theorem isMPLEstimate_hcolMPLEstimator [Fintype V] {B : ℝ} (hB : 0 ≤ B) {G : SimpleGraph V}
    {H : Digraph (Fin q)} (hΩ : ∃ σ, IsHColoring G H σ) {σ : V → Fin q}
    (hσ : IsHColoring G H σ) :
    IsMPLEstimate (hcolPMF G H hΩ) (hcolParamBox q B) σ (hcolMPLEstimator B G H σ) := by
  rw [isMPLEstimate_iff]
  refine ⟨hcolMPLEstimator_mem_paramBox hB hσ, fun β hβ ↦ ?_⟩
  rw [mplObjective_hcolPMF_eq_hcolNPL hΩ _ hσ, mplObjective_hcolPMF_eq_hcolNPL hΩ _ hσ]
  exact hcolNPL_hcolMPLEstimator_le hB hσ hβ

/-- Reduced $(q - 1)$-dimensional gradient $\phi_1(\bm\beta; \sigma) \in \mathbb{R}^{q - 1}$ of
`hcolNPL` with respect to $(\beta_1, \dots, \beta_{q-1})$. -/
noncomputable def hcolNPLGrad [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q))
    (β : Fin q → ℝ) (σ : V → Fin q) : Fin (q - 1) → ℝ :=
  fun r ↦ (∑ v : V, hcolLocalProb G H β σ v ⟨r.1, by omega⟩) -
    (colorCount σ ⟨r.1, by omega⟩ : ℝ)

@[simp]
theorem hcolNPLGrad_apply [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q)) (β : Fin q → ℝ)
    (σ : V → Fin q) (r : Fin (q - 1)) :
    hcolNPLGrad G H β σ r = (∑ v : V, hcolLocalProb G H β σ v ⟨r.1, by omega⟩) -
      (colorCount σ ⟨r.1, by omega⟩ : ℝ) := by rfl

/-- Single-vertex $(q - 1) \times (q - 1)$ covariance block $\mathrm{diag}(O_\sigma(v)) -
O_\sigma(v) O_\sigma(v)^\top$. -/
noncomputable def hcolSiteHess (G : SimpleGraph V) (H : Digraph (Fin q)) (β : Fin q → ℝ)
    (σ : V → Fin q) (v : V) : Matrix (Fin (q - 1)) (Fin (q - 1)) ℝ :=
  fun r s ↦
    (if r = s then hcolLocalProb G H β σ v ⟨r.1, by omega⟩ else 0) -
      hcolLocalProb G H β σ v ⟨r.1, by omega⟩ * hcolLocalProb G H β σ v ⟨s.1, by omega⟩

@[simp]
theorem hcolSiteHess_apply (G : SimpleGraph V) (H : Digraph (Fin q)) (β : Fin q → ℝ)
    (σ : V → Fin q) (v : V) (r s : Fin (q - 1)) :
    hcolSiteHess G H β σ v r s =
      (if r = s then hcolLocalProb G H β σ v ⟨r.1, by omega⟩ else 0) -
        hcolLocalProb G H β σ v ⟨r.1, by omega⟩ * hcolLocalProb G H β σ v ⟨s.1, by omega⟩ := by rfl

/-- Reduced $(q - 1) \times (q - 1)$ Hessian $\phi_2(\bm\beta; \sigma) = \sum_{v \in V}
(\mathrm{diag}(O_\sigma(v)) - O_\sigma(v) O_\sigma(v)^\top)$. -/
noncomputable def hcolNPLHess [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q))
    (β : Fin q → ℝ) (σ : V → Fin q) : Matrix (Fin (q - 1)) (Fin (q - 1)) ℝ :=
  ∑ v : V, hcolSiteHess G H β σ v

theorem hcolNPLHess_def [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q)) (β : Fin q → ℝ)
    (σ : V → Fin q) :
    hcolNPLHess G H β σ = ∑ v : V, hcolSiteHess G H β σ v := by rfl

@[simp]
theorem hcolNPLHess_apply [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q)) (β : Fin q → ℝ)
    (σ : V → Fin q) (r s : Fin (q - 1)) :
    hcolNPLHess G H β σ r s = ∑ v : V, hcolSiteHess G H β σ v r s := by
  simp [hcolNPLHess, Matrix.sum_apply]

/-- Neighborhood-consistency predicate: configuration `τ` induces a well-defined conditional
marginal at `v` under $\Pr_{G, H, \bm\beta}$ when its restriction to $\mathcal{N}_G(v)$ extends to
at least one valid $H$-coloring of `G`. -/
def IsNhdConsistent (G : SimpleGraph V) (H : Digraph (Fin q)) (v : V) (τ : V → Fin q) : Prop :=
  ∃ σ : V → Fin q, IsHColoring G H σ ∧ ∀ u : V, G.Adj v u → σ u = τ u

@[simp]
theorem isNhdConsistent_iff {G : SimpleGraph V} {H : Digraph (Fin q)} {v : V} {τ : V → Fin q} :
    IsNhdConsistent G H v τ ↔
      ∃ σ : V → Fin q, IsHColoring G H σ ∧ ∀ u : V, G.Adj v u → σ u = τ u := Iff.rfl

/-- Conditional marginal distribution $\pi_v(\cdot \mid \tau(\mathcal{N}_G(v)))$ on `Fin q` under
`hcolMeasure G H hΩ β`. -/
noncomputable def hcolNhdCondMarginal [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q))
    (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ) (v : V) (τ : V → Fin q) : Measure (Fin q) :=
  ((hcolMeasure G H hΩ β)[|{σ : V → Fin q | ∀ u : V, G.Adj v u → σ u = τ u}]).map (fun σ ↦ σ v)

theorem hcolNhdCondMarginal_def [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q))
    (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ) (v : V) (τ : V → Fin q) :
    hcolNhdCondMarginal G H hΩ β v τ =
      ((hcolMeasure G H hΩ β)[|{σ : V → Fin q | ∀ u : V, G.Adj v u → σ u = τ u}]).map
        (fun σ ↦ σ v) := by rfl

/-- Finite set $S_w \subseteq T_w$ of single-coordinate-differing pairs $(\tau, \tau_w)$ whose
neighborhood restrictions around `v` are both consistent. -/
noncomputable def dobrushinPairFinset [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q))
    (v w : V) : Finset ((V → Fin q) × (V → Fin q)) :=
  let _ : DecidableEq V := Classical.decEq V
  @Finset.filter _ (fun p : (V → Fin q) × (V → Fin q) ↦
    (∀ z : V, z ≠ w → p.1 z = p.2 z) ∧
      IsNhdConsistent G H v p.1 ∧ IsNhdConsistent G H v p.2)
    (Classical.decPred _) Finset.univ

@[simp]
theorem mem_dobrushinPairFinset [Fintype V] {G : SimpleGraph V} {H : Digraph (Fin q)}
    {v w : V} {p : (V → Fin q) × (V → Fin q)} :
    p ∈ dobrushinPairFinset G H v w ↔
      (∀ z : V, z ≠ w → p.1 z = p.2 z) ∧
        IsNhdConsistent G H v p.1 ∧ IsNhdConsistent G H v p.2 := by
  let _ : DecidableEq V := Classical.decEq V
  exact (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ p).trans
    (and_iff_right (Finset.mem_univ p))

theorem dobrushinPairFinset_nonempty [Fintype V] {G : SimpleGraph V} {H : Digraph (Fin q)}
    (hΩ : ∃ σ, IsHColoring G H σ) (v w : V) : (dobrushinPairFinset G H v w).Nonempty := by
  rcases hΩ with ⟨σ₀, hσ₀⟩
  refine ⟨(σ₀, σ₀), mem_dobrushinPairFinset.mpr ?_⟩
  exact ⟨fun _ _ ↦ rfl, ⟨σ₀, hσ₀, fun _ _ ↦ rfl⟩, ⟨σ₀, hσ₀, fun _ _ ↦ rfl⟩⟩

/-- Dobrushin influence entry
$R_{v w} = \max_{(\tau, \tau_w) \in S_w} \|\pi_v(\cdot \mid \tau(\mathcal{N}(v))) -
\pi_v(\cdot \mid \tau_w(\mathcal{N}(v)))\|_{\mathrm{TV}}$. -/
noncomputable def dobrushinInfluence [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q))
    (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ) (v w : V) : ℝ :=
  (dobrushinPairFinset G H v w).sup' (dobrushinPairFinset_nonempty hΩ v w) fun p ↦
    probTvDist (hcolNhdCondMarginal G H hΩ β v p.1) (hcolNhdCondMarginal G H hΩ β v p.2)

theorem dobrushinInfluence_def [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q))
    (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ) (v w : V) :
    dobrushinInfluence G H hΩ β v w =
      (dobrushinPairFinset G H v w).sup' (dobrushinPairFinset_nonempty hΩ v w) fun p ↦
        probTvDist (hcolNhdCondMarginal G H hΩ β v p.1) (hcolNhdCondMarginal G H hΩ β v p.2) := by
  rfl

/-- Dobrushin's uniqueness condition $\max_{v \in V} \sum_{w \in \mathcal{N}_G(v)} R_{v w} < 1$. -/
def SatisfiesDobrushinHCol [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Digraph (Fin q)) (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ) : Prop :=
  ∀ v : V, (∑ w ∈ G.neighborFinset v, dobrushinInfluence G H hΩ β v w) < 1

@[simp]
theorem satisfiesDobrushinHCol_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : Digraph (Fin q)} {hΩ : ∃ σ, IsHColoring G H σ} {β : Fin q → ℝ} :
    SatisfiesDobrushinHCol G H hΩ β ↔
      ∀ v : V, (∑ w ∈ G.neighborFinset v, dobrushinInfluence G H hΩ β v w) < 1 := Iff.rfl

/-- Dobrushin–Shlosman's uniqueness condition $\max_{v \in V} \sum_{w \in V} R_{w v} < 1$. -/
def SatisfiesDobrushinShlosmanHCol [Fintype V] (G : SimpleGraph V) (H : Digraph (Fin q))
    (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ) : Prop :=
  ∀ v : V, (∑ w : V, dobrushinInfluence G H hΩ β w v) < 1

@[simp]
theorem satisfiesDobrushinShlosmanHCol_iff [Fintype V] {G : SimpleGraph V} {H : Digraph (Fin q)}
    {hΩ : ∃ σ, IsHColoring G H σ} {β : Fin q → ℝ} :
    SatisfiesDobrushinShlosmanHCol G H hΩ β ↔
      ∀ v : V, (∑ w : V, dobrushinInfluence G H hΩ β w v) < 1 := Iff.rfl

/-- Average vertex degree $\frac{1}{|V|} \sum_{v \in V} \deg_G(v)$ of a finite graph `G`. -/
noncomputable def avgDegree [Fintype V] (G : SimpleGraph V) : ℝ :=
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)

theorem avgDegree_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    avgDegree G = (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) := by
  unfold avgDegree
  refine congrArg (· / (Fintype.card V : ℝ)) (Finset.sum_congr rfl fun v _ ↦ ?_)
  exact congrArg Nat.cast (congrArg (@SimpleGraph.degree V G v) (Subsingleton.elim _ _))

/-- Average-degree & Rainbow Condition on a sequence of finite graphs `(G n)` for constraint graph
`H` and parameter `β`. -/
def SatisfiesRainbowSeq {W : ℕ → Type*} [∀ n, Fintype (W n)] (G : ∀ n, SimpleGraph (W n))
    (H : Digraph (Fin q)) (hΩ : ∀ n, ∃ σ, IsHColoring (G n) H σ) (β : Fin q → ℝ) : Prop :=
  (∃ D : ℝ, ∀ n : ℕ, avgDegree (G n) ≤ D) ∧
    ∀ r : Fin q, r.1 < q - 1 →
      Tendsto
        (fun ε : ℝ ↦ liminf
          (fun n : ℕ ↦ (hcolMeasure (G n) H (hΩ n) β).real
            {σ : W n → Fin q | ε * (Fintype.card (W n) : ℝ) <
              (oneRainbowCount (G n) H σ r : ℝ)})
          atTop)
        (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ))

@[simp]
theorem satisfiesRainbowSeq_iff {W : ℕ → Type*} [∀ n, Fintype (W n)]
    {G : ∀ n, SimpleGraph (W n)} {H : Digraph (Fin q)}
    {hΩ : ∀ n, ∃ σ, IsHColoring (G n) H σ} {β : Fin q → ℝ} :
    SatisfiesRainbowSeq G H hΩ β ↔
      (∃ D : ℝ, ∀ n : ℕ, avgDegree (G n) ≤ D) ∧
        ∀ r : Fin q, r.1 < q - 1 →
          Tendsto
            (fun ε : ℝ ↦ liminf
              (fun n : ℕ ↦ (hcolMeasure (G n) H (hΩ n) β).real
                {σ : W n → Fin q | ε * (Fintype.card (W n) : ℝ) <
                  (oneRainbowCount (G n) H σ r : ℝ)})
              atTop)
            (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := Iff.rfl

/-- 2-Rainbow Condition: constraint graph `H` with parameter `βStar` satisfies the 2-Rainbow
Condition with constant `δ > 0` on max-degree `d` graphs if as the vertex count $n$ grows,
$\Pr_{G, H, \bm\beta^\star}[u_{r q}(\sigma) \ge \delta n \;\forall r \in [q - 1]] = 1 - o(1)$
uniformly across all $n$-vertex max-degree-`d` $H$-colorable graphs. -/
def SatisfiesTwoRainbow (H : Digraph (Fin q)) (hq : 2 ≤ q) (d : ℕ) (βStar : Fin q → ℝ)
    (δ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ ⦃n : ℕ⦄, N₀ ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hΩ : ∃ σ, IsHColoring G H σ),
      G.maxDegree ≤ d →
        1 - η ≤ (hcolMeasure G H hΩ βStar).real
          {σ : Fin n → Fin q | ∀ r : Fin (q - 1),
            δ * (n : ℝ) ≤
              (twoRainbowCount G H σ ⟨r.1, by omega⟩ ⟨q - 1, by omega⟩ : ℝ)}

@[simp]
theorem satisfiesTwoRainbow_iff {H : Digraph (Fin q)} {hq : 2 ≤ q} {d : ℕ}
    {βStar : Fin q → ℝ} {δ : ℝ} :
    SatisfiesTwoRainbow H hq d βStar δ ↔
      ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ ⦃n : ℕ⦄, N₀ ≤ n →
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hΩ : ∃ σ, IsHColoring G H σ),
          G.maxDegree ≤ d →
            1 - η ≤ (hcolMeasure G H hΩ βStar).real
              {σ : Fin n → Fin q | ∀ r : Fin (q - 1),
                δ * (n : ℝ) ≤
                  (twoRainbowCount G H σ ⟨r.1, by omega⟩ ⟨q - 1, by omega⟩ : ℝ)} := Iff.rfl

/-- Permissive constraint graph: `H` has an unconstrained color `j` adjacent in `H` to every color
in `Fin q` (including `j` itself). -/
def HasUnconstrainedColor (H : Digraph (Fin q)) : Prop :=
  ∃ j : Fin q, ∀ s : Fin q, H.Adj j s ∧ H.Adj s j

@[simp]
theorem hasUnconstrainedColor_iff {H : Digraph (Fin q)} :
    HasUnconstrainedColor H ↔ ∃ j : Fin q, ∀ s : Fin q, H.Adj j s ∧ H.Adj s j := Iff.rfl

end HColoring

end Papers.arxiv_2311_03332
