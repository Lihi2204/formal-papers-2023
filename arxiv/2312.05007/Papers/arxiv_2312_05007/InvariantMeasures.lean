module

/- Source paper attribution (adapted work):
   Adapted from: Nataliya Mazurenko, Khrystyna Sukhorukova, Mykhailo Zarichnyi,
   "Invariant idempotent *-measures", arXiv:2312.05007 (2023-12-08),
   https://arxiv.org/abs/2312.05007. Copyright (c) 2023 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import Papers.arxiv_2312_05007.Preliminaries

/-!
# Invariant Idempotent *-Measures for Iterated Function Systems

Formalization of Section 3 (`Iterated Function Systems`) of Nataliya Mazurenko,
Khrystyna Sukhorukova, and Mykhailo Zarichnyi, *Invariant idempotent *-measures*
(`arXiv:2312.05007`, `main.tex`, lines 212–266), together with
non-degenerate invariant measure and attractor witnesses on the unit interval.

## Main declarations

- **Contractions and iterated function systems**:
  - `MeasureTheory.IsContraction`, `MeasureTheory.isContraction_def`,
    `MeasureTheory.isContraction_iff`, `MeasureTheory.IsContraction.lipschitzWith`,
    `MeasureTheory.IsContraction.continuous`,
    `MeasureTheory.isContraction_iff_exists_contractingWith`,
    `MeasureTheory.exists_common_contraction_const`,
    `MeasureTheory.isHyperbolicIFS_of_isContraction`: metric contractions, connection to
    `ContractingWith` and `Dynamics.IsHyperbolicIFS`, and common positive contraction constants for
    finite families.
- **IFS operators $\Psi$ and $\Psi^\ast$**:
  - `MeasureTheory.finset_univ_nonempty_of_sup_eq_one`, `MeasureTheory.ifsPsi`,
    `MeasureTheory.ifsPsi_def`, `MeasureTheory.coe_ifsPsi`, `MeasureTheory.mem_ifsPsi_iff`,
    `MeasureTheory.ifsPsi_mono`, `MeasureTheory.continuous_ifsPsi`: the IFS Markov-type operator
    $\Psi$ on `MeasureTheory.SaturatedHyperspace X`.
  - `MeasureTheory.ifsPsiMeasure`, `MeasureTheory.ifsPsiMeasure_apply`,
    `MeasureTheory.toIdempotentStarMeasure_ifsPsi`,
    `MeasureTheory.toSaturatedHyperspace_ifsPsiMeasure`: the dual operator $\Psi^\ast$ on
    `MeasureTheory.IdempotentStarMeasure T hT X` and its intertwining with
    `MeasureTheory.SaturatedHyperspace.toIdempotentStarMeasure` and
    `MeasureTheory.IdempotentStarMeasure.toSaturatedHyperspace`.
- **Forward-invariant saturated hyperspaces**:
  - `MeasureTheory.saturatedOfSubset`, `MeasureTheory.coe_saturatedOfSubset`,
    `MeasureTheory.mem_saturatedOfSubset_iff`, `MeasureTheory.ifsPsi_saturatedOfSubset_le`,
    `MeasureTheory.exists_ifsPsi_subset_of_fintype`, `MeasureTheory.exists_ifsPsi_subset`:
    construction of a saturated hyperspace satisfying $\Psi(A) \subseteq A$ from Hutchinson's
    compact attractor.
- **Iterated expansion, Hausdorff contraction estimate, and fixed-point theorems**:
  - `MeasureTheory.iterate_ifsPsi_antitone`, `MeasureTheory.iInterIterateIfsPsi`,
    `MeasureTheory.coe_iInterIterateIfsPsi`, `MeasureTheory.mem_iInterIterateIfsPsi_iff`,
    `MeasureTheory.ifsPsi_iInterIterateIfsPsi`: existence of an invariant saturated hyperspace
    via descending intersection.
  - `MeasureTheory.wordWeight`, `MeasureTheory.wordMap`, `MeasureTheory.sup_wordWeight_eq_one`,
    `MeasureTheory.wordMap_lipschitzWith`, `MeasureTheory.iterate_ifsPsi_eq`,
    `MeasureTheory.coe_iterate_ifsPsi`,
    `MeasureTheory.hausdorffDist_iterate_ifsPsi_le`: $m$-fold expansion of $\Psi^m$ over
    words of length $m$ and geometric Hausdorff bound $d_H(\Psi^m(A), \Psi^m(A')) \le
    c^m \mathrm{diam}(X)$.
  - `MeasureTheory.existsUnique_invariant_saturatedHyperspace_of_fintype`,
    `MeasureTheory.existsUnique_invariant_saturatedHyperspace`,
    `MeasureTheory.tendsto_iterate_ifsPsi_invariant`,
    `MeasureTheory.existsUnique_invariant_idempotentStarMeasure_of_fintype`,
    `MeasureTheory.existsUnique_invariant_idempotentStarMeasure`,
    `MeasureTheory.tendsto_iterate_ifsPsiMeasure_invariant`: existence, uniqueness, and
    iterate convergence for invariant saturated hyperspaces and invariant idempotent
    $\ast$-measures.
- **Intended-domain Cantor IFS witnesses**:
  - `MeasureTheory.cantorIFS`, `MeasureTheory.cantorWeights`,
    `MeasureTheory.isContraction_cantorIFS`, `MeasureTheory.sup_cantorWeights_eq_one`,
    `MeasureTheory.cantorIFS_invariant_witnesses`,
    `MeasureTheory.cantorIFS_attractor_nondegenerate`,
    `MeasureTheory.cantorIFS_measure_nondegenerate`: concrete non-degenerate invariant
    $\ast$-measures and attractors for `TNorm.product`, `TNorm.lukasiewicz`, and `TNorm.godel`.

## Source correspondence

From `main.tex` (`arXiv:2312.05007`, Section 3, lines 212–266):

- Contractions (line 216): `MeasureTheory.IsContraction`, `MeasureTheory.isContraction_def`,
  `MeasureTheory.isContraction_iff`, `MeasureTheory.IsContraction.lipschitzWith`,
  `MeasureTheory.IsContraction.continuous`,
  `MeasureTheory.isContraction_iff_exists_contractingWith`,
  `MeasureTheory.exists_common_contraction_const`.
- Iterated Function System operators $\Psi$ and $\Psi^\ast$ (lines 224–232):
  `MeasureTheory.finset_univ_nonempty_of_sup_eq_one`, `MeasureTheory.ifsPsi`,
  `MeasureTheory.coe_ifsPsi`, `MeasureTheory.mem_ifsPsi_iff`, `MeasureTheory.ifsPsi_mono`,
  `MeasureTheory.continuous_ifsPsi`, `MeasureTheory.ifsPsiMeasure`,
  `MeasureTheory.ifsPsiMeasure_apply`, `MeasureTheory.toIdempotentStarMeasure_ifsPsi`,
  `MeasureTheory.toSaturatedHyperspace_ifsPsiMeasure`.
- Lemma (`\label{subset}`, lines 235–242): `MeasureTheory.saturatedOfSubset`,
  `MeasureTheory.coe_saturatedOfSubset`, `MeasureTheory.mem_saturatedOfSubset_iff`,
  `MeasureTheory.ifsPsi_saturatedOfSubset_le`, `MeasureTheory.exists_ifsPsi_subset_of_fintype`,
  `MeasureTheory.exists_ifsPsi_subset`.
- Existence, iterated expansion, contraction estimate, and uniqueness theorem (lines 247–266):
  `MeasureTheory.iterate_ifsPsi_antitone`, `MeasureTheory.iInterIterateIfsPsi`,
  `MeasureTheory.ifsPsi_iInterIterateIfsPsi`, `MeasureTheory.wordWeight`,
  `MeasureTheory.wordMap`, `MeasureTheory.sup_wordWeight_eq_one`,
  `MeasureTheory.wordMap_lipschitzWith`, `MeasureTheory.iterate_ifsPsi_eq`,
  `MeasureTheory.hausdorffDist_iterate_ifsPsi_le`,
  `MeasureTheory.existsUnique_invariant_saturatedHyperspace_of_fintype`,
  `MeasureTheory.existsUnique_invariant_saturatedHyperspace`,
  `MeasureTheory.tendsto_iterate_ifsPsi_invariant`,
  `MeasureTheory.existsUnique_invariant_idempotentStarMeasure_of_fintype`,
  `MeasureTheory.existsUnique_invariant_idempotentStarMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter TopologicalSpace Topology unitInterval PaperLib.MeasureTheory
open scoped NNReal

namespace MeasureTheory

section Contractions

/-- A self-map $f : X \to X$ on a metric space is a contraction if there exists
$c \in [0, 1)$ such that $\mathrm{dist}(f(x), f(y)) \le c\, \mathrm{dist}(x, y)$ for all
$x, y \in X$. -/
def IsContraction {X : Type*} [MetricSpace X] (f : X → X) : Prop :=
  ∃ c ∈ Set.Ico (0 : ℝ) 1, ∀ x y : X, dist (f x) (f y) ≤ c * dist x y

/-- Definitional unfolding of `MeasureTheory.IsContraction`. -/
lemma isContraction_def {X : Type*} [MetricSpace X] (f : X → X) :
    IsContraction f =
      (∃ c ∈ Set.Ico (0 : ℝ) 1, ∀ x y : X, dist (f x) (f y) ≤ c * dist x y) :=
  rfl

/-- Characterization of `MeasureTheory.IsContraction`. -/
@[simp, grind =]
lemma isContraction_iff {X : Type*} [MetricSpace X] {f : X → X} :
    IsContraction f ↔ ∃ c ∈ Set.Ico (0 : ℝ) 1, ∀ x y : X, dist (f x) (f y) ≤ c * dist x y :=
  Iff.rfl

/-- Every contraction is Lipschitz for some nonnegative constant $K < 1$. -/
lemma IsContraction.lipschitzWith {X : Type*} [MetricSpace X] {f : X → X}
    (hf : IsContraction f) : ∃ K : ℝ≥0, K < 1 ∧ LipschitzWith K f := by
  rcases hf with ⟨c, ⟨hc0, hc1⟩, hdist⟩
  exact ⟨⟨c, hc0⟩, Subtype.mk_lt_mk.mpr hc1, LipschitzWith.of_dist_le_mul hdist⟩

/-- Every contraction on a metric space is continuous. -/
@[fun_prop]
lemma IsContraction.continuous {X : Type*} [MetricSpace X] {f : X → X}
    (hf : IsContraction f) : Continuous f := by
  obtain ⟨_, _, hK⟩ := hf.lipschitzWith
  exact hK.continuous

/-- Equivalence between `MeasureTheory.IsContraction` and existence of a `ContractingWith`
factor $K \in \mathbb{R}_{\ge 0}$. -/
theorem isContraction_iff_exists_contractingWith {X : Type*} [MetricSpace X] (f : X → X) :
    IsContraction f ↔ ∃ K : ℝ≥0, ContractingWith K f := by
  constructor
  · intro hf
    obtain ⟨K, hK1, hK2⟩ := hf.lipschitzWith
    exact ⟨K, hK1, hK2⟩
  · rintro ⟨K, hK1, hK2⟩
    exact ⟨(K : ℝ), ⟨K.2, NNReal.coe_lt_one.mpr hK1⟩, hK2.dist_le_mul⟩

/-- A finite nonempty family of contractions admits a common strictly positive contraction
constant $c \in (0, 1)$. -/
theorem exists_common_contraction_const {X ι : Type*} [MetricSpace X] [Finite ι] [Nonempty ι]
    {f : ι → X → X} (hf : ∀ i, IsContraction (f i)) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ i x y, dist (f i x) (f i y) ≤ c * dist x y := by
  cases nonempty_fintype ι
  choose r hr hdist using hf
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty r
  let c : ℝ := max (1 / 2) M
  refine ⟨c, ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩, ?_⟩
  · refine max_lt (by norm_num) ?_
    rw [Finset.sup'_lt_iff Finset.univ_nonempty]
    exact fun i _ ↦ (hr i).2
  · intro i x y
    have hri : r i ≤ c := (Finset.le_sup' r (Finset.mem_univ i)).trans (le_max_right _ _)
    exact (hdist i x y).trans (mul_le_mul_of_nonneg_right hri dist_nonneg)

/-- Any finite nonempty family of contractions forms a hyperbolic iterated function system in the
sense of `Dynamics.IsHyperbolicIFS`. -/
theorem isHyperbolicIFS_of_isContraction {X ι : Type*} [MetricSpace X] [Finite ι] [Nonempty ι]
    {f : ι → X → X} (hf : ∀ i, IsContraction (f i)) :
    Dynamics.IsHyperbolicIFS f := by
  obtain ⟨c, ⟨hc0, hc1⟩, hdist⟩ := exists_common_contraction_const hf
  exact (Dynamics.isHyperbolicIFSWith_of_dist_le hc0.le hc1 hdist).isHyperbolicIFS

end Contractions

section IfsOperators

/-- If the supremum of a weight family $\lambda : \iota \to [0, 1]$ over `Finset.univ` equals $1$,
then the index type $\iota$ is nonempty (as `Finset.univ.Nonempty`). -/
theorem finset_univ_nonempty_of_sup_eq_one {ι : Type*} [Fintype ι]
    {lam : ι → unitInterval} (hlam : Finset.univ.sup lam = 1) :
    (Finset.univ : Finset ι).Nonempty := by
  rcases (Finset.univ : Finset ι).eq_empty_or_nonempty with hemp | hne
  · exfalso
    rw [hemp, Finset.sup_empty] at hlam
    exact zero_ne_one hlam
  · exact hne

/-- The iterated function system operator $\Psi : \bar{M}(X) \to \bar{M}(X)$ associated with a
continuous t-norm $T$, contraction maps $f_i$, and weights $\lambda_i$ satisfying
$\bigvee_i \lambda_i = 1$, defined by
$\Psi(A) = \bigcup_i \lambda_i \bar{\ast} \bar{M}(f_i)(A)$. -/
def ifsPsi (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1)
    (A : SaturatedHyperspace X) : SaturatedHyperspace X :=
  have : Nonempty ι := let ⟨i, _⟩ := finset_univ_nonempty_of_sup_eq_one hlam; ⟨i⟩
  SaturatedHyperspace.iSupSmulTNorm T hT lam
    ((Finset.univ.sup'_eq_sup Finset.univ_nonempty lam).trans hlam)
    (fun i ↦ A.map ⟨f i, (hf i).continuous⟩)

/-- Definitional unfolding of `MeasureTheory.ifsPsi` under `[Nonempty ι]`. -/
lemma ifsPsi_def (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι] [Nonempty ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1)
    (A : SaturatedHyperspace X) :
    ifsPsi T hT f hf lam hlam A =
      SaturatedHyperspace.iSupSmulTNorm T hT lam
        ((Finset.univ.sup'_eq_sup Finset.univ_nonempty lam).trans hlam)
        (fun i ↦ A.map ⟨f i, (hf i).continuous⟩) :=
  rfl

/-- Underlying set formula for `MeasureTheory.ifsPsi`. -/
@[simp, grind =]
lemma coe_ifsPsi (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1)
    (A : SaturatedHyperspace X) :
    ((ifsPsi T hT f hf lam hlam A : SaturatedHyperspace X) : Set (X × unitInterval)) =
      ⋃ i : ι, (smulTNorm T hT (lam i)
        (A.map ⟨f i, (hf i).continuous⟩).toNonemptyCompacts : Set (X × unitInterval)) := by
  have : Nonempty ι := let ⟨i, _⟩ := finset_univ_nonempty_of_sup_eq_one hlam; ⟨i⟩
  rw [ifsPsi_def, SaturatedHyperspace.coe_iSupSmulTNorm]

/-- Membership characterization for `MeasureTheory.ifsPsi`. -/
@[simp]
lemma mem_ifsPsi_iff (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1)
    (A : SaturatedHyperspace X) {p : X × unitInterval} :
    p ∈ ifsPsi T hT f hf lam hlam A ↔
      ∃ i : ι, p ∈ smulTNorm T hT (lam i) (A.map ⟨f i, (hf i).continuous⟩).toNonemptyCompacts := by
  rw [← SetLike.mem_coe, coe_ifsPsi, Set.mem_iUnion]
  rfl

/-- `MeasureTheory.ifsPsi` is monotone with respect to inclusion on `SaturatedHyperspace X`. -/
lemma ifsPsi_mono (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1) :
    Monotone (ifsPsi T hT f hf lam hlam) := by
  have : Nonempty ι := let ⟨i, _⟩ := finset_univ_nonempty_of_sup_eq_one hlam; ⟨i⟩
  intro A B hAB
  rw [ifsPsi_def, ifsPsi_def]
  exact SaturatedHyperspace.iSupSmulTNorm_mono T hT lam _ fun i ↦
    SaturatedHyperspace.map_mono _ hAB

/-- `MeasureTheory.ifsPsi` is continuous in the Vietoris / Hausdorff topology on
`SaturatedHyperspace X`. -/
@[continuity, fun_prop]
theorem continuous_ifsPsi (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1) :
    Continuous (ifsPsi T hT f hf lam hlam) := by
  have : Nonempty ι := let ⟨i, _⟩ := finset_univ_nonempty_of_sup_eq_one hlam; ⟨i⟩
  have heq : ifsPsi T hT f hf lam hlam =
      fun A ↦ SaturatedHyperspace.iSupSmulTNorm T hT lam
        ((Finset.univ.sup'_eq_sup Finset.univ_nonempty lam).trans hlam)
        (fun i ↦ A.map ⟨f i, (hf i).continuous⟩) :=
    rfl
  rw [heq]
  exact (SaturatedHyperspace.continuous_iSupSmulTNorm T hT lam _).comp
    (continuous_pi fun i ↦ SaturatedHyperspace.continuous_map ⟨f i, (hf i).continuous⟩)

/-- The dual iterated function system operator $\Psi^\ast : M^\ast(X) \to M^\ast(X)$ on
idempotent $\ast$-measures, defined by
$(\Psi^\ast\mu)(\varphi) = \bigvee_{i \in \iota} T(\lambda_i, (M^\ast(f_i)\mu)(\varphi))$. -/
def ifsPsiMeasure (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [Fintype ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1)
    (μ : IdempotentStarMeasure T hT X) : IdempotentStarMeasure T hT X where
  toFun φ :=
    Finset.univ.sup' (finset_univ_nonempty_of_sup_eq_one hlam)
      (fun i ↦ T (lam i) (μ.map ⟨f i, (hf i).continuous⟩ φ))
  map_const' c := by
    have hne : (Finset.univ : Finset ι).Nonempty := finset_univ_nonempty_of_sup_eq_one hlam
    refine le_antisymm (Finset.sup'_le hne _ fun i _ ↦ ?_) ?_
    · rw [IdempotentStarMeasure.map_const]
      exact T.le_right (lam i) c
    · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' hne lam
      have hlam1 : lam i₀ = 1 :=
        hi₀.symm.trans ((Finset.univ.sup'_eq_sup hne lam).trans hlam)
      calc
        c = T (lam i₀) (μ.map ⟨f i₀, (hf i₀).continuous⟩ (ContinuousMap.const X c)) := by
          rw [IdempotentStarMeasure.map_const, hlam1, T.one_left]
        _ ≤ Finset.univ.sup' hne (fun i ↦ T (lam i) (μ.map ⟨f i, (hf i).continuous⟩ _)) :=
          Finset.le_sup' (fun i ↦ T (lam i) (μ.map ⟨f i, (hf i).continuous⟩ _))
            (Finset.mem_univ i₀)
  map_smulCMap' r φ := by
    have hne : (Finset.univ : Finset ι).Nonempty := finset_univ_nonempty_of_sup_eq_one hlam
    have hcomm : ∀ i : ι,
        T (lam i) (μ.map ⟨f i, (hf i).continuous⟩ (T.smulCMap hT r φ)) =
          T r (T (lam i) (μ.map ⟨f i, (hf i).continuous⟩ φ)) := by
      intro i
      rw [IdempotentStarMeasure.map_smulCMap, ← T.assoc, T.comm (lam i) r, T.assoc]
    simp_rw [hcomm]
    exact (Finset.apply_sup'_eq_sup'_comp hne (fun u : unitInterval ↦ T r u)
      (T.mono_right r).map_sup).symm
  map_sup' φ ψ := by
    have hne : (Finset.univ : Finset ι).Nonempty := finset_univ_nonempty_of_sup_eq_one hlam
    refine le_antisymm (Finset.sup'_le hne _ fun i _ ↦ ?_) (sup_le ?_ ?_)
    · rw [IdempotentStarMeasure.map_sup, (T.mono_right (lam i)).map_sup]
      exact sup_le
        (le_sup_of_le_left (Finset.le_sup'
          (fun j ↦ T (lam j) (μ.map ⟨f j, (hf j).continuous⟩ φ)) (Finset.mem_univ i)))
        (le_sup_of_le_right (Finset.le_sup'
          (fun j ↦ T (lam j) (μ.map ⟨f j, (hf j).continuous⟩ ψ)) (Finset.mem_univ i)))
    · refine Finset.sup'_le hne _ fun i _ ↦ ?_
      have hle : T (lam i) (μ.map ⟨f i, (hf i).continuous⟩ φ) ≤
          T (lam i) (μ.map ⟨f i, (hf i).continuous⟩ (φ ⊔ ψ)) :=
        T.mono_right (lam i) ((μ.map ⟨f i, (hf i).continuous⟩).monotone le_sup_left)
      exact hle.trans (Finset.le_sup'
        (fun j ↦ T (lam j) (μ.map ⟨f j, (hf j).continuous⟩ (φ ⊔ ψ))) (Finset.mem_univ i))
    · refine Finset.sup'_le hne _ fun i _ ↦ ?_
      have hle : T (lam i) (μ.map ⟨f i, (hf i).continuous⟩ ψ) ≤
          T (lam i) (μ.map ⟨f i, (hf i).continuous⟩ (φ ⊔ ψ)) :=
        T.mono_right (lam i) ((μ.map ⟨f i, (hf i).continuous⟩).monotone le_sup_right)
      exact hle.trans (Finset.le_sup'
        (fun j ↦ T (lam j) (μ.map ⟨f j, (hf j).continuous⟩ (φ ⊔ ψ))) (Finset.mem_univ i))

/-- Pointwise evaluation of `MeasureTheory.ifsPsiMeasure`. -/
@[simp, grind =]
lemma ifsPsiMeasure_apply (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [Fintype ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1)
    (μ : IdempotentStarMeasure T hT X) (φ : C(X, unitInterval)) :
    ifsPsiMeasure T hT f hf lam hlam μ φ =
      Finset.univ.sup' (finset_univ_nonempty_of_sup_eq_one hlam)
        (fun i ↦ T (lam i) (μ.map ⟨f i, (hf i).continuous⟩ φ)) :=
  rfl

/-- Intertwining between `MeasureTheory.ifsPsi` on `SaturatedHyperspace X` and
`MeasureTheory.ifsPsiMeasure` on `IdempotentStarMeasure T hT X` under Sukhorukova's
representation map. -/
theorem toIdempotentStarMeasure_ifsPsi (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1)
    (A : SaturatedHyperspace X) :
    (ifsPsi T hT f hf lam hlam A).toIdempotentStarMeasure T hT =
      ifsPsiMeasure T hT f hf lam hlam (A.toIdempotentStarMeasure T hT) := by
  have : Nonempty ι := let ⟨i, _⟩ := finset_univ_nonempty_of_sup_eq_one hlam; ⟨i⟩
  apply DFunLike.ext
  intro φ
  rw [ifsPsi_def, SaturatedHyperspace.toIdempotentStarMeasure_iSupSmulTNorm_map,
    ifsPsiMeasure_apply]

/-- Intertwining between `MeasureTheory.ifsPsiMeasure` and `MeasureTheory.ifsPsi` under the
inverse representation map `IdempotentStarMeasure.toSaturatedHyperspace`. -/
theorem toSaturatedHyperspace_ifsPsiMeasure (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1)
    (μ : IdempotentStarMeasure T hT X) :
    (ifsPsiMeasure T hT f hf lam hlam μ).toSaturatedHyperspace =
      ifsPsi T hT f hf lam hlam μ.toSaturatedHyperspace := by
  have h1 := toIdempotentStarMeasure_ifsPsi T hT f hf lam hlam μ.toSaturatedHyperspace
  rw [μ.toIdempotentStarMeasure_toSaturatedHyperspace] at h1
  have h2 := congrArg IdempotentStarMeasure.toSaturatedHyperspace h1
  simpa only [SaturatedHyperspace.toSaturatedHyperspace_toIdempotentStarMeasure] using h2.symm

end IfsOperators

section LemmaSubset

/-- Saturated hyperspace $(B \times [0, 1]) \cup (X \times \{0\})$ associated to a nonempty
compact subset $B \subseteq X$ of a compact space $X$. -/
def saturatedOfSubset {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (B : NonemptyCompacts X) : SaturatedHyperspace X where
  toNonemptyCompacts :=
    ⟨⟨((B : Set X) ×ˢ (Set.univ : Set unitInterval)) ∪
        (Set.univ ×ˢ {(0 : unitInterval)}),
      (B.isCompact.prod isCompact_univ).union (isCompact_univ.prod isCompact_singleton)⟩,
      let ⟨x, hx⟩ := B.nonempty
      ⟨(x, 1), Or.inl ⟨hx, trivial⟩⟩⟩
  isSaturatedHyperspace' := by
    refine ⟨let ⟨x, hx⟩ := B.nonempty; ⟨x, Or.inl ⟨hx, trivial⟩⟩,
      fun x ↦ Or.inr ⟨trivial, rfl⟩, ?_⟩
    intro x s t hst ht
    rcases ht with ⟨hxB, -⟩ | ⟨-, ht0⟩
    · exact Or.inl ⟨hxB, trivial⟩
    · have hs0 : s = 0 := le_antisymm (hst.trans (mem_singleton_iff.mp ht0).le) nonneg'
      exact Or.inr ⟨trivial, hs0 ▸ rfl⟩

/-- Explicit set formula for `MeasureTheory.saturatedOfSubset`. -/
@[simp, grind =]
lemma coe_saturatedOfSubset {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (B : NonemptyCompacts X) :
    ((saturatedOfSubset B : SaturatedHyperspace X) : Set (X × unitInterval)) =
      ((B : Set X) ×ˢ (Set.univ : Set unitInterval)) ∪
        (Set.univ ×ˢ {(0 : unitInterval)}) :=
  rfl

/-- Membership characterization for `MeasureTheory.saturatedOfSubset`. -/
@[simp]
lemma mem_saturatedOfSubset_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {B : NonemptyCompacts X} {p : X × unitInterval} :
    p ∈ saturatedOfSubset B ↔ p.1 ∈ B ∨ p.2 = 0 := by
  rw [← SetLike.mem_coe, coe_saturatedOfSubset]
  simp only [mem_union, mem_prod, mem_univ, and_true, true_and, mem_singleton_iff, SetLike.mem_coe]

/-- If every contraction branch $f_i$ maps a nonempty compact set $B \subseteq X$ into itself,
then $\Psi(A_B) \le A_B$ for $A_B = (B \times [0, 1]) \cup (X \times \{0\})$. -/
theorem ifsPsi_saturatedOfSubset_le (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1)
    {B : NonemptyCompacts X} (hB : ∀ i : ι, f i '' (B : Set X) ⊆ (B : Set X)) :
    ifsPsi T hT f hf lam hlam (saturatedOfSubset B) ≤ saturatedOfSubset B := by
  intro p hp
  rw [mem_ifsPsi_iff] at hp
  rcases hp with ⟨i, hi⟩
  rw [mem_smulTNorm_iff] at hi
  rcases hi with ⟨t, ht, htp⟩
  rw [SaturatedHyperspace.mem_toNonemptyCompacts, SaturatedHyperspace.mem_map_iff] at ht
  rw [mem_saturatedOfSubset_iff]
  rcases ht with ⟨x, hxB, hfx⟩ | ht0
  · rw [mem_saturatedOfSubset_iff] at hxB
    rcases hxB with hxB | ht0
    · exact Or.inl (hfx ▸ hB i (Set.mem_image_of_mem (f i) hxB))
    · right
      dsimp only at htp ht0
      rw [← htp, ht0, T.zero_right]
  · right
    dsimp only at htp ht0
    rw [← htp, ht0, T.zero_right]

/-- Existence of a saturated hyperspace $A \in \bar{M}(X)$ satisfying $\Psi(A) \subseteq A$ for a
`Fintype`-indexed iterated function system on a nonempty compact metric space. -/
theorem exists_ifsPsi_subset_of_fintype (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1) :
    ∃ A : SaturatedHyperspace X,
      (ifsPsi T hT f hf lam hlam A : Set (X × unitInterval)) ⊆ (A : Set (X × unitInterval)) := by
  have : Nonempty ι := let ⟨i, _⟩ := finset_univ_nonempty_of_sup_eq_one hlam; ⟨i⟩
  have : CompleteSpace X := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  have hw : Dynamics.IsHyperbolicIFS f := isHyperbolicIFS_of_isContraction hf
  refine ⟨saturatedOfSubset hw.attractor, ifsPsi_saturatedOfSubset_le T hT f hf lam hlam ?_⟩
  exact fun i ↦ Dynamics.image_attractor_subset hw i

/-- Existence of a saturated hyperspace $A \in \bar{M}(X)$ satisfying $\Psi(A) \subseteq A$ for an
$n$-branch iterated function system on a nonempty compact metric space. -/
theorem exists_ifsPsi_subset (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] {n : ℕ}
    (f : Fin n → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : Fin n → unitInterval) (hlam : Finset.univ.sup lam = 1) :
    ∃ A : SaturatedHyperspace X,
      (ifsPsi T hT f hf lam hlam A : Set (X × unitInterval)) ⊆ (A : Set (X × unitInterval)) :=
  exists_ifsPsi_subset_of_fintype T hT f hf lam hlam

end LemmaSubset

section IteratedExpansionAndConvergence

/-- If $\Psi(A) \le A$, then the iterates $n \mapsto \Psi^n(A)$ form an antitone sequence in
`SaturatedHyperspace X`. -/
theorem iterate_ifsPsi_antitone (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1)
    {A : SaturatedHyperspace X} (hA : ifsPsi T hT f hf lam hlam A ≤ A) :
    Antitone (fun k : ℕ ↦ (ifsPsi T hT f hf lam hlam)^[k] A) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  induction k with
  | zero =>
    rw [Function.iterate_succ_apply', Function.iterate_zero_apply]
    exact hA
  | succ k ih =>
    calc
      (ifsPsi T hT f hf lam hlam)^[k + 1 + 1] A
          = ifsPsi T hT f hf lam hlam ((ifsPsi T hT f hf lam hlam)^[k + 1] A) :=
        Function.iterate_succ_apply' _ _ _
      _ ≤ ifsPsi T hT f hf lam hlam ((ifsPsi T hT f hf lam hlam)^[k] A) :=
        ifsPsi_mono T hT f hf lam hlam ih
      _ = (ifsPsi T hT f hf lam hlam)^[k + 1] A :=
        (Function.iterate_succ_apply' _ _ _).symm

/-- When $\Psi(A) \le A$, the descending intersection $\bigcap_{n=0}^\infty \Psi^n(A)$ meets
$X \times \{1\}$. -/
lemma iInter_iterate_ifsPsi_inter_one_nonempty (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1)
    {A : SaturatedHyperspace X} (hA : ifsPsi T hT f hf lam hlam A ≤ A) :
    ((⋂ n : ℕ, (((ifsPsi T hT f hf lam hlam)^[n] A : SaturatedHyperspace X) :
        Set (X × unitInterval))) ∩
      (Set.univ ×ˢ {(1 : unitInterval)})).Nonempty := by
  let S : ℕ → Set (X × unitInterval) := fun n ↦
    (((ifsPsi T hT f hf lam hlam)^[n] A : SaturatedHyperspace X) : Set (X × unitInterval)) ∩
      (Set.univ ×ˢ {(1 : unitInterval)})
  have hS_ne : ∀ n, (S n).Nonempty := fun n ↦ by
    obtain ⟨x, hx⟩ := ((ifsPsi T hT f hf lam hlam)^[n] A).exists_mem_one
    exact ⟨(x, 1), hx, trivial, rfl⟩
  have hS_compact : ∀ n, IsCompact (S n) := fun n ↦
    ((ifsPsi T hT f hf lam hlam)^[n] A).isCompact.inter_right
      (isClosed_univ.prod isClosed_singleton)
  have hS_closed : ∀ n, IsClosed (S n) := fun n ↦ (hS_compact n).isClosed
  have hS_anti : ∀ n, S (n + 1) ⊆ S n := fun n ↦
    Set.inter_subset_inter_left _
      (iterate_ifsPsi_antitone T hT f hf lam hlam hA (Nat.le_succ n))
  have hne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hS_anti hS_ne (hS_compact 0) hS_closed
  simpa only [S, Set.iInter_inter] using hne

/-- Given $A \in \bar{M}(X)$ with $\Psi(A) \le A$, the descending intersection
$A_\infty = \bigcap_{n=0}^\infty \Psi^n(A)$ in `SaturatedHyperspace X`. -/
def iInterIterateIfsPsi (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1)
    (A : SaturatedHyperspace X) (hA : ifsPsi T hT f hf lam hlam A ≤ A) :
    SaturatedHyperspace X where
  toNonemptyCompacts :=
    ⟨⟨⋂ n : ℕ, (((ifsPsi T hT f hf lam hlam)^[n] A : SaturatedHyperspace X) :
        Set (X × unitInterval)),
      A.isCompact.of_isClosed_subset
        (isClosed_iInter fun n ↦ ((ifsPsi T hT f hf lam hlam)^[n] A).isCompact.isClosed)
        (Set.iInter_subset _ 0)⟩,
      (iInter_iterate_ifsPsi_inter_one_nonempty T hT f hf lam hlam hA).mono
        Set.inter_subset_left⟩
  isSaturatedHyperspace' := by
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨⟨x, t⟩, hx, -, ht1⟩ :=
        iInter_iterate_ifsPsi_inter_one_nonempty T hT f hf lam hlam hA
      have ht : t = 1 := Set.mem_singleton_iff.mp ht1
      exact ⟨x, ht ▸ hx⟩
    · intro x
      change (x, (0 : unitInterval)) ∈ ⋂ n : ℕ,
        (((ifsPsi T hT f hf lam hlam)^[n] A : SaturatedHyperspace X) : Set (X × unitInterval))
      rw [Set.mem_iInter]
      exact fun n ↦ ((ifsPsi T hT f hf lam hlam)^[n] A).zero_mem x
    · intro x s t hst ht
      change (x, t) ∈ ⋂ n : ℕ,
        (((ifsPsi T hT f hf lam hlam)^[n] A : SaturatedHyperspace X) : Set (X × unitInterval)) at ht
      change (x, s) ∈ ⋂ n : ℕ,
        (((ifsPsi T hT f hf lam hlam)^[n] A : SaturatedHyperspace X) : Set (X × unitInterval))
      rw [Set.mem_iInter] at ht ⊢
      exact fun n ↦ ((ifsPsi T hT f hf lam hlam)^[n] A).saturated hst (ht n)

/-- Underlying set formula for `MeasureTheory.iInterIterateIfsPsi`. -/
@[simp, grind =]
lemma coe_iInterIterateIfsPsi (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1)
    (A : SaturatedHyperspace X) (hA : ifsPsi T hT f hf lam hlam A ≤ A) :
    ((iInterIterateIfsPsi T hT f hf lam hlam A hA : SaturatedHyperspace X) :
        Set (X × unitInterval)) =
      ⋂ n : ℕ, (((ifsPsi T hT f hf lam hlam)^[n] A : SaturatedHyperspace X) :
        Set (X × unitInterval)) :=
  rfl

/-- Membership characterization for `MeasureTheory.iInterIterateIfsPsi`. -/
@[simp]
lemma mem_iInterIterateIfsPsi_iff (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1)
    (A : SaturatedHyperspace X) (hA : ifsPsi T hT f hf lam hlam A ≤ A)
    {p : X × unitInterval} :
    p ∈ iInterIterateIfsPsi T hT f hf lam hlam A hA ↔
      ∀ n : ℕ, p ∈ (ifsPsi T hT f hf lam hlam)^[n] A := by
  rw [← SetLike.mem_coe, coe_iInterIterateIfsPsi, Set.mem_iInter]
  rfl

/-- If $\Psi(A) \le A$, then the descending intersection $A_\infty = \bigcap_{n=0}^\infty \Psi^n(A)$
is invariant under $\Psi$: $\Psi(A_\infty) = A_\infty$. -/
theorem ifsPsi_iInterIterateIfsPsi (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1)
    (A : SaturatedHyperspace X) (hA : ifsPsi T hT f hf lam hlam A ≤ A) :
    ifsPsi T hT f hf lam hlam (iInterIterateIfsPsi T hT f hf lam hlam A hA) =
      iInterIterateIfsPsi T hT f hf lam hlam A hA := by
  let Ainf := iInterIterateIfsPsi T hT f hf lam hlam A hA
  refine le_antisymm ?_ ?_
  · intro p hp
    rw [mem_iInterIterateIfsPsi_iff]
    intro n
    cases n with
    | zero =>
      have hsub : ifsPsi T hT f hf lam hlam Ainf ≤ ifsPsi T hT f hf lam hlam A :=
        ifsPsi_mono T hT f hf lam hlam fun q hq ↦
          (mem_iInterIterateIfsPsi_iff T hT f hf lam hlam A hA).mp hq 0
      exact hA (hsub hp)
    | succ n =>
      have hsub : ifsPsi T hT f hf lam hlam Ainf ≤
          (ifsPsi T hT f hf lam hlam)^[n + 1] A := by
        rw [Function.iterate_succ_apply']
        exact ifsPsi_mono T hT f hf lam hlam fun q hq ↦
          (mem_iInterIterateIfsPsi_iff T hT f hf lam hlam A hA).mp hq n
      exact hsub hp
  · intro p hp
    rw [mem_iInterIterateIfsPsi_iff] at hp
    by_cases hp0 : p.2 = 0
    · obtain ⟨i₀, _⟩ := finset_univ_nonempty_of_sup_eq_one hlam
      rw [mem_ifsPsi_iff]
      refine ⟨i₀, ?_⟩
      rw [← Prod.eta p, hp0]
      exact zero_mem_smulTNorm T hT (lam i₀)
        ((Ainf.map ⟨f i₀, (hf i₀).continuous⟩).zero_mem p.1)
    · have hbranch : ∀ n : ℕ, ∃ i : ι, ∃ x : X, ∃ t : unitInterval,
          (x, t) ∈ (ifsPsi T hT f hf lam hlam)^[n] A ∧ f i x = p.1 ∧ T (lam i) t = p.2 := by
        intro n
        have hpn := hp (n + 1)
        rw [Function.iterate_succ_apply', mem_ifsPsi_iff] at hpn
        rcases hpn with ⟨i, hi⟩
        rw [mem_smulTNorm_iff] at hi
        rcases hi with ⟨t, ht, htp⟩
        rw [SaturatedHyperspace.mem_toNonemptyCompacts, SaturatedHyperspace.mem_map_iff] at ht
        rcases ht with ⟨x, hx, hfx⟩ | ht0
        · exact ⟨i, x, t, hx, hfx, htp⟩
        · exfalso
          dsimp only at htp ht0
          exact hp0 (by rw [← htp, ht0, T.zero_right])
      let idx : ℕ → ι := fun n ↦ (hbranch n).choose
      obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber idx
      have hi₀_all : ∀ n : ℕ, ∃ x : X, ∃ t : unitInterval,
          (x, t) ∈ (ifsPsi T hT f hf lam hlam)^[n] A ∧ f i₀ x = p.1 ∧ T (lam i₀) t = p.2 := by
        intro n
        obtain ⟨m, hm_idx, hm_ge⟩ := (Set.infinite_coe_iff.mp hi₀_inf).exists_gt n
        obtain ⟨x, t, hx, hfx, htp⟩ := (hbranch m).choose_spec
        have hmx : (x, t) ∈ (ifsPsi T hT f hf lam hlam)^[n] A :=
          iterate_ifsPsi_antitone T hT f hf lam hlam hA hm_ge.le hx
        have hm_eq : (hbranch m).choose = i₀ := hm_idx
        rw [hm_eq] at hfx htp
        exact ⟨x, t, hmx, hfx, htp⟩
      let K : ℕ → Set (X × unitInterval) := fun n ↦
        (((ifsPsi T hT f hf lam hlam)^[n] A : SaturatedHyperspace X) : Set (X × unitInterval)) ∩
          {q : X × unitInterval | f i₀ q.1 = p.1 ∧ T (lam i₀) q.2 = p.2}
      have hK_closed_eq :
          IsClosed {q : X × unitInterval | f i₀ q.1 = p.1 ∧ T (lam i₀) q.2 = p.2} :=
        (isClosed_eq ((hf i₀).continuous.comp continuous_fst) continuous_const).inter
          (isClosed_eq (hT.comp (continuous_const.prodMk continuous_snd)) continuous_const)
      have hK_ne : ∀ n, (K n).Nonempty := fun n ↦ by
        obtain ⟨x, t, hx, hfx, htp⟩ := hi₀_all n
        exact ⟨(x, t), hx, hfx, htp⟩
      have hK_compact : ∀ n, IsCompact (K n) := fun n ↦
        ((ifsPsi T hT f hf lam hlam)^[n] A).isCompact.inter_right hK_closed_eq
      have hK_closed : ∀ n, IsClosed (K n) := fun n ↦ (hK_compact n).isClosed
      have hK_anti : ∀ n, K (n + 1) ⊆ K n := fun n ↦
        Set.inter_subset_inter_left _
          (iterate_ifsPsi_antitone T hT f hf lam hlam hA (Nat.le_succ n))
      obtain ⟨⟨x, t⟩, hxt⟩ :=
        IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
          K hK_anti hK_ne (hK_compact 0) hK_closed
      rw [Set.mem_iInter] at hxt
      have hxt_inf : (x, t) ∈ Ainf := by
        rw [mem_iInterIterateIfsPsi_iff]
        exact fun n ↦ (hxt n).1
      have hfx : f i₀ x = p.1 := (hxt 0).2.1
      have htp : T (lam i₀) t = p.2 := (hxt 0).2.2
      rw [mem_ifsPsi_iff]
      refine ⟨i₀, (mem_smulTNorm_iff T hT).mpr ⟨t, ?_, htp⟩⟩
      rw [SaturatedHyperspace.mem_toNonemptyCompacts, SaturatedHyperspace.mem_map_iff]
      exact Or.inl ⟨x, hxt_inf, hfx⟩

/-- Weight $\lambda_{w_0} \ast \dots \ast \lambda_{w_{m-1}} \in [0, 1]$ attached to a finite
word $w : \mathrm{Fin}\,m \to \iota$. -/
def wordWeight (T : TNorm) {ι : Type*} (lam : ι → unitInterval) :
    ∀ {m : ℕ}, (Fin m → ι) → unitInterval
  | 0, _ => 1
  | _ + 1, w => T (lam (w 0)) (wordWeight T lam (Fin.tail w))

/-- Zero-length word weight is $1$. -/
@[simp, grind =]
lemma wordWeight_zero (T : TNorm) {ι : Type*} (lam : ι → unitInterval) (w : Fin 0 → ι) :
    wordWeight T lam w = 1 :=
  rfl

/-- Recursive formula for `MeasureTheory.wordWeight` at length $m + 1$. -/
@[simp, grind =]
lemma wordWeight_succ (T : TNorm) {ι : Type*} (lam : ι → unitInterval) {m : ℕ}
    (w : Fin (m + 1) → ι) :
    wordWeight T lam w = T (lam (w 0)) (wordWeight T lam (Fin.tail w)) :=
  rfl

/-- Evaluation of `MeasureTheory.wordWeight` on `Fin.cons i w`. -/
lemma wordWeight_cons (T : TNorm) {ι : Type*} (lam : ι → unitInterval) {m : ℕ}
    (i : ι) (w : Fin m → ι) :
    wordWeight T lam (Fin.cons i w) = T (lam i) (wordWeight T lam w) :=
  rfl

/-- Composite continuous map $f_{w_0} \circ \dots \circ f_{w_{m-1}} \in C(X, X)$ attached to a
finite word $w : \mathrm{Fin}\,m \to \iota$. -/
def wordMap {X ι : Type*} [MetricSpace X] (f : ι → X → X) (hf : ∀ i, IsContraction (f i)) :
    ∀ {m : ℕ}, (Fin m → ι) → C(X, X)
  | 0, _ => ContinuousMap.id X
  | _ + 1, w =>
    (⟨f (w 0), (hf (w 0)).continuous⟩ : C(X, X)).comp (wordMap f hf (Fin.tail w))

/-- Zero-length word map is the identity map. -/
@[simp, grind =]
lemma wordMap_zero {X ι : Type*} [MetricSpace X]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i)) (w : Fin 0 → ι) :
    wordMap f hf w = ContinuousMap.id X :=
  rfl

/-- Recursive formula for `MeasureTheory.wordMap` at length $m + 1$. -/
@[simp, grind =]
lemma wordMap_succ {X ι : Type*} [MetricSpace X]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i)) {m : ℕ} (w : Fin (m + 1) → ι) :
    wordMap f hf w =
      (⟨f (w 0), (hf (w 0)).continuous⟩ : C(X, X)).comp (wordMap f hf (Fin.tail w)) :=
  rfl

/-- Evaluation of `MeasureTheory.wordMap` on `Fin.cons i w`. -/
lemma wordMap_cons {X ι : Type*} [MetricSpace X]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i)) {m : ℕ} (i : ι) (w : Fin m → ι) :
    wordMap f hf (Fin.cons i w) =
      (⟨f i, (hf i).continuous⟩ : C(X, X)).comp (wordMap f hf w) :=
  rfl

/-- If $\bigvee_{i \in \iota} \lambda_i = 1$, then the supremum of `wordWeight T lam` over all
words of length $m$ also equals $1$. -/
theorem sup_wordWeight_eq_one (T : TNorm) {ι : Type*} [Fintype ι]
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1) (m : ℕ) :
    (Finset.univ : Finset (Fin m → ι)).sup (wordWeight T lam) = 1 := by
  induction m with
  | zero =>
    refine le_antisymm (Finset.sup_le fun _ _ ↦ le_one') ?_
    simpa only [wordWeight_zero] using
      Finset.le_sup (f := wordWeight T lam) (Finset.mem_univ (Fin.elim0 : Fin 0 → ι))
  | succ m ih =>
    have hneι : (Finset.univ : Finset ι).Nonempty := finset_univ_nonempty_of_sup_eq_one hlam
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' hneι lam
    have hlam1 : lam i₀ = 1 := hi₀.symm.trans ((Finset.univ.sup'_eq_sup hneι lam).trans hlam)
    have hnew : (Finset.univ : Finset (Fin m → ι)).Nonempty := ⟨fun _ ↦ i₀, Finset.mem_univ _⟩
    obtain ⟨w₀, -, hw₀⟩ := Finset.exists_mem_eq_sup' hnew (wordWeight T lam)
    have hw1 : wordWeight T lam w₀ = 1 :=
      hw₀.symm.trans ((Finset.univ.sup'_eq_sup hnew (wordWeight T lam)).trans ih)
    refine le_antisymm (Finset.sup_le fun _ _ ↦ le_one') ?_
    have hmem : Fin.cons i₀ w₀ ∈ (Finset.univ : Finset (Fin (m + 1) → ι)) := Finset.mem_univ _
    have hval : wordWeight T lam (Fin.cons i₀ w₀) = 1 := by
      rw [wordWeight_cons, hlam1, hw1, T.one_left]
    rw [← hval]
    exact Finset.le_sup hmem

/-- If every map $f_i$ is $K$-Lipschitz, then each $m$-fold composition `wordMap f hf w` is
$K^m$-Lipschitz. -/
theorem wordMap_lipschitzWith {X ι : Type*} [MetricSpace X]
    {f : ι → X → X} (hf : ∀ i, IsContraction (f i)) {K : ℝ≥0}
    (hK : ∀ i, LipschitzWith K (f i)) {m : ℕ} (w : Fin m → ι) :
    LipschitzWith (K ^ m) (wordMap f hf w) := by
  induction m with
  | zero =>
    simpa only [wordMap_zero, pow_zero, ContinuousMap.coe_id] using LipschitzWith.id
  | succ m ih =>
    rw [wordMap_succ, pow_succ']
    exact (hK (w 0)).comp (ih (Fin.tail w))

private lemma dist_wordMap_le {X ι : Type*} [MetricSpace X]
    {f : ι → X → X} (hf : ∀ i, IsContraction (f i)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ i x y, dist (f i x) (f i y) ≤ c * dist x y) {m : ℕ} (w : Fin m → ι)
    (x y : X) :
    dist (wordMap f hf w x) (wordMap f hf w y) ≤ c ^ m * dist x y := by
  have hK : ∀ i, LipschitzWith ⟨c, hc0⟩ (f i) := fun i ↦
    LipschitzWith.of_dist_le_mul (hc i)
  have hdist := (wordMap_lipschitzWith hf hK w).dist_le_mul x y
  exact hdist

/-- Iterated expansion of $\Psi^m(A)$ as the weighted supremum over all words of length $m$:
$\Psi^m(A) = \bigcup_{w : \mathrm{Fin}\,m \to \iota}
(\lambda_{w_0} \ast \dots \ast \lambda_{w_{m-1}}) \bar{\ast}
\bar{M}(f_{w_0} \circ \dots \circ f_{w_{m-1}})(A)$. -/
theorem iterate_ifsPsi_eq (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι] [Nonempty ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1)
    (m : ℕ) (A : SaturatedHyperspace X) :
    (ifsPsi T hT f hf lam hlam)^[m] A =
      SaturatedHyperspace.iSupSmulTNorm T hT (wordWeight T lam (m := m))
        ((Finset.univ.sup'_eq_sup Finset.univ_nonempty _).trans
          (sup_wordWeight_eq_one T lam hlam m))
        (fun w ↦ A.map (wordMap f hf w)) := by
  induction m with
  | zero =>
    refine SetLike.ext fun p ↦ ?_
    rw [Function.iterate_zero_apply, SaturatedHyperspace.mem_iSupSmulTNorm_iff]
    constructor
    · intro hp
      refine ⟨Fin.elim0, ?_⟩
      rw [wordWeight_zero, one_smulTNorm, wordMap_zero, SaturatedHyperspace.mem_toNonemptyCompacts,
        SaturatedHyperspace.map_id]
      exact hp
    · rintro ⟨w, hw⟩
      rw [wordWeight_zero, one_smulTNorm, wordMap_zero, SaturatedHyperspace.mem_toNonemptyCompacts,
        SaturatedHyperspace.map_id] at hw
      exact hw
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    refine SetLike.ext fun ⟨x, s⟩ ↦ ?_
    rw [mem_ifsPsi_iff, SaturatedHyperspace.mem_iSupSmulTNorm_iff]
    constructor
    · rintro ⟨i, hi⟩
      rw [mem_smulTNorm_iff] at hi
      rcases hi with ⟨t, ht, htp⟩
      rw [SaturatedHyperspace.mem_toNonemptyCompacts, SaturatedHyperspace.mem_map_iff] at ht
      rcases ht with ⟨y, hy, hfy⟩ | ht0
      · rw [SaturatedHyperspace.mem_iSupSmulTNorm_iff] at hy
        rcases hy with ⟨w, hw⟩
        rw [mem_smulTNorm_iff] at hw
        rcases hw with ⟨u, hu, hwu⟩
        refine ⟨Fin.cons i w, (mem_smulTNorm_iff T hT).mpr ⟨u, ?_, ?_⟩⟩
        · rw [SaturatedHyperspace.mem_toNonemptyCompacts, wordMap_cons,
            SaturatedHyperspace.map_comp, SaturatedHyperspace.mem_map_iff]
          exact Or.inl ⟨y, hu, hfy⟩
        · dsimp only at htp hwu ⊢
          rw [wordWeight_cons, T.assoc, hwu, htp]
      · refine ⟨Fin.cons i (fun _ ↦ i), (mem_smulTNorm_iff T hT).mpr ⟨0, ?_, ?_⟩⟩
        · rw [SaturatedHyperspace.mem_toNonemptyCompacts]
          exact (A.map (wordMap f hf (Fin.cons i fun _ ↦ i))).zero_mem x
        · dsimp only at htp ht0
          rw [T.zero_right, ← htp, ht0, T.zero_right]
    · rintro ⟨w, hw⟩
      rw [mem_smulTNorm_iff] at hw
      rcases hw with ⟨u, hu, hwu⟩
      rw [SaturatedHyperspace.mem_toNonemptyCompacts, wordMap_succ,
        SaturatedHyperspace.map_comp, SaturatedHyperspace.mem_map_iff] at hu
      refine ⟨w 0, (mem_smulTNorm_iff T hT).mpr ?_⟩
      rcases hu with ⟨y, hy, hfy⟩ | hu0
      · refine ⟨T (wordWeight T lam (Fin.tail w)) u, ?_, ?_⟩
        · rw [SaturatedHyperspace.mem_toNonemptyCompacts, SaturatedHyperspace.mem_map_iff]
          refine Or.inl ⟨y, ?_, hfy⟩
          rw [SaturatedHyperspace.mem_iSupSmulTNorm_iff]
          exact ⟨Fin.tail w, (mem_smulTNorm_iff T hT).mpr ⟨u, hy, rfl⟩⟩
        · dsimp only at hwu ⊢
          rw [← hwu, wordWeight_succ, T.assoc]
      · refine ⟨0, ?_, ?_⟩
        · rw [SaturatedHyperspace.mem_toNonemptyCompacts]
          exact ((SaturatedHyperspace.iSupSmulTNorm T hT (wordWeight T lam) _
            (fun w' ↦ A.map (wordMap f hf w'))).map
            ⟨f (w 0), (hf (w 0)).continuous⟩).zero_mem x
        · dsimp only at hwu hu0
          rw [T.zero_right, ← hwu, hu0, T.zero_right]

/-- Underlying set expansion of $\Psi^m(A)$ over words of length $m$ without an explicit
`[Nonempty ι]` binder. -/
theorem coe_iterate_ifsPsi (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1)
    (m : ℕ) (A : SaturatedHyperspace X) :
    (((ifsPsi T hT f hf lam hlam)^[m] A : SaturatedHyperspace X) : Set (X × unitInterval)) =
      ⋃ w : Fin m → ι, (smulTNorm T hT (wordWeight T lam w)
        (A.map (wordMap f hf w)).toNonemptyCompacts : Set (X × unitInterval)) := by
  have : Nonempty ι := let ⟨i, _⟩ := finset_univ_nonempty_of_sup_eq_one hlam; ⟨i⟩
  rw [iterate_ifsPsi_eq T hT f hf lam hlam m A, SaturatedHyperspace.coe_iSupSmulTNorm]

private lemma hausdorffEDist_smulTNorm_map_le (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X : Type*} [MetricSpace X] [CompactSpace X]
    (r : unitInterval) (g : C(X, X)) (A A' : SaturatedHyperspace X) :
    Metric.hausdorffEDist
        (smulTNorm T hT r (A.map g).toNonemptyCompacts : Set (X × unitInterval))
        (smulTNorm T hT r (A'.map g).toNonemptyCompacts : Set (X × unitInterval)) ≤
      ENNReal.ofReal (Metric.diam (Set.univ : Set ↥(Set.range g))) := by
  have : Nonempty X := let ⟨x, _⟩ := A.exists_mem_one; ⟨x⟩
  have : CompactSpace ↥(Set.range g) := isCompact_iff_compactSpace.mp (isCompact_range g.continuous)
  let Φ₀ : X × unitInterval → ↥(Set.range g) × unitInterval :=
    fun p ↦ (⟨g p.1, Set.mem_range_self p.1⟩, T r p.2)
  have hΦ₀ : Continuous Φ₀ :=
    ((g.continuous.subtype_mk (fun x ↦ Set.mem_range_self x)).comp continuous_fst).prodMk
      (hT.comp (continuous_const.prodMk continuous_snd))
  let L₁ : NonemptyCompacts (↥(Set.range g) × unitInterval) := A.toNonemptyCompacts.map Φ₀ hΦ₀
  let L₂ : NonemptyCompacts (↥(Set.range g) × unitInterval) := A'.toNonemptyCompacts.map Φ₀ hΦ₀
  have hpr_aux : ∀ B : SaturatedHyperspace X,
      Prod.snd '' ((B.toNonemptyCompacts.map Φ₀ hΦ₀ :
        NonemptyCompacts (↥(Set.range g) × unitInterval)) :
          Set (↥(Set.range g) × unitInterval)) =
        (fun t : unitInterval ↦ T r t) '' Set.univ := by
    intro B
    rw [NonemptyCompacts.coe_map, Set.image_image]
    ext s
    simp only [Φ₀, Set.mem_image, Set.mem_univ, true_and,
      SaturatedHyperspace.coe_toNonemptyCompacts]
    constructor
    · rintro ⟨p, -, rfl⟩
      exact ⟨p.2, rfl⟩
    · rintro ⟨t, rfl⟩
      have ht : t ∈ Prod.snd '' (B : Set (X × unitInterval)) := by
        rw [B.image_snd_eq_univ]
        trivial
      rcases ht with ⟨p, hpB, rfl⟩
      exact ⟨p, hpB, rfl⟩
  have hpr : Prod.snd '' (L₁ : Set (↥(Set.range g) × unitInterval)) =
      Prod.snd '' (L₂ : Set (↥(Set.range g) × unitInterval)) :=
    (hpr_aux A).trans (hpr_aux A').symm
  have hdiam_bound :
      Metric.hausdorffDist (L₁ : Set (↥(Set.range g) × unitInterval))
        (L₂ : Set (↥(Set.range g) × unitInterval)) ≤
        Metric.diam (Set.univ : Set ↥(Set.range g)) :=
    Metric.hausdorffDist_le_diam_of_image_snd_eq hpr
  let ιp : ↥(Set.range g) × unitInterval → X × unitInterval := fun p ↦ (p.1.1, p.2)
  have hιp : Isometry ιp := by
    rw [isometry_iff_dist_eq]
    intro p q
    simp [ιp, Prod.dist_eq, Subtype.dist_eq]
  have himg_aux : ∀ B : SaturatedHyperspace X,
      ιp '' ((B.toNonemptyCompacts.map Φ₀ hΦ₀ :
        NonemptyCompacts (↥(Set.range g) × unitInterval)) :
          Set (↥(Set.range g) × unitInterval)) =
        (smulTNorm T hT r (B.toNonemptyCompacts.map (Prod.map g id)
          (g.continuous.prodMap continuous_id)) : Set (X × unitInterval)) := by
    intro B
    ext ⟨x, s⟩
    simp only [ιp, Φ₀, NonemptyCompacts.coe_map, Set.image_image, Set.mem_image,
      SaturatedHyperspace.coe_toNonemptyCompacts, SetLike.mem_coe, mem_smulTNorm_iff]
    constructor
    · rintro ⟨p, hpB, hpair⟩
      have hgx : g p.1 = x := congrArg Prod.fst hpair
      have hTs : T r p.2 = s := congrArg Prod.snd hpair
      exact ⟨p.2, ⟨p, hpB, Prod.ext hgx rfl⟩, hTs⟩
    · rintro ⟨t, ⟨p, hpB, hpt⟩, hTs⟩
      have hgx : g p.1 = x := congrArg Prod.fst hpt
      have hpt2 : p.2 = t := congrArg Prod.snd hpt
      exact ⟨p, hpB, Prod.ext hgx (by rw [hpt2, hTs])⟩
  let K₁ : NonemptyCompacts (X × unitInterval) :=
    smulTNorm T hT r (A.toNonemptyCompacts.map (Prod.map g id)
      (g.continuous.prodMap continuous_id))
  let K₂ : NonemptyCompacts (X × unitInterval) :=
    smulTNorm T hT r (A'.toNonemptyCompacts.map (Prod.map g id)
      (g.continuous.prodMap continuous_id))
  have hK_dist :
      Metric.hausdorffDist (K₁ : Set (X × unitInterval)) (K₂ : Set (X × unitInterval)) ≤
        Metric.diam (Set.univ : Set ↥(Set.range g)) := by
    dsimp only [K₁, K₂]
    rw [← himg_aux A, ← himg_aux A', Metric.hausdorffDist_image hιp]
    exact hdiam_bound
  have hK_fin : Metric.hausdorffEDist (K₁ : Set (X × unitInterval))
      (K₂ : Set (X × unitInterval)) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      K₁.nonempty K₂.nonempty K₁.isCompact.isBounded K₂.isCompact.isBounded
  have hK_edist : Metric.hausdorffEDist (K₁ : Set (X × unitInterval))
      (K₂ : Set (X × unitInterval)) ≤
      ENNReal.ofReal (Metric.diam (Set.univ : Set ↥(Set.range g))) := by
    have hof : Metric.hausdorffEDist (K₁ : Set (X × unitInterval))
        (K₂ : Set (X × unitInterval)) =
        ENNReal.ofReal (Metric.hausdorffDist (K₁ : Set (X × unitInterval))
          (K₂ : Set (X × unitInterval))) := by
      rw [Metric.hausdorffDist, ENNReal.ofReal_toReal hK_fin]
    rw [hof]
    exact ENNReal.ofReal_le_ofReal hK_dist
  have hS_aux : ∀ B : SaturatedHyperspace X,
      (smulTNorm T hT r (B.map g).toNonemptyCompacts : Set (X × unitInterval)) =
        (smulTNorm T hT r (B.toNonemptyCompacts.map (Prod.map g id)
          (g.continuous.prodMap continuous_id)) : Set (X × unitInterval)) ∪
          (Set.univ ×ˢ {(0 : unitInterval)}) := by
    intro B
    exact congrArg (fun C : NonemptyCompacts (X × unitInterval) ↦ (C : Set (X × unitInterval)))
      (smulTNorm_map_eq T hT g r B)
  rw [hS_aux A, hS_aux A']
  refine Metric.hausdorffEDist_union_le.trans (max_le hK_edist ?_)
  rw [Metric.hausdorffEDist_self]
  exact bot_le

/-- Hausdorff contraction estimate for the $m$-th iterate of $\Psi$: if $c \in [0, 1)$ is a
common contraction constant for all $f_i$, then
$d_H(\Psi^m(A), \Psi^m(A')) \le c^m \mathrm{diam}(X)$ for all $A, A' \in \bar{M}(X)$. -/
theorem hausdorffDist_iterate_ifsPsi_le (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1)
    {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1)
    (hdist : ∀ i x y, dist (f i x) (f i y) ≤ c * dist x y)
    (A A' : SaturatedHyperspace X) (m : ℕ) :
    Metric.hausdorffDist
        (((ifsPsi T hT f hf lam hlam)^[m] A : SaturatedHyperspace X) : Set (X × unitInterval))
        (((ifsPsi T hT f hf lam hlam)^[m] A' : SaturatedHyperspace X) :
          Set (X × unitInterval)) ≤
      c ^ m * Metric.diam (Set.univ : Set X) := by
  have : Nonempty ι := let ⟨i, _⟩ := finset_univ_nonempty_of_sup_eq_one hlam; ⟨i⟩
  have hbound : ENNReal.ofReal (c ^ m * Metric.diam (Set.univ : Set X)) ≥
      Metric.hausdorffEDist
        (((ifsPsi T hT f hf lam hlam)^[m] A : SaturatedHyperspace X) : Set (X × unitInterval))
        (((ifsPsi T hT f hf lam hlam)^[m] A' : SaturatedHyperspace X) :
          Set (X × unitInterval)) := by
    rw [iterate_ifsPsi_eq T hT f hf lam hlam m A, iterate_ifsPsi_eq T hT f hf lam hlam m A',
      SaturatedHyperspace.coe_iSupSmulTNorm, SaturatedHyperspace.coe_iSupSmulTNorm]
    refine Metric.hausdorffEDist_iUnion_le.trans (iSup_le fun w ↦ ?_)
    refine (hausdorffEDist_smulTNorm_map_le T hT (wordWeight T lam w)
      (wordMap f hf w) A A').trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    refine Metric.diam_le_of_forall_dist_le
      (mul_nonneg (pow_nonneg hc.1 m) Metric.diam_nonneg) ?_
    rintro ⟨_, x, rfl⟩ - ⟨_, y, rfl⟩ -
    have hword := dist_wordMap_le hf hc.1 hdist w x y
    have hdx : dist x y ≤ Metric.diam (Set.univ : Set X) :=
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x) (Set.mem_univ y)
    exact hword.trans (mul_le_mul_of_nonneg_left hdx (pow_nonneg hc.1 m))
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (pow_nonneg hc.1 m) Metric.diam_nonneg) hbound

end IteratedExpansionAndConvergence

section MainTheorems

/-- Existence and uniqueness of an invariant saturated hyperspace under `MeasureTheory.ifsPsi`
for a `Fintype`-indexed iterated function system on a nonempty compact metric space. -/
theorem existsUnique_invariant_saturatedHyperspace_of_fintype (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1) :
    ∃! A : SaturatedHyperspace X, ifsPsi T hT f hf lam hlam A = A := by
  obtain ⟨A₀, hA₀⟩ := exists_ifsPsi_subset_of_fintype T hT f hf lam hlam
  have hA₀_le : ifsPsi T hT f hf lam hlam A₀ ≤ A₀ := hA₀
  let Ainf := iInterIterateIfsPsi T hT f hf lam hlam A₀ hA₀_le
  refine ⟨Ainf, ifsPsi_iInterIterateIfsPsi T hT f hf lam hlam A₀ hA₀_le, fun B hB ↦ ?_⟩
  have : Nonempty ι := let ⟨i, _⟩ := finset_univ_nonempty_of_sup_eq_one hlam; ⟨i⟩
  obtain ⟨c, ⟨hc0, hc1⟩, hdist⟩ := exists_common_contraction_const hf
  have hfixB : ∀ m : ℕ, (ifsPsi T hT f hf lam hlam)^[m] B = B :=
    fun m ↦ Function.IsFixedPt.iterate hB m
  have hfixA : ∀ m : ℕ, (ifsPsi T hT f hf lam hlam)^[m] Ainf = Ainf :=
    fun m ↦ Function.IsFixedPt.iterate
      (ifsPsi_iInterIterateIfsPsi T hT f hf lam hlam A₀ hA₀_le) m
  have hle : ∀ m : ℕ, dist B Ainf ≤ c ^ m * Metric.diam (Set.univ : Set X) := fun m ↦ by
    rw [SaturatedHyperspace.dist_eq, ← hfixB m, ← hfixA m]
    exact hausdorffDist_iterate_ifsPsi_le T hT f hf lam hlam ⟨hc0.le, hc1⟩ hdist B Ainf m
  have htend : Tendsto (fun m : ℕ ↦ c ^ m * Metric.diam (Set.univ : Set X)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1).mul_const (Metric.diam (Set.univ : Set X))
  have hd0 : dist B Ainf ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle
  exact dist_eq_zero.mp (le_antisymm hd0 dist_nonneg)

/-- Existence and uniqueness of an invariant saturated hyperspace under `MeasureTheory.ifsPsi`
for a finite $n$-branch iterated function system on a nonempty compact metric space. -/
theorem existsUnique_invariant_saturatedHyperspace (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] {n : ℕ}
    (f : Fin n → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : Fin n → unitInterval) (hlam : Finset.univ.sup lam = 1) :
    ∃! A : SaturatedHyperspace X, ifsPsi T hT f hf lam hlam A = A :=
  existsUnique_invariant_saturatedHyperspace_of_fintype T hT f hf lam hlam

/-- For every starting element $A \in \bar{M}(X)$, the iterates $\Psi^m(A)$ converge in the
Vietoris / Hausdorff metric topology to the unique invariant saturated hyperspace. -/
theorem tendsto_iterate_ifsPsi_invariant (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1)
    {Astar : SaturatedHyperspace X} (hAstar : ifsPsi T hT f hf lam hlam Astar = Astar)
    (A : SaturatedHyperspace X) :
    Tendsto (fun m : ℕ ↦ (ifsPsi T hT f hf lam hlam)^[m] A) atTop (𝓝 Astar) := by
  have : Nonempty ι := let ⟨i, _⟩ := finset_univ_nonempty_of_sup_eq_one hlam; ⟨i⟩
  obtain ⟨c, ⟨hc0, hc1⟩, hdist⟩ := exists_common_contraction_const hf
  have hfix : ∀ m : ℕ, (ifsPsi T hT f hf lam hlam)^[m] Astar = Astar :=
    fun m ↦ Function.IsFixedPt.iterate hAstar m
  have htend : Tendsto (fun m : ℕ ↦ c ^ m * Metric.diam (Set.univ : Set X)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1).mul_const (Metric.diam (Set.univ : Set X))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨N, fun m hm ↦ ?_⟩
  have hdist_m : dist ((ifsPsi T hT f hf lam hlam)^[m] A) Astar ≤
      c ^ m * Metric.diam (Set.univ : Set X) := by
    rw [SaturatedHyperspace.dist_eq, ← hfix m]
    exact hausdorffDist_iterate_ifsPsi_le T hT f hf lam hlam ⟨hc0.le, hc1⟩ hdist A Astar m
  have hcm := hN m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hc0.le m) Metric.diam_nonneg)]
    at hcm
  exact lt_of_le_of_lt hdist_m hcm

/-- Existence and uniqueness of an invariant idempotent $\ast$-measure under
`MeasureTheory.ifsPsiMeasure` for a `Fintype`-indexed iterated function system on a nonempty
compact metric space. -/
theorem existsUnique_invariant_idempotentStarMeasure_of_fintype (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1) :
    ∃! μ : IdempotentStarMeasure T hT X, ifsPsiMeasure T hT f hf lam hlam μ = μ := by
  obtain ⟨A, hA, hA_uniq⟩ :=
    existsUnique_invariant_saturatedHyperspace_of_fintype T hT f hf lam hlam
  refine ⟨A.toIdempotentStarMeasure T hT, ?_, ?_⟩
  · dsimp only
    rw [← toIdempotentStarMeasure_ifsPsi T hT f hf lam hlam A, hA]
  · intro μ hμ
    have hfix : ifsPsi T hT f hf lam hlam μ.toSaturatedHyperspace = μ.toSaturatedHyperspace := by
      rw [← toSaturatedHyperspace_ifsPsiMeasure, hμ]
    rw [← μ.toIdempotentStarMeasure_toSaturatedHyperspace,
      hA_uniq μ.toSaturatedHyperspace hfix]

/-- Existence and uniqueness of an invariant idempotent $\ast$-measure under
`MeasureTheory.ifsPsiMeasure` for a finite $n$-branch iterated function system on a nonempty
compact metric space. -/
theorem existsUnique_invariant_idempotentStarMeasure (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] {n : ℕ}
    (f : Fin n → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : Fin n → unitInterval) (hlam : Finset.univ.sup lam = 1) :
    ∃! μ : IdempotentStarMeasure T hT X, ifsPsiMeasure T hT f hf lam hlam μ = μ :=
  existsUnique_invariant_idempotentStarMeasure_of_fintype T hT f hf lam hlam

/-- For every starting idempotent $\ast$-measure $\mu \in M^\ast(X)$, the iterates
$(\Psi^\ast)^m(\mu)$ converge in the weak* topology to the unique invariant idempotent
$\ast$-measure. -/
theorem tendsto_iterate_ifsPsiMeasure_invariant (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X ι : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι]
    (f : ι → X → X) (hf : ∀ i, IsContraction (f i))
    (lam : ι → unitInterval) (hlam : Finset.univ.sup lam = 1)
    {μstar : IdempotentStarMeasure T hT X}
    (hμstar : ifsPsiMeasure T hT f hf lam hlam μstar = μstar)
    (μ : IdempotentStarMeasure T hT X) :
    Tendsto (fun m : ℕ ↦ (ifsPsiMeasure T hT f hf lam hlam)^[m] μ) atTop (𝓝 μstar) := by
  have hAstar : ifsPsi T hT f hf lam hlam μstar.toSaturatedHyperspace =
      μstar.toSaturatedHyperspace := by
    rw [← toSaturatedHyperspace_ifsPsiMeasure, hμstar]
  have hiter_eq : ∀ m : ℕ,
      ((ifsPsi T hT f hf lam hlam)^[m] μ.toSaturatedHyperspace).toIdempotentStarMeasure T hT =
        (ifsPsiMeasure T hT f hf lam hlam)^[m] μ := by
    intro m
    induction m with
    | zero =>
      simp only [Function.iterate_zero, id_eq,
        IdempotentStarMeasure.toIdempotentStarMeasure_toSaturatedHyperspace]
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        toIdempotentStarMeasure_ifsPsi, ih]
  have htendA := tendsto_iterate_ifsPsi_invariant T hT f hf lam hlam hAstar
    μ.toSaturatedHyperspace
  have htend_repr :=
    (SaturatedHyperspace.continuous_toIdempotentStarMeasure T hT).continuousAt.tendsto.comp htendA
  rw [μstar.toIdempotentStarMeasure_toSaturatedHyperspace] at htend_repr
  simpa only [Function.comp_def, hiter_eq] using htend_repr

end MainTheorems

section Witnesses

/-- The middle-thirds Cantor iterated function system on `[0, 1]`, given by $f_0(x) = x/3$ and
$f_1(x) = x/3 + 2/3$. -/
noncomputable def cantorIFS : Fin 2 → unitInterval → unitInterval
  | 0, x => ⟨(x : ℝ) / 3, by linarith [unitInterval.nonneg x], by linarith [unitInterval.le_one x]⟩
  | 1, x =>
    ⟨(x : ℝ) / 3 + 2 / 3, by linarith [unitInterval.nonneg x], by linarith [unitInterval.le_one x]⟩

/-- Coercion of `MeasureTheory.cantorIFS 0 x` to $\mathbb{R}$ equals $(x : \mathbb{R}) / 3$. -/
@[simp, grind =]
lemma coe_cantorIFS_zero (x : unitInterval) : (cantorIFS 0 x : ℝ) = (x : ℝ) / 3 :=
  rfl

/-- Coercion of `MeasureTheory.cantorIFS 1 x` to $\mathbb{R}$ equals
$(x : \mathbb{R}) / 3 + 2 / 3$. -/
@[simp, grind =]
lemma coe_cantorIFS_one (x : unitInterval) : (cantorIFS 1 x : ℝ) = (x : ℝ) / 3 + 2 / 3 :=
  rfl

/-- Each branch of `MeasureTheory.cantorIFS` is a contraction on `unitInterval` with contraction
constant $1/3$. -/
theorem isContraction_cantorIFS (i : Fin 2) : IsContraction (cantorIFS i) := by
  refine ⟨1 / 3, ⟨by norm_num, by norm_num⟩, fun x y ↦ ?_⟩
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    simp only [Subtype.dist_eq, Real.dist_eq, coe_cantorIFS_zero, coe_cantorIFS_one]
  · have hsub : (x : ℝ) / 3 - (y : ℝ) / 3 = (1 / 3 : ℝ) * ((x : ℝ) - (y : ℝ)) := by ring
    rw [hsub, abs_mul, abs_of_nonneg (by positivity)]
  · have hsub : ((x : ℝ) / 3 + 2 / 3) - ((y : ℝ) / 3 + 2 / 3) =
        (1 / 3 : ℝ) * ((x : ℝ) - (y : ℝ)) := by ring
    rw [hsub, abs_mul, abs_of_nonneg (by positivity)]

/-- Weight family $(1, 1/2)$ on `Fin 2` for `MeasureTheory.cantorIFS`. -/
noncomputable def cantorWeights : Fin 2 → unitInterval
  | 0 => 1
  | 1 => halfUnitInterval

/-- Evaluation of `MeasureTheory.cantorWeights` at `0`. -/
@[simp, grind =]
lemma cantorWeights_zero : cantorWeights 0 = 1 :=
  rfl

/-- Evaluation of `MeasureTheory.cantorWeights` at `1`. -/
@[simp, grind =]
lemma cantorWeights_one : cantorWeights 1 = halfUnitInterval :=
  rfl

/-- The supremum of `MeasureTheory.cantorWeights` over `Fin 2` equals $1$. -/
theorem sup_cantorWeights_eq_one : Finset.univ.sup cantorWeights = 1 := by
  refine le_antisymm (Finset.sup_le fun _ _ ↦ le_one') ?_
  simpa only [cantorWeights_zero] using Finset.le_sup (f := cantorWeights) (Finset.mem_univ 0)

/-- Concrete non-degeneracy properties of any invariant saturated hyperspace $A$ for
`MeasureTheory.cantorIFS` and `MeasureTheory.cantorWeights` under an arbitrary continuous t-norm:
$(0, 1) \in A$, $(2/3, 1/2) \in A$, $(1/2, 1) \notin A$, $A \neq \top$, and $A$ is not any
single-point Dirac fiber. -/
theorem cantorIFS_attractor_nondegenerate (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {A : SaturatedHyperspace unitInterval}
    (hA : ifsPsi T hT cantorIFS isContraction_cantorIFS cantorWeights sup_cantorWeights_eq_one A =
      A) :
    ((0 : unitInterval), (1 : unitInterval)) ∈ A ∧
    ((⟨2 / 3, by norm_num, by norm_num⟩ : unitInterval), halfUnitInterval) ∈ A ∧
    (halfUnitInterval, (1 : unitInterval)) ∉ A ∧
    A ≠ ⊤ ∧
    ∀ x : unitInterval, A ≠ SaturatedHyperspace.singletonFiber x := by
  have h01 : ((0 : unitInterval), (1 : unitInterval)) ∈ A := by
    obtain ⟨x₀, hx₀⟩ := A.exists_mem_one
    have hstep : ∀ x : unitInterval, (x, (1 : unitInterval)) ∈ A →
        (cantorIFS 0 x, (1 : unitInterval)) ∈ A := by
      intro x hx
      rw [← hA, mem_ifsPsi_iff]
      refine ⟨0, (mem_smulTNorm_iff T hT).mpr ⟨1, ?_, ?_⟩⟩
      · rw [SaturatedHyperspace.mem_toNonemptyCompacts, SaturatedHyperspace.mem_map_iff]
        exact Or.inl ⟨x, hx, rfl⟩
      · rw [cantorWeights_zero, T.one_left]
    have hiter : ∀ n : ℕ, ((cantorIFS 0)^[n] x₀, (1 : unitInterval)) ∈ A := by
      intro n
      induction n with
      | zero => simpa only [Function.iterate_zero, id_eq] using hx₀
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hstep _ ih
    have hcoe_iter : ∀ n : ℕ, (((cantorIFS 0)^[n] x₀ : unitInterval) : ℝ) = (x₀ : ℝ) / 3 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', coe_cantorIFS_zero, ih, pow_succ]
        ring
    have htend_coe : Tendsto (fun n : ℕ ↦ (((cantorIFS 0)^[n] x₀ : unitInterval) : ℝ))
        atTop (𝓝 (0 : ℝ)) := by
      simp_rw [hcoe_iter, div_eq_mul_inv]
      have hpow : Tendsto (fun n : ℕ ↦ ((1 / 3 : ℝ) ^ n)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hmul : Tendsto (fun n : ℕ ↦ (x₀ : ℝ) * (1 / 3 : ℝ) ^ n) atTop (𝓝 ((x₀ : ℝ) * 0)) :=
        tendsto_const_nhds.mul hpow
      simpa only [mul_zero, inv_pow, one_div] using hmul
    have htend_x : Tendsto (fun n : ℕ ↦ (cantorIFS 0)^[n] x₀) atTop (𝓝 (0 : unitInterval)) :=
      tendsto_subtype_rng.mpr htend_coe
    have htend_pair : Tendsto (fun n : ℕ ↦ ((cantorIFS 0)^[n] x₀, (1 : unitInterval)))
        atTop (𝓝 ((0 : unitInterval), (1 : unitInterval))) :=
      htend_x.prodMk_nhds tendsto_const_nhds
    exact A.isCompact.isClosed.mem_of_tendsto htend_pair (Eventually.of_forall hiter)
  let twoThirds : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  have h23 : (twoThirds, halfUnitInterval) ∈ A := by
    have h0_eq : cantorIFS 1 0 = twoThirds := by
      apply Subtype.ext
      simp [twoThirds]
    rw [← hA, mem_ifsPsi_iff]
    refine ⟨1, (mem_smulTNorm_iff T hT).mpr ⟨1, ?_, ?_⟩⟩
    · rw [SaturatedHyperspace.mem_toNonemptyCompacts, SaturatedHyperspace.mem_map_iff]
      exact Or.inl ⟨0, h01, h0_eq⟩
    · rw [cantorWeights_one, T.one_right]
  have hnot_half : (halfUnitInterval, (1 : unitInterval)) ∉ A := by
    intro hmem
    rw [← hA, mem_ifsPsi_iff] at hmem
    rcases hmem with ⟨i, hi⟩
    rw [mem_smulTNorm_iff] at hi
    rcases hi with ⟨t, ht, hTt⟩
    obtain ⟨hlam1, ht1⟩ := T.eq_one_iff.mp hTt
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [SaturatedHyperspace.mem_toNonemptyCompacts, SaturatedHyperspace.mem_map_iff] at ht
      rcases ht with ⟨y, -, hfy⟩ | ht0
      · rw [ContinuousMap.coe_mk] at hfy
        have hval := congrArg Subtype.val hfy
        rw [coe_cantorIFS_zero, coe_halfUnitInterval] at hval
        linarith [unitInterval.le_one y]
      · exact one_ne_zero (ht1.symm.trans ht0)
    · rw [cantorWeights_one] at hlam1
      exact halfUnitInterval_ne_one hlam1
  have hne_top : A ≠ ⊤ := by
    intro htop
    apply hnot_half
    rw [htop]
    trivial
  have hne_dirac : ∀ x : unitInterval, A ≠ SaturatedHyperspace.singletonFiber x := by
    intro x hdir
    have h0' : ((0 : unitInterval), (1 : unitInterval)) ∈ SaturatedHyperspace.singletonFiber x :=
      hdir ▸ h01
    have h23' : (twoThirds, halfUnitInterval) ∈ SaturatedHyperspace.singletonFiber x :=
      hdir ▸ h23
    rw [SaturatedHyperspace.mem_singletonFiber_iff] at h0' h23'
    rcases h0' with h0x | h10
    · rcases h23' with h23x | hh0
      · have hval : (0 : ℝ) = 2 / 3 := by
          simpa [twoThirds] using congrArg Subtype.val (h0x.trans h23x.symm)
        norm_num at hval
      · exact halfUnitInterval_ne_zero hh0
    · exact one_ne_zero h10
  exact ⟨h01, h23, hnot_half, hne_top, hne_dirac⟩

/-- Joint intended-domain instantiation of existence, uniqueness, and non-degeneracy for
`MeasureTheory.cantorIFS` and `MeasureTheory.cantorWeights` across `TNorm.product`,
`TNorm.lukasiewicz`, and `TNorm.godel`. -/
theorem cantorIFS_invariant_witnesses :
    (∃! A : SaturatedHyperspace unitInterval,
        ifsPsi TNorm.product TNorm.continuous_product cantorIFS isContraction_cantorIFS
          cantorWeights sup_cantorWeights_eq_one A = A) ∧
    (∃! μ : IdempotentStarMeasure TNorm.product TNorm.continuous_product unitInterval,
        ifsPsiMeasure TNorm.product TNorm.continuous_product cantorIFS isContraction_cantorIFS
          cantorWeights sup_cantorWeights_eq_one μ = μ) ∧
    (∃! A : SaturatedHyperspace unitInterval,
        ifsPsi TNorm.lukasiewicz TNorm.continuous_lukasiewicz cantorIFS isContraction_cantorIFS
          cantorWeights sup_cantorWeights_eq_one A = A) ∧
    (∃! μ : IdempotentStarMeasure TNorm.lukasiewicz TNorm.continuous_lukasiewicz unitInterval,
        ifsPsiMeasure TNorm.lukasiewicz TNorm.continuous_lukasiewicz cantorIFS
          isContraction_cantorIFS cantorWeights sup_cantorWeights_eq_one μ = μ) ∧
    (∃! A : SaturatedHyperspace unitInterval,
        ifsPsi TNorm.godel TNorm.continuous_godel cantorIFS isContraction_cantorIFS
          cantorWeights sup_cantorWeights_eq_one A = A) ∧
    (∃! μ : IdempotentStarMeasure TNorm.godel TNorm.continuous_godel unitInterval,
        ifsPsiMeasure TNorm.godel TNorm.continuous_godel cantorIFS isContraction_cantorIFS
          cantorWeights sup_cantorWeights_eq_one μ = μ) :=
  ⟨existsUnique_invariant_saturatedHyperspace TNorm.product TNorm.continuous_product
      cantorIFS isContraction_cantorIFS cantorWeights sup_cantorWeights_eq_one,
    existsUnique_invariant_idempotentStarMeasure TNorm.product TNorm.continuous_product
      cantorIFS isContraction_cantorIFS cantorWeights sup_cantorWeights_eq_one,
    existsUnique_invariant_saturatedHyperspace TNorm.lukasiewicz TNorm.continuous_lukasiewicz
      cantorIFS isContraction_cantorIFS cantorWeights sup_cantorWeights_eq_one,
    existsUnique_invariant_idempotentStarMeasure TNorm.lukasiewicz TNorm.continuous_lukasiewicz
      cantorIFS isContraction_cantorIFS cantorWeights sup_cantorWeights_eq_one,
    existsUnique_invariant_saturatedHyperspace TNorm.godel TNorm.continuous_godel
      cantorIFS isContraction_cantorIFS cantorWeights sup_cantorWeights_eq_one,
    existsUnique_invariant_idempotentStarMeasure TNorm.godel TNorm.continuous_godel
      cantorIFS isContraction_cantorIFS cantorWeights sup_cantorWeights_eq_one⟩

/-- Non-degeneracy of any invariant idempotent $\ast$-measure $\mu$ for `MeasureTheory.cantorIFS`
and `MeasureTheory.cantorWeights`: $\mu$ is distinct from every Dirac $\ast$-measure $\delta_x$. -/
theorem cantorIFS_measure_nondegenerate (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {μ : IdempotentStarMeasure T hT unitInterval}
    (hμ : ifsPsiMeasure T hT cantorIFS isContraction_cantorIFS
      cantorWeights sup_cantorWeights_eq_one μ = μ) :
    ∀ x : unitInterval, μ ≠ IdempotentStarMeasure.dirac x := by
  have hA : ifsPsi T hT cantorIFS isContraction_cantorIFS
      cantorWeights sup_cantorWeights_eq_one μ.toSaturatedHyperspace =
      μ.toSaturatedHyperspace := by
    rw [← toSaturatedHyperspace_ifsPsiMeasure, hμ]
  have hnondeg := (cantorIFS_attractor_nondegenerate T hT hA).2.2.2.2
  intro x hx
  apply hnondeg x
  rw [hx, IdempotentStarMeasure.toSaturatedHyperspace_dirac]

end Witnesses

end MeasureTheory
