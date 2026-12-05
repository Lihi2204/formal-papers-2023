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

public import PaperLib.MeasureTheory.Measure.StarMeasure.SaturatedHyperspace
public import PaperLib.Topology.Hyperspace.Vietoris
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Lattice
import Mathlib.Topology.UrysohnsLemma

/-!
# Preliminaries: Idempotent *-Measures and Saturated Hyperspaces

Formalization of Section 2 (`Preliminaries`) of Nataliya Mazurenko, Khrystyna Sukhorukova, and
Mykhailo Zarichnyi, *Invariant idempotent *-measures* (`arXiv:2312.05007`,
`main.tex`, lines 128–210).

## Main declarations

- **Section 2.1 ($\ast$-measures, lines 130–161)**:
  - `TNorm`, `TNorm.smulCMap`, `MeasureTheory.IsIdempotentStarMeasure`,
    `MeasureTheory.IdempotentStarMeasure`: continuous triangular norms on $[0, 1]$ and
    idempotent $\ast$-measures $M^\ast(X)$.
  - `MeasureTheory.weakStarBasicOpen_eq`, `MeasureTheory.weakStarBasicOpen_eq_dist`,
    `MeasureTheory.weakStarBasicOpen_isBasis`, `MeasureTheory.weakStarBasicOpen_isBasis_pos`:
    formula and topological basis property for weak* basic neighborhoods
    $O\langle\mu; \varphi_1, \dots, \varphi_n; \varepsilon\rangle$.
  - `MeasureTheory.starMeasure_compactHausdorff`, `MeasureTheory.starMeasure_map_functorial`:
    compactness, Hausdorffness, and covariant functoriality of
    `MeasureTheory.idempotentStarMeasureFunctor` on `CompHaus`.
- **Section 2.2 (Hyperspaces, lines 163–210)**:
  - `Metric.nonemptyCompacts_vietorisBasic_eq`, `Metric.nonemptyCompacts_vietorisBasic_isBasis`,
    `Metric.nonemptyCompacts_metricTopology_eq_vietoris`, `Metric.nonemptyCompacts_dist_eq`,
    `Metric.nonemptyCompacts_hausdorffDist_eq`: Vietoris basis on
    `TopologicalSpace.NonemptyCompacts`, agreement of the Hausdorff metric topology with the
    Vietoris topology, and explicit Hausdorff metric formula.
  - `Metric.hausdorffDist_le_diam_of_image_snd_eq`, `Metric.dist_le_diam_of_image_snd_eq`:
    Lemma 2.1, bounding $d_H(A, B) \le \mathrm{diam}(X)$ for compact sets
    $A, B \in \exp(X \times Y)$ with equal second-coordinate projections.
  - `MeasureTheory.nonemptyCompacts_map_functorial`,
    `MeasureTheory.saturatedHyperspace_axioms_iff`,
    `MeasureTheory.saturatedHyperspace_map_functorial`,
    `MeasureTheory.starMeasure_iso_saturatedHyperspace`,
    `MeasureTheory.smulTNorm_eq`, `MeasureTheory.smulTNorm_zero_mem_and_saturated`:
    direct-image map $\exp f$ (`TopologicalSpace.NonemptyCompacts.map`), saturated hyperspaces
    $\bar{M}(X)$ (`MeasureTheory.SaturatedHyperspace`), pushforward functor
    `MeasureTheory.saturatedHyperspaceFunctor`, Sukhorukova's functorial isomorphism
    `MeasureTheory.saturatedHyperspaceFunctorIsoIdempotentStarMeasure` and homeomorphism
    `MeasureTheory.SaturatedHyperspace.homeomorphIdempotentStarMeasure`, and continuous t-norm
    scaling $r \bar{\ast} A$ (`MeasureTheory.smulTNorm`).
- **Intended-domain sanity checks and sharpness witnesses**:
  - `Metric.diam_unitInterval_univ`, `Metric.hausdorffDist_unitInterval_pair_witness`,
    `MeasureTheory.dist_singletonFiber_zero_one`,
    `Metric.not_hausdorffDist_le_diam_of_image_snd_ne`.

## Source correspondence

From `main.tex` (`arXiv:2312.05007`, Section 2, lines 128–210):

- Section 2.1 (`\ast`-measures, lines 130–161):
  - Continuous t-norm and idempotent $\ast$-measure $M^\ast(X)$ (lines 132–143):
    `TNorm`, `TNorm.smulCMap`, `MeasureTheory.IsIdempotentStarMeasure`,
    `MeasureTheory.IdempotentStarMeasure`.
  - Weak* basic neighborhoods $O\langle\mu; \varphi_1, \dots, \varphi_n; \varepsilon\rangle$ and
    weak* topology basis (lines 147–150): `IdempotentStarMeasure.weakStarBasicOpen`,
    `MeasureTheory.weakStarBasicOpen_eq`, `MeasureTheory.weakStarBasicOpen_eq_dist`,
    `MeasureTheory.weakStarBasicOpen_isBasis`, `MeasureTheory.weakStarBasicOpen_isBasis_pos`.
  - Pushforward $M^\ast(f)$ and functor $M^\ast : \mathbf{Comp} \to \mathbf{Comp}$
    (lines 153–161): `IdempotentStarMeasure.map`, `MeasureTheory.idempotentStarMeasureFunctor`,
    `MeasureTheory.starMeasure_compactHausdorff`, `MeasureTheory.starMeasure_map_functorial`.
- Section 2.2 (`Hyperspaces`, lines 163–210):
  - Vietoris topology basis on $\exp X$ (lines 163–165):
    `TopologicalSpace.NonemptyCompacts.vietorisBasic`,
    `TopologicalSpace.NonemptyCompacts.isTopologicalBasis_vietorisBasicBasis`,
    `Metric.nonemptyCompacts_vietorisBasic_eq`, `Metric.nonemptyCompacts_vietorisBasic_isBasis`.
  - Hausdorff metric and Vietoris coincidence on $\exp X$ (lines 166–170):
    `Metric.nonemptyCompacts_metricTopology_eq_vietoris`, `Metric.nonemptyCompacts_dist_eq`,
    `Metric.nonemptyCompacts_hausdorffDist_eq`.
  - Lemma 2.1 (`\label{prod}`, lines 172–175):
    `Metric.hausdorffDist_le_diam_of_image_snd_eq`, `Metric.dist_le_diam_of_image_snd_eq`,
    `Metric.diam_unitInterval_univ`, `Metric.hausdorffDist_unitInterval_pair_witness`,
    `Metric.not_hausdorffDist_le_diam_of_image_snd_ne`.
  - Hyperspace map $\exp f$ (line 185): `TopologicalSpace.NonemptyCompacts.map`,
    `MeasureTheory.nonemptyCompacts_map_functorial`.
  - Saturated hyperspace $\bar{M}(X)$, pushforward $\bar{M}(f)$, and functor $\bar{M}$
    (lines 192–204): `MeasureTheory.SaturatedHyperspace`,
    `MeasureTheory.saturatedHyperspace_axioms_iff`, `MeasureTheory.SaturatedHyperspace.map`,
    `MeasureTheory.saturatedHyperspaceFunctor`, `MeasureTheory.saturatedHyperspace_map_functorial`,
    `MeasureTheory.dist_singletonFiber_zero_one`.
  - Functorial isomorphism $M^\ast \cong \bar{M}$ (line 206):
    `MeasureTheory.saturatedHyperspaceFunctorIsoIdempotentStarMeasure`,
    `MeasureTheory.SaturatedHyperspace.homeomorphIdempotentStarMeasure`,
    `MeasureTheory.starMeasure_iso_saturatedHyperspace`.
  - Scalar action $r \bar{\ast} A$ (line 209): `MeasureTheory.smulTNorm`,
    `MeasureTheory.smulTNorm_eq`, `MeasureTheory.smulTNorm_zero_mem_and_saturated`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

open CategoryTheory Set TopologicalSpace unitInterval PaperLib.MeasureTheory

namespace TNorm

/-- Continuous scalar multiplication $r \ast \varphi$ along a continuous t-norm $T$. -/
def smulCMap (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X : Type*} [TopologicalSpace X] (r : unitInterval) (φ : C(X, unitInterval)) :
    C(X, unitInterval) :=
  ⟨fun x ↦ T r (φ x), hT.comp (continuous_const.prodMk φ.continuous)⟩

@[simp]
lemma smulCMap_apply (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X : Type*} [TopologicalSpace X] (r : unitInterval) (φ : C(X, unitInterval)) (x : X) :
    T.smulCMap hT r φ x = T r (φ x) := rfl

end TNorm

namespace MeasureTheory

/-- Predicate characterizing an idempotent $\ast$-measure on $C(X, [0, 1])$. -/
def IsIdempotentStarMeasure (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X : Type*} [TopologicalSpace X] (μ : C(X, unitInterval) → unitInterval) : Prop :=
  (∀ c : unitInterval, μ (ContinuousMap.const X c) = c) ∧
  (∀ (r : unitInterval) (φ : C(X, unitInterval)), μ (T.smulCMap hT r φ) = T r (μ φ)) ∧
  (∀ φ ψ : C(X, unitInterval), μ (φ ⊔ ψ) = μ φ ⊔ μ ψ)

/-- Bundled idempotent $\ast$-measure $\mu \in M^\ast(X)$ for a continuous t-norm $T$. -/
structure IdempotentStarMeasure (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (X : Type*) [TopologicalSpace X] where
  /-- Underlying functional $C(X, [0, 1]) \to [0, 1]$. -/
  toFun : C(X, unitInterval) → unitInterval
  /-- Preservation of constants. -/
  map_const' : ∀ c : unitInterval, toFun (ContinuousMap.const X c) = c
  /-- Homogeneity under `T.smulCMap`. -/
  map_smulCMap' : ∀ (r : unitInterval) (φ : C(X, unitInterval)),
    toFun (T.smulCMap hT r φ) = T r (toFun φ)
  /-- Preservation of pointwise suprema. -/
  map_sup' : ∀ φ ψ : C(X, unitInterval), toFun (φ ⊔ ψ) = toFun φ ⊔ toFun ψ

namespace IdempotentStarMeasure

section Basic

variable {T : TNorm} {hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2)}
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

instance instFunLike : FunLike (IdempotentStarMeasure T hT X) C(X, unitInterval) unitInterval where
  coe := IdempotentStarMeasure.toFun
  coe_injective μ ν h := by cases μ; cases ν; congr

@[ext]
lemma ext {μ ν : IdempotentStarMeasure T hT X} (h : ∀ φ, μ φ = ν φ) : μ = ν :=
  DFunLike.ext μ ν h

@[simp]
lemma map_const (μ : IdempotentStarMeasure T hT X) (c : unitInterval) :
    μ (ContinuousMap.const X c) = c := μ.map_const' c

@[simp]
lemma map_smulCMap (μ : IdempotentStarMeasure T hT X) (r : unitInterval)
    (φ : C(X, unitInterval)) : μ (T.smulCMap hT r φ) = T r (μ φ) := μ.map_smulCMap' r φ

@[simp]
lemma map_sup (μ : IdempotentStarMeasure T hT X) (φ ψ : C(X, unitInterval)) :
    μ (φ ⊔ ψ) = μ φ ⊔ μ ψ := μ.map_sup' φ ψ

lemma monotone (μ : IdempotentStarMeasure T hT X) :
    Monotone (μ : C(X, unitInterval) → unitInterval) := fun φ ψ hφψ ↦ by
  calc μ φ ≤ μ φ ⊔ μ ψ := le_sup_left
    _ = μ (φ ⊔ ψ) := (μ.map_sup φ ψ).symm
    _ = μ ψ := by rw [sup_eq_right.mpr hφψ]

lemma map_finset_sup' (μ : IdempotentStarMeasure T hT X) {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) (f : ι → C(X, unitInterval)) :
    μ (s.sup' hs f) = s.sup' hs (fun i ↦ μ (f i)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i t ht hne ih =>
    rw [Finset.sup'_cons (H := hne), Finset.sup'_cons (H := hne), μ.map_sup, ih]

lemma nonempty_of_idempotentStarMeasure (μ : IdempotentStarMeasure T hT X) : Nonempty X := by
  by_contra h
  have h01 : ContinuousMap.const X (0 : unitInterval) =
      ContinuousMap.const X (1 : unitInterval) := by
    ext x; exact (h ⟨x⟩).elim
  exact zero_ne_one ((μ.map_const 0).symm.trans (by rw [h01, μ.map_const]))

/-- Dirac idempotent $\ast$-measure $\delta_x(\varphi) = \varphi(x)$. -/
def dirac (x : X) : IdempotentStarMeasure T hT X where
  toFun φ := φ x
  map_const' _ := rfl
  map_smulCMap' _ _ := rfl
  map_sup' _ _ := rfl

@[simp]
lemma dirac_apply (x : X) (φ : C(X, unitInterval)) :
    (dirac (T := T) (hT := hT) x) φ = φ x := rfl

/-- Pushforward $M^\ast(f)\mu$ of an idempotent $\ast$-measure along $f : C(X, Y)$. -/
def map (f : C(X, Y)) (μ : IdempotentStarMeasure T hT X) : IdempotentStarMeasure T hT Y where
  toFun φ := μ (φ.comp f)
  map_const' c := μ.map_const c
  map_smulCMap' r φ := μ.map_smulCMap r (φ.comp f)
  map_sup' φ ψ := μ.map_sup (φ.comp f) (ψ.comp f)

@[simp]
lemma map_apply (f : C(X, Y)) (μ : IdempotentStarMeasure T hT X) (φ : C(Y, unitInterval)) :
    μ.map f φ = μ (φ.comp f) := rfl

lemma map_id (μ : IdempotentStarMeasure T hT X) : μ.map (ContinuousMap.id X) = μ := by
  ext φ; rfl

lemma map_comp (g : C(Y, Z)) (f : C(X, Y)) (μ : IdempotentStarMeasure T hT X) :
    μ.map (g.comp f) = (μ.map f).map g := by
  ext φ; rfl

/-- Weak* topology on `IdempotentStarMeasure T hT X`. -/
instance instTopologicalSpace : TopologicalSpace (IdempotentStarMeasure T hT X) :=
  TopologicalSpace.induced (fun μ : IdempotentStarMeasure T hT X ↦
    (μ : C(X, unitInterval) → unitInterval)) inferInstance

lemma isEmbedding_coe :
    Topology.IsEmbedding (fun μ : IdempotentStarMeasure T hT X ↦
      (μ : C(X, unitInterval) → unitInterval)) :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

@[continuity, fun_prop]
lemma continuous_eval (φ : C(X, unitInterval)) :
    Continuous (fun μ : IdempotentStarMeasure T hT X ↦ μ φ) :=
  (continuous_apply φ).comp isEmbedding_coe.continuous

instance instT2Space : T2Space (IdempotentStarMeasure T hT X) :=
  isEmbedding_coe.t2Space

lemma range_coe :
    Set.range (fun μ : IdempotentStarMeasure T hT X ↦
      (μ : C(X, unitInterval) → unitInterval)) =
    {f : C(X, unitInterval) → unitInterval | IsIdempotentStarMeasure T hT f} := by
  ext f
  exact ⟨fun ⟨μ, h⟩ ↦ h ▸ ⟨μ.map_const', μ.map_smulCMap', μ.map_sup'⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨f, h1, h2, h3⟩, rfl⟩⟩

lemma isClosed_range_coe :
    IsClosed (Set.range (fun μ : IdempotentStarMeasure T hT X ↦
      (μ : C(X, unitInterval) → unitInterval))) := by
  rw [range_coe]
  have h1 : IsClosed {f : C(X, unitInterval) → unitInterval |
      ∀ c : unitInterval, f (ContinuousMap.const X c) = c} := by
    rw [show {f : C(X, unitInterval) → unitInterval |
        ∀ c : unitInterval, f (ContinuousMap.const X c) = c} =
        ⋂ c : unitInterval, {f | f (ContinuousMap.const X c) = c} by ext f; simp]
    exact isClosed_iInter fun c ↦ isClosed_eq (continuous_apply _) continuous_const
  have h2 : IsClosed {f : C(X, unitInterval) → unitInterval |
      ∀ (r : unitInterval) (φ : C(X, unitInterval)), f (T.smulCMap hT r φ) = T r (f φ)} := by
    rw [show {f : C(X, unitInterval) → unitInterval |
        ∀ (r : unitInterval) (φ : C(X, unitInterval)), f (T.smulCMap hT r φ) = T r (f φ)} =
        ⋂ r : unitInterval, ⋂ φ : C(X, unitInterval),
          {f | f (T.smulCMap hT r φ) = T r (f φ)} by ext f; simp]
    refine isClosed_iInter fun r ↦ isClosed_iInter fun φ ↦
      isClosed_eq (continuous_apply _) (hT.comp (continuous_const.prodMk (continuous_apply φ)))
  have h3 : IsClosed {f : C(X, unitInterval) → unitInterval |
      ∀ φ ψ : C(X, unitInterval), f (φ ⊔ ψ) = f φ ⊔ f ψ} := by
    rw [show {f : C(X, unitInterval) → unitInterval |
        ∀ φ ψ : C(X, unitInterval), f (φ ⊔ ψ) = f φ ⊔ f ψ} =
        ⋂ φ : C(X, unitInterval), ⋂ ψ : C(X, unitInterval),
          {f | f (φ ⊔ ψ) = f φ ⊔ f ψ} by ext f; simp]
    refine isClosed_iInter fun φ ↦ isClosed_iInter fun ψ ↦
      isClosed_eq (continuous_apply _) ((continuous_apply φ).sup (continuous_apply ψ))
  have heq : {f : C(X, unitInterval) → unitInterval | IsIdempotentStarMeasure T hT f} =
      ({f | ∀ c : unitInterval, f (ContinuousMap.const X c) = c} ∩
       {f | ∀ (r : unitInterval) (φ : C(X, unitInterval)), f (T.smulCMap hT r φ) = T r (f φ)}) ∩
      {f | ∀ φ ψ : C(X, unitInterval), f (φ ⊔ ψ) = f φ ⊔ f ψ} := by
    ext f; simp [IsIdempotentStarMeasure, and_assoc]
  rw [heq]
  exact (h1.inter h2).inter h3

instance instCompactSpace : CompactSpace (IdempotentStarMeasure T hT X) :=
  ⟨(isEmbedding_coe (T := T) (hT := hT) (X := X)).isCompact_iff.mpr <| by
    rw [Set.image_univ]; exact isClosed_range_coe.isCompact⟩

/-- Weak* basic neighborhood $O\langle\mu; \varphi_1, \dots, \varphi_n; \varepsilon\rangle$. -/
def weakStarBasicOpen (μ : IdempotentStarMeasure T hT X) {n : ℕ}
    (φ : Fin n → C(X, unitInterval)) (ε : ℝ) : Set (IdempotentStarMeasure T hT X) :=
  {ν | ∀ i, |(μ (φ i) : ℝ) - (ν (φ i) : ℝ)| < ε}

lemma weakStarBasicOpen_def (μ : IdempotentStarMeasure T hT X) {n : ℕ}
    (φ : Fin n → C(X, unitInterval)) (ε : ℝ) :
    μ.weakStarBasicOpen φ ε =
      {ν : IdempotentStarMeasure T hT X |
        ∀ i, |(μ (φ i) : ℝ) - (ν (φ i) : ℝ)| < ε} := rfl

lemma mem_weakStarBasicOpen_iff {μ ν : IdempotentStarMeasure T hT X} {n : ℕ}
    {φ : Fin n → C(X, unitInterval)} {ε : ℝ} :
    ν ∈ μ.weakStarBasicOpen φ ε ↔ ∀ i, |(μ (φ i) : ℝ) - (ν (φ i) : ℝ)| < ε := Iff.rfl

lemma mem_weakStarBasicOpen_self (μ : IdempotentStarMeasure T hT X) {n : ℕ}
    (φ : Fin n → C(X, unitInterval)) {ε : ℝ} (hε : 0 < ε) :
    μ ∈ μ.weakStarBasicOpen φ ε := fun _ ↦ by simpa using hε

lemma isOpen_weakStarBasicOpen (μ : IdempotentStarMeasure T hT X) {n : ℕ}
    (φ : Fin n → C(X, unitInterval)) (ε : ℝ) :
    IsOpen (μ.weakStarBasicOpen φ ε) := by
  have heq : μ.weakStarBasicOpen φ ε =
      ⋂ i : Fin n, (fun ν : IdempotentStarMeasure T hT X ↦ ν (φ i)) ⁻¹'
        Metric.ball (μ (φ i)) ε := by
    ext ν
    simp only [mem_weakStarBasicOpen_iff, Set.mem_iInter, Set.mem_preimage, Metric.mem_ball,
      Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ Metric.isOpen_ball.preimage (continuous_eval (φ i))

theorem isTopologicalBasis_weakStarBasicOpen :
    TopologicalSpace.IsTopologicalBasis
      {B : Set (IdempotentStarMeasure T hT X) |
        ∃ (μ : IdempotentStarMeasure T hT X) (n : ℕ)
          (φ : Fin n → C(X, unitInterval)) (ε : ℝ),
          0 < ε ∧ B = μ.weakStarBasicOpen φ ε} := by
  refine isTopologicalBasis_of_isOpen_of_nhds
    (fun _ ⟨μ, _, φ, ε, _, hB⟩ ↦ hB ▸ isOpen_weakStarBasicOpen μ φ ε) fun μ U hμU hU ↦ ?_
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hV, rfl⟩ := hU
  rw [isOpen_pi_iff] at hV
  obtain ⟨s, t, ht, hsub⟩ := hV (μ : C(X, unitInterval) → unitInterval) hμU
  have hball : ∀ φ ∈ s, ∃ r : ℝ, 0 < r ∧ Metric.ball (μ φ) r ⊆ t φ := fun φ hφ ↦
    Metric.isOpen_iff.mp (ht φ hφ).1 (μ φ) (ht φ hφ).2
  choose r hr_pos hr_sub using hball
  let e : Fin s.card ≃ s := s.equivFin.symm
  let φ : Fin s.card → C(X, unitInterval) := fun i ↦ (e i).1
  let ε : ℝ := if hs : s.Nonempty then s.attach.inf' hs.attach (fun x ↦ r x.1 x.2) else 1
  have hε_pos : 0 < ε := by
    dsimp [ε]
    split_ifs with hs
    · exact (Finset.lt_inf'_iff hs.attach).mpr fun x _ ↦ hr_pos x.1 x.2
    · exact zero_lt_one
  refine ⟨μ.weakStarBasicOpen φ ε, ⟨μ, s.card, φ, ε, hε_pos, rfl⟩,
    mem_weakStarBasicOpen_self μ φ hε_pos, fun ν hν ↦ hsub fun ψ hψ ↦ ?_⟩
  have hε_le : ε ≤ r ψ hψ := by
    simp only [ε, show s.Nonempty from ⟨ψ, hψ⟩, ↓reduceDIte]
    exact Finset.inf'_le (f := fun x : {x // x ∈ s} ↦ r x.1 x.2) (Finset.mem_attach s ⟨ψ, hψ⟩)
  apply hr_sub ψ hψ
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
  have hi := hν (e.symm ⟨ψ, hψ⟩)
  rw [show φ (e.symm ⟨ψ, hψ⟩) = ψ from congrArg Subtype.val (e.apply_symm_apply ⟨ψ, hψ⟩)] at hi
  exact hi.trans_le hε_le

@[continuity, fun_prop]
theorem continuous_map (f : C(X, Y)) : Continuous (map (T := T) (hT := hT) f) := by
  rw [isEmbedding_coe.continuous_iff, continuous_pi_iff]
  exact fun φ ↦ continuous_eval (φ.comp f)

/-- Bundled continuous pushforward map on `IdempotentStarMeasure`. -/
def continuousMap (f : C(X, Y)) :
    C(IdempotentStarMeasure T hT X, IdempotentStarMeasure T hT Y) :=
  ⟨map f, continuous_map f⟩

end Basic

end IdempotentStarMeasure

/-- Covariant endofunctor $M^\ast : \mathbf{CompHaus} \to \mathbf{CompHaus}$. -/
def idempotentStarMeasureFunctor (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2)) :
    CompHaus.{u} ⥤ CompHaus.{u} where
  obj X := CompHaus.of (IdempotentStarMeasure T hT X)
  map f := CompHausLike.ofHom _ (IdempotentStarMeasure.continuousMap f.hom.hom)
  map_id _ := ConcreteCategory.hom_ext _ _ IdempotentStarMeasure.map_id
  map_comp f g := ConcreteCategory.hom_ext _ _ (IdempotentStarMeasure.map_comp g.hom.hom f.hom.hom)

end MeasureTheory

section SukhorukovaRepresentation

/-- Maximum value of a continuous $[0, 1]$-valued function on a nonempty compact set. -/
noncomputable def maxOnCompact {α : Type*} [TopologicalSpace α]
    (K : NonemptyCompacts α) (g : C(α, unitInterval)) : unitInterval :=
  g (K.isCompact.exists_isMaxOn K.nonempty g.continuous.continuousOn).choose

private lemma exists_mem_maxOnCompact {α : Type*} [TopologicalSpace α]
    (K : NonemptyCompacts α) (g : C(α, unitInterval)) :
    ∃ p ∈ K, g p = maxOnCompact K g :=
  ⟨_, (K.isCompact.exists_isMaxOn K.nonempty g.continuous.continuousOn).choose_spec.1, rfl⟩

private lemma le_maxOnCompact {α : Type*} [TopologicalSpace α]
    (K : NonemptyCompacts α) (g : C(α, unitInterval)) {p : α} (hp : p ∈ K) :
    g p ≤ maxOnCompact K g :=
  (K.isCompact.exists_isMaxOn K.nonempty g.continuous.continuousOn).choose_spec.2 hp

private lemma maxOnCompact_le_iff {α : Type*} [TopologicalSpace α]
    (K : NonemptyCompacts α) (g : C(α, unitInterval)) {c : unitInterval} :
    maxOnCompact K g ≤ c ↔ ∀ p ∈ K, g p ≤ c :=
  ⟨fun h _ hp ↦ (le_maxOnCompact K g hp).trans h,
    fun h ↦ let ⟨p, hp, hgp⟩ := exists_mem_maxOnCompact K g; hgp ▸ h p hp⟩

private lemma maxOnCompact_lt_iff {α : Type*} [TopologicalSpace α]
    (K : NonemptyCompacts α) (g : C(α, unitInterval)) {c : unitInterval} :
    maxOnCompact K g < c ↔ ∀ p ∈ K, g p < c :=
  ⟨fun h _ hp ↦ (le_maxOnCompact K g hp).trans_lt h,
    fun h ↦ let ⟨p, hp, hgp⟩ := exists_mem_maxOnCompact K g; hgp ▸ h p hp⟩

private lemma lt_maxOnCompact_iff {α : Type*} [TopologicalSpace α]
    (K : NonemptyCompacts α) (g : C(α, unitInterval)) {c : unitInterval} :
    c < maxOnCompact K g ↔ ∃ p ∈ K, c < g p :=
  ⟨fun h ↦ let ⟨p, hp, hgp⟩ := exists_mem_maxOnCompact K g; ⟨p, hp, hgp.symm ▸ h⟩,
    fun ⟨_, hp, hgp⟩ ↦ hgp.trans_le (le_maxOnCompact K g hp)⟩

private lemma continuous_maxOnCompact {α : Type*} [TopologicalSpace α] (g : C(α, unitInterval)) :
    Continuous (fun K : NonemptyCompacts α ↦ maxOnCompact K g) := by
  rw [continuous_def]
  refine OrderTopology.topology_eq_generate_intervals (α := unitInterval) ▸ ?_
  intro s hs
  induction hs with
  | basic t ht =>
    rcases ht with ⟨a, rfl | rfl⟩
    · rw [show (fun K : NonemptyCompacts α ↦ maxOnCompact K g) ⁻¹' Set.Ioi a =
          NonemptyCompacts.vietorisLower (g ⁻¹' Set.Ioi a) by
        ext K; simp [lt_maxOnCompact_iff, NonemptyCompacts.mem_vietorisLower_iff, Set.Nonempty]]
      exact NonemptyCompacts.isOpen_vietorisLower (isOpen_Ioi.preimage g.continuous)
    · rw [show (fun K : NonemptyCompacts α ↦ maxOnCompact K g) ⁻¹' Set.Iio a =
          NonemptyCompacts.vietorisUpper (g ⁻¹' Set.Iio a) by
        ext K; simp [maxOnCompact_lt_iff, NonemptyCompacts.mem_vietorisUpper_iff, Set.subset_def]]
      exact NonemptyCompacts.isOpen_vietorisUpper (isOpen_Iio.preimage g.continuous)
  | univ => exact isOpen_univ
  | inter _ _ _ _ ih₁ ih₂ => exact ih₁.inter ih₂
  | sUnion _ _ ih => rw [Set.preimage_sUnion]; exact isOpen_biUnion ih

private lemma urysohn_unitInterval {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {s t : Set X} (hs : IsClosed s) (ht : IsClosed t) (hd : Disjoint s t) :
    ∃ φ : C(X, unitInterval), (∀ x ∈ s, φ x = 0) ∧ (∀ x ∈ t, φ x = 1) := by
  obtain ⟨f, hfs, hft, hf01⟩ := exists_continuous_zero_one_of_isClosed hs ht hd
  exact ⟨⟨fun x ↦ ⟨f x, hf01 x⟩, f.continuous.subtype_mk _⟩,
    fun x hx ↦ Subtype.ext (hfs hx), fun x hx ↦ Subtype.ext (hft hx)⟩

namespace PaperLib.MeasureTheory.SaturatedHyperspace

/-- Continuous integrand $(x, t) \mapsto T(t, \varphi(x))$ on $X \times [0, 1]$. -/
def tNormEvalCMap (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X : Type*} [TopologicalSpace X] (φ : C(X, unitInterval)) :
    C(X × unitInterval, unitInterval) :=
  ⟨fun p ↦ T p.2 (φ p.1), hT.comp (continuous_snd.prodMk (φ.continuous.comp continuous_fst))⟩

/-- Sukhorukova's representation map $\bar{M}(X) \to M^\ast(X)$. -/
noncomputable def toIdempotentStarMeasure (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X : Type*} [TopologicalSpace X] (A : SaturatedHyperspace X) :
    _root_.MeasureTheory.IdempotentStarMeasure T hT X where
  toFun φ := maxOnCompact A.toNonemptyCompacts (tNormEvalCMap T hT φ)
  map_const' c := by
    refine le_antisymm ((maxOnCompact_le_iff _ _).mpr fun p _ ↦ T.le_right p.2 c) ?_
    obtain ⟨x, hx⟩ := A.exists_mem_one
    simpa [tNormEvalCMap, T.one_left] using le_maxOnCompact A.toNonemptyCompacts
      (tNormEvalCMap T hT (ContinuousMap.const X c))
      (SaturatedHyperspace.mem_toNonemptyCompacts.mpr hx)
  map_smulCMap' r φ := by
    refine le_antisymm ((maxOnCompact_le_iff _ _).mpr fun p hp ↦ ?_) ?_
    · calc T p.2 (T r (φ p.1)) = T r (T p.2 (φ p.1)) := by rw [← T.assoc, T.comm p.2 r, T.assoc]
        _ ≤ T r (maxOnCompact A.toNonemptyCompacts (tNormEvalCMap T hT φ)) :=
          T.mono_right r (le_maxOnCompact A.toNonemptyCompacts (tNormEvalCMap T hT φ) hp)
    · obtain ⟨p, hp, hgp⟩ := exists_mem_maxOnCompact A.toNonemptyCompacts (tNormEvalCMap T hT φ)
      rw [← hgp]
      have heq : T r (T p.2 (φ p.1)) = T p.2 (T r (φ p.1)) := by
        rw [← T.assoc, T.comm r p.2, T.assoc]
      exact heq.le.trans (le_maxOnCompact A.toNonemptyCompacts
        (tNormEvalCMap T hT (T.smulCMap hT r φ)) hp)
  map_sup' φ ψ := by
    refine le_antisymm ((maxOnCompact_le_iff _ _).mpr fun p hp ↦ ?_)
      (sup_le ((maxOnCompact_le_iff _ _).mpr fun p hp ↦ ?_)
        ((maxOnCompact_le_iff _ _).mpr fun p hp ↦ ?_))
    · have hsp : T p.2 ((φ ⊔ ψ) p.1) = T p.2 (φ p.1) ⊔ T p.2 (ψ p.1) :=
        (T.mono_right p.2).map_sup (φ p.1) (ψ p.1)
      exact hsp.le.trans (sup_le_sup (le_maxOnCompact _ (tNormEvalCMap T hT φ) hp)
        (le_maxOnCompact _ (tNormEvalCMap T hT ψ) hp))
    · exact (T.mono_right p.2 (le_sup_left : φ p.1 ≤ (φ ⊔ ψ) p.1)).trans
        (le_maxOnCompact _ (tNormEvalCMap T hT (φ ⊔ ψ)) hp)
    · exact (T.mono_right p.2 (le_sup_right : ψ p.1 ≤ (φ ⊔ ψ) p.1)).trans
        (le_maxOnCompact _ (tNormEvalCMap T hT (φ ⊔ ψ)) hp)

lemma le_toIdempotentStarMeasure (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X : Type*} [TopologicalSpace X] (A : SaturatedHyperspace X)
    (φ : C(X, unitInterval)) {p : X × unitInterval} (hp : p ∈ A) :
    T p.2 (φ p.1) ≤ A.toIdempotentStarMeasure T hT φ :=
  le_maxOnCompact A.toNonemptyCompacts (tNormEvalCMap T hT φ)
    (SaturatedHyperspace.mem_toNonemptyCompacts.mpr hp)

lemma toIdempotentStarMeasure_le_iff (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X : Type*} [TopologicalSpace X] (A : SaturatedHyperspace X)
    (φ : C(X, unitInterval)) {c : unitInterval} :
    A.toIdempotentStarMeasure T hT φ ≤ c ↔ ∀ p ∈ A, T p.2 (φ p.1) ≤ c :=
  maxOnCompact_le_iff A.toNonemptyCompacts (tNormEvalCMap T hT φ)

lemma exists_mem_toIdempotentStarMeasure (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X : Type*} [TopologicalSpace X] (A : SaturatedHyperspace X)
    (φ : C(X, unitInterval)) :
    ∃ p ∈ A, T p.2 (φ p.1) = A.toIdempotentStarMeasure T hT φ :=
  exists_mem_maxOnCompact A.toNonemptyCompacts (tNormEvalCMap T hT φ)

@[continuity, fun_prop]
theorem continuous_toIdempotentStarMeasure (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X : Type*} [TopologicalSpace X] :
    Continuous (toIdempotentStarMeasure T hT (X := X)) := by
  rw [_root_.MeasureTheory.IdempotentStarMeasure.isEmbedding_coe.continuous_iff, continuous_pi_iff]
  exact fun φ ↦ (continuous_maxOnCompact (tNormEvalCMap T hT φ)).comp
    SaturatedHyperspace.continuous_toNonemptyCompacts

theorem toIdempotentStarMeasure_map (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (f : C(X, Y)) (A : SaturatedHyperspace X) :
    (A.map f).toIdempotentStarMeasure T hT = (A.toIdempotentStarMeasure T hT).map f := by
  apply _root_.MeasureTheory.IdempotentStarMeasure.ext
  intro φ
  refine le_antisymm ((toIdempotentStarMeasure_le_iff T hT _ _).mpr ?_) ?_
  · rintro ⟨y, t⟩ hyt
    rcases SaturatedHyperspace.mem_map_iff.mp hyt with ⟨x, hxt, rfl⟩ | rfl
    · exact le_toIdempotentStarMeasure T hT A (φ.comp f) hxt
    · rw [T.zero_left]; exact unitInterval.nonneg _
  · rw [_root_.MeasureTheory.IdempotentStarMeasure.map_apply, toIdempotentStarMeasure_le_iff]
    rintro ⟨x, t⟩ hxt
    exact le_toIdempotentStarMeasure T hT (A.map f) φ (p := (f x, t))
      (SaturatedHyperspace.mem_map_iff.mpr (Or.inl ⟨x, hxt, rfl⟩))

theorem toIdempotentStarMeasure_iSupSmulTNorm_map (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [Fintype ι] [Nonempty ι] (lam : ι → unitInterval)
    (hlam : Finset.univ.sup' Finset.univ_nonempty lam = 1)
    (f : ι → C(X, Y)) (A : SaturatedHyperspace X) (φ : C(Y, unitInterval)) :
    (iSupSmulTNorm T hT lam hlam (fun i ↦ A.map (f i))).toIdempotentStarMeasure T hT φ =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ T (lam i) ((A.toIdempotentStarMeasure T hT).map (f i) φ)) := by
  refine le_antisymm ((toIdempotentStarMeasure_le_iff T hT _ _).mpr ?_)
    (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
  · rintro ⟨y, s⟩ hys
    rcases (SaturatedHyperspace.mem_iSupSmulTNorm_iff T hT lam hlam _).mp hys with ⟨i, hi⟩
    rcases (mem_smulTNorm_iff T hT).mp hi with ⟨t, hyt, rfl⟩
    have hle : T t (φ y) ≤ (A.toIdempotentStarMeasure T hT).map (f i) φ := by
      rw [← toIdempotentStarMeasure_map]; exact le_toIdempotentStarMeasure T hT (A.map (f i)) φ hyt
    calc T (T (lam i) t) (φ y) = T (lam i) (T t (φ y)) := T.assoc _ _ _
      _ ≤ T (lam i) ((A.toIdempotentStarMeasure T hT).map (f i) φ) := T.mono_right _ hle
      _ ≤ _ := Finset.le_sup'
          (f := fun j ↦ T (lam j) ((A.toIdempotentStarMeasure T hT).map (f j) φ))
          (Finset.mem_univ i)
  · rw [← toIdempotentStarMeasure_map]
    obtain ⟨⟨y, t⟩, hyt, hval⟩ := exists_mem_toIdempotentStarMeasure T hT (A.map (f i)) φ
    rw [← hval, ← T.assoc]
    exact le_toIdempotentStarMeasure T hT
      (iSupSmulTNorm T hT lam hlam (fun j ↦ A.map (f j))) φ (p := (y, T (lam i) t))
      ((SaturatedHyperspace.mem_iSupSmulTNorm_iff T hT lam hlam _).mpr
        ⟨i, (mem_smulTNorm_iff T hT).mpr ⟨t, hyt, rfl⟩⟩)

end PaperLib.MeasureTheory.SaturatedHyperspace

namespace MeasureTheory.IdempotentStarMeasure

/-- Inverse Sukhorukova representation map $M^\ast(X) \to \bar{M}(X)$ on compact Hausdorff $X$. -/
def toSaturatedHyperspace {T : TNorm}
    {hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2)}
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (μ : IdempotentStarMeasure T hT X) : SaturatedHyperspace X where
  toNonemptyCompacts :=
    ⟨⟨{p : X × unitInterval | ∀ φ : C(X, unitInterval), T p.2 (φ p.1) ≤ μ φ}, by
      have hcl : IsClosed {p : X × unitInterval |
          ∀ φ : C(X, unitInterval), T p.2 (φ p.1) ≤ μ φ} := by
        rw [show {p : X × unitInterval | ∀ φ : C(X, unitInterval), T p.2 (φ p.1) ≤ μ φ} =
            ⋂ φ : C(X, unitInterval), {p : X × unitInterval | T p.2 (φ p.1) ≤ μ φ} by ext p; simp]
        exact isClosed_iInter fun φ ↦ isClosed_le
          (hT.comp (continuous_snd.prodMk (φ.continuous.comp continuous_fst))) continuous_const
      exact hcl.isCompact⟩,
      ⟨(μ.nonempty_of_idempotentStarMeasure.some, 0), fun φ ↦ by
        rw [T.zero_left]; exact unitInterval.nonneg _⟩⟩
  isSaturatedHyperspace' := by
    refine ⟨?_, fun x φ ↦ by rw [T.zero_left]; exact unitInterval.nonneg _,
      fun x s t hst ht φ ↦ (T.mono_left (φ x) hst).trans (ht φ)⟩
    by_contra hno
    have hcov : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∃ χ : C(X, unitInterval), (∀ y ∈ U, χ y = 1) ∧ μ χ < 1 := by
      intro x
      have hx : ¬ ∀ φ : C(X, unitInterval), T 1 (φ x) ≤ μ φ := fun h ↦ hno ⟨x, h⟩
      push Not at hx
      obtain ⟨φ, hφ⟩ := hx
      rw [T.one_left] at hφ
      let b' : unitInterval :=
        ⟨((μ φ : ℝ) + (φ x : ℝ)) / 2,
          by linarith [unitInterval.nonneg (μ φ), unitInterval.nonneg (φ x)],
          by linarith [unitInterval.le_one (μ φ), unitInterval.le_one (φ x)]⟩
      have hlt₁ : μ φ < b' := by
        change (μ φ : ℝ) < ((μ φ : ℝ) + (φ x : ℝ)) / 2
        have h : (μ φ : ℝ) < (φ x : ℝ) := hφ; linarith
      have hlt₂ : b' < φ x := by
        change ((μ φ : ℝ) + (φ x : ℝ)) / 2 < (φ x : ℝ)
        have h : (μ φ : ℝ) < (φ x : ℝ) := hφ; linarith
      obtain ⟨U, hU_open, hxU, hclU⟩ :=
        normal_exists_closure_subset isClosed_singleton (isOpen_Ioi.preimage φ.continuous)
          (Set.singleton_subset_iff.mpr hlt₂)
      have hdisj : Disjoint {y : X | φ y ≤ b'} (closure U) :=
        Set.disjoint_left.mpr fun y hyF hyU ↦ not_lt_of_ge hyF (hclU hyU)
      obtain ⟨χ, hχ0, hχ1⟩ :=
        urysohn_unitInterval (isClosed_Iic.preimage φ.continuous) isClosed_closure hdisj
      have hle : T.smulCMap hT b' χ ≤ φ := fun y ↦ by
        change T b' (χ y) ≤ φ y
        by_cases hy : φ y ≤ b'
        · rw [hχ0 y hy, T.zero_right]; exact unitInterval.nonneg _
        · exact (T.le_left b' (χ y)).trans (le_of_not_ge hy)
      have hμχ : μ χ < 1 := by
        by_contra hge
        have h1 : μ χ = 1 := le_antisymm (unitInterval.le_one _) (le_of_not_gt hge)
        have hbad : b' ≤ μ φ := by
          calc b' = T b' (μ χ) := by rw [h1, T.one_right]
            _ = μ (T.smulCMap hT b' χ) := (μ.map_smulCMap b' χ).symm
            _ ≤ μ φ := μ.monotone hle
        exact not_lt_of_ge hbad hlt₁
      exact ⟨U, hU_open, hxU rfl, χ, fun y hy ↦ hχ1 y (subset_closure hy), hμχ⟩
    choose U hU_open hxU χ hχ1 hμχ using hcov
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open
      (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩)
    have hs_ne : s.Nonempty :=
      let ⟨x₀⟩ := μ.nonempty_of_idempotentStarMeasure
      let ⟨x, hx, _⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x₀)); ⟨x, hx⟩
    have hsup1 : s.sup' hs_ne χ = ContinuousMap.const X 1 := by
      ext y
      obtain ⟨x, hx, hyU⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
      exact le_antisymm (unitInterval.le_one _)
        ((hχ1 x y hyU).symm.trans_le ((Finset.le_sup' (f := χ) hx : χ x ≤ s.sup' hs_ne χ) y))
    have hlt1 : μ (s.sup' hs_ne χ) < 1 := by
      rw [μ.map_finset_sup' hs_ne χ, Finset.sup'_lt_iff]; exact fun x _ ↦ hμχ x
    rw [hsup1, μ.map_const] at hlt1
    exact lt_irrefl _ hlt1

lemma mem_toSaturatedHyperspace_iff {T : TNorm}
    {hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2)}
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {μ : IdempotentStarMeasure T hT X} {p : X × unitInterval} :
    p ∈ μ.toSaturatedHyperspace ↔ ∀ φ : C(X, unitInterval), T p.2 (φ p.1) ≤ μ φ := Iff.rfl

theorem toIdempotentStarMeasure_toSaturatedHyperspace {T : TNorm}
    {hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2)}
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (μ : IdempotentStarMeasure T hT X) :
    μ.toSaturatedHyperspace.toIdempotentStarMeasure T hT = μ := by
  apply IdempotentStarMeasure.ext
  intro φ
  refine le_antisymm ((SaturatedHyperspace.toIdempotentStarMeasure_le_iff T hT _ _).mpr
    fun _ hp ↦ mem_toSaturatedHyperspace_iff.mp hp φ) ?_
  by_contra hlt
  push Not at hlt
  let c := μ.toSaturatedHyperspace.toIdempotentStarMeasure T hT φ
  let d : unitInterval :=
    ⟨((c : ℝ) + (μ φ : ℝ)) / 2,
      by linarith [unitInterval.nonneg c, unitInterval.nonneg (μ φ)],
      by linarith [unitInterval.le_one c, unitInterval.le_one (μ φ)]⟩
  have hcd : c < d := by
    change (c : ℝ) < ((c : ℝ) + (μ φ : ℝ)) / 2
    have h : (c : ℝ) < (μ φ : ℝ) := hlt; linarith
  have hdμ : d < μ φ := by
    change ((c : ℝ) + (μ φ : ℝ)) / 2 < (μ φ : ℝ)
    have h : (c : ℝ) < (μ φ : ℝ) := hlt; linarith
  have hcov : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∃ η : C(X, unitInterval), (∀ y ∈ W, φ y ≤ η y) ∧ μ η ≤ d := by
    intro x
    let F : Set unitInterval := {t : unitInterval | (x, t) ∈ μ.toSaturatedHyperspace}
    have hF_compact : IsCompact F :=
      (μ.toSaturatedHyperspace.isCompact.isClosed.preimage
        (continuous_const.prodMk continuous_id)).isCompact
    obtain ⟨tx, htxF, htx_max⟩ :=
      hF_compact.exists_isMaxOn ⟨0, μ.toSaturatedHyperspace.zero_mem x⟩ continuousOn_id
    have hTtx : T tx (φ x) < d :=
      (SaturatedHyperspace.le_toIdempotentStarMeasure T hT μ.toSaturatedHyperspace φ
        htxF).trans_lt hcd
    by_cases htx1 : tx = 1
    · refine ⟨{y : X | φ y < d}, isOpen_Iio.preimage φ.continuous,
        by simpa [htx1, T.one_left] using hTtx,
        ContinuousMap.const X d, fun _ hy ↦ le_of_lt hy, by rw [μ.map_const]⟩
    · have htx_lt : tx < 1 := lt_of_le_of_ne (unitInterval.le_one tx) htx1
      obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
        Metric.isOpen_iff.mp (isOpen_Iio.preimage hT) (tx, φ x) hTtx
      let ux : unitInterval :=
        ⟨min 1 ((tx : ℝ) + δ / 2),
          le_min zero_le_one (by linarith [unitInterval.nonneg tx]), min_le_left _ _⟩
      have htx_lt_ux : tx < ux := by
        change (tx : ℝ) < min 1 ((tx : ℝ) + δ / 2); have h1 : (tx : ℝ) < 1 := htx_lt
        exact lt_min h1 (by linarith)
      have hdist_ux : dist ux tx < δ := by
        have hle : (tx : ℝ) ≤ (ux : ℝ) := htx_lt_ux.le
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
        change min (1 : ℝ) ((tx : ℝ) + δ / 2) - (tx : ℝ) < δ
        linarith [min_le_right (1 : ℝ) ((tx : ℝ) + δ / 2)]
      have huv : ∃ (vx : unitInterval) (Ux : Set X),
          IsOpen Ux ∧ x ∈ Ux ∧ (∀ y ∈ Ux, φ y ≤ vx) ∧ T ux vx < d := by
        by_cases hφ1 : φ x = 1
        · refine ⟨1, Set.univ, isOpen_univ, trivial, fun _ _ ↦ unitInterval.le_one _,
            @hδ_sub (ux, 1) ?_⟩
          rw [Metric.mem_ball, Prod.dist_eq, hφ1, dist_self]; exact max_lt hdist_ux hδ_pos
        · have hφ_lt : φ x < 1 := lt_of_le_of_ne (unitInterval.le_one _) hφ1
          let vx : unitInterval :=
            ⟨min 1 ((φ x : ℝ) + δ / 2),
              le_min zero_le_one (by linarith [unitInterval.nonneg (φ x)]), min_le_left _ _⟩
          have hφ_lt_vx : φ x < vx := by
            change (φ x : ℝ) < min 1 ((φ x : ℝ) + δ / 2); have h1 : (φ x : ℝ) < 1 := hφ_lt
            exact lt_min h1 (by linarith)
          have hdist_vx : dist vx (φ x) < δ := by
            have hle : (φ x : ℝ) ≤ (vx : ℝ) := hφ_lt_vx.le
            rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
            change min (1 : ℝ) ((φ x : ℝ) + δ / 2) - (φ x : ℝ) < δ
            linarith [min_le_right (1 : ℝ) ((φ x : ℝ) + δ / 2)]
          refine ⟨vx, {y : X | φ y < vx}, isOpen_Iio.preimage φ.continuous, hφ_lt_vx,
            fun _ hy ↦ le_of_lt hy, @hδ_sub (ux, vx) ?_⟩
          rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hdist_ux hdist_vx
      obtain ⟨vx, Ux, hUx_open, hxUx, hφ_le_vx, hTuv⟩ := huv
      have hnotmem : (x, ux) ∉ μ.toSaturatedHyperspace := fun hmem ↦
        not_lt_of_ge (htx_max hmem) htx_lt_ux
      rw [mem_toSaturatedHyperspace_iff] at hnotmem
      push Not at hnotmem
      obtain ⟨ψ, hψ⟩ := hnotmem
      have hψx_pos : (0 : unitInterval) < ψ x := by
        by_contra hle
        rw [le_antisymm (le_of_not_gt hle) (unitInterval.nonneg _), T.zero_right] at hψ
        exact not_lt_of_ge (unitInterval.nonneg _) hψ
      obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.isOpen_iff.mp
        (isOpen_Ioi.preimage (hT.comp (continuous_const.prodMk continuous_id))) (ψ x) hψ
      let b' : unitInterval :=
        ⟨max 0 ((ψ x : ℝ) - δ' / 2), le_max_left _ _,
          max_le zero_le_one (by linarith [unitInterval.le_one (ψ x)])⟩
      have hb'_lt : b' < ψ x := by
        change max 0 ((ψ x : ℝ) - δ' / 2) < (ψ x : ℝ); have h0 : (0 : ℝ) < (ψ x : ℝ) := hψx_pos
        exact max_lt h0 (by linarith)
      have hμψ_lt : μ ψ < T ux b' := @hδ'_sub b' <| by
        have hle : (b' : ℝ) ≤ (ψ x : ℝ) := hb'_lt.le
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr hle)]
        change (ψ x : ℝ) - max (0 : ℝ) ((ψ x : ℝ) - δ' / 2) < δ'
        linarith [le_max_right (0 : ℝ) ((ψ x : ℝ) - δ' / 2)]
      obtain ⟨W, hW_open, hxW, hclW⟩ :=
        normal_exists_closure_subset isClosed_singleton
          (hUx_open.inter (isOpen_Ioi.preimage ψ.continuous))
          (Set.singleton_subset_iff.mpr ⟨hxUx, hb'_lt⟩)
      have hdisj : Disjoint {y : X | ψ y ≤ b'} (closure W) :=
        Set.disjoint_left.mpr fun y hyF hyW ↦ not_lt_of_ge hyF (hclW hyW).2
      obtain ⟨χ, hχ0, hχ1⟩ :=
        urysohn_unitInterval (isClosed_Iic.preimage ψ.continuous) isClosed_closure hdisj
      have hle_ψ : T.smulCMap hT b' χ ≤ ψ := fun y ↦ by
        change T b' (χ y) ≤ ψ y
        by_cases hy : ψ y ≤ b'
        · rw [hχ0 y hy, T.zero_right]; exact unitInterval.nonneg _
        · exact (T.le_left b' (χ y)).trans (le_of_not_ge hy)
      have hμχ_le : μ χ ≤ ux := by
        by_contra hgt
        have hbad : T ux b' ≤ μ ψ := by
          calc T ux b' = T b' ux := T.comm _ _
            _ ≤ T b' (μ χ) := T.mono_right b' (le_of_not_ge hgt)
            _ = μ (T.smulCMap hT b' χ) := (μ.map_smulCMap b' χ).symm
            _ ≤ μ ψ := μ.monotone hle_ψ
        exact not_lt_of_ge hbad hμψ_lt
      refine ⟨W, hW_open, hxW rfl, T.smulCMap hT vx χ, fun y hy ↦ ?_, ?_⟩
      · change φ y ≤ T vx (χ y)
        rw [hχ1 y (subset_closure hy), T.one_right]
        exact hφ_le_vx y (hclW (subset_closure hy)).1
      · rw [μ.map_smulCMap]
        exact ((T.mono_right vx hμχ_le).trans (T.comm vx ux).le).trans hTuv.le
  choose W hW_open hxW η hη_ge hη_le using hcov
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hW_open
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxW x⟩)
  have hs_ne : s.Nonempty :=
    let ⟨x₀⟩ := μ.nonempty_of_idempotentStarMeasure
    let ⟨x, hx, _⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x₀)); ⟨x, hx⟩
  have hφ_le : φ ≤ s.sup' hs_ne η := fun y ↦ by
    obtain ⟨x, hx, hyW⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
    exact (hη_ge x y hyW).trans ((Finset.le_sup' (f := η) hx : η x ≤ s.sup' hs_ne η) y)
  have hbad : μ φ ≤ d := by
    calc μ φ ≤ μ (s.sup' hs_ne η) := μ.monotone hφ_le
      _ = s.sup' hs_ne (fun x ↦ μ (η x)) := μ.map_finset_sup' hs_ne η
      _ ≤ d := Finset.sup'_le hs_ne _ fun x _ ↦ hη_le x
  exact not_lt_of_ge hbad hdμ

end MeasureTheory.IdempotentStarMeasure

namespace PaperLib.MeasureTheory.SaturatedHyperspace

theorem toSaturatedHyperspace_toIdempotentStarMeasure (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : SaturatedHyperspace X) :
    (A.toIdempotentStarMeasure T hT).toSaturatedHyperspace = A := by
  apply SetLike.ext
  rintro ⟨x₀, t₀⟩
  rw [_root_.MeasureTheory.IdempotentStarMeasure.mem_toSaturatedHyperspace_iff]
  refine ⟨fun hall ↦ ?_, fun hmem φ ↦ le_toIdempotentStarMeasure T hT A φ hmem⟩
  by_contra hnotmem
  have hF_compact : IsCompact {s : unitInterval | (x₀, s) ∈ A} :=
    (A.isCompact.isClosed.preimage (continuous_const.prodMk continuous_id)).isCompact
  obtain ⟨s₀, hs₀F, hs₀_max⟩ := hF_compact.exists_isMaxOn ⟨0, A.zero_mem x₀⟩ continuousOn_id
  have hs₀_lt : s₀ < t₀ := lt_of_not_ge fun hge ↦ hnotmem (A.saturated hge hs₀F)
  let m : unitInterval :=
    ⟨((s₀ : ℝ) + (t₀ : ℝ)) / 2,
      by linarith [unitInterval.nonneg s₀, unitInterval.nonneg t₀],
      by linarith [unitInterval.le_one s₀, unitInterval.le_one t₀]⟩
  have hs₀_lt_m : s₀ < m := by
    change (s₀ : ℝ) < ((s₀ : ℝ) + (t₀ : ℝ)) / 2
    have h : (s₀ : ℝ) < (t₀ : ℝ) := hs₀_lt; linarith
  have hm_lt_t₀ : m < t₀ := by
    change ((s₀ : ℝ) + (t₀ : ℝ)) / 2 < (t₀ : ℝ)
    have h : (s₀ : ℝ) < (t₀ : ℝ) := hs₀_lt; linarith
  let K : Set X := {x : X | (x, m) ∈ A}
  have hK_closed : IsClosed K :=
    A.isCompact.isClosed.preimage (continuous_id.prodMk continuous_const)
  have hdisj : Disjoint K {x₀} :=
    Set.disjoint_singleton_right.mpr fun hmem ↦ not_lt_of_ge (hs₀_max hmem) hs₀_lt_m
  obtain ⟨φ, hφ0, hφ1⟩ := urysohn_unitInterval hK_closed isClosed_singleton hdisj
  have hμ_le : A.toIdempotentStarMeasure T hT φ ≤ m :=
    (toIdempotentStarMeasure_le_iff T hT _ _).mpr fun ⟨x, t⟩ hxt ↦ by
      by_cases htm : m ≤ t
      · rw [hφ0 x (A.saturated htm hxt), T.zero_right]; exact unitInterval.nonneg _
      · exact (T.le_left t (φ x)).trans (le_of_not_ge htm)
  have hbad : t₀ ≤ m := by
    have h := hall φ; rw [hφ1 x₀ rfl, T.one_right] at h; exact h.trans hμ_le
  exact not_lt_of_ge hbad hm_lt_t₀

/-- Equivalence $\bar{M}(X) \simeq M^\ast(X)$ on compact Hausdorff spaces. -/
noncomputable def equivIdempotentStarMeasure (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    SaturatedHyperspace X ≃ _root_.MeasureTheory.IdempotentStarMeasure T hT X where
  toFun := toIdempotentStarMeasure T hT
  invFun := _root_.MeasureTheory.IdempotentStarMeasure.toSaturatedHyperspace
  left_inv := toSaturatedHyperspace_toIdempotentStarMeasure T hT
  right_inv :=
    _root_.MeasureTheory.IdempotentStarMeasure.toIdempotentStarMeasure_toSaturatedHyperspace

/-- Sukhorukova's homeomorphism $\bar{M}(X) \simeq_t M^\ast(X)$ on compact Hausdorff spaces. -/
noncomputable def homeomorphIdempotentStarMeasure (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    SaturatedHyperspace X ≃ₜ _root_.MeasureTheory.IdempotentStarMeasure T hT X :=
  (continuous_toIdempotentStarMeasure T hT).homeoOfEquivCompactToT2
    (f := equivIdempotentStarMeasure T hT)

lemma homeomorphIdempotentStarMeasure_apply (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : SaturatedHyperspace X) :
    homeomorphIdempotentStarMeasure T hT A = A.toIdempotentStarMeasure T hT := rfl

lemma homeomorphIdempotentStarMeasure_symm_apply (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (μ : _root_.MeasureTheory.IdempotentStarMeasure T hT X) :
    (homeomorphIdempotentStarMeasure T hT).symm μ = μ.toSaturatedHyperspace := rfl

lemma toEquiv_homeomorphIdempotentStarMeasure (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    (homeomorphIdempotentStarMeasure T hT (X := X)).toEquiv =
      equivIdempotentStarMeasure T hT := rfl

end PaperLib.MeasureTheory.SaturatedHyperspace

namespace MeasureTheory

lemma IdempotentStarMeasure.toSaturatedHyperspace_dirac {T : TNorm}
    {hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2)}
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] (x : X) :
    (IdempotentStarMeasure.dirac (T := T) (hT := hT) x).toSaturatedHyperspace =
      SaturatedHyperspace.singletonFiber x := by
  have hdir : (SaturatedHyperspace.singletonFiber x).toIdempotentStarMeasure T hT =
      IdempotentStarMeasure.dirac x := by
    apply IdempotentStarMeasure.ext
    intro φ
    refine le_antisymm ((SaturatedHyperspace.toIdempotentStarMeasure_le_iff T hT _ _).mpr ?_) ?_
    · rintro ⟨y, t⟩ hyt
      rcases SaturatedHyperspace.mem_singletonFiber_iff.mp hyt with rfl | rfl
      · exact T.le_right t (φ y)
      · rw [T.zero_left]; exact unitInterval.nonneg _
    · simpa [T.one_left] using SaturatedHyperspace.le_toIdempotentStarMeasure T hT
        (SaturatedHyperspace.singletonFiber x) φ (p := (x, 1))
        (SaturatedHyperspace.mem_singletonFiber_iff.mpr (Or.inl rfl))
  rw [← hdir, SaturatedHyperspace.toSaturatedHyperspace_toIdempotentStarMeasure]

/-- Functorial natural isomorphism $\bar{M} \cong M^\ast$ on `CompHaus`. -/
noncomputable def saturatedHyperspaceFunctorIsoIdempotentStarMeasure (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2)) :
    saturatedHyperspaceFunctor.{u} ≅ idempotentStarMeasureFunctor.{u} T hT :=
  NatIso.ofComponents
    (fun _ ↦ CompHausLike.isoOfHomeo (SaturatedHyperspace.homeomorphIdempotentStarMeasure T hT))
    fun {_ _} f ↦ ConcreteCategory.hom_ext _ _
      (SaturatedHyperspace.toIdempotentStarMeasure_map T hT f.hom.hom)

lemma saturatedHyperspaceFunctorIsoIdempotentStarMeasure_hom_app_apply (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (X : CompHaus.{u}) (A : SaturatedHyperspace X) :
    (saturatedHyperspaceFunctorIsoIdempotentStarMeasure.{u} T hT).hom.app X A =
      A.toIdempotentStarMeasure T hT := rfl

lemma saturatedHyperspaceFunctorIsoIdempotentStarMeasure_inv_app_apply (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (X : CompHaus.{u}) (μ : IdempotentStarMeasure T hT X) :
    (saturatedHyperspaceFunctorIsoIdempotentStarMeasure.{u} T hT).inv.app X μ =
      μ.toSaturatedHyperspace := rfl

end MeasureTheory

end SukhorukovaRepresentation

namespace MeasureTheory

section StarMeasures

/-- Explicit formula matching
$O\langle\mu; \varphi_1, \dots, \varphi_n; \varepsilon\rangle = \{\nu \in M^\ast(X) \mid
|\mu(\varphi_i) - \nu(\varphi_i)| < \varepsilon,\ i = 1, \dots, n\}$. -/
theorem weakStarBasicOpen_eq {T : TNorm}
    {hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2)}
    {X : Type u} [TopologicalSpace X]
    (μ : IdempotentStarMeasure T hT X) {n : ℕ}
    (φ : Fin n → C(X, unitInterval)) (ε : ℝ) :
    μ.weakStarBasicOpen φ ε =
      {ν : IdempotentStarMeasure T hT X |
        ∀ i, |(μ (φ i) : ℝ) - (ν (φ i) : ℝ)| < ε} :=
  IdempotentStarMeasure.weakStarBasicOpen_def μ φ ε

/-- Distance formulation of `IdempotentStarMeasure.weakStarBasicOpen`:
$\nu \in O\langle\mu; \varphi_1, \dots, \varphi_n; \varepsilon\rangle$ iff
$\mathrm{dist}(\mu(\varphi_i), \nu(\varphi_i)) < \varepsilon$ for every $i$. -/
theorem weakStarBasicOpen_eq_dist {T : TNorm}
    {hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2)}
    {X : Type u} [TopologicalSpace X]
    (μ : IdempotentStarMeasure T hT X) {n : ℕ}
    (φ : Fin n → C(X, unitInterval)) (ε : ℝ) :
    μ.weakStarBasicOpen φ ε =
      {ν : IdempotentStarMeasure T hT X | ∀ i, dist (μ (φ i)) (ν (φ i)) < ε} := by
  ext ν
  rw [IdempotentStarMeasure.mem_weakStarBasicOpen_iff]
  simp only [Set.mem_ofPred_eq, Subtype.dist_eq, Real.dist_eq]

/-- The neighborhoods $O\langle\mu; \varphi_1, \dots, \varphi_n; \varepsilon\rangle$ with
$\varepsilon > 0$ form a basis for the weak* topology on `IdempotentStarMeasure T hT X`. -/
theorem weakStarBasicOpen_isBasis (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (X : Type u) [TopologicalSpace X] :
    TopologicalSpace.IsTopologicalBasis
      {B : Set (IdempotentStarMeasure T hT X) |
        ∃ (μ : IdempotentStarMeasure T hT X) (n : ℕ)
          (φ : Fin n → C(X, unitInterval)) (ε : ℝ),
          0 < ε ∧ B = μ.weakStarBasicOpen φ ε} :=
  IdempotentStarMeasure.isTopologicalBasis_weakStarBasicOpen

/-- Positive-length (`1 ≤ n`) variant of `weakStarBasicOpen_isBasis`, showing that weak* basic
neighborhoods indexed by nonempty finite tuples $(\varphi_1, \dots, \varphi_n)$ also form a
topological basis for `IdempotentStarMeasure T hT X`. -/
theorem weakStarBasicOpen_isBasis_pos (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (X : Type u) [TopologicalSpace X] :
    TopologicalSpace.IsTopologicalBasis
      {B : Set (IdempotentStarMeasure T hT X) |
        ∃ (μ : IdempotentStarMeasure T hT X) (n : ℕ) (_ : 1 ≤ n)
          (φ : Fin n → C(X, unitInterval)) (ε : ℝ),
          0 < ε ∧ B = μ.weakStarBasicOpen φ ε} := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨μ, n, _, φ, ε, -, rfl⟩
    exact IdempotentStarMeasure.isOpen_weakStarBasicOpen μ φ ε
  · intro μ U hμU hU
    obtain ⟨B, ⟨μ₀, n, φ, ε, hε, rfl⟩, hμB, hBU⟩ :=
      (weakStarBasicOpen_isBasis T hT X).exists_subset_of_mem_open hμU hU
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨μ.weakStarBasicOpen (fun _ : Fin 1 ↦ 0) 1,
        ⟨μ, 1, le_rfl, fun _ ↦ 0, 1, zero_lt_one, rfl⟩, ?_, fun ν _ ↦ hBU ?_⟩
      · exact IdempotentStarMeasure.mem_weakStarBasicOpen_self μ _ zero_lt_one
      · rw [IdempotentStarMeasure.mem_weakStarBasicOpen_iff]
        intro i
        exact i.elim0
    · exact ⟨μ₀.weakStarBasicOpen φ ε, ⟨μ₀, n, hn, φ, ε, hε, rfl⟩, hμB, hBU⟩

/-- For every topological space $X$ (in particular every compact Hausdorff space), the space
`IdempotentStarMeasure T hT X` equipped with the weak* topology is compact and Hausdorff. -/
theorem starMeasure_compactHausdorff (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (X : Type u) [TopologicalSpace X] :
    CompactSpace (IdempotentStarMeasure T hT X) ∧ T2Space (IdempotentStarMeasure T hT X) :=
  ⟨inferInstance, inferInstance⟩

/-- Pushforward along continuous maps makes `IdempotentStarMeasure` a covariant endofunctor
`idempotentStarMeasureFunctor T hT` on `CompHaus`, satisfying
$(M^\ast(f)\mu)(\varphi) = \mu(\varphi \circ f)$ and preserving identities and composition. -/
theorem starMeasure_map_functorial (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2)) :
    (∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
        (f : C(X, Y)) (μ : IdempotentStarMeasure T hT X) (φ : C(Y, unitInterval)),
      μ.map f φ = μ (φ.comp f)) ∧
    (∀ {X Y : CompHaus.{u}} (f : X ⟶ Y) (μ : IdempotentStarMeasure T hT X),
      (idempotentStarMeasureFunctor T hT).map f μ = μ.map f.hom.hom) ∧
    (∀ X : CompHaus.{u},
      (idempotentStarMeasureFunctor T hT).map (𝟙 X) =
        𝟙 ((idempotentStarMeasureFunctor T hT).obj X)) ∧
    (∀ {X Y Z : CompHaus.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
      (idempotentStarMeasureFunctor T hT).map (f ≫ g) =
        (idempotentStarMeasureFunctor T hT).map f ≫
          (idempotentStarMeasureFunctor T hT).map g) :=
  ⟨fun f μ φ ↦ IdempotentStarMeasure.map_apply f μ φ, fun _ _ ↦ rfl,
    fun X ↦ (idempotentStarMeasureFunctor T hT).map_id X,
    fun f g ↦ (idempotentStarMeasureFunctor T hT).map_comp f g⟩

end StarMeasures

end MeasureTheory

namespace Metric

section VietorisAndHausdorff

/-- Explicit set formula matching $\langle U_1, \dots, U_n \rangle = \{A \in \exp X \mid
A \subseteq \bigcup_{i=1}^n U_i,\ A \cap U_i \neq \emptyset\}$ for
`TopologicalSpace.NonemptyCompacts X`. -/
theorem nonemptyCompacts_vietorisBasic_eq {X : Type*} [TopologicalSpace X] {k : ℕ}
    (U : Fin k → Set X) :
    TopologicalSpace.NonemptyCompacts.vietorisBasic U =
      {A : TopologicalSpace.NonemptyCompacts X |
        (A : Set X) ⊆ (⋃ i, U i) ∧ ∀ i, ((A : Set X) ∩ U i).Nonempty} := by
  ext A
  exact TopologicalSpace.NonemptyCompacts.mem_vietorisBasic_iff

/-- The Vietoris basic sets $\langle U_1, \dots, U_n \rangle$ ($n \ge 1$, $U_i$ open) form
a basis for the Vietoris topology on `TopologicalSpace.NonemptyCompacts X`. -/
theorem nonemptyCompacts_vietorisBasic_isBasis (X : Type*) [TopologicalSpace X] :
    TopologicalSpace.IsTopologicalBasis
      (TopologicalSpace.NonemptyCompacts.vietorisBasicBasis X) :=
  TopologicalSpace.NonemptyCompacts.isTopologicalBasis_vietorisBasicBasis

/-- On a metric space $X$, the Hausdorff metric topology on
`TopologicalSpace.NonemptyCompacts X` coincides definitionally with the Vietoris topology. -/
theorem nonemptyCompacts_metricTopology_eq_vietoris (X : Type*) [MetricSpace X] :
    (inferInstance : TopologicalSpace (TopologicalSpace.NonemptyCompacts X)) =
      (inferInstance : MetricSpace
        (TopologicalSpace.NonemptyCompacts X)).toUniformSpace.toTopologicalSpace :=
  rfl

/-- The Hausdorff metric distance on `TopologicalSpace.NonemptyCompacts X` agrees with
`Metric.hausdorffDist`. -/
theorem nonemptyCompacts_dist_eq {X : Type*} [MetricSpace X]
    (A B : TopologicalSpace.NonemptyCompacts X) :
    dist A B = Metric.hausdorffDist (A : Set X) (B : Set X) :=
  TopologicalSpace.NonemptyCompacts.dist_eq

/-- Explicit Hausdorff metric formula
$d_H(A, B) = \max\{\sup_{x \in A} \inf_{y \in B} d(x, y),\
\sup_{y \in B} \inf_{x \in A} d(x, y)\}$ on `TopologicalSpace.NonemptyCompacts X`. -/
theorem nonemptyCompacts_hausdorffDist_eq {X : Type*} [MetricSpace X]
    (A B : TopologicalSpace.NonemptyCompacts X) :
    Metric.hausdorffDist (A : Set X) (B : Set X) =
      max (sSup ((fun x : X ↦ sInf ((dist x ·) '' (B : Set X))) '' (A : Set X)))
        (sSup ((fun y : X ↦ sInf ((dist y ·) '' (A : Set X))) '' (B : Set X))) := by
  have hS₁_eq :
      ((fun x : X ↦ sInf ((dist x ·) '' (B : Set X))) '' (A : Set X)) =
        (fun x : X ↦ Metric.infDist x (B : Set X)) '' (A : Set X) := by
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, ((Metric.isGLB_infDist B.nonempty).csInf_eq (B.nonempty.image _)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (Metric.isGLB_infDist B.nonempty).csInf_eq (B.nonempty.image _)⟩
  have hS₂_eq :
      ((fun y : X ↦ sInf ((dist y ·) '' (A : Set X))) '' (B : Set X)) =
        (fun y : X ↦ Metric.infDist y (A : Set X)) '' (B : Set X) := by
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, ((Metric.isGLB_infDist A.nonempty).csInf_eq (A.nonempty.image _)).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, (Metric.isGLB_infDist A.nonempty).csInf_eq (A.nonempty.image _)⟩
  rw [hS₁_eq, hS₂_eq]
  have hne₁ : ((fun x : X ↦ Metric.infDist x (B : Set X)) '' (A : Set X)).Nonempty :=
    A.nonempty.image _
  have hne₂ : ((fun y : X ↦ Metric.infDist y (A : Set X)) '' (B : Set X)).Nonempty :=
    B.nonempty.image _
  have hbdd₁ : BddAbove ((fun x : X ↦ Metric.infDist x (B : Set X)) '' (A : Set X)) :=
    (A.isCompact.image (Metric.continuous_infDist_pt _)).bddAbove
  have hbdd₂ : BddAbove ((fun y : X ↦ Metric.infDist y (A : Set X)) '' (B : Set X)) :=
    (B.isCompact.image (Metric.continuous_infDist_pt _)).bddAbove
  have hfinAB : Metric.hausdorffEDist (A : Set X) (B : Set X) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      A.nonempty B.nonempty A.isCompact.isBounded B.isCompact.isBounded
  have hfinBA : Metric.hausdorffEDist (B : Set X) (A : Set X) ≠ ⊤ := by
    rw [Metric.hausdorffEDist_comm]
    exact hfinAB
  refine le_antisymm ?_ (max_le ?_ ?_)
  · obtain ⟨x₀, hx₀⟩ := A.nonempty
    have hnonneg :
        0 ≤ max (sSup ((fun x : X ↦ Metric.infDist x (B : Set X)) '' (A : Set X)))
          (sSup ((fun y : X ↦ Metric.infDist y (A : Set X)) '' (B : Set X))) :=
      le_max_of_le_left
        (Metric.infDist_nonneg.trans (le_csSup hbdd₁ ⟨x₀, hx₀, rfl⟩))
    refine Metric.hausdorffDist_le_of_infDist hnonneg (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · exact le_max_of_le_left (le_csSup hbdd₁ ⟨x, hx, rfl⟩)
    · exact le_max_of_le_right (le_csSup hbdd₂ ⟨y, hy, rfl⟩)
  · refine csSup_le hne₁ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Metric.infDist_le_hausdorffDist_of_mem hx hfinAB
  · refine csSup_le hne₂ ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem hy hfinBA

/-- Hausdorff distance projection bound: for a compact metric space $X$ and a metric space $Y$
(with the supremum metric on $X \times Y$), if $A, B \in \exp(X \times Y)$ have equal projections
onto $Y$, then $d_H(A, B) \le \mathrm{diam}(X)$. -/
theorem hausdorffDist_le_diam_of_image_snd_eq {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] {A B : TopologicalSpace.NonemptyCompacts (X × Y)}
    (hpr : Prod.snd '' (A : Set (X × Y)) = Prod.snd '' (B : Set (X × Y))) :
    Metric.hausdorffDist (A : Set (X × Y)) (B : Set (X × Y)) ≤ Metric.diam (Set.univ : Set X) :=
  PaperLib.Metric.hausdorffDist_le_diam_fst_of_compactSpace hpr

/-- Metric-distance form of the projection diameter bound on
`TopologicalSpace.NonemptyCompacts (X × Y)`: for compact metric $X$ and metric $Y$, under equal
second-coordinate projections, $\mathrm{dist}(A, B) \le \mathrm{diam}(X)$. -/
theorem dist_le_diam_of_image_snd_eq {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] {A B : TopologicalSpace.NonemptyCompacts (X × Y)}
    (hpr : Prod.snd '' (A : Set (X × Y)) = Prod.snd '' (B : Set (X × Y))) :
    dist A B ≤ Metric.diam (Set.univ : Set X) := by
  rw [nonemptyCompacts_dist_eq]
  exact hausdorffDist_le_diam_of_image_snd_eq hpr

end VietorisAndHausdorff

end Metric

namespace MeasureTheory

section SaturatedHyperspacesAndIsomorphism

/-- Direct-image map $\exp f : \exp X \to \exp Y$ (`TopologicalSpace.NonemptyCompacts.map`),
satisfying $(\exp f)(A) = f(A)$, continuity, identity, and composition laws. -/
theorem nonemptyCompacts_map_functorial {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    (∀ A : TopologicalSpace.NonemptyCompacts X,
      ((A.map f f.continuous : TopologicalSpace.NonemptyCompacts Y) : Set Y) =
        f '' (A : Set X)) ∧
    Continuous (TopologicalSpace.NonemptyCompacts.map f f.continuous) ∧
    (∀ A : TopologicalSpace.NonemptyCompacts X,
      A.map id continuous_id = A) ∧
    (∀ A : TopologicalSpace.NonemptyCompacts X,
      A.map (g ∘ f) (g.continuous.comp f.continuous) =
        (A.map f f.continuous).map g g.continuous) :=
  ⟨fun A ↦ TopologicalSpace.NonemptyCompacts.coe_map f.continuous A,
    f.continuous.nonemptyCompacts_map,
    TopologicalSpace.NonemptyCompacts.map_id,
    fun A ↦ TopologicalSpace.NonemptyCompacts.map_comp g f g.continuous f.continuous A⟩

/-- A nonempty compact subset $A \in \exp(X \times [0, 1])$ satisfies `IsSaturatedHyperspace`
iff it intersects $X \times \{1\}$, contains $X \times \{0\}$, and is downward-saturated along
vertical fibers. -/
theorem saturatedHyperspace_axioms_iff {X : Type*} [TopologicalSpace X]
    (A : TopologicalSpace.NonemptyCompacts (X × unitInterval)) :
    IsSaturatedHyperspace A ↔
      ((A : Set (X × unitInterval)) ∩ (Set.univ ×ˢ {(1 : unitInterval)})).Nonempty ∧
        Set.univ ×ˢ {(0 : unitInterval)} ⊆ (A : Set (X × unitInterval)) ∧
        ∀ ⦃x : X⦄ ⦃s t : unitInterval⦄, s ≤ t → (x, t) ∈ A → (x, s) ∈ A :=
  isSaturatedHyperspace_iff_inter_one

/-- Pushforward formula $\bar{M}(f)(A) = \exp(f \times 1_{\mathbb{I}})(A) \cup (Y \times \{0\})$
and covariance of `saturatedHyperspaceFunctor` on `CompHaus`. -/
theorem saturatedHyperspace_map_functorial :
    (∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
        (f : C(X, Y)) (A : SaturatedHyperspace X),
      ((A.map f : SaturatedHyperspace Y) : Set (Y × unitInterval)) =
        ((A.toNonemptyCompacts.map (Prod.map f id)
          (f.continuous.prodMap continuous_id) :
            TopologicalSpace.NonemptyCompacts (Y × unitInterval)) : Set (Y × unitInterval)) ∪
          (Set.univ ×ˢ {(0 : unitInterval)})) ∧
    (∀ {X Y : CompHaus.{u}} (f : X ⟶ Y) (A : SaturatedHyperspace X),
      saturatedHyperspaceFunctor.map f A = A.map f.hom.hom) ∧
    (∀ X : CompHaus.{u},
      saturatedHyperspaceFunctor.map (𝟙 X) = 𝟙 (saturatedHyperspaceFunctor.obj X)) ∧
    (∀ {X Y Z : CompHaus.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
      saturatedHyperspaceFunctor.map (f ≫ g) =
        saturatedHyperspaceFunctor.map f ≫ saturatedHyperspaceFunctor.map g) :=
  ⟨fun f A ↦ SaturatedHyperspace.coe_map f A,
    fun f A ↦ saturatedHyperspaceFunctor_map_apply f A,
    fun X ↦ saturatedHyperspaceFunctor.map_id X,
    fun f g ↦ saturatedHyperspaceFunctor.map_comp f g⟩

/-- For every continuous t-norm $T$, Sukhorukova's functorial isomorphism $\bar{M} \cong M^\ast$
(`saturatedHyperspaceFunctorIsoIdempotentStarMeasure T hT`) gives component homeomorphisms
`SaturatedHyperspace.homeomorphIdempotentStarMeasure T hT` and naturality with respect to
pushforwards on `CompHaus`. -/
theorem starMeasure_iso_saturatedHyperspace (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2)) :
    (∀ (X : CompHaus.{u}) (A : SaturatedHyperspace X),
      (saturatedHyperspaceFunctorIsoIdempotentStarMeasure.{u} T hT).hom.app X A =
        SaturatedHyperspace.homeomorphIdempotentStarMeasure T hT A) ∧
    (∀ (X : CompHaus.{u}) (μ : IdempotentStarMeasure T hT X),
      (saturatedHyperspaceFunctorIsoIdempotentStarMeasure.{u} T hT).inv.app X μ =
        (SaturatedHyperspace.homeomorphIdempotentStarMeasure T hT).symm μ) ∧
    (∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      (SaturatedHyperspace.homeomorphIdempotentStarMeasure T hT (X := X)).toEquiv =
        SaturatedHyperspace.equivIdempotentStarMeasure T hT) ∧
    (∀ {X Y : CompHaus.{u}} (f : X ⟶ Y) (A : SaturatedHyperspace X),
      (saturatedHyperspaceFunctorIsoIdempotentStarMeasure.{u} T hT).hom.app Y
          (saturatedHyperspaceFunctor.map f A) =
        (idempotentStarMeasureFunctor.{u} T hT).map f
          ((saturatedHyperspaceFunctorIsoIdempotentStarMeasure.{u} T hT).hom.app X A)) :=
  ⟨fun X A ↦ by
      rw [saturatedHyperspaceFunctorIsoIdempotentStarMeasure_hom_app_apply,
        SaturatedHyperspace.homeomorphIdempotentStarMeasure_apply],
    fun X μ ↦ by
      rw [saturatedHyperspaceFunctorIsoIdempotentStarMeasure_inv_app_apply,
        SaturatedHyperspace.homeomorphIdempotentStarMeasure_symm_apply],
    fun _ _ _ _ ↦ SaturatedHyperspace.toEquiv_homeomorphIdempotentStarMeasure T hT,
    fun f A ↦ SaturatedHyperspace.toIdempotentStarMeasure_map T hT f.hom.hom A⟩

/-- Explicit set formula matching $r \bar{\ast} A = \{(x, T(r, t)) \mid (x, t) \in A\}$. -/
theorem smulTNorm_eq (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X : Type*} [TopologicalSpace X] (r : unitInterval)
    (A : TopologicalSpace.NonemptyCompacts (X × unitInterval)) :
    (smulTNorm T hT r A : Set (X × unitInterval)) =
      {p : X × unitInterval | ∃ (x : X) (t : unitInterval), (x, t) ∈ A ∧ p = (x, T r t)} := by
  ext ⟨x, s⟩
  rw [SetLike.mem_coe, mem_smulTNorm_iff]
  simp only [Set.mem_ofPred_eq, Prod.ext_iff]
  constructor
  · rintro ⟨t, hxt, rfl⟩
    exact ⟨x, t, hxt, rfl, rfl⟩
  · rintro ⟨x', t, hxt, rfl, rfl⟩
    exact ⟨t, hxt, rfl⟩

/-- Scaling a saturated hyperspace $A \in \bar{M}(X)$ by $r \in [0, 1]$ preserves the bottom
slice $X \times \{0\}$ and vertical downward saturation. -/
theorem smulTNorm_zero_mem_and_saturated (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    {X : Type*} [TopologicalSpace X] (r : unitInterval) (A : SaturatedHyperspace X) :
    (∀ x : X, (x, (0 : unitInterval)) ∈ smulTNorm T hT r A.toNonemptyCompacts) ∧
    (∀ ⦃x : X⦄ ⦃s t : unitInterval⦄, s ≤ t →
      (x, t) ∈ smulTNorm T hT r A.toNonemptyCompacts →
      (x, s) ∈ smulTNorm T hT r A.toNonemptyCompacts) :=
  ⟨fun x ↦ zero_mem_smulTNorm T hT r (A.zero_mem x),
    fun _ _ _ hst ht ↦ saturated_smulTNorm T hT r (fun _ _ _ h h' ↦ A.saturated h h') hst ht⟩

end SaturatedHyperspacesAndIsomorphism

end MeasureTheory

section Witnesses

namespace Metric

/-- The diameter of the unit interval `[0, 1]` is `1`. -/
theorem diam_unitInterval_univ : Metric.diam (Set.univ : Set unitInterval) = 1 := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le zero_le_one fun x _ y _ ↦ ?_
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [unitInterval.nonneg x, unitInterval.le_one x,
      unitInterval.nonneg y, unitInterval.le_one y]
  · have hdist : dist (0 : unitInterval) 1 = 1 := by
      simp [Subtype.dist_eq, Real.dist_eq]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ 0) (Set.mem_univ 1)

/-- Concrete intended-domain witness for the projection diameter bound on
`unitInterval × unitInterval`: $A = \{(0, 0), (0, 1)\}$ and $B = \{(1, 0), (1, 1)\}$ are
distinct compact subsets with equal second-coordinate projections satisfying
$d_H(A, B) = 1 \le \mathrm{diam}([0, 1]) = 1$. -/
theorem hausdorffDist_unitInterval_pair_witness :
    ∃ A B : TopologicalSpace.NonemptyCompacts (unitInterval × unitInterval),
      A ≠ B ∧
      Prod.snd '' (A : Set (unitInterval × unitInterval)) =
        Prod.snd '' (B : Set (unitInterval × unitInterval)) ∧
      Metric.hausdorffDist (A : Set (unitInterval × unitInterval))
        (B : Set (unitInterval × unitInterval)) = 1 ∧
      dist A B = 1 ∧
      Metric.diam (Set.univ : Set unitInterval) = 1 ∧
      Metric.hausdorffDist (A : Set (unitInterval × unitInterval))
        (B : Set (unitInterval × unitInterval)) ≤ Metric.diam (Set.univ : Set unitInterval) := by
  let A : TopologicalSpace.NonemptyCompacts (unitInterval × unitInterval) :=
    {((0 : unitInterval), (0 : unitInterval))} ⊔ {((0 : unitInterval), (1 : unitInterval))}
  let B : TopologicalSpace.NonemptyCompacts (unitInterval × unitInterval) :=
    {((1 : unitInterval), (0 : unitInterval))} ⊔ {((1 : unitInterval), (1 : unitInterval))}
  have hA_coe : (A : Set (unitInterval × unitInterval)) = {(0, 0), (0, 1)} := by
    ext p; simp [A, or_comm]
  have hB_coe : (B : Set (unitInterval × unitInterval)) = {(1, 0), (1, 1)} := by
    ext p; simp [B, or_comm]
  have hne : A ≠ B := by
    intro h
    have hmem :
        ((0 : unitInterval), (0 : unitInterval)) ∈ (B : Set (unitInterval × unitInterval)) := by
      rw [← h, hA_coe]; simp
    rw [hB_coe] at hmem
    rcases hmem with h0 | h1
    · exact zero_ne_one (congrArg Prod.fst h0)
    · exact zero_ne_one (congrArg Prod.fst h1)
  have hpr : Prod.snd '' (A : Set (unitInterval × unitInterval)) =
      Prod.snd '' (B : Set (unitInterval × unitInterval)) := by
    rw [hA_coe, hB_coe]
    ext t
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨p, (rfl | rfl), rfl⟩)
      · exact ⟨(1, 0), Or.inl rfl, rfl⟩
      · exact ⟨(1, 1), Or.inr rfl, rfl⟩
    · rintro (⟨p, (rfl | rfl), rfl⟩)
      · exact ⟨(0, 0), Or.inl rfl, rfl⟩
      · exact ⟨(0, 1), Or.inr rfl, rfl⟩
  have hle : Metric.hausdorffDist (A : Set (unitInterval × unitInterval))
      (B : Set (unitInterval × unitInterval)) ≤ Metric.diam (Set.univ : Set unitInterval) :=
    hausdorffDist_le_diam_of_image_snd_eq hpr
  have hd_le1 : Metric.hausdorffDist (A : Set (unitInterval × unitInterval))
      (B : Set (unitInterval × unitInterval)) ≤ 1 :=
    diam_unitInterval_univ ▸ hle
  have hd_ge1 : (1 : ℝ) ≤ Metric.hausdorffDist (A : Set (unitInterval × unitInterval))
      (B : Set (unitInterval × unitInterval)) := by
    have h00A :
        ((0 : unitInterval), (0 : unitInterval)) ∈ (A : Set (unitInterval × unitInterval)) := by
      rw [hA_coe]; simp
    have hfin : Metric.hausdorffEDist (A : Set (unitInterval × unitInterval))
        (B : Set (unitInterval × unitInterval)) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        A.nonempty B.nonempty A.isCompact.isBounded B.isCompact.isBounded
    have hinf : (1 : ℝ) ≤ Metric.infDist ((0 : unitInterval), (0 : unitInterval))
        (B : Set (unitInterval × unitInterval)) := by
      rw [Metric.le_infDist B.nonempty]
      intro q hq
      rw [hB_coe] at hq
      have hq1 : q.1 = 1 := by
        rcases hq with rfl | rfl <;> rfl
      have hdist01 : dist (0 : unitInterval) 1 = 1 := by
        simp [Subtype.dist_eq, Real.dist_eq]
      calc
        (1 : ℝ) = dist (0 : unitInterval) q.1 := by rw [hq1, hdist01]
        _ ≤ dist ((0 : unitInterval), (0 : unitInterval)) q := by
          rw [Prod.dist_eq]
          exact le_max_left _ _
    exact hinf.trans (Metric.infDist_le_hausdorffDist_of_mem h00A hfin)
  have hd_eq : Metric.hausdorffDist (A : Set (unitInterval × unitInterval))
      (B : Set (unitInterval × unitInterval)) = 1 := le_antisymm hd_le1 hd_ge1
  refine ⟨A, B, hne, hpr, hd_eq, ?_, diam_unitInterval_univ, hle⟩
  rw [nonemptyCompacts_dist_eq, hd_eq]

/-- Sharpness witness for the projection diameter bound: on `Set.Icc (0 : ℝ) 0 × unitInterval`,
dropping the equal second-projection hypothesis allows
$d_H(\{(0, 0)\}, \{(0, 1)\}) = 1 > 0 = \mathrm{diam}([0, 0])$. -/
theorem not_hausdorffDist_le_diam_of_image_snd_ne :
    ∃ A B : TopologicalSpace.NonemptyCompacts (Set.Icc (0 : ℝ) 0 × unitInterval),
      Prod.snd '' (A : Set (Set.Icc (0 : ℝ) 0 × unitInterval)) ≠
        Prod.snd '' (B : Set (Set.Icc (0 : ℝ) 0 × unitInterval)) ∧
      ¬ Metric.hausdorffDist (A : Set (Set.Icc (0 : ℝ) 0 × unitInterval))
        (B : Set (Set.Icc (0 : ℝ) 0 × unitInterval)) ≤
        Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 0)) := by
  let x₀ : Set.Icc (0 : ℝ) 0 := ⟨0, le_rfl, le_rfl⟩
  let A : TopologicalSpace.NonemptyCompacts (Set.Icc (0 : ℝ) 0 × unitInterval) :=
    {(x₀, (0 : unitInterval))}
  let B : TopologicalSpace.NonemptyCompacts (Set.Icc (0 : ℝ) 0 × unitInterval) :=
    {(x₀, (1 : unitInterval))}
  refine ⟨A, B, ?_, ?_⟩
  · intro hpr
    have h0 : (0 : unitInterval) ∈ Prod.snd '' (B : Set (Set.Icc (0 : ℝ) 0 × unitInterval)) := by
      rw [← hpr]
      exact ⟨(x₀, 0), by simp [A], rfl⟩
    simp only [B, TopologicalSpace.NonemptyCompacts.coe_singleton, Set.image_singleton,
      Set.mem_singleton_iff] at h0
    exact zero_ne_one h0
  · have hsub : Set.Subsingleton (Set.univ : Set (Set.Icc (0 : ℝ) 0)) := fun a _ b _ ↦
      Subtype.ext (le_antisymm (a.2.2.trans b.2.1) (b.2.2.trans a.2.1))
    have hdiam : Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 0)) = 0 :=
      Metric.diam_subsingleton hsub
    have hdist : Metric.hausdorffDist (A : Set (Set.Icc (0 : ℝ) 0 × unitInterval))
        (B : Set (Set.Icc (0 : ℝ) 0 × unitInterval)) = 1 := by
      simp [A, B, Metric.hausdorffDist_singleton, Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]
    rw [hdiam, hdist]
    norm_num

end Metric

namespace MeasureTheory

/-- Concrete saturated-hyperspace witness for the projection diameter bound on `unitInterval`:
the distinct Dirac fibers `singletonFiber 0` and `singletonFiber 1` satisfy
$\mathrm{dist}(\delta_0, \delta_1) = 1 \le \mathrm{diam}([0, 1]) = 1$. -/
theorem dist_singletonFiber_zero_one :
    SaturatedHyperspace.singletonFiber (0 : unitInterval) ≠
      SaturatedHyperspace.singletonFiber (1 : unitInterval) ∧
    dist (SaturatedHyperspace.singletonFiber (0 : unitInterval))
      (SaturatedHyperspace.singletonFiber (1 : unitInterval)) = 1 ∧
    dist (SaturatedHyperspace.singletonFiber (0 : unitInterval))
      (SaturatedHyperspace.singletonFiber (1 : unitInterval)) ≤
      Metric.diam (Set.univ : Set unitInterval) := by
  refine ⟨SaturatedHyperspace.singletonFiber_zero_ne_one, ?_, ?_⟩
  · have hle : dist (SaturatedHyperspace.singletonFiber (0 : unitInterval))
        (SaturatedHyperspace.singletonFiber (1 : unitInterval)) ≤ 1 :=
      le_trans (SaturatedHyperspace.dist_le_diam_univ_of_compactSpace _ _)
        Metric.diam_unitInterval_univ.le
    have hge : (1 : ℝ) ≤ dist (SaturatedHyperspace.singletonFiber (0 : unitInterval))
        (SaturatedHyperspace.singletonFiber (1 : unitInterval)) := by
      rw [SaturatedHyperspace.dist_eq]
      have h01 : ((0 : unitInterval), (1 : unitInterval)) ∈
          ((SaturatedHyperspace.singletonFiber (0 : unitInterval) :
            SaturatedHyperspace unitInterval) : Set (unitInterval × unitInterval)) :=
        SaturatedHyperspace.mem_singletonFiber_iff.mpr (Or.inl rfl)
      have hfin : Metric.hausdorffEDist
          ((SaturatedHyperspace.singletonFiber (0 : unitInterval) :
            SaturatedHyperspace unitInterval) : Set (unitInterval × unitInterval))
          ((SaturatedHyperspace.singletonFiber (1 : unitInterval) :
            SaturatedHyperspace unitInterval) : Set (unitInterval × unitInterval)) ≠ ⊤ :=
        Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          (SaturatedHyperspace.singletonFiber (0 : unitInterval)).nonempty
          (SaturatedHyperspace.singletonFiber (1 : unitInterval)).nonempty
          (SaturatedHyperspace.singletonFiber (0 : unitInterval)).isCompact.isBounded
          (SaturatedHyperspace.singletonFiber (1 : unitInterval)).isCompact.isBounded
      have hinf : (1 : ℝ) ≤ Metric.infDist ((0 : unitInterval), (1 : unitInterval))
          ((SaturatedHyperspace.singletonFiber (1 : unitInterval) :
            SaturatedHyperspace unitInterval) : Set (unitInterval × unitInterval)) := by
        rw [Metric.le_infDist (SaturatedHyperspace.singletonFiber (1 : unitInterval)).nonempty]
        intro q hq
        rw [SetLike.mem_coe, SaturatedHyperspace.mem_singletonFiber_iff] at hq
        have hdist01 : dist (0 : unitInterval) 1 = 1 := by
          simp [Subtype.dist_eq]
        have hdist10 : dist (1 : unitInterval) 0 = 1 := by
          simp [Subtype.dist_eq]
        rcases hq with hq1 | hq2
        · calc
            (1 : ℝ) = dist (0 : unitInterval) q.1 := by rw [hq1, hdist01]
            _ ≤ dist ((0 : unitInterval), (1 : unitInterval)) q := by
              rw [Prod.dist_eq]
              exact le_max_left _ _
        · calc
            (1 : ℝ) = dist (1 : unitInterval) q.2 := by rw [hq2, hdist10]
            _ ≤ dist ((0 : unitInterval), (1 : unitInterval)) q := by
              rw [Prod.dist_eq]
              exact le_max_right _ _
      exact hinf.trans (Metric.infDist_le_hausdorffDist_of_mem h01 hfin)
    exact le_antisymm hle hge
  · exact SaturatedHyperspace.dist_le_diam_univ_of_compactSpace _ _

end MeasureTheory

end Witnesses
