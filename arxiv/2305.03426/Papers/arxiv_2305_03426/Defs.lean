module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Viet Hung, Mai The Duy, and
   Vu Thi Hong Thanh, "The R-IFSs and their attractors", arXiv:2305.03426 (2023-05-05),
   https://arxiv.org/abs/2305.03426v1. Original paper copyright (c) 2023 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.Topology.Hyperspace.CompactLimits
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Topology.MetricSpace.Isometry.Group

/-!
# Definitions for R-IFSs and Their Attractors

Formalization of Definitions 1–5 (and the word-composition notation for isometry words) from
Nguyen Viet Hung, Mai The Duy, and Vu Thi Hong Thanh, *The R-IFSs and their attractors*
(`arXiv:2305.03426`, 2023-05-05).

## Main declarations

- **Banach contractions and isometries (Definition 1)**:
  `Papers.arxiv_2305_03426.IsBanachContractionWith`,
  `Papers.arxiv_2305_03426.IsBanachContraction`,
  `Papers.arxiv_2305_03426.isBanachContractionWith_iff_contractingWith`,
  `Papers.arxiv_2305_03426.isBanachContractionWith_comp_of_isometry`,
  `Papers.arxiv_2305_03426.isBanachContractionWith_of_isometry_comp`,
  `Papers.arxiv_2305_03426.isBanachContraction_of_isometry_comp`,
  `Papers.arxiv_2305_03426.isBanachContraction_comp_isometry`.
- **Contraction IFS and weak Hutchinson operator (Definition 2)**:
  `Papers.arxiv_2305_03426.IsContractionIFS`,
  `Papers.arxiv_2305_03426.isContractionIFS_iff_isHyperbolicIFS`,
  `Papers.arxiv_2305_03426.exists_uniform_isBanachContractionWith_of_isContractionIFS`,
  `Papers.arxiv_2305_03426.weakHutchinsonOp`,
  `Papers.arxiv_2305_03426.weakHutchinsonOp_closure_eq`,
  `Papers.arxiv_2305_03426.iterate_weakHutchinsonOp_eq_closure`.
- **Kuratowski sequential limits (Definition 3)**:
  `Papers.arxiv_2305_03426.HasKuratowskiLimit`,
  `Papers.arxiv_2305_03426.hasKuratowskiLimit_iff_eq_and_eq`,
  `Papers.arxiv_2305_03426.isClosed_of_hasKuratowskiLimit`,
  `Papers.arxiv_2305_03426.mem_seqSetLimsup_iff_exists_tendsto_frequently`,
  `Papers.arxiv_2305_03426.mem_seqSetLiminf_iff_exists_tendsto_forall`,
  `Papers.arxiv_2305_03426.seqSetLiminf_shift`, `Papers.arxiv_2305_03426.seqSetLimsup_shift`.
- **Invariant sets, attractors, semiattractors, and minimal invariant sets (Definition 4)**:
  `Papers.arxiv_2305_03426.IsInvariantSet`, `Papers.arxiv_2305_03426.IsHutchinsonAttractor`,
  `Papers.arxiv_2305_03426.isHutchinsonAttractor_iff_hausdorffDist`,
  `Papers.arxiv_2305_03426.isHutchinsonAttractor_unique`,
  `Papers.arxiv_2305_03426.IsSemiattractor`, `Papers.arxiv_2305_03426.isSemiattractor_unique`,
  `Papers.arxiv_2305_03426.IsMinimalInvariantSet`,
  `Papers.arxiv_2305_03426.isMinimalInvariantSet_unique`.
- **Zero-fixing isometry group, R-IFSs, and word evaluations (Definition 5)**:
  `Papers.arxiv_2305_03426.zeroFixingIsometryGroup`,
  `Papers.arxiv_2305_03426.mem_zeroFixingIsometryGroup_iff`,
  `Papers.arxiv_2305_03426.image_closedBall_eq_of_isometry`,
  `Papers.arxiv_2305_03426.image_sphere_eq_of_isometry`,
  `Papers.arxiv_2305_03426.bijective_of_isometry_zero_eq_zero`,
  `Papers.arxiv_2305_03426.IsRIFS`,
  `Papers.arxiv_2305_03426.isometryWordEval`, `Papers.arxiv_2305_03426.isometryWordRange`,
  `Papers.arxiv_2305_03426.isometry_isometryWordEval`,
  `Papers.arxiv_2305_03426.isometryWordEval_zero`,
  `Papers.arxiv_2305_03426.id_mem_isometryWordRange`,
  `Papers.arxiv_2305_03426.comp_mem_isometryWordRange`.

## Source correspondence

- Definition 1 (`The_RIFS_paper.tex`, lines 90–98):
  `Papers.arxiv_2305_03426.IsBanachContractionWith`,
  `Papers.arxiv_2305_03426.IsBanachContraction`, and Mathlib's
  `Isometry`.
- Definition 2 (`The_RIFS_paper.tex`, lines 100–111):
  `Papers.arxiv_2305_03426.IsContractionIFS`, `Dynamics.setHutchinsonOp`, `Dynamics.hutchinsonOp`,
  and
  `Papers.arxiv_2305_03426.weakHutchinsonOp`.
- Definition 3 (`The_RIFS_paper.tex`, lines 114–120):
  `TopologicalSpace.seqSetLimsup`, `TopologicalSpace.seqSetLiminf`, and
  `Papers.arxiv_2305_03426.HasKuratowskiLimit`.
- Definition 4 (`The_RIFS_paper.tex`, lines 124–136):
  `Papers.arxiv_2305_03426.IsInvariantSet`, `Papers.arxiv_2305_03426.IsHutchinsonAttractor`,
  `Papers.arxiv_2305_03426.IsSemiattractor`, `Papers.arxiv_2305_03426.IsMinimalInvariantSet`.
- Definition 5 and word compositions (`The_RIFS_paper.tex`, lines 155–159, 174):
  `Papers.arxiv_2305_03426.zeroFixingIsometryGroup`, `Papers.arxiv_2305_03426.IsRIFS`,
  `Papers.arxiv_2305_03426.isometryWordEval`, `Papers.arxiv_2305_03426.isometryWordRange`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03426

open Filter Set Topology
open scoped NNReal Topology

section BanachContractions

variable {X : Type*} [PseudoMetricSpace X]

/-- A self-map $f : X \to X$ on a pseudometric space is a Banach contraction with ratio
$\alpha \in \mathbb{R}$ if $0 \le \alpha < 1$ and
$\mathrm{dist}(f(x), f(y)) \le \alpha\, \mathrm{dist}(x, y)$ for all $x, y \in X$. -/
def IsBanachContractionWith (α : ℝ) (f : X → X) : Prop :=
  0 ≤ α ∧ α < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ α * dist x y

/-- Definitional equality for `Papers.arxiv_2305_03426.IsBanachContractionWith`. -/
lemma isBanachContractionWith_def (α : ℝ) (f : X → X) :
    IsBanachContractionWith α f =
      (0 ≤ α ∧ α < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ α * dist x y) :=
  rfl

/-- Simp characterization of `Papers.arxiv_2305_03426.IsBanachContractionWith`. -/
@[simp, grind =]
lemma isBanachContractionWith_iff {α : ℝ} {f : X → X} :
    IsBanachContractionWith α f ↔
      0 ≤ α ∧ α < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ α * dist x y :=
  Iff.rfl

/-- The contraction ratio $\alpha$ of `Papers.arxiv_2305_03426.IsBanachContractionWith` is
nonnegative. -/
lemma IsBanachContractionWith.nonneg {α : ℝ} {f : X → X}
    (hf : IsBanachContractionWith α f) : 0 ≤ α :=
  hf.1

/-- The contraction ratio $\alpha$ of `Papers.arxiv_2305_03426.IsBanachContractionWith` is
strictly less
than $1$. -/
lemma IsBanachContractionWith.lt_one {α : ℝ} {f : X → X}
    (hf : IsBanachContractionWith α f) : α < 1 :=
  hf.2.1

/-- Distance contraction bound $\mathrm{dist}(f(x), f(y)) \le \alpha\, \mathrm{dist}(x, y)$ for
`Papers.arxiv_2305_03426.IsBanachContractionWith`. -/
lemma IsBanachContractionWith.dist_le {α : ℝ} {f : X → X}
    (hf : IsBanachContractionWith α f) (x y : X) :
    dist (f x) (f y) ≤ α * dist x y :=
  hf.2.2 x y

/-- Every map satisfying `Papers.arxiv_2305_03426.IsBanachContractionWith` is Lipschitz with
constant
$\langle \alpha, h_{\ge 0}\rangle \in \mathbb{R}_{\ge 0}$. -/
lemma IsBanachContractionWith.lipschitzWith {α : ℝ} {f : X → X}
    (hf : IsBanachContractionWith α f) : LipschitzWith ⟨α, hf.nonneg⟩ f :=
  LipschitzWith.of_dist_le_mul hf.dist_le

/-- Every map satisfying `Papers.arxiv_2305_03426.IsBanachContractionWith` is continuous. -/
lemma IsBanachContractionWith.continuous {α : ℝ} {f : X → X}
    (hf : IsBanachContractionWith α f) : Continuous f :=
  hf.lipschitzWith.continuous

/-- On a metric space, `Papers.arxiv_2305_03426.IsBanachContractionWith` yields Mathlib's
`ContractingWith`. -/
lemma IsBanachContractionWith.contractingWith {Y : Type*} [MetricSpace Y] {α : ℝ} {f : Y → Y}
    (hf : IsBanachContractionWith α f) : ContractingWith ⟨α, hf.nonneg⟩ f :=
  ⟨Subtype.mk_lt_mk.mpr hf.lt_one, hf.lipschitzWith⟩

/-- Equivalence between `Papers.arxiv_2305_03426.IsBanachContractionWith` and `ContractingWith` on
a
metric space for nonnegative ratios $\alpha \in \mathbb{R}_{\ge 0}$. -/
theorem isBanachContractionWith_iff_contractingWith {Y : Type*} [MetricSpace Y]
    {α : ℝ≥0} {f : Y → Y} :
    IsBanachContractionWith (α : ℝ) f ↔ ContractingWith α f :=
  ⟨fun h ↦ h.contractingWith,
    fun h ↦ ⟨α.coe_nonneg, h.1, fun x y ↦ h.2.dist_le_mul x y⟩⟩

/-- A self-map $f : X \to X$ on a pseudometric space is a Banach contraction if there exists
a ratio $\alpha \in [0, 1)$ satisfying `Papers.arxiv_2305_03426.IsBanachContractionWith α f`. -/
def IsBanachContraction (f : X → X) : Prop :=
  ∃ α : ℝ, IsBanachContractionWith α f

/-- Definitional equality for `Papers.arxiv_2305_03426.IsBanachContraction`. -/
lemma isBanachContraction_def (f : X → X) :
    IsBanachContraction f = ∃ α : ℝ, IsBanachContractionWith α f :=
  rfl

/-- Simp characterization of `Papers.arxiv_2305_03426.IsBanachContraction`. -/
@[simp, grind =]
lemma isBanachContraction_iff {f : X → X} :
    IsBanachContraction f ↔ ∃ α : ℝ, IsBanachContractionWith α f :=
  Iff.rfl

/-- A map satisfying `Papers.arxiv_2305_03426.IsBanachContractionWith α f` is a Banach
contraction. -/
lemma IsBanachContractionWith.isBanachContraction {α : ℝ} {f : X → X}
    (hf : IsBanachContractionWith α f) : IsBanachContraction f :=
  ⟨α, hf⟩

/-- Every Banach contraction is continuous. -/
lemma IsBanachContraction.continuous {f : X → X} (hf : IsBanachContraction f) :
    Continuous f :=
  let ⟨_, hα⟩ := hf
  hα.continuous

/-- Precomposing a Banach contraction of ratio $\alpha$ with an isometry preserves the
contraction ratio $\alpha$. -/
theorem isBanachContractionWith_comp_of_isometry {α : ℝ} {f r : X → X}
    (hf : IsBanachContractionWith α f) (hr : Isometry r) :
    IsBanachContractionWith α (f ∘ r) :=
  ⟨hf.nonneg, hf.lt_one, fun x y ↦ by
    simpa only [Function.comp_apply, hr.dist_eq] using hf.dist_le (r x) (r y)⟩

/-- Postcomposing a Banach contraction of ratio $\alpha$ with an isometry preserves the
contraction ratio $\alpha$. -/
theorem isBanachContractionWith_of_isometry_comp {α : ℝ} {r f : X → X}
    (hr : Isometry r) (hf : IsBanachContractionWith α f) :
    IsBanachContractionWith α (r ∘ f) :=
  ⟨hf.nonneg, hf.lt_one, fun x y ↦ by
    simpa only [Function.comp_apply, hr.dist_eq] using hf.dist_le x y⟩

/-- Postcomposing a Banach contraction with an isometry yields a Banach contraction. -/
theorem isBanachContraction_of_isometry_comp {r f : X → X}
    (hr : Isometry r) (hf : IsBanachContraction f) :
    IsBanachContraction (r ∘ f) :=
  let ⟨_, hα⟩ := hf
  (isBanachContractionWith_of_isometry_comp hr hα).isBanachContraction

/-- Precomposing a Banach contraction with an isometry yields a Banach contraction. -/
theorem isBanachContraction_comp_isometry {f r : X → X}
    (hf : IsBanachContraction f) (hr : Isometry r) :
    IsBanachContraction (f ∘ r) :=
  let ⟨_, hα⟩ := hf
  (isBanachContractionWith_comp_of_isometry hα hr).isBanachContraction

end BanachContractions

section ContractionIFSAndWeakHutchinson

/-- A finite nonempty indexed family $w : \iota \to X \to X$ on a pseudometric space is a
contraction IFS if every member $w_i$ is a Banach contraction. -/
def IsContractionIFS {ι X : Type*} [PseudoMetricSpace X] (w : ι → X → X) : Prop :=
  Finite ι ∧ Nonempty ι ∧ ∀ i : ι, IsBanachContraction (w i)

/-- Definitional equality for `Papers.arxiv_2305_03426.IsContractionIFS`. -/
lemma isContractionIFS_def {ι X : Type*} [PseudoMetricSpace X] (w : ι → X → X) :
    IsContractionIFS w = (Finite ι ∧ Nonempty ι ∧ ∀ i : ι, IsBanachContraction (w i)) :=
  rfl

/-- Simp characterization of `Papers.arxiv_2305_03426.IsContractionIFS`. -/
@[simp, grind =]
lemma isContractionIFS_iff {ι X : Type*} [PseudoMetricSpace X] {w : ι → X → X} :
    IsContractionIFS w ↔ Finite ι ∧ Nonempty ι ∧ ∀ i : ι, IsBanachContraction (w i) :=
  Iff.rfl

/-- The index type of a contraction IFS is finite. -/
lemma IsContractionIFS.finite {ι X : Type*} [PseudoMetricSpace X] {w : ι → X → X}
    (hw : IsContractionIFS w) : Finite ι :=
  hw.1

/-- The index type of a contraction IFS is nonempty. -/
lemma IsContractionIFS.nonempty {ι X : Type*} [PseudoMetricSpace X] {w : ι → X → X}
    (hw : IsContractionIFS w) : Nonempty ι :=
  hw.2.1

/-- Every branch of a contraction IFS is a Banach contraction. -/
lemma IsContractionIFS.isBanachContraction {ι X : Type*} [PseudoMetricSpace X]
    {w : ι → X → X} (hw : IsContractionIFS w) (i : ι) : IsBanachContraction (w i) :=
  hw.2.2 i

/-- Every branch of a contraction IFS is continuous. -/
lemma IsContractionIFS.continuous {ι X : Type*} [PseudoMetricSpace X]
    {w : ι → X → X} (hw : IsContractionIFS w) (i : ι) : Continuous (w i) :=
  (hw.isBanachContraction i).continuous

/-- Every contraction IFS admits a uniform contraction ratio $\alpha \in [0, 1)$ valid for all
branches simultaneously. -/
theorem exists_uniform_isBanachContractionWith_of_isContractionIFS
    {ι X : Type*} [PseudoMetricSpace X] {w : ι → X → X} (hw : IsContractionIFS w) :
    ∃ α : ℝ, ∀ i : ι, IsBanachContractionWith α (w i) := by
  have hfin : Finite ι := hw.finite
  have hne : Nonempty ι := hw.nonempty
  cases nonempty_fintype ι
  choose α hα using fun i ↦ hw.isBanachContraction i
  refine ⟨Finset.univ.sup' Finset.univ_nonempty α, fun i ↦ ?_⟩
  refine ⟨(hα i).nonneg.trans (Finset.le_sup' α (Finset.mem_univ i)),
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦ (hα j).lt_one, fun x y ↦ ?_⟩
  exact ((hα i).dist_le x y).trans
    (mul_le_mul_of_nonneg_right (Finset.le_sup' α (Finset.mem_univ i)) dist_nonneg)

/-- For a finite nonempty index type $\iota$ on a pseudometric space $X$,
`Papers.arxiv_2305_03426.IsContractionIFS` is equivalent to `Dynamics.IsHyperbolicIFS`. -/
theorem isContractionIFS_iff_isHyperbolicIFS {ι X : Type*} [PseudoMetricSpace X]
    [Finite ι] [Nonempty ι] {w : ι → X → X} :
    IsContractionIFS w ↔ Dynamics.IsHyperbolicIFS w := by
  constructor
  · intro hw
    obtain ⟨α, hα⟩ := exists_uniform_isBanachContractionWith_of_isContractionIFS hw
    obtain ⟨i₀⟩ := hw.nonempty
    exact (Dynamics.isHyperbolicIFSWith_of_dist_le (hα i₀).nonneg (hα i₀).lt_one
      fun i x y ↦ (hα i).dist_le x y).isHyperbolicIFS
  · rintro ⟨r, hr⟩
    refine ⟨‹Finite ι›, ‹Nonempty ι›, fun i ↦ ?_⟩
    exact ⟨r, r.coe_nonneg, NNReal.coe_lt_one.mpr hr.lt_one,
      fun x y ↦ hr.dist_le_mul i x y⟩

/-- The weak Hutchinson operator $\widetilde{F}_w(A) := \overline{\bigcup_{i \in \iota} w_i(A)}$
associated with an indexed family of self-maps $w : \iota \to X \to X$. -/
def weakHutchinsonOp {ι X : Type*} [TopologicalSpace X] (w : ι → X → X) (A : Set X) : Set X :=
  closure (Dynamics.setHutchinsonOp w A)

/-- Definitional equality for `Papers.arxiv_2305_03426.weakHutchinsonOp`. -/
lemma weakHutchinsonOp_def {ι X : Type*} [TopologicalSpace X] (w : ι → X → X) :
    weakHutchinsonOp w = fun A ↦ closure (Dynamics.setHutchinsonOp w A) :=
  rfl

/-- Evaluation of `Papers.arxiv_2305_03426.weakHutchinsonOp` as the closure of
`Dynamics.setHutchinsonOp`. -/
@[simp, grind =]
lemma weakHutchinsonOp_apply {ι X : Type*} [TopologicalSpace X] (w : ι → X → X) (A : Set X) :
    weakHutchinsonOp w A = closure (Dynamics.setHutchinsonOp w A) :=
  rfl

/-- Membership characterization for `Papers.arxiv_2305_03426.weakHutchinsonOp`. -/
lemma mem_weakHutchinsonOp_iff {ι X : Type*} [TopologicalSpace X] {w : ι → X → X}
    {A : Set X} {x : X} :
    x ∈ weakHutchinsonOp w A ↔ ∀ U, IsOpen U → x ∈ U → ∃ i : ι, ∃ y ∈ A, w i y ∈ U := by
  rw [weakHutchinsonOp_apply, mem_closure_iff]
  refine forall₂_congr fun U _ ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨z, hzU, hz⟩
    obtain ⟨i, y, hyA, rfl⟩ := Dynamics.mem_setHutchinsonOp_iff.mp hz
    exact ⟨i, y, hyA, hzU⟩
  · rintro ⟨i, y, hyA, hwyU⟩
    exact ⟨w i y, hwyU, Dynamics.mem_setHutchinsonOp_iff.mpr ⟨i, y, hyA, rfl⟩⟩

/-- `Dynamics.setHutchinsonOp w A` is contained in `Papers.arxiv_2305_03426.weakHutchinsonOp w A`.
-/
lemma setHutchinsonOp_subset_weakHutchinsonOp {ι X : Type*} [TopologicalSpace X]
    (w : ι → X → X) (A : Set X) :
    Dynamics.setHutchinsonOp w A ⊆ weakHutchinsonOp w A :=
  subset_closure

/-- Every value of `Papers.arxiv_2305_03426.weakHutchinsonOp` is closed. -/
lemma isClosed_weakHutchinsonOp {ι X : Type*} [TopologicalSpace X]
    (w : ι → X → X) (A : Set X) :
    IsClosed (weakHutchinsonOp w A) :=
  isClosed_closure

/-- Monotonicity of `Papers.arxiv_2305_03426.weakHutchinsonOp w`. -/
theorem mono_weakHutchinsonOp {ι X : Type*} [TopologicalSpace X] (w : ι → X → X) :
    Monotone (weakHutchinsonOp w) :=
  fun _ _ hAB ↦ closure_mono (Dynamics.setHutchinsonOp_mono hAB)

/-- When every branch $w_i$ is continuous, applying `Papers.arxiv_2305_03426.weakHutchinsonOp w`
to the
closure of $A$ agrees with applying it to $A$. -/
theorem weakHutchinsonOp_closure_eq {ι X : Type*} [TopologicalSpace X] {w : ι → X → X}
    (hw : ∀ i : ι, Continuous (w i)) (A : Set X) :
    weakHutchinsonOp w (closure A) = weakHutchinsonOp w A := by
  refine subset_antisymm ?_ (mono_weakHutchinsonOp w subset_closure)
  rw [weakHutchinsonOp_apply]
  refine (isClosed_weakHutchinsonOp w A).closure_subset_iff.mpr ?_
  rw [Dynamics.setHutchinsonOp_apply]
  refine iUnion_subset fun i ↦ ?_
  exact (image_closure_subset_closure_image (hw i)).trans
    (closure_mono (Dynamics.image_subset_setHutchinsonOp w A i))

/-- For continuous maps $w_i$ and $0 < n$, the $n$-th iterate of
`Papers.arxiv_2305_03426.weakHutchinsonOp w` equals the closure of the $n$-th iterate of
`Dynamics.setHutchinsonOp w`. -/
theorem iterate_weakHutchinsonOp_eq_closure {ι X : Type*} [TopologicalSpace X] {w : ι → X → X}
    (hw : ∀ i : ι, Continuous (w i)) {n : ℕ} (hn : 0 < n) (A : Set X) :
    (weakHutchinsonOp w)^[n] A = closure ((Dynamics.setHutchinsonOp w)^[n] A) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction k with
  | zero => simp [weakHutchinsonOp_apply]
  | succ k ih =>
    conv_lhs => rw [Function.iterate_succ_apply']
    conv_rhs => rw [Function.iterate_succ_apply']
    rw [ih (Nat.succ_pos k), weakHutchinsonOp_closure_eq hw, weakHutchinsonOp_apply]

end ContractionIFSAndWeakHutchinson

section KuratowskiLimits

/-- A sequence of subsets `S : ℕ → Set X` has Kuratowski limit $A \subseteq X$ if its lower and
upper Kuratowski sequential limits both equal $A$. -/
def HasKuratowskiLimit {X : Type*} [TopologicalSpace X] (S : ℕ → Set X) (A : Set X) : Prop :=
  TopologicalSpace.seqSetLiminf S = A ∧ TopologicalSpace.seqSetLimsup S = A

/-- Definitional equality for `Papers.arxiv_2305_03426.HasKuratowskiLimit`. -/
lemma hasKuratowskiLimit_def {X : Type*} [TopologicalSpace X] (S : ℕ → Set X) (A : Set X) :
    HasKuratowskiLimit S A =
      (TopologicalSpace.seqSetLiminf S = A ∧ TopologicalSpace.seqSetLimsup S = A) :=
  rfl

/-- Simp characterization of `Papers.arxiv_2305_03426.HasKuratowskiLimit`. -/
@[simp, grind =]
lemma hasKuratowskiLimit_iff {X : Type*} [TopologicalSpace X] {S : ℕ → Set X} {A : Set X} :
    HasKuratowskiLimit S A ↔
      TopologicalSpace.seqSetLiminf S = A ∧ TopologicalSpace.seqSetLimsup S = A :=
  Iff.rfl

/-- Alternative characterization of `Papers.arxiv_2305_03426.HasKuratowskiLimit` as equality of
the lower
and upper Kuratowski limits together with equality to $A$. -/
theorem hasKuratowskiLimit_iff_eq_and_eq {X : Type*} [TopologicalSpace X]
    {S : ℕ → Set X} {A : Set X} :
    HasKuratowskiLimit S A ↔
      TopologicalSpace.seqSetLiminf S = TopologicalSpace.seqSetLimsup S ∧
        TopologicalSpace.seqSetLiminf S = A :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.trans h2.symm, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1.symm.trans h2⟩⟩

/-- Any Kuratowski limit set is closed. -/
theorem isClosed_of_hasKuratowskiLimit {X : Type*} [TopologicalSpace X]
    {S : ℕ → Set X} {A : Set X} (h : HasKuratowskiLimit S A) : IsClosed A :=
  h.1 ▸ TopologicalSpace.isClosed_seqSetLiminf S

/-- In a first-countable space, a point lies in `TopologicalSpace.seqSetLimsup S` if and only
if it is the limit of a sequence `(u n)` satisfying `u n ∈ S n` for infinitely many `n`. -/
theorem mem_seqSetLimsup_iff_exists_tendsto_frequently {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {S : ℕ → Set X} {x : X} :
    x ∈ TopologicalSpace.seqSetLimsup S ↔
      ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ ∃ᶠ n in atTop, u n ∈ S n := by
  classical
  constructor
  · intro hx
    obtain ⟨φ, v, hφ, hv, hvS⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hx
    let u : ℕ → X := fun n ↦ if h : ∃ k : ℕ, φ k = n then v h.choose else x
    have hu_phi : ∀ k : ℕ, u (φ k) = v k := fun k ↦ by
      dsimp only [u]
      split_ifs with h
      · exact congrArg v (hφ.injective h.choose_spec)
      · exact absurd ⟨k, rfl⟩ h
    refine ⟨u, ?_, frequently_atTop.mpr fun N ↦
      ⟨φ N, hφ.id_le N, by rw [hu_phi]; exact hvS N⟩⟩
    refine tendsto_nhds.mpr fun U hU hxU ↦ ?_
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hv.eventually (hU.mem_nhds hxU))
    refine eventually_atTop.mpr ⟨φ K, fun n hn ↦ ?_⟩
    dsimp only [u]
    split_ifs with h
    · rw [← h.choose_spec] at hn
      exact hK h.choose (hφ.le_iff_le.mp hn)
    · exact hxU
  · rintro ⟨u, hu, hfreq⟩
    rw [TopologicalSpace.mem_seqSetLimsup_iff]
    intro U hU
    exact (hfreq.and_eventually (hu.eventually hU)).mono fun _ ⟨hnS, hnU⟩ ↦ ⟨u _, hnU, hnS⟩

/-- In a first-countable space, for a sequence of nonempty sets `S : ℕ → Set X`, a point lies
in `TopologicalSpace.seqSetLiminf S` if and only if it is the limit of a sequence `(u n)` with
`u n ∈ S n` for every `n : ℕ`. -/
theorem mem_seqSetLiminf_iff_exists_tendsto_forall {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {S : ℕ → Set X} (hS : ∀ n : ℕ, (S n).Nonempty) {x : X} :
    x ∈ TopologicalSpace.seqSetLiminf S ↔
      ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ ∀ n : ℕ, u n ∈ S n := by
  classical
  constructor
  · intro hx
    obtain ⟨v, hv, hvS⟩ := TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp hx
    let u : ℕ → X := fun n ↦ if v n ∈ S n then v n else (hS n).some
    refine ⟨u, hv.congr' (hvS.mono fun n hn ↦ ?_), fun n ↦ ?_⟩
    · dsimp only [u]
      split_ifs
      rfl
    · dsimp only [u]
      split_ifs with h
      · exact h
      · exact (hS n).some_mem
  · rintro ⟨u, hu, huS⟩
    exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
      ⟨u, hu, Eventually.of_forall huS⟩

private lemma eventually_add_nat_iff {P : ℕ → Prop} (k : ℕ) :
    (∀ᶠ n in atTop, P (n + k)) ↔ ∀ᶠ n in atTop, P n := by
  simp only [eventually_atTop]
  refine ⟨fun ⟨N, hN⟩ ↦ ⟨N + k, fun m hm ↦ ?_⟩, fun ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦ hN (n + k) (by omega)⟩⟩
  have hmk : m - k + k = m := by omega
  rw [← hmk]
  exact hN (m - k) (by omega)

private lemma frequently_add_nat_iff {P : ℕ → Prop} (k : ℕ) :
    (∃ᶠ n in atTop, P (n + k)) ↔ ∃ᶠ n in atTop, P n := by
  simp only [frequently_atTop]
  refine ⟨fun h N ↦ let ⟨n, hn, hP⟩ := h N; ⟨n + k, by omega, hP⟩, fun h N ↦ ?_⟩
  obtain ⟨m, hm, hP⟩ := h (N + k)
  refine ⟨m - k, by omega, ?_⟩
  have hmk : m - k + k = m := by omega
  rwa [hmk]

/-- Shifting a sequence of sets by `k : ℕ` preserves `TopologicalSpace.seqSetLiminf`. -/
theorem seqSetLiminf_shift {X : Type*} [TopologicalSpace X] (S : ℕ → Set X) (k : ℕ) :
    TopologicalSpace.seqSetLiminf (fun n ↦ S (n + k)) = TopologicalSpace.seqSetLiminf S := by
  ext x
  simp only [TopologicalSpace.mem_seqSetLiminf_iff]
  exact forall₂_congr fun U _ ↦ eventually_add_nat_iff (P := fun n ↦ (U ∩ S n).Nonempty) k

/-- Shifting a sequence of sets by `k : ℕ` preserves `TopologicalSpace.seqSetLimsup`. -/
theorem seqSetLimsup_shift {X : Type*} [TopologicalSpace X] (S : ℕ → Set X) (k : ℕ) :
    TopologicalSpace.seqSetLimsup (fun n ↦ S (n + k)) = TopologicalSpace.seqSetLimsup S := by
  ext x
  simp only [TopologicalSpace.mem_seqSetLimsup_iff]
  exact forall₂_congr fun U _ ↦ frequently_add_nat_iff (P := fun n ↦ (U ∩ S n).Nonempty) k

end KuratowskiLimits

section InvariantAndAttractors

/-- A subset $A \subseteq X$ is an invariant set of $w : \iota \to X \to X$ if $A$ is nonempty,
closed, and satisfies `Dynamics.setHutchinsonOp w A = A`. -/
def IsInvariantSet {ι X : Type*} [TopologicalSpace X] (w : ι → X → X) (A : Set X) : Prop :=
  A.Nonempty ∧ IsClosed A ∧ Dynamics.setHutchinsonOp w A = A

/-- Definitional equality for `Papers.arxiv_2305_03426.IsInvariantSet`. -/
lemma isInvariantSet_def {ι X : Type*} [TopologicalSpace X] (w : ι → X → X) (A : Set X) :
    IsInvariantSet w A = (A.Nonempty ∧ IsClosed A ∧ Dynamics.setHutchinsonOp w A = A) :=
  rfl

/-- Simp characterization of `Papers.arxiv_2305_03426.IsInvariantSet`. -/
@[simp, grind =]
lemma isInvariantSet_iff {ι X : Type*} [TopologicalSpace X] {w : ι → X → X} {A : Set X} :
    IsInvariantSet w A ↔ A.Nonempty ∧ IsClosed A ∧ Dynamics.setHutchinsonOp w A = A :=
  Iff.rfl

/-- An invariant set is nonempty. -/
lemma IsInvariantSet.nonempty {ι X : Type*} [TopologicalSpace X] {w : ι → X → X} {A : Set X}
    (h : IsInvariantSet w A) : A.Nonempty :=
  h.1

/-- An invariant set is closed. -/
lemma IsInvariantSet.isClosed {ι X : Type*} [TopologicalSpace X] {w : ι → X → X} {A : Set X}
    (h : IsInvariantSet w A) : IsClosed A :=
  h.2.1

/-- An invariant set is a fixed point of `Dynamics.setHutchinsonOp`. -/
lemma IsInvariantSet.setHutchinsonOp_eq {ι X : Type*} [TopologicalSpace X] {w : ι → X → X}
    {A : Set X} (h : IsInvariantSet w A) : Dynamics.setHutchinsonOp w A = A :=
  h.2.2

/-- A subset $A \subseteq X$ of a pseudometric space is a Hutchinson attractor of
$w : \iota \to X \to X$ if $A$ is nonempty, closed, and bounded, and the iterates
`(Dynamics.setHutchinsonOp w)^[n] S` converge to $A$ in `Metric.hausdorffEDist` for every
nonempty closed bounded set $S \subseteq X$. -/
def IsHutchinsonAttractor {ι X : Type*} [PseudoMetricSpace X] (w : ι → X → X) (A : Set X) :
    Prop :=
  A.Nonempty ∧ IsClosed A ∧ Bornology.IsBounded A ∧
    ∀ S : Set X, S.Nonempty → IsClosed S → Bornology.IsBounded S →
      Tendsto (fun n ↦ Metric.hausdorffEDist ((Dynamics.setHutchinsonOp w)^[n] S) A) atTop (𝓝 0)

/-- Definitional equality for `Papers.arxiv_2305_03426.IsHutchinsonAttractor`. -/
lemma isHutchinsonAttractor_def {ι X : Type*} [PseudoMetricSpace X] (w : ι → X → X)
    (A : Set X) :
    IsHutchinsonAttractor w A =
      (A.Nonempty ∧ IsClosed A ∧ Bornology.IsBounded A ∧
        ∀ S : Set X, S.Nonempty → IsClosed S → Bornology.IsBounded S →
          Tendsto (fun n ↦ Metric.hausdorffEDist ((Dynamics.setHutchinsonOp w)^[n] S) A)
            atTop (𝓝 0)) :=
  rfl

/-- Simp characterization of `Papers.arxiv_2305_03426.IsHutchinsonAttractor`. -/
@[simp, grind =]
lemma isHutchinsonAttractor_iff {ι X : Type*} [PseudoMetricSpace X] {w : ι → X → X}
    {A : Set X} :
    IsHutchinsonAttractor w A ↔
      A.Nonempty ∧ IsClosed A ∧ Bornology.IsBounded A ∧
        ∀ S : Set X, S.Nonempty → IsClosed S → Bornology.IsBounded S →
          Tendsto (fun n ↦ Metric.hausdorffEDist ((Dynamics.setHutchinsonOp w)^[n] S) A)
            atTop (𝓝 0) :=
  Iff.rfl

/-- A Hutchinson attractor is nonempty. -/
lemma IsHutchinsonAttractor.nonempty {ι X : Type*} [PseudoMetricSpace X] {w : ι → X → X}
    {A : Set X} (h : IsHutchinsonAttractor w A) : A.Nonempty :=
  h.1

/-- A Hutchinson attractor is closed. -/
lemma IsHutchinsonAttractor.isClosed {ι X : Type*} [PseudoMetricSpace X] {w : ι → X → X}
    {A : Set X} (h : IsHutchinsonAttractor w A) : IsClosed A :=
  h.2.1

/-- A Hutchinson attractor is bounded. -/
lemma IsHutchinsonAttractor.isBounded {ι X : Type*} [PseudoMetricSpace X] {w : ι → X → X}
    {A : Set X} (h : IsHutchinsonAttractor w A) : Bornology.IsBounded A :=
  h.2.2.1

/-- The set-level Hutchinson iterates starting from any nonempty closed bounded set converge in
Hausdorff extended distance to a Hutchinson attractor. -/
lemma IsHutchinsonAttractor.tendsto_hausdorffEDist {ι X : Type*} [PseudoMetricSpace X]
    {w : ι → X → X} {A : Set X} (h : IsHutchinsonAttractor w A) {S : Set X}
    (hSne : S.Nonempty) (hScl : IsClosed S) (hSbdd : Bornology.IsBounded S) :
    Tendsto (fun n ↦ Metric.hausdorffEDist ((Dynamics.setHutchinsonOp w)^[n] S) A) atTop (𝓝 0) :=
  h.2.2.2 S hSne hScl hSbdd

/-- Real-valued Hausdorff distance characterization of
`Papers.arxiv_2305_03426.IsHutchinsonAttractor`,
explicitly guarding Mathlib's totalized default `Metric.hausdorffDist s t = 0` when
`Metric.hausdorffEDist s t = ⊤`. -/
theorem isHutchinsonAttractor_iff_hausdorffDist {ι X : Type*} [PseudoMetricSpace X]
    {w : ι → X → X} {A : Set X} :
    IsHutchinsonAttractor w A ↔
      A.Nonempty ∧ IsClosed A ∧ Bornology.IsBounded A ∧
        ∀ S : Set X, S.Nonempty → IsClosed S → Bornology.IsBounded S →
          (∀ᶠ n in atTop, Metric.hausdorffEDist ((Dynamics.setHutchinsonOp w)^[n] S) A ≠ ⊤) ∧
            Tendsto (fun n ↦ Metric.hausdorffDist ((Dynamics.setHutchinsonOp w)^[n] S) A)
              atTop (𝓝 0) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₄_congr fun S _ _ _ ↦ ⟨fun htend ↦ ⟨?_, ?_⟩, fun ⟨hfin, htend⟩ ↦ ?_⟩
  · exact (htend.eventually (Iio_mem_nhds ENNReal.zero_lt_top)).mono fun _ hn ↦ hn.ne
  · exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  · have hlim := (ENNReal.continuous_ofReal.tendsto 0).comp htend
    rw [ENNReal.ofReal_zero] at hlim
    exact hlim.congr' (hfin.mono fun n hn ↦ ENNReal.ofReal_toReal hn)

private lemma nonempty_and_isBounded_iterate_setHutchinsonOp {ι X : Type*} [PseudoMetricSpace X]
    {w : ι → X → X} (hw : IsContractionIFS w) {S : Set X}
    (hSne : S.Nonempty) (hSbdd : Bornology.IsBounded S) (n : ℕ) :
    ((Dynamics.setHutchinsonOp w)^[n] S).Nonempty ∧
      Bornology.IsBounded ((Dynamics.setHutchinsonOp w)^[n] S) := by
  have hfin : Finite ι := hw.finite
  obtain ⟨i₀⟩ := hw.nonempty
  induction n with
  | zero => exact ⟨hSne, hSbdd⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Dynamics.setHutchinsonOp_apply]
    refine ⟨(ih.1.image (w i₀)).mono (subset_iUnion (fun i ↦ w i '' _) i₀),
      Bornology.isBounded_iUnion.mpr fun i ↦ ?_⟩
    obtain ⟨α, hα⟩ := hw.isBanachContraction i
    exact hα.lipschitzWith.isBounded_image ih.2

/-- For a contraction IFS, `Papers.arxiv_2305_03426.IsHutchinsonAttractor` is equivalent to
convergence in
the real-valued Hausdorff distance `Metric.hausdorffDist` without an explicit finiteness
guard. -/
theorem IsContractionIFS.isHutchinsonAttractor_iff_hausdorffDist {ι X : Type*}
    [PseudoMetricSpace X] {w : ι → X → X} (hw : IsContractionIFS w) {A : Set X} :
    IsHutchinsonAttractor w A ↔
      A.Nonempty ∧ IsClosed A ∧ Bornology.IsBounded A ∧
        ∀ S : Set X, S.Nonempty → IsClosed S → Bornology.IsBounded S →
          Tendsto (fun n ↦ Metric.hausdorffDist ((Dynamics.setHutchinsonOp w)^[n] S) A)
            atTop (𝓝 0) := by
  rw [Papers.arxiv_2305_03426.isHutchinsonAttractor_iff_hausdorffDist]
  refine and_congr_right fun hAne ↦ and_congr_right fun _ ↦ and_congr_right fun hAbdd ↦
    forall₄_congr fun S hSne _ hSbdd ↦ ?_
  refine ⟨fun h ↦ h.2, fun htend ↦ ⟨Eventually.of_forall fun n ↦ ?_, htend⟩⟩
  obtain ⟨hne, hbdd⟩ := nonempty_and_isBounded_iterate_setHutchinsonOp hw hSne hSbdd n
  exact Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne hAne hbdd hAbdd

/-- A Hutchinson attractor of $w$ is unique. -/
theorem isHutchinsonAttractor_unique {ι X : Type*} [PseudoMetricSpace X] {w : ι → X → X}
    {A B : Set X} (hA : IsHutchinsonAttractor w A) (hB : IsHutchinsonAttractor w B) :
    A = B := by
  have htA := hA.tendsto_hausdorffEDist hA.nonempty hA.isClosed hA.isBounded
  have htB := hB.tendsto_hausdorffEDist hA.nonempty hA.isClosed hA.isBounded
  have hsum : Tendsto
      (fun n ↦ Metric.hausdorffEDist A ((Dynamics.setHutchinsonOp w)^[n] A) +
        Metric.hausdorffEDist ((Dynamics.setHutchinsonOp w)^[n] A) B) atTop (𝓝 0) := by
    have htA' : Tendsto
        (fun n ↦ Metric.hausdorffEDist A ((Dynamics.setHutchinsonOp w)^[n] A)) atTop (𝓝 0) := by
      simpa only [Metric.hausdorffEDist_comm] using htA
    simpa only [add_zero] using htA'.add htB
  have hzero : Metric.hausdorffEDist A B = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hsum fun _ ↦ Metric.hausdorffEDist_triangle)
    zero_le
  exact (hA.isClosed.hausdorffEDist_zero_iff hB.isClosed).mp hzero

/-- A subset $A \subseteq X$ is a semiattractor of $w : \iota \to X \to X$ if $A$ is nonempty,
closed, and equals $\bigcap_{x \in X} \liminf_{n \to \infty} F_w^n(\{x\})$. -/
def IsSemiattractor {ι X : Type*} [TopologicalSpace X] (w : ι → X → X) (A : Set X) : Prop :=
  A.Nonempty ∧ IsClosed A ∧
    (⋂ x : X, TopologicalSpace.seqSetLiminf (fun n ↦ (Dynamics.setHutchinsonOp w)^[n] {x})) = A

/-- Definitional equality for `Papers.arxiv_2305_03426.IsSemiattractor`. -/
lemma isSemiattractor_def {ι X : Type*} [TopologicalSpace X] (w : ι → X → X) (A : Set X) :
    IsSemiattractor w A =
      (A.Nonempty ∧ IsClosed A ∧
        (⋂ x : X,
          TopologicalSpace.seqSetLiminf (fun n ↦ (Dynamics.setHutchinsonOp w)^[n] {x})) = A) :=
  rfl

/-- Simp characterization of `Papers.arxiv_2305_03426.IsSemiattractor`. -/
@[simp, grind =]
lemma isSemiattractor_iff {ι X : Type*} [TopologicalSpace X] {w : ι → X → X} {A : Set X} :
    IsSemiattractor w A ↔
      A.Nonempty ∧ IsClosed A ∧
        (⋂ x : X,
          TopologicalSpace.seqSetLiminf (fun n ↦ (Dynamics.setHutchinsonOp w)^[n] {x})) = A :=
  Iff.rfl

/-- A semiattractor is nonempty. -/
lemma IsSemiattractor.nonempty {ι X : Type*} [TopologicalSpace X] {w : ι → X → X} {A : Set X}
    (h : IsSemiattractor w A) : A.Nonempty :=
  h.1

/-- A semiattractor is closed. -/
lemma IsSemiattractor.isClosed {ι X : Type*} [TopologicalSpace X] {w : ι → X → X} {A : Set X}
    (h : IsSemiattractor w A) : IsClosed A :=
  h.2.1

/-- A semiattractor equals the intersection over all $x \in X$ of the Kuratowski lower limits
of `(Dynamics.setHutchinsonOp w)^[n] {x}`. -/
lemma IsSemiattractor.iInter_seqSetLiminf_eq {ι X : Type*} [TopologicalSpace X]
    {w : ι → X → X} {A : Set X} (h : IsSemiattractor w A) :
    (⋂ x : X, TopologicalSpace.seqSetLiminf (fun n ↦ (Dynamics.setHutchinsonOp w)^[n] {x})) = A :=
  h.2.2

/-- A semiattractor of $w$ is unique. -/
theorem isSemiattractor_unique {ι X : Type*} [TopologicalSpace X] {w : ι → X → X}
    {A B : Set X} (hA : IsSemiattractor w A) (hB : IsSemiattractor w B) :
    A = B :=
  hA.iInter_seqSetLiminf_eq.symm.trans hB.iInter_seqSetLiminf_eq

/-- A subset $A \subseteq X$ is a minimal invariant set of $w : \iota \to X \to X$ if $A$ is an
invariant set of $w$ and $A \subseteq S$ for every invariant set $S$ of $w$. -/
def IsMinimalInvariantSet {ι X : Type*} [TopologicalSpace X] (w : ι → X → X) (A : Set X) :
    Prop :=
  IsInvariantSet w A ∧ ∀ S : Set X, IsInvariantSet w S → A ⊆ S

/-- Definitional equality for `Papers.arxiv_2305_03426.IsMinimalInvariantSet`. -/
lemma isMinimalInvariantSet_def {ι X : Type*} [TopologicalSpace X] (w : ι → X → X)
    (A : Set X) :
    IsMinimalInvariantSet w A = (IsInvariantSet w A ∧ ∀ S : Set X, IsInvariantSet w S → A ⊆ S) :=
  rfl

/-- Simp characterization of `Papers.arxiv_2305_03426.IsMinimalInvariantSet`. -/
@[simp, grind =]
lemma isMinimalInvariantSet_iff {ι X : Type*} [TopologicalSpace X] {w : ι → X → X}
    {A : Set X} :
    IsMinimalInvariantSet w A ↔ IsInvariantSet w A ∧ ∀ S : Set X, IsInvariantSet w S → A ⊆ S :=
  Iff.rfl

/-- A minimal invariant set is an invariant set. -/
lemma IsMinimalInvariantSet.isInvariantSet {ι X : Type*} [TopologicalSpace X]
    {w : ι → X → X} {A : Set X} (h : IsMinimalInvariantSet w A) : IsInvariantSet w A :=
  h.1

/-- A minimal invariant set is nonempty. -/
lemma IsMinimalInvariantSet.nonempty {ι X : Type*} [TopologicalSpace X]
    {w : ι → X → X} {A : Set X} (h : IsMinimalInvariantSet w A) : A.Nonempty :=
  h.isInvariantSet.nonempty

/-- A minimal invariant set is closed. -/
lemma IsMinimalInvariantSet.isClosed {ι X : Type*} [TopologicalSpace X]
    {w : ι → X → X} {A : Set X} (h : IsMinimalInvariantSet w A) : IsClosed A :=
  h.isInvariantSet.isClosed

/-- A minimal invariant set is a fixed point of `Dynamics.setHutchinsonOp`. -/
lemma IsMinimalInvariantSet.setHutchinsonOp_eq {ι X : Type*} [TopologicalSpace X]
    {w : ι → X → X} {A : Set X} (h : IsMinimalInvariantSet w A) :
    Dynamics.setHutchinsonOp w A = A :=
  h.isInvariantSet.setHutchinsonOp_eq

/-- A minimal invariant set is contained in every invariant set. -/
lemma IsMinimalInvariantSet.subset_of_isInvariantSet {ι X : Type*} [TopologicalSpace X]
    {w : ι → X → X} {A : Set X} (h : IsMinimalInvariantSet w A) {S : Set X}
    (hS : IsInvariantSet w S) : A ⊆ S :=
  h.2 S hS

/-- A minimal invariant set of $w$ is unique. -/
theorem isMinimalInvariantSet_unique {ι X : Type*} [TopologicalSpace X] {w : ι → X → X}
    {A B : Set X} (hA : IsMinimalInvariantSet w A) (hB : IsMinimalInvariantSet w B) :
    A = B :=
  Subset.antisymm (hA.subset_of_isInvariantSet hB.isInvariantSet)
    (hB.subset_of_isInvariantSet hA.isInvariantSet)

end InvariantAndAttractors

section RIFSDefinitions

/-- The group $C$ of isometric equivalences $T : \mathbb{R}^d \simeq_i \mathbb{R}^d$ fixing
the origin, $T(0) = 0$. -/
def zeroFixingIsometryGroup (d : ℕ) :
    Subgroup ((EuclideanSpace ℝ (Fin d)) ≃ᵢ (EuclideanSpace ℝ (Fin d))) where
  carrier := {T | T 0 = 0}
  mul_mem' {T₁ T₂} h₁ h₂ := by
    change T₁ (T₂ 0) = 0
    rw [show T₂ 0 = 0 from h₂, show T₁ 0 = 0 from h₁]
  one_mem' := rfl
  inv_mem' {T} h := by
    change T⁻¹ 0 = 0
    calc T⁻¹ 0 = T⁻¹ (T 0) := by rw [show T 0 = 0 from h]
      _ = 0 := T.inv_apply_self 0

/-- Membership characterization for `Papers.arxiv_2305_03426.zeroFixingIsometryGroup`. -/
@[simp, grind =]
lemma mem_zeroFixingIsometryGroup_iff {d : ℕ}
    {T : (EuclideanSpace ℝ (Fin d)) ≃ᵢ (EuclideanSpace ℝ (Fin d))} :
    T ∈ zeroFixingIsometryGroup d ↔ T 0 = 0 :=
  Iff.rfl

private theorem bijective_of_isometry_fix {X : Type*} [MetricSpace X] [ProperSpace X]
    {f : X → X} (hf : Isometry f) {x₀ : X} (hx₀ : f x₀ = x₀) : Function.Bijective f := by
  refine ⟨hf.injective, fun y ↦ ?_⟩
  let r : ℝ := dist y x₀
  let K : Set X := Metric.closedBall x₀ r
  have hmaps : MapsTo f K K := fun z hz ↦ by
    change dist (f z) x₀ ≤ r
    rw [← hx₀, hf.dist_eq]
    exact hz
  let g : K → K := hmaps.restrict f K K
  have hcompact : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ r)
  have hg : Isometry g := fun a b ↦ hf.edist_eq a b
  obtain ⟨⟨z, hz⟩, hgz⟩ := hg.surjective_of_compactSpace ⟨y, Metric.mem_closedBall.mpr le_rfl⟩
  exact ⟨z, congrArg Subtype.val hgz⟩

/-- Any isometric self-map of a proper metric space equipped with `0` that fixes `0` is
bijective. -/
theorem bijective_of_isometry_zero_eq_zero {X : Type*} [MetricSpace X] [ProperSpace X] [Zero X]
    {f : X → X} (hf : Isometry f) (hf0 : f 0 = 0) : Function.Bijective f :=
  bijective_of_isometry_fix hf hf0

private noncomputable def isometryEquivOfProperNormed {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {f : E → E} (hf : Isometry f) : E ≃ᵢ E :=
  let g : E → E := fun y ↦ f y - f 0
  have hg : Isometry g := Isometry.of_dist_eq fun a b ↦ by
    simpa only [g, dist_sub_right] using hf.dist_eq a b
  have hg_bij : Function.Bijective g := bijective_of_isometry_zero_eq_zero hg (sub_self (f 0))
  have hf_bij : Function.Bijective f := ⟨hf.injective, fun z ↦
    let ⟨y, hy⟩ := hg_bij.2 (z - f 0)
    ⟨y, eq_add_of_sub_eq hy |>.trans (sub_add_cancel z (f 0))⟩⟩
  ⟨Equiv.ofBijective f hf_bij, hf⟩

/-- On a proper normed group (such as $\mathbb{R}^d$), every isometry $f : E \to E$ maps
closed balls onto closed balls: $f(\overline{B}(x, r)) = \overline{B}(f(x), r)$. -/
theorem image_closedBall_eq_of_isometry {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {f : E → E} (hf : Isometry f) (x : E) (r : ℝ) :
    f '' Metric.closedBall x r = Metric.closedBall (f x) r :=
  (isometryEquivOfProperNormed hf).image_closedBall x r

/-- On a proper normed group (such as $\mathbb{R}^d$), every isometry $f : E \to E$ maps
spheres onto spheres: $f(S(x, r)) = S(f(x), r)$. -/
theorem image_sphere_eq_of_isometry {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {f : E → E} (hf : Isometry f) (x : E) (r : ℝ) :
    f '' Metric.sphere x r = Metric.sphere (f x) r :=
  (isometryEquivOfProperNormed hf).image_sphere x r

/-- An R-IFS on $\mathbb{R}^d$ ($d > 0$) consists of finite nonempty families of zero-fixing
isometries $R : \iota_R \to \mathbb{R}^d \to \mathbb{R}^d$ and Banach contractions
$f : \iota_F \to \mathbb{R}^d \to \mathbb{R}^d$. -/
def IsRIFS {d : ℕ} {ιR ιF : Type*}
    (R : ιR → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : ιF → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < d ∧ Finite ιR ∧ Nonempty ιR ∧ Finite ιF ∧ Nonempty ιF ∧
    (∀ i : ιR, Isometry (R i) ∧ R i 0 = 0) ∧ (∀ j : ιF, IsBanachContraction (f j))

/-- Definitional equality for `Papers.arxiv_2305_03426.IsRIFS`. -/
lemma isRIFS_def {d : ℕ} {ιR ιF : Type*}
    (R : ιR → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : ιF → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsRIFS R f = (0 < d ∧ Finite ιR ∧ Nonempty ιR ∧ Finite ιF ∧ Nonempty ιF ∧
      (∀ i : ιR, Isometry (R i) ∧ R i 0 = 0) ∧ (∀ j : ιF, IsBanachContraction (f j))) :=
  rfl

/-- Simp characterization of `Papers.arxiv_2305_03426.IsRIFS`. -/
@[simp, grind =]
lemma isRIFS_iff {d : ℕ} {ιR ιF : Type*}
    {R : ιR → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : ιF → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsRIFS R f ↔ 0 < d ∧ Finite ιR ∧ Nonempty ιR ∧ Finite ιF ∧ Nonempty ιF ∧
      (∀ i : ιR, Isometry (R i) ∧ R i 0 = 0) ∧ (∀ j : ιF, IsBanachContraction (f j)) :=
  Iff.rfl

/-- The ambient Euclidean dimension $d$ of an R-IFS is strictly positive. -/
lemma IsRIFS.dim_pos {d : ℕ} {ιR ιF : Type*}
    {R : ιR → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : ιF → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (h : IsRIFS R f) :
    0 < d :=
  h.1

/-- The index type of the isometry family of an R-IFS is finite. -/
lemma IsRIFS.finite_isometry {d : ℕ} {ιR ιF : Type*}
    {R : ιR → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : ιF → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (h : IsRIFS R f) :
    Finite ιR :=
  h.2.1

/-- The index type of the isometry family of an R-IFS is nonempty. -/
lemma IsRIFS.nonempty_isometry {d : ℕ} {ιR ιF : Type*}
    {R : ιR → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : ιF → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (h : IsRIFS R f) :
    Nonempty ιR :=
  h.2.2.1

/-- The index type of the contraction family of an R-IFS is finite. -/
lemma IsRIFS.finite_contraction {d : ℕ} {ιR ιF : Type*}
    {R : ιR → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : ιF → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (h : IsRIFS R f) :
    Finite ιF :=
  h.2.2.2.1

/-- The index type of the contraction family of an R-IFS is nonempty. -/
lemma IsRIFS.nonempty_contraction {d : ℕ} {ιR ιF : Type*}
    {R : ιR → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : ιF → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (h : IsRIFS R f) :
    Nonempty ιF :=
  h.2.2.2.2.1

/-- Each map $R_i$ in an R-IFS is an isometry. -/
lemma IsRIFS.isometry {d : ℕ} {ιR ιF : Type*}
    {R : ιR → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : ιF → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (h : IsRIFS R f)
    (i : ιR) : Isometry (R i) :=
  (h.2.2.2.2.2.1 i).1

/-- Each isometry $R_i$ in an R-IFS fixes the origin $0$. -/
lemma IsRIFS.map_zero {d : ℕ} {ιR ιF : Type*}
    {R : ιR → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : ιF → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (h : IsRIFS R f)
    (i : ιR) : R i 0 = 0 :=
  (h.2.2.2.2.2.1 i).2

/-- Each isometry $R_i$ in an R-IFS is continuous. -/
lemma IsRIFS.continuous_isometry {d : ℕ} {ιR ιF : Type*}
    {R : ιR → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : ιF → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (h : IsRIFS R f)
    (i : ιR) : Continuous (R i) :=
  (h.isometry i).continuous

/-- Each contraction $f_j$ in an R-IFS is a Banach contraction. -/
lemma IsRIFS.isBanachContraction {d : ℕ} {ιR ιF : Type*}
    {R : ιR → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : ιF → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (h : IsRIFS R f)
    (j : ιF) : IsBanachContraction (f j) :=
  h.2.2.2.2.2.2 j

/-- The contraction sub-family $f$ of an R-IFS forms a contraction IFS. -/
lemma IsRIFS.isContractionIFS {d : ℕ} {ιR ιF : Type*}
    {R : ιR → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : ιF → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (h : IsRIFS R f) :
    IsContractionIFS f :=
  ⟨h.finite_contraction, h.nonempty_contraction, h.isBanachContraction⟩

/-- Each contraction $f_j$ in an R-IFS is continuous. -/
lemma IsRIFS.continuous_contraction {d : ℕ} {ιR ιF : Type*}
    {R : ιR → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : ιF → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (h : IsRIFS R f)
    (j : ιF) : Continuous (f j) :=
  (h.isBanachContraction j).continuous

/-- Every branch of the combined R-IFS family `Sum.elim R f` is continuous. -/
lemma IsRIFS.continuous_elim {d : ℕ} {ιR ιF : Type*}
    {R : ιR → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : ιF → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (h : IsRIFS R f) :
    ∀ k : ιR ⊕ ιF, Continuous (Sum.elim R f k)
  | Sum.inl i => h.continuous_isometry i
  | Sum.inr j => h.continuous_contraction j

/-- Evaluation $R_u = R_{u_0} \circ R_{u_1} \circ \dots \circ R_{u_k}$ of a finite word
$u \in \mathrm{List}\,\iota$ on a map family $R : \iota \to X \to X$, with the empty word
evaluating to `id`. -/
def isometryWordEval {ι X : Type*} (R : ι → X → X) (u : List ι) : X → X :=
  u.foldr (fun i g ↦ R i ∘ g) id

/-- Definitional equality for `Papers.arxiv_2305_03426.isometryWordEval`. -/
lemma isometryWordEval_def {ι X : Type*} (R : ι → X → X) (u : List ι) :
    isometryWordEval R u = u.foldr (fun i g ↦ R i ∘ g) id :=
  rfl

/-- Evaluation of the empty word equals the identity map. -/
@[simp, grind =]
lemma isometryWordEval_nil {ι X : Type*} (R : ι → X → X) :
    isometryWordEval R [] = id :=
  rfl

/-- Evaluation of a cons word `i :: u` equals `R i ∘ isometryWordEval R u`. -/
@[simp, grind =]
lemma isometryWordEval_cons {ι X : Type*} (R : ι → X → X) (i : ι) (u : List ι) :
    isometryWordEval R (i :: u) = R i ∘ isometryWordEval R u :=
  rfl

/-- Word evaluation turns list concatenation into function composition. -/
@[simp]
lemma isometryWordEval_append {ι X : Type*} (R : ι → X → X) (u v : List ι) :
    isometryWordEval R (u ++ v) = isometryWordEval R u ∘ isometryWordEval R v := by
  induction u with
  | nil => rfl
  | cons i u ih => simp [isometryWordEval_cons, ih, Function.comp_assoc]

/-- Evaluating a word over a family of isometries yields an isometry. -/
theorem isometry_isometryWordEval {ι X : Type*} [PseudoEMetricSpace X]
    {R : ι → X → X} (hR : ∀ i : ι, Isometry (R i)) (u : List ι) :
    Isometry (isometryWordEval R u) := by
  induction u with
  | nil => exact isometry_id
  | cons i u ih => exact (hR i).comp ih

/-- Evaluating a word over a family of zero-fixing maps fixes `0`. -/
theorem isometryWordEval_zero {ι X : Type*} [Zero X]
    {R : ι → X → X} (hR0 : ∀ i : ι, R i 0 = 0) (u : List ι) :
    isometryWordEval R u 0 = 0 := by
  induction u with
  | nil => rfl
  | cons i u ih => simp [ih, hR0 i]

/-- The set of all finite word evaluations $G = \{R_u : u \in \bigcup_{t=0}^\infty \iota^t\}$
generated by a family $R : \iota \to X \to X$. -/
def isometryWordRange {ι X : Type*} (R : ι → X → X) : Set (X → X) :=
  Set.range (isometryWordEval R)

/-- Definitional equality for `Papers.arxiv_2305_03426.isometryWordRange`. -/
lemma isometryWordRange_def {ι X : Type*} (R : ι → X → X) :
    isometryWordRange R = Set.range (isometryWordEval R) :=
  rfl

/-- Membership characterization for `Papers.arxiv_2305_03426.isometryWordRange`. -/
@[simp, grind =]
lemma mem_isometryWordRange_iff {ι X : Type*} {R : ι → X → X} {g : X → X} :
    g ∈ isometryWordRange R ↔ ∃ u : List ι, isometryWordEval R u = g :=
  Iff.rfl

/-- The identity map belongs to `Papers.arxiv_2305_03426.isometryWordRange R`. -/
lemma id_mem_isometryWordRange {ι X : Type*} (R : ι → X → X) :
    id ∈ isometryWordRange R :=
  ⟨[], isometryWordEval_nil R⟩

/-- `Papers.arxiv_2305_03426.isometryWordRange R` is closed under function composition. -/
lemma comp_mem_isometryWordRange {ι X : Type*} {R : ι → X → X} {g h : X → X}
    (hg : g ∈ isometryWordRange R) (hh : h ∈ isometryWordRange R) :
    g ∘ h ∈ isometryWordRange R := by
  rcases hg with ⟨u, rfl⟩
  rcases hh with ⟨v, rfl⟩
  exact ⟨u ++ v, isometryWordEval_append R u v⟩

end RIFSDefinitions

end Papers.arxiv_2305_03426
