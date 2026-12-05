module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar, "Ordered normed spaces of
   functions of bounded variation", arXiv:2302.11811, https://arxiv.org/abs/2302.11811. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11811.Partitions

/-!
# Functions of Bounded Variation in Absolutely Ordered Spaces

This module formalizes functions of bounded variation taking values in Karn's absolutely ordered
spaces and vector lattices, their algebraic and lattice structure, monotonicity and
`|·|`-preserving criteria, interval restriction and additivity of total variation, and
characterization of functions of zero total variation under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_11811.partitionSumRange`, `Papers.arxiv_2302_11811.IsBV`,
  `Papers.arxiv_2302_11811.totalVar`, `Papers.arxiv_2302_11811.BV`,
  `Papers.arxiv_2302_11811.IsBV.abs_sub_endpoints_le_totalVar`: functions of bounded variation,
  total variation $\mathcal{V}(f, x, y)$, bundled space $\mathcal{BV}[x, y]$, and endpoint bounds.
- `Papers.arxiv_2302_11811.IsBV.abs_apply_le`, `Papers.arxiv_2302_11811.IsBV.smul`,
  `Papers.arxiv_2302_11811.IsBV.add`, `Papers.arxiv_2302_11811.IsBV.sub`,
  `Papers.arxiv_2302_11811.IsBV.abs`: order boundedness, vector space, lattice, and `Abs`
  structures on `BV x y hxy Y`.
- `Papers.arxiv_2302_11811.isBV_of_monotone`,
  `Papers.arxiv_2302_11811.isBV_of_antitone`,
  `Papers.arxiv_2302_11811.IsAbsPreserving`, `Papers.arxiv_2302_11811.IsAbsPreserving.isBV`:
  monotone and modulus-preserving linear maps have bounded variation.
- `Papers.arxiv_2302_11811.restrictLeft`, `Papers.arxiv_2302_11811.restrictRight`,
  `Papers.arxiv_2302_11811.IsBV.totalVar_restrict_add_le`,
  `Papers.arxiv_2302_11811.isBV_iff_restrictLeft_and_restrictRight`,
  `Papers.arxiv_2302_11811.totalVar_eq_add_of_comparable`,
  `Papers.arxiv_2302_11811.IsBV.totalVar_eq_zero_iff`: subinterval restriction, total-variation
  superadditivity and comparable-point additivity, counterexamples on
  $\mathbb{R} \times \mathbb{R}$, and zero-variation characterization.

## Source correspondence

- `main.tex`, Section 3 (lines 173–293):
  - Definition 3.2 and Corollary 3.3 (lines 173–181): `IsBV`, `totalVar`, `BV`, and
    `IsBV.abs_sub_endpoints_le_totalVar`.
  - Theorem 3.4 (lines 185–232): `IsBV.abs_apply_le`, `IsBV.bddAbove_range`,
    `IsBV.bddBelow_range`, `IsBV.smul`, `IsBV.totalVar_smul`, `IsBV.add`, `IsBV.sub`,
    `IsBV.totalVar_add_le`, `IsBV.totalVar_sub_le`, `IsBV.abs`, `IsBV.totalVar_abs_le`, and
    algebraic/lattice instances on `BV`.
  - Proposition 3.5 (lines 236–253) and Corollary 3.6 (lines 257–263):
    `isBV_of_monotone`, `isBV_of_antitone`, `IsAbsPreserving`, and `IsAbsPreserving.isBV`.
  - Theorem 3.7 (lines 267–282): `IsBV.restrictLeft`, `IsBV.restrictRight`,
    `IsBV.totalVar_restrict_add_le`, `isBV_iff_restrictLeft_and_restrictRight`,
    `totalVar_eq_add_of_comparable`, `not_totalVar_additivity_prod_real`, and
    `not_isBV_of_restrict_prod_real`.
  - Lemma 3.8 (lines 286–292): `IsBV.totalVar_eq_zero_iff` and
    `BV.totalVar_eq_zero_iff_eq_constBV`.
-/

@[expose] public section

open PaperLib Set

namespace Papers.arxiv_2302_11811

/-! ### Definition of Bounded Variation, Total Variation, and Endpoint Bounds -/

section BoundedVariationDefs

variable {X : Type*} [PartialOrder X] {x y : X}

/-- Range $\{\Sigma_{\mathcal{P}}^{x,y}[f] \mid \mathcal{P} \text{ is a partition of } [x, y]\}$ of
all partition variation sums of `f`. -/
def partitionSumRange {Y : Type*} [AddCommGroup Y] [Abs Y] (hxy : x ≤ y)
    (f : Set.Icc x y → Y) : Set Y :=
  Set.range fun P : Partition x y ↦ P.sum hxy f

lemma partitionSumRange_def {Y : Type*} [AddCommGroup Y] [Abs Y] (hxy : x ≤ y)
    (f : Set.Icc x y → Y) :
    partitionSumRange hxy f = Set.range fun P : Partition x y ↦ P.sum hxy f := rfl

lemma partitionSumRange_nonempty {Y : Type*} [AddCommGroup Y] [Abs Y] (hxy : x ≤ y)
    (f : Set.Icc x y → Y) : (partitionSumRange hxy f).Nonempty :=
  ⟨_, ⟨Partition.trivial hxy, rfl⟩⟩

private lemma partitionSumRange_eq_singleton_of_forall_sum_eq {Y : Type*} [AddCommGroup Y] [Abs Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) {v : Y} (hv : ∀ P : Partition x y, P.sum hxy f = v) :
    partitionSumRange hxy f = {v} :=
  Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨Partition.trivial hxy, hv _⟩, by rintro _ ⟨P, rfl⟩; exact hv P⟩

/-- A function `f : Set.Icc x y → Y` is of *bounded variation* if `partitionSumRange hxy f` admits
a least upper bound in `Y`. -/
def IsBV {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Abs Y] (hxy : x ≤ y)
    (f : Set.Icc x y → Y) : Prop :=
  ∃ v : Y, IsLUB (partitionSumRange hxy f) v

lemma isBV_def {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Abs Y] (hxy : x ≤ y)
    (f : Set.Icc x y → Y) :
    IsBV hxy f = ∃ v : Y, IsLUB (partitionSumRange hxy f) v := rfl

@[simp, grind =]
lemma isBV_iff {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Abs Y] {hxy : x ≤ y}
    {f : Set.Icc x y → Y} :
    IsBV hxy f ↔ ∃ v : Y, IsLUB (partitionSumRange hxy f) v := Iff.rfl

/-- Total variation $\mathcal{V}(f, x, y)$ of `f : Set.Icc x y → Y`, defined via
`VectorLattice.latticeSup` (`0` when `f` is not of bounded variation). -/
noncomputable def totalVar {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Abs Y] (hxy : x ≤ y)
    (f : Set.Icc x y → Y) : Y :=
  VectorLattice.latticeSup (partitionSumRange hxy f)

lemma totalVar_def {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Abs Y] (hxy : x ≤ y)
    (f : Set.Icc x y → Y) :
    totalVar hxy f = VectorLattice.latticeSup (partitionSumRange hxy f) := rfl

/-- On a Dedekind-complete ordered space `Y`, `IsBV hxy f` holds iff `partitionSumRange hxy f` is
bounded above. -/
theorem isBV_iff_bddAbove {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Abs Y]
    [VectorLattice.IsDedekindComplete Y] (hxy : x ≤ y) (f : Set.Icc x y → Y) :
    IsBV hxy f ↔ BddAbove (partitionSumRange hxy f) :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨v, hv.1⟩,
   VectorLattice.IsDedekindComplete.exists_isLUB (partitionSumRange_nonempty hxy f)⟩

/-- Upper-bound criterion for `IsBV` in a Dedekind-complete ordered space `Y`. -/
theorem isBV_of_forall_sum_le {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Abs Y]
    [VectorLattice.IsDedekindComplete Y] {hxy : x ≤ y} {f : Set.Icc x y → Y} {b : Y}
    (hb : ∀ P : Partition x y, P.sum hxy f ≤ b) : IsBV hxy f :=
  (isBV_iff_bddAbove hxy f).mpr ⟨b, by rintro _ ⟨P, rfl⟩; exact hb P⟩

section PartialOrderAPI

variable {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Abs Y]

theorem IsBV.isLUB_totalVar {hxy : x ≤ y} {f : Set.Icc x y → Y} (hf : IsBV hxy f) :
    IsLUB (partitionSumRange hxy f) (totalVar hxy f) :=
  VectorLattice.isLUB_latticeSup hf

theorem totalVar_eq_of_isLUB {hxy : x ≤ y} {f : Set.Icc x y → Y} {v : Y}
    (hv : IsLUB (partitionSumRange hxy f) v) : totalVar hxy f = v :=
  VectorLattice.latticeSup_eq_of_isLUB hv

theorem IsBV.totalVar_eq_of_isLUB {hxy : x ≤ y} {f : Set.Icc x y → Y} (_hf : IsBV hxy f) {v : Y}
    (hv : IsLUB (partitionSumRange hxy f) v) : totalVar hxy f = v :=
  VectorLattice.latticeSup_eq_of_isLUB hv

theorem IsBV.sum_le_totalVar {hxy : x ≤ y} {f : Set.Icc x y → Y} (hf : IsBV hxy f)
    (P : Partition x y) : P.sum hxy f ≤ totalVar hxy f :=
  hf.isLUB_totalVar.1 ⟨P, rfl⟩

theorem IsBV.totalVar_le {hxy : x ≤ y} {f : Set.Icc x y → Y} (hf : IsBV hxy f) {b : Y}
    (hb : ∀ P : Partition x y, P.sum hxy f ≤ b) : totalVar hxy f ≤ b :=
  hf.isLUB_totalVar.2 (by rintro _ ⟨P, rfl⟩; exact hb P)

theorem isBV_of_eq (hxy : x ≤ y) (h : x = y) (f : Set.Icc x y → Y) : IsBV hxy f :=
  ⟨0, (partitionSumRange_eq_singleton_of_forall_sum_eq hxy f
    fun P ↦ P.sum_eq_zero_of_eq hxy h f) ▸ isLUB_singleton⟩

theorem totalVar_eq_zero_of_eq (hxy : x ≤ y) (h : x = y) (f : Set.Icc x y → Y) :
    totalVar hxy f = 0 :=
  totalVar_eq_of_isLUB ((partitionSumRange_eq_singleton_of_forall_sum_eq hxy f
    fun P ↦ P.sum_eq_zero_of_eq hxy h f) ▸ isLUB_singleton)

@[simp]
theorem totalVar_self (x : X) (f : Set.Icc x x → Y) : totalVar (le_refl x) f = 0 :=
  totalVar_eq_zero_of_eq (le_refl x) rfl f

end PartialOrderAPI

section AOSBasic

variable {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]

theorem IsBV.totalVar_nonneg {hxy : x ≤ y} {f : Set.Icc x y → Y} (hf : IsBV hxy f) :
    0 ≤ totalVar hxy f :=
  ((Partition.trivial hxy).sum_nonneg hxy f).trans (hf.sum_le_totalVar _)

theorem isBV_const (hxy : x ≤ y) (c : Y) : IsBV hxy (fun _ ↦ c) :=
  ⟨0, (partitionSumRange_eq_singleton_of_forall_sum_eq hxy _ fun P ↦ P.sum_const hxy c) ▸
    isLUB_singleton⟩

@[simp]
theorem totalVar_const (hxy : x ≤ y) (c : Y) : totalVar hxy (fun _ ↦ c) = 0 :=
  totalVar_eq_of_isLUB
    ((partitionSumRange_eq_singleton_of_forall_sum_eq hxy _ fun P ↦ P.sum_const hxy c) ▸
      isLUB_singleton)

/-- Endpoint variation inequality $|f(y) - f(x)| \le \mathcal{V}(f)$ in any absolutely ordered
space `Y`. -/
theorem IsBV.abs_sub_endpoints_le_totalVar {hxy : x ≤ y} {f : Set.Icc x y → Y} (hf : IsBV hxy f) :
    |f (rightPt hxy) - f (leftPt hxy)| ≤ totalVar hxy f := by
  simpa only [Partition.sum_trivial] using hf.sum_le_totalVar (Partition.trivial hxy)

/-- Two-step bound $|f(z) - f(x)| + |f(y) - f(z)| \le \mathcal{V}(f)$ for any `z ∈ Set.Icc x y`. -/
theorem IsBV.abs_sub_left_add_abs_sub_right_le_totalVar {hxy : x ≤ y} {f : Set.Icc x y → Y}
    (hf : IsBV hxy f) (z : Set.Icc x y) :
    |f z - f (leftPt hxy)| + |f (rightPt hxy) - f z| ≤ totalVar hxy f := by
  rcases z.2.1.eq_or_lt with hzx | hxz
  · have hz : z = leftPt hxy := Subtype.ext hzx.symm
    simpa [hz, abs_zero_aos] using hf.abs_sub_endpoints_le_totalVar
  · rcases z.2.2.eq_or_lt with hzy | hzy
    · have hz : z = rightPt hxy := Subtype.ext hzy
      simpa [hz, abs_zero_aos] using hf.abs_sub_endpoints_le_totalVar
    · simpa only [Partition.sum_three] using hf.sum_le_totalVar (Partition.three hxz hzy)

/-- Pointwise variation bound $|f(z) - f(x)| \le \mathcal{V}(f)$ for any `z ∈ Set.Icc x y`. -/
theorem IsBV.abs_sub_leftPt_le_totalVar {hxy : x ≤ y} {f : Set.Icc x y → Y} (hf : IsBV hxy f)
    (z : Set.Icc x y) : |f z - f (leftPt hxy)| ≤ totalVar hxy f :=
  (le_add_of_nonneg_right (AbsolutelyOrderedSpace.abs_nonneg _)).trans
    (hf.abs_sub_left_add_abs_sub_right_le_totalVar z)

/-- Pointwise variation bound $|f(y) - f(z)| \le \mathcal{V}(f)$ for any `z ∈ Set.Icc x y`. -/
theorem IsBV.abs_rightPt_sub_le_totalVar {hxy : x ≤ y} {f : Set.Icc x y → Y} (hf : IsBV hxy f)
    (z : Set.Icc x y) : |f (rightPt hxy) - f z| ≤ totalVar hxy f :=
  (le_add_of_nonneg_left (AbsolutelyOrderedSpace.abs_nonneg _)).trans
    (hf.abs_sub_left_add_abs_sub_right_le_totalVar z)

end AOSBasic

/-- Bundled space $\mathcal{BV}[x, y]$ of functions `f : Set.Icc x y → Y` of bounded variation into
an absolutely ordered space `Y`. -/
@[ext]
structure BV (x y : X) (hxy : x ≤ y) (Y : Type*) [AddCommGroup Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y] where
  /-- Underlying function on `Set.Icc x y`. -/
  toFun : Set.Icc x y → Y
  /-- Proof that `toFun` has bounded variation on `[x, y]`. -/
  isBV' : IsBV hxy toFun

namespace BV

section Basic

variable {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y] {hxy : x ≤ y}

instance instFunLike : FunLike (BV x y hxy Y) (Set.Icc x y) Y where
  coe := BV.toFun
  coe_injective _ _ h := BV.ext h

@[simp] lemma toFun_eq_coe (f : BV x y hxy Y) : f.toFun = f := rfl
@[simp] lemma coe_mk (f : Set.Icc x y → Y) (hf : IsBV hxy f) :
    ((⟨f, hf⟩ : BV x y hxy Y) : Set.Icc x y → Y) = f := rfl

theorem isBV (f : BV x y hxy Y) : IsBV hxy f := f.isBV'

/-- Total variation $\mathcal{V}(f)$ of a bundled `BV` function `f`. -/
noncomputable def totalVar (f : BV x y hxy Y) : Y := Papers.arxiv_2302_11811.totalVar hxy f

lemma totalVar_def (f : BV x y hxy Y) :
    f.totalVar = Papers.arxiv_2302_11811.totalVar hxy f := rfl

theorem totalVar_nonneg (f : BV x y hxy Y) : 0 ≤ f.totalVar := f.isBV.totalVar_nonneg

theorem abs_sub_endpoints_le_totalVar (f : BV x y hxy Y) :
    |f (rightPt hxy) - f (leftPt hxy)| ≤ f.totalVar :=
  f.isBV.abs_sub_endpoints_le_totalVar

theorem abs_sub_leftPt_le_totalVar (f : BV x y hxy Y) (z : Set.Icc x y) :
    |f z - f (leftPt hxy)| ≤ f.totalVar :=
  f.isBV.abs_sub_leftPt_le_totalVar z

end Basic

end BV

/-- Constant function on `[x, y]` bundled in `BV x y hxy Y`. -/
def constBV {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
    [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]
    (hxy : x ≤ y) (c : Y) : BV x y hxy Y :=
  ⟨fun _ ↦ c, isBV_const hxy c⟩

@[simp]
lemma constBV_apply {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
    [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]
    (hxy : x ≤ y) (c : Y) (z : Set.Icc x y) : constBV hxy c z = c := rfl

@[simp]
lemma totalVar_constBV {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
    [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]
    (hxy : x ≤ y) (c : Y) : (constBV hxy c).totalVar = 0 :=
  totalVar_const hxy c

end BoundedVariationDefs

/-! ### Boundedness, Vector-Space Operations, and Lattice Structure on $\mathcal{BV}[x, y]$ -/

section AlgebraAndLattice

variable {X : Type*} [PartialOrder X] {x y : X} {hxy : x ≤ y}

section ScalingAndNegation

variable {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]

theorem partitionSumRange_smul (hxy : x ≤ y) (α : ℝ) (f : Set.Icc x y → Y) :
    partitionSumRange hxy (α • f) = (_root_.abs α • ·) '' partitionSumRange hxy f := by
  ext w; simp only [partitionSumRange, Set.mem_range, Set.mem_image, Partition.sum_smul]
  exact ⟨fun ⟨P, hP⟩ ↦ ⟨P.sum hxy f, ⟨P, rfl⟩, hP⟩, fun ⟨_, ⟨P, rfl⟩, hP⟩ ↦ ⟨P, hP⟩⟩

@[simp]
theorem partitionSumRange_neg (hxy : x ≤ y) (f : Set.Icc x y → Y) :
    partitionSumRange hxy (-f) = partitionSumRange hxy f := by
  ext w; simp [partitionSumRange]

/-- Scalar multiple `α • f` of a `BV` function has bounded variation in any absolutely ordered
space `Y`. -/
theorem IsBV.smul {f : Set.Icc x y → Y} (hf : IsBV hxy f) (α : ℝ) : IsBV hxy (α • f) :=
  ⟨_root_.abs α • totalVar hxy f, partitionSumRange_smul hxy α f ▸
    VectorLattice.isLUB_image_smul_of_nonneg (abs_nonneg α) (partitionSumRange_nonempty hxy f)
      hf.isLUB_totalVar⟩

/-- Absolute homogeneity $\mathcal{V}(\alpha f) = |\alpha| \mathcal{V}(f)$. -/
theorem IsBV.totalVar_smul {f : Set.Icc x y → Y} (hf : IsBV hxy f) (α : ℝ) :
    totalVar hxy (α • f) = _root_.abs α • totalVar hxy f :=
  (hf.smul α).totalVar_eq_of_isLUB (partitionSumRange_smul hxy α f ▸
    VectorLattice.isLUB_image_smul_of_nonneg (abs_nonneg α)
      (partitionSumRange_nonempty hxy f) hf.isLUB_totalVar)

theorem IsBV.neg {f : Set.Icc x y → Y} (hf : IsBV hxy f) : IsBV hxy (-f) := by
  rwa [IsBV, partitionSumRange_neg]

theorem isBV_neg_iff {f : Set.Icc x y → Y} : IsBV hxy (-f) ↔ IsBV hxy f := by simp [IsBV]

@[simp]
theorem totalVar_neg (hxy : x ≤ y) (f : Set.Icc x y → Y) :
    totalVar hxy (-f) = totalVar hxy f := by
  rw [totalVar_def, partitionSumRange_neg, ← totalVar_def]

end ScalingAndNegation

section LatticeBoundedness

variable {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y]

/-- Pointwise modulus bound $|f(z)| \le \mathcal{V}(f) + |f(x)|$ on a vector lattice `Y`. -/
theorem IsBV.abs_apply_le {f : Set.Icc x y → Y} (hf : IsBV hxy f) (z : Set.Icc x y) :
    |f z| ≤ totalVar hxy f + |f (leftPt hxy)| := by
  have htri : |f z| ≤ |f z - f (leftPt hxy)| + |f (leftPt hxy)| := by
    simpa only [Abs.abs_eq_abs, sub_add_cancel] using abs_add_le (f z - f (leftPt hxy))
      (f (leftPt hxy))
  exact htri.trans (add_le_add_left (hf.abs_sub_leftPt_le_totalVar z) _)

/-- Every function of bounded variation into a vector lattice `Y` has range bounded above. -/
theorem IsBV.bddAbove_range {f : Set.Icc x y → Y} (hf : IsBV hxy f) :
    BddAbove (Set.range f) :=
  ⟨totalVar hxy f + |f (leftPt hxy)|, by
    rintro _ ⟨z, rfl⟩; exact (self_le_abs_aos (f z)).trans (hf.abs_apply_le z)⟩

/-- Every function of bounded variation into a vector lattice `Y` has range bounded below. -/
theorem IsBV.bddBelow_range {f : Set.Icc x y → Y} (hf : IsBV hxy f) :
    BddBelow (Set.range f) :=
  ⟨-(totalVar hxy f + |f (leftPt hxy)|), by
    rintro _ ⟨z, rfl⟩; exact neg_le.mp ((neg_le_abs_aos (f z)).trans (hf.abs_apply_le z))⟩

theorem BV.abs_apply_le (f : BV x y hxy Y) (z : Set.Icc x y) :
    |f z| ≤ f.totalVar + |f (leftPt hxy)| := f.isBV.abs_apply_le z

theorem BV.bddAbove_range (f : BV x y hxy Y) : BddAbove (Set.range f) := f.isBV.bddAbove_range
theorem BV.bddBelow_range (f : BV x y hxy Y) : BddBelow (Set.range f) := f.isBV.bddBelow_range

end LatticeBoundedness

section DedekindCompleteAddAndAbs

variable {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
  [VectorLattice.IsDedekindComplete Y]

/-- Sum `f + g` of two `BV` functions into a Dedekind-complete lattice-ordered group `Y` has
bounded variation. -/
theorem IsBV.add {f g : Set.Icc x y → Y} (hf : IsBV hxy f) (hg : IsBV hxy g) :
    IsBV hxy (f + g) :=
  isBV_of_forall_sum_le fun P ↦
    (P.sum_add_le hxy f g).trans (add_le_add (hf.sum_le_totalVar P) (hg.sum_le_totalVar P))

/-- Subadditivity $\mathcal{V}(f + g) \le \mathcal{V}(f) + \mathcal{V}(g)$. -/
theorem IsBV.totalVar_add_le {f g : Set.Icc x y → Y} (hf : IsBV hxy f) (hg : IsBV hxy g) :
    totalVar hxy (f + g) ≤ totalVar hxy f + totalVar hxy g :=
  (hf.add hg).totalVar_le fun P ↦
    (P.sum_add_le hxy f g).trans (add_le_add (hf.sum_le_totalVar P) (hg.sum_le_totalVar P))

/-- Pointwise modulus `|f|` of a `BV` function into a Dedekind-complete lattice-ordered group `Y`
has bounded variation. -/
theorem IsBV.abs {f : Set.Icc x y → Y} (hf : IsBV hxy f) : IsBV hxy (fun z ↦ |f z|) :=
  isBV_of_forall_sum_le fun P ↦ (P.sum_abs_le hxy f).trans (hf.sum_le_totalVar P)

/-- Modulus contraction $\mathcal{V}(|f|) \le \mathcal{V}(f)$. -/
theorem IsBV.totalVar_abs_le {f : Set.Icc x y → Y} (hf : IsBV hxy f) :
    totalVar hxy (fun z ↦ |f z|) ≤ totalVar hxy f :=
  hf.abs.totalVar_le fun P ↦ (P.sum_abs_le hxy f).trans (hf.sum_le_totalVar P)

end DedekindCompleteAddAndAbs

section DedekindCompleteSubAndLattice

variable {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]

/-- Difference `f - g` of two `BV` functions into a Dedekind-complete vector lattice `Y` has
bounded variation. -/
theorem IsBV.sub {f g : Set.Icc x y → Y} (hf : IsBV hxy f) (hg : IsBV hxy g) :
    IsBV hxy (f - g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Subadditivity $\mathcal{V}(f - g) \le \mathcal{V}(f) + \mathcal{V}(g)$. -/
theorem IsBV.totalVar_sub_le {f g : Set.Icc x y → Y} (hf : IsBV hxy f) (hg : IsBV hxy g) :
    totalVar hxy (f - g) ≤ totalVar hxy f + totalVar hxy g := by
  rw [sub_eq_add_neg, ← totalVar_neg hxy g]; exact hf.totalVar_add_le hg.neg

theorem IsBV.sup {f g : Set.Icc x y → Y} (hf : IsBV hxy f) (hg : IsBV hxy g) :
    IsBV hxy (f ⊔ g) := by
  have hEq : f ⊔ g = (2 : ℝ)⁻¹ • ((f + g) + fun z ↦ |(f - g) z|) := by
    ext z; simpa [Pi.add_apply, Pi.sub_apply, dotSup_def] using (dotSup_eq_sup (f z) (g z)).symm
  rw [hEq]; exact ((hf.add hg).add (hf.sub hg).abs).smul (2 : ℝ)⁻¹

theorem IsBV.inf {f g : Set.Icc x y → Y} (hf : IsBV hxy f) (hg : IsBV hxy g) :
    IsBV hxy (f ⊓ g) := by
  have hEq : f ⊓ g = -((-f) ⊔ (-g)) := by ext z; simp [neg_sup]
  rw [hEq]; exact (hf.neg.sup hg.neg).neg

end DedekindCompleteSubAndLattice

namespace BV

section AOSOrder

variable {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]

instance instPartialOrder : PartialOrder (BV x y hxy Y) :=
  PartialOrder.lift DFunLike.coe DFunLike.coe_injective

@[simp, grind =]
lemma le_iff_apply {f g : BV x y hxy Y} : f ≤ g ↔ ∀ z : Set.Icc x y, f z ≤ g z := Iff.rfl

end AOSOrder

section DedekindCompleteInstances

variable {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]

instance instAddCommGroup : AddCommGroup (BV x y hxy Y) where
  zero := ⟨0, isBV_const hxy 0⟩
  add f g := ⟨f + g, f.isBV.add g.isBV⟩
  neg f := ⟨-f, f.isBV.neg⟩
  sub f g := ⟨f - g, f.isBV.sub g.isBV⟩
  nsmul n f := ⟨n • (f : Set.Icc x y → Y), by simpa [Nat.cast_smul_eq_nsmul] using f.isBV.smul n⟩
  zsmul n f := ⟨n • (f : Set.Icc x y → Y), by simpa [Int.cast_smul_eq_zsmul] using f.isBV.smul n⟩
  add_assoc _ _ _ := by ext z; exact add_assoc _ _ _
  zero_add _ := by ext z; exact zero_add _
  add_zero _ := by ext z; exact add_zero _
  nsmul_zero _ := by ext z; exact zero_nsmul _
  nsmul_succ _ _ := by ext z; exact succ_nsmul _ _
  zsmul_zero' _ := by ext z; exact zero_zsmul _
  zsmul_succ' _ _ := by ext z; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext z; exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext z; exact neg_add_cancel _
  add_comm _ _ := by ext z; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext z; exact sub_eq_add_neg _ _

instance instModuleReal : Module ℝ (BV x y hxy Y) where
  smul α f := ⟨α • f, f.isBV.smul α⟩
  one_smul _ := by ext z; exact one_smul ℝ _
  mul_smul _ _ _ := by ext z; exact mul_smul _ _ _
  smul_zero _ := by ext z; exact smul_zero _
  smul_add _ _ _ := by ext z; exact smul_add _ _ _
  add_smul _ _ _ := by ext z; exact add_smul _ _ _
  zero_smul _ := by ext z; exact zero_smul ℝ _

instance instLattice : Lattice (BV x y hxy Y) where
  sup f g := ⟨f ⊔ g, f.isBV.sup g.isBV⟩
  inf f g := ⟨f ⊓ g, f.isBV.inf g.isBV⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ z := sup_le (h₁ z) (h₂ z)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ z := le_inf (h₁ z) (h₂ z)

@[simp] lemma zero_apply (z : Set.Icc x y) : (0 : BV x y hxy Y) z = 0 := rfl
@[simp] lemma add_apply (f g : BV x y hxy Y) (z : Set.Icc x y) : (f + g) z = f z + g z := rfl
@[simp] lemma neg_apply (f : BV x y hxy Y) (z : Set.Icc x y) : (-f) z = -f z := rfl
@[simp] lemma sub_apply (f g : BV x y hxy Y) (z : Set.Icc x y) : (f - g) z = f z - g z := rfl
@[simp] lemma smul_apply (α : ℝ) (f : BV x y hxy Y) (z : Set.Icc x y) : (α • f) z = α • f z := rfl
@[simp] lemma sup_apply (f g : BV x y hxy Y) (z : Set.Icc x y) : (f ⊔ g) z = f z ⊔ g z := rfl
@[simp] lemma inf_apply (f g : BV x y hxy Y) (z : Set.Icc x y) : (f ⊓ g) z = f z ⊓ g z := rfl
@[simp]
lemma abs_apply (f : BV x y hxy Y) (z : Set.Icc x y) : (_root_.abs f) z = _root_.abs (f z) := rfl
lemma abs_apply_aos (f : BV x y hxy Y) (z : Set.Icc x y) : (|f|) z = |f z| := rfl

@[simp] lemma coe_zero : ((0 : BV x y hxy Y) : Set.Icc x y → Y) = 0 := rfl
@[simp] lemma coe_add (f g : BV x y hxy Y) :
    ((f + g : BV x y hxy Y) : Set.Icc x y → Y) = f + g := rfl
@[simp] lemma coe_neg (f : BV x y hxy Y) : ((-f : BV x y hxy Y) : Set.Icc x y → Y) = -f := rfl
@[simp] lemma coe_sub (f g : BV x y hxy Y) :
    ((f - g : BV x y hxy Y) : Set.Icc x y → Y) = f - g := rfl
@[simp] lemma coe_smul (α : ℝ) (f : BV x y hxy Y) :
    ((α • f : BV x y hxy Y) : Set.Icc x y → Y) = α • f := rfl

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (BV x y hxy Y) where
  add_le_add_left _ _ hfg c z := add_le_add_left (hfg z) (c z)

instance instPosSMulMonoReal : PosSMulMono ℝ (BV x y hxy Y) where
  smul_le_smul_of_nonneg_left _ hr _ _ hfg z := smul_le_smul_of_nonneg_left (hfg z) hr

@[simp] lemma totalVar_zero : (0 : BV x y hxy Y).totalVar = 0 := totalVar_const hxy 0
@[simp] lemma totalVar_neg (f : BV x y hxy Y) : (-f).totalVar = f.totalVar :=
  Papers.arxiv_2302_11811.totalVar_neg hxy f

theorem totalVar_smul (α : ℝ) (f : BV x y hxy Y) :
    (α • f).totalVar = _root_.abs α • f.totalVar := f.isBV.totalVar_smul α

theorem totalVar_add_le (f g : BV x y hxy Y) :
    (f + g).totalVar ≤ f.totalVar + g.totalVar := f.isBV.totalVar_add_le g.isBV

theorem totalVar_sub_le (f g : BV x y hxy Y) :
    (f - g).totalVar ≤ f.totalVar + g.totalVar := f.isBV.totalVar_sub_le g.isBV

theorem totalVar_abs_le (f : BV x y hxy Y) : (|f|).totalVar ≤ f.totalVar :=
  f.isBV.totalVar_abs_le

end DedekindCompleteInstances

end BV

end AlgebraAndLattice

/-! ### Monotone Functions and Modulus-Preserving Linear Maps -/

section MonotoneAndAbsPreserving

section MonotoneBV

variable {X : Type*} [PartialOrder X] {x y : X} {hxy : x ≤ y}
  {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]

/-- For a monotone function `f : Set.Icc x y → Y`, every partition variation sum equals
`f (rightPt hxy) - f (leftPt hxy)`. -/
theorem partition_sum_eq_of_monotone {f : Set.Icc x y → Y} (hf : Monotone f)
    (P : Partition x y) :
    P.sum hxy f = f (rightPt hxy) - f (leftPt hxy) := by
  have hle₁ := P.pairSum_le_pairSum hxy fun a b hab ↦
    (AbsolutelyOrderedSpace.abs_of_nonneg (sub_nonneg.mpr (hf hab.le))).le
  have hle₂ := P.pairSum_le_pairSum hxy fun a b hab ↦
    (AbsolutelyOrderedSpace.abs_of_nonneg (sub_nonneg.mpr (hf hab.le))).ge
  exact (le_antisymm hle₁ hle₂).trans (P.pairSum_sub_telescope hxy f)

/-- Every monotonically increasing function `f : Set.Icc x y → Y` into an absolutely ordered space
`Y` has bounded variation. -/
theorem isBV_of_monotone {f : Set.Icc x y → Y} (hf : Monotone f) : IsBV hxy f :=
  ⟨f (rightPt hxy) - f (leftPt hxy),
    (partitionSumRange_eq_singleton_of_forall_sum_eq hxy f (partition_sum_eq_of_monotone hf)) ▸
      isLUB_singleton⟩

/-- Total variation of a monotonically increasing function equals `f(y) - f(x)`. -/
theorem totalVar_eq_sub_of_monotone {f : Set.Icc x y → Y} (hf : Monotone f) :
    totalVar hxy f = f (rightPt hxy) - f (leftPt hxy) :=
  totalVar_eq_of_isLUB
    ((partitionSumRange_eq_singleton_of_forall_sum_eq hxy f (partition_sum_eq_of_monotone hf)) ▸
      isLUB_singleton)

/-- Total variation of a monotonically increasing function equals `|f(y) - f(x)|`. -/
theorem totalVar_eq_abs_sub_of_monotone {f : Set.Icc x y → Y} (hf : Monotone f) :
    totalVar hxy f = |f (rightPt hxy) - f (leftPt hxy)| := by
  rw [totalVar_eq_sub_of_monotone hf,
    AbsolutelyOrderedSpace.abs_of_nonneg (sub_nonneg.mpr (hf (leftPt_le_apply hxy (rightPt hxy))))]

/-- Every monotonically decreasing (`Antitone`) function `f : Set.Icc x y → Y` into an absolutely
ordered space `Y` has bounded variation. -/
theorem isBV_of_antitone {f : Set.Icc x y → Y} (hf : Antitone f) : IsBV hxy f := by
  have hneg : Monotone (-f) := fun _ _ h ↦ neg_le_neg (hf h)
  exact isBV_neg_iff.mp (isBV_of_monotone hneg)

/-- Total variation of an antitone function equals `f(x) - f(y)`. -/
theorem totalVar_eq_sub_of_antitone {f : Set.Icc x y → Y} (hf : Antitone f) :
    totalVar hxy f = f (leftPt hxy) - f (rightPt hxy) := by
  have hneg : Monotone (-f) := fun _ _ h ↦ neg_le_neg (hf h)
  rw [← totalVar_neg hxy f, totalVar_eq_sub_of_monotone hneg]
  simp [sub_eq_add_neg, add_comm]

/-- Total variation of an antitone function equals `|f(y) - f(x)|`. -/
theorem totalVar_eq_abs_sub_of_antitone {f : Set.Icc x y → Y} (hf : Antitone f) :
    totalVar hxy f = |f (rightPt hxy) - f (leftPt hxy)| := by
  rw [totalVar_eq_sub_of_antitone hf, abs_sub_comm_aos,
    AbsolutelyOrderedSpace.abs_of_nonneg (sub_nonneg.mpr (hf (leftPt_le_apply hxy (rightPt hxy))))]

/-- Every monotone (increasing or decreasing) function `f : Set.Icc x y → Y` is of bounded
variation with $\mathcal{V}(f) = |f(y) - f(x)|$. -/
theorem isBV_and_totalVar_of_monotone_or_antitone {f : Set.Icc x y → Y}
    (hf : Monotone f ∨ Antitone f) :
    IsBV hxy f ∧ totalVar hxy f = |f (rightPt hxy) - f (leftPt hxy)| :=
  hf.elim (fun h ↦ ⟨isBV_of_monotone h, totalVar_eq_abs_sub_of_monotone h⟩)
    (fun h ↦ ⟨isBV_of_antitone h, totalVar_eq_abs_sub_of_antitone h⟩)

/-- Bundle a monotone function into `BV x y hxy Y`. -/
def BV.ofMonotone (hxy : x ≤ y) {f : Set.Icc x y → Y} (hf : Monotone f) : BV x y hxy Y :=
  ⟨f, isBV_of_monotone hf⟩

/-- Bundle an antitone function into `BV x y hxy Y`. -/
def BV.ofAntitone (hxy : x ≤ y) {f : Set.Icc x y → Y} (hf : Antitone f) : BV x y hxy Y :=
  ⟨f, isBV_of_antitone hf⟩

end MonotoneBV

section AbsPreserving

/-- A real linear map `L : X →ₗ[ℝ] Y` between spaces with modulus is *`|·|`-preserving* if
`L |u| = |L u|` for every `u : X`. -/
def IsAbsPreserving {X Y : Type*} [AddCommGroup X] [Module ℝ X] [Abs X]
    [AddCommGroup Y] [Module ℝ Y] [Abs Y] (L : X →ₗ[ℝ] Y) : Prop :=
  ∀ u : X, L |u| = |L u|

lemma isAbsPreserving_def {X Y : Type*} [AddCommGroup X] [Module ℝ X] [Abs X]
    [AddCommGroup Y] [Module ℝ Y] [Abs Y] (L : X →ₗ[ℝ] Y) :
    IsAbsPreserving L = ∀ u : X, L |u| = |L u| := rfl

@[simp, grind =]
lemma isAbsPreserving_iff {X Y : Type*} [AddCommGroup X] [Module ℝ X] [Abs X]
    [AddCommGroup Y] [Module ℝ Y] [Abs Y] {L : X →ₗ[ℝ] Y} :
    IsAbsPreserving L ↔ ∀ u : X, L |u| = |L u| := Iff.rfl

variable {X Y : Type*}
  [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X]
  [Module ℝ X] [PosSMulMono ℝ X] [Abs X] [AbsolutelyOrderedSpace X]
  [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]

/-- Every `|·|`-preserving linear map between absolutely ordered spaces is monotone. -/
theorem IsAbsPreserving.monotone {L : X →ₗ[ℝ] Y} (hL : IsAbsPreserving L) : Monotone L := by
  intro u v huv
  refine sub_nonneg.mp ?_
  rw [← map_sub, ← AbsolutelyOrderedSpace.abs_of_nonneg (sub_nonneg.mpr huv), hL]
  exact AbsolutelyOrderedSpace.abs_nonneg _

/-- Restricting a `|·|`-preserving linear map `L : X →ₗ[ℝ] Y` to `[x, y]` yields a function of
bounded variation for `x ≤ y`. -/
theorem IsAbsPreserving.isBV {L : X →ₗ[ℝ] Y} (hL : IsAbsPreserving L) {x y : X} (hxy : x ≤ y) :
    IsBV hxy (fun z : Set.Icc x y ↦ L z.1) :=
  isBV_of_monotone (hxy := hxy) (f := fun z : Set.Icc x y ↦ L z.1) fun _ _ h ↦ hL.monotone h

/-- Total variation of a `|·|`-preserving linear map `L : X →ₗ[ℝ] Y` on `[x, y]` equals
`L y - L x` for `x ≤ y`. -/
theorem IsAbsPreserving.totalVar_eq {L : X →ₗ[ℝ] Y} (hL : IsAbsPreserving L) {x y : X}
    (hxy : x ≤ y) :
    totalVar hxy (fun z : Set.Icc x y ↦ L z.1) = L y - L x :=
  totalVar_eq_sub_of_monotone (hxy := hxy) (f := fun z : Set.Icc x y ↦ L z.1)
    fun _ _ h ↦ hL.monotone h

/-- Specialization of `IsAbsPreserving.isBV` and `IsAbsPreserving.totalVar_eq` for `x < y`. -/
theorem IsAbsPreserving.isBV_and_totalVar_of_lt {L : X →ₗ[ℝ] Y} (hL : IsAbsPreserving L)
    {x y : X} (hxy : x < y) :
    IsBV hxy.le (fun z : Set.Icc x y ↦ L z.1) ∧
      totalVar hxy.le (fun z : Set.Icc x y ↦ L z.1) = L y - L x :=
  ⟨hL.isBV hxy.le, hL.totalVar_eq hxy.le⟩

end AbsPreserving

end MonotoneAndAbsPreserving

/-! ### Subinterval Restriction, Additivity of Total Variation, and Counterexamples -/

section SubintervalsAndAdditivity

section GeneralSubintervals

variable {X : Type*} [PartialOrder X] {x z y : X}

/-- Restrict `f : Set.Icc x y → Y` to the left subinterval `Set.Icc x z` (`x ≤ z ≤ y`). -/
def restrictLeft {Y : Type*} (_hxz : x ≤ z) (hzy : z ≤ y) (f : Set.Icc x y → Y) :
    Set.Icc x z → Y :=
  fun w ↦ f ⟨w.1, w.2.1, w.2.2.trans hzy⟩

/-- Restrict `f : Set.Icc x y → Y` to the right subinterval `Set.Icc z y` (`x ≤ z ≤ y`). -/
def restrictRight {Y : Type*} (hxz : x ≤ z) (_hzy : z ≤ y) (f : Set.Icc x y → Y) :
    Set.Icc z y → Y :=
  fun w ↦ f ⟨w.1, hxz.trans w.2.1, w.2.2⟩

@[simp]
lemma restrictLeft_apply {Y : Type*} (hxz : x ≤ z) (hzy : z ≤ y) (f : Set.Icc x y → Y)
    (w : Set.Icc x z) :
    restrictLeft hxz hzy f w = f ⟨w.1, w.2.1, w.2.2.trans hzy⟩ := rfl

@[simp]
lemma restrictRight_apply {Y : Type*} (hxz : x ≤ z) (hzy : z ≤ y) (f : Set.Icc x y → Y)
    (w : Set.Icc z y) :
    restrictRight hxz hzy f w = f ⟨w.1, hxz.trans w.2.1, w.2.2⟩ := rfl

/-- Additivity of partition variation sums across `P₁.append P₂`. -/
theorem Partition.sum_append {Y : Type*} [AddCommGroup Y] [Abs Y] (hxz : x ≤ z) (hzy : z ≤ y)
    (f : Set.Icc x y → Y) (P₁ : Partition x z) (P₂ : Partition z y) :
    (P₁.append P₂).sum (hxz.trans hzy) f =
      P₁.sum hxz (restrictLeft hxz hzy f) + P₂.sum hzy (restrictRight hxz hzy f) :=
  Partition.pairSum_append hxz hzy _ P₁ P₂

/-- Converse subinterval bound when `z` is comparable with every point of `Set.Icc x y`. -/
theorem isBV_of_restrictLeft_and_restrictRight {Y : Type*} [AddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [VectorLattice.IsDedekindComplete Y]
    {hxz : x ≤ z} {hzy : z ≤ y} {f : Set.Icc x y → Y}
    (hz : ∀ w ∈ Set.Icc x y, w ≤ z ∨ z ≤ w)
    (hL : IsBV hxz (restrictLeft hxz hzy f)) (hR : IsBV hzy (restrictRight hxz hzy f)) :
    IsBV (hxz.trans hzy) f := by
  let zPt : Set.Icc x y := ⟨z, hxz, hzy⟩
  refine isBV_of_forall_sum_le
    (b := totalVar hxz (restrictLeft hxz hzy f) + totalVar hzy (restrictRight hxz hzy f))
    fun P ↦ ?_
  have hzP : ∀ w ∈ P.pts, w ≤ zPt.1 ∨ zPt.1 ≤ w := fun w hw ↦ hz w (P.mem_Icc_of_mem hw)
  calc P.sum (hxz.trans hzy) f
    _ ≤ (P.insertPoint zPt hzP).sum (hxz.trans hzy) f :=
        Partition.sum_mono (hxz.trans hzy) f (P.le_insertPoint zPt hzP)
    _ = ((P.splitLeft zPt hzP).append (P.splitRight zPt hzP)).sum (hxz.trans hzy) f := by
        rw [P.insertPoint_eq_append zPt hzP]
    _ = (P.splitLeft zPt hzP).sum hxz (restrictLeft hxz hzy f) +
          (P.splitRight zPt hzP).sum hzy (restrictRight hxz hzy f) :=
        Partition.sum_append hxz hzy f _ _
    _ ≤ totalVar hxz (restrictLeft hxz hzy f) + totalVar hzy (restrictRight hxz hzy f) :=
        add_le_add (hL.sum_le_totalVar _) (hR.sum_le_totalVar _)

section DedekindCompleteSubintervals

variable {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]

/-- Unconditional forward restriction to `[x, z]`: if `f` has bounded variation on `[x, y]`, then
`restrictLeft hxz hzy f` has bounded variation on `[x, z]`. -/
theorem IsBV.restrictLeft {hxz : x ≤ z} {hzy : z ≤ y} {f : Set.Icc x y → Y}
    (hf : IsBV (hxz.trans hzy) f) :
    IsBV hxz (Papers.arxiv_2302_11811.restrictLeft hxz hzy f) := by
  refine isBV_of_forall_sum_le (b := totalVar (hxz.trans hzy) f) fun P₁ ↦ ?_
  have hnonneg := (Partition.trivial hzy).sum_nonneg hzy (restrictRight hxz hzy f)
  calc P₁.sum hxz (Papers.arxiv_2302_11811.restrictLeft hxz hzy f)
    _ ≤ P₁.sum hxz (Papers.arxiv_2302_11811.restrictLeft hxz hzy f) +
          (Partition.trivial hzy).sum hzy (restrictRight hxz hzy f) :=
        le_add_of_nonneg_right hnonneg
    _ = (P₁.append (Partition.trivial hzy)).sum (hxz.trans hzy) f :=
        (Partition.sum_append hxz hzy f P₁ _).symm
    _ ≤ totalVar (hxz.trans hzy) f := hf.sum_le_totalVar _

/-- Unconditional forward restriction to `[z, y]`: if `f` has bounded variation on `[x, y]`, then
`restrictRight hxz hzy f` has bounded variation on `[z, y]`. -/
theorem IsBV.restrictRight {hxz : x ≤ z} {hzy : z ≤ y} {f : Set.Icc x y → Y}
    (hf : IsBV (hxz.trans hzy) f) :
    IsBV hzy (Papers.arxiv_2302_11811.restrictRight hxz hzy f) := by
  refine isBV_of_forall_sum_le (b := totalVar (hxz.trans hzy) f) fun P₂ ↦ ?_
  have hnonneg := (Partition.trivial hxz).sum_nonneg hxz
    (Papers.arxiv_2302_11811.restrictLeft hxz hzy f)
  calc P₂.sum hzy (Papers.arxiv_2302_11811.restrictRight hxz hzy f)
    _ ≤ (Partition.trivial hxz).sum hxz (Papers.arxiv_2302_11811.restrictLeft hxz hzy f) +
          P₂.sum hzy (Papers.arxiv_2302_11811.restrictRight hxz hzy f) :=
        le_add_of_nonneg_left hnonneg
    _ = ((Partition.trivial hxz).append P₂).sum (hxz.trans hzy) f :=
        (Partition.sum_append hxz hzy f _ P₂).symm
    _ ≤ totalVar (hxz.trans hzy) f := hf.sum_le_totalVar _

/-- Unconditional superadditivity $\mathcal{V}(f, x, z) + \mathcal{V}(f, z, y) \le
\mathcal{V}(f, x, y)$ across arbitrary `x ≤ z ≤ y` in any `PartialOrder X`. -/
theorem IsBV.totalVar_restrict_add_le {hxz : x ≤ z} {hzy : z ≤ y} {f : Set.Icc x y → Y}
    (hf : IsBV (hxz.trans hzy) f) :
    totalVar hxz (Papers.arxiv_2302_11811.restrictLeft hxz hzy f) +
        totalVar hzy (Papers.arxiv_2302_11811.restrictRight hxz hzy f) ≤
      totalVar (hxz.trans hzy) f := by
  refine le_sub_iff_add_le.mp (hf.restrictLeft.totalVar_le fun P₁ ↦ le_sub_iff_add_le.mpr ?_)
  refine le_sub_iff_add_le'.mp (hf.restrictRight.totalVar_le fun P₂ ↦ le_sub_iff_add_le'.mpr ?_)
  rw [← Partition.sum_append hxz hzy f P₁ P₂]
  exact hf.sum_le_totalVar (P₁.append P₂)

/-- Bundled left restriction `BV x y (hxz.trans hzy) Y → BV x z hxz Y`. -/
def BV.restrictLeft (hxz : x ≤ z) (hzy : z ≤ y) (f : BV x y (hxz.trans hzy) Y) : BV x z hxz Y :=
  ⟨Papers.arxiv_2302_11811.restrictLeft hxz hzy f, f.isBV.restrictLeft⟩

/-- Bundled right restriction `BV x y (hxz.trans hzy) Y → BV z y hzy Y`. -/
def BV.restrictRight (hxz : x ≤ z) (hzy : z ≤ y) (f : BV x y (hxz.trans hzy) Y) : BV z y hzy Y :=
  ⟨Papers.arxiv_2302_11811.restrictRight hxz hzy f, f.isBV.restrictRight⟩

/-- Repaired subinterval equivalence: when `z` is comparable with every point of `Set.Icc x y`,
`f` has bounded variation on `[x, y]` iff its restrictions to `[x, z]` and `[z, y]` do. -/
theorem isBV_iff_restrictLeft_and_restrictRight {hxz : x ≤ z} {hzy : z ≤ y} {f : Set.Icc x y → Y}
    (hz : ∀ w ∈ Set.Icc x y, w ≤ z ∨ z ≤ w) :
    IsBV (hxz.trans hzy) f ↔
      IsBV hxz (restrictLeft hxz hzy f) ∧ IsBV hzy (restrictRight hxz hzy f) :=
  ⟨fun hf ↦ ⟨hf.restrictLeft, hf.restrictRight⟩,
   fun ⟨hL, hR⟩ ↦ isBV_of_restrictLeft_and_restrictRight hz hL hR⟩

/-- Repaired additivity $\mathcal{V}(f, x, y) = \mathcal{V}(f, x, z) + \mathcal{V}(f, z, y)$ when
`z` is comparable with every point of `Set.Icc x y`. -/
theorem totalVar_eq_add_of_comparable {hxz : x ≤ z} {hzy : z ≤ y} {f : Set.Icc x y → Y}
    (hz : ∀ w ∈ Set.Icc x y, w ≤ z ∨ z ≤ w) (hf : IsBV (hxz.trans hzy) f) :
    totalVar (hxz.trans hzy) f =
      totalVar hxz (restrictLeft hxz hzy f) + totalVar hzy (restrictRight hxz hzy f) := by
  let zPt : Set.Icc x y := ⟨z, hxz, hzy⟩
  refine le_antisymm (hf.totalVar_le fun P ↦ ?_) hf.totalVar_restrict_add_le
  have hzP : ∀ w ∈ P.pts, w ≤ zPt.1 ∨ zPt.1 ≤ w := fun w hw ↦ hz w (P.mem_Icc_of_mem hw)
  calc P.sum (hxz.trans hzy) f
    _ ≤ (P.insertPoint zPt hzP).sum (hxz.trans hzy) f :=
        Partition.sum_mono (hxz.trans hzy) f (P.le_insertPoint zPt hzP)
    _ = (P.splitLeft zPt hzP).sum hxz (restrictLeft hxz hzy f) +
          (P.splitRight zPt hzP).sum hzy (restrictRight hxz hzy f) := by
        rw [P.insertPoint_eq_append zPt hzP, Partition.sum_append]
    _ ≤ totalVar hxz (restrictLeft hxz hzy f) + totalVar hzy (restrictRight hxz hzy f) :=
        add_le_add (hf.restrictLeft.sum_le_totalVar _) (hf.restrictRight.sum_le_totalVar _)

/-- Subinterval equivalence when `Set.Icc x y` is a chain. -/
theorem isBV_iff_of_isChain {hxz : x ≤ z} {hzy : z ≤ y} {f : Set.Icc x y → Y}
    (hchain : IsChain (· ≤ ·) (Set.Icc x y)) :
    IsBV (hxz.trans hzy) f ↔
      IsBV hxz (restrictLeft hxz hzy f) ∧ IsBV hzy (restrictRight hxz hzy f) :=
  isBV_iff_restrictLeft_and_restrictRight fun _ hw ↦ hchain.total hw ⟨hxz, hzy⟩

/-- Total-variation additivity when `Set.Icc x y` is a chain. -/
theorem totalVar_eq_add_of_isChain {hxz : x ≤ z} {hzy : z ≤ y} {f : Set.Icc x y → Y}
    (hchain : IsChain (· ≤ ·) (Set.Icc x y)) (hf : IsBV (hxz.trans hzy) f) :
    totalVar (hxz.trans hzy) f =
      totalVar hxz (restrictLeft hxz hzy f) + totalVar hzy (restrictRight hxz hzy f) :=
  totalVar_eq_add_of_comparable (fun _ hw ↦ hchain.total hw ⟨hxz, hzy⟩) hf

end DedekindCompleteSubintervals

end GeneralSubintervals

section LinearOrderSubintervals

variable {X : Type*} [LinearOrder X] {x z y : X}
  {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]

/-- Unconditional subinterval equivalence over any linearly ordered domain `X`. -/
theorem isBV_iff_restrict {hxz : x ≤ z} {hzy : z ≤ y} {f : Set.Icc x y → Y} :
    IsBV (hxz.trans hzy) f ↔
      IsBV hxz (restrictLeft hxz hzy f) ∧ IsBV hzy (restrictRight hxz hzy f) :=
  isBV_iff_restrictLeft_and_restrictRight fun w _ ↦ le_total w z

/-- Unconditional total-variation additivity over any linearly ordered domain `X`. -/
theorem totalVar_eq_add {hxz : x ≤ z} {hzy : z ≤ y} {f : Set.Icc x y → Y}
    (hf : IsBV (hxz.trans hzy) f) :
    totalVar (hxz.trans hzy) f =
      totalVar hxz (restrictLeft hxz hzy f) + totalVar hzy (restrictRight hxz hzy f) :=
  totalVar_eq_add_of_comparable (fun w _ ↦ le_total w z) hf

end LinearOrderSubintervals

/-! #### Counterexamples on $\mathbb{X} = \mathbb{R} \times \mathbb{R}$, $\mathbb{Y} = \mathbb{R}$
when `z` is Incomparable with Partition Points -/

section Counterexamples

/-- On $\mathbb{X} = \mathbb{R} \times \mathbb{R}$ (`x = (0, 0) ≤ z = (0, 1) ≤ y = (1, 1)`) and
$\mathbb{Y} = \mathbb{R}$, the indicator of `(1, 0)` has bounded variation with
$\mathcal{V}(f, x, y) = 2$, while its restrictions to `[x, z]` and `[z, y]` vanish identically so
$\mathcal{V}(f, x, z) + \mathcal{V}(f, z, y) = 0 \ne 2$. -/
theorem not_totalVar_additivity_prod_real :
    let x : ℝ × ℝ := (0, 0)
    let z : ℝ × ℝ := (0, 1)
    let y : ℝ × ℝ := (1, 1)
    have hxz : x ≤ z := ⟨le_rfl, zero_le_one⟩
    have hzy : z ≤ y := ⟨zero_le_one, le_rfl⟩
    ∃ f : Set.Icc x y → ℝ,
      IsBV (hxz.trans hzy) f ∧
      totalVar hxz (restrictLeft hxz hzy f) = 0 ∧
      totalVar hzy (restrictRight hxz hzy f) = 0 ∧
      totalVar (hxz.trans hzy) f = 2 ∧
      totalVar (hxz.trans hzy) f ≠
        totalVar hxz (restrictLeft hxz hzy f) + totalVar hzy (restrictRight hxz hzy f) := by
  classical
  let x : ℝ × ℝ := (0, 0)
  let z : ℝ × ℝ := (0, 1)
  let y : ℝ × ℝ := (1, 1)
  have hxz : x ≤ z := ⟨le_rfl, zero_le_one⟩
  have hzy : z ≤ y := ⟨zero_le_one, le_rfl⟩
  let hxy := hxz.trans hzy
  let m₁ : Set.Icc x y → ℝ := fun w ↦ if w.1.1 = 1 then 1 else 0
  let m₂ : Set.Icc x y → ℝ := fun w ↦ if w.1.1 = 1 ∧ 0 < w.1.2 then 1 else 0
  have hm₁ : Monotone m₁ := fun a b hab ↦ by
    dsimp [m₁]; split_ifs with ha hb
    · exact le_rfl
    · exact False.elim (hb (le_antisymm b.2.2.1 (ha ▸ hab.1)))
    · exact zero_le_one
    · exact le_rfl
  have hm₂ : Monotone m₂ := fun a b hab ↦ by
    dsimp [m₂]; split_ifs with ha hb
    · exact le_rfl
    · exact False.elim (hb ⟨le_antisymm b.2.2.1 (ha.1 ▸ hab.1), ha.2.trans_le hab.2⟩)
    · exact zero_le_one
    · exact le_rfl
  let f : Set.Icc x y → ℝ := m₁ - m₂
  have hf : IsBV hxy f := (isBV_of_monotone hm₁).sub (isBV_of_monotone hm₂)
  have hle2 : totalVar hxy f ≤ 2 := by
    have hv₁ : totalVar hxy m₁ = 1 := by simp [totalVar_eq_sub_of_monotone hm₁, m₁, x, y]
    have hv₂ : totalVar hxy m₂ = 1 := by simp [totalVar_eq_sub_of_monotone hm₂, m₂, x, y]
    linarith [(isBV_of_monotone (hxy := hxy) hm₁).totalVar_sub_le
      (isBV_of_monotone (hxy := hxy) hm₂)]
  have hge2 : (2 : ℝ) ≤ totalVar hxy f := by
    let p : ℝ × ℝ := (1, 0)
    have hxp : x < p := lt_of_le_of_ne ⟨zero_le_one, le_rfl⟩ (by simp [x, p])
    have hpy : p < y := lt_of_le_of_ne ⟨le_rfl, zero_le_one⟩ (by simp [p, y])
    have hsum := hf.sum_le_totalVar (Partition.three hxp hpy)
    have heval : (Partition.three hxp hpy).sum hxy f = 2 := by
      rw [Partition.sum_three]
      norm_num [f, m₁, m₂, coe_leftPt, coe_rightPt, x, y, p, Abs.abs_eq_abs]
    linarith
  have hL0 : restrictLeft hxz hzy f = fun _ ↦ 0 := by
    ext w
    have hw0 : w.1.1 = 0 := le_antisymm w.2.2.1 w.2.1.1
    simp [restrictLeft, f, m₁, m₂, hw0]
  have hR0 : restrictRight hxz hzy f = fun _ ↦ 0 := by
    ext w
    have hw1 : w.1.2 = 1 := le_antisymm w.2.2.2 w.2.1.2
    simp [restrictRight, f, m₁, m₂, hw1]
  refine ⟨f, hf, ?_, ?_, le_antisymm hle2 hge2, ?_⟩
  · rw [hL0, totalVar_const]
  · rw [hR0, totalVar_const]
  · rw [hL0, hR0, totalVar_const, totalVar_const, le_antisymm hle2 hge2]; norm_num

/-- On $\mathbb{X} = \mathbb{R} \times \mathbb{R}$ (`x = (0, 0) ≤ z = (0, 1) ≤ y = (1, 1)`) and
$\mathbb{Y} = \mathbb{R}$, the function equal to $u^{-1}$ on `(0, 1] × {0}` and `0` elsewhere has
identically zero (hence `IsBV`) restrictions to `[x, z]` and `[z, y]`, yet fails to be of bounded
variation on `[x, y]`. -/
theorem not_isBV_of_restrict_prod_real :
    let x : ℝ × ℝ := (0, 0)
    let z : ℝ × ℝ := (0, 1)
    let y : ℝ × ℝ := (1, 1)
    have hxz : x ≤ z := ⟨le_rfl, zero_le_one⟩
    have hzy : z ≤ y := ⟨zero_le_one, le_rfl⟩
    ∃ f : Set.Icc x y → ℝ,
      IsBV hxz (restrictLeft hxz hzy f) ∧
      IsBV hzy (restrictRight hxz hzy f) ∧
      ¬ IsBV (hxz.trans hzy) f := by
  classical
  let x : ℝ × ℝ := (0, 0)
  let z : ℝ × ℝ := (0, 1)
  let y : ℝ × ℝ := (1, 1)
  have hxz : x ≤ z := ⟨le_rfl, zero_le_one⟩
  have hzy : z ≤ y := ⟨zero_le_one, le_rfl⟩
  let hxy := hxz.trans hzy
  let f : Set.Icc x y → ℝ := fun w ↦ if 0 < w.1.1 ∧ w.1.2 = 0 then (w.1.1)⁻¹ else 0
  have hL0 : restrictLeft hxz hzy f = fun _ ↦ 0 := by
    ext w
    have hw0 : w.1.1 = 0 := le_antisymm w.2.2.1 w.2.1.1
    simp [restrictLeft, f, hw0]
  have hR0 : restrictRight hxz hzy f = fun _ ↦ 0 := by
    ext w
    have hw1 : w.1.2 = 1 := le_antisymm w.2.2.2 w.2.1.2
    simp [restrictRight, f, hw1]
  refine ⟨f, hL0 ▸ isBV_const hxz 0, hR0 ▸ isBV_const hzy 0, fun hf ↦ ?_⟩
  let B : ℝ := max (totalVar hxy f) 1 + 1
  have hB1 : 1 < B := by linarith [le_max_right (totalVar hxy f) 1]
  have hBpos : 0 < B := zero_lt_one.trans hB1
  let t : ℝ := B⁻¹
  have htpos : 0 < t := inv_pos.mpr hBpos
  have ht1 : t ≤ 1 := (inv_lt_one_of_one_lt₀ hB1).le
  let wt : Set.Icc x y := ⟨(t, 0), ⟨htpos.le, le_rfl⟩, ⟨ht1, zero_le_one⟩⟩
  have hbound := hf.abs_sub_leftPt_le_totalVar wt
  have hwt_val : f wt = B := by simp [f, wt, t, htpos]
  have hx_val : f (leftPt hxy) = 0 := by simp [f, x]
  rw [hwt_val, hx_val, sub_zero, Abs.abs_eq_abs, abs_of_pos hBpos] at hbound
  linarith [le_max_left (totalVar hxy f) 1]

end Counterexamples

end SubintervalsAndAdditivity

/-! ### Characterization of Functions of Zero Total Variation -/

section ZeroTotalVariation

variable {X : Type*} [PartialOrder X] {x y : X} {hxy : x ≤ y}
  {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]

/-- For `f ∈ BV[x, y]`, $\mathcal{V}(f) = 0$ holds if and only if `f` is constant (`f z = f x` for
all `z ∈ Set.Icc x y`). -/
theorem IsBV.totalVar_eq_zero_iff {f : Set.Icc x y → Y} (hf : IsBV hxy f) :
    totalVar hxy f = 0 ↔ ∀ z : Set.Icc x y, f z = f (leftPt hxy) := by
  refine ⟨fun h0 z ↦ sub_eq_zero.mp (abs_eq_zero_iff_aos.mp <| le_antisymm ?_
    (AbsolutelyOrderedSpace.abs_nonneg _)), fun hconst ↦ ?_⟩
  · exact (hf.abs_sub_leftPt_le_totalVar z).trans_eq h0
  · have hEq : f = fun _ ↦ f (leftPt hxy) := funext hconst
    rw [hEq, totalVar_const]

/-- A function `f : Set.Icc x y → Y` has bounded variation with zero total variation if and only if
it is constant. -/
theorem isBV_and_totalVar_eq_zero_iff_exists_const {f : Set.Icc x y → Y} :
    IsBV hxy f ∧ totalVar hxy f = 0 ↔ ∃ c : Y, f = fun _ ↦ c := by
  refine ⟨fun ⟨hf, h0⟩ ↦ ⟨f (leftPt hxy), funext (hf.totalVar_eq_zero_iff.mp h0)⟩, ?_⟩
  rintro ⟨c, rfl⟩
  exact ⟨isBV_const hxy c, totalVar_const hxy c⟩

/-- Bundled zero-variation characterization: `f.totalVar = 0 ↔ ∀ z, f z = f (leftPt hxy)`. -/
theorem BV.totalVar_eq_zero_iff_apply (f : BV x y hxy Y) :
    f.totalVar = 0 ↔ ∀ z : Set.Icc x y, f z = f (leftPt hxy) :=
  f.isBV.totalVar_eq_zero_iff

/-- Bundled zero-variation characterization: `f.totalVar = 0 ↔ f = constBV hxy (f (leftPt hxy))`.
-/
theorem BV.totalVar_eq_zero_iff_eq_constBV (f : BV x y hxy Y) :
    f.totalVar = 0 ↔ f = constBV hxy (f (leftPt hxy)) :=
  f.totalVar_eq_zero_iff_apply.trans
    ⟨fun h ↦ BV.ext (funext h), fun h z ↦ by (conv_lhs => rw [h]); simp⟩

end ZeroTotalVariation

end Papers.arxiv_2302_11811
