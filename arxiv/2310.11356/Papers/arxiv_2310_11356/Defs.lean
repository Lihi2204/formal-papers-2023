module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "The interplay between
   bounded ranks of tensors arising from partitions", arXiv:2310.11356,
   https://arxiv.org/abs/2310.11356v1, DOI: https://doi.org/10.1112/mtk.12277. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Partition.Finpartition

/-!
# Core Definitions for Partition-Induced Tensor Ranks

This module defines the fundamental objects from Thomas Karam's paper *The interplay between
bounded ranks of tensors arising from partitions* (`arXiv:2310.11356`):

- Order-$d$ tensors on coordinate subsets `s : Finset ι`, coordinate restriction, gluing,
  slicing, and tensor contraction ($T_1 \cdot T_2$).
- $R$-rank of a tensor for a family $R$ of partitions (`Finpartition s`), along with the standard
  families for tensor rank ($R_{\mathrm{tr}}$), slice rank, partition rank ($R_{\mathrm{pr}}$),
  and $j$-flattening rank.
- The refinement preorder on families of partitions (`FamilyRefines`), least common refinement
  (`familyInf`, `familyInfFin`), and the auxiliary families $R_+(J)$, $R_-(J)$,
  $R_{\mathrm{comp}}(J)$, $R_{\mathrm{new}}(J)$, and $R'(J)$.
- A cardinality-respecting total order on finite subsets (`subsetKey`), the maximal part
  `jMax`, and the diagonal/identity tensors $\Delta_J$, $\Delta_P$, $\Delta_d$.
-/

namespace Papers.arxiv_2310_11356

section Tensors

variable {ι : Type*} {X : ι → Type*} {F : Type*}

/-- A tensor indexed by a finite set of coordinates `s : Finset ι`, mapping tuples
`∀ j : s, X j` to scalars in `F`. -/
public abbrev Tensor (X : ι → Type*) (F : Type*) (s : Finset ι) : Type _ :=
  (∀ j : s, X j) → F

public section

/-- Restrict a coordinate tuple on `s` to a subset `t ⊆ s`. -/
def restrict {s t : Finset ι} (h : t ⊆ s) (x : ∀ j : s, X j) : ∀ j : t, X j :=
  fun j => x ⟨j.1, h j.2⟩

@[simp]
theorem restrict_apply {s t : Finset ι} (h : t ⊆ s) (x : ∀ j : s, X j) (j : t) :
    restrict h x j = x ⟨j.1, h j.2⟩ := by rfl

@[simp]
theorem restrict_self {s : Finset ι} (x : ∀ j : s, X j) :
    restrict (Finset.Subset.refl s) x = x := by rfl

@[simp]
theorem restrict_restrict {s t u : Finset ι} (ht : t ⊆ s) (hu : u ⊆ t) (x : ∀ j : s, X j) :
    restrict hu (restrict ht x) = restrict (hu.trans ht) x := by rfl

/-- Glue a tuple `y` on `s \ J` and a tuple `z` on `J` into a tuple on `s` (for `J ⊆ s`). -/
def glue [DecidableEq ι] {s J : Finset ι} (_hJ : J ⊆ s)
    (y : ∀ j : ↥(s \ J), X j) (z : ∀ j : J, X j) : ∀ j : s, X j :=
  fun j =>
    if hj : j.1 ∈ J then z ⟨j.1, hj⟩
    else y ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hj⟩⟩

@[simp]
theorem glue_apply_mem [DecidableEq ι] {s J : Finset ι} (hJ : J ⊆ s)
    (y : ∀ j : ↥(s \ J), X j) (z : ∀ j : J, X j) (j : s) (hj : j.1 ∈ J) :
    glue hJ y z j = z ⟨j.1, hj⟩ := by
  simp [glue, hj]

@[simp]
theorem glue_apply_notMem [DecidableEq ι] {s J : Finset ι} (hJ : J ⊆ s)
    (y : ∀ j : ↥(s \ J), X j) (z : ∀ j : J, X j) (j : s) (hj : j.1 ∉ J) :
    glue hJ y z j = y ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hj⟩⟩ := by
  simp [glue, hj]

@[simp]
theorem restrict_glue_self [DecidableEq ι] {s J : Finset ι} (hJ : J ⊆ s)
    (y : ∀ j : ↥(s \ J), X j) (z : ∀ j : J, X j) :
    restrict hJ (glue hJ y z) = z := by
  funext j
  simp [restrict, glue, j.2]

@[simp]
theorem restrict_glue_sdiff [DecidableEq ι] {s J : Finset ι} (hJ : J ⊆ s)
    (y : ∀ j : ↥(s \ J), X j) (z : ∀ j : J, X j) :
    restrict Finset.sdiff_subset (glue hJ y z) = y := by
  funext j
  have hj : j.1 ∉ J := (Finset.mem_sdiff.mp j.2).2
  simp [restrict, glue, hj]

@[simp]
theorem glue_restrict [DecidableEq ι] {s J : Finset ι} (hJ : J ⊆ s) (x : ∀ j : s, X j) :
    glue hJ (restrict Finset.sdiff_subset x) (restrict hJ x) = x := by
  funext j
  by_cases hj : j.1 ∈ J <;> simp [glue, restrict, hj]

/-- Equivalence splitting coordinate tuples on `s` into tuples on `s \ J` and `J`. -/
def splitEquiv [DecidableEq ι] {s J : Finset ι} (hJ : J ⊆ s) :
    (∀ j : s, X j) ≃ (∀ j : ↥(s \ J), X j) × (∀ j : J, X j) where
  toFun x := (restrict Finset.sdiff_subset x, restrict hJ x)
  invFun p := glue hJ p.1 p.2
  left_inv x := glue_restrict hJ x
  right_inv p := Prod.ext (restrict_glue_sdiff hJ p.1 p.2) (restrict_glue_self hJ p.1 p.2)

/-- Slice `T_y` of a tensor `T` on `s` obtained by fixing coordinates in `s \ J` to `y`. -/
def slice [DecidableEq ι] {s J : Finset ι} (hJ : J ⊆ s) (T : Tensor X F s)
    (y : ∀ j : ↥(s \ J), X j) : Tensor X F J :=
  fun z => T (glue hJ y z)

@[simp]
theorem slice_apply [DecidableEq ι] {s J : Finset ι} (hJ : J ⊆ s) (T : Tensor X F s)
    (y : ∀ j : ↥(s \ J), X j) (z : ∀ j : J, X j) :
    slice hJ T y z = T (glue hJ y z) := by rfl

/-- Tensor product of `A` on `s \ J` and `B` on `J` yielding a tensor on `s`. -/
def mulSplit [DecidableEq ι] [Mul F] {s J : Finset ι} (hJ : J ⊆ s)
    (A : Tensor X F (s \ J)) (B : Tensor X F J) : Tensor X F s :=
  fun x => A (restrict Finset.sdiff_subset x) * B (restrict hJ x)

@[simp]
theorem mulSplit_apply [DecidableEq ι] [Mul F] {s J : Finset ι} (hJ : J ⊆ s)
    (A : Tensor X F (s \ J)) (B : Tensor X F J) (x : ∀ j : s, X j) :
    mulSplit hJ A B x = A (restrict Finset.sdiff_subset x) * B (restrict hJ x) := by rfl

theorem mulSplit_glue [DecidableEq ι] [Mul F] {s J : Finset ι} (hJ : J ⊆ s)
    (A : Tensor X F (s \ J)) (B : Tensor X F J)
    (y : ∀ j : ↥(s \ J), X j) (z : ∀ j : J, X j) :
    mulSplit hJ A B (glue hJ y z) = A y * B z := by
  simp [mulSplit]

/-- Contraction `T₁ . T₂` of a tensor `T₁` on `s₁` and a tensor `T₂` on `s₂` along `s₁ ∩ s₂`,
yielding a tensor on `s₁ ∆ s₂` (Section 2). -/
def contract [DecidableEq ι] [∀ j, Fintype (X j)] [AddCommMonoid F] [Mul F]
    {s₁ s₂ : Finset ι} (T₁ : Tensor X F s₁) (T₂ : Tensor X F s₂) :
    Tensor X F (symmDiff s₁ s₂) :=
  fun w =>
    ∑ x : ∀ j : ↥(s₁ ∩ s₂), X j,
      T₁ (fun j =>
        if hj : j.1 ∈ s₂ then x ⟨j.1, Finset.mem_inter.mpr ⟨j.2, hj⟩⟩
        else w ⟨j.1, Finset.mem_symmDiff.mpr (Or.inl ⟨j.2, hj⟩)⟩) *
      T₂ (fun j =>
        if hj : j.1 ∈ s₁ then x ⟨j.1, Finset.mem_inter.mpr ⟨hj, j.2⟩⟩
        else w ⟨j.1, Finset.mem_symmDiff.mpr (Or.inr ⟨j.2, hj⟩)⟩)

/-- Contraction of `u` on `s \ J` against `T` on `s`, producing a tensor on `J`. -/
def contractLeft [DecidableEq ι] [∀ j, Fintype (X j)] [AddCommMonoid F] [Mul F]
    {s J : Finset ι} (hJ : J ⊆ s) (u : Tensor X F (s \ J)) (T : Tensor X F s) :
    Tensor X F J :=
  fun z => ∑ y : ∀ j : ↥(s \ J), X j, u y * T (glue hJ y z)

@[simp]
theorem contractLeft_apply [DecidableEq ι] [∀ j, Fintype (X j)] [AddCommMonoid F] [Mul F]
    {s J : Finset ι} (hJ : J ⊆ s) (u : Tensor X F (s \ J)) (T : Tensor X F s)
    (z : ∀ j : J, X j) :
    contractLeft hJ u T z = ∑ y : ∀ j : ↥(s \ J), X j, u y * T (glue hJ y z) := by rfl

end

end Tensors

section RankDefinitions

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} {F : Type*}

public section

/-- A tensor `T` on `s` has `{P}`-rank at most `1` if it factors as a product of functions on
the parts of `P`. -/
def HasPartRankOne [CommMonoid F] {s : Finset ι} (P : Finpartition s) (T : Tensor X F s) :
    Prop :=
  ∃ a : ∀ J : P.parts, Tensor X F J.1,
    ∀ x, T x = ∏ J : P.parts, a J (restrict (P.subset J.2) x)

theorem hasPartRankOne_def [CommMonoid F] {s : Finset ι} (P : Finpartition s)
    (T : Tensor X F s) :
    HasPartRankOne P T ↔
      ∃ a : ∀ J : P.parts, Tensor X F J.1,
        ∀ x, T x = ∏ J : P.parts, a J (restrict (P.subset J.2) x) := by
  rfl

/-- A tensor `T` has `R`-rank at most `1` if it has `{P}`-rank at most `1` for some `P ∈ R`
(Definition 1.1). -/
def HasRRankOne [CommMonoid F] {s : Finset ι} (R : Finset (Finpartition s))
    (T : Tensor X F s) : Prop :=
  ∃ P ∈ R, HasPartRankOne P T

theorem hasRRankOne_def [CommMonoid F] {s : Finset ι} (R : Finset (Finpartition s))
    (T : Tensor X F s) :
    HasRRankOne R T ↔ ∃ P ∈ R, HasPartRankOne P T := by
  rfl

/-- A tensor `T` has `R`-rank at most `k` if it is a sum of `k` tensors each of `R`-rank
at most `1` (Definition 1.1). -/
def HasRRankLe [CommSemiring F] {s : Finset ι} (R : Finset (Finpartition s)) (k : ℕ)
    (T : Tensor X F s) : Prop :=
  ∃ f : Fin k → Tensor X F s, (∀ i, HasRRankOne R (f i)) ∧ T = ∑ i, f i

theorem hasRRankLe_def [CommSemiring F] {s : Finset ι} (R : Finset (Finpartition s)) (k : ℕ)
    (T : Tensor X F s) :
    HasRRankLe R k T ↔
      ∃ f : Fin k → Tensor X F s, (∀ i, HasRRankOne R (f i)) ∧ T = ∑ i, f i := by
  rfl

/-- The `R`-rank of a tensor `T` is the smallest `k : ℕ` such that `T` is a sum of `k`
tensors of `R`-rank at most `1` (Definition 1.1). -/
noncomputable def rRank [CommSemiring F] {s : Finset ι} (R : Finset (Finpartition s))
    (T : Tensor X F s) : ℕ :=
  sInf {k : ℕ | HasRRankLe R k T}

theorem rRank_def [CommSemiring F] {s : Finset ι} (R : Finset (Finpartition s))
    (T : Tensor X F s) :
    rRank R T = sInf {k : ℕ | HasRRankLe R k T} := by rfl

/-- The family `R_tr` consisting solely of the discrete partition `⊥` (tensor rank). -/
def R_tr (s : Finset ι) : Finset (Finpartition s) := {⊥}

@[simp]
theorem mem_R_tr {s : Finset ι} {P : Finpartition s} : P ∈ R_tr s ↔ P = ⊥ := by
  exact Finset.mem_singleton

@[simp]
theorem R_tr_nonempty (s : Finset ι) : (R_tr s).Nonempty := by
  exact Finset.singleton_nonempty ⊥

/-- The family `R_pr` of all bipartitions of `s` (partition rank, Section 1.1). -/
def R_pr (s : Finset ι) : Finset (Finpartition s) :=
  Finset.univ.filter fun P : Finpartition s => P.parts.card = 2

@[simp]
theorem mem_R_pr {s : Finset ι} {P : Finpartition s} :
    P ∈ R_pr s ↔ P.parts.card = 2 := by
  simp [R_pr]

/-- The family `R_sr` of all slice bipartitions `{{j}, s \ {j}}` of `s` (slice rank). -/
def R_sr (s : Finset ι) : Finset (Finpartition s) :=
  Finset.univ.filter fun P : Finpartition s =>
    P.parts.card = 2 ∧ ∃ j ∈ s, ({j} : Finset ι) ∈ P.parts

@[simp]
theorem mem_R_sr {s : Finset ι} {P : Finpartition s} :
    P ∈ R_sr s ↔ P.parts.card = 2 ∧ ∃ j ∈ s, ({j} : Finset ι) ∈ P.parts := by
  simp [R_sr]

/-- The family `R_flat s j` for the `j`-flattening rank: bipartitions of `s` with `{j}` as a
part (Section 1.1). -/
def R_flat (s : Finset ι) (j : ι) : Finset (Finpartition s) :=
  Finset.univ.filter fun P : Finpartition s =>
    P.parts.card = 2 ∧ ({j} : Finset ι) ∈ P.parts

@[simp]
theorem mem_R_flat {s : Finset ι} {j : ι} {P : Finpartition s} :
    P ∈ R_flat s j ↔ P.parts.card = 2 ∧ ({j} : Finset ι) ∈ P.parts := by
  simp [R_flat]

/-- Tensor rank of `T`. -/
noncomputable def tensorRank [CommSemiring F] {s : Finset ι} (T : Tensor X F s) : ℕ :=
  rRank (R_tr s) T

theorem tensorRank_def [CommSemiring F] {s : Finset ι} (T : Tensor X F s) :
    tensorRank T = rRank (R_tr s) T := by rfl

/-- Partition rank of `T`. -/
noncomputable def partitionRank [CommSemiring F] {s : Finset ι} (T : Tensor X F s) : ℕ :=
  rRank (R_pr s) T

theorem partitionRank_def [CommSemiring F] {s : Finset ι} (T : Tensor X F s) :
    partitionRank T = rRank (R_pr s) T := by rfl

/-- Slice rank of `T`. -/
noncomputable def sliceRank [CommSemiring F] {s : Finset ι} (T : Tensor X F s) : ℕ :=
  rRank (R_sr s) T

theorem sliceRank_def [CommSemiring F] {s : Finset ι} (T : Tensor X F s) :
    sliceRank T = rRank (R_sr s) T := by rfl

/-- `j`-flattening rank of `T`. -/
noncomputable def flatteningRank [CommSemiring F] {s : Finset ι} (j : ι)
    (T : Tensor X F s) : ℕ :=
  rRank (R_flat s j) T

theorem flatteningRank_def [CommSemiring F] {s : Finset ι} (j : ι)
    (T : Tensor X F s) :
    flatteningRank j T = rRank (R_flat s j) T := by rfl

end

end RankDefinitions

section PartitionFamilyOperations

variable {ι : Type*} [DecidableEq ι]

public section

/-- `R₂` is finer than `R₁` (`R₂ ≺ R₁`) if every partition in `R₂` is finer than some
partition in `R₁` (Section 1.3). -/
def FamilyRefines {s : Finset ι} (R₂ R₁ : Finset (Finpartition s)) : Prop :=
  ∀ P₂ ∈ R₂, ∃ P₁ ∈ R₁, P₂ ≤ P₁

theorem familyRefines_def {s : Finset ι} (R₂ R₁ : Finset (Finpartition s)) :
    FamilyRefines R₂ R₁ ↔ ∀ P₂ ∈ R₂, ∃ P₁ ∈ R₁, P₂ ≤ P₁ := by
  rfl

theorem familyRefines_refl {s : Finset ι} (R : Finset (Finpartition s)) :
    FamilyRefines R R :=
  fun P hP => ⟨P, hP, le_rfl⟩

theorem familyRefines_trans {s : Finset ι} {R₃ R₂ R₁ : Finset (Finpartition s)}
    (h32 : FamilyRefines R₃ R₂) (h21 : FamilyRefines R₂ R₁) : FamilyRefines R₃ R₁ := by
  intro P₃ hP₃
  rcases h32 P₃ hP₃ with ⟨P₂, hP₂, hle32⟩
  rcases h21 P₂ hP₂ with ⟨P₁, hP₁, hle21⟩
  exact ⟨P₁, hP₁, hle32.trans hle21⟩

theorem familyRefines_of_subset {s : Finset ι} {R₂ R₁ : Finset (Finpartition s)}
    (h : R₂ ⊆ R₁) : FamilyRefines R₂ R₁ :=
  fun P hP => ⟨P, h hP, le_rfl⟩

/-- Least common refinement `R₁ ∧ R₂` of two families of partitions (Definition 1.8). -/
def familyInf {s : Finset ι} (R₁ R₂ : Finset (Finpartition s)) :
    Finset (Finpartition s) :=
  (R₁ ×ˢ R₂).image fun pq => pq.1 ⊓ pq.2

@[simp]
theorem mem_familyInf {s : Finset ι} {R₁ R₂ : Finset (Finpartition s)} {P : Finpartition s} :
    P ∈ familyInf R₁ R₂ ↔ ∃ P₁ ∈ R₁, ∃ P₂ ∈ R₂, P₁ ⊓ P₂ = P := by
  simp only [familyInf, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨P₁, P₂, ⟨h₁, h₂⟩, rfl⟩; exact ⟨P₁, h₁, P₂, h₂, rfl⟩
  · rintro ⟨P₁, h₁, P₂, h₂, rfl⟩; exact ⟨P₁, P₂, ⟨h₁, h₂⟩, rfl⟩

theorem familyInf_nonempty {s : Finset ι} {R₁ R₂ : Finset (Finpartition s)}
    (h₁ : R₁.Nonempty) (h₂ : R₂.Nonempty) : (familyInf R₁ R₂).Nonempty := by
  rcases h₁ with ⟨P₁, hP₁⟩
  rcases h₂ with ⟨P₂, hP₂⟩
  exact ⟨P₁ ⊓ P₂, mem_familyInf.mpr ⟨P₁, hP₁, P₂, hP₂, rfl⟩⟩

theorem familyInf_comm {s : Finset ι} (R₁ R₂ : Finset (Finpartition s)) :
    familyInf R₁ R₂ = familyInf R₂ R₁ := by
  ext P
  simp only [mem_familyInf]
  constructor
  · rintro ⟨P₁, hP₁, P₂, hP₂, rfl⟩; exact ⟨P₂, hP₂, P₁, hP₁, inf_comm P₂ P₁⟩
  · rintro ⟨P₂, hP₂, P₁, hP₁, rfl⟩; exact ⟨P₁, hP₁, P₂, hP₂, inf_comm P₁ P₂⟩

theorem familyInf_assoc {s : Finset ι} (R₁ R₂ R₃ : Finset (Finpartition s)) :
    familyInf (familyInf R₁ R₂) R₃ = familyInf R₁ (familyInf R₂ R₃) := by
  ext P
  simp only [mem_familyInf]
  constructor
  · rintro ⟨Q, ⟨P₁, hP₁, P₂, hP₂, rfl⟩, P₃, hP₃, rfl⟩
    exact ⟨P₁, hP₁, P₂ ⊓ P₃, ⟨P₂, hP₂, P₃, hP₃, rfl⟩, (inf_assoc P₁ P₂ P₃).symm⟩
  · rintro ⟨P₁, hP₁, Q, ⟨P₂, hP₂, P₃, hP₃, rfl⟩, rfl⟩
    exact ⟨P₁ ⊓ P₂, ⟨P₁, hP₁, P₂, hP₂, rfl⟩, P₃, hP₃, inf_assoc P₁ P₂ P₃⟩

/-- Least common refinement `R_1 ∧ ... ∧ R_h` of an `h`-tuple of families of partitions
(Definition 1.8). -/
def familyInfFin {s : Finset ι} :
    ∀ {h : ℕ}, (Fin h → Finset (Finpartition s)) → Finset (Finpartition s)
  | 0, _ => {⊤}
  | 1, R => R 0
  | n + 2, R =>
      familyInf (familyInfFin (h := n + 1) (fun i => R i.castSucc)) (R (Fin.last (n + 1)))

@[simp]
theorem familyInfFin_one {s : Finset ι} (R : Fin 1 → Finset (Finpartition s)) :
    familyInfFin R = R 0 := by rfl

theorem familyInfFin_succ {s : Finset ι} {h : ℕ} (hh : 1 ≤ h)
    (R : Fin (h + 1) → Finset (Finpartition s)) :
    familyInfFin R =
      familyInf (familyInfFin (fun i : Fin h => R i.castSucc)) (R (Fin.last h)) := by
  cases h with
  | zero => omega
  | succ m => rfl

private theorem finset_univ_succ_eq_insert_image (m : ℕ) :
    (Finset.univ : Finset (Fin (m + 1))) =
      insert (Fin.last m) (Finset.univ.image (Fin.castSucc : Fin m → Fin (m + 1))) := by
  ext i
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
  refine Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i

theorem mem_familyInfFin {s : Finset ι} {h : ℕ} (hh : 1 ≤ h)
    (R : Fin h → Finset (Finpartition s)) {P : Finpartition s} :
    P ∈ familyInfFin R ↔
      ∃ Q : Fin h → Finpartition s, (∀ i, Q i ∈ R i) ∧
        Finset.univ.inf Q = P := by
  induction h generalizing P with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [familyInfFin_one]
      have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
        ext i; simp [Fin.eq_zero i]
      constructor
      · intro hP
        refine ⟨fun _ => P, fun i => ?_, ?_⟩
        · simpa [Fin.eq_zero i] using hP
        · rw [huniv, Finset.inf_singleton]
      · rintro ⟨Q, hQ, rfl⟩
        rw [huniv, Finset.inf_singleton]
        exact hQ 0
    | succ k =>
      rw [familyInfFin_succ (by omega), mem_familyInf]
      constructor
      · rintro ⟨P₁, hP₁, P₂, hP₂, rfl⟩
        rw [ih (by omega)] at hP₁
        rcases hP₁ with ⟨Q₁, hQ₁, rfl⟩
        refine ⟨Fin.snoc Q₁ P₂, fun i => ?_, ?_⟩
        · refine Fin.lastCases ?_ ?_ i
          · simpa using hP₂
          · intro j; simpa using hQ₁ j
        · rw [finset_univ_succ_eq_insert_image, Finset.inf_insert, inf_comm]
          congr 1
          · rw [Finset.inf_image]
            refine Finset.inf_congr rfl fun j _ => ?_
            simp
          · simp
      · rintro ⟨Q, hQ, rfl⟩
        refine ⟨Finset.univ.inf (fun i : Fin (k + 1) => Q i.castSucc), ?_,
          Q (Fin.last (k + 1)), hQ _, ?_⟩
        · rw [ih (by omega)]
          exact ⟨fun i => Q i.castSucc, fun i => hQ i.castSucc, rfl⟩
        · symm
          rw [finset_univ_succ_eq_insert_image, Finset.inf_insert, Finset.inf_image, inf_comm]
          rfl

/-- Auxiliary family `R_+(J) = {Q ∈ R : J ∈ Q}` (Section 2). -/
def R_plus {s : Finset ι} (R : Finset (Finpartition s)) (J : Finset ι) :
    Finset (Finpartition s) :=
  R.filter fun Q => J ∈ Q.parts

@[simp]
theorem mem_R_plus {s : Finset ι} {R : Finset (Finpartition s)} {J : Finset ι}
    {Q : Finpartition s} :
    Q ∈ R_plus R J ↔ Q ∈ R ∧ J ∈ Q.parts := by
  exact Finset.mem_filter

/-- Auxiliary family `R_-(J) = {Q ∈ R : J ∉ Q}` (Section 2). -/
def R_minus {s : Finset ι} (R : Finset (Finpartition s)) (J : Finset ι) :
    Finset (Finpartition s) :=
  R.filter fun Q => J ∉ Q.parts

@[simp]
theorem mem_R_minus {s : Finset ι} {R : Finset (Finpartition s)} {J : Finset ι}
    {Q : Finpartition s} :
    Q ∈ R_minus R J ↔ Q ∈ R ∧ J ∉ Q.parts := by
  exact Finset.mem_filter

/-- Auxiliary family `R_comp(J) = {Q \ {J} : Q ∈ R_+(J)}` of partitions of `s \ J`
(Section 2). -/
def R_comp {s : Finset ι} (R : Finset (Finpartition s)) (J : Finset ι) :
    Finset (Finpartition (s \ J)) :=
  (R_plus R J).image fun Q => Q.avoid J

@[simp]
theorem mem_R_comp {s : Finset ι} {R : Finset (Finpartition s)} {J : Finset ι}
    {Q' : Finpartition (s \ J)} :
    Q' ∈ R_comp R J ↔ ∃ Q ∈ R, J ∈ Q.parts ∧ Q.avoid J = Q' := by
  simp [R_comp, and_assoc]

/-- Extend a partition `Q'` of `s \ J` by a partition `B` of `J` to obtain a partition of `s`. -/
def extendBipartition {s J : Finset ι} (hJ : J ⊆ s)
    (Q' : Finpartition (s \ J)) (B : Finpartition J) : Finpartition s :=
  (Finpartition.combine (I := ({false, true} : Finset Bool))
    (a := fun b => if b then J else s \ J)
    (P := fun b => by cases b with | false => exact Q' | true => exact B)
    (by
      rw [Finset.supIndep_pair (by decide : false ≠ true)]
      exact Finset.sdiff_disjoint)).copy (by
        rw [Finset.sup_insert, Finset.sup_singleton]
        exact Finset.sdiff_union_of_subset hJ)

@[simp]
theorem parts_extendBipartition {s J : Finset ι} (hJ : J ⊆ s)
    (Q' : Finpartition (s \ J)) (B : Finpartition J) :
    (extendBipartition hJ Q' B).parts = Q'.parts ∪ B.parts := by
  simp [extendBipartition, Finpartition.combine, Finpartition.copy]

theorem mem_parts_extendBipartition {s J : Finset ι} (hJ : J ⊆ s)
    (Q' : Finpartition (s \ J)) (B : Finpartition J) {K : Finset ι} :
    K ∈ (extendBipartition hJ Q' B).parts ↔ K ∈ Q'.parts ∨ K ∈ B.parts := by
  simp [parts_extendBipartition]

/-- Auxiliary family `R_new(J)` consisting of all partitions `Q' ∪ {J₁, J₂}` with
`Q' ∈ R_comp(J)` and `{J₁, J₂}` a bipartition of `J` (Section 2). -/
def R_new {s : Finset ι} (R : Finset (Finpartition s)) (J : Finset ι) (hJ : J ⊆ s) :
    Finset (Finpartition s) :=
  (R_comp R J ×ˢ R_pr J).image fun p => extendBipartition hJ p.1 p.2

@[simp]
theorem mem_R_new {s : Finset ι} {R : Finset (Finpartition s)} {J : Finset ι} (hJ : J ⊆ s)
    {P : Finpartition s} :
    P ∈ R_new R J hJ ↔
      ∃ Q' ∈ R_comp R J, ∃ B ∈ R_pr J, extendBipartition hJ Q' B = P := by
  simp only [R_new, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨Q', B, ⟨hQ', hB⟩, rfl⟩; exact ⟨Q', hQ', B, hB, rfl⟩
  · rintro ⟨Q', hQ', B, hB, rfl⟩; exact ⟨Q', B, ⟨hQ', hB⟩, rfl⟩

/-- Fragmented family `R'(J) = R_-(J) ∪ R_new(J)` (Section 2). -/
def R_prime {s : Finset ι} (R : Finset (Finpartition s)) (J : Finset ι) (hJ : J ⊆ s) :
    Finset (Finpartition s) :=
  R_minus R J ∪ R_new R J hJ

@[simp]
theorem mem_R_prime {s : Finset ι} {R : Finset (Finpartition s)} {J : Finset ι} (hJ : J ⊆ s)
    {P : Finpartition s} :
    P ∈ R_prime R J hJ ↔ P ∈ R_minus R J ∨ P ∈ R_new R J hJ := by
  exact Finset.mem_union

end

end PartitionFamilyOperations

section SubsetOrder

variable {ι : Type*} [LinearOrder ι]

public section

/-- Cardinality-first total order key on `Finset ι`, ordered by `(#J, sorted list of J)`
(Section 2). -/
def subsetKey (J : Finset ι) : ℕ ×ₗ List ι :=
  toLex (J.card, toLex (J.sort (· ≤ ·)))

theorem subsetKey_injective : Function.Injective (subsetKey (ι := ι)) := by
  intro a b h
  have hlist : a.sort (· ≤ ·) = b.sort (· ≤ ·) := by
    have h2 := congrArg (fun p : ℕ ×ₗ List ι => (ofLex p).2) h
    exact congrArg ofLex h2
  ext x
  rw [← Finset.mem_sort (r := (· ≤ ·)), hlist, Finset.mem_sort]

theorem subsetKey_lt_of_card_lt {J₁ J₂ : Finset ι} (h : J₁.card < J₂.card) :
    subsetKey J₁ < subsetKey J₂ :=
  Prod.Lex.left _ _ h

theorem card_le_of_subsetKey_le {J₁ J₂ : Finset ι} (h : subsetKey J₁ ≤ subsetKey J₂) :
    J₁.card ≤ J₂.card := by
  rcases h.lt_or_eq with hlt | heq
  · rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨h1, _⟩
    · exact le_of_lt h1
    · exact le_of_eq h1
  · exact le_of_eq (congrArg Finset.card (subsetKey_injective heq))

/-- All parts occurring in any partition of a family `R`. -/
def allParts {s : Finset ι} (R : Finset (Finpartition s)) : Finset (Finset ι) :=
  R.biUnion fun P => P.parts

@[simp]
theorem mem_allParts {s : Finset ι} {R : Finset (Finpartition s)} {J : Finset ι} :
    J ∈ allParts R ↔ ∃ P ∈ R, J ∈ P.parts := by
  exact Finset.mem_biUnion

theorem allParts_nonempty {s : Finset ι} {R : Finset (Finpartition s)}
    (hR : R.Nonempty) (hs : s.Nonempty) : (allParts R).Nonempty := by
  rcases hR with ⟨P, hP⟩
  rcases P.parts_nonempty hs.ne_empty with ⟨J, hJ⟩
  exact ⟨J, mem_allParts.mpr ⟨P, hP, hJ⟩⟩

/-- Maximal part `J_max(R)` among all parts of all partitions in `R` with respect to
`subsetKey` (Section 2). -/
noncomputable def jMax {s : Finset ι} (R : Finset (Finpartition s))
    (hR : R.Nonempty) (hs : s.Nonempty) : Finset ι :=
  Classical.choose (Finset.exists_max_image (allParts R) subsetKey (allParts_nonempty hR hs))

theorem jMax_mem {s : Finset ι} (R : Finset (Finpartition s))
    (hR : R.Nonempty) (hs : s.Nonempty) :
    jMax R hR hs ∈ allParts R :=
  (Classical.choose_spec
    (Finset.exists_max_image (allParts R) subsetKey (allParts_nonempty hR hs))).1

theorem subsetKey_le_jMax {s : Finset ι} (R : Finset (Finpartition s))
    (hR : R.Nonempty) (hs : s.Nonempty) {J : Finset ι} (hJ : J ∈ allParts R) :
    subsetKey J ≤ subsetKey (jMax R hR hs) :=
  (Classical.choose_spec
    (Finset.exists_max_image (allParts R) subsetKey (allParts_nonempty hR hs))).2 J hJ

/-- The inductive rank of a subset `J` among non-trivial proper subsets `K ⊆ s` with
`2 ≤ #K < #s` and `subsetKey K ≤ subsetKey J`. -/
def jMaxIndex (s J : Finset ι) : ℕ :=
  (s.powerset.filter fun K => 2 ≤ K.card ∧ K.card < s.card ∧ subsetKey K ≤ subsetKey J).card

theorem jMaxIndex_def (s J : Finset ι) :
    jMaxIndex s J =
      (s.powerset.filter fun K =>
        2 ≤ K.card ∧ K.card < s.card ∧ subsetKey K ≤ subsetKey J).card := by rfl

end

end SubsetOrder

section DiagonalTensors

variable {ι : Type*}

public section

/-- The diagonal tensor `Δ_J : α^J → F` equal to `1` when all coordinates in `J` are equal
and `0` otherwise (Section 1.2). -/
def deltaSet (F : Type*) [Zero F] [One F] {α : Type*} [DecidableEq α] (J : Finset ι) :
    Tensor (fun _ => α) F J :=
  fun x => if ∀ i j : J, x i = x j then 1 else 0

@[simp]
theorem deltaSet_apply (F : Type*) [Zero F] [One F] {α : Type*} [DecidableEq α]
    (J : Finset ι) (x : ∀ _ : J, α) :
    deltaSet F J x = if ∀ i j : J, x i = x j then 1 else 0 := by rfl

/-- The product of diagonal tensors `Δ_P(x) = ∏_{J ∈ P} Δ_J(x(J))` (Section 1.2). -/
def deltaPart [DecidableEq ι] (F : Type*) [CommMonoidWithZero F] {α : Type*} [DecidableEq α]
    {s : Finset ι} (P : Finpartition s) : Tensor (fun _ => α) F s :=
  fun x => ∏ J : P.parts, deltaSet F J.1 (restrict (X := fun _ => α) (P.subset J.2) x)

@[simp]
theorem deltaPart_apply [DecidableEq ι] (F : Type*) [CommMonoidWithZero F] {α : Type*}
    [DecidableEq α] {s : Finset ι} (P : Finpartition s) (x : ∀ _ : s, α) :
    deltaPart F P x =
      ∏ J : P.parts, deltaSet F J.1 (restrict (X := fun _ => α) (P.subset J.2) x) := by rfl

/-- The order-`|s|` identity tensor `Δ_s = Δ_⊤` equal to `1` when all coordinates in `s`
are equal and `0` otherwise (Section 1.2). -/
def deltaId (F : Type*) [Zero F] [One F] {α : Type*} [DecidableEq α] (s : Finset ι) :
    Tensor (fun _ => α) F s :=
  deltaSet F s

@[simp]
theorem deltaId_apply (F : Type*) [Zero F] [One F] {α : Type*} [DecidableEq α]
    (s : Finset ι) (x : ∀ _ : s, α) :
    deltaId F s x = if ∀ i j : s, x i = x j then 1 else 0 := by rfl

/-- The exponent `c(d) = 3^(-2^(d+1))` from Theorem 1.4. -/
noncomputable def cExp (d : ℕ) : ℝ :=
  (3 : ℝ) ^ (-(2 ^ (d + 1) : ℤ))

theorem cExp_def (d : ℕ) : cExp d = (3 : ℝ) ^ (-(2 ^ (d + 1) : ℤ)) := by rfl

theorem cExp_pos (d : ℕ) : 0 < cExp d := by
  unfold cExp
  positivity

end

end DiagonalTensors

end Papers.arxiv_2310_11356
