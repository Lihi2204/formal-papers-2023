module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suddhasattwa Das, "The categorical basis of
   dynamical entropy", arXiv:2301.09205, https://arxiv.org/abs/2301.09205, DOI:
   https://doi.org/10.1007/s10485-024-09763-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09205.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Scale Preorders, Open Covers, and Uniform Disk Covers (`arXiv:2301.09205`)

Categorical and order-theoretic properties of the scale preorders
$\mathcal{E} = (0, 1]^{\mathrm{op}}$ (`EpsCat`) and $[0, 1]^{\mathrm{op}}$ (`UnitScaleCat`),
capped positive rescaling functors $\times_a$ and $\div_a$, the refinement category of open covers
`OpenCover` with finite coproducts given by cover joins, and the category of uniform disk covers
`UniformDiskCover` linked by $\iota_{\mathrm{UDC}}$, $\mathrm{Grain}$, and $\mathrm{Free}$.

## Main declarations

- `oneEps_le`, `oneEps_eq_bot`, `not_isTerminal_epsCat`, `not_hasTerminal_epsCat`,
  `exists_isGLB_epsCat`, `hasLimit_epsCat_of_nonempty`: order-completeness of nonempty subsets in
  `EpsCat` and non-existence of a terminal object in $(0, 1]^{\mathrm{op}}$.
- `epsToUnitScaleOrderEmbedding`, `epsToUnitScale`, `timesEps`, `timesUnitScale`, `divEps`,
  `idToTimesCompDivEps`, `divEps_comp_timesEps_eq_id`,
  `divEps_half_comp_timesEps_half_obj_oneEps_ne`, `divEps_comp_timesEps_eq_id_iff`: inclusion
  $(0, 1]^{\mathrm{op}} \hookrightarrow [0, 1]^{\mathrm{op}}$, capped multiplication and division
  functors, post-right adjointness for all $a > 0$, and strict right-invertibility iff $1 \le a$.
- `OpenCover.isOpen`, `OpenCover.isSetCover_univ`, `OpenCover.exists_mem`,
  `OpenCover.sets_nonempty`, `OpenCover.join`, `trivialOpenCover`, `isInitialTrivialOpenCover`,
  `instHasInitialOpenCover`, `instHasBinaryCoproductsOpenCover`, `instHasFiniteCoproductsOpenCover`:
  open cover operations, initial object, and finite coproducts via cover joins.
- `UniformDiskCover.toOpenCover`, `iotaUDC`, `grainFunctor`, `freeUDC`,
  `freeUDC_comp_grainFunctor`, `grainCompFreeNatTrans`,
  `not_full_freeUDC_comp_iotaUDC_unitInterval`: uniform disk cover functors, retraction identity,
  and non-fullness of $\iota_{\mathrm{UDC}} \circ \mathrm{Free}$ on $[0, 1]$.

## Source correspondence

Corresponds to `2023_09_24_ec.tex`:

- Section 2, Assumptions 1–3 and
  Lemma 2.1: `not_hasTerminal_epsCat`, `exists_isGLB_epsCat`,
  `hasLimit_epsCat_of_nonempty`, `epsToUnitScale`, `OpenCover.join`, `trivialOpenCover`,
  `instHasInitialOpenCover`, `instHasBinaryCoproductsOpenCover`, `instHasFiniteCoproductsOpenCover`,
  `iotaUDC`, `grainFunctor`, `freeUDC`, `freeUDC_comp_grainFunctor`, `grainCompFreeNatTrans`,
  `not_full_freeUDC_comp_iotaUDC_unitInterval`.
- Equation (18) and Lemma 6.2:
  `timesEps`, `timesUnitScale`, `divEps`, `idToTimesCompDivEps`, `divEps_comp_timesEps_eq_id`,
  `divEps_half_comp_timesEps_half_obj_oneEps_ne`, `divEps_comp_timesEps_eq_id_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2301_09205

open CategoryTheory Set Dynamics
open scoped Papers.arxiv_2301_09205

section ScaleCategories

/-- `oneEps` is less than or equal to every element of `EpsCat`. -/
theorem oneEps_le (e : EpsCat) : oneEps ≤ e := epsVal_le_one e

/-- `oneEps` coincides with `⊥ : EpsCat`. -/
theorem oneEps_eq_bot : oneEps = (⊥ : EpsCat) := rfl

/-- No object of `EpsCat` is terminal, since halving its value gives a strictly larger scale. -/
theorem not_isTerminal_epsCat (t : EpsCat) (ht : Limits.IsTerminal t) : False := by
  let half : EpsCat := mkEps (epsVal t / 2) (half_pos (epsVal_pos t))
    (by linarith [epsVal_le_one t])
  have hle : half ≤ t := leOfHom (ht.from half)
  rw [eps_le_iff, epsVal_mkEps] at hle
  linarith [epsVal_pos t]

/-- For every `t : EpsCat`, `Limits.IsTerminal t` is empty. -/
scoped instance instIsEmptyIsTerminalEpsCat (t : EpsCat) : IsEmpty (Limits.IsTerminal t) :=
  ⟨not_isTerminal_epsCat t⟩

/-- `EpsCat` has no terminal object and hence is not categorically complete over empty diagrams. -/
theorem not_hasTerminal_epsCat : ¬ Limits.HasTerminal EpsCat := fun h ↦
  not_isTerminal_epsCat (@Limits.terminal EpsCat _ h) (@Limits.terminalIsTerminal EpsCat _ h)

/-- Every nonempty subset of `EpsCat` has an infimum in `EpsCat` equal to the real supremum. -/
theorem exists_isGLB_epsCat {S : Set EpsCat} (hS : S.Nonempty) :
    ∃ e : EpsCat, IsGLB S e ∧ epsVal e = sSup (epsVal '' S) := by
  obtain ⟨x₀, hx₀⟩ := hS
  have himg : (epsVal '' S).Nonempty := ⟨epsVal x₀, x₀, hx₀, rfl⟩
  have hbdd : BddAbove (epsVal '' S) := ⟨1, by rintro _ ⟨y, _, rfl⟩; exact epsVal_le_one y⟩
  have hpos : 0 < sSup (epsVal '' S) :=
    lt_of_lt_of_le (epsVal_pos x₀) (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
  have hle1 : sSup (epsVal '' S) ≤ 1 :=
    csSup_le himg (by rintro _ ⟨y, _, rfl⟩; exact epsVal_le_one y)
  refine ⟨mkEps (sSup (epsVal '' S)) hpos hle1, ⟨fun y hy ↦ ?_, fun b hb ↦ ?_⟩, rfl⟩
  · rw [eps_le_iff, epsVal_mkEps]; exact le_csSup hbdd ⟨y, hy, rfl⟩
  · rw [eps_le_iff, epsVal_mkEps]
    exact csSup_le himg (by rintro _ ⟨y, hy, rfl⟩; exact eps_le_iff.mp (hb hy))

/-- Every functor from a nonempty category into `EpsCat` has a categorical limit. -/
theorem hasLimit_epsCat_of_nonempty {J : Type*} [Category* J] [Nonempty J] (F : J ⥤ EpsCat) :
    Limits.HasLimit F := by
  obtain ⟨pt, hglb, _⟩ := exists_isGLB_epsCat (Set.range_nonempty F.obj)
  exact Limits.HasLimit.mk
    { cone := { pt := pt, π := { app := fun j ↦ homOfLE (hglb.1 ⟨j, rfl⟩) } }
      isLimit := { lift := fun s ↦ homOfLE (hglb.2 (by rintro _ ⟨j, rfl⟩; exact (s.π.app j).le)) } }

/-- Order embedding of $(0, 1]^{\mathrm{op}}$ into $[0, 1]^{\mathrm{op}}$. -/
def epsToUnitScaleOrderEmbedding : EpsCat ↪o UnitScaleCat where
  toFun e := mkUnitScale (epsVal e) (epsVal_pos e).le (epsVal_le_one e)
  inj' _ _ h := EpsCat.ext (congrArg unitScaleVal h)
  map_rel_iff' := Iff.rfl

/-- Full and faithful inclusion functor `EpsCat ⥤ UnitScaleCat`. -/
def epsToUnitScale : EpsCat ⥤ UnitScaleCat := epsToUnitScaleOrderEmbedding.monotone.functor

/-- Definitional unfolding of `epsToUnitScale`. -/
theorem epsToUnitScale_def : epsToUnitScale = epsToUnitScaleOrderEmbedding.monotone.functor := rfl

@[simp, grind =] theorem unitScaleVal_epsToUnitScale_obj (e : EpsCat) :
    unitScaleVal (epsToUnitScale.obj e) = epsVal e := rfl

/-- Fullness of `epsToUnitScale`. -/
instance instFullEpsToUnitScale : epsToUnitScale.Full :=
  inferInstanceAs epsToUnitScaleOrderEmbedding.monotone.functor.Full

/-- Faithfulness of `epsToUnitScale`. -/
instance instFaithfulEpsToUnitScale : epsToUnitScale.Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- Capped multiplication functor $\times_a : \mathrm{EpsCat} \to \mathrm{EpsCat}$ ($x \mapsto
\min(a x, 1)$) for $a > 0$. -/
noncomputable def timesEps (a : ℝ) (ha : 0 < a) : EpsCat ⥤ EpsCat :=
  Monotone.functor (f := fun x ↦
    mkEps (min (a * epsVal x) 1) (lt_min (mul_pos ha (epsVal_pos x)) zero_lt_one)
      (min_le_right _ _)) fun _ _ hxy ↦
    min_le_min_right 1 (mul_le_mul_of_nonneg_left (eps_le_iff.mp hxy) ha.le)

/-- Definitional evaluation of `timesEps` on objects. -/
theorem timesEps_obj_def (a : ℝ) (ha : 0 < a) (x : EpsCat) :
    (timesEps a ha).obj x = mkEps (min (a * epsVal x) 1)
      (lt_min (mul_pos ha (epsVal_pos x)) zero_lt_one) (min_le_right _ _) := rfl

@[simp, grind =] theorem epsVal_timesEps_obj (a : ℝ) (ha : 0 < a) (x : EpsCat) :
    epsVal ((timesEps a ha).obj x) = min (a * epsVal x) 1 := rfl

/-- Below $1 / a$, `timesEps a ha` acts by exact multiplication by $a$. -/
theorem epsVal_timesEps_obj_of_le {a : ℝ} (ha : 0 < a) {x : EpsCat} (hx : epsVal x ≤ 1 / a) :
    epsVal ((timesEps a ha).obj x) = a * epsVal x :=
  min_eq_left ((le_div_iff₀' ha).mp hx)

/-- Above $1 / a$, `timesEps a ha` caps the output at $1$. -/
theorem epsVal_timesEps_obj_of_ge {a : ℝ} (ha : 0 < a) {x : EpsCat} (hx : 1 / a ≤ epsVal x) :
    epsVal ((timesEps a ha).obj x) = 1 :=
  min_eq_right ((div_le_iff₀' ha).mp hx)

/-- Capped multiplication functor on `UnitScaleCat` ($x \mapsto \min(a x, 1)$) for $a \ge 0$. -/
noncomputable def timesUnitScale (a : ℝ) (ha : 0 ≤ a) : UnitScaleCat ⥤ UnitScaleCat :=
  Monotone.functor (f := fun x ↦
    mkUnitScale (min (a * unitScaleVal x) 1)
      (le_min (mul_nonneg ha (unitScaleVal_nonneg x)) zero_le_one) (min_le_right _ _))
    fun _ _ hxy ↦ min_le_min_right 1 (mul_le_mul_of_nonneg_left (unitScale_le_iff.mp hxy) ha)

/-- Definitional evaluation of `timesUnitScale` on objects. -/
theorem timesUnitScale_obj_def (a : ℝ) (ha : 0 ≤ a) (x : UnitScaleCat) :
    (timesUnitScale a ha).obj x = mkUnitScale (min (a * unitScaleVal x) 1)
      (le_min (mul_nonneg ha (unitScaleVal_nonneg x)) zero_le_one) (min_le_right _ _) := rfl

@[simp, grind =] theorem unitScaleVal_timesUnitScale_obj (a : ℝ) (ha : 0 ≤ a) (x : UnitScaleCat) :
    unitScaleVal ((timesUnitScale a ha).obj x) = min (a * unitScaleVal x) 1 := rfl

/-- Compatibility of `timesEps` and `timesUnitScale` along `epsToUnitScale`. -/
theorem timesEps_comp_epsToUnitScale (a : ℝ) (ha : 0 < a) :
    timesEps a ha ⋙ epsToUnitScale = epsToUnitScale ⋙ timesUnitScale a ha.le :=
  CategoryTheory.Functor.ext (fun _ ↦ UnitScaleCat.ext rfl) fun _ _ _ ↦ Subsingleton.elim _ _

/-- Capped division functor $\div_a := \times_{a^{-1}} : \mathrm{EpsCat} \to \mathrm{EpsCat}$. -/
noncomputable def divEps (a : ℝ) (ha : 0 < a) : EpsCat ⥤ EpsCat := timesEps a⁻¹ (inv_pos.mpr ha)

/-- Definitional unfolding of `divEps`. -/
theorem divEps_def (a : ℝ) (ha : 0 < a) : divEps a ha = timesEps a⁻¹ (inv_pos.mpr ha) := rfl

@[simp, grind =] theorem epsVal_divEps_obj (a : ℝ) (ha : 0 < a) (x : EpsCat) :
    epsVal ((divEps a ha).obj x) = min (epsVal x / a) 1 := by
  rw [divEps_def, epsVal_timesEps_obj, inv_mul_eq_div]

/-- For $1 \le a$, `divEps a` divides by $a$ without capping on $(0, 1]$. -/
theorem epsVal_divEps_obj_of_one_le {a : ℝ} (ha : 1 ≤ a) (x : EpsCat) :
    epsVal ((divEps a (lt_of_lt_of_le zero_lt_one ha)).obj x) = epsVal x / a := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  exact (epsVal_divEps_obj a ha0 x).trans <|
    min_eq_left (div_le_one_of_le₀ ((epsVal_le_one x).trans ha) ha0.le)

/-- Natural transformation $\mathrm{Id}_{\mathrm{EpsCat}} \Rightarrow \times_a \circ \div_a$ showing
`divEps a ha` is a post-right adjoint to `timesEps a ha` for every $a > 0$. -/
noncomputable def idToTimesCompDivEps (a : ℝ) (ha : 0 < a) :
    𝟭 EpsCat ⟶ divEps a ha ⋙ timesEps a ha where
  app x := homOfLE <| by
    rw [eps_le_iff]
    simp only [Functor.id_obj, Functor.comp_obj, epsVal_timesEps_obj, epsVal_divEps_obj]
    exact (min_le_left _ _).trans <|
      (mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le).trans_eq (mul_div_cancel₀ _ ha.ne')

/-- For $1 \le a$, `divEps a` is a strict right inverse to `timesEps a`. -/
theorem divEps_comp_timesEps_eq_id {a : ℝ} (ha : 1 ≤ a) :
    divEps a (lt_of_lt_of_le zero_lt_one ha) ⋙
      timesEps a (lt_of_lt_of_le zero_lt_one ha) = 𝟭 EpsCat := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  refine CategoryTheory.Functor.ext (fun x ↦ EpsCat.ext ?_) fun _ _ _ ↦ Subsingleton.elim _ _
  simp only [Functor.comp_obj, Functor.id_obj, epsVal_timesEps_obj,
    epsVal_divEps_obj_of_one_le ha, mul_div_cancel₀ _ ha0.ne', min_eq_left (epsVal_le_one x)]

/-- Counterexample at $a = 1 / 2 \in (0, 1)$:
`(divEps (1/2) ⋙ timesEps (1/2)).obj oneEps ≠ oneEps`. -/
theorem divEps_half_comp_timesEps_half_obj_oneEps_ne :
    (divEps (1 / 2) (by norm_num) ⋙ timesEps (1 / 2) (by norm_num)).obj oneEps ≠ oneEps := by
  intro h
  have hval := congrArg epsVal h
  simp only [Functor.comp_obj, epsVal_timesEps_obj, epsVal_divEps_obj, epsVal_oneEps] at hval
  norm_num at hval

/-- Sharp characterization: for $a > 0$, `divEps a ha` is a right inverse to `timesEps a ha` iff
$1 \le a$. -/
theorem divEps_comp_timesEps_eq_id_iff {a : ℝ} (ha : 0 < a) :
    divEps a ha ⋙ timesEps a ha = 𝟭 EpsCat ↔ 1 ≤ a := by
  refine ⟨fun h ↦ ?_, fun ha1 ↦ divEps_comp_timesEps_eq_id ha1⟩
  have hval := congrArg (fun F ↦ epsVal (F.obj oneEps)) h
  simp only [Functor.comp_obj, Functor.id_obj, epsVal_timesEps_obj, epsVal_divEps_obj,
    epsVal_oneEps] at hval
  by_contra! hlt
  rw [min_eq_right ((one_le_div ha).mpr hlt.le), mul_one, min_eq_left hlt.le] at hval
  exact hlt.ne hval

end ScaleCategories

section OpenAndUniformDiskCovers

section OpenCoverImplicit

variable {Ω : Type*} [TopologicalSpace Ω]

/-- Every member of an `OpenCover` is open. -/
theorem OpenCover.isOpen (c : OpenCover Ω) {U : Set Ω} (hU : U ∈ c.sets) : IsOpen U :=
  c.isOpenCover_univ.isOpen hU

/-- The underlying family of an `OpenCover` covers `Set.univ`. -/
theorem OpenCover.isSetCover_univ (c : OpenCover Ω) : IsSetCover Set.univ c.sets :=
  c.isOpenCover_univ.isSetCover

/-- Every point of $\Omega$ belongs to some member of `c.sets`. -/
theorem OpenCover.exists_mem (c : OpenCover Ω) (x : Ω) : ∃ U ∈ c.sets, x ∈ U :=
  Set.mem_sUnion.mp (isSetCover_iff.mp c.isSetCover_univ (Set.mem_univ x))

/-- Any open cover of a nonempty space has at least one member set. -/
theorem OpenCover.sets_nonempty [Nonempty Ω] (c : OpenCover Ω) : c.sets.Nonempty :=
  let ⟨x⟩ := ‹Nonempty Ω›; let ⟨U, hU, _⟩ := c.exists_mem x; ⟨U, hU⟩

/-- Binary join $a \vee b = \{U \cap V \mid U \in a,\, V \in b\}$ of open covers. -/
def OpenCover.join (a b : OpenCover Ω) : OpenCover Ω where
  sets := coverJoin a.sets b.sets
  isOpenCover_univ := isOpenCover_iff.mpr ⟨fun _ hE ↦ by
    obtain ⟨A, hA, B, hB, rfl⟩ := mem_coverJoin_iff.mp hE
    exact (a.isOpen hA).inter (b.isOpen hB), a.isSetCover_univ.coverJoin b.isSetCover_univ⟩

/-- Definitional unfolding of `OpenCover.join` on set families. -/
theorem OpenCover.join_def (a b : OpenCover Ω) : (a.join b).sets = coverJoin a.sets b.sets := rfl

@[simp, grind =] theorem OpenCover.sets_join (a b : OpenCover Ω) :
    (a.join b).sets = coverJoin a.sets b.sets := rfl

/-- Left factor coarseness `a ≤ a.join b`. -/
theorem OpenCover.le_join_left (a b : OpenCover Ω) : a ≤ a.join b :=
  isCoverRefinement_coverJoin_left a.sets b.sets

/-- Right factor coarseness `b ≤ a.join b`. -/
theorem OpenCover.le_join_right (a b : OpenCover Ω) : b ≤ a.join b :=
  isCoverRefinement_coverJoin_right a.sets b.sets

/-- Least-upper-bound universal property of `OpenCover.join`. -/
theorem OpenCover.join_le {a b c : OpenCover Ω} (hac : a ≤ c) (hbc : b ≤ c) : a.join b ≤ c :=
  isCoverRefinement_iff.mpr fun S hS ↦ by
    obtain ⟨A, hA, hSA⟩ := isCoverRefinement_iff.mp hac S hS
    obtain ⟨B, hB, hSB⟩ := isCoverRefinement_iff.mp hbc S hS
    exact ⟨A ∩ B, mem_coverJoin_iff.mpr ⟨A, hA, B, hB, rfl⟩, Set.subset_inter hSA hSB⟩

end OpenCoverImplicit

/-- The trivial coarsest open cover $\{\Omega\}$ of $\Omega$. -/
def trivialOpenCover (Ω : Type*) [TopologicalSpace Ω] : OpenCover Ω :=
  ⟨{Set.univ}, isOpenCover_singleton_univ Set.univ⟩

/-- Definitional unfolding of `trivialOpenCover`. -/
theorem trivialOpenCover_def (Ω : Type*) [TopologicalSpace Ω] :
    trivialOpenCover Ω = ⟨{Set.univ}, isOpenCover_singleton_univ Set.univ⟩ := rfl

@[simp, grind =] theorem sets_trivialOpenCover (Ω : Type*) [TopologicalSpace Ω] :
    (trivialOpenCover Ω).sets = {Set.univ} := rfl

/-- Default inhabitant `trivialOpenCover Ω` of `OpenCover Ω`. -/
instance instInhabitedOpenCover {Ω : Type*} [TopologicalSpace Ω] : Inhabited (OpenCover Ω) :=
  ⟨trivialOpenCover Ω⟩

/-- `trivialOpenCover Ω` is coarser than every open cover of $\Omega$. -/
theorem trivialOpenCover_le {Ω : Type*} [TopologicalSpace Ω] (c : OpenCover Ω) :
    trivialOpenCover Ω ≤ c :=
  isCoverRefinement_iff.mpr fun S _ ↦ ⟨Set.univ, Set.mem_singleton _, Set.subset_univ S⟩

/-- `trivialOpenCover Ω` is initial in `OpenCover Ω`. -/
def isInitialTrivialOpenCover (Ω : Type*) [TopologicalSpace Ω] :
    Limits.IsInitial (trivialOpenCover Ω) :=
  Limits.IsInitial.ofUniqueHom (fun c ↦ homOfLE (trivialOpenCover_le c))
    fun _ _ ↦ Subsingleton.elim _ _

/-- `OpenCover Ω` has an initial object. -/
instance instHasInitialOpenCover (Ω : Type*) [TopologicalSpace Ω] :
    Limits.HasInitial (OpenCover Ω) := (isInitialTrivialOpenCover Ω).hasInitial

/-- Binary coproducts exist in `OpenCover Ω`, realized by `OpenCover.join`. -/
instance instHasBinaryCoproductsOpenCover (Ω : Type*) [TopologicalSpace Ω] :
    Limits.HasBinaryCoproducts (OpenCover Ω) := by
  have hpair : ∀ {a b : OpenCover Ω}, Limits.HasColimit (Limits.pair a b) := fun {a b} ↦
    Limits.HasColimit.mk
      { cocone := Limits.BinaryCofan.mk (homOfLE (a.le_join_left b)) (homOfLE (a.le_join_right b))
        isColimit := Limits.BinaryCofan.IsColimit.mk _
          (fun f g ↦ homOfLE (OpenCover.join_le (leOfHom f) (leOfHom g)))
          (fun _ _ ↦ Subsingleton.elim _ _) (fun _ _ ↦ Subsingleton.elim _ _)
          (fun _ _ _ _ _ ↦ Subsingleton.elim _ _) }
  exact Limits.hasBinaryCoproducts_of_hasColimit_pair (OpenCover Ω)

/-- Finite coproducts exist in `OpenCover Ω`. -/
instance instHasFiniteCoproductsOpenCover (Ω : Type*) [TopologicalSpace Ω] :
    Limits.HasFiniteCoproducts (OpenCover Ω) := hasFiniteCoproducts_of_has_binary_and_initial

section UniformDiskCoverImplicit

variable {Ω : Type*} [PseudoMetricSpace Ω]

/-- Underlying `OpenCover Ω` of a `UniformDiskCover Ω`. -/
def UniformDiskCover.toOpenCover (C : UniformDiskCover Ω) : OpenCover Ω where
  sets := (fun y ↦ Metric.ball y (epsVal C.grain)) '' C.centers
  isOpenCover_univ := isOpenCover_iff.mpr ⟨by rintro _ ⟨y, _, rfl⟩; exact Metric.isOpen_ball,
    isSetCover_iff.mpr fun x _ ↦
      let ⟨y, hy, hx⟩ := C.covers_univ x
      Set.mem_sUnion.mpr ⟨Metric.ball y (epsVal C.grain), ⟨y, hy, rfl⟩, hx⟩⟩

/-- Definitional unfolding of `UniformDiskCover.toOpenCover` on set families. -/
theorem UniformDiskCover.toOpenCover_def (C : UniformDiskCover Ω) :
    C.toOpenCover.sets = (fun y ↦ Metric.ball y (epsVal C.grain)) '' C.centers := rfl

@[simp, grind =] theorem UniformDiskCover.sets_toOpenCover (C : UniformDiskCover Ω) :
    C.toOpenCover.sets = (fun y ↦ Metric.ball y (epsVal C.grain)) '' C.centers := rfl

/-- Monotonicity of `UniformDiskCover.grain`. -/
theorem UniformDiskCover.grain_mono {C₁ C₂ : UniformDiskCover Ω} (h : C₁ ≤ C₂) :
    C₁.grain ≤ C₂.grain := h.2

/-- Monotonicity of `UniformDiskCover.toOpenCover`. -/
theorem UniformDiskCover.toOpenCover_mono {C₁ C₂ : UniformDiskCover Ω} (h : C₁ ≤ C₂) :
    C₁.toOpenCover ≤ C₂.toOpenCover :=
  isCoverRefinement_iff.mpr <| by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨Metric.ball y (epsVal C₁.grain), ⟨y, h.1 hy, rfl⟩,
      Metric.ball_subset_ball (eps_le_iff.mp h.2)⟩

end UniformDiskCoverImplicit

/-- Faithful inclusion functor $\iota_{\mathrm{UDC}} : \mathrm{UniformDiskCover}\,\Omega \to
\mathrm{OpenCover}\,\Omega$. -/
def iotaUDC (Ω : Type*) [PseudoMetricSpace Ω] : UniformDiskCover Ω ⥤ OpenCover Ω :=
  Monotone.functor fun _ _ h ↦ UniformDiskCover.toOpenCover_mono h

/-- Definitional evaluation of `iotaUDC` on objects. -/
theorem iotaUDC_obj_def {Ω : Type*} [PseudoMetricSpace Ω] (C : UniformDiskCover Ω) :
    (iotaUDC Ω).obj C = C.toOpenCover := rfl

@[simp, grind =] theorem iotaUDC_obj {Ω : Type*} [PseudoMetricSpace Ω] (C : UniformDiskCover Ω) :
    (iotaUDC Ω).obj C = C.toOpenCover := rfl

/-- Faithfulness of `iotaUDC Ω`. -/
instance instFaithfulIotaUDC (Ω : Type*) [PseudoMetricSpace Ω] : (iotaUDC Ω).Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- Radius projection functor $\mathrm{Grain} : \mathrm{UniformDiskCover}\,\Omega \to
\mathrm{EpsCat}$. -/
def grainFunctor (Ω : Type*) [PseudoMetricSpace Ω] : UniformDiskCover Ω ⥤ EpsCat :=
  Monotone.functor fun _ _ h ↦ UniformDiskCover.grain_mono h

/-- Definitional evaluation of `grainFunctor` on objects. -/
theorem grainFunctor_obj_def {Ω : Type*} [PseudoMetricSpace Ω] (C : UniformDiskCover Ω) :
    (grainFunctor Ω).obj C = C.grain := rfl

@[simp, grind =] theorem grainFunctor_obj {Ω : Type*} [PseudoMetricSpace Ω]
    (C : UniformDiskCover Ω) : (grainFunctor Ω).obj C = C.grain := rfl

/-- Free uniform disk cover functor $\mathrm{Free} : \mathrm{EpsCat} \to
\mathrm{UniformDiskCover}\,\Omega$ with `centers := Set.univ`. -/
def freeUDC (Ω : Type*) [PseudoMetricSpace Ω] : EpsCat ⥤ UniformDiskCover Ω :=
  Monotone.functor (f := fun e ↦
    ⟨Set.univ, e, fun x ↦ ⟨x, Set.mem_univ x, Metric.mem_ball_self (epsVal_pos e)⟩⟩)
    fun _ _ h ↦ ⟨Subset.rfl, h⟩

/-- Definitional evaluation of `freeUDC` on objects. -/
theorem freeUDC_obj_def {Ω : Type*} [PseudoMetricSpace Ω] (e : EpsCat) :
    (freeUDC Ω).obj e =
      ⟨Set.univ, e, fun x ↦ ⟨x, Set.mem_univ x, Metric.mem_ball_self (epsVal_pos e)⟩⟩ := rfl

@[simp, grind =] theorem centers_freeUDC_obj {Ω : Type*} [PseudoMetricSpace Ω] (e : EpsCat) :
    ((freeUDC Ω).obj e).centers = Set.univ := rfl

@[simp, grind =] theorem grain_freeUDC_obj {Ω : Type*} [PseudoMetricSpace Ω] (e : EpsCat) :
    ((freeUDC Ω).obj e).grain = e := rfl

@[simp, grind =] theorem sets_toOpenCover_freeUDC_obj {Ω : Type*} [PseudoMetricSpace Ω]
    (e : EpsCat) :
    ((freeUDC Ω).obj e).toOpenCover.sets = (fun y : Ω ↦ Metric.ball y (epsVal e)) '' Set.univ := rfl

/-- Default inhabitant `(freeUDC Ω).obj oneEps` of `UniformDiskCover Ω`. -/
instance instInhabitedUniformDiskCover (Ω : Type*) [PseudoMetricSpace Ω] :
    Inhabited (UniformDiskCover Ω) := ⟨(freeUDC Ω).obj oneEps⟩

/-- Retraction identity `freeUDC Ω ⋙ grainFunctor Ω = 𝟭 EpsCat`. -/
theorem freeUDC_comp_grainFunctor (Ω : Type*) [PseudoMetricSpace Ω] :
    freeUDC Ω ⋙ grainFunctor Ω = 𝟭 EpsCat :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _

/-- Natural transformation $\mathrm{Free} \circ \mathrm{Grain} \Rightarrow \mathrm{Id}$. -/
def grainCompFreeNatTrans (Ω : Type*) [PseudoMetricSpace Ω] :
    grainFunctor Ω ⋙ freeUDC Ω ⟶ 𝟭 (UniformDiskCover Ω) where
  app C := homOfLE (uniformDiskCover_le_iff.mpr ⟨Set.subset_univ C.centers, le_rfl⟩)

/-- The compact connected unit interval `Set.Icc (0 : ℝ) 1` has diameter $1$. -/
theorem diam_univ_unitInterval : Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) = 1 := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun x _ y _ ↦ ?_) ?_
  · change |(x : ℝ) - (y : ℝ)| ≤ 1
    exact abs_le.mpr ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩
  · have hdist : dist (0 : Set.Icc (0 : ℝ) 1) (1 : Set.Icc (0 : ℝ) 1) = 1 := by
      change |(0 : ℝ) - 1| = 1; norm_num
    exact hdist.symm.trans_le <| Metric.dist_le_diam_of_mem
      (BoundedSpace.bounded_univ (α := Set.Icc (0 : ℝ) 1)) (Set.mem_univ _) (Set.mem_univ _)

/-- On `Set.Icc (0 : ℝ) 1`, the free $3/5$-ball cover is coarser than the free $4/5$-ball cover
because $B(1/2, 3/5) = [0, 1]$. -/
theorem freeUDC_comp_iotaUDC_three_fifths_le_four_fifths :
    (freeUDC (Set.Icc (0 : ℝ) 1) ⋙ iotaUDC (Set.Icc (0 : ℝ) 1)).obj
      (mkEps (3 / 5) (by norm_num) (by norm_num)) ≤
    (freeUDC (Set.Icc (0 : ℝ) 1) ⋙ iotaUDC (Set.Icc (0 : ℝ) 1)).obj
      (mkEps (4 / 5) (by norm_num) (by norm_num)) := by
  refine isCoverRefinement_iff.mpr fun S _ ↦ ?_
  let mid : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨Metric.ball mid (3 / 5), ?_, fun x _ ↦ ?_⟩
  · simp only [Functor.comp_obj, iotaUDC_obj, sets_toOpenCover_freeUDC_obj, epsVal_mkEps,
      Set.mem_image]
    exact ⟨mid, Set.mem_univ mid, rfl⟩
  · rw [Metric.mem_ball]; change |(x : ℝ) - 1 / 2| < 3 / 5
    exact abs_lt.mpr ⟨by linarith [x.2.1], by linarith [x.2.2]⟩

/-- In `EpsCat`, $3/5 \not\le 4/5$. -/
theorem not_three_fifths_le_four_fifths_eps :
    ¬ (mkEps (3 / 5) (by norm_num) (by norm_num) ≤ mkEps (4 / 5) (by norm_num) (by norm_num)) := by
  rw [eps_le_iff, epsVal_mkEps, epsVal_mkEps]; norm_num

/-- On `Set.Icc (0 : ℝ) 1`, the composite functor `freeUDC _ ⋙ iotaUDC _` is not full. -/
theorem not_full_freeUDC_comp_iotaUDC_unitInterval :
    ¬ (freeUDC (Set.Icc (0 : ℝ) 1) ⋙ iotaUDC (Set.Icc (0 : ℝ) 1)).Full := fun hFull ↦
  let ⟨g, _⟩ := hFull.map_surjective (homOfLE freeUDC_comp_iotaUDC_three_fifths_le_four_fifths)
  not_three_fifths_le_four_fifths_eps (leOfHom g)

end OpenAndUniformDiskCovers

end Papers.arxiv_2301_09205
