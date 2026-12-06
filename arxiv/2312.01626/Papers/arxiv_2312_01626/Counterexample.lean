module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Sun, "Some remarks on selectively
   star-ccc spaces", arXiv:2312.01626 (v1), https://arxiv.org/abs/2312.01626. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01626.Defs
public import Mathlib.Topology.Separation.CompletelyRegular

import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Topology
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.Order.SuccPred

/-!
# The Xuan–Song Counterexample and Section 4 Refutations

Formalization of the Xuan–Song space (Example 19, `main.tex` lines 238–242)
$X = ([0, \omega_1] \times [0, \omega_1)) \cup (I(\omega_1) \times \{\omega_1\})$ from Section 4 of
Yuan Sun, "Some remarks on selectively star-ccc spaces" (`arXiv:2312.01626v1`), its positive and
negative star-covering properties, and compiling Lean 4 disproofs of the paper's false Section 4
Claims 1–3 (`main.tex` lines 246–274) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_01626.omegaOneOrd`: the initial ordinal $\omega_1$.
- `Papers.arxiv_2312_01626.xuanSongCarrier`, `Papers.arxiv_2312_01626.XuanSongExample`:
  the Xuan–Song subspace of $[0, \omega_1] \times [0, \omega_1]$.
- `Papers.arxiv_2312_01626.nonempty_xuanSongExample`,
  `Papers.arxiv_2312_01626.t35Space_xuanSongExample`: nonemptiness and Tychonoff ($T_{3.5}$)
  separation of `XuanSongExample`.
- `Papers.arxiv_2312_01626.xuanSongDenseSet`,
  `Papers.arxiv_2312_01626.dense_xuanSongDenseSet`,
  `Papers.arxiv_2312_01626.countablyCompactSpace_xuanSongDenseSet`: the dense countably compact
  subspace $[0, \omega_1] \times [0, \omega_1)$ homeomorphic to
  $[0, \omega_1] \times \Omega_0$.
- `Papers.arxiv_2312_01626.isWeaklyStronglyStarLindelofSpace_xuanSongExample`,
  `Papers.arxiv_2312_01626.isWeaklyStarLindelofSpace_xuanSongExample`,
  `Papers.arxiv_2312_01626.isDcccSpace_xuanSongExample`: positive weak star-covering and DCCC
  properties of `XuanSongExample` (refuting the unnumbered second Claim 1 / Claim 2).
- `Papers.arxiv_2312_01626.not_isStarLindelofSpace_xuanSongExample`,
  `Papers.arxiv_2312_01626.not_isSelectivelyStarCccSpace_xuanSongExample`: failure of
  star-Lindelöfness and selectively star-ccc on `XuanSongExample`.
- `Papers.arxiv_2312_01626.isStronglyNStarLindelofSpace_two_xuanSongExample`,
  `Papers.arxiv_2312_01626.isNStarLindelofSpace_two_xuanSongExample`: `XuanSongExample` is
  strongly $2$-star-Lindelöf (refuting Claim 3).
- `Papers.arxiv_2312_01626.isSelectivelyNStarCccSpace_two_xuanSongExample`: `XuanSongExample` is
  selectively $2$-star-ccc (refuting Claim 1 via Fodor's pressing-down lemma).

## Source correspondence

- `main.tex` lines 234–274 (`Section 4. counterexample`,
  `arXiv:2312.01626v1`).

In particular, `isSelectivelyNStarCccSpace_two_xuanSongExample` refutes Claim 1
(`main.tex` lines 246–256), `isWeaklyStronglyStarLindelofSpace_xuanSongExample` refutes Claim 2
(mislabeled `Claim 1`, `main.tex` lines 258–262), and
`isStronglyNStarLindelofSpace_two_xuanSongExample` refutes Claim 3 (`main.tex` lines 264–271).
-/

public section

namespace Papers.arxiv_2312_01626

open Set Topology Cardinal

section CarrierAndOrdinalHelpers

/-- The first uncountable ordinal $\omega_1 = \mathrm{ord}(\aleph_1)$. -/
@[expose] noncomputable def omegaOneOrd : Ordinal.{0} :=
  (Cardinal.aleph 1 : Cardinal.{0}).ord

/-- Definitional unfolding of `omegaOneOrd`. -/
theorem omegaOneOrd_def : omegaOneOrd = (Cardinal.aleph 1 : Cardinal.{0}).ord := rfl

/-- The Xuan–Song subset
$([0, \omega_1] \times [0, \omega_1)) \cup (I(\omega_1) \times \{\omega_1\})$
of $[0, \omega_1] \times [0, \omega_1]$. -/
@[expose] def xuanSongCarrier : Set (Set.Iic omegaOneOrd × Set.Iic omegaOneOrd) :=
  {p | p.2.1 < omegaOneOrd ∨ IsOpen ({p.1} : Set (Set.Iic omegaOneOrd))}

/-- Definitional unfolding of `xuanSongCarrier`. -/
theorem xuanSongCarrier_def :
    xuanSongCarrier = {p : Set.Iic omegaOneOrd × Set.Iic omegaOneOrd |
      p.2.1 < omegaOneOrd ∨ IsOpen ({p.1} : Set (Set.Iic omegaOneOrd))} := rfl

/-- Membership characterization for `xuanSongCarrier`. -/
@[simp, grind =]
theorem mem_xuanSongCarrier_iff {p : Set.Iic omegaOneOrd × Set.Iic omegaOneOrd} :
    p ∈ xuanSongCarrier ↔ p.2.1 < omegaOneOrd ∨ IsOpen ({p.1} : Set (Set.Iic omegaOneOrd)) :=
  Iff.rfl

/-- The Xuan–Song space
$X = ([0, \omega_1] \times [0, \omega_1)) \cup (I(\omega_1) \times \{\omega_1\})$
equipped with the subspace topology inherited from $[0, \omega_1] \times [0, \omega_1]$. -/
abbrev XuanSongExample : Type 1 := ↥xuanSongCarrier

private lemma zero_lt_omegaOneOrd : (0 : Ordinal.{0}) < omegaOneOrd := by
  rw [omegaOneOrd, Cardinal.ord_aleph]; exact Ordinal.omega_pos 1

private lemma isSuccLimit_omegaOneOrd : Order.IsSuccLimit omegaOneOrd :=
  Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)

private noncomputable abbrev topIic : Set.Iic omegaOneOrd := ⟨omegaOneOrd, mem_Iic.mpr le_rfl⟩

private abbrev botIic : Set.Iic omegaOneOrd := ⟨0, mem_Iic.mpr zero_le⟩

private lemma le_topIic (x : Set.Iic omegaOneOrd) : x ≤ topIic :=
  Subtype.coe_le_coe.mp (mem_Iic.mp x.2)

private lemma isLUB_Iio_topIic : IsLUB (Set.Iio topIic) topIic := by
  refine ⟨fun _ hx ↦ le_of_lt hx, fun u hu ↦ ?_⟩
  by_contra hlt
  have hlt_top : u < topIic := not_le.mp hlt
  have hlt_ord : u.1 < omegaOneOrd := Subtype.coe_lt_coe.mpr hlt_top
  have hsucc : Order.succ u.1 < omegaOneOrd :=
    isSuccLimit_omegaOneOrd.isSuccPrelimit.succ_lt hlt_ord
  let w : Set.Iic omegaOneOrd := ⟨Order.succ u.1, mem_Iic.mpr hsucc.le⟩
  have huw : u < w := Subtype.coe_lt_coe.mp (Order.lt_succ u.1)
  exact not_lt_of_ge (hu (mem_Iio.mpr (Subtype.coe_lt_coe.mp hsucc))) huw

private lemma dense_Iio_topIic : Dense (Set.Iio topIic) := by
  rw [dense_iff_closure_eq]
  refine Subset.antisymm (subset_univ _) fun x _ ↦ ?_
  rcases eq_or_lt_of_le (le_topIic x) with rfl | hlt
  · exact isLUB_Iio_topIic.mem_closure
      ⟨botIic, mem_Iio.mpr (Subtype.coe_lt_coe.mp zero_lt_omegaOneOrd)⟩
  · exact subset_closure hlt

private lemma lt_omegaOneOrd_of_isOpen_singleton {x : Set.Iic omegaOneOrd}
    (hx : IsOpen ({x} : Set (Set.Iic omegaOneOrd))) : x.1 < omegaOneOrd := by
  have hmem : x < topIic := mem_Iio.mp (dense_Iio_topIic.mem_of_isOpen_singleton hx)
  exact Subtype.coe_lt_coe.mpr hmem

/-- Inclusion of `TopologicalSpace.FirstUncountableOrdinal` into `Set.Iic omegaOneOrd`. -/
@[expose] def inclIic (γ : TopologicalSpace.FirstUncountableOrdinal) : Set.Iic omegaOneOrd :=
  ⟨γ.1, mem_Iic.mpr (le_of_lt γ.2)⟩

/-- Definitional unfolding of `inclIic`. -/
theorem inclIic_def :
    inclIic = fun γ : TopologicalSpace.FirstUncountableOrdinal ↦
      (⟨γ.1, mem_Iic.mpr (le_of_lt γ.2)⟩ : Set.Iic omegaOneOrd) := rfl

/-- Underlying ordinal value of `inclIic γ`. -/
@[simp, grind =]
theorem coe_inclIic (γ : TopologicalSpace.FirstUncountableOrdinal) :
    (inclIic γ).1 = γ.1 := rfl

private instance instNoMaxOrderFirstUncountableOrdinal :
    NoMaxOrder TopologicalSpace.FirstUncountableOrdinal :=
  isSuccLimit_omegaOneOrd.isSuccPrelimit.noMaxOrder_Iio

private lemma coe_succ_firstUncountable (γ : TopologicalSpace.FirstUncountableOrdinal) :
    (Order.succ γ).1 = Order.succ γ.1 := by
  refine le_antisymm ?_ (Order.succ_le_of_lt (Subtype.coe_lt_coe.mpr (Order.lt_succ γ)))
  have hlt : Order.succ γ.1 < omegaOneOrd := isSuccLimit_omegaOneOrd.isSuccPrelimit.succ_lt γ.2
  have hlt_sub : γ < (⟨Order.succ γ.1, hlt⟩ : TopologicalSpace.FirstUncountableOrdinal) :=
    Subtype.coe_lt_coe.mp (Order.lt_succ γ.1)
  exact Subtype.coe_le_coe.mpr (Order.succ_le_of_lt hlt_sub)

private lemma isOpenEmbedding_inclIic : Topology.IsOpenEmbedding inclIic := by
  refine ⟨⟨?_, fun a b h ↦ Subtype.ext (congrArg Subtype.val h : (inclIic a).1 = (inclIic b).1)⟩,
    ?_⟩
  · rw [Topology.isInducing_iff_nhds]; intro γ
    rw [nhds_subtype_eq_comap, nhds_subtype_eq_comap, Filter.comap_comap]; rfl
  · have hrange : Set.range inclIic = Set.Iio topIic := by
      ext x; simp only [mem_range, mem_Iio]
      exact ⟨fun ⟨γ, hγ⟩ ↦ hγ ▸ Subtype.coe_lt_coe.mp γ.2,
        fun hx ↦ ⟨⟨x.1, Subtype.coe_lt_coe.mpr hx⟩, Subtype.ext rfl⟩⟩
    rw [hrange]; exact isOpen_Iio

private lemma isOpen_singleton_inclIic_iff (γ : TopologicalSpace.FirstUncountableOrdinal) :
    IsOpen ({inclIic γ} : Set (Set.Iic omegaOneOrd)) ↔ ¬ Order.IsSuccLimit γ := by
  rw [← image_singleton, ← isOpenEmbedding_inclIic.isOpen_iff_image_isOpen,
    SuccOrder.isOpen_singleton_iff]

private lemma isOpen_singleton_botIic : IsOpen ({botIic} : Set (Set.Iic omegaOneOrd)) := by
  let γ₀ : TopologicalSpace.FirstUncountableOrdinal := ⟨0, zero_lt_omegaOneOrd⟩
  have hbot : botIic = inclIic γ₀ := Subtype.ext rfl
  have hmin : IsMin γ₀ := fun a _ ↦ Subtype.coe_le_coe.mp zero_le
  rw [hbot]; exact (isOpen_singleton_inclIic_iff γ₀).mpr fun hlim ↦ hlim.not_isMin hmin

private lemma isOpen_singleton_succ_inclIic (γ : TopologicalSpace.FirstUncountableOrdinal) :
    IsOpen ({inclIic (Order.succ γ)} : Set (Set.Iic omegaOneOrd)) :=
  (isOpen_singleton_inclIic_iff (Order.succ γ)).mpr (Order.not_isSuccLimit_succ γ)

end CarrierAndOrdinalHelpers

section PositiveProperties

/-- `XuanSongExample` is nonempty (containing $(0, 0)$). -/
theorem nonempty_xuanSongExample : Nonempty XuanSongExample :=
  ⟨⟨(botIic, botIic), Or.inl zero_lt_omegaOneOrd⟩⟩

/-- `XuanSongExample` is a Tychonoff ($T_{3.5}$) space as a subspace of the compact Hausdorff
product $[0, \omega_1] \times [0, \omega_1]$. -/
theorem t35Space_xuanSongExample : T35Space XuanSongExample := by
  have hIic : Set.Iic omegaOneOrd = Set.Icc (0 : Ordinal.{0}) omegaOneOrd := by
    ext x; simp [zero_le]
  have hcpt : IsCompact (Set.Iic omegaOneOrd) := hIic ▸ isCompact_Icc
  have : CompactSpace (Set.Iic omegaOneOrd) := isCompact_iff_compactSpace.mp hcpt
  have : T4Space (Set.Iic omegaOneOrd × Set.Iic omegaOneOrd) := inferInstance
  infer_instance

/-- The dense countably compact subset $D = [0, \omega_1] \times [0, \omega_1)$ of
`XuanSongExample`. -/
def xuanSongDenseSet : Set XuanSongExample :=
  {p : XuanSongExample | p.1.2.1 < omegaOneOrd}

/-- Definitional unfolding of `xuanSongDenseSet`. -/
theorem xuanSongDenseSet_def :
    xuanSongDenseSet = {p : XuanSongExample | p.1.2.1 < omegaOneOrd} := by rfl

/-- Membership characterization for `xuanSongDenseSet`. -/
@[simp, grind =]
theorem mem_xuanSongDenseSet_iff {p : XuanSongExample} :
    p ∈ xuanSongDenseSet ↔ p.1.2.1 < omegaOneOrd := by rfl

/-- The subset $D = [0, \omega_1] \times [0, \omega_1)$ is dense in `XuanSongExample`. -/
theorem dense_xuanSongDenseSet : Dense xuanSongDenseSet := by
  rw [dense_iff_inter_open]
  intro U hUo ⟨p, hpU⟩
  by_cases hp : p.1.2.1 < omegaOneOrd
  · exact ⟨p, hpU, hp⟩
  · obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hUo
    obtain ⟨V₁, V₂, _, hV₂o, hp₁, hp₂, hsub⟩ := isOpen_prod_iff.mp hWo p.1.1 p.1.2 hpU
    obtain ⟨y, hyV₂, hyIio⟩ := dense_Iio_topIic.inter_open_nonempty V₂ hV₂o ⟨p.1.2, hp₂⟩
    have hy_top : y < topIic := hyIio
    have hy_lt : y.1 < omegaOneOrd := Subtype.coe_lt_coe.mpr hy_top
    exact ⟨⟨(p.1.1, y), Or.inl hy_lt⟩, hsub (mk_mem_prod hp₁ hyV₂), hy_lt⟩

private def xuanSongDenseHomeomorph :
    xuanSongDenseSet ≃ₜ Set.Iic omegaOneOrd × TopologicalSpace.FirstUncountableOrdinal where
  toFun p := (p.1.1.1, ⟨p.1.1.2.1, p.2⟩)
  invFun q := ⟨⟨(q.1, inclIic q.2), Or.inl q.2.2⟩, q.2.2⟩
  left_inv p := by ext <;> rfl
  right_inv q := by ext <;> rfl
  continuous_toFun :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk <|
      Continuous.subtype_mk (continuous_subtype_val.comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))) _
  continuous_invFun :=
    Continuous.subtype_mk (Continuous.subtype_mk
      (continuous_fst.prodMk (isOpenEmbedding_inclIic.continuous.comp continuous_snd)) _) _

private lemma seqCompactSpace_Iic_omegaOneOrd : SeqCompactSpace (Set.Iic omegaOneOrd) := by
  have hIic : Set.Iic omegaOneOrd = Set.Icc (0 : Ordinal.{0}) omegaOneOrd := by
    ext x; simp [zero_le]
  rw [← isSeqCompact_univ_iff]
  intro u _
  by_cases hfin : {n : ℕ | u n = topIic}.Finite
  · obtain ⟨N, hN⟩ := hfin.bddAbove
    let v : ℕ → TopologicalSpace.FirstUncountableOrdinal := fun k ↦
      ⟨(u (k + N + 1)).1, lt_of_le_of_ne (mem_Iic.mp (u (k + N + 1)).2) fun heq ↦ by
        have hle := hN (Subtype.ext heq); omega⟩
    obtain ⟨γ, φ, hφ, hlim⟩ :=
      TopologicalSpace.seqCompactSpace_firstUncountableOrdinal.tendsto_subseq v
    refine ⟨inclIic γ, mem_univ _, fun k ↦ φ k + N + 1,
      fun a b hab ↦ Nat.add_lt_add_right (Nat.add_lt_add_right (hφ hab) N) 1, ?_⟩
    have hcomp : (u ∘ fun k ↦ φ k + N + 1) = inclIic ∘ (v ∘ φ) := funext fun _ ↦ Subtype.ext rfl
    rw [hcomp]; exact (isOpenEmbedding_inclIic.continuous.tendsto γ).comp hlim
  · have hfreq : ∃ᶠ n in Filter.atTop, u n = topIic := Filter.frequently_atTop.mpr fun a ↦ by
      by_contra! hall
      exact hfin ((finite_lt_nat a).subset fun n hn ↦ not_le.mp fun hle ↦ hall n hle hn)
    obtain ⟨φ, hφ_mono, hφ_top⟩ := Filter.extraction_of_frequently_atTop hfreq
    refine ⟨topIic, mem_univ _, φ, hφ_mono, ?_⟩
    have hconst : (u ∘ φ) = fun _ ↦ topIic := funext hφ_top
    rw [hconst]; exact tendsto_const_nhds

private lemma seqCompactSpace_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SeqCompactSpace X] [SeqCompactSpace Y] : SeqCompactSpace (X × Y) := by
  rw [← isSeqCompact_univ_iff]; intro u _
  obtain ⟨x, φ₁, hφ₁, hlim₁⟩ := SeqCompactSpace.tendsto_subseq (fun n ↦ (u n).1)
  obtain ⟨y, φ₂, hφ₂, hlim₂⟩ := SeqCompactSpace.tendsto_subseq (fun n ↦ (u (φ₁ n)).2)
  exact ⟨(x, y), mem_univ _, φ₁ ∘ φ₂, hφ₁.comp hφ₂,
    Filter.Tendsto.prodMk_nhds (hlim₁.comp hφ₂.tendsto_atTop) hlim₂⟩

/-- The dense subspace $D = [0, \omega_1] \times [0, \omega_1)$ of `XuanSongExample` is
countably compact. -/
theorem countablyCompactSpace_xuanSongDenseSet : CountablyCompactSpace xuanSongDenseSet := by
  have : SeqCompactSpace (Set.Iic omegaOneOrd) := seqCompactSpace_Iic_omegaOneOrd
  have : SeqCompactSpace TopologicalSpace.FirstUncountableOrdinal :=
    TopologicalSpace.seqCompactSpace_firstUncountableOrdinal
  have : SeqCompactSpace (Set.Iic omegaOneOrd × TopologicalSpace.FirstUncountableOrdinal) :=
    seqCompactSpace_prod
  have : CountablyCompactSpace (Set.Iic omegaOneOrd × TopologicalSpace.FirstUncountableOrdinal) :=
    inferInstance
  rw [← isCountablyCompact_univ_iff]
  have huniv : (Set.univ : Set xuanSongDenseSet) = xuanSongDenseHomeomorph.symm '' Set.univ := by
    rw [image_univ, Homeomorph.range_coe]
  rw [huniv]
  exact CountablyCompactSpace.isCountablyCompact_univ.image xuanSongDenseHomeomorph.symm.continuous

/-- `XuanSongExample` is weakly strongly star-Lindelöf (via Fleischman's theorem on its dense
countably compact $T_2$ subspace $D$, refuting the second `Claim 1` in Section 4). -/
theorem isWeaklyStronglyStarLindelofSpace_xuanSongExample :
    IsWeaklyStronglyStarLindelofSpace XuanSongExample := by
  have : T35Space XuanSongExample := t35Space_xuanSongExample
  have : T2Space xuanSongDenseSet := inferInstance
  have : CountablyCompactSpace xuanSongDenseSet := countablyCompactSpace_xuanSongDenseSet
  have hSSC : Topology.IsStronglyStarCompactSpace xuanSongDenseSet := inferInstance
  refine isWeaklyStronglyNStarLindelofSpace_iff.mpr fun 𝒰 h𝒰 ↦ ?_
  let 𝒰D : Set (Set xuanSongDenseSet) :=
    (fun U : Set XuanSongExample ↦ (Subtype.val ⁻¹' U : Set xuanSongDenseSet)) '' 𝒰
  have h𝒰D : 𝒰D.IsOpenCover :=
    ⟨by rintro _ ⟨U, hU, rfl⟩; exact (h𝒰.isOpen hU).preimage continuous_subtype_val,
      eq_univ_iff_forall.mpr fun d ↦
        let ⟨U, hU, hdU⟩ := h𝒰.exists_mem d.1
        mem_sUnion.mpr ⟨Subtype.val ⁻¹' U, ⟨U, hU, rfl⟩, hdU⟩⟩
  obtain ⟨F₀, hF₀fin, hF₀cov⟩ := hSSC.exists_finite_set_coverStar 𝒰D h𝒰D
  refine ⟨Subtype.val '' F₀, (hF₀fin.image Subtype.val).countable, ?_⟩
  refine eq_univ_of_univ_subset (dense_xuanSongDenseSet.closure_eq.symm.subset.trans
    (closure_mono ?_))
  have hsub1 : xuanSongDenseSet ⊆ Subtype.val '' (Topology.coverStar F₀ 𝒰D) := fun x hx ↦
    mem_image_of_mem Subtype.val (hF₀cov.symm ▸ mem_univ (⟨x, hx⟩ : xuanSongDenseSet))
  rw [Topology.iteratedCoverStar_one]
  exact hsub1.trans (Topology.coverStar_subtype_subset F₀ 𝒰)

/-- `XuanSongExample` is weakly star-Lindelöf. -/
theorem isWeaklyStarLindelofSpace_xuanSongExample :
    IsWeaklyStarLindelofSpace XuanSongExample :=
  isWeaklyStronglyStarLindelofSpace_xuanSongExample.isWeaklyNStarLindelofSpace

/-- `XuanSongExample` is strongly $2$-star-Lindelöf (refuting Claim 3 of `arXiv:2312.01626v1`). -/
theorem isStronglyNStarLindelofSpace_two_xuanSongExample :
    Topology.IsStronglyNStarLindelofSpace 2 XuanSongExample := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨B, hBcnt, hBdense⟩ :=
    isWeaklyStronglyNStarLindelofSpace_iff.mp isWeaklyStronglyStarLindelofSpace_xuanSongExample
      𝒰 h𝒰
  refine ⟨B, hBcnt, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨U, hU, hxU⟩ := h𝒰.exists_mem x
  have hxcl : x ∈ closure (Topology.coverStar B 𝒰) := hBdense.symm ▸ mem_univ x
  obtain ⟨y, hyU, hySt⟩ := mem_closure_iff.mp hxcl U (h𝒰.isOpen hU) hxU
  rw [Topology.iteratedCoverStar_succ, Topology.iteratedCoverStar_one]
  exact Topology.mem_coverStar_iff.mpr ⟨U, hU, hxU, y, hyU, hySt⟩

/-- `XuanSongExample` is $2$-star-Lindelöf. -/
theorem isNStarLindelofSpace_two_xuanSongExample :
    Topology.IsNStarLindelofSpace 2 XuanSongExample :=
  isStronglyNStarLindelofSpace_two_xuanSongExample.isNStarLindelofSpace

/-- `XuanSongExample` satisfies the discrete countable chain condition (DCCC). -/
theorem isDcccSpace_xuanSongExample : IsDcccSpace XuanSongExample := by
  have : T35Space XuanSongExample := t35Space_xuanSongExample
  have : T1Space xuanSongDenseSet := inferInstance
  have : CountablyCompactSpace xuanSongDenseSet := countablyCompactSpace_xuanSongDenseSet
  rw [isDcccSpace_iff_nonempty]
  intro ℬ hℬ hdisc
  let f : ℬ → Set xuanSongDenseSet := fun B ↦ Subtype.val ⁻¹' B.1
  have hf_ne : ∀ B : ℬ, (f B).Nonempty := fun B ↦ by
    obtain ⟨x, hxB, hxD⟩ :=
      dense_xuanSongDenseSet.inter_open_nonempty B.1 (hℬ B B.2).1 (hℬ B B.2).2
    exact ⟨⟨x, hxD⟩, hxB⟩
  have hf_inj : Function.Injective f := fun B₁ B₂ heq ↦ by
    obtain ⟨d, hd₁⟩ := hf_ne B₁
    have hd₂ : d ∈ f B₂ := heq ▸ hd₁
    by_contra hne
    have hdisj : Disjoint B₁.1 B₂.1 :=
      hdisc.pairwiseDisjoint B₁.2 B₂.2 (fun h ↦ hne (Subtype.ext h))
    exact disjoint_left.mp hdisj hd₁ hd₂
  have hf_disc : TopologicalSpace.IsDiscreteCollection (Set.range f) := by
    rw [TopologicalSpace.isDiscreteCollection_iff] at hdisc ⊢
    intro d
    obtain ⟨U, hUd, hsub⟩ := hdisc d.1
    refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt hUd, ?_⟩
    rintro _ ⟨⟨B₁, rfl⟩, ⟨d₁, hd₁U, hd₁B⟩⟩ _ ⟨⟨B₂, rfl⟩, ⟨d₂, hd₂U, hd₂B⟩⟩
    have hB₁ : B₁.1 ∈ {B ∈ ℬ | (U ∩ B).Nonempty} := ⟨B₁.2, ⟨d₁.1, hd₁U, hd₁B⟩⟩
    have hB₂ : B₂.1 ∈ {B ∈ ℬ | (U ∩ B).Nonempty} := ⟨B₂.2, ⟨d₂.1, hd₂U, hd₂B⟩⟩
    have hEq : B₁.1 = B₂.1 := hsub hB₁ hB₂
    exact congrArg f (Subtype.ext hEq)
  have hfin_range : (Set.range f).Finite := by
    by_contra hnotfin
    have hinf : (Set.range f).Infinite := hnotfin
    let g := hinf.natEmbedding
    choose B_of hB_of using fun n : ℕ ↦ (g n).2
    choose pt hpt using fun n : ℕ ↦ hf_ne (B_of n)
    have hB_of_inj : Function.Injective B_of := fun m n hmn ↦
      g.injective (Subtype.ext (hB_of m ▸ hB_of n ▸ congrArg f hmn))
    have hpt_inj : Function.Injective pt := fun m n hmn ↦ by
      by_contra hne
      have hBne : B_of m ≠ B_of n := hB_of_inj.ne hne
      have hdisj : Disjoint (B_of m).1 (B_of n).1 :=
        hdisc.pairwiseDisjoint (B_of m).2 (B_of n).2 (fun h ↦ hBne (Subtype.ext h))
      exact disjoint_left.mp hdisj (hpt m) (hmn ▸ hpt n)
    obtain ⟨a, -, hacc⟩ :=
      CountablyCompactSpace.isCountablyCompact_univ.exists_accPt_of_infinite
        (subset_univ (Set.range pt)) (infinite_range_of_injective hpt_inj)
    rw [TopologicalSpace.isDiscreteCollection_iff] at hf_disc
    obtain ⟨W, haW, hWsub⟩ := hf_disc a
    obtain ⟨W₀, hW₀W, hW₀o, haW₀⟩ := mem_nhds_iff.mp haW
    have ha_cl : a ∈ closure (Set.range pt \ {a}) := mem_closure_iff_clusterPt.mpr <|
      (accPt_iff_clusterPt.mp hacc).mono <| Filter.inf_principal.trans_le <|
        Filter.principal_mono.mpr fun _ hy ↦ ⟨hy.2, hy.1⟩
    obtain ⟨_, hx₁W₀, ⟨m, rfl⟩, hx₁a⟩ :=
      nonempty_def.mp (mem_closure_iff.mp ha_cl W₀ hW₀o haW₀)
    obtain ⟨_, ⟨hx₂W₀, hx₂m⟩, ⟨n, rfl⟩, -⟩ := nonempty_def.mp <|
      mem_closure_iff.mp ha_cl (W₀ \ {pt m}) (hW₀o.sdiff isClosed_singleton)
        ⟨haW₀, fun h ↦ hx₁a (mem_singleton_iff.mp h).symm⟩
    have hm_mem : f (B_of m) ∈ {C ∈ Set.range f | (W ∩ C).Nonempty} :=
      ⟨⟨B_of m, rfl⟩, ⟨pt m, hW₀W hx₁W₀, hpt m⟩⟩
    have hn_mem : f (B_of n) ∈ {C ∈ Set.range f | (W ∩ C).Nonempty} :=
      ⟨⟨B_of n, rfl⟩, ⟨pt n, hW₀W hx₂W₀, hpt n⟩⟩
    have hfeq : f (B_of m) = f (B_of n) := hWsub hm_mem hn_mem
    have hmn : m = n := hB_of_inj (hf_inj hfeq)
    exact hx₂m (congrArg pt hmn.symm)
  have : Finite (Set.range f) := hfin_range.to_subtype
  have : Finite ℬ := Finite.of_injective (Set.rangeFactorization f)
    (fun B₁ B₂ h ↦ hf_inj (congrArg Subtype.val h))
  exact to_countable ℬ

end PositiveProperties

section NegativeProperties

/-- Horizontal slab $[0, \omega_1] \times [0, \alpha]$ in `XuanSongExample` for
$\alpha < \omega_1$. -/
def horizSlab (α : TopologicalSpace.FirstUncountableOrdinal) : Set XuanSongExample :=
  {p : XuanSongExample | p.1.2.1 ≤ α.1}

/-- Definitional unfolding of `horizSlab`. -/
theorem horizSlab_def (α : TopologicalSpace.FirstUncountableOrdinal) :
    horizSlab α = {p : XuanSongExample | p.1.2.1 ≤ α.1} := by rfl

/-- Membership characterization for `horizSlab`. -/
@[simp, grind =]
theorem mem_horizSlab_iff {α : TopologicalSpace.FirstUncountableOrdinal} {p : XuanSongExample} :
    p ∈ horizSlab α ↔ p.1.2.1 ≤ α.1 := by rfl

/-- Vertical spike $\{\gamma\} \times (\gamma, \omega_1]$ in `XuanSongExample` for
$\gamma < \omega_1$. -/
def vertSpike (γ : TopologicalSpace.FirstUncountableOrdinal) : Set XuanSongExample :=
  {p : XuanSongExample | p.1.1.1 = γ.1 ∧ γ.1 < p.1.2.1}

/-- Definitional unfolding of `vertSpike`. -/
theorem vertSpike_def (γ : TopologicalSpace.FirstUncountableOrdinal) :
    vertSpike γ = {p : XuanSongExample | p.1.1.1 = γ.1 ∧ γ.1 < p.1.2.1} := by rfl

/-- Membership characterization for `vertSpike`. -/
@[simp, grind =]
theorem mem_vertSpike_iff {γ : TopologicalSpace.FirstUncountableOrdinal} {p : XuanSongExample} :
    p ∈ vertSpike γ ↔ p.1.1.1 = γ.1 ∧ γ.1 < p.1.2.1 := by rfl

/-- The open cover
$\mathcal{U} = \{[0, \omega_1] \times [0, \alpha] : \alpha < \omega_1\} \cup
\{\{\gamma\} \times (\gamma, \omega_1] : \gamma \in I(\omega_1)\}$
of `XuanSongExample` from Section 4 (`main.tex` line 252). -/
def xuanSongCover : Set (Set XuanSongExample) :=
  Set.range horizSlab ∪
    {U : Set XuanSongExample |
      ∃ γ : TopologicalSpace.FirstUncountableOrdinal,
        IsOpen ({inclIic γ} : Set (Set.Iic omegaOneOrd)) ∧ U = vertSpike γ}

/-- Definitional unfolding of `xuanSongCover`. -/
theorem xuanSongCover_def :
    xuanSongCover =
      Set.range horizSlab ∪
        {U : Set XuanSongExample |
          ∃ γ : TopologicalSpace.FirstUncountableOrdinal,
            IsOpen ({inclIic γ} : Set (Set.Iic omegaOneOrd)) ∧ U = vertSpike γ} := by rfl

/-- `xuanSongCover` is an open cover of `XuanSongExample`. -/
theorem isOpenCover_xuanSongCover : xuanSongCover.IsOpenCover := by
  refine ⟨?_, eq_univ_iff_forall.mpr fun p ↦ ?_⟩
  · rintro U (⟨α, rfl⟩ | ⟨γ, hγ, rfl⟩)
    · have hsucc : Order.succ α.1 < omegaOneOrd :=
        isSuccLimit_omegaOneOrd.isSuccPrelimit.succ_lt α.2
      have heq :
          horizSlab α =
            Subtype.val ⁻¹'
              ((Set.univ : Set (Set.Iic omegaOneOrd)) ×ˢ
                Set.Iio (⟨Order.succ α.1, mem_Iic.mpr hsucc.le⟩ : Set.Iic omegaOneOrd)) := by
        ext q
        simp only [mem_horizSlab_iff, mem_preimage, mem_prod, mem_univ, true_and, mem_Iio]
        exact ⟨fun hle ↦ Subtype.coe_lt_coe.mp (Order.lt_succ_of_le hle),
          fun hlt ↦ Order.le_of_lt_succ (Subtype.coe_lt_coe.mpr hlt)⟩
      rw [heq]
      exact (isOpen_univ.prod isOpen_Iio).preimage continuous_subtype_val
    · have heq :
          vertSpike γ =
            Subtype.val ⁻¹' (({inclIic γ} : Set (Set.Iic omegaOneOrd)) ×ˢ Set.Ioi (inclIic γ)) := by
        ext q
        simp only [mem_vertSpike_iff, mem_preimage, mem_prod, mem_singleton_iff, mem_Ioi]
        exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨Subtype.ext h₁, Subtype.coe_lt_coe.mp h₂⟩,
          fun ⟨h₁, h₂⟩ ↦ ⟨congrArg Subtype.val h₁, Subtype.coe_lt_coe.mpr h₂⟩⟩
      rw [heq]
      exact (hγ.prod isOpen_Ioi).preimage continuous_subtype_val
  · by_cases hp : p.1.2.1 < omegaOneOrd
    · exact mem_sUnion.mpr ⟨horizSlab ⟨p.1.2.1, hp⟩, Or.inl ⟨_, rfl⟩,
        mem_horizSlab_iff.mpr le_rfl⟩
    · have hp_top : p.1.2.1 = omegaOneOrd := le_antisymm (mem_Iic.mp p.1.2.2) (not_lt.mp hp)
      have hγo : IsOpen ({p.1.1} : Set (Set.Iic omegaOneOrd)) := p.2.resolve_left hp
      have hγlt : p.1.1.1 < omegaOneOrd := lt_omegaOneOrd_of_isOpen_singleton hγo
      let γ : TopologicalSpace.FirstUncountableOrdinal := ⟨p.1.1.1, hγlt⟩
      have hincl : inclIic γ = p.1.1 := Subtype.ext rfl
      refine mem_sUnion.mpr ⟨vertSpike γ, Or.inr ⟨γ, hincl.symm ▸ hγo, rfl⟩, ⟨rfl, ?_⟩⟩
      rw [hp_top]
      exact hγlt

private noncomputable def topSpikePoint (γ : TopologicalSpace.FirstUncountableOrdinal)
    (hγ : IsOpen ({inclIic γ} : Set (Set.Iic omegaOneOrd))) : XuanSongExample :=
  ⟨(inclIic γ, topIic), Or.inr hγ⟩

private lemma topSpikePoint_mem_iff {γ : TopologicalSpace.FirstUncountableOrdinal}
    (hγ : IsOpen ({inclIic γ} : Set (Set.Iic omegaOneOrd))) {U : Set XuanSongExample}
    (hU : U ∈ xuanSongCover) :
    topSpikePoint γ hγ ∈ U ↔ U = vertSpike γ := by
  rcases hU with ⟨α, rfl⟩ | ⟨γ', hγ', rfl⟩
  · constructor
    · intro hmem
      have hle : omegaOneOrd ≤ α.1 := hmem
      exact False.elim (not_lt_of_ge hle α.2)
    · intro heq
      have hmem : topSpikePoint γ hγ ∈ vertSpike γ := ⟨rfl, γ.2⟩
      rw [← heq] at hmem
      have hle : omegaOneOrd ≤ α.1 := hmem
      exact False.elim (not_lt_of_ge hle α.2)
  · constructor
    · intro hmem
      have hγeq : γ = γ' := Subtype.ext hmem.1
      subst hγeq
      rfl
    · intro heq
      rw [heq]
      exact ⟨rfl, γ.2⟩

/-- `XuanSongExample` is not star-Lindelöf, witnessed by `xuanSongCover`. -/
theorem not_isStarLindelofSpace_xuanSongExample :
    ¬ Topology.IsStarLindelofSpace XuanSongExample := by
  intro hSL
  obtain ⟨𝒱, h𝒱sub, h𝒱cnt, h𝒱cov⟩ :=
    hSL.exists_countable_subset_coverStar xuanSongCover isOpenCover_xuanSongCover
  have hex : ∀ V : 𝒱, ∃ α : TopologicalSpace.FirstUncountableOrdinal,
      V.1 = horizSlab α ∨ V.1 = vertSpike α := by
    rintro ⟨V, hV⟩
    rcases h𝒱sub hV with ⟨α, rfl⟩ | ⟨γ, _, rfl⟩
    · exact ⟨α, Or.inl rfl⟩
    · exact ⟨γ, Or.inr rfl⟩
  choose α_of hα_of using hex
  have : Countable 𝒱 := h𝒱cnt.to_subtype
  let b : Ordinal.{0} := ⨆ V : 𝒱, (α_of V).1
  have hb_lt : b < omegaOneOrd := by
    rw [omegaOneOrd_def, Cardinal.ord_aleph]
    refine Ordinal.iSup_lt_omega_one fun V ↦ ?_
    rw [← Cardinal.ord_aleph]
    exact (α_of V).2
  let b₀ : TopologicalSpace.FirstUncountableOrdinal := ⟨b, hb_lt⟩
  let γ₀ : TopologicalSpace.FirstUncountableOrdinal := Order.succ b₀
  have hγ₀ : IsOpen ({inclIic γ₀} : Set (Set.Iic omegaOneOrd)) :=
    isOpen_singleton_succ_inclIic b₀
  have hcov : topSpikePoint γ₀ hγ₀ ∈ Topology.coverStar (⋃₀ 𝒱) xuanSongCover :=
    h𝒱cov.symm ▸ mem_univ _
  obtain ⟨U, hU, hpU, q, hqU, hq𝒱⟩ := Topology.mem_coverStar_iff.mp hcov
  rw [topSpikePoint_mem_iff hγ₀ hU] at hpU
  subst hpU
  obtain ⟨V, hV, hqV⟩ := mem_sUnion.mp hq𝒱
  have hle : (α_of ⟨V, hV⟩).1 ≤ b := le_ciSup Ordinal.bddAbove_of_small (⟨V, hV⟩ : 𝒱)
  have hlt : (α_of ⟨V, hV⟩).1 < γ₀.1 := by
    rw [coe_succ_firstUncountable]
    exact lt_of_le_of_lt hle (Order.lt_succ b)
  rcases hα_of ⟨V, hV⟩ with hhoriz | hvert
  · change V = horizSlab (α_of ⟨V, hV⟩) at hhoriz
    rw [hhoriz, mem_horizSlab_iff] at hqV
    exact not_lt_of_ge (le_trans hqV hlt.le) hqU.2
  · change V = vertSpike (α_of ⟨V, hV⟩) at hvert
    rw [hvert, mem_vertSpike_iff] at hqV
    exact ne_of_lt hlt (hqV.1.symm.trans hqU.1)

/-- Every selectively star-ccc space is star-Lindelöf. -/
theorem isStarLindelofSpace_of_isSelectivelyStarCccSpace {X : Type*} [TopologicalSpace X]
    (h : IsSelectivelyStarCccSpace X) : Topology.IsStarLindelofSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  let ℱ : Set (Set (Set X)) :=
    {𝒜 | TopologicalSpace.IsCellularFamily 𝒜 ∧ ∀ A ∈ 𝒜, ∃ U ∈ 𝒰, A ⊆ U}
  obtain ⟨𝒜₀, h𝒜₀ℱ, h𝒜₀max⟩ := zorn_subset ℱ fun c hcℱ hchain ↦ by
    refine ⟨⋃₀ c, ⟨⟨?_, ?_⟩, ?_⟩, fun _ h𝒜c ↦ subset_sUnion_of_mem h𝒜c⟩
    · rintro A ⟨𝒜, h𝒜c, hA𝒜⟩
      have hcell := (hcℱ h𝒜c).1
      exact ⟨hcell.isOpen hA𝒜, hcell.nonempty hA𝒜⟩
    · rintro A₁ ⟨𝒜₁, h𝒜₁c, hA₁⟩ A₂ ⟨𝒜₂, h𝒜₂c, hA₂⟩ hne
      rcases hchain.total h𝒜₁c h𝒜₂c with h12 | h21
      · exact (hcℱ h𝒜₂c).1.pairwiseDisjoint (h12 hA₁) hA₂ hne
      · exact (hcℱ h𝒜₁c).1.pairwiseDisjoint hA₁ (h21 hA₂) hne
    · rintro A ⟨𝒜, h𝒜c, hA𝒜⟩
      exact (hcℱ h𝒜c).2 A hA𝒜
  have h𝒜₀mcf : IsMaximalCellularFamily 𝒜₀ := by
    rw [isMaximalCellularFamily_iff]
    refine ⟨h𝒜₀ℱ.1, fun W hWo hWne ↦ ?_⟩
    by_contra! hdisj
    obtain ⟨w, hwW⟩ := hWne
    obtain ⟨U, hU𝒰, hwU⟩ := h𝒰.exists_mem w
    let B : Set X := W ∩ U
    have hBo : IsOpen B := hWo.inter (h𝒰.isOpen hU𝒰)
    have hBne : B.Nonempty := ⟨w, hwW, hwU⟩
    have hBdisj : ∀ A ∈ 𝒜₀, Disjoint B A := fun A hA ↦
      disjoint_iff_inter_eq_empty.mpr <|
        eq_empty_of_subset ((inter_subset_inter_left A inter_subset_left).trans (hdisj A hA).subset)
          rfl
    have hinsℱ : insert B 𝒜₀ ∈ ℱ := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rintro A (rfl | hA)
        · exact ⟨hBo, hBne⟩
        · exact ⟨h𝒜₀ℱ.1.isOpen hA, h𝒜₀ℱ.1.nonempty hA⟩
      · rw [pairwise_insert_of_symm]
        exact ⟨h𝒜₀ℱ.1.pairwiseDisjoint, fun A hA _ ↦ hBdisj A hA⟩
      · rintro A (rfl | hA)
        · exact ⟨U, hU𝒰, inter_subset_right⟩
        · exact h𝒜₀ℱ.2 A hA
    have hsub : insert B 𝒜₀ ⊆ 𝒜₀ := h𝒜₀max hinsℱ (subset_insert B 𝒜₀)
    have hB𝒜₀ : B ∈ 𝒜₀ := hsub (mem_insert B 𝒜₀)
    exact disjoint_left.mp (hBdisj B hB𝒜₀) ⟨hwW, hwU⟩ ⟨hwW, hwU⟩
  obtain ⟨A, hA𝒜₀, hAcov⟩ :=
    isSelectivelyNStarCccSpace_iff.mp h 𝒰 h𝒰 (fun _ ↦ 𝒜₀) (fun _ ↦ h𝒜₀mcf)
  choose U hU𝒰 hAU using fun n : ℕ ↦ h𝒜₀ℱ.2 (A n) (hA𝒜₀ n)
  refine ⟨Set.range U, by rintro _ ⟨n, rfl⟩; exact hU𝒰 n, countable_range U,
    eq_univ_of_univ_subset (hAcov.symm.subset.trans (Topology.coverStar_mono_left ?_))⟩
  rintro x hx
  obtain ⟨n, hxAn⟩ := mem_iUnion.mp hx
  exact mem_sUnion.mpr ⟨U n, ⟨n, rfl⟩, hAU n hxAn⟩

/-- `XuanSongExample` is not selectively star-ccc. -/
theorem not_isSelectivelyStarCccSpace_xuanSongExample :
    ¬ IsSelectivelyStarCccSpace XuanSongExample :=
  fun h ↦ not_isStarLindelofSpace_xuanSongExample
    (isStarLindelofSpace_of_isSelectivelyStarCccSpace h)

end NegativeProperties

section FodorDisproofClaim1

private instance instIsRegularCardinalOrderFirstUncountable :
    IsRegularCardinalOrder TopologicalSpace.FirstUncountableOrdinal where
  type_lt_le_ord_cof := by
    have htype : Ordinal.type (α := TopologicalSpace.FirstUncountableOrdinal) LT.lt =
        (Cardinal.aleph 1 : Cardinal.{1}).ord := by
      rw [Ordinal.type_lt_Iio, Cardinal.lift_ord, Cardinal.lift_aleph, Ordinal.lift_one]
    rw [← Ordinal.cof_type, htype, Cardinal.isRegular_aleph_one.cof_ord]

private lemma aleph0_lt_cof_firstUncountable :
    (Cardinal.aleph0 : Cardinal.{1}) < Order.cof TopologicalSpace.FirstUncountableOrdinal := by
  have htype : Ordinal.type (α := TopologicalSpace.FirstUncountableOrdinal) LT.lt =
      (Cardinal.aleph 1 : Cardinal.{1}).ord := by
    rw [Ordinal.type_lt_Iio, Cardinal.lift_ord, Cardinal.lift_aleph, Ordinal.lift_one]
  rw [← Ordinal.cof_type, htype, Cardinal.isRegular_aleph_one.cof_ord]
  exact Cardinal.aleph0_lt_aleph_one

private lemma isStationary_isSuccLimit_firstUncountable :
    IsStationary {x : TopologicalSpace.FirstUncountableOrdinal | Order.IsSuccLimit x} := by
  intro C hC
  have hstep : ∀ x : TopologicalSpace.FirstUncountableOrdinal, ∃ y ∈ C, x < y := fun x ↦ by
    obtain ⟨x', hxx'⟩ := exists_gt x
    obtain ⟨y, hyC, hx'y⟩ := hC.isCofinal x'
    exact ⟨y, hyC, hxx'.trans_le hx'y⟩
  choose g hgC hg_gt using hstep
  obtain ⟨c₀, hc₀⟩ := hC.nonempty
  let seq : ℕ → TopologicalSpace.FirstUncountableOrdinal := fun n ↦ g^[n] c₀
  have hseq_mono : StrictMono seq :=
    strictMono_nat_of_lt_succ fun n ↦ by
      dsimp only [seq]
      rw [Function.iterate_succ_apply']
      exact hg_gt _
  have hseq_C : Set.range seq ⊆ C := by
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact hc₀
    | succ m =>
      dsimp only [seq]
      rw [Function.iterate_succ_apply']
      exact hgC _
  let b : Ordinal.{0} := ⨆ n : ℕ, (seq n).1
  have hb_lt : b < omegaOneOrd := by
    rw [omegaOneOrd_def, Cardinal.ord_aleph]
    refine Ordinal.iSup_lt_omega_one fun n ↦ ?_
    rw [← Cardinal.ord_aleph]
    exact (seq n).2
  let x₀ : TopologicalSpace.FirstUncountableOrdinal := ⟨b, hb_lt⟩
  have hlub : IsLUB (Set.range seq) x₀ := by
    refine ⟨?_, fun u hu ↦ ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact Subtype.coe_le_coe.mp (le_ciSup Ordinal.bddAbove_of_small n)
    · exact Subtype.coe_le_coe.mp (ciSup_le fun n ↦ Subtype.coe_le_coe.mpr (hu ⟨n, rfl⟩))
  have hx₀C : x₀ ∈ C := hC.isLUB_mem hseq_C (Set.range_nonempty seq) hlub
  have hlim : Order.IsSuccLimit x₀ := by
    rw [Order.isSuccLimit_iff]
    refine ⟨fun hmin ↦ ?_, fun y hy ↦ ?_⟩
    · have h0x : seq 0 < x₀ := (hseq_mono Nat.zero_lt_one).trans_le (hlub.1 ⟨1, rfl⟩)
      exact not_le_of_gt h0x (hmin h0x.le)
    · obtain ⟨_, ⟨n, rfl⟩, hyn, _⟩ := hlub.exists_between hy.lt
      have hn_lt : seq n < x₀ := (hseq_mono (Nat.lt_succ_self n)).trans_le (hlub.1 ⟨n + 1, rfl⟩)
      exact hy.2 hyn hn_lt
  exact ⟨x₀, hlim, hx₀C⟩

private lemma nhds_topIic_exists_Ioi_subset {V : Set (Set.Iic omegaOneOrd)}
    (hVo : IsOpen V) (htop : topIic ∈ V) :
    ∃ α : TopologicalSpace.FirstUncountableOrdinal, Set.Ioi (inclIic α) ⊆ V := by
  have : Nontrivial (Set.Iic omegaOneOrd) :=
    ⟨botIic, topIic, fun h ↦ zero_lt_omegaOneOrd.ne (congrArg Subtype.val h)⟩
  have htop_eq : (⊤ : Set.Iic omegaOneOrd) = topIic := Subtype.ext rfl
  obtain ⟨a, ha_lt, ha_sub⟩ := nhds_top_basis.mem_iff.mp (hVo.mem_nhds (htop_eq ▸ htop))
  have ha_ord : a.1 < omegaOneOrd := Subtype.coe_lt_coe.mpr (htop_eq ▸ ha_lt)
  refine ⟨⟨a.1, ha_ord⟩, ?_⟩
  have hincl : inclIic ⟨a.1, ha_ord⟩ = a := Subtype.ext rfl
  rw [hincl]
  exact ha_sub

private lemma nhds_inclIic_limit_exists_Ioc_subset {γ : TopologicalSpace.FirstUncountableOrdinal}
    (hlim : Order.IsSuccLimit γ) {V : Set (Set.Iic omegaOneOrd)}
    (hVo : IsOpen V) (hγV : inclIic γ ∈ V) :
    ∃ α : TopologicalSpace.FirstUncountableOrdinal,
      α < γ ∧ Set.Ioc (inclIic α) (inclIic γ) ⊆ V := by
  have hVo' : IsOpen (inclIic ⁻¹' V) := isOpenEmbedding_inclIic.continuous.isOpen_preimage V hVo
  have hex_lt : ∃ l : TopologicalSpace.FirstUncountableOrdinal, l < γ := by
    by_contra! hall
    exact hlim.not_isMin fun x _ ↦ hall x
  obtain ⟨α, hαγ, hsub⟩ :=
    (SuccOrder.hasBasis_nhds_Ioc_of_exists_lt hex_lt).mem_iff.mp (hVo'.mem_nhds hγV)
  refine ⟨α, hαγ, fun x hx ↦ ?_⟩
  have hx_lt : x.1 < omegaOneOrd := lt_of_le_of_lt (Subtype.coe_le_coe.mpr hx.2) γ.2
  let x₀ : TopologicalSpace.FirstUncountableOrdinal := ⟨x.1, hx_lt⟩
  have hx₀ : inclIic x₀ = x := Subtype.ext rfl
  rw [← hx₀]
  exact hsub ⟨Subtype.coe_lt_coe.mp (Subtype.coe_lt_coe.mpr hx.1),
    Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr hx.2)⟩

private lemma countable_Iic_firstUncountable (α₀ : TopologicalSpace.FirstUncountableOrdinal) :
    Countable ↥(Set.Iic α₀) := by
  let b : Ordinal.{0} := α₀.1
  have hsucc : Order.succ b < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
    isSuccLimit_omegaOneOrd.isSuccPrelimit.succ_lt α₀.2
  have hcard : (Order.succ b).card ≤ Cardinal.aleph0 := by
    have hlt : (Order.succ b).card < Cardinal.aleph 1 := Cardinal.lt_ord.mp hsucc
    rwa [← Cardinal.succ_aleph0, Order.lt_succ_iff] at hlt
  have hmk : Cardinal.mk ↥(Set.Iio (Order.succ b)) ≤
      Cardinal.lift.{1, 0} Cardinal.aleph0 := by
    rw [Ordinal.cardinalMk_Iio, Cardinal.lift_le]
    exact hcard
  let emb : ↥(Set.Iic α₀) → ↥(Set.Iio (Order.succ b)) :=
    fun x ↦ ⟨x.1.1, mem_Iio.mpr (Order.lt_succ_of_le (Subtype.coe_le_coe.mpr (mem_Iic.mp x.2)))⟩
  have hemb_inj : Function.Injective emb := fun x₁ x₂ h ↦ by
    have hval : (emb x₁).1 = (emb x₂).1 := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext hval)
  refine Cardinal.mk_le_aleph0_iff.mp ?_
  calc Cardinal.mk ↥(Set.Iic α₀)
      ≤ Cardinal.mk ↥(Set.Iio (Order.succ b)) := Cardinal.mk_le_of_injective hemb_inj
    _ ≤ Cardinal.lift.{1, 0} Cardinal.aleph0 := hmk
    _ = Cardinal.aleph0 := Cardinal.lift_aleph0

/-- `XuanSongExample` is selectively $2$-star-ccc (refuting Section 4, Claim 1 of
`arXiv:2312.01626v1` via Fodor's pressing-down lemma on `FirstUncountableOrdinal`). -/
theorem isSelectivelyNStarCccSpace_two_xuanSongExample :
    IsSelectivelyNStarCccSpace 2 XuanSongExample := by
  classical
  rw [isSelectivelyNStarCccSpace_iff]
  intro 𝒰 h𝒰 𝒜 h𝒜
  have hD : CountablyCompactSpace xuanSongDenseSet := countablyCompactSpace_xuanSongDenseSet
  have hT35 : T35Space XuanSongExample := t35Space_xuanSongExample
  have hT2D : T2Space xuanSongDenseSet := inferInstance
  have hSSCD : Topology.IsStronglyStarCompactSpace xuanSongDenseSet := inferInstance
  let 𝒰D : Set (Set xuanSongDenseSet) :=
    (fun U : Set XuanSongExample ↦ (Subtype.val ⁻¹' U : Set xuanSongDenseSet)) '' 𝒰
  have h𝒰D : 𝒰D.IsOpenCover :=
    ⟨by rintro _ ⟨U, hU, rfl⟩; exact (h𝒰.isOpen hU).preimage continuous_subtype_val,
      eq_univ_iff_forall.mpr fun d ↦
        let ⟨U, hU, hdU⟩ := h𝒰.exists_mem d.1
        mem_sUnion.mpr ⟨Subtype.val ⁻¹' U, ⟨U, hU, rfl⟩, hdU⟩⟩
  obtain ⟨F₀, hF₀fin, hF₀cov⟩ := hSSCD.exists_finite_set_coverStar 𝒰D h𝒰D
  have hD_sub_star : xuanSongDenseSet ⊆ Topology.coverStar (Subtype.val '' F₀) 𝒰 := fun x hx ↦ by
    let d : xuanSongDenseSet := ⟨x, hx⟩
    exact Topology.coverStar_subtype_subset F₀ 𝒰
      (mem_image_of_mem Subtype.val (hF₀cov.symm ▸ mem_univ d))
  let S₀ : Set TopologicalSpace.FirstUncountableOrdinal :=
    {γ : TopologicalSpace.FirstUncountableOrdinal | Order.IsSuccLimit γ}
  have hdiag_ex : ∀ γ : S₀,
      ∃ (α : TopologicalSpace.FirstUncountableOrdinal) (U : Set XuanSongExample),
        α < γ.1 ∧ U ∈ 𝒰 ∧
        {p : XuanSongExample |
          α.1 < p.1.1.1 ∧ p.1.1.1 ≤ γ.1.1 ∧ α.1 < p.1.2.1 ∧ p.1.2.1 ≤ γ.1.1} ⊆ U := by
    rintro ⟨γ, hlim⟩
    let dγ : XuanSongExample := ⟨(inclIic γ, inclIic γ), Or.inl γ.2⟩
    obtain ⟨U, hU𝒰, hdγU⟩ := h𝒰.exists_mem dγ
    have hUo := h𝒰.isOpen hU𝒰
    rw [isOpen_induced_iff] at hUo
    obtain ⟨W, hWo, hUW⟩ := hUo
    rw [← hUW, mem_preimage] at hdγU
    obtain ⟨V₁, V₂, hV₁o, hV₂o, hγV₁, hγV₂, hVsub⟩ :=
      isOpen_prod_iff.mp hWo (inclIic γ) (inclIic γ) hdγU
    obtain ⟨α₁, hα₁_lt, hα₁_sub⟩ := nhds_inclIic_limit_exists_Ioc_subset hlim hV₁o hγV₁
    obtain ⟨α₂, hα₂_lt, hα₂_sub⟩ := nhds_inclIic_limit_exists_Ioc_subset hlim hV₂o hγV₂
    let α : TopologicalSpace.FirstUncountableOrdinal := max α₁ α₂
    refine ⟨α, U, max_lt hα₁_lt hα₂_lt, hU𝒰, fun q ⟨hq₁, hq₂, hq₃, hq₄⟩ ↦ ?_⟩
    rw [← hUW, mem_preimage]
    have hle₁ : α₁.1 ≤ α.1 := Subtype.coe_le_coe.mpr (le_max_left α₁ α₂)
    have hle₂ : α₂.1 ≤ α.1 := Subtype.coe_le_coe.mpr (le_max_right α₁ α₂)
    have hx₁ : q.1.1 ∈ Set.Ioc (inclIic α₁) (inclIic γ) :=
      ⟨Subtype.coe_lt_coe.mp (lt_of_le_of_lt hle₁ hq₁), Subtype.coe_le_coe.mp hq₂⟩
    have hx₂ : q.1.2 ∈ Set.Ioc (inclIic α₂) (inclIic γ) :=
      ⟨Subtype.coe_lt_coe.mp (lt_of_le_of_lt hle₂ hq₃), Subtype.coe_le_coe.mp hq₄⟩
    exact hVsub ⟨hα₁_sub hx₁, hα₂_sub hx₂⟩
  choose α_of U_diag hα_lt hU_diag hU_diag_sub using hdiag_ex
  let reg : TopologicalSpace.FirstUncountableOrdinal → TopologicalSpace.FirstUncountableOrdinal :=
    fun γ ↦ if h : γ ∈ S₀ then α_of ⟨γ, h⟩ else ⟨0, zero_lt_omegaOneOrd⟩
  have hreg : ∀ γ ∈ S₀, reg γ < γ := fun γ hγ ↦ by
    simp only [reg, hγ, ↓reduceDIte]
    exact hα_lt ⟨γ, hγ⟩
  obtain ⟨α₀, hS'_stat⟩ :=
    exists_isStationary_preimage_singleton aleph0_lt_cof_firstUncountable.ne'
      isStationary_isSuccLimit_firstUncountable hreg
  let S' : Set TopologicalSpace.FirstUncountableOrdinal := S₀ ∩ reg ⁻¹' {α₀}
  have hS'_cof : IsCofinal S' := by
    by_contra hncof
    obtain ⟨b, hb⟩ := not_isCofinal_iff.mp hncof
    have hclub : IsClub (Set.Ioi b) := ⟨DirSupClosed.Ioi b, IsCofinal.Ioi b⟩
    obtain ⟨γ, hγS', hγb⟩ := hS'_stat hclub
    exact not_le_of_gt (hb γ hγS') hγb.le
  obtain ⟨γ_witness, hγ_witness_S', hγ_witness_gt⟩ := hS'_cof (Order.succ α₀)
  have hα₀_lt_witness : α₀ < γ_witness := (Order.lt_succ α₀).trans_le hγ_witness_gt
  let W_box : Set XuanSongExample :=
    {p : XuanSongExample |
      α₀.1 < p.1.1.1 ∧ p.1.1.1 ≤ γ_witness.1 ∧
      α₀.1 < p.1.2.1 ∧ p.1.2.1 ≤ γ_witness.1}
  have hW_box_open : IsOpen W_box := by
    have hsucc : Order.succ γ_witness.1 < omegaOneOrd :=
      isSuccLimit_omegaOneOrd.isSuccPrelimit.succ_lt γ_witness.2
    let u_top : Set.Iic omegaOneOrd := ⟨Order.succ γ_witness.1, mem_Iic.mpr hsucc.le⟩
    have heq :
        W_box =
          Subtype.val ⁻¹' (Set.Ioo (inclIic α₀) u_top ×ˢ Set.Ioo (inclIic α₀) u_top) := by
      ext q
      simp only [W_box, mem_ofPred_eq, mem_preimage, mem_prod, mem_Ioo]
      exact ⟨fun ⟨h₁, h₂, h₃, h₄⟩ ↦
          ⟨⟨Subtype.coe_lt_coe.mp h₁, Subtype.coe_lt_coe.mp (Order.lt_succ_of_le h₂)⟩,
            ⟨Subtype.coe_lt_coe.mp h₃, Subtype.coe_lt_coe.mp (Order.lt_succ_of_le h₄)⟩⟩,
        fun ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ ↦
          ⟨Subtype.coe_lt_coe.mpr h₁, Order.le_of_lt_succ (Subtype.coe_lt_coe.mpr h₂),
            Subtype.coe_lt_coe.mpr h₃, Order.le_of_lt_succ (Subtype.coe_lt_coe.mpr h₄)⟩⟩
    rw [heq]
    exact (isOpen_Ioo.prod isOpen_Ioo).preimage continuous_subtype_val
  have hW_box_ne : W_box.Nonempty :=
    ⟨⟨(inclIic γ_witness, inclIic γ_witness), Or.inl γ_witness.2⟩,
      Subtype.coe_lt_coe.mpr hα₀_lt_witness, le_rfl,
      Subtype.coe_lt_coe.mpr hα₀_lt_witness, le_rfl⟩
  let B_set : Set XuanSongExample :=
    (Subtype.val '' F₀) ∪
      {p : XuanSongExample |
        ∃ γ : TopologicalSpace.FirstUncountableOrdinal,
          γ ≤ α₀ ∧
          ∃ hγ : IsOpen ({inclIic γ} : Set (Set.Iic omegaOneOrd)),
            p = ⟨(inclIic γ, topIic), Or.inr hγ⟩}
  have hB_cnt : B_set.Countable := by
    refine (hF₀fin.image Subtype.val).countable.union ?_
    have : Countable ↥(Set.Iic α₀) := countable_Iic_firstUncountable α₀
    let emb_B : ↥(Set.Iic α₀) → XuanSongExample := fun x ↦
      if hγ : IsOpen ({inclIic x.1} : Set (Set.Iic omegaOneOrd)) then
        ⟨(inclIic x.1, topIic), Or.inr hγ⟩
      else
        ⟨(botIic, botIic), Or.inl zero_lt_omegaOneOrd⟩
    refine (countable_range emb_B).mono ?_
    rintro p ⟨γ, hγle, hγo, rfl⟩
    refine ⟨⟨γ, hγle⟩, ?_⟩
    simp only [emb_B, hγo, ↓reduceDIte]
  have hB_ne : B_set.Nonempty := by
    let γ_bot : TopologicalSpace.FirstUncountableOrdinal := ⟨0, zero_lt_omegaOneOrd⟩
    have hbot_eq : inclIic γ_bot = botIic := Subtype.ext rfl
    have hbot_iso : IsOpen ({inclIic γ_bot} : Set (Set.Iic omegaOneOrd)) :=
      hbot_eq.symm ▸ isOpen_singleton_botIic
    exact ⟨⟨(inclIic γ_bot, topIic), Or.inr hbot_iso⟩, Or.inr ⟨γ_bot,
      Subtype.coe_le_coe.mp zero_le, hbot_iso, rfl⟩⟩
  obtain ⟨eB, heB⟩ := hB_cnt.exists_eq_range hB_ne
  choose U_B hU_B heB_mem using fun k : ℕ ↦ h𝒰.exists_mem (eB k)
  let targetOpen : ℕ → Set XuanSongExample := fun n ↦
    if n = 0 then W_box else U_B (n - 1)
  have htarget_open : ∀ n : ℕ, IsOpen (targetOpen n) := fun n ↦ by
    dsimp only [targetOpen]
    split_ifs
    · exact hW_box_open
    · exact h𝒰.isOpen (hU_B (n - 1))
  have htarget_ne : ∀ n : ℕ, (targetOpen n).Nonempty := fun n ↦ by
    dsimp only [targetOpen]
    split_ifs
    · exact hW_box_ne
    · exact ⟨eB (n - 1), heB_mem (n - 1)⟩
  choose A hA_mem hA_hit using fun n : ℕ ↦
    (isMaximalCellularFamily_iff.mp (h𝒜 n)).2 (targetOpen n) (htarget_open n) (htarget_ne n)
  refine ⟨A, hA_mem, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  have hB_in_St1 : B_set ⊆ Topology.coverStar (⋃ n, A n) 𝒰 := by
    intro b hb
    rw [heB] at hb
    obtain ⟨k, rfl⟩ := hb
    obtain ⟨y, hyT, hyA⟩ := hA_hit (k + 1)
    dsimp only [targetOpen] at hyT
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.succ_ne_zero k h)),
      Nat.add_sub_cancel] at hyT
    exact Topology.mem_coverStar_iff.mpr
      ⟨U_B k, hU_B k, heB_mem k, y, hyT, mem_iUnion.mpr ⟨k + 1, hyA⟩⟩
  obtain ⟨y₀, hy₀_box, hy₀_A0⟩ := hA_hit 0
  have hy₀_in_W : y₀ ∈ W_box := by
    simpa only [targetOpen, ↓reduceIte] using hy₀_box
  have hS'_tail_in_St1 : ∀ μ ∈ S', γ_witness ≤ μ →
      {p : XuanSongExample |
        α₀.1 < p.1.1.1 ∧ p.1.1.1 ≤ μ.1 ∧ α₀.1 < p.1.2.1 ∧ p.1.2.1 ≤ μ.1} ⊆
      Topology.coverStar (⋃ n, A n) 𝒰 := by
    intro μ hμS' hμ_ge p hp
    have hα_eq : α_of ⟨μ, hμS'.1⟩ = α₀ := by
      have hm : reg μ = α₀ := hμS'.2
      simpa only [reg, hμS'.1, ↓reduceDIte] using hm
    have hp_in_U : p ∈ U_diag ⟨μ, hμS'.1⟩ := by
      refine hU_diag_sub ⟨μ, hμS'.1⟩ ?_
      rw [hα_eq]
      exact hp
    have hy₀_in_U : y₀ ∈ U_diag ⟨μ, hμS'.1⟩ := by
      refine hU_diag_sub ⟨μ, hμS'.1⟩ ?_
      rw [hα_eq]
      exact ⟨hy₀_in_W.1, le_trans hy₀_in_W.2.1 (Subtype.coe_le_coe.mpr hμ_ge),
        hy₀_in_W.2.2.1, le_trans hy₀_in_W.2.2.2 (Subtype.coe_le_coe.mpr hμ_ge)⟩
    exact Topology.mem_coverStar_iff.mpr
      ⟨U_diag ⟨μ, hμS'.1⟩, hU_diag ⟨μ, hμS'.1⟩, hp_in_U,
        y₀, hy₀_in_U, mem_iUnion.mpr ⟨0, hy₀_A0⟩⟩
  rw [Topology.iteratedCoverStar_succ, Topology.iteratedCoverStar_one]
  by_cases hxD : x.1.2.1 < omegaOneOrd
  · have hx_star : x ∈ Topology.coverStar (Subtype.val '' F₀) 𝒰 := hD_sub_star hxD
    obtain ⟨U, hU𝒰, hxU, f, hfU, hfF₀⟩ := Topology.mem_coverStar_iff.mp hx_star
    exact Topology.mem_coverStar_iff.mpr
      ⟨U, hU𝒰, hxU, f, hfU, hB_in_St1 (Or.inl hfF₀)⟩
  · have hx_top : x.1.2.1 = omegaOneOrd := le_antisymm (mem_Iic.mp x.1.2.2) (not_lt.mp hxD)
    have hγo : IsOpen ({x.1.1} : Set (Set.Iic omegaOneOrd)) := x.2.resolve_left hxD
    have hγlt : x.1.1.1 < omegaOneOrd := lt_omegaOneOrd_of_isOpen_singleton hγo
    let γ : TopologicalSpace.FirstUncountableOrdinal := ⟨x.1.1.1, hγlt⟩
    have hincl : inclIic γ = x.1.1 := Subtype.ext rfl
    have hγo' : IsOpen ({inclIic γ} : Set (Set.Iic omegaOneOrd)) := hincl.symm ▸ hγo
    have hx_eq : x = ⟨(inclIic γ, topIic), Or.inr hγo'⟩ := by
      ext
      · rfl
      · exact hx_top
    by_cases hle : γ ≤ α₀
    · have hxB : x ∈ B_set := Or.inr ⟨γ, hle, hγo', hx_eq⟩
      exact Topology.subset_coverStar_of_sUnion_eq_univ h𝒰.sUnion_eq_univ (hB_in_St1 hxB)
    · rw [not_le] at hle
      obtain ⟨U, hU𝒰, hxU⟩ := h𝒰.exists_mem x
      have hUo := h𝒰.isOpen hU𝒰
      rw [isOpen_induced_iff] at hUo
      obtain ⟨W, hWo, hUW⟩ := hUo
      have hxW : x.1 ∈ W := mem_preimage.mp (hUW.symm ▸ hxU)
      obtain ⟨V₁, V₂, _, hV₂o, hx₁V₁, hx₂V₂, hVsub⟩ := isOpen_prod_iff.mp hWo x.1.1 x.1.2 hxW
      have htop_x2 : x.1.2 = topIic := Subtype.ext hx_top
      obtain ⟨δ, hδ_sub⟩ := nhds_topIic_exists_Ioi_subset hV₂o (htop_x2 ▸ hx₂V₂)
      let θ : TopologicalSpace.FirstUncountableOrdinal := Order.succ (max α₀ δ)
      obtain ⟨μ, hμS', hμ_ge⟩ := hS'_cof (max γ_witness (max γ θ))
      have hμ_ge_wit : γ_witness ≤ μ := le_trans (le_max_left _ _) hμ_ge
      have hγ_le_μ : γ ≤ μ := le_trans (le_trans (le_max_left γ θ) (le_max_right _ _)) hμ_ge
      have hθ_le_μ : θ ≤ μ := le_trans (le_trans (le_max_right γ θ) (le_max_right _ _)) hμ_ge
      have hδ_lt_θ : δ < θ := lt_of_le_of_lt (le_max_right α₀ δ) (Order.lt_succ _)
      have hα₀_lt_θ : α₀ < θ := lt_of_le_of_lt (le_max_left α₀ δ) (Order.lt_succ _)
      let q : XuanSongExample := ⟨(inclIic γ, inclIic θ), Or.inl θ.2⟩
      have hθ_gt : inclIic δ < inclIic θ := Subtype.coe_lt_coe.mp (Subtype.coe_lt_coe.mpr hδ_lt_θ)
      have hqU : q ∈ U := by
        rw [← hUW]
        exact hVsub ⟨hincl.symm ▸ hx₁V₁, hδ_sub (mem_Ioi.mpr hθ_gt)⟩
      have hq_St1 : q ∈ Topology.coverStar (⋃ n, A n) 𝒰 :=
        hS'_tail_in_St1 μ hμS' hμ_ge_wit
          ⟨Subtype.coe_lt_coe.mpr hle, Subtype.coe_le_coe.mpr hγ_le_μ,
            Subtype.coe_lt_coe.mpr hα₀_lt_θ, Subtype.coe_le_coe.mpr hθ_le_μ⟩
      exact Topology.mem_coverStar_iff.mpr ⟨U, hU𝒰, hxU, q, hqU, hq_St1⟩

end FodorDisproofClaim1

end Papers.arxiv_2312_01626
