module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zanyar A. Ameen, Baravan A. Asaad, and Ramadhan A Mohammed, "Methods of generating soft topologies
and soft separation axioms", arXiv:2302.05691, https://arxiv.org/abs/2302.05691. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2302_05691/README.md. -/

public import PaperLib.Topology.SoftTopology.Basic
public import PaperLib.Topology.SoftTopology.Generation
public import PaperLib.Topology.SoftTopology.Separation

/-!
# Soft Separation Axioms Preservation (Section 5)

This module formalizes the general preservation theorems and structural remarks of Section 5 of
Ameen, Asaad, and Mohammed, *Methods of generating soft topologies and soft separation axioms*
(`arXiv:2302.05691`), connecting separation axioms of parameterized crisp topologies
`τ : E → TopologicalSpace X` with soft separation axioms on `SoftTopologicalSpace.formula1 τ` and
induced crisp topologies `τ.crispTopology e`.

## Main declarations

- `Papers.arxiv_2302_05691.compl_coSingleAt_eq_singleAt_iff`,
  `Papers.arxiv_2302_05691.compl_singleAt_eq_coSingleAt_iff`: complement duality between
  `SoftSet.coSingleAt` and `SoftSet.singleAt`.
- `Papers.arxiv_2302_05691.softT0Space_formula1_of_exists`: soft $T_0$ preservation from a
  single $T_0$ slice `τ e` to `formula1 τ`.
- `Papers.arxiv_2302_05691.softT1Space_formula1_of_exists`: soft $T_1$ preservation from a
  single $T_1$ slice `τ e` to `formula1 τ`.
- `Papers.arxiv_2302_05691.softT2Space_formula1_iff`: equivalence between pointwise $T_2$ across
  all `e : E` and soft $T_2$ of `formula1 τ`.
- `Papers.arxiv_2302_05691.t2Space_crispTopology_of_softT2`: inheritance of crisp $T_2$ by
  `τ.crispTopology e` from soft $T_2$ of `τ`.
- `Papers.arxiv_2302_05691.isSoftClosed_constFormula1_iff_paper`: characterization of soft closed
  sets in `constFormula1 τ` via openness of slicewise complements.
- `Papers.arxiv_2302_05691.regularSpace_of_softRegular_formula1`: inheritance of crisp regularity
  by each `τ e` when `formula1 τ` is soft regular.
- `Papers.arxiv_2302_05691.regularSpace_crispTopology_of_softRegular`: inheritance of crisp
  regularity by `τ.crispTopology e` when `τ` is soft regular.
- `Papers.arxiv_2302_05691.t3Space_crispTopology_of_softT3`: inheritance of crisp $T_3$ by
  `τ.crispTopology e` when `τ` is soft $T_3$.
- `Papers.arxiv_2302_05691.softNormalSpace_formula1_iff`: equivalence between pointwise normality
  across all `e : E` and soft normality of `formula1 τ`.
- `Papers.arxiv_2302_05691.not_softNormalSpace_formula1_of_exists_not_normalSpace`: failure of
  soft normality of `formula1 τ` when a single slice `τ e₀` fails to be normal.

## Source correspondence

- Source file: `main.tex` (Section 5, lines 290–475):
  - Definition `\ref{zset}` (complement duality, line 301):
    `Papers.arxiv_2302_05691.compl_coSingleAt_eq_singleAt_iff`,
    `Papers.arxiv_2302_05691.compl_singleAt_eq_coSingleAt_iff`.
  - Theorem `\ref{thm1}` (lines 304–309):
    `Papers.arxiv_2302_05691.softT0Space_formula1_of_exists`.
  - Theorem `\ref{thm2}` (lines 340–345):
    `Papers.arxiv_2302_05691.softT1Space_formula1_of_exists`.
  - Theorem `\ref{thm3}` (lines 367–374):
    `Papers.arxiv_2302_05691.softT2Space_formula1_iff`.
  - Corollary `\ref{corthm3}` (lines 376–381):
    `Papers.arxiv_2302_05691.t2Space_crispTopology_of_softT2`.
  - Lemma `\ref{closed=softclosed}` (lines 385–387):
    `Papers.arxiv_2302_05691.isSoftClosed_constFormula1_iff_paper`.
  - Theorem `\ref{thm4}` (lines 389–394):
    `Papers.arxiv_2302_05691.regularSpace_of_softRegular_formula1`.
  - Corollary `\ref{corthm4}` (lines 397–402):
    `Papers.arxiv_2302_05691.regularSpace_crispTopology_of_softRegular`.
  - Remark (lines 404–406, citing Min 2011 Remark 3.23 (2')):
    `Papers.arxiv_2302_05691.t3Space_crispTopology_of_softT3`.
  - Theorem `\ref{thm5}` (lines 423–430):
    `Papers.arxiv_2302_05691.softNormalSpace_formula1_iff`.
  - Remark (lines 470–474):
    `Papers.arxiv_2302_05691.not_softNormalSpace_formula1_of_exists_not_normalSpace`.

## Formalization Notes

- In Section 5, the proof of Corollary `\ref{corthm4}` via Lemma `\ref{l1}` and Theorem `\ref{thm4}`
  does not hold in general because soft regularity is not preserved under passing to the associated
  finer soft topology; the corollary statement itself holds and is proved validly via
  Lemma `\ref{te1=te2}` (Min's constant-slice theorem); see
  `Papers/arxiv_2302_05691/Errata.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2302_05691

open SoftTopologicalSpace

open scoped Topology

section SliceDuality

/-- The soft complement of `SoftSet.coSingleAt e G` equals `SoftSet.singleAt e H` if and only if
`Gᶜ = H`. -/
theorem compl_coSingleAt_eq_singleAt_iff {X E : Type*} {e : E} {G H : Set X} :
    (SoftSet.coSingleAt e G)ᶜ = SoftSet.singleAt e H ↔ Gᶜ = H := by
  constructor
  · intro h
    have he := (SoftSet.ext_iff.mp h) e
    rwa [SoftSet.compl_coSingleAt, SoftSet.singleAt_self, SoftSet.singleAt_self] at he
  · intro h
    rw [SoftSet.compl_coSingleAt, h]

/-- The soft complement of `SoftSet.singleAt e H` equals `SoftSet.coSingleAt e G` if and only if
`Hᶜ = G`. -/
theorem compl_singleAt_eq_coSingleAt_iff {X E : Type*} {e : E} {H G : Set X} :
    (SoftSet.singleAt e H)ᶜ = SoftSet.coSingleAt e G ↔ Hᶜ = G := by
  constructor
  · intro h
    have he := (SoftSet.ext_iff.mp h) e
    rwa [SoftSet.compl_singleAt, SoftSet.coSingleAt_self, SoftSet.coSingleAt_self] at he
  · intro h
    rw [SoftSet.compl_singleAt, h]

end SliceDuality

section T0T1T2Preservation

/-- If `τ e` is a $T_0$ topological space for some parameter `e : E`, then `formula1 τ` is soft
$T_0$. -/
theorem softT0Space_formula1_of_exists {X E : Type*} (τ : E → TopologicalSpace X)
    (h : ∃ e : E, @T0Space X (τ e)) : @SoftT0Space X E (formula1 τ) := by
  obtain ⟨e, he⟩ := h
  let _ := formula1 τ
  refine softT0Space_iff.mpr fun x y hxy ↦ ?_
  obtain ⟨U, hUo, hxUyU⟩ := @exists_isOpen_xor_mem X (τ e) he x y hxy
  rcases hxUyU with ⟨hxU, hyU⟩ | ⟨hyU, hxU⟩
  · refine Or.inl ⟨SoftSet.coSingleAt e U, isSoftOpen_formula1_coSingleAt hUo,
      SoftSet.mem_coSingleAt_iff.mpr hxU, fun hy ↦ hyU (SoftSet.mem_coSingleAt_iff.mp hy)⟩
  · refine Or.inr ⟨SoftSet.coSingleAt e U, isSoftOpen_formula1_coSingleAt hUo,
      fun hx ↦ hxU (SoftSet.mem_coSingleAt_iff.mp hx), SoftSet.mem_coSingleAt_iff.mpr hyU⟩

/-- If `τ e` is a $T_1$ topological space for some parameter `e : E`, then `formula1 τ` is soft
$T_1$. -/
theorem softT1Space_formula1_of_exists {X E : Type*} (τ : E → TopologicalSpace X)
    (h : ∃ e : E, @T1Space X (τ e)) : @SoftT1Space X E (formula1 τ) := by
  obtain ⟨e, he⟩ := h
  let _ := formula1 τ
  refine softT1Space_iff.mpr fun x y hxy ↦ ?_
  obtain ⟨U, hUo, hxU, hyU⟩ := (@t1Space_iff_exists_open X (τ e)).mp he hxy
  obtain ⟨V, hVo, hyV, hxV⟩ := (@t1Space_iff_exists_open X (τ e)).mp he hxy.symm
  refine ⟨⟨SoftSet.coSingleAt e U, isSoftOpen_formula1_coSingleAt hUo,
      SoftSet.mem_coSingleAt_iff.mpr hxU, fun hy ↦ hyU (SoftSet.mem_coSingleAt_iff.mp hy)⟩,
    ⟨SoftSet.coSingleAt e V, isSoftOpen_formula1_coSingleAt hVo,
      fun hx ↦ hxV (SoftSet.mem_coSingleAt_iff.mp hx), SoftSet.mem_coSingleAt_iff.mpr hyV⟩⟩

/-- `formula1 τ` is soft $T_2$ if and only if `τ e` is $T_2$ for every parameter `e : E`. -/
theorem softT2Space_formula1_iff {X E : Type*} (τ : E → TopologicalSpace X) :
    (∀ e : E, @T2Space X (τ e)) ↔ @SoftT2Space X E (formula1 τ) := by
  constructor
  · intro h
    let _ := formula1 τ
    refine softT2Space_iff.mpr fun x y hxy ↦ ?_
    have hsep : ∀ e : E,
        ∃ U V : Set X, IsOpen[τ e] U ∧ IsOpen[τ e] V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V :=
      fun e ↦ @t2_separation X (τ e) (h e) x y hxy
    choose U V hUo hVo hxU hyV hUV using hsep
    refine ⟨⟨U⟩, ⟨V⟩, isSoftOpen_formula1_iff.mpr hUo, isSoftOpen_formula1_iff.mpr hVo,
      SoftSet.mem_iff.mpr hxU, SoftSet.mem_iff.mpr hyV, ?_⟩
    exact SoftSet.ext fun e ↦ Set.disjoint_iff_inter_eq_empty.mp (hUV e)
  · intro h e
    refine (@t2Space_iff X (τ e)).mpr fun x y hxy ↦ ?_
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := @SoftT2Space.softT2 X E (formula1 τ) h x y hxy
    refine ⟨U e, V e, isSoftOpen_formula1_iff.mp hU e, isSoftOpen_formula1_iff.mp hV e,
      SoftSet.mem_iff.mp hxU e, SoftSet.mem_iff.mp hyV e, ?_⟩
    rw [Set.disjoint_iff_inter_eq_empty, ← SoftSet.inter_apply, hUV, SoftSet.empty_apply]

/-- If `τ` is a soft $T_2$ space, then every induced crisp topology `τ.crispTopology e` is
$T_2$. -/
theorem t2Space_crispTopology_of_softT2 {X E : Type*} (τ : SoftTopologicalSpace X E)
    [hτ : @SoftT2Space X E τ] (e : E) : @T2Space X (τ.crispTopology e) := by
  have hsub : τ ⊆ formula1 τ.crispTopology := associated_def τ ▸ subset_associated τ
  have hT2 : @SoftT2Space X E (formula1 τ.crispTopology) := @SoftT2Space.mono X E τ _ hsub hτ
  exact (softT2Space_formula1_iff τ.crispTopology).mpr hT2 e

end T0T1T2Preservation

section RegularAndT3Preservation

/-- A soft set `F` is soft closed in `constFormula1 τ` if and only if `(F e)ᶜ` is `τ`-open for
every parameter `e : E`. -/
theorem isSoftClosed_constFormula1_iff_paper {X E : Type*} (τ : TopologicalSpace X)
    (F : SoftSet X E) :
    @IsSoftClosed X E (constFormula1 τ) F ↔ ∀ e : E, IsOpen[τ] (F e)ᶜ := by
  rw [@isSoftClosed_def _ _ (constFormula1 τ) F, isSoftOpen_constFormula1_iff]
  exact forall_congr' fun e ↦ by rw [SoftSet.compl_apply]

/-- If `formula1 τ` is soft regular, then `τ e` is a regular topological space for every
parameter `e : E`. -/
theorem regularSpace_of_softRegular_formula1 {X E : Type*} (τ : E → TopologicalSpace X)
    (h : @SoftRegularSpace X E (formula1 τ)) (e : E) : @RegularSpace X (τ e) := by
  have hconst : formula1 τ = constFormula1 (τ e) := by
    rw [constFormula1_def]
    congr 1
    funext e'
    calc
      τ e' = (formula1 τ).crispTopology e' := (crispTopology_formula1 τ e').symm
      _ = (formula1 τ).crispTopology e := @crispTopology_eq_of_softRegular X E (formula1 τ) h e' e
      _ = τ e := crispTopology_formula1 τ e
  let _ := τ e
  refine ⟨fun {s a} hs ha ↦ ?_⟩
  have hFs : @IsSoftClosed X E (formula1 τ) (SoftSet.const s) := by
    rw [hconst, isSoftClosed_constFormula1_iff_paper]
    intro _
    rw [SoftSet.const_apply]
    exact hs.isOpen_compl
  have haF : a ∉ (SoftSet.const s : SoftSet X E) := fun hmem ↦ ha (SoftSet.mem_iff.mp hmem e)
  obtain ⟨U, V, hU, hV, haU, hsV, hUV⟩ :=
    @SoftRegularSpace.softRegular X E (formula1 τ) h _ _ hFs haF
  have hUo : IsOpen (U e) := isSoftOpen_formula1_iff.mp hU e
  have hVo : IsOpen (V e) := isSoftOpen_formula1_iff.mp hV e
  refine Filter.disjoint_iff.mpr ⟨V e, hVo.mem_nhdsSet.mpr (hsV e),
    U e, hUo.mem_nhds (SoftSet.mem_iff.mp haU e), ?_⟩
  rw [Set.disjoint_iff_inter_eq_empty, Set.inter_comm, ← SoftSet.inter_apply, hUV,
    SoftSet.empty_apply]

/-- If `τ` is a soft regular space, then every induced crisp topology `τ.crispTopology e` is
regular. -/
theorem regularSpace_crispTopology_of_softRegular {X E : Type*} (τ : SoftTopologicalSpace X E)
    [hτ : @SoftRegularSpace X E τ] (e : E) : @RegularSpace X (τ.crispTopology e) :=
  @regularSpace_crispTopology X E τ hτ e

/-- If `τ` is a soft $T_3$ space, then every induced crisp topology `τ.crispTopology e` is
$T_3$. -/
theorem t3Space_crispTopology_of_softT3 {X E : Type*} (τ : SoftTopologicalSpace X E)
    [hτ : @SoftT3Space X E τ] (e : E) : @T3Space X (τ.crispTopology e) :=
  @t3Space_crispTopology X E τ hτ e

end RegularAndT3Preservation

section NormalPreservation

/-- `formula1 τ` is soft normal if and only if `τ e` is a normal topological space for every
parameter `e : E`. -/
theorem softNormalSpace_formula1_iff {X E : Type*} (τ : E → TopologicalSpace X) :
    (∀ e : E, @NormalSpace X (τ e)) ↔ @SoftNormalSpace X E (formula1 τ) := by
  constructor
  · intro h
    let _ := formula1 τ
    refine softNormalSpace_iff.mpr fun F D hF hD hFD ↦ ?_
    have hFe := isSoftClosed_formula1_iff.mp hF
    have hDe := isSoftClosed_formula1_iff.mp hD
    have hsep : ∀ e : E, ∃ U V : Set X,
        IsOpen[τ e] U ∧ IsOpen[τ e] V ∧ F e ⊆ U ∧ D e ⊆ V ∧ Disjoint U V := by
      intro e
      let _ := τ e
      refine @normal_separation X (τ e) (h e) (F e) (D e) (hFe e) (hDe e) ?_
      rw [Set.disjoint_iff_inter_eq_empty, ← SoftSet.inter_apply, hFD, SoftSet.empty_apply]
    choose U V hUo hVo hFU hDV hUV using hsep
    refine ⟨⟨U⟩, ⟨V⟩, isSoftOpen_formula1_iff.mpr hUo, isSoftOpen_formula1_iff.mpr hVo,
      fun e ↦ hFU e, fun e ↦ hDV e, ?_⟩
    exact SoftSet.ext fun e ↦ Set.disjoint_iff_inter_eq_empty.mp (hUV e)
  · intro h e
    let _ := τ e
    refine ⟨fun C D hC hD hCD ↦ ?_⟩
    have hFC : @IsSoftClosed X E (formula1 τ) (SoftSet.singleAt e C) :=
      isSoftClosed_formula1_singleAt hC
    have hFD : @IsSoftClosed X E (formula1 τ) (SoftSet.coSingleAt e D) :=
      isSoftClosed_formula1_coSingleAt hD
    have hFCD : SoftSet.singleAt e C ∩ SoftSet.coSingleAt e D = ∅ :=
      SoftSet.singleAt_inter_coSingleAt_eq_empty (Set.disjoint_iff_inter_eq_empty.mp hCD)
    obtain ⟨U, V, hU, hV, hCU, hDV, hUV⟩ :=
      @SoftNormalSpace.softNormal X E (formula1 τ) h _ _ hFC hFD hFCD
    refine ⟨U e, V e, isSoftOpen_formula1_iff.mp hU e, isSoftOpen_formula1_iff.mp hV e,
      ?_, ?_, ?_⟩
    · exact SoftSet.singleAt_self e C ▸ hCU e
    · exact SoftSet.coSingleAt_self e D ▸ hDV e
    · rw [Set.disjoint_iff_inter_eq_empty, ← SoftSet.inter_apply, hUV, SoftSet.empty_apply]

/-- If `τ e₀` fails to be normal at some parameter `e₀ : E`, then `formula1 τ` is not soft
normal. -/
theorem not_softNormalSpace_formula1_of_exists_not_normalSpace {X E : Type*}
    (τ : E → TopologicalSpace X) {e₀ : E} (h : ¬ @NormalSpace X (τ e₀)) :
    ¬ @SoftNormalSpace X E (formula1 τ) := by
  intro hsoft
  apply h
  let _ := τ e₀
  refine ⟨fun A B hA hB hAB ↦ ?_⟩
  have hFA : @IsSoftClosed X E (formula1 τ) (SoftSet.singleAt e₀ A) :=
    isSoftClosed_formula1_singleAt hA
  have hFB : @IsSoftClosed X E (formula1 τ) (SoftSet.coSingleAt e₀ B) :=
    isSoftClosed_formula1_coSingleAt hB
  have hFAB : SoftSet.singleAt e₀ A ∩ SoftSet.coSingleAt e₀ B = ∅ :=
    SoftSet.singleAt_inter_coSingleAt_eq_empty (Set.disjoint_iff_inter_eq_empty.mp hAB)
  obtain ⟨G, H, hG, hH, hAG, hBH, hGH⟩ :=
    @SoftNormalSpace.softNormal X E (formula1 τ) hsoft _ _ hFA hFB hFAB
  refine ⟨G e₀, H e₀, isSoftOpen_formula1_iff.mp hG e₀, isSoftOpen_formula1_iff.mp hH e₀,
    ?_, ?_, ?_⟩
  · exact SoftSet.singleAt_self e₀ A ▸ hAG e₀
  · exact SoftSet.coSingleAt_self e₀ B ▸ hBH e₀
  · rw [Set.disjoint_iff_inter_eq_empty, ← SoftSet.inter_apply, hGH, SoftSet.empty_apply]

end NormalPreservation

end Papers.arxiv_2302_05691
