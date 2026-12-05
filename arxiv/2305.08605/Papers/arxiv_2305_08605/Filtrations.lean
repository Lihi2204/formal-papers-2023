module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Kirill
Kopnev, "The Finite Model Property of Some Non-normal Modal Logics with the Transitivity Axiom",
arXiv:2305.08605 (arXiv:2305.08605v1), https://arxiv.org/abs/2305.08605. Original paper copyright
(c) 2023 Kirill Kopnev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2305_08605.Completeness

/-!
# Transitive Neighborhood Filtrations and Finite Model Property (`arXiv:2305.08605`)

Formalization of Section 5 of Kirill Kopnev, *The Finite Model Property of Some Non-normal Modal
Logics with the Transitivity Axiom* (`main.tex`,
`arXiv:2305.08605v1`):

- **Box-image closure and transitive filtration (`def:closure`, `def:trans.fil`)**: the closure
  operator `Papers.«arxiv-2305.08605».boxImageClosure` ($\widehat{\bm{\Box}}$) sending $X$ to $X$
  iff $X = \bm{\Box} Y$ for some $Y$ (and $\varnothing$ otherwise), and the transitive filtration
  `Papers.«arxiv-2305.08605».transFiltration` ($\bm{\Box}_f^T X = \bm{\Box}_f^- X \cup
  \widehat{\bm{\Box}_f^-} X$).
- **Preservation of filtration and transitivity**:
  `Papers.«arxiv-2305.08605».isFiltration_transFiltration`,
  `Papers.«arxiv-2305.08605».isTransitive_transFiltration`,
  `Papers.«arxiv-2305.08605».isFiltration_supplement_transFiltration`,
  `Papers.«arxiv-2305.08605».isReflexive_transFiltration`, and
  `Papers.«arxiv-2305.08605».isFiltration_rmClosure_transFiltration`, proved in full generality for
  every subformula-closed set $\Sigma$.
- **Finite model property (`theo:main`, `coro:varfree`)**: FMP for $\mathrm{E4}$, $\mathrm{S04}$,
  and $\mathrm{EMC4}$, and filtration admissibility and FMP for every extension $L + \psi$ by a
  variable-free modal formula $\psi$ (for any $L \in \{\mathrm{E4}, \mathrm{S04}, \mathrm{EMC4}\}$).

## Main declarations

- `Papers.«arxiv-2305.08605».boxImageClosure`: closure $\widehat{\bm{\Box}}$ of a frame's
  necessity map.
- `Papers.«arxiv-2305.08605».transFiltration`: transitive filtration $F_f^T$ of a model through
  $\Sigma$.
- `Papers.«arxiv-2305.08605».isFiltration_transFiltration`: $F_f^T$ is a filtration when $F$ is
  transitive.
- `Papers.«arxiv-2305.08605».isTransitive_transFiltration`: $F_f^T$ is transitive when $F$ is
  transitive.
- `Papers.«arxiv-2305.08605».isFiltration_supplement_transFiltration`: $(F_f^T)^{\#}$ is a
  filtration when $F$ is monotonic and transitive.
- `Papers.«arxiv-2305.08605».isReflexive_transFiltration`: $F_f^T$ is reflexive when $F$ is
  reflexive.
- `Papers.«arxiv-2305.08605».isFiltration_rmClosure_transFiltration`: $(F_f^T)^{\bullet}$ is a
  filtration when $F$ is transitive, monotonic, and regular.
- `Papers.«arxiv-2305.08605».hasFMP_logicE4`, `Papers.«arxiv-2305.08605».hasFMP_logicS04`,
  `Papers.«arxiv-2305.08605».hasFMP_logicEMC4`: FMP for $\mathrm{E4}$, $\mathrm{S04}$, and
  $\mathrm{EMC4}$.
- `Papers.«arxiv-2305.08605».admitsFiltration_add_varFree_logicE4`,
  `Papers.«arxiv-2305.08605».admitsFiltration_add_varFree_logicS04`,
  `Papers.«arxiv-2305.08605».admitsFiltration_add_varFree_logicEMC4`: filtration admissibility
  for $L + \psi$ ($\psi$ variable-free).
- `Papers.«arxiv-2305.08605».hasFMP_add_varFree_logicE4`,
  `Papers.«arxiv-2305.08605».hasFMP_add_varFree_logicS04`,
  `Papers.«arxiv-2305.08605».hasFMP_add_varFree_logicEMC4`: FMP for $L + \psi$ ($\psi$
  variable-free).

## Source correspondence

- `main.tex` (Section 5, `lines 435–718`):
  - `def:fil`, `theo` (`lines 439–469`), `lemma:tech1`, `def:min.fil`, `prop` (`lines 473–510`):
    `PaperLib.Logic.NeighborhoodModal.Filtration`.
  - `def:closure` (`\label{def:closure}`, `lines 514–524`):
    `Papers.«arxiv-2305.08605».boxImageClosure`.
  - `def:trans.fil` (`\label{def:trans.fil}`, `lines 528–534`):
    `Papers.«arxiv-2305.08605».transFiltration`.
  - `lem:tech` (`\label{lem:tech}`, `lines 540–546`):
    `NeighborhoodFrame.IsFiltration.filtrationImage_box_eq_of_eq`.
  - Transitive filtration (`lines 548–558`):
    `Papers.«arxiv-2305.08605».isFiltration_transFiltration`.
  - Transitivity (`lines 562–588`): `Papers.«arxiv-2305.08605».isTransitive_transFiltration`.
  - Supplemented filtration (`lines 592–607`):
    `Papers.«arxiv-2305.08605».isFiltration_supplement_transFiltration`.
  - Reflexivity (`lines 611–619`): `Papers.«arxiv-2305.08605».isReflexive_transFiltration`.
  - Intersection/rm-closure (`lines 638–681`): `PaperLib.Logic.NeighborhoodModal.Defs`.
  - RM-closed filtration (`lines 683–701`):
    `Papers.«arxiv-2305.08605».isFiltration_rmClosure_transFiltration`.
  - Main Theorem (`\label{theo:main}`, `lines 705–709`): `Papers.«arxiv-2305.08605».hasFMP_logicE4`,
    `Papers.«arxiv-2305.08605».hasFMP_logicS04`, `Papers.«arxiv-2305.08605».hasFMP_logicEMC4`.
  - Variable-free Corollary (`lines 713–717`):
    `Papers.«arxiv-2305.08605».admitsFiltration_add_varFree_logicE4`,
    `Papers.«arxiv-2305.08605».admitsFiltration_add_varFree_logicS04`,
    `Papers.«arxiv-2305.08605».admitsFiltration_add_varFree_logicEMC4`,
    `Papers.«arxiv-2305.08605».hasFMP_add_varFree_logicE4`,
    `Papers.«arxiv-2305.08605».hasFMP_add_varFree_logicS04`,
    `Papers.«arxiv-2305.08605».hasFMP_add_varFree_logicEMC4`.
-/

public section

universe u w

namespace Papers.arxiv_2305_08605

open ModalLogic NeighborhoodFrame

variable {K : Type u} {W : Type w}

/-- The closure operator $\widehat{\bm{\Box}}$ on a neighborhood frame `F = (W, \bm{\Box})`:
$\widehat{\bm{\Box}} X = X$ if $X = \bm{\Box} Y$ for some $Y \subseteq W$, and $\varnothing$
otherwise. -/
noncomputable def boxImageClosure (F : NeighborhoodFrame W) : NeighborhoodFrame W where
  box X := by
    classical
    exact if ∃ Y : Set W, F.box Y = X then X else ∅

/-- Definitional expansion of `Papers.«arxiv-2305.08605».boxImageClosure`. -/
lemma boxImageClosure_def (F : NeighborhoodFrame W) :
    boxImageClosure F = ⟨fun X ↦
      have := Classical.dec (∃ Y : Set W, F.box Y = X)
      if ∃ Y : Set W, F.box Y = X then X else ∅⟩ := by
  classical
  rfl

/-- Membership characterization for `(boxImageClosure F).box`. -/
@[simp, grind =] theorem mem_boxImageClosure_box_iff {F : NeighborhoodFrame W} {X : Set W}
    {w : W} :
    w ∈ (boxImageClosure F).box X ↔ w ∈ X ∧ ∃ Y : Set W, F.box Y = X := by
  classical
  by_cases h : ∃ Y : Set W, F.box Y = X
  · have hdef : (boxImageClosure F).box X = X := by simp [boxImageClosure, h]
    rw [hdef]
    exact ⟨fun hw ↦ ⟨hw, h⟩, fun ⟨hw, _⟩ ↦ hw⟩
  · have hdef : (boxImageClosure F).box X = ∅ := by simp [boxImageClosure, h]
    rw [hdef]
    exact ⟨fun hw ↦ False.elim hw, fun ⟨_, hex⟩ ↦ False.elim (h hex)⟩

/-- Whenever `X = F.box Y`, `(boxImageClosure F).box X = X`. -/
theorem boxImageClosure_box_eq_self {F : NeighborhoodFrame W} {X Y : Set W} (h : F.box Y = X) :
    (boxImageClosure F).box X = X := by
  ext w; simp only [mem_boxImageClosure_box_iff, and_iff_left_iff_imp]; intro _; exact ⟨Y, h⟩

/-- The transitive filtration $F^T_f = (W_f, \bm{\Box}^T_f)$ of a neighborhood model `(F, V)`
through `S`: $\bm{\Box}^T_f X = \bm{\Box}^-_f X \cup \widehat{\bm{\Box}^-_f} X$. -/
noncomputable def transFiltration (F : NeighborhoodFrame W) (V : K → Set W)
    (S : Set (ModalFormula K)) : NeighborhoodFrame (F.FiltrationQuotient V S) where
  box X := (F.minFiltration V S).box X ∪ (boxImageClosure (F.minFiltration V S)).box X

/-- Definitional expansion of `Papers.«arxiv-2305.08605».transFiltration`. -/
lemma transFiltration_def (F : NeighborhoodFrame W) (V : K → Set W)
    (S : Set (ModalFormula K)) :
    transFiltration F V S =
      ⟨fun X ↦ (F.minFiltration V S).box X ∪
        (boxImageClosure (F.minFiltration V S)).box X⟩ := by rfl

/-- Membership characterization for `(transFiltration F V S).box`. -/
@[simp, grind =] theorem mem_transFiltration_box_iff {F : NeighborhoodFrame W} {V : K → Set W}
    {S : Set (ModalFormula K)} {X : Set (F.FiltrationQuotient V S)}
    {q : F.FiltrationQuotient V S} :
    q ∈ (transFiltration F V S).box X ↔
      q ∈ (F.minFiltration V S).box X ∨ q ∈ (boxImageClosure (F.minFiltration V S)).box X :=
  Iff.rfl

/-- `(F.minFiltration V S).box X ⊆ (transFiltration F V S).box X` for every `X`. -/
theorem minFiltration_box_subset_transFiltration_box (F : NeighborhoodFrame W) (V : K → Set W)
    (S : Set (ModalFormula K)) (X : Set (F.FiltrationQuotient V S)) :
    (F.minFiltration V S).box X ⊆ (transFiltration F V S).box X := Set.subset_union_left

/-- Complement saturation helper for formulas in `S`:
`w ∈ F.filtrationImage V S (φ.nbhdTruthSet F V)ᶜ ↔ F.filtrationProj V S w ∉ ...` equivalently
`F.filtrationProj V S w ∈ F.filtrationImage V S (φ.nbhdTruthSet F V)ᶜ ↔ w ∈ (φ.nbhdTruthSet F V)ᶜ`.
-/
private lemma filtrationProj_mem_filtrationImage_compl_iff {F : NeighborhoodFrame W} {V : K → Set W}
    {S : Set (ModalFormula K)} {φ : ModalFormula K} (hφ : φ ∈ S) (w : W) :
    F.filtrationProj V S w ∈ F.filtrationImage V S (φ.nbhdTruthSet F V)ᶜ ↔
      w ∈ (φ.nbhdTruthSet F V)ᶜ := by
  constructor
  · rintro ⟨v, hv, hqv⟩ hw
    exact hv (((filtrationProj_eq_iff.mp hqv) φ hφ).mpr hw)
  · intro hw
    exact ⟨w, hw, rfl⟩

/-- When `(F, V)` is transitive and `S` is subformula-closed, the transitive filtration
`transFiltration F V S` is a filtration of `(F, V)` through `S`. -/
theorem isFiltration_transFiltration {F : NeighborhoodFrame W} (htrans : F.IsTransitive)
    (V : K → Set W) {S : Set (ModalFormula K)} (hS : ModalFormula.IsSubformulaClosed S) :
    F.IsFiltration V S (transFiltration F V S) := by
  refine ⟨fun φ hφ_box ↦ ?_, fun φ hφ_dia ↦ ?_⟩
  · apply Set.Subset.antisymm
    · intro q hq
      rcases mem_transFiltration_box_iff.mp hq with hmin | hclo
      · exact ((isFiltration_minFiltration hS).1 φ hφ_box) ▸ hmin
      · rcases mem_boxImageClosure_box_iff.mp hclo with ⟨hq_mem, Y, hY⟩
        have hq₀ : q ∈ (F.minFiltration V S).box Y := by rw [hY]; exact hq_mem
        rcases (mem_minFiltration_box_iff hS).mp hq₀ with
          ⟨ψ, hψ_box, rfl, _⟩ | ⟨ψ, hψ_dia, rfl, _⟩
        · rw [minFiltration_box_truthSet hS hψ_box] at hY
          have hq_boxψ : q ∈ F.filtrationImage V S (F.box (ψ.nbhdTruthSet F V)) := hY ▸ hq_mem
          rcases hq_boxψ with ⟨w, hw_boxψ, rfl⟩
          have hw_box2ψ : w ∈ F.box (F.box (ψ.nbhdTruthSet F V)) := htrans _ hw_boxψ
          have hbox_eq : F.filtrationImage V S (φ.box.nbhdTruthSet F V) =
              F.filtrationImage V S (ψ.box.box.nbhdTruthSet F V) :=
            (isFiltration_minFiltration hS).filtrationImage_box_eq_of_eq (hS.of_box hφ_box) hψ_box
              (by rw [minFiltration_box_truthSet hS hψ_box]; exact hY.symm)
          change F.filtrationProj V S w ∈ F.filtrationImage V S (φ.box.nbhdTruthSet F V)
          rw [hbox_eq]
          exact ⟨w, hw_box2ψ, rfl⟩
        · rw [minFiltration_box_compl_truthSet hS hψ_dia] at hY
          have hq_boxψ : q ∈ F.filtrationImage V S (F.box (ψ.nbhdTruthSet F V)ᶜ) := hY ▸ hq_mem
          rcases hq_boxψ with ⟨w, hw_boxψ, rfl⟩
          have hw_box2ψ : w ∈ F.box (F.box (ψ.nbhdTruthSet F V)ᶜ) := htrans _ hw_boxψ
          have htruth : φ.nbhdTruthSet F V = F.box (ψ.nbhdTruthSet F V)ᶜ := by
            ext u
            rw [← filtrationProj_mem_filtrationImage_truthSet_iff (hS.of_box hφ_box) u, ← hY]
            have h := filtrationProj_mem_filtrationImage_compl_iff (F := F) (V := V) hψ_dia u
            simpa [ModalFormula.nbhdTruthSet_dia] using h
          rw [htruth]
          exact ⟨w, hw_box2ψ, rfl⟩
    · intro q hq
      exact Or.inl (((isFiltration_minFiltration hS).1 φ hφ_box).symm ▸ hq)
  · apply Set.Subset.antisymm
    · intro q hq
      rcases mem_transFiltration_box_iff.mp hq with hmin | hclo
      · exact ((isFiltration_minFiltration hS).2 φ hφ_dia) ▸ hmin
      · rcases mem_boxImageClosure_box_iff.mp hclo with ⟨hq_mem, Y, hY⟩
        have hq₀ : q ∈ (F.minFiltration V S).box Y := by rw [hY]; exact hq_mem
        rcases (mem_minFiltration_box_iff hS).mp hq₀ with
          ⟨ψ, hψ_box, rfl, _⟩ | ⟨ψ, hψ_dia, rfl, _⟩
        · rw [minFiltration_box_truthSet hS hψ_box] at hY
          have hq_boxψ : q ∈ F.filtrationImage V S (F.box (ψ.nbhdTruthSet F V)) := hY ▸ hq_mem
          rcases hq_boxψ with ⟨w, hw_boxψ, rfl⟩
          have hw_box2ψ : w ∈ F.box (F.box (ψ.nbhdTruthSet F V)) := htrans _ hw_boxψ
          have htruth : (φ.nbhdTruthSet F V)ᶜ = ψ.box.nbhdTruthSet F V := by
            ext u
            rw [← filtrationProj_mem_filtrationImage_compl_iff (hS.of_dia hφ_dia) u, ← hY,
              ← ModalFormula.nbhdTruthSet_box]
            exact filtrationProj_mem_filtrationImage_truthSet_iff hψ_box u
          rw [htruth]
          exact ⟨w, hw_box2ψ, rfl⟩
        · rw [minFiltration_box_compl_truthSet hS hψ_dia] at hY
          have hq_boxψ : q ∈ F.filtrationImage V S (F.box (ψ.nbhdTruthSet F V)ᶜ) := hY ▸ hq_mem
          rcases hq_boxψ with ⟨w, hw_boxψ, rfl⟩
          have hw_box2ψ : w ∈ F.box (F.box (ψ.nbhdTruthSet F V)ᶜ) := htrans _ hw_boxψ
          have htruth : (φ.nbhdTruthSet F V)ᶜ = F.box (ψ.nbhdTruthSet F V)ᶜ := by
            ext u
            rw [← filtrationProj_mem_filtrationImage_compl_iff (hS.of_dia hφ_dia) u, ← hY]
            have h := filtrationProj_mem_filtrationImage_compl_iff (F := F) (V := V) hψ_dia u
            simpa [ModalFormula.nbhdTruthSet_dia] using h
          rw [htruth]
          exact ⟨w, hw_box2ψ, rfl⟩
    · intro q hq
      exact Or.inl (((isFiltration_minFiltration hS).2 φ hφ_dia).symm ▸ hq)

/-- If `F` is transitive, then its transitive filtration `transFiltration F V S` is transitive.
-/
theorem isTransitive_transFiltration {F : NeighborhoodFrame W} (htrans : F.IsTransitive)
    (V : K → Set W) {S : Set (ModalFormula K)} (hS : ModalFormula.IsSubformulaClosed S) :
    (transFiltration F V S).IsTransitive := by
  intro X q hq
  by_cases hmin : (F.minFiltration V S).box X = ∅
  · rcases mem_transFiltration_box_iff.mp hq with hq_min | hq_clo
    · rw [hmin] at hq_min; exact False.elim hq_min
    · rcases mem_boxImageClosure_box_iff.mp hq_clo with ⟨hqX, Y, hY⟩
      have hTT : (transFiltration F V S).box X = X := by
        ext u
        simp only [mem_transFiltration_box_iff, hmin, Set.mem_empty_iff_false, false_or,
          mem_boxImageClosure_box_iff]
        exact ⟨fun ⟨hu, _⟩ ↦ hu, fun hu ↦ ⟨hu, Y, hY⟩⟩
      rw [hTT]
      exact Or.inr (mem_boxImageClosure_box_iff.mpr ⟨hqX, Y, hY⟩)
  · have heq : (transFiltration F V S).box X = (F.minFiltration V S).box X := by
      apply Set.Subset.antisymm _ (Set.subset_union_left)
      intro u hu
      rcases mem_transFiltration_box_iff.mp hu with hu_min | hu_clo
      · exact hu_min
      · rcases mem_boxImageClosure_box_iff.mp hu_clo with ⟨huX, Y, hY⟩
        have hFil : F.IsFiltration V S (transFiltration F V S) :=
          isFiltration_transFiltration htrans V hS
        obtain ⟨q₁, hq₁⟩ := Set.nonempty_iff_ne_empty.mpr hmin
        rcases (mem_minFiltration_box_iff hS).mp hq₁ with
          ⟨φ, hφ_box, rfl, _⟩ | ⟨φ, hφ_dia, rfl, _⟩
        · have hmem : u ∈ (transFiltration F V S).box
              (F.filtrationImage V S (φ.nbhdTruthSet F V)) := hu
          rw [hFil.1 φ hφ_box] at hmem
          rwa [minFiltration_box_truthSet hS hφ_box]
        · have hmem : u ∈ (transFiltration F V S).box
              (F.filtrationImage V S (φ.nbhdTruthSet F V)ᶜ) := hu
          rw [hFil.2 φ hφ_dia] at hmem
          rwa [minFiltration_box_compl_truthSet hS hφ_dia]
    rw [heq] at hq ⊢
    refine Or.inr (mem_boxImageClosure_box_iff.mpr ⟨hq, X, rfl⟩)

/-- If `(F, V)` is monotonic and transitive, then the supplementation
`(transFiltration F V S)#` is a filtration of `(F, V)` through `S`. -/
theorem isFiltration_supplement_transFiltration {F : NeighborhoodFrame W}
    (hmon : F.IsMonotonic) (htrans : F.IsTransitive) (V : K → Set W)
    {S : Set (ModalFormula K)} (hS : ModalFormula.IsSubformulaClosed S) :
    F.IsFiltration V S (transFiltration F V S).supplement := by
  refine ⟨fun φ hφ_box ↦ ?_, fun φ hφ_dia ↦ ?_⟩
  · have hφ : φ ∈ S := hS.of_box hφ_box
    apply Set.Subset.antisymm
    · intro q hq
      rcases mem_supplement_box_iff.mp hq with ⟨Y, hY_sub, hqY⟩
      rcases mem_transFiltration_box_iff.mp hqY with hmin | hclo
      · rcases (mem_minFiltration_box_iff hS).mp hmin with
          ⟨ψ, hψ_box, rfl, hq_boxψ⟩ | ⟨ψ, hψ_dia, rfl, hq_boxψ⟩
        · have hsub : ψ.nbhdTruthSet F V ⊆ φ.nbhdTruthSet F V :=
            (filtrationImage_truthSet_subset_iff (hS.of_box hψ_box) hφ).mpr hY_sub
          exact Set.image_mono (hmon hsub) hq_boxψ
        · have hsub : (ψ.nbhdTruthSet F V)ᶜ ⊆ φ.nbhdTruthSet F V := by
            intro u hu
            exact (filtrationProj_mem_filtrationImage_truthSet_iff hφ u).mp
              (hY_sub ((filtrationProj_mem_filtrationImage_compl_iff (hS.of_dia hψ_dia) u).mpr hu))
          exact Set.image_mono (hmon hsub) hq_boxψ
      · rcases mem_boxImageClosure_box_iff.mp hclo with ⟨hqY_mem, U, hU⟩
        have hq₀ : q ∈ (F.minFiltration V S).box U := by rw [hU]; exact hqY_mem
        rcases (mem_minFiltration_box_iff hS).mp hq₀ with
          ⟨γ, hγ_box, rfl, _⟩ | ⟨γ, hγ_dia, rfl, _⟩
        · rw [minFiltration_box_truthSet hS hγ_box] at hU
          have hq_boxγ : q ∈ F.filtrationImage V S (F.box (γ.nbhdTruthSet F V)) := hU ▸ hqY_mem
          rcases hq_boxγ with ⟨w, hw_boxγ, rfl⟩
          have hw_box2γ : w ∈ F.box (F.box (γ.nbhdTruthSet F V)) := htrans _ hw_boxγ
          have hsub : γ.box.nbhdTruthSet F V ⊆ φ.nbhdTruthSet F V :=
            (filtrationImage_truthSet_subset_iff hγ_box hφ).mpr (hU.symm ▸ hY_sub)
          exact ⟨w, hmon hsub hw_box2γ, rfl⟩
        · rw [minFiltration_box_compl_truthSet hS hγ_dia] at hU
          have hq_boxγ : q ∈ F.filtrationImage V S (F.box (γ.nbhdTruthSet F V)ᶜ) := hU ▸ hqY_mem
          rcases hq_boxγ with ⟨w, hw_boxγ, rfl⟩
          have hw_box2γ : w ∈ F.box (F.box (γ.nbhdTruthSet F V)ᶜ) := htrans _ hw_boxγ
          have hsub : F.box (γ.nbhdTruthSet F V)ᶜ ⊆ φ.nbhdTruthSet F V := by
            intro u hu
            have hu_img : F.filtrationProj V S u ∈
                F.filtrationImage V S (F.box (γ.nbhdTruthSet F V)ᶜ) := ⟨u, hu, rfl⟩
            exact (filtrationProj_mem_filtrationImage_truthSet_iff hφ u).mp (hY_sub (hU ▸ hu_img))
          exact ⟨w, hmon hsub hw_box2γ, rfl⟩
    · intro q hq
      exact (transFiltration F V S).box_subset_supplement_box _
        ((isFiltration_transFiltration htrans V hS).1 φ hφ_box ▸ hq)
  · have hφ : φ ∈ S := hS.of_dia hφ_dia
    apply Set.Subset.antisymm
    · intro q hq
      rcases mem_supplement_box_iff.mp hq with ⟨Y, hY_sub, hqY⟩
      rcases mem_transFiltration_box_iff.mp hqY with hmin | hclo
      · rcases (mem_minFiltration_box_iff hS).mp hmin with
          ⟨ψ, hψ_box, rfl, hq_boxψ⟩ | ⟨ψ, hψ_dia, rfl, hq_boxψ⟩
        · have hsub : ψ.nbhdTruthSet F V ⊆ (φ.nbhdTruthSet F V)ᶜ := by
            intro u hu
            exact (filtrationProj_mem_filtrationImage_compl_iff hφ u).mp
              (hY_sub ((filtrationProj_mem_filtrationImage_truthSet_iff (hS.of_box hψ_box) u).mpr
                hu))
          exact Set.image_mono (hmon hsub) hq_boxψ
        · have hsub : (ψ.nbhdTruthSet F V)ᶜ ⊆ (φ.nbhdTruthSet F V)ᶜ := by
            intro u hu
            exact (filtrationProj_mem_filtrationImage_compl_iff hφ u).mp
              (hY_sub ((filtrationProj_mem_filtrationImage_compl_iff (hS.of_dia hψ_dia) u).mpr hu))
          exact Set.image_mono (hmon hsub) hq_boxψ
      · rcases mem_boxImageClosure_box_iff.mp hclo with ⟨hqY_mem, U, hU⟩
        have hq₀ : q ∈ (F.minFiltration V S).box U := by rw [hU]; exact hqY_mem
        rcases (mem_minFiltration_box_iff hS).mp hq₀ with
          ⟨γ, hγ_box, rfl, _⟩ | ⟨γ, hγ_dia, rfl, _⟩
        · rw [minFiltration_box_truthSet hS hγ_box] at hU
          have hq_boxγ : q ∈ F.filtrationImage V S (F.box (γ.nbhdTruthSet F V)) := hU ▸ hqY_mem
          rcases hq_boxγ with ⟨w, hw_boxγ, rfl⟩
          have hw_box2γ : w ∈ F.box (F.box (γ.nbhdTruthSet F V)) := htrans _ hw_boxγ
          have hsub : γ.box.nbhdTruthSet F V ⊆ (φ.nbhdTruthSet F V)ᶜ := by
            intro u hu
            exact (filtrationProj_mem_filtrationImage_compl_iff hφ u).mp
              (hY_sub (hU ▸ ⟨u, hu, rfl⟩))
          exact ⟨w, hmon hsub hw_box2γ, rfl⟩
        · rw [minFiltration_box_compl_truthSet hS hγ_dia] at hU
          have hq_boxγ : q ∈ F.filtrationImage V S (F.box (γ.nbhdTruthSet F V)ᶜ) := hU ▸ hqY_mem
          rcases hq_boxγ with ⟨w, hw_boxγ, rfl⟩
          have hw_box2γ : w ∈ F.box (F.box (γ.nbhdTruthSet F V)ᶜ) := htrans _ hw_boxγ
          have hsub : F.box (γ.nbhdTruthSet F V)ᶜ ⊆ (φ.nbhdTruthSet F V)ᶜ := by
            intro u hu
            exact (filtrationProj_mem_filtrationImage_compl_iff hφ u).mp
              (hY_sub (hU ▸ ⟨u, hu, rfl⟩))
          exact ⟨w, hmon hsub hw_box2γ, rfl⟩
    · intro q hq
      exact (transFiltration F V S).box_subset_supplement_box _
        ((isFiltration_transFiltration htrans V hS).2 φ hφ_dia ▸ hq)

/-- If `F` is reflexive, then its transitive filtration `transFiltration F V S` is reflexive. -/
theorem isReflexive_transFiltration {F : NeighborhoodFrame W} (hrefl : F.IsReflexive)
    (V : K → Set W) {S : Set (ModalFormula K)} (hS : ModalFormula.IsSubformulaClosed S) :
    (transFiltration F V S).IsReflexive := by
  intro X q hq
  rcases mem_transFiltration_box_iff.mp hq with hmin | hclo
  · rcases (mem_minFiltration_box_iff hS).mp hmin with
      ⟨φ, _, rfl, hq_boxφ⟩ | ⟨φ, _, rfl, hq_boxφ⟩
    · exact Set.image_mono (hrefl _) hq_boxφ
    · exact Set.image_mono (hrefl _) hq_boxφ
  · exact (mem_boxImageClosure_box_iff.mp hclo).1

/-- If `F` is transitive, monotonic, and regular, then the rm-closure
`(transFiltration F V S)•` is a filtration of `(F, V)` through `S`. -/
theorem isFiltration_rmClosure_transFiltration {F : NeighborhoodFrame W}
    (htrans : F.IsTransitive) (hmon : F.IsMonotonic) (hreg : F.IsRegular)
    (V : K → Set W) {S : Set (ModalFormula K)} (hS : ModalFormula.IsSubformulaClosed S) :
    F.IsFiltration V S (transFiltration F V S).rmClosure := by
  have hrep_gen : ∀ (q : F.FiltrationQuotient V S) (w₀ : W)
      (_ : F.filtrationProj V S w₀ = q) (Ys_i : Set (F.FiltrationQuotient V S)),
      q ∈ (transFiltration F V S).box Ys_i →
      ∃ Z : Set W, (∀ u : W, u ∈ Z → F.filtrationProj V S u ∈ Ys_i) ∧ w₀ ∈ F.box Z := by
    intro q w₀ hw₀ Ys_i hqYi
    subst hw₀
    rcases mem_transFiltration_box_iff.mp hqYi with hmin | hclo
    · rcases (mem_minFiltration_box_iff hS).mp hmin with
        ⟨ψ, hψ_box, rfl, hqψ⟩ | ⟨ψ, hψ_dia, rfl, hqψ⟩
      · have hw₀_boxψ : w₀ ∈ F.box (ψ.nbhdTruthSet F V) :=
          (filtrationProj_mem_filtrationImage_truthSet_iff hψ_box w₀).mp
            (by simpa [ModalFormula.nbhdTruthSet_box] using hqψ)
        exact ⟨ψ.nbhdTruthSet F V, fun u hu ↦ ⟨u, hu, rfl⟩, hw₀_boxψ⟩
      · have hw₀_boxψ : w₀ ∈ F.box (ψ.nbhdTruthSet F V)ᶜ := by
          have := (filtrationProj_mem_filtrationImage_compl_iff hψ_dia w₀).mp
            (by simpa [ModalFormula.nbhdTruthSet_dia] using hqψ)
          simpa using this
        exact ⟨(ψ.nbhdTruthSet F V)ᶜ, fun u hu ↦ ⟨u, hu, rfl⟩, hw₀_boxψ⟩
    · rcases mem_boxImageClosure_box_iff.mp hclo with ⟨hq_mem, U, hU⟩
      have hq₀ : F.filtrationProj V S w₀ ∈ (F.minFiltration V S).box U := by
        rw [hU]; exact hq_mem
      rcases (mem_minFiltration_box_iff hS).mp hq₀ with
        ⟨γ, hγ_box, rfl, _⟩ | ⟨γ, hγ_dia, rfl, _⟩
      · rw [minFiltration_box_truthSet hS hγ_box] at hU
        have hw₀_γbox : w₀ ∈ γ.box.nbhdTruthSet F V :=
          (filtrationProj_mem_filtrationImage_truthSet_iff hγ_box w₀).mp (hU ▸ hq_mem)
        exact ⟨γ.box.nbhdTruthSet F V, fun u hu ↦ hU ▸ ⟨u, hu, rfl⟩,
          htrans (γ.nbhdTruthSet F V) hw₀_γbox⟩
      · rw [minFiltration_box_compl_truthSet hS hγ_dia] at hU
        have hmem_img : F.filtrationProj V S w₀ ∈
            F.filtrationImage V S (F.box (γ.nbhdTruthSet F V)ᶜ) := hU ▸ hq_mem
        have hw₀_γbox : w₀ ∈ F.box (γ.nbhdTruthSet F V)ᶜ := by
          have := (filtrationProj_mem_filtrationImage_compl_iff hγ_dia w₀).mp
            (by simpa [ModalFormula.nbhdTruthSet_dia] using hmem_img)
          simpa using this
        exact ⟨F.box (γ.nbhdTruthSet F V)ᶜ, fun u hu ↦ hU ▸ ⟨u, hu, rfl⟩,
          htrans _ hw₀_γbox⟩
  have hrm_mem : ∀ (T : Set W) (q : F.FiltrationQuotient V S),
      q ∈ (transFiltration F V S).rmClosure.box (F.filtrationImage V S T) →
      (∀ u : W, F.filtrationProj V S u ∈ F.filtrationImage V S T → u ∈ T) →
      q ∈ F.filtrationImage V S (F.box T) := by
    intro T q hq hT
    rcases mem_supplement_box_iff.mp hq with ⟨Y, hY_sub, hqY⟩
    rcases mem_interClosure_box_iff.mp hqY with ⟨n, Ys, hYs, hqYs⟩
    obtain ⟨w₀, rfl⟩ := F.filtrationProj_surjective V S q
    choose Zs hZs_sub hZs_w₀ using fun i : Fin (n + 1) ↦ hrep_gen _ w₀ rfl (Ys i) (hqYs i)
    have hinter_sub : (⋂ i : Fin (n + 1), Zs i) ⊆ T := by
      intro u hu
      have hu_Y : F.filtrationProj V S u ∈ Y := by
        rw [← hYs]
        exact Set.mem_iInter.mpr fun i ↦ hZs_sub i u (Set.mem_iInter.mp hu i)
      exact hT u (hY_sub hu_Y)
    exact ⟨w₀, hmon hinter_sub (hreg.iInter_fin_subset Zs (Set.mem_iInter.mpr hZs_w₀)), rfl⟩
  refine ⟨fun φ hφ_box ↦ ?_, fun φ hφ_dia ↦ ?_⟩
  · apply Set.Subset.antisymm
    · exact fun q hq ↦ hrm_mem _ q hq fun u hu ↦
        (filtrationProj_mem_filtrationImage_truthSet_iff (hS.of_box hφ_box) u).mp hu
    · intro q hq
      exact (transFiltration F V S).box_subset_rmClosure_box _
        ((isFiltration_transFiltration htrans V hS).1 φ hφ_box ▸ hq)
  · apply Set.Subset.antisymm
    · exact fun q hq ↦ hrm_mem _ q hq fun u hu ↦
        (filtrationProj_mem_filtrationImage_compl_iff (hS.of_dia hφ_dia) u).mp hu
    · intro q hq
      exact (transFiltration F V S).box_subset_rmClosure_box _
        ((isFiltration_transFiltration htrans V hS).2 φ hφ_dia ▸ hq)

/-! ### Finite Model Property for E4, S04, EMC4 and Variable-Free Extensions -/

/-- Every logic determined by a frame class `P` preserved by filtration has the FMP. -/
private theorem hasFMP_of_completeness_and_filtration
    {L : Set (ModalFormula ℕ)}
    (P : ∀ (W : Type) [Nonempty W], NeighborhoodFrame W → Prop)
    (hsound : ∀ (W : Type) [Nonempty W] (F : NeighborhoodFrame W), P W F →
      ∀ φ ∈ L, φ.NbhdValidOnFrame F)
    (hcomplete : ∀ φ : ModalFormula ℕ,
      (∀ (W : Type) [Nonempty W] (F : NeighborhoodFrame W), P W F → φ.NbhdValidOnFrame F) →
        φ ∈ L)
    (hfilter : ∀ (W : Type) [Nonempty W] (F : NeighborhoodFrame W) (_ : P W F)
      (V : ℕ → Set W) (S : Set (ModalFormula ℕ)),
      ModalFormula.IsSubformulaClosed S →
      ∃ Ff : NeighborhoodFrame (F.FiltrationQuotient V S),
        P (F.FiltrationQuotient V S) Ff ∧ F.IsFiltration V S Ff) :
    HasFMP L := by
  refine ⟨fun W _ F ↦ Finite W ∧ P W F, fun _ _ _ h ↦ h.1, fun φ ↦ ⟨fun hφ _ _ _ h ↦ ?_,
    fun hfin ↦ ?_⟩⟩
  · exact hsound _ _ h.2 φ hφ
  · refine hcomplete φ fun W _ F hP V w ↦ ?_
    let S : Set (ModalFormula ℕ) := {χ | χ ∈ φ.subformulaList}
    have hS : ModalFormula.IsSubformulaClosed S :=
      ModalFormula.isSubformulaClosed_setOf_mem_subformulaList φ
    have hS_fin : S.Finite := ModalFormula.finite_setOf_mem_subformulaList φ
    rcases hfilter W F hP V S hS with ⟨Ff, hPf, hFil⟩
    let W₀ := F.FiltrationQuotient V S
    have hfin₀ : Finite W₀ := finite_filtrationQuotient_of_finite F V hS_fin
    exact (hFil.satisfies_iff hS φ.self_mem_subformulaList w).mp
      (hfin W₀ Ff ⟨hfin₀, hPf⟩ (F.filtrationVal V S) (F.filtrationProj V S w))

/-- Logic $\mathrm{E4}$ has the finite model property. -/
theorem hasFMP_logicE4 : HasFMP logicE4 := by
  refine hasFMP_of_completeness_and_filtration
    (fun (W : Type) [Nonempty W] (F : NeighborhoodFrame W) ↦ F.IsTransitive)
    (fun _ _ F htrans _ hφ ↦ sound_logicE4 F htrans hφ)
    (fun φ hval ↦ ?_)
    (fun _ _ F htrans V S hS ↦ ⟨transFiltration F V S,
      isTransitive_transFiltration htrans V hS,
      isFiltration_transFiltration htrans V hS⟩)
  have hder : Derives logicE4 ∅ φ := stronglyComplete_logicE4 ∅ φ fun W _ F htrans _ w _ ↦
    hval W F htrans _ w
  exact (derives_empty_iff isClosed_logicE4).mp hder

/-- Logic $\mathrm{S04}$ has the finite model property. -/
theorem hasFMP_logicS04 : HasFMP logicS04 := by
  refine hasFMP_of_completeness_and_filtration
    (fun (W : Type) [Nonempty W] (F : NeighborhoodFrame W) ↦
      F.IsReflexive ∧ F.IsMonotonic ∧ F.IsTransitive)
    (fun _ _ F ⟨hrefl, hmon, htrans⟩ _ hφ ↦ sound_logicS04 F hrefl hmon htrans hφ)
    (fun φ hval ↦ ?_)
    (fun _ _ F ⟨hrefl, hmon, htrans⟩ V S hS ↦
      ⟨(transFiltration F V S).supplement,
        ⟨(isReflexive_transFiltration hrefl V hS).supplement,
         (transFiltration F V S).isMonotonic_supplement,
         (isTransitive_transFiltration htrans V hS).supplement⟩,
        isFiltration_supplement_transFiltration hmon htrans V hS⟩)
  have hder : Derives logicS04 ∅ φ := stronglyComplete_logicS04 ∅ φ fun W _ F hP _ w _ ↦
    hval W F hP _ w
  exact (derives_empty_iff isClosed_logicS04).mp hder

/-- Logic $\mathrm{EMC4}$ has the finite model property. -/
theorem hasFMP_logicEMC4 : HasFMP logicEMC4 := by
  refine hasFMP_of_completeness_and_filtration
    (fun (W : Type) [Nonempty W] (F : NeighborhoodFrame W) ↦
      F.IsMonotonic ∧ F.IsRegular ∧ F.IsTransitive)
    (fun _ _ F ⟨hmon, hreg, htrans⟩ _ hφ ↦ sound_logicEMC4 F hmon hreg htrans hφ)
    (fun φ hval ↦ ?_)
    (fun _ _ F ⟨hmon, hreg, htrans⟩ V S hS ↦
      ⟨(transFiltration F V S).rmClosure,
        ⟨(transFiltration F V S).isMonotonic_rmClosure,
         (transFiltration F V S).isRegular_rmClosure,
         (isTransitive_transFiltration htrans V hS).rmClosure⟩,
        isFiltration_rmClosure_transFiltration htrans hmon hreg V hS⟩)
  have hder : Derives logicEMC4 ∅ φ := stronglyComplete_logicEMC4 ∅ φ fun W _ F hP _ w _ ↦
    hval W F hP _ w
  exact (derives_empty_iff isClosed_logicEMC4).mp hder

private theorem isSubformulaClosed_union {S₁ S₂ : Set (ModalFormula K)}
    (h₁ : ModalFormula.IsSubformulaClosed S₁) (h₂ : ModalFormula.IsSubformulaClosed S₂) :
    ModalFormula.IsSubformulaClosed (S₁ ∪ S₂) := by
  refine ⟨fun φ ψ h ↦ ?_, fun φ ψ h ↦ ?_, fun φ h ↦ ?_, fun φ h ↦ ?_, fun φ h ↦ ?_⟩
  · rcases h with h | h
    · exact ⟨Or.inl (h₁.and_left h), Or.inl (h₁.and_right h)⟩
    · exact ⟨Or.inr (h₂.and_left h), Or.inr (h₂.and_right h)⟩
  · rcases h with h | h
    · exact ⟨Or.inl (h₁.or_left h), Or.inl (h₁.or_right h)⟩
    · exact ⟨Or.inr (h₂.or_left h), Or.inr (h₂.or_right h)⟩
  · exact h.elim (fun h' ↦ Or.inl (h₁.of_neg h')) (fun h' ↦ Or.inr (h₂.of_neg h'))
  · exact h.elim (fun h' ↦ Or.inl (h₁.of_box h')) (fun h' ↦ Or.inr (h₂.of_box h'))
  · exact h.elim (fun h' ↦ Or.inl (h₁.of_dia h')) (fun h' ↦ Or.inr (h₂.of_dia h'))

/-- Validity of a variable-free formula `ψ ∈ S` is preserved from `(F, V)` to any filtration
`Ff` of `(F, V)` through a subformula-closed set `S`. -/
private theorem nbhdValidOnFrame_filtration_of_isVarFree
    {ψ : ModalFormula ℕ} (hψ : ψ.IsVarFree)
    {W : Type*} {F : NeighborhoodFrame W} (hψF : ψ.NbhdValidOnFrame F)
    {V : ℕ → Set W} {S : Set (ModalFormula ℕ)} (hS : ModalFormula.IsSubformulaClosed S)
    (hψS : ψ ∈ S) {Ff : NeighborhoodFrame (F.FiltrationQuotient V S)}
    (hFil : F.IsFiltration V S Ff) :
    ψ.NbhdValidOnFrame Ff := by
  intro V' q
  obtain ⟨u, rfl⟩ := F.filtrationProj_surjective V S q
  rw [ModalFormula.nbhdSatisfies_iff,
    ModalFormula.nbhdTruthSet_eq_of_isVarFree Ff V' (F.filtrationVal V S) hψ]
  change ψ.NbhdSatisfies Ff (F.filtrationVal V S) (F.filtrationProj V S u)
  rw [hFil.satisfies_iff hS hψS u]
  exact hψF V u

/-- Adding any variable-free formula $\psi$ to a canonical and filtrable logic $L$ yields a logic
`add L {ψ}` having the finite model property (covering both consistent and inconsistent extensions).
-/
private theorem hasFMP_add_varFree_of_canonical_and_filtration
    {L : Set (ModalFormula ℕ)}
    (P : ∀ (W : Type) [Nonempty W], NeighborhoodFrame W → Prop)
    (hsound : ∀ (W : Type) [Nonempty W] (F : NeighborhoodFrame W), P W F →
      ∀ φ ∈ L, φ.NbhdValidOnFrame F)
    (hcan_ext : ∀ {L' : Set (ModalFormula ℕ)} (hL' : IsClosed L'), L ⊆ L' →
      (hcons : IsConsistentLogic L') →
      ∃ F : NeighborhoodFrame (MCS L'), IsCanonicalFrame L' F ∧
        (have : Nonempty (MCS L') := nonempty_mcs_of_isConsistentLogic hL' hcons;
          P (MCS L') F))
    (hfilter : ∀ (W : Type) [Nonempty W] (F : NeighborhoodFrame W) (_ : P W F)
      (V : ℕ → Set W) (S : Set (ModalFormula ℕ)),
      ModalFormula.IsSubformulaClosed S →
      ∃ Ff : NeighborhoodFrame (F.FiltrationQuotient V S),
        P (F.FiltrationQuotient V S) Ff ∧ F.IsFiltration V S Ff)
    {ψ : ModalFormula ℕ} (hψ : ψ.IsVarFree) :
    HasFMP (add L {ψ}) := by
  let L' := add L {ψ}
  have hL' : IsClosed L' := isClosed_add L {ψ}
  by_cases hcons : IsConsistentLogic L'
  · refine ⟨fun W _ F ↦ Finite W ∧ P W F ∧ ψ.NbhdValidOnFrame F, fun _ _ _ h ↦ h.1, fun φ ↦ ?_⟩
    constructor
    · intro hφ W _ F ⟨_, hPF, hψF⟩
      refine nbhdValidOnFrame_of_mem_ofAxioms (F := F) ?_ hφ
      rintro χ (hχL | rfl)
      · exact hsound W F hPF χ hχL
      · exact hψF
    · intro hfin
      have hψ_mem : ψ ∈ L' := subset_add_right L {ψ} rfl
      have : Nonempty (MCS L') := nonempty_mcs_of_isConsistentLogic hL' hcons
      rcases hcan_ext hL' (subset_add_left L {ψ}) hcons with ⟨Fcan, hFcan, hPFcan⟩
      have hψ_can : ψ.NbhdValidOnFrame Fcan := by
        intro V w
        rw [ModalFormula.nbhdSatisfies_iff,
          ModalFormula.nbhdTruthSet_eq_of_isVarFree Fcan V (canonicalVal L') hψ,
          truthLemma hL' hFcan ψ, proofSet_def]
        exact w.2.mem_of_mem_logic hL' hψ_mem
      have hsc : IsStronglyComplete L'
          (fun (W : Type) [Nonempty W] (F : NeighborhoodFrame W) ↦ P W F ∧ ψ.NbhdValidOnFrame F) :=
        isStronglyComplete_of_canonical_mem hL' hcons Fcan hFcan ⟨hPFcan, hψ_can⟩
      refine (derives_empty_iff hL').mp (hsc ∅ φ fun W _ F ⟨hPF, hψF⟩ V w _ ↦ ?_)
      let S : Set (ModalFormula ℕ) :=
        {χ | χ ∈ φ.subformulaList} ∪ {χ | χ ∈ ψ.subformulaList}
      have hS : ModalFormula.IsSubformulaClosed S := isSubformulaClosed_union
        (ModalFormula.isSubformulaClosed_setOf_mem_subformulaList φ)
        (ModalFormula.isSubformulaClosed_setOf_mem_subformulaList ψ)
      have hS_fin : S.Finite := (ModalFormula.finite_setOf_mem_subformulaList φ).union
        (ModalFormula.finite_setOf_mem_subformulaList ψ)
      rcases hfilter W F hPF V S hS with ⟨Ff, hPf, hFil⟩
      have hψ_Ff : ψ.NbhdValidOnFrame Ff :=
        nbhdValidOnFrame_filtration_of_isVarFree hψ hψF hS
          (Or.inr ψ.self_mem_subformulaList) hFil
      let W₀ := F.FiltrationQuotient V S
      have hfin₀ : Finite W₀ := finite_filtrationQuotient_of_finite F V hS_fin
      exact (hFil.satisfies_iff hS (Or.inl φ.self_mem_subformulaList) w).mp
        (hfin W₀ Ff ⟨hfin₀, hPf, hψ_Ff⟩ (F.filtrationVal V S) (F.filtrationProj V S w))
  · refine ⟨fun _ _ _ ↦ False, fun _ _ _ h ↦ False.elim h, fun φ ↦ ⟨fun _ _ _ _ h ↦ False.elim h,
      fun _ ↦ ?_⟩⟩
    have hbot : ModalFormula.bot ∈ L' := by
      rw [isConsistentLogic_def, not_not] at hcons
      exact hcons
    exact hL'.mp (hL'.taut fun _ _ ↦ rfl) hbot

/-- For every variable-free formula $\psi$, $\mathrm{E4} + \psi$ admits filtration through any
subformula-closed set containing $\psi$. -/
theorem admitsFiltration_add_varFree_logicE4 {ψ : ModalFormula ℕ} (hψ : ψ.IsVarFree)
    {W : Type*} (F : NeighborhoodFrame W) (htrans : F.IsTransitive)
    (hψF : ψ.NbhdValidOnFrame F) (V : ℕ → Set W) {S : Set (ModalFormula ℕ)}
    (hS : ModalFormula.IsSubformulaClosed S) (hψS : ψ ∈ S) :
    ∃ Ff : NeighborhoodFrame (F.FiltrationQuotient V S),
      Ff.IsTransitive ∧ F.IsFiltration V S Ff ∧ ψ.NbhdValidOnFrame Ff :=
  have hFil := isFiltration_transFiltration htrans V hS
  ⟨transFiltration F V S, isTransitive_transFiltration htrans V hS, hFil,
    nbhdValidOnFrame_filtration_of_isVarFree hψ hψF hS hψS hFil⟩

/-- For every variable-free formula $\psi$, $\mathrm{S04} + \psi$ admits filtration through any
subformula-closed set containing $\psi$. -/
theorem admitsFiltration_add_varFree_logicS04 {ψ : ModalFormula ℕ} (hψ : ψ.IsVarFree)
    {W : Type*} (F : NeighborhoodFrame W)
    (hF : F.IsReflexive ∧ F.IsMonotonic ∧ F.IsTransitive)
    (hψF : ψ.NbhdValidOnFrame F) (V : ℕ → Set W) {S : Set (ModalFormula ℕ)}
    (hS : ModalFormula.IsSubformulaClosed S) (hψS : ψ ∈ S) :
    ∃ Ff : NeighborhoodFrame (F.FiltrationQuotient V S),
      (Ff.IsReflexive ∧ Ff.IsMonotonic ∧ Ff.IsTransitive) ∧
        F.IsFiltration V S Ff ∧ ψ.NbhdValidOnFrame Ff :=
  have hFil := isFiltration_supplement_transFiltration hF.2.1 hF.2.2 V hS
  ⟨(transFiltration F V S).supplement,
    ⟨(isReflexive_transFiltration hF.1 V hS).supplement,
     (transFiltration F V S).isMonotonic_supplement,
     (isTransitive_transFiltration hF.2.2 V hS).supplement⟩,
    hFil, nbhdValidOnFrame_filtration_of_isVarFree hψ hψF hS hψS hFil⟩

/-- For every variable-free formula $\psi$, $\mathrm{EMC4} + \psi$ admits filtration through any
subformula-closed set containing $\psi$. -/
theorem admitsFiltration_add_varFree_logicEMC4 {ψ : ModalFormula ℕ} (hψ : ψ.IsVarFree)
    {W : Type*} (F : NeighborhoodFrame W)
    (hF : F.IsMonotonic ∧ F.IsRegular ∧ F.IsTransitive)
    (hψF : ψ.NbhdValidOnFrame F) (V : ℕ → Set W) {S : Set (ModalFormula ℕ)}
    (hS : ModalFormula.IsSubformulaClosed S) (hψS : ψ ∈ S) :
    ∃ Ff : NeighborhoodFrame (F.FiltrationQuotient V S),
      (Ff.IsMonotonic ∧ Ff.IsRegular ∧ Ff.IsTransitive) ∧
        F.IsFiltration V S Ff ∧ ψ.NbhdValidOnFrame Ff :=
  have hFil := isFiltration_rmClosure_transFiltration hF.2.2 hF.1 hF.2.1 V hS
  ⟨(transFiltration F V S).rmClosure,
    ⟨(transFiltration F V S).isMonotonic_rmClosure,
     (transFiltration F V S).isRegular_rmClosure,
     (isTransitive_transFiltration hF.2.2 V hS).rmClosure⟩,
    hFil, nbhdValidOnFrame_filtration_of_isVarFree hψ hψF hS hψS hFil⟩

/-- For every variable-free formula $\psi$, $\mathrm{E4} + \psi$ has the finite model property. -/
theorem hasFMP_add_varFree_logicE4 {ψ : ModalFormula ℕ} (hψ : ψ.IsVarFree) :
    HasFMP (add logicE4 {ψ}) :=
  hasFMP_add_varFree_of_canonical_and_filtration
    (fun (W : Type) [Nonempty W] (F : NeighborhoodFrame W) ↦ F.IsTransitive)
    (fun _ _ F htrans _ hφ ↦ sound_logicE4 F htrans hφ)
    (fun hL' hsub _ ↦ ⟨minCanonicalFrame _, isCanonicalFrame_minCanonicalFrame hL',
      isTransitive_minCanonicalFrame hL' hsub⟩)
    (fun _ _ F htrans V S hS ↦ ⟨transFiltration F V S,
      isTransitive_transFiltration htrans V hS,
      isFiltration_transFiltration htrans V hS⟩)
    hψ

/-- For every variable-free formula $\psi$, $\mathrm{S04} + \psi$ has the finite model property. -/
theorem hasFMP_add_varFree_logicS04 {ψ : ModalFormula ℕ} (hψ : ψ.IsVarFree) :
    HasFMP (add logicS04 {ψ}) :=
  hasFMP_add_varFree_of_canonical_and_filtration
    (fun (W : Type) [Nonempty W] (F : NeighborhoodFrame W) ↦
      F.IsReflexive ∧ F.IsMonotonic ∧ F.IsTransitive)
    (fun _ _ F ⟨hrefl, hmon, htrans⟩ _ hφ ↦ sound_logicS04 F hrefl hmon htrans hφ)
    (fun hL' hsub _ ↦ ⟨(minCanonicalFrame _).supplement,
      isCanonicalFrame_supplement_minCanonicalFrame hL' (logicEM_subset_logicS04.trans hsub),
      (isReflexive_minCanonicalFrame hL' (logicET_subset_logicS04.trans hsub)).supplement,
      (minCanonicalFrame _).isMonotonic_supplement,
      (isTransitive_minCanonicalFrame hL' (logicE4_subset_logicS04.trans hsub)).supplement⟩)
    (fun _ _ F ⟨hrefl, hmon, htrans⟩ V S hS ↦
      ⟨(transFiltration F V S).supplement,
        ⟨(isReflexive_transFiltration hrefl V hS).supplement,
         (transFiltration F V S).isMonotonic_supplement,
         (isTransitive_transFiltration htrans V hS).supplement⟩,
        isFiltration_supplement_transFiltration hmon htrans V hS⟩)
    hψ

/-- For every variable-free formula $\psi$, $\mathrm{EMC4} + \psi$ has the finite model property.
-/
theorem hasFMP_add_varFree_logicEMC4 {ψ : ModalFormula ℕ} (hψ : ψ.IsVarFree) :
    HasFMP (add logicEMC4 {ψ}) :=
  hasFMP_add_varFree_of_canonical_and_filtration
    (fun (W : Type) [Nonempty W] (F : NeighborhoodFrame W) ↦
      F.IsMonotonic ∧ F.IsRegular ∧ F.IsTransitive)
    (fun _ _ F ⟨hmon, hreg, htrans⟩ _ hφ ↦ sound_logicEMC4 F hmon hreg htrans hφ)
    (fun hL' hsub _ ↦ ⟨(minCanonicalFrame _).supplement,
      isCanonicalFrame_supplement_minCanonicalFrame hL' (logicEM_subset_logicEMC4.trans hsub),
      (minCanonicalFrame _).isMonotonic_supplement,
      (isRegular_minCanonicalFrame hL' (logicEC_subset_logicEMC4.trans hsub)).supplement,
      (isTransitive_minCanonicalFrame hL' (logicE4_subset_logicEMC4.trans hsub)).supplement⟩)
    (fun _ _ F ⟨hmon, hreg, htrans⟩ V S hS ↦
      ⟨(transFiltration F V S).rmClosure,
        ⟨(transFiltration F V S).isMonotonic_rmClosure,
         (transFiltration F V S).isRegular_rmClosure,
         (isTransitive_transFiltration htrans V hS).rmClosure⟩,
        isFiltration_rmClosure_transFiltration htrans hmon hreg V hS⟩)
    hψ

end Papers.arxiv_2305_08605
