module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangying Chen, "An Axiomatization of
   Matroids and Oriented Matroids as Conditional Independence Models", arXiv:2303.06668,
   https://arxiv.org/abs/2303.06668, DOI: https://doi.org/10.1137/23m1558653. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06668.MatroidCI
public import PaperLib.Combinatorics.Matroid.BasePolytope
public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Circuit, Basis, and Base-Polytope Characterizations of Matroid Conditional Dependence

This module formalizes Section 2 characterizations of conditional dependence `(ij|K) ∉ [[M]]`
in Chen (`arXiv:2303.06668`):
1. **Lemma `\label{cdcircle}`** (lines 160–179): `matroidCI_dep_iff_circuits`.
2. **Geometric loop/coloop translation remark** (lines 94–95): `euclideanBasePolytope`,
   `isPolytope_euclideanBasePolytope`, and translation invariance of normal cones and `matroidCI`.
3. **Proposition `\label{dependenceequiv}`** items (1)–(6) (lines 183–192):
   `restrict_isCocircuit_pair_iff_isHyperplane` and `matroidCI_dep_tfae_six`.

The permutohedral-wall (`\eqref{walls}`) and normal-fan item (7) equivalence (`matroidCI_dep_tfae`)
continues in `DependenceWallEquiv.lean`.

## Main declarations

- `matroidCI_dep_iff_circuits`: Lemma `\label{cdcircle}`.
- `euclideanBasePolytope`, `euclideanBaseIndicator`, `isPolytope_euclideanBasePolytope`,
  `euclideanBasePolytope_of_isLoop`, `euclideanBasePolytope_of_isColoop`,
  `normalCone_euclideanBasePolytope_of_isColoop`, `euclideanBasePolytope_loop_coloop_translate`,
  `matroidCI_eq_of_loop_coloop_delete_eq`: geometric translation remark (lines 94–95).
- `restrict_isCocircuit_pair_iff_isHyperplane`, `matroidCI_dep_tfae_six`:
  items (1)–(6) of Proposition `\label{dependenceequiv}`.

## Source correspondence

In `matroidci.tex`:
- Section 2 (lines 94–95): `euclideanBasePolytope` and loop/coloop translation invariance.
- Section 2 (lines 160–179): `matroidCI_dep_iff_circuits` (Lemma `\label{cdcircle}`).
- Section 2 (lines 183–192): `matroidCI_dep_tfae_six` (items (1)–(6) of
  Proposition `\label{dependenceequiv}`).
-/

@[expose] public section

open Set Matroid Convex
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2303_06668

/-! ### 1. Circuit Characterization of Conditional Dependence (`Lemma \label{cdcircle}`) -/

section CircuitCharacterization

variable {α : Type*}

private lemma rk_insert_eq_succ_iff_forall_circuit {M : Matroid α} [RankFinite M]
    {a : α} {K : Set α} (haE : a ∈ M.E) (haK : a ∉ K) :
    M.rk (insert a K) = M.rk K + 1 ↔ ∀ C, M.IsCircuit C → C ⊆ insert a K → a ∉ C := by
  refine ⟨fun hrk C hC hCaK haC ↦ ?_, fun hnoc ↦ ?_⟩
  · have hsub := M.rk_submod C K
    have hCaK_eq : C ∪ K = insert a K := Subset.antisymm (union_subset hCaK (subset_insert a K))
      fun _ hx ↦ hx.elim (fun h ↦ Or.inl (h ▸ haC)) Or.inr
    have hCK_eq : C ∩ K = C \ {a} := Subset.antisymm
      (fun _ ⟨hxC, hxK⟩ ↦ ⟨hxC, fun h ↦ haK (h ▸ hxK)⟩)
      (fun _ ⟨hxC, hxa⟩ ↦ ⟨hxC, (hCaK hxC).resolve_left hxa⟩)
    have hC_rk : M.rk C = M.rk (C \ {a}) := by
      have h' := (mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) (hC.subset_ground haC)).mp
        (hC.mem_closure_sdiff_singleton_of_mem haC)
      rwa [insert_sdiff_singleton, insert_eq_of_mem haC] at h'
    rw [hCaK_eq, hCK_eq, hC_rk, hrk] at hsub; omega
  · by_contra hne
    have hlo : M.rk K ≤ M.rk (insert a K) := M.rk_mono (subset_insert a K)
    have hhi : M.rk (insert a K) ≤ M.rk K + 1 := rk_insert_le (M.isRkFinite_set K) a
    obtain ⟨C, hCaK, hC, haC⟩ := exists_isCircuit_of_mem_closure
      ((mem_closure_iff_rk_insert_eq (M.isRkFinite_set K) haE).mpr (by omega)) haK
    exact hnoc C hC hCaK haC

/-- **Lemma `\label{cdcircle}`** (paper lines 160–179): for a finite-rank matroid `M`,
`K ⊆ M.E`, and distinct `i, j ∈ M.E \ K`, `i ⊥⊥/ j | K` in `[[M]]` iff there is an `M`-circuit
`C` with `{i, j} ⊆ C ⊆ ijK` and every `M`-circuit `C ⊆ ijK` contains both `i` and `j` or neither. -/
theorem matroidCI_dep_iff_circuits (M : Matroid α) [RankFinite M] (i j : α) (K : Set α) :
    (matroidCI M).Dep i j K ↔
      CIStatement.mkStmt i j K ∈ ciStatements M.E ∧
        (∃ C, M.IsCircuit C ∧ {i, j} ⊆ C ∧ C ⊆ insert i (insert j K)) ∧
        ∀ C, M.IsCircuit C → C ⊆ insert i (insert j K) → ({i, j} ⊆ C ∨ Disjoint C {i, j}) := by
  rw [matroidCI_dep_iff_rk]
  refine and_congr_right fun hs ↦ ?_
  obtain ⟨hij, hiE, hjE, _, hiK, hjK⟩ := mem_ciStatements_mkStmt_iff.mp hs
  constructor
  · rintro ⟨hrki, hrkj, hrkij⟩
    have hno_i := (rk_insert_eq_succ_iff_forall_circuit hiE hiK).mp hrki
    have hno_j := (rk_insert_eq_succ_iff_forall_circuit hjE hjK).mp hrkj
    refine ⟨?_, fun C hC hCijK ↦ ?_⟩
    · have hi_cl : i ∈ M.closure (insert j K) :=
        (mem_closure_iff_rk_insert_eq (M.isRkFinite_set (insert j K)) hiE).mpr (by omega)
      obtain ⟨C, hCsub, hC, hiC⟩ :=
        exists_isCircuit_of_mem_closure hi_cl (fun h ↦ h.elim hij hiK)
      have hjC : j ∈ C := by_contra fun hjC ↦ hno_i C hC (fun x hx ↦
        (hCsub hx).elim Or.inl fun h' ↦ h'.elim (fun h ↦ (hjC (h ▸ hx)).elim) Or.inr) hiC
      exact ⟨C, hC, pair_subset hiC hjC, hCsub⟩
    · by_cases hiC : i ∈ C <;> by_cases hjC : j ∈ C
      · exact Or.inl (pair_subset hiC hjC)
      · exact (hno_i C hC (fun x hx ↦ (hCijK hx).elim Or.inl fun h' ↦
          h'.elim (fun h ↦ (hjC (h ▸ hx)).elim) Or.inr) hiC).elim
      · exact (hno_j C hC (fun x hx ↦ (hCijK hx).elim (fun h ↦ (hiC (h ▸ hx)).elim) id) hjC).elim
      · exact Or.inr (disjoint_left.mpr fun x hxC hx ↦
          hx.elim (fun h ↦ hiC (h ▸ hxC)) fun h ↦ hjC (h ▸ hxC))
  · rintro ⟨⟨C₀, hC₀, hijC₀, hC₀sub⟩, hdich⟩
    have hno_i : ∀ C, M.IsCircuit C → C ⊆ insert i K → i ∉ C := fun C hC hsub hiC ↦ by
      rcases hdich C hC (hsub.trans (insert_subset_insert (subset_insert j K))) with hpair | hdisj
      · exact (hsub (hpair (Or.inr rfl))).elim (fun h ↦ hij h.symm) hjK
      · exact disjoint_left.mp hdisj hiC (Or.inl rfl)
    have hno_j : ∀ C, M.IsCircuit C → C ⊆ insert j K → j ∉ C := fun C hC hsub hjC ↦ by
      rcases hdich C hC (hsub.trans (subset_insert i (insert j K))) with hpair | hdisj
      · exact (hsub (hpair (Or.inl rfl))).elim hij hiK
      · exact disjoint_left.mp hdisj hjC (Or.inr rfl)
    have hrki : M.rk (insert i K) = M.rk K + 1 :=
      (rk_insert_eq_succ_iff_forall_circuit hiE hiK).mpr hno_i
    have hrkj : M.rk (insert j K) = M.rk K + 1 :=
      (rk_insert_eq_succ_iff_forall_circuit hjE hjK).mpr hno_j
    have hsub_jK : C₀ \ {i} ⊆ insert j K :=
      fun _ ⟨hxC₀, hxi⟩ ↦ (hC₀sub hxC₀).elim (fun h ↦ (hxi h).elim) id
    have hi_cl : i ∈ M.closure (insert j K) := (M.closure_subset_closure hsub_jK)
      (hC₀.mem_closure_sdiff_singleton_of_mem (hijC₀ (Or.inl rfl)))
    have hrk_ij_eq : M.rk (insert i (insert j K)) = M.rk (insert j K) :=
      (mem_closure_iff_rk_insert_eq (M.isRkFinite_set (insert j K)) hiE).mp hi_cl
    exact ⟨hrki, hrkj, by omega⟩

end CircuitCharacterization

/-! ### 2. Base Polytope in Euclidean Space and Loop/Coloop Translation Invariance -/

section LoopColoopGeometry

variable {α : Type*}

/-- The matroid base polytope `𝒫_M` embedded in `EuclideanSpace ℝ α` via
`(WithLp.equiv 2 (α → ℝ)).symm`. -/
noncomputable def euclideanBasePolytope (M : Matroid α) : Set (EuclideanSpace ℝ α) :=
  (WithLp.equiv 2 (α → ℝ)).symm '' M.basePolytope

lemma euclideanBasePolytope_def (M : Matroid α) :
    euclideanBasePolytope M = (WithLp.equiv 2 (α → ℝ)).symm '' M.basePolytope := rfl

@[simp]
lemma mem_euclideanBasePolytope_iff {M : Matroid α} {y : EuclideanSpace ℝ α} :
    y ∈ euclideanBasePolytope M ↔ (WithLp.equiv 2 (α → ℝ)) y ∈ M.basePolytope := by
  simp only [euclideanBasePolytope_def, mem_image]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy]; simpa using hx,
    fun hy ↦ ⟨WithLp.equiv 2 (α → ℝ) y, hy, by simp⟩⟩

/-- Euclidean indicator vector `e_B ∈ EuclideanSpace ℝ α` of a subset `B ⊆ α`. -/
noncomputable def euclideanBaseIndicator (B : Set α) : EuclideanSpace ℝ α :=
  (WithLp.equiv 2 (α → ℝ)).symm (Set.indicator B (1 : α → ℝ))

lemma euclideanBaseIndicator_def (B : Set α) :
    euclideanBaseIndicator B = (WithLp.equiv 2 (α → ℝ)).symm (Set.indicator B (1 : α → ℝ)) := rfl

lemma euclideanBaseIndicator_mem {M : Matroid α} {B : Set α} (hB : M.IsBase B) :
    euclideanBaseIndicator B ∈ euclideanBasePolytope M :=
  ⟨Set.indicator B 1, indicator_mem_basePolytope hB, rfl⟩

lemma convex_euclideanBasePolytope (M : Matroid α) :
    Convex ℝ (euclideanBasePolytope M) :=
  (convex_basePolytope M).linear_image (WithLp.linearEquiv 2 ℝ (α → ℝ)).symm.toLinearMap

lemma euclideanBasePolytope_nonempty (M : Matroid α) :
    (euclideanBasePolytope M).Nonempty := by
  obtain ⟨x, hx⟩ := basePolytope_nonempty M
  exact ⟨(WithLp.equiv 2 (α → ℝ)).symm x, ⟨x, hx, rfl⟩⟩

lemma isCompact_euclideanBasePolytope [Finite α] (M : Matroid α) :
    IsCompact (euclideanBasePolytope M) := by
  let _ := Fintype.ofFinite α
  exact (isCompact_basePolytope M).image (EuclideanSpace.equiv α ℝ).symm.continuous

theorem isPolytope_euclideanBasePolytope [Finite α] (M : Matroid α) :
    IsPolytope (euclideanBasePolytope M) := by
  classical
  let _ := Fintype.ofFinite α
  have hbase : IsPolytope M.basePolytope := by
    rw [isPolytope_iff]
    refine ⟨(Finset.univ.filter fun B : Finset α ↦ M.IsBase (B : Set α)).image
      (fun B : Finset α ↦ Set.indicator (B : Set α) (1 : α → ℝ)), ?_⟩
    rw [basePolytope_def]; congr 1; ext x
    simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, mem_image,
      mem_ofPred_eq]
    exact ⟨fun ⟨B, hB, hBx⟩ ↦ ⟨B, hB, hBx⟩,
      fun ⟨B, hB, hBx⟩ ↦ ⟨(Set.toFinite B).toFinset, by simpa using hB, by simpa using hBx⟩⟩
  exact hbase.image_linearMap (WithLp.linearEquiv 2 ℝ (α → ℝ)).symm.toLinearMap

private lemma toLp_indicator_singleton [DecidableEq α] (e : α) :
    (WithLp.equiv 2 (α → ℝ)).symm (Set.indicator ({e} : Set α) (1 : α → ℝ)) =
      EuclideanSpace.single e (1 : ℝ) := by
  ext a; rw [WithLp.equiv_symm_apply]
  by_cases ha : a = e <;> simp [EuclideanSpace.single, ha]

/-- Deleting a loop `e` leaves `euclideanBasePolytope` unchanged (paper lines 94–95). -/
theorem euclideanBasePolytope_of_isLoop {M : Matroid α} {e : α} (he : M.IsLoop e) :
    euclideanBasePolytope M = euclideanBasePolytope (M ＼ {e}) := by
  rw [euclideanBasePolytope_def, basePolytope_of_isLoop he, euclideanBasePolytope_def]

/-- Replacing a deleted element by a coloop `e` translates `euclideanBasePolytope` by `+e_e`
(paper lines 94–95). -/
theorem euclideanBasePolytope_of_isColoop [DecidableEq α] {M : Matroid α} {e : α}
    (he : M.IsColoop e) :
    euclideanBasePolytope M =
      EuclideanSpace.single e (1 : ℝ) +ᵥ euclideanBasePolytope (M ＼ {e}) := by
  rw [euclideanBasePolytope_def, basePolytope_of_isColoop he, euclideanBasePolytope_def]
  ext z; simp only [mem_image, mem_vadd_set]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨(WithLp.equiv 2 (α → ℝ)).symm y, ⟨y, hy, rfl⟩, ?_⟩
    rw [← toLp_indicator_singleton e, vadd_eq_add, add_comm]
    simp [WithLp.equiv_symm_apply, WithLp.toLp_add]
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨y + Set.indicator {e} 1, ⟨y, hy, rfl⟩, ?_⟩
    rw [← toLp_indicator_singleton e, vadd_eq_add, add_comm]
    simp [WithLp.equiv_symm_apply, WithLp.toLp_add]

/-- Normal cones of `euclideanBasePolytope M` for a coloop `e` coincide with normal cones of
`euclideanBasePolytope (M ＼ {e})` (paper lines 94–95). -/
theorem normalCone_euclideanBasePolytope_of_isColoop [DecidableEq α] [Fintype α] {M : Matroid α}
    {e : α} (he : M.IsColoop e) (F : Set (EuclideanSpace ℝ α)) :
    normalCone (euclideanBasePolytope M) (EuclideanSpace.single e (1 : ℝ) +ᵥ F) =
      normalCone (euclideanBasePolytope (M ＼ {e})) F := by
  rw [euclideanBasePolytope_of_isColoop he, normalCone_vadd]

/-- Replacing a loop `e` in `M₁` by a coloop `e` in `M₂` (with `M₁ ＼ {e} = M₂ ＼ {e}`) translates
`euclideanBasePolytope M₂` by `-e_e` to `euclideanBasePolytope M₁` and preserves normal cones
(paper lines 94–95). -/
theorem euclideanBasePolytope_loop_coloop_translate [DecidableEq α] [Fintype α]
    {M₁ M₂ : Matroid α} {e : α} (hL : M₁.IsLoop e) (hC : M₂.IsColoop e)
    (hdel : M₁ ＼ {e} = M₂ ＼ {e}) :
    euclideanBasePolytope M₁ = (-EuclideanSpace.single e (1 : ℝ)) +ᵥ euclideanBasePolytope M₂ ∧
      ∀ F : Set (EuclideanSpace ℝ α),
        normalCone (euclideanBasePolytope M₁) ((-EuclideanSpace.single e (1 : ℝ)) +ᵥ F) =
          normalCone (euclideanBasePolytope M₂) F := by
  refine ⟨?_, fun F ↦ ?_⟩
  · rw [euclideanBasePolytope_of_isLoop hL, hdel, euclideanBasePolytope_of_isColoop hC,
      vadd_vadd, neg_add_cancel, zero_vadd]
  · rw [euclideanBasePolytope_of_isLoop hL, hdel, euclideanBasePolytope_of_isColoop hC]
    have hv : F = EuclideanSpace.single e (1 : ℝ) +ᵥ ((-EuclideanSpace.single e (1 : ℝ)) +ᵥ F) := by
      rw [vadd_vadd, add_neg_cancel, zero_vadd]
    conv_rhs => rw [hv]
    rw [normalCone_vadd]

private lemma rk_sdiff_singleton_loop_coloop {M : Matroid α} [RankFinite M] {e : α} :
    (M.IsLoop e → ∀ Y : Set α, M.rk Y = (M ＼ {e}).rk Y) ∧
      (M.IsColoop e → ∀ Y : Set α,
        (e ∈ Y → M.rk Y = (M ＼ {e}).rk Y + 1) ∧ (e ∉ Y → M.rk Y = (M ＼ {e}).rk Y)) := by
  refine ⟨fun hL Y ↦ ?_, fun hC Y ↦ ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩⟩
  · rw [delete_rk_eq]
    by_cases hm : e ∈ Y
    · have h := (mem_closure_iff_rk_insert_eq (M.isRkFinite_set (Y \ {e})) hL.mem_ground).mp
        (hL.mem_closure (Y \ {e}))
      rwa [insert_sdiff_singleton, insert_eq_of_mem hm] at h
    · rw [sdiff_eq_left.mpr (disjoint_singleton_right.mpr hm)]
  · rw [delete_rk_eq]
    have hlo : M.rk (Y \ {e}) ≤ M.rk (insert e (Y \ {e})) := M.rk_mono (subset_insert _ _)
    have hhi : M.rk (insert e (Y \ {e})) ≤ M.rk (Y \ {e}) + 1 := rk_insert_le (M.isRkFinite_set _) e
    have hne : M.rk (insert e (Y \ {e})) ≠ M.rk (Y \ {e}) := fun heq ↦
      (hC.mem_closure_iff_mem.mp
        ((mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) hC.mem_ground).mpr heq)).2 rfl
    rw [insert_sdiff_singleton, insert_eq_of_mem hm] at hlo hhi hne; omega
  · rw [delete_rk_eq, sdiff_eq_left.mpr (disjoint_singleton_right.mpr hm)]

/-- Replacing a loop `e` in `M₁` by a coloop `e` in `M₂` (with `M₁ ＼ {e} = M₂ ＼ {e}`) leaves the
semimatroid `matroidCI` unchanged (paper lines 94–95). -/
theorem matroidCI_eq_of_loop_coloop_delete_eq {M₁ M₂ : Matroid α} [RankFinite M₁] [RankFinite M₂]
    {e : α} (hL : M₁.IsLoop e) (hC : M₂.IsColoop e) (hdel : M₁ ＼ {e} = M₂ ＼ {e}) :
    matroidCI M₁ = matroidCI M₂ := by
  have hE : M₁.E = M₂.E := by
    have hd := congrArg Matroid.E hdel
    rw [delete_ground, delete_ground] at hd
    rw [← insert_eq_of_mem hL.mem_ground, ← insert_sdiff_singleton, hd,
      insert_sdiff_singleton, insert_eq_of_mem hC.mem_ground]
  refine CIStructure.ext_indep hE fun i j K ↦ ?_
  rw [matroidCI_indep_iff, matroidCI_indep_iff, hE]
  refine and_congr_right fun hs ↦ ?_
  obtain ⟨hij, _, _, _, _, _⟩ := mem_ciStatements_mkStmt_iff.mp hs
  have r1 := (rk_sdiff_singleton_loop_coloop (M := M₁)).1 hL
  have r2 := (rk_sdiff_singleton_loop_coloop (M := M₂)).2 hC
  rw [r1 (insert i K), r1 (insert j K), r1 (insert i (insert j K)), r1 K, hdel]
  by_cases heK : e ∈ K
  · rw [(r2 (insert i K)).1 (Or.inr heK), (r2 (insert j K)).1 (Or.inr heK),
      (r2 (insert i (insert j K))).1 (Or.inr (Or.inr heK)), (r2 K).1 heK]; omega
  · by_cases hei : e = i
    · subst hei
      rw [(r2 (insert e K)).1 (Or.inl rfl), (r2 (insert j K)).2 (fun h ↦ h.elim hij heK),
        (r2 (insert e (insert j K))).1 (Or.inl rfl), (r2 K).2 heK,
        delete_rk_eq, delete_rk_eq, delete_rk_eq, delete_rk_eq]
      have h1 : insert e K \ {e} = K \ {e} := by simp
      have h2 : insert e (insert j K) \ {e} = insert j K \ {e} := by simp
      rw [h1, h2]; omega
    · by_cases hej : e = j
      · subst hej
        rw [(r2 (insert i K)).2 (fun h ↦ h.elim hij.symm heK), (r2 (insert e K)).1 (Or.inl rfl),
          (r2 (insert i (insert e K))).1 (Or.inr (Or.inl rfl)), (r2 K).2 heK,
          delete_rk_eq, delete_rk_eq, delete_rk_eq, delete_rk_eq]
        have h1 : insert e K \ {e} = K \ {e} := by simp
        have h2 : insert i (insert e K) \ {e} = insert i K \ {e} := by
          ext x; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
          exact ⟨fun ⟨hx, hxe⟩ ↦ ⟨hx.elim Or.inl fun h ↦ Or.inr (h.resolve_left hxe), hxe⟩,
            fun ⟨hx, hxe⟩ ↦ ⟨hx.elim Or.inl (Or.inr ∘ Or.inr), hxe⟩⟩
        rw [h1, h2]; omega
      · rw [(r2 (insert i K)).2 (fun h ↦ h.elim hei heK),
          (r2 (insert j K)).2 (fun h ↦ h.elim hej heK),
          (r2 (insert i (insert j K))).2 (fun h ↦ h.elim hei fun h' ↦ h'.elim hej heK),
          (r2 K).2 heK]

end LoopColoopGeometry

/-! ### 3. Basis Extensions, Permutohedral Walls, and Normal-Fan Characterization
(`Proposition \label{dependenceequiv}`) -/

section DependenceCharacterization

variable {α : Type*}

/-- Parenthetical equivalence in **Proposition `\label{dependenceequiv}`(4)** (paper line 189):
for `i ∉ K` and `j ∉ K`, `{i, j}` is a cocircuit of `M ↾ insert i (insert j K)` if and only if
`K` is a hyperplane of `M ↾ insert i (insert j K)`. -/
theorem restrict_isCocircuit_pair_iff_isHyperplane (M : Matroid α) {i j : α} {K : Set α}
    (hiK : i ∉ K) (hjK : j ∉ K) :
    (M ↾ insert i (insert j K)).IsCocircuit {i, j} ↔
      (M ↾ insert i (insert j K)).IsHyperplane K := by
  let R := insert i (insert j K)
  have hRK : R \ {i, j} = K := by
    ext x; simp only [R, mem_sdiff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨hx, hne⟩ ↦ (hx.resolve_left (fun h ↦ hne (Or.inl h))).resolve_left
        (fun h ↦ hne (Or.inr h)),
      fun hxK ↦ ⟨Or.inr (Or.inr hxK),
        fun h ↦ h.elim (fun h ↦ hiK (h ▸ hxK)) (fun h ↦ hjK (h ▸ hxK))⟩⟩
  rw [isCocircuit_iff_compl_isHyperplane, restrict_ground_eq, hRK]
  exact and_iff_left (pair_subset (mem_insert i _) (mem_insert_of_mem i (mem_insert j K)))

/-- Six-way equivalence of items (1)–(6) in **Proposition `\label{dependenceequiv}`**
(paper lines 183–192) on any finite-rank matroid `M`. -/
theorem matroidCI_dep_tfae_six (M : Matroid α) [RankFinite M] {i j : α} {K : Set α}
    (hKE : K ⊆ M.E) (hij : i ≠ j) (hiE : i ∈ M.E) (hjE : j ∈ M.E)
    (hiK : i ∉ K) (hjK : j ∉ K) :
    List.TFAE
      [ (matroidCI M).Dep i j K,
        M.rk (insert i K) = M.rk K + 1 ∧ M.rk (insert j K) = M.rk K + 1 ∧
          M.rk (insert i (insert j K)) = M.rk K + 1,
        (∃ C, M.IsCircuit C ∧ {i, j} ⊆ C ∧ C ⊆ insert i (insert j K)) ∧
          ∀ C, M.IsCircuit C → C ⊆ insert i (insert j K) → ({i, j} ⊆ C ∨ Disjoint C {i, j}),
        (M ↾ insert i (insert j K)).IsCocircuit {i, j},
        ∀ B, M.IsBasis B K → M.IsBasis (insert i B) (insert i (insert j K)) ∧
          M.IsBasis (insert j B) (insert i (insert j K)),
        ∃ B, M.IsBasis B K ∧ M.IsBasis (insert i B) (insert i (insert j K)) ∧
          M.IsBasis (insert j B) (insert i (insert j K)) ] := by
  have hs : CIStatement.mkStmt i j K ∈ ciStatements M.E :=
    mem_ciStatements_mkStmt_iff.mpr ⟨hij, hiE, hjE, hKE, hiK, hjK⟩
  let R := insert i (insert j K)
  have hRE : R ⊆ M.E := insert_subset hiE (insert_subset hjE hKE)
  have hKR : K ⊆ R := (subset_insert j K).trans (subset_insert i _)
  have h12 : (matroidCI M).Dep i j K ↔
      M.rk (insert i K) = M.rk K + 1 ∧ M.rk (insert j K) = M.rk K + 1 ∧ M.rk R = M.rk K + 1 := by
    rw [matroidCI_dep_iff_rk]; exact and_iff_right hs
  have h13 : (matroidCI M).Dep i j K ↔
      (∃ C, M.IsCircuit C ∧ {i, j} ⊆ C ∧ C ⊆ R) ∧
        ∀ C, M.IsCircuit C → C ⊆ R → ({i, j} ⊆ C ∨ Disjoint C {i, j}) := by
    rw [matroidCI_dep_iff_circuits]; exact and_iff_right hs
  have h24 : (M.rk (insert i K) = M.rk K + 1 ∧ M.rk (insert j K) = M.rk K + 1 ∧
        M.rk R = M.rk K + 1) ↔ (M ↾ R).IsCocircuit {i, j} := by
    rw [restrict_isCocircuit_pair_iff_isHyperplane M hiK hjK,
      isHyperplane_iff_rk_add_one_eq_rank, isFlat_iff_closure_eq,
      M.restrict_closure_eq hKR hRE, ← rk_ground (M ↾ R), restrict_ground_eq,
      M.restrict_rk_eq hKR, M.restrict_rk_eq Subset.rfl]
    constructor
    · rintro ⟨hrki, hrkj, hrkR⟩
      refine ⟨Subset.antisymm (fun x ⟨hxcl, hxR⟩ ↦ ?_)
        (subset_inter (M.subset_closure K hKE) hKR), by omega⟩
      rcases hxR with rfl | rfl | hxK
      · exact (by omega : M.rk (insert x K) ≠ M.rk K)
          ((mem_closure_iff_rk_insert_eq (M.isRkFinite_set K) hiE).mp hxcl) |>.elim
      · exact (by omega : M.rk (insert x K) ≠ M.rk K)
          ((mem_closure_iff_rk_insert_eq (M.isRkFinite_set K) hjE).mp hxcl) |>.elim
      · exact hxK
    · rintro ⟨hflat, hrkR⟩
      have hni : i ∉ M.closure K := fun h ↦ hiK (hflat ▸ ⟨h, Or.inl rfl⟩)
      have hnj : j ∉ M.closure K := fun h ↦ hjK (hflat ▸ ⟨h, Or.inr (Or.inl rfl)⟩)
      have hli := M.rk_mono (subset_insert i K)
      have hui := rk_insert_le (M.isRkFinite_set K) i
      have hrei := mt (mem_closure_iff_rk_insert_eq (M.isRkFinite_set K) hiE).mpr hni
      have hlj := M.rk_mono (subset_insert j K)
      have huj := rk_insert_le (M.isRkFinite_set K) j
      have hrej := mt (mem_closure_iff_rk_insert_eq (M.isRkFinite_set K) hjE).mpr hnj
      omega
  have h25 : (M.rk (insert i K) = M.rk K + 1 ∧ M.rk (insert j K) = M.rk K + 1 ∧
        M.rk R = M.rk K + 1) ↔
      ∀ B, M.IsBasis B K → M.IsBasis (insert i B) R ∧ M.IsBasis (insert j B) R := by
    constructor
    · rintro ⟨hrki, hrkj, hrkR⟩ B hB
      have hni : i ∉ M.closure B := by
        rw [hB.closure_eq_closure, mem_closure_iff_rk_insert_eq (M.isRkFinite_set K) hiE]; omega
      have hnj : j ∉ M.closure B := by
        rw [hB.closure_eq_closure, mem_closure_iff_rk_insert_eq (M.isRkFinite_set K) hjE]; omega
      have hBi := hB.insert_isBasis_insert_of_notMem_closure hni hiE
      have hBj := hB.insert_isBasis_insert_of_notMem_closure hnj hjE
      have hj_cl : j ∈ M.closure (insert i B) := by
        rw [hBi.closure_eq_closure, mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) hjE,
          insert_comm j i K]
        exact hrkR.trans hrki.symm
      have hi_cl : i ∈ M.closure (insert j B) := by
        rw [hBj.closure_eq_closure, mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) hiE]
        exact hrkR.trans hrkj.symm
      refine ⟨isBasis_iff_indep_closure.mpr ⟨hBi.indep, ?_,
          insert_subset (Or.inl rfl) (hB.subset.trans hKR)⟩,
        isBasis_iff_indep_closure.mpr ⟨hBj.indep, ?_,
          insert_subset (Or.inr (Or.inl rfl)) (hB.subset.trans hKR)⟩⟩
      · rintro x (rfl | rfl | hxK)
        · exact M.subset_closure _ hBi.indep.subset_ground (Or.inl rfl)
        · exact hj_cl
        · exact M.closure_subset_closure (subset_insert i B) (hB.subset_closure hxK)
      · rintro x (rfl | rfl | hxK)
        · exact hi_cl
        · exact M.subset_closure _ hBj.indep.subset_ground (Or.inl rfl)
        · exact M.closure_subset_closure (subset_insert j B) (hB.subset_closure hxK)
    · intro hall
      obtain ⟨B, hB⟩ := M.exists_isBasis K hKE
      obtain ⟨hBi, hBj⟩ := hall B hB
      have hBfin : B.Finite := hB.indep.finite
      have hiB : i ∉ B := fun h ↦ hiK (hB.subset h)
      have hjB : j ∉ B := fun h ↦ hjK (hB.subset h)
      have hrkK : M.rk K = B.ncard := hB.rk_eq_ncard
      have hrkR : M.rk R = B.ncard + 1 := by
        rw [hBi.rk_eq_ncard, ncard_insert_of_notMem hiB hBfin]
      have hBiK : M.IsBasis (insert i B) (insert i K) :=
        isBasis_iff_indep_closure.mpr ⟨hBi.indep, fun x hx ↦
          hx.elim (fun h ↦ M.subset_closure _ hBi.indep.subset_ground (h ▸ Or.inl rfl))
            (fun hxK ↦ M.closure_subset_closure (subset_insert i B) (hB.subset_closure hxK)),
          insert_subset_insert hB.subset⟩
      have hBjK : M.IsBasis (insert j B) (insert j K) :=
        isBasis_iff_indep_closure.mpr ⟨hBj.indep, fun x hx ↦
          hx.elim (fun h ↦ M.subset_closure _ hBj.indep.subset_ground (h ▸ Or.inl rfl))
            (fun hxK ↦ M.closure_subset_closure (subset_insert j B) (hB.subset_closure hxK)),
          insert_subset_insert hB.subset⟩
      have hrki : M.rk (insert i K) = B.ncard + 1 := by
        rw [hBiK.rk_eq_ncard, ncard_insert_of_notMem hiB hBfin]
      have hrkj : M.rk (insert j K) = B.ncard + 1 := by
        rw [hBjK.rk_eq_ncard, ncard_insert_of_notMem hjB hBfin]
      omega
  have h56 : (∀ B, M.IsBasis B K → M.IsBasis (insert i B) R ∧ M.IsBasis (insert j B) R) ↔
      (∃ B, M.IsBasis B K ∧ M.IsBasis (insert i B) R ∧ M.IsBasis (insert j B) R) := by
    refine ⟨fun hall ↦ let ⟨B, hB⟩ := M.exists_isBasis K hKE; ⟨B, hB, hall B hB⟩, ?_⟩
    rintro ⟨B, hB, hBi, hBj⟩
    refine h25.mp ?_
    have hBfin : B.Finite := hB.indep.finite
    have hiB : i ∉ B := fun h ↦ hiK (hB.subset h)
    have hjB : j ∉ B := fun h ↦ hjK (hB.subset h)
    have hrkK : M.rk K = B.ncard := hB.rk_eq_ncard
    have hrkR : M.rk R = B.ncard + 1 := by
      rw [hBi.rk_eq_ncard, ncard_insert_of_notMem hiB hBfin]
    have hlo_i : B.ncard + 1 ≤ M.rk (insert i K) := by
      rw [← ncard_insert_of_notMem hiB hBfin, ← hBi.indep.rk_eq_ncard]
      exact M.rk_mono (insert_subset_insert hB.subset)
    have hhi_i : M.rk (insert i K) ≤ M.rk R :=
      M.rk_mono (insert_subset_insert (subset_insert j K))
    have hlo_j : B.ncard + 1 ≤ M.rk (insert j K) := by
      rw [← ncard_insert_of_notMem hjB hBfin, ← hBj.indep.rk_eq_ncard]
      exact M.rk_mono (insert_subset_insert hB.subset)
    have hhi_j : M.rk (insert j K) ≤ M.rk R := M.rk_mono (subset_insert i (insert j K))
    omega
  refine List.tfae_of_forall (b := (matroidCI M).Dep i j K) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact h12.symm
  · exact h13.symm
  · exact (h12.trans h24).symm
  · exact (h12.trans h25).symm
  · exact (h12.trans (h25.trans h56)).symm

end DependenceCharacterization

end Papers.arxiv_2303_06668
