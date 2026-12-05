module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Mizell, James Oxley, "Matroids
   Arising From Nested Sequences of Flats In Projective And Affine Geometries",
   arXiv:2307.02423, https://arxiv.org/abs/2307.02423, DOI: https://doi.org/10.37236/12183.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2307_02423.ProjectiveSublemmas
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Forbidden Induced Restrictions and Minors of Projective Targets (arXiv:2307.02423)

This module completes Section 3 ("Forbidden Induced Restrictions of Target Matroids") of Matthew
Mizell and James Oxley (`arXiv:2307.02423`) and establishes the main excluded-induced-restriction
and excluded-induced-minor characterizations of binary and $q$-ary projective targets under
standard Lean axioms.

## Main declarations

- **Elimination of minimal non-targets**:
  `Papers.«arxiv-2307.02423».not_projMinimalNonTarget_binary_of_claw_anticlaw_free`,
  `Papers.«arxiv-2307.02423».projMinimalNonTarget_qary_r_le_three`,
  `Papers.«arxiv-2307.02423».not_projMinimalNonTarget_qary_rank_three`,
  `Papers.«arxiv-2307.02423».not_projMinimalNonTarget_qary_of_no_unif_two`,
  `Papers.«arxiv-2307.02423».exists_minimalNonTarget_flat_of_not_isFlatTarget`.
- **Main projective target characterizations**:
  `Papers.«arxiv-2307.02423».binaryProjTarget_iff`,
  `Papers.«arxiv-2307.02423».qaryProjTarget_iff`,
  `Papers.«arxiv-2307.02423».binaryProjTarget_iff_no_hasInducedMinor`,
  `Papers.«arxiv-2307.02423».qaryProjTarget_iff_no_hasInducedMinor`,
  `Papers.«arxiv-2307.02423».qaryProjTarget_not_hasInducedMinor_of_isIso`.
- **Intended-domain non-vacuity witnesses**:
  `Papers.«arxiv-2307.02423».binaryProjTarget_projGeom_four_witness`,
  `Papers.«arxiv-2307.02423».qaryProjTarget_projGeom_three_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.02423`), lines 76–88 and
217–228:
- Lines 76–78 (Theorem 1.1, `\label{binarytarget}`): `binaryProjTarget_iff`.
- Lines 82–85 (Theorem 1.2, `\label{qarytarget}`): `qaryProjTarget_iff`.
- Line 87 (induced-minor reformulations): `binaryProjTarget_iff_no_hasInducedMinor`,
  `qaryProjTarget_iff_no_hasInducedMinor`, and `qaryProjTarget_not_hasInducedMinor_of_isIso`.
- Line 217 (Section 3, binary rank-$r$ elimination):
  `not_projMinimalNonTarget_binary_of_claw_anticlaw_free`.
- Lines 219–225 (Section 3, $q$-ary rank bound $r \le 3$): `projMinimalNonTarget_qary_r_le_three`.
- Line 227 (Section 3, $q$-ary projective plane $r = 3$ elimination):
  `not_projMinimalNonTarget_qary_rank_three` and `not_projMinimalNonTarget_qary_of_no_unif_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2307_02423

open Set Matroid
open scoped LinearAlgebra.Projectivization

/-! ### 1. Basis-Generated Monochromatic-Spanning Hyperplanes and Binary Elimination -/

section BinaryElimination

private lemma ncard_green_hyperplanes_ge_r {K : Type*} [Field K] [Finite K] {r : ℕ}
    (hr : 2 ≤ r) {S : Set (ℙ K (Fin r → K))} (hrkS : (projGeom K r).rk S = r) :
    r ≤ {H | (projGeom K r).IsHyperplane H ∧ IsGreenFlat (projGeom K r) S H}.ncard := by
  obtain ⟨B, hB⟩ := (projGeom K r).exists_isBasis S (subset_univ S)
  have hBfin : B.Finite := projGeom_set_finite B
  have hBc : B.ncard = r := hB.rk_eq_ncard.symm.trans hrkS
  let φ : ℙ K (Fin r → K) → Set (ℙ K (Fin r → K)) :=
    fun b ↦ (projGeom K r).closure (B \ {b})
  have hφ_rk {b : ℙ K (Fin r → K)} (hb : b ∈ B) :
      (projGeom K r).rk (B \ {b}) = r - 1 := by
    have hind : (projGeom K r).Indep (B \ {b}) := hB.indep.subset sdiff_subset
    have hsum := ncard_union_eq disjoint_sdiff_right (finite_singleton b)
      (projGeom_set_finite (B \ {b}))
    rw [union_sdiff_cancel (singleton_subset_iff.mpr hb), ncard_singleton, hBc] at hsum
    rw [hind.rk_eq_ncard]
    omega
  have hφ_mem : ∀ b ∈ B,
      φ b ∈ {H | (projGeom K r).IsHyperplane H ∧ IsGreenFlat (projGeom K r) S H} := by
    intro b hb
    have hrk_sub := hφ_rk hb
    have hcl_flat : (projGeom K r).IsFlat (φ b) := (projGeom K r).isFlat_closure _
    have hcl_rk : (projGeom K r).rk (φ b) = r - 1 :=
      ((projGeom K r).rk_closure_eq (B \ {b})).trans hrk_sub
    have hHyp : (projGeom K r).IsHyperplane (φ b) :=
      isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨hcl_flat, by rw [hcl_rk, projGeom_rank]; omega⟩
    have hsub_inter : B \ {b} ⊆ S ∩ φ b :=
      subset_inter (sdiff_subset.trans hB.subset)
        ((projGeom K r).subset_closure (B \ {b}) (subset_univ _))
    have hrk_inter : (projGeom K r).rk (S ∩ φ b) = (projGeom K r).rk (φ b) :=
      le_antisymm ((projGeom K r).rk_mono inter_subset_right)
        (hcl_rk.symm ▸ hrk_sub ▸ (projGeom K r).rk_mono hsub_inter)
    exact ⟨hHyp, isGreenFlat_iff.mpr ⟨hcl_flat, hrk_inter⟩⟩
  have hφ_inj : InjOn φ B := fun b₁ hb₁ b₂ _ hEq ↦ by
    by_contra hne
    have hb₁_mem : b₁ ∈ φ b₁ := by
      rw [hEq]
      exact (projGeom K r).subset_closure (B \ {b₂}) (subset_univ _) ⟨hb₁, hne⟩
    have hrk_ins : (projGeom K r).rk (insert b₁ (B \ {b₁})) = (projGeom K r).rk (B \ {b₁}) :=
      ((projGeom K r).mem_closure_iff_rk_insert_eq
        ((projGeom K r).isRkFinite_set _) (mem_univ b₁)).mp hb₁_mem
    rw [insert_sdiff_singleton, insert_eq_of_mem hb₁, hB.indep.rk_eq_ncard, hBc,
      hφ_rk hb₁] at hrk_ins
    omega
  calc r = B.ncard := hBc.symm
    _ = (φ '' B).ncard := hφ_inj.ncard_image.symm
    _ ≤ {H | (projGeom K r).IsHyperplane H ∧ IsGreenFlat (projGeom K r) S H}.ncard :=
        ncard_le_ncard (image_subset_iff.mpr hφ_mem) (finite_set_projGeom_subsets _)

/-- In `projGeom (ZMod 2) r`, no `2`-coloring `(G, R)` whose green restriction avoids both the
claw `unif 3 3` and the anti-claw `(unif 2 3).sum (unif 1 1)` as induced restrictions can make `G`
a minimal non-target. -/
theorem not_projMinimalNonTarget_binary_of_claw_anticlaw_free {r : ℕ}
    {G R : Set (ℙ (ZMod 2) (Fin r → ZMod 2))} (hc : TwoColoring (projGeom (ZMod 2) r) G R)
    (hno_claw : ¬ ((projGeom (ZMod 2) r) ↾ G).HasInducedRestriction (unif 3 3))
    (hno_anticlaw :
      ¬ ((projGeom (ZMod 2) r) ↾ G).HasInducedRestriction ((unif 2 3).sum (unif 1 1))) :
    ¬ IsMinimalNonTarget (projGeom (ZMod 2) r) G := by
  intro hG
  have hr4 : 4 ≤ r :=
    projMinimalNonTarget_four_le_r_of_binary_claw_anticlaw_free hc hG hno_claw hno_anticlaw
  set G₁ := {H | (projGeom (ZMod 2) r).IsHyperplane H ∧ IsGreenFlat (projGeom (ZMod 2) r) G H}
  set R₁ := {H | (projGeom (ZMod 2) r).IsHyperplane H ∧ IsRedFlat (projGeom (ZMod 2) r) R H}
  have hG₁_ge : r ≤ G₁.ncard :=
    ncard_green_hyperplanes_ge_r (by omega) (projMinimalNonTarget_rk_eq hG)
  have hR₁_ge : r ≤ R₁.ncard := by
    simpa only [R₁, isRedFlat_iff_isGreenFlat] using
      ncard_green_hyperplanes_ge_r (by omega) (projMinimalNonTarget_rk_compl_eq hc hG)
  have ⟨hprod, hmin⟩ := projMinimalNonTarget_green_red_hyperplane_ineq (by omega) hc hG
  change G₁.ncard * R₁.ncard ≤ Fintype.card (ZMod 2) * (G₁.ncard + R₁.ncard) at hprod
  change min G₁.ncard R₁.ncard ≤ 2 * Fintype.card (ZMod 2) at hmin
  rw [show Fintype.card (ZMod 2) = 2 by decide] at hprod hmin
  have hsum_eq : G₁.ncard + R₁.ncard = 8 := by
    rcases le_total G₁.ncard R₁.ncard with hle | hle
    · rw [Nat.min_eq_left hle] at hmin
      have hG4 : G₁.ncard = 4 := by omega
      rw [hG4] at hprod ⊢
      omega
    · rw [Nat.min_eq_right hle] at hmin
      have hR4 : R₁.ncard = 4 := by omega
      rw [hR4] at hprod ⊢
      omega
  let AllH := {H : Set (ℙ (ZMod 2) (Fin r → ZMod 2)) | (projGeom (ZMod 2) r).IsHyperplane H}
  have hAll_sub : AllH ⊆ G₁ ∪ R₁ := fun H hH ↦ by
    have hHr : (projGeom (ZMod 2) r).rk H = r - 1 := by
      have := (isHyperplane_iff_rk_add_one_eq_rank.mp hH).2
      rw [projGeom_rank] at this; omega
    rcases projMinimalNonTarget_proper_flat_dichotomy hc hG hH.isFlat hH.ssubset_ground
      (isFlat_nonempty_of_rk_pos (by omega)) with ⟨hGr, _, _⟩ | ⟨hRd, _⟩
    · exact Or.inl ⟨hH, hGr⟩
    · exact Or.inr ⟨hH, hRd⟩
  have hAll_le : AllH.ncard ≤ G₁.ncard + R₁.ncard :=
    (ncard_le_ncard hAll_sub (finite_set_projGeom_subsets _)).trans (ncard_union_le G₁ R₁)
  have hAll_eq : AllH.ncard = 2 ^ r - 1 := by
    rw [projGeom_ncard_hyperplanes (by omega : 1 ≤ r),
      show Fintype.card (ZMod 2) = 2 by decide]
    have hmul := qBinom_succ_self_mul_sub_one 2 (r - 1)
    rw [show r - 1 + 1 = r by omega] at hmul
    omega
  have hpow : 16 ≤ 2 ^ r :=
    (show 16 = 2 ^ 4 by decide) ▸ Nat.pow_le_pow_right (by omega) hr4
  omega

end BinaryElimination

/-! ### 2. Rank Upper Bound `r ≤ 3` for `q`-ary Minimal Non-Targets -/

section QaryRankBound

private lemma twoColoring_compl_no_unif_two {K : Type*} [Field K] [Fintype K] {r : ℕ}
    {G R : Set (ℙ K (Fin r → K))} (hc : TwoColoring (projGeom K r) G R)
    (hno : ∀ m, 2 ≤ m → m + 1 ≤ Fintype.card K →
      ¬ ((projGeom K r) ↾ G).HasInducedRestriction (unif 2 m)) :
    ∀ m, 2 ≤ m → m + 1 ≤ Fintype.card K →
      ¬ ((projGeom K r) ↾ R).HasInducedRestriction (unif 2 m) := by
  intro m hm2 hmq hIR
  obtain ⟨F, hF, hIso⟩ := (hasInducedRestriction_restrict_iff (subset_univ R)).mp hIR
  let L := (projGeom K r).closure (R ∩ F)
  have hL : (projGeom K r).IsFlat L := (projGeom K r).isFlat_closure _
  have hLsub : L ⊆ F :=
    ((projGeom K r).closure_subset_closure inter_subset_right).trans hF.closure.subset
  have hRL : R ∩ L = R ∩ F := Subset.antisymm (inter_subset_inter_right R hLsub)
    fun x hx ↦ ⟨hx.1, (projGeom K r).subset_closure _ (subset_univ _) hx⟩
  rw [← hRL] at hIso
  obtain ⟨eU⟩ := hIso
  have hrkRL : (projGeom K r).rk (R ∩ L) = 2 := by
    have h1 : ((projGeom K r) ↾ (R ∩ L)).rank = 2 :=
      eU.rank_eq.trans ((unif_rank_eq 2 m).trans (Nat.min_eq_right hm2))
    rwa [← rk_ground, restrict_ground_eq, restrict_rk_eq (projGeom K r) Subset.rfl] at h1
  have hrkL : (projGeom K r).rk L = 2 :=
    ((projGeom K r).rk_closure_eq (R ∩ F)).trans (hRL ▸ hrkRL)
  have hLc : L.ncard = Fintype.card K + 1 := projGeom_line_ncard hL hrkL
  have hRLc : (R ∩ L).ncard = m := by
    have h := (eU.ncard_image Subset.rfl).symm
    rwa [eU.image_ground, restrict_ground_eq, unif_ground, ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin] at h
  have hpart : (G ∩ L).ncard + (R ∩ L).ncard = L.ncard := by
    rw [← ncard_union_eq (hc.disjoint.mono inter_subset_left inter_subset_left)
      (projGeom_set_finite _) (projGeom_set_finite _), ← union_inter_distrib_right,
      hc.union_eq, projGeom_ground, univ_inter]
  exact not_two_green_two_red_on_line hc hno hL hrkL (by omega) (by omega)

private lemma exists_corank_two_flat_between {K : Type*} [Field K] [Finite K] {r : ℕ}
    (hr : 2 ≤ r) {E₀ H : Set (ℙ K (Fin r → K))} (hE₀ : (projGeom K r).IsFlat E₀)
    (hH : (projGeom K r).IsHyperplane H) (hss : E₀ ⊂ H) :
    ∃ X, (projGeom K r).IsFlat X ∧ E₀ ⊆ X ∧ X ⊆ H ∧ (projGeom K r).rk X = r - 2 := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let W : Submodule K (Fin r → K) := Submodule.span K (Projectivization.rep '' E₀)
  let U : Submodule K (Fin r → K) := Submodule.span K (Projectivization.rep '' H)
  have hE₀_eq : E₀ = {x | x.rep ∈ W} := by
    rw [← hE₀.closure, projGeom_def, projGeomMatroid_closure_eq]
  have hH_eq : H = {x | x.rep ∈ U} := by
    rw [← hH.isFlat.closure, projGeom_def, projGeomMatroid_closure_eq]
  have hWU : W ≤ U := Submodule.span_mono (image_mono hss.subset)
  have hrkH : (projGeom K r).rk H = r - 1 := by
    have := (isHyperplane_iff_rk_add_one_eq_rank.mp hH).2
    rw [projGeom_rank] at this; omega
  have hrkU : Module.finrank K U = r - 1 := by
    rw [← hrkH, projGeom_def, projGeomMatroid_rk_eq_finrank]
  have hrkW_lt : Module.finrank K W < r - 1 := by
    have hlt := projGeom_rk_lt_of_isFlat_ssubset hE₀ hss
    rwa [hrkH, projGeom_def, projGeomMatroid_rk_eq_finrank] at hlt
  let d := (r - 2) - Module.finrank K W
  let S : Finset (Submodule K (Fin r → K)) := Finset.univ.filter
    fun B ↦ W ≤ B ∧ B ≤ U ∧ Module.finrank K B = Module.finrank K W + d
  have hpos : 0 < S.card := by
    rw [Submodule.card_le_and_le_and_finrank_eq hWU d]
    exact Nat.qBinom_pos (Fintype.card K) (by omega)
  obtain ⟨B, hB⟩ := Finset.card_pos.mp hpos
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hB
  let X : Set (ℙ K (Fin r → K)) := {x | x.rep ∈ B}
  have hX_flat : (projGeom K r).IsFlat X := by
    rw [projGeom_def]; exact projGeomMatroid_isFlat_iff.mpr ⟨B, rfl⟩
  have hrkX : (projGeom K r).rk X = r - 2 := by
    rw [projGeom_def, projGeomMatroid_rk_eq_finrank]
    change Module.finrank K ↥(Submodule.span K (Projectivization.rep '' {x | x.rep ∈ B})) = r - 2
    rw [projGeomMatroid_span_rep_setOf_mem]
    omega
  exact ⟨X, hX_flat, fun x hx ↦ hB.1 (by rwa [hE₀_eq] at hx),
    fun x hx ↦ by rw [hH_eq]; exact hB.2.1 hx, hrkX⟩

private lemma not_four_le_r_of_green_hyperplanes_le_two_q {K : Type*} [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) {r : ℕ} (hr4 : 4 ≤ r) {G R : Set (ℙ K (Fin r → K))}
    (hc : TwoColoring (projGeom K r) G R) (hG : IsMinimalNonTarget (projGeom K r) G)
    (hG₁_le : {H | (projGeom K r).IsHyperplane H ∧ IsGreenFlat (projGeom K r) G H}.ncard ≤
      2 * Fintype.card K) :
    False := by
  set G₁ := {H | (projGeom K r).IsHyperplane H ∧ IsGreenFlat (projGeom K r) G H}
  have hrkG : (projGeom K r).rk G = r := projMinimalNonTarget_rk_eq hG
  have hG₁_ge : r ≤ G₁.ncard := ncard_green_hyperplanes_ge_r (by omega) hrkG
  obtain ⟨H, hH, hHG⟩ := nonempty_of_ncard_ne_zero (by omega : G₁.ncard ≠ 0)
  have hHr : (projGeom K r).rk H = r - 1 := by
    have := (isHyperplane_iff_rk_add_one_eq_rank.mp hH).2
    rw [projGeom_rank] at this; omega
  have hnotGH : ¬ G ⊆ H := fun hsub ↦ by
    have := (projGeom K r).rk_mono hsub; omega
  obtain ⟨z, hzG, hzH⟩ := not_subset.mp hnotGH
  obtain ⟨E₀, hE₀, hE₀_ss, hHE₀_G, _⟩ :
      ∃ E₀, (projGeom K r).IsFlat E₀ ∧ E₀ ⊂ H ∧ H \ E₀ ⊆ G ∧ R ∩ H ⊆ E₀ := by
    rcases projMinimalNonTarget_proper_flat_dichotomy hc hG hH.isFlat hH.ssubset_ground
      (isFlat_nonempty_of_rk_pos (by omega)) with ⟨_, _, hex⟩ | ⟨_, hng⟩
    · exact hex
    · exact (hng hHG).elim
  obtain ⟨X, hX_flat, hE₀X, hXH, hrkX⟩ :=
    exists_corank_two_flat_between (by omega) hE₀ hH hE₀_ss
  have hHX_G : H \ X ⊆ G := (sdiff_subset_sdiff Subset.rfl hE₀X).trans hHE₀_G
  let S := {Y : Set (ℙ K (Fin r → K)) |
    (projGeom K r).IsFlat Y ∧ Y ⊆ H ∧ (projGeom K r).rk Y = r - 2}
  let φ : Set (ℙ K (Fin r → K)) → Set (ℙ K (Fin r → K)) :=
    fun Y ↦ (projGeom K r).closure (insert z Y)
  have hφ_hyp {Y : Set (ℙ K (Fin r → K))} (hY : Y ∈ S) :
      (projGeom K r).IsHyperplane (φ Y) ∧ φ Y ∩ H = Y := by
    have hzY : z ∉ Y := fun hm ↦ hzH (hY.2.1 hm)
    have hHyp : (projGeom K r).IsHyperplane (φ Y) :=
      closure_insert_isHyperplane_of_corank_two (by omega) hY.1 hY.2.2 hzY
    have hne : φ Y ≠ H := fun hEq ↦
      hzH (hEq ▸ (projGeom K r).subset_closure (insert z Y) (subset_univ _) (mem_insert z Y))
    obtain ⟨_, hIntRk⟩ := hyperplane_inter_eq_of_ne (by omega) hHyp hH hne
    have hY_sub : Y ⊆ φ Y ∩ H := subset_inter
      ((subset_insert z Y).trans ((projGeom K r).subset_closure _ (subset_univ _))) hY.2.1
    exact ⟨hHyp, eq_of_isFlat_subset_of_rk_eq hY.1 hY_sub (hIntRk.trans hY.2.2.symm)⟩
  have hφ_mem : ∀ Y ∈ S \ {X}, φ Y ∈ G₁ := by
    rintro Y ⟨hYS, hYX_ne⟩
    obtain ⟨hHyp, _⟩ := hφ_hyp hYS
    have hnotYX : ¬ Y ⊆ X := fun hsub ↦
      hYX_ne (eq_of_isFlat_subset_of_rk_eq hYS.1 hsub (hrkX.trans hYS.2.2.symm)).symm
    have hss_inter : Y ∩ X ⊂ Y :=
      inter_subset_left.ssubset_of_ne fun hEq ↦ hnotYX (hEq ▸ inter_subset_right)
    have hcl_Z : (projGeom K r).closure (Y \ X) = Y := by
      have h := projGeom_closure_sdiff_eq_of_ssubset (hYS.1.inter hX_flat) hYS.1 hss_inter
      have hsdiff_eq : Y \ (Y ∩ X) = Y \ X := by
        ext p; simp only [mem_sdiff, mem_inter_iff]; tauto
      rwa [hsdiff_eq] at h
    have hcl_eq : (projGeom K r).closure (insert z (Y \ X)) = φ Y := by
      refine Subset.antisymm
        ((projGeom K r).closure_subset_closure (insert_subset_insert sdiff_subset)) ?_
      have hY_sub_cl : Y ⊆ (projGeom K r).closure (insert z (Y \ X)) :=
        calc Y = (projGeom K r).closure (Y \ X) := hcl_Z.symm
          _ ⊆ (projGeom K r).closure (insert z (Y \ X)) :=
              (projGeom K r).closure_subset_closure (subset_insert z (Y \ X))
      have hins : insert z Y ⊆ (projGeom K r).closure (insert z (Y \ X)) :=
        insert_subset
          ((projGeom K r).subset_closure _ (subset_univ _) (mem_insert z _)) hY_sub_cl
      exact ((projGeom K r).closure_subset_closure hins).trans
        ((projGeom K r).isFlat_closure _).closure.subset
    have hZ_G : insert z (Y \ X) ⊆ G ∩ φ Y := subset_inter
      (insert_subset hzG ((sdiff_subset_sdiff hYS.2.1 Subset.rfl).trans hHX_G))
      (hcl_eq ▸ (projGeom K r).subset_closure _ (subset_univ _))
    have hrk_Z : (projGeom K r).rk (insert z (Y \ X)) = (projGeom K r).rk (φ Y) := by
      rw [← (projGeom K r).rk_closure_eq (insert z (Y \ X)), hcl_eq]
    refine ⟨hHyp, isGreenFlat_iff.mpr ⟨hHyp.isFlat, le_antisymm
      ((projGeom K r).rk_mono inter_subset_right)
      (hrk_Z ▸ (projGeom K r).rk_mono hZ_G)⟩⟩
  have hφ_inj : InjOn φ (S \ {X}) := fun Y₁ hY₁ Y₂ hY₂ hEq ↦ by
    rw [← (hφ_hyp hY₁.1).2, ← (hφ_hyp hY₂.1).2, hEq]
  have hcard_le : (S \ {X}).ncard ≤ 2 * Fintype.card K := by
    calc (S \ {X}).ncard = (φ '' (S \ {X})).ncard := hφ_inj.ncard_image.symm
      _ ≤ G₁.ncard :=
          ncard_le_ncard (image_subset_iff.mpr hφ_mem) (finite_set_projGeom_subsets _)
      _ ≤ 2 * Fintype.card K := hG₁_le
  set q := Fintype.card K
  have hSc : (S \ {X}).ncard + 1 = qBinom q (r - 1) (r - 2) := by
    have hX_mem : {X} ⊆ S := singleton_subset_iff.mpr ⟨hX_flat, hXH, hrkX⟩
    have h := ncard_union_eq disjoint_sdiff_right (finite_singleton X)
      (finite_set_projGeom_subsets (S \ {X}))
    rw [union_sdiff_cancel hX_mem, ncard_singleton, add_comm,
      projGeom_ncard_corank_two_subset_hyperplane (by omega) hH] at h
    exact h.symm
  have hmul_q : q * (q ^ (r - 2) - 1) = (S \ {X}).ncard * (q - 1) := by
    have hpow1 : 1 ≤ q ^ (r - 2) := Nat.one_le_pow _ _ (by omega)
    have hpow2 : 1 ≤ q ^ (r - 1) := Nat.one_le_pow _ _ (by omega)
    have hqb := qBinom_succ_self_mul_sub_one q (r - 2)
    rw [show r - 2 + 1 = r - 1 by omega, ← hSc] at hqb
    have hpow_eq : q ^ (r - 1) = q * q ^ (r - 2) := by
      rw [show r - 1 = (r - 2) + 1 by omega, pow_succ, mul_comm]
    have lhs_eq : q * (q ^ (r - 2) - 1) + (q - 1) + 1 = q ^ (r - 1) := by
      calc q * (q ^ (r - 2) - 1) + (q - 1) + 1
          = q * (q ^ (r - 2) - 1) + q * 1 := by omega
        _ = q * (q ^ (r - 2) - 1 + 1) := (Nat.mul_add _ _ _).symm
        _ = q ^ (r - 1) := by rw [Nat.sub_add_cancel hpow1, hpow_eq]
    have rhs_eq : (S \ {X}).ncard * (q - 1) + (q - 1) + 1 = q ^ (r - 1) := by
      calc (S \ {X}).ncard * (q - 1) + (q - 1) + 1
          = ((S \ {X}).ncard + 1) * (q - 1) + 1 := by ring
        _ = q ^ (r - 1) - 1 + 1 := by rw [hqb]
        _ = q ^ (r - 1) := Nat.sub_add_cancel hpow2
    have h12 := lhs_eq.trans rhs_eq.symm
    omega
  have hle_mul : q * (q ^ (r - 2) - 1) ≤ q * (2 * (q - 1)) := by
    calc q * (q ^ (r - 2) - 1) = (S \ {X}).ncard * (q - 1) := hmul_q
      _ ≤ (2 * q) * (q - 1) := Nat.mul_le_mul_right _ hcard_le
      _ = q * (2 * (q - 1)) := by ring
  have hpow_le : q ^ (r - 2) - 1 ≤ 2 * (q - 1) :=
    Nat.le_of_mul_le_mul_left hle_mul (by omega)
  have hpow_ge : 3 * q ≤ q ^ (r - 2) := by
    calc 3 * q ≤ q * q := Nat.mul_le_mul_right q hq
      _ = q ^ 2 := (sq q).symm
      _ ≤ q ^ (r - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Over a finite field `K` with `3 ≤ Fintype.card K`, any minimal non-target `G` of `projGeom K r`
has ambient rank `r ≤ 3`. -/
theorem projMinimalNonTarget_qary_r_le_three {K : Type*} [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) {r : ℕ} {G R : Set (ℙ K (Fin r → K))}
    (hc : TwoColoring (projGeom K r) G R) (hG : IsMinimalNonTarget (projGeom K r) G) :
    r ≤ 3 := by
  by_contra hgt
  have hr4 : 4 ≤ r := by omega
  have ⟨_, hmin⟩ := projMinimalNonTarget_green_red_hyperplane_ineq (by omega) hc hG
  set G₁ := {H | (projGeom K r).IsHyperplane H ∧ IsGreenFlat (projGeom K r) G H}
  set R₁ := {H | (projGeom K r).IsHyperplane H ∧ IsRedFlat (projGeom K r) R H}
  change min G₁.ncard R₁.ncard ≤ 2 * Fintype.card K at hmin
  rcases le_total G₁.ncard R₁.ncard with hle | hle
  · rw [Nat.min_eq_left hle] at hmin
    exact not_four_le_r_of_green_hyperplanes_le_two_q hq hr4 hc hG hmin
  · rw [Nat.min_eq_right hle] at hmin
    have hR_min : IsMinimalNonTarget (projGeom K r) R := hc.isMinimalNonTarget_iff.mp hG
    have hR₁_le : {H | (projGeom K r).IsHyperplane H ∧ IsGreenFlat (projGeom K r) R H}.ncard ≤
        2 * Fintype.card K := by
      simpa only [R₁, isRedFlat_iff_isGreenFlat] using hmin
    exact not_four_le_r_of_green_hyperplanes_le_two_q hq hr4 hc.symm hR_min hR₁_le

end QaryRankBound

/-! ### 3. Projective Plane Elimination (`r = 3`) for `q`-ary Minimal Non-Targets -/

section QaryPlaneElimination

private lemma plane_line_props {K : Type*} [Field K] {a b : ℙ K (Fin 3 → K)} (hab : a ≠ b) :
    let L := (projGeom K 3).closure {a, b}
    (projGeom K 3).IsHyperplane L ∧ (projGeom K 3).rk L = 2 ∧ a ∈ L ∧ b ∈ L ∧
      ∀ M, (projGeom K 3).IsFlat M → (projGeom K 3).rk M = 2 → a ∈ M → b ∈ M → M = L := by
  dsimp only
  let L := (projGeom K 3).closure {a, b}
  have hind : (projGeom K 3).Indep {a, b} :=
    (projGeom K 3).indep_of_encard_le_two (subset_univ _) (encard_pair hab).le
  have hrk : (projGeom K 3).rk L = 2 :=
    ((projGeom K 3).rk_closure_eq {a, b}).trans (hind.rk_eq_ncard.trans (ncard_pair hab))
  have hHyp : (projGeom K 3).IsHyperplane L :=
    isHyperplane_iff_rk_add_one_eq_rank.mpr
      ⟨(projGeom K 3).isFlat_closure _, by rw [hrk, projGeom_rank]⟩
  have haL : a ∈ L := (projGeom K 3).subset_closure _ (subset_univ _) (mem_insert a {b})
  have hbL : b ∈ L :=
    (projGeom K 3).subset_closure _ (subset_univ _) (mem_insert_of_mem a (mem_singleton b))
  refine ⟨hHyp, hrk, haL, hbL, fun M hM hrkM haM hbM ↦ ?_⟩
  have hsub : L ⊆ M :=
    ((projGeom K 3).closure_subset_closure (pair_subset haM hbM)).trans hM.closure.subset
  exact eq_of_isFlat_subset_of_rk_eq hHyp.isFlat hsub (hrkM.trans hrk.symm)

private lemma plane_lines_unique_inter {K : Type*} [Field K] [Finite K]
    {L₁ L₂ : Set (ℙ K (Fin 3 → K))} (hL₁ : (projGeom K 3).IsHyperplane L₁)
    (hL₂ : (projGeom K 3).IsHyperplane L₂) (hne : L₁ ≠ L₂) :
    ∃ p, L₁ ∩ L₂ = {p} := by
  let _ : Fintype K := Fintype.ofFinite K
  obtain ⟨hIntF, hIntRk⟩ := hyperplane_inter_eq_of_ne (by omega) hL₁ hL₂ hne
  have hc1 : (L₁ ∩ L₂).ncard = 1 := by
    rw [projGeom_flat_ncard hIntF, hIntRk, show 3 - 2 = 1 from rfl, qBinom_self]
  exact ncard_eq_one.mp hc1

private lemma plane_two_pts_ncard_le_inter {K : Type*} [Field K] [Finite K]
    {S L : Set (ℙ K (Fin 3 → K))} {a b : ℙ K (Fin 3 → K)} (hab : a ≠ b)
    (ha : a ∈ S ∩ L) (hb : b ∈ S ∩ L) : 2 ≤ (S ∩ L).ncard := by
  have h := ncard_le_ncard (pair_subset ha hb) (projGeom_set_finite (S ∩ L))
  rwa [ncard_pair hab] at h

private lemma plane_sdiff_singleton_subset_of_two_inter {K : Type*} [Field K] [Finite K]
    {A B L : Set (ℙ K (Fin 3 → K))} (hc : TwoColoring (projGeom K 3) A B)
    (hno22 : ¬ (2 ≤ (A ∩ L).ncard ∧ 2 ≤ (B ∩ L).ncard))
    (hA2 : 2 ≤ (A ∩ L).ncard) {z : ℙ K (Fin 3 → K)} (hzB : z ∈ B) (hzL : z ∈ L) :
    B ∩ L = {z} ∧ L \ {z} ⊆ A := by
  have hB_eq : B ∩ L = {z} := by
    refine Subset.antisymm (fun w hw ↦ by_contra fun hwz ↦ hno22 ⟨hA2, ?_⟩)
      (singleton_subset_iff.mpr ⟨hzB, hzL⟩)
    exact plane_two_pts_ncard_le_inter (mem_singleton_iff.not.mp hwz) hw ⟨hzB, hzL⟩
  refine ⟨hB_eq, fun y ⟨hyL, hyz⟩ ↦ ?_⟩
  rcases hc.mem_or_mem (mem_univ y) with hyA | hyB
  · exact hyA
  · exact (hyz (hB_eq ▸ ⟨hyB, hyL⟩)).elim

private lemma no_red_on_green_line {K : Type*} [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) {G R L : Set (ℙ K (Fin 3 → K))}
    (hc : TwoColoring (projGeom K 3) G R) (hG : IsMinimalNonTarget (projGeom K 3) G)
    (hno : ∀ m, 2 ≤ m → m + 1 ≤ Fintype.card K →
      ¬ ((projGeom K 3) ↾ G).HasInducedRestriction (unif 2 m))
    (hL : (projGeom K 3).IsHyperplane L) (hLG : IsGreenFlat (projGeom K 3) G L)
    {z : ℙ K (Fin 3 → K)} (hzL : z ∈ L) (hzR : z ∈ R) : False := by
  have hrkL : (projGeom K 3).rk L = 2 := by
    have := (isHyperplane_iff_rk_add_one_eq_rank.mp hL).2
    rw [projGeom_rank] at this; omega
  have hno_line {M : Set (ℙ K (Fin 3 → K))} (hM : (projGeom K 3).IsHyperplane M) :
      ¬ (2 ≤ (G ∩ M).ncard ∧ 2 ≤ (R ∩ M).ncard) := fun ⟨h1, h2⟩ ↦ by
    have hrkM : (projGeom K 3).rk M = 2 := by
      have := (isHyperplane_iff_rk_add_one_eq_rank.mp hM).2
      rw [projGeom_rank] at this; omega
    exact not_two_green_two_red_on_line hc hno hM.isFlat hrkM h1 h2
  have hGL2 : 2 ≤ (G ∩ L).ncard := by
    have hle := (projGeom K 3).rk_le_ncard (projGeom_set_finite (G ∩ L))
    rw [hLG.rk_inter_eq, hrkL] at hle; exact hle
  obtain ⟨hRL_eq, hLz_G⟩ :=
    plane_sdiff_singleton_subset_of_two_inter hc (hno_line hL) hGL2 hzR hzL
  have hrkG : (projGeom K 3).rk G = 3 := projMinimalNonTarget_rk_eq hG
  have hrkR : (projGeom K 3).rk R = 3 := projMinimalNonTarget_rk_compl_eq hc hG
  have hnotRL : ¬ R ⊆ L := fun hsub ↦ by have := (projGeom K 3).rk_mono hsub; omega
  obtain ⟨u, huR, huL⟩ := not_subset.mp hnotRL
  have huz : u ≠ z := fun hEq ↦ huL (hEq ▸ hzL)
  obtain ⟨hLuz_hyp, hrkLuz, huLuz, hzLuz, _⟩ := plane_line_props huz
  have hnotRLuz : ¬ R ⊆ (projGeom K 3).closure {u, z} := fun hsub ↦ by
    have := (projGeom K 3).rk_mono hsub; omega
  obtain ⟨v, hvR, hvLuz⟩ := not_subset.mp hnotRLuz
  have huv : u ≠ v := fun hEq ↦ hvLuz (hEq ▸ huLuz)
  obtain ⟨hL₁, hrkL₁, huL₁, hvL₁, _⟩ := plane_line_props huv
  set L₁ := (projGeom K 3).closure {u, v}
  have hz_not_L₁ : z ∉ L₁ := fun hzL₁ ↦ by
    have hv_notcl : v ∉ (projGeom K 3).closure {u, z} := hvLuz
    have hne_rk : (projGeom K 3).rk (insert v {u, z}) ≠ (projGeom K 3).rk {u, z} := fun heq ↦
      hv_notcl (((projGeom K 3).mem_closure_iff_rk_insert_eq
        ((projGeom K 3).isRkFinite_set _) (mem_univ v)).mpr heq)
    have hrk_uz : (projGeom K 3).rk {u, z} = 2 := by
      rw [← (projGeom K 3).rk_closure_eq {u, z}]; exact hrkLuz
    have hle1 := (projGeom K 3).rk_mono (subset_insert v {u, z})
    have hle2 := (projGeom K 3).rk_mono (insert_subset hvL₁ (pair_subset huL₁ hzL₁))
    omega
  have hL₁_ne_L : L₁ ≠ L := fun hEq ↦ hz_not_L₁ (hEq ▸ hzL)
  obtain ⟨p, hp_inter⟩ := plane_lines_unique_inter hL₁ hL hL₁_ne_L
  have hpL₁ : p ∈ L₁ := (hp_inter ▸ mem_singleton p).1
  have hpL : p ∈ L := (hp_inter ▸ mem_singleton p).2
  have hpz : p ≠ z := fun hEq ↦ hz_not_L₁ (hEq ▸ hpL₁)
  have hpG : p ∈ G := hLz_G ⟨hpL, hpz⟩
  have hRL₁_2 : 2 ≤ (R ∩ L₁).ncard :=
    plane_two_pts_ncard_le_inter huv ⟨huR, huL₁⟩ ⟨hvR, hvL₁⟩
  obtain ⟨hGL₁_eq, hL₁p_R⟩ := plane_sdiff_singleton_subset_of_two_inter hc.symm
    (fun ⟨h1, h2⟩ ↦ hno_line hL₁ ⟨h2, h1⟩) hRL₁_2 hpG hpL₁
  have hnotG_LL₁ : ¬ G ⊆ L ∪ L₁ := fun hsub ↦ by
    have hG_sub_L : G ⊆ L := fun g hgG ↦ (hsub hgG).elim id fun hgL₁ ↦ by
      have hg_p : g = p := mem_singleton_iff.mp (hGL₁_eq ▸ ⟨hgG, hgL₁⟩)
      exact hg_p ▸ hpL
    have := (projGeom K 3).rk_mono hG_sub_L
    omega
  obtain ⟨x, hxG, hx_nLL₁⟩ := not_subset.mp hnotG_LL₁
  have hxL : x ∉ L := fun hm ↦ hx_nLL₁ (Or.inl hm)
  have hxL₁ : x ∉ L₁ := fun hm ↦ hx_nLL₁ (Or.inr hm)
  have hxz : x ≠ z := fun hEq ↦ hxL (hEq ▸ hzL)
  obtain ⟨hL₂, hrkL₂, hxL₂, hzL₂, hL₂_uniq⟩ := plane_line_props hxz
  set L₂ := (projGeom K 3).closure {x, z}
  have hL₂_ne_L₁ : L₂ ≠ L₁ := fun hEq ↦ hxL₁ (hEq ▸ hxL₂)
  obtain ⟨r₀, hr₀_inter⟩ := plane_lines_unique_inter hL₂ hL₁ hL₂_ne_L₁
  have hr₀L₂ : r₀ ∈ L₂ := (hr₀_inter ▸ mem_singleton r₀).1
  have hr₀L₁ : r₀ ∈ L₁ := (hr₀_inter ▸ mem_singleton r₀).2
  have hr₀_ne_p : r₀ ≠ p := fun hEq ↦ by
    have hpL₂ : p ∈ L₂ := hEq ▸ hr₀L₂
    obtain ⟨_, _, _, _, hL_uniq⟩ := plane_line_props hpz
    have hLL₂ : L₂ = L := (hL_uniq L₂ hL₂.isFlat hrkL₂ hpL₂ hzL₂).trans
      (hL_uniq L hL.isFlat hrkL hpL hzL).symm
    exact hxL (hLL₂ ▸ hxL₂)
  have hr₀R : r₀ ∈ R := hL₁p_R ⟨hr₀L₁, hr₀_ne_p⟩
  have hr₀_ne_z : r₀ ≠ z := fun hEq ↦ hz_not_L₁ (hEq ▸ hr₀L₁)
  have hRL₂_2 : 2 ≤ (R ∩ L₂).ncard :=
    plane_two_pts_ncard_le_inter hr₀_ne_z ⟨hr₀R, hr₀L₂⟩ ⟨hzR, hzL₂⟩
  have hpx : p ≠ x := fun hEq ↦ hxL (hEq ▸ hpL)
  obtain ⟨hL₃, hrkL₃, hpL₃, hxL₃, hL₃_uniq⟩ := plane_line_props hpx
  set L₃ := (projGeom K 3).closure {p, x}
  have hGL₃_2 : 2 ≤ (G ∩ L₃).ncard :=
    plane_two_pts_ncard_le_inter hpx ⟨hpG, hpL₃⟩ ⟨hxG, hxL₃⟩
  have hRL₃_le : (R ∩ L₃).ncard ≤ 1 := by
    by_contra hgt; exact hno_line hL₃ ⟨hGL₃_2, by omega⟩
  have hred_outside {w : ℙ K (Fin 3 → K)} (hwR : w ∈ R) (hwL₁ : w ∉ L₁) (hwL₂ : w ∉ L₂) :
      w ∈ R ∩ L₃ := by
    refine ⟨hwR, by_contra fun hwL₃ ↦ ?_⟩
    have hxw : x ≠ w := fun hEq ↦ disjoint_left.mp hc.disjoint hxG (hEq ▸ hwR)
    obtain ⟨hN, hrkN, hxN, hwN, _⟩ := plane_line_props hxw
    set N := (projGeom K 3).closure {x, w}
    have hN_ne_L : N ≠ L := fun hEq ↦ hxL (hEq ▸ hxN)
    have hN_ne_L₁ : N ≠ L₁ := fun hEq ↦ hxL₁ (hEq ▸ hxN)
    obtain ⟨yN, hyN_inter⟩ := plane_lines_unique_inter hN hL hN_ne_L
    obtain ⟨uN, huN_inter⟩ := plane_lines_unique_inter hN hL₁ hN_ne_L₁
    have hyN : yN ∈ N := (hyN_inter ▸ mem_singleton yN).1
    have hyNL : yN ∈ L := (hyN_inter ▸ mem_singleton yN).2
    have huN : uN ∈ N := (huN_inter ▸ mem_singleton uN).1
    have huNL₁ : uN ∈ L₁ := (huN_inter ▸ mem_singleton uN).2
    have hyN_ne_z : yN ≠ z := fun hEq ↦
      hwL₂ ((hL₂_uniq N hN.isFlat hrkN hxN (hEq ▸ hyN)) ▸ hwN)
    have hyNG : yN ∈ G := hLz_G ⟨hyNL, hyN_ne_z⟩
    have hx_ne_yN : x ≠ yN := fun hEq ↦ hxL (hEq ▸ hyNL)
    have huN_ne_p : uN ≠ p := fun hEq ↦
      hwL₃ ((hL₃_uniq N hN.isFlat hrkN (hEq ▸ huN) hxN) ▸ hwN)
    have huNR : uN ∈ R := hL₁p_R ⟨huNL₁, huN_ne_p⟩
    have hw_ne_uN : w ≠ uN := fun hEq ↦ hwL₁ (hEq ▸ huNL₁)
    exact hno_line hN
      ⟨plane_two_pts_ncard_le_inter hx_ne_yN ⟨hxG, hxN⟩ ⟨hyNG, hyN⟩,
       plane_two_pts_ncard_le_inter hw_ne_uN ⟨hwR, hwN⟩ ⟨huNR, huN⟩⟩
  have hL₁_rem_gt : 1 < (L₁ \ {p, r₀}).ncard := by
    have hL₁c : L₁.ncard = Fintype.card K + 1 := projGeom_line_ncard hL₁.isFlat hrkL₁
    have hpr₀_sub : {p, r₀} ⊆ L₁ := pair_subset hpL₁ hr₀L₁
    have h := ncard_union_eq disjoint_sdiff_right (projGeom_set_finite {p, r₀})
      (projGeom_set_finite (L₁ \ {p, r₀}))
    rw [union_sdiff_cancel hpr₀_sub, ncard_pair hr₀_ne_p.symm, hL₁c] at h
    omega
  obtain ⟨r₁, hr₁, r₂, hr₂, hr12⟩ := (one_lt_ncard (projGeom_set_finite _)).mp hL₁_rem_gt
  have hM_has_red_in_L₃ {r_i : ℙ K (Fin 3 → K)} (hri : r_i ∈ L₁ \ {p, r₀}) :
      ∃ w ∈ (projGeom K 3).closure {r_i, z} \ {r_i, z}, w ∈ R ∩ L₃ := by
    have hriL₁ : r_i ∈ L₁ := hri.1
    have hri_ne_p : r_i ≠ p := fun hEq ↦ hri.2 (mem_insert_iff.mpr (Or.inl hEq))
    have hri_ne_r₀ : r_i ≠ r₀ :=
      fun hEq ↦ hri.2 (mem_insert_of_mem p (mem_singleton_iff.mpr hEq))
    have hriR : r_i ∈ R := hL₁p_R ⟨hriL₁, hri_ne_p⟩
    have hri_ne_z : r_i ≠ z := fun hEq ↦ hz_not_L₁ (hEq ▸ hriL₁)
    obtain ⟨hM, hrkM, hriM, hzM, _⟩ := plane_line_props hri_ne_z
    set M := (projGeom K 3).closure {r_i, z}
    have hM_ne_L₁ : M ≠ L₁ := fun hEq ↦ hz_not_L₁ (hEq ▸ hzM)
    have hri_not_L₂ : r_i ∉ L₂ := fun hm ↦
      hri_ne_r₀ (mem_singleton_iff.mp (hr₀_inter ▸ ⟨hm, hriL₁⟩))
    have hM_ne_L₂ : M ≠ L₂ := fun hEq ↦ hri_not_L₂ (hEq ▸ hriM)
    obtain ⟨q₁, hq₁_inter⟩ := plane_lines_unique_inter hM hL₁ hM_ne_L₁
    obtain ⟨q₂, hq₂_inter⟩ := plane_lines_unique_inter hM hL₂ hM_ne_L₂
    have hM_L₁ : M ∩ L₁ = {r_i} := by
      have h : r_i ∈ ({q₁} : Set _) := hq₁_inter ▸ ⟨hriM, hriL₁⟩
      rwa [← mem_singleton_iff.mp h] at hq₁_inter
    have hM_L₂ : M ∩ L₂ = {z} := by
      have h : z ∈ ({q₂} : Set _) := hq₂_inter ▸ ⟨hzM, hzL₂⟩
      rwa [← mem_singleton_iff.mp h] at hq₂_inter
    have hRM_2 : 2 ≤ (R ∩ M).ncard :=
      plane_two_pts_ncard_le_inter hri_ne_z ⟨hriR, hriM⟩ ⟨hzR, hzM⟩
    have hM_rem_gt : 1 < (M \ {r_i, z}).ncard := by
      have hMc : M.ncard = Fintype.card K + 1 := projGeom_line_ncard hM.isFlat hrkM
      have hsub : {r_i, z} ⊆ M := pair_subset hriM hzM
      have h := ncard_union_eq disjoint_sdiff_right (projGeom_set_finite {r_i, z})
        (projGeom_set_finite (M \ {r_i, z}))
      rw [union_sdiff_cancel hsub, ncard_pair hri_ne_z, hMc] at h
      omega
    by_contra! hnone
    have hsub_G : M \ {r_i, z} ⊆ G ∩ M := fun y ⟨hyM, hy_not⟩ ↦ by
      rcases hc.mem_or_mem (mem_univ y) with hyG | hyR
      · exact ⟨hyG, hyM⟩
      · exfalso
        have hyL₁ : y ∉ L₁ := fun hm ↦
          hy_not (mem_insert_iff.mpr (Or.inl (mem_singleton_iff.mp (hM_L₁ ▸ ⟨hyM, hm⟩))))
        have hyL₂ : y ∉ L₂ := fun hm ↦
          hy_not (mem_insert_of_mem _ (mem_singleton_iff.mp (hM_L₂ ▸ ⟨hyM, hm⟩)))
        exact hnone y ⟨hyM, hy_not⟩ (hred_outside hyR hyL₁ hyL₂)
    have hGM_2 : 2 ≤ (G ∩ M).ncard :=
      (by omega : 2 ≤ (M \ {r_i, z}).ncard).trans (ncard_le_ncard hsub_G (projGeom_set_finite _))
    exact hno_line hM ⟨hGM_2, hRM_2⟩
  obtain ⟨w₁, hw₁M₁, hw₁RL₃⟩ := hM_has_red_in_L₃ hr₁
  obtain ⟨w₂, hw₂M₂, hw₂RL₃⟩ := hM_has_red_in_L₃ hr₂
  have hr₁_ne_z : r₁ ≠ z := fun hEq ↦ hz_not_L₁ (hEq ▸ hr₁.1)
  have hr₂_ne_z : r₂ ≠ z := fun hEq ↦ hz_not_L₁ (hEq ▸ hr₂.1)
  obtain ⟨hM₁, _, hr₁M₁, hzM₁, _⟩ := plane_line_props hr₁_ne_z
  obtain ⟨hM₂, _, hr₂M₂, hzM₂, _⟩ := plane_line_props hr₂_ne_z
  set M₁ := (projGeom K 3).closure {r₁, z}
  set M₂ := (projGeom K 3).closure {r₂, z}
  have hM₁_ne_M₂ : M₁ ≠ M₂ := fun hEq ↦ by
    have hM₁_ne_L₁ : M₁ ≠ L₁ := fun h1 ↦ hz_not_L₁ (h1 ▸ hzM₁)
    obtain ⟨q₀, hq₀_inter⟩ := plane_lines_unique_inter hM₁ hL₁ hM₁_ne_L₁
    have h1 : r₁ = q₀ := mem_singleton_iff.mp (hq₀_inter ▸ ⟨hr₁M₁, hr₁.1⟩)
    have h2 : r₂ = q₀ := mem_singleton_iff.mp (hq₀_inter ▸ ⟨hEq ▸ hr₂M₂, hr₂.1⟩)
    exact hr12 (h1.trans h2.symm)
  obtain ⟨q_z, hqz_inter⟩ := plane_lines_unique_inter hM₁ hM₂ hM₁_ne_M₂
  have hqz_eq : z = q_z := mem_singleton_iff.mp (hqz_inter ▸ ⟨hzM₁, hzM₂⟩)
  have hw12_ne : w₁ ≠ w₂ := fun hEq ↦ by
    have hw₁z : w₁ = z := by
      rw [hqz_eq]
      exact mem_singleton_iff.mp (hqz_inter ▸ ⟨hw₁M₁.1, hEq ▸ hw₂M₂.1⟩)
    exact hw₁M₁.2 (mem_insert_of_mem r₁ (mem_singleton_iff.mpr hw₁z))
  have hRL₃_2 : 2 ≤ (R ∩ L₃).ncard := by
    have h := ncard_le_ncard (pair_subset hw₁RL₃ hw₂RL₃) (projGeom_set_finite _)
    rwa [ncard_pair hw12_ne] at h
  omega

/-- Over a finite field `K` with `3 ≤ Fintype.card K`, in the projective plane `projGeom K 3`, no
`2`-coloring `(G, R)` whose green restriction avoids `unif 2 m` (`2 ≤ m`,
`m + 1 ≤ Fintype.card K`) as an induced restriction can make `G` a minimal non-target. -/
theorem not_projMinimalNonTarget_qary_rank_three {K : Type*} [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) {G R : Set (ℙ K (Fin 3 → K))}
    (hc : TwoColoring (projGeom K 3) G R)
    (hno : ∀ m, 2 ≤ m → m + 1 ≤ Fintype.card K →
      ¬ ((projGeom K 3) ↾ G).HasInducedRestriction (unif 2 m)) :
    ¬ IsMinimalNonTarget (projGeom K 3) G := by
  intro hG
  set G₁ := {H | (projGeom K 3).IsHyperplane H ∧ IsGreenFlat (projGeom K 3) G H}
  have hG₁_ge : 3 ≤ G₁.ncard :=
    ncard_green_hyperplanes_ge_r (by omega) (projMinimalNonTarget_rk_eq hG)
  obtain ⟨LG, hLG_hyp, hLG_gr⟩ := nonempty_of_ncard_ne_zero (by omega : G₁.ncard ≠ 0)
  have hR_min : IsMinimalNonTarget (projGeom K 3) R := hc.isMinimalNonTarget_iff.mp hG
  have hnoR := twoColoring_compl_no_unif_two hc hno
  set R₁ := {H | (projGeom K 3).IsHyperplane H ∧ IsGreenFlat (projGeom K 3) R H}
  have hR₁_ge : 3 ≤ R₁.ncard :=
    ncard_green_hyperplanes_ge_r (by omega) (projMinimalNonTarget_rk_eq hR_min)
  obtain ⟨LR, hLR_hyp, hLR_rd⟩ := nonempty_of_ncard_ne_zero (by omega : R₁.ncard ≠ 0)
  have hLG_sub : LG ⊆ G := fun x hxLG ↦
    (hc.mem_or_mem (mem_univ x)).resolve_right
      (no_red_on_green_line hq hc hG hno hLG_hyp hLG_gr hxLG)
  have hLR_sub : LR ⊆ R := fun x hxLR ↦
    (hc.symm.mem_or_mem (mem_univ x)).resolve_right
      (no_red_on_green_line hq hc.symm hR_min hnoR hLR_hyp hLR_rd hxLR)
  have hrkLG : (projGeom K 3).rk LG = 2 := by
    have := (isHyperplane_iff_rk_add_one_eq_rank.mp hLG_hyp).2
    rw [projGeom_rank] at this; omega
  obtain ⟨p, hpLG, hpLR⟩ := line_inter_hyperplane_nonempty hLG_hyp.isFlat hrkLG hLR_hyp
  exact disjoint_left.mp hc.disjoint (hLG_sub hpLG) (hLR_sub hpLR)

/-- Over a finite field `K` with `3 ≤ Fintype.card K`, no `2`-coloring `(G, R)` of `projGeom K r`
whose green restriction avoids `unif 2 m` (`2 ≤ m`, `m + 1 ≤ Fintype.card K`) as an induced
restriction can make `G` a minimal non-target. -/
theorem not_projMinimalNonTarget_qary_of_no_unif_two {K : Type*} [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) {r : ℕ} {G R : Set (ℙ K (Fin r → K))}
    (hc : TwoColoring (projGeom K r) G R)
    (hno : ∀ m, 2 ≤ m → m + 1 ≤ Fintype.card K →
      ¬ ((projGeom K r) ↾ G).HasInducedRestriction (unif 2 m)) :
    ¬ IsMinimalNonTarget (projGeom K r) G := by
  intro hG
  have hr_ge : 3 ≤ r := projMinimalNonTarget_three_le_r_of_no_unif_two hG hno
  have hr_le : r ≤ 3 := projMinimalNonTarget_qary_r_le_three hq hc hG
  obtain rfl : r = 3 := by omega
  exact not_projMinimalNonTarget_qary_rank_three hq hc hno hG

end QaryPlaneElimination

/-! ### 4. Minimal Non-Target Extraction and Main Projective Target Characterizations -/

section MainTheorems

/-- Every non-target subset `G ⊆ M.E` of a finite-rank matroid `M` restricts to a minimal
non-target `G ∩ F` on some flat `F` of `M`. -/
theorem exists_minimalNonTarget_flat_of_not_isFlatTarget {α : Type*} {M : Matroid α}
    [RankFinite M] {G : Set α} (hGE : G ⊆ M.E) (hnot : ¬ IsFlatTarget M G) :
    ∃ F, M.IsFlat F ∧ IsMinimalNonTarget (M ↾ F) (G ∩ F) := by
  have haux : ∀ (n : ℕ) {F : Set α}, M.IsFlat F → ¬ IsFlatTarget (M ↾ F) (G ∩ F) →
      M.rk F = n → ∃ K, M.IsFlat K ∧ IsMinimalNonTarget (M ↾ K) (G ∩ K) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro F hF hnF hrk
      by_cases hmin : IsMinimalNonTarget (M ↾ F) (G ∩ F)
      · exact ⟨F, hF, hmin⟩
      · rw [isMinimalNonTarget_iff] at hmin
        push Not at hmin
        have hsubE : G ∩ F ⊆ (M ↾ F).E := by rw [restrict_ground_eq]; exact inter_subset_right
        obtain ⟨K, hKF, hKss, hnK⟩ := hmin hsubE hnF
        rw [restrict_ground_eq] at hKss
        have hK : M.IsFlat K := hF.of_isFlat_restrict hKF
        rw [restrict_restrict_eq M hKss.subset, inter_assoc,
          inter_eq_self_of_subset_right hKss.subset] at hnK
        obtain ⟨e, heF, heK⟩ := exists_of_ssubset hKss
        have heE : e ∈ M.E := hF.subset_ground heF
        have hnotcl : e ∉ M.closure K := by rwa [hK.closure]
        have hne_rk : M.rk (insert e K) ≠ M.rk K := fun heq ↦
          hnotcl ((M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set K) heE).mpr heq)
        have hlt : M.rk K < n := by
          rw [← hrk]
          exact lt_of_lt_of_le (lt_of_le_of_ne (M.rk_mono (subset_insert e K)) hne_rk.symm)
            (M.rk_mono (insert_subset heF hKss.subset))
        exact ih (M.rk K) hlt hK hnK rfl
  refine haux (M.rk M.E) M.ground_isFlat ?_ rfl
  rwa [restrict_ground_eq_self, inter_eq_self_of_subset_left hGE]

private lemma iso_restrict_image_eq {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {K A : Set α} (hKE : K ⊆ M.E) (hAK : A ⊆ K) :
    (e.restrict hKE).image A = e.image A := by
  ext y
  simp only [Iso.image_def]
  constructor
  · rintro ⟨_, ⟨⟨x, hxK⟩, hxA, rfl⟩, rfl⟩
    exact ⟨e.toEquiv ⟨x, hKE hxK⟩, ⟨⟨x, hKE hxK⟩, hxA, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨x, _⟩, hxA, rfl⟩, rfl⟩
    exact ⟨(e.restrict hKE).toEquiv ⟨x, hAK hxA⟩, ⟨⟨x, hAK hxA⟩, hxA, rfl⟩, rfl⟩

private lemma iso_isMinimalNonTarget_image {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {A : Set α} (hmin : IsMinimalNonTarget M A) :
    IsMinimalNonTarget N (e.image A) := by
  refine isMinimalNonTarget_iff.mpr ⟨e.image_subset_ground A,
    fun ht ↦ hmin.not_isFlatTarget ((isFlatTarget_iso_image_iff e hmin.subset_ground).mp ht),
    fun K hK hKss ↦ ?_⟩
  let K₀ := e.symm.image K
  have hK₀E : K₀ ⊆ M.E := e.symm.image_subset_ground K
  have hK₀_flat : M.IsFlat K₀ := (e.symm.isFlat_image_iff hK.subset_ground).mpr hK
  have heK₀ : e.image K₀ = K := e.image_symm_image hK.subset_ground
  have hK₀_ss : K₀ ⊂ M.E := hK₀E.ssubset_of_ne fun hEq ↦
    hKss.ne (heK₀ ▸ hEq ▸ e.image_ground)
  have ht₀ : IsFlatTarget (M ↾ K₀) (A ∩ K₀) := hmin.inter_flat hK₀_flat hK₀_ss
  have he_inter : e.image (A ∩ K₀) = e.image A ∩ K := by
    ext y
    constructor
    · intro hy
      refine ⟨e.image_mono inter_subset_left hy, heK₀ ▸ e.image_mono inter_subset_right hy⟩
    · rintro ⟨hyA, hyK⟩
      have hyE : y ∈ N.E := hK.subset_ground hyK
      have hxA : e.symm.image {y} ⊆ A := by
        have h1 := e.symm.image_mono (singleton_subset_iff.mpr hyA)
        rwa [e.symm_image_image hmin.subset_ground] at h1
      have hxK₀ : e.symm.image {y} ⊆ K₀ := e.symm.image_mono (singleton_subset_iff.mpr hyK)
      have hsub := e.image_mono (subset_inter hxA hxK₀)
      rwa [e.image_symm_image (singleton_subset_iff.mpr hyE), singleton_subset_iff] at hsub
  have ht₁ := isFlatTarget_iso_image (e.restrict hK₀E) ht₀
  rwa [iso_restrict_image_eq e hK₀E inter_subset_right, he_inter, heK₀] at ht₁

private lemma exists_minimalNonTarget_projGeom_of_not_isFlatTarget
    {K : Type*} [Field K] [Finite K] {r : ℕ} {G : Set (ℙ K (Fin r → K))}
    (hnot : ¬ IsFlatTarget (projGeom K r) G) :
    ∃ (d : ℕ) (G' R' : Set (ℙ K (Fin d → K))),
      TwoColoring (projGeom K d) G' R' ∧
      IsMinimalNonTarget (projGeom K d) G' ∧
      ((projGeom K r) ↾ G).HasInducedRestriction ((projGeom K d) ↾ G') := by
  obtain ⟨F, hF, hminF⟩ := exists_minimalNonTarget_flat_of_not_isFlatTarget (subset_univ G) hnot
  set d := (projGeom K r).rk F
  obtain ⟨e⟩ := projGeom_restrict_flat_isIso hF
  let G' := e.image (G ∩ F)
  let R' := (projGeom K d).E \ G'
  have hGF_sub : G ∩ F ⊆ ((projGeom K r) ↾ F).E := by
    rw [restrict_ground_eq]; exact inter_subset_right
  have hIso_res : (((projGeom K r) ↾ G) ↾ (G ∩ F)).IsIso ((projGeom K d) ↾ G') := by
    rw [restrict_restrict_eq (projGeom K r) inter_subset_left,
      ← restrict_restrict_eq (projGeom K r) inter_subset_right]
    exact ⟨e.restrict hGF_sub⟩
  refine ⟨d, G', R', TwoColoring.of_compl_left (M := projGeom K d) (subset_univ G'),
    iso_isMinimalNonTarget_image e hminF,
    hasInducedRestriction_iff.mpr ⟨G ∩ F, hF.restrict_inter (subset_univ G), hIso_res⟩⟩

/-- For any `2`-coloring `(G, R)` of `projGeom (ZMod 2) r`, `G` is a projective target if and only
if `(projGeom (ZMod 2) r) ↾ G` contains neither the claw `unif 3 3` nor the anti-claw
`(unif 2 3).sum (unif 1 1)` as an induced restriction. -/
theorem binaryProjTarget_iff {r : ℕ} {G R : Set (ℙ (ZMod 2) (Fin r → ZMod 2))}
    (hc : TwoColoring (projGeom (ZMod 2) r) G R) :
    IsFlatTarget (projGeom (ZMod 2) r) G ↔
      ¬ ((projGeom (ZMod 2) r) ↾ G).HasInducedRestriction (unif 3 3) ∧
      ¬ ((projGeom (ZMod 2) r) ↾ G).HasInducedRestriction ((unif 2 3).sum (unif 1 1)) := by
  refine ⟨fun hG ↦ ⟨binaryProjTarget_not_hasInducedRestriction_claw hc hG,
    binaryProjTarget_not_hasInducedRestriction_anticlaw hc hG⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  by_contra hnot
  obtain ⟨d, G', R', hc', hmin', hIR⟩ :=
    exists_minimalNonTarget_projGeom_of_not_isFlatTarget hnot
  exact not_projMinimalNonTarget_binary_of_claw_anticlaw_free hc'
    (fun h ↦ h1 (hIR.trans h)) (fun h ↦ h2 (hIR.trans h)) hmin'

/-- Over any finite field `K` with `3 ≤ Fintype.card K` and any `2`-coloring `(G, R)` of
`projGeom K r`, `G` is a projective target if and only if `(projGeom K r) ↾ G` contains none of
`unif 2 m` (`2 ≤ m`, `m + 1 ≤ Fintype.card K`) as an induced restriction. -/
theorem qaryProjTarget_iff {K : Type*} [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) {r : ℕ} {G R : Set (ℙ K (Fin r → K))}
    (hc : TwoColoring (projGeom K r) G R) :
    IsFlatTarget (projGeom K r) G ↔
      ∀ m, 2 ≤ m → m + 1 ≤ Fintype.card K →
        ¬ ((projGeom K r) ↾ G).HasInducedRestriction (unif 2 m) := by
  refine ⟨fun hG m hm2 hmq ↦ qaryProjTarget_not_hasInducedRestriction hc hG hm2 hmq,
    fun hno ↦ ?_⟩
  by_contra hnot
  obtain ⟨d, G', R', hc', hmin', hIR⟩ :=
    exists_minimalNonTarget_projGeom_of_not_isFlatTarget hnot
  exact not_projMinimalNonTarget_qary_of_no_unif_two hq hc'
    (fun m hm2 hmq h ↦ hno m hm2 hmq (hIR.trans h)) hmin'

/-- Excluded-induced-minor characterization of binary projective targets: for any `2`-coloring
`(G, R)` of `projGeom (ZMod 2) r`, `G` is a projective target if and only if
`(projGeom (ZMod 2) r) ↾ G` has neither `unif 3 3` nor `(unif 2 3).sum (unif 1 1)` as an induced
minor. -/
theorem binaryProjTarget_iff_no_hasInducedMinor {r : ℕ}
    {G R : Set (ℙ (ZMod 2) (Fin r → ZMod 2))}
    (hc : TwoColoring (projGeom (ZMod 2) r) G R) :
    IsFlatTarget (projGeom (ZMod 2) r) G ↔
      ¬ ((projGeom (ZMod 2) r) ↾ G).HasInducedMinor (unif 3 3) ∧
      ¬ ((projGeom (ZMod 2) r) ↾ G).HasInducedMinor ((unif 2 3).sum (unif 1 1)) := by
  refine ⟨fun hG ↦ ⟨fun hIM ↦ ?_, fun hIM ↦ ?_⟩, fun ⟨h1, h2⟩ ↦
    (binaryProjTarget_iff hc).mpr
      ⟨fun hIR ↦ h1 hIR.hasInducedMinor, fun hIR ↦ h2 hIR.hasInducedMinor⟩⟩
  · obtain ⟨s, G', hG', hIso⟩ := projTarget_closed_under_inducedMinor hG hIM
    exact binaryProjTarget_not_hasInducedRestriction_claw
      (TwoColoring.of_compl_left (M := projGeom (ZMod 2) s) (subset_univ G')) hG'
      hIso.hasInducedRestriction
  · obtain ⟨s, G', hG', hIso⟩ := projTarget_closed_under_inducedMinor hG hIM
    exact binaryProjTarget_not_hasInducedRestriction_anticlaw
      (TwoColoring.of_compl_left (M := projGeom (ZMod 2) s) (subset_univ G')) hG'
      hIso.hasInducedRestriction

/-- Over a finite field `K`, no projective target `(projGeom K r) ↾ G` admits an induced minor
isomorphic to `unif 2 m` for `2 ≤ m` and `m + 1 ≤ Fintype.card K`. -/
theorem qaryProjTarget_not_hasInducedMinor_of_isIso {K : Type*} [Field K] [Fintype K]
    {β : Type*} {r m : ℕ} {G : Set (ℙ K (Fin r → K))}
    {N : Matroid β} (hG : IsFlatTarget (projGeom K r) G) (hm2 : 2 ≤ m)
    (hmq : m + 1 ≤ Fintype.card K) (hIso : N.IsIso (unif 2 m)) :
    ¬ ((projGeom K r) ↾ G).HasInducedMinor N := by
  intro hIM
  obtain ⟨s, G', hG', hIso'⟩ := projTarget_closed_under_inducedMinor hG hIM
  exact qaryProjTarget_not_hasInducedRestriction
    (TwoColoring.of_compl_left (M := projGeom K s) (subset_univ G')) hG' hm2 hmq
    (hIso'.trans hIso).hasInducedRestriction

/-- Excluded-induced-minor characterization of `q`-ary projective targets (`3 ≤ Fintype.card K`):
`G` is a projective target of `projGeom K r` if and only if `(projGeom K r) ↾ G` avoids every
rank-`2` uniform matroid on `m` elements (`2 ≤ m`, `m + 1 ≤ Fintype.card K`) as an induced
minor. -/
theorem qaryProjTarget_iff_no_hasInducedMinor {K : Type*} [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) {r : ℕ} {G R : Set (ℙ K (Fin r → K))}
    (hc : TwoColoring (projGeom K r) G R) :
    IsFlatTarget (projGeom K r) G ↔
      ∀ m, 2 ≤ m → m + 1 ≤ Fintype.card K →
        ¬ ((projGeom K r) ↾ G).HasInducedMinor (unif 2 m) := by
  refine ⟨fun hG m hm2 hmq ↦ qaryProjTarget_not_hasInducedMinor_of_isIso hG hm2 hmq (isIso_refl _),
    fun hno ↦ (qaryProjTarget_iff hq hc).mpr fun m hm2 hmq hIR ↦
      hno m hm2 hmq hIR.hasInducedMinor⟩

end MainTheorems

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete intended-domain witness in `projGeom (ZMod 2) 4` exhibiting both a nontrivial
two-shell projective target (avoiding the claw and anti-claw as induced restrictions and minors)
and a nontrivial non-target `2`-coloring realizing `unif 3 3` as an induced restriction. -/
theorem binaryProjTarget_projGeom_four_witness :
    (∃ G R : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2)),
      TwoColoring (projGeom (ZMod 2) 4) G R ∧ G.Nonempty ∧ G ≠ Set.univ ∧
      IsFlatTarget (projGeom (ZMod 2) 4) G ∧
      ¬ ((projGeom (ZMod 2) 4) ↾ G).HasInducedMinor (unif 3 3) ∧
      ¬ ((projGeom (ZMod 2) 4) ↾ G).HasInducedMinor ((unif 2 3).sum (unif 1 1))) ∧
    (∃ G R : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2)),
      TwoColoring (projGeom (ZMod 2) 4) G R ∧ G.Nonempty ∧ G ≠ Set.univ ∧
      ((projGeom (ZMod 2) 4) ↾ G).HasInducedRestriction (unif 3 3) ∧
      ¬ IsFlatTarget (projGeom (ZMod 2) 4) G) := by
  let v₀ : Fin 4 → ZMod 2 := ![1, 0, 0, 0]
  let v₁ : Fin 4 → ZMod 2 := ![0, 1, 0, 0]
  let v₂ : Fin 4 → ZMod 2 := ![0, 0, 1, 0]
  have hv₀ : v₀ ≠ 0 := fun h ↦ by simpa [v₀] using congrFun h 0
  have hv₁ : v₁ ≠ 0 := fun h ↦ by simpa [v₁] using congrFun h 1
  have hv₂ : v₂ ≠ 0 := fun h ↦ by simpa [v₂] using congrFun h 2
  let p₀ : ℙ (ZMod 2) (Fin 4 → ZMod 2) := Projectivization.mk (ZMod 2) v₀ hv₀
  let p₁ : ℙ (ZMod 2) (Fin 4 → ZMod 2) := Projectivization.mk (ZMod 2) v₁ hv₁
  let p₂ : ℙ (ZMod 2) (Fin 4 → ZMod 2) := Projectivization.mk (ZMod 2) v₂ hv₂
  have hrep {v : Fin 4 → ZMod 2} (hv : v ≠ 0) :
      (Projectivization.mk (ZMod 2) v hv).rep = v := by
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 2) v hv
    have hc1 : c = 1 := by fin_cases c; rfl
    simpa [hc1] using hc.symm
  have hp₀_rep : p₀.rep = v₀ := hrep hv₀
  have hp₁_rep : p₁.rep = v₁ := hrep hv₁
  have hp₂_rep : p₂.rep = v₂ := hrep hv₂
  refine ⟨?_, ?_⟩
  · let U₀ : Submodule (ZMod 2) (Fin 4 → ZMod 2) := LinearMap.ker (LinearMap.proj (R := ZMod 2) 0)
    let H₀ : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2)) := {x | x.rep ∈ U₀}
    have hH₀_flat : (projGeom (ZMod 2) 4).IsFlat H₀ := by
      rw [projGeom_def]; exact projGeomMatroid_isFlat_iff.mpr ⟨U₀, rfl⟩
    have hp₁_H₀ : p₁ ∈ H₀ := by change p₁.rep 0 = 0; rw [hp₁_rep]; rfl
    have hp₂_H₀ : p₂ ∈ H₀ := by change p₂.rep 0 = 0; rw [hp₂_rep]; rfl
    have hp₁_ne_p₂ : p₁ ≠ p₂ := fun h ↦ by
      have hc := congrArg (fun p ↦ p.rep 1) h
      rw [hp₁_rep, hp₂_rep] at hc; exact absurd hc (by decide)
    let F : ℕ → Set (ℙ (ZMod 2) (Fin 4 → ZMod 2)) :=
      fun i ↦ if i = 0 then ∅ else if i = 1 then {p₁} else if i = 2 then H₀ else Set.univ
    have hF_seq : IsNestedFlatSeq (projGeom (ZMod 2) 4) F 3 := by
      refine isNestedFlatSeq_iff.mpr ⟨rfl, rfl, fun i j hij _ ↦ ?_, fun i _ ↦ ?_⟩
      · dsimp only [F]
        split_ifs <;> [exact Subset.rfl; exact empty_subset _; exact empty_subset _;
          exact empty_subset _; omega; exact Subset.rfl; exact singleton_subset_iff.mpr hp₁_H₀;
          exact subset_univ _; omega; omega; exact Subset.rfl; exact subset_univ _;
          omega; omega; omega; exact Subset.rfl]
      · dsimp only [F]
        split_ifs
        · exact projGeom_isFlat_empty (ZMod 2) 4
        · exact (simple_iff_isFlat_empty_and_singleton.mp inferInstance).2 p₁ (mem_univ p₁)
        · exact hH₀_flat
        · exact (projGeom (ZMod 2) 4).ground_isFlat
    let G_t := nestedUnion F 3
    have hG_target : IsFlatTarget (projGeom (ZMod 2) 4) G_t :=
      isFlatTarget_iff.mpr ⟨3, F, hF_seq, rfl⟩
    let hc_t := TwoColoring.of_compl_left (M := projGeom (ZMod 2) 4) (subset_univ G_t)
    have hp₁_Gt : p₁ ∈ G_t := sdiff_subset_nestedUnion_of_even (i := 0) (by omega) Even.zero
      ⟨mem_singleton p₁, notMem_empty _⟩
    have hp₂_not_Gt : p₂ ∉ G_t := by
      rw [mem_nestedUnion_iff]
      rintro ⟨i, hi3, ⟨t, rfl⟩, hx⟩
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · exact hp₁_ne_p₂ (mem_singleton_iff.mp (by simpa [F] using hx.1)).symm
      · exact (by simpa [F] using hx.2 : p₂ ∉ H₀) hp₂_H₀
    obtain ⟨hno1, hno2⟩ := (binaryProjTarget_iff_no_hasInducedMinor hc_t).mp hG_target
    exact ⟨G_t, (projGeom (ZMod 2) 4).E \ G_t, hc_t, ⟨p₁, hp₁_Gt⟩,
      fun hEq ↦ hp₂_not_Gt (hEq ▸ mem_univ p₂), hG_target, hno1, hno2⟩
  · let G_n : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2)) := {p₀, p₁, p₂}
    let v₃ : Fin 4 → ZMod 2 := ![0, 0, 0, 1]
    have hv₃ : v₃ ≠ 0 := fun h ↦ by simpa [v₃] using congrFun h 3
    let p₃ : ℙ (ZMod 2) (Fin 4 → ZMod 2) := Projectivization.mk (ZMod 2) v₃ hv₃
    have hp₃_rep : p₃.rep = v₃ := hrep hv₃
    have h01 : p₀ ≠ p₁ := fun h ↦ by
      have hc := congrArg (fun p ↦ p.rep 0) h
      rw [hp₀_rep, hp₁_rep] at hc; exact absurd hc (by decide)
    have h02 : p₀ ≠ p₂ := fun h ↦ by
      have hc := congrArg (fun p ↦ p.rep 0) h
      rw [hp₀_rep, hp₂_rep] at hc; exact absurd hc (by decide)
    have h12 : p₁ ≠ p₂ := fun h ↦ by
      have hc := congrArg (fun p ↦ p.rep 1) h
      rw [hp₁_rep, hp₂_rep] at hc; exact absurd hc (by decide)
    have hp₃_not : p₃ ∉ G_n := by
      rintro (h | h | h)
      · have hc := congrArg (fun p ↦ p.rep 3) h
        rw [hp₃_rep, hp₀_rep] at hc; exact absurd hc (by decide)
      · have hc := congrArg (fun p ↦ p.rep 3) h
        rw [hp₃_rep, hp₁_rep] at hc; exact absurd hc (by decide)
      · have hc := congrArg (fun p ↦ p.rep 3) (mem_singleton_iff.mp h)
        rw [hp₃_rep, hp₂_rep] at hc; exact absurd hc (by decide)
    have hGc : G_n.ncard = 3 := ncard_eq_three.mpr ⟨p₀, p₁, p₂, h01, h02, h12, rfl⟩
    have hmem_Gn (u : G_n) : u.1 = p₀ ∨ u.1 = p₁ ∨ u.1 = p₂ := by
      rcases u.2 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (mem_singleton_iff.mp h))
    have hG_ind : (projGeom (ZMod 2) 4).Indep G_n := by
      rw [projGeom_def, projGeomMatroid_indep_iff]
      refine linearIndependent_iff'.mpr fun s g hsum x hx ↦ ?_
      rcases hmem_Gn x with hxp | hxp | hxp
      · have h0 := congrFun hsum 0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
        rw [Finset.sum_eq_single x] at h0
        · rw [hxp, hp₀_rep] at h0; simpa [v₀] using h0
        · intro y _ hyx
          rcases hmem_Gn y with hyp | hyp | hyp
          · exact (hyx (Subtype.ext (hyp.trans hxp.symm))).elim
          · rw [hyp, hp₁_rep]; simp [v₁]
          · rw [hyp, hp₂_rep]; simp [v₂]
        · exact fun hns ↦ (hns hx).elim
      · have h1 := congrFun hsum 1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
        rw [Finset.sum_eq_single x] at h1
        · rw [hxp, hp₁_rep] at h1; simpa [v₁] using h1
        · intro y _ hyx
          rcases hmem_Gn y with hyp | hyp | hyp
          · rw [hyp, hp₀_rep]; simp [v₀]
          · exact (hyx (Subtype.ext (hyp.trans hxp.symm))).elim
          · rw [hyp, hp₂_rep]; simp [v₂]
        · exact fun hns ↦ (hns hx).elim
      · have h2 := congrFun hsum 2
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
        rw [Finset.sum_eq_single x] at h2
        · rw [hxp, hp₂_rep] at h2; simpa [v₂] using h2
        · intro y _ hyx
          rcases hmem_Gn y with hyp | hyp | hyp
          · rw [hyp, hp₀_rep]; simp [v₀]
          · rw [hyp, hp₁_rep]; simp [v₁]
          · exact (hyx (Subtype.ext (hyp.trans hxp.symm))).elim
        · exact fun hns ↦ (hns hx).elim
    let F_n := (projGeom (ZMod 2) 4).closure G_n
    have hGF_eq : G_n ∩ F_n = G_n := inter_eq_self_of_subset_left
      ((projGeom (ZMod 2) 4).subset_closure G_n (subset_univ G_n))
    have : RankFinite ((projGeom (ZMod 2) 4) ↾ G_n) :=
      (restrict_isRestriction (projGeom (ZMod 2) 4) G_n (subset_univ G_n)).rankFinite
    have hrkM : ((projGeom (ZMod 2) 4) ↾ G_n).rank = 3 := by
      rw [← rk_ground, restrict_ground_eq, restrict_rk_eq (projGeom (ZMod 2) 4) Subset.rfl,
        hG_ind.rk_eq_ncard, hGc]
    have hindE : ((projGeom (ZMod 2) 4) ↾ G_n).Indep ((projGeom (ZMod 2) 4) ↾ G_n).E :=
      restrict_indep_iff.mpr ⟨by simpa [restrict_ground_eq] using hG_ind, by simp⟩
    have hIso3 : ((projGeom (ZMod 2) 4) ↾ G_n).IsIso (unif 3 3) := by
      rw [indep_ground_eq_unifOn _ hindE, restrict_ground_eq, hrkM]
      have hU := unifOn_isIso_unif (projGeom_set_finite G_n) 3
      rwa [hGc] at hU
    have hIR : ((projGeom (ZMod 2) 4) ↾ G_n).HasInducedRestriction (unif 3 3) :=
      (hasInducedRestriction_restrict_iff (subset_univ G_n)).mpr
        ⟨F_n, (projGeom (ZMod 2) 4).isFlat_closure G_n, hGF_eq.symm ▸ hIso3⟩
    let hc_n := TwoColoring.of_compl_left (M := projGeom (ZMod 2) 4) (subset_univ G_n)
    exact ⟨G_n, (projGeom (ZMod 2) 4).E \ G_n, hc_n, ⟨p₀, mem_insert _ _⟩,
      fun hEq ↦ hp₃_not (hEq ▸ mem_univ p₃), hIR,
      fun ht ↦ ((binaryProjTarget_iff hc_n).mp ht).1 hIR⟩

/-- Concrete intended-domain witness in `projGeom (ZMod 3) 3` (`3 ≤ Fintype.card (ZMod 3)`)
exhibiting both a nontrivial projective target avoiding `unif 2 2` as an induced restriction and
a nontrivial non-target `2`-coloring realizing `unif 2 2` as an induced restriction. -/
theorem qaryProjTarget_projGeom_three_witness :
    3 ≤ Fintype.card (ZMod 3) ∧
    (∃ G R : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3)),
      TwoColoring (projGeom (ZMod 3) 3) G R ∧ G.Nonempty ∧ G ≠ Set.univ ∧
      IsFlatTarget (projGeom (ZMod 3) 3) G ∧
      ¬ ((projGeom (ZMod 3) 3) ↾ G).HasInducedRestriction (unif 2 2)) ∧
    (∃ G R : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3)),
      TwoColoring (projGeom (ZMod 3) 3) G R ∧ G.Nonempty ∧ G ≠ Set.univ ∧
      ((projGeom (ZMod 3) 3) ↾ G).HasInducedRestriction (unif 2 2) ∧
      ¬ IsFlatTarget (projGeom (ZMod 3) 3) G) := by
  have hq : 3 ≤ Fintype.card (ZMod 3) := by decide
  let v₀ : Fin 3 → ZMod 3 := ![1, 0, 0]
  let v₁ : Fin 3 → ZMod 3 := ![0, 1, 0]
  let v₂ : Fin 3 → ZMod 3 := ![0, 0, 1]
  have hv₀ : v₀ ≠ 0 := fun h ↦ by simpa [v₀] using congrFun h 0
  have hv₁ : v₁ ≠ 0 := fun h ↦ by simpa [v₁] using congrFun h 1
  have hv₂ : v₂ ≠ 0 := fun h ↦ by simpa [v₂] using congrFun h 2
  let q₀ : ℙ (ZMod 3) (Fin 3 → ZMod 3) := Projectivization.mk (ZMod 3) v₀ hv₀
  let q₁ : ℙ (ZMod 3) (Fin 3 → ZMod 3) := Projectivization.mk (ZMod 3) v₁ hv₁
  let q₂ : ℙ (ZMod 3) (Fin 3 → ZMod 3) := Projectivization.mk (ZMod 3) v₂ hv₂
  refine ⟨hq, ?_, ?_⟩
  · let U₀ : Submodule (ZMod 3) (Fin 3 → ZMod 3) := LinearMap.ker (LinearMap.proj (R := ZMod 3) 0)
    let L₀ : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3)) := {x | x.rep ∈ U₀}
    have hL₀_flat : (projGeom (ZMod 3) 3).IsFlat L₀ := by
      rw [projGeom_def]; exact projGeomMatroid_isFlat_iff.mpr ⟨U₀, rfl⟩
    let F : ℕ → Set (ℙ (ZMod 3) (Fin 3 → ZMod 3)) :=
      fun i ↦ if i = 0 then ∅ else if i = 1 then L₀ else Set.univ
    have hF_seq : IsNestedFlatSeq (projGeom (ZMod 3) 3) F 2 := by
      refine isNestedFlatSeq_iff.mpr ⟨rfl, rfl, fun i j hij _ ↦ ?_, fun i _ ↦ ?_⟩
      · dsimp only [F]
        split_ifs <;> [exact Subset.rfl; exact empty_subset _; exact empty_subset _; omega;
          exact Subset.rfl; exact subset_univ _; omega; omega; exact Subset.rfl]
      · dsimp only [F]
        split_ifs
        · exact projGeom_isFlat_empty (ZMod 3) 3
        · exact hL₀_flat
        · exact (projGeom (ZMod 3) 3).ground_isFlat
    have hL₀_eq : L₀ = nestedUnion F 2 := by
      ext x; simp only [mem_nestedUnion_iff]
      refine ⟨fun hx ↦ ⟨0, by omega, Even.zero, by simp [F, hx]⟩,
        fun ⟨i, hi2, ⟨t, ht⟩, hx⟩ ↦ ?_⟩
      obtain rfl : i = 0 := by omega
      simpa [F] using hx.1
    have hL₀_target : IsFlatTarget (projGeom (ZMod 3) 3) L₀ :=
      isFlatTarget_iff.mpr ⟨2, F, hF_seq, hL₀_eq⟩
    let G_t := (projGeom (ZMod 3) 3).E \ L₀
    have hG_target : IsFlatTarget (projGeom (ZMod 3) 3) G_t :=
      (isFlatTarget_compl_iff (subset_univ L₀)).mp hL₀_target
    let hc_t := TwoColoring.of_compl_right (M := projGeom (ZMod 3) 3) (subset_univ L₀)
    have hq₀_not_L₀ : q₀ ∉ L₀ := fun hm ↦ by
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 3) v₀ hv₀
      have h0 : c • (1 : ZMod 3) = 0 := by
        simpa [v₀] using (congrFun hc 0).trans (show q₀.rep 0 = 0 from hm)
      have h10 := congrArg (c⁻¹ • ·) h0
      simp at h10
    have hq₁_L₀ : q₁ ∈ L₀ := by
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 3) v₁ hv₁
      change q₁.rep 0 = 0
      have h0 := congrFun hc.symm 0
      simpa [v₁] using h0
    exact ⟨G_t, L₀, hc_t, ⟨q₀, mem_univ q₀, hq₀_not_L₀⟩,
      fun hEq ↦ (hEq ▸ mem_univ q₁ : q₁ ∈ G_t).2 hq₁_L₀, hG_target,
      (qaryProjTarget_iff hq hc_t).mp hG_target 2 (by omega) (by decide)⟩
  · let G_n : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3)) := {q₀, q₁}
    have h01 : q₀ ≠ q₁ := fun h ↦ by
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' (ZMod 3) _ _ _ _).mp h
      have h0 := congrFun hc 0
      simp [v₀, v₁] at h0
    have hq₂_not : q₂ ∉ G_n := by
      rintro (h | h)
      · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' (ZMod 3) _ _ _ _).mp h
        have h2 := congrFun hc 2
        simp [v₀, v₂] at h2
      · obtain ⟨c, hc⟩ :=
          (Projectivization.mk_eq_mk_iff' (ZMod 3) _ _ _ _).mp (mem_singleton_iff.mp h)
        have h2 := congrFun hc 2
        simp [v₁, v₂] at h2
    have hGc : G_n.ncard = 2 := ncard_pair h01
    have hG_ind : (projGeom (ZMod 3) 3).Indep G_n :=
      (projGeom (ZMod 3) 3).indep_of_encard_le_two (subset_univ _) (encard_pair h01).le
    let F_n := (projGeom (ZMod 3) 3).closure G_n
    have hGF_eq : G_n ∩ F_n = G_n := inter_eq_self_of_subset_left
      ((projGeom (ZMod 3) 3).subset_closure G_n (subset_univ G_n))
    have : ((projGeom (ZMod 3) 3) ↾ G_n).Simple := simple_restrict_projGeom G_n
    have : RankFinite ((projGeom (ZMod 3) 3) ↾ G_n) :=
      (restrict_isRestriction (projGeom (ZMod 3) 3) G_n (subset_univ G_n)).rankFinite
    have hrkM : ((projGeom (ZMod 3) 3) ↾ G_n).rank = 2 := by
      rw [← rk_ground, restrict_ground_eq, restrict_rk_eq (projGeom (ZMod 3) 3) Subset.rfl,
        hG_ind.rk_eq_ncard, hGc]
    have hIso2 : ((projGeom (ZMod 3) 3) ↾ G_n).IsIso (unif 2 2) := by
      have hunif : (projGeom (ZMod 3) 3) ↾ G_n = unifOn G_n 2 := by
        simpa [restrict_ground_eq] using
          simple_rank_two_eq_unifOn ((projGeom (ZMod 3) 3) ↾ G_n) hrkM
      rw [hunif]
      have hU := unifOn_isIso_unif (projGeom_set_finite G_n) 2
      rwa [hGc] at hU
    have hIR : ((projGeom (ZMod 3) 3) ↾ G_n).HasInducedRestriction (unif 2 2) :=
      (hasInducedRestriction_restrict_iff (subset_univ G_n)).mpr
        ⟨F_n, (projGeom (ZMod 3) 3).isFlat_closure G_n, hGF_eq.symm ▸ hIso2⟩
    let hc_n := TwoColoring.of_compl_left (M := projGeom (ZMod 3) 3) (subset_univ G_n)
    exact ⟨G_n, (projGeom (ZMod 3) 3).E \ G_n, hc_n, ⟨q₀, mem_insert _ _⟩,
      fun hEq ↦ hq₂_not (hEq ▸ mem_univ q₂), hIR,
      fun ht ↦ (qaryProjTarget_iff hq hc_n).mp ht 2 (by omega) (by decide) hIR⟩

end NonVacuityWitnesses

end Papers.arxiv_2307_02423
