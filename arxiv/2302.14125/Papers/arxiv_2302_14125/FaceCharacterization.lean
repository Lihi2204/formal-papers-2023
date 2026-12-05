module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Gärtner, Manuel Wettstein, "A Note on
   the Faces of the Dual Koch Arrangement", arXiv:2302.14125 (v1),
   https://arxiv.org/abs/2302.14125v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2302_14125.DualArrangement

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Faces, 1D Boundary Edges, and Geometric Categories of the Dual Koch Arrangement $K^*_s$

This module formalizes the 2-dimensional regions, 1-dimensional boundary walls, edge counts, and
the five geometric face categories of Lemma 1 (`lem:faces`) for the dual Koch arrangement $K^*_s$
from Bernd Gärtner and Manuel Wettstein, *A Note on the Faces of the Dual Koch Arrangement*
(`arXiv:2302.14125v1`).

## Main declarations

- `Papers.arxiv_2302_14125.IsStrictSignVector`
- `Papers.arxiv_2302_14125.edgeFinset`
- `Papers.arxiv_2302_14125.edgeCount`
- `Papers.arxiv_2302_14125.edgeCount_topSign`
- `Papers.arxiv_2302_14125.edgeCount_botSign`
- `Papers.arxiv_2302_14125.hasNoUpperBoundary_faceOfSign_iff`
- `Papers.arxiv_2302_14125.hasNoLowerBoundary_faceOfSign_iff`
- `Papers.arxiv_2302_14125.unboundedLeft_faceOfSign_iff`
- `Papers.arxiv_2302_14125.unboundedRight_faceOfSign_iff`
- `Papers.arxiv_2302_14125.isBounded_faceOfSign_iff`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.14125v1`, Section "The dual
Koch arrangement", , lines 136–146).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_14125

open Bornology EuclideanSpace Finset HyperplaneArrangement

/-! ### 4. 2D faces (regions) and 1D boundary edges of $K^*_s$ -/
/-- A sign vector $\sigma : \mathrm{KochIndex} s \to \mathrm{SignType}$ is strict if
$\sigma(i) \ne 0$ for every line $i$. -/
def IsStrictSignVector {s : ℕ} (σ : KochIndex s → SignType) : Prop := ∀ i : KochIndex s, σ i ≠ 0
instance instDecidableIsStrictSignVector {s : ℕ} (σ : KochIndex s → SignType) :
    Decidable (IsStrictSignVector σ) := by unfold IsStrictSignVector; infer_instance
lemma IsStrictSignVector.eq_one_or_neg_one {s : ℕ} {σ : KochIndex s → SignType}
    (hσ : IsStrictSignVector σ) (i : KochIndex s) : σ i = 1 ∨ σ i = -1 := by
  have h := hσ i; cases hval : σ i with
  | zero => exact (h hval).elim
  | pos => exact Or.inl rfl
  | neg => exact Or.inr rfl
private lemma sign_add_eq_of_abs_lt {a b : ℝ} {c : SignType} (hc : c = 1 ∨ c = -1)
    (ha : SignType.sign a = c) (hb : |b| < |a|) : SignType.sign (a + b) = c := by
  rcases hc with rfl | rfl
  · rw [sign_eq_one_iff] at ha ⊢; rw [abs_of_pos ha] at hb; linarith [(abs_lt.mp hb).1]
  · rw [sign_eq_neg_one_iff] at ha ⊢; rw [abs_of_neg ha] at hb; linarith [(abs_lt.mp hb).2]
private lemma exists_pos_mul_lt_abs {s : ℕ} (f g : KochIndex s → ℝ) (hg : ∀ i, g i ≠ 0) :
    ∃ δ > 0, ∀ i : KochIndex s, |f i| * δ < |g i| := by
  let rad : KochIndex s → ℝ := fun i ↦ |g i| / (|f i| + 1)
  let S : Finset ℝ := insert 1 (Finset.univ.image rad)
  have hmin : 0 < S.min' (Finset.insert_nonempty 1 _) := by
    rw [Finset.lt_min'_iff]; rintro r hr; rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr'
      exact div_pos (abs_pos.mpr (hg i)) (by positivity)
  refine ⟨S.min' (Finset.insert_nonempty 1 _) / 2, half_pos hmin, fun i ↦ ?_⟩
  have hlt : S.min' (Finset.insert_nonempty 1 _) / 2 < rad i :=
    lt_of_lt_of_le (half_lt_self hmin) (Finset.min'_le S (rad i)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rad (Finset.mem_univ i))))
  have h1 := (lt_div_iff₀ (by positivity : 0 < |f i| + 1)).mp hlt; nlinarith [abs_nonneg (f i)]
/-- Canonical linear equivalence `(Fin 2 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fin2ToEuclidean : (Fin 2 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap
lemma fin2ToEuclidean_injective : Function.Injective fin2ToEuclidean :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.injective
/-- A nonempty stratum `faceOfSign (dualKochArrangement ε s) σ` has affine dimension `2` iff `σ` is
strict (`∀ i, σ i ≠ 0`). -/
theorem faceDim_faceOfSign_eq_two_iff {ε : ℕ → ℝ} {s : ℕ} {σ : KochIndex s → SignType}
    (hne : (faceOfSign (dualKochArrangement ε s) σ).Nonempty) :
    faceDim (faceOfSign (dualKochArrangement ε s) σ) = 2 ↔ IsStrictSignVector σ := by
  refine ⟨fun hdim i hzero ↦ ?_, fun hstrict ↦ ?_⟩
  · have hle : vectorSpan ℝ (faceOfSign (dualKochArrangement ε s) σ) ≤
        LinearMap.ker (dualKochArrangement ε s i).1 := fun v hv ↦
      map_eq_zero_of_mem_vectorSpan_faceOfSign (dualKochArrangement ε s) σ hzero hv
    have hnot_top : LinearMap.ker (dualKochArrangement ε s i).1 ≠ ⊤ := fun htop ↦ by
      have hmem : mkPoint2 0 1 ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) := trivial
      rw [← htop] at hmem
      change dualLinearForm (kochPoint ε s i) (mkPoint2 0 1) = 0 at hmem; simp at hmem
    have hlt := (Submodule.finrank_mono hle).trans_lt (Submodule.finrank_lt hnot_top)
    rw [finrank_euclideanSpace_fin] at hlt
    change faceDim (faceOfSign (dualKochArrangement ε s) σ) < 2 at hlt; omega
  · obtain ⟨x₀, hx₀⟩ := hne
    have hle2 : faceDim (faceOfSign (dualKochArrangement ε s) σ) ≤ 2 := by
      simpa [finrank_euclideanSpace_fin] using
        faceDim_le_finrank (faceOfSign (dualKochArrangement ε s) σ)
    have hge2 : 2 ≤ faceDim (faceOfSign (dualKochArrangement ε s) σ) := by
      refine le_faceDim_of_basis_dirs fin2ToEuclidean_injective hx₀ fun d ↦ ?_
      let v := fin2ToEuclidean (Pi.single d 1)
      obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_pos_mul_lt_abs (fun i ↦ (dualKochArrangement ε s i).1 v)
        (fun i ↦ eval (dualKochArrangement ε s i) x₀)
        (fun i h0 ↦ hstrict i (by
          have hxi : SignType.sign (eval (dualKochArrangement ε s i) x₀) = σ i := congrFun hx₀ i
          rw [h0, sign_zero] at hxi; exact hxi.symm))
      refine ⟨δ, hδ_pos, funext fun i ↦ ?_⟩; rw [signVector_apply, eval_add_smul]
      refine sign_add_eq_of_abs_lt (hstrict.eq_one_or_neg_one i) (congrFun hx₀ i) ?_
      rw [abs_mul, abs_of_pos hδ_pos, mul_comm]; exact hδ_lt i
    omega
/-- A bundled face `F : Face (dualKochArrangement ε s)` has dimension `2` iff its sign vector is
strict. -/
theorem faceDim_eq_two_iff_isStrictSignVector {ε : ℕ → ℝ} {s : ℕ}
    (F : Face (dualKochArrangement ε s)) :
    faceDim F.1 = 2 ↔ IsStrictSignVector (signOfFace (dualKochArrangement ε s) F) := by
  have hF : F.1 = faceOfSign (dualKochArrangement ε s) (signOfFace (dualKochArrangement ε s) F) :=
    (faceOfSign_signOfFace (dualKochArrangement ε s) F).symm
  rw [hF, faceDim_faceOfSign_eq_two_iff (hF ▸ F.2.1)]
/-- The wall sign vector obtained from $\sigma$ by setting the $i$-th line sign to $0$. -/
def wallSign {s : ℕ} (σ : KochIndex s → SignType) (i : KochIndex s) : KochIndex s → SignType :=
  Function.update σ i 0
/-- An index $m \ne i$ imposes a lower bound $\mathrm{interX}(i, m) < x$ along $p_i^*$. -/
def IsLeftBoundIndex {s : ℕ} (σ : KochIndex s → SignType) (i m : KochIndex s) : Prop :=
  (m < i ∧ σ m = 1) ∨ (i < m ∧ σ m = -1)
/-- An index $m' \ne i$ imposes an upper bound $x < \mathrm{interX}(i, m')$ along $p_i^*$. -/
def IsRightBoundIndex {s : ℕ} (σ : KochIndex s → SignType) (i m' : KochIndex s) : Prop :=
  (m' < i ∧ σ m' = -1) ∨ (i < m' ∧ σ m' = 1)
lemma isLeftBoundIndex_iff {s : ℕ} (σ : KochIndex s → SignType) (i m : KochIndex s) :
    IsLeftBoundIndex σ i m ↔ (m < i ∧ σ m = 1) ∨ (i < m ∧ σ m = -1) := Iff.rfl
lemma isRightBoundIndex_iff {s : ℕ} (σ : KochIndex s → SignType) (i m' : KochIndex s) :
    IsRightBoundIndex σ i m' ↔ (m' < i ∧ σ m' = -1) ∨ (i < m' ∧ σ m' = 1) := Iff.rfl
instance instDecidableIsLeftBoundIndex {s : ℕ} (σ : KochIndex s → SignType) (i m : KochIndex s) :
    Decidable (IsLeftBoundIndex σ i m) := by unfold IsLeftBoundIndex; infer_instance
instance instDecidableIsRightBoundIndex {s : ℕ} (σ : KochIndex s → SignType) (i m' : KochIndex s) :
    Decidable (IsRightBoundIndex σ i m') := by unfold IsRightBoundIndex; infer_instance
lemma IsLeftBoundIndex.ne {s : ℕ} {σ : KochIndex s → SignType} {i m : KochIndex s}
    (h : IsLeftBoundIndex σ i m) : m ≠ i :=
  h.elim (fun ⟨hlt, _⟩ ↦ ne_of_lt hlt) (fun ⟨hgt, _⟩ ↦ ne_of_gt hgt)
lemma IsRightBoundIndex.ne {s : ℕ} {σ : KochIndex s → SignType} {i m' : KochIndex s}
    (h : IsRightBoundIndex σ i m') : m' ≠ i :=
  h.elim (fun ⟨hlt, _⟩ ↦ ne_of_lt hlt) (fun ⟨hgt, _⟩ ↦ ne_of_gt hgt)
/-- Every index $m \ne i$ belongs either to `IsLeftBoundIndex σ i` or `IsRightBoundIndex σ i`. -/
lemma isLeftBoundIndex_or_isRightBoundIndex {s : ℕ} {σ : KochIndex s → SignType}
    (hσ : IsStrictSignVector σ) {i m : KochIndex s} (hmi : m ≠ i) :
    IsLeftBoundIndex σ i m ∨ IsRightBoundIndex σ i m := by
  rcases lt_or_gt_of_ne hmi with hlt | hgt <;> rcases hσ.eq_one_or_neg_one m with h1 | h2
  · exact Or.inl (Or.inl ⟨hlt, h1⟩)
  · exact Or.inr (Or.inl ⟨hlt, h2⟩)
  · exact Or.inr (Or.inr ⟨hgt, h1⟩)
  · exact Or.inl (Or.inr ⟨hgt, h2⟩)
/-- Pointwise characterization of membership in the 1D wall `faceOfSign A (wallSign σ i)`. -/
theorem pointOnDualLine_mem_wallSign_iff {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {σ : KochIndex s → SignType} (hσ : IsStrictSignVector σ)
    (i : KochIndex s) (x : ℝ) :
    pointOnDualLine ε s i x ∈ faceOfSign (dualKochArrangement ε s) (wallSign σ i) ↔
      (∀ m : KochIndex s, IsLeftBoundIndex σ i m → interX ε s i m < x) ∧
      (∀ m' : KochIndex s, IsRightBoundIndex σ i m' → x < interX ε s i m') := by
  have hmono := strictMono_kochPoint_x hs hflat; rw [mem_faceOfSign_iff, funext_iff]
  refine ⟨fun h ↦ ⟨fun m hm ↦ ?_, fun m' hm' ↦ ?_⟩, fun ⟨hL, hR⟩ m ↦ ?_⟩
  · have hm_eq := h m; rw [signVector_apply, wallSign, Function.update_of_ne hm.ne,
      eval_pointOnDualLine_eq_mul_sub_interX hs hflat hm.ne] at hm_eq
    rcases hm with ⟨hlt, hσm⟩ | ⟨hgt, hσm⟩
    · rw [hσm, sign_eq_one_iff] at hm_eq; nlinarith [sub_neg.mpr (hmono hlt)]
    · rw [hσm, sign_eq_neg_one_iff] at hm_eq; nlinarith [sub_pos.mpr (hmono hgt)]
  · have hm'_eq := h m'; rw [signVector_apply, wallSign, Function.update_of_ne hm'.ne,
      eval_pointOnDualLine_eq_mul_sub_interX hs hflat hm'.ne] at hm'_eq
    rcases hm' with ⟨hlt, hσm'⟩ | ⟨hgt, hσm'⟩
    · rw [hσm', sign_eq_neg_one_iff] at hm'_eq; nlinarith [sub_neg.mpr (hmono hlt)]
    · rw [hσm', sign_eq_one_iff] at hm'_eq; nlinarith [sub_pos.mpr (hmono hgt)]
  · by_cases hmi : m = i
    · subst hmi; simp [wallSign]
    · rw [signVector_apply, wallSign, Function.update_of_ne hmi,
        eval_pointOnDualLine_eq_mul_sub_interX hs hflat hmi]
      rcases isLeftBoundIndex_or_isRightBoundIndex hσ hmi with hmL | hmR
      · have hlt := hL m hmL; rcases hmL with ⟨hmi_lt, hσm⟩ | ⟨him_lt, hσm⟩
        · rw [hσm, sign_eq_one_iff]; nlinarith [sub_neg.mpr (hmono hmi_lt)]
        · rw [hσm, sign_eq_neg_one_iff]; nlinarith [sub_pos.mpr (hmono him_lt)]
      · have hgt := hR m hmR; rcases hmR with ⟨hmi_lt, hσm⟩ | ⟨him_lt, hσm⟩
        · rw [hσm, sign_eq_neg_one_iff]; nlinarith [sub_neg.mpr (hmono hmi_lt)]
        · rw [hσm, sign_eq_one_iff]; nlinarith [sub_pos.mpr (hmono him_lt)]
/-- Combinatorial condition for $\sigma$ to have a 1D boundary edge along $p_i^*$ in $K^*_s$. -/
def HasEdgeAlong {s : ℕ} (σ : KochIndex s → SignType) (i : KochIndex s) : Prop :=
  ∀ m m' : KochIndex s, IsLeftBoundIndex σ i m → IsRightBoundIndex σ i m' →
    sortedOrderType s i.1 m.1 m'.1 = SignType.sign (m'.1 - m.1)
instance instDecidableHasEdgeAlong {s : ℕ} (σ : KochIndex s → SignType) (i : KochIndex s) :
    Decidable (HasEdgeAlong σ i) := by unfold HasEdgeAlong; infer_instance
/-- The 1D wall `faceOfSign (dualKochArrangement ε s) (wallSign σ i)` is nonempty iff
`HasEdgeAlong σ i`. -/
theorem nonempty_wallSign_iff_hasEdgeAlong {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {σ : KochIndex s → SignType} (hσ : IsStrictSignVector σ)
    (i : KochIndex s) :
    (faceOfSign (dualKochArrangement ε s) (wallSign σ i)).Nonempty ↔ HasEdgeAlong σ i := by
  refine ⟨fun ⟨q, hq⟩ m m' hm hm' ↦ ?_, fun hedge ↦ ?_⟩
  · have hqi : eval (dualKochArrangement ε s i) q = 0 :=
      sign_eq_zero_iff.mp (by simpa [wallSign] using congrFun hq i)
    have hq_eq := (eval_eq_zero_iff_eq_pointOnDualLine ε s i q).mp hqi
    rw [hq_eq, pointOnDualLine_mem_wallSign_iff hs hflat hσ i (q 0)] at hq
    exact (interX_lt_interX_iff_sortedOrderType hs hflat hm.ne hm'.ne).mp
      ((hq.1 m hm).trans (hq.2 m' hm'))
  · let Lset : Finset ℝ :=
      (Finset.univ.filter (fun m : KochIndex s ↦ IsLeftBoundIndex σ i m)).image (interX ε s i)
    let Rset : Finset ℝ :=
      (Finset.univ.filter (fun m' : KochIndex s ↦ IsRightBoundIndex σ i m')).image (interX ε s i)
    have hLR : ∀ a ∈ Lset, ∀ b ∈ Rset, a < b := by
      rintro a ha b hb; rcases Finset.mem_image.mp ha with ⟨m, hm, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨m', hm', rfl⟩
      have hmL : IsLeftBoundIndex σ i m := (Finset.mem_filter.mp hm).2
      have hm'R : IsRightBoundIndex σ i m' := (Finset.mem_filter.mp hm').2
      exact (interX_lt_interX_iff_sortedOrderType hs hflat hmL.ne hm'R.ne).mpr (hedge m m' hmL hm'R)
    have hex_x : ∃ x : ℝ, (∀ a ∈ Lset, a < x) ∧ (∀ b ∈ Rset, x < b) := by
      by_cases hL : Lset.Nonempty
      · by_cases hR : Rset.Nonempty
        · have h2 := hLR _ (Lset.max'_mem hL) _ (Rset.min'_mem hR)
          exact ⟨(Lset.max' hL + Rset.min' hR) / 2, fun a ha ↦ by linarith [Lset.le_max' a ha],
            fun b hb ↦ by linarith [Rset.min'_le b hb]⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hR
          exact ⟨Lset.max' hL + 1, fun a ha ↦ by linarith [Lset.le_max' a ha], by simp [hR]⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hL; by_cases hR : Rset.Nonempty
        · exact ⟨Rset.min' hR - 1, by simp [hL], fun b hb ↦ by linarith [Rset.min'_le b hb]⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hR; exact ⟨0, by simp [hL], by simp [hR]⟩
    obtain ⟨x, hxL, hxR⟩ := hex_x
    exact ⟨pointOnDualLine ε s i x, (pointOnDualLine_mem_wallSign_iff hs hflat hσ i x).mpr
      ⟨fun m hm ↦ hxL _ (Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩,
        rfl⟩),
       fun m' hm' ↦ hxR _ (Finset.mem_image.mpr ⟨m',
        Finset.mem_filter.mpr ⟨Finset.mem_univ m', hm'⟩, rfl⟩)⟩⟩
/-- Every point on the 1D wall `faceOfSign A (wallSign σ i)` can be perturbed vertically into the
2D region of $\sigma$. -/
lemma exists_mem_faceOfSign_same_x_of_mem_wallSign {ε : ℕ → ℝ} {s : ℕ}
    {σ : KochIndex s → SignType} (hσ : IsStrictSignVector σ) {i : KochIndex s}
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ faceOfSign (dualKochArrangement ε s) (wallSign σ i)) :
    ∃ q' ∈ faceOfSign (dualKochArrangement ε s) σ, q' 0 = q 0 := by
  have hqi : eval (dualKochArrangement ε s i) q = 0 :=
    sign_eq_zero_iff.mp (by simpa [wallSign] using congrFun hq i)
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_pos_mul_lt_abs (fun _ ↦ (1 : ℝ))
    (fun m ↦ if m = i then 1 else eval (dualKochArrangement ε s m) q) (fun m ↦ by
      split_ifs with hmi
      · exact one_ne_zero
      · have hqm : SignType.sign (eval (dualKochArrangement ε s m) q) = σ m := by
          simpa [wallSign, hmi] using congrFun hq m
        exact fun h0 ↦ hσ m (by rw [h0, sign_zero] at hqm; exact hqm.symm))
  let dir : ℝ := if σ i = 1 then δ else -δ
  refine ⟨mkPoint2 (q 0) (q 1 + dir), funext fun m ↦ ?_, rfl⟩
  have heval_eq : eval (dualKochArrangement ε s m) (mkPoint2 (q 0) (q 1 + dir)) =
      eval (dualKochArrangement ε s m) q + dir := by
    simp only [eval_dualKochArrangement, mkPoint2_zero, mkPoint2_one]; ring
  rw [signVector_apply, heval_eq]; by_cases hmi : m = i
  · subst hmi; rw [hqi, zero_add]; rcases hσ.eq_one_or_neg_one m with hpos | hneg
    · simp [dir, hpos, sign_pos hδ_pos]
    · simp [dir, hneg, sign_neg (neg_lt_zero.mpr hδ_pos)]
  · refine sign_add_eq_of_abs_lt (hσ.eq_one_or_neg_one m)
      (by simpa [wallSign, hmi] using congrFun hq m) ?_
    have hlt := hδ_lt m; simp only [hmi, ↓reduceIte, abs_one, one_mul] at hlt
    have hdir_abs : |dir| = δ := by dsimp [dir]; split_ifs <;> simp [abs_of_pos hδ_pos]
    rwa [hdir_abs]
/-- Every strict sign vector $\sigma$ admitting a boundary edge defines a nonempty 2D region. -/
theorem nonempty_faceOfSign_of_hasEdgeAlong {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {σ : KochIndex s → SignType} (hσ : IsStrictSignVector σ)
    {i : KochIndex s} (hedge : HasEdgeAlong σ i) :
    (faceOfSign (dualKochArrangement ε s) σ).Nonempty := by
  obtain ⟨q, hq⟩ := (nonempty_wallSign_iff_hasEdgeAlong hs hflat hσ i).mpr hedge
  obtain ⟨q', hq', -⟩ := exists_mem_faceOfSign_same_x_of_mem_wallSign hσ hq; exact ⟨q', hq'⟩
/-- The finite set of lines $i \in \mathrm{KochIndex} s$ forming 1D edges of $\sigma$. -/
def edgeFinset {s : ℕ} (σ : KochIndex s → SignType) : Finset (KochIndex s) :=
  Finset.univ.filter (HasEdgeAlong σ)
/-- The number of boundary edges of a region with sign vector $\sigma$ in $K^*_s$. -/
def edgeCount {s : ℕ} (σ : KochIndex s → SignType) : ℕ := (edgeFinset σ).card
lemma edgeCount_def {s : ℕ} (σ : KochIndex s → SignType) : edgeCount σ = (edgeFinset σ).card := rfl
@[simp] lemma mem_edgeFinset_iff {s : ℕ} (σ : KochIndex s → SignType) (i : KochIndex s) :
    i ∈ edgeFinset σ ↔ HasEdgeAlong σ i :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

/-! ### 5. Canonical sign vectors for infinite faces and nonemptiness equivalence -/
/-- The all-$+1$ sign vector representing the unique region with no upper boundary. -/
def topSign (s : ℕ) : KochIndex s → SignType := fun _ ↦ 1
/-- The all-$-1$ sign vector representing the unique region with no lower boundary. -/
def botSign (s : ℕ) : KochIndex s → SignType := fun _ ↦ -1
@[simp] lemma topSign_apply (s : ℕ) (i : KochIndex s) : topSign s i = 1 := rfl
@[simp] lemma botSign_apply (s : ℕ) (i : KochIndex s) : botSign s i = -1 := rfl
/-- The cut index type $\{-2^{s-1}, \dots, 2^{s-1} - 1\}$ of cardinality $2^s$. -/
abbrev KochCut (s : ℕ) : Type := {k : ℤ // -halfPow s ≤ k ∧ k < halfPow s}
/-- Finite enumeration of `KochCut s` via `Finset.Ico (-halfPow s) (halfPow s)`. -/
instance instFintypeKochCut (s : ℕ) : Fintype (KochCut s) :=
  @Fintype.ofFinset ℤ {k : ℤ | -halfPow s ≤ k ∧ k < halfPow s}
    (Finset.Ico (-halfPow s) (halfPow s)) (fun _ ↦ Finset.mem_Ico)
/-- There are exactly $2^s$ cut indices in `KochCut s` ($s \ge 1$). -/
theorem card_kochCut {s : ℕ} (hs : 1 ≤ s) : Fintype.card (KochCut s) = 2 ^ s := by
  have hcard : Fintype.card (KochCut s) = (Finset.Ico (-halfPow s) (halfPow s)).card :=
    Fintype.card_ofFinset (Finset.Ico (-halfPow s) (halfPow s)) (fun _ ↦ Finset.mem_Ico)
  rw [hcard, Int.card_Ico]; have hpos := halfPow_pos s; have htwo := two_mul_halfPow hs
  have hcast : ((2 ^ s : ℕ) : ℤ) = (2 : ℤ) ^ s := Nat.cast_pow 2 s; omega
/-- Sign vector of the $k$-th region unbounded to the left: $-1$ on $i \le k$, $+1$ on $i > k$. -/
def leftUnboundedSign (s : ℕ) (k : KochCut s) : KochIndex s → SignType :=
  fun i ↦ if i.1 ≤ k.1 then -1 else 1
/-- Sign vector of the $k$-th region unbounded to the right: $+1$ on $i \le k$, $-1$ on $i > k$. -/
def rightUnboundedSign (s : ℕ) (k : KochCut s) : KochIndex s → SignType :=
  fun i ↦ if i.1 ≤ k.1 then 1 else -1
@[simp] lemma leftUnboundedSign_apply (s : ℕ) (k : KochCut s) (i : KochIndex s) :
    leftUnboundedSign s k i = if i.1 ≤ k.1 then -1 else 1 := rfl
@[simp] lemma rightUnboundedSign_apply (s : ℕ) (k : KochCut s) (i : KochIndex s) :
    rightUnboundedSign s k i = if i.1 ≤ k.1 then 1 else -1 := rfl
lemma isStrictSignVector_topSign (s : ℕ) : IsStrictSignVector (topSign s) :=
  fun _ ↦ by dsimp [topSign]; decide
lemma isStrictSignVector_botSign (s : ℕ) : IsStrictSignVector (botSign s) :=
  fun _ ↦ by dsimp [botSign]; decide
lemma isStrictSignVector_leftUnboundedSign (s : ℕ) (k : KochCut s) :
    IsStrictSignVector (leftUnboundedSign s k) :=
  fun i ↦ by dsimp [leftUnboundedSign]; split_ifs <;> decide
lemma isStrictSignVector_rightUnboundedSign (s : ℕ) (k : KochCut s) :
    IsStrictSignVector (rightUnboundedSign s k) :=
  fun i ↦ by dsimp [rightUnboundedSign]; split_ifs <;> decide
@[simp] lemma neg_leftUnboundedSign (s : ℕ) (k : KochCut s) :
    -leftUnboundedSign s k = rightUnboundedSign s k := by
  funext i; dsimp [leftUnboundedSign, rightUnboundedSign]; split_ifs <;> rfl
@[simp] lemma neg_topSign (s : ℕ) : -topSign s = botSign s := rfl
private lemma kochOrderType_of_cross {s : ℕ} {a b c : ℤ} (ha : a < 0) (hc : 0 < c) :
    kochOrderType s a b c = 1 := by
  rcases s with _ | _ | s
  · rfl
  · rfl
  · exact kochOrderType_succ_of_cross (Nat.succ_pos s) ha hc
/-- Line $i$ is a 1D boundary edge of `topSign s` ($s \ge 1$) iff
$i \in \{-2^{s-1}, 0, +2^{s-1}\}$. -/
theorem hasEdgeAlong_topSign_iff {s : ℕ} (hs : 1 ≤ s) (i : KochIndex s) :
    HasEdgeAlong (topSign s) i ↔ i = leftEndpoint s ∨ i = midPoint s ∨ i = rightEndpoint s := by
  refine ⟨fun hedge ↦ ?_, fun h m m' hm hm' ↦ ?_⟩
  · by_contra! hne; rcases hne with ⟨hL, hM, hR⟩
    have hiL : -halfPow s < i.1 := lt_of_le_of_ne i.2.1 (fun h ↦ hL (Subtype.ext h.symm))
    have hiM : i.1 ≠ 0 := fun h ↦ hM (Subtype.ext h)
    have hiR : i.1 < halfPow s := lt_of_le_of_ne i.2.2 (fun h ↦ hR (Subtype.ext h))
    rcases s with _ | _ | s
    · omega
    · change -1 < i.1 at hiL; change i.1 < 1 at hiR; omega
    · have hs' : 1 ≤ s + 1 := Nat.succ_pos s; rcases lt_or_gt_of_ne hiM with hneg | hpos
      · have h1 := hedge (leftEndpoint (s + 2)) (midPoint (s + 2))
          (Or.inl ⟨hiL, rfl⟩) (Or.inr ⟨hneg, rfl⟩)
        change sortedOrderType (s + 2) i.1 (-halfPow (s + 2)) 0 =
          SignType.sign ((0 : ℤ) - -halfPow (s + 2)) at h1
        have hshift : -halfPow (s + 2) + halfPow (s + 1) = -halfPow (s + 1) := by
          linarith [halfPow_succ hs']
        rw [sortedOrderType_swap_first, sortedOrderType_of_lt _ hiL hneg,
          kochOrderType_succ_of_le_zero hs' le_rfl, hshift, zero_add,
          kochOrderType_of_cross (by linarith [halfPow_pos (s + 1)]) (halfPow_pos (s + 1)),
          sign_pos (by linarith [halfPow_pos (s + 2)])] at h1; revert h1; decide
      · have h1 := hedge (midPoint (s + 2)) (rightEndpoint (s + 2))
          (Or.inl ⟨hpos, rfl⟩) (Or.inr ⟨hiR, rfl⟩)
        change sortedOrderType (s + 2) i.1 0 (halfPow (s + 2)) =
          SignType.sign (halfPow (s + 2) - 0) at h1
        have hshift : halfPow (s + 2) - halfPow (s + 1) = halfPow (s + 1) := by
          linarith [halfPow_succ hs']
        rw [sortedOrderType_swap_first, sortedOrderType_of_lt _ hpos hiR,
          kochOrderType_succ_of_nonneg hs' (halfPow_pos (s + 2)) le_rfl, zero_sub, hshift,
          kochOrderType_of_cross (by linarith [halfPow_pos (s + 1)]) (halfPow_pos (s + 1)),
          sign_pos (by linarith [halfPow_pos (s + 2)])] at h1; revert h1; decide
  · have hmi : m < i := hm.elim (fun ⟨hlt, _⟩ ↦ hlt) (fun ⟨_, hbad⟩ ↦ nomatch hbad)
    have him' : i < m' := hm'.elim (fun ⟨_, hbad⟩ ↦ nomatch hbad) (fun ⟨hgt, _⟩ ↦ hgt)
    rcases h with rfl | rfl | rfl
    · exact (not_lt_of_ge m.2.1 hmi).elim
    · rw [sortedOrderType_swap_first, sortedOrderType_of_lt _ hmi him',
        kochOrderType_of_cross hmi him', sign_pos]
      change (0 : ℤ) < m'.1 - m.1; change m.1 < 0 at hmi; change 0 < m'.1 at him'; omega
    · exact (not_lt_of_ge m'.2.2 him').elim
/-- Boundary edge set of `topSign s` ($s \ge 1$). -/
theorem edgeFinset_topSign {s : ℕ} (hs : 1 ≤ s) :
    edgeFinset (topSign s) = {leftEndpoint s, midPoint s, rightEndpoint s} := by
  ext i; simp [hasEdgeAlong_topSign_iff hs]
/-- The unique region with no upper boundary (`topSign s`, $s \ge 1$) has $3$ edges. -/
theorem edgeCount_topSign {s : ℕ} (hs : 1 ≤ s) : edgeCount (topSign s) = 3 := by
  have hpos := halfPow_pos s
  have hLM : leftEndpoint s ≠ midPoint s := fun h ↦ by
    have h := congrArg Subtype.val h; simp only [coe_leftEndpoint, coe_midPoint] at h; linarith
  have hLR : leftEndpoint s ≠ rightEndpoint s := fun h ↦ by
    have h := congrArg Subtype.val h; simp only [coe_leftEndpoint, coe_rightEndpoint] at h; linarith
  have hMR : midPoint s ≠ rightEndpoint s := fun h ↦ by
    have h := congrArg Subtype.val h; simp only [coe_midPoint, coe_rightEndpoint] at h; linarith
  rw [edgeCount, edgeFinset_topSign hs, Finset.card_insert_of_notMem (by simp [hLM, hLR]),
    Finset.card_insert_of_notMem (by simp [hMR]), Finset.card_singleton]
/-- Line $i$ is a 1D boundary edge of `botSign s` ($s \ge 1$) iff
$i \in \{-2^{s-1}, +2^{s-1}\}$. -/
theorem hasEdgeAlong_botSign_iff {s : ℕ} (hs : 1 ≤ s) (i : KochIndex s) :
    HasEdgeAlong (botSign s) i ↔ i = leftEndpoint s ∨ i = rightEndpoint s := by
  have _ := hs; refine ⟨fun hedge ↦ ?_, fun h m m' hm hm' ↦ ?_⟩
  · by_contra! hne; rcases hne with ⟨hL, hR⟩
    have hiL : -halfPow s < i.1 := lt_of_le_of_ne i.2.1 (fun h ↦ hL (Subtype.ext h.symm))
    have hiR : i.1 < halfPow s := lt_of_le_of_ne i.2.2 (fun h ↦ hR (Subtype.ext h))
    have h1 := hedge (rightEndpoint s) (leftEndpoint s) (Or.inr ⟨hiR, rfl⟩) (Or.inl ⟨hiL, rfl⟩)
    change sortedOrderType s i.1 (halfPow s) (-halfPow s) =
      SignType.sign (-halfPow s - halfPow s) at h1
    rw [sortedOrderType_swap_last, sortedOrderType_swap_first, sortedOrderType_of_lt _ hiL hiR,
      kochOrderType_of_cross (by linarith [halfPow_pos s]) (halfPow_pos s),
      sign_neg (by linarith [halfPow_pos s])] at h1; revert h1; decide
  · have him : i < m := hm.elim (fun ⟨_, hbad⟩ ↦ nomatch hbad) (fun ⟨hgt, _⟩ ↦ hgt)
    have hm'i : m' < i := hm'.elim (fun ⟨hlt, _⟩ ↦ hlt) (fun ⟨_, hbad⟩ ↦ nomatch hbad)
    rcases h with rfl | rfl
    · exact (not_lt_of_ge m'.2.1 hm'i).elim
    · exact (not_lt_of_ge m.2.2 him).elim
/-- Boundary edge set of `botSign s` ($s \ge 1$). -/
theorem edgeFinset_botSign {s : ℕ} (hs : 1 ≤ s) :
    edgeFinset (botSign s) = {leftEndpoint s, rightEndpoint s} := by
  ext i; simp [hasEdgeAlong_botSign_iff hs]
/-- The unique region with no lower boundary (`botSign s`, $s \ge 1$) has $2$ edges. -/
theorem edgeCount_botSign {s : ℕ} (hs : 1 ≤ s) : edgeCount (botSign s) = 2 := by
  have hpos := halfPow_pos s; have hLR : leftEndpoint s ≠ rightEndpoint s := fun h ↦ by
    have h := congrArg Subtype.val h; simp only [coe_leftEndpoint, coe_rightEndpoint] at h; linarith
  rw [edgeCount, edgeFinset_botSign hs, Finset.card_pair hLR]
/-- The lower cut index $k \in \mathrm{KochIndex} s$. -/
def cutLeftIndex {s : ℕ} (k : KochCut s) : KochIndex s := ⟨k.1, k.2.1, le_of_lt k.2.2⟩
/-- The upper cut index $k + 1 \in \mathrm{KochIndex} s$. -/
def cutRightIndex {s : ℕ} (k : KochCut s) : KochIndex s := ⟨k.1 + 1, by linarith [k.2.1], by omega⟩
@[simp] lemma coe_cutLeftIndex {s : ℕ} (k : KochCut s) : (cutLeftIndex k : ℤ) = k.1 := rfl
@[simp] lemma coe_cutRightIndex {s : ℕ} (k : KochCut s) : (cutRightIndex k : ℤ) = k.1 + 1 := rfl
private lemma not_isLeftBoundIndex_leftUnboundedSign_cutLeftIndex (s : ℕ) (k : KochCut s)
    (m : KochIndex s) : ¬ IsLeftBoundIndex (leftUnboundedSign s k) (cutLeftIndex k) m := by
  rintro (⟨hlt, h1⟩ | ⟨hgt, h2⟩)
  · have hle : m.1 ≤ k.1 := le_of_lt hlt; simp [leftUnboundedSign, hle] at h1
  · have hnot : ¬ m.1 ≤ k.1 := not_le.mpr hgt; simp [leftUnboundedSign, hnot] at h2
private lemma not_isLeftBoundIndex_leftUnboundedSign_cutRightIndex (s : ℕ) (k : KochCut s)
    (m : KochIndex s) : ¬ IsLeftBoundIndex (leftUnboundedSign s k) (cutRightIndex k) m := by
  rintro (⟨hlt, h1⟩ | ⟨hgt, h2⟩)
  · simp [leftUnboundedSign, show m.1 ≤ k.1 by change m.1 < k.1 + 1 at hlt; omega] at h1
  · simp [leftUnboundedSign, show ¬ m.1 ≤ k.1 by change k.1 + 1 < m.1 at hgt; omega] at h2
private lemma not_isRightBoundIndex_rightUnboundedSign_cutLeftIndex (s : ℕ) (k : KochCut s)
    (m' : KochIndex s) : ¬ IsRightBoundIndex (rightUnboundedSign s k) (cutLeftIndex k) m' := by
  rintro (⟨hlt, h1⟩ | ⟨hgt, h2⟩)
  · have hle : m'.1 ≤ k.1 := le_of_lt hlt; simp [rightUnboundedSign, hle] at h1
  · have hnot : ¬ m'.1 ≤ k.1 := not_le.mpr hgt; simp [rightUnboundedSign, hnot] at h2
private lemma not_isRightBoundIndex_rightUnboundedSign_cutRightIndex (s : ℕ) (k : KochCut s)
    (m' : KochIndex s) : ¬ IsRightBoundIndex (rightUnboundedSign s k) (cutRightIndex k) m' := by
  rintro (⟨hlt, h1⟩ | ⟨hgt, h2⟩)
  · simp [rightUnboundedSign, show m'.1 ≤ k.1 by change m'.1 < k.1 + 1 at hlt; omega] at h1
  · simp [rightUnboundedSign, show ¬ m'.1 ≤ k.1 by change k.1 + 1 < m'.1 at hgt; omega] at h2
/-- Line $k$ is always a boundary edge of `leftUnboundedSign s k`. -/
theorem hasEdgeAlong_leftUnboundedSign_cutLeftIndex (s : ℕ) (k : KochCut s) :
    HasEdgeAlong (leftUnboundedSign s k) (cutLeftIndex k) :=
  fun m _ hm _ ↦ (not_isLeftBoundIndex_leftUnboundedSign_cutLeftIndex s k m hm).elim
/-- Line $k + 1$ is always a boundary edge of `leftUnboundedSign s k`. -/
theorem hasEdgeAlong_leftUnboundedSign_cutRightIndex (s : ℕ) (k : KochCut s) :
    HasEdgeAlong (leftUnboundedSign s k) (cutRightIndex k) :=
  fun m _ hm _ ↦ (not_isLeftBoundIndex_leftUnboundedSign_cutRightIndex s k m hm).elim
/-- Line $k$ is always a boundary edge of `rightUnboundedSign s k`. -/
theorem hasEdgeAlong_rightUnboundedSign_cutLeftIndex (s : ℕ) (k : KochCut s) :
    HasEdgeAlong (rightUnboundedSign s k) (cutLeftIndex k) :=
  fun _ m' _ hm' ↦ (not_isRightBoundIndex_rightUnboundedSign_cutLeftIndex s k m' hm').elim
/-- Line $k + 1$ is always a boundary edge of `rightUnboundedSign s k`. -/
theorem hasEdgeAlong_rightUnboundedSign_cutRightIndex (s : ℕ) (k : KochCut s) :
    HasEdgeAlong (rightUnboundedSign s k) (cutRightIndex k) :=
  fun _ m' _ hm' ↦ (not_isRightBoundIndex_rightUnboundedSign_cutRightIndex s k m' hm').elim
private lemma exists_mem_Ioo_notMem_finset {a b : ℝ} (hab : a < b) (B : Finset ℝ) :
    ∃ x, a < x ∧ x < b ∧ x ∉ B := by
  let B' := B.filter (fun x ↦ a < x); by_cases hB' : B'.Nonempty
  · have ha_lt : a < B'.min' hB' := (Finset.mem_filter.mp (B'.min'_mem hB')).2
    refine ⟨(a + min b (B'.min' hB')) / 2, by linarith [lt_min hab ha_lt],
      by linarith [min_le_left b (B'.min' hB')], fun hx ↦ ?_⟩
    linarith [B'.min'_le _ (Finset.mem_filter.mpr ⟨hx, by linarith [lt_min hab ha_lt]⟩),
      min_le_right b (B'.min' hB')]
  · exact ⟨(a + b) / 2, by linarith, by linarith,
      fun hx ↦ hB' ⟨(a + b) / 2, Finset.mem_filter.mpr ⟨hx, by linarith⟩⟩⟩
/-- A strict sign vector $\sigma$ defines a nonempty 2D region `faceOfSign A σ` iff `edgeFinset σ`
is nonempty. -/
theorem nonempty_faceOfSign_iff_edgeFinset_nonempty {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {σ : KochIndex s → SignType} (hσ : IsStrictSignVector σ) :
    (faceOfSign (dualKochArrangement ε s) σ).Nonempty ↔ (edgeFinset σ).Nonempty := by
  refine ⟨fun ⟨q₀, hq₀⟩ ↦ ?_, fun ⟨i, hi⟩ ↦
    nonempty_faceOfSign_of_hasEdgeAlong hs hflat hσ ((mem_edgeFinset_iff σ i).mp hi)⟩
  by_cases htop : σ = topSign s
  · subst htop; exact ⟨leftEndpoint s, (mem_edgeFinset_iff _ _).mpr
      ((hasEdgeAlong_topSign_iff hs (leftEndpoint s)).mpr (Or.inl rfl))⟩
  · have hex_neg : ∃ i₀ : KochIndex s, σ i₀ = -1 := by
      by_contra! hno; exact htop (funext fun i ↦ (hσ.eq_one_or_neg_one i).resolve_right (hno i))
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_pos_mul_lt_abs (fun i ↦ kochPoint ε s i 0)
      (fun i ↦ eval (dualKochArrangement ε s i) q₀) (fun i h0 ↦ hσ i (by
        have hqi : SignType.sign (eval (dualKochArrangement ε s i) q₀) = σ i := congrFun hq₀ i
        rw [h0, sign_zero] at hqi; exact hqi.symm))
    let B : Finset ℝ := Finset.univ.biUnion (fun a : KochIndex s ↦ Finset.univ.image (interX ε s a))
    obtain ⟨x₀, hx_gt, hx_lt, hx_notMem⟩ :=
      exists_mem_Ioo_notMem_finset (lt_add_of_pos_right (q₀ 0) hδ_pos) B
    have hq_mem : mkPoint2 x₀ (q₀ 1) ∈ faceOfSign (dualKochArrangement ε s) σ := by
      rw [mem_faceOfSign_iff]; funext i
      have heval_eq : eval (dualKochArrangement ε s i) (mkPoint2 x₀ (q₀ 1)) =
          eval (dualKochArrangement ε s i) q₀ + -(kochPoint ε s i 0 * (x₀ - q₀ 0)) := by
        simp only [eval_dualKochArrangement, mkPoint2_zero, mkPoint2_one]; ring
      rw [signVector_apply, heval_eq]
      refine sign_add_eq_of_abs_lt (hσ.eq_one_or_neg_one i) (congrFun hq₀ i) ?_
      rw [abs_neg, abs_mul, abs_of_pos (sub_pos.mpr hx_gt)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)) (hδ_lt i)
    let Ineg : Finset (KochIndex s) := Finset.univ.filter (fun i ↦ σ i = -1)
    have hIneg : Ineg.Nonempty := by
      obtain ⟨i₀, hi₀⟩ := hex_neg; exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    let lineY : KochIndex s → ℝ := fun i ↦ pointOnDualLine ε s i x₀ 1
    obtain ⟨i_star, hi_star_mem, hi_star_eq⟩ :=
      Finset.mem_image.mp ((Ineg.image lineY).min'_mem (hIneg.image lineY))
    have hwall_mem : pointOnDualLine ε s i_star x₀ ∈
        faceOfSign (dualKochArrangement ε s) (wallSign σ i_star) := by
      rw [mem_faceOfSign_iff]; funext m; by_cases hmi : m = i_star
      · subst hmi; simp [wallSign]
      · rw [signVector_apply, wallSign, Function.update_of_ne hmi]
        have heval_line : eval (dualKochArrangement ε s m) (pointOnDualLine ε s i_star x₀) =
            lineY i_star - lineY m := by dsimp [lineY]; rw [eval_dualKochArrangement]; simp; ring
        rw [heval_line]; rcases hσ.eq_one_or_neg_one m with hpos | hneg
        · have hqm := sign_eq_one_iff.mp ((congrFun hq_mem m).trans hpos)
          have hqi_star := sign_eq_neg_one_iff.mp
            ((congrFun hq_mem i_star).trans (Finset.mem_filter.mp hi_star_mem).2)
          rw [eval_dualKochArrangement] at hqm hqi_star; rw [hpos, sign_eq_one_iff]
          dsimp [lineY] at *; simp at hqm hqi_star ⊢; linarith
        · have hm_mem : m ∈ Ineg := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hneg⟩
          have hle : lineY i_star ≤ lineY m :=
            hi_star_eq ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem lineY hm_mem)
          have hne_y : lineY i_star ≠ lineY m := fun heq ↦ by
            have h0 : eval (dualKochArrangement ε s m) (pointOnDualLine ε s i_star x₀) = 0 := by
              rw [heval_line, heq, sub_self]
            rw [eval_pointOnDualLine_eq_mul_sub_interX hs hflat hmi] at h0
            have hslope_ne : kochPoint ε s m 0 - kochPoint ε s i_star 0 ≠ 0 :=
              sub_ne_zero.mpr (fun h ↦ hmi ((strictMono_kochPoint_x hs hflat).injective h))
            have hx_eq : x₀ = interX ε s i_star m :=
              (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hslope_ne)).symm
            exact hx_notMem (Finset.mem_biUnion.mpr ⟨i_star, Finset.mem_univ i_star,
              Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hx_eq.symm⟩⟩)
          rw [hneg, sign_eq_neg_one_iff]; linarith [lt_of_le_of_ne hle hne_y]
    exact ⟨i_star, (mem_edgeFinset_iff _ _).mpr
      ((nonempty_wallSign_iff_hasEdgeAlong hs hflat hσ i_star).mp ⟨_, hwall_mem⟩)⟩

/-! ### 6. Geometric face categories and their sign-vector characterizations -/
/-- A subset $S \subseteq \mathbb{R}^2$ has no upper boundary if upward rays stay in $S$. -/
def HasNoUpperBoundary (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ q ∈ S, ∀ t : ℝ, 0 ≤ t → mkPoint2 (q 0) (q 1 + t) ∈ S
/-- A subset $S \subseteq \mathbb{R}^2$ has no lower boundary if downward rays stay in $S$. -/
def HasNoLowerBoundary (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ q ∈ S, ∀ t : ℝ, 0 ≤ t → mkPoint2 (q 0) (q 1 - t) ∈ S
/-- A subset $S \subseteq \mathbb{R}^2$ is unbounded to the left if $x$ is unbounded below. -/
def UnboundedLeft (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop := ∀ M : ℝ, ∃ q ∈ S, q 0 < M
/-- A subset $S \subseteq \mathbb{R}^2$ is unbounded to the right if $x$ is unbounded above. -/
def UnboundedRight (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop := ∀ M : ℝ, ∃ q ∈ S, M < q 0
theorem leftUnboundedSign_injective (s : ℕ) : Function.Injective (leftUnboundedSign s) := by
  intro k₁ k₂ h; have h1 := congrFun h (cutLeftIndex k₁); have h2 := congrFun h (cutLeftIndex k₂)
  have hk12 : k₁.1 ≤ k₂.1 := by by_contra hnot; simp [leftUnboundedSign, hnot] at h1
  have hk21 : k₂.1 ≤ k₁.1 := by by_contra hnot; simp [leftUnboundedSign, hnot] at h2
  exact Subtype.ext (le_antisymm hk12 hk21)
theorem rightUnboundedSign_injective (s : ℕ) : Function.Injective (rightUnboundedSign s) := by
  intro k₁ k₂ h; apply leftUnboundedSign_injective s
  rw [← neg_inj, neg_leftUnboundedSign, neg_leftUnboundedSign, h]
theorem topSign_ne_botSign (s : ℕ) : topSign s ≠ botSign s := fun h ↦ by
  have h0 := congrFun h (leftEndpoint s); nomatch h0
theorem leftUnboundedSign_ne_topSign (s : ℕ) (k : KochCut s) :
    leftUnboundedSign s k ≠ topSign s := fun h ↦ by
  have h0 := congrFun h (leftEndpoint s); simp [leftUnboundedSign, topSign, k.2.1] at h0
theorem leftUnboundedSign_ne_botSign (s : ℕ) (k : KochCut s) :
    leftUnboundedSign s k ≠ botSign s := fun h ↦ by
  have h0 := congrFun h (rightEndpoint s); simp [leftUnboundedSign, botSign, not_le.mpr k.2.2] at h0
theorem rightUnboundedSign_ne_topSign (s : ℕ) (k : KochCut s) :
    rightUnboundedSign s k ≠ topSign s := fun h ↦ by
  have h0 := congrFun h (rightEndpoint s)
  simp [rightUnboundedSign, topSign, not_le.mpr k.2.2] at h0
theorem rightUnboundedSign_ne_botSign (s : ℕ) (k : KochCut s) :
    rightUnboundedSign s k ≠ botSign s := fun h ↦ by
  have h0 := congrFun h (leftEndpoint s); simp [rightUnboundedSign, botSign, k.2.1] at h0
theorem leftUnboundedSign_ne_rightUnboundedSign (s : ℕ) (k₁ k₂ : KochCut s) :
    leftUnboundedSign s k₁ ≠ rightUnboundedSign s k₂ := fun h ↦ by
  have h0 := congrFun h (leftEndpoint s)
  simp [leftUnboundedSign, rightUnboundedSign, k₁.2.1, k₂.2.1] at h0
/-- A nonempty 2D region `faceOfSign A σ` has no upper boundary iff `σ = topSign s`. -/
theorem hasNoUpperBoundary_faceOfSign_iff {ε : ℕ → ℝ} {s : ℕ}
    {σ : KochIndex s → SignType} (hσ : IsStrictSignVector σ)
    (hne : (faceOfSign (dualKochArrangement ε s) σ).Nonempty) :
    HasNoUpperBoundary (faceOfSign (dualKochArrangement ε s) σ) ↔ σ = topSign s := by
  refine ⟨fun hup ↦ ?_, fun htop q hq t ht ↦ ?_⟩
  · obtain ⟨q, hq⟩ := hne; funext i; rcases hσ.eq_one_or_neg_one i with hpos | hneg
    · exact hpos
    · have hqi := sign_eq_neg_one_iff.mp ((congrFun hq i).trans hneg)
      let t := -eval (dualKochArrangement ε s i) q + 1
      have hqi' := sign_eq_neg_one_iff.mp
        ((congrFun (hup q hq t (by dsimp [t]; linarith)) i).trans hneg)
      simp only [eval_dualKochArrangement, mkPoint2_zero, mkPoint2_one, t] at hqi'; linarith
  · subst htop; rw [mem_faceOfSign_iff]; funext i
    have hqi := sign_eq_one_iff.mp (congrFun hq i); rw [signVector_apply, topSign, sign_eq_one_iff]
    simp only [eval_dualKochArrangement, mkPoint2_zero, mkPoint2_one] at hqi ⊢; linarith
/-- A nonempty 2D region `faceOfSign A σ` has no lower boundary iff `σ = botSign s`. -/
theorem hasNoLowerBoundary_faceOfSign_iff {ε : ℕ → ℝ} {s : ℕ}
    {σ : KochIndex s → SignType} (hσ : IsStrictSignVector σ)
    (hne : (faceOfSign (dualKochArrangement ε s) σ).Nonempty) :
    HasNoLowerBoundary (faceOfSign (dualKochArrangement ε s) σ) ↔ σ = botSign s := by
  refine ⟨fun hlow ↦ ?_, fun hbot q hq t ht ↦ ?_⟩
  · obtain ⟨q, hq⟩ := hne; funext i; rcases hσ.eq_one_or_neg_one i with hpos | hneg
    · have hqi := sign_eq_one_iff.mp ((congrFun hq i).trans hpos)
      let t := eval (dualKochArrangement ε s i) q + 1
      have hqi' := sign_eq_one_iff.mp
        ((congrFun (hlow q hq t (by dsimp [t]; linarith)) i).trans hpos)
      simp only [eval_dualKochArrangement, mkPoint2_zero, mkPoint2_one, t] at hqi'; linarith
    · exact hneg
  · subst hbot; rw [mem_faceOfSign_iff]; funext i
    have hqi := sign_eq_neg_one_iff.mp (congrFun hq i)
    rw [signVector_apply, botSign, sign_eq_neg_one_iff]
    simp only [eval_dualKochArrangement, mkPoint2_zero, mkPoint2_one] at hqi ⊢; linarith
private lemma interX_lt_q0_of_pos_of_neg {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {σ : KochIndex s → SignType}
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ faceOfSign (dualKochArrangement ε s) σ)
    {i j : KochIndex s} (hij : i < j) (hi : σ i = 1) (hj : σ j = -1) : interX ε s i j < q 0 := by
  have hqi := sign_eq_one_iff.mp ((congrFun hq i).trans hi)
  have hqj := sign_eq_neg_one_iff.mp ((congrFun hq j).trans hj)
  rw [eval_dualKochArrangement] at hqi hqj
  rw [interX_def, div_lt_iff₀ (sub_pos.mpr (strictMono_kochPoint_x hs hflat hij))]; linarith
private lemma q0_lt_interX_of_neg_of_pos {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {σ : KochIndex s → SignType}
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ faceOfSign (dualKochArrangement ε s) σ)
    {j i : KochIndex s} (hji : j < i) (hj : σ j = -1) (hi : σ i = 1) : q 0 < interX ε s j i := by
  have hqi := sign_eq_one_iff.mp ((congrFun hq i).trans hi)
  have hqj := sign_eq_neg_one_iff.mp ((congrFun hq j).trans hj)
  rw [eval_dualKochArrangement] at hqi hqj
  rw [interX_def, lt_div_iff₀ (sub_pos.mpr (strictMono_kochPoint_x hs hflat hji))]; linarith
private lemma exists_eq_leftUnboundedSign_of_no_inv {s : ℕ} {σ : KochIndex s → SignType}
    (hσ : IsStrictSignVector σ) (hntop : σ ≠ topSign s) (hnbot : σ ≠ botSign s)
    (hno_inv : ∀ {i j : KochIndex s}, i < j → σ i = 1 → σ j ≠ -1) :
    ∃ k : KochCut s, σ = leftUnboundedSign s k := by
  have hex_neg : ∃ i : KochIndex s, σ i = -1 := by
    by_contra! h; exact hntop (funext fun i ↦ (hσ.eq_one_or_neg_one i).resolve_right (h i))
  have hex_pos : ∃ i : KochIndex s, σ i = 1 := by
    by_contra! h; exact hnbot (funext fun i ↦ (hσ.eq_one_or_neg_one i).resolve_left (h i))
  let Ineg := Finset.univ.filter (fun i : KochIndex s ↦ σ i = -1)
  have hIneg : Ineg.Nonempty :=
    hex_neg.elim fun i₀ hi₀ ↦ ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let k_idx := Ineg.max' hIneg
  have hk_neg : σ k_idx = -1 := (Finset.mem_filter.mp (Ineg.max'_mem hIneg)).2
  have hk_lt : k_idx.1 < halfPow s := by
    obtain ⟨i_pos, hi_pos⟩ := hex_pos; refine lt_of_lt_of_le ?_ i_pos.2.2
    rcases lt_trichotomy k_idx i_pos with hlt | rfl | hgt
    · exact hlt
    · rw [hi_pos] at hk_neg; nomatch hk_neg
    · exact (hno_inv hgt hi_pos hk_neg).elim
  refine ⟨⟨k_idx.1, k_idx.2.1, hk_lt⟩, funext fun i ↦ ?_⟩; dsimp [leftUnboundedSign]
  split_ifs with hle
  · rcases eq_or_lt_of_le (show i ≤ k_idx from hle) with rfl | hlt
    · exact hk_neg
    · exact (hσ.eq_one_or_neg_one i).resolve_left (fun hi ↦ hno_inv hlt hi hk_neg)
  · exact (hσ.eq_one_or_neg_one i).resolve_right (fun hi ↦
      hle (Ineg.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)))
/-- A nonempty 2D region `faceOfSign A σ` has upper and lower boundaries and is unbounded left iff
`σ = leftUnboundedSign s k` for some cut `k : KochCut s`. -/
theorem unboundedLeft_faceOfSign_iff {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {σ : KochIndex s → SignType} (hσ : IsStrictSignVector σ)
    (hne : (faceOfSign (dualKochArrangement ε s) σ).Nonempty) :
    ¬ HasNoUpperBoundary (faceOfSign (dualKochArrangement ε s) σ) ∧
      ¬ HasNoLowerBoundary (faceOfSign (dualKochArrangement ε s) σ) ∧
      UnboundedLeft (faceOfSign (dualKochArrangement ε s) σ) ↔
      ∃ k : KochCut s, σ = leftUnboundedSign s k := by
  rw [hasNoUpperBoundary_faceOfSign_iff hσ hne, hasNoLowerBoundary_faceOfSign_iff hσ hne]
  refine ⟨fun ⟨hntop, hnbot, hunbL⟩ ↦
    exists_eq_leftUnboundedSign_of_no_inv hσ hntop hnbot (fun hij hi hj ↦ by
      obtain ⟨q, hq, hqM⟩ := hunbL (interX ε s _ _)
      exact lt_asymm hqM (interX_lt_q0_of_pos_of_neg hs hflat hq hij hi hj)), fun ⟨k, hk⟩ ↦ ?_⟩
  subst hk; refine ⟨leftUnboundedSign_ne_topSign s k, leftUnboundedSign_ne_botSign s k, fun M ↦ ?_⟩
  let i := cutLeftIndex k; let B : Finset ℝ := insert M (Finset.univ.image (interX ε s i))
  let x := B.min' (Finset.insert_nonempty M _) - 1; have hwall : pointOnDualLine ε s i x ∈
      faceOfSign (dualKochArrangement ε s) (wallSign (leftUnboundedSign s k) i) := by
    rw [pointOnDualLine_mem_wallSign_iff hs hflat (isStrictSignVector_leftUnboundedSign s k)]
    refine ⟨fun m hm ↦ (not_isLeftBoundIndex_leftUnboundedSign_cutLeftIndex s k m hm).elim,
      fun m' _ ↦ ?_⟩
    have hle := B.min'_le _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ m')))
    dsimp [x]; linarith
  obtain ⟨q', hq', hq'0⟩ :=
    exists_mem_faceOfSign_same_x_of_mem_wallSign (isStrictSignVector_leftUnboundedSign s k) hwall
  refine ⟨q', hq', ?_⟩; have hle := B.min'_le M (Finset.mem_insert_self M _)
  rw [hq'0, pointOnDualLine_zero]; dsimp [x]; linarith
/-- A nonempty 2D region `faceOfSign A σ` has upper and lower boundaries and is unbounded right iff
$\sigma = \mathrm{rightUnboundedSign}\;s\;k$ for some cut `k : KochCut s`. -/
theorem unboundedRight_faceOfSign_iff {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {σ : KochIndex s → SignType} (hσ : IsStrictSignVector σ)
    (hne : (faceOfSign (dualKochArrangement ε s) σ).Nonempty) :
    ¬ HasNoUpperBoundary (faceOfSign (dualKochArrangement ε s) σ) ∧
      ¬ HasNoLowerBoundary (faceOfSign (dualKochArrangement ε s) σ) ∧
      UnboundedRight (faceOfSign (dualKochArrangement ε s) σ) ↔
      ∃ k : KochCut s, σ = rightUnboundedSign s k := by
  rw [hasNoUpperBoundary_faceOfSign_iff hσ hne, hasNoLowerBoundary_faceOfSign_iff hσ hne]
  refine ⟨fun ⟨hntop, hnbot, hunbR⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := exists_eq_leftUnboundedSign_of_no_inv (σ := -σ) (fun i ↦ by
        rcases hσ.eq_one_or_neg_one i with h | h <;> change -(σ i) ≠ 0 <;> rw [h] <;> decide)
      (fun h ↦ hnbot (by rw [← neg_topSign, ← h, neg_neg]))
      (fun h ↦ hntop (by rw [← neg_inj, neg_topSign, h])) (fun {j i} hji hj hi ↦ by
        have hj' : σ j = -1 := (hσ.eq_one_or_neg_one j).resolve_left
          (fun h1 ↦ by change -(σ j) = 1 at hj; rw [h1] at hj; nomatch hj)
        have hi' : σ i = 1 := (hσ.eq_one_or_neg_one i).resolve_right
          (fun h2 ↦ by change -(σ i) = -1 at hi; rw [h2] at hi; nomatch hi)
        obtain ⟨q, hq, hqM⟩ := hunbR (interX ε s j i)
        exact lt_asymm hqM (q0_lt_interX_of_neg_of_pos hs hflat hq hji hj' hi'))
    exact ⟨k, by rw [← neg_leftUnboundedSign, ← hk, neg_neg]⟩
  · subst hk
    refine ⟨rightUnboundedSign_ne_topSign s k, rightUnboundedSign_ne_botSign s k, fun M ↦ ?_⟩
    let i := cutLeftIndex k; let B : Finset ℝ := insert M (Finset.univ.image (interX ε s i))
    let x := B.max' (Finset.insert_nonempty M _) + 1; have hwall : pointOnDualLine ε s i x ∈
        faceOfSign (dualKochArrangement ε s) (wallSign (rightUnboundedSign s k) i) := by
      rw [pointOnDualLine_mem_wallSign_iff hs hflat (isStrictSignVector_rightUnboundedSign s k)]
      refine ⟨fun m _ ↦ ?_,
        fun m' hm' ↦ (not_isRightBoundIndex_rightUnboundedSign_cutLeftIndex s k m' hm').elim⟩
      have hle := B.le_max' _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ m)))
      dsimp [x]; linarith
    obtain ⟨q', hq', hq'0⟩ :=
      exists_mem_faceOfSign_same_x_of_mem_wallSign (isStrictSignVector_rightUnboundedSign s k) hwall
    refine ⟨q', hq', ?_⟩; have hle := B.le_max' M (Finset.mem_insert_self M _)
    rw [hq'0, pointOnDualLine_zero]; dsimp [x]; linarith
private lemma abs_coord_le_norm (q : EuclideanSpace ℝ (Fin 2)) (idx : Fin 2) :
    |q idx| ≤ ‖q‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q idx
private lemma norm_le_of_abs_coord_le {q : EuclideanSpace ℝ (Fin 2)} {C₀ C₁ : ℝ}
    (h0 : |q 0| ≤ C₀) (h1 : |q 1| ≤ C₁) : ‖q‖ ≤ C₀ * ‖mkPoint2 1 0‖ + C₁ * ‖mkPoint2 0 1‖ := by
  have hdecomp := eq_coord_smul_add q
  calc ‖q‖ = ‖q 0 • mkPoint2 1 0 + q 1 • mkPoint2 0 1‖ := by rw [← hdecomp]
    _ ≤ ‖q 0 • mkPoint2 1 0‖ + ‖q 1 • mkPoint2 0 1‖ := norm_add_le _ _
    _ = |q 0| * ‖mkPoint2 1 0‖ + |q 1| * ‖mkPoint2 0 1‖ := by simp [norm_smul, Real.norm_eq_abs]
    _ ≤ C₀ * ‖mkPoint2 1 0‖ + C₁ * ‖mkPoint2 0 1‖ :=
        add_le_add (mul_le_mul_of_nonneg_right h0 (norm_nonneg _))
          (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
/-- A nonempty 2D region `faceOfSign A σ` is bounded iff $\sigma$ is none of `topSign s`,
`botSign s`, `leftUnboundedSign s k`, or `rightUnboundedSign s k`. -/
theorem isBounded_faceOfSign_iff {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {σ : KochIndex s → SignType} (hσ : IsStrictSignVector σ)
    (hne : (faceOfSign (dualKochArrangement ε s) σ).Nonempty) :
    Bornology.IsBounded (faceOfSign (dualKochArrangement ε s) σ) ↔ σ ≠ topSign s ∧ σ ≠ botSign s ∧
        (∀ k : KochCut s, σ ≠ leftUnboundedSign s k) ∧
        (∀ k : KochCut s, σ ≠ rightUnboundedSign s k) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨fun ⟨R, hR⟩ ↦ ⟨fun htop ↦ ?_, fun hbot ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩,
    fun ⟨hntop, hnbot, hnL, hnR⟩ ↦ ?_⟩
  · have hup := (hasNoUpperBoundary_faceOfSign_iff hσ hne).mpr htop; obtain ⟨q, hq⟩ := hne
    have hle := (le_abs_self _).trans
      ((abs_coord_le_norm _ 1).trans (hR _ (hup q hq (|q 1| + |R| + 1) (by positivity))))
    rw [mkPoint2_one] at hle; linarith [neg_abs_le (q 1), le_abs_self R]
  · have hlow := (hasNoLowerBoundary_faceOfSign_iff hσ hne).mpr hbot; obtain ⟨q, hq⟩ := hne
    have hle := (neg_le_abs _).trans
      ((abs_coord_le_norm _ 1).trans (hR _ (hlow q hq (|q 1| + |R| + 1) (by positivity))))
    rw [mkPoint2_one] at hle; linarith [le_abs_self (q 1), le_abs_self R]
  · obtain ⟨q, hq, hlt⟩ :=
      ((unboundedLeft_faceOfSign_iff hs hflat hσ hne).mpr ⟨k, hk⟩).2.2 (-|R| - 1)
    linarith [(neg_le_abs _).trans ((abs_coord_le_norm _ 0).trans (hR _ hq)), le_abs_self R]
  · obtain ⟨q, hq, hgt⟩ :=
      ((unboundedRight_faceOfSign_iff hs hflat hσ hne).mpr ⟨k, hk⟩).2.2 (|R| + 1)
    linarith [(le_abs_self _).trans ((abs_coord_le_norm _ 0).trans (hR _ hq)), le_abs_self R]
  · have hntop' := fun h ↦ hntop ((hasNoUpperBoundary_faceOfSign_iff hσ hne).mp h)
    have hnbot' := fun h ↦ hnbot ((hasNoLowerBoundary_faceOfSign_iff hσ hne).mp h)
    have hnotL : ¬ UnboundedLeft (faceOfSign (dualKochArrangement ε s) σ) := fun hL ↦
      (unboundedLeft_faceOfSign_iff hs hflat hσ hne).mp ⟨hntop', hnbot', hL⟩ |>.elim hnL
    have hnotR : ¬ UnboundedRight (faceOfSign (dualKochArrangement ε s) σ) := fun hR ↦
      (unboundedRight_faceOfSign_iff hs hflat hσ hne).mp ⟨hntop', hnbot', hR⟩ |>.elim hnR
    unfold UnboundedLeft at hnotL; push Not at hnotL; obtain ⟨M_L, hM_L⟩ := hnotL
    unfold UnboundedRight at hnotR; push Not at hnotR; obtain ⟨M_R, hM_R⟩ := hnotR
    have hex_neg : ∃ i : KochIndex s, σ i = -1 := by
      by_contra! h; exact hntop (funext fun i ↦ (hσ.eq_one_or_neg_one i).resolve_right (h i))
    have hex_pos : ∃ i : KochIndex s, σ i = 1 := by
      by_contra! h; exact hnbot (funext fun i ↦ (hσ.eq_one_or_neg_one i).resolve_left (h i))
    obtain ⟨i_neg, hi_neg⟩ := hex_neg; obtain ⟨i_pos, hi_pos⟩ := hex_pos; let C₀ := max |M_L| |M_R|
    let C₁ := (|kochPoint ε s i_neg 0| + |kochPoint ε s i_pos 0|) * C₀ +
      |kochPoint ε s i_neg 1| + |kochPoint ε s i_pos 1|
    refine ⟨C₀ * ‖mkPoint2 1 0‖ + C₁ * ‖mkPoint2 0 1‖, fun q hq ↦ ?_⟩
    have hq0 : |q 0| ≤ C₀ := abs_le.mpr
      ⟨by linarith [hM_L q hq, neg_abs_le M_L, le_max_left |M_L| |M_R|],
       by linarith [hM_R q hq, le_abs_self M_R, le_max_right |M_L| |M_R|]⟩
    have hq_neg := sign_eq_neg_one_iff.mp ((congrFun hq i_neg).trans hi_neg)
    have hq_pos := sign_eq_one_iff.mp ((congrFun hq i_pos).trans hi_pos)
    rw [eval_dualKochArrangement] at hq_neg hq_pos
    have hmul_neg : kochPoint ε s i_neg 0 * q 0 ≤ |kochPoint ε s i_neg 0| * C₀ :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hq0 (abs_nonneg _)))
    have hmul_pos : -(|kochPoint ε s i_pos 0| * C₀) ≤ kochPoint ε s i_pos 0 * q 0 := by
      have h1 : |kochPoint ε s i_pos 0 * q 0| ≤ |kochPoint ε s i_pos 0| * C₀ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hq0 (abs_nonneg _)
      linarith [neg_abs_le (kochPoint ε s i_pos 0 * q 0)]
    refine norm_le_of_abs_coord_le hq0 (abs_le.mpr ?_); dsimp [C₁]
    constructor <;> nlinarith [abs_nonneg (kochPoint ε s i_neg 0),
      abs_nonneg (kochPoint ε s i_pos 0), abs_nonneg (kochPoint ε s i_neg 1),
      abs_nonneg (kochPoint ε s i_pos 1), le_abs_self (kochPoint ε s i_pos 1),
      neg_abs_le (kochPoint ε s i_neg 1), le_trans (abs_nonneg M_L) (le_max_left |M_L| |M_R|)]

end Papers.arxiv_2302_14125
