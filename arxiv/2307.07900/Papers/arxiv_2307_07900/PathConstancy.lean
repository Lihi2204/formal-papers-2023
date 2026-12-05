module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Doolittle, Alex McDonough,
   "Fragmenting any Parallelepiped into a Signed Tiling", arXiv:2307.07900,
   https://arxiv.org/abs/2307.07900, DOI: https://doi.org/10.1007/s00454-024-00664-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07900.FacetPairing
public import Papers.arxiv_2307_07900.AverageWeight

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Perturbation Lemma, Path Constancy, and Nondegenerate Main Theorem

This module formalizes in Lean under standard Lean axioms Section 6 of Joseph Doolittle and Alex
McDonough, *Fragmenting any Parallelepiped into a Signed Tiling* (`arXiv:2307.07900`):

1. **Small-offset perturbation and open-ball constancy**: for any invertible matrix `M` and
   generic direction `w`, shifting any point $\mathbf{p}$ by a sufficiently small positive
   multiple $\varepsilon \mathbf{w}$ preserves the signed tile count $f(\mathbf{p})$ while moving
   off every tile boundary and facet closure; consequently every point shares its value of $f$
   with a nonempty open ball.
2. **Pencil-of-hyperplanes codimension-2 avoidance and hyperplane-crossing constancy**: when
   every fragment matrix $S_\sigma(M)$ is invertible (`0 < r`, `0 < k`), any two points can be
   shifted off all facet hyperplanes and joined by a two-segment polygonal path avoiding every
   intersection of two distinct facet hyperplanes. Along each segment, single-point crossing
   invariance (`signedTileCount_add_smul_eq_of_single_facet_crossing_of_forall_isUnit_det`) across
   small $\mathbf{w}$-parallel chords shows $f$ is constant on all of $\mathbb{R}^{r+k}$.
3. **Nondegenerate main theorem**: combining constancy with
   `average_signedTileCount_halfOpenParallelepiped` establishes
   $f(\mathbf{p}) = (-1)^k \mathrm{sgn}(\det(M))$ everywhere when all fragments are invertible.

## Main declarations

* `Papers.arxiv_2307_07900.exists_pos_smul_add_notMem_frontier_and_signedTileCount_eq`,
  `exists_smul_add_notMem_frontier_and_signedTileCount_eq`, `exists_ball_signedTileCount_eq`
* `Papers.arxiv_2307_07900.signedTileCount_constant_of_forall_isUnit_det`,
  `signedTileCount_eq_of_forall_isUnit_det`

## Source correspondence

* Section 6:
  - `\label{lem:offset}` -> `exists_pos_smul_add_notMem_frontier_and_signedTileCount_eq`,
    `exists_smul_add_notMem_frontier_and_signedTileCount_eq`
  - `\label{lem:constant}` (nondegenerate fragment case) ->
    `signedTileCount_constant_of_forall_isUnit_det`
  - `\label{thm:mainthm}` (nondegenerate fragment case) ->
    `signedTileCount_eq_of_forall_isUnit_det`

## Formalization Notes

None.
-/

public section

open Function Matrix MeasureTheory Set

namespace Papers.arxiv_2307_07900

/-! ### 1. Offset Perturbation (`lem:offset`) and Open-Ball Constancy -/

private theorem mulVec_nonsing_inv {d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    (hN : IsUnit N.det) : N *ᵥ (N⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N hN, Matrix.one_mulVec]

private theorem nonsing_inv_mulVec {d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    (hN : IsUnit N.det) : N⁻¹ *ᵥ (N *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul N hN, Matrix.one_mulVec]

private theorem isBounded_segment {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) : Bornology.IsBounded (segment ℝ a b) :=
  (Metric.isBounded_closedBall (x := a) (r := ‖b - a‖)).subset fun _ ⟨u, t, _, ht, hut, hx⟩ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, ← hx,
      show u • a + t • b - a = t • (b - a) by rw [show u = 1 - t by linarith]; module,
      norm_smul, Real.norm_of_nonneg ht]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

private theorem exists_pos_forall_le_finset {α : Type*} (s : Finset α) (δ : α → ℝ)
    (hδ : ∀ a ∈ s, 0 < δ a) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ a ∈ s, ε₀ ≤ δ a := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s _ ih =>
      obtain ⟨ε₀, hε₀, hall⟩ := ih fun b hb ↦ hδ b (Finset.mem_insert_of_mem hb)
      refine ⟨min ε₀ (δ a), lt_min hε₀ (hδ a (Finset.mem_insert_self a s)), fun b hb ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact min_le_right _ _
      · exact le_trans (min_le_left _ _) (hall b hbs)

private theorem closure_tile_subset_translate_closedZonotope {r k : ℕ}
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (z : Fin (r + k) → ℤ) (σ : Set.powersetCard (Fin (r + k)) r) :
    closure (tile M w z σ) ⊆ (· + M *ᵥ intVec z) '' closedZonotope (fragmentMatrix M σ) :=
  closure_minimal
    (by rw [tile_def]; exact Set.image_mono (halfOpenParallelepiped_subset_closedZonotope _ w))
    (((isCompact_closedZonotope (fragmentMatrix M σ)).image (by fun_prop)).isClosed)

private theorem closure_facetSet_subset_translate_closedZonotope {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (f : FacetIndex r k) :
    closure (facetSet M w f) ⊆
      (· + M *ᵥ intVec f.z) '' closedZonotope (fragmentMatrix M f.σ) := by
  by_cases hσ : IsUnit (fragmentMatrix M f.σ).det
  · rw [closure_facetSet hw hσ]; rintro _ ⟨x, hx, rfl⟩
    refine ⟨fragmentMatrix M f.σ *ᵥ x,
      (mem_closedZonotope_iff _ _).mpr ⟨x, fun i ↦ ?_, rfl⟩, rfl⟩
    by_cases hij : i = f.j
    · subst hij; rw [hx.1]; rcases f with ⟨_, _, _, s⟩; fin_cases s <;> norm_num
    · exact hx.2 i hij
  · rw [facetSet_of_not_isUnit_det w hσ, closure_empty]; exact Set.empty_subset _

private theorem finite_closure_tile_inter_of_isBounded {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} (w : Fin (r + k) → ℝ)
    (hM : IsUnit M.det) {K : Set (Fin (r + k) → ℝ)} (hK : Bornology.IsBounded K) :
    {idx : (Fin (r + k) → ℤ) × Set.powersetCard (Fin (r + k)) r |
      (closure (tile M w idx.1 idx.2) ∩ K).Nonempty}.Finite := by
  have hfin : ∀ σ, {z : Fin (r + k) → ℤ | (closure (tile M w z σ) ∩ K).Nonempty}.Finite :=
    fun σ ↦ (finite_intVec_translates_inter_of_isBounded hM
      (isBounded_closedZonotope (fragmentMatrix M σ)) hK).subset fun z hz ↦
      hz.mono (Set.inter_subset_inter_left K
        (closure_tile_subset_translate_closedZonotope M w z σ))
  exact (Set.finite_iUnion fun σ ↦ (hfin σ).image (fun z ↦ (z, σ))).subset
    fun idx hidx ↦ Set.mem_iUnion.mpr ⟨idx.2, idx.1, hidx, rfl⟩

private theorem finite_closure_facetSet_inter_of_isBounded {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w)
    {K : Set (Fin (r + k) → ℝ)} (hK : Bornology.IsBounded K) :
    {f : FacetIndex r k | (closure (facetSet M w f) ∩ K).Nonempty}.Finite := by
  let T := Set.powersetCard (Fin (r + k)) r × Fin (r + k) × Fin 2
  have hfin : ∀ t : T, {z : Fin (r + k) → ℤ |
      (closure (facetSet M w ⟨z, t.1, t.2.1, t.2.2⟩) ∩ K).Nonempty}.Finite := fun ⟨σ, j, s⟩ ↦
    (finite_intVec_translates_inter_of_isBounded hM
      (isBounded_closedZonotope (fragmentMatrix M σ)) hK).subset fun z hz ↦
      hz.mono (Set.inter_subset_inter_left K
        (closure_facetSet_subset_translate_closedZonotope hw ⟨z, σ, j, s⟩))
  exact (Set.finite_iUnion fun t : T ↦
    (hfin t).image (fun z ↦ (⟨z, t.1, t.2.1, t.2.2⟩ : FacetIndex r k))).subset
    fun f hf ↦ Set.mem_iUnion.mpr ⟨(f.σ, f.j, f.s), f.z, hf, rfl⟩

private theorem mem_tile_iff_inv_mulVec {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    {σ : Set.powersetCard (Fin (r + k)) r} (hσ : IsUnit (fragmentMatrix M σ).det)
    (p : Fin (r + k) → ℝ) :
    p ∈ tile M w z σ ↔
      (fragmentMatrix M σ)⁻¹ *ᵥ (p - M *ᵥ intVec z) ∈
        halfOpenCoordBox ((fragmentMatrix M σ)⁻¹ *ᵥ w) := by
  rw [tile_def, halfOpenParallelepiped_eq_of_isUnit_det (hw.fragmentMatrix σ) hσ, Set.image_image]
  refine ⟨fun ⟨x, hx, hxp⟩ ↦ ?_, fun hy ↦
    ⟨(fragmentMatrix M σ)⁻¹ *ᵥ (p - M *ᵥ intVec z), hy, by
      dsimp only; rw [mulVec_nonsing_inv _ _ hσ, sub_add_cancel]⟩⟩
  dsimp only at hxp; rw [← hxp, add_sub_cancel_right, nonsing_inv_mulVec _ x hσ]; exact hx

private theorem signedTileCount_congr_of_mem_iff {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ} {a b : Fin (r + k) → ℝ}
    (hiff : ∀ (z : Fin (r + k) → ℤ) (σ : Set.powersetCard (Fin (r + k)) r),
      a ∈ tile M w z σ ↔ b ∈ tile M w z σ) :
    signedTileCount M w a = signedTileCount M w b := by
  have htsum : ∀ {α : Type} (f : α → Set (Fin (r + k) → ℝ)),
      (∀ i, a ∈ f i ↔ b ∈ f i) → (∑' i, supportInd (f i) a) = ∑' i, supportInd (f i) b :=
    fun f hf ↦ tsum_congr fun i ↦ by
      by_cases h : b ∈ f i
      · rw [supportInd_of_mem ((hf i).mpr h), supportInd_of_mem h]
      · rw [supportInd_of_notMem (mt (hf i).mp h), supportInd_of_notMem h]
  rw [signedTileCount_def, signedTileCount_def,
    htsum (posTile M w) (fun idx ↦ hiff idx.1 idx.2.val),
    htsum (negTile M w) (fun idx ↦ hiff idx.1 idx.2.val)]

private theorem tile_shift_eq_and_notMem_frontier {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (σ : Set.powersetCard (Fin (r + k)) r) (p : Fin (r + k) → ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (p + ε • w ∈ tile M w z σ ↔ p ∈ tile M w z σ) ∧
        p + ε • w ∉ frontier (tile M w z σ) := by
  by_cases hσ : IsUnit (fragmentMatrix M σ).det
  · have hc : ∀ i, ((fragmentMatrix M σ)⁻¹ *ᵥ w) i ≠ 0 :=
      (isColGeneric_iff_inv_mulVec_ne_zero (fragmentMatrix M σ) hσ w).mp (hw.fragmentMatrix σ)
    let y : Fin (r + k) → ℝ := (fragmentMatrix M σ)⁻¹ *ᵥ (p - M *ᵥ intVec z)
    let c : Fin (r + k) → ℝ := (fragmentMatrix M σ)⁻¹ *ᵥ w
    have hcoord : ∀ ε : ℝ,
        (fragmentMatrix M σ)⁻¹ *ᵥ (p + ε • w - M *ᵥ intVec z) = y + ε • c := fun ε ↦ by
      have hsub : p + ε • w - M *ᵥ intVec z = (p - M *ᵥ intVec z) + ε • w := by abel
      rw [hsub, Matrix.mulVec_add, Matrix.mulVec_smul]
    by_cases hp : p ∈ tile M w z σ
    · have hy : y ∈ halfOpenCoordBox c := (mem_tile_iff_inv_mulVec hw z hσ p).mp hp
      let δ : Fin (r + k) → ℝ := fun i ↦ if c i < 0 then y i / (-c i) else (1 - y i) / c i
      obtain ⟨ε₀, hε₀, hle⟩ := exists_pos_forall_le_finset (Finset.univ : Finset (Fin (r + k))) δ
        fun i _ ↦ by
          dsimp only [δ]; rcases lt_or_gt_of_ne (hc i) with hneg | hpos
          · rw [ite_eq_left hneg]; exact div_pos ((hy i).1 hneg).1 (neg_pos.mpr hneg)
          · rw [ite_eq_right (not_lt_of_gt hpos)]
            exact div_pos (sub_pos.mpr ((hy i).2 hpos).2) hpos
      refine ⟨ε₀, hε₀, fun ε hε hε_lt ↦ ?_⟩
      have hopen : ∀ i, 0 < (y + ε • c) i ∧ (y + ε • c) i < 1 := fun i ↦ by
        have hε_δ : ε < δ i := lt_of_lt_of_le hε_lt (hle i (Finset.mem_univ i))
        dsimp only [δ] at hε_δ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases lt_or_gt_of_ne (hc i) with hneg | hpos
        · have hyi := (hy i).1 hneg; rw [ite_eq_left hneg] at hε_δ
          exact ⟨by linarith [(lt_div_iff₀ (neg_pos.mpr hneg)).mp hε_δ],
            by linarith [mul_neg_of_pos_of_neg hε hneg, hyi.2]⟩
        · have hyi := (hy i).2 hpos; rw [ite_eq_right (not_lt_of_gt hpos)] at hε_δ
          exact ⟨by linarith [mul_pos hε hpos, hyi.1], by linarith [(lt_div_iff₀ hpos).mp hε_δ]⟩
      refine ⟨iff_of_true ?_ hp, fun hfr ↦ ?_⟩
      · rw [mem_tile_iff_inv_mulVec hw z hσ, hcoord, mem_halfOpenCoordBox_iff]
        exact fun i ↦ ⟨fun _ ↦ ⟨(hopen i).1, le_of_lt (hopen i).2⟩,
          fun _ ↦ ⟨le_of_lt (hopen i).1, (hopen i).2⟩⟩
      · rw [frontier_tile hw z hσ] at hfr
        obtain ⟨j, s, hjs⟩ := Set.mem_iUnion₂.mp hfr
        rw [closure_facetSet (f := ⟨z, σ, j, s⟩) hw hσ] at hjs
        obtain ⟨x, ⟨hxj, _⟩, hxq⟩ := hjs
        have hj_eq : (y + ε • c) j = (s.val : ℝ) := by
          rw [← hcoord ε, ← hxq, add_sub_cancel_right, nonsing_inv_mulVec _ x hσ, hxj]
        fin_cases s <;> [exact ne_of_gt (hopen j).1 (by simpa using hj_eq);
          exact ne_of_lt (hopen j).2 (by simpa using hj_eq)]
    · have hy : y ∉ halfOpenCoordBox c := mt (mem_tile_iff_inv_mulVec hw z hσ p).mpr hp
      rw [mem_halfOpenCoordBox_iff] at hy
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (r + k),
          ¬ ((c i₀ < 0 → 0 < y i₀ ∧ y i₀ ≤ 1) ∧ (0 < c i₀ → 0 ≤ y i₀ ∧ y i₀ < 1)) := by
        by_contra h; exact hy fun i ↦ by_contra fun hi ↦ h ⟨i, hi⟩
      have hbad : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          (y + ε • c) i₀ < 0 ∨ 1 < (y + ε • c) i₀ := by
        rcases lt_or_gt_of_ne (hc i₀) with hneg | hpos
        · have hviol : y i₀ ≤ 0 ∨ 1 < y i₀ := by
            by_contra h; push Not at h
            exact hi₀ ⟨fun _ ↦ h, fun hp' ↦ absurd hp' (not_lt_of_gt hneg)⟩
          rcases hviol with hle0 | hgt1
          · exact ⟨1, one_pos, fun ε hε _ ↦ Or.inl (by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              linarith [mul_neg_of_pos_of_neg hε hneg])⟩
          · exact ⟨(y i₀ - 1) / (-c i₀), div_pos (sub_pos.mpr hgt1) (neg_pos.mpr hneg),
              fun ε _ hε_lt ↦ Or.inr (by
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                linarith [(lt_div_iff₀ (neg_pos.mpr hneg)).mp hε_lt])⟩
        · have hviol : y i₀ < 0 ∨ 1 ≤ y i₀ := by
            by_contra h; push Not at h
            exact hi₀ ⟨fun hn' ↦ absurd hn' (not_lt_of_gt hpos), fun _ ↦ h⟩
          rcases hviol with hlt0 | hge1
          · exact ⟨(-y i₀) / c i₀, div_pos (neg_pos.mpr hlt0) hpos, fun ε _ hε_lt ↦ Or.inl (by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              linarith [(lt_div_iff₀ hpos).mp hε_lt])⟩
          · exact ⟨1, one_pos, fun ε hε _ ↦ Or.inr (by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              linarith [mul_pos hε hpos])⟩
      obtain ⟨ε₀, hε₀, hout⟩ := hbad
      refine ⟨ε₀, hε₀, fun ε hε hε_lt ↦ ?_⟩
      have hnot_cl : p + ε • w ∉ closure (tile M w z σ) := fun hcl ↦ by
        obtain ⟨q, hq, hxq⟩ :=
          closure_tile_subset_translate_closedZonotope M w z σ hcl
        obtain ⟨x, hx, rfl⟩ := (mem_closedZonotope_iff _ _).mp hq
        have hx_eq : y + ε • c = x := by
          rw [← hcoord ε, ← hxq, add_sub_cancel_right, nonsing_inv_mulVec _ x hσ]
        have hi := hx i₀; rw [← hx_eq] at hi
        rcases hout ε hε hε_lt with hlt0 | hgt1 <;> linarith
      exact ⟨iff_of_false (fun hmem ↦ hnot_cl (subset_closure hmem)) hp, fun hfr ↦ hnot_cl hfr.1⟩
  · have hrk : 0 < r + k := Nat.pos_of_ne_zero fun h0 ↦ hσ <| by
      have : IsEmpty (Fin (r + k)) := by rw [h0]; infer_instance
      simp
    exact ⟨1, one_pos, fun _ _ _ ↦ by
      simp [tile_def, halfOpenParallelepiped_eq_empty_of_not_isUnit_det hrk
        (hw.fragmentMatrix σ) hσ]⟩

/-- Small-offset perturbation lemma (`\label{lem:offset}`, quantitative form): for any invertible
`M`, generic direction `w`, and point $\mathbf{p} \in \mathbb{R}^{r+k}$, there exists
$\varepsilon_0 > 0$ such that every $\mathbf{p} + \varepsilon \mathbf{w}$ with
$0 < \varepsilon < \varepsilon_0$ has the same signed tile count as $\mathbf{p}$ and avoids every
tile frontier and every facet closure. -/
theorem exists_pos_smul_add_notMem_frontier_and_signedTileCount_eq {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w) (p : Fin (r + k) → ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      signedTileCount M w (p + ε • w) = signedTileCount M w p ∧
      (∀ (z : Fin (r + k) → ℤ) (σ : Set.powersetCard (Fin (r + k)) r),
        p + ε • w ∉ frontier (tile M w z σ)) ∧
      (∀ f : FacetIndex r k, p + ε • w ∉ closure (facetSet M w f)) := by
  classical
  let K : Set (Fin (r + k) → ℝ) := segment ℝ p (p + w)
  have hfin := finite_closure_tile_inter_of_isBounded w hM (isBounded_segment p (p + w))
  let S := hfin.toFinset
  choose δ hδ_pos hδ_prop using
    fun idx (_ : idx ∈ S) ↦ tile_shift_eq_and_notMem_frontier hw idx.1 idx.2 p
  obtain ⟨ε₁, hε₁_pos, hε₁_le⟩ := exists_pos_forall_le_finset S
    (fun idx ↦ if h : idx ∈ S then δ idx h else 1) fun idx hidx ↦ by simp [hidx, hδ_pos idx hidx]
  refine ⟨min ε₁ 1, lt_min hε₁_pos one_pos, fun ε hε hε_lt ↦ ?_⟩
  have hseg : p + ε • w ∈ K := ⟨1 - ε, ε, by linarith [lt_of_lt_of_le hε_lt (min_le_right _ _)],
    le_of_lt hε, by ring, by rw [smul_add, ← add_assoc, ← add_smul]; simp⟩
  have hall_tiles : ∀ (z : Fin (r + k) → ℤ) (σ : Set.powersetCard (Fin (r + k)) r),
      (p + ε • w ∈ tile M w z σ ↔ p ∈ tile M w z σ) ∧
        p + ε • w ∉ frontier (tile M w z σ) := fun z σ ↦ by
    by_cases hmem : (z, σ) ∈ S
    · have hle := hε₁_le (z, σ) hmem; simp only [hmem, ↓reduceDIte] at hle
      exact hδ_prop (z, σ) hmem ε hε (lt_of_lt_of_le (lt_of_lt_of_le hε_lt (min_le_left _ _)) hle)
    · have hdisj : ¬ (closure (tile M w z σ) ∩ K).Nonempty := by
        simpa [S, K, Set.Finite.mem_toFinset] using hmem
      have hnot_shift : p + ε • w ∉ closure (tile M w z σ) := fun h ↦ hdisj ⟨p + ε • w, h, hseg⟩
      have hnot_p : p ∉ closure (tile M w z σ) :=
        fun h ↦ hdisj ⟨p, h, left_mem_segment ℝ p (p + w)⟩
      exact ⟨iff_of_false (fun h ↦ hnot_shift (subset_closure h))
        (fun h ↦ hnot_p (subset_closure h)), fun h ↦ hnot_shift h.1⟩
  refine ⟨signedTileCount_congr_of_mem_iff fun z σ ↦ (hall_tiles z σ).1,
    fun z σ ↦ (hall_tiles z σ).2, fun f hf ↦ ?_⟩
  by_cases hσ : IsUnit (fragmentMatrix M f.σ).det
  · exact (hall_tiles f.z f.σ).2 (by
      rw [frontier_tile hw f.z hσ]; exact Set.mem_iUnion₂.mpr ⟨f.j, f.s, hf⟩)
  · rw [facetSet_of_not_isUnit_det w hσ, closure_empty] at hf; exact hf

/-- Small-offset perturbation lemma: for any invertible `M`, generic
direction `w`, and point $\mathbf{p} \in \mathbb{R}^{r+k}$, there exists $\varepsilon > 0$ such
that $f(\mathbf{p} + \varepsilon \mathbf{w}) = f(\mathbf{p})$ and
$\mathbf{p} + \varepsilon \mathbf{w}$ does not lie on the boundary of any tile. -/
theorem exists_smul_add_notMem_frontier_and_signedTileCount_eq {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w) (p : Fin (r + k) → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ signedTileCount M w (p + ε • w) = signedTileCount M w p ∧
      (∀ (z : Fin (r + k) → ℤ) (σ : Set.powersetCard (Fin (r + k)) r),
        p + ε • w ∉ frontier (tile M w z σ)) := by
  obtain ⟨ε₀, hε₀, hall⟩ := exists_pos_smul_add_notMem_frontier_and_signedTileCount_eq hM hw p
  obtain ⟨heq, hfr, _⟩ := hall (ε₀ / 2) (half_pos hε₀) (half_lt_self hε₀)
  exact ⟨ε₀ / 2, half_pos hε₀, heq, hfr⟩

private theorem signedTileCount_eq_of_isPreconnected_disjoint_frontier {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    {U : Set (Fin (r + k) → ℝ)} (hU : IsPreconnected U)
    (hdisj : ∀ z σ, Disjoint U (frontier (tile M w z σ)))
    {a b : Fin (r + k) → ℝ} (ha : a ∈ U) (hb : b ∈ U) :
    signedTileCount M w a = signedTileCount M w b := by
  refine signedTileCount_congr_of_mem_iff fun z σ ↦ ?_
  have hsub : U ⊆ interior (tile M w z σ) ∪ (closure (tile M w z σ))ᶜ := fun x hx ↦ by
    by_cases hcl : x ∈ closure (tile M w z σ)
    · left; by_contra hint; exact Set.disjoint_left.mp (hdisj z σ) hx ⟨hcl, hint⟩
    · exact Or.inr hcl
  rcases hU.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
      (Set.disjoint_left.mpr fun _ hx hnot ↦ hnot (subset_closure (interior_subset hx))) hsub with
      hleft | hright
  · exact iff_of_true (interior_subset (hleft ha)) (interior_subset (hleft hb))
  · exact iff_of_false (fun h ↦ hright ha (subset_closure h))
      (fun h ↦ hright hb (subset_closure h))

/-- Open-ball constancy around a perturbed point: for any invertible `M`, generic direction `w`,
and point $\mathbf{p} \in \mathbb{R}^{r+k}$, there is a nonempty open ball on which
$f$ is identically equal to $f(\mathbf{p})$. -/
theorem exists_ball_signedTileCount_eq {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w) (p : Fin (r + k) → ℝ) :
    ∃ (q : Fin (r + k) → ℝ) (δ : ℝ), 0 < δ ∧
      ∀ x ∈ Metric.ball q δ, signedTileCount M w x = signedTileCount M w p := by
  classical
  obtain ⟨ε, _, hfq, hq_fr⟩ := exists_smul_add_notMem_frontier_and_signedTileCount_eq hM hw p
  let q := p + ε • w
  have hfin := finite_closure_tile_inter_of_isBounded w hM
    (Metric.isBounded_closedBall (x := q) (r := 1))
  let S := hfin.toFinset
  have hopen : IsOpen (Metric.ball q 1 \ ⋃ idx ∈ S, frontier (tile M w idx.1 idx.2)) :=
    Metric.isOpen_ball.sdiff (S.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_frontier)
  have hq_mem : q ∈ Metric.ball q 1 \ ⋃ idx ∈ S, frontier (tile M w idx.1 idx.2) := by
    refine ⟨Metric.mem_ball_self one_pos, ?_⟩
    simp only [Set.mem_iUnion, not_exists]; exact fun i _ ↦ hq_fr i.1 i.2
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hopen q hq_mem
  refine ⟨q, δ, hδ_pos, fun x hx ↦ ?_⟩
  rw [← hfq]
  refine signedTileCount_eq_of_isPreconnected_disjoint_frontier
    (convex_ball q δ).isPreconnected (fun z σ ↦ Set.disjoint_left.mpr fun y hy hfr ↦ ?_)
    hx (Metric.mem_ball_self hδ_pos)
  have hy_mem := hball_sub hy
  have hidx_S : (z, σ) ∈ S :=
    hfin.mem_toFinset.mpr ⟨y, hfr.1, Metric.ball_subset_closedBall hy_mem.1⟩
  exact hy_mem.2 (Set.mem_biUnion hidx_S hfr)

/-! ### 2. Facet Hyperplanes, Pencil-of-Hyperplanes Avoidance, and Crossing Constancy -/

private noncomputable def facetLinear {r k : ℕ}
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (f : FacetIndex r k) : (Fin (r + k) → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj f.j).comp (fragmentMatrix M f.σ)⁻¹.mulVecLin

private noncomputable def facetOffset {r k : ℕ}
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (f : FacetIndex r k) : ℝ :=
  (f.s.val : ℝ) + facetLinear M f (M *ᵥ intVec f.z)

private def facetHyperplane {r k : ℕ}
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (f : FacetIndex r k) : Set (Fin (r + k) → ℝ) :=
  {x | facetLinear M f x = facetOffset M f}

private theorem mem_facetHyperplane_iff {r k : ℕ} {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    {f : FacetIndex r k} (x : Fin (r + k) → ℝ) :
    x ∈ facetHyperplane M f ↔
      ((fragmentMatrix M f.σ)⁻¹ *ᵥ (x - M *ᵥ intVec f.z)) f.j = (f.s.val : ℝ) := by
  simp only [facetHyperplane, facetOffset, facetLinear, Set.mem_ofPred_eq,
    LinearMap.comp_apply, LinearMap.proj_apply, Matrix.mulVecLin_apply, Matrix.mulVec_sub,
    Pi.sub_apply, sub_eq_iff_eq_add]

private theorem facetLinear_ne_zero {r k : ℕ} {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    {f : FacetIndex r k} (hσ : IsUnit (fragmentMatrix M f.σ).det) : facetLinear M f ≠ 0 := by
  intro h0
  have hval := LinearMap.congr_fun h0 ((fragmentMatrix M f.σ).col f.j)
  simp only [facetLinear, LinearMap.comp_apply, LinearMap.proj_apply, Matrix.mulVecLin_apply,
    LinearMap.zero_apply] at hval
  rw [← Matrix.mulVec_single_one, nonsing_inv_mulVec _ _ hσ, Pi.single_eq_same] at hval
  exact one_ne_zero hval

private theorem closure_facetSet_subset_facetHyperplane {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ} (hw : IsGenericDirection M w)
    {f : FacetIndex r k} (hσ : IsUnit (fragmentMatrix M f.σ).det) :
    closure (facetSet M w f) ⊆ facetHyperplane M f := by
  intro x hx; rw [closure_facetSet hw hσ] at hx; obtain ⟨y, hy, rfl⟩ := hx
  rw [mem_facetHyperplane_iff, add_sub_cancel_right, nonsing_inv_mulVec _ y hσ]; exact hy.1

private theorem closure_facetSet_sdiff_intrinsicInterior_subset_inter {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) {f : FacetIndex r k}
    (hσ : IsUnit (fragmentMatrix M f.σ).det) {x : Fin (r + k) → ℝ}
    (hcl : x ∈ closure (facetSet M w f))
    (hnot : x ∉ intrinsicInterior ℝ (facetSet M w f)) :
    ∃ (i : Fin (r + k)) (b : Fin 2), i ≠ f.j ∧
      x ∈ facetHyperplane M f ∩ facetHyperplane M ⟨f.z, f.σ, i, b⟩ ∧
      facetHyperplane M f ≠ facetHyperplane M ⟨f.z, f.σ, i, b⟩ := by
  rw [closure_facetSet hw hσ] at hcl
  obtain ⟨y, ⟨hyj, hyi⟩, rfl⟩ := hcl
  have hnot_open : ¬ ∀ i ≠ f.j, 0 < y i ∧ y i < 1 := fun hall ↦
    hnot (by rw [intrinsicInterior_facetSet hw hσ]; exact ⟨y, ⟨hyj, hall⟩, rfl⟩)
  push Not at hnot_open; obtain ⟨i, hij, hi_bdy⟩ := hnot_open
  have hy_inv : (fragmentMatrix M f.σ)⁻¹ *ᵥ
      (fragmentMatrix M f.σ *ᵥ y + M *ᵥ intVec f.z - M *ᵥ intVec f.z) = y := by
    rw [add_sub_cancel_right, nonsing_inv_mulVec _ y hσ]
  have hmem_f : fragmentMatrix M f.σ *ᵥ y + M *ᵥ intVec f.z ∈ facetHyperplane M f := by
    rw [mem_facetHyperplane_iff, hy_inv]; exact hyj
  have hneq_H : ∀ b : Fin 2, facetHyperplane M f ≠ facetHyperplane M ⟨f.z, f.σ, i, b⟩ := by
    intro b heq
    let u' : Fin (r + k) → ℝ :=
      Function.update (Function.update (fun _ ↦ (0 : ℝ)) f.j (f.s.val : ℝ)) i ((b.val : ℝ) + 1)
    let pt := fragmentMatrix M f.σ *ᵥ u' + M *ᵥ intVec f.z
    have hu'_inv : (fragmentMatrix M f.σ)⁻¹ *ᵥ (pt - M *ᵥ intVec f.z) = u' := by
      dsimp only [pt]; rw [add_sub_cancel_right, nonsing_inv_mulVec _ u' hσ]
    have hpt_g : pt ∈ facetHyperplane M ⟨f.z, f.σ, i, b⟩ := heq ▸ by
      rw [mem_facetHyperplane_iff, hu'_inv]
      dsimp only [u']; rw [Function.update_of_ne hij.symm, Function.update_self]
    rw [mem_facetHyperplane_iff, hu'_inv] at hpt_g
    dsimp only [u'] at hpt_g; rw [Function.update_self] at hpt_g; linarith
  rcases eq_or_lt_of_le (hyi i hij).1 with hy0 | hy_pos
  · exact ⟨i, 0, hij, ⟨hmem_f, by rw [mem_facetHyperplane_iff, hy_inv]; simpa using hy0.symm⟩,
      hneq_H 0⟩
  · exact ⟨i, 1, hij, ⟨hmem_f, by
      rw [mem_facetHyperplane_iff, hy_inv]
      simpa using le_antisymm (hyi i hij).2 (hi_bdy hy_pos)⟩, hneq_H 1⟩

private theorem volume_linearLevelSet_eq_zero {d : ℕ}
    (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (c : ℝ) :
    volume {x : Fin d → ℝ | ℓ x = c} = 0 := by
  by_cases hne : ({x : Fin d → ℝ | ℓ x = c}).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀_eq : ℓ x₀ = c := hx₀
    let S : AffineSubspace ℝ (Fin d → ℝ) := AffineSubspace.mk' x₀ (LinearMap.ker ℓ)
    have hS_coe : (S : Set (Fin d → ℝ)) = {x : Fin d → ℝ | ℓ x = c} := by
      ext x; change x ∈ AffineSubspace.mk' x₀ (LinearMap.ker ℓ) ↔ ℓ x = c
      rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero, hx₀_eq]
    have hS_ne : S ≠ ⊤ := fun htop ↦ by
      obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := by
        by_contra hall; push Not at hall; exact hℓ (LinearMap.ext hall)
      have hmem : x₀ + v ∈ S := by rw [htop]; trivial
      rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, add_sub_cancel_left] at hmem
      exact hv hmem
    rw [← hS_coe]; exact Measure.addHaar_affineSubspace volume S hS_ne
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

private theorem pencil_hyperplane_avoidance {d : ℕ}
    (ℓ₁ ℓ₂ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c₁ c₂ : ℝ) (hℓ₂ : ℓ₂ ≠ 0)
    (hne : ({x | ℓ₁ x = c₁} : Set (Fin d → ℝ)) ≠ {x | ℓ₂ x = c₂})
    (hinter : ({x | ℓ₁ x = c₁} ∩ {x | ℓ₂ x = c₂} : Set (Fin d → ℝ)).Nonempty)
    (p₀ : Fin d → ℝ) (hp₀ : ℓ₁ p₀ ≠ c₁) :
    ∃ (β : (Fin d → ℝ) →ₗ[ℝ] ℝ) (d₀ : ℝ), β ≠ 0 ∧
      ∀ m : Fin d → ℝ,
        (segment ℝ p₀ m ∩ ({x | ℓ₁ x = c₁} ∩ {x | ℓ₂ x = c₂})).Nonempty → β m = d₀ := by
  let a₁ := ℓ₁ p₀ - c₁; let a₂ := ℓ₂ p₀ - c₂
  have ha₁ : a₁ ≠ 0 := sub_ne_zero.mpr hp₀
  let β : (Fin d → ℝ) →ₗ[ℝ] ℝ := a₂ • ℓ₁ - a₁ • ℓ₂
  let d₀ : ℝ := a₂ * c₁ - a₁ * c₂
  have hβ_ne : β ≠ 0 := fun h0 ↦ by
    have hlin : ∀ x, a₂ * ℓ₁ x = a₁ * ℓ₂ x := fun x ↦ by
      have h := LinearMap.congr_fun h0 x
      simp only [β, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply, sub_eq_zero] at h
      exact h
    obtain ⟨x₀, hx₁, hx₂⟩ := hinter
    have hconst : a₂ * c₁ = a₁ * c₂ := by have := hlin x₀; rwa [hx₁, hx₂] at this
    have ha₂ : a₂ ≠ 0 := fun ha₂0 ↦ hℓ₂ (LinearMap.ext fun x ↦ by
      have hx := hlin x; rw [ha₂0, zero_mul] at hx
      exact (mul_eq_zero.mp hx.symm).resolve_left ha₁)
    apply hne; ext x; simp only [Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ mul_left_cancel₀ ha₁ (by rw [← hconst, ← hx, hlin x] : a₁ * ℓ₂ x = a₁ * c₂),
      fun hx ↦ mul_left_cancel₀ ha₂ (by rw [hconst, ← hx, hlin x] : a₂ * ℓ₁ x = a₂ * c₁)⟩
  refine ⟨β, d₀, hβ_ne, fun m ⟨a, ⟨u, t, _, _, hut, ha_eq⟩, ha₁_mem, ha₂_mem⟩ ↦ ?_⟩
  have ha₁_eq : ℓ₁ a = c₁ := ha₁_mem; have ha₂_eq : ℓ₂ a = c₂ := ha₂_mem
  have hu : u = 1 - t := by linarith
  have hβ_p₀ : β p₀ = d₀ := by
    simp only [β, d₀, a₁, a₂, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  have hβ_a : β a = d₀ := by
    simp only [β, d₀, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ha₁_eq, ha₂_eq]
  have ht_ne : t ≠ 0 := fun ht0 ↦ by
    rw [ht0, zero_smul, add_zero, hu, ht0, sub_zero, one_smul] at ha_eq
    exact hp₀ (ha_eq ▸ ha₁_eq)
  have hline : β a = u * β p₀ + t * β m := by
    rw [← ha_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hβ_a, hβ_p₀, hu] at hline
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : t * (β m - d₀) = 0)).resolve_left ht_ne)

private theorem countable_facetIndex (r k : ℕ) : Countable (FacetIndex r k) :=
  (⟨fun f : FacetIndex r k ↦ (f.z, f.σ, f.j, f.s), fun f g h ↦ by
    rcases f with ⟨_, _, _, _⟩; rcases g with ⟨_, _, _, _⟩
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl⟩ :
    FacetIndex r k ↪
      (Fin (r + k) → ℤ) × Set.powersetCard (Fin (r + k)) r × Fin (r + k) × Fin 2).countable

private theorem exists_midpoint_avoiding_facets {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    (hfrag : ∀ σ : Set.powersetCard (Fin (r + k)) r, IsUnit (fragmentMatrix M σ).det)
    {p' q' : Fin (r + k) → ℝ}
    (hp' : ∀ f : FacetIndex r k, p' ∉ facetHyperplane M f)
    (hq' : ∀ f : FacetIndex r k, q' ∉ facetHyperplane M f) :
    ∃ m : Fin (r + k) → ℝ, (∀ f : FacetIndex r k, m ∉ facetHyperplane M f) ∧
      (∀ f₁ f₂ : FacetIndex r k, facetHyperplane M f₁ ≠ facetHyperplane M f₂ →
        Disjoint (segment ℝ p' m) (facetHyperplane M f₁ ∩ facetHyperplane M f₂)) ∧
      (∀ f₁ f₂ : FacetIndex r k, facetHyperplane M f₁ ≠ facetHyperplane M f₂ →
        Disjoint (segment ℝ m q') (facetHyperplane M f₁ ∩ facetHyperplane M f₂)) := by
  classical
  have : Countable (FacetIndex r k) := countable_facetIndex r k
  let badPair (p₀ : Fin (r + k) → ℝ) (f₁ f₂ : FacetIndex r k) : Set (Fin (r + k) → ℝ) :=
    {m | facetHyperplane M f₁ ≠ facetHyperplane M f₂ ∧
      (segment ℝ p₀ m ∩ (facetHyperplane M f₁ ∩ facetHyperplane M f₂)).Nonempty}
  have hvol_pair : ∀ (p₀ : Fin (r + k) → ℝ), (∀ f, p₀ ∉ facetHyperplane M f) →
      ∀ f₁ f₂, volume (badPair p₀ f₁ f₂) = 0 := fun p₀ hp₀ f₁ f₂ ↦ by
    by_cases hne : facetHyperplane M f₁ ≠ facetHyperplane M f₂
    · by_cases hinter : (facetHyperplane M f₁ ∩ facetHyperplane M f₂).Nonempty
      · obtain ⟨β, d₀, hβ, hsub⟩ := pencil_hyperplane_avoidance
          (facetLinear M f₁) (facetLinear M f₂) (facetOffset M f₁) (facetOffset M f₂)
          (facetLinear_ne_zero (hfrag f₂.σ)) hne hinter p₀ (hp₀ f₁)
        exact measure_mono_null (fun m hm ↦ hsub m hm.2) (volume_linearLevelSet_eq_zero β hβ d₀)
      · have hempty : badPair p₀ f₁ f₂ = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun _ hm ↦ hinter (hm.2.mono Set.inter_subset_right)
        rw [hempty, measure_empty]
    · have hempty : badPair p₀ f₁ f₂ = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ hm ↦ hne hm.1
      rw [hempty, measure_empty]
  let badAll : Set (Fin (r + k) → ℝ) := (⋃ f : FacetIndex r k, facetHyperplane M f) ∪
    (⋃ p : FacetIndex r k × FacetIndex r k, badPair p' p.1 p.2) ∪
    (⋃ p : FacetIndex r k × FacetIndex r k, badPair q' p.1 p.2)
  have hvol_all : volume badAll = 0 :=
    measure_union_null (measure_union_null
      (measure_iUnion_null fun f ↦
        volume_linearLevelSet_eq_zero _ (facetLinear_ne_zero (hfrag f.σ)) _)
      (measure_iUnion_null fun p ↦ hvol_pair p' hp' p.1 p.2))
      (measure_iUnion_null fun p ↦ hvol_pair q' hq' p.1 p.2)
  have hne_univ : badAll ≠ Set.univ := fun huniv ↦ by
    have hle : volume (Metric.ball (0 : Fin (r + k) → ℝ) 1) ≤ volume badAll :=
      measure_mono (by rw [huniv]; exact Set.subset_univ _)
    rw [hvol_all] at hle; exact not_lt_of_ge hle (Metric.measure_ball_pos volume 0 one_pos)
  obtain ⟨m, hm⟩ := Set.nonempty_compl.mpr hne_univ
  refine ⟨m, fun f hf ↦ hm (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨f, hf⟩))),
    fun f₁ f₂ hne ↦ Set.disjoint_iff_inter_eq_empty.mpr (by_contra fun hne_int ↦
      hm (Or.inl (Or.inr (Set.mem_iUnion.mpr
        ⟨(f₁, f₂), hne, Set.nonempty_iff_ne_empty.mpr hne_int⟩)))),
    fun f₁ f₂ hne ↦ Set.disjoint_iff_inter_eq_empty.mpr (by_contra fun hne_int ↦ by
      rw [segment_symm] at hne_int
      exact hm (Or.inr (Set.mem_iUnion.mpr
        ⟨(f₁, f₂), hne, Set.nonempty_iff_ne_empty.mpr hne_int⟩)))⟩

private theorem signedTileCount_eq_near_single_hyperplane_hit {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w)
    (hfrag : ∀ σ : Set.powersetCard (Fin (r + k)) r, IsUnit (fragmentMatrix M σ).det)
    {x₀ : Fin (r + k) → ℝ}
    (hsingle : ∀ f₁ f₂ : FacetIndex r k,
      x₀ ∈ closure (facetSet M w f₁) → x₀ ∈ closure (facetSet M w f₂) →
      facetHyperplane M f₁ = facetHyperplane M f₂)
    (hint : ∀ f : FacetIndex r k,
      x₀ ∈ closure (facetSet M w f) → x₀ ∈ intrinsicInterior ℝ (facetSet M w f)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ u v, u ∈ Metric.ball x₀ ρ → v ∈ Metric.ball x₀ ρ →
      (∀ f : FacetIndex r k, u ∉ facetHyperplane M f) →
      (∀ f : FacetIndex r k, v ∉ facetHyperplane M f) →
      signedTileCount M w u = signedTileCount M w v := by
  classical
  have hfin := finite_closure_facetSet_inter_of_isBounded hM hw
    (Metric.isBounded_closedBall (x := x₀) (r := 1))
  let S := hfin.toFinset
  let Sh := S.filter fun f ↦ x₀ ∈ closure (facetSet M w f)
  let Sm := S.filter fun f ↦ x₀ ∉ closure (facetSet M w f)
  let U : Set (Fin (r + k) → ℝ) := Metric.ball x₀ 1 \
    ((⋃ f ∈ Sm, closure (facetSet M w f)) ∪ (⋃ f ∈ Sh, intrinsicFrontier ℝ (facetSet M w f)))
  have hU_open : IsOpen U := Metric.isOpen_ball.sdiff
    ((Sm.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure).union
      (Sh.finite_toSet.isClosed_biUnion fun _ _ ↦
        isClosed_intrinsicFrontier (AffineSubspace.isClosed_of_finiteDimensional _)))
  have hx₀_U : x₀ ∈ U := by
    refine ⟨Metric.mem_ball_self one_pos, ?_⟩
    rintro (hm | hfr)
    · obtain ⟨f, hf, hmem⟩ := Set.mem_iUnion₂.mp hm; exact (Finset.mem_filter.mp hf).2 hmem
    · obtain ⟨f, hf, hmem⟩ := Set.mem_iUnion₂.mp hfr
      have hi := hint f (Finset.mem_filter.mp hf).2
      rw [← closure_sdiff_intrinsicFrontier (𝕜 := ℝ)] at hi; exact hi.2 hmem
  obtain ⟨ρ, hρ_pos, hball_U⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀_U
  have hball_miss : ∀ y ∈ Metric.ball x₀ ρ, ∀ f : FacetIndex r k,
      f ∉ Sh → y ∉ closure (facetSet M w f) := fun y hy f hf_not hcl ↦ by
    have hyU := hball_U hy
    have hfS : f ∈ S := hfin.mem_toFinset.mpr ⟨y, hcl, Metric.ball_subset_closedBall hyU.1⟩
    exact hyU.2 (Or.inl (Set.mem_biUnion (Finset.mem_filter.mpr
      ⟨hfS, fun hx₀_cl ↦ hf_not (Finset.mem_filter.mpr ⟨hfS, hx₀_cl⟩)⟩) hcl))
  by_cases hSh : Sh.Nonempty
  · obtain ⟨f₀, hf₀_mem⟩ := hSh
    have hf₀_cl : x₀ ∈ closure (facetSet M w f₀) := (Finset.mem_filter.mp hf₀_mem).2
    have hH_eq : ∀ f ∈ Sh, facetHyperplane M f = facetHyperplane M f₀ := fun f hf ↦
      hsingle f f₀ (Finset.mem_filter.mp hf).2 hf₀_cl
    have hx₀_H : facetLinear M f₀ x₀ = facetOffset M f₀ :=
      closure_facetSet_subset_facetHyperplane hw (hfrag f₀.σ) hf₀_cl
    have hball_not_fr : ∀ y ∈ Metric.ball x₀ ρ, ∀ f : FacetIndex r k,
        y ∉ intrinsicFrontier ℝ (facetSet M w f) := fun y hy f hfr ↦ by
      by_cases hfSh : f ∈ Sh
      · exact (hball_U hy).2 (Or.inr (Set.mem_biUnion hfSh hfr))
      · exact hball_miss y hy f hfSh
          (intrinsicClosure_subset_closure (intrinsicFrontier_subset_intrinsicClosure hfr))
    let Bpos := Metric.ball x₀ ρ ∩ {y | facetOffset M f₀ < facetLinear M f₀ y}
    let Bneg := Metric.ball x₀ ρ ∩ {y | facetLinear M f₀ y < facetOffset M f₀}
    have hdisj_fr : ∀ {B : Set (Fin (r + k) → ℝ)}, B ⊆ Metric.ball x₀ ρ →
        (∀ y ∈ B, y ∉ facetHyperplane M f₀) →
        ∀ z σ, Disjoint B (frontier (tile M w z σ)) := fun hB_sub hB_H z σ ↦
      Set.disjoint_left.mpr fun y hy hfr ↦ by
        rw [frontier_tile hw z (hfrag σ)] at hfr; obtain ⟨j, s, hcl⟩ := Set.mem_iUnion₂.mp hfr
        let f : FacetIndex r k := ⟨z, σ, j, s⟩
        by_cases hfSh : f ∈ Sh
        · exact hB_H y hy
            (hH_eq f hfSh ▸ closure_facetSet_subset_facetHyperplane hw (hfrag _) hcl)
        · exact hball_miss y (hB_sub hy) f hfSh hcl
    have hBpos_const : ∀ u ∈ Bpos, ∀ v ∈ Bpos, signedTileCount M w u = signedTileCount M w v :=
      fun u hu v hv ↦ signedTileCount_eq_of_isPreconnected_disjoint_frontier
        ((convex_ball x₀ ρ).inter
          (convex_halfSpace_gt (facetLinear M f₀).isLinear _)).isPreconnected
        (hdisj_fr Set.inter_subset_left fun _ hy hyH ↦ ne_of_gt hy.2 hyH) hu hv
    have hBneg_const : ∀ u ∈ Bneg, ∀ v ∈ Bneg, signedTileCount M w u = signedTileCount M w v :=
      fun u hu v hv ↦ signedTileCount_eq_of_isPreconnected_disjoint_frontier
        ((convex_ball x₀ ρ).inter
          (convex_halfSpace_lt (facetLinear M f₀).isLinear _)).isPreconnected
        (hdisj_fr Set.inter_subset_left fun _ hy hyH ↦ ne_of_lt hy.2 hyH) hu hv
    have hw_val_ne : facetLinear M f₀ w ≠ 0 :=
      (isColGeneric_iff_inv_mulVec_ne_zero (fragmentMatrix M f₀.σ) (hfrag f₀.σ) w).mp
        (hw.fragmentMatrix f₀.σ) f₀.j
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun hw0 ↦ hw_val_ne (by rw [hw0, map_zero])
    let δ : ℝ := ρ / (2 * ‖w‖)
    have hδ_pos : 0 < δ := div_pos hρ_pos (by positivity)
    have hδ_mul : δ * ‖w‖ = ρ / 2 := by dsimp only [δ]; field_simp [ne_of_gt hw_norm_pos]
    let p_lo : Fin (r + k) → ℝ := x₀ - δ • w
    have hp_hi : p_lo + (2 * δ) • w = x₀ + δ • w := by
      dsimp only [p_lo]; rw [two_mul, add_smul]; abel
    have hseg_ball : segment ℝ p_lo (p_lo + (2 * δ) • w) ⊆ Metric.ball x₀ ρ := by
      refine (convex_ball x₀ ρ).segment_subset ?_ ?_
      · rw [Metric.mem_ball, dist_eq_norm, show p_lo - x₀ = -(δ • w) by dsimp only [p_lo]; abel,
          norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos), hδ_mul]; linarith
      · rw [hp_hi, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos), hδ_mul]; linarith
    have hx₀_open : x₀ ∈ openSegment ℝ p_lo (p_lo + (2 * δ) • w) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        rw [hp_hi]; dsimp only [p_lo]; module⟩
    have hinter_eq : segment ℝ p_lo (p_lo + (2 * δ) • w) ∩
        (⋃ f : FacetIndex r k, facetSet M w f) = {x₀} := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_singleton_iff]
      refine ⟨fun ⟨hy_seg, f, hy_f⟩ ↦ ?_, fun hy ↦ hy ▸
        ⟨openSegment_subset_segment ℝ _ _ hx₀_open, f₀,
          intrinsicInterior_subset (hint f₀ hf₀_cl)⟩⟩
      have hy_cl : y ∈ closure (facetSet M w f) := subset_closure hy_f
      have hfSh : f ∈ Sh := by_contra fun hn ↦ hball_miss y (hseg_ball hy_seg) f hn hy_cl
      have hy_H : facetLinear M f₀ y = facetOffset M f₀ :=
        show y ∈ facetHyperplane M f₀ from
          hH_eq f hfSh ▸ closure_facetSet_subset_facetHyperplane hw (hfrag f.σ) hy_cl
      obtain ⟨u, t, _, _, hut, hy_eq⟩ := hy_seg
      have hy_expr : y = x₀ + ((2 * t - 1) * δ) • w := by
        rw [← hy_eq, hp_hi]; dsimp only [p_lo]; rw [show u = 1 - t by linarith]; module
      have hlin_y : facetLinear M f₀ y =
          facetOffset M f₀ + ((2 * t - 1) * δ) * facetLinear M f₀ w := by
        rw [hy_expr, map_add, map_smul, smul_eq_mul, hx₀_H]
      have hcoeff0 : (2 * t - 1) * δ = 0 :=
        (mul_eq_zero.mp (by linarith : ((2 * t - 1) * δ) * facetLinear M f₀ w = 0)).resolve_right
          hw_val_ne
      rw [hy_expr, hcoeff0, zero_smul, add_zero]
    have hcross : signedTileCount M w (p_lo + (2 * δ) • w) = signedTileCount M w p_lo :=
      signedTileCount_add_smul_eq_of_single_facet_crossing_of_forall_isUnit_det
        hr hk hM hw hfrag (by positivity) hx₀_open hinter_eq
        (fun f ↦ Set.disjoint_left.mpr fun y hy hfr ↦ hball_not_fr y (hseg_ball hy) f hfr)
    have hlo_val : facetLinear M f₀ p_lo = facetOffset M f₀ - δ * facetLinear M f₀ w := by
      dsimp only [p_lo]; rw [map_sub, map_smul, smul_eq_mul, hx₀_H]
    have hhi_val : facetLinear M f₀ (p_lo + (2 * δ) • w) =
        facetOffset M f₀ + δ * facetLinear M f₀ w := by
      rw [hp_hi, map_add, map_smul, smul_eq_mul, hx₀_H]
    have hBpos_eq_Bneg : ∀ u ∈ Bpos, ∀ v ∈ Bneg, signedTileCount M w u = signedTileCount M w v :=
      fun u hu v hv ↦ by
        rcases lt_or_gt_of_ne hw_val_ne with hneg | hpos
        · have hlo_pos : p_lo ∈ Bpos := ⟨hseg_ball (left_mem_segment ℝ _ _),
            show facetOffset M f₀ < facetLinear M f₀ p_lo by
              linarith [mul_neg_of_pos_of_neg hδ_pos hneg]⟩
          have hhi_neg : p_lo + (2 * δ) • w ∈ Bneg := ⟨hseg_ball (right_mem_segment ℝ _ _),
            show facetLinear M f₀ (p_lo + (2 * δ) • w) < facetOffset M f₀ by
              linarith [mul_neg_of_pos_of_neg hδ_pos hneg]⟩
          rw [hBpos_const u hu p_lo hlo_pos, ← hcross, hBneg_const _ hhi_neg v hv]
        · have hhi_pos : p_lo + (2 * δ) • w ∈ Bpos := ⟨hseg_ball (right_mem_segment ℝ _ _),
            show facetOffset M f₀ < facetLinear M f₀ (p_lo + (2 * δ) • w) by
              linarith [mul_pos hδ_pos hpos]⟩
          have hlo_neg : p_lo ∈ Bneg := ⟨hseg_ball (left_mem_segment ℝ _ _),
            show facetLinear M f₀ p_lo < facetOffset M f₀ by linarith [mul_pos hδ_pos hpos]⟩
          rw [hBpos_const u hu _ hhi_pos, hcross, hBneg_const p_lo hlo_neg v hv]
    have hside : ∀ y ∈ Metric.ball x₀ ρ,
        (∀ f : FacetIndex r k, y ∉ facetHyperplane M f) → y ∈ Bpos ∨ y ∈ Bneg := fun y hy hnot ↦
      (lt_or_gt_of_ne (hnot f₀)).elim (fun hlt ↦ Or.inr ⟨hy, hlt⟩) (fun hgt ↦ Or.inl ⟨hy, hgt⟩)
    refine ⟨ρ, hρ_pos, fun u v hu hv hu_not hv_not ↦ ?_⟩
    rcases hside u hu hu_not with huP | huN <;> rcases hside v hv hv_not with hvP | hvN
    · exact hBpos_const u huP v hvP
    · exact hBpos_eq_Bneg u huP v hvN
    · exact (hBpos_eq_Bneg v hvP u huN).symm
    · exact hBneg_const u huN v hvN
  · rw [Finset.not_nonempty_iff_eq_empty] at hSh
    refine ⟨ρ, hρ_pos, fun u v hu hv _ _ ↦ signedTileCount_eq_of_isPreconnected_disjoint_frontier
      (convex_ball x₀ ρ).isPreconnected (fun z σ ↦ Set.disjoint_left.mpr fun y hy hfr ↦ ?_) hu hv⟩
    rw [frontier_tile hw z (hfrag σ)] at hfr
    obtain ⟨j, s, hcl⟩ := Set.mem_iUnion₂.mp hfr
    exact hball_miss y hy ⟨z, σ, j, s⟩ (by rw [hSh]; exact Finset.notMem_empty _) hcl

private theorem signedTileCount_eq_along_generic_segment {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w)
    (hfrag : ∀ σ : Set.powersetCard (Fin (r + k)) r, IsUnit (fragmentMatrix M σ).det)
    {a b : Fin (r + k) → ℝ}
    (ha : ∀ f : FacetIndex r k, a ∉ facetHyperplane M f)
    (hb : ∀ f : FacetIndex r k, b ∉ facetHyperplane M f)
    (havoid : ∀ f₁ f₂ : FacetIndex r k, facetHyperplane M f₁ ≠ facetHyperplane M f₂ →
      Disjoint (segment ℝ a b) (facetHyperplane M f₁ ∩ facetHyperplane M f₂)) :
    signedTileCount M w a = signedTileCount M w b := by
  classical
  have : Countable (FacetIndex r k) := countable_facetIndex r k
  let γ : ℝ → Fin (r + k) → ℝ := fun t ↦ (1 - t) • a + t • b
  have hγ_cont : Continuous γ := by dsimp only [γ]; fun_prop
  have hγ_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ segment ℝ a b := fun t ht ↦
    ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, rfl⟩
  have hγ_local : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ δ : ℝ, 0 < δ ∧ ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
        |t₁ - t| < δ → |t₂ - t| < δ →
        (∀ f : FacetIndex r k, γ t₁ ∉ facetHyperplane M f) →
        (∀ f : FacetIndex r k, γ t₂ ∉ facetHyperplane M f) →
        signedTileCount M w (γ t₁) = signedTileCount M w (γ t₂) := fun t ht ↦ by
    obtain ⟨ρ, hρ, hball⟩ := signedTileCount_eq_near_single_hyperplane_hit hr hk hM hw hfrag
      (x₀ := γ t)
      (fun f₁ f₂ hf₁ hf₂ ↦ by_contra fun hne ↦ Set.disjoint_left.mp (havoid f₁ f₂ hne)
        (hγ_seg t ht) ⟨closure_facetSet_subset_facetHyperplane hw (hfrag f₁.σ) hf₁,
          closure_facetSet_subset_facetHyperplane hw (hfrag f₂.σ) hf₂⟩)
      (fun f hf ↦ by_contra fun hnot ↦ by
        obtain ⟨i, s, _, hmem, hne⟩ :=
          closure_facetSet_sdiff_intrinsicInterior_subset_inter hw (hfrag f.σ) hf hnot
        exact Set.disjoint_left.mp (havoid f ⟨f.z, f.σ, i, s⟩ hne) (hγ_seg t ht) hmem)
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hγ_cont.continuousAt ρ hρ
    exact ⟨δ, hδ, fun t₁ _ t₂ _ ht₁ ht₂ h₁ h₂ ↦ hball (γ t₁) (γ t₂)
      (hδ_ball (by simpa [Real.dist_eq] using ht₁))
      (hδ_ball (by simpa [Real.dist_eq] using ht₂)) h₁ h₂⟩
  let hit : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ∃ f : FacetIndex r k, γ t ∈ facetHyperplane M f}
  have hhit_cnt : hit.Countable := by
    refine (Set.countable_iUnion fun f : FacetIndex r k ↦ ?_).mono
      (show hit ⊆ ⋃ f : FacetIndex r k, {t : ℝ | γ t ∈ facetHyperplane M f} from
        fun _ ⟨_, f, hf⟩ ↦ Set.mem_iUnion.mpr ⟨f, hf⟩)
    refine Set.Subsingleton.countable fun t₁ ht₁ t₂ ht₂ ↦ ?_
    have hlin : ∀ t, facetLinear M f (γ t) =
        facetLinear M f a + t * (facetLinear M f b - facetLinear M f a) := fun t ↦ by
      dsimp only [γ]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    have h1 : facetLinear M f a + t₁ * (facetLinear M f b - facetLinear M f a) =
        facetOffset M f := by rw [← hlin t₁]; exact ht₁
    have h2 : facetLinear M f a + t₂ * (facetLinear M f b - facetLinear M f a) =
        facetOffset M f := by rw [← hlin t₂]; exact ht₂
    have hdiff : facetLinear M f b - facetLinear M f a ≠ 0 := fun h0 ↦
      ha f (by rw [h0, mul_zero, add_zero] at h1; exact h1)
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
      (t₁ - t₂) * (facetLinear M f b - facetLinear M f a) = 0)).resolve_right hdiff)
  let good : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ∀ f : FacetIndex r k, γ t ∉ facetHyperplane M f}
  have h0_good : (0 : ℝ) ∈ good := ⟨⟨le_refl 0, zero_le_one⟩, by simpa [γ] using ha⟩
  have h1_good : (1 : ℝ) ∈ good := ⟨⟨zero_le_one, le_refl 1⟩, by simpa [γ] using hb⟩
  have hex_good : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ t ∈ good, u < t ∧ t < v :=
    fun u v hu huv hv ↦ by
      have hne : (Set.Ioo u v \ hit).Nonempty := by
        by_contra hempty
        have hle : volume (Set.Ioo u v) ≤ volume hit :=
          measure_mono (Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hempty))
        rw [hhit_cnt.measure_zero volume, Real.volume_Ioo] at hle
        exact not_lt_of_ge hle (ENNReal.ofReal_pos.mpr (sub_pos.mpr huv))
      obtain ⟨t, ht_Ioo, ht_not⟩ := hne
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans hu (le_of_lt ht_Ioo.1), le_trans (le_of_lt ht_Ioo.2) hv⟩
      exact ⟨t, ⟨ht_Icc, fun f hf ↦ ht_not ⟨ht_Icc, f, hf⟩⟩, ht_Ioo.1, ht_Ioo.2⟩
  let A : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 |
    ∃ s ∈ good, t ≤ s ∧ signedTileCount M w (γ s) = signedTileCount M w a}
  have hA_ne : A.Nonempty := ⟨0, ⟨le_refl 0, zero_le_one⟩, 0, h0_good, le_refl 0, by simp [γ]⟩
  have hA_bdd : BddAbove A := ⟨1, fun _ ht ↦ ht.1.2⟩
  let t₀ := sSup A
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csSup hA_bdd ⟨⟨le_refl 0, zero_le_one⟩, 0, h0_good, le_refl 0, by simp [γ]⟩,
      csSup_le hA_ne fun _ ht ↦ ht.1.2⟩
  obtain ⟨δ, hδ, hloc⟩ := hγ_local t₀ ht₀_mem
  obtain ⟨s₁, hs₁_good, hs₁_close, hs₁_eq⟩ : ∃ s₁ ∈ good, |s₁ - t₀| < δ ∧
      signedTileCount M w (γ s₁) = signedTileCount M w a := by
    obtain ⟨t₁, ht₁A, ht₁_gt⟩ := exists_lt_of_lt_csSup hA_ne (sub_lt_self t₀ hδ)
    obtain ⟨s, hs_good, ht₁_le_s, hs_eq⟩ := ht₁A.2
    by_cases hs_le : s ≤ t₀ + δ / 2
    · exact ⟨s, hs_good, abs_lt.mpr ⟨by linarith, by linarith⟩, hs_eq⟩
    · exfalso
      have hle_t₀ : min 1 (t₀ + δ / 2) ≤ t₀ := le_csSup hA_bdd
        ⟨⟨le_min zero_le_one (by linarith [ht₀_mem.1]), min_le_left _ _⟩,
          s, hs_good, le_trans (min_le_right _ _) (le_of_not_ge hs_le), hs_eq⟩
      exact not_lt_of_ge hle_t₀
        (lt_min (lt_of_lt_of_le (by linarith) (le_trans (le_of_not_ge hs_le) hs_good.1.2))
          (by linarith))
  by_cases ht₀1 : t₀ = 1
  · have heq :=
      hloc 1 h1_good.1 s₁ hs₁_good.1 (by simp [ht₀1, hδ]) hs₁_close h1_good.2 hs₁_good.2
    rw [show γ 1 = b by simp [γ], hs₁_eq] at heq; exact heq.symm
  · obtain ⟨s₂, hs₂_good, hs₂_gt, hs₂_lt⟩ := hex_good t₀ (min 1 (t₀ + δ / 2)) ht₀_mem.1
      (lt_min (lt_of_le_of_ne ht₀_mem.2 ht₀1) (by linarith)) (min_le_left _ _)
    have hs₂_close : |s₂ - t₀| < δ :=
      abs_lt.mpr ⟨by linarith, by linarith [min_le_right (1 : ℝ) (t₀ + δ / 2)]⟩
    have hs₂_eq : signedTileCount M w (γ s₂) = signedTileCount M w a := by
      rw [hloc s₂ hs₂_good.1 s₁ hs₁_good.1 hs₂_close hs₁_close hs₂_good.2 hs₁_good.2, hs₁_eq]
    exact absurd (le_csSup hA_bdd ⟨hs₂_good.1, s₂, hs₂_good, le_refl s₂, hs₂_eq⟩)
      (not_le_of_gt hs₂_gt)

/-- Constancy of the signed tile count (`\label{lem:constant}`, nondegenerate fragment case):
when `0 < r`, `0 < k`, `M` is invertible, `w` is generic, and every fragment matrix $S_\sigma(M)$
is invertible, $f(\mathbf{p}) = f(\mathbf{q})$ for all
$\mathbf{p}, \mathbf{q} \in \mathbb{R}^{r+k}$. -/
theorem signedTileCount_constant_of_forall_isUnit_det {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w)
    (hfrag : ∀ σ : Set.powersetCard (Fin (r + k)) r, IsUnit (fragmentMatrix M σ).det)
    (p q : Fin (r + k) → ℝ) :
    signedTileCount M w p = signedTileCount M w q := by
  have : Countable (FacetIndex r k) := countable_facetIndex r k
  have hvol_H : volume (⋃ f : FacetIndex r k, facetHyperplane M f) = 0 :=
    measure_iUnion_null fun f ↦
      volume_linearLevelSet_eq_zero _ (facetLinear_ne_zero (hfrag f.σ)) _
  have hshift : ∀ x : Fin (r + k) → ℝ, ∃ x' : Fin (r + k) → ℝ,
      signedTileCount M w x' = signedTileCount M w x ∧
        ∀ f : FacetIndex r k, x' ∉ facetHyperplane M f := fun x ↦ by
    obtain ⟨c, δ, hδ, hball⟩ := exists_ball_signedTileCount_eq hM hw x
    have hne : (Metric.ball c δ \ ⋃ f : FacetIndex r k, facetHyperplane M f).Nonempty := by
      by_contra hempty
      have hle : volume (Metric.ball c δ) ≤
          volume (⋃ f : FacetIndex r k, facetHyperplane M f) :=
        measure_mono (Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hempty))
      rw [hvol_H] at hle; exact not_lt_of_ge hle (Metric.measure_ball_pos volume c hδ)
    obtain ⟨x', hx'_ball, hx'_not⟩ := hne
    exact ⟨x', hball x' hx'_ball, fun f hf ↦ hx'_not (Set.mem_iUnion.mpr ⟨f, hf⟩)⟩
  obtain ⟨p', hp'_eq, hp'_not⟩ := hshift p
  obtain ⟨q', hq'_eq, hq'_not⟩ := hshift q
  obtain ⟨m, hm_not, havoid_pm, havoid_mq⟩ :=
    exists_midpoint_avoiding_facets hfrag hp'_not hq'_not
  rw [← hp'_eq, ← hq'_eq,
    signedTileCount_eq_along_generic_segment hr hk hM hw hfrag hp'_not hm_not havoid_pm,
    signedTileCount_eq_along_generic_segment hr hk hM hw hfrag hm_not hq'_not havoid_mq]

/-- Main theorem (`\label{thm:mainthm}`, nondegenerate fragment case): when `0 < r`, `0 < k`, `M`
is invertible, `w` is generic, and every fragment matrix $S_\sigma(M)$ is invertible, the signed
tile count $f(\mathbf{p})$ is identically equal to $(-1)^k \mathrm{sgn}(\det(M))$. -/
theorem signedTileCount_eq_of_forall_isUnit_det {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w)
    (hfrag : ∀ σ : Set.powersetCard (Fin (r + k)) r, IsUnit (fragmentMatrix M σ).det)
    (p : Fin (r + k) → ℝ) :
    signedTileCount M w p = (-1 : ℤ) ^ k * realSign M.det := by
  have hconst : ∀ x, signedTileCount M w x = signedTileCount M w p :=
    fun x ↦ signedTileCount_constant_of_forall_isUnit_det hr hk hM hw hfrag x p
  have havg := average_signedTileCount_halfOpenParallelepiped hM hw
  have hnum : (∫ x in halfOpenParallelepiped M w, (signedTileCount M w x : ℝ)) =
      (signedTileCount M w p : ℝ) *
        (∫ x in halfOpenParallelepiped M w, (supportInd (halfOpenParallelepiped M w) x : ℝ)) := by
    have hfun : Set.EqOn (fun x ↦ (signedTileCount M w x : ℝ))
        (fun x ↦ (signedTileCount M w p : ℝ) * (supportInd (halfOpenParallelepiped M w) x : ℝ))
        (halfOpenParallelepiped M w) := fun x hx ↦ by
      dsimp only; rw [hconst x, supportInd_of_mem hx, Int.cast_one, mul_one]
    rw [setIntegral_congr_fun (measurableSet_halfOpenParallelepiped hw.matrix) hfun,
      integral_const_mul]
  have hden_ne : (∫ x in halfOpenParallelepiped M w,
      (supportInd (halfOpenParallelepiped M w) x : ℝ)) ≠ 0 := by
    rw [setIntegral_supportInd_halfOpenParallelepiped hw.matrix]; exact abs_ne_zero.mpr hM.ne_zero
  rw [hnum, mul_div_cancel_right₀ _ hden_ne] at havg
  have hsign : (realSign M.det : ℝ) = Real.sign M.det := by
    rcases lt_or_gt_of_ne hM.ne_zero with hneg | hpos
    · rw [realSign_of_neg hneg, Real.sign_of_neg hneg]; norm_num
    · rw [realSign_of_pos hpos, Real.sign_of_pos hpos]; norm_num
  exact Int.cast_injective (α := ℝ) (by
    rw [havg, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, hsign])

end Papers.arxiv_2307_07900
