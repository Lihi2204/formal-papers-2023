module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Bas Lodewijks,
   "Long-range first-passage percolation on the torus", arXiv:2311.16088,
   https://arxiv.org/abs/2311.16088. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16088.TrapCoupling
public import Papers.arxiv_2311_16088.LowerBoundsTypical

/-!
# Long-Range First-Passage Percolation on the Torus: Flooding and Diameter Lower Bounds

This module builds on `Papers.«arxiv-2311.16088».TrapCoupling` and
`Papers.«arxiv-2311.16088».LowerBoundsTypical` to formalize in Lean with standard Lean axioms the
lower bounds on the flooding time and diameter from Sections 3.2–3.3 of Remco van der Hofstad and
Bas Lodewijks, *Long-range first-passage percolation on the torus*, `arXiv:2311.16088`:

1. **Deterministic reweighting and path lower bounds**: `reweightEdges_nonneg`,
   `pairWeight_reweightEdges_ge`, `pairWeight_reweightEdges_star_eq`,
   `pairWeight_reweightEdges_nonStar_eq`, `transmissionTime_reweightEdges_ge`, and
   `floodingTime_reweightEdges_ge`.
2. **Source erratum note (`eq:maxlb`)**: `trapEvent_cond_uniform_counterexample`, showing on
   `DiscreteTorus 1 3` that the sequential trap-event probabilities `P(E_k)` are strictly unequal
   across indices, so the conditioned index law `P(N = k | E_N) = P(E_k) / ∑_j P(E_j)` is
   non-uniform and the final inequality at line 839 of `eq:maxlb` does not follow verbatim; the
   proof avoids it by bounding `Bad₁` and `Bad₂` against `∑_k P(E_k)` and `Bad₃` via
   `max_k P(E_k) * ∑_k P(Bad₃_k)`.
3. **Asymptotic trap and bad-event bounds**: `sum_measureReal_trapEvent_tendsto_one`,
   `prob_trapEvent_le_exp_bound`, `sum_measureReal_janson_distortion_le`,
   `exists_prob_star_internal_lt_le`, and translation invariance `floodingTime_comp_translateEdge`
   / `measureReal_floodingTime_le_eq_zero`.
4. **Flooding and diameter lower-bound theorems**: `tendsto_prob_floodingTime_le_two_sub` and
   `tendsto_prob_fppDiameter_le_three_sub`.

## Main declarations

* `Papers.«arxiv-2311.16088».reweightEdges_nonneg`,
  `Papers.«arxiv-2311.16088».pairWeight_reweightEdges_ge`,
  `Papers.«arxiv-2311.16088».transmissionTime_reweightEdges_ge`,
  `Papers.«arxiv-2311.16088».floodingTime_reweightEdges_ge`
* `Papers.«arxiv-2311.16088».trapEvent_cond_uniform_counterexample`
* `Papers.«arxiv-2311.16088».sum_measureReal_trapEvent_tendsto_one`,
  `Papers.«arxiv-2311.16088».prob_trapEvent_le_exp_bound`,
  `Papers.«arxiv-2311.16088».sum_measureReal_janson_distortion_le`,
  `Papers.«arxiv-2311.16088».exists_prob_star_internal_lt_le`
* `Papers.«arxiv-2311.16088».tendsto_prob_floodingTime_le_two_sub`,
  `Papers.«arxiv-2311.16088».tendsto_prob_fppDiameter_le_three_sub`

## Source correspondence

* Section 3.2 (`sec:floodlb`, `eq:Tboundrad`, `eq:Tbound2`, `eq:implied2`):
  `pairWeight_reweightEdges_ge`, `transmissionTime_reweightEdges_ge`,
  `sum_measureReal_trapEvent_tendsto_one`, `prob_trapEvent_le_exp_bound`,
  `sum_measureReal_janson_distortion_le`, `exists_prob_star_internal_lt_le`, and
  `tendsto_prob_floodingTime_le_two_sub`.
* Section 3.3 (`sec-diameter-lb`, `eq:Tbound`, `eq:Wbound`, `eq:implied`, `eq:diamlb`):
  `floodingTime_reweightEdges_ge` and `tendsto_prob_fppDiameter_le_three_sub`.

## Formalization notes

* Section 3.2 (`sec:floodlb`, `eq:maxlb` in `arXiv:2311.16088`): `eq:maxlb` equates
  `n_A P({X_{v, u_N} ≥ ...} ∩ E_N) = P(X_{v, u_N} ≥ ... | E_N) ∑_k P(E_k)` (which holds
  unconditionally for uniform independent `N`) and then asserts in the final line (`.tex:839`)
  `≥ P(good events hold for N) ∑_k P(E_k)`, which conflates the conditioned index distribution
  `P(N = k | E_N) = P(E_k) / ∑_j P(E_j)` with the unconditional uniform distribution `1 / n_A`.
  `trapEvent_cond_uniform_counterexample` certifies on `DiscreteTorus 1 3` that `P(E_0) ≠ P(E_1)`,
  and `tendsto_prob_floodingTime_le_two_sub` establishes the flooding lower bound directly by
  bounding `Bad₁` and `Bad₂` uniformly in `k` against `∑_k P(E_k)` and bounding `Bad₃` via
  `prob_trapEvent_le_exp_bound` together with `avg_prob_transmissionTime_le_two_mul_le`.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_16088

/-! ### 1. Deterministic Reweighting and Path Lower Bounds -/

private lemma starEdge_eq_mkTorusEdge {d m nA : ℕ} [NeZero m]
    (u : Fin nA ↪ DiscreteTorus d m) (i : Fin nA) (w : ↥(starCompl u)) :
    starEdge u (i, w) = mkTorusEdge (u_ne_starCompl u i w.2) :=
  Subtype.ext ((starEdge_val u i w).trans (mkTorusEdge_val (u_ne_starCompl u i w.2)).symm)

private lemma pairWeight_reweightEdges_star {d m nA : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (α : ℝ) (u : Fin nA ↪ DiscreteTorus d m) (b : ℝ) (k : Fin nA) (E : TorusEdge d m → ℝ)
    (i : Fin nA) (w : ↥(starCompl u)) :
    pairWeight p α (reweightEdges p α u b k E) (u i) w.1 =
      pairWeight p α E (u i) w.1 - starMinWeight p α E u i +
        (if i < k then jansonCondExpMap (starRate p α u i) b (starMinWeight p α E u i)
          else if i = k then starMinWeight p α E u i + b else starMinWeight p α E u i) := by
  have hne : u i ≠ w.1 := u_ne_starCompl u i w.2
  have hr_pos : 0 < torusNorm p (u i - w.1) := torusNorm_pos_of_ne_zero hp (sub_ne_zero.mpr hne)
  have hmul : torusNorm p (u i - w.1) ^ α * torusNorm p (u i - w.1) ^ (-α) = 1 := by
    rw [← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero]
  have he_eq : mkTorusEdge hne = starEdge u (i, w) := (starEdge_eq_mkTorusEdge u i w).symm
  let U' : ℝ := if i < k then jansonCondExpMap (starRate p α u i) b (starMinWeight p α E u i)
    else if i = k then starMinWeight p α E u i + b else starMinWeight p α E u i
  change pairWeight p α (reweightEdges p α u b k E) (u i) w.1 =
    pairWeight p α E (u i) w.1 - starMinWeight p α E u i + U'
  rw [pairWeight_of_ne p α _ hne, pairWeight_of_ne p α E hne, edgeWeight_def, edgeWeight_def,
    he_eq, reweightEdges_starEdge, ← he_eq, edgeNorm_mkTorusEdge]
  calc torusNorm p (u i - w.1) ^ α *
        (E (mkTorusEdge hne) +
          torusNorm p (u i - w.1) ^ (-α) * (U' - starMinWeight p α E u i))
      = torusNorm p (u i - w.1) ^ α * E (mkTorusEdge hne) +
          (torusNorm p (u i - w.1) ^ α * torusNorm p (u i - w.1) ^ (-α)) *
            (U' - starMinWeight p α E u i) := by ring
    _ = torusNorm p (u i - w.1) ^ α * E (mkTorusEdge hne) - starMinWeight p α E u i + U' := by
        rw [hmul, one_mul]; ring

/-- Edge weights produced by `reweightEdges` remain nonnegative whenever the base weights are
nonnegative, `1 ≤ p`, and `0 < b`. -/
theorem reweightEdges_nonneg {d m nA : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ)
    (u : Fin nA ↪ DiscreteTorus d m) {b : ℝ} (hb : 0 < b) (k : Fin nA)
    {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e) (e : TorusEdge d m) :
    0 ≤ reweightEdges p α u b k E e := by
  classical
  by_cases he : isStarEdge u e
  · obtain ⟨⟨i, w⟩, rfl⟩ := (isStarEdge_iff u e).mp he
    have hne : u i ≠ w.1 := u_ne_starCompl u i w.2
    have hr_pos : 0 < torusNorm p (u i - w.1) := torusNorm_pos_of_ne_zero hp (sub_ne_zero.mpr hne)
    have hmul : torusNorm p (u i - w.1) ^ (-α) * torusNorm p (u i - w.1) ^ α = 1 := by
      rw [← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero]
    have hE_eq : E (starEdge u (i, w)) =
        torusNorm p (u i - w.1) ^ (-α) * pairWeight p α E (u i) w.1 := by
      rw [pairWeight_of_ne p α E hne, edgeWeight_def, ← starEdge_eq_mkTorusEdge u i w,
        starEdge_eq_mkTorusEdge, edgeNorm_mkTorusEdge, ← mul_assoc, hmul, one_mul]
    have hU_le : starMinWeight p α E u i ≤ pairWeight p α E (u i) w.1 :=
      starMinWeight_le_pairWeight p α E u i w.2
    have hU_nn : 0 ≤ starMinWeight p α E u i := starMinWeight_nonneg p α hE u i
    have hU'_nn : 0 ≤ if i < k then
        jansonCondExpMap (starRate p α u i) b (starMinWeight p α E u i)
        else if i = k then starMinWeight p α E u i + b else starMinWeight p α E u i := by
      split_ifs
      · exact jansonCondExpMap_nonneg (starRate_pos hp α u ⟨w.1, w.2⟩ i) hb hU_nn
      · exact add_nonneg hU_nn hb.le
      · exact hU_nn
    rw [reweightEdges_starEdge, hE_eq, ← mul_add]
    exact mul_nonneg (Real.rpow_nonneg hr_pos.le _) (by linarith)
  · rw [reweightEdges_nonStar p α u b k E he]
    exact hE e

/-- Global pairwise edge-weight lower bound `T'_{x,y} ≥ θ * T_{x,y}` (`eq:Tbound2`) under the
Janson distortion condition on indices `i < k`. -/
theorem pairWeight_reweightEdges_ge {d m nA : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ)
    (u : Fin nA ↪ DiscreteTorus d m) {b θ : ℝ} (hb : 0 < b) (hθ₁ : θ ≤ 1)
    (k : Fin nA) {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e)
    (h1 : ∀ i < k, θ * starMinWeight p α E u i ≤
      jansonCondExpMap (starRate p α u i) b (starMinWeight p α E u i))
    (x y : DiscreteTorus d m) :
    θ * pairWeight p α E x y ≤ pairWeight p α (reweightEdges p α u b k E) x y := by
  classical
  by_cases hxy : x = y
  · subst hxy; simp
  · let e : TorusEdge d m := mkTorusEdge hxy
    by_cases he : isStarEdge u e
    · obtain ⟨⟨i, w⟩, hiw⟩ := (isStarEdge_iff u e).mp he
      have hsym : s(u i, w.1) = s(x, y) := by
        simpa [e, starEdge_val, mkTorusEdge_val] using congrArg Subtype.val hiw
      have hstar : θ * pairWeight p α E (u i) w.1 ≤
          pairWeight p α (reweightEdges p α u b k E) (u i) w.1 := by
        rw [pairWeight_reweightEdges_star hp α u b k E i w]
        have hU_le : starMinWeight p α E u i ≤ pairWeight p α E (u i) w.1 :=
          starMinWeight_le_pairWeight p α E u i w.2
        have hU_nn : 0 ≤ starMinWeight p α E u i := starMinWeight_nonneg p α hE u i
        have hU'_ge : θ * starMinWeight p α E u i ≤
            if i < k then jansonCondExpMap (starRate p α u i) b (starMinWeight p α E u i)
            else if i = k then starMinWeight p α E u i + b else starMinWeight p α E u i := by
          split_ifs with hik _
          · exact h1 i hik
          · nlinarith
          · nlinarith
        nlinarith
      rcases Sym2.eq_iff.mp hsym with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rwa [← hx, ← hy]
      · rw [pairWeight_comm p α E x y, pairWeight_comm p α (reweightEdges p α u b k E) x y]
        rwa [← hx, ← hy]
    · rw [pairWeight_of_ne p α (reweightEdges p α u b k E) hxy, pairWeight_of_ne p α E hxy]
      have hrew : edgeWeight p α (reweightEdges p α u b k E) (mkTorusEdge hxy) =
          edgeWeight p α E (mkTorusEdge hxy) := by
        rw [edgeWeight_def, edgeWeight_def, reweightEdges_nonStar p α u b k E he]
      rw [hrew]
      exact mul_le_of_le_one_left (edgeWeight_nonneg (hE _)) hθ₁

/-- Exact star-edge increment at index `k`: `T'_{u_k, w} = T_{u_k, w} + b` for `w ∈ starCompl u`.
-/
theorem pairWeight_reweightEdges_star_eq {d m nA : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (α : ℝ) (u : Fin nA ↪ DiscreteTorus d m) (b : ℝ) (k : Fin nA) (E : TorusEdge d m → ℝ)
    {w : DiscreteTorus d m} (hw : w ∈ starCompl u) :
    pairWeight p α (reweightEdges p α u b k E) (u k) w = pairWeight p α E (u k) w + b := by
  rw [pairWeight_reweightEdges_star hp α u b k E k ⟨w, hw⟩]
  simp only [lt_self_iff_false, ↓reduceIte]
  ring

/-- Non-star invariance between distinct vertices in `A`: `T'_{u_k, u_i} = T_{u_k, u_i}` for
`i ≠ k`. -/
theorem pairWeight_reweightEdges_nonStar_eq {d m nA : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (u : Fin nA ↪ DiscreteTorus d m) (b : ℝ) (k : Fin nA) (E : TorusEdge d m → ℝ)
    {i : Fin nA} (hik : i ≠ k) :
    pairWeight p α (reweightEdges p α u b k E) (u k) (u i) = pairWeight p α E (u k) (u i) := by
  have hne : u k ≠ u i := u.injective.ne hik.symm
  have hnot : ¬isStarEdge u (mkTorusEdge hne) := by
    intro hstar
    obtain ⟨⟨j, w⟩, heq⟩ := (isStarEdge_iff u (mkTorusEdge hne)).mp hstar
    have hsym : s(u j, w.1) = s(u k, u i) := by
      simpa [starEdge_val, mkTorusEdge_val] using congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact u_ne_starCompl u i w.2 h2.symm
    · exact u_ne_starCompl u k w.2 h2.symm
  rw [pairWeight_of_ne p α (reweightEdges p α u b k E) hne, pairWeight_of_ne p α E hne,
    edgeWeight_def, edgeWeight_def, reweightEdges_nonStar p α u b k E hnot]

private lemma pathWeight_reweightEdges_ge {d m nA : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (α : ℝ) (u : Fin nA ↪ DiscreteTorus d m) {b θ : ℝ} (hb : 0 < b) (hθ₁ : θ ≤ 1)
    (k : Fin nA) {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e)
    (h1 : ∀ i < k, θ * starMinWeight p α E u i ≤
      jansonCondExpMap (starRate p α u i) b (starMinWeight p α E u i))
    {x y : DiscreteTorus d m} (π : (TorusGraph d m).Path x y) :
    θ * pathWeight p α E π ≤ pathWeight p α (reweightEdges p α u b k E) π := by
  rcases π with ⟨w, hw⟩
  induction w with
  | nil => simp [pathWeight_def]
  | @cons a c z hadj q ih =>
    have hq : q.IsPath := hw.of_cons
    rw [pathWeight_cons p α E hadj q hw, pathWeight_cons p α _ hadj q hw]
    have hstep : θ * edgeWeight p α E (mkTorusEdge hadj.ne) ≤
        edgeWeight p α (reweightEdges p α u b k E) (mkTorusEdge hadj.ne) := by
      simpa [pairWeight_of_ne p α _ hadj.ne] using
        pairWeight_reweightEdges_ge hp α u hb hθ₁ k hE h1 a c
    linarith [ih hq]

private lemma transmissionTime_reweightEdges_ge_of_ne {d m nA : ℕ} [NeZero m] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (α : ℝ) (u : Fin nA ↪ DiscreteTorus d m) {b θ t_A : ℝ} (hb : 0 < b)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (k : Fin nA) {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e)
    (h1 : ∀ i < k, θ * starMinWeight p α E u i ≤
      jansonCondExpMap (starRate p α u i) b (starMinWeight p α E u i))
    (h2 : ∀ i ≠ k, t_A ≤ pairWeight p α E (u k) (u i))
    {z : DiscreteTorus d m} (hz : u k ≠ z) :
    min t_A (b + θ * transmissionTime p α E (u k) z) ≤
      transmissionTime p α (reweightEdges p α u b k E) (u k) z := by
  obtain ⟨π, hπ_eq⟩ :=
    exists_path_pathWeight_eq_transmissionTime p α (reweightEdges p α u b k E) (u k) z
  rw [← hπ_eq]
  cases hw : π.1 with
  | nil => exact False.elim (hz rfl)
  | @cons a w₁ b' hadj q =>
    have hπ_path : (SimpleGraph.Walk.cons hadj q).IsPath := hw ▸ π.2
    have hπ_sub : π = ⟨SimpleGraph.Walk.cons hadj q, hπ_path⟩ := by ext1; exact hw
    have hq_path : q.IsPath := hπ_path.of_cons
    rw [hπ_sub, pathWeight_cons]
    have hfirst_eq : edgeWeight p α (reweightEdges p α u b k E) (mkTorusEdge hadj.ne) =
        pairWeight p α (reweightEdges p α u b k E) (u k) w₁ :=
      (pairWeight_of_ne p α (reweightEdges p α u b k E) hadj.ne).symm
    rw [hfirst_eq]
    by_cases hw₁ : w₁ ∈ starCompl u
    · refine min_le_of_right_le ?_
      rw [pairWeight_reweightEdges_star_eq hp α u b k E hw₁]
      have htail := pathWeight_reweightEdges_ge hp α u hb hθ₁ k hE h1 ⟨q, hq_path⟩
      have hfirst_le : θ * pairWeight p α E (u k) w₁ ≤ pairWeight p α E (u k) w₁ :=
        mul_le_of_le_one_left (pairWeight_nonneg hE (u k) w₁) hθ₁
      have horig_le : transmissionTime p α E (u k) z ≤
          pairWeight p α E (u k) w₁ + pathWeight p α E ⟨q, hq_path⟩ := by
        have h_eq : pairWeight p α E (u k) w₁ + pathWeight p α E ⟨q, hq_path⟩ =
            pathWeight p α E ⟨SimpleGraph.Walk.cons hadj q, hπ_path⟩ := by
          rw [pathWeight_cons, pairWeight_of_ne p α E hadj.ne]
        rw [h_eq]
        exact transmissionTime_le_pathWeight p α E _
      nlinarith
    · refine min_le_of_left_le ?_
      have hw₁_map : w₁ ∈ Finset.univ.map u := by
        by_contra hnot
        exact hw₁ (by rw [starCompl_def]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w₁, hnot⟩)
      obtain ⟨i, _, hi_eq⟩ := Finset.mem_map.mp hw₁_map
      have hik : i ≠ k := fun h ↦ hadj.ne (by rw [← hi_eq, h])
      have hfirst : pairWeight p α (reweightEdges p α u b k E) (u k) w₁ =
          pairWeight p α E (u k) w₁ := by
        rw [← hi_eq]
        exact pairWeight_reweightEdges_nonStar_eq p α u b k E hik
      rw [hfirst]
      have h2i : t_A ≤ pairWeight p α E (u k) w₁ := hi_eq ▸ h2 i hik
      have htail_nn : 0 ≤ pathWeight p α (reweightEdges p α u b k E) ⟨q, hq_path⟩ :=
        pathWeight_nonneg (reweightEdges_nonneg hp α u hb k hE) _
      linarith

/-- Deterministic path lower bound for `transmissionTime` under `reweightEdges` (`eq:Tboundrad`):
assuming `θ * U_i ≤ f_i(U_i)` for `i < k` and `t_A ≤ T_{u_k, u_i}` for `i ≠ k`, every path
from `u_k` to `v ∈ starCompl u` has reweighted cost at least `min t_A (b + θ * X_{u_k, v})`. -/
theorem transmissionTime_reweightEdges_ge {d m nA : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (α : ℝ) (u : Fin nA ↪ DiscreteTorus d m) {b θ t_A : ℝ} (hb : 0 < b) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1) (k : Fin nA) {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e)
    {v : DiscreteTorus d m} (hv : v ∈ starCompl u)
    (h1 : ∀ i < k, θ * starMinWeight p α E u i ≤
      jansonCondExpMap (starRate p α u i) b (starMinWeight p α E u i))
    (h2 : ∀ i ≠ k, t_A ≤ pairWeight p α E (u k) (u i)) :
    min t_A (b + θ * transmissionTime p α E (u k) v) ≤
      transmissionTime p α (reweightEdges p α u b k E) (u k) v :=
  transmissionTime_reweightEdges_ge_of_ne hp α u hb hθ₀ hθ₁ k hE h1 h2
    (u_ne_starCompl u k hv)

/-- Deterministic flooding-time lower bound under `reweightEdges` (`eq:Wbound`): if `t_Y > 0`
and `t_Y ≤ floodingTime p α E (u k)`, then `min t_A (b + θ * t_Y) ≤ floodingTime p α E' (u k)`.
-/
theorem floodingTime_reweightEdges_ge {d m nA : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (α : ℝ) (u : Fin nA ↪ DiscreteTorus d m) {b θ t_A t_Y : ℝ} (hb : 0 < b) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1) (htY : 0 < t_Y) (k : Fin nA) {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e)
    (h1 : ∀ i < k, θ * starMinWeight p α E u i ≤
      jansonCondExpMap (starRate p α u i) b (starMinWeight p α E u i))
    (h2 : ∀ i ≠ k, t_A ≤ pairWeight p α E (u k) (u i))
    (hY : t_Y ≤ floodingTime p α E (u k)) :
    min t_A (b + θ * t_Y) ≤ floodingTime p α (reweightEdges p α u b k E) (u k) := by
  obtain ⟨z, -, hz_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun w : DiscreteTorus d m ↦ transmissionTime p α E (u k) w
  have hz_ge : t_Y ≤ transmissionTime p α E (u k) z := by
    rw [← hz_eq, ← floodingTime_def]; exact hY
  have hne : u k ≠ z := by
    intro heq
    rw [← heq, transmissionTime_self hE] at hz_ge
    linarith
  have hstep := transmissionTime_reweightEdges_ge_of_ne hp α u hb hθ₀ hθ₁ k hE h1 h2 hne
  have hmono : min t_A (b + θ * t_Y) ≤ min t_A (b + θ * transmissionTime p α E (u k) z) :=
    min_le_min le_rfl (by nlinarith)
  exact hmono.trans (hstep.trans (transmissionTime_le_floodingTime p α _ (u k) z))

/-! ### 2. Source Erratum Note (`eq:maxlb` Counterexample) -/

/-- Exact counterexample to index-uniformity in `eq:maxlb`: on `DiscreteTorus 1 3` with any
`u : Fin 2 ↪ DiscreteTorus 1 3` and `b > 0`, the sequential trap events `E_0` and `E_1` satisfy
`P(E_1) < P(E_0)`, hence `P(E_0) ≠ P(E_1)`. -/
theorem trapEvent_cond_uniform_counterexample {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ)
    (u : Fin 2 ↪ DiscreteTorus 1 3) {b : ℝ} (hb : 0 < b) :
    (edgeSpaceMeasure 1 3).real {E | trapEvent p α E u b 0} ≠
      (edgeSpaceMeasure 1 3).real {E | trapEvent p α E u b 1} := by
  have hcard_c : (starCompl u).card = 1 := by
    rw [starCompl_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      card_discreteTorus, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    norm_num
  obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp hcard_c
  have hB : (starCompl u).Nonempty := ⟨w₀, hw₀ ▸ Finset.mem_singleton_self w₀⟩
  have hneg : u 1 - w₀ = -(u 0 - w₀) := by
    have h01 : (u 0 - w₀) 0 ≠ (u 1 - w₀) 0 := fun h ↦ u.injective.ne
      (by decide : (0 : Fin 2) ≠ 1) (sub_left_injective (by ext i; fin_cases i; exact h))
    have h0nz : (u 0 - w₀) 0 ≠ 0 :=
      sub_ne_zero.mpr (u_ne_starCompl u 0 (hw₀ ▸ Finset.mem_singleton_self w₀)) ∘
        fun h ↦ by ext i; fin_cases i; exact h
    have h1nz : (u 1 - w₀) 0 ≠ 0 :=
      sub_ne_zero.mpr (u_ne_starCompl u 1 (hw₀ ▸ Finset.mem_singleton_self w₀)) ∘
        fun h ↦ by ext i; fin_cases i; exact h
    ext i; fin_cases i
    rcases (by decide : ∀ x y : ZMod 3, x ≠ 0 → y ≠ 0 → x ≠ y → y = -x)
        ((u 0 - w₀) 0) ((u 1 - w₀) 0) h0nz h1nz h01 with h
    exact h
  have hμ_eq : starRate p α u 1 = starRate p α u 0 := by
    rw [starRate_def, starRate_def, hw₀, Finset.sum_singleton, Finset.sum_singleton, hneg,
      torusNorm_neg]
  have hμ_pos : 0 < starRate p α u 0 := starRate_pos hp α u hB 0
  let q : ℝ := Real.exp (-(starRate p α u 0 * b))
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hμ_pos hb))
  have hp0 : (edgeSpaceMeasure 1 3).real {E | trapEvent p α E u b 0} = q := by
    rw [measureReal_trapEvent hp α u hB hb 0, Fin.prod_univ_two]
    simp [q]
  have hp1 : (edgeSpaceMeasure 1 3).real {E | trapEvent p α E u b 1} = (1 - q) * q := by
    rw [measureReal_trapEvent hp α u hB hb 1, Fin.prod_univ_two, hμ_eq]
    simp [q]
  rw [hp0, hp1]
  nlinarith

/-! ### 3. Asymptotic Trap Event and Bad-Event Probability Bounds -/

private lemma tendsto_torusVol_atTop {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun m : ℕ ↦ ((m ^ d : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by omega : d ≠ 0))

private lemma tendsto_torusVol_rpow_pos_atTop {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun m : ℕ ↦ (((m ^ d : ℕ) : ℝ)) ^ η) atTop atTop :=
  (tendsto_rpow_atTop hη).comp (tendsto_torusVol_atTop hd)

private lemma tendsto_torusVol_rpow_neg_nhds_zero {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun m : ℕ ↦ (((m ^ d : ℕ) : ℝ)) ^ (-η)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hη).comp (tendsto_torusVol_atTop hd)

private lemma tendsto_log_torusVol_mul_rpow_neg_nhds_zero {d : ℕ} (hd : 1 ≤ d) {η : ℝ}
    (hη : 0 < η) :
    Tendsto (fun m : ℕ ↦ Real.log ((m ^ d : ℕ) : ℝ) * (((m ^ d : ℕ) : ℝ)) ^ (-η)) atTop
      (𝓝 0) := by
  have hlog : Tendsto (fun m : ℕ ↦ Real.log ((m ^ d : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_torusVol_atTop hd)
  have hbase := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (hlog.const_mul_atTop' hη)).const_mul (1 / η)
  rw [mul_zero] at hbase
  refine hbase.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm2
  have hn_pos : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) := by positivity
  dsimp only [Function.comp_apply]
  rw [pow_one, Real.rpow_def_of_pos hn_pos,
    show -(η * Real.log ((m ^ d : ℕ) : ℝ)) = Real.log ((m ^ d : ℕ) : ℝ) * (-η) by ring]
  field_simp [hη.ne']

private lemma one_le_dim_of_lt {d : ℕ} {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) : 1 ≤ d := by
  have hd_pos : (0 : ℝ) < d := lt_of_le_of_lt hα₀ hαd
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h ↦ by simp [h] at hd_pos)

private lemma two_le_torusVol {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) : (2 : ℕ) ≤ m ^ d :=
  le_trans hm (Nat.le_self_pow (by omega : d ≠ 0) m)

private lemma one_lt_torusVol {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    (1 : ℝ) < ((m ^ d : ℕ) : ℝ) := by
  exact_mod_cast two_le_torusVol hd hm

private lemma torusVol_pos {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    (0 : ℝ) < ((m ^ d : ℕ) : ℝ) :=
  lt_trans zero_lt_one (one_lt_torusVol hd hm)

private lemma log_torusVol_pos {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    0 < Real.log ((m ^ d : ℕ) : ℝ) :=
  Real.log_pos (one_lt_torusVol hd hm)

private lemma torus_rpow_sub_eq {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (α : ℝ) :
    (m : ℝ) ^ ((d : ℝ) - α) = (((m ^ d : ℕ) : ℝ)) ^ (1 - α / (d : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  rw [Nat.cast_pow, ← Real.rpow_natCast (m : ℝ) d, ← Real.rpow_mul hm_pos.le]
  congr 1; field_simp [(by positivity : (d : ℝ) ≠ 0)]

private lemma nA_ge_one {d m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : δ ≤ 1) :
    1 ≤ Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ)) := by
  rw [Nat.one_le_floor_iff]
  exact Real.one_le_rpow (by exact_mod_cast Nat.one_le_pow d m (by omega)) (by linarith)

private lemma nA_lt_torusVol {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) {δ : ℝ} (hδ : 0 < δ) :
    Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ)) < m ^ d := by
  have hpow_lt : ((m ^ d : ℕ) : ℝ) ^ (1 - δ) < ((m ^ d : ℕ) : ℝ) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (one_lt_torusVol hd hm) (by linarith : 1 - δ < 1)
  exact_mod_cast (Nat.floor_le (by positivity)).trans_lt hpow_lt

private lemma exists_starRate_rel_gap_bound {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) (δ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ) [NeZero m], 2 ≤ m →
      ∀ (u : Fin (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ))) ↪ DiscreteTorus d m)
        (i : Fin (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ)))),
        (torusRateSum d m p α - starRate p α u i) / torusRateSum d m p α ≤
          K * (((m ^ d : ℕ) : ℝ)) ^ (-(δ * (1 - α / (d : ℝ)))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_starRate_lower_bound hd hp hα₀ hαd
  obtain ⟨c_lo, _, hc_lo_pos, _, hc_bounds⟩ := exists_torusRateSum_bounds hd hp hα₀ hαd
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have h1α_pos : 0 < 1 - α / (d : ℝ) := sub_pos.mpr ((div_lt_one hd_pos).mpr hαd)
  refine ⟨C / c_lo, div_pos hC_pos hc_lo_pos, fun m _ hm2 u i ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) := torusVol_pos hd hm2
  have hR_lo : c_lo * (m : ℝ) ^ ((d : ℝ) - α) ≤ torusRateSum d m p α := (hc_bounds m hm2).1
  have hgap := hC m u i
  have hcard_le : ((Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ)) - 1 : ℕ) : ℝ) ≤
      (((m ^ d : ℕ) : ℝ)) ^ (1 - δ) := by
    have h1 : ((Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ)) - 1 : ℕ) : ℝ) ≤
        (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ)) : ℝ) := by
      exact_mod_cast Nat.sub_le _ 1
    exact h1.trans (Nat.floor_le (by positivity))
  have hpow_le : ((Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ)) - 1 : ℕ) : ℝ) ^ (1 - α / (d : ℝ)) ≤
      (((m ^ d : ℕ) : ℝ)) ^ ((1 - δ) * (1 - α / (d : ℝ))) := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le h1α_pos.le).trans_eq ?_
    rw [← Real.rpow_mul hn_pos.le]
  have hsub_le : torusRateSum d m p α - starRate p α u i ≤
      C * (((m ^ d : ℕ) : ℝ)) ^ ((1 - δ) * (1 - α / (d : ℝ))) :=
    (by linarith : torusRateSum d m p α - starRate p α u i ≤ _).trans
      (mul_le_mul_of_nonneg_left hpow_le hC_pos.le)
  calc (torusRateSum d m p α - starRate p α u i) / torusRateSum d m p α
      ≤ (C * (((m ^ d : ℕ) : ℝ)) ^ ((1 - δ) * (1 - α / (d : ℝ)))) /
          (c_lo * (m : ℝ) ^ ((d : ℝ) - α)) :=
        div_le_div₀ (by positivity) hsub_le
          (mul_pos hc_lo_pos (Real.rpow_pos_of_pos hm_pos _)) hR_lo
    _ = (C / c_lo) * ((((m ^ d : ℕ) : ℝ)) ^ ((1 - δ) * (1 - α / (d : ℝ))) /
          (((m ^ d : ℕ) : ℝ)) ^ (1 - α / (d : ℝ))) := by
        rw [torus_rpow_sub_eq hd hm2 α]; ring
    _ = (C / c_lo) * (((m ^ d : ℕ) : ℝ)) ^ (-(δ * (1 - α / (d : ℝ)))) := by
        rw [← Real.rpow_sub hn_pos]; congr 2; ring

private lemma eventually_starRate_rel_gap_log_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) {δ : ℝ} (hδ₀ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero m]
      (u : Fin (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ))) ↪ DiscreteTorus d m)
      (i : Fin (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ)))),
      (torusRateSum d m p α - starRate p α u i) / torusRateSum d m p α *
        Real.log ((m ^ d : ℕ) : ℝ) ≤ Real.log 2 := by
  obtain ⟨K, _, hK⟩ := exists_starRate_rel_gap_bound hd hp hα₀ hαd δ
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hη_pos : 0 < δ * (1 - α / (d : ℝ)) :=
    mul_pos hδ₀ (sub_pos.mpr ((div_lt_one hd_pos).mpr hαd))
  have hev_log : ∀ᶠ m : ℕ in atTop,
      K * (Real.log ((m ^ d : ℕ) : ℝ) *
        (((m ^ d : ℕ) : ℝ)) ^ (-(δ * (1 - α / (d : ℝ))))) ≤ Real.log 2 :=
    ((tendsto_log_torusVol_mul_rpow_neg_nhds_zero hd hη_pos).const_mul K).eventually
      (Iic_mem_nhds (by rw [mul_zero]; exact Real.log_pos (by norm_num)))
  filter_upwards [eventually_ge_atTop 2, hev_log] with m hm2 hlog_le _ u i
  exact (mul_le_mul_of_nonneg_right (hK m hm2 u i) (log_torusVol_pos hd hm2).le).trans
    ((le_of_eq (by ring)).trans hlog_le)

private lemma starRate_gap_mul_b_le {d m : ℕ} [NeZero m] (hd : 1 ≤ d) (hm : 2 ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {α δ : ℝ} (hδ₀ : 0 ≤ δ)
    (u : Fin (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ))) ↪ DiscreteTorus d m)
    (k : Fin (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ))))
    (hrel : (torusRateSum d m p α - starRate p α u k) / torusRateSum d m p α *
      Real.log ((m ^ d : ℕ) : ℝ) ≤ Real.log 2) :
    (torusRateSum d m p α - starRate p α u k) *
      ((1 - 2 * δ) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)) ≤ Real.log 2 := by
  have hR_pos := torusRateSum_pos hd hm hp α
  have hlog_pos := log_torusVol_pos hd hm
  have heq : (torusRateSum d m p α - starRate p α u k) *
        ((1 - 2 * δ) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)) =
      (1 - 2 * δ) * ((torusRateSum d m p α - starRate p α u k) / torusRateSum d m p α *
        Real.log ((m ^ d : ℕ) : ℝ)) := by ring
  have hrel_nn : 0 ≤ (torusRateSum d m p α - starRate p α u k) / torusRateSum d m p α *
      Real.log ((m ^ d : ℕ) : ℝ) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr (starRate_le_torusRateSum hp α u k)) hR_pos.le)
      hlog_pos.le
  rw [heq]
  exact (mul_le_of_le_one_left hrel_nn (by linarith)).trans hrel

/-- The total probability of the disjoint trap events `E_k` (`k < ⌊n^{1 - δ}⌋`) converges to `1`
as `m → ∞` for any sequence of embeddings `u m : Fin ⌊n^{1 - δ}⌋ ↪ DiscreteTorus d m`. -/
theorem sum_measureReal_trapEvent_tendsto_one {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₂ : δ < 1 / 2)
    (u : ∀ m : ℕ, Fin (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ))) ↪ DiscreteTorus d m) :
    Tendsto (fun m : ℕ ↦
      if hm : m = 0 then (0 : ℝ)
      else
        let _ : NeZero m := ⟨hm⟩
        ∑ k : Fin (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ))),
          (edgeSpaceMeasure d m).real
            {E | trapEvent p α E (u m)
              ((1 - 2 * δ) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)) k})
      atTop (𝓝 1) := by
  have hd : 1 ≤ d := one_le_dim_of_lt hα₀ hαd
  have hlim_lo : Tendsto (fun m : ℕ ↦ 1 - Real.exp (-(1 / 2 : ℝ) * (((m ^ d : ℕ) : ℝ)) ^ δ))
      atTop (𝓝 1) := by
    have hexp : Tendsto (fun m : ℕ ↦ Real.exp (-(1 / 2 : ℝ) * (((m ^ d : ℕ) : ℝ)) ^ δ))
        atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_neg_atTop_atBot.comp
          ((tendsto_torusVol_rpow_pos_atTop hd hδ₀).const_mul_atTop'
            (by norm_num : (0 : ℝ) < 1 / 2))).congr fun m ↦ by dsimp; ring)
    simpa using tendsto_const_nhds.sub hexp
  have hev_ge2 : ∀ᶠ m : ℕ in atTop, (2 : ℝ) ≤ (((m ^ d : ℕ) : ℝ)) ^ (1 - δ) :=
    (tendsto_torusVol_rpow_pos_atTop hd (by linarith : 0 < 1 - δ)).eventually_ge_atTop 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, hev_ge2] with m hm2 hm_pow2
    have hm0 : m ≠ 0 := by omega
    let _ : NeZero m := ⟨hm0⟩
    rw [dite_eq_right hm0]
    have hn_pos : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) := torusVol_pos hd hm2
    have hR_pos : 0 < torusRateSum d m p α := torusRateSum_pos hd hm2 hp α
    let b : ℝ := (1 - 2 * δ) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)
    have hb_pos : 0 < b := mul_pos (by linarith) (div_pos (log_torusVol_pos hd hm2) hR_pos)
    have hB : (starCompl (u m)).Nonempty :=
      starCompl_nonempty_of_lt (u m) (nA_lt_torusVol hd hm2 hδ₀)
    rw [sum_measureReal_trapEvent hp α (u m) hB hb_pos]
    have hRb : Real.exp (-(torusRateSum d m p α * b)) =
        (((m ^ d : ℕ) : ℝ)) ^ (-(1 - 2 * δ)) := by
      have heq : -(torusRateSum d m p α * b) = Real.log ((m ^ d : ℕ) : ℝ) * (-(1 - 2 * δ)) := by
        dsimp [b]; field_simp [hR_pos.ne']
      rw [heq, ← Real.rpow_def_of_pos hn_pos]
    have hterm_le : ∀ i : Fin (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ))),
        1 - Real.exp (-(starRate p α (u m) i * b)) ≤
          Real.exp (-((((m ^ d : ℕ) : ℝ)) ^ (-(1 - 2 * δ)))) := fun i ↦ by
      have hμ_le := starRate_le_torusRateSum hp α (u m) i
      have hexp_ge : (((m ^ d : ℕ) : ℝ)) ^ (-(1 - 2 * δ)) ≤
          Real.exp (-(starRate p α (u m) i * b)) := by
        rw [← hRb]; exact Real.exp_le_exp.mpr (by nlinarith)
      linarith [Real.add_one_le_exp (-((((m ^ d : ℕ) : ℝ)) ^ (-(1 - 2 * δ))))]
    have hterm_nn : ∀ i : Fin (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ))),
        0 ≤ 1 - Real.exp (-(starRate p α (u m) i * b)) := fun i ↦
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (by nlinarith [starRate_pos hp α (u m) hB i, hb_pos]))
    have hprod_le : ∏ i : Fin (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ))),
          (1 - Real.exp (-(starRate p α (u m) i * b))) ≤
        Real.exp (-((Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ)) : ℝ) *
          (((m ^ d : ℕ) : ℝ)) ^ (-(1 - 2 * δ)))) := by
      refine (Finset.prod_le_prod₀ (fun i _ ↦ hterm_nn i) (fun i _ ↦ hterm_le i)).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      exact le_of_eq (by congr 1; ring)
    have hnA_ge : (1 / 2 : ℝ) * (((m ^ d : ℕ) : ℝ)) ^ (1 - δ) ≤
        Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ)) := by
      linarith [Nat.sub_one_lt_floor ((((m ^ d : ℕ) : ℝ)) ^ (1 - δ))]
    have hpow_mul : (((m ^ d : ℕ) : ℝ)) ^ (1 - δ) * (((m ^ d : ℕ) : ℝ)) ^ (-(1 - 2 * δ)) =
        (((m ^ d : ℕ) : ℝ)) ^ δ := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hexp_arg : -(1 / 2 : ℝ) * (((m ^ d : ℕ) : ℝ)) ^ δ ≥
        -((Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ)) : ℝ) *
          (((m ^ d : ℕ) : ℝ)) ^ (-(1 - 2 * δ))) := by
      have h1 : (1 / 2 : ℝ) * (((m ^ d : ℕ) : ℝ)) ^ δ ≤
          (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ)) : ℝ) *
            (((m ^ d : ℕ) : ℝ)) ^ (-(1 - 2 * δ)) := by
        calc (1 / 2 : ℝ) * (((m ^ d : ℕ) : ℝ)) ^ δ
            = ((1 / 2 : ℝ) * (((m ^ d : ℕ) : ℝ)) ^ (1 - δ)) *
                (((m ^ d : ℕ) : ℝ)) ^ (-(1 - 2 * δ)) := by rw [mul_assoc, hpow_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right hnA_ge (by positivity)
      linarith
    linarith [Real.exp_le_exp.mpr hexp_arg]
  · filter_upwards [eventually_ge_atTop 2] with m hm2
    have hm0 : m ≠ 0 := by omega
    let _ : NeZero m := ⟨hm0⟩
    rw [dite_eq_right hm0]
    have hb_pos : 0 < (1 - 2 * δ) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α) :=
      mul_pos (by linarith) (div_pos (log_torusVol_pos hd hm2) (torusRateSum_pos hd hm2 hp α))
    have hB : (starCompl (u m)).Nonempty :=
      starCompl_nonempty_of_lt (u m) (nA_lt_torusVol hd hm2 hδ₀)
    rw [sum_measureReal_trapEvent hp α (u m) hB hb_pos]
    have hprod_nn : 0 ≤ ∏ i : Fin (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ))),
        (1 - Real.exp (-(starRate p α (u m) i *
          ((1 - 2 * δ) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α))))) :=
      Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (by nlinarith [starRate_pos hp α (u m) hB i, hb_pos]))
    linarith

/-- Uniform asymptotic upper bound `P(E_k) ≤ 2 * n^{-(1 - 2δ)}` on every trap event `E_k`,
holding eventually in `m` uniformly over all embeddings `u` and indices `k`. -/
theorem prob_trapEvent_le_exp_bound {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₂ : δ < 1 / 2) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero m]
      (u : Fin (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ))) ↪ DiscreteTorus d m)
      (k : Fin (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ)))),
      (edgeSpaceMeasure d m).real
        {E | trapEvent p α E u
          ((1 - 2 * δ) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)) k} ≤
        2 * (((m ^ d : ℕ) : ℝ)) ^ (-(1 - 2 * δ)) := by
  have hd : 1 ≤ d := one_le_dim_of_lt hα₀ hαd
  filter_upwards [eventually_ge_atTop 2,
    eventually_starRate_rel_gap_log_le hd hp hα₀ hαd hδ₀] with m hm2 hrel _ u k
  have hn_pos : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) := torusVol_pos hd hm2
  have hR_pos : 0 < torusRateSum d m p α := torusRateSum_pos hd hm2 hp α
  let b : ℝ := (1 - 2 * δ) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)
  have hb_pos : 0 < b := mul_pos (by linarith) (div_pos (log_torusVol_pos hd hm2) hR_pos)
  have hB : (starCompl u).Nonempty := starCompl_nonempty_of_lt u (nA_lt_torusVol hd hm2 hδ₀)
  have hmono : (edgeSpaceMeasure d m).real {E | trapEvent p α E u b k} ≤
      (edgeSpaceMeasure d m).real {E | b < starMinWeight p α E u k} :=
    measureReal_mono fun E hE ↦ ((trapEvent_iff p α E u b k).mp hE).1
  rw [measureReal_Ioi_starMinWeight hp α u hB k hb_pos.le] at hmono
  have hgap := starRate_gap_mul_b_le hd hm2 hp hδ₀.le u k (hrel u k)
  have hexp_eq : -(starRate p α u k * b) =
      Real.log ((m ^ d : ℕ) : ℝ) * (-(1 - 2 * δ)) +
        (torusRateSum d m p α - starRate p α u k) * b := by
    dsimp [b]; field_simp [hR_pos.ne']; ring
  refine hmono.trans ?_
  rw [hexp_eq, Real.exp_add, ← Real.rpow_def_of_pos hn_pos]
  calc (((m ^ d : ℕ) : ℝ)) ^ (-(1 - 2 * δ)) *
        Real.exp ((torusRateSum d m p α - starRate p α u k) * b)
      ≤ (((m ^ d : ℕ) : ℝ)) ^ (-(1 - 2 * δ)) * Real.exp (Real.log 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hgap) (by positivity)
    _ = 2 * (((m ^ d : ℕ) : ℝ)) ^ (-(1 - 2 * δ)) := by
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]

/-- Uniform asymptotic bound on the Janson distortion bad event (`Bad₁`): eventually in `m`, for
every embedding `u`, `∑_i P(0 < U_i ∧ f_i(U_i) ≤ (1 - 2δ) U_i) ≤ 2 * exp 1 * n^{-δ}`. -/
theorem sum_measureReal_janson_distortion_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₄ : δ ≤ 1 / 4) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero m]
      (u : Fin (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ))) ↪ DiscreteTorus d m),
      ∑ i : Fin (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ))),
        (edgeSpaceMeasure d m).real {E | 0 < starMinWeight p α E u i ∧
          jansonCondExpMap (starRate p α u i)
            ((1 - 2 * δ) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α))
            (starMinWeight p α E u i) ≤ (1 - 2 * δ) * starMinWeight p α E u i} ≤
        2 * Real.exp 1 * (((m ^ d : ℕ) : ℝ)) ^ (-δ) := by
  have hd : 1 ≤ d := one_le_dim_of_lt hα₀ hαd
  have hev_big : ∀ᶠ m : ℕ in atTop,
      1 / δ + Real.log 2 ≤ (1 - 2 * δ) * Real.log ((m ^ d : ℕ) : ℝ) :=
    ((Real.tendsto_log_atTop.comp (tendsto_torusVol_atTop hd)).const_mul_atTop
      (by linarith : 0 < 1 - 2 * δ)).eventually_ge_atTop (1 / δ + Real.log 2)
  filter_upwards [eventually_ge_atTop 2,
    eventually_starRate_rel_gap_log_le hd hp hα₀ hαd hδ₀, hev_big] with m hm2 hrel_ev hbig _ u
  have hn_pos : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) := torusVol_pos hd hm2
  have hR_pos : 0 < torusRateSum d m p α := torusRateSum_pos hd hm2 hp α
  let b : ℝ := (1 - 2 * δ) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)
  have hb_pos : 0 < b := mul_pos (by linarith) (div_pos (log_torusVol_pos hd hm2) hR_pos)
  have hB : (starCompl u).Nonempty := starCompl_nonempty_of_lt u (nA_lt_torusVol hd hm2 hδ₀)
  have hterm : ∀ i : Fin (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ))),
      (edgeSpaceMeasure d m).real {E | 0 < starMinWeight p α E u i ∧
        jansonCondExpMap (starRate p α u i) b (starMinWeight p α E u i) ≤
          (1 - 2 * δ) * starMinWeight p α E u i} ≤
        2 * Real.exp 1 * (((m ^ d : ℕ) : ℝ))⁻¹ := fun i ↦ by
    have hμ_pos : 0 < starRate p α u i := starRate_pos hp α u hB i
    have hrel := hrel_ev u i
    have hgap_b := starRate_gap_mul_b_le hd hm2 hp hδ₀.le u i hrel
    have hbμ : 2 / (1 - (1 - 2 * δ)) ≤ b * starRate p α u i := by
      have heq1 : (2 : ℝ) / (1 - (1 - 2 * δ)) = 1 / δ := by ring
      have heq2 : b * starRate p α u i =
          (1 - 2 * δ) * Real.log ((m ^ d : ℕ) : ℝ) -
            (torusRateSum d m p α - starRate p α u i) * b := by
        dsimp [b]; field_simp [hR_pos.ne']; ring
      rw [heq1, heq2]; linarith
    have hsub : {E : TorusEdge d m → ℝ | 0 < starMinWeight p α E u i ∧
          jansonCondExpMap (starRate p α u i) b (starMinWeight p α E u i) ≤
            (1 - 2 * δ) * starMinWeight p α E u i} ⊆
        {E | b / (1 - 2 * δ) - 1 / starRate p α u i < starMinWeight p α E u i} :=
      fun _ ⟨hpos, hfx⟩ ↦ janson_distortion_bound hμ_pos hb_pos (by linarith) (by linarith)
        hbμ hpos hfx
    have ht_nn : 0 ≤ b / (1 - 2 * δ) - 1 / starRate p α u i := by
      have h1d : (1 : ℝ) < 1 / δ := (one_lt_div hδ₀).mpr (by linarith)
      have heq1 : (2 : ℝ) / (1 - (1 - 2 * δ)) = 1 / δ := by ring
      have h12d : 1 - 2 * δ ≤ b * starRate p α u i := by linarith
      have heq2 : b / (1 - 2 * δ) - 1 / starRate p α u i =
          (b * starRate p α u i - (1 - 2 * δ)) / ((1 - 2 * δ) * starRate p α u i) := by
        field_simp [hμ_pos.ne', (by linarith : (1 - 2 * δ) ≠ 0)]
      rw [heq2]
      exact div_nonneg (by linarith) (mul_nonneg (by linarith) hμ_pos.le)
    refine (measureReal_mono hsub).trans ?_
    rw [measureReal_Ioi_starMinWeight hp α u hB i ht_nn]
    have hexp_eq : -(starRate p α u i * (b / (1 - 2 * δ) - 1 / starRate p α u i)) =
        1 + -Real.log ((m ^ d : ℕ) : ℝ) +
          (torusRateSum d m p α - starRate p α u i) / torusRateSum d m p α *
            Real.log ((m ^ d : ℕ) : ℝ) := by
      dsimp [b]; field_simp [hμ_pos.ne', hR_pos.ne', (by linarith : (1 - 2 * δ) ≠ 0)]; ring
    rw [hexp_eq, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hn_pos]
    calc Real.exp 1 * (((m ^ d : ℕ) : ℝ))⁻¹ *
          Real.exp ((torusRateSum d m p α - starRate p α u i) / torusRateSum d m p α *
            Real.log ((m ^ d : ℕ) : ℝ))
        ≤ Real.exp 1 * (((m ^ d : ℕ) : ℝ))⁻¹ * Real.exp (Real.log 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrel) (by positivity)
      _ = 2 * Real.exp 1 * (((m ^ d : ℕ) : ℝ))⁻¹ := by
          rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]; ring
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnA_le : (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ)) : ℝ) ≤ (((m ^ d : ℕ) : ℝ)) ^ (1 - δ) :=
    Nat.floor_le (by positivity)
  have hpow_mul : (((m ^ d : ℕ) : ℝ)) ^ (1 - δ) * (((m ^ d : ℕ) : ℝ))⁻¹ =
      (((m ^ d : ℕ) : ℝ)) ^ (-δ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 1; ring
  calc (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ)) : ℝ) * (2 * Real.exp 1 * (((m ^ d : ℕ) : ℝ))⁻¹)
      ≤ (((m ^ d : ℕ) : ℝ)) ^ (1 - δ) * (2 * Real.exp 1 * (((m ^ d : ℕ) : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_right hnA_le (by positivity)
    _ = 2 * Real.exp 1 * ((((m ^ d : ℕ) : ℝ)) ^ (1 - δ) * (((m ^ d : ℕ) : ℝ))⁻¹) := by ring
    _ = 2 * Real.exp 1 * (((m ^ d : ℕ) : ℝ)) ^ (-δ) := by rw [hpow_mul]

/-- Uniform non-asymptotic bound on internal star-center shortcuts (`Bad₂`): for all `m ≥ 2`,
every `u : Fin ⌊n^{1 - δ}⌋ ↪ DiscreteTorus d m`, and every `k`,
`P(∃ i ≠ k, T_{u_k, u_i} < 3 R_n⁻¹ log n) ≤ C * log n * n^{-δ(1 - α/d)}`. -/
theorem exists_prob_star_internal_lt_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) (δ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) [NeZero m], 2 ≤ m →
      ∀ (u : Fin (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ))) ↪ DiscreteTorus d m)
        (k : Fin (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ)))),
        (edgeSpaceMeasure d m).real {E | ∃ i, i ≠ k ∧
          pairWeight p α E (u k) (u i) <
            3 * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)} ≤
          C * Real.log ((m ^ d : ℕ) : ℝ) *
            (((m ^ d : ℕ) : ℝ)) ^ (-(δ * (1 - α / (d : ℝ)))) := by
  obtain ⟨C_sub, hC_sub_pos, hC⟩ := exists_subset_rate_sum_bound hd hp hα₀ hαd
  obtain ⟨c_lo, _, hc_lo_pos, _, hc_bounds⟩ := exists_torusRateSum_bounds hd hp hα₀ hαd
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have h1α_pos : 0 < 1 - α / (d : ℝ) := sub_pos.mpr ((div_lt_one hd_pos).mpr hαd)
  refine ⟨3 * C_sub / c_lo, by positivity, fun m _ hm2 u k ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) := torusVol_pos hd hm2
  have hR_pos : 0 < torusRateSum d m p α := torusRateSum_pos hd hm2 hp α
  let s : ℝ := 3 * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)
  have hs_nn : 0 ≤ s :=
    mul_nonneg (by norm_num) (div_nonneg (log_torusVol_pos hd hm2).le hR_pos.le)
  have hset_eq : {E : TorusEdge d m → ℝ | ∃ i, i ≠ k ∧ pairWeight p α E (u k) (u i) < s} =
      ⋃ i ∈ Finset.univ.erase k, {E | pairWeight p α E (u k) (u i) < s} := by
    ext E; simp [Finset.mem_erase]
  rw [hset_eq]
  have hunion : (edgeSpaceMeasure d m).real
        (⋃ i ∈ Finset.univ.erase k, {E | pairWeight p α E (u k) (u i) < s}) ≤
      ∑ i ∈ Finset.univ.erase k, s * torusNorm p (u k - u i) ^ (-α) := by
    refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    exact measureReal_pairWeight_lt_le hp α (u.injective.ne (Finset.mem_erase.mp hi).1.symm) hs_nn
  let emb : Fin (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ))) ↪ DiscreteTorus d m :=
    ⟨fun i ↦ u k - u i, fun i j hij ↦ u.injective (sub_right_injective hij)⟩
  let W : Finset (DiscreteTorus d m) := (Finset.univ.erase k).map emb
  have h0W : (0 : DiscreteTorus d m) ∉ W := by
    rintro h0
    obtain ⟨i, hi, hi0⟩ := Finset.mem_map.mp h0
    exact (Finset.mem_erase.mp hi).1 (u.injective (sub_eq_zero.mp hi0).symm)
  have hW_card : (W.card : ℝ) ≤ (((m ^ d : ℕ) : ℝ)) ^ (1 - δ) := by
    have h1 : W.card ≤ Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ)) := by
      rw [Finset.card_map]
      exact Finset.card_erase_le.trans (by simp)
    exact (by exact_mod_cast h1 : (W.card : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
  have hrate_sum : ∑ i ∈ Finset.univ.erase k, torusNorm p (u k - u i) ^ (-α) ≤
      C_sub * (((m ^ d : ℕ) : ℝ)) ^ ((1 - δ) * (1 - α / (d : ℝ))) := by
    have hmap_sum : ∑ i ∈ Finset.univ.erase k, torusNorm p (u k - u i) ^ (-α) =
        ∑ w ∈ W, torusNorm p w ^ (-α) :=
      (Finset.sum_map _ emb fun w ↦ torusNorm p w ^ (-α)).symm
    rw [hmap_sum]
    refine (hC m W h0W).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hW_card h1α_pos.le) hC_sub_pos.le).trans_eq ?_
    rw [← Real.rpow_mul hn_pos.le]
  have hs_le : s ≤ (3 / c_lo) * Real.log ((m ^ d : ℕ) : ℝ) *
      (((m ^ d : ℕ) : ℝ)) ^ (-(1 - α / (d : ℝ))) := by
    have hR_lo : c_lo * (m : ℝ) ^ ((d : ℝ) - α) ≤ torusRateSum d m p α := (hc_bounds m hm2).1
    have hdiv := div_le_div₀ (by positivity) (le_refl (3 * Real.log ((m ^ d : ℕ) : ℝ)))
      (mul_pos hc_lo_pos (Real.rpow_pos_of_pos hm_pos _)) hR_lo
    have hs_eq : s = (3 * Real.log ((m ^ d : ℕ) : ℝ)) / torusRateSum d m p α := by
      dsimp [s]; ring
    refine hs_eq.trans_le (hdiv.trans_eq ?_)
    rw [torus_rpow_sub_eq hd hm2 α, Real.rpow_neg hn_pos.le]
    ring
  calc (edgeSpaceMeasure d m).real
        (⋃ i ∈ Finset.univ.erase k, {E | pairWeight p α E (u k) (u i) < s})
      ≤ s * ∑ i ∈ Finset.univ.erase k, torusNorm p (u k - u i) ^ (-α) := by
        simpa only [← Finset.mul_sum] using hunion
    _ ≤ ((3 / c_lo) * Real.log ((m ^ d : ℕ) : ℝ) *
            (((m ^ d : ℕ) : ℝ)) ^ (-(1 - α / (d : ℝ)))) *
          (C_sub * (((m ^ d : ℕ) : ℝ)) ^ ((1 - δ) * (1 - α / (d : ℝ)))) :=
        mul_le_mul hs_le hrate_sum
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (torusNorm_nonneg hp _) _) (by positivity)
    _ = (3 * C_sub / c_lo) * Real.log ((m ^ d : ℕ) : ℝ) *
          ((((m ^ d : ℕ) : ℝ)) ^ (-(1 - α / (d : ℝ))) *
            (((m ^ d : ℕ) : ℝ)) ^ ((1 - δ) * (1 - α / (d : ℝ)))) := by ring
    _ = (3 * C_sub / c_lo) * Real.log ((m ^ d : ℕ) : ℝ) *
          (((m ^ d : ℕ) : ℝ)) ^ (-(δ * (1 - α / (d : ℝ)))) := by
        rw [← Real.rpow_add hn_pos]; congr 2; ring

/-- Translation equivariance of the flooding time under `translateEdge`. -/
theorem floodingTime_comp_translateEdge {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (w v : DiscreteTorus d m) :
    floodingTime p α (E ∘ translateEdge w) v = floodingTime p α E (v + w) := by
  rw [floodingTime_def, floodingTime_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun u _ ↦ ?_
    rw [transmissionTime_comp_translateEdge]
    exact Finset.le_sup' (fun z ↦ transmissionTime p α E (v + w) z) (Finset.mem_univ (u + w))
  · refine Finset.sup'_le _ _ fun z _ ↦ ?_
    have hz : z = (z - w) + w := (sub_add_cancel z w).symm
    rw [hz, ← transmissionTime_comp_translateEdge]
    exact Finset.le_sup' (fun u ↦ transmissionTime p α (E ∘ translateEdge w) v u)
      (Finset.mem_univ (z - w))

/-- Translation invariance of lower-tail flooding-time probabilities under `edgeSpaceMeasure`. -/
theorem measureReal_floodingTime_le_eq_zero {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (v : DiscreteTorus d m) (t : ℝ) :
    (edgeSpaceMeasure d m).real {E | floodingTime p α E v ≤ t} =
      (edgeSpaceMeasure d m).real {E | floodingTime p α E 0 ≤ t} := by
  let eqv := MeasurableEquiv.piCongrLeft (fun _ : TorusEdge d m ↦ ℝ) (translateEdge v)
  have hmp : MeasurePreserving eqv.symm (edgeSpaceMeasure d m) (edgeSpaceMeasure d m) := by
    rw [edgeSpaceMeasure_def]
    exact (measurePreserving_piCongrLeft (fun _ : TorusEdge d m ↦ expMeasure 1)
      (translateEdge v)).symm
  have hpre : eqv.symm ⁻¹' {E | floodingTime p α E 0 ≤ t} = {E | floodingTime p α E v ≤ t} := by
    ext E
    have hfun : eqv.symm E = E ∘ translateEdge v := rfl
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hfun, floodingTime_comp_translateEdge,
      zero_add]
  have hm : MeasurableSet {E : TorusEdge d m → ℝ | floodingTime p α E 0 ≤ t} :=
    measurableSet_le (measurable_floodingTime p α 0) measurable_const
  rw [← hpre, hmp.measureReal_preimage hm.nullMeasurableSet]

/-! ### 4. Flooding and Diameter Lower-Bound Theorems -/

private lemma isIidRateOneExp_edgeSpace (d m : ℕ) [NeZero m] :
    IsIidRateOneExp (edgeSpaceMeasure d m) fun e E ↦ E e := by
  rw [isIidRateOneExp_iff, edgeSpaceMeasure_def]
  exact ⟨ProbabilityTheory.iIndepFun_pi
      (μ := fun _ : TorusEdge d m ↦ expMeasure 1) (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id),
    fun e ↦ (measurePreserving_eval (fun _ : TorusEdge d m ↦ expMeasure 1) e).hasLaw⟩

private lemma prob_compl_eq_one_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by
  rw [measureReal_compl hs, probReal_univ]

private lemma measureReal_comp_eq_edgeSpace {d m : ℕ} [NeZero m] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {E : TorusEdge d m → Ω → ℝ}
    (hE : IsIidRateOneExp P E) {A : Set (TorusEdge d m → ℝ)} (hA : MeasurableSet A) :
    P.real {ω | (fun e ↦ E e ω) ∈ A} = (edgeSpaceMeasure d m).real A := by
  have hlaw := hE.hasLaw_edgeSpaceMeasure
  rw [← hlaw.map_eq, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hlaw.aemeasurable hA]
  rfl

private noncomputable def stdStarEmb {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (m : ℕ) : Fin (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ))) ↪ DiscreteTorus d m :=
  if hm2 : 2 ≤ m then
    let _ : NeZero m := ⟨by omega⟩
    (Fin.castLEEmb (le_of_lt (nA_lt_torusVol hd hm2 hδ₀))).trans
      ((Fintype.equivFinOfCardEq (card_discreteTorus d m)).symm.toEmbedding)
  else if hm0 : m = 0 then
    have hfloor : Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ)) = 0 := by
      subst hm0
      rw [Nat.zero_pow (by omega : 0 < d), Nat.cast_zero, Real.zero_rpow (by linarith),
        Nat.floor_zero]
    ⟨fun i ↦ False.elim (Nat.not_lt_zero i.1 (hfloor ▸ i.2)),
      fun i ↦ False.elim (Nat.not_lt_zero i.1 (hfloor ▸ i.2))⟩
  else
    let _ : NeZero m := ⟨hm0⟩
    (Fin.castLEEmb (by
      have hm1 : m = 1 := by omega
      subst hm1
      simp)).trans ((Fintype.equivFinOfCardEq (card_discreteTorus d m)).symm.toEmbedding)

private lemma tendsto_bad1_bound_nhds_zero {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ₀ : 0 < δ) :
    Tendsto (fun m : ℕ ↦ 2 * Real.exp 1 * (((m ^ d : ℕ) : ℝ)) ^ (-δ)) atTop (𝓝 0) := by
  simpa using (tendsto_torusVol_rpow_neg_nhds_zero hd hδ₀).const_mul (2 * Real.exp 1)

private lemma tendsto_bad2_bound_nhds_zero {d : ℕ} (hd : 1 ≤ d) {α δ C₂ : ℝ} (hαd : α < (d : ℝ))
    (hδ₀ : 0 < δ) :
    Tendsto (fun m : ℕ ↦ C₂ * Real.log ((m ^ d : ℕ) : ℝ) *
      (((m ^ d : ℕ) : ℝ)) ^ (-(δ * (1 - α / (d : ℝ))))) atTop (𝓝 0) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hη_pos : 0 < δ * (1 - α / (d : ℝ)) :=
    mul_pos hδ₀ (sub_pos.mpr ((div_lt_one hd_pos).mpr hαd))
  simpa [mul_assoc] using (tendsto_log_torusVol_mul_rpow_neg_nhds_zero hd hη_pos).const_mul C₂

private lemma measureReal_compl_le_of_trap_reweight {d m nA : ℕ} [NeZero m] {p : ℝ≥0∞}
    (hp : 1 ≤ p) {α b θ r : ℝ} (hb_pos : 0 < b)
    (u : Fin nA ↪ DiscreteTorus d m) (hB : (starCompl u).Nonempty)
    {A : Set (TorusEdge d m → ℝ)} (hA_meas : MeasurableSet A)
    (bad₃ : Fin nA → Set (TorusEdge d m → ℝ)) {B₁ B₂ : ℝ}
    (hB₁ : ∑ i : Fin nA, (edgeSpaceMeasure d m).real
      {E | 0 < starMinWeight p α E u i ∧
        jansonCondExpMap (starRate p α u i) b (starMinWeight p α E u i) ≤
          θ * starMinWeight p α E u i} ≤ B₁)
    (hB₂ : ∀ k : Fin nA, (edgeSpaceMeasure d m).real
      {E | ∃ i, i ≠ k ∧ pairWeight p α E (u k) (u i) < 3 * r} ≤ B₂)
    (hdet : ∀ (k : Fin nA) (E : TorusEdge d m → ℝ), (∀ e, 0 < E e) →
      (∀ i < k, θ * starMinWeight p α E u i ≤
        jansonCondExpMap (starRate p α u i) b (starMinWeight p α E u i)) →
      (∀ i ≠ k, 3 * r ≤ pairWeight p α E (u k) (u i)) →
      E ∉ bad₃ k → reweightEdges p α u b k E ∈ A) :
    (edgeSpaceMeasure d m).real Aᶜ ≤
      1 - ((∑ k : Fin nA, (edgeSpaceMeasure d m).real {E | trapEvent p α E u b k}) *
          (1 - B₁ - B₂) -
        ∑ k : Fin nA, (edgeSpaceMeasure d m).real {E | trapEvent p α E u b k} *
          (edgeSpaceMeasure d m).real (bad₃ k)) := by
  let bad₁Set : Set (TorusEdge d m → ℝ) := ⋃ i : Fin nA,
    {E | 0 < starMinWeight p α E u i ∧
      jansonCondExpMap (starRate p α u i) b (starMinWeight p α E u i) ≤
        θ * starMinWeight p α E u i}
  have hbad₁_le : (edgeSpaceMeasure d m).real bad₁Set ≤ B₁ :=
    (measureReal_iUnion_fintype_le _).trans hB₁
  let bad₂Set : Fin nA → Set (TorusEdge d m → ℝ) := fun k ↦
    {E | ∃ i : Fin nA, i ≠ k ∧ pairWeight p α E (u k) (u i) < 3 * r}
  have hterm_ge : ∀ k : Fin nA,
      (edgeSpaceMeasure d m).real {E | trapEvent p α E u b k} * (1 - B₁ - B₂) -
        (edgeSpaceMeasure d m).real {E | trapEvent p α E u b k} *
          (edgeSpaceMeasure d m).real (bad₃ k) ≤
      (edgeSpaceMeasure d m).real ({E | trapEvent p α E u b k} ∩ A) := fun k ↦ by
    rw [measureReal_trapEvent_and_mem hp α u hb_pos k hA_meas]
    have hpre_meas : MeasurableSet (reweightEdges p α u b k ⁻¹' A) :=
      hA_meas.preimage (measurable_reweightEdges p α u b k)
    have hcompl_ae : (reweightEdges p α u b k ⁻¹' A)ᶜ ≤ᵐ[edgeSpaceMeasure d m]
        bad₁Set ∪ bad₂Set k ∪ bad₃ k := by
      filter_upwards [ae_edgeSpaceMeasure_pos] with E hE_pos hnot
      by_contra hnone
      have hn1 : E ∉ bad₁Set := fun h ↦ hnone (Or.inl (Or.inl h))
      have hn2 : E ∉ bad₂Set k := fun h ↦ hnone (Or.inl (Or.inr h))
      have hn3 : E ∉ bad₃ k := fun h ↦ hnone (Or.inr h)
      have h1 : ∀ i < k, θ * starMinWeight p α E u i ≤
          jansonCondExpMap (starRate p α u i) b (starMinWeight p α E u i) := by
        intro i _
        have hi_pos : 0 < starMinWeight p α E u i := by
          rw [starMinWeight_def p α E u hB i, Finset.lt_inf'_iff]
          intro w hw
          rw [pairWeight_of_ne p α E (u_ne_starCompl u i hw)]
          exact edgeWeight_pos hp α (hE_pos _)
        by_contra! hlt
        exact hn1 (Set.mem_iUnion.mpr ⟨i, hi_pos, hlt.le⟩)
      have h2 : ∀ i ≠ k, 3 * r ≤ pairWeight p α E (u k) (u i) := by
        intro i hik
        by_contra! hlt
        exact hn2 ⟨i, hik, hlt⟩
      exact hnot (hdet k E hE_pos h1 h2 hn3)
    have hbad_sum : 1 - (edgeSpaceMeasure d m).real (reweightEdges p α u b k ⁻¹' A) ≤
        (edgeSpaceMeasure d m).real bad₁Set + (edgeSpaceMeasure d m).real (bad₂Set k) +
          (edgeSpaceMeasure d m).real (bad₃ k) := by
      rw [← prob_compl_eq_one_sub hpre_meas]
      refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hcompl_ae)).trans ?_
      exact (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    have hpre_ge : 1 - B₁ - B₂ - (edgeSpaceMeasure d m).real (bad₃ k) ≤
        (edgeSpaceMeasure d m).real (reweightEdges p α u b k ⁻¹' A) := by
      linarith [hbad₁_le, hB₂ k]
    have hmul := mul_le_mul_of_nonneg_left hpre_ge
      (measureReal_nonneg : 0 ≤ (edgeSpaceMeasure d m).real {E | trapEvent p α E u b k})
    linarith
  have hdisj_inter : (↑(Finset.univ : Finset (Fin nA)) : Set (Fin nA)).PairwiseDisjoint
      fun k ↦ {E | trapEvent p α E u b k} ∩ A :=
    fun k₁ _ k₂ _ hne ↦
      (pairwiseDisjoint_trapEvent p α u b hne).mono Set.inter_subset_left Set.inter_subset_left
  have hmeas_inter : ∀ k ∈ (Finset.univ : Finset (Fin nA)),
      MeasurableSet ({E | trapEvent p α E u b k} ∩ A) := fun k _ ↦
    (measurableSet_trapEvent p α u b k).inter hA_meas
  have hsub_union : (⋃ k ∈ (Finset.univ : Finset (Fin nA)),
      ({E | trapEvent p α E u b k} ∩ A)) ⊆ A := by
    intro E hE
    rcases Set.mem_iUnion₂.mp hE with ⟨_, _, hk⟩
    exact hk.2
  have hsum_le_A : ∑ k : Fin nA, (edgeSpaceMeasure d m).real ({E | trapEvent p α E u b k} ∩ A) ≤
      (edgeSpaceMeasure d m).real A := by
    rw [← measureReal_biUnion_finset hdisj_inter hmeas_inter]
    exact measureReal_mono hsub_union
  have hsum_terms := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm_ge k
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum_terms
  rw [prob_compl_eq_one_sub hA_meas]
  linarith

private lemma tendsto_prob_floodingTime_le_two_sub_edgeSpace {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) {ε : ℝ} (hε : 0 < ε)
    (v : ∀ m, DiscreteTorus d m) :
    Tendsto (fun m : ℕ ↦
      if hm : m = 0 then (0 : ℝ)
      else
        let _ : NeZero m := ⟨hm⟩
        (edgeSpaceMeasure d m).real {E | floodingTime p α E (v m) ≤
          (2 - ε) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)})
      atTop (𝓝 0) := by
  have hd : 1 ≤ d := one_le_dim_of_lt hα₀ hαd
  let δ : ℝ := min (ε / 9) (1 / 12)
  have hδ₀ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ₁₂ : δ ≤ 1 / 12 := min_le_right _ _
  have hδ_eps : 9 * δ ≤ ε := by linarith [min_le_left (ε / 9) (1 / 12)]
  obtain ⟨C₂, _, hC₂⟩ := exists_prob_star_internal_lt_le hd hp hα₀ hαd δ
  let u := stdStarEmb hd hδ₀ (by linarith)
  have hsumE_lim := sum_measureReal_trapEvent_tendsto_one hp hα₀ hαd hδ₀ (by linarith) u
  have hB₁_lim := tendsto_bad1_bound_nhds_zero hd hδ₀
  have hB₂_lim := tendsto_bad2_bound_nhds_zero hd (C₂ := C₂) hαd hδ₀
  have hB₃_lim : Tendsto (fun m : ℕ ↦
      2 * ((((m ^ d : ℕ) : ℝ)) ^ (-2 * δ) +
        (1 - 4 * δ) * (Real.log ((m ^ d : ℕ) : ℝ) * (((m ^ d : ℕ) : ℝ)) ^ (-2 * δ))))
      atTop (𝓝 0) := by
    have h2δ : 0 < 2 * δ := by positivity
    simpa [neg_mul] using ((tendsto_torusVol_rpow_neg_nhds_zero hd h2δ).add
      ((tendsto_log_torusVol_mul_rpow_neg_nhds_zero hd h2δ).const_mul (1 - 4 * δ))).const_mul 2
  have hupper_lim : Tendsto (fun m : ℕ ↦
      1 - ((if hm : m = 0 then (0 : ℝ) else
        let _ : NeZero m := ⟨hm⟩
        ∑ k : Fin (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ))),
          (edgeSpaceMeasure d m).real
            {E | trapEvent p α E (u m)
              ((1 - 2 * δ) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)) k}) *
        (1 - 2 * Real.exp 1 * (((m ^ d : ℕ) : ℝ)) ^ (-δ) -
          C₂ * Real.log ((m ^ d : ℕ) : ℝ) * (((m ^ d : ℕ) : ℝ)) ^ (-(δ * (1 - α / (d : ℝ))))) -
        2 * ((((m ^ d : ℕ) : ℝ)) ^ (-2 * δ) +
          (1 - 4 * δ) * (Real.log ((m ^ d : ℕ) : ℝ) * (((m ^ d : ℕ) : ℝ)) ^ (-2 * δ)))))
      atTop (𝓝 0) := by
    have hprod := hsumE_lim.mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hB₁_lim).sub hB₂_lim)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hprod.sub hB₃_lim)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with m hm2
    rw [dite_eq_right (by omega : m ≠ 0)]
    exact measureReal_nonneg
  · filter_upwards [eventually_ge_atTop 2,
      prob_trapEvent_le_exp_bound hp hα₀ hαd hδ₀ (by linarith),
      sum_measureReal_janson_distortion_le hp hα₀ hαd hδ₀ (by linarith)] with m hm2 hME hB₁
    have hm0 : m ≠ 0 := by omega
    let _ : NeZero m := ⟨hm0⟩
    rw [dite_eq_right hm0, dite_eq_right hm0]
    have hn_pos : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) := torusVol_pos hd hm2
    have hR_pos : 0 < torusRateSum d m p α := torusRateSum_pos hd hm2 hp α
    let nA := Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ))
    let r := Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α
    have hr_pos : 0 < r := div_pos (log_torusVol_pos hd hm2) hR_pos
    let b : ℝ := (1 - 2 * δ) * r
    have hb_pos : 0 < b := mul_pos (by linarith) hr_pos
    have hB : (starCompl (u m)).Nonempty :=
      starCompl_nonempty_of_lt (u m) (nA_lt_torusVol hd hm2 hδ₀)
    let A_flood : Set (TorusEdge d m → ℝ) := {E | (2 - 8 * δ) * r ≤ floodingTime p α E (v m)}
    have hA_meas : MeasurableSet A_flood :=
      measurableSet_le measurable_const (measurable_floodingTime p α (v m))
    let bad₃Set : Fin nA → Set (TorusEdge d m → ℝ) := fun k ↦
      {E | transmissionTime p α E (u m k) (v m) ≤ (1 - 4 * δ) * r}
    have hcompl_le := measureReal_compl_le_of_trap_reweight hp hb_pos (u m) hB hA_meas bad₃Set
      (hB₁ (u m)) (fun k ↦ hC₂ m hm2 (u m) k) fun k E hE_pos h1 h2 hn3 ↦ by
      have hE_nn : ∀ e, 0 ≤ E e := fun e ↦ (hE_pos e).le
      have h3 : (1 - 4 * δ) * r ≤ transmissionTime p α E (u m k) (v m) :=
        le_of_not_ge fun hle ↦ hn3 hle
      have hre_ne : u m k ≠ v m := fun heq ↦ by
        rw [heq, transmissionTime_self hE_nn] at h3
        nlinarith [mul_pos (by linarith : 0 < 1 - 4 * δ) hr_pos]
      have hstep := transmissionTime_reweightEdges_ge_of_ne hp α (u m) hb_pos (by linarith)
        (by linarith) k hE_nn h1 h2 hre_ne
      have hmin_ge : (2 - 8 * δ) * r ≤
          min (3 * r) (b + (1 - 2 * δ) * transmissionTime p α E (u m k) (v m)) := by
        refine le_min (by nlinarith) ?_
        have hmul3 : b + (1 - 2 * δ) * ((1 - 4 * δ) * r) = (2 - 8 * δ + 8 * δ ^ 2) * r := by
          dsimp [b]; ring
        have h4 : (2 - 8 * δ) * r ≤ b + (1 - 2 * δ) * ((1 - 4 * δ) * r) := by
          rw [hmul3]; nlinarith [sq_nonneg δ]
        nlinarith
      refine hmin_ge.trans (hstep.trans ?_)
      rw [transmissionTime_symm]
      exact transmissionTime_le_floodingTime p α _ (v m) (u m k)
    have havg3 : ∑ k : Fin nA, (edgeSpaceMeasure d m).real (bad₃Set k) ≤
        (1 + (1 - 4 * δ) * Real.log ((m ^ d : ℕ) : ℝ)) *
          (((m ^ d : ℕ) : ℝ)) ^ (1 - 4 * δ) := by
      let Aset : Finset (DiscreteTorus d m) := Finset.univ.map (u m)
      let t := ((1 - 4 * δ) / 2) * r
      have ht_nn : 0 ≤ t := mul_nonneg (by linarith) hr_pos.le
      have havg := avg_prob_transmissionTime_le_two_mul_le hp α (isIidRateOneExp_edgeSpace d m)
        (v m) Aset ht_nn
      have hcard_pos : (0 : ℝ) < Aset.card := by
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
        exact_mod_cast nA_ge_one (by omega : 1 ≤ m) (by linarith)
      have hsum_eq : ∑ x ∈ Aset, (edgeSpaceMeasure d m).real
            {E | transmissionTime p α E x (v m) ≤ 2 * t} =
          ∑ k : Fin nA, (edgeSpaceMeasure d m).real (bad₃Set k) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h2t : 2 * t = (1 - 4 * δ) * r := by dsimp [t]; ring
        simp [bad₃Set, h2t]
      have h2t_R : 2 * t * torusRateSum d m p α = (1 - 4 * δ) * Real.log ((m ^ d : ℕ) : ℝ) := by
        dsimp [t, r]; field_simp [hR_pos.ne']
      have hexp_sq : (Real.exp (torusRateSum d m p α * t)) ^ 2 =
          (((m ^ d : ℕ) : ℝ)) ^ (1 - 4 * δ) := by
        rw [← Real.exp_nat_mul, Nat.cast_ofNat, Real.rpow_def_of_pos hn_pos]
        congr 1; dsimp [t, r]; field_simp [hR_pos.ne']
      rw [hsum_eq, h2t_R, hexp_sq] at havg
      have hmul_card := mul_le_mul_of_nonneg_left havg hcard_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul, div_mul_eq_mul_div,
        mul_div_cancel₀ _ hcard_pos.ne'] at hmul_card
      exact hmul_card
    have hbad3_sum : ∑ k : Fin nA,
          (edgeSpaceMeasure d m).real {E | trapEvent p α E (u m) b k} *
            (edgeSpaceMeasure d m).real (bad₃Set k) ≤
        2 * ((((m ^ d : ℕ) : ℝ)) ^ (-2 * δ) +
          (1 - 4 * δ) * (Real.log ((m ^ d : ℕ) : ℝ) * (((m ^ d : ℕ) : ℝ)) ^ (-2 * δ))) := by
      have h1 : ∑ k : Fin nA, (edgeSpaceMeasure d m).real {E | trapEvent p α E (u m) b k} *
            (edgeSpaceMeasure d m).real (bad₃Set k) ≤
          (2 * (((m ^ d : ℕ) : ℝ)) ^ (-(1 - 2 * δ))) *
            ∑ k : Fin nA, (edgeSpaceMeasure d m).real (bad₃Set k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (hME (u m) k) measureReal_nonneg
      have hpow_prod : (((m ^ d : ℕ) : ℝ)) ^ (-(1 - 2 * δ)) *
            (((m ^ d : ℕ) : ℝ)) ^ (1 - 4 * δ) = (((m ^ d : ℕ) : ℝ)) ^ (-2 * δ) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      calc _ ≤ (2 * (((m ^ d : ℕ) : ℝ)) ^ (-(1 - 2 * δ))) *
              ∑ k : Fin nA, (edgeSpaceMeasure d m).real (bad₃Set k) := h1
        _ ≤ (2 * (((m ^ d : ℕ) : ℝ)) ^ (-(1 - 2 * δ))) *
              ((1 + (1 - 4 * δ) * Real.log ((m ^ d : ℕ) : ℝ)) *
                (((m ^ d : ℕ) : ℝ)) ^ (1 - 4 * δ)) :=
            mul_le_mul_of_nonneg_left havg3 (by positivity)
        _ = 2 * ((1 + (1 - 4 * δ) * Real.log ((m ^ d : ℕ) : ℝ)) *
              ((((m ^ d : ℕ) : ℝ)) ^ (-(1 - 2 * δ)) * (((m ^ d : ℕ) : ℝ)) ^ (1 - 4 * δ))) := by
            ring
        _ = 2 * ((((m ^ d : ℕ) : ℝ)) ^ (-2 * δ) +
              (1 - 4 * δ) * (Real.log ((m ^ d : ℕ) : ℝ) * (((m ^ d : ℕ) : ℝ)) ^ (-2 * δ))) := by
            rw [hpow_prod]; ring
    have hcomp_sub : {E : TorusEdge d m → ℝ | floodingTime p α E (v m) ≤ (2 - ε) * r} ⊆
        A_floodᶜ := fun E (hE : floodingTime p α E (v m) ≤ (2 - ε) * r)
          (hA : (2 - 8 * δ) * r ≤ floodingTime p α E (v m)) ↦ by
      have hlt : (2 - ε) * r < (2 - 8 * δ) * r := mul_lt_mul_of_pos_right (by linarith) hr_pos
      linarith
    exact (measureReal_mono hcomp_sub).trans (hcompl_le.trans (by linarith))

/-- Lower bound on the flooding time (Theorem `thrm:fpp`, `flooding`, Section 3.2): for every
`1 ≤ p`, `0 ≤ α < d`, `ε > 0`, and any vertex sequence `v m`,
`P(floodingTime (v m) ≤ (2 - ε) R_n⁻¹ log n) → 0` as `m → ∞`. -/
theorem tendsto_prob_floodingTime_le_two_sub {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) {ε : ℝ} (hε : 0 < ε)
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {E : ∀ m, TorusEdge d m → Ω m → ℝ}
    (hE : ∀ m : ℕ, 2 ≤ m → IsIidRateOneExp (P m) (E m))
    (v : ∀ m, DiscreteTorus d m) :
    Tendsto (fun m : ℕ ↦ (P m).real {ω |
      floodingTime p α (fun e ↦ E m e ω) (v m) ≤
        (2 - ε) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)}) atTop (𝓝 0) := by
  refine (tendsto_prob_floodingTime_le_two_sub_edgeSpace hp hα₀ hαd hε v).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm2
  have hm0 : m ≠ 0 := by omega
  let _ : NeZero m := ⟨hm0⟩
  rw [dite_eq_right hm0]
  dsimp only
  exact (measureReal_comp_eq_edgeSpace (hE m hm2)
    (measurableSet_le (measurable_floodingTime p α (v m)) measurable_const)).symm

private lemma tendsto_prob_fppDiameter_le_three_sub_edgeSpace {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m : ℕ ↦
      if hm : m = 0 then (0 : ℝ)
      else
        let _ : NeZero m := ⟨hm⟩
        (edgeSpaceMeasure d m).real {E | fppDiameter p α E ≤
          (3 - ε) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)})
      atTop (𝓝 0) := by
  have hd : 1 ≤ d := one_le_dim_of_lt hα₀ hαd
  let δ : ℝ := min (ε / 8) (1 / 12)
  have hδ₀ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ₁₂ : δ ≤ 1 / 12 := min_le_right _ _
  have hδ_eps : 8 * δ ≤ ε := by linarith [min_le_left (ε / 8) (1 / 12)]
  obtain ⟨C₂, _, hC₂⟩ := exists_prob_star_internal_lt_le hd hp hα₀ hαd δ
  let u := stdStarEmb hd hδ₀ (by linarith)
  have hsumE_lim := sum_measureReal_trapEvent_tendsto_one hp hα₀ hαd hδ₀ (by linarith) u
  have hB₁_lim := tendsto_bad1_bound_nhds_zero hd hδ₀
  have hB₂_lim := tendsto_bad2_bound_nhds_zero hd (C₂ := C₂) hαd hδ₀
  have hflood0_lim := tendsto_prob_floodingTime_le_two_sub_edgeSpace hp hα₀ hαd hδ₀
    (fun _ ↦ (0 : DiscreteTorus d _))
  have hupper_lim : Tendsto (fun m : ℕ ↦
      1 - (if hm : m = 0 then (0 : ℝ) else
        let _ : NeZero m := ⟨hm⟩
        ∑ k : Fin (Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ))),
          (edgeSpaceMeasure d m).real
            {E | trapEvent p α E (u m)
              ((1 - 2 * δ) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)) k}) *
        (1 - 2 * Real.exp 1 * (((m ^ d : ℕ) : ℝ)) ^ (-δ) -
          C₂ * Real.log ((m ^ d : ℕ) : ℝ) * (((m ^ d : ℕ) : ℝ)) ^ (-(δ * (1 - α / (d : ℝ)))) -
          (if hm : m = 0 then (0 : ℝ) else
            let _ : NeZero m := ⟨hm⟩
            (edgeSpaceMeasure d m).real {E | floodingTime p α E 0 ≤
              (2 - δ) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)})))
      atTop (𝓝 0) := by
    have hprod := hsumE_lim.mul
      ((((tendsto_const_nhds (x := (1 : ℝ))).sub hB₁_lim).sub hB₂_lim).sub hflood0_lim)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hprod
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with m hm2
    rw [dite_eq_right (by omega : m ≠ 0)]
    exact measureReal_nonneg
  · filter_upwards [eventually_ge_atTop 2,
      sum_measureReal_janson_distortion_le hp hα₀ hαd hδ₀ (by linarith)] with m hm2 hB₁
    have hm0 : m ≠ 0 := by omega
    let _ : NeZero m := ⟨hm0⟩
    rw [dite_eq_right hm0, dite_eq_right hm0, dite_eq_right hm0]
    have hR_pos : 0 < torusRateSum d m p α := torusRateSum_pos hd hm2 hp α
    let nA := Nat.floor (((m ^ d : ℕ) : ℝ) ^ (1 - δ))
    let r := Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α
    have hr_pos : 0 < r := div_pos (log_torusVol_pos hd hm2) hR_pos
    let b : ℝ := (1 - 2 * δ) * r
    have hb_pos : 0 < b := mul_pos (by linarith) hr_pos
    have hB : (starCompl (u m)).Nonempty :=
      starCompl_nonempty_of_lt (u m) (nA_lt_torusVol hd hm2 hδ₀)
    let A_diam : Set (TorusEdge d m → ℝ) := {E | (3 - 7 * δ) * r ≤ fppDiameter p α E}
    have hA_meas : MeasurableSet A_diam :=
      measurableSet_le measurable_const (measurable_fppDiameter p α)
    let bad₃Set : Fin nA → Set (TorusEdge d m → ℝ) := fun k ↦
      {E | floodingTime p α E (u m k) ≤ (2 - δ) * r}
    let p₀ : ℝ := (edgeSpaceMeasure d m).real {E | floodingTime p α E 0 ≤ (2 - δ) * r}
    have hbad₃_eq : ∀ k : Fin nA, (edgeSpaceMeasure d m).real (bad₃Set k) = p₀ :=
      fun k ↦ measureReal_floodingTime_le_eq_zero p α (u m k) ((2 - δ) * r)
    have hcompl_le := measureReal_compl_le_of_trap_reweight hp hb_pos (u m) hB hA_meas bad₃Set
      (hB₁ (u m)) (fun k ↦ hC₂ m hm2 (u m) k) fun k E hE_pos h1 h2 hn3 ↦ by
      have hE_nn : ∀ e, 0 ≤ E e := fun e ↦ (hE_pos e).le
      have h3 : (2 - δ) * r ≤ floodingTime p α E (u m k) := le_of_not_ge fun hle ↦ hn3 hle
      have htY_pos : 0 < (2 - δ) * r := mul_pos (by linarith) hr_pos
      have hstep := floodingTime_reweightEdges_ge hp α (u m) hb_pos (by linarith) (by linarith)
        htY_pos k hE_nn h1 h2 h3
      have hmin_ge : (3 - 7 * δ) * r ≤ min (3 * r) (b + (1 - 2 * δ) * ((2 - δ) * r)) := by
        refine le_min (by nlinarith) ?_
        have hmul3 : b + (1 - 2 * δ) * ((2 - δ) * r) = (3 - 7 * δ + 2 * δ ^ 2) * r := by
          dsimp [b]; ring
        rw [hmul3]; nlinarith [sq_nonneg δ]
      exact hmin_ge.trans (hstep.trans (floodingTime_le_fppDiameter p α _ (u m k)))
    have hbad3_sum : ∑ k : Fin nA,
          (edgeSpaceMeasure d m).real {E | trapEvent p α E (u m) b k} *
            (edgeSpaceMeasure d m).real (bad₃Set k) =
        (∑ k : Fin nA, (edgeSpaceMeasure d m).real {E | trapEvent p α E (u m) b k}) * p₀ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hbad₃_eq k]
    have hcomp_sub : {E : TorusEdge d m → ℝ | fppDiameter p α E ≤ (3 - ε) * r} ⊆ A_diamᶜ :=
      fun E (hE : fppDiameter p α E ≤ (3 - ε) * r)
        (hA : (3 - 7 * δ) * r ≤ fppDiameter p α E) ↦ by
        have hlt : (3 - ε) * r < (3 - 7 * δ) * r := mul_lt_mul_of_pos_right (by linarith) hr_pos
        linarith
    rw [hbad3_sum] at hcompl_le
    exact (measureReal_mono hcomp_sub).trans (hcompl_le.trans (by linarith))

/-- Lower bound on the diameter (Theorem `thrm:fpp`, `diameter`, Section 3.3): for every `1 ≤ p`,
`0 ≤ α < d`, and `ε > 0`, `P(fppDiameter ≤ (3 - ε) R_n⁻¹ log n) → 0` as `m → ∞`. -/
theorem tendsto_prob_fppDiameter_le_three_sub {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) {ε : ℝ} (hε : 0 < ε)
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {E : ∀ m, TorusEdge d m → Ω m → ℝ}
    (hE : ∀ m : ℕ, 2 ≤ m → IsIidRateOneExp (P m) (E m)) :
    Tendsto (fun m : ℕ ↦ (P m).real {ω |
      fppDiameter p α (fun e ↦ E m e ω) ≤
        (3 - ε) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)}) atTop (𝓝 0) := by
  refine (tendsto_prob_fppDiameter_le_three_sub_edgeSpace hp hα₀ hαd hε).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm2
  have hm0 : m ≠ 0 := by omega
  let _ : NeZero m := ⟨hm0⟩
  rw [dite_eq_right hm0]
  dsimp only
  exact (measureReal_comp_eq_edgeSpace (hE m hm2)
    (measurableSet_le (measurable_fppDiameter p α) measurable_const)).symm

end Papers.arxiv_2311_16088
