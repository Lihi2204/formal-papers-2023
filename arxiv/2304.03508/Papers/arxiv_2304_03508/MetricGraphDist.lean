module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JuAe Song, "$\boldsymbol{T}$-algebra
   homomorphisms between rational function semifields of tropical curves", arXiv:2304.03508,
   https://arxiv.org/abs/2304.03508. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03508.ContinuityAndSurjectivity

/-!
# Metric-Graph Distance Formulas Off Open Cells

Auxiliary distance and interval-rigidity lemmas on metric graphs used in the proof of Claim 3.19
of JuAe Song, *$\boldsymbol{T}$-algebra homomorphisms between rational function
semifields of tropical curves* (`arXiv:2304.03508`):

- `linear_of_continuousOn_abs_sub_eq`: Any continuous function $s : [0, \eta] \to \mathbb{R}$
  satisfying $|s(w) - s(0)| = c \cdot w$ with $c > 0$ is affine of slope $\pm c$.
- `dist_edgeMap_of_notMem_openEdgeSet`: Distance from an exterior point $o \notin e^\circ$ to
  $\mathrm{edgeMap}(e, s)$ equals
  $\min(d(o, \mathrm{src}(e)) + s,\; d(o, \mathrm{tgt}(e)) + (\ell(e) - s))$.
- `dist_rayMap_of_notMem_openRaySet`: Distance from an exterior point $o \notin r^\circ$ to
  $\mathrm{rayMap}(r, s)$ equals $d(o, \mathrm{rayOrigin}(r)) + s$.

## Main declarations

- `linear_of_continuousOn_abs_sub_eq`
- `dist_edgeMap_of_notMem_openEdgeSet`
- `dist_rayMap_of_notMem_openRaySet`

## Source correspondence

- `main.tex` (`arXiv:2304.03508`):
  - `\label{cl15}` (metric-graph distance decomposition along open cells).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_03508

open MetricGraph Topology Filter

universe u

section MetricGraphDist

/-- A continuous function `s : [0, η] → ℝ` satisfying `|s w - s 0| = c * w` with `c > 0`
is affine on `[0, η]` with slope `+c` or `-c`. -/
lemma linear_of_continuousOn_abs_sub_eq {s : ℝ → ℝ} {η c : ℝ}
    (hη : 0 < η) (hc : 0 < c) (hsc : ContinuousOn s (Set.Icc 0 η))
    (habs : ∀ w ∈ Set.Icc 0 η, |s w - s 0| = c * w) :
    (∀ w ∈ Set.Icc 0 η, s w = s 0 + c * w) ∨
    (∀ w ∈ Set.Icc 0 η, s w = s 0 - c * w) := by
  let g_diff : ℝ → ℝ := fun w ↦ s w - s 0
  have hg_cont : ContinuousOn g_diff (Set.Ioc 0 η) :=
    (hsc.sub continuousOn_const).mono Set.Ioc_subset_Icc_self
  have hg_nz : ∀ w ∈ Set.Ioc 0 η, g_diff w ≠ 0 := by
    intro w hw h0
    have h1 := habs w ⟨hw.1.le, hw.2⟩
    dsimp [g_diff] at h0; rw [h0, abs_zero] at h1
    linarith [mul_pos hc hw.1]
  have hconn := (isConnected_Ioc hη).image g_diff hg_cont
  have h0_not : (0 : ℝ) ∉ g_diff '' Set.Ioc 0 η := by
    rintro ⟨w, hw, hw0⟩; exact hg_nz w hw hw0
  have hη_mem : η ∈ Set.Ioc 0 η := ⟨hη, le_rfl⟩
  rcases lt_or_gt_of_ne (hg_nz η hη_mem) with hneg | hpos
  · right; intro w hw
    rcases eq_or_lt_of_le hw.1 with rfl | hw_pos
    · simp
    · have hw_mem : w ∈ Set.Ioc 0 η := ⟨hw_pos, hw.2⟩
      have hw_neg : g_diff w < 0 := by
        by_contra hge; push Not at hge
        have hw_gt : 0 < g_diff w := lt_of_le_of_ne hge (hg_nz w hw_mem).symm
        exact h0_not (hconn.isPreconnected.Icc_subset
          (Set.mem_image_of_mem g_diff hη_mem)
          (Set.mem_image_of_mem g_diff hw_mem) ⟨hneg.le, hw_gt.le⟩)
      have h1 := habs w hw
      dsimp [g_diff] at hw_neg
      rw [abs_of_neg hw_neg] at h1
      linarith
  · left; intro w hw
    rcases eq_or_lt_of_le hw.1 with rfl | hw_pos
    · simp
    · have hw_mem : w ∈ Set.Ioc 0 η := ⟨hw_pos, hw.2⟩
      have hw_pos' : 0 < g_diff w := by
        by_contra hle; push Not at hle
        have hw_lt : g_diff w < 0 := lt_of_le_of_ne hle (hg_nz w hw_mem)
        exact h0_not (hconn.isPreconnected.Icc_subset
          (Set.mem_image_of_mem g_diff hw_mem)
          (Set.mem_image_of_mem g_diff hη_mem) ⟨hw_lt.le, hpos.le⟩)
      have h1 := habs w hw
      dsimp [g_diff] at hw_pos'
      rw [abs_of_pos hw_pos'] at h1
      linarith

/-- Distance from a point `o` outside the open edge `e` to `edgeMap e s` equals the minimum of
the paths through the two endpoints of `e`. -/
lemma dist_edgeMap_of_notMem_openEdgeSet (Γ : TropicalCurve.{u})
    (o : Γ.graph.Point) (e : Γ.BEdge) (ho : o ∉ Γ.graph.openEdgeSet e)
    {s : ℝ} (hs : s ∈ Set.Icc 0 (Γ.graph.edgeLen e)) :
    dist o (Γ.graph.edgeMap e s) =
      min (dist o (.vertex (Γ.graph.src e)) + s)
          (dist o (.vertex (Γ.graph.tgt e)) + (Γ.graph.edgeLen e - s)) := by
  classical
  let A := dist o (.vertex (Γ.graph.src e))
  let B := dist o (.vertex (Γ.graph.tgt e)) + Γ.graph.edgeLen e
  refine le_antisymm (le_min ?_ ?_) ?_
  · calc dist o (Γ.graph.edgeMap e s)
        ≤ dist o (.vertex (Γ.graph.src e)) +
            dist (.vertex (Γ.graph.src e)) (Γ.graph.edgeMap e s) := dist_triangle _ _ _
      _ ≤ A + s := add_le_add le_rfl (by
          simpa [Γ.graph.edgeMap_zero, abs_of_nonneg hs.1] using
            Γ.graph.dist_edgeMap_le e 0 s)
  · calc dist o (Γ.graph.edgeMap e s)
        ≤ dist o (.vertex (Γ.graph.tgt e)) +
            dist (.vertex (Γ.graph.tgt e)) (Γ.graph.edgeMap e s) := dist_triangle _ _ _
      _ ≤ dist o (.vertex (Γ.graph.tgt e)) + (Γ.graph.edgeLen e - s) := add_le_add le_rfl (by
          have hlt := Γ.graph.dist_edgeMap_le e (Γ.graph.edgeLen e) s
          rwa [Γ.graph.edgeMap_edgeLen, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr hs.2)] at hlt)
  · let fv : Γ.V → ℝ := fun w ↦ dist o (.vertex w)
    let fe : Γ.BEdge → ℝ → ℝ := fun e' w ↦
      if e' = e then min (A + w) (B - w) else dist o (Γ.graph.edgeMap e' w)
    let fr : Γ.Ray → ℝ → ℝ := fun r' w ↦ dist o (Γ.graph.rayMap r' w)
    let g : Γ.graph.Point → ℝ := Γ.graph.mkFun fv fe fr
    have hg_o : g o = 0 := by
      cases o with
      | vertex w => simp [g, fv, dist_self]
      | edge e' t =>
        have hne : e' ≠ e := fun h ↦ ho (h ▸ Γ.graph.edge_mem_openEdgeSet e' t)
        simp [g, fe, hne, Γ.graph.edgeMap_coe_Ioo, dist_self]
      | ray r' t => simp [g, fr, Γ.graph.rayMap_coe_Ioi, dist_self]
    have hg_es : g (Γ.graph.edgeMap e s) = min (A + s) (B - s) := by
      dsimp only [g]
      rw [Γ.graph.mkFun_edgeMap fv fe fr e
        (by
          simp only [fv, fe, A, B, ↓reduceIte, add_zero, sub_zero, min_eq_left_iff]
          exact (dist_triangle o (.vertex (Γ.graph.tgt e)) (.vertex (Γ.graph.src e))).trans
            (add_le_add le_rfl (by
              simpa [Γ.graph.edgeMap_zero, Γ.graph.edgeMap_edgeLen,
                abs_of_pos (Γ.graph.edgeLen_pos e)] using
                Γ.graph.dist_edgeMap_le e (Γ.graph.edgeLen e) 0)))
        (by
          simp only [fv, fe, A, B, ↓reduceIte, add_sub_cancel_right, min_eq_right_iff]
          exact (dist_triangle o (.vertex (Γ.graph.src e))
            (.vertex (Γ.graph.tgt e))).trans
            (add_le_add le_rfl (by
              simpa [Γ.graph.edgeMap_zero, Γ.graph.edgeMap_edgeLen,
                abs_of_pos (Γ.graph.edgeLen_pos e)] using
                Γ.graph.dist_edgeMap_le e 0 (Γ.graph.edgeLen e)))) hs]
      simp [fe, B, sub_eq_add_neg, add_assoc, add_left_comm]
    have h1lip : |g (Γ.graph.edgeMap e s) - g o| ≤ dist o (Γ.graph.edgeMap e s) := by
      refine Γ.graph.abs_sub_le_dist_of_edge_ray_lipschitz (fun e' u₁ hu₁ u₂ hu₂ ↦ ?_)
        (fun r' u₁ hu₁ u₂ hu₂ ↦ ?_) o (Γ.graph.edgeMap e s)
      · dsimp only [g]
        rw [Γ.graph.mkFun_edgeMap fv fe fr e'
          (by dsimp only [fv, fe]; split_ifs with h
              · subst h; simp only [A, B, add_zero, sub_zero, min_eq_left_iff]
                exact (dist_triangle _ _ _).trans (add_le_add le_rfl (by
                  simpa [Γ.graph.edgeMap_zero, Γ.graph.edgeMap_edgeLen,
                    abs_of_pos (Γ.graph.edgeLen_pos e')] using
                    Γ.graph.dist_edgeMap_le e' (Γ.graph.edgeLen e') 0))
              · simp [Γ.graph.edgeMap_zero])
          (by dsimp only [fv, fe]; split_ifs with h
              · subst h; simp only [A, B, add_sub_cancel_right, min_eq_right_iff]
                exact (dist_triangle _ _ _).trans (add_le_add le_rfl (by
                  simpa [Γ.graph.edgeMap_zero, Γ.graph.edgeMap_edgeLen,
                    abs_of_pos (Γ.graph.edgeLen_pos e')] using
                    Γ.graph.dist_edgeMap_le e' 0 (Γ.graph.edgeLen e')))
              · simp [Γ.graph.edgeMap_edgeLen]) hu₂,
          Γ.graph.mkFun_edgeMap fv fe fr e'
          (by dsimp only [fv, fe]; split_ifs with h
              · subst h; simp only [A, B, add_zero, sub_zero, min_eq_left_iff]
                exact (dist_triangle _ _ _).trans (add_le_add le_rfl (by
                  simpa [Γ.graph.edgeMap_zero, Γ.graph.edgeMap_edgeLen,
                    abs_of_pos (Γ.graph.edgeLen_pos e')] using
                    Γ.graph.dist_edgeMap_le e' (Γ.graph.edgeLen e') 0))
              · simp [Γ.graph.edgeMap_zero])
          (by dsimp only [fv, fe]; split_ifs with h
              · subst h; simp only [A, B, add_sub_cancel_right, min_eq_right_iff]
                exact (dist_triangle _ _ _).trans (add_le_add le_rfl (by
                  simpa [Γ.graph.edgeMap_zero, Γ.graph.edgeMap_edgeLen,
                    abs_of_pos (Γ.graph.edgeLen_pos e')] using
                    Γ.graph.dist_edgeMap_le e' 0 (Γ.graph.edgeLen e')))
              · simp [Γ.graph.edgeMap_edgeLen]) hu₁]
        dsimp only [fe]; split_ifs with h
        · refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
          have h1 : |(A + u₂) - (A + u₁)| = |u₂ - u₁| := by ring_nf
          have h2 : |(B - u₂) - (B - u₁)| = |u₂ - u₁| := by
            rw [show (B - u₂) - (B - u₁) = -(u₂ - u₁) by ring, abs_neg]
          rw [h1, h2, max_self]
        · calc |dist o (Γ.graph.edgeMap e' u₂) - dist o (Γ.graph.edgeMap e' u₁)|
              ≤ dist (Γ.graph.edgeMap e' u₁) (Γ.graph.edgeMap e' u₂) := by
                rw [abs_sub_comm, dist_comm o _, dist_comm o _]; exact abs_dist_sub_le _ _ _
            _ ≤ |u₂ - u₁| := Γ.graph.dist_edgeMap_le e' u₁ u₂
      · dsimp only [g]
        rw [Γ.graph.mkFun_rayMap fv fe fr r' (by simp [fv, fr, Γ.graph.rayMap_zero]) hu₂,
          Γ.graph.mkFun_rayMap fv fe fr r' (by simp [fv, fr, Γ.graph.rayMap_zero]) hu₁]
        dsimp only [fr]
        calc |dist o (Γ.graph.rayMap r' u₂) - dist o (Γ.graph.rayMap r' u₁)|
              ≤ dist (Γ.graph.rayMap r' u₁) (Γ.graph.rayMap r' u₂) := by
                rw [abs_sub_comm, dist_comm o _, dist_comm o _]; exact abs_dist_sub_le _ _ _
            _ ≤ |u₂ - u₁| := Γ.graph.dist_rayMap_le r' u₁ u₂
    rw [hg_o, hg_es, sub_zero] at h1lip
    dsimp only [A, B] at h1lip
    rw [add_sub_assoc, abs_of_nonneg (le_min
      (add_nonneg dist_nonneg hs.1) (add_nonneg dist_nonneg (sub_nonneg.mpr hs.2)))] at h1lip
    exact h1lip

/-- Distance from a point `o` outside the open ray `r` to `rayMap r s` equals
`dist o (.vertex (rayOrigin r)) + s`. -/
lemma dist_rayMap_of_notMem_openRaySet (Γ : TropicalCurve.{u})
    (o : Γ.graph.Point) (r : Γ.Ray) (ho : o ∉ Γ.graph.openRaySet r)
    {s : ℝ} (hs : 0 ≤ s) :
    dist o (Γ.graph.rayMap r s) = dist o (.vertex (Γ.graph.rayOrigin r)) + s := by
  classical
  refine le_antisymm ?_ ?_
  · calc dist o (Γ.graph.rayMap r s)
        ≤ dist o (.vertex (Γ.graph.rayOrigin r)) +
            dist (.vertex (Γ.graph.rayOrigin r)) (Γ.graph.rayMap r s) := dist_triangle _ _ _
      _ ≤ dist o (.vertex (Γ.graph.rayOrigin r)) + s := add_le_add le_rfl (by
          simpa [Γ.graph.rayMap_zero, abs_of_nonneg hs] using Γ.graph.dist_rayMap_le r 0 s)
  · let fv : Γ.V → ℝ := fun w ↦ dist o (.vertex w)
    let fe : Γ.BEdge → ℝ → ℝ := fun e' w ↦ dist o (Γ.graph.edgeMap e' w)
    let fr : Γ.Ray → ℝ → ℝ := fun r' w ↦
      if r' = r then dist o (.vertex (Γ.graph.rayOrigin r)) + w
      else dist o (Γ.graph.rayMap r' w)
    let g : Γ.graph.Point → ℝ := Γ.graph.mkFun fv fe fr
    have hg_o : g o = 0 := by
      cases o with
      | vertex w => simp [g, fv, dist_self]
      | edge e' t => simp [g, fe, Γ.graph.edgeMap_coe_Ioo, dist_self]
      | ray r' t =>
        have hne : r' ≠ r := fun h ↦ ho (h ▸ Γ.graph.ray_mem_openRaySet r' t)
        simp [g, fr, hne, Γ.graph.rayMap_coe_Ioi, dist_self]
    have hg_rs : g (Γ.graph.rayMap r s) = dist o (.vertex (Γ.graph.rayOrigin r)) + s := by
      dsimp only [g]
      rw [Γ.graph.mkFun_rayMap fv fe fr r (by simp [fv, fr]) hs]
      simp [fr]
    have h1lip : |g (Γ.graph.rayMap r s) - g o| ≤ dist o (Γ.graph.rayMap r s) := by
      refine Γ.graph.abs_sub_le_dist_of_edge_ray_lipschitz (fun e' u₁ hu₁ u₂ hu₂ ↦ ?_)
        (fun r' u₁ hu₁ u₂ hu₂ ↦ ?_) o (Γ.graph.rayMap r s)
      · dsimp only [g]
        rw [Γ.graph.mkFun_edgeMap fv fe fr e' (by simp [fv, fe, Γ.graph.edgeMap_zero])
          (by simp [fv, fe, Γ.graph.edgeMap_edgeLen]) hu₂,
          Γ.graph.mkFun_edgeMap fv fe fr e' (by simp [fv, fe, Γ.graph.edgeMap_zero])
          (by simp [fv, fe, Γ.graph.edgeMap_edgeLen]) hu₁]
        dsimp only [fe]
        calc |dist o (Γ.graph.edgeMap e' u₂) - dist o (Γ.graph.edgeMap e' u₁)|
            ≤ dist (Γ.graph.edgeMap e' u₁) (Γ.graph.edgeMap e' u₂) := by
              rw [abs_sub_comm, dist_comm o _, dist_comm o _]; exact abs_dist_sub_le _ _ _
          _ ≤ |u₂ - u₁| := Γ.graph.dist_edgeMap_le e' u₁ u₂
      · dsimp only [g]
        have hr'_zero : fr r' 0 = fv (Γ.graph.rayOrigin r') := by
          dsimp only [fv, fr]; split_ifs with h
          · subst h; simp
          · simp [Γ.graph.rayMap_zero]
        rw [Γ.graph.mkFun_rayMap fv fe fr r' hr'_zero hu₂,
          Γ.graph.mkFun_rayMap fv fe fr r' hr'_zero hu₁]
        dsimp only [fr]; split_ifs with h
        · rw [show (dist o (.vertex (Γ.graph.rayOrigin r)) + u₂) -
            (dist o (.vertex (Γ.graph.rayOrigin r)) + u₁) = u₂ - u₁ by ring]
        · calc |dist o (Γ.graph.rayMap r' u₂) - dist o (Γ.graph.rayMap r' u₁)|
              ≤ dist (Γ.graph.rayMap r' u₁) (Γ.graph.rayMap r' u₂) := by
                rw [abs_sub_comm, dist_comm o _, dist_comm o _]; exact abs_dist_sub_le _ _ _
            _ ≤ |u₂ - u₁| := Γ.graph.dist_rayMap_le r' u₁ u₂
    rw [hg_o, hg_rs, sub_zero, abs_of_nonneg (add_nonneg dist_nonneg hs)] at h1lip
    exact h1lip

private lemma isometric_Icc_eq_add_or_sub' {u v : ℝ} (huv : u < v) {c : ℝ → ℝ}
    (hc : ∀ s ∈ Set.Icc u v, ∀ t ∈ Set.Icc u v, |c t - c s| = |t - s|) :
    (∀ t ∈ Set.Icc u v, c t = c u + (t - u)) ∨ (∀ t ∈ Set.Icc u v, c t = c u - (t - u)) := by
  have hu : u ∈ Set.Icc u v := Set.left_mem_Icc.mpr huv.le
  have hv : v ∈ Set.Icc u v := Set.right_mem_Icc.mpr huv.le
  have hsq : ∀ x ∈ Set.Icc u v, ∀ y ∈ Set.Icc u v, (c y - c x) ^ 2 = (y - x) ^ 2 := by
    intro x hx y hy
    calc (c y - c x) ^ 2 = |c y - c x| ^ 2 := (sq_abs _).symm
      _ = |y - x| ^ 2 := by rw [hc x hx y hy]
      _ = (y - x) ^ 2 := sq_abs _
  have huv_sq := hsq u hu v hv
  have hcases : c v - c u = v - u ∨ c v - c u = -(v - u) := by
    have hfac : ((c v - c u) - (v - u)) * ((c v - c u) + (v - u)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have hprod : ∀ t ∈ Set.Icc u v, (c t - c u) * (c v - c u) = (t - u) * (v - u) := by
    intro t ht
    have h1 := hsq u hu t ht
    have h2 := hsq t ht v hv
    have hid1 : (c v - c u) ^ 2 + (c t - c u) ^ 2 - (c v - c t) ^ 2 =
        2 * ((c t - c u) * (c v - c u)) := by ring
    have hid2 : (v - u) ^ 2 + (t - u) ^ 2 - (v - t) ^ 2 = 2 * ((t - u) * (v - u)) := by ring
    linarith
  rcases hcases with hpos | hneg
  · left; intro t ht
    have h := hprod t ht; rw [hpos] at h
    have hlin : (c t - (c u + (t - u))) * (v - u) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_right (sub_ne_zero.mpr huv.ne'))
  · right; intro t ht
    have h := hprod t ht; rw [hneg] at h
    have hlin : (c t - (c u - (t - u))) * (v - u) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_right (sub_ne_zero.mpr huv.ne'))

private lemma leftSlopeOnIcc_mem_int_of_rightSlope' {A B : ℝ} {f : ℝ → ℝ}
    (hf : IsPiecewiseAffineOnIcc A B f)
    (hint : ∀ t ∈ Set.Ico A B, rightSlopeOnIcc A B f t ∈ Set.range ((↑) : ℤ → ℝ))
    {s : ℝ} (hs : s ∈ Set.Ioc A B) :
    leftSlopeOnIcc A B f s ∈ Set.range ((↑) : ℤ → ℝ) := by
  obtain ⟨ε, hε, hspec⟩ := hf.exists_left_affine hs.1 hs.2
  let δ := min ((s - A) / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (by linarith [hs.1]) (by linarith)
  have hA : A ≤ s - δ := by linarith [min_le_left ((s - A) / 2) (ε / 2), hs.1]
  have hB : s - δ < B := by linarith [hs.2]
  have hR : rightSlopeOnIcc A B f (s - δ) = leftSlopeOnIcc A B f s := by
    refine rightSlopeOnIcc_eq_of_affine hA hB hδ fun t ht ↦ ?_
    have hmax : max A (s - ε) ≤ s - δ := max_le (by linarith [hs.1])
      (by linarith [min_le_right ((s - A) / 2) (ε / 2)])
    have hts : t ≤ s := ht.2.trans ((min_le_right B (s - δ + δ)).trans_eq (by ring))
    have ht0 := hspec t ⟨hmax.trans ht.1, hts⟩
    have hsd := hspec (s - δ) ⟨hmax, by linarith⟩
    linarith
  rw [← hR]; exact hint (s - δ) ⟨hA, hB⟩

private lemma isPiecewiseIntegralAffineOnIcc_comp_add' {A B u v c₀ : ℝ} (huv : u < v)
    {f : ℝ → ℝ} (hf : IsPiecewiseAffineOnIcc A B f)
    (hint : ∀ t ∈ Set.Ico A B, rightSlopeOnIcc A B f t ∈ Set.range ((↑) : ℤ → ℝ))
    (hmap : ∀ t ∈ Set.Icc u v, c₀ + (t - u) ∈ Set.Icc A B) :
    IsPiecewiseAffineOnIcc u v (fun t ↦ f (c₀ + (t - u))) ∧
      ∀ t ∈ Set.Ico u v,
        rightSlopeOnIcc u v (fun s ↦ f (c₀ + (s - u))) t ∈ Set.range ((↑) : ℤ → ℝ) := by
  have hshift :=
    (isPiecewiseAffineOnIcc_comp_add_right (a := A) (b := B) (d := c₀ - u) (f := f)).mpr hf
  have hsub : Set.Icc u v ⊆ Set.Icc (A - (c₀ - u)) (B - (c₀ - u)) := fun t ht ↦
    ⟨by linarith [(hmap t ht).1], by linarith [(hmap t ht).2]⟩
  have hPA : IsPiecewiseAffineOnIcc u v (fun t ↦ f (c₀ + (t - u))) :=
    (hshift.mono (hsub (Set.left_mem_Icc.mpr huv.le)).1
      (hsub (Set.right_mem_Icc.mpr huv.le)).2).congr fun t _ ↦ by congr 1; ring
  refine ⟨hPA, fun t ht ↦ ?_⟩
  have htAB : c₀ + (t - u) ∈ Set.Ico A B :=
    ⟨(hmap t ⟨ht.1, ht.2.le⟩).1, by linarith [(hmap v (Set.right_mem_Icc.mpr huv.le)).2, ht.2]⟩
  obtain ⟨k, hk⟩ := hint (c₀ + (t - u)) htAB
  refine ⟨k, ?_⟩
  obtain ⟨ε, hε, hspec⟩ := hf.exists_right_affine htAB.1 htAB.2
  let δ := min (v - t) ε
  have hδ : 0 < δ := lt_min (sub_pos.mpr ht.2) hε
  have hslope : rightSlopeOnIcc u v (fun s ↦ f (c₀ + (s - u))) t =
      rightSlopeOnIcc A B f (c₀ + (t - u)) := by
    refine rightSlopeOnIcc_eq_of_affine ht.1 ht.2 hδ fun s hs ↦ ?_
    have hsv : s ≤ v := hs.2.trans (min_le_left v (t + δ))
    have hs1 : c₀ + (s - u) ∈ Set.Icc (c₀ + (t - u)) (min B (c₀ + (t - u) + ε)) :=
      ⟨by linarith [hs.1], le_min (hmap s ⟨ht.1.trans hs.1, hsv⟩).2
        (by linarith [hs.2.trans (min_le_right v (t + δ)), min_le_right (v - t) ε])⟩
    rw [hspec (c₀ + (s - u)) hs1]; ring
  rw [hslope, hk]

private lemma isPiecewiseIntegralAffineOnIcc_comp_sub' {A B u v c₀ : ℝ} (huv : u < v)
    {f : ℝ → ℝ} (hf : IsPiecewiseAffineOnIcc A B f)
    (hint : ∀ t ∈ Set.Ico A B, rightSlopeOnIcc A B f t ∈ Set.range ((↑) : ℤ → ℝ))
    (hmap : ∀ t ∈ Set.Icc u v, c₀ - (t - u) ∈ Set.Icc A B) :
    IsPiecewiseAffineOnIcc u v (fun t ↦ f (c₀ - (t - u))) ∧
      ∀ t ∈ Set.Ico u v,
        rightSlopeOnIcc u v (fun s ↦ f (c₀ - (s - u))) t ∈ Set.range ((↑) : ℤ → ℝ) := by
  classical
  obtain ⟨hcont, S, hSsub, hS⟩ := hf
  have hcont' : ContinuousOn (fun t ↦ f (c₀ - (t - u))) (Set.Icc u v) :=
    hcont.comp ((continuous_const (y := c₀)).sub
      (continuous_id.sub (continuous_const (y := u)))).continuousOn hmap
  let S' : Finset ℝ :=
    (S.image (fun y ↦ u + c₀ - y)).filter (fun t ↦ u < t ∧ t < v)
  have hPA : IsPiecewiseAffineOnIcc u v (fun t ↦ f (c₀ - (t - u))) := by
    refine ⟨hcont', S', fun t ht ↦ ?_, fun p q hup hpq hqv hdisj ↦ ?_⟩
    · simp only [Finset.coe_filter, S'] at ht; exact ht.2
    · obtain ⟨m, c, hmc⟩ := hS (c₀ - (q - u)) (c₀ - (p - u))
        (hmap q ⟨hup.trans hpq.le, hqv⟩).1 (by linarith) (hmap p ⟨hup, hpq.le.trans hqv⟩).2
        (by
          rw [Set.disjoint_left]; intro y hyS hyoo
          have hyS' : u + c₀ - y ∈ (S' : Set ℝ) := by
            rw [Finset.mem_coe, Finset.mem_filter]
            exact ⟨Finset.mem_image_of_mem (fun z ↦ u + c₀ - z) (Finset.mem_coe.mp hyS),
              by linarith [hyoo.2, hup], by linarith [hyoo.1, hqv]⟩
          exact Set.disjoint_left.mp hdisj hyS' ⟨by linarith [hyoo.2], by linarith [hyoo.1]⟩)
      refine ⟨-m, m * (c₀ + u) + c, fun t ht ↦ ?_⟩
      dsimp only
      rw [hmc (c₀ - (t - u)) ⟨by linarith [ht.2], by linarith [ht.1]⟩]; ring
  refine ⟨hPA, fun t ht ↦ ?_⟩
  have htAB : c₀ - (t - u) ∈ Set.Ioc A B :=
    ⟨by linarith [(hmap v (Set.right_mem_Icc.mpr huv.le)).1, ht.2],
      (hmap t ⟨ht.1, ht.2.le⟩).2⟩
  obtain ⟨k, hk⟩ := leftSlopeOnIcc_mem_int_of_rightSlope' ⟨hcont, S, hSsub, hS⟩ hint htAB
  refine ⟨-k, ?_⟩
  have hf_copy : IsPiecewiseAffineOnIcc A B f := ⟨hcont, S, hSsub, hS⟩
  obtain ⟨ε, hε, hspec⟩ := hf_copy.exists_left_affine htAB.1 htAB.2
  let δ := min (v - t) ε
  have hδ : 0 < δ := lt_min (sub_pos.mpr ht.2) hε
  have hslope : rightSlopeOnIcc u v (fun s ↦ f (c₀ - (s - u))) t =
      -leftSlopeOnIcc A B f (c₀ - (t - u)) := by
    refine rightSlopeOnIcc_eq_of_affine ht.1 ht.2 hδ fun s hs ↦ ?_
    have hsv : s ≤ v := hs.2.trans (min_le_left v (t + δ))
    have hs1 : c₀ - (s - u) ∈ Set.Icc (max A (c₀ - (t - u) - ε)) (c₀ - (t - u)) :=
      ⟨max_le (hmap s ⟨ht.1.trans hs.1, hsv⟩).1
        (by linarith [hs.2.trans (min_le_right v (t + δ)), min_le_right (v - t) ε]),
       by linarith [hs.1]⟩
    rw [hspec (c₀ - (s - u)) hs1]; ring
  rw [hslope, ← hk, Int.cast_neg]

private lemma isPiecewiseIntegralAffineOnIcc_of_split' {a b c : ℝ} (hc : c ∈ Set.Ioo a b)
    {f : ℝ → ℝ}
    (hL : IsPiecewiseAffineOnIcc a c f ∧
      ∀ t ∈ Set.Ico a c, rightSlopeOnIcc a c f t ∈ Set.range ((↑) : ℤ → ℝ))
    (hR : IsPiecewiseAffineOnIcc c b f ∧
      ∀ t ∈ Set.Ico c b, rightSlopeOnIcc c b f t ∈ Set.range ((↑) : ℤ → ℝ)) :
    IsPiecewiseAffineOnIcc a b f ∧
      ∀ t ∈ Set.Ico a b, rightSlopeOnIcc a b f t ∈ Set.range ((↑) : ℤ → ℝ) := by
  refine ⟨MetricGraph.isPiecewiseAffineOnIcc_of_split hc hL.1 hR.1, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t c with htc | rfl | hct
  · obtain ⟨k, hk⟩ := hL.2 t ⟨ht.1, htc⟩
    refine ⟨k, ?_⟩
    obtain ⟨ε, hε, hspec⟩ := hL.1.exists_right_affine ht.1 htc
    let δ := min (c - t) ε
    have hδ : 0 < δ := lt_min (sub_pos.mpr htc) hε
    have h1 : rightSlopeOnIcc a c f t = rightSlopeOnIcc a b f t := by
      rw [rightSlopeOnIcc_eq_of_affine ht.1 htc hδ (fun s hs ↦ hspec s ⟨hs.1,
            hs.2.trans (min_le_min le_rfl (by linarith [min_le_right (c - t) ε]))⟩),
          rightSlopeOnIcc_eq_of_affine ht.1 ht.2 hδ (fun s hs ↦ hspec s ⟨hs.1,
            le_min (by linarith [hs.2.trans (min_le_right b (t + δ)), min_le_left (c - t) ε])
              (by linarith [hs.2.trans (min_le_right b (t + δ)), min_le_right (c - t) ε])⟩)]
    rw [← h1, hk]
  · obtain ⟨k, hk⟩ := hR.2 t ⟨le_rfl, hc.2⟩
    refine ⟨k, ?_⟩
    obtain ⟨ε, hε, hspec⟩ := hR.1.exists_right_affine le_rfl hc.2
    have h1 : rightSlopeOnIcc t b f t = rightSlopeOnIcc a b f t := by
      rw [rightSlopeOnIcc_eq_of_affine le_rfl hc.2 hε hspec,
          rightSlopeOnIcc_eq_of_affine hc.1.le hc.2 hε hspec]
    rw [← h1, hk]
  · obtain ⟨k, hk⟩ := hR.2 t ⟨hct.le, ht.2⟩
    refine ⟨k, ?_⟩
    obtain ⟨ε, hε, hspec⟩ := hR.1.exists_right_affine hct.le ht.2
    have h1 : rightSlopeOnIcc c b f t = rightSlopeOnIcc a b f t := by
      rw [rightSlopeOnIcc_eq_of_affine hct.le ht.2 hε hspec,
          rightSlopeOnIcc_eq_of_affine ht.1 ht.2 hε hspec]
    rw [← h1, hk]

/-- Pulling back a piecewise integral-affine function along an isometric curve whose interior
lies in a single open bounded edge `e` produces a piecewise integral-affine function on `[u, v]`. -/
lemma isPiecewiseIntegralAffineOnIcc_of_openEdge {H : TropicalCurve.{u}}
    {F : H.graph.Point → ℝ} (hF : H.graph.IsPiecewiseIntegralAffine F)
    (e : H.BEdge) {u v : ℝ} (huv : u < v) {γ : ℝ → H.graph.Point}
    (hγ : ∀ s ∈ Set.Icc u v, ∀ t ∈ Set.Icc u v, dist (γ s) (γ t) = |t - s|)
    (hsub : ∀ t ∈ Set.Ioo u v, γ t ∈ H.graph.openEdgeSet e) :
    IsPiecewiseAffineOnIcc u v (F ∘ γ) ∧
      ∀ t ∈ Set.Ico u v, rightSlopeOnIcc u v (F ∘ γ) t ∈ Set.range ((↑) : ℤ → ℝ) := by
  classical
  have hcont_γ : ContinuousOn γ (Set.Icc u v) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε, hε, fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy; rw [dist_comm, hγ x hx y hy]; exact hxy
  have hsmall : ∀ p q : ℝ, p < q → p ∈ Set.Icc u v → q ∈ Set.Icc u v →
      q - p ≤ H.graph.edgeLen e / 4 →
      IsPiecewiseAffineOnIcc p q (F ∘ γ) ∧
        ∀ t ∈ Set.Ico p q, rightSlopeOnIcc p q (F ∘ γ) t ∈ Set.range ((↑) : ℤ → ℝ) := by
    intro p q hpq hp hq hlen
    let c : ℝ → ℝ := fun t ↦ if h : γ t ∈ H.graph.openEdgeSet e then (Classical.choose h).1 else 0
    have hc_mem : ∀ t ∈ Set.Ioo p q, c t ∈ Set.Ioo 0 (H.graph.edgeLen e) := by
      intro t ht
      have hm := hsub t ⟨hp.1.trans_lt ht.1, lt_of_lt_of_le ht.2 hq.2⟩
      simp only [c, hm, ↓reduceDIte]; exact (Classical.choose hm).2
    have hc_eq : ∀ t ∈ Set.Ioo p q, H.graph.edgeMap e (c t) = γ t := by
      intro t ht
      have hm := hsub t ⟨hp.1.trans_lt ht.1, lt_of_lt_of_le ht.2 hq.2⟩
      simp only [c, hm, ↓reduceDIte]; rw [H.graph.edgeMap_coe_Ioo]; exact Classical.choose_spec hm
    have hc_cont : ContinuousOn c (Set.Ioo p q) := by
      rw [Metric.continuousOn_iff]
      intro x₀ hx₀ ε hε
      let δ := min (ε / 2) (min (c x₀) (H.graph.edgeLen e - c x₀) / 2)
      have hδ : 0 < δ := lt_min (by linarith)
        (half_pos (lt_min (hc_mem x₀ hx₀).1 (sub_pos.mpr (hc_mem x₀ hx₀).2)))
      refine ⟨δ, hδ, fun x hx hxx₀ ↦ ?_⟩
      rw [Real.dist_eq] at hxx₀ ⊢
      have hd := hγ x ⟨hp.1.trans hx.1.le, hx.2.le.trans hq.2⟩
        x₀ ⟨hp.1.trans hx₀.1.le, hx₀.2.le.trans hq.2⟩
      rw [← hc_eq x hx, ← hc_eq x₀ hx₀] at hd
      have hmin := H.graph.min_abs_sub_le_dist_edgeMap e
        ⟨(hc_mem x hx).1.le, (hc_mem x hx).2.le⟩ ⟨(hc_mem x₀ hx₀).1.le, (hc_mem x₀ hx₀).2.le⟩
      rw [hd] at hmin
      rcases min_le_iff.mp hmin with h1 | h2
      · rw [abs_sub_comm (c x₀) (c x), abs_sub_comm x₀ x] at h1
        linarith [min_le_left (ε / 2) (min (c x₀) (H.graph.edgeLen e - c x₀) / 2)]
      · exfalso
        rw [abs_sub_comm (c x₀) (c x), abs_sub_comm x₀ x] at h2
        have hδ2 : δ ≤ min (c x₀) (H.graph.edgeLen e - c x₀) / 2 := min_le_right _ _
        have hmin1 := min_le_left (c x₀) (H.graph.edgeLen e - c x₀)
        have hmin2 := min_le_right (c x₀) (H.graph.edgeLen e - c x₀)
        rcases abs_cases (c x - c x₀) with ⟨hpos, _⟩ | ⟨hneg, _⟩
        · linarith [(hc_mem x hx).2, (hc_mem x₀ hx₀).1]
        · linarith [(hc_mem x hx).1, (hc_mem x₀ hx₀).2]
    have hc_iso_oo : ∀ s ∈ Set.Ioo p q, ∀ t ∈ Set.Ioo p q, |c t - c s| = |t - s| := by
      intro s hs t ht
      have hd := hγ s ⟨hp.1.trans hs.1.le, hs.2.le.trans hq.2⟩
        t ⟨hp.1.trans ht.1.le, ht.2.le.trans hq.2⟩
      rw [← hc_eq s hs, ← hc_eq t ht] at hd
      have hts : ∀ t' ∈ Set.Ioo p q, |t' - s| ≤ H.graph.edgeLen e / 4 := by
        intro t' ht'; rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht'.1, ht'.2]
      have hgap : ∀ t' ∈ Set.Ioo p q,
          |c t' - c s| ≤ H.graph.edgeLen e / 4 ∨ 3 * H.graph.edgeLen e / 4 ≤ |c t' - c s| := by
        intro t' ht'
        have hd' := hγ s ⟨hp.1.trans hs.1.le, hs.2.le.trans hq.2⟩
          t' ⟨hp.1.trans ht'.1.le, ht'.2.le.trans hq.2⟩
        rw [← hc_eq s hs, ← hc_eq t' ht'] at hd'
        have hmin := H.graph.min_abs_sub_le_dist_edgeMap e
          ⟨(hc_mem s hs).1.le, (hc_mem s hs).2.le⟩ ⟨(hc_mem t' ht').1.le, (hc_mem t' ht').2.le⟩
        rw [hd'] at hmin
        rcases min_le_iff.mp hmin with h1 | h2
        · exact Or.inl (h1.trans (hts t' ht'))
        · right; linarith [hts t' ht']
      have hle_quarter : |c t - c s| ≤ H.graph.edgeLen e / 4 := by
        let f_dist : ℝ → ℝ := fun t' ↦ |c t' - c s|
        have hf_cont : ContinuousOn f_dist (Set.Ioo p q) :=
          (hc_cont.sub continuousOn_const).abs
        let U₁ := {t' ∈ Set.Ioo p q | f_dist t' < H.graph.edgeLen e / 2}
        let U₂ := {t' ∈ Set.Ioo p q | H.graph.edgeLen e / 2 < f_dist t'}
        have hsub_union : Set.Ioo p q ⊆ U₁ ∪ U₂ := by
          intro t' ht'
          rcases hgap t' ht' with h1 | h2
          · exact Or.inl ⟨ht', by dsimp [f_dist]; linarith⟩
          · exact Or.inr ⟨ht', by dsimp [f_dist]; linarith⟩
        have hsU₁ : s ∈ U₁ := ⟨hs, by dsimp [f_dist]; simp [half_pos (H.graph.edgeLen_pos e)]⟩
        have hsub_left := (isConnected_Ioo hpq).isPreconnected.subset_left_of_subset_union
          (hf_cont.isOpen_inter_preimage isOpen_Ioo isOpen_Iio)
          (hf_cont.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi)
          (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi] at h1 h2
            linarith [h1.2, h2.2])
          hsub_union ⟨s, hs, hsU₁⟩
        rcases hgap t ht with h1 | h2
        · exact h1
        · exfalso
          have hlt2 := (hsub_left ht).2
          simp only [Set.mem_preimage, Set.mem_Iio, f_dist] at hlt2; linarith
      have hcs : |c t - c s| ≤ H.graph.edgeLen e / 2 := by linarith
      rwa [H.graph.dist_edgeMap_eq_abs_sub_of_le_half e
        ⟨(hc_mem s hs).1.le, (hc_mem s hs).2.le⟩ ⟨(hc_mem t ht).1.le, (hc_mem t ht).2.le⟩ hcs] at hd
    let m₀ := (p + q) / 2
    have hm₀ : m₀ ∈ Set.Ioo p q := ⟨by dsimp [m₀]; linarith, by dsimp [m₀]; linarith⟩
    have hsign_oo : (∀ t ∈ Set.Ioo p q, c t = c m₀ + (t - m₀)) ∨
        (∀ t ∈ Set.Ioo p q, c t = c m₀ - (t - m₀)) := by
      let a₀ := p + (q - p) / 4
      let b₀ := q - (q - p) / 4
      have ha₀b₀ : a₀ < b₀ := by dsimp [a₀, b₀]; linarith
      have hsub0 : Set.Icc a₀ b₀ ⊆ Set.Ioo p q := fun t ht ↦
        ⟨by dsimp [a₀] at ht; linarith [ht.1], by dsimp [b₀] at ht; linarith [ht.2]⟩
      have hm₀0 : m₀ ∈ Set.Icc a₀ b₀ := ⟨by dsimp [m₀, a₀]; linarith, by dsimp [m₀, b₀]; linarith⟩
      rcases isometric_Icc_eq_add_or_sub' ha₀b₀
          (fun s hs t ht ↦ hc_iso_oo s (hsub0 hs) t (hsub0 ht)) with h1 | h2
      · left; intro t ht
        let lo := min t a₀; let hi := max t b₀
        have hlohi : lo < hi := (min_le_right t a₀).trans_lt (ha₀b₀.trans_le (le_max_right t b₀))
        have hlo_p : p < lo := lt_min ht.1 (by dsimp [a₀]; linarith)
        have hhi_q : hi < q := max_lt ht.2 (by dsimp [b₀]; linarith)
        have hsub1 : Set.Icc lo hi ⊆ Set.Ioo p q := fun x hx ↦
          ⟨hlo_p.trans_le hx.1, hx.2.trans_lt hhi_q⟩
        rcases isometric_Icc_eq_add_or_sub' hlohi
            (fun s hs t' ht' ↦ hc_iso_oo s (hsub1 hs) t' (hsub1 ht')) with h1' | h2'
        · have ht1 := h1' t ⟨min_le_left _ _, le_max_left _ _⟩
          have hm1 := h1' m₀ ⟨(min_le_right _ _).trans hm₀0.1, hm₀0.2.trans (le_max_right _ _)⟩
          linarith
        · exfalso
          have ha1 := h1 a₀ ⟨le_rfl, ha₀b₀.le⟩
          have hb1 := h1 b₀ ⟨ha₀b₀.le, le_rfl⟩
          have ha2 := h2' a₀ ⟨min_le_right _ _, ha₀b₀.le.trans (le_max_right _ _)⟩
          have hb2 := h2' b₀ ⟨(min_le_right _ _).trans ha₀b₀.le, le_max_right _ _⟩
          linarith
      · right; intro t ht
        let lo := min t a₀; let hi := max t b₀
        have hlohi : lo < hi := (min_le_right t a₀).trans_lt (ha₀b₀.trans_le (le_max_right t b₀))
        have hlo_p : p < lo := lt_min ht.1 (by dsimp [a₀]; linarith)
        have hhi_q : hi < q := max_lt ht.2 (by dsimp [b₀]; linarith)
        have hsub1 : Set.Icc lo hi ⊆ Set.Ioo p q := fun x hx ↦
          ⟨hlo_p.trans_le hx.1, hx.2.trans_lt hhi_q⟩
        rcases isometric_Icc_eq_add_or_sub' hlohi
            (fun s hs t' ht' ↦ hc_iso_oo s (hsub1 hs) t' (hsub1 ht')) with h1' | h2'
        · exfalso
          have ha1 := h2 a₀ ⟨le_rfl, ha₀b₀.le⟩
          have hb1 := h2 b₀ ⟨ha₀b₀.le, le_rfl⟩
          have ha2 := h1' a₀ ⟨min_le_right _ _, ha₀b₀.le.trans (le_max_right _ _)⟩
          have hb2 := h1' b₀ ⟨(min_le_right _ _).trans ha₀b₀.le, le_max_right _ _⟩
          linarith
        · have ht2 := h2' t ⟨min_le_left _ _, le_max_left _ _⟩
          have hm2 := h2' m₀ ⟨(min_le_right _ _).trans hm₀0.1, hm₀0.2.trans (le_max_right _ _)⟩
          linarith
    rcases hsign_oo with hplus | hminus
    · let c₀ := c m₀ + (p - m₀)
      have hc_tendsto : ∀ x ∈ Set.Icc p q, Tendsto (fun t ↦ c₀ + (t - p)) (𝓝[Set.Ioo p q] x)
          (𝓝 (c₀ + (x - p))) := fun x _ ↦
        (ContinuousAt.tendsto (f := fun t ↦ c₀ + (t - p)) (x := x) (by fun_prop)).mono_left
          nhdsWithin_le_nhds
      have hc_ext_eq : ∀ x ∈ Set.Icc p q, H.graph.edgeMap e (c₀ + (x - p)) = γ x := by
        intro x hx
        have hnhds : (𝓝[Set.Ioo p q] x).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hpq.ne]; exact hx)
        have h1 : Tendsto (fun t ↦ H.graph.edgeMap e (c₀ + (t - p))) (𝓝[Set.Ioo p q] x)
            (𝓝 (H.graph.edgeMap e (c₀ + (x - p)))) :=
          (H.graph.continuous_edgeMap e).continuousAt.tendsto.comp (hc_tendsto x hx)
        have h2 : Tendsto γ (𝓝[Set.Ioo p q] x) (𝓝 (γ x)) :=
          (hcont_γ.continuousWithinAt ⟨hp.1.trans hx.1, hx.2.trans hq.2⟩).mono
            (fun t ht ↦ ⟨hp.1.trans ht.1.le, ht.2.le.trans hq.2⟩)
        have hev : (fun t ↦ H.graph.edgeMap e (c₀ + (t - p))) =ᶠ[𝓝[Set.Ioo p q] x] γ := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have hlin : c₀ + (t - p) = c t := by dsimp [c₀]; rw [hplus t ht]; ring
          rw [hlin, hc_eq t ht]
        exact tendsto_nhds_unique (h1.congr' hev) h2
      have hmap : ∀ t ∈ Set.Icc p q, c₀ + (t - p) ∈ Set.Icc 0 (H.graph.edgeLen e) := by
        intro t ht
        have hmem_oo : ∀ s ∈ Set.Ioo p q, c₀ + (s - p) ∈ Set.Icc 0 (H.graph.edgeLen e) := by
          intro s hs
          have hlin : c₀ + (s - p) = c s := by dsimp [c₀]; rw [hplus s hs]; ring
          rw [hlin]; exact ⟨(hc_mem s hs).1.le, (hc_mem s hs).2.le⟩
        have hnhds : (𝓝[Set.Ioo p q] t).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hpq.ne]; exact ht)
        exact isClosed_Icc.mem_of_tendsto (hc_tendsto t ht)
          (by filter_upwards [self_mem_nhdsWithin] with s hs; exact hmem_oo s hs)
      obtain ⟨hPA, hslope⟩ :=
        isPiecewiseIntegralAffineOnIcc_comp_add' hpq (hF.1.1 e) (hF.2.1 e) hmap
      have hcongr : ∀ t ∈ Set.Icc p q, (F ∘ γ) t = F (H.graph.edgeMap e (c₀ + (t - p))) := by
        intro t ht; dsimp only [Function.comp_apply]; rw [hc_ext_eq t ht]
      refine ⟨hPA.congr hcongr, fun t ht ↦ ?_⟩
      rw [rightSlopeOnIcc_congr hPA hcongr ht.1 ht.2]; exact hslope t ht
    · let c₀ := c m₀ - (p - m₀)
      have hc_tendsto : ∀ x ∈ Set.Icc p q, Tendsto (fun t ↦ c₀ - (t - p)) (𝓝[Set.Ioo p q] x)
          (𝓝 (c₀ - (x - p))) := fun x _ ↦
        (ContinuousAt.tendsto (f := fun t ↦ c₀ - (t - p)) (x := x) (by fun_prop)).mono_left
          nhdsWithin_le_nhds
      have hc_ext_eq : ∀ x ∈ Set.Icc p q, H.graph.edgeMap e (c₀ - (x - p)) = γ x := by
        intro x hx
        have hnhds : (𝓝[Set.Ioo p q] x).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hpq.ne]; exact hx)
        have h1 : Tendsto (fun t ↦ H.graph.edgeMap e (c₀ - (t - p))) (𝓝[Set.Ioo p q] x)
            (𝓝 (H.graph.edgeMap e (c₀ - (x - p)))) :=
          (H.graph.continuous_edgeMap e).continuousAt.tendsto.comp (hc_tendsto x hx)
        have h2 : Tendsto γ (𝓝[Set.Ioo p q] x) (𝓝 (γ x)) :=
          (hcont_γ.continuousWithinAt ⟨hp.1.trans hx.1, hx.2.trans hq.2⟩).mono
            (fun t ht ↦ ⟨hp.1.trans ht.1.le, ht.2.le.trans hq.2⟩)
        have hev : (fun t ↦ H.graph.edgeMap e (c₀ - (t - p))) =ᶠ[𝓝[Set.Ioo p q] x] γ := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have hlin : c₀ - (t - p) = c t := by dsimp [c₀]; rw [hminus t ht]; ring
          rw [hlin, hc_eq t ht]
        exact tendsto_nhds_unique (h1.congr' hev) h2
      have hmap : ∀ t ∈ Set.Icc p q, c₀ - (t - p) ∈ Set.Icc 0 (H.graph.edgeLen e) := by
        intro t ht
        have hmem_oo : ∀ s ∈ Set.Ioo p q, c₀ - (s - p) ∈ Set.Icc 0 (H.graph.edgeLen e) := by
          intro s hs
          have hlin : c₀ - (s - p) = c s := by dsimp [c₀]; rw [hminus s hs]; ring
          rw [hlin]; exact ⟨(hc_mem s hs).1.le, (hc_mem s hs).2.le⟩
        have hnhds : (𝓝[Set.Ioo p q] t).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hpq.ne]; exact ht)
        exact isClosed_Icc.mem_of_tendsto (hc_tendsto t ht)
          (by filter_upwards [self_mem_nhdsWithin] with s hs; exact hmem_oo s hs)
      obtain ⟨hPA, hslope⟩ :=
        isPiecewiseIntegralAffineOnIcc_comp_sub' hpq (hF.1.1 e) (hF.2.1 e) hmap
      have hcongr : ∀ t ∈ Set.Icc p q, (F ∘ γ) t = F (H.graph.edgeMap e (c₀ - (t - p))) := by
        intro t ht; dsimp only [Function.comp_apply]; rw [hc_ext_eq t ht]
      refine ⟨hPA.congr hcongr, fun t ht ↦ ?_⟩
      rw [rightSlopeOnIcc_congr hPA hcongr ht.1 ht.2]; exact hslope t ht
  have hLpos := H.graph.edgeLen_pos e
  obtain ⟨N, hN⟩ := exists_nat_gt ((v - u) / (H.graph.edgeLen e / 4))
  have hNpos : 0 < N := by
    by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0; subst h0
    have : (v - u) / (H.graph.edgeLen e / 4) < 0 := by simpa using hN
    linarith [div_pos (sub_pos.mpr huv) (by linarith : 0 < H.graph.edgeLen e / 4)]
  let step : ℝ := (v - u) / (N : ℝ)
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr huv) (Nat.cast_pos.mpr hNpos)
  have hstep_le : step ≤ H.graph.edgeLen e / 4 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hNpos)]
    have h1 := (div_lt_iff₀ (by linarith : 0 < H.graph.edgeLen e / 4)).mp hN
    linarith
  have hind : ∀ k : ℕ, k < N →
      IsPiecewiseAffineOnIcc u (u + (k + 1 : ℕ) * step) (F ∘ γ) ∧
        ∀ t ∈ Set.Ico u (u + (k + 1 : ℕ) * step),
          rightSlopeOnIcc u (u + (k + 1 : ℕ) * step) (F ∘ γ) t ∈ Set.range ((↑) : ℤ → ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hu1 : u < u + (1 : ℕ) * step := by push_cast; linarith
      have hq_le : u + (1 : ℕ) * step ≤ v := by
        push_cast
        have : step ≤ v - u := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr hNpos)]
          nlinarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hNpos]
        linarith
      exact hsmall u (u + (1 : ℕ) * step) hu1 (Set.left_mem_Icc.mpr huv.le)
        ⟨hu1.le, hq_le⟩ (by push_cast; linarith)
    | succ k ih =>
      intro hk
      have hsplit : u + (k + 1 : ℕ) * step ∈ Set.Ioo u (u + (k + 1 + 1 : ℕ) * step) := by
        push_cast
        constructor <;> nlinarith [show (0 : ℝ) ≤ (k : ℝ) by exact_mod_cast Nat.zero_le k]
      have hq_le : u + (k + 1 + 1 : ℕ) * step ≤ v := by
        have hkN : ((k + 1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
        calc u + (k + 1 + 1 : ℕ) * step ≤ u + (N : ℝ) * step := by
              nlinarith [mul_le_mul_of_nonneg_right hkN hstep_pos.le]
          _ = v := by dsimp [step]; field_simp [(Nat.cast_pos.mpr hNpos).ne']; ring
      refine isPiecewiseIntegralAffineOnIcc_of_split' hsplit (ih (Nat.lt_of_succ_lt hk)) ?_
      exact hsmall (u + (k + 1 : ℕ) * step) (u + (k + 1 + 1 : ℕ) * step) hsplit.2
        ⟨hsplit.1.le, hsplit.2.le.trans hq_le⟩
        ⟨(hsplit.1.trans hsplit.2).le, hq_le⟩ (by push_cast; linarith)
  have hend : u + ((N - 1 + 1 : ℕ) : ℝ) * step = v := by
    rw [Nat.sub_add_cancel hNpos]
    dsimp [step]; field_simp [(Nat.cast_pos.mpr hNpos).ne']; ring
  rw [← hend]; exact hind (N - 1) (Nat.sub_lt hNpos zero_lt_one)

/-- Pulling back a piecewise integral-affine function along an isometric curve whose interior
lies in a single open ray `r` produces a piecewise integral-affine function on `[u, v]`. -/
lemma isPiecewiseIntegralAffineOnIcc_of_openRay {H : TropicalCurve.{u}}
    {F : H.graph.Point → ℝ} (hF : H.graph.IsPiecewiseIntegralAffine F)
    (r : H.Ray) {u v : ℝ} (huv : u < v) {γ : ℝ → H.graph.Point}
    (hγ : ∀ s ∈ Set.Icc u v, ∀ t ∈ Set.Icc u v, dist (γ s) (γ t) = |t - s|)
    (hsub : ∀ t ∈ Set.Ioo u v, γ t ∈ H.graph.openRaySet r) :
    IsPiecewiseAffineOnIcc u v (F ∘ γ) ∧
      ∀ t ∈ Set.Ico u v, rightSlopeOnIcc u v (F ∘ γ) t ∈ Set.range ((↑) : ℤ → ℝ) := by
  classical
  have hcont_γ : ContinuousOn γ (Set.Icc u v) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε, hε, fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy; rw [dist_comm, hγ x hx y hy]; exact hxy
  let c : ℝ → ℝ := fun t ↦ if h : γ t ∈ H.graph.openRaySet r then (Classical.choose h).1 else 0
  have hc_mem : ∀ t ∈ Set.Ioo u v, 0 < c t := by
    intro t ht
    have hm := hsub t ht
    simp only [c, hm, ↓reduceDIte]; exact (Classical.choose hm).2
  have hc_eq : ∀ t ∈ Set.Ioo u v, H.graph.rayMap r (c t) = γ t := by
    intro t ht
    have hm := hsub t ht
    simp only [c, hm, ↓reduceDIte]
    rw [H.graph.rayMap_coe_Ioi r (Classical.choose hm)]
    exact Classical.choose_spec hm
  have hc_iso : ∀ s ∈ Set.Ioo u v, ∀ t ∈ Set.Ioo u v, |c t - c s| = |t - s| := by
    intro s hs t ht
    have hd := hγ s ⟨hs.1.le, hs.2.le⟩ t ⟨ht.1.le, ht.2.le⟩
    rw [← hc_eq s hs, ← hc_eq t ht,
      H.graph.dist_rayMap_eq_abs_sub r (hc_mem s hs).le (hc_mem t ht).le] at hd
    exact hd
  let m₀ := (u + v) / 2
  have hm₀ : m₀ ∈ Set.Ioo u v := ⟨by dsimp [m₀]; linarith, by dsimp [m₀]; linarith⟩
  have hsign : (∀ t ∈ Set.Ioo u v, c t = c m₀ + (t - m₀)) ∨
      (∀ t ∈ Set.Ioo u v, c t = c m₀ - (t - m₀)) := by
    let a₀ := u + (v - u) / 4
    let b₀ := v - (v - u) / 4
    have ha₀b₀ : a₀ < b₀ := by dsimp [a₀, b₀]; linarith
    have hsub0 : Set.Icc a₀ b₀ ⊆ Set.Ioo u v := fun t ht ↦
      ⟨by dsimp [a₀] at ht; linarith [ht.1], by dsimp [b₀] at ht; linarith [ht.2]⟩
    have hm₀0 : m₀ ∈ Set.Icc a₀ b₀ := ⟨by dsimp [m₀, a₀]; linarith, by dsimp [m₀, b₀]; linarith⟩
    rcases isometric_Icc_eq_add_or_sub' ha₀b₀
        (fun s hs t ht ↦ hc_iso s (hsub0 hs) t (hsub0 ht)) with h1 | h2
    · left; intro t ht
      let lo := min t a₀; let hi := max t b₀
      have hlohi : lo < hi := (min_le_right t a₀).trans_lt (ha₀b₀.trans_le (le_max_right t b₀))
      have hlo_u : u < lo := lt_min ht.1 (by dsimp [a₀]; linarith)
      have hhi_v : hi < v := max_lt ht.2 (by dsimp [b₀]; linarith)
      have hsub1 : Set.Icc lo hi ⊆ Set.Ioo u v := fun x hx ↦
        ⟨hlo_u.trans_le hx.1, hx.2.trans_lt hhi_v⟩
      rcases isometric_Icc_eq_add_or_sub' hlohi
          (fun s hs t' ht' ↦ hc_iso s (hsub1 hs) t' (hsub1 ht')) with h1' | h2'
      · have ht1 := h1' t ⟨min_le_left _ _, le_max_left _ _⟩
        have hm1 := h1' m₀ ⟨(min_le_right _ _).trans hm₀0.1, hm₀0.2.trans (le_max_right _ _)⟩
        linarith
      · exfalso
        have ha1 := h1 a₀ ⟨le_rfl, ha₀b₀.le⟩
        have hb1 := h1 b₀ ⟨ha₀b₀.le, le_rfl⟩
        have ha2 := h2' a₀ ⟨min_le_right _ _, ha₀b₀.le.trans (le_max_right _ _)⟩
        have hb2 := h2' b₀ ⟨(min_le_right _ _).trans ha₀b₀.le, le_max_right _ _⟩
        linarith
    · right; intro t ht
      let lo := min t a₀; let hi := max t b₀
      have hlohi : lo < hi := (min_le_right t a₀).trans_lt (ha₀b₀.trans_le (le_max_right t b₀))
      have hlo_u : u < lo := lt_min ht.1 (by dsimp [a₀]; linarith)
      have hhi_v : hi < v := max_lt ht.2 (by dsimp [b₀]; linarith)
      have hsub1 : Set.Icc lo hi ⊆ Set.Ioo u v := fun x hx ↦
        ⟨hlo_u.trans_le hx.1, hx.2.trans_lt hhi_v⟩
      rcases isometric_Icc_eq_add_or_sub' hlohi
          (fun s hs t' ht' ↦ hc_iso s (hsub1 hs) t' (hsub1 ht')) with h1' | h2'
      · exfalso
        have ha1 := h2 a₀ ⟨le_rfl, ha₀b₀.le⟩
        have hb1 := h2 b₀ ⟨ha₀b₀.le, le_rfl⟩
        have ha2 := h1' a₀ ⟨min_le_right _ _, ha₀b₀.le.trans (le_max_right _ _)⟩
        have hb2 := h1' b₀ ⟨(min_le_right _ _).trans ha₀b₀.le, le_max_right _ _⟩
        linarith
      · have ht2 := h2' t ⟨min_le_left _ _, le_max_left _ _⟩
        have hm2 := h2' m₀ ⟨(min_le_right _ _).trans hm₀0.1, hm₀0.2.trans (le_max_right _ _)⟩
        linarith
  obtain ⟨R_F, hR_F, hPA_F, m_F, c_F, htail_F⟩ := hF.1.2 r
  obtain ⟨km, hkm⟩ := hF.2.2 r R_F hR_F
  have hm_eq : rightSlopeOnIci (fun s ↦ F (H.graph.rayMap r s)) R_F = m_F :=
    rightSlopeOnIcc_eq_of_eq_mul_add hR_F (le_max_right 1 (R_F + 1)) le_rfl (by linarith)
      fun s hs ↦ htail_F s hs.1
  have hray_Icc : ∀ M : ℝ, R_F < M →
      IsPiecewiseAffineOnIcc 0 M (fun s ↦ F (H.graph.rayMap r s)) ∧
        ∀ t ∈ Set.Ico 0 M,
          rightSlopeOnIcc 0 M (fun s ↦ F (H.graph.rayMap r s)) t ∈ Set.range ((↑) : ℤ → ℝ) := by
    intro M hRM
    have htail_PA : IsPiecewiseAffineOnIcc R_F M (fun s ↦ F (H.graph.rayMap r s)) ∧
        ∀ t ∈ Set.Ico R_F M,
          rightSlopeOnIcc R_F M (fun s ↦ F (H.graph.rayMap r s)) t ∈ Set.range ((↑) : ℤ → ℝ) := by
      refine ⟨⟨(((continuous_const (y := m_F)).mul continuous_id).add
          (continuous_const (y := c_F))).continuousOn.congr
            (fun s hs ↦ by dsimp; exact htail_F s hs.1),
          ∅, by simp, fun p q hRp hpq hqM _ ↦
            ⟨m_F, c_F, fun s hs ↦ htail_F s (hRp.trans hs.1)⟩⟩, fun t ht ↦ ⟨km, ?_⟩⟩
      rw [hkm, hm_eq]
      exact (rightSlopeOnIcc_eq_of_eq_mul_add ht.1 le_rfl le_rfl (by linarith [ht.2])
        fun s hs ↦ htail_F s (ht.1.trans hs.1)).symm
    rcases eq_or_lt_of_le hR_F with rfl | hR_pos
    · exact htail_PA
    · refine isPiecewiseIntegralAffineOnIcc_of_split' ⟨hR_pos, hRM⟩ ⟨hPA_F, fun t ht ↦ ?_⟩ htail_PA
      rw [← rightSlopeOnIci_eq_Icc (hF.1.2 r) ht.1 ht.2]
      exact hF.2.2 r t ht.1
  rcases hsign with hplus | hminus
  · let c₀ := c m₀ + (u - m₀)
    have hc_tendsto : ∀ x ∈ Set.Icc u v,
        Tendsto (fun t ↦ c₀ + (t - u)) (𝓝[Set.Ioo u v] x) (𝓝 (c₀ + (x - u))) := fun x _ ↦
      (ContinuousAt.tendsto (f := fun t ↦ c₀ + (t - u)) (x := x) (by fun_prop)).mono_left
        nhdsWithin_le_nhds
    have hc_ext_eq : ∀ x ∈ Set.Icc u v, H.graph.rayMap r (c₀ + (x - u)) = γ x := by
      intro x hx
      have hnhds : (𝓝[Set.Ioo u v] x).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo huv.ne]; exact hx)
      have h1 : Tendsto (fun t ↦ H.graph.rayMap r (c₀ + (t - u))) (𝓝[Set.Ioo u v] x)
          (𝓝 (H.graph.rayMap r (c₀ + (x - u)))) :=
        (H.graph.continuous_rayMap r).continuousAt.tendsto.comp (hc_tendsto x hx)
      have h2 : Tendsto γ (𝓝[Set.Ioo u v] x) (𝓝 (γ x)) :=
        (hcont_γ.continuousWithinAt hx).mono Set.Ioo_subset_Icc_self
      have hev : (fun t ↦ H.graph.rayMap r (c₀ + (t - u))) =ᶠ[𝓝[Set.Ioo u v] x] γ := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hlin : c₀ + (t - u) = c t := by dsimp [c₀]; rw [hplus t ht]; ring
        rw [hlin, hc_eq t ht]
      exact tendsto_nhds_unique (h1.congr' hev) h2
    let M := max (R_F + 1) (c₀ + (v - u) + 1)
    have hmap : ∀ t ∈ Set.Icc u v, c₀ + (t - u) ∈ Set.Icc 0 M := by
      intro t ht
      have hmem_oo : ∀ s ∈ Set.Ioo u v, c₀ + (s - u) ∈ Set.Icc 0 M := by
        intro s hs
        have hlin : c₀ + (s - u) = c s := by dsimp [c₀]; rw [hplus s hs]; ring
        refine ⟨hlin ▸ (hc_mem s hs).le, ?_⟩
        exact (by linarith [hs.2] : c₀ + (s - u) ≤ c₀ + (v - u) + 1).trans (le_max_right _ _)
      have hnhds : (𝓝[Set.Ioo u v] t).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo huv.ne]; exact ht)
      exact isClosed_Icc.mem_of_tendsto (hc_tendsto t ht)
        (by filter_upwards [self_mem_nhdsWithin] with s hs; exact hmem_oo s hs)
    obtain ⟨hPA0, hslope0⟩ := hray_Icc M (by linarith [le_max_left (R_F + 1) (c₀ + (v - u) + 1)])
    obtain ⟨hPA, hslope⟩ := isPiecewiseIntegralAffineOnIcc_comp_add' huv hPA0 hslope0 hmap
    have hcongr : ∀ t ∈ Set.Icc u v, (F ∘ γ) t = F (H.graph.rayMap r (c₀ + (t - u))) := by
      intro t ht; dsimp only [Function.comp_apply]; rw [hc_ext_eq t ht]
    refine ⟨hPA.congr hcongr, fun t ht ↦ ?_⟩
    rw [rightSlopeOnIcc_congr hPA hcongr ht.1 ht.2]; exact hslope t ht
  · let c₀ := c m₀ - (u - m₀)
    have hc_tendsto : ∀ x ∈ Set.Icc u v,
        Tendsto (fun t ↦ c₀ - (t - u)) (𝓝[Set.Ioo u v] x) (𝓝 (c₀ - (x - u))) := fun x _ ↦
      (ContinuousAt.tendsto (f := fun t ↦ c₀ - (t - u)) (x := x) (by fun_prop)).mono_left
        nhdsWithin_le_nhds
    have hc_ext_eq : ∀ x ∈ Set.Icc u v, H.graph.rayMap r (c₀ - (x - u)) = γ x := by
      intro x hx
      have hnhds : (𝓝[Set.Ioo u v] x).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo huv.ne]; exact hx)
      have h1 : Tendsto (fun t ↦ H.graph.rayMap r (c₀ - (t - u))) (𝓝[Set.Ioo u v] x)
          (𝓝 (H.graph.rayMap r (c₀ - (x - u)))) :=
        (H.graph.continuous_rayMap r).continuousAt.tendsto.comp (hc_tendsto x hx)
      have h2 : Tendsto γ (𝓝[Set.Ioo u v] x) (𝓝 (γ x)) :=
        (hcont_γ.continuousWithinAt hx).mono Set.Ioo_subset_Icc_self
      have hev : (fun t ↦ H.graph.rayMap r (c₀ - (t - u))) =ᶠ[𝓝[Set.Ioo u v] x] γ := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hlin : c₀ - (t - u) = c t := by dsimp [c₀]; rw [hminus t ht]; ring
        rw [hlin, hc_eq t ht]
      exact tendsto_nhds_unique (h1.congr' hev) h2
    let M := max (R_F + 1) (c₀ + 1)
    have hmap : ∀ t ∈ Set.Icc u v, c₀ - (t - u) ∈ Set.Icc 0 M := by
      intro t ht
      have hmem_oo : ∀ s ∈ Set.Ioo u v, c₀ - (s - u) ∈ Set.Icc 0 M := by
        intro s hs
        have hlin : c₀ - (s - u) = c s := by dsimp [c₀]; rw [hminus s hs]; ring
        refine ⟨hlin ▸ (hc_mem s hs).le, ?_⟩
        exact (by linarith [hs.1] : c₀ - (s - u) ≤ c₀ + 1).trans (le_max_right _ _)
      have hnhds : (𝓝[Set.Ioo u v] t).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo huv.ne]; exact ht)
      exact isClosed_Icc.mem_of_tendsto (hc_tendsto t ht)
        (by filter_upwards [self_mem_nhdsWithin] with s hs; exact hmem_oo s hs)
    obtain ⟨hPA0, hslope0⟩ := hray_Icc M (by linarith [le_max_left (R_F + 1) (c₀ + 1)])
    obtain ⟨hPA, hslope⟩ := isPiecewiseIntegralAffineOnIcc_comp_sub' huv hPA0 hslope0 hmap
    have hcongr : ∀ t ∈ Set.Icc u v, (F ∘ γ) t = F (H.graph.rayMap r (c₀ - (t - u))) := by
      intro t ht; dsimp only [Function.comp_apply]; rw [hc_ext_eq t ht]
    refine ⟨hPA.congr hcongr, fun t ht ↦ ?_⟩
    rw [rightSlopeOnIcc_congr hPA hcongr ht.1 ht.2]; exact hslope t ht

/-- A continuous curve on `(a, b)` that avoids all vertices of `H` lies entirely in a single
open bounded edge or a single open ray of `H`. -/
lemma openEdgeSet_or_openRaySet_of_Ioo_no_vertex {H : TropicalCurve.{u}}
    {a b : ℝ} (hab : a < b) {γ : ℝ → H.graph.Point}
    (hcont : ContinuousOn γ (Set.Ioo a b))
    (hsub : ∀ t ∈ Set.Ioo a b, ∀ v : H.V, γ t ≠ .vertex v) :
    (∃ e : H.BEdge, ∀ t ∈ Set.Ioo a b, γ t ∈ H.graph.openEdgeSet e) ∨
      (∃ r : H.Ray, ∀ t ∈ Set.Ioo a b, γ t ∈ H.graph.openRaySet r) := by
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hconn : IsConnected (Set.Ioo a b) := isConnected_Ioo hab
  have hopen_sub : ∀ {U : Set H.graph.Point}, IsOpen U →
      IsOpen {s ∈ Set.Ioo a b | γ s ∈ U} := fun hU ↦
    hcont.isOpen_inter_preimage isOpen_Ioo hU
  cases hmid_pt : γ ((a + b) / 2) with
  | vertex v => exact absurd hmid_pt (hsub ((a + b) / 2) hmid v)
  | edge e s₀ =>
    left; refine ⟨e, fun t ht ↦ ?_⟩
    by_contra hnot
    have hopen1 : IsOpen {s ∈ Set.Ioo a b | γ s ∈ H.graph.openEdgeSet e} :=
      hopen_sub (H.graph.isOpen_openEdgeSet e)
    have hopen2 : IsOpen {s ∈ Set.Ioo a b | γ s ∉ H.graph.openEdgeSet e} := by
      have : {s ∈ Set.Ioo a b | γ s ∉ H.graph.openEdgeSet e} =
          Set.Ioo a b ∩
            ((⋃ (e' : H.BEdge) (_ : e' ≠ e),
              {s ∈ Set.Ioo a b | γ s ∈ H.graph.openEdgeSet e'}) ∪
             (⋃ r' : H.Ray, {s ∈ Set.Ioo a b | γ s ∈ H.graph.openRaySet r'})) := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion]
        refine ⟨fun ⟨hs, hne⟩ ↦ ⟨hs, ?_⟩, fun ⟨hs, hor⟩ ↦ ⟨hs, fun h ↦ ?_⟩⟩
        · cases hγs : γ s with
          | vertex v => exact absurd hγs (hsub s hs v)
          | edge e' s' =>
            exact Or.inl ⟨e', fun h ↦ hne (h ▸ ⟨s', hγs.symm⟩), hs, ⟨s', rfl⟩⟩
          | ray r' s' => exact Or.inr ⟨r', hs, ⟨s', rfl⟩⟩
        · rcases h with ⟨t₁, ht₁⟩
          rcases hor with ⟨e', he'e, _, ⟨t₂, ht₂⟩⟩ | ⟨r', _, ⟨t₂, ht₂⟩⟩
          · rw [← ht₁] at ht₂; cases ht₂; exact he'e rfl
          · rw [← ht₁] at ht₂; cases ht₂
      rw [this]
      refine isOpen_Ioo.inter (IsOpen.union
        (isOpen_iUnion fun e' ↦ isOpen_iUnion fun _ ↦
          hopen_sub (H.graph.isOpen_openEdgeSet e'))
        (isOpen_iUnion fun r' ↦ hopen_sub (H.graph.isOpen_openRaySet r')))
    have hsub1 := hconn.isPreconnected.subset_left_of_subset_union hopen1 hopen2
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2)
      (fun s hs ↦ by_cases (fun h : γ s ∈ H.graph.openEdgeSet e ↦ Or.inl ⟨hs, h⟩)
        (fun h ↦ Or.inr ⟨hs, h⟩))
      ⟨(a + b) / 2, hmid, ⟨hmid, ⟨s₀, hmid_pt.symm⟩⟩⟩
    exact hnot (hsub1 ht).2
  | ray r s₀ =>
    right; refine ⟨r, fun t ht ↦ ?_⟩
    by_contra hnot
    have hopen1 : IsOpen {s ∈ Set.Ioo a b | γ s ∈ H.graph.openRaySet r} :=
      hopen_sub (H.graph.isOpen_openRaySet r)
    have hopen2 : IsOpen {s ∈ Set.Ioo a b | γ s ∉ H.graph.openRaySet r} := by
      have : {s ∈ Set.Ioo a b | γ s ∉ H.graph.openRaySet r} =
          Set.Ioo a b ∩
            ((⋃ e' : H.BEdge, {s ∈ Set.Ioo a b | γ s ∈ H.graph.openEdgeSet e'}) ∪
             (⋃ (r' : H.Ray) (_ : r' ≠ r),
              {s ∈ Set.Ioo a b | γ s ∈ H.graph.openRaySet r'})) := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion]
        refine ⟨fun ⟨hs, hne⟩ ↦ ⟨hs, ?_⟩, fun ⟨hs, hor⟩ ↦ ⟨hs, fun h ↦ ?_⟩⟩
        · cases hγs : γ s with
          | vertex v => exact absurd hγs (hsub s hs v)
          | edge e' s' => exact Or.inl ⟨e', hs, ⟨s', rfl⟩⟩
          | ray r' s' =>
            exact Or.inr ⟨r', fun h ↦ hne (h ▸ ⟨s', hγs.symm⟩), hs, ⟨s', rfl⟩⟩
        · rcases h with ⟨t₁, ht₁⟩
          rcases hor with ⟨e', _, ⟨t₂, ht₂⟩⟩ | ⟨r', hr'r, _, ⟨t₂, ht₂⟩⟩
          · rw [← ht₁] at ht₂; cases ht₂
          · rw [← ht₁] at ht₂; cases ht₂; exact hr'r rfl
      rw [this]
      refine isOpen_Ioo.inter (IsOpen.union
        (isOpen_iUnion fun e' ↦ hopen_sub (H.graph.isOpen_openEdgeSet e'))
        (isOpen_iUnion fun r' ↦ isOpen_iUnion fun _ ↦
          hopen_sub (H.graph.isOpen_openRaySet r')))
    have hsub1 := hconn.isPreconnected.subset_left_of_subset_union hopen1 hopen2
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2)
      (fun s hs ↦ by_cases (fun h : γ s ∈ H.graph.openRaySet r ↦ Or.inl ⟨hs, h⟩)
        (fun h ↦ Or.inr ⟨hs, h⟩))
      ⟨(a + b) / 2, hmid, ⟨hmid, ⟨s₀, hmid_pt.symm⟩⟩⟩
    exact hnot (hsub1 ht).2

end MetricGraphDist

end Papers.arxiv_2304_03508
