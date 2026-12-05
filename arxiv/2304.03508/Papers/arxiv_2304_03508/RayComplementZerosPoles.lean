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

public import Papers.arxiv_2304_03508.PullbackGenerators
public import Papers.arxiv_2304_03508.MidpointRefinement

/-!
# Zero, Pole, Boundary, and Constant-Slope Characterization of Ray-Complement Moves

This module proves the complete Claim 3.8 characterization of the inverted
ray-complement chip-firing move
$F = \psi(\mathrm{CF}(\Gamma_1 \setminus (y, x], \infty))^{\odot(-1)}$ for a point at infinity
$x = \infty_r \in \Gamma_{1\infty}$ under an injective $\boldsymbol{T}$-algebra homomorphism
$\psi : \mathrm{Rat}(\Gamma_1) \hookrightarrow \mathrm{Rat}(\Gamma_2)$:

1. `IsValidCfRayComplementLevel ψ r t₁ ht₁` holds;
2. the zeros of $F$ (`NonzeroRat.IsZeroAt`) are precisely the boundary points
   $\partial \{z' \in \Gamma_2 \mid F(z') = 0\}$;
3. the poles of $F$ (`NonzeroRat.IsPoleAt`) are precisely $\mathrm{Max}'_x$;
4. from each boundary point $b' \in \partial \{z' \mid F(z') = 0\}$, $F$ increases with a constant
   strictly positive integer slope along the unique incident ray leading to its pole in
   $\mathrm{Max}'_x$.

All results are proved under standard Lean axioms.

## Main declarations

- `claim38_rayComplement_zeros_and_poles`: Full zero, pole, boundary, and constant-slope
  characterization of Claim 3.8.

## Source correspondence

- `main.tex` (`arXiv:2304.03508`):
  - `claim38_rayComplement_zeros_and_poles`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03508

open MaxTropical MetricGraph Topology Filter

universe u v

/-! ### 1. Local Outgoing Slope Computations at Finite Points -/

section LocalOutgoingSlopes

variable {Γ : TropicalCurve.{v}}

/-- Evaluating `f.sumOutgoingSlopesFinite p` by verifying the slope sum on every loopless
subdivision realizing `p` as a vertex. -/
private lemma sumOutgoingSlopesFinite_eq_of_forall_subdivision (f : NonzeroRat Γ)
    (p : Γ.graph.Point) {k : ℤ}
    (h : ∀ (S : Γ.Subdivision) (v : S.model.V) [DecidableEq S.model.V],
      S.pointIso (.vertex v) = p →
      (∑ e ∈ Finset.univ.filter (fun e : S.model.BEdge ↦ S.model.graph.src e = v),
          Int.floor (rightSlopeOnIcc 0 (S.model.graph.edgeLen e)
            (fun t ↦ f.toFun (S.pointIso (S.model.graph.edgeMap e t))) 0)) +
        (∑ e ∈ Finset.univ.filter (fun e : S.model.BEdge ↦ S.model.graph.tgt e = v),
          Int.floor (-leftSlopeOnIcc 0 (S.model.graph.edgeLen e)
            (fun t ↦ f.toFun (S.pointIso (S.model.graph.edgeMap e t)))
            (S.model.graph.edgeLen e))) +
        (∑ r ∈ Finset.univ.filter (fun r : S.model.Ray ↦ S.model.graph.rayOrigin r = v),
          Int.floor (rightSlopeOnIci
            (fun t ↦ f.toFun (S.pointIso (S.model.graph.rayMap r t))) 0)) = k) :
    f.sumOutgoingSlopesFinite p = k := by
  classical
  let S := Classical.choose (Γ.exists_loopless_subdivision_containing {p})
  let hS := Classical.choose_spec (Γ.exists_loopless_subdivision_containing {p})
  let v : S.model.V := Classical.choose (hS p (Finset.mem_singleton_self p))
  have hv : S.pointIso (.vertex v) = p :=
    Classical.choose_spec (hS p (Finset.mem_singleton_self p))
  exact h S v hv

/-- If a nonzero rational function vanishes identically on a positive-radius open ball around
a finite point `p`, then its sum of outgoing slopes at `p` is `0`. -/
private lemma sumOutgoingSlopesFinite_eq_zero_of_ball_eq_zero (f : NonzeroRat Γ)
    {p : Γ.graph.Point} {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ q ∈ Metric.ball p δ, f.toFun q = 0) :
    f.sumOutgoingSlopesFinite p = 0 := by
  apply sumOutgoingSlopesFinite_eq_of_forall_subdivision
  intro S v _ hv
  have hfp : f.toFun p = 0 := hball p (Metric.mem_ball_self hδ)
  have h1 : ∀ e ∈ Finset.univ.filter (fun e : S.model.BEdge ↦ S.model.graph.src e = v),
      Int.floor (rightSlopeOnIcc 0 (S.model.graph.edgeLen e)
        (fun t ↦ f.toFun (S.pointIso (S.model.graph.edgeMap e t))) 0) = 0 := by
    intro e he
    have hsrc : S.model.graph.src e = v := (Finset.mem_filter.mp he).2
    have hL : 0 < S.model.graph.edgeLen e := S.model.graph.edgeLen_pos e
    have hslope : rightSlopeOnIcc 0 (S.model.graph.edgeLen e)
        (fun t ↦ f.toFun (S.pointIso (S.model.graph.edgeMap e t))) 0 = 0 := by
      refine rightSlopeOnIcc_eq_of_affine le_rfl hL (half_pos hδ) fun s hs ↦ ?_
      have hd : dist (S.pointIso (S.model.graph.edgeMap e s)) p < δ := by
        rw [← hv, S.pointIso.dist_eq, ← hsrc, ← S.model.graph.edgeMap_zero e]
        have hle := S.model.graph.dist_edgeMap_le e s 0
        rw [zero_sub, abs_neg, abs_of_nonneg hs.1] at hle
        exact hle.trans_lt (by linarith [hs.2, min_le_right (S.model.graph.edgeLen e) (0 + δ / 2)])
      rw [hball _ hd, S.model.graph.edgeMap_zero, hsrc, hv, hfp, zero_mul, add_zero]
    rw [hslope, Int.floor_zero]
  have h2 : ∀ e ∈ Finset.univ.filter (fun e : S.model.BEdge ↦ S.model.graph.tgt e = v),
      Int.floor (-leftSlopeOnIcc 0 (S.model.graph.edgeLen e)
        (fun t ↦ f.toFun (S.pointIso (S.model.graph.edgeMap e t)))
        (S.model.graph.edgeLen e)) = 0 := by
    intro e he
    have htgt : S.model.graph.tgt e = v := (Finset.mem_filter.mp he).2
    have hL : 0 < S.model.graph.edgeLen e := S.model.graph.edgeLen_pos e
    have hslope : leftSlopeOnIcc 0 (S.model.graph.edgeLen e)
        (fun t ↦ f.toFun (S.pointIso (S.model.graph.edgeMap e t)))
        (S.model.graph.edgeLen e) = 0 := by
      refine leftSlopeOnIcc_eq_of_affine hL le_rfl (half_pos hδ) fun s hs ↦ ?_
      have hd : dist (S.pointIso (S.model.graph.edgeMap e s)) p < δ := by
        rw [← hv, S.pointIso.dist_eq, ← htgt, ← S.model.graph.edgeMap_edgeLen e]
        have hle := S.model.graph.dist_edgeMap_le e s (S.model.graph.edgeLen e)
        rw [abs_of_nonneg (sub_nonneg.mpr hs.2)] at hle
        have hge := (le_max_right (0 : ℝ) (S.model.graph.edgeLen e - δ / 2)).trans hs.1
        linarith
      rw [hball _ hd, S.model.graph.edgeMap_edgeLen, htgt, hv, hfp, zero_mul, add_zero]
    rw [hslope, neg_zero, Int.floor_zero]
  have h3 : ∀ r ∈ Finset.univ.filter (fun r : S.model.Ray ↦ S.model.graph.rayOrigin r = v),
      Int.floor (rightSlopeOnIci
        (fun t ↦ f.toFun (S.pointIso (S.model.graph.rayMap r t))) 0) = 0 := by
    intro r hr
    have horg : S.model.graph.rayOrigin r = v := (Finset.mem_filter.mp hr).2
    have hslope : rightSlopeOnIci
        (fun t ↦ f.toFun (S.pointIso (S.model.graph.rayMap r t))) 0 = 0 := by
      rw [rightSlopeOnIci_def]
      refine rightSlopeOnIcc_eq_of_affine le_rfl (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
        (half_pos hδ) fun s hs ↦ ?_
      have hd : dist (S.pointIso (S.model.graph.rayMap r s)) p < δ := by
        rw [← hv, S.pointIso.dist_eq, ← horg, ← S.model.graph.rayMap_zero r]
        have hle := S.model.graph.dist_rayMap_le r s 0
        rw [zero_sub, abs_neg, abs_of_nonneg hs.1] at hle
        exact hle.trans_lt (by linarith [hs.2, min_le_right (max (1 : ℝ) (0 + 1)) (0 + δ / 2)])
      rw [hball _ hd, S.model.graph.rayMap_zero, horg, hv, hfp, zero_mul, add_zero]
    rw [hslope, Int.floor_zero]
  rw [Finset.sum_eq_zero h1, Finset.sum_eq_zero h2, Finset.sum_eq_zero h3, add_zero, add_zero]

/-- At an interior ray point `p = Γ.graph.rayMap r₀ t₀` (`t₀ > 0`), if `f.toFun` has constant
integer outgoing slopes `m_pos` in the `+r₀` direction and `m_neg` in the `-r₀` direction on
`[t₀ - δ, t₀ + δ]`, then `f.sumOutgoingSlopesFinite p = m_pos + m_neg`. -/
private lemma sumOutgoingSlopesFinite_rayMap_of_two_sided_affine (f : NonzeroRat Γ)
    (r₀ : Γ.Ray) {t₀ δ : ℝ} (ht₀ : 0 < t₀) (hδ : 0 < δ) (hδ_le : δ ≤ t₀ / 2)
    (m_pos m_neg : ℤ)
    (hpos : ∀ s ∈ Set.Icc 0 δ,
      f.toFun (Γ.graph.rayMap r₀ (t₀ + s)) =
        f.toFun (Γ.graph.rayMap r₀ t₀) + (m_pos : ℝ) * s)
    (hneg : ∀ s ∈ Set.Icc 0 δ,
      f.toFun (Γ.graph.rayMap r₀ (t₀ - s)) =
        f.toFun (Γ.graph.rayMap r₀ t₀) + (m_neg : ℝ) * s) :
    f.sumOutgoingSlopesFinite (Γ.graph.rayMap r₀ t₀) = m_pos + m_neg := by
  let p : Γ.graph.Point := Γ.graph.rayMap r₀ t₀
  apply sumOutgoingSlopesFinite_eq_of_forall_subdivision
  intro S v _ hv
  classical
  let H := S.model
  let ι := S.pointIso
  -- Choose `η > 0` strictly smaller than `δ` and half of every bounded edge length of `H`.
  have hη_ex : ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧ ∀ e : H.BEdge, 2 * η < H.graph.edgeLen e := by
    by_cases hne : (Finset.univ : Finset H.BEdge).Nonempty
    · let mL := (Finset.univ : Finset H.BEdge).inf' hne (fun e ↦ H.graph.edgeLen e)
      have hmL_pos : 0 < mL := (Finset.lt_inf'_iff hne).mpr fun e _ ↦ H.graph.edgeLen_pos e
      refine ⟨min δ (mL / 4), lt_min hδ (by linarith), min_le_left _ _, fun e ↦ ?_⟩
      have he : mL ≤ H.graph.edgeLen e := Finset.inf'_le _ (Finset.mem_univ e)
      linarith [min_le_right δ (mL / 4)]
    · refine ⟨δ, hδ, le_rfl, fun e ↦ absurd ⟨e, Finset.mem_univ e⟩ hne⟩
  obtain ⟨η, hη_pos, hη_le_δ, hη_edge⟩ := hη_ex
  have hη_lt_t0 : η < t₀ := by linarith
  -- Parameterize the incident half-edges of `v` in `H`.
  let Inc := {e : H.BEdge // H.graph.src e = v} ⊕
    ({e : H.BEdge // H.graph.tgt e = v} ⊕ {r : H.Ray // H.graph.rayOrigin r = v})
  let γ : Inc → ℝ → H.graph.Point
    | .inl e, s => H.graph.edgeMap e.1 s
    | .inr (.inl e), s => H.graph.edgeMap e.1 (H.graph.edgeLen e.1 - s)
    | .inr (.inr r), s => H.graph.rayMap r.1 s
  let w : Inc → ℤ
    | .inl e => Int.floor (rightSlopeOnIcc 0 (H.graph.edgeLen e.1)
        (fun t ↦ f.toFun (ι (H.graph.edgeMap e.1 t))) 0)
    | .inr (.inl e) => Int.floor (-leftSlopeOnIcc 0 (H.graph.edgeLen e.1)
        (fun t ↦ f.toFun (ι (H.graph.edgeMap e.1 t))) (H.graph.edgeLen e.1))
    | .inr (.inr r) => Int.floor (rightSlopeOnIci
        (fun t ↦ f.toFun (ι (H.graph.rayMap r.1 t))) 0)
  -- Identify the three-term slope sum with `∑ i : Inc, w i`.
  have hsum_eq :
      (∑ e ∈ Finset.univ.filter (fun e : H.BEdge ↦ H.graph.src e = v),
          Int.floor (rightSlopeOnIcc 0 (H.graph.edgeLen e)
            (fun t ↦ f.toFun (ι (H.graph.edgeMap e t))) 0)) +
        (∑ e ∈ Finset.univ.filter (fun e : H.BEdge ↦ H.graph.tgt e = v),
          Int.floor (-leftSlopeOnIcc 0 (H.graph.edgeLen e)
            (fun t ↦ f.toFun (ι (H.graph.edgeMap e t))) (H.graph.edgeLen e))) +
        (∑ r ∈ Finset.univ.filter (fun r : H.Ray ↦ H.graph.rayOrigin r = v),
          Int.floor (rightSlopeOnIci
            (fun t ↦ f.toFun (ι (H.graph.rayMap r t))) 0)) =
        ∑ i : Inc, w i := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
    congr 1
    · exact Finset.sum_subtype (p := fun e : H.BEdge ↦ H.graph.src e = v)
        (Finset.univ.filter (fun e : H.BEdge ↦ H.graph.src e = v)) (by intro e; simp)
        (fun e ↦ Int.floor (rightSlopeOnIcc 0 (H.graph.edgeLen e)
          (fun t ↦ f.toFun (ι (H.graph.edgeMap e t))) 0))
    · congr 1
      · exact Finset.sum_subtype (p := fun e : H.BEdge ↦ H.graph.tgt e = v)
          (Finset.univ.filter (fun e : H.BEdge ↦ H.graph.tgt e = v)) (by intro e; simp)
          (fun e ↦ Int.floor (-leftSlopeOnIcc 0 (H.graph.edgeLen e)
            (fun t ↦ f.toFun (ι (H.graph.edgeMap e t))) (H.graph.edgeLen e)))
      · exact Finset.sum_subtype (p := fun r : H.Ray ↦ H.graph.rayOrigin r = v)
          (Finset.univ.filter (fun r : H.Ray ↦ H.graph.rayOrigin r = v)) (by intro r; simp)
          (fun r ↦ Int.floor (rightSlopeOnIci
            (fun t ↦ f.toFun (ι (H.graph.rayMap r t))) 0))
  -- Distance properties along each incident half-edge for `s ∈ [0, η]`.
  have hγ_dist0 : ∀ (i : Inc) {s : ℝ}, 0 ≤ s → s ≤ η →
      dist (.vertex v : H.graph.Point) (γ i s) = s := by
    intro i s hs0 hsη
    cases i with
    | inl e =>
      have hL := hη_edge e.1
      have hv0 : (.vertex v : H.graph.Point) = H.graph.edgeMap e.1 0 := by
        rw [H.graph.edgeMap_zero e.1, e.2]
      dsimp only [γ]
      rw [hv0, H.graph.dist_edgeMap_eq_abs_sub_of_le_half e.1
        ⟨le_rfl, (H.graph.edgeLen_pos e.1).le⟩ ⟨hs0, by linarith⟩
        (by rw [sub_zero, abs_of_nonneg hs0]; linarith), sub_zero, abs_of_nonneg hs0]
    | inr i =>
      cases i with
      | inl e =>
        have hL := hη_edge e.1
        have hvL : (.vertex v : H.graph.Point) = H.graph.edgeMap e.1 (H.graph.edgeLen e.1) := by
          rw [H.graph.edgeMap_edgeLen e.1, e.2]
        dsimp only [γ]
        rw [hvL, H.graph.dist_edgeMap_eq_abs_sub_of_le_half e.1
          ⟨(H.graph.edgeLen_pos e.1).le, le_rfl⟩ ⟨by linarith, by linarith⟩
          (by rw [show H.graph.edgeLen e.1 - s - H.graph.edgeLen e.1 = -s by ring,
            abs_neg, abs_of_nonneg hs0]; linarith)]
        rw [show H.graph.edgeLen e.1 - s - H.graph.edgeLen e.1 = -s by ring,
          abs_neg, abs_of_nonneg hs0]
      | inr r =>
        have hv0 : (.vertex v : H.graph.Point) = H.graph.rayMap r.1 0 := by
          rw [H.graph.rayMap_zero r.1, r.2]
        dsimp only [γ]
        rw [hv0, H.graph.dist_rayMap_eq_abs_sub r.1 le_rfl hs0, sub_zero, abs_of_nonneg hs0]
  have hγ_distη : ∀ (i : Inc) {s : ℝ}, 0 ≤ s → s ≤ η → dist (γ i s) (γ i η) = η - s := by
    intro i s hs0 hsη
    cases i with
    | inl e =>
      have hL := hη_edge e.1
      rw [H.graph.dist_edgeMap_eq_abs_sub_of_le_half e.1 ⟨hs0, by linarith⟩
        ⟨hη_pos.le, by linarith⟩ (by rw [abs_of_nonneg (sub_nonneg.mpr hsη)]; linarith),
        abs_of_nonneg (sub_nonneg.mpr hsη)]
    | inr i =>
      cases i with
      | inl e =>
        have hL := hη_edge e.1
        rw [H.graph.dist_edgeMap_eq_abs_sub_of_le_half e.1 ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩
          (by rw [show H.graph.edgeLen e.1 - η - (H.graph.edgeLen e.1 - s) = -(η - s) by ring,
            abs_neg, abs_of_nonneg (sub_nonneg.mpr hsη)]; linarith)]
        rw [show H.graph.edgeLen e.1 - η - (H.graph.edgeLen e.1 - s) = -(η - s) by ring,
          abs_neg, abs_of_nonneg (sub_nonneg.mpr hsη)]
      | inr r =>
        rw [H.graph.dist_rayMap_eq_abs_sub r.1 hs0 hη_pos.le, abs_of_nonneg (sub_nonneg.mpr hsη)]
  -- Injectivity of `i ↦ γ i η` (using looplessness of `H`).
  have hγ_inj : Function.Injective (fun i : Inc ↦ γ i η) := by
    intro i j hij
    dsimp only at hij
    cases i with
    | inl e₁ =>
      cases j with
      | inl e₂ =>
        dsimp only [γ] at hij
        rw [H.graph.edgeMap_of_mem_Ioo e₁.1 ⟨hη_pos, by linarith [hη_edge e₁.1]⟩,
          H.graph.edgeMap_of_mem_Ioo e₂.1 ⟨hη_pos, by linarith [hη_edge e₂.1]⟩] at hij
        injection hij with he _
        exact congrArg Sum.inl (Subtype.ext he)
      | inr j =>
        cases j with
        | inl e₂ =>
          dsimp only [γ] at hij
          rw [H.graph.edgeMap_of_mem_Ioo e₁.1 ⟨hη_pos, by linarith [hη_edge e₁.1]⟩,
            H.graph.edgeMap_of_mem_Ioo e₂.1 ⟨by linarith [hη_edge e₂.1], by linarith⟩] at hij
          injection hij with he _
          exact absurd (e₁.2.trans e₂.2.symm) (he ▸ S.loopless e₁.1)
        | inr r₂ =>
          dsimp only [γ] at hij
          rw [H.graph.edgeMap_of_mem_Ioo e₁.1 ⟨hη_pos, by linarith [hη_edge e₁.1]⟩,
            H.graph.rayMap_of_pos r₂.1 hη_pos] at hij
          cases hij
    | inr i =>
      cases i with
      | inl e₁ =>
        cases j with
        | inl e₂ =>
          dsimp only [γ] at hij
          rw [H.graph.edgeMap_of_mem_Ioo e₁.1 ⟨by linarith [hη_edge e₁.1], by linarith⟩,
            H.graph.edgeMap_of_mem_Ioo e₂.1 ⟨hη_pos, by linarith [hη_edge e₂.1]⟩] at hij
          injection hij with he _
          exact absurd (e₂.2.trans e₁.2.symm) (he ▸ S.loopless e₂.1)
        | inr j =>
          cases j with
          | inl e₂ =>
            dsimp only [γ] at hij
            rw [H.graph.edgeMap_of_mem_Ioo e₁.1 ⟨by linarith [hη_edge e₁.1], by linarith⟩,
              H.graph.edgeMap_of_mem_Ioo e₂.1 ⟨by linarith [hη_edge e₂.1], by linarith⟩] at hij
            injection hij with he _
            exact congrArg (fun x ↦ Sum.inr (Sum.inl x)) (Subtype.ext he)
          | inr r₂ =>
            dsimp only [γ] at hij
            rw [H.graph.edgeMap_of_mem_Ioo e₁.1 ⟨by linarith [hη_edge e₁.1], by linarith⟩,
              H.graph.rayMap_of_pos r₂.1 hη_pos] at hij
            cases hij
      | inr r₁ =>
        cases j with
        | inl e₂ =>
          dsimp only [γ] at hij
          rw [H.graph.rayMap_of_pos r₁.1 hη_pos,
            H.graph.edgeMap_of_mem_Ioo e₂.1 ⟨hη_pos, by linarith [hη_edge e₂.1]⟩] at hij
          cases hij
        | inr j =>
          cases j with
          | inl e₂ =>
            dsimp only [γ] at hij
            rw [H.graph.rayMap_of_pos r₁.1 hη_pos,
              H.graph.edgeMap_of_mem_Ioo e₂.1 ⟨by linarith [hη_edge e₂.1], by linarith⟩] at hij
            cases hij
          | inr r₂ =>
            dsimp only [γ] at hij
            rw [H.graph.rayMap_of_pos r₁.1 hη_pos, H.graph.rayMap_of_pos r₂.1 hη_pos] at hij
            injection hij with hr _
            exact congrArg (fun x ↦ Sum.inr (Sum.inr x)) (Subtype.ext hr)
  -- Surjectivity of `i ↦ γ i η` onto the `η`-sphere around `.vertex v` in `H`.
  have hv_sep : ∀ w : H.V, w ≠ v → 2 * η ≤ dist (.vertex v : H.graph.Point) (.vertex w) :=
    fun w hw ↦ dist_vertex_ge_min_edgeLen (H := H) (2 * η) (by linarith)
      (fun e ↦ (hη_edge e).le) hw.symm
  have hγ_surj : ∀ q : H.graph.Point, dist (.vertex v : H.graph.Point) q = η →
      ∃ i : Inc, γ i η = q := by
    intro q hq
    cases q with
    | vertex w =>
      by_cases hw : w = v
      · subst hw; rw [dist_self] at hq; linarith
      · linarith [hv_sep w hw]
    | edge e s =>
      have hnot : (.vertex v : H.graph.Point) ∉ H.graph.openEdgeSet e := by
        intro hmem; obtain ⟨t, ht⟩ := (H.graph.mem_openEdgeSet_iff e).mp hmem; cases ht
      rw [← H.graph.edgeMap_coe_Ioo e s,
        dist_edgeMap_eq_min_of_notMem_openEdgeSet H.graph e s.2 hnot] at hq
      by_cases hsrc : H.graph.src e = v
      · have htgt : H.graph.tgt e ≠ v := fun h ↦ S.loopless e (hsrc.trans h.symm)
        have h2 : 2 * η ≤ dist (.vertex v : H.graph.Point) (.vertex (H.graph.tgt e)) +
            (H.graph.edgeLen e - s.1) := by linarith [hv_sep _ htgt, s.2.2]
        rw [hsrc, dist_self, zero_add] at hq
        have hs_eq : s.1 = η := by
          rcases min_cases s.1 (dist (.vertex v : H.graph.Point) (.vertex (H.graph.tgt e)) +
            (H.graph.edgeLen e - s.1)) with ⟨hm, _⟩ | ⟨hm, _⟩
          · linarith
          · linarith
        refine ⟨.inl ⟨e, hsrc⟩, ?_⟩
        change H.graph.edgeMap e η = .edge e s
        rw [← hs_eq, H.graph.edgeMap_coe_Ioo]
      · by_cases htgt : H.graph.tgt e = v
        · have h1 : 2 * η ≤ dist (.vertex v : H.graph.Point) (.vertex (H.graph.src e)) + s.1 := by
            linarith [hv_sep _ hsrc, s.2.1]
          rw [htgt, dist_self, zero_add] at hq
          have hs_eq : H.graph.edgeLen e - s.1 = η := by
            rcases min_cases (dist (.vertex v : H.graph.Point) (.vertex (H.graph.src e)) + s.1)
                (H.graph.edgeLen e - s.1) with ⟨hm, _⟩ | ⟨hm, _⟩
            · linarith
            · linarith
          refine ⟨.inr (.inl ⟨e, htgt⟩), ?_⟩
          change H.graph.edgeMap e (H.graph.edgeLen e - η) = .edge e s
          rw [show H.graph.edgeLen e - η = s.1 by linarith, H.graph.edgeMap_coe_Ioo]
        · have h1 : 2 * η ≤ dist (.vertex v : H.graph.Point) (.vertex (H.graph.src e)) + s.1 := by
            linarith [hv_sep _ hsrc, s.2.1]
          have h2 : 2 * η ≤ dist (.vertex v : H.graph.Point) (.vertex (H.graph.tgt e)) +
              (H.graph.edgeLen e - s.1) := by linarith [hv_sep _ htgt, s.2.2]
          linarith [le_min h1 h2]
    | ray r s =>
      have hnot : (.vertex v : H.graph.Point) ∉ H.graph.openRaySet r := by
        intro hmem; obtain ⟨t, ht⟩ := (H.graph.mem_openRaySet_iff r).mp hmem; cases ht
      rw [← H.graph.rayMap_coe_Ioi r s,
        dist_rayMap_of_notMem_openRaySet H (.vertex v) r hnot s.2.le] at hq
      by_cases horg : H.graph.rayOrigin r = v
      · rw [horg, dist_self, zero_add] at hq
        refine ⟨.inr (.inr ⟨r, horg⟩), ?_⟩
        change H.graph.rayMap r η = .ray r s
        rw [← hq, H.graph.rayMap_coe_Ioi]
      · linarith [hv_sep _ horg, show (0 : ℝ) < s.1 from s.2]
  -- Characterize the `s`-sphere around `p = Γ.graph.rayMap r₀ t₀` in `Γ` for `0 < s ≤ η`.
  have hv' : ι (.vertex v) = p := hv
  have hsphere_Γ : ∀ {s : ℝ} {y : Γ.graph.Point}, 0 < s → s ≤ η → dist p y = s →
      y = Γ.graph.rayMap r₀ (t₀ + s) ∨ y = Γ.graph.rayMap r₀ (t₀ - s) := by
    intro s y hs0 hsη hdy
    have hy_in : y ∈ Γ.graph.openRaySet r₀ := by
      by_contra hnot
      have hge := Γ.graph.le_dist_ray_of_notMem_openRaySet r₀ ⟨t₀, ht₀⟩ hnot
      rw [← Γ.graph.rayMap_of_pos r₀ ht₀] at hge
      change t₀ ≤ dist p y at hge
      linarith
    obtain ⟨u, rfl⟩ := (Γ.graph.mem_openRaySet_iff r₀).mp hy_in
    rw [← Γ.graph.rayMap_coe_Ioi r₀ u]
    have hd := Γ.graph.dist_rayMap_eq_abs_sub r₀ ht₀.le u.2.le
    rw [Γ.graph.rayMap_coe_Ioi r₀ u] at hd
    change dist p (.ray r₀ u) = |u.1 - t₀| at hd
    rw [hdy] at hd
    rcases abs_eq (by linarith : 0 ≤ s) |>.mp hd.symm with h | h
    · left; congr 1; linarith
    · right; congr 1; linarith
  -- Locate the unique two half-edges `i₊, i₋ : Inc` mapping to `t₀ + η` and `t₀ - η`.
  let y_pos : Γ.graph.Point := Γ.graph.rayMap r₀ (t₀ + η)
  let y_neg : Γ.graph.Point := Γ.graph.rayMap r₀ (t₀ - η)
  have hd_ypos : dist p y_pos = η := by
    rw [Γ.graph.dist_rayMap_eq_abs_sub r₀ ht₀.le (by linarith),
      show t₀ + η - t₀ = η by ring, abs_of_pos hη_pos]
  have hd_yneg : dist p y_neg = η := by
    rw [Γ.graph.dist_rayMap_eq_abs_sub r₀ ht₀.le (by linarith),
      show t₀ - η - t₀ = -η by ring, abs_neg, abs_of_pos hη_pos]
  obtain ⟨i_pos, hi_pos⟩ : ∃ i : Inc, ι (γ i η) = y_pos := by
    obtain ⟨i, hi⟩ := hγ_surj (ι.symm y_pos) (by
      rw [← ι.dist_eq, hv', ι.apply_symm_apply]; exact hd_ypos)
    exact ⟨i, by rw [hi, ι.apply_symm_apply]⟩
  obtain ⟨i_neg, hi_neg⟩ : ∃ i : Inc, ι (γ i η) = y_neg := by
    obtain ⟨i, hi⟩ := hγ_surj (ι.symm y_neg) (by
      rw [← ι.dist_eq, hv', ι.apply_symm_apply]; exact hd_yneg)
    exact ⟨i, by rw [hi, ι.apply_symm_apply]⟩
  have hi_ne : i_pos ≠ i_neg := by
    intro heq
    have hyeq : y_pos = y_neg := by rw [← hi_pos, heq, hi_neg]
    have := Γ.graph.injOn_rayMap_Ici r₀ (Set.mem_Ici.mpr (by linarith : 0 ≤ t₀ + η))
      (Set.mem_Ici.mpr (by linarith : 0 ≤ t₀ - η)) hyeq
    linarith
  have huniv : (Finset.univ : Finset Inc) = {i_pos, i_neg} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hd : dist p (ι (γ i η)) = η := by
      rw [← hv', ι.dist_eq, hγ_dist0 i hη_pos.le le_rfl]
    rcases hsphere_Γ hη_pos le_rfl hd with h | h
    · left; exact hγ_inj (ι.injective (h.trans hi_pos.symm))
    · right; exact hγ_inj (ι.injective (h.trans hi_neg.symm))
  -- Identify `ι (γ i_pos s)` and `ι (γ i_neg s)` on `[0, η]`.
  have hpath_pos : ∀ s ∈ Set.Icc 0 η, ι (γ i_pos s) = Γ.graph.rayMap r₀ (t₀ + s) := by
    intro s ⟨hs0, hsη⟩
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · have h0 : dist p (ι (γ i_pos 0)) = 0 := by
        rw [← hv', ι.dist_eq, hγ_dist0 i_pos le_rfl hη_pos.le]
      rw [add_zero]; exact (dist_eq_zero.mp h0).symm
    · have hd : dist p (ι (γ i_pos s)) = s := by
        rw [← hv', ι.dist_eq, hγ_dist0 i_pos hs0 hsη]
      rcases hsphere_Γ hs_pos hsη hd with h | h
      · exact h
      · exfalso
        have h1 : dist (ι (γ i_pos s)) y_pos = η - s := by
          rw [← hi_pos, ι.dist_eq, hγ_distη i_pos hs0 hsη]
        rw [h, Γ.graph.dist_rayMap_eq_abs_sub r₀ (by linarith) (by linarith),
          show t₀ + η - (t₀ - s) = η + s by ring, abs_of_pos (by linarith)] at h1
        linarith
  have hpath_neg : ∀ s ∈ Set.Icc 0 η, ι (γ i_neg s) = Γ.graph.rayMap r₀ (t₀ - s) := by
    intro s ⟨hs0, hsη⟩
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · have h0 : dist p (ι (γ i_neg 0)) = 0 := by
        rw [← hv', ι.dist_eq, hγ_dist0 i_neg le_rfl hη_pos.le]
      rw [sub_zero]; exact (dist_eq_zero.mp h0).symm
    · have hd : dist p (ι (γ i_neg s)) = s := by
        rw [← hv', ι.dist_eq, hγ_dist0 i_neg hs0 hsη]
      rcases hsphere_Γ hs_pos hsη hd with h | h
      · exfalso
        have h1 : dist (ι (γ i_neg s)) y_neg = η - s := by
          rw [← hi_neg, ι.dist_eq, hγ_distη i_neg hs0 hsη]
        rw [h, Γ.graph.dist_rayMap_eq_abs_sub r₀ (by linarith) (by linarith),
          show t₀ - η - (t₀ + s) = -(η + s) by ring, abs_neg, abs_of_pos (by linarith)] at h1
        linarith
      · exact h
  -- Compute the slope contribution `w i` from affine behavior along `γ i`.
  have hw_eq : ∀ (i : Inc) (m : ℤ),
      (∀ s ∈ Set.Icc 0 η, f.toFun (ι (γ i s)) = f.toFun p + (m : ℝ) * s) → w i = m := by
    intro i m hm
    cases i with
    | inl e =>
      have hL := S.model.graph.edgeLen_pos e.1
      have hslope : rightSlopeOnIcc 0 (H.graph.edgeLen e.1)
          (fun t ↦ f.toFun (ι (H.graph.edgeMap e.1 t))) 0 = (m : ℝ) := by
        refine rightSlopeOnIcc_eq_of_affine le_rfl hL hη_pos fun s hs ↦ ?_
        have hsη : s ≤ η := hs.2.trans (by linarith [min_le_right (H.graph.edgeLen e.1) (0 + η)])
        have h0 := hm 0 ⟨le_rfl, hη_pos.le⟩
        have hs' := hm s ⟨hs.1, hsη⟩
        dsimp only [γ] at h0 hs'
        rw [hs', h0]; ring
      change Int.floor (rightSlopeOnIcc 0 (H.graph.edgeLen e.1)
        (fun t ↦ f.toFun (ι (H.graph.edgeMap e.1 t))) 0) = m
      rw [hslope, Int.floor_intCast]
    | inr i =>
      cases i with
      | inl e =>
        have hL := S.model.graph.edgeLen_pos e.1
        have hslope : leftSlopeOnIcc 0 (H.graph.edgeLen e.1)
            (fun t ↦ f.toFun (ι (H.graph.edgeMap e.1 t))) (H.graph.edgeLen e.1) = -(m : ℝ) := by
          refine leftSlopeOnIcc_eq_of_affine hL le_rfl hη_pos fun u hu ↦ ?_
          have hu_ge : H.graph.edgeLen e.1 - η ≤ u :=
            (le_max_right (0 : ℝ) (H.graph.edgeLen e.1 - η)).trans hu.1
          have hs_mem : H.graph.edgeLen e.1 - u ∈ Set.Icc 0 η := ⟨by linarith [hu.2], by linarith⟩
          have h0 := hm 0 ⟨le_rfl, hη_pos.le⟩
          have hs' := hm (H.graph.edgeLen e.1 - u) hs_mem
          dsimp only [γ] at h0 hs'
          rw [sub_zero] at h0
          rw [show H.graph.edgeLen e.1 - (H.graph.edgeLen e.1 - u) = u by ring] at hs'
          rw [hs', h0]; ring
        change Int.floor (-leftSlopeOnIcc 0 (H.graph.edgeLen e.1)
          (fun t ↦ f.toFun (ι (H.graph.edgeMap e.1 t))) (H.graph.edgeLen e.1)) = m
        rw [hslope, neg_neg, Int.floor_intCast]
      | inr r =>
        have hslope : rightSlopeOnIci
            (fun t ↦ f.toFun (ι (H.graph.rayMap r.1 t))) 0 = (m : ℝ) := by
          rw [rightSlopeOnIci_def]
          refine rightSlopeOnIcc_eq_of_affine le_rfl
            (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) hη_pos fun s hs ↦ ?_
          have hsη : s ≤ η :=
            hs.2.trans (by linarith [min_le_right (max (1 : ℝ) (0 + 1)) (0 + η)])
          have h0 := hm 0 ⟨le_rfl, hη_pos.le⟩
          have hs' := hm s ⟨hs.1, hsη⟩
          dsimp only [γ] at h0 hs'
          rw [hs', h0]; ring
        change Int.floor (rightSlopeOnIci
          (fun t ↦ f.toFun (ι (H.graph.rayMap r.1 t))) 0) = m
        rw [hslope, Int.floor_intCast]
  have hw_pos : w i_pos = m_pos :=
    hw_eq i_pos m_pos fun s hs ↦ by
      rw [hpath_pos s hs]; exact hpos s ⟨hs.1, hs.2.trans hη_le_δ⟩
  have hw_neg : w i_neg = m_neg :=
    hw_eq i_neg m_neg fun s hs ↦ by
      rw [hpath_neg s hs]; exact hneg s ⟨hs.1, hs.2.trans hη_le_δ⟩
  rw [hsum_eq, huniv, Finset.sum_pair hi_ne, hw_pos, hw_neg]

end LocalOutgoingSlopes

/-! ### 2. Compact Core Upper Bound -/

section CompactCoreBound

/-- Any continuous real-valued function on `Γ.graph.Point` is bounded above on all vertices,
all bounded edges, and prescribed finite initial ray segments `[0, R r]`. -/
private lemma exists_upper_bound_on_compact_core (Γ : TropicalCurve.{v})
    {h : Γ.graph.Point → ℝ} (hh : Continuous h)
    (R : Γ.Ray → ℝ) (hR : ∀ r : Γ.Ray, 0 ≤ R r) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ v : Γ.V, h (.vertex v) ≤ M) ∧
      (∀ (e : Γ.BEdge) (s : ℝ), s ∈ Set.Icc 0 (Γ.graph.edgeLen e) →
        h (Γ.graph.edgeMap e s) ≤ M) ∧
      (∀ (r : Γ.Ray) (t : ℝ), t ∈ Set.Icc 0 (R r) →
        h (Γ.graph.rayMap r t) ≤ M) := by
  have hE : ∀ e : Γ.BEdge, ∃ M : ℝ,
      ∀ s ∈ Set.Icc 0 (Γ.graph.edgeLen e), h (Γ.graph.edgeMap e s) ≤ M := by
    intro e
    have hcomp : IsCompact (Set.Icc 0 (Γ.graph.edgeLen e)) := isCompact_Icc
    have hne : (Set.Icc 0 (Γ.graph.edgeLen e)).Nonempty :=
      ⟨0, le_rfl, (Γ.graph.edgeLen_pos e).le⟩
    obtain ⟨s₀, _, hs₀⟩ := hcomp.exists_isMaxOn hne
      (hh.comp (Γ.graph.continuous_edgeMap e)).continuousOn
    exact ⟨h (Γ.graph.edgeMap e s₀), fun s hs ↦ hs₀ hs⟩
  have hRay : ∀ r : Γ.Ray, ∃ M : ℝ,
      ∀ t ∈ Set.Icc 0 (R r), h (Γ.graph.rayMap r t) ≤ M := by
    intro r
    have hcomp : IsCompact (Set.Icc 0 (R r)) := isCompact_Icc
    have hne : (Set.Icc 0 (R r)).Nonempty := ⟨0, le_rfl, hR r⟩
    obtain ⟨t₀, _, ht₀⟩ := hcomp.exists_isMaxOn hne
      (hh.comp (Γ.graph.continuous_rayMap r)).continuousOn
    exact ⟨h (Γ.graph.rayMap r t₀), fun t ht ↦ ht₀ ht⟩
  let MV : ℝ := Finset.univ.sup' ⟨Classical.arbitrary Γ.V, Finset.mem_univ _⟩
    (fun v : Γ.V ↦ max 0 (h (.vertex v)))
  let ME : ℝ := Finset.univ.sum (fun e : Γ.BEdge ↦ max 0 (Classical.choose (hE e)))
  let MR : ℝ := Finset.univ.sum (fun r : Γ.Ray ↦ max 0 (Classical.choose (hRay r)))
  have hMV_nn : 0 ≤ MV :=
    (le_max_left 0 _).trans (Finset.le_sup' (fun v : Γ.V ↦ max 0 (h (.vertex v)))
      (Finset.mem_univ (Classical.arbitrary Γ.V)))
  have hME_nn : 0 ≤ ME := Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
  have hMR_nn : 0 ≤ MR := Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
  refine ⟨MV + ME + MR, by linarith, fun v ↦ ?_, fun e s hs ↦ ?_, fun r t ht ↦ ?_⟩
  · have hv : h (.vertex v) ≤ MV :=
      (le_max_right 0 _).trans (Finset.le_sup' (fun w : Γ.V ↦ max 0 (h (.vertex w)))
        (Finset.mem_univ v))
    linarith
  · have he : h (Γ.graph.edgeMap e s) ≤ ME :=
      ((Classical.choose_spec (hE e) s hs).trans (le_max_right 0 _)).trans
        (Finset.single_le_sum (fun e' _ ↦ le_max_left 0 (Classical.choose (hE e')))
          (Finset.mem_univ e))
    linarith
  · have hr : h (Γ.graph.rayMap r t) ≤ MR :=
      ((Classical.choose_spec (hRay r) t ht).trans (le_max_right 0 _)).trans
        (Finset.single_le_sum (fun r' _ ↦ le_max_left 0 (Classical.choose (hRay r')))
          (Finset.mem_univ r))
    linarith

end CompactCoreBound

/-! ### 3. Claim 3.8 Full Characterization -/

section Claim38

/-- Claim 3.8: For any $x = \infty_r \in \Gamma_{1\infty}$, there exists a finite
point $y = \mathrm{rayMap}(r, t_1)$ ($t_1 > 0$) on the unique edge incident to $x$ such that the
nonzero rational function $F = \psi(\mathrm{CF}(\Gamma_1 \setminus (y, x], \infty))^{\odot(-1)}$
satisfies:
1. `IsValidCfRayComplementLevel ψ r t₁ ht₁`;
2. its zeros (`NonzeroRat.IsZeroAt`) are precisely the boundary points
   `frontier {z' : Γ₂.ExtPoint | F.eval z' = 0}`;
3. its poles (`NonzeroRat.IsPoleAt`) are precisely `maxPrimeInfty ψ r`;
4. from each boundary point $b' \in \mathrm{frontier}\{z' \mid F(z') = 0\}$, $F$ has a constant
   strictly positive integer slope along the unique incident ray to its pole in `maxPrimeInfty ψ r`.
-/
theorem claim38_rayComplement_zeros_and_poles
    {Γ₁ : TropicalCurve.{u}} {Γ₂ : TropicalCurve.{v}}
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ) (r : Γ₁.Ray) :
    ∃ (t₁ : ℝ) (ht₁ : 0 < t₁) (g : NonzeroRat Γ₂),
      ψ (cfRayComplement Γ₁ r t₁ ht₁)⁻¹ = ⟨some g⟩ ∧
      IsValidCfRayComplementLevel ψ r t₁ ht₁ ∧
      (∀ x' : Γ₂.ExtPoint,
        g.IsZeroAt x' ↔ x' ∈ frontier {z' : Γ₂.ExtPoint | g.eval z' = 0}) ∧
      (∀ x' : Γ₂.ExtPoint,
        g.IsPoleAt x' ↔ x' ∈ maxPrimeInfty ψ r) ∧
      (∀ x' ∈ frontier {z' : Γ₂.ExtPoint | g.eval z' = 0},
        ∃ (r₂ : Γ₂.Ray) (b : ℝ) (d : ℕ), 0 < b ∧ 0 < d ∧
          x' = .finite (Γ₂.graph.rayMap r₂ b) ∧
          .infty r₂ ∈ maxPrimeInfty ψ r ∧
          ∀ t ≥ b, g.toFun (Γ₂.graph.rayMap r₂ t) = (d : ℝ) * (t - b)) := by
  classical
  -- Step 1: Start from an admissible base level `t₀ > 0`.
  obtain ⟨t₀, ht₀, hvalid₀⟩ := exists_cfRayComplement_affine_level ψ hψ r
  have hvalid_t0 : IsValidCfRayComplementLevel ψ r t₀ ht₀ := hvalid₀ t₀ ht₀ le_rfl
  have hne0 : ψ (cfRayComplement Γ₁ r t₀ ht₀)⁻¹ ≠ 0 := by
    intro h0
    have hinv0 : (cfRayComplement Γ₁ r t₀ ht₀)⁻¹ = 0 := hψ (h0.trans (map_zero ψ).symm)
    exact cfRayComplement_ne_zero Γ₁ r t₀ ht₀ (by simpa using congrArg (·⁻¹) hinv0)
  rcases hg0 : ψ (cfRayComplement Γ₁ r t₀ ht₀)⁻¹ with ⟨_ | g₀⟩
  · exact absurd hg0 hne0
  -- Step 2: Terminal affine ray cutoffs for `g₀` and compact-core upper bound `M`.
  let R_term : Γ₂.Ray → ℝ := fun r₂ ↦ Classical.choose (g₀.eventually_eq_rayTerminal r₂)
  have hR_term_spec : ∀ r₂ : Γ₂.Ray, 0 ≤ R_term r₂ ∧ ∀ t ≥ R_term r₂,
      g₀.toFun (Γ₂.graph.rayMap r₂ t) =
        (g₀.rayTerminalSlope r₂ : ℝ) * t + g₀.rayTerminalIntercept r₂ :=
    fun r₂ ↦ Classical.choose_spec (g₀.eventually_eq_rayTerminal r₂)
  let R₂ : Γ₂.Ray → ℝ := fun r₂ ↦ max 1 (R_term r₂)
  have hR₂_pos : ∀ r₂ : Γ₂.Ray, 0 < R₂ r₂ :=
    fun r₂ ↦ lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hR₂_ge : ∀ r₂ : Γ₂.Ray, R_term r₂ ≤ R₂ r₂ := fun r₂ ↦ le_max_right 1 _
  obtain ⟨M, hM_nn, hM_V, hM_E, hM_R⟩ :=
    exists_upper_bound_on_compact_core Γ₂ g₀.continuous R₂ (fun r₂ ↦ (hR₂_pos r₂).le)
  -- Step 3: Raise the level to `t₁ := t₀ + M + 1` so all non-tail values collapse to `0`.
  let Δ : ℝ := M + 1
  have hΔ_gt : M < Δ := by dsimp only [Δ]; linarith
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; linarith
  let t₁ : ℝ := t₀ + Δ
  have ht₁ : 0 < t₁ := by dsimp only [t₁]; linarith
  have hvalid₁ : IsValidCfRayComplementLevel ψ r t₁ ht₁ :=
    hvalid₀ t₁ ht₁ (by dsimp only [t₁]; linarith)
  have hne1 : ψ (cfRayComplement Γ₁ r t₁ ht₁)⁻¹ ≠ 0 := by
    intro h0
    have hinv0 : (cfRayComplement Γ₁ r t₁ ht₁)⁻¹ = 0 := hψ (h0.trans (map_zero ψ).symm)
    exact cfRayComplement_ne_zero Γ₁ r t₁ ht₁ (by simpa using congrArg (·⁻¹) hinv0)
  rcases hg1 : ψ (cfRayComplement Γ₁ r t₁ ht₁)⁻¹ with ⟨_ | g⟩
  · exact absurd hg1 hne1
  -- Step 4: Exact pointwise formula `g.toFun p = max 0 (g₀.toFun p - Δ)`.
  have hg_max : ∀ p : Γ₂.graph.Point, g.toFun p = max 0 (g₀.toFun p - Δ) := by
    intro p
    have hrel := congrArg ψ (cfRayComplement_inv_relation Γ₁ r ht₀
      (show t₀ ≤ t₁ by dsimp only [t₁]; linarith))
    rw [map_add ψ, map_smul ψ, map_one ψ, hg0, hg1] at hrel
    have he := congrArg (fun f : Rat Γ₂ ↦ f.eval (.finite p)) hrel
    rw [Rat.eval_add_finite, Rat.eval_smul_ofReal_finite, Rat.eval_one,
      Rat.eval_some, Rat.eval_some, NonzeroRat.eval_finite, NonzeroRat.eval_finite,
      show -(t₁ - t₀) = -Δ by dsimp only [t₁]; ring, ← EReal.coe_add, ← EReal.coe_zero] at he
    have hcoe : max ((-Δ + g₀.toFun p : ℝ) : EReal) ((0 : ℝ) : EReal) =
        ((max 0 (g₀.toFun p - Δ) : ℝ) : EReal) := by
      rcases le_total 0 (g₀.toFun p - Δ) with h | h
      · rw [max_eq_right h, max_eq_left (EReal.coe_le_coe_iff.mpr (by linarith))]
        congr 1; ring
      · rw [max_eq_left h, max_eq_right (EReal.coe_le_coe_iff.mpr (by linarith))]
    rw [hcoe, EReal.coe_eq_coe_iff] at he
    exact he.symm
  -- Step 5: Characterize `maxPrimeInfty ψ r` via `g₀.rayTerminalSlope`.
  have hmem_inf_iff : ∀ r₂ : Γ₂.Ray,
      (.infty r₂ : Γ₂.ExtPoint) ∈ maxPrimeInfty ψ r ↔ 0 < g₀.rayTerminalSlope r₂ := by
    intro r₂
    rw [← mem_maxPrimeInfty_iff ψ r t₀ ht₀ (.infty r₂), hg0, Rat.eval_some, NonzeroRat.eval_infty]
    have hnn : 0 ≤ g₀.eval (.infty r₂) := by
      have := hvalid_t0.1 (.infty r₂); rwa [hg0, Rat.eval_some] at this
    rw [NonzeroRat.eval_infty] at hnn
    split_ifs at hnn ⊢ with hpos hneg
    · exact ⟨fun _ ↦ hpos, fun _ ↦ rfl⟩
    · cases hnn
    · constructor
      · intro htop; cases htop
      · intro hpos'; exact absurd hpos' hpos
  have hslope_nn : ∀ r₂ : Γ₂.Ray, 0 ≤ g₀.rayTerminalSlope r₂ := by
    intro r₂
    by_contra hlt; push Not at hlt
    have hnn : 0 ≤ g₀.eval (.infty r₂) := by
      have := hvalid_t0.1 (.infty r₂); rwa [hg0, Rat.eval_some] at this
    rw [NonzeroRat.eval_infty, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hlt.le)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)] at hnn
    cases hnn
  have hnot_mem_finite : ∀ p : Γ₂.graph.Point, (.finite p : Γ₂.ExtPoint) ∉ maxPrimeInfty ψ r := by
    intro p hp
    rw [← mem_maxPrimeInfty_iff ψ r t₁ ht₁ (.finite p), hg1, Rat.eval_some,
      NonzeroRat.eval_finite] at hp
    cases hp
  -- Step 6: Define ray slopes `d_ray r₂` and transition points `b_ray r₂ > R₂ r₂ > 0`.
  let d_ray : Γ₂.Ray → ℕ := fun r₂ ↦ (g₀.rayTerminalSlope r₂).toNat
  let b_ray : Γ₂.Ray → ℝ := fun r₂ ↦
    (Δ - g₀.rayTerminalIntercept r₂) / (d_ray r₂ : ℝ)
  have hd_pos : ∀ r₂ : Γ₂.Ray, (.infty r₂ : Γ₂.ExtPoint) ∈ maxPrimeInfty ψ r → 0 < d_ray r₂ := by
    intro r₂ hr₂
    have hpos := (hmem_inf_iff r₂).mp hr₂
    dsimp only [d_ray]; omega
  have hd_cast : ∀ r₂ : Γ₂.Ray, ((d_ray r₂ : ℕ) : ℝ) = (g₀.rayTerminalSlope r₂ : ℝ) := by
    intro r₂
    have hnn := hslope_nn r₂
    dsimp only [d_ray]
    exact_mod_cast Int.toNat_of_nonneg hnn
  have hb_gt_R₂ : ∀ r₂ : Γ₂.Ray, (.infty r₂ : Γ₂.ExtPoint) ∈ maxPrimeInfty ψ r →
      R₂ r₂ < b_ray r₂ := by
    intro r₂ hr₂
    have hd_r : (0 : ℝ) < (d_ray r₂ : ℝ) := Nat.cast_pos.mpr (hd_pos r₂ hr₂)
    have hval := hM_R r₂ (R₂ r₂) ⟨(hR₂_pos r₂).le, le_rfl⟩
    rw [(hR_term_spec r₂).2 (R₂ r₂) (hR₂_ge r₂), ← hd_cast r₂] at hval
    dsimp only [b_ray]
    rw [lt_div_iff₀ hd_r]
    linarith
  have hb_pos : ∀ r₂ : Γ₂.Ray, (.infty r₂ : Γ₂.ExtPoint) ∈ maxPrimeInfty ψ r → 0 < b_ray r₂ :=
    fun r₂ hr₂ ↦ (hR₂_pos r₂).trans (hb_gt_R₂ r₂ hr₂)
  -- Step 7: Explicit global evaluation formulas for `g.toFun` and `g.eval`.
  have hg_vertex : ∀ v : Γ₂.V, g.toFun (.vertex v) = 0 := fun v ↦ by
    rw [hg_max]; exact max_eq_left (by linarith [hM_V v])
  have hg_edge : ∀ (e : Γ₂.BEdge) (s : Set.Ioo 0 (Γ₂.graph.edgeLen e)),
      g.toFun (.edge e s) = 0 := fun e s ↦ by
    rw [← Γ₂.graph.edgeMap_coe_Ioo e s, hg_max]
    exact max_eq_left (by linarith [hM_E e s.1 ⟨s.2.1.le, s.2.2.le⟩])
  have hg_ray_notMem : ∀ (r₂ : Γ₂.Ray), (.infty r₂ : Γ₂.ExtPoint) ∉ maxPrimeInfty ψ r →
      ∀ t ≥ 0, g.toFun (Γ₂.graph.rayMap r₂ t) = 0 := by
    intro r₂ hr₂ t ht
    rw [hg_max]
    by_cases hle : t ≤ R₂ r₂
    · exact max_eq_left (by linarith [hM_R r₂ t ⟨ht, hle⟩])
    · have hk0 : g₀.rayTerminalSlope r₂ = 0 := by
        have hle0 : g₀.rayTerminalSlope r₂ ≤ 0 := not_lt.mp ((hmem_inf_iff r₂).not.mp hr₂)
        have hge0 : 0 ≤ g₀.rayTerminalSlope r₂ := hslope_nn r₂
        omega
      have ht_ge : R_term r₂ ≤ t := (hR₂_ge r₂).trans (le_of_not_ge hle)
      have h1 := (hR_term_spec r₂).2 t ht_ge
      have h2 := (hR_term_spec r₂).2 (R₂ r₂) (hR₂_ge r₂)
      rw [hk0, Int.cast_zero, zero_mul, zero_add] at h1 h2
      have hbd := hM_R r₂ (R₂ r₂) ⟨(hR₂_pos r₂).le, le_rfl⟩
      rw [h1]; exact max_eq_left (by linarith)
  have hg_ray_mem_tail : ∀ (r₂ : Γ₂.Ray), (.infty r₂ : Γ₂.ExtPoint) ∈ maxPrimeInfty ψ r →
      ∀ t ≥ R₂ r₂, g.toFun (Γ₂.graph.rayMap r₂ t) = max 0 ((d_ray r₂ : ℝ) * (t - b_ray r₂)) := by
    intro r₂ hr₂ t ht
    have hd_ne : (d_ray r₂ : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hd_pos r₂ hr₂))
    rw [hg_max, (hR_term_spec r₂).2 t ((hR₂_ge r₂).trans ht), ← hd_cast r₂]
    congr 1; dsimp only [b_ray]; field_simp; ring
  have hg_ray_mem_le : ∀ (r₂ : Γ₂.Ray), (.infty r₂ : Γ₂.ExtPoint) ∈ maxPrimeInfty ψ r →
      ∀ t, 0 ≤ t → t ≤ b_ray r₂ → g.toFun (Γ₂.graph.rayMap r₂ t) = 0 := by
    intro r₂ hr₂ t ht0 htb
    by_cases hle : t ≤ R₂ r₂
    · rw [hg_max]; exact max_eq_left (by linarith [hM_R r₂ t ⟨ht0, hle⟩])
    · rw [hg_ray_mem_tail r₂ hr₂ t (le_of_not_ge hle)]
      exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr htb))
  have hg_ray_mem_ge : ∀ (r₂ : Γ₂.Ray), (.infty r₂ : Γ₂.ExtPoint) ∈ maxPrimeInfty ψ r →
      ∀ t ≥ b_ray r₂, g.toFun (Γ₂.graph.rayMap r₂ t) = (d_ray r₂ : ℝ) * (t - b_ray r₂) := by
    intro r₂ hr₂ t htb
    rw [hg_ray_mem_tail r₂ hr₂ t ((hb_gt_R₂ r₂ hr₂).le.trans htb)]
    exact max_eq_right (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr htb))
  have hg_slope_mem : ∀ r₂ : Γ₂.Ray, (.infty r₂ : Γ₂.ExtPoint) ∈ maxPrimeInfty ψ r →
      g.rayTerminalSlope r₂ = (d_ray r₂ : ℤ) := by
    intro r₂ hr₂
    exact g.rayTerminalSlope_eq_of_eventually_eq r₂ (R₀ := b_ray r₂) (k := (d_ray r₂ : ℤ))
      (b := -((d_ray r₂ : ℝ) * b_ray r₂)) fun t ht ↦ by
        rw [hg_ray_mem_ge r₂ hr₂ t ht]; push_cast; ring
  have hg_slope_notMem : ∀ r₂ : Γ₂.Ray, (.infty r₂ : Γ₂.ExtPoint) ∉ maxPrimeInfty ψ r →
      g.rayTerminalSlope r₂ = 0 ∧ g.rayTerminalIntercept r₂ = 0 := by
    intro r₂ hr₂
    have htail : ∀ t ≥ (0 : ℝ), g.toFun (Γ₂.graph.rayMap r₂ t) = (0 : ℤ) * t + 0 :=
      fun t ht ↦ by rw [hg_ray_notMem r₂ hr₂ t ht]; simp
    exact ⟨g.rayTerminalSlope_eq_of_eventually_eq r₂ htail,
      g.rayTerminalIntercept_eq_of_eventually_eq r₂ htail⟩
  -- Step 8: Uniform positive lower bound `δ_b` on `b_ray r₂` over `maxPrimeInfty ψ r`.
  have hδb_ex : ∃ δ_b : ℝ, 0 < δ_b ∧
      ∀ r₂ : Γ₂.Ray, (.infty r₂ : Γ₂.ExtPoint) ∈ maxPrimeInfty ψ r → δ_b < b_ray r₂ := by
    let S_mp := Finset.univ.filter (fun r₂ : Γ₂.Ray ↦ (.infty r₂ : Γ₂.ExtPoint) ∈ maxPrimeInfty ψ r)
    by_cases hne : S_mp.Nonempty
    · let m_b := S_mp.inf' hne b_ray
      have hm_pos : 0 < m_b := (Finset.lt_inf'_iff hne).mpr fun r₂ hr₂ ↦
        hb_pos r₂ (Finset.mem_filter.mp hr₂).2
      refine ⟨m_b / 2, half_pos hm_pos, fun r₂ hr₂ ↦ ?_⟩
      have hle : m_b ≤ b_ray r₂ :=
        Finset.inf'_le b_ray (Finset.mem_filter.mpr ⟨Finset.mem_univ r₂, hr₂⟩)
      linarith
    · refine ⟨1, zero_lt_one, fun r₂ hr₂ ↦
        absurd ⟨r₂, Finset.mem_filter.mpr ⟨Finset.mem_univ r₂, hr₂⟩⟩ hne⟩
  obtain ⟨δ_b, hδb_pos, hδb_lt⟩ := hδb_ex
  -- Step 9: Helper showing `g.toFun` vanishes on a ball around any non-boundary zero finite point.
  let Z : Set Γ₂.ExtPoint := {z' : Γ₂.ExtPoint | g.eval z' = 0}
  let B : Set Γ₂.ExtPoint := {x' : Γ₂.ExtPoint |
    ∃ r₂ : Γ₂.Ray, (.infty r₂ : Γ₂.ExtPoint) ∈ maxPrimeInfty ψ r ∧
      x' = .finite (Γ₂.graph.rayMap r₂ (b_ray r₂))}
  have hball_zero : ∀ p : Γ₂.graph.Point, (.finite p : Γ₂.ExtPoint) ∈ Z →
      (.finite p : Γ₂.ExtPoint) ∉ B → ∃ δ > 0, ∀ q ∈ Metric.ball p δ, g.toFun q = 0 := by
    intro p hpZ hpB
    have hg_ne_imp : ∀ q : Γ₂.graph.Point, g.toFun q ≠ 0 →
        ∃ (r₂ : Γ₂.Ray) (t : Set.Ioi (0 : ℝ)),
          (.infty r₂ : Γ₂.ExtPoint) ∈ maxPrimeInfty ψ r ∧ b_ray r₂ < t.1 ∧ q = .ray r₂ t := by
      intro q hq
      cases q with
      | vertex v => exact absurd (hg_vertex v) hq
      | edge e s => exact absurd (hg_edge e s) hq
      | ray r₂ t =>
        by_cases hr₂ : (.infty r₂ : Γ₂.ExtPoint) ∈ maxPrimeInfty ψ r
        · refine ⟨r₂, t, hr₂, ?_, rfl⟩
          by_contra hle; push Not at hle
          exact hq (by
            rw [← Γ₂.graph.rayMap_coe_Ioi r₂ t]; exact hg_ray_mem_le r₂ hr₂ t.1 t.2.le hle)
        · exact absurd
            (by rw [← Γ₂.graph.rayMap_coe_Ioi r₂ t]; exact hg_ray_notMem r₂ hr₂ t.1 t.2.le) hq
    by_cases hray_mp : ∃ (r₂ : Γ₂.Ray) (s : Set.Ioi (0 : ℝ)),
        (.infty r₂ : Γ₂.ExtPoint) ∈ maxPrimeInfty ψ r ∧ p = .ray r₂ s
    · obtain ⟨r₂, s, hr₂, rfl⟩ := hray_mp
      have hs_lt : s.1 < b_ray r₂ := by
        have hs_le : s.1 ≤ b_ray r₂ := by
          by_contra hgt; push Not at hgt
          have hp0 : g.toFun (.ray r₂ s) = 0 := by
            have : (g.toFun (.ray r₂ s) : EReal) = (0 : ℝ) := hpZ
            exact EReal.coe_injective this
          rw [← Γ₂.graph.rayMap_coe_Ioi r₂ s, hg_ray_mem_ge r₂ hr₂ s.1 hgt.le] at hp0
          have hpos : 0 < (d_ray r₂ : ℝ) * (s.1 - b_ray r₂) :=
            mul_pos (Nat.cast_pos.mpr (hd_pos r₂ hr₂)) (sub_pos.mpr hgt)
          linarith
        refine lt_of_le_of_ne hs_le fun hEq ↦ hpB ⟨r₂, hr₂, ?_⟩
        rw [← hEq, Γ₂.graph.rayMap_coe_Ioi]
      refine ⟨min s.1 (b_ray r₂ - s.1), lt_min s.2 (sub_pos.mpr hs_lt), fun q hq ↦ ?_⟩
      have hq_in : q ∈ Γ₂.graph.openRaySet r₂ := by
        by_contra hnot
        have hge := Γ₂.graph.le_dist_ray_of_notMem_openRaySet r₂ s hnot
        rw [Metric.mem_ball, dist_comm] at hq
        linarith [min_le_left s.1 (b_ray r₂ - s.1)]
      obtain ⟨t, rfl⟩ := (Γ₂.graph.mem_openRaySet_iff r₂).mp hq_in
      have hdt : |t.1 - s.1| < b_ray r₂ - s.1 := by
        rw [Metric.mem_ball, dist_comm, ← Γ₂.graph.rayMap_coe_Ioi r₂ s,
          ← Γ₂.graph.rayMap_coe_Ioi r₂ t, Γ₂.graph.dist_rayMap_eq_abs_sub r₂ s.2.le t.2.le] at hq
        exact hq.trans_le (min_le_right s.1 (b_ray r₂ - s.1))
      rw [← Γ₂.graph.rayMap_coe_Ioi r₂ t]
      exact hg_ray_mem_le r₂ hr₂ t.1 t.2.le (by linarith [(abs_lt.mp hdt).2])
    · refine ⟨δ_b, hδb_pos, fun q hq ↦ ?_⟩
      by_contra hq0
      obtain ⟨r₂, t, hr₂, ht_gt, rfl⟩ := hg_ne_imp q hq0
      have hp_not : p ∉ Γ₂.graph.openRaySet r₂ := by
        intro hmem
        obtain ⟨s, hs⟩ := (Γ₂.graph.mem_openRaySet_iff r₂).mp hmem
        exact hray_mp ⟨r₂, s, hr₂, hs.symm⟩
      have hge := Γ₂.graph.le_dist_ray_of_notMem_openRaySet r₂ t hp_not
      rw [Metric.mem_ball] at hq
      linarith [hδb_lt r₂ hr₂]
  -- Step 10: Exact frontier characterization `frontier Z = B`.
  have hZ_closed : IsClosed Z :=
    isClosed_singleton.preimage g.continuous_eval
  have hfrontier : frontier Z = B := by
    rw [hZ_closed.frontier_eq]
    ext x'
    constructor
    · rintro ⟨hxZ, hxnotInt⟩
      by_contra hxB
      apply hxnotInt
      rw [mem_interior]
      cases x' with
      | finite p =>
        obtain ⟨δ, hδ, hball⟩ := hball_zero p hxZ hxB
        refine ⟨TropicalCurve.ExtPoint.finite '' Metric.ball p δ, ?_,
          Γ₂.isOpenMap_finitePoint _ Metric.isOpen_ball, ⟨p, Metric.mem_ball_self hδ, rfl⟩⟩
        rintro _ ⟨q, hq, rfl⟩
        change (g.toFun q : EReal) = 0
        rw [hball q hq, EReal.coe_zero]
      | infty r₂ =>
        have hr₂ : (.infty r₂ : Γ₂.ExtPoint) ∉ maxPrimeInfty ψ r := by
          intro hmem
          have htop : g.eval (.infty r₂) = ⊤ := by
            have h := (mem_maxPrimeInfty_iff ψ r t₁ ht₁ (.infty r₂)).mpr hmem
            rwa [hg1, Rat.eval_some] at h
          change g.eval (.infty r₂) = 0 at hxZ
          rw [htop] at hxZ; cases hxZ
        let U : Set Γ₂.ExtPoint :=
          insert (.infty r₂) (TropicalCurve.ExtPoint.finite '' Γ₂.graph.openRaySet r₂)
        have hU_open : IsOpen U := by
          rw [Γ₂.isOpen_extPoint_iff]
          refine ⟨?_, fun r' hr' ↦ ?_⟩
          · have heq : {p : Γ₂.graph.Point | TropicalCurve.ExtPoint.finite p ∈ U} =
                Γ₂.graph.openRaySet r₂ := by
              ext p; simp [U]
            rw [heq]; exact Γ₂.graph.isOpen_openRaySet r₂
          · rcases hr' with hr'_eq | ⟨_, _, hne⟩
            · cases hr'_eq
              exact ⟨0, le_rfl, fun t ht ↦
                Or.inr ⟨Γ₂.graph.rayMap r₂ t, by
                  rw [Γ₂.graph.rayMap_of_pos r₂ ht]
                  exact Γ₂.graph.ray_mem_openRaySet r₂ ⟨t, ht⟩, rfl⟩⟩
            · cases hne
        refine ⟨U, ?_, hU_open, Or.inl rfl⟩
        rintro z' (rfl | ⟨p, hp, rfl⟩)
        · exact hxZ
        · obtain ⟨t, rfl⟩ := (Γ₂.graph.mem_openRaySet_iff r₂).mp hp
          change (g.toFun (.ray r₂ t) : EReal) = 0
          rw [← Γ₂.graph.rayMap_coe_Ioi r₂ t, hg_ray_notMem r₂ hr₂ t.1 t.2.le, EReal.coe_zero]
    · rintro ⟨r₂, hr₂, rfl⟩
      refine ⟨?_, ?_⟩
      · change (g.toFun (Γ₂.graph.rayMap r₂ (b_ray r₂)) : EReal) = 0
        rw [hg_ray_mem_le r₂ hr₂ (b_ray r₂) (hb_pos r₂ hr₂).le le_rfl, EReal.coe_zero]
      · intro hint
        have hnhds : Z ∈ 𝓝 (.finite (Γ₂.graph.rayMap r₂ (b_ray r₂)) : Γ₂.ExtPoint) :=
          mem_interior_iff_mem_nhds.mp hint
        have hcont : Continuous (fun t : ℝ ↦ (.finite (Γ₂.graph.rayMap r₂ t) : Γ₂.ExtPoint)) :=
          Γ₂.continuous_finitePoint.comp (Γ₂.graph.continuous_rayMap r₂)
        have hpre : (fun t : ℝ ↦ (.finite (Γ₂.graph.rayMap r₂ t) : Γ₂.ExtPoint)) ⁻¹' Z ∈
            𝓝 (b_ray r₂) := hcont.continuousAt.preimage_mem_nhds hnhds
        obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hpre
        have hmem : b_ray r₂ + ε / 2 ∈ Metric.ball (b_ray r₂) ε := by
          rw [Metric.mem_ball, Real.dist_eq, show b_ray r₂ + ε / 2 - b_ray r₂ = ε / 2 by ring,
            abs_of_pos (half_pos hε)]
          linarith
        have hz0 : g.toFun (Γ₂.graph.rayMap r₂ (b_ray r₂ + ε / 2)) = 0 := by
          have h := hsub hmem
          change (g.toFun (Γ₂.graph.rayMap r₂ (b_ray r₂ + ε / 2)) : EReal) = (0 : ℝ) at h
          exact EReal.coe_injective h
        rw [hg_ray_mem_ge r₂ hr₂ (b_ray r₂ + ε / 2) (by linarith)] at hz0
        have hpos : 0 < (d_ray r₂ : ℝ) * (b_ray r₂ + ε / 2 - b_ray r₂) :=
          mul_pos (Nat.cast_pos.mpr (hd_pos r₂ hr₂)) (by linarith)
        linarith
  -- Step 11: Compute `g.sumOutgoingSlopes` at every point `x' : Γ₂.ExtPoint`.
  have hslopes_B : ∀ r₂ : Γ₂.Ray, (.infty r₂ : Γ₂.ExtPoint) ∈ maxPrimeInfty ψ r →
      g.sumOutgoingSlopesFinite (Γ₂.graph.rayMap r₂ (b_ray r₂)) = (d_ray r₂ : ℤ) := by
    intro r₂ hr₂
    have hb_gt := hb_gt_R₂ r₂ hr₂
    have hb0 := hb_pos r₂ hr₂
    let δ := min (b_ray r₂ / 2) (b_ray r₂ - R₂ r₂)
    have hδ : 0 < δ := lt_min (half_pos hb0) (sub_pos.mpr hb_gt)
    have hres := sumOutgoingSlopesFinite_rayMap_of_two_sided_affine g r₂ hb0 hδ
      (min_le_left _ _) (d_ray r₂ : ℤ) 0
      (fun s hs ↦ by
        rw [hg_ray_mem_ge r₂ hr₂ (b_ray r₂ + s) (by linarith [hs.1]),
          hg_ray_mem_le r₂ hr₂ (b_ray r₂) hb0.le le_rfl]
        push_cast; ring)
      (fun s hs ↦ by
        have hge : R₂ r₂ ≤ b_ray r₂ - s := by
          linarith [hs.2, min_le_right (b_ray r₂ / 2) (b_ray r₂ - R₂ r₂)]
        rw [hg_ray_mem_le r₂ hr₂ (b_ray r₂ - s) ((hR₂_pos r₂).le.trans hge) (by linarith [hs.1]),
          hg_ray_mem_le r₂ hr₂ (b_ray r₂) hb0.le le_rfl]
        simp)
    simpa using hres
  have hslopes_gt : ∀ (r₂ : Γ₂.Ray) (t₀ : ℝ),
      (.infty r₂ : Γ₂.ExtPoint) ∈ maxPrimeInfty ψ r → b_ray r₂ < t₀ →
      g.sumOutgoingSlopesFinite (Γ₂.graph.rayMap r₂ t₀) = 0 := by
    intro r₂ t₀ hr₂ ht₀_gt
    have ht₀ : 0 < t₀ := (hb_pos r₂ hr₂).trans ht₀_gt
    let δ := min (t₀ / 2) (t₀ - b_ray r₂)
    have hδ : 0 < δ := lt_min (half_pos ht₀) (sub_pos.mpr ht₀_gt)
    have hres := sumOutgoingSlopesFinite_rayMap_of_two_sided_affine g r₂ ht₀ hδ
      (min_le_left _ _) (d_ray r₂ : ℤ) (-(d_ray r₂ : ℤ))
      (fun s hs ↦ by
        rw [hg_ray_mem_ge r₂ hr₂ (t₀ + s) (by linarith [hs.1]),
          hg_ray_mem_ge r₂ hr₂ t₀ ht₀_gt.le]
        push_cast; ring)
      (fun s hs ↦ by
        have hge : b_ray r₂ ≤ t₀ - s := by linarith [hs.2, min_le_right (t₀ / 2) (t₀ - b_ray r₂)]
        rw [hg_ray_mem_ge r₂ hr₂ (t₀ - s) hge, hg_ray_mem_ge r₂ hr₂ t₀ ht₀_gt.le]
        push_cast; ring)
    simpa using hres
  have hslopes_finite_nonneg : ∀ p : Γ₂.graph.Point, 0 ≤ g.sumOutgoingSlopesFinite p := by
    intro p
    by_cases hpB : (.finite p : Γ₂.ExtPoint) ∈ B
    · obtain ⟨r₂, hr₂, hp_eq⟩ := hpB
      cases hp_eq
      rw [hslopes_B r₂ hr₂]; exact Int.natCast_nonneg _
    · by_cases hpZ : (.finite p : Γ₂.ExtPoint) ∈ Z
      · obtain ⟨δ, hδ, hball⟩ := hball_zero p hpZ hpB
        rw [sumOutgoingSlopesFinite_eq_zero_of_ball_eq_zero g hδ hball]
      · cases p with
        | vertex v =>
          exfalso; apply hpZ; change (g.toFun (.vertex v) : EReal) = 0
          rw [hg_vertex v, EReal.coe_zero]
        | edge e s =>
          exfalso; apply hpZ; change (g.toFun (.edge e s) : EReal) = 0
          rw [hg_edge e s, EReal.coe_zero]
        | ray r₂ s =>
          by_cases hr₂ : (.infty r₂ : Γ₂.ExtPoint) ∈ maxPrimeInfty ψ r
          · have hs_gt : b_ray r₂ < s.1 := by
              by_contra hle; push Not at hle
              apply hpZ; change (g.toFun (.ray r₂ s) : EReal) = 0
              rw [← Γ₂.graph.rayMap_coe_Ioi r₂ s, hg_ray_mem_le r₂ hr₂ s.1 s.2.le hle,
                EReal.coe_zero]
            rw [← Γ₂.graph.rayMap_coe_Ioi r₂ s, hslopes_gt r₂ s.1 hr₂ hs_gt]
          · exfalso; apply hpZ; change (g.toFun (.ray r₂ s) : EReal) = 0
            rw [← Γ₂.graph.rayMap_coe_Ioi r₂ s, hg_ray_notMem r₂ hr₂ s.1 s.2.le, EReal.coe_zero]
  -- Step 12: Assemble all five conclusions of Claim 3.8.
  refine ⟨t₁, ht₁, g, hg1, hvalid₁, ?_, ?_, ?_⟩
  · -- Zeros = frontier Z
    intro x'
    rw [hfrontier]
    cases x' with
    | infty r₂ =>
      have hnotB : (.infty r₂ : Γ₂.ExtPoint) ∉ B := by rintro ⟨_, _, h⟩; cases h
      simp only [hnotB, iff_false]
      change ¬ (0 < -g.rayTerminalSlope r₂)
      by_cases hr₂ : (.infty r₂ : Γ₂.ExtPoint) ∈ maxPrimeInfty ψ r
      · rw [hg_slope_mem r₂ hr₂]; omega
      · rw [(hg_slope_notMem r₂ hr₂).1]; omega
    | finite p =>
      constructor
      · intro hzero
        by_contra hpB
        change 0 < g.sumOutgoingSlopesFinite p at hzero
        by_cases hpZ : (.finite p : Γ₂.ExtPoint) ∈ Z
        · obtain ⟨δ, hδ, hball⟩ := hball_zero p hpZ hpB
          rw [sumOutgoingSlopesFinite_eq_zero_of_ball_eq_zero g hδ hball] at hzero
          omega
        · cases p with
          | vertex v =>
            exact hpZ (by
              change (g.toFun (.vertex v) : EReal) = 0; rw [hg_vertex v, EReal.coe_zero])
          | edge e s =>
            exact hpZ (by
              change (g.toFun (.edge e s) : EReal) = 0; rw [hg_edge e s, EReal.coe_zero])
          | ray r₂ s =>
            by_cases hr₂ : (.infty r₂ : Γ₂.ExtPoint) ∈ maxPrimeInfty ψ r
            · have hs_gt : b_ray r₂ < s.1 := by
                by_contra hle; push Not at hle
                exact hpZ (by
                  change (g.toFun (.ray r₂ s) : EReal) = 0
                  rw [← Γ₂.graph.rayMap_coe_Ioi r₂ s, hg_ray_mem_le r₂ hr₂ s.1 s.2.le hle,
                    EReal.coe_zero])
              rw [← Γ₂.graph.rayMap_coe_Ioi r₂ s, hslopes_gt r₂ s.1 hr₂ hs_gt] at hzero
              omega
            · exact hpZ (by
                change (g.toFun (.ray r₂ s) : EReal) = 0
                rw [← Γ₂.graph.rayMap_coe_Ioi r₂ s, hg_ray_notMem r₂ hr₂ s.1 s.2.le,
                  EReal.coe_zero])
      · rintro ⟨r₂, hr₂, hp_eq⟩
        cases hp_eq
        change 0 < g.sumOutgoingSlopesFinite (Γ₂.graph.rayMap r₂ (b_ray r₂))
        rw [hslopes_B r₂ hr₂]
        exact Int.natCast_pos.mpr (hd_pos r₂ hr₂)
  · -- Poles = maxPrimeInfty ψ r
    intro x'
    cases x' with
    | finite p =>
      simp only [hnot_mem_finite p, iff_false]
      change ¬ (g.sumOutgoingSlopesFinite p < 0)
      exact not_lt.mpr (hslopes_finite_nonneg p)
    | infty r₂ =>
      change -g.rayTerminalSlope r₂ < 0 ↔ (.infty r₂ : Γ₂.ExtPoint) ∈ maxPrimeInfty ψ r
      by_cases hr₂ : (.infty r₂ : Γ₂.ExtPoint) ∈ maxPrimeInfty ψ r
      · rw [hg_slope_mem r₂ hr₂]
        have hd0 := hd_pos r₂ hr₂
        exact ⟨fun _ ↦ hr₂, fun _ ↦ by omega⟩
      · rw [(hg_slope_notMem r₂ hr₂).1]
        simp [hr₂]
  · -- Constant positive integer slope from each boundary point along the incident ray
    intro x' hx'
    rw [hfrontier] at hx'
    obtain ⟨r₂, hr₂, rfl⟩ := hx'
    exact ⟨r₂, b_ray r₂, d_ray r₂, hb_pos r₂ hr₂, hd_pos r₂ hr₂, rfl, hr₂,
      hg_ray_mem_ge r₂ hr₂⟩

end Claim38

end Papers.arxiv_2304_03508
