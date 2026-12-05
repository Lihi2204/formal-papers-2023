module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, William Lochet, Saket
   Saurabh, Jie Xue, "Minimum-Membership Geometric Set Cover, Revisited", arXiv:2305.03985,
   https://arxiv.org/abs/2305.03985. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03985.HalfplaneHelly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1 (Part a): Regular Families, `H`-Compatible Convex Polygons, and Facts 3.3–3.4

This module formalizes the geometric core of Section 3.1 (`main.tex:541-611`):

* `boundingDelta`, `dummyHalfplanes`, `IsRegular`, and `fact_regular` (**Fact 3.3**,
  `main.tex:546-565`): adding four bounding dummy halfplanes reduces existence of a valid solution
  to either a plane-covering valid solution or a regular valid solution.
* `hpIntersect`, `closedSeg`, `closedTri`: line-intersection coordinates and triangle/segment
  primitives.
* `HCompatiblePolygon` and its full bijection with regular halfplane families
  (`HCompatiblePolygon.isRegular`, `exists_hCompatiblePolygon_of_isRegular`,
  `HCompatiblePolygon.region_eq_union_tri`).
* `fact_consecutive_edges` (**Fact 3.4**, `main.tex:592-608`) and `IsWellBehaved`
  (`isWellBehaved_iff_valid`).
-/

public section

namespace Papers.arxiv_2305_03985

/-! ### Bounding Dummy Halfplanes, Regular Families, and Fact 3.3 (`main.tex:541-565`) -/

/-- A radius `Δ > 0` strictly exceeding `|p 0|` and `|p 1|` for all `p ∈ S ∪ S'`. -/
noncomputable def boundingDelta (S S' : Finset (Point 2)) : ℝ := by
  classical exact 1 + ∑ p ∈ S ∪ S', (|p 0| + |p 1|)

theorem boundingDelta_pos (S S' : Finset (Point 2)) : 0 < boundingDelta S S' := by
  classical
  unfold boundingDelta
  have hnn : 0 ≤ ∑ p ∈ S ∪ S', (|p 0| + |p 1|) :=
    Finset.sum_nonneg fun p _ ↦ by positivity
  linarith

theorem abs_lt_boundingDelta {S S' : Finset (Point 2)} {p : Point 2}
    (hp : p ∈ S ∨ p ∈ S') :
    |p 0| < boundingDelta S S' ∧ |p 1| < boundingDelta S S' := by
  classical
  have hmem : p ∈ S ∪ S' := Finset.mem_union.mpr hp
  have hle : |p 0| + |p 1| ≤ ∑ q ∈ S ∪ S', (|q 0| + |q 1|) :=
    Finset.single_le_sum (f := fun q : Point 2 ↦ |q 0| + |q 1|) (fun q _ ↦ by positivity) hmem
  unfold boundingDelta
  constructor <;> linarith [abs_nonneg (p 0), abs_nonneg (p 1)]

/-- The four bounding dummy halfplanes `y ≤ -Δ`, `y ≥ Δ`, `x ≤ -Δ`, `x ≥ Δ` (`main.tex:542`). -/
@[expose] def dummyHalfplanes (Δ : ℝ) : List Halfplane :=
  [ ⟨0, -1, -Δ, by norm_num⟩,
    ⟨0, 1, -Δ, by norm_num⟩,
    ⟨-1, 0, -Δ, by norm_num⟩,
    ⟨1, 0, -Δ, by norm_num⟩ ]

theorem dummyHalfplanes_length (Δ : ℝ) : (dummyHalfplanes Δ).length = 4 := rfl

theorem dummyHalfplanes_c_eq {Δ : ℝ} {d : Halfplane} (hd : d ∈ dummyHalfplanes Δ) :
    d.c = -Δ := by
  simp only [dummyHalfplanes, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> rfl

theorem mem_dummyHalfplanes_avoid {Δ : ℝ} {p : Point 2}
    (hx : |p 0| < Δ) (hy : |p 1| < Δ) :
    ∀ D ∈ dummyHalfplanes Δ, p ∉ D := by
  intro D hD hpD
  rw [abs_lt] at hx hy
  simp only [dummyHalfplanes, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl <;>
    · rw [Halfplane.mem_iff_eval, Halfplane.eval_eq_linear] at hpD
      linarith

theorem not_mem_dummy_coords {Δ : ℝ} {x : Point 2}
    (hx : x ∉ hpUnion (toFset (dummyHalfplanes Δ))) :
    |x 0| < Δ ∧ |x 1| < Δ := by
  have hno : ∀ D ∈ dummyHalfplanes Δ, x.ofLp 0 * D.a + x.ofLp 1 * D.b + D.c < 0 := by
    intro D hD
    by_contra hge
    push Not at hge
    apply hx
    refine mem_hpUnion_iff.mpr ⟨D, mem_toFset.mpr hD, ?_⟩
    rw [Halfplane.mem_iff_eval, Halfplane.eval_eq_linear]
    linarith
  have h0 := hno ⟨0, -1, -Δ, by norm_num⟩ (by simp [dummyHalfplanes])
  have h1 := hno ⟨0, 1, -Δ, by norm_num⟩ (by simp [dummyHalfplanes])
  have h2 := hno ⟨-1, 0, -Δ, by norm_num⟩ (by simp [dummyHalfplanes])
  have h3 := hno ⟨1, 0, -Δ, by norm_num⟩ (by simp [dummyHalfplanes])
  simp only [abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem isBounded_complRegion_of_dummy {Δ : ℝ} (hΔ : 0 < Δ) {R : Finset Halfplane}
    (hdum : toFset (dummyHalfplanes Δ) ⊆ R) :
    Bornology.IsBounded (complRegion R) := by
  have hsub : (hpUnion R)ᶜ ⊆ Metric.closedBall (0 : Point 2) (2 * Δ) := by
    intro x hx
    have hx' : x ∉ hpUnion (toFset (dummyHalfplanes Δ)) := fun h ↦ hx (hpUnion_mono hdum h)
    obtain ⟨h0, h1⟩ := not_mem_dummy_coords hx'
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs]
    have hsq : |x 0| ^ 2 + |x 1| ^ 2 ≤ (2 * Δ) ^ 2 := by
      have ha : |x 0| ^ 2 ≤ Δ ^ 2 := by nlinarith [abs_nonneg (x 0)]
      have hb : |x 1| ^ 2 ≤ Δ ^ 2 := by nlinarith [abs_nonneg (x 1)]
      nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith))
  exact Metric.isBounded_closedBall.subset (closure_minimal hsub Metric.isClosed_closedBall)

/-- A finite family of halfplanes is *regular* if it is irreducible and its complement region is
nonempty and bounded (`main.tex:544`). -/
@[expose] def IsRegular (R : Finset Halfplane) : Prop :=
  IsIrreducible R ∧ hpUnion R ≠ Set.univ ∧ Bornology.IsBounded (complRegion R)

theorem isRegular_exists_strict_pt {R : Finset Halfplane} (hreg : IsRegular R) :
    ∃ p : Point 2, ∀ H ∈ R, H.eval p < 0 := by
  have hex : ∃ p : Point 2, p ∉ hpUnion R := by
    by_contra hall
    push Not at hall
    exact hreg.2.1 (Set.eq_univ_iff_forall.mpr hall)
  obtain ⟨p, hp⟩ := hex
  refine ⟨p, fun H hHR ↦ ?_⟩
  by_contra hge
  push Not at hge
  exact hp (mem_hpUnion_iff.mpr ⟨H, hHR, hge⟩)

/-- If a nonzero direction `v` has `dot2 H.normal v ≤ 0` for all `H ∈ R`, then the complement
region of `R` is unbounded whenever `⋃ R ≠ ℝ²`. -/
theorem not_isBounded_of_recession_dir {R : Finset Halfplane} (hnot : hpUnion R ≠ Set.univ)
    {v : Point 2} (hv : v ≠ 0) (hdir : ∀ H ∈ R, dot2 H.normal v ≤ 0) :
    ¬ Bornology.IsBounded (complRegion R) := by
  intro hbd
  have hex : ∃ p : Point 2, p ∉ hpUnion R := by
    by_contra hall; push Not at hall
    exact hnot (Set.eq_univ_iff_forall.mpr hall)
  obtain ⟨p, hp⟩ := hex
  have hp_neg : ∀ H ∈ R, H.eval p < 0 := fun H hH ↦ by
    by_contra hge; push Not at hge
    exact hp (mem_hpUnion_iff.mpr ⟨H, hH, hge⟩)
  obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall p |>.mp hbd
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := max 1 ((|C| + 1) / ‖v‖)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmem : p + t • v ∈ complRegion R := by
    refine subset_closure ?_
    intro hu
    obtain ⟨H, hHR, hH⟩ := mem_hpUnion_iff.mp hu
    rw [Halfplane.mem_iff_eval, Halfplane.eval_add_smul_vec] at hH
    have h1 := hp_neg H hHR
    have h2 := hdir H hHR
    nlinarith
  have hdist : dist (p + t • v) p ≤ C := Metric.mem_closedBall.mp (hC hmem)
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] at hdist
  have ht_ge : (|C| + 1) / ‖v‖ ≤ t := le_max_right _ _
  have hmul : |C| + 1 ≤ t * ‖v‖ := by
    have := mul_le_mul_of_nonneg_right ht_ge hvn.le
    rwa [div_mul_cancel₀ _ hvn.ne'] at this
  linarith [le_abs_self C]

theorem isRegular_hpInter_empty {R : Finset Halfplane} (hreg : IsRegular R) :
    hpInter R = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨p, hp⟩ := isRegular_exists_strict_pt hreg
  have hne_px : p - x ≠ 0 := by
    intro h0
    have hpx : p = x := sub_eq_zero.mp h0
    subst hpx
    by_cases hemp : R = ∅
    · subst hemp
      exact not_isBounded_of_recession_dir hreg.2.1 (v := mkPt2 1 0)
        (fun h ↦ by have := congrArg (fun u : Point 2 ↦ u 0) h; simp at this)
        (fun _ hH ↦ (Finset.notMem_empty _ hH).elim) hreg.2.2
    · obtain ⟨H₀, hH₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have h1 := hp H₀ hH₀
      have h2 : 0 ≤ H₀.eval p := mem_hpInter_iff.mp hx H₀ hH₀
      linarith
  refine not_isBounded_of_recession_dir hreg.2.1 hne_px (fun H hHR ↦ ?_) hreg.2.2
  have h1 := hp H hHR
  have h2 : 0 ≤ H.eval x := mem_hpInter_iff.mp hx H hHR
  have hdiff : dot2 H.normal (p - x) = H.eval p - H.eval x := by
    simp only [dot2_eq_coords, Halfplane.normal_eq_mkPt2, Halfplane.eval_eq_linear,
      PiLp.sub_apply, mkPt2_zero, mkPt2_one]
    ring
  linarith

theorem isRegular_card_ge_three {R : Finset Halfplane} (hreg : IsRegular R) :
    3 ≤ R.card := by
  classical
  by_contra hlt
  push Not at hlt
  have hlen : R.toList.length < 3 := by rwa [Finset.length_toList]
  have hmem : ∀ H, H ∈ R ↔ H ∈ R.toList := fun H ↦ (Finset.mem_toList).symm
  cases hL : R.toList with
  | nil =>
    exact not_isBounded_of_recession_dir hreg.2.1 (v := mkPt2 1 0)
      (fun h ↦ by have := congrArg (fun u : Point 2 ↦ u 0) h; simp at this)
      (fun H hH ↦ by rw [hmem, hL] at hH; cases hH) hreg.2.2
  | cons H₁ l1 =>
    cases l1 with
    | nil =>
      have ht_ne : H₁.tangent ≠ 0 := by
        intro h0
        have ha : H₁.a = 0 := by
          have := congrArg (fun u : Point 2 ↦ u 1) h0; simpa [Halfplane.tangent_eq_mkPt2] using this
        have hb : H₁.b = 0 := by
          have := congrArg (fun u : Point 2 ↦ u 0) h0; simpa [Halfplane.tangent_eq_mkPt2] using this
        have hns := H₁.norm_sq; rw [ha, hb] at hns; norm_num at hns
      refine not_isBounded_of_recession_dir hreg.2.1 ht_ne (fun H hH ↦ ?_) hreg.2.2
      rw [hmem, hL, List.mem_singleton] at hH; subst hH
      simp only [dot2_eq_coords, Halfplane.normal_eq_mkPt2, Halfplane.tangent_eq_mkPt2,
        mkPt2_zero, mkPt2_one]; linarith
    | cons H₂ l2 =>
      cases l2 with
      | nil =>
        by_cases hopp : H₁.normal + H₂.normal = 0
        · have ha : H₂.a = -H₁.a := by
            have := congrArg (fun u : Point 2 ↦ u 0) hopp
            simp [Halfplane.normal_eq_mkPt2] at this; linarith
          have hb : H₂.b = -H₁.b := by
            have := congrArg (fun u : Point 2 ↦ u 1) hopp
            simp [Halfplane.normal_eq_mkPt2] at this; linarith
          have ht_ne : H₁.tangent ≠ 0 := by
            intro h0
            have h1 : H₁.a = 0 := by
              have := congrArg (fun u : Point 2 ↦ u 1) h0
              simpa [Halfplane.tangent_eq_mkPt2] using this
            have h2 : H₁.b = 0 := by
              have := congrArg (fun u : Point 2 ↦ u 0) h0
              simpa [Halfplane.tangent_eq_mkPt2] using this
            have hns := H₁.norm_sq; rw [h1, h2] at hns; norm_num at hns
          refine not_isBounded_of_recession_dir hreg.2.1 ht_ne (fun H hH ↦ ?_) hreg.2.2
          rw [hmem, hL] at hH
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
          rcases hH with rfl | rfl
          · simp only [dot2_eq_coords, Halfplane.normal_eq_mkPt2, Halfplane.tangent_eq_mkPt2,
              mkPt2_zero, mkPt2_one]; linarith
          · simp only [dot2_eq_coords, Halfplane.normal_eq_mkPt2, Halfplane.tangent_eq_mkPt2,
              mkPt2_zero, mkPt2_one, ha, hb]
            linarith
        · have hv_ne : -(H₁.normal + H₂.normal) ≠ 0 := neg_ne_zero.mpr hopp
          refine not_isBounded_of_recession_dir hreg.2.1 hv_ne (fun H hH ↦ ?_) hreg.2.2
          have hcs : H₁.a * H₂.a + H₁.b * H₂.b ≥ -1 := by
            have h1 := H₁.norm_sq; have h2 := H₂.norm_sq
            nlinarith [sq_nonneg (H₁.a + H₂.a), sq_nonneg (H₁.b + H₂.b)]
          rw [hmem, hL] at hH
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
          rcases hH with rfl | rfl
          · simp only [dot2_eq_coords, PiLp.neg_apply, PiLp.add_apply, Halfplane.normal_eq_mkPt2,
              mkPt2_zero, mkPt2_one]
            nlinarith [H.norm_sq]
          · simp only [dot2_eq_coords, PiLp.neg_apply, PiLp.add_apply, Halfplane.normal_eq_mkPt2,
              mkPt2_zero, mkPt2_one]
            nlinarith [H.norm_sq]
      | cons _ _ =>
        rw [hL] at hlen
        simp only [List.length_cons] at hlen
        omega

/-- **Fact 3.3 (`\label{fact-regular}`, `main.tex:546-565`)**: If `H` contains four bounding dummy
halfplanes avoiding `S ∪ S'` and `(S, S', H)` admits a valid solution with membership `≤ k`, then
either it admits a valid solution covering `ℝ²` or it admits a *regular* valid solution. -/
theorem fact_regular {S S' : Finset (Point 2)} {H : Finset Halfplane} {k : ℕ} {Δ : ℝ}
    (hΔ : 0 < Δ) (hbd : ∀ p, p ∈ S ∨ p ∈ S' → |p 0| < Δ ∧ |p 1| < Δ)
    (hdum : toFset (dummyHalfplanes Δ) ⊆ H)
    (hvalid : ∃ Z ⊆ H, IsSetCover S Z ∧ memb S' Z ≤ k) :
    (∃ Z ⊆ H, IsSetCover S Z ∧ memb S' Z ≤ k ∧ hpUnion Z = Set.univ) ∨
    (∃ Z ⊆ H, IsSetCover S Z ∧ memb S' Z ≤ k ∧ IsRegular Z) := by
  classical
  obtain ⟨Z, hZH, hcov, hmemb⟩ := hvalid
  let Z' : Finset Halfplane := Z ∪ toFset (dummyHalfplanes Δ)
  have hZ'H : Z' ⊆ H := Finset.union_subset hZH hdum
  have hZ'cov : IsSetCover S Z' := fun p hp ↦ by
    obtain ⟨K, hKZ, hpK⟩ := hcov p hp
    exact ⟨K, Finset.mem_union_left _ hKZ, hpK⟩
  have hZ'memb : memb S' Z' ≤ k := by
    have heq : ∀ p ∈ S', pointMemb p Z' = pointMemb p Z := fun p hp ↦ by
      rw [pointMemb_eq_card_filter, pointMemb_eq_card_filter]
      congr 1
      ext K
      simp only [Finset.mem_filter, Z', Finset.mem_union]
      constructor
      · rintro ⟨hKZ | hKd, hpK⟩
        · exact ⟨hKZ, hpK⟩
        · have hpt := hbd p (Or.inr hp)
          exact (mem_dummyHalfplanes_avoid hpt.1 hpt.2 K (mem_toFset.mp hKd) hpK).elim
      · rintro ⟨hKZ, hpK⟩
        exact ⟨Or.inl hKZ, hpK⟩
    have hle : memb S' Z' ≤ memb S' Z := by
      rw [memb_le_iff]
      intro p hp
      rw [heq p hp]
      exact pointMemb_le_memb hp
    omega
  obtain ⟨Z'', hZ''sub, hZ''irr, hZ''u⟩ := exists_irreducible_subset_same_union Z'
  have hZ''H : Z'' ⊆ H := hZ''sub.trans hZ'H
  have hZ''cov : IsSetCover S Z'' := fun p hp ↦ by
    obtain ⟨K, hKZ', hpK⟩ := hZ'cov p hp
    have hpU : p ∈ hpUnion Z'' := by
      rw [hZ''u]; exact mem_hpUnion_iff.mpr ⟨K, hKZ', hpK⟩
    exact mem_hpUnion_iff.mp hpU
  have hZ''memb : memb S' Z'' ≤ k := (memb_mono_right hZ''sub).trans hZ'memb
  by_cases huniv : hpUnion Z'' = Set.univ
  · exact Or.inl ⟨Z'', hZ''H, hZ''cov, hZ''memb, huniv⟩
  · refine Or.inr ⟨Z'', hZ''H, hZ''cov, hZ''memb, hZ''irr, huniv, ?_⟩
    have hcr : complRegion Z'' = complRegion Z' := complRegion_eq_of_hpUnion_eq hZ''u
    rw [hcr]
    exact isBounded_complRegion_of_dummy hΔ Finset.subset_union_right

/-- Stripping dummy halfplanes avoiding `S ∪ S'` preserves both coverage of `S` and membership of
`S'`. -/
theorem strip_dummies_valid {S S' : Finset (Point 2)} {H Z : Finset Halfplane} {Δ : ℝ}
    (hbd : ∀ p, p ∈ S ∨ p ∈ S' → |p 0| < Δ ∧ |p 1| < Δ)
    (hZsub : Z ⊆ by classical exact H ∪ toFset (dummyHalfplanes Δ))
    (hcov : IsSetCover S Z) :
    let Z₀ : Finset Halfplane := by classical exact Z.filter (· ∈ H)
    Z₀ ⊆ H ∧ IsSetCover S Z₀ ∧ memb S' Z₀ ≤ memb S' Z ∧ Z₀.card ≤ Z.card := by
  classical
  dsimp only
  refine ⟨fun K hK ↦ (Finset.mem_filter.mp hK).2, fun p hp ↦ ?_,
    memb_mono_right (Finset.filter_subset _ _), Finset.card_filter_le _ _⟩
  obtain ⟨K, hKZ, hpK⟩ := hcov p hp
  rcases Finset.mem_union.mp (hZsub hKZ) with hKH | hKd
  · exact ⟨K, Finset.mem_filter.mpr ⟨hKZ, hKH⟩, hpK⟩
  · have hpt := hbd p (Or.inl hp)
    exact (mem_dummyHalfplanes_avoid hpt.1 hpt.2 K (mem_toFset.mp hKd) hpK).elim

/-! ### Line Intersections, Segments, and Triangles -/

/-- Unique intersection point of the boundary lines of two non-parallel halfplanes `H₁, H₂`. -/
@[expose] noncomputable def hpIntersect (H₁ H₂ : Halfplane) : Point 2 :=
  let D := det2 H₁.normal H₂.normal
  mkPt2 ((H₁.b * H₂.c - H₂.b * H₁.c) / D) ((H₂.a * H₁.c - H₁.a * H₂.c) / D)

theorem hpIntersect_eq_mkPt2 (H₁ H₂ : Halfplane) :
    hpIntersect H₁ H₂ =
      mkPt2 ((H₁.b * H₂.c - H₂.b * H₁.c) / det2 H₁.normal H₂.normal)
        ((H₂.a * H₁.c - H₁.a * H₂.c) / det2 H₁.normal H₂.normal) := rfl

theorem hpIntersect_eval₁ {H₁ H₂ : Halfplane} (hne : det2 H₁.normal H₂.normal ≠ 0) :
    H₁.eval (hpIntersect H₁ H₂) = 0 := by
  simp only [hpIntersect, Halfplane.eval_eq_linear, det2_eq_coords, Halfplane.normal_eq_mkPt2,
    mkPt2_zero, mkPt2_one] at hne ⊢
  field_simp [hne]
  ring

theorem hpIntersect_eval₂ {H₁ H₂ : Halfplane} (hne : det2 H₁.normal H₂.normal ≠ 0) :
    H₂.eval (hpIntersect H₁ H₂) = 0 := by
  simp only [hpIntersect, Halfplane.eval_eq_linear, det2_eq_coords, Halfplane.normal_eq_mkPt2,
    mkPt2_zero, mkPt2_one] at hne ⊢
  rw [mul_div_assoc', mul_div_assoc', ← add_div, div_add' _ _ _ hne, div_eq_zero_iff]
  left
  ring

theorem hpIntersect_unique {H₁ H₂ : Halfplane} {q : Point 2}
    (hne : det2 H₁.normal H₂.normal ≠ 0) (h1 : H₁.eval q = 0) (h2 : H₂.eval q = 0) :
    q = hpIntersect H₁ H₂ := by
  simp only [Halfplane.eval_eq_linear, det2_eq_coords, Halfplane.normal_eq_mkPt2, mkPt2_zero,
    mkPt2_one] at hne h1 h2
  refine pt2_ext ?_ ?_
  · simp only [hpIntersect, det2_eq_coords, Halfplane.normal_eq_mkPt2, mkPt2_zero, mkPt2_one]
    rw [eq_div_iff hne]
    linear_combination H₂.b * h1 - H₁.b * h2
  · simp only [hpIntersect, det2_eq_coords, Halfplane.normal_eq_mkPt2, mkPt2_zero, mkPt2_one]
    rw [eq_div_iff hne]
    linear_combination -H₂.a * h1 + H₁.a * h2

/-- Closed line segment between `a` and `b` in `ℝ²`. -/
@[expose] def closedSeg (a b : Point 2) : Set (Point 2) :=
  { x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) • a + t • b }

/-- Closed triangle `Δ(p, a, b)` in `ℝ²` (`main.tex:622`). -/
@[expose] def closedTri (p a b : Point 2) : Set (Point 2) :=
  { x | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧ x = (1 - α - β) • p + α • a + β • b }

theorem closedSeg_subset_closedTri (p a b : Point 2) :
    closedSeg a b ⊆ closedTri p a b := by
  rintro x ⟨t, ht0, ht1, rfl⟩
  refine ⟨1 - t, t, by linarith, ht0, by linarith, ?_⟩
  have h0 : (1 : ℝ) - (1 - t) - t = 0 := by ring
  rw [h0, zero_smul, zero_add]

theorem left_mem_closedSeg (a b : Point 2) : a ∈ closedSeg a b :=
  ⟨0, le_rfl, zero_le_one, by simp⟩

theorem right_mem_closedSeg (a b : Point 2) : b ∈ closedSeg a b :=
  ⟨1, zero_le_one, le_rfl, by simp⟩

theorem center_mem_closedTri (p a b : Point 2) : p ∈ closedTri p a b :=
  ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩

/-! ### `H`-Compatible Convex Polygons (`main.tex:585-611`) -/

/-- Next cyclic index `(i + 1) mod r` in `Fin r`. -/
@[expose] def cycNext {r : ℕ} (hr : 0 < r) (i : Fin r) : Fin r :=
  ⟨(i.1 + 1) % r, Nat.mod_lt _ hr⟩

@[simp] theorem cycNext_val {r : ℕ} (hr : 0 < r) (i : Fin r) :
    (cycNext hr i).1 = (i.1 + 1) % r := rfl

/-- Previous cyclic index `(i + r - 1) mod r` in `Fin r`. -/
@[expose] def cycPrev {r : ℕ} (hr : 0 < r) (i : Fin r) : Fin r :=
  ⟨(i.1 + r - 1) % r, Nat.mod_lt _ hr⟩

@[simp] theorem cycPrev_val {r : ℕ} (hr : 0 < r) (i : Fin r) :
    (cycPrev hr i).1 = (i.1 + r - 1) % r := rfl

theorem cycNext_prev {r : ℕ} (hr : 0 < r) (i : Fin r) :
    cycNext hr (cycPrev hr i) = i := by
  apply Fin.ext
  simp only [cycNext, cycPrev]
  have hi := i.2
  by_cases h0 : i.1 = 0
  · rw [h0]
    have h1 : (0 + r - 1) % r = r - 1 := by
      have : 0 + r - 1 = r - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show r - 1 + 1 = r by omega, Nat.mod_self]
  · have h1 : (i.1 + r - 1) % r = i.1 - 1 := by
      have : i.1 + r - 1 = (i.1 - 1) + r := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi]

theorem cycPrev_next {r : ℕ} (hr : 0 < r) (i : Fin r) :
    cycPrev hr (cycNext hr i) = i := by
  apply Fin.ext
  simp only [cycNext, cycPrev]
  have hi := i.2
  by_cases hlast : i.1 + 1 = r
  · rw [hlast, Nat.mod_self]
    have : 0 + r - 1 = r - 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1 : (i.1 + 1) % r = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have : i.1 + 1 + r - 1 = i.1 + r := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- Cyclic shift bijection `i ↦ cycNext hr i` on `Fin r`. -/
@[expose] def cycNextEquiv {r : ℕ} (hr : 0 < r) : Fin r ≃ Fin r where
  toFun := cycNext hr
  invFun := cycPrev hr
  left_inv := cycPrev_next hr
  right_inv := cycNext_prev hr

@[simp] theorem cycNextEquiv_apply {r : ℕ} (hr : 0 < r) (i : Fin r) :
    cycNextEquiv hr i = cycNext hr i := rfl

@[simp] theorem cycNextEquiv_symm_apply {r : ℕ} (hr : 0 < r) (i : Fin r) :
    (cycNextEquiv hr).symm i = cycPrev hr i := rfl

theorem cyc_add_sub_mod {r : ℕ} (hr : 0 < r) (j i : Fin r) :
    (j.1 + (i.1 + r - j.1) % r) % r = i.1 := by
  have hj := j.2; have hi := i.2
  by_cases hlt : i.1 < j.1
  · have hmod : (i.1 + r - j.1) % r = i.1 + r - j.1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod, show j.1 + (i.1 + r - j.1) = i.1 + r by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  · have hmod : (i.1 + r - j.1) % r = i.1 - j.1 := by
      rw [show i.1 + r - j.1 = (i.1 - j.1) + r by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show j.1 + (i.1 - j.1) = i.1 by omega, Nat.mod_eq_of_lt hi]

/-- An `H`-compatible convex polygon `Γ` (`main.tex:585`) represented by its `r ≥ 3` clockwise
edges `(edgeHp i, verts i → verts (i+1))` and an interior point `center`. -/
structure HCompatiblePolygon (H : Finset Halfplane) where
  /-- Number of edges (`≥ 3`). -/
  r : ℕ
  /-- At least three edges bound a bounded planar convex polygon. -/
  hr : 3 ≤ r
  /-- Supporting halfplane `H(e_i) ∈ H` of the `i`-th clockwise edge. -/
  edgeHp : Fin r → Halfplane
  /-- Vertices `a_0, ..., a_{r-1}` in clockwise order. -/
  verts : Fin r → Point 2
  /-- An interior point `p` strictly outside every edge halfplane. -/
  center : Point 2
  /-- Every edge halfplane belongs to `H`. -/
  mem_H : ∀ i, edgeHp i ∈ H
  /-- The interior point `center` satisfies `H_i.eval center < 0`. -/
  center_neg : ∀ i, (edgeHp i).eval center < 0
  /-- Left endpoint `verts i` lies on the boundary line of `edgeHp i`. -/
  eval_left : ∀ i, (edgeHp i).eval (verts i) = 0
  /-- Right endpoint `verts (i + 1)` lies on the boundary line of `edgeHp i`. -/
  eval_right : ∀ i, (edgeHp i).eval (verts (cycNext (by omega) i)) = 0
  /-- Clockwise edge orientation around `center`: `det2 (a_i - p) (a_{i+1} - p) < 0`. -/
  cw_edge : ∀ i, det2 (verts i - center) (verts (cycNext (by omega) i) - center) < 0
  /-- Strict clockwise convex right turn at each vertex: `det2 n_i n_{i+1} < 0`. -/
  cw_turn : ∀ i, det2 (edgeHp i).normal (edgeHp (cycNext (by omega) i)).normal < 0
  /-- Total clockwise angle around `center` is `2π`. -/
  wind_sum :
    ∑ i : Fin r,
      cwAngle (verts i - center) (verts (cycNext (by omega) i) - center) = 2 * Real.pi

namespace HCompatiblePolygon

variable {H : Finset Halfplane} (Γ : HCompatiblePolygon H)

/-- Positivity of the number of edges. -/
theorem r_pos : 0 < Γ.r := by have := Γ.hr; omega

/-- Next edge/vertex index in clockwise order. -/
@[expose] def next (i : Fin Γ.r) : Fin Γ.r := cycNext Γ.r_pos i

theorem next_eq_cycNext (i : Fin Γ.r) : Γ.next i = cycNext Γ.r_pos i := rfl

/-- Previous edge/vertex index in clockwise order. -/
@[expose] def prev (i : Fin Γ.r) : Fin Γ.r := cycPrev Γ.r_pos i

theorem prev_eq_cycPrev (i : Fin Γ.r) : Γ.prev i = cycPrev Γ.r_pos i := rfl

theorem eval_right' (i : Fin Γ.r) : (Γ.edgeHp i).eval (Γ.verts (Γ.next i)) = 0 :=
  Γ.eval_right i

/-- Set of halfplanes corresponding to the edges of `Γ`. -/
@[expose] noncomputable def hpSet : Finset Halfplane :=
  fsetImage Γ.edgeHp Finset.univ

theorem mem_hpSet_iff {K : Halfplane} : K ∈ Γ.hpSet ↔ ∃ i : Fin Γ.r, Γ.edgeHp i = K := by
  simp [hpSet]

/-- Closed convex polygon region `⋂_i {x : H(e_i).eval x ≤ 0}`. -/
@[expose] def region : Set (Point 2) :=
  ⋂ i : Fin Γ.r, { x : Point 2 | (Γ.edgeHp i).eval x ≤ 0 }

theorem mem_region_iff {x : Point 2} : x ∈ Γ.region ↔ ∀ i : Fin Γ.r, (Γ.edgeHp i).eval x ≤ 0 := by
  simp [region]

/-- Open interior `⋂_i {x : H(e_i).eval x < 0}` (`= (⋃ hpSet)ᶜ`). -/
@[expose] def interior : Set (Point 2) :=
  ⋂ i : Fin Γ.r, { x : Point 2 | (Γ.edgeHp i).eval x < 0 }

theorem mem_interior_iff {x : Point 2} :
    x ∈ Γ.interior ↔ ∀ i : Fin Γ.r, (Γ.edgeHp i).eval x < 0 := by
  simp [interior]

/-- Boundary `⋃_i closedSeg a_i a_{i+1}` of `Γ`. -/
@[expose] def boundary : Set (Point 2) :=
  ⋃ i : Fin Γ.r, closedSeg (Γ.verts i) (Γ.verts (Γ.next i))

theorem hpSet_subset : Γ.hpSet ⊆ H := by
  intro K hK
  obtain ⟨i, _, rfl⟩ := mem_fsetImage.mp hK
  exact Γ.mem_H i

theorem interior_eq_compl_hpUnion : Γ.interior = (hpUnion Γ.hpSet)ᶜ := by
  ext x
  simp only [interior, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_compl_iff, mem_hpUnion_iff,
    hpSet, mem_fsetImage, Finset.mem_univ, true_and, not_exists, not_and, Halfplane.mem_iff_eval,
    not_le]
  constructor
  · intro h K ⟨i, hi⟩; subst hi; exact h i
  · intro h i; exact h (Γ.edgeHp i) ⟨i, rfl⟩

theorem ray_ne_zero (i : Fin Γ.r) : Γ.verts i - Γ.center ≠ 0 := by
  intro h0
  have h1 := Γ.cw_edge i
  rw [h0] at h1
  simp [det2_eq_coords] at h1

theorem edge_vec_pos_neg_tangent (i : Fin Γ.r) :
    ∃ t : ℝ, 0 < t ∧ Γ.verts (Γ.next i) - Γ.verts i = t • (-(Γ.edgeHp i).tangent) := by
  let a := Γ.verts i
  let b := Γ.verts (Γ.next i)
  let K := Γ.edgeHp i
  have ha : K.eval a = 0 := Γ.eval_left i
  have hb : K.eval b = 0 := Γ.eval_right' i
  let t : ℝ := dot2 (b - a) (-K.tangent)
  have hvec : b - a = t • (-K.tangent) := by
    have hdot0 : K.a * (b 0 - a 0) + K.b * (b 1 - a 1) = 0 := by
      simp only [Halfplane.eval_eq_linear] at ha hb; linarith
    refine pt2_ext ?_ ?_
    · simp only [t, dot2_eq_coords, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
        Halfplane.tangent_eq_mkPt2, mkPt2_zero, mkPt2_one]
      linear_combination -(b 0 - a 0) * K.norm_sq + K.a * hdot0
    · simp only [t, dot2_eq_coords, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
        Halfplane.tangent_eq_mkPt2, mkPt2_zero, mkPt2_one]
      linear_combination -(b 1 - a 1) * K.norm_sq + K.b * hdot0
  have hdet_eq : det2 (a - Γ.center) (b - Γ.center) = t * K.eval Γ.center := by
    have hba : b - Γ.center = (a - Γ.center) + (b - a) := by abel
    rw [hba, hvec]
    simp only [det2_eq_coords, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul,
      Halfplane.tangent_eq_mkPt2, mkPt2_zero, mkPt2_one]
    simp only [Halfplane.eval_eq_linear] at ha ⊢
    linear_combination -t * ha
  have hdet_lt : det2 (a - Γ.center) (b - Γ.center) < 0 := Γ.cw_edge i
  have hp_lt : K.eval Γ.center < 0 := Γ.center_neg i
  have ht : 0 < t := by nlinarith
  exact ⟨t, ht, hvec⟩

theorem edge_vec_ne_zero (i : Fin Γ.r) : Γ.verts (Γ.next i) - Γ.verts i ≠ 0 := by
  obtain ⟨t, ht, hvec⟩ := Γ.edge_vec_pos_neg_tangent i
  rw [hvec]
  intro h0
  have ht0 : -(Γ.edgeHp i).tangent = 0 := (smul_eq_zero.mp h0).resolve_left ht.ne'
  have ha : (Γ.edgeHp i).a = 0 := by
    have := congrArg (fun u : Point 2 ↦ u 1) ht0
    simpa [Halfplane.tangent_eq_mkPt2] using this
  have hb : (Γ.edgeHp i).b = 0 := by
    have := congrArg (fun u : Point 2 ↦ u 0) ht0
    simpa [Halfplane.tangent_eq_mkPt2] using this
  have hns := (Γ.edgeHp i).norm_sq
  rw [ha, hb] at hns
  norm_num at hns

/-- Key angle identity: rotating edge vectors `90°` CCW maps `-H.tangent ↦ H.normal`, so the
clockwise turn angle between consecutive edges equals `hpAngle H_i H_{i+1}`. -/
theorem cwAngle_edge_eq_hpAngle (i : Fin Γ.r) :
    cwAngle (Γ.verts (Γ.next i) - Γ.verts i)
      (Γ.verts (Γ.next (Γ.next i)) - Γ.verts (Γ.next i)) =
      hpAngle (Γ.edgeHp i) (Γ.edgeHp (Γ.next i)) := by
  obtain ⟨t₁, ht₁, he₁⟩ := Γ.edge_vec_pos_neg_tangent i
  obtain ⟨t₂, ht₂, he₂⟩ := Γ.edge_vec_pos_neg_tangent (Γ.next i)
  let e₁ := Γ.verts (Γ.next i) - Γ.verts i
  let e₂ := Γ.verts (Γ.next (Γ.next i)) - Γ.verts (Γ.next i)
  let n₁ := (Γ.edgeHp i).normal
  let n₂ := (Γ.edgeHp (Γ.next i)).normal
  have hdet : det2 e₁ e₂ = t₁ * t₂ * det2 n₁ n₂ := by
    simp only [e₁, e₂, he₁, he₂, n₁, n₂, det2_eq_coords, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul,
      Halfplane.tangent_eq_mkPt2, Halfplane.normal_eq_mkPt2, mkPt2_zero, mkPt2_one]
    ring
  have hdot : dot2 e₁ e₂ = t₁ * t₂ * dot2 n₁ n₂ := by
    simp only [e₁, e₂, he₁, he₂, n₁, n₂, dot2_eq_coords, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul,
      Halfplane.tangent_eq_mkPt2, Halfplane.normal_eq_mkPt2, mkPt2_zero, mkPt2_one]
    ring
  have hn₁ : ‖toComplex n₁‖ = 1 := by
    have hsq : ‖toComplex n₁‖ ^ 2 = 1 := by
      rw [norm_sq_toComplex]
      simp only [n₁, Halfplane.normal_eq_mkPt2, mkPt2_zero, mkPt2_one]
      exact (Γ.edgeHp i).norm_sq
    nlinarith [norm_nonneg (toComplex n₁)]
  have hn₂ : ‖toComplex n₂‖ = 1 := by
    have hsq : ‖toComplex n₂‖ ^ 2 = 1 := by
      rw [norm_sq_toComplex]
      simp only [n₂, Halfplane.normal_eq_mkPt2, mkPt2_zero, mkPt2_one]
      exact (Γ.edgeHp (Γ.next i)).norm_sq
    nlinarith [norm_nonneg (toComplex n₂)]
  have hne₁ : ‖toComplex e₁‖ = t₁ := by
    have hsq : ‖toComplex e₁‖ ^ 2 = t₁ ^ 2 := by
      rw [norm_sq_toComplex]
      simp only [e₁, he₁, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Halfplane.tangent_eq_mkPt2,
        mkPt2_zero, mkPt2_one]
      have hns := (Γ.edgeHp i).norm_sq
      nlinarith
    nlinarith [norm_nonneg (toComplex e₁)]
  have hne₂ : ‖toComplex e₂‖ = t₂ := by
    have hsq : ‖toComplex e₂‖ ^ 2 = t₂ ^ 2 := by
      rw [norm_sq_toComplex]
      simp only [e₂, he₂, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Halfplane.tangent_eq_mkPt2,
        mkPt2_zero, mkPt2_one]
      have hns := (Γ.edgeHp (Γ.next i)).norm_sq
      nlinarith
    nlinarith [norm_nonneg (toComplex e₂)]
  have hcos : Real.cos (cwAngle e₁ e₂) = Real.cos (hpAngle (Γ.edgeHp i) (Γ.edgeHp (Γ.next i))) := by
    simp only [hpAngle_eq_cwAngle]
    rw [cos_cwAngle (Γ.edge_vec_ne_zero i) (Γ.edge_vec_ne_zero (Γ.next i)),
        cos_cwAngle (Γ.edgeHp i).normal_ne_zero (Γ.edgeHp (Γ.next i)).normal_ne_zero,
        hdot, hne₁, hne₂, hn₁, hn₂]
    field_simp [ht₁.ne', ht₂.ne']
    rfl
  have hlt₁ : 0 < cwAngle e₁ e₂ ∧ cwAngle e₁ e₂ < Real.pi := by
    rw [cwAngle_pos_and_lt_pi_iff (Γ.edge_vec_ne_zero i) (Γ.edge_vec_ne_zero (Γ.next i)), hdet]
    exact mul_neg_of_pos_of_neg (mul_pos ht₁ ht₂) (Γ.cw_turn i)
  have hlt₂ : 0 < hpAngle (Γ.edgeHp i) (Γ.edgeHp (Γ.next i)) ∧
      hpAngle (Γ.edgeHp i) (Γ.edgeHp (Γ.next i)) < Real.pi := by
    simp only [hpAngle_eq_cwAngle]
    rw [cwAngle_pos_and_lt_pi_iff (Γ.edgeHp i).normal_ne_zero
      (Γ.edgeHp (Γ.next i)).normal_ne_zero]
    exact Γ.cw_turn i
  exact Real.injOn_cos ⟨hlt₁.1.le, hlt₁.2.le⟩ ⟨hlt₂.1.le, hlt₂.2.le⟩ hcos

/-- Telescoping identity: the sum of consecutive halfplane turning angles around `Γ` is `2π`. -/
theorem hpAngle_sum :
    ∑ i : Fin Γ.r, hpAngle (Γ.edgeHp i) (Γ.edgeHp (Γ.next i)) = 2 * Real.pi := by
  let u : Fin Γ.r → Point 2 := fun i ↦ Γ.verts i - Γ.center
  let e : Fin Γ.r → Point 2 := fun i ↦ Γ.verts (Γ.next i) - Γ.verts i
  have hu_ne : ∀ i, u i ≠ 0 := Γ.ray_ne_zero
  have he_ne : ∀ i, e i ≠ 0 := Γ.edge_vec_ne_zero
  have hstep : ∀ i : Fin Γ.r,
      cwAngle (u i) (u (Γ.next i)) + cwAngle (u (Γ.next i)) (e i) =
        cwAngle (u i) (e (Γ.prev i)) + cwAngle (e (Γ.prev i)) (e i) := by
    intro i
    have he_sub : e i = u (Γ.next i) - u i := by simp only [e, u]; abel
    have hdet_u_e : det2 (u i) (e i) < 0 := by
      have : det2 (u i) (e i) = det2 (u i) (u (Γ.next i)) := by
        rw [he_sub]; simp only [det2_eq_coords, PiLp.sub_apply]; ring
      rw [this]; exact Γ.cw_edge i
    have hdet_un_e : det2 (u (Γ.next i)) (e i) < 0 := by
      have : det2 (u (Γ.next i)) (e i) = det2 (u i) (u (Γ.next i)) := by
        rw [he_sub]; simp only [det2_eq_coords, PiLp.sub_apply]; ring
      rw [this]; exact Γ.cw_edge i
    have hdet_u_ep : det2 (u i) (e (Γ.prev i)) < 0 := by
      have hp_next : Γ.next (Γ.prev i) = i := cycNext_prev Γ.r_pos i
      have hsub : e (Γ.prev i) = u i - u (Γ.prev i) := by
        simp only [e, u, hp_next]; abel
      have h1 : det2 (u i) (e (Γ.prev i)) = det2 (u (Γ.prev i)) (u i) := by
        rw [hsub]; simp only [det2_eq_coords, PiLp.sub_apply]; ring
      rw [h1]
      have hc := Γ.cw_edge (Γ.prev i)
      change det2 (u (Γ.prev i)) (u (Γ.next (Γ.prev i))) < 0 at hc
      rwa [hp_next] at hc
    have hdet_ep_e : det2 (e (Γ.prev i)) (e i) < 0 := by
      have hp_next : Γ.next (Γ.prev i) = i := cycNext_prev Γ.r_pos i
      have hturn := Γ.cwAngle_edge_eq_hpAngle (Γ.prev i)
      have hlt_hp : 0 < hpAngle (Γ.edgeHp (Γ.prev i)) (Γ.edgeHp (Γ.next (Γ.prev i))) ∧
          hpAngle (Γ.edgeHp (Γ.prev i)) (Γ.edgeHp (Γ.next (Γ.prev i))) < Real.pi := by
        simp only [hpAngle_eq_cwAngle]
        rw [cwAngle_pos_and_lt_pi_iff (Γ.edgeHp (Γ.prev i)).normal_ne_zero
          (Γ.edgeHp (Γ.next (Γ.prev i))).normal_ne_zero]
        exact Γ.cw_turn (Γ.prev i)
      rw [hp_next] at hturn hlt_hp
      have hlt_e : 0 < cwAngle (e (Γ.prev i)) (e i) ∧ cwAngle (e (Γ.prev i)) (e i) < Real.pi := by
        have hturn' : cwAngle (e (Γ.prev i)) (e i) =
            hpAngle (Γ.edgeHp (Γ.prev i)) (Γ.edgeHp i) := by
          simpa only [e, hp_next] using hturn
        rwa [hturn']
      exact (cwAngle_pos_and_lt_pi_iff (he_ne (Γ.prev i)) (he_ne i)).mp hlt_e
    have hang_ue : 0 < cwAngle (u i) (e i) ∧ cwAngle (u i) (e i) < Real.pi :=
      (cwAngle_pos_and_lt_pi_iff (hu_ne i) (he_ne i)).mpr hdet_u_e
    have hang_uu : 0 < cwAngle (u i) (u (Γ.next i)) ∧ cwAngle (u i) (u (Γ.next i)) < Real.pi :=
      (cwAngle_pos_and_lt_pi_iff (hu_ne i) (hu_ne (Γ.next i))).mpr (Γ.cw_edge i)
    have hang_uep : 0 < cwAngle (u i) (e (Γ.prev i)) ∧ cwAngle (u i) (e (Γ.prev i)) < Real.pi :=
      (cwAngle_pos_and_lt_pi_iff (hu_ne i) (he_ne (Γ.prev i))).mpr hdet_u_ep
    have hlt1 : cwAngle (u i) (u (Γ.next i)) < cwAngle (u i) (e i) := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with heq | hlt'
      · have h0 := cwAngle_eq_zero_of_cwAngle_eq (hu_ne i) (he_ne i) (hu_ne (Γ.next i)) heq
        have hd0 := ((cwAngle_eq_zero_iff (he_ne i) (hu_ne (Γ.next i))).mp h0).1
        have hswap : det2 (e i) (u (Γ.next i)) = -det2 (u (Γ.next i)) (e i) := by
          simp only [det2_eq_coords]; ring
        linarith
      · have hadd := cwAngle_add_of_lt (hu_ne i) (he_ne i) (hu_ne (Γ.next i)) hlt'
        have hd : det2 (e i) (u (Γ.next i)) < 0 :=
          (cwAngle_pos_and_lt_pi_iff (he_ne i) (hu_ne (Γ.next i))).mp
            ⟨hadd.2, by linarith [hadd.1, hang_uu.2, hang_ue.1]⟩
        have hswap : det2 (e i) (u (Γ.next i)) = -det2 (u (Γ.next i)) (e i) := by
          simp only [det2_eq_coords]; ring
        linarith
    have hlt2 : cwAngle (u i) (e (Γ.prev i)) < cwAngle (u i) (e i) := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with heq | hlt'
      · have h0 := cwAngle_eq_zero_of_cwAngle_eq (hu_ne i) (he_ne i) (he_ne (Γ.prev i)) heq
        have hd0 := ((cwAngle_eq_zero_iff (he_ne i) (he_ne (Γ.prev i))).mp h0).1
        have hswap : det2 (e i) (e (Γ.prev i)) = -det2 (e (Γ.prev i)) (e i) := by
          simp only [det2_eq_coords]; ring
        linarith
      · have hadd := cwAngle_add_of_lt (hu_ne i) (he_ne i) (he_ne (Γ.prev i)) hlt'
        have hd : det2 (e i) (e (Γ.prev i)) < 0 :=
          (cwAngle_pos_and_lt_pi_iff (he_ne i) (he_ne (Γ.prev i))).mp
            ⟨hadd.2, by linarith [hadd.1, hang_uep.2, hang_ue.1]⟩
        have hswap : det2 (e i) (e (Γ.prev i)) = -det2 (e (Γ.prev i)) (e i) := by
          simp only [det2_eq_coords]; ring
        linarith
    have h1 := (cwAngle_add_of_lt (hu_ne i) (hu_ne (Γ.next i)) (he_ne i) hlt1).1
    have h2 := (cwAngle_add_of_lt (hu_ne i) (he_ne (Γ.prev i)) (he_ne i) hlt2).1
    linarith
  have hsum_eq :
      ∑ i : Fin Γ.r, (cwAngle (u i) (u (Γ.next i)) + cwAngle (u (Γ.next i)) (e i)) =
      ∑ i : Fin Γ.r, (cwAngle (u i) (e (Γ.prev i)) + cwAngle (e (Γ.prev i)) (e i)) :=
    Finset.sum_congr rfl fun i _ ↦ hstep i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_eq
  have hcancel : ∑ i : Fin Γ.r, cwAngle (u (Γ.next i)) (e i) =
      ∑ i : Fin Γ.r, cwAngle (u i) (e (Γ.prev i)) := by
    refine Fintype.sum_equiv (cycNextEquiv Γ.r_pos) _ _ fun i ↦ ?_
    simp only [cycNextEquiv, Equiv.coe_fn_mk, next, prev, cycPrev_next]
  have hshift : ∑ i : Fin Γ.r, cwAngle (e (Γ.prev i)) (e i) =
      ∑ i : Fin Γ.r, hpAngle (Γ.edgeHp i) (Γ.edgeHp (Γ.next i)) := by
    have h1 : ∑ i : Fin Γ.r, cwAngle (e (Γ.prev i)) (e i) =
        ∑ i : Fin Γ.r, cwAngle (e i) (e (Γ.next i)) := by
      refine (Fintype.sum_equiv (cycNextEquiv Γ.r_pos) _ _ fun i ↦ ?_).symm
      simp only [cycNextEquiv, Equiv.coe_fn_mk, next, prev, cycPrev_next]
    rw [h1]
    exact Finset.sum_congr rfl fun i _ ↦ Γ.cwAngle_edge_eq_hpAngle i
  have hwind : ∑ i : Fin Γ.r, cwAngle (u i) (u (Γ.next i)) = 2 * Real.pi := Γ.wind_sum
  linarith

/-- Cumulative clockwise halfplane angle after `m` steps starting from edge `j`. -/
noncomputable def cumHpAngle (j : Fin Γ.r) (m : ℕ) : ℝ :=
  ∑ s ∈ Finset.range m,
    hpAngle (Γ.edgeHp ⟨(j.1 + s) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩)
            (Γ.edgeHp ⟨(j.1 + s + 1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩)

@[simp] theorem cumHpAngle_zero (j : Fin Γ.r) : Γ.cumHpAngle j 0 = 0 := by
  simp [cumHpAngle]

theorem cumHpAngle_strictMono (j : Fin Γ.r) {a b : ℕ} (hab : a < b) :
    Γ.cumHpAngle j a < Γ.cumHpAngle j b := by
  unfold cumHpAngle
  refine Finset.sum_lt_sum_of_subset (Finset.range_mono hab.le) (Finset.mem_range.mpr hab)
    (by simp) ?_ (fun s _ _ ↦ cwAngle_nonneg _ _)
  let k : Fin Γ.r := ⟨(j.1 + a) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩
  have hnx : Γ.next k = ⟨(j.1 + a + 1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ := by
    apply Fin.ext; simp [next, cycNext, k, Nat.mod_add_mod]
  rw [← hnx]
  exact ((cwAngle_pos_and_lt_pi_iff (Γ.edgeHp k).normal_ne_zero
    (Γ.edgeHp (Γ.next k)).normal_ne_zero).mpr (Γ.cw_turn k)).1

theorem cumHpAngle_full (j : Fin Γ.r) : Γ.cumHpAngle j Γ.r = 2 * Real.pi := by
  unfold cumHpAngle
  rw [← Fin.sum_univ_eq_sum_range]
  let f : Fin Γ.r ≃ Fin Γ.r :=
    { toFun := fun s ↦ ⟨(j.1 + s.1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩
      invFun := fun k ↦ ⟨(k.1 + Γ.r - j.1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩
      left_inv := fun s ↦ by
        apply Fin.ext
        have hj := j.2; have hs := s.2
        have hmod : ((j.1 + s.1) % Γ.r + Γ.r - j.1) % Γ.r = s.1 := by
          by_cases hlt : j.1 + s.1 < Γ.r
          · rw [Nat.mod_eq_of_lt hlt, show j.1 + s.1 + Γ.r - j.1 = s.1 + Γ.r by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hs]
          · have h1 : (j.1 + s.1) % Γ.r = j.1 + s.1 - Γ.r := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [h1, show j.1 + s.1 - Γ.r + Γ.r - j.1 = s.1 by omega, Nat.mod_eq_of_lt hs]
        exact hmod
      right_inv := fun k ↦ by
        apply Fin.ext
        dsimp only
        have hj := j.2; have hk := k.2
        by_cases hlt : k.1 < j.1
        · have h1 : (k.1 + Γ.r - j.1) % Γ.r = k.1 + Γ.r - j.1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, show j.1 + (k.1 + Γ.r - j.1) = k.1 + Γ.r by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hk]
        · have h1 : (k.1 + Γ.r - j.1) % Γ.r = k.1 - j.1 := by
            rw [show k.1 + Γ.r - j.1 = (k.1 - j.1) + Γ.r by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [h1, show j.1 + (k.1 - j.1) = k.1 by omega, Nat.mod_eq_of_lt hk] }
  rw [← Γ.hpAngle_sum]
  refine Fintype.sum_equiv f _ _ fun s ↦ ?_
  have hnext : Γ.next (f s) = ⟨(j.1 + s.1 + 1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ := by
    apply Fin.ext
    simp only [next, cycNext, f, Equiv.coe_fn_mk, Nat.mod_add_mod]
  rw [hnext]
  rfl

theorem hpAngle_eq_cumHpAngle (j : Fin Γ.r) {m : ℕ} (hm : m < Γ.r) :
    hpAngle (Γ.edgeHp j) (Γ.edgeHp ⟨(j.1 + m) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩) =
      Γ.cumHpAngle j m := by
  have hstep_pos : ∀ s : ℕ,
      0 < hpAngle (Γ.edgeHp ⟨(j.1 + s) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩)
                  (Γ.edgeHp ⟨(j.1 + s + 1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩) := fun s ↦ by
    let idx : Fin Γ.r := ⟨(j.1 + s) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩
    have hnx : Γ.next idx = ⟨(j.1 + s + 1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ := by
      apply Fin.ext; simp only [next, cycNext, idx, Nat.mod_add_mod]
    rw [← hnx]
    exact ((cwAngle_pos_and_lt_pi_iff (Γ.edgeHp idx).normal_ne_zero
      (Γ.edgeHp (Γ.next idx)).normal_ne_zero).mpr (Γ.cw_turn idx)).1
  have hlt_2pi : ∀ t ≤ Γ.r, t < Γ.r → Γ.cumHpAngle j t < 2 * Real.pi := by
    intro t _ ht
    rw [← Γ.cumHpAngle_full j]
    unfold cumHpAngle
    exact Finset.sum_lt_sum_of_subset (Finset.range_mono ht.le) (Finset.mem_range.mpr ht)
      (by simp) (hstep_pos t) (fun s _ _ ↦ (hstep_pos s).le)
  induction m with
  | zero =>
    have hj : (⟨(j.1 + 0) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ : Fin Γ.r) = j := by
      apply Fin.ext; simp [Nat.mod_eq_of_lt j.2]
    rw [hj]
    simp only [hpAngle_eq_cwAngle, cumHpAngle, Finset.range_zero, Finset.sum_empty]
    exact cwAngle_self (Γ.edgeHp j).normal_ne_zero
  | succ m ih =>
    have hm' : m < Γ.r := by omega
    have hih := ih hm'
    have hstep : Γ.cumHpAngle j (m + 1) = Γ.cumHpAngle j m +
        hpAngle (Γ.edgeHp ⟨(j.1 + m) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩)
                (Γ.edgeHp ⟨(j.1 + m + 1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩) := by
      unfold cumHpAngle
      rw [Finset.sum_range_succ]
    have hlt2 := hlt_2pi (m + 1) (by omega) hm
    let u := (Γ.edgeHp j).normal
    let v := (Γ.edgeHp ⟨(j.1 + m) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩).normal
    let w := (Γ.edgeHp ⟨(j.1 + m + 1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩).normal
    have hu := (Γ.edgeHp j).normal_ne_zero
    have hv := (Γ.edgeHp ⟨(j.1 + m) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩).normal_ne_zero
    have hw := (Γ.edgeHp ⟨(j.1 + m + 1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩).normal_ne_zero
    have huv := cwAngle_eq_rayAngle_sub_add_windBit hu hv
    have hvw := cwAngle_eq_rayAngle_sub_add_windBit hv hw
    have huw := cwAngle_eq_rayAngle_sub_add_windBit hu hw
    let k : ℤ := (windBit u v : ℤ) + (windBit v w : ℤ) - (windBit u w : ℤ)
    have hdiff : cwAngle u v + cwAngle v w - cwAngle u w = 2 * Real.pi * (k : ℝ) := by
      dsimp only [k]; push_cast; linarith
    have h1 := cwAngle_nonneg u v
    have h2 := cwAngle_nonneg v w
    have h3 := cwAngle_nonneg u w
    have h4 := cwAngle_lt_two_pi u w
    have hsum_lt : cwAngle u v + cwAngle v w < 2 * Real.pi := by
      have h1' : cwAngle u v = Γ.cumHpAngle j m := hih
      have h2' : cwAngle v w =
          hpAngle (Γ.edgeHp ⟨(j.1 + m) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩)
                  (Γ.edgeHp ⟨(j.1 + m + 1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩) := rfl
      linarith
    have hpi : 0 < Real.pi := Real.pi_pos
    have hk0 : k = 0 := by
      have hgt : (-1 : ℝ) < (k : ℝ) := by nlinarith
      have hlt : (k : ℝ) < 1 := by nlinarith
      have h1z : (-1 : ℤ) < k := by exact_mod_cast hgt
      have h2z : k < (1 : ℤ) := by exact_mod_cast hlt
      omega
    rw [hk0] at hdiff
    simp only [Int.cast_zero, mul_zero] at hdiff
    have heq_idx : (⟨(j.1 + (m + 1)) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ : Fin Γ.r) =
        ⟨(j.1 + m + 1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ := by
      apply Fin.ext; simp [Nat.add_assoc]
    rw [heq_idx, hstep, ← hih]
    change cwAngle u w = cwAngle u v + cwAngle v w
    linarith

/-- Every vertex of `Γ` satisfies `H_j.eval (verts i) ≤ 0`, with strict inequality unless `i` is
an endpoint (`j` or `j + 1`) of edge `j`. -/
theorem eval_vert_neg_of_ne (j i : Fin Γ.r) (hne1 : i ≠ j) (hne2 : i ≠ Γ.next j) :
    (Γ.edgeHp j).eval (Γ.verts i) < 0 := by
  let idx : ℕ → Fin Γ.r := fun m ↦ ⟨(j.1 + m) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩
  have hstep_diff : ∀ m : ℕ, m < Γ.r →
      ∃ t : ℝ, 0 < t ∧
        (Γ.edgeHp j).eval (Γ.verts (idx (m + 1))) - (Γ.edgeHp j).eval (Γ.verts (idx m)) =
          t * det2 (Γ.edgeHp j).normal (Γ.edgeHp (idx m)).normal := by
    intro m _
    obtain ⟨t, ht, hvec⟩ := Γ.edge_vec_pos_neg_tangent (idx m)
    have hnx : Γ.next (idx m) = idx (m + 1) := by
      apply Fin.ext; simp only [next, cycNext, idx, Nat.mod_add_mod, Nat.add_assoc]
    rw [hnx] at hvec
    refine ⟨t, ht, ?_⟩
    have hsub : Γ.verts (idx (m + 1)) = Γ.verts (idx m) + t • (-(Γ.edgeHp (idx m)).tangent) := by
      rw [← hvec]; abel
    rw [hsub, Halfplane.eval_add_smul_vec]
    have hdot : dot2 (Γ.edgeHp j).normal (-(Γ.edgeHp (idx m)).tangent) =
        det2 (Γ.edgeHp j).normal (Γ.edgeHp (idx m)).normal := by
      simp only [dot2_eq_coords, det2_eq_coords, PiLp.neg_apply, Halfplane.normal_eq_mkPt2,
        Halfplane.tangent_eq_mkPt2,
        mkPt2_zero, mkPt2_one]
      ring
    rw [hdot]; ring
  have hval1 : (Γ.edgeHp j).eval (Γ.verts (idx 1)) = 0 := by
    have h1 : idx 1 = Γ.next j := by apply Fin.ext; simp [idx, next, cycNext]
    rw [h1]; exact Γ.eval_right' j
  have hvalr : (Γ.edgeHp j).eval (Γ.verts (idx Γ.r)) = 0 := by
    have hr' : idx Γ.r = j := by
      apply Fin.ext; simp only [idx, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    rw [hr']; exact Γ.eval_left j
  -- Find `m` with `2 ≤ m < Γ.r` and `idx m = i`.
  let m : ℕ := (i.1 + Γ.r - j.1) % Γ.r
  have hm_lt : m < Γ.r := Nat.mod_lt _ Γ.r_pos
  have hidx_m : idx m = i := Fin.ext (cyc_add_sub_mod Γ.r_pos j i)
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt2
    interval_cases m
    · exact hne1 (by rw [← hidx_m]; apply Fin.ext; simp [idx, Nat.mod_eq_of_lt j.2])
    · exact hne2 (by rw [← hidx_m]; apply Fin.ext; simp [idx, next, cycNext])
  rw [← hidx_m]
  have hcum_mono : ∀ a b : ℕ, a < b → b < Γ.r → Γ.cumHpAngle j a < Γ.cumHpAngle j b := by
    intro a b hab _
    unfold cumHpAngle
    refine Finset.sum_lt_sum_of_subset (Finset.range_mono hab.le) (Finset.mem_range.mpr hab)
      (by simp) ?_ ?_
    · let k : Fin Γ.r := ⟨(j.1 + a) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩
      have hnx : Γ.next k = ⟨(j.1 + a + 1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ := by
        apply Fin.ext; simp [next, cycNext, k, Nat.mod_add_mod]
      rw [← hnx]
      exact ((cwAngle_pos_and_lt_pi_iff (Γ.edgeHp k).normal_ne_zero
        (Γ.edgeHp (Γ.next k)).normal_ne_zero).mpr (Γ.cw_turn k)).1
    · intro s _ _
      exact cwAngle_nonneg _ _
  -- Split according to whether `cumHpAngle j m ≤ π` or `π < cumHpAngle j m`.
  rcases le_or_gt (Γ.cumHpAngle j m) Real.pi with hle | hgt
  · -- Walk forward from `1` to `m`: each step `s ∈ [1, m-1]` has `cumHpAngle j s < π`.
    have hdec : ∀ t : ℕ, 1 < t → t ≤ m → (Γ.edgeHp j).eval (Γ.verts (idx t)) < 0 := by
      intro t ht htm
      induction t with
      | zero => omega
      | succ t ih =>
        have htlt : t < Γ.r := by omega
        obtain ⟨lam, hlam, hdiff⟩ := hstep_diff t htlt
        have hct : Γ.cumHpAngle j t < Real.pi :=
          lt_of_lt_of_le (hcum_mono t m (by omega) hm_lt) hle
        have hct_pos : 0 < Γ.cumHpAngle j t := by
          have := hcum_mono 0 t (by omega) htlt
          simpa [cumHpAngle] using this
        have hdet : det2 (Γ.edgeHp j).normal (Γ.edgeHp (idx t)).normal < 0 := by
          rw [← cwAngle_pos_and_lt_pi_iff (Γ.edgeHp j).normal_ne_zero
            (Γ.edgeHp (idx t)).normal_ne_zero]
          change 0 < hpAngle (Γ.edgeHp j) (Γ.edgeHp (idx t)) ∧
            hpAngle (Γ.edgeHp j) (Γ.edgeHp (idx t)) < Real.pi
          rw [Γ.hpAngle_eq_cumHpAngle j htlt]
          exact ⟨hct_pos, hct⟩
        have hprev_le : (Γ.edgeHp j).eval (Γ.verts (idx t)) ≤ 0 := by
          by_cases ht1 : t = 1
          · subst ht1; linarith
          · exact (ih (by omega) (by omega)).le
        nlinarith
    exact hdec m (by omega) le_rfl
  · -- Walk backward from `r` to `m`: each step `s ∈ [m, r-1]` has `cumHpAngle j s > π`.
    have hinc : ∀ d : ℕ, d < Γ.r - m →
        (Γ.edgeHp j).eval (Γ.verts (idx (Γ.r - 1 - d))) < 0 := by
      intro d hd
      induction d with
      | zero =>
        have hrm : Γ.r - 1 < Γ.r := by omega
        obtain ⟨lam, hlam, hdiff⟩ := hstep_diff (Γ.r - 1) hrm
        have hct : Real.pi < Γ.cumHpAngle j (Γ.r - 1) := by
          by_cases hlast : m = Γ.r - 1
          · rwa [← hlast]
          · exact lt_trans hgt (hcum_mono m (Γ.r - 1) (by omega) hrm)
        have hdet : 0 < det2 (Γ.edgeHp j).normal (Γ.edgeHp (idx (Γ.r - 1))).normal := by
          rw [← cwAngle_gt_pi_iff (Γ.edgeHp j).normal_ne_zero
            (Γ.edgeHp (idx (Γ.r - 1))).normal_ne_zero]
          change Real.pi < hpAngle (Γ.edgeHp j) (Γ.edgeHp (idx (Γ.r - 1)))
          rw [Γ.hpAngle_eq_cumHpAngle j hrm]
          exact hct
        have hsucc : Γ.r - 1 + 1 = Γ.r := by omega
        rw [hsucc, hvalr] at hdiff
        simp only [Nat.sub_zero]
        nlinarith
      | succ d ih =>
        have hprev := ih (by omega)
        have htlt : Γ.r - 1 - (d + 1) < Γ.r := by omega
        obtain ⟨lam, hlam, hdiff⟩ := hstep_diff (Γ.r - 1 - (d + 1)) htlt
        have hct : Real.pi < Γ.cumHpAngle j (Γ.r - 1 - (d + 1)) := by
          by_cases heq : m = Γ.r - 1 - (d + 1)
          · rwa [← heq]
          · exact lt_trans hgt (hcum_mono m (Γ.r - 1 - (d + 1)) (by omega) htlt)
        have hdet : 0 < det2 (Γ.edgeHp j).normal (Γ.edgeHp (idx (Γ.r - 1 - (d + 1)))).normal := by
          rw [← cwAngle_gt_pi_iff (Γ.edgeHp j).normal_ne_zero
            (Γ.edgeHp (idx (Γ.r - 1 - (d + 1)))).normal_ne_zero]
          change Real.pi < hpAngle (Γ.edgeHp j) (Γ.edgeHp (idx (Γ.r - 1 - (d + 1))))
          rw [Γ.hpAngle_eq_cumHpAngle j htlt]
          exact hct
        have hsucc : Γ.r - 1 - (d + 1) + 1 = Γ.r - 1 - d := by omega
        rw [hsucc] at hdiff
        nlinarith
    have heqm : Γ.r - 1 - (Γ.r - 1 - m) = m := by omega
    rw [← heqm]
    exact hinc (Γ.r - 1 - m) (by omega)

theorem eval_vert_nonpos (j i : Fin Γ.r) : (Γ.edgeHp j).eval (Γ.verts i) ≤ 0 := by
  by_cases h1 : i = j
  · subst h1; exact (Γ.eval_left i).le
  by_cases h2 : i = Γ.next j
  · subst h2; exact (Γ.eval_right' j).le
  exact (Γ.eval_vert_neg_of_ne j i h1 h2).le

theorem edgeHp_injective : Function.Injective Γ.edgeHp := by
  intro i j hij
  by_contra hne
  have hm : (j.1 + Γ.r - i.1) % Γ.r < Γ.r := Nat.mod_lt _ Γ.r_pos
  have hm_pos : 0 < (j.1 + Γ.r - i.1) % Γ.r := by
    by_contra h0
    have h0' : (j.1 + Γ.r - i.1) % Γ.r = 0 := by omega
    apply hne; apply Fin.ext
    have hi := i.2; have hj := j.2
    by_cases hlt : j.1 < i.1
    · rw [Nat.mod_eq_of_lt (by omega)] at h0'; omega
    · rw [show j.1 + Γ.r - i.1 = (j.1 - i.1) + Γ.r by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h0'; omega
  have hidx : (⟨(i.1 + (j.1 + Γ.r - i.1) % Γ.r) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ : Fin Γ.r) = j :=
    Fin.ext (cyc_add_sub_mod Γ.r_pos i j)
  have hang := Γ.hpAngle_eq_cumHpAngle i hm
  rw [hidx, hij] at hang
  have h0 : hpAngle (Γ.edgeHp j) (Γ.edgeHp j) = 0 := cwAngle_self (Γ.edgeHp j).normal_ne_zero
  rw [h0] at hang
  unfold cumHpAngle at hang
  have hpos : 0 < ∑ s ∈ Finset.range ((j.1 + Γ.r - i.1) % Γ.r),
      hpAngle (Γ.edgeHp ⟨(i.1 + s) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩)
              (Γ.edgeHp ⟨(i.1 + s + 1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩) := by
    refine Finset.sum_pos (fun s _ ↦ ?_) (Finset.nonempty_range_iff.mpr hm_pos.ne')
    let k : Fin Γ.r := ⟨(i.1 + s) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩
    have hnx : Γ.next k = ⟨(i.1 + s + 1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ := by
      apply Fin.ext; simp [next, cycNext, k, Nat.mod_add_mod]
    rw [← hnx]
    exact ((cwAngle_pos_and_lt_pi_iff (Γ.edgeHp k).normal_ne_zero
      (Γ.edgeHp (Γ.next k)).normal_ne_zero).mpr (Γ.cw_turn k)).1
  linarith

/-- Every `H`-compatible polygon equals the union of the triangles `Δ(center, a_i, a_{i+1})`. -/
theorem region_eq_union_tri :
    Γ.region = ⋃ i : Fin Γ.r, closedTri Γ.center (Γ.verts i) (Γ.verts (Γ.next i)) := by
  ext x
  simp only [region, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro hx
    by_cases hxp : x = Γ.center
    · subst hxp
      exact ⟨⟨0, Γ.r_pos⟩, center_mem_closedTri _ _ _⟩
    · -- Locate the sector `i` containing direction `x - center`.
      let v : Point 2 := x - Γ.center
      have hv : v ≠ 0 := sub_ne_zero.mpr hxp
      let i0 : Fin Γ.r := ⟨0, Γ.r_pos⟩
      let u : Fin Γ.r → Point 2 := fun i ↦ Γ.verts i - Γ.center
      have hu : ∀ i, u i ≠ 0 := Γ.ray_ne_zero
      -- Cumulative vertex angle from `u 0`.
      let cumU : ℕ → ℝ := fun m ↦
        ∑ s ∈ Finset.range m,
          cwAngle (u ⟨s % Γ.r, Nat.mod_lt _ Γ.r_pos⟩)
                  (u ⟨(s + 1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩)
      have hcumU_full : cumU Γ.r = 2 * Real.pi := by
        dsimp only [cumU]
        rw [← Fin.sum_univ_eq_sum_range, ← Γ.wind_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hs : (⟨s.1 % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ : Fin Γ.r) = s := by
          apply Fin.ext; exact Nat.mod_eq_of_lt s.2
        have hsn : (⟨(s.1 + 1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ : Fin Γ.r) = Γ.next s := rfl
        rw [hs, hsn]; rfl
      have hcumU_step : ∀ s : ℕ,
          0 < cwAngle (u ⟨s % Γ.r, Nat.mod_lt _ Γ.r_pos⟩)
                      (u ⟨(s + 1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩) := fun s ↦ by
        let k : Fin Γ.r := ⟨s % Γ.r, Nat.mod_lt _ Γ.r_pos⟩
        have hnx : Γ.next k = ⟨(s + 1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ := by
          apply Fin.ext; simp [next, cycNext, k, Nat.mod_add_mod]
        rw [← hnx]
        exact ((cwAngle_pos_and_lt_pi_iff (hu k) (hu (Γ.next k))).mpr (Γ.cw_edge k)).1
      have hcumU_eq : ∀ (m : ℕ) (hm : m < Γ.r), cwAngle (u i0) (u ⟨m, hm⟩) = cumU m := by
        intro m hm
        induction m with
        | zero =>
          simp only [cumU, Finset.range_zero, Finset.sum_empty]
          exact cwAngle_self (hu i0)
        | succ m ih =>
          have hih := ih (by omega)
          have hlt2 : cumU (m + 1) < 2 * Real.pi := by
            rw [← hcumU_full]
            refine Finset.sum_lt_sum_of_subset (Finset.range_mono hm.le)
              (Finset.mem_range.mpr hm) (by simp) (hcumU_step (m + 1))
              (fun s _ _ ↦ (hcumU_step s).le)
          have hstep : cumU (m + 1) = cumU m +
              cwAngle (u ⟨m, by omega⟩) (u ⟨m + 1, hm⟩) := by
            dsimp only [cumU]; rw [Finset.sum_range_succ]
            have h1 : (⟨m % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ : Fin Γ.r) = ⟨m, by omega⟩ := by
              apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
            have h2 : (⟨(m + 1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ : Fin Γ.r) = ⟨m + 1, hm⟩ := by
              apply Fin.ext; exact Nat.mod_eq_of_lt hm
            rw [h1, h2]
          let a := u i0
          let b := u ⟨m, by omega⟩
          let c := u ⟨m + 1, hm⟩
          have hab := cwAngle_eq_rayAngle_sub_add_windBit (hu i0) (hu ⟨m, by omega⟩)
          have hbc := cwAngle_eq_rayAngle_sub_add_windBit (hu ⟨m, by omega⟩) (hu ⟨m + 1, hm⟩)
          have hac := cwAngle_eq_rayAngle_sub_add_windBit (hu i0) (hu ⟨m + 1, hm⟩)
          let k : ℤ := (windBit a b : ℤ) + (windBit b c : ℤ) - (windBit a c : ℤ)
          have hdiff : cwAngle a b + cwAngle b c - cwAngle a c = 2 * Real.pi * (k : ℝ) := by
            dsimp only [k, a, b, c]; push_cast; linarith
          have h1 := cwAngle_nonneg a b
          have h2 := cwAngle_nonneg b c
          have h3 := cwAngle_nonneg a c
          have h4 := cwAngle_lt_two_pi a c
          have hpi : 0 < Real.pi := Real.pi_pos
          have hk0 : k = 0 := by
            have hgt' : (-1 : ℝ) < (k : ℝ) := by nlinarith
            have hlt' : (k : ℝ) < 1 := by nlinarith
            have h1z : (-1 : ℤ) < k := by exact_mod_cast hgt'
            have h2z : k < (1 : ℤ) := by exact_mod_cast hlt'
            omega
          rw [hk0] at hdiff; simp only [Int.cast_zero, mul_zero] at hdiff
          linarith
      -- Choose the largest `m < Γ.r` with `cumU m ≤ cwAngle (u i0) v`.
      let θ := cwAngle (u i0) v
      have hθ0 : 0 ≤ θ := cwAngle_nonneg _ _
      have hθ2 : θ < 2 * Real.pi := cwAngle_lt_two_pi _ _
      let Sidx : Finset (Fin Γ.r) := by classical exact Finset.univ.filter fun i ↦ cumU i.1 ≤ θ
      have h0mem : i0 ∈ Sidx := by
        classical
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa only [i0, cumU, Finset.range_zero, Finset.sum_empty] using hθ0
      let i : Fin Γ.r := Sidx.max' ⟨i0, h0mem⟩
      have hi_mem : i ∈ Sidx := Finset.max'_mem Sidx ⟨i0, h0mem⟩
      have hi_le : cumU i.1 ≤ θ := by classical exact (Finset.mem_filter.mp hi_mem).2
      have hi_next_gt : θ < cumU (i.1 + 1) := by
        by_cases hlast : i.1 + 1 = Γ.r
        · rwa [hlast, hcumU_full]
        · have hlt_r : i.1 + 1 < Γ.r := by omega
          by_contra hle'
          push Not at hle'
          have hmem' : (⟨i.1 + 1, hlt_r⟩ : Fin Γ.r) ∈ Sidx := by
            classical exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle'⟩
          have hle_max : (⟨i.1 + 1, hlt_r⟩ : Fin Γ.r) ≤ i := Finset.le_max' Sidx _ hmem'
          change i.1 + 1 ≤ i.1 at hle_max
          omega
      -- Show `v = α • u i + β • u (Γ.next i)` with `α, β ≥ 0`.
      have hcone : ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ v = α • u i + β • u (Γ.next i) := by
        rcases eq_or_lt_of_le hi_le with heq | hlt_i
        · have h0 : cwAngle (u i) v = 0 :=
            cwAngle_eq_zero_of_cwAngle_eq (hu i0) (hu i) hv (by rw [hcumU_eq i.1 i.2, heq])
          obtain ⟨hdet0, hdot_pos⟩ := (cwAngle_eq_zero_iff (hu i) hv).mp h0
          let α : ℝ := dot2 v (u i) / (u i 0 ^ 2 + u i 1 ^ 2)
          have hden : 0 < u i 0 ^ 2 + u i 1 ^ 2 := by
            rw [← norm_sq_toComplex]; positivity [norm_toComplex_pos (hu i)]
          have hdot_sym : dot2 v (u i) = dot2 (u i) v := by
            simp only [dot2_eq_coords]; ring
          refine ⟨α, 0, div_nonneg (by linarith) hden.le, le_rfl, ?_⟩
          rw [zero_smul, add_zero]
          refine pt2_ext ?_ ?_
          · simp only [PiLp.smul_apply, smul_eq_mul, α, dot2_eq_coords]
            rw [div_mul_eq_mul_div, eq_div_iff hden.ne']
            simp only [det2_eq_coords] at hdet0
            linear_combination -u i 1 * hdet0
          · simp only [PiLp.smul_apply, smul_eq_mul, α, dot2_eq_coords]
            rw [div_mul_eq_mul_div, eq_div_iff hden.ne']
            simp only [det2_eq_coords] at hdet0
            linear_combination u i 0 * hdet0
        · -- `0 < cwAngle (u i) v < cwAngle (u i) (u (Γ.next i)) < π`.
          have hadd_v := cwAngle_add_of_lt (hu i0) (hu i) hv (by rw [hcumU_eq i.1 i.2]; exact hlt_i)
          have hstep_i : cumU (i.1 + 1) = cumU i.1 + cwAngle (u i) (u (Γ.next i)) := by
            dsimp only [cumU]; rw [Finset.sum_range_succ]
            have h1 : (⟨i.1 % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ : Fin Γ.r) = i := by
              apply Fin.ext; exact Nat.mod_eq_of_lt i.2
            have h2 : (⟨(i.1 + 1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ : Fin Γ.r) = Γ.next i := rfl
            rw [h1, h2]
          have hlt_ang : cwAngle (u i) v < cwAngle (u i) (u (Γ.next i)) := by
            rw [hcumU_eq i.1 i.2] at hadd_v
            linarith
          have hlt_pi : cwAngle (u i) (u (Γ.next i)) < Real.pi :=
            ((cwAngle_pos_and_lt_pi_iff (hu i) (hu (Γ.next i))).mpr (Γ.cw_edge i)).2
          obtain ⟨α, β, hα, hβ, hcomb⟩ := pos_comb_of_cwAngle_between (hu i) hv (hu (Γ.next i))
            hadd_v.2 hlt_ang hlt_pi
          exact ⟨α, β, hα.le, hβ.le, hcomb⟩
      obtain ⟨α, β, hα, hβ, hcomb⟩ := hcone
      have hx_eq : x = (1 - α - β) • Γ.center + α • Γ.verts i + β • Γ.verts (Γ.next i) := by
        have hv' : x = Γ.center + v := by simp only [v]; abel
        rw [hv', hcomb]
        simp only [u]
        ext k
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have heval_x : (Γ.edgeHp i).eval x = (1 - α - β) * (Γ.edgeHp i).eval Γ.center := by
        have h1 : (Γ.edgeHp i).eval x = (Γ.edgeHp i).eval Γ.center +
            α * ((Γ.edgeHp i).eval (Γ.verts i) - (Γ.edgeHp i).eval Γ.center) +
            β * ((Γ.edgeHp i).eval (Γ.verts (Γ.next i)) - (Γ.edgeHp i).eval Γ.center) := by
          rw [hx_eq]
          simp only [Halfplane.eval_eq_linear, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [h1, Γ.eval_left i, Γ.eval_right' i]
        ring
      have hxi : (Γ.edgeHp i).eval x ≤ 0 := hx i
      have hcp : (Γ.edgeHp i).eval Γ.center < 0 := Γ.center_neg i
      have hsum_le : α + β ≤ 1 := by nlinarith
      exact ⟨i, α, β, hα, hβ, hsum_le, hx_eq⟩
  · rintro ⟨i, α, β, hα, hβ, hab, rfl⟩ j
    have heval : (Γ.edgeHp j).eval ((1 - α - β) • Γ.center + α • Γ.verts i +
        β • Γ.verts (Γ.next i)) =
        (1 - α - β) * (Γ.edgeHp j).eval Γ.center + α * (Γ.edgeHp j).eval (Γ.verts i) +
        β * (Γ.edgeHp j).eval (Γ.verts (Γ.next i)) := by
      simp only [Halfplane.eval_eq_linear, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [heval]
    have h1 := (Γ.center_neg j).le
    have h2 := Γ.eval_vert_nonpos j i
    have h3 := Γ.eval_vert_nonpos j (Γ.next i)
    nlinarith

theorem isIrreducible_hpSet : IsIrreducible Γ.hpSet := by
  classical
  intro K hK hred
  obtain ⟨j, _, rfl⟩ := mem_fsetImage.mp hK
  rw [isRedundant_iff_subset hK, fsetErase_eq_erase] at hred
  let mid : Point 2 := ((1 / 2 : ℝ) • Γ.verts j) + ((1 / 2 : ℝ) • Γ.verts (Γ.next j))
  have hmid_in : mid ∈ Γ.edgeHp j := by
    rw [Halfplane.mem_iff_eval, Halfplane.eval_convexComb, Γ.eval_left j, Γ.eval_right' j]
    norm_num
  obtain ⟨J, hJe, hmidJ⟩ := mem_hpUnion_iff.mp (hred hmid_in)
  obtain ⟨hJne, hJR⟩ := Finset.mem_erase.mp hJe
  obtain ⟨i, _, rfl⟩ := mem_fsetImage.mp hJR
  have hij : i ≠ j := fun h ↦ hJne (by rw [h])
  have hlt_l : (Γ.edgeHp i).eval (Γ.verts j) ≤ 0 := Γ.eval_vert_nonpos i j
  have hlt_r : (Γ.edgeHp i).eval (Γ.verts (Γ.next j)) ≤ 0 := Γ.eval_vert_nonpos i (Γ.next j)
  have hone_neg : (Γ.edgeHp i).eval (Γ.verts j) < 0 ∨
      (Γ.edgeHp i).eval (Γ.verts (Γ.next j)) < 0 := by
    by_cases h1 : j = Γ.next i
    · right
      refine Γ.eval_vert_neg_of_ne i (Γ.next j) ?_ ?_
      · intro h2
        have h3 : Γ.next (Γ.next i) = i := by rw [← h1, h2]
        have hr3 := Γ.hr
        have hval := congrArg Fin.val h3
        simp only [next, cycNext, Nat.mod_add_mod] at hval
        have hi := i.2
        have hbad : (i.1 + 2) % Γ.r ≠ i.1 := by
          by_cases hlt : i.1 + 2 < Γ.r
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        exact hbad hval
      · intro h2
        have := congrArg (cycPrev Γ.r_pos) h2
        simp only [next, cycPrev_next] at this
        exact hij this.symm
    · exact Or.inl (Γ.eval_vert_neg_of_ne i j hij.symm h1)
  have hmid_neg : (Γ.edgeHp i).eval mid < 0 := by
    dsimp only [mid]
    rw [Halfplane.eval_convexComb]
    have h0 : (1 : ℝ) - 1 / 2 - 1 / 2 = 0 := by ring
    rw [h0, zero_mul, add_zero]
    rcases hone_neg with h | h <;> linarith
  have hmid_nn : 0 ≤ (Γ.edgeHp i).eval mid := hmidJ
  linarith

theorem hpUnion_ne_univ : hpUnion Γ.hpSet ≠ Set.univ := by
  intro huniv
  have hc : Γ.center ∈ hpUnion Γ.hpSet := by rw [huniv]; trivial
  obtain ⟨K, hK, hcK⟩ := mem_hpUnion_iff.mp hc
  obtain ⟨i, _, rfl⟩ := mem_fsetImage.mp hK
  have h1 := Γ.center_neg i
  have h2 : 0 ≤ (Γ.edgeHp i).eval Γ.center := hcK
  linarith

theorem isRegular_hpSet : IsRegular Γ.hpSet := by
  refine ⟨Γ.isIrreducible_hpSet, Γ.hpUnion_ne_univ, ?_⟩
  have hsub : (hpUnion Γ.hpSet)ᶜ ⊆ Γ.region := by
    rw [← Γ.interior_eq_compl_hpUnion]
    intro x hx
    simp only [interior, region, Set.mem_iInter, Set.mem_ofPred_eq] at hx ⊢
    exact fun i ↦ (hx i).le
  have hbd_reg : Bornology.IsBounded Γ.region := by
    rw [Γ.region_eq_union_tri]
    refine Bornology.isBounded_iUnion.mpr fun i ↦ ?_
    let R : ℝ := max (‖Γ.center‖) (max (‖Γ.verts i‖) (‖Γ.verts (Γ.next i)‖))
    refine Metric.isBounded_closedBall (x := (0 : Point 2)) (r := R) |>.subset ?_
    rintro x ⟨α, β, hα, hβ, hab, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := norm_add_le ((1 - α - β) • Γ.center + α • Γ.verts i) (β • Γ.verts (Γ.next i))
    have h2 := norm_add_le ((1 - α - β) • Γ.center) (α • Γ.verts i)
    rw [norm_smul, Real.norm_of_nonneg hβ] at h1
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hα] at h2
    have hr1 : ‖Γ.center‖ ≤ R := le_max_left _ _
    have hr2 : ‖Γ.verts i‖ ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
    have hr3 : ‖Γ.verts (Γ.next i)‖ ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
    nlinarith
  have hclosed_reg : IsClosed Γ.region := by
    refine isClosed_iInter fun i ↦ ?_
    have hcont : Continuous (fun x : Point 2 ↦ (Γ.edgeHp i).eval x) := by
      simp only [Halfplane.eval_eq_linear]
      fun_prop
    exact isClosed_le hcont continuous_const
  exact hbd_reg.subset (closure_minimal hsub hclosed_reg)

theorem isSetCover_iff_no_interior (S : Finset (Point 2)) :
    IsSetCover S Γ.hpSet ↔ ∀ p ∈ S, p ∉ Γ.interior := by
  rw [Γ.interior_eq_compl_hpUnion]
  constructor
  · intro hcov p hp hnot
    obtain ⟨K, hK, hpK⟩ := hcov p hp
    exact hnot (mem_hpUnion_iff.mpr ⟨K, hK, hpK⟩)
  · intro hall p hp
    have hmem : p ∈ hpUnion Γ.hpSet := by
      by_contra hnot
      exact hall p hp hnot
    exact mem_hpUnion_iff.mp hmem

end HCompatiblePolygon

end Papers.arxiv_2305_03985
