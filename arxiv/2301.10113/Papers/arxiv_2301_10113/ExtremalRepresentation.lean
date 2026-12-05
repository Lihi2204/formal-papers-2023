module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads Stehr, Anders Rønn-Nielsen, "Extremes
   of regularly varying stochastic volatility fields", arXiv:2301.10113v1,
   https://arxiv.org/abs/2301.10113v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10113.ExtremalApproximation

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Extremal Exponential and Cluster-Boundary Representations (Appendix C, Lemmas 15–16)

Formalizes Appendix C Lemmas 15–16 (`\label{lem:maxvsJkasse}` and `\label{lem:JsetandAset}`) of
Mads Stehr and Anders Rønn-Nielsen, *Extremes of regularly varying stochastic volatility fields*
(`arXiv:2301.10113v1`), including the intermediate adjacent-box exceedance bound used in the
extremal cluster-counting theorems.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2301_10113

/-! ### 1. Elementary Measure, Exponential, and Shrunk-Box Helpers -/

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

private lemma measureReal_le_one_prob {P : Measure Ω} [IsProbabilityMeasure P] (E : Set Ω) :
    P.real E ≤ 1 :=
  (measureReal_mono (Set.subset_univ E) (measure_ne_top P _)).trans_eq (by simp)

private lemma abs_exp_neg_sub_exp_neg_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  have hstep {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : Real.exp (-a) - Real.exp (-b) ≤ b - a := by
    have h1 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by
      have := Real.add_one_le_exp (-(b - a)); linarith
    have h2 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
    have h3 : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    rw [h3]; nlinarith [Real.exp_pos (-a)]
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg huv))),
      abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
    exact hstep hu huv
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg hvu))), neg_sub,
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hstep hv hvu

private lemma nullMeasurableSet_fieldMaxGt {P : Measure Ω} {R : (Fin d → ℤ) → Ω → ℝ}
    (hR : IsStationaryField P R) (y : (Fin d → ℤ) → ℝ) (A : Finset (Fin d → ℤ)) (r : ℝ) :
    NullMeasurableSet (fieldMaxGt (fun v ω ↦ y v * R v ω) A r) P := by
  rw [show fieldMaxGt (fun v ω ↦ y v * R v ω) A r = ⋃ v ∈ A, {ω | r < y v * R v ω} by
    ext ω; simp [mem_fieldMaxGt_iff]]
  exact Finset.nullMeasurableSet_biUnion A fun v _ ↦
    nullMeasurableSet_lt aemeasurable_const (aemeasurable_const.mul (hR.aemeasurable v))

private lemma measureReal_fieldMaxLe_eq_one_sub {P : Measure Ω} [IsProbabilityMeasure P]
    {R : (Fin d → ℤ) → Ω → ℝ} (hR : IsStationaryField P R) (y : (Fin d → ℤ) → ℝ)
    (A : Finset (Fin d → ℤ)) (r : ℝ) :
    P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) A r) =
      1 - P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) A r) := by
  rw [← compl_fieldMaxGt, measureReal_compl₀ (nullMeasurableSet_fieldMaxGt hR y A r)]; simp

private lemma measureReal_fieldMaxLe_sub_le {P : Measure Ω} [IsFiniteMeasure P]
    (f : (Fin d → ℤ) → Ω → ℝ) {H J : Finset (Fin d → ℤ)} (hHJ : H ⊆ J) (r : ℝ) :
    0 ≤ P.real (fieldMaxLe f H r) - P.real (fieldMaxLe f J r) ∧
      P.real (fieldMaxLe f H r) - P.real (fieldMaxLe f J r) ≤
        P.real (fieldMaxGt f (J \ H) r) := by
  refine ⟨sub_nonneg.mpr (measureReal_mono (fieldMaxLe_anti hHJ r) (measure_ne_top P _)), ?_⟩
  have hsub : fieldMaxLe f H r ⊆ fieldMaxLe f J r ∪ fieldMaxGt f (J \ H) r := by
    intro ω hH
    by_cases hJ : ∀ v ∈ J, f v ω ≤ r
    · exact Or.inl (mem_fieldMaxLe_iff.mpr hJ)
    · push Not at hJ; obtain ⟨v, hvJ, hgt⟩ := hJ
      refine Or.inr (mem_fieldMaxGt_iff.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hvJ, fun hvH ↦ ?_⟩, hgt⟩)
      exact not_lt.mpr (mem_fieldMaxLe_iff.mp hH v hvH) hgt
  have := measureReal_mono hsub (measure_ne_top P _)
  have := measureReal_union_le (μ := P) (s₁ := fieldMaxLe f J r) (s₂ := fieldMaxGt f (J \ H) r)
  linarith

private lemma neg_log_one_sub_eq_add_tsum {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    -Real.log (1 - p) = p + ∑' j : ℕ, ((j + 2 : ℕ) : ℝ)⁻¹ * p ^ (j + 2) := by
  have hsum := Real.hasSum_pow_div_log_of_abs_lt_one (x := p) (by rwa [abs_of_nonneg hp0])
  rw [← hsum.tsum_eq, hsum.summable.tsum_eq_zero_add]
  simp only [zero_add, pow_one, Nat.cast_zero, div_one]
  congr 1; refine tsum_congr fun j ↦ ?_; rw [div_eq_inv_mul]; push_cast; ring

private lemma exists_shrunkGridBox_eps {t_seq : ℕ → Fin d → ℕ} {x_seq γ : ℕ → Fin d → ℝ}
    (ht_pos : ∀ n l, 0 < t_seq n l) (ht_top : TendstoCoordAtTop (fun n l ↦ (t_seq n l : ℝ)))
    (hγ_pos : ∀ n l, 0 < γ n l) (hγ_o : IsLittleOCoord γ (fun n l ↦ (t_seq n l : ℝ))) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ z,
      ((gridBox (t_seq n) (x_seq n) z \
        shrunkGridBox (t_seq n) (x_seq n) (γ n) z).card : ℝ) /
        (coordProdNat (t_seq n) : ℝ) ≤ ε n := by
  let ε n := ((gridBox (t_seq n) (x_seq n) 0 \
    shrunkGridBox (t_seq n) (x_seq n) (γ n) 0).card : ℝ) / (coordProdNat (t_seq n) : ℝ)
  have hγ_nn n l : 0 ≤ γ n l := (hγ_pos n l).le
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.sub
      (tendsto_card_shrunkGridBox_div (x := x_seq) ht_top hγ_nn hγ_o 0)
    rw [sub_self] at h1
    refine h1.congr fun n ↦ ?_
    have htp : (0 : ℝ) < coordProdNat (t_seq n) := Nat.cast_pos.mpr (coordProdNat_pos (ht_pos n))
    have hsub := shrunkGridBox_subset_gridBox (t := t_seq n) (x := x_seq n) (hγ_nn n) 0
    dsimp [ε]
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub),
      card_gridBox, sub_div, div_self htp.ne']
  refine ⟨ε, hε_lim, ?_⟩
  have hceil : ∀ᶠ n in atTop, ∀ l, ⌈γ n l⌉ ≤ (t_seq n l : ℤ) := by
    rw [eventually_all]; intro l
    filter_upwards [(isLittleOCoord_iff.mp hγ_o l).eventually (Iio_mem_nhds zero_lt_one)] with n hn
    have htl : (0 : ℝ) < t_seq n l := Nat.cast_pos.mpr (ht_pos n l)
    exact Int.ceil_le.mpr (by exact_mod_cast ((div_lt_one htl).mp hn).le)
  filter_upwards [hceil] with n hcn z
  have hsub z' := shrunkGridBox_subset_gridBox (t := t_seq n) (x := x_seq n) (hγ_nn n) z'
  dsimp [ε]
  rw [Finset.card_sdiff_of_subset (hsub z), Finset.card_sdiff_of_subset (hsub 0),
    card_gridBox, card_gridBox, card_shrunkGridBox (hγ_nn n) hcn z,
    card_shrunkGridBox (hγ_nn n) hcn 0]

private lemma exists_twoSidedShrunkGridBox_eps {t_seq : ℕ → Fin d → ℕ} {x_seq γ : ℕ → Fin d → ℝ}
    (ht_pos : ∀ n l, 0 < t_seq n l) (ht_top : TendstoCoordAtTop (fun n l ↦ (t_seq n l : ℝ)))
    (hγ_pos : ∀ n l, 0 < γ n l) (hγ_o : IsLittleOCoord γ (fun n l ↦ (t_seq n l : ℝ))) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ z,
      ((gridBox (t_seq n) (x_seq n) z \
        twoSidedShrunkGridBox (t_seq n) (x_seq n) (γ n) z).card : ℝ) /
        (coordProdNat (t_seq n) : ℝ) ≤ ε n := by
  let ε n := ((innerMarginStrip (t_seq n) (x_seq n) (γ n) 0).card : ℝ) /
    (coordProdNat (t_seq n) : ℝ)
  have hγ_nn n l : 0 ≤ γ n l := (hγ_pos n l).le
  refine ⟨ε, (tendsto_card_innerMarginStrip_div (x := x_seq) ht_top hγ_nn hγ_o 0).congr
    fun n ↦ by dsimp [ε]; rw [card_gridBox], ?_⟩
  have hceil : ∀ᶠ n in atTop, ∀ l, 2 * ⌈γ n l⌉ ≤ (t_seq n l : ℤ) := by
    rw [eventually_all]; intro l
    filter_upwards [(isLittleOCoord_iff.mp hγ_o l).eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      (tendstoCoordAtTop_iff.mp ht_top l).eventually_ge_atTop 4] with n hdiv hge
    have htl : (0 : ℝ) < t_seq n l := Nat.cast_pos.mpr (ht_pos n l)
    have hlt : γ n l < (t_seq n l : ℝ) / 4 := by
      have := (div_lt_iff₀ htl).mp hdiv; linarith
    have hcr : (2 * ⌈γ n l⌉ : ℤ) ≤ (t_seq n l : ℤ) := by
      have h1 : (⌈γ n l⌉ : ℝ) < γ n l + 1 := Int.ceil_lt_add_one (γ n l)
      have h2 : ((2 * ⌈γ n l⌉ : ℤ) : ℝ) < ((t_seq n l : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast h2.le
    exact hcr
  filter_upwards [hceil] with n hcn z
  have hsub z' := twoSidedShrunkGridBox_subset_gridBox (t := t_seq n) (x := x_seq n) (hγ_nn n) z'
  dsimp [ε]; rw [innerMarginStrip_def, Finset.card_sdiff_of_subset (hsub z),
    Finset.card_sdiff_of_subset (hsub 0), card_gridBox, card_gridBox,
    card_twoSidedShrunkGridBox (hγ_nn n) hcn z, card_twoSidedShrunkGridBox (hγ_nn n) hcn 0]

private lemma measureReal_fieldMaxGt_inter_fieldMaxLe_eq_sum {P : Measure Ω} [IsFiniteMeasure P]
    {R : (Fin d → ℤ) → Ω → ℝ} (hR : IsStationaryField P R) (lo : LinearOrder (Fin d → ℤ))
    (y : (Fin d → ℤ) → ℝ) (J B : Finset (Fin d → ℤ)) (r : ℝ) :
    P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) J r ∩ fieldMaxLe (fun v ω ↦ y v * R v ω) B r) =
      ∑ v ∈ J, P.real {ω | (∀ u ∈ J, lo.lt v u → y u * R u ω ≤ r) ∧
        (∀ u ∈ B, y u * R u ω ≤ r) ∧ r < y v * R v ω} := by
  classical
  let E (v : Fin d → ℤ) : Set Ω :=
    {ω | (∀ u ∈ J, lo.lt v u → y u * R u ω ≤ r) ∧ (∀ u ∈ B, y u * R u ω ≤ r) ∧ r < y v * R v ω}
  have hunion : fieldMaxGt (fun v ω ↦ y v * R v ω) J r ∩ fieldMaxLe (fun v ω ↦ y v * R v ω) B r =
      ⋃ v ∈ J, E v := by
    ext ω; simp only [Set.mem_inter_iff, mem_fieldMaxGt_iff, mem_fieldMaxLe_iff, Set.mem_iUnion, E,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨v₀, hv₀, hgt₀⟩, hB⟩
      let S := J.filter fun v ↦ r < y v * R v ω
      have hSne : S.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨hv₀, hgt₀⟩⟩
      let _ : LinearOrder (Fin d → ℤ) := lo
      let v := S.max' hSne
      have hvS : v ∈ S := Finset.max'_mem S hSne
      refine ⟨v, (Finset.mem_filter.mp hvS).1, fun u huJ hlt ↦ ?_, hB, (Finset.mem_filter.mp hvS).2⟩
      by_contra hnot; have huS : u ∈ S := Finset.mem_filter.mpr ⟨huJ, not_le.mp hnot⟩
      exact not_lt.mpr (Finset.le_max' S u huS) hlt
    · rintro ⟨v, hvJ, _, hB, hgt⟩; exact ⟨⟨v, hvJ, hgt⟩, hB⟩
  have hdisj : (J : Set (Fin d → ℤ)).Pairwise (AEDisjoint P on E) := fun v₁ hv₁ v₂ hv₂ hne ↦ by
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_)
    let _ : LinearOrder (Fin d → ℤ) := lo
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_lt.mpr (h1.1 v₂ hv₂ hlt) h2.2.2
    · exact not_lt.mpr (h2.1 v₁ hv₁ hgt) h1.2.2
  have hmeas (v : Fin d → ℤ) (_ : v ∈ J) : NullMeasurableSet (E v) P := by
    have h1 : NullMeasurableSet {ω | ∀ u ∈ J, lo.lt v u → y u * R u ω ≤ r} P := by
      rw [show {ω | ∀ u ∈ J, lo.lt v u → y u * R u ω ≤ r} =
          ⋂ u ∈ J.filter (fun u ↦ lo.lt v u), {ω | y u * R u ω ≤ r} by ext ω; simp]
      exact Finset.nullMeasurableSet_biInter _ fun u _ ↦
        nullMeasurableSet_le (aemeasurable_const.mul (hR.aemeasurable u)) aemeasurable_const
    have h2 : NullMeasurableSet {ω | ∀ u ∈ B, y u * R u ω ≤ r} P := by
      rw [show {ω | ∀ u ∈ B, y u * R u ω ≤ r} = ⋂ u ∈ B, {ω | y u * R u ω ≤ r} by ext ω; simp]
      exact Finset.nullMeasurableSet_biInter _ fun u _ ↦
        nullMeasurableSet_le (aemeasurable_const.mul (hR.aemeasurable u)) aemeasurable_const
    have h3 : NullMeasurableSet {ω | r < y v * R v ω} P :=
      nullMeasurableSet_lt aemeasurable_const (aemeasurable_const.mul (hR.aemeasurable v))
    exact h1.inter (h2.inter h3)
  rw [hunion, measureReal_biUnion_finset₀ hdisj hmeas]

private lemma measureReal_fieldMaxGt_eq_sum {P : Measure Ω} [IsFiniteMeasure P]
    {R : (Fin d → ℤ) → Ω → ℝ} (hR : IsStationaryField P R) (lo : LinearOrder (Fin d → ℤ))
    (y : (Fin d → ℤ) → ℝ) (J : Finset (Fin d → ℤ)) (r : ℝ) :
    P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) J r) =
      ∑ v ∈ J, P.real {ω | (∀ u ∈ J, lo.lt v u → y u * R u ω ≤ r) ∧ r < y v * R v ω} := by
  have h0 := measureReal_fieldMaxGt_inter_fieldMaxLe_eq_sum hR lo y J ∅ r
  simpa [fieldMaxLe_def] using h0

end Helpers

/-! ### 2. Pointwise Cores for Appendix C, Lemmas 15 & 16 -/

section PointwiseCore

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D Benc : ℕ → Finset (Fin d → ℤ)} {t_seq : ℕ → Fin d → ℕ} {x_seq : ℕ → Fin d → ℝ}
  {lo : LinearOrder (Fin d → ℤ)} {R : (Fin d → ℤ) → Ω → ℝ} {a : ℕ → ℝ} {y : (Fin d → ℤ) → ℝ}
  {x : ℝ}

private lemma tendsto_fieldMaxLe_biUnion_sub_exp_pointwise
    (hR : IsStationaryField P R) (hgeom : IsBoxApproxGeometry D t_seq x_seq)
    (γ : ℕ → Fin d → ℝ) (hγ_pos : ∀ n l, 0 < γ n l)
    (hγ_o : IsLittleOCoord γ (fun n l ↦ (t_seq n l : ℝ)))
    (S : ℕ → Finset (Fin d → ℤ)) (hS : ∀ n, S n ⊆ outerBoxIndices (t_seq n) (x_seq n) (D n))
    (hmix1 : ∀ (H : ℕ → (Fin d → ℤ) → Finset (Fin d → ℤ)),
      (∀ n, ∀ z ∈ S n, H n z ⊆ gridBox (t_seq n) (x_seq n) z) →
      (∀ n, ∀ z₁ ∈ S n, ∀ z₂ ∈ S n, z₁ ≠ z₂ →
        AreCoordSeparated (γ n) (H n z₁ : Set (Fin d → ℤ)) (H n z₂ : Set (Fin d → ℤ))) →
      Tendsto (fun n ↦
        |P.real (⋂ z ∈ S n, fieldMaxLe (fun v ω ↦ y v * R v ω) (H n z) (a n * x)) -
          ∏ z ∈ S n, P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) (H n z) (a n * x))|)
        atTop (𝓝 0))
    (hsubset : ∀ H : ℕ → (Fin d → ℤ) → Finset (Fin d → ℤ),
      (∀ n z, H n z ⊆ gridBox (t_seq n) (x_seq n) z) →
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ z,
        ((gridBox (t_seq n) (x_seq n) z \ H n z).card : ℝ) / (coordProdNat (t_seq n) : ℝ) ≤ ε n) →
      Tendsto (fun n ↦ ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
        (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z \ H n z) (a n * x)))
        atTop (𝓝 0))
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
      ∑ v ∈ gridBox (t_seq n) (x_seq n) z, P.real {ω | a n * x < y v * R v ω} < ε)
    (hexp : Tendsto (fun n ↦ ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), ∑' j : ℕ,
      ((j + 2 : ℕ) : ℝ)⁻¹ * (∑ v ∈ gridBox (t_seq n) (x_seq n) z,
        P.real {ω | a n * x < y v * R v ω}) ^ (j + 2)) atTop (𝓝 0)) :
    Tendsto (fun n ↦
      P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) ((S n).biUnion (gridBox (t_seq n) (x_seq n)))
        (a n * x)) -
      Real.exp (-∑ z ∈ S n, P.real (fieldMaxGt (fun v ω ↦ y v * R v ω)
        (gridBox (t_seq n) (x_seq n) z) (a n * x)))) atTop (𝓝 0) := by
  have ht_pos := (isBoxApproxGeometry_iff.mp hgeom).2.1
  have ht_top := (isBoxApproxGeometry_iff.mp hgeom).2.2.2.1
  let H n z := shrunkGridBox (t_seq n) (x_seq n) (γ n) z
  have hH_sub n z : H n z ⊆ gridBox (t_seq n) (x_seq n) z :=
    shrunkGridBox_subset_gridBox (fun l ↦ (hγ_pos n l).le) z
  have htail : Tendsto (fun n ↦ ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
      P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z \ H n z) (a n * x)))
      atTop (𝓝 0) :=
    hsubset H hH_sub (exists_shrunkGridBox_eps ht_pos ht_top hγ_pos hγ_o)
  have hmixH := hmix1 H (fun n z _ ↦ hH_sub n z) fun n _ _ _ _ hne ↦
    areCoordSeparated_shrunkGridBox (t_seq n) (x_seq n) (γ n) hne
  have hprod_lim : Tendsto (fun n ↦
      P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) ((S n).biUnion (gridBox (t_seq n) (x_seq n)))
        (a n * x)) -
      ∏ z ∈ S n, P.real (fieldMaxLe (fun v ω ↦ y v * R v ω)
        (gridBox (t_seq n) (x_seq n) z) (a n * x))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (htail.const_mul 2).add hmixH) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun n ↦ ?_)
    rw [Real.norm_eq_abs]
    have hbiU_eq : fieldMaxLe (fun v ω ↦ y v * R v ω) ((S n).biUnion (gridBox (t_seq n) (x_seq n)))
        (a n * x) = ⋂ z ∈ S n, fieldMaxLe (fun v ω ↦ y v * R v ω)
          (gridBox (t_seq n) (x_seq n) z) (a n * x) := by
      ext ω; simp only [mem_fieldMaxLe_iff, Finset.mem_biUnion, Set.mem_iInter]
      exact ⟨fun h z hz v hv ↦ h v ⟨z, hz, hv⟩, fun h v ⟨z, hz, hv⟩ ↦ h z hz v hv⟩
    have h1 : |P.real (fieldMaxLe (fun v ω ↦ y v * R v ω)
        ((S n).biUnion (gridBox (t_seq n) (x_seq n))) (a n * x)) -
        P.real (⋂ z ∈ S n, fieldMaxLe (fun v ω ↦ y v * R v ω) (H n z) (a n * x))| ≤
        ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
          (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z \ H n z) (a n * x)) := by
      rw [hbiU_eq, abs_sub_comm]
      have hsub1 : (⋂ z ∈ S n, fieldMaxLe (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z)
          (a n * x)) ⊆ ⋂ z ∈ S n, fieldMaxLe (fun v ω ↦ y v * R v ω) (H n z) (a n * x) :=
        Set.iInter₂_mono fun z _ ↦ fieldMaxLe_anti (hH_sub n z) _
      have hsub2 : (⋂ z ∈ S n, fieldMaxLe (fun v ω ↦ y v * R v ω) (H n z) (a n * x)) ⊆
          (⋂ z ∈ S n, fieldMaxLe (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x))
            ∪ ⋃ z ∈ S n, fieldMaxGt (fun v ω ↦ y v * R v ω)
              (gridBox (t_seq n) (x_seq n) z \ H n z) (a n * x) := by
        intro ω hω
        by_cases hall : ∀ z ∈ S n, ∀ v ∈ gridBox (t_seq n) (x_seq n) z, y v * R v ω ≤ a n * x
        · exact Or.inl (Set.mem_iInter₂.mpr fun z hz ↦ mem_fieldMaxLe_iff.mpr (hall z hz))
        · push Not at hall; obtain ⟨z, hz, v, hvJ, hgt⟩ := hall
          refine Or.inr (Set.mem_biUnion hz (mem_fieldMaxGt_iff.mpr
            ⟨v, Finset.mem_sdiff.mpr ⟨hvJ, fun hvH ↦ ?_⟩, hgt⟩))
          exact not_lt.mpr (mem_fieldMaxLe_iff.mp (Set.mem_iInter₂.mp hω z hz) v hvH) hgt
      rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hsub1 (measure_ne_top P _)))]
      have hm1 := measureReal_mono hsub2 (measure_ne_top P _)
      have hm2 := measureReal_union_le (μ := P)
        (s₁ := ⋂ z ∈ S n, fieldMaxLe (fun v ω ↦ y v * R v ω)
          (gridBox (t_seq n) (x_seq n) z) (a n * x))
        (s₂ := ⋃ z ∈ S n, fieldMaxGt (fun v ω ↦ y v * R v ω)
          (gridBox (t_seq n) (x_seq n) z \ H n z) (a n * x))
      have hm3 := measureReal_biUnion_finset_le (μ := P) (S n) fun z ↦
        fieldMaxGt (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z \ H n z) (a n * x)
      have hm4 := Finset.sum_le_sum_of_subset_of_nonneg (hS n)
        (f := fun z ↦ P.real (fieldMaxGt (fun v ω ↦ y v * R v ω)
          (gridBox (t_seq n) (x_seq n) z \ H n z) (a n * x)))
        fun _ _ _ ↦ measureReal_nonneg
      linarith
    have h2 : |∏ z ∈ S n, P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) (H n z) (a n * x)) -
        ∏ z ∈ S n, P.real (fieldMaxLe (fun v ω ↦ y v * R v ω)
          (gridBox (t_seq n) (x_seq n) z) (a n * x))| ≤
        ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
          (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z \ H n z) (a n * x)) := by
      refine (abs_prod_sub_prod_le_sum (S n)
        (fun _ _ ↦ ⟨measureReal_nonneg, measureReal_le_one_prob _⟩)
        (fun _ _ ↦ ⟨measureReal_nonneg, measureReal_le_one_prob _⟩)).trans ?_
      refine (Finset.sum_le_sum fun z _ ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (hS n)
        fun _ _ _ ↦ measureReal_nonneg)
      have ⟨hnn, hle⟩ := measureReal_fieldMaxLe_sub_le (P := P) (fun v ω ↦ y v * R v ω)
        (hH_sub n z) (a n * x)
      rwa [abs_of_nonneg hnn]
    have htri1 := abs_sub_le
      (P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) ((S n).biUnion (gridBox (t_seq n) (x_seq n)))
        (a n * x)))
      (P.real (⋂ z ∈ S n, fieldMaxLe (fun v ω ↦ y v * R v ω) (H n z) (a n * x)))
      (∏ z ∈ S n, P.real (fieldMaxLe (fun v ω ↦ y v * R v ω)
        (gridBox (t_seq n) (x_seq n) z) (a n * x)))
    have htri2 := abs_sub_le
      (P.real (⋂ z ∈ S n, fieldMaxLe (fun v ω ↦ y v * R v ω) (H n z) (a n * x)))
      (∏ z ∈ S n, P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) (H n z) (a n * x)))
      (∏ z ∈ S n, P.real (fieldMaxLe (fun v ω ↦ y v * R v ω)
        (gridBox (t_seq n) (x_seq n) z) (a n * x)))
    linarith
  have hexp_lim : Tendsto (fun n ↦
      (∏ z ∈ S n, P.real (fieldMaxLe (fun v ω ↦ y v * R v ω)
        (gridBox (t_seq n) (x_seq n) z) (a n * x))) -
      Real.exp (-∑ z ∈ S n, P.real (fieldMaxGt (fun v ω ↦ y v * R v ω)
        (gridBox (t_seq n) (x_seq n) z) (a n * x)))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hunif (1 / 2) (by norm_num)] with n hunif_n
    rw [Real.norm_eq_abs]
    let p_of z := P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z)
      (a n * x))
    let q_of z := ∑ v ∈ gridBox (t_seq n) (x_seq n) z, P.real {ω | a n * x < y v * R v ω}
    have hpq z : p_of z ≤ q_of z := measureReal_fieldMaxGt_le P _ _ _
    have hplt z (hz : z ∈ S n) : p_of z < 1 :=
      (hpq z).trans_lt ((hunif_n z (hS n hz)).trans (by norm_num))
    have hprod_eq : (∏ z ∈ S n, P.real (fieldMaxLe (fun v ω ↦ y v * R v ω)
        (gridBox (t_seq n) (x_seq n) z) (a n * x))) =
        Real.exp (-∑ z ∈ S n, (-Real.log (1 - p_of z))) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun z hz ↦ ?_
      rw [neg_neg, Real.exp_log (sub_pos.mpr (hplt z hz)), measureReal_fieldMaxLe_eq_one_sub hR]
    rw [hprod_eq]
    have hnn_log : 0 ≤ ∑ z ∈ S n, (-Real.log (1 - p_of z)) := Finset.sum_nonneg fun z hz ↦
      neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr (hplt z hz)).le
        (sub_le_self 1 measureReal_nonneg))
    refine (abs_exp_neg_sub_exp_neg_le hnn_log
      (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)).trans ?_
    rw [← Finset.sum_sub_distrib]
    have heq_rem : ∑ z ∈ S n, (-Real.log (1 - p_of z) - p_of z) =
        ∑ z ∈ S n, ∑' j : ℕ, ((j + 2 : ℕ) : ℝ)⁻¹ * (p_of z) ^ (j + 2) :=
      Finset.sum_congr rfl fun z hz ↦ by
        rw [neg_log_one_sub_eq_add_tsum measureReal_nonneg (hplt z hz)]; ring
    rw [heq_rem, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
      mul_nonneg (by positivity) (pow_nonneg measureReal_nonneg _))]
    refine (Finset.sum_le_sum fun z hz ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (hS n)
      fun _ _ _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (by positivity)
        (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) _))
    have hqlt : q_of z < 1 := (hunif_n z (hS n hz)).trans (by norm_num)
    have hq_nn : 0 ≤ q_of z := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    have hsum_q : Summable (fun j : ℕ ↦ ((j + 2 : ℕ) : ℝ)⁻¹ * (q_of z) ^ (j + 2)) :=
      ((Real.hasSum_pow_div_log_of_abs_lt_one (x := q_of z) (by rwa [abs_of_nonneg hq_nn])).summable
        |>.comp_injective Nat.succ_injective).congr fun j ↦ by
          simp only [Function.comp_apply, pow_succ]; rw [div_eq_inv_mul]; push_cast; ring
    have hle_term (j : ℕ) : ((j + 2 : ℕ) : ℝ)⁻¹ * (p_of z) ^ (j + 2) ≤
        ((j + 2 : ℕ) : ℝ)⁻¹ * (q_of z) ^ (j + 2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg (hpq z) _) (by positivity)
    exact (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_term hsum_q).tsum_le_tsum
      hle_term hsum_q
  simpa using hprod_lim.add hexp_lim

private lemma tendsto_neighborExceedance_pointwise
    (hgeom : IsBoxApproxGeometry D t_seq x_seq)
    (hBenc_sub : ∀ᶠ n in atTop, ∀ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
      gridBox (t_seq n) (x_seq n) z ⊆ Benc n ∧ neighborBoxUnion (t_seq n) (x_seq n) z ⊆ Benc n)
    (hBenc_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun n ↦ ∑ v ∈ Benc n, P.real {ω | a n * x < y v * R v ω}))
    (γ : ℕ → Fin d → ℝ) (hγ_pos : ∀ n l, 0 < γ n l)
    (hγ_o : IsLittleOCoord γ (fun n l ↦ (t_seq n l : ℝ)))
    (hmix2 : ∀ (H B : ℕ → (Fin d → ℤ) → Finset (Fin d → ℤ)),
      (∀ n, ∀ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
        H n z ⊆ gridBox (t_seq n) (x_seq n) z) →
      (∀ n, ∀ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
        B n z ⊆ neighborBoxUnion (t_seq n) (x_seq n) z) →
      (∀ n, ∀ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
        AreCoordSeparated (γ n) (H n z : Set (Fin d → ℤ)) (B n z : Set (Fin d → ℤ))) →
      Tendsto (fun n ↦
        |(∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
            P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (H n z) (a n * x) ∩
              fieldMaxGt (fun v ω ↦ y v * R v ω) (B n z) (a n * x))) -
          (∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
            P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (H n z) (a n * x)) *
              P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (B n z) (a n * x)))|)
        atTop (𝓝 0))
    (hsubset : ∀ H : ℕ → (Fin d → ℤ) → Finset (Fin d → ℤ),
      (∀ n z, H n z ⊆ gridBox (t_seq n) (x_seq n) z) →
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ z,
        ((gridBox (t_seq n) (x_seq n) z \ H n z).card : ℝ) / (coordProdNat (t_seq n) : ℝ) ≤ ε n) →
      Tendsto (fun n ↦ ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
        (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z \ H n z) (a n * x)))
        atTop (𝓝 0))
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
      ∑ v ∈ gridBox (t_seq n) (x_seq n) z, P.real {ω | a n * x < y v * R v ω} < ε) :
    Tendsto (fun n ↦ ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
      P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x) ∩
        fieldMaxGt (fun v ω ↦ y v * R v ω) (neighborBoxUnion (t_seq n) (x_seq n) z) (a n * x)))
      atTop (𝓝 0) := by
  have ht_pos := (isBoxApproxGeometry_iff.mp hgeom).2.1
  have ht_top := (isBoxApproxGeometry_iff.mp hgeom).2.2.2.1
  let H n z := twoSidedShrunkGridBox (t_seq n) (x_seq n) (γ n) z
  let B n z := neighborBoxUnion (t_seq n) (x_seq n) z
  have hH_sub n z : H n z ⊆ gridBox (t_seq n) (x_seq n) z :=
    twoSidedShrunkGridBox_subset_gridBox (fun l ↦ (hγ_pos n l).le) z
  have hstrip : Tendsto (fun n ↦ ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
      P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z \ H n z) (a n * x)))
      atTop (𝓝 0) :=
    hsubset H hH_sub (exists_twoSidedShrunkGridBox_eps ht_pos ht_top hγ_pos hγ_o)
  have hmixHB := hmix2 H B (fun n z _ ↦ hH_sub n z) (fun _ _ _ ↦ Subset.rfl) fun n z _ ↦
    areCoordSeparated_twoSidedShrunkGridBox_neighborBoxUnion (t_seq n) (x_seq n) (γ n) z
  have hprod0 : Tendsto (fun n ↦ ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
      P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (H n z) (a n * x)) *
        P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (B n z) (a n * x))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro δ hδ; obtain ⟨M, hM⟩ := hBenc_bdd
    let K := ((3 : ℝ) ^ d - 1) * max M 0 + 1
    have hK_pos : 0 < K := by
      have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ d := by exact_mod_cast Nat.one_le_pow d 3 (by norm_num)
      have : 0 ≤ ((3 : ℝ) ^ d - 1) * max M 0 := mul_nonneg (by linarith) (le_max_right M 0)
      linarith
    filter_upwards [hunif (δ / K) (div_pos hδ hK_pos), hBenc_sub, eventually_map.mp hM]
      with n hunif_n hsubB hMn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg measureReal_nonneg measureReal_nonneg)]
    have hsum_le : ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
        P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (H n z) (a n * x)) *
          P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (B n z) (a n * x)) ≤
        (δ / K) * (((3 : ℝ) ^ d - 1) * max M 0) := by
      calc _ ≤ ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), (δ / K) *
              ∑ v ∈ B n z, P.real {ω | a n * x < y v * R v ω} := Finset.sum_le_sum fun z hz ↦ by
            have h1 : P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (H n z) (a n * x)) ≤ δ / K :=
              ((measureReal_mono (fieldMaxGt_mono (hH_sub n z) _) (measure_ne_top P _)).trans
                (measureReal_fieldMaxGt_le P _ _ _)).trans (hunif_n z hz).le
            exact mul_le_mul h1 (measureReal_fieldMaxGt_le P _ _ _) measureReal_nonneg
              (div_pos hδ hK_pos).le
        _ = (δ / K) * ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
              ∑ v ∈ B n z, P.real {ω | a n * x < y v * R v ω} := by rw [← Finset.mul_sum]
        _ ≤ (δ / K) * (((3 : ℝ) ^ d - 1) *
              ∑ v ∈ Benc n, P.real {ω | a n * x < y v * R v ω}) :=
            mul_le_mul_of_nonneg_left (sum_neighborBoxUnion_le_enclosing (t_seq n) (x_seq n) _ _
              (B n) (fun _ _ ↦ Subset.rfl) (fun z hz ↦ (hsubB z hz).2)
              fun _ ↦ measureReal_nonneg) (div_pos hδ hK_pos).le
        _ ≤ (δ / K) * (((3 : ℝ) ^ d - 1) * max M 0) := by
            have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ d - 1 := by
              have : (1 : ℝ) ≤ (3 : ℝ) ^ d := by exact_mod_cast Nat.one_le_pow d 3 (by norm_num)
              linarith
            gcongr; exact hMn.trans (le_max_left M 0)
    have hlt_K : ((3 : ℝ) ^ d - 1) * max M 0 < K := by dsimp [K]; linarith
    have h2 : (δ / K) * (((3 : ℝ) ^ d - 1) * max M 0) < (δ / K) * K :=
      mul_lt_mul_of_pos_left hlt_K (div_pos hδ hK_pos)
    rw [div_mul_cancel₀ _ hK_pos.ne'] at h2; exact hsum_le.trans_lt h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hstrip.add hmixHB).add hprod0)
    (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun n ↦ ?_)
  have hsplit : ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
      P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x) ∩
        fieldMaxGt (fun v ω ↦ y v * R v ω) (B n z) (a n * x)) ≤
      (∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
        P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z \ H n z)
          (a n * x))) +
      (∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
        P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (H n z) (a n * x) ∩
          fieldMaxGt (fun v ω ↦ y v * R v ω) (B n z) (a n * x))) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun z _ ↦ ?_
    have hsub : fieldMaxGt (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x) ∩
        fieldMaxGt (fun v ω ↦ y v * R v ω) (B n z) (a n * x) ⊆
        fieldMaxGt (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z \ H n z) (a n * x) ∪
          (fieldMaxGt (fun v ω ↦ y v * R v ω) (H n z) (a n * x) ∩
            fieldMaxGt (fun v ω ↦ y v * R v ω) (B n z) (a n * x)) := by
      intro ω ⟨hJ, hB⟩; obtain ⟨v, hvJ, hgt⟩ := mem_fieldMaxGt_iff.mp hJ
      by_cases hvH : v ∈ H n z
      · exact Or.inr ⟨mem_fieldMaxGt_iff.mpr ⟨v, hvH, hgt⟩, hB⟩
      · exact Or.inl (mem_fieldMaxGt_iff.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hvJ, hvH⟩, hgt⟩)
    exact (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  have habs := le_abs_self ((∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
      P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (H n z) (a n * x) ∩
        fieldMaxGt (fun v ω ↦ y v * R v ω) (B n z) (a n * x))) -
    (∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
      P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (H n z) (a n * x)) *
        P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (B n z) (a n * x))))
  linarith

private lemma tendsto_JsetAndAset_sum_pointwise
    (hR : IsStationaryField P R) (hgeom : IsBoxApproxGeometry D t_seq x_seq)
    (hsdiff : Tendsto (fun n ↦
      ∑ v ∈ outerApprox (t_seq n) (x_seq n) (D n) \ innerApprox (t_seq n) (x_seq n) (D n),
        P.real {ω | a n * x < y v * R v ω}) atTop (𝓝 0))
    (hneigh : Tendsto (fun n ↦ ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
      P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x) ∩
        fieldMaxGt (fun v ω ↦ y v * R v ω) (neighborBoxUnion (t_seq n) (x_seq n) z) (a n * x)))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦
      (∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt (fun v ω ↦ y v * R v ω)
        (gridBox (t_seq n) (x_seq n) z) (a n * x))) -
      (∑ v ∈ D n, P.real {ω | (∀ u ∈ futureBox lo (t_seq n) v, y u * R u ω ≤ a n * x) ∧
        a n * x < y v * R v ω})) atTop (𝓝 0) := by
  have ht_pos := (isBoxApproxGeometry_iff.mp hgeom).2.1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hsdiff.neg) hneigh
    (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
  · have hge_inner : ∑ v ∈ innerApprox (t_seq n) (x_seq n) (D n),
        P.real {ω | (∀ u ∈ futureBox lo (t_seq n) v, y u * R u ω ≤ a n * x) ∧
          a n * x < y v * R v ω} ≤
        ∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt (fun v ω ↦ y v * R v ω)
          (gridBox (t_seq n) (x_seq n) z) (a n * x)) := by
      rw [innerApprox_def, Finset.sum_biUnion fun _ _ _ _ hne ↦
        pairwise_disjoint_gridBox (t_seq n) (x_seq n) hne]
      refine Finset.sum_le_sum fun z _ ↦ ?_
      rw [measureReal_fieldMaxGt_eq_sum hR lo y (gridBox (t_seq n) (x_seq n) z) (a n * x)]
      refine Finset.sum_le_sum fun v hv ↦ measureReal_mono (fun ω ⟨hA, hgt⟩ ↦ ⟨fun u hu hlt ↦ ?_,
        hgt⟩) (measure_ne_top P _)
      refine hA u (mem_futureBox_iff.mpr ⟨fun l ↦ ?_, hlt⟩)
      have hv' := mem_gridBox_iff_int.mp hv l; have hu' := mem_gridBox_iff_int.mp hu l
      rw [abs_le]; constructor <;> nlinarith
    have hdiff_le : (∑ v ∈ D n, P.real {ω | (∀ u ∈ futureBox lo (t_seq n) v, y u * R u ω ≤ a n * x)
          ∧ a n * x < y v * R v ω}) -
        (∑ v ∈ innerApprox (t_seq n) (x_seq n) (D n),
          P.real {ω | (∀ u ∈ futureBox lo (t_seq n) v, y u * R u ω ≤ a n * x) ∧
            a n * x < y v * R v ω}) ≤
        ∑ v ∈ outerApprox (t_seq n) (x_seq n) (D n) \ innerApprox (t_seq n) (x_seq n) (D n),
          P.real {ω | a n * x < y v * R v ω} := by
      rw [← Finset.sum_sdiff (innerApprox_subset (t_seq n) (x_seq n) (D n)), add_sub_cancel_right]
      refine (Finset.sum_le_sum fun v _ ↦ measureReal_mono
        (s₁ := {ω | (∀ u ∈ futureBox lo (t_seq n) v, y u * R u ω ≤ a n * x) ∧
          a n * x < y v * R v ω}) (fun _ hω ↦ hω.2)
        (measure_ne_top P _)).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.sdiff_subset_sdiff (subset_outerApprox (ht_pos n) (x_seq n) (D n)) Subset.rfl)
          fun _ _ _ ↦ measureReal_nonneg)
    linarith
  · have hle_inner : ∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n),
        P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x)) ≤
        (∑ v ∈ innerApprox (t_seq n) (x_seq n) (D n),
          P.real {ω | (∀ u ∈ futureBox lo (t_seq n) v, y u * R u ω ≤ a n * x) ∧
            a n * x < y v * R v ω}) +
        (∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt (fun v ω ↦ y v * R v ω)
          (gridBox (t_seq n) (x_seq n) z) (a n * x) ∩
            fieldMaxGt (fun v ω ↦ y v * R v ω) (neighborBoxUnion (t_seq n) (x_seq n) z)
              (a n * x))) := by
      rw [innerApprox_def, Finset.sum_biUnion fun _ _ _ _ hne ↦
        pairwise_disjoint_gridBox (t_seq n) (x_seq n) hne, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z _ ↦ ?_
      have hsub_u : fieldMaxGt (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x) ⊆
          (fieldMaxGt (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x) ∩
            fieldMaxLe (fun v ω ↦ y v * R v ω) (neighborBoxUnion (t_seq n) (x_seq n) z) (a n * x)) ∪
          (fieldMaxGt (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x) ∩
            fieldMaxGt (fun v ω ↦ y v * R v ω) (neighborBoxUnion (t_seq n) (x_seq n) z)
              (a n * x)) :=
        fun ω hJ ↦ by
          by_cases hB : ∀ u ∈ neighborBoxUnion (t_seq n) (x_seq n) z, y u * R u ω ≤ a n * x
          · exact Or.inl ⟨hJ, mem_fieldMaxLe_iff.mpr hB⟩
          · push Not at hB; exact Or.inr ⟨hJ, mem_fieldMaxGt_iff.mpr hB⟩
      have h1 := (measureReal_mono hsub_u (measure_ne_top P _)).trans (measureReal_union_le _ _)
      have h2 : P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x)
          ∩ fieldMaxLe (fun v ω ↦ y v * R v ω) (neighborBoxUnion (t_seq n) (x_seq n) z) (a n * x)) ≤
          ∑ v ∈ gridBox (t_seq n) (x_seq n) z,
            P.real {ω | (∀ u ∈ futureBox lo (t_seq n) v, y u * R u ω ≤ a n * x) ∧
              a n * x < y v * R v ω} := by
        rw [measureReal_fieldMaxGt_inter_fieldMaxLe_eq_sum hR lo y]
        refine Finset.sum_le_sum fun v hv ↦ measureReal_mono (fun ω ⟨hJ, hB, hgt⟩ ↦ ⟨fun u hu ↦ ?_,
          hgt⟩) (measure_ne_top P _)
        obtain ⟨huv, hlt⟩ := mem_futureBox_iff.mp hu
        rcases Finset.mem_union.mp (mem_gridBox_or_neighborBoxUnion_of_norm_le (ht_pos n) hv huv)
          with huJ | huB
        exacts [hJ u huJ hlt, hB u huB]
      linarith
    have hinner_le_D := Finset.sum_le_sum_of_subset_of_nonneg
      (innerApprox_subset (t_seq n) (x_seq n) (D n))
      (f := fun v ↦ P.real {ω | (∀ u ∈ futureBox lo (t_seq n) v, y u * R u ω ≤ a n * x) ∧
        a n * x < y v * R v ω}) fun _ _ _ ↦ measureReal_nonneg
    have hneigh_mono := Finset.sum_le_sum_of_subset_of_nonneg
      (innerBoxIndices_subset_outerBoxIndices (t_seq n) (x_seq n) (D n))
      (f := fun z ↦ P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z)
          (a n * x) ∩ fieldMaxGt (fun v ω ↦ y v * R v ω)
          (neighborBoxUnion (t_seq n) (x_seq n) z) (a n * x)))
      fun _ _ _ ↦ measureReal_nonneg
    linarith

private lemma lem_representation_bundle_of_R [NeZero d] {Y Z : (Fin d → ℤ) → Ω → ℝ} {α γ : ℝ}
    (hgeom : IsBoxApproxGeometry D t_seq x_seq)
    (hY : IsStationaryField P Y) (hYγ : Integrable (fun ω ↦ |Y 0 ω| ^ γ) P)
    (hR : IsStationaryField P R)
    (hR_ratio : ∃ c > 0, ∃ x₀ > 0, ∀ x ≥ x₀, ∀ y : ℝ,
      P.real {ω | x < y * R 0 ω} / P.real {ω | x < Z 0 ω} ≤
        c * (|y| ^ γ + if |y| ≤ 1 then 1 else 0))
    (hR_abs : ∀ x > 0, IsBoundedUnder (· ≤ ·) atTop
      (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n * x < |R 0 ω|}))
    (ha_top : Tendsto a atTop atTop)
    (ha_x : ∀ x > 0, Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n * x < Z 0 ω})
      atTop (𝓝 (x ^ (-α))))
    (hmix : ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      ∃ γ : ℕ → Fin d → ℝ, (∀ n l, 0 < γ n l) ∧ TendstoCoordAtTop γ ∧
        IsLittleOCoord γ (fun n l ↦ (t_seq n l : ℝ)) ∧
        (∀ S : ℕ → Finset (Fin d → ℤ),
          (∀ n, S n ⊆ outerBoxIndices (t_seq n) (x_seq n) (D n)) →
          (∀ (H : ℕ → (Fin d → ℤ) → Finset (Fin d → ℤ)),
            (∀ n, ∀ z ∈ S n, H n z ⊆ gridBox (t_seq n) (x_seq n) z) →
            (∀ n, ∀ z₁ ∈ S n, ∀ z₂ ∈ S n, z₁ ≠ z₂ →
              AreCoordSeparated (γ n) (H n z₁ : Set (Fin d → ℤ)) (H n z₂ : Set (Fin d → ℤ))) →
            Tendsto (fun n ↦
              |P.real (⋂ z ∈ S n, fieldMaxLe (fun v ω ↦ y v * R v ω) (H n z) (a n * x)) -
                ∏ z ∈ S n, P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) (H n z) (a n * x))|)
              atTop (𝓝 0)) ∧
          (∀ (H B : ℕ → (Fin d → ℤ) → Finset (Fin d → ℤ)),
            (∀ n, ∀ z ∈ S n, H n z ⊆ gridBox (t_seq n) (x_seq n) z) →
            (∀ n, ∀ z ∈ S n, B n z ⊆ neighborBoxUnion (t_seq n) (x_seq n) z) →
            (∀ n, ∀ z ∈ S n,
              AreCoordSeparated (γ n) (H n z : Set (Fin d → ℤ)) (B n z : Set (Fin d → ℤ))) →
            Tendsto (fun n ↦
              |(∑ z ∈ S n, P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (H n z) (a n * x) ∩
                  fieldMaxGt (fun v ω ↦ y v * R v ω) (B n z) (a n * x))) -
                (∑ z ∈ S n, P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (H n z) (a n * x)) *
                  P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (B n z) (a n * x)))|)
              atTop (𝓝 0)))) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) (D n) (a n * x)) -
        Real.exp (-∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
          (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x)))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) (D n) (a n * x)) -
        Real.exp (-∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
          (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x)))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
        P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x) ∩
          fieldMaxGt (fun v ω ↦ y v * R v ω) (neighborBoxUnion (t_seq n) (x_seq n) z) (a n * x)))
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦
        (∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt (fun v ω ↦ y v * R v ω)
          (gridBox (t_seq n) (x_seq n) z) (a n * x))) -
        (∑ v ∈ D n, P.real {ω | (∀ u ∈ futureBox lo (t_seq n) v, y u * R u ω ≤ a n * x) ∧
          a n * x < y v * R v ω})) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) (D n) (a n * x)) -
        Real.exp (-∑ v ∈ D n, P.real {ω | (∀ u ∈ futureBox lo (t_seq n) v, y u * R u ω ≤ a n * x) ∧
          a n * x < y v * R v ω})) atTop (𝓝 0) := by
  have ht_pos := (isBoxApproxGeometry_iff.mp hgeom).2.1
  obtain ⟨Benc, Cenc, hCenc, hBenc_avg, hBenc_card, hBenc_sub⟩ :=
    exists_enclosing_averagingBox hgeom
  filter_upwards [hmix,
    lem_tailApprox_subset_outer_uniform hgeom hY hYγ hR hR_ratio hR_abs ha_top ha_x,
    lem_tailApprox_sdiff_sum hgeom hY hYγ hR hR_ratio hR_abs ha_top ha_x,
    lem_tailApprox_boxSumDiff hgeom hY hYγ hR hR_ratio hR_abs ha_top ha_x,
    lem_boxSum_uniform_tendsto_zero hgeom hY hYγ hR hR_ratio hR_abs ha_top ha_x,
    lem_expAppr0_outer hgeom hY hYγ hR hR_ratio hR_abs ha_top ha_x,
    lem_enclosingBox_sum_bounded hCenc hBenc_avg hBenc_card hY hYγ hR hR_ratio ha_top ha_x]
    with y hmix_y hsub_y hsdiff_y hboxdiff_y hunif_y hexp_y hBenc_y x hx
  obtain ⟨γ, hγ_pos, _, hγ_o, hmix_S⟩ := hmix_y x hx
  have hinner := tendsto_fieldMaxLe_biUnion_sub_exp_pointwise hR hgeom γ hγ_pos hγ_o
    (fun n ↦ innerBoxIndices (t_seq n) (x_seq n) (D n))
    (fun n ↦ innerBoxIndices_subset_outerBoxIndices _ _ _)
    (hmix_S _ fun n ↦ innerBoxIndices_subset_outerBoxIndices _ _ _).1
    (hsub_y x hx) (hunif_y x hx) (hexp_y x hx)
  have houter := tendsto_fieldMaxLe_biUnion_sub_exp_pointwise hR hgeom γ hγ_pos hγ_o
    (fun n ↦ outerBoxIndices (t_seq n) (x_seq n) (D n)) (fun _ ↦ Subset.rfl)
    (hmix_S _ fun _ ↦ Subset.rfl).1 (hsub_y x hx) (hunif_y x hx) (hexp_y x hx)
  have hexp_diff : Tendsto (fun n ↦
      Real.exp (-∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
        (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x))) -
      Real.exp (-∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
        (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x)))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hboxdiff_y x hx)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun n ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_exp_neg_sub_exp_neg_le (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
      (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)).trans_eq ?_
    exact abs_of_nonneg (sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg
      (innerBoxIndices_subset_outerBoxIndices _ _ _) fun _ _ _ ↦ measureReal_nonneg))
  have hEq_inner : Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) (D n) (a n * x)) -
      Real.exp (-∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
        (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x)))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using houter.add hexp_diff) hinner
      (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
    · have hle : P.real (fieldMaxLe (fun v ω ↦ y v * R v ω)
          (outerApprox (t_seq n) (x_seq n) (D n)) (a n * x)) ≤
          P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) (D n) (a n * x)) :=
        measureReal_mono (fieldMaxLe_anti (subset_outerApprox (ht_pos n) (x_seq n) (D n)) _)
          (measure_ne_top P _)
      rw [outerApprox_def] at hle; linarith
    · have hle : P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) (D n) (a n * x)) ≤
          P.real (fieldMaxLe (fun v ω ↦ y v * R v ω)
            (innerApprox (t_seq n) (x_seq n) (D n)) (a n * x)) :=
        measureReal_mono (fieldMaxLe_anti (innerApprox_subset (t_seq n) (x_seq n) (D n)) _)
          (measure_ne_top P _)
      rw [innerApprox_def] at hle; linarith
  have hEq_outer : Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) (D n) (a n * x)) -
      Real.exp (-∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
        (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x)))) atTop (𝓝 0) := by
    simpa [sub_sub_sub_cancel_right] using hEq_inner.sub hexp_diff
  have hNeigh := tendsto_neighborExceedance_pointwise hgeom hBenc_sub (hBenc_y x hx) γ hγ_pos hγ_o
    (hmix_S _ fun _ ↦ Subset.rfl).2 (hsub_y x hx) (hunif_y x hx)
  have hSum := tendsto_JsetAndAset_sum_pointwise (lo := lo) hR hgeom (hsdiff_y x hx) hNeigh
  have hExp_A : Tendsto (fun n ↦
      Real.exp (-∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
        (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x))) -
      Real.exp (-∑ v ∈ D n, P.real {ω | (∀ u ∈ futureBox lo (t_seq n) v, y u * R u ω ≤ a n * x) ∧
        a n * x < y v * R v ω})) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_zero_iff_norm_tendsto_zero.mp hSum) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun n ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact abs_exp_neg_sub_exp_neg_le (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
          (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg))
  exact ⟨hEq_inner, hEq_outer, hNeigh, hSum, by simpa using hEq_inner.add hExp_A⟩

private lemma maxprob_ineq_of_eq {y : (Fin d → ℤ) → ℝ} {x : ℝ}
    (hEq : Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) (D n) (a n * x)) -
      Real.exp (-∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
        (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x)))) atTop (𝓝 0)) :
    (∀ ε > 0, ∀ᶠ n in atTop,
      Real.exp (-∑ v ∈ D n, P.real {ω | a n * x < y v * R v ω}) - ε ≤
        P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) (D n) (a n * x))) ∧
    0 ≤ liminf (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) (D n) (a n * x)) -
      Real.exp (-∑ v ∈ D n, P.real {ω | a n * x < y v * R v ω})) atTop := by
  have hle_n (n : ℕ) : P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) (D n) (a n * x)) -
      Real.exp (-∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
        (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x))) ≤
      P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) (D n) (a n * x)) -
      Real.exp (-∑ v ∈ D n, P.real {ω | a n * x < y v * R v ω}) := by
    have hsum_le : ∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
        (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x)) ≤
        ∑ v ∈ D n, P.real {ω | a n * x < y v * R v ω} := by
      refine (Finset.sum_le_sum fun _ _ ↦ measureReal_fieldMaxGt_le P _ _ _).trans ?_
      rw [← Finset.sum_biUnion fun _ _ _ _ hne ↦ pairwise_disjoint_gridBox (t_seq n) (x_seq n) hne,
        ← innerApprox_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (innerApprox_subset _ _ _)
        fun _ _ _ ↦ measureReal_nonneg
    linarith [Real.exp_le_exp.mpr (neg_le_neg hsum_le)]
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · filter_upwards [hEq.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hε))] with n hn
    linarith [hle_n n]
  · refine le_trans (le_of_eq hEq.liminf_eq.symm)
      (liminf_le_liminf (Eventually.of_forall hle_n) hEq.isBoundedUnder_ge
        (Filter.isCoboundedUnder_ge_of_le atTop (x := (1 : ℝ)) fun n ↦ ?_))
    have h1 : P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) (D n) (a n * x)) ≤ 1 :=
      measureReal_le_one_prob _
    have h2 : 0 ≤ Real.exp (-∑ v ∈ D n, P.real {ω | a n * x < y v * R v ω}) := (Real.exp_pos _).le
    linarith

end PointwiseCore

/-! ### 3. Appendix C, Lemmas 15 & 16 -/

section PublicTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : ℕ → Finset (Fin d → ℤ)} {t_seq : ℕ → Fin d → ℕ} {x_seq : ℕ → Fin d → ℝ}
  {lo : LinearOrder (Fin d → ℤ)} {Y Z : (Fin d → ℤ) → Ω → ℝ} {Zt : ℕ → (Fin d → ℤ) → Ω → ℝ}
  {α p : ℝ} {Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m)} {Cplus Cminus a : ℕ → ℝ}
  (h : SatisfiesSVFieldAssumptions P D t_seq lo Y Z Zt α p Θt Cplus Cminus)
  (hgeom : IsBoxApproxGeometry D t_seq x_seq)
  (ha : Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n < Z 0 ω}) atTop (𝓝 1))
include h hgeom ha

private lemma lem_representation_bundle_Z :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) (D n) (a n * x)) -
        Real.exp (-∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
          (fun v ω ↦ y v * Z v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x)))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) (D n) (a n * x)) -
        Real.exp (-∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
          (fun v ω ↦ y v * Z v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x)))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
        P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x) ∩
          fieldMaxGt (fun v ω ↦ y v * Z v ω) (neighborBoxUnion (t_seq n) (x_seq n) z) (a n * x)))
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦
        (∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω)
          (gridBox (t_seq n) (x_seq n) z) (a n * x))) -
        (∑ v ∈ D n, P.real {ω | (∀ u ∈ futureBox lo (t_seq n) v, y u * Z u ω ≤ a n * x) ∧
          a n * x < y v * Z v ω})) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) (D n) (a n * x)) -
        Real.exp (-∑ v ∈ D n, P.real {ω | (∀ u ∈ futureBox lo (t_seq n) v, y u * Z u ω ≤ a n * x) ∧
          a n * x < y v * Z v ω})) atTop (𝓝 0) := by
  obtain ⟨_, hαγ, hYγ⟩ := h.exists_moment_Y; obtain ⟨ha_top, ha_x⟩ := h.tendsto_normingSeq hgeom ha
  exact lem_representation_bundle_of_R (lo := lo) hgeom h.stationary_Y hYγ h.stationary_Z
    (lem_ratioBound_Z h hαγ)
    (fun (x : ℝ) (hx : 0 < x) ↦ (h.tendsto_norming_abs_Z hgeom ha hx).isBoundedUnder_le)
    ha_top ha_x (lem_approxMixing_Z h hgeom ha)

private lemma lem_representation_bundle_Zt (t : ℕ) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * Zt t v ω) (D n) (a n * x)) -
        Real.exp (-∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
          (fun v ω ↦ y v * Zt t v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x)))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * Zt t v ω) (D n) (a n * x)) -
        Real.exp (-∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
          (fun v ω ↦ y v * Zt t v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x)))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
        P.real (fieldMaxGt (fun v ω ↦ y v * Zt t v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x) ∩
          fieldMaxGt (fun v ω ↦ y v * Zt t v ω) (neighborBoxUnion (t_seq n) (x_seq n) z)
            (a n * x))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦
        (∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
          (fun v ω ↦ y v * Zt t v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x))) -
        (∑ v ∈ D n, P.real {ω | (∀ u ∈ futureBox lo (t_seq n) v, y u * Zt t u ω ≤ a n * x) ∧
          a n * x < y v * Zt t v ω})) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * Zt t v ω) (D n) (a n * x)) -
        Real.exp (-∑ v ∈ D n, P.real {ω | (∀ u ∈ futureBox lo (t_seq n) v,
          y u * Zt t u ω ≤ a n * x) ∧ a n * x < y v * Zt t v ω})) atTop (𝓝 0) := by
  obtain ⟨_, hαγ, hYγ⟩ := h.exists_moment_Y; obtain ⟨ha_top, ha_x⟩ := h.tendsto_normingSeq hgeom ha
  obtain ⟨γ, hγ_pos, hγ_top, hγ_o, hmix_t⟩ := lem_approxMixing_Zt h hgeom t
  exact lem_representation_bundle_of_R (lo := lo) hgeom h.stationary_Y hYγ (h.stationary_Zt t)
    (lem_ratioBound_Zt_at h hαγ t)
    (fun (x : ℝ) (hx : 0 < x) ↦ (h.tendsto_norming_abs_Zt hgeom ha t hx).isBoundedUnder_le)
    ha_top ha_x (Eventually.of_forall fun y x _ ↦ ⟨γ, hγ_pos, hγ_top, hγ_o, hmix_t y a x⟩)

/-- Appendix C Lemma 15 (`\label{lem:maxvsJkasse}`, Eq. `\label{eq:maxprobequality}`) for `Z`
with `P_n = innerBoxIndices`. -/
theorem lem_maxVsJkasse_eq_Z :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) (D n) (a n * x)) -
        Real.exp (-∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
          (fun v ω ↦ y v * Z v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x)))) atTop (𝓝 0) :=
  (lem_representation_bundle_Z h hgeom ha).mono fun _ hy x hx ↦ (hy x hx).1

/-- Appendix C Lemma 15 (`\label{lem:maxvsJkasse}`, Eq. `\label{eq:maxprobequality}`) for `Z`
with `Q_n = outerBoxIndices`. -/
theorem lem_maxVsJkasse_eq_outer_Z :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) (D n) (a n * x)) -
        Real.exp (-∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
          (fun v ω ↦ y v * Z v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x)))) atTop (𝓝 0) :=
  (lem_representation_bundle_Z h hgeom ha).mono fun _ hy x hx ↦ (hy x hx).2.1

/-- Appendix C Lemma 15 (`\label{lem:maxvsJkasse}`, Eq. `\label{eq:maxprobequality}`) for `Zt t`
with `P_n = innerBoxIndices`. -/
theorem lem_maxVsJkasse_eq_Zt (t : ℕ) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * Zt t v ω) (D n) (a n * x)) -
        Real.exp (-∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
          (fun v ω ↦ y v * Zt t v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x)))) atTop (𝓝 0) :=
  (lem_representation_bundle_Zt h hgeom ha t).mono fun _ hy x hx ↦ (hy x hx).1

/-- Appendix C Lemma 15 (`\label{lem:maxvsJkasse}`, Eq. `\label{eq:maxprobequality}`) for `Zt t`
with `Q_n = outerBoxIndices`. -/
theorem lem_maxVsJkasse_eq_outer_Zt (t : ℕ) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * Zt t v ω) (D n) (a n * x)) -
        Real.exp (-∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
          (fun v ω ↦ y v * Zt t v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x)))) atTop (𝓝 0) :=
  (lem_representation_bundle_Zt h hgeom ha t).mono fun _ hy x hx ↦ (hy x hx).2.1

/-- Appendix C Lemma 15 (`\label{lem:maxvsJkasse}`, Eq. `\label{eq:maxprobinequality}`) for `Z`
in eventual `ε`-lower-bound form. -/
theorem lem_maxVsJkasse_ineq_eventually_Z :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      Real.exp (-∑ v ∈ D n, P.real {ω | a n * x < y v * Z v ω}) - ε ≤
        P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) (D n) (a n * x)) :=
  (lem_maxVsJkasse_eq_Z h hgeom ha).mono fun _ hy x hx ↦ (maxprob_ineq_of_eq (hy x hx)).1

/-- Appendix C Lemma 15 (`\label{lem:maxvsJkasse}`, Eq. `\label{eq:maxprobinequality}`) for `Z`
in `liminf` form. -/
theorem lem_maxVsJkasse_ineq_Z :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      0 ≤ liminf (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) (D n) (a n * x)) -
        Real.exp (-∑ v ∈ D n, P.real {ω | a n * x < y v * Z v ω})) atTop :=
  (lem_maxVsJkasse_eq_Z h hgeom ha).mono fun _ hy x hx ↦ (maxprob_ineq_of_eq (hy x hx)).2

/-- Appendix C Lemma 15 (`\label{lem:maxvsJkasse}`, Eq. `\label{eq:maxprobinequality}`) for `Zt t`
in eventual `ε`-lower-bound form. -/
theorem lem_maxVsJkasse_ineq_eventually_Zt (t : ℕ) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      Real.exp (-∑ v ∈ D n, P.real {ω | a n * x < y v * Zt t v ω}) - ε ≤
        P.real (fieldMaxLe (fun v ω ↦ y v * Zt t v ω) (D n) (a n * x)) :=
  (lem_maxVsJkasse_eq_Zt h hgeom ha t).mono fun _ hy x hx ↦ (maxprob_ineq_of_eq (hy x hx)).1

/-- Appendix C Lemma 15 (`\label{lem:maxvsJkasse}`, Eq. `\label{eq:maxprobinequality}`) for `Zt t`
in `liminf` form. -/
theorem lem_maxVsJkasse_ineq_Zt (t : ℕ) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      0 ≤ liminf (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * Zt t v ω) (D n) (a n * x)) -
        Real.exp (-∑ v ∈ D n, P.real {ω | a n * x < y v * Zt t v ω})) atTop :=
  (lem_maxVsJkasse_eq_Zt h hgeom ha t).mono fun _ hy x hx ↦ (maxprob_ineq_of_eq (hy x hx)).2

/-- Adjacent-box exceedance bound from the proof of Appendix C Lemma 16 for `Z` across
`Q_n = outerBoxIndices`. -/
theorem lem_neighborExceedance_tendsto_zero_Z :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦ ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
        P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x) ∩
          fieldMaxGt (fun v ω ↦ y v * Z v ω) (neighborBoxUnion (t_seq n) (x_seq n) z) (a n * x)))
        atTop (𝓝 0) :=
  (lem_representation_bundle_Z h hgeom ha).mono fun _ hy x hx ↦ (hy x hx).2.2.1

/-- Adjacent-box exceedance bound from the proof of Appendix C Lemma 16 for `Z` across
`P_n = innerBoxIndices`. -/
theorem lem_neighborExceedance_tendsto_zero_inner_Z :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦ ∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n),
        P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x) ∩
          fieldMaxGt (fun v ω ↦ y v * Z v ω) (neighborBoxUnion (t_seq n) (x_seq n) z) (a n * x)))
        atTop (𝓝 0) :=
  (lem_neighborExceedance_tendsto_zero_Z h hgeom ha).mono fun _ hy x hx ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hy x hx)
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (innerBoxIndices_subset_outerBoxIndices _ _ _) fun _ _ _ ↦ measureReal_nonneg)

/-- Adjacent-box exceedance bound from the proof of Appendix C Lemma 16 for `Zt t` across
`Q_n = outerBoxIndices`. -/
theorem lem_neighborExceedance_tendsto_zero_Zt (t : ℕ) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦ ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
        P.real (fieldMaxGt (fun v ω ↦ y v * Zt t v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x) ∩
          fieldMaxGt (fun v ω ↦ y v * Zt t v ω) (neighborBoxUnion (t_seq n) (x_seq n) z)
            (a n * x))) atTop (𝓝 0) :=
  (lem_representation_bundle_Zt h hgeom ha t).mono fun _ hy x hx ↦ (hy x hx).2.2.1

/-- Adjacent-box exceedance bound from the proof of Appendix C Lemma 16 for `Zt t` across
`P_n = innerBoxIndices`. -/
theorem lem_neighborExceedance_tendsto_zero_inner_Zt (t : ℕ) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦ ∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n),
        P.real (fieldMaxGt (fun v ω ↦ y v * Zt t v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x) ∩
          fieldMaxGt (fun v ω ↦ y v * Zt t v ω) (neighborBoxUnion (t_seq n) (x_seq n) z)
            (a n * x))) atTop (𝓝 0) :=
  (lem_neighborExceedance_tendsto_zero_Zt h hgeom ha t).mono fun _ hy x hx ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hy x hx)
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (innerBoxIndices_subset_outerBoxIndices _ _ _) fun _ _ _ ↦ measureReal_nonneg)

/-- Appendix C Lemma 16 (`\label{lem:JsetandAset}`, Eq. `\label{eq:maxformula1}`) for `Z`. -/
theorem lem_JsetAndAset_sum_Z :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦
        (∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω)
          (gridBox (t_seq n) (x_seq n) z) (a n * x))) -
        (∑ v ∈ D n, P.real {ω | (∀ u ∈ futureBox lo (t_seq n) v, y u * Z u ω ≤ a n * x) ∧
          a n * x < y v * Z v ω})) atTop (𝓝 0) :=
  (lem_representation_bundle_Z h hgeom ha).mono fun _ hy x hx ↦ (hy x hx).2.2.2.1

/-- Appendix C Lemma 16 (`\label{lem:JsetandAset}`, Eq. `\label{eq:maxformula1}`) for `Zt t`. -/
theorem lem_JsetAndAset_sum_Zt (t : ℕ) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦
        (∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
          (fun v ω ↦ y v * Zt t v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x))) -
        (∑ v ∈ D n, P.real {ω | (∀ u ∈ futureBox lo (t_seq n) v, y u * Zt t u ω ≤ a n * x) ∧
          a n * x < y v * Zt t v ω})) atTop (𝓝 0) :=
  (lem_representation_bundle_Zt h hgeom ha t).mono fun _ hy x hx ↦ (hy x hx).2.2.2.1

/-- Appendix C Lemma 16 (`\label{lem:JsetandAset}`, Eq. `\label{eq:maxformula2}`) for `Z`. -/
theorem lem_JsetAndAset_exp_Z :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) (D n) (a n * x)) -
        Real.exp (-∑ v ∈ D n, P.real {ω | (∀ u ∈ futureBox lo (t_seq n) v, y u * Z u ω ≤ a n * x) ∧
          a n * x < y v * Z v ω})) atTop (𝓝 0) :=
  (lem_representation_bundle_Z h hgeom ha).mono fun _ hy x hx ↦ (hy x hx).2.2.2.2

/-- Appendix C Lemma 16 (`\label{lem:JsetandAset}`, Eq. `\label{eq:maxformula2}`) for `Zt t`. -/
theorem lem_JsetAndAset_exp_Zt (t : ℕ) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * Zt t v ω) (D n) (a n * x)) -
        Real.exp (-∑ v ∈ D n, P.real {ω | (∀ u ∈ futureBox lo (t_seq n) v,
          y u * Zt t u ω ≤ a n * x) ∧ a n * x < y v * Zt t v ω})) atTop (𝓝 0) :=
  (lem_representation_bundle_Zt h hgeom ha t).mono fun _ hy x hx ↦ (hy x hx).2.2.2.2

end PublicTheorems

end Papers.arxiv_2301_10113
