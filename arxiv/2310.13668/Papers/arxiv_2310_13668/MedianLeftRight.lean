module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Variance Inequalities for
   Transformed Fréchet Means in Hadamard Spaces", arXiv:2310.13668 (v1),
   https://arxiv.org/abs/2310.13668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13668.Defs
public import Papers.arxiv_2310_13668.GeometryDefs
import Papers.arxiv_2310_13668.GConvexityCharacterization
import Papers.arxiv_2310_13668.StrongConvexity

/-!
# Geodesic Left/Right Sets and Disjointness in CAT(0) Spaces

Formalization of interval trim identities and closedness, measurability, and pairwise
disjointness of `geodesicLeftSet`, interior geodesic images, and `geodesicRightSet`
(Section 6.2) from Christof Schötz, *Variance Inequalities for Transformed Fréchet Means in
Hadamard Spaces*, `arXiv:2310.13668v1`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2310_13668

noncomputable section

/-! ### Left/right sets, interior geodesic images, and extension unions -/

section LeftRightSets

lemma rightTrim_Icc {a b : ℝ} (hab : a < b) : rightTrim (Icc a b) = Ico a b := by
  ext t
  simp only [mem_rightTrim_iff, mem_Icc, mem_Ico]
  refine ⟨fun ⟨ht, s, hs, hts⟩ ↦ ⟨ht.1, hts.trans_le hs.2⟩,
    fun ⟨hat, htb⟩ ↦ ⟨⟨hat, htb.le⟩, b, ⟨hab.le, le_rfl⟩, htb⟩⟩

lemma leftTrim_Icc {a b : ℝ} (hab : a < b) : leftTrim (Icc a b) = Ioc a b := by
  ext t
  simp only [mem_leftTrim_iff, mem_Icc, mem_Ioc]
  refine ⟨fun ⟨ht, s, hs, hst⟩ ↦ ⟨hs.1.trans_lt hst, ht.2⟩,
    fun ⟨hat, htb⟩ ↦ ⟨⟨hat.le, htb⟩, a, ⟨le_rfl, hab.le⟩, hat⟩⟩

lemma interiorInterval_Icc {a b : ℝ} (hab : a < b) : interiorInterval (Icc a b) = Ioo a b := by
  ext t
  rw [mem_interiorInterval_iff, leftTrim_Icc hab, rightTrim_Icc hab]
  simp only [mem_Ioc, mem_Ico, mem_Ioo]
  exact ⟨fun ⟨⟨hat, _⟩, ⟨_, htb⟩⟩ ↦ ⟨hat, htb⟩, fun ⟨hat, htb⟩ ↦ ⟨⟨hat, htb.le⟩, ⟨hat.le, htb⟩⟩⟩

lemma rightTrim_Icc_le {a b : ℝ} (hab : a ≤ b) :
    rightTrim (Icc a b) = Ico a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · ext t
    simp only [mem_rightTrim_iff, Icc_self, mem_singleton_iff, mem_Ico]
    refine ⟨fun ⟨ht, s, hs, h⟩ ↦ ?_, fun h ↦ by linarith⟩
    rw [ht, hs] at h
    exact absurd h (lt_irrefl _)
  · exact rightTrim_Icc hlt

lemma leftTrim_Icc_le {a b : ℝ} (hab : a ≤ b) :
    leftTrim (Icc a b) = Ioc a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · ext t
    simp only [mem_leftTrim_iff, Icc_self, mem_singleton_iff, mem_Ioc]
    refine ⟨fun ⟨ht, s, hs, h⟩ ↦ ?_, fun h ↦ by linarith⟩
    rw [ht, hs] at h
    exact absurd h (lt_irrefl _)
  · exact leftTrim_Icc hlt

private lemma right_secant_ge_of_convexOn {a b s : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) (hs : s ∈ Ioo a b) :
    (f s - f a) / (s - a) ≤ (f b - f a) / (b - a) := by
  have hab : a < b := hs.1.trans hs.2
  have hsa : 0 < s - a := sub_pos.2 hs.1
  have hba : 0 < b - a := sub_pos.2 hab
  have hθ0 : 0 ≤ (b - s) / (b - a) := div_nonneg (sub_nonneg.2 hs.2.le) hba.le
  have hθ1 : 0 ≤ (s - a) / (b - a) := div_nonneg hsa.le hba.le
  have hsum : (b - s) / (b - a) + (s - a) / (b - a) = 1 := by
    field_simp [hba.ne']; ring
  have hc := hf.2 (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hθ0 hθ1 hsum
  have hpt : (b - s) / (b - a) * a + (s - a) / (b - a) * b = s := by
    field_simp [hba.ne']; ring
  simp only [smul_eq_mul, hpt] at hc
  rw [div_le_div_iff₀ hsa hba]
  have hmul : (b - a) * f s ≤ (b - s) * f a + (s - a) * f b := by
    have := mul_le_mul_of_nonneg_left hc hba.le
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hba.ne', ← mul_assoc, mul_div_cancel₀ _ hba.ne']
      at this
    exact this
  nlinarith

private lemma left_secant_le_of_convexOn {a b s : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) (hs : s ∈ Ioo a b) :
    (f b - f a) / (b - a) ≤ (f s - f b) / (s - b) := by
  have hab : a < b := hs.1.trans hs.2
  have hsb : 0 < b - s := sub_pos.2 hs.2
  have hba : 0 < b - a := sub_pos.2 hab
  have hθ0 : 0 ≤ (b - s) / (b - a) := div_nonneg hsb.le hba.le
  have hθ1 : 0 ≤ (s - a) / (b - a) := div_nonneg (sub_nonneg.2 hs.1.le) hba.le
  have hsum : (b - s) / (b - a) + (s - a) / (b - a) = 1 := by
    field_simp [hba.ne']; ring
  have hc := hf.2 (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hθ0 hθ1 hsum
  have hpt : (b - s) / (b - a) * a + (s - a) / (b - a) * b = s := by
    field_simp [hba.ne']; ring
  simp only [smul_eq_mul, hpt] at hc
  rw [show (f s - f b) / (s - b) = (f b - f s) / (b - s) by
    field_simp [sub_ne_zero.2 hs.2.ne, sub_ne_zero.2 hs.2.ne']; ring,
    div_le_div_iff₀ hba hsb]
  have hmul : (b - a) * f s ≤ (b - s) * f a + (s - a) * f b := by
    have := mul_le_mul_of_nonneg_left hc hba.le
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hba.ne', ← mul_assoc, mul_div_cancel₀ _ hba.ne']
      at this
    exact this
  nlinarith

/-- Characterization of the left set $L(\gamma)$ on $[a, b]$ ($a < b$) in a CAT(0) space:
$y \in L(\gamma)$ if and only if $d(y, \gamma(b)) - d(y, \gamma(a)) = b - a$. -/
theorem mem_geodesicLeftSet_Icc_iff {Q : Type*} [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]
    {γ : ℝ → Q} {a b : ℝ} (hab : a < b) (hγ : IsUnitSpeedGeodesicOn γ (Icc a b)) {y : Q} :
    y ∈ geodesicLeftSet γ (Icc a b) ↔ dist y (γ b) - dist y (γ a) = b - a := by
  rw [mem_geodesicLeftSet_iff]
  constructor
  · intro hL
    have ha_rt : a ∈ rightTrim (Icc a b) :=
      mem_rightTrim_iff.2 ⟨left_mem_Icc.2 hab.le, b, right_mem_Icc.2 hab.le, hab⟩
    have hd_a := hasRightDerivAt_iff.1 (hL a ha_rt)
    have hlim := hasDerivWithinAt_iff_tendsto_slope.1 hd_a
    rw [sdiff_singleton_eq_self self_notMem_Ioi] at hlim
    have hconv := convexOn_of_isGConvexOn (convex_Icc a b) (isGConvexOn_dist_geodesic hγ y)
    have hle_slope : ∀ s ∈ Ioo a b, slope (fun t ↦ dist y (γ t)) a s ≤
        (dist y (γ b) - dist y (γ a)) / (b - a) := fun s hs ↦ by
      simpa only [slope_def_field] using right_secant_ge_of_convexOn hconv hs
    have hone_le : 1 ≤ (dist y (γ b) - dist y (γ a)) / (b - a) :=
      le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT hab) hle_slope)
    have hge : b - a ≤ dist y (γ b) - dist y (γ a) := (one_le_div (sub_pos.2 hab)).1 hone_le
    have htri : dist y (γ b) - dist y (γ a) ≤ b - a := by
      have h1 := abs_dist_sub_le (γ b) (γ a) y
      rw [dist_comm (γ b) y, dist_comm (γ a) y,
        (isUnitSpeedGeodesicOn_iff.1 hγ).2 b (right_mem_Icc.2 hab.le) a (left_mem_Icc.2 hab.le),
        abs_of_pos (sub_pos.2 hab)] at h1
      exact (le_abs_self _).trans h1
    exact le_antisymm htri hge
  · intro heq t ht
    rw [rightTrim_Icc hab] at ht
    have h_aff : ∀ s ∈ Icc a b, dist y (γ s) = dist y (γ a) + (s - a) := fun s hs ↦ by
      have h1 : dist y (γ s) - dist y (γ a) ≤ s - a := by
        have htri := abs_dist_sub_le (γ s) (γ a) y
        rw [dist_comm (γ s) y, dist_comm (γ a) y,
          (isUnitSpeedGeodesicOn_iff.1 hγ).2 s hs a (left_mem_Icc.2 hab.le),
          abs_of_nonneg (sub_nonneg.2 hs.1)] at htri
        exact (le_abs_self _).trans htri
      have h2 : dist y (γ b) - dist y (γ s) ≤ b - s := by
        have htri := abs_dist_sub_le (γ b) (γ s) y
        rw [dist_comm (γ b) y, dist_comm (γ s) y,
          (isUnitSpeedGeodesicOn_iff.1 hγ).2 b (right_mem_Icc.2 hab.le) s hs,
          abs_of_nonneg (sub_nonneg.2 hs.2)] at htri
        exact (le_abs_self _).trans htri
      linarith
    have hev : (fun s ↦ dist y (γ s)) =ᶠ[𝓝[>] t] fun s ↦ dist y (γ a) + (s - a) :=
      eventually_of_mem (Ioo_mem_nhdsGT ht.2) fun s hs ↦ h_aff s ⟨ht.1.trans hs.1.le, hs.2.le⟩
    have hd : HasDerivWithinAt (fun s : ℝ ↦ dist y (γ a) + (s - a)) 1 (Ioi t) t := by
      simpa using (hasDerivWithinAt_id t (Ioi t) |>.sub_const a).const_add (dist y (γ a))
    rw [hasRightDerivAt_iff]
    exact hd.congr_of_eventuallyEq hev (h_aff t ⟨ht.1, ht.2.le⟩)

/-- Explicit distance formula for points in the left set $L(\gamma)$ along $\gamma$ on $[a, b]$. -/
lemma dist_eq_of_mem_geodesicLeftSet_Icc {Q : Type*} [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]
    {γ : ℝ → Q} {a b : ℝ} (hab : a < b) (hγ : IsUnitSpeedGeodesicOn γ (Icc a b))
    {y : Q} (hy : y ∈ geodesicLeftSet γ (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    dist y (γ t) = dist y (γ a) + (t - a) := by
  have heq := (mem_geodesicLeftSet_Icc_iff hab hγ).1 hy
  have h1 : dist y (γ t) - dist y (γ a) ≤ t - a := by
    have htri := abs_dist_sub_le (γ t) (γ a) y
    rw [dist_comm (γ t) y, dist_comm (γ a) y,
      (isUnitSpeedGeodesicOn_iff.1 hγ).2 t ht a (left_mem_Icc.2 hab.le),
      abs_of_nonneg (sub_nonneg.2 ht.1)] at htri
    exact (le_abs_self _).trans htri
  have h2 : dist y (γ b) - dist y (γ t) ≤ b - t := by
    have htri := abs_dist_sub_le (γ b) (γ t) y
    rw [dist_comm (γ b) y, dist_comm (γ t) y,
      (isUnitSpeedGeodesicOn_iff.1 hγ).2 b (right_mem_Icc.2 hab.le) t ht,
      abs_of_nonneg (sub_nonneg.2 ht.2)] at htri
    exact (le_abs_self _).trans htri
  linarith

/-- Characterization of the right set $R(\gamma)$ on $[a, b]$ ($a < b$) in a CAT(0) space:
$y \in R(\gamma)$ if and only if $d(y, \gamma(a)) - d(y, \gamma(b)) = b - a$. -/
theorem mem_geodesicRightSet_Icc_iff {Q : Type*} [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]
    {γ : ℝ → Q} {a b : ℝ} (hab : a < b) (hγ : IsUnitSpeedGeodesicOn γ (Icc a b)) {y : Q} :
    y ∈ geodesicRightSet γ (Icc a b) ↔ dist y (γ a) - dist y (γ b) = b - a := by
  rw [mem_geodesicRightSet_iff]
  constructor
  · intro hR
    have hb_lt : b ∈ leftTrim (Icc a b) :=
      mem_leftTrim_iff.2 ⟨right_mem_Icc.2 hab.le, a, left_mem_Icc.2 hab.le, hab⟩
    have hd_b := hasLeftDerivAt_iff.1 (hR b hb_lt)
    have hlim := hasDerivWithinAt_iff_tendsto_slope.1 hd_b
    rw [sdiff_singleton_eq_self self_notMem_Iio] at hlim
    have hconv := convexOn_of_isGConvexOn (convex_Icc a b) (isGConvexOn_dist_geodesic hγ y)
    have hslope_le : ∀ s ∈ Ioo a b, (dist y (γ b) - dist y (γ a)) / (b - a) ≤
        slope (fun t ↦ dist y (γ t)) b s := fun s hs ↦ by
      simpa only [slope_def_field] using left_secant_le_of_convexOn hconv hs
    have hle_neg1 : (dist y (γ b) - dist y (γ a)) / (b - a) ≤ -1 :=
      ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT hab) hslope_le)
    have hge : b - a ≤ dist y (γ a) - dist y (γ b) := by
      have := (div_le_iff₀ (sub_pos.2 hab)).1 hle_neg1
      linarith
    have htri : dist y (γ a) - dist y (γ b) ≤ b - a := by
      have h1 := abs_dist_sub_le (γ a) (γ b) y
      rw [dist_comm (γ a) y, dist_comm (γ b) y,
        (isUnitSpeedGeodesicOn_iff.1 hγ).2 a (left_mem_Icc.2 hab.le) b (right_mem_Icc.2 hab.le),
        abs_of_nonpos (sub_nonpos.2 hab.le), neg_sub] at h1
      exact (le_abs_self _).trans h1
    exact le_antisymm htri hge
  · intro heq t ht
    rw [leftTrim_Icc hab] at ht
    have h_aff : ∀ s ∈ Icc a b, dist y (γ s) = dist y (γ b) + (b - s) := fun s hs ↦ by
      have h1 : dist y (γ s) - dist y (γ b) ≤ b - s := by
        have htri := abs_dist_sub_le (γ s) (γ b) y
        rw [dist_comm (γ s) y, dist_comm (γ b) y,
          (isUnitSpeedGeodesicOn_iff.1 hγ).2 s hs b (right_mem_Icc.2 hab.le),
          abs_of_nonpos (sub_nonpos.2 hs.2), neg_sub] at htri
        exact (le_abs_self _).trans htri
      have h2 : dist y (γ a) - dist y (γ s) ≤ s - a := by
        have htri := abs_dist_sub_le (γ a) (γ s) y
        rw [dist_comm (γ a) y, dist_comm (γ s) y,
          (isUnitSpeedGeodesicOn_iff.1 hγ).2 a (left_mem_Icc.2 hab.le) s hs,
          abs_of_nonpos (sub_nonpos.2 hs.1), neg_sub] at htri
        exact (le_abs_self _).trans htri
      linarith
    have hev : (fun s ↦ dist y (γ s)) =ᶠ[𝓝[<] t] fun s ↦ dist y (γ b) + (b - s) :=
      eventually_of_mem (Ioo_mem_nhdsLT ht.1) fun s hs ↦ h_aff s ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hd : HasDerivWithinAt (fun s : ℝ ↦ dist y (γ b) + (b - s)) (-1) (Iio t) t := by
      have h1 :=
        ((hasDerivWithinAt_const t (Iio t) b).sub (hasDerivWithinAt_id t (Iio t))).const_add
          (dist y (γ b))
      simpa using h1
    rw [hasLeftDerivAt_iff]
    exact hd.congr_of_eventuallyEq hev (h_aff t ⟨ht.1.le, ht.2⟩)

/-- Explicit distance formula for points in the right set $R(\gamma)$ along $\gamma$ on $[a, b]$. -/
lemma dist_eq_of_mem_geodesicRightSet_Icc {Q : Type*} [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]
    {γ : ℝ → Q} {a b : ℝ} (hab : a < b) (hγ : IsUnitSpeedGeodesicOn γ (Icc a b))
    {y : Q} (hy : y ∈ geodesicRightSet γ (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    dist y (γ t) = dist y (γ b) + (b - t) := by
  have heq := (mem_geodesicRightSet_Icc_iff hab hγ).1 hy
  have h1 : dist y (γ t) - dist y (γ b) ≤ b - t := by
    have htri := abs_dist_sub_le (γ t) (γ b) y
    rw [dist_comm (γ t) y, dist_comm (γ b) y,
      (isUnitSpeedGeodesicOn_iff.1 hγ).2 t ht b (right_mem_Icc.2 hab.le),
      abs_of_nonpos (sub_nonpos.2 ht.2), neg_sub] at htri
    exact (le_abs_self _).trans htri
  have h2 : dist y (γ a) - dist y (γ t) ≤ t - a := by
    have htri := abs_dist_sub_le (γ a) (γ t) y
    rw [dist_comm (γ a) y, dist_comm (γ t) y,
      (isUnitSpeedGeodesicOn_iff.1 hγ).2 a (left_mem_Icc.2 hab.le) t ht,
      abs_of_nonpos (sub_nonpos.2 ht.1), neg_sub] at htri
    exact (le_abs_self _).trans htri
  linarith

lemma isClosed_geodesicLeftSet_Icc {Q : Type*} [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]
    {γ : ℝ → Q} {a b : ℝ} (hab : a < b) (hγ : IsUnitSpeedGeodesicOn γ (Icc a b)) :
    IsClosed (geodesicLeftSet γ (Icc a b)) := by
  have heq : geodesicLeftSet γ (Icc a b) = {y : Q | dist y (γ b) - dist y (γ a) = b - a} := by
    ext y; exact mem_geodesicLeftSet_Icc_iff hab hγ
  rw [heq]
  exact isClosed_eq ((continuous_id.dist continuous_const).sub
    (continuous_id.dist continuous_const)) continuous_const

lemma isClosed_geodesicRightSet_Icc {Q : Type*} [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]
    {γ : ℝ → Q} {a b : ℝ} (hab : a < b) (hγ : IsUnitSpeedGeodesicOn γ (Icc a b)) :
    IsClosed (geodesicRightSet γ (Icc a b)) := by
  have heq : geodesicRightSet γ (Icc a b) = {y : Q | dist y (γ a) - dist y (γ b) = b - a} := by
    ext y; exact mem_geodesicRightSet_Icc_iff hab hγ
  rw [heq]
  exact isClosed_eq ((continuous_id.dist continuous_const).sub
    (continuous_id.dist continuous_const)) continuous_const

lemma isClosed_image_Icc_of_isUnitSpeedGeodesicOn {Q : Type*} [MetricSpace Q]
    {γ : ℝ → Q} {I : Set ℝ} (hγ : IsUnitSpeedGeodesicOn γ I) {c d : ℝ} (hcd : Icc c d ⊆ I) :
    IsClosed (γ '' Icc c d) := by
  have hcont : ContinuousOn γ (Icc c d) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun x hx y hy ↦ ?_).continuousOn
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    exact ((isUnitSpeedGeodesicOn_iff.1 hγ).2 x (hcd hx) y (hcd hy)).le
  exact (isCompact_Icc.image_of_continuousOn hcont).isClosed

lemma measurableSet_image_Ioo_of_isUnitSpeedGeodesicOn {Q : Type*} [MetricSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {γ : ℝ → Q} {a b : ℝ}
    (hγ : IsUnitSpeedGeodesicOn γ (Icc a b)) :
    MeasurableSet (γ '' Ioo a b) := by
  rcases le_or_gt b a with hba | hab
  · rw [Ioo_eq_empty_of_le hba, image_empty]; exact MeasurableSet.empty
  let K : ℕ → Set ℝ := fun n ↦ Icc (a + (b - a) / (n + 3 : ℝ)) (b - (b - a) / (n + 3 : ℝ))
  have hsub (n : ℕ) : K n ⊆ Icc a b := fun x hx ↦
    ⟨by linarith [hx.1, show (0 : ℝ) < (b - a) / (n + 3 : ℝ) by positivity],
     by linarith [hx.2, show (0 : ℝ) < (b - a) / (n + 3 : ℝ) by positivity]⟩
  have hunion : Ioo a b = ⋃ n : ℕ, K n := by
    ext x
    simp only [mem_Ioo, mem_iUnion, mem_Icc, K]
    refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
    · have hpos : 0 < min (x - a) (b - x) / (b - a) :=
        div_pos (lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2)) (sub_pos.2 hab)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      have hn' : (b - a) / (n + 3 : ℝ) < min (x - a) (b - x) := by
        have hlt1 : 1 / (n + 3 : ℝ) ≤ 1 / (n + 1 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have hlt2 := (lt_div_iff₀ (sub_pos.2 hab)).1 (hlt1.trans_lt hn)
        rw [one_div_mul_eq_div] at hlt2
        exact hlt2
      exact ⟨n, by linarith [lt_min_iff.1 hn'], by linarith [lt_min_iff.1 hn']⟩
    · exact ⟨by linarith [hn.1, show (0 : ℝ) < (b - a) / (n + 3 : ℝ) by positivity],
        by linarith [hn.2, show (0 : ℝ) < (b - a) / (n + 3 : ℝ) by positivity]⟩
  rw [hunion, image_iUnion]
  exact MeasurableSet.iUnion fun n ↦
    (isClosed_image_Icc_of_isUnitSpeedGeodesicOn hγ (hsub n)).measurableSet

lemma disjoint_left_interior_Icc {Q : Type*} [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]
    {γ : ℝ → Q} {a b : ℝ} (hab : a < b) (hγ : IsUnitSpeedGeodesicOn γ (Icc a b)) :
    Disjoint (geodesicLeftSet γ (Icc a b)) (γ '' Ioo a b) := by
  rw [Set.disjoint_left]
  rintro y hy ⟨t, ht, rfl⟩
  have h1 := (mem_geodesicLeftSet_Icc_iff hab hγ).1 hy
  have hda : dist (γ t) (γ a) = t - a := by
    rw [(isUnitSpeedGeodesicOn_iff.1 hγ).2 t (Ioo_subset_Icc_self ht) a (left_mem_Icc.2 hab.le),
      abs_of_pos (sub_pos.2 ht.1)]
  have hdb : dist (γ t) (γ b) = b - t := by
    rw [(isUnitSpeedGeodesicOn_iff.1 hγ).2 t (Ioo_subset_Icc_self ht) b (right_mem_Icc.2 hab.le),
      abs_of_neg (sub_neg.2 ht.2), neg_sub]
  linarith [ht.1]

lemma disjoint_left_right_Icc {Q : Type*} [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]
    {γ : ℝ → Q} {a b : ℝ} (hab : a < b) (hγ : IsUnitSpeedGeodesicOn γ (Icc a b)) :
    Disjoint (geodesicLeftSet γ (Icc a b)) (geodesicRightSet γ (Icc a b)) := by
  rw [Set.disjoint_left]
  intro y hyL hyR
  have h1 := (mem_geodesicLeftSet_Icc_iff hab hγ).1 hyL
  have h2 := (mem_geodesicRightSet_Icc_iff hab hγ).1 hyR
  linarith

lemma disjoint_interior_right_Icc {Q : Type*} [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]
    {γ : ℝ → Q} {a b : ℝ} (hab : a < b) (hγ : IsUnitSpeedGeodesicOn γ (Icc a b)) :
    Disjoint (γ '' Ioo a b) (geodesicRightSet γ (Icc a b)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ hyR
  have h1 := (mem_geodesicRightSet_Icc_iff hab hγ).1 hyR
  have hda : dist (γ t) (γ a) = t - a := by
    rw [(isUnitSpeedGeodesicOn_iff.1 hγ).2 t (Ioo_subset_Icc_self ht) a (left_mem_Icc.2 hab.le),
      abs_of_pos (sub_pos.2 ht.1)]
  have hdb : dist (γ t) (γ b) = b - t := by
    rw [(isUnitSpeedGeodesicOn_iff.1 hγ).2 t (Ioo_subset_Icc_self ht) b (right_mem_Icc.2 hab.le),
      abs_of_neg (sub_neg.2 ht.2), neg_sub]
  linarith [ht.2]


end LeftRightSets

end

end Papers.arxiv_2310_13668
