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
import Papers.arxiv_2310_13668.StrongConvexity

/-!
# CAT(0) Geodesic Segment Characterization and Extension

Formalization of CAT(0) overlap concatenation, `lmm:geodesicSegmentCharac`, and
`lmm:geodesicSegmentFour` (Section 6.2, `sec_varineq_hadamard_median.tex`) of Christof Schötz,
*Variance Inequalities for Transformed Fréchet Means in Hadamard Spaces*, `arXiv:2310.13668v1`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2310_13668

noncomputable section

/-! ### CAT(0) collinearity, overlap concatenation, and uniqueness helpers -/

section CATZeroGeodesicHelpers

/-- In a CAT(0) space, `dist a c = dist a b + dist b c` implies `b = catZeroUnitGeodesic a c
(dist a b)` with `dist a b ∈ [0, dist a c]`. -/
lemma mem_catZeroUnitGeodesic_of_dist_eq_add {Q : Type*} [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]
    {a b c : Q} (h : dist a c = dist a b + dist b c) :
    dist a b ∈ Icc 0 (dist a c) ∧ b = catZeroUnitGeodesic a c (dist a b) := by
  refine ⟨⟨dist_nonneg, by linarith [dist_nonneg (x := b) (y := c)]⟩, ?_⟩
  by_cases hac : a = c
  · subst hac
    rw [dist_self] at h
    have hab : dist a b = 0 := by
      linarith [dist_nonneg (x := a) (y := b), dist_nonneg (x := b) (y := a)]
    have hba : b = a := (dist_eq_zero.1 hab).symm
    subst hba
    rw [dist_self, catZeroUnitGeodesic_zero]
  · have hd_pos : 0 < dist a c := dist_pos.2 hac
    set t := dist a b / dist a c
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg dist_nonneg hd_pos.le,
        (div_le_one hd_pos).2 (by linarith [dist_nonneg (x := b) (y := c)])⟩
    have hcat := dist_sq_catZeroGeodesic_le b a c ht
    have h1t : 1 - t = dist b c / dist a c := by
      dsimp [t]; field_simp [hd_pos.ne']; linarith
    have hrhs : (1 - t) * dist b a ^ 2 + t * dist b c ^ 2 - t * (1 - t) * dist a c ^ 2 = 0 := by
      rw [h1t, dist_comm b a]; dsimp [t]; rw [h]; field_simp [hd_pos.ne']; ring
    rw [hrhs] at hcat
    have hdist0 : dist b (TauCeti.catZeroGeodesic a c t) = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (dist b (TauCeti.catZeroGeodesic a c t))]) dist_nonneg
    have hb_eq : b = TauCeti.catZeroGeodesic a c t := dist_eq_zero.1 hdist0
    nth_rw 1 [hb_eq]
    rw [catZeroUnitGeodesic_mem_image]
    congr 1; dsimp [t]; exact div_mul_cancel₀ _ hd_pos.ne'

/-- Uniqueness along unit-speed geodesics in a CAT(0) space: if `IsUnitSpeedGeodesicOn γ (Icc 0 T)`
with `0 ≤ T`, `γ 0 = q`, `t ∈ Icc 0 T`, and `γ t = p`, then `t = dist q p` and `γ` agrees with
`catZeroUnitGeodesic q p` on `Icc 0 (dist q p)`. -/
lemma unitSpeedGeodesic_eqOn_catZeroUnitGeodesic {Q : Type*} [MetricSpace Q]
    [TauCeti.IsCATZeroSpace Q] {γ : ℝ → Q} {T t : ℝ} (hT : 0 ≤ T)
    (hγ : IsUnitSpeedGeodesicOn γ (Icc 0 T)) {q p : Q} (h0 : γ 0 = q)
    (ht : t ∈ Icc 0 T) (htp : γ t = p) :
    t = dist q p ∧ EqOn γ (catZeroUnitGeodesic q p) (Icc 0 (dist q p)) := by
  have ht_eq : t = dist q p := by
    have hd := (isUnitSpeedGeodesicOn_iff.1 hγ).2 0 (left_mem_Icc.2 hT) t ht
    rw [h0, htp, zero_sub, abs_neg, abs_of_nonneg ht.1] at hd
    exact hd.symm
  refine ⟨ht_eq, ?_⟩
  rcases ht_eq.symm ▸ ht.1 |>.eq_or_lt with h0_eq | hpos
  · intro u hu
    have hdu : dist q p = 0 := by linarith
    have hu0 : u = 0 := le_antisymm (hdu ▸ hu.2) hu.1
    rw [hu0, h0, catZeroUnitGeodesic_zero]
  · have hd_pos : 0 < dist q p := hpos
    let γ₀ : ℝ → Q := fun u ↦ γ (u * dist q p)
    have hγ₀ : IsConstSpeedGeodesicOn γ₀ (Icc 0 1) (dist q p) := by
      rw [isConstSpeedGeodesicOn_iff]
      refine ⟨convex_Icc 0 1, dist_nonneg, fun a ha b hb ↦ ?_⟩
      have ha' : a * dist q p ∈ Icc 0 T :=
        ⟨mul_nonneg ha.1 hd_pos.le, (mul_le_of_le_one_left hd_pos.le ha.2).trans (ht_eq ▸ ht.2)⟩
      have hb' : b * dist q p ∈ Icc 0 T :=
        ⟨mul_nonneg hb.1 hd_pos.le, (mul_le_of_le_one_left hd_pos.le hb.2).trans (ht_eq ▸ ht.2)⟩
      rw [show γ₀ a = γ (a * dist q p) from rfl, show γ₀ b = γ (b * dist q p) from rfl,
        (isUnitSpeedGeodesicOn_iff.1 hγ).2 _ ha' _ hb', ← sub_mul, abs_mul,
        abs_of_pos hd_pos, mul_comm]
    have h0' : γ₀ 0 = q := by dsimp [γ₀]; rw [zero_mul, h0]
    have h1' : γ₀ 1 = p := by dsimp [γ₀]; rw [one_mul, ← ht_eq, htp]
    have heq := (eqOn_catZeroGeodesic_of_isConstSpeedGeodesicOn hγ₀ h0' h1').2
    intro s hs
    have hs1 : s / dist q p ∈ Icc 0 1 := ⟨div_nonneg hs.1 hd_pos.le, (div_le_one hd_pos).2 hs.2⟩
    have hres := heq hs1
    dsimp [γ₀] at hres
    rw [div_mul_cancel₀ _ hd_pos.ne'] at hres
    rw [catZeroUnitGeodesic_def]
    exact hres

/-- Overlapping CAT(0) unit-speed geodesic concatenation: if `γ` is unit-speed on `[t₁, T]` and on
`[0, t₂]` with `t₁ ≤ 0 < T ≤ t₂`, then `γ` is unit-speed on `[t₁, t₂]`. -/
theorem dist_eq_add_of_unitSpeedGeodesic_overlap {Q : Type*} [MetricSpace Q]
    [TauCeti.IsCATZeroSpace Q] {γ : ℝ → Q} {t₁ T t₂ : ℝ} (ht₁ : t₁ ≤ 0) (hT : 0 < T) (hT₂ : T ≤ t₂)
    (hγ₁ : IsUnitSpeedGeodesicOn γ (Icc t₁ T)) (hγ₂ : IsUnitSpeedGeodesicOn γ (Icc 0 t₂)) :
    IsUnitSpeedGeodesicOn γ (Icc t₁ t₂) := by
  have hright_dist : ∀ s ∈ Icc 0 t₂, dist (γ t₁) (γ s) = s - t₁ := by
    have hgc := isGConvexOn_dist_geodesic hγ₂ (γ t₁)
    set s₀ := T / 2
    set δ := T / 4
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hs₀_mem : s₀ ∈ Icc 0 t₂ := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
    have hsub_mem : s₀ - δ ∈ Icc 0 T := ⟨by dsimp [s₀, δ]; linarith, by dsimp [s₀, δ]; linarith⟩
    have hadd_mem : s₀ + δ ∈ Icc 0 T := ⟨by dsimp [s₀, δ]; linarith, by dsimp [s₀, δ]; linarith⟩
    obtain ⟨g, hg, hgs₀, hg_le⟩ := (isGConvexOn_iff.1 hgc) s₀ hs₀_mem
    rcases isInClassG_iff.1 hg with ⟨c, h, hh, rfl⟩
    have hf_sub : dist (γ t₁) (γ (s₀ - δ)) = s₀ - δ - t₁ := by
      have hm1 : t₁ ∈ Icc t₁ T := ⟨le_rfl, by linarith⟩
      have hm2 : s₀ - δ ∈ Icc t₁ T := ⟨by linarith [hsub_mem.1], hsub_mem.2⟩
      rw [(isUnitSpeedGeodesicOn_iff.1 hγ₁).2 t₁ hm1 (s₀ - δ) hm2,
        abs_of_nonpos (by linarith [hsub_mem.1])]
      ring
    have hf_add : dist (γ t₁) (γ (s₀ + δ)) = s₀ + δ - t₁ := by
      have hm1 : t₁ ∈ Icc t₁ T := ⟨le_rfl, by linarith⟩
      have hm2 : s₀ + δ ∈ Icc t₁ T := ⟨by linarith [hadd_mem.1], hadd_mem.2⟩
      rw [(isUnitSpeedGeodesicOn_iff.1 hγ₁).2 t₁ hm1 (s₀ + δ) hm2,
        abs_of_nonpos (by linarith [hadd_mem.1])]
      ring
    have hf_mid : dist (γ t₁) (γ s₀) = s₀ - t₁ := by
      have hm1 : t₁ ∈ Icc t₁ T := ⟨le_rfl, by linarith⟩
      have hm2 : s₀ ∈ Icc t₁ T := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
      rw [(isUnitSpeedGeodesicOn_iff.1 hγ₁).2 t₁ hm1 s₀ hm2,
        abs_of_nonpos (by dsimp [s₀]; linarith)]
      ring
    have hy0_sq : (s₀ - c) ^ 2 + h ^ 2 = (s₀ - t₁) ^ 2 := by
      have h1 := congrArg (· ^ 2) (hgs₀.trans hf_mid)
      rw [inClassG_def, Real.sq_sqrt (by positivity)] at h1
      exact h1
    have hle_sub : (s₀ - δ - c) ^ 2 + h ^ 2 ≤ (s₀ - δ - t₁) ^ 2 := by
      have hg1 := (hg_le (s₀ - δ) ⟨hsub_mem.1, hsub_mem.2.trans hT₂⟩).trans_eq hf_sub
      rw [inClassG_def] at hg1
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hg1
      rw [Real.mul_self_sqrt (by positivity)] at hsq
      simpa only [sq] using hsq
    have hle_add : (s₀ + δ - c) ^ 2 + h ^ 2 ≤ (s₀ + δ - t₁) ^ 2 := by
      have hg2 := (hg_le (s₀ + δ) ⟨hadd_mem.1, hadd_mem.2.trans hT₂⟩).trans_eq hf_add
      rw [inClassG_def] at hg2
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hg2
      rw [Real.mul_self_sqrt (by positivity)] at hsq
      simpa only [sq] using hsq
    have hc_eq : c = t₁ := by
      have hd1 : 2 * (s₀ - c) * δ ≤ 2 * (s₀ - t₁) * δ := by nlinarith [hy0_sq, hle_add]
      have hd2 : 2 * (s₀ - t₁) * δ ≤ 2 * (s₀ - c) * δ := by nlinarith [hy0_sq, hle_sub]
      have hd_eq : (t₁ - c) * δ = 0 := by linarith
      exact (sub_eq_zero.1 ((mul_eq_zero.1 hd_eq).resolve_right hδ.ne')).symm
    have hh_eq : h = 0 := by
      rw [hc_eq] at hy0_sq
      have : h ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.1 this
    intro s hs
    have hlower : s - t₁ ≤ dist (γ t₁) (γ s) := by
      have hgle := hg_le s hs
      rw [inClassG_def, hc_eq, hh_eq, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq (by linarith [hs.1])] at hgle
      exact hgle
    have hupper : dist (γ t₁) (γ s) ≤ s - t₁ := by
      have htri := dist_triangle (γ t₁) (γ 0) (γ s)
      have h1 : dist (γ t₁) (γ 0) = -t₁ := by
        rw [(isUnitSpeedGeodesicOn_iff.1 hγ₁).2 t₁ ⟨le_rfl, ht₁.trans hT.le⟩ 0 ⟨ht₁, hT.le⟩,
          sub_zero, abs_of_nonpos ht₁]
      have h2 : dist (γ 0) (γ s) = s := by
        rw [(isUnitSpeedGeodesicOn_iff.1 hγ₂).2 0 ⟨le_rfl, hT.le.trans hT₂⟩ s hs,
          zero_sub, abs_neg, abs_of_nonneg hs.1]
      linarith
    exact le_antisymm hupper hlower
  rw [isUnitSpeedGeodesicOn_iff]
  refine ⟨convex_Icc t₁ t₂, fun u hu v hv ↦ ?_⟩
  wlog huv : u ≤ v generalizing u v
  · rw [dist_comm, abs_sub_comm]; exact this v hv u hu (le_of_not_ge huv)
  rw [abs_of_nonpos (sub_nonpos.2 huv), neg_sub]
  rcases le_or_gt u 0 with hu0 | hu0 <;> rcases le_or_gt v 0 with hv0 | hv0
  · have hd :=
      (isUnitSpeedGeodesicOn_iff.1 hγ₁).2 u ⟨hu.1, hu0.trans hT.le⟩ v ⟨hv.1, hv0.trans hT.le⟩
    rwa [abs_of_nonpos (sub_nonpos.2 huv), neg_sub] at hd
  · have htri1 := dist_triangle (γ u) (γ 0) (γ v)
    have hdu0 : dist (γ u) (γ 0) = -u := by
      rw [(isUnitSpeedGeodesicOn_iff.1 hγ₁).2 u ⟨hu.1, hu0.trans hT.le⟩ 0 ⟨ht₁, hT.le⟩,
        sub_zero, abs_of_nonpos hu0]
    have hd0v : dist (γ 0) (γ v) = v := by
      rw [(isUnitSpeedGeodesicOn_iff.1 hγ₂).2 0 ⟨le_rfl, hT.le.trans hT₂⟩ v ⟨hv0.le, hv.2⟩,
        zero_sub, abs_neg, abs_of_nonneg hv0.le]
    have htri2 := dist_triangle (γ t₁) (γ u) (γ v)
    have hdt1u : dist (γ t₁) (γ u) = u - t₁ := by
      rw [(isUnitSpeedGeodesicOn_iff.1 hγ₁).2 t₁ ⟨le_rfl, ht₁.trans hT.le⟩ u
          ⟨hu.1, hu0.trans hT.le⟩,
        abs_of_nonpos (by linarith [hu.1])]
      ring
    have hdt1v := hright_dist v ⟨hv0.le, hv.2⟩
    linarith
  · exact absurd (hu0.trans_le huv) (not_lt.2 hv0)
  · have hd := (isUnitSpeedGeodesicOn_iff.1 hγ₂).2 u ⟨hu0.le, hu.2⟩ v ⟨hv0.le, hv.2⟩
    rwa [abs_of_nonpos (sub_nonpos.2 huv), neg_sub] at hd

end CATZeroGeodesicHelpers

/-! ### Star/fan collinearity and 3-point geodesic segments (`lmm:geodesicSegmentCharac`,
`lmm:geodesicSegmentFour`) -/

section GeodesicSegments

/-- Flexible-interval variant of `lmm:geodesicSegmentCharac`: if pairwise points among `{p i |
i ∈ s}` lie with `y` on unit-speed geodesics `[0, Tᵢⱼ]` starting at `y`, then all `p i` lie on
the canonical geodesic `catZeroUnitGeodesic y (p l)` where `l` maximizes `dist y (p i)`. -/
theorem geodesicSegmentCharac_of_Icc {Q : Type*} [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (y : Q) (p : ι → Q)
    (hgeod : ∀ i ∈ s, ∀ j ∈ s, ∃ (γ : ℝ → Q) (T : ℝ), 0 ≤ T ∧
      IsUnitSpeedGeodesicOn γ (Icc 0 T) ∧ γ 0 = y ∧ p i ∈ γ '' Icc 0 T ∧ p j ∈ γ '' Icc 0 T) :
    ∃ l ∈ s, (∀ i ∈ s, dist y (p i) ≤ dist y (p l)) ∧
      ∀ i ∈ s, p i ∈ catZeroUnitGeodesic y (p l) '' Icc 0 (dist y (p l)) := by
  obtain ⟨l, hl_mem, hl_max⟩ := Finset.exists_max_image s (fun i ↦ dist y (p i)) hs
  refine ⟨l, hl_mem, fun i hi ↦ hl_max i hi, fun i hi ↦ ?_⟩
  obtain ⟨γ, T, hT, hγ, h0, ⟨tᵢ, htᵢ, hti_eq⟩, ⟨tₗ, htₗ, htl_eq⟩⟩ := hgeod i hi l hl_mem
  have htₗ_eq_d : tₗ = dist y (p l) ∧ EqOn γ (catZeroUnitGeodesic y (p l)) (Icc 0 (dist y (p l))) :=
    unitSpeedGeodesic_eqOn_catZeroUnitGeodesic hT hγ h0 htₗ htl_eq
  have htᵢ_eq_d : tᵢ = dist y (p i) := by
    have hd := (isUnitSpeedGeodesicOn_iff.1 hγ).2 0 (left_mem_Icc.2 hT) tᵢ htᵢ
    rw [h0, hti_eq, zero_sub, abs_neg, abs_of_nonneg htᵢ.1] at hd
    exact hd.symm
  have htᵢ_mem : dist y (p i) ∈ Icc 0 (dist y (p l)) := ⟨dist_nonneg, hl_max i hi⟩
  refine ⟨dist y (p i), htᵢ_mem, ?_⟩
  rw [← htₗ_eq_d.2 htᵢ_mem, ← htᵢ_eq_d, hti_eq]

/-- Lemma `lmm:geodesicSegmentCharac` (`sec_varineq_hadamard_median.tex:269-278`): if `s` is a
nonempty finite index set and for every `i, j ∈ s` there is a unit-speed geodesic `γ_{ij}` on
`[0, T]` (`0 < T`) with `γ_{ij}(0) = y` and `p i, p j ∈ γ_{ij} '' [0, T]`, then
`p i ∈ catZeroUnitGeodesic y (p l) '' [0, d(y, p l)]` for all `i ∈ s`, where `l` maximizes
`d(y, p i)`. -/
theorem geodesicSegmentCharac {Q : Type*} [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (y : Q) (p : ι → Q) (T : ℝ) (hT : 0 < T)
    (hgeod : ∀ i ∈ s, ∀ j ∈ s, ∃ γ : ℝ → Q, IsUnitSpeedGeodesicOn γ (Icc 0 T) ∧
      γ 0 = y ∧ p i ∈ γ '' Icc 0 T ∧ p j ∈ γ '' Icc 0 T) :
    ∃ l ∈ s, (∀ i ∈ s, dist y (p i) ≤ dist y (p l)) ∧
      ∀ i ∈ s, p i ∈ catZeroUnitGeodesic y (p l) '' Icc 0 (dist y (p l)) :=
  geodesicSegmentCharac_of_Icc s hs y p fun i hi j hj ↦
    let ⟨γ, h⟩ := hgeod i hi j hj; ⟨γ, T, hT.le, h⟩

/-- Any singleton `{m}` in a metric space is a geodesic segment set. -/
lemma isGeodesicSegmentSet_singleton {Q : Type*} [MetricSpace Q] (m : Q) :
    IsGeodesicSegmentSet ({m} : Set Q) := by
  rw [isGeodesicSegmentSet_iff]
  refine ⟨isClosed_singleton, Bornology.isBounded_singleton, fun _ ↦ m, {0}, ⟨0, mem_singleton 0⟩,
    ?_, ?_⟩
  · rw [isUnitSpeedGeodesicOn_iff]
    refine ⟨convex_singleton 0, fun s hs t ht ↦ ?_⟩
    simp only [mem_singleton_iff] at hs ht; simp [hs, ht]
  · ext x; simp

private lemma collinear3_of_isGeodesicOn {Q : Type*} [PseudoMetricSpace Q] {x y z : Q}
    {γ : ℝ → Q} {I : Set ℝ} (hγ : IsGeodesicOn γ I)
    (hx : x ∈ γ '' I) (hy : y ∈ γ '' I) (hz : z ∈ γ '' I) :
    dist x z = dist x y + dist y z ∨
      dist y z = dist y x + dist x z ∨
      dist x y = dist x z + dist z y := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  obtain ⟨c, hc, rfl⟩ := hz
  have h1 := (isGeodesicOn_iff.1 hγ).2
  rcases lt_trichotomy a b with hab | rfl | hba
  · rcases lt_trichotomy b c with hbc | rfl | hcb
    · exact Or.inl (h1 a ha b hb c hc hab hbc)
    · exact Or.inl (by simp)
    · rcases lt_trichotomy a c with hac | rfl | hca
      · exact Or.inr (Or.inr (h1 a ha c hc b hb hac hcb))
      · exact Or.inr (Or.inr (by simp))
      · exact Or.inr (Or.inl (by
          have := h1 c hc a ha b hb hca hab
          rw [dist_comm (γ c) (γ b), dist_comm (γ c) (γ a), dist_comm (γ a) (γ b)] at this
          linarith))
  · exact Or.inl (by simp)
  · rcases lt_trichotomy a c with hac | rfl | hca
    · exact Or.inr (Or.inl (h1 b hb a ha c hc hba hac))
    · exact Or.inr (Or.inl (by simp))
    · rcases lt_trichotomy b c with hbc | rfl | hcb
      · exact Or.inr (Or.inr (by
          have := h1 b hb c hc a ha hbc hca
          rw [dist_comm (γ b) (γ a), dist_comm (γ b) (γ c), dist_comm (γ c) (γ a)] at this
          linarith))
      · exact Or.inr (Or.inr (by simp))
      · exact Or.inl (by
          have := h1 c hc b hb a ha hcb hba
          rw [dist_comm (γ c) (γ a), dist_comm (γ c) (γ b), dist_comm (γ b) (γ a)] at this
          linarith)

private lemma extend_geodesicSegment_ray {Q : Type*} [MetricSpace Q] [CompleteSpace Q]
    {M : Set Q} (hM_cl : IsClosed M) (hM_bdd : Bornology.IsBounded M)
    (h3 : ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M,
      ∃ (γ : ℝ → Q) (I : Set ℝ), IsGeodesicOn γ I ∧ x ∈ γ '' I ∧ y ∈ γ '' I ∧ z ∈ γ '' I)
    {q p : Q} (hq : q ∈ M) (hp : p ∈ M) (hqp : q ≠ p) :
    ∃ m ∈ M, dist q m = dist q p + dist p m ∧
      ∀ z ∈ M, dist q z = dist q p + dist p z → dist q z ≤ dist q m := by
  let S : Set Q := {m ∈ M | dist q m = dist q p + dist p m}
  have hpS : p ∈ S := ⟨hp, by simp⟩
  have hS_ne : S.Nonempty := ⟨p, hpS⟩
  have hS_isom : ∀ x ∈ S, ∀ y ∈ S, dist x y = |dist q x - dist q y| := by
    intro x hx y hy
    obtain ⟨γ, I, hγ, hxq, hyx, hyy⟩ := h3 q hq x hx.1 y hy.1
    rcases collinear3_of_isGeodesicOn hγ hxq hyx hyy with h | h | h
    · have hdx : dist x y = dist q y - dist q x := by linarith
      have hle : dist q x ≤ dist q y := by linarith [dist_nonneg (x := x) (y := y)]
      rw [hdx, abs_of_nonpos (sub_nonpos.2 hle), neg_sub]
    · have hqp_pos : 0 < dist q p := dist_pos.2 hqp
      have htri : dist x y ≤ dist x p + dist p y := dist_triangle x p y
      rw [dist_comm x q] at h
      rw [dist_comm x p] at htri
      have hx_eq := hx.2; have hy_eq := hy.2
      linarith
    · rw [dist_comm y x] at h
      have hdx : dist x y = dist q x - dist q y := by linarith
      have hle : dist q y ≤ dist q x := by linarith [dist_nonneg (x := x) (y := y)]
      rw [hdx, abs_of_nonneg (sub_nonneg.2 hle)]
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall q).1 hM_bdd
  have hD_bdd : BddAbove ((fun m : Q ↦ dist q m) '' S) := by
    refine ⟨R, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    dsimp only; rw [dist_comm]; exact Metric.mem_closedBall.1 (hR hm.1)
  set D := sSup ((fun m : Q ↦ dist q m) '' S)
  have hD_ne : ((fun m : Q ↦ dist q m) '' S).Nonempty := hS_ne.image _
  have hex (n : ℕ) : ∃ m ∈ S, D - 1 / (n + 1 : ℝ) < dist q m := by
    obtain ⟨_, ⟨m, hm, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hD_ne
      (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity] : D - 1 / (n + 1 : ℝ) < D)
    exact ⟨m, hm, hlt⟩
  let seq : ℕ → Q := fun n ↦ (hex n).choose
  have hseq_mem (n : ℕ) : seq n ∈ S := (hex n).choose_spec.1
  have hdist_lim : Tendsto (fun n ↦ dist q (seq n)) atTop (𝓝 D) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using
        (tendsto_const_nhds (x := D)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
      tendsto_const_nhds (fun n ↦ (hex n).choose_spec.2.le)
      (fun n ↦ le_csSup hD_bdd ⟨seq n, hseq_mem n, rfl⟩)
  have h_cauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hdist_lim.cauchySeq ε hε
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    rw [hS_isom _ (hseq_mem i) _ (hseq_mem j)]
    exact hN i hi j hj
  obtain ⟨m, hm_lim⟩ := cauchySeq_tendsto_of_complete h_cauchy
  have hm_M : m ∈ M := hM_cl.mem_of_tendsto hm_lim (Eventually.of_forall fun n ↦ (hseq_mem n).1)
  have hm_eq : dist q m = dist q p + dist p m := by
    have h1 : Tendsto (fun n ↦ dist q (seq n)) atTop (𝓝 (dist q m)) :=
      tendsto_const_nhds.dist hm_lim
    have h2 : Tendsto (fun n ↦ dist q p + dist p (seq n)) atTop (𝓝 (dist q p + dist p m)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.dist hm_lim)
    have h12 : ∀ n, dist q (seq n) = dist q p + dist p (seq n) := fun n ↦ (hseq_mem n).2
    exact tendsto_nhds_unique h1 (h2.congr fun n ↦ (h12 n).symm)
  have hm_sup : dist q m = D :=
    tendsto_nhds_unique (tendsto_const_nhds.dist hm_lim) hdist_lim
  refine ⟨m, hm_M, hm_eq, fun z hz hdz ↦ ?_⟩
  rw [hm_sup]
  exact le_csSup hD_bdd ⟨z, ⟨hz, hdz⟩, rfl⟩

/-- Lemma `lmm:geodesicSegmentFour` (`sec_varineq_hadamard_median.tex:281-284`): in a Hadamard
space, any nonempty, closed, bounded, geodesically convex set `M` such that every 3 points of `M`
lie on a common geodesic (`IsGeodesicOn`) is a geodesic segment (`IsGeodesicSegmentSet M`),
explicitly realized as `catZeroUnitGeodesic mL mR '' Icc 0 (dist mL mR)` for two endpoints
`mL, mR ∈ M`. -/
theorem geodesicSegmentFour {Q : Type*} [MetricSpace Q] [CompleteSpace Q] [TauCeti.IsCATZeroSpace Q]
    {M : Set Q} (hM_ne : M.Nonempty) (hM_cl : IsClosed M) (hM_bdd : Bornology.IsBounded M)
    (hM_conv : IsGeodesicallyConvexSet M)
    (h3 : ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M,
      ∃ (γ : ℝ → Q) (I : Set ℝ), IsGeodesicOn γ I ∧ x ∈ γ '' I ∧ y ∈ γ '' I ∧ z ∈ γ '' I) :
    IsGeodesicSegmentSet M ∧
      ∃ mL mR : Q, mL ∈ M ∧ mR ∈ M ∧ M = catZeroUnitGeodesic mL mR '' Icc 0 (dist mL mR) := by
  by_cases hsub : M.Subsingleton
  · obtain ⟨m, hm⟩ := hM_ne
    have hM_eq : M = {m} := subset_antisymm (fun x hx ↦ hsub hx hm) (singleton_subset_iff.2 hm)
    refine ⟨hM_eq ▸ isGeodesicSegmentSet_singleton m, m, m, hm, hm, ?_⟩
    rw [hM_eq, dist_self, Icc_self, image_singleton, catZeroUnitGeodesic_zero]
  rw [not_subsingleton_iff] at hsub
  obtain ⟨q, hq, p, hp, hqp⟩ := hsub
  obtain ⟨mR, hmR, hR_eq, hR_max⟩ := extend_geodesicSegment_ray hM_cl hM_bdd h3 hq hp hqp
  have hmq_ne : mR ≠ q := fun h ↦ by
    have h0 : dist q p + dist p q = 0 := by
      have h1 := hR_eq; rw [h, dist_self] at h1; exact h1.symm
    have : dist q p = 0 := by
      linarith [dist_nonneg (x := q) (y := p), dist_nonneg (x := p) (y := q)]
    exact hqp (dist_eq_zero.1 this)
  obtain ⟨mL, hmL, hL_eq, hL_max⟩ := extend_geodesicSegment_ray hM_cl hM_bdd h3 hmR hq hmq_ne
  have hM_eq : M = catZeroUnitGeodesic mL mR '' Icc 0 (dist mL mR) := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨γ, I, hγ, hyL, hyR, hyy⟩ := h3 mL hmL mR hmR y hy
      rcases collinear3_of_isGeodesicOn hγ hyL hyR hyy with h | h | h
      · have hLmR : dist mL mR = dist mL q + dist q mR := by
          rw [dist_comm mL mR, dist_comm mL q, dist_comm q mR]; linarith [hL_eq]
        have htri_LqR : dist mL y ≤ dist mL q + dist q y := dist_triangle mL q y
        have htri_qyR : dist q y ≤ dist q mR + dist mR y := dist_triangle q mR y
        have hq_y : dist q y = dist q mR + dist mR y := by linarith
        have htri_qp : dist q y ≤ dist q p + dist p y := dist_triangle q p y
        have htri_py : dist p y ≤ dist p mR + dist mR y := dist_triangle p mR y
        have hq_py : dist q y = dist q p + dist p y := by linarith [hR_eq]
        have hmax := hR_max y hy hq_py
        have hymR0 : dist mR y = 0 := by linarith [dist_nonneg (x := mR) (y := y)]
        have hy_eq : y = mR := (dist_eq_zero.1 hymR0).symm
        rw [hy_eq]
        exact ⟨dist mL mR, right_mem_Icc.2 dist_nonneg, catZeroUnitGeodesic_dist mL mR⟩
      · have htri_yRmL : dist mR y ≤ dist mR q + dist q y := dist_triangle mR q y
        have htri_qmL : dist q y ≤ dist q mL + dist mL y := dist_triangle q mL y
        have hq_y : dist mR y = dist mR q + dist q y := by linarith [hL_eq]
        have hmax := hL_max y hy hq_y
        have hymL0 : dist mL y = 0 := by linarith [dist_nonneg (x := mL) (y := y)]
        have hy_eq : y = mL := (dist_eq_zero.1 hymL0).symm
        rw [hy_eq]
        exact ⟨0, left_mem_Icc.2 dist_nonneg, catZeroUnitGeodesic_zero mL mR⟩
      · have h_mem := mem_catZeroUnitGeodesic_of_dist_eq_add h
        exact ⟨dist mL y, h_mem.1, h_mem.2.symm⟩
    · rintro _ ⟨t, ht, rfl⟩
      by_cases hmLR : mL = mR
      · rw [hmLR] at ht ⊢
        rw [dist_self, Icc_self, mem_singleton_iff] at ht
        rw [ht, catZeroUnitGeodesic_zero]; exact hmR
      · exact (isGeodesicallyConvexSet_iff.1 hM_conv) mL hmL mR hmR hmLR t ht
  refine ⟨?_, mL, mR, hmL, hmR, hM_eq⟩
  rw [isGeodesicSegmentSet_iff]
  refine ⟨hM_cl, hM_bdd, catZeroUnitGeodesic mL mR, Icc 0 (dist mL mR),
    ⟨0, left_mem_Icc.2 dist_nonneg⟩, isUnitSpeedGeodesicOn_catZeroUnitGeodesic mL mR, hM_eq⟩

/-- Corollary of `geodesicSegmentFour` when the 3-point hypothesis is phrased with
`IsUnitSpeedGeodesicOn`. -/
theorem geodesicSegmentFour_of_isUnitSpeedGeodesicOn {Q : Type*} [MetricSpace Q] [CompleteSpace Q]
    [TauCeti.IsCATZeroSpace Q] {M : Set Q} (hM_ne : M.Nonempty) (hM_cl : IsClosed M)
    (hM_bdd : Bornology.IsBounded M) (hM_conv : IsGeodesicallyConvexSet M)
    (h3 : ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M, ∃ (γ : ℝ → Q) (I : Set ℝ),
      IsUnitSpeedGeodesicOn γ I ∧ x ∈ γ '' I ∧ y ∈ γ '' I ∧ z ∈ γ '' I) :
    IsGeodesicSegmentSet M ∧
      ∃ mL mR : Q, mL ∈ M ∧ mR ∈ M ∧ M = catZeroUnitGeodesic mL mR '' Icc 0 (dist mL mR) :=
  geodesicSegmentFour hM_ne hM_cl hM_bdd hM_conv fun x hx y hy z hz ↦
    let ⟨γ, I, hγ, h⟩ := h3 x hx y hy z hz
    ⟨γ, I, hγ.isGeodesicOn, h⟩

end GeodesicSegments

end

end Papers.arxiv_2310_13668
